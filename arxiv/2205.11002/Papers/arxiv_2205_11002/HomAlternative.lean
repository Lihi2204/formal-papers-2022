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

public import Papers.arxiv_2205_11002.HomMalcev
public import PaperLib.Algebra.HomAlgebra.Bimodule

/-!
# Hom-Malcev Admissibility and Hom-Alternative Bimodules

Foundations of Hom-Malcev admissibility, Hom-alternative representations (bimodules), split null
extensions, $\mathcal{O}$-operators, and weight-zero Rota-Baxter operators on Hom-alternative
algebras over a commutative ring `R`, supporting Section 5 of Harrathi, Mabrouk, Ncib, and
Silvestrov, *Dendrification of Hom-Malcev algebras* (`arXiv:2205.11002v1`), under standard Lean
axioms.

## Main declarations

- `commutatorHomBracket`, `IsHomMalcevAdmissible`,
  `HomAlgebra.IsHomAlternative.satisfiesHomMalcevJacobian_commutator`,
  `HomAlgebra.IsHomAlternative.isHomMalcevAdmissible`,
  `HomAlgebra.IsHomAlternative.toHomMalcevAlgebra`,
  `HomAlgebra.IsHomAlternative.toHomMalcevAlgebraCharZero`: commutator `HomBracketAlgebra` of a
  multiplicative `HomAlgebra`, Hom-Malcev admissibility, and Yau's theorem that every
  multiplicative Hom-alternative algebra is Hom-Malcev admissible when `2` is invertible.
- `HomAlternativeRep`, `HomAlternativeRep.semidirectHomAlgebra`,
  `isHomAlternativeRep_iff_splitNullExt`, `HomAlgebra.regularHomAlternativeRep`,
  `HomAlternativeRep.toHomMalcevRep`, `IsHomAlternativeOOperator`, `HomAlternativeOOperator`,
  `IsHomAlternativeRotaBaxter`, `HomAlternativeRotaBaxter`,
  `isHomAlternativeRotaBaxter_iff_oOperator_regular`: bimodule representations, split null
  extensions, $\mathcal{O}$-operators, and weight-zero Rota-Baxter operators on Hom-alternative
  algebras.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 5, lines 1126–1155):
  - Definition 5.2, Remark 5.1, and lines 1129–1132 —
    `HomAlternativeRep`, `IsHomAlternativeOOperator`, `HomAlternativeOOperator`,
    `IsHomAlternativeRotaBaxter`, `HomAlternativeRotaBaxter`,
    `isHomAlternativeRotaBaxter_iff_oOperator_regular`, `IsHomMalcevAdmissible`,
    `HomAlgebra.IsHomAlternative.toHomMalcevAlgebra`
-/

@[expose] public section

namespace Papers.arxiv_2205_11002

universe u v w

section HomAlternativeFoundations

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- Helper extracting `u = 0` from `(2 : ℕ) • u = 0` when `Invertible (2 : R)`. -/
private lemma eq_zero_of_two_nsmul {M : Type*} [AddCommGroup M] [Module R M] [Invertible (2 : R)]
    {u : M} (h : (2 : ℕ) • u = 0) : u = 0 := by
  have hR : (2 : R) • u = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat] at h; exact h
  calc u = (⅟(2 : R) * (2 : R)) • u := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • (2 : R) • u := mul_smul _ _ _
    _ = 0 := by rw [hR, smul_zero]

/-- Helper extracting `u = 0` from `u + u = 0` when `Invertible (2 : R)`. -/
lemma eq_zero_of_add_self {M : Type*} [AddCommGroup M] [Module R M] [Invertible (2 : R)]
    {u : M} (h : u + u = 0) : u = 0 :=
  eq_zero_of_two_nsmul (R := R) (by rw [two_nsmul]; exact h)

/-- The commutator `HomBracketAlgebra` `(A, [x, y] := x * y - y * x, α)` associated to a
multiplicative `HomAlgebra` `H = (A, *, α)`. -/
def commutatorHomBracket (H : HomAlgebra R A) : HomBracketAlgebra R A where
  bracket := H.mul - H.mul.flip
  twist := H.twist
  bracket_self x := sub_self (H.mul x x)

/-- Evaluation of the commutator bracket `[x, y] = x * y - y * x`. -/
@[simp, grind =]
theorem commutatorHomBracket_bracket_apply (H : HomAlgebra R A) (x y : A) :
    (commutatorHomBracket H).bracket x y = H.mul x y - H.mul y x := rfl

/-- Twisting map of `commutatorHomBracket H`. -/
@[simp, grind =]
theorem commutatorHomBracket_twist (H : HomAlgebra R A) :
    (commutatorHomBracket H).twist = H.twist := rfl

/-- Multiplicativity of `commutatorHomBracket H` (`IsMultiplicativeBracket`). -/
theorem commutatorHomBracket_isMultiplicative (H : HomAlgebra R A) :
    IsMultiplicativeBracket (commutatorHomBracket H) := fun x y ↦ by
  simp only [commutatorHomBracket_bracket_apply, commutatorHomBracket_twist, map_sub, H.map_mul]

/-- Upstream `HomBracketAlgebra.IsMultiplicative` instance on `commutatorHomBracket H`. -/
instance instIsMultiplicativeCommutatorHomBracket (H : HomAlgebra R A) :
    (commutatorHomBracket H).IsMultiplicative :=
  (isMultiplicativeBracket_iff (commutatorHomBracket H)).mp
    (commutatorHomBracket_isMultiplicative H)

/-- Six-term expansion of the Hom-Jacobian of `commutatorHomBracket H` in terms of
`H.homAssociator`. -/
theorem commutatorHomBracket_homJacobian_eq (H : HomAlgebra R A) (x y z : A) :
    homJacobian (commutatorHomBracket H) x y z =
      H.homAssociator x y z + H.homAssociator y z x + H.homAssociator z x y -
        H.homAssociator y x z - H.homAssociator z y x - H.homAssociator x z y := by
  simp only [homJacobian_def, commutatorHomBracket_bracket_apply,
    commutatorHomBracket_twist, HomAlgebra.homAssociator_def, map_sub, LinearMap.sub_apply]
  abel

/-- A multiplicative `HomAlgebra` `H = (A, *, α)` is *Hom-Malcev admissible* if its commutator
bracket `[x, y] = x * y - y * x` satisfies the four-variable Hom-Malcev identity. -/
def IsHomMalcevAdmissible (H : HomAlgebra R A) : Prop :=
  SatisfiesHomMalcevSagle (commutatorHomBracket H)

/-- Definitional unfolding of `IsHomMalcevAdmissible`. -/
theorem isHomMalcevAdmissible_def (H : HomAlgebra R A) :
    IsHomMalcevAdmissible H ↔ SatisfiesHomMalcevSagle (commutatorHomBracket H) := Iff.rfl

/-- Multiplicative `HomMalcevAlgebra` `(A, [x, y] = x * y - y * x, α)` induced by a Hom-Malcev
admissible `HomAlgebra` `H`. -/
def IsHomMalcevAdmissible.toHomMalcevAlgebra {H : HomAlgebra R A} (ha : IsHomMalcevAdmissible H) :
    HomMalcevAlgebra R A where
  toHomBracketAlgebra := commutatorHomBracket H
  hom_malcev := ha

/-- Evaluation of the bracket on `IsHomMalcevAdmissible.toHomMalcevAlgebra`. -/
@[simp, grind =]
theorem IsHomMalcevAdmissible.toHomMalcevAlgebra_bracket_apply {H : HomAlgebra R A}
    (ha : IsHomMalcevAdmissible H) (x y : A) :
    ha.toHomMalcevAlgebra.bracket x y = H.mul x y - H.mul y x := rfl

/-- Twisting map of `IsHomMalcevAdmissible.toHomMalcevAlgebra`. -/
@[simp, grind =]
theorem IsHomMalcevAdmissible.toHomMalcevAlgebra_twist {H : HomAlgebra R A}
    (ha : IsHomMalcevAdmissible H) :
    ha.toHomMalcevAlgebra.twist = H.twist := rfl

/-- Multiplicativity of `IsHomMalcevAdmissible.toHomMalcevAlgebra`. -/
theorem IsHomMalcevAdmissible.isMultiplicative {H : HomAlgebra R A}
    (ha : IsHomMalcevAdmissible H) : ha.toHomMalcevAlgebra.IsMultiplicative :=
  commutatorHomBracket_isMultiplicative H

private lemma homAlt_assoc_flex (H : HomAlgebra R A) [H.IsHomAlternative] (x y : A) :
    H.homAssociator x y x = 0 := by
  rw [HomAlgebra.IsLeftHomAlternative.homAssociator_swap_left,
    HomAlgebra.IsRightHomAlternative.right_hom_alt, neg_zero]

private lemma homAlt_assoc_cycle (H : HomAlgebra R A) [H.IsHomAlternative] (x y z : A) :
    H.homAssociator y z x = H.homAssociator x y z := by
  rw [HomAlgebra.IsRightHomAlternative.homAssociator_swap_right y z x,
    HomAlgebra.IsLeftHomAlternative.homAssociator_swap_left y x z, neg_neg]

private lemma homAlt_assoc_cycle₂ (H : HomAlgebra R A) [H.IsHomAlternative] (x y z : A) :
    H.homAssociator z x y = H.homAssociator x y z := by
  rw [homAlt_assoc_cycle H y z x, homAlt_assoc_cycle H x y z]

/-- In any multiplicative Hom-alternative algebra, the commutator Hom-Jacobian equals six times
the Hom-associator (without characteristic assumptions). -/
theorem HomAlgebra.IsHomAlternative.commutator_homJacobian_eq_six_nsmul (H : HomAlgebra R A)
    [H.IsHomAlternative] (x y z : A) :
    homJacobian (commutatorHomBracket H) x y z = (6 : ℕ) • H.homAssociator x y z := by
  rw [commutatorHomBracket_homJacobian_eq, homAlt_assoc_cycle H x y z,
    homAlt_assoc_cycle₂ H x y z,
    HomAlgebra.IsLeftHomAlternative.homAssociator_swap_left y x z,
    HomAlgebra.IsHomAlternative.homAssociator_swap_outer z y x,
    HomAlgebra.IsRightHomAlternative.homAssociator_swap_right x z y]
  abel

/-- **Hom-Kleinfeld commutator-associator identity**: in any multiplicative Hom-alternative algebra
`(A, *, α)` over an arbitrary commutative ring `R`,
`as(α(x), α(y), [x, z]) = [as(x, y, z), α²(x)]`. -/
theorem HomAlgebra.IsHomAlternative.homAssociator_commutator (H : HomAlgebra R A)
    [H.IsHomAlternative] (x y z : A) :
    H.homAssociator (H.twist x) (H.twist y) (H.mul x z - H.mul z x) =
      H.mul (H.homAssociator x y z) (H.twist (H.twist x)) -
        H.mul (H.twist (H.twist x)) (H.homAssociator x y z) := by
  have t1 := H.homTeichmuller x x z y
  have t2 := H.homTeichmuller x x y z
  have t3 := H.homTeichmuller x z x y
  have t4 := H.homTeichmuller x y z x
  rw [HomAlgebra.IsLeftHomAlternative.left_hom_alt (H.twist x),
    HomAlgebra.IsLeftHomAlternative.left_hom_alt x, add_zero, map_zero, LinearMap.zero_apply,
    zero_add, HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H.mul x x),
    HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H.twist x),
    HomAlgebra.IsRightHomAlternative.homAssociator_swap_right x z y, map_neg] at t1
  rw [HomAlgebra.IsLeftHomAlternative.left_hom_alt (H.twist x),
    HomAlgebra.IsLeftHomAlternative.left_hom_alt x, add_zero, map_zero, LinearMap.zero_apply,
    zero_add, HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H.twist x)] at t2
  rw [homAlt_assoc_cycle₂ H (H.twist x) (H.twist y) (H.mul x z),
    HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H.twist x) (H.mul z x),
    homAlt_assoc_flex H x z, homAlt_assoc_cycle₂ H x y z, map_zero, LinearMap.zero_apply,
    zero_add] at t3
  rw [homAlt_assoc_flex H (H.twist x) (H.mul y z), sub_zero, homAlt_assoc_cycle H x y z,
    HomAlgebra.IsHomAlternative.homAssociator_swap_outer (H.mul x y) (H.twist z) (H.twist x)] at t4
  have hsub : H.homAssociator (H.twist x) (H.twist y) (H.mul x z - H.mul z x) =
      H.homAssociator (H.twist x) (H.twist y) (H.mul x z) -
        H.homAssociator (H.twist x) (H.twist y) (H.mul z x) := by
    simp only [HomAlgebra.homAssociator_def, map_sub]; abel
  have hlhs :
      H.homAssociator (H.twist x) (H.twist y) (H.mul x z - H.mul z x) =
        (3 : ℕ) • ((-H.homAssociator (H.mul x x) (H.twist y) (H.twist z) -
            -H.homAssociator (H.twist x) (H.twist y) (H.mul x z)) +
          (H.homAssociator (H.mul x x) (H.twist y) (H.twist z) -
            -H.homAssociator (H.twist x) (H.twist z) (H.mul x y))) -
        (2 : ℕ) • (H.homAssociator (H.twist x) (H.twist y) (H.mul x z) -
          -H.homAssociator (H.twist x) (H.twist y) (H.mul z x) +
          H.homAssociator (H.twist x) (H.twist z) (H.mul x y)) +
        (-H.homAssociator (H.twist x) (H.twist z) (H.mul x y) +
          H.homAssociator (H.twist x) (H.twist y) (H.mul z x)) := by
    rw [hsub]; abel
  rw [hlhs, t1, t2, t3, t4]
  abel

/-- Every multiplicative Hom-alternative algebra satisfies the three-variable Hom-Malcev Jacobian
identity on its commutator bracket, without characteristic assumptions. -/
theorem HomAlgebra.IsHomAlternative.satisfiesHomMalcevJacobian_commutator (H : HomAlgebra R A)
    [H.IsHomAlternative] :
    SatisfiesHomMalcevJacobian (commutatorHomBracket H) := fun x y z ↦ by
  rw [commutatorHomBracket_twist, commutatorHomBracket_bracket_apply,
    commutatorHomBracket_bracket_apply,
    HomAlgebra.IsHomAlternative.commutator_homJacobian_eq_six_nsmul H,
    HomAlgebra.IsHomAlternative.commutator_homJacobian_eq_six_nsmul H,
    HomAlgebra.IsHomAlternative.homAssociator_commutator H x y z]
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_sub]

/-- Upstream `HomBracketAlgebra.IsHomMalcev` instance on `commutatorHomBracket H` for any
multiplicative Hom-alternative algebra `H` (characteristic-free). -/
instance instIsHomMalcevCommutatorHomBracket (H : HomAlgebra R A) [H.IsHomAlternative] :
    (commutatorHomBracket H).IsHomMalcev :=
  (satisfiesHomMalcevJacobian_iff_isHomMalcev (commutatorHomBracket H)).mp
    (HomAlgebra.IsHomAlternative.satisfiesHomMalcevJacobian_commutator H)

/-- **Yau's Hom-Malcev admissibility theorem**: every multiplicative Hom-alternative algebra over a
commutative ring in which `2` is invertible is Hom-Malcev admissible. -/
theorem HomAlgebra.IsHomAlternative.isHomMalcevAdmissible (H : HomAlgebra R A)
    [H.IsHomAlternative] [Invertible (2 : R)] :
    IsHomMalcevAdmissible H :=
  satisfiesHomMalcevSagle_of_jacobian
    (commutatorHomBracket_isMultiplicative H)
    (HomAlgebra.IsHomAlternative.satisfiesHomMalcevJacobian_commutator H)

/-- Multiplicative `HomMalcevAlgebra` `(A, [x, y] = x * y - y * x, α)` induced by a multiplicative
Hom-alternative algebra `H` when `2` is invertible in `R`. -/
def HomAlgebra.IsHomAlternative.toHomMalcevAlgebra (H : HomAlgebra R A) [H.IsHomAlternative]
    [Invertible (2 : R)] : HomMalcevAlgebra R A :=
  (HomAlgebra.IsHomAlternative.isHomMalcevAdmissible H).toHomMalcevAlgebra

/-- Evaluation of the bracket on `HomAlgebra.IsHomAlternative.toHomMalcevAlgebra`. -/
@[simp, grind =]
theorem HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_bracket_apply (H : HomAlgebra R A)
    [H.IsHomAlternative] [Invertible (2 : R)] (x y : A) :
    (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H).bracket x y =
      H.mul x y - H.mul y x := rfl

/-- Twisting map of `HomAlgebra.IsHomAlternative.toHomMalcevAlgebra`. -/
@[simp, grind =]
theorem HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_twist (H : HomAlgebra R A)
    [H.IsHomAlternative] [Invertible (2 : R)] :
    (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H).twist = H.twist := rfl

/-- Multiplicativity of `HomAlgebra.IsHomAlternative.toHomMalcevAlgebra`. -/
theorem HomAlgebra.IsHomAlternative.isMultiplicative_toHomMalcevAlgebra (H : HomAlgebra R A)
    [H.IsHomAlternative] [Invertible (2 : R)] :
    (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H).IsMultiplicative :=
  commutatorHomBracket_isMultiplicative H

/-- Specialization of `HomAlgebra.IsHomAlternative.toHomMalcevAlgebra` over any field of
characteristic zero. -/
def HomAlgebra.IsHomAlternative.toHomMalcevAlgebraCharZero {K : Type u} {B : Type v}
    [Field K] [CharZero K] [AddCommGroup B] [Module K B] (H : HomAlgebra K B)
    [H.IsHomAlternative] : HomMalcevAlgebra K B :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H

/-- A *bimodule representation* `(V, 𝔩, 𝔯, β)` of a Hom-algebra `H = (A, *, α)` satisfying
twist compatibility and the four linearized Hom-alternative bimodule identities. -/
@[ext]
structure HomAlternativeRep (H : HomAlgebra R A) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- Left multiplication action `𝔩 : A →ₗ[R] Module.End R V`. -/
  𝔩 : A →ₗ[R] Module.End R V
  /-- Right multiplication action `𝔯 : A →ₗ[R] Module.End R V`. -/
  𝔯 : A →ₗ[R] Module.End R V
  /-- Structure endomorphism `β : Module.End R V` on `V`. -/
  β : Module.End R V
  /-- Left twist compatibility `β ∘ 𝔩(x) = 𝔩(α(x)) ∘ β`. -/
  comm_twist_left : ∀ x : A, β.comp (𝔩 x) = (𝔩 (H.twist x)).comp β
  /-- Right twist compatibility `β ∘ 𝔯(x) = 𝔯(α(x)) ∘ β`. -/
  comm_twist_right : ∀ x : A, β.comp (𝔯 x) = (𝔯 (H.twist x)).comp β
  /-- Linearized left Hom-alternative module identity
  `modAssocL(x, y, v) + modAssocL(y, x, v) = 0`. -/
  left_alt :
    ∀ x y : A,
      (𝔩 (H.mul x y + H.mul y x)).comp β = (𝔩 (H.twist x)).comp (𝔩 y) + (𝔩 (H.twist y)).comp (𝔩 x)
  /-- Mixed left-middle Hom-alternative module identity
  `modAssocL(x, y, v) + modAssocM(x, v, y) = 0`. -/
  left_mid_alt :
    ∀ x y : A,
      (𝔩 (H.mul x y)).comp β + (𝔯 (H.twist y)).comp (𝔩 x) = (𝔩 (H.twist x)).comp (𝔩 y + 𝔯 y)
  /-- Mixed middle-right Hom-alternative module identity
  `modAssocM(x, v, y) + modAssocR(v, x, y) = 0`. -/
  mid_right_alt :
    ∀ x y : A,
      (𝔯 (H.twist y)).comp (𝔩 x + 𝔯 x) = (𝔩 (H.twist x)).comp (𝔯 y) + (𝔯 (H.mul x y)).comp β
  /-- Linearized right Hom-alternative module identity
  `modAssocR(v, x, y) + modAssocR(v, y, x) = 0`. -/
  right_alt :
    ∀ x y : A,
      (𝔯 (H.twist y)).comp (𝔯 x) + (𝔯 (H.twist x)).comp (𝔯 y) = (𝔯 (H.mul x y + H.mul y x)).comp β

end HomAlternativeFoundations

section HomAlternativeRepOps

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

namespace HomAlternativeRep

variable {H : HomAlgebra R A}

/-- Pointwise left twist compatibility `β (𝔩 x v) = 𝔩 (α x) (β v)`. -/
@[simp, grind =]
theorem comm_twist_left_apply (rep : HomAlternativeRep H V) (x : A) (v : V) :
    rep.β (rep.𝔩 x v) = rep.𝔩 (H.twist x) (rep.β v) :=
  LinearMap.congr_fun (rep.comm_twist_left x) v

/-- Pointwise right twist compatibility `β (𝔯 x v) = 𝔯 (α x) (β v)`. -/
@[simp, grind =]
theorem comm_twist_right_apply (rep : HomAlternativeRep H V) (x : A) (v : V) :
    rep.β (rep.𝔯 x v) = rep.𝔯 (H.twist x) (rep.β v) :=
  LinearMap.congr_fun (rep.comm_twist_right x) v

/-- Underlying `HomModule R V` of a `HomAlternativeRep`. -/
def toHomModule (rep : HomAlternativeRep H V) : HomModule R V where
  twist := rep.β

/-- Underlying `HomAlgebra.BimoduleAction` with left action `𝔩 x v` and right action `𝔯 x v`. -/
def toBimoduleAction (rep : HomAlternativeRep H V) :
    HomAlgebra.BimoduleAction H rep.toHomModule where
  left :=
    { act := rep.𝔩
      map_twist' x v := rep.comm_twist_left_apply x v }
  right :=
    { act := rep.𝔯.flip
      map_twist' v x := rep.comm_twist_right_apply x v }

/-- Split null extension `HomAlgebra R (A × V)` associated to a `HomAlternativeRep`. -/
def semidirectHomAlgebra (rep : HomAlternativeRep H V) : HomAlgebra R (A × V) :=
  rep.toBimoduleAction.splitNullExt

/-- First coordinate of multiplication on `rep.semidirectHomAlgebra`. -/
@[simp, grind =]
theorem semidirectHomAlgebra_mul_fst (rep : HomAlternativeRep H V) (p q : A × V) :
    (rep.semidirectHomAlgebra.mul p q).1 = H.mul p.1 q.1 := rfl

/-- Second coordinate of multiplication on `rep.semidirectHomAlgebra`. -/
@[simp, grind =]
theorem semidirectHomAlgebra_mul_snd (rep : HomAlternativeRep H V) (p q : A × V) :
    (rep.semidirectHomAlgebra.mul p q).2 = rep.𝔩 p.1 q.2 + rep.𝔯 q.1 p.2 := rfl

/-- Twisting map on `rep.semidirectHomAlgebra`. -/
@[simp, grind =]
theorem semidirectHomAlgebra_twist_apply (rep : HomAlternativeRep H V) (p : A × V) :
    rep.semidirectHomAlgebra.twist p = (H.twist p.1, rep.β p.2) := rfl

private lemma semidirect_assoc_snd_swap_left (rep : HomAlternativeRep H V) (p q r : A × V) :
    (rep.semidirectHomAlgebra.homAssociator p q r).2 +
      (rep.semidirectHomAlgebra.homAssociator q p r).2 = 0 := by
  have d1 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.left_alt p.1 q.1) r.2)
  have d2 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.mid_right_alt p.1 r.1) q.2)
  have d3 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.mid_right_alt q.1 r.1) p.2)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at d1 d2 d3
  change (rep.toBimoduleAction.splitNullExt.homAssociator p q r).2 +
    (rep.toBimoduleAction.splitNullExt.homAssociator q p r).2 = 0
  rw [HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd,
    HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd]
  simp only [HomAlgebra.BimoduleAction.modAssocL_def, HomAlgebra.BimoduleAction.modAssocM_def,
    HomAlgebra.BimoduleAction.modAssocR_def, toBimoduleAction, toHomModule, LinearMap.flip_apply]
  have hg :
      rep.𝔩 (H.mul p.1 q.1) (rep.β r.2) - rep.𝔩 (H.twist p.1) (rep.𝔩 q.1 r.2) +
          (rep.𝔯 (H.twist r.1) (rep.𝔩 p.1 q.2) - rep.𝔩 (H.twist p.1) (rep.𝔯 r.1 q.2)) +
          (rep.𝔯 (H.twist r.1) (rep.𝔯 q.1 p.2) - rep.𝔯 (H.mul q.1 r.1) (rep.β p.2)) +
        (rep.𝔩 (H.mul q.1 p.1) (rep.β r.2) - rep.𝔩 (H.twist q.1) (rep.𝔩 p.1 r.2) +
          (rep.𝔯 (H.twist r.1) (rep.𝔩 q.1 p.2) - rep.𝔩 (H.twist q.1) (rep.𝔯 r.1 p.2)) +
          (rep.𝔯 (H.twist r.1) (rep.𝔯 p.1 q.2) - rep.𝔯 (H.mul p.1 r.1) (rep.β q.2))) =
      ((rep.𝔩 (H.mul p.1 q.1) (rep.β r.2) + rep.𝔩 (H.mul q.1 p.1) (rep.β r.2)) -
          (rep.𝔩 (H.twist p.1) (rep.𝔩 q.1 r.2) + rep.𝔩 (H.twist q.1) (rep.𝔩 p.1 r.2))) +
        ((rep.𝔯 (H.twist r.1) (rep.𝔩 p.1 q.2) + rep.𝔯 (H.twist r.1) (rep.𝔯 p.1 q.2)) -
          (rep.𝔩 (H.twist p.1) (rep.𝔯 r.1 q.2) + rep.𝔯 (H.mul p.1 r.1) (rep.β q.2))) +
        ((rep.𝔯 (H.twist r.1) (rep.𝔩 q.1 p.2) + rep.𝔯 (H.twist r.1) (rep.𝔯 q.1 p.2)) -
          (rep.𝔩 (H.twist q.1) (rep.𝔯 r.1 p.2) + rep.𝔯 (H.mul q.1 r.1) (rep.β p.2))) := by abel
  rw [hg, d1, d2, d3, add_zero, add_zero]

private lemma semidirect_assoc_snd_swap_right (rep : HomAlternativeRep H V) (p q r : A × V) :
    (rep.semidirectHomAlgebra.homAssociator p q r).2 +
      (rep.semidirectHomAlgebra.homAssociator p r q).2 = 0 := by
  have d1 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.left_mid_alt p.1 q.1) r.2)
  have d2 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.left_mid_alt p.1 r.1) q.2)
  have d3 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.right_alt q.1 r.1) p.2)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at d1 d2 d3
  change (rep.toBimoduleAction.splitNullExt.homAssociator p q r).2 +
    (rep.toBimoduleAction.splitNullExt.homAssociator p r q).2 = 0
  rw [HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd,
    HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd]
  simp only [HomAlgebra.BimoduleAction.modAssocL_def, HomAlgebra.BimoduleAction.modAssocM_def,
    HomAlgebra.BimoduleAction.modAssocR_def, toBimoduleAction, toHomModule, LinearMap.flip_apply]
  have hg :
      rep.𝔩 (H.mul p.1 q.1) (rep.β r.2) - rep.𝔩 (H.twist p.1) (rep.𝔩 q.1 r.2) +
          (rep.𝔯 (H.twist r.1) (rep.𝔩 p.1 q.2) - rep.𝔩 (H.twist p.1) (rep.𝔯 r.1 q.2)) +
          (rep.𝔯 (H.twist r.1) (rep.𝔯 q.1 p.2) - rep.𝔯 (H.mul q.1 r.1) (rep.β p.2)) +
        (rep.𝔩 (H.mul p.1 r.1) (rep.β q.2) - rep.𝔩 (H.twist p.1) (rep.𝔩 r.1 q.2) +
          (rep.𝔯 (H.twist q.1) (rep.𝔩 p.1 r.2) - rep.𝔩 (H.twist p.1) (rep.𝔯 q.1 r.2)) +
          (rep.𝔯 (H.twist q.1) (rep.𝔯 r.1 p.2) - rep.𝔯 (H.mul r.1 q.1) (rep.β p.2))) =
      ((rep.𝔩 (H.mul p.1 q.1) (rep.β r.2) + rep.𝔯 (H.twist q.1) (rep.𝔩 p.1 r.2)) -
          (rep.𝔩 (H.twist p.1) (rep.𝔩 q.1 r.2) + rep.𝔩 (H.twist p.1) (rep.𝔯 q.1 r.2))) +
        ((rep.𝔩 (H.mul p.1 r.1) (rep.β q.2) + rep.𝔯 (H.twist r.1) (rep.𝔩 p.1 q.2)) -
          (rep.𝔩 (H.twist p.1) (rep.𝔩 r.1 q.2) + rep.𝔩 (H.twist p.1) (rep.𝔯 r.1 q.2))) +
        ((rep.𝔯 (H.twist r.1) (rep.𝔯 q.1 p.2) + rep.𝔯 (H.twist q.1) (rep.𝔯 r.1 p.2)) -
          (rep.𝔯 (H.mul q.1 r.1) (rep.β p.2) + rep.𝔯 (H.mul r.1 q.1) (rep.β p.2))) := by abel
  rw [hg, d1, d2, d3, add_zero, add_zero]

/-- When `H` is Hom-alternative and `2` is invertible in `R`, the split null extension
`rep.semidirectHomAlgebra` on `A × V` is Hom-alternative. -/
instance isHomAlternative_semidirectHomAlgebra (rep : HomAlternativeRep H V)
    [H.IsHomAlternative] [Invertible (2 : R)] :
    rep.semidirectHomAlgebra.IsHomAlternative where
  left_hom_alt p q := by
    ext
    · exact HomAlgebra.IsLeftHomAlternative.left_hom_alt p.1 q.1
    · exact eq_zero_of_add_self (R := R) (rep.semidirect_assoc_snd_swap_left p p q)
  right_hom_alt p q := by
    ext
    · exact HomAlgebra.IsRightHomAlternative.right_hom_alt p.1 q.1
    · exact eq_zero_of_add_self (R := R) (rep.semidirect_assoc_snd_swap_right p q q)

/-- **Hom-Malcev representation induced by a Hom-alternative bimodule**: when `H` is
Hom-alternative and `2` is invertible in `R`, `(V, 𝔩 - 𝔯, β)` is a `HomMalcevRep` of the
Hom-Malcev admissible algebra `HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H`. -/
def toHomMalcevRep (rep : HomAlternativeRep H V) [H.IsHomAlternative] [Invertible (2 : R)] :
    HomMalcevRep (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H) V where
  ρ := rep.𝔩 - rep.𝔯
  β := rep.β
  comm_twist x := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply,
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_twist,
      map_sub, rep.comm_twist_left_apply, rep.comm_twist_right_apply]
  map_bracket_bracket := by
    refine (isHomMalcevRep_iff_semidirect
      (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H) (rep.𝔩 - rep.𝔯) rep.β ?_).mpr ?_
    · intro x; ext v
      simp only [LinearMap.comp_apply, LinearMap.sub_apply,
        HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_twist,
        map_sub, rep.comm_twist_left_apply, rep.comm_twist_right_apply]
    · have heq :
          semidirectHomBracketAlgebra (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H)
            (rep.𝔩 - rep.𝔯) rep.β =
          commutatorHomBracket rep.semidirectHomAlgebra := by
        refine HomBracketAlgebra.ext (LinearMap.ext fun p ↦ rfl)
          (LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ ?_)
        ext
        · rfl
        · simp only [semidirectHomBracketAlgebra_bracket, LinearMap.sub_apply,
            commutatorHomBracket_bracket_apply, Prod.snd_sub, semidirectHomAlgebra_mul_snd]
          abel
      rw [heq]
      exact HomAlgebra.IsHomAlternative.isHomMalcevAdmissible rep.semidirectHomAlgebra

/-- Evaluation of the action of `rep.toHomMalcevRep`: `(𝔩 x - 𝔯 x) v`. -/
@[simp, grind =]
theorem toHomMalcevRep_ρ_apply (rep : HomAlternativeRep H V) [H.IsHomAlternative]
    [Invertible (2 : R)] (x : A) (v : V) :
    rep.toHomMalcevRep.ρ x v = rep.𝔩 x v - rep.𝔯 x v := rfl

/-- Structure endomorphism of `rep.toHomMalcevRep`. -/
@[simp, grind =]
theorem toHomMalcevRep_β (rep : HomAlternativeRep H V) [H.IsHomAlternative]
    [Invertible (2 : R)] :
    rep.toHomMalcevRep.β = rep.β := rfl

end HomAlternativeRep

/-- **Split-null-extension characterization of Hom-alternative representations**: for a
Hom-alternative algebra `H = (A, *, α)` with `Invertible (2 : R)` and twist-compatible actions
`B : HomAlgebra.BimoduleAction H M`, `B.splitNullExt` is Hom-alternative if and only if the four
linearized Hom-alternative bimodule identities hold. -/
theorem isHomAlternativeRep_iff_splitNullExt {H : HomAlgebra R A} [H.IsHomAlternative]
    [Invertible (2 : R)] {M : HomModule R V} (B : HomAlgebra.BimoduleAction H M) :
    B.splitNullExt.IsHomAlternative ↔
      Nonempty { rep : HomAlternativeRep H V //
        rep.𝔩 = B.left.act ∧ rep.𝔯 = B.right.act.flip ∧ rep.β = M.twist } := by
  constructor
  · intro hExt
    refine ⟨⟨{
      𝔩 := B.left.act
      𝔯 := B.right.act.flip
      β := M.twist
      comm_twist_left := fun x ↦ LinearMap.ext fun v ↦ B.left.map_twist x v
      comm_twist_right := fun x ↦ LinearMap.ext fun v ↦ B.right.map_twist v x
      left_alt := fun x y ↦ LinearMap.ext fun v ↦ by
        have h := congrArg Prod.snd
          (HomAlgebra.IsLeftHomAlternative.homAssociator_swap_left (H := B.splitNullExt)
            (x, 0) (y, 0) (0, v))
        simp only [HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd, Prod.snd_neg,
          HomAlgebra.BimoduleAction.modAssocL_def, HomAlgebra.BimoduleAction.modAssocM_def,
          HomAlgebra.BimoduleAction.modAssocR_def, map_zero, LinearMap.zero_apply, sub_zero,
          add_zero] at h
        refine eq_of_sub_eq_zero ?_
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
        have h' := sub_eq_zero.mpr h
        rw [← h']; abel
      left_mid_alt := fun x y ↦ LinearMap.ext fun v ↦ by
        have h := congrArg Prod.snd
          (HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H := B.splitNullExt)
            (x, 0) (y, 0) (0, v))
        simp only [HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd, Prod.snd_neg,
          HomAlgebra.BimoduleAction.modAssocL_def, HomAlgebra.BimoduleAction.modAssocM_def,
          HomAlgebra.BimoduleAction.modAssocR_def, map_zero, LinearMap.zero_apply, sub_zero,
          add_zero] at h
        refine eq_of_sub_eq_zero ?_
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, map_add]
        have h' := sub_eq_zero.mpr h
        rw [← h']; abel
      mid_right_alt := fun x y ↦ LinearMap.ext fun v ↦ by
        have h := congrArg Prod.snd
          (HomAlgebra.IsLeftHomAlternative.homAssociator_swap_left (H := B.splitNullExt)
            (x, 0) (0, v) (y, 0))
        simp only [HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd, Prod.snd_neg,
          HomAlgebra.BimoduleAction.modAssocL_def, HomAlgebra.BimoduleAction.modAssocM_def,
          HomAlgebra.BimoduleAction.modAssocR_def, map_zero, LinearMap.zero_apply, sub_zero,
          zero_add] at h
        refine eq_of_sub_eq_zero ?_
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, map_add]
        have h' := sub_eq_zero.mpr h
        rw [← h']; abel
      right_alt := fun x y ↦ LinearMap.ext fun v ↦ by
        have h := congrArg Prod.snd
          (HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H := B.splitNullExt)
            (0, v) (x, 0) (y, 0))
        simp only [HomAlgebra.BimoduleAction.splitNullExt_homAssociator_snd, Prod.snd_neg,
          HomAlgebra.BimoduleAction.modAssocL_def, HomAlgebra.BimoduleAction.modAssocM_def,
          HomAlgebra.BimoduleAction.modAssocR_def, map_zero, LinearMap.zero_apply, sub_zero,
          zero_add] at h
        refine eq_of_sub_eq_zero ?_
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, map_add]
        have h' := sub_eq_zero.mpr h
        rw [← h']; abel
    }, rfl, rfl, rfl⟩⟩
  · rintro ⟨⟨rep, hL, hR, hB⟩⟩
    have hEq : B.splitNullExt = rep.semidirectHomAlgebra := by
      refine HomAlgebra.ext (LinearMap.ext fun p ↦ ?_)
        (LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ ?_)
      · change (H.twist p.1, M.twist p.2) = (H.twist p.1, rep.β p.2)
        rw [hB]
      · ext
        · rfl
        · change B.left.act p.1 q.2 + B.right.act p.2 q.1 = rep.𝔩 p.1 q.2 + rep.𝔯 q.1 p.2
          rw [hL, hR]; rfl
    rw [hEq]
    infer_instance

/-- **Regular representation** `(A, L, R, α)` of a Hom-alternative algebra `H = (A, *, α)` on
itself, without characteristic assumptions. -/
def HomAlgebra.regularHomAlternativeRep (H : HomAlgebra R A) [H.IsHomAlternative] :
    HomAlternativeRep H A where
  𝔩 := H.mul
  𝔯 := H.mul.flip
  β := H.twist
  comm_twist_left x := LinearMap.ext fun y ↦ H.map_mul x y
  comm_twist_right x := LinearMap.ext fun y ↦ H.map_mul y x
  left_alt x y := LinearMap.ext fun z ↦ by
    have h := HomAlgebra.IsLeftHomAlternative.homAssociator_swap_left (H := H) x y z
    simp only [HomAlgebra.homAssociator_def] at h
    refine eq_of_sub_eq_zero ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    have h' := sub_eq_zero.mpr h
    rw [← h']; abel
  left_mid_alt x y := LinearMap.ext fun z ↦ by
    have h := HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H := H) x y z
    simp only [HomAlgebra.homAssociator_def] at h
    refine eq_of_sub_eq_zero ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, map_add]
    have h' := sub_eq_zero.mpr h
    rw [← h']; abel
  mid_right_alt x y := LinearMap.ext fun z ↦ by
    have h := HomAlgebra.IsLeftHomAlternative.homAssociator_swap_left (H := H) z x y
    simp only [HomAlgebra.homAssociator_def] at h
    refine eq_of_sub_eq_zero ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, map_add]
    have h' := sub_eq_zero.mpr h
    rw [← h']; abel
  right_alt x y := LinearMap.ext fun z ↦ by
    have h := HomAlgebra.IsRightHomAlternative.homAssociator_swap_right (H := H) z x y
    simp only [HomAlgebra.homAssociator_def] at h
    refine eq_of_sub_eq_zero ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, map_add]
    have h' := sub_eq_zero.mpr h
    rw [← h']; abel

/-- Predicate asserting that `T : V →ₗ[R] A` is an $\mathcal{O}$-operator on a Hom-algebra `H`
with respect to `rep : HomAlternativeRep H V`: `α ∘ T = T ∘ β` and
`T(a) * T(b) = T(𝔩(T a) b + 𝔯(T b) a)`. -/
def IsHomAlternativeOOperator {H : HomAlgebra R A} (rep : HomAlternativeRep H V)
    (T : V →ₗ[R] A) : Prop :=
  H.twist.comp T = T.comp rep.β ∧
    ∀ a b : V, H.mul (T a) (T b) = T (rep.𝔩 (T a) b + rep.𝔯 (T b) a)

/-- Bundled $\mathcal{O}$-operator `T : V →ₗ[R] A` of a Hom-algebra `H` with respect to
`rep : HomAlternativeRep H V`. -/
@[ext]
structure HomAlternativeOOperator {H : HomAlgebra R A} (rep : HomAlternativeRep H V) where
  /-- Underlying `R`-linear map `V →ₗ[R] A`. -/
  toLinearMap : V →ₗ[R] A
  /-- Twist intertwining `α ∘ T = T ∘ β`. -/
  comm_twist : H.twist.comp toLinearMap = toLinearMap.comp rep.β
  /-- $\mathcal{O}$-operator identity `T(a) * T(b) = T(𝔩(T a) b + 𝔯(T b) a)`. -/
  map_mul_eq :
    ∀ a b : V, H.mul (toLinearMap a) (toLinearMap b) =
      toLinearMap (rep.𝔩 (toLinearMap a) b + rep.𝔯 (toLinearMap b) a)

namespace HomAlternativeOOperator

variable {H : HomAlgebra R A} {rep : HomAlternativeRep H V}

/-- `FunLike` instance on `HomAlternativeOOperator`. -/
instance instFunLike : FunLike (HomAlternativeOOperator rep) V A where
  coe T := T.toLinearMap
  coe_injective T₁ T₂ h := by ext v; exact congrFun h v

/-- Pointwise twist intertwining `α (T v) = T (β v)`. -/
@[simp, grind =]
theorem twist_apply (T : HomAlternativeOOperator rep) (v : V) :
    H.twist (T v) = T (rep.β v) :=
  LinearMap.congr_fun T.comm_twist v

/-- Every bundled `HomAlternativeOOperator` satisfies `IsHomAlternativeOOperator`. -/
theorem isHomAlternativeOOperator (T : HomAlternativeOOperator rep) :
    IsHomAlternativeOOperator rep T.toLinearMap :=
  ⟨T.comm_twist, T.map_mul_eq⟩

/-- Every $\mathcal{O}$-operator on a Hom-alternative algebra with `Invertible (2 : R)` induces a
`HomMalcevOOperator` on the associated Hom-Malcev admissible algebra and representation
`(V, 𝔩 - 𝔯, β)`. -/
def toHomMalcevOOperator (T : HomAlternativeOOperator rep) [H.IsHomAlternative]
    [Invertible (2 : R)] : HomMalcevOOperator rep.toHomMalcevRep where
  toLinearMap := T.toLinearMap
  comm_twist := T.comm_twist
  map_bracket_eq a b := by
    change H.mul (T a) (T b) - H.mul (T b) (T a) =
      T.toLinearMap ((rep.𝔩 (T a) b - rep.𝔯 (T a) b) - (rep.𝔩 (T b) a - rep.𝔯 (T b) a))
    have h1 : H.mul (T a) (T b) = T.toLinearMap (rep.𝔩 (T a) b + rep.𝔯 (T b) a) :=
      T.map_mul_eq a b
    have h2 : H.mul (T b) (T a) = T.toLinearMap (rep.𝔩 (T b) a + rep.𝔯 (T a) b) :=
      T.map_mul_eq b a
    rw [h1, h2, ← T.toLinearMap.map_sub]
    congr 1; abel

end HomAlternativeOOperator

/-- Predicate asserting that `R_op : A →ₗ[R] A` is a Rota-Baxter operator of weight `0` on `H`:
`R_op ∘ α = α ∘ R_op` and `R_op(x) * R_op(y) = R_op(R_op(x) * y + x * R_op(y))`. -/
def IsHomAlternativeRotaBaxter (H : HomAlgebra R A) (R_op : A →ₗ[R] A) : Prop :=
  R_op.comp H.twist = H.twist.comp R_op ∧
    ∀ x y : A, H.mul (R_op x) (R_op y) = R_op (H.mul (R_op x) y + H.mul x (R_op y))

/-- Bundled Rota-Baxter operator of weight `0` on a Hom-algebra `H = (A, *, α)`. -/
@[ext]
structure HomAlternativeRotaBaxter (H : HomAlgebra R A) where
  /-- Underlying `R`-linear operator `A →ₗ[R] A`. -/
  toLinearMap : A →ₗ[R] A
  /-- Twist commutation `R_op ∘ α = α ∘ R_op`. -/
  comm_twist : toLinearMap.comp H.twist = H.twist.comp toLinearMap
  /-- Weight-zero Rota-Baxter identity `R_op(x) * R_op(y) = R_op(R_op(x) * y + x * R_op(y))`. -/
  rota_baxter :
    ∀ x y : A, H.mul (toLinearMap x) (toLinearMap y) =
      toLinearMap (H.mul (toLinearMap x) y + H.mul x (toLinearMap y))

namespace HomAlternativeRotaBaxter

variable {H : HomAlgebra R A}

/-- `FunLike` instance on `HomAlternativeRotaBaxter`. -/
instance instFunLike : FunLike (HomAlternativeRotaBaxter H) A A where
  coe R_op := R_op.toLinearMap
  coe_injective R₁ R₂ h := by ext x; exact congrFun h x

/-- Pointwise twist commutation `R_op (α x) = α (R_op x)`. -/
@[simp, grind =]
theorem twist_apply (R_op : HomAlternativeRotaBaxter H) (x : A) :
    R_op (H.twist x) = H.twist (R_op x) :=
  LinearMap.congr_fun R_op.comm_twist x

/-- Viewing a weight-zero Rota-Baxter operator on a Hom-alternative algebra as an
$\mathcal{O}$-operator associated to `HomAlgebra.regularHomAlternativeRep H`. -/
def toHomAlternativeOOperator (R_op : HomAlternativeRotaBaxter H) [H.IsHomAlternative] :
    HomAlternativeOOperator (HomAlgebra.regularHomAlternativeRep H) where
  toLinearMap := R_op.toLinearMap
  comm_twist := R_op.comm_twist.symm
  map_mul_eq := R_op.rota_baxter

/-- Viewing a weight-zero Rota-Baxter operator on a Hom-alternative algebra with
`Invertible (2 : R)` as a `HomMalcevRotaBaxter` on `toHomMalcevAlgebra H`. -/
def toHomMalcevRotaBaxter (R_op : HomAlternativeRotaBaxter H) [H.IsHomAlternative]
    [Invertible (2 : R)] :
    HomMalcevRotaBaxter (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra H) where
  toLinearMap := R_op.toLinearMap
  comm_twist := R_op.comm_twist
  rota_baxter x y := by
    change H.mul (R_op x) (R_op y) - H.mul (R_op y) (R_op x) =
      R_op.toLinearMap ((H.mul (R_op x) y - H.mul y (R_op x)) +
        (H.mul x (R_op y) - H.mul (R_op y) x))
    have h1 : H.mul (R_op x) (R_op y) =
        R_op.toLinearMap (H.mul (R_op x) y + H.mul x (R_op y)) := R_op.rota_baxter x y
    have h2 : H.mul (R_op y) (R_op x) =
        R_op.toLinearMap (H.mul (R_op y) x + H.mul y (R_op x)) := R_op.rota_baxter y x
    rw [h1, h2, ← R_op.toLinearMap.map_sub]
    congr 1; abel

end HomAlternativeRotaBaxter

/-- **Characterization of Rota-Baxter operators on Hom-alternative algebras**: `R_op` is a
weight-zero Rota-Baxter operator on `H` if and only if it is an $\mathcal{O}$-operator associated
to the regular representation `(A, L, R, α)`. -/
theorem isHomAlternativeRotaBaxter_iff_oOperator_regular (H : HomAlgebra R A) [H.IsHomAlternative]
    (R_op : A →ₗ[R] A) :
    IsHomAlternativeRotaBaxter H R_op ↔
      IsHomAlternativeOOperator (HomAlgebra.regularHomAlternativeRep H) R_op :=
  ⟨fun ⟨hc, hrb⟩ ↦ ⟨hc.symm, hrb⟩, fun ⟨hc, ho⟩ ↦ ⟨hc.symm, ho⟩⟩

end HomAlternativeRepOps

end Papers.arxiv_2205_11002
