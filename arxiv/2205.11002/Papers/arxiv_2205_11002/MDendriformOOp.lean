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

public import Papers.arxiv_2205_11002.HomMDendriform

/-!
# $\mathcal{O}$-Operators, Rota-Baxter Operators, and Compatible Hom-M-Dendriform Algebras

Formalization of Hom-pre-Malcev subalgebras, Hom-M-dendriform algebras induced by
$\mathcal{O}$-operators of Hom-pre-Malcev algebras (and on their image subalgebras), weight-zero
Rota-Baxter operators on Hom-pre-Malcev algebras, compatible Hom-M-dendriform structures via
invertible $\mathcal{O}$-operators, and commuting Rota-Baxter operators on Hom-Malcev algebras
from Section 4.2 (Proposition 4.4, Definition 4.3, Corollary 4.2, Theorem 4.2, Lemma 4.1, and
Corollary 4.3) of Harrathi, Mabrouk, Ncib, and Silvestrov, *Dendrification of Hom-Malcev algebras*
(`arXiv:2205.11002v1`), under standard Lean axioms.

## Main declarations

- `HomPreMalcevAlgebra.restrict`, `HomPreMalcevAlgebra.subtypeHom`: Hom-pre-Malcev subalgebras on
  `R`-submodules closed under multiplication and twisting, together with the inclusion morphism.
- `HomPreMalcevOOperator.toHomMDendriformAlgebra`,
  `HomPreMalcevOOperator.horizontalPreMalcevHom`,
  `HomPreMalcevOOperator.rangeHomPreMalcevSubalgebra`,
  `HomPreMalcevOOperator.rangeHomMDendriformAlgebra`,
  `HomPreMalcevOOperator.rangeRestrictHomMDendriformHom`: Hom-M-dendriform structure
  `(V, ▶, ◀, β)` induced by an $\mathcal{O}$-operator `T`, the horizontal Hom-pre-Malcev morphism
  `T : V → A`, and the unconditional induced Hom-M-dendriform structure on
  `LinearMap.range T.toLinearMap`.
- `IsHomPreMalcevRotaBaxter`, `HomPreMalcevRotaBaxter`,
  `isHomPreMalcevRotaBaxter_iff_oOperator_regular`,
  `HomPreMalcevRotaBaxter.toHomMDendriformAlgebra`: weight-zero Rota-Baxter operators on
  Hom-pre-Malcev algebras, equivalence with regular $\mathcal{O}$-operators under
  multiplicativity, and the unconditional Hom-M-dendriform construction on `(A, ·, α)`.
- `HomMDendriformAlgebra.IsCompatible`, `HomPreMalcevOOperator.isMultiplicative_of_surjective`,
  `HomPreMalcevOOperator.compatibleOfEquiv`, `HomMDendriformAlgebra.compatibleHomPreMalcevRep`,
  `exists_compatible_multiplicative_homMDendriform_iff_invertible_oOperator`,
  `exists_compatible_multiplicative_homMDendriform_iff_exists_module_invertible_oOperator`:
  equivalence between compatible multiplicative Hom-M-dendriform structures on `P` and invertible
  $\mathcal{O}$-operators on `P`.
- `nonMultMDendriform_not_exists_surjective_oOperator`,
  `nonMultMDendriform_not_exists_invertible_oOperator`: characteristic-zero counterexample over
  `ℚ` for the omitted multiplicativity hypothesis in Theorem 4.2.
- `HomMalcevRotaBaxter.commutingToHomPreMalcevRotaBaxter`,
  `HomMalcevRotaBaxter.commutingToHomMDendriform`: Hom-M-dendriform algebras from pairs of
  commuting weight-zero Rota-Baxter operators on Hom-Malcev algebras.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 4.2, lines 854–994):
  - Proposition 4.4 — `HomPreMalcevOOperator.toHomMDendriformAlgebra`,
    `HomPreMalcevOOperator.horizontalPreMalcevHom`,
    `HomPreMalcevOOperator.rangeHomPreMalcevSubalgebra`,
    `HomPreMalcevOOperator.rangeHomMDendriformAlgebra`,
    `HomPreMalcevOOperator.rangeRestrictHomMDendriformHom`
  - Definition 4.3, Corollary 4.2 —
    `IsHomPreMalcevRotaBaxter`, `HomPreMalcevRotaBaxter`,
    `isHomPreMalcevRotaBaxter_iff_oOperator_regular`,
    `HomPreMalcevRotaBaxter.toHomMDendriformAlgebra`
  - Theorem 4.2 — `HomMDendriformAlgebra.IsCompatible`,
    `HomPreMalcevOOperator.compatibleOfEquiv`,
    `exists_compatible_multiplicative_homMDendriform_iff_invertible_oOperator`,
    `exists_compatible_multiplicative_homMDendriform_iff_exists_module_invertible_oOperator`
  - Lemma 4.1, Corollary 4.3 —
    `HomMalcevRotaBaxter.isHomPreMalcevRotaBaxter_of_commute`,
    `HomMalcevRotaBaxter.commutingToHomPreMalcevRotaBaxter`,
    `HomMalcevRotaBaxter.commutingToHomMDendriform`

## Formalization Notes

1. **Multiplicativity in Theorem 4.2 (`\label{thm:invertibleop}`, lines 941–961)**: Theorem 4.2
   states that a Hom-pre-Malcev algebra `(A, ·, α)` admits a compatible Hom-M-dendriform algebra
   structure if and only if it admits an invertible $\mathcal{O}$-operator associated to some
   representation `(V, ℓ, r, β)`, invoking Proposition 4.2 on `(A, L_◀, R_▶, α)` in the converse
   direction without assuming multiplicativity. In fact, any surjective (in particular invertible)
   $\mathcal{O}$-operator on `P` forces `P.IsMultiplicative`
   (`HomPreMalcevOOperator.isMultiplicative_of_surjective`), and any invertible
   $\mathcal{O}$-operator induces a *multiplicative* compatible Hom-M-dendriform algebra
   (`compatibleOfEquiv`). Over `ℚ`, `nonMultMDendriform.toHomMDendriformAlgebra` is compatible
   with its horizontal Hom-pre-Malcev algebra `P₀` yet `P₀` admits no surjective (hence no
   invertible) $\mathcal{O}$-operator on any `ℚ`-module `V`
   (`nonMultMDendriform_not_exists_surjective_oOperator`). Adding `D.IsMultiplicative` yields the
   exact `iff` characterization.
-/

public section

namespace Papers.arxiv_2205_11002

universe u v w

/-! ### 1. Hom-Pre-Malcev Subalgebras -/

section HomPreMalcevSubalgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Restriction of a `HomPreMalcevAlgebra` `P` on `A` to an `R`-submodule `S : Submodule R A`
closed under `P.mul` and `P.twist`. -/
def HomPreMalcevAlgebra.restrict (P : HomPreMalcevAlgebra R A) (S : Submodule R A)
    (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S)
    (h_twist : ∀ x ∈ S, P.twist x ∈ S) : HomPreMalcevAlgebra R S where
  mul :=
    { toFun x :=
        { toFun y := ⟨P.mul x.1 y.1, h_mul x.1 x.2 y.1 y.2⟩
          map_add' y₁ y₂ := Subtype.ext (map_add (P.mul x.1) y₁.1 y₂.1)
          map_smul' c y := Subtype.ext (map_smul (P.mul x.1) c y.1) }
      map_add' x₁ x₂ := LinearMap.ext fun y ↦ Subtype.ext (by simp [map_add])
      map_smul' c x := LinearMap.ext fun y ↦ Subtype.ext (by simp [map_smul]) }
  twist :=
    { toFun x := ⟨P.twist x.1, h_twist x.1 x.2⟩
      map_add' x₁ x₂ := Subtype.ext (map_add P.twist x₁.1 x₂.1)
      map_smul' c x := Subtype.ext (map_smul P.twist c x.1) }
  hom_pre_malcev x y z t := Subtype.ext (P.hom_pre_malcev x.1 y.1 z.1 t.1)

/-- Ambient coercion of multiplication on `P.restrict S h_mul h_twist`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.coe_restrict_mul (P : HomPreMalcevAlgebra R A)
    (S : Submodule R A) (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S)
    (h_twist : ∀ x ∈ S, P.twist x ∈ S) (x y : S) :
    ((P.restrict S h_mul h_twist).mul x y : A) = P.mul x y := by rfl

/-- Ambient coercion of twisting on `P.restrict S h_mul h_twist`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.coe_restrict_twist (P : HomPreMalcevAlgebra R A)
    (S : Submodule R A) (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S)
    (h_twist : ∀ x ∈ S, P.twist x ∈ S) (x : S) :
    ((P.restrict S h_mul h_twist).twist x : A) = P.twist x := by rfl

/-- Ambient coercion of the commutator on `P.restrict S h_mul h_twist`. -/
@[grind =] theorem HomPreMalcevAlgebra.coe_restrict_commutator (P : HomPreMalcevAlgebra R A)
    (S : Submodule R A) (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S)
    (h_twist : ∀ x ∈ S, P.twist x ∈ S) (x y : S) :
    ((P.restrict S h_mul h_twist).commutator x y : A) = P.commutator x y := by rfl

/-- Canonical inclusion `HomPreMalcevHom` from `P.restrict S h_mul h_twist` into `P`. -/
def HomPreMalcevAlgebra.subtypeHom (P : HomPreMalcevAlgebra R A) (S : Submodule R A)
    (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S)
    (h_twist : ∀ x ∈ S, P.twist x ∈ S) :
    HomPreMalcevHom (P.restrict S h_mul h_twist) P where
  toLinearMap := S.subtype
  map_mul' _ _ := rfl
  map_twist' _ := rfl

/-- Pointwise evaluation of `P.subtypeHom S h_mul h_twist`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.subtypeHom_apply (P : HomPreMalcevAlgebra R A)
    (S : Submodule R A) (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S)
    (h_twist : ∀ x ∈ S, P.twist x ∈ S) (x : S) :
    P.subtypeHom S h_mul h_twist x = (x : A) := by rfl

/-- Underlying linear map of `P.subtypeHom S h_mul h_twist`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.subtypeHom_toLinearMap (P : HomPreMalcevAlgebra R A)
    (S : Submodule R A) (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S)
    (h_twist : ∀ x ∈ S, P.twist x ∈ S) :
    (P.subtypeHom S h_mul h_twist).toLinearMap = S.subtype := by rfl

/-- Injectivity of `P.subtypeHom S h_mul h_twist`. -/
theorem HomPreMalcevAlgebra.subtypeHom_injective (P : HomPreMalcevAlgebra R A) (S : Submodule R A)
    (h_mul : ∀ x ∈ S, ∀ y ∈ S, P.mul x y ∈ S) (h_twist : ∀ x ∈ S, P.twist x ∈ S) :
    Function.Injective (P.subtypeHom S h_mul h_twist) :=
  Subtype.coe_injective

end HomPreMalcevSubalgebra

/-! ### 2. Hom-M-Dendriform Algebras Induced by $\mathcal{O}$-Operators -/

section OOperatorToMDendriform

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Private helper descending a bilinear operation `op : V →ₗ[R] V →ₗ[R] V` along a surjective
`R`-linear map `f : V →ₗ[R] B` whenever `ker f` annihilates `f (op · ·)` on both sides. -/
private noncomputable def descendBilinAlongSurjective {B : Type*} [AddCommGroup B] [Module R B]
    (f : V →ₗ[R] B) (hsurj : Function.Surjective f) (op : V →ₗ[R] V →ₗ[R] V)
    (hL : ∀ u : V, f u = 0 → ∀ v : V, f (op u v) = 0)
    (hR : ∀ v u : V, f u = 0 → f (op v u) = 0) : B →ₗ[R] B →ₗ[R] B :=
  let s : B → V := Function.surjInv hsurj
  have hs : ∀ x : B, f (s x) = x := Function.surjInv_eq hsurj
  have hwd : ∀ a₁ a₂ b₁ b₂ : V, f a₁ = f a₂ → f b₁ = f b₂ → f (op a₁ b₁) = f (op a₂ b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb
    have h1 : f (op (a₁ - a₂) b₁) = 0 := hL (a₁ - a₂) (by rw [map_sub, sub_eq_zero]; exact ha) b₁
    have h2 : f (op a₂ (b₁ - b₂)) = 0 := hR a₂ (b₁ - b₂) (by rw [map_sub, sub_eq_zero]; exact hb)
    have hsplit : f (op a₁ b₁) - f (op a₂ b₂) = f (op (a₁ - a₂) b₁) + f (op a₂ (b₁ - b₂)) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    exact sub_eq_zero.mp (by rw [hsplit, h1, h2, add_zero])
  { toFun x :=
      { toFun y := f (op (s x) (s y))
        map_add' y₁ y₂ := by
          have hy : f (s (y₁ + y₂)) = f (s y₁ + s y₂) := by rw [hs, map_add, hs, hs]
          rw [hwd (s x) (s x) (s (y₁ + y₂)) (s y₁ + s y₂) rfl hy, map_add, map_add]
        map_smul' c y := by
          have hy : f (s (c • y)) = f (c • s y) := by rw [hs, map_smul, hs]
          rw [hwd (s x) (s x) (s (c • y)) (c • s y) rfl hy, map_smul, map_smul,
            RingHom.id_apply] }
    map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
      have hx : f (s (x₁ + x₂)) = f (s x₁ + s x₂) := by rw [hs, map_add, hs, hs]
      change f (op (s (x₁ + x₂)) (s y)) = f (op (s x₁) (s y)) + f (op (s x₂) (s y))
      rw [hwd (s (x₁ + x₂)) (s x₁ + s x₂) (s y) (s y) hx rfl, map_add, LinearMap.add_apply,
        map_add]
    map_smul' c x := LinearMap.ext fun y ↦ by
      have hx : f (s (c • x)) = f (c • s x) := by rw [hs, map_smul, hs]
      change f (op (s (c • x)) (s y)) = c • f (op (s x) (s y))
      rw [hwd (s (c • x)) (c • s x) (s y) (s y) hx rfl, map_smul, LinearMap.smul_apply,
        map_smul] }

private lemma descendBilinAlongSurjective_apply {B : Type*} [AddCommGroup B] [Module R B]
    (f : V →ₗ[R] B) (hsurj : Function.Surjective f) (op : V →ₗ[R] V →ₗ[R] V)
    (hL : ∀ u : V, f u = 0 → ∀ v : V, f (op u v) = 0)
    (hR : ∀ v u : V, f u = 0 → f (op v u) = 0) (a b : V) :
    descendBilinAlongSurjective f hsurj op hL hR (f a) (f b) = f (op a b) := by
  let s : B → V := Function.surjInv hsurj
  have hs : ∀ x : B, f (s x) = x := Function.surjInv_eq hsurj
  change f (op (s (f a)) (s (f b))) = f (op a b)
  have h1 : f (op (s (f a) - a) (s (f b))) = 0 :=
    hL (s (f a) - a) (by rw [map_sub, hs, sub_self]) (s (f b))
  have h2 : f (op a (s (f b) - b)) = 0 :=
    hR a (s (f b) - b) (by rw [map_sub, hs, sub_self])
  have hsplit : f (op (s (f a)) (s (f b))) - f (op a b) =
      f (op (s (f a) - a) (s (f b))) + f (op a (s (f b) - b)) := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  exact sub_eq_zero.mp (by rw [hsplit, h1, h2, add_zero])

namespace HomPreMalcevOOperator

variable {P : HomPreMalcevAlgebra R A} {rep : HomPreMalcevRep P V}

/-- **Hom-M-dendriform algebra induced by an $\mathcal{O}$-operator**: given a Hom-pre-Malcev
representation `rep : HomPreMalcevRep P V` and `T : HomPreMalcevOOperator rep`, the operations
`a ▶ b = r(T b) a`, `a ◀ b = ℓ(T a) b`, and `β` define a `HomMDendriformAlgebra R V`. -/
def toHomMDendriformAlgebra (T : HomPreMalcevOOperator rep) : HomMDendriformAlgebra R V :=
  let lt : V →ₗ[R] V →ₗ[R] V := rep.ℓ.comp T.toLinearMap
  let rt : V →ₗ[R] V →ₗ[R] V := (rep.r.comp T.toLinearMap).flip
  have hlt : ∀ u v : V, lt u v = rep.ℓ (T u) v := fun _ _ ↦ rfl
  have hrt : ∀ u v : V, rt u v = rep.r (T v) u := fun _ _ ↦ rfl
  have htw : ∀ u : V, T (rep.β u) = P.twist (T u) := fun u ↦ (T.twist_apply u).symm
  have hdot : ∀ u v : V, T (dendDotMul lt rt u v) = P.mul (T u) (T v) :=
    fun u v ↦ (T.mul_apply u v).symm
  have hdia : ∀ u v : V, dendDiaMul lt rt u v = rep.ρ (T u) v := fun _ _ ↦ rfl
  have hbrk : ∀ u v : V, T (dendCommutator lt rt u v) = P.commutator (T u) (T v) := fun u v ↦ by
    change T (dendDotMul lt rt u v - dendDotMul lt rt v u) = P.mul (T u) (T v) - P.mul (T v) (T u)
    rw [map_sub, hdot, hdot]
  { lt := lt
    rt := rt
    twist := rep.β
    dend1 a b c d := by
      change rt (dendDiaMul lt rt (rep.β c) (dendDiaMul lt rt b a)) (rep.β (rep.β d)) -
          rt (rep.β (rep.β a)) (dendDotMul lt rt (rep.β b) (dendDotMul lt rt c d)) +
          lt (rep.β (rep.β c)) (rt (rep.β a) (dendDotMul lt rt b d)) +
          lt (rep.β (dendCommutator lt rt b c)) (rep.β (rt a d)) -
          lt (rep.β (rep.β b)) (rt (dendDiaMul lt rt c a) (rep.β d)) = 0
      simp only [hlt, hrt, hdia, htw, hdot, hbrk, ← rep.comm_twist_right_apply]
      have hskew : P.commutator (T b) (T c) = -P.commutator (T c) (T b) := by
        simp only [HomPreMalcevAlgebra.commutator_apply, neg_sub]
      rw [hskew, map_neg, map_neg, LinearMap.neg_apply, ← rep.rep2_apply (T d) (T c) (T b) a]
      abel
    dend2 a b c d := by
      change lt (rep.β (rep.β c)) (lt (rep.β a) (rt b d)) -
          rt (dendDiaMul lt rt (rep.β c) (dendDiaMul lt rt a b)) (rep.β (rep.β d)) -
          lt (rep.β (rep.β a)) (rt (rep.β b) (dendDotMul lt rt c d)) -
          rt (rep.β (dendDiaMul lt rt c b)) (rep.β (dendDotMul lt rt a d)) +
          rt (rep.β (rep.β b)) (dendDotMul lt rt (dendCommutator lt rt a c) (rep.β d)) = 0
      simp only [hlt, hrt, hdia, htw, hdot, hbrk, ← rep.comm_twist_ρ_apply]
      exact rep.rep3_apply (T d) (T c) (T a) b
    dend3 a b c d := by
      change rt (rep.β (rep.β c)) (dendDotMul lt rt (rep.β a) (dendDotMul lt rt b d)) +
          rt (dendDiaMul lt rt (dendCommutator lt rt a b) (rep.β c)) (rep.β (rep.β d)) -
          lt (rep.β (rep.β a)) (lt (rep.β b) (rt c d)) +
          rt (rep.β (dendDiaMul lt rt b c)) (rep.β (dendDotMul lt rt a d)) +
          lt (rep.β (rep.β b)) (rt (dendDiaMul lt rt a c) (rep.β d)) = 0
      simp only [hlt, hrt, hdia, htw, hdot, hbrk, ← rep.comm_twist_ρ_apply]
      exact rep.rep4_apply (T d) (T a) (T b) c
    dend4 a b c d := by
      change lt (dendCommutator lt rt (dendCommutator lt rt a b) (rep.β c)) (rep.β (rep.β d)) -
          lt (rep.β (rep.β a)) (lt (rep.β b) (lt c d)) +
          lt (rep.β (rep.β c)) (lt (rep.β a) (lt b d)) +
          lt (rep.β (dendCommutator lt rt b c)) (rep.β (lt a d)) +
          lt (rep.β (rep.β b)) (lt (dendCommutator lt rt a c) (rep.β d)) = 0
      simp only [hlt, htw, hbrk, ← rep.comm_twist_left_apply]
      have hskew : P.commutator (T a) (T c) = -P.commutator (T c) (T a) := by
        simp only [HomPreMalcevAlgebra.commutator_apply, neg_sub]
      rw [hskew, map_neg, LinearMap.neg_apply, map_neg,
        rep.map_bracket_left_apply (T a) (T b) (T c) d]
      abel }

/-- Left-pointing product `a ◀ b = ℓ(T a) b` on `T.toHomMDendriformAlgebra`. -/
@[simp, grind =] theorem toHomMDendriformAlgebra_lt_apply (T : HomPreMalcevOOperator rep)
    (a b : V) : T.toHomMDendriformAlgebra.lt a b = rep.ℓ (T a) b := by rfl

/-- Right-pointing product `a ▶ b = r(T b) a` on `T.toHomMDendriformAlgebra`. -/
@[simp, grind =] theorem toHomMDendriformAlgebra_rt_apply (T : HomPreMalcevOOperator rep)
    (a b : V) : T.toHomMDendriformAlgebra.rt a b = rep.r (T b) a := by rfl

/-- Twisting map `twist = rep.β` on `T.toHomMDendriformAlgebra`. -/
@[simp, grind =] theorem toHomMDendriformAlgebra_twist (T : HomPreMalcevOOperator rep) :
    T.toHomMDendriformAlgebra.twist = rep.β := by rfl

/-- Horizontal product `a ·_V b = ℓ(T a) b + r(T b) a` on `T.toHomMDendriformAlgebra`. -/
@[grind =] theorem toHomMDendriformAlgebra_dotMul_apply (T : HomPreMalcevOOperator rep)
    (a b : V) : T.toHomMDendriformAlgebra.dotMul a b = rep.ℓ (T a) b + rep.r (T b) a := by rfl

/-- Vertical product `a ◇_V b = ρ(T a) b` on `T.toHomMDendriformAlgebra`. -/
@[grind =] theorem toHomMDendriformAlgebra_diaMul_apply (T : HomPreMalcevOOperator rep)
    (a b : V) : T.toHomMDendriformAlgebra.diaMul a b = rep.ρ (T a) b := by rfl

/-- Commutator `[a, b]_V = ρ(T a) b - ρ(T b) a` on `T.toHomMDendriformAlgebra`. -/
@[grind =] theorem toHomMDendriformAlgebra_commutator_apply (T : HomPreMalcevOOperator rep)
    (a b : V) : T.toHomMDendriformAlgebra.commutator a b = rep.ρ (T a) b - rep.ρ (T b) a := by
  rw [HomMDendriformAlgebra.commutator_eq_diaMul_sub, toHomMDendriformAlgebra_diaMul_apply,
    toHomMDendriformAlgebra_diaMul_apply]

/-- `T` intertwines the horizontal product `dotMul` with `P.mul`. -/
@[grind =] theorem map_dotMul (T : HomPreMalcevOOperator rep) (a b : V) :
    T (T.toHomMDendriformAlgebra.dotMul a b) = P.mul (T a) (T b) := by
  rw [toHomMDendriformAlgebra_dotMul_apply, ← T.mul_apply]

/-- `T` intertwines the horizontal commutator with `P.commutator`. -/
@[grind =] theorem map_commutator (T : HomPreMalcevOOperator rep) (a b : V) :
    T (T.toHomMDendriformAlgebra.commutator a b) = P.commutator (T a) (T b) := by
  rw [HomMDendriformAlgebra.commutator_apply, map_sub, T.map_dotMul, T.map_dotMul,
    HomPreMalcevAlgebra.commutator_apply]

/-- Every $\mathcal{O}$-operator `T` is a morphism of Hom-pre-Malcev algebras from the associated
horizontal Hom-pre-Malcev algebra `T.toHomMDendriformAlgebra.horizontalPreMalcev` to `P`. -/
def horizontalPreMalcevHom (T : HomPreMalcevOOperator rep) :
    HomPreMalcevHom T.toHomMDendriformAlgebra.horizontalPreMalcev P where
  toLinearMap := T.toLinearMap
  map_mul' := T.map_dotMul
  map_twist' a := (T.twist_apply a).symm

/-- Pointwise evaluation of `T.horizontalPreMalcevHom`. -/
@[simp, grind =] theorem horizontalPreMalcevHom_apply (T : HomPreMalcevOOperator rep) (a : V) :
    T.horizontalPreMalcevHom a = T a := by rfl

/-- Underlying linear map of `T.horizontalPreMalcevHom`. -/
@[simp, grind =] theorem horizontalPreMalcevHom_toLinearMap (T : HomPreMalcevOOperator rep) :
    T.horizontalPreMalcevHom.toLinearMap = T.toLinearMap := by rfl

/-- The vertical Hom-pre-Malcev algebra of `T.toHomMDendriformAlgebra` coincides with the
Hom-pre-Malcev algebra induced by `T.toSubAdjacentOOperator` on `P.subAdjacent`. -/
theorem toHomMDendriformAlgebra_verticalPreMalcev_eq (T : HomPreMalcevOOperator rep) :
    T.toHomMDendriformAlgebra.verticalPreMalcev =
      T.toSubAdjacentOOperator.toHomPreMalcevAlgebra := by
  ext <;> rfl

/-- The image `LinearMap.range T.toLinearMap` of `T` is closed under `P.mul`. -/
theorem range_mul_mem (T : HomPreMalcevOOperator rep) :
    ∀ x ∈ LinearMap.range T.toLinearMap, ∀ y ∈ LinearMap.range T.toLinearMap,
      P.mul x y ∈ LinearMap.range T.toLinearMap := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨T.toHomMDendriformAlgebra.dotMul a b, T.map_dotMul a b⟩

/-- The image `LinearMap.range T.toLinearMap` of `T` is closed under `P.twist`. -/
theorem range_twist_mem (T : HomPreMalcevOOperator rep) :
    ∀ x ∈ LinearMap.range T.toLinearMap, P.twist x ∈ LinearMap.range T.toLinearMap := by
  rintro _ ⟨a, rfl⟩
  exact ⟨rep.β a, (T.twist_apply a).symm⟩

/-- Hom-pre-Malcev subalgebra structure on `T(V) = LinearMap.range T.toLinearMap`. -/
def rangeHomPreMalcevSubalgebra (T : HomPreMalcevOOperator rep) :
    HomPreMalcevAlgebra R (LinearMap.range T.toLinearMap) :=
  P.restrict (LinearMap.range T.toLinearMap) T.range_mul_mem T.range_twist_mem

/-- Canonical inclusion `HomPreMalcevHom` of `T.rangeHomPreMalcevSubalgebra` into `P`. -/
def rangeSubtypeHom (T : HomPreMalcevOOperator rep) :
    HomPreMalcevHom T.rangeHomPreMalcevSubalgebra P :=
  P.subtypeHom (LinearMap.range T.toLinearMap) T.range_mul_mem T.range_twist_mem

/-- Ambient coercion of multiplication on `T.rangeHomPreMalcevSubalgebra`. -/
@[simp, grind =] theorem coe_rangeHomPreMalcevSubalgebra_mul (T : HomPreMalcevOOperator rep)
    (x y : LinearMap.range T.toLinearMap) :
    ((T.rangeHomPreMalcevSubalgebra.mul x y : LinearMap.range T.toLinearMap) : A) =
      P.mul x y := by rfl

/-- Ambient coercion of twisting on `T.rangeHomPreMalcevSubalgebra`. -/
@[simp, grind =] theorem coe_rangeHomPreMalcevSubalgebra_twist (T : HomPreMalcevOOperator rep)
    (x : LinearMap.range T.toLinearMap) :
    ((T.rangeHomPreMalcevSubalgebra.twist x : LinearMap.range T.toLinearMap) : A) =
      P.twist x := by rfl

/-- Left kernel annihilation for `◀`: if `u ∈ ker T`, then `T (u ◀ v) = 0`. -/
theorem map_lt_eq_zero_of_mem_ker (T : HomPreMalcevOOperator rep) {u : V}
    (hu : u ∈ LinearMap.ker T.toLinearMap) (v : V) :
    T (T.toHomMDendriformAlgebra.lt u v) = 0 := by
  have hu' : T u = 0 := hu
  rw [toHomMDendriformAlgebra_lt_apply, hu', map_zero, LinearMap.zero_apply, map_zero]

/-- Left kernel annihilation for `▶`: if `u ∈ ker T`, then `T (u ▶ v) = 0` unconditionally
(deduced from `0 = (T u) · (T v) = T (u ◀ v) + T (u ▶ v)`). -/
theorem map_rt_eq_zero_of_mem_ker_left (T : HomPreMalcevOOperator rep) {u : V}
    (hu : u ∈ LinearMap.ker T.toLinearMap) (v : V) :
    T (T.toHomMDendriformAlgebra.rt u v) = 0 := by
  have hu' : T u = 0 := hu
  have hsum :
      T (T.toHomMDendriformAlgebra.lt u v) + T (T.toHomMDendriformAlgebra.rt u v) = 0 := by
    rw [← map_add, ← HomMDendriformAlgebra.dotMul_apply, T.map_dotMul, hu', map_zero,
      LinearMap.zero_apply]
  rw [T.map_lt_eq_zero_of_mem_ker hu v, zero_add] at hsum
  exact hsum

/-- Right kernel annihilation for `▶`: if `u ∈ ker T`, then `T (v ▶ u) = 0`. -/
theorem map_rt_eq_zero_of_mem_ker_right (T : HomPreMalcevOOperator rep) (v : V) {u : V}
    (hu : u ∈ LinearMap.ker T.toLinearMap) :
    T (T.toHomMDendriformAlgebra.rt v u) = 0 := by
  have hu' : T u = 0 := hu
  rw [toHomMDendriformAlgebra_rt_apply, hu', map_zero, LinearMap.zero_apply, map_zero]

/-- Right kernel annihilation for `◀`: if `u ∈ ker T`, then `T (v ◀ u) = 0` unconditionally
(deduced from `0 = (T v) · (T u) = T (v ◀ u) + T (v ▶ u)`). -/
theorem map_lt_eq_zero_of_mem_ker_right (T : HomPreMalcevOOperator rep) (v : V) {u : V}
    (hu : u ∈ LinearMap.ker T.toLinearMap) :
    T (T.toHomMDendriformAlgebra.lt v u) = 0 := by
  have hu' : T u = 0 := hu
  have hsum :
      T (T.toHomMDendriformAlgebra.lt v u) + T (T.toHomMDendriformAlgebra.rt v u) = 0 := by
    rw [← map_add, ← HomMDendriformAlgebra.dotMul_apply, T.map_dotMul, hu', map_zero]
  rw [T.map_rt_eq_zero_of_mem_ker_right v hu, add_zero] at hsum
  exact hsum

private noncomputable def rangeLt (T : HomPreMalcevOOperator rep) :
    LinearMap.range T.toLinearMap →ₗ[R] LinearMap.range T.toLinearMap →ₗ[R]
      LinearMap.range T.toLinearMap :=
  descendBilinAlongSurjective T.toLinearMap.rangeRestrict T.toLinearMap.surjective_rangeRestrict
    T.toHomMDendriformAlgebra.lt
    (fun _ hu v ↦ Subtype.ext (T.map_lt_eq_zero_of_mem_ker (congrArg Subtype.val hu) v))
    (fun v _ hu ↦ Subtype.ext (T.map_lt_eq_zero_of_mem_ker_right v (congrArg Subtype.val hu)))

private noncomputable def rangeRt (T : HomPreMalcevOOperator rep) :
    LinearMap.range T.toLinearMap →ₗ[R] LinearMap.range T.toLinearMap →ₗ[R]
      LinearMap.range T.toLinearMap :=
  descendBilinAlongSurjective T.toLinearMap.rangeRestrict T.toLinearMap.surjective_rangeRestrict
    T.toHomMDendriformAlgebra.rt
    (fun _ hu v ↦ Subtype.ext (T.map_rt_eq_zero_of_mem_ker_left (congrArg Subtype.val hu) v))
    (fun v _ hu ↦ Subtype.ext (T.map_rt_eq_zero_of_mem_ker_right v (congrArg Subtype.val hu)))

private lemma rangeLt_apply (T : HomPreMalcevOOperator rep) (a b : V) :
    rangeLt T (T.toLinearMap.rangeRestrict a) (T.toLinearMap.rangeRestrict b) =
      T.toLinearMap.rangeRestrict (T.toHomMDendriformAlgebra.lt a b) :=
  descendBilinAlongSurjective_apply T.toLinearMap.rangeRestrict
    T.toLinearMap.surjective_rangeRestrict T.toHomMDendriformAlgebra.lt _ _ a b

private lemma rangeRt_apply (T : HomPreMalcevOOperator rep) (a b : V) :
    rangeRt T (T.toLinearMap.rangeRestrict a) (T.toLinearMap.rangeRestrict b) =
      T.toLinearMap.rangeRestrict (T.toHomMDendriformAlgebra.rt a b) :=
  descendBilinAlongSurjective_apply T.toLinearMap.rangeRestrict
    T.toLinearMap.surjective_rangeRestrict T.toHomMDendriformAlgebra.rt _ _ a b

/-- **Unconditional induced Hom-M-dendriform algebra on `T(V) = LinearMap.range T.toLinearMap`**:
without any injectivity hypothesis on `T`, `LinearMap.range T.toLinearMap` carries a well-defined
`HomMDendriformAlgebra` structure satisfying `(T a) ◁ (T b) = T (a ◀ b)` and
`(T a) ▷ (T b) = T (a ▶ b)` with twisting map restricted from `P.twist`. -/
noncomputable def rangeHomMDendriformAlgebra (T : HomPreMalcevOOperator rep) :
    HomMDendriformAlgebra R (LinearMap.range T.toLinearMap) :=
  T.toHomMDendriformAlgebra.ofSurjective (rangeLt T) (rangeRt T)
    T.rangeHomPreMalcevSubalgebra.twist T.toLinearMap.rangeRestrict
    T.toLinearMap.surjective_rangeRestrict (rangeLt_apply T) (rangeRt_apply T)
    (fun a ↦ Subtype.ext (T.twist_apply a))

/-- Evaluation of `◁` on `T.rangeHomMDendriformAlgebra` on `rangeRestrict` images. -/
@[simp, grind =] theorem rangeHomMDendriformAlgebra_lt_rangeRestrict
    (T : HomPreMalcevOOperator rep) (a b : V) :
    T.rangeHomMDendriformAlgebra.lt (T.toLinearMap.rangeRestrict a)
        (T.toLinearMap.rangeRestrict b) =
      T.toLinearMap.rangeRestrict (T.toHomMDendriformAlgebra.lt a b) :=
  rangeLt_apply T a b

/-- Evaluation of `▷` on `T.rangeHomMDendriformAlgebra` on `rangeRestrict` images. -/
@[simp, grind =] theorem rangeHomMDendriformAlgebra_rt_rangeRestrict
    (T : HomPreMalcevOOperator rep) (a b : V) :
    T.rangeHomMDendriformAlgebra.rt (T.toLinearMap.rangeRestrict a)
        (T.toLinearMap.rangeRestrict b) =
      T.toLinearMap.rangeRestrict (T.toHomMDendriformAlgebra.rt a b) :=
  rangeRt_apply T a b

/-- Ambient evaluation of `◁` on `⟨T a, ha⟩` and `⟨T b, hb⟩` in `T.rangeHomMDendriformAlgebra`. -/
@[grind =] theorem coe_rangeHomMDendriformAlgebra_lt_mk (T : HomPreMalcevOOperator rep) (a b : V)
    (ha : T a ∈ LinearMap.range T.toLinearMap) (hb : T b ∈ LinearMap.range T.toLinearMap) :
    ((T.rangeHomMDendriformAlgebra.lt ⟨T a, ha⟩ ⟨T b, hb⟩ :
        LinearMap.range T.toLinearMap) : A) = T (T.toHomMDendriformAlgebra.lt a b) := by
  have h1 : (⟨T a, ha⟩ : LinearMap.range T.toLinearMap) = T.toLinearMap.rangeRestrict a := rfl
  have h2 : (⟨T b, hb⟩ : LinearMap.range T.toLinearMap) = T.toLinearMap.rangeRestrict b := rfl
  rw [h1, h2, T.rangeHomMDendriformAlgebra_lt_rangeRestrict]; rfl

/-- Ambient evaluation of `▷` on `⟨T a, ha⟩` and `⟨T b, hb⟩` in `T.rangeHomMDendriformAlgebra`. -/
@[grind =] theorem coe_rangeHomMDendriformAlgebra_rt_mk (T : HomPreMalcevOOperator rep) (a b : V)
    (ha : T a ∈ LinearMap.range T.toLinearMap) (hb : T b ∈ LinearMap.range T.toLinearMap) :
    ((T.rangeHomMDendriformAlgebra.rt ⟨T a, ha⟩ ⟨T b, hb⟩ :
        LinearMap.range T.toLinearMap) : A) = T (T.toHomMDendriformAlgebra.rt a b) := by
  have h1 : (⟨T a, ha⟩ : LinearMap.range T.toLinearMap) = T.toLinearMap.rangeRestrict a := rfl
  have h2 : (⟨T b, hb⟩ : LinearMap.range T.toLinearMap) = T.toLinearMap.rangeRestrict b := rfl
  rw [h1, h2, T.rangeHomMDendriformAlgebra_rt_rangeRestrict]; rfl

/-- Twisting map of `T.rangeHomMDendriformAlgebra` equals
`T.rangeHomPreMalcevSubalgebra.twist`. -/
@[simp, grind =] theorem rangeHomMDendriformAlgebra_twist (T : HomPreMalcevOOperator rep) :
    T.rangeHomMDendriformAlgebra.twist = T.rangeHomPreMalcevSubalgebra.twist := by rfl

/-- The associated horizontal Hom-pre-Malcev algebra of `T.rangeHomMDendriformAlgebra` coincides
with the Hom-pre-Malcev subalgebra `T.rangeHomPreMalcevSubalgebra` of `P`. -/
@[simp, grind =] theorem rangeHomMDendriformAlgebra_horizontalPreMalcev_eq
    (T : HomPreMalcevOOperator rep) :
    T.rangeHomMDendriformAlgebra.horizontalPreMalcev = T.rangeHomPreMalcevSubalgebra := by
  ext x y
  · obtain ⟨a, rfl⟩ := T.toLinearMap.surjective_rangeRestrict x
    obtain ⟨b, rfl⟩ := T.toLinearMap.surjective_rangeRestrict y
    simp only [HomMDendriformAlgebra.horizontalPreMalcev_mul, HomMDendriformAlgebra.dotMul_apply,
      rangeHomMDendriformAlgebra_lt_rangeRestrict, rangeHomMDendriformAlgebra_rt_rangeRestrict,
      ← map_add, coe_rangeHomPreMalcevSubalgebra_mul]
    exact T.map_dotMul a b
  · rfl

/-- `T` corestricted to its image `LinearMap.range T.toLinearMap` is a surjective morphism of
Hom-M-dendriform algebras from `T.toHomMDendriformAlgebra` to `T.rangeHomMDendriformAlgebra`. -/
noncomputable def rangeRestrictHomMDendriformHom (T : HomPreMalcevOOperator rep) :
    HomMDendriformHom T.toHomMDendriformAlgebra T.rangeHomMDendriformAlgebra where
  toLinearMap := T.toLinearMap.rangeRestrict
  map_lt' a b := (T.rangeHomMDendriformAlgebra_lt_rangeRestrict a b).symm
  map_rt' a b := (T.rangeHomMDendriformAlgebra_rt_rangeRestrict a b).symm
  map_twist' a := Subtype.ext (T.twist_apply a).symm

/-- Pointwise evaluation of `T.rangeRestrictHomMDendriformHom`. -/
@[simp, grind =] theorem rangeRestrictHomMDendriformHom_apply (T : HomPreMalcevOOperator rep)
    (a : V) : T.rangeRestrictHomMDendriformHom a = T.toLinearMap.rangeRestrict a := by rfl

/-- Underlying linear map of `T.rangeRestrictHomMDendriformHom`. -/
@[simp, grind =] theorem rangeRestrictHomMDendriformHom_toLinearMap
    (T : HomPreMalcevOOperator rep) :
    T.rangeRestrictHomMDendriformHom.toLinearMap = T.toLinearMap.rangeRestrict := by rfl

/-- Surjectivity of `T.rangeRestrictHomMDendriformHom`. -/
theorem surjective_rangeRestrictHomMDendriformHom (T : HomPreMalcevOOperator rep) :
    Function.Surjective T.rangeRestrictHomMDendriformHom :=
  T.toLinearMap.surjective_rangeRestrict

end HomPreMalcevOOperator

end OOperatorToMDendriform

/-! ### 3. Weight-Zero Rota-Baxter Operators on Hom-Pre-Malcev Algebras -/

section HomPreMalcevRotaBaxter

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Predicate asserting that `R_op : A →ₗ[R] A` is a Rota-Baxter operator of weight `0` on a
Hom-pre-Malcev algebra `P = (A, ·, α)`: `R_op ∘ α = α ∘ R_op` and
`R_op(x) · R_op(y) = R_op(R_op(x) · y + x · R_op(y))` for all `x, y : A`. -/
def IsHomPreMalcevRotaBaxter (P : HomPreMalcevAlgebra R A) (R_op : A →ₗ[R] A) : Prop :=
  R_op.comp P.twist = P.twist.comp R_op ∧
    ∀ x y : A, P.mul (R_op x) (R_op y) = R_op (P.mul (R_op x) y + P.mul x (R_op y))

/-- Definitional unfolding of `IsHomPreMalcevRotaBaxter`. -/
theorem isHomPreMalcevRotaBaxter_def (P : HomPreMalcevAlgebra R A) (R_op : A →ₗ[R] A) :
    IsHomPreMalcevRotaBaxter P R_op ↔
      R_op.comp P.twist = P.twist.comp R_op ∧
        ∀ x y : A, P.mul (R_op x) (R_op y) = R_op (P.mul (R_op x) y + P.mul x (R_op y)) := by
  rfl

/-- Bundled Rota-Baxter operator of weight `0` on a `HomPreMalcevAlgebra` `P`. -/
@[ext]
structure HomPreMalcevRotaBaxter (P : HomPreMalcevAlgebra R A) where
  /-- Underlying `R`-linear endomorphism `A →ₗ[R] A`. -/
  toLinearMap : A →ₗ[R] A
  /-- Twist commutation `R_op ∘ α = α ∘ R_op`. -/
  comm_twist : toLinearMap.comp P.twist = P.twist.comp toLinearMap
  /-- Weight-zero Rota-Baxter identity `R_op(x) · R_op(y) = R_op(R_op(x) · y + x · R_op(y))`. -/
  rota_baxter :
    ∀ x y : A, P.mul (toLinearMap x) (toLinearMap y) =
      toLinearMap (P.mul (toLinearMap x) y + P.mul x (toLinearMap y))

/-- **Characterization of Rota-Baxter operators via the regular representation**: on any
multiplicative `HomPreMalcevAlgebra` `P`, a linear map `R_op : A →ₗ[R] A` is a weight-zero
Rota-Baxter operator if and only if it is an $\mathcal{O}$-operator associated to
`P.regularRep hm`. -/
theorem isHomPreMalcevRotaBaxter_iff_oOperator_regular {P : HomPreMalcevAlgebra R A}
    (hm : P.IsMultiplicative) (R_op : A →ₗ[R] A) :
    IsHomPreMalcevRotaBaxter P R_op ↔ IsHomPreMalcevOOperator (P.regularRep hm) R_op := by
  rw [isHomPreMalcevRotaBaxter_def, isHomPreMalcevOOperator_def]; rfl

namespace HomPreMalcevRotaBaxter

variable {P : HomPreMalcevAlgebra R A}

/-- `FunLike` instance on `HomPreMalcevRotaBaxter`. -/
instance instFunLike : FunLike (HomPreMalcevRotaBaxter P) A A where
  coe R_op := R_op.toLinearMap
  coe_injective R₁ R₂ h := by ext x; exact congrFun h x

/-- `LinearMapClass` instance on `HomPreMalcevRotaBaxter`. -/
instance instLinearMapClass : LinearMapClass (HomPreMalcevRotaBaxter P) R A A where
  map_add R_op := R_op.toLinearMap.map_add
  map_smulₛₗ R_op := R_op.toLinearMap.map_smul

/-- Coercion of `R_op.toLinearMap` to a function. -/
@[simp, grind =] theorem coe_toLinearMap (R_op : HomPreMalcevRotaBaxter P) :
    (R_op.toLinearMap : A → A) = R_op := by rfl

/-- Pointwise twist commutation `R_op (α x) = α (R_op x)`. -/
@[simp, grind =] theorem map_twist (R_op : HomPreMalcevRotaBaxter P) (x : A) :
    R_op (P.twist x) = P.twist (R_op x) :=
  LinearMap.congr_fun R_op.comm_twist x

/-- Pointwise Rota-Baxter identity `(R_op x) · (R_op y) = R_op ((R_op x) · y + x · (R_op y))`. -/
@[grind =] theorem mul_apply (R_op : HomPreMalcevRotaBaxter P) (x y : A) :
    P.mul (R_op x) (R_op y) = R_op (P.mul (R_op x) y + P.mul x (R_op y)) :=
  R_op.rota_baxter x y

/-- Every bundled `HomPreMalcevRotaBaxter` satisfies `IsHomPreMalcevRotaBaxter`. -/
theorem isHomPreMalcevRotaBaxter (R_op : HomPreMalcevRotaBaxter P) :
    IsHomPreMalcevRotaBaxter P R_op.toLinearMap :=
  ⟨R_op.comm_twist, R_op.rota_baxter⟩

/-- Bundled $\mathcal{O}$-operator on `P.regularRep hm` associated to `R_op` when `P` is
multiplicative. -/
def toOOperator (R_op : HomPreMalcevRotaBaxter P) (hm : P.IsMultiplicative) :
    HomPreMalcevOOperator (P.regularRep hm) where
  toLinearMap := R_op.toLinearMap
  comm_twist := R_op.comm_twist
  map_mul_eq := R_op.rota_baxter

/-- Pointwise evaluation of `R_op.toOOperator hm`. -/
@[simp, grind =] theorem toOOperator_apply (R_op : HomPreMalcevRotaBaxter P)
    (hm : P.IsMultiplicative) (x : A) : R_op.toOOperator hm x = R_op x := by rfl

/-- Underlying linear map of `R_op.toOOperator hm`. -/
@[simp, grind =] theorem toOOperator_toLinearMap (R_op : HomPreMalcevRotaBaxter P)
    (hm : P.IsMultiplicative) : (R_op.toOOperator hm).toLinearMap = R_op.toLinearMap := by rfl

/-- Canonical equivalence between `HomPreMalcevRotaBaxter P` and
`HomPreMalcevOOperator (P.regularRep hm)` for a multiplicative `HomPreMalcevAlgebra` `P`. -/
def equivOOperator (hm : P.IsMultiplicative) :
    HomPreMalcevRotaBaxter P ≃ HomPreMalcevOOperator (P.regularRep hm) where
  toFun R_op := R_op.toOOperator hm
  invFun T :=
    { toLinearMap := T.toLinearMap, comm_twist := T.comm_twist, rota_baxter := T.map_mul_eq }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Unconditional Hom-M-dendriform algebra from a Rota-Baxter operator**: for *any*
`HomPreMalcevAlgebra` `P = (A, ·, α)` (without requiring multiplicativity of `P`) and any
`R_op : HomPreMalcevRotaBaxter P`, the operations `x ▶ y = x · R_op(y)` and `x ◀ y = R_op(x) · y`
with `α` form a `HomMDendriformAlgebra R A`. -/
def toHomMDendriformAlgebra (R_op : HomPreMalcevRotaBaxter P) : HomMDendriformAlgebra R A :=
  let lt : A →ₗ[R] A →ₗ[R] A := P.mul.comp R_op.toLinearMap
  let rt : A →ₗ[R] A →ₗ[R] A := (P.mul.flip.comp R_op.toLinearMap).flip
  have hlt : ∀ u v : A, lt u v = P.mul (R_op u) v := fun _ _ ↦ rfl
  have hrt : ∀ u v : A, rt u v = P.mul u (R_op v) := fun _ _ ↦ rfl
  have hdot : ∀ u v : A, R_op (dendDotMul lt rt u v) = P.mul (R_op u) (R_op v) :=
    fun u v ↦ (R_op.mul_apply u v).symm
  have hdia : ∀ u v : A, dendDiaMul lt rt u v = P.mul (R_op u) v - P.mul v (R_op u) :=
    fun _ _ ↦ rfl
  have hbrk : ∀ u v : A, R_op (dendCommutator lt rt u v) = P.mul (R_op u) (R_op v) -
      P.mul (R_op v) (R_op u) := fun u v ↦ by
    change R_op (dendDotMul lt rt u v - dendDotMul lt rt v u) = _
    rw [map_sub, hdot, hdot]
  { lt := lt
    rt := rt
    twist := P.twist
    dend1 a b c d := by
      have h0 := P.hom_pre_malcev a (R_op b) (R_op c) (R_op d)
      change rt (dendDiaMul lt rt (P.twist c) (dendDiaMul lt rt b a)) (P.twist (P.twist d)) -
          rt (P.twist (P.twist a)) (dendDotMul lt rt (P.twist b) (dendDotMul lt rt c d)) +
          lt (P.twist (P.twist c)) (rt (P.twist a) (dendDotMul lt rt b d)) +
          lt (P.twist (dendCommutator lt rt b c)) (P.twist (rt a d)) -
          lt (P.twist (P.twist b)) (rt (dendDiaMul lt rt c a) (P.twist d)) = 0
      simp only [hlt, hrt, hdia, R_op.map_twist, hdot, hbrk]
      simp only [map_sub, LinearMap.sub_apply] at h0 ⊢
      rw [← h0]; abel
    dend2 a b c d := by
      have h0 := P.hom_pre_malcev (R_op a) b (R_op c) (R_op d)
      change lt (P.twist (P.twist c)) (lt (P.twist a) (rt b d)) -
          rt (dendDiaMul lt rt (P.twist c) (dendDiaMul lt rt a b)) (P.twist (P.twist d)) -
          lt (P.twist (P.twist a)) (rt (P.twist b) (dendDotMul lt rt c d)) -
          rt (P.twist (dendDiaMul lt rt c b)) (P.twist (dendDotMul lt rt a d)) +
          rt (P.twist (P.twist b)) (dendDotMul lt rt (dendCommutator lt rt a c) (P.twist d)) = 0
      simp only [hlt, hrt, hdia, R_op.map_twist, hdot, hbrk]
      simp only [map_sub, LinearMap.sub_apply] at h0 ⊢
      rw [← h0]; abel
    dend3 a b c d := by
      have h0 := P.hom_pre_malcev (R_op a) (R_op b) c (R_op d)
      change rt (P.twist (P.twist c)) (dendDotMul lt rt (P.twist a) (dendDotMul lt rt b d)) +
          rt (dendDiaMul lt rt (dendCommutator lt rt a b) (P.twist c)) (P.twist (P.twist d)) -
          lt (P.twist (P.twist a)) (lt (P.twist b) (rt c d)) +
          rt (P.twist (dendDiaMul lt rt b c)) (P.twist (dendDotMul lt rt a d)) +
          lt (P.twist (P.twist b)) (rt (dendDiaMul lt rt a c) (P.twist d)) = 0
      simp only [hlt, hrt, hdia, R_op.map_twist, hdot, hbrk]
      simp only [map_sub, LinearMap.sub_apply] at h0 ⊢
      rw [← h0]; abel
    dend4 a b c d := by
      have h0 := P.hom_pre_malcev (R_op a) (R_op b) (R_op c) d
      change lt (dendCommutator lt rt (dendCommutator lt rt a b) (P.twist c))
            (P.twist (P.twist d)) -
          lt (P.twist (P.twist a)) (lt (P.twist b) (lt c d)) +
          lt (P.twist (P.twist c)) (lt (P.twist a) (lt b d)) +
          lt (P.twist (dendCommutator lt rt b c)) (P.twist (lt a d)) +
          lt (P.twist (P.twist b)) (lt (dendCommutator lt rt a c) (P.twist d)) = 0
      simp only [hlt, R_op.map_twist, hbrk]
      simp only [map_sub, LinearMap.sub_apply] at h0 ⊢
      rw [← h0]; abel }

/-- Left-pointing product `x ◀ y = (R_op x) · y` on `R_op.toHomMDendriformAlgebra`. -/
@[simp, grind =] theorem toHomMDendriformAlgebra_lt_apply (R_op : HomPreMalcevRotaBaxter P)
    (x y : A) : R_op.toHomMDendriformAlgebra.lt x y = P.mul (R_op x) y := by rfl

/-- Right-pointing product `x ▶ y = x · (R_op y)` on `R_op.toHomMDendriformAlgebra`. -/
@[simp, grind =] theorem toHomMDendriformAlgebra_rt_apply (R_op : HomPreMalcevRotaBaxter P)
    (x y : A) : R_op.toHomMDendriformAlgebra.rt x y = P.mul x (R_op y) := by rfl

/-- Twisting map `twist = P.twist` on `R_op.toHomMDendriformAlgebra`. -/
@[simp, grind =] theorem toHomMDendriformAlgebra_twist (R_op : HomPreMalcevRotaBaxter P) :
    R_op.toHomMDendriformAlgebra.twist = P.twist := by rfl

/-- Horizontal product `x ·_R y = (R_op x) · y + x · (R_op y)` on
`R_op.toHomMDendriformAlgebra`. -/
@[grind =] theorem toHomMDendriformAlgebra_dotMul_apply (R_op : HomPreMalcevRotaBaxter P)
    (x y : A) :
    R_op.toHomMDendriformAlgebra.dotMul x y = P.mul (R_op x) y + P.mul x (R_op y) := by rfl

/-- Vertical product `x ◇_R y = [R_op x, y]` on `R_op.toHomMDendriformAlgebra`. -/
@[grind =] theorem toHomMDendriformAlgebra_diaMul_apply (R_op : HomPreMalcevRotaBaxter P)
    (x y : A) : R_op.toHomMDendriformAlgebra.diaMul x y = P.commutator (R_op x) y := by rfl

/-- Every `R_op : HomPreMalcevRotaBaxter P` is a `HomPreMalcevHom` from
`R_op.toHomMDendriformAlgebra.horizontalPreMalcev` to `P`. -/
def horizontalPreMalcevHom (R_op : HomPreMalcevRotaBaxter P) :
    HomPreMalcevHom R_op.toHomMDendriformAlgebra.horizontalPreMalcev P where
  toLinearMap := R_op.toLinearMap
  map_mul' x y := (R_op.mul_apply x y).symm
  map_twist' := R_op.map_twist

/-- Pointwise evaluation of `R_op.horizontalPreMalcevHom`. -/
@[simp, grind =] theorem horizontalPreMalcevHom_apply (R_op : HomPreMalcevRotaBaxter P) (x : A) :
    R_op.horizontalPreMalcevHom x = R_op x := by rfl

/-- When `P` is multiplicative, `R_op.toHomMDendriformAlgebra` agrees identically with the
$\mathcal{O}$-operator construction `(R_op.toOOperator hm).toHomMDendriformAlgebra`. -/
theorem toHomMDendriformAlgebra_eq_oOperator (R_op : HomPreMalcevRotaBaxter P)
    (hm : P.IsMultiplicative) :
    R_op.toHomMDendriformAlgebra = (R_op.toOOperator hm).toHomMDendriformAlgebra := by
  ext <;> rfl

end HomPreMalcevRotaBaxter

end HomPreMalcevRotaBaxter

/-! ### 4. Compatible Hom-M-Dendriform Algebras and Invertible $\mathcal{O}$-Operators -/

section CompatibleAndInvertibleOOp

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Compatibility predicate asserting that a `HomMDendriformAlgebra` `D` on `A` recovers the
`HomPreMalcevAlgebra` `P` on `A` as its associated horizontal Hom-pre-Malcev algebra
(`D.horizontalPreMalcev = P`, i.e., `x ◀ y + x ▶ y = x · y` and `D.twist = P.twist`). -/
def HomMDendriformAlgebra.IsCompatible (D : HomMDendriformAlgebra R A)
    (P : HomPreMalcevAlgebra R A) : Prop :=
  D.horizontalPreMalcev = P

/-- Definitional unfolding of `HomMDendriformAlgebra.IsCompatible`. -/
theorem HomMDendriformAlgebra.isCompatible_def (D : HomMDendriformAlgebra R A)
    (P : HomPreMalcevAlgebra R A) :
    D.IsCompatible P ↔ D.horizontalPreMalcev = P := by rfl

/-- Characterization of `D.IsCompatible P` via `D.dotMul = P.mul` and `D.twist = P.twist`. -/
@[simp, grind =] theorem HomMDendriformAlgebra.isCompatible_iff (D : HomMDendriformAlgebra R A)
    (P : HomPreMalcevAlgebra R A) :
    D.IsCompatible P ↔ D.dotMul = P.mul ∧ D.twist = P.twist := by
  rw [isCompatible_def, HomPreMalcevAlgebra.ext_iff, horizontalPreMalcev_mul,
    horizontalPreMalcev_twist]

/-- Every `HomMDendriformAlgebra` is compatible with its own `horizontalPreMalcev` algebra. -/
theorem HomMDendriformAlgebra.isCompatible_horizontalPreMalcev (D : HomMDendriformAlgebra R A) :
    D.IsCompatible D.horizontalPreMalcev := by rfl

namespace HomMDendriformAlgebra.IsCompatible

variable {D : HomMDendriformAlgebra R A} {P : HomPreMalcevAlgebra R A}

/-- Underlying `horizontalPreMalcev` equality of `h : D.IsCompatible P`. -/
theorem horizontalPreMalcev_eq (h : D.IsCompatible P) : D.horizontalPreMalcev = P := by exact h

/-- Bilinear product equality `D.dotMul = P.mul` from `h : D.IsCompatible P`. -/
theorem dotMul_eq (h : D.IsCompatible P) : D.dotMul = P.mul :=
  (D.isCompatible_iff P |>.mp h).1

/-- Pointwise horizontal decomposition `x ◀ y + x ▶ y = x · y` from `h : D.IsCompatible P`. -/
theorem dotMul_apply (h : D.IsCompatible P) (x y : A) :
    D.lt x y + D.rt x y = P.mul x y :=
  congrArg (fun m : A →ₗ[R] A →ₗ[R] A ↦ m x y) h.dotMul_eq

/-- Twist equality `D.twist = P.twist` from `h : D.IsCompatible P`. -/
theorem twist_eq (h : D.IsCompatible P) : D.twist = P.twist :=
  (D.isCompatible_iff P |>.mp h).2

/-- Pointwise twist equality `D.twist x = P.twist x` from `h : D.IsCompatible P`. -/
theorem twist_apply (h : D.IsCompatible P) (x : A) : D.twist x = P.twist x :=
  congrArg (fun f : A →ₗ[R] A ↦ f x) h.twist_eq

/-- Equality of sub-adjacent Hom-Malcev algebras `D.subAdjacent = P.subAdjacent` from
`h : D.IsCompatible P`. -/
theorem subAdjacent_eq (h : D.IsCompatible P) : D.subAdjacent = P.subAdjacent :=
  congrArg HomPreMalcevAlgebra.subAdjacent h.horizontalPreMalcev_eq

/-- Multiplicativity of `D` implies multiplicativity of `P` when `D.IsCompatible P`. -/
theorem isMultiplicative_preMalcev (h : D.IsCompatible P) (hm : D.IsMultiplicative) :
    P.IsMultiplicative := by
  intro x y
  rw [← h.dotMul_eq, ← h.twist_eq]
  exact D.isMultiplicative_dotMul hm x y

end HomMDendriformAlgebra.IsCompatible

/-- **Multiplicativity obstruction for surjective $\mathcal{O}$-operators**: if a Hom-pre-Malcev
algebra `P` admits a surjective $\mathcal{O}$-operator `T : HomPreMalcevOOperator rep` on *any*
representation `rep : HomPreMalcevRep P V`, then `P` is necessarily multiplicative. -/
theorem HomPreMalcevOOperator.isMultiplicative_of_surjective {P : HomPreMalcevAlgebra R A}
    {rep : HomPreMalcevRep P V} (T : HomPreMalcevOOperator rep) (hsurj : Function.Surjective T) :
    P.IsMultiplicative := by
  intro x y
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  rw [T.mul_apply, T.twist_apply, map_add, ← rep.comm_twist_left_apply,
    ← rep.comm_twist_right_apply, T.twist_apply a, T.twist_apply b, ← T.mul_apply]

/-- Bundled `HomPreMalcevOOperator` built from an `R`-linear equivalence `e : V ≃ₗ[R] A`
satisfying `IsHomPreMalcevOOperator rep e.toLinearMap`. -/
def HomPreMalcevOOperator.ofEquiv {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V)
    (e : V ≃ₗ[R] A) (hO : IsHomPreMalcevOOperator rep e.toLinearMap) :
    HomPreMalcevOOperator rep where
  toLinearMap := e.toLinearMap
  comm_twist := hO.1
  map_mul_eq := hO.2

/-- Pointwise evaluation of `HomPreMalcevOOperator.ofEquiv`. -/
@[simp, grind =] theorem HomPreMalcevOOperator.ofEquiv_apply {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A) (hO : IsHomPreMalcevOOperator rep e.toLinearMap)
    (v : V) : HomPreMalcevOOperator.ofEquiv rep e hO v = e v := by rfl

/-- **Compatible Hom-M-dendriform algebra from an invertible $\mathcal{O}$-operator**: given
`rep : HomPreMalcevRep P V` and a linear equivalence `e : V ≃ₗ[R] A` satisfying
`IsHomPreMalcevOOperator rep e.toLinearMap`, the operations `x ▶ y = e (rep.r y (e.symm x))` and
`x ◀ y = e (rep.ℓ x (e.symm y))` with `P.twist` form a `HomMDendriformAlgebra R A`. -/
def HomPreMalcevOOperator.compatibleOfEquiv {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) : HomMDendriformAlgebra R A :=
  let T := HomPreMalcevOOperator.ofEquiv rep e hO
  let lt' : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.compr₂ (LinearMap.compl₂ rep.ℓ e.symm.toLinearMap) e.toLinearMap
  let rt' : A →ₗ[R] A →ₗ[R] A :=
    (LinearMap.compr₂ (LinearMap.compl₂ rep.r e.symm.toLinearMap) e.toLinearMap).flip
  T.toHomMDendriformAlgebra.ofSurjective lt' rt' P.twist e.toLinearMap e.surjective
    (fun a b ↦ by
      change e (rep.ℓ (e a) (e.symm (e b))) = e (rep.ℓ (e a) b); rw [e.symm_apply_apply])
    (fun a b ↦ by
      change e (rep.r (e b) (e.symm (e a))) = e (rep.r (e b) a); rw [e.symm_apply_apply])
    (fun a ↦ T.twist_apply a)

/-- Left-pointing product `x ◀ y = e (rep.ℓ x (e.symm y))` on `compatibleOfEquiv rep e hO`. -/
@[simp, grind =] theorem HomPreMalcevOOperator.compatibleOfEquiv_lt_apply
    {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) (x y : A) :
    (HomPreMalcevOOperator.compatibleOfEquiv rep e hO).lt x y = e (rep.ℓ x (e.symm y)) := by rfl

/-- Right-pointing product `x ▶ y = e (rep.r y (e.symm x))` on `compatibleOfEquiv rep e hO`. -/
@[simp, grind =] theorem HomPreMalcevOOperator.compatibleOfEquiv_rt_apply
    {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) (x y : A) :
    (HomPreMalcevOOperator.compatibleOfEquiv rep e hO).rt x y = e (rep.r y (e.symm x)) := by rfl

/-- Twisting map `twist = P.twist` on `compatibleOfEquiv rep e hO`. -/
@[simp, grind =] theorem HomPreMalcevOOperator.compatibleOfEquiv_twist
    {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) :
    (HomPreMalcevOOperator.compatibleOfEquiv rep e hO).twist = P.twist := by rfl

/-- `HomPreMalcevOOperator.compatibleOfEquiv rep e hO` is compatible with `P`. -/
theorem HomPreMalcevOOperator.compatibleOfEquiv_isCompatible {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) :
    (HomPreMalcevOOperator.compatibleOfEquiv rep e hO).IsCompatible P := by
  rw [HomMDendriformAlgebra.isCompatible_iff]
  refine ⟨LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_, rfl⟩
  simp only [HomMDendriformAlgebra.dotMul_apply, compatibleOfEquiv_lt_apply,
    compatibleOfEquiv_rt_apply, ← map_add]
  have hmul := hO.2 (e.symm x) (e.symm y)
  simpa only [LinearEquiv.coe_coe, e.apply_symm_apply] using hmul.symm

/-- `HomPreMalcevOOperator.compatibleOfEquiv rep e hO` is automatically multiplicative. -/
theorem HomPreMalcevOOperator.compatibleOfEquiv_isMultiplicative {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) :
    (HomPreMalcevOOperator.compatibleOfEquiv rep e hO).IsMultiplicative := by
  have htw_symm : ∀ z : A, e.symm (P.twist z) = rep.β (e.symm z) := fun z ↦
    e.injective (by
      have hz := LinearMap.congr_fun hO.1 (e.symm z)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] using hz.symm)
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [compatibleOfEquiv_twist, compatibleOfEquiv_lt_apply]
    have hx := LinearMap.congr_fun hO.1 (rep.ℓ x (e.symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
    rw [← hx, ← rep.comm_twist_left_apply, htw_symm]
  · simp only [compatibleOfEquiv_twist, compatibleOfEquiv_rt_apply]
    have hy := LinearMap.congr_fun hO.1 (rep.r y (e.symm x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hy
    rw [← hy, ← rep.comm_twist_right_apply, htw_symm]

/-- Any Hom-pre-Malcev algebra admitting an invertible $\mathcal{O}$-operator is
multiplicative. -/
theorem HomPreMalcevOOperator.isMultiplicative_of_invertible_oOperator
    {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) : P.IsMultiplicative :=
  (HomPreMalcevOOperator.ofEquiv rep e hO).isMultiplicative_of_surjective e.surjective

/-- Morphism of Hom-M-dendriform algebras `(ofEquiv rep e hO).toHomMDendriformAlgebra →
compatibleOfEquiv rep e hO` realized by `e`. -/
def HomPreMalcevOOperator.compatibleOfEquivHom {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (e : V ≃ₗ[R] A)
    (hO : IsHomPreMalcevOOperator rep e.toLinearMap) :
    HomMDendriformHom (HomPreMalcevOOperator.ofEquiv rep e hO).toHomMDendriformAlgebra
      (HomPreMalcevOOperator.compatibleOfEquiv rep e hO) where
  toLinearMap := e.toLinearMap
  map_lt' a b := by
    simp only [LinearEquiv.coe_coe, toHomMDendriformAlgebra_lt_apply, ofEquiv_apply,
      compatibleOfEquiv_lt_apply, e.symm_apply_apply]
  map_rt' a b := by
    simp only [LinearEquiv.coe_coe, toHomMDendriformAlgebra_rt_apply, ofEquiv_apply,
      compatibleOfEquiv_rt_apply, e.symm_apply_apply]
  map_twist' a := LinearMap.congr_fun hO.1 a

/-- **Bimodule representation `(A, L_◀, R_▶, α)` of `P`** induced by a compatible multiplicative
`HomMDendriformAlgebra` `D` on `A`. -/
def HomMDendriformAlgebra.compatibleHomPreMalcevRep {P : HomPreMalcevAlgebra R A}
    (D : HomMDendriformAlgebra R A) (hcompat : D.IsCompatible P) (hm : D.IsMultiplicative) :
    HomPreMalcevRep P A :=
  (D.toHorizontalHomPreMalcevRep hm).compHom
    { toLinearMap := LinearMap.id
      map_mul' x y := (hcompat.dotMul_apply x y).symm
      map_twist' x := (hcompat.twist_apply x).symm }

/-- Pointwise left action `(D.compatibleHomPreMalcevRep hcompat hm).ℓ x y = x ◀ y`. -/
@[simp, grind =] theorem HomMDendriformAlgebra.compatibleHomPreMalcevRep_ℓ_apply
    {P : HomPreMalcevAlgebra R A} (D : HomMDendriformAlgebra R A) (hcompat : D.IsCompatible P)
    (hm : D.IsMultiplicative) (x y : A) :
    (D.compatibleHomPreMalcevRep hcompat hm).ℓ x y = D.lt x y := by rfl

/-- Pointwise right action `(D.compatibleHomPreMalcevRep hcompat hm).r x y = y ▶ x`. -/
@[simp, grind =] theorem HomMDendriformAlgebra.compatibleHomPreMalcevRep_r_apply
    {P : HomPreMalcevAlgebra R A} (D : HomMDendriformAlgebra R A) (hcompat : D.IsCompatible P)
    (hm : D.IsMultiplicative) (x y : A) :
    (D.compatibleHomPreMalcevRep hcompat hm).r x y = D.rt y x := by rfl

/-- Twist map `(D.compatibleHomPreMalcevRep hcompat hm).β = D.twist`. -/
@[simp, grind =] theorem HomMDendriformAlgebra.compatibleHomPreMalcevRep_β
    {P : HomPreMalcevAlgebra R A} (D : HomMDendriformAlgebra R A) (hcompat : D.IsCompatible P)
    (hm : D.IsMultiplicative) :
    (D.compatibleHomPreMalcevRep hcompat hm).β = D.twist := by rfl

/-- On any compatible multiplicative `HomMDendriformAlgebra` `D`, `LinearEquiv.refl R A` is an
invertible $\mathcal{O}$-operator on `P` for `D.compatibleHomPreMalcevRep hcompat hm`. -/
theorem HomMDendriformAlgebra.isHomPreMalcevOOperator_id {P : HomPreMalcevAlgebra R A}
    (D : HomMDendriformAlgebra R A) (hcompat : D.IsCompatible P) (hm : D.IsMultiplicative) :
    IsHomPreMalcevOOperator (D.compatibleHomPreMalcevRep hcompat hm)
      (LinearEquiv.refl R A).toLinearMap :=
  ⟨LinearMap.ext fun x ↦ hcompat.twist_apply x, fun a b ↦ (hcompat.dotMul_apply a b).symm⟩

/-- Bundled identity $\mathcal{O}$-operator `id : A → A` associated to
`D.compatibleHomPreMalcevRep hcompat hm`. -/
def HomMDendriformAlgebra.idOOperator {P : HomPreMalcevAlgebra R A}
    (D : HomMDendriformAlgebra R A) (hcompat : D.IsCompatible P) (hm : D.IsMultiplicative) :
    HomPreMalcevOOperator (D.compatibleHomPreMalcevRep hcompat hm) :=
  HomPreMalcevOOperator.ofEquiv (D.compatibleHomPreMalcevRep hcompat hm) (LinearEquiv.refl R A)
    (D.isHomPreMalcevOOperator_id hcompat hm)

/-- **Invertible $\mathcal{O}$-operator characterization of compatible multiplicative
Hom-M-dendriform algebras (same-carrier form)**: a Hom-pre-Malcev algebra `P` on `A` admits a
compatible multiplicative `HomMDendriformAlgebra` structure if and only if `P` admits an
invertible $\mathcal{O}$-operator on a representation on `A`. -/
theorem exists_compatible_multiplicative_homMDendriform_iff_invertible_oOperator
    (P : HomPreMalcevAlgebra R A) :
    (∃ D : HomMDendriformAlgebra R A, D.IsCompatible P ∧ D.IsMultiplicative) ↔
      ∃ (rep : HomPreMalcevRep P A) (e : A ≃ₗ[R] A),
        IsHomPreMalcevOOperator rep e.toLinearMap :=
  ⟨fun ⟨D, hcompat, hm⟩ ↦
    ⟨D.compatibleHomPreMalcevRep hcompat hm, LinearEquiv.refl R A,
      D.isHomPreMalcevOOperator_id hcompat hm⟩,
    fun ⟨rep, e, hO⟩ ↦
      ⟨HomPreMalcevOOperator.compatibleOfEquiv rep e hO,
        HomPreMalcevOOperator.compatibleOfEquiv_isCompatible rep e hO,
        HomPreMalcevOOperator.compatibleOfEquiv_isMultiplicative rep e hO⟩⟩

/-- **Invertible $\mathcal{O}$-operator characterization of compatible multiplicative
Hom-M-dendriform algebras (general representation module form)**: `P` admits a compatible
multiplicative `HomMDendriformAlgebra` structure if and only if there exists an `R`-module `V`,
a representation `rep : HomPreMalcevRep P V`, and a linear isomorphism `e : V ≃ₗ[R] A` which is
an $\mathcal{O}$-operator for `rep`. -/
theorem exists_compatible_multiplicative_homMDendriform_iff_exists_module_invertible_oOperator
    (P : HomPreMalcevAlgebra R A) :
    (∃ D : HomMDendriformAlgebra R A, D.IsCompatible P ∧ D.IsMultiplicative) ↔
      ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module R V) (rep : HomPreMalcevRep P V)
        (e : V ≃ₗ[R] A), IsHomPreMalcevOOperator rep e.toLinearMap :=
  ⟨fun ⟨D, hcompat, hm⟩ ↦
    ⟨A, inferInstance, inferInstance, D.compatibleHomPreMalcevRep hcompat hm,
      LinearEquiv.refl R A, D.isHomPreMalcevOOperator_id hcompat hm⟩,
    fun ⟨_, _, _, rep, e, hO⟩ ↦
      ⟨HomPreMalcevOOperator.compatibleOfEquiv rep e hO,
        HomPreMalcevOOperator.compatibleOfEquiv_isCompatible rep e hO,
        HomPreMalcevOOperator.compatibleOfEquiv_isMultiplicative rep e hO⟩⟩

end CompatibleAndInvertibleOOp

/-! ### 5. Commuting Rota-Baxter Operators on Hom-Malcev Algebras -/

section CommutingRotaBaxter

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

namespace HomMalcevRotaBaxter

variable {H : HomMalcevAlgebra R A}

/-- **Two commuting Rota-Baxter operators on a Hom-Malcev algebra**: if `R₁` and `R₂` are
commuting weight-zero Rota-Baxter operators on `H = (A, [-,-], α)`, then `R₂` is a weight-zero
Rota-Baxter operator on `R₁.toHomPreMalcevAlgebra` (`x · y = [R₁(x), y]`), without requiring
multiplicativity of `H`. -/
theorem isHomPreMalcevRotaBaxter_of_commute (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    IsHomPreMalcevRotaBaxter R₁.toHomPreMalcevAlgebra R₂.toLinearMap := by
  refine ⟨R₂.comm_twist, fun x y ↦ ?_⟩
  have hx : R₁.toLinearMap (R₂.toLinearMap x) = R₂.toLinearMap (R₁.toLinearMap x) :=
    LinearMap.congr_fun hcomm x
  change H.bracket (R₁.toLinearMap (R₂.toLinearMap x)) (R₂.toLinearMap y) =
    R₂.toLinearMap (H.bracket (R₁.toLinearMap (R₂.toLinearMap x)) y +
      H.bracket (R₁.toLinearMap x) (R₂.toLinearMap y))
  rw [hx]
  exact R₂.rota_baxter (R₁.toLinearMap x) y

/-- Bundled `HomPreMalcevRotaBaxter` on `R₁.toHomPreMalcevAlgebra` induced by a commuting
`HomMalcevRotaBaxter` `R₂`. -/
def commutingToHomPreMalcevRotaBaxter (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    HomPreMalcevRotaBaxter R₁.toHomPreMalcevAlgebra where
  toLinearMap := R₂.toLinearMap
  comm_twist := R₂.comm_twist
  rota_baxter := (isHomPreMalcevRotaBaxter_of_commute R₁ R₂ hcomm).2

/-- Pointwise evaluation of `commutingToHomPreMalcevRotaBaxter R₁ R₂ hcomm`. -/
@[simp, grind =] theorem commutingToHomPreMalcevRotaBaxter_apply (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x : A) :
    commutingToHomPreMalcevRotaBaxter R₁ R₂ hcomm x = R₂.toLinearMap x := by rfl

/-- Underlying linear map of `commutingToHomPreMalcevRotaBaxter R₁ R₂ hcomm`. -/
@[simp, grind =] theorem commutingToHomPreMalcevRotaBaxter_toLinearMap
    (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    (commutingToHomPreMalcevRotaBaxter R₁ R₂ hcomm).toLinearMap = R₂.toLinearMap := by rfl

/-- **Hom-M-dendriform algebra from two commuting Rota-Baxter operators**: given commuting
`R₁, R₂ : HomMalcevRotaBaxter H`, the operations `x ▶ y = [R₁(x), R₂(y)]` and
`x ◀ y = [R₁(R₂(x)), y]` with `H.twist` form a `HomMDendriformAlgebra R A`. -/
def commutingToHomMDendriform (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    HomMDendriformAlgebra R A :=
  (commutingToHomPreMalcevRotaBaxter R₁ R₂ hcomm).toHomMDendriformAlgebra

/-- Right-pointing product `x ▶ y = [R₁(x), R₂(y)]` on `commutingToHomMDendriform R₁ R₂ hcomm`. -/
@[simp, grind =] theorem commutingToHomMDendriform_rt_apply (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x y : A) :
    (commutingToHomMDendriform R₁ R₂ hcomm).rt x y =
      H.bracket (R₁.toLinearMap x) (R₂.toLinearMap y) := by rfl

/-- Left-pointing product `x ◀ y = [R₁(R₂(x)), y]` on `commutingToHomMDendriform R₁ R₂ hcomm`. -/
@[simp, grind =] theorem commutingToHomMDendriform_lt_apply (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x y : A) :
    (commutingToHomMDendriform R₁ R₂ hcomm).lt x y =
      H.bracket (R₁.toLinearMap (R₂.toLinearMap x)) y := by rfl

/-- Twisting map `twist = H.twist` on `commutingToHomMDendriform R₁ R₂ hcomm`. -/
@[simp, grind =] theorem commutingToHomMDendriform_twist (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    (commutingToHomMDendriform R₁ R₂ hcomm).twist = H.twist := by rfl

/-- Horizontal product on `commutingToHomMDendriform R₁ R₂ hcomm`. -/
@[grind =] theorem commutingToHomMDendriform_dotMul_apply (R₁ R₂ : HomMalcevRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x y : A) :
    (commutingToHomMDendriform R₁ R₂ hcomm).dotMul x y =
      H.bracket (R₁.toLinearMap (R₂.toLinearMap x)) y +
        H.bracket (R₁.toLinearMap x) (R₂.toLinearMap y) := by rfl

/-- Specialization of `commutingToHomMDendriform` to a single Rota-Baxter operator `R₁ = R₂`:
`x ▶ y = [R_op(x), R_op(y)]` and `x ◀ y = [R_op(R_op(x)), y]`. -/
def selfToHomMDendriform (R_op : HomMalcevRotaBaxter H) : HomMDendriformAlgebra R A :=
  commutingToHomMDendriform R_op R_op rfl

/-- Right-pointing product `x ▶ y = [R_op(x), R_op(y)]` on `R_op.selfToHomMDendriform`. -/
@[simp, grind =] theorem selfToHomMDendriform_rt_apply (R_op : HomMalcevRotaBaxter H) (x y : A) :
    R_op.selfToHomMDendriform.rt x y = H.bracket (R_op.toLinearMap x) (R_op.toLinearMap y) := by
  rfl

/-- Left-pointing product `x ◀ y = [R_op(R_op(x)), y]` on `R_op.selfToHomMDendriform`. -/
@[simp, grind =] theorem selfToHomMDendriform_lt_apply (R_op : HomMalcevRotaBaxter H) (x y : A) :
    R_op.selfToHomMDendriform.lt x y = H.bracket (R_op.toLinearMap (R_op.toLinearMap x)) y := by
  rfl

/-- Twisting map `twist = H.twist` on `R_op.selfToHomMDendriform`. -/
@[simp, grind =] theorem selfToHomMDendriform_twist (R_op : HomMalcevRotaBaxter H) :
    R_op.selfToHomMDendriform.twist = H.twist := by rfl

end HomMalcevRotaBaxter

end CommutingRotaBaxter

/-! ### 6. Characteristic-Zero Counterexample Over `ℚ` for Theorem 4.2 -/

section Counterexample

/-- The horizontal Hom-pre-Malcev algebra `P₀` of the two-dimensional regular Hom-M-dendriform
algebra `nonMultMDendriform` over `ℚ` is not multiplicative. -/
theorem nonMultMDendriform_horizontalPreMalcev_not_isMultiplicative :
    ¬ nonMultMDendriform.toHomMDendriformAlgebra.horizontalPreMalcev.IsMultiplicative := by
  intro hm
  have hrt : nonMultMDendriform.rt = 0 := rfl
  apply nonMultMDendriform_fails_rep_comm_twist.1
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hxy := hm x y
    simpa only [HomMDendriformAlgebra.horizontalPreMalcev_mul,
      HomMDendriformAlgebra.horizontalPreMalcev_twist, HomMDendriformAlgebra.dotMul_apply,
      RegularHomMDendriformAlgebra.toHomMDendriformAlgebra_lt,
      RegularHomMDendriformAlgebra.toHomMDendriformAlgebra_rt,
      RegularHomMDendriformAlgebra.toHomMDendriformAlgebra_twist, hrt,
      LinearMap.zero_apply, add_zero] using hxy
  · simp only [RegularHomMDendriformAlgebra.toHomMDendriformAlgebra_rt,
      RegularHomMDendriformAlgebra.toHomMDendriformAlgebra_twist, hrt,
      LinearMap.zero_apply, map_zero]

/-- **Counterexample to the unguarded converse of Theorem 4.2 over `ℚ`**:
`D₀ := nonMultMDendriform.toHomMDendriformAlgebra` is a regular `HomMDendriformAlgebra` over `ℚ`
compatible with `P₀ := D₀.horizontalPreMalcev`, yet there exists no `ℚ`-module `V` (in any
universe `w`), representation `rep : HomPreMalcevRep P₀ V`, and surjective $\mathcal{O}$-operator
`T : HomPreMalcevOOperator rep`. -/
theorem nonMultMDendriform_not_exists_surjective_oOperator :
    let D₀ := nonMultMDendriform.toHomMDendriformAlgebra
    let P₀ := D₀.horizontalPreMalcev
    D₀.IsCompatible P₀ ∧
      ¬ ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module ℚ V) (rep : HomPreMalcevRep P₀ V)
        (T : HomPreMalcevOOperator rep), Function.Surjective T := by
  refine ⟨HomMDendriformAlgebra.isCompatible_horizontalPreMalcev _, ?_⟩
  rintro ⟨V, _, _, rep, T, hsurj⟩
  exact nonMultMDendriform_horizontalPreMalcev_not_isMultiplicative
    (T.isMultiplicative_of_surjective hsurj)

/-- Specialization of `nonMultMDendriform_not_exists_surjective_oOperator` refuting the existence
of any invertible $\mathcal{O}$-operator `e : V ≃ₗ[ℚ] (Fin 2 → ℚ)` on
`nonMultMDendriform.toHomMDendriformAlgebra.horizontalPreMalcev`. -/
theorem nonMultMDendriform_not_exists_invertible_oOperator :
    let D₀ := nonMultMDendriform.toHomMDendriformAlgebra
    let P₀ := D₀.horizontalPreMalcev
    D₀.IsCompatible P₀ ∧
      ¬ ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module ℚ V) (rep : HomPreMalcevRep P₀ V)
        (e : V ≃ₗ[ℚ] (Fin 2 → ℚ)), IsHomPreMalcevOOperator rep e.toLinearMap := by
  refine ⟨HomMDendriformAlgebra.isCompatible_horizontalPreMalcev _, ?_⟩
  rintro ⟨V, _, _, rep, e, hO⟩
  exact nonMultMDendriform_horizontalPreMalcev_not_isMultiplicative
    (HomPreMalcevOOperator.isMultiplicative_of_invertible_oOperator rep e hO)

end Counterexample

end Papers.arxiv_2205_11002
