module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.Tactic.GCongr

/-!
# Algebraic Structures for Residuated One-Sorted Kleene Algebra with Tests

This module formalizes the algebraic hierarchy from Sections 2.1, 3, 4, and 5 of
Sedlár and Wannenburg (`arXiv:2209.10610`):

- $^*$-continuous Kleene algebras (`StarContinuous`, Definition 1, `main.tex:104-117`) extending
  Mathlib's `KleeneAlgebra`.
- Kleene algebras with tests (`KleeneAlgebraWithTests`, Definition 2, `main.tex:121-129`).
- Right-, left-, and two-sided residuated idempotent semirings (`RightResiduatedIdemSemiring`,
  `LeftResiduatedIdemSemiring`, `ResiduatedIdemSemiring`, Definition 4, `main.tex:224-233`),
  residuated Kleene algebras (`ResiduatedKleeneAlgebra`), and right-residuated Kleene algebras
  with tests (`RightResiduatedKAT`, Definition 5, `main.tex:239-245`).
- Kleene algebras with codomain (`KleeneAlgebraWithCodomain`, Definition 6, `main.tex:323-331`),
  codomain axioms and properties (Proposition 2, `prop:KAC1`), and the Boolean algebra of
  codomain elements (Proposition 3, `prop:KAC2`).
- $\mathsf{S}$-type Kleene algebras with codomain (`SKAT`, Definition 7, `main.tex:379-392`) and
  their Galois connection and implication/anticodomain laws (Proposition 4,
  `prop:properties_SKAT`).

## Main definitions

- `Papers.arxiv_2209_10610.StarContinuous`
- `Papers.arxiv_2209_10610.KleeneAlgebraWithTests`
- `Papers.arxiv_2209_10610.ResiduatedIdemSemiring`
- `Papers.arxiv_2209_10610.RightResiduatedKAT`
- `Papers.arxiv_2209_10610.KleeneAlgebraWithCodomain`
- `Papers.arxiv_2209_10610.SKAT`

## Main results

- `Papers.arxiv_2209_10610.prop_KAC1`: Proposition 2 (`prop:KAC1`), codomain properties in `KAC`.
- `Papers.arxiv_2209_10610.codBooleanAlgebra`: Proposition 3 (`prop:KAC2`), Boolean algebra of
  codomain elements.
- `Papers.arxiv_2209_10610.prop_properties_SKAT`: Proposition 4 (`prop:properties_SKAT`), Galois
  connection, codomain implication, and anticodomain definability in `SKAT`.
-/

public section

namespace Papers.arxiv_2209_10610

open scoped Computability

universe u

/-! ### Section 2.1: Kleene algebras, $^*$-continuity, and KAT -/

section KleeneAlgebraLaws

variable {K : Type u} [KleeneAlgebra K]

/-- Axiom (1) of Definition 1 (`*1`): `1 + x * x∗ ≤ x∗`. -/
theorem one_add_mul_kstar_le (x : K) : 1 + x * x∗ ≤ x∗ :=
  add_le one_le_kstar mul_kstar_le_kstar

/-- Axiom (2) of Definition 1 (`*2`): `1 + x∗ * x ≤ x∗`. -/
theorem one_add_kstar_mul_le (x : K) : 1 + x∗ * x ≤ x∗ :=
  add_le one_le_kstar kstar_mul_le_kstar

/-- Axiom (3) of Definition 1 (`*3`): `y + x * z ≤ z → x∗ * y ≤ z`. -/
theorem kstar_mul_le_of_add_mul_le {x y z : K} (h : y + x * z ≤ z) : x∗ * y ≤ z :=
  kstar_mul_le (add_le_iff.mp h).1 (add_le_iff.mp h).2

/-- Axiom (4) of Definition 1 (`*4`): `y + z * x ≤ z → y * x∗ ≤ z`. -/
theorem mul_kstar_le_of_add_mul_le {x y z : K} (h : y + z * x ≤ z) : y * x∗ ≤ z :=
  mul_kstar_le (add_le_iff.mp h).1 (add_le_iff.mp h).2

/-- Transitive closure absorption in any Kleene algebra: `(x * x∗) * (x * x∗) ≤ x * x∗`. -/
theorem mul_kstar_mul_mul_kstar_le (x : K) : (x * x∗) * (x * x∗) ≤ x * x∗ := by
  calc (x * x∗) * (x * x∗) = x * ((x∗ * x) * x∗) := by simp only [mul_assoc]
    _ ≤ x * (x∗ * x∗) := by gcongr; exact kstar_mul_le_kstar
    _ = x * x∗ := by rw [kstar_mul_kstar]

end KleeneAlgebraLaws

/-- A Kleene algebra is $^*$-continuous (Definition 1, eq. `*cont`, `main.tex:112-116`) iff for
all `x y z : K`, `x * y∗ * z` is the supremum of `{x * y ^ n * z | n : ℕ}`. -/
class StarContinuous (K : Type u) [KleeneAlgebra K] : Prop where
  /-- Supremum characterization `x * y∗ * z = ∑_{n ≥ 0} x * y ^ n * z`. -/
  star_continuous (x y z : K) :
    IsLUB (Set.range fun n : ℕ ↦ x * y ^ n * z) (x * y∗ * z)

/-- Upper-bound characterization of $^*$-continuity: `x * y∗ * z ≤ w` iff
`∀ n, x * y ^ n * z ≤ w`. -/
theorem starContinuous_le_iff {K : Type u} [KleeneAlgebra K] [StarContinuous K]
    {x y z w : K} : x * y∗ * z ≤ w ↔ ∀ n : ℕ, x * y ^ n * z ≤ w := by
  have h := StarContinuous.star_continuous x y z
  constructor
  · intro hle n
    exact (h.1 ⟨n, rfl⟩).trans hle
  · intro hall
    exact h.2 (by rintro _ ⟨n, rfl⟩; exact hall n)

/-- A Kleene algebra with tests (`KAT`, Definition 2, `main.tex:121-129`): a Kleene algebra `K`
together with a subsemiring `tests ⊆ K` and a total operation `testCompl : K → K` (per footnote 1
of `main.tex:131`) making `(tests, ·, +, testCompl, 1, 0)` a Boolean algebra. -/
class KleeneAlgebraWithTests (K : Type u) extends KleeneAlgebra K where
  /-- The subalgebra `B ⊆ K` of tests. -/
  tests : Subsemiring K
  /-- Test complementation `x̄` defined on all of `K`. -/
  testCompl : K → K
  /-- `tests` is closed under `testCompl`. -/
  testCompl_mem {b : K} : b ∈ tests → testCompl b ∈ tests
  /-- Every test lies below `1`. -/
  test_le_one {b : K} : b ∈ tests → b ≤ 1
  /-- Multiplication is idempotent on tests. -/
  test_mul_idem {b : K} : b ∈ tests → b * b = b
  /-- Multiplication is commutative on tests. -/
  test_mul_comm {b c : K} : b ∈ tests → c ∈ tests → b * c = c * b
  /-- Complement join law: `b + testCompl b = 1`. -/
  test_add_compl {b : K} : b ∈ tests → b + testCompl b = 1
  /-- Complement meet law: `b * testCompl b = 0`. -/
  test_mul_compl {b : K} : b ∈ tests → b * testCompl b = 0

namespace KleeneAlgebraWithTests

variable {K : Type u} [KleeneAlgebraWithTests K]

/-- Distributivity of `+` over `*` on tests, derived from the Boolean algebra laws. -/
theorem test_add_mul {a b c : K} (ha : a ∈ tests) (hb : b ∈ tests) (hc : c ∈ tests) :
    a + b * c = (a + b) * (a + c) := by
  have h1 : (a + b) * (a + c) = a * a + a * c + b * a + b * c := by
    rw [add_mul, mul_add, mul_add]
    simp only [add_assoc]
  rw [h1, test_mul_idem ha, test_mul_comm hb ha]
  have hle1 : a * c ≤ a := by
    calc a * c ≤ a * 1 := by gcongr; exact test_le_one hc
      _ = a := mul_one a
  have hle2 : a * b ≤ a := by
    calc a * b ≤ a * 1 := by gcongr; exact test_le_one hb
      _ = a := mul_one a
  have hsum : a + a * c + a * b = a := by
    rw [add_eq_left_iff_le.mpr hle1, add_eq_left_iff_le.mpr hle2]
  rw [hsum]

/-- The test subalgebra `tests` of any `KleeneAlgebraWithTests` carries a canonical
`BooleanAlgebra` structure with `⊔ = +`, `⊓ = *`, `⊥ = 0`, `⊤ = 1`, and `ᶜ = testCompl`. -/
@[instance_reducible]
def testBooleanAlgebra : BooleanAlgebra (tests (K := K)) where
  le a b := a.1 ≤ b.1
  lt a b := a.1 < b.1
  le_refl a := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm a b h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup a b := ⟨a.1 + b.1, tests.add_mem a.2 b.2⟩
  le_sup_left a b := by
    change a.1 ≤ a.1 + b.1
    rw [add_eq_sup]
    exact le_sup_left
  le_sup_right a b := by
    change b.1 ≤ a.1 + b.1
    rw [add_eq_sup]
    exact le_sup_right
  sup_le _ _ _ h1 h2 := add_le h1 h2
  inf a b := ⟨a.1 * b.1, tests.mul_mem a.2 b.2⟩
  inf_le_left a b := by
    change a.1 * b.1 ≤ a.1
    calc a.1 * b.1 ≤ a.1 * 1 := by gcongr; exact test_le_one b.2
      _ = a.1 := mul_one a.1
  inf_le_right a b := by
    change a.1 * b.1 ≤ b.1
    calc a.1 * b.1 ≤ 1 * b.1 := by gcongr; exact test_le_one a.2
      _ = b.1 := one_mul b.1
  le_inf a b c h1 h2 := by
    change a.1 ≤ b.1 * c.1
    calc a.1 = a.1 * a.1 := (test_mul_idem a.2).symm
      _ ≤ b.1 * c.1 := by gcongr
  le_sup_inf a b c := by
    change (a.1 + b.1) * (a.1 + c.1) ≤ a.1 + b.1 * c.1
    rw [← test_add_mul a.2 b.2 c.2]
  bot := ⟨0, tests.zero_mem⟩
  top := ⟨1, tests.one_mem⟩
  bot_le _ := zero_le
  le_top a := test_le_one a.2
  compl a := ⟨testCompl a.1, testCompl_mem a.2⟩
  sdiff a b := ⟨a.1 * testCompl b.1, tests.mul_mem a.2 (testCompl_mem b.2)⟩
  himp a b := ⟨b.1 + testCompl a.1, tests.add_mem b.2 (testCompl_mem a.2)⟩
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  inf_compl_le_bot a := by
    change a.1 * testCompl a.1 ≤ 0
    rw [test_mul_compl a.2]
  top_le_sup_compl a := by
    change 1 ≤ a.1 + testCompl a.1
    rw [test_add_compl a.2]

end KleeneAlgebraWithTests

/-- Remark at `main.tex:131`: every Kleene algebra forms a Kleene algebra with tests with
`B = {0, 1}`, `0̄ = 1`, `1̄ = 0`, and `x̄ = x` for `x ∉ {0, 1}`. -/
@[instance_reducible]
noncomputable def trivialKAT (K : Type u) [KleeneAlgebra K] : KleeneAlgebraWithTests K := by
  classical
  refine
    { tests :=
        { carrier := {0, 1}
          mul_mem' := ?_
          one_mem' := Or.inr rfl
          add_mem' := ?_
          zero_mem' := Or.inl rfl }
      testCompl := fun x ↦ if x = 0 then 1 else if x = 1 then 0 else x
      testCompl_mem := ?_
      test_le_one := ?_
      test_mul_idem := ?_
      test_mul_comm := ?_
      test_add_compl := ?_
      test_mul_compl := ?_ }
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · rintro b (rfl | rfl)
    · simp
    · by_cases h : (1 : K) = 0 <;> simp [h]
  · rintro b (rfl | rfl)
    · exact zero_le
    · exact le_rfl
  · rintro b (rfl | rfl) <;> simp
  · rintro b c (rfl | rfl) (rfl | rfl) <;> simp
  · rintro b (rfl | rfl)
    · simp
    · by_cases h : (1 : K) = 0 <;> simp [h]
  · rintro b (rfl | rfl)
    · simp
    · by_cases h : (1 : K) = 0 <;> simp [h]

/-! ### Section 3: Residuated idempotent semirings and residuated KAT -/

/-- A right-residuated idempotent semiring (Definition 4, `main.tex:224-235`): an idempotent
semiring with a binary operation `rres` (`→`) satisfying `x * y ≤ z ↔ x ≤ rres y z`. -/
class RightResiduatedIdemSemiring (K : Type u) extends IdemSemiring K where
  /-- Right residual `y → z` satisfying `x * y ≤ z ↔ x ≤ y → z`. -/
  rres : K → K → K
  /-- Right residuation law: `x * y ≤ z ↔ x ≤ rres y z`. -/
  mul_le_iff_le_rres (x y z : K) : x * y ≤ z ↔ x ≤ rres y z

/-- A left-residuated idempotent semiring (Definition 4, `main.tex:224-235`): an idempotent
semiring with a binary operation `lres` (`↪`) satisfying `x * y ≤ z ↔ y ≤ lres x z`. -/
class LeftResiduatedIdemSemiring (K : Type u) extends IdemSemiring K where
  /-- Left residual `x ↪ z` satisfying `x * y ≤ z ↔ y ≤ x ↪ z`. -/
  lres : K → K → K
  /-- Left residuation law: `x * y ≤ z ↔ y ≤ lres x z`. -/
  mul_le_iff_le_lres (x y z : K) : x * y ≤ z ↔ y ≤ lres x z

/-- A residuated idempotent semiring (Definition 4, `main.tex:224-233`): an idempotent semiring
with both right residual `rres` (`→`) and left residual `lres` (`↪`). -/
class ResiduatedIdemSemiring (K : Type u) extends
    RightResiduatedIdemSemiring K, LeftResiduatedIdemSemiring K

/-- A residuated Kleene algebra (Definition 7, `main.tex:382`). -/
class ResiduatedKleeneAlgebra (K : Type u) extends ResiduatedIdemSemiring K, KleeneAlgebra K

/-- A right-residuated Kleene algebra with tests (`RKAT`, Definition 5, `main.tex:239-245`). -/
class RightResiduatedKAT (K : Type u) extends
    KleeneAlgebraWithTests K, RightResiduatedIdemSemiring K

section ResiduationLemmas

/-- Modus ponens for the right residual: `(y → z) * y ≤ z`. -/
theorem rres_mul_le {K : Type u} [RightResiduatedIdemSemiring K] (y z : K) :
    RightResiduatedIdemSemiring.rres y z * y ≤ z :=
  (RightResiduatedIdemSemiring.mul_le_iff_le_rres _ y z).mpr le_rfl

/-- Remark at `main.tex:235`: `rres 0 0` is the greatest element of any right-residuated
idempotent semiring. -/
theorem le_rres_zero_zero {K : Type u} [RightResiduatedIdemSemiring K] (x : K) :
    x ≤ RightResiduatedIdemSemiring.rres 0 0 :=
  (RightResiduatedIdemSemiring.mul_le_iff_le_rres x 0 0).mp (by simp)

/-- Remark at `main.tex:235`: `lres 0 0` is the greatest element of any left-residuated
idempotent semiring. -/
theorem le_lres_zero_zero {K : Type u} [LeftResiduatedIdemSemiring K] (x : K) :
    x ≤ LeftResiduatedIdemSemiring.lres 0 0 :=
  (LeftResiduatedIdemSemiring.mul_le_iff_le_lres 0 x 0).mp (by simp)

/-- Right residual is monotone in its second argument. -/
@[gcongr]
theorem rres_mono_right {K : Type u} [RightResiduatedIdemSemiring K] {y z₁ z₂ : K}
    (hz : z₁ ≤ z₂) :
    RightResiduatedIdemSemiring.rres y z₁ ≤ RightResiduatedIdemSemiring.rres y z₂ :=
  (RightResiduatedIdemSemiring.mul_le_iff_le_rres _ y z₂).mp ((rres_mul_le y z₁).trans hz)

/-- Right residual is antitone in its first argument. -/
theorem rres_anti_left {K : Type u} [RightResiduatedIdemSemiring K] {y₁ y₂ z : K}
    (hy : y₁ ≤ y₂) :
    RightResiduatedIdemSemiring.rres y₂ z ≤ RightResiduatedIdemSemiring.rres y₁ z :=
  (RightResiduatedIdemSemiring.mul_le_iff_le_rres _ y₁ z).mp <|
    (mul_le_mul_right hy _).trans (rres_mul_le y₂ z)

end ResiduationLemmas

/-! ### Section 4: Kleene algebra with codomain (`KAC`) -/

/-- A Kleene algebra with codomain (`KAC`, Definition 6, `main.tex:323-331`): a Kleene algebra
expanded with an anticodomain operation `ant : K → K` satisfying (`ant_ecq`), (`ant_locality`),
and (`ant_lem`). -/
class KleeneAlgebraWithCodomain (K : Type u) extends KleeneAlgebra K where
  /-- The anticodomain operator `a : K → K`. -/
  ant : K → K
  /-- Axiom (`ant_ecq`, `main.tex:326`): `x * a(x) ≤ 0`. -/
  mul_ant_le_zero (x : K) : x * ant x ≤ 0
  /-- Axiom (`ant_locality`, `main.tex:327`): `a(x * y) ≤ a(a(a(x)) * y)`. -/
  ant_mul_le (x y : K) : ant (x * y) ≤ ant (ant (ant x) * y)
  /-- Axiom (`ant_lem`, `main.tex:328`): `a(x) + a(a(x)) = 1`. -/
  ant_add_ant_ant (x : K) : ant x + ant (ant x) = 1

/-- The codomain operator `c(x) := a(a(x))` (Definition 6, `main.tex:330`). -/
def cod {K : Type u} [KleeneAlgebraWithCodomain K] (x : K) : K :=
  KleeneAlgebraWithCodomain.ant (KleeneAlgebraWithCodomain.ant x)

/-- Defining equation of the codomain operator: `cod x = ant (ant x)`. -/
theorem cod_eq_ant_ant {K : Type u} [KleeneAlgebraWithCodomain K] (x : K) :
    cod x = KleeneAlgebraWithCodomain.ant (KleeneAlgebraWithCodomain.ant x) := by rfl

section KACProperties

variable {K : Type u} [KleeneAlgebraWithCodomain K]

open KleeneAlgebraWithCodomain (ant)

/-- `x * ant x = 0` in any `KAC`. -/
theorem mul_ant_eq_zero (x : K) : x * ant x = 0 :=
  le_antisymm (KleeneAlgebraWithCodomain.mul_ant_le_zero x) zero_le

/-- `ant x ≤ 1` in any `KAC`. -/
theorem ant_le_one (x : K) : ant x ≤ 1 := by
  have h := KleeneAlgebraWithCodomain.ant_add_ant_ant x
  rw [← h]
  exact (add_le_iff.mp le_rfl).1

/-- Proposition 2 (`main.tex:340`): `cod x ≤ 1`. -/
theorem cod_le_one (x : K) : cod x ≤ 1 := by
  unfold cod
  have h := KleeneAlgebraWithCodomain.ant_add_ant_ant x
  rw [← h]
  exact (add_le_iff.mp le_rfl).2

/-- `ant 1 = 0` in any `KAC`. -/
theorem ant_one : ant (1 : K) = 0 := by
  simpa only [one_mul] using mul_ant_eq_zero (1 : K)

/-- `ant 0 = 1` in any `KAC`. -/
theorem ant_zero : ant (0 : K) = 1 := by
  have h := KleeneAlgebraWithCodomain.ant_add_ant_ant (1 : K)
  rw [ant_one, zero_add] at h
  exact h

/-- Proposition 2 (`main.tex:341`): `cod 0 = 0`. -/
theorem cod_zero : cod (0 : K) = 0 := by
  unfold cod
  rw [ant_zero, ant_one]

/-- `cod 1 = 1` in any `KAC`. -/
theorem cod_one : cod (1 : K) = 1 := by
  unfold cod
  rw [ant_one, ant_zero]

/-- Strong form of `cod_preserver`: `x * cod x = x`. -/
theorem mul_cod_eq (x : K) : x * cod x = x := by
  calc x * cod x = 0 + x * cod x := (zero_add _).symm
    _ = x * ant x + x * cod x := by rw [mul_ant_eq_zero]
    _ = x * (ant x + cod x) := (mul_add x _ _).symm
    _ = x * 1 := by rw [cod, KleeneAlgebraWithCodomain.ant_add_ant_ant]
    _ = x := mul_one x

/-- Proposition 2 (`cod_preserver`, `main.tex:338`): `x ≤ x * cod x`. -/
theorem le_mul_cod (x : K) : x ≤ x * cod x :=
  (mul_cod_eq x).ge

/-- `x * y = 0 → cod x * y = 0`. -/
private theorem cod_mul_eq_zero_of_mul_eq_zero {x y : K} (h : x * y = 0) : cod x * y = 0 := by
  have ha1 : ant (cod x * y) = 1 := by
    apply le_antisymm (ant_le_one _)
    calc (1 : K) = ant (0 : K) := ant_zero.symm
      _ = ant (x * y) := by rw [h]
      _ ≤ ant (cod x * y) := KleeneAlgebraWithCodomain.ant_mul_le x y
  calc cod x * y = (cod x * y) * cod (cod x * y) := (mul_cod_eq _).symm
    _ = (cod x * y) * ant (ant (cod x * y)) := rfl
    _ = (cod x * y) * ant 1 := by rw [ha1]
    _ = (cod x * y) * 0 := by rw [ant_one]
    _ = 0 := mul_zero _

/-- If `x * y = 0` and `y ≤ 1`, then `y ≤ ant x`. -/
private theorem le_ant_of_mul_eq_zero {x y : K} (hxy : x * y = 0) (hy : y ≤ 1) :
    y ≤ ant x := by
  have hcy : cod x * y = 0 := cod_mul_eq_zero_of_mul_eq_zero hxy
  calc y = 1 * y := (one_mul y).symm
    _ = (ant x + cod x) * y := by rw [cod, KleeneAlgebraWithCodomain.ant_add_ant_ant]
    _ = ant x * y + cod x * y := add_mul _ _ _
    _ = ant x * y := by rw [hcy, add_zero]
    _ ≤ ant x * 1 := by gcongr
    _ = ant x := mul_one _

/-- `ant` is antitone. -/
theorem ant_anti {x y : K} (h : x ≤ y) : ant y ≤ ant x := by
  apply le_ant_of_mul_eq_zero _ (ant_le_one y)
  apply le_antisymm _ zero_le
  calc x * ant y ≤ y * ant y := by gcongr
    _ = 0 := mul_ant_eq_zero y

/-- `cod` is monotone. -/
@[gcongr]
theorem cod_mono {x y : K} (h : x ≤ y) : cod x ≤ cod y :=
  ant_anti (ant_anti h)

/-- `ant (cod x) = ant x`. -/
theorem ant_cod (x : K) : ant (cod x) = ant x := by
  apply le_antisymm
  · apply le_ant_of_mul_eq_zero _ (ant_le_one _)
    calc x * ant (cod x) = (x * cod x) * ant (cod x) := by rw [mul_cod_eq]
      _ = x * (cod x * ant (cod x)) := mul_assoc _ _ _
      _ = x * 0 := by rw [mul_ant_eq_zero]
      _ = 0 := mul_zero x
  · exact le_ant_of_mul_eq_zero (cod_mul_eq_zero_of_mul_eq_zero (mul_ant_eq_zero x)) (ant_le_one x)

/-- Proposition 2 (`cod_fixpoint`, `main.tex:346`): `cod (cod x) = cod x`. -/
theorem cod_cod (x : K) : cod (cod x) = cod x := by
  change ant (ant (cod x)) = cod x
  rw [ant_cod]
  rfl

/-- `cod (ant x) = ant x`. -/
theorem cod_ant (x : K) : cod (ant x) = ant x := by
  unfold cod
  exact ant_cod x

/-- Proposition 2 (`cod_idempotent`, `main.tex:347`): `cod x * cod x = cod x`. -/
theorem cod_mul_cod (x : K) : cod x * cod x = cod x := by
  calc cod x * cod x = cod x * cod (cod x) := by rw [cod_cod]
    _ = cod x := mul_cod_eq (cod x)

/-- `ant x * ant x = ant x`. -/
theorem ant_mul_ant (x : K) : ant x * ant x = ant x := by
  rw [← cod_ant x, cod_mul_cod]

/-- `ant (x * y) = ant (cod x * y)`. -/
theorem ant_mul_eq (x y : K) : ant (x * y) = ant (cod x * y) := by
  apply le_antisymm (KleeneAlgebraWithCodomain.ant_mul_le x y)
  apply le_ant_of_mul_eq_zero _ (ant_le_one _)
  calc (x * y) * ant (cod x * y) = ((x * cod x) * y) * ant (cod x * y) := by rw [mul_cod_eq]
    _ = x * ((cod x * y) * ant (cod x * y)) := by simp only [mul_assoc]
    _ = x * 0 := by rw [mul_ant_eq_zero]
    _ = 0 := mul_zero x

/-- Proposition 2 (`cod_locality`, `main.tex:339`): `cod (x * y) = cod (cod x * y)`. -/
theorem cod_mul (x y : K) : cod (x * y) = cod (cod x * y) := by
  change ant (ant (x * y)) = ant (ant (cod x * y))
  rw [ant_mul_eq]

/-- `ant (x + y) = ant x * ant y`. -/
theorem ant_add (x y : K) : ant (x + y) = ant x * ant y := by
  apply le_antisymm
  · calc ant (x + y) = ant (x + y) * ant (x + y) := (ant_mul_ant _).symm
      _ ≤ ant x * ant y := by
        have hx : x ≤ x + y := by rw [add_eq_sup]; exact le_sup_left
        have hy : y ≤ x + y := by rw [add_eq_sup]; exact le_sup_right
        exact mul_le_mul' (ant_anti hx) (ant_anti hy)
  · apply le_ant_of_mul_eq_zero
    · rw [add_mul]
      have h1 : x * (ant x * ant y) = 0 := by
        rw [← mul_assoc, mul_ant_eq_zero, zero_mul]
      have h2 : y * (ant x * ant y) = 0 := by
        apply le_antisymm _ zero_le
        calc y * (ant x * ant y) ≤ y * (1 * ant y) := by gcongr; exact ant_le_one x
          _ = y * ant y := by rw [one_mul]
          _ = 0 := mul_ant_eq_zero y
      rw [h1, h2, add_zero]
    · calc ant x * ant y ≤ 1 * 1 := mul_le_mul' (ant_le_one x) (ant_le_one y)
        _ = 1 := one_mul 1

/-- Commutativity of anticodomain elements: `ant x * ant y = ant y * ant x`. -/
theorem ant_mul_comm (x y : K) : ant x * ant y = ant y * ant x := by
  rw [← ant_add, add_comm, ant_add]

/-- Commutativity of codomain elements: `cod x * cod y = cod y * cod x`. -/
theorem cod_mul_comm (x y : K) : cod x * cod y = cod y * cod x :=
  ant_mul_comm (ant x) (ant y)

/-- Closure of `cod` under multiplication: `cod (cod x * cod y) = cod x * cod y`. -/
theorem cod_mul_cod_eq (x y : K) : cod (cod x * cod y) = cod x * cod y := by
  have h : cod x * cod y = ant (ant x + ant y) := (ant_add (ant x) (ant y)).symm
  rw [h, cod_ant]

/-- Proposition 2 (`cod_additive`, `main.tex:342`): `cod (x + y) = cod x + cod y`. -/
theorem cod_add (x y : K) : cod (x + y) = cod x + cod y := by
  apply le_antisymm
  · have h1 : (1 : K) ≤ (cod x + cod y) + ant x * ant y := by
      have hmul : (1 : K) = (cod x + ant x) * (cod y + ant y) := by
        have hx : cod x + ant x = 1 := by
          rw [add_comm]; exact KleeneAlgebraWithCodomain.ant_add_ant_ant x
        have hy : cod y + ant y = 1 := by
          rw [add_comm]; exact KleeneAlgebraWithCodomain.ant_add_ant_ant y
        rw [hx, hy, one_mul]
      rw [hmul, add_mul, mul_add, mul_add]
      have hcc : cod x * cod y ≤ cod x := by
        calc cod x * cod y ≤ cod x * 1 := by gcongr; exact cod_le_one y
          _ = cod x := mul_one _
      have hca : cod x * ant y ≤ cod x := by
        calc cod x * ant y ≤ cod x * 1 := by gcongr; exact ant_le_one y
          _ = cod x := mul_one _
      have hac : ant x * cod y ≤ cod y := by
        calc ant x * cod y ≤ 1 * cod y := by gcongr; exact ant_le_one x
          _ = cod y := one_mul _
      have hcc' : cod x * cod y ≤ (cod x + cod y) + ant x * ant y :=
        hcc.trans ((add_le_iff.mp le_rfl).1.trans (add_le_iff.mp le_rfl).1)
      have hca' : cod x * ant y ≤ (cod x + cod y) + ant x * ant y :=
        hca.trans ((add_le_iff.mp le_rfl).1.trans (add_le_iff.mp le_rfl).1)
      have hac' : ant x * cod y ≤ (cod x + cod y) + ant x * ant y :=
        hac.trans ((add_le_iff.mp le_rfl).2.trans (add_le_iff.mp le_rfl).1)
      have haa' : ant x * ant y ≤ (cod x + cod y) + ant x * ant y :=
        (add_le_iff.mp le_rfl).2
      exact add_le (add_le hcc' hca') (add_le hac' haa')
    calc cod (x + y) = cod (x + y) * 1 := (mul_one _).symm
      _ ≤ cod (x + y) * ((cod x + cod y) + ant x * ant y) := by gcongr
      _ = cod (x + y) * (cod x + cod y) + cod (x + y) * ant (x + y) := by
        rw [mul_add, ant_add]
      _ = cod (x + y) * (cod x + cod y) := by
        rw [cod_mul_eq_zero_of_mul_eq_zero (mul_ant_eq_zero (x + y)), add_zero]
      _ ≤ 1 * (cod x + cod y) := by gcongr; exact cod_le_one _
      _ = cod x + cod y := one_mul _
  · have hx : x ≤ x + y := by rw [add_eq_sup]; exact le_sup_left
    have hy : y ≤ x + y := by rw [add_eq_sup]; exact le_sup_right
    exact add_le (cod_mono hx) (cod_mono hy)

/-- Proposition 2 (`cod_restriction`, `main.tex:348`): `cod (x * y) ≤ cod y`. -/
theorem cod_mul_le (x y : K) : cod (x * y) ≤ cod y := by
  calc cod (x * y) = cod (cod x * y) := cod_mul x y
    _ ≤ cod (1 * y) := by gcongr; exact cod_le_one x
    _ = cod y := by rw [one_mul]

/-- Proposition 2 (`cod_least_preserver`, `main.tex:349`):
`x ≤ x * cod y → cod x ≤ cod y`. -/
theorem cod_le_of_le_mul_cod {x y : K} (h : x ≤ x * cod y) : cod x ≤ cod y := by
  calc cod x ≤ cod (x * cod y) := cod_mono h
    _ ≤ cod (cod y) := cod_mul_le x (cod y)
    _ = cod y := cod_cod y

/-- Bundled statement of Proposition 2 (`prop:KAC1`, `main.tex:335-351`): all nine codomain laws
in every Kleene algebra with codomain. -/
theorem prop_KAC1 (x y : K) :
    (x ≤ x * cod x) ∧
    (cod (x * y) = cod (cod x * y)) ∧
    (cod x ≤ 1) ∧
    (cod (0 : K) = 0) ∧
    (cod (x + y) = cod x + cod y) ∧
    (cod (cod x) = cod x) ∧
    (cod x * cod x = cod x) ∧
    (cod (x * y) ≤ cod y) ∧
    (x ≤ x * cod y → cod x ≤ cod y) :=
  ⟨le_mul_cod x, cod_mul x y, cod_le_one x, cod_zero, cod_add x y,
    cod_cod x, cod_mul_cod x, cod_mul_le x y, cod_le_of_le_mul_cod⟩

/-- Proposition 3, part 3 (`prop:KAC2`, `main.tex:364`): `cod x + ant (cod x) = 1`. -/
theorem cod_add_ant_cod (x : K) : cod x + ant (cod x) = 1 := by
  rw [ant_cod, add_comm]
  exact KleeneAlgebraWithCodomain.ant_add_ant_ant x

/-- Proposition 3, part 3 (`prop:KAC2`, `main.tex:364`): `cod x * ant (cod x) = 0`. -/
theorem cod_mul_ant_cod (x : K) : cod x * ant (cod x) = 0 :=
  mul_ant_eq_zero (cod x)

/-- Quasi-equation (26) from the proof of Proposition 4 (`main.tex:419-423`):
`x * cod y = 0 → cod x ≤ ant y`. -/
theorem cod_le_ant_of_mul_cod_eq_zero {x y : K} (h : x * cod y = 0) :
    cod x ≤ ant y := by
  have h0 : cod x * cod y = 0 := cod_mul_eq_zero_of_mul_eq_zero h
  have h1 : cod y + ant y = 1 := by
    rw [add_comm]
    exact KleeneAlgebraWithCodomain.ant_add_ant_ant y
  calc cod x = cod x * 1 := (mul_one _).symm
    _ = cod x * (cod y + ant y) := by rw [h1]
    _ = cod x * cod y + cod x * ant y := mul_add _ _ _
    _ = cod x * ant y := by rw [h0, zero_add]
    _ ≤ 1 * ant y := by gcongr; exact cod_le_one x
    _ = ant y := one_mul _

end KACProperties

/-- Proposition 3, part 1 (`prop:KAC2`, `main.tex:360-362`): the codomain image
`c(K) = {x ∈ K | ∃ y, x = cod y}` forms a subsemiring of `K`. -/
def codSubsemiring (K : Type u) [KleeneAlgebraWithCodomain K] : Subsemiring K where
  carrier := { x : K | ∃ y : K, x = cod y }
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨cod x * cod y, (cod_mul_cod_eq x y).symm⟩
  one_mem' := ⟨1, cod_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, (cod_add x y).symm⟩
  zero_mem' := ⟨0, cod_zero.symm⟩

/-- Every `KleeneAlgebraWithCodomain` induces a `KleeneAlgebraWithTests` on `codSubsemiring K`
(Proposition 3 / discussion at `main.tex:372`). -/
@[instance_reducible]
def KleeneAlgebraWithCodomain.toKAT (K : Type u) [KleeneAlgebraWithCodomain K] :
    KleeneAlgebraWithTests K where
  tests := codSubsemiring K
  testCompl := KleeneAlgebraWithCodomain.ant
  testCompl_mem := by
    rintro _ ⟨y, rfl⟩
    exact ⟨KleeneAlgebraWithCodomain.ant (cod y), (cod_ant (cod y)).symm⟩
  test_le_one := by
    rintro _ ⟨y, rfl⟩
    exact cod_le_one y
  test_mul_idem := by
    rintro _ ⟨y, rfl⟩
    exact cod_mul_cod y
  test_mul_comm := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact cod_mul_comm x y
  test_add_compl := by
    rintro _ ⟨y, rfl⟩
    exact cod_add_ant_cod y
  test_mul_compl := by
    rintro _ ⟨y, rfl⟩
    exact cod_mul_ant_cod y

/-- Proposition 3 (`prop:KAC2`, `main.tex:359-367`): `(codSubsemiring K, ·, +, ant, 1, 0)` is a
Boolean algebra (hence in particular a bounded distributive lattice). -/
@[instance_reducible]
def codBooleanAlgebra (K : Type u) [KleeneAlgebraWithCodomain K] :
    BooleanAlgebra (codSubsemiring K) :=
  @KleeneAlgebraWithTests.testBooleanAlgebra K (KleeneAlgebraWithCodomain.toKAT K)

/-! ### Section 5: `SKAT` — Residuated `KAC` with a Galois connection -/

/-- An $\mathsf{S}$-type Kleene algebra with codomain (`SKAT`, Definition 7, `main.tex:379-392`):
a residuated Kleene algebra with codomain expanded with a unary operation `adj` (`e`) forming the
upper adjoint of `cod`. -/
class SKAT (K : Type u) extends ResiduatedKleeneAlgebra K, KleeneAlgebraWithCodomain K where
  /-- The upper adjoint `e : K → K` of the codomain operator `cod`. -/
  adj : K → K
  /-- Axiom (`ante1`, `main.tex:386`): `a(a(e(x))) ≤ x`. -/
  cod_adj_le (x : K) : KleeneAlgebraWithCodomain.ant (KleeneAlgebraWithCodomain.ant (adj x)) ≤ x
  /-- Axiom (`ante2`, `main.tex:387`): `x ≤ e(a(a(x)))`. -/
  le_adj_cod (x : K) : x ≤ adj (KleeneAlgebraWithCodomain.ant (KleeneAlgebraWithCodomain.ant x))
  /-- Axiom (`e-mon`, `main.tex:388`): `e(x) ≤ e(x + y)`. -/
  adj_le_adj_add (x y : K) : adj x ≤ adj (x + y)

section SKATProperties

variable {K : Type u} [SKAT K]

/-- `SKAT.adj` is monotone. -/
@[gcongr]
theorem adj_mono {x y : K} (h : x ≤ y) : SKAT.adj x ≤ SKAT.adj y := by
  have hxy : x + y = y := add_eq_right_iff_le.mpr h
  rw [← hxy]
  exact SKAT.adj_le_adj_add x y

/-- Proposition 4, eq. (`cod_Galois`, `main.tex:401`): `cod x ≤ y ↔ x ≤ adj y`. -/
theorem cod_le_iff_le_adj (x y : K) : cod x ≤ y ↔ x ≤ SKAT.adj y := by
  constructor
  · intro h
    exact (SKAT.le_adj_cod x).trans (adj_mono h)
  · intro h
    exact (cod_mono h).trans (SKAT.cod_adj_le y)

/-- `cod` and `SKAT.adj` form a `GaloisConnection` (Proposition 4, eq. `cod_Galois`). -/
theorem cod_adj_galoisConnection : GaloisConnection (cod : K → K) SKAT.adj :=
  cod_le_iff_le_adj

/-- `SKAT.adj 0 = 0` in every `SKAT`-algebra. -/
theorem adj_zero : SKAT.adj (0 : K) = 0 := by
  have h0 : cod (SKAT.adj (0 : K)) = 0 := le_antisymm (SKAT.cod_adj_le 0) zero_le
  calc SKAT.adj (0 : K) = SKAT.adj 0 * cod (SKAT.adj 0) := (mul_cod_eq _).symm
    _ = SKAT.adj 0 * 0 := by rw [h0]
    _ = 0 := mul_zero _

/-- Proposition 4, eq. (`cod_implication`, `main.tex:402`):
`cod (x → y) ≤ x → (x * cod y)`. -/
theorem cod_rres_le (x y : K) :
    cod (RightResiduatedIdemSemiring.rres x y) ≤
      RightResiduatedIdemSemiring.rres x (x * cod y) := by
  rw [← RightResiduatedIdemSemiring.mul_le_iff_le_rres]
  set z := cod (RightResiduatedIdemSemiring.rres x y)
  have hcz : cod (z * x) ≤ cod y := by
    calc cod (z * x) = cod (cod (RightResiduatedIdemSemiring.rres x y) * x) := rfl
      _ = cod (RightResiduatedIdemSemiring.rres x y * x) := (cod_mul _ _).symm
      _ ≤ cod y := cod_mono (rres_mul_le x y)
  calc z * x = (z * x) * cod (z * x) := (mul_cod_eq _).symm
    _ ≤ (z * x) * cod y := by gcongr
    _ = z * (x * cod y) := mul_assoc _ _ _
    _ ≤ 1 * (x * cod y) := by gcongr; exact cod_le_one _
    _ = x * cod y := one_mul _

/-- Proposition 4, eq. (`cod_to_ant`, `main.tex:403`): `ant x = cod (cod x → 0)`. -/
theorem ant_eq_cod_rres_zero (x : K) :
    KleeneAlgebraWithCodomain.ant x =
      cod (RightResiduatedIdemSemiring.rres (cod x) 0) := by
  apply le_antisymm
  · have hle : KleeneAlgebraWithCodomain.ant x ≤
        RightResiduatedIdemSemiring.rres (cod x) 0 := by
      rw [← RightResiduatedIdemSemiring.mul_le_iff_le_rres]
      have hcomm : KleeneAlgebraWithCodomain.ant x * cod x =
          cod x * KleeneAlgebraWithCodomain.ant x := by
        rw [← cod_ant x]
        exact cod_mul_comm _ _
      rw [hcomm, ← ant_cod x]
      exact (cod_mul_ant_cod x).le
    calc KleeneAlgebraWithCodomain.ant x = cod (KleeneAlgebraWithCodomain.ant x) :=
          (cod_ant x).symm
      _ ≤ cod (RightResiduatedIdemSemiring.rres (cod x) 0) := cod_mono hle
  · have hmul0 : cod (RightResiduatedIdemSemiring.rres (cod x) 0) * cod x = 0 := by
      apply le_antisymm _ zero_le
      calc cod (RightResiduatedIdemSemiring.rres (cod x) 0) * cod x
          ≤ RightResiduatedIdemSemiring.rres (cod x) (cod x * cod 0) * cod x := by
            gcongr; exact cod_rres_le (cod x) 0
        _ ≤ cod x * cod 0 := rres_mul_le (cod x) (cod x * cod 0)
        _ = 0 := by rw [cod_zero, mul_zero]
    have hle := cod_le_ant_of_mul_cod_eq_zero hmul0
    rwa [cod_cod] at hle

/-- Bundled statement of Proposition 4 (`prop:properties_SKAT`, `main.tex:398-405`). -/
theorem prop_properties_SKAT (x y : K) :
    (cod x ≤ y ↔ x ≤ SKAT.adj y) ∧
    (cod (RightResiduatedIdemSemiring.rres x y) ≤
      RightResiduatedIdemSemiring.rres x (x * cod y)) ∧
    (KleeneAlgebraWithCodomain.ant x =
      cod (RightResiduatedIdemSemiring.rres (cod x) 0)) :=
  ⟨cod_le_iff_le_adj x y, cod_rres_le x y, ant_eq_cod_rres_zero x⟩

end SKATProperties

end Papers.arxiv_2209_10610
