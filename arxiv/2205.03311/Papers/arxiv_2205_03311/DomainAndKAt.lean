module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "One-sorted Program Algebras", arXiv:2205.03311, https://arxiv.org/abs/2205.03311. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2205_03311.Defs

import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Domain Operations, KAD, KAt, sKAt, Residuated KAt, and Appendix Counterexamples

This file formalizes Sections 3, 4, 5, 7, and Appendix A (`sec:KAD`, `sec:KAt`, `sec:ext`,
`sec:residual`, `sec:counterexamples`) of Igor Sedlár and Johann J. Wannenburg,
*One-sorted Program Algebras* (`arXiv:2205.03311`).

## Main results

- Section 3 (`sec:KAD`):
  - `DomainOp.instDistribLatticeImage`, `DomainOp.instBoundedOrderImage` (`prop:dKA`): the image
    of a domain operation forms a bounded distributive lattice.
  - `KAD.toDomainOp`, `KAD.isCompl_a_d`, `KAD.instBooleanAlgebraTest`: in every KAD, `d = a ∘ a`
    is a domain operation, `a(x)` complements `d(x)`, and `d(K)` is a Boolean algebra.
  - `DomainOp.eq_of_isCompl_negCone`: locality forces every complemented element of the negative
    cone into the image of `d` (Desharnais–Struth Theorem 8.5).
- Section 4 (`sec:KAt`):
  - `RelKA.toKAt` (Example 1): relational domain/antidomain makes `RelKA S` a `KAt` (and `KAD`).
  - `KAD.toKAt`: every `KAD` is a `KAt`.
  - `KAt.range_t_closed` (`lem:tK-welldef`): `t(K)` is closed under `0`, `1`, `+`, `*`, and `t'`.
  - `KAt.instBooleanAlgebraTest` (`thm:tK-BA`): `t(K)` is a Boolean algebra (Property P1).
  - `KAt.ofKleeneAlgebra` (`thm:KAexpands_toKAt`): every Kleene algebra expands to a `KAt` (P2),
    and `t(K)` need not be the maximal Boolean subalgebra of the negative cone (P3).
- Section 5 (`sec:ext`):
  - `SKAt.toPredomain`, `SKAt.t_le_of_le_t_mul`, `SKAt.ofKleeneAlgebra`: strong KAt satisfies
    (P0)–(P3), while adding locality destroys both (P2) and (P3).
- Section 7 (`sec:residual`):
  - `ResKAt.toKAt`: every residuated KAt is a KAt.
  - `JoinCompleteKA.toResKAt` (`thm:KAexpands_toResKAt`): every join-complete Kleene algebra
    expands to a residuated KAt.
  - `exists_ka_not_residuated`: not every Kleene algebra expands to a residuated KA or `ResKAt`.
- Appendix A (`sec:counterexamples`):
  - `A3`: 3-element KA with a non-local predomain admitting no domain operation / KAD.
  - `A4Printed` and `A4Repaired`: analysis of the printed 4-element table (where `3 * 3 = 3`
    makes `d(A4)` closed under `*`) and the repaired table (`2 * 2 = 2 * 3 = 3 * 2 = 3 * 3 = 2`)
    exhibiting `d(2) = 3 ≠ 2 = d(2) * d(2) ∉ d(A4')`.
-/

public section

namespace Papers.arxiv_2205_03311

open scoped Computability

universe u

/-! ### Section 3: Predomain, domain, and KAD -/

namespace Predomain

variable {K : Type u} [KleeneAlgebra K]

/-- Every predomain operation is monotone. -/
theorem d_mono (P : Predomain K) : Monotone P.d := by
  intro x y hxy
  rw [← add_eq_right_iff_le] at hxy ⊢
  rw [← P.d_add, hxy]

/-- In every predomain algebra, `d(1) = 1`. -/
@[simp]
theorem d_one (P : Predomain K) : P.d 1 = 1 :=
  le_antisymm (P.d_le_one 1) (by simpa only [mul_one] using P.le_d_mul 1)

/-- In every predomain algebra, `d(x) * x = x`. -/
@[simp]
theorem d_mul_self (P : Predomain K) (x : K) : P.d x * x = x :=
  le_antisymm (calc P.d x * x ≤ 1 * x := mul_left_mono (P.d_le_one x)
    _ = x := one_mul x) (P.le_d_mul x)

end Predomain

namespace DomainOp

variable {K : Type u} [KleeneAlgebra K]

/-- In a domain algebra, `d(d(x)) = d(x)`. -/
@[simp]
theorem d_idem (D : DomainOp K) (x : K) : D.d (D.d x) = D.d x := by
  calc D.d (D.d x) = D.d (1 * D.d x) := by rw [one_mul]
    _ = D.d (1 * x) := (D.d_mul_eq 1 x).symm
    _ = D.d x := by rw [one_mul]

/-- In a domain algebra, `d(x) * d(x) = d(x)`. -/
@[simp]
theorem d_mul_d_self (D : DomainOp K) (x : K) : D.d x * D.d x = D.d x := by
  apply le_antisymm
  · calc D.d x * D.d x ≤ D.d x * 1 := mul_right_mono (D.d_le_one x)
      _ = D.d x := mul_one _
  · calc D.d x ≤ D.d (D.d x) * D.d x := D.le_d_mul (D.d x)
      _ = D.d x * D.d x := by rw [D.d_idem]

/-- In a domain algebra, `d(d(x) * d(y)) = d(x) * d(y)`. -/
theorem d_mul_d (D : DomainOp K) (x y : K) : D.d (D.d x * D.d y) = D.d x * D.d y := by
  apply le_antisymm
  · have h1 : D.d (D.d x * D.d y) ≤ D.d x := by
      calc D.d (D.d x * D.d y) ≤ D.d (D.d x * 1) := D.d_mono (mul_right_mono (D.d_le_one y))
        _ = D.d (D.d x) := by rw [mul_one]
        _ = D.d x := D.d_idem x
    have h2 : D.d (D.d x * D.d y) ≤ D.d y := by
      calc D.d (D.d x * D.d y) ≤ D.d (1 * D.d y) := D.d_mono (mul_left_mono (D.d_le_one x))
        _ = D.d (D.d y) := by rw [one_mul]
        _ = D.d y := D.d_idem y
    calc D.d (D.d x * D.d y) = D.d (D.d x * D.d y) * D.d (D.d x * D.d y) :=
          (D.d_mul_d_self _).symm
      _ ≤ D.d x * D.d y := mul_le_mul' h1 h2
  · calc D.d x * D.d y ≤ D.d (D.d x * D.d y) * (D.d x * D.d y) := D.le_d_mul _
      _ ≤ D.d (D.d x * D.d y) * (1 * 1) :=
          mul_right_mono (mul_le_mul' (D.d_le_one x) (D.d_le_one y))
      _ = D.d (D.d x * D.d y) := by rw [one_mul, mul_one]

/-- Proposition 1 (part 1, `prop:dKA`): `d(K)` contains `0` and `1` and is closed under
`+` and `*`. -/
theorem range_d_closed (D : DomainOp K) :
    (0 : K) ∈ Set.range D.d ∧ (1 : K) ∈ Set.range D.d ∧
      (∀ x y, x ∈ Set.range D.d → y ∈ Set.range D.d → x + y ∈ Set.range D.d) ∧
      (∀ x y, x ∈ Set.range D.d → y ∈ Set.range D.d → x * y ∈ Set.range D.d) := by
  refine ⟨⟨0, D.d_zero⟩, ⟨1, D.d_one⟩, ?_, ?_⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, D.d_add x y⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨D.d x * D.d y, D.d_mul_d x y⟩

/-- Bundled elements of `d(K)` for a domain operation `D`. -/
@[ext]
structure Image (D : DomainOp K) where
  /-- Underlying Kleene algebra element. -/
  val : K
  /-- Witness that `val` lies in `Set.range D.d`. -/
  mem : val ∈ Set.range D.d

/-- Elements of `D.Image` are multiplicatively idempotent. -/
theorem Image.val_mul_self {D : DomainOp K} (a : D.Image) : a.val * a.val = a.val := by
  rcases a.mem with ⟨x, hx⟩
  rw [← hx, D.d_mul_d_self]

/-- Elements of `D.Image` lie below `1`. -/
theorem Image.val_le_one {D : DomainOp K} (a : D.Image) : a.val ≤ 1 := by
  rcases a.mem with ⟨x, hx⟩
  rw [← hx]
  exact D.d_le_one x

/-- Proposition 1 (part 2, `prop:dKA`): `(d(K), *, +, 1, 0)` is a distributive lattice. -/
instance instDistribLatticeImage (D : DomainOp K) : DistribLattice D.Image where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Image.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val + b.val, D.range_d_closed.2.2.1 _ _ a.mem b.mem⟩
  le_sup_left a b := by
    change a.val ≤ a.val + b.val
    rw [add_eq_sup]
    exact le_sup_left
  le_sup_right a b := by
    change b.val ≤ a.val + b.val
    rw [add_eq_sup]
    exact le_sup_right
  sup_le _ _ _ ha hb := add_le ha hb
  inf a b := ⟨a.val * b.val, D.range_d_closed.2.2.2 _ _ a.mem b.mem⟩
  inf_le_left a b := by
    change a.val * b.val ≤ a.val
    calc a.val * b.val ≤ a.val * 1 := mul_right_mono b.val_le_one
      _ = a.val := mul_one _
  inf_le_right a b := by
    change a.val * b.val ≤ b.val
    calc a.val * b.val ≤ 1 * b.val := mul_left_mono a.val_le_one
      _ = b.val := one_mul _
  le_inf a _ _ ha hb := (a.val_mul_self).symm.le.trans (mul_le_mul' ha hb)
  le_sup_inf a b c := by
    change (a.val + b.val) * (a.val + c.val) ≤ a.val + b.val * c.val
    have h1 : (a.val + b.val) * (a.val + c.val) =
        a.val * a.val + a.val * c.val + b.val * a.val + b.val * c.val := by
      rw [add_mul, mul_add, mul_add, ← add_assoc]
    rw [h1, a.val_mul_self]
    refine add_le (add_le (add_le ?_ ?_) ?_) ?_
    · rw [add_eq_sup]; exact le_sup_left
    · exact (calc a.val * c.val ≤ a.val * 1 := mul_right_mono c.val_le_one
        _ = a.val := mul_one _).trans (by rw [add_eq_sup]; exact le_sup_left)
    · exact (calc b.val * a.val ≤ 1 * a.val := mul_left_mono b.val_le_one
        _ = a.val := one_mul _).trans (by rw [add_eq_sup]; exact le_sup_left)
    · rw [add_eq_sup]; exact le_sup_right

/-- Proposition 1 (part 2, `prop:dKA`): `(d(K), *, +, 1, 0)` is bounded by `0` and `1`. -/
instance instBoundedOrderImage (D : DomainOp K) : BoundedOrder D.Image where
  top := ⟨1, D.range_d_closed.2.1⟩
  bot := ⟨0, D.range_d_closed.1⟩
  le_top a := a.val_le_one
  bot_le a := show (0 : K) ≤ a.val from zero_le_idem a.val

/-- Desharnais–Struth Theorem 8.5 (cited in Section 3 and Section 5): for any domain operation
`D`, every complemented element `b ≤ 1` of the negative cone satisfies `D.d b = b`, hence belongs
to `Set.range D.d`. -/
theorem eq_of_isCompl_negCone (D : DomainOp K) {b c : K} (hb : b ≤ 1)
    (hadd : b + c = 1) (hmul : c * b = 0) : D.d b = b := by
  apply le_antisymm
  · have hc0 : D.d (c * D.d b) = 0 := by
      rw [← D.d_mul_eq c b, hmul, D.d_zero]
    have hcdb : c * D.d b = 0 := by
      rw [← le_zero_iff_eq_zero]
      calc c * D.d b ≤ D.d (c * D.d b) * (c * D.d b) := D.le_d_mul _
        _ = 0 := by rw [hc0, zero_mul]
    calc D.d b = 1 * D.d b := (one_mul _).symm
      _ = (b + c) * D.d b := by rw [hadd]
      _ = b * D.d b + c * D.d b := add_mul _ _ _
      _ = b * D.d b := by rw [hcdb, add_zero]
      _ ≤ b * 1 := mul_right_mono (D.d_le_one b)
      _ = b := mul_one b
  · calc b ≤ D.d b * b := D.le_d_mul b
      _ ≤ D.d b * 1 := mul_right_mono hb
      _ = D.d b := mul_one _

end DomainOp

namespace KAD

variable {K : Type u} [KleeneAlgebra K]

/-- In a `KAD`, `a(x) ≤ 1`. -/
theorem a_le_one (D : KAD K) (x : K) : D.a x ≤ 1 := by
  rw [← D.a_add_aa x, add_eq_sup]
  exact le_sup_left

/-- In a `KAD`, `d(x) ≤ 1`. -/
theorem d_le_one (D : KAD K) (x : K) : D.d x ≤ 1 := by
  rw [D.d_eq, ← D.a_add_aa x, add_eq_sup]
  exact le_sup_right

/-- In a `KAD`, `d(x) * x = x`. -/
@[simp]
theorem d_mul_self (D : KAD K) (x : K) : D.d x * x = x := by
  calc D.d x * x = 0 + D.d x * x := (zero_add _).symm
    _ = D.a x * x + D.a (D.a x) * x := by rw [D.a_mul_self, D.d_eq]
    _ = (D.a x + D.a (D.a x)) * x := (add_mul _ _ _).symm
    _ = 1 * x := by rw [D.a_add_aa]
    _ = x := one_mul x

/-- In a `KAD`, `a(1) = 0`. -/
@[simp]
theorem a_one (D : KAD K) : D.a 1 = 0 := by
  simpa only [mul_one] using D.a_mul_self 1

/-- In a `KAD`, `a(0) = 1`. -/
@[simp]
theorem a_zero (D : KAD K) : D.a 0 = 1 := by
  have h := D.a_add_aa 1
  rwa [D.a_one, zero_add] at h

/-- In a `KAD`, `d(0) = 0`. -/
@[simp]
theorem d_zero (D : KAD K) : D.d 0 = 0 := by
  rw [D.d_eq, D.a_zero, D.a_one]

/-- In a `KAD`, `d(1) = 1`. -/
@[simp]
theorem d_one (D : KAD K) : D.d 1 = 1 := by
  rw [D.d_eq, D.a_one, D.a_zero]

/-- In a `KAD`, `a(a(a(x))) = a(x)`. -/
@[simp]
theorem a_a_a (D : KAD K) (x : K) : D.a (D.a (D.a x)) = D.a x := by
  apply le_antisymm
  · calc D.a (D.a (D.a x)) = D.a (D.a (D.a x)) * 1 := (mul_one _).symm
      _ = D.a (D.a (D.a x)) * (D.a x + D.a (D.a x)) := by rw [D.a_add_aa]
      _ = D.a (D.a (D.a x)) * D.a x + D.a (D.a (D.a x)) * D.a (D.a x) := mul_add _ _ _
      _ = D.a (D.a (D.a x)) * D.a x := by rw [D.a_mul_self, add_zero]
      _ ≤ 1 * D.a x := mul_left_mono (D.a_le_one _)
      _ = D.a x := one_mul _
  · calc D.a x = D.d (D.a x) * D.a x := (D.d_mul_self (D.a x)).symm
      _ ≤ D.d (D.a x) * 1 := mul_right_mono (D.a_le_one x)
      _ = D.a (D.a (D.a x)) := by rw [mul_one, D.d_eq]

/-- In a `KAD`, `d(a(x)) = a(x)`. -/
@[simp]
theorem d_a (D : KAD K) (x : K) : D.d (D.a x) = D.a x := by
  rw [D.d_eq, D.a_a_a]

/-- In a `KAD`, `a(x) * d(x) = 0`. -/
@[simp]
theorem a_mul_d (D : KAD K) (x : K) : D.a x * D.d x = 0 := by
  rw [← D.a_a_a x, D.d_eq]
  exact D.a_mul_self (D.a (D.a x))

/-- In a `KAD`, `d(x) * a(x) = 0`. -/
@[simp]
theorem d_mul_a (D : KAD K) (x : K) : D.d x * D.a x = 0 := by
  rw [D.d_eq]
  exact D.a_mul_self (D.a x)

/-- Galois characterization of antidomain on the negative cone: for any `p ≤ 1`,
`p * x = 0 ↔ p ≤ a(x)`. -/
theorem mul_eq_zero_iff_le_a (D : KAD K) {p x : K} (hp : p ≤ 1) :
    p * x = 0 ↔ p ≤ D.a x := by
  constructor
  · intro hpx
    have h1 : D.a (p * D.d x) = 1 := by
      apply le_antisymm (D.a_le_one _)
      calc (1 : K) = D.a 0 := D.a_zero.symm
        _ = D.a (p * x) := by rw [hpx]
        _ ≤ D.a (p * D.d x) := by rw [D.d_eq]; exact D.a_mul_le p x
    have h2 : p * D.d x = 0 := by
      calc p * D.d x = 1 * (p * D.d x) := (one_mul _).symm
        _ = D.a (p * D.d x) * (p * D.d x) := by rw [h1]
        _ = 0 := D.a_mul_self _
    calc p = p * 1 := (mul_one p).symm
      _ = p * (D.a x + D.d x) := by rw [D.d_eq, D.a_add_aa]
      _ = p * D.a x + p * D.d x := mul_add _ _ _
      _ = p * D.a x := by rw [h2, add_zero]
      _ ≤ 1 * D.a x := mul_left_mono hp
      _ = D.a x := one_mul _
  · intro hpa
    rw [← le_zero_iff_eq_zero]
    calc p * x ≤ D.a x * x := mul_left_mono hpa
      _ = 0 := D.a_mul_self x

/-- Antidomain is antitone. -/
theorem a_anti (D : KAD K) : Antitone D.a := by
  intro x y hxy
  refine (D.mul_eq_zero_iff_le_a (D.a_le_one y)).1 ?_
  rw [← le_zero_iff_eq_zero]
  calc D.a y * x ≤ D.a y * y := mul_right_mono hxy
    _ = 0 := D.a_mul_self y

/-- Domain is monotone in a `KAD`. -/
theorem d_mono (D : KAD K) : Monotone D.d := fun _ _ h ↦ by
  rw [D.d_eq, D.d_eq]
  exact D.a_anti (D.a_anti h)

/-- Antidomain satisfies `a(x) * a(x) = a(x)`. -/
@[simp]
theorem a_mul_a_self (D : KAD K) (x : K) : D.a x * D.a x = D.a x := by
  calc D.a x * D.a x = D.a x * D.a x + 0 := (add_zero _).symm
    _ = D.a x * D.a x + D.a x * D.d x := by rw [D.a_mul_d]
    _ = D.a x * (D.a x + D.d x) := (mul_add _ _ _).symm
    _ = D.a x * 1 := by rw [D.d_eq, D.a_add_aa]
    _ = D.a x := mul_one _

/-- De Morgan law `a(x + y) = a(x) * a(y)` in a `KAD`. -/
theorem a_add (D : KAD K) (x y : K) : D.a (x + y) = D.a x * D.a y := by
  apply le_antisymm
  · calc D.a (x + y) = D.a (x + y) * D.a (x + y) := (D.a_mul_a_self _).symm
      _ ≤ D.a x * D.a y :=
        mul_le_mul' (D.a_anti (by rw [add_eq_sup]; exact le_sup_left))
          (D.a_anti (by rw [add_eq_sup]; exact le_sup_right))
  · refine (D.mul_eq_zero_iff_le_a ((mul_le_mul' (D.a_le_one x) (D.a_le_one y)).trans
      (by rw [one_mul]))).1 ?_
    rw [mul_add, ← le_zero_iff_eq_zero, add_le_iff]
    constructor
    · calc D.a x * D.a y * x ≤ D.a x * 1 * x :=
            mul_left_mono (mul_right_mono (D.a_le_one y))
        _ = D.a x * x := by rw [mul_one]
        _ = 0 := D.a_mul_self x
    · calc D.a x * D.a y * y = D.a x * (D.a y * y) := mul_assoc _ _ _
        _ = 0 := by rw [D.a_mul_self, mul_zero]
        _ ≤ 0 := le_rfl

/-- Additivity of domain `d(x + y) = d(x) + d(y)` in a `KAD`. -/
theorem d_add (D : KAD K) (x y : K) : D.d (x + y) = D.d x + D.d y := by
  apply le_antisymm
  · calc D.d (x + y) = D.d (x + y) * 1 := (mul_one _).symm
      _ = D.d (x + y) * (D.d x + D.a x) := by rw [add_comm (D.d x), D.d_eq x, D.a_add_aa]
      _ = D.d (x + y) * D.d x + D.d (x + y) * D.a x := mul_add _ _ _
      _ = D.d (x + y) * D.d x + D.d (x + y) * D.a x * 1 := by rw [mul_one]
      _ = D.d (x + y) * D.d x + D.d (x + y) * D.a x * (D.d y + D.a y) := by
          rw [add_comm (D.d y), D.d_eq y, D.a_add_aa]
      _ = D.d (x + y) * D.d x +
          (D.d (x + y) * D.a x * D.d y + D.d (x + y) * (D.a x * D.a y)) := by
          rw [mul_add, mul_assoc (D.d (x + y)) (D.a x) (D.a y)]
      _ = D.d (x + y) * D.d x + D.d (x + y) * D.a x * D.d y := by
          rw [← D.a_add, D.d_mul_a, add_zero]
      _ ≤ 1 * D.d x + 1 * 1 * D.d y :=
          add_le_add (mul_left_mono (D.d_le_one _))
            (mul_left_mono (mul_le_mul' (D.d_le_one _) (D.a_le_one _)))
      _ = D.d x + D.d y := by rw [one_mul, one_mul, one_mul]
  · exact add_le (D.d_mono (by rw [add_eq_sup]; exact le_sup_left))
      (D.d_mono (by rw [add_eq_sup]; exact le_sup_right))

/-- Locality of antidomain `a(x * y) = a(x * d(y))` in a `KAD`. -/
theorem a_mul_eq (D : KAD K) (x y : K) : D.a (x * y) = D.a (x * D.d y) := by
  apply le_antisymm (by rw [D.d_eq]; exact D.a_mul_le x y)
  refine (D.mul_eq_zero_iff_le_a (D.a_le_one _)).1 ?_
  calc D.a (x * D.d y) * (x * y) = D.a (x * D.d y) * (x * (D.d y * y)) := by rw [D.d_mul_self]
    _ = (D.a (x * D.d y) * (x * D.d y)) * y := by rw [mul_assoc, mul_assoc]
    _ = 0 := by rw [D.a_mul_self, zero_mul]

/-- Locality of domain `d(x * y) = d(x * d(y))` in a `KAD`. -/
theorem d_mul_eq (D : KAD K) (x y : K) : D.d (x * y) = D.d (x * D.d y) := by
  rw [D.d_eq, D.d_eq, D.a_mul_eq]

/-- Lemma (Section 3, `sec:KAD`, citing Desharnais–Struth 2011): in every `KAD`,
`d(x) = a(a(x))` is a domain operation. -/
def toDomainOp (D : KAD K) : DomainOp K where
  d := D.d
  le_d_mul x := (D.d_mul_self x).symm.le
  d_mul_le x y := (D.d_mul_eq x y).le
  d_le_one := D.d_le_one
  d_zero := D.d_zero
  d_add := D.d_add
  d_mul_eq := D.d_mul_eq

/-- Lemma (Section 3, `sec:KAD`, second half): in every `KAD`, `a(x)` lies in `d(K)` and is a
complement of `d(x)`. -/
theorem isCompl_a_d (D : KAD K) (x : K) :
    D.a x ∈ Set.range D.d ∧ D.a x + D.d x = 1 ∧ D.a x * D.d x = 0 ∧ D.d x * D.a x = 0 :=
  ⟨⟨D.a x, D.d_a x⟩, by rw [D.d_eq]; exact D.a_add_aa x, D.a_mul_d x, D.d_mul_a x⟩

/-- Proposition (Section 4, `sec:KAt`): every `KAD` is a `KAt` with `t = d` and `t' = a`. -/
def toKAt (D : KAD K) : KAt K where
  t := D.d
  t' := D.a
  t_zero := D.d_zero
  t_one := D.d_one
  t_add_t x y := by
    have hid : ∀ z, D.d (D.d z) = D.d z := fun z ↦ D.toDomainOp.d_idem z
    rw [D.d_add, hid, hid]
  t_mul_t x y := D.toDomainOp.d_mul_d x y
  t_mul_self x := D.toDomainOp.d_mul_d_self x
  t_le_one := D.d_le_one
  one_le_t'_add_t x := by rw [D.d_eq, D.a_a_a, D.a_add_aa]
  t'_mul_t_le_zero x := by rw [D.d_eq, D.a_a_a, ← D.d_eq, D.a_mul_d]
  t'_eq_t_t' x := by rw [D.d_eq, D.a_a_a, D.d_a]

/-- Characterization of `(D.toKAt).t`. -/
theorem toKAt_t (D : KAD K) (x : K) : D.toKAt.t x = D.d x := by rfl

/-- Characterization of `(D.toKAt).t'`. -/
theorem toKAt_t' (D : KAD K) (x : K) : D.toKAt.t' x = D.a x := by rfl

/-- Every `KAD` is in fact a strong `KAt` (`SKAt`). -/
def toSKAt (D : KAD K) : SKAt K where
  __ := D.toKAt
  t_add := D.d_add
  le_t_mul x := (D.d_mul_self x).symm.le
  t_t_mul_le x y := by
    calc D.d (D.d x * y) = D.d (D.d x * D.d y) := D.d_mul_eq _ _
      _ = D.d x * D.d y := D.toDomainOp.d_mul_d x y
      _ ≤ D.d x * 1 := mul_right_mono (D.d_le_one y)
      _ = D.d x := mul_one _
  t_mul_le_t_mul_t x y := (D.d_mul_eq x y).le

/-- Desharnais–Struth Theorem 8.5 for `KAD`: every complemented element of the negative cone
belongs to `d(K)`. -/
theorem mem_range_d_of_isCompl_negCone (D : KAD K) {b c : K} (hb : b ≤ 1)
    (hadd : b + c = 1) (hmul : c * b = 0) : b ∈ Set.range D.d :=
  ⟨b, D.toDomainOp.eq_of_isCompl_negCone hb hadd hmul⟩

end KAD

/-! ### Section 4: One-sorted Kleene algebras with tests (KAt) -/

namespace KAt

section

variable {K : Type u} [KleeneAlgebra K]

/-- In every `KAt`, `t(t(x)) = t(x)`. -/
@[simp]
theorem t_idem (𝒜 : KAt K) (x : K) : 𝒜.t (𝒜.t x) = 𝒜.t x := by
  calc 𝒜.t (𝒜.t x) = 𝒜.t (𝒜.t x * 1) := by rw [mul_one]
    _ = 𝒜.t (𝒜.t x * 𝒜.t 1) := by rw [𝒜.t_one]
    _ = 𝒜.t x * 𝒜.t 1 := 𝒜.t_mul_t x 1
    _ = 𝒜.t x := by rw [𝒜.t_one, mul_one]

/-- Every element in `Set.range 𝒜.t` is a fixed point of `𝒜.t`. -/
theorem t_eq_self_of_mem_range (𝒜 : KAt K) {x : K} (hx : x ∈ Set.range 𝒜.t) :
    𝒜.t x = x := by
  rcases hx with ⟨y, rfl⟩
  exact 𝒜.t_idem y

/-- Lemma (`lem:tK-welldef`, Section 4): in every `KAt`, `t(K)` contains `0` and `1` and is
closed under `+`, `*`, and `t'`. -/
theorem range_t_closed (𝒜 : KAt K) :
    (0 : K) ∈ Set.range 𝒜.t ∧ (1 : K) ∈ Set.range 𝒜.t ∧
      (∀ x y, x ∈ Set.range 𝒜.t → y ∈ Set.range 𝒜.t → x + y ∈ Set.range 𝒜.t) ∧
      (∀ x y, x ∈ Set.range 𝒜.t → y ∈ Set.range 𝒜.t → x * y ∈ Set.range 𝒜.t) ∧
      (∀ x, x ∈ Set.range 𝒜.t → 𝒜.t' x ∈ Set.range 𝒜.t) := by
  refine ⟨⟨0, 𝒜.t_zero⟩, ⟨1, 𝒜.t_one⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨𝒜.t x + 𝒜.t y, 𝒜.t_add_t x y⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨𝒜.t x * 𝒜.t y, 𝒜.t_mul_t x y⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨𝒜.t' (𝒜.t x), (𝒜.t'_eq_t_t' x).symm⟩

/-- Every `KAt` induces a `KAT` whose test algebra is `t(K)` with complement `t'`. -/
def toKAT (𝒜 : KAt K) : KAT K where
  tests := Set.range 𝒜.t
  neg := 𝒜.t'
  zero_mem := 𝒜.range_t_closed.1
  one_mem := 𝒜.range_t_closed.2.1
  add_mem hx hy := 𝒜.range_t_closed.2.2.1 _ _ hx hy
  mul_mem hx hy := 𝒜.range_t_closed.2.2.2.1 _ _ hx hy
  neg_mem hx := 𝒜.range_t_closed.2.2.2.2 _ hx
  le_one := by rintro _ ⟨x, rfl⟩; exact 𝒜.t_le_one x
  mul_self := by rintro _ ⟨x, rfl⟩; exact 𝒜.t_mul_self x
  neg_add := by
    rintro _ ⟨x, rfl⟩
    apply le_antisymm _ (𝒜.one_le_t'_add_t x)
    have h1 : 𝒜.t' (𝒜.t x) ≤ 1 := by
      rw [𝒜.t'_eq_t_t' x]
      exact 𝒜.t_le_one _
    exact add_le h1 (𝒜.t_le_one x)
  neg_mul := by
    rintro _ ⟨x, rfl⟩
    exact le_zero_iff_eq_zero.1 (𝒜.t'_mul_t_le_zero x)

/-- Test carrier of `𝒜.toKAT`. -/
theorem toKAT_tests (𝒜 : KAt K) : 𝒜.toKAT.tests = Set.range 𝒜.t := by rfl

/-- Test complement of `𝒜.toKAT`. -/
theorem toKAT_neg (𝒜 : KAt K) (x : K) : 𝒜.toKAT.neg x = 𝒜.t' x := by rfl

/-- Bundled elements of the test algebra `t(K)` of a `KAt`. -/
abbrev Test (𝒜 : KAt K) := 𝒜.toKAT.Test

/-- Theorem (`thm:tK-BA`, Section 4, Property P1): for every `KAt` `𝒜`, the test algebra
`t(𝒜) = (t(K), *, +, 1, 0, t')` is a Boolean algebra. -/
instance instBooleanAlgebraTest (𝒜 : KAt K) : BooleanAlgebra 𝒜.Test :=
  KAT.instBooleanAlgebraTest 𝒜.toKAT

end

/-- Theorem (`thm:KAexpands_toKAt`, Section 4, Property P2): every Kleene algebra expands to
a `KAt`. -/
noncomputable def ofKleeneAlgebra (K : Type u) [KleeneAlgebra K] : KAt K := by
  classical
  exact
    { t := fun x ↦ if x = 0 then 0 else 1
      t' := fun x ↦ if x = 1 then 0 else if x = 0 then 1 else x
      t_zero := by simp
      t_one := by
        by_cases h : (1 : K) = 0 <;> simp [h]
      t_add_t := fun x y ↦ by
        by_cases h1 : (1 : K) = 0
        · have hx : x = 0 := by rw [← mul_one x, h1, mul_zero]
          have hy : y = 0 := by rw [← mul_one y, h1, mul_zero]
          simp [hx, hy]
        · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, h1]
      t_mul_t := fun x y ↦ by
        by_cases h1 : (1 : K) = 0
        · have hx : x = 0 := by rw [← mul_one x, h1, mul_zero]
          have hy : y = 0 := by rw [← mul_one y, h1, mul_zero]
          simp [hx, hy]
        · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, h1]
      t_mul_self := fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
      t_le_one := fun x ↦ by
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx]
      one_le_t'_add_t := fun x ↦ by
        by_cases h1 : (1 : K) = 0
        · simp [h1]
        · by_cases hx : x = 0 <;> simp [hx, Ne.symm h1]
      t'_mul_t_le_zero := fun x ↦ by
        by_cases h1 : (1 : K) = 0
        · simp [h1]
        · by_cases hx : x = 0 <;> simp [hx, Ne.symm h1]
      t'_eq_t_t' := fun x ↦ by
        by_cases h1 : (1 : K) = 0
        · simp [h1]
        · by_cases hx : x = 0 <;> simp [hx, h1, Ne.symm h1] }

end KAt

/-- Theorem (Section 3, `sec:KAD`, citing Desharnais–Struth 2011): in every `KAD`,
`d(K) = (d(K), *, +, 1, 0, a)` is a Boolean algebra. -/
instance KAD.instBooleanAlgebraTest {K : Type u} [KleeneAlgebra K] (D : KAD K) :
    BooleanAlgebra D.toKAt.Test :=
  KAt.instBooleanAlgebraTest D.toKAt

/-! ### Relational KAD, KAt, and sKAt (Section 4 Example 1 & Section 6) -/

namespace RelKA

variable {S : Type u}

/-- The full relational Kleene algebra `RelKA S` forms a `KAD` under relational antidomain
`a(R) = {(s, s) | ¬ ∃ u, (s, u) ∈ R}` (Section 3 & Section 4 Example 1). -/
def toKAD (S : Type u) : KAD (RelKA S) where
  a := antidomRel
  a_mul_self R := RelKA.ext <| by
    ext ⟨a, b⟩
    simp only [mul_rel, SetRel.mem_comp, mem_antidomRel, zero_rel, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨c, ⟨rfl, hna⟩, hcb⟩
    exact hna ⟨b, hcb⟩
  a_mul_le R T := by
    rintro ⟨a, b⟩ h
    rw [mem_antidomRel] at h ⊢
    rcases h with ⟨rfl, hna⟩
    refine ⟨rfl, ?_⟩
    rintro ⟨c, ⟨d, had, hdc⟩⟩
    rw [mem_antidomRel] at hdc
    rcases hdc with ⟨rfl, hnd⟩
    have hex : ∃ e, (d, e) ∈ T.rel := by
      by_contra hno
      exact hnd ⟨d, mem_antidomRel.2 ⟨rfl, hno⟩⟩
    rcases hex with ⟨e, hde⟩
    exact hna ⟨e, ⟨d, had, hde⟩⟩
  a_add_aa R := RelKA.ext <| by
    ext ⟨a, b⟩
    simp only [add_rel, Set.mem_union, mem_antidomRel, one_rel, SetRel.mem_id]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
    · rintro rfl
      by_cases h : ∃ v, (a, v) ∈ R.rel
      · right
        refine ⟨rfl, ?_⟩
        rintro ⟨v, _, hna⟩
        exact hna h
      · exact Or.inl ⟨rfl, h⟩

/-- The domain operator `d = a ∘ a` of `RelKA.toKAD S` coincides with relational domain
`domRel`. -/
theorem toKAD_d_eq_domRel (R : RelKA S) : (RelKA.toKAD S).d R = domRel R := by
  ext ⟨a, b⟩
  rw [KAD.d_eq]
  change (a, b) ∈ (antidomRel (antidomRel R)).rel ↔ (a, b) ∈ (domRel R).rel
  simp only [mem_antidomRel, mem_domRel]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    by_contra hno
    exact h ⟨a, rfl, hno⟩
  · rintro ⟨rfl, hex⟩
    refine ⟨rfl, ?_⟩
    rintro ⟨v, rfl, hno⟩
    exact hno hex

/-- Example 1 (Section 4, `sec:KAt`): `RelKA S` with `t = domRel` and `t' = antidomRel` is a
`KAt`. -/
def toKAt (S : Type u) : KAt (RelKA S) :=
  { (RelKA.toKAD S).toKAt with
    t := domRel
    t' := antidomRel
    t_zero := by rw [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).d_zero
    t_one := by rw [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).d_one
    t_add_t := fun x y ↦ by
      simp only [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).toKAt.t_add_t x y
    t_mul_t := fun x y ↦ by
      simp only [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).toKAt.t_mul_t x y
    t_mul_self := fun x ↦ by
      simp only [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).toKAt.t_mul_self x
    t_le_one := fun x ↦ by
      simp only [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).toKAt.t_le_one x
    one_le_t'_add_t := fun x ↦ by
      simp only [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).toKAt.one_le_t'_add_t x
    t'_mul_t_le_zero := fun x ↦ by
      simp only [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).toKAt.t'_mul_t_le_zero x
    t'_eq_t_t' := fun x ↦ by
      simp only [← toKAD_d_eq_domRel]; exact (RelKA.toKAD S).toKAt.t'_eq_t_t' x }

/-- `RelKA S` with `t = domRel` and `t' = antidomRel` is a strong `KAt` (`SKAt`). -/
def toSKAt (S : Type u) : SKAt (RelKA S) :=
  { toKAt S with
    t_add := fun x y ↦ by
      change domRel (x + y) = domRel x + domRel y
      simp only [← toKAD_d_eq_domRel]
      exact (RelKA.toKAD S).d_add x y
    le_t_mul := fun x ↦ by
      change x ≤ domRel x * x
      simp only [← toKAD_d_eq_domRel]
      exact (RelKA.toKAD S).toSKAt.le_t_mul x
    t_t_mul_le := fun x y ↦ by
      change domRel (domRel x * y) ≤ domRel x
      simp only [← toKAD_d_eq_domRel]
      exact (RelKA.toKAD S).toSKAt.t_t_mul_le x y
    t_mul_le_t_mul_t := fun x y ↦ by
      change domRel (x * y) ≤ domRel (x * domRel y)
      simp only [← toKAD_d_eq_domRel]
      exact (RelKA.toKAD S).toSKAt.t_mul_le_t_mul_t x y }

/-- `(RelKA.toKAD S).toKAt` coincides with `RelKA.toKAt S`. -/
theorem toKAD_toKAt_eq (S : Type u) : (RelKA.toKAD S).toKAt = RelKA.toKAt S :=
  KAt.ext (funext fun R ↦ toKAD_d_eq_domRel R) rfl

/-- `(RelKA.toSKAt S).toKAt` coincides with `RelKA.toKAt S`. -/
theorem toSKAt_toKAt_eq (S : Type u) : (RelKA.toSKAt S).toKAt = RelKA.toKAt S := by rfl

/-- The range of relational domain `domRel` on `RelKA S` is the entire negative cone `{R | R ≤ 1}`,
so `fullKAT S` expands to `toKAt S` (and hence to `toSKAt S` and `toKAD S`). -/
theorem fullKAT_expandsTo_toKAt (S : Type u) : ExpandsTo (fullKAT S) (toKAt S) := by
  rw [expandsTo_iff]
  ext R
  rw [mem_fullKAT_tests]
  simp only [Set.mem_range, toKAt]
  constructor
  · intro hR
    refine ⟨R, RelKA.ext ?_⟩
    ext ⟨a, b⟩
    simp only [mem_domRel]
    constructor
    · rintro ⟨rfl, v, hav⟩
      have h := hR hav
      rw [one_rel, SetRel.mem_id] at h
      subst h
      exact hav
    · intro hab
      have h := hR hab
      rw [one_rel, SetRel.mem_id] at h
      subst h
      exact ⟨rfl, a, hab⟩
  · rintro ⟨T, rfl⟩ ⟨a, b⟩ h
    rw [mem_domRel] at h
    rcases h with ⟨rfl, _⟩
    exact rfl

end RelKA

/-! ### Section 5: Strong KAt (sKAt) and Properties (P2), (P3) -/

namespace SKAt

section

variable {K : Type u} [KleeneAlgebra K]

/-- In an `SKAt`, `t` is monotone (Section 5, `sec:ext`). -/
theorem t_mono (𝒮 : SKAt K) : Monotone 𝒮.t := by
  intro x y hxy
  rw [← add_eq_right_iff_le] at hxy ⊢
  rw [← 𝒮.t_add, hxy]

/-- In an `SKAt`, `t(x)` is the least left preserver among tests:
`x ≤ t(y) * x → t(x) ≤ t(y)` (Section 5, `sec:ext`). -/
theorem t_le_of_le_t_mul (𝒮 : SKAt K) {x y : K} (h : x ≤ 𝒮.t y * x) : 𝒮.t x ≤ 𝒮.t y :=
  (𝒮.t_mono h).trans (𝒮.t_t_mul_le y x)

/-- In every `SKAt`, `t` is a predomain operation (Section 5, `sec:ext`). -/
def toPredomain (𝒮 : SKAt K) : Predomain K where
  d := 𝒮.t
  le_d_mul := 𝒮.le_t_mul
  d_mul_le := 𝒮.t_mul_le_t_mul_t
  d_le_one := 𝒮.t_le_one
  d_zero := 𝒮.t_zero
  d_add := 𝒮.t_add

/-- Adding locality `t(x * t(y)) ≤ t(x * y)` to an `SKAt` yields a `DomainOp` and forces every
complemented element of the negative cone into `t(K)` (Section 5: locality destroys P3). -/
theorem locality_forces_maxBoolSubalg (𝒮 : SKAt K)
    (hloc : ∀ x y : K, 𝒮.t (x * 𝒮.t y) ≤ 𝒮.t (x * y)) {b c : K}
    (hb : b ≤ 1) (hadd : b + c = 1) (hmul : c * b = 0) : b ∈ Set.range 𝒮.t := by
  let D : DomainOp K :=
    { 𝒮.toPredomain with
      d_mul_eq := fun x y ↦ le_antisymm (𝒮.t_mul_le_t_mul_t x y) (hloc x y) }
  exact ⟨b, D.eq_of_isCompl_negCone hb hadd hmul⟩

end

/-- Section 5 (`sec:ext`): every Kleene algebra expands to a strong `KAt` (`SKAt`) via the
two-element construction of Theorem `thm:KAexpands_toKAt` (Property P2 for `sKAt`). -/
noncomputable def ofKleeneAlgebra (K : Type u) [KleeneAlgebra K] : SKAt K := by
  classical
  exact
    { KAt.ofKleeneAlgebra K with
      t_add := fun x y ↦ by
        change (if x + y = 0 then (0 : K) else 1) =
          (if x = 0 then (0 : K) else 1) + (if y = 0 then (0 : K) else 1)
        by_cases hx : x = 0 <;> by_cases hy : y = 0
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · have hxy : x + y ≠ 0 := fun h ↦ hx (add_eq_zero_iff.1 h).1
          simp only [hx, hy, hxy, ↓reduceIte, add_idem]
      le_t_mul := fun x ↦ by
        change x ≤ (if x = 0 then (0 : K) else 1) * x
        by_cases hx : x = 0 <;> simp [hx]
      t_t_mul_le := fun x y ↦ by
        change (if (if x = 0 then (0 : K) else 1) * y = 0 then (0 : K) else 1) ≤
          if x = 0 then (0 : K) else 1
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hy : y = 0
          · simp [hx, hy]
          · simp [hx, hy]
      t_mul_le_t_mul_t := fun x y ↦ by
        change (if x * y = 0 then (0 : K) else 1) ≤
          if x * (if y = 0 then (0 : K) else 1) = 0 then (0 : K) else 1
        by_cases hy : y = 0
        · simp [hy]
        · by_cases hx : x = 0
          · simp [hx, hy]
          · by_cases hxy : x * y = 0 <;> simp [hx, hy, hxy] }

end SKAt

/-- Property (P3) for `KAt` and `SKAt` (Sections 4–5): the test algebra `t(K)` need not be the
maximal Boolean subalgebra of the negative cone. Concretely, in `RelKA Bool`, the complemented
negative-cone element `{(false, false)}` does not lie in `Set.range (SKAt.ofKleeneAlgebra _).t`. -/
theorem exists_skat_testAlg_ne_maxBoolSubalg :
    ∃ (𝒮 : SKAt (RelKA Bool)) (b c : RelKA Bool),
      b ≤ 1 ∧ c ≤ 1 ∧ b + c = 1 ∧ b * c = 0 ∧ c * b = 0 ∧ b ∉ Set.range 𝒮.t := by
  classical
  let 𝒮 := SKAt.ofKleeneAlgebra (RelKA Bool)
  let b : RelKA Bool := ⟨{(false, false)}⟩
  let c : RelKA Bool := ⟨{(true, true)}⟩
  refine ⟨𝒮, b, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ h
    rw [Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨x, y⟩ h
    rw [Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl
  · ext ⟨x, y⟩
    simp only [RelKA.add_rel, Set.mem_union, Set.mem_singleton_iff, RelKA.one_rel, SetRel.mem_id,
      b, c]
    cases x <;> cases y <;> simp
  · ext ⟨x, y⟩
    simp only [RelKA.mul_rel, SetRel.mem_comp, Set.mem_singleton_iff, RelKA.zero_rel,
      Set.mem_empty_iff_false, iff_false, b, c]
    rintro ⟨z, h1, h2⟩
    cases h1
    cases h2
  · ext ⟨x, y⟩
    simp only [RelKA.mul_rel, SetRel.mem_comp, Set.mem_singleton_iff, RelKA.zero_rel,
      Set.mem_empty_iff_false, iff_false, b, c]
    rintro ⟨z, h1, h2⟩
    cases h1
    cases h2
  · rintro ⟨R, hR⟩
    change (if R = 0 then (0 : RelKA Bool) else 1) = b at hR
    by_cases h0 : R = 0
    · simp only [h0, ↓reduceIte] at hR
      have hmem : (false, false) ∈ (0 : RelKA Bool).rel := by rw [hR]; exact rfl
      exact hmem
    · simp only [h0, ↓reduceIte] at hR
      have hmem : (true, true) ∈ b.rel := by rw [← hR]; rfl
      cases hmem

/-! ### Section 7: Residuated Kleene algebras and residuated KAt -/

namespace ResKAt

variable {K : Type u} [KleeneAlgebra K]

/-- In every `ResKAt`, `t(t(x)) = t(x)`. -/
@[simp]
theorem t_idem (R : ResKAt K) (x : K) : R.t (R.t x) = R.t x := by
  calc R.t (R.t x) = R.t (R.t x * 1) := by rw [mul_one]
    _ = R.t (R.t x * R.t 1) := by rw [R.t_one]
    _ = R.t x * R.t 1 := R.t_mul_t x 1
    _ = R.t x := by rw [R.t_one, mul_one]

/-- Proposition (Section 7, `sec:residual`): every residuated `KAt` is a `KAt` with
`t'(x) = t(t(x) → 0)`. -/
def toKAt (R : ResKAt K) : KAt K where
  t := R.t
  t' := R.t'
  t_zero := R.t_zero
  t_one := R.t_one
  t_add_t := R.t_add_t
  t_mul_t := R.t_mul_t
  t_mul_self := R.t_mul_self
  t_le_one := R.t_le_one
  one_le_t'_add_t x := by
    rw [R.t'_eq, R.t_idem]
    exact R.one_le_t_res_add_t x
  t'_mul_t_le_zero x := by
    rw [R.t'_eq, R.t_idem]
    exact R.t_res_mul_t_le_zero x
  t'_eq_t_t' x := by
    rw [R.t'_eq, R.t_idem, R.t_idem]

end ResKAt

namespace JoinCompleteKA

/-- Every join-complete Kleene algebra is residuated via `x → y := sSup {z | z * x ≤ y}`
(Section 7, proof of `thm:KAexpands_toResKAt`). -/
def toResKA (K : Type u) [JoinCompleteKA K] : ResKA K where
  res x y := sSup {z : K | z * x ≤ y}
  mul_le_iff_le_res a x y := by
    constructor
    · intro h
      exact le_sSup h
    · intro h
      calc a * x ≤ sSup {z : K | z * x ≤ y} * x := mul_left_mono h
        _ = ⨆ z ∈ {z : K | z * x ≤ y}, z * x := JoinCompleteKA.sSup_mul_distrib _ x
        _ ≤ y := iSup₂_le fun z hz ↦ hz

/-- Theorem (`thm:KAexpands_toResKAt`, Section 7): every join-complete Kleene algebra expands
to a residuated `KAt`. -/
noncomputable def toResKAt (K : Type u) [JoinCompleteKA K] : ResKAt K := by
  classical
  let base := KAt.ofKleeneAlgebra K
  refine
    { toResKA K with
      t := base.t
      t_zero := base.t_zero
      t_one := base.t_one
      t_add_t := base.t_add_t
      t_mul_t := base.t_mul_t
      t_mul_self := base.t_mul_self
      t_le_one := base.t_le_one
      one_le_t_res_add_t := ?_
      t_res_mul_t_le_zero := ?_ }
  · intro x
    change 1 ≤ (if sSup {z : K | z * (if x = 0 then 0 else 1) ≤ 0} = 0 then (0 : K) else 1) +
      (if x = 0 then (0 : K) else 1)
    by_cases h1 : (1 : K) = 0
    · simp [h1]
    · by_cases hx : x = 0
      · simp only [hx, ↓reduceIte, mul_zero, zero_le_idem, add_zero]
        have htop : sSup {z : K | True} = (⊤ : K) :=
          le_antisymm le_top (le_sSup trivial)
        have hne : (⊤ : K) ≠ 0 := by
          intro hzero
          have hle : (1 : K) ≤ 0 := hzero ▸ le_top
          exact h1 (le_zero_iff_eq_zero.1 hle)
        rw [htop]
        simp [hne]
      · simp only [hx, ↓reduceIte]
        rw [add_eq_sup]
        exact le_sup_right
  · intro x
    change (if sSup {z : K | z * (if x = 0 then 0 else 1) ≤ 0} = 0 then (0 : K) else 1) *
      (if x = 0 then (0 : K) else 1) ≤ 0
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte, mul_one]
      have hzero : sSup {z : K | z ≤ 0} = 0 :=
        le_antisymm (sSup_le fun _ hz ↦ hz) (zero_le_idem _)
      rw [hzero]
      simp

end JoinCompleteKA

/-- The bounded distributive lattice of finite subsets of `ℕ` together with `Set.univ`,
equipped with `+ = ∪`, `* = ∩`, `0 = ∅`, `1 = Set.univ`, `∗ = const 1`, forming a Kleene
algebra that is not residuated (Section 7, line 438, citing Kozen 1994a). -/
@[ext]
structure FinOrUnivKA where
  /-- Underlying subset of `ℕ`. -/
  carrier : Set ℕ
  /-- Either finite or `Set.univ`. -/
  isFinite_or_univ : carrier.Finite ∨ carrier = Set.univ

namespace FinOrUnivKA

/-- `FinOrUnivKA` forms a `KleeneAlgebra`. -/
instance instKleeneAlgebra : KleeneAlgebra FinOrUnivKA where
  zero := ⟨∅, Or.inl Set.finite_empty⟩
  one := ⟨Set.univ, Or.inr rfl⟩
  add a b := ⟨a.carrier ∪ b.carrier, by
    rcases a.isFinite_or_univ with ha | ha <;> rcases b.isFinite_or_univ with hb | hb
    · exact Or.inl (ha.union hb)
    · exact Or.inr (by rw [hb, Set.union_univ])
    · exact Or.inr (by rw [ha, Set.univ_union])
    · exact Or.inr (by rw [ha, Set.univ_union])⟩
  mul a b := ⟨a.carrier ∩ b.carrier, by
    rcases a.isFinite_or_univ with ha | ha
    · exact Or.inl (ha.subset Set.inter_subset_left)
    · rcases b.isFinite_or_univ with hb | hb
      · exact Or.inl (hb.subset Set.inter_subset_right)
      · exact Or.inr (by rw [ha, hb, Set.univ_inter])⟩
  kstar _ := ⟨Set.univ, Or.inr rfl⟩
  le a b := a.carrier ⊆ b.carrier
  lt a b := a.carrier ⊂ b.carrier
  sup a b := ⟨a.carrier ∪ b.carrier, by
    rcases a.isFinite_or_univ with ha | ha <;> rcases b.isFinite_or_univ with hb | hb
    · exact Or.inl (ha.union hb)
    · exact Or.inr (by rw [hb, Set.union_univ])
    · exact Or.inr (by rw [ha, Set.univ_union])
    · exact Or.inr (by rw [ha, Set.univ_union])⟩
  bot := ⟨∅, Or.inl Set.finite_empty⟩
  nsmul n a := if n = 0 then ⟨∅, Or.inl Set.finite_empty⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => exact FinOrUnivKA.ext (Set.empty_union a.carrier).symm
    | succ k => exact FinOrUnivKA.ext (Set.union_self a.carrier).symm
  add_assoc a b c := FinOrUnivKA.ext (Set.union_assoc _ _ _)
  zero_add a := FinOrUnivKA.ext (Set.empty_union _)
  add_zero a := FinOrUnivKA.ext (Set.union_empty _)
  add_comm a b := FinOrUnivKA.ext (Set.union_comm _ _)
  mul_assoc a b c := FinOrUnivKA.ext (Set.inter_assoc _ _ _)
  zero_mul a := FinOrUnivKA.ext (Set.empty_inter _)
  mul_zero a := FinOrUnivKA.ext (Set.inter_empty _)
  one_mul a := FinOrUnivKA.ext (Set.univ_inter _)
  mul_one a := FinOrUnivKA.ext (Set.inter_univ _)
  left_distrib a b c := FinOrUnivKA.ext (Set.inter_union_distrib_left _ _ _)
  right_distrib a b c := FinOrUnivKA.ext (Set.union_inter_distrib_right _ _ _)
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Set.ssubset_iff_subset_ne.trans
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (Set.Subset.antisymm h1 h3)⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (h3 ▸ Set.Subset.rfl)⟩⟩
  le_antisymm _ _ h1 h2 := FinOrUnivKA.ext (Set.Subset.antisymm h1 h2)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  bot_le _ := Set.empty_subset _
  add_eq_sup _ _ := rfl
  one_le_kstar _ := Set.Subset.rfl
  mul_kstar_le_kstar _ := Set.subset_univ _
  kstar_mul_le_kstar _ := Set.subset_univ _
  mul_kstar_le_self _ b _ := by
    change b.carrier ∩ Set.univ ⊆ b.carrier
    exact Set.inter_subset_left
  kstar_mul_le_self _ b _ := by
    change Set.univ ∩ b.carrier ⊆ b.carrier
    exact Set.inter_subset_right

/-- Section 7 (line 438): `FinOrUnivKA` does not expand to a residuated Kleene algebra
(and hence not to a residuated `KAt`). -/
theorem not_resKA : IsEmpty (ResKA FinOrUnivKA) := by
  refine ⟨fun R ↦ ?_⟩
  let s0 : FinOrUnivKA := ⟨{0}, Or.inl (Set.finite_singleton 0)⟩
  let r := R.res s0 0
  have hmem : ∀ n : ℕ, n ≠ 0 → n ∈ r.carrier := by
    intro n hn
    let sn : FinOrUnivKA := ⟨{n}, Or.inl (Set.finite_singleton n)⟩
    have hmul : sn * s0 ≤ 0 := by
      intro x hx
      rcases hx with ⟨hxn, hx0⟩
      rw [Set.mem_singleton_iff] at hxn hx0
      exact (hn (hxn.symm.trans hx0)).elim
    have hle : sn ≤ r := (R.mul_le_iff_le_res sn s0 0).1 hmul
    exact hle rfl
  have huniv : r.carrier = Set.univ := by
    rcases r.isFinite_or_univ with hfin | huniv
    · exfalso
      have hinf : ({n : ℕ | n ≠ 0} : Set ℕ).Infinite := by
        refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
          (fun _ _ h ↦ Nat.succ.inj h) (fun k ↦ Nat.succ_ne_zero k)
      exact hinf (hfin.subset fun n hn ↦ hmem n hn)
    · exact huniv
  have hmul_r : r * s0 ≤ 0 := (R.mul_le_iff_le_res r s0 0).2 le_rfl
  have h0 : (0 : ℕ) ∈ (r * s0).carrier := ⟨by rw [huniv]; trivial, rfl⟩
  exact hmul_r h0

/-- Not every Kleene algebra expands to a residuated `KAt` (Section 7, line 438). -/
theorem not_resKAt : IsEmpty (ResKAt FinOrUnivKA) :=
  ⟨fun R ↦ not_resKA.false R.toResKA⟩

end FinOrUnivKA

/-! ### Appendix A: Counterexamples `A3`, `A4Printed`, and `A4Repaired` -/

/-- The 3-element Kleene algebra `A3` from Appendix A (`sec:counterexamples`, lines 554–592),
ordered `zero < two < one`, with `two * two = zero` and `x∗ = one`. -/
inductive A3 : Type
  /-- Zero element `0`. -/
  | zero
  /-- Middle element `2` (nilpotent: `2 * 2 = 0`). -/
  | two
  /-- Identity/top element `1`. -/
  | one
  deriving DecidableEq, Repr

namespace A3

/-- Rank on the 3-element chain `0 < 2 < 1`. -/
@[expose]
def rank : A3 → ℕ
  | zero => 0
  | two => 1
  | one => 2

/-- Addition (join on `0 < 2 < 1`) in `A3`. -/
@[expose]
def add : A3 → A3 → A3
  | zero, x => x
  | x, zero => x
  | one, _ => one
  | _, one => one
  | two, two => two

/-- Multiplication table of `A3` (Appendix A, lines 571–577). -/
@[expose]
def mul : A3 → A3 → A3
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | two, two => zero

/-- Predomain operation `d` on `A3`: `d(0) = 0, d(1) = 1, d(2) = 1` (lines 585–589). -/
@[expose]
def dom : A3 → A3
  | zero => zero
  | two => one
  | one => one

/-- `A3` forms a `KleeneAlgebra`. -/
instance instKleeneAlgebra : KleeneAlgebra A3 where
  zero := zero
  one := one
  add := add
  mul := mul
  kstar _ := one
  le a b := rank a ≤ rank b
  lt a b := rank a < rank b
  sup := add
  bot := zero
  nsmul n a := if n = 0 then zero else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n <;> cases a <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  le_refl a := le_refl (rank a)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp_all [rank]
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  bot_le a := by cases a <;> decide
  add_eq_sup _ _ := rfl
  one_le_kstar _ := le_rfl
  mul_kstar_le_kstar a := by cases a <;> decide
  kstar_mul_le_kstar a := by cases a <;> decide
  mul_kstar_le_self a b _ := by cases a <;> cases b <;> decide
  kstar_mul_le_self a b _ := by cases a <;> cases b <;> decide

/-- `A3.dom` is a predomain operation on `A3` (Appendix A, lines 554–592). -/
def predomain : Predomain A3 where
  d := dom
  le_d_mul x := by cases x <;> decide
  d_mul_le x y := by cases x <;> cases y <;> decide
  d_le_one x := by cases x <;> decide
  d_zero := rfl
  d_add x y := by cases x <;> cases y <;> rfl

/-- `A3.dom` violates locality: `d(2 * 2) = 0 ≠ 1 = d(2 * d(2))` (Appendix A, line 554). -/
theorem predomain_not_locality :
    predomain.d (two * two) ≠ predomain.d (two * predomain.d two) := by
  decide

/-- `A3` admits no domain operation at all (and hence no `KAD` and no `SKAt` with locality),
witnessing Desharnais–Struth Proposition 5.3 and Section 5 (locality destroys P2). -/
theorem no_domainOp : IsEmpty (DomainOp A3) := by
  refine ⟨fun D ↦ ?_⟩
  have h2 : D.d two = one := by
    have hlp := D.le_d_mul two
    cases hd : D.d two with
    | zero =>
      rw [hd] at hlp
      exact absurd hlp (by decide)
    | two =>
      rw [hd] at hlp
      exact absurd hlp (by decide)
    | one => rfl
  have hloc := D.d_mul_eq two two
  have hlhs : D.d (two * two) = zero := by
    change D.d zero = zero
    exact D.d_zero
  have hrhs : D.d (two * D.d two) = one := by
    rw [h2]
    change D.d two = one
    exact h2
  rw [hlhs, hrhs] at hloc
  exact A3.noConfusion hloc

/-- Consequently, `A3` does not expand to any `KAD` (Section 3, line 173). -/
theorem no_kad : IsEmpty (KAD A3) :=
  ⟨fun D ↦ no_domainOp.false D.toDomainOp⟩

/-- Consequently, `A3` does not expand to any `SKAt` satisfying locality (Section 5, line 288). -/
theorem no_skat_with_locality (𝒮 : SKAt A3)
    (hloc : ∀ x y : A3, 𝒮.t (x * 𝒮.t y) ≤ 𝒮.t (x * y)) : False :=
  no_domainOp.false
    { 𝒮.toPredomain with
      d_mul_eq := fun x y ↦ le_antisymm (𝒮.t_mul_le_t_mul_t x y) (hloc x y) }

end A3

/-- The 4-element Kleene algebra `A4` with the multiplication table literally printed in
Appendix A (lines 613–620: `2 * 2 = 0`, `2 * 3 = 0`, `3 * 2 = 2`, `3 * 3 = 3`) on the chain
`0 < 2 < 3 < 1`, together with `d(0) = 0, d(2) = 3, d(3) = 1, d(1) = 1`. -/
inductive A4Printed : Type
  /-- Element `0`. -/
  | zero
  /-- Element `2`. -/
  | two
  /-- Element `3`. -/
  | three
  /-- Element `1`. -/
  | one
  deriving DecidableEq, Repr

namespace A4Printed

/-- Rank on the 4-element chain `0 < 2 < 3 < 1`. -/
@[expose]
def rank : A4Printed → ℕ
  | zero => 0
  | two => 1
  | three => 2
  | one => 3

/-- Join (`+`) on `0 < 2 < 3 < 1`. -/
@[expose]
def add : A4Printed → A4Printed → A4Printed
  | zero, x => x
  | x, zero => x
  | one, _ => one
  | _, one => one
  | three, _ => three
  | _, three => three
  | two, two => two

/-- Multiplication table as printed in Appendix A (lines 613–620). -/
@[expose]
def mul : A4Printed → A4Printed → A4Printed
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | two, two => zero
  | two, three => zero
  | three, two => two
  | three, three => three

/-- Predomain operation `d` on `A4Printed` (lines 628–632). -/
@[expose]
def dom : A4Printed → A4Printed
  | zero => zero
  | two => three
  | three => one
  | one => one

/-- `A4Printed` is a `KleeneAlgebra`. -/
instance instKleeneAlgebra : KleeneAlgebra A4Printed where
  zero := zero
  one := one
  add := add
  mul := mul
  kstar _ := one
  le a b := rank a ≤ rank b
  lt a b := rank a < rank b
  sup := add
  bot := zero
  nsmul n a := if n = 0 then zero else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n <;> cases a <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  le_refl a := le_refl (rank a)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp_all [rank]
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  bot_le a := by cases a <;> decide
  add_eq_sup _ _ := rfl
  one_le_kstar _ := le_rfl
  mul_kstar_le_kstar a := by cases a <;> decide
  kstar_mul_le_kstar a := by cases a <;> decide
  mul_kstar_le_self a b _ := by cases a <;> cases b <;> decide
  kstar_mul_le_self a b _ := by cases a <;> cases b <;> decide

/-- `A4Printed.dom` is indeed a predomain on `A4Printed`. -/
def predomain : Predomain A4Printed where
  d := dom
  le_d_mul x := by cases x <;> decide
  d_mul_le x y := by cases x <;> cases y <;> decide
  d_le_one x := by cases x <;> decide
  d_zero := rfl
  d_add x y := by cases x <;> cases y <;> rfl

/-- Witness of the Appendix A table discrepancy (line 593 vs. line 619): in the printed table
`A4Printed`, `d(2) * d(2) = 3 * 3 = 3 = d(2)` (contrary to line 593's `d(2) * d(2) = 2`), and
`Set.range predomain.d` is closed under multiplication. -/
theorem d_two_mul_self_eq :
    predomain.d two * predomain.d two = predomain.d two ∧
      ∀ x y, x ∈ Set.range predomain.d → y ∈ Set.range predomain.d →
        x * y ∈ Set.range predomain.d := by
  refine ⟨rfl, ?_⟩
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  cases a <;> cases b
  · exact ⟨zero, rfl⟩
  · exact ⟨zero, rfl⟩
  · exact ⟨zero, rfl⟩
  · exact ⟨zero, rfl⟩
  · exact ⟨zero, rfl⟩
  · exact ⟨two, rfl⟩
  · exact ⟨two, rfl⟩
  · exact ⟨two, rfl⟩
  · exact ⟨zero, rfl⟩
  · exact ⟨two, rfl⟩
  · exact ⟨one, rfl⟩
  · exact ⟨one, rfl⟩
  · exact ⟨zero, rfl⟩
  · exact ⟨two, rfl⟩
  · exact ⟨one, rfl⟩
  · exact ⟨one, rfl⟩

end A4Printed

/-- Repaired 4-element Kleene algebra `A4Repaired` on the same chain `0 < 2 < 3 < 1` and with
the same star `x∗ = 1` and predomain `d(0) = 0, d(2) = 3, d(3) = 1, d(1) = 1`, setting
`2 * 2 = 2 * 3 = 3 * 2 = 3 * 3 = 2` so that `d(2) * d(2) = 2 ∉ d(A4Repaired)`. -/
inductive A4Repaired : Type
  /-- Element `0`. -/
  | zero
  /-- Element `2`. -/
  | two
  /-- Element `3`. -/
  | three
  /-- Element `1`. -/
  | one
  deriving DecidableEq, Repr

namespace A4Repaired

/-- Rank on the 4-element chain `0 < 2 < 3 < 1`. -/
@[expose]
def rank : A4Repaired → ℕ
  | zero => 0
  | two => 1
  | three => 2
  | one => 3

/-- Join (`+`) on `0 < 2 < 3 < 1`. -/
@[expose]
def add : A4Repaired → A4Repaired → A4Repaired
  | zero, x => x
  | x, zero => x
  | one, _ => one
  | _, one => one
  | three, _ => three
  | _, three => three
  | two, two => two

/-- Repaired multiplication table: `x * y = 2` for `x, y ∈ {2, 3}`. -/
@[expose]
def mul : A4Repaired → A4Repaired → A4Repaired
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | two, two => two
  | two, three => two
  | three, two => two
  | three, three => two

/-- Predomain operation `d` on `A4Repaired` (identical to lines 628–632). -/
@[expose]
def dom : A4Repaired → A4Repaired
  | zero => zero
  | two => three
  | three => one
  | one => one

/-- `A4Repaired` is a `KleeneAlgebra`. -/
instance instKleeneAlgebra : KleeneAlgebra A4Repaired where
  zero := zero
  one := one
  add := add
  mul := mul
  kstar _ := one
  le a b := rank a ≤ rank b
  lt a b := rank a < rank b
  sup := add
  bot := zero
  nsmul n a := if n = 0 then zero else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n <;> cases a <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  le_refl a := le_refl (rank a)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp_all [rank]
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  bot_le a := by cases a <;> decide
  add_eq_sup _ _ := rfl
  one_le_kstar _ := le_rfl
  mul_kstar_le_kstar a := by cases a <;> decide
  kstar_mul_le_kstar a := by cases a <;> decide
  mul_kstar_le_self a b _ := by cases a <;> cases b <;> decide
  kstar_mul_le_self a b _ := by cases a <;> cases b <;> decide

/-- `A4Repaired.dom` is a predomain operation on `A4Repaired`. -/
def predomain : Predomain A4Repaired where
  d := dom
  le_d_mul x := by cases x <;> decide
  d_mul_le x y := by cases x <;> cases y <;> decide
  d_le_one x := by cases x <;> decide
  d_zero := rfl
  d_add x y := by cases x <;> cases y <;> rfl

/-- In `A4Repaired`, `d(2) = 3 ≠ 2 = d(2) * d(2)` and `d(2) * d(2) ∉ d(A4Repaired)`, confirming
Section 3 footnote 1 and Appendix A (line 593): for a predomain operation `d`, `d(K)` need not
be closed under `*` and `d(x) = d(x) * d(x)` may fail. -/
theorem predomain_not_mul_closed :
    predomain.d two = three ∧
      predomain.d two * predomain.d two = two ∧
      predomain.d two * predomain.d two ≠ predomain.d two ∧
      predomain.d two * predomain.d two ∉ Set.range predomain.d := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  rintro ⟨x, hx⟩
  cases x <;> exact A4Repaired.noConfusion hx

end A4Repaired

end Papers.arxiv_2205_03311
