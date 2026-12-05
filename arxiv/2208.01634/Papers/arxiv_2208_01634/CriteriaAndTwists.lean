module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Abhishek, E. George Dharma Prakash
   Raj, "Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for
   Cryptography", arXiv:2208.01634, https://arxiv.org/abs/2208.01634, DOI:
   https://doi.org/10.2478/cait-2021-0045. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist
public import Papers.arxiv_2208_01634.Defs

import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Decidable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Selection Criteria, Quadratic Twists (Theorem 1), Table 3 Facts, and Supersingular Traces

Formalizes the mathematical theorems from Sections 2.2, 3, 4, and 4.1.1 of
Kunal Abhishek and E. George Dharma Prakash Raj, *"Evaluation of Computational Approaches of
Short Weierstrass Elliptic Curves for Cryptography"* (`arXiv:2208.01634`,
DOI `10.2478/cait-2021-0045`):

* Section 4, Condition C3 (`paper.md:146`): Hasse's upper bound `#E(𝔽_q) ≤ (√q + 1)²`,
  non-divisibility `n² ∤ #E(𝔽_q)` when `n > 4 √q`, and uniqueness of the subgroup of order `n`.
* Section 4.1.1, Definition 6 & Theorem 1 (`paper.md:155-168`, Eqs. (3)–(4)): Quadratic twist
  `E_c : y² = x³ + a c² x + b c³` and exact twist point count (`p + 1 - t` when `c` is a
  nonzero square, `p + 1 + t` when `c` is a non-square), recalling the upstream proof in
  `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist`, plus explicit
  counterexamples documenting the typographical omission of `c², c³` in Eq. (3) and `c ≠ 0`
  in Eq. (4).
* Section 3, Table 3 (`paper.md:125-128`): Constant-time square root `c^((p+1)/4)` for
  `p ≡ 3 (mod 4)` (with counterexample to the printed `c(p+1)/2`), and characterization of
  points `(x, 0)` with `y = 0` via even curve order (with the order-2 prime curve
  `y² = x³ + 2 x` over `𝔽_5` clarifying the odd-prime condition).
* Section 2.2, Definition 2 (`paper.md:52-54`): Complete bidirectional characterization of
  supersingularity over finite fields of characteristic `> 3` via
  `t² ∈ {0, q, 2q, 3q, 4q}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2208_01634

open WeierstrassCurve

private theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Section 4, Condition C3: Hasse Bound and Unique Subgroup of Order `n` -/

section ConditionC3

variable {F : Type*} [Field F] [Finite F]

/-- Hasse's upper bound (`paper.md:146`): `#W(F) ≤ (√(#F) + 1)²` for every elliptic curve `W`
over a finite field `F`. -/
theorem hasse_upper_bound (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card W.toAffine.Point : ℝ) ≤ (Real.sqrt (Nat.card F) + 1) ^ 2 := by
  have hH : ((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) ^ 2 ≤
      4 * (Nat.card F : ℤ) := W.hasse_bound
  have hHR : ((Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1)) ^ 2 ≤
      (2 * Real.sqrt (Nat.card F)) ^ 2 := by
    have hq0 : (0 : ℝ) ≤ Nat.card F := Nat.cast_nonneg _
    have hsq : (2 * Real.sqrt (Nat.card F)) ^ 2 = 4 * (Nat.card F : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hq0]
      norm_num
    rw [hsq]
    exact_mod_cast hH
  have hle : (Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1) ≤
      2 * Real.sqrt (Nat.card F) := by
    have hnonneg : 0 ≤ 2 * Real.sqrt (Nat.card F) := by positivity
    exact (abs_le.mp (abs_le_of_sq_le_sq hHR hnonneg)).2
  have hq0 : (0 : ℝ) ≤ Nat.card F := Nat.cast_nonneg _
  nlinarith [Real.sq_sqrt hq0]

/-- First consequence of Condition C3 (`paper.md:146`): if `n > 4 √(#F)` is prime and divides
`#W(F)`, then `n² ∤ #W(F)`. -/
theorem not_sq_dvd_card_of_satisfiesC3 (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    (hC3 : SatisfiesC3 W n) :
    ¬ n ^ 2 ∣ Nat.card W.toAffine.Point := by
  obtain ⟨_, _, hgt⟩ := (satisfiesC3_iff W n).mp hC3
  have hpos_F : 1 ≤ Nat.card F := Nat.card_pos
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (Nat.card F) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hpos_F)
  have hH := hasse_upper_bound W
  have hlt_R : (Nat.card W.toAffine.Point : ℝ) < (n : ℝ) ^ 2 := by
    have h1 : (Real.sqrt (Nat.card F) + 1) ^ 2 ≤ (2 * Real.sqrt (Nat.card F)) ^ 2 := by
      nlinarith
    have h2 : (2 * Real.sqrt (Nat.card F)) ^ 2 < (4 * Real.sqrt (Nat.card F)) ^ 2 := by
      nlinarith
    have h3 : (4 * Real.sqrt (Nat.card F)) ^ 2 < (n : ℝ) ^ 2 := by
      nlinarith
    linarith
  have hlt : Nat.card W.toAffine.Point < n ^ 2 := by
    exact_mod_cast hlt_R
  intro hdvd
  have hpos_W : 0 < Nat.card W.toAffine.Point := by
    have : Nonempty W.toAffine.Point := ⟨0⟩
    exact Nat.card_pos
  have hle : n ^ 2 ≤ Nat.card W.toAffine.Point := Nat.le_of_dvd hpos_W hdvd
  omega

/-- Product-intersection cardinality identity for subgroups of a finite abelian group:
`|H ⊔ K| * |H ⊓ K| = |H| * |K|`. -/
private theorem natCard_sup_mul_inf {G : Type*} [AddCommGroup G]
    (H K : AddSubgroup G) :
    Nat.card (H ⊔ K : AddSubgroup G) * Nat.card (H ⊓ K : AddSubgroup G) =
      Nat.card H * Nat.card K := by
  -- Define the surjective addition homomorphism `φ : H × K →+ H ⊔ K`, `(x, y) ↦ x + y`.
  let φ : H × K →+ (H ⊔ K : AddSubgroup G) :=
    { toFun := fun xy =>
        ⟨(xy.1 : G) + (xy.2 : G),
          AddSubgroup.add_mem _ ((le_sup_left : H ≤ H ⊔ K) xy.1.2)
            ((le_sup_right : K ≤ H ⊔ K) xy.2.2)⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; dsimp; abel }
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    rw [AddSubgroup.mem_sup] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have eker : φ.ker ≃ (H ⊓ K : AddSubgroup G) :=
    { toFun := fun p =>
        ⟨(p.1.1 : G), p.1.1.2, by
          have h0 : (p.1.1 : G) + (p.1.2 : G) = 0 := congrArg Subtype.val p.2
          have : (p.1.1 : G) = -(p.1.2 : G) := eq_neg_of_add_eq_zero_left h0
          rw [this]
          exact K.neg_mem p.1.2.2⟩
      invFun := fun x =>
        ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, K.neg_mem x.2.2⟩), by ext; simp [φ]⟩
      left_inv := fun p => by
        ext
        · rfl
        · have h0 : (p.1.1 : G) + (p.1.2 : G) = 0 := congrArg Subtype.val p.2
          exact (eq_neg_of_add_eq_zero_right h0).symm
      right_inv := fun _ => rfl }
  have hquot : Nat.card ((H × K) ⧸ φ.ker) = Nat.card (H ⊔ K : AddSubgroup G) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hlag : Nat.card φ.ker * φ.ker.index = Nat.card (H × K) :=
    AddSubgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = Nat.card ((H × K) ⧸ φ.ker) := rfl
  rw [hidx, hquot, Nat.card_congr eker, Nat.card_prod] at hlag
  linarith

/-- Main theorem of Condition C3 (`paper.md:146`): if `n` is a prime dividing `#W(F)` with
`n > 4 √(#F)`, then `W(F)` has a unique subgroup of order `n`. -/
theorem unique_subgroup_of_C3 [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    (hC3 : SatisfiesC3 W n) :
    ∃! H : AddSubgroup W.toAffine.Point, Nat.card H = n := by
  obtain ⟨hn_prime, hn_dvd, _⟩ := (satisfiesC3_iff W n).mp hC3
  have hnot_sq := not_sq_dvd_card_of_satisfiesC3 W hC3
  have : Finite W.toAffine.Point := inferInstance
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite _
  have hndvd : n ∣ Fintype.card W.toAffine.Point := by
    simpa [Nat.card_eq_fintype_card] using hn_dvd
  have : Fact n.Prime := ⟨hn_prime⟩
  obtain ⟨P, hP_ord⟩ := exists_prime_addOrderOf_dvd_card n hndvd
  refine ⟨AddSubgroup.zmultiples P, ?_, ?_⟩
  · dsimp only
    rw [Nat.card_zmultiples, hP_ord]
  · intro H hH
    set K : AddSubgroup W.toAffine.Point := AddSubgroup.zmultiples P
    have hK : Nat.card K = n := by rw [Nat.card_zmultiples, hP_ord]
    have hprod := natCard_sup_mul_inf H K
    -- `|H ⊓ K|` divides `|H| = n`, which is prime.
    have hdvd_inf : Nat.card (H ⊓ K : AddSubgroup W.toAffine.Point) ∣ n := by
      have e : (K.addSubgroupOf H) ≃ (H ⊓ K : AddSubgroup W.toAffine.Point) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← hH, ← Nat.card_congr e]
      exact ⟨(K.addSubgroupOf H).index, (AddSubgroup.card_mul_index (K.addSubgroupOf H)).symm⟩
    rcases (Nat.dvd_prime hn_prime).mp hdvd_inf with h1 | hn_eq
    · rw [h1, mul_one, hH, hK, ← sq] at hprod
      have hdvd_sup : Nat.card (H ⊔ K : AddSubgroup W.toAffine.Point) ∣
          Nat.card W.toAffine.Point :=
        ⟨(H ⊔ K : AddSubgroup W.toAffine.Point).index,
          (AddSubgroup.card_mul_index (H ⊔ K : AddSubgroup W.toAffine.Point)).symm⟩
      rw [hprod] at hdvd_sup
      exact (hnot_sq hdvd_sup).elim
    · have hle_H : (H ⊓ K : AddSubgroup W.toAffine.Point) = H := by
        have hsub : ((H ⊓ K : AddSubgroup W.toAffine.Point) : Set W.toAffine.Point) ⊆
            (H : Set W.toAffine.Point) := inf_le_left
        have hcard_le : (H : Set W.toAffine.Point).ncard ≤
            ((H ⊓ K : AddSubgroup W.toAffine.Point) : Set W.toAffine.Point).ncard := by
          have h1' : (H : Set W.toAffine.Point).ncard = Nat.card H := by
            rw [← Nat.card_coe_set_eq]; rfl
          have h2' : ((H ⊓ K : AddSubgroup W.toAffine.Point) : Set W.toAffine.Point).ncard =
              Nat.card (H ⊓ K : AddSubgroup W.toAffine.Point) := by
            rw [← Nat.card_coe_set_eq]; rfl
          rw [h1', h2', hH, hn_eq]
        exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hcard_le (Set.toFinite _))
      have hle_K : (H ⊓ K : AddSubgroup W.toAffine.Point) = K := by
        have hsub : ((H ⊓ K : AddSubgroup W.toAffine.Point) : Set W.toAffine.Point) ⊆
            (K : Set W.toAffine.Point) := inf_le_right
        have hcard_le : (K : Set W.toAffine.Point).ncard ≤
            ((H ⊓ K : AddSubgroup W.toAffine.Point) : Set W.toAffine.Point).ncard := by
          have h1' : (K : Set W.toAffine.Point).ncard = Nat.card K := by
            rw [← Nat.card_coe_set_eq]; rfl
          have h2' : ((H ⊓ K : AddSubgroup W.toAffine.Point) : Set W.toAffine.Point).ncard =
              Nat.card (H ⊓ K : AddSubgroup W.toAffine.Point) := by
            rw [← Nat.card_coe_set_eq]; rfl
          rw [h1', h2', hK, hn_eq]
        exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hcard_le (Set.toFinite _))
      exact hle_H.symm.trans hle_K

end ConditionC3

/-! ### Section 4.1.1, Definition 6 & Theorem 1: Quadratic Twists (Eqs. (3)–(4)) -/

section QuadraticTwist

/-- Definition 6 (Twist, `paper.md:155-161`, repaired Eq. (3)): the quadratic twist of a short
Weierstrass elliptic curve `y² = x³ + a x + b` by `c` is `y² = x³ + a c² x + b c³` (recalled
from `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist`). -/
public abbrev twist {R : Type*} [CommRing R] (W : WeierstrassCurve R) (c : R) :
    WeierstrassCurve R :=
  W.quadraticTwist c

/-- Explicit coefficients of `twist (shortWeierstrass a b) c`: `y² = x³ + a c² x + b c³`. -/
theorem twist_shortWeierstrass {R : Type*} [CommRing R] (a b c : R) :
    twist (shortWeierstrass a b) c = shortWeierstrass (c ^ 2 * a) (c ^ 3 * b) := by
  ext <;> simp [twist, WeierstrassCurve.quadraticTwist]

/-- **Theorem 1** (`paper.md:162-168`, Eq. (4)) over a prime field `𝔽_p` (`p` odd prime): if
`#W(𝔽_p) = p + 1 - t` and `c ∈ 𝔽_p \ {0}`, then the quadratic twist `twist W c` is elliptic and
has order `p + 1 - t` when `c` is a square in `𝔽_p`, and `p + 1 + t` when `c` is a non-square. -/
theorem theorem_1_twist_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsShortNF] [W.IsElliptic]
    {t : ℤ} (ht : (Nat.card W.toAffine.Point : ℤ) = (p : ℤ) + 1 - t)
    {c : ZMod p} (hc : c ≠ 0) :
    (twist W c).IsElliptic ∧
      (IsSquare c → (Nat.card (twist W c).toAffine.Point : ℤ) = (p : ℤ) + 1 - t) ∧
      (¬ IsSquare c → (Nat.card (twist W c).toAffine.Point : ℤ) = (p : ℤ) + 1 + t) := by
  refine ⟨W.isElliptic_quadraticTwist hc.isUnit, ?_, ?_⟩
  · intro hsq
    rw [twist, W.natCard_point_quadraticTwist_of_isSquare hsq hc, ht]
  · intro hnsq
    have ht' : (Nat.card W.toAffine.Point : ℤ) = (Fintype.card (ZMod p) : ℤ) + 1 - t := by
      simpa [ZMod.card] using ht
    simpa [ZMod.card] using W.natCard_point_quadraticTwist_eq_of_eq_sub hnsq ht'

/-- Generalization of Theorem 1 to any finite field `F` of odd characteristic. -/
theorem theorem_1_twist_order_finField {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    {t : ℤ} (ht : (Nat.card W.toAffine.Point : ℤ) = (Fintype.card F : ℤ) + 1 - t)
    {c : F} (hc : c ≠ 0) :
    (twist W c).IsElliptic ∧
      (IsSquare c → (Nat.card (twist W c).toAffine.Point : ℤ) = (Fintype.card F : ℤ) + 1 - t) ∧
      (¬ IsSquare c → (Nat.card (twist W c).toAffine.Point : ℤ) = (Fintype.card F : ℤ) + 1 + t) :=
  ⟨W.isElliptic_quadraticTwist hc.isUnit,
    fun hsq => by rw [twist, W.natCard_point_quadraticTwist_of_isSquare hsq hc, ht],
    fun hnsq => W.natCard_point_quadraticTwist_eq_of_eq_sub hnsq ht⟩

/-- Helper to compute `Nat.card W.toAffine.Point` over a finite field via `Finset.card`. -/
private theorem natCard_point_eq_one_add_finset_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter fun xy : F × F => W.toAffine.Equation xy.1 xy.2).card := by
  rw [WeierstrassCurve.Affine.natCard_point_eq_one_add_equation W.toAffine W.isUnit_Δ.ne_zero]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Formalization Note witness for Eq. (3) (`paper.md:158`): on `W : y² = x³ + x + 1` over `𝔽_5`,
`#W(𝔽_5) = 9` (trace `t = -3`) and `c = 2` is a non-square, so the genuine twist
`y² = x³ + 4 x + 3` has `3 = 5 + 1 + (-3)` points, whereas the literal Eq. (3) expression
`y² = x³ + x + 1` (omitting `c²`, `c³`) retains `9 ≠ 3` points. -/
theorem eq3_literal_counterexample :
    let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 1
    let c : ZMod 5 := 2
    W.IsElliptic ∧ ¬ IsSquare c ∧
      Nat.card W.toAffine.Point = 9 ∧
      Nat.card (twist W c).toAffine.Point = 3 ∧
      (Nat.card W.toAffine.Point : ℤ) ≠ 5 + 1 + (5 + 1 - Nat.card W.toAffine.Point : ℤ) := by
  let _ : Fact (Nat.Prime 5) := fact_prime_five
  let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 1
  have hEll : W.IsElliptic :=
    isElliptic_shortWeierstrass (by decide : (2 : ZMod 5) ≠ 0)
      (by decide : (4 : ZMod 5) * 1 ^ 3 + 27 * 1 ^ 2 ≠ 0)
  have hnsq : ¬ IsSquare (2 : ZMod 5) := by decide
  have hcardW : Nat.card W.toAffine.Point = 9 := by
    rw [natCard_point_eq_one_add_finset_card]
    change 1 + (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 =>
      (shortWeierstrass 1 1).toAffine.Equation xy.1 xy.2).card = 9
    decide
  have hEllT : (twist W 2).IsElliptic :=
    W.isElliptic_quadraticTwist (by decide : IsUnit (2 : ZMod 5))
  have hcardT : Nat.card (twist W 2).toAffine.Point = 3 := by
    rw [natCard_point_eq_one_add_finset_card]
    change 1 + (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 =>
      (twist (shortWeierstrass 1 1) 2).toAffine.Equation xy.1 xy.2).card = 3
    decide
  refine ⟨hEll, hnsq, hcardW, hcardT, ?_⟩
  change (Nat.card W.toAffine.Point : ℤ) ≠ 5 + 1 + (5 + 1 - Nat.card W.toAffine.Point : ℤ)
  omega

/-- Formalization Note witness for Eq. (4) (`paper.md:165`): when `c = 0`, `IsSquare 0` holds, yet
`twist W 0` has discriminant `0` and is singular (not an elliptic curve). -/
theorem eq4_zero_c_counterexample :
    let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 1
    W.IsElliptic ∧ IsSquare (0 : ZMod 5) ∧ ¬ (twist W 0).IsElliptic := by
  let _ : Fact (Nat.Prime 5) := fact_prime_five
  let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 1
  have hEll : W.IsElliptic :=
    isElliptic_shortWeierstrass (by decide : (2 : ZMod 5) ≠ 0)
      (by decide : (4 : ZMod 5) * 1 ^ 3 + 27 * 1 ^ 2 ≠ 0)
  refine ⟨hEll, ⟨0, by ring⟩, ?_⟩
  rw [WeierstrassCurve.isElliptic_iff, W.quadraticTwist_Δ]
  simp

end QuadraticTwist

/-! ### Section 3, Table 3: Modular Square Root and Points with `y = 0` -/

section Table3

/-- Table 3, row `Prime p`, item 3 (`paper.md:125`, repaired): when `p` is a prime with
`p ≡ 3 (mod 4)` and `c ∈ 𝔽_p` is a square, `c ^ ((p + 1) / 4)` is a square root of `c`. -/
theorem sqrt_mod_three_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {c : ZMod p} (hc : IsSquare c) :
    (c ^ ((p + 1) / 4)) ^ 2 = c := by
  rcases hc with ⟨r, rfl⟩
  by_cases hr : r = 0
  · subst hr
    have hpos : 0 < (p + 1) / 4 := by omega
    rw [mul_zero, zero_pow hpos.ne', zero_pow two_ne_zero]
  · have hexp : 2 * ((p + 1) / 4) * 2 = (p - 1) + 2 := by omega
    calc ((r * r) ^ ((p + 1) / 4)) ^ 2
        = ((r ^ 2) ^ ((p + 1) / 4)) ^ 2 := by rw [← sq]
      _ = r ^ (2 * ((p + 1) / 4) * 2) := by rw [← pow_mul, ← pow_mul, ← mul_assoc]
      _ = r ^ ((p - 1) + 2) := by rw [hexp]
      _ = r ^ (p - 1) * r ^ 2 := by rw [pow_add]
      _ = 1 * r ^ 2 := by rw [ZMod.pow_card_sub_one_eq_one hr]
      _ = r * r := by rw [one_mul, sq]

/-- Formalization Note witness for Table 3 (`paper.md:125`): for `p = 7 ≡ 3 (mod 4)` and the square
`c = 2 = 3² ∈ 𝔽_7`, the printed expression `c * (p + 1) / 2` equals `1`, whose square is `1 ≠ 2`,
whereas `c ^ ((p + 1) / 4) = 4` satisfies `4² = 2`. -/
theorem table3_sqrt_typo_counterexample :
    let p : ℕ := 7
    let c : ZMod 7 := 2
    p.Prime ∧ p % 4 = 3 ∧ IsSquare c ∧
      (c * ((p + 1) / 2 : ℕ)) ^ 2 ≠ c ∧
      (c ^ ((p + 1) / 4)) ^ 2 = c := by
  refine ⟨by decide, by decide, ⟨3, by decide⟩, by decide, by decide⟩

/-- Table 3, row `Elliptic curve order N` (`paper.md:128`): over a finite field of odd
characteristic, an elliptic curve in `y² = x³ + a₂ x² + a₄ x + a₆` form has an affine point
`(x, 0)` with `y = 0` if and only if its group order `#W(F)` is even. -/
theorem exists_y_eq_zero_iff_even_card {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (∃ x : F, W.toAffine.Equation x 0) ↔ 2 ∣ Nat.card W.toAffine.Point := by
  classical
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite _
  constructor
  · rintro ⟨x, hx⟩
    have hns : W.toAffine.Nonsingular x 0 :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hx
    let P : W.toAffine.Point := .some x 0 hns
    have hPne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
    have hneg : -P = P := by
      dsimp [P]
      congr 1
      change -0 - W.a₁ * x - W.a₃ = 0
      rw [W.a₁_of_isCharNeTwoNF, W.a₃_of_isCharNeTwoNF]
      ring
    have h2P : (2 : ℕ) • P = 0 := by
      rw [two_nsmul]
      calc P + P = P + -P := by rw [hneg]
        _ = 0 := add_neg_cancel P
    have hord : addOrderOf P = 2 := by
      have hdvd : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2P
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
      · have h1P : (1 : ℕ) • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
        simp only [one_nsmul] at h1P
        exact (hPne h1P).elim
      · exact h2'
    rw [← hord]
    exact addOrderOf_dvd_natCard P
  · intro heven
    have hdvd : 2 ∣ Fintype.card W.toAffine.Point := by
      simpa [Nat.card_eq_fintype_card] using heven
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P, hP_ord⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd
    cases P with
    | zero =>
      change addOrderOf (0 : W.toAffine.Point) = 2 at hP_ord
      rw [addOrderOf_zero] at hP_ord
      omega
    | some x y hns =>
      have h2P : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y hns) = 0 := by
        rw [← hP_ord]
        exact addOrderOf_nsmul_eq_zero _
      have hy0 : y = 0 := W.y_eq_zero_of_order_two h2 hns h2P
      subst hy0
      exact ⟨x, hns.left⟩

/-- Table 3, row `Elliptic curve order N` (`paper.md:128`): an elliptic curve of odd prime order
over a finite field of odd characteristic has no affine point with `y = 0`. -/
theorem no_y_eq_zero_of_odd_prime_card {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (hprime : (Nat.card W.toAffine.Point).Prime) (hne2 : Nat.card W.toAffine.Point ≠ 2) :
    ∀ x : F, ¬ W.toAffine.Equation x 0 := by
  intro x hx
  have heven : 2 ∣ Nat.card W.toAffine.Point :=
    (exists_y_eq_zero_iff_even_card h2 W).mp ⟨x, hx⟩
  rcases (Nat.dvd_prime hprime).mp heven with h1 | h2'
  · omega
  · exact hne2 h2'.symm

/-- Over any finite field `F` with `#F ≥ 7` (in particular every cryptographic prime field), every
elliptic curve has `#W(F) ≥ 3`, so prime group order automatically excludes points with `y = 0`. -/
theorem no_y_eq_zero_of_prime_card_of_seven_le {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h7 : 7 ≤ Nat.card F) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hprime : (Nat.card W.toAffine.Point).Prime) :
    ∀ x : F, ¬ W.toAffine.Equation x 0 := by
  apply no_y_eq_zero_of_odd_prime_card h2 W hprime
  intro hcard2
  have hH := W.hasse_bound
  rw [hcard2] at hH
  have hq : (7 : ℤ) ≤ Nat.card F := by exact_mod_cast h7
  push_cast at hH
  nlinarith

/-- Formalization Note witness for Table 3 (`paper.md:128`): over `𝔽_5`, the short Weierstrass
curve `y² = x³ + 2 x` is elliptic, has prime group order `2`, and contains `(0, 0)` with `y = 0`,
showing the necessity of odd prime order (or `#F ≥ 7`). -/
theorem table3_prime_order_two_counterexample :
    let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 2 0
    W.IsElliptic ∧ (Nat.card W.toAffine.Point).Prime ∧
      Nat.card W.toAffine.Point = 2 ∧ W.toAffine.Equation 0 0 := by
  let _ : Fact (Nat.Prime 5) := fact_prime_five
  let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 2 0
  have hEll : W.IsElliptic :=
    isElliptic_shortWeierstrass (by decide : (2 : ZMod 5) ≠ 0)
      (by decide : (4 : ZMod 5) * 2 ^ 3 + 27 * 0 ^ 2 ≠ 0)
  have hcard : Nat.card W.toAffine.Point = 2 := by
    rw [natCard_point_eq_one_add_finset_card]
    change 1 + (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 =>
      (shortWeierstrass 2 0).toAffine.Equation xy.1 xy.2).card = 2
    decide
  refine ⟨hEll, hcard ▸ Nat.prime_two, hcard, ?_⟩
  rw [shortWeierstrass_equation_iff]
  decide

end Table3

/-! ### Section 2.2, Definition 2: Full Supersingular Trace-Square Theorem (`char F > 3`) -/

section SupersingularTraceSq

/-- Over a finite field `F` of characteristic `p > 3`, an elliptic curve `W` is supersingular if
and only if its Frobenius trace `t` satisfies `t² ∈ {0, q, 2q, 3q, 4q}` where `q = #F`
(Definition 2, `paper.md:52-54`). -/
theorem isSupersingular_iff_frobeniusTrace_sq_mem {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp3 : 3 < p)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    W.IsSupersingular p ↔
      W.frobeniusTrace ^ 2 = 0 ∨
      W.frobeniusTrace ^ 2 = (Nat.card F : ℤ) ∨
      W.frobeniusTrace ^ 2 = 2 * (Nat.card F : ℤ) ∨
      W.frobeniusTrace ^ 2 = 3 * (Nat.card F : ℤ) ∨
      W.frobeniusTrace ^ 2 = 4 * (Nat.card F : ℤ) := by
  refine ⟨fun hss => ?_, isSupersingular_of_frobeniusTrace_sq_mem W⟩
  have hp_prime : p.Prime := Fact.out
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  let _ : Invertible (3 : F) := invertibleOfNonzero h3
  set W' : WeierstrassCurve F := W.toShortNF • W
  have hshort' : W'.IsShortNF := W.toShortNF_spec
  have hss' : W'.IsSupersingular p := (W.isSupersingular_variableChange_iff W.toShortNF).mpr hss
  have htr' : W'.frobeniusTrace = W.frobeniusTrace := W.variableChange_frobeniusTrace W.toShortNF
  rw [← htr']
  have : ExpChar F p := (expChar_prime_iff (R := F) hp_prime).mpr inferInstance
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨r, -, hcard_F⟩ := FiniteField.card F p
  have hq_eq : Nat.card F = p ^ (r : ℕ) := by rw [Nat.card_eq_fintype_card, hcard_F]
  have h_insep_dual :
      IsPurelyInseparable
        (TauCeti.Isogeny.dualFrobeniusIsogeny W'.toAffine).fieldPullback.fieldRange
        W'.toAffine.FunctionField :=
    (W'.isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny p).mp hss'
  have hiter_id : iterateFrobenius F p (r : ℕ) = RingHom.id F := by
    ext x
    rw [iterateFrobenius_def, RingHom.id_apply]
    simpa [hcard_F] using FiniteField.pow_card x
  have hdeg_dual : (TauCeti.Isogeny.dualFrobeniusIsogeny W'.toAffine).degree = p ^ (r : ℕ) := by
    rw [TauCeti.Isogeny.degree_dualFrobeniusIsogeny, hq_eq]
  have hinsep_dual :
      (TauCeti.Isogeny.dualFrobeniusIsogeny W'.toAffine).inseparableDegree = p ^ (r : ℕ) := by
    have hsep1 : (TauCeti.Isogeny.dualFrobeniusIsogeny W'.toAffine).separableDegree = 1 :=
      TauCeti.Isogeny.separableDegree_eq_one_of_isPurelyInseparable _
    have hmul :=
      (TauCeti.Isogeny.dualFrobeniusIsogeny W'.toAffine).separableDegree_mul_inseparableDegree
    rw [hsep1, one_mul, hdeg_dual] at hmul
    exact hmul
  obtain ⟨χ, hχ_eq, -⟩ :=
    TauCeti.Isogeny.existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq
      (p := p) (W₁ := W'.toAffine) (W₂ := W'.toAffine)
      (φ := TauCeti.Isogeny.dualFrobeniusIsogeny W'.toAffine) hinsep_dual
  have hχ_deg : χ.degree = 1 := by
    have hcomp_deg := TauCeti.Isogeny.degree_comp χ
      (TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny p W'.toAffine (r : ℕ))
    rw [hχ_eq, hdeg_dual, TauCeti.Isogeny.degree_iterateRelativeFrobeniusIsogeny] at hcomp_deg
    have hp_pos : 0 < p ^ (r : ℕ) := pow_pos hp_prime.pos _
    exact Nat.eq_of_mul_eq_mul_right hp_pos (by simpa using hcomp_deg.symm)
  obtain ⟨C, hC_smul, hC_eq⟩ :=
    TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχ_deg
  have hC_self : C • W' = W' := by
    have hmap : W'.map (iterateFrobenius F p (r : ℕ)) = W' := by
      rw [hiter_id, WeierstrassCurve.map_id]
    have h1 : (C • W'.map (iterateFrobenius F p (r : ℕ))).toAffine = W'.toAffine := by
      simpa using hC_smul
    rw [hmap] at h1
    exact h1
  have hshort_CW : (C • W').IsShortNF := hC_self.symm ▸ hshort'
  have h2reg : IsRegular (2 : F) := isRegular_iff_ne_zero.mpr h2
  have h3reg : IsRegular (3 : F) := isRegular_iff_ne_zero.mpr h3
  have hC_mk : C = ⟨C.u, 0, 0, 0⟩ :=
    WeierstrassCurve.VariableChange.eq_mk_u_of_isShortNF (W := W') (C := C) h2reg h3reg
  have hu_pow : (C.u : F) ^ 4 = 1 ∨ (C.u : F) ^ 6 = 1 := by
    have ha4 : ((C.u : F)⁻¹) ^ 4 * W'.a₄ = W'.a₄ := by
      have := WeierstrassCurve.variableChange_a₄_of_isShortNF (W := W') (C := C) h2reg
      rw [hC_self] at this
      simpa using this.symm
    have ha6 : ((C.u : F)⁻¹) ^ 6 * W'.a₆ = W'.a₆ := by
      have := WeierstrassCurve.variableChange_a₆_of_isShortNF (W := W') (C := C) h2reg h3reg
      rw [hC_self] at this
      simpa using this.symm
    by_cases h4 : W'.a₄ = 0
    · right
      have h6 : W'.a₆ ≠ 0 := by
        intro h6
        exact W'.isUnit_Δ.ne_zero (by rw [W'.Δ_of_isShortNF, h4, h6]; ring)
      have hinv6 : ((C.u : F)⁻¹) ^ 6 = 1 := mul_right_cancel₀ h6 (by simpa using ha6)
      rw [inv_pow, inv_eq_one] at hinv6
      exact hinv6
    · left
      have hinv4 : ((C.u : F)⁻¹) ^ 4 = 1 := mul_right_cancel₀ h4 (by simpa using ha4)
      rw [inv_pow, inv_eq_one] at hinv4
      exact hinv4
  let α : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine :=
    TauCeti.Isogeny.Hom.autGroupToUnits W'.toAffine ⟨C, hC_self⟩
  have hpow_mk : ∀ (u : Fˣ) (n : ℕ),
      (⟨u, 0, 0, 0⟩ : VariableChange F) ^ n = ⟨u ^ n, 0, 0, 0⟩ := by
    intro u n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      ext <;> simp [VariableChange.mul_def]
  have hα_pow : α ^ 4 = 1 ∨ α ^ 6 = 1 := by
    have hC46 : (⟨C, hC_self⟩ : W'.autGroup) ^ 4 = 1 ∨ (⟨C, hC_self⟩ : W'.autGroup) ^ 6 = 1 := by
      rcases hu_pow with h4 | h6
      · left
        apply Subtype.ext
        change C ^ 4 = 1
        rw [hC_mk, hpow_mk]
        ext
        · exact h4
        · rfl
        · rfl
        · rfl
      · right
        apply Subtype.ext
        change C ^ 6 = 1
        rw [hC_mk, hpow_mk]
        ext
        · exact h6
        · rfl
        · rfl
        · rfl
    rcases hC46 with h4 | h6
    · left
      have := congrArg (fun g : W'.autGroup =>
        ((TauCeti.Isogeny.Hom.autGroupToUnits W'.toAffine g : _ˣ) :
          TauCeti.Isogeny.Hom W'.toAffine W'.toAffine)) h4
      simpa [α, map_pow, Units.val_pow_eq_pow_val] using this
    · right
      have := congrArg (fun g : W'.autGroup =>
        ((TauCeti.Isogeny.Hom.autGroupToUnits W'.toAffine g : _ˣ) :
          TauCeti.Isogeny.Hom W'.toAffine W'.toAffine)) h6
      simpa [α, map_pow, Units.val_pow_eq_pow_val] using this
  let π : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W'.toAffine)
  let πhat : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.dualFrobeniusIsogeny W'.toAffine)
  have hπhat_eq : πhat = α * π := by
    dsimp [πhat, α, π]
    rw [TauCeti.Isogeny.Hom.coe_autGroupToUnits, TauCeti.Isogeny.Hom.mul_def,
      TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
    congr 1
    rw [← hχ_eq, ← hC_eq]
    refine TauCeti.Isogeny.ext (AlgHom.ext fun z => ?_)
    rw [TauCeti.Isogeny.comp_pullback, AlgHom.comp_apply,
      TauCeti.Isogeny.variableChangeIsogeny_pullback,
      TauCeti.Isogeny.variableChangePullback_apply,
      TauCeti.Isogeny.comp_pullback, AlgHom.comp_apply,
      TauCeti.Isogeny.variableChangeIsogeny_pullback,
      TauCeti.Isogeny.variableChangePullback_apply,
      TauCeti.Isogeny.fieldPullback_frobeniusIsogeny_apply, ← map_pow, hq_eq]
    have hmap_symm :
        (WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv C hC_smul).symm z =
          WeierstrassCurve.Affine.CoordinateRing.map W'.toAffine (iterateFrobenius F p (r : ℕ))
            ((WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv C hC_self).symm z) := by
      let mapAlg : W'.toAffine.CoordinateRing →ₐ[F]
          (W'.toAffine.map (iterateFrobenius F p (r : ℕ))).CoordinateRing :=
        { toRingHom := WeierstrassCurve.Affine.CoordinateRing.map W'.toAffine
            (iterateFrobenius F p (r : ℕ))
          commutes' := fun a => by
            change WeierstrassCurve.Affine.CoordinateRing.map W'.toAffine
              (iterateFrobenius F p (r : ℕ)) (algebraMap F _ a) = algebraMap F _ a
            rw [WeierstrassCurve.Affine.CoordinateRing.map_algebraMap, hiter_id, RingHom.id_apply] }
      have hcomp :
          (WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv C hC_smul).symm.toAlgHom =
            mapAlg.comp
              (WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv
                C hC_self).symm.toAlgHom := by
        apply WeierstrassCurve.Affine.CoordinateRing.algHom_ext
        · simp [mapAlg, WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X,
            WeierstrassCurve.Affine.CoordinateRing.map_of_X,
            WeierstrassCurve.Affine.CoordinateRing.map_algebraMap, hiter_id]
        · simp [mapAlg, WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root,
            WeierstrassCurve.Affine.CoordinateRing.map_of_X,
            WeierstrassCurve.Affine.CoordinateRing.map_root,
            WeierstrassCurve.Affine.CoordinateRing.map_algebraMap, hiter_id]
      exact AlgHom.congr_fun hcomp z
    rw [hmap_symm,
      TauCeti.Isogeny.fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap, map_pow]
  have hsum : π + πhat = W'.frobeniusTrace • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) :=
    TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny W'.toAffine
  have hprod1 :
      πhat * π = (Nat.card F : ℤ) • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) := by
    have := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W'.toAffine
    have hhat : πhat = W'.frobeniusTrace • 1 - π :=
      TauCeti.Isogeny.ofIsogeny_dualFrobeniusIsogeny W'.toAffine
    rw [hhat, sub_mul, smul_mul_assoc, one_mul]
    change W'.frobeniusTrace • π - π.comp π = _
    rw [this, sub_sub_cancel, ← natCast_zsmul]
    rfl
  have hα_quad :
      (α - 1 = 0) ∨ (α + 1 = 0) ∨ (α ^ 2 + 1 = 0) ∨ (α ^ 2 + α + 1 = 0) ∨ (α ^ 2 - α + 1 = 0) := by
    rcases hα_pow with h4 | h6
    · have hfac : (α - 1) * (α + 1) * (α ^ 2 + 1) = 0 := by
        have : (α - 1) * (α + 1) * (α ^ 2 + 1) = α ^ 4 - 1 := by noncomm_ring
        rw [this, h4, sub_self]
      rcases mul_eq_zero.mp hfac with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact Or.inl h1'
        · exact Or.inr (Or.inl h2')
      · exact Or.inr (Or.inr (Or.inl h3'))
    · have hfac : (α - 1) * (α + 1) * (α ^ 2 + α + 1) * (α ^ 2 - α + 1) = 0 := by
        have : (α - 1) * (α + 1) * (α ^ 2 + α + 1) * (α ^ 2 - α + 1) = α ^ 6 - 1 := by noncomm_ring
        rw [this, h6, sub_self]
      rcases mul_eq_zero.mp hfac with h123 | h4'
      · rcases mul_eq_zero.mp h123 with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h2')
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h4')))
  have hzsmul_inj : ∀ k : ℤ, k • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) = 0 → k = 0 := by
    intro k hk
    rw [zsmul_eq_mul, mul_one] at hk
    exact Int.cast_eq_zero.mp hk
  have hprod2 :
      π * πhat = (Nat.card F : ℤ) • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) := by
    have hhat : πhat = W'.frobeniusTrace • 1 - π :=
      TauCeti.Isogeny.ofIsogeny_dualFrobeniusIsogeny W'.toAffine
    rw [hhat, mul_sub, mul_smul_comm, mul_one]
    change W'.frobeniusTrace • π - π.comp π = _
    rw [TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W'.toAffine,
      sub_sub_cancel, ← natCast_zsmul]
    rfl
  have hcomm : π * α = α * π := by
    have hπ_ne : π ≠ 0 := by
      intro h0
      have := congrArg TauCeti.Isogeny.Hom.degree h0
      simp [π, TauCeti.Isogeny.degree_frobeniusIsogeny] at this
    have hmul : (π * α - α * π) * π = 0 := by
      calc (π * α - α * π) * π
          = π * (α * π) - (α * π) * π := by noncomm_ring
        _ = π * πhat - πhat * π := by rw [← hπhat_eq]
        _ = 0 := by rw [hprod2, hprod1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hπ_ne)
  have h1απ :
      (1 + α) * π = W'.frobeniusTrace • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) := by
    rw [add_mul, one_mul, ← hπhat_eq, hsum]
  have ht2_eq : ∀ c : ℤ, α ^ 2 + 2 * α + 1 = c • α →
      W'.frobeniusTrace ^ 2 = c * (Nat.card F : ℤ) := by
    intro c hc
    apply sub_eq_zero.mp
    apply hzsmul_inj
    have hlhs : (W'.frobeniusTrace ^ 2) • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) =
        (α ^ 2 + 2 * α + 1) * (π * π) := by
      have hsq : (W'.frobeniusTrace ^ 2) • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) =
          ((1 + α) * π) * ((1 + α) * π) := by
        rw [h1απ, smul_mul_assoc, mul_smul_comm, one_mul, ← mul_zsmul, sq]
      rw [hsq]
      have hcomm1 : π * (1 + α) = (1 + α) * π := by
        rw [mul_add, mul_one, hcomm, add_mul, one_mul]
      calc ((1 + α) * π) * ((1 + α) * π)
          = (1 + α) * (π * (1 + α)) * π := by simp only [mul_assoc]
        _ = (1 + α) * ((1 + α) * π) * π := by rw [hcomm1]
        _ = ((1 + α) * (1 + α)) * (π * π) := by simp only [mul_assoc]
        _ = (α ^ 2 + 2 * α + 1) * (π * π) := by
          congr 1
          noncomm_ring
    have hrhs : (c * (Nat.card F : ℤ)) • (1 : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine) =
        (c • α) * (π * π) := by
      rw [smul_mul_assoc, ← mul_assoc, ← hπhat_eq, hprod1, ← mul_zsmul]
    rw [sub_zsmul, hlhs, hrhs, hc, add_neg_cancel]
  rcases hα_quad with h1 | h2' | h3' | h4' | h5'
  · right; right; right; right
    apply ht2_eq 4
    have hα1 : α = 1 := sub_eq_zero.mp h1
    rw [hα1]; norm_num
  · left
    have := ht2_eq 0 (by
      have hαm1 : α = -1 := eq_neg_of_add_eq_zero_left h2'
      rw [hαm1]; norm_num)
    simpa using this
  · right; right; left
    apply ht2_eq 2
    have : α ^ 2 + 2 * α + 1 = (α ^ 2 + 1) + (2 : ℤ) • α := by
      rw [two_zsmul, two_mul]; abel
    rw [this, h3', zero_add]
  · right; left
    have := ht2_eq 1 (by
      have : α ^ 2 + 2 * α + 1 = (α ^ 2 + α + 1) + α := by
        rw [two_mul]; abel
      rw [this, h4', zero_add, one_zsmul])
    simpa using this
  · right; right; right; left
    apply ht2_eq 3
    have h3α : (3 : ℤ) • α = α + α + α := by
      rw [show (3 : ℤ) = 1 + 1 + 1 by rfl, add_zsmul, add_zsmul, one_zsmul]
    have : α ^ 2 + 2 * α + 1 = (α ^ 2 - α + 1) + (3 : ℤ) • α := by
      rw [h3α, two_mul]; abel
    rw [this, h5', zero_add]

end SupersingularTraceSq

end Papers.arxiv_2208_01634
