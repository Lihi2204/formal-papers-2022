module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay,
   "Realization of zero-divisor graphs of finite commutative rings as threshold graphs",
   arXiv:2203.14217v2, https://arxiv.org/abs/2203.14217. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AlternatingThreshold
public import PaperLib.Combinatorics.SimpleGraph.BeckZeroDivisor
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete Local Rings and Their Beck Zero-Divisor Graphs (Section 3, Figs. 3–4)

Section 3 local-ring examples of Raja and Wagay (`arXiv:2203.14217v2`) as `Polynomial` /
`MvPolynomial` quotient rings under standard Lean axioms: threshold class of order 16
(`R_z8_x2_2x`, `R_z4_x3_repaired`, `R_z2_xy`) with Erratum 3 disproof (`R_z2_x3` has order 8),
and non-threshold class (`R_z4_x2`, `R_z2_x2_y2`, `R_z4_xy_2`) with a `twoK2Graph` embedding.
-/

public section

namespace Papers.arxiv_2203_14217

/-! ### 1. Genuine Quotient Ring Definitions -/

/-- The finite local quotient ring `ℤ₈[x] / (x², 2x)` of order `16`. -/
abbrev R_z8_x2_2x : Type := Polynomial (ZMod 8) ⧸
  Ideal.span ({Polynomial.X ^ 2, Polynomial.C 2 * Polynomial.X} : Set (Polynomial (ZMod 8)))

/-- The finite local quotient ring `ℤ₂[x, y] / (x³, xy, y²)` of order `16`. -/
abbrev R_z2_xy : Type := MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span
  ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
    Set (MvPolynomial (Fin 2) (ZMod 2)))

/-- Erratum quotient ring `ℤ₂[x] / (x³, 2x², 2x)`, of order `8` since `2 = 0` in `ℤ₂`. -/
abbrev R_z2_x3 : Type := Polynomial (ZMod 2) ⧸ Ideal.span
  ({Polynomial.X ^ 3, Polynomial.C 2 * Polynomial.X ^ 2, Polynomial.C 2 * Polynomial.X} :
    Set (Polynomial (ZMod 2)))

/-- Sharp repair of `R_z2_x3`: the quotient ring `ℤ₄[x] / (x³, 2x², 2x)` of order `16`. -/
abbrev R_z4_x3_repaired : Type := Polynomial (ZMod 4) ⧸ Ideal.span
  ({Polynomial.X ^ 3, Polynomial.C 2 * Polynomial.X ^ 2, Polynomial.C 2 * Polynomial.X} :
    Set (Polynomial (ZMod 4)))

/-- The finite local quotient ring `ℤ₄[x] / (x²)` of order `16`. -/
abbrev R_z4_x2 : Type := Polynomial (ZMod 4) ⧸
  Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod 4)))

/-- The finite local quotient ring `ℤ₂[x, y] / (x², y²)` of order `16`. -/
abbrev R_z2_x2_y2 : Type := MvPolynomial (Fin 2) (ZMod 2) ⧸
  Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) (ZMod 2)))

/-- The finite local quotient ring `ℤ₄[x, y] / (x², y², xy - 2, 2x, 2y)` of order `16`. -/
abbrev R_z4_xy_2 : Type := MvPolynomial (Fin 2) (ZMod 4) ⧸ Ideal.span
  ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1 - 2,
    2 * MvPolynomial.X 0, 2 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) (ZMod 4)))

/-! ### 2. Algebraic Helpers and Quotient Lifting Infrastructure -/

private def pi82 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
private def pi42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
private lemma eval₂RingHom_C' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : S)
    (r : R) : Polynomial.eval₂RingHom f t (Polynomial.C r) = f r := Polynomial.eval₂_C _ _
private lemma eval₂RingHom_X' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : S) :
    Polynomial.eval₂RingHom f t Polynomial.X = t := by simp [Polynomial.coe_eval₂RingHom]
private lemma ofCube {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (h01 : (0 : S) ≠ 1)
    (h : ∀ x : S, x * x * x = 0 ∨ (1 - x) * (1 - x) * (1 - x) = 0) : IsLocalRing R := by
  let : Nontrivial S := ⟨⟨0, 1, h01⟩⟩
  let : IsLocalRing S := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    rcases h x with hx | hx
    · exact Or.inr (IsNilpotent.isUnit_one_sub ⟨3, by simpa [pow_succ, mul_assoc] using hx⟩)
    · have hn : IsNilpotent (1 - x) := ⟨3, by simpa [pow_succ, mul_assoc] using hx⟩
      exact Or.inl (by simpa using hn.isUnit_one_sub)
  let : Nontrivial R := e.symm.injective.nontrivial
  exact IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
private lemma val_natCast_mul {R : Type*} [CommRing R] {n : ℕ} {x : R}
    (hnx : (n : R) * x = 0) (k : ℕ) : ((k : ZMod n).val : R) * x = (k : R) * x := by
  have h : (k : R) * x = (n : R) * x * (k / n : ℕ) + ((k % n : ℕ) : R) * x := by
    conv_lhs => rw [← Nat.div_add_mod k n]
    push_cast; ring
  rw [ZMod.val_natCast, h, hnx, zero_mul, zero_add]
private lemma add_val_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {x : R}
    (hnx : (n : R) * x = 0) (u v : ZMod n) :
    ((u + v).val : R) * x = (u.val : R) * x + (v.val : R) * x := by
  rw [show u + v = ((u.val + v.val : ℕ) : ZMod n) by push_cast; simp, val_natCast_mul hnx]
  push_cast; ring
private lemma mul_val_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {x : R}
    (hnx : (n : R) * x = 0) (u v : ZMod n) :
    ((u * v).val : R) * x = (u.val : R) * ((v.val : R) * x) := by
  rw [show u * v = ((u.val * v.val : ℕ) : ZMod n) by push_cast; simp, val_natCast_mul hnx]
  push_cast; ring
private lemma cast_val_mul_mul {R : Type*} [CommRing R] {m n : ℕ} [NeZero m]
    (hdiv : n ∣ m) {x : R} (hnx : (n : R) * x = 0) (a : ZMod m) (r : R) :
    ((ZMod.castHom hdiv (ZMod n) a).val : R) * (r * x) = (a.val : R) * (r * x) := by
  have h : ZMod.castHom hdiv (ZMod n) a = (a.val : ZMod n) := by
    conv_lhs => rw [ZMod.castHom_apply, ← ZMod.natCast_zmod_val a, ZMod.cast_natCast hdiv]
  rw [mul_left_comm, h, val_natCast_mul hnx, mul_left_comm]
private lemma zmod_hom_val {m : ℕ} [NeZero m] {R : Type*} [CommRing R] (f : ZMod m →+* R)
    (r : ZMod m) : f r = (r.val : R) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
private lemma mk_eq_zero_of_mem {R : Type*} [CommRing R] {S : Set R} {p : R} (hp : p ∈ S) :
    Ideal.Quotient.mk (Ideal.span S) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
private lemma mem_span_ker {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {G : Set R}
    (hG : ∀ p ∈ G, f p = 0) (a : R) (ha : a ∈ Ideal.span G) : f a = 0 :=
  (Ideal.span_le (I := RingHom.ker f)).mpr hG ha
private noncomputable def polyQuotEquiv {m : ℕ} {T : Type*} [CommRing T]
    (S : Set (Polynomial (ZMod m))) (cT : ZMod m →+* T) (t : T)
    (hker : ∀ p ∈ S, Polynomial.eval₂RingHom cT t p = 0)
    (ψ : T →+* Polynomial (ZMod m) ⧸ Ideal.span S)
    (hψc : ∀ r, ψ (cT r) = Ideal.Quotient.mk _ (Polynomial.C r))
    (hψt : ψ t = Ideal.Quotient.mk _ Polynomial.X)
    (hφψ : ∀ p : T, Ideal.Quotient.lift (Ideal.span S) (Polynomial.eval₂RingHom cT t)
      (mem_span_ker _ hker) (ψ p) = p) : (Polynomial (ZMod m) ⧸ Ideal.span S) ≃+* T :=
  RingEquiv.ofRingHom (Ideal.Quotient.lift _ _ (mem_span_ker _ hker)) ψ (RingHom.ext hφψ)
    (Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext
      (fun r ↦ by simp [hψc, eval₂RingHom_C']) (by simp [hψt, eval₂RingHom_X'])))
private noncomputable def mvQuotEquiv {m : ℕ} {T : Type*} [CommRing T]
    (S : Set (MvPolynomial (Fin 2) (ZMod m))) (cT : ZMod m →+* T) (t₀ t₁ : T)
    (hker : ∀ p ∈ S, MvPolynomial.eval₂Hom cT (fun i ↦ if i = 0 then t₀ else t₁) p = 0)
    (ψ : T →+* MvPolynomial (Fin 2) (ZMod m) ⧸ Ideal.span S)
    (hψc : ∀ r, ψ (cT r) = Ideal.Quotient.mk _ (MvPolynomial.C r))
    (hψ0 : ψ t₀ = Ideal.Quotient.mk _ (MvPolynomial.X 0))
    (hψ1 : ψ t₁ = Ideal.Quotient.mk _ (MvPolynomial.X 1))
    (hφψ : ∀ p : T, Ideal.Quotient.lift (Ideal.span S)
      (MvPolynomial.eval₂Hom cT (fun i ↦ if i = 0 then t₀ else t₁))
      (mem_span_ker _ hker) (ψ p) = p) : (MvPolynomial (Fin 2) (ZMod m) ⧸ Ideal.span S) ≃+* T :=
  RingEquiv.ofRingHom (Ideal.Quotient.lift _ _ (mem_span_ker _ hker)) ψ (RingHom.ext hφψ)
    (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r ↦ by simp [hψc])
      (fun i ↦ by fin_cases i <;> simp [hψ0, hψ1])))

/-! ### 3. Normal-Form Rings and Univariate Polynomial Equivalences -/

@[ext] private structure NF2 {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) where
  a : A
  b : B
  deriving DecidableEq
section
variable {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
private instance [Fintype A] [Fintype B] : Fintype (NF2 π) := Fintype.ofEquiv (A × B)
  ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ (p.a, p.b), fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance : Zero (NF2 π) := ⟨⟨0, 0⟩⟩
private instance : One (NF2 π) := ⟨⟨1, 0⟩⟩
private instance : Add (NF2 π) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg (NF2 π) := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
private instance : Mul (NF2 π) := ⟨fun x y ↦ ⟨x.a * y.a, π x.a * y.b + π y.a * x.b⟩⟩
@[simp] private lemma nf2_add (x y : NF2 π) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
@[simp] private lemma nf2_mul (x y : NF2 π) :
    x * y = ⟨x.a * y.a, π x.a * y.b + π y.a * x.b⟩ := rfl
@[simp] private lemma nf2_zero : (0 : NF2 π) = ⟨0, 0⟩ := rfl
@[simp] private lemma nf2_one : (1 : NF2 π) = ⟨1, 0⟩ := rfl
private instance : CommRing (NF2 π) := CommRing.ofMinimalAxioms
  (fun x y z ↦ by ext <;> simp <;> ring)
  (fun x ↦ by ext <;> exact zero_add _) (fun x ↦ by ext <;> exact neg_add_cancel _)
  (fun x y z ↦ by ext <;> simp [map_mul] <;> ring)
  (fun x y ↦ by ext <;> simp <;> ring) (fun x ↦ by ext <;> simp)
  (fun x y z ↦ by ext <;> simp [map_add] <;> ring)
private def nf2C : A →+* NF2 π :=
  { toFun := fun r ↦ ⟨r, 0⟩, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by ext <;> simp, map_add' := fun _ _ ↦ by ext <;> simp }
end

@[ext] private structure NF3 {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) where
  a : A
  b : B
  c : B
  deriving DecidableEq
section
variable {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
private instance [Fintype A] [Fintype B] : Fintype (NF3 π) := Fintype.ofEquiv (A × B × B)
  ⟨fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun p ↦ (p.a, p.b, p.c), fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance : Zero (NF3 π) := ⟨⟨0, 0, 0⟩⟩
private instance : One (NF3 π) := ⟨⟨1, 0, 0⟩⟩
private instance : Add (NF3 π) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg (NF3 π) := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul (NF3 π) :=
  ⟨fun x y ↦ ⟨x.a * y.a, π x.a * y.b + π y.a * x.b, π x.a * y.c + π y.a * x.c + x.b * y.b⟩⟩
@[simp] private lemma nf3_add (x y : NF3 π) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
@[simp] private lemma nf3_mul (x y : NF3 π) :
    x * y = ⟨x.a * y.a, π x.a * y.b + π y.a * x.b, π x.a * y.c + π y.a * x.c + x.b * y.b⟩ := rfl
@[simp] private lemma nf3_zero : (0 : NF3 π) = ⟨0, 0, 0⟩ := rfl
@[simp] private lemma nf3_one : (1 : NF3 π) = ⟨1, 0, 0⟩ := rfl
private instance : CommRing (NF3 π) := CommRing.ofMinimalAxioms
  (fun x y z ↦ by ext <;> simp <;> ring)
  (fun x ↦ by ext <;> exact zero_add _) (fun x ↦ by ext <;> exact neg_add_cancel _)
  (fun x y z ↦ by ext <;> simp [map_mul] <;> ring)
  (fun x y ↦ by ext <;> simp <;> ring) (fun x ↦ by ext <;> simp)
  (fun x y z ↦ by ext <;> simp [map_add] <;> ring)
private def nf3C : A →+* NF3 π :=
  { toFun := fun r ↦ ⟨r, 0, 0⟩, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by ext <;> simp, map_add' := fun _ _ ↦ by ext <;> simp }
end

private noncomputable def poly2Equiv {m n : ℕ} [NeZero m] [NeZero n] (hn : 1 < n) (hdiv : n ∣ m) :
    (Polynomial (ZMod m) ⧸ Ideal.span
      ({Polynomial.X ^ 2, Polynomial.C (n : ZMod m) * Polynomial.X} : Set (Polynomial (ZMod m))))
        ≃+* NF2 (ZMod.castHom hdiv (ZMod n)) := by
  let π := ZMod.castHom hdiv (ZMod n)
  let S : Set (Polynomial (ZMod m)) := {Polynomial.X ^ 2, Polynomial.C (n : ZMod m) * Polynomial.X}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp Polynomial.C
  have hv1 : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
  have hx2 : mk Polynomial.X * mk Polynomial.X = 0 := by
    rw [← sq, ← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hnx : (n : Polynomial (ZMod m) ⧸ Ideal.span S) * mk Polynomial.X = 0 := by
    rw [← map_natCast mk, ← map_natCast Polynomial.C, ← map_mul]
    exact mk_eq_zero_of_mem (by simp [S])
  let ψ : NF2 π →+* Polynomial (ZMod m) ⧸ Ideal.span S :=
    { toFun := fun p ↦ c p.a + c (p.b.val : ZMod m) * mk Polynomial.X
      map_one' := by rw [nf2_one]; dsimp; rw [ZMod.val_zero]; simp [c]
      map_zero' := by rw [nf2_zero]; dsimp; rw [ZMod.val_zero]; simp [c]
      map_add' := fun x y ↦ by
        simp only [nf2_add, map_add, map_natCast, add_val_mul hnx]; ring
      map_mul' := fun x y ↦ by
        simp only [nf2_mul, π, map_natCast, add_val_mul hnx, mul_val_mul hnx,
          cast_val_mul_mul hdiv hnx]
        rw [map_mul, zmod_hom_val c x.a, zmod_hom_val c y.a]
        linear_combination -(x.b.val : Polynomial (ZMod m) ⧸ Ideal.span S) *
          (y.b.val : Polynomial (ZMod m) ⧸ Ideal.span S) * hx2 }
  refine polyQuotEquiv S (nf2C π) ⟨0, 1⟩ ?_ ψ
    (fun r ↦ by dsimp [ψ, nf2C]; rw [ZMod.val_zero]; simp [c, mk])
    (by dsimp [ψ]; rw [hv1]; simp [c, mk]) fun p ↦ by
      dsimp [ψ]; simp only [c, mk, map_add, map_mul, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        eval₂RingHom_C', eval₂RingHom_X']
      ext <;> simp [nf2C, π]
  rintro p (rfl | rfl)
  · rw [map_pow, eval₂RingHom_X', sq]; ext <;> simp [nf2_mul]
  · rw [map_mul, eval₂RingHom_C', eval₂RingHom_X',
      show nf2C π (n : ZMod m) = ⟨n, 0⟩ from rfl]; ext <;> simp [π]

private noncomputable def poly3Equiv {m n : ℕ} [NeZero m] [NeZero n] (hn : 1 < n) (hdiv : n ∣ m) :
    (Polynomial (ZMod m) ⧸ Ideal.span
      ({Polynomial.X ^ 3, Polynomial.C (n : ZMod m) * Polynomial.X ^ 2,
        Polynomial.C (n : ZMod m) * Polynomial.X} : Set (Polynomial (ZMod m))))
        ≃+* NF3 (ZMod.castHom hdiv (ZMod n)) := by
  let π := ZMod.castHom hdiv (ZMod n)
  let S : Set (Polynomial (ZMod m)) := {Polynomial.X ^ 3,
    Polynomial.C (n : ZMod m) * Polynomial.X ^ 2, Polynomial.C (n : ZMod m) * Polynomial.X}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp Polynomial.C
  have hv1 : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
  have hx3 : mk Polynomial.X ^ 3 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hnx2 : (n : Polynomial (ZMod m) ⧸ Ideal.span S) * mk Polynomial.X ^ 2 = 0 := by
    rw [← map_natCast mk, ← map_natCast Polynomial.C, ← map_pow, ← map_mul]
    exact mk_eq_zero_of_mem (by simp [S])
  have hnx : (n : Polynomial (ZMod m) ⧸ Ideal.span S) * mk Polynomial.X = 0 := by
    rw [← map_natCast mk, ← map_natCast Polynomial.C, ← map_mul]
    exact mk_eq_zero_of_mem (by simp [S])
  let ψ : NF3 π →+* Polynomial (ZMod m) ⧸ Ideal.span S :=
    { toFun := fun p ↦ c p.a + c (p.b.val : ZMod m) * mk Polynomial.X +
        c (p.c.val : ZMod m) * mk Polynomial.X ^ 2
      map_one' := by rw [nf3_one]; dsimp; rw [ZMod.val_zero]; simp [c]
      map_zero' := by rw [nf3_zero]; dsimp; rw [ZMod.val_zero]; simp [c]
      map_add' := fun x y ↦ by
        simp only [nf3_add, map_add, map_natCast, add_val_mul hnx, add_val_mul hnx2]; ring
      map_mul' := fun x y ↦ by
        simp only [nf3_mul, π, map_natCast, add_val_mul hnx, add_val_mul hnx2, mul_val_mul hnx,
          mul_val_mul hnx2, cast_val_mul_mul hdiv hnx, cast_val_mul_mul hdiv hnx2]
        rw [map_mul, zmod_hom_val c x.a, zmod_hom_val c y.a]
        linear_combination -((x.b.val : Polynomial (ZMod m) ⧸ Ideal.span S) * y.c.val +
          x.c.val * y.b.val + x.c.val * y.c.val * mk Polynomial.X) * hx3 }
  refine polyQuotEquiv S (nf3C π) ⟨0, 1, 0⟩ ?_ ψ
    (fun r ↦ by dsimp [ψ, nf3C]; rw [ZMod.val_zero]; simp [c, mk])
    (by dsimp [ψ]; rw [hv1, ZMod.val_zero]; simp [c, mk]) fun p ↦ by
      dsimp [ψ]; simp only [c, mk, map_add, map_mul, map_pow, Ideal.Quotient.lift_mk,
        RingHom.comp_apply, eval₂RingHom_C', eval₂RingHom_X']
      ext <;> simp [nf3C, π, sq]
  rintro p (rfl | rfl | rfl)
  · rw [map_pow, eval₂RingHom_X', pow_succ, sq]; ext <;> simp [nf3_mul]
  · rw [map_mul, map_pow, eval₂RingHom_C', eval₂RingHom_X', sq,
      show nf3C π (n : ZMod m) = ⟨n, 0, 0⟩ from rfl]; ext <;> simp [π]
  · rw [map_mul, eval₂RingHom_C', eval₂RingHom_X',
      show nf3C π (n : ZMod m) = ⟨n, 0, 0⟩ from rfl]; ext <;> simp [π]

private noncomputable def z8Equiv : R_z8_x2_2x ≃+* NF2 pi82 :=
  poly2Equiv (m := 8) (n := 2) (by decide) (by decide)
private noncomputable def z4X3Equiv : R_z4_x3_repaired ≃+* NF3 pi42 :=
  poly3Equiv (m := 4) (n := 2) (by decide) (by decide)
private noncomputable def z2X3Equiv : R_z2_x3 ≃+* NF3 (ZMod.castHom (dvd_refl 2) (ZMod 2)) :=
  poly3Equiv (m := 2) (n := 2) (by decide) (dvd_refl 2)
private noncomputable def z4X2Equiv : R_z4_x2 ≃+* NF2 (ZMod.castHom (dvd_refl 4) (ZMod 4)) :=
  (Ideal.quotEquivOfEq (by simp [show (4 : ZMod 4) = 0 from rfl] :
    Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod 4))) =
      Ideal.span {Polynomial.X ^ 2, Polynomial.C (4 : ZMod 4) * Polynomial.X})).trans
    (poly2Equiv (m := 4) (n := 4) (by decide) (dvd_refl 4))

/-! ### 4. Multivariate Normal Forms and Quotient Equivalences -/

@[ext] private structure Z2Quad (isX2Y2 : Bool) where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  d : ZMod 2
  deriving DecidableEq
section
variable {f : Bool}
private instance : Fintype (Z2Quad f) := Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
  ⟨fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun p ↦ (p.a, p.b, p.c, p.d), fun _ ↦ rfl, fun _ ↦ rfl⟩
private def z2qMul (f : Bool) (x y : Z2Quad f) : Z2Quad f :=
  cond f ⟨x.a * y.a, x.a * y.b + y.a * x.b, x.a * y.c + y.a * x.c,
      x.a * y.d + y.a * x.d + x.b * y.c + x.c * y.b⟩
    ⟨x.a * y.a, x.a * y.b + y.a * x.b, x.a * y.c + y.a * x.c + x.b * y.b,
      x.a * y.d + y.a * x.d⟩
private instance : Zero (Z2Quad f) := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One (Z2Quad f) := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add (Z2Quad f) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
private instance : Neg (Z2Quad f) := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
private instance : Mul (Z2Quad f) := ⟨z2qMul f⟩
@[simp] private lemma z2q_add (x y : Z2Quad f) :
    x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
@[simp] private lemma z2q_mul (x y : Z2Quad f) : x * y = z2qMul f x y := rfl
@[simp] private lemma z2q_zero : (0 : Z2Quad f) = ⟨0, 0, 0, 0⟩ := rfl
@[simp] private lemma z2q_one : (1 : Z2Quad f) = ⟨1, 0, 0, 0⟩ := rfl
private instance : CommRing (Z2Quad f) := CommRing.ofMinimalAxioms
  (fun x y z ↦ by ext <;> simp <;> ring)
  (fun x ↦ by ext <;> exact zero_add _) (fun x ↦ by ext <;> exact neg_add_cancel _)
  (fun x y z ↦ by cases f <;> ext <;> simp [z2qMul] <;> ring)
  (fun x y ↦ by cases f <;> ext <;> simp [z2qMul] <;> ring)
  (fun x ↦ by cases f <;> ext <;> simp [z2qMul])
  (fun x y z ↦ by cases f <;> ext <;> simp [z2qMul] <;> ring)
private def z2qC : ZMod 2 →+* Z2Quad f :=
  { toFun := fun r ↦ ⟨r, 0, 0, 0⟩, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by ext <;> simp [z2qMul], map_add' := fun _ _ ↦ by ext <;> simp }
end

private abbrev Z2XY := Z2Quad false
private abbrev Z2X2Y2 := Z2Quad true

private noncomputable def z2XYEquiv : R_z2_xy ≃+* Z2XY := by
  let S : Set (MvPolynomial (Fin 2) (ZMod 2)) :=
    {MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp MvPolynomial.C
  let x₀ := mk (MvPolynomial.X 0); let x₁ := mk (MvPolynomial.X 1)
  have hx0 : x₀ ^ 3 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hx01 : x₀ * x₁ = 0 := by rw [← map_mul]; exact mk_eq_zero_of_mem (by simp [S])
  have hx1 : x₁ ^ 2 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  let ψ : Z2XY →+* R_z2_xy :=
    { toFun := fun p ↦ c p.a + c p.b * x₀ + c p.c * x₀ ^ 2 + c p.d * x₁
      map_one' := by rw [z2q_one]; simp [c], map_zero' := by rw [z2q_zero]; simp [c]
      map_add' := fun x y ↦ by simp only [z2q_add, map_add]; ring
      map_mul' := fun x y ↦ by
        simp only [z2q_mul, z2qMul, Bool.cond_false, map_add, map_mul]
        linear_combination -(c x.b * c y.c + c x.c * c y.b + c x.c * c y.c * x₀) * hx0 -
          (c x.b * c y.d + c x.d * c y.b + (c x.c * c y.d + c x.d * c y.c) * x₀) * hx01 -
          c x.d * c y.d * hx1 }
  refine mvQuotEquiv S z2qC ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ ?_ ψ
    (fun r ↦ by simp [ψ, z2qC, c, mk]) (by simp [ψ, c, mk, x₀]) (by simp [ψ, c, mk, x₁])
    fun p ↦ by ext <;> simp [ψ, c, mk, x₀, x₁, z2qC, z2qMul, sq]
  rintro p (rfl | rfl | rfl) <;> simp only [map_pow, map_mul, MvPolynomial.eval₂Hom_X',
    ite_true, ite_false, Fin.isValue, one_ne_zero] <;> decide

private noncomputable def z2X2Y2Equiv : R_z2_x2_y2 ≃+* Z2X2Y2 := by
  let S : Set (MvPolynomial (Fin 2) (ZMod 2)) := {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp MvPolynomial.C
  let x₀ := mk (MvPolynomial.X 0); let x₁ := mk (MvPolynomial.X 1)
  have hx0 : x₀ ^ 2 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hx1 : x₁ ^ 2 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  let ψ : Z2X2Y2 →+* R_z2_x2_y2 :=
    { toFun := fun p ↦ c p.a + c p.b * x₀ + c p.c * x₁ + c p.d * (x₀ * x₁)
      map_one' := by rw [z2q_one]; simp [c], map_zero' := by rw [z2q_zero]; simp [c]
      map_add' := fun x y ↦ by simp only [z2q_add, map_add]; ring
      map_mul' := fun x y ↦ by
        simp only [z2q_mul, z2qMul, Bool.cond_true, map_add, map_mul]
        linear_combination -(c x.b * c y.b + c x.b * c y.d * x₁ + c x.d * c y.b * x₁ +
          c x.d * c y.d * x₁ ^ 2) * hx0 -
          (c x.c * c y.c + c x.c * c y.d * x₀ + c x.d * c y.c * x₀) * hx1 }
  refine mvQuotEquiv S z2qC ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ?_ ψ
    (fun r ↦ by simp [ψ, z2qC, c, mk]) (by simp [ψ, c, mk, x₀]) (by simp [ψ, c, mk, x₁])
    fun p ↦ by ext <;> simp [ψ, c, mk, x₀, x₁, z2qC, z2qMul]
  rintro p (rfl | rfl) <;> simp only [map_pow, MvPolynomial.eval₂Hom_X',
    ite_true, ite_false, Fin.isValue, one_ne_zero] <;> decide

@[ext] private structure Z4XY2 where
  a : ZMod 4
  b : ZMod 2
  c : ZMod 2
  deriving DecidableEq
private instance : Fintype Z4XY2 := Fintype.ofEquiv (ZMod 4 × ZMod 2 × ZMod 2)
  ⟨fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun p ↦ (p.a, p.b, p.c), fun _ ↦ rfl, fun _ ↦ rfl⟩
private def mu24 (u : ZMod 2) : ZMod 4 := (2 * u.val : ℕ)
private lemma mu24_add (u v : ZMod 2) : mu24 (u + v) = mu24 u + mu24 v := by revert u v; decide
private lemma mu24_mul_left (a : ZMod 4) (u : ZMod 2) : a * mu24 u = mu24 (pi42 a * u) := by
  revert a u; decide
private lemma mu24_mul_right (u : ZMod 2) (a : ZMod 4) : mu24 u * a = mu24 (u * pi42 a) := by
  rw [mul_comm, mu24_mul_left, mul_comm]
private lemma pi42_mu24 (u : ZMod 2) : pi42 (mu24 u) = 0 := by revert u; decide
private instance : Zero Z4XY2 := ⟨⟨0, 0, 0⟩⟩
private instance : One Z4XY2 := ⟨⟨1, 0, 0⟩⟩
private instance : Add Z4XY2 := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg Z4XY2 := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul Z4XY2 := ⟨fun x y ↦ ⟨x.a * y.a + mu24 (x.b * y.c + x.c * y.b),
  pi42 x.a * y.b + pi42 y.a * x.b, pi42 x.a * y.c + pi42 y.a * x.c⟩⟩
@[simp] private lemma z4xy2_add (x y : Z4XY2) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
@[simp] private lemma z4xy2_mul (x y : Z4XY2) : x * y = ⟨x.a * y.a + mu24 (x.b * y.c + x.c * y.b),
  pi42 x.a * y.b + pi42 y.a * x.b, pi42 x.a * y.c + pi42 y.a * x.c⟩ := rfl
@[simp] private lemma z4xy2_zero : (0 : Z4XY2) = ⟨0, 0, 0⟩ := rfl
@[simp] private lemma z4xy2_one : (1 : Z4XY2) = ⟨1, 0, 0⟩ := rfl
private instance : CommRing Z4XY2 := CommRing.ofMinimalAxioms
  (fun x y z ↦ by ext <;> simp <;> ring)
  (fun x ↦ by ext <;> exact zero_add _) (fun x ↦ by ext <;> exact neg_add_cancel _)
  (fun x y z ↦ by
    ext
    · simp only [z4xy2_mul, map_add, map_mul, pi42_mu24, add_zero]
      rw [add_mul, mul_add, mu24_mul_right, mu24_mul_left, mul_assoc, add_assoc, add_assoc,
        ← mu24_add, ← mu24_add]; congr 2; ring
    all_goals simp [map_add, map_mul, pi42_mu24]; ring)
  (fun x y ↦ by ext <;> simp <;> ring) (fun x ↦ by ext <;> simp [mu24])
  (fun x y z ↦ by
    ext
    · simp only [z4xy2_mul, z4xy2_add, map_add]; rw [mul_add]
      simp only [add_assoc, add_left_comm (mu24 _) (x.a * z.a), ← mu24_add]; congr 2; ring
    all_goals simp [map_add]; ring)
private def z4xy2C : ZMod 4 →+* Z4XY2 :=
  { toFun := fun r ↦ ⟨r, 0, 0⟩, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by ext <;> simp [mu24], map_add' := fun _ _ ↦ by ext <;> simp }

private noncomputable def z4XY2Equiv : R_z4_xy_2 ≃+* Z4XY2 := by
  let S : Set (MvPolynomial (Fin 2) (ZMod 4)) :=
    {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1 - 2,
      2 * MvPolynomial.X 0, 2 * MvPolynomial.X 1}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp MvPolynomial.C
  let x₀ := mk (MvPolynomial.X 0); let x₁ := mk (MvPolynomial.X 1)
  have hx0 : x₀ ^ 2 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hx1 : x₁ ^ 2 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hx01 : x₀ * x₁ = 2 := sub_eq_zero.mp (by
    rw [← map_ofNat mk 2, ← map_mul, ← map_sub]; exact mk_eq_zero_of_mem (by simp [S]))
  have h2x0 : (2 : R_z4_xy_2) * x₀ = 0 := by
    rw [← map_ofNat mk 2, ← map_mul]; exact mk_eq_zero_of_mem (by simp [S])
  have h2x1 : (2 : R_z4_xy_2) * x₁ = 0 := by
    rw [← map_ofNat mk 2, ← map_mul]; exact mk_eq_zero_of_mem (by simp [S])
  let ψ : Z4XY2 →+* R_z4_xy_2 :=
    { toFun := fun p ↦ c p.a + c (p.b.val : ZMod 4) * x₀ + c (p.c.val : ZMod 4) * x₁
      map_one' := by rw [z4xy2_one]; dsimp; rw [ZMod.val_zero]; simp [c]
      map_zero' := by rw [z4xy2_zero]; dsimp; rw [ZMod.val_zero]; simp [c]
      map_add' := fun x y ↦ by
        simp only [z4xy2_add, map_add, map_natCast, add_val_mul h2x0, add_val_mul h2x1]; ring
      map_mul' := fun x y ↦ by
        simp only [z4xy2_mul, pi42, map_natCast, add_val_mul h2x0, add_val_mul h2x1,
          mul_val_mul h2x0, mul_val_mul h2x1,
          cast_val_mul_mul (by decide : 2 ∣ 4) h2x0, cast_val_mul_mul (by decide : 2 ∣ 4) h2x1]
        have hmu : ∀ u : ZMod 2, c (mu24 u) = (u.val : R_z4_xy_2) * 2 := fun u ↦ by
          rw [mu24, map_natCast]; push_cast; ring
        have h2_2 : (2 : R_z4_xy_2) * 2 = 0 := by
          rw [← map_ofNat c 2, ← map_mul, show (2 * 2 : ZMod 4) = 0 by decide, map_zero]
        have h2mul : ((x.b * y.c + x.c * y.b).val : R_z4_xy_2) * 2 =
            ((x.b.val * y.c.val + x.c.val * y.b.val : ℕ) : R_z4_xy_2) * 2 := by
          rw [show x.b * y.c + x.c * y.b = ((x.b.val * y.c.val + x.c.val * y.b.val : ℕ) : ZMod 2)
            from by revert x y; decide, val_natCast_mul h2_2]
        rw [map_add, map_mul, zmod_hom_val c x.a, zmod_hom_val c y.a, hmu, h2mul]; push_cast
        linear_combination -((x.b.val : R_z4_xy_2) * y.c.val + x.c.val * y.b.val) * hx01 -
          x.b.val * y.b.val * hx0 - x.c.val * y.c.val * hx1 }
  refine mvQuotEquiv S z4xy2C ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ?_ ψ
    (fun r ↦ by dsimp [ψ, z4xy2C]; rw [ZMod.val_zero]; simp [c, mk])
    (by dsimp [ψ]; rw [show (1 : ZMod 2).val = 1 by decide, ZMod.val_zero]; simp [c, mk, x₀])
    (by dsimp [ψ]; rw [show (1 : ZMod 2).val = 1 by decide, ZMod.val_zero]; simp [c, mk, x₁])
    fun p ↦ by
      dsimp [ψ]; simp only [c, mk, x₀, x₁, map_add, map_mul, Ideal.Quotient.lift_mk,
        RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      ext <;> simp [z4xy2C, pi42, mu24]
  rintro p (rfl | rfl | rfl | rfl | rfl) <;> simp only [map_pow, map_sub, map_mul, map_ofNat,
    MvPolynomial.eval₂Hom_X', ite_true, ite_false, Fin.isValue, one_ne_zero] <;> decide

/-! ### 5. Local-Ring Proofs and Erratum 3 Cardinality Disproof -/

/-- `R_z8_x2_2x = ℤ₈[x] / (x², 2x)` is a finite local ring. -/
theorem isLocalRing_z8_x2_2x : IsLocalRing R_z8_x2_2x := ofCube z8Equiv (by decide) (by decide)

/-- `R_z2_xy = ℤ₂[x, y] / (x³, xy, y²)` is a finite local ring. -/
theorem isLocalRing_z2_xy : IsLocalRing R_z2_xy := ofCube z2XYEquiv (by decide) (by decide)

/-- `R_z2_x3 = ℤ₂[x] / (x³, 2x², 2x)` is a finite local ring (of order `8`). -/
theorem isLocalRing_z2_x3 : IsLocalRing R_z2_x3 := ofCube z2X3Equiv (by decide) (by decide)

/-- `R_z4_x3_repaired = ℤ₄[x] / (x³, 2x², 2x)` is a finite local ring. -/
theorem isLocalRing_z4_x3_repaired : IsLocalRing R_z4_x3_repaired :=
  ofCube z4X3Equiv (by decide) (by decide)

/-- `R_z4_x2 = ℤ₄[x] / (x²)` is a finite local ring. -/
theorem isLocalRing_z4_x2 : IsLocalRing R_z4_x2 := ofCube z4X2Equiv (by decide) (by decide)

/-- `R_z2_x2_y2 = ℤ₂[x, y] / (x², y²)` is a finite local ring. -/
theorem isLocalRing_z2_x2_y2 : IsLocalRing R_z2_x2_y2 :=
  ofCube z2X2Y2Equiv (by decide) (by decide)

/-- `R_z4_xy_2 = ℤ₄[x, y] / (x², y², xy - 2, 2x, 2y)` is a finite local ring. -/
theorem isLocalRing_z4_xy_2 : IsLocalRing R_z4_xy_2 := ofCube z4XY2Equiv (by decide) (by decide)

/-- `R_z2_x3` has cardinality `8`, since `2 = 0` in `ℤ₂`. -/
theorem card_z2_x3 : Nat.card R_z2_x3 = 8 := by
  rw [Nat.card_congr z2X3Equiv.toEquiv, Nat.card_eq_fintype_card]; decide

/-- `R_z8_x2_2x` has cardinality `16`. -/
theorem card_z8_x2_2x : Nat.card R_z8_x2_2x = 16 := by
  rw [Nat.card_congr z8Equiv.toEquiv, Nat.card_eq_fintype_card]; decide

/-- Disproof of isomorphism: `SimpleGraph.beckZeroDivisorGraph R_z2_x3` is not isomorphic to
`SimpleGraph.beckZeroDivisorGraph R_z8_x2_2x` (ring cardinalities `8 ≠ 16`). -/
theorem not_iso_z2_x3_z8_x2_2x : IsEmpty (SimpleGraph.beckZeroDivisorGraph R_z2_x3 ≃g
    SimpleGraph.beckZeroDivisorGraph R_z8_x2_2x) :=
  ⟨fun e ↦ by
    have h := Nat.card_congr e.toEquiv
    rw [card_z2_x3, card_z8_x2_2x] at h; exact absurd h (by decide)⟩

/-! ### 6. Threshold Isomorphism Class (`R_z8_x2_2x`, `R_z4_x3_repaired`, `R_z2_xy`) -/

private def nfZ8IsoZ4X3 :
    SimpleGraph.beckZeroDivisorGraph (NF2 pi82) ≃g SimpleGraph.beckZeroDivisorGraph (NF3 pi42) :=
  { toFun := fun x ↦ if x.a.val % 2 = 1 then ⟨(x.a.val % 4 : ℕ), x.b, (x.a.val / 4 : ℕ)⟩
      else if x.a.val % 4 = 0 then ⟨(2 * x.b.val : ℕ), 0, (x.a.val / 4 : ℕ)⟩
      else ⟨(2 * (x.a.val / 4) : ℕ), 1, x.b⟩
    invFun := fun y ↦ if y.a.val % 2 = 1 then ⟨(y.a.val + 4 * y.c.val : ℕ), y.b⟩
      else if y.b = 0 then ⟨(4 * y.c.val : ℕ), (y.a.val / 2 : ℕ)⟩
      else ⟨(2 + 4 * (y.a.val / 2) : ℕ), y.c⟩
    left_inv := by decide, right_inv := by decide, map_rel_iff' := by decide }
private def nfZ4X3IsoZ2XY :
    SimpleGraph.beckZeroDivisorGraph (NF3 pi42) ≃g SimpleGraph.beckZeroDivisorGraph Z2XY :=
  { toFun := fun y ↦ ⟨(y.a.val % 2 : ℕ), y.b, y.c, (y.a.val / 2 : ℕ)⟩
    invFun := fun z ↦ ⟨(z.a.val + 2 * z.d.val : ℕ), z.b, z.c⟩
    left_inv := by decide, right_inv := by decide, map_rel_iff' := by decide }

/-- Explicit graph isomorphism between the Beck zero-divisor graphs of `R_z8_x2_2x` and
`R_z4_x3_repaired`. -/
noncomputable def iso_z8_z4_x3_repaired : SimpleGraph.beckZeroDivisorGraph R_z8_x2_2x ≃g
    SimpleGraph.beckZeroDivisorGraph R_z4_x3_repaired :=
  (z8Equiv.beckZeroDivisorGraphIso.trans nfZ8IsoZ4X3).trans z4X3Equiv.symm.beckZeroDivisorGraphIso

/-- Explicit graph isomorphism between `SimpleGraph.beckZeroDivisorGraph R_z8_x2_2x` and
`SimpleGraph.beckZeroDivisorGraph R_z2_xy`. -/
noncomputable def iso_z8_z2_xy :
    SimpleGraph.beckZeroDivisorGraph R_z8_x2_2x ≃g SimpleGraph.beckZeroDivisorGraph R_z2_xy :=
  ((z8Equiv.beckZeroDivisorGraphIso.trans nfZ8IsoZ4X3).trans nfZ4X3IsoZ2XY).trans
    z2XYEquiv.symm.beckZeroDivisorGraphIso

private def z8Weight (x : NF2 pi82) : ℕ :=
  if x = 0 then 5 else if x.a.val % 2 = 1 then 0 else if x.a.val % 4 = 0 then 3 else 2

/-- `SimpleGraph.beckZeroDivisorGraph R_z8_x2_2x` is a threshold graph, realized by
weights `w(0) = 5`, `w(K_3) = 3`, `w(I_4) = 2`, `w(U_8) = 0` with threshold `4`. -/
theorem isThresholdGraph_z8_x2_2x :
    (SimpleGraph.beckZeroDivisorGraph R_z8_x2_2x).IsThresholdGraph := by
  rw [z8Equiv.beckZeroDivisorGraphIso.isThresholdGraph_iff, show
    SimpleGraph.beckZeroDivisorGraph (NF2 pi82) = SimpleGraph.weightedThresholdGraph z8Weight 4
      from by ext x y; rw [SimpleGraph.beckZeroDivisorGraph_adj,
        SimpleGraph.weightedThresholdGraph_adj]; revert x y; decide]
  exact SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat z8Weight 4

/-- `SimpleGraph.beckZeroDivisorGraph R_z4_x3_repaired` is a threshold graph. -/
theorem isThresholdGraph_z4_x3_repaired :
    (SimpleGraph.beckZeroDivisorGraph R_z4_x3_repaired).IsThresholdGraph :=
  iso_z8_z4_x3_repaired.symm.isThresholdGraph_iff.mpr isThresholdGraph_z8_x2_2x

/-- `SimpleGraph.beckZeroDivisorGraph R_z2_xy` is a threshold graph. -/
theorem isThresholdGraph_z2_xy : (SimpleGraph.beckZeroDivisorGraph R_z2_xy).IsThresholdGraph :=
  iso_z8_z2_xy.symm.isThresholdGraph_iff.mpr isThresholdGraph_z8_x2_2x

/-! ### 7. Non-Threshold Isomorphism Class and `2K_2` Embedding (Fig. 4) -/

private def nfZ4X2IsoZ2X2Y2 :
    SimpleGraph.beckZeroDivisorGraph (NF2 (ZMod.castHom (dvd_refl 4) (ZMod 4))) ≃g
      SimpleGraph.beckZeroDivisorGraph Z2X2Y2 :=
  { toFun := fun x ↦ ⟨(x.a.val % 2 : ℕ), (x.a.val / 2 : ℕ), (x.b.val % 2 : ℕ), (x.b.val / 2 : ℕ)⟩
    invFun := fun y ↦ ⟨(y.a.val + 2 * y.b.val : ℕ), (y.c.val + 2 * y.d.val : ℕ)⟩
    left_inv := by decide, right_inv := by decide, map_rel_iff' := by decide }
private def nfZ2X2Y2IsoZ4XY2 :
    SimpleGraph.beckZeroDivisorGraph Z2X2Y2 ≃g SimpleGraph.beckZeroDivisorGraph Z4XY2 :=
  { toFun := fun y ↦ ⟨(y.a.val + 2 * y.d.val : ℕ), y.b, y.c⟩
    invFun := fun z ↦ ⟨(z.a.val % 2 : ℕ), z.b, z.c, (z.a.val / 2 : ℕ)⟩
    left_inv := by decide, right_inv := by decide, map_rel_iff' := by decide }

/-- Explicit graph isomorphism between `SimpleGraph.beckZeroDivisorGraph R_z4_x2` and
`SimpleGraph.beckZeroDivisorGraph R_z2_x2_y2`. -/
noncomputable def iso_z4_x2_z2_x2_y2 :
    SimpleGraph.beckZeroDivisorGraph R_z4_x2 ≃g SimpleGraph.beckZeroDivisorGraph R_z2_x2_y2 :=
  (z4X2Equiv.beckZeroDivisorGraphIso.trans nfZ4X2IsoZ2X2Y2).trans
    z2X2Y2Equiv.symm.beckZeroDivisorGraphIso

/-- Explicit graph isomorphism between `SimpleGraph.beckZeroDivisorGraph R_z4_x2` and
`SimpleGraph.beckZeroDivisorGraph R_z4_xy_2`. -/
noncomputable def iso_z4_x2_z4_xy_2 :
    SimpleGraph.beckZeroDivisorGraph R_z4_x2 ≃g SimpleGraph.beckZeroDivisorGraph R_z4_xy_2 :=
  ((z4X2Equiv.beckZeroDivisorGraphIso.trans nfZ4X2IsoZ2X2Y2).trans nfZ2X2Y2IsoZ4XY2).trans
    z4XY2Equiv.symm.beckZeroDivisorGraphIso

private lemma z4X2Equiv_mk (p : Polynomial (ZMod 4)) : z4X2Equiv (Ideal.Quotient.mk _ p) =
    Polynomial.eval₂RingHom (nf2C (ZMod.castHom (dvd_refl 4) (ZMod 4))) ⟨0, 1⟩ p := by
  simp [z4X2Equiv, poly2Equiv, polyQuotEquiv, Ideal.quotEquivOfEq_mk]

/-- Explicit induced `twoK2Graph` embedding into `SimpleGraph.beckZeroDivisorGraph R_z4_x2` on
the disjoint edges `(x, 3x)` and `(2, 2 + 2x)`. -/
noncomputable def twoK2_embedding_z4_x2 :
    SimpleGraph.twoK2Graph ↪g SimpleGraph.beckZeroDivisorGraph R_z4_x2 :=
  let q : Fin 2 ⊕ Fin 2 → R_z4_x2
    | .inl 0 => Ideal.Quotient.mk _ Polynomial.X
    | .inl 1 => Ideal.Quotient.mk _ (3 * Polynomial.X)
    | .inr 0 => Ideal.Quotient.mk _ 2
    | .inr 1 => Ideal.Quotient.mk _ (2 + 2 * Polynomial.X)
  let t : Fin 2 ⊕ Fin 2 → NF2 (ZMod.castHom (dvd_refl 4) (ZMod 4))
    | .inl 0 => ⟨0, 1⟩ | .inl 1 => ⟨0, 3⟩ | .inr 0 => ⟨2, 0⟩ | .inr 1 => ⟨2, 2⟩
  have hval : ∀ i, z4X2Equiv (q i) = t i := fun i ↦ by
    rcases i with u | u <;> fin_cases u <;> dsimp [q, t] <;> rw [z4X2Equiv_mk] <;>
      simp only [map_add, map_mul, map_ofNat, eval₂RingHom_X'] <;> decide
  { toFun := q
    inj' := fun i j h ↦ by
      have he := congrArg z4X2Equiv h; rw [hval i, hval j] at he
      rcases i with u | u <;> rcases j with v | v <;> fin_cases u <;> fin_cases v <;>
        first | rfl | exact absurd he (by decide)
    map_rel_iff' := fun {i j} ↦ by
      change (SimpleGraph.beckZeroDivisorGraph R_z4_x2).Adj (q i) (q j) ↔ _
      rw [← z4X2Equiv.beckZeroDivisorGraphIso.map_rel_iff, RingEquiv.beckZeroDivisorGraphIso_apply,
        RingEquiv.beckZeroDivisorGraphIso_apply, hval i, hval j]
      rcases i with u | u <;> rcases j with v | v <;> fin_cases u <;> fin_cases v <;> decide }

/-- `SimpleGraph.beckZeroDivisorGraph R_z4_x2` is not a threshold graph, because it contains an
induced copy of `twoK2Graph`. -/
theorem not_isThresholdGraph_z4_x2 :
    ¬ (SimpleGraph.beckZeroDivisorGraph R_z4_x2).IsThresholdGraph :=
  fun h ↦ h.not_hasAlternatingFourCycle
    (SimpleGraph.HasAlternatingFourCycle.of_twoK2Graph ⟨twoK2_embedding_z4_x2⟩)

/-- `SimpleGraph.beckZeroDivisorGraph R_z2_x2_y2` is not a threshold graph. -/
theorem not_isThresholdGraph_z2_x2_y2 :
    ¬ (SimpleGraph.beckZeroDivisorGraph R_z2_x2_y2).IsThresholdGraph :=
  fun h ↦ not_isThresholdGraph_z4_x2 (iso_z4_x2_z2_x2_y2.isThresholdGraph_iff.mpr h)

/-- `SimpleGraph.beckZeroDivisorGraph R_z4_xy_2` is not a threshold graph. -/
theorem not_isThresholdGraph_z4_xy_2 :
    ¬ (SimpleGraph.beckZeroDivisorGraph R_z4_xy_2).IsThresholdGraph :=
  fun h ↦ not_isThresholdGraph_z4_x2 (iso_z4_x2_z4_xy_2.isThresholdGraph_iff.mpr h)

end Papers.arxiv_2203_14217
