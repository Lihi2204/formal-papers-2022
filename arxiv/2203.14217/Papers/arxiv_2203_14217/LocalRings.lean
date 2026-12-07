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
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local-Ring Families and Prime-Power Threshold Realization (Section 3)

Formalization of Theorems 7, 8, and Corollary 9 of Rameez Raja and Samir Ahmad Wagay,
*Realization of zero-divisor graphs of finite commutative rings as threshold graphs*
(`arXiv:2203.14217v2`, Section 3), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Theorem 7**: `ℤ_{p^α}[x] / (x², p x)` (`p` prime, `α ≥ 1`) is a finite local
   ring of order `p^(α + 1)` with exact ideal membership, and its Beck zero-divisor graph is
   connected and threshold.
2. **Theorem 8**: For every prime `p` (including `p = 2`), `ℤ_p[x] / (x^p)` (order
   `p^p`), `ℤ_p[x, y] / (x³, x y, y²)` (order `p^4`), and `ℤ_{p²}[x] / (p x, x² - p)` (order
   `p^3`) are finite local rings with exact ideal membership whose Beck zero-divisor graphs are
   connected and threshold.
3. **Corollary 9**: `ℤ_{p^α}` (`p` prime, `α ≥ 1`) is a local ring whose Beck zero-divisor graph
   is connected and threshold, deduced via its canonical embedding into `ℤ_{p^α}[x] / (x², p x)`.
-/

public section

namespace Papers.arxiv_2203_14217

/-! ### 1. Shared Algebraic, Quotient, and Threshold Helpers -/

private lemma eval₂RingHom_C' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : S)
    (r : R) : Polynomial.eval₂RingHom f t (Polynomial.C r) = f r := by
  simp [Polynomial.coe_eval₂RingHom]

private lemma eval₂RingHom_X' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : S) :
    Polynomial.eval₂RingHom f t Polynomial.X = t := by
  simp [Polynomial.coe_eval₂RingHom]

private lemma val_natCast_mul {R : Type*} [CommRing R] {n : ℕ} {x : R}
    (hnx : (n : R) * x = 0) (k : ℕ) : ((k : ZMod n).val : R) * x = (k : R) * x := by
  have h : (k : R) * x = (n : R) * x * (k / n : ℕ) + ((k % n : ℕ) : R) * x := by
    conv_lhs => rw [← Nat.div_add_mod k n]
    push_cast; ring
  rw [ZMod.val_natCast, h, hnx, zero_mul, zero_add]

private lemma add_val_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {x : R}
    (hnx : (n : R) * x = 0) (u v : ZMod n) :
    ((u + v).val : R) * x = (u.val : R) * x + (v.val : R) * x := by
  have h : u + v = ((u.val + v.val : ℕ) : ZMod n) := by push_cast; simp
  rw [h, val_natCast_mul hnx]; push_cast; ring

private lemma mul_val_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {x : R}
    (hnx : (n : R) * x = 0) (u v : ZMod n) :
    ((u * v).val : R) * x = (u.val : R) * ((v.val : R) * x) := by
  have h : u * v = ((u.val * v.val : ℕ) : ZMod n) := by push_cast; simp
  rw [h, val_natCast_mul hnx]; push_cast; ring

private lemma cast_val_mul {R : Type*} [CommRing R] {m n : ℕ} [NeZero m]
    (hdiv : n ∣ m) {x : R} (hnx : (n : R) * x = 0) (a : ZMod m) :
    ((ZMod.castHom hdiv (ZMod n) a).val : R) * x = (a.val : R) * x := by
  have h : ZMod.castHom hdiv (ZMod n) a = (a.val : ZMod n) := by
    conv_lhs => rw [ZMod.castHom_apply, ← ZMod.natCast_zmod_val a, ZMod.cast_natCast hdiv]
  rw [h, val_natCast_mul hnx]

private lemma cast_val_mul_mul {R : Type*} [CommRing R] {m n : ℕ} [NeZero m]
    (hdiv : n ∣ m) {x : R} (hnx : (n : R) * x = 0) (a : ZMod m) (r : R) :
    ((ZMod.castHom hdiv (ZMod n) a).val : R) * (r * x) = (a.val : R) * (r * x) := by
  rw [mul_left_comm, cast_val_mul hdiv hnx, mul_left_comm]

private lemma castHom_eq_zero_iff_dvd {p m : ℕ} (hp : p.Prime) [NeZero m] (hdiv : p ∣ m)
    (a : ZMod m) : ZMod.castHom hdiv (ZMod p) a = 0 ↔ p ∣ a.val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ZMod.castHom hdiv (ZMod p) a = (a.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]

private lemma isUnit_zmod_pow_of_not_dvd {p α : ℕ} (hp : p.Prime) (a : ZMod (p ^ α))
    (ha : ¬ p ∣ a.val) : IsUnit a := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hcop : a.val.Coprime (p ^ α) := (hp.coprime_iff_not_dvd.mpr ha).symm.pow_right α
  simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val (p ^ α)).mpr hcop

private lemma zmod_pow_eq_zero_of_dvd {p α k : ℕ} (hp : p.Prime) (hak : α ≤ k)
    {a : ZMod (p ^ α)} (hd : p ∣ a.val) : a ^ k = 0 := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact (Nat.pow_dvd_pow p hak).trans (pow_dvd_pow_of_dvd hd k)

private lemma isLocalRing_of_hom_field_nil {T : Type*} [CommRing T] [Nontrivial T]
    {p : ℕ} [Fact p.Prime] (π : T →+* ZMod p) (hnil : ∀ x : T, π x = 0 → IsNilpotent x)
    (hlift : ∀ a : ZMod p, ∃ y : T, π y = a) : IsLocalRing T := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  by_cases hx : π x = 0
  · exact Or.inr (hnil x hx).isUnit_one_sub
  · obtain ⟨u, hu⟩ := hlift (π x)⁻¹
    have h1u : π (1 - u * x) = 0 := by simp [hu, inv_mul_cancel₀ hx]
    have hunit : IsUnit (u * x) := by simpa using (hnil (1 - u * x) h1u).isUnit_one_sub
    exact Or.inl (isUnit_of_mul_isUnit_right hunit)

private lemma isLocalRing_of_equiv_field_nil {R T : Type*} [CommRing R] [CommRing T]
    [Nontrivial T] {p : ℕ} [Fact p.Prime] (e : R ≃+* T) (π : T →+* ZMod p)
    (hnil : ∀ x : T, π x = 0 → IsNilpotent x) (hlift : ∀ a : ZMod p, ∃ y : T, π y = a) :
    IsLocalRing R := by
  have : IsLocalRing T := isLocalRing_of_hom_field_nil π hnil hlift
  have : Nontrivial R := e.symm.injective.nontrivial
  exact IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective

private lemma mk_eq_zero_of_mem {R : Type*} [CommRing R] {S : Set R} {p : R} (hp : p ∈ S) :
    Ideal.Quotient.mk (Ideal.span S) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

private lemma mem_span_ker {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {G : Set R} (hG : ∀ p ∈ G, f p = 0) {a : R} (ha : a ∈ Ideal.span G) : f a = 0 :=
  (Ideal.span_le (I := RingHom.ker f)).mpr hG ha

private noncomputable def polyQuotEquiv {m : ℕ} {T : Type*} [CommRing T]
    (S : Set (Polynomial (ZMod m))) (cT : ZMod m →+* T) (t : T)
    (hker : ∀ q ∈ S, Polynomial.eval₂RingHom cT t q = 0)
    (ψ : T →+* Polynomial (ZMod m) ⧸ Ideal.span S)
    (hψc : ∀ r, ψ (cT r) = Ideal.Quotient.mk _ (Polynomial.C r))
    (hψt : ψ t = Ideal.Quotient.mk _ Polynomial.X)
    (hφψ : ∀ q : T, Ideal.Quotient.lift (Ideal.span S) (Polynomial.eval₂RingHom cT t)
      (fun _ ha ↦ mem_span_ker _ hker ha) (ψ q) = q) :
    (Polynomial (ZMod m) ⧸ Ideal.span S) ≃+* T :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift _ _ (fun _ ha ↦ mem_span_ker _ hker ha)) ψ (RingHom.ext hφψ) (by
      apply Ideal.Quotient.ringHom_ext; apply Polynomial.ringHom_ext
      · intro r; simp [hψc, eval₂RingHom_C']
      · simp [hψt, eval₂RingHom_X'])

private noncomputable def mvQuotEquiv {m : ℕ} {T : Type*} [CommRing T]
    (S : Set (MvPolynomial (Fin 2) (ZMod m))) (cT : ZMod m →+* T) (t₀ t₁ : T)
    (hker : ∀ q ∈ S, MvPolynomial.eval₂Hom cT (fun i ↦ if i = 0 then t₀ else t₁) q = 0)
    (ψ : T →+* MvPolynomial (Fin 2) (ZMod m) ⧸ Ideal.span S)
    (hψc : ∀ r, ψ (cT r) = Ideal.Quotient.mk _ (MvPolynomial.C r))
    (hψ0 : ψ t₀ = Ideal.Quotient.mk _ (MvPolynomial.X 0))
    (hψ1 : ψ t₁ = Ideal.Quotient.mk _ (MvPolynomial.X 1))
    (hφψ : ∀ q : T, Ideal.Quotient.lift (Ideal.span S)
      (MvPolynomial.eval₂Hom cT (fun i ↦ if i = 0 then t₀ else t₁))
      (fun _ ha ↦ mem_span_ker _ hker ha) (ψ q) = q) :
    (MvPolynomial (Fin 2) (ZMod m) ⧸ Ideal.span S) ≃+* T :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift _ _ (fun _ ha ↦ mem_span_ker _ hker ha)) ψ (RingHom.ext hφψ) (by
      apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext
      · intro r; simp [hψc]
      · intro i; fin_cases i <;> simp [hψ0, hψ1])

private lemma fourStratumThreshold {T : Type*} [CommRing T] (U M : T → Prop)
    (hU : ∀ {x y : T}, x ≠ 0 → U y → ¬ U x → x * y ≠ 0)
    (hUU : ∀ {x y : T}, U x → U y → x * y ≠ 0)
    (hNN : ∀ {x y : T}, x ≠ 0 → y ≠ 0 → ¬ U x → ¬ U y → (x * y = 0 ↔ ¬ M x ∨ ¬ M y)) :
    (SimpleGraph.beckZeroDivisorGraph T).IsThresholdGraph := by
  classical
  let w : T → ℕ := fun z ↦ if z = 0 then 6 else if U z then 0 else if M z then 2 else 4
  have hwt : SimpleGraph.beckZeroDivisorGraph T = SimpleGraph.weightedThresholdGraph w 5 := by
    ext x y; rw [SimpleGraph.beckZeroDivisorGraph_adj, SimpleGraph.weightedThresholdGraph_adj]
    refine and_congr_right fun _ ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp only [zero_mul, true_iff, w, ↓reduceIte]; split_ifs <;> omega
    · by_cases hy : y = 0
      · subst hy; simp only [mul_zero, true_iff, w, ↓reduceIte]; split_ifs <;> omega
      · simp only [w, hx, hy, ↓reduceIte]
        by_cases hUx : U x <;> by_cases hUy : U y
        · simp [hUU hUx hUy, hUx, hUy]
        · have hxy : x * y ≠ 0 := mul_comm x y ▸ hU hy hUx hUy
          simp only [hxy, false_iff, hUx, hUy, ↓reduceIte, zero_add]; split_ifs <;> omega
        · have hxy : x * y ≠ 0 := hU hx hUy hUx
          simp only [hxy, false_iff, hUx, hUy, ↓reduceIte, add_zero]; split_ifs <;> omega
        · rw [hNN hx hy hUx hUy]
          by_cases hMx : M x <;> by_cases hMy : M y <;> simp [hUx, hUy, hMx, hMy]
  exact hwt ▸ SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat w 5

/-! ### 2. Theorem 7: `ℤ_{p^α}[x] / (x², p x)` -/

@[ext] private structure NF2 {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) where
  a : A
  b : B
  deriving DecidableEq

section NF2Instances
variable {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
private instance [Fintype A] [Fintype B] : Fintype (NF2 π) := Fintype.ofEquiv (A × B)
  ⟨fun q ↦ ⟨q.1, q.2⟩, fun q ↦ (q.a, q.b), fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance [Nontrivial A] : Nontrivial (NF2 π) :=
  ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ zero_ne_one (congrArg NF2.a h)⟩⟩
private instance : Zero (NF2 π) := ⟨⟨0, 0⟩⟩
private instance : One (NF2 π) := ⟨⟨1, 0⟩⟩
private instance : Add (NF2 π) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg (NF2 π) := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
private instance : Mul (NF2 π) := ⟨fun x y ↦ ⟨x.a * y.a, π x.a * y.b + π y.a * x.b⟩⟩
@[simp] private lemma nf2_a0 : (0 : NF2 π).a = 0 := rfl
@[simp] private lemma nf2_b0 : (0 : NF2 π).b = 0 := rfl
@[simp] private lemma nf2_a1 : (1 : NF2 π).a = 1 := rfl
@[simp] private lemma nf2_b1 : (1 : NF2 π).b = 0 := rfl
@[simp] private lemma nf2_add_a (x y : NF2 π) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma nf2_add_b (x y : NF2 π) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma nf2_neg_a (x : NF2 π) : (-x).a = -x.a := rfl
@[simp] private lemma nf2_neg_b (x : NF2 π) : (-x).b = -x.b := rfl
@[simp] private lemma nf2_mul_a (x y : NF2 π) : (x * y).a = x.a * y.a := rfl
@[simp] private lemma nf2_mul_b (x y : NF2 π) : (x * y).b = π x.a * y.b + π y.a * x.b := rfl
private instance : CommRing (NF2 π) := CommRing.ofMinimalAxioms
  (fun x y z ↦ by ext <;> simp <;> ring) (fun x ↦ by ext <;> simp)
  (fun x ↦ by ext <;> exact neg_add_cancel _)
  (fun x y z ↦ by ext <;> simp [map_mul] <;> ring)
  (fun x y ↦ by ext <;> simp <;> ring) (fun x ↦ by ext <;> simp)
  (fun x y z ↦ by ext <;> simp [map_add] <;> ring)
private def nf2C : A →+* NF2 π :=
  { toFun := fun r ↦ ⟨r, 0⟩, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by ext <;> simp, map_add' := fun _ _ ↦ by ext <;> simp }
end NF2Instances

private noncomputable def poly2Equiv {m n : ℕ} [NeZero m] [NeZero n] [Fact (1 < n)]
    (hdiv : n ∣ m) :
    (Polynomial (ZMod m) ⧸ Ideal.span
      ({Polynomial.X ^ 2, Polynomial.C (n : ZMod m) * Polynomial.X} : Set (Polynomial (ZMod m))))
        ≃+* NF2 (ZMod.castHom hdiv (ZMod n)) := by
  let π := ZMod.castHom hdiv (ZMod n)
  let S : Set (Polynomial (ZMod m)) := {Polynomial.X ^ 2, Polynomial.C (n : ZMod m) * Polynomial.X}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp Polynomial.C
  let R := Polynomial (ZMod m) ⧸ Ideal.span S
  have hx2 : mk Polynomial.X * mk Polynomial.X = 0 := by
    rw [← sq, ← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hnx : (n : R) * mk Polynomial.X = 0 := by
    rw [← map_natCast mk, ← map_natCast Polynomial.C, ← map_mul]
    exact mk_eq_zero_of_mem (by simp [S])
  let ψ : NF2 π →+* R :=
    { toFun := fun q ↦ c q.a + c (q.b.val : ZMod m) * mk Polynomial.X
      map_one' := by simp [c]
      map_zero' := by simp [c]
      map_add' := fun x y ↦ by
        simp only [nf2_add_a, nf2_add_b, map_add, map_natCast, add_val_mul hnx]; ring
      map_mul' := fun x y ↦ by
        simp only [nf2_mul_a, nf2_mul_b, π, map_natCast, add_val_mul hnx, mul_val_mul hnx,
          cast_val_mul_mul hdiv hnx]
        have hcx : ∀ r : ZMod m, c r = (r.val : R) := fun r ↦ by
          conv_lhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
        rw [map_mul, hcx x.a, hcx y.a]
        linear_combination -(x.b.val : R) * (y.b.val : R) * hx2 }
  refine polyQuotEquiv S (nf2C π) ⟨0, 1⟩ ?_ ψ (fun r ↦ by simp [ψ, nf2C, c, mk])
    (by dsimp [ψ]; rw [ZMod.val_one n]; simp [c, mk]) fun q ↦ by
      dsimp [ψ]
      simp only [c, mk, map_add, map_mul, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        eval₂RingHom_C', eval₂RingHom_X']
      ext <;> simp [nf2C, π]
  rintro q (rfl | rfl)
  · rw [map_pow, eval₂RingHom_X', sq]; ext <;> simp
  · rw [map_mul, eval₂RingHom_C', eval₂RingHom_X',
      show nf2C π (n : ZMod m) = ⟨(n : ZMod m), 0⟩ from rfl]
    ext <;> simp [π, ZMod.castHom_apply]

private lemma poly2_eval₂_eq {m n : ℕ} (hdiv : n ∣ m)
    (f : Polynomial (ZMod m)) :
    Polynomial.eval₂RingHom (nf2C (ZMod.castHom hdiv (ZMod n))) ⟨0, 1⟩ f =
      ⟨f.coeff 0, ZMod.castHom hdiv (ZMod n) (f.coeff 1)⟩ := by
  let π := ZMod.castHom hdiv (ZMod n)
  have hsq : (⟨0, 1⟩ : NF2 π) ^ 2 = 0 := by ext <;> simp [sq]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; ext <;> simp
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eval₂RingHom_C', eval₂RingHom_X']
    rcases k with _ | _ | k
    · ext <;> simp [nf2C]
    · ext <;> simp [nf2C]
    · rw [pow_succ, pow_succ, mul_assoc, ← sq, hsq, mul_zero, mul_zero]
      ext <;> simp

/-- Exact ideal membership for `ℤ_{p^α}[x] / (x², p x)`: `f ∈ (x², p x)` if and only if
`f.coeff 0 = 0` in `ZMod (p ^ α)` and `p ∣ (f.coeff 1).val`. -/
theorem thm7_mem_ideal_iff (p α : ℕ) (hp : p.Prime) (hα : 1 ≤ α)
    (f : Polynomial (ZMod (p ^ α))) :
    f ∈ Ideal.span ({Polynomial.X ^ 2, Polynomial.C (p : ZMod (p ^ α)) * Polynomial.X} :
      Set (Polynomial (ZMod (p ^ α)))) ↔ f.coeff 0 = 0 ∧ p ∣ (f.coeff 1).val := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hdiv : p ∣ p ^ α := dvd_pow_self p (Nat.ne_of_gt hα)
  let e := poly2Equiv hdiv
  have he : e (Ideal.Quotient.mk _ f) = ⟨f.coeff 0, ZMod.castHom hdiv (ZMod p) (f.coeff 1)⟩ :=
    poly2_eval₂_eq hdiv f
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff e e.injective, he, NF2.ext_iff]
  simp only [nf2_a0, nf2_b0, castHom_eq_zero_iff_dvd hp hdiv]

/-- `ℤ_{p^α}[x] / (x², p x)` has cardinality `p ^ (α + 1)` (and is therefore finite). -/
theorem thm7_card (p α : ℕ) (hp : p.Prime) (hα : 1 ≤ α) :
    Nat.card (Polynomial (ZMod (p ^ α)) ⧸ Ideal.span
      ({Polynomial.X ^ 2, Polynomial.C (p : ZMod (p ^ α)) * Polynomial.X} :
        Set (Polynomial (ZMod (p ^ α))))) = p ^ (α + 1) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩
  let hdiv : p ∣ p ^ α := dvd_pow_self p (Nat.ne_of_gt hα)
  rw [Nat.card_congr (poly2Equiv hdiv).toEquiv, Nat.card_eq_fintype_card, Fintype.card_congr
    (⟨fun q ↦ (q.a, q.b), fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      NF2 (ZMod.castHom hdiv (ZMod p)) ≃ ZMod (p ^ α) × ZMod p),
    Fintype.card_prod, ZMod.card, ZMod.card, pow_succ]

/-- `ℤ_{p^α}[x] / (x², p x)` is a local ring for every prime `p` and `α ≥ 1`. -/
theorem thm7_isLocalRing (p α : ℕ) (hp : p.Prime) (hα : 1 ≤ α) :
    IsLocalRing (Polynomial (ZMod (p ^ α)) ⧸ Ideal.span
      ({Polynomial.X ^ 2, Polynomial.C (p : ZMod (p ^ α)) * Polynomial.X} :
        Set (Polynomial (ZMod (p ^ α))))) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Nontrivial (ZMod (p ^ α)) := ZMod.nontrivial_iff.mpr <| by
    have : 1 < p ^ α := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hα); omega
  let hdiv : p ∣ p ^ α := dvd_pow_self p (Nat.ne_of_gt hα)
  let π := ZMod.castHom hdiv (ZMod p)
  let φ : NF2 π →+* ZMod p :=
    { toFun := fun q ↦ π q.a, map_one' := map_one π, map_mul' := fun x y ↦ map_mul π x.a y.a,
      map_zero' := map_zero π, map_add' := fun x y ↦ map_add π x.a y.a }
  refine isLocalRing_of_equiv_field_nil (poly2Equiv hdiv) φ (fun x hx ↦ ?_) fun a ↦
    ⟨⟨(a.val : ZMod (p ^ α)), 0⟩, by
      change π (a.val : ZMod (p ^ α)) = a; rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hdvd : p ∣ x.a.val := (castHom_eq_zero_iff_dvd hp hdiv x.a).mp hx
  have hx' : π x.a = 0 := hx
  have hpow_ge : ∀ k : ℕ, x ^ (k + 2) = ⟨x.a ^ (k + 2), 0⟩ := fun k ↦ by
    induction k with
    | zero =>
      rw [sq, sq]
      ext
      · rfl
      · simp only [nf2_mul_b]
        rw [hx', zero_mul, add_zero]
    | succ k ih =>
      rw [pow_succ, ih]
      ext
      · simp only [nf2_mul_a]; ring
      · simp only [nf2_mul_b, map_pow]
        rw [hx', zero_pow (Nat.succ_ne_zero (k + 1)), zero_mul, mul_zero, add_zero]
  rcases α with _ | α'
  · omega
  · exact ⟨α' + 2, by
      rw [hpow_ge α', zmod_pow_eq_zero_of_dvd hp (Nat.le_succ (α' + 1)) hdvd]
      ext <;> rfl⟩

private lemma zmod_pow_mul_eq_zero_iff_factorization {p α : ℕ} (hp : p.Prime)
    {a b : ZMod (p ^ α)} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b = 0 ↔ α ≤ a.val.factorization p + b.val.factorization p := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have ha0 : a.val ≠ 0 := (ZMod.val_ne_zero a).mpr ha
  have hb0 : b.val ≠ 0 := (ZMod.val_ne_zero b).mpr hb
  have hab : a * b = ((a.val * b.val : ℕ) : ZMod (p ^ α)) := by push_cast; simp
  rw [hab, ZMod.natCast_eq_zero_iff,
    Nat.Prime.pow_dvd_iff_le_factorization hp (mul_ne_zero ha0 hb0),
    Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply]

private lemma zmod_pow_factorization_lt {p α : ℕ} (hp : p.Prime) {a : ZMod (p ^ α)} (ha : a ≠ 0) :
    a.val.factorization p < α := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have ha0 : a.val ≠ 0 := (ZMod.val_ne_zero a).mpr ha
  by_contra hle; push Not at hle
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) (ZMod.val_lt a)
    ((Nat.Prime.pow_dvd_iff_le_factorization hp ha0).mpr hle)

/-- For every prime `p` and `α ≥ 1`, the Beck zero-divisor graph of `ℤ_{p^α}[x] / (x², p x)`
is a connected threshold graph. -/
theorem thm7_isThresholdGraph (p α : ℕ) (hp : p.Prime) (hα : 1 ≤ α) :
    (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod (p ^ α)) ⧸ Ideal.span
      ({Polynomial.X ^ 2, Polynomial.C (p : ZMod (p ^ α)) * Polynomial.X} :
        Set (Polynomial (ZMod (p ^ α)))))).IsThresholdGraph ∧
    (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod (p ^ α)) ⧸ Ideal.span
      ({Polynomial.X ^ 2, Polynomial.C (p : ZMod (p ^ α)) * Polynomial.X} :
        Set (Polynomial (ZMod (p ^ α)))))).Connected := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩
  let hdiv : p ∣ p ^ α := dvd_pow_self p (Nat.ne_of_gt hα)
  let π := ZMod.castHom hdiv (ZMod p)
  let e := poly2Equiv hdiv
  let w : NF2 π → ℕ := fun z ↦
    if z = 0 then 2 * α + 2 else if z.a = 0 then 2 * α - 1 else 2 * z.a.val.factorization p
  let t : ℕ := 2 * α - 1
  have hmul_zero_of_a : ∀ {u v : NF2 π}, u.a ≠ 0 → v.a ≠ 0 →
      (u * v = 0 ↔ u.a * v.a = 0) := fun {u v} hua hva ↦ by
    refine ⟨fun h ↦ by simpa using congrArg NF2.a h, fun ha ↦ ?_⟩
    have hf1 := zmod_pow_factorization_lt hp hua
    have hf2 := zmod_pow_factorization_lt hp hva
    have hsum := (zmod_pow_mul_eq_zero_iff_factorization hp hua hva).mp ha
    have hd1 : p ∣ u.a.val := by
      simpa using (Nat.Prime.pow_dvd_iff_le_factorization hp ((ZMod.val_ne_zero u.a).mpr hua)).mpr
        (show 1 ≤ u.a.val.factorization p by omega)
    have hd2 : p ∣ v.a.val := by
      simpa using (Nat.Prime.pow_dvd_iff_le_factorization hp ((ZMod.val_ne_zero v.a).mpr hva)).mpr
        (show 1 ≤ v.a.val.factorization p by omega)
    ext <;> simp [π, ha, (castHom_eq_zero_iff_dvd hp hdiv _).mpr hd1,
      (castHom_eq_zero_iff_dvd hp hdiv _).mpr hd2]
  have hcase_a0 : ∀ {u v : NF2 π}, u ≠ 0 → u.a = 0 → v.a ≠ 0 →
      (u * v = 0 ↔ t < w u + w v) := fun {u v} hu hua hva ↦ by
    have hv0 : v ≠ 0 := fun h ↦ hva (by simp [h])
    have hub : u.b ≠ 0 := fun h ↦ hu (by ext <;> simp [hua, h])
    have hmul : u * v = ⟨0, π v.a * u.b⟩ := by ext <;> simp [hua]
    have hpi : π v.a = 0 ↔ 1 ≤ v.a.val.factorization p := by
      rw [castHom_eq_zero_iff_dvd hp hdiv]
      simpa using
        Nat.Prime.pow_dvd_iff_le_factorization hp ((ZMod.val_ne_zero v.a).mpr hva) (k := 1)
    rw [hmul, NF2.ext_iff]
    simp only [nf2_a0, nf2_b0, true_and, mul_eq_zero, or_iff_left hub, hpi]
    have hwu : w u = 2 * α - 1 := by simp [w, hu, hua]
    have hwv : w v = 2 * v.a.val.factorization p := by simp [w, hv0, hva]
    rw [hwu, hwv]; dsimp [t]; omega
  have hwt : SimpleGraph.beckZeroDivisorGraph (NF2 π) = SimpleGraph.weightedThresholdGraph w t := by
    ext u v; rw [SimpleGraph.beckZeroDivisorGraph_adj, SimpleGraph.weightedThresholdGraph_adj]
    refine and_congr_right fun _ ↦ ?_
    by_cases hu : u = 0
    · subst hu
      have h0 : w 0 = 2 * α + 2 := by simp [w]
      simp only [zero_mul, h0, true_iff, t]; omega
    · by_cases hv : v = 0
      · subst hv
        have h0 : w 0 = 2 * α + 2 := by simp [w]
        simp only [mul_zero, h0, true_iff, t]; omega
      · by_cases hua : u.a = 0 <;> by_cases hva : v.a = 0
        · have hmul : u * v = 0 := by ext <;> simp [hua, hva]
          have hwu : w u = 2 * α - 1 := by simp [w, hu, hua]
          have hwv : w v = 2 * α - 1 := by simp [w, hv, hva]
          simp only [hmul, hwu, hwv, true_iff, t]; omega
        · exact hcase_a0 hu hua hva
        · rw [mul_comm u v, add_comm (w u) (w v)]; exact hcase_a0 hv hva hua
        · rw [hmul_zero_of_a hua hva, zmod_pow_mul_eq_zero_iff_factorization hp hua hva]
          have hwu : w u = 2 * u.a.val.factorization p := by simp [w, hu, hua]
          have hwv : w v = 2 * v.a.val.factorization p := by simp [w, hv, hva]
          rw [hwu, hwv]; dsimp [t]; omega
  exact ⟨e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr
      (hwt ▸ SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat w t),
    SimpleGraph.beckZeroDivisorGraph_connected _⟩

/-! ### 3. Theorem 8, Part 1: `ℤ_p[x] / (x^p)` -/

/-- Exact ideal membership for `ℤ_p[x] / (x^p)`: `f ∈ (x^p)` iff `f.coeff i = 0` for `i < p`. -/
theorem thm8_part1_mem_ideal_iff (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) :
    f ∈ Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p))) ↔
      ∀ i : ℕ, i < p → f.coeff i = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ i hi
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hi))]
  · intro h
    refine ⟨∑ i ∈ f.support, Polynomial.C (f.coeff i) * Polynomial.X ^ (i - p), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : p ≤ i := by
      by_contra hlt; exact (Polynomial.mem_support_iff.mp hi) (h i (lt_of_not_ge hlt))
    rw [← mul_assoc, mul_comm (Polynomial.X ^ p), mul_assoc, ← pow_add, Nat.add_sub_of_le hge]

private noncomputable def coeffAtP (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : i < p) :
    (Polynomial (ZMod p) ⧸ Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p)))) →+
      ZMod p :=
  QuotientAddGroup.lift
    (Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p)))).toAddSubgroup
    ((Polynomial.lcoeff (ZMod p) i).toAddMonoidHom) fun f hf ↦
      (thm8_part1_mem_ideal_iff p hp f).mp hf i hi

private lemma coeffAtP_mk (p : ℕ) (hp : p.Prime) {i : ℕ} (hi : i < p) (f : Polynomial (ZMod p)) :
    coeffAtP p hp i hi (Ideal.Quotient.mk _ f) = f.coeff i := rfl

private lemma thm8_part1_eq_zero_iff (p : ℕ) (hp : p.Prime)
    (z : Polynomial (ZMod p) ⧸ Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p)))) :
    z = 0 ↔ ∀ i : Fin p, coeffAtP p hp i.1 i.2 z = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.eq_zero_iff_mem, thm8_part1_mem_ideal_iff p hp f]
  exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩

private noncomputable def thm8Part1Equiv (p : ℕ) (hp : p.Prime) :
    (Polynomial (ZMod p) ⧸ Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p)))) ≃
      (Fin p → ZMod p) where
  toFun z i := coeffAtP p hp i.1 i.2 z
  invFun a := Ideal.Quotient.mk _ (∑ i : Fin p, Polynomial.C (a i) * Polynomial.X ^ i.1)
  left_inv z := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq, thm8_part1_mem_ideal_iff p hp]
    intro j hj
    rw [Polynomial.coeff_sub, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hij)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [coeffAtP_mk]
  right_inv a := by
    ext j; dsimp
    rw [coeffAtP_mk, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j
      (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hij)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp

/-- `ℤ_p[x] / (x^p)` has cardinality `p ^ p` (and is therefore finite). -/
theorem thm8_part1_card (p : ℕ) (hp : p.Prime) :
    Nat.card (Polynomial (ZMod p) ⧸
      Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p)))) = p ^ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr (thm8Part1Equiv p hp), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- `ℤ_p[x] / (x^p)` is a local ring for every prime `p`. -/
theorem thm8_part1_isLocalRing (p : ℕ) (hp : p.Prime) :
    IsLocalRing (Polynomial (ZMod p) ⧸
      Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p)))) := by
  have : Fact p.Prime := ⟨hp⟩
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {Polynomial.X ^ p}
  let R := Polynomial (ZMod p) ⧸ I
  have hker0 : ∀ q ∈ I, Polynomial.evalRingHom (0 : ZMod p) q = 0 := fun _ hq ↦
    mem_span_ker _ (by rintro _ rfl; simp [Polynomial.coe_evalRingHom, hp.ne_zero]) hq
  let coeff0 : R →+* ZMod p := Ideal.Quotient.lift I (Polynomial.evalRingHom 0) hker0
  have : Nontrivial R := ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg coeff0 h
    change coeff0 (Ideal.Quotient.mk I 1) = coeff0 (Ideal.Quotient.mk I 0) at h0
    dsimp [coeff0] at h0; rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at h0
    simp at h0⟩⟩
  refine isLocalRing_of_hom_field_nil coeff0 (fun z hz ↦ ?_) fun a ↦
    ⟨Ideal.Quotient.mk I (Polynomial.C a), by simp [coeff0, Polynomial.coe_evalRingHom]⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  change coeff0 (Ideal.Quotient.mk I f) = 0 at hz
  dsimp [coeff0] at hz; rw [Ideal.Quotient.lift_mk] at hz
  have hf0 : f.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simpa [Polynomial.coe_evalRingHom] using hz
  rcases Polynomial.X_dvd_iff.mpr hf0 with ⟨g, rfl⟩
  refine ⟨p, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_pow]
  exact ⟨g ^ p, rfl⟩

/-- For every prime `p`, the Beck zero-divisor graph of `ℤ_p[x] / (x^p)` is a connected
threshold graph. -/
theorem thm8_part1_isThresholdGraph (p : ℕ) (hp : p.Prime) :
    (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod p) ⧸
      Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p))))).IsThresholdGraph ∧
    (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod p) ⧸
      Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p))))).Connected := by
  have : Fact p.Prime := ⟨hp⟩; classical
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {Polynomial.X ^ p}
  let R := Polynomial (ZMod p) ⧸ I
  have hex : ∀ z : R, z ≠ 0 → ∃ i : ℕ, ∃ hi : i < p, coeffAtP p hp i hi z ≠ 0 := fun z hz ↦ by
    by_contra hno; push Not at hno
    exact hz ((thm8_part1_eq_zero_iff p hp z).mpr fun i ↦ hno i.1 i.2)
  let ord (z : R) : ℕ := if hz : z = 0 then p else Nat.find (hex z hz)
  have hord_lt : ∀ {z : R} (hz : z ≠ 0), ord z < p := fun {z} hz ↦ by
    simp only [ord, hz, ↓reduceDIte]; exact (Nat.find_spec (hex z hz)).1
  have hord_ne : ∀ {z : R} (hz : z ≠ 0),
      coeffAtP p hp (ord z) (hord_lt hz) z ≠ 0 := fun {z} hz ↦ by
    dsimp only [ord]; split_ifs with h
    · exact absurd h hz
    · exact (Nat.find_spec (hex z h)).2
  have hord_zero_of_lt : ∀ {z : R} (hz : z ≠ 0) {k : ℕ} (hk : k < ord z),
      coeffAtP p hp k (hk.trans (hord_lt hz)) z = 0 := fun {z} hz {k} hk ↦ by
    by_contra hne
    exact Nat.find_min (hex z hz) (by simpa [ord, hz] using hk) ⟨hk.trans (hord_lt hz), hne⟩
  have hmul_zero_iff : ∀ {z₁ z₂ : R} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0),
      z₁ * z₂ = 0 ↔ p ≤ ord z₁ + ord z₂ := fun {z₁ z₂} hz₁ hz₂ ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, thm8_part1_mem_ideal_iff p hp]
    set v₁ := ord (Ideal.Quotient.mk I f); set v₂ := ord (Ideal.Quotient.mk I g)
    have hf_lt : ∀ k < v₁, f.coeff k = 0 := fun k hk ↦ hord_zero_of_lt hz₁ hk
    have hg_lt : ∀ k < v₂, g.coeff k = 0 := fun k hk ↦ hord_zero_of_lt hz₂ hk
    have hf_ne : f.coeff v₁ ≠ 0 := hord_ne hz₁
    have hg_ne : g.coeff v₂ ≠ 0 := hord_ne hz₂
    constructor
    · intro h; by_contra hlt; push Not at hlt
      have hc := h (v₁ + v₂) hlt
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (v₁, v₂)] at hc
      · exact mul_ne_zero hf_ne hg_ne hc
      · rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
        rcases (by by_contra hge; push Not at hge; exact hne (Prod.ext (by omega) (by omega)) :
            a < v₁ ∨ b < v₂) with ha | hb
        · rw [hf_lt a ha, zero_mul]
        · rw [hg_lt b hb, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (v₁, v₂)).mpr rfl) hnot
    · intro hge k _; rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rcases (by omega : ab.1 < v₁ ∨ ab.2 < v₂) with ha | hb
      · rw [hf_lt ab.1 ha, zero_mul]
      · rw [hg_lt ab.2 hb, mul_zero]
  let w : R → ℕ := fun z ↦ if z = 0 then p else ord z
  let t : ℕ := p - 1
  have hwt : SimpleGraph.beckZeroDivisorGraph R = SimpleGraph.weightedThresholdGraph w t := by
    ext z₁ z₂; rw [SimpleGraph.beckZeroDivisorGraph_adj, SimpleGraph.weightedThresholdGraph_adj]
    refine and_congr_right fun _ ↦ ?_; have := hp.pos
    by_cases hz₁ : z₁ = 0
    · subst hz₁
      have hw1 : w 0 = p := by simp [w]
      simp only [zero_mul, hw1, true_iff, t]; omega
    · by_cases hz₂ : z₂ = 0
      · subst hz₂
        have hw2 : w 0 = p := by simp [w]
        simp only [mul_zero, hw2, true_iff, t]; omega
      · rw [hmul_zero_iff hz₁ hz₂]
        have hw1 : w z₁ = ord z₁ := by simp [w, hz₁]
        have hw2 : w z₂ = ord z₂ := by simp [w, hz₂]
        rw [hw1, hw2]; dsimp [t]; omega
  exact ⟨hwt ▸ SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat w t,
    SimpleGraph.beckZeroDivisorGraph_connected R⟩

/-! ### 4. Theorem 8, Part 2: `ℤ_p[x, y] / (x³, x y, y²)` -/

@[ext] private structure NFXY (A : Type*) where
  a : A
  b : A
  c : A
  d : A
  deriving DecidableEq

section NFXYInstances
variable {A : Type*}
private instance [Fintype A] : Fintype (NFXY A) := Fintype.ofEquiv (A × A × A × A)
  ⟨fun q ↦ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩, fun q ↦ (q.a, q.b, q.c, q.d),
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance [Zero A] [One A] [NeZero (1 : A)] : Nontrivial (NFXY A) :=
  ⟨⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, fun h ↦ one_ne_zero (congrArg NFXY.a h).symm⟩⟩
private instance [Zero A] : Zero (NFXY A) := ⟨⟨0, 0, 0, 0⟩⟩
private instance [Zero A] [One A] : One (NFXY A) := ⟨⟨1, 0, 0, 0⟩⟩
private instance [Add A] : Add (NFXY A) :=
  ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
private instance [Neg A] : Neg (NFXY A) := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
private instance [Add A] [Mul A] : Mul (NFXY A) :=
  ⟨fun x y ↦ ⟨x.a * y.a, x.a * y.b + y.a * x.b, x.a * y.c + y.a * x.c + x.b * y.b,
    x.a * y.d + y.a * x.d⟩⟩
@[simp] private lemma nfxy_a0 [Zero A] : (0 : NFXY A).a = 0 := rfl
@[simp] private lemma nfxy_b0 [Zero A] : (0 : NFXY A).b = 0 := rfl
@[simp] private lemma nfxy_c0 [Zero A] : (0 : NFXY A).c = 0 := rfl
@[simp] private lemma nfxy_d0 [Zero A] : (0 : NFXY A).d = 0 := rfl
@[simp] private lemma nfxy_a1 [Zero A] [One A] : (1 : NFXY A).a = 1 := rfl
@[simp] private lemma nfxy_b1 [Zero A] [One A] : (1 : NFXY A).b = 0 := rfl
@[simp] private lemma nfxy_c1 [Zero A] [One A] : (1 : NFXY A).c = 0 := rfl
@[simp] private lemma nfxy_d1 [Zero A] [One A] : (1 : NFXY A).d = 0 := rfl
@[simp] private lemma nfxy_add_a [Add A] (x y : NFXY A) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma nfxy_add_b [Add A] (x y : NFXY A) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma nfxy_add_c [Add A] (x y : NFXY A) : (x + y).c = x.c + y.c := rfl
@[simp] private lemma nfxy_add_d [Add A] (x y : NFXY A) : (x + y).d = x.d + y.d := rfl
@[simp] private lemma nfxy_neg_a [Neg A] (x : NFXY A) : (-x).a = -x.a := rfl
@[simp] private lemma nfxy_neg_b [Neg A] (x : NFXY A) : (-x).b = -x.b := rfl
@[simp] private lemma nfxy_neg_c [Neg A] (x : NFXY A) : (-x).c = -x.c := rfl
@[simp] private lemma nfxy_neg_d [Neg A] (x : NFXY A) : (-x).d = -x.d := rfl
@[simp] private lemma nfxy_mul_a [Add A] [Mul A] (x y : NFXY A) : (x * y).a = x.a * y.a := rfl
@[simp] private lemma nfxy_mul_b [Add A] [Mul A] (x y : NFXY A) :
    (x * y).b = x.a * y.b + y.a * x.b := rfl
@[simp] private lemma nfxy_mul_c [Add A] [Mul A] (x y : NFXY A) :
    (x * y).c = x.a * y.c + y.a * x.c + x.b * y.b := rfl
@[simp] private lemma nfxy_mul_d [Add A] [Mul A] (x y : NFXY A) :
    (x * y).d = x.a * y.d + y.a * x.d := rfl
private instance [CommRing A] : CommRing (NFXY A) := CommRing.ofMinimalAxioms
  (fun x y z ↦ by ext <;> simp <;> ring) (fun x ↦ by ext <;> simp)
  (fun x ↦ by ext <;> exact neg_add_cancel _)
  (fun x y z ↦ by ext <;> simp <;> ring) (fun x y ↦ by ext <;> simp <;> ring)
  (fun x ↦ by ext <;> simp) (fun x y z ↦ by ext <;> simp <;> ring)
private def nfxyC [CommRing A] : A →+* NFXY A :=
  { toFun := fun r ↦ ⟨r, 0, 0, 0⟩, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by ext <;> simp, map_add' := fun _ _ ↦ by ext <;> simp }
end NFXYInstances

private noncomputable def thm8Part2Equiv (p : ℕ) (hp : p.Prime) :
    (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span
      ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) (ZMod p)))) ≃+* NFXY (ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Set (MvPolynomial (Fin 2) (ZMod p)) :=
    {MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp MvPolynomial.C
  let x₀ := mk (MvPolynomial.X 0); let x₁ := mk (MvPolynomial.X 1)
  have hx0 : x₀ ^ 3 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  have hx01 : x₀ * x₁ = 0 := by rw [← map_mul]; exact mk_eq_zero_of_mem (by simp [S])
  have hx1 : x₁ ^ 2 = 0 := by rw [← map_pow]; exact mk_eq_zero_of_mem (by simp [S])
  let ψ : NFXY (ZMod p) →+* MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span S :=
    { toFun := fun q ↦ c q.a + c q.b * x₀ + c q.c * x₀ ^ 2 + c q.d * x₁
      map_one' := by simp [c]
      map_zero' := by simp [c]
      map_add' := fun x y ↦ by
        simp only [nfxy_add_a, nfxy_add_b, nfxy_add_c, nfxy_add_d, map_add]; ring
      map_mul' := fun x y ↦ by
        simp only [nfxy_mul_a, nfxy_mul_b, nfxy_mul_c, nfxy_mul_d, map_add, map_mul]
        linear_combination -(c x.b * c y.c + c x.c * c y.b + c x.c * c y.c * x₀) * hx0 -
          (c x.b * c y.d + c x.d * c y.b + (c x.c * c y.d + c x.d * c y.c) * x₀) * hx01 -
          c x.d * c y.d * hx1 }
  refine mvQuotEquiv S nfxyC ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ ?_ ψ
    (fun r ↦ by simp [ψ, nfxyC, c, mk]) (by simp [ψ, c, mk, x₀]) (by simp [ψ, c, mk, x₁])
    fun q ↦ by
      dsimp [ψ]
      simp only [c, mk, x₀, x₁, map_add, map_mul, map_pow, Ideal.Quotient.lift_mk,
        RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      ext <;> simp [nfxyC, sq]
  rintro q (rfl | rfl | rfl) <;>
    simp only [map_pow, map_mul, MvPolynomial.eval₂Hom_X', ite_true, ite_false, Fin.isValue,
      one_ne_zero] <;>
    ext <;> simp [pow_succ]

private lemma thm8_part2_eval₂_eq {A : Type*} [CommRing A] (f : MvPolynomial (Fin 2) A) :
    MvPolynomial.eval₂Hom (nfxyC : A →+* NFXY A)
      (fun i : Fin 2 ↦ if i = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 0, 1⟩) f =
      ⟨f.coeff 0, f.coeff (Finsupp.single 0 1), f.coeff (Finsupp.single 0 2),
        f.coeff (Finsupp.single 1 1)⟩ := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h01 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := by simp
    have h02 : (Finsupp.single (0 : Fin 2) 2) ≠ 0 := by simp
    have h11 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := by simp
    ext <;> simp [nfxyC, MvPolynomial.coeff_C, h01.symm, h02.symm, h11.symm]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ext <;> simp [AddMonoidAlgebra.coeff_add]
  | mul_X q i hq =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · simp only [map_mul, MvPolynomial.eval₂Hom_X', hq, ↓reduceIte]
      have h1 : Finsupp.single (0 : Fin 2) 1 = 0 + Finsupp.single 0 1 := (zero_add _).symm
      have h2 : Finsupp.single (0 : Fin 2) 2 = Finsupp.single 0 1 + Finsupp.single 0 1 := by
        rw [← Finsupp.single_add]
      ext
      · simp [MvPolynomial.coeff_mul_X']
      · rw [h1, MvPolynomial.coeff_mul_X]; simp
      · rw [h2, MvPolynomial.coeff_mul_X]; simp
      · simp [MvPolynomial.coeff_mul_X']
    · have hite : (if (1 : Fin 2) = 0 then (⟨0, 1, 0, 0⟩ : NFXY A) else ⟨0, 0, 0, 1⟩) =
          ⟨0, 0, 0, 1⟩ := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      simp only [map_mul, MvPolynomial.eval₂Hom_X', hq, hite]
      have h1 : Finsupp.single (1 : Fin 2) 1 = 0 + Finsupp.single 1 1 := (zero_add _).symm
      ext
      · simp [MvPolynomial.coeff_mul_X']
      · simp [MvPolynomial.coeff_mul_X']
      · simp [MvPolynomial.coeff_mul_X']
      · rw [h1, MvPolynomial.coeff_mul_X]; simp

/-- Exact ideal membership for `ℤ_p[x, y] / (x³, x y, y²)`. -/
theorem thm8_part2_mem_ideal_iff (p : ℕ) (hp : p.Prime) (f : MvPolynomial (Fin 2) (ZMod p)) :
    f ∈ Ideal.span ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) (ZMod p))) ↔
      f.coeff 0 = 0 ∧ f.coeff (Finsupp.single 0 1) = 0 ∧ f.coeff (Finsupp.single 0 2) = 0 ∧
        f.coeff (Finsupp.single 1 1) = 0 := by
  let e := thm8Part2Equiv p hp
  have he : e (Ideal.Quotient.mk _ f) =
      ⟨f.coeff 0, f.coeff (Finsupp.single 0 1), f.coeff (Finsupp.single 0 2),
        f.coeff (Finsupp.single 1 1)⟩ := thm8_part2_eval₂_eq f
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff e e.injective, he, NFXY.ext_iff]
  simp only [nfxy_a0, nfxy_b0, nfxy_c0, nfxy_d0]

/-- `ℤ_p[x, y] / (x³, x y, y²)` has cardinality `p ^ 4` (and is therefore finite). -/
theorem thm8_part2_card (p : ℕ) (hp : p.Prime) :
    Nat.card (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span
      ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) (ZMod p)))) = p ^ 4 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr (thm8Part2Equiv p hp).toEquiv, Nat.card_eq_fintype_card, Fintype.card_congr
    (⟨fun q ↦ (q.a, q.b, q.c, q.d), fun q ↦ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : NFXY (ZMod p) ≃ ZMod p × ZMod p × ZMod p × ZMod p)]
  simp only [Fintype.card_prod, ZMod.card]; ring

/-- `ℤ_p[x, y] / (x³, x y, y²)` is a local ring for every prime `p`. -/
theorem thm8_part2_isLocalRing (p : ℕ) (hp : p.Prime) :
    IsLocalRing (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span
      ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) (ZMod p)))) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : NFXY (ZMod p) →+* ZMod p :=
    { toFun := NFXY.a, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact isLocalRing_of_equiv_field_nil (thm8Part2Equiv p hp) φ
    (fun x hx ↦ ⟨3, by ext <;> simp [pow_succ, show x.a = 0 from hx]⟩)
    (fun a ↦ ⟨⟨a, 0, 0, 0⟩, rfl⟩)

/-- For every prime `p`, the Beck zero-divisor graph of `ℤ_p[x, y] / (x³, x y, y²)` is a
connected threshold graph. -/
theorem thm8_part2_isThresholdGraph (p : ℕ) (hp : p.Prime) :
    (SimpleGraph.beckZeroDivisorGraph (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span
      ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) (ZMod p))))).IsThresholdGraph ∧
    (SimpleGraph.beckZeroDivisorGraph (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span
      ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) (ZMod p))))).Connected := by
  have : Fact p.Prime := ⟨hp⟩; classical
  let e := thm8Part2Equiv p hp
  have hth : (SimpleGraph.beckZeroDivisorGraph (NFXY (ZMod p))).IsThresholdGraph :=
    fourStratumThreshold (fun z : NFXY (ZMod p) ↦ z.a ≠ 0) (fun z ↦ z.b ≠ 0)
      (fun {x y} hx hy hnx hmul ↦ by
        have hxa : x.a = 0 := not_not.mp hnx
        have hb : x.b = 0 :=
          (mul_eq_zero.mp (by simpa [hxa, mul_comm] using congrArg NFXY.b hmul)).resolve_left hy
        have hc : x.c = 0 :=
          (mul_eq_zero.mp (by simpa [hxa, hb, mul_comm] using congrArg NFXY.c hmul)).resolve_left hy
        have hd : x.d = 0 :=
          (mul_eq_zero.mp (by simpa [hxa, hb, mul_comm] using congrArg NFXY.d hmul)).resolve_left hy
        exact hx (by ext <;> simp [hxa, hb, hc, hd]))
      (fun hx hy hmul ↦ mul_ne_zero hx hy (by simpa using congrArg NFXY.a hmul))
      (fun {x y} _ _ hnx hny ↦ by
        have hxa : x.a = 0 := not_not.mp hnx; have hya : y.a = 0 := not_not.mp hny
        have hm : x * y = ⟨0, 0, x.b * y.b, 0⟩ := by ext <;> simp [hxa, hya]
        rw [hm, NFXY.ext_iff]; simp)
  exact ⟨e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr hth,
    SimpleGraph.beckZeroDivisorGraph_connected _⟩

/-! ### 5. Theorem 8, Part 3: `ℤ_{p²}[x] / (p x, x² - p)` -/

private lemma dvd_sq (p : ℕ) : p ∣ p ^ 2 := dvd_pow_self p (by decide : 2 ≠ 0)

@[ext] private structure NFP2 (p : ℕ) where
  a : ZMod (p ^ 2)
  b : ZMod p
  deriving DecidableEq

section NFP2Instances
private def muP2 {p : ℕ} (u : ZMod p) : ZMod (p ^ 2) :=
  (u.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))

@[simp] private lemma muP2_zero (p : ℕ) : muP2 (0 : ZMod p) = 0 := by simp [muP2]

private lemma p_mul_p_eq_zero {p : ℕ} : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [show (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) by
    push_cast; ring, ZMod.natCast_self]

private lemma muP2_add {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    muP2 (u + v) = muP2 u + muP2 v := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  simpa [muP2] using add_val_mul (p_mul_p_eq_zero (p := p)) u v

private lemma muP2_mul_left {p : ℕ} [Fact p.Prime] (a : ZMod (p ^ 2)) (u : ZMod p) :
    a * muP2 u = muP2 (ZMod.castHom (dvd_sq p) (ZMod p) a * u) := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnx : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := p_mul_p_eq_zero
  dsimp [muP2]
  rw [mul_val_mul hnx]
  change a * ((u.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
    ((ZMod.castHom (dvd_sq p) (ZMod p) a).val : ZMod (p ^ 2)) *
      ((u.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
  rw [cast_val_mul_mul (dvd_sq p) hnx a, ← mul_assoc, ZMod.natCast_zmod_val, mul_assoc]

private lemma muP2_mul_right {p : ℕ} [Fact p.Prime] (u : ZMod p) (a : ZMod (p ^ 2)) :
    muP2 u * a = muP2 (u * ZMod.castHom (dvd_sq p) (ZMod p) a) := by
  rw [mul_comm, muP2_mul_left, mul_comm]

private lemma cast_muP2 {p : ℕ} (u : ZMod p) :
    ZMod.castHom (dvd_sq p) (ZMod p) (muP2 u) = 0 := by
  simp [muP2]

private lemma muP2_eq_zero_iff {p : ℕ} [Fact p.Prime] (u : ZMod p) : muP2 u = 0 ↔ u = 0 := by
  have hp : p.Prime := Fact.out
  have heq : muP2 u = ((u.val * p : ℕ) : ZMod (p ^ 2)) := by simp [muP2]
  rw [heq, ZMod.natCast_eq_zero_iff, sq, Nat.mul_dvd_mul_iff_right hp.pos]
  exact ⟨fun h ↦ (ZMod.val_eq_zero u).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt u)),
    by rintro rfl; simp⟩

private instance (p : ℕ) [Fact p.Prime] : Fintype (NFP2 p) :=
  have hp : p.Prime := Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  Fintype.ofEquiv (ZMod (p ^ 2) × ZMod p)
    ⟨fun q ↦ ⟨q.1, q.2⟩, fun q ↦ (q.a, q.b), fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance (p : ℕ) [Fact p.Prime] : Nontrivial (NFP2 p) := by
  have hp : p.Prime := Fact.out
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr <| by
    have : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide); omega
  exact ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ zero_ne_one (congrArg NFP2.a h)⟩⟩
private instance (p : ℕ) : Zero (NFP2 p) := ⟨⟨0, 0⟩⟩
private instance (p : ℕ) : One (NFP2 p) := ⟨⟨1, 0⟩⟩
private instance (p : ℕ) : Add (NFP2 p) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
private instance (p : ℕ) : Neg (NFP2 p) := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
private instance (p : ℕ) : Mul (NFP2 p) :=
  ⟨fun x y ↦ ⟨x.a * y.a + muP2 (x.b * y.b),
    ZMod.castHom (dvd_sq p) (ZMod p) x.a * y.b +
    ZMod.castHom (dvd_sq p) (ZMod p) y.a * x.b⟩⟩
@[simp] private lemma nfp2_a0 (p : ℕ) : (0 : NFP2 p).a = 0 := rfl
@[simp] private lemma nfp2_b0 (p : ℕ) : (0 : NFP2 p).b = 0 := rfl
@[simp] private lemma nfp2_a1 (p : ℕ) : (1 : NFP2 p).a = 1 := rfl
@[simp] private lemma nfp2_b1 (p : ℕ) : (1 : NFP2 p).b = 0 := rfl
@[simp] private lemma nfp2_add_a {p : ℕ} (x y : NFP2 p) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma nfp2_add_b {p : ℕ} (x y : NFP2 p) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma nfp2_neg_a {p : ℕ} (x : NFP2 p) : (-x).a = -x.a := rfl
@[simp] private lemma nfp2_neg_b {p : ℕ} (x : NFP2 p) : (-x).b = -x.b := rfl
@[simp] private lemma nfp2_mul_a {p : ℕ} (x y : NFP2 p) :
    (x * y).a = x.a * y.a + muP2 (x.b * y.b) := rfl
@[simp] private lemma nfp2_mul_b {p : ℕ} (x y : NFP2 p) :
    (x * y).b = ZMod.castHom (dvd_sq p) (ZMod p) x.a * y.b +
      ZMod.castHom (dvd_sq p) (ZMod p) y.a * x.b := rfl
private instance (p : ℕ) [Fact p.Prime] : CommRing (NFP2 p) := CommRing.ofMinimalAxioms
  (fun x y z ↦ by ext <;> simp <;> ring)
  (fun x ↦ by ext <;> simp)
  (fun x ↦ by ext <;> exact neg_add_cancel _)
  (fun x y z ↦ by
    ext
    · simp only [nfp2_mul_a, nfp2_mul_b]
      rw [add_mul, mul_add, muP2_mul_right, muP2_mul_left, mul_assoc, add_assoc, add_assoc,
        ← muP2_add, ← muP2_add]
      congr 2; ring
    · simp only [nfp2_mul_a, nfp2_mul_b, map_add, map_mul, cast_muP2, add_zero]; ring)
  (fun x y ↦ by
    ext
    · rw [nfp2_mul_a, nfp2_mul_a, mul_comm x.a y.a, mul_comm x.b y.b]
    · simp only [nfp2_mul_b]; ring)
  (fun x ↦ by ext <;> simp)
  (fun x y z ↦ by
    ext
    · simp only [nfp2_mul_a, nfp2_add_a, nfp2_add_b]; rw [mul_add, mul_add, muP2_add]; ring
    · simp only [nfp2_mul_b, nfp2_add_a, nfp2_add_b, map_add]; ring)
private def nfp2C (p : ℕ) [Fact p.Prime] : ZMod (p ^ 2) →+* NFP2 p :=
  { toFun := fun r ↦ ⟨r, 0⟩, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by ext <;> simp
    map_add' := fun _ _ ↦ by ext <;> simp }
end NFP2Instances

private noncomputable def thm8Part3Equiv (p : ℕ) [Fact p.Prime] :
    (Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span
      ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
        Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} :
        Set (Polynomial (ZMod (p ^ 2))))) ≃+* NFP2 p := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let S : Set (Polynomial (ZMod (p ^ 2))) :=
    {Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
     Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))}
  let mk := Ideal.Quotient.mk (Ideal.span S); let c := mk.comp Polynomial.C
  let R := Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span S
  have hpx : (p : R) * mk Polynomial.X = 0 := by
    rw [← map_natCast mk, ← map_natCast Polynomial.C, ← map_mul]
    exact mk_eq_zero_of_mem (by simp [S])
  have hx2 : mk Polynomial.X * mk Polynomial.X = (p : R) := sub_eq_zero.mp (by
    rw [← sq, ← map_natCast mk, ← map_natCast Polynomial.C, ← map_pow, ← map_sub]
    exact mk_eq_zero_of_mem (by simp [S]))
  have hcp : c (p : ZMod (p ^ 2)) = (p : R) := by simp [c]
  let ψ : NFP2 p →+* R :=
    { toFun := fun q ↦ c q.a + c (q.b.val : ZMod (p ^ 2)) * mk Polynomial.X
      map_one' := by simp [c]
      map_zero' := by simp [c]
      map_add' := fun x y ↦ by
        simp only [nfp2_add_a, nfp2_add_b, map_add, map_natCast, add_val_mul hpx]; ring
      map_mul' := fun x y ↦ by
        simp only [nfp2_mul_a, nfp2_mul_b, map_add, map_natCast, add_val_mul hpx, mul_val_mul hpx,
          cast_val_mul_mul (dvd_sq p) hpx]
        have hcx : ∀ r : ZMod (p ^ 2), c r = (r.val : R) := fun r ↦ by
          conv_lhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
        have hpp : (p : R) * (p : R) = 0 := by
          calc (p : R) * (p : R) = c ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by simp [hcp]
            _ = 0 := by rw [p_mul_p_eq_zero, map_zero]
        have hmu : c (muP2 (x.b * y.b)) = ((x.b * y.b).val : R) * (p : R) := by
          dsimp [muP2]; rw [map_mul, map_natCast, hcp]
        rw [hmu, mul_val_mul hpp, map_mul, hcx x.a, hcx y.a]
        linear_combination -(x.b.val : R) * (y.b.val : R) * hx2 }
  refine polyQuotEquiv S (nfp2C p) ⟨0, 1⟩ ?_ ψ (fun r ↦ by simp [ψ, nfp2C, c, mk])
    (by dsimp [ψ]; rw [ZMod.val_one p]; simp [c, mk]) fun q ↦ by
      dsimp [ψ]
      simp only [c, mk, map_add, map_mul, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        eval₂RingHom_C', eval₂RingHom_X']
      ext <;> simp [nfp2C]
  rintro q (rfl | rfl)
  · rw [map_mul, eval₂RingHom_C', eval₂RingHom_X',
      show nfp2C p (p : ZMod (p ^ 2)) = ⟨(p : ZMod (p ^ 2)), 0⟩ from rfl]
    ext <;> simp [ZMod.castHom_apply]
  · rw [map_sub, map_pow, eval₂RingHom_C', eval₂RingHom_X', sq,
      show nfp2C p (p : ZMod (p ^ 2)) = ⟨(p : ZMod (p ^ 2)), 0⟩ from rfl, sub_eq_zero]
    ext
    · simp [muP2, ZMod.val_one p]
    · simp

private lemma thm8_part3_eval₂_eq {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod (p ^ 2))) :
    Polynomial.eval₂RingHom (nfp2C p) ⟨0, 1⟩ f =
      ⟨f.coeff 0 + (p : ZMod (p ^ 2)) * f.coeff 2,
        ZMod.castHom (dvd_sq p) (ZMod p) (f.coeff 1)⟩ := by
  have hp : p.Prime := Fact.out; have : Fact (1 < p) := ⟨hp.one_lt⟩
  have ht2 : (⟨0, 1⟩ : NFP2 p) ^ 2 = ⟨(p : ZMod (p ^ 2)), 0⟩ := by
    ext <;> simp [sq, muP2, ZMod.val_one p]
  have ht3 : (⟨0, 1⟩ : NFP2 p) ^ 3 = 0 := by
    rw [pow_succ, ht2]; ext <;> simp [ZMod.castHom_apply]
  induction f using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, Polynomial.coeff_add, hq, hr]; ext
    · simp; ring
    · simp
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eval₂RingHom_C', eval₂RingHom_X']
    rcases k with _ | _ | _ | k
    · ext <;> simp [nfp2C]
    · ext <;> simp [nfp2C]
    · rw [ht2]; ext
      · simp [nfp2C, mul_comm a (p : ZMod (p ^ 2))]
      · simp [nfp2C]
    · have h3 : (⟨0, 1⟩ : NFP2 p) ^ (k + 1 + 1 + 1) =
          (⟨0, 1⟩ : NFP2 p) ^ k * (⟨0, 1⟩ ^ 3) := by ring
      rw [h3, ht3, mul_zero]; ext <;> simp

/-- Exact ideal membership for `ℤ_{p²}[x] / (p x, x² - p)`:
`f ∈ (p x, x² - p)` iff `f.coeff 0 + p * f.coeff 2 = 0` in `ZMod (p ^ 2)` and `p ∣ (f.coeff 1).val`.
-/
theorem thm8_part3_mem_ideal_iff (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod (p ^ 2))) :
    f ∈ Ideal.span ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
        Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} : Set (Polynomial (ZMod (p ^ 2)))) ↔
      f.coeff 0 + (p : ZMod (p ^ 2)) * f.coeff 2 = 0 ∧ p ∣ (f.coeff 1).val := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let e := thm8Part3Equiv p
  have he : e (Ideal.Quotient.mk _ f) =
      ⟨f.coeff 0 + (p : ZMod (p ^ 2)) * f.coeff 2,
        ZMod.castHom (dvd_sq p) (ZMod p) (f.coeff 1)⟩ :=
    thm8_part3_eval₂_eq f
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff e e.injective, he, NFP2.ext_iff]
  simp only [nfp2_a0, nfp2_b0, castHom_eq_zero_iff_dvd hp (dvd_sq p)]

/-- `ℤ_{p²}[x] / (p x, x² - p)` has cardinality `p ^ 3` (and is therefore finite). -/
theorem thm8_part3_card (p : ℕ) (hp : p.Prime) :
    Nat.card (Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span
      ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
        Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} :
        Set (Polynomial (ZMod (p ^ 2))))) = p ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [Nat.card_congr (thm8Part3Equiv p).toEquiv, Nat.card_eq_fintype_card, Fintype.card_congr
    (⟨fun q ↦ (q.a, q.b), fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      NFP2 p ≃ ZMod (p ^ 2) × ZMod p), Fintype.card_prod, ZMod.card, ZMod.card]; ring

/-- `ℤ_{p²}[x] / (p x, x² - p)` is a local ring for every prime `p`. -/
theorem thm8_part3_isLocalRing (p : ℕ) (hp : p.Prime) :
    IsLocalRing (Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span
      ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
        Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} :
        Set (Polynomial (ZMod (p ^ 2))))) := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let π := ZMod.castHom (dvd_sq p) (ZMod p)
  let φ : NFP2 p →+* ZMod p :=
    { toFun := fun x ↦ π x.a, map_one' := map_one π,
      map_mul' := fun x y ↦ by
        dsimp
        rw [map_add, map_mul, cast_muP2, add_zero]
      map_zero' := map_zero π, map_add' := fun x y ↦ by simp [π, map_add] }
  refine isLocalRing_of_equiv_field_nil (thm8Part3Equiv p) φ (fun x hxa ↦ ?_) fun a ↦
    ⟨⟨(a.val : ZMod (p ^ 2)), 0⟩, by
      change π (a.val : ZMod (p ^ 2)) = a; rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hdvd : p ∣ x.a.val :=
    (castHom_eq_zero_iff_dvd hp (dvd_sq p) x.a).mp hxa
  have ha2 : x.a * x.a = 0 := by simpa [sq] using zmod_pow_eq_zero_of_dvd hp le_rfl hdvd
  have hxa' : ZMod.castHom (dvd_sq p) (ZMod p) x.a = 0 := hxa
  have hx2 : x ^ 2 = ⟨muP2 (x.b * x.b), 0⟩ := by
    rw [sq]; ext
    · simp [ha2]
    · simp only [nfp2_mul_b]; rw [hxa', zero_mul, add_zero]
  refine ⟨3, ?_⟩
  rw [pow_succ, hx2]; ext
  · dsimp
    rw [zero_mul, muP2_zero, add_zero, muP2_mul_right, hxa', mul_zero, muP2_zero]
  · simp only [nfp2_mul_b, nfp2_b0]
    rw [cast_muP2, zero_mul, mul_zero, add_zero]

/-- For every prime `p`, the Beck zero-divisor graph of `ℤ_{p²}[x] / (p x, x² - p)` is a
connected threshold graph. -/
theorem thm8_part3_isThresholdGraph (p : ℕ) (hp : p.Prime) :
    (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span
      ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
        Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} :
        Set (Polynomial (ZMod (p ^ 2)))))).IsThresholdGraph ∧
    (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span
      ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
        Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} :
        Set (Polynomial (ZMod (p ^ 2)))))).Connected := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩; classical
  let e := thm8Part3Equiv p
  let π := ZMod.castHom (dvd_sq p) (ZMod p)
  have hth : (SimpleGraph.beckZeroDivisorGraph (NFP2 p)).IsThresholdGraph :=
    fourStratumThreshold (fun z : NFP2 p ↦ π z.a ≠ 0) (fun z ↦ z.b ≠ 0)
      (fun {x y} hx hy hnx hmul ↦ by
        have hxa : π x.a = 0 := not_not.mp hnx
        by_cases hxb : x.b = 0
        · have hxa_ne : x.a ≠ 0 := fun h0 ↦ hx (by ext <;> simp [h0, hxb])
          have hu := isUnit_zmod_pow_of_not_dvd hp y.a
            (mt (castHom_eq_zero_iff_dvd hp (dvd_sq p) y.a).mpr hy)
          have ha : x.a * y.a = 0 := by
            simpa [hxb] using congrArg NFP2.a hmul
          exact hxa_ne (hu.mul_left_eq_zero.mp ha)
        · exact mul_ne_zero hy hxb (by simpa [π, hxa] using congrArg NFP2.b hmul))
      (fun hx hy hmul ↦ by
        have hpi := congrArg π (congrArg NFP2.a hmul)
        rw [nfp2_mul_a, map_add, map_mul, cast_muP2, add_zero, nfp2_a0, map_zero] at hpi
        exact mul_ne_zero hx hy hpi)
      (fun {x y} _ _ hnx hny ↦ by
        have ha1 : ZMod.castHom (dvd_sq p) (ZMod p) x.a = 0 := not_not.mp hnx
        have ha2 : ZMod.castHom (dvd_sq p) (ZMod p) y.a = 0 := not_not.mp hny
        have hd1 := (castHom_eq_zero_iff_dvd hp (dvd_sq p) x.a).mp ha1
        have hd2 := (castHom_eq_zero_iff_dvd hp (dvd_sq p) y.a).mp ha2
        have ha_mul : x.a * y.a = 0 := by
          have heq : x.a * y.a = ((x.a.val * y.a.val : ℕ) : ZMod (p ^ 2)) := by push_cast; simp
          rw [heq, ZMod.natCast_eq_zero_iff]
          simpa only [← sq] using Nat.mul_dvd_mul hd1 hd2
        have hm : x * y = ⟨muP2 (x.b * y.b), 0⟩ := by
          ext
          · simp [ha_mul]
          · simp only [nfp2_mul_b]; rw [ha1, ha2]; simp
        rw [hm, NFP2.ext_iff]; simp [muP2_eq_zero_iff])
  exact ⟨e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr hth,
    SimpleGraph.beckZeroDivisorGraph_connected _⟩

/-- Combined connected-threshold statement for `ℤ_p[x] / (x^p)`, `ℤ_p[x, y] / (x³, x y, y²)`,
and `ℤ_{p²}[x] / (p x, x² - p)`. -/
theorem thm8_isThresholdGraph (p : ℕ) (hp : p.Prime) :
    ((SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p))))).IsThresholdGraph ∧
      (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ p} : Set (Polynomial (ZMod p))))).Connected) ∧
    ((SimpleGraph.beckZeroDivisorGraph (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span
        ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
          Set (MvPolynomial (Fin 2) (ZMod p))))).IsThresholdGraph ∧
      (SimpleGraph.beckZeroDivisorGraph (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span
        ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
          Set (MvPolynomial (Fin 2) (ZMod p))))).Connected) ∧
    ((SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span
        ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
          Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} :
          Set (Polynomial (ZMod (p ^ 2)))))).IsThresholdGraph ∧
      (SimpleGraph.beckZeroDivisorGraph (Polynomial (ZMod (p ^ 2)) ⧸ Ideal.span
        ({Polynomial.C (p : ZMod (p ^ 2)) * Polynomial.X,
          Polynomial.X ^ 2 - Polynomial.C (p : ZMod (p ^ 2))} :
          Set (Polynomial (ZMod (p ^ 2)))))).Connected) :=
  ⟨thm8_part1_isThresholdGraph p hp, thm8_part2_isThresholdGraph p hp,
    thm8_part3_isThresholdGraph p hp⟩

/-! ### 6. Corollary 9: `ℤ_{p^α}` -/

/-- `ℤ_{p^α}` is a finite local ring for every prime `p` and `α ≥ 1`. -/
theorem cor9_zmod_prime_pow_isLocalRing (p α : ℕ) (hp : p.Prime) (hα : 1 ≤ α) :
    IsLocalRing (ZMod (p ^ α)) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod (p ^ α)) := ZMod.nontrivial_iff.mpr <| by
    have : 1 < p ^ α := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hα); omega
  let π := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hα)) (ZMod p)
  refine isLocalRing_of_hom_field_nil π (fun a ha ↦ ⟨α, zmod_pow_eq_zero_of_dvd hp le_rfl
    ((castHom_eq_zero_iff_dvd hp (dvd_pow_self p (Nat.ne_of_gt hα)) a).mp ha)⟩) fun b ↦
    ⟨(b.val : ZMod (p ^ α)), by
      change π (b.val : ZMod (p ^ α)) = b; rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- For every prime `p` and `α ≥ 1`, the Beck zero-divisor graph of `ℤ_{p^α}` is a connected
threshold graph, deduced via the canonical embedding into `ℤ_{p^α}[x] / (x², p x)`. -/
theorem cor9_zmod_prime_pow_isThresholdGraph (p α : ℕ) (hp : p.Prime) (hα : 1 ≤ α) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).IsThresholdGraph ∧
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).Connected := by
  let I : Ideal (Polynomial (ZMod (p ^ α))) :=
    Ideal.span {Polynomial.X ^ 2, Polynomial.C (p : ZMod (p ^ α)) * Polynomial.X}
  let ι : ZMod (p ^ α) →+* Polynomial (ZMod (p ^ α)) ⧸ I :=
    (Ideal.Quotient.mk I).comp Polynomial.C
  have hker0 : ∀ q ∈ I, Polynomial.evalRingHom (0 : ZMod (p ^ α)) q = 0 := fun _ hq ↦
    mem_span_ker _ (by rintro _ (rfl | rfl) <;> simp [Polynomial.coe_evalRingHom]) hq
  let coeff0 : (Polynomial (ZMod (p ^ α)) ⧸ I) →+* ZMod (p ^ α) :=
    Ideal.Quotient.lift I (Polynomial.evalRingHom 0) hker0
  have hinj : Function.Injective ι := fun a b hab ↦ by
    have h0 := congrArg coeff0 hab
    simpa [ι, coeff0, Polynomial.coe_evalRingHom] using h0
  exact ⟨(RingHom.beckZeroDivisorGraphEmbedding hinj).isThresholdGraph
      (thm7_isThresholdGraph p α hp hα).1,
    SimpleGraph.beckZeroDivisorGraph_connected (ZMod (p ^ α))⟩

end Papers.arxiv_2203_14217
