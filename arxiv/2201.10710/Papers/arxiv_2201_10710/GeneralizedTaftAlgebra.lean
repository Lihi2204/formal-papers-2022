module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Algebra.HopfAlgebra.KillingForm
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Taft Algebras and Their Killing Radicals

Formalization of Example 5.7 of Wang, Liu, and Li (`arXiv:2201.10710v1`, Section 5, `main.tex`
lines 712–723): the $nd$-dimensional generalized Taft Hopf algebra $H_{n, d}$ (`GenTaft k n d q`),
its universal algebra property, bialgebra and Hopf algebra structures, adjoint trace formula on
monomials $g^a h^b$, two-sided Killing radical $\langle g^d - 1, h \rangle$ of dimension
$(n - 1)d$ whenever $nd \neq 0$ in $k$, and non-Taft witness $H_{4, 2}(\mathbb{Q}, -1)$.

## Source correspondence
- `main.tex` (`arXiv:2201.10710v1`): lines 712–723 (Example 5.7).
-/

public section
open scoped TensorProduct
namespace Papers.arxiv_2201_10710
open Coalgebra HopfAlgebra

/-- The generalized Taft algebra $H_{n, d}$ over $k$ with parameter $q \in k$, realized on its
canonical $n d$-dimensional coordinate space `ZMod n × Fin d → k`. -/
@[ext] structure GenTaft (k : Type*) (n d : ℕ) (q : k) where
  /-- Coordinate of the basis monomial $g^i h^j$ at `(i, j) : ZMod n × Fin d`. -/
  coeff : ZMod n × Fin d → k

namespace GenTaft
section ModuleStructure
variable {k : Type*} [CommRing k] {n d : ℕ} {q : k}

/-- Coordinate equivalence `GenTaft k n d q ≃ (ZMod n × Fin d → k)`. -/
@[expose] def coeffEquiv : GenTaft k n d q ≃ (ZMod n × Fin d → k) :=
  ⟨coeff, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Additive group structure on `GenTaft k n d q`. -/
instance instAddCommGroup : AddCommGroup (GenTaft k n d q) := coeffEquiv.addCommGroup
/-- $k$-module structure on `GenTaft k n d q`. -/
instance instModule : Module k (GenTaft k n d q) := coeffEquiv.addEquiv.module k

@[simp] theorem zero_coeff (p : ZMod n × Fin d) : (0 : GenTaft k n d q).coeff p = 0 := rfl
@[simp] theorem add_coeff (x y : GenTaft k n d q) (p : ZMod n × Fin d) :
    (x + y).coeff p = x.coeff p + y.coeff p := rfl
@[simp] theorem smul_coeff (r : k) (x : GenTaft k n d q) (p : ZMod n × Fin d) :
    (r • x).coeff p = r * x.coeff p := rfl
private lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → GenTaft k n d q)
    (p : ZMod n × Fin d) : (∑ a ∈ s, f a).coeff p = ∑ a ∈ s, (f a).coeff p :=
  map_sum (AddMonoidHom.mk' (fun x : GenTaft k n d q ↦ x.coeff p) fun _ _ ↦ rfl) f s

variable (k n d q) in
/-- Coordinate $k$-linear equivalence `GenTaft k n d q ≃ₗ[k] (ZMod n × Fin d → k)`. -/
@[expose] def linearEquivFun : GenTaft k n d q ≃ₗ[k] (ZMod n × Fin d → k) :=
  { coeffEquiv with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Basis monomial $g^i h^j$ at `(i, j) : ZMod n × Fin d`. -/
@[expose] def monomial (i : ZMod n) (j : Fin d) : GenTaft k n d q := ⟨Pi.single (i, j) 1⟩
@[simp] theorem monomial_coeff (i i' : ZMod n) (j j' : Fin d) :
    (monomial (k := k) (q := q) i j).coeff (i', j') = if i' = i ∧ j' = j then 1 else 0 := by
  simp [monomial, Pi.single_apply, Prod.ext_iff]

variable (k n d q) in
/-- Group-like generator $g \in H_{n, d}$. -/
@[expose] def g [NeZero d] : GenTaft k n d q := monomial 1 0
variable (k n d q) in
/-- Skew-primitive generator $h \in H_{n, d}$ ($h = 0$ when $d = 1$). -/
@[expose] def h : GenTaft k n d q := if hd : 1 < d then monomial 0 ⟨1, hd⟩ else 0
variable (k n d q) in
/-- Canonical $k$-basis of `GenTaft k n d q` indexed by `ZMod n × Fin d`. -/
@[expose] noncomputable def basis [NeZero n] : Module.Basis (ZMod n × Fin d) k (GenTaft k n d q) :=
  (Pi.basisFun k (ZMod n × Fin d)).map (linearEquivFun k n d q).symm

@[simp] theorem basis_apply [NeZero n] (p : ZMod n × Fin d) :
    basis k n d q p = monomial p.1 p.2 := by
  ext ⟨i, j⟩; simp [basis, linearEquivFun, coeffEquiv, Pi.basisFun_apply, monomial]
@[simp] theorem basis_repr_apply [NeZero n] (x : GenTaft k n d q) (p : ZMod n × Fin d) :
    (basis k n d q).repr x p = x.coeff p := by simp [basis, linearEquivFun, coeffEquiv]
/-- Expansion of any element of `GenTaft k n d q` in the monomial basis. -/
theorem eq_sum_monomial [NeZero n] (x : GenTaft k n d q) :
    x = ∑ p : ZMod n × Fin d, x.coeff p • monomial p.1 p.2 := by
  conv_lhs => rw [← (basis k n d q).sum_repr x]; simp
/-- `GenTaft k n d q` is a finite $k$-module when $n \neq 0$. -/
instance instFinite [NeZero n] : Module.Finite k (GenTaft k n d q) :=
  Module.Finite.equiv (linearEquivFun k n d q).symm
/-- Dimension formula $\dim_K(H_{n, d}) = n d$. -/
theorem finrank_eq (K : Type*) [Field K] (n d : ℕ) [NeZero n] (q : K) :
    Module.finrank K (GenTaft K n d q) = n * d := by
  rw [Module.finrank_eq_card_basis (basis K n d q), Fintype.card_prod, ZMod.card, Fintype.card_fin]
end ModuleStructure

section SkewHelpers
private lemma pow_mod_eq_of_pow_eq_one {B : Type*} [Monoid B] {n : ℕ} {u : B} (hu : u ^ n = 1)
    (a : ℕ) : u ^ (a % n) = u ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  rw [pow_add, pow_mul, hu, one_pow, mul_one]

private lemma skew_pow_comm {k : Type*} [CommSemiring k] {B : Type*} [Semiring B] [Algebra k B]
    {q : k} {u v : B} (hvu : v * u = q • (u * v)) :
    ∀ a b : ℕ, v ^ a * u ^ b = (q ^ (a * b)) • (u ^ b * v ^ a) := by
  have h1 (b : ℕ) : v * u ^ b = (q ^ b) • (u ^ b * v) := by
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hvu, mul_smul_comm,
        smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]
  intro a b; induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, mul_assoc, h1 b, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
      smul_smul, ← pow_add, add_comm b (a * b), ← add_one_mul, mul_assoc, ← pow_succ]

private lemma qBinom_eq_zero_of_primitiveRoot {k : Type*} [Field k] {d : ℕ} {q : k}
    (hq : IsPrimitiveRoot q d) {r : ℕ} (hr0 : 0 < r) (hrd : r < d) : qBinom q d r = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  induction m with
  | zero =>
    have hstep := qBinom_mul_pow_sub_one_ring q d 0
    rw [Nat.sub_zero, pow_one, qBinom_zero_right, one_mul, hq.pow_eq_one, sub_self] at hstep
    exact (mul_eq_zero.mp hstep).resolve_right <|
      sub_ne_zero.mpr (by simpa using hq.pow_ne_one_of_pos_of_lt one_ne_zero hrd)
  | succ m ih =>
    have hstep := qBinom_mul_pow_sub_one_ring q d (m + 1)
    rw [ih (Nat.succ_pos m) (by omega), zero_mul] at hstep
    exact (mul_eq_zero.mp hstep).resolve_right <|
      sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) hrd)
private lemma skew_binom_pow {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B] {q : k}
    {x y : B} (hxy : x * y = q • (y * x)) (m : ℕ) :
    (x + y) ^ m = ∑ r ∈ Finset.range (m + 1), qBinom q m r • (y ^ r * x ^ (m - r)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxy_pow (r : ℕ) : x * y ^ r = (q ^ r) • (y ^ r * x) := by simpa using skew_pow_comm hxy 1 r
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ r ∈ Finset.range (m + 1), x * (qBinom q m r • (y ^ r * x ^ (m - r)))) =
        x ^ (m + 1) + ∑ r ∈ Finset.range m,
          (q ^ (r + 1) * qBinom q m (r + 1)) • (y ^ (r + 1) * x ^ (m - r)) := by
      have hterm (r : ℕ) (hr : r ∈ Finset.range (m + 1)) :
          x * (qBinom q m r • (y ^ r * x ^ (m - r))) =
            (q ^ r * qBinom q m r) • (y ^ r * x ^ (m + 1 - r)) := by
        have hsub : m - r + 1 = m + 1 - r := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega
        rw [mul_smul_comm, ← mul_assoc, hxy_pow r, smul_mul_assoc, mul_assoc, ← pow_succ', hsub,
          smul_smul, mul_comm (qBinom q m r)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']; simp [add_comm]
    have h2 : (∑ r ∈ Finset.range (m + 1), y * (qBinom q m r • (y ^ r * x ^ (m - r)))) =
        (∑ r ∈ Finset.range m, qBinom q m r • (y ^ (r + 1) * x ^ (m - r))) + y ^ (m + 1) := by
      rw [Finset.sum_congr rfl fun r _ ↦ by rw [mul_smul_comm, ← mul_assoc, ← pow_succ'],
        Finset.sum_range_succ]; simp
    have hmid : (∑ r ∈ Finset.range m,
          (q ^ (r + 1) * qBinom q m (r + 1)) • (y ^ (r + 1) * x ^ (m - r))) +
        (∑ r ∈ Finset.range m, qBinom q m r • (y ^ (r + 1) * x ^ (m - r))) =
        ∑ r ∈ Finset.range m, qBinom q (m + 1) (r + 1) • (y ^ (r + 1) * x ^ (m - r)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← add_smul, ← qBinom_succ_succ]
    rw [h1, h2]; conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, pow_zero, one_mul, qBinom_zero_right, one_smul,
      Nat.succ_sub_succ_eq_sub, Nat.sub_self, mul_one, qBinom_self, ← hmid]; abel
private lemma skew_binom_pow_d_eq_zero {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]
    {d : ℕ} {q : k} (hq : IsPrimitiveRoot q d) {x y : B} (hxy : x * y = q • (y * x))
    (hx : x ^ d = 0) (hy : y ^ d = 0) : (x + y) ^ d = 0 := by
  rw [skew_binom_pow hxy d]; refine Finset.sum_eq_zero fun r hr ↦ ?_; rw [Finset.mem_range] at hr
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [hx]
  · rcases eq_or_ne r d with rfl | hrd
    · simp [hy]
    · rw [qBinom_eq_zero_of_primitiveRoot hq (Nat.pos_of_ne_zero hr0) (by omega), zero_smul]
end SkewHelpers

section AlgebraStructure
private lemma q_pow_n_of_dvd {k : Type*} [CommSemiring k] {n d : ℕ} {q : k} (hdn : d ∣ n)
    (hq : IsPrimitiveRoot q d) : q ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hdn; rw [pow_mul, hq.pow_eq_one, one_pow]
private lemma q_pow_add_val {k : Type*} [CommSemiring k] {n d : ℕ} [NeZero n] {q : k}
    (hdn : d ∣ n) (hq : IsPrimitiveRoot q d) (j : ℕ) (i₁ i₂ : ZMod n) :
    q ^ (j * (i₁ + i₂).val) = q ^ (j * (i₁.val + i₂.val)) := by
  have h1 : (q ^ j) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, q_pow_n_of_dvd hdn hq, one_pow]
  rw [pow_mul, pow_mul, ZMod.val_add, pow_mod_eq_of_pow_eq_one h1]
variable {k : Type*} [CommRing k] {n d : ℕ} [NeZero n] {q : k}
/-- Bilinear multiplication map on `GenTaft k n d q`. -/
noncomputable def mulLinear : GenTaft k n d q →ₗ[k] GenTaft k n d q →ₗ[k] GenTaft k n d q :=
  (basis k n d q).constr k fun p₁ ↦ (basis k n d q).constr k fun p₂ ↦
    if hlt : p₁.2.1 + p₂.2.1 < d then
      (q ^ (p₁.2.1 * p₂.1.val)) • monomial (p₁.1 + p₂.1) ⟨p₁.2.1 + p₂.2.1, hlt⟩ else 0
private lemma mulLinear_monomial (i₁ : ZMod n) (j₁ : Fin d) (i₂ : ZMod n) (j₂ : Fin d) :
    mulLinear (k := k) (n := n) (d := d) (q := q) (monomial i₁ j₁) (monomial i₂ j₂) =
      if hlt : j₁.1 + j₂.1 < d then
        (q ^ (j₁.1 * i₂.val)) • monomial (i₁ + i₂) ⟨j₁.1 + j₂.1, hlt⟩ else 0 := by
  rw [← basis_apply (k := k) (n := n) (d := d) (q := q) (i₁, j₁),
    ← basis_apply (k := k) (n := n) (d := d) (q := q) (i₂, j₂), mulLinear,
    Module.Basis.constr_basis, Module.Basis.constr_basis]
end AlgebraStructure

section AlgebraRingStructure
variable {k : Type*} [CommRing k] (n d : ℕ) [NeZero n] (q : k)
  [Fact (d ∣ n)] [Fact (IsPrimitiveRoot q d)]
private lemma mulLinear_assoc_monomial (p₁ p₂ p₃ : ZMod n × Fin d) :
    mulLinear (k := k) (n := n) (d := d) (q := q) (mulLinear (monomial p₁.1 p₁.2)
        (monomial p₂.1 p₂.2)) (monomial p₃.1 p₃.2) =
      mulLinear (monomial p₁.1 p₁.2) (mulLinear (monomial p₂.1 p₂.2) (monomial p₃.1 p₃.2)) := by
  rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩; rcases p₃ with ⟨i₃, j₃⟩
  by_cases h123 : j₁.1 + j₂.1 + j₃.1 < d
  · have h12 : j₁.1 + j₂.1 < d := by omega
    have h23 : j₂.1 + j₃.1 < d := by omega
    have h1_23 : j₁.1 + (j₂.1 + j₃.1) < d := by omega
    simp only [mulLinear_monomial, h12, h23, dite_true, map_smul, LinearMap.smul_apply, h123,
      h1_23, smul_smul, ← pow_add,
      q_pow_add_val (Fact.out : d ∣ n) (Fact.out : IsPrimitiveRoot q d)]
    congr 2 <;> [ring; exact add_assoc i₁ i₂ i₃; exact Fin.ext (Nat.add_assoc j₁.1 j₂.1 j₃.1)]
  · by_cases h12 : j₁.1 + j₂.1 < d <;> by_cases h23 : j₂.1 + j₃.1 < d <;>
      simp [mulLinear_monomial, h12, h23, h123, show ¬ (j₁.1 + (j₂.1 + j₃.1) < d) by omega]
variable [NeZero d]
/-- Ring structure on `GenTaft k n d q`. -/
noncomputable instance instRing : Ring (GenTaft k n d q) :=
  { instAddCommGroup with
    one := monomial 0 0, mul x y := mulLinear x y
    zero_mul x := LinearMap.map_zero₂ mulLinear x, mul_zero x := map_zero (mulLinear x)
    left_distrib x y z := map_add (mulLinear x) y z
    right_distrib x y z := congrArg (fun f : GenTaft k n d q →ₗ[k] _ ↦ f z) (map_add mulLinear x y)
    one_mul x := by
      change mulLinear (monomial 0 0) x = LinearMap.id (R := k) x; congr 1
      refine (basis k n d q).ext fun ⟨i, j⟩ ↦ ?_; ext ⟨i', j'⟩
      simp [mulLinear_monomial, j.2, Fin.ext_iff]
    mul_one x := by
      change mulLinear.flip (monomial 0 0) x = LinearMap.id (R := k) x; congr 1
      refine (basis k n d q).ext fun ⟨i, j⟩ ↦ ?_; ext ⟨i', j'⟩
      simp [mulLinear_monomial, j.2, Fin.ext_iff]
    mul_assoc x y z := by
      suffices h1 : ∀ (p₁ : ZMod n × Fin d) (y z : GenTaft k n d q),
          mulLinear (k := k) (n := n) (d := d) (q := q) (mulLinear (monomial p₁.1 p₁.2) y) z =
            mulLinear (monomial p₁.1 p₁.2) (mulLinear y z) by
        change (mulLinear.flip z ∘ₗ mulLinear.flip y) x = mulLinear.flip (mulLinear y z) x
        congr 1; refine (basis k n d q).ext fun p₁ ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, basis_apply]; exact h1 p₁ y z
      suffices h2 : ∀ (p₁ p₂ : ZMod n × Fin d) (z : GenTaft k n d q),
          mulLinear (k := k) (n := n) (d := d) (q := q)
            (mulLinear (monomial p₁.1 p₁.2) (monomial p₂.1 p₂.2)) z =
            mulLinear (monomial p₁.1 p₁.2) (mulLinear (monomial p₂.1 p₂.2) z) by
        intro p₁ y z; change (mulLinear.flip z ∘ₗ mulLinear (monomial p₁.1 p₁.2)) y =
          (mulLinear (monomial p₁.1 p₁.2) ∘ₗ mulLinear.flip z) y
        congr 1; refine (basis k n d q).ext fun p₂ ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, basis_apply]; exact h2 p₁ p₂ z
      intro p₁ p₂ z; change mulLinear (mulLinear (monomial p₁.1 p₁.2) (monomial p₂.1 p₂.2)) z =
        (mulLinear (monomial p₁.1 p₁.2) ∘ₗ mulLinear (monomial p₂.1 p₂.2)) z
      congr 1; refine (basis k n d q).ext fun p₃ ↦ ?_
      simp only [LinearMap.comp_apply, basis_apply]
      exact mulLinear_assoc_monomial n d q p₁ p₂ p₃ }
/-- Multiplicative identity of `GenTaft k n d q` as `monomial 0 0`. -/
theorem one_eq_monomial : (1 : GenTaft k n d q) = monomial 0 0 := rfl
/-- Product of two basis monomials in `GenTaft k n d q`. -/
theorem monomial_mul_monomial (i₁ : ZMod n) (j₁ : Fin d) (i₂ : ZMod n) (j₂ : Fin d) :
    (monomial i₁ j₁ : GenTaft k n d q) * monomial i₂ j₂ =
      if hlt : j₁.1 + j₂.1 < d then
        (q ^ (j₁.1 * i₂.val)) • monomial (i₁ + i₂) ⟨j₁.1 + j₂.1, hlt⟩
      else 0 := mulLinear_monomial i₁ j₁ i₂ j₂
/-- $k$-algebra structure on `GenTaft k n d q`. -/
noncomputable instance instAlgebra : Algebra k (GenTaft k n d q) :=
  Algebra.ofModule (fun r x y ↦ by change mulLinear (r • x) y = r • mulLinear x y; simp)
    (fun r x y ↦ by change mulLinear x (r • y) = r • mulLinear x y; simp)
@[simp] theorem g_pow (m : ℕ) : (g k n d q) ^ m = monomial (m : ZMod n) 0 := by
  induction m with
  | zero => simp [one_eq_monomial n d q]
  | succ m ih => rw [pow_succ, ih, g, monomial_mul_monomial n d q]; simp [NeZero.pos d]
/-- Defining relation $g^n = 1$ in `GenTaft k n d q`. -/
theorem g_pow_n : (g k n d q) ^ n = 1 := by
  rw [g_pow n d q, ZMod.natCast_self, one_eq_monomial n d q]
/-- Monomial identification for powers $h^m$ with $m < d$. -/
theorem h_pow_of_lt {m : ℕ} (hm : m < d) : (h k n d q) ^ m = monomial 0 ⟨m, hm⟩ := by
  induction m with
  | zero => rw [pow_zero, one_eq_monomial n d q]; rfl
  | succ m ih =>
    have hd1 : 1 < d := by omega
    rw [pow_succ, ih (by omega), h]; simp [hd1, monomial_mul_monomial n d q, hm]
/-- Defining relation $h^d = 0$ in `GenTaft k n d q`. -/
@[simp] theorem h_pow_d : (h k n d q) ^ d = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [pow_succ, h_pow_of_lt n m.succ q (Nat.lt_succ_self m), h]
  by_cases hd1 : 1 < m + 1 <;> simp [hd1, monomial_mul_monomial n m.succ q]
/-- Basis monomial decomposition $g^i h^j = \mathrm{monomial}(i, j)$. -/
theorem g_pow_mul_h_pow (i : ZMod n) (j : Fin d) :
    (g k n d q) ^ i.val * (h k n d q) ^ j.1 = monomial i j := by
  rw [g_pow n d q, ZMod.natCast_zmod_val, h_pow_of_lt n d q j.2, monomial_mul_monomial n d q]
  simp [j.2]
/-- Defining relation $h g = q\,(g h)$ in `GenTaft k n d q`. -/
theorem h_mul_g : h k n d q * g k n d q = q • (g k n d q * h k n d q) := by
  by_cases hd1 : 1 < d
  · have hn1 : 1 < n := by have := Nat.le_of_dvd (NeZero.pos n) (Fact.out : d ∣ n); omega
    have hval1 : (1 : ZMod n).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt hn1]
    simp [h, hd1, g, monomial_mul_monomial n d q, hval1]
  · simp [h, hd1]
/-- Universal property of `GenTaft k n d q`: any pair $(u, v)$ in a $k$-algebra $B$ satisfying
$u^n = 1$, $v^d = 0$, and $v u = q\,(u v)$ induces `GenTaft k n d q →ₐ[k] B`. -/
noncomputable def liftAlgHom {B : Type*} [Semiring B] [Algebra k B] (u v : B)
    (hu : u ^ n = 1) (hv : v ^ d = 0) (hvu : v * u = q • (u * v)) : GenTaft k n d q →ₐ[k] B :=
  let φ : GenTaft k n d q →ₗ[k] B := (basis k n d q).constr k fun p ↦ u ^ p.1.val * v ^ p.2.1
  have hφ : ∀ (i : ZMod n) (j : Fin d), φ (monomial i j) = u ^ i.val * v ^ j.1 := fun i j ↦ by
    rw [← basis_apply (k := k) (n := n) (d := d) (q := q) (i, j)]
    exact Module.Basis.constr_basis (basis k n d q) k _ (i, j)
  AlgHom.ofLinearMap φ (by rw [one_eq_monomial n d q, hφ]; simp) fun x y ↦ by
    let L : GenTaft k n d q →ₗ[k] GenTaft k n d q →ₗ[k] B := mulLinear.compr₂ φ
    let R : GenTaft k n d q →ₗ[k] GenTaft k n d q →ₗ[k] B := (LinearMap.mul k B).compl₁₂ φ φ
    change L x y = R x y; suffices L = R by rw [this]
    refine (basis k n d q).ext fun ⟨i₁, j₁⟩ ↦ (basis k n d q).ext fun ⟨i₂, j₂⟩ ↦ ?_
    simp only [L, R, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      basis_apply, mulLinear_monomial, hφ]
    have hrhs : (u ^ i₁.val * v ^ j₁.1) * (u ^ i₂.val * v ^ j₂.1) =
        (q ^ (j₁.1 * i₂.val)) • (u ^ (i₁.val + i₂.val) * v ^ (j₁.1 + j₂.1)) := by
      calc (u ^ i₁.val * v ^ j₁.1) * (u ^ i₂.val * v ^ j₂.1)
          = u ^ i₁.val * (v ^ j₁.1 * u ^ i₂.val) * v ^ j₂.1 := by simp [mul_assoc]
        _ = (q ^ (j₁.1 * i₂.val)) • (u ^ (i₁.val + i₂.val) * v ^ (j₁.1 + j₂.1)) := by
            rw [skew_pow_comm hvu, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← pow_add,
              mul_assoc, ← pow_add]
    rw [hrhs]; by_cases hlt : j₁.1 + j₂.1 < d
    · simp only [hlt, dite_true, map_smul, hφ]; rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hu]
    · simp only [hlt, dite_false, map_zero]
      rw [← Nat.add_sub_of_le (Nat.le_of_not_lt hlt), pow_add v d, hv, zero_mul, mul_zero,
        smul_zero]
@[simp] theorem liftAlgHom_monomial {B : Type*} [Semiring B] [Algebra k B] (u v : B)
    (hu : u ^ n = 1) (hv : v ^ d = 0) (hvu : v * u = q • (u * v)) (i : ZMod n) (j : Fin d) :
    liftAlgHom n d q u v hu hv hvu (monomial i j) = u ^ i.val * v ^ j.1 := by
  rw [← basis_apply (k := k) (n := n) (d := d) (q := q) (i, j)]
  exact Module.Basis.constr_basis (basis k n d q) k _ (i, j)
@[simp] theorem liftAlgHom_g {B : Type*} [Semiring B] [Algebra k B] (u v : B)
    (hu : u ^ n = 1) (hv : v ^ d = 0) (hvu : v * u = q • (u * v)) :
    liftAlgHom n d q u v hu hv hvu (g k n d q) = u := by
  rw [g, liftAlgHom_monomial, Fin.val_zero, pow_zero, mul_one]
  by_cases hn1 : 1 < n
  · rw [← Nat.cast_one, ZMod.val_natCast_of_lt hn1, pow_one]
  · have hn_eq : n = 1 := by have := NeZero.pos n; omega
    subst hn_eq; rw [Subsingleton.elim (1 : ZMod 1) 0, ZMod.val_zero, pow_zero, ← hu, pow_one]
@[simp] theorem liftAlgHom_h {B : Type*} [Semiring B] [Algebra k B] (u v : B)
    (hu : u ^ n = 1) (hv : v ^ d = 0) (hvu : v * u = q • (u * v)) :
    liftAlgHom n d q u v hu hv hvu (h k n d q) = v := by
  rw [h]; by_cases hd1 : 1 < d
  · simp [hd1]
  · have hd_eq : d = 1 := by have := NeZero.pos d; omega
    subst hd_eq; simp only [hd1, dite_false, map_zero]; exact (pow_one v ▸ hv).symm
/-- Two $k$-algebra homomorphisms out of `GenTaft k n d q` agree iff they agree on $g$ and $h$. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra k B] {f₁ f₂ : GenTaft k n d q →ₐ[k] B}
    (hg : f₁ (g k n d q) = f₂ (g k n d q)) (hh : f₁ (h k n d q) = f₂ (h k n d q)) : f₁ = f₂ := by
  apply AlgHom.toLinearMap_injective; refine (basis k n d q).ext fun ⟨i, j⟩ ↦ ?_
  simp only [AlgHom.toLinearMap_apply, basis_apply, ← g_pow_mul_h_pow n d q, map_mul, map_pow, hg,
    hh]
end AlgebraRingStructure

section HopfAlgebraStructure
private lemma q_pow_pred {k : Type*} [Field k] {n d : ℕ} [NeZero n] [NeZero d] {q : k}
    (hdn : d ∣ n) (hq : IsPrimitiveRoot q d) : q ^ (n - 1) = q⁻¹ := by
  have hq0 : q ≠ 0 := hq.ne_zero (NeZero.ne d); apply mul_left_cancel₀ hq0
  rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n), q_pow_n_of_dvd hdn hq, mul_inv_cancel₀ hq0]
variable {k : Type*} [Field k] (n d : ℕ) [NeZero n] [NeZero d] (q : k)
  [Fact (d ∣ n)] [Fact (IsPrimitiveRoot q d)]
/-- Counit $\varepsilon : H_{n, d} \to k$ sending $g \mapsto 1$ and $h \mapsto 0$. -/
noncomputable def counitGenTaft : GenTaft k n d q →ₐ[k] k :=
  liftAlgHom n d q 1 0 (one_pow n) (zero_pow (NeZero.ne d)) (by simp)
/-- Comultiplication algebra homomorphism $\Delta : H_{n, d} \to H_{n, d} \otimes_k H_{n, d}$. -/
noncomputable def comulGenTaft : GenTaft k n d q →ₐ[k] GenTaft k n d q ⊗[k] GenTaft k n d q :=
  liftAlgHom n d q (g k n d q ⊗ₜ[k] g k n d q)
    ((1 : GenTaft k n d q) ⊗ₜ[k] h k n d q + h k n d q ⊗ₜ[k] g k n d q)
    (by rw [Algebra.TensorProduct.tmul_pow, g_pow_n n d q, Algebra.TensorProduct.one_def])
    (skew_binom_pow_d_eq_zero (Fact.out : IsPrimitiveRoot q d)
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one, h_mul_g n d q, TensorProduct.tmul_smul])
      (by rw [Algebra.TensorProduct.tmul_pow, one_pow, h_pow_d n d q, TensorProduct.tmul_zero])
      (by rw [Algebra.TensorProduct.tmul_pow, h_pow_d n d q, TensorProduct.zero_tmul]))
    (by simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          h_mul_g n d q, TensorProduct.smul_tmul', smul_add]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
/-- $k$-bialgebra structure on `GenTaft k n d q`. -/
noncomputable instance instBialgebra : Bialgebra k (GenTaft k n d q) :=
  Bialgebra.ofAlgHom (comulGenTaft n d q) (counitGenTaft n d q)
    (algHom_ext n d q (by simp [comulGenTaft])
      (by simp [comulGenTaft, Algebra.TensorProduct.one_def, TensorProduct.tmul_add,
        TensorProduct.add_tmul, add_assoc]))
    (algHom_ext n d q (by simp [comulGenTaft, counitGenTaft])
      (by simp [comulGenTaft, counitGenTaft]))
    (algHom_ext n d q (by simp [comulGenTaft, counitGenTaft])
      (by simp [comulGenTaft, counitGenTaft]))
@[simp] theorem comul_g : Coalgebra.comul (R := k) (g k n d q) = g k n d q ⊗ₜ[k] g k n d q := by
  change comulGenTaft n d q (g k n d q) = _; simp [comulGenTaft]
@[simp] theorem comul_h : Coalgebra.comul (R := k) (h k n d q) =
    (1 : GenTaft k n d q) ⊗ₜ[k] h k n d q + h k n d q ⊗ₜ[k] g k n d q := by
  change comulGenTaft n d q (h k n d q) = _; simp [comulGenTaft]
@[simp] theorem counit_g : Coalgebra.counit (R := k) (g k n d q) = 1 := by
  change counitGenTaft n d q _ = _; simp [counitGenTaft]
@[simp] theorem counit_h : Coalgebra.counit (R := k) (h k n d q) = 0 := by
  change counitGenTaft n d q _ = _; simp [counitGenTaft]
private lemma g_mul_pow_pred : g k n d q * (g k n d q) ^ (n - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n), g_pow_n n d q]
private lemma pow_pred_mul_g : (g k n d q) ^ (n - 1) * g k n d q = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n), g_pow_n n d q]
private lemma exists_pow_gInv_mul_h (m : ℕ) :
    ∃ c : k, ((g k n d q) ^ (n - 1) * h k n d q) ^ m =
      c • (((g k n d q) ^ (n - 1)) ^ m * (h k n d q) ^ m) := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih; refine ⟨c * q ^ (m * (n - 1)), ?_⟩
    rw [pow_succ, hc, smul_mul_assoc, mul_assoc (((g k n d q) ^ (n - 1)) ^ m),
      ← mul_assoc ((h k n d q) ^ m), skew_pow_comm (h_mul_g n d q) m (n - 1),
      smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; simp [pow_succ, mul_assoc]
private lemma h_mul_g_pow_pred :
    h k n d q * (g k n d q) ^ (n - 1) = q⁻¹ • ((g k n d q) ^ (n - 1) * h k n d q) := by
  simpa [q_pow_pred (n := n) (Fact.out : d ∣ n) (Fact.out : IsPrimitiveRoot q d)] using
    skew_pow_comm (h_mul_g n d q) 1 (n - 1)

/-- Antipode lifted as an algebra homomorphism into $(H_{n, d})^{\mathrm{op}}$. -/
noncomputable def antipodeOp : GenTaft k n d q →ₐ[k] (GenTaft k n d q)ᵐᵒᵖ :=
  liftAlgHom n d q (MulOpposite.op ((g k n d q) ^ (n - 1)))
    (MulOpposite.op ((-q⁻¹) • ((g k n d q) ^ (n - 1) * h k n d q)))
    (by rw [← MulOpposite.op_pow, ← pow_mul, mul_comm, pow_mul, g_pow_n n d q, one_pow,
          MulOpposite.op_one])
    (by obtain ⟨c, hc⟩ := exists_pow_gInv_mul_h n d q d
        rw [← MulOpposite.op_pow, smul_pow, hc, h_pow_d n d q, mul_zero, smul_zero, smul_zero,
          MulOpposite.op_zero])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]; congr 1
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, h_mul_g_pow_pred n d q, mul_smul_comm,
          smul_smul, mul_neg,
          mul_inv_cancel₀ ((Fact.out : IsPrimitiveRoot q d).ne_zero (NeZero.ne d)),
          smul_smul, neg_one_mul])

/-- Underlying $k$-linear antipode map on `GenTaft k n d q`. -/
noncomputable def antipodeLinear : GenTaft k n d q →ₗ[k] GenTaft k n d q :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (antipodeOp n d q).toLinearMap
private lemma antipodeLinear_mul (x y : GenTaft k n d q) :
    antipodeLinear n d q (x * y) = antipodeLinear n d q y * antipodeLinear n d q x := by
  change (antipodeOp n d q (x * y)).unop =
    (antipodeOp n d q y).unop * (antipodeOp n d q x).unop
  rw [map_mul, MulOpposite.unop_mul]
private lemma antipodeLinear_one : antipodeLinear n d q (1 : GenTaft k n d q) = 1 :=
  congrArg MulOpposite.unop (map_one (antipodeOp n d q))
private lemma antipodeLinear_g :
    antipodeLinear n d q (g k n d q) = (g k n d q) ^ (n - 1) := by
  change (antipodeOp n d q (g k n d q)).unop = _; simp [antipodeOp]
private lemma antipodeLinear_h :
    antipodeLinear n d q (h k n d q) = (-q⁻¹) • ((g k n d q) ^ (n - 1) * h k n d q) := by
  change (antipodeOp n d q (h k n d q)).unop = _; simp [antipodeOp, neg_smul]
private def antipodeRTensorProp (x : GenTaft k n d q) : Prop :=
  LinearMap.mul' k _ ((antipodeLinear n d q).rTensor _ (Coalgebra.comul x)) =
    algebraMap k _ (Coalgebra.counit x)
private def antipodeLTensorProp (x : GenTaft k n d q) : Prop :=
  LinearMap.mul' k _ ((antipodeLinear n d q).lTensor _ (Coalgebra.comul x)) =
    algebraMap k _ (Coalgebra.counit x)
private lemma antipode_rTensor_mul {x y : GenTaft k n d q}
    (hx : antipodeRTensorProp n d q x) (hy : antipodeRTensorProp n d q y) :
    antipodeRTensorProp n d q (x * y) := by
  classical
  let rx := ℛ k x; let ry := ℛ k y; dsimp only [antipodeRTensorProp] at hx hy ⊢
  rw [Bialgebra.comul_mul, ← rx.eq, ← ry.eq, Finset.sum_mul]
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeLinear_mul]
  have hinner : ∀ j ∈ ry.index, (∑ i ∈ rx.index,
      (antipodeLinear n d q (ry.left j) * antipodeLinear n d q (rx.left i)) *
        (rx.right i * ry.right j)) =
      Coalgebra.counit (R := k) x • (antipodeLinear n d q (ry.left j) * ry.right j) :=
    fun j _ ↦ by
    have hx' : (∑ i ∈ rx.index, antipodeLinear n d q (rx.left i) * rx.right i) =
        algebraMap k _ (Coalgebra.counit x) := by simpa [← rx.eq, map_sum] using hx
    simp_rw [show ∀ i, (antipodeLinear n d q (ry.left j) * antipodeLinear n d q (rx.left i)) *
      (rx.right i * ry.right j) = antipodeLinear n d q (ry.left j) *
      (antipodeLinear n d q (rx.left i) * rx.right i) * ry.right j by intro; simp [mul_assoc]]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hx', Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, smul_mul_assoc]
  rw [Finset.sum_comm, Finset.sum_congr rfl hinner, ← Finset.smul_sum]
  have hy' : (∑ j ∈ ry.index, antipodeLinear n d q (ry.left j) * ry.right j) =
      algebraMap k _ (Coalgebra.counit y) := by simpa [← ry.eq, map_sum] using hy
  rw [hy', Bialgebra.counit_mul, map_mul]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
private lemma antipode_lTensor_mul {x y : GenTaft k n d q}
    (hx : antipodeLTensorProp n d q x) (hy : antipodeLTensorProp n d q y) :
    antipodeLTensorProp n d q (x * y) := by
  classical
  let rx := ℛ k x; let ry := ℛ k y; dsimp only [antipodeLTensorProp] at hx hy ⊢
  rw [Bialgebra.comul_mul, ← rx.eq, ← ry.eq, Finset.sum_mul]
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
    LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeLinear_mul]
  have hinner : ∀ i ∈ rx.index, (∑ j ∈ ry.index,
      (rx.left i * ry.left j) *
        (antipodeLinear n d q (ry.right j) * antipodeLinear n d q (rx.right i))) =
      Coalgebra.counit (R := k) y • (rx.left i * antipodeLinear n d q (rx.right i)) :=
    fun i _ ↦ by
    have hy' : (∑ j ∈ ry.index, ry.left j * antipodeLinear n d q (ry.right j)) =
        algebraMap k _ (Coalgebra.counit y) := by simpa [← ry.eq, map_sum] using hy
    simp_rw [show ∀ j, (rx.left i * ry.left j) *
      (antipodeLinear n d q (ry.right j) * antipodeLinear n d q (rx.right i)) = rx.left i *
      (ry.left j * antipodeLinear n d q (ry.right j)) * antipodeLinear n d q (rx.right i) by
      intro; simp [mul_assoc]]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hy', Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, smul_mul_assoc]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]
  have hx' : (∑ i ∈ rx.index, rx.left i * antipodeLinear n d q (rx.right i)) =
      algebraMap k _ (Coalgebra.counit x) := by simpa [← rx.eq, map_sum] using hx
  rw [hx', Bialgebra.counit_mul, map_mul]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

/-- Hopf algebra structure on `GenTaft k n d q`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (GenTaft k n d q) where
  antipode := antipodeLinear n d q
  mul_antipode_rTensor_comul := by
    have hpow {u : GenTaft k n d q} (hu : antipodeRTensorProp n d q u) (m : ℕ) :
        antipodeRTensorProp n d q (u ^ m) := by
      induction m with
      | zero => simp [antipodeRTensorProp, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          antipodeLinear_one]
      | succ m ih => rw [pow_succ]; exact antipode_rTensor_mul n d q ih hu
    have hg : antipodeRTensorProp n d q (g k n d q) := by
      simp only [antipodeRTensorProp, comul_g, counit_g, map_one, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, antipodeLinear_g, pow_pred_mul_g]
    have hh : antipodeRTensorProp n d q (h k n d q) := by
      simp only [antipodeRTensorProp, comul_h, counit_h, map_zero, map_add, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, antipodeLinear_one, one_mul, antipodeLinear_h]
      rw [smul_mul_assoc, mul_assoc, h_mul_g n d q, mul_smul_comm, ← mul_assoc,
        pow_pred_mul_g n d q, one_mul, smul_smul, neg_mul,
        inv_mul_cancel₀ ((Fact.out : IsPrimitiveRoot q d).ne_zero (NeZero.ne d)), neg_one_smul,
        add_neg_cancel]
    refine (basis k n d q).ext fun ⟨i, j⟩ ↦ ?_
    simp only [LinearMap.comp_apply, basis_apply, ← g_pow_mul_h_pow n d q]
    exact antipode_rTensor_mul n d q (hpow hg i.val) (hpow hh j.1)
  mul_antipode_lTensor_comul := by
    have hpow {u : GenTaft k n d q} (hu : antipodeLTensorProp n d q u) (m : ℕ) :
        antipodeLTensorProp n d q (u ^ m) := by
      induction m with
      | zero => simp [antipodeLTensorProp, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          antipodeLinear_one]
      | succ m ih => rw [pow_succ]; exact antipode_lTensor_mul n d q ih hu
    have hg : antipodeLTensorProp n d q (g k n d q) := by
      simp only [antipodeLTensorProp, comul_g, counit_g, map_one, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, antipodeLinear_g, g_mul_pow_pred]
    have hh : antipodeLTensorProp n d q (h k n d q) := by
      simp only [antipodeLTensorProp, comul_h, counit_h, map_zero, map_add, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, one_mul, antipodeLinear_h, antipodeLinear_g]
      rw [h_mul_g_pow_pred n d q, neg_smul, neg_add_cancel]
    refine (basis k n d q).ext fun ⟨i, j⟩ ↦ ?_
    simp only [LinearMap.comp_apply, basis_apply, ← g_pow_mul_h_pow n d q]
    exact antipode_lTensor_mul n d q (hpow hg i.val) (hpow hh j.1)

@[simp] theorem antipode_g : HopfAlgebra.antipode k (g k n d q) = (g k n d q) ^ (n - 1) :=
  antipodeLinear_g n d q
@[simp] theorem antipode_h :
    HopfAlgebra.antipode k (h k n d q) = -(q⁻¹ • ((g k n d q) ^ (n - 1) * h k n d q)) := by
  change antipodeLinear n d q (h k n d q) = _; rw [antipodeLinear_h n d q, neg_smul]
end HopfAlgebraStructure

/-! #### 2B. Adjoint Trace Formula and Killing Radical of $H_{n, d}$ -/

section ResidueMap
variable {k : Type*} [Field k] {n d : ℕ} [NeZero n] [NeZero d] [Fact (d ∣ n)] {q : k}
private def modHom : ZMod n →+* ZMod d := ZMod.castHom (Fact.out : d ∣ n) (ZMod d)
private noncomputable def residueSumMap : GenTaft k n d q →ₗ[k] (ZMod d → k) where
  toFun x r := ∑ i ∈ Finset.univ.filter (fun i : ZMod n ↦ modHom i = r), x.coeff (i, 0)
  map_add' x y := by ext r; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext r; simp [Finset.mul_sum]
private lemma residueSumMap_surjective :
    Function.Surjective (residueSumMap (k := k) (n := n) (d := d) (q := q)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]; intro f _
  rw [show f = ∑ r : ZMod d, f r • Pi.single r (1 : k) by ext r; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨i, rfl⟩ := ZMod.castHom_surjective (Fact.out : d ∣ n) r
  refine ⟨monomial i 0, ?_⟩; ext r'
  simp only [residueSumMap, LinearMap.coe_mk, AddHom.coe_mk, monomial_coeff, and_true,
    Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply]
  exact ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
end ResidueMap

section KillingRadical
variable {k : Type*} [Field k] (n d : ℕ) [NeZero n] [NeZero d] (q : k)
  [Fact (d ∣ n)] [Fact (IsPrimitiveRoot q d)]
private lemma adjointRep_g_monomial (i : ZMod n) (j : Fin d) :
    adjointRep k (GenTaft k n d q) (g k n d q) (monomial i j) = (q⁻¹ ^ j.1) • monomial i j := by
  have hn_pos : 0 < n := NeZero.pos n
  let rg : Coalgebra.Repr k (g k n d q) Unit :=
    ⟨Finset.univ, fun _ ↦ g k n d q, fun _ ↦ g k n d q, by simp [comul_g]⟩
  rw [adjointRep_apply_sum rg]; dsimp [rg]; rw [Finset.univ_unique, Finset.sum_singleton]
  rw [antipode_g, ← g_pow_mul_h_pow n d q, ← mul_assoc, ← pow_succ', mul_assoc,
    skew_pow_comm (h_mul_g n d q) j.1 (n - 1), mul_smul_comm,
    ← mul_assoc, ← pow_add, show i.val + 1 + (n - 1) = i.val + n by omega, pow_add, g_pow_n n d q,
    mul_one, g_pow_mul_h_pow n d q, pow_mul',
    q_pow_pred (n := n) (Fact.out : d ∣ n) (Fact.out : IsPrimitiveRoot q d)]
private lemma adjointRep_g_pow_monomial (a : ℕ) (i : ZMod n) (j : Fin d) :
    adjointRep k (GenTaft k n d q) ((g k n d q) ^ a) (monomial i j) =
      ((q⁻¹ ^ a) ^ j.1) • monomial i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, adjointRep_g_monomial n d q,
      smul_smul, ← mul_pow, ← pow_succ]
private def degGt (m : ℕ) (x : GenTaft k n d q) : Prop :=
  ∀ (i : ZMod n) (r : Fin d), r.1 < m → x.coeff (i, r) = 0
private lemma degGt_mul {m₁ m₂ : ℕ} {x y : GenTaft k n d q}
    (hx : degGt n d q m₁ x) (hy : degGt n d q m₂ y) :
    degGt n d q (m₁ + m₂) (x * y) := fun i' r hr ↦ by
  rw [eq_sum_monomial x, eq_sum_monomial y, Finset.sum_mul, sum_coeff]
  refine Finset.sum_eq_zero fun ⟨i₁, j₁⟩ _ ↦ ?_
  rw [Finset.mul_sum, sum_coeff]; refine Finset.sum_eq_zero fun ⟨i₂, j₂⟩ _ ↦ ?_
  by_cases h1 : j₁.1 < m₁
  · simp [hx i₁ j₁ h1]
  · by_cases h2 : j₂.1 < m₂
    · simp [hy i₂ j₂ h2]
    · rw [smul_mul_assoc, mul_smul_comm, smul_coeff, smul_coeff, monomial_mul_monomial n d q]
      by_cases hlt : j₁.1 + j₂.1 < d
      · simp [hlt, show r ≠ ⟨j₁.1 + j₂.1, hlt⟩ from fun he ↦ by
          have := congrArg Fin.val he; dsimp at this; omega]
      · simp [hlt]
private lemma degGt_adjointRep_h {m : ℕ} {x : GenTaft k n d q} (hx : degGt n d q m x) :
    degGt n d q (m + 1) (adjointRep k (GenTaft k n d q) (h k n d q) x) := by
  let rh : Coalgebra.Repr k (h k n d q) Bool :=
    ⟨Finset.univ, fun b ↦ if b then 1 else h k n d q,
      fun b ↦ if b then h k n d q else g k n d q, by rw [comul_h, Fintype.sum_bool]; simp⟩
  have hh1 : degGt n d q 1 (h k n d q) := fun i' r hr ↦ by
    rw [h]; by_cases hd1 : 1 < d
    · simp [hd1, show r ≠ ⟨1, hd1⟩ from fun he ↦ by
        have := congrArg Fin.val he; dsimp at this; omega]
    · simp [hd1]
  have hS : degGt n d q 1 (HopfAlgebra.antipode k (h k n d q)) := by
    have h0 : degGt n d q 0 ((g k n d q) ^ (n - 1)) :=
      fun _ _ hr ↦ absurd hr (Nat.not_lt_zero _)
    have hmul : degGt n d q 1 ((g k n d q) ^ (n - 1) * h k n d q) := by
      simpa using degGt_mul n d q h0 hh1
    intro i' r hr; rw [antipode_h, ← neg_one_smul k, smul_smul, smul_coeff, hmul i' r hr, mul_zero]
  rw [adjointRep_apply_sum rh]
  have hsum : (∑ b ∈ rh.index, rh.left b * x * HopfAlgebra.antipode k (rh.right b)) =
      x * HopfAlgebra.antipode k (h k n d q) +
        h k n d q * x * HopfAlgebra.antipode k (g k n d q) := by
    change (∑ b : Bool, (if b then 1 else h k n d q) * x *
      HopfAlgebra.antipode k (if b then h k n d q else g k n d q)) = _; rw [Fintype.sum_bool]; simp
  rw [hsum]
  have ht1 : degGt n d q (m + 1) (x * HopfAlgebra.antipode k (h k n d q)) :=
    degGt_mul n d q hx hS
  have ht2 : degGt n d q (m + 1) (h k n d q * x * HopfAlgebra.antipode k (g k n d q)) := by
    have h0 : degGt n d q 0 (HopfAlgebra.antipode k (g k n d q)) :=
      fun _ _ hr ↦ absurd hr (Nat.not_lt_zero _)
    simpa [Nat.add_comm 1 m] using degGt_mul n d q (degGt_mul n d q hh1 hx) h0
  exact fun i' r hr ↦ by rw [add_coeff, ht1 i' r hr, ht2 i' r hr, add_zero]
private lemma degGt_adjointRep_h_pow (b : ℕ) (i : ZMod n) (j : Fin d) :
    degGt n d q (j.1 + b) (adjointRep k (GenTaft k n d q) ((h k n d q) ^ b) (monomial i j)) := by
  induction b with
  | zero => intro i' r hr; simp [show r ≠ j from fun he ↦ by subst he; omega]
  | succ b ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ← Nat.add_assoc]
    exact degGt_adjointRep_h n d q ih

/-- For all $a, b \in \mathbb{N}$, $\mathrm{tr}(\mathrm{ad}(g^a h^b)) = n d$ if
$b = 0 \land d \mid a$, and $0$ otherwise. -/
theorem trace_adjointRep_g_pow_mul_h_pow (a b : ℕ) :
    LinearMap.trace k (GenTaft k n d q)
        (adjointRep k (GenTaft k n d q) ((g k n d q) ^ a * (h k n d q) ^ b)) =
      if b = 0 ∧ d ∣ a then ((n * d : ℕ) : k) else 0 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [pow_zero, mul_one, LinearMap.trace_eq_matrix_trace k (basis k n d q), Matrix.trace,
      Fintype.sum_prod_type]
    simp only [true_and, Matrix.diag_apply, LinearMap.toMatrix_apply, basis_apply,
      adjointRep_g_pow_monomial n d q, basis_repr_apply, smul_coeff, monomial_coeff, and_self,
      ↓reduceIte, mul_one]
    have hsum_fin : (∑ j : Fin d, (q⁻¹ ^ a) ^ j.1) = if d ∣ a then (d : k) else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ (q⁻¹ ^ a) ^ r)]
      by_cases hda : d ∣ a
      · obtain ⟨m, rfl⟩ := hda
        simp [show q⁻¹ ^ (d * m) = 1 by
          rw [inv_pow, pow_mul, (Fact.out : IsPrimitiveRoot q d).pow_eq_one, one_pow, inv_one]]
      · simp only [hda, ↓reduceIte]
        have hne1 : q⁻¹ ^ a ≠ 1 := fun h1 ↦ hda <|
          (Fact.out : IsPrimitiveRoot q d).dvd_of_pow_eq_one a
            (inv_eq_one.mp ((inv_pow q a).symm.trans h1))
        have hd1 : (q⁻¹ ^ a) ^ d = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, inv_pow, (Fact.out : IsPrimitiveRoot q d).pow_eq_one,
            inv_one, one_pow]
        have hgeom := geom_sum_mul (q⁻¹ ^ a) d; rw [hd1, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    simp_rw [hsum_fin, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    split_ifs <;> [push_cast; rw [mul_zero]]; rfl
  · simp only [hb0, false_and, ↓reduceIte]
    have hqba : q ^ (b * a) ≠ 0 :=
      pow_ne_zero _ ((Fact.out : IsPrimitiveRoot q d).ne_zero (NeZero.ne d))
    have hcomm : (g k n d q) ^ a * (h k n d q) ^ b =
        (q ^ (b * a))⁻¹ • ((h k n d q) ^ b * (g k n d q) ^ a) := by
      rw [skew_pow_comm (h_mul_g n d q) b a, smul_smul, inv_mul_cancel₀ hqba, one_smul]
    rw [hcomm, LinearMap.trace_eq_matrix_trace k (basis k n d q), Matrix.trace]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ ?_
    simp only [Matrix.diag_apply, map_smul, Matrix.smul_apply, LinearMap.toMatrix_apply,
      basis_apply, map_mul, mul_apply_eq_comp, adjointRep_g_pow_monomial n d q, Finsupp.smul_apply,
      basis_repr_apply, smul_eq_mul]
    rw [degGt_adjointRep_h_pow n d q b i j i j (by omega), mul_zero, mul_zero]

private lemma killingForm_monomial_right_zero (x : GenTaft k n d q) (u : ZMod n) :
    killingForm k (GenTaft k n d q) x ((g k n d q) ^ u.val) =
      ((n * d : ℕ) : k) * residueSumMap x (-modHom (n := n) (d := d) u) := by
  rw [killingForm_apply]; conv_lhs => rw [eq_sum_monomial x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  have hinner (i : ZMod n) : (∑ j : Fin d, x.coeff (i, j) * LinearMap.trace k (GenTaft k n d q)
        (adjointRep k (GenTaft k n d q) (monomial i j * (g k n d q) ^ u.val))) =
      if modHom (n := n) (d := d) i = -modHom (n := n) (d := d) u then
        x.coeff (i, 0) * ((n * d : ℕ) : k) else 0 := by
    have hj_term (j : Fin d) : LinearMap.trace k (GenTaft k n d q)
        (adjointRep k (GenTaft k n d q) (monomial i j * (g k n d q) ^ u.val)) =
        if j = 0 then (if modHom (n := n) (d := d) i = -modHom (n := n) (d := d) u then
          ((n * d : ℕ) : k) else 0) else 0 := by
      have hjlt : j.1 + (0 : Fin d).1 < d := by simp
      rw [g_pow, ZMod.natCast_zmod_val, monomial_mul_monomial n d q]
      simp only [hjlt, dite_true, map_smul, smul_eq_mul]
      rw [show (⟨j.1 + (0 : Fin d).1, hjlt⟩ : Fin d) = j from Fin.ext (add_zero j.1),
        ← g_pow_mul_h_pow n d q, trace_adjointRep_g_pow_mul_h_pow n d q]
      by_cases hj0 : j = 0
      · subst hj0; simp only [Fin.val_zero, zero_mul, pow_zero, one_mul, true_and, ↓reduceIte]
        have hval : modHom (n := n) (d := d) (i + u) = ((i + u).val : ZMod d) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (i + u)]
          exact map_natCast _ _
        simp [show (d ∣ (i + u).val) ↔ modHom (n := n) (d := d) i = -modHom (n := n) (d := d) u by
          rw [← ZMod.natCast_eq_zero_iff, ← hval, map_add, add_eq_zero_iff_eq_neg]]
      · simp [hj0, show j.1 ≠ 0 from fun h ↦ hj0 (Fin.ext h)]
    simp_rw [hj_term, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]; rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]; rfl
private lemma g_pow_d_sub_one_mem_killingRadical :
    (g k n d q) ^ d - 1 ∈ killingRadical k (GenTaft k n d q) := by
  rw [mem_killingRadical_iff]; intro y; rw [eq_sum_monomial y, map_sum]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ ?_
  rw [map_smul, smul_eq_mul, killingForm_apply, sub_mul, one_mul, ← g_pow_mul_h_pow n d q,
    ← mul_assoc, ← pow_add, map_sub, map_sub, trace_adjointRep_g_pow_mul_h_pow n d q,
    trace_adjointRep_g_pow_mul_h_pow n d q]; simp [Nat.dvd_add_self_left]
private lemma h_mem_killingRadical : h k n d q ∈ killingRadical k (GenTaft k n d q) := by
  rw [mem_killingRadical_iff]; intro y; rw [eq_sum_monomial y, map_sum]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ ?_
  rw [map_smul, smul_eq_mul, killingForm_apply, ← g_pow_mul_h_pow n d q]
  have h1 := skew_pow_comm (h_mul_g n d q) 1 i.val
  simp only [pow_one, one_mul] at h1
  rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, ← pow_succ', map_smul, map_smul,
    trace_adjointRep_g_pow_mul_h_pow n d q]; simp

/-- The left ideal generated by $\{g^d - 1, h\}$ in `GenTaft k n d q` is a two-sided ideal. -/
theorem isTwoSided_span_g_pow_d_sub_one_h :
    (Ideal.span {(g k n d q) ^ d - 1, h k n d q}).IsTwoSided := by
  refine ⟨fun {a} b ha ↦ ?_⟩
  let I : Ideal (GenTaft k n d q) := Ideal.span {(g k n d q) ^ d - 1, h k n d q}
  have hg_mem : (g k n d q) ^ d - 1 ∈ I := Ideal.subset_span (by simp)
  have hh_mem : h k n d q ∈ I := Ideal.subset_span (by simp)
  have hg_central (x : GenTaft k n d q) :
      ((g k n d q) ^ d - 1) * x = x * ((g k n d q) ^ d - 1) := by
    rw [eq_sum_monomial x, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← g_pow_mul_h_pow n d q, sub_mul, mul_sub, one_mul, mul_one,
      ← mul_assoc, ← pow_add, add_comm d i.val, mul_assoc]; congr 2
    rw [skew_pow_comm (h_mul_g n d q) j.1 d, mul_comm j.1 d, pow_mul,
      (Fact.out : IsPrimitiveRoot q d).pow_eq_one, one_pow, one_smul, ← mul_assoc, ← pow_add]
  have hh_right (x : GenTaft k n d q) : h k n d q * x ∈ I := by
    rw [eq_sum_monomial x, Finset.mul_sum]; refine Submodule.sum_mem I fun ⟨i, j⟩ _ ↦ ?_
    rw [mul_smul_comm, ← g_pow_mul_h_pow n d q, ← mul_assoc]
    have h1 := skew_pow_comm (h_mul_g n d q) 1 i.val
    simp only [pow_one, one_mul] at h1; rw [h1, smul_mul_assoc, mul_assoc, ← pow_succ']
    exact Submodule.smul_of_tower_mem I _
      (Submodule.smul_of_tower_mem I _ (I.mul_mem_left _ (I.mul_mem_left _ hh_mem)))
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [add_mul]; exact I.add_mem hu hv)
    (fun r u _ hu ↦ by change (r * u) * b ∈ I; rw [mul_assoc]; exact I.mul_mem_left r hu) ha
  rintro x (rfl | rfl) <;> [exact hg_central b ▸ I.mul_mem_left b hg_mem; exact hh_right b]

private lemma ker_residueSumMap_le_span :
    LinearMap.ker (residueSumMap (k := k) (n := n) (d := d) (q := q)) ≤
      (Ideal.span {(g k n d q) ^ d - 1, h k n d q}).restrictScalars k := by
  let I : Ideal (GenTaft k n d q) := Ideal.span {(g k n d q) ^ d - 1, h k n d q}
  have hg_mem : (g k n d q) ^ d - 1 ∈ I := Ideal.subset_span (by simp)
  have hh_mem : h k n d q ∈ I := Ideal.subset_span (by simp)
  intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.restrictScalars_mem]
  have hx_split : x = (∑ i : ZMod n, x.coeff (i, 0) •
        ((g k n d q) ^ i.val - (g k n d q) ^ (modHom (n := n) (d := d) i).val)) +
      ∑ i : ZMod n, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ≠ 0),
        x.coeff (i, j) • monomial i j := by
    have hpart : (∑ i : ZMod n, x.coeff (i, 0) •
        (g k n d q) ^ (modHom (n := n) (d := d) i).val) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := modHom (n := n) (d := d))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have heq_r : (∑ i ∈ Finset.univ.filter (fun i : ZMod n ↦ modHom i = r),
          x.coeff (i, 0) • (g k n d q) ^ (modHom (n := n) (d := d) i).val) =
          residueSumMap x r • (g k n d q) ^ r.val := by
        change _ = (∑ i ∈ Finset.univ.filter (fun i : ZMod n ↦ modHom i = r), x.coeff (i, 0)) • _
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      have hxr : residueSumMap x r = 0 := by rw [hx]; rfl
      rw [heq_r, hxr, zero_smul]
    conv_lhs => rw [eq_sum_monomial x]
    rw [Fintype.sum_prod_type]
    have hrow (i : ZMod n) : (∑ j : Fin d, x.coeff (i, j) • monomial i j) =
        x.coeff (i, 0) • (g k n d q) ^ i.val +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ≠ 0), x.coeff (i, j) • monomial i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
        Finset.filter_ne', ← g_pow_mul_h_pow n d q, Fin.val_zero, pow_zero, mul_one]
    simp_rw [hrow, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib, hpart, sub_zero]
  rw [hx_split]; refine I.add_mem ?_ ?_
  · refine Submodule.sum_mem I fun i _ ↦ Submodule.smul_of_tower_mem I _ ?_
    have hm : modHom (n := n) (d := d) i = (i.val : ZMod d) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val i]
      exact map_natCast _ _
    have hi : i.val = (modHom (n := n) (d := d) i).val + d * (i.val / d) := by
      rw [hm, ZMod.val_natCast]; exact (Nat.mod_add_div i.val d).symm
    nth_rw 1 [hi]; rw [pow_add, pow_mul, ← mul_sub_one,
      ← geom_sum_mul ((g k n d q) ^ d) (i.val / d), ← mul_assoc]
    exact I.mul_mem_left _ hg_mem
  · refine Submodule.sum_mem I fun i _ ↦ Submodule.sum_mem I fun j hj ↦
      Submodule.smul_of_tower_mem I _ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (fun h ↦ (Finset.mem_filter.mp hj).2 (Fin.ext h))
    rw [← g_pow_mul_h_pow n d q, hm, pow_succ, ← mul_assoc]; exact I.mul_mem_left _ hh_mem
private lemma killingRadical_le_ker_residueSumMap (hnd : ((n * d : ℕ) : k) ≠ 0) :
    killingRadical k (GenTaft k n d q) ≤
      LinearMap.ker (residueSumMap (k := k) (n := n) (d := d) (q := q)) := by
  intro x hx; rw [LinearMap.mem_ker]; ext r
  obtain ⟨u, hu⟩ := ZMod.castHom_surjective (Fact.out : d ∣ n) (-r)
  have hu' : modHom (n := n) (d := d) u = -r := hu
  have h0 := mem_killingRadical_iff.mp hx ((g k n d q) ^ u.val)
  rw [killingForm_monomial_right_zero n d q, hu', neg_neg] at h0
  exact (mul_eq_zero.mp h0).resolve_left hnd
private lemma span_le_killingRadical :
    (Ideal.span {(g k n d q) ^ d - 1, h k n d q}).restrictScalars k ≤
      killingRadical k (GenTaft k n d q) := by
  let J : Ideal (GenTaft k n d q) :=
    { carrier := killingRadical k (GenTaft k n d q), add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r _ hx ↦ mul_mem_killingRadical_left hx r }
  have hJ : Ideal.span {(g k n d q) ^ d - 1, h k n d q} ≤ J := by
    rw [Ideal.span_le]; rintro a (rfl | rfl)
    · exact g_pow_d_sub_one_mem_killingRadical n d q
    · exact h_mem_killingRadical n d q
  exact fun _ hx ↦ hJ hx

/-- Whenever $n d \neq 0$ in $k$, $(H_{n, d})^\perp = \langle g^d - 1, h \rangle$. -/
theorem killingRadical_eq_span (hnd : ((n * d : ℕ) : k) ≠ 0) :
    killingRadical k (GenTaft k n d q) =
      (Ideal.span {(g k n d q) ^ d - 1, h k n d q}).restrictScalars k :=
  le_antisymm
    ((killingRadical_le_ker_residueSumMap n d q hnd).trans (ker_residueSumMap_le_span n d q))
    (span_le_killingRadical n d q)

/-- Whenever $n d \neq 0$ in $k$, the two-sided Killing radical ideal of `GenTaft k n d q` equals
`TwoSidedIdeal.span {g^d - 1, h}`. -/
theorem killingRadicalTwoSidedIdeal_eq_span (hnd : ((n * d : ℕ) : k) ≠ 0) :
    killingRadicalTwoSidedIdeal k (GenTaft k n d q) =
      TwoSidedIdeal.span {(g k n d q) ^ d - 1, h k n d q} := by
  apply le_antisymm
  · let J := TwoSidedIdeal.span {(g k n d q) ^ d - 1, h k n d q}
    let J_left : Ideal (GenTaft k n d q) :=
      { carrier := J, add_mem' := J.add_mem, zero_mem' := J.zero_mem
        smul_mem' := fun r _ hx ↦ J.mul_mem_left r _ hx }
    have hle : Ideal.span {(g k n d q) ^ d - 1, h k n d q} ≤ J_left :=
      Ideal.span_le.mpr fun a ha ↦ TwoSidedIdeal.subset_span ha
    intro x hx; rw [mem_killingRadicalTwoSidedIdeal_iff, killingRadical_eq_span n d q hnd,
      Submodule.restrictScalars_mem] at hx; exact hle hx
  · rw [TwoSidedIdeal.span_le]
    rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, mem_killingRadicalTwoSidedIdeal_iff]
    · exact g_pow_d_sub_one_mem_killingRadical n d q
    · exact h_mem_killingRadical n d q

/-- Whenever $n d \neq 0$ in $k$, $\dim_k((H_{n, d})^\perp) = (n - 1) d$. -/
theorem finrank_killingRadical (hnd : ((n * d : ℕ) : k) ≠ 0) :
    Module.finrank k (killingRadical k (GenTaft k n d q)) = (n - 1) * d := by
  have hker_eq : killingRadical k (GenTaft k n d q) =
      LinearMap.ker (residueSumMap (k := k) (n := n) (d := d) (q := q)) :=
    le_antisymm (killingRadical_le_ker_residueSumMap n d q hnd)
      ((ker_residueSumMap_le_span n d q).trans (span_le_killingRadical n d q))
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (residueSumMap (k := k) (n := n) (d := d) (q := q))
  rw [LinearMap.range_eq_top.mpr residueSumMap_surjective, finrank_top, ← hker_eq, finrank_eq,
    Module.finrank_pi, ZMod.card] at hrn
  have hsub : (n - 1) * d + d = n * d := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (NeZero.pos n))]
  omega
end KillingRadical
end GenTaft

section NonTaftWitness
local instance instFactTwoDvdFour : Fact (2 ∣ 4) := ⟨⟨2, rfl⟩⟩
local instance instFactPrimRootNegOneRat : Fact (IsPrimitiveRoot (-1 : ℚ) 2) :=
  ⟨IsPrimitiveRoot.iff_def (-1 : ℚ) 2 |>.mpr ⟨by norm_num, fun l hl ↦ by
    rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, by ring⟩
    · rw [Odd.neg_one_pow ⟨m, rfl⟩] at hl; norm_num at hl⟩⟩

/-- Non-vacuity witness on the 8-dimensional generalized Taft algebra $H_{4, 2}(\mathbb{Q}, -1)$
($d = 2 < 4 = n$), verifying $\dim_{\mathbb{Q}}(H_{4, 2}) = 8$ and
$\dim_{\mathbb{Q}}((H_{4, 2})^\perp) = 6$. -/
theorem genTaft_four_two_rat_witness :
    Module.finrank ℚ (GenTaft ℚ 4 2 (-1)) = 8 ∧
      killingRadicalTwoSidedIdeal ℚ (GenTaft ℚ 4 2 (-1)) =
        TwoSidedIdeal.span {(GenTaft.g ℚ 4 2 (-1)) ^ 2 - 1, GenTaft.h ℚ 4 2 (-1)} ∧
      Module.finrank ℚ (killingRadical ℚ (GenTaft ℚ 4 2 (-1))) = 6 := by
  have hnd : ((4 * 2 : ℕ) : ℚ) ≠ 0 := by norm_num
  exact ⟨GenTaft.finrank_eq ℚ 4 2 (-1),
    GenTaft.killingRadicalTwoSidedIdeal_eq_span 4 2 (-1) hnd,
    GenTaft.finrank_killingRadical 4 2 (-1) hnd⟩
end NonTaftWitness
end Papers.arxiv_2201_10710
