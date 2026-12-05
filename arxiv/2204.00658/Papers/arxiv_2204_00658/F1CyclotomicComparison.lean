module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00658.F1Representations

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.TypeStar

/-!
# Cyclotomic $\mathbb{F}_{1^n}$ Comparison and Scalar Extension

This module formalizes the comparison between the cyclotomic monoid model
$X^{\mathbb{Z}/n\mathbb{Z}}$ and the category $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$,
including the non-isomorphism of $\mathrm{GL}_d$ for all $d \ge 1$ and $n \ge 2$, as well as
the scalar-extension comparison $R[X^{\mathbb{Z}/n\mathbb{Z}}] \simeq R[X]/(X^n - 1)$ showing
that the cyclotomic scalar extension to $\mathbb{F}_p$ is not a field for $n \ge 2$, under
standard Lean axioms.

## Main results

- `mulAut_cyclotomicMonoid_mulEquiv`, `glCyclotomicMonoid_mulEquiv`,
  `card_glCyclotomicMonoid`, `glF1Pow_mulEquiv`, `card_glF1Pow`,
  `card_glCyclotomicMonoid_ne_card_glF1Pow`,
  `not_nonempty_mulEquiv_glCyclotomicMonoid_glF1Pow`, `glF1PowRatFunc_mulEquiv`:
  comparison between the cyclotomic monoid $X^{\mathbb{Z}/n\mathbb{Z}}$ and the category
  $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ for all $d \ge 1$ and $n \ge 2$.
- `cyclotomicMonoidAlgebra_algEquiv`, `not_isDomain_cyclotomicMonoidAlgebra`,
  `not_isField_cyclotomicMonoidAlgebra`, `not_isField_polynomial_quotient_X_pow_sub_one`,
  `not_nonempty_ringEquiv_cyclotomicMonoidAlgebra_field`,
  `not_nonempty_ringEquiv_polynomial_quotient_field`:
  canonical isomorphism $R[X^{\mathbb{Z}/n\mathbb{Z}}] \simeq_R R[X]/(X^n - 1)$ and proof that
  neither ring is a domain or field for $n \ge 2$ (in particular, $\mathbb{F}_p[X]/(X^n - 1)$ is
  not isomorphic to any field $\mathbb{F}_{p^n}$).
- `f1CyclotomicComparison_nonvacuity`:
  unconditional non-degenerate witness at $n = 3$, $d = 2$, $p = 5$.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`):
  Appendix A.2 (`app:f1-galois`, lines 1184--1244).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_00658

open CategoryTheory

universe u

private theorem card_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem pfun_comp_lift {α β γ : Type*} (f : β → γ) (g : α → β) :
    (PFun.lift f).comp (PFun.lift g) = PFun.lift (f ∘ g) := by
  funext x
  exact Part.bind_some (g x) (fun y ↦ Part.some (f y))

/-- The monoid automorphism group of the cyclotomic model $X^{\mathbb{Z}/n\mathbb{Z}}$ is
isomorphic to $(\mathbb{Z}/n\mathbb{Z})^\times$. -/
def mulAut_cyclotomicMonoid_mulEquiv (n : ℕ) :
    MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ :=
  (MulAutMultiplicative (ZMod n)).trans
    (AddEquiv.toMultiplicativeLeft (ZMod.AddAutEquivUnits n))

/-- Over the cyclotomic monoid $X^{\mathbb{Z}/n\mathbb{Z}}$,
$\mathrm{Aut}(M^{\oplus d}) \simeq (\mathbb{Z}/n\mathbb{Z})^d \rtimes \mathfrak{S}_d$. -/
def glCyclotomicMonoid_mulEquiv (n d : ℕ) :
    MonoidModuleAut (Multiplicative (ZMod n)) d ≃*
      (Fin d → Multiplicative (ZMod n)) ⋊[permAction (Multiplicative (ZMod n)) d]
        Equiv.Perm (Fin d) :=
  freeGroupModuleAut_mulEquiv_semidirectProduct (Multiplicative (ZMod n)) d

/-- Cardinality of $\mathrm{GL}_d$ over the cyclotomic monoid $X^{\mathbb{Z}/n\mathbb{Z}}$:
$d! \cdot n^d$. -/
theorem card_glCyclotomicMonoid (n d : ℕ) [NeZero n] :
    Nat.card (MonoidModuleAut (Multiplicative (ZMod n)) d) = d.factorial * n ^ d := by
  rw [Nat.card_congr (glCyclotomicMonoid_mulEquiv n d).toEquiv, SemidirectProduct.card,
    Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin, card_perm_fin, mul_comm]

/-! ### $\mathrm{GL}_d(\mathbb{F}_{1^n})$ and $\mathrm{GL}_d(\mathbb{F}_{1^n}(X))$ -/

private def vectF1Pow_isoAt {n : ℕ} [NeZero n] {V W : VectF1Pow.{u} n}
    (e : V ≅ W) (i : ZMod n) : VectF1.of V.carrier ≅ VectF1.of W.carrier where
  hom := ⟨e.hom.component i⟩
  inv := ⟨e.inv.component i⟩
  hom_inv_id := VectF1.hom_ext (congrFun (congrArg VectF1Pow.Hom.component e.hom_inv_id) i)
  inv_hom_id := VectF1.hom_ext (congrFun (congrArg VectF1Pow.Hom.component e.inv_hom_id) i)

/-- Isomorphisms in $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ correspond bijectively to
$\mathbb{Z}/n\mathbb{Z}$-indexed tuples of bijections between the underlying sets. -/
def vectF1Pow_isoEquiv {n : ℕ} [NeZero n] (V W : VectF1Pow.{u} n) :
    (V ≅ W) ≃ (ZMod n → (V.carrier ≃ W.carrier)) where
  toFun e i :=
    vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of W.carrier) (vectF1Pow_isoAt e i)
  invFun σ :=
    { hom := ⟨fun i ↦ PFun.lift (σ i)⟩
      inv := ⟨fun i ↦ PFun.lift (σ i).symm⟩
      hom_inv_id := VectF1Pow.hom_ext <| funext fun i ↦ by
        rw [VectF1Pow.comp_component, VectF1Pow.id_component, pfun_comp_lift]
        exact congrArg PFun.lift (funext (σ i).symm_apply_apply)
      inv_hom_id := VectF1Pow.hom_ext <| funext fun i ↦ by
        rw [VectF1Pow.comp_component, VectF1Pow.id_component, pfun_comp_lift]
        exact congrArg PFun.lift (funext (σ i).apply_symm_apply) }
  left_inv e := Iso.ext <| VectF1Pow.hom_ext <| funext fun i ↦ by
    dsimp only
    have hi := congrArg (fun iso ↦ iso.hom.toFun) <|
      (vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of W.carrier)).left_inv
        (vectF1Pow_isoAt e i)
    dsimp only [Equiv.invFun_as_coe, Equiv.toFun_as_coe] at hi
    rw [vectF1_isoEquiv_symm_hom, VectF1.ofFun_toFun] at hi
    exact hi
  right_inv σ := funext fun i ↦ by
    dsimp only
    have hEq :
        vectF1Pow_isoAt
          ({ hom := ⟨fun j ↦ PFun.lift (σ j)⟩
             inv := ⟨fun j ↦ PFun.lift (σ j).symm⟩
             hom_inv_id := VectF1Pow.hom_ext <| funext fun j ↦ by
               rw [VectF1Pow.comp_component, VectF1Pow.id_component, pfun_comp_lift]
               exact congrArg PFun.lift (funext (σ j).symm_apply_apply)
             inv_hom_id := VectF1Pow.hom_ext <| funext fun j ↦ by
               rw [VectF1Pow.comp_component, VectF1Pow.id_component, pfun_comp_lift]
               exact congrArg PFun.lift (funext (σ j).apply_symm_apply) } : V ≅ W) i =
          (vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of W.carrier)).symm (σ i) :=
      Iso.ext <| VectF1.hom_ext (by
        rw [vectF1_isoEquiv_symm_hom, VectF1.ofFun_toFun]
        rfl)
    rw [hEq]
    exact (vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of W.carrier)).right_inv (σ i)

/-- The $i$-th component of the forward morphism induced by a tuple of bijections in `VectF1Pow`. -/
@[simp]
theorem vectF1Pow_isoEquiv_symm_hom_component {n : ℕ} [NeZero n] {V W : VectF1Pow.{u} n}
    (σ : ZMod n → (V.carrier ≃ W.carrier)) (i : ZMod n) :
    ((vectF1Pow_isoEquiv V W).symm σ).hom.component i = PFun.lift (σ i) := by
  rfl

/-- The automorphism group of an object $V$ in $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ is
isomorphic to $(\mathrm{Perm}\, V)^{\mathbb{Z}/n\mathbb{Z}}$. -/
def vectF1Pow_autMulEquiv {n : ℕ} [NeZero n] (V : VectF1Pow.{u} n) :
    CategoryTheory.Aut V ≃* (ZMod n → Equiv.Perm V.carrier) :=
  ({ toEquiv := (Aut.isoEquiv.trans (vectF1Pow_isoEquiv V V)).symm
     map_mul' := fun σ τ ↦ Aut.ext <| Iso.ext <| VectF1Pow.hom_ext <| funext fun i ↦ by
       simp only [Equiv.toFun_as_coe, Equiv.symm_trans_apply, Aut.mul_asIso, Iso.trans_hom,
         VectF1Pow.comp_component]
       change ((vectF1Pow_isoEquiv V V).symm (σ * τ)).hom.component i =
         (((vectF1Pow_isoEquiv V V).symm σ).hom.component i).comp
           (((vectF1Pow_isoEquiv V V).symm τ).hom.component i)
       simp only [vectF1Pow_isoEquiv_symm_hom_component, pfun_comp_lift]
       rfl } :
      (ZMod n → Equiv.Perm V.carrier) ≃* CategoryTheory.Aut V).symm

/-- For the standard $d$-dimensional $\mathbb{F}_{1^n}$-vector space,
$\mathrm{GL}_d(\mathbb{F}_{1^n}) \simeq \mathfrak{S}_d^{\mathbb{Z}/n\mathbb{Z}}$. -/
def glF1Pow_mulEquiv (n d : ℕ) [NeZero n] :
    CategoryTheory.Aut (VectF1Pow.stdSpace n d) ≃* (ZMod n → Equiv.Perm (Fin d)) :=
  vectF1Pow_autMulEquiv (VectF1Pow.stdSpace n d)

/-- Cardinality of $\mathrm{GL}_d(\mathbb{F}_{1^n})$: $(d!)^n$. -/
theorem card_glF1Pow (n d : ℕ) [NeZero n] :
    Nat.card (CategoryTheory.Aut (VectF1Pow.stdSpace n d)) = d.factorial ^ n := by
  rw [Nat.card_congr (glF1Pow_mulEquiv n d).toEquiv, Nat.card_fun, card_perm_fin,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Concrete cardinality for $d = 2, n = 2$ over the cyclotomic monoid:
$|\mathfrak{S}_2 \ltimes (\mathbb{Z}/2\mathbb{Z})^2| = 8$. -/
theorem card_glCyclotomicMonoid_two_two :
    Nat.card (MonoidModuleAut (Multiplicative (ZMod 2)) 2) = 8 := by
  rw [card_glCyclotomicMonoid]
  norm_num

/-- Concrete cardinality for $d = 2, n = 2$ in $\mathbb{F}_{1^2}\text{-}\mathbf{Vect}$:
$|\mathrm{GL}_2(\mathbb{F}_{1^2})| = |\mathfrak{S}_2^2| = 4$. -/
theorem card_glF1Pow_two_two :
    Nat.card (CategoryTheory.Aut (VectF1Pow.stdSpace 2 2)) = 4 := by
  rw [card_glF1Pow]
  norm_num

private theorem factorial_factorization_eq_one_of_lt_two_mul {p m : ℕ} (hp : p.Prime)
    (hpm : p ≤ m) (hmp : m < 2 * p) : m.factorial.factorization p = 1 := by
  induction m, hpm using Nat.le_induction with
  | base =>
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    have hfac : p.factorial = p * (p - 1).factorial := by
      conv_lhs => rw [hp1, Nat.factorial_succ, ← hp1]
    have hndvd : ¬ p ∣ (p - 1).factorial := by
      rw [hp.dvd_factorial]
      omega
    rw [hfac, Nat.factorization_mul hp.ne_zero (Nat.factorial_ne_zero _), Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  | succ k hpk ih =>
    have hklt : k < 2 * p := by omega
    have hndvd : ¬ p ∣ (k + 1) := by
      rintro ⟨q, hq⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · nlinarith
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add, ih hklt]

/-- For every $d \ge 1$ and $n \ge 2$, the cyclotomic monoid automorphism group
$\mathfrak{S}_d \ltimes (\mathbb{Z}/n\mathbb{Z})^d$ and $\mathrm{GL}_d(\mathbb{F}_{1^n}) \simeq
\mathfrak{S}_d^n$ have different cardinalities ($d! \cdot n^d \ne (d!)^n$). -/
theorem card_glCyclotomicMonoid_ne_card_glF1Pow (n d : ℕ) [NeZero n] (hn : 2 ≤ n) (hd : 1 ≤ d) :
    Nat.card (MonoidModuleAut (Multiplicative (ZMod n)) d) ≠
      Nat.card (CategoryTheory.Aut (VectF1Pow.stdSpace n d)) := by
  rw [card_glCyclotomicMonoid, card_glF1Pow]
  intro heq
  by_cases hd1 : d = 1
  · subst hd1
    simp only [Nat.factorial_one, one_mul, pow_one, one_pow] at heq
    omega
  · have hd2 : 2 ≤ d := by omega
    have hsplit : d.factorial ^ n = d.factorial * d.factorial ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    rw [hsplit] at heq
    have hpow : n ^ d = d.factorial ^ (n - 1) :=
      Nat.mul_left_cancel (Nat.factorial_pos d) heq
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
    have hpd : p ≤ d := by omega
    have hdp : d < 2 * p := by omega
    have hfac : d.factorial.factorization p = 1 :=
      factorial_factorization_eq_one_of_lt_two_mul hp hpd hdp
    have hfp := congrArg (fun x : ℕ ↦ x.factorization p) hpow
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hfac,
      mul_one] at hfp
    set k : ℕ := n.factorization p
    have hkn : n - 1 = d * k := hfp.symm
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · simp only [mul_zero] at hkn; omega
      · omega
    have hpow' : n ^ d = (d.factorial ^ k) ^ d := by
      rw [hpow, hkn, mul_comm, pow_mul]
    have hn_eq : n = d.factorial ^ k :=
      Nat.pow_left_injective (by omega : d ≠ 0) hpow'
    have hd_dvd_n : d ∣ n := by
      rw [hn_eq]
      exact (Nat.dvd_factorial (by omega) le_rfl).trans (dvd_pow_self _ (by omega))
    have hd_dvd_sub : d ∣ n - 1 := ⟨k, hkn⟩
    have hd_dvd_one : d ∣ 1 := by
      have hsum : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hd_dvd_sub).mp (hsum ▸ hd_dvd_n)
    have hle1 : d ≤ 1 := Nat.le_of_dvd one_pos hd_dvd_one
    omega

/-- Consequently, for every $d \ge 1$ and $n \ge 2$, the cyclotomic $\mathrm{GL}_d$ is not
isomorphic as a group to $\mathrm{GL}_d(\mathbb{F}_{1^n})$. -/
theorem not_nonempty_mulEquiv_glCyclotomicMonoid_glF1Pow (n d : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hd : 1 ≤ d) :
    ¬ Nonempty (MonoidModuleAut (Multiplicative (ZMod n)) d ≃*
      CategoryTheory.Aut (VectF1Pow.stdSpace n d)) := by
  rintro ⟨e⟩
  exact card_glCyclotomicMonoid_ne_card_glF1Pow n d hn hd (Nat.card_congr e.toEquiv)

/-- For $\mathbb{F}_{1^n}(X)$, the $n$-tuple automorphism group is isomorphic to
$(\mathbb{Z}^d \rtimes \mathfrak{S}_d)^{\mathbb{Z}/n\mathbb{Z}}$. -/
def glF1PowRatFunc_mulEquiv (n d : ℕ) :
    (ZMod n → MonoidModuleAut (Multiplicative ℤ) d) ≃*
      (ZMod n → (Fin d → Multiplicative ℤ) ⋊[permAction (Multiplicative ℤ) d]
        Equiv.Perm (Fin d)) :=
  MulEquiv.piCongrRight fun _ ↦ glF1RatFunc_mulEquiv d

/-! ### Cyclotomic scalar extension $R[X^{\mathbb{Z}/n\mathbb{Z}}] \simeq R[X]/(X^n - 1)$ -/

private theorem quotient_mk_X_pow_eq_one (R : Type*) [CommRing R] (n : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1}) Polynomial.X) ^ n =
      1 := by
  have hmem : (Polynomial.X : Polynomial R) ^ n - 1 ∈
      Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1} :=
    Ideal.mem_span_singleton_self _
  have hzero : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1})
      ((Polynomial.X : Polynomial R) ^ n - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow, map_one, sub_eq_zero] at hzero
  exact hzero

private theorem pow_mod_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) (k : ℕ) : x ^ (k % n) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hx, one_pow, one_mul]

private noncomputable def cyclotomicMonoidToQuotientHom (R : Type*) [CommRing R] (n : ℕ)
    [NeZero n] :
    Multiplicative (ZMod n) →*
      Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1} where
  toFun g :=
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1}) Polynomial.X) ^
      (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change _ ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val = _
    rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one (quotient_mk_X_pow_eq_one R n), pow_add]

private theorem single_ofAdd_one_pow (R : Type*) [CommRing R] (n k : ℕ) :
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R)) ^ k =
      MonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod n)) (1 : R) := by
  induction k with
  | zero =>
    simp [MonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Nat.cast_succ]

private noncomputable def cyclotomicMonoidAlgebraToQuotient (R : Type*) [CommRing R] (n : ℕ)
    [NeZero n] :
    MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R]
      Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1} :=
  MonoidAlgebra.lift R _ (Multiplicative (ZMod n)) (cyclotomicMonoidToQuotientHom R n)

private noncomputable def quotientToCyclotomicMonoidAlgebra (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1} →ₐ[R]
      MonoidAlgebra R (Multiplicative (ZMod n)) :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1})
    (Polynomial.aeval (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R)))
    (fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul, map_sub, map_pow, Polynomial.aeval_X,
        single_ofAdd_one_pow, ZMod.natCast_self, ofAdd_zero, map_one, ← MonoidAlgebra.one_def,
        sub_self, zero_mul])

private theorem quotientToCyclotomicMonoidAlgebra_mk_X (R : Type*) [CommRing R] (n : ℕ) :
    quotientToCyclotomicMonoidAlgebra R n
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1}) Polynomial.X) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R) := by
  exact Polynomial.aeval_X (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R))

/-- Canonical $R$-algebra isomorphism
$R[X^{\mathbb{Z}/n\mathbb{Z}}] \simeq_R R[X]/(X^n - 1)$ realizing the scalar extension
$\mathbb{F}_{1^n}^{\mathrm{cyc}} \otimes_{\mathbb{F}_1} R = R[X]/(X^n - 1)$. -/
noncomputable def cyclotomicMonoidAlgebra_algEquiv (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    MonoidAlgebra R (Multiplicative (ZMod n)) ≃ₐ[R]
      Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1} :=
  AlgEquiv.ofAlgHom (cyclotomicMonoidAlgebraToQuotient R n)
    (quotientToCyclotomicMonoidAlgebra R n)
    (by
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change cyclotomicMonoidAlgebraToQuotient R n
          (quotientToCyclotomicMonoidAlgebra R n
            (Ideal.Quotient.mk _ Polynomial.X)) = _
      rw [quotientToCyclotomicMonoidAlgebra_mk_X]
      simp only [cyclotomicMonoidAlgebraToQuotient, MonoidAlgebra.lift_single, one_smul,
        cyclotomicMonoidToQuotientHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      by_cases hn1 : n = 1
      · subst hn1
        have hx1 :
            Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 1 - 1}) Polynomial.X =
              1 :=
          (pow_one _).symm.trans (quotient_mk_X_pow_eq_one R 1)
        rw [hx1, one_pow]
      · rw [ZMod.val_one'' hn1, pow_one])
    (by
      apply MonoidAlgebra.algHom_ext
      · intro g
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change quotientToCyclotomicMonoidAlgebra R n
            (cyclotomicMonoidAlgebraToQuotient R n (MonoidAlgebra.single g 1)) =
          MonoidAlgebra.single g 1
        simp only [cyclotomicMonoidAlgebraToQuotient, MonoidAlgebra.lift_single, one_smul,
          cyclotomicMonoidToQuotientHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_pow, quotientToCyclotomicMonoidAlgebra_mk_X, single_ofAdd_one_pow,
          ZMod.natCast_zmod_val, ofAdd_toAdd]
      · ext)

/-- Evaluation of `cyclotomicMonoidAlgebra_algEquiv` on a basis monomial. -/
@[simp]
theorem cyclotomicMonoidAlgebra_algEquiv_single (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (a : ZMod n) (r : R) :
    cyclotomicMonoidAlgebra_algEquiv R n (MonoidAlgebra.single (Multiplicative.ofAdd a) r) =
      r • (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1}) Polynomial.X) ^
        a.val := by
  change cyclotomicMonoidAlgebraToQuotient R n (MonoidAlgebra.single (Multiplicative.ofAdd a) r) = _
  simp only [cyclotomicMonoidAlgebraToQuotient, MonoidAlgebra.lift_single]
  rfl

/-- Evaluation of the inverse of `cyclotomicMonoidAlgebra_algEquiv` on the class of `X`. -/
@[simp]
theorem cyclotomicMonoidAlgebra_algEquiv_symm_mk_X (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (cyclotomicMonoidAlgebra_algEquiv R n).symm
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1}) Polynomial.X) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R) :=
  quotientToCyclotomicMonoidAlgebra_mk_X R n

/-- For any nontrivial commutative ring $R$ and $n \ge 2$, the cyclotomic monoid algebra
$R[X^{\mathbb{Z}/n\mathbb{Z}}]$ has zero divisors $(X - 1)(1 + X + \dots + X^{n-1}) = 0$ and is
therefore not an integral domain. -/
theorem not_isDomain_cyclotomicMonoidAlgebra (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ IsDomain (MonoidAlgebra R (Multiplicative (ZMod n))) := by
  intro hdom
  let a : MonoidAlgebra R (Multiplicative (ZMod n)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R) -
      MonoidAlgebra.single (1 : Multiplicative (ZMod n)) (1 : R)
  let b : MonoidAlgebra R (Multiplicative (ZMod n)) :=
    ∑ i : ZMod n, MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : R)
  have h10 : (1 : ZMod n) ≠ 0 := by
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  have ha : a ≠ 0 := by
    intro h0
    have heval := congrArg (fun f : MonoidAlgebra R (Multiplicative (ZMod n)) ↦
      f.coeff (Multiplicative.ofAdd (1 : ZMod n))) h0
    have hne : (1 : Multiplicative (ZMod n)) ≠ Multiplicative.ofAdd (1 : ZMod n) := by
      intro heq
      exact h10 (congrArg Multiplicative.toAdd heq).symm
    simp only [a, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ite_true, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_zero,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at heval
    exact one_ne_zero heval
  have hb : b ≠ 0 := by
    intro h0
    have heval := congrArg (fun f : MonoidAlgebra R (Multiplicative (ZMod n)) ↦
      Finsupp.applyAddHom (Multiplicative.ofAdd (0 : ZMod n)) f.coeff) h0
    simp only [b, MonoidAlgebra.coeff_sum, map_sum, Finsupp.applyAddHom_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at heval
    have hsum : (∑ i : ZMod n,
        if Multiplicative.ofAdd i = Multiplicative.ofAdd (0 : ZMod n) then (1 : R) else 0) =
        (1 : R) := by
      rw [Finset.sum_eq_single (0 : ZMod n)]
      · simp
      · intro i _ hi
        rw [ite_eq_right_iff]
        intro h
        exact absurd (congrArg Multiplicative.toAdd h) hi
      · intro h0'
        exact absurd (Finset.mem_univ (0 : ZMod n)) h0'
    rw [hsum] at heval
    exact one_ne_zero heval
  have hab : a * b = 0 := by
    have hshift :
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R) * b = b := by
      simp only [b, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
      exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod n))
        (fun i : ZMod n ↦ MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : R))
    have hone : MonoidAlgebra.single (1 : Multiplicative (ZMod n)) (1 : R) * b = b := by
      rw [← MonoidAlgebra.one_def, one_mul]
    simp only [a, sub_mul, hshift, hone, sub_self]
  rcases mul_eq_zero.mp hab with h | h
  · exact ha h
  · exact hb h

/-- For any nontrivial commutative ring $R$ and $n \ge 2$, the cyclotomic monoid algebra
$R[X^{\mathbb{Z}/n\mathbb{Z}}]$ is not a field. -/
theorem not_isField_cyclotomicMonoidAlgebra (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ IsField (MonoidAlgebra R (Multiplicative (ZMod n))) := by
  intro hf
  let _ : Field (MonoidAlgebra R (Multiplicative (ZMod n))) := hf.toField
  exact not_isDomain_cyclotomicMonoidAlgebra R n hn inferInstance

/-- For any nontrivial commutative ring $R$ and $n \ge 2$, the quotient ring $R[X]/(X^n - 1)$ is
not a field. -/
theorem not_isField_polynomial_quotient_X_pow_sub_one (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ IsField (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1}) := by
  intro hf
  let _ : Field (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n - 1}) := hf.toField
  have hdom : IsDomain (MonoidAlgebra R (Multiplicative (ZMod n))) :=
    (MulEquiv.isDomain_iff (cyclotomicMonoidAlgebra_algEquiv R n).toMulEquiv).mpr inferInstance
  exact not_isDomain_cyclotomicMonoidAlgebra R n hn hdom

/-- For any prime $p$, integer $n \ge 2$, and field $F$ (in particular $F = \mathbb{F}_{p^n}$),
the cyclotomic monoid algebra $\mathbb{F}_p[X^{\mathbb{Z}/n\mathbb{Z}}]$ is not ring-isomorphic
to $F$. -/
theorem not_nonempty_ringEquiv_cyclotomicMonoidAlgebra_field (p n : ℕ) [Fact p.Prime] [NeZero n]
    (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬ Nonempty (MonoidAlgebra (ZMod p) (Multiplicative (ZMod n)) ≃+* F) := by
  rintro ⟨e⟩
  have _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out (p := p.Prime)).ne_one
  exact not_isDomain_cyclotomicMonoidAlgebra (ZMod p) n hn
    ((MulEquiv.isDomain_iff e.toMulEquiv).mpr inferInstance)

/-- For any prime $p$, integer $n \ge 2$, and field $F$ (in particular $F = \mathbb{F}_{p^n}$),
the quotient ring $\mathbb{F}_p[X]/(X^n - 1)$ is not ring-isomorphic to $F$. -/
theorem not_nonempty_ringEquiv_polynomial_quotient_field (p n : ℕ) [Fact p.Prime] [NeZero n]
    (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬ Nonempty ((Polynomial (ZMod p) ⧸
      Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ n - 1}) ≃+* F) := by
  rintro ⟨e⟩
  exact not_nonempty_ringEquiv_cyclotomicMonoidAlgebra_field p n hn F
    ⟨(cyclotomicMonoidAlgebra_algEquiv (ZMod p) n).toRingEquiv.trans e⟩

/-- Unconditional non-degenerate witness for the cyclotomic comparison theorems at
$n = 3$, $d = 2$, $p = 5$: $|\mathrm{Aut}(M^{\oplus 2})| = 18 \ne 8 =
|\mathrm{GL}_2(\mathbb{F}_{1^3})|$,
the two groups are non-isomorphic, and neither $\mathbb{F}_5[X^{\mathbb{Z}/3\mathbb{Z}}]$ nor
$\mathbb{F}_5[X]/(X^3 - 1)$ is isomorphic to any field. -/
theorem f1CyclotomicComparison_nonvacuity :
    Nat.card (MonoidModuleAut (Multiplicative (ZMod 3)) 2) = 18 ∧
      Nat.card (CategoryTheory.Aut (VectF1Pow.stdSpace 3 2)) = 8 ∧
      ¬ Nonempty (MonoidModuleAut (Multiplicative (ZMod 3)) 2 ≃*
        CategoryTheory.Aut (VectF1Pow.stdSpace 3 2)) ∧
      (∀ (F : Type) [Field F],
        ¬ Nonempty (MonoidAlgebra (ZMod 5) (Multiplicative (ZMod 3)) ≃+* F)) ∧
      (∀ (F : Type) [Field F],
        ¬ Nonempty ((Polynomial (ZMod 5) ⧸
          Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) ^ 3 - 1}) ≃+* F)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_glCyclotomicMonoid]
    norm_num
  · rw [card_glF1Pow]
    norm_num
  · exact not_nonempty_mulEquiv_glCyclotomicMonoid_glF1Pow 3 2 (by decide) (by decide)
  · intro F _
    exact not_nonempty_ringEquiv_cyclotomicMonoidAlgebra_field 5 3 (by decide) F
  · intro F _
    exact not_nonempty_ringEquiv_polynomial_quotient_field 5 3 (by decide) F

end Papers.arxiv_2204_00658
