module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, "A cohomological study of
   modified Rota-Baxter algebras", arXiv:2207.02273, https://arxiv.org/abs/2207.02273. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02273.Cohomology

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Bridge Between Rota–Baxter and Modified Rota–Baxter Cohomology

This module formalizes Section 3 Part 2 ("A relation with the cohomology of Rota-Baxter
algebras") of Apurba Das, *A cohomological study of modified Rota-Baxter algebras*
(`arXiv:2207.02273v1`, lines 665–712), under standard Lean axioms:

1. **Induced algebra $A_P$ and bimodule $\overline{M}$** (`main.tex`, lines 667–677):
   `rbaInducedMul`, `RBInducedAlgebra`, `toRBInduced`, `rbaInducedOp`,
   `RotaBaxterBimodule.inducedBimoduleBar`, `RotaBaxterBimodule.toInducedBar`.
2. **Induced Hochschild complex and cochain map $\Phi^\bullet$** (`main.tex`, lines 686–692):
   `rbaInducedCochainEquiv`, `rbaInducedDiff`, `rbaInducedDiff_comp_self`, `rbaSubst`,
   `compRbaSubst`, `phiMap`, `rbaInducedDiff_phiMap`.
3. **Rota–Baxter cochain complex and cohomology** (`main.tex`, lines 677–693):
   `RBACochain`, `rbaDiff`, `rbaDiff_comp_self`, `rbaCocycles`, `rbaCoboundaries`, `HRBA`,
   `rbaComplex`, `rbaComplexHomologyEquiv`.
4. **Bridge identities and cohomology isomorphism** (`main.tex`, lines 665, 697–712):
   over any commutative ring $k$ with $R = \lambda\,\mathrm{id}_A + 2P$,
   $S = \lambda\,\mathrm{id}_M + 2Q$, and $\kappa = -\lambda^2$, we prove
   $\widetilde{\delta}_{\mathrm{Hoch}}^n = 2 \cdot \overline{\delta}_{\mathrm{Hoch}}^n$,
   $\Psi^n_{R, S} = 2^n \cdot \Phi^n_{P, Q}$, and that $\Theta_0(u) = u$,
   $\Theta_{n+1}(f, g) = (f, 2^n g)$ is a cochain map; over a field of characteristic $0$,
   $\Theta_\bullet$ induces `HRBA P M n ≃ₗ[k] HmRBA ... n` and `rbaComplexHomologyIsoMRBA`.
5. **Source erratum counterexamples** (`main.tex`, lines 708–709; see
   `README.md#formalization-notes`): `thetaMapLit` encodes $\Theta_0^{\mathrm{lit}}(u) = u/2$,
   $\Theta_m^{\mathrm{lit}}(f, g) = (f, 2^{m-2} g)$, and `thetaMapLit_not_cochainMap_rat` and
   `thetaMapLit_not_cochainMap_deg_one_rat` refute its cochain-map property at $n = 0, 1$.
-/

public section

namespace Papers.arxiv_2207_02273

open CategoryTheory

universe u v w

/-! ### Induced associative algebra $A_P$ and induced bimodule $\overline{M}$ -/

section InducedRBAlgebra

section InducedMulSemiring

variable {k : Type u} {A : Type v} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- Induced $k$-bilinear multiplication $a *_P b = P(a) b + a P(b) + \lambda (a b)$ associated to
a linear map $P : A \to_k A$ and weight $\lambda \in k$. -/
def rbaInducedMul (lam : k) (P : A →ₗ[k] A) : A →ₗ[k] A →ₗ[k] A :=
  LinearMap.mk₂ k (fun a b ↦ P a * b + a * P b + lam • (a * b))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, smul_add]; ac_rfl)
    (fun c _ _ ↦ by simp only [map_smul, smul_mul_assoc, smul_add, smul_comm c lam])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, smul_add]; ac_rfl)
    (fun c _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_add, smul_comm c lam])

lemma rbaInducedMul_def (lam : k) (P : A →ₗ[k] A) :
    rbaInducedMul lam P = LinearMap.mk₂ k (fun a b ↦ P a * b + a * P b + lam • (a * b))
      (fun _ _ _ ↦ by simp only [map_add, add_mul, smul_add]; ac_rfl)
      (fun c _ _ ↦ by simp only [map_smul, smul_mul_assoc, smul_add, smul_comm c lam])
      (fun _ _ _ ↦ by simp only [map_add, mul_add, smul_add]; ac_rfl)
      (fun c _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_add, smul_comm c lam]) := by rfl

@[simp, grind =]
lemma rbaInducedMul_apply (lam : k) (P : A →ₗ[k] A) (a b : A) :
    rbaInducedMul lam P a b = P a * b + a * P b + lam • (a * b) := by rfl

/-- For a Rota–Baxter operator $P$ of weight $\lambda$, $P(a *_P b) = P(a) P(b)$. -/
theorem map_rbaInducedMul {lam : k} {P : A →ₗ[k] A}
    (hP : _root_.IsRotaBaxterOperator lam P) (a b : A) :
    P (rbaInducedMul lam P a b) = P a * P b := (hP.map_mul_map a b).symm

/-- Associativity of the induced multiplication $a *_P b = P(a) b + a P(b) + \lambda (a b)$. -/
theorem rbaInducedMul_assoc {lam : k} {P : A →ₗ[k] A}
    (hP : _root_.IsRotaBaxterOperator lam P) (a b c : A) :
    rbaInducedMul lam P (rbaInducedMul lam P a b) c =
      rbaInducedMul lam P a (rbaInducedMul lam P b c) := by
  simp only [rbaInducedMul_apply, ← hP.map_mul_map, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_add, mul_assoc]; ac_rfl

/-- $P$ remains a Rota–Baxter operator of weight $\lambda$ with respect to $*_P$. -/
theorem rbaInducedMul_self {lam : k} {P : A →ₗ[k] A}
    (hP : _root_.IsRotaBaxterOperator lam P) (a b : A) :
    rbaInducedMul lam P (P a) (P b) =
      P (rbaInducedMul lam P (P a) b + rbaInducedMul lam P a (P b) +
        lam • rbaInducedMul lam P a b) := by
  simp only [rbaInducedMul_apply, map_add, map_smul, hP.map_mul_map]

end InducedMulSemiring

section InducedCarrier

variable {k : Type u} {A : Type v} [CommRing k] [NonUnitalRing A] [Module k A] {lam : k}

/-- Carrier of the induced associative algebra $A_P$ equipped with
$a *_P b = P(a) b + a P(b) + \lambda (a b)$. -/
@[expose] def RBInducedAlgebra (_P : _root_.RotaBaxterOperator lam A) : Type v := A

instance instAddCommGroupRBInducedAlgebra (P : _root_.RotaBaxterOperator lam A) :
    AddCommGroup (RBInducedAlgebra P) := inferInstanceAs (AddCommGroup A)

instance instModuleRBInducedAlgebra (P : _root_.RotaBaxterOperator lam A) :
    Module k (RBInducedAlgebra P) := inferInstanceAs (Module k A)

/-- Canonical $k$-linear equivalence between $A$ and $A_P$. -/
def toRBInduced (P : _root_.RotaBaxterOperator lam A) : A ≃ₗ[k] RBInducedAlgebra P :=
  LinearEquiv.refl k A

@[grind =]
lemma toRBInduced_symm_toRBInduced (P : _root_.RotaBaxterOperator lam A) (a : A) :
    (toRBInduced P).symm (toRBInduced P a) = a := by rfl

@[grind =]
lemma toRBInduced_toRBInduced_symm (P : _root_.RotaBaxterOperator lam A)
    (x : RBInducedAlgebra P) : toRBInduced P ((toRBInduced P).symm x) = x := by rfl

variable [IsScalarTower k A A] [SMulCommClass k A A] (P : _root_.RotaBaxterOperator lam A)

instance instMulRBInducedAlgebra : Mul (RBInducedAlgebra P) where
  mul x y := toRBInduced P (rbaInducedMul lam P.toLinearMap
    ((toRBInduced P).symm x) ((toRBInduced P).symm y))

@[simp, grind =]
lemma toRBInduced_mul (a b : A) :
    toRBInduced P a * toRBInduced P b =
      toRBInduced P (P a * b + a * P b + lam • (a * b)) := by rfl

@[simp, grind =]
lemma toRBInduced_symm_mul (x y : RBInducedAlgebra P) :
    (toRBInduced P).symm (x * y) =
      P ((toRBInduced P).symm x) * (toRBInduced P).symm y +
        (toRBInduced P).symm x * P ((toRBInduced P).symm y) +
        lam • ((toRBInduced P).symm x * (toRBInduced P).symm y) := by rfl

instance instNonUnitalRingRBInducedAlgebra : NonUnitalRing (RBInducedAlgebra P) where
  __ := instAddCommGroupRBInducedAlgebra P
  __ := instModuleRBInducedAlgebra P
  __ := instMulRBInducedAlgebra P
  left_distrib _ _ _ := (toRBInduced P).symm.injective <| by
    simp only [map_add, toRBInduced_symm_mul, mul_add, smul_add]; abel
  right_distrib _ _ _ := (toRBInduced P).symm.injective <| by
    simp only [map_add, toRBInduced_symm_mul, add_mul, smul_add]; abel
  zero_mul _ := (toRBInduced P).symm.injective <| by simp [toRBInduced_symm_mul]
  mul_zero _ := (toRBInduced P).symm.injective <| by simp [toRBInduced_symm_mul]
  mul_assoc x y z := (toRBInduced P).symm.injective <| by
    simpa only [toRBInduced_symm_mul, rbaInducedMul_apply,
      _root_.RotaBaxterOperator.toLinearMap_apply] using
      rbaInducedMul_assoc P.isRotaBaxterOperator ((toRBInduced P).symm x) _ _

instance instIsScalarTowerRBInducedAlgebra :
    IsScalarTower k (RBInducedAlgebra P) (RBInducedAlgebra P) where
  smul_assoc c x y := (toRBInduced P).symm.injective <| by
    simp only [smul_eq_mul, toRBInduced_symm_mul, map_smul, smul_mul_assoc, smul_add,
      smul_comm c lam]

instance instSMulCommClassRBInducedAlgebra :
    SMulCommClass k (RBInducedAlgebra P) (RBInducedAlgebra P) where
  smul_comm c x y := (toRBInduced P).symm.injective <| by
    simp only [smul_eq_mul, toRBInduced_symm_mul, map_smul, mul_smul_comm, smul_add,
      smul_comm c lam]

/-- A Rota–Baxter operator $P$ of weight $\lambda$ on $A$ induces a Rota–Baxter operator of
weight $\lambda$ on the induced associative algebra $A_P$. -/
def rbaInducedOp : _root_.RotaBaxterOperator lam (RBInducedAlgebra P) :=
  _root_.RotaBaxterOperator.ofIsRotaBaxterOperator
    ((toRBInduced P).toLinearMap.comp (P.toLinearMap.comp (toRBInduced P).symm.toLinearMap))
    fun x y ↦ (toRBInduced P).symm.injective <| by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, toRBInduced_symm_toRBInduced,
        toRBInduced_symm_mul, map_add, map_smul, rbaInducedMul_apply,
        _root_.RotaBaxterOperator.toLinearMap_apply] using
        rbaInducedMul_self P.isRotaBaxterOperator ((toRBInduced P).symm x) _

@[simp, grind =]
lemma rbaInducedOp_toRBInduced (a : A) :
    rbaInducedOp P (toRBInduced P a) = toRBInduced P (P a) := by rfl

@[simp, grind =]
lemma toRBInduced_symm_rbaInducedOp (x : RBInducedAlgebra P) :
    (toRBInduced P).symm (rbaInducedOp P x) = P ((toRBInduced P).symm x) := by rfl

end InducedCarrier

namespace RotaBaxterBimodule

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M₀] [Module k M₀] {lam : k}

/-- Induced $A_P$-bimodule structure $\overline{M}$ on $M_0$ associated to $(M_0, Q)$ over
$(A, P)$, with $a \,\overline{\cdot}\, u = P(a) \cdot u - Q(a \cdot u)$ and
$u \,\overline{\cdot}\, a = u \cdot P(a) - Q(u \cdot a)$. -/
def inducedBimoduleBar (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    RotaBaxter.Bimodule k (RBInducedAlgebra P) M₀ where
  lsmul := LinearMap.mk₂ k (fun (x : RBInducedAlgebra P) (u : M₀) ↦
      M.lsmul (P ((toRBInduced P).symm x)) u - M.op (M.lsmul ((toRBInduced P).symm x) u))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_sub])
  rsmul := LinearMap.mk₂ k (fun (u : M₀) (x : RBInducedAlgebra P) ↦
      M.rsmul u (P ((toRBInduced P).symm x)) - M.op (M.rsmul u ((toRBInduced P).symm x)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_sub])
  lsmul_mul' x y u := by
    simp only [LinearMap.mk₂_apply, toRBInduced_symm_mul]
    set x' := (toRBInduced P).symm x; set y' := (toRBInduced P).symm y
    have hL := M.lsmul_op_eq x' (M.lsmul y' u)
    simp only [_root_.RotaBaxterOperator.toLinearMap_apply, map_add] at hL
    rw [← P.map_mul_map x' y']
    simp only [map_sub, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      M.lsmul_mul, hL]; abel
  rsmul_lsmul' x u y := by
    simp only [LinearMap.mk₂_apply]
    set x' := (toRBInduced P).symm x; set y' := (toRBInduced P).symm y
    have hR := M.op_rsmul_eq (M.lsmul x' u) y'; have hL := M.lsmul_op_eq x' (M.rsmul u y')
    simp only [_root_.RotaBaxterOperator.toLinearMap_apply, map_add] at hR hL
    simp only [map_sub, LinearMap.sub_apply, M.rsmul_lsmul, hR, hL]; abel
  rsmul_mul' u x y := by
    simp only [LinearMap.mk₂_apply, toRBInduced_symm_mul]
    set x' := (toRBInduced P).symm x; set y' := (toRBInduced P).symm y
    have hOp := M.op_rsmul_eq (M.rsmul u x') y'
    simp only [_root_.RotaBaxterOperator.toLinearMap_apply, map_add, M.rsmul_mul] at hOp
    rw [← P.map_mul_map x' y']
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, M.rsmul_mul, hOp]; abel

@[simp, grind =]
lemma inducedBimoduleBar_lsmul_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (x : RBInducedAlgebra P) (u : M₀) :
    (M.inducedBimoduleBar P).lsmul x u =
      M.lsmul (P ((toRBInduced P).symm x)) u - M.op (M.lsmul ((toRBInduced P).symm x) u) := by
  rfl

@[simp, grind =]
lemma inducedBimoduleBar_rsmul_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (u : M₀) (x : RBInducedAlgebra P) :
    (M.inducedBimoduleBar P).rsmul u x =
      M.rsmul u (P ((toRBInduced P).symm x)) - M.op (M.rsmul u ((toRBInduced P).symm x)) := by
  rfl

/-- Bundled Rota–Baxter bimodule $(\overline{M}, Q)$ over $(A_P, P)$. -/
def toInducedBar (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    RotaBaxterBimodule lam (rbaInducedOp P).toLinearMap M₀ where
  __ := M.inducedBimoduleBar P
  op := M.op
  lsmul_op_eq' x u := by
    simp only [inducedBimoduleBar_lsmul_apply, _root_.RotaBaxterOperator.toLinearMap_apply,
      toRBInduced_symm_rbaInducedOp]
    set x' := (toRBInduced P).symm x
    have h1 := M.lsmul_op_eq (P x') u; have h2 := M.lsmul_op_eq x' u
    simp only [_root_.RotaBaxterOperator.toLinearMap_apply] at h1 h2
    simp only [h1, h2, map_add, map_sub, map_smul, smul_sub]; abel
  op_rsmul_eq' u x := by
    simp only [inducedBimoduleBar_rsmul_apply, _root_.RotaBaxterOperator.toLinearMap_apply,
      toRBInduced_symm_rbaInducedOp]
    set x' := (toRBInduced P).symm x
    have h1 := M.op_rsmul_eq u (P x'); have h2 := M.op_rsmul_eq u x'
    simp only [_root_.RotaBaxterOperator.toLinearMap_apply] at h1 h2
    simp only [h1, h2, map_add, map_sub, map_smul, smul_sub]; abel

@[simp, grind =]
lemma toInducedBar_toBimodule (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (M.toInducedBar P).toBimodule = M.inducedBimoduleBar P := by rfl

@[simp, grind =]
lemma toInducedBar_op (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) : (M.toInducedBar P).op = M.op := by rfl

end RotaBaxterBimodule

end InducedRBAlgebra

/-! ### Induced Hochschild complex $\{C^\bullet(A_P, \overline{M}), \overline{\delta}\}$
and cochain morphism $\Phi^\bullet$ -/

section RBAInducedHochschildAndPhiMap

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M₀] [Module k M₀] {lam : k}

section PhiMapDefs

/-- Auxiliary tuple substitution: apply `P` on `i ∈ s` and keep `v i` untouched for `i ∉ s`. -/
def rbaSubst {n : ℕ} (P : A →ₗ[k] A) (s : Finset (Fin n)) (v : Fin n → A) (i : Fin n) : A :=
  if i ∈ s then P (v i) else v i

private lemma rbaSubst_eq {n : ℕ} (P : A →ₗ[k] A) (s : Finset (Fin n)) (v : Fin n → A)
    (i : Fin n) : rbaSubst P s v i = if i ∈ s then P (v i) else v i := by rfl

/-- Multilinear pull-back of `f : HochschildCochain k A M₀ n` along `rbaSubst P s`. -/
def compRbaSubst {n : ℕ} (P : A →ₗ[k] A) (s : Finset (Fin n)) :
    HochschildCochain k A M₀ n →ₗ[k] HochschildCochain k A M₀ n :=
  MultilinearMap.compLinearMapₗ (fun i ↦ if i ∈ s then P else LinearMap.id)

@[simp, grind =]
lemma compRbaSubst_apply {n : ℕ} (P : A →ₗ[k] A) (s : Finset (Fin n))
    (f : HochschildCochain k A M₀ n) (v : Fin n → A) :
    compRbaSubst (M₀ := M₀) P s f v = f (rbaSubst P s v) := by
  simp only [compRbaSubst, MultilinearMap.compLinearMapₗ_apply,
    MultilinearMap.compLinearMap_apply]
  congr 1; ext i; simp only [rbaSubst]; split_ifs <;> rfl

/-- The cochain morphism $\Phi^n : C^n(A, M) \to_k C^n(A_P, \overline{M})$:
$$\Phi^n(f)(a_1, \dots, a_n) = f(P(a_1), \dots, P(a_n)) -
\sum_{r=0}^{n-1} \lambda^{n-r-1} \sum_{1 \le i_1 < \dots < i_r \le n}
Q \circ f(a_1, \dots, P(a_{i_1}), \dots, P(a_{i_r}), \dots, a_n),$$
with $\Phi^0 = \mathrm{id}_M$ at $n = 0$. -/
def phiMap (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) :
    HochschildCochain k A M₀ n →ₗ[k] HochschildCochain k A M₀ n :=
  compRbaSubst P.toLinearMap Finset.univ -
    ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s ≠ Finset.univ),
      (lam ^ (n - s.card - 1)) •
        ((LinearMap.compMultilinearMapₗ k M.op).comp (compRbaSubst P.toLinearMap s))

lemma phiMap_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin n → A) :
    phiMap P M n f v =
      f (rbaSubst P.toLinearMap Finset.univ v) -
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s ≠ Finset.univ),
          (lam ^ (n - s.card - 1)) • M.op (f (rbaSubst P.toLinearMap s v)) := by
  simp only [phiMap, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.compMultilinearMapₗ_apply, LinearMap.compMultilinearMap_apply,
    sub_apply, sum_apply, smul_apply, compRbaSubst_apply]

private lemma phiMap_apply_sum (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin n → A) :
    phiMap P M n f v = ∑ s : Finset (Fin n),
      if s = Finset.univ then f (rbaSubst P.toLinearMap s v)
      else -((lam ^ (n - s.card - 1)) • M.op (f (rbaSubst P.toLinearMap s v))) := by
  rw [phiMap_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ),
    ite_eq_left (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ), sub_eq_add_neg,
    ← Finset.sum_neg_distrib, show Finset.univ.filter (fun s : Finset (Fin n) ↦ s ≠ Finset.univ) =
      Finset.univ.erase Finset.univ by ext s; simp [and_comm]]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun s hs ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hs).1).symm)

@[simp]
lemma phiMap_zero_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 0) (v : Fin 0 → A) : phiMap P M 0 f v = f v := by
  rw [phiMap_apply, Finset.filter_eq_empty_iff.mpr fun s _ h ↦ h (Subsingleton.elim s _),
    Finset.sum_empty, sub_zero]
  exact MultilinearMap.congr_arg f (funext fun i ↦ i.elim0)

@[simp]
lemma phiMap_one_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 1) (a : A) :
    phiMap P M 1 f (fun _ ↦ a) = f (fun _ ↦ P a) - M.op (f (fun _ ↦ a)) := by
  have hs (s : Finset (Fin 1)) : rbaSubst P.toLinearMap s (fun _ ↦ a) =
      fun _ ↦ if (0 : Fin 1) ∈ s then P a else a :=
    funext fun i ↦ by fin_cases i; simp [rbaSubst]
  rw [phiMap_apply, show Finset.univ.filter (fun s : Finset (Fin 1) ↦ s ≠ Finset.univ) = {∅}
      from by decide, Finset.sum_singleton, hs, hs]; simp

@[simp]
lemma phiMap_two_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 2) (a b : A) :
    phiMap P M 2 f ![a, b] =
      f ![P a, P b] - lam • M.op (f ![a, b]) - M.op (f ![P a, b] + f ![a, P b]) := by
  have hs (s : Finset (Fin 2)) : rbaSubst P.toLinearMap s ![a, b] =
      ![if (0 : Fin 2) ∈ s then P a else a, if (1 : Fin 2) ∈ s then P b else b] :=
    funext fun i ↦ by fin_cases i <;> simp [rbaSubst]
  rw [phiMap_apply, show Finset.univ.filter (fun s : Finset (Fin 2) ↦ s ≠ Finset.univ) =
      {∅, {0}, {1}} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hs, Finset.mem_univ, Finset.notMem_empty, Finset.mem_singleton, Fin.isValue,
    zero_ne_one, one_ne_zero, ↓reduceIte, Finset.card_empty, Finset.card_singleton]
  norm_num; abel

private lemma rbaSum_finset_split_univ {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a : α) (G : Finset α → β) :
    ∑ S : Finset α, G S =
      ∑ S ∈ Finset.univ.filter (fun S ↦ a ∉ S), (G S + G (insert a S)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S ↦ a ∈ S) G,
    Finset.sum_add_distrib, add_comm]
  refine congrArg (_ + ·) (Finset.sum_bij (fun S _ ↦ insert a S) (fun _ _ ↦ by simp)
    (fun S₁ h₁ S₂ h₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using congrArg (·.erase a) heq)
    (fun T hT ↦ ⟨T.erase a, by simp, Finset.insert_erase (Finset.mem_filter.mp hT).2⟩)
    (fun _ _ ↦ rfl)).symm

private def rbaLift {n : ℕ} (p : Fin (n + 1)) (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map ⟨p.succAbove, Fin.succAbove_right_injective⟩

private lemma rbaLift_card {n : ℕ} (p : Fin (n + 1)) (s : Finset (Fin n)) :
    (rbaLift p s).card = s.card := Finset.card_map _

private lemma notMem_rbaLift {n : ℕ} (p : Fin (n + 1)) (s : Finset (Fin n)) :
    p ∉ rbaLift p s := by simp [rbaLift, Fin.succAbove_ne]

private lemma insert_rbaLift_eq_univ_iff {n : ℕ} (p : Fin (n + 1)) (s : Finset (Fin n)) :
    insert p (rbaLift p s) = Finset.univ ↔ s = Finset.univ := by
  refine ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun j ↦ ?_, fun h ↦ ?_⟩
  · have hj := h ▸ Finset.mem_univ (p.succAbove j)
    simp only [Finset.mem_insert, Fin.succAbove_ne p j, false_or, rbaLift, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hj
    obtain ⟨j', hj', heq⟩ := hj; simpa [Fin.succAbove_right_injective heq] using hj'
  · subst h; ext x; rcases eq_or_ne x p with rfl | hx
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx; simp [rbaLift]

private lemma rbaSum_finset_succAbove {β : Type*} [AddCommMonoid β] {n : ℕ} (p : Fin (n + 1))
    (G : Finset (Fin (n + 1)) → β) :
    ∑ S : Finset (Fin (n + 1)), G S =
      ∑ s : Finset (Fin n), (G (rbaLift p s) + G (insert p (rbaLift p s))) := by
  rw [rbaSum_finset_split_univ p G]; symm
  refine Finset.sum_bij (fun s _ ↦ rbaLift p s) (fun s _ ↦ by simp [notMem_rbaLift])
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun S hS ↦ ⟨Finset.univ.filter
      (fun j : Fin n ↦ p.succAbove j ∈ S), Finset.mem_univ _, by
      ext x; rcases eq_or_ne x p with rfl | hx
      · simp [notMem_rbaLift, (Finset.mem_filter.mp hS).2]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx; simp [rbaLift]⟩) (fun _ _ ↦ rfl)

private lemma phiMap_face_alg (lam : k) {n : ℕ} (s : Finset (Fin n)) (u : M₀)
    (l₁ l₂ op : M₀ →ₗ[k] M₀)
    (hrb : l₁ (op u) = op (l₁ u) + op (l₂ (op u)) + lam • op (l₂ u)) :
    l₁ (if s = Finset.univ then u else -(lam ^ (n - s.card - 1) • op u)) -
        op (l₂ (if s = Finset.univ then u else -(lam ^ (n - s.card - 1) • op u))) =
      -(lam ^ (n + 1 - s.card - 1) • op (l₂ u)) +
        if s = Finset.univ then l₁ u else -(lam ^ (n + 1 - (s.card + 1) - 1) • op (l₁ u)) := by
  by_cases hs : s = Finset.univ
  · subst hs; simp [Finset.card_univ, Fintype.card_fin]; abel
  · have hlt : s.card < n := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
    simp only [hs, ↓reduceIte, show n + 1 - s.card - 1 = (n - s.card - 1) + 1 by omega,
      show n + 1 - (s.card + 1) - 1 = n - s.card - 1 by omega, map_neg, map_smul, pow_succ']
    rw [hrb, smul_add, smul_add, smul_smul, mul_comm (lam ^ (n - s.card - 1)) lam]; abel

private lemma phiMap_leftFace (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    M.lsmul (P (v 0)) (phiMap P M n f (Fin.tail v)) -
        M.op (M.lsmul (v 0) (phiMap P M n f (Fin.tail v))) =
      phiMap P M (n + 1) (leftFace M.toBimodule n f) v := by
  rw [phiMap_apply_sum, phiMap_apply_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib,
    rbaSum_finset_succAbove (0 : Fin (n + 1))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h0not : (0 : Fin (n + 1)) ∉ rbaLift 0 s := notMem_rbaLift _ _
  have ht (T : Finset (Fin (n + 1))) (hT : ∀ j : Fin n, j.succ ∈ T ↔ j ∈ s) :
      Fin.tail (rbaSubst P.toLinearMap T v) = rbaSubst P.toLinearMap s (Fin.tail v) :=
    funext fun j ↦ by simp [Fin.tail, rbaSubst_eq, hT j]
  have hne0 : rbaLift (0 : Fin (n + 1)) s ≠ Finset.univ := fun h ↦ h0not (h ▸ Finset.mem_univ _)
  simp only [leftFace_apply, Finset.card_insert_of_notMem h0not, rbaLift_card,
    ht (rbaLift 0 s) (fun j ↦ by simp [rbaLift, Fin.succAbove_zero]),
    ht (insert 0 (rbaLift 0 s)) (fun j ↦ by simp [rbaLift, Fin.succAbove_zero, Fin.succ_ne_zero]),
    show rbaSubst P.toLinearMap (rbaLift 0 s) v 0 = v 0 by simp [rbaSubst_eq, h0not],
    show rbaSubst P.toLinearMap (insert 0 (rbaLift 0 s)) v 0 = P (v 0) by simp [rbaSubst_eq],
    hne0, ↓reduceIte, insert_rbaLift_eq_univ_iff]
  exact phiMap_face_alg lam s _ (M.lsmul (P (v 0))) (M.lsmul (v 0)) M.op (by
    simpa [_root_.RotaBaxterOperator.toLinearMap_apply, map_add] using
      M.lsmul_op_eq (v 0) (f (rbaSubst P.toLinearMap s (Fin.tail v))))

private lemma phiMap_rightFace (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    M.rsmul (phiMap P M n f (Fin.init v)) (P (v (Fin.last n))) -
        M.op (M.rsmul (phiMap P M n f (Fin.init v)) (v (Fin.last n))) =
      phiMap P M (n + 1) (rightFace M.toBimodule n f) v := by
  rw [phiMap_apply_sum, phiMap_apply_sum, LinearMap.map_sum₂, LinearMap.map_sum₂, map_sum,
    ← Finset.sum_sub_distrib, rbaSum_finset_succAbove (Fin.last n)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hlnot : Fin.last n ∉ rbaLift (Fin.last n) s := notMem_rbaLift _ _
  have hi (T : Finset (Fin (n + 1))) (hT : ∀ j : Fin n, j.castSucc ∈ T ↔ j ∈ s) :
      Fin.init (rbaSubst P.toLinearMap T v) = rbaSubst P.toLinearMap s (Fin.init v) :=
    funext fun j ↦ by simp [Fin.init, rbaSubst_eq, hT j]
  have hne0 : rbaLift (Fin.last n) s ≠ Finset.univ := fun h ↦ hlnot (h ▸ Finset.mem_univ _)
  simp only [rightFace_apply, Finset.card_insert_of_notMem hlnot, rbaLift_card,
    hi (rbaLift (Fin.last n) s) (fun j ↦ by simp [rbaLift, Fin.succAbove_last]),
    hi (insert (Fin.last n) (rbaLift (Fin.last n) s))
      (fun j ↦ by simp [rbaLift, Fin.succAbove_last, (Fin.castSucc_lt_last j).ne]),
    show rbaSubst P.toLinearMap (rbaLift (Fin.last n) s) v (Fin.last n) = v (Fin.last n) by
      simp [rbaSubst_eq, hlnot],
    show rbaSubst P.toLinearMap (insert (Fin.last n) (rbaLift (Fin.last n) s)) v (Fin.last n) =
      P (v (Fin.last n)) by simp [rbaSubst_eq],
    hne0, ↓reduceIte, insert_rbaLift_eq_univ_iff]
  exact phiMap_face_alg lam s _ (M.rsmul.flip (P (v (Fin.last n))))
    (M.rsmul.flip (v (Fin.last n))) M.op (by
      have h := M.op_rsmul_eq (f (rbaSubst P.toLinearMap s (Fin.init v))) (v (Fin.last n))
      simp only [_root_.RotaBaxterOperator.toLinearMap_apply, map_add,
        LinearMap.flip_apply] at h ⊢; rw [h]; abel)

private lemma rbaLift_castSucc_self {n : ℕ} (i : Fin n) :
    i.castSucc.succAbove i = i.succ := Fin.succAbove_of_le_castSucc i.castSucc i le_rfl

private lemma rbaLift_castSucc_insert {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    rbaLift i.castSucc (insert i s) = insert i.succ (rbaLift i.castSucc s) := by
  simp only [rbaLift, Finset.map_insert, Function.Embedding.coeFn_mk, rbaLift_castSucc_self]

private lemma faceMul_rbaSubst_lift {n : ℕ} (P : A →ₗ[k] A) (v : Fin (n + 1) → A) (i : Fin n)
    (s : Finset (Fin n)) (S : Finset (Fin (n + 1)))
    (hS : ∀ j : Fin n, j ≠ i → (i.castSucc.succAbove j ∈ S ↔ j ∈ s)) :
    faceMul (rbaSubst P S v) i = Function.update (rbaSubst P s (faceMul v i)) i
      (rbaSubst P S v i.castSucc * rbaSubst P S v i.succ) := by
  ext j; rcases lt_trichotomy j i with hj | rfl | hj
  · have hm : j.castSucc ∈ S ↔ j ∈ s := by
      simpa [Fin.succAbove_of_castSucc_lt i.castSucc j hj] using hS j hj.ne
    rw [Function.update_of_ne hj.ne, faceMul_lt _ _ _ hj, rbaSubst_eq, rbaSubst_eq,
      faceMul_lt _ _ _ hj]; by_cases hjs : j ∈ s <;> simp [hjs, hm]
  · rw [faceMul_eq, Function.update_self]
  · have hm : j.succ ∈ S ↔ j ∈ s := by
      simpa [Fin.succAbove_of_le_castSucc i.castSucc j hj.le] using hS j hj.ne'
    rw [Function.update_of_ne hj.ne', faceMul_gt _ _ _ hj, rbaSubst_eq, rbaSubst_eq,
      faceMul_gt _ _ _ hj]; by_cases hjs : j ∈ s <;> simp [hjs, hm]

private lemma phiMap_mulFace_alg (lam : k) {n : ℕ} (s : Finset (Fin n)) (hlt : s.card < n)
    (op : M₀ →ₗ[k] M₀) (u00 u01 u10 u11 : M₀) :
    -(lam ^ (n - s.card - 1) • op (u10 + u01 + lam • u00)) +
        (if s.card + 1 = n then u11 else -(lam ^ (n - (s.card + 1) - 1) • op u11)) =
      (-(lam ^ (n + 1 - s.card - 1) • op u00) +
          -(lam ^ (n + 1 - (s.card + 1) - 1) • op u10)) +
        (-(lam ^ (n + 1 - (s.card + 1) - 1) • op u01) + if s.card + 1 = n then u11
          else -(lam ^ (n + 1 - (s.card + 1 + 1) - 1) • op u11)) := by
  by_cases hfull : s.card + 1 = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hfull h, ite_eq_left_iff.mpr fun h ↦ absurd hfull h,
      show n - s.card - 1 = 0 by omega, show n + 1 - s.card - 1 = 1 by omega,
      show n + 1 - (s.card + 1) - 1 = 0 by omega]
    simp only [pow_zero, pow_one, one_smul, map_add, map_smul]; abel
  · simp only [hfull, ↓reduceIte, show n - s.card - 1 = (n - s.card - 2) + 1 by omega,
      show n - (s.card + 1) - 1 = n - s.card - 2 by omega,
      show n + 1 - s.card - 1 = (n - s.card - 2) + 2 by omega,
      show n + 1 - (s.card + 1) - 1 = (n - s.card - 2) + 1 by omega,
      show n + 1 - (s.card + 1 + 1) - 1 = n - s.card - 2 by omega,
      map_add, map_smul, smul_add, smul_smul]; rw [← pow_succ]; abel

variable [IsScalarTower k A A] [SMulCommClass k A A]

private lemma phiMap_mulFace (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) (i : Fin n)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    phiMap P M n f
        (fun j ↦ if (j : ℕ) < i then v j.castSucc else if j = i then
          P (v i.castSucc) * v i.succ + v i.castSucc * P (v i.succ) +
            lam • (v i.castSucc * v i.succ) else v j.succ) =
      phiMap P M (n + 1) (mulFace n i f) v := by
  classical
  let z : A := P (v i.castSucc) * v i.succ + v i.castSucc * P (v i.succ) +
    lam • (v i.castSucc * v i.succ)
  let w : Fin n → A := Function.update (faceMul v i) i z
  rw [show (fun j : Fin n ↦ if (j : ℕ) < i then v j.castSucc else if j = i then z else v j.succ) =
        w from funext fun j ↦ by
      rcases lt_trichotomy j i with hj | rfl | hj
      · simp [w, Fin.lt_def.mp hj, hj.ne, faceMul_lt v i j hj]
      · simp [w]
      · simp [w, (Fin.lt_def.mp hj).not_gt, hj.ne', faceMul_gt v i j hj],
    phiMap_apply_sum, phiMap_apply_sum, rbaSum_finset_split_univ i,
    rbaSum_finset_succAbove i.castSucc, rbaSum_finset_split_univ i]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hns : i ∉ s := (Finset.mem_filter.mp hs).2
  set base := rbaSubst P.toLinearMap s (faceMul v i)
  have hne_univ {α : Type} [Fintype α] {p : α} {T : Finset α} (hp : p ∉ T) :
      T ≠ Finset.univ := fun h ↦ hp (h ▸ Finset.mem_univ _)
  have hlt : s.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (hne_univ hns))
  have hw0 : rbaSubst P.toLinearMap s w = Function.update base i z :=
    funext fun j ↦ by by_cases hji : j = i <;> simp [w, base, rbaSubst_eq, hji, hns]
  have hw1 : rbaSubst P.toLinearMap (insert i s) w =
      Function.update base i (P (v i.castSucc) * P (v i.succ)) := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [w, z, rbaSubst_eq] using (P.map_mul_map (v j.castSucc) (v j.succ)).symm
    · simp [w, base, rbaSubst_eq, hji]
  set S₀₀ := rbaLift i.castSucc s; set S₁₀ := insert i.castSucc S₀₀
  set S₀₁ := rbaLift i.castSucc (insert i s); set S₁₁ := insert i.castSucc S₀₁
  have hS₀₁ : S₀₁ = insert i.succ S₀₀ := rbaLift_castSucc_insert i s
  have hcs00 : i.castSucc ∉ S₀₀ := notMem_rbaLift _ _
  have hcs01 : i.castSucc ∉ S₀₁ := notMem_rbaLift _ _
  have hsu_eq {j : Fin n} (h : i.castSucc.succAbove j = i.succ) : j = i :=
    Fin.succAbove_right_injective (h.trans (rbaLift_castSucc_self i).symm)
  have hs00 : i.succ ∉ S₀₀ := fun h ↦
    let ⟨_, hjs, hj⟩ := Finset.mem_map.mp h; hns (hsu_eq hj ▸ hjs)
  have hs10 : i.succ ∉ S₁₀ := by simp [S₁₀, Fin.castSucc_lt_succ.ne.symm, hs00]
  have hmem00 {j : Fin n} : i.castSucc.succAbove j ∈ S₀₀ ↔ j ∈ s := by simp [S₀₀, rbaLift]
  have hfm (T : Finset (Fin (n + 1))) (a b : A)
      (ha : (if i.castSucc ∈ T then P (v i.castSucc) else v i.castSucc) = a)
      (hb : (if i.succ ∈ T then P (v i.succ) else v i.succ) = b)
      (hT : ∀ j ≠ i, i.castSucc.succAbove j ∈ T ↔ j ∈ s) :
      faceMul (rbaSubst P.toLinearMap T v) i = Function.update base i (a * b) := by
    rw [faceMul_rbaSubst_lift P.toLinearMap v i s T hT, rbaSubst_eq, rbaSubst_eq]
    simp only [_root_.RotaBaxterOperator.toLinearMap_apply]; rw [ha, hb]
  have hf00 := hfm S₀₀ (v i.castSucc) (v i.succ) (by simp [hcs00]) (by simp [hs00])
    fun _ _ ↦ hmem00
  have hf01 := hfm S₀₁ (v i.castSucc) (P (v i.succ)) (by simp [hcs01]) (by simp [hS₀₁])
    fun j hj ↦ by simp [hS₀₁, mt hsu_eq hj, hmem00]
  have hf10 := hfm S₁₀ (P (v i.castSucc)) (v i.succ) (by simp [S₁₀]) (by simp [hs10])
    fun j _ ↦ by simp [S₁₀, Fin.succAbove_ne, hmem00]
  have hf11 := hfm S₁₁ (P (v i.castSucc)) (P (v i.succ)) (by simp [S₁₁]) (by simp [S₁₁, hS₀₁])
    fun j hj ↦ by simp [S₁₁, hS₀₁, Fin.succAbove_ne, mt hsu_eq hj, hmem00]
  have hfull_iff : insert i s = Finset.univ ↔ s.card + 1 = n :=
    ⟨fun h ↦ by simpa [Finset.card_insert_of_notMem hns] using congrArg Finset.card h,
      fun h ↦ Finset.eq_univ_of_card _ (by simpa [Finset.card_insert_of_notMem hns] using h)⟩
  simp only [mulFace_apply, hne_univ hns, ↓reduceIte, hne_univ hcs00, hne_univ hcs01,
    hne_univ hs10, hw0, hw1, hf00, hf01, hf10, hf11, z, f.map_update_add, f.map_update_smul,
    S₀₀, S₁₀, S₀₁, S₁₁, insert_rbaLift_eq_univ_iff, Finset.card_insert_of_notMem hns,
    Finset.card_insert_of_notMem hcs00, Finset.card_insert_of_notMem hcs01, rbaLift_card,
    hfull_iff]
  exact phiMap_mulFace_alg lam s hlt M.op _ _ _ _

end PhiMapDefs

section InducedDiffAndPhiComm

variable [IsScalarTower k A A] [SMulCommClass k A A]

/-- Canonical $k$-linear equivalence
$C^n(A_P, \overline{M}) \simeq_k \mathrm{Hom}_k(A^{\otimes n}, M)$. -/
def rbaInducedCochainEquiv (P : _root_.RotaBaxterOperator lam A) (n : ℕ) :
    HochschildCochain k (RBInducedAlgebra P) M₀ n ≃ₗ[k] HochschildCochain k A M₀ n :=
  LinearEquiv.multilinearMapCongrLeft (fun _ ↦ toRBInduced P)

@[simp, grind =]
lemma rbaInducedCochainEquiv_apply (P : _root_.RotaBaxterOperator lam A) {n : ℕ}
    (f : HochschildCochain k (RBInducedAlgebra P) M₀ n) (v : Fin n → A) :
    rbaInducedCochainEquiv P n f v = f (fun i ↦ toRBInduced P (v i)) := by rfl

@[simp, grind =]
lemma rbaInducedCochainEquiv_symm_apply (P : _root_.RotaBaxterOperator lam A) {n : ℕ}
    (f : HochschildCochain k A M₀ n) (v : Fin n → RBInducedAlgebra P) :
    (rbaInducedCochainEquiv (M₀ := M₀) P n).symm f v =
      f (fun i ↦ (toRBInduced P).symm (v i)) := by rfl

/-- The Hochschild coboundary operator $\overline{\delta}_{\mathrm{Hoch}} : C^n(A, M) \to_k
C^{n+1}(A, M)$ induced by the associative algebra $A_P$ and bimodule $\overline{M}$. -/
def rbaInducedDiff (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) :
    HochschildCochain k A M₀ n →ₗ[k] HochschildCochain k A M₀ (n + 1) :=
  (rbaInducedCochainEquiv P (n + 1)).toLinearMap.comp
    ((hochschildDiff (M.inducedBimoduleBar P) n).comp
      (rbaInducedCochainEquiv P n).symm.toLinearMap)

lemma rbaInducedDiff_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    rbaInducedDiff P M n f v =
      ((-1 : ℤ) ^ (n + 1)) • (M.lsmul (P (v 0)) (f (Fin.tail v)) -
          M.op (M.lsmul (v 0) (f (Fin.tail v)))) +
        (M.rsmul (f (Fin.init v)) (P (v (Fin.last n))) -
          M.op (M.rsmul (f (Fin.init v)) (v (Fin.last n)))) +
        ∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + n + 2)) •
          f (fun j ↦ if (j : ℕ) < i then v j.castSucc
            else if j = i then
              P (v i.castSucc) * v i.succ + v i.castSucc * P (v i.succ) +
                lam • (v i.castSucc * v i.succ)
            else v j.succ) := by
  simp only [rbaInducedDiff, LinearMap.comp_apply, LinearEquiv.coe_coe,
    rbaInducedCochainEquiv_apply, hochschildDiff_apply, rbaInducedCochainEquiv_symm_apply,
    RotaBaxterBimodule.inducedBimoduleBar_lsmul_apply,
    RotaBaxterBimodule.inducedBimoduleBar_rsmul_apply, toRBInduced_symm_toRBInduced]; congr 1

/-- $\overline{\delta}_{\mathrm{Hoch}}$ squares to zero in every degree. -/
theorem rbaInducedDiff_comp_self (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) :
    (rbaInducedDiff P M (n + 1)).comp (rbaInducedDiff P M n) = 0 := by
  ext f v
  simpa [rbaInducedDiff] using DFunLike.congr_fun
    (LinearMap.congr_fun (hochschildDiff_comp_self (M.inducedBimoduleBar P) n)
      ((rbaInducedCochainEquiv (M₀ := M₀) P n).symm f)) (fun i ↦ toRBInduced P (v i))

@[simp]
lemma rbaInducedDiff_zero_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 0) (v : Fin 1 → A) :
    rbaInducedDiff P M 0 f v =
      (M.rsmul (f 0) (P (v 0)) - M.op (M.rsmul (f 0) (v 0))) -
        (M.lsmul (P (v 0)) (f 0) - M.op (M.lsmul (v 0) (f 0))) := by
  rw [rbaInducedDiff_apply, Subsingleton.elim (Fin.tail v) 0, Subsingleton.elim (Fin.init v) 0]
  simp [show Fin.last 0 = (0 : Fin 1) from rfl]; abel

@[simp]
lemma rbaInducedDiff_one_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 1) (a b : A) :
    rbaInducedDiff P M 1 f ![a, b] =
      M.lsmul (P a) (f (fun _ ↦ b)) - M.op (M.lsmul a (f (fun _ ↦ b))) +
        (M.rsmul (f (fun _ ↦ a)) (P b) - M.op (M.rsmul (f (fun _ ↦ a)) b)) -
        f (fun _ ↦ P a * b + a * P b + lam • (a * b)) := by
  have hf1 (u : Fin 1 → A) : f u = f (fun _ ↦ u 0) :=
    congrArg f (funext fun j ↦ by fin_cases j; rfl)
  rw [rbaInducedDiff_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    hf1 (Fin.tail ![a, b]), hf1 (Fin.init ![a, b])]
  conv_lhs => arg 2; arg 2; rw [hf1]
  simp [Fin.init_def, show Fin.last 1 = 1 from rfl]; abel

/-- The maps $\Phi^n : C^n(A, M) \to_k C^n(A_P, \overline{M})$ form a morphism of cochain
complexes over any commutative ring $k$:
$\overline{\delta}_{\mathrm{Hoch}}^n \circ \Phi^n = \Phi^{n+1} \circ \delta_{\mathrm{Hoch}}^n$. -/
theorem rbaInducedDiff_phiMap (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) :
    (rbaInducedDiff P M n).comp (phiMap P M n) =
      (phiMap P M (n + 1)).comp (hochschildDiff M.toBimodule n) := by
  refine LinearMap.ext fun f ↦ MultilinearMap.ext fun v ↦ ?_
  have hhd : hochschildDiff M.toBimodule n f =
      ((-1 : ℤ) ^ (n + 1)) • leftFace M.toBimodule n f + rightFace M.toBimodule n f +
        ∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + n + 2)) • mulFace n i f :=
    MultilinearMap.ext fun w ↦ by simp [hochschildDiff_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rbaInducedDiff_apply, phiMap_leftFace,
    phiMap_rightFace, hhd, map_add, map_add, map_zsmul, map_sum]
  simp only [add_apply, smul_apply, sum_apply, map_zsmul, phiMap_mulFace]

@[simp, grind =]
lemma rbaInducedDiff_phiMap_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) (f : HochschildCochain k A M₀ n) :
    rbaInducedDiff P M n (phiMap P M n f) =
      phiMap P M (n + 1) (hochschildDiff M.toBimodule n f) :=
  LinearMap.congr_fun (rbaInducedDiff_phiMap P M n) f

end InducedDiffAndPhiComm

end RBAInducedHochschildAndPhiMap

/-! ### Rota–Baxter cochain complex and cohomology -/

section RBACohomology

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M₀] [Module k M₀] {lam : k}

/-- The $n$-th Rota–Baxter cochain module $C^n_{\mathrm{RBA}}((A, P), (M, Q))$:
`ULift.{v} M₀` in degree $0$ and $C^{n+1}(A, M) \oplus C^n(A_P, \overline{M})$ in degree
$n + 1$. -/
abbrev RBACochain (P : _root_.RotaBaxterOperator lam A)
    (_M : RotaBaxterBimodule lam P.toLinearMap M₀) : ℕ → Type (max v w)
  | 0 => ULift.{v} M₀
  | n + 1 => HochschildCochain k A M₀ (n + 1) × HochschildCochain k A M₀ n

instance instAddCommGroupRBACochain (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (n : ℕ) → AddCommGroup (RBACochain P M n)
  | 0 => inferInstanceAs (AddCommGroup (ULift.{v} M₀))
  | _ + 1 => inferInstanceAs (AddCommGroup (HochschildCochain k A M₀ _ × _))

instance instModuleRBACochain (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) : (n : ℕ) → Module k (RBACochain P M n)
  | 0 => inferInstanceAs (Module k (ULift.{v} M₀))
  | _ + 1 => inferInstanceAs (Module k (HochschildCochain k A M₀ _ × _))

/-- Canonical $k$-linear isomorphism $C^0_{\mathrm{RBA}}((A, P), (M, Q)) \simeq_k M_0$. -/
def rbaCochainZeroEquiv (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) : RBACochain P M 0 ≃ₗ[k] M₀ :=
  ULift.moduleEquiv

@[grind =]
lemma rbaCochainZeroEquiv_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (u : RBACochain P M 0) :
    rbaCochainZeroEquiv P M u = u.down := by rfl

@[grind =]
lemma rbaCochainZeroEquiv_symm_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (m : M₀) :
    (rbaCochainZeroEquiv P M).symm m = ULift.up m := by rfl

lemma RBACochain.zero_ext {P : _root_.RotaBaxterOperator lam A}
    {M : RotaBaxterBimodule lam P.toLinearMap M₀} {u₁ u₂ : RBACochain P M 0}
    (h : rbaCochainZeroEquiv P M u₁ = rbaCochainZeroEquiv P M u₂) : u₁ = u₂ :=
  (rbaCochainZeroEquiv P M).injective h

lemma RBACochain.succ_ext {P : _root_.RotaBaxterOperator lam A}
    {M : RotaBaxterBimodule lam P.toLinearMap M₀} {n : ℕ}
    {x₁ x₂ : RBACochain P M (n + 1)} (h₁ : x₁.1 = x₂.1) (h₂ : x₁.2 = x₂.2) : x₁ = x₂ :=
  Prod.ext h₁ h₂

variable [IsScalarTower k A A] [SMulCommClass k A A]

section WithBimodule

variable (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀)

/-- Coboundary operator $\delta_{\mathrm{RBA}}^n : C^n_{\mathrm{RBA}} \to_k
C^{n+1}_{\mathrm{RBA}}$. -/
def rbaDiff : (n : ℕ) → RBACochain P M n →ₗ[k] RBACochain P M (n + 1)
  | 0 =>
    let e0 := (hochschildCochainZeroEquiv k A M₀).symm.toLinearMap.comp
      (rbaCochainZeroEquiv P M).toLinearMap
    LinearMap.prod ((hochschildDiff M.toBimodule 0).comp e0) (-e0)
  | n + 1 => LinearMap.prod ((hochschildDiff M.toBimodule (n + 1)).comp (LinearMap.fst k _ _))
      (-(rbaInducedDiff P M n).comp (LinearMap.snd k _ _) -
        (phiMap P M (n + 1)).comp (LinearMap.fst k _ _))

@[grind =]
lemma rbaDiff_zero_apply (u : RBACochain P M 0) :
    rbaDiff P M 0 u =
      (hochschildDiff M.toBimodule 0 ((hochschildCochainZeroEquiv k A M₀).symm u.down),
        -(hochschildCochainZeroEquiv k A M₀).symm u.down) := by rfl

@[grind =]
lemma rbaDiff_succ_apply (n : ℕ) (x : RBACochain P M (n + 1)) :
    rbaDiff P M (n + 1) x =
      (hochschildDiff M.toBimodule (n + 1) x.1,
        -rbaInducedDiff P M n x.2 - phiMap P M (n + 1) x.1) := by rfl

lemma rbaDiff_succ_mk (n : ℕ) (f : HochschildCochain k A M₀ (n + 1))
    (g : HochschildCochain k A M₀ n) :
    rbaDiff P M (n + 1) (f, g) =
      (hochschildDiff M.toBimodule (n + 1) f,
        -rbaInducedDiff P M n g - phiMap P M (n + 1) f) := by rfl

/-- The Rota–Baxter coboundary operator squares to zero. -/
theorem rbaDiff_comp_self (n : ℕ) : (rbaDiff P M (n + 1)).comp (rbaDiff P M n) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  cases n with
  | zero =>
    rw [LinearMap.comp_apply, rbaDiff_zero_apply, rbaDiff_succ_mk, LinearMap.zero_apply]
    refine Prod.ext (LinearMap.congr_fun (hochschildDiff_comp_self M.toBimodule 0) _) ?_
    simp only [map_neg, neg_neg, ← rbaInducedDiff_phiMap_apply]
    rw [MultilinearMap.ext (phiMap_zero_apply P M _), sub_self]; rfl
  | succ m =>
    have h1 := LinearMap.congr_fun (rbaInducedDiff_comp_self P M m) x.2
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
    rw [LinearMap.comp_apply, rbaDiff_succ_apply, rbaDiff_succ_mk, LinearMap.zero_apply]
    change _ = (0, 0)
    refine Prod.ext (LinearMap.congr_fun (hochschildDiff_comp_self M.toBimodule (m + 1)) x.1) ?_
    simp only [map_sub, map_neg, neg_sub, h1, rbaInducedDiff_phiMap_apply]; abel

/-- Space of $n$-cocycles $Z^n_{\mathrm{RBA}}((A, P), (M, Q)) = \ker(\delta_{\mathrm{RBA}}^n)$. -/
def rbaCocycles (n : ℕ) : Submodule k (RBACochain P M n) := LinearMap.ker (rbaDiff P M n)

lemma rbaCocycles_def (n : ℕ) : rbaCocycles P M n = LinearMap.ker (rbaDiff P M n) := by rfl

@[simp, grind =]
lemma mem_rbaCocycles_iff {n : ℕ} {x : RBACochain P M n} :
    x ∈ rbaCocycles P M n ↔ rbaDiff P M n x = 0 := by rfl

/-- Space of $n$-coboundaries $B^n_{\mathrm{RBA}}((A, P), (M, Q))$. -/
def rbaCoboundaries : (n : ℕ) → Submodule k (RBACochain P M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (rbaDiff P M n)

lemma rbaCoboundaries_zero : rbaCoboundaries P M 0 = ⊥ := by rfl

lemma rbaCoboundaries_succ (n : ℕ) :
    rbaCoboundaries P M (n + 1) = LinearMap.range (rbaDiff P M n) := by rfl

@[grind =]
lemma mem_rbaCoboundaries_zero_iff {x : RBACochain P M 0} :
    x ∈ rbaCoboundaries P M 0 ↔ x = 0 := Submodule.mem_bot k

@[grind =]
lemma mem_rbaCoboundaries_succ_iff {n : ℕ} {x : RBACochain P M (n + 1)} :
    x ∈ rbaCoboundaries P M (n + 1) ↔ ∃ y : RBACochain P M n, rbaDiff P M n y = x :=
  LinearMap.mem_range

/-- Every Rota–Baxter $n$-coboundary is an $n$-cocycle. -/
lemma rbaCoboundaries_le_cocycles (n : ℕ) : rbaCoboundaries P M n ≤ rbaCocycles P M n :=
  match n with
  | 0 => bot_le
  | m + 1 => fun _ ⟨y, hy⟩ ↦ hy ▸ LinearMap.congr_fun (rbaDiff_comp_self P M m) y

/-- The $n$-th Rota–Baxter cohomology module $H^n_{\mathrm{RBA}}((A, P), (M, Q))$. -/
abbrev HRBA (n : ℕ) : Type (max v w) :=
  rbaCocycles P M n ⧸ (rbaCoboundaries P M n).comap (rbaCocycles P M n).subtype

/-- Canonical quotient map $Z^n_{\mathrm{RBA}} \to_k H^n_{\mathrm{RBA}}$. -/
def HRBA.mk (n : ℕ) : rbaCocycles P M n →ₗ[k] HRBA P M n := Submodule.mkQ _

lemma HRBA.mk_def (n : ℕ) : HRBA.mk P M n = Submodule.mkQ _ := by rfl

lemma HRBA.mk_surjective (n : ℕ) : Function.Surjective (HRBA.mk P M n) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
lemma HRBA.mk_eq_zero_iff (n : ℕ) (z : rbaCocycles P M n) :
    HRBA.mk P M n z = 0 ↔ (z : RBACochain P M n) ∈ rbaCoboundaries P M n :=
  Submodule.Quotient.mk_eq_zero _

@[simp, grind =]
lemma HRBA.mk_eq_mk_iff (n : ℕ) (z₁ z₂ : rbaCocycles P M n) :
    HRBA.mk P M n z₁ = HRBA.mk P M n z₂ ↔
      (z₁ - z₂ : RBACochain P M n) ∈ rbaCoboundaries P M n := by
  rw [← sub_eq_zero, ← map_sub, HRBA.mk_eq_zero_iff, AddSubgroupClass.coe_sub]

/-- The Rota–Baxter cochain complex $\{C^\bullet_{\mathrm{RBA}}((A, P), (M, Q)),
\delta_{\mathrm{RBA}}\}$ in `CochainComplex (ModuleCat.{max v w} k) ℕ`. -/
noncomputable def rbaComplex : CochainComplex (ModuleCat.{max v w} k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (RBACochain P M n))
    (fun n ↦ ModuleCat.ofHom (rbaDiff P M n))
    (fun n ↦ ModuleCat.hom_ext (by simpa [ModuleCat.hom_comp] using rbaDiff_comp_self P M n))

/-- Canonical $k$-linear equivalence `(rbaComplex P M).homology n ≃ₗ[k] HRBA P M n`. -/
noncomputable def rbaComplexHomologyEquiv (n : ℕ) :
    (rbaComplex P M).homology n ≃ₗ[k] HRBA P M n := by
  let K := rbaComplex P M
  let e : ∀ m, K.X m ≅ ModuleCat.of k (RBACochain P M m) := fun _ ↦ Iso.refl _
  have hδ (m : ℕ) : K.d m (m + 1) ≫ (e (m + 1)).hom =
      (e m).hom ≫ ModuleCat.ofHom (rbaDiff P M m) := by
    simp [K, rbaComplex, e, CochainComplex.of_d]
  have hZ (m : ℕ) (z : RBACochain P M m) :
      z ∈ rbaCocycles P M m ↔ K.d m (m + 1) ((e m).inv z) = 0 := by
    rw [rbaCocycles_def, LinearMap.mem_ker,
      (K.moduleCat_d_inv_eq_zero_iff (e := e) (rbaDiff P M) hδ z).symm]
  have hB := K.moduleCat_mem_iff_exists_d_eq_inv (e := e) (rbaCoboundaries P M) (rbaDiff P M)
    hδ rfl (fun _ ↦ rfl)
  refine (LinearEquiv.ofBijective (Submodule.liftQ _
    (K.moduleCatCohomologyClassOfIso (RBACochain P M) (rbaCocycles P M) e hZ n) fun z hz ↦
      (K.moduleCatCohomologyClassOfIso_eq_zero_iff (RBACochain P M) (rbaCocycles P M)
        (rbaCoboundaries P M) e hZ hB n z).mpr hz) ⟨fun x y hxy ↦ ?_, fun h ↦ by
    obtain ⟨z, rfl⟩ := K.moduleCatCohomologyClassOfIso_surjective _ _ e hZ n h
    exact ⟨Submodule.mkQ _ z, rfl⟩⟩).symm
  obtain ⟨zx, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨zy, rfl⟩ := Submodule.mkQ_surjective _ y
  exact (Submodule.Quotient.eq _).mpr
    ((K.moduleCatCohomologyClassOfIso_eq_iff _ _ _ e hZ hB n zx zy).mp hxy)

/-- Categorical isomorphism `(rbaComplex P M).homology n ≅ ModuleCat.of k (HRBA P M n)`. -/
noncomputable def rbaComplexHomologyIso (n : ℕ) :
    (rbaComplex P M).homology n ≅ ModuleCat.of k (HRBA P M n) :=
  (rbaComplexHomologyEquiv P M n).toModuleIso

end WithBimodule

end RBACohomology

/-! ### Bridge identities and cohomology isomorphism with modified Rota–Baxter cohomology -/

section RotaBaxterModifiedBridge

section CombinatorialHelpers

private lemma card_compl_fin {n : ℕ} (S : Finset (Fin n)) : (Sᶜ).card = n - S.card := by
  simpa [Fintype.card_fin] using Finset.card_compl S

private lemma rba_compl_exp {n : ℕ} {I K : Finset (Fin n)} (hK : K ∈ (Iᶜ).powerset) :
    I.card + ((Iᶜ).card - K.card) = n - K.card := by
  have hI : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hKn : K.card ≤ (Iᶜ).card := Finset.card_le_card (Finset.mem_powerset.mp hK)
  rw [card_compl_fin] at hKn ⊢; omega

private lemma rbaSum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {S : Finset α} (ha : a ∉ S) (g : Finset α → β) :
    ∑ K ∈ (insert a S).powerset, g K = ∑ K ∈ S.powerset, (g K + g (insert a K)) := by
  rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun K hKS hKi ↦
      let ⟨J, _, e⟩ := Finset.mem_image.mp hKi
      ha (Finset.mem_powerset.mp hKS (e ▸ Finset.mem_insert_self a J))),
    Finset.sum_image (fun K₁ h₁ K₂ h₂ e ↦ by
      simpa [Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp h₁ h),
        Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp h₂ h)] using
        congrArg (·.erase a) e), ← Finset.sum_add_distrib]

private lemma multilinear_rba_expansion {k : Type u} {A : Type v} {M₀ : Type w}
    [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M₀] [Module k M₀]
    {n : ℕ} (lam : k) (P : A →ₗ[k] A) (f : HochschildCochain k A M₀ n)
    (T : Finset (Fin n)) (v : Fin n → A) :
    f (fun i ↦ if i ∈ T then lam • v i + (2 : k) • P (v i) else v i) =
      ∑ K ∈ T.powerset, ((2 : k) ^ K.card * lam ^ (T.card - K.card)) • f (rbaSubst P K v) := by
  classical
  induction T using Finset.induction_on generalizing v with
  | empty =>
    simpa [rbaSubst] using MultilinearMap.congr_arg f (funext fun i ↦ by simp [rbaSubst])
  | @insert a T ha ih =>
    let u₀ : Fin n → A := fun i ↦ if i ∈ T then lam • v i + (2 : k) • P (v i) else v i
    let v' : Fin n → A := Function.update v a (P (v a))
    rw [show (fun i ↦ if i ∈ insert a T then lam • v i + (2 : k) • P (v i) else v i) =
          Function.update u₀ a (lam • v a + (2 : k) • P (v a)) from
        funext fun i ↦ by by_cases h : i = a <;> simp [u₀, h],
      f.map_update_add, f.map_update_smul, f.map_update_smul,
      show Function.update u₀ a (v a) = u₀ from
        funext fun i ↦ by by_cases h : i = a <;> simp [u₀, ha, h],
      show Function.update u₀ a (P (v a)) =
          fun i ↦ if i ∈ T then lam • v' i + (2 : k) • P (v' i) else v' i from
        funext fun i ↦ by by_cases h : i = a <;> simp [u₀, ha, v', h],
      ih v, ih v', rbaSum_powerset_insert ha, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKle := Finset.card_le_card (Finset.mem_powerset.mp hK)
    have haK : a ∉ K := fun h ↦ ha (Finset.mem_powerset.mp hK h)
    rw [show rbaSubst P K v' = rbaSubst P (insert a K) v from
        funext fun i ↦ by by_cases h : i = a <;> simp [rbaSubst, haK, v', h],
      Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haK, Nat.add_sub_add_right,
      show T.card + 1 - K.card = (T.card - K.card) + 1 by omega,
      smul_smul, smul_smul, pow_succ', pow_succ']
    simp only [RingHom.id_apply]
    congr 1 <;> (congr 1; ring)

private lemma sum_powerset_even_odd_sign {α R : Type*} [DecidableEq α] [Ring R] (S : Finset α) :
    ∑ I ∈ S.powerset, (if Even I.card then (1 : R) else -1) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha _ =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a S),
      rbaSum_powerset_insert ha]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    simp only [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hI h),
      Nat.even_add_one]
    by_cases hE : Even I.card <;> simp [hE]

private lemma card_powerset_odd {α : Type*} [DecidableEq α] (S : Finset α) :
    (S.powerset.filter (fun I ↦ ¬ Even I.card)).card =
      if S = ∅ then 0 else 2 ^ (S.card - 1) := by
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS]
    have htot : (S.powerset.filter (fun I ↦ Even I.card)).card +
        (S.powerset.filter (fun I ↦ ¬ Even I.card)).card = 2 ^ S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
        Finset.filter_union_filter_not_eq, Finset.card_powerset]
    have hs := sum_powerset_even_odd_sign (R := ℤ) S
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS, Finset.sum_ite] at hs
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at hs
    have hpow : 2 ^ S.card = 2 * 2 ^ (S.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
    omega

private lemma sum_compl_powerset_swap {n : ℕ} {β : Type*} [AddCommMonoid β]
    (g : Finset (Fin n) → Finset (Fin n) → β) :
    (∑ I : Finset (Fin n), ∑ K ∈ (Iᶜ).powerset, g I K) =
      ∑ K : Finset (Fin n), ∑ I ∈ (Kᶜ).powerset, g I K := by
  simp_rw [show ∀ I : Finset (Fin n), ∑ K ∈ (Iᶜ).powerset, g I K =
      ∑ K : Finset (Fin n), if K ⊆ Iᶜ then g I K else 0 from
    fun I ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp]
  simp_rw [show ∀ K : Finset (Fin n), ∑ I ∈ (Kᶜ).powerset, g I K =
      ∑ I : Finset (Fin n), if K ⊆ Iᶜ then g I K else 0 from
    fun K ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp [Finset.subset_compl_comm]]
  exact Finset.sum_comm

end CombinatorialHelpers

section CommRingBridge

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M₀] [Module k M₀] {lam : k}

/-- View `M.toModifiedRotaBaxterBimodule P` with operator index
`(RotaBaxterOperator.toModifiedRotaBaxterOp P).toLinearMap` so typeclass synthesis on
`MRBACochain` sees a syntactically aligned operator index. -/
@[expose] def RotaBaxterBimodule.toModifiedOpBimodule (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    ModifiedRotaBaxterBimodule (-(lam ^ 2))
      (RotaBaxterOperator.toModifiedRotaBaxterOp P).toLinearMap M₀ :=
  M.toModifiedRotaBaxterBimodule P

@[simp, grind =]
lemma RotaBaxterBimodule.toModifiedOpBimodule_toBimodule (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (M.toModifiedOpBimodule P).toBimodule = M.toBimodule := by rfl

@[simp, grind =]
lemma RotaBaxterBimodule.toModifiedOpBimodule_op (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (M.toModifiedOpBimodule P).op = rbToModifiedOp lam M.op := by rfl

/-- Exact differential bridge over any commutative ring $k$:
$\widetilde{\delta}_{\mathrm{Hoch}}^n = 2 \cdot \overline{\delta}_{\mathrm{Hoch}}^n$
for $R = \lambda\,\mathrm{id}_A + 2P$ and $S = \lambda\,\mathrm{id}_M + 2Q$. -/
theorem inducedHochschildDiff_toModified_eq_two_smul_rbaInducedDiff
    (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (n : ℕ) :
    inducedHochschildDiff (RotaBaxterOperator.toModifiedRotaBaxterOp P)
        (M.toModifiedRotaBaxterBimodule P) n =
      (2 : k) • rbaInducedDiff P M n := by
  let R := RotaBaxterOperator.toModifiedRotaBaxterOp P
  let M' := M.toModifiedOpBimodule P
  change inducedHochschildDiff R M' n = (2 : k) • rbaInducedDiff P M n
  ext f v
  rw [inducedHochschildDiff_apply, LinearMap.smul_apply, smul_apply, rbaInducedDiff_apply]
  have hL : M'.lsmul (R (v 0)) (f (Fin.tail v)) - M'.op (M'.lsmul (v 0) (f (Fin.tail v))) =
      (2 : k) • (M.lsmul (P (v 0)) (f (Fin.tail v)) - M.op (M.lsmul (v 0) (f (Fin.tail v)))) :=
    by simp [M', R, rbToModifiedOp_apply, two_smul]; abel
  have hR : M'.rsmul (f (Fin.init v)) (R (v (Fin.last n))) -
        M'.op (M'.rsmul (f (Fin.init v)) (v (Fin.last n))) =
      (2 : k) • (M.rsmul (f (Fin.init v)) (P (v (Fin.last n))) -
        M.op (M.rsmul (f (Fin.init v)) (v (Fin.last n)))) := by
    simp [M', R, rbToModifiedOp_apply, two_smul]; abel
  have hM (i : Fin n) : f (fun j ↦ if (j : ℕ) < i then v j.castSucc else if j = i then
        R (v i.castSucc) * v i.succ + v i.castSucc * R (v i.succ) else v j.succ) =
      (2 : k) • f (fun j ↦ if (j : ℕ) < i then v j.castSucc else if j = i then
        P (v i.castSucc) * v i.succ + v i.castSucc * P (v i.succ) +
          lam • (v i.castSucc * v i.succ) else v j.succ) := by
    let g (x : A) := fun j : Fin n ↦
      if (j : ℕ) < i then v j.castSucc else if j = i then x else v j.succ
    have hg (x : A) : g x = Function.update (g 0) i x :=
      funext fun j ↦ by by_cases hji : j = i <;> simp [g, hji]
    have hz : R (v i.castSucc) * v i.succ + v i.castSucc * R (v i.succ) = (2 : k) •
        (P (v i.castSucc) * v i.succ + v i.castSucc * P (v i.succ) +
          lam • (v i.castSucc * v i.succ)) := by
      simp [R, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, two_smul]; abel
    change f (g _) = (2 : k) • f (g _); rw [hg _, hz, f.map_update_smul, RingHom.id_apply, ← hg _]
  rw [hL, hR, smul_comm ((-1 : ℤ) ^ (n + 1)) (2 : k)]
  simp_rw [hM, smul_comm ((-1 : ℤ) ^ _) (2 : k), ← Finset.smul_sum, ← smul_add]

/-- Exact cochain-map bridge over any commutative ring $k$:
$\Psi^n_{R, S} = 2^n \cdot \Phi^n_{P, Q}$
for $R = \lambda\,\mathrm{id}_A + 2P$ and $S = \lambda\,\mathrm{id}_M + 2Q$. -/
theorem psiMap_toModified_eq_two_pow_smul_phiMap
    (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (n : ℕ) :
    psiMap (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedRotaBaxterBimodule P) n =
      (2 : k) ^ n • phiMap P M n := by
  classical
  let R := RotaBaxterOperator.toModifiedRotaBaxterOp P
  let M' := M.toModifiedOpBimodule P
  change psiMap R M' n = (2 : k) ^ n • phiMap P M n
  ext f v; rw [psiMap_apply, LinearMap.smul_apply, smul_apply, phiMap_apply_sum, Finset.smul_sum]
  let F (I : Finset (Fin n)) : M₀ := f (substBySubset R.toLinearMap I v)
  let G (K : Finset (Fin n)) : M₀ := f (rbaSubst P.toLinearMap K v)
  have hsub (I : Finset (Fin n)) (i : Fin n) :
      substBySubset R.toLinearMap I v i = if i ∈ I then v i else R (v i) := by rfl
  have hF (I : Finset (Fin n)) : F I =
      ∑ K ∈ (Iᶜ).powerset, ((2 : k) ^ K.card * lam ^ ((Iᶜ).card - K.card)) • G K :=
    (congrArg f (funext fun i ↦ by by_cases hi : i ∈ I <;> simp [hsub, hi, R])).trans
      (multilinear_rba_expansion lam P.toLinearMap f Iᶜ v)
  have hsplit : (∑ I : Finset (Fin n),
        if Even I.card then (-(-(lam ^ 2))) ^ (I.card / 2) • F I
        else -((-(-(lam ^ 2))) ^ ((I.card - 1) / 2) • M'.op (F I))) =
      (∑ I : Finset (Fin n), ((if Even I.card then (1 : k) else -1) * lam ^ I.card) • F I) -
      ∑ I : Finset (Fin n),
        if ¬ Even I.card then ((2 : k) * lam ^ (I.card - 1)) • M.op (F I) else 0 := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hE : Even I.card
    · simp [hE, ← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.mp hE)]
    · have hpos : 1 ≤ I.card := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hE (h0 ▸ ⟨0, rfl⟩)
      have h2 : 2 * ((I.card - 1) / 2) = I.card - 1 := by
        have : ¬ 2 ∣ I.card := mt even_iff_two_dvd.mpr hE; omega
      simp only [hE, ↓reduceIte, not_false_eq_true, neg_one_mul, neg_smul, neg_neg, ← pow_mul,
        M', RotaBaxterBimodule.toModifiedOpBimodule_op, rbToModifiedOp_apply, smul_add, smul_smul,
        mul_comm (2 : k), h2]
      rw [← pow_succ, Nat.sub_add_cancel hpos]; abel
  have hf_part :
      (∑ I : Finset (Fin n), ((if Even I.card then (1 : k) else -1) * lam ^ I.card) • F I) =
      ∑ K : Finset (Fin n), if K = Finset.univ then (2 : k) ^ n • G K else 0 := by
    simp_rw [show ∀ I : Finset (Fin n),
        ((if Even I.card then (1 : k) else -1) * lam ^ I.card) • F I = ∑ K ∈ (Iᶜ).powerset,
          ((if Even I.card then (1 : k) else -1) * ((2 : k) ^ K.card * lam ^ (n - K.card))) •
            G K from fun I ↦ by
      rw [hF, Finset.smul_sum]; refine Finset.sum_congr rfl fun K hK ↦ ?_
      rw [smul_smul, mul_assoc, mul_left_comm (lam ^ I.card), ← pow_add, rba_compl_exp hK,
        ← mul_assoc]]
    rw [sum_compl_powerset_swap]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp_rw [← smul_smul, ← Finset.sum_smul, sum_powerset_even_odd_sign]
    by_cases hK : K = Finset.univ <;> simp [hK]
  have hq_part : (∑ I : Finset (Fin n),
        if ¬ Even I.card then ((2 : k) * lam ^ (I.card - 1)) • M.op (F I) else 0) =
      ∑ K : Finset (Fin n),
        if K = Finset.univ then 0 else (2 : k) ^ n • ((lam ^ (n - K.card - 1)) • M.op (G K)) := by
    simp_rw [show ∀ I : Finset (Fin n),
        (if ¬ Even I.card then ((2 : k) * lam ^ (I.card - 1)) • M.op (F I) else 0) =
        ∑ K ∈ (Iᶜ).powerset, if ¬ Even I.card then
          ((2 : k) * (2 : k) ^ K.card * lam ^ (n - K.card - 1)) • M.op (G K) else 0 from
      fun I ↦ by
        by_cases hI : ¬ Even I.card
        · have hpos : 1 ≤ I.card := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hI (h0 ▸ ⟨0, rfl⟩)
          simp only [hI, ↓reduceIte, not_false_eq_true, hF, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          rw [map_smul, smul_smul, mul_assoc, mul_left_comm (lam ^ (I.card - 1)), ← pow_add,
            show I.card - 1 + ((Iᶜ).card - K.card) = n - K.card - 1 by
              have := rba_compl_exp hK; omega, ← mul_assoc]
        · simp [hI]]
    rw [sum_compl_powerset_swap]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul,
      card_powerset_odd]
    by_cases hK : K = Finset.univ
    · subst hK; simp
    · have hlt : K.card < n := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hK)
      simp only [hK, Finset.compl_eq_empty_iff, ↓reduceIte, card_compl_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      congr 1; rw [show (2 : k) ^ n = (2 : k) ^ (n - K.card - 1 + 1 + K.card) by
        congr 1; omega, pow_add, pow_add, pow_one]; ring
  dsimp only [F, G] at hsplit hf_part hq_part
  rw [hsplit, hf_part, hq_part, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ by by_cases hK : K = Finset.univ <;> simp [hK, smul_neg]

@[simp, grind =]
lemma psiMap_toModified_eq_two_pow_smul_phiMap_apply
    (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀)
    (n : ℕ) (f : HochschildCochain k A M₀ n) :
    psiMap (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedRotaBaxterBimodule P) n f =
      (2 : k) ^ n • phiMap P M n f :=
  LinearMap.congr_fun (psiMap_toModified_eq_two_pow_smul_phiMap P M n) f

/-- Corrected comparison map $\Theta_n : C^n_{\mathrm{RBA}}((A, P), (M, Q)) \to_k
C^n_{\mathrm{mRBA}}((A, R), (M, S))$ over any commutative ring $k$: $\Theta_0(u) = u$ and
$\Theta_{n+1}(f, g) = (f, 2^n g)$. -/
def thetaLinearMap (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (n : ℕ) → RBACochain P M n →ₗ[k]
      MRBACochain (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) n
  | 0 => LinearMap.id
  | n + 1 => LinearMap.prodMap LinearMap.id (((2 : k) ^ n) • LinearMap.id)

@[grind =]
lemma thetaLinearMap_zero_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (u : RBACochain P M 0) :
    thetaLinearMap P M 0 u = u := by rfl

@[grind =]
lemma thetaLinearMap_succ_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) (x : RBACochain P M (n + 1)) :
    thetaLinearMap P M (n + 1) x = (x.1, (2 : k) ^ n • x.2) := by rfl

lemma thetaLinearMap_succ_mk (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ (n + 1)) (g : HochschildCochain k A M₀ n) :
    thetaLinearMap P M (n + 1) (f, g) = (f, (2 : k) ^ n • g) := by rfl

/-- Over any commutative ring $k$, $\Theta_\bullet$ commutes with the coboundary operators:
$\delta_{\mathrm{mRBA}}^n \circ \Theta_n = \Theta_{n+1} \circ \delta_{\mathrm{RBA}}^n$. -/
theorem mRBADiff_comp_thetaLinearMap (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) :
    (mRBADiff (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) n).comp
        (thetaLinearMap P M n) =
      (thetaLinearMap P M (n + 1)).comp (rbaDiff P M n) := by
  refine LinearMap.ext fun x ↦ ?_
  cases n with
  | zero =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, thetaLinearMap_zero_apply, rbaDiff_zero_apply,
      thetaLinearMap_succ_mk, mRBADiff_zero_apply, pow_zero, one_smul]; rfl
  | succ m =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, thetaLinearMap_succ_apply, rbaDiff_succ_apply,
      thetaLinearMap_succ_mk, mRBADiff_succ_mk]
    refine Prod.ext rfl ?_
    let R := RotaBaxterOperator.toModifiedRotaBaxterOp P
    let M' := M.toModifiedRotaBaxterBimodule P
    change -inducedHochschildDiff R M' m ((2 : k) ^ m • x.2) - psiMap R M' (m + 1) x.1 =
      (2 : k) ^ (m + 1) • (-rbaInducedDiff P M m x.2 - phiMap P M (m + 1) x.1)
    rw [map_smul, inducedHochschildDiff_toModified_eq_two_smul_rbaInducedDiff,
      LinearMap.smul_apply, psiMap_toModified_eq_two_pow_smul_phiMap_apply, smul_smul, ← pow_succ]
    simp only [smul_sub, smul_neg]

@[grind =]
lemma mRBADiff_thetaLinearMap_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) (x : RBACochain P M n) :
    mRBADiff (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) n
        (thetaLinearMap P M n x) =
      thetaLinearMap P M (n + 1) (rbaDiff P M n x) :=
  LinearMap.congr_fun (mRBADiff_comp_thetaLinearMap P M n) x

end CommRingBridge

section CharZeroFieldIsomorphism

variable {k : Type u} {A : Type v} {M₀ : Type w} [Field k] [CharZero k] [NonUnitalRing A]
  [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M₀] [Module k M₀]
  {lam : k} (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀)

/-- Over a field $k$ of characteristic $0$, $\Theta_n$ is a $k$-linear equivalence in every
degree $n$. -/
def thetaLinearEquiv :
    (n : ℕ) → RBACochain P M n ≃ₗ[k]
      MRBACochain (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) n
  | 0 => LinearEquiv.refl k _
  | n + 1 => LinearEquiv.prodCongr (LinearEquiv.refl k _)
      (LinearEquiv.smulOfNeZero k _ ((2 : k) ^ n) (pow_ne_zero n two_ne_zero))

@[simp, grind =]
lemma thetaLinearEquiv_toLinearMap (n : ℕ) :
    (thetaLinearEquiv P M n).toLinearMap = thetaLinearMap P M n := by
  cases n <;> exact LinearMap.ext fun _ ↦ rfl

lemma thetaLinearEquiv_apply (n : ℕ) (x : RBACochain P M n) :
    thetaLinearEquiv P M n x = thetaLinearMap P M n x := by cases n <;> rfl

@[grind =]
lemma thetaLinearEquiv_zero_apply (u : RBACochain P M 0) :
    thetaLinearEquiv P M 0 u = u := by rfl

@[grind =]
lemma thetaLinearEquiv_succ_apply (n : ℕ) (x : RBACochain P M (n + 1)) :
    thetaLinearEquiv P M (n + 1) x = (x.1, (2 : k) ^ n • x.2) := by rfl

@[grind =]
lemma thetaLinearEquiv_symm_zero_apply
    (u : MRBACochain (RotaBaxterOperator.toModifiedRotaBaxterOp P)
      (M.toModifiedOpBimodule P) 0) :
    (thetaLinearEquiv P M 0).symm u = u := by rfl

@[grind =]
lemma thetaLinearEquiv_symm_succ_apply (n : ℕ)
    (x : MRBACochain (RotaBaxterOperator.toModifiedRotaBaxterOp P)
      (M.toModifiedOpBimodule P) (n + 1)) :
    (thetaLinearEquiv P M (n + 1)).symm x = (x.1, ((2 : k) ^ n)⁻¹ • x.2) := by rfl

/-- The inverse $\Theta_\bullet^{-1}$ also intertwines the coboundary operators. -/
theorem rbaDiff_comp_thetaLinearEquiv_symm (n : ℕ) :
    (rbaDiff P M n).comp (thetaLinearEquiv P M n).symm.toLinearMap =
      (thetaLinearEquiv P M (n + 1)).symm.toLinearMap.comp
        (mRBADiff (RotaBaxterOperator.toModifiedRotaBaxterOp P)
          (M.toModifiedOpBimodule P) n) := by
  refine LinearMap.ext fun x ↦ (thetaLinearEquiv P M (n + 1)).injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [thetaLinearEquiv_apply, ← mRBADiff_thetaLinearMap_apply, ← thetaLinearEquiv_apply,
    LinearEquiv.apply_symm_apply]

private lemma thetaLinearMap_mem_mRBACoboundaries_iff (n : ℕ) (x : RBACochain P M n) :
    thetaLinearMap P M n x ∈ mRBACoboundaries (RotaBaxterOperator.toModifiedRotaBaxterOp P)
        (M.toModifiedOpBimodule P) n ↔ x ∈ rbaCoboundaries P M n := by
  cases n with
  | zero => rw [mem_mRBACoboundaries_zero_iff, mem_rbaCoboundaries_zero_iff]; rfl
  | succ m =>
    rw [mem_mRBACoboundaries_succ_iff, mem_rbaCoboundaries_succ_iff]
    refine ⟨fun ⟨y', hy'⟩ ↦ ⟨(thetaLinearEquiv P M m).symm y',
      (thetaLinearEquiv P M (m + 1)).injective <| by
        rw [thetaLinearEquiv_apply, thetaLinearEquiv_apply, ← mRBADiff_thetaLinearMap_apply,
          ← thetaLinearEquiv_apply, LinearEquiv.apply_symm_apply, hy']⟩,
      fun ⟨y, hy⟩ ↦ ⟨thetaLinearMap P M m y, hy ▸ mRBADiff_thetaLinearMap_apply P M m y⟩⟩

/-- Over a field of characteristic $0$, the cochain isomorphism $\Theta_\bullet$ induces
degreewise $k$-linear equivalences between Rota–Baxter cohomology $H^n_{\mathrm{RBA}}((A, P),
(M, Q))$ and modified Rota–Baxter cohomology
$H^n_{\mathrm{mRBA}}((A, \lambda\,\mathrm{id}_A + 2P), (M, \lambda\,\mathrm{id}_M + 2Q))$. -/
noncomputable def hrbaEquivHmRBA (n : ℕ) :
    HRBA P M n ≃ₗ[k]
      HmRBA (RotaBaxterOperator.toModifiedRotaBaxterOp P)
        (M.toModifiedRotaBaxterBimodule P) n :=
  let R := RotaBaxterOperator.toModifiedRotaBaxterOp P
  let M' := M.toModifiedOpBimodule P
  let cocycleMap : rbaCocycles P M n →ₗ[k] mRBACocycles R M' n :=
    { toFun := fun z ↦ ⟨thetaLinearMap P M n z.1, by
        rw [mem_mRBACocycles_iff, mRBADiff_thetaLinearMap_apply,
          (mem_rbaCocycles_iff (P := P) (M := M)).mp z.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let cls : rbaCocycles P M n →ₗ[k] HmRBA R M' n := (HmRBA.mk R M' n).comp cocycleMap
  LinearEquiv.ofBijective (Submodule.liftQ _ cls fun z hz ↦
    (HmRBA.mk_eq_zero_iff R M' n (cocycleMap z)).mpr
      ((thetaLinearMap_mem_mRBACoboundaries_iff P M n z.1).mpr hz))
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨z₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
      obtain ⟨z₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
      change cls z₁ = cls z₂ at hq; rw [← sub_eq_zero, ← map_sub] at hq
      exact (HRBA.mk_eq_mk_iff P M n z₁ z₂).mpr
        ((thetaLinearMap_mem_mRBACoboundaries_iff P M n (z₁ - z₂).1).mp
          ((HmRBA.mk_eq_zero_iff R M' n _).mp hq)),
     fun w ↦ by
      obtain ⟨z', rfl⟩ := HmRBA.mk_surjective R M' n w
      refine ⟨HRBA.mk P M n ⟨(thetaLinearEquiv P M n).symm z'.1, by
        rw [mem_rbaCocycles_iff]
        have hd := LinearMap.congr_fun (rbaDiff_comp_thetaLinearEquiv_symm P M n) z'.1
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          (mem_mRBACocycles_iff (R := R) (M := M')).mp z'.2, map_zero] at hd; exact hd⟩,
        congrArg (HmRBA.mk R M' n) (Subtype.ext (by
          change thetaLinearMap P M n ((thetaLinearEquiv P M n).symm z'.1) = z'.1
          rw [← thetaLinearEquiv_apply, LinearEquiv.apply_symm_apply]))⟩⟩

@[simp, grind =]
lemma hrbaEquivHmRBA_mk (n : ℕ) (z : rbaCocycles P M n) :
    hrbaEquivHmRBA P M n (HRBA.mk P M n z) =
      HmRBA.mk (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) n
        ⟨thetaLinearMap P M n z.1, by
          rw [mem_mRBACocycles_iff, mRBADiff_thetaLinearMap_apply,
            (mem_rbaCocycles_iff (P := P) (M := M)).mp z.2, map_zero]⟩ := by rfl

/-- Categorical homology isomorphism `(rbaComplex P M).homology n ≅ (mRBAComplex ...).homology n`
induced by `hrbaEquivHmRBA`. -/
noncomputable def rbaComplexHomologyIsoMRBA (n : ℕ) :
    (rbaComplex P M).homology n ≅
      (mRBAComplex (RotaBaxterOperator.toModifiedRotaBaxterOp P)
        (M.toModifiedRotaBaxterBimodule P)).homology n :=
  (rbaComplexHomologyIso P M n).trans ((hrbaEquivHmRBA P M n).toModuleIso.trans
    (mRBAComplexHomologyIso (RotaBaxterOperator.toModifiedRotaBaxterOp P)
      (M.toModifiedRotaBaxterBimodule P) n).symm)

end CharZeroFieldIsomorphism

end RotaBaxterModifiedBridge

/-! ### Source erratum counterexamples for literal $\Theta^{\mathrm{lit}}_n$ scaling -/

section ErrataCounterexamples

variable {k : Type u} {A : Type v} {M₀ : Type w} [Field k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M₀] [Module k M₀] {lam : k}

/-- Literal transcription of the scaling formula $\Theta_0^{\mathrm{lit}}(u) = u / 2$,
$\Theta_m^{\mathrm{lit}}(f, g) = (f, 2^{m-2} g)$ ($m = n + 1 \ge 1$) from the source preprint. -/
def thetaMapLit (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (n : ℕ) → RBACochain P M n →ₗ[k]
      MRBACochain (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) n
  | 0 => ((2 : k)⁻¹) • LinearMap.id
  | n + 1 => LinearMap.prodMap LinearMap.id (((2 : k) ^ ((n : ℤ) - 1)) • LinearMap.id)

@[grind =]
lemma thetaMapLit_zero_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (u : RBACochain P M 0) :
    thetaMapLit P M 0 u = ((2 : k)⁻¹) • u := by rfl

@[grind =]
lemma thetaMapLit_succ_apply (P : _root_.RotaBaxterOperator lam A)
    (M : RotaBaxterBimodule lam P.toLinearMap M₀) (n : ℕ) (x : RBACochain P M (n + 1)) :
    thetaMapLit P M (n + 1) x = (x.1, ((2 : k) ^ ((n : ℤ) - 1)) • x.2) := by rfl

/-- Counterexample at degree $n = 0$ on `Matrix (Fin 2) (Fin 2) ℚ` with $P = 0$ ($\lambda = 0$)
and its adjoint bimodule showing that `thetaMapLit` fails to commute with
$\delta_{\mathrm{RBA}}^0$ and $\delta_{\mathrm{mRBA}}^0$. -/
theorem thetaMapLit_not_cochainMap_rat :
    let P : _root_.RotaBaxterOperator (0 : ℚ) (Matrix (Fin 2) (Fin 2) ℚ) := 0
    let M := RotaBaxterOperator.adjointBimodule P
    let u : RBACochain P M 0 :=
      (rbaCochainZeroEquiv P M).symm (Matrix.single 0 1 (1 : ℚ))
    mRBADiff (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) 0
        (thetaMapLit P M 0 u) ≠
      thetaMapLit P M 1 (rbaDiff P M 0 u) := by
  intro P M u h
  let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have h1 := congrArg (fun x : MRBACochain (RotaBaxterOperator.toModifiedRotaBaxterOp P)
      (M.toModifiedOpBimodule P) 1 ↦ x.1 (fun _ ↦ E10) 0 0) h
  rw [thetaMapLit_zero_apply, mRBADiff_zero_apply, rbaDiff_zero_apply,
    thetaMapLit_succ_apply] at h1
  simp only [hochschildDiff_zero_apply, RotaBaxterBimodule.toModifiedOpBimodule_toBimodule,
    hochschildCochainZeroEquiv_symm_apply] at h1
  change (((2 : ℚ)⁻¹ • E01) * E10 - E10 * ((2 : ℚ)⁻¹ • E01)) 0 0 =
    (E01 * E10 - E10 * E01) 0 0 at h1
  simp [E01, E10, Matrix.mul_apply, Matrix.single] at h1

/-- Counterexample at degree $n = 1$ on $(\mathbb{Q}, \mathrm{id}_{\mathbb{Q}})$ of weight $-1$
with bimodule $(\mathbb{Q}, 0)$ showing that `thetaMapLit` also fails to commute with
$\delta_{\mathrm{RBA}}^1$ and $\delta_{\mathrm{mRBA}}^1$. -/
theorem thetaMapLit_not_cochainMap_deg_one_rat :
    let P : _root_.RotaBaxterOperator (-1 : ℚ) ℚ :=
      _root_.RotaBaxterOperator.ofIsRotaBaxterOperator LinearMap.id (fun a b ↦ by
        simp only [LinearMap.id_apply, neg_one_smul]; ring)
    let M : RotaBaxterBimodule (-1 : ℚ) P.toLinearMap ℚ :=
      RotaBaxterBimodule.ofIsRotaBaxterBimodule (RotaBaxter.Bimodule.adjoint ℚ ℚ) 0
        ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    let x : RBACochain P M 1 := ((hochschildCochainOneEquiv ℚ ℚ ℚ).symm LinearMap.id, 0)
    mRBADiff (RotaBaxterOperator.toModifiedRotaBaxterOp P) (M.toModifiedOpBimodule P) 1
        (thetaMapLit P M 1 x) ≠
      thetaMapLit P M 2 (rbaDiff P M 1 x) := by
  intro P M x h
  let R := RotaBaxterOperator.toModifiedRotaBaxterOp P
  let M' := M.toModifiedOpBimodule P
  have h2 := congrArg (fun y : MRBACochain R M' 2 ↦ y.2 (fun _ ↦ (1 : ℚ))) h
  rw [thetaMapLit_succ_apply, mRBADiff_succ_apply, rbaDiff_succ_apply,
    thetaMapLit_succ_apply] at h2
  have hR1 : R (1 : ℚ) = 1 := by
    rw [RotaBaxterOperator.toModifiedRotaBaxterOp_apply]; change (-1 : ℚ) • 1 + 2 • 1 = 1
    norm_num
  have hS1 : M'.op (1 : ℚ) = -1 := by
    simp only [M', RotaBaxterBimodule.toModifiedOpBimodule_op, rbToModifiedOp_apply]
    change (-1 : ℚ) • (1 : ℚ) + (2 : ℚ) • (0 : ℚ →ₗ[ℚ] ℚ) 1 = -1; norm_num
  have hpsi : psiMap R M' 1 x.1 (fun _ ↦ (1 : ℚ)) = 2 := by
    rw [psiMap_one_apply, hR1]; change (1 : ℚ) - M'.op (1 : ℚ) = 2; rw [hS1]; norm_num
  have hphi : phiMap P M 1 x.1 (fun _ ↦ (1 : ℚ)) = 1 := by
    rw [phiMap_one_apply]; change (1 : ℚ) - (0 : ℚ →ₗ[ℚ] ℚ) 1 = 1; norm_num
  dsimp only [R, M'] at hpsi
  simp only [x, smul_zero, map_zero, neg_zero, zero_sub, neg_apply, hpsi, Nat.cast_one,
    sub_self, zpow_zero, one_smul] at h2
  rw [show ((hochschildCochainOneEquiv ℚ ℚ ℚ).symm LinearMap.id) = x.1 from rfl, hphi] at h2
  norm_num at h2

end ErrataCounterexamples

end Papers.arxiv_2207_02273
