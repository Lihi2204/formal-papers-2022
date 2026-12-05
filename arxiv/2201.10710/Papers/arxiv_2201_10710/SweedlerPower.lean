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

public import PaperLib.Algebra.HopfAlgebra.Radford
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Sweedler Power Maps and Their Commutation Law on Left Integrals

This module formalizes the $n$-th Sweedler power maps $P_n \colon A \to A$ ($n \in \mathbb{Z}$) from
Section 2, Proposition 3.1, and Remark 3.2 of Wang–Liu–Li (`arXiv:2201.10710v1`):

1. **Convolution unit and Sweedler power maps (`sweedlerPower`)**: `idConvUnit R A` in
   `(WithConv (A →ₗ[R] A))ˣ`, `sweedlerPower R A n`, iterated coproduct multiplication maps
   `iterComulMul` ($a_{(1)} \cdots a_{(m)}$) and `iterComulMulRev` ($a_{(m)} \cdots a_{(1)}$), the
   piecewise Sweedler formulas for $n \ge 1$, $n = 0$, and $n \le -1$, convolution additivity and
   step recurrences, bialgebra-isomorphism equivariance `map_sweedlerPower`, and the group-algebra
   formula $P_n(g) = g^n$.
2. **Proposition 3.1 (`mul_sweedlerPower_leftIntegral`)**: for any finite-dimensional Hopf algebra
   $A$ over a field $k$, left integral $\Lambda \in \int_A^\ell$, $n \in \mathbb{Z}$, and $a \in A$,
   $a P_n(\Lambda) = P_n(\Lambda) a^\dagger$, where
   $a^\dagger = a_{(1)} (\alpha \circ S^{-1})(a_{(2)})$ (`HopfAlgebra.modularDagger k A a`); when
   $A$ is unimodular, $P_n(\Lambda)$ lies in the center `Subalgebra.center k A`
   (`sweedlerPower_leftIntegral_mem_center`).
3. **Remark 3.2 (`daggerIter`, `daggerDescProd`, `list_prod_mul_sweedlerPower_pow`)**: the iterated
   modular-dagger sequence $a_m$ and descending product $a_m \cdots a_2 a_1$, unit preservation,
   and the monomial identity $(a P_{n_1}(\Lambda))^{k_1} \cdots (a P_{n_s}(\Lambda))^{k_s} =
   P_{n_1}(\Lambda)^{k_1} \cdots P_{n_s}(\Lambda)^{k_s} a_{k_1 + \cdots + k_s} \cdots a_2 a_1$.

## Main declarations

- `Papers.«arxiv-2201.10710».idConvUnit`, `Papers.«arxiv-2201.10710».sweedlerPower`,
  `Papers.«arxiv-2201.10710».iterComulMul`, `Papers.«arxiv-2201.10710».iterComulMulRev`,
  `Papers.«arxiv-2201.10710».toConv_sweedlerPower_add`,
  `Papers.«arxiv-2201.10710».map_sweedlerPower`,
  `Papers.«arxiv-2201.10710».sweedlerPower_monoidAlgebra_single`.
- `Papers.«arxiv-2201.10710».mul_sweedlerPower_leftIntegral`,
  `Papers.«arxiv-2201.10710».sweedlerPower_leftIntegral_mem_center`.
- `Papers.«arxiv-2201.10710».daggerIter`, `Papers.«arxiv-2201.10710».daggerDescProd`,
  `Papers.«arxiv-2201.10710».list_prod_mul_sweedlerPower_pow`.

## Source correspondence

- `main.tex` (`arXiv:2201.10710v1`):
  - Section 2, `\label{equ0}` (lines 156–166, 195–203): `idConvUnit`, `sweedlerPower`,
    `iterComulMul`, `iterComulMulRev`, `sweedlerPower_zero`, `sweedlerPower_one`,
    `sweedlerPower_neg_one`, `sweedlerPower_natCast`, `sweedlerPower_neg_natCast`,
    `toConv_sweedlerPower_add`, `map_sweedlerPower`, `sweedlerPower_monoidAlgebra_single`.
  - Section 3, Proposition 3.1 (`\label{lem1}`, lines 214–240) and Remark 3.2 (`\label{er}`,
    `\label{eer}`, lines 242–249): `mul_sweedlerPower_leftIntegral`,
    `sweedlerPower_leftIntegral_mem_center`, `daggerIter`, `daggerDescProd`,
    `mul_sweedlerPower_pow`, `mul_sweedlerPower_whole_pow`, `list_prod_mul_sweedlerPower`,
    `list_prod_mul_sweedlerPower_pow`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10710

open Coalgebra HopfAlgebra TensorProduct WithConv

/-! ### 1. Convolution unit, Sweedler power maps, and piecewise Sweedler formulas -/

section SweedlerPowerGeneral

variable (R A : Type*) [CommSemiring R] [Semiring A]

section IteratedComulMul

variable [Algebra R A] [Coalgebra R A]

/-- Forward iterated-coproduct multiplication map $A \to_R A$, equal to $\eta \circ \varepsilon$ at
$0$ and sending $a \mapsto \sum a_{(1)} \cdots a_{(m)}$ for $m \ge 1$. -/
noncomputable def iterComulMul : ℕ → (A →ₗ[R] A) :=
  fun m ↦ ((toConv (LinearMap.id : A →ₗ[R] A)) ^ m).ofConv

/-- Reversed iterated-coproduct multiplication map $A \to_R A$, equal to $\eta \circ \varepsilon$ at
$0$ and sending $a \mapsto \sum a_{(m)} \cdots a_{(1)}$ for $m \ge 1$. -/
def iterComulMulRev : ℕ → (A →ₗ[R] A)
  | 0 => Algebra.linearMap R A ∘ₗ Coalgebra.counit
  | m + 1 =>
      LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ
        TensorProduct.map (iterComulMulRev m) LinearMap.id ∘ₗ Coalgebra.comul

variable {R A}

@[simp, grind =] theorem toConv_iterComulMul (m : ℕ) :
    toConv (iterComulMul R A m) = (toConv (LinearMap.id : A →ₗ[R] A)) ^ m := rfl

@[simp, grind =] theorem iterComulMul_zero (a : A) :
    iterComulMul R A 0 a = algebraMap R A (Coalgebra.counit (R := R) a) := rfl

@[simp, grind =] theorem iterComulMul_one (a : A) : iterComulMul R A 1 a = a := by
  simp [iterComulMul]

theorem iterComulMul_succ_sum (m : ℕ) {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    iterComulMul R A (m + 1) a = ∑ i ∈ r.index, r.left i * iterComulMul R A m (r.right i) := by
  change (toConv (LinearMap.id : A →ₗ[R] A) ^ (m + 1)) a = _
  rw [pow_succ', r.convMul_apply]
  rfl

theorem iterComulMul_succ_right_sum (m : ℕ) {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    iterComulMul R A (m + 1) a = ∑ i ∈ r.index, iterComulMul R A m (r.left i) * r.right i := by
  change (toConv (LinearMap.id : A →ₗ[R] A) ^ (m + 1)) a = _
  rw [pow_succ, r.convMul_apply]
  rfl

@[simp, grind =] theorem iterComulMulRev_zero (a : A) :
    iterComulMulRev R A 0 a = algebraMap R A (Coalgebra.counit (R := R) a) := rfl

theorem iterComulMulRev_succ_apply (m : ℕ) (a : A) :
    iterComulMulRev R A (m + 1) a =
      LinearMap.mul' R A ((TensorProduct.comm R A A)
        ((iterComulMulRev R A m).rTensor A (Coalgebra.comul (R := R) a))) := rfl

theorem iterComulMulRev_succ_sum (m : ℕ) {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    iterComulMulRev R A (m + 1) a =
      ∑ i ∈ r.index, r.right i * iterComulMulRev R A m (r.left i) := by
  rw [iterComulMulRev_succ_apply, ← r.eq, map_sum, map_sum, map_sum]
  rfl

@[simp, grind =] theorem iterComulMulRev_one (a : A) : iterComulMulRev R A 1 a = a := by
  classical
  rw [iterComulMulRev_succ_sum 0 (ℛ R a)]
  simp only [iterComulMulRev_zero, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    Coalgebra.sum_counit_smul (ℛ R a)]

end IteratedComulMul

section HopfSweedlerPower

variable [HopfAlgebra R A]

/-- The identity map of a Hopf algebra $A$ bundled as a convolution unit in
`(WithConv (A →ₗ[R] A))ˣ`, with convolution inverse `HopfAlgebra.antipode R`. -/
def idConvUnit : (WithConv (A →ₗ[R] A))ˣ where
  val := toConv LinearMap.id
  inv := toConv (HopfAlgebra.antipode R)
  val_inv := LinearMap.id_mul_antipode
  inv_val := LinearMap.antipode_mul_id

/-- The $n$-th Sweedler power map $P_n \colon A \to_R A$ ($n \in \mathbb{Z}$), defined as the $n$-th
convolution power of $\mathrm{id}_A$ inside `(WithConv (A →ₗ[R] A))ˣ`. -/
noncomputable def sweedlerPower (n : ℤ) : A →ₗ[R] A :=
  ((idConvUnit R A ^ n : (WithConv (A →ₗ[R] A))ˣ) : WithConv (A →ₗ[R] A)).ofConv

variable {R A}

@[simp, grind =] theorem val_idConvUnit :
    (idConvUnit R A).val = toConv (LinearMap.id : A →ₗ[R] A) := rfl

@[grind =] theorem inv_idConvUnit :
    (idConvUnit R A).inv = toConv (HopfAlgebra.antipode R : A →ₗ[R] A) := rfl

theorem toConv_sweedlerPower (n : ℤ) :
    toConv (sweedlerPower R A n) =
      ((idConvUnit R A ^ n : (WithConv (A →ₗ[R] A))ˣ) : WithConv (A →ₗ[R] A)) := rfl

/-- Convolution group law $P_{m + n} = P_m * P_n$ in `WithConv (A →ₗ[R] A)`. -/
theorem toConv_sweedlerPower_add (m n : ℤ) :
    toConv (sweedlerPower R A (m + n)) =
      toConv (sweedlerPower R A m) * toConv (sweedlerPower R A n) := by
  rw [toConv_sweedlerPower, zpow_add, Units.val_mul, ← toConv_sweedlerPower,
    ← toConv_sweedlerPower]

/-- Zero-th Sweedler power formula $P_0(a) = \varepsilon(a) \cdot 1_A$. -/
@[simp, grind =] theorem sweedlerPower_zero (a : A) :
    sweedlerPower R A 0 a = Coalgebra.counit (R := R) a • (1 : A) := by
  change (1 : WithConv (A →ₗ[R] A)).ofConv a = _
  simp [Algebra.algebraMap_eq_smul_one]

/-- `algebraMap` form of `sweedlerPower_zero`: $P_0(a) = \eta(\varepsilon(a))$. -/
theorem sweedlerPower_zero_eq_algebraMap (a : A) :
    sweedlerPower R A 0 a = algebraMap R A (Coalgebra.counit (R := R) a) := by
  rw [sweedlerPower_zero, Algebra.algebraMap_eq_smul_one]

/-- First Sweedler power formula $P_1(a) = a$. -/
@[simp, grind =] theorem sweedlerPower_one (a : A) : sweedlerPower R A 1 a = a := by
  rw [sweedlerPower, zpow_one]
  rfl

/-- Minus-first Sweedler power formula $P_{-1}(a) = S(a)$. -/
@[simp, grind =] theorem sweedlerPower_neg_one (a : A) :
    sweedlerPower R A (-1) a = HopfAlgebra.antipode R a := by
  rw [sweedlerPower, zpow_neg_one]
  rfl

/-- Right-step Sweedler sum recurrence $P_{n+1}(a) = \sum P_n(a_{(1)}) a_{(2)}$. -/
theorem sweedlerPower_add_one_sum (n : ℤ) {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    sweedlerPower R A (n + 1) a = ∑ i ∈ r.index, sweedlerPower R A n (r.left i) * r.right i := by
  change (toConv (sweedlerPower R A (n + 1))) a = _
  rw [toConv_sweedlerPower_add, r.convMul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofConv_toConv, sweedlerPower_one]

/-- Left-step Sweedler sum recurrence $P_{n+1}(a) = \sum a_{(1)} P_n(a_{(2)})$. -/
theorem sweedlerPower_add_one_left_sum (n : ℤ) {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    sweedlerPower R A (n + 1) a = ∑ i ∈ r.index, r.left i * sweedlerPower R A n (r.right i) := by
  rw [add_comm n 1]
  change (toConv (sweedlerPower R A (1 + n))) a = _
  rw [toConv_sweedlerPower_add, r.convMul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofConv_toConv, sweedlerPower_one]

/-- Right-decrement Sweedler sum recurrence $P_{n-1}(a) = \sum P_n(a_{(1)}) S(a_{(2)})$. -/
theorem sweedlerPower_sub_one_sum (n : ℤ) {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    sweedlerPower R A (n - 1) a =
      ∑ i ∈ r.index, sweedlerPower R A n (r.left i) * HopfAlgebra.antipode R (r.right i) := by
  rw [sub_eq_add_neg]
  change (toConv (sweedlerPower R A (n + -1))) a = _
  rw [toConv_sweedlerPower_add, r.convMul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofConv_toConv, sweedlerPower_neg_one]

/-- Left-decrement Sweedler sum recurrence $P_{n-1}(a) = \sum S(a_{(1)}) P_n(a_{(2)})$. -/
theorem sweedlerPower_sub_one_left_sum (n : ℤ) {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    sweedlerPower R A (n - 1) a =
      ∑ i ∈ r.index, HopfAlgebra.antipode R (r.left i) * sweedlerPower R A n (r.right i) := by
  have heq : n - 1 = -1 + n := by omega
  rw [heq]
  change (toConv (sweedlerPower R A (-1 + n))) a = _
  rw [toConv_sweedlerPower_add, r.convMul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofConv_toConv, sweedlerPower_neg_one]

/-- Nonnegative Sweedler power formula (`\label{equ0}` for $m \ge 1$): for every $m \in \mathbb{N}$,
$P_m(a) = \mathrm{iterComulMul}_m(a)$ (giving $a_{(1)} \cdots a_{(m)}$ when $m \ge 1$). -/
theorem sweedlerPower_natCast (m : ℕ) (a : A) :
    sweedlerPower R A (m : ℤ) a = iterComulMul R A m a := by
  rw [sweedlerPower, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- Nonpositive Sweedler power formula (`\label{equ0}` for $m \ge 1$): for every $m \in \mathbb{N}$,
$P_{-m}(a) = S(\mathrm{iterComulMulRev}_m(a))$ (i.e. $S(a_{(m)} \cdots a_{(1)})$ when $m \ge 1$). -/
theorem sweedlerPower_neg_natCast (m : ℕ) (a : A) :
    sweedlerPower R A (-(m : ℤ)) a = HopfAlgebra.antipode R (iterComulMulRev R A m a) := by
  induction m generalizing a with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ d ih =>
      classical
      have hneg : -((d + 1 : ℕ) : ℤ) = -(d : ℤ) - 1 := by omega
      rw [hneg, sweedlerPower_sub_one_sum _ (ℛ R a), iterComulMulRev_succ_sum d (ℛ R a), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ih, HopfAlgebra.antipode_mul_antidistrib]

end HopfSweedlerPower

end SweedlerPowerGeneral

section TransportAndGroupAlgebra

/-- Any $R$-bialgebra isomorphism $e \colon A' \simeq_{\mathrm{bialg}} A$ between $R$-Hopf algebras
intertwines the $n$-th Sweedler power maps for all $n \in \mathbb{Z}$. -/
theorem map_sweedlerPower {R A' A : Type*} [CommSemiring R] [Semiring A'] [Semiring A]
    [HopfAlgebra R A'] [HopfAlgebra R A] (e : A' ≃ₐc[R] A) (n : ℤ) (a' : A') :
    e (sweedlerPower R A' n a') = sweedlerPower R A n (e a') := by
  let Φ : WithConv (A' →ₗ[R] A') →ₐ[R] WithConv (A →ₗ[R] A) :=
    (CoalgHom.convPrecomp (e.symm : A →ₐc[R] A').toCoalgHom).comp
      (AlgHom.convPostcomp (e : A' →ₐc[R] A).toAlgHom)
  have hunit : Units.map Φ.toMonoidHom (idConvUnit R A') = idConvUnit R A :=
    Units.ext <| WithConv.ext <| LinearMap.ext fun x ↦ e.apply_symm_apply x
  have hzpow : Units.map Φ.toMonoidHom (idConvUnit R A' ^ n) = idConvUnit R A ^ n := by
    rw [map_zpow, hunit]
  have hval := congrArg (fun u : (WithConv (A →ₗ[R] A))ˣ ↦ u.val.ofConv (e a')) hzpow
  change e (sweedlerPower R A' n (e.symm (e a'))) = sweedlerPower R A n (e a') at hval
  rwa [e.symm_apply_apply] at hval

/-- On a group Hopf algebra `MonoidAlgebra R G`, the $n$-th Sweedler power map sends a group basis
element $g \in G$ to $g^n$ for every $n \in \mathbb{Z}$. -/
@[simp] theorem sweedlerPower_monoidAlgebra_single (R : Type*) {G : Type*} [CommSemiring R]
    [Group G] (n : ℤ) (g : G) :
    sweedlerPower R (MonoidAlgebra R G) n (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single (g ^ n) 1 := by
  have hcomul : ∀ h : G,
      Coalgebra.comul (R := R) (MonoidAlgebra.single h (1 : R)) =
        MonoidAlgebra.single h 1 ⊗ₜ[R] MonoidAlgebra.single h 1 := fun h ↦ by
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      MonoidAlgebra.lsingle_apply]
  induction n using Int.induction_on with
  | zero => simp [sweedlerPower_zero, MonoidAlgebra.one_def]
  | succ i ih =>
      rw [← ofConv_toConv (sweedlerPower R (MonoidAlgebra R G) (i + 1)), toConv_sweedlerPower_add,
        LinearMap.convMul_apply, hcomul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        ofConv_toConv, ofConv_toConv, sweedlerPower_one, ih, MonoidAlgebra.single_mul_single,
        mul_one, ← zpow_add_one]
  | pred i ih =>
      have hsub : -(i : ℤ) - 1 = -(i : ℤ) + (-1) := rfl
      rw [hsub, ← ofConv_toConv (sweedlerPower R (MonoidAlgebra R G) (-(i : ℤ) + (-1))),
        toConv_sweedlerPower_add, LinearMap.convMul_apply, hcomul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, ofConv_toConv, ofConv_toConv, sweedlerPower_neg_one, ih,
        MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply,
        MonoidAlgebra.single_mul_single, mul_one, ← zpow_sub_one]
      rfl

end TransportAndGroupAlgebra

/-! ### 2. Proposition 3.1: Commutation of Sweedler powers of left integrals with elements of $A$ -/

section Proposition31

private lemma sum_mul_iterComulMul_succ_eq {R A : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] (d : ℕ) (z u : A) :
    (LinearMap.mul' R A ∘ₗ
        TensorProduct.map LinearMap.id (iterComulMul R A (d + 1) ∘ₗ LinearMap.mulLeft R u))
      (Coalgebra.comul (R := R) z) =
    (LinearMap.mul' R A ∘ₗ
        TensorProduct.map (iterComulMul R A (d + 1) ∘ₗ LinearMap.mulRight R u) LinearMap.id)
      (Coalgebra.comul (R := R) z) := by
  classical
  induction d generalizing z u with
  | zero =>
      rw [← (ℛ R z).eq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [LinearMap.comp_apply, mul_assoc]
  | succ d ih =>
      let rz := ℛ R z
      let ru := ℛ R u
      calc (LinearMap.mul' R A ∘ₗ
              TensorProduct.map LinearMap.id
                (iterComulMul R A (d + 2) ∘ₗ LinearMap.mulLeft R u))
            (Coalgebra.comul (R := R) z)
          = ∑ k ∈ ru.index, ∑ i ∈ rz.index, ∑ j ∈ (ℛ R (rz.right i)).index,
              rz.left i * (ru.left k * (ℛ R (rz.right i)).left j) *
                iterComulMul R A (d + 1) (ru.right k * (ℛ R (rz.right i)).right j) := by
            rw [← rz.eq, map_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.mulLeft_apply, LinearMap.mul'_apply]
            rw [iterComulMul_succ_sum (d + 1) (ru.mul (ℛ R (rz.right i))), Finset.mul_sum]
            simp [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
              Finset.sum_product, mul_assoc]
        _ = ∑ k ∈ ru.index, ∑ i ∈ rz.index, ∑ j ∈ (ℛ R (rz.right i)).index,
              rz.left i * ru.left k *
                iterComulMul R A (d + 1) ((ℛ R (rz.right i)).left j * ru.right k) *
                (ℛ R (rz.right i)).right j := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := ih (rz.right i) (ru.right k)
            rw [← (ℛ R (rz.right i)).eq, map_sum, map_sum] at hi
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.mul'_apply] at hi
            simpa only [Finset.mul_sum, mul_assoc] using congrArg ((rz.left i * ru.left k) * ·) hi
        _ = ∑ k ∈ ru.index, ∑ i ∈ rz.index, ∑ j ∈ (ℛ R (rz.left i)).index,
              (ℛ R (rz.left i)).left j * ru.left k *
                iterComulMul R A (d + 1) ((ℛ R (rz.left i)).right j * ru.right k) *
                rz.right i := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            let Qk : A ⊗[R] (A ⊗[R] A) →ₗ[R] A :=
              LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R (ru.left k))
                (LinearMap.mul' R A ∘ₗ TensorProduct.map
                  (iterComulMul R A (d + 1) ∘ₗ LinearMap.mulRight R (ru.right k)) LinearMap.id)
            simpa only [Qk, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
              LinearMap.mulRight_apply, LinearMap.id_apply, LinearMap.mul'_apply, mul_assoc] using
              (congrArg Qk (Coalgebra.sum_tmul_tmul_eq rz
                (fun i ↦ ℛ R (rz.left i)) (fun i ↦ ℛ R (rz.right i)))).symm
        _ = _ := by
            rw [Finset.sum_comm, ← rz.eq, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
              LinearMap.id_apply, LinearMap.mul'_apply]
            rw [iterComulMul_succ_sum (d + 1) ((ℛ R (rz.left i)).mul ru), Finset.sum_mul]
            simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
              Finset.sum_product, mul_assoc]
            exact Finset.sum_comm

private lemma sum_antipode_mul_sweedlerPower_neg_succ_eq {R A : Type*} [CommSemiring R]
    [Semiring A] [HopfAlgebra R A] (d : ℕ) (z u : A) :
    (LinearMap.mul' R A ∘ₗ
        TensorProduct.map (HopfAlgebra.antipode R)
          (sweedlerPower R A (-((d + 1 : ℕ) : ℤ)) ∘ₗ LinearMap.mulRight R u))
      (Coalgebra.comul (R := R) z) =
    (LinearMap.mul' R A ∘ₗ
        TensorProduct.map
          (sweedlerPower R A (-((d + 1 : ℕ) : ℤ)) ∘ₗ LinearMap.mulLeft R u)
          (HopfAlgebra.antipode R))
      (Coalgebra.comul (R := R) z) := by
  classical
  induction d generalizing z u with
  | zero =>
      rw [← (ℛ R z).eq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [LinearMap.comp_apply, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
  | succ d ih =>
      let rz := ℛ R z
      let ru := ℛ R u
      have hidx : -((d + 2 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) - 1 := by omega
      calc (LinearMap.mul' R A ∘ₗ
              TensorProduct.map (HopfAlgebra.antipode R)
                (sweedlerPower R A (-((d + 2 : ℕ) : ℤ)) ∘ₗ LinearMap.mulRight R u))
            (Coalgebra.comul (R := R) z)
          = ∑ k ∈ ru.index, ∑ i ∈ rz.index, ∑ j ∈ (ℛ R (rz.right i)).index,
              HopfAlgebra.antipode R (rz.left i) * HopfAlgebra.antipode R (ru.left k) *
                (HopfAlgebra.antipode R ((ℛ R (rz.right i)).left j) *
                  sweedlerPower R A (-((d + 1 : ℕ) : ℤ))
                    ((ℛ R (rz.right i)).right j * ru.right k)) := by
            rw [← rz.eq, map_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
              LinearMap.mul'_apply]
            rw [hidx, sweedlerPower_sub_one_left_sum _ ((ℛ R (rz.right i)).mul ru), Finset.mul_sum]
            simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
              Finset.sum_product, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ k ∈ ru.index, ∑ i ∈ rz.index, ∑ j ∈ (ℛ R (rz.right i)).index,
              HopfAlgebra.antipode R (ru.left k * rz.left i) *
                sweedlerPower R A (-((d + 1 : ℕ) : ℤ))
                  (ru.right k * (ℛ R (rz.right i)).left j) *
                HopfAlgebra.antipode R ((ℛ R (rz.right i)).right j) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := ih (rz.right i) (ru.right k)
            rw [← (ℛ R (rz.right i)).eq, map_sum, map_sum] at hi
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
              LinearMap.mulLeft_apply, LinearMap.mul'_apply] at hi
            simpa only [Finset.mul_sum, HopfAlgebra.antipode_mul_antidistrib, mul_assoc] using
              congrArg ((HopfAlgebra.antipode R (rz.left i) *
                HopfAlgebra.antipode R (ru.left k)) * ·) hi
        _ = ∑ k ∈ ru.index, ∑ i ∈ rz.index, ∑ j ∈ (ℛ R (rz.left i)).index,
              HopfAlgebra.antipode R (ru.left k * (ℛ R (rz.left i)).left j) *
                sweedlerPower R A (-((d + 1 : ℕ) : ℤ))
                  (ru.right k * (ℛ R (rz.left i)).right j) *
                HopfAlgebra.antipode R (rz.right i) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            let Qk : A ⊗[R] (A ⊗[R] A) →ₗ[R] A :=
              LinearMap.mul' R A ∘ₗ TensorProduct.map
                (HopfAlgebra.antipode R ∘ₗ LinearMap.mulLeft R (ru.left k))
                (LinearMap.mul' R A ∘ₗ TensorProduct.map
                  (sweedlerPower R A (-((d + 1 : ℕ) : ℤ)) ∘ₗ LinearMap.mulLeft R (ru.right k))
                  (HopfAlgebra.antipode R))
            simpa only [Qk, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
              LinearMap.mulLeft_apply, LinearMap.mul'_apply, mul_assoc] using
              (congrArg Qk (Coalgebra.sum_tmul_tmul_eq rz
                (fun i ↦ ℛ R (rz.left i)) (fun i ↦ ℛ R (rz.right i)))).symm
        _ = _ := by
            rw [Finset.sum_comm, ← rz.eq, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
              LinearMap.mul'_apply]
            rw [hidx, sweedlerPower_sub_one_left_sum _ (ru.mul (ℛ R (rz.left i))), Finset.sum_mul]
            simp [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
              Finset.sum_product, mul_assoc]

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Evaluating `modularShiftLeft k A` at `invAntipode k A a` yields `modularDagger k A a`. -/
@[simp, grind =] theorem modularShiftLeft_invAntipode (a : A) :
    modularShiftLeft k A (invAntipode k A a) = modularDagger k A a := by
  change modularShiftLeft k A (invAntipode k A a) = (modularDagger k A).toLinearMap a
  rw [modularShiftLeft_def, modularDagger_def, LinearMap.comp_apply, LinearMap.comp_apply,
    invAntipode_comul_antidistrib_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  refine TensorProduct.inductionOn (Coalgebra.comul (R := k) a) (fun x y ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  simp

/-- Evaluating `modularChar k A` on `modularDagger k A a` recovers `counit a`. -/
@[simp, grind =] theorem modularChar_modularDagger (a : A) :
    modularChar k A (modularDagger k A a) = Coalgebra.counit (R := k) a := by
  classical
  rw [modularDagger_apply_sum (ℛ k a), map_sum]
  calc ∑ i ∈ (ℛ k a).index,
        modularChar k A (modularChar k A (invAntipode k A ((ℛ k a).right i)) • (ℛ k a).left i)
      = modularChar k A (∑ i ∈ (ℛ k a).index,
          (ℛ k a).left i * HopfAlgebra.antipode k ((ℛ k a).right i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, algHom_invAntipode, smul_eq_mul, map_mul, mul_comm]
    _ = Coalgebra.counit (R := k) a := by
        rw [sum_mul_antipode_eq_smul (ℛ k a), map_smul, map_one, smul_eq_mul, mul_one]

/-- Evaluating `counit` on `modularDagger k A a` yields `modularChar k A (antipode k a)`. -/
@[simp, grind =] theorem counit_modularDagger (a : A) :
    Coalgebra.counit (R := k) (modularDagger k A a) =
      modularChar k A (HopfAlgebra.antipode k a) := by
  classical
  rw [modularDagger_apply_sum (ℛ k a), map_sum, ← algHom_invAntipode]
  calc ∑ i ∈ (ℛ k a).index,
        Coalgebra.counit (R := k)
          (modularChar k A (invAntipode k A ((ℛ k a).right i)) • (ℛ k a).left i)
      = modularChar k A (invAntipode k A
          (∑ i ∈ (ℛ k a).index,
            Coalgebra.counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm, map_smul, map_smul, smul_eq_mul]
    _ = modularChar k A (invAntipode k A a) := by rw [Coalgebra.sum_counit_smul (ℛ k a)]

/-- **Proposition 3.1** (`\label{lem1}`, `arXiv:2201.10710v1`): for any finite-dimensional Hopf
algebra $A$ over a field $k$, any left integral $\Lambda \in \int_A^\ell$ (including $\Lambda = 0$,
generalizing the paper's $\Lambda \neq 0$ hypothesis), any $n \in \mathbb{Z}$, and any $a \in A$,
$a P_n(\Lambda) = P_n(\Lambda) a^\dagger$, where
$a^\dagger = a_{(1)} (\alpha \circ S^{-1})(a_{(2)})$ is `HopfAlgebra.modularDagger k A a`. -/
theorem mul_sweedlerPower_leftIntegral {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ)
    (a : A) :
    a * sweedlerPower k A n Λ = sweedlerPower k A n Λ * modularDagger k A a := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hn) with rfl | hn1
    · rw [zero_sub, sweedlerPower_neg_one]
      apply (invAntipode_bijective (k := k) (H := A)).injective
      rw [invAntipode_mul, invAntipode_mul, invAntipode_antipode,
        mul_eq_modularChar_smul hΛ (invAntipode k A a), algHom_invAntipode,
        TauCeti.mem_leftIntegral_iff.mp hΛ (invAntipode k A (modularDagger k A a)),
        counit_invAntipode, counit_modularDagger]
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = -((d + 2 : ℕ) : ℤ) := ⟨(-n - 2).toNat, by omega⟩
      classical
      have hidx : -((d + 2 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) - 1 := by omega
      let Pneg := sweedlerPower k A (-((d + 1 : ℕ) : ℤ))
      calc a * sweedlerPower k A (-((d + 2 : ℕ) : ℤ)) Λ
          = (LinearMap.mul' k A ∘ₗ TensorProduct.map (HopfAlgebra.antipode k) Pneg)
              (Coalgebra.comul (R := k) Λ * (invAntipode k A a ⊗ₜ[k] (1 : A))) := by
            rw [hidx, sweedlerPower_sub_one_left_sum _ (ℛ k Λ), Finset.mul_sum, ← (ℛ k Λ).eq,
              Finset.sum_mul]
            simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum, LinearMap.comp_apply,
              TensorProduct.map_tmul, LinearMap.mul'_apply, HopfAlgebra.antipode_mul_antidistrib,
              antipode_invAntipode, mul_assoc, Pneg]
        _ = (LinearMap.mul' k A ∘ₗ
              TensorProduct.map (HopfAlgebra.antipode k)
                (Pneg ∘ₗ LinearMap.mulRight k (modularDagger k A a)))
              (Coalgebra.comul (R := k) Λ) := by
            rw [leftIntegral_comul_mul_right hΛ (invAntipode k A a), modularShiftLeft_invAntipode,
              ← (ℛ k Λ).eq]
            simp [Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum]
        _ = (LinearMap.mul' k A ∘ₗ TensorProduct.map Pneg (HopfAlgebra.antipode k))
              ((modularDagger k A a ⊗ₜ[k] (1 : A)) * Coalgebra.comul (R := k) Λ) := by
            rw [sum_antipode_mul_sweedlerPower_neg_succ_eq d Λ (modularDagger k A a), ← (ℛ k Λ).eq]
            simp [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, Pneg]
        _ = sweedlerPower k A (-((d + 2 : ℕ) : ℤ)) Λ * modularDagger k A a := by
            have hLR := leftIntegral_antipode_mul_comul hΛ (invAntipode k A (modularDagger k A a))
            rw [antipode_invAntipode] at hLR
            rw [hLR, hidx, sweedlerPower_sub_one_sum _ (ℛ k Λ), Finset.sum_mul, ← (ℛ k Λ).eq]
            simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum,
              LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
              HopfAlgebra.antipode_mul_antidistrib, antipode_invAntipode, mul_assoc, Pneg]
  · rw [sweedlerPower_zero, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    have hcounit_mul : ∀ b : A,
        Coalgebra.counit (R := k) Λ * modularChar k A b =
          Coalgebra.counit (R := k) Λ * Coalgebra.counit (R := k) b := fun b ↦ by
      have hm := congrArg (Coalgebra.counit (R := k)) (mul_eq_modularChar_smul hΛ b)
      simpa only [Bialgebra.counit_mul, map_smul, smul_eq_mul, mul_comm] using hm.symm
    classical
    rw [modularDagger_apply_sum (ℛ k a), Finset.smul_sum]
    calc Coalgebra.counit (R := k) Λ • a
        = Coalgebra.counit (R := k) Λ •
            ∑ i ∈ (ℛ k a).index,
              Coalgebra.counit (R := k) ((ℛ k a).right i) • (ℛ k a).left i := by
          have hr : ∑ i ∈ (ℛ k a).index,
              Coalgebra.counit (R := k) ((ℛ k a).right i) • (ℛ k a).left i = a := by
            simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
              congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k a))
          rw [hr]
      _ = ∑ i ∈ (ℛ k a).index, Coalgebra.counit (R := k) Λ •
            (modularChar k A (invAntipode k A ((ℛ k a).right i)) • (ℛ k a).left i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, smul_smul, hcounit_mul, counit_invAntipode]
  · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hn) with h1 | hn1
    · subst h1
      rw [zero_add, sweedlerPower_one, TauCeti.mem_leftIntegral_iff.mp hΛ a,
        mul_eq_modularChar_smul hΛ (modularDagger k A a), modularChar_modularDagger]
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = ((d + 2 : ℕ) : ℤ) := ⟨(n - 2).toNat, by omega⟩
      classical
      let Ppos := iterComulMul k A (d + 1)
      have hstep_pos : ∀ x : A,
          sweedlerPower k A ((d + 2 : ℕ) : ℤ) x =
            ∑ i ∈ (ℛ k x).index, (ℛ k x).left i * Ppos ((ℛ k x).right i) := fun x ↦ by
        rw [sweedlerPower_natCast, iterComulMul_succ_sum (d + 1) (ℛ k x)]
      have hstep_pos' : ∀ x : A,
          sweedlerPower k A ((d + 2 : ℕ) : ℤ) x =
            ∑ i ∈ (ℛ k x).index, Ppos ((ℛ k x).left i) * (ℛ k x).right i := fun x ↦ by
        rw [sweedlerPower_natCast, iterComulMul_succ_right_sum (d + 1) (ℛ k x)]
      calc a * sweedlerPower k A ((d + 2 : ℕ) : ℤ) Λ
          = (LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id Ppos)
              ((a ⊗ₜ[k] (1 : A)) * Coalgebra.comul (R := k) Λ) := by
            rw [hstep_pos Λ, Finset.mul_sum, ← (ℛ k Λ).eq, Finset.mul_sum]
            simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum, LinearMap.comp_apply,
              TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, mul_assoc]
        _ = (LinearMap.mul' k A ∘ₗ
              TensorProduct.map LinearMap.id (Ppos ∘ₗ LinearMap.mulLeft k (invAntipode k A a)))
              (Coalgebra.comul (R := k) Λ) := by
            have hLR := leftIntegral_antipode_mul_comul hΛ (invAntipode k A a)
            rw [antipode_invAntipode] at hLR
            rw [hLR, ← (ℛ k Λ).eq]
            simp [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum]
        _ = (LinearMap.mul' k A ∘ₗ TensorProduct.map Ppos LinearMap.id)
              (Coalgebra.comul (R := k) Λ * (invAntipode k A a ⊗ₜ[k] (1 : A))) := by
            rw [sum_mul_iterComulMul_succ_eq d Λ (invAntipode k A a), ← (ℛ k Λ).eq]
            simp [Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum, Ppos]
        _ = sweedlerPower k A ((d + 2 : ℕ) : ℤ) Λ * modularDagger k A a := by
            rw [leftIntegral_comul_mul_right hΛ (invAntipode k A a), modularShiftLeft_invAntipode,
              hstep_pos' Λ, Finset.sum_mul, ← (ℛ k Λ).eq]
            simp [Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum, mul_assoc]

/-- Unimodular clause of **Proposition 3.1** (`\label{lem1}`, `arXiv:2201.10710v1`): when $A$ is
unimodular, $P_n(\Lambda)$ lies in the center of $A$ for every left integral $\Lambda$ and every
$n \in \mathbb{Z}$. -/
theorem sweedlerPower_leftIntegral_mem_center [Bialgebra.IsUnimodular k A] {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) :
    sweedlerPower k A n Λ ∈ Subalgebra.center k A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  rw [mul_sweedlerPower_leftIntegral hΛ n a, modularDagger_eq_id_of_isUnimodular k A,
    AlgHom.id_apply]

end Proposition31

/-! ### 3. Remark 3.2: Iterated modular-dagger sequence and monomial products -/

section Remark32

variable (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Iterated modular-dagger sequence (`\label{er}`): `daggerIter k A a 0 = a` and
`daggerIter k A a (m + 1) = modularDagger k A (daggerIter k A a m)` ($a_1 = a^\dagger$,
$a_{m+1} = (a_m)^\dagger$). -/
noncomputable def daggerIter (a : A) : ℕ → A
  | 0 => a
  | m + 1 => modularDagger k A (daggerIter a m)

/-- Descending modular-dagger product $a_m \cdots a_2 a_1$ (`\label{eer}`), equal to $1$ at $m = 0$
and $a_{m+1} (a_m \cdots a_1)$ at $m + 1$. -/
noncomputable def daggerDescProd (a : A) : ℕ → A
  | 0 => 1
  | m + 1 => modularDagger k A (daggerIter k A a m) * daggerDescProd a m

variable {k A}

@[simp, grind =] theorem daggerIter_zero (a : A) : daggerIter k A a 0 = a := rfl

@[simp, grind =] theorem daggerIter_succ (a : A) (m : ℕ) :
    daggerIter k A a (m + 1) = modularDagger k A (daggerIter k A a m) := rfl

@[simp, grind =] theorem daggerIter_one (a : A) : daggerIter k A a 1 = modularDagger k A a := rfl

theorem daggerIter_mul (a b : A) (m : ℕ) :
    daggerIter k A (a * b) m = daggerIter k A a m * daggerIter k A b m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

@[simp, grind =] theorem daggerIter_one_elem (m : ℕ) : daggerIter k A (1 : A) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

theorem daggerIter_add (a : A) (p q : ℕ) :
    daggerIter k A a (p + q) = daggerIter k A (daggerIter k A a q) p := by
  induction p with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ p ih =>
      rw [Nat.succ_add, daggerIter_succ, ih, daggerIter_succ]

@[simp, grind =] theorem daggerDescProd_zero (a : A) : daggerDescProd k A a 0 = 1 := rfl

@[simp, grind =] theorem daggerDescProd_succ (a : A) (m : ℕ) :
    daggerDescProd k A a (m + 1) = daggerIter k A a (m + 1) * daggerDescProd k A a m := rfl

@[grind =] theorem daggerDescProd_one (a : A) :
    daggerDescProd k A a 1 = modularDagger k A a := by
  simp [daggerDescProd]

theorem daggerIter_daggerDescProd (a : A) (p q : ℕ) :
    daggerIter k A (daggerDescProd k A a p) q =
      daggerDescProd k A (daggerIter k A a q) p := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [daggerDescProd_succ, daggerIter_mul, ih, ← daggerIter_add, Nat.add_comm q (p + 1),
        daggerIter_add, ← daggerDescProd_succ]

theorem daggerDescProd_add (a : A) (p q : ℕ) :
    daggerDescProd k A a (p + q) =
      daggerDescProd k A (daggerIter k A a q) p * daggerDescProd k A a q := by
  induction p with
  | zero => simp
  | succ p ih =>
      have hadd : p + q + 1 = (p + 1) + q := by omega
      rw [Nat.succ_add, daggerDescProd_succ, ih, hadd, daggerIter_add, ← mul_assoc,
        ← daggerDescProd_succ]

/-- Every iterate $a_m$ of a unit $a \in A$ remains a unit in $A$. -/
theorem isUnit_daggerIter {a : A} (ha : IsUnit a) (m : ℕ) : IsUnit (daggerIter k A a m) := by
  induction m with
  | zero => exact ha
  | succ m ih => exact ih.map (modularDagger k A : A →* A)

/-- Every descending product $a_m \cdots a_2 a_1$ of a unit $a \in A$ is a unit in $A$. -/
theorem isUnit_daggerDescProd {a : A} (ha : IsUnit a) (m : ℕ) :
    IsUnit (daggerDescProd k A a m) := by
  induction m with
  | zero => exact isUnit_one
  | succ m ih => exact (isUnit_daggerIter ha (m + 1)).mul ih

/-- Power commutation law $a P_n(\Lambda)^m = P_n(\Lambda)^m a_m$ (Remark 3.2). -/
theorem mul_sweedlerPower_pow {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) (a : A)
    (m : ℕ) :
    a * sweedlerPower k A n Λ ^ m = sweedlerPower k A n Λ ^ m * daggerIter k A a m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_sweedlerPower_leftIntegral hΛ n, ← mul_assoc,
        ← pow_succ, daggerIter_succ]

/-- Monomial power law $(a P_n(\Lambda))^m = P_n(\Lambda)^m a_m \cdots a_1$ (Remark 3.2). -/
theorem mul_sweedlerPower_whole_pow {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) (a : A)
    (m : ℕ) :
    (a * sweedlerPower k A n Λ) ^ m = sweedlerPower k A n Λ ^ m * daggerDescProd k A a m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ih, ← mul_assoc, mul_assoc a, ← pow_succ',
        mul_sweedlerPower_pow hΛ n a (m + 1), mul_assoc, ← daggerDescProd_succ]

private lemma mul_list_map_sweedlerPower {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (L : List ℤ)
    (a : A) :
    a * (L.map fun n ↦ sweedlerPower k A n Λ).prod =
      (L.map fun n ↦ sweedlerPower k A n Λ).prod * daggerIter k A a L.length := by
  induction L generalizing a with
  | nil => simp
  | cons n ns ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [← mul_assoc, mul_sweedlerPower_leftIntegral hΛ n a, mul_assoc, ih, ← mul_assoc,
        ← daggerIter_one a, ← daggerIter_add a ns.length 1]

private lemma list_map_mul_sweedlerPower {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (L : List ℤ)
    (a : A) :
    (L.map fun n ↦ a * sweedlerPower k A n Λ).prod =
      (L.map fun n ↦ sweedlerPower k A n Λ).prod * daggerDescProd k A a L.length := by
  induction L with
  | nil => simp
  | cons n ns ih =>
      have hcons := mul_list_map_sweedlerPower hΛ (n :: ns) a
      simp only [List.map_cons, List.prod_cons, List.length_cons] at hcons ⊢
      rw [ih, ← mul_assoc, mul_assoc a, hcons, mul_assoc, ← daggerDescProd_succ]

/-- Single-word product identity
$(a P_{w_1}(\Lambda)) \cdots (a P_{w_m}(\Lambda)) =
P_{w_1}(\Lambda) \cdots P_{w_m}(\Lambda) a_m \cdots a_1$ (Remark 3.2). -/
theorem list_prod_mul_sweedlerPower {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) {m : ℕ}
    (w : Fin m → ℤ) (a : A) :
    (List.ofFn fun j : Fin m ↦ a * sweedlerPower k A (w j) Λ).prod =
      (List.ofFn fun j : Fin m ↦ sweedlerPower k A (w j) Λ).prod * daggerDescProd k A a m := by
  have h1 : (List.ofFn fun j : Fin m ↦ a * sweedlerPower k A (w j) Λ) =
      (List.ofFn w).map fun n ↦ a * sweedlerPower k A n Λ := by
    rw [List.map_ofFn]; rfl
  have h2 : (List.ofFn fun j : Fin m ↦ sweedlerPower k A (w j) Λ) =
      (List.ofFn w).map fun n ↦ sweedlerPower k A n Λ := by
    rw [List.map_ofFn]; rfl
  rw [h1, h2, list_map_mul_sweedlerPower hΛ (List.ofFn w) a, List.length_ofFn]

private lemma mul_list_ofFn_sweedlerPower_pow {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) :
    ∀ {s : ℕ} (n : Fin s → ℤ) (d : Fin s → ℕ) (b : A),
      b * (List.ofFn fun i : Fin s ↦ sweedlerPower k A (n i) Λ ^ d i).prod =
        (List.ofFn fun i : Fin s ↦ sweedlerPower k A (n i) Λ ^ d i).prod *
          daggerIter k A b (∑ i, d i)
  | 0, _, _, b => by simp
  | s + 1, n, d, b => by
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, ← mul_assoc,
        mul_sweedlerPower_pow hΛ (n 0) b (d 0), mul_assoc,
        mul_list_ofFn_sweedlerPower_pow hΛ (fun i ↦ n i.succ) (fun i ↦ d i.succ),
        ← mul_assoc, ← daggerIter_add]
      congr 2
      exact Nat.add_comm _ _

/-- **Equation (3.2)** (`\label{eer}`, Remark 3.2 of `arXiv:2201.10710v1`): for $s \in \mathbb{N}$,
exponents $d \colon \mathrm{Fin}\;s \to \mathbb{N}$, integers
$n \colon \mathrm{Fin}\;s \to \mathbb{Z}$, left integral $\Lambda \in \int_A^\ell$, and $a \in A$,
$(a P_{n_1}(\Lambda))^{d_1} \cdots (a P_{n_s}(\Lambda))^{d_s} =
P_{n_1}(\Lambda)^{d_1} \cdots P_{n_s}(\Lambda)^{d_s} a_{d_1 + \cdots + d_s} \cdots a_2 a_1$. -/
theorem list_prod_mul_sweedlerPower_pow {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) :
    ∀ {s : ℕ} (n : Fin s → ℤ) (d : Fin s → ℕ) (a : A),
      (List.ofFn fun i : Fin s ↦ (a * sweedlerPower k A (n i) Λ) ^ d i).prod =
        (List.ofFn fun i : Fin s ↦ sweedlerPower k A (n i) Λ ^ d i).prod *
          daggerDescProd k A a (∑ i, d i)
  | 0, _, _, _ => by simp
  | s + 1, n, d, a => by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
        mul_sweedlerPower_whole_pow hΛ (n 0) a (d 0),
        list_prod_mul_sweedlerPower_pow hΛ (fun i ↦ n i.succ) (fun i ↦ d i.succ) a,
        mul_assoc (sweedlerPower k A (n 0) Λ ^ d 0),
        ← mul_assoc (daggerDescProd k A a (d 0)),
        mul_list_ofFn_sweedlerPower_pow hΛ (fun i ↦ n i.succ) (fun i ↦ d i.succ),
        daggerIter_daggerDescProd, mul_assoc _ (daggerDescProd k A _ (d 0)),
        ← daggerDescProd_add, ← mul_assoc]

end Remark32

end Papers.arxiv_2201_10710
