module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kolomeec, Denis Bykov, "On the
   image of an affine subspace under the inverse function within a finite field",
   arXiv:2206.14980 (v1), https://arxiv.org/abs/2206.14980. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2206_14980.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# The AES Rijndael Field $\mathbb{F}_{2^8}$ and S-Box Definition

This module formalizes the construction of the AES finite field $\mathbb{F}_{2^8}$, the FIPS 197
invertible $\mathbb{F}_2$-linear transformation $A$, the translation constant
$b = x^6 + x^5 + x + 1 = \mathtt{0x63}$, and the AES S-box $S = \sigma_{A,b}$ from Section 4
(`main.tex:457-463`) of Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace under
the inverse function within a finite field* (`arXiv:2206.14980v1`):

1. **AES Rijndael polynomial and field $\mathbb{F}_{2^8}$**:
   the degree-$8$ monic polynomial `aesModPoly` ($m(x) = x^8 + x^4 + x^3 + x + 1$), its
   irreducibility over $\mathbb{F}_2$ (`irreducible_aesModPoly`), the field `AesField` (defined
   over `AdjoinRoot aesModPoly` with `AesField`-headed `Field`, `Algebra (ZMod 2)`, `Fintype`,
   and `Finite` instances, avoiding Mathlib-headed orphan instances), the monomial basis
   $1, x, \dots, x^7$ (`aesBasis`, `aesCoordEquiv`), and the relation $x^8 = x^4 + x^3 + x + 1$
   (`aesX_pow_eight`).
2. **AES linear transformation $A$, constant $b = \mathtt{0x63}$, and S-box $S = \sigma_{A,b}$**:
   `aesByteLinearMap`, `aesByteLinearInvMap`, `aesByteLinearEquiv` on `Fin 8 → ZMod 2`, the
   transported equivalence `aesLinearEquiv : AesField ≃ₗ[ZMod 2] AesField` and its explicit
   basis values, `aesB` with `aesB_inv` ($b^{-1} = \mathtt{0xD3}$), and `aesSbox`
   (`aesSbox_bijective`).

## Main declarations

* `Papers.arxiv_2206_14980.aesModPoly`, `Papers.arxiv_2206_14980.irreducible_aesModPoly`,
  `Papers.arxiv_2206_14980.AesField`, `Papers.arxiv_2206_14980.aesX`,
  `Papers.arxiv_2206_14980.aesX_pow_eight`: the AES Rijndael polynomial, its irreducibility,
  and the finite field $\mathbb{F}_{2^8}$.
* `Papers.arxiv_2206_14980.aesBasis`, `Papers.arxiv_2206_14980.aesCoordEquiv`,
  `Papers.arxiv_2206_14980.finrank_aesField`, `Papers.arxiv_2206_14980.natCard_aesField`:
  monomial basis, degree $8$, and cardinality $256$.
* `Papers.arxiv_2206_14980.aesByteLinearEquiv`, `Papers.arxiv_2206_14980.aesLinearEquiv`,
  `Papers.arxiv_2206_14980.aesB`, `Papers.arxiv_2206_14980.aesB_inv`,
  `Papers.arxiv_2206_14980.aesSbox`, `Papers.arxiv_2206_14980.aesSbox_bijective`: the AES
  linear map, translation constant $\mathtt{0x63}$, and bijective S-box $S = \sigma_{A,b}$.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`, Section 4, lines 457–463):
  `aesModPoly`, `irreducible_aesModPoly`, `AesField`, `finrank_aesField`, `natCard_aesField`,
  `aesX`, `aesX_pow_eight`, `aesByteLinearMap`, `aesByteLinearInvMap`, `aesByteLinearEquiv`,
  `aesLinearEquiv`, `aesB`, `aesB_inv`, `aesSbox`, `aesSbox_bijective`.
-/

public section

open Polynomial

namespace Papers.arxiv_2206_14980

noncomputable section

/-! ### 1. The AES Rijndael Polynomial $m(x) = x^8 + x^4 + x^3 + x + 1$ and Field $\mathbb{F}_{2^8}$
-/

/-- The AES Rijndael modulus polynomial $m(x) = x^8 + x^4 + x^3 + x + 1 \in \mathbb{F}_2[x]$. -/
def aesModPoly : (ZMod 2)[X] :=
  X ^ 8 + X ^ 4 + X ^ 3 + X + 1

/-- Definitional unfolding of `aesModPoly`. -/
theorem aesModPoly_def :
    aesModPoly = X ^ 8 + X ^ 4 + X ^ 3 + X + 1 := by rfl

private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 :=
  CharP.cast_eq_zero (ZMod 2)[X] 2

private lemma four_eq_zero_poly : (4 : (ZMod 2)[X]) = 0 := by
  have h : (4 : (ZMod 2)[X]) = 2 * 2 := by ring
  rw [h, two_eq_zero_poly, mul_zero]

private lemma neg_one_eq_one_poly : (-1 : (ZMod 2)[X]) = 1 := by
  linear_combination -two_eq_zero_poly

/-- The degree of the AES Rijndael polynomial $m(x)$ is $8$. -/
theorem natDegree_aesModPoly : aesModPoly.natDegree = 8 := by
  rw [aesModPoly_def]
  compute_degree!

/-- The AES Rijndael polynomial $m(x)$ is monic. -/
theorem monic_aesModPoly : aesModPoly.Monic := by
  rw [aesModPoly_def]
  monicity!

/-- The AES Rijndael polynomial $m(x)$ is nonzero. -/
theorem aesModPoly_ne_zero : aesModPoly ≠ 0 :=
  monic_aesModPoly.ne_zero

/-- The AES Rijndael polynomial $m(x)$ divides $x^{51} - 1$ over $\mathbb{F}_2$. -/
theorem aesModPoly_dvd_X_pow_51_sub_one :
    aesModPoly ∣ (X ^ 51 - 1 : (ZMod 2)[X]) := by
  refine ⟨X ^ 43 + X ^ 39 + X ^ 38 + X ^ 36 + X ^ 33 + X ^ 31 + X ^ 30 + X ^ 27 + X ^ 26 +
    X ^ 24 + X ^ 23 + X ^ 22 + X ^ 21 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 14 + X ^ 13 + X ^ 10 +
    X ^ 7 + X ^ 6 + X ^ 2 + X + 1, ?_⟩
  rw [aesModPoly_def]
  ring_nf
  simp only [two_eq_zero_poly, four_eq_zero_poly, neg_one_eq_one_poly, mul_zero, add_zero]

/-- The polynomials $x^3 - 1$ and $m(x) = x^8 + x^4 + x^3 + x + 1$ are coprime over
$\mathbb{F}_2$. -/
theorem isCoprime_X_cubed_sub_one_aesModPoly :
    IsCoprime (X ^ 3 - 1 : (ZMod 2)[X]) aesModPoly := by
  refine ⟨-(X ^ 6 + X ^ 3 + X ^ 2 + X + 1), X, ?_⟩
  rw [aesModPoly_def]
  ring_nf
  simp only [two_eq_zero_poly, mul_zero, add_zero]

private lemma pow_three_eq_one_of_pow_51_of_pow_two_pow_sub_one {R : Type*} [CommSemiring R]
    {a : R} (h51 : a ^ 51 = 1) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (hk : a ^ (2 ^ k - 1) = 1) :
    a ^ 3 = 1 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : a ^ 1 = 1 := hk
    calc a ^ 3 = (a ^ 1) ^ 3 := by ring
      _ = 1 := by rw [h1, one_pow]
  · exact hk
  · have h7 : a ^ 7 = 1 := hk
    calc a ^ 3 = 1 ^ 2 * a ^ 3 := by rw [one_pow, one_mul]
      _ = (a ^ 51) ^ 2 * a ^ 3 := by rw [h51]
      _ = (a ^ 7) ^ 15 := by ring
      _ = 1 := by rw [h7, one_pow]
  · have h15 : a ^ 15 = 1 := hk
    calc a ^ 3 = 1 ^ 2 * a ^ 3 := by rw [one_pow, one_mul]
      _ = (a ^ 51) ^ 2 * a ^ 3 := by rw [h51]
      _ = (a ^ 15) ^ 7 := by ring
      _ = 1 := by rw [h15, one_pow]
  · have h31 : a ^ 31 = 1 := hk
    calc a ^ 3 = 1 ^ 18 * a ^ 3 := by rw [one_pow, one_mul]
      _ = (a ^ 31) ^ 18 * a ^ 3 := by rw [h31]
      _ = (a ^ 51) ^ 11 := by ring
      _ = 1 := by rw [h51, one_pow]
  · have h63 : a ^ 63 = 1 := hk
    calc a ^ 3 = 1 ^ 4 * a ^ 3 := by rw [one_pow, one_mul]
      _ = (a ^ 63) ^ 4 * a ^ 3 := by rw [h63]
      _ = (a ^ 51) ^ 5 := by ring
      _ = 1 := by rw [h51, one_pow]
  · have h127 : a ^ 127 = 1 := hk
    calc a ^ 3 = 1 ^ 6 * a ^ 3 := by rw [one_pow, one_mul]
      _ = (a ^ 127) ^ 6 * a ^ 3 := by rw [h127]
      _ = (a ^ 51) ^ 15 := by ring
      _ = 1 := by rw [h51, one_pow]

private lemma not_irreducible_dvd_aesModPoly_of_natDegree_le_seven {p : (ZMod 2)[X]}
    (hp : Irreducible p) (hdvd : p ∣ aesModPoly) (hdeg : p.natDegree ≤ 7) : False := by
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let pb : PowerBasis (ZMod 2) (AdjoinRoot p) := AdjoinRoot.powerBasis hp.ne_zero
  let e : AdjoinRoot p ≃ (Fin pb.dim → ZMod 2) := pb.basis.equivFun.toEquiv
  let _ : Fintype (AdjoinRoot p) := Fintype.ofEquiv (Fin pb.dim → ZMod 2) e.symm
  have hcard : Fintype.card (AdjoinRoot p) = 2 ^ p.natDegree := by
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  set α : AdjoinRoot p := AdjoinRoot.root p
  have hp51 : p ∣ (X ^ 51 - 1 : (ZMod 2)[X]) := dvd_trans hdvd aesModPoly_dvd_X_pow_51_sub_one
  have hmk51 : AdjoinRoot.mk p (X ^ 51 - 1 : (ZMod 2)[X]) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr hp51
  have hα51 : α ^ 51 = 1 := by
    rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero] at hmk51
    exact hmk51
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 51 ≠ 0)] at hα51
    exact zero_ne_one hα51
  have hα_card : α ^ (2 ^ p.natDegree - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one α hα0
  have hdeg_pos : 1 ≤ p.natDegree := hp.natDegree_pos
  have hα3 : α ^ 3 = 1 :=
    pow_three_eq_one_of_pow_51_of_pow_two_pow_sub_one hα51 hdeg_pos hdeg hα_card
  have hmk3 : AdjoinRoot.mk p (X ^ 3 - 1 : (ZMod 2)[X]) = 0 := by
    rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X, hα3, sub_self]
  have hp3 : p ∣ (X ^ 3 - 1 : (ZMod 2)[X]) := AdjoinRoot.mk_eq_zero.mp hmk3
  exact hp.not_isUnit (isCoprime_X_cubed_sub_one_aesModPoly.isUnit_of_dvd' hp3 hdvd)

/-- The AES Rijndael polynomial $m(x) = x^8 + x^4 + x^3 + x + 1$ is irreducible over
$\mathbb{F}_2$. -/
theorem irreducible_aesModPoly : Irreducible aesModPoly := by
  have hnot_unit : ¬ IsUnit aesModPoly := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_aesModPoly] at h0
    omega
  refine ⟨hnot_unit, fun f g hfg ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hf_unit, hg_unit⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact aesModPoly_ne_zero (by rw [hfg, zero_mul])
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact aesModPoly_ne_zero (by rw [hfg, mul_zero])
  have hf_pos : 0 < f.natDegree := by
    by_contra hle
    have h0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos hle
    exact hf_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸
        Polynomial.degree_C (by rintro hC; exact hf0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hC, map_zero]))))
  have hg_pos : 0 < g.natDegree := by
    by_contra hle
    have h0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos hle
    exact hg_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸
        Polynomial.degree_C (by rintro hC; exact hg0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hC, map_zero]))))
  have hsum : f.natDegree + g.natDegree = 8 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, natDegree_aesModPoly]
  rcases WfDvdMonoid.exists_irreducible_factor hf_unit hf0 with ⟨p, hp, hpf⟩
  have hpm : p ∣ aesModPoly := dvd_trans hpf ⟨g, hfg⟩
  have hp_le : p.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hpf hf0
  exact not_irreducible_dvd_aesModPoly_of_natDegree_le_seven hp hpm (by omega)

/-- The AES finite field $\mathbb{F}_{2^8} = \mathbb{F}_2[x] / (x^8 + x^4 + x^3 + x + 1)$. -/
def AesField : Type := AdjoinRoot aesModPoly

/-- Canonical `Field` instance on `AesField`. -/
instance instFieldAesField : Field AesField :=
  let _ : Fact (Irreducible aesModPoly) := ⟨irreducible_aesModPoly⟩
  inferInstanceAs (Field (AdjoinRoot aesModPoly))

/-- Canonical `ZMod 2`-algebra instance on `AesField`. -/
instance instAlgebraZModTwoAesField : Algebra (ZMod 2) AesField :=
  inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot aesModPoly))

/-- The canonical power basis $1, x, x^2, \dots, x^7$ of `AesField` over `ZMod 2`. -/
def aesPowerBasis : PowerBasis (ZMod 2) AesField :=
  AdjoinRoot.powerBasis aesModPoly_ne_zero

/-- The dimension of `aesPowerBasis` is $8$. -/
theorem aesPowerBasis_dim : aesPowerBasis.dim = 8 := by
  rw [aesPowerBasis, AdjoinRoot.powerBasis_dim, natDegree_aesModPoly]

/-- The $\mathbb{F}_2$-basis of `AesField` indexed by `Fin 8`, sending $i$ to $x^i$. -/
def aesBasis : Module.Basis (Fin 8) (ZMod 2) AesField :=
  aesPowerBasis.basis.reindex (finCongr aesPowerBasis_dim)

/-- Linear coordinate equivalence `AesField ≃ₗ[ZMod 2] (Fin 8 → ZMod 2)` with respect to the
monomial basis $1, x, \dots, x^7$. -/
def aesCoordEquiv : AesField ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  aesBasis.equivFun

/-- Canonical `Fintype` instance on `AesField`. -/
instance fintype_aesField : Fintype AesField :=
  Fintype.ofEquiv (Fin 8 → ZMod 2) aesCoordEquiv.toEquiv.symm

/-- `AesField` is finite. -/
instance finite_aesField : Finite AesField :=
  Finite.of_fintype AesField

/-- Ring equivalence identifying `AesField` with `AdjoinRoot aesModPoly`. -/
def aesFieldAlgEquiv : AesField ≃ₐ[ZMod 2] AdjoinRoot aesModPoly :=
  AlgEquiv.refl

/-- The degree of `AesField` over $\mathbb{F}_2$ (`ZMod 2`) is $8$. -/
theorem finrank_aesField : Module.finrank (ZMod 2) AesField = 8 := by
  rw [Module.finrank_eq_card_basis aesBasis, Fintype.card_fin]

/-- The cardinality of `AesField` is $256 = 2^8$. -/
theorem natCard_aesField : Nat.card AesField = 256 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := AesField), Nat.card_zmod, finrank_aesField]
  rfl

/-- The canonical generator $x = \mathrm{AdjoinRoot.root}\ m$ of `AesField`. -/
def aesX : AesField :=
  AdjoinRoot.root aesModPoly

/-- Identification of `aesFieldAlgEquiv aesX` with `AdjoinRoot.root aesModPoly`. -/
theorem aesFieldAlgEquiv_aesX :
    aesFieldAlgEquiv aesX = AdjoinRoot.root aesModPoly := by rfl

private lemma two_eq_zero_aesField : (2 : AesField) = 0 := by
  rw [← Nat.cast_two, ← map_natCast (algebraMap (ZMod 2) AesField), ZMod.natCast_self, map_zero]

private lemma three_eq_one_aesField : (3 : AesField) = 1 := by
  linear_combination two_eq_zero_aesField

private lemma neg_eq_self_aesField (a : AesField) : -a = a := by
  linear_combination -a * two_eq_zero_aesField

/-- In `AesField`, the generator $x$ satisfies the defining relation
$x^8 + x^4 + x^3 + x + 1 = 0$. -/
theorem aesModPoly_aesX_eq_zero :
    aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1 = 0 := by
  apply aesFieldAlgEquiv.injective
  rw [map_add, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_one, map_zero,
    aesFieldAlgEquiv_aesX]
  calc
    AdjoinRoot.root aesModPoly ^ 8 + AdjoinRoot.root aesModPoly ^ 4 +
        AdjoinRoot.root aesModPoly ^ 3 + AdjoinRoot.root aesModPoly + 1
        = AdjoinRoot.mk aesModPoly (X ^ 8 + X ^ 4 + X ^ 3 + X + 1) := by
          simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X]
    _ = AdjoinRoot.mk aesModPoly aesModPoly := by rfl
    _ = 0 := AdjoinRoot.mk_self

/-- Reduction of $x^8$ in `AesField`: $x^8 = x^4 + x^3 + x + 1$. -/
theorem aesX_pow_eight :
    aesX ^ 8 = aesX ^ 4 + aesX ^ 3 + aesX + 1 := by
  calc
    aesX ^ 8 = (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) -
        (aesX ^ 4 + aesX ^ 3 + aesX + 1) := by ring
    _ = 0 - (aesX ^ 4 + aesX ^ 3 + aesX + 1) := by rw [aesModPoly_aesX_eq_zero]
    _ = aesX ^ 4 + aesX ^ 3 + aesX + 1 := by rw [zero_sub, neg_eq_self_aesField]

/-- The $i$-th basis vector of `aesBasis` is $x^i$. -/
theorem aesBasis_apply (i : Fin 8) :
    aesBasis i = aesX ^ (i : ℕ) := by
  rw [aesBasis, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
    PowerBasis.basis_eq_pow]
  change (AdjoinRoot.powerBasis aesModPoly_ne_zero).gen ^
      (Fin.cast aesPowerBasis_dim.symm i : ℕ) = _
  rw [AdjoinRoot.powerBasis_gen, Fin.val_cast]
  rfl

/-- Coordinate evaluation of basis vectors: `aesCoordEquiv (aesBasis i) j = if i = j then 1 else 0`.
-/
@[simp]
theorem aesCoordEquiv_aesBasis (i j : Fin 8) :
    aesCoordEquiv (aesBasis i) j = if i = j then 1 else 0 := by
  rw [aesCoordEquiv, Module.Basis.equivFun_self]

/-- Coordinate evaluation at `1` in `AesField`. -/
theorem aesCoordEquiv_one (j : Fin 8) :
    aesCoordEquiv 1 j = if (0 : Fin 8) = j then 1 else 0 := by
  have h1 : (1 : AesField) = aesBasis 0 := by rw [aesBasis_apply]; simp
  rw [h1, aesCoordEquiv_aesBasis]

/-- Coordinate evaluation at `aesX` in `AesField`. -/
theorem aesCoordEquiv_aesX (j : Fin 8) :
    aesCoordEquiv aesX j = if (1 : Fin 8) = j then 1 else 0 := by
  have h1 : aesX = aesBasis 1 := by rw [aesBasis_apply]; simp
  rw [h1, aesCoordEquiv_aesBasis]

/-- Coordinate evaluation at `aesX ^ 2` in `AesField`. -/
theorem aesCoordEquiv_aesX_pow_two (j : Fin 8) :
    aesCoordEquiv (aesX ^ 2) j = if (2 : Fin 8) = j then 1 else 0 := by
  have h1 : aesX ^ 2 = aesBasis 2 := by rw [aesBasis_apply]; rfl
  rw [h1, aesCoordEquiv_aesBasis]

/-- Coordinate evaluation at `aesX ^ 3` in `AesField`. -/
theorem aesCoordEquiv_aesX_pow_three (j : Fin 8) :
    aesCoordEquiv (aesX ^ 3) j = if (3 : Fin 8) = j then 1 else 0 := by
  have h1 : aesX ^ 3 = aesBasis 3 := by rw [aesBasis_apply]; rfl
  rw [h1, aesCoordEquiv_aesBasis]

/-- Coordinate evaluation at `aesX ^ 4` in `AesField`. -/
theorem aesCoordEquiv_aesX_pow_four (j : Fin 8) :
    aesCoordEquiv (aesX ^ 4) j = if (4 : Fin 8) = j then 1 else 0 := by
  have h1 : aesX ^ 4 = aesBasis 4 := by rw [aesBasis_apply]; rfl
  rw [h1, aesCoordEquiv_aesBasis]

/-- Coordinate evaluation at `aesX ^ 5` in `AesField`. -/
theorem aesCoordEquiv_aesX_pow_five (j : Fin 8) :
    aesCoordEquiv (aesX ^ 5) j = if (5 : Fin 8) = j then 1 else 0 := by
  have h1 : aesX ^ 5 = aesBasis 5 := by rw [aesBasis_apply]; rfl
  rw [h1, aesCoordEquiv_aesBasis]

/-- Coordinate evaluation at `aesX ^ 6` in `AesField`. -/
theorem aesCoordEquiv_aesX_pow_six (j : Fin 8) :
    aesCoordEquiv (aesX ^ 6) j = if (6 : Fin 8) = j then 1 else 0 := by
  have h1 : aesX ^ 6 = aesBasis 6 := by rw [aesBasis_apply]; rfl
  rw [h1, aesCoordEquiv_aesBasis]

/-- Coordinate evaluation at `aesX ^ 7` in `AesField`. -/
theorem aesCoordEquiv_aesX_pow_seven (j : Fin 8) :
    aesCoordEquiv (aesX ^ 7) j = if (7 : Fin 8) = j then 1 else 0 := by
  have h1 : aesX ^ 7 = aesBasis 7 := by rw [aesBasis_apply]; rfl
  rw [h1, aesCoordEquiv_aesBasis]

/-- Expansion of `aesCoordEquiv.symm v` in the monomial basis $1, x, \dots, x^7$. -/
theorem aesCoordEquiv_symm_apply (v : Fin 8 → ZMod 2) :
    aesCoordEquiv.symm v =
      v 0 • 1 + v 1 • aesX + v 2 • aesX ^ 2 + v 3 • aesX ^ 3 +
        v 4 • aesX ^ 4 + v 5 • aesX ^ 5 + v 6 • aesX ^ 6 + v 7 • aesX ^ 7 := by
  rw [aesCoordEquiv, Module.Basis.equivFun_symm_apply, Fin.sum_univ_eight]
  simp only [aesBasis_apply]
  norm_num

/-- Basis-sum expansion of `aesCoordEquiv.symm v`. -/
theorem aesCoordEquiv_symm_eq_sum (v : Fin 8 → ZMod 2) :
    aesCoordEquiv.symm v = ∑ i : Fin 8, v i • aesBasis i := by
  rw [aesCoordEquiv, Module.Basis.equivFun_symm_apply]

/-! ### 2. The AES Linear Transformation $A$, Constant $b = \mathtt{0x63}$, and S-Box $S$ -/

private lemma two_eq_zero_zmod : (2 : ZMod 2) = 0 := rfl

/-- The FIPS 197 $\mathbb{F}_2$-linear byte transformation on `Fin 8 → ZMod 2`:
$(A v)_i = v_i + v_{i+4} + v_{i+5} + v_{i+6} + v_{i+7}$ (with indices modulo $8$ in `Fin 8`). -/
def aesByteLinearMap : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun v i := v i + v (i + 4) + v (i + 5) + v (i + 6) + v (i + 7)
  map_add' u v := by
    ext i
    dsimp only [Pi.add_apply]
    ring
  map_smul' c v := by
    ext i
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Pointwise evaluation of `aesByteLinearMap`. -/
@[simp, grind =]
theorem aesByteLinearMap_apply (v : Fin 8 → ZMod 2) (i : Fin 8) :
    aesByteLinearMap v i = v i + v (i + 4) + v (i + 5) + v (i + 6) + v (i + 7) := by rfl

/-- The inverse $\mathbb{F}_2$-linear byte transformation on `Fin 8 → ZMod 2`:
$(A^{-1} v)_i = v_{i+2} + v_{i+5} + v_{i+7}$ (with indices modulo $8$ in `Fin 8`). -/
def aesByteLinearInvMap : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun v i := v (i + 2) + v (i + 5) + v (i + 7)
  map_add' u v := by
    ext i
    dsimp only [Pi.add_apply]
    ring
  map_smul' c v := by
    ext i
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Pointwise evaluation of `aesByteLinearInvMap`. -/
@[simp, grind =]
theorem aesByteLinearInvMap_apply (v : Fin 8 → ZMod 2) (i : Fin 8) :
    aesByteLinearInvMap v i = v (i + 2) + v (i + 5) + v (i + 7) := by rfl

/-- `aesByteLinearInvMap` is a left inverse of `aesByteLinearMap`. -/
theorem aesByteLinearInvMap_aesByteLinearMap (v : Fin 8 → ZMod 2) :
    aesByteLinearInvMap (aesByteLinearMap v) = v := by
  ext i
  simp only [aesByteLinearInvMap_apply, aesByteLinearMap_apply]
  have h24 : i + 2 + 4 = i + 6 := by revert i; decide
  have h25 : i + 2 + 5 = i + 7 := by revert i; decide
  have h26 : i + 2 + 6 = i := by revert i; decide
  have h27 : i + 2 + 7 = i + 1 := by revert i; decide
  have h54 : i + 5 + 4 = i + 1 := by revert i; decide
  have h55 : i + 5 + 5 = i + 2 := by revert i; decide
  have h56 : i + 5 + 6 = i + 3 := by revert i; decide
  have h57 : i + 5 + 7 = i + 4 := by revert i; decide
  have h74 : i + 7 + 4 = i + 3 := by revert i; decide
  have h75 : i + 7 + 5 = i + 4 := by revert i; decide
  have h76 : i + 7 + 6 = i + 5 := by revert i; decide
  have h77 : i + 7 + 7 = i + 6 := by revert i; decide
  rw [h24, h25, h26, h27, h54, h55, h56, h57, h74, h75, h76, h77]
  linear_combination (v (i + 1) + v (i + 2) + v (i + 3) + v (i + 4) +
    v (i + 5) + v (i + 6) + v (i + 7)) * two_eq_zero_zmod

/-- `aesByteLinearInvMap` is a right inverse of `aesByteLinearMap`. -/
theorem aesByteLinearMap_aesByteLinearInvMap (v : Fin 8 → ZMod 2) :
    aesByteLinearMap (aesByteLinearInvMap v) = v := by
  ext i
  simp only [aesByteLinearMap_apply, aesByteLinearInvMap_apply]
  have h42 : i + 4 + 2 = i + 6 := by revert i; decide
  have h45 : i + 4 + 5 = i + 1 := by revert i; decide
  have h47 : i + 4 + 7 = i + 3 := by revert i; decide
  have h52 : i + 5 + 2 = i + 7 := by revert i; decide
  have h55 : i + 5 + 5 = i + 2 := by revert i; decide
  have h57 : i + 5 + 7 = i + 4 := by revert i; decide
  have h62 : i + 6 + 2 = i := by revert i; decide
  have h65 : i + 6 + 5 = i + 3 := by revert i; decide
  have h67 : i + 6 + 7 = i + 5 := by revert i; decide
  have h72 : i + 7 + 2 = i + 1 := by revert i; decide
  have h75 : i + 7 + 5 = i + 4 := by revert i; decide
  have h77 : i + 7 + 7 = i + 6 := by revert i; decide
  rw [h42, h45, h47, h52, h55, h57, h62, h65, h67, h72, h75, h77]
  linear_combination (v (i + 1) + v (i + 2) + v (i + 3) + v (i + 4) +
    v (i + 5) + v (i + 6) + v (i + 7)) * two_eq_zero_zmod

/-- Linear composition `aesByteLinearInvMap.comp aesByteLinearMap = LinearMap.id`. -/
theorem aesByteLinearInvMap_comp_aesByteLinearMap :
    aesByteLinearInvMap.comp aesByteLinearMap = LinearMap.id :=
  DFunLike.ext _ _ aesByteLinearInvMap_aesByteLinearMap

/-- Linear composition `aesByteLinearMap.comp aesByteLinearInvMap = LinearMap.id`. -/
theorem aesByteLinearMap_comp_aesByteLinearInvMap :
    aesByteLinearMap.comp aesByteLinearInvMap = LinearMap.id :=
  DFunLike.ext _ _ aesByteLinearMap_aesByteLinearInvMap

/-- The FIPS 197 AES byte linear transformation as a linear equivalence on `Fin 8 → ZMod 2`. -/
def aesByteLinearEquiv : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearEquiv.ofLinearMap aesByteLinearMap aesByteLinearInvMap
    aesByteLinearMap_comp_aesByteLinearInvMap aesByteLinearInvMap_comp_aesByteLinearMap

/-- The invertible $\mathbb{F}_2$-linear transformation $A : \mathbb{F}_{2^8} \simeq_{\mathbb{F}_2}
\mathbb{F}_{2^8}$ of the AES S-box, transported from `aesByteLinearEquiv` via the monomial basis
$1, x, \dots, x^7$. -/
def aesLinearEquiv : AesField ≃ₗ[ZMod 2] AesField :=
  aesCoordEquiv.trans (aesByteLinearEquiv.trans aesCoordEquiv.symm)

/-- Definitional unfolding of `aesLinearEquiv`. -/
theorem aesLinearEquiv_def :
    aesLinearEquiv = aesCoordEquiv.trans (aesByteLinearEquiv.trans aesCoordEquiv.symm) := by rfl

/-- Forward application of `aesLinearEquiv` via coordinates. -/
theorem aesLinearEquiv_apply (x : AesField) :
    aesLinearEquiv x = aesCoordEquiv.symm (aesByteLinearMap (aesCoordEquiv x)) := by rfl

/-- Inverse application of `aesLinearEquiv` via coordinates. -/
theorem aesLinearEquiv_symm_apply (x : AesField) :
    aesLinearEquiv.symm x = aesCoordEquiv.symm (aesByteLinearInvMap (aesCoordEquiv x)) := by rfl

private def eb (k : Fin 8) : Fin 8 → ZMod 2 := fun j ↦ if k = j then 1 else 0

private lemma aesLinearEquiv_aesBasis (k : Fin 8) :
    aesLinearEquiv (aesBasis k) =
      aesByteLinearMap (eb k) 0 • 1 + aesByteLinearMap (eb k) 1 • aesX +
        aesByteLinearMap (eb k) 2 • aesX ^ 2 + aesByteLinearMap (eb k) 3 • aesX ^ 3 +
        aesByteLinearMap (eb k) 4 • aesX ^ 4 + aesByteLinearMap (eb k) 5 • aesX ^ 5 +
        aesByteLinearMap (eb k) 6 • aesX ^ 6 + aesByteLinearMap (eb k) 7 • aesX ^ 7 := by
  change aesCoordEquiv.symm (aesByteLinearMap (aesCoordEquiv (aesBasis k))) = _
  have hcoord : aesCoordEquiv (aesBasis k) = eb k := by
    ext j
    exact aesCoordEquiv_aesBasis k j
  rw [hcoord, aesCoordEquiv_symm_apply]

/-- Evaluation of $A$ on $1$: $A(1) = x^4 + x^3 + x^2 + x + 1$ ($\mathtt{0x1F}$). -/
theorem aesLinearEquiv_one :
    aesLinearEquiv 1 = aesX ^ 4 + aesX ^ 3 + aesX ^ 2 + aesX + 1 := by
  have h1 : (1 : AesField) = aesBasis 0 := by rw [aesBasis_apply]; simp
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (1 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
      (1 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (0 : ZMod 2) • aesX ^ 5 +
      (0 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- Evaluation of $A$ on $x$: $A(x) = x^5 + x^4 + x^3 + x^2 + x$ ($\mathtt{0x3E}$). -/
theorem aesLinearEquiv_aesX :
    aesLinearEquiv aesX = aesX ^ 5 + aesX ^ 4 + aesX ^ 3 + aesX ^ 2 + aesX := by
  have h1 : aesX = aesBasis 1 := by rw [aesBasis_apply]; simp
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (0 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
      (1 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
      (0 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- Evaluation of $A$ on $x^2$: $A(x^2) = x^6 + x^5 + x^4 + x^3 + x^2$ ($\mathtt{0x7C}$). -/
theorem aesLinearEquiv_aesX_pow_two :
    aesLinearEquiv (aesX ^ 2) = aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX ^ 3 + aesX ^ 2 := by
  have h1 : aesX ^ 2 = aesBasis 2 := by rw [aesBasis_apply]; rfl
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (0 : ZMod 2) • 1 + (0 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
      (1 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
      (1 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- Evaluation of $A$ on $x^3$: $A(x^3) = x^7 + x^6 + x^5 + x^4 + x^3$ ($\mathtt{0xF8}$). -/
theorem aesLinearEquiv_aesX_pow_three :
    aesLinearEquiv (aesX ^ 3) = aesX ^ 7 + aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX ^ 3 := by
  have h1 : aesX ^ 3 = aesBasis 3 := by rw [aesBasis_apply]; rfl
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (0 : ZMod 2) • 1 + (0 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
      (1 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
      (1 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- Evaluation of $A$ on $x^4$: $A(x^4) = x^7 + x^6 + x^5 + x^4 + 1$ ($\mathtt{0xF1}$). -/
theorem aesLinearEquiv_aesX_pow_four :
    aesLinearEquiv (aesX ^ 4) = aesX ^ 7 + aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + 1 := by
  have h1 : aesX ^ 4 = aesBasis 4 := by rw [aesBasis_apply]; rfl
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (1 : ZMod 2) • 1 + (0 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
      (0 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
      (1 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- Evaluation of $A$ on $x^5$: $A(x^5) = x^7 + x^6 + x^5 + x + 1$ ($\mathtt{0xE3}$). -/
theorem aesLinearEquiv_aesX_pow_five :
    aesLinearEquiv (aesX ^ 5) = aesX ^ 7 + aesX ^ 6 + aesX ^ 5 + aesX + 1 := by
  have h1 : aesX ^ 5 = aesBasis 5 := by rw [aesBasis_apply]; rfl
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (1 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
      (0 : ZMod 2) • aesX ^ 3 + (0 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
      (1 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- Evaluation of $A$ on $x^6$: $A(x^6) = x^7 + x^6 + x^2 + x + 1$ ($\mathtt{0xC7}$). -/
theorem aesLinearEquiv_aesX_pow_six :
    aesLinearEquiv (aesX ^ 6) = aesX ^ 7 + aesX ^ 6 + aesX ^ 2 + aesX + 1 := by
  have h1 : aesX ^ 6 = aesBasis 6 := by rw [aesBasis_apply]; rfl
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (1 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
      (0 : ZMod 2) • aesX ^ 3 + (0 : ZMod 2) • aesX ^ 4 + (0 : ZMod 2) • aesX ^ 5 +
      (1 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- Evaluation of $A$ on $x^7$: $A(x^7) = x^7 + x^3 + x^2 + x + 1$ ($\mathtt{0x8F}$). -/
theorem aesLinearEquiv_aesX_pow_seven :
    aesLinearEquiv (aesX ^ 7) = aesX ^ 7 + aesX ^ 3 + aesX ^ 2 + aesX + 1 := by
  have h1 : aesX ^ 7 = aesBasis 7 := by rw [aesBasis_apply]; rfl
  nth_rw 1 [h1]
  rw [aesLinearEquiv_aesBasis]
  change (1 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
      (1 : ZMod 2) • aesX ^ 3 + (0 : ZMod 2) • aesX ^ 4 + (0 : ZMod 2) • aesX ^ 5 +
      (0 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = _
  simp only [one_smul, zero_smul]
  ring

/-- The AES S-box affine translation constant $b = x^6 + x^5 + x + 1 = \mathtt{0x63}$. -/
def aesB : AesField :=
  aesX ^ 6 + aesX ^ 5 + aesX + 1

/-- Definitional unfolding of `aesB`. -/
theorem aesB_def : aesB = aesX ^ 6 + aesX ^ 5 + aesX + 1 := by rfl

/-- The multiplicative inverse of $b = \mathtt{0x63}$ in `AesField` is
$b^{-1} = x^7 + x^6 + x^4 + x + 1 = \mathtt{0xD3}$. -/
theorem aesB_inv :
    aesB⁻¹ = aesX ^ 7 + aesX ^ 6 + aesX ^ 4 + aesX + 1 := by
  apply inv_eq_of_mul_eq_one_right
  have h : aesB * (aesX ^ 7 + aesX ^ 6 + aesX ^ 4 + aesX + 1) =
      1 + (aesX ^ 5 + aesX ^ 3 + aesX ^ 2) * (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aesB_def]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, mul_zero, mul_one, add_zero]
  rw [h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- The AES constant $b = \mathtt{0x63}$ is nonzero. -/
theorem aesB_ne_zero : aesB ≠ 0 := by
  intro h0
  have hcoord := congrFun (congrArg aesCoordEquiv h0) 0
  rw [aesB_def] at hcoord
  simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply, aesCoordEquiv_aesX_pow_six,
    aesCoordEquiv_aesX_pow_five, aesCoordEquiv_aesX, aesCoordEquiv_one] at hcoord
  revert hcoord
  decide

/-- The AES Rijndael S-box $S = \sigma_{A, b} : \mathbb{F}_{2^8} \to \mathbb{F}_{2^8}$,
defined by $S(z) = A(z^{-1}) + b$ with $0^{-1} = 0$. -/
def aesSbox : AesField → AesField :=
  sigmaAffine aesLinearEquiv aesB

/-- Definitional unfolding of `aesSbox`. -/
theorem aesSbox_def : aesSbox = sigmaAffine aesLinearEquiv aesB := by rfl

/-- Pointwise evaluation of `aesSbox`. -/
@[simp, grind =]
theorem aesSbox_apply (z : AesField) :
    aesSbox z = aesLinearEquiv z⁻¹ + aesB := by
  rw [aesSbox_def, sigmaAffine_apply]

/-- The AES S-box $S : \mathbb{F}_{2^8} \to \mathbb{F}_{2^8}$ is a bijection. -/
theorem aesSbox_bijective : Function.Bijective aesSbox :=
  sigmaAffine_bijective aesLinearEquiv aesB

/-- The AES S-box $S : \mathbb{F}_{2^8} \to \mathbb{F}_{2^8}$ is injective. -/
theorem aesSbox_injective : Function.Injective aesSbox :=
  aesSbox_bijective.injective

/-- The AES S-box $S : \mathbb{F}_{2^8} \to \mathbb{F}_{2^8}$ is surjective. -/
theorem aesSbox_surjective : Function.Surjective aesSbox :=
  aesSbox_bijective.surjective

end

end Papers.arxiv_2206_14980
