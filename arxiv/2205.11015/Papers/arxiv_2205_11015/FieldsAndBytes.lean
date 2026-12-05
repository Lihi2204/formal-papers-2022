module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xinh Dinh, Luu Y Nhi Nguyen, Lakshmi J.
   Mohan, Serdar Boztas, Tran Thi Luong, Son Hoang Dau, "Practical Considerations in Repairing
   Reed-Solomon Codes", arXiv:2205.11015 (v1), https://arxiv.org/abs/2205.11015. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases

/-!
# Finite Fields, Byte Representations, and Coding Preliminaries

This module formalizes the finite-field tower $\mathbb{F}_2 \subseteq \mathbb{F}_{16} \subseteq
\mathbb{F}_{256}$ defined by the Conway polynomials $X^4 + X + 1$ and
$X^8 + X^4 + X^3 + X^2 + 1$, the integer/byte representations $[0, 15]$ and $[0, 255]$ with
bitwise XOR addition, the primitive elements $\mathbf{z}_{16}$ and $\mathbf{z}$, canonical algebra
equivalences to `GaloisField 2 4` and `GaloisField 2 8`, and the field trace, subspace polynomial,
and linear-code definitions used throughout `Papers.arxiv_2205_11015`.

## Main declarations

* `f16Conway`, `f256Conway`, `F16`, `F256`, `z16`, `z256`: Conway polynomials, quotient fields
  $\mathbb{F}_{16}$ and $\mathbb{F}_{256}$, and their distinguished primitive roots.
* `nibbleToF16`, `byteToF256`, `byteToF256_xor`, `mulByZ16`, `mulByZ256`, `z16_pow_eq`,
  `z256_pow_eq`: computable integer/byte representations, bitwise XOR additivity, and fast
  power-table evaluation for $\mathbf{z}_{16}^k$ and $\mathbf{z}^k$.
* `orderOf_z16`, `orderOf_z256`, `z256_pow_255`, `z16_pow_15`: multiplicative primitivity of
  $\mathbf{z}_{16}$ (order `15`) and $\mathbf{z}$ (order `255`).
* `embedF16F256`, `algEquivGaloisField16`, `algEquivGaloisField256`: subfield embedding
  $\mathbb{F}_{16} \hookrightarrow \mathbb{F}_{256}$ (`z16 ↦ z256 ^ 17`) and canonical algebra
  isomorphisms to `GaloisField 2 4` and `GaloisField 2 8`.
* `fieldTrace`, `subspacePoly`: field trace $\mathrm{Tr}_{K/F}$ and subspace polynomial $L_W(X)$
  bridged directly to `Algebra.trace` and `Submodule.subspacePolynomial`.

## Source correspondence

* `V2-ISIT-RS-PracticalConsiderations.tex` (`arXiv:2205.11015v1`,
  Section 2 , Section 3.2, Section 4.2):
  * Byte representation of $\mathbb{F}_{256}$ and bitwise XOR addition: `byteToF256`,
    `byteToF256_xor`, `byteToF256_six_eq`, `byteToF256_122_eq`.
  * Conway polynomial $\mathbf{z}^8 + \mathbf{z}^4 + \mathbf{z}^3 + \mathbf{z}^2 + 1 = 0$ and
    primitive element $\mathbf{z} = 2$: `f256Conway`, `z256`, `orderOf_z256`.
  * Conway polynomial $\mathbf{z}_{16}^4 + \mathbf{z}_{16} + 1 = 0$ and primitive element
    $\mathbf{z}_{16}$: `f16Conway`, `z16`, `orderOf_z16`, `embedF16F256`.
  * Field trace, subspace polynomial $L_W(x)$, linear $[n, k]$ codes, dual codes, and generator /
    parity-check matrices: `fieldTrace`, `subspacePoly`, `TauCeti.LinearCode`,
    `Submodule.euclideanDual`, `TauCeti.LinearCode.IsGeneratorMatrix`,
    `TauCeti.LinearCode.IsParityCheckMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11015

open Polynomial

/-! ### Conway polynomials over $\mathbb{F}_2$ and irreducibility -/

/-- The Conway polynomial $X^4 + X + 1 \in \mathbb{F}_2[X]$ defining $\mathbb{F}_{16}$. -/
@[expose] noncomputable def f16Conway : (ZMod 2)[X] :=
  X ^ 4 + X + 1

/-- Definitional equation for `f16Conway`. -/
theorem f16Conway_def : f16Conway = X ^ 4 + X + 1 := rfl

/-- The Conway polynomial $X^8 + X^4 + X^3 + X^2 + 1 \in \mathbb{F}_2[X]$ defining
$\mathbb{F}_{256}$. -/
@[expose] noncomputable def f256Conway : (ZMod 2)[X] :=
  X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1

/-- Definitional equation for `f256Conway`. -/
theorem f256Conway_def : f256Conway = X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := rfl

private noncomputable def polyFromBitsNat (m d : ℕ) : (ZMod 2)[X] :=
  ∑ t ∈ Finset.range d, if m.testBit t then X ^ t else 0

private lemma sum_range_two_pow_lt (f : ℕ → ℕ) (hf : ∀ s, f s < 2) (n : ℕ) :
    (∑ s ∈ Finset.range n, f s * 2 ^ s) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hfk : f k ≤ 1 := by have := hf k; omega
    have hmul : f k * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hfk
    omega

private lemma testBit_sum_range_two_pow (f : ℕ → ℕ) (hf : ∀ s, f s < 2) (d t : ℕ) (ht : t < d) :
    (∑ s ∈ Finset.range d, f s * 2 ^ s).testBit t = (f t == 1) := by
  induction d with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases htn : t = n
    · subst htn
      have hlow : (∑ s ∈ Finset.range t, f s * 2 ^ s) < 2 ^ t :=
        sum_range_two_pow_lt f hf t
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
      have hft := hf t
      interval_cases hval : f t <;> decide
    · have hlt : t < n := by omega
      have hdvd : 2 ^ (t + 1) ∣ f n * 2 ^ n :=
        dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
      obtain ⟨q, hq⟩ := hdvd
      have hq' : f n * 2 ^ n = (2 * q) * 2 ^ t := by
        rw [hq, pow_succ]
        ring
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      rw [hq', Nat.add_mul_div_right _ _ (by positivity),
        Nat.add_mul_mod_self_left]
      have hih := ih hlt
      simp only [Nat.testBit_eq_decide_div_mod_eq] at hih
      exact hih

private lemma coeff_polyFromBitsNat (m d s : ℕ) :
    (polyFromBitsNat m d).coeff s = if s < d ∧ m.testBit s then 1 else 0 := by
  rw [polyFromBitsNat, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hs : s < d
  · rw [Finset.sum_eq_single s]
    · by_cases hm : m.testBit s <;> simp [hs, hm]
    · intro r _ hrs
      by_cases hm : m.testBit r <;> simp [hm, hrs.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr hs))
  · rw [Finset.sum_eq_zero]
    · simp [hs]
    · intro r hr
      have hrd : r < d := Finset.mem_range.mp hr
      by_cases hm : m.testBit r
      · rw [ite_eq_left hm, Polynomial.coeff_X_pow]
        exact ite_eq_right (by omega)
      · rw [ite_eq_right hm, Polynomial.coeff_zero]

private lemma polyFromBitsNat_lt_degree {p : (ZMod 2)[X]} {d : ℕ} (hp : p.natDegree < d) :
    ∃ m < 2 ^ d, polyFromBitsNat m d = p := by
  let k : ℕ := ∑ t ∈ Finset.range d, (p.coeff t).val * 2 ^ t
  have hf : ∀ s, (p.coeff s).val < 2 := fun s ↦ (p.coeff s).val_lt
  refine ⟨k, sum_range_two_pow_lt _ hf d, ?_⟩
  ext t
  rw [coeff_polyFromBitsNat]
  by_cases ht : t < d
  · have hbit : k.testBit t = ((p.coeff t).val == 1) :=
      testBit_sum_range_two_pow _ hf d t ht
    rcases hv : p.coeff t with ⟨v, hlt⟩
    interval_cases v
    · have hk0 : k.testBit t = false := by rw [hbit, hv]; rfl
      simp [ht, hk0]
      rfl
    · have hk1 : k.testBit t = true := by rw [hbit, hv]; rfl
      simp [ht, hk1]
      rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < t)]
    simp [ht]

private lemma coeff_mul_polyFromBitsNat (a d1 b d2 k : ℕ) :
    (polyFromBitsNat a d1 * polyFromBitsNat b d2).coeff k =
      ∑ i ∈ Finset.range (k + 1),
        (if i < d1 ∧ a.testBit i then (1 : ZMod 2) else 0) *
          (if k - i < d2 ∧ b.testBit (k - i) then 1 else 0) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (polyFromBitsNat a d1).coeff i * (polyFromBitsNat b d2).coeff j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_polyFromBitsNat, coeff_polyFromBitsNat]

private lemma natDegree_f16Conway : f16Conway.natDegree = 4 := by
  rw [f16Conway_def]
  compute_degree!

private lemma monic_f16Conway : f16Conway.Monic := by
  rw [f16Conway_def]
  monicity!

private lemma natDegree_f256Conway : f256Conway.natDegree = 8 := by
  rw [f256Conway_def]
  compute_degree!

private lemma monic_f256Conway : f256Conway.Monic := by
  rw [f256Conway_def]
  monicity!

private lemma polyFromBitsNat_19 : polyFromBitsNat 19 5 = f16Conway := by
  simp only [polyFromBitsNat, Finset.sum_range_succ, Finset.sum_range_zero, f16Conway_def,
    Nat.testBit_eq_decide_div_mod_eq]
  norm_num
  abel

private lemma polyFromBitsNat_285 : polyFromBitsNat 285 9 = f256Conway := by
  simp only [polyFromBitsNat, Finset.sum_range_succ, Finset.sum_range_zero, f256Conway_def,
    Nat.testBit_eq_decide_div_mod_eq]
  norm_num
  abel

private lemma not_dvd_f16Conway_of_degree_le_two {p : (ZMod 2)[X]}
    (hp : 1 ≤ p.natDegree ∧ p.natDegree ≤ 2) :
    ¬ p ∣ f16Conway := by
  rcases hp with ⟨hp1, hp2⟩
  intro hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact monic_f16Conway.ne_zero hq
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp1
  have hdeg := congrArg Polynomial.natDegree hq
  rw [natDegree_f16Conway, Polynomial.natDegree_mul hp0 hq0] at hdeg
  obtain ⟨a, ha_lt, rfl⟩ := polyFromBitsNat_lt_degree (d := 3) (by omega : p.natDegree < 3)
  obtain ⟨b, hb_lt, rfl⟩ := polyFromBitsNat_lt_degree (d := 4) (by omega : q.natDegree < 4)
  norm_num at ha_lt hb_lt
  have hcoeff : ∀ k : Fin 6,
      (∑ i ∈ Finset.range (k.1 + 1),
        (if i < 3 ∧ a.testBit i then (1 : ZMod 2) else 0) *
          (if k.1 - i < 4 ∧ b.testBit (k.1 - i) then 1 else 0)) =
        if k.1 < 5 ∧ (19 : ℕ).testBit k.1 then 1 else 0 := by
    intro k
    have hck := congrArg (fun f ↦ f.coeff k.1) hq.symm
    rw [coeff_mul_polyFromBitsNat, ← polyFromBitsNat_19, coeff_polyFromBitsNat] at hck
    exact hck
  have hall : ∀ (x : Fin 8) (y : Fin 16), ¬ ∀ k : Fin 6,
      (∑ i ∈ Finset.range (k.1 + 1),
        (if i < 3 ∧ x.1.testBit i then (1 : ZMod 2) else 0) *
          (if k.1 - i < 4 ∧ y.1.testBit (k.1 - i) then 1 else 0)) =
        if k.1 < 5 ∧ (19 : ℕ).testBit k.1 then 1 else 0 := by
    decide +kernel
  exact hall ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hcoeff

private lemma not_dvd_f256Conway_of_degree_le_four {p : (ZMod 2)[X]}
    (hp : 1 ≤ p.natDegree ∧ p.natDegree ≤ 4) :
    ¬ p ∣ f256Conway := by
  rcases hp with ⟨hp1, hp2⟩
  intro hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact monic_f256Conway.ne_zero hq
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp1
  have hdeg := congrArg Polynomial.natDegree hq
  rw [natDegree_f256Conway, Polynomial.natDegree_mul hp0 hq0] at hdeg
  obtain ⟨a, ha_lt, rfl⟩ := polyFromBitsNat_lt_degree (d := 5) (by omega : p.natDegree < 5)
  obtain ⟨b, hb_lt, rfl⟩ := polyFromBitsNat_lt_degree (d := 8) (by omega : q.natDegree < 8)
  norm_num at ha_lt hb_lt
  have hcoeff : ∀ k : Fin 12,
      (∑ i ∈ Finset.range (k.1 + 1),
        (if i < 5 ∧ a.testBit i then (1 : ZMod 2) else 0) *
          (if k.1 - i < 8 ∧ b.testBit (k.1 - i) then 1 else 0)) =
        if k.1 < 9 ∧ (285 : ℕ).testBit k.1 then 1 else 0 := by
    intro k
    have hck := congrArg (fun f ↦ f.coeff k.1) hq.symm
    rw [coeff_mul_polyFromBitsNat, ← polyFromBitsNat_285, coeff_polyFromBitsNat] at hck
    exact hck
  have hall : ∀ (x : Fin 32) (y : Fin 256), ¬ ∀ k : Fin 12,
      (∑ i ∈ Finset.range (k.1 + 1),
        (if i < 5 ∧ x.1.testBit i then (1 : ZMod 2) else 0) *
          (if k.1 - i < 8 ∧ y.1.testBit (k.1 - i) then 1 else 0)) =
        if k.1 < 9 ∧ (285 : ℕ).testBit k.1 then 1 else 0 := by
    decide +kernel
  exact hall ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hcoeff

/-- The Conway polynomial $X^4 + X + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_f16Conway : Irreducible f16Conway := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_f16Conway] at hdeg
    omega
  · have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact monic_f16Conway.ne_zero hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact monic_f16Conway.ne_zero hab
    have hdeg := congrArg Polynomial.natDegree hab
    rw [natDegree_f16Conway, Polynomial.natDegree_mul ha0 hb0] at hdeg
    by_cases ha_deg : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
        isUnit_iff_ne_zero.mpr (fun h0 ↦ ha0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, h0, C_0])),
        (Polynomial.eq_C_of_natDegree_eq_zero ha_deg).symm⟩
    · by_cases hb_deg : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
          isUnit_iff_ne_zero.mpr (fun h0 ↦ hb0 (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, h0, C_0])),
          (Polynomial.eq_C_of_natDegree_eq_zero hb_deg).symm⟩
      · exfalso
        by_cases hle : a.natDegree ≤ 2
        · exact not_dvd_f16Conway_of_degree_le_two ⟨by omega, hle⟩ ⟨b, hab⟩
        · exact not_dvd_f16Conway_of_degree_le_two ⟨by omega, by omega⟩
            ⟨a, hab.trans (mul_comm a b)⟩

/-- The Conway polynomial $X^8 + X^4 + X^3 + X^2 + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_f256Conway : Irreducible f256Conway := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_f256Conway] at hdeg
    omega
  · have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact monic_f256Conway.ne_zero hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact monic_f256Conway.ne_zero hab
    have hdeg := congrArg Polynomial.natDegree hab
    rw [natDegree_f256Conway, Polynomial.natDegree_mul ha0 hb0] at hdeg
    by_cases ha_deg : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
        isUnit_iff_ne_zero.mpr (fun h0 ↦ ha0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, h0, C_0])),
        (Polynomial.eq_C_of_natDegree_eq_zero ha_deg).symm⟩
    · by_cases hb_deg : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
          isUnit_iff_ne_zero.mpr (fun h0 ↦ hb0 (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, h0, C_0])),
          (Polynomial.eq_C_of_natDegree_eq_zero hb_deg).symm⟩
      · exfalso
        by_cases hle : a.natDegree ≤ 4
        · exact not_dvd_f256Conway_of_degree_le_four ⟨by omega, hle⟩ ⟨b, hab⟩
        · exact not_dvd_f256Conway_of_degree_le_four ⟨by omega, by omega⟩
            ⟨a, hab.trans (mul_comm a b)⟩

/-- Irreducibility instance for `f16Conway`. -/
instance instFactIrreducibleF16Conway : Fact (Irreducible f16Conway) :=
  ⟨irreducible_f16Conway⟩

/-- Irreducibility instance for `f256Conway`. -/
instance instFactIrreducibleF256Conway : Fact (Irreducible f256Conway) :=
  ⟨irreducible_f256Conway⟩

/-! ### Explicit quotient fields $\mathbb{F}_{16}$ and $\mathbb{F}_{256}$ -/

/-- The finite field $\mathbb{F}_{16} = \mathbb{F}_2[X] / (X^4 + X + 1)$. -/
abbrev F16 : Type :=
  AdjoinRoot f16Conway

/-- The finite field $\mathbb{F}_{256} = \mathbb{F}_2[X] / (X^8 + X^4 + X^3 + X^2 + 1)$. -/
abbrev F256 : Type :=
  AdjoinRoot f256Conway

/-- The distinguished primitive element $\mathbf{z}_{16} \in \mathbb{F}_{16}$ satisfying
$\mathbf{z}_{16}^4 + \mathbf{z}_{16} + 1 = 0$. -/
noncomputable def z16 : F16 :=
  AdjoinRoot.root f16Conway

/-- The distinguished primitive element $\mathbf{z} \in \mathbb{F}_{256}$ satisfying
$\mathbf{z}^8 + \mathbf{z}^4 + \mathbf{z}^3 + \mathbf{z}^2 + 1 = 0$. -/
noncomputable def z256 : F256 :=
  AdjoinRoot.root f256Conway

private lemma charP_F16 : CharP F16 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F16).injective 2

private lemma charP_F256 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2

/-- Minimal-polynomial relation $\mathbf{z}_{16}^4 + \mathbf{z}_{16} + 1 = 0$ in
$\mathbb{F}_{16}$. -/
theorem z16_minpoly_eq_zero : z16 ^ 4 + z16 + 1 = 0 := by
  have h := AdjoinRoot.aeval_eq (f := f16Conway) f16Conway
  rw [AdjoinRoot.mk_self, f16Conway_def] at h
  simp only [map_add, map_pow, map_one, Polynomial.aeval_X] at h
  exact h

/-- Reduction identity $\mathbf{z}_{16}^4 = \mathbf{z}_{16} + 1$ in $\mathbb{F}_{16}$. -/
theorem z16_pow_four : z16 ^ 4 = z16 + 1 := by
  have : CharP F16 2 := charP_F16
  have h := z16_minpoly_eq_zero
  have h2 : z16 ^ 4 + (z16 + 1) = 0 := by linear_combination h
  exact CharTwo.add_eq_zero.mp h2

/-- Minimal-polynomial relation $\mathbf{z}^8 + \mathbf{z}^4 + \mathbf{z}^3 + \mathbf{z}^2 + 1 = 0$
in $\mathbb{F}_{256}$. -/
theorem z256_minpoly_eq_zero : z256 ^ 8 + z256 ^ 4 + z256 ^ 3 + z256 ^ 2 + 1 = 0 := by
  have h := AdjoinRoot.aeval_eq (f := f256Conway) f256Conway
  rw [AdjoinRoot.mk_self, f256Conway_def] at h
  simp only [map_add, map_pow, map_one, Polynomial.aeval_X] at h
  exact h

/-- Reduction identity $\mathbf{z}^8 = \mathbf{z}^4 + \mathbf{z}^3 + \mathbf{z}^2 + 1$ in
$\mathbb{F}_{256}$. -/
theorem z256_pow_eight : z256 ^ 8 = z256 ^ 4 + z256 ^ 3 + z256 ^ 2 + 1 := by
  have : CharP F256 2 := charP_F256
  have h := z256_minpoly_eq_zero
  have h2 : z256 ^ 8 + (z256 ^ 4 + z256 ^ 3 + z256 ^ 2 + 1) = 0 := by linear_combination h
  exact CharTwo.add_eq_zero.mp h2

/-! ### Nibble and byte representations, XOR additivity, and fast power tables -/

/-- Maps an integer $m \in [0, 15]$ with bits $(b_0, b_1, b_2, b_3)$ to
$\sum_{t=0}^3 b_t \mathbf{z}_{16}^t \in \mathbb{F}_{16}$. -/
@[expose] noncomputable def nibbleToF16Fun (m : Fin 16) : F16 :=
  ∑ t : Fin 4, if m.1.testBit t.1 then z16 ^ t.1 else 0

/-- Definitional equation for `nibbleToF16Fun`. -/
theorem nibbleToF16Fun_def (m : Fin 16) :
    nibbleToF16Fun m = ∑ t : Fin 4, if m.1.testBit t.1 then z16 ^ t.1 else 0 := rfl

/-- Maps a byte $m \in [0, 255]$ with bits $(b_0, \dots, b_7)$ to
$\sum_{t=0}^7 b_t \mathbf{z}^t \in \mathbb{F}_{256}$. -/
@[expose] noncomputable def byteToF256Fun (m : Fin 256) : F256 :=
  ∑ t : Fin 8, if m.1.testBit t.1 then z256 ^ t.1 else 0

/-- Definitional equation for `byteToF256Fun`. -/
theorem byteToF256Fun_def (m : Fin 256) :
    byteToF256Fun m = ∑ t : Fin 8, if m.1.testBit t.1 then z256 ^ t.1 else 0 := rfl

/-- Bitwise XOR of nibbles corresponds to field addition in $\mathbb{F}_{16}$. -/
theorem nibbleToF16Fun_xor (a b : Fin 16) :
    nibbleToF16Fun ⟨(a.1 ^^^ b.1) % 16, Nat.mod_lt _ (by decide)⟩ =
      nibbleToF16Fun a + nibbleToF16Fun b := by
  have : CharP F16 2 := charP_F16
  simp only [nibbleToF16Fun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmod : ((a.1 ^^^ b.1) % 16).testBit t.1 = (a.1 ^^^ b.1).testBit t.1 := by
    have h2 : ((a.1 ^^^ b.1) % 2 ^ 4).testBit t.1 = (a.1 ^^^ b.1).testBit t.1 := by
      rw [Nat.testBit_mod_two_pow]
      simp [t.2]
    exact h2
  rw [hmod, Nat.testBit_xor]
  cases a.1.testBit t.1 <;> cases b.1.testBit t.1
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact (CharTwo.add_self_eq_zero _).symm

/-- Bitwise XOR of bytes corresponds to field addition in $\mathbb{F}_{256}$. -/
theorem byteToF256Fun_xor (a b : Fin 256) :
    byteToF256Fun ⟨(a.1 ^^^ b.1) % 256, Nat.mod_lt _ (by decide)⟩ =
      byteToF256Fun a + byteToF256Fun b := by
  have : CharP F256 2 := charP_F256
  simp only [byteToF256Fun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmod : ((a.1 ^^^ b.1) % 256).testBit t.1 = (a.1 ^^^ b.1).testBit t.1 := by
    have h2 : ((a.1 ^^^ b.1) % 2 ^ 8).testBit t.1 = (a.1 ^^^ b.1).testBit t.1 := by
      rw [Nat.testBit_mod_two_pow]
      simp [t.2]
    exact h2
  rw [hmod, Nat.testBit_xor]
  cases a.1.testBit t.1 <;> cases b.1.testBit t.1
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact (CharTwo.add_self_eq_zero _).symm

private lemma injective_nibbleToF16Fun : Function.Injective nibbleToF16Fun := by
  let pb := AdjoinRoot.powerBasis monic_f16Conway.ne_zero
  intro a b hab
  have hdim : pb.dim = 4 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_f16Conway]
  have hlin := pb.basis.linearIndependent
  have hpow : ∀ t : Fin 4, pb.basis ⟨t.1, hdim.symm ▸ t.2⟩ = z16 ^ t.1 := by
    intro t
    rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    rfl
  have hsum : ∑ i : Fin pb.dim,
      ((if a.1.testBit i.1 then (1 : ZMod 2) else 0) -
        (if b.1.testBit i.1 then (1 : ZMod 2) else 0)) •
        pb.basis i = 0 := by
    have hreindex : ∑ t : Fin 4,
        ((if a.1.testBit t.1 then (1 : ZMod 2) else 0) -
          (if b.1.testBit t.1 then (1 : ZMod 2) else 0)) •
          pb.basis ⟨t.1, hdim.symm ▸ t.2⟩ = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      rw [nibbleToF16Fun, nibbleToF16Fun] at hab
      refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
        (hab.trans (Finset.sum_congr rfl fun t _ ↦ ?_))
      · rw [hpow t]; split_ifs <;> simp
      · rw [hpow t]; split_ifs <;> simp
    rw [← hreindex]
    exact Finset.sum_bij (fun i _ ↦ ⟨i.1, hdim ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun u _ ↦ ⟨⟨u.1, hdim.symm ▸ u.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hcoeff := Fintype.linearIndependent_iff.mp hlin _ hsum
  ext
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < 4
  · have hk0 := hcoeff ⟨k, hdim.symm ▸ hk⟩
    rw [sub_eq_zero] at hk0
    cases ha : a.1.testBit k <;> cases hb : b.1.testBit k <;> simp [ha, hb] at hk0 ⊢
  · have h16 : (16 : ℕ) = 2 ^ 4 := rfl
    have hpow4 : (16 : ℕ) ≤ 2 ^ k := h16 ▸ Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.2.trans_le hpow4),
      Nat.testBit_lt_two_pow (b.2.trans_le hpow4)]

private lemma injective_byteToF256Fun : Function.Injective byteToF256Fun := by
  let pb := AdjoinRoot.powerBasis monic_f256Conway.ne_zero
  intro a b hab
  have hdim : pb.dim = 8 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_f256Conway]
  have hlin := pb.basis.linearIndependent
  have hpow : ∀ t : Fin 8, pb.basis ⟨t.1, hdim.symm ▸ t.2⟩ = z256 ^ t.1 := by
    intro t
    rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    rfl
  have hsum : ∑ i : Fin pb.dim,
      ((if a.1.testBit i.1 then (1 : ZMod 2) else 0) -
        (if b.1.testBit i.1 then (1 : ZMod 2) else 0)) •
        pb.basis i = 0 := by
    have hreindex : ∑ t : Fin 8,
        ((if a.1.testBit t.1 then (1 : ZMod 2) else 0) -
          (if b.1.testBit t.1 then (1 : ZMod 2) else 0)) •
          pb.basis ⟨t.1, hdim.symm ▸ t.2⟩ = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      rw [byteToF256Fun, byteToF256Fun] at hab
      refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
        (hab.trans (Finset.sum_congr rfl fun t _ ↦ ?_))
      · rw [hpow t]; split_ifs <;> simp
      · rw [hpow t]; split_ifs <;> simp
    rw [← hreindex]
    exact Finset.sum_bij (fun i _ ↦ ⟨i.1, hdim ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun u _ ↦ ⟨⟨u.1, hdim.symm ▸ u.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hcoeff := Fintype.linearIndependent_iff.mp hlin _ hsum
  ext
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < 8
  · have hk0 := hcoeff ⟨k, hdim.symm ▸ hk⟩
    rw [sub_eq_zero] at hk0
    cases ha : a.1.testBit k <;> cases hb : b.1.testBit k <;> simp [ha, hb] at hk0 ⊢
  · have h256 : (256 : ℕ) = 2 ^ 8 := rfl
    have hpow8 : (256 : ℕ) ≤ 2 ^ k := h256 ▸ Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.2.trans_le hpow8),
      Nat.testBit_lt_two_pow (b.2.trans_le hpow8)]

/-- `F16` has `16` elements (`Module.finrank (ZMod 2) F16 = 4`). -/
theorem finrank_f16 : Module.finrank (ZMod 2) F16 = 4 := by
  rw [(AdjoinRoot.powerBasis monic_f16Conway.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_f16Conway]

/-- `F256` has `256` elements (`Module.finrank (ZMod 2) F256 = 8`). -/
theorem finrank_f256 : Module.finrank (ZMod 2) F256 = 8 := by
  rw [(AdjoinRoot.powerBasis monic_f256Conway.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_f256Conway]

/-- Bijection `Fin 16 ≃ F16` identifying nibbles in `[0, 15]` with elements of
$\mathbb{F}_{16}$. -/
noncomputable def nibbleToF16 : Fin 16 ≃ F16 :=
  Equiv.ofBijective nibbleToF16Fun (by
    have : Finite F16 := Finite.of_equiv _
      (AdjoinRoot.powerBasis monic_f16Conway.ne_zero).basis.equivFun.symm.toEquiv
    let : Fintype F16 := Fintype.ofFinite F16
    refine (Fintype.bijective_iff_injective_and_card nibbleToF16Fun).mpr
      ⟨injective_nibbleToF16Fun, ?_⟩
    rw [Fintype.card_fin, Fintype.card_eq_nat_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_f16]
    rfl)

/-- Bijection `Fin 256 ≃ F256` identifying bytes in `[0, 255]` with elements of
$\mathbb{F}_{256}$. -/
noncomputable def byteToF256 : Fin 256 ≃ F256 :=
  Equiv.ofBijective byteToF256Fun (by
    have : Finite F256 := Finite.of_equiv _
      (AdjoinRoot.powerBasis monic_f256Conway.ne_zero).basis.equivFun.symm.toEquiv
    let : Fintype F256 := Fintype.ofFinite F256
    refine (Fintype.bijective_iff_injective_and_card byteToF256Fun).mpr
      ⟨injective_byteToF256Fun, ?_⟩
    rw [Fintype.card_fin, Fintype.card_eq_nat_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_f256]
    rfl)

/-- Evaluation lemma for `nibbleToF16`. -/
@[simp, grind =]
theorem nibbleToF16_apply (m : Fin 16) : nibbleToF16 m = nibbleToF16Fun m :=
  Equiv.ofBijective_apply nibbleToF16Fun _ m

/-- Evaluation lemma for `byteToF256`. -/
@[simp, grind =]
theorem byteToF256_apply (m : Fin 256) : byteToF256 m = byteToF256Fun m :=
  Equiv.ofBijective_apply byteToF256Fun _ m

/-- Bitwise XOR of nibbles corresponds to field addition under `nibbleToF16`. -/
theorem nibbleToF16_xor (a b : Fin 16) :
    nibbleToF16 ⟨(a.1 ^^^ b.1) % 16, Nat.mod_lt _ (by decide)⟩ =
      nibbleToF16 a + nibbleToF16 b := by
  simpa only [nibbleToF16_apply] using nibbleToF16Fun_xor a b

/-- Bitwise XOR of bytes corresponds to field addition under `byteToF256`. -/
theorem byteToF256_xor (a b : Fin 256) :
    byteToF256 ⟨(a.1 ^^^ b.1) % 256, Nat.mod_lt _ (by decide)⟩ =
      byteToF256 a + byteToF256 b := by
  simpa only [byteToF256_apply] using byteToF256Fun_xor a b

/-- `nibbleToF16 0 = 0`. -/
theorem nibbleToF16_zero : nibbleToF16 0 = 0 := by
  rw [nibbleToF16_apply, nibbleToF16Fun, Fin.sum_univ_four]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  norm_num

/-- `nibbleToF16 1 = 1`. -/
theorem nibbleToF16_one : nibbleToF16 1 = 1 := by
  rw [nibbleToF16_apply, nibbleToF16Fun, Fin.sum_univ_four]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  norm_num

/-- `byteToF256 0 = 0`. -/
theorem byteToF256_zero : byteToF256 0 = 0 := by
  rw [byteToF256_apply, byteToF256Fun, Fin.sum_univ_eight]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  norm_num

/-- `byteToF256 1 = 1`. -/
theorem byteToF256_one : byteToF256 1 = 1 := by
  rw [byteToF256_apply, byteToF256Fun, Fin.sum_univ_eight]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  norm_num

/-- `byteToF256 2 = z256`. -/
theorem byteToF256_two : byteToF256 2 = z256 := by
  rw [byteToF256_apply, byteToF256Fun, Fin.sum_univ_eight]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  norm_num

/-- Section 2 byte example: `6 = 2^2 + 2` (`00000110`) represents $\mathbf{z}^2 + \mathbf{z}$. -/
theorem byteToF256_six_eq : byteToF256 6 = z256 ^ 2 + z256 := by
  rw [byteToF256_apply, byteToF256Fun, Fin.sum_univ_eight]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  norm_num
  abel

/-- Computable multiplication by $\mathbf{z}_{16}$ on nibble representations `[0, 15]`. -/
@[expose] def mulByZ16 (m : Fin 16) : Fin 16 :=
  let s := (m.1 * 2) % 16
  ⟨if 8 ≤ m.1 then s ^^^ 3 else s, by
    have hs : s < 16 := Nat.mod_lt _ (by decide)
    split_ifs
    · have hxor : s ^^^ 3 < 2 ^ 4 := Nat.xor_lt_two_pow hs (by decide : 3 < 2 ^ 4)
      exact hxor
    · exact hs⟩

/-- Computable multiplication by $\mathbf{z}$ on byte representations `[0, 255]`. -/
@[expose] def mulByZ256 (m : Fin 256) : Fin 256 :=
  let s := (m.1 * 2) % 256
  ⟨if 128 ≤ m.1 then s ^^^ 29 else s, by
    have hs : s < 256 := Nat.mod_lt _ (by decide)
    split_ifs
    · have hxor : s ^^^ 29 < 2 ^ 8 := Nat.xor_lt_two_pow hs (by decide : 29 < 2 ^ 8)
      exact hxor
    · exact hs⟩

/-- `mulByZ16` corresponds to multiplication by $\mathbf{z}_{16}$ in $\mathbb{F}_{16}$. -/
theorem nibbleToF16_mulByZ16 (m : Fin 16) :
    nibbleToF16 (mulByZ16 m) = z16 * nibbleToF16 m := by
  have : CharP F16 2 := charP_F16
  rw [nibbleToF16_apply, nibbleToF16_apply, nibbleToF16Fun, nibbleToF16Fun,
    Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases m <;>
    simp only [mulByZ16, Nat.testBit_eq_decide_div_mod_eq] <;>
    norm_num <;>
    simp only [mul_add, mul_one, ← pow_succ', ← sq] <;>
    norm_num <;>
    rw [z16_pow_four] <;>
    abel_nf <;>
    simp only [zsmul_eq_mul, Int.cast_ofNat, right_eq_add, add_right_inj,
      left_eq_add, mul_eq_zero] <;>
    left <;>
    exact CharTwo.two_eq_zero

private lemma testBit_mulByZ256 (m : Fin 256) (k : Fin 8) :
    (mulByZ256 m).1.testBit k.1 =
      match k.1 with
      | 0 => m.1.testBit 7
      | 1 => m.1.testBit 0
      | 2 => m.1.testBit 1 != m.1.testBit 7
      | 3 => m.1.testBit 2 != m.1.testBit 7
      | 4 => m.1.testBit 3 != m.1.testBit 7
      | 5 => m.1.testBit 4
      | 6 => m.1.testBit 5
      | _ => m.1.testBit 6 := by
  fin_cases k <;> revert m <;> decide +kernel

private lemma ite_xor_eq_add_F256 (b c : Bool) (x : F256) :
    (if (b != c) = true then x else 0) =
      (if b = true then x else 0) + (if c = true then x else 0) := by
  have : CharP F256 2 := charP_F256
  cases b <;> cases c
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact (CharTwo.add_self_eq_zero x).symm

private lemma sum_fin_eight_explicit (f : Fin 8 → F256) :
    ∑ t : Fin 8, f t =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
  rw [Fin.sum_univ_eight]
  rfl

/-- `mulByZ256` corresponds to multiplication by $\mathbf{z}$ in $\mathbb{F}_{256}$. -/
theorem byteToF256_mulByZ256 (m : Fin 256) :
    byteToF256 (mulByZ256 m) = z256 * byteToF256 m := by
  rw [byteToF256_apply, byteToF256_apply, byteToF256Fun, byteToF256Fun,
    sum_fin_eight_explicit, sum_fin_eight_explicit]
  simp only [pow_zero, pow_one,
    testBit_mulByZ256 m ⟨0, by decide⟩, testBit_mulByZ256 m ⟨1, by decide⟩,
    testBit_mulByZ256 m ⟨2, by decide⟩, testBit_mulByZ256 m ⟨3, by decide⟩,
    testBit_mulByZ256 m ⟨4, by decide⟩, testBit_mulByZ256 m ⟨5, by decide⟩,
    testBit_mulByZ256 m ⟨6, by decide⟩, testBit_mulByZ256 m ⟨7, by decide⟩,
    ite_xor_eq_add_F256]
  have h8 : (if m.1.testBit 7 = true then z256 ^ 8 else 0) =
      (if m.1.testBit 7 = true then z256 ^ 4 else 0) +
      (if m.1.testBit 7 = true then z256 ^ 3 else 0) +
      (if m.1.testBit 7 = true then z256 ^ 2 else 0) +
      (if m.1.testBit 7 = true then 1 else 0) := by
    cases m.1.testBit 7 <;> simp [z256_pow_eight]
  simp only [mul_add, mul_ite, mul_zero, mul_one, ← pow_succ', ← sq]
  rw [h8]
  abel

/-- Power formula $\mathbf{z}_{16}^k = \mathrm{nibbleToF16}(\mathrm{mulByZ16}^{[k]}(1))$ in
$\mathbb{F}_{16}$. -/
theorem z16_pow_eq (k : ℕ) : z16 ^ k = nibbleToF16 (mulByZ16^[k] 1) := by
  induction k with
  | zero => exact nibbleToF16_one.symm
  | succ n ih =>
    rw [pow_succ', ih, Function.iterate_succ_apply', nibbleToF16_mulByZ16]

/-- Power formula $\mathbf{z}^k = \mathrm{byteToF256}(\mathrm{mulByZ256}^{[k]}(1))$ in
$\mathbb{F}_{256}$. -/
theorem z256_pow_eq (k : ℕ) : z256 ^ k = byteToF256 (mulByZ256^[k] 1) := by
  induction k with
  | zero => exact byteToF256_one.symm
  | succ n ih =>
    rw [pow_succ', ih, Function.iterate_succ_apply', byteToF256_mulByZ256]

/-- $\mathbf{z}_{16}^{15} = 1$ in $\mathbb{F}_{16}$. -/
theorem z16_pow_15 : z16 ^ 15 = 1 := by
  rw [z16_pow_eq]
  have h : mulByZ16^[15] 1 = 1 := by decide
  rw [h, nibbleToF16_one]

/-- $\mathbf{z}_{16}$ is a primitive element of $\mathbb{F}_{16}$ (`orderOf z16 = 15`). -/
theorem orderOf_z16 : orderOf z16 = 15 := by
  refine orderOf_eq_of_pow_and_pow_div_prime z16_pow_15 fun p hp hdvd ↦ ?_
  have hp_le : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd
  interval_cases p
  all_goals first
    | exact absurd hp (by decide)
    | exact absurd hdvd (by decide)
    | (rw [z16_pow_eq]; intro h
       have hinj := nibbleToF16.injective (h.trans nibbleToF16_one.symm)
       revert hinj; decide)

/-! ### Subfield embedding $\mathbb{F}_{16} \hookrightarrow \mathbb{F}_{256}$ and equivalences -/

/-- Canonical ring homomorphism $\mathbb{F}_{16} \hookrightarrow \mathbb{F}_{256}$ sending
$\mathbf{z}_{16} \mapsto \mathbf{z}^{17}$. -/
noncomputable def embedF16F256 : F16 →+* F256 :=
  AdjoinRoot.lift (algebraMap (ZMod 2) F256) (z256 ^ 17) (by
    have : CharP F256 2 := charP_F256
    have h17 : (z256 ^ 17) ^ 4 + z256 ^ 17 + 1 = 0 := by
      rw [← pow_mul, z256_pow_eq (17 * 4), z256_pow_eq 17]
      have h68 : mulByZ256^[17 * 4] 1 = 153 := by decide
      have h17' : mulByZ256^[17] 1 = 152 := by decide
      have hxor153 : (153 : Fin 256) =
          ⟨((152 : Fin 256).1 ^^^ (1 : Fin 256).1) % 256, Nat.mod_lt _ (by decide)⟩ := by
        decide
      rw [h68, h17', hxor153, byteToF256_apply, byteToF256Fun_xor, byteToF256_apply,
        ← byteToF256_apply 1, byteToF256_one, add_assoc, CharTwo.add_self_eq_zero]
    simpa [f16Conway_def] using h17)

/-- `embedF16F256` maps $\mathbf{z}_{16}$ to $\mathbf{z}^{17}$. -/
@[simp]
theorem embedF16F256_z16 : embedF16F256 z16 = z256 ^ 17 :=
  AdjoinRoot.lift_root _

/-- `Algebra F16 F256` instance induced by `embedF16F256`. -/
noncomputable instance instAlgebraF16F256 : Algebra F16 F256 :=
  RingHom.toAlgebra embedF16F256

/-- $\mathbf{z}^{255} = 1$ in $\mathbb{F}_{256}$. -/
theorem z256_pow_255 : z256 ^ 255 = 1 := by
  have h255 : z256 ^ 255 = embedF16F256 (z16 ^ 15) := by
    rw [map_pow, embedF16F256_z16, ← pow_mul]
  rw [h255, z16_pow_15, map_one]

private lemma prime_dvd_255_cases (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 255) :
    p = 3 ∨ p = 5 ∨ p = 17 := by
  have hp_le : p ≤ 255 := Nat.le_of_dvd (by decide) hdvd
  have hcheck : ∀ n < 256, n.Prime → n ∣ 255 → n = 3 ∨ n = 5 ∨ n = 17 := by
    decide +kernel
  exact hcheck p (by omega) hp hdvd

/-- $\mathbf{z}$ is a primitive element of $\mathbb{F}_{256}$ (`orderOf z256 = 255`). -/
theorem orderOf_z256 : orderOf z256 = 255 := by
  refine orderOf_eq_of_pow_and_pow_div_prime z256_pow_255 fun p hp hdvd ↦ ?_
  rcases prime_dvd_255_cases p hp hdvd with rfl | rfl | rfl
  · have hpow : z256 ^ (255 / 3) = embedF16F256 (z16 ^ 5) := by
      rw [map_pow, embedF16F256_z16, ← pow_mul]
    intro h; rw [hpow] at h
    have h1 : z16 ^ 5 = 1 := embedF16F256.injective (h.trans (map_one _).symm)
    rw [z16_pow_eq] at h1
    have hinj := nibbleToF16.injective (h1.trans nibbleToF16_one.symm)
    revert hinj; decide
  · have hpow : z256 ^ (255 / 5) = embedF16F256 (z16 ^ 3) := by
      rw [map_pow, embedF16F256_z16, ← pow_mul]
    intro h; rw [hpow] at h
    have h1 : z16 ^ 3 = 1 := embedF16F256.injective (h.trans (map_one _).symm)
    rw [z16_pow_eq] at h1
    have hinj := nibbleToF16.injective (h1.trans nibbleToF16_one.symm)
    revert hinj; decide
  · rw [z256_pow_eq]; intro h
    have hinj := byteToF256.injective (h.trans byteToF256_one.symm)
    revert hinj; decide

/-- Section 3.2 byte/exponent example: `122` (`01111010`) equals both
$\mathbf{z}^6 + \mathbf{z}^5 + \mathbf{z}^4 + \mathbf{z}^3 + \mathbf{z}$ and
$\mathbf{z}^{229}$ in $\mathbb{F}_{256}$. -/
theorem byteToF256_122_eq :
    byteToF256 122 = z256 ^ 6 + z256 ^ 5 + z256 ^ 4 + z256 ^ 3 + z256 ∧
      byteToF256 122 = z256 ^ 229 := by
  have : CharP F256 2 := charP_F256
  have h122 : byteToF256 122 = z256 ^ 6 + z256 ^ 5 + z256 ^ 4 + z256 ^ 3 + z256 := by
    rw [byteToF256_apply, byteToF256Fun, Fin.sum_univ_eight]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    norm_num
    abel
  refine ⟨h122, ?_⟩
  have htwo_poly : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hthree_poly : (3 : (ZMod 2)[X]) = 1 := by
    calc (3 : (ZMod 2)[X]) = 2 + 1 := by norm_num
      _ = 1 := by rw [htwo_poly, zero_add]
  have hfour_poly : (4 : (ZMod 2)[X]) = 0 := by
    calc (4 : (ZMod 2)[X]) = 2 * 2 := by norm_num
      _ = 0 := by rw [htwo_poly, zero_mul]
  have hpoly : ((X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X) * X ^ 26 + 1 : (ZMod 2)[X]) =
      (X ^ 24 + X ^ 23 + X ^ 22 + X ^ 21 + X ^ 20 + X ^ 19 + X ^ 18 + X ^ 17 + X ^ 12 +
        X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 3 + X ^ 2 + 1) * f256Conway := by
    rw [f256Conway_def]
    ring_nf
    simp only [htwo_poly, hthree_poly, hfour_poly, mul_zero, mul_one, add_zero]
  have hzero : (z256 ^ 6 + z256 ^ 5 + z256 ^ 4 + z256 ^ 3 + z256) * z256 ^ 26 + 1 = 0 := by
    have haev := congrArg (Polynomial.aeval z256) hpoly
    simp only [map_add, map_mul, map_pow, map_one, aeval_X, f256Conway_def] at haev
    rw [z256_minpoly_eq_zero, mul_zero] at haev
    exact haev
  have hprod1 : (z256 ^ 6 + z256 ^ 5 + z256 ^ 4 + z256 ^ 3 + z256) * z256 ^ 26 = 1 :=
    CharTwo.add_eq_zero.mp hzero
  have hprod2 : z256 ^ 229 * z256 ^ 26 = 1 := by
    rw [← pow_add]
    exact z256_pow_255
  have hz26 : z256 ^ 26 ≠ 0 := pow_ne_zero 26 (by
    intro h0
    have h1 := z256_pow_255
    rw [h0, zero_pow (by decide)] at h1
    exact zero_ne_one h1)
  rw [h122]
  exact mul_right_cancel₀ hz26 (hprod1.trans hprod2.symm)

/-- Finite-dimensionality of `F16` over `ZMod 2`. -/
instance instModuleFiniteF16 : Module.Finite (ZMod 2) F16 :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis monic_f16Conway.ne_zero).basis

/-- Finite-dimensionality of `F256` over `ZMod 2`. -/
instance instModuleFiniteF256 : Module.Finite (ZMod 2) F256 :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis monic_f256Conway.ne_zero).basis

/-- Canonical $\mathbb{F}_2$-algebra isomorphism between `F16` and Mathlib's `GaloisField 2 4`. -/
noncomputable def algEquivGaloisField16 : F16 ≃ₐ[ZMod 2] GaloisField 2 4 :=
  GaloisField.algEquivGaloisField 2 4 (by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_f16])

/-- Canonical $\mathbb{F}_2$-algebra isomorphism between `F256` and Mathlib's `GaloisField 2 8`. -/
noncomputable def algEquivGaloisField256 : F256 ≃ₐ[ZMod 2] GaloisField 2 8 :=
  GaloisField.algEquivGaloisField 2 8 (by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_f256])

/-! ### Field trace and subspace polynomial definitions -/

/-- The field trace $\mathrm{Tr}_{K/F}(\beta)$ over a finite extension $K / F$. -/
@[expose] noncomputable def fieldTrace (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (β : K) : F :=
  Algebra.trace F K β

/-- Definitional equation for `fieldTrace`. -/
theorem fieldTrace_def (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K] (β : K) :
    fieldTrace F β = Algebra.trace F K β := rfl

/-- Explicit Frobenius power-sum formula $\mathrm{Tr}_{K/F}(\beta) = \sum_{i=0}^{\ell-1}
\beta^{q^i}$ for a finite extension of finite fields $K / F$ (Section 2). -/
theorem fieldTrace_eq_sum_pow (F : Type*) [Field F] {K : Type*} [Field K] [Finite K]
    [Algebra F K] (β : K) :
    algebraMap F K (fieldTrace F β) =
      ∑ i ∈ Finset.range (Module.finrank F K), β ^ (Nat.card F ^ i) := by
  rw [fieldTrace_def]
  exact FiniteField.algebraMap_trace_eq_sum_pow F K β

/-- The subspace polynomial $L_W(X) = \prod_{w \in W} (X - w) \in K[X]$ associated to a
finite-dimensional $F$-subspace $W \le K$. -/
@[expose] noncomputable def subspacePoly {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (W : Submodule F K) [Module.Finite F W] : K[X] :=
  W.subspacePolynomial

/-- Definitional equation for `subspacePoly`. -/
theorem subspacePoly_def {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (W : Submodule F K) [Module.Finite F W] :
    subspacePoly W = W.subspacePolynomial := rfl

end Papers.arxiv_2205_11015
