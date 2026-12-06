module

/- Source paper attribution (adapted work):
Marat Nasrutdinov and Serge Tronin, "RSA cryptosystem for rings with commuting ideals",
arXiv:2206.14775 (v1, 2022-06-29), https://arxiv.org/abs/2206.14775 (DOI:
10.1134/S1995080222150227). Copyright (c) 2022 Marat Nasrutdinov and Serge Tronin.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors or licensors is implied.
See README.md. -/

public import PaperLib.RingTheory.TwoSidedIdeal.Commuting
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_2206_14775.CommutingIdeals
public import Papers.arxiv_2206_14775.EulerTotient

import PaperLib.RingTheory.Jacobson.Commutativity
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Ring

/-!
# RSA Cryptosystem for CI-Rings and Characterization of RSA-Ideals

This module formalizes Section 4 (*RSA Cryptosystem for CI-rings and RSA-ideals*) of Marat
Nasrutdinov and Serge Tronin, *RSA cryptosystem for rings with commuting ideals*
(`arXiv:2206.14775v1`):

1. **RSA encryption, decryption, and complete remainder systems (Section 4 protocol, lines
   221–238)**: `IsCompleteRemainderSystem A W` (bijection $W \leftrightarrow R / A$),
   `rsaEncrypt e m = m ^ e`, `rsaDecrypt d c = c ^ d`, and modular decryption roundtrip
   `rsaDecrypt_rsaEncrypt_sub_mem`.
2. **Definition of RSA-ideals (Definition 3, lines 240–243)**: `IsRSAIdeal A`, requiring
   `Finite (R ⧸ A)`, `2 < eulerTotient A`, and exponents $1 < e, d < \varphi(A)$ with
   $\gcd(e, \varphi(A)) = 1$, $e d = 1 + \varphi(A) t$, and $x^{ed} \equiv x \pmod{A}$ for all
   $x \in R$, proved equivalent in CI-rings to holding for all valid exponent pairs
   (`isRSAIdeal_iff_forall_exp`).
3. **Commutativity of $R / A$ via Jacobson's theorem (Theorem 4, lines 247–249)**:
   `quotient_mul_comm_of_forall_exists_pow_sub_mem` and `quotient_mul_comm_of_isRSAIdeal`, plus a
   counterexample (`exists_not_comm_quotient_of_isCommutingIdealRing`) showing that without the
   power-reproduction / RSA-ideal assumption of Definition 3, a quotient $R / A$ of a CI-ring $R$
   need not be commutative.
4. **Characterization of RSA-ideals (Theorem 5, lines 253–292)**: in a unital associative
   CI-ring $R$, `IsRSAIdeal A` holds if and only if $R / A$ is finite, $\varphi(A) > 2$, and
   $A = M_1 M_2 \cdots M_k$ (equivalently $A = \bigcap_{i=1}^k M_i$) for pairwise distinct maximal
   two-sided ideals $M_1, \dots, M_k$ whose quotients $R / M_i$ are reduced (finite fields), with
   automatic reducedness over commutative rings
   (`isRSAIdeal_iff_exists_finProd_isMaximal_of_commRing`) and concrete source-discrepancy
   counterexamples (`not_isRSAIdeal_int_span_nine` and `not_isRSAIdeal_matrix_fin_two_span_two`)
   when maximal ideals repeat or when $R / M_i$ is a noncommutative simple matrix ring.
5. **Unrestricted coprime encryption exponents (Corollary 2, lines 293–295)**:
   `exists_decrypt_exp_of_coprime` showing that any natural number $e$ coprime to $\varphi(A)$
   admits a valid decryption exponent $d$ with $x^{ed} \equiv x \pmod{A}$ for all $x \in R$.

## Main declarations

* `IsCompleteRemainderSystem`, `isCompleteRemainderSystem_iff_bijective_mk`, `rsaEncrypt`,
  `rsaDecrypt`, `rsaDecrypt_rsaEncrypt_sub_mem`, `rsaDecrypt_rsaEncrypt_unique_in_remainderSystem`:
  RSA cryptosystem protocol on quotients $R / A$.
* `IsRSAIdeal`, `isRSAIdeal_def`, `isRSAIdeal_iff`, `isRSAIdeal_iff_forall_exp`: Definition 3 and
  existential/universal exponent equivalence.
* `quotient_mul_comm_of_forall_exists_pow_sub_mem`, `quotient_mul_comm_of_isRSAIdeal`,
  `commRingQuotientOfIsRSAIdeal`, `exists_not_comm_quotient_of_isCommutingIdealRing`: Theorem 4 and
  omitted-hypothesis witness.
* `isRSAIdeal_iff_exists_finProd_isMaximal`, `isRSAIdeal_iff_exists_iInf_isMaximal`,
  `isRSAIdeal_iff_exists_finProd_isMaximal_of_commRing`, `isRSAIdeal_int_span_fifteen`,
  `isCompleteRemainderSystem_int_span_fifteen`, `isRSAIdeal_noncomm_prod_int_hurwitz`,
  `not_isRSAIdeal_int_span_nine`, `not_isRSAIdeal_matrix_fin_two_span_two`: Theorem 5, positive
  commutative/noncommutative instantiations, and source-discrepancy counterexamples.
* `exists_decrypt_exp_of_coprime`, `pow_mul_sub_mem_of_isRSAIdeal_of_coprime`: Corollary 2.

## Source correspondence

In `main.tex` (`arXiv:2206.14775v1`, Section 4, lines 217–296):
* RSA protocol and complete remainder system $W$ (lines 221–238):
  `IsCompleteRemainderSystem`, `isCompleteRemainderSystem_iff_bijective_mk`, `rsaEncrypt`,
  `rsaDecrypt`, `rsaDecrypt_rsaEncrypt_sub_mem`, `rsaDecrypt_rsaEncrypt_unique_in_remainderSystem`.
* Definition 3 (lines 240–243): `IsRSAIdeal`, `isRSAIdeal_iff_forall_exp`.
* Theorem 4 (lines 247–249): `quotient_mul_comm_of_forall_exists_pow_sub_mem`,
  `quotient_mul_comm_of_isRSAIdeal`, `exists_not_comm_quotient_of_isCommutingIdealRing`.
* Theorem 5 (lines 253–292): `isRSAIdeal_iff_exists_finProd_isMaximal`,
  `isRSAIdeal_iff_exists_iInf_isMaximal`, `isRSAIdeal_iff_exists_finProd_isMaximal_of_commRing`,
  `not_isRSAIdeal_int_span_nine`, `not_isRSAIdeal_matrix_fin_two_span_two`.
* Corollary 2 (lines 293–295): `exists_decrypt_exp_of_coprime`,
  `pow_mul_sub_mem_of_isRSAIdeal_of_coprime`.

## Formalization Notes

* **Theorem 4 (line 248)**: the statement omits the power-reproduction / RSA-ideal hypothesis
  $x^{n(x)} \equiv x \pmod{A}$ referenced in the preceding sentence (line 245); for an arbitrary
  ideal $A$ of a CI-ring $R$, $R / A$ need not be commutative, as witnessed by $R = M_2(\mathbb{Z})$
  and $A = \{0\}$ (`exists_not_comm_quotient_of_isCommutingIdealRing`). See
  `README.md#formalization-notes`.
* **Theorem 5 (lines 254 and 283)**: the statement $A = M_1 M_2 \cdots M_k$ of maximal ideals $M_i$
  omits pairwise distinctness $M_i \ne M_j$ ($i \ne j$) and assumes on line 283 that each quotient
  $R / M_j$ is a skew field (which fails for $M_n(F)$ with $n \ge 2$). Both conditions are required:
  $R = \mathbb{Z}$, $M_1 = M_2 = 3\mathbb{Z}$, $A = M_1 M_2 = 9\mathbb{Z}$ satisfies
  $\varphi(9\mathbb{Z}) = 6 > 2$ yet fails $3^{25} \equiv 3 \pmod{9}$
  (`not_isRSAIdeal_int_span_nine`), and $R = M_2(\mathbb{Z})$, $M_1 = M_2(2\mathbb{Z})$ is maximal
  with finite quotient $M_2(\mathbb{F}_2)$ and $\varphi(M_1) = 6 > 2$ yet fails
  $E_{0,1}^{25} \equiv E_{0,1} \pmod{M_2(2\mathbb{Z})}$ (`not_isRSAIdeal_matrix_fin_two_span_two`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_14775

open Ring TwoSidedIdeal

/-! ### 1. RSA encryption, decryption, and complete remainder systems (Section 4 protocol) -/

section Protocol

variable {R : Type*} [Ring R]

/-- A subset `W : Set R` is a **complete system of remainders** modulo a two-sided ideal
`A : TwoSidedIdeal R` (`arXiv:2206.14775v1`, Section 4, line 236: $|(r + A) \cap W| = 1$ for
every $r \in R$) if every element `r : R` is congruent modulo `A` to a unique element `w ∈ W`. -/
def IsCompleteRemainderSystem (A : TwoSidedIdeal R) (W : Set R) : Prop :=
  ∀ r : R, ∃! w ∈ W, r - w ∈ A

/-- Definitional unfolding of `IsCompleteRemainderSystem`. -/
theorem isCompleteRemainderSystem_def (A : TwoSidedIdeal R) (W : Set R) :
    IsCompleteRemainderSystem A W ↔ ∀ r : R, ∃! w ∈ W, r - w ∈ A := by
  rw [IsCompleteRemainderSystem]

/-- Characterization of `IsCompleteRemainderSystem`. -/
theorem isCompleteRemainderSystem_iff (A : TwoSidedIdeal R) (W : Set R) :
    IsCompleteRemainderSystem A W ↔ ∀ r : R, ∃! w ∈ W, r - w ∈ A :=
  isCompleteRemainderSystem_def A W

/-- A subset `W : Set R` is a complete system of remainders modulo `A` if and only if the
canonical quotient map `w ↦ TwoSidedIdeal.Quotient.mk A w` restricts to a bijection
`W ≃ R ⧸ A` (`arXiv:2206.14775v1`, line 236). -/
theorem isCompleteRemainderSystem_iff_bijective_mk (A : TwoSidedIdeal R) (W : Set R) :
    IsCompleteRemainderSystem A W ↔
      Function.Bijective (fun w : W ↦ TwoSidedIdeal.Quotient.mk A (w : R)) := by
  rw [isCompleteRemainderSystem_def]
  constructor
  · intro hW
    refine ⟨fun w₁ w₂ heq ↦ ?_, fun q ↦ ?_⟩
    · have hsub : (w₁ : R) - (w₂ : R) ∈ A := TwoSidedIdeal.Quotient.eq.mp heq
      obtain ⟨_, _, huniq⟩ := hW (w₁ : R)
      have h1 : (w₁ : R) = _ := huniq (w₁ : R) ⟨w₁.2, by rw [sub_self]; exact A.zero_mem⟩
      have h2 : (w₂ : R) = _ := huniq (w₂ : R) ⟨w₂.2, hsub⟩
      exact Subtype.ext (h1.trans h2.symm)
    · obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective A q
      obtain ⟨w, ⟨hwW, hrw⟩, _⟩ := hW r
      exact ⟨⟨w, hwW⟩, (TwoSidedIdeal.Quotient.eq.mpr hrw).symm⟩
  · intro hbij r
    obtain ⟨w, hw⟩ := hbij.2 (TwoSidedIdeal.Quotient.mk A r)
    refine ⟨(w : R), ⟨w.2, TwoSidedIdeal.Quotient.eq.mp hw.symm⟩,
      fun w' ⟨hw'W, hrw'⟩ ↦ ?_⟩
    have hmk : TwoSidedIdeal.Quotient.mk A w' = TwoSidedIdeal.Quotient.mk A (w : R) :=
      (TwoSidedIdeal.Quotient.eq.mpr hrw').symm.trans hw.symm
    have hw_eq : (⟨w', hw'W⟩ : W) = w := hbij.1 hmk
    exact congrArg Subtype.val hw_eq

/-- RSA encryption map $m \mapsto m^e$ (`arXiv:2206.14775v1`, line 228). -/
def rsaEncrypt (e : ℕ) (m : R) : R :=
  m ^ e

/-- Definitional unfolding of `rsaEncrypt`. -/
theorem rsaEncrypt_def (e : ℕ) (m : R) : rsaEncrypt e m = m ^ e := by
  rw [rsaEncrypt]

/-- RSA decryption map $c \mapsto c^d$ (`arXiv:2206.14775v1`, line 233). -/
def rsaDecrypt (d : ℕ) (c : R) : R :=
  c ^ d

/-- Definitional unfolding of `rsaDecrypt`. -/
theorem rsaDecrypt_def (d : ℕ) (c : R) : rsaDecrypt d c = c ^ d := by
  rw [rsaDecrypt]

/-- Composition of RSA encryption and decryption equals raising to the product exponent $e d$. -/
theorem rsaDecrypt_rsaEncrypt_eq_pow_mul (e d : ℕ) (m : R) :
    rsaDecrypt d (rsaEncrypt e m) = m ^ (e * d) := by
  rw [rsaDecrypt_def, rsaEncrypt_def, ← pow_mul]

/-- Modular RSA roundtrip (`arXiv:2206.14775v1`, line 221): whenever $x^{ed} \equiv x \pmod{A}$
for all $x \in R$, decrypting `rsaEncrypt e m` recovers `m` modulo `A`. -/
theorem rsaDecrypt_rsaEncrypt_sub_mem {A : TwoSidedIdeal R} {e d : ℕ}
    (hed : ∀ x : R, x ^ (e * d) - x ∈ A) (m : R) :
    rsaDecrypt d (rsaEncrypt e m) - m ∈ A := by
  rw [rsaDecrypt_rsaEncrypt_eq_pow_mul]
  exact hed m

/-- Unique recovery in a complete system of remainders `W` (`arXiv:2206.14775v1`, line 236): if
`IsCompleteRemainderSystem A W` and `m ∈ W`, then `m` is the unique representative in `W`
congruent to `rsaDecrypt d (rsaEncrypt e m)` modulo `A`. -/
theorem rsaDecrypt_rsaEncrypt_unique_in_remainderSystem {A : TwoSidedIdeal R} {W : Set R}
    (hW : IsCompleteRemainderSystem A W) {e d : ℕ} (hed : ∀ x : R, x ^ (e * d) - x ∈ A)
    {m : R} (hmW : m ∈ W) :
    m ∈ W ∧ rsaDecrypt d (rsaEncrypt e m) - m ∈ A ∧
      ∀ w ∈ W, rsaDecrypt d (rsaEncrypt e m) - w ∈ A → w = m := by
  have hround : rsaDecrypt d (rsaEncrypt e m) - m ∈ A := rsaDecrypt_rsaEncrypt_sub_mem hed m
  obtain ⟨_, _, huniq⟩ := hW (rsaDecrypt d (rsaEncrypt e m))
  refine ⟨hmW, hround, fun w hwW hwA ↦ ?_⟩
  exact (huniq w ⟨hwW, hwA⟩).trans (huniq m ⟨hmW, hround⟩).symm

end Protocol

/-! ### 2. Definition of RSA-ideals (Definition 3) and Theorem 4 -/

section DefinitionThreeAndTheoremFour

variable {R : Type*} [Ring R]

/-- **Definition 3** (`arXiv:2206.14775v1`, lines 240–243): a two-sided ideal $A$ of a unital
associative ring $R$ is an **RSA-ideal** if $R / A$ is finite, $\varphi(A) > 2$, and there exist
natural numbers $1 < e, d < \varphi(A)$ and $t \in \mathbb{N}$ with $\gcd(e, \varphi(A)) = 1$ and
$e d = 1 + \varphi(A) t$ such that $x^{ed} \equiv x \pmod{A}$ for all $x \in R$. -/
def IsRSAIdeal (A : TwoSidedIdeal R) : Prop :=
  Finite (R ⧸ A) ∧ 2 < eulerTotient A ∧
    ∃ e d t : ℕ, 1 < e ∧ e < eulerTotient A ∧ 1 < d ∧ d < eulerTotient A ∧
      Nat.Coprime e (eulerTotient A) ∧ e * d = 1 + eulerTotient A * t ∧
      ∀ x : R, x ^ (e * d) - x ∈ A

/-- Definitional unfolding of `IsRSAIdeal`. -/
theorem isRSAIdeal_def (A : TwoSidedIdeal R) :
    IsRSAIdeal A ↔
      Finite (R ⧸ A) ∧ 2 < eulerTotient A ∧
        ∃ e d t : ℕ, 1 < e ∧ e < eulerTotient A ∧ 1 < d ∧ d < eulerTotient A ∧
          Nat.Coprime e (eulerTotient A) ∧ e * d = 1 + eulerTotient A * t ∧
          ∀ x : R, x ^ (e * d) - x ∈ A := by
  rw [IsRSAIdeal]

/-- Characterization of `IsRSAIdeal`. -/
theorem isRSAIdeal_iff (A : TwoSidedIdeal R) :
    IsRSAIdeal A ↔
      Finite (R ⧸ A) ∧ 2 < eulerTotient A ∧
        ∃ e d t : ℕ, 1 < e ∧ e < eulerTotient A ∧ 1 < d ∧ d < eulerTotient A ∧
          Nat.Coprime e (eulerTotient A) ∧ e * d = 1 + eulerTotient A * t ∧
          ∀ x : R, x ^ (e * d) - x ∈ A :=
  isRSAIdeal_def A

/-- An RSA-ideal `A` has finite quotient ring `R ⧸ A`. -/
theorem IsRSAIdeal.finite_quotient {A : TwoSidedIdeal R} (hA : IsRSAIdeal A) :
    Finite (R ⧸ A) :=
  (isRSAIdeal_def A).mp hA |>.1

/-- An RSA-ideal `A` satisfies `2 < eulerTotient A`. -/
theorem IsRSAIdeal.two_lt_eulerTotient {A : TwoSidedIdeal R} (hA : IsRSAIdeal A) :
    2 < eulerTotient A :=
  (isRSAIdeal_def A).mp hA |>.2.1

/-- **Theorem 4 (power-reproduction form)** (`arXiv:2206.14775v1`, lines 245–249, citing Jacobson's
Commutativity Theorem): if every element $x \in R$ satisfies $x^{n(x)} \equiv x \pmod{A}$ for some
integer $n(x) > 1$, then the quotient ring $R / A$ is commutative. -/
theorem quotient_mul_comm_of_forall_exists_pow_sub_mem (A : TwoSidedIdeal R)
    (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n - x ∈ A) (u v : R ⧸ A) :
    u * v = v * u :=
  A.quotient_mul_comm_of_forall_exists_pow_eq h u v

/-- **Theorem 4 (RSA-ideal form)** (`arXiv:2206.14775v1`, lines 247–249): for every RSA-ideal `A`
of a unital associative ring `R`, the quotient ring `R ⧸ A` is commutative. -/
theorem quotient_mul_comm_of_isRSAIdeal {A : TwoSidedIdeal R} (hA : IsRSAIdeal A)
    (u v : R ⧸ A) : u * v = v * u := by
  obtain ⟨_, _, e, d, _, he, _, hd, _, _, _, hed⟩ := (isRSAIdeal_def A).mp hA
  have hgt : 1 < e * d := by nlinarith
  exact quotient_mul_comm_of_forall_exists_pow_sub_mem A (fun x ↦ ⟨e * d, hgt, hed x⟩) u v

/-- Non-instance `CommRing (R ⧸ A)` structure induced on the quotient by an RSA-ideal `A`. -/
@[instance_reducible]
def commRingQuotientOfIsRSAIdeal {A : TwoSidedIdeal R} (hA : IsRSAIdeal A) :
    CommRing (R ⧸ A) :=
  { (inferInstance : Ring (R ⧸ A)) with mul_comm := quotient_mul_comm_of_isRSAIdeal hA }

/-- **Counterexample to literal Theorem 4 without power reproduction** (`arXiv:2206.14775v1`,
line 248): `Matrix (Fin 2) (Fin 2) ℤ` is a unital CI-ring, yet its quotient modulo the zero
two-sided ideal `⊥` is noncommutative. -/
theorem exists_not_comm_quotient_of_isCommutingIdealRing :
    IsCommutingIdealRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      ∃ (A : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ))
        (u v : Matrix (Fin 2) (Fin 2) ℤ ⧸ A), u * v ≠ v * u := by
  refine ⟨inferInstance, ⊥, ?_⟩
  obtain ⟨a, b, hab⟩ := exists_mul_ne_comm_matrix_fin_two_int
  refine ⟨TwoSidedIdeal.Quotient.mk ⊥ a, TwoSidedIdeal.Quotient.mk ⊥ b, fun h ↦ hab ?_⟩
  rw [← map_mul, ← map_mul] at h
  have hsub : a * b - b * a ∈ (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ)) :=
    TwoSidedIdeal.Quotient.eq.mp h
  rw [mem_bot, sub_eq_zero] at hsub
  exact hsub

end DefinitionThreeAndTheoremFour

/-! ### 3. Characterization of RSA-ideals (Theorem 5) and Corollary 2 -/

section TheoremFiveAndCorollaryTwo

private lemma ideal_isMaximal_iff_toTwoSided_isMaximal {R : Type*} [CommRing R] (I : Ideal R) :
    I.IsMaximal ↔ I.toTwoSided.IsMaximal := by
  rw [Ideal.isMaximal_def, TwoSidedIdeal.isMaximal_def]
  constructor
  · intro hI
    refine ⟨fun htop ↦ hI.1 ?_, fun J hIJ ↦ ?_⟩
    · ext x
      have hx : x ∈ I.toTwoSided := by rw [htop]; trivial
      exact ⟨fun _ ↦ trivial, fun _ ↦ (Ideal.mem_toTwoSided.mp hx)⟩
    · have hlt : I < J.asIdeal := by
        refine lt_of_le_of_ne (fun x hx ↦ le_of_lt hIJ (Ideal.mem_toTwoSided.mpr hx)) fun heq ↦ ?_
        apply ne_of_lt hIJ
        ext x
        rw [Ideal.mem_toTwoSided]
        exact SetLike.ext_iff.mp heq x
      have htopJ : J.asIdeal = ⊤ := hI.2 J.asIdeal hlt
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ by
        change x ∈ J.asIdeal
        rw [htopJ]
        trivial⟩
  · intro hI
    refine ⟨fun htop ↦ hI.1 ?_, fun J hIJ ↦ ?_⟩
    · ext x
      rw [Ideal.mem_toTwoSided, htop]
      exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
    · have hlt : I.toTwoSided < J.toTwoSided := by
        refine lt_of_le_of_ne
          (fun x hx ↦ Ideal.mem_toTwoSided.mpr (le_of_lt hIJ (Ideal.mem_toTwoSided.mp hx)))
          fun heq ↦ ne_of_lt hIJ ?_
        ext x
        have hx : x ∈ I.toTwoSided ↔ x ∈ J.toTwoSided := by rw [heq]
        simpa [Ideal.mem_toTwoSided] using hx
      have htopJ : J.toTwoSided = ⊤ := hI.2 J.toTwoSided hlt
      ext x
      have hx : x ∈ J.toTwoSided := by rw [htopJ]; trivial
      exact ⟨fun _ ↦ trivial, fun _ ↦ Ideal.mem_toTwoSided.mp hx⟩

private lemma isSimpleRing_isUnit_of_ne_zero_of_isReduced {F : Type*} [Ring F]
    [IsSimpleRing F] [Finite F] [IsReduced F] {y : F} (hy : y ≠ 0) : IsUnit y := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ y ^ (n + 1)) :=
    not_injective_infinite_finite (fun n : ℕ ↦ y ^ (n + 1))
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  wlog hlt : a < b generalizing a b
  · exact this b a hab_eq.symm hab_ne.symm (by omega)
  let d : ℕ := b - a
  have hd_pos : 1 ≤ d := by omega
  have hstep : y ^ (a + 1 + d) = y ^ (a + 1) := by
    have : a + 1 + d = b + 1 := by omega
    rw [this, hab_eq]
  have hiter : ∀ m : ℕ, y ^ (a + 1 + m * d) = y ^ (a + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : a + 1 + (m + 1) * d = (a + 1 + m * d) + d := by ring
      rw [h1, pow_add, ih, ← pow_add, hstep]
  let p : ℕ := (a + 1) * d
  have hp_pos : 1 ≤ p := Nat.mul_pos (by omega) hd_pos
  let e : F := y ^ p
  have he_idem : IsIdempotentElem e := by
    change y ^ p * y ^ p = y ^ p
    rw [← pow_add]
    have hd1 : d = (d - 1) + 1 := by omega
    have hsplit : p + p = (a + 1 + (a + 1) * d) + (a + 1) * (d - 1) := by
      calc
        p + p = (a + 1) * d + (a + 1) * d := rfl
        _ = (a + 1) * d + (a + 1) * ((d - 1) + 1) := by congr 2
        _ = (a + 1 + (a + 1) * d) + (a + 1) * (d - 1) := by ring
    have hp_eq : p = (a + 1) + (a + 1) * (d - 1) := by
      calc
        p = (a + 1) * d := rfl
        _ = (a + 1) * ((d - 1) + 1) := by congr 1
        _ = (a + 1) + (a + 1) * (d - 1) := by ring
    rw [hsplit, pow_add, hiter (a + 1), ← pow_add, ← hp_eq]
  have he_ne : e ≠ 0 := fun h0 ↦ hy (IsReduced.eq_zero y ⟨p, h0⟩)
  have he_comm : ∀ r : F, Commute e r := fun r ↦ he_idem.commute_of_isReduced r
  have hspan_top : span ({e} : Set F) = ⊤ := by
    rcases eq_bot_or_eq_top (span ({e} : Set F)) with hbot | htop
    · exfalso
      apply he_ne
      have : e ∈ (⊥ : TwoSidedIdeal F) := hbot ▸ subset_span (Set.mem_singleton e)
      rwa [mem_bot] at this
    · exact htop
  have hmul_e : ∀ z ∈ span ({e} : Set F), z * e = z := by
    intro z hz
    refine span_induction (fun x hx ↦ ?_) (zero_mul e)
      (fun x y _ _ ihx ihy ↦ by rw [add_mul, ihx, ihy])
      (fun x _ ihx ↦ by rw [neg_mul, ihx])
      (fun r x _ ihx ↦ by rw [_root_.mul_assoc, ihx])
      (fun x r _ ihx ↦ by rw [_root_.mul_assoc, (he_comm x).symm.eq, ← _root_.mul_assoc, ihx])
      hz
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact he_idem
  have he_one : e = 1 := by
    have h1 : (1 : F) ∈ span ({e} : Set F) := by rw [hspan_top]; trivial
    have h1e := hmul_e 1 h1
    rwa [one_mul] at h1e
  have hinv_l : y ^ (p - 1) * y = 1 := by
    rw [← pow_succ, show p - 1 + 1 = p by omega]
    exact he_one
  have hinv_r : y * y ^ (p - 1) = 1 := by
    rw [← pow_succ', show p - 1 + 1 = p by omega]
    exact he_one
  exact ⟨⟨y, y ^ (p - 1), hinv_r, hinv_l⟩, rfl⟩

private lemma pow_mul_sub_mem_of_finProd_isMaximal {R : Type*} [Ring R] [IsCommutingIdealRing R]
    {A : TwoSidedIdeal R} (hfin : Finite (R ⧸ A)) {k : ℕ} (M : Fin k → TwoSidedIdeal R)
    (hdist : Pairwise fun i j ↦ M i ≠ M j) (hmax : ∀ i, (M i).IsMaximal)
    (hred : ∀ i, IsReduced (R ⧸ M i)) (hA : A = (List.ofFn M).prod)
    {e d t : ℕ} (hedt : e * d = 1 + eulerTotient A * t) (x : R) :
    x ^ (e * d) - x ∈ A := by
  have _ := hfin
  have hcomax : Pairwise fun i j ↦ M i ⊔ M j = ⊤ := fun i j hij ↦
    (hmax i).isCoatom.2 (M i ⊔ M j)
      (lt_of_le_of_ne le_sup_left fun heq ↦
        (hmax i).ne_top ((hmax j).isCoatom.2 (M i)
          (lt_of_le_of_ne (le_sup_right.trans_eq heq.symm) (hdist hij).symm)))
  let eqv : R ⧸ A ≃+* ∀ i, R ⧸ M i :=
    (quotEquivOfEq hA).trans (quotientFinProdRingEquivPi M hcomax)
  have htotA : eulerTotient A = ∏ i, eulerTotient (M i) := by
    rw [hA, eulerTotient_finProd M hcomax]
  have hquot_eq :
      ∀ i : Fin k, (TwoSidedIdeal.Quotient.mk (M i) x) ^ (e * d) =
        TwoSidedIdeal.Quotient.mk (M i) x := by
    intro i
    have hsurj_i : Function.Surjective (fun q : R ⧸ A ↦ eqv q i) := by
      intro z
      classical
      let f : ∀ j, R ⧸ M j := Function.update (fun _ ↦ 0) i z
      obtain ⟨q, hq⟩ := eqv.surjective f
      refine ⟨q, ?_⟩
      have hqi := congrFun hq i
      simpa [f] using hqi
    have hfin_i : Finite (R ⧸ M i) := Finite.of_surjective _ hsurj_i
    have : IsSimpleRing (R ⧸ M i) := TwoSidedIdeal.Quotient.instIsSimpleRing (M i)
    have : IsReduced (R ⧸ M i) := hred i
    let y : R ⧸ M i := TwoSidedIdeal.Quotient.mk (M i) x
    by_cases hy0 : y = 0
    · change y ^ (e * d) = y
      rw [hy0, hedt, zero_pow (by omega)]
    · obtain ⟨u, hu⟩ := isSimpleRing_isUnit_of_ne_zero_of_isReduced hy0
      have hdvd_i : eulerTotient (M i) ∣ eulerTotient A * t :=
        dvd_mul_of_dvd_left (htotA ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) t
      obtain ⟨c, hc⟩ := hdvd_i
      let _ : Fintype (R ⧸ M i)ˣ := Fintype.ofFinite (R ⧸ M i)ˣ
      have hu_pow : u ^ eulerTotient (M i) = 1 := by
        rw [eulerTotient_eq_fintypeCard]
        exact pow_card_eq_one
      have hu_tot : u ^ (eulerTotient A * t) = 1 := by
        rw [hc, pow_mul, hu_pow, one_pow]
      change y ^ (e * d) = y
      rw [← hu, hedt, pow_add, pow_one, ← Units.val_pow_eq_pow_val, hu_tot, Units.val_one, mul_one]
  have heqv_eq :
      eqv (TwoSidedIdeal.Quotient.mk A (x ^ (e * d))) = eqv (TwoSidedIdeal.Quotient.mk A x) := by
    ext i
    simp only [eqv, RingEquiv.trans_apply, quotEquivOfEq_mk, quotientFinProdRingEquivPi_mk_apply]
    rw [← TwoSidedIdeal.Quotient.coe_mkRingHom (M i), map_pow,
      TwoSidedIdeal.Quotient.coe_mkRingHom (M i)]
    exact hquot_eq i
  exact TwoSidedIdeal.Quotient.eq.mp (eqv.injective heqv_eq)

private lemma comap_mk_isMaximal {R : Type*} [Ring R] (A : TwoSidedIdeal R)
    {m : TwoSidedIdeal (R ⧸ A)} (hm : m.IsMaximal) :
    (m.comap (TwoSidedIdeal.Quotient.mk A)).IsMaximal := by
  let M : TwoSidedIdeal R := m.comap (TwoSidedIdeal.Quotient.mk A)
  refine ⟨⟨fun htop ↦ hm.ne_top ?_, fun J hMJ ↦ ?_⟩⟩
  · ext q
    obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective A q
    have hrM : r ∈ M := by
      change r ∈ m.comap (TwoSidedIdeal.Quotient.mk A)
      rw [htop]
      trivial
    exact ⟨fun _ ↦ trivial, fun _ ↦ (mem_comap (TwoSidedIdeal.Quotient.mk A)).mp hrM⟩
  · have hm_lt : m < J.map (TwoSidedIdeal.Quotient.mk A) := by
      refine lt_of_le_of_ne ?_ fun heq ↦ ?_
      · intro q hq
        obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective A q
        have hrM : r ∈ M := (mem_comap (TwoSidedIdeal.Quotient.mk A)).mpr hq
        exact subset_span ⟨r, le_of_lt hMJ hrM, rfl⟩
      · apply ne_of_lt hMJ
        ext r
        refine ⟨fun hr ↦ le_of_lt hMJ hr, fun hrJ ↦ ?_⟩
        refine (mem_comap (TwoSidedIdeal.Quotient.mk A)).mpr ?_
        rw [heq]
        exact subset_span ⟨r, hrJ, rfl⟩
    have hmap_top : J.map (TwoSidedIdeal.Quotient.mk A) = ⊤ := hm.isCoatom.2 _ hm_lt
    have h1_mem : (1 : R ⧸ A) ∈ J.map (TwoSidedIdeal.Quotient.mk A) := by
      rw [hmap_top]; trivial
    rw [mem_map_iff_of_surjective (TwoSidedIdeal.Quotient.mk A)
      (TwoSidedIdeal.Quotient.mk_surjective A)] at h1_mem
    obtain ⟨u, huJ, hu1⟩ := h1_mem
    have hsubA : 1 - u ∈ A := by
      rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := A), map_sub, hu1,
        TwoSidedIdeal.Quotient.mk_one, sub_self]
    have hAJ : A ≤ J := by
      intro a ha
      have ha_mk : TwoSidedIdeal.Quotient.mk A a = 0 :=
        (TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := A)).mpr ha
      have haM : a ∈ M := (mem_comap (TwoSidedIdeal.Quotient.mk A)).mpr (ha_mk.symm ▸ m.zero_mem)
      exact le_of_lt hMJ haM
    have h1J : (1 : R) ∈ J := by
      have hsum : (1 - u) + u ∈ J := J.add_mem (hAJ hsubA) huJ
      simpa using hsum
    exact (one_mem_iff J).mp h1J

private lemma isReduced_of_isSimpleRing_of_mul_comm {S : Type*} [Ring S] [IsSimpleRing S]
    (hcomm : ∀ u v : S, u * v = v * u) : IsReduced S := by
  refine ⟨fun z ⟨n, hzn⟩ ↦ ?_⟩
  by_contra hz0
  have htop : span ({z} : Set S) = ⊤ := by
    rcases eq_bot_or_eq_top (span ({z} : Set S)) with hbot | htop
    · exfalso
      apply hz0
      have hzbot : z ∈ (⊥ : TwoSidedIdeal S) := hbot ▸ subset_span (Set.mem_singleton z)
      rwa [mem_bot] at hzbot
    · exact htop
  have hmul_z : ∀ w ∈ span ({z} : Set S), ∃ c : S, w = c * z := by
    intro w hw
    refine span_induction (fun x hx ↦ ?_) ⟨0, (zero_mul z).symm⟩
      (fun x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩ ↦ ⟨cx + cy, by rw [hcx, hcy, add_mul]⟩)
      (fun x _ ⟨cx, hcx⟩ ↦ ⟨-cx, by rw [hcx, neg_mul]⟩)
      (fun r x _ ⟨cx, hcx⟩ ↦ ⟨r * cx, by rw [hcx, _root_.mul_assoc]⟩)
      (fun x r _ ⟨cx, hcx⟩ ↦ ⟨cx * x, by
        rw [hcx, _root_.mul_assoc, hcomm z x, ← _root_.mul_assoc]⟩)
      hw
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨1, (one_mul x).symm⟩
  obtain ⟨c, hc⟩ := hmul_z 1 (by rw [htop]; trivial)
  have hpow_ne : ∀ t : ℕ, z ^ t ≠ 0 := by
    intro t
    induction t with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ t iht =>
      rw [pow_succ]
      exact fun h0 ↦ iht (by
        calc z ^ t = 1 * z ^ t := (one_mul _).symm
          _ = (c * z) * z ^ t := by rw [← hc]
          _ = c * (z * z ^ t) := _root_.mul_assoc c z (z ^ t)
          _ = c * (z ^ t * z) := by rw [hcomm z (z ^ t)]
          _ = 0 := by rw [h0, mul_zero])
  exact hpow_ne n hzn

/-- **Theorem 5** (`arXiv:2206.14775v1`, lines 253–292, repaired): in a unital associative CI-ring
`R`, a two-sided ideal `A` is an RSA-ideal if and only if `R ⧸ A` is finite, `2 < eulerTotient A`,
and `A` factors as a finite product `(List.ofFn M).prod` of pairwise distinct maximal two-sided
ideals `M : Fin k → TwoSidedIdeal R` whose quotients `R ⧸ M i` are reduced (finite fields). -/
theorem isRSAIdeal_iff_exists_finProd_isMaximal {R : Type*} [Ring R] [IsCommutingIdealRing R]
    (A : TwoSidedIdeal R) :
    IsRSAIdeal A ↔
      Finite (R ⧸ A) ∧ 2 < eulerTotient A ∧
        ∃ (k : ℕ) (M : Fin k → TwoSidedIdeal R),
          Pairwise (fun i j ↦ M i ≠ M j) ∧
          (∀ i, (M i).IsMaximal) ∧
          (∀ i, IsReduced (R ⧸ M i)) ∧
          A = (List.ofFn M).prod := by
  constructor
  · intro hA
    obtain ⟨hfin, htot, e, d, _, he, _, hd, _, _, _, hed⟩ := (isRSAIdeal_def A).mp hA
    have hgt : 1 < e * d := by nlinarith
    have hcomm : ∀ u v : R ⧸ A, u * v = v * u := quotient_mul_comm_of_isRSAIdeal hA
    have hredA : IsReduced (R ⧸ A) := by
      refine Ring.isReduced_of_forall_exists_pow_eq fun q ↦ ?_
      obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective A q
      refine ⟨e * d, hgt, ?_⟩
      have hmk : TwoSidedIdeal.Quotient.mkRingHom A (r ^ (e * d) - r) = 0 := by
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
        exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := A)).mpr (hed r)
      rw [map_sub, map_pow, sub_eq_zero, TwoSidedIdeal.Quotient.coe_mkRingHom] at hmk
      exact hmk
    have hFinTSI : Finite (TwoSidedIdeal (R ⧸ A)) :=
      Finite.of_injective _ SetLike.coe_injective
    let MaxSet : Set (TwoSidedIdeal (R ⧸ A)) := {m : TwoSidedIdeal (R ⧸ A) | m.IsMaximal}
    have hMaxFin : Finite MaxSet := Subtype.finite
    let k : ℕ := Nat.card MaxSet
    let eqvMax : Fin k ≃ MaxSet := (Finite.equivFin MaxSet).symm
    let m : Fin k → TwoSidedIdeal (R ⧸ A) := fun i ↦ (eqvMax i).1
    have hm_max : ∀ i, (m i).IsMaximal := fun i ↦ (eqvMax i).2
    have hm_inj : Function.Injective m := Subtype.val_injective.comp eqvMax.injective
    have hiInf_m : (⨅ i, m i) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [mem_bot]
      by_contra hy0
      have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ y ^ (n + 1)) :=
        not_injective_infinite_finite (fun n : ℕ ↦ y ^ (n + 1))
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
      wlog hlt : a < b generalizing a b
      · exact this b a hab_eq.symm hab_ne.symm (by omega)
      let d : ℕ := b - a
      have hd_pos : 1 ≤ d := by omega
      have hstep : y ^ (a + 1 + d) = y ^ (a + 1) := by
        have : a + 1 + d = b + 1 := by omega
        rw [this, hab_eq]
      have hiter : ∀ s : ℕ, y ^ (a + 1 + s * d) = y ^ (a + 1) := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          have h1 : a + 1 + (s + 1) * d = (a + 1 + s * d) + d := by ring
          rw [h1, pow_add, ihs, ← pow_add, hstep]
      let p : ℕ := (a + 1) * d
      have hp_pos : 1 ≤ p := Nat.mul_pos (by omega) hd_pos
      let idem : R ⧸ A := y ^ p
      have hidem_sq : idem * idem = idem := by
        change y ^ p * y ^ p = y ^ p
        rw [← pow_add]
        have hd1 : d = (d - 1) + 1 := by omega
        have hsplit : p + p = (a + 1 + (a + 1) * d) + (a + 1) * (d - 1) := by
          calc
            p + p = (a + 1) * d + (a + 1) * d := rfl
            _ = (a + 1) * d + (a + 1) * ((d - 1) + 1) := by congr 2
            _ = (a + 1 + (a + 1) * d) + (a + 1) * (d - 1) := by ring
        have hp_eq : p = (a + 1) + (a + 1) * (d - 1) := by
          calc
            p = (a + 1) * d := rfl
            _ = (a + 1) * ((d - 1) + 1) := by congr 1
            _ = (a + 1) + (a + 1) * (d - 1) := by ring
        rw [hsplit, pow_add, hiter (a + 1), ← pow_add, ← hp_eq]
      have hidem_ne : idem ≠ 0 := fun h0 ↦ hy0 (IsReduced.eq_zero y ⟨p, h0⟩)
      let I : TwoSidedIdeal (R ⧸ A) := span ({1 - idem} : Set (R ⧸ A))
      have hmul_comp : ∀ w ∈ I, ∃ c : R ⧸ A, w = c * (1 - idem) := by
        intro w hw
        refine span_induction (fun x hx ↦ ?_) ⟨0, (zero_mul _).symm⟩
          (fun x₁ x₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by rw [hc₁, hc₂, add_mul]⟩)
          (fun x _ ⟨c, hc⟩ ↦ ⟨-c, by rw [hc, neg_mul]⟩)
          (fun r x _ ⟨c, hc⟩ ↦ ⟨r * c, by rw [hc, _root_.mul_assoc]⟩)
          (fun x r _ ⟨c, hc⟩ ↦ ⟨c * x, by
            rw [hc, _root_.mul_assoc, hcomm (1 - idem) x, ← _root_.mul_assoc]⟩)
          hw
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact ⟨1, (one_mul _).symm⟩
      have hI_ne_top : I ≠ ⊤ := by
        intro hItop
        obtain ⟨c, hc1⟩ := hmul_comp 1 (by rw [hItop]; trivial)
        have hidem0 : idem = 0 := by
          calc
            idem = 1 * idem := (one_mul idem).symm
            _ = (c * (1 - idem)) * idem := by rw [← hc1]
            _ = c * ((1 - idem) * idem) := _root_.mul_assoc c (1 - idem) idem
            _ = c * (idem - idem * idem) := by rw [sub_mul, one_mul]
            _ = 0 := by rw [hidem_sq, sub_self, mul_zero]
        exact hidem_ne hidem0
      obtain ⟨P, hIP, hPmax_ord⟩ :=
        Finite.exists_le_maximal (p := fun J : TwoSidedIdeal (R ⧸ A) ↦ J ≠ ⊤) hI_ne_top
      have hP_max : P.IsMaximal := by
        rw [TwoSidedIdeal.isMaximal_def]
        refine ⟨hPmax_ord.1, fun J hPJ ↦ ?_⟩
        by_contra hJ_ne_top
        exact not_le_of_gt hPJ (hPmax_ord.2 hJ_ne_top (le_of_lt hPJ))
      let i : Fin k := eqvMax.symm ⟨P, hP_max⟩
      have hmi : m i = P := congrArg Subtype.val (eqvMax.apply_symm_apply ⟨P, hP_max⟩)
      have hy_mi : y ∈ m i := (mem_iInf _).mp hy i
      have hidem_mi : idem ∈ m i := by
        have hp_eq : p = (p - 1) + 1 := by omega
        change y ^ p ∈ m i
        rw [hp_eq, pow_succ]
        exact (m i).mul_mem_left (y ^ (p - 1)) y hy_mi
      have h1sub_mi : 1 - idem ∈ m i := by
        rw [hmi]
        exact hIP (subset_span (Set.mem_singleton (1 - idem)))
      have h1_mi : (1 : R ⧸ A) ∈ m i := by
        have hsum := (m i).add_mem h1sub_mi hidem_mi
        simpa using hsum
      exact (hm_max i).ne_top ((one_mem_iff (m i)).mp h1_mi)
    let M : Fin k → TwoSidedIdeal R := fun i ↦ (m i).comap (TwoSidedIdeal.Quotient.mk A)
    have hM_dist : Pairwise fun i j ↦ M i ≠ M j := by
      intro i j hij hMeq
      apply hij
      apply hm_inj
      ext q
      obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective A q
      have hr : r ∈ M i ↔ r ∈ M j := by rw [hMeq]
      simpa [M, mem_comap] using hr
    have hM_max : ∀ i, (M i).IsMaximal := fun i ↦ comap_mk_isMaximal A (hm_max i)
    have hM_red : ∀ i, IsReduced (R ⧸ M i) := by
      intro i
      let f : R →ₙ+* (R ⧸ A) ⧸ m i :=
        (TwoSidedIdeal.Quotient.mk (m i)).comp (TwoSidedIdeal.Quotient.mk A)
      have hker : ker f = M i := by
        ext r
        rw [mem_ker, NonUnitalRingHom.coe_comp, Function.comp_apply,
          TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := m i), mem_comap]
      have hsurj : Function.Surjective f :=
        (TwoSidedIdeal.Quotient.mk_surjective (m i)).comp
          (TwoSidedIdeal.Quotient.mk_surjective A)
      let eqvSimple : R ⧸ M i ≃+* (R ⧸ A) ⧸ m i :=
        (quotEquivOfEq hker.symm).trans (quotientKerEquivOfSurjective f hsurj)
      have : IsSimpleRing ((R ⧸ A) ⧸ m i) := TwoSidedIdeal.Quotient.instIsSimpleRing (m i)
      have hcomm_i : ∀ u v : (R ⧸ A) ⧸ m i, u * v = v * u := by
        intro u v
        obtain ⟨u₀, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (m i) u
        obtain ⟨v₀, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (m i) v
        rw [← map_mul, ← map_mul, hcomm u₀ v₀]
      have hred_i : IsReduced ((R ⧸ A) ⧸ m i) :=
        isReduced_of_isSimpleRing_of_mul_comm hcomm_i
      refine ⟨fun z ⟨n, hzn⟩ ↦ eqvSimple.injective ?_⟩
      have h0 : (eqvSimple z) ^ n = 0 := by rw [← map_pow, hzn, map_zero]
      rw [map_zero]
      exact IsReduced.eq_zero (eqvSimple z) ⟨n, h0⟩
    have hcomax : Pairwise fun i j ↦ M i ⊔ M j = ⊤ := fun i j hij ↦
      (hM_max i).isCoatom.2 (M i ⊔ M j)
        (lt_of_le_of_ne le_sup_left fun heq ↦
          (hM_max i).ne_top ((hM_max j).isCoatom.2 (M i)
            (lt_of_le_of_ne (le_sup_right.trans_eq heq.symm) (hM_dist hij).symm)))
    have hAiInf : (⨅ i, M i) = A := by
      ext r
      rw [mem_iInf]
      simp only [M, mem_comap]
      rw [← mem_iInf _, hiInf_m, mem_bot]
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := A)
    refine ⟨hfin, htot, k, M, hM_dist, hM_max, hM_red, ?_⟩
    rw [← hAiInf, finProd_eq_iInf_of_pairwise_sup_eq_top M hcomax]
  · rintro ⟨hfin, htot, k, M, hdist, hmax, hred, hA⟩
    let φ : ℕ := eulerTotient A
    have hφ : 2 < φ := htot
    refine ⟨hfin, htot, φ - 1, φ - 1, φ - 2, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · exact ((Nat.coprime_self_sub_right (by omega : 1 ≤ φ)).mpr (Nat.coprime_one_right φ)).symm
    · zify [show 1 ≤ φ by omega, show 2 ≤ φ by omega]
      ring
    · refine pow_mul_sub_mem_of_finProd_isMaximal (t := φ - 2) hfin M hdist hmax hred hA ?_
      zify [show 1 ≤ φ by omega, show 2 ≤ φ by omega]
      ring

/-- **Theorem 5 (finite-intersection form)** (`arXiv:2206.14775v1`, line 86 and Theorem 5): in a
unital associative CI-ring `R`, `A` is an RSA-ideal if and only if `R ⧸ A` is finite,
`2 < eulerTotient A`, and `A = ⨅ i, M i` is a finite intersection of maximal two-sided ideals
with reduced quotients `R ⧸ M i`. -/
theorem isRSAIdeal_iff_exists_iInf_isMaximal {R : Type*} [Ring R] [IsCommutingIdealRing R]
    (A : TwoSidedIdeal R) :
    IsRSAIdeal A ↔
      Finite (R ⧸ A) ∧ 2 < eulerTotient A ∧
        ∃ (k : ℕ) (M : Fin k → TwoSidedIdeal R),
          (∀ i, (M i).IsMaximal) ∧
          (∀ i, IsReduced (R ⧸ M i)) ∧
          A = ⨅ i, M i := by
  rw [isRSAIdeal_iff_exists_finProd_isMaximal]
  constructor
  · rintro ⟨hfin, htot, k, M, hdist, hmax, hred, hA⟩
    have hcomax : Pairwise fun i j ↦ M i ⊔ M j = ⊤ := fun i j hij ↦
      (hmax i).isCoatom.2 (M i ⊔ M j)
        (lt_of_le_of_ne le_sup_left fun heq ↦
          (hmax i).ne_top ((hmax j).isCoatom.2 (M i)
            (lt_of_le_of_ne (le_sup_right.trans_eq heq.symm) (hdist hij).symm)))
    refine ⟨hfin, htot, k, M, hmax, hred, ?_⟩
    rw [hA, finProd_eq_iInf_of_pairwise_sup_eq_top M hcomax]
  · rintro ⟨hfin, htot, k, M, hmax, hred, hA⟩
    classical
    let S : Finset (TwoSidedIdeal R) := Finset.univ.image M
    let m : ℕ := S.card
    let eqv : Fin m ≃ S := S.equivFin.symm
    let M' : Fin m → TwoSidedIdeal R := fun i ↦ (eqv i).1
    have hM'_dist : Pairwise fun i j ↦ M' i ≠ M' j := fun i j hij hEq ↦
      hij (eqv.injective (Subtype.ext hEq))
    have hM'_max : ∀ i, (M' i).IsMaximal := by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (eqv i).2
      have hmax_j : (M j).IsMaximal := hmax j
      have hMeq : M' i = M j := hj.symm
      rw [hMeq]
      exact hmax_j
    have hM'_red : ∀ i, IsReduced (R ⧸ M' i) := by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (eqv i).2
      have hred_j : IsReduced (R ⧸ M j) := hred j
      have hMeq : M' i = M j := hj.symm
      rw [hMeq]
      exact hred_j
    have hcomax : Pairwise fun i j ↦ M' i ⊔ M' j = ⊤ := fun i j hij ↦
      (hM'_max i).isCoatom.2 (M' i ⊔ M' j)
        (lt_of_le_of_ne le_sup_left fun heq ↦
          (hM'_max i).ne_top ((hM'_max j).isCoatom.2 (M' i)
            (lt_of_le_of_ne (le_sup_right.trans_eq heq.symm) (hM'_dist hij).symm)))
    have hiInf_eq : (⨅ i, M' i) = ⨅ j, M j := by
      apply le_antisymm
      · refine le_iInf fun j ↦ ?_
        let i : Fin m := eqv.symm ⟨M j, Finset.mem_image_of_mem M (Finset.mem_univ j)⟩
        have hi : M' i = M j :=
          congrArg Subtype.val (eqv.apply_symm_apply
            ⟨M j, Finset.mem_image_of_mem M (Finset.mem_univ j)⟩)
        exact hi ▸ iInf_le M' i
      · refine le_iInf fun i ↦ ?_
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (eqv i).2
        dsimp only [M']
        exact hj ▸ iInf_le M j
    refine ⟨hfin, htot, m, M', hM'_dist, hM'_max, hM'_red, ?_⟩
    rw [hA, ← hiInf_eq, finProd_eq_iInf_of_pairwise_sup_eq_top M' hcomax]

/-- **Theorem 5 (commutative ring specialization)**: over any commutative ring `R`, every quotient
by a maximal ideal is a field (hence reduced), so `A` is an RSA-ideal if and only if `R ⧸ A` is
finite, `2 < eulerTotient A`, and `A` is a product of pairwise distinct maximal ideals. -/
theorem isRSAIdeal_iff_exists_finProd_isMaximal_of_commRing {R : Type*} [CommRing R]
    (A : TwoSidedIdeal R) :
    IsRSAIdeal A ↔
      Finite (R ⧸ A) ∧ 2 < eulerTotient A ∧
        ∃ (k : ℕ) (M : Fin k → TwoSidedIdeal R),
          Pairwise (fun i j ↦ M i ≠ M j) ∧
          (∀ i, (M i).IsMaximal) ∧
          A = (List.ofFn M).prod := by
  rw [isRSAIdeal_iff_exists_finProd_isMaximal]
  constructor
  · rintro ⟨hfin, htot, k, M, hdist, hmax, _, hA⟩
    exact ⟨hfin, htot, k, M, hdist, hmax, hA⟩
  · rintro ⟨hfin, htot, k, M, hdist, hmax, hA⟩
    refine ⟨hfin, htot, k, M, hdist, hmax, fun i ↦ ?_, hA⟩
    have hmax_as : (M i).asIdeal.IsMaximal :=
      (ideal_isMaximal_iff_toTwoSided_isMaximal (M i).asIdeal).mpr (by simpa using hmax i)
    let _ : Field (R ⧸ (M i).asIdeal) := Ideal.Quotient.field (M i).asIdeal
    have hMi_eq : M i = (M i).asIdeal.toTwoSided := by
      ext x
      simp
    let eqv : R ⧸ M i ≃+* R ⧸ (M i).asIdeal :=
      (quotEquivOfEq hMi_eq).trans (quotientToTwoSidedRingEquiv (M i).asIdeal)
    refine ⟨fun z ⟨n, hzn⟩ ↦ eqv.injective ?_⟩
    have h0 : (eqv z) ^ n = 0 := by rw [← map_pow, hzn, map_zero]
    rw [map_zero]
    exact IsReduced.eq_zero (eqv z) ⟨n, h0⟩

/-- **Corollary 2 (modular power identity for any coprime exponent)** (`arXiv:2206.14775v1`,
lines 293–295): if `A` is an RSA-ideal of a unital associative CI-ring `R` and `e, d, t : ℕ`
satisfy `e * d = 1 + eulerTotient A * t` (without assuming `1 < e < eulerTotient A`), then
`x ^ (e * d) - x ∈ A` for every `x : R`. -/
theorem pow_mul_sub_mem_of_isRSAIdeal_of_coprime {R : Type*} [Ring R] [IsCommutingIdealRing R]
    {A : TwoSidedIdeal R} (hA : IsRSAIdeal A) {e d t : ℕ}
    (hedt : e * d = 1 + eulerTotient A * t) (x : R) :
    x ^ (e * d) - x ∈ A := by
  obtain ⟨hfin, _, k, M, hdist, hmax, hred, hAprod⟩ :=
    (isRSAIdeal_iff_exists_finProd_isMaximal A).mp hA
  exact pow_mul_sub_mem_of_finProd_isMaximal hfin M hdist hmax hred hAprod hedt x

/-- Equivalence of existential and universal exponent conditions in Definition 3 for CI-rings:
`IsRSAIdeal A` holds if and only if `Finite (R ⧸ A)`, `2 < eulerTotient A`, and
`x ^ (e * d) - x ∈ A` holds for **every** valid exponent triple `(e, d, t)`. -/
theorem isRSAIdeal_iff_forall_exp {R : Type*} [Ring R] [IsCommutingIdealRing R]
    (A : TwoSidedIdeal R) :
    IsRSAIdeal A ↔
      Finite (R ⧸ A) ∧ 2 < eulerTotient A ∧
        ∀ e d t : ℕ, 1 < e → e < eulerTotient A → 1 < d → d < eulerTotient A →
          Nat.Coprime e (eulerTotient A) → e * d = 1 + eulerTotient A * t →
          ∀ x : R, x ^ (e * d) - x ∈ A := by
  constructor
  · intro hA
    refine ⟨hA.finite_quotient, hA.two_lt_eulerTotient,
      fun e d t _ _ _ _ _ hedt x ↦ pow_mul_sub_mem_of_isRSAIdeal_of_coprime hA hedt x⟩
  · rintro ⟨hfin, htot, hall⟩
    let φ : ℕ := eulerTotient A
    have hφ : 2 < φ := htot
    have hcop : Nat.Coprime (φ - 1) φ :=
      ((Nat.coprime_self_sub_right (by omega : 1 ≤ φ)).mpr (Nat.coprime_one_right φ)).symm
    have hedt : (φ - 1) * (φ - 1) = 1 + φ * (φ - 2) := by
      zify [show 1 ≤ φ by omega, show 2 ≤ φ by omega]
      ring
    exact ⟨hfin, htot, φ - 1, φ - 1, φ - 2, by omega, by omega, by omega, by omega,
      hcop, hedt, hall (φ - 1) (φ - 1) (φ - 2) (by omega) (by omega) (by omega) (by omega)
        hcop hedt⟩

/-- **Corollary 2** (`arXiv:2206.14775v1`, lines 293–295): for any RSA-ideal `A` of a unital
associative CI-ring `R` and **any** natural number `e` coprime to `eulerTotient A` (`Nat.Coprime e
(eulerTotient A)`), there exist `d t : ℕ` with `1 ≤ d`, `d < eulerTotient A`, and
`e * d = 1 + eulerTotient A * t` such that `x ^ (e * d) - x ∈ A` (and
`rsaDecrypt d (rsaEncrypt e x) - x ∈ A`) for all `x : R`. -/
theorem exists_decrypt_exp_of_coprime {R : Type*} [Ring R] [IsCommutingIdealRing R]
    {A : TwoSidedIdeal R} (hA : IsRSAIdeal A) {e : ℕ} (he : Nat.Coprime e (eulerTotient A)) :
    ∃ d t : ℕ, 1 ≤ d ∧ d < eulerTotient A ∧ e * d = 1 + eulerTotient A * t ∧
      ∀ x : R, x ^ (e * d) - x ∈ A := by
  let φ : ℕ := eulerTotient A
  have hφ : 2 < φ := hA.two_lt_eulerTotient
  have : NeZero φ := ⟨by omega⟩
  let u : (ZMod φ)ˣ := ZMod.unitOfCoprime e he
  let d : ℕ := (u⁻¹ : (ZMod φ)ˣ).val.val
  have hd_lt : d < φ := ZMod.val_lt _
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    have hu_inv0 : (u⁻¹ : (ZMod φ)ˣ).val = 0 :=
      ZMod.val_injective φ (hd_eq0.trans ZMod.val_zero.symm)
    have h10 : (1 : ZMod φ) = 0 := by
      calc (1 : ZMod φ) = (u : ZMod φ) * (u⁻¹ : (ZMod φ)ˣ).val := (Units.mul_inv u).symm
        _ = 0 := by rw [hu_inv0, mul_zero]
    have hcard : Fintype.card (ZMod φ) = 1 :=
      (Fintype.card_le_one_iff_subsingleton.mpr (subsingleton_of_zero_eq_one h10.symm)).antisymm
        Fintype.card_pos
    rw [ZMod.card] at hcard
    omega
  have hmod : ((e * d : ℕ) : ZMod φ) = ((1 : ℕ) : ZMod φ) := by
    push_cast
    change ((e : ZMod φ) * ((u⁻¹ : (ZMod φ)ˣ).val.val : ZMod φ)) = 1
    rw [ZMod.natCast_zmod_val]
    exact Units.mul_inv u
  have hrem : (e * d) % φ = 1 := by
    rw [ZMod.natCast_eq_natCast_iff'] at hmod
    simpa [Nat.mod_eq_of_lt (by omega : 1 < φ)] using hmod
  let t : ℕ := (e * d) / φ
  have hedt : e * d = 1 + φ * t := by
    have hdiv := Nat.div_add_mod (e * d) φ
    rw [hrem] at hdiv
    dsimp only [t]
    omega
  exact ⟨d, t, hd_pos, hd_lt, hedt, pow_mul_sub_mem_of_isRSAIdeal_of_coprime hA hedt⟩

/-! ### 4. Concrete RSA-ideal instantiation and Theorem 5 discrepancy counterexamples -/

/-- **Positive RSA-ideal witness** (`arXiv:2206.14775v1`): in `R = ℤ`, the ideal `15ℤ = (3ℤ)(5ℤ)`
has `φ(15ℤ) = 8 > 2` and is a genuine RSA-ideal (`e = 3, d = 3, t = 1`, `x^9 ≡ x (mod 15)`). -/
theorem isRSAIdeal_int_span_fifteen :
    IsRSAIdeal (Ideal.span {(15 : ℤ)}).toTwoSided := by
  have htot : eulerTotient (Ideal.span {(15 : ℤ)}).toTwoSided = 8 := by
    have h15 := eulerTotient_int_span_nat (n := 15) (by decide)
    have ht15 : Nat.totient 15 = 8 := by decide
    exact h15.trans ht15
  have hfin : Finite (ℤ ⧸ (Ideal.span {(15 : ℤ)}).toTwoSided) :=
    Finite.of_equiv (ZMod 15)
      ((Int.quotientSpanEquivZMod (15 : ℤ)).symm.trans
        (quotientToTwoSidedRingEquiv (Ideal.span {(15 : ℤ)})).symm).toEquiv
  refine ⟨hfin, by omega, 3, 3, 1, by omega, by omega, by omega, by omega,
    by rw [htot]; decide, by omega, fun x ↦ ?_⟩
  rw [Ideal.mem_toTwoSided, Ideal.mem_span_singleton]
  have hmod : ((x ^ (3 * 3) - x : ℤ) : ZMod 15) = 0 := by
    push_cast
    generalize (x : ZMod 15) = z
    fin_cases z <;> rfl
  rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod

/-- **Discrepancy witness 1 for Theorem 5** (`arXiv:2206.14775v1`, line 254): in `R = ℤ`,
`M₁ = M₂ = 3ℤ` are maximal ideals whose product `A = M₁ * M₂ = 9ℤ` has finite quotient and
`φ(9ℤ) = 6 > 2`, yet `A` is **not** an RSA-ideal because `e = d = 5` satisfies `1 < 5 < 6`,
`gcd(5, 6) = 1`, and `5 * 5 = 1 + 6 * 4`, while `3 ^ 25 - 3 ∉ 9ℤ`. -/
theorem not_isRSAIdeal_int_span_nine :
    let M : TwoSidedIdeal ℤ := (Ideal.span {(3 : ℤ)}).toTwoSided
    let A : TwoSidedIdeal ℤ := M * M
    M.IsMaximal ∧ Finite (ℤ ⧸ A) ∧ 2 < eulerTotient A ∧ ¬ IsRSAIdeal A := by
  intro M A
  have hMmax : M.IsMaximal :=
    (ideal_isMaximal_iff_toTwoSided_isMaximal (Ideal.span {(3 : ℤ)})).mp
      (PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (3 : ℤ)))
  have hA_eq : A = (Ideal.span {(9 : ℤ)}).toTwoSided := by
    ext x
    simp only [A, M, ← TwoSidedIdeal.toTwoSided_mul, Ideal.mem_toTwoSided,
      Ideal.span_singleton_mul_span_singleton]
    norm_num
  have htot : eulerTotient A = 6 := by
    rw [hA_eq]
    have h9 := eulerTotient_int_span_nat (n := 9) (by decide)
    have ht9 : Nat.totient 9 = 6 := by decide
    exact h9.trans ht9
  have hfin : Finite (ℤ ⧸ A) := by
    rw [hA_eq]
    exact Finite.of_equiv (ZMod 9)
      ((Int.quotientSpanEquivZMod (9 : ℤ)).symm.trans
        (quotientToTwoSidedRingEquiv (Ideal.span {(9 : ℤ)})).symm).toEquiv
  refine ⟨hMmax, hfin, by omega, fun hRSA ↦ ?_⟩
  obtain ⟨_, _, e, d, _, he, _, hd, _, _, _, hed⟩ := (isRSAIdeal_def A).mp hRSA
  have h3 : (3 : ℤ) ^ (e * d) - 3 ∈ A := hed 3
  rw [hA_eq, Ideal.mem_toTwoSided, Ideal.mem_span_singleton] at h3
  have hpow_ge : 2 ≤ e * d := by nlinarith
  have hdvd9 : (9 : ℤ) ∣ (3 : ℤ) ^ (e * d) := by
    rw [show e * d = (e * d - 2) + 2 by omega, pow_add]
    exact dvd_mul_of_dvd_right (by norm_num : (9 : ℤ) ∣ (3 : ℤ) ^ 2) _
  have hdvd3 : (9 : ℤ) ∣ (3 : ℤ) := by
    have hsub := dvd_sub hdvd9 h3
    simp at hsub
  norm_num at hdvd3

/-- **Discrepancy witness 2 for Theorem 5** (`arXiv:2206.14775v1`, lines 254 and 283): in the
noncommutative CI-ring `R = Matrix (Fin 2) (Fin 2) ℤ`, `M = M₂(2ℤ)` is a maximal two-sided ideal
whose quotient `M₂(𝔽₂)` is finite with `φ(M) = |GL₂(𝔽₂)| = 6 > 2`, yet `M` is **not** an RSA-ideal
because `M₂(𝔽₂)` is not reduced (`E_{0,1} ^ 2 = 0` with `E_{0,1} ≠ 0`). -/
theorem not_isRSAIdeal_matrix_fin_two_span_two :
    let M : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ) :=
      (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)
    M.IsMaximal ∧ Finite (Matrix (Fin 2) (Fin 2) ℤ ⧸ M) ∧ 2 < eulerTotient M ∧
      ¬ IsRSAIdeal M := by
  intro M
  have h2max : (Ideal.span {(2 : ℤ)}).toTwoSided.IsMaximal :=
    (ideal_isMaximal_iff_toTwoSided_isMaximal (Ideal.span {(2 : ℤ)})).mp
      (PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (2 : ℤ)))
  have hMmax : M.IsMaximal :=
    (matrix_isMaximal_iff (I := (Ideal.span {(2 : ℤ)}).toTwoSided) (n := Fin 2)).mpr h2max
  let redMat : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    { toFun := fun X i j ↦ (X i j : ZMod 2)
      map_one' := by
        ext i j
        simp [Matrix.one_apply]
      map_mul' := fun X Y ↦ by
        ext i j
        change ((∑ k, X i k * Y k j : ℤ) : ZMod 2) = ∑ k, (X i k : ZMod 2) * (Y k j : ZMod 2)
        push_cast
        rfl
      map_zero' := by
        ext i j
        simp
      map_add' := fun X Y ↦ by
        ext i j
        change ((X i j + Y i j : ℤ) : ZMod 2) = (X i j : ZMod 2) + (Y i j : ZMod 2)
        push_cast
        rfl }
  have hker : ker (redMat : Matrix (Fin 2) (Fin 2) ℤ →ₙ+* Matrix (Fin 2) (Fin 2) (ZMod 2)) = M := by
    ext X
    rw [mem_ker]
    change (fun i j ↦ (X i j : ZMod 2)) = 0 ↔ ∀ i j, X i j ∈ (Ideal.span {(2 : ℤ)}).toTwoSided
    simp only [funext_iff, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_toTwoSided,
      Ideal.mem_span_singleton]
    norm_cast
  have hsurj :
      Function.Surjective
        (redMat : Matrix (Fin 2) (Fin 2) ℤ →ₙ+* Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    fun Y ↦ ⟨fun i j ↦ (Y i j).val, by
      ext i j
      change (((Y i j).val : ℕ) : ZMod 2) = Y i j
      exact ZMod.natCast_zmod_val (Y i j)⟩
  let eqvMat : Matrix (Fin 2) (Fin 2) ℤ ⧸ M ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    (quotEquivOfEq hker.symm).trans (quotientKerEquivOfSurjective _ hsurj)
  have hfin : Finite (Matrix (Fin 2) (Fin 2) ℤ ⧸ M) :=
    Finite.of_equiv (Matrix (Fin 2) (Fin 2) (ZMod 2)) eqvMat.symm.toEquiv
  have hcard_units : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ = 6 := by decide
  have htot : eulerTotient M = 6 := by
    rw [eulerTotient_eq_natCard_units_of_ringEquiv M eqvMat, Nat.card_eq_fintype_card,
      hcard_units]
  refine ⟨hMmax, hfin, by omega, fun hRSA ↦ ?_⟩
  obtain ⟨_, _, e, d, _, he, _, hd, _, _, _, hed⟩ := (isRSAIdeal_def M).mp hRSA
  let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  have hE_mem : E ^ (e * d) - E ∈ M := hed E
  have hE_eqv : eqvMat (TwoSidedIdeal.Quotient.mk M (E ^ (e * d) - E)) = 0 := by
    rw [(TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := M)).mpr hE_mem, map_zero]
  have hE_img : eqvMat (TwoSidedIdeal.Quotient.mk M E) = Matrix.single 0 1 1 := by
    ext i j
    simp only [eqvMat, RingEquiv.trans_apply, quotEquivOfEq_mk, quotientKerEquivOfSurjective_mk]
    fin_cases i <;> fin_cases j <;> decide
  have hE_sq : (eqvMat (TwoSidedIdeal.Quotient.mk M E)) ^ 2 = 0 := by
    rw [hE_img, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgt : 2 ≤ e * d := by nlinarith
  have hE_pow : (eqvMat (TwoSidedIdeal.Quotient.mk M E)) ^ (e * d) = 0 := by
    rw [show e * d = (e * d - 2) + 2 by omega, pow_add, hE_sq, mul_zero]
  have hE_sub :
      eqvMat (TwoSidedIdeal.Quotient.mk M (E ^ (e * d) - E)) =
        (eqvMat (TwoSidedIdeal.Quotient.mk M E)) ^ (e * d) -
          eqvMat (TwoSidedIdeal.Quotient.mk M E) := by
    rw [map_sub (TwoSidedIdeal.Quotient.mk M), map_sub eqvMat]
    congr 1
    rw [← TwoSidedIdeal.Quotient.coe_mkRingHom M, map_pow, map_pow,
      TwoSidedIdeal.Quotient.coe_mkRingHom M]
  rw [hE_sub, hE_pow, zero_sub, neg_eq_zero, hE_img] at hE_eqv
  have h01 := congrFun (congrFun hE_eqv 0) 1
  simp at h01

end TheoremFiveAndCorollaryTwo

/-- **Complete remainder system and RSA roundtrip witness**: in `R = ℤ` modulo `15ℤ`, the set
`W = {w : ℤ | 0 ≤ w ∧ w < 15}` is a complete system of remainders (`IsCompleteRemainderSystem`),
`15ℤ` is an RSA-ideal, and encrypting `m = 7 ∈ W` with `e = 3` and decrypting with `d = 3`
uniquely recovers `7` inside `W`. -/
theorem isCompleteRemainderSystem_int_span_fifteen :
    let A : TwoSidedIdeal ℤ := (Ideal.span {(15 : ℤ)}).toTwoSided
    let W : Set ℤ := {w : ℤ | 0 ≤ w ∧ w < 15}
    IsCompleteRemainderSystem A W ∧ IsRSAIdeal A ∧
      ((7 : ℤ) ∈ W ∧ rsaDecrypt 3 (rsaEncrypt 3 (7 : ℤ)) - 7 ∈ A ∧
        ∀ w ∈ W, rsaDecrypt 3 (rsaEncrypt 3 (7 : ℤ)) - w ∈ A → w = 7) := by
  intro A W
  have hW : IsCompleteRemainderSystem A W := by
    intro r
    refine ⟨r % 15, ⟨⟨by omega, by omega⟩, ?_⟩, fun w ⟨hwW, hrw⟩ ↦ ?_⟩
    · rw [Ideal.mem_toTwoSided, Ideal.mem_span_singleton]
      exact ⟨r / 15, by omega⟩
    · rw [Ideal.mem_toTwoSided, Ideal.mem_span_singleton] at hrw
      obtain ⟨k, hk⟩ := hrw
      have h0 : 0 ≤ w := hwW.1
      have h15 : w < 15 := hwW.2
      omega
  have htot : eulerTotient A = 8 :=
    (eulerTotient_int_span_nat (n := 15) (by decide)).trans (by decide)
  have hed : ∀ x : ℤ, x ^ (3 * 3) - x ∈ A :=
    pow_mul_sub_mem_of_isRSAIdeal_of_coprime isRSAIdeal_int_span_fifteen
      (e := 3) (d := 3) (t := 1) (by rw [htot])
  exact ⟨hW, isRSAIdeal_int_span_fifteen,
    rsaDecrypt_rsaEncrypt_unique_in_remainderSystem hW hed (m := (7 : ℤ)) ⟨by omega, by omega⟩⟩

/-- **Noncommutative CI-ring RSA-ideal witness**: the direct product `ℤ × HurwitzQuaternion` is a
genuinely noncommutative CI-ring whose two-sided ideal `A = ker (ℤ × HurwitzQuaternion → ZMod 5)`
(projection onto the first coordinate modulo `5`) satisfies
`(ℤ × HurwitzQuaternion) ⧸ A ≃+* ZMod 5`, `eulerTotient A = 4 > 2`, and `IsRSAIdeal A`
(`e = 3, d = 3, t = 2`). -/
theorem isRSAIdeal_noncomm_prod_int_hurwitz :
    let f : ℤ × HurwitzQuaternion →+* ZMod 5 :=
      (Int.castRingHom (ZMod 5)).comp (RingHom.fst ℤ HurwitzQuaternion)
    let A : TwoSidedIdeal (ℤ × HurwitzQuaternion) := TwoSidedIdeal.ker f.toNonUnitalRingHom
    IsCommutingIdealRing (ℤ × HurwitzQuaternion) ∧
      (∃ a b : ℤ × HurwitzQuaternion, a * b ≠ b * a) ∧
      IsRSAIdeal A ∧ eulerTotient A = 4 := by
  intro f A
  have _ : IsCommutingIdealRing HurwitzQuaternion := instIsCommutingIdealRingHurwitzQuaternion
  have hnoncomm : ∃ a b : ℤ × HurwitzQuaternion, a * b ≠ b * a := by
    obtain ⟨x, y, hxy⟩ := exists_mul_ne_comm_hurwitzQuaternion
    exact ⟨(0, x), (0, y), fun h ↦ hxy (congrArg Prod.snd h)⟩
  have hsurj : Function.Surjective f.toNonUnitalRingHom := fun z ↦
    ⟨((z.val : ℤ), 0), by
      change ((z.val : ℤ) : ZMod 5) = z
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  let eqv : (ℤ × HurwitzQuaternion) ⧸ A ≃+* ZMod 5 :=
    quotientKerEquivOfSurjective f.toNonUnitalRingHom hsurj
  have hfin : Finite ((ℤ × HurwitzQuaternion) ⧸ A) :=
    Finite.of_equiv (ZMod 5) eqv.symm.toEquiv
  have hcard_units : Fintype.card (ZMod 5)ˣ = 4 := by decide
  have htot : eulerTotient A = 4 := by
    rw [eulerTotient_eq_natCard_units_of_ringEquiv A eqv, Nat.card_eq_fintype_card, hcard_units]
  have hRSA : IsRSAIdeal A := by
    refine ⟨hfin, by omega, 3, 3, 2, by omega, by omega, by omega, by omega,
      by rw [htot]; decide, by omega, fun x ↦ ?_⟩
    rw [mem_ker]
    change f (x ^ (3 * 3) - x) = 0
    rw [map_sub, map_pow]
    generalize f x = z
    fin_cases z <;> rfl
  exact ⟨inferInstance, hnoncomm, hRSA, htot⟩

end Papers.arxiv_2206_14775
