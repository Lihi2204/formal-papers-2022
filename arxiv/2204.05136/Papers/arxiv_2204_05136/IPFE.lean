module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panzade, Daniel Takabi, "SoK:
   Privacy Preserving Machine Learning using Functional Encryption: Opportunities and
   Challenges", arXiv:2204.05136, https://arxiv.org/abs/2204.05136, DOI:
   https://doi.org/10.1109/JIOT.2023.3338220. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.Encryption.Functional
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# Section 2.1: Inner-Product Functional Encryption (IPFE)

This module formalizes the DDH-based inner-product functional encryption scheme
`Π_ipfe = (Setup, Encrypt, KeyDerivation, Decrypt)` from Section 2.1
(`main.tex`, lines 327–355) and proves its algebraic and
`Cslib.Crypto.FE.Correct` correctness.

Following `CslibFrontier.Crypto.Computational.DiscreteLog`, prime-order cyclic groups are written
additively as `ZMod q`-modules, so the paper's `g ^ α` is `α • g`, group multiplication `u · v` is
`u + v`, and division `u / v` is `u - v`.

## Main definitions

* `Papers.«arxiv-2204.05136».innerProduct`: the inner product `∑ i, x i * y i` on `Fin ℓ → ZMod q`.
* `Papers.«arxiv-2204.05136».IPFECiphertext`, `Papers.«arxiv-2204.05136».IPFESecretKey`:
  ciphertext `(Ct₀, (Ctᵢ)_{i ∈ [ℓ]})` and functional secret key `(y, ⟨y, s⟩)`.
* `Papers.«arxiv-2204.05136».ipfeFunctionality`: the inner-product functionality as a
  `Cslib.Crypto.FE.Functionality`.
* `Papers.«arxiv-2204.05136».ipfeSetup`, `Papers.«arxiv-2204.05136».ipfeEncrypt`,
  `Papers.«arxiv-2204.05136».ipfeKeyDerivation`, `Papers.«arxiv-2204.05136».ipfeDecryptGroup`,
  `Papers.«arxiv-2204.05136».ipfeDecrypt`, `Papers.«arxiv-2204.05136».ipfeFE`: the Section 2.1
  IPFE algorithms and bundled `Cslib.Crypto.FE` scheme.
* `Papers.«arxiv-2204.05136».ipfeFEOfFamily`: specialization to any
  `Cslib.Crypto.PrimeOrderGroupFamily`.

## Main results

* `Papers.«arxiv-2204.05136».ipfeDecryptGroup_eq`: algebraic correctness identity
  `∑ i, y i • Ct_i - ⟨y, s⟩ • Ct₀ = ⟨x, y⟩ • g` (`main.tex:343-355`).
* `Papers.«arxiv-2204.05136».ipfeDecrypt_eq_some`: exact discrete-logarithm recovery of `⟨x, y⟩`.
* `Papers.«arxiv-2204.05136».ipfeFE_correct`, `Papers.«arxiv-2204.05136».ipfeFEOfFamily_correct`:
  `Cslib.Crypto.FE.Correct` for the Section 2.1 IPFE scheme.
* `Papers.«arxiv-2204.05136».ipfeFE_correct_nonvacuous`: non-degenerate witness on `ZMod 5` with
  `ℓ = 2`.

## References

* P. Panzade and D. Takabi, *SoK: Privacy Preserving Machine Learning using Functional Encryption:
  Opportunities and Challenges*, arXiv:2204.05136, Section 2.1 (`main.tex:327-355`).
* M. Abdalla, F. Bourse, A. De Caro, and D. Pointcheval, *Simple Functional Encryption Schemes
  for Inner Products*, PKC 2015.
-/

public section

namespace Papers.arxiv_2204_05136

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Inner product and data types -/

/-- The inner product `⟨x, y⟩ = ∑ i : Fin ℓ, x i * y i` in `ZMod q` (`main.tex:354`). -/
@[expose] def innerProduct {q ℓ : ℕ} (x y : Fin ℓ → ZMod q) : ZMod q :=
  ∑ i : Fin ℓ, x i * y i

theorem innerProduct_comm {q ℓ : ℕ} (x y : Fin ℓ → ZMod q) :
    innerProduct x y = innerProduct y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem innerProduct_zero_left {q ℓ : ℕ} (y : Fin ℓ → ZMod q) :
    innerProduct (0 : Fin ℓ → ZMod q) y = 0 := by
  simp [innerProduct]

@[simp] theorem innerProduct_zero_right {q ℓ : ℕ} (x : Fin ℓ → ZMod q) :
    innerProduct x (0 : Fin ℓ → ZMod q) = 0 := by
  simp [innerProduct]

theorem innerProduct_add_left {q ℓ : ℕ} (x₁ x₂ y : Fin ℓ → ZMod q) :
    innerProduct (x₁ + x₂) y = innerProduct x₁ y + innerProduct x₂ y := by
  simp only [innerProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem innerProduct_sub_left {q ℓ : ℕ} (x₁ x₂ y : Fin ℓ → ZMod q) :
    innerProduct (x₁ - x₂) y = innerProduct x₁ y - innerProduct x₂ y := by
  simp only [innerProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem innerProduct_fin_zero {q : ℕ} (x y : Fin 0 → ZMod q) :
    innerProduct x y = 0 := by
  simp [innerProduct]

theorem innerProduct_fin_succ {q ℓ : ℕ} (x y : Fin (ℓ + 1) → ZMod q) :
    innerProduct x y =
      innerProduct (fun i : Fin ℓ => x i.castSucc) (fun i : Fin ℓ => y i.castSucc) +
        x (Fin.last ℓ) * y (Fin.last ℓ) :=
  Fin.sum_univ_castSucc fun i => x i * y i

theorem innerProduct_smul_left {q ℓ : ℕ} (a : ZMod q) (x y : Fin ℓ → ZMod q) :
    innerProduct (a • x) y = a * innerProduct x y := by
  simp only [innerProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- An IPFE ciphertext `Ct = (Ct₀, (Ctᵢ)_{i ∈ [ℓ]})` (`main.tex:333`). -/
@[ext] structure IPFECiphertext (G : Type*) (ℓ : ℕ) where
  /-- The randomness commitment `Ct₀ = r • g` (multiplicatively `g^r`). -/
  c0 : G
  /-- The encrypted coordinates `Ctᵢ = r • hᵢ + xᵢ • g` (multiplicatively `hᵢ^r · g^{xᵢ}`). -/
  coords : Fin ℓ → G

/-- A functional secret key for vector `y` in the Section 2.1 IPFE scheme (`main.tex:334,349`),
pairing `y` with the scalar `sk_fe = ⟨y, s⟩`. -/
@[ext] structure IPFESecretKey (q ℓ : ℕ) where
  /-- The function vector `y ∈ (ZMod q)^ℓ`. -/
  vec : Fin ℓ → ZMod q
  /-- The inner-product key scalar `sk_fe = ∑ i, y i * s i`. -/
  scalar : ZMod q

/-! ### Inner-product functionality and Section 2.1 algorithms -/

/-- The inner-product functionality `(y, x) ↦ ⟨x, y⟩` on `(ZMod q)^ℓ` (`main.tex:327-354`), with
null function identifier `0` (whose evaluation is identically `0`, leaking nothing beyond `ℓ`). -/
@[expose] def ipfeFunctionality (q ℓ : ℕ) :
    FE.Functionality (Fin ℓ → ZMod q) (Fin ℓ → ZMod q) (ZMod q) where
  eval y x := some (innerProduct x y)
  null := 0

section FixedGroup

variable {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (ℓ : ℕ)

/-- `Setup(1^λ, 1^ℓ)` of the Section 2.1 IPFE scheme (`main.tex:332`): sample `s ← (ZMod q)^ℓ`,
set `mpk = (sᵢ • g)_{i ∈ [ℓ]}` and `msk = s`. -/
@[expose] noncomputable def ipfeSetup : ProbComp ((Fin ℓ → G) × (Fin ℓ → ZMod q)) := do
  let s ← $ᵗ (Fin ℓ → ZMod q)
  return (fun i => s i • g, s)

/-- `Encrypt(mpk, x)` of the Section 2.1 IPFE scheme (`main.tex:333`): sample `r ← ZMod q`,
set `Ct₀ = r • g` and `Ctᵢ = r • mpk i + x i • g`. -/
@[expose] noncomputable def ipfeEncrypt (mpk : Fin ℓ → G) (x : Fin ℓ → ZMod q) :
    ProbComp (IPFECiphertext G ℓ) := do
  let r ← $ᵗ ZMod q
  return ⟨r • g, fun i => r • mpk i + x i • g⟩

/-- `KeyDerivation(msk, y)` of the Section 2.1 IPFE scheme (`main.tex:334,349`): compute
`sk_fe = ⟨y, msk⟩` and return `(y, sk_fe)`. -/
@[expose] def ipfeKeyDerivation (msk : Fin ℓ → ZMod q) (y : Fin ℓ → ZMod q) :
    ProbComp (IPFESecretKey q ℓ) :=
  pure ⟨y, innerProduct y msk⟩

/-- The group element `∑ i, yᵢ • Ctᵢ - sk_fe • Ct₀` computed before taking the discrete logarithm
in `Decrypt(mpk, Ct, sk_fe)` (`main.tex:335-341`). -/
@[expose] def ipfeDecryptGroup (sk : IPFESecretKey q ℓ) (ct : IPFECiphertext G ℓ) : G :=
  (∑ i : Fin ℓ, sk.vec i • ct.coords i) - sk.scalar • ct.c0

/-- `Decrypt(mpk, Ct, sk_fe)` of the Section 2.1 IPFE scheme (`main.tex:335-341`): compute the
discrete logarithm in base `g` of `ipfeDecryptGroup sk ct`, returning `none` if the element is not
in the subgroup generated by `g`. -/
noncomputable def ipfeDecrypt (sk : IPFESecretKey q ℓ) (ct : IPFECiphertext G ℓ) :
    Option (ZMod q) := by
  classical
  exact if h : ∃ z : ZMod q, z • g = ipfeDecryptGroup q ℓ sk ct then
    some h.choose
  else
    none

/-- The Section 2.1 IPFE scheme packaged as a `Cslib.Crypto.FE` scheme (`main.tex:331-342`). -/
@[expose] noncomputable def ipfeFE :
    FE (Fin ℓ → G) (Fin ℓ → ZMod q) (Fin ℓ → ZMod q) (IPFESecretKey q ℓ)
      (Fin ℓ → ZMod q) (IPFECiphertext G ℓ) (ZMod q) where
  setup := ipfeSetup q g ℓ
  keyGen := ipfeKeyDerivation q ℓ
  encrypt := ipfeEncrypt q g ℓ
  decrypt := ipfeDecrypt q g ℓ

/-! ### Correctness (`main.tex:343-355`) -/

omit [NeZero q] in
/-- **Algebraic correctness of Section 2.1 IPFE** (`main.tex:343-355`):
`∑ i, yᵢ • (r • (sᵢ • g) + xᵢ • g) - ⟨y, s⟩ • (r • g) = ⟨x, y⟩ • g`. -/
theorem ipfeDecryptGroup_eq (s x y : Fin ℓ → ZMod q) (r : ZMod q) :
    ipfeDecryptGroup q ℓ ⟨y, innerProduct y s⟩ ⟨r • g, fun i => r • (s i • g) + x i • g⟩ =
      innerProduct x y • g := by
  simp only [ipfeDecryptGroup, innerProduct]
  have hterm : ∀ i : Fin ℓ,
      y i • (r • (s i • g) + x i • g) = (y i * s i * r) • g + (y i * x i) • g := fun i => by
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    congr 1
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, smul_smul, ← add_smul,
    ← sub_smul]
  congr 1
  have hcancel : (∑ i : Fin ℓ, y i * s i * r) = (∑ i : Fin ℓ, y i * s i) * r := by
    rw [Finset.sum_mul]
  rw [hcancel, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Discrete-logarithm recovery for Section 2.1 IPFE** (`main.tex:343-355`): whenever `z ↦ z • g`
is injective on `ZMod q`, `ipfeDecrypt` recovers `some ⟨x, y⟩`. -/
theorem ipfeDecrypt_eq_some (hg : Function.Injective fun z : ZMod q => z • g)
    (s x y : Fin ℓ → ZMod q) (r : ZMod q) :
    ipfeDecrypt q g ℓ ⟨y, innerProduct y s⟩ ⟨r • g, fun i => r • (s i • g) + x i • g⟩ =
      some (innerProduct x y) := by
  unfold ipfeDecrypt
  have hex : ∃ z : ZMod q,
      z • g = ipfeDecryptGroup q ℓ ⟨y, innerProduct y s⟩
        ⟨r • g, fun i => r • (s i • g) + x i • g⟩ :=
    ⟨innerProduct x y, (ipfeDecryptGroup_eq q g ℓ s x y r).symm⟩
  rw [dite_eq_left hex]
  congr 1
  exact hg (hex.choose_spec.trans (ipfeDecryptGroup_eq q g ℓ s x y r))

/-- **Section 2.1 IPFE correctness** (`main.tex:343-355`) as `Cslib.Crypto.FE.Correct`: for every
supported key pair `(mpk, msk)`, function vector `y`, message `x`, secret key `sk`, and ciphertext
`ct`, decryption yields `some ⟨x, y⟩`. -/
theorem ipfeFE_correct (hg : Function.Injective fun z : ZMod q => z • g) :
    (ipfeFE q g ℓ).Correct (ipfeFunctionality q ℓ) := by
  intro keys hkeys y x out hout sk hsk ct hct
  simp only [ipfeFE, ipfeSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨s, -, rfl⟩ := hkeys
  simp only [ipfeFunctionality, Option.some.injEq] at hout
  subst hout
  simp only [ipfeFE, ipfeKeyDerivation, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsk
  subst hsk
  simp only [ipfeFE, ipfeEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨r, -, rfl⟩ := hct
  exact ipfeDecrypt_eq_some q g ℓ hg s x y r

end FixedGroup

/-! ### Instantiation on `Cslib.Crypto.PrimeOrderGroupFamily` and non-vacuity -/

/-- The Section 2.1 IPFE scheme instantiated on a `PrimeOrderGroupFamily` `F` at group parameters
`d` and vector length `ℓ`. -/
@[expose] noncomputable def ipfeFEOfFamily (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ) :
    FE (Fin ℓ → F.Carrier d) (Fin ℓ → ZMod (F.order d)) (Fin ℓ → ZMod (F.order d))
      (IPFESecretKey (F.order d) ℓ) (Fin ℓ → ZMod (F.order d))
      (IPFECiphertext (F.Carrier d) ℓ) (ZMod (F.order d)) :=
  ipfeFE (F.order d) (F.generator d) ℓ

/-- Every prime-order group in a `PrimeOrderGroupFamily` satisfies `FE.Correct` for the Section 2.1
IPFE scheme (`main.tex:343-355`). -/
theorem ipfeFEOfFamily_correct (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ) :
    (ipfeFEOfFamily F d ℓ).Correct (ipfeFunctionality (F.order d) ℓ) :=
  ipfeFE_correct (F.order d) (F.generator d) ℓ (F.smul_generator_injective d)

/-- Concrete non-vacuity witness for Section 2.1 IPFE on the prime-order group `ZMod 5` with
`ℓ = 2`, `x = (2, 3)`, and `y = (4, 1)` (whose inner product is `2 * 4 + 3 * 1 = 1 ≠ 0` mod 5). -/
theorem ipfeFE_correct_nonvacuous :
    (ipfeFE 5 (1 : ZMod 5) 2).Correct (ipfeFunctionality 5 2) ∧
      innerProduct (![2, 3] : Fin 2 → ZMod 5) (![4, 1] : Fin 2 → ZMod 5) = 1 ∧
      (1 : ZMod 5) ≠ 0 := by
  refine ⟨ipfeFE_correct 5 (1 : ZMod 5) 2 ?_, ?_, by decide⟩
  · intro a b hab
    simpa using hab
  · simp only [innerProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    decide

end Papers.arxiv_2204_05136
