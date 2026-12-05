module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Abhishek, E. George Dharma Prakash
   Raj, "Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for
   Cryptography", arXiv:2208.01634, https://arxiv.org/abs/2208.01634, DOI:
   https://doi.org/10.2478/cait-2021-0045. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

/-!
# Core Definitions for Short Weierstrass Elliptic Curves in Cryptography

Formalizes the definitions and basic structural properties from Sections 2 and 4 of
Kunal Abhishek and E. George Dharma Prakash Raj, *"Evaluation of Computational Approaches of
Short Weierstrass Elliptic Curves for Cryptography"* (`arXiv:2208.01634`,
DOI `10.2478/cait-2021-0045`):

* Section 2.1, Eq. (1): Short Weierstrass elliptic curves `y² = x³ + a x + b` with
  `4 a³ + 27 b² ≠ 0` over a field of characteristic greater than `3`, together with Algorithm 1
  Step 10 (`curveOfJInvariant`).
* Section 2.2, Definition 1 & Eq. (2): Elliptic Curve Discrete Logarithm Problem (ECDLP),
  including existence and uniqueness of the discrete logarithm in `[0, n - 1]`.
* Section 2.2, Definition 2: Supersingular elliptic curves (`p ∣ t`) and the trace-square
  sufficiency condition `t² ∈ {0, q, 2q, 3q, 4q}`.
* Section 2.2, Definition 3: Embedding degree `k` of a base point of order `n` over `𝔽_q`.
* Section 2.2, Definition 4: Prime field anomalous curves (`#E(𝔽_p) = p`, equivalently `t = 1`).
* Section 4: Cryptographic curve selection criteria `C1`, `C2`, and `C3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2208_01634

open WeierstrassCurve

/-! ### Section 2.1: Short Weierstrass Elliptic Curves (Eq. (1)) -/

section ShortWeierstrass

variable {R : Type*} [CommRing R]

/-- Short Weierstrass elliptic curve `y² = x³ + a x + b` (Section 2.1, Eq. (1),
`paper.md:32-38`). -/
@[expose] def shortWeierstrass (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

@[simp] lemma shortWeierstrass_a₁ (a b : R) : (shortWeierstrass a b).a₁ = 0 := rfl
@[simp] lemma shortWeierstrass_a₂ (a b : R) : (shortWeierstrass a b).a₂ = 0 := rfl
@[simp] lemma shortWeierstrass_a₃ (a b : R) : (shortWeierstrass a b).a₃ = 0 := rfl
@[simp] lemma shortWeierstrass_a₄ (a b : R) : (shortWeierstrass a b).a₄ = a := rfl
@[simp] lemma shortWeierstrass_a₆ (a b : R) : (shortWeierstrass a b).a₆ = b := rfl

/-- Every `shortWeierstrass a b` curve is in Mathlib's canonical `WeierstrassCurve.IsShortNF`. -/
instance instIsShortNF_shortWeierstrass (a b : R) : (shortWeierstrass a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The affine equation of `shortWeierstrass a b` is literally `y² = x³ + a x + b`
(Eq. (1), `paper.md:35`). -/
theorem shortWeierstrass_equation_iff (a b x y : R) :
    (shortWeierstrass a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.toAffine, shortWeierstrass]
  constructor <;> intro h <;> linear_combination h

/-- Discriminant of `shortWeierstrass a b`: `Δ = -16 (4 a³ + 27 b²)`
(Section 2.1, `paper.md:38`). -/
theorem shortWeierstrass_Δ (a b : R) :
    (shortWeierstrass a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simpa using (shortWeierstrass a b).Δ_of_isShortNF

/-- Over a field with `2 ≠ 0`, `shortWeierstrass a b` is nonsingular (`IsElliptic`) if and only
if `4 a³ + 27 b² ≠ 0` (Section 2.1, `paper.md:38`). -/
theorem isElliptic_shortWeierstrass_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F) :
    (shortWeierstrass a b).IsElliptic ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortWeierstrass_Δ]
  have h16 : (-16 : F) ≠ 0 := by
    have : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [this, neg_ne_zero]
    exact pow_ne_zero 4 h2
  exact mul_ne_zero_iff_left h16

/-- Construct the `IsElliptic` instance for `shortWeierstrass a b` from `4 a³ + 27 b² ≠ 0`
when `(2 : F) ≠ 0`. -/
theorem isElliptic_shortWeierstrass {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortWeierstrass a b).IsElliptic :=
  (isElliptic_shortWeierstrass_iff h2 a b).mpr hΔ

/-- Over a field with `2 ≠ 0` and `3 ≠ 0`, every elliptic curve is isomorphic via a variable change
to a short Weierstrass curve, preserving point count and Frobenius trace. -/
theorem exists_shortWeierstrass_pointCount_eq {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ (a b : F), (shortWeierstrass a b).IsElliptic ∧
      Nat.card (shortWeierstrass a b).toAffine.Point = Nat.card W.toAffine.Point ∧
      (shortWeierstrass a b).frobeniusTrace = W.frobeniusTrace := by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  let _ : Invertible (3 : F) := invertibleOfNonzero h3
  let C : VariableChange F := W.toShortNF
  let W' : WeierstrassCurve F := C • W
  have hshort : W'.IsShortNF := W.toShortNF_spec
  have hEq : W' = shortWeierstrass W'.a₄ W'.a₆ := by
    ext
    · exact hshort.a₁
    · exact hshort.a₂
    · exact hshort.a₃
    · rfl
    · rfl
  have hEll' : (shortWeierstrass W'.a₄ W'.a₆).IsElliptic := by
    rw [← hEq]
    infer_instance
  refine ⟨W'.a₄, W'.a₆, hEll', ?_, ?_⟩
  · have hpc : W'.pointCount = W.pointCount := W.variableChange_pointCount C
    rw [← WeierstrassCurve.pointCount_eq_card_point (W := shortWeierstrass W'.a₄ W'.a₆),
      ← WeierstrassCurve.pointCount_eq_card_point (W := W), ← hEq, hpc]
  · rw [← hEq]
    exact W.variableChange_frobeniusTrace C

/-- Algorithm 1, Step 10 (`paper.md:192`): given `j₀ ≠ 0, 1728`, setting `k = j₀ / (1728 - j₀)`
produces the short Weierstrass curve `y² = x³ + 3 k x + 2 k`. -/
def curveOfJInvariant {F : Type*} [Field F] (j₀ : F) : WeierstrassCurve F :=
  let k := j₀ / (1728 - j₀)
  shortWeierstrass (3 * k) (2 * k)

/-- `curveOfJInvariant j₀` is in short Weierstrass normal form. -/
instance instIsShortNF_curveOfJInvariant {F : Type*} [Field F] (j₀ : F) :
    (curveOfJInvariant j₀).IsShortNF :=
  instIsShortNF_shortWeierstrass _ _

/-- Correctness of Algorithm 1, Step 10 (`paper.md:192`): over a field with `2 ≠ 0` and `3 ≠ 0`,
for any `j₀ ∉ {0, 1728}`, `curveOfJInvariant j₀` is elliptic and has `j`-invariant equal to `j₀`. -/
theorem isElliptic_and_j_curveOfJInvariant {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {j₀ : F} (hj0 : j₀ ≠ 0) (hj1728 : j₀ ≠ 1728) :
    ∃ (_ : (curveOfJInvariant j₀).IsElliptic), (curveOfJInvariant j₀).j = j₀ := by
  have hsub : (1728 : F) - j₀ ≠ 0 := sub_ne_zero.mpr hj1728.symm
  have hk : j₀ / (1728 - j₀) ≠ 0 := div_ne_zero hj0 hsub
  have h108 : (108 : F) ≠ 0 := by
    have : (108 : F) = 2 ^ 2 * 3 ^ 3 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)
  have h1728 : (1728 : F) ≠ 0 := by
    have : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  set k : F := j₀ / (1728 - j₀)
  have hk1 : k + 1 ≠ 0 := by
    have : k + 1 = 1728 / (1728 - j₀) := by
      dsimp [k]
      field_simp [hsub]
      ring
    rw [this]
    exact div_ne_zero h1728 hsub
  have h427 : 4 * (3 * k) ^ 3 + 27 * (2 * k) ^ 2 ≠ 0 := by
    have : 4 * (3 * k) ^ 3 + 27 * (2 * k) ^ 2 = 108 * k ^ 2 * (k + 1) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h108 (pow_ne_zero 2 hk)) hk1
  have hEll : (curveOfJInvariant j₀).IsElliptic :=
    isElliptic_shortWeierstrass h2 h427
  refine ⟨hEll, ?_⟩
  rw [WeierstrassCurve.j_of_isShortNF]
  change 6912 * (3 * k) ^ 3 / (4 * (3 * k) ^ 3 + 27 * (2 * k) ^ 2) = j₀
  have hnum : 6912 * (3 * k) ^ 3 = 1728 * (108 * k ^ 2) * k := by ring
  have hden : 4 * (3 * k) ^ 3 + 27 * (2 * k) ^ 2 = 108 * k ^ 2 * (k + 1) := by ring
  rw [hnum, hden]
  have h108k2 : 108 * k ^ 2 ≠ 0 := mul_ne_zero h108 (pow_ne_zero 2 hk)
  dsimp [k] at h108k2 hk1 ⊢
  field_simp [hsub, h108k2, hk1, h1728]
  ring

end ShortWeierstrass

/-! ### Section 2.2, Definition 1: Elliptic Curve Discrete Logarithm Problem (Eq. (2)) -/

section ECDLP

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- Definition 1 (ECDLP, `paper.md:41-48`, Eq. (2)): `I` is the discrete logarithm of `Q` to the
base `P` of order `n = addOrderOf P` if `I < addOrderOf P` and `I • P = Q`. -/
def IsDiscreteLog (P Q : W.toAffine.Point) (I : ℕ) : Prop :=
  I < addOrderOf P ∧ I • P = Q

/-- Characterization of `IsDiscreteLog`. -/
theorem isDiscreteLog_iff (P Q : W.toAffine.Point) (I : ℕ) :
    IsDiscreteLog P Q I ↔ I < addOrderOf P ∧ I • P = Q := Iff.rfl

/-- Existence and uniqueness of the discrete logarithm `I ∈ [0, n - 1]` (Definition 1,
`paper.md:41-48`): for any finite-order point `P` on `W` (automatic over a finite field) and any
`Q ∈ ⟨P⟩`, there exists a unique integer `I < addOrderOf P` satisfying `I • P = Q`. -/
theorem existsUnique_discreteLog (P Q : W.toAffine.Point) (hfin : IsOfFinAddOrder P)
    (hQ : Q ∈ AddSubgroup.zmultiples P) :
    ∃! I : ℕ, IsDiscreteLog P Q I := by
  have hpos : 0 < addOrderOf P := hfin.addOrderOf_pos
  rcases hQ with ⟨k, rfl⟩
  let n : ℕ := addOrderOf P
  let r : ℕ := (k % (n : ℤ)).toNat
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hpos
  have hr_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn_pos_z.ne'
  have hr_lt_z : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_pos_z
  have hr_coe : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < n := by
    have : (r : ℤ) < (n : ℤ) := hr_coe ▸ hr_lt_z
    exact Int.ofNat_lt.mp this
  have hr_eq : r • P = k • P := by
    have hdiv : (n : ℤ) * (k / (n : ℤ)) + (r : ℤ) = k := by
      rw [hr_coe]
      exact Int.mul_ediv_add_emod k (n : ℤ)
    have hnP : (n : ℤ) • P = 0 := by
      rw [natCast_zsmul]
      exact addOrderOf_nsmul_eq_zero P
    calc r • P = (r : ℤ) • P := (natCast_zsmul P r).symm
      _ = (k / (n : ℤ)) • ((n : ℤ) • P) + (r : ℤ) • P := by rw [hnP, smul_zero, zero_add]
      _ = ((n : ℤ) * (k / (n : ℤ)) + (r : ℤ)) • P := by
        rw [add_zsmul, mul_comm (n : ℤ), mul_zsmul]
      _ = k • P := by rw [hdiv]
  refine ⟨r, ⟨hr_lt, hr_eq⟩, ?_⟩
  intro I ⟨hI_lt, hI_eq⟩
  have hmod : I • P = r • P := hI_eq.trans hr_eq.symm
  rw [nsmul_eq_nsmul_iff_modEq] at hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hI_lt, Nat.mod_eq_of_lt hr_lt] at hmod

/-- Over any finite field, every point `P` on `W` has finite order, so every `Q ∈ ⟨P⟩` has a
unique discrete logarithm in `[0, addOrderOf P - 1]`. -/
theorem existsUnique_discreteLog_of_finite [Finite F] (P Q : W.toAffine.Point)
    (hQ : Q ∈ AddSubgroup.zmultiples P) :
    ∃! I : ℕ, IsDiscreteLog P Q I := by
  have : Finite W.toAffine.Point := by
    have : Finite {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} := inferInstance
    let e : W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} :=
      { toFun := fun
          | .zero => none
          | .some x y h => some ⟨(x, y), h⟩
        invFun := fun
          | none => .zero
          | some ⟨(x, y), h⟩ => .some x y h
        left_inv := fun
          | .zero => rfl
          | .some _ _ _ => rfl
        right_inv := fun
          | none => rfl
          | some ⟨(_, _), _⟩ => rfl }
    exact Finite.of_equiv _ e.symm
  exact existsUnique_discreteLog P Q (isOfFinAddOrder_of_finite P) hQ

end ECDLP

/-! ### Section 2.2, Definition 2: Supersingular Elliptic Curves -/

section Supersingular

variable {F : Type*} [Field F] [Finite F]

/-- Definition 2 (`paper.md:52`): an elliptic curve `W` over a finite field `F` of characteristic
`p` is supersingular if and only if `p` divides its Frobenius trace `t = q + 1 - #W(F)`. -/
theorem isSupersingular_iff_dvd_frobeniusTrace {p : ℕ} [Fact p.Prime] [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    W.IsSupersingular p ↔ (p : ℤ) ∣ W.frobeniusTrace := by
  have : ExpChar F p := (expChar_prime_iff (R := F) (Fact.out : p.Prime)).mpr inferInstance
  exact WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p W

/-- Sufficiency half of Definition 2 (`paper.md:53`): if `t² ∈ {0, q, 2q, 3q, 4q}` where
`q = #F` and `p = char F`, then `p ∣ t` and therefore `W` is supersingular. -/
theorem isSupersingular_of_frobeniusTrace_sq_mem {p : ℕ} [Fact p.Prime] [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 = 0 ∨
      W.frobeniusTrace ^ 2 = (Nat.card F : ℤ) ∨
      W.frobeniusTrace ^ 2 = 2 * (Nat.card F : ℤ) ∨
      W.frobeniusTrace ^ 2 = 3 * (Nat.card F : ℤ) ∨
      W.frobeniusTrace ^ 2 = 4 * (Nat.card F : ℤ)) :
    W.IsSupersingular p := by
  rw [isSupersingular_iff_dvd_frobeniusTrace]
  have hp_dvd_q : (p : ℤ) ∣ (Nat.card F : ℤ) := by
    let _ : Fintype F := Fintype.ofFinite F
    obtain ⟨n, -, hcard⟩ := FiniteField.card F p
    rw [Nat.card_eq_fintype_card, hcard]
    have h1 : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.ne_zero
    exact Int.natCast_dvd_natCast.mpr h1
  have hp_dvd_sq : (p : ℤ) ∣ W.frobeniusTrace ^ 2 := by
    rcases ht with h | h | h | h | h
    · rw [h]; exact dvd_zero _
    · rw [h]; exact hp_dvd_q
    · rw [h]; exact dvd_mul_of_dvd_right hp_dvd_q 2
    · rw [h]; exact dvd_mul_of_dvd_right hp_dvd_q 3
    · rw [h]; exact dvd_mul_of_dvd_right hp_dvd_q 4
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  exact hp_prime.dvd_of_dvd_pow hp_dvd_sq

/-- Over a prime field `𝔽_p` with `p ≥ 5`, supersingularity is equivalent to `t = 0`
(equivalently `#W(𝔽_p) = p + 1`, Definition 2 / Table 1, `paper.md:52,76`). -/
theorem isSupersingular_zmod_iff_frobeniusTrace_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    W.IsSupersingular p ↔ W.frobeniusTrace = 0 := by
  have : ExpChar (ZMod p) p :=
    (expChar_prime_iff (R := ZMod p) (Fact.out : p.Prime)).mpr inferInstance
  exact WeierstrassCurve.isSupersingular_iff_frobeniusTrace_eq_zero p W (Nat.card_zmod p) hp5

end Supersingular

/-! ### Section 2.2, Definition 3: Embedding Degree -/

section EmbeddingDegree

/-- Definition 3 (`paper.md:56`): `k` is the embedding degree of a subgroup of order `n` over
`𝔽_q` if `k` is the smallest positive integer such that `n ∣ q^k - 1`. -/
def IsEmbeddingDegree (q n k : ℕ) : Prop :=
  0 < k ∧ n ∣ q ^ k - 1 ∧ ∀ j : ℕ, 0 < j → n ∣ q ^ j - 1 → k ≤ j

/-- Characterization of `IsEmbeddingDegree`. -/
theorem isEmbeddingDegree_iff (q n k : ℕ) :
    IsEmbeddingDegree q n k ↔ 0 < k ∧ n ∣ q ^ k - 1 ∧ ∀ j : ℕ, 0 < j → n ∣ q ^ j - 1 → k ≤ j :=
  Iff.rfl

/-- Canonical embedding degree function: `orderOf (q : ZMod n)` for `n ≥ 2` and `1` for `n = 1`
(returning `0` when `n = 0` or `¬ Nat.Coprime n q`). -/
noncomputable def embeddingDegree (q n : ℕ) : ℕ :=
  if n = 1 then 1 else orderOf (q : ZMod n)

/-- For `n ≥ 1`, `n ∣ q^k - 1` (with `q ≥ 1`) is equivalent to `(q : ZMod n)^k = 1`. -/
private theorem dvd_pow_sub_one_iff_zmod {q n k : ℕ} (hq : 1 ≤ q) :
    n ∣ q ^ k - 1 ↔ ((q : ZMod n) ^ k = 1) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq), Nat.cast_pow, Nat.cast_one,
    sub_eq_zero]

/-- Existence and uniqueness of the embedding degree when `0 < n`, `1 ≤ q`, and `Nat.Coprime n q`
(Definition 3, `paper.md:56`). -/
theorem isEmbeddingDegree_embeddingDegree {q n : ℕ} (hq : 1 ≤ q) (hn : 0 < n)
    (hcop : Nat.Coprime n q) :
    IsEmbeddingDegree q n (embeddingDegree q n) := by
  by_cases hn1 : n = 1
  · subst hn1
    simp only [embeddingDegree, ↓reduceIte, IsEmbeddingDegree]
    exact ⟨Nat.one_pos, one_dvd _, fun j hj _ => hj⟩
  · have : NeZero n := ⟨hn.ne'⟩
    have hunit : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop.symm
    obtain ⟨u, hu⟩ := hunit
    have hfin_u : IsOfFinOrder u := isOfFinOrder_of_finite u
    have hpos : 0 < orderOf (q : ZMod n) := by
      rw [← hu, orderOf_units]
      exact hfin_u.orderOf_pos
    simp only [embeddingDegree, hn1, ↓reduceIte, IsEmbeddingDegree]
    refine ⟨hpos, ?_, ?_⟩
    · rw [dvd_pow_sub_one_iff_zmod hq]
      exact pow_orderOf_eq_one _
    · intro j hj hdvd
      rw [dvd_pow_sub_one_iff_zmod hq] at hdvd
      have hd : orderOf (q : ZMod n) ∣ j := orderOf_dvd_of_pow_eq_one hdvd
      exact Nat.le_of_dvd hj hd

/-- Uniqueness of the embedding degree. -/
theorem isEmbeddingDegree_unique {q n k₁ k₂ : ℕ}
    (h₁ : IsEmbeddingDegree q n k₁) (h₂ : IsEmbeddingDegree q n k₂) :
    k₁ = k₂ :=
  le_antisymm (h₁.2.2 k₂ h₂.1 h₂.2.1) (h₂.2.2 k₁ h₁.1 h₁.2.1)

/-- Divisibility characterization of the embedding degree: `n ∣ q^m - 1 ↔ embeddingDegree q n ∣ m`
(for `1 ≤ q`). -/
theorem dvd_pow_sub_one_iff_embeddingDegree_dvd {q n m : ℕ} (hq : 1 ≤ q) :
    n ∣ q ^ m - 1 ↔ embeddingDegree q n ∣ m := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [embeddingDegree]
  · simp only [embeddingDegree, hn1, ↓reduceIte]
    rw [dvd_pow_sub_one_iff_zmod hq, orderOf_dvd_iff_pow_eq_one]

end EmbeddingDegree

/-! ### Section 2.2, Definition 4: Prime Field Anomalous Curves -/

section Anomalous

/-- Definition 4 (`paper.md:60`): an elliptic curve `W` over a prime field `𝔽_p` is prime field
anomalous if `#W(𝔽_p) = p`. -/
def IsPrimeFieldAnomalous {p : ℕ} (W : WeierstrassCurve (ZMod p)) : Prop :=
  Nat.card W.toAffine.Point = p

/-- Equivalence stated in Definition 4 (`paper.md:60`): a prime-field elliptic curve is anomalous
if and only if its Frobenius trace equals `1`. -/
theorem isPrimeFieldAnomalous_iff_frobeniusTrace_eq_one {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    IsPrimeFieldAnomalous W ↔ W.frobeniusTrace = 1 := by
  rw [IsPrimeFieldAnomalous, WeierstrassCurve.frobeniusTrace_eq_card_point, Nat.card_zmod]
  constructor
  · intro h; omega
  · intro h; omega

/-- Every prime-field anomalous elliptic curve is ordinary (non-supersingular). -/
theorem isOrdinary_of_isPrimeFieldAnomalous {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (h : IsPrimeFieldAnomalous W) :
    W.IsOrdinary p := by
  rw [← WeierstrassCurve.not_isSupersingular, isSupersingular_iff_dvd_frobeniusTrace]
  rw [isPrimeFieldAnomalous_iff_frobeniusTrace_eq_one] at h
  rw [h]
  intro hdvd
  have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
  exact (Fact.out : p.Prime).not_dvd_one hp1

end Anomalous

/-! ### Section 4: Cryptographic Curve Selection Conditions C1, C2, C3 -/

section SelectionCriteria

/-- Condition C1 (`paper.md:142`): `n` is a prime dividing `#W(F)` with `n > 2^L` and `L ≥ 160`. -/
def SatisfiesC1 {F : Type*} [Field F] (W : WeierstrassCurve F) (n L : ℕ) : Prop :=
  160 ≤ L ∧ n.Prime ∧ n ∣ Nat.card W.toAffine.Point ∧ 2 ^ L < n

/-- Characterization of `SatisfiesC1`. -/
theorem satisfiesC1_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (n L : ℕ) :
    SatisfiesC1 W n L ↔ 160 ≤ L ∧ n.Prime ∧ n ∣ Nat.card W.toAffine.Point ∧ 2 ^ L < n :=
  Iff.rfl

/-- Condition C2 (`paper.md:144`): `L ≤ ⌊log₂ q⌋` (equivalently `2^L ≤ q`) and the curve is
non-anomalous (`#W(F) ≠ q`). -/
def SatisfiesC2 {F : Type*} [Field F] (W : WeierstrassCurve F) (L : ℕ) : Prop :=
  L ≤ Nat.log 2 (Nat.card F) ∧ Nat.card W.toAffine.Point ≠ Nat.card F

/-- Characterization of `SatisfiesC2`. -/
theorem satisfiesC2_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (L : ℕ) :
    SatisfiesC2 W L ↔ L ≤ Nat.log 2 (Nat.card F) ∧ Nat.card W.toAffine.Point ≠ Nat.card F :=
  Iff.rfl

/-- Condition C3 (`paper.md:146`): `n > 4 √q` for a prime `n` dividing `#W(F)`. -/
def SatisfiesC3 {F : Type*} [Field F] (W : WeierstrassCurve F) (n : ℕ) : Prop :=
  n.Prime ∧ n ∣ Nat.card W.toAffine.Point ∧ 4 * Real.sqrt (Nat.card F) < (n : ℝ)

/-- Characterization of `SatisfiesC3`. -/
theorem satisfiesC3_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (n : ℕ) :
    SatisfiesC3 W n ↔ n.Prime ∧ n ∣ Nat.card W.toAffine.Point ∧ 4 * Real.sqrt (Nat.card F) < n :=
  Iff.rfl

/-- In Condition C2 (`paper.md:144`), `L ≤ ⌊log₂ q⌋` implies `2^L ≤ q` whenever `q > 0`. -/
theorem two_pow_le_card_of_satisfiesC2 {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} {L : ℕ} (h : SatisfiesC2 W L) :
    2 ^ L ≤ Nat.card F :=
  Nat.pow_le_of_le_log Nat.card_pos.ne' h.1

end SelectionCriteria

end Papers.arxiv_2208_01634
