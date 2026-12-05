module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Roth's Theorem implies a Weakened Version of the ABC Conjecture
   for Special Cases", arXiv:2208.14354 (v1), https://arxiv.org/abs/2208.14354. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.AbcConjecture
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Definitions for Weakened ABC Conjectures and Root Resulting Equations

Definitions from Sections 2 and 3 of Sibbertsen, Müller, Lampert, and Taktikos
(`arXiv:2208.14354v1`), formulated on canonical `Mathlib` and `TauCeti` carriers
(`UniqueFactorizationMonoid.radical`, `TauCeti.AbcConjecture`, `Real.convergent`, and
`GenContFract.IntFractPair.stream`).

## Main declarations

* `Papers.arxiv_2208_14354.rad`: radical of a natural number via
  `UniqueFactorizationMonoid.radical`.
* `Papers.arxiv_2208_14354.AbcConjectureStrict`: strict-inequality positive-integer ABC
  statement.
* `Papers.arxiv_2208_14354.WEABCAt`, `Papers.arxiv_2208_14354.WEABC`,
  `Papers.arxiv_2208_14354.WNEABC`: effective and non-effective weakened ABC predicates.
* `Papers.arxiv_2208_14354.firstQuality`, `Papers.arxiv_2208_14354.IsAbcHit`: ABC hit quality.
* `Papers.arxiv_2208_14354.convNum`, `Papers.arxiv_2208_14354.convDen`,
  `Papers.arxiv_2208_14354.partQuot`, `Papers.arxiv_2208_14354.completeQuot`: convergent
  numerators, denominators, partial quotients, and complete quotients of a real number.
* `Papers.arxiv_2208_14354.rootVal`, `Papers.arxiv_2208_14354.discriminantTerm`,
  `Papers.arxiv_2208_14354.resultingTriple`, `Papers.arxiv_2208_14354.resultingBaseProd`,
  `Papers.arxiv_2208_14354.resultingSum`, `Papers.arxiv_2208_14354.secondQuality`,
  `Papers.arxiv_2208_14354.IsSecondQualityAbcHit`,
  `Papers.arxiv_2208_14354.WNEABCForRootAt`, `Papers.arxiv_2208_14354.WNEABCForRoot`,
  `Papers.arxiv_2208_14354.thirdQualitySqrtTwo`: resulting equations and qualities for
  `k ^ (1 / s)`.

## Source correspondence

* `main.tex:165-166`: Definition of `rad(a)`.
* `main.tex:168-173`: Definition of the ABC Conjecture (`AbcConjectureStrict`).
* `main.tex:180-183`: Definition of WEABC (`WEABCAt`, `WEABC`).
* `main.tex:205-208`: Definition of WNEABC (`WNEABC`).
* `main.tex:227-228`: Definition of ABC hit and first quality (`IsAbcHit`, `firstQuality`).
* `main.tex:237-242`: Resulting equations (`discriminantTerm`,
  `resultingTriple`).
* `main.tex:261-264`: Second quality (`secondQuality`).
* `main.tex:273-275`: WNEABC for resulting equations (`WNEABCForRoot`).
* `main.tex:318-322`: Third quality for `√2` (`thirdQualitySqrtTwo`).
-/

public section

namespace Papers.arxiv_2208_14354

open GenContFract

/-- Radical `rad(a)` of a natural number: the product of its distinct prime factors. -/
noncomputable def rad (a : ℕ) : ℕ := UniqueFactorizationMonoid.radical a

theorem rad_def (a : ℕ) : rad a = UniqueFactorizationMonoid.radical a := by rfl

theorem rad_eq_prod_primeFactors (a : ℕ) : rad a = ∏ p ∈ a.primeFactors, p := by
  rw [rad_def, Nat.radical_eq_prod_primeFactors]

@[simp]
theorem rad_pos (a : ℕ) : 0 < rad a := by
  rw [rad_def]
  exact Nat.radical_pos a

/-- Positive-integer strict-inequality formulation of the ABC Conjecture (`main.tex:168-173`). -/
def AbcConjectureStrict : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * ((rad (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

theorem abcConjectureStrict_def : AbcConjectureStrict =
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * ((rad (a * b * c) : ℕ) : ℝ) ^ (1 + ε)) := by rfl

@[simp]
theorem abcConjectureStrict_iff : AbcConjectureStrict ↔
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * ((rad (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by rfl

/-- Parameterized weakened ABC inequality at exponent `1 + ε` with constant `K`
(`main.tex:180-183`). -/
def WEABCAt (ε K : ℝ) : Prop :=
  ∀ a b c m n k : ℕ, 0 < a → 0 < b → 0 < c → 0 < m → 0 < n → 0 < k →
    a.Coprime b ∧ b.Coprime c ∧ a.Coprime c → a ^ m + b ^ n = c ^ k →
      ((c ^ k : ℕ) : ℝ) < K * ((a * b * c : ℕ) : ℝ) ^ (1 + ε)

theorem weabcAt_def (ε K : ℝ) : WEABCAt ε K =
    (∀ a b c m n k : ℕ, 0 < a → 0 < b → 0 < c → 0 < m → 0 < n → 0 < k →
      a.Coprime b ∧ b.Coprime c ∧ a.Coprime c → a ^ m + b ^ n = c ^ k →
        ((c ^ k : ℕ) : ℝ) < K * ((a * b * c : ℕ) : ℝ) ^ (1 + ε)) := by rfl

@[simp]
theorem weabcAt_iff (ε K : ℝ) : WEABCAt ε K ↔
    ∀ a b c m n k : ℕ, 0 < a → 0 < b → 0 < c → 0 < m → 0 < n → 0 < k →
      a.Coprime b ∧ b.Coprime c ∧ a.Coprime c → a ^ m + b ^ n = c ^ k →
        ((c ^ k : ℕ) : ℝ) < K * ((a * b * c : ℕ) : ℝ) ^ (1 + ε) := by rfl

/-- Weakened effective ABC version for a fixed `ε` (`main.tex:180-183`). -/
def WEABC (ε : ℝ) : Prop := ∃ K : ℝ, WEABCAt ε K

theorem weabc_def (ε : ℝ) : WEABC ε = ∃ K : ℝ, WEABCAt ε K := by rfl

@[simp]
theorem weabc_iff (ε : ℝ) : WEABC ε ↔ ∃ K : ℝ, WEABCAt ε K := by rfl

/-- Weakened non-effective ABC Conjecture (WNEABC) (`main.tex:205-208`). -/
def WNEABC : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, WEABCAt ε K

theorem wneabc_def : WNEABC = ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, WEABCAt ε K := by rfl

@[simp]
theorem wneabc_iff : WNEABC ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, WEABCAt ε K := by rfl

/-- First quality `ln(c) / ln(rad(abc))` of an ABC triple `(a, b, c)` (`main.tex:227-228`). -/
noncomputable def firstQuality (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log ((rad (a * b * c) : ℕ) : ℝ)

theorem firstQuality_def (a b c : ℕ) :
    firstQuality a b c = Real.log (c : ℝ) / Real.log ((rad (a * b * c) : ℕ) : ℝ) := by rfl

/-- Predicate asserting `(a, b, c)` is a coprime positive ABC hit with `rad(abc) < c`
(`main.tex:227-228`). -/
def IsAbcHit (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ rad (a * b * c) < c

theorem isAbcHit_def (a b c : ℕ) : IsAbcHit a b c =
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ rad (a * b * c) < c) := by rfl

@[simp]
theorem isAbcHit_iff (a b c : ℕ) : IsAbcHit a b c ↔
    0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ rad (a * b * c) < c := by rfl

/-- Numerator `pₙ` of the `n`-th regular continued fraction convergent of `ξ`. -/
noncomputable def convNum (ξ : ℝ) (n : ℕ) : ℤ := (ξ.convergent n).num

theorem convNum_def (ξ : ℝ) (n : ℕ) : convNum ξ n = (ξ.convergent n).num := by rfl

/-- Denominator `qₙ` of the `n`-th regular continued fraction convergent of `ξ`. -/
noncomputable def convDen (ξ : ℝ) (n : ℕ) : ℕ := (ξ.convergent n).den

theorem convDen_def (ξ : ℝ) (n : ℕ) : convDen ξ n = (ξ.convergent n).den := by rfl

@[simp]
theorem convDen_pos (ξ : ℝ) (n : ℕ) : 0 < convDen ξ n := by
  rw [convDen_def]
  exact (ξ.convergent n).pos

theorem convNum_coprime_convDen (ξ : ℝ) (n : ℕ) :
    Nat.Coprime (convNum ξ n).natAbs (convDen ξ n) := by
  rw [convNum_def, convDen_def]
  exact (ξ.convergent n).reduced

/-- `n`-th partial quotient `bₙ` of the regular continued fraction of `ξ` (`b₀ = ⌊ξ⌋`,
`b_{n+1} = ⌊α_{n+1}⌋`). -/
noncomputable def partQuot (ξ : ℝ) (n : ℕ) : ℕ :=
  ((IntFractPair.stream ξ n).map fun p ↦ p.b.toNat).getD 0

theorem partQuot_def (ξ : ℝ) (n : ℕ) :
    partQuot ξ n = ((IntFractPair.stream ξ n).map fun p ↦ p.b.toNat).getD 0 := by rfl

/-- Complete quotient `αₙ` of the continued fraction of `ξ` (`α₀ = ξ`, `α_{n+1} = frₙ⁻¹`). -/
noncomputable def completeQuot (ξ : ℝ) : ℕ → ℝ
  | 0 => ξ
  | n + 1 => ((IntFractPair.stream ξ n).map fun p ↦ p.fr⁻¹).getD 0

@[simp]
theorem completeQuot_zero (ξ : ℝ) : completeQuot ξ 0 = ξ := by rfl

@[simp]
theorem completeQuot_succ (ξ : ℝ) (n : ℕ) :
    completeQuot ξ (n + 1) = ((IntFractPair.stream ξ n).map fun p ↦ p.fr⁻¹).getD 0 := by rfl

/-- The real `s`-th root `k ^ (1 / s)` for natural numbers `s` and `k`. -/
noncomputable def rootVal (s k : ℕ) : ℝ := (k : ℝ) ^ (1 / (s : ℝ))

theorem rootVal_def (s k : ℕ) : rootVal s k = (k : ℝ) ^ (1 / (s : ℝ)) := by rfl

/-- The signed discrepancy `dₙ = k qₙ^s - pₙ^s` of the `n`-th convergent to `k ^ (1 / s)`
(`main.tex:238`). -/
noncomputable def discriminantTerm (s k n : ℕ) : ℤ :=
  (k : ℤ) * (convDen (rootVal s k) n : ℤ) ^ s - (convNum (rootVal s k) n) ^ s

theorem discriminantTerm_def (s k n : ℕ) :
    discriminantTerm s k n =
      (k : ℤ) * (convDen (rootVal s k) n : ℤ) ^ s -
        (convNum (rootVal s k) n) ^ s := by rfl

/-- The resulting equation `(a, b, c)` with `a + b = c` attached to the `n`-th convergent of
`k ^ (1 / s)` (`main.tex:237-242`, ). -/
noncomputable def resultingTriple (s k n : ℕ) : ℤ × ℤ × ℤ :=
  let p := convNum (rootVal s k) n
  let q : ℤ := convDen (rootVal s k) n
  let d := discriminantTerm s k n
  if 0 < d then (d, p ^ s, (k : ℤ) * q ^ s)
  else (-d, (k : ℤ) * q ^ s, p ^ s)

theorem resultingTriple_def (s k n : ℕ) :
    resultingTriple s k n =
      if 0 < discriminantTerm s k n then
        (discriminantTerm s k n, (convNum (rootVal s k) n) ^ s,
          (k : ℤ) * (convDen (rootVal s k) n : ℤ) ^ s)
      else
        (-discriminantTerm s k n, (k : ℤ) * (convDen (rootVal s k) n : ℤ) ^ s,
          (convNum (rootVal s k) n) ^ s) := by rfl

theorem resultingTriple_add_eq (s k n : ℕ) :
    (resultingTriple s k n).1 + (resultingTriple s k n).2.1 =
      (resultingTriple s k n).2.2 := by
  rw [resultingTriple_def, discriminantTerm_def]
  split_ifs <;> ring

/-- The base product `|dₙ| qₙ k pₙ` appearing in the 2nd quality (`main.tex:262-263`). -/
noncomputable def resultingBaseProd (s k n : ℕ) : ℕ :=
  (discriminantTerm s k n).natAbs * convDen (rootVal s k) n * k *
    (convNum (rootVal s k) n).natAbs

theorem resultingBaseProd_def (s k n : ℕ) :
    resultingBaseProd s k n =
      (discriminantTerm s k n).natAbs * convDen (rootVal s k) n * k *
        (convNum (rootVal s k) n).natAbs := by rfl

/-- The largest term (`k qₙ^s` if `dₙ > 0`, `|pₙ|^s` otherwise) of the resulting equation
(`main.tex:262-263`). -/
noncomputable def resultingSum (s k n : ℕ) : ℕ :=
  if 0 < discriminantTerm s k n then k * convDen (rootVal s k) n ^ s
  else (convNum (rootVal s k) n).natAbs ^ s

theorem resultingSum_def (s k n : ℕ) :
    resultingSum s k n =
      if 0 < discriminantTerm s k n then k * convDen (rootVal s k) n ^ s
      else (convNum (rootVal s k) n).natAbs ^ s := by rfl

/-- Second quality of the `n`-th resulting equation of `k ^ (1 / s)` (`main.tex:261-264`). -/
noncomputable def secondQuality (s k n : ℕ) : ℝ :=
  Real.log (resultingSum s k n : ℝ) / Real.log (resultingBaseProd s k n : ℝ)

theorem secondQuality_def (s k n : ℕ) :
    secondQuality s k n =
      Real.log (resultingSum s k n : ℝ) /
        Real.log (resultingBaseProd s k n : ℝ) := by rfl

/-- An ABC hit with respect to the second quality (`main.tex:267, 341`). -/
def IsSecondQualityAbcHit (s k n : ℕ) : Prop := 1 < secondQuality s k n

theorem isSecondQualityAbcHit_def (s k n : ℕ) :
    IsSecondQualityAbcHit s k n = (1 < secondQuality s k n) := by rfl

@[simp]
theorem isSecondQualityAbcHit_iff (s k n : ℕ) :
    IsSecondQualityAbcHit s k n ↔ 1 < secondQuality s k n := by rfl

/-- Parameterized weakened ABC inequality for all resulting equations of `k ^ (1 / s)`
at exponent `1 + ε` and constant `K`. -/
def WNEABCForRootAt (s k : ℕ) (ε K : ℝ) : Prop :=
  ∀ n : ℕ, (resultingSum s k n : ℝ) < K * (resultingBaseProd s k n : ℝ) ^ (1 + ε)

theorem wneabcForRootAt_def (s k : ℕ) (ε K : ℝ) : WNEABCForRootAt s k ε K =
    (∀ n : ℕ,
      (resultingSum s k n : ℝ) < K * (resultingBaseProd s k n : ℝ) ^ (1 + ε)) := by rfl

@[simp]
theorem wneabcForRootAt_iff (s k : ℕ) (ε K : ℝ) : WNEABCForRootAt s k ε K ↔
    ∀ n : ℕ, (resultingSum s k n : ℝ) < K * (resultingBaseProd s k n : ℝ) ^ (1 + ε) := by
  rfl

/-- The WNEABC statement for all resulting equations of `k ^ (1 / s)` (`main.tex:273-275`). -/
def WNEABCForRoot (s k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ WNEABCForRootAt s k ε K

theorem wneabcForRoot_def (s k : ℕ) : WNEABCForRoot s k =
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ WNEABCForRootAt s k ε K) := by rfl

@[simp]
theorem wneabcForRoot_iff (s k : ℕ) : WNEABCForRoot s k ↔
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ WNEABCForRootAt s k ε K := by rfl

/-- Third quality `ln(pₙ²) / ln(pₙ qₙ)` for odd convergents of `√2` (`main.tex:318-322`). -/
noncomputable def thirdQualitySqrtTwo (n : ℕ) : ℝ :=
  Real.log ((convNum (rootVal 2 2) n : ℝ) ^ 2) /
    Real.log ((convNum (rootVal 2 2) n : ℝ) * (convDen (rootVal 2 2) n : ℝ))

theorem thirdQualitySqrtTwo_def (n : ℕ) :
    thirdQualitySqrtTwo n =
      Real.log ((convNum (rootVal 2 2) n : ℝ) ^ 2) /
        Real.log ((convNum (rootVal 2 2) n : ℝ) * (convDen (rootVal 2 2) n : ℝ)) := by rfl

end Papers.arxiv_2208_14354

end
