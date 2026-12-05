module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Rational twisted series",
   arXiv:2202.11131, https://arxiv.org/abs/2202.11131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import PaperLib.RingTheory.PowerSeries.SkewFormal
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Foundations for Twisted Polynomials, Twisted Series, Rationality, and the Shift Operator

This module sets up the canonical carriers and foundational bridges for Masood Aryapoor's
*"Rational twisted series"* (`arXiv:2202.11131`):

  - `SkewPoly K σ` (`K[T; σ]`) via `TauCeti.OreExtension σ.toIntAlgHom 0`, inheriting `IsDomain`,
  `IsPrincipalIdealRing`, `IsLeftOreDomain`, and its Goldie division ring of fractions
  `SkewFrac K σ` (`K(T; σ)`).
- `SkewSeries K σ` (`K[[T; σ]]`) via `Ring.SkewFormalPowerSeries K σ`, shown to be a domain and a
  left Ore domain for any field `K` and arbitrary endomorphism `σ : K →+* K`.
- The coefficientwise geometric series inversion formula `(1 - g)⁻¹ = ∑ i, g ^ i` when
  `g.coeff 0 = 0`, the injective embedding `polyToSeries : SkewPoly K σ →+* SkewSeries K σ`, and
  the Goldie fraction embedding
  `fracToSeriesFrac : SkewFrac K σ →+* GoldieQuotient (SkewSeries K σ)`.
- The rationality predicate `IsRational f` (`∃ P Q, P ≠ 0 ∧ polyToSeries P * f = polyToSeries Q`),
  equivalence with membership in the range of `fracToSeriesFrac`, and closure under ring
  operations and inversion.
- Scoped left and right (`Kᵐᵒᵖ`) vector space structures on `SkewSeries K σ`, the shift operator
  `shift`, and all properties of `shift`.

## Main declarations

- `Papers.arxiv_2202_11131.SkewPoly`, `Papers.arxiv_2202_11131.SkewFrac`,
  `Papers.arxiv_2202_11131.SkewSeries`: canonical carriers for `K[T; σ]`, `K(T; σ)`, and
  `K[[T; σ]]`.
- `Papers.arxiv_2202_11131.instIsDomainSkewSeries`,
  `Papers.arxiv_2202_11131.instIsLeftOreDomainSkewSeries`: domain and left Ore domain structures
  on `SkewSeries K σ` for any field endomorphism `σ : K →+* K`.
- `Papers.arxiv_2202_11131.coeff_inv_one_sub`: geometric series formula `(1 - g)⁻¹ = ∑ i, g ^ i`
  for `g.coeff 0 = 0`.
- `Papers.arxiv_2202_11131.polyToSeries`, `Papers.arxiv_2202_11131.fracToSeriesFrac`:
  canonical injective ring embeddings into `SkewSeries K σ` and `GoldieQuotient (SkewSeries K σ)`.
- `Papers.arxiv_2202_11131.IsRational`,
  `Papers.arxiv_2202_11131.isRational_iff_mem_range_fracToSeriesFrac`: rationality predicate and
  subring/inversion closure.
- `Papers.arxiv_2202_11131.shift`, `Papers.arxiv_2202_11131.shift_add`,
  `Papers.arxiv_2202_11131.shift_C_mul`, `Papers.arxiv_2202_11131.shift_mul_C`,
  `Papers.arxiv_2202_11131.coeff_zero_iterate_shift`: shift operator and its basic properties.

## Source correspondence

- `RationalTwistedSeries_arxiv.tex` (`arXiv:2202.11131v1`):
  - Section 2.1–2.3: `SkewPoly`, `SkewFrac`, `SkewSeries`, `coeff_inv_one_sub`,
    `polyToSeries`, `fracToSeriesFrac`.
  - Section 2.4: `IsRational`, `isRational_iff_mem_range_fracToSeriesFrac`.
  - Section 3 (Lemma 3.1): `shift`, `shift_add`, `shift_C_mul`,
    `shift_mul_C`, `coeff_zero_iterate_shift`.
-/

public section

namespace Papers.arxiv_2202_11131

open MulOpposite
open scoped nonZeroDivisors

section Carriers

/-- The twisted polynomial ring `K[T; σ]` with zero derivation, realized via
`TauCeti.OreExtension`. -/
abbrev SkewPoly (K : Type*) [Ring K] (σ : K →+* K) : Type _ :=
  TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)

/-- The twisted formal power series ring `K[[T; σ]]`, realized via
`Ring.SkewFormalPowerSeries`. -/
abbrev SkewSeries (K : Type*) [Semiring K] (σ : K →+* K) : Type _ :=
  Ring.SkewFormalPowerSeries K σ

section
variable {K : Type*} [Field K] {σ : K →+* K}

/-- Scoped left `OreSet` on regular elements `(SkewPoly K σ)⁰` over a field `K`. -/
noncomputable scoped instance instOreSetSkewPoly : OreLocalization.OreSet (SkewPoly K σ)⁰ :=
  @oreSetOfIsNoetherianDomain (SkewPoly K σ) _ _ PrincipalIdealRing.isNoetherianRing

end

/-- The skew field of left fractions `K(T; σ)` of `K[T; σ]`. -/
abbrev SkewFrac (K : Type*) [Field K] (σ : K →+* K) : Type _ :=
  GoldieQuotient (SkewPoly K σ)

end Carriers

section SeriesAPI

variable {K : Type*} [Semiring K] {σ : K →+* K}

/-- Coefficient of a finite sum in `SkewSeries K σ`. -/
@[simp, grind =]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewSeries K σ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coefficient of left multiplication by `X` at degree `0`. -/
@[grind =]
theorem coeff_X_mul_zero (f : SkewSeries K σ) :
    ((Ring.SkewFormalPowerSeries.X : SkewSeries K σ) * f).coeff 0 = 0 := by
  simp

/-- Coefficient of left multiplication by `X` at degree `n + 1`. -/
@[grind =]
theorem coeff_X_mul_succ (f : SkewSeries K σ) (n : ℕ) :
    ((Ring.SkewFormalPowerSeries.X : SkewSeries K σ) * f).coeff (n + 1) = σ (f.coeff n) := by
  rw [← pow_one (Ring.SkewFormalPowerSeries.X : SkewSeries K σ),
    Ring.SkewFormalPowerSeries.coeff_X_pow_mul]
  simp

/-- Coefficient of right multiplication by `X` at degree `0`. -/
@[grind =]
theorem coeff_mul_X_zero (f : SkewSeries K σ) :
    (f * (Ring.SkewFormalPowerSeries.X : SkewSeries K σ)).coeff 0 = 0 := by
  simp

/-- Coefficient of right multiplication by `X` at degree `n + 1`. -/
@[grind =]
theorem coeff_mul_X_succ (f : SkewSeries K σ) (n : ℕ) :
    (f * (Ring.SkewFormalPowerSeries.X : SkewSeries K σ)).coeff (n + 1) = f.coeff n := by
  rw [← pow_one (Ring.SkewFormalPowerSeries.X : SkewSeries K σ),
    Ring.SkewFormalPowerSeries.coeff_mul_X_pow]
  simp

/-- Coefficient of `C a * f`. -/
@[grind =]
theorem coeff_C_mul' (a : K) (f : SkewSeries K σ) (n : ℕ) :
    (Ring.SkewFormalPowerSeries.C a * f).coeff n = a * f.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_C_mul a f n

/-- Coefficient of `f * C a`. -/
@[grind =]
theorem coeff_mul_C' (f : SkewSeries K σ) (a : K) (n : ℕ) :
    (f * Ring.SkewFormalPowerSeries.C a).coeff n = f.coeff n * (σ^[n]) a :=
  Ring.SkewFormalPowerSeries.coeff_mul_C f a n

/-- Coefficient of `f * X ^ m`. -/
@[grind =]
theorem coeff_mul_X_pow' (f : SkewSeries K σ) (m n : ℕ) :
    (f * (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) ^ m).coeff n =
      if m ≤ n then f.coeff (n - m) else 0 :=
  Ring.SkewFormalPowerSeries.coeff_mul_X_pow f m n

/-- Coefficient of `X ^ m * f`. -/
@[grind =]
theorem coeff_X_pow_mul' (f : SkewSeries K σ) (m n : ℕ) :
    ((Ring.SkewFormalPowerSeries.X : SkewSeries K σ) ^ m * f).coeff n =
      if m ≤ n then (σ^[m]) (f.coeff (n - m)) else 0 :=
  Ring.SkewFormalPowerSeries.coeff_X_pow_mul f m n

/-- Coefficientwise application of `σ ^ k` as a ring endomorphism of `SkewSeries K σ`. -/
noncomputable def seriesMapPow (σ : K →+* K) (k : ℕ) : SkewSeries K σ →+* SkewSeries K σ :=
  Ring.SkewFormalPowerSeries.mapRingHom (σ ^ k) fun r ↦ by
    change (σ^[k]) (σ r) = σ ((σ^[k]) r)
    rw [← Function.iterate_succ_apply' σ k r, Function.iterate_succ_apply σ k r]

/-- Unfolding formula for `seriesMapPow`. -/
theorem seriesMapPow_def (σ : K →+* K) (k : ℕ) (f : SkewSeries K σ) :
    seriesMapPow σ k f = Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ (σ^[k]) (f.coeff n)) := by
  rfl

@[simp, grind =]
theorem coeff_seriesMapPow (σ : K →+* K) (k : ℕ) (f : SkewSeries K σ) (n : ℕ) :
    (seriesMapPow σ k f).coeff n = (σ^[k]) (f.coeff n) := by
  rfl

/-- Commutation of `X ^ k` past an arbitrary twisted series `f`. -/
theorem X_pow_mul_series (k : ℕ) (f : SkewSeries K σ) :
    (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) ^ k * f =
      seriesMapPow σ k f * Ring.SkewFormalPowerSeries.X ^ k := by
  ext n
  rw [coeff_X_pow_mul', coeff_mul_X_pow', coeff_seriesMapPow]

end SeriesAPI

section SeriesRing

variable {K : Type*} [Ring K] {σ : K →+* K}

/-- Negation commutes with finite coefficient sums and powers in `SkewSeries K σ`. -/
theorem coeff_pow_eq_zero_of_lt {g : SkewSeries K σ} (hg : g.coeff 0 = 0) :
    ∀ (i k : ℕ), k < i → (g ^ i).coeff k = 0 := by
  intro i
  induction i with
  | zero =>
    intro k hk
    exact (Nat.not_lt_zero k hk).elim
  | succ i ih =>
    intro k hk
    rw [pow_succ, Ring.SkewFormalPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    simp only [Finset.mem_antidiagonal] at hij
    by_cases hij1 : ij.1 < i
    · rw [ih ij.1 hij1, zero_mul]
    · have hij2 : ij.2 = 0 := by omega
      rw [hij2, hg, iterate_map_zero, mul_zero]

/-- Explicit two-sided inverse series `(1 - g)⁻¹` when `g.coeff 0 = 0`: its `n`-th coefficient
equals `∑ i ∈ Finset.range (n + 1), (g ^ i).coeff n` (`Section 2.3`). -/
theorem coeff_inv_one_sub {g : SkewSeries K σ} (hg : g.coeff 0 = 0)
    {u : (SkewSeries K σ)ˣ} (hu : (u : SkewSeries K σ) = 1 - g) (n : ℕ) :
    ((↑u⁻¹ : SkewSeries K σ)).coeff n = ∑ i ∈ Finset.range (n + 1), (g ^ i).coeff n := by
  let S : SkewSeries K σ :=
    Ring.SkewFormalPowerSeries.ofSeq (fun m ↦ ∑ i ∈ Finset.range (m + 1), (g ^ i).coeff m)
  have hmul : (1 - g) * S = 1 := by
    ext m
    let Sm : SkewSeries K σ := ∑ i ∈ Finset.range (m + 1), g ^ i
    have hS_agree : ∀ j ≤ m, S.coeff j = Sm.coeff j := by
      intro j hj
      simp only [S, Ring.SkewFormalPowerSeries.coeff_ofSeq, Sm, coeff_sum]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) fun i hi hnot ↦ ?_
      simp only [Finset.mem_range] at hi hnot
      exact coeff_pow_eq_zero_of_lt hg i j (by omega)
    have hprod_eq : ((1 - g) * S).coeff m = ((1 - g) * Sm).coeff m := by
      rw [Ring.SkewFormalPowerSeries.coeff_mul, Ring.SkewFormalPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      simp only [Finset.mem_antidiagonal] at hij
      rw [hS_agree ij.2 (by omega)]
    have htele : (1 - g) * Sm = 1 - g ^ (m + 1) := by
      dsimp [Sm]
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift :
          ∑ i ∈ Finset.range (m + 1), g * g ^ i = ∑ i ∈ Finset.range (m + 1), g ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ (pow_succ' g i).symm
      rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i ↦ g ^ i) (m + 1),
        pow_zero]
    rw [hprod_eq, htele, Ring.SkewFormalPowerSeries.coeff_sub,
      coeff_pow_eq_zero_of_lt hg (m + 1) m (Nat.lt_succ_self m), sub_zero]
  have hSu : S = (↑u⁻¹ : SkewSeries K σ) := by
    calc
      S = 1 * S := (one_mul S).symm
      _ = (↑u⁻¹ * (u : SkewSeries K σ)) * S := by rw [Units.inv_mul]
      _ = ↑u⁻¹ * ((1 - g) * S) := by rw [mul_assoc, hu]
      _ = ↑u⁻¹ := by rw [hmul, mul_one]
  simpa [S] using congrArg (fun f : SkewSeries K σ ↦ f.coeff n) hSu.symm

end SeriesRing

section SeriesDomainOre

variable {K : Type*} [Field K] {σ : K →+* K}

private lemma exists_min_coeff_ne_zero {f : SkewSeries K σ} (hf : f ≠ 0) :
    ∃ m : ℕ, f.coeff m ≠ 0 ∧ ∀ k < m, f.coeff k = 0 := by
  classical
  have hex : ∃ m : ℕ, f.coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (Ring.SkewFormalPowerSeries.ext (funext fun m ↦ by simpa using hall m))
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ ?_⟩
  exact not_not.mp (Nat.find_min hex hk)

/-- Over any field `K` and any endomorphism `σ : K →+* K`, `SkewSeries K σ` has no zero
divisors. -/
scoped instance instNoZeroDivisorsSkewSeries : NoZeroDivisors (SkewSeries K σ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra hne
    push Not at hne
    obtain ⟨m, hm, hm0⟩ := exists_min_coeff_ne_zero hne.1
    obtain ⟨n, hn, hn0⟩ := exists_min_coeff_ne_zero hne.2
    have hcoeff := congrArg (fun p : SkewSeries K σ ↦ p.coeff (m + n)) hfg
    rw [Ring.SkewFormalPowerSeries.coeff_zero, Ring.SkewFormalPowerSeries.coeff_mul] at hcoeff
    rw [Finset.sum_eq_single (m, n)] at hcoeff
    · have hσ : (σ^[m]) (g.coeff n) ≠ 0 := by
        intro h0
        exact hn ((σ.injective.iterate m) (h0.trans (iterate_map_zero σ m).symm))
      exact mul_ne_zero hm hσ hcoeff
    · rintro ⟨i, j⟩ hij hne_pair
      simp only [Finset.mem_antidiagonal] at hij
      rcases Nat.lt_trichotomy i m with him | rfl | mhi
      · rw [hm0 i him, zero_mul]
      · exact False.elim (hne_pair (Prod.ext rfl (by omega)))
      · rw [hn0 j (by omega), iterate_map_zero, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-- Over any field `K` and any endomorphism `σ : K →+* K`, `SkewSeries K σ` is an integral
domain. -/
scoped instance instIsDomainSkewSeries : IsDomain (SkewSeries K σ) :=
  NoZeroDivisors.to_isDomain _

/-- Every nonzero series `f ∈ K[[T; σ]]` factors as `u * X ^ m` where `u` is a two-sided unit
and `m` is the minimal degree of a nonzero coefficient of `f`. -/
theorem exists_unit_mul_X_pow {f : SkewSeries K σ} (hf : f ≠ 0) :
    ∃ (m : ℕ) (u : (SkewSeries K σ)ˣ), f = (u : SkewSeries K σ) *
      (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) ^ m := by
  obtain ⟨m, hm, hm0⟩ := exists_min_coeff_ne_zero hf
  let g : SkewSeries K σ := Ring.SkewFormalPowerSeries.ofSeq (fun i ↦ f.coeff (i + m))
  have hg_unit : IsUnit g :=
    Ring.SkewFormalPowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [g] using hm.isUnit)
  obtain ⟨u, hu⟩ := hg_unit
  refine ⟨m, u, ?_⟩
  rw [hu]
  ext k
  rw [coeff_mul_X_pow']
  by_cases hmk : m ≤ k
  · simp [g, hmk, Nat.sub_add_cancel hmk]
  · simp [hmk, hm0 k (Nat.lt_of_not_le hmk)]

private lemma X_ne_zero_series : (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) ≠ 0 := by
  intro hX
  have h1 := congrArg (fun p : SkewSeries K σ ↦ p.coeff 1) hX
  simp at h1

/-- Over any field `K` and any endomorphism `σ : K →+* K`, `SkewSeries K σ` is a left Ore
domain. -/
scoped instance instIsLeftOreDomainSkewSeries : IsLeftOreDomain (SkewSeries K σ) := by
  rw [isLeftOreDomain_iff_exists_mul_eq]
  intro a b ha hb
  obtain ⟨m, u, rfl⟩ := exists_unit_mul_X_pow ha
  obtain ⟨n, v, rfl⟩ := exists_unit_mul_X_pow hb
  by_cases hmn : m ≤ n
  · refine ⟨(v : SkewSeries K σ) * Ring.SkewFormalPowerSeries.X ^ (n - m) * ↑u⁻¹, 1,
      mul_ne_zero (mul_ne_zero v.ne_zero (pow_ne_zero _ X_ne_zero_series)) u⁻¹.ne_zero,
      one_ne_zero, ?_⟩
    rw [one_mul, mul_assoc ((v : SkewSeries K σ) * _),
      ← mul_assoc (↑u⁻¹ : SkewSeries K σ), Units.inv_mul, one_mul,
      mul_assoc (v : SkewSeries K σ), ← pow_add, Nat.sub_add_cancel hmn]
  · have hnm : n ≤ m := Nat.le_of_not_le hmn
    refine ⟨1, (u : SkewSeries K σ) * Ring.SkewFormalPowerSeries.X ^ (m - n) * ↑v⁻¹,
      one_ne_zero,
      mul_ne_zero (mul_ne_zero u.ne_zero (pow_ne_zero _ X_ne_zero_series)) v⁻¹.ne_zero,
      ?_⟩
    rw [one_mul, mul_assoc ((u : SkewSeries K σ) * _),
      ← mul_assoc (↑v⁻¹ : SkewSeries K σ), Units.inv_mul, one_mul,
      mul_assoc (u : SkewSeries K σ), ← pow_add, Nat.sub_add_cancel hnm]

/-- Scoped left `OreSet` on `(SkewSeries K σ)⁰`. -/
noncomputable scoped instance instOreSetSkewSeries : OreLocalization.OreSet (SkewSeries K σ)⁰ :=
  IsLeftOreDomain.oreSetNonZeroDivisors instIsLeftOreDomainSkewSeries

end SeriesDomainOre

section PolyEmbedding

variable (K : Type*) [Field K] (σ : K →+* K)

/-- Canonical ring embedding `K[T; σ] →+* K[[T; σ]]` identifying twisted polynomials as finitely
supported twisted formal power series. -/
noncomputable def polyToSeries : SkewPoly K σ →+* SkewSeries K σ :=
  TauCeti.OreExtension.lift Ring.SkewFormalPowerSeries.C Ring.SkewFormalPowerSeries.X fun a ↦ by
    simp

variable {K σ}

@[simp, grind =]
theorem polyToSeries_C (a : K) :
    polyToSeries K σ (TauCeti.OreExtension.C a) = Ring.SkewFormalPowerSeries.C a := by
  rw [polyToSeries, TauCeti.OreExtension.lift_C]

@[simp, grind =]
theorem polyToSeries_X :
    polyToSeries K σ TauCeti.OreExtension.X = Ring.SkewFormalPowerSeries.X := by
  rw [polyToSeries, TauCeti.OreExtension.lift_X]

@[simp, grind =]
theorem polyToSeries_monomial (m : ℕ) (a : K) :
    polyToSeries K σ (TauCeti.OreExtension.monomial m a) =
      Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.X ^ m := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToSeries_C,
    polyToSeries_X]

@[simp, grind =]
theorem coeff_polyToSeries (P : SkewPoly K σ) (n : ℕ) :
    (polyToSeries K σ P).coeff n = P.coeff n := by
  induction P using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a P _ _ ih =>
    rw [map_add, Ring.SkewFormalPowerSeries.coeff_add, TauCeti.OreExtension.coeff_add, ih,
      polyToSeries_monomial, coeff_C_mul', Ring.SkewFormalPowerSeries.coeff_X_pow,
      TauCeti.OreExtension.coeff_monomial]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]

/-- `polyToSeries K σ` is injective. -/
theorem polyToSeries_injective : Function.Injective (polyToSeries K σ) := by
  intro P Q hPQ
  exact TauCeti.OreExtension.ext fun n ↦ by
    simpa only [coeff_polyToSeries] using congrArg (fun f : SkewSeries K σ ↦ f.coeff n) hPQ

@[simp, grind =]
theorem polyToSeries_eq_zero_iff {P : SkewPoly K σ} :
    polyToSeries K σ P = 0 ↔ P = 0 :=
  map_eq_zero_iff (polyToSeries K σ) polyToSeries_injective

/-- Characterization of the image of `polyToSeries K σ` as twisted series with finitely many
nonzero coefficients. -/
theorem mem_range_polyToSeries_iff {f : SkewSeries K σ} :
    f ∈ Set.range (polyToSeries K σ) ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f.coeff n = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    refine ⟨P.natDegree + 1, fun n hn ↦ ?_⟩
    rw [coeff_polyToSeries]
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hn
  · rintro ⟨N, hN⟩
    refine ⟨∑ i ∈ Finset.range N, TauCeti.OreExtension.monomial i (f.coeff i), ?_⟩
    ext n
    rw [coeff_polyToSeries, TauCeti.OreExtension.finsetSum_coeff]
    by_cases hn : n < N
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin
        simp [TauCeti.OreExtension.coeff_monomial, hin]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hn)).elim
    · have hfn : f.coeff n = 0 := hN n (Nat.le_of_not_lt hn)
      rw [hfn]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      simp [TauCeti.OreExtension.coeff_monomial, show i ≠ n by omega]

variable (K σ)

private noncomputable def polyUnitToSeriesFracHom :
    (SkewPoly K σ)⁰ →* (GoldieQuotient (SkewSeries K σ))ˣ where
  toFun P :=
    IsUnit.unit (GoldieQuotient.isLeftOreLocalization_numeratorRingHom.isUnit
      ⟨polyToSeries K σ P.1,
        mem_nonZeroDivisors_of_ne_zero (by simp [nonZeroDivisors.coe_ne_zero P])⟩)
  map_one' := Units.ext (by
    change (OreLocalization.numeratorRingHom (polyToSeries K σ (1 : (SkewPoly K σ)⁰).1) :
      GoldieQuotient (SkewSeries K σ)) = 1
    rw [OneMemClass.coe_one, map_one, map_one])
  map_mul' P Q := Units.ext (by
    change (OreLocalization.numeratorRingHom (polyToSeries K σ (P * Q).1) :
      GoldieQuotient (SkewSeries K σ)) =
      OreLocalization.numeratorRingHom (polyToSeries K σ P.1) *
        OreLocalization.numeratorRingHom (polyToSeries K σ Q.1)
    rw [Submonoid.coe_mul, map_mul, map_mul])

/-- Canonical ring embedding `K(T; σ) →+* GoldieQuotient (K[[T; σ]])` extending `polyToSeries`
(`Section 2.3–2.4`). -/
noncomputable def fracToSeriesFrac :
    SkewFrac K σ →+* GoldieQuotient (SkewSeries K σ) :=
  OreLocalization.universalHom
    (OreLocalization.numeratorRingHom.comp (polyToSeries K σ))
    (polyUnitToSeriesFracHom K σ)
    fun _ ↦ rfl

variable {K σ}

@[grind =]
theorem fracToSeriesFrac_numeratorRingHom (P : SkewPoly K σ) :
    fracToSeriesFrac K σ (OreLocalization.numeratorRingHom P) =
      OreLocalization.numeratorRingHom (polyToSeries K σ P) := by
  exact OreLocalization.universalHom_commutes _ _ _

@[simp]
theorem fracToSeriesFrac_oreDiv_one (P : SkewPoly K σ) :
    fracToSeriesFrac K σ (P /ₒ 1) = (polyToSeries K σ P) /ₒ 1 := by
  simpa only [OreLocalization.numeratorRingHom_apply] using fracToSeriesFrac_numeratorRingHom P

/-- `fracToSeriesFrac K σ` is injective (since `SkewFrac K σ` is a division ring). -/
theorem fracToSeriesFrac_injective : Function.Injective (fracToSeriesFrac K σ) :=
  RingHom.injective (fracToSeriesFrac K σ)

end PolyEmbedding

section RationalityDef

variable {K : Type*} [Field K] {σ : K →+* K}

/-- A twisted series `f ∈ K[[T; σ]]` is *rational* (`Section 2.4`) if `f = P⁻¹ Q` in `K(T; σ)`,
that is, there exist `P, Q ∈ K[T; σ]` with `P ≠ 0` and `polyToSeries K σ P * f = polyToSeries K σ Q`
in `K[[T; σ]]`. -/
def IsRational (f : SkewSeries K σ) : Prop :=
  ∃ P Q : SkewPoly K σ, P ≠ 0 ∧ polyToSeries K σ P * f = polyToSeries K σ Q

/-- Definitional unfolding of `IsRational`. -/
theorem isRational_def (f : SkewSeries K σ) :
    IsRational f =
      ∃ P Q : SkewPoly K σ, P ≠ 0 ∧ polyToSeries K σ P * f = polyToSeries K σ Q := by
  rfl

/-- Characterization of `IsRational`. -/
@[grind =]
theorem isRational_iff {f : SkewSeries K σ} :
    IsRational f ↔
      ∃ P Q : SkewPoly K σ, P ≠ 0 ∧ polyToSeries K σ P * f = polyToSeries K σ Q := by
  rfl

/-- A twisted series `f ∈ K[[T; σ]]` is rational if and only if its image in
`GoldieQuotient (K[[T; σ]])` lies in the range of `K(T; σ)`. -/
theorem isRational_iff_mem_range_fracToSeriesFrac {f : SkewSeries K σ} :
    IsRational f ↔
      (OreLocalization.numeratorRingHom f : GoldieQuotient (SkewSeries K σ)) ∈
        Set.range (fracToSeriesFrac K σ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, Q, hP, hPQ⟩
    refine ⟨Q /ₒ ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩, ?_⟩
    have hPfrac :
        (OreLocalization.numeratorRingHom (polyToSeries K σ P) :
          GoldieQuotient (SkewSeries K σ)) ≠ 0 :=
      GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr (polyToSeries_eq_zero_iff.not.mpr hP)
    apply mul_left_cancel₀ hPfrac
    have hq_eq :
        OreLocalization.numeratorRingHom P *
          (Q /ₒ ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩ : SkewFrac K σ) =
          OreLocalization.numeratorRingHom Q :=
      GoldieQuotient.numeratorRingHom_mul_oreDiv Q ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩
    calc
      OreLocalization.numeratorRingHom (polyToSeries K σ P) *
          fracToSeriesFrac K σ (Q /ₒ ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩)
          = fracToSeriesFrac K σ
              (OreLocalization.numeratorRingHom P *
                (Q /ₒ ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩)) := by
            rw [map_mul, fracToSeriesFrac_numeratorRingHom]
      _ = OreLocalization.numeratorRingHom (polyToSeries K σ Q) := by
            rw [hq_eq, fracToSeriesFrac_numeratorRingHom]
      _ = OreLocalization.numeratorRingHom (polyToSeries K σ P) *
            OreLocalization.numeratorRingHom f := by
            rw [← hPQ, map_mul]
  · rintro ⟨q, hq⟩
    induction q using OreLocalization.ind with | _ Q P =>
    refine ⟨P.1, Q, nonZeroDivisors.coe_ne_zero P, ?_⟩
    apply GoldieQuotient.numeratorRingHom_injective
    have hq_eq :
        OreLocalization.numeratorRingHom P.1 * (Q /ₒ P : SkewFrac K σ) =
          OreLocalization.numeratorRingHom Q :=
      GoldieQuotient.numeratorRingHom_mul_oreDiv Q P
    calc
      OreLocalization.numeratorRingHom (polyToSeries K σ P.1 * f)
          = OreLocalization.numeratorRingHom (polyToSeries K σ P.1) *
              OreLocalization.numeratorRingHom f := map_mul _ _ _
      _ = fracToSeriesFrac K σ (OreLocalization.numeratorRingHom P.1 * (Q /ₒ P)) := by
            rw [map_mul, fracToSeriesFrac_numeratorRingHom, hq]
      _ = OreLocalization.numeratorRingHom (polyToSeries K σ Q) := by
            rw [hq_eq, fracToSeriesFrac_numeratorRingHom]

/-- Every twisted polynomial defines a rational twisted series. -/
theorem isRational_polyToSeries (P : SkewPoly K σ) : IsRational (polyToSeries K σ P) :=
  ⟨1, P, one_ne_zero, by simp⟩

@[simp]
theorem isRational_zero : IsRational (0 : SkewSeries K σ) :=
  ⟨1, 0, one_ne_zero, by simp⟩

@[simp]
theorem isRational_one : IsRational (1 : SkewSeries K σ) :=
  ⟨1, 1, one_ne_zero, by simp⟩

@[simp]
theorem isRational_C (a : K) : IsRational (Ring.SkewFormalPowerSeries.C a : SkewSeries K σ) :=
  ⟨1, TauCeti.OreExtension.C a, one_ne_zero, by simp⟩

@[simp]
theorem isRational_X : IsRational (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) :=
  ⟨1, TauCeti.OreExtension.X, one_ne_zero, by simp⟩

/-- Sums of rational twisted series are rational. -/
theorem IsRational.add {f g : SkewSeries K σ} (hf : IsRational f) (hg : IsRational g) :
    IsRational (f + g) := by
  rw [isRational_iff_mem_range_fracToSeriesFrac] at hf hg ⊢
  obtain ⟨qf, hqf⟩ := hf
  obtain ⟨qg, hqg⟩ := hg
  refine ⟨qf + qg, ?_⟩
  rw [map_add, hqf, hqg, map_add]

/-- Negatives of rational twisted series are rational. -/
theorem IsRational.neg {f : SkewSeries K σ} (hf : IsRational f) : IsRational (-f) := by
  rw [isRational_iff_mem_range_fracToSeriesFrac] at hf ⊢
  obtain ⟨qf, hqf⟩ := hf
  exact ⟨-qf, by rw [map_neg, hqf, map_neg]⟩

/-- Differences of rational twisted series are rational. -/
theorem IsRational.sub {f g : SkewSeries K σ} (hf : IsRational f) (hg : IsRational g) :
    IsRational (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Products of rational twisted series are rational. -/
theorem IsRational.mul {f g : SkewSeries K σ} (hf : IsRational f) (hg : IsRational g) :
    IsRational (f * g) := by
  rw [isRational_iff_mem_range_fracToSeriesFrac] at hf hg ⊢
  obtain ⟨qf, hqf⟩ := hf
  obtain ⟨qg, hqg⟩ := hg
  exact ⟨qf * qg, by rw [map_mul, hqf, hqg, map_mul]⟩

/-- The inverse of a rational twisted series with nonzero constant term is rational. -/
theorem IsRational.inv_of_unit {f : SkewSeries K σ} (hf : IsRational f)
    {u : (SkewSeries K σ)ˣ} (hu : (u : SkewSeries K σ) = f) :
    IsRational (↑u⁻¹ : SkewSeries K σ) := by
  rw [isRational_iff_mem_range_fracToSeriesFrac] at hf ⊢
  obtain ⟨qf, hqf⟩ := hf
  refine ⟨qf⁻¹, ?_⟩
  have hf_ne : (OreLocalization.numeratorRingHom f : GoldieQuotient (SkewSeries K σ)) ≠ 0 := by
    rw [ne_eq, GoldieQuotient.numeratorRingHom_eq_zero_iff, ← hu]
    exact u.ne_zero
  have hmul :
      (OreLocalization.numeratorRingHom f : GoldieQuotient (SkewSeries K σ)) *
        OreLocalization.numeratorRingHom (↑u⁻¹ : SkewSeries K σ) = 1 := by
    rw [← map_mul, ← hu, Units.mul_inv, map_one]
  rw [map_inv₀, hqf]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

end RationalityDef

section VectorSpaceAndShift

variable {K : Type*} [Semiring K] {σ : K →+* K}

/-- Scoped left `K`-module structure on `SkewSeries K σ` given by `a • f = C a * f`. -/
scoped instance instModuleLeftSkewSeries : Module K (SkewSeries K σ) where
  smul a f := Ring.SkewFormalPowerSeries.C a * f
  one_smul f := by change Ring.SkewFormalPowerSeries.C 1 * f = f; simp
  mul_smul a b f := by
    change Ring.SkewFormalPowerSeries.C (a * b) * f =
      Ring.SkewFormalPowerSeries.C a * (Ring.SkewFormalPowerSeries.C b * f)
    rw [map_mul, mul_assoc]
  smul_zero a := by change Ring.SkewFormalPowerSeries.C a * 0 = 0; simp
  smul_add a f g := by
    change Ring.SkewFormalPowerSeries.C a * (f + g) =
      Ring.SkewFormalPowerSeries.C a * f + Ring.SkewFormalPowerSeries.C a * g
    rw [mul_add]
  add_smul a b f := by
    change Ring.SkewFormalPowerSeries.C (a + b) * f =
      Ring.SkewFormalPowerSeries.C a * f + Ring.SkewFormalPowerSeries.C b * f
    rw [map_add, add_mul]
  zero_smul f := by change Ring.SkewFormalPowerSeries.C 0 * f = 0; simp

@[simp, grind =]
theorem left_smul_def (a : K) (f : SkewSeries K σ) :
    a • f = Ring.SkewFormalPowerSeries.C a * f := by
  rfl

/-- Scoped right `K`-vector space (`Module Kᵐᵒᵖ`) structure on `SkewSeries K σ` given by
`op a • f = f * C a` (`Section 3.1`). -/
scoped instance instModuleOpSkewSeries : Module Kᵐᵒᵖ (SkewSeries K σ) where
  smul a f := f * Ring.SkewFormalPowerSeries.C a.unop
  one_smul f := by change f * Ring.SkewFormalPowerSeries.C 1 = f; simp
  mul_smul a b f := by
    change f * Ring.SkewFormalPowerSeries.C (b.unop * a.unop) =
      (f * Ring.SkewFormalPowerSeries.C b.unop) * Ring.SkewFormalPowerSeries.C a.unop
    rw [mul_assoc, map_mul]
  smul_zero a := by change 0 * Ring.SkewFormalPowerSeries.C a.unop = 0; simp
  smul_add a f g := by
    change (f + g) * Ring.SkewFormalPowerSeries.C a.unop =
      f * Ring.SkewFormalPowerSeries.C a.unop + g * Ring.SkewFormalPowerSeries.C a.unop
    rw [add_mul]
  add_smul a b f := by
    change f * Ring.SkewFormalPowerSeries.C (a.unop + b.unop) =
      f * Ring.SkewFormalPowerSeries.C a.unop + f * Ring.SkewFormalPowerSeries.C b.unop
    rw [map_add, mul_add]
  zero_smul f := by change f * Ring.SkewFormalPowerSeries.C 0 = 0; simp

@[simp, grind =]
theorem op_smul_def (a : K) (f : SkewSeries K σ) :
    op a • f = f * Ring.SkewFormalPowerSeries.C a := by
  rfl

/-- The shift operator `s : K[[T; σ]] → K[[T; σ]]` defined by
`s (∑_{n ≥ 0} a_n T^n) = ∑_{n ≥ 0} a_{n+1} T^n` (`Section 3`). -/
def shift (f : SkewSeries K σ) : SkewSeries K σ :=
  Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ f.coeff (n + 1))

/-- Unfolding formula for `shift`. -/
theorem shift_def (f : SkewSeries K σ) :
    shift f = Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ f.coeff (n + 1)) := by
  rfl

@[simp, grind =]
theorem coeff_shift (f : SkewSeries K σ) (n : ℕ) : (shift f).coeff n = f.coeff (n + 1) := by
  rfl

@[simp]
theorem shift_zero : shift (0 : SkewSeries K σ) = 0 := by ext n; simp

@[simp]
theorem shift_one : shift (1 : SkewSeries K σ) = 0 := by ext n; simp

@[simp]
theorem shift_C (a : K) : shift (Ring.SkewFormalPowerSeries.C a : SkewSeries K σ) = 0 := by
  ext n; simp

@[simp]
theorem shift_X : shift (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- Lemma 3.1 (1): `s(f + g) = s(f) + s(g)`. -/
@[simp]
theorem shift_add (f g : SkewSeries K σ) : shift (f + g) = shift f + shift g := by
  ext n; simp

/-- Lemma 3.1 (2): `s(a f) = a s(f)` for `a ∈ K`. -/
@[simp]
theorem shift_C_mul (a : K) (f : SkewSeries K σ) :
    shift (Ring.SkewFormalPowerSeries.C a * f) = Ring.SkewFormalPowerSeries.C a * shift f := by
  ext n
  rw [coeff_shift, coeff_C_mul', coeff_C_mul', coeff_shift]

/-- Lemma 3.1 (3): `s(f a) = s(f) σ(a)` for `a ∈ K`. -/
@[simp]
theorem shift_mul_C (f : SkewSeries K σ) (a : K) :
    shift (f * Ring.SkewFormalPowerSeries.C a) =
      shift f * Ring.SkewFormalPowerSeries.C (σ a) := by
  ext n
  simp only [coeff_shift, coeff_mul_C']
  rw [← Function.iterate_succ_apply σ n a, Function.iterate_succ_apply' σ n a]

/-- Iterated shift shifts coefficients by `k`: `(s^[k] f).coeff n = f.coeff (n + k)`. -/
@[simp, grind =]
theorem coeff_iterate_shift (k : ℕ) (f : SkewSeries K σ) (n : ℕ) :
    ((shift^[k]) f).coeff n = f.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_shift, ih (n + 1), Nat.add_right_comm n 1 k]
    rfl

/-- Lemma 3.1 (4): `a_n = (s^n(f))(0)` for all `n ≥ 0`. -/
theorem coeff_zero_iterate_shift (f : SkewSeries K σ) (n : ℕ) :
    ((shift^[n]) f).coeff 0 = f.coeff n := by
  simp

end VectorSpaceAndShift

section ShiftMaps

variable (K : Type*) [Semiring K] (σ : K →+* K)

/-- Additive and left-`K`-linear bundled map for `shift`. -/
def shiftLinearMap : SkewSeries K σ →ₗ[K] SkewSeries K σ where
  toFun := shift
  map_add' := shift_add
  map_smul' a f := by simp [shift_C_mul]

variable {K σ}

@[simp, grind =]
theorem shiftLinearMap_apply (f : SkewSeries K σ) : shiftLinearMap K σ f = shift f := by
  rfl

/-- Right-`K`-semilinear map for `shift` over `MulOpposite.op` twisted by `σ`:
`s(op a • f) = op (σ a) • s(f)`. -/
theorem shift_op_smul (a : K) (f : SkewSeries K σ) :
    shift (op a • f) = op (σ a) • shift f := by
  rw [op_smul_def, shift_mul_C, op_smul_def]

end ShiftMaps

section ShiftExtra

/-- Left multiplication by `X` cancels `shift` modulo the constant term. -/
theorem eq_C_coeff_zero_add_shift_mul_X {K : Type*} [Ring K] {σ : K →+* K}
    (f : SkewSeries K σ) :
    f = Ring.SkewFormalPowerSeries.C (f.coeff 0) +
      shift f * (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [Ring.SkewFormalPowerSeries.coeff_add, Ring.SkewFormalPowerSeries.coeff_C,
      coeff_mul_X_succ]
    simp

/-- Every twisted polynomial `P` is annihilated by `shift^[n]` for `n > P.natDegree`. -/
theorem iterate_shift_polyToSeries_eq_zero {K : Type*} [Field K] {σ : K →+* K}
    (P : SkewPoly K σ) {n : ℕ} (hn : P.natDegree < n) :
    (shift^[n]) (polyToSeries K σ P) = 0 := by
  ext m
  rw [coeff_iterate_shift, coeff_polyToSeries,
    TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hn (Nat.le_add_left n m)),
    Ring.SkewFormalPowerSeries.coeff_zero]

end ShiftExtra

end Papers.arxiv_2202_11131
