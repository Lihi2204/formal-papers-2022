module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Gao, Siman Yang, "Some results on
   locally repairable codes with minimum distance $7$ and locality $2$", arXiv:2207.02994 (v1),
   https://arxiv.org/abs/2207.02994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.LocallyRepairableCode.DisjointPartition
public import PaperLib.InformationTheory.LocallyRepairableCode.DisjointRepairMatrix
public import PaperLib.InformationTheory.LocallyRepairableCode.FieldSizeBound
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Preliminaries and Parameter Bounds for Locally Repairable Codes

This module formalizes the foundational definitions and Section 2 preliminary results from
Yuan Gao and Siman Yang, *Some results on locally repairable codes with minimum distance $7$
and locality $2$* (`arXiv:2207.02994v1`).

## Main declarations

* `Papers.arxiv_2207_02994.IsLRCWithParameters`: an `(n, k, d, r)_q` linear locally repairable
  code with nonzero coordinate recovery coefficients.
* `Papers.arxiv_2207_02994.IsLRCWithDisjointRepairGroups`: an `(n, k, d, r)_q` LRC whose local
  repair groups of cardinality `r + 1` partition the coordinate set.
* `Papers.arxiv_2207_02994.IsSingletonOptimalLRC`,
  `Papers.arxiv_2207_02994.IsAlmostOptimalLRC`: Singleton-optimal and almost optimal LRCs.
* `Papers.arxiv_2207_02994.singleton_like_bound`: the Gopalan--Huang--Simitci--Yekhanin
  Singleton-like minimum distance bound $d \le n - k - \lceil k / r \rceil + 2$.
* `Papers.arxiv_2207_02994.guruswami_xing_yuan_parameter_eq`,
  `Papers.arxiv_2207_02994.xing_yuan_no_optimal_lrc`,
  `Papers.arxiv_2207_02994.cai_schwartz_field_size_bound`: cited parameter-equivalence,
  modular non-existence, and minimal field-size theorems.
* `Papers.arxiv_2207_02994.cor_min_dist_le_seven`: upper bound $d \le 7$ for
  `(3L, 2(L - 2), d, 2)_q` LRCs with `n = 3 * L > q + 4`.

## Source correspondence

* `Engversion,d=7,r=2.tex` (`arXiv:2207.02994v1`):
  * `\label{eq1}` (L260--262): `Papers.arxiv_2207_02994.singleton_like_bound`.
  * `\label{defn1}` (L312--321): `Papers.arxiv_2207_02994.IsLRCWithParameters`.
  * Disjoint local repair groups (L323--340):
    `Papers.arxiv_2207_02994.IsLRCWithDisjointRepairGroups`.
  * `\label{lem1}`, `\label{eq2}` (L343--356):
    `Papers.arxiv_2207_02994.guruswami_xing_yuan_parameter_eq`.
  * `\label{lem2}` (L358--363): `Papers.arxiv_2207_02994.xing_yuan_no_optimal_lrc`.
  * `\label{thm1}` (L436--447): `Papers.arxiv_2207_02994.cai_schwartz_field_size_bound`.
  * `\label{cor1}` (L449--455): `Papers.arxiv_2207_02994.cor_min_dist_le_seven`.

## Formalization Notes

None.
-/

public section

open TauCeti InformationTheory
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2207_02994

/-! ### 1. Locally Repairable Code Definitions -/

section Definitions

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- A linear code `C : LinearCode F ι` is an `(n, k, d, r)_q` locally repairable code if it is
nonzero, has length `Fintype.card ι = n`, dimension `Module.finrank F C = k`, minimum Hamming
distance `(C : Set (ι → F)).hammingMinDist = d`, positive locality `1 ≤ r`, and coordinate repair
groups of locality `r` with nonzero recovery coefficients. -/
def IsLRCWithParameters (C : LinearCode F ι) (n k d r : ℕ) : Prop :=
  C ≠ ⊥ ∧
    Fintype.card ι = n ∧
    Module.finrank F C = k ∧
    (C : Set (ι → F)).hammingMinDist = d ∧
    1 ≤ r ∧
    HasCoordinateRepairGroups C r

/-- Logical characterization of `IsLRCWithParameters`. -/
@[simp, grind =]
theorem isLRCWithParameters_iff {C : LinearCode F ι} {n k d r : ℕ} :
    IsLRCWithParameters C n k d r ↔
      C ≠ ⊥ ∧
        Fintype.card ι = n ∧
        Module.finrank F C = k ∧
        (C : Set (ι → F)).hammingMinDist = d ∧
        1 ≤ r ∧
        HasCoordinateRepairGroups C r :=
  Iff.rfl

/-- Definitional expansion of `IsLRCWithParameters`. -/
theorem isLRCWithParameters_def (C : LinearCode F ι) (n k d r : ℕ) :
    IsLRCWithParameters C n k d r =
      (C ≠ ⊥ ∧
        Fintype.card ι = n ∧
        Module.finrank F C = k ∧
        (C : Set (ι → F)).hammingMinDist = d ∧
        1 ≤ r ∧
        HasCoordinateRepairGroups C r) :=
  iff_iff_eq.mp isLRCWithParameters_iff

theorem IsLRCWithParameters.ne_bot {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) : C ≠ ⊥ :=
  (isLRCWithParameters_iff.mp h).1

theorem IsLRCWithParameters.card_eq {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) : Fintype.card ι = n :=
  (isLRCWithParameters_iff.mp h).2.1

theorem IsLRCWithParameters.finrank_eq {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) : Module.finrank F C = k :=
  (isLRCWithParameters_iff.mp h).2.2.1

theorem IsLRCWithParameters.hammingMinDist_eq {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) : (C : Set (ι → F)).hammingMinDist = d :=
  (isLRCWithParameters_iff.mp h).2.2.2.1

theorem IsLRCWithParameters.one_le_locality {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) : 1 ≤ r :=
  (isLRCWithParameters_iff.mp h).2.2.2.2.1

theorem IsLRCWithParameters.hasCoordinateRepairGroups {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) : HasCoordinateRepairGroups C r :=
  (isLRCWithParameters_iff.mp h).2.2.2.2.2

theorem IsLRCWithParameters.hasBoundedLocality {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) : HasBoundedLocality C r :=
  (hasCoordinateRepairGroups_iff_hasBoundedLocality C r).mp h.hasCoordinateRepairGroups

/-- An `(n, k, d, r)_q` LRC has **disjoint local repair groups** if its coordinate set `ι` is
partitioned into pairwise disjoint local repair groups of cardinality `r + 1`. -/
def IsLRCWithDisjointRepairGroups [DecidableEq ι]
    (C : LinearCode F ι) (n k d r : ℕ) : Prop :=
  IsLRCWithParameters C n k d r ∧ HasDisjointLocalRepairGroups C r

/-- Logical characterization of `IsLRCWithDisjointRepairGroups`. -/
@[simp, grind =]
theorem isLRCWithDisjointRepairGroups_iff [DecidableEq ι] {C : LinearCode F ι} {n k d r : ℕ} :
    IsLRCWithDisjointRepairGroups C n k d r ↔
      IsLRCWithParameters C n k d r ∧ HasDisjointLocalRepairGroups C r :=
  Iff.rfl

/-- Definitional expansion of `IsLRCWithDisjointRepairGroups`. -/
theorem isLRCWithDisjointRepairGroups_def [DecidableEq ι] (C : LinearCode F ι) (n k d r : ℕ) :
    IsLRCWithDisjointRepairGroups C n k d r =
      (IsLRCWithParameters C n k d r ∧ HasDisjointLocalRepairGroups C r) :=
  iff_iff_eq.mp isLRCWithDisjointRepairGroups_iff

theorem IsLRCWithDisjointRepairGroups.isLRCWithParameters [DecidableEq ι]
    {C : LinearCode F ι} {n k d r : ℕ} (h : IsLRCWithDisjointRepairGroups C n k d r) :
    IsLRCWithParameters C n k d r :=
  (isLRCWithDisjointRepairGroups_iff.mp h).1

theorem IsLRCWithDisjointRepairGroups.hasDisjointLocalRepairGroups [DecidableEq ι]
    {C : LinearCode F ι} {n k d r : ℕ} (h : IsLRCWithDisjointRepairGroups C n k d r) :
    HasDisjointLocalRepairGroups C r :=
  (isLRCWithDisjointRepairGroups_iff.mp h).2

theorem IsLRCWithDisjointRepairGroups.hasDisjointRepairGroups [DecidableEq ι]
    {C : LinearCode F ι} {n k d r : ℕ} (h : IsLRCWithDisjointRepairGroups C n k d r) :
    HasDisjointRepairGroups C r :=
  (hasDisjointLocalRepairGroups_iff_hasDisjointRepairGroups C r).mp
    h.hasDisjointLocalRepairGroups

/-- An `(n, k, d, r)_q` LRC is **optimal** (Singleton-optimal) if `d = n - k - ⌈k / r⌉ + 2`. -/
def IsSingletonOptimalLRC (C : LinearCode F ι) (n k d r : ℕ) : Prop :=
  IsLRCWithParameters C n k d r ∧
    (d : ℤ) = (n : ℤ) - (k : ℤ) - ⌈(k : ℚ) / (r : ℚ)⌉ + 2

/-- Logical characterization of `IsSingletonOptimalLRC`. -/
@[simp, grind =]
theorem isSingletonOptimalLRC_iff {C : LinearCode F ι} {n k d r : ℕ} :
    IsSingletonOptimalLRC C n k d r ↔
      IsLRCWithParameters C n k d r ∧
        (d : ℤ) = (n : ℤ) - (k : ℤ) - ⌈(k : ℚ) / (r : ℚ)⌉ + 2 :=
  Iff.rfl

/-- An `(n, k, d, r)_q` LRC is **almost optimal** if `d = n - k - ⌈k / r⌉ + 1`. -/
def IsAlmostOptimalLRC (C : LinearCode F ι) (n k d r : ℕ) : Prop :=
  IsLRCWithParameters C n k d r ∧
    (d : ℤ) = (n : ℤ) - (k : ℤ) - ⌈(k : ℚ) / (r : ℚ)⌉ + 1

/-- Logical characterization of `IsAlmostOptimalLRC`. -/
@[simp, grind =]
theorem isAlmostOptimalLRC_iff {C : LinearCode F ι} {n k d r : ℕ} :
    IsAlmostOptimalLRC C n k d r ↔
      IsLRCWithParameters C n k d r ∧
        (d : ℤ) = (n : ℤ) - (k : ℤ) - ⌈(k : ℚ) / (r : ℚ)⌉ + 1 :=
  Iff.rfl

end Definitions

/-! ### 2. Singleton-Like Bound, Cited Theorems, and Corollary 1 -/

section BoundsAndCorollary

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- **Singleton-like bound**: any `(n, k, d, r)_q` locally repairable code satisfies
`d ≤ n - k - ⌈k / r⌉ + 2`. -/
theorem singleton_like_bound {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) :
    (d : ℤ) ≤ (n : ℤ) - (k : ℤ) - ⌈(k : ℚ) / (r : ℚ)⌉ + 2 := by
  have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr h.ne_bot
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hbound := hammingMinDist_le_singleton_lrc_bound hk1 h.one_le_locality h.hasBoundedLocality
  have hceil_nat : ⌈(k : ℚ) / (r : ℚ)⌉₊ = (k + r - 1) / r :=
    ceil_rat_div_eq k h.one_le_locality
  have hceil_int : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = ((k + r - 1) / r : ℕ) := by
    have hnn : (0 : ℚ) ≤ (k : ℚ) / (r : ℚ) := by positivity
    rw [← Int.natCast_ceil_eq_ceil hnn, hceil_nat]
  have h1 := hammingMinDist_add_finrank_add_ceil_le_of_hasBoundedLocality hk1
    h.one_le_locality h.hasBoundedLocality
  rw [h.card_eq, h.finrank_eq, h.hammingMinDist_eq] at h1
  rw [hceil_int]
  omega

/-- Equivalence between `IsSingletonOptimalLRC C n k d r` and `TauCeti.IsOptimalLRC C r`. -/
theorem isSingletonOptimalLRC_iff_isOptimalLRC {C : LinearCode F ι} {n k d r : ℕ} :
    IsSingletonOptimalLRC C n k d r ↔
      Fintype.card ι = n ∧ Module.finrank F C = k ∧
        (C : Set (ι → F)).hammingMinDist = d ∧ IsOptimalLRC C r := by
  constructor
  · rintro ⟨hLRC, heq⟩
    refine ⟨hLRC.card_eq, hLRC.finrank_eq, hLRC.hammingMinDist_eq, ?_⟩
    have hloc : HasLocality (C : Set (ι → F)) r :=
      (C.hasBoundedLocality_iff_hasLocality r).mp hLRC.hasBoundedLocality
    have hceil_nat : ⌈(k : ℚ) / (r : ℚ)⌉₊ = (k + r - 1) / r :=
      ceil_rat_div_eq k hLRC.one_le_locality
    have hceil_int : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = ((k + r - 1) / r : ℕ) := by
      have hnn : (0 : ℚ) ≤ (k : ℚ) / (r : ℚ) := by positivity
      rw [← Int.natCast_ceil_eq_ceil hnn, hceil_nat]
    rw [isOptimalLRC_def]
    refine ⟨hLRC.ne_bot, hLRC.one_le_locality, hloc, ?_⟩
    rw [hLRC.card_eq, hLRC.finrank_eq, hLRC.hammingMinDist_eq, hceil_nat]
    rw [hceil_int] at heq
    omega
  · rintro ⟨hn, hk, hd, hopt⟩
    rcases (isOptimalLRC_def C r).mp hopt with ⟨hC, hr1, hloc, heq⟩
    have hcoord : HasCoordinateRepairGroups C r :=
      (hasCoordinateRepairGroups_iff_hasLocality C r).mpr hloc
    have hLRC : IsLRCWithParameters C n k d r := ⟨hC, hn, hk, hd, hr1, hcoord⟩
    refine ⟨hLRC, ?_⟩
    have hceil_nat : ⌈(k : ℚ) / (r : ℚ)⌉₊ = (k + r - 1) / r :=
      ceil_rat_div_eq k hr1
    have hceil_int : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = ((k + r - 1) / r : ℕ) := by
      have hnn : (0 : ℚ) ≤ (k : ℚ) / (r : ℚ) := by positivity
      rw [← Int.natCast_ceil_eq_ceil hnn, hceil_nat]
    rw [hn, hk, hd, hceil_nat] at heq
    rw [hceil_int]
    omega

/-- **Guruswami--Xing--Yuan parameter identity**: for positive
integers `n, k, d, r ≥ 1` with `(r + 1) ∣ n`, attaining the Singleton-like LRC equality
`n - k - ⌈k / r⌉ + 2 = d` implies `n - k - n / (r + 1) = d - 2 - ⌊(d - 2) / (r + 1)⌋`, and
conversely this identity together with `d - 2 ≢ r (mod r + 1)` implies
`n - k - ⌈k / r⌉ + 2 = d`. -/
theorem guruswami_xing_yuan_parameter_eq {n k d r : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) (hr : 1 ≤ r) (hdvd : r + 1 ∣ n) :
    ((n : ℤ) - k - ⌈(k : ℚ) / (r : ℚ)⌉ + 2 = d →
      (n : ℤ) - k - (n / (r + 1) : ℕ) = (d : ℤ) - 2 - ⌊((d : ℤ) - 2 : ℚ) / (r + 1 : ℚ)⌋) ∧
    ((n : ℤ) - k - (n / (r + 1) : ℕ) = (d : ℤ) - 2 - ⌊((d : ℤ) - 2 : ℚ) / (r + 1 : ℚ)⌋ →
      ¬ ((r + 1 : ℤ) ∣ ((d : ℤ) - 2 - r)) →
      (n : ℤ) - k - ⌈(k : ℚ) / (r : ℚ)⌉ + 2 = d) :=
  guruswami_xing_yuan_parameter_eq_iff hn hk hd hr hdvd

/-- **Xing--Yuan non-existence**: if `(r + 1) ∣ n` and `d - 2 ≡ r (mod r + 1)`,
then there is no `(n, k, d, r)_q` LRC attaining `n - k - ⌈k / r⌉ + 2 = d`. -/
theorem xing_yuan_no_optimal_lrc {C : LinearCode F ι} {n k d r : ℕ}
    (h : IsLRCWithParameters C n k d r) (hdvd_n : r + 1 ∣ n)
    (hdvd_d : (r + 1 : ℤ) ∣ ((d : ℤ) - 2 - r)) :
    ¬ IsSingletonOptimalLRC C n k d r := by
  intro hopt
  have hopt' := (isSingletonOptimalLRC_iff_isOptimalLRC.mp hopt).2.2.2
  rw [← h.card_eq] at hdvd_n
  rw [← h.hammingMinDist_eq] at hdvd_d
  exact not_isOptimalLRC_of_dvd_sub_two_sub hdvd_n hdvd_d hopt'

/-- **Cai--Schwartz minimal field-size bound**: for any optimal `(r, δ)_a`
all-symbol local code `C : LinearCode F ι` over a finite field `F` with `1 ≤ r`, `2 ≤ δ`,
`Fintype.card ι = m * (r + δ - 1)`, `Module.finrank F C = u * r`, and `2 ≤ u`, both the even-`r`
(`m ≥ u + 1`) and odd-`r` (`m ≥ u + 2`) prime-power field-size bounds hold. -/
theorem cai_schwartz_field_size_bound [Fintype F] {C : LinearCode F ι} {r δ m u : ℕ}
    (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ)
    (hopt : IsOptimalAllSymbolLocalCode C r δ)
    (hn : Fintype.card ι = m * (r + δ - 1))
    (hk : Module.finrank F C = u * r)
    (hu2 : 2 ≤ u) :
    (2 ∣ r → u + 1 ≤ m →
      smallestPrimePowerAbove
        ((((Module.finrank F C : ℝ) / (r : ℝ) + 1) *
          ⌊((2 * r + 2 * δ - 2 : ℕ) : ℝ) / (r : ℝ)⌋ - 1) ^ ((2 : ℝ) / (r : ℝ))) ≤
        Fintype.card F) ∧
    (¬ 2 ∣ r → u + 2 ≤ m →
      smallestPrimePowerAbove
        (((Module.finrank F C : ℝ) / (r : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) + 1))) ≤
        Fintype.card F) :=
  InformationTheory.cai_schwartz_field_size_bound hr1 hδ2 hopt hn hk hu2

private lemma minDist_le_seven_of_card_nine_finrank_two [Fintype F]
    {C : LinearCode F ι} (hcard : Fintype.card ι = 9)
    (hdim : Module.finrank F C = 2) (hq : Fintype.card F ≤ 4) :
    (C : Set (ι → F)).hammingMinDist ≤ 7 := by
  classical
  let b : Module.Basis (Fin 2) F C := Module.finBasisOfFinrankEq F C hdim
  let v₀ : ι → F := (b 0).1
  let v₁ : ι → F := (b 1).1
  let slope : ι → Option F := fun i ↦
    if v₁ i = 0 then none else some (v₀ i * (v₁ i)⁻¹)
  have hcard_lt : Fintype.card (Option F) < Fintype.card ι := by
    rw [Fintype.card_option, hcard]
    omega
  obtain ⟨i₁, i₂, hi12, hslope⟩ := Fintype.exists_ne_map_eq_of_card_lt slope hcard_lt
  have hne : (C : Set (ι → F)).Nontrivial := by
    have hv₀0 : v₀ ≠ 0 := by
      intro h0
      have hb0 : b 0 = 0 := Subtype.ext h0
      exact b.ne_zero 0 hb0
    exact ⟨0, C.zero_mem, v₀, (b 0).2, hv₀0.symm⟩
  by_cases hv₁1 : v₁ i₁ = 0
  · have hv₁2 : v₁ i₂ = 0 := by
      by_contra hne2
      simp [slope, hv₁1, hne2] at hslope
    have hv₁0 : v₁ ≠ 0 := by
      intro h0
      have hb1 : b 1 = 0 := Subtype.ext h0
      exact b.ne_zero 1 hb1
    have hsub : wordSupport v₁ ⊆ Finset.univ \ ({i₁, i₂} : Finset ι) := by
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (rfl | rfl)
      · exact (mem_wordSupport.mp hj) hv₁1
      · exact (mem_wordSupport.mp hj) hv₁2
    have hwt : hammingNorm v₁ ≤ 7 := by
      rw [← card_wordSupport]
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_pair hi12]
    exact (Set.hammingMinDist_le_hammingNorm C.zero_mem (b 1).2 hv₁0).trans hwt
  · have hv₁2 : v₁ i₂ ≠ 0 := by
      intro h0
      simp [slope, hv₁1, h0] at hslope
    simp only [slope, hv₁1, hv₁2, ↓reduceIte, Option.some.injEq] at hslope
    let α : F := v₀ i₁ * (v₁ i₁)⁻¹
    let c : ι → F := v₀ - α • v₁
    have hcC : c ∈ C := C.sub_mem (b 0).2 (C.smul_mem α (b 1).2)
    have hc0 : c ≠ 0 := by
      intro h0
      have hb_eq : b 0 = α • b 1 := Subtype.ext (sub_eq_zero.mp h0)
      have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun i : Fin 2 ↦ if i = 0 then (1 : F) else -α)
        (by
          rw [Fin.sum_univ_two]
          simp [hb_eq])
      have h10 : (1 : F) = 0 := by simpa using hli 0
      exact one_ne_zero h10
    have hci₁ : c i₁ = 0 := by
      simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α]
      rw [inv_mul_cancel_right₀ hv₁1, sub_self]
    have hci₂ : c i₂ = 0 := by
      simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α, hslope]
      rw [inv_mul_cancel_right₀ hv₁2, sub_self]
    have hsub : wordSupport c ⊆ Finset.univ \ ({i₁, i₂} : Finset ι) := by
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (rfl | rfl)
      · exact (mem_wordSupport.mp hj) hci₁
      · exact (mem_wordSupport.mp hj) hci₂
    have hwt : hammingNorm c ≤ 7 := by
      rw [← card_wordSupport]
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_pair hi12]
    exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hcC hc0).trans hwt

/-- **Corollary 1**: if `C` is an `(n, k, d, r)_q` LRC over a finite field `F` of
cardinality `q` with `r = 2`, `n = 3 * L > q + 4`, and `k = 2 * (L - 2)`, then `d ≤ 7`. -/
theorem cor_min_dist_le_seven [Fintype F] {C : LinearCode F ι} {n k d r L : ℕ}
    (hC : IsLRCWithParameters C n k d r) (hr : r = 2) (hn : n = 3 * L)
    (hn_gt : Fintype.card F + 4 < n) (hk : k = 2 * (L - 2)) :
    d ≤ 7 := by
  have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC.ne_bot
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hL3 : 3 ≤ L := by omega
  have hsing := singleton_like_bound hC
  have hceil_nat : ⌈(k : ℚ) / (r : ℚ)⌉₊ = L - 2 := by
    rw [hk, hr, ceil_rat_div_eq _ (by decide)]
    omega
  have hceil_int : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = ((L - 2 : ℕ) : ℤ) := by
    have hnn : (0 : ℚ) ≤ (k : ℚ) / (r : ℚ) := by positivity
    rw [← Int.natCast_ceil_eq_ceil hnn, hceil_nat]
  rw [hceil_int] at hsing
  have hd8 : d ≤ 8 := by omega
  by_contra hd_gt7
  have hd_eq8 : d = 8 := by omega
  by_cases hL4 : 4 ≤ L
  · have hopt : IsSingletonOptimalLRC C n k d r := by
      refine ⟨hC, ?_⟩
      rw [hceil_int]
      omega
    have hopt' : IsOptimalLRC C 2 := hr ▸ (isSingletonOptimalLRC_iff_isOptimalLRC.mp hopt).2.2.2
    have hcs := (cai_schwartz_field_size_bound_isOptimalLRC hopt'
      (m := L) (u := L - 2)
      (by rw [hC.card_eq, hn]; ring)
      (by rw [hC.finrank_eq, hk]; ring)
      (by omega)).1 (by decide) (by omega)
    rw [smallestPrimePowerAbove_le_iff (isPrimePow_card_finiteField F)] at hcs
    have hku : (Module.finrank F C : ℝ) / ((2 : ℕ) : ℝ) = ((L - 2 : ℕ) : ℝ) := by
      rw [hC.finrank_eq, hk]
      push_cast
      ring
    have hfl : ⌊((2 * 2 + 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌋ = (3 : ℤ) := by
      norm_num
    rw [hku, hfl] at hcs
    have hexp : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hcs
    have hle_q : ((3 * L - 4 : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) := by
      have hcast : (((L - 2 : ℕ) : ℝ) + 1) * ((3 : ℤ) : ℝ) - 1 = ((3 * L - 4 : ℕ) : ℝ) := by
        zify [(by omega : 2 ≤ L), (by omega : 4 ≤ 3 * L)]
        ring
      linarith
    have hnat_le : 3 * L - 4 ≤ Fintype.card F := by exact_mod_cast hle_q
    omega
  · have hL_eq3 : L = 3 := by omega
    have hq_le4 : Fintype.card F ≤ 4 := by omega
    have hd_le7 := minDist_le_seven_of_card_nine_finrank_two
      (by rw [hC.card_eq, hn, hL_eq3])
      (by rw [hC.finrank_eq, hk, hL_eq3])
      hq_le4
    rw [hC.hammingMinDist_eq] at hd_le7
    omega

end BoundsAndCorollary

end Papers.arxiv_2207_02994
