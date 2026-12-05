module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021,
   https://arxiv.org/abs/2206.04021, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Interval
public import Papers.arxiv_2206_04021.PeelingDefs

/-!
# Fixed-Point Peeling Algorithm Observations and Structural Invariants

This module formalizes Observations (1)–(3), the shortest-cycle peeling bridge to
`Equiv.Perm.omitCycleLength`, and the structural invariants of the inductive fixed-point peeling
algorithm `Papers.arxiv_2206_04021.algoSeq` from Section 3
(`main.tex`) of Melvyn B. Nathanson, *Arithmetic functions and fixed
points of powers of permutations* (`arXiv:2206.04021`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_04021.fixedPointNatCount_dvd_le`,
  `Papers.arxiv_2206_04021.sub_fixedPointNatCount_mul_nonneg`,
  `Papers.arxiv_2206_04021.shortest_cycle_peeling_summary`: divisibility monotonicity and
  shortest-cycle peeling identities (including the truncation-free additive identity) for
  finite-multiplicity permutations.
- `Papers.arxiv_2206_04021.algoActive_of_perm`,
  `Papers.arxiv_2206_04021.algoEll_of_perm`,
  `Papers.arxiv_2206_04021.algoPeelReady_of_perm`,
  `Papers.arxiv_2206_04021.algoMult_of_perm`,
  `Papers.arxiv_2206_04021.algoStep_fixedPointNatCount_eq_omitCycleLength`,
  `Papers.arxiv_2206_04021.algoStep_fixedPointNatCount_eq_omitCycleLength_of_ell`: exact bridge
  between `Papers.arxiv_2206_04021.algoStep` and `Equiv.Perm.omitCycleLength`.
- `Papers.arxiv_2206_04021.algoPeelReady_of_algoSeq_ne_zero_of_ne_neg_one`,
  `Papers.arxiv_2206_04021.algoSeq_strictMono_ell`,
  `Papers.arxiv_2206_04021.algoSeq_strictMono_ell_of_lt`,
  `Papers.arxiv_2206_04021.le_algoEll_of_algoPeelReady`,
  `Papers.arxiv_2206_04021.algoSeq_eq_zero_of_le`,
  `Papers.arxiv_2206_04021.algoSeq_add_one_eq_zero_of_le_index`,
  `Papers.arxiv_2206_04021.algoSeq_telescope`,
  `Papers.arxiv_2206_04021.algoSeq_telescope_of_seq`: structural invariants and telescoping
  decompositions of `Papers.arxiv_2206_04021.algoSeq`.

## Source correspondence

- `main.tex` (Section 3, lines 665–756):
  `Papers.arxiv_2206_04021.fixedPointNatCount_dvd_le`,
  `Papers.arxiv_2206_04021.sub_fixedPointNatCount_mul_nonneg`,
  `Papers.arxiv_2206_04021.shortest_cycle_peeling_summary`,
  `Papers.arxiv_2206_04021.algoPeelReady_of_perm`,
  `Papers.arxiv_2206_04021.algoStep_fixedPointNatCount_eq_omitCycleLength`,
  `Papers.arxiv_2206_04021.algoSeq_strictMono_ell`,
  `Papers.arxiv_2206_04021.algoSeq_eq_zero_of_le`,
  `Papers.arxiv_2206_04021.algoSeq_telescope`.
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section ObservationsAndBridge

/-- Under finite multiplicity, `Equiv.Perm.fixedPointNatCount` is monotone with respect to
divisibility: if `ℓ ∣ d`, then `σ.fixedPointNatCount ℓ ≤ σ.fixedPointNatCount d`. -/
theorem fixedPointNatCount_dvd_le {α : Type*} {σ : Perm α} (hmult : σ.HasFiniteMultiplicity)
    {ℓ d : ℕ+} (hdvd : ℓ ∣ d) :
    σ.fixedPointNatCount ℓ ≤ σ.fixedPointNatCount d := by
  apply Nat.cast_le (α := ℕ∞).mp
  rw [coe_fixedPointNatCount hmult ℓ, coe_fixedPointNatCount hmult d]
  exact fixedPointEncard_dvd_le σ hdvd

/-- Under finite multiplicity, the integer difference
`(σ.fixedPointNatCount (d * ℓ) : ℤ) - (σ.fixedPointNatCount ℓ : ℤ)` is nonnegative for every
`ℓ d : ℕ+`. -/
theorem sub_fixedPointNatCount_mul_nonneg {α : Type*} {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) (ℓ d : ℕ+) :
    0 ≤ (σ.fixedPointNatCount (d * ℓ) : ℤ) - (σ.fixedPointNatCount ℓ : ℤ) := by
  have hle : σ.fixedPointNatCount ℓ ≤ σ.fixedPointNatCount (d * ℓ) :=
    fixedPointNatCount_dvd_le hmult (dvd_mul_left ℓ d)
  omega

/-- Shortest-cycle peeling summary for a permutation `σ` of finite multiplicity: if `ℓ : ℕ+` is
the least positive integer with `0 < σ.fixedPointNatCount ℓ`, then `0 < σ.cycleNatCount ℓ`,
`σ.fixedPointNatCount ℓ = σ.cycleNatCount ℓ * ℓ`, the `ℓ`-cycle set `σ.minimalPeriodEqSet ℓ` has
cardinality `σ.cycleNatCount ℓ * ℓ` with complement `σ.omitCycleLengthSet ℓ`, and restricting
`σ` to `σ.omitCycleLength ℓ` zeroes out fixed points for `k ≤ ℓ`, subtracts `σ.cycleNatCount ℓ * ℓ`
on multiples `d * ℓ` (with the truncation-free additive identity
`(σ.omitCycleLength ℓ).fixedPointNatCount (d * ℓ) + σ.cycleNatCount ℓ * ℓ =
σ.fixedPointNatCount (d * ℓ)`), and preserves fixed points at non-multiples of `ℓ`. -/
theorem shortest_cycle_peeling_summary {α : Type*} {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) {ℓ : ℕ+}
    (hpos : 0 < σ.fixedPointNatCount ℓ)
    (hlt : ∀ m : ℕ+, m < ℓ → σ.fixedPointNatCount m = 0) :
    0 < σ.cycleNatCount ℓ ∧
      σ.fixedPointNatCount ℓ = σ.cycleNatCount ℓ * (ℓ : ℕ) ∧
      ((σ.cycleNatCount ℓ : ℤ) ∣ (σ.fixedPointNatCount ℓ : ℤ)) ∧
      (((ℓ : ℕ) : ℤ) ∣ (σ.fixedPointNatCount ℓ : ℤ)) ∧
      (σ.minimalPeriodEqSet ℓ).encard = ((σ.cycleNatCount ℓ * (ℓ : ℕ) : ℕ) : ℕ∞) ∧
      σ.omitCycleLengthSet ℓ = (σ.minimalPeriodEqSet ℓ)ᶜ ∧
      (∀ k : ℕ+, k ≤ ℓ → (σ.omitCycleLength ℓ).fixedPointNatCount k = 0) ∧
      (∀ d : ℕ+, (σ.omitCycleLength ℓ).fixedPointNatCount (d * ℓ) =
        σ.fixedPointNatCount (d * ℓ) - σ.cycleNatCount ℓ * (ℓ : ℕ)) ∧
      (∀ k : ℕ+, ¬ ((ℓ : ℕ) ∣ (k : ℕ)) →
        (σ.omitCycleLength ℓ).fixedPointNatCount k = σ.fixedPointNatCount k) ∧
      (∀ d : ℕ+, (σ.omitCycleLength ℓ).fixedPointNatCount (d * ℓ) +
        σ.cycleNatCount ℓ * (ℓ : ℕ) = σ.fixedPointNatCount (d * ℓ)) := by
  have hlt_enc : ∀ m : ℕ+, m < ℓ → σ.fixedPointEncard m = 0 := fun m hm ↦ by
    rw [← coe_fixedPointNatCount hmult m, hlt m hm, Nat.cast_zero]
  have hmul_enc := fixedPointEncard_eq_mul_cycleEncard_of_forall_lt_eq_zero σ hlt_enc
  have hmul_nat : σ.fixedPointNatCount ℓ = σ.cycleNatCount ℓ * (ℓ : ℕ) := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [coe_fixedPointNatCount hmult ℓ, hmul_enc, ← coe_cycleNatCount hmult ℓ, Nat.cast_mul,
      mul_comm]
  have hq_pos : 0 < σ.cycleNatCount ℓ := by
    by_contra hq0
    have h0 : σ.cycleNatCount ℓ = 0 := Nat.eq_zero_of_not_pos hq0
    rw [h0, zero_mul] at hmul_nat
    omega
  have hdvd_q : ((σ.cycleNatCount ℓ : ℤ) ∣ (σ.fixedPointNatCount ℓ : ℤ)) := by
    rw [hmul_nat, Nat.cast_mul]
    exact dvd_mul_right _ _
  have hdvd_l : (((ℓ : ℕ) : ℤ) ∣ (σ.fixedPointNatCount ℓ : ℤ)) := by
    rw [hmul_nat, Nat.cast_mul]
    exact dvd_mul_left _ _
  have hW : (σ.minimalPeriodEqSet ℓ).encard = ((σ.cycleNatCount ℓ * (ℓ : ℕ) : ℕ) : ℕ∞) := by
    rw [encard_minimalPeriodEqSet, ← coe_cycleNatCount hmult ℓ, Nat.cast_mul, mul_comm]
  have hY : σ.omitCycleLengthSet ℓ = (σ.minimalPeriodEqSet ℓ)ᶜ := by
    ext x
    rw [_root_.Set.mem_compl_iff, mem_omitCycleLengthSet_iff, mem_minimalPeriodEqSet_iff]
  have hle0 : ∀ k : ℕ+, k ≤ ℓ → (σ.omitCycleLength ℓ).fixedPointNatCount k = 0 := fun k hk ↦ by
    rw [fixedPointNatCount_def,
      fixedPointEncard_omitCycleLength_of_le_of_forall_lt_eq_zero σ hlt_enc hk, ENat.toNat_zero]
  have hd_sub : ∀ d : ℕ+, (σ.omitCycleLength ℓ).fixedPointNatCount (d * ℓ) =
      σ.fixedPointNatCount (d * ℓ) - σ.cycleNatCount ℓ * (ℓ : ℕ) := fun d ↦ by
    rw [fixedPointNatCount_omitCycleLength hmult ℓ (d * ℓ),
      ite_eq_left (by rw [PNat.mul_coe]; exact dvd_mul_left (ℓ : ℕ) (d : ℕ)), mul_comm (ℓ : ℕ)]
  have hndvd : ∀ k : ℕ+, ¬ ((ℓ : ℕ) ∣ (k : ℕ)) →
      (σ.omitCycleLength ℓ).fixedPointNatCount k = σ.fixedPointNatCount k := fun k hk ↦ by
    rw [fixedPointNatCount_omitCycleLength hmult ℓ k, ite_eq_right hk]
  have hd_add : ∀ d : ℕ+,
      (σ.omitCycleLength ℓ).fixedPointNatCount (d * ℓ) + σ.cycleNatCount ℓ * (ℓ : ℕ) =
        σ.fixedPointNatCount (d * ℓ) := fun d ↦ by
    rw [mul_comm (σ.cycleNatCount ℓ)]
    exact fixedPointNatCount_omitCycleLength_add_mul hmult (ℓ := ℓ) (k := d * ℓ)
      (by rw [PNat.mul_coe]; exact dvd_mul_left (ℓ : ℕ) (d : ℕ))
  exact ⟨hq_pos, hmul_nat, hdvd_q, hdvd_l, hW, hY, hle0, hd_sub, hndvd, hd_add⟩

/-- Whenever `σ.fixedPointNatCount` is nonzero at some `k : ℕ+`, the integer-valued function
`fun k ↦ (σ.fixedPointNatCount k : ℤ)` satisfies `Papers.arxiv_2206_04021.algoActive`. -/
theorem algoActive_of_perm {α : Type*} {σ : Perm α}
    (hne : ∃ k : ℕ+, 0 < σ.fixedPointNatCount k) :
    algoActive (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) := by
  rw [algoActive_iff]
  refine ⟨fun k ↦ Int.natCast_nonneg _, ?_⟩
  obtain ⟨k, hk⟩ := hne
  exact ⟨k, Int.natCast_pos.mpr hk⟩

/-- If `ℓ : ℕ+` is the least positive integer with `0 < σ.fixedPointNatCount ℓ`, then
`Papers.arxiv_2206_04021.algoEll` applied to `fun k ↦ (σ.fixedPointNatCount k : ℤ)` equals
`ℓ`. -/
theorem algoEll_of_perm {α : Type*} {σ : Perm α} {ℓ : ℕ+}
    (hpos : 0 < σ.fixedPointNatCount ℓ)
    (hlt : ∀ m : ℕ+, m < ℓ → σ.fixedPointNatCount m = 0)
    {hg : algoActive (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ))} :
    algoEll (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) hg = ℓ := by
  rw [algoEll_eq_iff]
  refine ⟨Int.natCast_pos.mpr hpos, fun m hm ↦ ?_⟩
  rw [hlt m hm, Nat.cast_zero]

/-- Under finite multiplicity, any permutation with a nonzero fixed-point count produces a
peel-ready function `fun k ↦ (σ.fixedPointNatCount k : ℤ)` for
`Papers.arxiv_2206_04021.algoStep`. -/
theorem algoPeelReady_of_perm {α : Type*} {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) (hne : ∃ k : ℕ+, 0 < σ.fixedPointNatCount k) :
    algoPeelReady (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) := by
  have hg := algoActive_of_perm hne
  set ℓ := algoEll (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) hg
  have hpos : 0 < σ.fixedPointNatCount ℓ := Int.natCast_pos.mp (algoEll_spec _ hg)
  have hlt : ∀ m : ℕ+, m < ℓ → σ.fixedPointNatCount m = 0 := fun m hm ↦
    Int.ofNat.inj (algoEll_minimal _ hg hm)
  have hsum := shortest_cycle_peeling_summary hmult hpos hlt
  rw [algoPeelReady_iff]
  exact ⟨hg, hsum.2.2.2.1, fun d ↦ sub_fixedPointNatCount_mul_nonneg hmult ℓ d⟩

/-- Under finite multiplicity, `Papers.arxiv_2206_04021.algoMult` on
`fun k ↦ (σ.fixedPointNatCount k : ℤ)` equals `σ.cycleNatCount ℓ` at the shortest positive
exponent `ℓ = Papers.arxiv_2206_04021.algoEll ...`, and is strictly positive. -/
theorem algoMult_of_perm {α : Type*} {σ : Perm α} (hmult : σ.HasFiniteMultiplicity)
    (hp : algoPeelReady (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ))) :
    (algoMult (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) hp : ℕ) =
        σ.cycleNatCount
          (algoEll (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) hp.active) ∧
      0 < σ.cycleNatCount
        (algoEll (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) hp.active) := by
  set g : ℕ+ → ℤ := fun k ↦ (σ.fixedPointNatCount k : ℤ)
  set ℓ := algoEll g hp.active
  have hpos : 0 < σ.fixedPointNatCount ℓ := Int.natCast_pos.mp (algoEll_spec g hp.active)
  have hlt : ∀ m : ℕ+, m < ℓ → σ.fixedPointNatCount m = 0 := fun m hm ↦
    Int.ofNat.inj (algoEll_minimal g hp.active hm)
  have hsum := shortest_cycle_peeling_summary hmult hpos hlt
  have hmul_algo := algoMult_mul_algoEll_eq g hp hp.active
  have hmul_eq : ((algoMult g hp : ℕ) : ℤ) * ((ℓ : ℕ) : ℤ) =
      ((σ.cycleNatCount ℓ : ℕ) : ℤ) * ((ℓ : ℕ) : ℤ) := by
    rw [hmul_algo]
    change (σ.fixedPointNatCount ℓ : ℤ) = _
    rw [hsum.2.1, Nat.cast_mul]
  have hℓ_ne : ((ℓ : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ℓ.ne_zero
  exact ⟨Int.ofNat.inj (mul_right_cancel₀ hℓ_ne hmul_eq), hsum.1⟩

/-- Under finite multiplicity, one step `Papers.arxiv_2206_04021.algoStep` on
`fun k ↦ (σ.fixedPointNatCount k : ℤ)` equals
`fun k ↦ ((σ.omitCycleLength ℓ).fixedPointNatCount k : ℤ)` for the shortest positive exponent
`ℓ = Papers.arxiv_2206_04021.algoEll ...`. -/
theorem algoStep_fixedPointNatCount_eq_omitCycleLength {α : Type*} {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity)
    (hg : algoActive (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ))) :
    algoStep (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) =
      fun k : ℕ+ ↦
        ((σ.omitCycleLength
          (algoEll (fun m : ℕ+ ↦ (σ.fixedPointNatCount m : ℤ)) hg)).fixedPointNatCount k : ℤ) := by
  set g : ℕ+ → ℤ := fun k ↦ (σ.fixedPointNatCount k : ℤ)
  set ℓ := algoEll g hg
  have hpos : 0 < σ.fixedPointNatCount ℓ := Int.natCast_pos.mp (algoEll_spec g hg)
  have hlt : ∀ m : ℕ+, m < ℓ → σ.fixedPointNatCount m = 0 := fun m hm ↦
    Int.ofNat.inj (algoEll_minimal g hg hm)
  have hsum := shortest_cycle_peeling_summary hmult hpos hlt
  have hp : algoPeelReady g := algoPeelReady_of_perm hmult ⟨ℓ, hpos⟩
  ext k
  rw [algoStep_of_algoPeelReady hp hg k, fixedPointNatCount_omitCycleLength hmult ℓ k]
  by_cases hdvd : (ℓ : ℕ) ∣ (k : ℕ)
  · rw [ite_eq_left hdvd, ite_eq_left hdvd]
    have hle : (ℓ : ℕ) * σ.cycleNatCount ℓ ≤ σ.fixedPointNatCount k := by
      rw [mul_comm, ← hsum.2.1]
      exact fixedPointNatCount_dvd_le hmult (PNat.dvd_iff.mpr hdvd)
    rw [Int.ofNat_sub hle]
    change (σ.fixedPointNatCount k : ℤ) - (σ.fixedPointNatCount ℓ : ℤ) =
      (σ.fixedPointNatCount k : ℤ) - ((ℓ : ℕ) * σ.cycleNatCount ℓ : ℕ)
    rw [hsum.2.1, mul_comm]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd]

/-- Explicit-exponent form of
`Papers.arxiv_2206_04021.algoStep_fixedPointNatCount_eq_omitCycleLength` when `ℓ` is the least
positive integer with `0 < σ.fixedPointNatCount ℓ`. -/
theorem algoStep_fixedPointNatCount_eq_omitCycleLength_of_ell {α : Type*} {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) {ℓ : ℕ+}
    (hpos : 0 < σ.fixedPointNatCount ℓ)
    (hlt : ∀ m : ℕ+, m < ℓ → σ.fixedPointNatCount m = 0) :
    algoStep (fun k : ℕ+ ↦ (σ.fixedPointNatCount k : ℤ)) =
      fun k : ℕ+ ↦ ((σ.omitCycleLength ℓ).fixedPointNatCount k : ℤ) := by
  have hg := algoActive_of_perm ⟨ℓ, hpos⟩
  rw [algoStep_fixedPointNatCount_eq_omitCycleLength hmult hg, algoEll_of_perm hpos hlt]

end ObservationsAndBridge

section StructuralInvariants

/-- If step `j` of `Papers.arxiv_2206_04021.algoSeq` is nonzero and step `j + 1` is not
identically `-1`, then step `j` must be peel-ready
(`Papers.arxiv_2206_04021.algoPeelReady (Papers.arxiv_2206_04021.algoSeq f j)`). -/
theorem algoPeelReady_of_algoSeq_ne_zero_of_ne_neg_one {f : ℕ+ → ℤ} {j : ℕ+}
    (hzero : algoSeq f j ≠ fun _ ↦ 0) (hneg : algoSeq f (j + 1) ≠ fun _ ↦ -1) :
    algoPeelReady (algoSeq f j) := by
  have hnonneg : ∀ k : ℕ+, 0 ≤ algoSeq f j k := by
    intro k
    by_contra hk
    push Not at hk
    exact hneg (by rw [algoSeq_add_one, algoStep_of_exists_neg ⟨k, hk⟩])
  have hpos_ex : ∃ k : ℕ+, 0 < algoSeq f j k := by
    by_contra hno
    push Not at hno
    exact hzero (funext fun k ↦ le_antisymm (hno k) (hnonneg k))
  have hg : algoActive (algoSeq f j) := (algoActive_iff).mpr ⟨hnonneg, hpos_ex⟩
  have hdvd : ((algoEll (algoSeq f j) hg : ℕ) : ℤ) ∣ algoSeq f j (algoEll (algoSeq f j) hg) := by
    by_contra hnd
    exact hneg (by rw [algoSeq_add_one, algoStep_of_not_dvd hg hnd])
  have hmono : ∀ d : ℕ+,
      0 ≤ algoSeq f j (d * algoEll (algoSeq f j) hg) - algoSeq f j (algoEll (algoSeq f j) hg) := by
    by_contra hnm
    push Not at hnm
    exact hneg (by rw [algoSeq_add_one, algoStep_of_exists_sub_neg hg hnm])
  exact (algoPeelReady_iff).mpr ⟨hg, hdvd, hmono⟩

/-- If step `j` is peel-ready and step `j + 1` is active, then the peeled cycle lengths
`Papers.arxiv_2206_04021.algoEll` strictly increase:
`algoEll (algoSeq f j) hj < algoEll (algoSeq f (j + 1)) hj'`. -/
theorem algoSeq_strictMono_ell {f : ℕ+ → ℤ} {j : ℕ+}
    {hj : algoActive (algoSeq f j)} (hp : algoPeelReady (algoSeq f j))
    (hj' : algoActive (algoSeq f (j + 1))) :
    algoEll (algoSeq f j) hj < algoEll (algoSeq f (j + 1)) hj' := by
  by_contra hle
  push Not at hle
  have hpos := algoEll_spec (algoSeq f (j + 1)) hj'
  have hstep : algoSeq f (j + 1) (algoEll (algoSeq f (j + 1)) hj') =
      algoStep (algoSeq f j) (algoEll (algoSeq f (j + 1)) hj') :=
    congrFun (algoSeq_add_one f j) _
  rw [hstep, algoStep_peel_le_eq_zero hp hle] at hpos
  exact lt_irrefl 0 hpos

/-- Strict monotonicity of `Papers.arxiv_2206_04021.algoEll` across arbitrary indices
`i₁ < i₂ ≤ n` whenever all steps strictly before `n` are peel-ready. -/
theorem algoSeq_strictMono_ell_of_lt {f : ℕ+ → ℤ} {n : ℕ+}
    (hpeel : ∀ i : ℕ+, i < n → algoPeelReady (algoSeq f i))
    {i₁ i₂ : ℕ+} (h12 : i₁ < i₂) (hi₂ : i₂ ≤ n)
    {h₁ : algoActive (algoSeq f i₁)} {h₂ : algoActive (algoSeq f i₂)} :
    algoEll (algoSeq f i₁) h₁ < algoEll (algoSeq f i₂) h₂ := by
  have hchain : ∀ d : ℕ, ∀ i : ℕ+, i + d.succPNat ≤ n →
      ∀ h_i : algoActive (algoSeq f i),
      ∀ h_id : algoActive (algoSeq f (i + d.succPNat)),
        algoEll (algoSeq f i) h_i < algoEll (algoSeq f (i + d.succPNat)) h_id := by
    intro d
    induction d with
    | zero =>
      intro i hi h_i h_i1
      have hlt_n : i < n := lt_of_lt_of_le (PNat.lt_add_right i 1) hi
      exact algoSeq_strictMono_ell (hpeel i hlt_n) h_i1
    | succ d ih =>
      intro i hi h_i h_id
      let mid : ℕ+ := i + d.succPNat
      have heq : mid + 1 = i + (d + 1).succPNat := by
        apply PNat.coe_inj.mp
        simp only [mid, PNat.add_coe, PNat.one_coe, Nat.succPNat_coe]
        omega
      have hmid_lt : mid < n :=
        lt_of_lt_of_le (heq ▸ PNat.lt_add_right mid 1) hi
      have hmid_active : algoActive (algoSeq f mid) := (hpeel mid hmid_lt).active
      have hstep1 := ih i hmid_lt.le h_i hmid_active
      have hstep2 : algoEll (algoSeq f mid) hmid_active <
          algoEll (algoSeq f (i + (d + 1).succPNat)) h_id := by
        revert h_id
        rw [← heq]
        intro h_id'
        exact algoSeq_strictMono_ell (hpeel mid hmid_lt) h_id'
      exact hstep1.trans hstep2
  have hd_pos : 0 < (i₂ : ℕ) - (i₁ : ℕ) := Nat.sub_pos_of_lt h12
  let d : ℕ := ((i₂ : ℕ) - (i₁ : ℕ)) - 1
  have hi₂_eq : i₁ + d.succPNat = i₂ := by
    apply PNat.coe_inj.mp
    rw [PNat.add_coe, Nat.succPNat_coe]
    have hlt : (i₁ : ℕ) < (i₂ : ℕ) := h12
    omega
  revert h₂
  rw [← hi₂_eq]
  intro h₂'
  exact hchain d i₁ (hi₂_eq.symm ▸ hi₂) h₁ h₂'

/-- If all steps strictly before `j` are peel-ready and step `j` is active, then
`j ≤ Papers.arxiv_2206_04021.algoEll (Papers.arxiv_2206_04021.algoSeq f j) hj`. -/
theorem le_algoEll_of_algoPeelReady {f : ℕ+ → ℤ} {j : ℕ+}
    (hpeel : ∀ i : ℕ+, i < j → algoPeelReady (algoSeq f i))
    (hj : algoActive (algoSeq f j)) :
    j ≤ algoEll (algoSeq f j) hj := by
  induction j using PNat.recOn with
  | one => exact (algoEll (algoSeq f 1) hj).pos
  | succ m ih =>
    have hm_lt : m < m + 1 := PNat.lt_add_right m 1
    have hp_m : algoPeelReady (algoSeq f m) := hpeel m hm_lt
    have hm_le := ih (fun i hi ↦ hpeel i (hi.trans hm_lt)) hp_m.active
    have hlt := algoSeq_strictMono_ell (hj := hp_m.active) hp_m hj
    exact PNat.add_one_le_iff.mpr (lt_of_le_of_lt hm_le hlt)

/-- After a peel-ready step `j`, `Papers.arxiv_2206_04021.algoSeq f (j + 1) k = 0` for all
`k ≤ Papers.arxiv_2206_04021.algoEll (Papers.arxiv_2206_04021.algoSeq f j) hj`. -/
theorem algoSeq_eq_zero_of_le {f : ℕ+ → ℤ} {j : ℕ+}
    {hj : algoActive (algoSeq f j)} (hp : algoPeelReady (algoSeq f j))
    {k : ℕ+} (hk : k ≤ algoEll (algoSeq f j) hj) :
    algoSeq f (j + 1) k = 0 := by
  rw [algoSeq_add_one]
  exact algoStep_peel_le_eq_zero hp hk

/-- If steps `1 ≤ i ≤ j` are all peel-ready, then
`Papers.arxiv_2206_04021.algoSeq f (j + 1) k = 0` for all `k ≤ j`. -/
theorem algoSeq_add_one_eq_zero_of_le_index {f : ℕ+ → ℤ} {j : ℕ+}
    (hpeel : ∀ i : ℕ+, i ≤ j → algoPeelReady (algoSeq f i))
    {k : ℕ+} (hk : k ≤ j) :
    algoSeq f (j + 1) k = 0 := by
  have hpj := hpeel j le_rfl
  have hj_le : j ≤ algoEll (algoSeq f j) hpj.active :=
    le_algoEll_of_algoPeelReady (fun i hi ↦ hpeel i hi.le) hpj.active
  exact algoSeq_eq_zero_of_le hpj (hk.trans hj_le)

/-- Telescoping decomposition across `n` consecutive peel-ready steps: for every `k : ℕ+`,
`f k` equals `Papers.arxiv_2206_04021.algoSeq f (n + 1) k` plus the sum of peeled cycle-length
contributions `q_i * ℓ_i` over those indices `i ∈ [1, n]` for which `ℓ_i ∣ k`. -/
theorem algoSeq_telescope {f : ℕ+ → ℤ} {n : ℕ+}
    (hpeel : ∀ i : ℕ+, i ≤ n → algoPeelReady (algoSeq f i)) (k : ℕ+) :
    f k = algoSeq f (n + 1) k +
      ∑ i ∈ (Finset.Icc (1 : ℕ+) n).attach,
        if (algoEll (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) ∣ (k : ℕ)
        then
          ((algoMult (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2) : ℕ) : ℤ) *
            ((algoEll (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) : ℤ)
        else 0 := by
  induction n using PNat.recOn with
  | one =>
    have h1 : (Finset.Icc (1 : ℕ+) 1).attach =
        {⟨(1 : ℕ+), Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact le_antisymm (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hi).1
    rw [h1, Finset.sum_singleton]
    have hp1 := hpeel 1 le_rfl
    have h1_eq : algoSeq f 1 k = f k := congrFun (algoSeq_one f) k
    have h2_eq : algoSeq f (1 + 1) k = algoStep (algoSeq f 1) k :=
      congrFun (algoSeq_add_one f 1) k
    rw [h2_eq, algoStep_of_algoPeelReady_eq_sub_algoMult hp1 hp1.active k, h1_eq]
    split_ifs <;> ring
  | succ m ih =>
    have hm_peel : ∀ i : ℕ+, i ≤ m → algoPeelReady (algoSeq f i) := fun i hi ↦
      hpeel i (hi.trans (PNat.lt_add_right m 1).le)
    have hih := ih hm_peel
    have hIcc : Finset.Icc (1 : ℕ+) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ+) m) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨h1, hm1⟩
        rcases lt_or_eq_of_le hm1 with hlt | heq
        · exact Or.inr ⟨h1, PNat.lt_add_one_iff.mp hlt⟩
        · exact Or.inl heq
      · rintro (rfl | ⟨h1, hm⟩)
        · exact ⟨bot_le, le_rfl⟩
        · exact ⟨h1, hm.trans (PNat.lt_add_right m 1).le⟩
    have hnotMem : m + 1 ∉ Finset.Icc (1 : ℕ+) m := by
      rw [Finset.mem_Icc]
      rintro ⟨_, hle⟩
      exact (PNat.lt_add_right m 1).not_ge hle
    let g : ℕ+ → ℤ := fun i ↦
      if hi : i ≤ m + 1 then
        if (algoEll (algoSeq f i) (hpeel i hi).active : ℕ) ∣ (k : ℕ) then
          ((algoMult (algoSeq f i) (hpeel i hi) : ℕ) : ℤ) *
            ((algoEll (algoSeq f i) (hpeel i hi).active : ℕ) : ℤ)
        else 0
      else 0
    have lhs_eq :
        (∑ i ∈ (Finset.Icc (1 : ℕ+) (m + 1)).attach,
          if (algoEll (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) ∣
              (k : ℕ)
          then
            ((algoMult (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2) : ℕ) : ℤ) *
              ((algoEll (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) : ℤ)
          else 0) =
        ∑ i ∈ Finset.Icc (1 : ℕ+) (m + 1), g i := by
      rw [← Finset.sum_attach (Finset.Icc (1 : ℕ+) (m + 1)) g]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [g, dite_eq_left (Finset.mem_Icc.mp i.2).2]
    have rhs_eq :
        (∑ i ∈ (Finset.Icc (1 : ℕ+) m).attach,
          if (algoEll (algoSeq f i.1) (hm_peel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) ∣
              (k : ℕ)
          then
            ((algoMult (algoSeq f i.1) (hm_peel i.1 (Finset.mem_Icc.mp i.2).2) : ℕ) : ℤ) *
              ((algoEll (algoSeq f i.1)
                (hm_peel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) : ℤ)
          else 0) =
        ∑ i ∈ Finset.Icc (1 : ℕ+) m, g i := by
      rw [← Finset.sum_attach (Finset.Icc (1 : ℕ+) m) g]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 ≤ m + 1 := (Finset.mem_Icc.mp i.2).2.trans (PNat.lt_add_right m 1).le
      simp only [g, dite_eq_left hi]
    have hsum_eq :
        (∑ i ∈ (Finset.Icc (1 : ℕ+) (m + 1)).attach,
          if (algoEll (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) ∣
              (k : ℕ)
          then
            ((algoMult (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2) : ℕ) : ℤ) *
              ((algoEll (algoSeq f i.1) (hpeel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) : ℤ)
          else 0) =
        g (m + 1) +
          ∑ i ∈ (Finset.Icc (1 : ℕ+) m).attach,
            if (algoEll (algoSeq f i.1) (hm_peel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) ∣
                (k : ℕ)
            then
              ((algoMult (algoSeq f i.1) (hm_peel i.1 (Finset.mem_Icc.mp i.2).2) : ℕ) : ℤ) *
                ((algoEll (algoSeq f i.1)
                  (hm_peel i.1 (Finset.mem_Icc.mp i.2).2).active : ℕ) : ℤ)
            else 0 := by
      rw [lhs_eq, rhs_eq, hIcc, Finset.sum_insert hnotMem]
    rw [hsum_eq]
    have hp_next := hpeel (m + 1) le_rfl
    have hstep := algoStep_of_algoPeelReady_eq_sub_algoMult hp_next hp_next.active k
    rw [← algoSeq_add_one f (m + 1)] at hstep
    rw [hih, hstep]
    simp only [g, dite_eq_left (le_refl (m + 1))]
    split_ifs <;> ring

/-- Telescoping decomposition of `Papers.arxiv_2206_04021.algoSeq_telescope` rewritten in terms
of explicit sequences `ℓ q : ℕ+ → ℕ+` equal to `Papers.arxiv_2206_04021.algoEll` and
`Papers.arxiv_2206_04021.algoMult` on `Finset.Icc (1 : ℕ+) n`. -/
theorem algoSeq_telescope_of_seq {f : ℕ+ → ℤ} {n : ℕ+}
    (hpeel : ∀ i : ℕ+, i ≤ n → algoPeelReady (algoSeq f i))
    {ℓ q : ℕ+ → ℕ+}
    (hℓ : ∀ i : ℕ+, ∀ hi : i ≤ n, ℓ i = algoEll (algoSeq f i) (hpeel i hi).active)
    (hq : ∀ i : ℕ+, ∀ hi : i ≤ n, q i = algoMult (algoSeq f i) (hpeel i hi))
    (k : ℕ+) :
    f k = algoSeq f (n + 1) k +
      ∑ i ∈ Finset.Icc (1 : ℕ+) n,
        if (ℓ i : ℕ) ∣ (k : ℕ) then ((q i : ℕ) : ℤ) * ((ℓ i : ℕ) : ℤ) else 0 := by
  rw [algoSeq_telescope hpeel k]
  congr 1
  rw [← Finset.sum_attach (Finset.Icc (1 : ℕ+) n)
    (fun i ↦ if (ℓ i : ℕ) ∣ (k : ℕ) then ((q i : ℕ) : ℤ) * ((ℓ i : ℕ) : ℤ) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (Finset.mem_Icc.mp i.2).2
  rw [← hℓ i.1 hi, ← hq i.1 hi]

end StructuralInvariants

end Papers.arxiv_2206_04021
