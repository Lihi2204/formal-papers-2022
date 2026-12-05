module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro,
   "Antichain Codes", arXiv:2212.08406v1 (2022-12-16), https://arxiv.org/abs/2212.08406v1.
   Copyright (c) 2022 the authors, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_08406.Defs

import Papers.arxiv_2212_08406.BCH

/-!
# Optimality of Antichain Code Bounds via BCH Codes and Symmetric-Difference Shifts

Formalizes the optimality construction showing that the upper bound
$|A| = O_r(2^n n^{-r - 1/2})$ for antichain distance-$(2r + 1)$ codes in $2^{[n]}$ is tight up
to multiplicative constants depending only on $r$:

1. **Averaging symmetric-difference shift**
   (`Papers.«arxiv-2212.08406».exists_image_symmDiff_inter_powersetCard_ge`):
   by double counting over all $2^{|\alpha|}$ shifts $x \in 2^\alpha$, any family
   $B \subseteq 2^\alpha$ admits a translate $B \triangle x = \{b \triangle x : b \in B\}$
   intersecting the $k$-th layer $\binom{\alpha}{k}$ in at least
   $|B| \binom{|\alpha|}{k} / 2^{|\alpha|}$ sets.
2. **BCH-based antichain distance-$(2r + 1)$ codes**:
   intersecting a shifted binary narrow-sense BCH distance-$(2r + 1)$ code from
   `Papers.«arxiv-2212.08406».exists_bch_distCode_finset` with the middle layer
   `powersetCard (n / 2) univ` yields an antichain distance-$(2r + 1)$ code $A \subseteq 2^{[n]}$
   satisfying $\binom{n}{\lfloor n/2 \rfloor} \le (2n)^r |A|$ for every $n \ge 1$ and
   $r \in \mathbb{N}$.
3. **Asymptotic and concrete optimality witnesses**:
   combining the middle-layer binomial lower bound
   `Papers.«arxiv-2212.08406».two_pow_div_sqrt_le_choose_middle` with the BCH shift bound gives
   explicit $\Omega_r(2^n n^{-r - 1/2})$ lower bounds for both antichain distance-$(2r + 1)$ codes
   and `Papers.«arxiv-2212.08406».maxAntichainCodeCard n (2 * r + 1)` (including the
   `Asymptotics.IsBigO` formulation at `Filter.atTop`), together with concrete non-vacuity
   witnesses on `Fin 7` at `r = 1`.

## Main declarations

* `Papers.«arxiv-2212.08406».exists_image_symmDiff_inter_powersetCard_ge`: averaging shift lemma
  into `powersetCard k univ`.
* `Papers.«arxiv-2212.08406».exists_antichain_isDistCode_card_ge`: existence of an antichain
  distance-$(2r + 1)$ code in `Finset (Fin n)` satisfying `n.choose (n / 2) ≤ (2 * n) ^ r * #A`
  for all `n ≥ 1`.
* `Papers.«arxiv-2212.08406».choose_middle_le_mul_maxAntichainCodeCard`: natural-number lower
  bound `n.choose (n / 2) ≤ (2 * n) ^ r * maxAntichainCodeCard n (2 * r + 1)`.
* `Papers.«arxiv-2212.08406».antichain_isDistCode_lower_bound`: uniform constant `c > 0`
  witnessing `c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤ (#A : ℝ)` for all `n ≥ 1`.
* `Papers.«arxiv-2212.08406».maxAntichainCodeCard_lower_bound`: uniform constant `c > 0`
  witnessing
  `c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤ (maxAntichainCodeCard n (2 * r + 1) : ℝ)`
  for all `n ≥ 1`.
* `Papers.«arxiv-2212.08406».two_pow_mul_rpow_isBigO_maxAntichainCodeCard`: asymptotic tightness
  statement `(fun n ↦ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) =O[Filter.atTop] ...`.
* `Papers.«arxiv-2212.08406».antichain_isDistCode_fin_seven_witness`,
  `Papers.«arxiv-2212.08406».fanoFinSeven`, `Papers.«arxiv-2212.08406».fanoFinSeven_def`,
  `Papers.«arxiv-2212.08406».isAntichain_fanoFinSeven`,
  `Papers.«arxiv-2212.08406».isDistCode_fanoFinSeven`: concrete non-vacuity witnesses on `Fin 7`
  (`r = 1`).

## Source correspondence

From `Temp_Antichains.tex` (`arXiv:2212.08406`, line 117):

* Section 1 (optimality of `\label{thm:main}`): existence of a distance-$(2r + 1)$ code via
  BCH codes (`Papers.«arxiv-2212.08406».exists_bch_distCode_finset`) and symmetric-difference
  averaging into the middle layer
  (`Papers.«arxiv-2212.08406».exists_image_symmDiff_inter_powersetCard_ge`,
  `Papers.«arxiv-2212.08406».exists_antichain_isDistCode_card_ge`,
  `Papers.«arxiv-2212.08406».antichain_isDistCode_lower_bound`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_lower_bound`,
  `Papers.«arxiv-2212.08406».two_pow_mul_rpow_isBigO_maxAntichainCodeCard`).
-/

public section

namespace Papers.arxiv_2212_08406

open Finset

section AveragingShift

/-- Averaging symmetric-difference shift into the `k`-th layer: for any finite set family `B`
on a finite ground type `α` and any `k : ℕ`, there exists `x : Finset α` whose shifted family
intersects `powersetCard k univ` in at least `#B * (Fintype.card α).choose k / 2 ^ Fintype.card α`
sets. -/
theorem exists_image_symmDiff_inter_powersetCard_ge {α : Type*} [Fintype α] [DecidableEq α]
    {B : Finset (Finset α)} (k : ℕ) :
    ∃ x : Finset α,
      #B * (Fintype.card α).choose k ≤
        2 ^ Fintype.card α * #(B.image (symmDiff x) ∩ powersetCard k univ) := by
  let f : Finset α → ℕ := fun x ↦ #(B.image (symmDiff x) ∩ powersetCard k univ)
  have hsymm_inj : ∀ y : Finset α, Function.Injective (symmDiff y) := by
    intro y a b hab
    ext z
    have hz : z ∈ symmDiff y a ↔ z ∈ symmDiff y b := by rw [hab]
    simp only [mem_symmDiff] at hz
    tauto
  have hsum : ∑ x : Finset α, f x = #B * (Fintype.card α).choose k := by
    calc
      ∑ x : Finset α, f x
          = ∑ x : Finset α,
              ∑ y ∈ powersetCard k (univ : Finset α),
                if y ∈ B.image (symmDiff x) then 1 else 0 := by
            refine sum_congr rfl fun x _ ↦ ?_
            dsimp only [f]
            rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      _ = ∑ y ∈ powersetCard k (univ : Finset α),
            ∑ x : Finset α, if y ∈ B.image (symmDiff x) then 1 else 0 := sum_comm
      _ = ∑ y ∈ powersetCard k (univ : Finset α),
            ∑ x : Finset α, if x ∈ B.image (symmDiff y) then 1 else 0 := by
          refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
          have hiff : y ∈ B.image (symmDiff x) ↔ x ∈ B.image (symmDiff y) := by
            simp only [mem_image]
            constructor
            · rintro ⟨b, hb, hbx⟩
              refine ⟨b, hb, ?_⟩
              ext z
              have hz : z ∈ symmDiff x b ↔ z ∈ y := by rw [hbx]
              simp only [mem_symmDiff] at hz ⊢
              tauto
            · rintro ⟨b, hb, hby⟩
              refine ⟨b, hb, ?_⟩
              ext z
              have hz : z ∈ symmDiff y b ↔ z ∈ x := by rw [hby]
              simp only [mem_symmDiff] at hz ⊢
              tauto
          simp only [hiff]
      _ = ∑ _y ∈ powersetCard k (univ : Finset α), #B := by
          refine sum_congr rfl fun y _ ↦ ?_
          rw [← card_filter, filter_mem_eq_inter, univ_inter,
            card_image_of_injective _ (hsymm_inj y)]
      _ = #(powersetCard k (univ : Finset α)) * #B := by rw [sum_const, smul_eq_mul]
      _ = #B * (Fintype.card α).choose k := by
          rw [card_powersetCard, card_univ, mul_comm]
  obtain ⟨x, _, hx_max⟩ := exists_max_image (univ : Finset (Finset α)) f univ_nonempty
  refine ⟨x, ?_⟩
  calc
    #B * (Fintype.card α).choose k = ∑ y ∈ (univ : Finset (Finset α)), f y := hsum.symm
    _ ≤ ∑ _y ∈ (univ : Finset (Finset α)), f x := sum_le_sum fun y hy ↦ hx_max y hy
    _ = #(univ : Finset (Finset α)) * f x := by rw [sum_const, smul_eq_mul]
    _ = 2 ^ Fintype.card α * f x := by rw [card_univ, Fintype.card_finset]

end AveragingShift

section LowerBounds

/-- For every `n ≥ 1` and `r : ℕ`, there exists an antichain distance-`(2 * r + 1)` code
`A : Finset (Finset (Fin n))` satisfying `n.choose (n / 2) ≤ (2 * n) ^ r * #A`. -/
theorem exists_antichain_isDistCode_card_ge {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∃ A : Finset (Finset (Fin n)),
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧ IsDistCode (2 * r + 1) A ∧
        n.choose (n / 2) ≤ (2 * n) ^ r * #A := by
  obtain ⟨B, hB_pair, hB_card⟩ := exists_bch_distCode_finset hn r
  have hB_dist : IsDistCode (2 * r + 1) B :=
    isDistCode_iff.mpr fun x hx y hy hxy ↦ hB_pair hx hy hxy
  obtain ⟨x, hx⟩ := exists_image_symmDiff_inter_powersetCard_ge (B := B) (n / 2)
  rw [Fintype.card_fin] at hx
  let A : Finset (Finset (Fin n)) := B.image (symmDiff x) ∩ powersetCard (n / 2) univ
  have hAnti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    have hM : IsAntichain (· ⊆ ·)
        ((powersetCard (n / 2) (univ : Finset (Fin n))) : Set (Finset (Fin n))) :=
      (Set.sized_powersetCard (univ : Finset (Fin n)) (n / 2)).isAntichain
    exact hM.subset (coe_subset.mpr inter_subset_right)
  have hDist : IsDistCode (2 * r + 1) A :=
    (hB_dist.image_symmDiff x).subset inter_subset_left
  have hB_pos : 0 < #B := by
    by_contra h0
    have hBe : #B = 0 := by omega
    rw [hBe, mul_zero] at hB_card
    have h2 : 0 < 2 ^ n := pow_pos (by decide) n
    omega
  have hmul : #B * n.choose (n / 2) ≤ #B * ((2 * n) ^ r * #A) := by
    calc
      #B * n.choose (n / 2) ≤ 2 ^ n * #A := hx
      _ ≤ ((2 * n) ^ r * #B) * #A := Nat.mul_le_mul_right #A hB_card
      _ = #B * ((2 * n) ^ r * #A) := by ring
  exact ⟨A, hAnti, hDist, Nat.le_of_mul_le_mul_left hmul hB_pos⟩

/-- Natural-number lower bound on `Papers.«arxiv-2212.08406».maxAntichainCodeCard`: for every
`n ≥ 1` and `r : ℕ`, `n.choose (n / 2) ≤ (2 * n) ^ r * maxAntichainCodeCard n (2 * r + 1)`. -/
theorem choose_middle_le_mul_maxAntichainCodeCard {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    n.choose (n / 2) ≤ (2 * n) ^ r * maxAntichainCodeCard n (2 * r + 1) := by
  obtain ⟨A, hAnti, hDist, hcard⟩ := exists_antichain_isDistCode_card_ge hn r
  exact hcard.trans (Nat.mul_le_mul_left _ (card_le_maxAntichainCodeCard_fin hAnti hDist))

private lemma inv_mul_two_pow_mul_rpow_le_of_choose_le {n r m : ℕ} (hn : 1 ≤ n)
    (hm : n.choose (n / 2) ≤ (2 * n) ^ r * m) :
    (4 * (2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤ (m : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h4n : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by linarith
    calc
      Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h4n
      _ = Real.sqrt (2 ^ 2 * (n : ℝ)) := by norm_num
      _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hmid : (2 : ℝ) ^ n / (2 * Real.sqrt ((n : ℝ) + 1)) ≤ (n.choose (n / 2) : ℝ) :=
    two_pow_div_sqrt_le_choose_middle hn
  have hdiv_le :
      (2 : ℝ) ^ n / (4 * Real.sqrt (n : ℝ)) ≤ (2 : ℝ) ^ n / (2 * Real.sqrt ((n : ℝ) + 1)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith
  have hm_real : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ r * (n : ℝ) ^ r * (m : ℝ) := by
    have hcast : (n.choose (n / 2) : ℝ) ≤ ((2 * n) ^ r * m : ℕ) := by exact_mod_cast hm
    push_cast at hcast
    calc
      (n.choose (n / 2) : ℝ) ≤ (2 * (n : ℝ)) ^ r * (m : ℝ) := hcast
      _ = (2 : ℝ) ^ r * (n : ℝ) ^ r * (m : ℝ) := by rw [mul_pow]
  have hcomb : (2 : ℝ) ^ n / (4 * Real.sqrt (n : ℝ)) ≤ (2 : ℝ) ^ r * (n : ℝ) ^ r * (m : ℝ) :=
    hdiv_le.trans (hmid.trans hm_real)
  have hrpow : (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) = ((n : ℝ) ^ r * Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_add hn_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hrpow]
  have hdiv_m :
      ((2 : ℝ) ^ n / (4 * Real.sqrt (n : ℝ))) / ((2 : ℝ) ^ r * (n : ℝ) ^ r) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq :
      (4 * (2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ n * ((n : ℝ) ^ r * Real.sqrt (n : ℝ))⁻¹) =
        ((2 : ℝ) ^ n / (4 * Real.sqrt (n : ℝ))) / ((2 : ℝ) ^ r * (n : ℝ) ^ r) := by
    field_simp
  exact heq ▸ hdiv_m

/-- For every `r : ℕ`, there exists `c > 0` such that for all `n ≥ 1`, there is an antichain
distance-`(2 * r + 1)` code `A : Finset (Finset (Fin n))` satisfying
`c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤ (#A : ℝ)`. -/
theorem antichain_isDistCode_lower_bound (r : ℕ) :
    ∃ c > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∃ A : Finset (Finset (Fin n)),
        IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧ IsDistCode (2 * r + 1) A ∧
          c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤ (#A : ℝ) := by
  refine ⟨(4 * (2 : ℝ) ^ r)⁻¹, by positivity, fun {n} hn ↦ ?_⟩
  obtain ⟨A, hAnti, hDist, hcard⟩ := exists_antichain_isDistCode_card_ge hn r
  exact ⟨A, hAnti, hDist, inv_mul_two_pow_mul_rpow_le_of_choose_le hn hcard⟩

/-- Sharp lower bound on `Papers.«arxiv-2212.08406».maxAntichainCodeCard`: for every `r : ℕ`,
there exists `c > 0` such that for all `n ≥ 1`,
`c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤ (maxAntichainCodeCard n (2 * r + 1) : ℝ)`.
-/
theorem maxAntichainCodeCard_lower_bound (r : ℕ) :
    ∃ c > 0, ∀ {n : ℕ}, 1 ≤ n →
      c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤
        (maxAntichainCodeCard n (2 * r + 1) : ℝ) := by
  refine ⟨(4 * (2 : ℝ) ^ r)⁻¹, by positivity, fun {n} hn ↦ ?_⟩
  exact inv_mul_two_pow_mul_rpow_le_of_choose_le hn
    (choose_middle_le_mul_maxAntichainCodeCard hn r)

/-- Asymptotic optimality of the upper bound on `Papers.«arxiv-2212.08406».maxAntichainCodeCard`:
for every `r : ℕ`, `(2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))` is
`O(maxAntichainCodeCard n (2 * r + 1))` as `n → ∞`. -/
theorem two_pow_mul_rpow_isBigO_maxAntichainCodeCard (r : ℕ) :
    (fun n : ℕ ↦ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) =O[Filter.atTop]
      fun n : ℕ ↦ (maxAntichainCodeCard n (2 * r + 1) : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := maxAntichainCodeCard_lower_bound r
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hf_nonneg : 0 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by positivity
  have hg_nonneg : 0 ≤ (maxAntichainCodeCard n (2 * r + 1) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg]
  have hle :
      c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) ≤
        (maxAntichainCodeCard n (2 * r + 1) : ℝ) := hbound hn
  calc
    (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))
        = c⁻¹ * (c * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * (maxAntichainCodeCard n (2 * r + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)

end LowerBounds

section Witnesses

/-- Concrete non-vacuity witness on `Fin 7` (`r = 1`) from the BCH-shift construction: there
exists an antichain distance-`3` code `A : Finset (Finset (Fin 7))` satisfying `35 ≤ 14 * #A`
and `3 ≤ #A`. -/
theorem antichain_isDistCode_fin_seven_witness :
    ∃ A : Finset (Finset (Fin 7)),
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 7))) ∧ IsDistCode 3 A ∧
        35 ≤ 14 * #A ∧ 3 ≤ #A := by
  obtain ⟨A, hAnti, hDist, hcard⟩ := exists_antichain_isDistCode_card_ge (n := 7) (by omega) 1
  have hchoose : Nat.choose 7 3 = 35 := by decide
  have h35 : 35 ≤ 14 * #A := by simpa [hchoose] using hcard
  exact ⟨A, hAnti, hDist, h35, by omega⟩

/-- The 7-line Fano plane in `Fin 7`, realized as the cyclic translates of `{0, 1, 3}` modulo
`7`. -/
def fanoFinSeven : Finset (Finset (Fin 7)) :=
  (univ : Finset (Fin 7)).image fun i ↦ {i, i + 1, i + 3}

/-- Definitional unfolding of `Papers.«arxiv-2212.08406».fanoFinSeven`. -/
theorem fanoFinSeven_def :
    fanoFinSeven = (univ : Finset (Fin 7)).image fun i ↦ ({i, i + 1, i + 3} : Finset (Fin 7)) := by
  rfl

/-- Every block of `Papers.«arxiv-2212.08406».fanoFinSeven` has cardinality `3`, so `fanoFinSeven`
is an antichain. -/
theorem isAntichain_fanoFinSeven :
    IsAntichain (· ⊆ ·) (fanoFinSeven : Set (Finset (Fin 7))) := by
  have hsub : fanoFinSeven ⊆ powersetCard 3 (univ : Finset (Fin 7)) := by
    intro s hs
    rw [fanoFinSeven_def] at hs
    rcases mem_image.mp hs with ⟨i, _, rfl⟩
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    fin_cases i <;> decide
  have hM : IsAntichain (· ⊆ ·)
      ((powersetCard 3 (univ : Finset (Fin 7))) : Set (Finset (Fin 7))) :=
    (Set.sized_powersetCard (univ : Finset (Fin 7)) 3).isAntichain
  exact hM.subset (coe_subset.mpr hsub)

/-- Concrete positive witness on `Fin 7` (`r = 1`): `Papers.«arxiv-2212.08406».fanoFinSeven` is a
distance-`3` antichain code of cardinality `7`, witnessing `7 ≤ maxAntichainCodeCard 7 3`. -/
theorem isDistCode_fanoFinSeven :
    IsDistCode 3 fanoFinSeven ∧ #fanoFinSeven = 7 ∧ 7 ≤ maxAntichainCodeCard 7 3 := by
  have hDist : IsDistCode 3 fanoFinSeven := by
    rw [isDistCode_iff]
    intro x hx y hy hxy
    rw [fanoFinSeven_def] at hx hy
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    rcases mem_image.mp hy with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    let shift : Fin 7 ↪ Fin 7 := ⟨fun a ↦ a - i, fun a b hab ↦ by
      have h' := congrArg (· + i) hab
      simpa [sub_add_cancel] using h'⟩
    have hmap_symm : ∀ s t : Finset (Fin 7),
        (symmDiff s t).map shift = symmDiff (s.map shift) (t.map shift) := by
      intro s t
      ext z
      simp only [mem_map, mem_symmDiff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases ha with ⟨has, hat⟩ | ⟨hat, has⟩
        · exact Or.inl ⟨⟨a, has, rfl⟩, fun ⟨b, hb, hbe⟩ ↦ hat (shift.injective hbe ▸ hb)⟩
        · exact Or.inr ⟨⟨a, hat, rfl⟩, fun ⟨b, hb, hbe⟩ ↦ has (shift.injective hbe ▸ hb)⟩
      · rintro (⟨⟨a, has, rfl⟩, hnot⟩ | ⟨⟨a, hat, rfl⟩, hnot⟩)
        · exact ⟨a, Or.inl ⟨has, fun hat ↦ hnot ⟨a, hat, rfl⟩⟩, rfl⟩
        · exact ⟨a, Or.inr ⟨hat, fun has ↦ hnot ⟨a, has, rfl⟩⟩, rfl⟩
    have hshift_apply : ∀ a : Fin 7, shift a = a - i := fun _ ↦ rfl
    have hmap1 :
        ({i, i + 1, i + 3} : Finset (Fin 7)).map shift = {0, 1, 3} := by
      simp only [map_insert, map_singleton, hshift_apply, sub_self, add_sub_cancel_left]
    have hmap2 :
        ({j, j + 1, j + 3} : Finset (Fin 7)).map shift = {j - i, j - i + 1, j - i + 3} := by
      simp only [map_insert, map_singleton, hshift_apply, add_sub_right_comm]
    have hcard_symm :
        #(symmDiff ({i, i + 1, i + 3} : Finset (Fin 7)) {j, j + 1, j + 3}) =
          #(symmDiff ({0, 1, 3} : Finset (Fin 7)) {j - i, j - i + 1, j - i + 3}) := by
      rw [← card_map shift, hmap_symm, hmap1, hmap2]
    rw [hcard_symm]
    have hk : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    generalize j - i = k at hk
    fin_cases k
    · exact absurd rfl hk
    all_goals decide
  have hcard : #fanoFinSeven = 7 := by
    rw [fanoFinSeven_def, card_image_of_injective _ (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)),
      card_univ, Fintype.card_fin]
  have hmax : 7 ≤ maxAntichainCodeCard 7 3 :=
    hcard ▸ card_le_maxAntichainCodeCard_fin isAntichain_fanoFinSeven hDist
  exact ⟨hDist, hcard, hmax⟩

end Witnesses

end Papers.arxiv_2212_08406
