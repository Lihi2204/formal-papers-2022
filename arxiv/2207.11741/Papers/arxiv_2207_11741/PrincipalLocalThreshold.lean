module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, Peter J. Cameron, T.
   Kavaskar, T. Tamizh Chelvam, "Induced subgraphs of zero-divisor graphs", arXiv:2207.11741,
   https://arxiv.org/abs/2207.11741v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11741.ChvatalHammer
public import Papers.arxiv_2207_11741.LocalUniversal

import Mathlib.RingTheory.Artinian.Ring

/-!
# Principal Maximal Ideals, `t`-Universality, and Maximal-Ideal Generator Threshold Criteria

This module formalizes the local-ring threshold structure theory of Arunkumar, Cameron, Kavaskar,
and Tamizh Chelvam (*Induced subgraphs of zero-divisor graphs*, arXiv:2207.11741, Section 3,
lines 285–326 and 403–457):

1. **Nilpotency index and uniformizer valuation in Artinian principal-maximal local rings**:
   `Papers.arxiv_2207_11741.maximalIdealNilpotencyIndex R` (the smallest positive integer $r$
   with $\mathfrak{m}^r = \bot$), unit-power representations $a = p^s u$ for $a \in \mathfrak{m}$
   when $\langle p \rangle = \mathfrak{m}$, exact filtration characterization
   $a \in \mathfrak{m}^s \setminus \mathfrak{m}^{s+1}$, and the multiplication-annihilation
   equivalence $(p^s u)(p^t v) = 0 \iff r \le s + t$.
2. **Threshold zero-divisor graphs, `t`-universality, and local-ring universality**:
   every Artinian (hence every finite) commutative local ring whose maximal ideal is principal has
   a threshold zero-divisor graph, and conversely every finite threshold graph embeds as an induced
   subgraph into `SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * h + 1)))` for a prime
   $p > |V(G)|$. Consequently `Papers.arxiv_2207_11741.principalLocalZeroDivisorGraphClass` is
   threshold-universal (`Papers.arxiv_2207_11741.IsThresholdUniversalGraphClass`) yet not
   universal, whereas the full class `Papers.arxiv_2207_11741.localRingZeroDivisorGraphClass`
   of zero-divisor graphs of finite commutative local rings is universal
   (`Papers.arxiv_2207_11741.IsUniversalGraphClass`).
3. **Maximal-ideal generator threshold criteria and non-principal witness**:
   if $\mathfrak{m} = \langle x_0, \dots, x_{k-1} \rangle$ with $x_i x_j = 0$ for $i < j$, then
   (i) $x_i^2 = 0$ for all $i$ forces $\mathfrak{m}^2 = \bot$ and $\Gamma(R) = \top$ (hence
   threshold), and (ii) $x_0^n = 0$ together with $x_i^2 = 0$ for all $i > 0$ implies that
   $\Gamma(R)$ is a threshold graph, witnessed nontrivially by the 16-element non-principal local
   quotient `Papers.arxiv_2207_11741.asymNilpotentQuotient` ($\mathbb{F}_2[X_0, X_1] /
   \langle X_0^3, X_1^2, X_0 X_1 \rangle$).

(The Anderson–Naseer 32-element local ring counterexample of Section 3,
is formalized in the companion module `Papers.arxiv_2207_11741.AndersonNaseer`.)

## Main declarations

All declarations reside in `namespace Papers.arxiv_2207_11741`:

* `maximalIdealNilpotencyIndex`, `maximalIdealNilpotencyIndex_spec`,
  `maximalIdeal_pow_eq_bot_iff`, `exists_pos_pow_mul_isUnit_of_mem_maximalIdeal`,
  `existsUnique_pow_mul_isUnit_of_mem_maximalIdeal_of_ne_zero`,
  `pow_mul_isUnit_mul_pow_mul_isUnit_eq_zero_iff`
* `isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal_artinian`,
  `isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal`,
  `isPrincipal_maximalIdeal_prime_pow_succ`,
  `exists_prime_pow_zmod_zeroDivisorGraph_embedding_of_isThresholdGraph`,
  `exists_principal_localRing_zeroDivisorGraph_embedding`,
  `principalLocalZeroDivisorGraphClass`,
  `isThresholdUniversalGraphClass_principalLocalZeroDivisorGraphs`,
  `not_isUniversalGraphClass_principalLocalZeroDivisorGraphs`,
  `localRingZeroDivisorGraphClass`,
  `principalLocalZeroDivisorGraphClass_subset_localRingZeroDivisorGraphClass`,
  `isUniversalGraphClass_localRingZeroDivisorGraphs`
* `maximalIdeal_sq_eq_bot_of_span_range_sq_mul_eq_zero`,
  `zeroDivisorGraph_eq_top_of_span_range_sq_mul_eq_zero`,
  `isThresholdGraph_zeroDivisorGraph_of_span_range_sq_mul_eq_zero`,
  `isThresholdGraph_zeroDivisorGraph_of_span_range_pow_zero_eq_zero`,
  `asymNilpotentIdeal`, `asymNilpotentQuotient`,
  `isThresholdGraph_zeroDivisorGraph_asymNilpotentQuotient`,
  `asymNilpotentQuotient_proposition_witness`

## Source correspondence

`main.tex` (Section 3), all in
`namespace Papers.arxiv_2207_11741`:
* Principal maximal ideal valuation and nilpotency index (lines 286–290, 310–314):
  `maximalIdealNilpotencyIndex`, `maximalIdealNilpotencyIndex_spec`,
  `maximalIdeal_pow_eq_bot_iff`, `mem_maximalIdeal_pow_and_notMem_succ_iff`,
  `exists_pos_pow_mul_isUnit_of_mem_maximalIdeal`,
  `existsUnique_pow_mul_isUnit_of_mem_maximalIdeal_of_ne_zero`,
  `pow_mul_isUnit_mul_pow_mul_isUnit_eq_zero_iff`
* Principal-maximal threshold theorem, part (a) (lines 296–298, 310–314):
  `isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal_artinian`,
  `isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal`
* Principal-maximal threshold-universality theorem, part (b) (lines 299–302, 318–325):
  `isPrincipal_maximalIdeal_prime_pow`, `isPrincipal_maximalIdeal_prime_pow_succ`,
  `exists_prime_pow_zmod_zeroDivisorGraph_embedding_of_isThresholdGraph`,
  `exists_principal_localRing_zeroDivisorGraph_embedding`,
  `exists_principal_localRing_zeroDivisorGraph_embedding_univ`,
  `principalLocalZeroDivisorGraphClass`,
  `isThresholdUniversalGraphClass_principalLocalZeroDivisorGraphs`,
  `not_isUniversalGraphClass_principalLocalZeroDivisorGraphs`,
  `localRingZeroDivisorGraphClass`,
  `principalLocalZeroDivisorGraphClass_subset_localRingZeroDivisorGraphClass`,
  `isUniversalGraphClass_localRingZeroDivisorGraphs`
* Square-zero orthogonal generators proposition (lines 410–416):
  `maximalIdeal_sq_eq_bot_of_span_range_sq_mul_eq_zero`,
  `zeroDivisorGraph_eq_top_of_span_range_sq_mul_eq_zero`,
  `isThresholdGraph_zeroDivisorGraph_of_span_range_sq_mul_eq_zero`
* Single higher-nilpotency orthogonal generator proposition (lines 418–457):
  `isThresholdGraph_zeroDivisorGraph_of_span_range_pow_zero_eq_zero`,
  `asymNilpotentIdeal`, `asymNilpotentQuotient`,
  `isThresholdGraph_zeroDivisorGraph_asymNilpotentQuotient`,
  `asymNilpotentQuotient_proposition_witness`

## Formalization Notes

* In lines 428–453 of `main.tex` (the proof of the single
  higher-nilpotency generator proposition), the tail summation indices are written `x_n` (`2 ≤ j ≤
  n`) as a typographical slip for the generator count `x_k` (`2 ≤ j ≤ k`) introduced in line 418;
  the proposition statement itself holds verbatim and is proved in full generality in
  `Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_of_span_range_pow_zero_eq_zero`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2207_11741

open SimpleGraph

/-! ### 1. Nilpotency Index and Uniformizer Valuation in Artinian Local Rings -/

section NilpotencyIndex

variable (R : Type*) [CommRing R] [IsArtinianRing R] [IsLocalRing R]

/-- In an Artinian commutative local ring $R$, some positive power of `IsLocalRing.maximalIdeal R`
is the zero ideal $\bot$. -/
theorem exists_pos_maximalIdeal_pow_eq_bot_of_isArtinianRing :
    ∃ r > 0, IsLocalRing.maximalIdeal R ^ r = ⊥ := by
  obtain ⟨r, hr⟩ := IsArtinianRing.isNilpotent_jacobson R
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.zero_eq_bot] at hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.one_eq_top] at hr
    exact top_ne_bot hr
  exact ⟨r, Nat.pos_of_ne_zero hr0, hr⟩

/-- The **nilpotency index** of the maximal ideal of an Artinian commutative local ring $R$: the
least positive integer $r$ such that $\mathfrak{m}_R^r = \bot$. -/
noncomputable def maximalIdealNilpotencyIndex : ℕ := by
  classical
  exact Nat.find (exists_pos_maximalIdeal_pow_eq_bot_of_isArtinianRing R)

/-- `Papers.arxiv_2207_11741.maximalIdealNilpotencyIndex R` is positive and annihilates the
maximal ideal. -/
theorem maximalIdealNilpotencyIndex_spec :
    0 < maximalIdealNilpotencyIndex R ∧
      IsLocalRing.maximalIdeal R ^ maximalIdealNilpotencyIndex R = ⊥ := by
  classical
  exact Nat.find_spec (exists_pos_maximalIdeal_pow_eq_bot_of_isArtinianRing R)

/-- The nilpotency index `Papers.arxiv_2207_11741.maximalIdealNilpotencyIndex R` is strictly
positive. -/
theorem maximalIdealNilpotencyIndex_pos : 0 < maximalIdealNilpotencyIndex R :=
  (maximalIdealNilpotencyIndex_spec R).1

/-- Raising `IsLocalRing.maximalIdeal R` to
`Papers.arxiv_2207_11741.maximalIdealNilpotencyIndex R` yields $\bot$. -/
@[simp]
theorem maximalIdeal_pow_maximalIdealNilpotencyIndex :
    IsLocalRing.maximalIdeal R ^ maximalIdealNilpotencyIndex R = ⊥ :=
  (maximalIdealNilpotencyIndex_spec R).2

variable {R}

/-- For any $k \in \mathbb{N}$, $\mathfrak{m}_R^k = \bot$ if and only if
`Papers.arxiv_2207_11741.maximalIdealNilpotencyIndex R ≤ k`. -/
theorem maximalIdeal_pow_eq_bot_iff {k : ℕ} :
    IsLocalRing.maximalIdeal R ^ k = ⊥ ↔ maximalIdealNilpotencyIndex R ≤ k := by
  classical
  refine ⟨fun hk ↦ ?_, fun hle ↦ ?_⟩
  · have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦
      top_ne_bot (by rwa [h0, pow_zero, Ideal.one_eq_top] at hk)
    exact Nat.find_min' (exists_pos_maximalIdeal_pow_eq_bot_of_isArtinianRing R) ⟨hk0, hk⟩
  · exact le_bot_iff.mp
      (maximalIdeal_pow_maximalIdealNilpotencyIndex R ▸ Ideal.pow_le_pow_right hle)

/-- For any $k \in \mathbb{N}$, $\mathfrak{m}_R^k \neq \bot$ if and only if
$k < \mathrm{maximalIdealNilpotencyIndex}(R)$. -/
theorem maximalIdeal_pow_ne_bot_iff {k : ℕ} :
    IsLocalRing.maximalIdeal R ^ k ≠ ⊥ ↔ k < maximalIdealNilpotencyIndex R := by
  rw [ne_eq, maximalIdeal_pow_eq_bot_iff, not_le]

/-- In an Artinian commutative local ring $R$, the nonzero zero divisors are precisely the nonzero
elements of `IsLocalRing.maximalIdeal R`. -/
theorem mem_nonZeroZeroDivisors_iff_mem_maximalIdeal_of_isArtinianRing {a : R} :
    a ∈ Ring.nonZeroZeroDivisors R ↔ a ≠ 0 ∧ a ∈ IsLocalRing.maximalIdeal R := by
  refine ⟨fun ha ↦ ⟨ha.1, Ring.zeroDivisors_subset_maximalIdeal ha.2⟩, fun ⟨ha0, haM⟩ ↦ ?_⟩
  obtain ⟨s, hs0, hann⟩ := IsLocalRing.exists_ne_zero_mul_eq_zero_of_mem_maximalIdeal (A := R)
  exact ⟨ha0, s, hs0, hann a haM⟩

end NilpotencyIndex

section PrincipalMaximalValuation

variable {R : Type*} [CommRing R] [IsLocalRing R] {p : R}

private lemma maximalIdeal_pow_eq_span_pow
    (hp : Ideal.span ({p} : Set R) = IsLocalRing.maximalIdeal R) (s : ℕ) :
    IsLocalRing.maximalIdeal R ^ s = Ideal.span ({p ^ s} : Set R) := by
  rw [← hp, Ideal.span_singleton_pow]

variable [IsArtinianRing R]

/-- If $\langle p \rangle = \mathfrak{m}_R$, then for any $s, t \in \mathbb{N}$ and units $u, v \in
R$, $(p^s u)(p^t v) = 0$ if and only if
`Papers.arxiv_2207_11741.maximalIdealNilpotencyIndex R ≤ s + t`. -/
theorem pow_mul_isUnit_mul_pow_mul_isUnit_eq_zero_iff
    (hp : Ideal.span ({p} : Set R) = IsLocalRing.maximalIdeal R) {s t : ℕ} {u v : R}
    (hu : IsUnit u) (hv : IsUnit v) :
    (p ^ s * u) * (p ^ t * v) = 0 ↔ maximalIdealNilpotencyIndex R ≤ s + t := by
  have hprod : (p ^ s * u) * (p ^ t * v) = p ^ (s + t) * (u * v) := by rw [pow_add]; ring
  rw [hprod, (hu.mul hv).mul_left_eq_zero, ← Ideal.span_singleton_eq_bot,
    ← maximalIdeal_pow_eq_span_pow hp, maximalIdeal_pow_eq_bot_iff]

/-- If $\langle p \rangle = \mathfrak{m}_R$, an element $a \in R$ lies in
$\mathfrak{m}_R^s \setminus \mathfrak{m}_R^{s+1}$ if and only if
$s < \mathrm{maximalIdealNilpotencyIndex}(R)$ and $a = p^s u$ for some unit $u \in R$. -/
theorem mem_maximalIdeal_pow_and_notMem_succ_iff
    (hp : Ideal.span ({p} : Set R) = IsLocalRing.maximalIdeal R) {a : R} {s : ℕ} :
    (a ∈ IsLocalRing.maximalIdeal R ^ s ∧ a ∉ IsLocalRing.maximalIdeal R ^ (s + 1)) ↔
      s < maximalIdealNilpotencyIndex R ∧ ∃ u : R, IsUnit u ∧ a = p ^ s * u := by
  refine ⟨fun ⟨hmem, hnot⟩ ↦ ?_, fun ⟨hlt, u, hu, ha⟩ ↦ ?_⟩
  · have hlt : s < maximalIdealNilpotencyIndex R := by
      rw [← maximalIdeal_pow_ne_bot_iff]
      intro hbot
      rw [hbot, Ideal.mem_bot] at hmem
      exact hnot (hmem ▸ Ideal.zero_mem _)
    rw [maximalIdeal_pow_eq_span_pow hp, Ideal.mem_span_singleton] at hmem
    obtain ⟨u, rfl⟩ := hmem
    refine ⟨hlt, u, ?_, rfl⟩
    by_contra hnu
    have huM : u ∈ Ideal.span ({p} : Set R) :=
      hp.symm ▸ (IsLocalRing.notMem_maximalIdeal.not_right.mp hnu)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp huM
    exact hnot ((maximalIdeal_pow_eq_span_pow hp (s + 1)).symm ▸
      Ideal.mem_span_singleton.mpr ⟨c, by rw [pow_succ]; ring⟩)
  · refine ⟨?_, fun hmem_succ ↦ ?_⟩
    · rw [ha, maximalIdeal_pow_eq_span_pow hp, Ideal.mem_span_singleton]; exact ⟨u, rfl⟩
    · rw [ha, maximalIdeal_pow_eq_span_pow hp, Ideal.mem_span_singleton] at hmem_succ
      obtain ⟨c, hc⟩ := hmem_succ
      obtain ⟨u₀, rfl⟩ := hu
      have hm_mem : p * (c * ↑u₀⁻¹) ∈ IsLocalRing.maximalIdeal R :=
        Ideal.mul_mem_right _ _ (hp ▸ Ideal.mem_span_singleton_self p)
      have h1_unit : IsUnit (1 - p * (c * ↑u₀⁻¹)) :=
        Ring.isUnit_one_sub_of_mem_jacobson
          ((IsLocalRing.ringJacobson_eq_maximalIdeal R).symm ▸ hm_mem)
      have hzero : p ^ s * (1 - p * (c * ↑u₀⁻¹)) = 0 := by
        calc
          p ^ s * (1 - p * (c * ↑u₀⁻¹))
            = p ^ s * (↑u₀ * ↑u₀⁻¹) - (p ^ (s + 1) * c) * ↑u₀⁻¹ := by rw [Units.mul_inv]; ring
          _ = (p ^ s * ↑u₀) * ↑u₀⁻¹ - (p ^ s * ↑u₀) * ↑u₀⁻¹ := by rw [← hc, mul_assoc]
          _ = 0 := sub_self _
      have hbot : IsLocalRing.maximalIdeal R ^ s = ⊥ := by
        rw [maximalIdeal_pow_eq_span_pow hp, h1_unit.mul_left_eq_zero.mp hzero,
          Ideal.span_singleton_eq_bot]
      exact not_le_of_gt hlt (maximalIdeal_pow_eq_bot_iff.mp hbot)

/-- If $\langle p \rangle = \mathfrak{m}_R$, every element $a \in \mathfrak{m}_R$ has the form
$a = p^s u$ for some $s > 0$ and unit $u \in R$. -/
theorem exists_pos_pow_mul_isUnit_of_mem_maximalIdeal
    (hp : Ideal.span ({p} : Set R) = IsLocalRing.maximalIdeal R) {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) :
    ∃ s > 0, ∃ u : R, IsUnit u ∧ a = p ^ s * u := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    have hps0 : p ^ maximalIdealNilpotencyIndex R = 0 := by
      rw [← Ideal.span_singleton_eq_bot, ← maximalIdeal_pow_eq_span_pow hp]
      exact maximalIdeal_pow_maximalIdealNilpotencyIndex R
    exact ⟨maximalIdealNilpotencyIndex R, maximalIdealNilpotencyIndex_pos R, 1,
      isUnit_one, by rw [hps0, zero_mul]⟩
  · have hex : ∃ s : ℕ, a ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
      refine ⟨maximalIdealNilpotencyIndex R - 1, ?_⟩
      rw [Nat.sub_add_cancel (maximalIdealNilpotencyIndex_pos R),
        maximalIdeal_pow_maximalIdealNilpotencyIndex, Ideal.mem_bot]
      exact ha0
    let s := Nat.find hex
    have hs_not : a ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := Nat.find_spec hex
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by
      have h1 : a ∉ IsLocalRing.maximalIdeal R ^ (0 + 1) := hs0 ▸ hs_not
      rw [zero_add, pow_one] at h1
      exact h1 ha
    have hs_mem : a ∈ IsLocalRing.maximalIdeal R ^ s := by
      have hmin := Nat.find_min hex (Nat.sub_lt hs_pos zero_lt_one)
      change ¬ a ∉ IsLocalRing.maximalIdeal R ^ (s - 1 + 1) at hmin
      rwa [Nat.sub_add_cancel hs_pos, not_not] at hmin
    obtain ⟨_, u, hu, hfac⟩ := (mem_maximalIdeal_pow_and_notMem_succ_iff hp).mp ⟨hs_mem, hs_not⟩
    exact ⟨s, hs_pos, u, hu, hfac⟩

/-- If $\langle p \rangle = \mathfrak{m}_R$, every nonzero element $a \in \mathfrak{m}_R$ admits a
unique exponent $s$ with $1 \le s < \mathrm{maximalIdealNilpotencyIndex}(R)$ and a unit $u$ such
that $a = p^s u$. -/
theorem existsUnique_pow_mul_isUnit_of_mem_maximalIdeal_of_ne_zero
    (hp : Ideal.span ({p} : Set R) = IsLocalRing.maximalIdeal R) {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) (ha0 : a ≠ 0) :
    ∃! s : ℕ, (1 ≤ s ∧ s < maximalIdealNilpotencyIndex R) ∧
      ∃ u : R, IsUnit u ∧ a = p ^ s * u := by
  obtain ⟨s, hs_pos, u, hu, hfac⟩ := exists_pos_pow_mul_isUnit_of_mem_maximalIdeal hp ha
  have hs_lt : s < maximalIdealNilpotencyIndex R := by
    by_contra! hge
    have hmem : a ∈ IsLocalRing.maximalIdeal R ^ s := by
      rw [hfac, maximalIdeal_pow_eq_span_pow hp, Ideal.mem_span_singleton]; exact ⟨u, rfl⟩
    rw [maximalIdeal_pow_eq_bot_iff.mpr hge, Ideal.mem_bot] at hmem
    exact ha0 hmem
  refine ⟨s, ⟨⟨hs_pos, hs_lt⟩, u, hu, hfac⟩, fun t ⟨⟨_, ht_lt⟩, v, hv, hfac_t⟩ ↦ ?_⟩
  have hs_filt := (mem_maximalIdeal_pow_and_notMem_succ_iff hp).mpr ⟨hs_lt, u, hu, hfac⟩
  have ht_filt := (mem_maximalIdeal_pow_and_notMem_succ_iff hp).mpr ⟨ht_lt, v, hv, hfac_t⟩
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · exact absurd (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hs_filt.1) ht_filt.2
  · rfl
  · exact absurd (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hgt) ht_filt.1) hs_filt.2

end PrincipalMaximalValuation

/-! ### 2. Threshold Zero-Divisor Graphs and `t`-Universality of Principal Local Rings -/

/-- For any prime $p$ and nonzero exponent $r$, the maximal ideal of `ZMod (p ^ r)` is principal. -/
theorem isPrincipal_maximalIdeal_prime_pow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    (IsLocalRing.maximalIdeal (ZMod (p ^ r))).IsPrincipal :=
  ⟨⟨(p : ZMod (p ^ r)), ZMod.maximalIdeal_prime_pow_eq_span_polynomial_zero_divisor p r⟩⟩

/-- For any prime $p$ and $n \in \mathbb{N}$, the maximal ideal of `ZMod (p ^ (n + 1))` is
principal (generated by $(p : \mathrm{ZMod}(p^{n+1}))$). -/
theorem isPrincipal_maximalIdeal_prime_pow_succ (p n : ℕ) [Fact p.Prime] :
    (IsLocalRing.maximalIdeal (ZMod (p ^ (n + 1)))).IsPrincipal :=
  isPrincipal_maximalIdeal_prime_pow p (n + 1)

section PrincipalLocalThreshold

/-- In any Artinian commutative local ring $R$ whose maximal ideal is principal, the zero-divisor
graph `SimpleGraph.zeroDivisorGraph R` is a threshold graph. -/
theorem isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal_artinian
    {R : Type*} [CommRing R] [IsArtinianRing R] [IsLocalRing R]
    (hM : (IsLocalRing.maximalIdeal R).IsPrincipal) :
    (SimpleGraph.zeroDivisorGraph R).IsThresholdGraph := by
  classical
  obtain ⟨p, hp'⟩ := hM
  have hp : Ideal.span ({p} : Set R) = IsLocalRing.maximalIdeal R := hp'.symm
  have hex : ∀ x : Ring.nonZeroZeroDivisors R,
      ∃ s : ℕ, (1 ≤ s ∧ s < maximalIdealNilpotencyIndex R) ∧
        ∃ u : R, IsUnit u ∧ x.1 = p ^ s * u := fun x ↦ by
    obtain ⟨hx0, hxM⟩ :=
      mem_nonZeroZeroDivisors_iff_mem_maximalIdeal_of_isArtinianRing.mp x.2
    exact (existsUnique_pow_mul_isUnit_of_mem_maximalIdeal_of_ne_zero hp hxM hx0).exists
  let w : Ring.nonZeroZeroDivisors R → ℕ := fun x ↦ Classical.choose (hex x)
  refine isThresholdGraph_of_adj_iff_le_add_nat w
    (maximalIdealNilpotencyIndex R) fun {x y} hxy ↦ ?_
  obtain ⟨_, u, hu, hxu⟩ := Classical.choose_spec (hex x)
  obtain ⟨_, v, hv, hyv⟩ := Classical.choose_spec (hex y)
  rw [SimpleGraph.zeroDivisorGraph_adj, and_iff_right hxy, hxu, hyv]
  exact pow_mul_isUnit_mul_pow_mul_isUnit_eq_zero_iff hp hu hv

/-- In any finite commutative local ring $R$ whose maximal ideal is principal, the zero-divisor
graph `SimpleGraph.zeroDivisorGraph R` is a threshold graph. -/
theorem isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal
    {R : Type*} [CommRing R] [Finite R] [IsLocalRing R]
    (hM : (IsLocalRing.maximalIdeal R).IsPrincipal) :
    (SimpleGraph.zeroDivisorGraph R).IsThresholdGraph :=
  have : IsArtinianRing R := isArtinian_of_finite
  isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal_artinian hM

private lemma prime_pow_dvd_mul_pow_iff {p a m e : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    p ^ m ∣ a * p ^ e ↔ m ≤ e := by
  refine ⟨fun hdvd ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt
    obtain ⟨c, hc⟩ := hdvd
    have hfac : a * p ^ e = (p ^ (m - e) * c) * p ^ e := by
      calc
        a * p ^ e = p ^ m * c := hc
        _ = p ^ ((m - e) + e) * c := by rw [Nat.sub_add_cancel (le_of_lt hlt)]
        _ = (p ^ (m - e) * c) * p ^ e := by rw [pow_add]; ring
    have ha_eq := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hfac
    have hsub : 1 ≤ m - e := by omega
    refine ha ?_
    rw [ha_eq, ← Nat.sub_add_cancel hsub, pow_succ]
    exact ⟨p ^ (m - e - 1) * c, by ring⟩
  · refine ⟨a * p ^ (e - m), ?_⟩
    calc
      a * p ^ e = a * p ^ (m + (e - m)) := by rw [Nat.add_sub_cancel' hle]
      _ = p ^ m * (a * p ^ (e - m)) := by rw [pow_add]; ring

private noncomputable def nestedSplitVertPrimePowEmbedding {p h : ℕ} (hp : p.Prime)
    (m n : Fin h → ℕ) (hcard : Fintype.card (NestedSplitVert m n) < p) :
    nestedSplitGraph m n ↪g SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * h + 1))) := by
  let N := Fintype.card (NestedSplitVert m n)
  let eIdx : NestedSplitVert m n ≃ Fin N := Fintype.equivFin (NestedSplitVert m n)
  let k : NestedSplitVert m n → ℕ := fun z ↦ (eIdx z).val + 1
  let exp : NestedSplitVert m n → ℕ := fun
    | .inl u => u.1.val + 1
    | .inr v => 2 * h - v.1.val
  have hk_pos : ∀ z, 0 < k z := fun _ ↦ Nat.succ_pos _
  have hk_lt : ∀ z, k z < p := fun z ↦ by have := (eIdx z).isLt; dsimp only [k]; omega
  have hk_ndvd : ∀ z, ¬ (p ∣ k z) := fun z ↦ Nat.not_dvd_of_pos_of_lt (hk_pos z) (hk_lt z)
  have hexp_bounds : ∀ z, 1 ≤ exp z ∧ exp z ≤ 2 * h := by
    rintro (⟨i, _⟩ | ⟨j, _⟩) <;> [have := i.isLt; have := j.isLt] <;> dsimp only [exp] <;> omega
  have hlt_mod : ∀ z, k z * p ^ exp z < p ^ (2 * h + 1) := fun z ↦ by
    have ⟨_, he_le⟩ := hexp_bounds z
    calc
      k z * p ^ exp z < p * p ^ exp z :=
        Nat.mul_lt_mul_of_pos_right (hk_lt z) (pow_pos hp.pos _)
      _ = p ^ (exp z + 1) := (pow_succ' p (exp z)).symm
      _ ≤ p ^ (2 * h + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have : NeZero (p ^ (2 * h + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let valMap : NestedSplitVert m n → ZMod (p ^ (2 * h + 1)) :=
    fun z ↦ ((k z * p ^ exp z : ℕ) : ZMod (p ^ (2 * h + 1)))
  have hmem : ∀ z, valMap z ∈ Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * h + 1))) := fun z ↦ by
    have ⟨he_ge, he_le⟩ := hexp_bounds z
    have hval_ne : valMap z ≠ 0 := fun h0 ↦ by
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (hlt_mod z), ZMod.val_zero] at hv
      exact (mul_ne_zero (hk_pos z).ne' (pow_ne_zero _ hp.ne_zero)) hv
    let sNat : ℕ := p ^ (2 * h + 1 - exp z)
    have hs_lt : sNat < p ^ (2 * h + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hs_ne : (sNat : ZMod (p ^ (2 * h + 1))) ≠ 0 := fun h0 ↦ by
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hs_lt, ZMod.val_zero] at hv
      exact pow_ne_zero _ hp.ne_zero hv
    refine ⟨hval_ne, (sNat : ZMod (p ^ (2 * h + 1))), hs_ne, ?_⟩
    dsimp only [valMap, sNat]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨k z, by
      calc
        k z * p ^ exp z * p ^ (2 * h + 1 - exp z)
          = k z * p ^ (exp z + (2 * h + 1 - exp z)) := by rw [pow_add]; ring
        _ = p ^ (2 * h + 1) * k z := by rw [Nat.add_sub_cancel' (by omega), mul_comm]⟩
  have hinj : Function.Injective valMap := fun z₁ z₂ heq ↦ by
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt_mod z₁), ZMod.val_natCast_of_lt (hlt_mod z₂)] at hv
    have hexp_le : exp z₁ ≤ exp z₂ :=
      (prime_pow_dvd_mul_pow_iff hp (hk_ndvd z₂)).mp ⟨k z₁, by rw [← hv, mul_comm]⟩
    have hexp_ge : exp z₂ ≤ exp z₁ :=
      (prime_pow_dvd_mul_pow_iff hp (hk_ndvd z₁)).mp ⟨k z₂, by rw [hv, mul_comm]⟩
    have hexp_eq : exp z₁ = exp z₂ := le_antisymm hexp_le hexp_ge
    rw [hexp_eq] at hv
    exact eIdx.injective (Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hv)))
  refine
    { toEmbedding := ⟨fun z ↦ ⟨valMap z, hmem z⟩, fun z₁ z₂ h ↦ hinj (congrArg Subtype.val h)⟩
      map_rel_iff' := fun {z₁ z₂} ↦ ?_ }
  rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne]
  change valMap z₁ ≠ valMap z₂ ∧ valMap z₁ * valMap z₂ = 0 ↔ (nestedSplitGraph m n).Adj z₁ z₂
  have hndvd_mul : ¬ p ∣ k z₁ * k z₂ := fun hd ↦
    (hp.dvd_mul.mp hd).elim (hk_ndvd z₁) (hk_ndvd z₂)
  have hmul_iff : valMap z₁ * valMap z₂ = 0 ↔ 2 * h + 1 ≤ exp z₁ + exp z₂ := by
    dsimp only [valMap]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
      show (k z₁ * p ^ exp z₁) * (k z₂ * p ^ exp z₂) =
        (k z₁ * k z₂) * p ^ (exp z₁ + exp z₂) by rw [pow_add]; ring]
    exact prime_pow_dvd_mul_pow_iff hp hndvd_mul
  rw [hinj.ne_iff, hmul_iff]
  rcases z₁ with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases z₂ with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
  · have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    simp only [exp, not_nestedSplitGraph_adj_inl_inl, iff_false, not_and]; intro _; omega
  · have hj₂ := j₂.isLt
    simp only [exp, ne_eq, Sum.inl_ne_inr, not_false_eq_true, true_and,
      nestedSplitGraph_adj_inl_inr]; omega
  · have hj₁ := j₁.isLt
    simp only [exp, ne_eq, Sum.inr_ne_inl, not_false_eq_true, true_and,
      nestedSplitGraph_adj_inr_inl]; omega
  · have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    simp only [exp, ne_eq, Sum.inr.injEq, nestedSplitGraph_adj_inr_inr, and_iff_left_iff_imp]
    intro _; omega

/-- Every finite threshold graph $G$ embeds as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * h + 1)))` for some prime $p > |V(G)|$ and level
count $h \in \mathbb{N}$. -/
theorem exists_prime_pow_zmod_zeroDivisorGraph_embedding_of_isThresholdGraph
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    ∃ (p h : ℕ) (_ : Fact p.Prime),
      Nat.card V < p ∧ Nonempty (G ↪g SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * h + 1)))) := by
  obtain ⟨h, m, n, ⟨eIso⟩⟩ := isThresholdGraph_iff_exists_iso_nestedSplitGraph.mp hG
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.card V + 1)
  have hcard_eq : Fintype.card (NestedSplitVert m n) = Nat.card V := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr eIso.symm.toEquiv
  have hp_gt : Nat.card V < p := by omega
  exact ⟨p, h, ⟨hp_prime⟩, hp_gt,
    ⟨(nestedSplitVertPrimePowEmbedding hp_prime m n (hcard_eq ▸ hp_gt)).comp eIso.toEmbedding⟩⟩

/-- Every finite threshold graph embeds as an induced subgraph into the zero-divisor graph of a
finite commutative local ring whose maximal ideal is principal. -/
theorem exists_principal_localRing_zeroDivisorGraph_embedding
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
      (IsLocalRing.maximalIdeal R).IsPrincipal ∧
        Nonempty (G ↪g SimpleGraph.zeroDivisorGraph R) := by
  obtain ⟨p, h, hFact, _, ⟨f⟩⟩ :=
    exists_prime_pow_zmod_zeroDivisorGraph_embedding_of_isThresholdGraph hG
  have : NeZero (p ^ (2 * h + 1)) := ⟨pow_ne_zero _ hFact.out.ne_zero⟩
  exact ⟨ZMod (p ^ (2 * h + 1)), inferInstance, inferInstance, inferInstance,
    isPrincipal_maximalIdeal_prime_pow_succ p (2 * h), ⟨f⟩⟩

/-- Universe-polymorphic lifting of `exists_principal_localRing_zeroDivisorGraph_embedding`: every
finite threshold graph in `Type u` embeds as an induced subgraph into the zero-divisor graph of a
finite commutative local ring `R : Type u` whose maximal ideal is principal. -/
theorem exists_principal_localRing_zeroDivisorGraph_embedding_univ
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
      (IsLocalRing.maximalIdeal R).IsPrincipal ∧
        Nonempty (G ↪g SimpleGraph.zeroDivisorGraph R) := by
  obtain ⟨R₀, _, _, _, ⟨⟨gen, hgen⟩⟩, ⟨f⟩⟩ :=
    exists_principal_localRing_zeroDivisorGraph_embedding hG
  let e : ULift.{u} R₀ ≃+* R₀ := ULift.ringEquiv
  have hLoc : IsLocalRing (ULift.{u} R₀) := e.symm.isLocalRing
  have hPrinc : (IsLocalRing.maximalIdeal (ULift.{u} R₀)).IsPrincipal := by
    refine ⟨⟨e.symm gen, ?_⟩⟩
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hunit : IsUnit x ↔ IsUnit (e x) :=
      ⟨fun hx ↦ hx.map e, fun hx ↦ by simpa using hx.map e.symm⟩
    have hmax₀ : ¬ IsUnit (e x) ↔ e x ∈ Ideal.span ({gen} : Set R₀) := by
      have hspan : Ideal.span ({gen} : Set R₀) = IsLocalRing.maximalIdeal R₀ := by
        change IsLocalRing.maximalIdeal R₀ = Submodule.span R₀ {gen} at hgen
        exact hgen.symm
      rw [hspan, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
    rw [hunit, hmax₀, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨e.symm c, e.injective (by simp [hc])⟩,
      fun ⟨c, hc⟩ ↦ ⟨e c, by simpa using congrArg e hc⟩⟩
  exact ⟨ULift.{u} R₀, inferInstance, inferInstance, hLoc, hPrinc,
    ⟨e.symm.zeroDivisorGraphIso.toEmbedding.comp f⟩⟩

/-- The class of zero-divisor graphs of finite commutative local rings in universe `u` whose
maximal ideal is principal. -/
def principalLocalZeroDivisorGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
    (IsLocalRing.maximalIdeal R).IsPrincipal ∧
      H = ⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩}

/-- Definitional expansion of `Papers.arxiv_2207_11741.principalLocalZeroDivisorGraphClass`. -/
theorem principalLocalZeroDivisorGraphClass_def :
    principalLocalZeroDivisorGraphClass.{u} =
      {H | ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
        (IsLocalRing.maximalIdeal R).IsPrincipal ∧
          H = ⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩} :=
  rfl

/-- Membership characterization for
`Papers.arxiv_2207_11741.principalLocalZeroDivisorGraphClass`. -/
@[simp, grind =]
theorem mem_principalLocalZeroDivisorGraphClass_iff {H : Σ W : Type u, SimpleGraph W} :
    H ∈ principalLocalZeroDivisorGraphClass.{u} ↔
      ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
        (IsLocalRing.maximalIdeal R).IsPrincipal ∧
          H = ⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩ :=
  Iff.rfl

/-- Every graph in `Papers.arxiv_2207_11741.principalLocalZeroDivisorGraphClass` is a finite
threshold graph. -/
theorem principalLocalZeroDivisorGraphClass_subset_thresholdGraphClass :
    principalLocalZeroDivisorGraphClass.{u} ⊆ thresholdGraphClass.{u} := by
  rintro _ ⟨R, _, _, _, hM, rfl⟩
  exact mem_thresholdGraphClass_iff.mpr
    ⟨inferInstance, isThresholdGraph_zeroDivisorGraph_of_isPrincipal_maximalIdeal hM⟩

/-- The class `Papers.arxiv_2207_11741.principalLocalZeroDivisorGraphClass` of zero-divisor
graphs of finite commutative local rings with principal maximal ideal is threshold-universal. -/
theorem isThresholdUniversalGraphClass_principalLocalZeroDivisorGraphs :
    IsThresholdUniversalGraphClass principalLocalZeroDivisorGraphClass.{u} := by
  rw [isThresholdUniversalGraphClass_iff]
  intro V _ G hG
  obtain ⟨R, hCR, hFin, hLoc, hPrinc, ⟨f⟩⟩ :=
    exists_principal_localRing_zeroDivisorGraph_embedding_univ hG
  exact ⟨⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩,
    ⟨R, hCR, hFin, hLoc, hPrinc, rfl⟩, ⟨f⟩⟩

/-- `Papers.arxiv_2207_11741.principalLocalZeroDivisorGraphClass` is not a universal graph class
(witnessed by `pathGraph 4`). -/
theorem not_isUniversalGraphClass_principalLocalZeroDivisorGraphs :
    ¬ IsUniversalGraphClass principalLocalZeroDivisorGraphClass.{u} := by
  intro hU
  obtain ⟨H, hH, ⟨f⟩⟩ := hU.exists_embedding (pathGraph 4)
  have hT := (mem_thresholdGraphClass_iff.mp
    (principalLocalZeroDivisorGraphClass_subset_thresholdGraphClass hH)).2
  exact not_isThresholdGraph_pathGraph_four (f.isThresholdGraph hT)

/-- The class of zero-divisor graphs of finite commutative local rings in universe `u`. -/
def localRingZeroDivisorGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
    H = ⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩}

/-- Definitional expansion of `Papers.arxiv_2207_11741.localRingZeroDivisorGraphClass`. -/
theorem localRingZeroDivisorGraphClass_def :
    localRingZeroDivisorGraphClass.{u} =
      {H | ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
        H = ⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩} :=
  rfl

/-- Membership characterization for
`Papers.arxiv_2207_11741.localRingZeroDivisorGraphClass`. -/
@[simp, grind =]
theorem mem_localRingZeroDivisorGraphClass_iff {H : Σ W : Type u, SimpleGraph W} :
    H ∈ localRingZeroDivisorGraphClass.{u} ↔
      ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsLocalRing R),
        H = ⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩ :=
  Iff.rfl

/-- Every graph in `Papers.arxiv_2207_11741.principalLocalZeroDivisorGraphClass` belongs to
`Papers.arxiv_2207_11741.localRingZeroDivisorGraphClass`. -/
theorem principalLocalZeroDivisorGraphClass_subset_localRingZeroDivisorGraphClass :
    principalLocalZeroDivisorGraphClass.{u} ⊆ localRingZeroDivisorGraphClass.{u} := by
  rintro _ ⟨R, hCR, hFin, hLoc, _, rfl⟩
  exact ⟨R, hCR, hFin, hLoc, rfl⟩

/-- The class `Papers.arxiv_2207_11741.localRingZeroDivisorGraphClass` of zero-divisor graphs
of finite commutative local rings is universal (every finite simple graph embeds as an induced
subgraph into a member of the class). -/
theorem isUniversalGraphClass_localRingZeroDivisorGraphs :
    IsUniversalGraphClass localRingZeroDivisorGraphClass.{u} := by
  intro V _ G
  obtain ⟨R, hCR, hFin, hLoc, ⟨f⟩⟩ :=
    exists_finite_localRing_zeroDivisorGraph_embedding_univ G
  exact ⟨⟨Ring.nonZeroZeroDivisors R, SimpleGraph.zeroDivisorGraph R⟩,
    ⟨R, hCR, hFin, hLoc, rfl⟩, ⟨f⟩⟩

end PrincipalLocalThreshold

/-! ### 3. Maximal-Ideal Generator Threshold Criteria and Non-Principal Witness -/

/-- If the maximal ideal $\mathfrak{m}$ of a commutative local ring $R$ is generated by
$x : \mathrm{Fin}\,k \to R$ satisfying $x_i^2 = 0$ for all $i$ and $x_i x_j = 0$ for $i < j$,
then $\mathfrak{m}^2 = \bot$. -/
theorem maximalIdeal_sq_eq_bot_of_span_range_sq_mul_eq_zero {R : Type*} [CommRing R]
    [IsLocalRing R] {k : ℕ} {x : Fin k → R}
    (hM : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hsq : ∀ i : Fin k, x i ^ 2 = 0)
    (hmul : ∀ ⦃i j : Fin k⦄, i < j → x i * x j = 0) :
    IsLocalRing.maximalIdeal R ^ 2 = ⊥ := by
  have hpair : ∀ i j : Fin k, x i * x j = 0 := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hmul hij
    · rw [← sq]; exact hsq i
    · rw [mul_comm]; exact hmul hji
  have hmul_zero : ∀ a ∈ Ideal.span (Set.range x), ∀ b ∈ Ideal.span (Set.range x), a * b = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ (fun _ _ ↦ zero_mul _)
      (fun u v _ _ hu hv b hb ↦ by rw [add_mul, hu b hb, hv b hb, add_zero])
      (fun r u _ hu b hb ↦ by rw [smul_eq_mul, mul_assoc, hu b hb, mul_zero]) ha
    rintro _ ⟨i, rfl⟩ b hb
    refine Submodule.span_induction ?_ (mul_zero _)
      (fun u v _ _ hu hv ↦ by rw [mul_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [smul_eq_mul, mul_left_comm, hu, mul_zero]) hb
    rintro _ ⟨j, rfl⟩; exact hpair i j
  rw [← hM, sq, Submodule.eq_bot_iff]
  intro z hz
  exact Submodule.mul_induction_on hz (fun a ha b hb ↦ hmul_zero a ha b hb)
    (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])

section GeneratorThresholdCriteria

/-- If the maximal ideal of a commutative local ring $R$ is generated by $x : \mathrm{Fin}\,k \to R$
with $x_i^2 = 0$ for all $i$ and $x_i x_j = 0$ for $i < j$, then `SimpleGraph.zeroDivisorGraph R`
is the complete graph $\top$. -/
theorem zeroDivisorGraph_eq_top_of_span_range_sq_mul_eq_zero {R : Type*} [CommRing R]
    [IsLocalRing R] {k : ℕ} {x : Fin k → R}
    (hM : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hsq : ∀ i : Fin k, x i ^ 2 = 0)
    (hmul : ∀ ⦃i j : Fin k⦄, i < j → x i * x j = 0) :
    SimpleGraph.zeroDivisorGraph R = ⊤ := by
  have hM2 := maximalIdeal_sq_eq_bot_of_span_range_sq_mul_eq_zero hM hsq hmul
  ext u v
  rw [SimpleGraph.zeroDivisorGraph_adj, top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  exact mul_eq_zero_of_mem_maximalIdeal_pow hM2
    (pow_one (IsLocalRing.maximalIdeal R) ▸ Ring.zeroDivisors_subset_maximalIdeal u.2.2)
    (pow_one (IsLocalRing.maximalIdeal R) ▸ Ring.zeroDivisors_subset_maximalIdeal v.2.2) le_rfl

/-- If the maximal ideal of a commutative local ring $R$ is generated by $x : \mathrm{Fin}\,k \to R$
with $x_i^2 = 0$ for all $i$ and $x_i x_j = 0$ for $i < j$, then `SimpleGraph.zeroDivisorGraph R`
is a threshold graph. -/
theorem isThresholdGraph_zeroDivisorGraph_of_span_range_sq_mul_eq_zero {R : Type*} [CommRing R]
    [IsLocalRing R] {k : ℕ} {x : Fin k → R}
    (hM : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hsq : ∀ i : Fin k, x i ^ 2 = 0)
    (hmul : ∀ ⦃i j : Fin k⦄, i < j → x i * x j = 0) :
    (SimpleGraph.zeroDivisorGraph R).IsThresholdGraph := by
  rw [zeroDivisorGraph_eq_top_of_span_range_sq_mul_eq_zero hM hsq hmul]
  exact SimpleGraph.isThresholdGraph_top

/-- If the maximal ideal of a commutative local ring $R$ is generated by
$x : \mathrm{Fin}\,k \to R$ (`[NeZero k]`) with $x_i x_j = 0$ for $i < j$, $x_0^n = 0$ for some
$n \in \mathbb{N}$, and $x_i^2 = 0$ for all $i$ with $0 < i.\mathrm{val}$, then
`SimpleGraph.zeroDivisorGraph R` is a threshold graph. -/
theorem isThresholdGraph_zeroDivisorGraph_of_span_range_pow_zero_eq_zero {R : Type*} [CommRing R]
    [IsLocalRing R] {k n : ℕ} [NeZero k] (x : Fin k → R)
    (hM : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hmul : ∀ ⦃i j : Fin k⦄, i < j → x i * x j = 0)
    (hpow : x 0 ^ n = 0)
    (hsq : ∀ i : Fin k, 0 < i.1 → x i ^ 2 = 0) :
    (SimpleGraph.zeroDivisorGraph R).IsThresholdGraph := by
  classical
  have hpair_ne : ∀ {i j : Fin k}, i ≠ j → x i * x j = 0 := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hmul hlt
    · rw [mul_comm]; exact hmul hgt
  have htail_gen : ∀ {j : Fin k}, 0 < j.1 → ∀ i : Fin k, x i * x j = 0 := fun {j} hj i ↦ by
    by_cases hij : i = j
    · subst hij; rw [← sq]; exact hsq i hj
    · exact hpair_ne hij
  have htail_ann : ∀ {j : Fin k}, 0 < j.1 → ∀ m ∈ IsLocalRing.maximalIdeal R, m * x j = 0 :=
    fun {j} hj m hm ↦ by
      rw [← hM] at hm
      refine Submodule.span_induction ?_ (zero_mul _)
        (fun a b _ _ ha hb ↦ by rw [add_mul, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [smul_eq_mul, mul_assoc, ha, mul_zero]) hm
      rintro _ ⟨i, rfl⟩; exact htail_gen hj i
  have hx0_mem : x 0 ∈ IsLocalRing.maximalIdeal R := hM ▸ Ideal.subset_span ⟨0, rfl⟩
  have hdecomp : ∀ y ∈ IsLocalRing.maximalIdeal R,
      ∃ a t : R, y = a * x 0 + t ∧ ∀ m ∈ IsLocalRing.maximalIdeal R, m * t = 0 := by
    intro y hy
    rw [← hM] at hy
    obtain ⟨c, rfl⟩ : ∃ c : Fin k → R, y = ∑ i : Fin k, c i * x i := by
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun a b _ _ h₁ h₂ ↦ by
          obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
          exact ⟨c₁ + c₂, by rw [hc₁, hc₂, ← Finset.sum_add_distrib]; simp [Pi.add_apply, add_mul]⟩)
        (fun r a _ ha ↦ by
          obtain ⟨c, hc⟩ := ha
          exact ⟨fun i ↦ r * c i, by rw [hc, smul_eq_mul, Finset.mul_sum]; simp [mul_assoc]⟩) hy
      rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
    refine ⟨c 0, ∑ j ∈ Finset.univ.erase (0 : Fin k), c j * x j,
      (Finset.add_sum_erase Finset.univ (fun i ↦ c i * x i) (Finset.mem_univ 0)).symm,
      fun m hm ↦ ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : 0 < j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))
    rw [mul_left_comm, htail_ann hj0 m hm, mul_zero]
  have hstage : ∀ (d : ℕ) (a : R),
      (∃ s : ℕ, 1 ≤ s ∧ s ≤ d ∧ ∃ u : R, IsUnit u ∧ a * x 0 = u * x 0 ^ s) ∨
        ∃ c : R, a * x 0 = c * x 0 ^ (d + 1) := by
    intro d
    induction d with
    | zero => exact fun a ↦ Or.inr ⟨a, by rw [zero_add, pow_one]⟩
    | succ d ih =>
      intro a
      rcases ih a with ⟨s, hs1, hsd, u, hu, heq⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨s, hs1, Nat.le_succ_of_le hsd, u, hu, heq⟩
      · by_cases hcU : IsUnit c
        · exact Or.inl ⟨d + 1, Nat.succ_pos _, le_rfl, c, hcU, hc⟩
        · obtain ⟨c', t, rfl, ht⟩ :=
            hdecomp c (IsLocalRing.notMem_maximalIdeal.not_right.mp hcU)
          have hpow_mem : x 0 ^ (d + 1) ∈ IsLocalRing.maximalIdeal R :=
            Ideal.pow_mem_of_mem _ hx0_mem (d + 1) (Nat.succ_pos d)
          refine Or.inr ⟨c', ?_⟩
          calc
            a * x 0 = (c' * x 0 + t) * x 0 ^ (d + 1) := hc
            _ = c' * x 0 ^ (d + 2) + x 0 ^ (d + 1) * t := by rw [pow_succ]; ring
            _ = c' * x 0 ^ (d + 2) := by rw [ht _ hpow_mem, add_zero]
  let r := Nat.find (⟨n, hpow⟩ : ∃ m : ℕ, x 0 ^ m = 0)
  have hr_zero : x 0 ^ r = 0 := Nat.find_spec (⟨n, hpow⟩ : ∃ m : ℕ, x 0 ^ m = 0)
  have hr_iff : ∀ m : ℕ, x 0 ^ m = 0 ↔ r ≤ m := fun m ↦
    ⟨fun hm ↦ Nat.find_min' (⟨n, hpow⟩ : ∃ m : ℕ, x 0 ^ m = 0) hm,
      fun hle ↦ by rw [← Nat.add_sub_cancel' hle, pow_add, hr_zero, zero_mul]⟩
  by_cases hr2 : r ≤ 1
  · have hx0_zero : x 0 = 0 := by simpa using (hr_iff 1).mpr hr2
    have htop : SimpleGraph.zeroDivisorGraph R = ⊤ := by
      ext y z
      rw [SimpleGraph.zeroDivisorGraph_adj, top_adj]
      refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
      obtain ⟨_, ty, hy_eq, hty⟩ := hdecomp y.1 (Ring.zeroDivisors_subset_maximalIdeal y.2.2)
      rw [hy_eq, hx0_zero, mul_zero, zero_add, mul_comm,
        hty z.1 (Ring.zeroDivisors_subset_maximalIdeal z.2.2)]
    rw [htop]; exact SimpleGraph.isThresholdGraph_top
  · let leadCoeff : Ring.nonZeroZeroDivisors R → R := fun y ↦
      Classical.choose (hdecomp y.1 (Ring.zeroDivisors_subset_maximalIdeal y.2.2))
    have hlead_mul : ∀ y z : Ring.nonZeroZeroDivisors R,
        y.1 * z.1 = (leadCoeff y * x 0) * (leadCoeff z * x 0) := fun y z ↦ by
      have hyM := Ring.zeroDivisors_subset_maximalIdeal y.2.2
      have hzM := Ring.zeroDivisors_subset_maximalIdeal z.2.2
      obtain ⟨ty, hy_eq, hty⟩ := Classical.choose_spec (hdecomp y.1 hyM)
      obtain ⟨tz, hz_eq, htz⟩ := Classical.choose_spec (hdecomp z.1 hzM)
      calc
        y.1 * z.1 = (leadCoeff y * x 0) * z.1 + z.1 * ty := by nth_rw 1 [hy_eq]; ring
        _ = (leadCoeff y * x 0) * (leadCoeff z * x 0) + (leadCoeff y * x 0) * tz := by
          rw [hty z.1 hzM, add_zero, hz_eq]; ring
        _ = (leadCoeff y * x 0) * (leadCoeff z * x 0) := by
          rw [htz _ (Ideal.mul_mem_left _ _ hx0_mem), add_zero]
    have hfac : ∀ y : Ring.nonZeroZeroDivisors R, leadCoeff y * x 0 ≠ 0 →
        ∃ s : ℕ, 1 ≤ s ∧ s ≤ r - 1 ∧ ∃ u : R, IsUnit u ∧ leadCoeff y * x 0 = u * x 0 ^ s := by
      intro y hne
      rcases hstage (r - 1) (leadCoeff y) with hex | ⟨c, hc⟩
      · exact hex
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ r), hr_zero, mul_zero] at hc; exact absurd hc hne
    let w : Ring.nonZeroZeroDivisors R → ℕ := fun y ↦
      if hy0 : leadCoeff y * x 0 = 0 then r - 1 else Classical.choose (hfac y hy0)
    have hw_pos : ∀ y : Ring.nonZeroZeroDivisors R, 1 ≤ w y := fun y ↦ by
      dsimp only [w]; split_ifs with hy0 <;> [omega; exact (Classical.choose_spec (hfac y hy0)).1]
    refine isThresholdGraph_of_adj_iff_le_add_nat w r fun {y z} hyz ↦ ?_
    rw [SimpleGraph.zeroDivisorGraph_adj, and_iff_right hyz, hlead_mul y z]
    by_cases hy0 : leadCoeff y * x 0 = 0
    · have hwy : w y = r - 1 := dite_eq_left hy0
      have hwz := hw_pos z
      rw [hy0, zero_mul, hwy]
      exact iff_of_true rfl (by omega)
    · by_cases hz0 : leadCoeff z * x 0 = 0
      · have hwz : w z = r - 1 := dite_eq_left hz0
        have hwy := hw_pos y
        rw [hz0, mul_zero, hwz]
        exact iff_of_true rfl (by omega)
      · have hwy : w y = Classical.choose (hfac y hy0) := dite_eq_right hy0
        have hwz : w z = Classical.choose (hfac z hz0) := dite_eq_right hz0
        obtain ⟨_, _, u, hu, hy_eq⟩ := Classical.choose_spec (hfac y hy0)
        obtain ⟨_, _, v, hv, hz_eq⟩ := Classical.choose_spec (hfac z hz0)
        rw [hy_eq, hz_eq, hwy, hwz]
        rw [show (u * x 0 ^ Classical.choose (hfac y hy0)) *
            (v * x 0 ^ Classical.choose (hfac z hz0)) =
            (u * v) * x 0 ^ (Classical.choose (hfac y hy0) + Classical.choose (hfac z hz0)) by
          rw [pow_add]; ring, (hu.mul hv).mul_right_eq_zero, hr_iff]

end GeneratorThresholdCriteria

/-- Defining ideal $\langle X_0^3, X_1^2, X_0 X_1 \rangle \subseteq \mathbb{F}_2[X_0, X_1]$ for the
non-principal asymmetric-nilpotent local ring witness. -/
noncomputable def asymNilpotentIdeal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span {MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}

/-- Definitional unfolding of `Papers.arxiv_2207_11741.asymNilpotentIdeal`. -/
theorem asymNilpotentIdeal_def :
    asymNilpotentIdeal =
      Ideal.span
        {MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} :=
  rfl

/-- The 16-element commutative local ring
$\mathbb{F}_2[X_0, X_1] / \langle X_0^3, X_1^2, X_0 X_1 \rangle$. -/
abbrev asymNilpotentQuotient : Type :=
  MvPolynomial (Fin 2) (ZMod 2) ⧸ asymNilpotentIdeal

/-- First generator $x_0 = \overline{X_0}$ in `Papers.arxiv_2207_11741.asymNilpotentQuotient`. -/
noncomputable def asymNilpotentX : asymNilpotentQuotient :=
  Ideal.Quotient.mk asymNilpotentIdeal (MvPolynomial.X 0)

/-- Definitional equality for `Papers.arxiv_2207_11741.asymNilpotentX`. -/
theorem asymNilpotentX_def :
    asymNilpotentX = Ideal.Quotient.mk asymNilpotentIdeal (MvPolynomial.X 0) :=
  rfl

/-- Second generator $x_1 = \overline{X_1}$ in
`Papers.arxiv_2207_11741.asymNilpotentQuotient`. -/
noncomputable def asymNilpotentY : asymNilpotentQuotient :=
  Ideal.Quotient.mk asymNilpotentIdeal (MvPolynomial.X 1)

/-- Definitional equality for `Papers.arxiv_2207_11741.asymNilpotentY`. -/
theorem asymNilpotentY_def :
    asymNilpotentY = Ideal.Quotient.mk asymNilpotentIdeal (MvPolynomial.X 1) :=
  rfl

private def isAsymForbidden (d : Fin 2 →₀ ℕ) : Prop :=
  3 ≤ d 0 ∨ 2 ≤ d 1 ∨ (1 ≤ d 0 ∧ 1 ≤ d 1)

private noncomputable def asymSupportIdeal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) where
  carrier := {f | ∀ d ∈ f.support, isAsymForbidden d}
  add_mem' {f g} hf hg d hd := by
    classical
    exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hf d) (hg d)
  zero_mem' d hd := by simp at hd
  smul_mem' r f hf d hd := by
    classical
    rw [smul_eq_mul] at hd
    obtain ⟨d₁, _, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r f hd)
    have h := hf d₂ hd₂
    dsimp only [isAsymForbidden, Finsupp.add_apply] at h ⊢
    omega

private lemma x0_pow_eq_monomial (n : ℕ) (i : Fin 2) :
    (MvPolynomial.X i ^ n : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single i n) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
  congr 1
  ext j
  simp

private lemma x0_mul_x1_eq_monomial :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma asymNilpotentIdeal_eq_support : asymNilpotentIdeal = asymSupportIdeal := by
  refine le_antisymm (Ideal.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro p (rfl | rfl | rfl) d hd
    · rw [x0_pow_eq_monomial 3 0] at hd
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
      exact Or.inl (by simp)
    · rw [x0_pow_eq_monomial 2 1] at hd
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
      exact Or.inr (Or.inl (by simp))
    · rw [x0_mul_x1_eq_monomial] at hd
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
      exact Or.inr (Or.inr (by simp))
  · rw [MvPolynomial.as_sum f]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hsplit : ∀ g : Fin 2 →₀ ℕ, g ≤ d →
        MvPolynomial.monomial g (1 : ZMod 2) ∈ asymNilpotentIdeal →
        MvPolynomial.monomial d (f.coeff d) ∈ asymNilpotentIdeal := fun g hgd hg ↦ by
      obtain ⟨e, rfl⟩ := le_iff_exists_add.mp hgd
      have hfac : MvPolynomial.monomial (g + e) (f.coeff (g + e)) =
          MvPolynomial.monomial e (f.coeff (g + e)) * MvPolynomial.monomial g 1 := by
        rw [MvPolynomial.monomial_mul_monomial, mul_one, add_comm]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ hg
    rcases hf d hd with h0 | h1 | ⟨h01, h11⟩
    · refine hsplit (Finsupp.single 0 3) (fun i ↦ by fin_cases i <;> simp [h0]) ?_
      rw [← x0_pow_eq_monomial 3 0]; exact Ideal.subset_span (by simp)
    · refine hsplit (Finsupp.single 1 2) (fun i ↦ by fin_cases i <;> simp [h1]) ?_
      rw [← x0_pow_eq_monomial 2 1]; exact Ideal.subset_span (by simp)
    · refine hsplit (Finsupp.single 0 1 + Finsupp.single 1 1)
        (fun i ↦ by fin_cases i <;> simp [h01, h11]) ?_
      rw [← x0_mul_x1_eq_monomial]; exact Ideal.subset_span (by simp)

private lemma mem_asymNilpotentIdeal_iff {f : MvPolynomial (Fin 2) (ZMod 2)} :
    f ∈ asymNilpotentIdeal ↔
      f.coeff 0 = 0 ∧ f.coeff (Finsupp.single 0 1) = 0 ∧
        f.coeff (Finsupp.single 0 2) = 0 ∧ f.coeff (Finsupp.single 1 1) = 0 := by
  rw [asymNilpotentIdeal_eq_support]
  change (∀ d ∈ f.support, isAsymForbidden d) ↔ _
  refine ⟨fun hf ↦ ?_, fun ⟨hc0, hcx1, hcx2, hcy1⟩ d hd ↦ ?_⟩
  · have hnot : ∀ d : Fin 2 →₀ ℕ, ¬ isAsymForbidden d → f.coeff d = 0 := fun d hnd ↦ by
      by_contra hne; exact hnd (hf d (MvPolynomial.mem_support_iff.mpr hne))
    exact ⟨hnot 0 (by simp [isAsymForbidden]),
      hnot (Finsupp.single 0 1) (by simp [isAsymForbidden]),
      hnot (Finsupp.single 0 2) (by simp [isAsymForbidden]),
      hnot (Finsupp.single 1 1) (by simp [isAsymForbidden])⟩
  · by_contra hnd
    dsimp only [isAsymForbidden] at hnd
    have hd_cases : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 0 2 ∨
        d = Finsupp.single 1 1 := by
      have h0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
      have h1 : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases h0 with h00 | h01 | h02 <;> rcases h1 with h10 | h11
      · exact Or.inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h00, h10])
      · exact Or.inr (Or.inr (Or.inr (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h00, h11])))
      · exact Or.inr (Or.inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h01, h10]))
      · omega
      · exact Or.inr (Or.inr (Or.inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h02, h10])))
      · omega
    rcases hd_cases with rfl | rfl | rfl | rfl <;>
      exact (MvPolynomial.mem_support_iff.mp hd) (by assumption)

private noncomputable def asymCoordEquiv : asymNilpotentQuotient ≃ (Fin 4 → ZMod 2) where
  toFun := Quotient.lift
    (fun f ↦ ![f.coeff 0, f.coeff (Finsupp.single 0 1),
      f.coeff (Finsupp.single 0 2), f.coeff (Finsupp.single 1 1)])
    fun f g hfg ↦ by
      have hmem : f - g ∈ asymNilpotentIdeal :=
        Ideal.Quotient.eq.mp (Quotient.sound hfg)
      obtain ⟨h0, h1, h2, h3⟩ := mem_asymNilpotentIdeal_iff.mp hmem
      have hsub (d : Fin 2 →₀ ℕ) : (f - g).coeff d = f.coeff d - g.coeff d :=
        map_sub (MvPolynomial.coeffAddMonoidHom d) f g
      rw [hsub, sub_eq_zero] at h0 h1 h2 h3
      ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  invFun c := Ideal.Quotient.mk asymNilpotentIdeal
    (MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * MvPolynomial.X 0 +
      MvPolynomial.C (c 2) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (c 3) * MvPolynomial.X 1)
  left_inv r := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk asymNilpotentIdeal _ = Ideal.Quotient.mk asymNilpotentIdeal f
    apply Ideal.Quotient.eq.mpr
    rw [mem_asymNilpotentIdeal_iff]
    have hsub (p q : MvPolynomial (Fin 2) (ZMod 2)) (d : Fin 2 →₀ ℕ) :
        (p - q).coeff d = p.coeff d - q.coeff d :=
      map_sub (MvPolynomial.coeffAddMonoidHom d) p q
    have hadd (p q : MvPolynomial (Fin 2) (ZMod 2)) (d : Fin 2 →₀ ℕ) :
        (p + q).coeff d = p.coeff d + q.coeff d :=
      map_add (MvPolynomial.coeffAddMonoidHom d) p q
    have hne10 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    have hne20 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr two_ne_zero
    have hne30 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    have hne12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne13 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne23 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    change (((MvPolynomial.C (f.coeff 0) + MvPolynomial.C (f.coeff (Finsupp.single 0 1)) *
        MvPolynomial.X 0 + MvPolynomial.C (f.coeff (Finsupp.single 0 2)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1) - f).coeff 0 = 0 ∧
      ((MvPolynomial.C (f.coeff 0) + MvPolynomial.C (f.coeff (Finsupp.single 0 1)) *
        MvPolynomial.X 0 + MvPolynomial.C (f.coeff (Finsupp.single 0 2)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1) -
        f).coeff (Finsupp.single 0 1) = 0 ∧
      ((MvPolynomial.C (f.coeff 0) + MvPolynomial.C (f.coeff (Finsupp.single 0 1)) *
        MvPolynomial.X 0 + MvPolynomial.C (f.coeff (Finsupp.single 0 2)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1) -
        f).coeff (Finsupp.single 0 2) = 0 ∧
      ((MvPolynomial.C (f.coeff 0) + MvPolynomial.C (f.coeff (Finsupp.single 0 1)) *
        MvPolynomial.X 0 + MvPolynomial.C (f.coeff (Finsupp.single 0 2)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1) -
        f).coeff (Finsupp.single 1 1) = 0)
    simp only [x0_pow_eq_monomial 2 0, hsub, hadd, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
      MvPolynomial.coeff_X, MvPolynomial.coeff_monomial]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [hne10, hne10.symm, hne20, hne20.symm, hne30, hne30.symm,
        hne12, hne12.symm, hne13, hne13.symm, hne23, hne23.symm]
  right_inv c := by
    have hne10 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    have hne20 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr two_ne_zero
    have hne30 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    have hne12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne13 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne23 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    ext i; fin_cases i <;>
      change (![_, _, _, _] : Fin 4 → ZMod 2) _ = _ <;>
      simp [x0_pow_eq_monomial 2 0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, hne10, hne10.symm, hne20, hne20.symm,
        hne30, hne30.symm, hne12, hne12.symm, hne13, hne13.symm, hne23, hne23.symm]

/-- `Papers.arxiv_2207_11741.asymNilpotentQuotient` is a finite commutative ring. -/
instance instFiniteAsymNilpotentQuotient : Finite asymNilpotentQuotient :=
  Finite.of_equiv _ asymCoordEquiv.symm

/-- `Papers.arxiv_2207_11741.asymNilpotentQuotient` has cardinality $16$. -/
theorem card_asymNilpotentQuotient : Nat.card asymNilpotentQuotient = 16 := by
  rw [Nat.card_congr asymCoordEquiv, Nat.card_eq_fintype_card]; decide

private noncomputable def asymConstantCoeff : asymNilpotentQuotient →+* ZMod 2 :=
  Ideal.Quotient.lift asymNilpotentIdeal MvPolynomial.constantCoeff fun f hf ↦ by
    rw [MvPolynomial.constantCoeff_eq]; exact (mem_asymNilpotentIdeal_iff.mp hf).1

private lemma asym_pow_three_eq_zero_of_constantCoeff_eq_zero {r : asymNilpotentQuotient}
    (hr : asymConstantCoeff r = 0) : r ^ 3 = 0 := by
  classical
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  change f.constantCoeff = 0 at hr
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, asymNilpotentIdeal_eq_support]
  intro d hd
  rw [show f ^ 3 = f * f * f by ring] at hd
  obtain ⟨d₁₂, hd₁₂, d₃, hd₃, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (f * f) f hd)
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f f hd₁₂)
  have hpos : ∀ e ∈ f.support, 1 ≤ e 0 + e 1 := fun e he ↦ by
    by_contra! h0
    have he0 : e = 0 := Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
    subst he0
    rw [MvPolynomial.constantCoeff_eq] at hr
    exact (MvPolynomial.mem_support_iff.mp he) hr
  have h1 := hpos d₁ hd₁; have h2 := hpos d₂ hd₂; have h3 := hpos d₃ hd₃
  dsimp only [isAsymForbidden, Finsupp.add_apply]; omega

private lemma isUnit_asymNilpotentQuotient_iff {r : asymNilpotentQuotient} :
    IsUnit r ↔ asymConstantCoeff r ≠ 0 := by
  refine ⟨fun hu h0 ↦ not_isUnit_zero (h0 ▸ hu.map asymConstantCoeff), fun hne ↦ ?_⟩
  have h1 : asymConstantCoeff r = 1 := by
    generalize asymConstantCoeff r = b at hne ⊢; revert b hne; decide
  have hnil : IsNilpotent (r - 1) :=
    ⟨3, asym_pow_three_eq_zero_of_constantCoeff_eq_zero (by rw [map_sub, h1, map_one, sub_self])⟩
  simpa using hnil.isUnit_one_add

private instance : Nontrivial asymNilpotentQuotient :=
  ⟨⟨0, 1, fun h01 ↦ by
    have h := congrArg asymConstantCoeff h01
    rw [map_zero, map_one] at h
    exact zero_ne_one h⟩⟩

/-- `Papers.arxiv_2207_11741.asymNilpotentQuotient` is a local commutative ring. -/
instance instIsLocalRingAsymNilpotentQuotient : IsLocalRing asymNilpotentQuotient := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  rw [mem_nonunits_iff, isUnit_asymNilpotentQuotient_iff, not_not] at ha hb ⊢
  rw [map_add, ha, hb, add_zero]

private lemma mem_maximalIdeal_asymNilpotentQuotient_iff {r : asymNilpotentQuotient} :
    r ∈ IsLocalRing.maximalIdeal asymNilpotentQuotient ↔ asymConstantCoeff r = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_asymNilpotentQuotient_iff, not_not]

/-- The maximal ideal of `Papers.arxiv_2207_11741.asymNilpotentQuotient` is generated by
`![asymNilpotentX, asymNilpotentY]`. -/
theorem maximalIdeal_asymNilpotentQuotient_eq_span :
    Ideal.span (Set.range ![asymNilpotentX, asymNilpotentY]) =
      IsLocalRing.maximalIdeal asymNilpotentQuotient := by
  refine le_antisymm (Ideal.span_le.mpr ?_) fun r hr ↦ ?_
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal_asymNilpotentQuotient_iff]
    fin_cases i <;> simp [asymConstantCoeff, asymNilpotentX_def, asymNilpotentY_def]
  · have hc0 : asymCoordEquiv r 0 = 0 := by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      have h0 : f.constantCoeff = 0 := mem_maximalIdeal_asymNilpotentQuotient_iff.mp hr
      rwa [MvPolynomial.constantCoeff_eq] at h0
    have hrep : r = Ideal.Quotient.mk asymNilpotentIdeal
        (MvPolynomial.C (asymCoordEquiv r 0) + MvPolynomial.C (asymCoordEquiv r 1) *
            MvPolynomial.X 0 +
          MvPolynomial.C (asymCoordEquiv r 2) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (asymCoordEquiv r 3) * MvPolynomial.X 1) :=
      (asymCoordEquiv.symm_apply_apply r).symm
    rw [hc0, map_zero, zero_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow,
      ← asymNilpotentX_def, ← asymNilpotentY_def] at hrep
    rw [hrep]
    have hx_mem : asymNilpotentX ∈
        Ideal.span (Set.range ![asymNilpotentX, asymNilpotentY]) :=
      Ideal.subset_span ⟨0, rfl⟩
    have hy_mem : asymNilpotentY ∈
        Ideal.span (Set.range ![asymNilpotentX, asymNilpotentY]) :=
      Ideal.subset_span ⟨1, rfl⟩
    exact Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx_mem)
        (sq asymNilpotentX ▸ Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hx_mem)))
      (Ideal.mul_mem_left _ _ hy_mem)

/-- The maximal ideal of `Papers.arxiv_2207_11741.asymNilpotentQuotient` is not principal. -/
theorem not_isPrincipal_maximalIdeal_asymNilpotentQuotient :
    ¬ (IsLocalRing.maximalIdeal asymNilpotentQuotient).IsPrincipal := by
  classical
  rintro ⟨⟨g, hg⟩⟩
  have hspan_eq : Ideal.span {g} = IsLocalRing.maximalIdeal asymNilpotentQuotient := by
    change IsLocalRing.maximalIdeal asymNilpotentQuotient =
      Submodule.span asymNilpotentQuotient {g} at hg
    exact hg.symm
  obtain ⟨fg, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hfg0 : fg.coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq]
    exact mem_maximalIdeal_asymNilpotentQuotient_iff.mp
      (hspan_eq ▸ Ideal.mem_span_singleton_self (Ideal.Quotient.mk asymNilpotentIdeal fg))
  have hlin_mul : ∀ (c : MvPolynomial (Fin 2) (ZMod 2)) (i : Fin 2),
      (c * fg).coeff (Finsupp.single i 1) = c.coeff 0 * fg.coeff (Finsupp.single i 1) :=
    fun c i ↦ by
      rw [MvPolynomial.coeff_mul]
      have hmem : ((0 : Fin 2 →₀ ℕ), Finsupp.single i 1) ∈
          Finset.antidiagonal (Finsupp.single i 1) := by simp
      rw [← Finset.add_sum_erase _ _ hmem]
      suffices ∑ x ∈ (Finset.antidiagonal (Finsupp.single i 1)).erase (0, Finsupp.single i 1),
          c.coeff x.1 * fg.coeff x.2 = 0 by rw [this, add_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = Finsupp.single i 1 :=
        Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hdeg := congrArg Finsupp.degree hsum
      rw [map_add, Finsupp.degree_single] at hdeg
      by_cases hx2 : x.2 = 0
      · rw [hx2, hfg0, mul_zero]
      · have hx2_pos : 0 < x.2.degree :=
          Nat.pos_of_ne_zero fun h0 ↦ hx2 ((Finsupp.degree_eq_zero_iff _).mp h0)
        have hx1_zero : x.1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
        rw [hx1_zero, zero_add] at hsum
        exact absurd (Prod.ext hx1_zero hsum) (Finset.ne_of_mem_erase hx)
  have hx_mem : asymNilpotentX ∈
      Ideal.span ({Ideal.Quotient.mk asymNilpotentIdeal fg} :
        Set asymNilpotentQuotient) := by
    rw [hspan_eq, ← maximalIdeal_asymNilpotentQuotient_eq_span]; exact Ideal.subset_span ⟨0, rfl⟩
  have hy_mem : asymNilpotentY ∈
      Ideal.span ({Ideal.Quotient.mk asymNilpotentIdeal fg} :
        Set asymNilpotentQuotient) := by
    rw [hspan_eq, ← maximalIdeal_asymNilpotentQuotient_eq_span]; exact Ideal.subset_span ⟨1, rfl⟩
  obtain ⟨rx, hrx⟩ := Ideal.mem_span_singleton.mp hx_mem
  obtain ⟨ry, hry⟩ := Ideal.mem_span_singleton.mp hy_mem
  obtain ⟨cx, rfl⟩ := Ideal.Quotient.mk_surjective rx
  obtain ⟨cy, rfl⟩ := Ideal.Quotient.mk_surjective ry
  rw [asymNilpotentX_def, ← map_mul, eq_comm, Ideal.Quotient.eq] at hrx
  rw [asymNilpotentY_def, ← map_mul, eq_comm, Ideal.Quotient.eq] at hry
  obtain ⟨_, hxx, _, hxy⟩ := mem_asymNilpotentIdeal_iff.mp hrx
  obtain ⟨_, _, _, hyy⟩ := mem_asymNilpotentIdeal_iff.mp hry
  have hsub (p q : MvPolynomial (Fin 2) (ZMod 2)) (d : Fin 2 →₀ ℕ) :
      (p - q).coeff d = p.coeff d - q.coeff d :=
    map_sub (MvPolynomial.coeffAddMonoidHom d) p q
  have hne01 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  rw [hsub, sub_eq_zero, mul_comm, hlin_mul] at hxx hxy hyy
  simp only [MvPolynomial.coeff_X, ite_true, hne01, ite_false] at hxx hxy hyy
  have hgy1 : fg.coeff (Finsupp.single 1 1) = 1 :=
    (by decide : ∀ a b : ZMod 2, a * b = 1 → b = 1) (cy.coeff 0) (fg.coeff (Finsupp.single 1 1))
      hyy
  rw [hgy1, mul_one] at hxy
  rw [hxy, zero_mul] at hxx
  exact zero_ne_one hxx

/-- The zero-divisor graph of the non-principal 16-element local ring
`Papers.arxiv_2207_11741.asymNilpotentQuotient` is a threshold graph. -/
theorem isThresholdGraph_zeroDivisorGraph_asymNilpotentQuotient :
    (SimpleGraph.zeroDivisorGraph asymNilpotentQuotient).IsThresholdGraph := by
  refine isThresholdGraph_zeroDivisorGraph_of_span_range_pow_zero_eq_zero
    (n := 3) ![asymNilpotentX, asymNilpotentY]
    maximalIdeal_asymNilpotentQuotient_eq_span ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · change asymNilpotentX * asymNilpotentY = 0
      rw [asymNilpotentX_def, asymNilpotentY_def, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    · simp at hij
    · simp at hij
  · simp only [Matrix.cons_val_zero, asymNilpotentX_def, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  · intro i hi
    fin_cases i
    · simp at hi
    · change asymNilpotentY ^ 2 = 0
      rw [asymNilpotentY_def, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- Joint non-vacuity and separation witness for the single higher-nilpotency generator criterion:
`Papers.arxiv_2207_11741.asymNilpotentQuotient` is a finite commutative local ring with a
non-principal maximal ideal generated by `![x₀, x₁]` satisfying $x_0^2 \neq 0$, $x_0^3 = 0$,
$x_1 \neq 0$, $x_1^2 = 0$, and $x_0 x_1 = 0$, whose zero-divisor graph is threshold yet neither
$\bot$ nor $\top$. -/
theorem asymNilpotentQuotient_proposition_witness :
    ¬ (IsLocalRing.maximalIdeal asymNilpotentQuotient).IsPrincipal ∧
      asymNilpotentX ^ 2 ≠ 0 ∧
      asymNilpotentX ^ 3 = 0 ∧
      asymNilpotentY ≠ 0 ∧
      asymNilpotentY ^ 2 = 0 ∧
      asymNilpotentX * asymNilpotentY = 0 ∧
      SimpleGraph.zeroDivisorGraph asymNilpotentQuotient ≠ ⊥ ∧
      SimpleGraph.zeroDivisorGraph asymNilpotentQuotient ≠ ⊤ ∧
      (SimpleGraph.zeroDivisorGraph asymNilpotentQuotient).IsThresholdGraph := by
  have hx2_ne : asymNilpotentX ^ 2 ≠ 0 := fun h0 ↦ by
    rw [asymNilpotentX_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      mem_asymNilpotentIdeal_iff] at h0
    have hc := h0.2.2.1
    rw [x0_pow_eq_monomial 2 0, MvPolynomial.coeff_monomial] at hc
    simp at hc
  have hx3_eq : asymNilpotentX ^ 3 = 0 := by
    rw [asymNilpotentX_def, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy_ne : asymNilpotentY ≠ 0 := fun h0 ↦ by
    rw [asymNilpotentY_def, Ideal.Quotient.eq_zero_iff_mem,
      mem_asymNilpotentIdeal_iff] at h0
    have hc := h0.2.2.2
    rw [MvPolynomial.coeff_X] at hc
    simp at hc
  have hy2_eq : asymNilpotentY ^ 2 = 0 := by
    rw [asymNilpotentY_def, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hxy_eq : asymNilpotentX * asymNilpotentY = 0 := by
    rw [asymNilpotentX_def, asymNilpotentY_def, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hx_ne : asymNilpotentX ≠ 0 := fun h0 ↦ hx2_ne (by rw [h0, zero_pow two_ne_zero])
  have hx_mem : asymNilpotentX ∈ Ring.nonZeroZeroDivisors asymNilpotentQuotient :=
    ⟨hx_ne, asymNilpotentY, hy_ne, hxy_eq⟩
  have hy_mem : asymNilpotentY ∈ Ring.nonZeroZeroDivisors asymNilpotentQuotient :=
    ⟨hy_ne, asymNilpotentY, hy_ne, sq asymNilpotentY ▸ hy2_eq⟩
  have hxy_ne : asymNilpotentX ≠ asymNilpotentY := fun h ↦ by
    rw [asymNilpotentX_def, asymNilpotentY_def, Ideal.Quotient.eq,
      mem_asymNilpotentIdeal_iff] at h
    have hc := h.2.1
    have hsub : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)).coeff
        (Finsupp.single 0 1) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)).coeff (Finsupp.single 0 1) -
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)).coeff (Finsupp.single 0 1) :=
      map_sub (MvPolynomial.coeffAddMonoidHom (R := ZMod 2) (Finsupp.single 0 1))
        (MvPolynomial.X 0) (MvPolynomial.X 1)
    have hne01 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun he ↦ by
      have := DFunLike.congr_fun he 0; simp at this
    rw [hsub, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hc
    simp [hne01] at hc
  have hsum_ne : asymNilpotentX + asymNilpotentY ≠ 0 := fun h0 ↦
    hx2_ne (by
      have hm := congrArg (asymNilpotentX * ·) h0
      rwa [mul_zero, mul_add, ← sq, hxy_eq, add_zero] at hm)
  have hsum_mem : asymNilpotentX + asymNilpotentY ∈
      Ring.nonZeroZeroDivisors asymNilpotentQuotient :=
    ⟨hsum_ne, asymNilpotentY, hy_ne, by rw [add_mul, hxy_eq, ← sq, hy2_eq, add_zero]⟩
  refine ⟨not_isPrincipal_maximalIdeal_asymNilpotentQuotient, hx2_ne, hx3_eq, hy_ne, hy2_eq,
    hxy_eq, ?_, ?_, isThresholdGraph_zeroDivisorGraph_asymNilpotentQuotient⟩
  · intro hbot
    have hadj : (SimpleGraph.zeroDivisorGraph asymNilpotentQuotient).Adj
        ⟨asymNilpotentX, hx_mem⟩ ⟨asymNilpotentY, hy_mem⟩ :=
      SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr ⟨hxy_ne, hxy_eq⟩
    rw [hbot] at hadj; exact hadj
  · intro htop
    have hne : (⟨asymNilpotentX, hx_mem⟩ :
        Ring.nonZeroZeroDivisors asymNilpotentQuotient) ≠
        ⟨asymNilpotentX + asymNilpotentY, hsum_mem⟩ := fun h ↦ by
      have heq := congrArg Subtype.val h
      have h0 := congrArg (· - asymNilpotentX) heq
      rw [sub_self, add_sub_cancel_left] at h0
      exact hy_ne h0.symm
    have hadj : (SimpleGraph.zeroDivisorGraph asymNilpotentQuotient).Adj
        ⟨asymNilpotentX, hx_mem⟩
        ⟨asymNilpotentX + asymNilpotentY, hsum_mem⟩ := by rw [htop]; exact hne
    have hmul0 : asymNilpotentX * (asymNilpotentX + asymNilpotentY) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp hadj).2
    rw [mul_add, ← sq, hxy_eq, add_zero] at hmul0
    exact hx2_ne hmul0

end Papers.arxiv_2207_11741
