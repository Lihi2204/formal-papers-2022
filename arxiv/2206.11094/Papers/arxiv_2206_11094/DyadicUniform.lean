module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2206_11094.DiscreteMixtures
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Affine

/-!
# Dyadic Uniform Mixture Decompositions

Formalization of the dyadic uniform mixture representation (Theorem 1, `\label{thm:existunif}`,
Eqs. (4)–(6)), Remark 2 (`\label{rem:unif}`, Eq. (7) erratum), Remark 3 (`\label{rem:structural}`),
and the Appendix proof of Theorem 1 from Ludwig Baringhaus and Rudolf Grübel, *Discrete mixture
representations of parametric distribution families: geometry and statistics*
(`arXiv:2206.11094v1`).

## Main declarations

- **Dyadic cover & Theorem 1 (`\label{thm:existunif}`, Eqs. (4)–(6))**:
  `dyadicRationals`, `mem_dyadicRationals_iff`, `mem_insert_zero_dyadicRationals_iff`,
  `dyadicInterval`, `dyadicInterval_def`, `dyadicInterval_injective`, `dyadicCover`,
  `mem_dyadicCover_iff`, `dyadicWeight`, `dyadicWeight_def`, `dyadicCover_eq_empty_of_le`,
  `dyadicWeight_eq_zero_of_notMem`, `dyadicWeight_nonneg`, `dyadicCover_pairwiseDisjoint`,
  `dyadicCover_iUnion_ae_eq_Ioo`, `hasSum_dyadicWeight`, `measurable_dyadicWeight`,
  `uniformMeasure_eq_sum_dyadic`, `hasDiscreteMixtureRepr_uniformMeasure`.
- **Affine transport, Remark 3 (`\label{rem:structural}`) & errata witnesses**:
  `uniformMeasure_map_affine_of_pos`, `uniformMeasure_map_add_const`,
  `uniformMeasure_map_affine_of_neg`, `dyadicCover_scale_pow_two`, `dyadicCover_neg`,
  `dyadicCover_affine_of_lt`, `dyadicCoverAffineEquiv`, `dyadicWeight_dyadicCoverAffineEquiv`,
  `map_uniformMeasure_affine_dyadic`, `not_uniformMeasure_zero_three_fourths_unnormalized`,
  `not_dyadicInterval_add_half_mem_range`, `not_dyadicCover_add_one_iff`.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
- Sec. 2 (`lines 360–401`) & App. (`lines 1346–1413`), Eq. (4) (`\label{eq:pairs}`), Thm 1
  (`\label{thm:existunif}`), Eqs. (5)–(6) (`\label{eq:reprunif0}`, `\label{eq:mixunif}`):
  `dyadicRationals`, `dyadicInterval`, `dyadicCover`, `dyadicWeight`,
  `uniformMeasure_eq_sum_dyadic`, `hasDiscreteMixtureRepr_uniformMeasure`.
- Sec. 2 (`lines 404–414`), Rem. 2 (`\label{rem:unif}`), Eq. (7) (`\label{eq:unif_onesided}`):
  `not_uniformMeasure_zero_three_fourths_unnormalized`.
- Sec. 2 (`lines 424–435`), Rem. 3 (`\label{rem:structural}`): `dyadicCover_scale_pow_two`,
  `dyadicCover_neg`, `dyadicCover_affine_of_lt`, `dyadicCoverAffineEquiv`,
  `dyadicWeight_dyadicCoverAffineEquiv`, `map_uniformMeasure_affine_dyadic`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11094

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

private lemma hasSum_of_tsum_ofReal_dyadic {ι : Type*} {f : ι → ℝ} {r : ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i) (hr : 0 ≤ r)
    (hsum : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal r) : HasSum f r := by
  have hne : ∑' i, ((f i).toNNReal : ℝ≥0∞) ≠ ⊤ := by
    simpa [ENNReal.ofReal] using hsum ▸ ENNReal.ofReal_ne_top
  have hreal : Summable f :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr
      fun i ↦ Real.coe_toNNReal (f i) (hf_nonneg i)
  have htsum : ∑' i, f i = r := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nonneg) hr,
      ENNReal.ofReal_tsum_of_nonneg hf_nonneg hreal, hsum]
  exact htsum ▸ hreal.hasSum

/-! ### Dyadic intervals and cover (Section 2) -/

/-- The set of binary (dyadic) rationals of the form `k * 2 ^ m` with `k` odd and `m : ℤ`. -/
def dyadicRationals : Set ℝ :=
  {x : ℝ | ∃ (k m : ℤ), Odd k ∧ x = (k : ℝ) * (2 : ℝ) ^ m}

/-- Membership characterization for `dyadicRationals`. -/
theorem mem_dyadicRationals_iff (x : ℝ) :
    x ∈ dyadicRationals ↔ ∃ (k m : ℤ), Odd k ∧ x = (k : ℝ) * (2 : ℝ) ^ m := Iff.rfl

private lemma exists_odd_mul_pow_two (n : ℕ) (hn : n ≠ 0) :
    ∃ (k' : ℤ) (v : ℕ), Odd k' ∧ (n : ℤ) = k' * 2 ^ v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hodd : Odd (n : ℤ)
    · exact ⟨n, 0, hodd, by simp⟩
    · have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero
        (by have := Int.even_iff.mp (Int.not_odd_iff_even.mp hodd); omega)
      obtain ⟨q, rfl⟩ := h2; obtain ⟨k', v, hk', hq⟩ := ih q (by omega) (by omega)
      exact ⟨k', v + 1, hk', by push_cast; rw [hq]; ring⟩

/-- Every number `k * 2 ^ m` (`k, m : ℤ`) lies in `insert 0 dyadicRationals`, and conversely. -/
theorem mem_insert_zero_dyadicRationals_iff (x : ℝ) :
    x ∈ insert (0 : ℝ) dyadicRationals ↔ ∃ (k m : ℤ), x = (k : ℝ) * (2 : ℝ) ^ m := by
  constructor
  · rintro (rfl | ⟨k, m, _, rfl⟩); exacts [⟨0, 0, by simp⟩, ⟨k, m, rfl⟩]
  · rintro ⟨k, m, rfl⟩
    by_cases hk : k = 0
    · left; simp [hk]
    · right
      obtain ⟨k', v, hk', hfac⟩ := exists_odd_mul_pow_two k.natAbs (Int.natAbs_ne_zero.mpr hk)
      rcases Int.natAbs_eq k with hpos | hneg
      · refine ⟨k', m + v, hk', ?_⟩; rw [show k = k' * 2 ^ v by linarith]; push_cast
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; ring
      · refine ⟨-k', m + v, hk'.neg, ?_⟩; rw [show k = -(k' * 2 ^ v) by linarith]; push_cast
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; ring

/-- Endpoints `(k * 2 ^ m, (k + 1) * 2 ^ m)` of the dyadic interval indexed by `(k, m) : ℤ × ℤ`.
-/
def dyadicInterval (k m : ℤ) : ℝ × ℝ :=
  ((k : ℝ) * (2 : ℝ) ^ m, ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m)

/-- Unfolding lemma for `dyadicInterval`. -/
theorem dyadicInterval_def (k m : ℤ) :
    dyadicInterval k m = ((k : ℝ) * (2 : ℝ) ^ m, ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m) := rfl

/-- `dyadicInterval` is injective on `ℤ × ℤ`. -/
theorem dyadicInterval_injective :
    Function.Injective (fun km : ℤ × ℤ ↦ dyadicInterval km.1 km.2) := by
  rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h
  have h1 : (k₁ : ℝ) * (2 : ℝ) ^ m₁ = (k₂ : ℝ) * (2 : ℝ) ^ m₂ := congrArg Prod.fst h
  have h2 : ((k₁ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m₁ = ((k₂ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m₂ :=
    congrArg Prod.snd h
  have hpow : (2 : ℝ) ^ m₁ = (2 : ℝ) ^ m₂ := by
    have hd1 : ((k₁ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m₁ - (k₁ : ℝ) * (2 : ℝ) ^ m₁ = (2 : ℝ) ^ m₁ := by
      push_cast; ring
    have hd2 : ((k₂ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m₂ - (k₂ : ℝ) * (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₂ := by
      push_cast; ring
    linarith
  have hm : m₁ = m₂ := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hpow
  subst hm
  have hk : k₁ = k₂ := Int.cast_injective (mul_right_cancel₀ (by positivity : (2 : ℝ) ^ m₁ ≠ 0) h1)
  subst hk; rfl

/-- Maximal dyadic intervals inside `(a, b)`, indexed by `ℤ × ℤ`. -/
def dyadicCover (a b : ℝ) : Set (ℤ × ℤ) :=
  {km | a ≤ (km.1 : ℝ) * (2 : ℝ) ^ km.2 ∧ ((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 ≤ b ∧
    (Even km.1 → b < ((km.1 + 2 : ℤ) : ℝ) * (2 : ℝ) ^ km.2) ∧
    (Odd km.1 → ((km.1 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 < a)}

/-- Classical decidable membership in `dyadicCover a b`. -/
instance instDecidableMemDyadicCover (a b : ℝ) (km : ℤ × ℤ) :
    Decidable (km ∈ dyadicCover a b) := Classical.propDecidable _

/-- Membership characterization for `dyadicCover`. -/
theorem mem_dyadicCover_iff (a b : ℝ) (km : ℤ × ℤ) :
    km ∈ dyadicCover a b ↔
      a ≤ (km.1 : ℝ) * (2 : ℝ) ^ km.2 ∧ ((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 ≤ b ∧
      (Even km.1 → b < ((km.1 + 2 : ℤ) : ℝ) * (2 : ℝ) ^ km.2) ∧
      (Odd km.1 → ((km.1 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 < a) := Iff.rfl

/-- Mixing weight attached to the dyadic interval `(k, m)` for the uniform distribution on
`(a, b)`. -/
def dyadicWeight (a b : ℝ) (km : ℤ × ℤ) : ℝ :=
  if km ∈ dyadicCover a b then (2 : ℝ) ^ km.2 / (b - a) else 0

/-- Unfolding lemma for `dyadicWeight`. -/
theorem dyadicWeight_def (a b : ℝ) (km : ℤ × ℤ) :
    dyadicWeight a b km = if km ∈ dyadicCover a b then (2 : ℝ) ^ km.2 / (b - a) else 0 := rfl

/-- `dyadicCover a b` is empty when `b ≤ a`. -/
theorem dyadicCover_eq_empty_of_le {a b : ℝ} (hba : b ≤ a) : dyadicCover a b = ∅ := by
  ext ⟨k, m⟩; simp only [mem_dyadicCover_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ha, hb, _⟩
  have : (k : ℝ) * (2 : ℝ) ^ m < ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m := by
    have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    push_cast; linarith
  linarith

/-- Outside `dyadicCover a b`, the dyadic weight vanishes. -/
theorem dyadicWeight_eq_zero_of_notMem {a b : ℝ} {km : ℤ × ℤ} (h : km ∉ dyadicCover a b) :
    dyadicWeight a b km = 0 := by rw [dyadicWeight_def, ite_eq_right h]

/-- Dyadic weights are nonnegative for all `a, b : ℝ` and `km : ℤ × ℤ`. -/
theorem dyadicWeight_nonneg (a b : ℝ) (km : ℤ × ℤ) : 0 ≤ dyadicWeight a b km := by
  rw [dyadicWeight_def]; split_ifs with h
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ km.2 := by positivity
    rcases (mem_dyadicCover_iff a b km).mp h with ⟨ha, hb, _⟩
    have : (km.1 : ℝ) * (2 : ℝ) ^ km.2 < ((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 := by
      push_cast; linarith
    exact div_nonneg hpos.le (sub_pos.mpr (by linarith)).le
  · exact le_rfl

private def dyadicSub (k m : ℤ) (a b : ℝ) : Prop :=
  a ≤ (k : ℝ) * (2 : ℝ) ^ m ∧ ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m ≤ b

private lemma dyadic_div_endpoints (k m : ℤ) (d : ℕ) :
    ((k / (2 ^ d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (m + d) ≤ (k : ℝ) * (2 : ℝ) ^ m ∧
      ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m ≤ ((k / (2 ^ d : ℤ) + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (m + d) := by
  set q : ℤ := k / (2 ^ d : ℤ); have h2d_pos : (0 : ℤ) < 2 ^ d := by positivity
  have hr0 : 0 ≤ k % (2 ^ d : ℤ) := Int.emod_nonneg k h2d_pos.ne'
  have hr1 : k % (2 ^ d : ℤ) < 2 ^ d := Int.emod_lt_of_pos k h2d_pos
  have hkr : (2 ^ d : ℤ) * q + k % (2 ^ d : ℤ) = k := Int.mul_ediv_add_emod k (2 ^ d : ℤ)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow : ∀ z : ℤ, (z : ℝ) * (2 : ℝ) ^ (m + d) = ((2 ^ d : ℤ) * z : ℝ) * (2 : ℝ) ^ m :=
    fun z ↦ by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; push_cast; ring
  rw [hpow q, hpow (q + 1)]
  exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (by linarith : (2 ^ d : ℤ) * q ≤ k)) hpos.le,
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by linarith : k + 1 ≤ (2 ^ d : ℤ) * (q + 1)))
      hpos.le⟩

private lemma dyadicOpen_subset_dyadicOpen_div {k m : ℤ} (d : ℕ) :
    Set.Ioo ((k : ℝ) * (2 : ℝ) ^ m) (((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m) ⊆
      Set.Ioo (((k / (2 ^ d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (m + d))
        ((((k / (2 ^ d : ℤ) + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (m + d))) := fun _ hx ↦
  let ⟨hl, hr⟩ := dyadic_div_endpoints k m d
  ⟨lt_of_le_of_lt hl hx.1, lt_of_lt_of_le hx.2 hr⟩

private lemma mem_dyadicCover_iff_dyadicSub (a b : ℝ) (k m : ℤ) :
    (k, m) ∈ dyadicCover a b ↔ dyadicSub k m a b ∧ ¬ dyadicSub (k / 2) (m + 1) a b := by
  have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hmul2 : ∀ z : ℤ, (z : ℝ) * (2 : ℝ) ^ (m + 1) = ((2 * z : ℤ) : ℝ) * (2 : ℝ) ^ m :=
    fun z ↦ by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; push_cast; ring
  rw [mem_dyadicCover_iff]; dsimp only [dyadicSub]; rw [hmul2 (k / 2), hmul2 (k / 2 + 1)]
  rcases hmod with h0 | h1
  · have hk2 : Even k := Int.even_iff.mpr h0
    have hnot : ¬ Odd k := Int.not_odd_iff_even.mpr hk2
    rw [show 2 * (k / 2) = k by omega, show 2 * (k / 2 + 1) = k + 2 by omega]
    simp only [hk2, hnot, true_implies, false_implies, and_true]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨⟨ha, hb⟩, fun hs ↦ by linarith [hs.2]⟩,
      fun ⟨⟨ha, hb⟩, hn⟩ ↦ ⟨ha, hb, lt_of_not_ge fun hle ↦ hn ⟨ha, hle⟩⟩⟩
  · have hk2 : Odd k := Int.odd_iff.mpr h1
    have hnot : ¬ Even k := Int.not_even_iff_odd.mpr hk2
    rw [show 2 * (k / 2) = k - 1 by omega, show 2 * (k / 2 + 1) = k + 1 by omega]
    simp only [hk2, hnot, true_implies, false_implies, true_and]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨⟨ha, hb⟩, fun hs ↦ by linarith [hs.1]⟩,
      fun ⟨⟨ha, hb⟩, hn⟩ ↦ ⟨ha, hb, lt_of_not_ge fun hle ↦ hn ⟨hle, hb⟩⟩⟩

private lemma eq_of_mem_dyadicOpen_inter {q₁ q₂ m : ℤ} {x : ℝ}
    (h1 : x ∈ Set.Ioo ((q₁ : ℝ) * (2 : ℝ) ^ m) (((q₁ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m))
    (h2 : x ∈ Set.Ioo ((q₂ : ℝ) * (2 : ℝ) ^ m) (((q₂ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m)) :
    q₁ = q₂ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hi1 : q₁ < q₂ + 1 := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ hpos).mp (h1.1.trans h2.2))
  have hi2 : q₂ < q₁ + 1 := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ hpos).mp (h2.1.trans h1.2))
  omega

/-- Distinct elements of `dyadicCover a b` index pairwise disjoint open dyadic intervals. -/
theorem dyadicCover_pairwiseDisjoint (a b : ℝ) :
    (dyadicCover a b).PairwiseDisjoint
      (fun km : ℤ × ℤ ↦
        Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)) := by
  intro km₁ h₁ km₂ h₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
  have haux : ∀ {p₁ p₂ : ℤ × ℤ}, p₁ ∈ dyadicCover a b → p₂ ∈ dyadicCover a b → p₁.2 < p₂.2 →
      x ∈ Set.Ioo ((p₁.1 : ℝ) * (2 : ℝ) ^ p₁.2) (((p₁.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p₁.2) →
      x ∈ Set.Ioo ((p₂.1 : ℝ) * (2 : ℝ) ^ p₂.2) (((p₂.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p₂.2) →
      False := fun {p₁ p₂} hp₁ hp₂ hm hx₁' hx₂' ↦ by
    obtain ⟨_, hnot₁⟩ := (mem_dyadicCover_iff_dyadicSub a b p₁.1 p₁.2).mp hp₁
    obtain ⟨hsub₂, _⟩ := (mem_dyadicCover_iff_dyadicSub a b p₂.1 p₂.2).mp hp₂
    set d : ℕ := (p₂.2 - (p₁.2 + 1)).toNat; have hd_eq : (p₁.2 + 1) + d = p₂.2 := by omega
    have hstep1 := dyadicOpen_subset_dyadicOpen_div (k := p₁.1) (m := p₁.2) 1 hx₁'
    simp only [pow_one, Nat.cast_one] at hstep1
    have hstep2 := dyadicOpen_subset_dyadicOpen_div (k := p₁.1 / 2) (m := p₁.2 + 1) d hstep1
    rw [hd_eq] at hstep2
    have hq : (p₁.1 / 2) / (2 ^ d : ℤ) = p₂.1 := eq_of_mem_dyadicOpen_inter hstep2 hx₂'
    rw [← hq, ← hd_eq] at hsub₂
    exact hnot₁ ⟨le_trans hsub₂.1 (dyadic_div_endpoints (p₁.1 / 2) (p₁.2 + 1) d).1,
      le_trans (dyadic_div_endpoints (p₁.1 / 2) (p₁.2 + 1) d).2 hsub₂.2⟩
  rcases lt_trichotomy km₁.2 km₂.2 with hm | hm | hm
  · exact haux h₁ h₂ hm hx₁ hx₂
  · exact hne (Prod.ext (eq_of_mem_dyadicOpen_inter (hm ▸ hx₁) hx₂) hm)
  · exact haux h₂ h₁ hm hx₂ hx₁

/-- The union of the open dyadic intervals in `dyadicCover a b` agrees with `Set.Ioo a b` up to a
countable (hence Lebesgue-null) set. -/
theorem dyadicCover_iUnion_ae_eq_Ioo (a b : ℝ) :
    (⋃ km ∈ dyadicCover a b,
      Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2))
      =ᵐ[volume] Set.Ioo a b := by
  let U := ⋃ km ∈ dyadicCover a b,
    Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)
  let D : Set ℝ := insert (0 : ℝ) dyadicRationals
  have hD_count : D.Countable := by
    have h_eq : D = Set.range (fun km : ℤ × ℤ ↦ (km.1 : ℝ) * (2 : ℝ) ^ km.2) := by
      ext x; rw [mem_insert_zero_dyadicRationals_iff, Set.mem_range]; simp [Prod.exists, eq_comm]
    exact h_eq ▸ Set.countable_range _
  have hU_sub : U ⊆ Set.Ioo a b := Set.iUnion₂_subset fun km hkm _ hx ↦ by
    rcases (mem_dyadicCover_iff a b km).mp hkm with ⟨ha, hb, _⟩
    exact ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
  have hIoo_sub : Set.Ioo a b \ D ⊆ U := by
    intro x ⟨hx, hxD⟩
    have hx_ne : ∀ (k m : ℤ), x ≠ (k : ℝ) * (2 : ℝ) ^ m := fun k m h ↦
      hxD ((mem_insert_zero_dyadicRationals_iff x).mpr ⟨k, m, h⟩)
    set δ : ℝ := min (x - a) (b - x)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt δ⁻¹ (by norm_num : (1 : ℝ) < 2)
    let m₀ : ℤ := -(n₀ : ℤ)
    have hm₀_lt : (2 : ℝ) ^ m₀ < δ := by rw [zpow_neg, zpow_natCast]; exact inv_lt_of_inv_lt₀ hδ hn₀
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (b - a) (by norm_num : (1 : ℝ) < 2)
    let k₀ : ℤ := ⌊x * (2 : ℝ) ^ (-m₀)⌋; have hm₀_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
    have hcancel : (x * (2 : ℝ) ^ (-m₀)) * (2 : ℝ) ^ m₀ = x := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
    have hk₀_lt : (k₀ : ℝ) * (2 : ℝ) ^ m₀ < x := lt_of_le_of_ne
      ((mul_le_mul_of_nonneg_right (Int.floor_le _) hm₀_pos.le).trans_eq hcancel) (hx_ne k₀ m₀).symm
    have hlt_k₀1 : x < ((k₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m₀ :=
      hcancel ▸ by push_cast; exact mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hm₀_pos
    have hsub₀ : dyadicSub k₀ m₀ a b := by
      have hdiff : ((k₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m₀ - (k₀ : ℝ) * (2 : ℝ) ^ m₀ = (2 : ℝ) ^ m₀ := by
        push_cast; ring
      constructor <;> linarith [min_le_left (x - a) (b - x), min_le_right (x - a) (b - x)]
    let P_m : ℤ → Prop := fun m ↦ ∃ k : ℤ,
      x ∈ Set.Ioo ((k : ℝ) * (2 : ℝ) ^ m) (((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m) ∧ dyadicSub k m a b
    classical
    let S : Finset ℤ := (Finset.Icc m₀ (M : ℤ)).filter P_m
    have hm₀_mem : m₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, k₀, ⟨hk₀_lt, hlt_k₀1⟩, hsub₀⟩
    let m : ℤ := S.max' ⟨m₀, hm₀_mem⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨m₀, hm₀_mem⟩
    rcases (Finset.mem_filter.mp hm_mem).2 with ⟨k, hxkm, hsub_km⟩
    have hnot_parent : ¬ dyadicSub (k / 2) (m + 1) a b := fun hpar ↦ by
      have hlen : ((k / 2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (m + 1) -
          ((k / 2 : ℤ) : ℝ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) := by push_cast; ring
      have h2m1_lt : (2 : ℝ) ^ (m + 1) < (2 : ℝ) ^ (M : ℤ) :=
        (zpow_natCast (2 : ℝ) M).symm ▸ lt_of_le_of_lt (by linarith [hpar.1, hpar.2]) hM
      have hm1_lt_M : m + 1 < (M : ℤ) :=
        (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).lt_iff_lt.mp h2m1_lt
      have hm_ge : m₀ ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
      have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hm1_lt_M.le⟩, k / 2,
          by simpa [pow_one] using dyadicOpen_subset_dyadicOpen_div (k := k) (m := m) 1 hxkm, hpar⟩
      have := Finset.le_max' S (m + 1) hm1_mem; omega
    exact Set.mem_biUnion ((mem_dyadicCover_iff_dyadicSub a b k m).mpr ⟨hsub_km, hnot_parent⟩) hxkm
  have hae_diff : ∀ᵐ x ∂volume, x ∉ D :=
    ae_iff.mpr (measure_mono_null (fun x hx ↦ by simpa using hx) (hD_count.measure_zero volume))
  filter_upwards [hae_diff] with x hxD
  exact ⟨fun hxU ↦ hU_sub hxU, fun hxI ↦ hIoo_sub ⟨hxI, hxD⟩⟩

/-- For `a < b`, the dyadic weights sum to `1`. -/
theorem hasSum_dyadicWeight {a b : ℝ} (hab : a < b) : HasSum (dyadicWeight a b) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hU_eq : volume (⋃ km ∈ dyadicCover a b,
      Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)) =
      ENNReal.ofReal (b - a) := by
    rw [measure_congr (dyadicCover_iUnion_ae_eq_Ioo a b), Real.volume_Ioo]
  have hU_sum : volume (⋃ km ∈ dyadicCover a b,
      Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)) =
      ∑' km : ℤ × ℤ, ENNReal.ofReal (dyadicWeight a b km * (b - a)) := by
    rw [measure_biUnion (Set.to_countable _) (dyadicCover_pairwiseDisjoint a b)
        (fun _ _ ↦ measurableSet_Ioo),
      tsum_subtype (dyadicCover a b) (fun km ↦ volume (Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2)
        (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)))]
    refine tsum_congr fun km ↦ ?_
    by_cases hkm : km ∈ dyadicCover a b
    · rw [Set.indicator_of_mem hkm, Real.volume_Ioo, dyadicWeight_def, ite_eq_left hkm]
      have hlen : ((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 - (km.1 : ℝ) * (2 : ℝ) ^ km.2 =
          (2 : ℝ) ^ km.2 := by push_cast; ring
      rw [hlen, div_mul_cancel₀ _ hba.ne']
    · rw [Set.indicator_of_notMem hkm, dyadicWeight_eq_zero_of_notMem hkm, zero_mul,
        ENNReal.ofReal_zero]
  have hsum_ba : HasSum (fun km : ℤ × ℤ ↦ dyadicWeight a b km * (b - a)) (b - a) :=
    hasSum_of_tsum_ofReal_dyadic (fun km ↦ mul_nonneg (dyadicWeight_nonneg a b km) hba.le) hba.le
      (hU_sum.symm.trans hU_eq)
  simpa [mul_div_cancel_right₀ _ hba.ne', div_self hba.ne'] using hsum_ba.div_const (b - a)

/-- For each dyadic index `km : ℤ × ℤ`, `(a, b) ↦ dyadicWeight a b km` is jointly measurable on
`ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_dyadicWeight (km : ℤ × ℤ) :
    Measurable (fun p : ℝ × ℝ ↦ dyadicWeight p.1 p.2 km) := by
  have heq : {p : ℝ × ℝ | km ∈ dyadicCover p.1 p.2} =
      {p : ℝ × ℝ | p.1 ≤ (km.1 : ℝ) * (2 : ℝ) ^ km.2} ∩
      {p : ℝ × ℝ | ((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 ≤ p.2} ∩
      {p : ℝ × ℝ | Even km.1 → p.2 < ((km.1 + 2 : ℤ) : ℝ) * (2 : ℝ) ^ km.2} ∩
      {p : ℝ × ℝ | Odd km.1 → ((km.1 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 < p.1} := by
    ext p; simp only [dyadicCover, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have h3 : MeasurableSet
      {p : ℝ × ℝ | Even km.1 → p.2 < ((km.1 + 2 : ℤ) : ℝ) * (2 : ℝ) ^ km.2} := by
    by_cases he : Even km.1
    · simp only [he, true_implies]; exact measurableSet_lt measurable_snd measurable_const
    · simp only [he, false_implies]; exact MeasurableSet.univ
  have h4 : MeasurableSet
      {p : ℝ × ℝ | Odd km.1 → ((km.1 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 < p.1} := by
    by_cases ho : Odd km.1
    · simp only [ho, true_implies]; exact measurableSet_lt measurable_const measurable_fst
    · simp only [ho, false_implies]; exact MeasurableSet.univ
  have hset : MeasurableSet {p : ℝ × ℝ | km ∈ dyadicCover p.1 p.2} :=
    heq ▸ (((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)).inter h3).inter h4
  simp only [dyadicWeight_def]
  exact Measurable.ite hset (measurable_const.div (measurable_snd.sub measurable_fst))
    measurable_const

/-- Every nondegenerate uniform distribution `uniformMeasure a b` (`a < b`) is a discrete mixture
of the dyadic uniform distributions `uniformMeasure (k * 2 ^ m) ((k + 1) * 2 ^ m)` with weights
`dyadicWeight a b (k, m)`. -/
theorem uniformMeasure_eq_sum_dyadic {a b : ℝ} (hab : a < b) :
    uniformMeasure a b =
      Measure.sum (fun km : ℤ × ℤ ↦ ENNReal.ofReal (dyadicWeight a b km) •
        uniformMeasure ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  ext A hA; rw [uniformMeasure_apply, measure_sum_ofReal_smul_apply _ _ hA]
  have hU_inter : A ∩ Set.Ioc a b =ᵐ[volume] (⋃ km ∈ dyadicCover a b,
      A ∩ Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)) := by
    have h2 := (ae_eq_set_inter (Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
      (dyadicCover_iUnion_ae_eq_Ioo a b)).symm
    rw [Set.inter_iUnion₂] at h2
    exact ((ae_eq_set_inter (Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
      Ioo_ae_eq_Ioc).symm).trans h2
  have hdisj : (dyadicCover a b).PairwiseDisjoint (fun km : ℤ × ℤ ↦
      A ∩ Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)) :=
    fun _ h₁ _ h₂ hne ↦ (dyadicCover_pairwiseDisjoint a b h₁ h₂ hne).mono
      Set.inter_subset_right Set.inter_subset_right
  calc (ENNReal.ofReal (b - a))⁻¹ * volume (A ∩ Set.Ioc a b)
      = (ENNReal.ofReal (b - a))⁻¹ * volume (⋃ km ∈ dyadicCover a b, A ∩ Set.Ioo
          ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)) :=
          by rw [measure_congr hU_inter]
    _ = ∑' km : dyadicCover a b, (ENNReal.ofReal (b - a))⁻¹ * volume (A ∩ Set.Ioo
          ((km.1.1 : ℝ) * (2 : ℝ) ^ km.1.2) (((km.1.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.1.2)) := by
          rw [measure_biUnion (Set.to_countable _) hdisj (fun _ _ ↦ hA.inter measurableSet_Ioo),
            ENNReal.tsum_mul_left]
    _ = ∑' km : ℤ × ℤ, ENNReal.ofReal (dyadicWeight a b km) * uniformMeasure
          ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2) A := by
          rw [tsum_subtype (dyadicCover a b) (fun km ↦ (ENNReal.ofReal (b - a))⁻¹ * volume (A ∩
            Set.Ioo ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)))]
          refine tsum_congr fun km ↦ ?_
          by_cases hkm : km ∈ dyadicCover a b
          · rw [Set.indicator_of_mem hkm,
              measure_congr (ae_eq_set_inter
                (Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A) Ioo_ae_eq_Ioc),
              uniformMeasure_apply, dyadicWeight_def, ite_eq_left hkm]
            have hlen : ((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2 - (km.1 : ℝ) * (2 : ℝ) ^ km.2 =
                (2 : ℝ) ^ km.2 := by push_cast; ring
            have hpow : (0 : ℝ) < (2 : ℝ) ^ km.2 := by positivity
            rw [hlen, div_eq_mul_inv, ENNReal.ofReal_mul hpow.le, ENNReal.ofReal_inv_of_pos hba,
              mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ km.2)),
              mul_left_comm (ENNReal.ofReal (b - a))⁻¹ (ENNReal.ofReal ((2 : ℝ) ^ km.2))⁻¹,
              ← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ km.2)),
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpow).ne' ENNReal.ofReal_ne_top,
              one_mul]
          · rw [Set.indicator_of_notMem hkm, dyadicWeight_eq_zero_of_notMem hkm,
              ENNReal.ofReal_zero, zero_mul]

/-- The full parametric family of nondegenerate uniform distributions
`{uniformMeasure p.1 p.2 | p.1 < p.2}` has a discrete mixture representation. -/
theorem hasDiscreteMixtureRepr_uniformMeasure :
    HasDiscreteMixtureRepr
      (fun p : {p : ℝ × ℝ // p.1 < p.2} ↦ uniformMeasure p.1.1 p.1.2) := by
  refine ⟨ℤ × ℤ, inferInstance,
    fun km ↦ uniformMeasure ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2),
    fun p km ↦ dyadicWeight p.1.1 p.1.2 km, ?_, fun p km ↦ dyadicWeight_nonneg p.1.1 p.1.2 km,
    fun p ↦ hasSum_dyadicWeight p.2, fun p ↦ uniformMeasure_eq_sum_dyadic p.2⟩
  intro km; have hpow : (0 : ℝ) < (2 : ℝ) ^ km.2 := by positivity
  exact isProbabilityMeasure_uniformMeasure (by push_cast; linarith)

/-! ### Affine transport and structural invariance -/

private lemma uniformMeasure_map_neg (a b : ℝ) :
    (uniformMeasure a b).map (fun x ↦ -x) = uniformMeasure (-b) (-a) := by
  rcases le_or_gt b a with hba | hab
  · simp [uniformMeasure_eq_zero_of_le hba, uniformMeasure_eq_zero_of_le (by linarith : -a ≤ -b)]
  · rw [show (fun x : ℝ ↦ -x) = fun x ↦ 0 + (-1) * x from funext fun _ ↦ by ring,
      uniformMeasure_eq_withDensity, map_affine_withDensity_volume _ (by norm_num),
      uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (-a), (volume : Measure ℝ).ae_ne (-b)]
      with y hya hyb
    rw [affineDensity_apply, pdf.uniformPDF_ite, pdf.uniformPDF_ite, Real.volume_Ioc,
      Real.volume_Ioc]
    have hinv : ENNReal.ofReal |(-1 : ℝ)|⁻¹ * (ENNReal.ofReal (b - a))⁻¹ =
        (ENNReal.ofReal (-a - -b))⁻¹ := by
      rw [abs_neg, abs_one, inv_one, ENNReal.ofReal_one, one_mul, show -a - -b = b - a by ring]
    have hm : (y - 0) / (-1) ∈ Set.Ioc a b ↔ y ∈ Set.Ioc (-b) (-a) := by
      simp only [Set.mem_Ioc, sub_zero, div_neg, div_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (by linarith) hyb.symm, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (by linarith) (fun h ↦ hya (by linarith)), by linarith⟩⟩
    by_cases hy_mem : y ∈ Set.Ioc (-b) (-a)
    · rw [ite_eq_left (hm.mpr hy_mem), ite_eq_left hy_mem, hinv]
    · rw [ite_eq_right (by rwa [hm]), ite_eq_right hy_mem, mul_zero]

/-- Pushing a uniform distribution forward along `x ↦ c * x + d` with `c > 0` gives the uniform
distribution on `(c * a + d, c * b + d)`. -/
theorem uniformMeasure_map_affine_of_pos (a b d : ℝ) {c : ℝ} (hc : 0 < c) :
    (uniformMeasure a b).map (fun x ↦ c * x + d) = uniformMeasure (c * a + d) (c * b + d) := by
  rcases le_or_gt b a with hba | hab
  · simp [uniformMeasure_eq_zero_of_le hba,
      uniformMeasure_eq_zero_of_le (by nlinarith : c * b + d ≤ c * a + d)]
  · rw [← map_uniformMeasure_affine hab,
      ← map_uniformMeasure_affine (by nlinarith : c * a + d < c * b + d),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext x; dsimp; ring

/-- Translating a uniform distribution shifts both endpoints by the translation constant. -/
theorem uniformMeasure_map_add_const (a b θ : ℝ) :
    (uniformMeasure a b).map (fun x ↦ x + θ) = uniformMeasure (a + θ) (b + θ) := by
  simpa using uniformMeasure_map_affine_of_pos a b θ zero_lt_one

/-- Pushing a uniform distribution forward along `x ↦ c * x + d` with `c < 0` gives the uniform
distribution on `(c * b + d, c * a + d)`. -/
theorem uniformMeasure_map_affine_of_neg (a b d : ℝ) {c : ℝ} (hc : c < 0) :
    (uniformMeasure a b).map (fun x ↦ c * x + d) = uniformMeasure (c * b + d) (c * a + d) := by
  have hcomp : (fun x : ℝ ↦ c * x + d) = (fun x ↦ (-c) * x + d) ∘ (fun x ↦ -x) := by
    ext x; dsimp; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), uniformMeasure_map_neg,
    uniformMeasure_map_affine_of_pos _ _ _ (neg_pos.mpr hc)]
  ring_nf

/-- Scaling `(a, b)` by `2 ^ r` (`r : ℤ`) shifts the dyadic scale index in `dyadicCover` by `r`.
-/
theorem dyadicCover_scale_pow_two (a b : ℝ) (k m r : ℤ) :
    (k, m + r) ∈ dyadicCover ((2 : ℝ) ^ r * a) ((2 : ℝ) ^ r * b) ↔
      (k, m) ∈ dyadicCover a b := by
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hmul : ∀ c : ℝ, c * (2 : ℝ) ^ (m + r) = (2 : ℝ) ^ r * (c * (2 : ℝ) ^ m) := fun c ↦ by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  simp only [mem_dyadicCover_iff, hmul, mul_le_mul_iff_right₀ h2r, mul_lt_mul_iff_right₀ h2r]

/-- Reflecting `(a, b)` to `(-b, -a)` sends `(k, m) ∈ dyadicCover a b` to
`(-k - 1, m) ∈ dyadicCover (-b) (-a)`. -/
theorem dyadicCover_neg (a b : ℝ) (k m : ℤ) :
    (-k - 1, m) ∈ dyadicCover (-b) (-a) ↔ (k, m) ∈ dyadicCover a b := by
  simp only [mem_dyadicCover_iff]
  have hpar1 : Even (-k - 1) ↔ Odd k :=
    ⟨fun ⟨t, ht⟩ ↦ ⟨-t - 1, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨-t - 1, by omega⟩⟩
  have hpar2 : Odd (-k - 1) ↔ Even k :=
    ⟨fun ⟨t, ht⟩ ↦ ⟨-t - 1, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨-t - 1, by omega⟩⟩
  rw [hpar1, hpar2,
    show ((-k - 1 : ℤ) : ℝ) * (2 : ℝ) ^ m = -(((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m) by
      push_cast; ring,
    show (((-k - 1 + 1 : ℤ) : ℝ)) * (2 : ℝ) ^ m = -((k : ℝ) * (2 : ℝ) ^ m) by push_cast; ring,
    show (((-k - 1 + 2 : ℤ) : ℝ)) * (2 : ℝ) ^ m = -(((k - 1 : ℤ) : ℝ) * (2 : ℝ) ^ m) by
      push_cast; ring,
    show (((-k - 1 - 1 : ℤ) : ℝ)) * (2 : ℝ) ^ m = -(((k + 2 : ℤ) : ℝ) * (2 : ℝ) ^ m) by
      push_cast; ring]
  simp only [neg_le_neg_iff, neg_lt_neg_iff]; tauto

/-- Under `T(x) = 2 ^ r * x + j * 2 ^ s`, a dyadic interval `(k, m)` with `m + r < s` belongs to
`dyadicCover a b` iff its image `(k + j * 2 ^ (s - (m + r)).toNat, m + r)` belongs to
`dyadicCover (T a) (T b)`. -/
theorem dyadicCover_affine_of_lt (a b : ℝ) {k m r j s : ℤ} (hmrs : m + r < s) :
    (k + j * (2 ^ (s - (m + r)).toNat : ℤ), m + r) ∈
        dyadicCover ((2 : ℝ) ^ r * a + (j : ℝ) * (2 : ℝ) ^ s)
          ((2 : ℝ) ^ r * b + (j : ℝ) * (2 : ℝ) ^ s) ↔
      (k, m) ∈ dyadicCover a b := by
  set d : ℕ := (s - (m + r)).toNat; have hd_pos : 1 ≤ d := by omega
  have hd_eq : (m + r) + d = s := by omega
  have heven_shift : Even (j * (2 ^ d : ℤ)) := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hd_pos
    exact ⟨j * 2 ^ d', by rw [hd', pow_succ']; ring⟩
  have hpar_e : Even (k + j * (2 ^ d : ℤ)) ↔ Even k :=
    ⟨fun h ↦ by simpa using h.sub heven_shift, fun h ↦ h.add heven_shift⟩
  have hpar_o : Odd (k + j * (2 ^ d : ℤ)) ↔ Odd k := by
    rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd, hpar_e]
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hshift : ∀ z : ℤ, ((z + j * (2 ^ d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (m + r) =
      (2 : ℝ) ^ r * ((z : ℝ) * (2 : ℝ) ^ m) + (j : ℝ) * (2 : ℝ) ^ s := fun z ↦ by
    have hs_eq : (2 : ℝ) ^ s = (2 : ℝ) ^ (m + r) * ((2 ^ d : ℤ) : ℝ) := by
      rw [← hd_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; push_cast; ring
    rw [hs_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  simp only [mem_dyadicCover_iff, hpar_e, hpar_o]
  rw [show k + j * (2 ^ d : ℤ) + 1 = (k + 1) + j * (2 ^ d : ℤ) by ring,
    show k + j * (2 ^ d : ℤ) + 2 = (k + 2) + j * (2 ^ d : ℤ) by ring,
    show k + j * (2 ^ d : ℤ) - 1 = (k - 1) + j * (2 ^ d : ℤ) by ring,
    hshift k, hshift (k + 1), hshift (k + 2), hshift (k - 1)]
  simp only [add_le_add_iff_right, add_lt_add_iff_right, mul_le_mul_iff_right₀ h2r,
    mul_lt_mul_iff_right₀ h2r]

/-- When `(2 : ℝ) ^ r * (b - a) < (2 : ℝ) ^ s`, the affine map `T(x) = 2 ^ r * x + j * 2 ^ s`
induces a bijection between `dyadicCover a b` and `dyadicCover (T a) (T b)`. -/
def dyadicCoverAffineEquiv {a b : ℝ} {r j s : ℤ}
    (hlen : (2 : ℝ) ^ r * (b - a) < (2 : ℝ) ^ s) :
    dyadicCover a b ≃
      dyadicCover ((2 : ℝ) ^ r * a + (j : ℝ) * (2 : ℝ) ^ s)
        ((2 : ℝ) ^ r * b + (j : ℝ) * (2 : ℝ) ^ s) where
  toFun km := by
    refine ⟨(km.1.1 + j * (2 ^ (s - (km.1.2 + r)).toNat : ℤ), km.1.2 + r), ?_⟩
    have hmrs : km.1.2 + r < s := by
      rcases (mem_dyadicCover_iff a b km.1).mp km.2 with ⟨ha, hb, _⟩
      have hlen_km : ((km.1.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.1.2 -
          (km.1.1 : ℝ) * (2 : ℝ) ^ km.1.2 = (2 : ℝ) ^ km.1.2 := by push_cast; ring
      have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hpow : (2 : ℝ) ^ (km.1.2 + r) < (2 : ℝ) ^ s := calc
        (2 : ℝ) ^ (km.1.2 + r) = (2 : ℝ) ^ r * (2 : ℝ) ^ km.1.2 := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
        _ ≤ (2 : ℝ) ^ r * (b - a) := mul_le_mul_of_nonneg_left (by linarith) h2r.le
        _ < (2 : ℝ) ^ s := hlen
      exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).lt_iff_lt.mp hpow
    exact (dyadicCover_affine_of_lt a b hmrs).mpr km.2
  invFun km' := by
    refine ⟨(km'.1.1 - j * (2 ^ (s - km'.1.2).toNat : ℤ), km'.1.2 - r), ?_⟩
    have hmrs : km'.1.2 < s := by
      rcases (mem_dyadicCover_iff _ _ km'.1).mp km'.2 with ⟨ha, hb, _⟩
      have hlen_km : ((km'.1.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km'.1.2 -
          (km'.1.1 : ℝ) * (2 : ℝ) ^ km'.1.2 = (2 : ℝ) ^ km'.1.2 := by push_cast; ring
      exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).lt_iff_lt.mp (by linarith)
    exact ((dyadicCover_affine_of_lt a b (k := km'.1.1 - j * (2 ^ (s - km'.1.2).toNat : ℤ))
      (m := km'.1.2 - r) (r := r) (j := j) (s := s) (by omega)).mp
      (by simp [sub_add_cancel, km'.2]))
  left_inv km := by ext <;> dsimp <;> simp
  right_inv km' := by ext <;> dsimp <;> simp

/-- Under the hypotheses of `dyadicCoverAffineEquiv`, transporting a cell in `dyadicCover a b`
along the affine bijection preserves `dyadicWeight`. -/
theorem dyadicWeight_dyadicCoverAffineEquiv {a b : ℝ} (hab : a < b) {r j s : ℤ}
    (hlen : (2 : ℝ) ^ r * (b - a) < (2 : ℝ) ^ s) (km : dyadicCover a b) :
    dyadicWeight ((2 : ℝ) ^ r * a + (j : ℝ) * (2 : ℝ) ^ s)
        ((2 : ℝ) ^ r * b + (j : ℝ) * (2 : ℝ) ^ s)
        ((dyadicCoverAffineEquiv (j := j) hlen km).1) =
      dyadicWeight a b km := by
  have hmem := (dyadicCoverAffineEquiv (j := j) hlen km).2
  have hsnd : (dyadicCoverAffineEquiv (j := j) hlen km).1.2 = km.1.2 + r := rfl
  rw [dyadicWeight_def, ite_eq_left hmem, dyadicWeight_def, ite_eq_left km.2, hsnd,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [show ((2 : ℝ) ^ r * b + (j : ℝ) * (2 : ℝ) ^ s) -
      ((2 : ℝ) ^ r * a + (j : ℝ) * (2 : ℝ) ^ s) = (2 : ℝ) ^ r * (b - a) by ring]
  field_simp

/-- The countable collection of uniform distributions with endpoints in `insert 0 dyadicRationals`
is invariant under affine maps `x ↦ c * x + d` with `|c| = 2 ^ r` (`r : ℤ`) and
`d ∈ insert 0 dyadicRationals`. -/
theorem map_uniformMeasure_affine_dyadic {p q : ℝ}
    (hp : p ∈ insert (0 : ℝ) dyadicRationals) (hq : q ∈ insert (0 : ℝ) dyadicRationals)
    (hpq : p < q) {c d : ℝ} {r : ℤ} (hc : |c| = (2 : ℝ) ^ r)
    (hd : d ∈ insert (0 : ℝ) dyadicRationals) :
    ∃ (p' q' : ℝ), p' ∈ insert (0 : ℝ) dyadicRationals ∧
      q' ∈ insert (0 : ℝ) dyadicRationals ∧ p' < q' ∧
      (uniformMeasure p q).map (fun x ↦ c * x + d) = uniformMeasure p' q' := by
  rw [mem_insert_zero_dyadicRationals_iff] at hp hq hd
  rcases hp with ⟨k₁, m₁, rfl⟩; rcases hq with ⟨k₂, m₂, rfl⟩; rcases hd with ⟨j, s, rfl⟩
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hpow_nat : ∀ a b : ℤ, a ≤ b →
      (2 : ℝ) ^ b = ((2 ^ (b - a).toNat : ℤ) : ℝ) * (2 : ℝ) ^ a := fun a b hab ↦ by
    have ha : a + ((b - a).toNat : ℤ) = b := by omega
    conv_lhs => rw [← ha, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    push_cast; ring
  have hadd_dyadic : ∀ (k m : ℤ) (s₀ : ℝ), s₀ = 1 ∨ s₀ = -1 →
      ∃ (k' m' : ℤ), s₀ * (2 : ℝ) ^ r * ((k : ℝ) * (2 : ℝ) ^ m) + (j : ℝ) * (2 : ℝ) ^ s =
        (k' : ℝ) * (2 : ℝ) ^ m' := fun k m s₀ hs₀ ↦ by
    let m' := min (m + r) s
    have h1 := hpow_nat m' (m + r) (min_le_left _ _); have h2 := hpow_nat m' s (min_le_right _ _)
    have hsplit : (2 : ℝ) ^ r * ((k : ℝ) * (2 : ℝ) ^ m) = (k : ℝ) * (2 : ℝ) ^ (m + r) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rcases hs₀ with rfl | rfl
    · refine ⟨k * 2 ^ (m + r - m').toNat + j * 2 ^ (s - m').toNat, m', ?_⟩
      rw [one_mul, hsplit, h1, h2]; push_cast; ring
    · refine ⟨-(k * 2 ^ (m + r - m').toNat) + j * 2 ^ (s - m').toNat, m', ?_⟩
      calc -(1 : ℝ) * (2 : ℝ) ^ r * ((k : ℝ) * (2 : ℝ) ^ m) + (j : ℝ) * (2 : ℝ) ^ s
        _ = -((2 : ℝ) ^ r * ((k : ℝ) * (2 : ℝ) ^ m)) + (j : ℝ) * (2 : ℝ) ^ s := by ring
        _ = -(k : ℝ) * (2 : ℝ) ^ (m + r) + (j : ℝ) * (2 : ℝ) ^ s := by rw [hsplit]; ring
        _ = ((-(k * 2 ^ (m + r - m').toNat) + j * 2 ^ (s - m').toNat : ℤ) : ℝ) * (2 : ℝ) ^ m' :=
            by rw [h1, h2]; push_cast; ring
  rcases abs_eq (by positivity : 0 ≤ (2 : ℝ) ^ r) |>.mp hc with rfl | rfl
  · obtain ⟨k₁', m₁', h₁⟩ := hadd_dyadic k₁ m₁ 1 (Or.inl rfl)
    obtain ⟨k₂', m₂', h₂⟩ := hadd_dyadic k₂ m₂ 1 (Or.inl rfl); rw [one_mul] at h₁ h₂
    exact ⟨_, _, (mem_insert_zero_dyadicRationals_iff _).mpr ⟨k₁', m₁', h₁⟩,
      (mem_insert_zero_dyadicRationals_iff _).mpr ⟨k₂', m₂', h₂⟩, by nlinarith,
      uniformMeasure_map_affine_of_pos _ _ _ h2r⟩
  · obtain ⟨k₁', m₁', h₁⟩ := hadd_dyadic k₁ m₁ (-1) (Or.inr rfl)
    obtain ⟨k₂', m₂', h₂⟩ := hadd_dyadic k₂ m₂ (-1) (Or.inr rfl); rw [neg_one_mul] at h₁ h₂
    exact ⟨_, _, (mem_insert_zero_dyadicRationals_iff _).mpr ⟨k₂', m₂', h₂⟩,
      (mem_insert_zero_dyadicRationals_iff _).mpr ⟨k₁', m₁', h₁⟩, by nlinarith,
      uniformMeasure_map_affine_of_neg _ _ _ (neg_lt_zero.mpr h2r)⟩

/-- Counterexample showing that the unnormalized weights $2^{j_k}$ at $\theta = 3/4 = 2^{-1} +
2^{-2}$ yield total mass $6 \ne 1$, so the resulting measure is neither a probability measure nor
equal to `uniformMeasure 0 (3 / 4)`. -/
theorem not_uniformMeasure_zero_three_fourths_unnormalized :
    uniformMeasure 0 (3 / 4) ≠
      ((2 : ℝ≥0∞) ^ (1 : ℕ) • uniformMeasure 0 (1 / 2) +
        (2 : ℝ≥0∞) ^ (2 : ℕ) • uniformMeasure (1 / 2) (3 / 4)) ∧
    ¬ IsProbabilityMeasure
      ((2 : ℝ≥0∞) ^ (1 : ℕ) • uniformMeasure 0 (1 / 2) +
        (2 : ℝ≥0∞) ^ (2 : ℕ) • uniformMeasure (1 / 2) (3 / 4)) := by
  have h1 := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := isProbabilityMeasure_uniformMeasure (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  have h3 := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 3 / 4)
  have hmass : ((2 : ℝ≥0∞) ^ (1 : ℕ) • uniformMeasure 0 (1 / 2) +
      (2 : ℝ≥0∞) ^ (2 : ℕ) • uniformMeasure (1 / 2) (3 / 4)) Set.univ = 6 := by
    simp only [add_apply, smul_apply, smul_eq_mul, h1.measure_univ, h2.measure_univ, mul_one]
    norm_num
  refine ⟨fun h ↦ ?_, fun hp ↦ ?_⟩
  · have := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h
    rw [h3.measure_univ, hmass] at this; norm_num at this
  · have := hp.measure_univ; rw [hmass] at this; norm_num at this

/-- Counterexample to unconditional invariance of the dyadic interval family under binary rational
shifts: shifting `dyadicInterval 0 0 = (0, 1)` by `1 / 2` produces `(1 / 2, 3 / 2)`, which is not in
the range of `dyadicInterval`. -/
theorem not_dyadicInterval_add_half_mem_range :
    ((0 : ℝ) + 1 / 2, (1 : ℝ) + 1 / 2) ∉
      Set.range (fun km : ℤ × ℤ ↦ dyadicInterval km.1 km.2) := by
  rintro ⟨⟨k, m⟩, hkm⟩
  have h1 : (k : ℝ) * (2 : ℝ) ^ m = 1 / 2 := by
    have := congrArg Prod.fst hkm; dsimp [dyadicInterval] at this; linarith
  have h2 : ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m = 3 / 2 := by
    have := congrArg Prod.snd hkm; dsimp [dyadicInterval] at this; linarith
  have hpow : (2 : ℝ) ^ m = 1 := by
    have : ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m - (k : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ m := by
      push_cast; ring
    linarith
  have hm : m = 0 :=
    (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective (by simpa using hpow)
  subst hm; simp only [zpow_zero, mul_one] at h1
  have : 2 * k = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
  omega

/-- Counterexample to unconditional equivariance of `dyadicCover` under integer shifts:
`(0, 0) ∈ dyadicCover (-1.1) 1.9`, yet shifting by `1` maps `(0, 1)` to `(1, 2)` (`(1, 0)`),
which is not in `dyadicCover (-0.1) 2.9` because `(0, 2)` lies inside `(-0.1, 2.9)`. -/
theorem not_dyadicCover_add_one_iff :
    (0, 0) ∈ dyadicCover (-1.1 : ℝ) (1.9 : ℝ) ∧
      (1, 0) ∉ dyadicCover ((-1.1 : ℝ) + 1) ((1.9 : ℝ) + 1) := by
  constructor
  · rw [mem_dyadicCover_iff]
    exact ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, fun ho ↦ (Int.not_odd_zero ho).elim⟩
  · rw [mem_dyadicCover_iff]
    rintro ⟨_, _, _, hodd⟩
    have := hodd (by decide : Odd (1 : ℤ))
    norm_num at this

end Papers.arxiv_2206_11094
