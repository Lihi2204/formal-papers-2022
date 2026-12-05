module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.Defs
public import «Papers».arxiv_2211_17199.GeneralUtilitarian
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximizing Rawlsian Social Welfare

Formalizes Section 4.3 (`sec:rawlsian`, `main.tex:1248-1318`) and Appendix A.5
(`main.tex:2159-2336`) of Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz,
*"Resource Sharing Through Multi-Round Matchings"* (`arXiv:2211.17199`).

## Main definitions

* `Papers.«arxiv-2211.17199».fareySet`: the set `F = {k₁ / k₂ | 1 ≤ k₁ ≤ k₂ ≤ k} ∪ {0}`
  (`main.tex:1275`).
* `Papers.«arxiv-2211.17199».descRank`: the 1-indexed rank `π : F → {1, …, |F|}` in descending
  order (`main.tex:1276-1277`).
* `Papers.«arxiv-2211.17199».rawlsianXi`, `Papers.«arxiv-2211.17199».rawlsianDelta`,
  `Papers.«arxiv-2211.17199».rawlsianBenefit`: the Rawlsian weight function
  `ξ(q) = (nk)^{π(q)} / (nk)^{|F|}`, incremental benefit `δ_i(ℓ) = ξ((ℓ - 1) / ρ_i)`, and
  cumulative benefit `μ_i` (`main.tex:1278-1288`).
* `Papers.«arxiv-2211.17199».satRatio` and `Papers.«arxiv-2211.17199».minSatRatio`:
  agent satisfaction ratio `γ_i(M) / ρ_i` and Rawlsian minimum satisfaction ratio
  (`main.tex:1250-1255`).

## Main results

* `Papers.«arxiv-2211.17199».rawlsianDelta_antitone` and
  `Papers.«arxiv-2211.17199».isValidBenefit_rawlsian` (Lemma at `main.tex:1294-1304, 2205-2215`):
  `δ_i` is monotone non-increasing and `μ_i` is a valid (and strictly increasing) benefit function.
* `Papers.«arxiv-2211.17199».literal_lem_cost_counterexample`: counterexample to the unshifted
  literal Lemma `lem:cost` (`main.tex:2233-2237`, using `F^>_{i'}(ℓ / ρ_i)` instead of
  `(ℓ' - 1) / ρ_{i'} > (ℓ - 1) / ρ_i`).
* `Papers.«arxiv-2211.17199».rawlsian_incremental_dominance`: repaired Lemma `lem:cost` with
  shifted threshold `(ℓ' - 1) / ρ_{i'} > (ℓ - 1) / ρ_i`.
* `Papers.«arxiv-2211.17199».rawlsian_opt_maximizes_minSatRatio` (Theorem `thm:rawlsian` Part 1,
  `main.tex:1260-1269`): every optimal `MaxTB-MRM` solution under `rawlsianBenefit` maximizes the
  minimum satisfaction ratio `minSatRatio` (and by `thm:total`, also maximizes utilitarian welfare).
-/

public section

namespace Papers.arxiv_2211_17199

open Finset

/-! ### Farey set `F`, descending rank `π`, and Rawlsian weights `ξ`, `δ_i`, `μ_i` -/

/-- The finite set `F = {k₁ / k₂ | 1 ≤ k₁ ≤ k₂ ≤ k} ∪ {0} ⊆ ℚ` (`main.tex:1275`). -/
def fareySet (k : ℕ) : Finset ℚ :=
  insert 0
    (((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p => p.1 ≤ p.2).image
      fun p => (p.1 : ℚ) / (p.2 : ℚ))

/-- Membership characterization for `fareySet k`: `q ∈ F` iff `q = 0` or `q = a / b` with
`1 ≤ a ≤ b ≤ k`. -/
theorem mem_fareySet_iff {k : ℕ} {q : ℚ} :
    q ∈ fareySet k ↔ q = 0 ∨ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ k ∧ q = (a : ℚ) / (b : ℚ) := by
  simp only [fareySet, mem_insert, mem_image, mem_filter, mem_product, mem_Icc, Prod.exists]
  constructor
  · rintro (rfl | ⟨a, b, ⟨⟨⟨ha1, _⟩, _, hbk⟩, hab⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, b, ha1, hab, hbk, rfl⟩
  · rintro (rfl | ⟨a, b, ha1, hab, hbk, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, b, ⟨⟨⟨ha1, hab.trans hbk⟩, ha1.trans hab, hbk⟩, hab⟩, rfl⟩

/-- `0 ∈ fareySet k` for all `k`. -/
theorem zero_mem_fareySet (k : ℕ) : (0 : ℚ) ∈ fareySet k :=
  mem_insert_self 0 _

/-- Every ratio `a / b` with `0 ≤ a ≤ b ≤ k` and `1 ≤ b` belongs to `fareySet k`. -/
theorem div_mem_fareySet {k a b : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ k) (hab : a ≤ b) :
    ((a : ℚ) / (b : ℚ)) ∈ fareySet k := by
  by_cases ha : a = 0
  · subst ha; simp [zero_mem_fareySet]
  · refine mem_insert_of_mem (mem_image.2 ⟨(a, b), ?_, rfl⟩)
    simp only [mem_filter, mem_product, mem_Icc]
    omega

/-- Every element of `fareySet k` is nonnegative. -/
theorem nonneg_of_mem_fareySet {k : ℕ} {q : ℚ} (hq : q ∈ fareySet k) : 0 ≤ q := by
  rcases mem_insert.1 hq with rfl | hmem
  · exact le_rfl
  · obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.1 hmem
    positivity

/-- Upper bound `|F| ≤ k^2 + 1`. -/
theorem card_fareySet_le (k : ℕ) : (fareySet k).card ≤ k * k + 1 := by
  have h1 : (fareySet k).card ≤
      (((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p => p.1 ≤ p.2).image
        fun p => (p.1 : ℚ) / (p.2 : ℚ)).card + 1 := Finset.card_insert_le _ _
  have h2 : (((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p => p.1 ≤ p.2).image
        fun p => (p.1 : ℚ) / (p.2 : ℚ)).card ≤
      ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p => p.1 ≤ p.2).card := Finset.card_image_le
  have h3 : ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p => p.1 ≤ p.2).card ≤
      (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).card := Finset.card_filter_le _ _
  have h4 : (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).card = k * k := by
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  omega

/-- The 1-indexed descending rank `π(q) = |{r ∈ F | q ≤ r}| ∈ {1, …, |F|}` (`main.tex:1276-1277`).
The largest element `1` has rank `1` and the smallest element `0` has rank `|F|`. -/
def descRank (k : ℕ) (q : ℚ) : ℕ :=
  ((fareySet k).filter fun r => q ≤ r).card

/-- `descRank k q` counts elements of `fareySet k` that are at least `q`. -/
theorem descRank_eq_card_filter (k : ℕ) (q : ℚ) :
    descRank k q = ((fareySet k).filter fun r => q ≤ r).card := by rfl

/-- `descRank k q ≤ |F|`. -/
theorem descRank_le_card (k : ℕ) (q : ℚ) : descRank k q ≤ (fareySet k).card :=
  Finset.card_filter_le _ _

/-- `1 ≤ descRank k q` for every `q ∈ F`. -/
theorem one_le_descRank {k : ℕ} {q : ℚ} (hq : q ∈ fareySet k) : 1 ≤ descRank k q :=
  Finset.card_pos.2 ⟨q, mem_filter.2 ⟨hq, le_rfl⟩⟩

/-- Strict order-reversing property of `π`: if `q₁, q₂ ∈ F` and `q₁ < q₂`, then
`descRank k q₂ + 1 ≤ descRank k q₁` (`main.tex:1303, 2242`). -/
theorem descRank_lt_of_lt {k : ℕ} {q₁ q₂ : ℚ} (hq₁ : q₁ ∈ fareySet k) (hlt : q₁ < q₂) :
    descRank k q₂ < descRank k q₁ := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨q₁, mem_filter.2 ⟨hq₁, le_rfl⟩, by simp [not_le.2 hlt]⟩
  · intro r hr
    exact mem_filter.2 ⟨(mem_filter.1 hr).1, (le_of_lt hlt).trans (mem_filter.1 hr).2⟩

/-- `descRank k 0 = |F|`. -/
theorem descRank_zero (k : ℕ) : descRank k 0 = (fareySet k).card := by
  simp only [descRank]
  congr 1
  ext q
  simp only [mem_filter, and_iff_left_iff_imp]
  exact nonneg_of_mem_fareySet

/-- Scaled integer Rawlsian weight `(n * k)^{π(q)}` (numerator of `ξ(q)`). -/
def rawlsianNum (n k : ℕ) (q : ℚ) : ℕ :=
  (n * k) ^ descRank k q

/-- Common denominator `(n * k)^{|F|}` of `ξ(q)`. -/
def rawlsianDenom (n k : ℕ) : ℕ :=
  (n * k) ^ (fareySet k).card

/-- Rawlsian weight `ξ(q) = (nk)^{π(q)} / (nk)^{|F|}` (`main.tex:1278-1280`). -/
noncomputable def rawlsianXi (n k : ℕ) (q : ℚ) : ℝ :=
  ((rawlsianNum n k q : ℝ)) / ((rawlsianDenom n k : ℝ))

/-- `rawlsianNum` as an explicit power `(n * k) ^ descRank k q`. -/
theorem rawlsianNum_eq_pow (n k : ℕ) (q : ℚ) :
    rawlsianNum n k q = (n * k) ^ descRank k q := by rfl

/-- `rawlsianDenom` as an explicit power `(n * k) ^ (fareySet k).card`. -/
theorem rawlsianDenom_eq_pow (n k : ℕ) :
    rawlsianDenom n k = (n * k) ^ (fareySet k).card := by rfl

/-- `rawlsianXi` as the ratio `rawlsianNum / rawlsianDenom`. -/
theorem rawlsianXi_eq_div (n k : ℕ) (q : ℚ) :
    rawlsianXi n k q = ((rawlsianNum n k q : ℝ)) / ((rawlsianDenom n k : ℝ)) := by rfl

/-- `ξ(q) > 0` whenever `1 ≤ n * k`. -/
theorem rawlsianXi_pos {n k : ℕ} (hnk : 1 ≤ n * k) (q : ℚ) : 0 < rawlsianXi n k q := by
  simp only [rawlsianXi, rawlsianNum, rawlsianDenom, Nat.cast_pow]
  have hpos : (0 : ℝ) < (n * k : ℕ) := by exact_mod_cast hnk
  positivity

/-- `ξ(q) ≤ 1` whenever `1 ≤ n * k`. -/
theorem rawlsianXi_le_one {n k : ℕ} (hnk : 1 ≤ n * k) (q : ℚ) : rawlsianXi n k q ≤ 1 := by
  simp only [rawlsianXi, rawlsianNum, rawlsianDenom]
  have hden_pos : (0 : ℝ) < ((n * k) ^ (fareySet k).card : ℕ) := by
    have : 0 < (n * k) ^ (fareySet k).card := Nat.pow_pos hnk
    exact_mod_cast this
  rw [div_le_one hden_pos]
  exact_mod_cast Nat.pow_le_pow_right hnk (descRank_le_card k q)

/-- `ξ(0) = 1` whenever `1 ≤ n * k`. -/
theorem rawlsianXi_zero {n k : ℕ} (hnk : 1 ≤ n * k) : rawlsianXi n k 0 = 1 := by
  simp only [rawlsianXi, rawlsianNum, rawlsianDenom, descRank_zero]
  have hne : (((n * k) ^ (fareySet k).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pow_pos hnk).ne'
  exact div_self hne

/-- Key gap property: for `q₁ ∈ F` and `q₁ < q₂`, `(n * k) * ξ(q₂) ≤ ξ(q₁)` (`main.tex:1301-1303,
2242-2244`). -/
theorem mul_rawlsianXi_le_of_lt {n k : ℕ} (hnk : 1 ≤ n * k) {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ fareySet k) (hlt : q₁ < q₂) :
    ((n * k : ℕ) : ℝ) * rawlsianXi n k q₂ ≤ rawlsianXi n k q₁ := by
  simp only [rawlsianXi, rawlsianNum, rawlsianDenom]
  have hden_pos : (0 : ℝ) < ((n * k) ^ (fareySet k).card : ℕ) := by
    exact_mod_cast Nat.pow_pos hnk
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hden_pos]
  have hrank : descRank k q₂ + 1 ≤ descRank k q₁ := descRank_lt_of_lt hq₁ hlt
  have hnat : (n * k) * (n * k) ^ descRank k q₂ ≤ (n * k) ^ descRank k q₁ := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right hnk hrank
  exact_mod_cast hnat

/-- Rawlsian incremental benefit `δ_i(ℓ) = ξ((ℓ - 1) / ρ_i)` (`main.tex:1281-1283`). -/
noncomputable def rawlsianDelta (inst : MRMInstance) (i : Fin inst.n) (ℓ : ℕ) : ℝ :=
  rawlsianXi inst.n inst.k (((ℓ - 1 : ℕ) : ℚ) / (inst.req i : ℚ))

/-- `rawlsianDelta` evaluated via `rawlsianXi`. -/
theorem rawlsianDelta_eq_xi (inst : MRMInstance) (i : Fin inst.n) (ℓ : ℕ) :
    rawlsianDelta inst i ℓ =
      rawlsianXi inst.n inst.k (((ℓ - 1 : ℕ) : ℚ) / (inst.req i : ℚ)) := by rfl

/-- Rawlsian cumulative benefit function `μ_i(0) = 0`, `μ_i(ℓ) = ∑_{t=1}^ℓ δ_i(t)`
(`main.tex:1284-1287`). -/
noncomputable def rawlsianBenefit (inst : MRMInstance) : BenefitFamily inst :=
  fun i ℓ => ∑ t ∈ Finset.range ℓ, rawlsianDelta inst i (t + 1)

/-- `incrementalBenefit (rawlsianBenefit inst i) (t + 1) = rawlsianDelta inst i (t + 1)`. -/
theorem incrementalBenefit_rawlsianBenefit (inst : MRMInstance) (i : Fin inst.n) (t : ℕ) :
    incrementalBenefit (rawlsianBenefit inst i) (t + 1) = rawlsianDelta inst i (t + 1) := by
  rw [incrementalBenefit_eq]
  simp only [rawlsianBenefit, Nat.add_sub_cancel, Finset.sum_range_succ]
  ring

/-! ### Lemma at `main.tex:1294-1304, 2205-2215`: Diminishing returns and validity -/

/-- **Lemma (`main.tex:1294-1304, 2205-2215`)**: For each agent `x_i` (with `1 ≤ n, 1 ≤ k`,
`1 ≤ ρ_i`), the Rawlsian incremental benefit `δ_i(ℓ)` is monotone non-increasing on
`1 ≤ ℓ ≤ ρ_i`. -/
theorem rawlsianDelta_antitone (inst : MRMInstance) (hn : 1 ≤ inst.n) (hk : 1 ≤ inst.k)
    (hreq : ∀ i : Fin inst.n, 1 ≤ inst.req i) (i : Fin inst.n) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ + 1 ≤ inst.req i) :
    rawlsianDelta inst i (ℓ + 1) ≤ rawlsianDelta inst i ℓ := by
  have hnk : 1 ≤ inst.n * inst.k := Nat.mul_pos hn hk
  have hρk : inst.req i ≤ inst.k := (inst.req_le_card i).trans (by
    simpa using Finset.card_le_univ (inst.permRounds i))
  have hmem : (((ℓ - 1 : ℕ) : ℚ) / (inst.req i : ℚ)) ∈ fareySet inst.k :=
    div_mem_fareySet (hreq i) hρk (by omega)
  have hlt : (((ℓ - 1 : ℕ) : ℚ) / (inst.req i : ℚ)) < ((ℓ : ℚ) / (inst.req i : ℚ)) := by
    have hρpos : (0 : ℚ) < (inst.req i : ℚ) := by exact_mod_cast hreq i
    rw [div_lt_div_iff_of_pos_right hρpos]
    exact_mod_cast (by omega : ℓ - 1 < ℓ)
  have hgap := mul_rawlsianXi_le_of_lt hnk hmem hlt
  have hpos := rawlsianXi_pos hnk ((ℓ : ℚ) / (inst.req i : ℚ))
  have hnk1 : (1 : ℝ) ≤ ((inst.n * inst.k : ℕ) : ℝ) := by exact_mod_cast hnk
  simp only [rawlsianDelta, Nat.add_sub_cancel]
  nlinarith

/-- The Rawlsian benefit function `rawlsianBenefit inst i` is valid (`P1`–`P4`,
`main.tex:1290-1298`). -/
theorem isValidBenefit_rawlsian (inst : MRMInstance) (hn : 1 ≤ inst.n) (hk : 1 ≤ inst.k)
    (hreq : ∀ i : Fin inst.n, 1 ≤ inst.req i) (i : Fin inst.n) :
    IsValidBenefit (inst.req i) (rawlsianBenefit inst i) where
  zero_eq := by simp [rawlsianBenefit]
  monotone := fun a b hab _ => by
    have hnk : 1 ≤ inst.n * inst.k := Nat.mul_pos hn hk
    simp only [rawlsianBenefit]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun t _ _ => ?_
    exact le_of_lt (rawlsianXi_pos hnk _)
  diminishing := fun ℓ h2 hℓ => by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    have heq1 : m + 2 - 1 = m + 1 := by omega
    rw [heq1, incrementalBenefit_rawlsianBenefit, incrementalBenefit_rawlsianBenefit]
    exact rawlsianDelta_antitone inst hn hk hreq i (by omega) (by omega)
  inc_le_one := fun ℓ h1 _ => by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [incrementalBenefit_rawlsianBenefit]
    exact rawlsianXi_le_one (Nat.mul_pos hn hk) _

/-- The Rawlsian benefit function is strictly monotone increasing on `{0, …, ρ_i}`. -/
theorem isStrictlyIncreasingBenefit_rawlsian (inst : MRMInstance) (hn : 1 ≤ inst.n)
    (hk : 1 ≤ inst.k) (i : Fin inst.n) :
    IsStrictlyIncreasingBenefit (inst.req i) (rawlsianBenefit inst i) := by
  rw [isStrictlyIncreasingBenefit_iff]
  intro a b hab _
  have hnk : 1 ≤ inst.n * inst.k := Nat.mul_pos hn hk
  simp only [rawlsianBenefit]
  have hsub : Finset.range a ⊂ Finset.range b :=
    Finset.ssubset_iff_of_subset (Finset.range_mono (le_of_lt hab)) |>.2
      ⟨a, mem_range.2 hab, by simp⟩
  have hdisj : Disjoint (Finset.range a) (Finset.range b \ Finset.range a) :=
    Finset.disjoint_sdiff
  have hunion : Finset.range b = Finset.range a ∪ (Finset.range b \ Finset.range a) :=
    (Finset.union_sdiff_of_subset (Finset.range_mono (le_of_lt hab))).symm
  rw [hunion, Finset.sum_union hdisj]
  have ha_mem : a ∈ Finset.range b \ Finset.range a := mem_sdiff.2 ⟨mem_range.2 hab, by simp⟩
  have hpos : 0 < ∑ t ∈ Finset.range b \ Finset.range a, rawlsianDelta inst i (t + 1) :=
    Finset.sum_pos (fun t _ => rawlsianXi_pos hnk _) ⟨a, ha_mem⟩
  linarith

/-! ### Source Note #3: Counterexample to literal Lemma `lem:cost` (`main.tex:2233-2237`) -/

/-- Literal index set `F^>_i(q) = {ℓ ∈ {1, …, ρ_i} | ℓ / ρ_i > q}` from `main.tex:2226-2227`. -/
def literalFg (inst : MRMInstance) (i : Fin inst.n) (q : ℚ) : Finset ℕ :=
  (Finset.Icc 1 (inst.req i)).filter fun ℓ => q < (ℓ : ℚ) / (inst.req i : ℚ)

/-- Counterexample showing that the literal Lemma `lem:cost` (`main.tex:2233-2237`, even after
fixing the typographical `i' = i` to `i' ≠ i`) is false due to the unshifted `ℓ / ρ_i` threshold:
with `n = 2, k = 3, ρ_0 = 3, ρ_1 = 1`, for `i = 0, ℓ = 2` we have `1 ∈ literalFg inst 1 (2/3)`
and `δ_0(2) = ξ(1/3) < 1 = ξ(0) = δ_1(1)`, violating
`δ_0(2) > ∑_{i' ≠ 0} ∑_{ℓ' ∈ F^>_{i'}(2/3)} δ_{i'}(ℓ')`. -/
theorem literal_lem_cost_counterexample :
    ∃ (inst : MRMInstance) (i : Fin inst.n) (ℓ : ℕ),
      1 ≤ inst.n ∧ 1 ≤ inst.k ∧ (∀ j, 1 ≤ inst.req j) ∧ 1 ≤ ℓ ∧ ℓ ≤ inst.req i ∧
      ¬ (∑ i' ∈ univ.erase i,
          ∑ ℓ' ∈ literalFg inst i' ((ℓ : ℚ) / (inst.req i : ℚ)), rawlsianDelta inst i' ℓ' <
        rawlsianDelta inst i ℓ) := by
  let inst : MRMInstance := {
    n := 2
    m := 1
    k := 3
    compat := fun _ => true
    permRounds := fun _ => univ
    req := fun i => if i = 0 then 3 else 1
    req_le_card := fun i => by fin_cases i <;> decide
  }
  refine ⟨inst, 0, 2, by decide, by decide, fun j => by fin_cases j <;> decide,
    by decide, by decide, ?_⟩
  intro hlt
  have h1mem : (1 : Fin inst.n) ∈ univ.erase (0 : Fin inst.n) := by decide
  have h1Fg : (1 : ℕ) ∈ literalFg inst 1 ((2 : ℚ) / (inst.req 0 : ℚ)) := by
    simp only [literalFg, inst, mem_filter, mem_Icc]
    norm_num
  have hterm_le : rawlsianDelta inst 1 1 ≤
      ∑ i' ∈ univ.erase (0 : Fin inst.n),
        ∑ ℓ' ∈ literalFg inst i' ((2 : ℚ) / (inst.req 0 : ℚ)), rawlsianDelta inst i' ℓ' := by
    have hnn : ∀ i' ∈ univ.erase (0 : Fin inst.n),
        0 ≤ ∑ ℓ' ∈ literalFg inst i' ((2 : ℚ) / (inst.req 0 : ℚ)), rawlsianDelta inst i' ℓ' := by
      intro i' _
      exact Finset.sum_nonneg fun ℓ' _ => le_of_lt (rawlsianXi_pos (by decide) _)
    have hstep1 := Finset.single_le_sum hnn h1mem
    have hstep2 := Finset.single_le_sum
      (f := fun ℓ' => rawlsianDelta inst 1 ℓ')
      (fun ℓ' _ => le_of_lt (rawlsianXi_pos (by decide) _)) h1Fg
    exact hstep2.trans hstep1
  have hd1 : rawlsianDelta inst 1 1 = 1 := by
    simp only [rawlsianDelta, Nat.sub_self, Nat.cast_zero, zero_div]
    exact rawlsianXi_zero (by decide)
  have hd0 : rawlsianDelta inst 0 2 ≤ 1 := rawlsianXi_le_one (by decide) _
  linarith

/-! ### Repaired Lemma `lem:cost` and Theorem `thm:rawlsian` (`main.tex:1260-1269, 2233-2336`) -/

/-- Shifted index set `F̃^>_i(q) = {ℓ ∈ {1, …, ρ_i} | (ℓ - 1) / ρ_i > q}` matching the shifted
argument `(ℓ - 1) / ρ_i` of `δ_i(ℓ) = ξ((ℓ - 1) / ρ_i)`. -/
def shiftedFg (inst : MRMInstance) (i : Fin inst.n) (q : ℚ) : Finset ℕ :=
  (Finset.Icc 1 (inst.req i)).filter fun ℓ => q < ((ℓ - 1 : ℕ) : ℚ) / (inst.req i : ℚ)

/-- **Repaired Lemma `lem:cost` (`main.tex:2233-2251`)**: For every `q ∈ F` (in particular for
`q = (ℓ - 1) / ρ_i`), the weight `ξ(q)` strictly exceeds the sum of `δ_{i'}(ℓ')` over **all**
agents `i'` and all `ℓ' ∈ shiftedFg inst i' q` (i.e., all `(i', ℓ')` with
`(ℓ' - 1) / ρ_{i'} > q`). -/
theorem rawlsian_dominance_of_mem_farey (inst : MRMInstance) (hn : 1 ≤ inst.n) (hk : 1 ≤ inst.k)
    {q : ℚ} (hq : q ∈ fareySet inst.k) :
    ∑ i' : Fin inst.n, ∑ ℓ' ∈ shiftedFg inst i' q, rawlsianDelta inst i' ℓ' <
      rawlsianXi inst.n inst.k q := by
  have hnk : 1 ≤ inst.n * inst.k := Nat.mul_pos hn hk
  have hnk_pos : (0 : ℝ) < ((inst.n * inst.k : ℕ) : ℝ) := by exact_mod_cast hnk
  have hxi_pos : 0 < rawlsianXi inst.n inst.k q := rawlsianXi_pos hnk q
  have hq_nn : 0 ≤ q := nonneg_of_mem_fareySet hq
  -- Each term in `shiftedFg inst i' q` is at most `ξ(q) / (n * k)`
  have hterm : ∀ (i' : Fin inst.n), ∀ ℓ' ∈ shiftedFg inst i' q,
      ((inst.n * inst.k : ℕ) : ℝ) * rawlsianDelta inst i' ℓ' ≤ rawlsianXi inst.n inst.k q := by
    intro i' ℓ' hℓ'
    exact mul_rawlsianXi_le_of_lt hnk hq (mem_filter.1 hℓ').2
  -- Each agent contributes at most `k - 1` terms (since `ℓ' = 1` gives `0 ≤ q`)
  have hcard : ∀ i' : Fin inst.n, (shiftedFg inst i' q).card ≤ inst.k - 1 := by
    intro i'
    have hρk : inst.req i' ≤ inst.k := (inst.req_le_card i').trans (by
      simpa using Finset.card_le_univ (inst.permRounds i'))
    have hsub : shiftedFg inst i' q ⊆ Finset.Icc 2 inst.k := by
      intro ℓ' hℓ'
      have h1 := (mem_Icc.1 (mem_filter.1 hℓ').1).1
      have h2 := (mem_Icc.1 (mem_filter.1 hℓ').1).2
      have hgt := (mem_filter.1 hℓ').2
      have hne1 : ℓ' ≠ 1 := by
        rintro rfl
        simp only [Nat.sub_self, Nat.cast_zero, zero_div] at hgt
        exact not_lt.2 hq_nn hgt
      exact mem_Icc.2 ⟨by omega, h2.trans hρk⟩
    calc (shiftedFg inst i' q).card ≤ (Finset.Icc 2 inst.k).card := Finset.card_le_card hsub
      _ = inst.k + 1 - 2 := Nat.card_Icc 2 inst.k
      _ = inst.k - 1 := by omega
  have hmul_le : ((inst.n * inst.k : ℕ) : ℝ) *
      (∑ i' : Fin inst.n, ∑ ℓ' ∈ shiftedFg inst i' q, rawlsianDelta inst i' ℓ') ≤
      ((inst.n * (inst.k - 1) : ℕ) : ℝ) * rawlsianXi inst.n inst.k q := by
    rw [Finset.mul_sum]
    calc ∑ i' : Fin inst.n,
          ((inst.n * inst.k : ℕ) : ℝ) * ∑ ℓ' ∈ shiftedFg inst i' q, rawlsianDelta inst i' ℓ'
        = ∑ i' : Fin inst.n,
            ∑ ℓ' ∈ shiftedFg inst i' q,
              ((inst.n * inst.k : ℕ) : ℝ) * rawlsianDelta inst i' ℓ' := by
          refine Finset.sum_congr rfl fun i' _ => Finset.mul_sum _ _ _
      _ ≤ ∑ i' : Fin inst.n, ∑ _ℓ' ∈ shiftedFg inst i' q, rawlsianXi inst.n inst.k q :=
          Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun ℓ' hℓ' => hterm i' ℓ' hℓ'
      _ = ∑ i' : Fin inst.n, ((shiftedFg inst i' q).card : ℝ) * rawlsianXi inst.n inst.k q := by
          refine Finset.sum_congr rfl fun i' _ => by simp
      _ ≤ ∑ _i' : Fin inst.n, ((inst.k - 1 : ℕ) : ℝ) * rawlsianXi inst.n inst.k q := by
          refine Finset.sum_le_sum fun i' _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i') (le_of_lt hxi_pos)
      _ = ((inst.n * (inst.k - 1) : ℕ) : ℝ) * rawlsianXi inst.n inst.k q := by
          simp [Nat.cast_mul, mul_assoc]
  have hlt_nat : inst.n * (inst.k - 1) < inst.n * inst.k :=
    Nat.mul_lt_mul_of_pos_left (by omega) hn
  have hlt_real : ((inst.n * (inst.k - 1) : ℕ) : ℝ) * rawlsianXi inst.n inst.k q <
      ((inst.n * inst.k : ℕ) : ℝ) * rawlsianXi inst.n inst.k q :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hlt_nat) hxi_pos
  have hstrict : ((inst.n * inst.k : ℕ) : ℝ) *
      (∑ i' : Fin inst.n, ∑ ℓ' ∈ shiftedFg inst i' q, rawlsianDelta inst i' ℓ') <
      ((inst.n * inst.k : ℕ) : ℝ) * rawlsianXi inst.n inst.k q :=
    lt_of_le_of_lt hmul_le hlt_real
  exact lt_of_mul_lt_mul_left hstrict (le_of_lt hnk_pos)

/-- Repaired Lemma `lem:cost` stated directly for `δ_i(ℓ)` (`1 ≤ ℓ ≤ ρ_i`). -/
theorem rawlsian_incremental_dominance (inst : MRMInstance) (hn : 1 ≤ inst.n) (hk : 1 ≤ inst.k)
    (hreq : ∀ i : Fin inst.n, 1 ≤ inst.req i) (i : Fin inst.n) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ inst.req i) :
    ∑ i' : Fin inst.n,
        ∑ ℓ' ∈ shiftedFg inst i' (((ℓ - 1 : ℕ) : ℚ) / (inst.req i : ℚ)),
          rawlsianDelta inst i' ℓ' <
      rawlsianDelta inst i ℓ := by
  have hρk : inst.req i ≤ inst.k := (inst.req_le_card i).trans (by
    simpa using Finset.card_le_univ (inst.permRounds i))
  have hmem : (((ℓ - 1 : ℕ) : ℚ) / (inst.req i : ℚ)) ∈ fareySet inst.k :=
    div_mem_fareySet (hreq i) hρk (by omega)
  exact rawlsian_dominance_of_mem_farey inst hn hk hmem

/-! ### Satisfaction ratio and Theorem `thm:rawlsian` (`main.tex:1250-1269, 2264-2336`) -/

/-- Satisfaction ratio `γ_i(M) / ρ_i` of agent `i` in `M` (`main.tex:1253`). -/
def satRatio (inst : MRMInstance) (M : KRoundMatching inst) (i : Fin inst.n) : ℚ :=
  (M.assignedCount i : ℚ) / (inst.req i : ℚ)

/-- Minimum satisfaction ratio `min_i {γ_i(M) / ρ_i}` (Rawlsian social welfare,
`main.tex:1252-1255`). -/
def minSatRatio (inst : MRMInstance) (hn : 1 ≤ inst.n) (M : KRoundMatching inst) : ℚ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (satRatio inst M)

/-- `minSatRatio` is at most every agent's satisfaction ratio. -/
theorem minSatRatio_le (inst : MRMInstance) (hn : 1 ≤ inst.n) (M : KRoundMatching inst)
    (i : Fin inst.n) : minSatRatio inst hn M ≤ satRatio inst M i :=
  Finset.inf'_le (satRatio inst M) (mem_univ i)

/-- Some agent achieves `minSatRatio`. -/
theorem exists_satRatio_eq_minSatRatio (inst : MRMInstance) (hn : 1 ≤ inst.n)
    (M : KRoundMatching inst) : ∃ i : Fin inst.n, satRatio inst M i = minSatRatio inst hn M := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (satRatio inst M)
  exact ⟨i, hi.symm⟩

/-- **Theorem `thm:rawlsian` (optimality & validity, `main.tex:1260-1269, 2159-2336`)**:
For any `MRMInstance` with `1 ≤ n`, `1 ≤ k`, and `1 ≤ ρ_i` for every agent `i`,
`rawlsianBenefit inst` is a valid benefit family such that any bounded `k`-round matching `M*`
maximizing `totalBenefit (rawlsianBenefit inst)` also maximizes the Rawlsian minimum satisfaction
ratio `minSatRatio` over all bounded `k`-round matchings. -/
theorem rawlsian_opt_maximizes_minSatRatio (inst : MRMInstance) (hn : 1 ≤ inst.n)
    (hk : 1 ≤ inst.k) (hreq : ∀ i : Fin inst.n, 1 ≤ inst.req i)
    {Mstar : KRoundMatching inst} (hopt : IsOptimalMaxTB (rawlsianBenefit inst) Mstar) :
    ∀ M : KRoundMatching inst, M.IsBounded →
      minSatRatio inst hn M ≤ minSatRatio inst hn Mstar := by
  intro M hB
  by_contra hlt
  push Not at hlt
  set qstar : ℚ := minSatRatio inst hn Mstar
  obtain ⟨istar, histar⟩ := exists_satRatio_eq_minSatRatio inst hn Mstar
  have hBstar := (KRoundMatching.isBounded_iff Mstar).1 hopt.bounded
  have hBM := (KRoundMatching.isBounded_iff M).1 hB
  have hρk : ∀ i : Fin inst.n, inst.req i ≤ inst.k := fun i =>
    (inst.req_le_card i).trans (by simpa using Finset.card_le_univ (inst.permRounds i))
  have hqstar_mem : qstar ∈ fareySet inst.k := by
    change minSatRatio inst hn Mstar ∈ fareySet inst.k
    rw [← histar, satRatio]
    exact div_mem_fareySet (hreq istar) (hρk istar) (hBstar istar)
  -- For each agent `i`, any `t ∈ [M.assignedCount i, M*.assignedCount i)` yields
  -- `t + 1 ∈ shiftedFg i qstar`
  have hdiff_agent : ∀ i : Fin inst.n,
      rawlsianBenefit inst i (Mstar.assignedCount i) - rawlsianBenefit inst i (M.assignedCount i) ≤
        ∑ ℓ' ∈ shiftedFg inst i qstar, rawlsianDelta inst i ℓ' := by
    intro i
    simp only [rawlsianBenefit]
    by_cases hle : Mstar.assignedCount i ≤ M.assignedCount i
    · have hsub : ∑ t ∈ Finset.range (Mstar.assignedCount i), rawlsianDelta inst i (t + 1) ≤
          ∑ t ∈ Finset.range (M.assignedCount i), rawlsianDelta inst i (t + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ =>
          le_of_lt (rawlsianXi_pos (Nat.mul_pos hn hk) _)
      have hnn : 0 ≤ ∑ ℓ' ∈ shiftedFg inst i qstar, rawlsianDelta inst i ℓ' :=
        Finset.sum_nonneg fun _ _ => le_of_lt (rawlsianXi_pos (Nat.mul_pos hn hk) _)
      linarith
    · push Not at hle
      have hsplit : Finset.range (Mstar.assignedCount i) =
          Finset.range (M.assignedCount i) ∪
            Finset.Ico (M.assignedCount i) (Mstar.assignedCount i) := by
        ext t; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (M.assignedCount i))
          (Finset.Ico (M.assignedCount i) (Mstar.assignedCount i)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [mem_range] at h1; simp only [mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      -- Reindex `t ∈ Ico (M.assignedCount i) (M*.assignedCount i)` to `ℓ' = t + 1`
      have hbij : ∑ t ∈ Finset.Ico (M.assignedCount i) (Mstar.assignedCount i),
            rawlsianDelta inst i (t + 1) =
          ∑ ℓ' ∈ (Finset.Ico (M.assignedCount i) (Mstar.assignedCount i)).image (· + 1),
            rawlsianDelta inst i ℓ' := by
        rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
        le_of_lt (rawlsianXi_pos (Nat.mul_pos hn hk) _)
      intro ℓ' hℓ'
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hℓ'
      simp only [mem_Ico] at ht
      have hρpos : (0 : ℚ) < (inst.req i : ℚ) := by exact_mod_cast hreq i
      have hq_le : minSatRatio inst hn M ≤ satRatio inst M i := minSatRatio_le inst hn M i
      have ht_ge : satRatio inst M i ≤ (t : ℚ) / (inst.req i : ℚ) := by
        rw [satRatio, div_le_div_iff_of_pos_right hρpos]
        exact_mod_cast ht.1
      have hq_lt : qstar < ((t + 1 - 1 : ℕ) : ℚ) / (inst.req i : ℚ) := by
        simp only [Nat.add_sub_cancel]
        exact lt_of_lt_of_le hlt (hq_le.trans ht_ge)
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, (by omega : t + 1 ≤ Mstar.assignedCount i).trans
        (hBstar i)⟩, hq_lt⟩
  -- For `istar`, `M.assignedCount istar ≥ M*.assignedCount istar + 1` yields `+ ξ(qstar)`
  have histar_gain :
      rawlsianBenefit inst istar (Mstar.assignedCount istar) + rawlsianXi inst.n inst.k qstar ≤
        rawlsianBenefit inst istar (M.assignedCount istar) := by
    have hρpos : (0 : ℚ) < (inst.req istar : ℚ) := by exact_mod_cast hreq istar
    have hlt_ratio : satRatio inst Mstar istar < satRatio inst M istar :=
      histar ▸ lt_of_lt_of_le hlt (minSatRatio_le inst hn M istar)
    rw [satRatio, satRatio, div_lt_div_iff_of_pos_right hρpos] at hlt_ratio
    have hlt_cnt : Mstar.assignedCount istar < M.assignedCount istar := by exact_mod_cast hlt_ratio
    have hsub : Finset.range (Mstar.assignedCount istar + 1) ⊆
        Finset.range (M.assignedCount istar) := Finset.range_mono (by omega)
    have hle_sum : rawlsianBenefit inst istar (Mstar.assignedCount istar + 1) ≤
        rawlsianBenefit inst istar (M.assignedCount istar) := by
      simp only [rawlsianBenefit]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        le_of_lt (rawlsianXi_pos (Nat.mul_pos hn hk) _)
    have hsucc : rawlsianBenefit inst istar (Mstar.assignedCount istar + 1) =
        rawlsianBenefit inst istar (Mstar.assignedCount istar) +
          rawlsianXi inst.n inst.k qstar := by
      simp only [rawlsianBenefit, Finset.sum_range_succ, rawlsianDelta, Nat.add_sub_cancel]
      have hq : ((Mstar.assignedCount istar : ℚ) / (inst.req istar : ℚ)) = qstar := histar
      rw [hq]
    linarith
  -- Sum over all agents: `totalBenefit M* - totalBenefit M` is strictly negative!
  have hsum_erase : ∑ i ∈ univ.erase istar,
        (rawlsianBenefit inst i (Mstar.assignedCount i) -
          rawlsianBenefit inst i (M.assignedCount i)) ≤
      ∑ i : Fin inst.n, ∑ ℓ' ∈ shiftedFg inst i qstar, rawlsianDelta inst i ℓ' := by
    calc ∑ i ∈ univ.erase istar,
          (rawlsianBenefit inst i (Mstar.assignedCount i) -
            rawlsianBenefit inst i (M.assignedCount i))
        ≤ ∑ i ∈ univ.erase istar,
            ∑ ℓ' ∈ shiftedFg inst i qstar, rawlsianDelta inst i ℓ' :=
          Finset.sum_le_sum fun i _ => hdiff_agent i
      _ ≤ ∑ i : Fin inst.n, ∑ ℓ' ∈ shiftedFg inst i qstar, rawlsianDelta inst i ℓ' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => le_of_lt (rawlsianXi_pos (Nat.mul_pos hn hk) _)
  have hdom := rawlsian_dominance_of_mem_farey inst hn hk hqstar_mem
  have htot_diff : totalBenefit (rawlsianBenefit inst) Mstar -
        totalBenefit (rawlsianBenefit inst) M =
      (rawlsianBenefit inst istar (Mstar.assignedCount istar) -
        rawlsianBenefit inst istar (M.assignedCount istar)) +
      ∑ i ∈ univ.erase istar,
        (rawlsianBenefit inst i (Mstar.assignedCount i) -
          rawlsianBenefit inst i (M.assignedCount i)) := by
    rw [totalBenefit_eq_sum, totalBenefit_eq_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (mem_univ istar)]
  have hopt_le := hopt.le_of_bounded M hB
  linarith

end Papers.arxiv_2211_17199
