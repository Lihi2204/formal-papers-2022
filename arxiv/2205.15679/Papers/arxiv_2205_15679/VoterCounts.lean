module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilio De Santis, Fabio Spizzichino,
   "Existence and construction of voting situations concordant with ranking patterns",
   arXiv:2205.15679v1, https://arxiv.org/abs/2205.15679v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2205_15679.Defs
public import Papers.arxiv_2205_15679.Examples
public import Papers.arxiv_2205_15679.LoadSharing
public import Papers.arxiv_2205_15679.StrictExistence

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voter Counts for Concordant Voting Situations and Explicit Construction

Formalization of Section 4 of Emilio De Santis and Fabio Spizzichino, *Existence and construction
of voting situations concordant with ranking patterns* (`arXiv:2205.15679`), together with the
exact `LS(ε, σ)` verification of Example 1 in Section 5.

## Main declarations

* `validVoterCounts`, `validStrictVoterCounts`: the sets `Θ_m` and `Θ̂_m` of positive voter
  cardinalities simultaneously realizable for all (respectively, all strict) ranking patterns over
  `Fin m`.
* `validVoterCounts_nonempty`, `lcm_dvd_of_mem_validVoterCounts`,
  `add_factorial_mem_validVoterCounts`, `infsol`, `validVoterCounts_infinite`: properties of
  `Θ_m` (nonemptiness, divisibility by `lcm {2, ..., m}`, closure under `+ m!`, and infinitude).
* `barTheta`, `explicitStrictVS`, `explicitStrictVS_cast_eq_permProb_mul_barTheta`, `vote`:
  explicit voter count `θ̄_m` and closed-form voting situation `N_{σ, θ̄_m}` `q`-concordant with
  any strict ranking pattern `σ`.
* `barTheta_mem_validStrictVoterCounts`, `mem_validStrictVoterCounts_of_ge`, `infsol2`:
  membership of `θ̄_m` and of every integer `θ ≥ θ̄_m * m!` in `Θ̂_m`.
* `example1_lsEpsilon_permProb`: verification of the permutation probabilities of the canonical
  `m = 3` load-sharing model in Example 1 directly on `lsEpsilonMeasure`.

## Source correspondence

* `validVoterCounts`, `validStrictVoterCounts`: equations `set-sol`, `set-sol2`
  (`main.tex:1084-1094`).
* `infsol`: Theorem `infsol` (`main.tex:1106-1149`).
* `barTheta`: equation `DefinThetaSegnato` (`main.tex:1155-1165`).
* `infsol2`: Theorem `infsol2` (`main.tex:1166-1290`).
* `explicitStrictVS`, `vote`: equation `SpecialVotSit` and Theorem `vote`
  (`main.tex:1292-1324`).
* `example1_lsEpsilon_permProb`: Example `extra` (`main.tex:1480-1532`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15679

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

/-! ### Sets `Θ_m` and `Θ̂_m` of simultaneously realizable voter counts -/

/-- The set `Θ_m` of positive integers `θ` such that every ranking pattern `σ` over `Fin m`
admits a `q`-concordant voting situation with `θ` total voters. -/
def validVoterCounts (m : ℕ) : Set ℕ :=
  {θ | 0 < θ ∧ ∀ σ : RankingPattern m, ∃ N : VotingSituation m,
    IsQConcordant N σ ∧ totalVoters N = θ}

/-- The set `Θ̂_m` of positive integers `θ` such that every strict ranking pattern `σ` over
`Fin m` admits a `q`-concordant voting situation with `θ` total voters. -/
def validStrictVoterCounts (m : ℕ) : Set ℕ :=
  {θ | 0 < θ ∧ ∀ σ : RankingPattern m, σ.IsStrict → ∃ N : VotingSituation m,
    IsQConcordant N σ ∧ totalVoters N = θ}

/-- Unfolding lemma for `validVoterCounts`. -/
theorem mem_validVoterCounts_iff {m θ : ℕ} :
    θ ∈ validVoterCounts m ↔
      0 < θ ∧ ∀ σ : RankingPattern m, ∃ N : VotingSituation m,
        IsQConcordant N σ ∧ totalVoters N = θ :=
  Iff.rfl

/-- Unfolding lemma for `validStrictVoterCounts`. -/
theorem mem_validStrictVoterCounts_iff {m θ : ℕ} :
    θ ∈ validStrictVoterCounts m ↔
      0 < θ ∧ ∀ σ : RankingPattern m, σ.IsStrict → ∃ N : VotingSituation m,
        IsQConcordant N σ ∧ totalVoters N = θ :=
  Iff.rfl

/-- Every voter count simultaneously realizable for all ranking patterns is simultaneously
realizable for all strict ranking patterns (`Θ_m ⊆ Θ̂_m`). -/
theorem validVoterCounts_subset_strict (m : ℕ) :
    validVoterCounts m ⊆ validStrictVoterCounts m := by
  intro θ ⟨hpos, hall⟩
  exact ⟨hpos, fun σ _ ↦ hall σ⟩

/-! ### Theorem `infsol` (Section 4) -/

/-- Theorem `infsol` (part i): the set `Θ_m` is nonempty for every `m`. -/
theorem validVoterCounts_nonempty (m : ℕ) : (validVoterCounts m).Nonempty := by
  classical
  let pick : RankingPattern m → VotingSituation m :=
    fun σ ↦ Classical.choose (exists_isQConcordant σ)
  have hpick : ∀ σ : RankingPattern m,
      0 < totalVoters (pick σ) ∧ IsQConcordant (pick σ) σ :=
    fun σ ↦ Classical.choose_spec (exists_isQConcordant σ)
  let a : ℕ := Finset.univ.lcm (fun σ : RankingPattern m ↦ totalVoters (pick σ))
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨σ, _, hσ0⟩
    exact Nat.ne_of_gt (hpick σ).1 hσ0
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha_ne
  refine ⟨a, ha_pos, fun σ ↦ ?_⟩
  have hdvd : totalVoters (pick σ) ∣ a := Finset.dvd_lcm (Finset.mem_univ σ)
  let c : ℕ := a / totalVoters (pick σ)
  have hc_mul : c * totalVoters (pick σ) = a := Nat.div_mul_cancel hdvd
  have hc_pos : 0 < c := by
    by_contra hc0
    have h0 : c = 0 := Nat.eq_zero_of_not_pos hc0
    rw [h0, zero_mul] at hc_mul
    exact ha_ne hc_mul.symm
  refine ⟨smulVS c (pick σ), (isQConcordant_smulVS hc_pos (pick σ) σ).mpr (hpick σ).2, ?_⟩
  rw [totalVoters_smulVS, hc_mul]

/-- Theorem `infsol` (part ii): every `θ ∈ Θ_m` is a multiple of `lcm {2, ..., m}`. -/
theorem lcm_dvd_of_mem_validVoterCounts {m θ : ℕ} (hθ : θ ∈ validVoterCounts m) :
    (Finset.Icc 2 m).lcm id ∣ θ := by
  refine Finset.lcm_dvd fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < k)
  have hAcard : A.card = k := by
    have hbij : A.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        refine ⟨⟨n, lt_of_lt_of_le hn hk.2⟩, ?_, rfl⟩
        simp [A, hn]
    rw [hbij, Finset.card_range]
  have hA2 : 2 ≤ A.card := by omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨i₀, hi₀⟩ := hAne
  obtain ⟨N, hNconc, hNtot⟩ := hθ.2 (RankingPattern.allTied m)
  have heq : ∀ i ∈ A, votes N A i = votes N A i₀ := by
    intro i hi
    by_cases hii₀ : i = i₀
    · subst hii₀; rfl
    · have hne : (⟨i, hi⟩ : A) ≠ ⟨i₀, hi₀⟩ := fun h ↦ hii₀ (congrArg Subtype.val h)
      exact (hNconc A hA2 ⟨i, hi⟩ ⟨i₀, hi₀⟩ hne).2.mp rfl
  have hsum : θ = k * votes N A i₀ := by
    rw [← hNtot, ← sum_votes_eq_totalVoters N hAne]
    calc ∑ i ∈ A, votes N A i
        = ∑ _i ∈ A, votes N A i₀ := Finset.sum_congr rfl heq
      _ = A.card * votes N A i₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ = k * votes N A i₀ := by rw [hAcard]
  exact ⟨votes N A i₀, hsum⟩

/-- Theorem `infsol` (part iii): if `θ ∈ Θ_m`, then `θ + m! ∈ Θ_m`. -/
theorem add_factorial_mem_validVoterCounts {m θ : ℕ} (hθ : θ ∈ validVoterCounts m) :
    θ + m.factorial ∈ validVoterCounts m := by
  have hθpos : 0 < θ := hθ.1
  refine ⟨by omega, fun σ ↦ ?_⟩
  obtain ⟨N, hNconc, hNtot⟩ := hθ.2 σ
  refine ⟨shiftVS 1 N, (isQConcordant_shiftVS 1 N σ).mpr hNconc, ?_⟩
  rw [totalVoters_shiftVS, one_mul, hNtot, add_comm]

/-- Theorem `infsol` (combined statement): for any `m`, `Θ_m` is nonempty, every element is a
multiple of `lcm {2, ..., m}`, and `Θ_m` is closed under adding `m!`. -/
theorem infsol (m : ℕ) :
    (validVoterCounts m).Nonempty ∧
    (∀ θ ∈ validVoterCounts m, (Finset.Icc 2 m).lcm id ∣ θ) ∧
    (∀ θ ∈ validVoterCounts m, θ + m.factorial ∈ validVoterCounts m) :=
  ⟨validVoterCounts_nonempty m,
   fun _ hθ ↦ lcm_dvd_of_mem_validVoterCounts hθ,
   fun _ hθ ↦ add_factorial_mem_validVoterCounts hθ⟩

/-- Immediate consequence of Theorem `infsol`: `Θ_m` is infinite for every `m`. -/
theorem validVoterCounts_infinite (m : ℕ) : (validVoterCounts m).Infinite := by
  obtain ⟨θ₀, hθ₀⟩ := validVoterCounts_nonempty m
  have hseq : ∀ n : ℕ, θ₀ + n * m.factorial ∈ validVoterCounts m := by
    intro n
    induction n with
    | zero => simpa using hθ₀
    | succ n ih =>
      have hnext := add_factorial_mem_validVoterCounts ih
      simpa [Nat.succ_mul, add_assoc] using hnext
  have hinj : Function.Injective (fun n : ℕ ↦ θ₀ + n * m.factorial) := by
    intro a b hab
    have hfac : 0 < m.factorial := Nat.factorial_pos m
    have hmul : a * m.factorial = b * m.factorial := Nat.add_left_cancel hab
    exact Nat.eq_of_mul_eq_mul_right hfac hmul
  exact Set.infinite_of_injective_forall_mem hinj hseq

/-- Immediate consequence of Theorem `infsol`: `Θ̂_m` is infinite for every `m`. -/
theorem validStrictVoterCounts_infinite (m : ℕ) : (validStrictVoterCounts m).Infinite :=
  (validVoterCounts_infinite m).mono (validVoterCounts_subset_strict m)

/-! ### Explicit count `θ̄_m` and closed-form voting situation (Theorem `vote` and `infsol2`) -/

/-- Explicit integer `θ̄_m = ∏_{h = 2}^m (h * z_m^{h - 1} - h * (h - 1) / 2)`. -/
def barTheta (m : ℕ) : ℕ :=
  ∏ h ∈ Finset.Icc 2 m, (h * (zConst m) ^ (h - 1) - h * (h - 1) / 2)

/-- Unfolding lemma for `barTheta`. -/
theorem barTheta_def (m : ℕ) :
    barTheta m = ∏ h ∈ Finset.Icc 2 m, (h * (zConst m) ^ (h - 1) - h * (h - 1) / 2) :=
  rfl

/-- Guard against `ℕ` subtraction underflow in each factor of `barTheta m`:
`h * (h - 1) / 2 < h * z_m^{h - 1}` for all `2 ≤ h ≤ m`. -/
theorem half_mul_lt_mul_zConst_pow {m h : ℕ} (hh : h ∈ Finset.Icc 2 m) :
    h * (h - 1) / 2 < h * (zConst m) ^ (h - 1) := by
  rw [Finset.mem_Icc] at hh
  have hm : 1 ≤ m := by omega
  have hfac : 1 ≤ m.factorial := Nat.factorial_pos m
  have hz : m < zConst m := by
    rw [zConst_def]
    calc m < 17 * m := by omega
      _ = (17 * m) * 1 := (mul_one _).symm
      _ ≤ (17 * m) * m.factorial := Nat.mul_le_mul_left (17 * m) hfac
  have hpow : zConst m ≤ (zConst m) ^ (h - 1) := by
    calc zConst m = (zConst m) ^ 1 := (pow_one _).symm
      _ ≤ (zConst m) ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : h - 1 < (zConst m) ^ (h - 1) := by omega
  have h1 : h * (h - 1) / 2 ≤ h * (h - 1) := Nat.div_le_self _ 2
  have h2 : h * (h - 1) < h * (zConst m) ^ (h - 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  omega

/-- `barTheta m` is strictly positive for all `m`. -/
theorem barTheta_pos (m : ℕ) : 0 < barTheta m := by
  rw [barTheta_def]
  exact Finset.prod_pos fun h hh ↦ Nat.sub_pos_of_lt (half_mul_lt_mul_zConst_pow hh)

/-- Exact real cast of `barTheta m`. -/
theorem barTheta_cast_real (m : ℕ) :
    (barTheta m : ℝ) =
      ∏ h ∈ Finset.Icc 2 m,
        ((h : ℝ) * (zConst m : ℝ) ^ (h - 1) - ((h * (h - 1) : ℕ) : ℝ) / 2) := by
  rw [barTheta_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun h hh ↦ ?_
  have hlt := half_mul_lt_mul_zConst_pow hh
  have heven : 2 ∣ h * (h - 1) := by
    rcases Nat.even_or_odd h with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (h - 1), by rw [hr]; ring⟩
    · refine ⟨h * r, ?_⟩
      have : h - 1 = 2 * r := by omega
      rw [this]; ring
  rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_div heven (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
  norm_num

/-- Complement of the first `k` elements of `π` has cardinality `m - k`. -/
theorem card_compl_ofPerm {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) :
    ((PrefixTuple.ofPerm π k hk).toFinsetᶜ).card = m - k := by
  rw [Finset.card_compl, Fintype.card_fin, PrefixTuple.card_toFinset]

/-- The element `π k` belongs to the complement of the first `k` elements of `π`. -/
theorem mem_compl_ofPerm {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) (hk : k < m) :
    π ⟨k, hk⟩ ∈ (PrefixTuple.ofPerm π k (le_of_lt hk)).toFinsetᶜ := by
  rw [Finset.mem_compl, PrefixTuple.mem_toFinset_iff]
  rintro ⟨r, hr⟩
  have heq : (⟨r.1, lt_of_lt_of_le r.2 (le_of_lt hk)⟩ : Fin m) = ⟨k, hk⟩ :=
    π.injective hr
  have : r.1 = k := congrArg Fin.val heq
  omega

/-- Guard against `ℕ` subtraction underflow in each factor of `explicitStrictVS`:
`σ.rank A hA j - 1 < z_m^{m - 1 - k}` for `k < m - 1`. -/
private theorem rank_sub_one_lt_zConst_pow {m : ℕ} (σ : RankingPattern m)
    (π : Equiv.Perm (Fin m)) (k : Fin (m - 1)) :
    let hk : k.1 < m := by omega
    let A := (PrefixTuple.ofPerm π k.1 (le_of_lt hk)).toFinsetᶜ
    have hA : 2 ≤ A.card := by rw [card_compl_ofPerm]; omega
    σ.rank A hA ⟨π ⟨k.1, hk⟩, mem_compl_ofPerm π k.1 hk⟩ - 1 <
      (zConst m) ^ (m - 1 - k.1) := by
  intro hk A hA
  have hle := (σ.isRanking A hA).le_card ⟨π ⟨k.1, hk⟩, mem_compl_ofPerm π k.1 hk⟩
  rw [card_compl_ofPerm] at hle
  have hm : 1 ≤ m := by omega
  have hfac : 1 ≤ m.factorial := Nat.factorial_pos m
  have hz : m < zConst m := by
    rw [zConst_def]
    calc m < 17 * m := by omega
      _ = (17 * m) * 1 := (mul_one _).symm
      _ ≤ (17 * m) * m.factorial := Nat.mul_le_mul_left (17 * m) hfac
  have hpow : zConst m ≤ (zConst m) ^ (m - 1 - k.1) := by
    calc zConst m = (zConst m) ^ 1 := (pow_one _).symm
      _ ≤ (zConst m) ^ (m - 1 - k.1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Closed-form voting situation `N_{σ, θ̄_m}`:
`N(j_1, ..., j_m) = ∏_{k = 1}^{m - 1} (z_m^{m - k} - σ([m] \ {j_1, ..., j_{k - 1}}, j_k) + 1)`. -/
def explicitStrictVS {m : ℕ} (σ : RankingPattern m) : VotingSituation m :=
  fun π ↦
    ∏ k : Fin (m - 1),
      ((zConst m) ^ (m - 1 - k.1) -
        (σ.rank ((PrefixTuple.ofPerm π k.1 (by omega)).toFinsetᶜ)
          (by rw [card_compl_ofPerm]; omega)
          ⟨π ⟨k.1, by omega⟩, mem_compl_ofPerm π k.1 (by omega)⟩ - 1))

/-- Exact factor identity: for any strict ranking pattern `σ` and any permutation `π`,
`explicitStrictVS σ π = p_m(π) * θ̄_m`, where `p_m` are the permutation probabilities of the
canonical load-sharing model `LS(ε*, σ)`. -/
theorem explicitStrictVS_cast_eq_permProb_mul_barTheta {m : ℕ} {σ : RankingPattern m}
    (hσ : σ.IsStrict) (π : Equiv.Perm (Fin m)) :
    (explicitStrictVS σ π : ℝ) =
      permProb (lsEpsilonMeasure σ (canonicalEps m) (isAdmissibleEps_canonicalEps m))
        (fun i x ↦ x i) π * (barTheta m : ℝ) := by
  let hε := isAdmissibleEps_canonicalEps m
  let M := (lsEpsilonParams σ (canonicalEps m) hε).toOrderDependent
  rw [lsEpsilonMeasure_def, permProb_lsMeasure, lsPermWeight_def, lsPrefixWeight_def,
    barTheta_cast_real]
  by_cases hm2 : m < 2
  · have hicc : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
    have hlhs : explicitStrictVS σ π = 1 := by
      unfold explicitStrictVS
      exact Finset.prod_eq_one fun k _ ↦ absurd k.2 (by omega)
    rw [hlhs, Nat.cast_one, hicc, Finset.prod_empty, mul_one]
    symm
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hk0 : k.1 = 0 := by omega
    have hm1 : m = 1 := by omega
    let t := (PrefixTuple.ofPerm π m le_rfl).take k.1 (le_of_lt k.2)
    have hcard1 : t.toFinsetᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, PrefixTuple.card_toFinset]
      omega
    have hlt2 : t.toFinsetᶜ.card < 2 := by omega
    have hrate : M.rate k.1 k.2 t ((PrefixTuple.ofPerm π m le_rfl).1 k)
        (PrefixTuple.not_mem_take_toFinset _ k) = 1 := by
      change (lsEpsilonParams σ (canonicalEps m) hε).rate t.toFinset
        ((PrefixTuple.ofPerm π m le_rfl).1 k) (PrefixTuple.not_mem_take_toFinset _ k) = 1
      exact lsEpsilonParams_rate_of_lt_two σ (canonicalEps m) hε hlt2
        (PrefixTuple.not_mem_take_toFinset _ k)
    have htot : M.totalRate k.1 k.2 t = 1 := by
      change (lsEpsilonParams σ (canonicalEps m) hε).totalRate t.toFinset = 1
      rw [totalRate_lsEpsilonParams hσ (canonicalEps m) hε t.toFinset (by omega), hcard1]
      simp [canonicalEps_of_lt_two]
    rw [hrate, htot, div_one]
  · push Not at hm2
    have hlast_one :
        M.rate (m - 1) (by omega)
          ((PrefixTuple.ofPerm π m le_rfl).take (m - 1) (by omega))
          ((PrefixTuple.ofPerm π m le_rfl).1 ⟨m - 1, by omega⟩)
          (PrefixTuple.not_mem_take_toFinset _ ⟨m - 1, by omega⟩) /
        M.totalRate (m - 1) (by omega)
          ((PrefixTuple.ofPerm π m le_rfl).take (m - 1) (by omega)) = 1 := by
      let t := (PrefixTuple.ofPerm π m le_rfl).take (m - 1) (by omega)
      have hcard1 : t.toFinsetᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, PrefixTuple.card_toFinset]
        omega
      have hlt2 : t.toFinsetᶜ.card < 2 := by omega
      have hrate : M.rate (m - 1) (by omega) t ((PrefixTuple.ofPerm π m le_rfl).1 ⟨m - 1, by omega⟩)
          (PrefixTuple.not_mem_take_toFinset _ ⟨m - 1, by omega⟩) = 1 := by
        change (lsEpsilonParams σ (canonicalEps m) hε).rate t.toFinset
          ((PrefixTuple.ofPerm π m le_rfl).1 ⟨m - 1, by omega⟩)
          (PrefixTuple.not_mem_take_toFinset _ ⟨m - 1, by omega⟩) = 1
        exact lsEpsilonParams_rate_of_lt_two σ (canonicalEps m) hε hlt2
          (PrefixTuple.not_mem_take_toFinset _ ⟨m - 1, by omega⟩)
      have htot : M.totalRate (m - 1) (by omega) t = 1 := by
        change (lsEpsilonParams σ (canonicalEps m) hε).totalRate t.toFinset = 1
        rw [totalRate_lsEpsilonParams hσ (canonicalEps m) hε t.toFinset (by omega), hcard1]
        simp [canonicalEps_of_lt_two]
      rw [hrate, htot, div_one]
    have hprod_split :
        (∏ k : Fin m,
          M.rate k.1 k.2 ((PrefixTuple.ofPerm π m le_rfl).take k.1 (le_of_lt k.2))
            ((PrefixTuple.ofPerm π m le_rfl).1 k)
            (PrefixTuple.not_mem_take_toFinset _ k) /
          M.totalRate k.1 k.2 ((PrefixTuple.ofPerm π m le_rfl).take k.1 (le_of_lt k.2))) =
        ∏ k : Fin (m - 1),
          M.rate k.1 (by omega)
            (PrefixTuple.ofPerm π k.1 (by omega))
            (π ⟨k.1, by omega⟩)
            (Finset.mem_compl.mp (mem_compl_ofPerm π k.1 (by omega))) /
          M.totalRate k.1 (by omega) (PrefixTuple.ofPerm π k.1 (by omega)) := by
      let emb : Fin (m - 1) ↪ Fin m :=
        ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsplit : (Finset.univ : Finset (Fin m)) =
          insert ⟨m - 1, by omega⟩ ((Finset.univ : Finset (Fin (m - 1))).map emb) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
        by_cases hx : x.1 = m - 1
        · left; exact Fin.ext hx
        · right; exact ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩
      rw [hsplit, Finset.prod_insert]
      · rw [hlast_one, one_mul, Finset.prod_map]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have htake : (PrefixTuple.ofPerm π m le_rfl).take k.1 (by omega) =
            PrefixTuple.ofPerm π k.1 (by omega) :=
          PrefixTuple.take_ofPerm π (by omega) le_rfl
        change M.rate k.1 (by omega)
            ((PrefixTuple.ofPerm π m le_rfl).take k.1 (by omega))
            (π ⟨k.1, by omega⟩) _ /
          M.totalRate k.1 (by omega) ((PrefixTuple.ofPerm π m le_rfl).take k.1 (by omega)) = _
        simp only [htake]
      · simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
        intro k hk
        have : k.1 = m - 1 := congrArg Fin.val hk
        omega
    rw [hprod_split]
    have hbar_reindex :
        (∏ h ∈ Finset.Icc 2 m,
          ((h : ℝ) * (zConst m : ℝ) ^ (h - 1) - ((h * (h - 1) : ℕ) : ℝ) / 2)) =
        ∏ k : Fin (m - 1),
          (((m - k.1 : ℕ) : ℝ) * (zConst m : ℝ) ^ (m - 1 - k.1) -
            (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) / 2) := by
      refine Finset.prod_bij (fun h hh ↦ (⟨m - h, by
        rw [Finset.mem_Icc] at hh; omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [Finset.mem_Icc] at hh₁ hh₂
        have : m - h₁ = m - h₂ := congrArg Fin.val heq
        omega
      · intro k _
        refine ⟨m - k.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · intro h hh
        rw [Finset.mem_Icc] at hh
        have h1 : m - (m - h) = h := by omega
        have h2 : m - 1 - (m - h) = h - 1 := by omega
        rw [h1, h2]
    rw [hbar_reindex, ← Finset.prod_mul_distrib]
    unfold explicitStrictVS
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    let t := PrefixTuple.ofPerm π k.1 (by omega)
    let A := t.toFinsetᶜ
    have hAcard : A.card = m - k.1 := card_compl_ofPerm π k.1 (by omega)
    have hA2 : 2 ≤ A.card := by omega
    have hA1 : 1 ≤ t.toFinsetᶜ.card := by
      change 1 ≤ A.card
      omega
    have hzpos : (0 : ℝ) < (zConst m : ℝ) ^ (m - 1 - k.1) := by
      have : 0 < zConst m := zConst_pos (by omega)
      positivity
    have hpow_ne : ((zConst m : ℝ) ^ (m - 1 - k.1)) ≠ 0 := ne_of_gt hzpos
    have hden_pos : (0 : ℝ) < ((m - k.1 : ℕ) : ℝ) * (zConst m : ℝ) ^ (m - 1 - k.1) -
        (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) / 2 := by
      have hlt := half_mul_lt_mul_zConst_pow (m := m) (h := m - k.1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have heven : 2 ∣ (m - k.1) * (m - k.1 - 1) := by
        rcases Nat.even_or_odd (m - k.1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (m - k.1 - 1), by rw [hr]; ring⟩
        · refine ⟨(m - k.1) * r, ?_⟩
          have : m - k.1 - 1 = 2 * r := by omega
          rw [this]; ring
      have hdiv_cast : (((m - k.1) * (m - k.1 - 1) / 2 : ℕ) : ℝ) =
          (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) / 2 := by
        rw [Nat.cast_div heven (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
        norm_num
      have hreal : (((m - k.1) * (m - k.1 - 1) / 2 : ℕ) : ℝ) <
          (((m - k.1) * (zConst m) ^ (m - k.1 - 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      rw [hdiv_cast] at hreal
      have hmul_cast : (((m - k.1) * (zConst m) ^ (m - k.1 - 1) : ℕ) : ℝ) =
          ((m - k.1 : ℕ) : ℝ) * (zConst m : ℝ) ^ (m - 1 - k.1) := by
        have hexp : m - k.1 - 1 = m - 1 - k.1 := by omega
        rw [hexp, Nat.cast_mul, Nat.cast_pow]
      rw [hmul_cast] at hreal
      linarith
    have hrate : M.rate k.1 (by omega) t (π ⟨k.1, by omega⟩)
        (Finset.mem_compl.mp (mem_compl_ofPerm π k.1 (by omega))) =
        1 - ((σ.rank A hA2 ⟨π ⟨k.1, by omega⟩, mem_compl_ofPerm π k.1 (by omega)⟩ - 1 : ℕ) : ℝ) *
          ((zConst m : ℝ) ^ (m - 1 - k.1))⁻¹ := by
      change (lsEpsilonParams σ (canonicalEps m) hε).rate t.toFinset (π ⟨k.1, by omega⟩)
        (Finset.mem_compl.mp (mem_compl_ofPerm π k.1 (by omega))) = _
      rw [lsEpsilonParams_rate_of_two_le σ (canonicalEps m) hε hA2,
        canonicalEps_of_two_le m hA2, hAcard]
      have hexp : m - k.1 - 1 = m - 1 - k.1 := by omega
      rw [hexp]
    have htot : M.totalRate k.1 (by omega) t =
        ((m - k.1 : ℕ) : ℝ) -
          (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) / 2 * ((zConst m : ℝ) ^ (m - 1 - k.1))⁻¹ := by
      change (lsEpsilonParams σ (canonicalEps m) hε).totalRate t.toFinset = _
      rw [totalRate_lsEpsilonParams hσ (canonicalEps m) hε t.toFinset hA1,
        canonicalEps_of_two_le m hA2, hAcard]
      have hexp : m - k.1 - 1 = m - 1 - k.1 := by omega
      rw [hexp]
    rw [hrate, htot]
    have hlt_nat := rank_sub_one_lt_zConst_pow σ π k
    rw [Nat.cast_sub (le_of_lt hlt_nat), Nat.cast_pow]
    have hden_ne : (((m - k.1 : ℕ) : ℝ) * (zConst m : ℝ) ^ (m - 1 - k.1) -
        (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) / 2) ≠ 0 := ne_of_gt hden_pos
    have htot_eq :
        ((m - k.1 : ℕ) : ℝ) -
          (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) / 2 * ((zConst m : ℝ) ^ (m - 1 - k.1))⁻¹ =
        (((m - k.1 : ℕ) : ℝ) * (zConst m : ℝ) ^ (m - 1 - k.1) -
          (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) / 2) / (zConst m : ℝ) ^ (m - 1 - k.1) := by
      field_simp [hpow_ne]
    rw [htot_eq]
    have hden2_ne : (zConst m : ℝ) ^ (m - 1 - k.1) * ((m - k.1 : ℕ) : ℝ) * 2 -
        (((m - k.1) * (m - k.1 - 1) : ℕ) : ℝ) ≠ 0 := by linarith
    field_simp [hpow_ne, hden_ne, hden2_ne]
    rfl

/-- Total voters of `explicitStrictVS σ` equals `barTheta m` for any strict ranking pattern `σ`. -/
theorem totalVoters_explicitStrictVS {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict) :
    totalVoters (explicitStrictVS σ) = barTheta m := by
  have hreal : (totalVoters (explicitStrictVS σ) : ℝ) = (barTheta m : ℝ) := by
    rw [totalVoters_def, Nat.cast_sum]
    simp_rw [explicitStrictVS_cast_eq_permProb_mul_barTheta hσ]
    rw [← Finset.sum_mul,
      sum_permProb_eq_one (lsEpsilonMeasure σ (canonicalEps m) (isAdmissibleEps_canonicalEps m))
        (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure _),
      one_mul]
  exact Nat.cast_injective hreal

/-- For any `m` (in particular `m ≥ 2`) and any strict ranking pattern `σ` over `Fin m`, the
explicit voting situation `explicitStrictVS σ` is `q`-concordant with `σ` and has total voter
count `barTheta m`. -/
theorem vote {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict) :
    IsQConcordant (explicitStrictVS σ) σ ∧ totalVoters (explicitStrictVS σ) = barTheta m := by
  have htot : totalVoters (explicitStrictVS σ) = barTheta m := totalVoters_explicitStrictVS hσ
  have hpos : 0 < totalVoters (explicitStrictVS σ) := by rw [htot]; exact barTheta_pos m
  have hpm : ∀ π : Equiv.Perm (Fin m),
      permProb (lsEpsilonMeasure σ (canonicalEps m) (isAdmissibleEps_canonicalEps m))
        (fun i x ↦ x i) π =
      (explicitStrictVS σ π : ℝ) / (totalVoters (explicitStrictVS σ) : ℝ) := by
    intro π
    rw [htot, explicitStrictVS_cast_eq_permProb_mul_barTheta hσ π]
    have hb_ne : (barTheta m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (barTheta_pos m))
    field_simp [hb_ne]
  have hpconc : IsPConcordant
      (lsEpsilonMeasure σ (canonicalEps m) (isAdmissibleEps_canonicalEps m))
      (fun i x ↦ x i) σ :=
    isPConcordant_lsEpsilon_canonical hσ
      (lsEpsilonMeasure σ (canonicalEps m) (isAdmissibleEps_canonicalEps m))
      (fun i x ↦ x i) ⟨aemeasurable_id, Measure.map_id⟩
  have hqconc : IsQConcordant (explicitStrictVS σ) σ :=
    (isPConcordant_iff_isQConcordant (explicitStrictVS σ) hpos
      (lsEpsilonMeasure σ (canonicalEps m) (isAdmissibleEps_canonicalEps m))
      (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure _) hpm σ).mp hpconc
  exact ⟨hqconc, htot⟩

/-! ### Theorem `infsol2` (Section 4) -/

/-- Theorem `infsol2` (part i): the explicit integer `barTheta m` belongs to `Θ̂_m`. -/
theorem barTheta_mem_validStrictVoterCounts (m : ℕ) :
    barTheta m ∈ validStrictVoterCounts m := by
  refine ⟨barTheta_pos m, fun σ hσ ↦ ?_⟩
  exact ⟨explicitStrictVS σ, vote hσ⟩

/-- Theorem `infsol2` (part ii): every integer `θ ≥ barTheta m * m!` belongs to `Θ̂_m`. -/
theorem mem_validStrictVoterCounts_of_ge {m θ : ℕ} (hθ : barTheta m * m.factorial ≤ θ) :
    θ ∈ validStrictVoterCounts m := by
  have hfac_pos : 0 < m.factorial := Nat.factorial_pos m
  have hbar_pos : 0 < barTheta m := barTheta_pos m
  have hθ_pos : 0 < θ := lt_of_lt_of_le (Nat.mul_pos hbar_pos hfac_pos) hθ
  refine ⟨hθ_pos, fun σ hσ ↦ ?_⟩
  let q : ℕ := θ / m.factorial
  let r : ℕ := θ % m.factorial
  have hq_ge : barTheta m ≤ q := (Nat.le_div_iff_mul_le hfac_pos).mpr hθ
  have hr_lt : r < m.factorial := Nat.mod_lt θ hfac_pos
  have hdiv_mod : q * m.factorial + r = θ := by
    have hdm : m.factorial * q + r = θ := Nat.div_add_mod θ m.factorial
    linarith
  let e : Equiv.Perm (Fin m) ≃ Fin m.factorial :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])
  let χ : VotingSituation m := fun π ↦ if (e π).1 < r then 1 else 0
  have hχ_tot : totalVoters χ = r := by
    rw [totalVoters_def]
    have hbij :
        (∑ π : Equiv.Perm (Fin m), χ π) =
          ∑ k : Fin m.factorial, if k.1 < r then 1 else 0 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hbij, ← Finset.card_filter]
    have hcard : (Finset.univ.filter (fun k : Fin m.factorial ↦ k.1 < r)).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k₁ _ k₂ _ h
        exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        refine ⟨⟨n, lt_trans hn hr_lt⟩, ?_, rfl⟩
        simp [hn]
    rw [hcard, Finset.card_range]
  let N₀ : VotingSituation m :=
    shiftVS (q - barTheta m) (smulVS m.factorial (explicitStrictVS σ))
  let N : VotingSituation m := addVS N₀ χ
  have hvote := vote hσ
  have hN_tot : totalVoters N = θ := by
    rw [totalVoters_addVS, totalVoters_shiftVS, totalVoters_smulVS, hvote.2, hχ_tot]
    have hsub : (q - barTheta m) * m.factorial + m.factorial * barTheta m = q * m.factorial := by
      have := Nat.sub_add_cancel hq_ge
      calc (q - barTheta m) * m.factorial + m.factorial * barTheta m
          = ((q - barTheta m) + barTheta m) * m.factorial := by ring
        _ = q * m.factorial := by rw [this]
    omega
  refine ⟨N, ?_, hN_tot⟩
  rw [isQConcordant_iff_of_isStrict N hσ]
  intro A hA i j hlt
  have hstrict_lt : votes (explicitStrictVS σ) A j.1 < votes (explicitStrictVS σ) A i.1 :=
    (isQConcordant_iff_of_isStrict (explicitStrictVS σ) hσ).mp hvote.1 A hA i j hlt
  have hsep_smul : votes (smulVS m.factorial (explicitStrictVS σ)) A j.1 + m.factorial ≤
      votes (smulVS m.factorial (explicitStrictVS σ)) A i.1 := by
    rw [votes_smulVS, votes_smulVS]
    have h1 : votes (explicitStrictVS σ) A j.1 + 1 ≤ votes (explicitStrictVS σ) A i.1 := hstrict_lt
    calc m.factorial * votes (explicitStrictVS σ) A j.1 + m.factorial
        = m.factorial * (votes (explicitStrictVS σ) A j.1 + 1) := by ring
      _ ≤ m.factorial * votes (explicitStrictVS σ) A i.1 := Nat.mul_le_mul_left m.factorial h1
  have hsep_N₀ : votes N₀ A j.1 + m.factorial ≤ votes N₀ A i.1 := by
    dsimp only [N₀]
    rw [votes_shiftVS, votes_shiftVS, card_isWinnerIn_eq A j.2 i.2]
    omega
  have hχ_le : votes χ A j.1 ≤ r := by
    rw [← hχ_tot]
    exact votes_le_totalVoters χ A j.1
  dsimp only [N]
  rw [votes_addVS, votes_addVS]
  omega

/-- Theorem `infsol2` (combined statement): for any `m`, `barTheta m ∈ Θ̂_m` and every integer
`θ ≥ barTheta m * m!` belongs to `Θ̂_m`. -/
theorem infsol2 (m : ℕ) :
    barTheta m ∈ validStrictVoterCounts m ∧
    ∀ θ : ℕ, barTheta m * m.factorial ≤ θ → θ ∈ validStrictVoterCounts m :=
  ⟨barTheta_mem_validStrictVoterCounts m, fun _ hθ ↦ mem_validStrictVoterCounts_of_ge hθ⟩

/-! ### Exact Example 1 load-sharing probability bridge (`main.tex:1510-1528`) -/

private theorem rank_eq_of_set_eq {m : ℕ} (σ : RankingPattern m) {A B : Finset (Fin m)}
    (hAB : A = B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) {x : Fin m} (hxA : x ∈ A) (hxB : x ∈ B) :
    σ.rank A hA ⟨x, hxA⟩ = σ.rank B hB ⟨x, hxB⟩ := by
  subst hAB
  rfl

/-- For the `m = 3` strict ranking pattern `example1Pattern` and canonical choice
`a = 1 / 306 = canonicalEps 3 2` (`zConst 3 = 306`), the six permutation probabilities of the
genuine load-sharing model `lsEpsilonMeasure example1Pattern (canonicalEps 3)` equal the exact
expressions with denominator `3(1 - a^2)(2 - a)` for `p(1, 3, 2)` and `p(3, 2, 1)`. -/
theorem example1_lsEpsilon_permProb :
    let a : ℝ := (1 : ℝ) / 306
    let μ := lsEpsilonMeasure example1Pattern (canonicalEps 3) (isAdmissibleEps_canonicalEps 3)
    let p := fun π ↦ permProb μ (fun i x ↦ x i) π
    p (Equiv.refl (Fin 3)) = 1 / (3 * (1 + a) * (2 - a)) ∧
    p (Equiv.swap (1 : Fin 3) 2) = 1 / (3 * (1 - a ^ 2) * (2 - a)) ∧
    p (Equiv.swap (0 : Fin 3) 1) = (1 - a) / (3 * (2 - a)) ∧
    p ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)) = 1 / (3 * (2 - a)) ∧
    p ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) =
      (1 - 2 * a ^ 2) / (3 * (1 + a) * (2 - a)) ∧
    p (Equiv.swap (0 : Fin 3) 2) = (1 - 2 * a ^ 2) / (3 * (1 - a ^ 2) * (2 - a)) := by
  intro a μ p
  have hz3 : zConst 3 = 306 := by rw [zConst_def]; decide
  have hbar : barTheta 3 = (2 * 306 - 1) * (3 * 306 ^ 2 - 3) := by
    rw [barTheta_def]
    have hicc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hicc, Finset.prod_pair (by decide), hz3]
    norm_num
  have hbar_val : (barTheta 3 : ℝ) = (2 * 306 - 1 : ℝ) * (3 * 306 ^ 2 - 3 : ℝ) := by
    rw [hbar]; push_cast; ring
  have hbar_ne : (barTheta 3 : ℝ) ≠ 0 := by rw [hbar_val]; norm_num
  have hp_eq : ∀ π : Equiv.Perm (Fin 3), p π = (explicitStrictVS example1Pattern π : ℝ) /
      (barTheta 3 : ℝ) := by
    intro π
    have h := explicitStrictVS_cast_eq_permProb_mul_barTheta example1Pattern_isStrict π
    dsimp only [p, μ]
    field_simp [hbar_ne] at h ⊢
    linarith
  have heval : ∀ π : Equiv.Perm (Fin 3),
      explicitStrictVS example1Pattern π =
        (306 ^ 2 - (example1Pattern.rank Finset.univ (by decide) ⟨π 0, Finset.mem_univ _⟩ - 1)) *
        (306 - (example1Pattern.rank ({π 1, π 2} : Finset (Fin 3))
          (by rw [Finset.card_pair (fun h ↦ by have := π.injective h; simp at this)])
          ⟨π 1, by simp⟩ - 1)) := by
    intro π
    unfold explicitStrictVS
    rw [Fin.prod_univ_two]
    have h0 : (PrefixTuple.ofPerm π 0 (by omega)).toFinsetᶜ = (Finset.univ : Finset (Fin 3)) := by
      ext x; simp [PrefixTuple.mem_toFinset_iff]
    have h1 : (PrefixTuple.ofPerm π 1 (by omega)).toFinsetᶜ = ({π 1, π 2} : Finset (Fin 3)) := by
      ext x
      simp only [Finset.mem_compl, PrefixTuple.mem_toFinset_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hne0 : (π.symm x).1 ≠ 0 := by
          intro h0'
          refine hx ⟨0, ?_⟩
          have hfin : π.symm x = 0 := Fin.ext h0'
          simpa [PrefixTuple.ofPerm_apply] using congrArg π hfin.symm
        have hlt3 : (π.symm x).1 < 3 := (π.symm x).2
        have hcases : (π.symm x).1 = 1 ∨ (π.symm x).1 = 2 := by omega
        rcases hcases with h | h
        · left
          have hfin : π.symm x = 1 := Fin.ext h
          simpa using (congrArg π hfin)
        · right
          have hfin : π.symm x = 2 := Fin.ext h
          simpa using (congrArg π hfin)
      · rintro (rfl | rfl) ⟨r, hr⟩
        · have hr0 : r = 0 := Fin.eq_zero r
          subst hr0
          have := π.injective hr
          simp at this
        · have hr0 : r = 0 := Fin.eq_zero r
          subst hr0
          have := π.injective hr
          simp at this
    have hrank0 := rank_eq_of_set_eq example1Pattern h0
      (by rw [card_compl_ofPerm]; omega) (by decide)
      (mem_compl_ofPerm π 0 (by omega)) (Finset.mem_univ (π 0))
    have hrank1 := rank_eq_of_set_eq example1Pattern h1
      (by rw [card_compl_ofPerm])
      (by rw [Finset.card_pair (fun h ↦ by have := π.injective h; simp at this)])
      (mem_compl_ofPerm π 1 (by omega)) (by simp)
    simp only [Fin.val_zero, Fin.val_one, hz3] at hrank0 hrank1 ⊢
    rw [hrank0, hrank1]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp_eq, heval, hbar_val]
    have h1 : example1Pattern.rank Finset.univ (by decide)
        ⟨(Equiv.refl (Fin 3)) 0, Finset.mem_univ _⟩ = 1 := by decide
    have h2 : example1Pattern.rank
        ({(Equiv.refl (Fin 3)) 1, (Equiv.refl (Fin 3)) 2} : Finset (Fin 3))
        (by decide) ⟨(Equiv.refl (Fin 3)) 1, by decide⟩ = 2 := by decide
    rw [h1, h2]
    dsimp only [a]; norm_num
  · rw [hp_eq, heval, hbar_val]
    have h1 : example1Pattern.rank Finset.univ (by decide)
        ⟨(Equiv.swap (1 : Fin 3) 2) 0, Finset.mem_univ _⟩ = 1 := by decide
    have h2 : example1Pattern.rank
        ({(Equiv.swap (1 : Fin 3) 2) 1, (Equiv.swap (1 : Fin 3) 2) 2} : Finset (Fin 3))
        (by decide) ⟨(Equiv.swap (1 : Fin 3) 2) 1, by decide⟩ = 1 := by decide
    rw [h1, h2]
    dsimp only [a]; norm_num
  · rw [hp_eq, heval, hbar_val]
    have h1 : example1Pattern.rank Finset.univ (by decide)
        ⟨(Equiv.swap (0 : Fin 3) 1) 0, Finset.mem_univ _⟩ = 2 := by decide
    have h2 : example1Pattern.rank
        ({(Equiv.swap (0 : Fin 3) 1) 1, (Equiv.swap (0 : Fin 3) 1) 2} : Finset (Fin 3))
        (by decide) ⟨(Equiv.swap (0 : Fin 3) 1) 1, by decide⟩ = 2 := by decide
    rw [h1, h2]
    dsimp only [a]; norm_num
  · rw [hp_eq, heval, hbar_val]
    let π := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)
    have h1 : example1Pattern.rank Finset.univ (by decide) ⟨π 0, Finset.mem_univ _⟩ = 2 := by
      decide
    have h2 : example1Pattern.rank ({π 1, π 2} : Finset (Fin 3)) (by decide)
        ⟨π 1, by decide⟩ = 1 := by decide
    rw [h1, h2]
    dsimp only [a]; norm_num
  · rw [hp_eq, heval, hbar_val]
    let π := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
    have h1 : example1Pattern.rank Finset.univ (by decide) ⟨π 0, Finset.mem_univ _⟩ = 3 := by
      decide
    have h2 : example1Pattern.rank ({π 1, π 2} : Finset (Fin 3)) (by decide)
        ⟨π 1, by decide⟩ = 2 := by decide
    rw [h1, h2]
    dsimp only [a]; norm_num
  · rw [hp_eq, heval, hbar_val]
    have h1 : example1Pattern.rank Finset.univ (by decide)
        ⟨(Equiv.swap (0 : Fin 3) 2) 0, Finset.mem_univ _⟩ = 3 := by decide
    have h2 : example1Pattern.rank
        ({(Equiv.swap (0 : Fin 3) 2) 1, (Equiv.swap (0 : Fin 3) 2) 2} : Finset (Fin 3))
        (by decide) ⟨(Equiv.swap (0 : Fin 3) 2) 1, by decide⟩ = 1 := by decide
    rw [h1, h2]
    dsimp only [a]; norm_num

end Papers.arxiv_2205_15679
