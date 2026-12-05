module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2211_12587.FixedFacilityOptima

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fixed-Facility $k$-Center Optima and Repaired Binary Search (Algorithm 3)

Lean 4 formalization of guarded `WithTop ℝ` fixed-facility $k$-center optima, the repaired binary
search algorithm (`Alg. 3`), and concrete witnesses documenting discrepancies in the compiled
pseudocode of Algorithm 3 from Ali Kaan Kurbanzade and Julia Gaudio, *Joint Facility and Demand
Location Problem* (`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- **Guarded $k$-center optima**: `Papers.arxiv_2211_12587.fixedFacCenterOpt`,
  `Papers.arxiv_2211_12587.fixedFacCenterOpt_eq_top_iff`,
  `Papers.arxiv_2211_12587.fixedFacCenterOpt_eq_coe_iff`,
  `Papers.arxiv_2211_12587.fixedFacCenterOpt_le_of_lpFeasible`,
  `Papers.arxiv_2211_12587.fixedFacCenterOpt_exists_attaining`,
  `Papers.arxiv_2211_12587.fixedFacCenterOpt_mem_costValues`, plus non-colocated counterparts
  `Papers.arxiv_2211_12587.fixedFacCenterOptNonColoc`,
  `Papers.arxiv_2211_12587.fixedFacCenterOptNonColoc_eq_top_iff`,
  `Papers.arxiv_2211_12587.fixedFacCenterOptNonColoc_eq_coe_iff`,
  `Papers.arxiv_2211_12587.fixedFacCenterOptNonColoc_le_of_lpFeasible`,
  `Papers.arxiv_2211_12587.fixedFacCenterOptNonColoc_exists_attaining`,
  `Papers.arxiv_2211_12587.fixedFacCenterOptNonColoc_mem_costValues`.
- **Repaired Algorithm 3**: `Papers.arxiv_2211_12587.sortedCosts`,
  `Papers.arxiv_2211_12587.centerBinarySearch`,
  `Papers.arxiv_2211_12587.centerBinarySearchSteps`,
  `Papers.arxiv_2211_12587.centerBinarySearch_spec`,
  `Papers.arxiv_2211_12587.centerBinarySearch_steps_le`,
  `Papers.arxiv_2211_12587.alg3_repaired_eq_fixedFacCenterOpt`,
  `Papers.arxiv_2211_12587.alg3_repaired_full_eq_fixedFacCenterOpt`,
  `Papers.arxiv_2211_12587.alg3_nonColocated_repaired_eq_fixedFacCenterOptNonColoc`.
- **Literal Algorithm 3 witnesses**: `Papers.arxiv_2211_12587.alg3LiteralStep`,
  `Papers.arxiv_2211_12587.alg3MidUpdatedWhileLtSubOne`,
  `Papers.arxiv_2211_12587.alg3Literal_frozen_mid_infeasible_witness`,
  `Papers.arxiv_2211_12587.alg3Literal_frozen_mid_nonterminating_witness`,
  `Papers.arxiv_2211_12587.alg3Literal_while_lt_sub_one_suboptimal_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22), Section 3
Algorithm 3 (, lines 290–330).

## Formalization Notes

- **Algorithm 3 (`main.tex` lines 302–328)**: (i) `mid` is set before `while low < high - 1` and not
  updated inside the loop, causing both infeasible returns and non-terminating fixed points;
  (ii) `while low < high - 1` can exit before checking index `0` even if `mid` is updated; and
  (iii) the pseudocode returns `S[mid]` rather than maintaining `[low, high]` and returning
  `S[low]`.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

open Finset

/-! ### Guarded fixed-facility k-center optima -/

section GuardedCenterOptima

/-- Guarded optimal value of Algorithm 3's fixed-facility $k$-center problem (`⊤` if
infeasible). -/
noncomputable def fixedFacCenterOpt {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (c : I → J → ℝ) (d C : ℕ) (F : Finset J) : WithTop ℝ :=
  guardedObjectiveVal (fun p : (I → J → ℝ) × (I → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2)
    (isFixedFacMedianIPFeasible_set_finite d C F) (fun p ↦ centerCost c p.1)

/-- Guarded optimal value of non-colocated fixed-facility $k$-center (`I = J`, `∀ j ∈ F,
z j = 0`). -/
noncomputable def fixedFacCenterOptNonColoc {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) : WithTop ℝ :=
  guardedObjectiveVal
    (fun p : (J → J → ℝ) × (J → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2 ∧ ∀ j ∈ F, p.2 j = 0)
    ((isFixedFacMedianIPFeasible_set_finite (I := J) (J := J) d C F).subset fun _ hp ↦ hp.1)
    (fun p ↦ centerCost c p.1)

private lemma exists_pos_entry_of_isFixedFacMedianIPFeasible {I J : Type*} [Fintype I] [Fintype J]
    {d C : ℕ} {F : Finset J} {x : I → J → ℝ} {z : I → ℝ}
    (hd1 : 1 ≤ d) (hIP : IsFixedFacMedianIPFeasible d C F x z) :
    ∃ i : I, ∃ j : J, x i j = 1 := by
  by_contra hnone; push Not at hnone
  have hzero : ∀ i j, x i j = 0 := fun i j ↦
    ((isFixedFacMedianIPFeasible_iff.mp hIP).2.1 i j).eq_zero_of_ne_one (hnone i j)
  have hsum := (isFixedFacMedianLPFeasible_iff.mp hIP.1).2.2.2.2.2
  have hrow := (isFixedFacMedianLPFeasible_iff.mp hIP.1).2.2.1
  have h0d : (0 : ℝ) = (d : ℝ) := by
    calc (0 : ℝ) = ∑ i : I, ∑ j : J, x i j := by simp [hzero]
      _ = ∑ i : I, z i := by simp only [hrow]
      _ = (d : ℝ) := hsum
  have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  linarith

private lemma centerCost_le_iff_cutoff_of_binary {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {d C : ℕ} {F : Finset J} {x : I → J → ℝ} {z : I → ℝ}
    (hd1 : 1 ≤ d) (hIP : IsFixedFacMedianIPFeasible d C F x z) (δ : ℝ) :
    centerCost c x ≤ δ ↔ ∀ i j, δ < c i j → x i j = 0 := by
  refine ⟨fun hle i j hlt ↦ ?_, fun hcut ↦ ?_⟩
  · have hmul : c i j * x i j ≤ δ := (le_centerCost c x i j).trans hle
    rcases (isFixedFacMedianIPFeasible_iff.mp hIP).2.1 i j with hx0 | hx1
    · exact hx0
    · rw [hx1, mul_one] at hmul; linarith
  · obtain ⟨i₀, j₀, hx₀⟩ := exists_pos_entry_of_isFixedFacMedianIPFeasible hd1 hIP
    have hc₀ : c i₀ j₀ ≤ δ := by
      by_contra hlt; have := hcut i₀ j₀ (lt_of_not_ge hlt); linarith
    have hδ : 0 ≤ δ := (hc i₀ j₀).trans hc₀
    rw [centerCost_le_iff, satisfiesCenterEpigraph_iff]
    intro i j
    rcases (isFixedFacMedianIPFeasible_iff.mp hIP).2.1 i j with hx0 | hx1
    · rw [hx0, mul_zero]; exact hδ
    · rw [hx1, mul_one]; by_contra hlt; have := hcut i j (lt_of_not_ge hlt); linarith

private lemma isFixedFacCenterIPFeasible_iff_medianIP_le {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {d C : ℕ} (hd1 : 1 ≤ d) {F : Finset J} {δ : ℝ} {x : I → J → ℝ} {z : I → ℝ} :
    IsFixedFacCenterIPFeasible c d C F δ x z ↔
      IsFixedFacMedianIPFeasible d C F x z ∧ centerCost c x ≤ δ := by
  rw [isFixedFacCenterIPFeasible_iff, isFixedFacCenterLPFeasible_iff,
    isFixedFacMedianIPFeasible_iff]
  exact ⟨fun ⟨⟨hLP, hcut⟩, hxB, hzB⟩ ↦
      ⟨⟨hLP, hxB, hzB⟩, (centerCost_le_iff_cutoff_of_binary hc hd1 ⟨hLP, hxB, hzB⟩ δ).mpr hcut⟩,
    fun ⟨hIP, hle⟩ ↦ ⟨⟨hIP.1, (centerCost_le_iff_cutoff_of_binary hc hd1 hIP δ).mp hle⟩, hIP.2⟩⟩

private lemma centerCost_eq_entry_of_isFixedFacMedianIPFeasible {I J : Type*} [Fintype I]
    [Fintype J] [Nonempty I] [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {d C : ℕ} {F : Finset J} {x : I → J → ℝ} {z : I → ℝ}
    (hd1 : 1 ≤ d) (hIP : IsFixedFacMedianIPFeasible d C F x z) :
    ∃ i : I, ∃ j : J, x i j = 1 ∧ c i j = centerCost c x := by
  obtain ⟨⟨i₁, j₁⟩, -, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty :
    (Finset.univ : Finset (I × J)).Nonempty) (fun p : I × J ↦ c p.1 p.2 * x p.1 p.2)
  rw [← centerCost_apply] at hmax
  rcases (isFixedFacMedianIPFeasible_iff.mp hIP).2.1 i₁ j₁ with hx0 | hx1
  · rw [hx0, mul_zero] at hmax
    obtain ⟨i₀, j₀, hx₀⟩ := exists_pos_entry_of_isFixedFacMedianIPFeasible hd1 hIP
    have hle := le_centerCost c x i₀ j₀
    rw [hx₀, mul_one, hmax] at hle
    exact ⟨i₀, j₀, hx₀, le_antisymm (hmax ▸ hle) (hmax ▸ hc i₀ j₀)⟩
  · rw [hx1, mul_one] at hmax; exact ⟨i₁, j₁, hx1, hmax.symm⟩

/-- `fixedFacCenterOpt c d C F = ⊤` iff no binary fixed-facility IP solution exists. -/
theorem fixedFacCenterOpt_eq_top_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] (c : I → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacCenterOpt c d C F = ⊤ ↔
      ¬ ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianIPFeasible d C F x z := by
  simpa [fixedFacCenterOpt, Prod.exists] using guardedObjectiveVal_eq_top_iff
    (fun p : (I → J → ℝ) × (I → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2)
    (isFixedFacMedianIPFeasible_set_finite d C F) (fun p ↦ centerCost c p.1)

/-- `fixedFacCenterOpt c d C F ≠ ⊤` iff `d ≤ |I|` and `d ≤ C * |F|`. -/
theorem fixedFacCenterOpt_ne_top_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] (c : I → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacCenterOpt c d C F ≠ ⊤ ↔ d ≤ Fintype.card I ∧ d ≤ C * F.card := by
  rw [ne_eq, fixedFacCenterOpt_eq_top_iff, not_not, exists_isFixedFacMedianIPFeasible_iff]

/-- Exact threshold-LP and IP characterization of `fixedFacCenterOpt c d C F = (v : WithTop ℝ)`
when `1 ≤ d` and costs are nonnegative, via `alg3_threshold_lp_feasible_iff_ip`. -/
theorem fixedFacCenterOpt_eq_coe_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    (F : Finset J) (v : ℝ) :
    fixedFacCenterOpt c d C F = (v : WithTop ℝ) ↔
      (∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacCenterIPFeasible c d C F v x z) ∧
      ∀ δ : ℝ, (∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacCenterLPFeasible c d C F δ x z) →
        v ≤ δ := by
  have hG : fixedFacCenterOpt c d C F = (v : WithTop ℝ) ↔
      (∃ (x : I → J → ℝ) (z : I → ℝ),
        IsFixedFacMedianIPFeasible d C F x z ∧ centerCost c x = v) ∧
      ∀ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianIPFeasible d C F x z → v ≤ centerCost c x := by
    simpa [fixedFacCenterOpt, Prod.exists] using guardedObjectiveVal_eq_coe_iff
      (fun p : (I → J → ℝ) × (I → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2)
      (isFixedFacMedianIPFeasible_set_finite d C F) (fun p ↦ centerCost c p.1) v
  rw [hG]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x₀, z₀, hIP₀, hcost₀⟩, hmin⟩
    refine ⟨⟨x₀, z₀, (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP₀, hcost₀.le⟩⟩,
      fun δ hLP ↦ ?_⟩
    obtain ⟨x', z', hIP'⟩ := (alg3_threshold_lp_feasible_iff_ip c d C F δ).mp hLP
    obtain ⟨hMed', hle'⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hIP'
    exact (hmin x' z' hMed').trans hle'
  · rintro ⟨⟨x₀, z₀, hCIP₀⟩, hmin⟩
    obtain ⟨hIP₀, hle₀⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hCIP₀
    have hge₀ := hmin (centerCost c x₀) ⟨x₀, z₀,
      ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP₀, le_rfl⟩).1⟩
    exact ⟨⟨x₀, z₀, hIP₀, le_antisymm hle₀ hge₀⟩, fun x z hIP ↦ hmin (centerCost c x)
      ⟨x, z, ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP, le_rfl⟩).1⟩⟩

/-- Every continuous Algorithm 3 cutoff LP solution at `δ` bounds `fixedFacCenterOpt` above by
`δ` when `1 ≤ d` and costs are nonnegative. -/
theorem fixedFacCenterOpt_le_of_lpFeasible {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    {F : Finset J} {δ : ℝ} {x : I → J → ℝ} {z : I → ℝ}
    (hlp : IsFixedFacCenterLPFeasible c d C F δ x z) :
    fixedFacCenterOpt c d C F ≤ (δ : WithTop ℝ) := by
  obtain ⟨x', z', hCIP'⟩ := (alg3_threshold_lp_feasible_iff_ip c d C F δ).mp ⟨x, z, hlp⟩
  obtain ⟨hIP', _⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hCIP'
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp <| (fixedFacCenterOpt_ne_top_iff c d C F).mpr
    ((exists_isFixedFacMedianIPFeasible_iff d C F).mp ⟨x', z', hIP'⟩)
  rw [← hv, WithTop.coe_le_coe]
  exact ((fixedFacCenterOpt_eq_coe_iff hc hd1 F v).mp hv.symm).2 δ ⟨x, z, hlp⟩

/-- Whenever `d ≤ |I|` and `d ≤ C * |F|`, a binary IP solution attains `fixedFacCenterOpt`. -/
theorem fixedFacCenterOpt_exists_attaining {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] (c : I → J → ℝ) {d C : ℕ} {F : Finset J}
    (hd : d ≤ Fintype.card I) (hCap : d ≤ C * F.card) :
    ∃ (x_star : I → J → ℝ) (z_star : I → ℝ), IsFixedFacMedianIPFeasible d C F x_star z_star ∧
      fixedFacCenterOpt c d C F = (centerCost c x_star : WithTop ℝ) := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp <|
    (fixedFacCenterOpt_ne_top_iff c d C F).mpr ⟨hd, hCap⟩
  have hG := (guardedObjectiveVal_eq_coe_iff
    (fun p : (I → J → ℝ) × (I → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2)
    (isFixedFacMedianIPFeasible_set_finite d C F) (fun p ↦ centerCost c p.1) v).mp hv.symm
  obtain ⟨⟨x, z⟩, hIP, hcost⟩ := hG.1
  exact ⟨x, z, hIP, by rw [← hv, hcost]⟩

/-- Every finite optimal value of `fixedFacCenterOpt` (with `1 ≤ d` and `0 ≤ c`) equals some
cost entry `c i j`. -/
theorem fixedFacCenterOpt_mem_costValues {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    {F : Finset J} {v : ℝ} (hopt : fixedFacCenterOpt c d C F = (v : WithTop ℝ)) :
    ∃ i : I, ∃ j : J, c i j = v := by
  obtain ⟨x, z, hCIP⟩ := ((fixedFacCenterOpt_eq_coe_iff hc hd1 F v).mp hopt).1
  obtain ⟨hIP, hle⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hCIP
  have hge := ((fixedFacCenterOpt_eq_coe_iff hc hd1 F v).mp hopt).2 (centerCost c x)
    ⟨x, z, ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP, le_rfl⟩).1⟩
  obtain ⟨i, j, -, hceq⟩ := centerCost_eq_entry_of_isFixedFacMedianIPFeasible hc hd1 hIP
  exact ⟨i, j, hceq.trans (le_antisymm hle hge)⟩

/-- `fixedFacCenterOptNonColoc c d C F = ⊤` iff no non-colocated binary IP solution exists. -/
theorem fixedFacCenterOptNonColoc_eq_top_iff {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacCenterOptNonColoc c d C F = ⊤ ↔
      ¬ ∃ (x : J → J → ℝ) (z : J → ℝ), IsFixedFacMedianIPFeasible d C F x z ∧ ∀ j ∈ F, z j = 0 := by
  simpa [fixedFacCenterOptNonColoc, Prod.exists] using guardedObjectiveVal_eq_top_iff
    (fun p : (J → J → ℝ) × (J → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2 ∧ ∀ j ∈ F, p.2 j = 0)
    ((isFixedFacMedianIPFeasible_set_finite (I := J) (J := J) d C F).subset fun _ hp ↦ hp.1)
    (fun p ↦ centerCost c p.1)

/-- `fixedFacCenterOptNonColoc c d C F ≠ ⊤` iff `d ≤ |univ \ F|` and `d ≤ C * |F|`. -/
theorem fixedFacCenterOptNonColoc_ne_top_iff {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacCenterOptNonColoc c d C F ≠ ⊤ ↔ d + F.card ≤ Fintype.card J ∧ d ≤ C * F.card := by
  rw [ne_eq, fixedFacCenterOptNonColoc_eq_top_iff, not_not,
    ← exists_isFixedFacMedianLPFeasible_nonColocated_iff_card]
  exact ⟨fun ⟨x, z, hIP, hnc⟩ ↦ ⟨x, z, hIP.1, hnc⟩, fun hne ↦
    let ⟨x, z, hIP, hnc, _⟩ := alg2_nonColocated_lp_exact_eq_ip (fun _ _ ↦ (0 : ℝ)) hne
    ⟨x, z, hIP, hnc⟩⟩

/-- Exact threshold-LP and IP characterization of `fixedFacCenterOptNonColoc c d C F = (v :
WithTop ℝ)` when `1 ≤ d` and `0 ≤ c`, via `alg3_nonColocated_threshold_lp_feasible_iff_ip`. -/
theorem fixedFacCenterOptNonColoc_eq_coe_iff {J : Type*} [Fintype J] [Nonempty J]
    {c : J → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    (F : Finset J) (v : ℝ) :
    fixedFacCenterOptNonColoc c d C F = (v : WithTop ℝ) ↔
      (∃ (x : J → J → ℝ) (z : J → ℝ),
        IsFixedFacCenterIPFeasible c d C F v x z ∧ ∀ j ∈ F, z j = 0) ∧
      ∀ δ : ℝ, (∃ (x : J → J → ℝ) (z : J → ℝ),
        IsFixedFacCenterLPFeasible c d C F δ x z ∧ ∀ j ∈ F, z j = 0) → v ≤ δ := by
  have hG : fixedFacCenterOptNonColoc c d C F = (v : WithTop ℝ) ↔
      (∃ (x : J → J → ℝ) (z : J → ℝ),
        IsFixedFacMedianIPFeasible d C F x z ∧ (∀ j ∈ F, z j = 0) ∧ centerCost c x = v) ∧
      ∀ (x : J → J → ℝ) (z : J → ℝ),
        IsFixedFacMedianIPFeasible d C F x z → (∀ j ∈ F, z j = 0) → v ≤ centerCost c x := by
    simpa [fixedFacCenterOptNonColoc, Prod.exists, and_assoc] using guardedObjectiveVal_eq_coe_iff
      (fun p : (J → J → ℝ) × (J → ℝ) ↦
        IsFixedFacMedianIPFeasible d C F p.1 p.2 ∧ ∀ j ∈ F, p.2 j = 0)
      ((isFixedFacMedianIPFeasible_set_finite (I := J) (J := J) d C F).subset fun _ hp ↦ hp.1)
      (fun p ↦ centerCost c p.1) v
  rw [hG]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x₀, z₀, hIP₀, hnc₀, hcost₀⟩, hmin⟩
    refine ⟨⟨x₀, z₀, (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP₀, hcost₀.le⟩,
      hnc₀⟩, fun δ hLP ↦ ?_⟩
    obtain ⟨x', z', hIP', hnc'⟩ :=
      (alg3_nonColocated_threshold_lp_feasible_iff_ip c d C F δ).mp hLP
    obtain ⟨hMed', hle'⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hIP'
    exact (hmin x' z' hMed' hnc').trans hle'
  · rintro ⟨⟨x₀, z₀, hCIP₀, hnc₀⟩, hmin⟩
    obtain ⟨hIP₀, hle₀⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hCIP₀
    have hge₀ := hmin (centerCost c x₀) ⟨x₀, z₀,
      ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP₀, le_rfl⟩).1, hnc₀⟩
    exact ⟨⟨x₀, z₀, hIP₀, hnc₀, le_antisymm hle₀ hge₀⟩, fun x z hIP hnc ↦ hmin (centerCost c x)
      ⟨x, z, ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP, le_rfl⟩).1, hnc⟩⟩

/-- Every non-colocated Algorithm 3 cutoff LP solution at `δ` bounds `fixedFacCenterOptNonColoc`
above by `δ` when `1 ≤ d` and `0 ≤ c`. -/
theorem fixedFacCenterOptNonColoc_le_of_lpFeasible {J : Type*} [Fintype J] [Nonempty J]
    {c : J → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    {F : Finset J} {δ : ℝ} {x : J → J → ℝ} {z : J → ℝ}
    (hlp : IsFixedFacCenterLPFeasible c d C F δ x z) (hnc : ∀ j ∈ F, z j = 0) :
    fixedFacCenterOptNonColoc c d C F ≤ (δ : WithTop ℝ) := by
  obtain ⟨x', z', hCIP', hnc'⟩ :=
    (alg3_nonColocated_threshold_lp_feasible_iff_ip c d C F δ).mp ⟨x, z, hlp, hnc⟩
  obtain ⟨hIP', _⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hCIP'
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp <|
    (fixedFacCenterOptNonColoc_ne_top_iff c d C F).mpr
      ((exists_isFixedFacMedianLPFeasible_nonColocated_iff_card d C F).mp ⟨x', z', hIP'.1, hnc'⟩)
  rw [← hv, WithTop.coe_le_coe]
  exact ((fixedFacCenterOptNonColoc_eq_coe_iff hc hd1 F v).mp hv.symm).2 δ ⟨x, z, hlp, hnc⟩

/-- Whenever `d + |F| ≤ |J|` and `d ≤ C * |F|`, a non-colocated binary IP solution attains
`fixedFacCenterOptNonColoc`. -/
theorem fixedFacCenterOptNonColoc_exists_attaining {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) {d C : ℕ} {F : Finset J}
    (hdk : d + F.card ≤ Fintype.card J) (hCap : d ≤ C * F.card) :
    ∃ (x_star : J → J → ℝ) (z_star : J → ℝ),
      IsFixedFacMedianIPFeasible d C F x_star z_star ∧ (∀ j ∈ F, z_star j = 0) ∧
      fixedFacCenterOptNonColoc c d C F = (centerCost c x_star : WithTop ℝ) := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp <|
    (fixedFacCenterOptNonColoc_ne_top_iff c d C F).mpr ⟨hdk, hCap⟩
  have hG := (guardedObjectiveVal_eq_coe_iff
    (fun p : (J → J → ℝ) × (J → ℝ) ↦
      IsFixedFacMedianIPFeasible d C F p.1 p.2 ∧ ∀ j ∈ F, p.2 j = 0)
    ((isFixedFacMedianIPFeasible_set_finite (I := J) (J := J) d C F).subset fun _ hp ↦ hp.1)
    (fun p ↦ centerCost c p.1) v).mp hv.symm
  obtain ⟨⟨x, z⟩, ⟨hIP, hnc⟩, hcost⟩ := hG.1
  exact ⟨x, z, hIP, hnc, by rw [← hv, hcost]⟩

/-- Every finite optimal value of `fixedFacCenterOptNonColoc` (with `1 ≤ d` and `0 ≤ c`) equals
some cost entry `c i j`. -/
theorem fixedFacCenterOptNonColoc_mem_costValues {J : Type*} [Fintype J] [Nonempty J]
    {c : J → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    {F : Finset J} {v : ℝ} (hopt : fixedFacCenterOptNonColoc c d C F = (v : WithTop ℝ)) :
    ∃ i : J, ∃ j : J, c i j = v := by
  obtain ⟨x, z, hCIP, hnc⟩ := ((fixedFacCenterOptNonColoc_eq_coe_iff hc hd1 F v).mp hopt).1
  obtain ⟨hIP, hle⟩ := (isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mp hCIP
  have hge := ((fixedFacCenterOptNonColoc_eq_coe_iff hc hd1 F v).mp hopt).2 (centerCost c x)
    ⟨x, z, ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr ⟨hIP, le_rfl⟩).1, hnc⟩
  obtain ⟨i, j, -, hceq⟩ := centerCost_eq_entry_of_isFixedFacMedianIPFeasible hc hd1 hIP
  exact ⟨i, j, hceq.trans (le_antisymm hle hge)⟩

end GuardedCenterOptima

/-! ### Repaired Algorithm 3: sorted cost list and binary search -/

section RepairedAlgorithm3

/-- Cost values `{c i j | i ∈ I, j ∈ J}` sorted in nondecreasing order. -/
noncomputable def sortedCosts {I J : Type*} [Fintype I] [Fintype J] (c : I → J → ℝ) : List ℝ :=
  ((Finset.univ : Finset (I × J)).toList.map (fun p ↦ c p.1 p.2)).mergeSort
    (fun a b ↦ @decide (a ≤ b) (Classical.propDecidable _))

theorem sortedCosts_sorted {I J : Type*} [Fintype I] [Fintype J] (c : I → J → ℝ) :
    (sortedCosts c).Pairwise (· ≤ ·) := by
  classical
  have h : (sortedCosts c).Pairwise
      (fun a b ↦ @decide (a ≤ b) (Classical.propDecidable _) = true) :=
    List.pairwise_mergeSort
      (fun a b c' ha hb ↦ by simp only [decide_eq_true_eq] at ha hb ⊢; exact le_trans ha hb)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) _
  exact h.imp fun {a b} hab ↦ by simpa only [decide_eq_true_eq] using hab

theorem mem_sortedCosts_iff {I J : Type*} [Fintype I] [Fintype J] (c : I → J → ℝ) {v : ℝ} :
    v ∈ sortedCosts c ↔ ∃ i : I, ∃ j : J, c i j = v := by
  rw [sortedCosts, (List.mergeSort_perm _ _).mem_iff, List.mem_map]; simp [Finset.mem_toList]

theorem sortedCosts_length {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (c : I → J → ℝ) :
    (sortedCosts c).length = Fintype.card I * Fintype.card J ∧ 0 < (sortedCosts c).length := by
  have hlen : (sortedCosts c).length = Fintype.card I * Fintype.card J := by
    rw [sortedCosts, (List.mergeSort_perm _ _).length_eq, List.length_map,
      Finset.length_toList, Finset.card_univ, Fintype.card_prod]
  exact ⟨hlen, hlen ▸ Nat.mul_pos Fintype.card_pos Fintype.card_pos⟩

/-- Invariant-preserving binary search on `[low, high]`: maintains `low ≤ idx ≤ high` such that
`P (S[high]!)` holds, returning the first index in `[low, high]` satisfying `P`. -/
def centerBinarySearch (S : List ℝ) (P : ℝ → Prop) [DecidablePred P] (low high : ℕ) : ℝ :=
  if h : low < high then
    let mid := (low + high) / 2
    if P (S[mid]!) then centerBinarySearch S P low mid
    else centerBinarySearch S P (mid + 1) high
  else S[low]!
termination_by high - low
decreasing_by all_goals omega

/-- Number of recursive evaluations taken by `centerBinarySearch S P low high`. -/
def centerBinarySearchSteps (S : List ℝ) (P : ℝ → Prop) [DecidablePred P] (low high : ℕ) : ℕ :=
  if h : low < high then
    let mid := (low + high) / 2
    1 + if P (S[mid]!) then centerBinarySearchSteps S P low mid
        else centerBinarySearchSteps S P (mid + 1) high
  else 0
termination_by high - low
decreasing_by all_goals omega

private lemma pairwise_getElem_le {S : List ℝ} (hsort : S.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < S.length) (hj : j < S.length) (hij : i ≤ j) : S[i] ≤ S[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt

/-- Correctness of `centerBinarySearch`: on any sorted list `S` and monotone predicate `P` with
`P (S[high]!)`, returns `S[idx]` minimizing `S` over `[low, high]` satisfying `P`. -/
theorem centerBinarySearch_spec (S : List ℝ) (P : ℝ → Prop) [DecidablePred P]
    (hsort : S.Pairwise (· ≤ ·)) (hmono : ∀ ⦃a b : ℝ⦄, a ≤ b → P a → P b)
    {low high : ℕ} (hle : low ≤ high) (hlen : high < S.length) (hhigh : P (S[high]!)) :
    ∃ (idx : ℕ) (hidx : idx < S.length), low ≤ idx ∧ idx ≤ high ∧
      centerBinarySearch S P low high = S[idx] ∧ P (S[idx]) ∧
      ∀ (r : ℕ) (hr : r < S.length), low ≤ r → r ≤ high → P (S[r]) → S[idx] ≤ S[r] := by
  induction hn : high - low using Nat.strong_induction_on generalizing low high with
  | ind n ih =>
    by_cases hlt : low < high
    · let mid := (low + high) / 2
      have hmid_lo : low ≤ mid := by omega
      have hmid_hi : mid < high := by omega
      have hmid_len : mid < S.length := lt_trans hmid_hi hlen
      rw [centerBinarySearch, dite_eq_left hlt]; dsimp only
      split_ifs with hPm
      · have hPm' : P (S[mid]) := by
          change P (S[(low + high) / 2])
          rwa [← getElem!_pos S ((low + high) / 2) hmid_len]
        obtain ⟨idx, hidx, hlo, hhi, hval, hP, hmin⟩ :=
          ih (mid - low) (by omega) hmid_lo hmid_len hPm rfl
        refine ⟨idx, hidx, hlo, le_trans hhi hmid_hi.le, hval, hP, fun r hr hrl hrh hPr ↦ ?_⟩
        by_cases hrm : r ≤ mid
        · exact hmin r hr hrl hrm hPr
        · exact (hmin mid hmid_len hmid_lo le_rfl hPm').trans
            (pairwise_getElem_le hsort hmid_len hr (by omega))
      · obtain ⟨idx, hidx, hlo, hhi, hval, hP, hmin⟩ :=
          ih (high - (mid + 1)) (by omega) (by omega) hlen hhigh rfl
        refine ⟨idx, hidx, by omega, hhi, hval, hP, fun r hr hrl hrh hPr ↦ ?_⟩
        by_cases hrm : mid + 1 ≤ r
        · exact hmin r hr hrm hrh hPr
        · have hle_rm := pairwise_getElem_le hsort hr hmid_len (by omega)
          have hPm' : P (S[mid]!) := by
            simpa [getElem!_pos S mid hmid_len] using hmono hle_rm hPr
          exact absurd hPm' hPm
    · have heq : low = high := by omega
      subst heq
      rw [centerBinarySearch, dite_eq_right (lt_irrefl _)]
      have hPl : P (S[low]) := by simpa [getElem!_pos S low hlen] using hhigh
      refine ⟨low, hlen, le_rfl, le_rfl, getElem!_pos S low hlen, hPl, fun r _ hrl hrh _ ↦ ?_⟩
      have : r = low := by omega
      subst this; exact le_rfl

/-- `centerBinarySearch` terminates in at most `Nat.clog 2 (high - low + 1)` recursive calls. -/
theorem centerBinarySearch_steps_le (S : List ℝ) (P : ℝ → Prop) [DecidablePred P]
    (low high : ℕ) : centerBinarySearchSteps S P low high ≤ Nat.clog 2 (high - low + 1) := by
  induction hn : high - low using Nat.strong_induction_on generalizing low high with
  | ind n ih =>
    by_cases hlt : low < high
    · rw [centerBinarySearchSteps, dite_eq_left hlt]; dsimp only
      rw [Nat.clog_of_two_le (by omega) (by omega)]
      split_ifs
      · have ih1 := ih ((low + high) / 2 - low) (by omega) low ((low + high) / 2) rfl
        have hsz : (low + high) / 2 - low + 1 = (n + 1 + 2 - 1) / 2 := by omega
        rw [hsz] at ih1
        omega
      · have ih2 := ih (high - ((low + high) / 2 + 1)) (by omega)
          ((low + high) / 2 + 1) high rfl
        have hmono : Nat.clog 2 (high - ((low + high) / 2 + 1) + 1) ≤
            Nat.clog 2 ((n + 1 + 2 - 1) / 2) := Nat.clog_mono_right 2 (by omega)
        omega
    · rw [centerBinarySearchSteps, dite_eq_right hlt]; exact Nat.zero_le _

private lemma cost_le_last_sortedCosts {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] {c : I → J → ℝ} {v : ℝ} (hv : ∃ i j, c i j = v) :
    v ≤ (sortedCosts c)[(sortedCosts c).length - 1]! := by
  have hlen : (sortedCosts c).length - 1 < (sortedCosts c).length :=
    Nat.sub_lt (sortedCosts_length c).2 Nat.one_pos
  obtain ⟨r, hr_len, hr_eq⟩ := List.mem_iff_getElem.mp ((mem_sortedCosts_iff c).mpr hv)
  rw [getElem!_pos (sortedCosts c) ((sortedCosts c).length - 1) hlen, ← hr_eq]
  exact pairwise_getElem_le (sortedCosts_sorted c) hr_len hlen (by omega)

/-- Repaired Algorithm 3 matches `fixedFacCenterOpt` whenever `1 ≤ d`, `0 ≤ c`, and `[0, high]`
contains a feasible incumbent (`P ((sortedCosts c)[high]!)`). -/
theorem alg3_repaired_eq_fixedFacCenterOpt {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    (F : Finset J) (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ δ, P δ ↔ ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacCenterLPFeasible c d C F δ x z)
    {high : ℕ} (hlen : high < (sortedCosts c).length)
    (hhigh : P ((sortedCosts c)[high]!))
    (hopt_bound : ∀ v : ℝ, fixedFacCenterOpt c d C F = (v : WithTop ℝ) →
      ∃ r ≤ high, ∃ hr : r < (sortedCosts c).length, (sortedCosts c)[r] = v) :
    (centerBinarySearch (sortedCosts c) P 0 high : WithTop ℝ) = fixedFacCenterOpt c d C F := by
  have hmono : ∀ ⦃a b : ℝ⦄, a ≤ b → P a → P b := fun a b hab ha ↦ by
    obtain ⟨x, z, hLP, hcut⟩ := (hP a).mp ha
    exact (hP b).mpr ⟨x, z, hLP, fun i j hlt ↦ hcut i j (lt_of_le_of_lt hab hlt)⟩
  obtain ⟨idx, hidx, -, -, hval, hPidx, hmin⟩ := centerBinarySearch_spec (sortedCosts c) P
    (sortedCosts_sorted c) hmono (Nat.zero_le _) hlen hhigh
  have hle : fixedFacCenterOpt c d C F ≤ ((sortedCosts c)[idx] : WithTop ℝ) := by
    obtain ⟨x, z, hLP⟩ := (hP _).mp hPidx
    exact fixedFacCenterOpt_le_of_lpFeasible hc hd1 hLP
  have hne : fixedFacCenterOpt c d C F ≠ ⊤ := by
    intro htop; rw [htop, top_le_iff] at hle; exact WithTop.coe_ne_top hle
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨r, hr_hi, hr_len, hr_eq⟩ := hopt_bound v hv.symm
  obtain ⟨x', z', hCIP'⟩ := ((fixedFacCenterOpt_eq_coe_iff hc hd1 F v).mp hv.symm).1
  have hPr : P ((sortedCosts c)[r]) := (hP _).mpr ⟨x', z', hr_eq.symm ▸ hCIP'.1⟩
  have hge : (sortedCosts c)[idx] ≤ v := hr_eq ▸ hmin r hr_len (Nat.zero_le _) hr_hi hPr
  rw [hval, ← hv, WithTop.coe_eq_coe]
  exact le_antisymm hge (WithTop.coe_le_coe.mp (hv ▸ hle))

/-- Repaired Algorithm 3 over `[0, |I|*|J|-1]` recovers `fixedFacCenterOpt`. -/
theorem alg3_repaired_full_eq_fixedFacCenterOpt {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] {c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    (F : Finset J) (hd : d ≤ Fintype.card I) (hCap : d ≤ C * F.card)
    (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ δ, P δ ↔ ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacCenterLPFeasible c d C F δ x z) :
    (centerBinarySearch (sortedCosts c) P 0 ((sortedCosts c).length - 1) : WithTop ℝ) =
      fixedFacCenterOpt c d C F := by
  have hlen : (sortedCosts c).length - 1 < (sortedCosts c).length :=
    Nat.sub_lt (sortedCosts_length c).2 Nat.one_pos
  obtain ⟨x₀, z₀, hIP₀, hopt₀⟩ := fixedFacCenterOpt_exists_attaining c hd hCap
  have hle_last := cost_le_last_sortedCosts (fixedFacCenterOpt_mem_costValues hc hd1 hopt₀)
  have hcost_eq : centerCost c x₀ ≤ (sortedCosts c)[(sortedCosts c).length - 1]! := by
    have : (centerCost c x₀ : WithTop ℝ) ≤
        ((sortedCosts c)[(sortedCosts c).length - 1]! : WithTop ℝ) :=
      hopt₀ ▸ WithTop.coe_le_coe.mpr hle_last
    exact WithTop.coe_le_coe.mp this
  have hhigh : P ((sortedCosts c)[(sortedCosts c).length - 1]!) :=
    (hP _).mpr ⟨x₀, z₀, ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr
      ⟨hIP₀, hcost_eq⟩).1⟩
  refine alg3_repaired_eq_fixedFacCenterOpt hc hd1 F P hP hlen hhigh fun v hv ↦ ?_
  obtain ⟨r, hr_len, hr_eq⟩ := List.mem_iff_getElem.mp
    ((mem_sortedCosts_iff c).mpr (fixedFacCenterOpt_mem_costValues hc hd1 hv))
  exact ⟨r, by omega, hr_len, hr_eq⟩

/-- Non-colocated repaired Algorithm 3 matches `fixedFacCenterOptNonColoc`. -/
theorem alg3_nonColocated_repaired_eq_fixedFacCenterOptNonColoc {J : Type*} [Fintype J]
    [Nonempty J] {c : J → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) {d C : ℕ} (hd1 : 1 ≤ d)
    (F : Finset J) (hdk : d + F.card ≤ Fintype.card J) (hCap : d ≤ C * F.card)
    (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ δ, P δ ↔ ∃ (x : J → J → ℝ) (z : J → ℝ),
      IsFixedFacCenterLPFeasible c d C F δ x z ∧ ∀ j ∈ F, z j = 0) :
    (centerBinarySearch (sortedCosts c) P 0 ((sortedCosts c).length - 1) : WithTop ℝ) =
      fixedFacCenterOptNonColoc c d C F := by
  have hlen : (sortedCosts c).length - 1 < (sortedCosts c).length :=
    Nat.sub_lt (sortedCosts_length c).2 Nat.one_pos
  have hmono : ∀ ⦃a b : ℝ⦄, a ≤ b → P a → P b := fun a b hab ha ↦ by
    obtain ⟨x, z, ⟨hLP, hcut⟩, hnc⟩ := (hP a).mp ha
    exact (hP b).mpr ⟨x, z, ⟨hLP, fun i j hlt ↦ hcut i j (lt_of_le_of_lt hab hlt)⟩, hnc⟩
  obtain ⟨x₀, z₀, hIP₀, hnc₀, hopt₀⟩ := fixedFacCenterOptNonColoc_exists_attaining c hdk hCap
  have hle_last := cost_le_last_sortedCosts (fixedFacCenterOptNonColoc_mem_costValues hc hd1 hopt₀)
  have hcost_eq : centerCost c x₀ ≤ (sortedCosts c)[(sortedCosts c).length - 1]! :=
    WithTop.coe_le_coe.mp (hopt₀ ▸ WithTop.coe_le_coe.mpr hle_last)
  have hhigh : P ((sortedCosts c)[(sortedCosts c).length - 1]!) :=
    (hP _).mpr ⟨x₀, z₀, ((isFixedFacCenterIPFeasible_iff_medianIP_le hc hd1).mpr
      ⟨hIP₀, hcost_eq⟩).1, hnc₀⟩
  obtain ⟨idx, hidx, -, -, hval, hPidx, hmin⟩ := centerBinarySearch_spec (sortedCosts c) P
    (sortedCosts_sorted c) hmono (Nat.zero_le _) hlen hhigh
  obtain ⟨x₁, z₁, hLP₁, hnc₁⟩ := (hP _).mp hPidx
  have hle := fixedFacCenterOptNonColoc_le_of_lpFeasible hc hd1 hLP₁ hnc₁
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp <|
    (fixedFacCenterOptNonColoc_ne_top_iff c d C F).mpr ⟨hdk, hCap⟩
  obtain ⟨r, hr_len, hr_eq⟩ := List.mem_iff_getElem.mp
    ((mem_sortedCosts_iff c).mpr (fixedFacCenterOptNonColoc_mem_costValues hc hd1 hv.symm))
  obtain ⟨x', z', hCIP', hnc'⟩ :=
    ((fixedFacCenterOptNonColoc_eq_coe_iff hc hd1 F v).mp hv.symm).1
  have hPr : P ((sortedCosts c)[r]) := (hP _).mpr ⟨x', z', hr_eq.symm ▸ hCIP'.1, hnc'⟩
  have hge : (sortedCosts c)[idx] ≤ v := hr_eq ▸ hmin r hr_len (Nat.zero_le _) (by omega) hPr
  rw [hval, ← hv, WithTop.coe_eq_coe]
  exact le_antisymm hge (WithTop.coe_le_coe.mp (hv ▸ hle))

end RepairedAlgorithm3

/-! ### Compiled-source counterexamples for literal Algorithm 3 -/

section LiteralAlgorithm3Witnesses

/-- One literal iteration of Algorithm 3 (`main.tex` lines 303–327) with `mid` frozen at line
302: updates `high := mid` if `P (S[mid]!)` and `low := mid + 1` otherwise, leaving `mid`
unchanged. -/
def alg3LiteralStep (S : List ℝ) (P : ℝ → Prop) [DecidablePred P]
    (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (low, high, mid) := st
  if P (S[mid]!) then (low, mid, mid) else (mid + 1, high, mid)

/-- Literal Algorithm 3 variant where `mid` is recomputed inside `while low < high - 1`, still
keeping the `low < high - 1` termination guard and returning `S[mid]!`. -/
def alg3MidUpdatedWhileLtSubOne (S : List ℝ) (P : ℝ → Prop) [DecidablePred P]
    (low high mid : ℕ) : ℝ :=
  if h : low < high - 1 then
    let mid' := (low + high) / 2
    if P (S[mid']!) then alg3MidUpdatedWhileLtSubOne S P low mid' mid'
    else alg3MidUpdatedWhileLtSubOne S P (mid' + 1) high mid'
  else S[mid]!
termination_by high - low
decreasing_by all_goals omega

private lemma fin1_centerLP_singleton_feas {n : ℕ} (c : Fin 1 → Fin n → ℝ) (j₀ : Fin n)
    (δ : ℝ) (hc : c 0 j₀ ≤ δ) :
    IsFixedFacCenterIPFeasible c 1 1 {j₀} δ
      (fun _ j ↦ if j = j₀ then 1 else 0) (fun _ ↦ 1) := by
  rw [isFixedFacCenterIPFeasible_iff, isFixedFacCenterLPFeasible_iff,
    isFixedFacMedianLPFeasible_iff, Optimization.isUnitIntervalVec_iff,
    Optimization.isBinaryVec_iff]
  refine ⟨⟨⟨fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by norm_num, fun i ↦ by
    fin_cases i; simp [Finset.sum_ite_eq'], fun j hj ↦ by
      have : j = j₀ := by simpa using hj
      subst this; simp, fun j hj ↦ by
      have : j ≠ j₀ := by simpa using hj
      simp [this], by simp⟩, fun i j hlt ↦ ?_⟩,
    fun _ _ ↦ Optimization.isBinary_ite _, fun _ ↦ Optimization.isBinary_one⟩
  fin_cases i
  by_cases hj : j = j₀
  · subst hj; dsimp at hlt; linarith
  · simp [hj]

private lemma fin1_centerLP_singleton_infeas {n : ℕ} (c : Fin 1 → Fin n → ℝ) (j₀ : Fin n)
    {δ : ℝ} (hδ : δ < c 0 j₀) :
    ¬ ∃ (x : Fin 1 → Fin n → ℝ) (z : Fin 1 → ℝ), IsFixedFacCenterLPFeasible c 1 1 {j₀} δ x z := by
  rintro ⟨x, z, hLP, hcut⟩
  have hrow := (isFixedFacMedianLPFeasible_iff.mp hLP).2.2.1 0
  have hzero := (isFixedFacMedianLPFeasible_iff.mp hLP).2.2.2.2.1
  have hzSum := (isFixedFacMedianLPFeasible_iff.mp hLP).2.2.2.2.2
  have hsum : ∑ j : Fin n, x 0 j = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j = j₀
    · subst hj; exact hcut 0 j hδ
    · have hs := hzero j (by simpa using hj); simpa using hs
  rw [Fin.sum_univ_one] at hzSum
  norm_num at hzSum
  linarith

/-- Counterexample (a) to literal Algorithm 3 (`main.tex` lines 302–328): with frozen `mid = 1`,
`c 0 = ![1, 2, 3, 4]`, `F = {2}`, `d = 1, C = 1`, and `obj = 4`, one iteration sets
`(low, high, mid) = (2, 3, 1)`, exits `while low < high - 1` (`¬ 2 < 2`), and returns `S[1] = 2`,
which is LP-infeasible whereas `fixedFacCenterOpt c 1 1 {2} = 3`. -/
theorem alg3Literal_frozen_mid_infeasible_witness :
    let c : Fin 1 → Fin 4 → ℝ := fun _ ↦ ![1, 2, 3, 4]
    let S : List ℝ := [1, 2, 3, 4]
    let P : ℝ → Prop := fun δ ↦
      ∃ (x : Fin 1 → Fin 4 → ℝ) (z : Fin 1 → ℝ), IsFixedFacCenterLPFeasible c 1 1 {2} δ x z
    let st₁ := @alg3LiteralStep S P (Classical.decPred P) (0, 3, (0 + 3) / 2)
    0 < 3 - 1 ∧ ¬ st₁.1 < st₁.2.1 - 1 ∧ S[st₁.2.2]! = 2 ∧
      ¬ P (S[st₁.2.2]!) ∧ fixedFacCenterOpt c 1 1 {2} = ((3 : ℝ) : WithTop ℝ) := by
  classical
  intro c S P st₁
  have hP2 : ¬ P 2 := fin1_centerLP_singleton_infeas c 2 (by norm_num [c])
  have hst : st₁ = (2, 3, 1) := by
    dsimp [st₁, alg3LiteralStep]; rw [ite_eq_right (by simpa [S] using hP2)]
  have hopt : fixedFacCenterOpt c 1 1 {2} = ((3 : ℝ) : WithTop ℝ) := by
    rw [fixedFacCenterOpt_eq_coe_iff (fun _ j ↦ by fin_cases j <;> norm_num [c]) (le_refl 1)]
    refine ⟨⟨_, _, fin1_centerLP_singleton_feas c 2 3 (by norm_num [c])⟩, fun δ hLP ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact fin1_centerLP_singleton_infeas c 2 (by simpa [c] using hlt) hLP
  refine ⟨by norm_num, ?_, ?_, ?_, hopt⟩ <;> simp [hst, S, hP2]

/-- Counterexample (b) to literal Algorithm 3 (`main.tex` lines 302–328): with frozen `mid = 2`,
`c 0 = ![1, 2, 3, 4, 5]`, `F = {0}`, `d = 1, C = 1`, and `obj = 5`, one iteration transitions from
`(0, 4, 2)` to `(0, 2, 2)`, which satisfies `0 < 2 - 1` and is an active fixed point of
`alg3LiteralStep`. -/
theorem alg3Literal_frozen_mid_nonterminating_witness :
    let c : Fin 1 → Fin 5 → ℝ := fun _ ↦ ![1, 2, 3, 4, 5]
    let S : List ℝ := [1, 2, 3, 4, 5]
    let P : ℝ → Prop := fun δ ↦
      ∃ (x : Fin 1 → Fin 5 → ℝ) (z : Fin 1 → ℝ), IsFixedFacCenterLPFeasible c 1 1 {0} δ x z
    let st₁ := @alg3LiteralStep S P (Classical.decPred P) (0, 4, (0 + 4) / 2)
    st₁ = (0, 2, 2) ∧ st₁.1 < st₁.2.1 - 1 ∧
      @alg3LiteralStep S P (Classical.decPred P) st₁ = st₁ := by
  classical
  intro c S P st₁
  have hP3 : P 3 := ⟨_, _, (fin1_centerLP_singleton_feas c 0 3 (by norm_num [c])).1⟩
  have hst : st₁ = (0, 2, 2) := by
    dsimp [st₁, alg3LiteralStep]; rw [ite_eq_left (by simpa [S] using hP3)]
  refine ⟨hst, by rw [hst]; norm_num, ?_⟩
  rw [hst]; dsimp [alg3LiteralStep]; rw [ite_eq_left (by simpa [S] using hP3)]

/-- Counterexample (c) to literal Algorithm 3 (`main.tex` lines 303–328): even if `mid` is
updated inside `while low < high - 1`, on `c 0 = ![1, 2, 3]`, `F = {0}`, `d = 1, C = 1`, `obj = 3`
(`low = 0, high = 2`), the loop exits at `(0, 1)` without checking `S[0] = 1`, returning `2 > 1 =
fixedFacCenterOpt c 1 1 {0}`. -/
theorem alg3Literal_while_lt_sub_one_suboptimal_witness :
    let c : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1, 2, 3]
    let S : List ℝ := [1, 2, 3]
    let P : ℝ → Prop := fun δ ↦
      ∃ (x : Fin 1 → Fin 3 → ℝ) (z : Fin 1 → ℝ), IsFixedFacCenterLPFeasible c 1 1 {0} δ x z
    @alg3MidUpdatedWhileLtSubOne S P (Classical.decPred P) 0 2 ((0 + 2) / 2) = 2 ∧
      fixedFacCenterOpt c 1 1 {0} = ((1 : ℝ) : WithTop ℝ) := by
  classical
  intro c S P
  have hP2 : P 2 := ⟨_, _, (fin1_centerLP_singleton_feas c 0 2 (by norm_num [c])).1⟩
  have hret : @alg3MidUpdatedWhileLtSubOne S P (Classical.decPred P) 0 2 ((0 + 2) / 2) = 2 := by
    rw [alg3MidUpdatedWhileLtSubOne, dite_eq_left (by norm_num)]; dsimp only
    rw [ite_eq_left (by simpa [S] using hP2)]
    rw [alg3MidUpdatedWhileLtSubOne, dite_eq_right (by norm_num)]; simp [S]
  have hopt : fixedFacCenterOpt c 1 1 {0} = ((1 : ℝ) : WithTop ℝ) := by
    rw [fixedFacCenterOpt_eq_coe_iff (fun _ j ↦ by fin_cases j <;> norm_num [c]) (le_refl 1)]
    refine ⟨⟨_, _, fin1_centerLP_singleton_feas c 0 1 (by norm_num [c])⟩, fun δ hLP ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact fin1_centerLP_singleton_infeas c 0 (by simpa [c] using hlt) hLP
  exact ⟨hret, hopt⟩

end LiteralAlgorithm3Witnesses

end Papers.arxiv_2211_12587
