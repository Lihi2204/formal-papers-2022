module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Río, Matthew England, "New
   heuristic to choose a cylindrical algebraic decomposition variable ordering motivated by
   complexity analysis", arXiv:2206.13480, https://arxiv.org/abs/2206.13480, DOI:
   https://doi.org/10.1007/978-3-031-14788-3_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13480.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation Metrics, Uniqueness Clustering, and Survival Curves (`arXiv:2206.13480`)

This module formalizes the mathematical properties of the evaluation methodology in Section 4 and
Section 5 of del Río and England (`arXiv:2206.13480`):

* **Uniqueness clustering** (`subsubsec:uniqueness`, `main.tex:233-237`): equivalence relation on
  benchmark problems sharing the same CAD cell-count profile across all `n!` variable orderings.
* **Markup metric** (`subsec:metrics`, `main.tex:249-280`): algebraic simplification, zero
  characterization, strict monotonicity in heuristic time, strict decrease in baseline size for
  fixed excess, distortion reduction relative to unshifted relative excess, uniform timeout
  boundedness under the `2 * limit` penalty convention, and the worked numerical examples from
  `main.tex:256, 258, 262`.
* **Survival plot curves** (`sec:analysis`, `main.tex:292`): monotonicity, exact increment
  formula, discrete convexity, and dominance under sorted completion times.

## Main results

* `Papers.arxiv_2206_13480.cellProfileSetoid`, `card_uniqueness_clusters_le`: benchmark
  uniqueness clustering via CAD cell-count profiles.
* `Papers.arxiv_2206_13480.markup_eq_zero_iff`, `markup_lt_rawMarkup`,
  `markup_strictMono_left`, `markup_strictAnti_base`, `markup_le_excess`, `markup_timeout_le`,
  `rawMarkup_timeout_unbounded`: analytical properties of Markup vs. raw relative excess.
* `Papers.arxiv_2206_13480.rawMarkup_example_problemA`, `rawMarkup_example_problemB`,
  `rawMarkup_example_fast`, `markup_example_fast`, `markup_example_fast_bounds`: worked examples.
* `Papers.arxiv_2206_13480.survivalCurve_mono`, `survivalCurve_convex`: properties of survival
  plots.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_13480

/-! ### Uniqueness Clustering (`subsubsec:uniqueness`, `main.tex:233-237`) -/

section Uniqueness

/-- The uniqueness equivalence relation on benchmark instances (`subsubsec:uniqueness`,
`main.tex:237`): two instances are equivalent iff their CAD cell counts agree for every variable
ordering `π : Equiv.Perm (Fin n)`. -/
def cellProfileSetoid {ι : Type*} (n : ℕ) (cellProfile : ι → Equiv.Perm (Fin n) → ℕ) :
    Setoid ι where
  r a b := cellProfile a = cellProfile b
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two instances are equivalent under `cellProfileSetoid` iff they have identical cell counts for
every variable ordering. -/
theorem cellProfileSetoid_rel_iff {ι : Type*} {n : ℕ}
    {cellProfile : ι → Equiv.Perm (Fin n) → ℕ} {a b : ι} :
    (cellProfileSetoid n cellProfile).r a b ↔ ∀ π, cellProfile a π = cellProfile b π :=
  ⟨fun h π ↦ congrFun h π, fun h ↦ funext h⟩

/-- If two benchmark problems admit CADs whose cell sets are in bijection for every variable
ordering `π`, then they fall into the same uniqueness cluster (`main.tex:235-237`). -/
theorem cellProfileSetoid_of_equiv {ι : Type*} {n : ℕ}
    (cad : ι → Equiv.Perm (Fin n) → Set (Set (Fin n → ℝ)))
    {a b : ι}
    (heq : ∀ π, Nonempty (cad a π ≃ cad b π)) :
    (cellProfileSetoid n fun x π ↦ (cad x π).ncard).r a b := by
  rw [cellProfileSetoid_rel_iff]
  intro π
  obtain ⟨e⟩ := heq π
  exact Set.ncard_congr' e

/-- The number of distinct uniqueness clusters in a finite benchmark set `B` never exceeds
`B.card`. -/
theorem card_uniqueness_clusters_le {ι : Type*} {n : ℕ}
    [DecidableEq (Equiv.Perm (Fin n) → ℕ)]
    (cellProfile : ι → Equiv.Perm (Fin n) → ℕ) (B : Finset ι) :
    (B.image cellProfile).card ≤ B.card :=
  Finset.card_image_le

/-- Whenever two distinct benchmarks in `B` share the same cell-count profile across all variable
orderings, deduplication strictly reduces the dataset size (`main.tex:219, 237`). -/
theorem card_uniqueness_clusters_lt_of_duplicate {ι : Type*} {n : ℕ}
    [DecidableEq (Equiv.Perm (Fin n) → ℕ)]
    (cellProfile : ι → Equiv.Perm (Fin n) → ℕ) {B : Finset ι} {a b : ι}
    (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) (heq : cellProfile a = cellProfile b) :
    (B.image cellProfile).card < B.card := by
  classical
  have hsub : B.image cellProfile ⊆ (B.erase b).image cellProfile := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxb : x = b
    · subst hxb
      exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, heq⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxb, hx⟩, rfl⟩
  calc
    (B.image cellProfile).card ≤ ((B.erase b).image cellProfile).card := Finset.card_le_card hsub
    _ ≤ (B.erase b).card := Finset.card_image_le
    _ < B.card := Finset.card_erase_lt_of_mem hb

end Uniqueness

/-! ### Properties of the Markup Metric (`subsec:metrics`, `main.tex:249-280`) -/

section MarkupProperties

/-- For `0 ≤ o ≤ h`, `markup h o = 0` if and only if the heuristic attains the optimal time
(`main.tex:264`). -/
theorem markup_eq_zero_iff {h o : ℝ} (ho : 0 ≤ o) :
    markup h o = 0 ↔ h = o := by
  rw [markup_eq_sub_div]
  have hpos : o + 1 ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  constructor
  · rintro (hsub | hden)
    · linarith
    · exact absurd hden hpos
  · intro heq
    left
    linarith

/-- For fixed `o ≥ 0`, `markup · o` is strictly increasing in the heuristic time
(`main.tex:264`). -/
theorem markup_strictMono_left {o : ℝ} (ho : 0 ≤ o) :
    StrictMono (fun h ↦ markup h o) := by
  intro h₁ h₂ hlt
  dsimp only
  rw [markup_eq_sub_div, markup_eq_sub_div]
  have hpos : 0 < o + 1 := by linarith
  exact div_lt_div_of_pos_right (by linarith) hpos

/-- For a fixed positive excess time `Δ > 0`, `markup (o + Δ) o` is strictly decreasing in the
optimal time `o ≥ 0` (`main.tex:256, 264`). -/
theorem markup_strictAnti_base {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictAntiOn (fun o ↦ markup (o + Δ) o) (Set.Ici 0) := by
  intro o₁ ho₁ o₂ ho₂ hlt
  simp only [markup_eq_sub_div, add_sub_cancel_left]
  have h1 : 0 < o₁ + 1 := by linarith [Set.mem_Ici.mp ho₁]
  have h2 : 0 < o₂ + 1 := by linarith [Set.mem_Ici.mp ho₂]
  exact div_lt_div_of_pos_left hΔ h1 (by linarith)

/-- Shifting both timings by `+ 1` strictly reduces relative excess on any suboptimal run with
positive optimal time (`main.tex:258-262`). -/
theorem markup_lt_rawMarkup {h o : ℝ} (ho : 0 < o) (hlt : o < h) :
    markup h o < rawMarkup h o := by
  rw [markup_eq_sub_div, rawMarkup_eq_div]
  have hsub : 0 < h - o := by linarith
  exact div_lt_div_of_pos_left hsub ho (by linarith)

/-- Weak version: `markup h o ≤ rawMarkup h o` whenever `0 < o ≤ h`. -/
theorem markup_le_rawMarkup {h o : ℝ} (ho : 0 < o) (hle : o ≤ h) :
    markup h o ≤ rawMarkup h o := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [markup_self, rawMarkup_eq_div]
    simp
  · exact (markup_lt_rawMarkup ho hlt).le

/-- Unlike `rawMarkup`, `markup h o` is bounded above by the absolute excess `h - o` for all
`0 ≤ o ≤ h`, preventing blow-up on very fast instances (`main.tex:258`). -/
theorem markup_le_excess {h o : ℝ} (ho : 0 ≤ o) (hle : o ≤ h) :
    markup h o ≤ h - o := by
  rw [markup_eq_sub_div]
  have hden : (1 : ℝ) ≤ o + 1 := by linarith
  have hsub : 0 ≤ h - o := by linarith
  exact div_le_self hsub hden

/-- Under the timeout convention (`timeoutPenalizedTime limit none = 2 * limit`,
`main.tex:276-280`), the markup of a timed-out heuristic on any solvable problem with
`0 ≤ o ≤ limit` is uniformly bounded above by `2 * limit`. -/
theorem markup_timeout_le {limit o : ℝ} (hlimit : 0 < limit) (ho : 0 ≤ o) :
    markup (timeoutPenalizedTime limit none) o ≤ 2 * limit := by
  rw [timeoutPenalizedTime_none, markup_eq_sub_div]
  have hpos : 0 < o + 1 := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-- By contrast, unshifted `rawMarkup` on a timeout `2 * limit` is unbounded above as the optimal
time `o → 0⁺` (`main.tex:258`). -/
theorem rawMarkup_timeout_unbounded {limit : ℝ} (hlimit : 0 < limit) (M : ℝ) :
    ∃ o : ℝ, 0 < o ∧ o ≤ limit ∧ M < rawMarkup (timeoutPenalizedTime limit none) o := by
  let o : ℝ := min limit (limit / (max M 0 + 2))
  have hden : 0 < max M 0 + 2 := by positivity
  have ho_pos : 0 < o := lt_min hlimit (div_pos hlimit hden)
  have ho_le_lim : o ≤ limit := min_le_left _ _
  have ho_le_frac : o ≤ limit / (max M 0 + 2) := min_le_right _ _
  refine ⟨o, ho_pos, ho_le_lim, ?_⟩
  rw [timeoutPenalizedTime_none, rawMarkup_eq_div]
  rw [lt_div_iff₀ ho_pos]
  have h1 : o * (max M 0 + 2) ≤ limit := (le_div_iff₀ hden).mp ho_le_frac
  have hM : M ≤ max M 0 := le_max_left _ _
  nlinarith

/-! ### Worked Numerical Examples (`main.tex:256, 258, 262`) -/

/-- Worked example Problem A (`main.tex:256`): `optimal_time = 10`, `heuristic_time = 12` yields
raw relative excess `0.2`. -/
theorem rawMarkup_example_problemA : rawMarkup 12 10 = 1 / 5 := by
  rw [rawMarkup_eq_div]
  norm_num

/-- Worked example Problem B (`main.tex:256`): `optimal_time = 20`, `heuristic_time = 22` yields
raw relative excess `0.1`. -/
theorem rawMarkup_example_problemB : rawMarkup 22 20 = 1 / 10 := by
  rw [rawMarkup_eq_div]
  norm_num

/-- Distortion example (`main.tex:258, 262`): `optimal_time = 0.02`, `heuristic_time = 4` yields
raw relative excess `199`. -/
theorem rawMarkup_example_fast : rawMarkup 4 (2 / 100) = 199 := by
  rw [rawMarkup_eq_div]
  norm_num

/-- Distortion reduction example (`main.tex:262`): on `optimal_time = 0.02`, `heuristic_time = 4`,
`markup` evaluates to `199 / 51 ≈ 3.902` (reported as `3.9` in `main.tex:262`). -/
theorem markup_example_fast : markup 4 (2 / 100) = 199 / 51 := by
  rw [markup_eq_sub_div]
  norm_num

/-- Two-decimal enclosure confirming `markup 4 0.02 = 3.90196...` rounds to `3.9`
(`main.tex:262`). -/
theorem markup_example_fast_bounds :
    (39 / 10 : ℝ) < markup 4 (2 / 100) ∧ markup 4 (2 / 100) < 391 / 100 := by
  rw [markup_example_fast]
  constructor <;> norm_num

end MarkupProperties

/-! ### Survival Plot Curves (`sec:analysis`, `main.tex:292`) -/

section SurvivalCurves

/-- The cumulative survival-plot curve `k ↦ ∑_{i < k} t_i` for a sequence of solved problem
timings `t : Fin m → ℝ` (`sec:analysis`, `main.tex:292`). -/
def survivalCurve {m : ℕ} (t : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), t i

@[simp]
theorem survivalCurve_zero {m : ℕ} (t : Fin m → ℝ) : survivalCurve t 0 = 0 := by
  simp [survivalCurve]

/-- Advancing from `k` to `k + 1` solved problems adds the `(k + 1)`-st timing `t ⟨k, hk⟩`. -/
theorem survivalCurve_succ {m : ℕ} (t : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    survivalCurve t (k + 1) = survivalCurve t k + t ⟨k, hk⟩ := by
  unfold survivalCurve
  have hfilter : Finset.univ.filter (fun i : Fin m ↦ i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < k) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- For nonnegative timings, the survival curve is monotone nondecreasing in `k`. -/
theorem survivalCurve_mono {m : ℕ} {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Monotone (survivalCurve t) := by
  intro a b hab
  unfold survivalCurve
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ ht i)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- For sorted timings (`Monotone t`, `main.tex:292`), the survival curve is discretely convex:
its successive increments are nondecreasing. -/
theorem survivalCurve_convex {m : ℕ} {t : Fin m → ℝ} (hsort : Monotone t)
    {k : ℕ} (hk : k + 1 < m) :
    survivalCurve t (k + 1) - survivalCurve t k ≤
      survivalCurve t (k + 2) - survivalCurve t (k + 1) := by
  rw [survivalCurve_succ t hk, survivalCurve_succ t (Nat.lt_of_succ_lt hk)]
  have hle : t ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t ⟨k + 1, hk⟩ :=
    hsort (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k)
  linarith

/-- Pointwise dominance of sorted timings implies pointwise dominance of survival curves. -/
@[gcongr]
theorem survivalCurve_le_of_le {m : ℕ} {t₁ t₂ : Fin m → ℝ} (hle : ∀ i, t₁ i ≤ t₂ i) (k : ℕ) :
    survivalCurve t₁ k ≤ survivalCurve t₂ k :=
  Finset.sum_le_sum fun i _ ↦ hle i

end SurvivalCurves

end Papers.arxiv_2206_13480
