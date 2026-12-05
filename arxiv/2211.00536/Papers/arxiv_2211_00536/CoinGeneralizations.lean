module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2211_00536.Invariance

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistical Interpretation and the `m ≤ n` Coin Problem

This module formalizes the 1-indexed circular parking random variables `Y_j` (`circleParkedSpotRV`),
`T` (`circleVacantSpotRV`), and `Z` (`circleParkIndicatorRV`) together with both the conditional
Bernoulli law on `[n]^n` and the unconditional law `1 / (n + 1)` on `[n + 1]^n` (plus their
strict non-equality for `1 ≤ n`), as well as forward-probability invariance for `m ≤ n` cars on
`n` spots (`(n + 1 - m) * (n + 1) ^ (m - 1) / n ^ m`).

## Main declarations

* `Papers.arxiv_2211_00536.circleParkedSpotRV`,
  `Papers.arxiv_2211_00536.circleVacantSpotRV`,
  `Papers.arxiv_2211_00536.mem_circleVacantEvent_iff_vacantSpotRV`,
  `Papers.arxiv_2211_00536.circleParkIndicatorRV`,
  `Papers.arxiv_2211_00536.circleParkingMeasure_cond_indicator_eq_one`,
  `Papers.arxiv_2211_00536.circleParkingMeasure_indicator_eq_one`,
  `Papers.arxiv_2211_00536.circleParkingMeasure_indicator_eq_one_ne_theta`:
  1-indexed circular parking random variables and conditional vs. unconditional Bernoulli laws.
* `Papers.arxiv_2211_00536.sum_circleVacantPMF_le`,
  `Papers.arxiv_2211_00536.sum_oneWayParkProb_le`,
  `Papers.arxiv_2211_00536.oneWayParkingMeasure_allPark_le_eq`,
  `Papers.arxiv_2211_00536.circleParkingMeasure_cond_vacantLast_le_eq`:
  forward-probability invariance for `m ≤ n` cars on `n` spots.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{subsec:stats}`, `\eqref{eqn:m-n}`,
  `\eqref{eq:exp m<=n}`.

## Formalization Notes

* In `ms.tex` (`arXiv:2211.00536v1`,
  lines 701–708), `\alpha` is introduced as drawn with replacement from `[n + 1]`, the indicator is
  written with a typo `T_i \ne n + 1` in `\mathbb{I}(\alpha \in S_{n+1}) = \mathbb{I}(T_i \ne n+1)`
  (meaning `T = n + 1`), and `Z` is stated to follow `\mathrm{Bernoulli}(\theta)` with
  `\theta = (n + 1)^{n - 1} / n^n` while the immediately following sentence computes the expected
  count over `[n + 1]^n` as `(n + 1)^{n - 1}`. On `[n + 1]^n`, `P(Z = 1) = 1 / (n + 1)`
  (`circleParkingMeasure_indicator_eq_one`), whereas `\theta = (n + 1)^{n - 1} / n^n` is the
  conditional law given `\alpha \in [n]^n` (`circleParkingMeasure_cond_indicator_eq_one`); for
  every `1 ≤ n`, `1 / (n + 1) ≠ (n + 1)^{n - 1} / n^n`
  (`circleParkingMeasure_indicator_eq_one_ne_theta`).
-/

public section

open scoped ENNReal ProbabilityTheory
open MeasureTheory

namespace Papers.arxiv_2211_00536

/-! ### Statistical framework (`Y_j`, `T`, `Z`) and unconditional vs. conditional laws -/

/-- 1-indexed random variable `circleParkedSpotRV j x` (`Y_j ∈ {1, …, n + 1}`) giving the spot at
which car `j : Fin n` parks on the circular street `Fin (n + 1)`. -/
def circleParkedSpotRV {n : ℕ} (j : Fin n)
    (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) : ℕ :=
  (circleParkAt x.1 x.2 j).elim 0 fun s ↦ s.1 + 1

theorem circleParkedSpotRV_def {n : ℕ} (j : Fin n)
    (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) :
    circleParkedSpotRV j x = (circleParkAt x.1 x.2 j).elim 0 fun s ↦ s.1 + 1 := by rfl

/-- When `circleParkAt x.1 x.2 j = some s`, `circleParkedSpotRV j x` equals `s.1 + 1`. -/
theorem circleParkedSpotRV_of_eq_some {n : ℕ} {j : Fin n}
    {x : (Fin n → Fin (n + 1)) × (Fin n → Bool)} {s : Fin (n + 1)}
    (hs : circleParkAt x.1 x.2 j = some s) :
    circleParkedSpotRV j x = s.1 + 1 := by
  simp [circleParkedSpotRV_def, hs]

/-- 1-indexed vacant-spot random variable `circleVacantSpotRV x`
(`T = ∑_{i=1}^{n+1} i - ∑_{j=1}^n Y_j`) on the circular street `Fin (n + 1)`. -/
def circleVacantSpotRV {n : ℕ} (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) : ℕ :=
  (∑ i ∈ Finset.Icc 1 (n + 1), i) - ∑ j : Fin n, circleParkedSpotRV j x

theorem circleVacantSpotRV_def {n : ℕ} (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) :
    circleVacantSpotRV x =
      (∑ i ∈ Finset.Icc 1 (n + 1), i) - ∑ j : Fin n, circleParkedSpotRV j x := by rfl

private theorem circleOccupiedFinal_eq_image_parked {n : ℕ} (α : Fin n → Fin (n + 1))
    (ω : Fin n → Bool) :
    circleOccupiedFinal α ω =
      Finset.univ.image fun j : Fin n ↦
        (circleParkAt α ω j).get (Option.isSome_iff_exists.mpr
          (exists_circleParkAt_eq_some (Nat.le_succ n) α ω j)) := by
  let g : Fin n → Fin (n + 1) := fun j ↦
    (circleParkAt α ω j).get (Option.isSome_iff_exists.mpr
      (exists_circleParkAt_eq_some (Nat.le_succ n) α ω j))
  have hg_some : ∀ j : Fin n, circleParkAt α ω j = some (g j) := fun j ↦
    (Option.some_get _).symm
  have hginj : Function.Injective g := fun j₁ j₂ h ↦
    circleParkAt_injective (Nat.le_succ n) α ω ((hg_some j₁).trans (h ▸ (hg_some j₂).symm))
  have hsub : Finset.univ.image g ⊆ circleOccupiedFinal α ω := by
    intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    rw [circleOccupiedFinal_def]
    refine circleOccupiedBefore_mono α ω (Nat.succ_le_of_lt j.2) ?_
    simp [circleOccupiedBefore_succ_fin, hg_some j]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin,
    card_circleOccupiedFinal (Nat.le_succ n) α ω]

/-- If spot `i : Fin (n + 1)` is vacant after all `n` cars park, then `circleVacantSpotRV x` equals
`i.1 + 1`. -/
theorem circleVacantSpotRV_eq_of_mem_circleVacantEvent {n : ℕ}
    {x : (Fin n → Fin (n + 1)) × (Fin n → Bool)} {i : Fin (n + 1)}
    (hx : x ∈ circleVacantEvent n i) : circleVacantSpotRV x = i.1 + 1 := by
  let g : Fin n → Fin (n + 1) := fun j ↦
    (circleParkAt x.1 x.2 j).get (Option.isSome_iff_exists.mpr
      (exists_circleParkAt_eq_some (Nat.le_succ n) x.1 x.2 j))
  have hg_some : ∀ j : Fin n, circleParkAt x.1 x.2 j = some (g j) := fun j ↦
    (Option.some_get _).symm
  have hginj : Function.Injective g := fun j₁ j₂ h ↦
    circleParkAt_injective (Nat.le_succ n) x.1 x.2 ((hg_some j₁).trans (h ▸ (hg_some j₂).symm))
  have hsum_Icc : (∑ k ∈ Finset.Icc 1 (n + 1), k) = ∑ s : Fin (n + 1), (s.1 + 1) := by
    refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := Finset.mem_Icc.mp hk₁; have h2 := Finset.mem_Icc.mp hk₂
        have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (fun s _ ↦ ⟨s.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
      fun k hk ↦ by have := Finset.mem_Icc.mp hk; dsimp only; omega
  have hsum_Y : (∑ j : Fin n, circleParkedSpotRV j x) =
      ∑ s ∈ circleOccupiedFinal x.1 x.2, (s.1 + 1) := by
    rw [circleOccupiedFinal_eq_image_parked x.1 x.2, Finset.sum_image fun _ _ _ _ h ↦ hginj h]
    exact Finset.sum_congr rfl fun j _ ↦ circleParkedSpotRV_of_eq_some (hg_some j)
  have hx' : i ∉ circleOccupiedFinal x.1 x.2 := mem_circleVacantEvent.mp hx
  have hsdiff : Finset.univ \ circleOccupiedFinal x.1 x.2 = {i} := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨u, _, hu_uniq⟩ := existsUnique_notMem_circleOccupiedFinal x.1 x.2
    exact ⟨fun hs ↦ (hu_uniq s hs).trans (hu_uniq i hx').symm, fun hsi ↦ hsi ▸ hx'⟩
  have htot := Finset.sum_sdiff (s₁ := circleOccupiedFinal x.1 x.2)
    (s₂ := (Finset.univ : Finset (Fin (n + 1)))) (f := fun s : Fin (n + 1) ↦ s.1 + 1)
    (Finset.subset_univ _)
  rw [hsdiff, Finset.sum_singleton] at htot
  rw [circleVacantSpotRV_def, hsum_Icc, hsum_Y, ← htot, Nat.add_sub_cancel_right]

/-- Exact characterization of `circleVacantEvent n i` via the 1-indexed vacant-spot statistic
`circleVacantSpotRV x = i.1 + 1`. -/
theorem mem_circleVacantEvent_iff_vacantSpotRV {n : ℕ}
    (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) (i : Fin (n + 1)) :
    x ∈ circleVacantEvent n i ↔ circleVacantSpotRV x = i.1 + 1 := by
  refine ⟨circleVacantSpotRV_eq_of_mem_circleVacantEvent, fun hEq ↦ ?_⟩
  obtain ⟨u, hu, _⟩ := existsUnique_notMem_circleOccupiedFinal x.1 x.2
  have huMem : x ∈ circleVacantEvent n u := mem_circleVacantEvent.mpr hu
  have huEq := circleVacantSpotRV_eq_of_mem_circleVacantEvent huMem
  have hui : u = i := Fin.ext (Nat.add_right_cancel (huEq.symm.trans hEq))
  exact hui ▸ huMem

/-- Specialization of `mem_circleVacantEvent_iff_vacantSpotRV` to `Fin.last n`: spot `n + 1` is
vacant if and only if `circleVacantSpotRV x = n + 1`. -/
theorem mem_circleVacantEvent_last_iff_vacantSpotRV {n : ℕ}
    (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) :
    x ∈ circleVacantEvent n (Fin.last n) ↔ circleVacantSpotRV x = n + 1 :=
  mem_circleVacantEvent_iff_vacantSpotRV x (Fin.last n)

/-- Spot `Fin.last n` (`n + 1`) is vacant if and only if no car `j : Fin n` parks at `n + 1`
(`∀ j, circleParkedSpotRV j x ≠ n + 1`). -/
theorem mem_circleVacantEvent_last_iff_forall_parkedSpotRV_ne {n : ℕ}
    (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) :
    x ∈ circleVacantEvent n (Fin.last n) ↔ ∀ j : Fin n, circleParkedSpotRV j x ≠ n + 1 := by
  rw [mem_circleVacantEvent, circleOccupiedFinal_eq_image_parked]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  refine forall_congr' fun j ↦ ?_
  obtain ⟨s, hs⟩ := exists_circleParkAt_eq_some (Nat.le_succ n) x.1 x.2 j
  rw [circleParkedSpotRV_of_eq_some hs]
  simp only [hs, Option.get_some]
  exact not_congr ⟨fun h ↦ by rw [h, Fin.val_last],
    fun h ↦ Fin.ext ((Nat.add_right_cancel h).trans (Fin.val_last n).symm)⟩

/-- Indicator random variable `circleParkIndicatorRV x` (`Z = 𝕀(α ∈ S_{n+1}) = 𝕀(T = n + 1)`)
checking whether the circular run leaves spot `n + 1` vacant (equivalently, parks on `Fin n`). -/
def circleParkIndicatorRV {n : ℕ} (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) : ℕ :=
  if circleVacantSpotRV x = n + 1 then 1 else 0

theorem circleParkIndicatorRV_def {n : ℕ} (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) :
    circleParkIndicatorRV x = if circleVacantSpotRV x = n + 1 then 1 else 0 := by rfl

/-- Every value of `circleParkIndicatorRV` belongs to `{0, 1}`. -/
theorem circleParkIndicatorRV_eq_zero_or_one {n : ℕ}
    (x : (Fin n → Fin (n + 1)) × (Fin n → Bool)) :
    circleParkIndicatorRV x = 0 ∨ circleParkIndicatorRV x = 1 := by
  rw [circleParkIndicatorRV_def]; split_ifs <;> simp

@[simp, grind =]
theorem circleParkIndicatorRV_eq_one_iff {n : ℕ}
    {x : (Fin n → Fin (n + 1)) × (Fin n → Bool)} :
    circleParkIndicatorRV x = 1 ↔ x ∈ circleVacantEvent n (Fin.last n) := by
  rw [circleParkIndicatorRV_def, mem_circleVacantEvent_last_iff_vacantSpotRV]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem circleParkIndicatorRV_eq_zero_iff {n : ℕ}
    {x : (Fin n → Fin (n + 1)) × (Fin n → Bool)} :
    circleParkIndicatorRV x = 0 ↔ x ∉ circleVacantEvent n (Fin.last n) := by
  rw [circleParkIndicatorRV_def, mem_circleVacantEvent_last_iff_vacantSpotRV]
  split_ifs with h <;> simp [h]

/-- **Repaired conditional Bernoulli law**: conditioned on `α` taking values in `Fin n`
(`α ∈ [n]^n`), `Z = 1` has probability `θ = (n + 1) ^ (n - 1) / n ^ n` for `1 ≤ n` and
`p ∈ Set.Icc 0 1`. -/
theorem circleParkingMeasure_cond_indicator_eq_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    ((circleParkingMeasure (n + 1) n p)[|{x | ∀ r : Fin n, (x.1 r).1 < n}]).real
        {x | circleParkIndicatorRV x = 1} =
      ((n + 1 : ℝ) ^ (n - 1)) / ((n : ℝ) ^ n) := by
  have heq : {x : (Fin n → Fin (n + 1)) × (Fin n → Bool) | circleParkIndicatorRV x = 1} =
      circleVacantEvent n (Fin.last n) := by ext x; simp
  rw [heq, circleParkingMeasure_cond_vacantLast_eq hn hp]

/-- **Repaired unconditional Bernoulli law**: when `α` is drawn uniformly from `[n + 1]^n` under
`circleParkingMeasure (n + 1) n p` (`p ∈ Set.Icc 0 1`), `Z = 1` has probability `1 / (n + 1)`. -/
theorem circleParkingMeasure_indicator_eq_one {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (circleParkingMeasure (n + 1) n p).real {x | circleParkIndicatorRV x = 1} =
      1 / ((n : ℝ) + 1) := by
  have heq : {x : (Fin n → Fin (n + 1)) × (Fin n → Bool) | circleParkIndicatorRV x = 1} =
      circleVacantEvent n (Fin.last n) := by ext x; simp
  rw [heq, circleParkingMeasure_circleVacantEvent hp (Fin.last n)]

/-- Summing `P(Z = 1 | α)` over all `(n + 1) ^ n` preference vectors `α : Fin n → Fin (n + 1)`
gives the expected number `(n + 1) ^ (n - 1)` of one-way parking functions (`1 ≤ n`). -/
theorem sum_circleVacantPMF_last_eq_expected {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ α : Fin n → Fin (n + 1), circleVacantPMF p α (Fin.last n) = ((n + 1 : ℝ) ^ (n - 1)) :=
  sum_circleVacantPMF_univ_fin_succ hn p (Fin.last n)

/-- **Discrepancy witness (`README.md#formalization-notes`)**: for every `1 ≤ n` and
`p ∈ Set.Icc 0 1`, under the
unconditional circular measure `circleParkingMeasure (n + 1) n p` (`α` drawn from `[n + 1]^n`),
`P(Z = 1) = 1 / (n + 1)` is strictly unequal to `θ = (n + 1) ^ (n - 1) / n ^ n`. -/
theorem circleParkingMeasure_indicator_eq_one_ne_theta {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    (circleParkingMeasure (n + 1) n p).real {x | circleParkIndicatorRV x = 1} ≠
      ((n + 1 : ℝ) ^ (n - 1)) / ((n : ℝ) ^ n) := by
  rw [circleParkingMeasure_indicator_eq_one hp]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : 1 / ((n : ℝ) + 1) < ((n + 1 : ℝ) ^ (n - 1)) / ((n : ℝ) ^ n) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : ((n + 1 : ℝ) ^ (n - 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ n := by
      rw [show (n + 1 : ℝ) = (n : ℝ) + 1 by ring, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow]
    exact pow_lt_pow_left₀ (by linarith) hn_pos.le (Nat.pos_iff_ne_zero.mp hn)
  exact ne_of_lt hlt

/-! ### Coin problem for `m ≤ n` cars on `n` spots -/

/-- For `1 ≤ m`, `m ≤ n`, any `p : ℝ`, and any spot `i : Fin (n + 1)`, summing
`circleVacantPMF p α i` over all `α : Fin m → Fin (n + 1)` equals
`(n + 1 - m) * (n + 1) ^ (m - 1)`. -/
theorem sum_circleVacantPMF_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (p : ℝ)
    (i : Fin (n + 1)) :
    ∑ α : Fin m → Fin (n + 1), circleVacantPMF p α i =
      ((n + 1 - m : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (m - 1)) := by
  have hconst : ∀ j : Fin (n + 1),
      ∑ α : Fin m → Fin (n + 1), circleVacantPMF p α j =
        ∑ α : Fin m → Fin (n + 1), circleVacantPMF p α i := fun j ↦ by
    obtain ⟨k, _, rfl⟩ := exists_circleShift_of_zmod_sub_eq (N := n + 1)
      (a := 0) (b := ⟨(j.1 + (n + 1) - i.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
      (i := i) (j := j) (by
        simp only [Fin.val_zero, Nat.cast_zero, sub_zero, ZMod.natCast_mod]
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero])
    refine Fintype.sum_equiv ((Equiv.piCongrRight fun _ ↦ circleShiftEquiv k).symm)
      (fun α ↦ circleVacantPMF p α (circleShift k i))
      (fun β ↦ circleVacantPMF p β i) fun α ↦ ?_
    let β : Fin m → Fin (n + 1) := (Equiv.piCongrRight fun _ ↦ circleShiftEquiv k).symm α
    have hα : α = circleShift k ∘ β := by
      funext r; simp [β, Equiv.piCongrRight, ← circleShiftEquiv_apply]
    simpa [← hα] using circleVacantPMF_circleShift p k β i
  have htot : ∑ j : Fin (n + 1), ∑ α : Fin m → Fin (n + 1), circleVacantPMF p α j =
      ((n + 1 - m : ℕ) : ℝ) * ((n + 1 : ℝ) ^ m) := by
    rw [Finset.sum_comm]
    simp_rw [sum_circleVacantPMF (hmn.trans (Nat.le_succ n)) p]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  simp_rw [hconst] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hpow : ((n + 1 : ℝ) ^ m) = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (m - 1)) := by
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    conv_lhs => rw [← hm1, pow_succ, mul_comm]
    push_cast; rfl
  rw [hpow] at htot
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (by linarith)

/-- For `1 ≤ m`, `m ≤ n`, and any `p : ℝ`, summing `oneWayParkProb p α` over all
`α : Fin m → Fin n` equals `(n + 1 - m) * (n + 1) ^ (m - 1)`. -/
theorem sum_oneWayParkProb_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (p : ℝ) :
    ∑ α : Fin m → Fin n, oneWayParkProb p α =
      ((n + 1 - m : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (m - 1)) := by
  rw [sum_oneWayParkProb_eq_sum_circleVacantPMF_last, sum_circleVacantPMF_le hm hmn p (Fin.last n)]

/-- **Forward-probability invariance for `m ≤ n` cars (one-way uniform measure form)**: for
`1 ≤ m`, `m ≤ n`, and `p ∈ Set.Icc 0 1`, the probability that `m` cars with uniformly random
preferences in `Fin n` all park on `Fin n` equals `(n + 1 - m) * (n + 1) ^ (m - 1) / n ^ m`. -/
theorem oneWayParkingMeasure_allPark_le_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    (oneWayParkingMeasure n m p).real {x | OneWayAllPark x.1 x.2} =
      ((n + 1 - m : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (m - 1)) / ((n : ℝ) ^ m) := by
  rw [oneWayParkingMeasure_real_allPark (hm.trans hmn) m hp, sum_oneWayParkProb_le hm hmn p]

/-- **Forward-probability invariance for `m ≤ n` cars (circular conditional probability form)**:
for `1 ≤ m`, `m ≤ n`, and `p ∈ Set.Icc 0 1`, under `circleParkingMeasure (n + 1) m p` conditioned
on `α ∈ [n]^m`, the probability that spot `Fin.last n` remains vacant equals
`(n + 1 - m) * (n + 1) ^ (m - 1) / n ^ m`. -/
theorem circleParkingMeasure_cond_vacantLast_le_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    ((circleParkingMeasure (n + 1) m p)[|{x | ∀ r : Fin m, (x.1 r).1 < n}]).real
        {x | Fin.last n ∉ circleOccupiedFinal x.1 x.2} =
      ((n + 1 - m : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (m - 1)) / ((n : ℝ) ^ m) := by
  have hn : 1 ≤ n := hm.trans hmn
  let μ := circleParkingMeasure (n + 1) m p
  let S : Set ((Fin m → Fin (n + 1)) × (Fin m → Bool)) := {x | ∀ r : Fin m, (x.1 r).1 < n}
  let T : Set ((Fin m → Fin (n + 1)) × (Fin m → Bool)) :=
    {x | Fin.last n ∉ circleOccupiedFinal x.1 x.2}
  have : IsProbabilityMeasure μ := isProbabilityMeasure_circleParkingMeasure (Nat.succ_pos n) m hp
  have hsub : T ⊆ S := by
    intro x hx r
    obtain ⟨α₀, hα₀, _⟩ := (last_notMem_circleOccupiedFinal_iff x.1 x.2).mp hx
    have hr := congrArg Fin.val (congrFun hα₀ r)
    simpa using hr.trans_lt (α₀ r).2
  have hinter : S ∩ T = T := Set.inter_eq_self_of_subset_right hsub
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hS_eq : μ S = ENNReal.ofReal (((n : ℝ) ^ m) / (((n : ℝ) + 1) ^ m)) :=
    circleParkingMeasure_substreet_eq hn hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio_pos : 0 < ((n : ℝ) ^ m) / (((n : ℝ) + 1) ^ m) := by positivity
  change (μ[|S]).real T = _
  rw [measureReal_def, ProbabilityTheory.cond_apply hS_meas, hinter, ENNReal.toReal_mul,
    ← measureReal_def, hS_eq, ENNReal.toReal_inv, ENNReal.toReal_ofReal hratio_pos.le, inv_div]
  change (((n : ℝ) + 1) ^ m / (n : ℝ) ^ m) *
      (circleParkingMeasure (n + 1) m p).real {x | Fin.last n ∉ circleOccupiedFinal x.1 x.2} = _
  rw [circleParkingMeasure_real_vacant (Nat.succ_pos n) hp (Fin.last n),
    sum_circleVacantPMF_le hm hmn p (Fin.last n)]
  have hpow : ((n + 1 : ℕ) : ℝ) ^ m = ((n : ℝ) + 1) ^ m := by push_cast; rfl
  rw [hpow]
  have hn1_ne : ((n : ℝ) + 1) ^ m ≠ 0 := by positivity
  field_simp [hn1_ne, pow_ne_zero m hn_pos.ne']

end Papers.arxiv_2211_00536
