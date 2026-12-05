module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Kareem Benaissa, Richard Bi,
   Sean English, Shengan Wu, Pai Zheng, "Rainbow Connection for Complete Multipartite Graphs",
   arXiv:2210.12291, https://arxiv.org/abs/2210.12291, DOI:
   https://doi.org/10.2140/involve.2025.18.755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12291.MultipartiteUpper
import Papers.arxiv_2210_12291.LowConnectionAdd
import Papers.arxiv_2210_12291.LowConnectionTripartite
import Papers.arxiv_2210_12291.LowerBound

/-!
# Minimum Part-Size Threshold for Complete Multipartite Rainbow $k$-Connectivity

This module formalizes Definition 1.1 and Theorem 1.2 from Section 1 of Igor Araujo, Kareem
Benaissa, Richard Bi, Sean English, Shengan Wu, and Pai Zheng, *Rainbow Connection for Complete
Multipartite Graphs* (`arXiv:2210.12291`), combining the upper bounds of Section 2 with the
pigeonhole lower bounds of Section 3:

1. **Threshold definition (`multipartiteRainbowThreshold`, Definition 1.1)**: defines the target
   color bound `multipartiteTargetColors t` (`4` when $t = 2$, `3` when $t \ne 2$), the threshold
   predicate `IsMultipartiteRainbowThresholdBound k t r`, and the `ℕ∞`-valued minimum part size
   $f(k, t)$ (`multipartiteRainbowThreshold k t`, taking value `⊤` when no finite threshold exists,
   as verified for $t = 1, k \ge 1$ in `multipartiteRainbowThreshold_one_eq_top`).
2. **Exact formula (`multipartiteRainbowThreshold_eq`, Theorem 1.2)**: proves that for all
   $k \ge 2$ and $t \ge 2$,
   $$f(k, t) = \left\lceil \frac{2k}{t - 1} \right\rceil,$$
   together with its integer-division form `(2 * k + t - 2) / (t - 1)`, `IsLeast` characterizations
   both over all `n : Fin t → ℕ` and restricted to nonempty parts (`1 ≤ n i` and `1 ≤ r`), and
   concrete intended-domain specializations across Sections 1–4.

## Main declarations

- `Papers.arxiv_2210_12291.multipartiteTargetColors`
- `Papers.arxiv_2210_12291.IsMultipartiteRainbowThresholdBound`
- `Papers.arxiv_2210_12291.multipartiteRainbowThreshold`
- `Papers.arxiv_2210_12291.multipartiteRainbowThreshold_one_eq_top`
- `Papers.arxiv_2210_12291.four_le_rainbowKConnectionNumber_completeMultipartiteGraph_ceil`
- `Papers.arxiv_2210_12291.multipartiteRainbowThreshold_ne_top`
- `Papers.arxiv_2210_12291.multipartiteRainbowThreshold_eq`
- `Papers.arxiv_2210_12291.multipartiteRainbowThreshold_eq_natDiv`
- `Papers.arxiv_2210_12291.isLeast_isMultipartiteRainbowThresholdBound`
- `Papers.arxiv_2210_12291.isLeast_pos_partSize_threshold`

## Source correspondence

Corresponds to `main.tex`:
- Definition 1.1 (lines 102–113): `multipartiteTargetColors`,
  `IsMultipartiteRainbowThresholdBound`, `multipartiteRainbowThreshold`.
- Theorem 1.2 (lines 116–120, proved across lines 124–516): `multipartiteRainbowThreshold_eq`,
  `multipartiteRainbowThreshold_eq_natDiv`, `isLeast_isMultipartiteRainbowThresholdBound`,
  `isLeast_pos_partSize_threshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12291

open SimpleGraph

/-! ### Target Color Bound and Threshold Definition -/

/-- Target color upper bound for complete `t`-partite rainbow `k`-connectivity: `4` when `t = 2`
and `3` otherwise (in particular for every `t > 2`). -/
def multipartiteTargetColors (t : ℕ) : ℕ :=
  if t = 2 then 4 else 3

/-- Definitional expansion of `multipartiteTargetColors`. -/
theorem multipartiteTargetColors_def (t : ℕ) :
    multipartiteTargetColors t = if t = 2 then 4 else 3 := by rfl

@[simp]
theorem multipartiteTargetColors_two : multipartiteTargetColors 2 = 4 := by rfl

@[simp]
theorem multipartiteTargetColors_of_ne_two {t : ℕ} (ht : t ≠ 2) :
    multipartiteTargetColors t = 3 := by
  rw [multipartiteTargetColors_def]
  exact ite_eq_right_iff.mpr ht.elim

/-- For `2 < t`, `multipartiteTargetColors t = 3`. -/
theorem multipartiteTargetColors_of_gt_two {t : ℕ} (ht : 2 < t) :
    multipartiteTargetColors t = 3 :=
  multipartiteTargetColors_of_ne_two (by omega)

/-- Predicate stating that every complete `t`-partite graph with all part sizes at least `r` has
rainbow `k`-connection number at most `multipartiteTargetColors t`. -/
def IsMultipartiteRainbowThresholdBound (k t r : ℕ) : Prop :=
  ∀ n : Fin t → ℕ, (∀ i, r ≤ n i) →
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (n i))).rainbowKConnectionNumber k ≤
      multipartiteTargetColors t

/-- Definitional expansion of `IsMultipartiteRainbowThresholdBound`. -/
theorem isMultipartiteRainbowThresholdBound_def (k t r : ℕ) :
    IsMultipartiteRainbowThresholdBound k t r =
      (∀ n : Fin t → ℕ, (∀ i, r ≤ n i) →
        (completeMultipartiteGraph (fun i : Fin t ↦ Fin (n i))).rainbowKConnectionNumber k ≤
          multipartiteTargetColors t) := by rfl

@[simp]
theorem isMultipartiteRainbowThresholdBound_iff {k t r : ℕ} :
    IsMultipartiteRainbowThresholdBound k t r ↔
      ∀ n : Fin t → ℕ, (∀ i, r ≤ n i) →
        (completeMultipartiteGraph (fun i : Fin t ↦ Fin (n i))).rainbowKConnectionNumber k ≤
          multipartiteTargetColors t := by rfl

/-- Upward monotonicity of `IsMultipartiteRainbowThresholdBound` in the part-size bound `r`. -/
theorem IsMultipartiteRainbowThresholdBound.mono {k t r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : IsMultipartiteRainbowThresholdBound k t r₁) :
    IsMultipartiteRainbowThresholdBound k t r₂ :=
  fun n hn ↦ h n fun i ↦ hr.trans (hn i)

/-- Minimum part-size threshold $f(k, t)$ valued in `ℕ∞` (taking value `⊤` if no finite threshold
exists) such that every complete `t`-partite graph with all part sizes at least $f(k, t)$ has
rainbow `k`-connection number at most `4` when `t = 2` and at most `3` when `t > 2`. -/
noncomputable def multipartiteRainbowThreshold (k t : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {r : ℕ | IsMultipartiteRainbowThresholdBound k t r})

/-- Definitional expansion of `multipartiteRainbowThreshold`. -/
theorem multipartiteRainbowThreshold_def (k t : ℕ) :
    multipartiteRainbowThreshold k t =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {r : ℕ | IsMultipartiteRainbowThresholdBound k t r}) := by rfl

/-- Any valid threshold bound `r` upper-bounds `multipartiteRainbowThreshold k t`. -/
theorem IsMultipartiteRainbowThresholdBound.multipartiteRainbowThreshold_le {k t r : ℕ}
    (h : IsMultipartiteRainbowThresholdBound k t r) :
    multipartiteRainbowThreshold k t ≤ r := by
  rw [multipartiteRainbowThreshold_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨r, h, rfl⟩

/-- Lower-bound characterization of `multipartiteRainbowThreshold k t`. -/
theorem le_multipartiteRainbowThreshold_iff {k t m : ℕ} :
    (m : ℕ∞) ≤ multipartiteRainbowThreshold k t ↔
      ∀ r : ℕ, IsMultipartiteRainbowThresholdBound k t r → m ≤ r := by
  rw [multipartiteRainbowThreshold_def, le_sInf_iff]
  constructor
  · intro h r hr
    exact Nat.cast_le.mp (h r ⟨r, hr, rfl⟩)
  · rintro h _ ⟨r, hr, rfl⟩
    exact Nat.cast_le.mpr (h r hr)

/-- Upper-bound characterization of `multipartiteRainbowThreshold k t` for finite bounds `r : ℕ`. -/
@[simp]
theorem multipartiteRainbowThreshold_le_iff {k t r : ℕ} :
    multipartiteRainbowThreshold k t ≤ r ↔ IsMultipartiteRainbowThresholdBound k t r := by
  refine ⟨fun hle ↦ ?_, IsMultipartiteRainbowThresholdBound.multipartiteRainbowThreshold_le⟩
  by_contra hnot
  have hgt : ((r + 1 : ℕ) : ℕ∞) ≤ multipartiteRainbowThreshold k t := by
    rw [le_multipartiteRainbowThreshold_iff]
    intro r' hr'
    by_contra hlt
    exact hnot (hr'.mono (by omega))
  exact absurd (hgt.trans hle) (Nat.cast_le.not.mpr (by omega))

/-- `multipartiteRainbowThreshold k t` is finite if and only if some `r : ℕ` satisfies
`IsMultipartiteRainbowThresholdBound k t r`. -/
theorem multipartiteRainbowThreshold_ne_top_iff {k t : ℕ} :
    multipartiteRainbowThreshold k t ≠ ⊤ ↔ ∃ r : ℕ, IsMultipartiteRainbowThresholdBound k t r := by
  constructor
  · intro hne
    rcases ENat.ne_top_iff_exists.mp hne with ⟨r, hr⟩
    exact ⟨r, multipartiteRainbowThreshold_le_iff.mp hr.symm.le⟩
  · rintro ⟨r, hr⟩
    exact (hr.multipartiteRainbowThreshold_le.trans_lt (ENat.natCast_lt_top r)).ne

/-- Degenerate `1`-partite benchmark: for `1 ≤ k`, no finite part-size bound makes edgeless
`1`-partite graphs rainbow `k`-connected, so `multipartiteRainbowThreshold k 1 = ⊤`. -/
theorem multipartiteRainbowThreshold_one_eq_top {k : ℕ} (hk : 1 ≤ k) :
    multipartiteRainbowThreshold k 1 = ⊤ := by
  by_contra hne
  obtain ⟨r, hr⟩ := multipartiteRainbowThreshold_ne_top_iff.mp hne
  let n : Fin 1 → ℕ := fun _ ↦ max r 2
  have hle : (completeMultipartiteGraph (fun i : Fin 1 ↦ Fin (n i))).rainbowKConnectionNumber k ≤
      multipartiteTargetColors 1 := hr n fun _ ↦ le_max_left r 2
  let u₀ : Σ i : Fin 1, Fin (n i) := ⟨0, ⟨0, by dsimp [n]; omega⟩⟩
  let u₁ : Σ i : Fin 1, Fin (n i) := ⟨0, ⟨1, by dsimp [n]; omega⟩⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦ by
    have hv := congrArg (fun z ↦ z.2.val) h; simp [u₀, u₁] at hv
  have hhas :
      (completeMultipartiteGraph (fun i : Fin 1 ↦ Fin (n i))).HasRainbowKConnectedColoring k
        (multipartiteTargetColors 1) :=
    rainbowKConnectionNumber_le_iff.mp hle
  obtain ⟨c, hc⟩ := hhas
  obtain ⟨P, _, _, _, _⟩ := (hc.anti hk) hu01
  have hwalk_eq : ∀ {x y : Σ i : Fin 1, Fin (n i)},
      (completeMultipartiteGraph (fun i : Fin 1 ↦ Fin (n i))).Walk x y → x = y := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons _ _ _ hadj _ _ => exact (hadj (Subsingleton.elim _ _)).elim
  exact hu01 (hwalk_eq (P 0))

/-! ### Rational Ceiling Bridge and Exact Threshold Evaluation -/

/-- Rational-ceiling formulation of the multipartite lower bound: for `t ≥ 3`,
`s i + 1 ≤ ⌈(2 * k : ℚ) / (t - 1)⌉₊` for every `i : Fin (t - 1)`, and `3 ^ (∑ i, s i) + 1 ≤ m`,
the rainbow `k`-connection number of the complete `t`-partite graph with part sizes
`m, s 0, ..., s (t - 2)` is at least `4`. -/
theorem four_le_rainbowKConnectionNumber_completeMultipartiteGraph_ceil {k t m : ℕ}
    (ht : 3 ≤ t) {s : Fin (t - 1) → ℕ}
    (hs_hi : ∀ i, s i + 1 ≤ ⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊)
    (hm : 3 ^ (∑ i, s i) + 1 ≤ m) :
    (4 : ℕ∞) ≤
      (completeMultipartiteGraph
        (fun i : Fin t ↦
          Fin (if i.val = 0 then m else s ⟨i.val - 1, by omega⟩))).rainbowKConnectionNumber k :=
  four_le_rainbowKConnectionNumber_completeMultipartiteGraph ht
    (fun i ↦ by rw [← ceil_two_mul_div_pred_eq (by omega)]; exact hs_hi i) hm

/-- Upper bound for all `t ≥ 2`: `⌈2k / (t - 1)⌉` is a valid part-size threshold for `(k, t)`. -/
theorem isMultipartiteRainbowThresholdBound_ceil {k t : ℕ} (ht : 2 ≤ t) :
    IsMultipartiteRainbowThresholdBound k t ⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊ := by
  rw [ceil_two_mul_div_pred_eq ht, isMultipartiteRainbowThresholdBound_iff]
  intro n hn
  rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [multipartiteTargetColors_two]
    exact rainbowKConnectionNumber_completeMultipartiteGraph_fin_two_le_four fun i ↦ by
      have hni := hn i; omega
  · rw [multipartiteTargetColors_of_gt_two ht3]
    exact rainbowKConnectionNumber_completeMultipartiteGraph_le_three ht3 hn

/-- Existence of $f(k, t)$ for all `t ≥ 2`: `multipartiteRainbowThreshold k t ≠ ⊤`. -/
theorem multipartiteRainbowThreshold_ne_top {k t : ℕ} (ht : 2 ≤ t) :
    multipartiteRainbowThreshold k t ≠ ⊤ :=
  multipartiteRainbowThreshold_ne_top_iff.mpr
    ⟨⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊, isMultipartiteRainbowThresholdBound_ceil ht⟩

/-- Strict lower-bound obstruction: for `2 ≤ k`, `2 ≤ t`, and `r < ⌈2k / (t - 1)⌉`, there exists a
complete `t`-partite graph with all part sizes at least `max r 1` (when `1 ≤ r`, and at least `r`
in all cases) violating `IsMultipartiteRainbowThresholdBound k t r`. -/
theorem not_isMultipartiteRainbowThresholdBound_of_lt {k t r : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hr : r < ⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊) :
    ¬ IsMultipartiteRainbowThresholdBound k t r := by
  rw [ceil_two_mul_div_pred_eq ht] at hr
  rw [isMultipartiteRainbowThresholdBound_iff]
  intro hbound
  rcases eq_or_lt_of_le ht with rfl | ht3
  · let s := 2 * k - 1
    let m := 4 ^ s + 1
    have hs_ge : r ≤ s := by dsimp only [s]; omega
    have hm_ge : r ≤ m := by
      have hs_lt_pow : s < 4 ^ s := Nat.lt_pow_self (by decide : 1 < 4)
      dsimp only [m]; omega
    have hn_ge : ∀ i : Fin 2, r ≤ (if i = 0 then s else m) := fun i ↦ by
      split_ifs; exacts [hs_ge, hm_ge]
    have hle := hbound (fun i : Fin 2 ↦ if i = 0 then s else m) hn_ge
    rw [multipartiteTargetColors_two] at hle
    have hge := five_le_rainbowKConnectionNumber_completeMultipartiteGraph_fin_two
      (k := k) (s := s) (m := m) (by omega) (le_refl m)
    exact absurd (hge.trans hle) (by decide)
  · let s₀ := (2 * k + t - 2) / (t - 1) - 1
    let m := 3 ^ ((t - 1) * s₀) + 1
    have hs₀_ge : r ≤ s₀ := by dsimp only [s₀]; omega
    have hm_ge : r ≤ m := by
      have hpow : (t - 1) * s₀ < 3 ^ ((t - 1) * s₀) := Nat.lt_pow_self (by decide : 1 < 3)
      have hs₀_le_mul : s₀ ≤ (t - 1) * s₀ := Nat.le_mul_of_pos_left s₀ (by omega)
      dsimp only [m]; omega
    have hn_ge : ∀ i : Fin t, r ≤ (if i.val = 0 then m else s₀) := fun i ↦ by
      split_ifs; exacts [hm_ge, hs₀_ge]
    have hle := hbound (fun i : Fin t ↦ if i.val = 0 then m else s₀) hn_ge
    rw [multipartiteTargetColors_of_gt_two ht3] at hle
    have hge := four_le_rainbowKConnectionNumber_completeMultipartiteGraph_sub_one hk ht3
    exact absurd (hge.trans hle) (by decide)

/-- Exact evaluation of the minimum part-size threshold: for all `k ≥ 2` and `t ≥ 2`,
`multipartiteRainbowThreshold k t = ⌈(2 * k : ℚ) / (t - 1)⌉₊`. -/
theorem multipartiteRainbowThreshold_eq {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    multipartiteRainbowThreshold k t = ↑⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊ := by
  refine le_antisymm
    (isMultipartiteRainbowThresholdBound_ceil ht).multipartiteRainbowThreshold_le ?_
  rw [le_multipartiteRainbowThreshold_iff]
  intro r hr
  by_contra hlt
  exact not_isMultipartiteRainbowThresholdBound_of_lt hk ht (not_le.mp hlt) hr

/-- Integer-division form of `multipartiteRainbowThreshold_eq`: for all `k ≥ 2` and `t ≥ 2`,
`multipartiteRainbowThreshold k t = (2 * k + t - 2) / (t - 1)`. -/
theorem multipartiteRainbowThreshold_eq_natDiv {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    multipartiteRainbowThreshold k t = (((2 * k + t - 2) / (t - 1) : ℕ) : ℕ∞) := by
  rw [multipartiteRainbowThreshold_eq hk ht, ceil_two_mul_div_pred_eq ht]

/-- `IsLeast` characterization of `⌈(2 * k : ℚ) / (t - 1)⌉₊` as the minimum threshold bound in `ℕ`
for all `k ≥ 2` and `t ≥ 2`. -/
theorem isLeast_isMultipartiteRainbowThresholdBound {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    IsLeast {r : ℕ | IsMultipartiteRainbowThresholdBound k t r}
      ⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊ :=
  ⟨isMultipartiteRainbowThresholdBound_ceil ht, fun r hr ↦ by
    by_contra hlt
    exact not_isMultipartiteRainbowThresholdBound_of_lt hk ht (not_le.mp hlt) hr⟩

/-- Nonempty-parts `IsLeast` characterization: restricting exclusively to positive part-size
thresholds `1 ≤ r` and complete `t`-partite graphs with nonempty parts (`1 ≤ n i` for all `i`), the
least valid threshold for `k ≥ 2` and `t ≥ 2` is likewise `⌈(2 * k : ℚ) / (t - 1)⌉₊`. -/
theorem isLeast_pos_partSize_threshold {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    IsLeast
      {r : ℕ | 1 ≤ r ∧ ∀ n : Fin t → ℕ, (∀ i, 1 ≤ n i) → (∀ i, r ≤ n i) →
        (completeMultipartiteGraph (fun i : Fin t ↦ Fin (n i))).rainbowKConnectionNumber k ≤
          multipartiteTargetColors t}
      ⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊ := by
  refine ⟨⟨?_, fun n _ hn ↦ isMultipartiteRainbowThresholdBound_ceil ht n hn⟩, fun r ⟨hr1, hr⟩ ↦ ?_⟩
  · rw [ceil_two_mul_div_pred_eq ht, Nat.le_div_iff_mul_le (by omega)]
    omega
  · by_contra hlt
    have hlt' : r < (2 * k + t - 2) / (t - 1) := by
      rw [← ceil_two_mul_div_pred_eq ht]
      exact not_le.mp hlt
    rcases eq_or_lt_of_le ht with rfl | ht3
    · let s := 2 * k - 1
      let m := 4 ^ s + 1
      have hs_ge : r ≤ s := by dsimp only [s]; omega
      have hm_ge : r ≤ m := by
        have hs_lt_pow : s < 4 ^ s := Nat.lt_pow_self (by decide : 1 < 4)
        dsimp only [m]; omega
      have hn_ge : ∀ i : Fin 2, r ≤ (if i = 0 then s else m) := fun i ↦ by
        split_ifs; exacts [hs_ge, hm_ge]
      have hpos : ∀ i : Fin 2, 1 ≤ (if i = 0 then s else m) := fun i ↦ hr1.trans (hn_ge i)
      have hle := hr (fun i : Fin 2 ↦ if i = 0 then s else m) hpos hn_ge
      rw [multipartiteTargetColors_two] at hle
      have hge := five_le_rainbowKConnectionNumber_completeMultipartiteGraph_fin_two
        (k := k) (s := s) (m := m) (by omega) (le_refl m)
      exact absurd (hge.trans hle) (by decide)
    · let s₀ := (2 * k + t - 2) / (t - 1) - 1
      let m := 3 ^ ((t - 1) * s₀) + 1
      have hs₀_ge : r ≤ s₀ := by dsimp only [s₀]; omega
      have hm_ge : r ≤ m := by
        have hpow : (t - 1) * s₀ < 3 ^ ((t - 1) * s₀) := Nat.lt_pow_self (by decide : 1 < 3)
        have hs₀_le_mul : s₀ ≤ (t - 1) * s₀ := Nat.le_mul_of_pos_left s₀ (by omega)
        dsimp only [m]; omega
      have hn_ge : ∀ i : Fin t, r ≤ (if i.val = 0 then m else s₀) := fun i ↦ by
        split_ifs; exacts [hm_ge, hs₀_ge]
      have hpos : ∀ i : Fin t, 1 ≤ (if i.val = 0 then m else s₀) := fun i ↦ hr1.trans (hn_ge i)
      have hle := hr (fun i : Fin t ↦ if i.val = 0 then m else s₀) hpos hn_ge
      rw [multipartiteTargetColors_of_gt_two ht3] at hle
      have hge := four_le_rainbowKConnectionNumber_completeMultipartiteGraph_sub_one hk ht3
      exact absurd (hge.trans hle) (by decide)

/-! ### Concrete Intended-Domain Specializations and Joint Witness Checks -/

/-- Bipartite specialization (`k = 2, t = 2`): `multipartiteRainbowThreshold 2 2 = 4`. -/
theorem multipartiteRainbowThreshold_two_two :
    multipartiteRainbowThreshold 2 2 = 4 := by
  rw [multipartiteRainbowThreshold_eq_natDiv (by decide) (by decide)]
  rfl

/-- Odd multipartite specialization (`k = 3, t = 3`): `multipartiteRainbowThreshold 3 3 = 3`. -/
theorem multipartiteRainbowThreshold_three_three :
    multipartiteRainbowThreshold 3 3 = 3 := by
  rw [multipartiteRainbowThreshold_eq_natDiv (by decide) (by decide)]
  rfl

/-- Even multipartite specialization (`k = 2, t = 4`): `multipartiteRainbowThreshold 2 4 = 2`. -/
theorem multipartiteRainbowThreshold_two_four :
    multipartiteRainbowThreshold 2 4 = 2 := by
  rw [multipartiteRainbowThreshold_eq_natDiv (by decide) (by decide)]
  rfl

/-- Concrete application chaining $K_{2, 4, 16}$ (`rc₂ = 2`) with part-size increment preservation
to obtain $\mathrm{rc}_2(K_{3, 5, 16}) = 2$. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_three_five_sixteen :
    (completeMultipartiteGraph ![Fin 3, Fin 5, Fin 16]).rainbowKConnectionNumber 2 = 2 := by
  have hbase :
      (completeMultipartiteGraph
        (fun i : Fin 3 ↦ Fin (![2, 4, 16] i))).rainbowKConnectionNumber 2 = 2 := by
    have hfun : (fun i : Fin 3 ↦ Fin (![2, 4, 16] i)) = ![Fin 2, Fin 4, Fin 16] := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact rainbowKConnectionNumber_completeMultipartiteGraph_two_four_sixteen
  have hstep :=
    rainbowKConnectionNumber_completeMultipartiteGraph_add_one_add_one (by decide : 3 ≤ 3)
      ![2, 4, 16] hbase
  have htarget :
      (fun i : Fin 3 ↦ Fin (![2, 4, 16] i + if i.val = 0 ∨ i.val = 1 then 1 else 0)) =
        ![Fin 3, Fin 5, Fin 16] := by
    funext i; fin_cases i <;> rfl
  rwa [htarget] at hstep

end Papers.arxiv_2210_12291
