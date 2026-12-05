module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v1), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs
import Papers.arxiv_2202_12394.BasicConcepts
import Papers.arxiv_2202_12394.OctagonProcedure
import Papers.arxiv_2202_12394.IterativeConstructionBase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sections 5 and 6 (Part II): General $N$-Square Iterated Geometric Construction

Formalizes the general $N$-square iterated geometric construction (`gauss.tex` Sections 5–6,
Eq. (25) / `\label{qnQ}` and Eq. (31)) of Dmitri Martila and Stefan Groote, *Evaluation of the
Gauss integral* (`arXiv:2202.12394v1`, *Stats* 2022, 5(2), 538–545), under standard Lean axioms:

- For ALL $N \ge 1$ and $1 \le n \le N$, exact disk inclusions
  `integrationDisk_subset_iteratedSquareRegion` and `iteratedSquareRegion_subset_integrationDisk`,
  exact inclusion-exclusion sum `sum_iteratedSquareProb`, and unconditional canonical effective
  widths `iteratedSquareWidths_spec` with binary ($N = 2^p$) and ternary ($N = 3^p$)
  specializations (`binaryIteratedWidths_spec`, `ternaryIteratedWidths_spec`).
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal

/-! ### General $N$-square iterated geometric construction ($N \ge 1$, $N = 2^p$, $N = 3^p$) -/

private theorem angle_partitionKMax_nonneg' (N n : ℕ) :
    0 ≤ Real.pi * (n : ℝ) / (4 * (N : ℝ)) := by positivity

private theorem cos_sub_int_mul_pi_div_two (α : ℝ) (k : ℤ) :
    Real.cos (α - (k : ℝ) * (Real.pi / 2)) =
      if k % 4 = 0 then Real.cos α
      else if k % 4 = 1 then Real.sin α
      else if k % 4 = 2 then -Real.cos α
      else -Real.sin α := by
  have hk_eq : k = k % 4 + 4 * (k / 4) := by omega
  have hper : α - (k : ℝ) * (Real.pi / 2) =
      α - ((k % 4 : ℤ) : ℝ) * (Real.pi / 2) - ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have : (k : ℝ) = ((k % 4 : ℤ) : ℝ) + 4 * ((k / 4 : ℤ) : ℝ) := by exact_mod_cast hk_eq
    rw [this]; ring
  rw [hper, Real.cos_sub_int_mul_two_pi]
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> norm_num
  · rw [show α - Real.pi / 2 = -(Real.pi / 2 - α) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  · rw [show α - 2 * (Real.pi / 2) = α - Real.pi by ring, Real.cos_sub_pi]
  · rw [show α - 3 * (Real.pi / 2) = α + Real.pi / 2 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_add_pi_div_two]

private theorem mem_rotatedSquare_iff_forall_int {θ r φ t : ℝ} (_hr : 0 ≤ r) (_ht : 0 ≤ t) :
    (r * Real.cos φ, r * Real.sin φ) ∈ rotatedSquare θ t ↔
      ∀ k : ℤ, |r * Real.cos (φ - θ - (k : ℝ) * (Real.pi / 2))| ≤ t := by
  rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_polar, mem_integrationSquare_iff,
    ← abs_le, ← abs_le]
  have harg : φ + -θ = φ - θ := by ring
  rw [harg]
  constructor
  · rintro ⟨hc, hs⟩ k
    rw [cos_sub_int_mul_pi_div_two]
    dsimp only at hc hs
    split_ifs <;> try rw [mul_neg, abs_neg]
    all_goals first | exact hc | exact hs
  · intro hk
    have h0 := hk 0; simp only [Int.cast_zero, zero_mul, sub_zero] at h0
    have h1 := hk 1
    rw [cos_sub_int_mul_pi_div_two] at h1
    simp only [show (1 : ℤ) % 4 = 1 by decide, ↓reduceIte] at h1
    exact ⟨h0, h1⟩

private theorem exists_int_abs_sub_mul_pi_div_two_le (α : ℝ) :
    ∃ k : ℤ, |α - (k : ℝ) * (Real.pi / 2)| ≤ Real.pi / 4 := by
  set s : ℝ := Real.pi / 2
  have hs : 0 < s := by positivity
  refine ⟨⌊α / s + 1 / 2⌋, ?_⟩
  have h1 := Int.floor_le (α / s + 1 / 2)
  have h2 := Int.lt_floor_add_one (α / s + 1 / 2)
  have hlo : -(1 / 2 : ℝ) * s ≤ (α / s - (⌊α / s + 1 / 2⌋ : ℝ)) * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  have hhi : (α / s - (⌊α / s + 1 / 2⌋ : ℝ)) * s ≤ (1 / 2 : ℝ) * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  rw [sub_mul, div_mul_cancel₀ _ hs.ne'] at hlo hhi
  exact abs_le.mpr ⟨by dsimp only [s] at *; linarith, by dsimp only [s] at *; linarith⟩

private theorem abs_sin_le_cos_of_abs_le_pi_div_four {u : ℝ} (hu : |u| ≤ Real.pi / 4) :
    |Real.sin u| ≤ Real.cos u := by
  have hsin_abs : |Real.sin u| = Real.sin |u| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [abs_of_nonneg hu0, Real.pi_pos]))]
    · rw [abs_of_nonpos hu0, show |Real.sin u| = |Real.sin (-u)| by rw [Real.sin_neg, abs_neg],
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hu0)
          (by linarith [abs_of_nonpos hu0, Real.pi_pos]))]
  have h1 : Real.sin |u| ≤ Real.sin (Real.pi / 4) :=
    Real.monotoneOn_sin ⟨by linarith [abs_nonneg u, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu
  have h2 : Real.cos (Real.pi / 4) ≤ Real.cos |u| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [Real.pi_pos]) hu
  rw [hsin_abs]; rw [Real.cos_abs] at h2
  linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]

private theorem open_interval_int_card_le (a : ℝ) (k : ℕ)
    (S : Finset ℤ) (hS : ∀ q ∈ S, a < (q : ℝ) ∧ (q : ℝ) < a + (k : ℝ)) : S.card ≤ k := by
  set q₀ : ℤ := ⌊a⌋ + 1
  have hsub : S ⊆ Finset.Ico q₀ (q₀ + (k : ℤ)) := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := hS q hq
    rw [Finset.mem_Ico]
    have hq_ge : q₀ ≤ q := by
      have hlt : (⌊a⌋ : ℝ) < (q : ℝ) := by linarith [Int.floor_le a]
      have hltZ : ⌊a⌋ < q := Int.cast_lt.mp hlt
      dsimp only [q₀]; omega
    have hq_lt : q < q₀ + (k : ℤ) := by
      have hlt : (q : ℝ) < ((q₀ + (k : ℤ) : ℤ) : ℝ) := by
        dsimp only [q₀]; push_cast; linarith [Int.lt_floor_add_one a]
      exact Int.cast_lt.mp hlt
    exact ⟨hq_ge, hq_lt⟩
  have hcard := Finset.card_le_card hsub
  simpa [Int.card_Ico, q₀] using hcard

private theorem r_sq_le_iff_r_le' {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) : r ^ 2 ≤ R ^ 2 ↔ r ≤ R := by
  rw [sq_le_sq, abs_of_nonneg hr, abs_of_nonneg hR]

/-- For arbitrary $N \ge 1$ and $1 \le n \le N$, the disk of radius $t \cdot k_n^{\min}(N)$ is
contained in the $n$-th order-statistic region `iteratedSquareRegion N n t`. -/
theorem integrationDisk_subset_iteratedSquareRegion {N n : ℕ} (hN : 0 < N) (hn1 : 1 ≤ n)
    (hnN : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    integrationDisk (t * partitionKMin N n) ⊆ iteratedSquareRegion N n t := by
  classical
  intro p hp
  obtain ⟨r, φ, hr, hr_sq, rfl⟩ := exists_polar_rep p
  have hK_pos : 0 < Real.cos (Real.pi * ((n - 1 : ℕ) : ℝ) / (4 * (N : ℝ))) :=
    cos_angle_partitionKMax_pos hN (Nat.sub_le n 1 |>.trans hnN)
  have hp_r : r * Real.cos (Real.pi * ((n - 1 : ℕ) : ℝ) / (4 * (N : ℝ))) ≤ t := by
    rw [mem_integrationDisk_iff, ← hr_sq, partitionKMin_def,
      r_sq_le_iff_r_le' hr (mul_nonneg ht (inv_nonneg.mpr hK_pos.le)),
      ← div_eq_mul_inv, le_div_iff₀ hK_pos] at hp
    exact hp
  set s : ℝ := Real.pi / (2 * (N : ℝ))
  have hs_pos : 0 < s := by positivity
  set α : ℝ := Real.pi * ((n - 1 : ℕ) : ℝ) / (4 * (N : ℝ))
  have hα_nn : 0 ≤ α := by positivity
  have hα_le : α ≤ Real.pi / 4 :=
    angle_partitionKMax_le_pi_div_four hN (Nat.sub_le n 1 |>.trans hnN)
  have hα_eq : α = (((n - 1 : ℕ) : ℝ) / 2) * s := by dsimp only [α, s]; ring
  set B : Finset ℕ := (Finset.range N).filter fun m : ℕ ↦
    ∃ k : ℤ, |φ - ((m : ℝ) + (k : ℝ) * (N : ℝ)) * s| < α
  have hB_inj : ∀ m ∈ B, ∃! k : ℤ, |φ - ((m : ℝ) + (k : ℝ) * (N : ℝ)) * s| < α := by
    intro m hm
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hm).2
    refine ⟨k, hk, fun k' hk' ↦ ?_⟩
    by_contra hne
    have hkne : k - k' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hdiff_ge : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdiff_s : Real.pi / 2 ≤ |((k - k' : ℤ) : ℝ) * (N : ℝ) * s| := by
      have : ((k - k' : ℤ) : ℝ) * (N : ℝ) * s = ((k - k' : ℤ) : ℝ) * (Real.pi / 2) := by
        dsimp only [s]; field_simp [hN_pos.ne']
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]; nlinarith
    have htri : |((k - k' : ℤ) : ℝ) * (N : ℝ) * s| ≤
        |φ - ((m : ℝ) + (k' : ℝ) * (N : ℝ)) * s| + |φ - ((m : ℝ) + (k : ℝ) * (N : ℝ)) * s| := by
      have : ((k - k' : ℤ) : ℝ) * (N : ℝ) * s =
          (φ - ((m : ℝ) + (k' : ℝ) * (N : ℝ)) * s) - (φ - ((m : ℝ) + (k : ℝ) * (N : ℝ)) * s) := by
        push_cast; ring
      rw [this]; exact abs_sub _ _
    linarith [hα_le]
  choose k_of hk_of using fun m (hm : m ∈ B) ↦ (Finset.mem_filter.mp hm).2
  set qMap : ℕ → ℤ := fun m ↦ if hm : m ∈ B then (m : ℤ) + k_of m hm * (N : ℤ) else 0
  have hqMap_inj : Set.InjOn qMap B := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only [qMap] at heq
    rw [Finset.mem_coe] at hm₁ hm₂
    simp only [hm₁, hm₂, ↓reduceDIte] at heq
    have hm1_lt : (m₁ : ℤ) < (N : ℤ) :=
      Int.ofNat_lt.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1)
    have hm2_lt : (m₂ : ℤ) < (N : ℤ) :=
      Int.ofNat_lt.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1)
    have hmod : ((m₁ : ℤ) + k_of m₁ hm₁ * (N : ℤ)) % (N : ℤ) =
        ((m₂ : ℤ) + k_of m₂ hm₂ * (N : ℤ)) % (N : ℤ) := congr_arg (· % (N : ℤ)) heq
    rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg m₁) hm1_lt,
      Int.emod_eq_of_lt (Int.natCast_nonneg m₂) hm2_lt] at hmod
    exact Int.ofNat.inj hmod
  set Q : Finset ℤ := B.image qMap
  have hQ_card : Q.card = B.card := Finset.card_image_of_injOn hqMap_inj
  have hQ_bound : Q.card ≤ n - 1 := by
    refine open_interval_int_card_le (φ / s - ((n - 1 : ℕ) : ℝ) / 2) (n - 1) Q ?_
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [qMap]; simp only [hm, ↓reduceDIte]
    have habs := hk_of m hm
    push_cast; rw [hα_eq] at habs; obtain ⟨h1, h2⟩ := abs_lt.mp habs
    have h1' : -(((n - 1 : ℕ) : ℝ) / 2) < φ / s - ((m : ℝ) + (k_of m hm : ℝ) * (N : ℝ)) := by
      rw [← mul_lt_mul_iff_left₀ hs_pos, sub_mul, div_mul_cancel₀ _ hs_pos.ne']; linarith
    have h2' : φ / s - ((m : ℝ) + (k_of m hm : ℝ) * (N : ℝ)) < ((n - 1 : ℕ) : ℝ) / 2 := by
      rw [← mul_lt_mul_iff_left₀ hs_pos, sub_mul, div_mul_cancel₀ _ hs_pos.ne']; linarith
    constructor <;> linarith
  have hB_le : B.card ≤ n - 1 := hQ_card ▸ hQ_bound
  have hgood_sub : Finset.range N \ B ⊆
      (Finset.range N).filter fun m : ℕ ↦
        (r * Real.cos φ, r * Real.sin φ) ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t := by
    intro m hm
    rw [Finset.mem_sdiff] at hm; rw [Finset.mem_filter]; refine ⟨hm.1, ?_⟩
    rw [mem_rotatedSquare_iff_forall_int hr ht]
    have hθ : (m : ℝ) * Real.pi / (2 * (N : ℝ)) = (m : ℝ) * s := by dsimp only [s]; ring
    rw [hθ]
    obtain ⟨k₀, hk₀⟩ := exists_int_abs_sub_mul_pi_div_two_le (φ - (m : ℝ) * s)
    set u : ℝ := φ - (m : ℝ) * s - (k₀ : ℝ) * (Real.pi / 2)
    have hu_eq : u = φ - ((m : ℝ) + (k₀ : ℝ) * (N : ℝ)) * s := by
      have hNs : (N : ℝ) * s = Real.pi / 2 := by
        dsimp only [s]; field_simp [(Nat.cast_pos.mpr hN).ne']
      dsimp only [u]; rw [add_mul, mul_assoc, hNs]; ring
    have hu_le : |u| ≤ Real.pi / 4 := hk₀
    have hu_ge : α ≤ |u| := by
      by_contra hlt; push Not at hlt; apply hm.2; rw [Finset.mem_filter]
      exact ⟨hm.1, ⟨k₀, hu_eq ▸ hlt⟩⟩
    have hcos_le : Real.cos u ≤ Real.cos α := by
      rw [← Real.cos_abs u]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hα_nn (by linarith [Real.pi_pos]) hu_ge
    have hcos_bnd : r * |Real.cos u| ≤ t := by
      have hcu_nn : 0 ≤ Real.cos u :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp hu_le, Real.pi_pos],
          by linarith [abs_le.mp hu_le, Real.pi_pos]⟩
      rw [abs_of_nonneg hcu_nn]
      exact (mul_le_mul_of_nonneg_left hcos_le hr).trans hp_r
    have hsin_bnd : r * |Real.sin u| ≤ t :=
      (mul_le_mul_of_nonneg_left (abs_sin_le_cos_of_abs_le_pi_div_four hu_le) hr).trans
        ((mul_le_mul_of_nonneg_left hcos_le hr).trans hp_r)
    intro k
    have hshift : φ - (m : ℝ) * s - (k : ℝ) * (Real.pi / 2) =
        u - ((k - k₀ : ℤ) : ℝ) * (Real.pi / 2) := by
      dsimp only [u]; push_cast; ring
    rw [hshift, cos_sub_int_mul_pi_div_two, abs_mul, abs_of_nonneg hr]
    split_ifs <;> try rw [abs_neg]
    all_goals first | exact hcos_bnd | exact hsin_bnd
  rw [iteratedSquareRegion_def, Set.mem_ofPred_eq]
  have hcard_sdiff : N - B.card ≤ (Finset.range N \ B).card := by
    rw [Finset.card_sdiff]
    have : (B ∩ Finset.range N).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_range]; omega
  have hcard_ge : N - n + 1 ≤ (Finset.range N \ B).card := by omega
  refine hcard_ge.trans (Finset.card_le_card ?_)
  convert hgood_sub

/-- For arbitrary $N \ge 1$ and $1 \le n \le N$, `iteratedSquareRegion N n t` is contained in the
disk of radius $t \cdot k_n^{\max}(N)$. -/
theorem iteratedSquareRegion_subset_integrationDisk {N n : ℕ} (hN : 0 < N) (hn1 : 1 ≤ n)
    (hnN : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    iteratedSquareRegion N n t ⊆ integrationDisk (t * partitionKMax N n) := by
  classical
  intro p hp
  obtain ⟨r, φ, hr, hr_sq, rfl⟩ := exists_polar_rep p
  have hK_pos : 0 < Real.cos (Real.pi * (n : ℝ) / (4 * (N : ℝ))) :=
    cos_angle_partitionKMax_pos hN hnN
  by_contra hnot
  rw [mem_integrationDisk_iff, ← hr_sq, partitionKMax_def,
    r_sq_le_iff_r_le' hr (mul_nonneg ht (inv_nonneg.mpr hK_pos.le)), not_le,
    ← div_eq_mul_inv, div_lt_iff₀ hK_pos] at hnot
  set s : ℝ := Real.pi / (2 * (N : ℝ))
  have hs_pos : 0 < s := by positivity
  set β : ℝ := Real.pi * (n : ℝ) / (4 * (N : ℝ))
  set q₀ : ℤ := ⌊φ / s - (n : ℝ) / 2⌋ + 1
  set qFn : ℕ → ℤ := fun j ↦ q₀ + (j : ℤ)
  set mFn : ℕ → ℕ := fun j ↦ (qFn j % (N : ℤ)).toNat
  have hN_posZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hmFn_mem : ∀ j ∈ Finset.range n, mFn j ∈ Finset.range N := by
    intro j _; rw [Finset.mem_range]; dsimp only [mFn]
    have hlt := Int.emod_lt_of_pos (qFn j) hN_posZ
    have hnn := Int.emod_nonneg (qFn j) hN_posZ.ne'; omega
  have hmFn_inj : Set.InjOn mFn (Finset.range n) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only [mFn] at heq
    have hnn1 := Int.emod_nonneg (qFn j₁) hN_posZ.ne'
    have hnn2 := Int.emod_nonneg (qFn j₂) hN_posZ.ne'
    have hmod : qFn j₁ % (N : ℤ) = qFn j₂ % (N : ℤ) := by omega
    have hdiv : ((j₁ : ℤ) - (j₂ : ℤ)) % (N : ℤ) = 0 := by
      have : (j₁ : ℤ) - (j₂ : ℤ) = qFn j₁ - qFn j₂ := by dsimp only [qFn]; ring
      rw [this, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hdiv
    have habs : |(j₁ : ℤ) - (j₂ : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · omega
    · exfalso
      have h1 : (N : ℤ) ≤ (N : ℤ) * |c| :=
        le_mul_of_one_le_right hN_posZ.le (Int.one_le_abs hc0)
      have h2 : |(j₁ : ℤ) - (j₂ : ℤ)| = (N : ℤ) * |c| := by rw [hc, abs_mul, abs_of_pos hN_posZ]
      omega
  set B : Finset ℕ := (Finset.range n).image mFn
  have hB_card : B.card = n := (Finset.card_image_of_injOn hmFn_inj).trans (Finset.card_range n)
  have hB_sub : B ⊆ Finset.range N := by
    intro m hm; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm; exact hmFn_mem j hj
  have hB_out : ∀ m ∈ B,
      ¬ ((r * Real.cos φ, r * Real.sin φ) ∈
        rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm; rw [Finset.mem_range] at hj
    have hq_lo : φ / s - (n : ℝ) / 2 < (qFn j : ℝ) := by
      have : φ / s - (n : ℝ) / 2 < (q₀ : ℝ) := by
        dsimp only [q₀]; push_cast; exact Int.lt_floor_add_one _
      dsimp only [qFn]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hq_hi : (qFn j : ℝ) ≤ φ / s + (n : ℝ) / 2 := by
      have h0 : (q₀ : ℝ) ≤ φ / s - (n : ℝ) / 2 + 1 := by
        dsimp only [q₀]; push_cast; linarith [Int.floor_le (φ / s - (n : ℝ) / 2)]
      have hj1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
        exact_mod_cast Int.le_sub_one_of_lt (Int.ofNat_lt.mpr hj)
      dsimp only [qFn]; push_cast; linarith
    have habs_q : |φ - (qFn j : ℝ) * s| ≤ β := by
      have hβ_eq : β = ((n : ℝ) / 2) * s := by dsimp only [β, s]; ring
      rw [hβ_eq]; refine abs_le.mpr ⟨?_, ?_⟩
      · have hmul :=
          mul_le_mul_of_nonneg_right (by linarith : (qFn j : ℝ) - φ / s ≤ (n : ℝ) / 2) hs_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hs_pos.ne'] at hmul; linarith
      · have hmul :=
          mul_le_mul_of_nonneg_right (by linarith : -((n : ℝ) / 2) ≤ (qFn j : ℝ) - φ / s) hs_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hs_pos.ne'] at hmul; linarith
    set k : ℤ := qFn j / (N : ℤ)
    have hqm : (qFn j : ℝ) = (mFn j : ℝ) + (k : ℝ) * (N : ℝ) := by
      have hdiv := Int.emod_add_mul_ediv (qFn j) (N : ℤ)
      have hnn := Int.emod_nonneg (qFn j) hN_posZ.ne'
      have hcast : ((mFn j : ℤ) : ℝ) = ((qFn j % (N : ℤ) : ℤ) : ℝ) := by
        congr 1; dsimp only [mFn]; exact Int.toNat_of_nonneg hnn
      have : (qFn j : ℝ) = ((qFn j % (N : ℤ) : ℤ) : ℝ) + ((N : ℤ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hdiv.symm
      rw [← hcast] at this; push_cast at this; linarith
    have hcos_ge : Real.cos β ≤ Real.cos (φ - (mFn j : ℝ) * Real.pi / (2 * (N : ℝ)) -
        (k : ℝ) * (Real.pi / 2)) := by
      have harg : φ - (mFn j : ℝ) * Real.pi / (2 * (N : ℝ)) - (k : ℝ) * (Real.pi / 2) =
          φ - (qFn j : ℝ) * s := by
        have hNs : (N : ℝ) * s = Real.pi / 2 := by
          dsimp only [s]; field_simp [(Nat.cast_pos.mpr hN).ne']
        rw [hqm, add_mul, mul_assoc, hNs]; dsimp only [s]; ring
      rw [harg, ← Real.cos_abs (φ - (qFn j : ℝ) * s)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [angle_partitionKMax_le_pi_div_four hN hnN, Real.pi_pos]) habs_q
    rw [mem_rotatedSquare_iff_forall_int hr ht]; push Not
    refine ⟨k, ?_⟩
    have hprod : t < r * Real.cos (φ - (mFn j : ℝ) * Real.pi / (2 * (N : ℝ)) -
        (k : ℝ) * (Real.pi / 2)) :=
      hnot.trans_le (mul_le_mul_of_nonneg_left hcos_ge hr)
    exact hprod.trans_le (le_abs_self _)
  rw [iteratedSquareRegion_def, Set.mem_ofPred_eq] at hp
  set F := (Finset.range N).filter fun m : ℕ ↦
    (r * Real.cos φ, r * Real.sin φ) ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t
  have hdisj : Disjoint F B := by
    rw [Finset.disjoint_left]; intro m hmF hmB
    exact hB_out m hmB (Finset.mem_filter.mp hmF).2
  have hunion : F ∪ B ⊆ Finset.range N := Finset.union_subset (Finset.filter_subset _ _) hB_sub
  have hcards := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hB_card] at hcards
  change N - n + 1 ≤ F.card at hp
  omega

private theorem iteratedSquareRegion_measurable {N n : ℕ} (t : ℝ) :
    MeasurableSet (iteratedSquareRegion N n t) := by
  classical
  rw [iteratedSquareRegion_def]
  have heq : {p : ℝ × ℝ | N - n + 1 ≤
      ((Finset.range N).filter fun (m : ℕ) ↦
        p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).card} =
      ⋃ S ∈ (Finset.range N).powersetCard (N - n + 1),
        ⋂ m ∈ S, rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_powersetCard,
      exists_prop]
    constructor
    · intro h
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq h
      exact ⟨S, ⟨hS_sub.trans (Finset.filter_subset _ _), hS_card⟩,
        fun m hm ↦ (Finset.mem_filter.mp (hS_sub hm)).2⟩
    · rintro ⟨S, ⟨hS_sub, hS_card⟩, hS_mem⟩
      exact hS_card ▸ Finset.card_le_card fun m hm ↦ Finset.mem_filter.mpr ⟨hS_sub hm, hS_mem m hm⟩
  change MeasurableSet {p : ℝ × ℝ | N - n + 1 ≤
      ((Finset.range N).filter fun (m : ℕ) ↦
        p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).card}
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun S _ ↦
    Finset.measurableSet_biInter _ fun m _ ↦ measurableSet_rotatedSquare _ t

/-- General $N$-square inclusion-exclusion identity:
$\sum_{n=1}^N \mathrm{iteratedSquareProb}(N, n, t) = N P^2(t)$ for all $N \ge 1$ and $t \ge 0$
(`gauss.tex` Sections 5–6). -/
theorem sum_iteratedSquareProb {N : ℕ} (_hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∑ n ∈ Finset.Icc 1 N, iteratedSquareProb N n t = (N : ℝ) * gaussProb t ^ 2 := by
  classical
  have hmeas_rot : ∀ m : ℕ, MeasurableSet (rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t) :=
    fun m ↦ measurableSet_rotatedSquare _ t
  have hind : ∀ p : ℝ × ℝ,
      ∑ n ∈ Finset.Icc 1 N, (iteratedSquareRegion N n t).indicator gaussDensity2D p =
        ∑ m ∈ Finset.range N, (rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).indicator
          gaussDensity2D p := by
    intro p
    set c : ℕ := ((Finset.range N).filter fun m : ℕ ↦
      p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).card
    have hc_le : c ≤ N := (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
    have hL : ∑ n ∈ Finset.Icc 1 N, (iteratedSquareRegion N n t).indicator gaussDensity2D p =
        (c : ℝ) * gaussDensity2D p := by
      have heq : ∑ n ∈ Finset.Icc 1 N, (iteratedSquareRegion N n t).indicator gaussDensity2D p =
          ∑ n ∈ Finset.Icc 1 N, if N - c + 1 ≤ n then gaussDensity2D p else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Icc] at hn
        rw [Set.indicator_apply, iteratedSquareRegion_def, Set.mem_ofPred_eq]
        have hiff : N - n + 1 ≤ c ↔ N - c + 1 ≤ n := by omega
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · rfl
      rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.Icc 1 N).filter (fun n ↦ N - c + 1 ≤ n) =
          Finset.Icc (N - c + 1) N := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Nat.card_Icc]
      congr 1; norm_cast; omega
    have hR : ∑ m ∈ Finset.range N, (rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).indicator
        gaussDensity2D p = (c : ℝ) * gaussDensity2D p := by
      simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hL, hR]
  have hint_L :
      (∫ p, ∑ n ∈ Finset.Icc 1 N, (iteratedSquareRegion N n t).indicator gaussDensity2D p) =
        ∑ n ∈ Finset.Icc 1 N, iteratedSquareProb N n t := by
    rw [integral_finsetSum _ fun n _ ↦
      integrable_gaussDensity2D.indicator (iteratedSquareRegion_measurable t)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_indicator (iteratedSquareRegion_measurable t), iteratedSquareProb_def]
  have hint_R :
      (∫ p, ∑ m ∈ Finset.range N,
          (rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).indicator gaussDensity2D p) =
        (N : ℝ) * gaussProb t ^ 2 := by
    rw [integral_finsetSum _ fun m _ ↦ integrable_gaussDensity2D.indicator (hmeas_rot m)]
    have hterm : ∀ m ∈ Finset.range N,
        (∫ p, (rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).indicator gaussDensity2D p) =
          gaussProb t ^ 2 := fun m _ ↦ by
      rw [integral_indicator (hmeas_rot m), setIntegral_rotatedSquare_gaussDensity2D _ ht]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hint_L, ← hint_R]
  congr 1; ext p; exact hind p

private theorem setIntegral_iteratedSquare_strict {N n : ℕ} (hN : 0 < N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {t : ℝ} (ht : 0 < t) :
    diskIntegralSq (t * partitionKMin N n) < iteratedSquareProb N n t ∧
      iteratedSquareProb N n t < diskIntegralSq (t * partitionKMax N n) := by
  classical
  have hk_min_pos : 0 < partitionKMin N n :=
    lt_of_lt_of_le zero_lt_one (one_le_partitionKMin hN hnN)
  have hk_max_pos : 0 < partitionKMax N n :=
    hk_min_pos.trans (partitionKMin_lt_partitionKMax hN hn1 hnN)
  set s : ℝ := Real.pi / (2 * (N : ℝ))
  have hs_pos : 0 < s := by positivity
  set φ₀ : ℝ := (2 * (n : ℝ) - 1) * Real.pi / (8 * (N : ℝ))
  have hφ₀_nn : 0 < φ₀ := by
    have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hnum : 0 < (2 * (n : ℝ) - 1) * Real.pi := by nlinarith [Real.pi_pos]
    exact div_pos hnum (by positivity)
  have hφ₀_lt : φ₀ < Real.pi / 4 := by
    have hn_r : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only [φ₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  set r₀ : ℝ := t / Real.cos φ₀
  have hcos_φ₀_pos : 0 < Real.cos φ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hα_lt : Real.pi * ((n - 1 : ℕ) : ℝ) / (4 * (N : ℝ)) < φ₀ := by
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [hn_cast]; dsimp only [φ₀]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  have hφ₀_lt_β : φ₀ < Real.pi * (n : ℝ) / (4 * (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only [φ₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  have hkmin_lt : t * partitionKMin N n < r₀ := by
    rw [partitionKMin_def, ← div_eq_mul_inv]
    refine div_lt_div_of_pos_left ht hcos_φ₀_pos ?_
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨hφ₀_nn.le, by linarith [Real.pi_pos]⟩ hα_lt
  have hr₀_lt : r₀ < t * partitionKMax N n := by
    rw [partitionKMax_def, ← div_eq_mul_inv]
    refine div_lt_div_of_pos_left ht (cos_angle_partitionKMax_pos hN hnN) ?_
    exact Real.strictAntiOn_cos ⟨hφ₀_nn.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [angle_partitionKMax_le_pi_div_four hN hnN, Real.pi_pos]⟩
      hφ₀_lt_β
  have hopen_ball_sdiff : ∀ (A B : Set (ℝ × ℝ)) (hAB : A ⊆ B)
      (hA : MeasurableSet A) (hB : MeasurableSet B) (q : ℝ × ℝ)
      (U : Set (ℝ × ℝ)) (hUo : IsOpen U) (hqU : q ∈ U) (hUB : U ⊆ B \ A),
      (∫ p in A, gaussDensity2D p) < ∫ p in B, gaussDensity2D p := by
    intro A B hAB hA hB q U hUo hqU hUB
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo q hqU
    set δ : ℝ := ε / 2
    have hδ_eq : δ = ε / 2 := rfl
    have hδ : 0 < δ := half_pos hε
    have hbox : Set.Ioo (q.1 - δ) (q.1 + δ) ×ˢ Set.Ioo (q.2 - δ) (q.2 + δ) ⊆ U := by
      intro x hx; apply hball; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hx1 : -ε < x.1 - q.1 ∧ x.1 - q.1 < ε :=
        ⟨by linarith [hx.1.1, hδ_eq], by linarith [hx.1.2, hδ_eq]⟩
      have hx2 : -ε < x.2 - q.2 ∧ x.2 - q.2 < ε :=
        ⟨by linarith [hx.2.1, hδ_eq], by linarith [hx.2.2, hδ_eq]⟩
      exact ⟨by rw [Real.dist_eq, abs_lt]; exact hx1, by rw [Real.dist_eq, abs_lt]; exact hx2⟩
    exact setIntegral_lt_of_openBox_subset_sdiff hAB hA hB (by linarith) (by linarith)
      (hbox.trans hUB)
  have hrot_cont : ∀ θ : ℝ, Continuous (planarRotate θ) := by
    intro θ
    have hfun : planarRotate θ = fun p : ℝ × ℝ ↦
        (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) := by
      ext q <;> rw [planarRotate_def]
    rw [hfun]
    fun_prop
  have h1 : diskIntegralSq (t * partitionKMin N n) < iteratedSquareProb N n t := by
    have hlo_disk := setIntegral_integrationDisk_gaussDensity2D
      (mul_nonneg ht.le (zero_le_one.trans (one_le_partitionKMin hN hnN)))
    rw [← hlo_disk, iteratedSquareProb_def]
    set r₁ : ℝ := (t * partitionKMin N n + r₀) / 2
    have hr₁_eq : r₁ = (t * partitionKMin N n + r₀) / 2 := rfl
    have hr₁_lo : t * partitionKMin N n < r₁ := by linarith [hr₁_eq]
    have hr₁_hi : r₁ < r₀ := by linarith [hr₁_eq]
    have hr₁_pos : 0 < r₁ := lt_trans (mul_pos ht hk_min_pos) hr₁_lo
    set q : ℝ × ℝ := (r₁ * Real.cos φ₀, r₁ * Real.sin φ₀)
    set M_good : Finset ℕ := (Finset.range N).filter fun m ↦ m = 0 ∨ n ≤ m
    have hM_good_card : N - n + 1 ≤ M_good.card := by
      have hM_eq : M_good = insert 0 (Finset.Ico n N) := by
        ext m; simp only [M_good, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_Ico]; omega
      rw [hM_eq, Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ico]
    set U : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | (t * partitionKMin N n) ^ 2 < p.1 ^ 2 + p.2 ^ 2} ∩
        ⋂ m ∈ M_good,
          {p : ℝ × ℝ | |(planarRotate (-((m : ℝ) * s)) p).1| < t ∧
            |(planarRotate (-((m : ℝ) * s)) p).2| < t}
    have hU_open : IsOpen U := by
      refine IsOpen.inter (isOpen_lt continuous_const (by fun_prop)) ?_
      refine isOpen_biInter_finset fun m _ ↦ ?_
      have hcm := hrot_cont (-((m : ℝ) * s))
      exact IsOpen.inter
        (isOpen_lt (continuous_abs.comp (continuous_fst.comp hcm)) continuous_const)
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp hcm)) continuous_const)
    have hU_sub : U ⊆ iteratedSquareRegion N n t \ integrationDisk (t * partitionKMin N n) := by
      intro p hp
      refine ⟨?_, ?_⟩
      · rw [iteratedSquareRegion_def, Set.mem_ofPred_eq]
        have hM_sub : M_good ⊆ (Finset.range N).filter fun m : ℕ ↦
            p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t := by
          intro m hm; rw [Finset.mem_filter]
          refine ⟨(Finset.mem_filter.mp hm).1, ?_⟩
          have hp_m := Set.mem_iInter₂.mp hp.2 m hm
          rw [rotatedSquare_def, Set.mem_ofPred_eq, mem_integrationSquare_iff, ← abs_le, ← abs_le]
          have hθ : (m : ℝ) * Real.pi / (2 * (N : ℝ)) = (m : ℝ) * s := by dsimp only [s]; ring
          rw [hθ]; exact ⟨hp_m.1.le, hp_m.2.le⟩
        exact hM_good_card.trans (Finset.card_le_card hM_sub)
      · rw [mem_integrationDisk_iff, not_le]; exact hp.1
    have hq_in_U : q ∈ U := by
      refine ⟨?_, ?_⟩
      · have hq_sq : q.1 ^ 2 + q.2 ^ 2 = r₁ ^ 2 := by
          dsimp only [q]; linear_combination r₁ ^ 2 * Real.cos_sq_add_sin_sq φ₀
        change (t * partitionKMin N n) ^ 2 < q.1 ^ 2 + q.2 ^ 2
        rw [hq_sq]
        nlinarith [mul_nonneg ht.le (zero_le_one.trans (one_le_partitionKMin hN hnN))]
      · refine Set.mem_iInter₂.mpr fun m hm' ↦ ?_
        have hm_cases := (Finset.mem_filter.mp hm').2
        have hm_lt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm').1
        obtain ⟨k₀, hk₀⟩ := exists_int_abs_sub_mul_pi_div_two_le (φ₀ - (m : ℝ) * s)
        set u : ℝ := φ₀ - (m : ℝ) * s - (k₀ : ℝ) * (Real.pi / 2)
        have hNs : (N : ℝ) * s = Real.pi / 2 := by
          dsimp only [s]; field_simp [(Nat.cast_pos.mpr hN).ne']
        have hφ_s : φ₀ = (((2 * (n : ℝ) - 1) / 4 : ℝ)) * s := by
          dsimp only [φ₀, s]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
        have hu_eq : u = ((((2 * (n : ℝ) - 1) / 4 : ℝ)) - ((m : ℤ) + k₀ * (N : ℤ) : ℤ)) * s := by
          dsimp only [u]; rw [hφ_s]; push_cast; rw [sub_mul, add_mul, mul_assoc, hNs]; ring
        set qZ : ℤ := (m : ℤ) + k₀ * (N : ℤ)
        have hqZ_not : ¬ (1 ≤ qZ ∧ qZ ≤ (n : ℤ) - 1) := by
          rintro ⟨hq1, hq2⟩
          have hmod_eq : qZ % (N : ℤ) = (m : ℤ) := by
            dsimp only [qZ]
            rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg m)
              (Int.ofNat_lt.mpr hm_lt)]
          have hqZ_ltN : qZ < (N : ℤ) := by omega
          have hqZ_eq_m : qZ = (m : ℤ) := by
            rw [← hmod_eq, Int.emod_eq_of_lt (by omega) hqZ_ltN]
          rcases hm_cases with rfl | hmn <;> omega
        have hdist_ge : ((2 * (n : ℝ) - 1) / 4 : ℝ) ≤ |((2 * (n : ℝ) - 1) / 4 : ℝ) - (qZ : ℝ)| := by
          by_cases hq0 : qZ ≤ 0
          · have hqr : (qZ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hq0
            have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
            exact (by linarith : (2 * (n : ℝ) - 1) / 4 ≤ (2 * (n : ℝ) - 1) / 4 - qZ).trans
              (le_abs_self _)
          · have hqn : (n : ℤ) ≤ qZ := by omega
            have hqr : (n : ℝ) ≤ (qZ : ℝ) := by exact_mod_cast hqn
            have hneg := neg_le_abs ((2 * (n : ℝ) - 1) / 4 - (qZ : ℝ))
            linarith
        have hu_ge : φ₀ ≤ |u| := by
          rw [hu_eq, abs_mul, abs_of_pos hs_pos, hφ_s]
          exact mul_le_mul_of_nonneg_right hdist_ge hs_pos.le
        have hcos_le : Real.cos u ≤ Real.cos φ₀ := by
          rw [← Real.cos_abs u]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hφ₀_nn.le (by linarith [Real.pi_pos]) hu_ge
        have hr₁_cos : r₁ * Real.cos φ₀ < t := by
          have : r₀ * Real.cos φ₀ = t := div_mul_cancel₀ t hcos_φ₀_pos.ne'
          nlinarith
        have hcu_nn : 0 ≤ Real.cos u :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp hk₀, Real.pi_pos],
            by linarith [abs_le.mp hk₀, Real.pi_pos]⟩
        have hcos_bnd : r₁ * |Real.cos u| < t := by
          rw [abs_of_nonneg hcu_nn]
          exact (mul_le_mul_of_nonneg_left hcos_le hr₁_pos.le).trans_lt hr₁_cos
        have hsin_bnd : r₁ * |Real.sin u| < t :=
          (mul_le_mul_of_nonneg_left (abs_sin_le_cos_of_abs_le_pi_div_four hk₀) hr₁_pos.le).trans_lt
            ((mul_le_mul_of_nonneg_left hcos_le hr₁_pos.le).trans_lt hr₁_cos)
        have hrot_q : planarRotate (-((m : ℝ) * s)) q =
            (r₁ * Real.cos (φ₀ - (m : ℝ) * s), r₁ * Real.sin (φ₀ - (m : ℝ) * s)) := by
          dsimp only [q]; rw [planarRotate_polar]; congr 2
        have hshift0 : φ₀ - (m : ℝ) * s = u - ((-k₀ : ℤ) : ℝ) * (Real.pi / 2) := by
          dsimp only [u]; push_cast; ring
        have hrot_fst : (planarRotate (-((m : ℝ) * s)) q).1 = r₁ * Real.cos (φ₀ - (m : ℝ) * s) := by
          rw [hrot_q]
        have hrot_snd : (planarRotate (-((m : ℝ) * s)) q).2 = r₁ * Real.sin (φ₀ - (m : ℝ) * s) := by
          rw [hrot_q]
        have hcos0 : Real.cos (φ₀ - (m : ℝ) * s) =
          Real.cos (u - ((-k₀ : ℤ) : ℝ) * (Real.pi / 2)) := by
          rw [hshift0]
        have hsin0 : Real.sin (φ₀ - (m : ℝ) * s) =
            Real.cos (u - ((1 - k₀ : ℤ) : ℝ) * (Real.pi / 2)) := by
          have : φ₀ - (m : ℝ) * s - Real.pi / 2 = u - ((1 - k₀ : ℤ) : ℝ) * (Real.pi / 2) := by
            dsimp only [u]; push_cast; ring
          rw [← this, show φ₀ - (m : ℝ) * s - Real.pi / 2 =
            -(Real.pi / 2 - (φ₀ - (m : ℝ) * s)) by ring,
            Real.cos_neg, Real.cos_pi_div_two_sub]
        change |(planarRotate (-((m : ℝ) * s)) q).1| < t ∧ |(planarRotate (-((m : ℝ) * s)) q).2| < t
        rw [hrot_fst, hrot_snd, hcos0, hsin0, cos_sub_int_mul_pi_div_two u (-k₀),
          cos_sub_int_mul_pi_div_two u (1 - k₀), abs_mul, abs_of_pos hr₁_pos,
          abs_mul, abs_of_pos hr₁_pos]
        constructor <;> split_ifs <;> try rw [abs_neg]
        all_goals first | exact hcos_bnd | exact hsin_bnd
    exact hopen_ball_sdiff (integrationDisk (t * partitionKMin N n)) (iteratedSquareRegion N n t)
      (integrationDisk_subset_iteratedSquareRegion hN hn1 hnN ht.le)
      (measurableSet_integrationDisk _)
        (iteratedSquareRegion_measurable t) q U hU_open hq_in_U hU_sub
  have h2 : iteratedSquareProb N n t < diskIntegralSq (t * partitionKMax N n) := by
    have hhi_disk := setIntegral_integrationDisk_gaussDensity2D (mul_nonneg ht.le hk_max_pos.le)
    rw [iteratedSquareProb_def, ← hhi_disk]
    set r₂ : ℝ := (r₀ + t * partitionKMax N n) / 2
    have hr₂_eq : r₂ = (r₀ + t * partitionKMax N n) / 2 := rfl
    have hr₂_lo : r₀ < r₂ := by linarith [hr₂_eq]
    have hr₂_hi : r₂ < t * partitionKMax N n := by linarith [hr₂_eq]
    have hr₂_pos : 0 < r₂ := lt_trans (lt_trans (mul_pos ht hk_min_pos) hkmin_lt) hr₂_lo
    set q : ℝ × ℝ := (r₂ * Real.cos φ₀, r₂ * Real.sin φ₀)
    set U : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < (t * partitionKMax N n) ^ 2} ∩
        ⋂ m ∈ Finset.range n, {p : ℝ × ℝ | t < (planarRotate (-((m : ℝ) * s)) p).1}
    have hU_open : IsOpen U := by
      refine IsOpen.inter (isOpen_lt (by fun_prop) continuous_const) ?_
      refine isOpen_biInter_finset fun m _ ↦ ?_
      exact isOpen_lt continuous_const (continuous_fst.comp (hrot_cont (-((m : ℝ) * s))))
    have hU_sub : U ⊆ integrationDisk (t * partitionKMax N n) \ iteratedSquareRegion N n t := by
      intro p hp; refine ⟨mem_integrationDisk_iff.mpr hp.1.le, ?_⟩
      rw [iteratedSquareRegion_def, Set.mem_ofPred_eq, not_le]
      set F := (Finset.range N).filter fun m : ℕ ↦
        p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t
      have hsub_sdiff : F ⊆ Finset.range N \ Finset.range n := by
        intro m hm; rw [Finset.mem_filter] at hm; rw [Finset.mem_sdiff]
        refine ⟨hm.1, fun hmn ↦ ?_⟩
        have hp_m : t < (planarRotate (-((m : ℝ) * s)) p).1 := Set.mem_iInter₂.mp hp.2 m hmn
        have hm_in := hm.2
        rw [rotatedSquare_def, Set.mem_ofPred_eq, mem_integrationSquare_iff] at hm_in
        have hθ : (m : ℝ) * Real.pi / (2 * (N : ℝ)) = (m : ℝ) * s := by dsimp only [s]; ring
        rw [hθ] at hm_in; linarith [hm_in.1.2]
      have hcard_le : F.card ≤ (Finset.range N \ Finset.range n).card :=
        Finset.card_le_card hsub_sdiff
      rw [Finset.card_sdiff_of_subset (Finset.range_mono hnN),
        Finset.card_range, Finset.card_range] at hcard_le
      change F.card < N - n + 1
      omega
    have hq_in_U : q ∈ U := by
      refine ⟨?_, ?_⟩
      · have hq_sq : q.1 ^ 2 + q.2 ^ 2 = r₂ ^ 2 := by
          dsimp only [q]; linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq φ₀
        change q.1 ^ 2 + q.2 ^ 2 < (t * partitionKMax N n) ^ 2
        rw [hq_sq]; nlinarith [mul_nonneg ht.le hk_max_pos.le]
      · refine Set.mem_iInter₂.mpr fun m hm' ↦ ?_
        have hm_lt_n : m < n := Finset.mem_range.mp hm'
        have hφ_s : φ₀ = (((2 * (n : ℝ) - 1) / 4 : ℝ)) * s := by
          dsimp only [φ₀, s]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
        have harg : φ₀ - (m : ℝ) * s = (((2 * (n : ℝ) - 1) / 4 - (m : ℝ)) : ℝ) * s := by
          rw [hφ_s]; ring
        have hm_le : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast Nat.le_pred_of_lt hm_lt_n
        have habs_le : |φ₀ - (m : ℝ) * s| ≤ φ₀ := by
          rw [harg, abs_mul, abs_of_pos hs_pos, hφ_s]
          refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hs_pos.le <;> linarith
        have hcos_ge : Real.cos φ₀ ≤ Real.cos (φ₀ - (m : ℝ) * s) := by
          rw [← Real.cos_abs (φ₀ - (m : ℝ) * s)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) habs_le
        have hrot_fst : (planarRotate (-((m : ℝ) * s)) q).1 = r₂ * Real.cos (φ₀ - (m : ℝ) * s) := by
          dsimp only [q]; rw [planarRotate_polar]; congr 1
        change t < (planarRotate (-((m : ℝ) * s)) q).1; rw [hrot_fst]
        have hr₂_cos : t < r₂ * Real.cos φ₀ := by
          have : r₀ * Real.cos φ₀ = t := div_mul_cancel₀ t hcos_φ₀_pos.ne'
          nlinarith
        exact hr₂_cos.trans_le (mul_le_mul_of_nonneg_left hcos_ge hr₂_pos.le)
    exact hopen_ball_sdiff (iteratedSquareRegion N n t) (integrationDisk (t * partitionKMax N n))
      (iteratedSquareRegion_subset_integrationDisk hN hn1 hnN ht.le)
      (iteratedSquareRegion_measurable t)
        (measurableSet_integrationDisk _) q U hU_open hq_in_U hU_sub
  exact ⟨h1, h2⟩

/-- For all $N \ge 1$, $1 \le n \le N$, and $t \in \mathbb{R}$,
$0 \le \mathrm{iteratedSquareProb}(N, n, t) < 1$. -/
theorem iteratedSquareProb_bounds {N n : ℕ} (hN : 0 < N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (t : ℝ) :
    0 ≤ iteratedSquareProb N n t ∧ iteratedSquareProb N n t < 1 := by
  have hnn : 0 ≤ iteratedSquareProb N n t := by
    rw [iteratedSquareProb_def]
    exact setIntegral_nonneg (iteratedSquareRegion_measurable t) fun p _ ↦ gaussDensity2D_nonneg p
  refine ⟨hnn, ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · have hemp : iteratedSquareRegion N n t = ∅ := by
      classical
      ext p; simp only [iteratedSquareRegion_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      have hfilt : ((Finset.range N).filter fun m : ℕ ↦
          p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m _
        rw [rotatedSquare_eq_empty_of_neg ht]; exact Set.notMem_empty p
      rw [hfilt, Finset.card_empty]; omega
    rw [iteratedSquareProb_def, hemp, setIntegral_empty]; exact zero_lt_one
  · have hk_max_nn : 0 ≤ partitionKMax N n :=
      zero_le_one.trans ((one_le_partitionKMin hN hnN).trans
        (partitionKMin_lt_partitionKMax hN hn1 hnN).le)
    have hle := setIntegral_mono_set integrable_gaussDensity2D.integrableOn
      (Filter.Eventually.of_forall gaussDensity2D_nonneg)
      (iteratedSquareRegion_subset_integrationDisk hN hn1 hnN ht).eventuallySubset
    rw [← iteratedSquareProb_def,
      setIntegral_integrationDisk_gaussDensity2D (mul_nonneg ht hk_max_nn),
        diskIntegralSq_def] at hle
    linarith [Real.exp_pos (-(t * partitionKMax N n) ^ 2 / 2)]

/-- Unconditional general-$N$ geometric theorem (`gauss.tex` Sections 5–6, Eq. (25) / `\label{qnQ}`
and Eq. (31)): for ALL $N \ge 1$ and $t > 0$, the canonical effective widths
$k_{N,n}(t) = \mathrm{iteratedSquareWidth}\ N\ n\ t$ satisfy
$P(t) = P(k_{N,1}(t), \dots, k_{N,N}(t), t)$ AND
$k_n^{\min}(N) < k_{N,n}(t) < k_n^{\max}(N)$ for every $n \in \{1, \dots, N\}$. -/
theorem iteratedSquareWidths_spec {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    gaussProb t = gaussApprox N (fun n ↦ iteratedSquareWidth N n t) t ∧
      ∀ n ∈ Finset.Icc 1 N,
        partitionKMin N n < iteratedSquareWidth N n t ∧
          iteratedSquareWidth N n t < partitionKMax N n := by
  have hexp_eq : ∀ n ∈ Finset.Icc 1 N,
      iteratedSquareProb N n t =
        1 - Real.exp (-(iteratedSquareWidth N n t) ^ 2 * t ^ 2 / 2) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    obtain ⟨hnn, hlt1⟩ := iteratedSquareProb_bounds hN hn.1 hn.2 t
    exact prob_eq_one_sub_exp_of_width ht hnn hlt1 (iteratedSquareWidth_def N n t)
  have hsum := sum_iteratedSquareProb hN ht.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgauss_sq : gaussProb t ^ 2 = gaussApproxSq N (fun n ↦ iteratedSquareWidth N n t) t := by
    rw [gaussApproxSq_def]
    have hsum_exp : ∑ n ∈ Finset.Icc 1 N, Real.exp (-(iteratedSquareWidth N n t) ^ 2 * t ^ 2 / 2) =
        (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, iteratedSquareProb N n t := by
      calc ∑ n ∈ Finset.Icc 1 N, Real.exp (-(iteratedSquareWidth N n t) ^ 2 * t ^ 2 / 2)
          = ∑ n ∈ Finset.Icc 1 N, (1 - iteratedSquareProb N n t) :=
            Finset.sum_congr rfl fun n hn ↦ by linarith [hexp_eq n hn]
        _ = (∑ _n ∈ Finset.Icc 1 N, (1 : ℝ)) - ∑ n ∈ Finset.Icc 1 N, iteratedSquareProb N n t :=
            Finset.sum_sub_distrib (f := fun _ ↦ (1 : ℝ))
              (g := fun n ↦ iteratedSquareProb N n t)
        _ = (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, iteratedSquareProb N n t := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [hsum_exp, hsum]; field_simp [hN_pos.ne']; ring
  have hP_eq : gaussProb t = gaussApprox N (fun n ↦ iteratedSquareWidth N n t) t := by
    rw [gaussApprox_def, ← hgauss_sq, Real.sqrt_sq (gaussProb_nonneg ht.le)]
  refine ⟨hP_eq, fun n hn ↦ ?_⟩
  have hn_mem := Finset.mem_Icc.mp hn
  obtain ⟨hstrict_lo, hstrict_hi⟩ := setIntegral_iteratedSquare_strict hN hn_mem.1 hn_mem.2 ht
  have hk_eq : iteratedSquareProb N n t = diskIntegralSq (iteratedSquareWidth N n t * t) := by
    rw [hexp_eq n hn, diskIntegralSq_def]; congr 2; ring
  have hk_nn : 0 ≤ iteratedSquareWidth N n t := by rw [iteratedSquareWidth_def]; positivity
  have hkmin_nn : 0 ≤ partitionKMin N n := zero_le_one.trans (one_le_partitionKMin hN hn_mem.2)
  have hkmax_nn : 0 ≤ partitionKMax N n :=
    hkmin_nn.trans (partitionKMin_lt_partitionKMax hN hn_mem.1 hn_mem.2).le
  rw [hk_eq] at hstrict_lo hstrict_hi
  have hlt1 := lt_of_diskIntegralSq_lt (mul_nonneg ht.le hkmin_nn)
    (mul_nonneg hk_nn ht.le) hstrict_lo
  have hlt2 := lt_of_diskIntegralSq_lt (mul_nonneg hk_nn ht.le)
    (mul_nonneg ht.le hkmax_nn) hstrict_hi
  exact ⟨lt_of_mul_lt_mul_right
      (by linarith : partitionKMin N n * t < iteratedSquareWidth N n t * t) ht.le,
    lt_of_mul_lt_mul_right
      (by linarith : iteratedSquareWidth N n t * t < partitionKMax N n * t) ht.le⟩

/-- Binary specialization ($N = 2^p$, `gauss.tex` Section 5, line 287): for every $p \ge 0$ and
$t > 0$, the canonical $2^p$ iterated geometric widths satisfy
$P(t) = P(k_{2^p,1}(t), \dots, k_{2^p,2^p}(t), t)$ with
$k_{n-1}^{\mathrm{bin}}(p) < k_{2^p, n}(t) < k_n^{\mathrm{bin}}(p)$ for $1 \le n \le 2^p$. -/
theorem binaryIteratedWidths_spec (p : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussProb t = gaussApprox (2 ^ p) (fun n ↦ iteratedSquareWidth (2 ^ p) n t) t ∧
      ∀ n ∈ Finset.Icc 1 (2 ^ p),
        binaryUpperK p (n - 1) < iteratedSquareWidth (2 ^ p) n t ∧
          iteratedSquareWidth (2 ^ p) n t < binaryUpperK p n := by
  have hspec := iteratedSquareWidths_spec (by positivity : 0 < 2 ^ p) ht
  refine ⟨hspec.1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hbounds := hspec.2 n hn
  have hprev : binaryUpperK p (n - 1) = partitionKMin (2 ^ p) n := by
    rw [binaryUpperK_def, ← partitionKMin_succ (2 ^ p) (n - 1), Nat.sub_add_cancel hn1]
  rw [hprev, binaryUpperK_def]
  exact hbounds

/-- Ternary specialization ($N = 3^p$, `gauss.tex` Section 6, line 348): for every $p \ge 0$ and
$t > 0$, the canonical $3^p$ iterated geometric widths satisfy
$P(t) = P(k_{3^p,1}(t), \dots, k_{3^p,3^p}(t), t)$ with
$k_{n-1}^{\mathrm{tern}}(p) < k_{3^p, n}(t) < k_n^{\mathrm{tern}}(p)$ for $1 \le n \le 3^p$. -/
theorem ternaryIteratedWidths_spec (p : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussProb t = gaussApprox (3 ^ p) (fun n ↦ iteratedSquareWidth (3 ^ p) n t) t ∧
      ∀ n ∈ Finset.Icc 1 (3 ^ p),
        ternaryUpperK p (n - 1) < iteratedSquareWidth (3 ^ p) n t ∧
          iteratedSquareWidth (3 ^ p) n t < ternaryUpperK p n := by
  have hspec := iteratedSquareWidths_spec (by positivity : 0 < 3 ^ p) ht
  refine ⟨hspec.1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hbounds := hspec.2 n hn
  have hprev : ternaryUpperK p (n - 1) = partitionKMin (3 ^ p) n := by
    rw [ternaryUpperK_def, ← partitionKMin_succ (3 ^ p) (n - 1), Nat.sub_add_cancel hn1]
  rw [hprev, ternaryUpperK_def]
  exact hbounds

end Papers.arxiv_2202_12394
