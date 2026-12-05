module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Netillard, "Almost bi-Lipschitz
   embeddings and proper subsets of a Banach space -- An extension of a theorem by M.I.
   Ostrovskii", arXiv:2209.11828, https://arxiv.org/abs/2209.11828. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.SequenceLocalMinimality
public import Papers.arxiv_2209_11828.DyadicMap

/-!
# Main Theorem and Corollaries on Almost Bi-Lipschitz Embeddings of Proper Subsets

This module proves the main results of Section 1 and Section 3 of `arXiv:2209.11828`:

* `dyadicInterpMap_dist_upper` (Part 1 of the proof of Theorem `P872`, `main.tex:421-468`):
  the global upper bound `‖f(x) - f(y)‖ ≤ 33 ‖x - y‖ + A` across Case 1, Case 2.a, and Case 2.b.
* `dyadicInterpMap_dist_lower` (Part 2 of the proof of Theorem `P872`, `main.tex:472-508`):
  the lower compression bound `φ(‖x - y‖) r ‖x - y‖ ≤ ‖f(x) - f(y)‖` with
  `r = (η - 2) / (16 η C (1 + γ))`.
* `theorem_P872` (Theorem 1.8 / Main Theorem, `main.tex:292-295`, ):
  if `X` is crudely finitely representable in the finite-codimensional subspaces of `Y`, then
  every proper subset `M ⊆ X` almost bi-Lipschitz embeds into `Y`.
* `corollary_cof` (Corollary 3.3, `main.tex:512-514`):
  under the same hypothesis, every proper subset `M ⊆ X` almost bi-Lipschitz embeds into every
  closed finite-codimensional subspace `Z ∈ cof(Y)`.
* `example_c0_locallyMinimal`, `example_lp_locallyMinimal`, and `example_l2_locallyMinimal`
  (Examples 3.6, `main.tex:530-532`): `c_0(ℕ, 𝕜)` and `ℓ_p(ℕ, 𝕜)` (`1 ≤ p < ∞`) are locally
  minimal.
* `corollary_locallyMinimal` (Corollary 3.7, `main.tex:536-540`):
  if `Y` is infinite-dimensional and locally minimal and `X` is finitely representable in `Y`,
  then every proper subset `M ⊆ X` almost bi-Lipschitz embeds into `Y`.

## Main declarations

* `Papers.arxiv_2209_11828.dyadicInterpMap_dist_upper`
* `Papers.arxiv_2209_11828.dyadicInterpMap_dist_lower`
* `Papers.arxiv_2209_11828.theorem_P872`
* `Papers.arxiv_2209_11828.corollary_cof`
* `Papers.arxiv_2209_11828.example_c0_locallyMinimal`,
  `Papers.arxiv_2209_11828.example_lp_locallyMinimal`,
  `Papers.arxiv_2209_11828.example_l2_locallyMinimal`
* `Papers.arxiv_2209_11828.corollary_locallyMinimal`

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:421-468` (Part 1. Upper bound): `dyadicInterpMap_dist_upper`.
* `main.tex:472-508` (Part 2. Lower bound): `dyadicInterpMap_dist_lower`.
* `main.tex:292-295, 379-509` (Theorem ): `theorem_P872`.
* `main.tex:512-514` (Corollary 3.3): `corollary_cof`.
* `main.tex:530-532` (Examples 3.6): `example_c0_locallyMinimal`, `example_lp_locallyMinimal`,
  `example_l2_locallyMinimal`.
* `main.tex:536-540` (Corollary 3.7): `corollary_locallyMinimal`.

## Formalization Notes

None.
-/

open Filter Set Topology
open scoped ENNReal ZeroAtInfty

public section

namespace Papers.arxiv_2209_11828

section Part1UpperBound

private lemma norm_dyadicInterpMap_le_add_two_shell {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Set X} {fk : ℤ → X → Y}
    (hfk_norm : ∀ k : ℤ, ∀ x ∈ dyadicBall M k, ‖fk k x‖ ≤ ‖x‖ + (2 : ℝ) ^ (k + 1))
    {k : ℤ} {x : X} (hxM : x ∈ M) (hlo : (2 : ℝ) ^ k ≤ ‖x‖) (hhi : ‖x‖ ≤ (2 : ℝ) ^ (k + 1)) :
    ‖dyadicInterpMap fk x‖ ≤ ‖x‖ + 2 * (2 : ℝ) ^ (k + 1) := by
  rw [dyadicInterpMap_eq_of_mem_shell fk hlo hhi]
  obtain ⟨hw0, hw1⟩ := dyadicWeight_bounds hlo hhi
  have hxk : x ∈ dyadicBall M k := mem_dyadicBall_iff.mpr ⟨hxM, hhi⟩
  have hxk1 : x ∈ dyadicBall M (k + 1) := dyadicBall_subset_succ M k hxk
  have h1 := hfk_norm k x hxk
  have h2 := hfk_norm (k + 1) x hxk1
  have hk2 : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  calc ‖dyadicWeight k x • fk k x + (1 - dyadicWeight k x) • fk (k + 1) x‖
      ≤ ‖dyadicWeight k x • fk k x‖ + ‖(1 - dyadicWeight k x) • fk (k + 1) x‖ := norm_add_le _ _
    _ = dyadicWeight k x * ‖fk k x‖ + (1 - dyadicWeight k x) * ‖fk (k + 1) x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hw0, Real.norm_of_nonneg (by linarith)]
    _ ≤ dyadicWeight k x * (‖x‖ + (2 : ℝ) ^ (k + 1)) +
          (1 - dyadicWeight k x) * (‖x‖ + (2 : ℝ) ^ (k + 1 + 1)) := by
        gcongr
    _ = dyadicWeight k x * (‖x‖ + (2 : ℝ) ^ (k + 1)) +
          (1 - dyadicWeight k x) * (‖x‖ + 2 * (2 : ℝ) ^ (k + 1)) := by
        rw [hk2]
    _ ≤ ‖x‖ + 2 * (2 : ℝ) ^ (k + 1) := by
        nlinarith [(zpow_pos zero_lt_two (k + 1) : (0 : ℝ) < (2 : ℝ) ^ (k + 1))]

private lemma dyadicInterpMap_upper_ordered {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Set X} {B A : ℝ} (hB : 0 < B) (hBA : 1 / B ≤ A)
    {fk : ℤ → X → Y}
    (hfk_norm : ∀ k : ℤ, ∀ x ∈ dyadicBall M k, ‖fk k x‖ ≤ ‖x‖ + (2 : ℝ) ^ (k + 1))
    (hfk_lip : ∀ k : ℤ, ∀ x ∈ dyadicBall M k, ∀ y ∈ dyadicBall M k,
      ‖fk k x - fk k y‖ ≤ ‖x - y‖ + 1 / B)
    {x y : X} (hxM : x ∈ M) (hyM : y ∈ M) (hxy_norm : ‖x‖ ≤ ‖y‖) :
    ‖dyadicInterpMap fk x - dyadicInterpMap fk y‖ ≤ 33 * ‖x - y‖ + A := by
  have hA_nn : 0 ≤ A := (one_div_nonneg.mpr hB.le).trans hBA
  by_cases hy0 : y = 0
  · subst hy0
    have hx0 : x = 0 := norm_le_zero_iff.mp (by simpa using hxy_norm)
    subst hx0; simp [hA_nn]
  let k : ℤ := dyadicShellIndex y
  obtain ⟨hy_lo, hy_hi⟩ := zpow_dyadicShellIndex_bounds hy0
  change (2 : ℝ) ^ k ≤ ‖y‖ at hy_lo
  change ‖y‖ < (2 : ℝ) ^ (k + 1) at hy_hi
  have hy_bound : ‖dyadicInterpMap fk y‖ ≤ ‖y‖ + 2 * (2 : ℝ) ^ (k + 1) :=
    norm_dyadicInterpMap_le_add_two_shell hfk_norm hyM hy_lo hy_hi.le
  by_cases hcase1 : ‖x‖ ≤ (1 / 2 : ℝ) * ‖y‖
  · -- Case 1 (`main.tex:426-433`)
    have hx_bound : ‖dyadicInterpMap fk x‖ ≤ ‖x‖ + (2 : ℝ) ^ (k + 1) := by
      by_cases hx0 : x = 0
      · subst hx0; rw [dyadicInterpMap_zero, norm_zero, norm_zero, zero_add]
        exact (zpow_pos zero_lt_two _).le
      let j : ℤ := dyadicShellIndex x
      obtain ⟨hj_lo, hj_hi⟩ := zpow_dyadicShellIndex_bounds hx0
      change (2 : ℝ) ^ j ≤ ‖x‖ at hj_lo
      change ‖x‖ < (2 : ℝ) ^ (j + 1) at hj_hi
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      have hjk : j < k := by
        refine (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp ?_
        linarith
      have hj1_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have hx_b := norm_dyadicInterpMap_le_add_two_shell hfk_norm hxM hj_lo hj_hi.le
      linarith
    have hk1_le : (2 : ℝ) ^ (k + 1) ≤ 2 * ‖y‖ := by
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      linarith
    have hrev : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      have htri := norm_add_le (y - x) x
      rw [sub_add_cancel, norm_sub_rev] at htri
      linarith
    calc ‖dyadicInterpMap fk x - dyadicInterpMap fk y‖
        ≤ ‖dyadicInterpMap fk x‖ + ‖dyadicInterpMap fk y‖ := norm_sub_le _ _
      _ ≤ (‖x‖ + (2 : ℝ) ^ (k + 1)) + (‖y‖ + 2 * (2 : ℝ) ^ (k + 1)) :=
          add_le_add hx_bound hy_bound
      _ ≤ (‖x‖ + 2 * ‖y‖) + (‖y‖ + 2 * (2 * ‖y‖)) := by linarith
      _ ≤ 15 * (‖y‖ - ‖x‖) := by linarith
      _ ≤ 15 * ‖x - y‖ := by linarith
      _ ≤ 33 * ‖x - y‖ + A := by linarith [norm_nonneg (x - y)]
  · -- Case 2 (`main.tex:437-468`): `(1 / 2) * ‖y‖ < ‖x‖ ≤ ‖y‖`
    push Not at hcase1
    have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have h2km1 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have h := zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (k - 1) 1
      rw [sub_add_cancel, zpow_one] at h; linarith
    have hx_gt_km1 : (2 : ℝ) ^ (k - 1) < ‖x‖ := by linarith
    by_cases hcase2a : (2 : ℝ) ^ k ≤ ‖x‖
    · -- Case 2.a (`main.tex:442-451`): `2^k ≤ ‖x‖ ≤ ‖y‖ < 2^(k + 1)`
      have hx_hi : ‖x‖ < (2 : ℝ) ^ (k + 1) := hxy_norm.trans_lt hy_hi
      rw [dyadicInterpMap_eq_of_mem_shell fk hcase2a hx_hi.le,
        dyadicInterpMap_eq_of_mem_shell fk hy_lo hy_hi.le]
      set lx := dyadicWeight k x
      set ly := dyadicWeight k y
      obtain ⟨hlx0, hlx1⟩ := dyadicWeight_bounds hcase2a hx_hi.le
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
      have hrev : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        have htri := norm_add_le (y - x) x; rw [sub_add_cancel, norm_sub_rev] at htri; linarith
      have hl_diff : |lx - ly| ≤ ‖x - y‖ / (2 : ℝ) ^ k := by
        have heq : lx - ly = (‖y‖ - ‖x‖) / (2 : ℝ) ^ k := by
          dsimp [lx, ly]; rw [dyadicWeight_def, dyadicWeight_def]; ring
        rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy_norm) hk_pos.le)]
        exact div_le_div_of_nonneg_right hrev hk_pos.le
      have hxk : x ∈ dyadicBall M k := mem_dyadicBall_iff.mpr ⟨hxM, hx_hi.le⟩
      have hyk : y ∈ dyadicBall M k := mem_dyadicBall_iff.mpr ⟨hyM, hy_hi.le⟩
      have hxk1 : x ∈ dyadicBall M (k + 1) := dyadicBall_subset_succ M k hxk
      have hyk1 : y ∈ dyadicBall M (k + 1) := dyadicBall_subset_succ M k hyk
      have hlip_k := hfk_lip k x hxk y hyk
      have hlip_k1 := hfk_lip (k + 1) x hxk1 y hyk1
      have hfk_y : ‖fk k y‖ ≤ ‖y‖ + (2 : ℝ) ^ (k + 1) := hfk_norm k y hyk
      have hfk1_y : ‖fk (k + 1) y‖ ≤ ‖y‖ + (2 : ℝ) ^ (k + 1 + 1) := hfk_norm (k + 1) y hyk1
      have hk2 : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      have hsplit : (lx • fk k x + (1 - lx) • fk (k + 1) x) -
          (ly • fk k y + (1 - ly) • fk (k + 1) y) =
          lx • (fk k x - fk k y) + (1 - lx) • (fk (k + 1) x - fk (k + 1) y) +
          (lx - ly) • fk k y + (ly - lx) • fk (k + 1) y := by
        module
      have hbound_y : ‖fk k y‖ + ‖fk (k + 1) y‖ ≤ 10 * (2 : ℝ) ^ k := by
        linarith [hy_hi.le]
      have hdiff_y : |lx - ly| * (‖fk k y‖ + ‖fk (k + 1) y‖) ≤ 10 * ‖x - y‖ := by
        calc |lx - ly| * (‖fk k y‖ + ‖fk (k + 1) y‖)
            ≤ (‖x - y‖ / (2 : ℝ) ^ k) * (10 * (2 : ℝ) ^ k) :=
              mul_le_mul hl_diff hbound_y (by positivity) (by positivity)
          _ = 10 * ‖x - y‖ := by field_simp [hk_pos.ne']
      calc ‖(lx • fk k x + (1 - lx) • fk (k + 1) x) -
              (ly • fk k y + (1 - ly) • fk (k + 1) y)‖
          = ‖lx • (fk k x - fk k y) + (1 - lx) • (fk (k + 1) x - fk (k + 1) y) +
              (lx - ly) • fk k y + (ly - lx) • fk (k + 1) y‖ := by rw [hsplit]
        _ ≤ ‖lx • (fk k x - fk k y) + (1 - lx) • (fk (k + 1) x - fk (k + 1) y) +
              (lx - ly) • fk k y‖ + ‖(ly - lx) • fk (k + 1) y‖ := norm_add_le _ _
        _ ≤ ‖lx • (fk k x - fk k y) + (1 - lx) • (fk (k + 1) x - fk (k + 1) y)‖ +
              ‖(lx - ly) • fk k y‖ + ‖(ly - lx) • fk (k + 1) y‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖lx • (fk k x - fk k y)‖ + ‖(1 - lx) • (fk (k + 1) x - fk (k + 1) y)‖ +
              ‖(lx - ly) • fk k y‖ + ‖(ly - lx) • fk (k + 1) y‖ := by
            gcongr; exact norm_add_le _ _
        _ = lx * ‖fk k x - fk k y‖ + (1 - lx) * ‖fk (k + 1) x - fk (k + 1) y‖ +
              |lx - ly| * (‖fk k y‖ + ‖fk (k + 1) y‖) := by
            rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hlx0,
              Real.norm_of_nonneg (by linarith), Real.norm_eq_abs, Real.norm_eq_abs,
              abs_sub_comm ly lx]
            ring
        _ ≤ lx * (‖x - y‖ + 1 / B) + (1 - lx) * (‖x - y‖ + 1 / B) + 10 * ‖x - y‖ := by
            nlinarith
        _ = 11 * ‖x - y‖ + 1 / B := by ring
        _ ≤ 33 * ‖x - y‖ + A := by linarith [norm_nonneg (x - y)]
    · -- Case 2.b (`main.tex:455-468`): `2^(k - 1) ≤ ‖x‖ < 2^k ≤ ‖y‖ < 2^(k + 1)`
      push Not at hcase2a
      have hx_km1_hi : ‖x‖ ≤ (2 : ℝ) ^ (k - 1 + 1) := by rw [sub_add_cancel]; exact hcase2a.le
      rw [dyadicInterpMap_eq_of_mem_shell fk hx_gt_km1.le hx_km1_hi,
        dyadicInterpMap_eq_of_mem_shell fk hy_lo hy_hi.le]
      rw [sub_add_cancel]
      set lx := dyadicWeight (k - 1) x
      set ly := dyadicWeight k y
      obtain ⟨hlx0, hlx1⟩ := dyadicWeight_bounds hx_gt_km1.le hx_km1_hi
      obtain ⟨hly0, hly1⟩ := dyadicWeight_bounds hy_lo hy_hi.le
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
      have hkm1_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos zero_lt_two (k - 1)
      have hrev : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        have htri := norm_add_le (y - x) x; rw [sub_add_cancel, norm_sub_rev] at htri; linarith
      have hlx_le : lx ≤ ‖x - y‖ / (2 : ℝ) ^ (k - 1) := by
        have hsub : (2 : ℝ) ^ (k - 1 + 1) - ‖x‖ ≤ ‖x - y‖ := by
          rw [sub_add_cancel]; linarith
        rw [show lx = ((2 : ℝ) ^ (k - 1 + 1) - ‖x‖) / (2 : ℝ) ^ (k - 1) from dyadicWeight_def _ _]
        exact div_le_div_of_nonneg_right hsub hkm1_pos.le
      have hlx_norm_x : lx * ‖x‖ ≤ 2 * ‖x - y‖ := by
        calc lx * ‖x‖ ≤ (‖x - y‖ / (2 : ℝ) ^ (k - 1)) * (2 * (2 : ℝ) ^ (k - 1)) :=
              mul_le_mul hlx_le (by linarith) (norm_nonneg x) (by positivity)
          _ = 2 * ‖x - y‖ := by field_simp [hkm1_pos.ne']
      have h1ly_eq : 1 - ly = (‖y‖ - (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by
        dsimp [ly]; rw [dyadicWeight_def, h2k]; field_simp [hk_pos.ne']; ring
      have h1ly_le : 1 - ly ≤ ‖x - y‖ / (2 : ℝ) ^ k := by
        rw [h1ly_eq]
        exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
      have h1ly_norm_y : (1 - ly) * ‖y‖ ≤ 2 * ‖x - y‖ := by
        calc (1 - ly) * ‖y‖ ≤ (‖x - y‖ / (2 : ℝ) ^ k) * (2 * (2 : ℝ) ^ k) :=
              mul_le_mul h1ly_le (by linarith) (norm_nonneg y) (by positivity)
          _ = 2 * ‖x - y‖ := by field_simp [hk_pos.ne']
      have hx_km1 : x ∈ dyadicBall M (k - 1) := mem_dyadicBall_iff.mpr ⟨hxM, hx_km1_hi⟩
      have hx_k : x ∈ dyadicBall M k := by
        have hsub := dyadicBall_subset_succ M (k - 1) hx_km1
        rwa [sub_add_cancel] at hsub
      have hy_k : y ∈ dyadicBall M k := mem_dyadicBall_iff.mpr ⟨hyM, hy_hi.le⟩
      have hy_k1 : y ∈ dyadicBall M (k + 1) := dyadicBall_subset_succ M k hy_k
      have hfk_x := hfk_norm (k - 1) x hx_km1
      rw [sub_add_cancel] at hfk_x
      have hfk1_x := hfk_norm k x hx_k
      have hfk_y := hfk_norm k y hy_k
      have hfk1_y := hfk_norm (k + 1) y hy_k1
      have hk2 : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      have hlip_k := hfk_lip k x hx_k y hy_k
      have hsplit : (lx • fk (k - 1) x + (1 - lx) • fk k x) -
          (ly • fk k y + (1 - ly) • fk (k + 1) y) =
          lx • (fk (k - 1) x - fk k x) + (1 - ly) • (fk k y - fk (k + 1) y) +
          (fk k x - fk k y) := by
        module
      have hsum_x : ‖fk (k - 1) x‖ + ‖fk k x‖ ≤ 8 * ‖x‖ := by linarith
      have hsum_y : ‖fk k y‖ + ‖fk (k + 1) y‖ ≤ 8 * ‖y‖ := by linarith
      calc ‖(lx • fk (k - 1) x + (1 - lx) • fk k x) -
              (ly • fk k y + (1 - ly) • fk (k + 1) y)‖
          = ‖lx • (fk (k - 1) x - fk k x) + (1 - ly) • (fk k y - fk (k + 1) y) +
              (fk k x - fk k y)‖ := by rw [hsplit]
        _ ≤ ‖lx • (fk (k - 1) x - fk k x) + (1 - ly) • (fk k y - fk (k + 1) y)‖ +
              ‖fk k x - fk k y‖ := norm_add_le _ _
        _ ≤ ‖lx • (fk (k - 1) x - fk k x)‖ + ‖(1 - ly) • (fk k y - fk (k + 1) y)‖ +
              ‖fk k x - fk k y‖ := by gcongr; exact norm_add_le _ _
        _ = lx * ‖fk (k - 1) x - fk k x‖ + (1 - ly) * ‖fk k y - fk (k + 1) y‖ +
              ‖fk k x - fk k y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hlx0,
              Real.norm_of_nonneg (by linarith)]
        _ ≤ lx * (‖fk (k - 1) x‖ + ‖fk k x‖) + (1 - ly) * (‖fk k y‖ + ‖fk (k + 1) y‖) +
              ‖fk k x - fk k y‖ := by
            gcongr
            · exact norm_sub_le _ _
            · exact norm_sub_le _ _
        _ ≤ lx * (8 * ‖x‖) + (1 - ly) * (8 * ‖y‖) + (‖x - y‖ + 1 / B) := by nlinarith
        _ = 8 * (lx * ‖x‖) + 8 * ((1 - ly) * ‖y‖) + ‖x - y‖ + 1 / B := by ring
        _ ≤ 8 * (2 * ‖x - y‖) + 8 * (2 * ‖x - y‖) + ‖x - y‖ + A := by linarith
        _ = 33 * ‖x - y‖ + A := by ring

/-- Part 1 upper bound (`main.tex:421-468`): `‖f(x) - f(y)‖ ≤ 33 ‖x - y‖ + A` for all `x, y ∈ M`. -/
theorem dyadicInterpMap_dist_upper {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Set X} {B A : ℝ} (hB : 0 < B) (hBA : 1 / B ≤ A)
    {fk : ℤ → X → Y}
    (hfk_norm : ∀ k : ℤ, ∀ x ∈ dyadicBall M k, ‖fk k x‖ ≤ ‖x‖ + (2 : ℝ) ^ (k + 1))
    (hfk_lip : ∀ k : ℤ, ∀ x ∈ dyadicBall M k, ∀ y ∈ dyadicBall M k,
      ‖fk k x - fk k y‖ ≤ ‖x - y‖ + 1 / B)
    {x y : X} (hxM : x ∈ M) (hyM : y ∈ M) :
    ‖dyadicInterpMap fk x - dyadicInterpMap fk y‖ ≤ 33 * ‖x - y‖ + A := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact dyadicInterpMap_upper_ordered hB hBA hfk_norm hfk_lip hxM hyM hxy
  · rw [norm_sub_rev (dyadicInterpMap fk x), norm_sub_rev x y]
    exact dyadicInterpMap_upper_ordered hB hBA hfk_norm hfk_lip hyM hxM hyx

end Part1UpperBound

section Part2LowerBound

private noncomputable def shellPair {X : Type*} [NormedAddCommGroup X] (x : X) : ℤ × ℝ := by
  classical
  exact if x = 0 then (0, 1)
    else (dyadicShellIndex x, dyadicWeight (dyadicShellIndex x) x)

private lemma shellPair_props {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Set X} (h0M : (0 : X) ∈ M) {fk : ℤ → X → Y} (hfk0 : ∀ k, fk k 0 = 0)
    {x : X} (hxM : x ∈ M) :
    let p := shellPair x
    0 ≤ p.2 ∧ p.2 ≤ 1 ∧ x ∈ dyadicBall M p.1 ∧ x ∈ dyadicBall M (p.1 + 1) ∧
      dyadicInterpMap fk x = p.2 • fk p.1 x + (1 - p.2) • fk (p.1 + 1) x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [shellPair, ↓reduceIte, zero_le_one, le_rfl, zero_mem_dyadicBall h0M,
      dyadicInterpMap_zero, one_smul, sub_self, zero_smul, add_zero, hfk0 0, and_self]
  · simp only [shellPair, hx0, ↓reduceIte]
    obtain ⟨hlo, hhi⟩ := zpow_dyadicShellIndex_bounds hx0
    obtain ⟨hw0, hw1⟩ := dyadicWeight_bounds hlo hhi.le
    have hxk : x ∈ dyadicBall M (dyadicShellIndex x) := mem_dyadicBall_iff.mpr ⟨hxM, hhi.le⟩
    exact ⟨hw0, hw1, hxk, dyadicBall_subset_succ M _ hxk,
      dyadicInterpMap_eq_of_mem_shell fk hlo hhi.le⟩

private lemma convex_net_approx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Set X} {B η : ℝ} (hB : 1 ≤ B) (hη : 0 < η) {s : ℕ → ℝ}
    {φ : ℤ × ℕ → X → X}
    (hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k, ‖x - φ (k, m) x‖ ≤ netMesh B η s k m)
    {k : ℤ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {x : X} (hxk : x ∈ dyadicBall M k) (hxk1 : x ∈ dyadicBall M (k + 1))
    {m : ℕ} (hsm : 0 < s m) :
    ‖(lam • φ (k, m) x + (1 - lam) • φ (k + 1, m) x) - x‖ ≤ s m / η := by
  have h1 : ‖φ (k, m) x - x‖ ≤ s m / η := by
    rw [norm_sub_rev]
    exact (hφ_err k m x hxk).trans (netMesh_le_thresh_div hB hη hsm k)
  have h2 : ‖φ (k + 1, m) x - x‖ ≤ s m / η := by
    rw [norm_sub_rev]
    exact (hφ_err (k + 1) m x hxk1).trans (netMesh_le_thresh_div hB hη hsm (k + 1))
  have hsplit : (lam • φ (k, m) x + (1 - lam) • φ (k + 1, m) x) - x =
      lam • (φ (k, m) x - x) + (1 - lam) • (φ (k + 1, m) x - x) := by
    module
  calc ‖(lam • φ (k, m) x + (1 - lam) • φ (k + 1, m) x) - x‖
      = ‖lam • (φ (k, m) x - x) + (1 - lam) • (φ (k + 1, m) x - x)‖ := by rw [hsplit]
    _ ≤ ‖lam • (φ (k, m) x - x)‖ + ‖(1 - lam) • (φ (k + 1, m) x - x)‖ := norm_add_le _ _
    _ = lam * ‖φ (k, m) x - x‖ + (1 - lam) * ‖φ (k + 1, m) x - x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam0, Real.norm_of_nonneg (by linarith)]
    _ ≤ lam * (s m / η) + (1 - lam) * (s m / η) := by gcongr
    _ = s m / η := by ring

private lemma dyadicInterpMap_lower_at_scale {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {C γ : ℝ} (hC : 1 < C) (hγ : 0 < γ)
    (hR_inv : ∀ p, ‖((R p).symm : H (pairIndexEquiv p) →L[ℝ]
      Submodule.span ℝ (G p : Set X))‖ < C)
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_norm : ∀ j, ‖P j‖ ≤ 1 + γ)
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    {φ : ℤ × ℕ → X → X} (hφG : ∀ p x, φ p x ∈ G p) (hφ0 : ∀ p, φ p 0 = 0)
    {M : Set X} (h0M : (0 : X) ∈ M)
    {B η : ℝ} (hB : 1 ≤ B) (hη : 2 < η) {s : ℕ → ℝ}
    (hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k, ‖x - φ (k, m) x‖ ≤ netMesh B η s k m)
    {n : ℕ} (hsn : 0 < s (n + 1))
    {x y : X} (hxM : x ∈ M) (hyM : y ∈ M) (hsn_le : s (n + 1) ≤ ‖x - y‖) :
    ((1 / 2 : ℝ) ^ (n + 1) * (η - 2) / (8 * η * C * (1 + γ))) * ‖x - y‖ ≤
      ‖dyadicInterpMap (fun k u ↦ localSeriesMap R φ hφG k u) x -
        dyadicInterpMap (fun k u ↦ localSeriesMap R φ hφG k u) y‖ := by
  let fk := fun k u ↦ localSeriesMap R φ hφG k u
  have hfk0 : ∀ k, fk k 0 = 0 := fun k ↦ localSeriesMap_zero R φ hφG hφ0 k
  let f := dyadicInterpMap fk
  obtain ⟨hlx0, hlx1, hxk, hxk1, hfx_eq⟩ := shellPair_props h0M hfk0 hxM
  obtain ⟨hly0, hly1, hyk, hyk1, hfy_eq⟩ := shellPair_props h0M hfk0 hyM
  set px := shellPair x
  set py := shellPair y
  let S : Finset ℤ := {px.1, px.1 + 1, py.1, py.1 + 1}
  have hS_card : (S.card : ℝ) ≤ 4 := by
    have hc : S.card ≤ 4 := by
      calc ({px.1, px.1 + 1, py.1, py.1 + 1} : Finset ℤ).card
          ≤ ({px.1 + 1, py.1, py.1 + 1} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({py.1, py.1 + 1} : Finset ℤ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({py.1 + 1} : Finset ℤ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ 4 := by simp
    exact_mod_cast hc
  let Qop (r : ℤ) : ((⨆ j, H j).topologicalClosure) →L[ℝ] X :=
    (Submodule.span ℝ (G (r, n + 1) : Set X)).subtypeL.comp
      (indexedBlockProj R hP_fix hP_ran hP_comp hP_ker (r, n + 1))
  let Qsum : ((⨆ j, H j).topologicalClosure) →L[ℝ] X := ∑ r ∈ S, Qop r
  have hQop_norm : ∀ r : ℤ, ‖Qop r‖ ≤ 2 * C * (1 + γ) := fun r ↦ by
    calc ‖Qop r‖ ≤ ‖(Submodule.span ℝ (G (r, n + 1) : Set X)).subtypeL‖ *
            ‖indexedBlockProj R hP_fix hP_ran hP_comp hP_ker (r, n + 1)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (2 * C * (1 + γ)) :=
          mul_le_mul (Submodule.norm_subtypeL_le _)
            (norm_indexedBlockProj_le hC hγ hR_inv hP_norm hP_fix hP_ran hP_comp hP_ker _)
            (norm_nonneg _) zero_le_one
      _ = 2 * C * (1 + γ) := one_mul _
  have hQsum_norm : ‖Qsum‖ ≤ 8 * C * (1 + γ) := by
    calc ‖Qsum‖ ≤ ∑ r ∈ S, ‖Qop r‖ := norm_sum_le S Qop
      _ ≤ ∑ _r ∈ S, (2 * C * (1 + γ)) := Finset.sum_le_sum fun r _ ↦ hQop_norm r
      _ = (S.card : ℝ) * (2 * C * (1 + γ)) := by simp
      _ ≤ 4 * (2 * C * (1 + γ)) := by gcongr
      _ = 8 * C * (1 + γ) := by ring
  have hQop_eval : ∀ {k : ℤ} {lam : ℝ} {u : X} (huk : u ∈ dyadicBall M k)
      (huk1 : u ∈ dyadicBall M (k + 1)) (r : ℤ),
      Qop r (lam • fk k u + (1 - lam) • fk (k + 1) u) =
        ((1 / 2 : ℝ) ^ (n + 1)) •
          ((if r = k then lam • φ (k, n + 1) u else 0) +
           (if r = k + 1 then (1 - lam) • φ (k + 1, n + 1) u else 0)) := by
    intro k lam u huk huk1 r
    simp only [Qop, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, map_add, map_smul]
    rw [indexedBlockProj_localSeriesMap hR1 hP_fix hP_ran hP_comp hP_ker hφG hB hφ_err huk n,
      indexedBlockProj_localSeriesMap hR1 hP_fix hP_ran hP_comp hP_ker hφG hB hφ_err huk1 n]
    split_ifs with h1 h2
    · omega
    · simp [smul_smul, mul_comm]
    · simp [smul_smul, mul_comm]
    · simp
  have hQsum_fx : Qsum (f x) = ((1 / 2 : ℝ) ^ (n + 1)) •
      (px.2 • φ (px.1, n + 1) x + (1 - px.2) • φ (px.1 + 1, n + 1) x) := by
    simp only [Qsum, sum_apply, f, hfx_eq, hQop_eval hxk hxk1]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have h1 : px.1 ∈ S := by simp [S]
    have h2 : px.1 + 1 ∈ S := by simp [S]
    simp [h1, h2]
  have hQsum_fy : Qsum (f y) = ((1 / 2 : ℝ) ^ (n + 1)) •
      (py.2 • φ (py.1, n + 1) y + (1 - py.2) • φ (py.1 + 1, n + 1) y) := by
    simp only [Qsum, sum_apply, f, hfy_eq, hQop_eval hyk hyk1]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have h1 : py.1 ∈ S := by simp [S]
    have h2 : py.1 + 1 ∈ S := by simp [S]
    simp [h1, h2]
  let ax := px.2 • φ (px.1, n + 1) x + (1 - px.2) • φ (px.1 + 1, n + 1) x
  let ay := py.2 • φ (py.1, n + 1) y + (1 - py.2) • φ (py.1 + 1, n + 1) y
  have hax_approx : ‖ax - x‖ ≤ s (n + 1) / η :=
    convex_net_approx hB (by linarith) hφ_err hlx0 hlx1 hxk hxk1 hsn
  have hay_approx : ‖ay - y‖ ≤ s (n + 1) / η :=
    convex_net_approx hB (by linarith) hφ_err hly0 hly1 hyk hyk1 hsn
  have hdiff_approx : ‖ax - ay‖ ≥ ‖x - y‖ - 2 * (s (n + 1) / η) := by
    have htri : ‖x - y‖ ≤ ‖x - ax‖ + ‖ax - ay‖ + ‖ay - y‖ := by
      calc ‖x - y‖ = ‖(x - ax) + (ax - ay) + (ay - y)‖ := by congr 1; abel
        _ ≤ ‖(x - ax) + (ax - ay)‖ + ‖ay - y‖ := norm_add_le _ _
        _ ≤ ‖x - ax‖ + ‖ax - ay‖ + ‖ay - y‖ := by gcongr; exact norm_add_le _ _
    rw [norm_sub_rev x ax] at htri
    linarith
  have hη_pos : 0 < η := by linarith
  have hinner : ((η - 2) / η) * ‖x - y‖ ≤ ‖ax - ay‖ := by
    have h1 : 2 * (s (n + 1) / η) ≤ (2 / η) * ‖x - y‖ := by
      calc 2 * (s (n + 1) / η) = (2 / η) * s (n + 1) := by ring
        _ ≤ (2 / η) * ‖x - y‖ := mul_le_mul_of_nonneg_left hsn_le (by positivity)
    have h2 : ‖x - y‖ - (2 / η) * ‖x - y‖ = ((η - 2) / η) * ‖x - y‖ := by
      field_simp [hη_pos.ne']
    linarith
  have hQdiff : ‖Qsum (f x - f y)‖ ≥ ((1 / 2 : ℝ) ^ (n + 1)) * (((η - 2) / η) * ‖x - y‖) := by
    rw [map_sub, hQsum_fx, hQsum_fy, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have hQupper : ‖Qsum (f x - f y)‖ ≤ (8 * C * (1 + γ)) * ‖f x - f y‖ := by
    calc ‖Qsum (f x - f y)‖ ≤ ‖Qsum‖ * ‖f x - f y‖ := Qsum.le_opNorm _
      _ ≤ (8 * C * (1 + γ)) * ‖f x - f y‖ :=
          mul_le_mul_of_nonneg_right hQsum_norm (norm_nonneg _)
  have hden : 0 < 8 * C * (1 + γ) := by positivity
  calc ((1 / 2 : ℝ) ^ (n + 1) * (η - 2) / (8 * η * C * (1 + γ))) * ‖x - y‖
      = (((1 / 2 : ℝ) ^ (n + 1)) * (((η - 2) / η) * ‖x - y‖)) / (8 * C * (1 + γ)) := by
        field_simp [hη_pos.ne', hden.ne']
    _ ≤ ‖Qsum (f x - f y)‖ / (8 * C * (1 + γ)) :=
        div_le_div_of_nonneg_right hQdiff hden.le
    _ ≤ ‖f x - f y‖ := (div_le_iff₀' hden).mpr hQupper

/-- Part 2 lower bound (`main.tex:472-508`):
`φ(‖x - y‖) * ((η - 2) / (16 η C (1 + γ))) * ‖x - y‖ ≤ ‖f(x) - f(y)‖` for all `x, y ∈ M`. -/
theorem dyadicInterpMap_dist_lower {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {C γ : ℝ} (hC : 1 < C) (hγ : 0 < γ)
    (hR_inv : ∀ p, ‖((R p).symm : H (pairIndexEquiv p) →L[ℝ]
      Submodule.span ℝ (G p : Set X))‖ < C)
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_norm : ∀ j, ‖P j‖ ≤ 1 + γ)
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    {φ_net : ℤ × ℕ → X → X} (hφG : ∀ p x, φ_net p x ∈ G p) (hφ0 : ∀ p, φ_net p 0 = 0)
    {M : Set X} (h0M : (0 : X) ∈ M)
    {B η : ℝ} (hB : 1 ≤ B) (hη : 2 < η)
    {φ μ : ℝ → ℝ} (hφ_maj : ∀ t : ℝ, 0 < t → φ t ≤ (2 : ℝ) ^ (μ t))
    (hμ_strict : StrictMonoOn μ (Set.Ioi 0))
    (hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0))
    (hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k,
      ‖x - φ_net (k, m) x‖ ≤ netMesh B η (gaugeThresh μ hμ_bij) k m)
    {x y : X} (hxM : x ∈ M) (hyM : y ∈ M) :
    φ ‖x - y‖ * ((η - 2) / (16 * η * C * (1 + γ))) * ‖x - y‖ ≤
      ‖dyadicInterpMap (fun k u ↦ localSeriesMap R φ_net hφG k u) x -
        dyadicInterpMap (fun k u ↦ localSeriesMap R φ_net hφG k u) y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set s := gaugeThresh μ hμ_bij
  have hs_pos : ∀ m, 1 ≤ m → 0 < s m := fun m hm ↦ gaugeThresh_pos hm
  have hη_pos : 0 < η := by linarith
  have hden16 : 0 < 16 * η * C * (1 + γ) := by positivity
  by_cases hlt1 : ‖x - y‖ < s 1
  · -- Subcase A (`main.tex:477-502`): `‖x - y‖ < σ(-1)`
    obtain ⟨m, hm1, hsm1_le, _, _, hμ_high⟩ :=
      exists_gaugeThresh_interval (hμ_strict := hμ_strict) (hμ_bij := hμ_bij) hd_pos hlt1
    have hscale := dyadicInterpMap_lower_at_scale hR1 hC hγ hR_inv hP_norm hP_fix hP_ran
      hP_comp hP_ker hφG hφ0 h0M hB hη hφ_err (n := m) (hs_pos (m + 1) (by omega)) hxM hyM hsm1_le
    have hpow2 : (2 : ℝ) ^ (μ ‖x - y‖) ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
      have h1 : (2 : ℝ) ^ (μ ‖x - y‖) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hμ_high
      have h2 : (2 : ℝ) ^ (-(m : ℝ)) = 2 * (1 / 2 : ℝ) ^ (m + 1) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_succ', one_div, inv_pow]
        ring
      exact h1.trans_eq h2
    have hφ_le : φ ‖x - y‖ ≤ (2 : ℝ) ^ (μ ‖x - y‖) := hφ_maj ‖x - y‖ hd_pos
    have hcoeff : φ ‖x - y‖ * ((η - 2) / (16 * η * C * (1 + γ))) ≤
        (1 / 2 : ℝ) ^ (m + 1) * (η - 2) / (8 * η * C * (1 + γ)) := by
      calc φ ‖x - y‖ * ((η - 2) / (16 * η * C * (1 + γ)))
          ≤ (2 : ℝ) ^ (μ ‖x - y‖) * ((η - 2) / (16 * η * C * (1 + γ))) :=
            mul_le_mul_of_nonneg_right hφ_le (by positivity)
        _ ≤ (2 * (1 / 2 : ℝ) ^ (m + 1)) * ((η - 2) / (16 * η * C * (1 + γ))) :=
            mul_le_mul_of_nonneg_right hpow2 (by positivity)
        _ = (1 / 2 : ℝ) ^ (m + 1) * (η - 2) / (8 * η * C * (1 + γ)) := by
            field_simp [hη_pos.ne', hden16.ne']; ring
    exact (mul_le_mul_of_nonneg_right hcoeff hd_pos.le).trans hscale
  · -- Subcase B (`main.tex:503-508`): `‖x - y‖ ≥ σ(-1)`
    push Not at hlt1
    have hscale := dyadicInterpMap_lower_at_scale hR1 hC hγ hR_inv hP_norm hP_fix hP_ran
      hP_comp hP_ker hφG hφ0 h0M hB hη hφ_err (n := 0) (hs_pos 1 le_rfl) hxM hyM hlt1
    have hμ_neg : μ ‖x - y‖ < 0 := hμ_bij.mapsTo (Set.mem_Ioi.mpr hd_pos)
    have hpow_le_one : (2 : ℝ) ^ (μ ‖x - y‖) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two hμ_neg.le
    have hφ_le_one : φ ‖x - y‖ ≤ 1 := (hφ_maj ‖x - y‖ hd_pos).trans hpow_le_one
    have hcoeff : φ ‖x - y‖ * ((η - 2) / (16 * η * C * (1 + γ))) ≤
        (1 / 2 : ℝ) ^ (0 + 1) * (η - 2) / (8 * η * C * (1 + γ)) := by
      calc φ ‖x - y‖ * ((η - 2) / (16 * η * C * (1 + γ)))
          ≤ 1 * ((η - 2) / (16 * η * C * (1 + γ))) :=
            mul_le_mul_of_nonneg_right hφ_le_one (by positivity)
        _ = (1 / 2 : ℝ) ^ (0 + 1) * (η - 2) / (8 * η * C * (1 + γ)) := by
            field_simp [hη_pos.ne', hden16.ne']; ring
    exact (mul_le_mul_of_nonneg_right hcoeff hd_pos.le).trans hscale

end Part2LowerBound

section MainTheoremAndCorollaries

private theorem theorem_P872_of_zero_mem {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {C : ℝ} (hC : 1 < C)
    (hXY : ∀ Z : Submodule ℝ Y, IsClosed (Z : Set Y) → Z.CoFG →
      IsCrudeFinitelyRepresentableWith ℝ C X Z)
    (M : Set X) [ProperSpace M] (h0M : (0 : X) ∈ M) :
    AlmostBiLipschitzEmbeds M Y := by
  intro A hA
  let B : ℝ := max 1 (1 / A)
  have hB1 : 1 ≤ B := le_max_left 1 (1 / A)
  have hBpos : 0 < B := by linarith
  have hBA : 1 / B ≤ A := by
    rw [div_le_iff₀ hBpos, mul_comm A B]
    have h1A : 1 / A ≤ B := le_max_right 1 (1 / A)
    have hmul := mul_le_mul_of_nonneg_right h1A hA.le
    rwa [one_div_mul_cancel hA.ne'] at hmul
  let γ : ℝ := 1
  let η : ℝ := 3
  have hγ : 0 < γ := zero_lt_one
  have hη : 2 < η := by norm_num
  let r : ℝ := (η - 2) / (16 * η * C * (1 + γ))
  have hr : 0 < r := by dsimp [r, γ, η]; positivity
  let D : ℝ := max 1 (33 / r)
  have hD : 1 ≤ D := le_max_left 1 (33 / r)
  have hDr : 33 ≤ D * r := by
    have h33r : 33 / r ≤ D := le_max_right 1 (33 / r)
    have hmul := mul_le_mul_of_nonneg_right h33r hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at hmul
  refine ⟨r, hr, D, hD, fun φ hφ ↦ ?_⟩
  obtain ⟨μ, _, _, hμ_strict, hμ_bij, _, hφ_maj⟩ :=
    lemma_L123 hφ.continuousOn hφ.map_zero (fun t ht ↦ ⟨hφ.pos ht, hφ.lt_one ht⟩)
  let s : ℕ → ℝ := gaugeThresh μ hμ_bij
  have hs_pos : ∀ m, 1 ≤ m → 0 < s m := fun m hm ↦ gaugeThresh_pos hm
  have hs_all_pos : ∀ m : ℕ, 0 < s m := fun m ↦ by
    by_cases hm : 1 ≤ m
    · exact hs_pos m hm
    · have hm0 : m = 0 := by omega
      subst hm0; dsimp [s]; rw [gaugeThresh_zero]; exact zero_lt_one
  have hη_pos : 0 < η := by linarith
  have hmesh_pos : ∀ k m, 0 < netMesh B η s k m := fun k m ↦ by
    rw [netMesh_def]
    have h1 : 0 < 1 / (2 * B) := by positivity
    have h2 : 0 < min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) :=
      lt_min (zpow_pos zero_lt_two _) (zpow_pos zero_lt_two _)
    have h3 : 0 < min (s m / η) 1 := lt_min (div_pos (hs_all_pos m) hη_pos) zero_lt_one
    positivity
  have hnet_ex : ∀ p : ℤ × ℕ,
      ∃ G : Finset X, (0 : X) ∈ G ∧ (G : Set X) ⊆ dyadicBall M p.1 ∧
        ∀ x ∈ dyadicBall M p.1, ∃ g ∈ G, ‖x - g‖ ≤ netMesh B η s p.1 p.2 := by
    intro ⟨k, m⟩
    exact exists_origin_net (isCompact_dyadicBall h0M k) (zero_mem_dyadicBall h0M k)
      (hmesh_pos k m)
  let G : ℤ × ℕ → Finset X := fun p ↦ Classical.choose (hnet_ex p)
  have hG0 : ∀ p, (0 : X) ∈ G p := fun p ↦ (Classical.choose_spec (hnet_ex p)).1
  have hG_net : ∀ k m, ∀ x ∈ dyadicBall M k,
      ∃ g ∈ G (k, m), ‖x - g‖ ≤ netMesh B η s k m :=
    fun k m ↦ (Classical.choose_spec (hnet_ex (k, m))).2.2
  let φ_net : ℤ × ℕ → X → X := fun p x ↦ netProj (G p) (hG0 p) x
  have hφG : ∀ p x, φ_net p x ∈ G p := fun p x ↦ netProj_mem (G p) (hG0 p) x
  have hφ0 : ∀ p, φ_net p 0 = 0 := fun p ↦ netProj_zero (G p) (hG0 p)
  have hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k, ‖x - φ_net (k, m) x‖ ≤ netMesh B η s k m :=
    fun k m _ hx ↦ norm_sub_netProj_le (hG0 (k, m)) (hmesh_pos k m).le (hG_net k m) hx
  let Ffam : ℕ → Submodule ℝ X := fun j ↦
    Submodule.span ℝ (G (pairIndexEquiv.symm j) : Set X)
  have hFfam_fin : ∀ j, FiniteDimensional ℝ (Ffam j) := fun j ↦
    FiniteDimensional.span_of_finite ℝ (G (pairIndexEquiv.symm j)).finite_toSet
  obtain ⟨H, Rraw, _, P, _, _, hRraw_bounds, _, hP_norm, hP_fix, hP_ran, hP_comp, hP_ker, _⟩ :=
    lemma_L358 hC hXY hγ Ffam hFfam_fin
  let R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p) := fun p ↦
    (LinearEquiv.ofEq (Submodule.span ℝ (G p : Set X)) (Ffam (pairIndexEquiv p)) (by
      dsimp [Ffam]; rw [Equiv.symm_apply_apply])).toContinuousLinearEquiv.trans
      (Rraw (pairIndexEquiv p))
  have hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1 := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    let Rj : Ffam (pairIndexEquiv p) →L[ℝ] H (pairIndexEquiv p) := Rraw (pairIndexEquiv p)
    change ‖Rj ⟨v.1, _⟩‖ ≤ 1 * ‖v‖
    calc ‖Rj ⟨v.1, _⟩‖
        ≤ ‖Rj‖ * ‖(⟨v.1, _⟩ : Ffam (pairIndexEquiv p))‖ := Rj.le_opNorm _
      _ ≤ 1 * ‖v‖ :=
          mul_le_mul (hRraw_bounds (pairIndexEquiv p)).1 le_rfl (norm_nonneg _) zero_le_one
  have hR_inv : ∀ p, ‖((R p).symm : H (pairIndexEquiv p) →L[ℝ]
      Submodule.span ℝ (G p : Set X))‖ < C := by
    intro p
    let Rj_symm : H (pairIndexEquiv p) →L[ℝ] Ffam (pairIndexEquiv p) :=
      (Rraw (pairIndexEquiv p)).symm
    have hle :
        ‖((R p).symm : H (pairIndexEquiv p) →L[ℝ] Submodule.span ℝ (G p : Set X))‖ ≤
          ‖Rj_symm‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      change ‖(Rj_symm w : X)‖ ≤ _
      rw [Submodule.norm_coe]
      exact Rj_symm.le_opNorm w
    exact hle.trans_lt (hRraw_bounds (pairIndexEquiv p)).2
  let fkZ : ℤ → X → (⨆ j, H j).topologicalClosure := localSeriesMap R φ_net hφG
  let fkY : ℤ → X → Y := fun k x ↦ (fkZ k x : Y)
  let f : X → Y := dyadicInterpMap fkY
  refine ⟨fun x ↦ f x.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · have hlow := dyadicInterpMap_dist_lower hR1 hC hγ hR_inv hP_norm hP_fix hP_ran hP_comp
      hP_ker hφG hφ0 h0M hB1 hη hφ_maj hμ_strict hμ_bij hφ_err x.2 y.2
    have hfeq : (dyadicInterpMap (fun k u ↦ localSeriesMap R φ_net hφG k u) x.1 -
        dyadicInterpMap (fun k u ↦ localSeriesMap R φ_net hφG k u) y.1 : Y) =
        f x.1 - f y.1 := by
      by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
      · simp [f, fkY, fkZ, hx0, hy0, dyadicInterpMap_zero]
      · simp only [f, fkY, fkZ, hx0, dyadicInterpMap_zero,
          dyadicInterpMap_of_ne_zero _ hy0, Submodule.coe_zero, zero_sub,
          Submodule.coe_add, SetLike.val_smul]
      · simp only [f, fkY, fkZ, hy0, dyadicInterpMap_zero,
          dyadicInterpMap_of_ne_zero _ hx0, Submodule.coe_zero, sub_zero,
          Submodule.coe_add, SetLike.val_smul]
      · simp only [f, fkY, fkZ, dyadicInterpMap_of_ne_zero _ hx0,
          dyadicInterpMap_of_ne_zero _ hy0, Submodule.coe_add, SetLike.val_smul]
    simpa [Subtype.dist_eq, dist_eq_norm, r, hfeq] using hlow
  · have hfkY_norm : ∀ k : ℤ, ∀ u ∈ dyadicBall M k, ‖fkY k u‖ ≤ ‖u‖ + (2 : ℝ) ^ (k + 1) :=
      fun k u hu ↦ by
        rw [Submodule.norm_coe]
        exact norm_localSeriesMap_le hR1 hφG hB1 hφ_err hu
    have hfkY_lip : ∀ k : ℤ, ∀ u ∈ dyadicBall M k, ∀ v ∈ dyadicBall M k,
        ‖fkY k u - fkY k v‖ ≤ ‖u - v‖ + 1 / B := fun k u hu v hv ↦ by
      rw [← Submodule.coe_sub, Submodule.norm_coe]
      exact norm_localSeriesMap_sub_le hR1 hφG hB1 hφ_err hu hv
    have hup := dyadicInterpMap_dist_upper hBpos hBA hfkY_norm hfkY_lip x.2 y.2
    calc dist (f x.1) (f y.1) = ‖f x.1 - f y.1‖ := dist_eq_norm _ _
      _ ≤ 33 * ‖x.1 - y.1‖ + A := hup
      _ ≤ (D * r) * ‖x.1 - y.1‖ + A := by gcongr
      _ = D * r * dist x y + A := by simp [Subtype.dist_eq, dist_eq_norm, mul_assoc]

/-- Theorem 1.8 / Main Theorem (`main.tex:292-295`, ): let `X` and `Y` be two
Banach spaces over `ℝ`. If `X` is crudely finitely representable in the finite-codimensional
subspaces of `Y`, then any proper subset `M` of `X` almost bi-Lipschitz embeds into `Y`. -/
theorem theorem_P872 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hXY : IsCrudeFinitelyRepresentableInCof ℝ X Y)
    (M : Set X) [hM : ProperSpace M] :
    AlmostBiLipschitzEmbeds M Y := by
  by_cases hM_empty : M = ∅
  · subst hM_empty
    let _ : IsEmpty (∅ : Set X) := Set.isEmpty_coe_sort.mpr rfl
    exact Metric.AlmostBiLipschitzEmbedsAdd.of_isEmpty
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hM_empty
    obtain ⟨C, hC, hXY_C⟩ := hXY
    let tr : X → X := fun x ↦ x - x₀
    have htr_isom : Isometry tr := Isometry.of_dist_eq fun a b ↦ by
      simp [tr, dist_eq_norm]
    let M₀ : Set X := tr '' M
    have h0M₀ : (0 : X) ∈ M₀ := ⟨x₀, hx₀, sub_self x₀⟩
    let eM : M → M₀ := fun x ↦ ⟨tr x.1, Set.mem_image_of_mem tr x.2⟩
    let eMinv : M₀ → M := fun y ↦
      ⟨y.1 + x₀, by
        obtain ⟨x, hxM, hxeq⟩ := y.2
        have : y.1 + x₀ = x := by dsimp [tr] at hxeq; rw [← hxeq]; abel
        rwa [this]⟩
    have heM_isom : Isometry eM := Isometry.of_dist_eq fun a b ↦ by
      simp [eM, Subtype.dist_eq, tr, dist_eq_norm]
    have hM₀_proper : ProperSpace M₀ := by
      refine ⟨fun p r ↦ ?_⟩
      have himg : eM '' Metric.closedBall (eMinv p) r = Metric.closedBall p r := by
        ext y
        simp only [Set.mem_image, Metric.mem_closedBall, Subtype.exists, eM, eMinv,
          Subtype.dist_eq, tr, dist_eq_norm]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hxM, hle, hval⟩
          have h1 : x - x₀ = y.1 := congrArg Subtype.val hval
          have hsub : x - (p.1 + x₀) = (x - x₀) - p.1 := by abel
          rw [hsub, h1] at hle
          exact hle
        · intro hle
          refine ⟨y.1 + x₀, ?_, ?_, Subtype.ext (by simp)⟩
          · obtain ⟨x, hxM, hxeq⟩ := y.2
            have : y.1 + x₀ = x := by dsimp [tr] at hxeq; rw [← hxeq]; abel
            rwa [this]
          · have hsub : (y.1 + x₀) - (p.1 + x₀) = y.1 - p.1 := by abel
            rwa [hsub]
      rw [← himg]
      exact (isCompact_closedBall (eMinv p) r).image heM_isom.continuous
    have hM₀_embeds : AlmostBiLipschitzEmbeds M₀ Y :=
      theorem_P872_of_zero_mem hC hXY_C M₀ h0M₀
    exact hM₀_embeds.of_isometry heM_isom

/-- Corollary 3.3 (`main.tex:512-514`): let `X` and `Y` be two Banach spaces over `ℝ`. If `X` is
crudely finitely representable in the finite-codimensional subspaces of `Y`, then for any closed
finite-codimensional subspace `Z ∈ cof(Y)` and any proper subset `M` of `X`, `M` almost
bi-Lipschitz embeds into `Z`. -/
theorem corollary_cof {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hXY : IsCrudeFinitelyRepresentableInCof ℝ X Y)
    (Z : Submodule ℝ Y) (hZc : IsClosed (Z : Set Y)) (hZcofg : Z.CoFG)
    (M : Set X) [ProperSpace M] :
    AlmostBiLipschitzEmbeds M Z := by
  let _ : CompleteSpace Z := hZc.completeSpace_coe
  exact theorem_P872 (hXY.cof_mono hZc hZcofg) M

/-- Examples 3.6 (`main.tex:530-532`): the null sequence space `c_0(ℕ, 𝕜)` (`C₀(ℕ, 𝕜)`) is
locally minimal over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem example_c0_locallyMinimal (𝕜 : Type*) [RCLike 𝕜] :
    IsLocallyMinimal 𝕜 C₀(ℕ, 𝕜) :=
  NormedSpace.isLocallyMinimal_zeroAtInfty 𝕜

/-- Examples 3.6 (`main.tex:530-532`): the sequence space `ℓ_p(ℕ, 𝕜)` is locally minimal for every
`1 ≤ p < ∞` over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem example_lp_locallyMinimal (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsLocallyMinimal 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
  NormedSpace.isLocallyMinimal_lp 𝕜 hp

/-- Examples 3.6 (`main.tex:530-532`): the Hilbert sequence space `ℓ_2(ℕ, 𝕜)` is locally minimal
over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem example_l2_locallyMinimal (𝕜 : Type*) [RCLike 𝕜] :
    IsLocallyMinimal 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  NormedSpace.isLocallyMinimal_l2 𝕜

/-- Corollary 3.7 (`main.tex:536-540`): let `X` and `Y` be two infinite-dimensional Banach spaces
over `ℝ` such that `Y` is locally minimal and `X` is finitely representable in `Y`. Then any
proper subset `M` of `X` almost bi-Lipschitz embeds into `Y`. -/
theorem corollary_locallyMinimal {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hY_inf : ¬ FiniteDimensional ℝ Y)
    (hY_min : IsLocallyMinimal ℝ Y)
    (hXY : IsFinitelyRepresentable ℝ X Y)
    (M : Set X) [ProperSpace M] :
    AlmostBiLipschitzEmbeds M Y :=
  theorem_P872
    (NormedSpace.isFinitelyCrudelyRepresentableInCof_of_isLocallyMinimal_of_finitelyRepresentable
      hY_inf hY_min hXY) M

end MainTheoremAndCorollaries

end Papers.arxiv_2209_11828

end
