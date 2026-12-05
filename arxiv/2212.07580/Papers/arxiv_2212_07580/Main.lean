module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_07580.Defs

import Papers.arxiv_2212_07580.LinearAlgebraUpper
import Papers.arxiv_2212_07580.LowerBoundFixedR
import Papers.arxiv_2212_07580.PartiteFixedTLower
import Papers.arxiv_2212_07580.SimpleLowerBounds
import Papers.arxiv_2212_07580.SimpleLowerBoundsGeneral
import Papers.arxiv_2212_07580.TriColorSumFree
import Papers.arxiv_2212_07580.UpperBoundFixedR

/-!
# Main Extremal Theorems for Rainbow Matchings in Hypergraphs

Assembly of the Section 1 main theorems and Section 4.4 extremal inequalities from Cosmin Pohoata,
Lisa Sauermann, and Dmitrii Zakharov, *Sharp bounds for rainbow matchings in hypergraphs*
(`main.tex`, `arXiv:2212.07580v2`), expressed directly in terms of
the extremal functions `F(r, t) = Papers.arxiv_2212_07580.rainbowMatchingEx r t` and
`f(r, t) = Papers.arxiv_2212_07580.partiteRainbowMatchingEx r t`.

## Main declarations

* `Papers.arxiv_2212_07580.avoidsRainbowMatching_rainbowMatchingEx`,
  `Papers.arxiv_2212_07580.avoidsRainbowMatching_iff_le_rainbowMatchingEx`,
  `Papers.arxiv_2212_07580.not_avoidsRainbowMatching_succ_rainbowMatchingEx`: unconditional
  (`2 ≤ t`) attained-maximum witness and exact threshold `N = F(r, t) + 1`.
* `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_partiteRainbowMatchingEx`,
  `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_iff_le_partiteRainbowMatchingEx`,
  `Papers.arxiv_2212_07580.not_partiteAvoidsRainbowMatching_succ_partiteRainbowMatchingEx`:
  unconditional (`2 ≤ t`) attained-maximum witness and exact threshold `N = f(r, t) + 1` for
  the `r`-partite Aharoni–Berger problem.
* `Papers.arxiv_2212_07580.rainbowMatchingEx_le_mul_add_pow`:
  `F(r, t) ≤ (t * r + t) ^ r` for `2 ≤ r` and `2 ≤ t` (immediate corollary of
  `thm-fixed-r-with-bound`).
* `Papers.arxiv_2212_07580.le_partiteRainbowMatchingEx_fixed_r`:
  `(t / r - 1) ^ r ≤ f(r, t)` for `3 ≤ r` and `2 * r ≤ t` (immediate corollary of
  `thm-construction-fixed-r`).
* `Papers.arxiv_2212_07580.exists_bounds_fixed_r`: fixed-uniformity sharp bounds
  (`thm-fixed-r`), proving that for every fixed `r ≥ 3`, there exist `c > 0` and `C > 0` such
  that `c * t ^ r ≤ f(r, t) ≤ F(r, t) ≤ C * t ^ r` for all `t ≥ 2`.
* `Papers.arxiv_2212_07580.rainbowMatchingEx_fixed_t_lower`: fixed-matching-size lower bound
  for `F(r, t)` (`thm-fixed-t-F`), proving that for every fixed `t ≥ 2`, there exists `D ≥ 0`
  such that `(t^t / (t - 1)^(t - 1))^(r - D * √r) ≤ F(r, t)` for all `r ≥ 2`.
* `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_fixed_t_bounds`: fixed-matching-size bounds
  for `f(r, t)` (`thm-fixed-t-f`), proving that for every fixed `t ≥ 2`, there exists `D ≥ 0`
  such that `t^(r - D * √r) ≤ f(r, t) ≤ (t - 1) * t ^ r` for all `r ≥ 2`.
* `Papers.arxiv_2212_07580.rainbowMatchingEx_ge_choose_mul_pow_even`,
  `Papers.arxiv_2212_07580.rainbowMatchingEx_ge_choose_mul_pow_odd`: simple explicit binomial
  lower bounds on `F(r, t)` (`thm-F-lower-simple`) for even `r ≥ 2` and odd `r ≥ 3`.
* `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_ge_sqrt_pow_odd`,
  `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_ge_sqrt_pow_even`: simple explicit lower
  bounds (`thm-f-lower-simple`) `√(t * (t - 1))^(r - 1) ≤ f(r, t)` for odd `r ≥ 3` and
  `√(t * (t - 1))^(r - 2) ≤ f(r, t)` for even `r ≥ 4`.

## Source correspondence

* `problem-F` (`main.tex`, lines 72–82):
  `Papers.arxiv_2212_07580.avoidsRainbowMatching_rainbowMatchingEx`,
  `Papers.arxiv_2212_07580.avoidsRainbowMatching_iff_le_rainbowMatchingEx`,
  `Papers.arxiv_2212_07580.not_avoidsRainbowMatching_succ_rainbowMatchingEx`,
  `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_partiteRainbowMatchingEx`,
  `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_iff_le_partiteRainbowMatchingEx`,
  `Papers.arxiv_2212_07580.not_partiteAvoidsRainbowMatching_succ_partiteRainbowMatchingEx`.
* `thm-fixed-r` (`main.tex`, lines 86–90):
  `Papers.arxiv_2212_07580.exists_bounds_fixed_r`.
* `thm-correia-sudakov-tomon` (lines 98–102):
  `Papers.arxiv_2212_07580.rainbowMatchingEx_le_mul_choose` (in `LinearAlgebraUpper`).
* `thm-fixed-t-F` (lines 112–115):
  `Papers.arxiv_2212_07580.rainbowMatchingEx_fixed_t_lower`.
* `thm-fixed-t-f` (lines 120–123):
  `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_fixed_t_bounds`.
* `thm-fixed-r-with-bound` (lines 142–144):
  `Papers.arxiv_2212_07580.rainbowMatchingEx_le_mul_add_pow`.
* `thm-construction-fixed-r` (lines 225–227):
  `Papers.arxiv_2212_07580.le_partiteRainbowMatchingEx_fixed_r`.
* `thm-F-lower-simple` (lines 638–641):
  `Papers.arxiv_2212_07580.rainbowMatchingEx_ge_choose_mul_pow_even`,
  `Papers.arxiv_2212_07580.rainbowMatchingEx_ge_choose_mul_pow_odd`.
* `thm-f-lower-simple` (lines 647–649):
  `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_ge_sqrt_pow_odd`,
  `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_ge_sqrt_pow_even`.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset

/-! ### Fixed-uniformity extremal bounds (Sections 1–3) -/

section FixedUniformity

/-- Unconditional attained-maximum witness for `F(r, t)` (`\label{problem-F}`, `line 78`):
for `2 ≤ t`, there exists an `r`-uniform hypergraph with `F(r, t)` matchings of size `t`
admitting no rainbow matching of size `t`. -/
theorem avoidsRainbowMatching_rainbowMatchingEx {r t : ℕ} (ht : 2 ≤ t) :
    AvoidsRainbowMatching r t (rainbowMatchingEx r t) :=
  avoidsRainbowMatching_rainbowMatchingEx_of_bddAbove (by omega)
    (bddAbove_avoidsRainbowMatching ht)

/-- Exact threshold characterization for `F(r, t)` (`\label{problem-F}`, `line 78`):
for `2 ≤ t`, an `r`-uniform hypergraph with `N` matchings of size `t` avoiding a rainbow
matching of size `t` exists if and only if `N ≤ F(r, t)`. -/
theorem avoidsRainbowMatching_iff_le_rainbowMatchingEx {r t N : ℕ} (ht : 2 ≤ t) :
    AvoidsRainbowMatching r t N ↔ N ≤ rainbowMatchingEx r t :=
  avoidsRainbowMatching_iff_le_of_bddAbove (by omega) (bddAbove_avoidsRainbowMatching ht)

/-- Sharp threshold `N = F(r, t) + 1` for `Problem \ref{problem-F}` (`line 78`):
for `2 ≤ t`, every `r`-uniform hypergraph with `F(r, t) + 1` matchings of size `t` admits a
rainbow matching of size `t`. -/
theorem not_avoidsRainbowMatching_succ_rainbowMatchingEx {r t : ℕ} (ht : 2 ≤ t) :
    ¬ AvoidsRainbowMatching r t (rainbowMatchingEx r t + 1) := by
  rw [avoidsRainbowMatching_iff_le_rainbowMatchingEx ht]
  omega

/-- Unconditional attained-maximum witness for `f(r, t)` (`\label{problem-F}`, `line 81`):
for `2 ≤ t`, there exists an `r`-partite `r`-uniform hypergraph with `f(r, t)` matchings of
size `t` admitting no rainbow matching of size `t`. -/
theorem partiteAvoidsRainbowMatching_partiteRainbowMatchingEx {r t : ℕ} (ht : 2 ≤ t) :
    PartiteAvoidsRainbowMatching r t (partiteRainbowMatchingEx r t) :=
  partiteAvoidsRainbowMatching_partiteRainbowMatchingEx_of_bddAbove (by omega)
    (bddAbove_partiteAvoidsRainbowMatching ht)

/-- Exact threshold characterization for `f(r, t)` (`\label{problem-F}`, `line 81`):
for `2 ≤ t`, an `r`-partite `r`-uniform hypergraph with `N` matchings of size `t` avoiding a
rainbow matching of size `t` exists if and only if `N ≤ f(r, t)`. -/
theorem partiteAvoidsRainbowMatching_iff_le_partiteRainbowMatchingEx {r t N : ℕ} (ht : 2 ≤ t) :
    PartiteAvoidsRainbowMatching r t N ↔ N ≤ partiteRainbowMatchingEx r t :=
  partiteAvoidsRainbowMatching_iff_le_of_bddAbove (by omega)
    (bddAbove_partiteAvoidsRainbowMatching ht)

/-- Sharp threshold `N = f(r, t) + 1` for the `r`-partite Aharoni–Berger problem (`line 81`):
for `2 ≤ t`, every `r`-partite `r`-uniform hypergraph with `f(r, t) + 1` matchings of size `t`
admits a rainbow matching of size `t`. -/
theorem not_partiteAvoidsRainbowMatching_succ_partiteRainbowMatchingEx {r t : ℕ} (ht : 2 ≤ t) :
    ¬ PartiteAvoidsRainbowMatching r t (partiteRainbowMatchingEx r t + 1) := by
  rw [partiteAvoidsRainbowMatching_iff_le_partiteRainbowMatchingEx ht]
  omega

/-- Immediate extremal corollary of `thm-fixed-r-with-bound`: `F(r, t) ≤ (t * r + t) ^ r` for all
`r ≥ 2` and `t ≥ 2`. -/
theorem rainbowMatchingEx_le_mul_add_pow {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    rainbowMatchingEx r t ≤ (t * r + t) ^ r := by
  refine rainbowMatchingEx_le_of_forall_not fun N hN hAvoid ↦ ?_
  rw [avoidsRainbowMatching_def] at hAvoid
  obtain ⟨n, H, M, hM, hno⟩ := hAvoid
  exact hno (hasRainbowMatching_iff.mpr
    (exists_rainbowMatching_of_le_pow H M (fun i ↦ isSizedMatching_iff.mp (hM i)) hr ht hN.le))

/-- For any `r ≥ 1` and `t ≥ 2`, there is a single matching of size `t` in the complete `r`-partite
`r`-uniform hypergraph on `r * t` vertices, which trivially admits no rainbow matching of size `t`
because only one color is available; hence `1 ≤ f(r, t)`. -/
theorem one_le_partiteRainbowMatchingEx {r t : ℕ} (hr : 1 ≤ r) (ht : 2 ≤ t) :
    1 ≤ partiteRainbowMatchingEx r t := by
  have hpart : PartiteAvoidsRainbowMatching r t 1 := by
    let H := completePartite r t
    let edge : Fin t → Finset (Fin r × Fin t) := fun v ↦ Finset.univ.image fun k : Fin r ↦ (k, v)
    let M : Fin 1 → Finset (Finset (Fin r × Fin t)) := fun _ ↦ Finset.univ.image edge
    have hedge_inj : Function.Injective edge := fun v₁ v₂ heq ↦ by
      have hmem : ((⟨0, hr⟩ : Fin r), v₁) ∈ edge v₂ := by
        rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨_, _, hpair⟩ := Finset.mem_image.mp hmem
      exact (Prod.mk.inj hpair).2.symm
    refine partiteAvoidsRainbowMatching_of_exists (M := M)
      ((isPartiteUniform_def _).mpr (isPartite_completePartite r t)) (fun _ ↦ ?_) ?_
    · refine isSizedMatching_iff.mpr ⟨fun e he ↦ ?_, fun u hu v hv huv ↦ ?_, ?_⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
        exact mem_edges_completePartite.mpr ⟨fun _ ↦ w, rfl⟩
      · obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hv
        have hne : v₁ ≠ v₂ := fun h ↦ huv (h ▸ rfl)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨k₂, _, hpair⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj hpair).2.symm
      · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_fin]
    · rw [hasRainbowMatching_def]
      rintro ⟨idx, _, hidx, _, _⟩
      have hcard := Fintype.card_le_of_injective idx hidx
      simp only [Fintype.card_fin] at hcard
      omega
  exact le_partiteRainbowMatchingEx_of_bddAbove hpart (bddAbove_partiteAvoidsRainbowMatching ht)

/-- Immediate extremal corollary of `thm-construction-fixed-r`: for `r ≥ 3` and `t ≥ 2 * r`,
`((t / r) - 1) ^ r ≤ f(r, t)`. -/
theorem le_partiteRainbowMatchingEx_fixed_r {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) :
    (t / r - 1) ^ r ≤ partiteRainbowMatchingEx r t := by
  obtain ⟨H, M, hp, hM, hno⟩ := exists_partite_matchings_fixed_r hr ht
  have hpart : PartiteAvoidsRainbowMatching r t ((t / r - 1) ^ r) :=
    partiteAvoidsRainbowMatching_of_exists ((isPartiteUniform_def _).mpr hp)
      (fun i ↦ isSizedMatching_iff.mpr (hM i)) (hasRainbowMatching_iff.not.mpr hno)
  exact le_partiteRainbowMatchingEx_of_bddAbove hpart
    (bddAbove_partiteAvoidsRainbowMatching (by omega))

/-- Fixed-uniformity sharp bounds: for any fixed uniformity `r ≥ 3`,
there exist positive constants `c_r` and `C_r` such that
`c_r * t ^ r ≤ f(r, t) ≤ F(r, t) ≤ C_r * t ^ r` holds for all `t ≥ 2`. -/
theorem exists_bounds_fixed_r {r : ℕ} (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℕ, 2 ≤ t →
      c * (t : ℝ) ^ r ≤ (partiteRainbowMatchingEx r t : ℝ) ∧
      (partiteRainbowMatchingEx r t : ℝ) ≤ (rainbowMatchingEx r t : ℝ) ∧
      (rainbowMatchingEx r t : ℝ) ≤ C * (t : ℝ) ^ r := by
  have h3r_pos : (0 : ℝ) < (3 * r : ℝ) := by positivity
  refine ⟨((3 * r : ℝ) ^ r)⁻¹, ((r + 1 : ℝ) ^ r), by positivity, by positivity, fun t ht ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases ht3r : 3 * r ≤ t
    · have hle_nat : (t / r - 1) ^ r ≤ partiteRainbowMatchingEx r t :=
        le_partiteRainbowMatchingEx_fixed_r hr (by omega)
      have hmul_nat : t ≤ 3 * r * (t / r - 1) := by
        have hq : 3 ≤ t / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hlt : t < r * (t / r + 1) := by
          have := Nat.div_add_mod t r
          have := Nat.mod_lt t (by omega : 0 < r)
          nlinarith
        have hstep : r * (t / r + 1) ≤ 3 * r * (t / r - 1) := by
          have h3 : t / r + 1 ≤ 3 * (t / r - 1) := by omega
          calc r * (t / r + 1) ≤ r * (3 * (t / r - 1)) := Nat.mul_le_mul_left r h3
            _ = 3 * r * (t / r - 1) := by ring
        omega
      have hpow_nat : t ^ r ≤ (3 * r) ^ r * (t / r - 1) ^ r := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hmul_nat r
      have hpow_real : (t : ℝ) ^ r ≤ (3 * r : ℝ) ^ r * (partiteRainbowMatchingEx r t : ℝ) := by
        have h1 : (t : ℝ) ^ r ≤ ((3 * r : ℕ) : ℝ) ^ r * (((t / r - 1) ^ r : ℕ) : ℝ) := by
          exact_mod_cast hpow_nat
        have h2 : (((t / r - 1) ^ r : ℕ) : ℝ) ≤ (partiteRainbowMatchingEx r t : ℝ) := by
          exact_mod_cast hle_nat
        push_cast at h1 h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [inv_mul_le_iff₀ (pow_pos h3r_pos r)]
      exact hpow_real
    · have h1 : (1 : ℝ) ≤ (partiteRainbowMatchingEx r t : ℝ) := by
        exact_mod_cast one_le_partiteRainbowMatchingEx (by omega) ht
      have ht_le : (t : ℝ) ≤ (3 * r : ℝ) := by exact_mod_cast (by omega : t ≤ 3 * r)
      have hpow_le : (t : ℝ) ^ r ≤ (3 * r : ℝ) ^ r :=
        pow_le_pow_left₀ (by positivity) ht_le r
      calc ((3 * r : ℝ) ^ r)⁻¹ * (t : ℝ) ^ r
          ≤ ((3 * r : ℝ) ^ r)⁻¹ * (3 * r : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero r h3r_pos.ne')
        _ ≤ (partiteRainbowMatchingEx r t : ℝ) := h1
  · exact_mod_cast partiteRainbowMatchingEx_le_rainbowMatchingEx ht
  · have hub : rainbowMatchingEx r t ≤ (t * r + t) ^ r :=
      rainbowMatchingEx_le_mul_add_pow (by omega) ht
    have hub_real : (rainbowMatchingEx r t : ℝ) ≤ ((t * r + t : ℕ) : ℝ) ^ r := by
      exact_mod_cast hub
    have hfactor : ((t * r + t : ℕ) : ℝ) ^ r = (r + 1 : ℝ) ^ r * (t : ℝ) ^ r := by
      rw [← mul_pow]; congr 1; push_cast; ring
    exact hub_real.trans_eq hfactor

end FixedUniformity

/-! ### Fixed-matching-size extremal bounds (Section 1 & Section 4.1–4.3) -/

section FixedMatchingSize

/-- Fixed-matching-size lower bound for `F(r, t)`: for any fixed
`t ≥ 2`, there exists `D_t ≥ 0` such that for all `r ≥ 2`,
`F(r, t) ≥ (t^t / (t - 1)^(t - 1))^(r - D_t * √r)`. -/
theorem rainbowMatchingEx_fixed_t_lower {t : ℕ} (ht : 2 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ, 2 ≤ r →
      ((t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1)) ^ ((r : ℝ) - D * Real.sqrt (r : ℝ)) ≤
        (rainbowMatchingEx r t : ℝ) := by
  obtain ⟨D, hD, hmain⟩ := exists_matchings_fixed_t_stronger t ht
  refine ⟨D, hD, fun r hr ↦ ?_⟩
  obtain ⟨N, M, hN_lb, hM, hconst⟩ := hmain r hr
  have hno : ¬ HasRainbowMatching t M := by
    rw [hasRainbowMatching_def]
    rintro ⟨idx, e, hidx, he, hdisj⟩
    have h01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact h01 (hidx (hconst idx e he hdisj ⟨0, by omega⟩ ⟨1, by omega⟩))
  have havoid : AvoidsRainbowMatching r t N := avoidsRainbowMatching_of_exists hM hno
  have hN_le : N ≤ rainbowMatchingEx r t :=
    le_rainbowMatchingEx_of_bddAbove havoid (bddAbove_avoidsRainbowMatching ht)
  exact hN_lb.trans (by exact_mod_cast hN_le)

/-- Fixed-matching-size bounds for `f(r, t)`: for any fixed `t ≥ 2`,
there exists `D_t ≥ 0` such that for all `r ≥ 2`,
`t^(r - D_t * √r) ≤ f(r, t) ≤ (t - 1) * t^r`. -/
theorem partiteRainbowMatchingEx_fixed_t_bounds {t : ℕ} (ht : 2 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ, 2 ≤ r →
      (t : ℝ) ^ ((r : ℝ) - D * Real.sqrt (r : ℝ)) ≤ (partiteRainbowMatchingEx r t : ℝ) ∧
      (partiteRainbowMatchingEx r t : ℝ) ≤ ((t : ℝ) - 1) * (t : ℝ) ^ r := by
  obtain ⟨D, hD, hlow⟩ := exists_partiteAvoidsRainbowMatching_fixed_t ht
  refine ⟨D, hD, fun r hr ↦ ?_⟩
  obtain ⟨N, hN_lb, hpart⟩ := hlow r hr
  refine ⟨?_, ?_⟩
  · have hN_le : N ≤ partiteRainbowMatchingEx r t :=
      le_partiteRainbowMatchingEx_of_bddAbove hpart (bddAbove_partiteAvoidsRainbowMatching ht)
    exact hN_lb.trans (by exact_mod_cast hN_le)
  · have hub : (partiteRainbowMatchingEx r t : ℝ) ≤ (((t - 1) * t ^ r : ℕ) : ℝ) := by
      exact_mod_cast partiteRainbowMatchingEx_le_mul_pow (r := r) ht
    have hcast : (((t - 1) * t ^ r : ℕ) : ℝ) = ((t : ℝ) - 1) * (t : ℝ) ^ r := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, Nat.cast_pow]
    exact hub.trans_eq hcast

end FixedMatchingSize

/-! ### Simple explicit lower bounds on `F(r, t)` and `f(r, t)` (Section 4.4) -/

section SimpleBounds

/-- Simple explicit lower bound for `F(r, t)` in the even-uniformity case: for any `t ≥ 2` and
any even `r ≥ 2`,
`F(r, t) ≥ Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)`. -/
theorem rainbowMatchingEx_ge_choose_mul_pow_even {r t : ℕ}
    (hr : 2 ≤ r) (hreven : Even r) (ht : 2 ≤ t) :
    Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1) ≤ rainbowMatchingEx r t := by
  obtain ⟨M, hM, hno⟩ := exists_matchings_avoiding_rainbow_even hr hreven ht
  have havoid : AvoidsRainbowMatching r t (Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)) :=
    avoidsRainbowMatching_of_exists (H := complete r (Fin (t * r)))
      (fun j ↦ isSizedMatching_iff.mpr ⟨(hM j).1, (hM j).2.2, (hM j).2.1⟩)
      (hasRainbowMatching_iff.not.mpr hno)
  exact le_rainbowMatchingEx_of_bddAbove havoid (bddAbove_avoidsRainbowMatching ht)

/-- Simple explicit lower bound for `F(r, t)` in the odd-uniformity case: for any `t ≥ 2` and
any odd `r ≥ 3`,
`F(r, t) ≥ Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)`. -/
theorem rainbowMatchingEx_ge_choose_mul_pow_odd {r t : ℕ}
    (hr : 3 ≤ r) (hrodd : Odd r) (ht : 2 ≤ t) :
    Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2) ≤ rainbowMatchingEx r t := by
  obtain ⟨M, hM, hno⟩ := exists_matchings_avoiding_rainbow_odd hr hrodd ht
  have havoid :
      AvoidsRainbowMatching r t (Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)) :=
    avoidsRainbowMatching_of_exists (H := complete r (Fin (t * r)))
      (fun j ↦ isSizedMatching_iff.mpr ⟨(hM j).1, (hM j).2.2, (hM j).2.1⟩)
      (hasRainbowMatching_iff.not.mpr hno)
  exact le_rainbowMatchingEx_of_bddAbove havoid (bddAbove_avoidsRainbowMatching ht)

/-- Simple explicit lower bound for `f(r, t)` in the odd-uniformity case: for any `t ≥ 2` and
any odd `r ≥ 3`,
`f(r, t) ≥ √(t * (t - 1)) ^ (r - 1)`. -/
theorem partiteRainbowMatchingEx_ge_sqrt_pow_odd {r t : ℕ}
    (hr : 3 ≤ r) (hrodd : Odd r) (ht : 2 ≤ t) :
    Real.sqrt ((t : ℝ) * ((t : ℝ) - 1)) ^ (r - 1) ≤ (partiteRainbowMatchingEx r t : ℝ) := by
  obtain ⟨H, hp, M, hM, hno⟩ := exists_partite_matchings_avoiding_rainbow_odd hr hrodd ht
  have hpart : PartiteAvoidsRainbowMatching r t ((t * (t - 1)) ^ ((r - 1) / 2)) :=
    partiteAvoidsRainbowMatching_of_exists ((isPartiteUniform_def _).mpr hp)
      (fun j ↦ isSizedMatching_iff.mpr ⟨(hM j).1, (hM j).2.2, (hM j).2.1⟩)
      (hasRainbowMatching_iff.not.mpr hno)
  have hle : (t * (t - 1)) ^ ((r - 1) / 2) ≤ partiteRainbowMatchingEx r t :=
    le_partiteRainbowMatchingEx_of_bddAbove hpart (bddAbove_partiteAvoidsRainbowMatching ht)
  rw [sqrt_mul_pred_pow_of_odd hrodd (by omega)]
  exact_mod_cast hle

/-- Simple explicit lower bound for `f(r, t)` in the even-uniformity case: for any `t ≥ 2` and
any even `r ≥ 4`,
`f(r, t) ≥ √(t * (t - 1)) ^ (r - 2)`. -/
theorem partiteRainbowMatchingEx_ge_sqrt_pow_even {r t : ℕ}
    (hr : 4 ≤ r) (hreven : Even r) (ht : 2 ≤ t) :
    Real.sqrt ((t : ℝ) * ((t : ℝ) - 1)) ^ (r - 2) ≤ (partiteRainbowMatchingEx r t : ℝ) := by
  obtain ⟨H, hp, M, hM, hno⟩ := exists_partite_matchings_avoiding_rainbow_even hr hreven ht
  have hpart : PartiteAvoidsRainbowMatching r t ((t * (t - 1)) ^ ((r - 2) / 2)) :=
    partiteAvoidsRainbowMatching_of_exists ((isPartiteUniform_def _).mpr hp)
      (fun j ↦ isSizedMatching_iff.mpr ⟨(hM j).1, (hM j).2.2, (hM j).2.1⟩)
      (hasRainbowMatching_iff.not.mpr hno)
  have hle : (t * (t - 1)) ^ ((r - 2) / 2) ≤ partiteRainbowMatchingEx r t :=
    le_partiteRainbowMatchingEx_of_bddAbove hpart (bddAbove_partiteAvoidsRainbowMatching ht)
  rw [sqrt_mul_pred_pow_of_even hreven (by omega)]
  exact_mod_cast hle

end SimpleBounds

end Papers.arxiv_2212_07580
