module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglin Chen, Tongyang Xu, Izzat Darwazeh,
   "Index Modulation Pattern Design for Non-Orthogonal Multicarrier Signal Waveforms",
   arXiv:2204.08213 (v1), https://arxiv.org/abs/2204.08213. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08213.WaveformAndPapr

import Mathlib.Tactic.FinCases

/-!
# Guard-Subcarrier Pattern Design, Inter-Subblock Spacing, and SEFDM-IM Schemes

This module formalizes Section III of Chen, Xu, and Darwazeh (`arXiv:2204.08213v1`), proving
the inter-subblock separation and ICI-reduction theorems across `concatSubblocks`, the
modulation cardinality conservation conditions for `SEFDM-IM-3`, lookup-table properties across
Tables I–IV, all nine concrete `SubblockCodebook` families (`[4,1]`, `[4,2]`, `[4,3]`,
`[4,(1,2)]`, and `[4,(2,3)]`), guard-zero and noiseless injectivity theorems for all nine
codebooks, repetition Euclidean distance gains, average subblock energy conservation (`= 4`),
and unit expected sample power across SEFDM/OFDM codebooks.

## Main declarations

* `Papers.arxiv_2204_08213.interSubblock_dist_ge_two_of_guard` and
  `Papers.arxiv_2204_08213.natAbs_sub_subblockIndex_ge_two_of_guard`: minimum active-carrier
  spacing `≥ 2` across subblock boundaries under `HasGuardLastSubcarrier`.
* `Papers.arxiv_2204_08213.norm_sefdmCorrelationMatrix_sep_two_lt_sep_one`,
  `Papers.arxiv_2204_08213.norm_sefdmCorrelationMatrix_sep_two_eq_sep_one_at_threshold`, and
  `Papers.arxiv_2204_08213.norm_sefdmCorrelationMatrix_sep_two_lt_sep_one_nbIot`: sharp strict
  ICI magnitude reduction at subcarrier separation `2` versus separation `1` across the exact
  regime `2 ≤ N` and `0 < α < N / (N + 1)` (covering all seven NB-IoT benchmark factors `α`),
  together with equality `1 / N` at `α = N / (N + 1)`.
* `Papers.arxiv_2204_08213.SefdmIm3Params412.distinct_of_one_lt`,
  `Papers.arxiv_2204_08213.SefdmIm3Params423.distinct_of_one_lt`,
  `Papers.arxiv_2204_08213.SefdmIm3Params412.dataBits_eq`, and
  `Papers.arxiv_2204_08213.SefdmIm3Params423.dataBits_eq`: `SEFDM-IM-3` cardinality and
  data-bit conservation laws (Eqs. `(21)`–`(24)`).
* `Papers.arxiv_2204_08213.traditional41Codebook`, `traditional42Codebook`,
  `traditional43Codebook`, `proposed412SignalingCodebook`, `proposed412RepetitionCodebook`,
  `proposed412MixedCodebook`, `proposed423SignalingCodebook`, `proposed423RepetitionCodebook`,
  and `proposed423MixedCodebook`: concrete `SubblockCodebook` constructors with guard-zero,
  noiseless injectivity, repetition distance, and expected sample power theorems.

## Source correspondence

* Section III-A, Table I (lines 280–305): `table1Patterns_props`, `traditional41Codebook`.
* Section III-B, Table II, Eqs. `(21)`–`(22)` (`\eqref{eq:412_condition1}`–
  `\eqref{eq:412_condition2}`, lines 307–346): `interSubblock_dist_ge_two_of_guard`,
  `natAbs_sub_subblockIndex_ge_two_of_guard`, `table2Patterns_guard`,
  `proposed412SignalingCodebook`, `proposed412RepetitionCodebook`, `proposed412MixedCodebook`,
  `proposed412Repetition_pattern2_sq_dist_double`.
* Section III-B, Table III, Eqs. `(23)`–`(24)` (`\eqref{eq:condition1}`–`\eqref{eq:condition2}`,
  lines 349–386): `table3Patterns_guard`, `proposed423SignalingCodebook`,
  `proposed423RepetitionCodebook`, `proposed423MixedCodebook`,
  `proposed423Repetition_pattern2_sq_dist_double`.
* Section IV-A–IV-C, Table IV (lines 412–440): `table42Patterns_props`, `traditional42Codebook`,
  `table4Patterns_props`, `traditional43Codebook`.

## Formalization Notes

None for the pattern-design tables and algebraic cardinality conditions in Section III.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_08213

/-! ### Guard-subcarrier principle and inter-subblock spacing -/

/-- Every active subcarrier of a guard-constrained pattern has index `< K - 1`. -/
theorem active_lt_sub_one_of_guard {K : ℕ} (hK : 0 < K) {I : Fin K → ZMod 2}
    (hguard : HasGuardLastSubcarrier hK I) {ρ : Fin K} (hρ : I ρ = 1) : ρ.1 < K - 1 := by
  rw [hasGuardLastSubcarrier_def] at hguard
  have hne : ρ ≠ ⟨K - 1, Nat.sub_lt hK one_pos⟩ :=
    fun h ↦ one_ne_zero (hρ.symm.trans (h ▸ hguard))
  have hne_val : ρ.1 ≠ K - 1 := fun h ↦ hne (Fin.ext h)
  omega

/-- Inter-subblock minimum spacing theorem: if every subblock satisfies `HasGuardLastSubcarrier`,
then any active subcarrier in subblock `g₁` and any subcarrier in a strictly later subblock `g₂`
(`g₁ < g₂`) are separated by at least `2` positions in the concatenated `G * K` block, preventing
adjacent active carriers across subblock boundaries. -/
theorem interSubblock_dist_ge_two_of_guard {G K : ℕ} (hK : 0 < K)
    (I : Fin G → Fin K → ZMod 2) (hguard : ∀ g : Fin G, HasGuardLastSubcarrier hK (I g))
    {g₁ g₂ : Fin G} (hg : g₁ < g₂) {ρ₁ ρ₂ : Fin K} (hρ₁ : I g₁ ρ₁ = 1) :
    (subblockIndex G K g₁ ρ₁).1 + 2 ≤ (subblockIndex G K g₂ ρ₂).1 := by
  have hlt₁ : ρ₁.1 < K - 1 := active_lt_sub_one_of_guard hK (hguard g₁) hρ₁
  have hg_step : g₁.1 + 1 ≤ g₂.1 := Nat.succ_le_of_lt hg
  simp only [val_subblockIndex]
  calc g₁.1 * K + ρ₁.1 + 2 ≤ g₁.1 * K + K := by omega
    _ = (g₁.1 + 1) * K := by ring
    _ ≤ g₂.1 * K := Nat.mul_le_mul_right K hg_step
    _ ≤ g₂.1 * K + ρ₂.1 := Nat.le_add_right _ _

/-- Symmetric inter-subblock separation theorem: under `HasGuardLastSubcarrier`, any two active
subcarriers in distinct subblocks `g₁ ≠ g₂` are separated by absolute index distance at least `2`
in `Fin (G * K)`. -/
theorem natAbs_sub_subblockIndex_ge_two_of_guard {G K : ℕ} (hK : 0 < K)
    (I : Fin G → Fin K → ZMod 2) (hguard : ∀ g : Fin G, HasGuardLastSubcarrier hK (I g))
    {g₁ g₂ : Fin G} (hg : g₁ ≠ g₂) {ρ₁ ρ₂ : Fin K}
    (hρ₁ : I g₁ ρ₁ = 1) (hρ₂ : I g₂ ρ₂ = 1) :
    2 ≤ ((subblockIndex G K g₁ ρ₁).1 - (subblockIndex G K g₂ ρ₂).1 : ℤ).natAbs := by
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · have hle := interSubblock_dist_ge_two_of_guard hK I hguard hlt (ρ₂ := ρ₂) hρ₁; omega
  · have hle := interSubblock_dist_ge_two_of_guard hK I hguard hgt (ρ₂ := ρ₁) hρ₂; omega

/-- Under `HasGuardLastSubcarrier`, no mapped signal `concatSubblocks (fun g ↦ subblockMap ...)`
places nonzero energy on the last subcarrier of any subblock `g`. -/
theorem guard_prevents_adjacent_interSubblock_energy {G K K_A : ℕ} (hK : 0 < K)
    (I : Fin G → Fin K → ZMod 2) (hI : ∀ g : Fin G, (activeSubcarriers (I g)).card = K_A)
    (hguard : ∀ g : Fin G, HasGuardLastSubcarrier hK (I g))
    (P : Fin G → Fin K_A → ℂ) (g : Fin G) :
    concatSubblocks (fun g' ↦ subblockMap (I g') (hI g') (P g'))
      (subblockIndex G K g ⟨K - 1, Nat.sub_lt hK one_pos⟩) = 0 := by
  rw [concatSubblocks_subblockIndex]
  exact subblockMap_apply_inactive (I g) (hI g) (P g)
    ((hasGuardLastSubcarrier_def hK _).mp (hguard g))

/-- Sharp strict ICI magnitude reduction theorem: for `N ≥ 2` and `0 < α < N / (N + 1)`, the
SEFDM correlation magnitude at separation `2` is strictly smaller than at separation `1`. -/
theorem norm_sefdmCorrelationMatrix_sep_two_lt_sep_one {N : ℕ} (hN : 2 ≤ N)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < (N : ℝ) / ((N : ℝ) + 1)) {k₁ k₂ m₁ m₂ : Fin N}
    (hk : (k₂.1 : ℤ) - (k₁.1 : ℤ) = 1) (hm : (m₂.1 : ℤ) - (m₁.1 : ℤ) = 2) :
    ‖sefdmCorrelationMatrix N α m₁ m₂‖ < ‖sefdmCorrelationMatrix N α k₁ k₂‖ := by
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by subst h; omega
  have hm_ne : m₁ ≠ m₂ := fun h ↦ by subst h; omega
  have hNR : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hα_lt1 : α < 1 := hα₁.trans ((div_lt_one hN1).mpr (lt_add_one (N : ℝ)))
  rw [norm_sefdmCorrelationMatrix_eq_sin_ratio hα₀ hα_lt1.le hk_ne,
    norm_sefdmCorrelationMatrix_eq_sin_ratio hα₀ hα_lt1.le hm_ne]
  have hk_sub : (k₁.1 : ℝ) - (k₂.1 : ℝ) = -1 := by
    exact_mod_cast (show (k₁.1 : ℤ) - (k₂.1 : ℤ) = -1 by omega)
  have hm_sub : (m₁.1 : ℝ) - (m₂.1 : ℝ) = -2 := by
    exact_mod_cast (show (m₁.1 : ℤ) - (m₂.1 : ℤ) = -2 by omega)
  rw [hk_sub, hm_sub]
  set θ : ℝ := Real.pi * α; set φ : ℝ := Real.pi * α / N
  have hθ_pos : 0 < θ := mul_pos Real.pi_pos hα₀
  have hθ_lt_pi : θ < Real.pi := by dsimp [θ]; nlinarith [Real.pi_pos]
  have hφ_pos : 0 < φ := div_pos hθ_pos hNR
  have hθ_add_φ : θ + φ < Real.pi := by
    have hmul : α * ((N : ℝ) + 1) < N := (lt_div_iff₀ hN1).mp hα₁
    have hsum : θ + φ = Real.pi * (α * ((N : ℝ) + 1) / N) := by dsimp [θ, φ]; field_simp [hNR.ne']
    rw [hsum]
    calc Real.pi * (α * ((N : ℝ) + 1) / N) < Real.pi * (N / N) := by gcongr
      _ = Real.pi := by rw [div_self hNR.ne', mul_one]
  have hφ_lt_pi_sub : φ < Real.pi / 2 := by
    have hφ_le_θ : φ ≤ θ / 2 := by
      dsimp [θ, φ]; rw [div_le_div_iff₀ hNR two_pos]; nlinarith [hθ_pos]
    linarith [hθ_lt_pi]
  have hφ_lt : φ < Real.pi := lt_trans hφ_lt_pi_sub (half_lt_self Real.pi_pos)
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hsin2φ : 0 < Real.sin (2 * φ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hcosφ : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt_pi_sub⟩
  rw [show Real.pi * α * (-1 : ℝ) = -θ by dsimp [θ]; ring,
    show Real.pi * α * (-2 : ℝ) = -(2 * θ) by dsimp [θ]; ring,
    show -(2 * θ) / N = -(2 * φ) by dsimp [φ]; ring, show -θ / N = -φ by dsimp [φ]; ring,
    Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_neg, abs_neg, abs_neg, abs_neg, abs_neg,
    abs_of_pos hsinθ, abs_of_pos hsinφ, abs_of_pos hsin2φ,
    div_lt_div_iff₀ (mul_pos hNR hsin2φ) (mul_pos hNR hsinφ),
    Real.sin_two_mul θ, Real.sin_two_mul φ, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hsinθ]
  have hcos_upper : Real.cos θ < Real.cos φ :=
    Real.strictAntiOn_cos ⟨hφ_pos.le, hφ_lt.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩
      (by dsimp [θ, φ]; exact div_lt_self hθ_pos (by linarith))
  have hcos_lower : -Real.cos φ < Real.cos θ := by
    rw [← Real.cos_pi_sub φ]
    exact Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt_pi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have habs_cos : |Real.cos θ| < Real.cos φ := abs_lt.mpr ⟨hcos_lower, hcos_upper⟩
  have hfac : 0 < 2 * (N : ℝ) * Real.sin θ * Real.sin φ := by positivity
  nlinarith

/-- Threshold equality at `α = N / (N + 1)`: when `N ≥ 2`, the SEFDM correlation magnitudes at
separation `2` and separation `1` coincide (both equal `1 / N`). -/
theorem norm_sefdmCorrelationMatrix_sep_two_eq_sep_one_at_threshold {N : ℕ} (hN : 2 ≤ N)
    {k₁ k₂ m₁ m₂ : Fin N}
    (hk : (k₂.1 : ℤ) - (k₁.1 : ℤ) = 1) (hm : (m₂.1 : ℤ) - (m₁.1 : ℤ) = 2) :
    ‖sefdmCorrelationMatrix N ((N : ℝ) / ((N : ℝ) + 1)) m₁ m₂‖ =
      ‖sefdmCorrelationMatrix N ((N : ℝ) / ((N : ℝ) + 1)) k₁ k₂‖ := by
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by subst h; omega
  have hm_ne : m₁ ≠ m₂ := fun h ↦ by subst h; omega
  have hNR : (0 : ℝ) < N := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set α : ℝ := (N : ℝ) / ((N : ℝ) + 1)
  have hα₀ : 0 < α := div_pos hNR hN1
  have hα₁ : α ≤ 1 := (div_le_one hN1).mpr (by linarith)
  rw [norm_sefdmCorrelationMatrix_eq_sin_ratio hα₀ hα₁ hk_ne,
    norm_sefdmCorrelationMatrix_eq_sin_ratio hα₀ hα₁ hm_ne]
  have hk_sub : (k₁.1 : ℝ) - (k₂.1 : ℝ) = -1 := by
    exact_mod_cast (show (k₁.1 : ℤ) - (k₂.1 : ℤ) = -1 by omega)
  have hm_sub : (m₁.1 : ℝ) - (m₂.1 : ℝ) = -2 := by
    exact_mod_cast (show (m₁.1 : ℤ) - (m₂.1 : ℤ) = -2 by omega)
  rw [hk_sub, hm_sub]
  set φ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hφ_pos : 0 < φ := div_pos Real.pi_pos hN1
  have h2φ_lt_pi : 2 * φ < Real.pi := by
    dsimp [φ]; rw [mul_div_assoc', div_lt_iff₀ hN1]; nlinarith [Real.pi_pos]
  have hsinφ_ne : |Real.sin φ| ≠ 0 :=
    abs_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith)).ne'
  have hsin2φ_ne : |Real.sin (2 * φ)| ≠ 0 :=
    abs_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) h2φ_lt_pi).ne'
  rw [show Real.pi * α * (-1 : ℝ) / N = -φ by dsimp [α, φ]; field_simp [hNR.ne', hN1.ne'],
    show Real.pi * α * (-2 : ℝ) / N = -(2 * φ) by dsimp [α, φ]; field_simp [hNR.ne', hN1.ne'],
    show Real.pi * α * (-1 : ℝ) = -(Real.pi - φ) by dsimp [α, φ]; field_simp [hN1.ne']; ring,
    show Real.pi * α * (-2 : ℝ) = -(2 * Real.pi - 2 * φ) by
      dsimp [α, φ]; field_simp [hN1.ne']; ring,
    Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_pi_sub,
    show Real.sin (2 * Real.pi - 2 * φ) = -Real.sin (2 * φ) by
      rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring]
  simp only [abs_neg]
  rw [show |Real.sin (2 * φ)| / ((N : ℝ) * |Real.sin (2 * φ)|) = 1 / (N : ℝ) by
      field_simp [hNR.ne', hsin2φ_ne],
    show |Real.sin φ| / ((N : ℝ) * |Real.sin φ|) = 1 / (N : ℝ) by field_simp [hNR.ne', hsinφ_ne]]

/-- NB-IoT benchmark corollary (`N = 12`): all seven bandwidth compression factors investigated in
the paper (`3/5, 5/8, 2/3, 27/40, 3/4, 4/5, 9/10`) lie below `12 / 13` and therefore strictly
reduce SEFDM ICI magnitude at subcarrier separation `2` compared to separation `1`. -/
theorem norm_sefdmCorrelationMatrix_sep_two_lt_sep_one_nbIot
    {α : ℝ} (hα : α ∈ ({3 / 5, 5 / 8, 2 / 3, 27 / 40, 3 / 4, 4 / 5, 9 / 10} : Set ℝ))
    {k₁ k₂ m₁ m₂ : Fin 12}
    (hk : (k₂.1 : ℤ) - (k₁.1 : ℤ) = 1) (hm : (m₂.1 : ℤ) - (m₁.1 : ℤ) = 2) :
    ‖sefdmCorrelationMatrix 12 α m₁ m₂‖ < ‖sefdmCorrelationMatrix 12 α k₁ k₂‖ := by
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact norm_sefdmCorrelationMatrix_sep_two_lt_sep_one (by omega) (by norm_num) (by norm_num)
      hk hm

/-! ### Mixed-modulation cardinality conditions for SEFDM-IM-3 -/

/-- Whenever `M_B * M_C = M_A` with `1 < M_B` and `1 < M_C`, the distinguishability condition
`M_B ≠ M_A ∨ M_C ≠ M_A` holds automatically. -/
theorem SefdmIm3Params412.distinct_of_one_lt {M_A M_B M_C : ℕ}
    (hB : 1 < M_B) (hC : 1 < M_C) (hprod : M_B * M_C = M_A) :
    M_B ≠ M_A ∨ M_C ≠ M_A := by
  left; intro h; rw [← h] at hprod
  have hlt : M_B * 1 < M_B * M_C := Nat.mul_lt_mul_of_pos_left hC (by omega); omega

/-- Whenever `1 < M_A`, `1 < M_B`, `1 < M_C`, `1 < M_D`, and `M_B * M_C * M_D = M_A ^ 2`, at
least one of `M_B, M_C, M_D` differs from `M_A`. -/
theorem SefdmIm3Params423.distinct_of_one_lt {M_A M_B M_C M_D : ℕ}
    (hA : 1 < M_A) (hprod : M_B * M_C * M_D = M_A ^ 2) :
    M_B ≠ M_A ∨ M_C ≠ M_A ∨ M_D ≠ M_A := by
  by_contra h; push Not at h; rcases h with ⟨hB, hC, hD⟩; subst hB; subst hC; subst hD
  have h1 : M_D ^ 2 * 1 < M_D ^ 2 * M_D := Nat.mul_lt_mul_of_pos_left hA (pow_pos (by omega) 2)
  nlinarith

/-- Data-bit conservation for `SefdmIm3Params412`: `log₂ M_B + log₂ M_C = log₂ M_A` when
`M_A, M_B, M_C` are powers of two. -/
theorem SefdmIm3Params412.dataBits_eq {eA eB eC : ℕ} (p : SefdmIm3Params412)
    (hA : p.M_A = 2 ^ eA) (hB : p.M_B = 2 ^ eB) (hC : p.M_C = 2 ^ eC) : eB + eC = eA := by
  have hpow : 2 ^ (eB + eC) = 2 ^ eA := by rw [pow_add, ← hB, ← hC, ← hA, p.prod_eq]
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow

/-- Data-bit conservation for `SefdmIm3Params423`: `log₂ M_B + log₂ M_C + log₂ M_D = 2 * log₂ M_A`
when `M_A, M_B, M_C, M_D` are powers of two. -/
theorem SefdmIm3Params423.dataBits_eq {eA eB eC eD : ℕ} (p : SefdmIm3Params423)
    (hA : p.M_A = 2 ^ eA) (hB : p.M_B = 2 ^ eB) (hC : p.M_C = 2 ^ eC) (hD : p.M_D = 2 ^ eD) :
    eB + eC + eD = 2 * eA := by
  have hpow : 2 ^ (eB + eC + eD) = 2 ^ (2 * eA) := by
    rw [pow_add, pow_add, ← hB, ← hC, ← hD, p.prod_eq, hA, ← pow_mul, mul_comm eA 2]
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow

/-! ### Lookup tables and concrete SubblockCodebook constructors -/

/-- The `[4, 1]` lookup table has active-subcarrier count `1` for every pattern, while pattern 1
violates `HasGuardLastSubcarrier` (creating adjacent active carriers across a boundary). -/
theorem table1Patterns_props :
    (∀ u : Fin 4, (activeSubcarriers (table1Patterns u)).card = 1) ∧
    ¬ HasGuardLastSubcarrier (by omega : 0 < 4) (table1Patterns 1) ∧
    (subblockIndex 2 4 0 ⟨3, by omega⟩).1 + 1 = (subblockIndex 2 4 1 ⟨0, by omega⟩).1 := by
  refine ⟨fun u ↦ ?_, ?_, by simp [val_subblockIndex]⟩
  · fin_cases u <;> rw [activeSubcarriers_def] <;> decide
  · rw [hasGuardLastSubcarrier_def]; decide

/-- All four activation patterns in the `[4, 2]` lookup table (`table42Patterns`) have active
subcarrier count `2`, while patterns `1` and `3` violate `HasGuardLastSubcarrier`. -/
theorem table42Patterns_props :
    (∀ u : Fin 4, (activeSubcarriers (table42Patterns u)).card = 2) ∧
    ¬ HasGuardLastSubcarrier (by omega : 0 < 4) (table42Patterns 1) ∧
    ¬ HasGuardLastSubcarrier (by omega : 0 < 4) (table42Patterns 3) := by
  refine ⟨fun u ↦ ?_, ?_, ?_⟩
  · fin_cases u <;> rw [activeSubcarriers_def] <;> decide
  · rw [hasGuardLastSubcarrier_def]; decide
  · rw [hasGuardLastSubcarrier_def]; decide

/-- All four activation patterns in the `[4, (1, 2)]` lookup table satisfy
`HasGuardLastSubcarrier`, with active subcarrier counts `(1, 2, 1, 1)`. -/
theorem table2Patterns_guard :
    (∀ u : Fin 4, HasGuardLastSubcarrier (by omega : 0 < 4) (table2Patterns u)) ∧
    (activeSubcarriers (table2Patterns 0)).card = 1 ∧
    (activeSubcarriers (table2Patterns 1)).card = 2 ∧
    (activeSubcarriers (table2Patterns 2)).card = 1 ∧
    (activeSubcarriers (table2Patterns 3)).card = 1 := by
  refine ⟨fun u ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases u <;> rw [hasGuardLastSubcarrier_def] <;> decide
  all_goals rw [activeSubcarriers_def]; decide

/-- All four activation patterns in the `[4, (2, 3)]` lookup table satisfy
`HasGuardLastSubcarrier`, with active subcarrier counts `(2, 3, 2, 2)`. -/
theorem table3Patterns_guard :
    (∀ u : Fin 4, HasGuardLastSubcarrier (by omega : 0 < 4) (table3Patterns u)) ∧
    (activeSubcarriers (table3Patterns 0)).card = 2 ∧
    (activeSubcarriers (table3Patterns 1)).card = 3 ∧
    (activeSubcarriers (table3Patterns 2)).card = 2 ∧
    (activeSubcarriers (table3Patterns 3)).card = 2 := by
  refine ⟨fun u ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases u <;> rw [hasGuardLastSubcarrier_def] <;> decide
  all_goals rw [activeSubcarriers_def]; decide

/-- All four activation patterns in the `[4, 3]` lookup table have active subcarrier count `3`,
and pattern 0 violates `HasGuardLastSubcarrier`. -/
theorem table4Patterns_props :
    (∀ u : Fin 4, (activeSubcarriers (table4Patterns u)).card = 3) ∧
    ¬ HasGuardLastSubcarrier (by omega : 0 < 4) (table4Patterns 0) := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · fin_cases u <;> rw [activeSubcarriers_def] <;> decide
  · rw [hasGuardLastSubcarrier_def]; decide

/-- Canonical equivalence `Fin M × Fin M ≃ Fin (M ^ 2)`. -/
@[expose] def pairEquiv (M : ℕ) : Fin M × Fin M ≃ Fin (M ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq M).symm)
/-- Canonical equivalence `Fin M × (Fin M × Fin M) ≃ Fin (M ^ 3)`. -/
@[expose] def tripleEquiv (M : ℕ) : Fin M × (Fin M × Fin M) ≃ Fin (M ^ 3) :=
  (Equiv.prodCongr (Equiv.refl _) (pairEquiv M)).trans
    (finProdFinEquiv.trans (finCongr (by ring : M * M ^ 2 = M ^ 3)))
/-- Canonical equivalence `Fin p.M_B × Fin p.M_C ≃ Fin p.M_A` for `[4, (1, 2)]` mixed IM. -/
@[expose] def mixed412Equiv (p : SefdmIm3Params412) : Fin p.M_B × Fin p.M_C ≃ Fin p.M_A :=
  finProdFinEquiv.trans (finCongr p.prod_eq)
/-- Canonical equivalence `(Fin p.M_B × Fin p.M_C) × Fin p.M_D ≃ Fin (p.M_A ^ 2)` for
`[4, (2, 3)]` mixed IM. -/
@[expose] def mixed423Equiv (p : SefdmIm3Params423) :
    (Fin p.M_B × Fin p.M_C) × Fin p.M_D ≃ Fin (p.M_A ^ 2) :=
  ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans (finCongr p.prod_eq)

/-- Four-subcarrier vector layout for traditional `[4, 1]` index modulation. -/
@[expose] def vec41 (u : Fin 4) (z : ℂ) : Fin 4 → ℂ := match u with
  | 0 => ![z, 0, 0, 0] | 1 => ![0, 0, 0, z] | 2 => ![0, z, 0, 0] | 3 => ![0, 0, z, 0]
/-- Four-subcarrier vector layout for traditional `[4, 2]` index modulation. -/
@[expose] def vec42 (u : Fin 4) (a b : ℂ) : Fin 4 → ℂ := match u with
  | 0 => ![a, b, 0, 0] | 1 => ![0, 0, a, b] | 2 => ![a, 0, b, 0] | 3 => ![0, a, 0, b]
/-- Four-subcarrier vector layout for traditional `[4, 3]` index modulation. -/
@[expose] def vec43 (u : Fin 4) (a b c : ℂ) : Fin 4 → ℂ := match u with
  | 0 => ![0, a, b, c] | 1 => ![a, b, c, 0] | 2 => ![a, 0, b, c] | 3 => ![a, b, 0, c]
/-- Four-subcarrier vector layout for proposed `[4, (1, 2)]` index modulation. -/
@[expose] def vec412 (u : Fin 4) (a b c : ℂ) : Fin 4 → ℂ := match u with
  | 0 => ![a, 0, 0, 0] | 1 => ![b, 0, c, 0] | 2 => ![0, a, 0, 0] | 3 => ![0, 0, a, 0]
/-- Four-subcarrier vector layout for proposed `[4, (2, 3)]` index modulation. -/
@[expose] def vec423 (u : Fin 4) (a₁ a₂ b c d : ℂ) : Fin 4 → ℂ := match u with
  | 0 => ![0, a₁, a₂, 0] | 1 => ![b, c, d, 0] | 2 => ![a₁, 0, a₂, 0] | 3 => ![a₁, a₂, 0, 0]

/-- Concrete `SubblockCodebook` for traditional `[4, 1]` IM with an `M`-ary constellation `Υ`
scaled by `√4 = 2`. -/
@[expose] noncomputable def traditional41Codebook {M : ℕ} (L₂ : ℕ)
    (dataBit : Fin M → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ : Constellation M) : SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := M; activationPattern := table1Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d := vec41 u (powerScaledConstellation 4 1 (by omega) one_pos Υ d)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for traditional/OFDM-IM `[4, 2]` with an `M`-ary constellation
`Υ` scaled by `√2`, using the four 2-active patterns `{0,1}, {2,3}, {0,2}, {1,3}` on `Fin 4`. -/
@[expose] noncomputable def traditional42Codebook {M : ℕ} (L₂ : ℕ)
    (dataBit : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ : Constellation M) : SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := M ^ 2; activationPattern := table42Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
    let q := (pairEquiv M).symm d; vec42 u (s₂ q.1) (s₂ q.2)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for traditional `[4, 3]` IM with an `M`-ary constellation `Υ`
scaled by `√(4 / 3)`. -/
@[expose] noncomputable def traditional43Codebook {M : ℕ} (L₂ : ℕ)
    (dataBit : Fin (M ^ 3) → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ : Constellation M) : SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := M ^ 3; activationPattern := table4Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
    let t := (tripleEquiv M).symm d; vec43 u (s₃ t.1) (s₃ t.2.1) (s₃ t.2.2)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for signalling-symbol `[4, (1, 2)]` IM (`SEFDM-IM-1`) with
known signalling symbol `sig` on subcarrier `0` of pattern 2 (power-scaled by `√2` in pattern 2
and `√4 = 2` in patterns 1, 3, 4). -/
@[expose] noncomputable def proposed412SignalingCodebook {M : ℕ} (L₂ : ℕ)
    (dataBit : Fin M → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ : Constellation M) (sig : ℂ) : SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := M; activationPattern := table2Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    vec412 u (powerScaledConstellation 4 1 (by omega) one_pos Υ d)
      ((Real.sqrt 2 : ℂ) * sig) (powerScaledConstellation 4 2 (by omega) (by omega) Υ d)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for repetition-coded `[4, (1, 2)]` IM (`SEFDM-IM-2`), repeating
the data symbol in pattern 2 (power-scaled by `√2` per active carrier). -/
@[expose] noncomputable def proposed412RepetitionCodebook {M : ℕ} (L₂ : ℕ)
    (dataBit : Fin M → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ : Constellation M) : SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := M; activationPattern := table2Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ d
    vec412 u (powerScaledConstellation 4 1 (by omega) one_pos Υ d) s₂ s₂
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for mixed-modulation `[4, (1, 2)]` IM (`SEFDM-IM-3`), mapping
pattern 2 via `Υ_B × Υ_C` using `p.prod_eq : p.M_B * p.M_C = p.M_A`. -/
@[expose] noncomputable def proposed412MixedCodebook (p : SefdmIm3Params412) (L₂ : ℕ)
    (dataBit : Fin p.M_A → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ_A : Constellation p.M_A) (Υ_B : Constellation p.M_B) (Υ_C : Constellation p.M_C) :
    SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := p.M_A; activationPattern := table2Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    let bc := (mixed412Equiv p).symm d
    vec412 u (powerScaledConstellation 4 1 (by omega) one_pos Υ_A d)
      (powerScaledConstellation 4 2 (by omega) (by omega) Υ_B bc.1)
      (powerScaledConstellation 4 2 (by omega) (by omega) Υ_C bc.2)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for signalling-symbol `[4, (2, 3)]` IM (`SEFDM-IM-1`), with
known signalling symbol `sig` on subcarrier `0` of pattern 2. -/
@[expose] noncomputable def proposed423SignalingCodebook {M : ℕ} (L₂ : ℕ)
    (dataBit : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ : Constellation M) (sig : ℂ) : SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := M ^ 2; activationPattern := table3Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
    let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
    let q := (pairEquiv M).symm d
    vec423 u (s₂ q.1) (s₂ q.2) ((Real.sqrt ((4 : ℝ) / 3) : ℂ) * sig) (s₃ q.1) (s₃ q.2)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for repetition-coded `[4, (2, 3)]` IM (`SEFDM-IM-2`), repeating
the first data symbol across subcarriers `0` and `1` in pattern 2. -/
@[expose] noncomputable def proposed423RepetitionCodebook {M : ℕ} (L₂ : ℕ)
    (dataBit : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ : Constellation M) : SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := M ^ 2; activationPattern := table3Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
    let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
    let q := (pairEquiv M).symm d; vec423 u (s₂ q.1) (s₂ q.2) (s₃ q.1) (s₃ q.1) (s₃ q.2)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Concrete `SubblockCodebook` for mixed-modulation `[4, (2, 3)]` IM (`SEFDM-IM-3`), mapping
pattern 2 via `Υ_B × Υ_C × Υ_D` using `p.prod_eq : p.M_B * p.M_C * p.M_D = p.M_A ^ 2`. -/
@[expose] noncomputable def proposed423MixedCodebook (p : SefdmIm3Params423) (L₂ : ℕ)
    (dataBit : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2) (hdataBit : Function.Bijective dataBit)
    (Υ_A : Constellation p.M_A) (Υ_B : Constellation p.M_B)
    (Υ_C : Constellation p.M_C) (Υ_D : Constellation p.M_D) :
    SubblockCodebook 4 2 L₂ where
  patternCount := 4; dataCount := p.M_A ^ 2; activationPattern := table3Patterns
  indexBit := twoIndexBits; dataBit := dataBit
  indexBit_bijective := twoIndexBits_bijective; dataBit_bijective := hdataBit
  subblockVector u d :=
    let sA := powerScaledConstellation 4 2 (by omega) (by omega) Υ_A
    let q := (pairEquiv p.M_A).symm d; let bcd := (mixed423Equiv p).symm d
    vec423 u (sA q.1) (sA q.2) (powerScaledConstellation 4 3 (by omega) (by omega) Υ_B bcd.1.1)
      (powerScaledConstellation 4 3 (by omega) (by omega) Υ_C bcd.1.2)
      (powerScaledConstellation 4 3 (by omega) (by omega) Υ_D bcd.2)
  inactive_eq_zero u _ ρ h0 := by
    fin_cases u <;> fin_cases ρ <;> first | rfl | exact absurd h0 (by revert h0; decide)

/-- Every index-bit class `{u | twoIndexBits u l = b}` has cardinality `2` (hence is nonempty
for max-log bounds). -/
theorem card_indexPatternClass_twoIndexBits (l : Fin 2) (b : ZMod 2) :
    (Finset.univ.filter (fun u : Fin 4 ↦ twoIndexBits u l = b)).card = 2 := by
  fin_cases l <;> fin_cases b <;> decide

/-- Every subblock vector of `proposed412SignalingCodebook` vanishes on guard subcarrier `3`. -/
theorem proposed412SignalingCodebook_guard_zero {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) (sig : ℂ)
    (u : Fin (proposed412SignalingCodebook L₂ db hdb Υ sig).patternCount)
    (d : Fin (proposed412SignalingCodebook L₂ db hdb Υ sig).dataCount) :
    (proposed412SignalingCodebook L₂ db hdb Υ sig).subblockVector u d 3 = 0 :=
  (proposed412SignalingCodebook L₂ db hdb Υ sig).guard_subblockVector_eq_zero
    (by omega) (fun u' ↦ table2Patterns_guard.1 u') u d

/-- Every subblock vector of `proposed412RepetitionCodebook` vanishes on guard subcarrier `3`. -/
theorem proposed412RepetitionCodebook_guard_zero {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (u : Fin (proposed412RepetitionCodebook L₂ db hdb Υ).patternCount)
    (d : Fin (proposed412RepetitionCodebook L₂ db hdb Υ).dataCount) :
    (proposed412RepetitionCodebook L₂ db hdb Υ).subblockVector u d 3 = 0 :=
  (proposed412RepetitionCodebook L₂ db hdb Υ).guard_subblockVector_eq_zero
    (by omega) (fun u' ↦ table2Patterns_guard.1 u') u d

/-- Every subblock vector of `proposed412MixedCodebook` vanishes on guard subcarrier `3`. -/
theorem proposed412MixedCodebook_guard_zero (p : SefdmIm3Params412) (L₂ : ℕ)
    (db : Fin p.M_A → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ_A : Constellation p.M_A)
    (Υ_B : Constellation p.M_B) (Υ_C : Constellation p.M_C)
    (u : Fin (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C).patternCount)
    (d : Fin (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C).dataCount) :
    (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C).subblockVector u d 3 = 0 :=
  (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C).guard_subblockVector_eq_zero
    (by omega) (fun u' ↦ table2Patterns_guard.1 u') u d

/-- Every subblock vector of `proposed423SignalingCodebook` vanishes on guard subcarrier `3`. -/
theorem proposed423SignalingCodebook_guard_zero {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (sig : ℂ) (u : Fin (proposed423SignalingCodebook L₂ db hdb Υ sig).patternCount)
    (d : Fin (proposed423SignalingCodebook L₂ db hdb Υ sig).dataCount) :
    (proposed423SignalingCodebook L₂ db hdb Υ sig).subblockVector u d 3 = 0 :=
  (proposed423SignalingCodebook L₂ db hdb Υ sig).guard_subblockVector_eq_zero
    (by omega) (fun u' ↦ table3Patterns_guard.1 u') u d

/-- Every subblock vector of `proposed423RepetitionCodebook` vanishes on guard subcarrier `3`. -/
theorem proposed423RepetitionCodebook_guard_zero {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (u : Fin (proposed423RepetitionCodebook L₂ db hdb Υ).patternCount)
    (d : Fin (proposed423RepetitionCodebook L₂ db hdb Υ).dataCount) :
    (proposed423RepetitionCodebook L₂ db hdb Υ).subblockVector u d 3 = 0 :=
  (proposed423RepetitionCodebook L₂ db hdb Υ).guard_subblockVector_eq_zero
    (by omega) (fun u' ↦ table3Patterns_guard.1 u') u d

/-- Every subblock vector of `proposed423MixedCodebook` vanishes on guard subcarrier `3`. -/
theorem proposed423MixedCodebook_guard_zero (p : SefdmIm3Params423) (L₂ : ℕ)
    (db : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    (Υ_A : Constellation p.M_A) (Υ_B : Constellation p.M_B) (Υ_C : Constellation p.M_C)
    (Υ_D : Constellation p.M_D)
    (u : Fin (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D).patternCount)
    (d : Fin (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D).dataCount) :
    (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D).subblockVector u d 3 = 0 :=
  (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D).guard_subblockVector_eq_zero
    (by omega) (fun u' ↦ table3Patterns_guard.1 u') u d

private theorem vec41_injective {D : Type*} (s : D → ℂ)
    (hs_inj : Function.Injective s) (hs_nz : ∀ d, s d ≠ 0) :
    Function.Injective (fun p : Fin 4 × D ↦ vec41 p.1 (s p.2)) := by
  rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  have hnz₁ := hs_nz d₁; have hnz₂ := hs_nz d₂
  have heq := hs_inj.eq_iff (a := d₁) (b := d₂)
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [vec41, eq_comm]

private theorem vec42_injective {D : Type*} (s₁ s₂ : D → ℂ)
    (hs_inj : Function.Injective (fun d ↦ (s₁ d, s₂ d)))
    (hs₁_nz : ∀ d, s₁ d ≠ 0) (hs₂_nz : ∀ d, s₂ d ≠ 0) :
    Function.Injective (fun p : Fin 4 × D ↦ vec42 p.1 (s₁ p.2) (s₂ p.2)) := by
  rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  have hz₁₁ := hs₁_nz d₁; have hz₁₂ := hs₁_nz d₂
  have hz₂₁ := hs₂_nz d₁; have hz₂₂ := hs₂_nz d₂
  have heq : (s₁ d₁ = s₁ d₂ ∧ s₂ d₁ = s₂ d₂) ↔ d₁ = d₂ := by
    simpa [Prod.ext_iff] using hs_inj.eq_iff (a := d₁) (b := d₂)
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [vec42, eq_comm]

private theorem vec43_injective {D : Type*} (s₁ s₂ s₃ : D → ℂ)
    (hs_inj : Function.Injective (fun d ↦ (s₁ d, s₂ d, s₃ d)))
    (hs₁_nz : ∀ d, s₁ d ≠ 0) (hs₂_nz : ∀ d, s₂ d ≠ 0) (hs₃_nz : ∀ d, s₃ d ≠ 0) :
    Function.Injective (fun p : Fin 4 × D ↦ vec43 p.1 (s₁ p.2) (s₂ p.2) (s₃ p.2)) := by
  rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  have hz₁₁ := hs₁_nz d₁; have hz₁₂ := hs₁_nz d₂
  have hz₂₁ := hs₂_nz d₁; have hz₂₂ := hs₂_nz d₂
  have hz₃₁ := hs₃_nz d₁; have hz₃₂ := hs₃_nz d₂
  have heq : (s₁ d₁ = s₁ d₂ ∧ s₂ d₁ = s₂ d₂ ∧ s₃ d₁ = s₃ d₂) ↔ d₁ = d₂ := by
    simpa [Prod.ext_iff] using hs_inj.eq_iff (a := d₁) (b := d₂)
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [vec43, eq_comm]

private theorem vec412_injective {D : Type*} (sA sB sC : D → ℂ) (hsA_inj : Function.Injective sA)
    (hsBC_inj : Function.Injective (fun d ↦ (sB d, sC d)))
    (hsA_nz : ∀ d, sA d ≠ 0) (hsB_nz : ∀ d, sB d ≠ 0) (hsC_nz : ∀ d, sC d ≠ 0) :
    Function.Injective (fun p : Fin 4 × D ↦ vec412 p.1 (sA p.2) (sB p.2) (sC p.2)) := by
  rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  have hzA₁ := hsA_nz d₁; have hzA₂ := hsA_nz d₂
  have hzB₁ := hsB_nz d₁; have hzB₂ := hsB_nz d₂
  have hzC₁ := hsC_nz d₁; have hzC₂ := hsC_nz d₂
  have heqA := hsA_inj.eq_iff (a := d₁) (b := d₂)
  have heqBC : (sB d₁ = sB d₂ ∧ sC d₁ = sC d₂) ↔ d₁ = d₂ := by
    simpa [Prod.ext_iff] using hsBC_inj.eq_iff (a := d₁) (b := d₂)
  fin_cases a₁ <;> fin_cases a₂ <;> simp only [vec412] at h0 h1 h2 h3 <;> simp_all [eq_comm]

private theorem vec423_injective {D : Type*} (sA₁ sA₂ sB sC sD : D → ℂ)
    (hsA_inj : Function.Injective (fun d ↦ (sA₁ d, sA₂ d)))
    (hsBCD_inj : Function.Injective (fun d ↦ (sB d, sC d, sD d)))
    (hsA₁_nz : ∀ d, sA₁ d ≠ 0) (hsA₂_nz : ∀ d, sA₂ d ≠ 0)
    (hsB_nz : ∀ d, sB d ≠ 0) (hsC_nz : ∀ d, sC d ≠ 0) (hsD_nz : ∀ d, sD d ≠ 0) :
    Function.Injective
      (fun p : Fin 4 × D ↦ vec423 p.1 (sA₁ p.2) (sA₂ p.2) (sB p.2) (sC p.2) (sD p.2)) := by
  rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  have hzA₁₁ := hsA₁_nz d₁; have hzA₁₂ := hsA₁_nz d₂
  have hzA₂₁ := hsA₂_nz d₁; have hzA₂₂ := hsA₂_nz d₂
  have hzB₁ := hsB_nz d₁; have hzB₂ := hsB_nz d₂
  have hzC₁ := hsC_nz d₁; have hzC₂ := hsC_nz d₂
  have hzD₁ := hsD_nz d₁; have hzD₂ := hsD_nz d₂
  have heqA : (sA₁ d₁ = sA₁ d₂ ∧ sA₂ d₁ = sA₂ d₂) ↔ d₁ = d₂ := by
    simpa [Prod.ext_iff] using hsA_inj.eq_iff (a := d₁) (b := d₂)
  have heqBCD : (sB d₁ = sB d₂ ∧ sC d₁ = sC d₂ ∧ sD d₁ = sD d₂) ↔ d₁ = d₂ := by
    simpa [Prod.ext_iff] using hsBCD_inj.eq_iff (a := d₁) (b := d₂)
  fin_cases a₁ <;> fin_cases a₂ <;> simp only [vec423] at h0 h1 h2 h3 <;> simp_all [eq_comm]

private theorem powerScaled_hasNoZero {M : ℕ} (K_A : ℕ) (hKA : 0 < K_A) {Υ : Constellation M}
    (hΥ : Υ.HasNoZeroSymbol) (m : Fin M) :
    powerScaledConstellation 4 K_A (by omega) hKA Υ m ≠ 0 :=
  ((Constellation.hasNoZeroSymbol_iff _).mp
    (hasNoZeroSymbol_powerScaledConstellation 4 K_A (by omega) hKA hΥ)) m

private theorem pairEquiv_prod_injective {M : ℕ} (s : Fin M → ℂ) (hs : Function.Injective s) :
    Function.Injective (fun d : Fin (M ^ 2) ↦ (s ((pairEquiv M).symm d).1,
      s ((pairEquiv M).symm d).2)) := fun _ _ h ↦
  (pairEquiv M).symm.injective (Prod.ext (hs (Prod.ext_iff.mp h).1) (hs (Prod.ext_iff.mp h).2))

/-- Noiseless injectivity of `traditional41Codebook` whenever `Υ` has no zero symbol. -/
theorem traditional41Codebook_injective {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (Υ : Constellation M) (hΥ : Υ.HasNoZeroSymbol) :
    Function.Injective (Function.uncurry (traditional41Codebook L₂ db hdb Υ).subblockVector) :=
  vec41_injective _ (powerScaledConstellation 4 1 (by omega) one_pos Υ).injective
    (powerScaled_hasNoZero 1 one_pos hΥ)

/-- Noiseless injectivity of `traditional42Codebook` whenever `Υ` has no zero symbol. -/
theorem traditional42Codebook_injective {M : ℕ} (L₂ : ℕ) (db : Fin (M ^ 2) → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (Υ : Constellation M) (hΥ : Υ.HasNoZeroSymbol) :
    Function.Injective (Function.uncurry (traditional42Codebook L₂ db hdb Υ).subblockVector) :=
  vec42_injective _ _
    (pairEquiv_prod_injective _ (powerScaledConstellation 4 2 (by omega) (by omega) Υ).injective)
    (fun d ↦ powerScaled_hasNoZero 2 (by omega) hΥ ((pairEquiv M).symm d).1)
    (fun d ↦ powerScaled_hasNoZero 2 (by omega) hΥ ((pairEquiv M).symm d).2)

/-- Noiseless injectivity of `traditional43Codebook` whenever `Υ` has no zero symbol. -/
theorem traditional43Codebook_injective {M : ℕ} (L₂ : ℕ) (db : Fin (M ^ 3) → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (Υ : Constellation M) (hΥ : Υ.HasNoZeroSymbol) :
    Function.Injective (Function.uncurry (traditional43Codebook L₂ db hdb Υ).subblockVector) := by
  let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
  have hnz := powerScaled_hasNoZero 3 (by omega) hΥ
  exact vec43_injective _ _ _ (fun _ _ h ↦ (tripleEquiv M).symm.injective
    (Prod.ext (s₃.injective (Prod.ext_iff.mp h).1)
      (Prod.ext (s₃.injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1)
        (s₃.injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2))))
    (fun d ↦ hnz ((tripleEquiv M).symm d).1) (fun d ↦ hnz ((tripleEquiv M).symm d).2.1)
    (fun d ↦ hnz ((tripleEquiv M).symm d).2.2)

/-- Noiseless injectivity of `proposed412SignalingCodebook` whenever `Υ` has no zero symbol and
`sig ≠ 0`. -/
theorem proposed412SignalingCodebook_injective {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (Υ : Constellation M) (hΥ : Υ.HasNoZeroSymbol)
    {sig : ℂ} (hsig : sig ≠ 0) :
    Function.Injective
      (Function.uncurry (proposed412SignalingCodebook L₂ db hdb Υ sig).subblockVector) := by
  let s₁ := powerScaledConstellation 4 1 (by omega) one_pos Υ
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  exact vec412_injective _ _ _ s₁.injective
    (fun _ _ h ↦ s₂.injective (Prod.ext_iff.mp h).2) (powerScaled_hasNoZero 1 one_pos hΥ)
    (fun _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) hsig)
    (powerScaled_hasNoZero 2 (by omega) hΥ)

/-- Noiseless injectivity of `proposed412RepetitionCodebook` whenever `Υ` has no zero symbol. -/
theorem proposed412RepetitionCodebook_injective {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (Υ : Constellation M) (hΥ : Υ.HasNoZeroSymbol) :
    Function.Injective
      (Function.uncurry (proposed412RepetitionCodebook L₂ db hdb Υ).subblockVector) := by
  let s₁ := powerScaledConstellation 4 1 (by omega) one_pos Υ
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  exact vec412_injective _ _ _ s₁.injective (fun _ _ h ↦ s₂.injective (Prod.ext_iff.mp h).1)
    (powerScaled_hasNoZero 1 one_pos hΥ) (powerScaled_hasNoZero 2 (by omega) hΥ)
    (powerScaled_hasNoZero 2 (by omega) hΥ)

/-- Noiseless injectivity of `proposed412MixedCodebook` whenever `Υ_A, Υ_B, Υ_C` have no zero
symbols. -/
theorem proposed412MixedCodebook_injective (p : SefdmIm3Params412) (L₂ : ℕ)
    (db : Fin p.M_A → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ_A : Constellation p.M_A)
    (Υ_B : Constellation p.M_B) (Υ_C : Constellation p.M_C)
    (hA : Υ_A.HasNoZeroSymbol) (hB : Υ_B.HasNoZeroSymbol) (hC : Υ_C.HasNoZeroSymbol) :
    Function.Injective
      (Function.uncurry (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C).subblockVector) := by
  let sA := powerScaledConstellation 4 1 (by omega) one_pos Υ_A
  let sB := powerScaledConstellation 4 2 (by omega) (by omega) Υ_B
  let sC := powerScaledConstellation 4 2 (by omega) (by omega) Υ_C
  exact vec412_injective _ _ _ sA.injective
    (fun _ _ h ↦ (mixed412Equiv p).symm.injective
      (Prod.ext (sB.injective (Prod.ext_iff.mp h).1) (sC.injective (Prod.ext_iff.mp h).2)))
    (powerScaled_hasNoZero 1 one_pos hA)
    (fun d ↦ powerScaled_hasNoZero 2 (by omega) hB ((mixed412Equiv p).symm d).1)
    (fun d ↦ powerScaled_hasNoZero 2 (by omega) hC ((mixed412Equiv p).symm d).2)

/-- Noiseless injectivity of `proposed423SignalingCodebook` whenever `Υ` has no zero symbol and
`sig ≠ 0`. -/
theorem proposed423SignalingCodebook_injective {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (hΥ : Υ.HasNoZeroSymbol) {sig : ℂ} (hsig : sig ≠ 0) :
    Function.Injective
      (Function.uncurry (proposed423SignalingCodebook L₂ db hdb Υ sig).subblockVector) := by
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
  have nz2 := powerScaled_hasNoZero 2 (by omega) hΥ
  have nz3 := powerScaled_hasNoZero 3 (by omega) hΥ
  exact vec423_injective _ _ _ _ _ (pairEquiv_prod_injective _ s₂.injective)
    (fun _ _ h ↦ (pairEquiv M).symm.injective
      (Prod.ext (s₃.injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1)
        (s₃.injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)))
    (fun d ↦ nz2 ((pairEquiv M).symm d).1) (fun d ↦ nz2 ((pairEquiv M).symm d).2)
    (fun _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) hsig)
    (fun d ↦ nz3 ((pairEquiv M).symm d).1) (fun d ↦ nz3 ((pairEquiv M).symm d).2)

/-- Noiseless injectivity of `proposed423RepetitionCodebook` whenever `Υ` has no zero symbol. -/
theorem proposed423RepetitionCodebook_injective {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (hΥ : Υ.HasNoZeroSymbol) :
    Function.Injective
      (Function.uncurry (proposed423RepetitionCodebook L₂ db hdb Υ).subblockVector) := by
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
  have nz2 := powerScaled_hasNoZero 2 (by omega) hΥ
  have nz3 := powerScaled_hasNoZero 3 (by omega) hΥ
  exact vec423_injective _ _ _ _ _ (pairEquiv_prod_injective _ s₂.injective)
    (fun _ _ h ↦ (pairEquiv M).symm.injective
      (Prod.ext (s₃.injective (Prod.ext_iff.mp h).1)
        (s₃.injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)))
    (fun d ↦ nz2 ((pairEquiv M).symm d).1) (fun d ↦ nz2 ((pairEquiv M).symm d).2)
    (fun d ↦ nz3 ((pairEquiv M).symm d).1) (fun d ↦ nz3 ((pairEquiv M).symm d).1)
    (fun d ↦ nz3 ((pairEquiv M).symm d).2)

/-- Noiseless injectivity of `proposed423MixedCodebook` whenever `Υ_A, Υ_B, Υ_C, Υ_D` have no
zero symbols. -/
theorem proposed423MixedCodebook_injective (p : SefdmIm3Params423) (L₂ : ℕ)
    (db : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    (Υ_A : Constellation p.M_A) (Υ_B : Constellation p.M_B) (Υ_C : Constellation p.M_C)
    (Υ_D : Constellation p.M_D) (hA : Υ_A.HasNoZeroSymbol) (hB : Υ_B.HasNoZeroSymbol)
    (hC : Υ_C.HasNoZeroSymbol) (hD : Υ_D.HasNoZeroSymbol) :
    Function.Injective
      (Function.uncurry (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D).subblockVector) := by
  let sA := powerScaledConstellation 4 2 (by omega) (by omega) Υ_A
  let sB := powerScaledConstellation 4 3 (by omega) (by omega) Υ_B
  let sC := powerScaledConstellation 4 3 (by omega) (by omega) Υ_C
  let sD := powerScaledConstellation 4 3 (by omega) (by omega) Υ_D
  exact vec423_injective _ _ _ _ _ (pairEquiv_prod_injective _ sA.injective)
    (fun _ _ h ↦ (mixed423Equiv p).symm.injective
      (Prod.ext (Prod.ext (sB.injective (Prod.ext_iff.mp h).1)
          (sC.injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1))
        (sD.injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)))
    (fun d ↦ powerScaled_hasNoZero 2 (by omega) hA ((pairEquiv p.M_A).symm d).1)
    (fun d ↦ powerScaled_hasNoZero 2 (by omega) hA ((pairEquiv p.M_A).symm d).2)
    (fun d ↦ powerScaled_hasNoZero 3 (by omega) hB ((mixed423Equiv p).symm d).1.1)
    (fun d ↦ powerScaled_hasNoZero 3 (by omega) hC ((mixed423Equiv p).symm d).1.2)
    (fun d ↦ powerScaled_hasNoZero 3 (by omega) hD ((mixed423Equiv p).symm d).2)

@[simp] theorem traditional41Codebook_patternCount {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (Υ : Constellation M) :
    (traditional41Codebook L₂ db hdb Υ).patternCount = 4 := rfl
@[simp] theorem traditional41Codebook_dataCount {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (Υ : Constellation M) :
    (traditional41Codebook L₂ db hdb Υ).dataCount = M := rfl
@[simp] theorem traditional42Codebook_patternCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (traditional42Codebook L₂ db hdb Υ).patternCount = 4 := rfl
@[simp] theorem traditional42Codebook_dataCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (traditional42Codebook L₂ db hdb Υ).dataCount = M ^ 2 := rfl
@[simp] theorem traditional43Codebook_patternCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 3) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (traditional43Codebook L₂ db hdb Υ).patternCount = 4 := rfl
@[simp] theorem traditional43Codebook_dataCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 3) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (traditional43Codebook L₂ db hdb Υ).dataCount = M ^ 3 := rfl
@[simp] theorem proposed412SignalingCodebook_patternCount {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (sig : ℂ) : (proposed412SignalingCodebook L₂ db hdb Υ sig).patternCount = 4 := rfl
@[simp] theorem proposed412SignalingCodebook_dataCount {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (sig : ℂ) : (proposed412SignalingCodebook L₂ db hdb Υ sig).dataCount = M := rfl
@[simp] theorem proposed412RepetitionCodebook_patternCount {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (proposed412RepetitionCodebook L₂ db hdb Υ).patternCount = 4 := rfl
@[simp] theorem proposed412RepetitionCodebook_dataCount {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (proposed412RepetitionCodebook L₂ db hdb Υ).dataCount = M := rfl
@[simp] theorem proposed412MixedCodebook_patternCount (p : SefdmIm3Params412) (L₂ : ℕ)
    (db : Fin p.M_A → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (ΥA : Constellation p.M_A)
    (ΥB : Constellation p.M_B) (ΥC : Constellation p.M_C) :
    (proposed412MixedCodebook p L₂ db hdb ΥA ΥB ΥC).patternCount = 4 := rfl
@[simp] theorem proposed412MixedCodebook_dataCount (p : SefdmIm3Params412) (L₂ : ℕ)
    (db : Fin p.M_A → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (ΥA : Constellation p.M_A)
    (ΥB : Constellation p.M_B) (ΥC : Constellation p.M_C) :
    (proposed412MixedCodebook p L₂ db hdb ΥA ΥB ΥC).dataCount = p.M_A := rfl
@[simp] theorem proposed423SignalingCodebook_patternCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (sig : ℂ) : (proposed423SignalingCodebook L₂ db hdb Υ sig).patternCount = 4 := rfl
@[simp] theorem proposed423SignalingCodebook_dataCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (sig : ℂ) : (proposed423SignalingCodebook L₂ db hdb Υ sig).dataCount = M ^ 2 := rfl
@[simp] theorem proposed423RepetitionCodebook_patternCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (proposed423RepetitionCodebook L₂ db hdb Υ).patternCount = 4 := rfl
@[simp] theorem proposed423RepetitionCodebook_dataCount {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M) :
    (proposed423RepetitionCodebook L₂ db hdb Υ).dataCount = M ^ 2 := rfl
@[simp] theorem proposed423MixedCodebook_patternCount (p : SefdmIm3Params423) (L₂ : ℕ)
    (db : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    (ΥA : Constellation p.M_A) (ΥB : Constellation p.M_B) (ΥC : Constellation p.M_C)
    (ΥD : Constellation p.M_D) :
    (proposed423MixedCodebook p L₂ db hdb ΥA ΥB ΥC ΥD).patternCount = 4 := rfl
@[simp] theorem proposed423MixedCodebook_dataCount (p : SefdmIm3Params423) (L₂ : ℕ)
    (db : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    (ΥA : Constellation p.M_A) (ΥB : Constellation p.M_B) (ΥC : Constellation p.M_C)
    (ΥD : Constellation p.M_D) :
    (proposed423MixedCodebook p L₂ db hdb ΥA ΥB ΥC ΥD).dataCount = p.M_A ^ 2 := rfl

/-- Repetition-coding Euclidean distance theorem for `[4, (1, 2)]` (`SEFDM-IM-2`): in pattern `1`
(index `[0, 1]`), repeating the `√2`-scaled data symbol across subcarriers `0` and `2` achieves
twice the squared Euclidean distance of a single unrepeated `√2`-scaled symbol (hence equals
`4 * ‖Υ d₁ - Υ d₂‖ ^ 2`, matching the single-carrier `√4`-scaled pattern energy). -/
theorem proposed412Repetition_pattern2_sq_dist_double {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (d₁ d₂ : Fin M) :
    (∑ ρ : Fin 4,
      ‖(proposed412RepetitionCodebook L₂ db hdb Υ).subblockVector
          ⟨1, by rw [proposed412RepetitionCodebook_patternCount]; decide⟩
          ⟨d₁.1, by rw [proposed412RepetitionCodebook_dataCount]; exact d₁.2⟩ ρ -
        (proposed412RepetitionCodebook L₂ db hdb Υ).subblockVector
          ⟨1, by rw [proposed412RepetitionCodebook_patternCount]; decide⟩
          ⟨d₂.1, by rw [proposed412RepetitionCodebook_dataCount]; exact d₂.2⟩ ρ‖ ^ 2) =
      4 * ‖Υ d₁ - Υ d₂‖ ^ 2 := by
  have hv : ∀ d : Fin M,
      (proposed412RepetitionCodebook L₂ db hdb Υ).subblockVector
        ⟨1, by rw [proposed412RepetitionCodebook_patternCount]; decide⟩
        ⟨d.1, by rw [proposed412RepetitionCodebook_dataCount]; exact d.2⟩ =
      ![powerScaledConstellation 4 2 (by omega) (by omega) Υ d, 0,
        powerScaledConstellation 4 2 (by omega) (by omega) Υ d, 0] := fun d ↦ by
    change vec412 1 (powerScaledConstellation 4 1 (by omega) one_pos Υ ⟨d.1, d.2⟩)
      (powerScaledConstellation 4 2 (by omega) (by omega) Υ ⟨d.1, d.2⟩)
      (powerScaledConstellation 4 2 (by omega) (by omega) Υ ⟨d.1, d.2⟩) = _
    simp [vec412, Fin.eta]
  simp_rw [hv]; rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [powerScaledConstellation_apply, powerScaledConstellation_apply, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num; ring

/-- Repetition-coding Euclidean distance theorem for `[4, (2, 3)]` (`SEFDM-IM-2`): in pattern `1`
(index `[0, 1]`), repeating the first `√(4/3)`-scaled data symbol across subcarriers `0` and `1`
gives `(8 / 3) * ‖Υ q₁.1 - Υ q₂.1‖ ^ 2 + (4 / 3) * ‖Υ q₁.2 - Υ q₂.2‖ ^ 2`. -/
theorem proposed423Repetition_pattern2_sq_dist_double {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (Υ : Constellation M)
    (q₁ q₂ : Fin M × Fin M) :
    let e := pairEquiv M
    let cb := proposed423RepetitionCodebook L₂ db hdb Υ
    (∑ ρ : Fin 4,
      ‖cb.subblockVector ⟨1, by rw [proposed423RepetitionCodebook_patternCount]; decide⟩
          ⟨(e q₁).1, by rw [proposed423RepetitionCodebook_dataCount]; exact (e q₁).2⟩ ρ -
        cb.subblockVector ⟨1, by rw [proposed423RepetitionCodebook_patternCount]; decide⟩
          ⟨(e q₂).1, by rw [proposed423RepetitionCodebook_dataCount]; exact (e q₂).2⟩ ρ‖ ^ 2) =
      (8 / 3 : ℝ) * ‖Υ q₁.1 - Υ q₂.1‖ ^ 2 + (4 / 3 : ℝ) * ‖Υ q₁.2 - Υ q₂.2‖ ^ 2 := by
  intro e cb
  have hv : ∀ q : Fin M × Fin M,
      cb.subblockVector ⟨1, by rw [proposed423RepetitionCodebook_patternCount]; decide⟩
        ⟨(e q).1, by rw [proposed423RepetitionCodebook_dataCount]; exact (e q).2⟩ =
      ![powerScaledConstellation 4 3 (by omega) (by omega) Υ q.1,
        powerScaledConstellation 4 3 (by omega) (by omega) Υ q.1,
        powerScaledConstellation 4 3 (by omega) (by omega) Υ q.2, 0] := fun q ↦ by
    change vec423 1
      (powerScaledConstellation 4 2 (by omega) (by omega) Υ (e.symm (e q)).1)
      (powerScaledConstellation 4 2 (by omega) (by omega) Υ (e.symm (e q)).2)
      (powerScaledConstellation 4 3 (by omega) (by omega) Υ (e.symm (e q)).1)
      (powerScaledConstellation 4 3 (by omega) (by omega) Υ (e.symm (e q)).1)
      (powerScaledConstellation 4 3 (by omega) (by omega) Υ (e.symm (e q)).2) = _
    rw [e.symm_apply_apply]; rfl
  simp_rw [hv]; rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  simp_rw [powerScaledConstellation_apply, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  norm_num; ring

/-! ### Subblock energy conservation and expected SEFDM/OFDM sample power -/

private theorem sum_norm_sq_powerScaled {M : ℕ} (K_A : ℕ) (hKA : 0 < K_A)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    (∑ m : Fin M, ‖powerScaledConstellation 4 K_A (by omega) hKA Υ m‖ ^ 2) =
      ((4 : ℝ) / (K_A : ℝ)) * (M : ℝ) := by
  have havg := avgEnergy_powerScaledConstellation 4 K_A (by omega) hKA Υ
  rw [(Constellation.isUnitEnergy_iff Υ).mp hΥ, mul_one, Constellation.avgEnergy_def] at havg
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact (div_eq_iff (Nat.cast_ne_zero.mpr hM.ne')).mp havg

private theorem sum_norm_sq_powerScaled_one {M : ℕ} {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    (∑ m : Fin M, ‖powerScaledConstellation 4 1 (by omega) one_pos Υ m‖ ^ 2) = 4 * (M : ℝ) := by
  simpa using sum_norm_sq_powerScaled 1 one_pos hΥ

private theorem sum_norm_sq_powerScaled_two {M : ℕ} {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    (∑ m : Fin M, ‖powerScaledConstellation 4 2 (by omega) (by omega) Υ m‖ ^ 2) =
      2 * (M : ℝ) := by
  simpa (config := { zetaDelta := true }) using
    (sum_norm_sq_powerScaled 2 (by omega) hΥ).trans (by norm_num)

private theorem sum_norm_sq_powerScaled_three {M : ℕ} {Υ : Constellation M}
    (hΥ : Υ.IsUnitEnergy) :
    (∑ m : Fin M, ‖powerScaledConstellation 4 3 (by omega) (by omega) Υ m‖ ^ 2) =
      (4 / 3 : ℝ) * (M : ℝ) := by
  simpa using sum_norm_sq_powerScaled 3 (by omega) hΥ

private theorem sum_powerScaled_eq_zero {M : ℕ} (K_A : ℕ) (hKA : 0 < K_A)
    {Υ : Constellation M} (hΥ : Υ.IsZeroMean) :
    (∑ m : Fin M, powerScaledConstellation 4 K_A (by omega) hKA Υ m) = 0 :=
  (Constellation.isZeroMean_iff _).mp (isZeroMean_powerScaledConstellation 4 K_A (by omega) hKA hΥ)

private theorem norm_sq_vec4 (z₀ z₁ z₂ z₃ : ℂ) :
    (∑ ρ : Fin 4, ‖(![z₀, z₁, z₂, z₃] : Fin 4 → ℂ) ρ‖ ^ 2) =
      ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 := by rw [Fin.sum_univ_four]; rfl

private theorem subblockEnergy_eq_four_of_rows {L₁ L₂ D : ℕ} (cb : SubblockCodebook 4 L₁ L₂)
    (hp : cb.patternCount = 4) (hd : cb.dataCount = D) (f : Fin 4 → Fin D → Fin 4 → ℂ)
    (hf : ∀ u d, cb.subblockVector (Fin.cast hp.symm u) (Fin.cast hd.symm d) = f u d)
    (hu : ∀ u : Fin 4, (∑ d : Fin D, ∑ ρ : Fin 4, ‖f u d ρ‖ ^ 2) = 4 * (D : ℝ))
    (hpos : 0 < D) :
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
        ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  have hnum : (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) = ∑ u : Fin 4, ∑ d : Fin D, ∑ ρ : Fin 4, ‖f u d ρ‖ ^ 2 := by
    rw [← (finCongr hp.symm).sum_comp]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr hd.symm).sum_comp]
    exact Finset.sum_congr rfl fun d _ ↦ by simp only [finCongr_apply, hf]
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [hnum, hp, hd]; simp_rw [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; push_cast; field_simp [hD]

private theorem sum_vec412_energy {L₁ L₂ D : ℕ} (cb : SubblockCodebook 4 L₁ L₂)
    (hp : cb.patternCount = 4) (hd : cb.dataCount = D) (sA sB sC : Fin D → ℂ)
    (hf : ∀ u d, cb.subblockVector (Fin.cast hp.symm u) (Fin.cast hd.symm d) =
      vec412 u (sA d) (sB d) (sC d))
    (hA : ∑ d : Fin D, ‖sA d‖ ^ 2 = 4 * (Fintype.card (Fin D) : ℝ))
    (hBC : ∑ d : Fin D, (‖sB d‖ ^ 2 + ‖sC d‖ ^ 2) = 4 * (Fintype.card (Fin D) : ℝ))
    (hpos : 0 < D) :
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  refine subblockEnergy_eq_four_of_rows cb hp hd _ hf (fun u ↦ ?_) hpos
  rw [Fintype.card_fin] at hA hBC
  fin_cases u <;> simp [vec412, Fin.sum_univ_four, hA, hBC]

private theorem sum_vec423_energy {L₁ L₂ D : ℕ} (cb : SubblockCodebook 4 L₁ L₂)
    (hp : cb.patternCount = 4) (hd : cb.dataCount = D) (sA₁ sA₂ sB sC sD : Fin D → ℂ)
    (hf : ∀ u d, cb.subblockVector (Fin.cast hp.symm u) (Fin.cast hd.symm d) =
      vec423 u (sA₁ d) (sA₂ d) (sB d) (sC d) (sD d))
    (hA : ∑ d : Fin D, (‖sA₁ d‖ ^ 2 + ‖sA₂ d‖ ^ 2) = 4 * (Fintype.card (Fin D) : ℝ))
    (hBCD : ∑ d : Fin D, (‖sB d‖ ^ 2 + ‖sC d‖ ^ 2 + ‖sD d‖ ^ 2) = 4 * (Fintype.card (Fin D) : ℝ))
    (hpos : 0 < D) :
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  refine subblockEnergy_eq_four_of_rows cb hp hd _ hf (fun u ↦ ?_) hpos
  rw [Fintype.card_fin] at hA hBCD
  fin_cases u <;> simp [vec423, Fin.sum_univ_four, hA, hBCD]

private theorem sum_equiv_two_sq {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (e : A × B ≃ D) (c₀ c₁ c₂ : ℝ) (f : A → ℝ) (g : B → ℝ)
    (hf : ∑ a, f a = c₁ * (Fintype.card A : ℝ)) (hg : ∑ b, g b = c₂ * (Fintype.card B : ℝ))
    (hcard : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) = (Fintype.card D : ℝ))
    (hc : c₀ + c₁ + c₂ = 4) :
    (∑ d : D, (c₀ + f (e.symm d).1 + g (e.symm d).2)) = 4 * (Fintype.card D : ℝ) := by
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, hf, hg]
  rw [← hcard]; linear_combination (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * hc

private theorem sum_equiv_two_zero_and_orth {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (e : A × B ≃ D) (s₁ : A → ℂ) (s₂ : B → ℂ)
    (hz₁ : ∑ a : A, s₁ a = 0) (hz₂ : ∑ b : B, s₂ b = 0) :
    let q := fun d : D ↦ e.symm d
    (∑ d, s₁ (q d).1) = 0 ∧ (∑ d, s₂ (q d).2) = 0 ∧
    (∑ d, star (s₁ (q d).1) * s₂ (q d).2) = 0 ∧
    (∑ d, star (s₂ (q d).2) * s₁ (q d).1) = 0 := by
  have hsz₁ : ∑ a, star (s₁ a) = 0 := by rw [← star_sum, hz₁, star_zero]
  have hsz₂ : ∑ b, star (s₂ b) = 0 := by rw [← star_sum, hz₂, star_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (rw [← e.sum_comp, Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply])
  · simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hz₁, mul_zero]
  · simp_rw [hz₂, Finset.sum_const_zero]
  · rw [← Finset.sum_mul_sum, hsz₁, zero_mul]
  · rw [Finset.sum_comm, ← Finset.sum_mul_sum, hsz₂, zero_mul]

private theorem vec41_zero_and_orth {D : Type*} [Fintype D] (s : D → ℂ) (hz : ∑ d : D, s d = 0) :
    (∀ ρ : Fin 4, ∑ u : Fin 4, ∑ d : D, vec41 u (s d) ρ = 0) ∧
    (∀ ρ₁ ρ₂ : Fin 4, ρ₁ ≠ ρ₂ →
      ∑ u : Fin 4, ∑ d : D, star (vec41 u (s d) ρ₁) * vec41 u (s d) ρ₂ = 0) := by
  refine ⟨fun ρ ↦ ?_, fun ρ₁ ρ₂ hρ ↦ ?_⟩
  · rw [Fin.sum_univ_four]; fin_cases ρ <;> simp [vec41, hz]
  · rw [Fin.sum_univ_four]
    fin_cases ρ₁ <;> fin_cases ρ₂ <;> first | exact absurd rfl hρ | simp [vec41]

private theorem vec42_zero_and_orth {D : Type*} [Fintype D] (s₁ s₂ : D → ℂ)
    (hz₁ : ∑ d : D, s₁ d = 0) (hz₂ : ∑ d : D, s₂ d = 0)
    (h₁₂ : ∑ d : D, star (s₁ d) * s₂ d = 0) (h₂₁ : ∑ d : D, star (s₂ d) * s₁ d = 0) :
    (∀ ρ : Fin 4, ∑ u : Fin 4, ∑ d : D, vec42 u (s₁ d) (s₂ d) ρ = 0) ∧
    (∀ ρ₁ ρ₂ : Fin 4, ρ₁ ≠ ρ₂ →
      ∑ u : Fin 4, ∑ d : D, star (vec42 u (s₁ d) (s₂ d) ρ₁) * vec42 u (s₁ d) (s₂ d) ρ₂ = 0) := by
  simp only [Complex.star_def] at h₁₂ h₂₁
  refine ⟨fun ρ ↦ ?_, fun ρ₁ ρ₂ hρ ↦ ?_⟩
  · rw [Fin.sum_univ_four]; fin_cases ρ <;> simp [vec42, hz₁, hz₂]
  · rw [Fin.sum_univ_four]
    fin_cases ρ₁ <;> fin_cases ρ₂ <;> first | exact absurd rfl hρ | simp [vec42, h₁₂, h₂₁]

private theorem vec43_zero_and_orth {D : Type*} [Fintype D] (s₁ s₂ s₃ : D → ℂ)
    (hz₁ : ∑ d : D, s₁ d = 0) (hz₂ : ∑ d : D, s₂ d = 0) (hz₃ : ∑ d : D, s₃ d = 0)
    (h₁₂ : ∑ d : D, star (s₁ d) * s₂ d = 0) (h₂₁ : ∑ d : D, star (s₂ d) * s₁ d = 0)
    (h₁₃ : ∑ d : D, star (s₁ d) * s₃ d = 0) (h₃₁ : ∑ d : D, star (s₃ d) * s₁ d = 0)
    (h₂₃ : ∑ d : D, star (s₂ d) * s₃ d = 0) (h₃₂ : ∑ d : D, star (s₃ d) * s₂ d = 0) :
    (∀ ρ : Fin 4, ∑ u : Fin 4, ∑ d : D, vec43 u (s₁ d) (s₂ d) (s₃ d) ρ = 0) ∧
    (∀ ρ₁ ρ₂ : Fin 4, ρ₁ ≠ ρ₂ →
      ∑ u : Fin 4, ∑ d : D,
        star (vec43 u (s₁ d) (s₂ d) (s₃ d) ρ₁) * vec43 u (s₁ d) (s₂ d) (s₃ d) ρ₂ = 0) := by
  simp only [Complex.star_def] at h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂
  refine ⟨fun ρ ↦ ?_, fun ρ₁ ρ₂ hρ ↦ ?_⟩
  · rw [Fin.sum_univ_four]; fin_cases ρ <;> simp [vec43, hz₁, hz₂, hz₃]
  · rw [Fin.sum_univ_four]
    fin_cases ρ₁ <;> fin_cases ρ₂ <;>
      first | exact absurd rfl hρ | simp [vec43, h₁₂, h₂₁, h₁₃, h₃₁, h₂₃, h₃₂]

private theorem vec412_zero_and_orth {D : Type*} [Fintype D] (sA sB sC : D → ℂ)
    (hzA : ∑ d : D, sA d = 0) (hzB : ∑ d : D, sB d = 0) (hzC : ∑ d : D, sC d = 0)
    (hBC : ∑ d : D, star (sB d) * sC d = 0) (hCB : ∑ d : D, star (sC d) * sB d = 0) :
    (∀ ρ : Fin 4, ∑ u : Fin 4, ∑ d : D, vec412 u (sA d) (sB d) (sC d) ρ = 0) ∧
    (∀ ρ₁ ρ₂ : Fin 4, ρ₁ ≠ ρ₂ →
      ∑ u : Fin 4, ∑ d : D,
        star (vec412 u (sA d) (sB d) (sC d) ρ₁) * vec412 u (sA d) (sB d) (sC d) ρ₂ = 0) := by
  simp only [Complex.star_def] at hBC hCB
  refine ⟨fun ρ ↦ ?_, fun ρ₁ ρ₂ hρ ↦ ?_⟩
  · rw [Fin.sum_univ_four]; fin_cases ρ <;> simp [vec412, hzA, hzB, hzC]
  · rw [Fin.sum_univ_four]
    fin_cases ρ₁ <;> fin_cases ρ₂ <;> first | exact absurd rfl hρ | simp [vec412, hBC, hCB]

private theorem vec423_zero_and_orth {D : Type*} [Fintype D] (sA₁ sA₂ sB sC sD : D → ℂ)
    (hzA₁ : ∑ d : D, sA₁ d = 0) (hzA₂ : ∑ d : D, sA₂ d = 0)
    (hzB : ∑ d : D, sB d = 0) (hzC : ∑ d : D, sC d = 0) (hzD : ∑ d : D, sD d = 0)
    (hA₁₂ : ∑ d : D, star (sA₁ d) * sA₂ d = 0) (hA₂₁ : ∑ d : D, star (sA₂ d) * sA₁ d = 0)
    (hBC : ∑ d : D, star (sB d) * sC d = 0) (hCB : ∑ d : D, star (sC d) * sB d = 0)
    (hBD : ∑ d : D, star (sB d) * sD d = 0) (hDB : ∑ d : D, star (sD d) * sB d = 0)
    (hCD : ∑ d : D, star (sC d) * sD d = 0) (hDC : ∑ d : D, star (sD d) * sC d = 0) :
    (∀ ρ : Fin 4, ∑ u : Fin 4, ∑ d : D, vec423 u (sA₁ d) (sA₂ d) (sB d) (sC d) (sD d) ρ = 0) ∧
    (∀ ρ₁ ρ₂ : Fin 4, ρ₁ ≠ ρ₂ →
      ∑ u : Fin 4, ∑ d : D,
        star (vec423 u (sA₁ d) (sA₂ d) (sB d) (sC d) (sD d) ρ₁) *
          vec423 u (sA₁ d) (sA₂ d) (sB d) (sC d) (sD d) ρ₂ = 0) := by
  simp only [Complex.star_def] at hA₁₂ hA₂₁ hBC hCB hBD hDB hCD hDC
  refine ⟨fun ρ ↦ ?_, fun ρ₁ ρ₂ hρ ↦ ?_⟩
  · rw [Fin.sum_univ_four]; fin_cases ρ <;> simp [vec423, hzA₁, hzA₂, hzB, hzC, hzD]
  · rw [Fin.sum_univ_four]
    fin_cases ρ₁ <;> fin_cases ρ₂ <;>
      first | exact absurd rfl hρ | simp [vec423, hA₁₂, hA₂₁, hBC, hCB, hBD, hDB, hCD, hDC]

private theorem sum_triple_equiv_zero_and_orth {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (e : (A × B) × C ≃ D)
    (s₁ : A → ℂ) (s₂ : B → ℂ) (s₃ : C → ℂ)
    (hz₁ : ∑ a, s₁ a = 0) (hz₂ : ∑ b, s₂ b = 0) (hz₃ : ∑ c, s₃ c = 0) :
    let t := fun d : D ↦ e.symm d
    (∑ d : D, s₁ (t d).1.1) = 0 ∧ (∑ d : D, s₂ (t d).1.2) = 0 ∧ (∑ d : D, s₃ (t d).2) = 0 ∧
    (∑ d : D, star (s₁ (t d).1.1) * s₂ (t d).1.2) = 0 ∧
    (∑ d : D, star (s₂ (t d).1.2) * s₁ (t d).1.1) = 0 ∧
    (∑ d : D, star (s₁ (t d).1.1) * s₃ (t d).2) = 0 ∧
    (∑ d : D, star (s₃ (t d).2) * s₁ (t d).1.1) = 0 ∧
    (∑ d : D, star (s₂ (t d).1.2) * s₃ (t d).2) = 0 ∧
    (∑ d : D, star (s₃ (t d).2) * s₂ (t d).1.2) = 0 := by
  have hsz₁ : ∑ a, star (s₁ a) = 0 := by rw [← star_sum, hz₁, star_zero]
  have hsz₂ : ∑ b, star (s₂ b) = 0 := by rw [← star_sum, hz₂, star_zero]
  have hsz₃ : ∑ c, star (s₃ c) = 0 := by rw [← star_sum, hz₃, star_zero]
  simp only [Complex.star_def] at hsz₃
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (
    rw [← e.sum_comp, Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply]
    simp_rw [Fintype.sum_prod_type])
  · simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hz₁, mul_zero]
  · simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hz₂, mul_zero]
  · simp_rw [hz₃, Finset.sum_const_zero]
  · simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [hz₂, mul_zero, Finset.sum_const_zero]
  · simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset A)), ← Finset.sum_mul_sum, hsz₂, zero_mul,
      mul_zero]
  · simp [← Finset.mul_sum, hz₃]
  · simp [← Finset.sum_mul, hsz₃]
  · simp [← Finset.mul_sum, hz₃]
  · simp [← Finset.sum_mul, hsz₃]

private theorem sum_triple_equiv_sq {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (e : (A × B) × C ≃ D)
    (nA : A → ℝ) (nB : B → ℝ) (nC : C → ℝ)
    (hA : ∑ a, nA a = (4 / 3 : ℝ) * (Fintype.card A : ℝ))
    (hB : ∑ b, nB b = (4 / 3 : ℝ) * (Fintype.card B : ℝ))
    (hC : ∑ c, nC c = (4 / 3 : ℝ) * (Fintype.card C : ℝ))
    (hcard : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * (Fintype.card C : ℝ) =
      (Fintype.card D : ℝ)) :
    (∑ d : D, (nA (e.symm d).1.1 + nB (e.symm d).1.2 + nC (e.symm d).2)) =
      4 * (Fintype.card D : ℝ) := by
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul,
    ← Finset.mul_sum, hA, hB, hC]
  rw [← hcard]; ring

private theorem expected_fin4_sefdm_avgSamplePower_eq_one {G L₁ L₂ D : ℕ} (hG : 0 < G) (α : ℝ)
    (cb : SubblockCodebook 4 L₁ L₂) (hp : cb.patternCount = 4) (hd : cb.dataCount = D)
    (f : Fin 4 → Fin D → Fin 4 → ℂ)
    (hf : ∀ u d, cb.subblockVector (Fin.cast hp.symm u) (Fin.cast hd.symm d) = f u d)
    (hzo : (∀ ρ : Fin 4, ∑ u : Fin 4, ∑ d : Fin D, f u d ρ = 0) ∧ (∀ ρ₁ ρ₂ : Fin 4, ρ₁ ≠ ρ₂ →
        ∑ u : Fin 4, ∑ d : Fin D, star (f u d ρ₁) * f u d ρ₂ = 0))
    (henergy : (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4) :
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 := by
  refine expected_codebook_sefdm_avgSamplePower_eq_one hG (by omega) α cb
    (fun ρ ↦ by rw [← (finCongr hp.symm).sum_comp]; simp_rw [← (finCongr hd.symm).sum_comp,
      finCongr_apply, hf]; exact hzo.1 ρ)
    (fun ρ₁ ρ₂ hρ ↦ by rw [← (finCongr hp.symm).sum_comp]; simp_rw [← (finCongr hd.symm).sum_comp,
      finCongr_apply, hf]; exact hzo.2 ρ₁ ρ₂ hρ) henergy

private theorem sum_pairEquiv_sq {M : ℕ} {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    (∑ d : Fin (M ^ 2),
      (‖powerScaledConstellation 4 2 (by omega) (by omega) Υ ((pairEquiv M).symm d).1‖ ^ 2 +
        ‖powerScaledConstellation 4 2 (by omega) (by omega) Υ ((pairEquiv M).symm d).2‖ ^ 2)) =
      4 * (Fintype.card (Fin (M ^ 2)) : ℝ) := by
  have h := sum_equiv_two_sq (pairEquiv M) 0 2 2
    (fun m ↦ ‖powerScaledConstellation 4 2 (by omega) (by omega) Υ m‖ ^ 2)
    (fun m ↦ ‖powerScaledConstellation 4 2 (by omega) (by omega) Υ m‖ ^ 2)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_two hΥ)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_two hΥ)
    (by simp; ring) (by norm_num)
  simpa only [zero_add] using h

/-- Average subblock energy of `traditional41Codebook` equals `4 = K` whenever `Υ` has unit
average energy. -/
theorem traditional41Codebook_avgSubblockEnergy {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    let cb := traditional41Codebook L₂ db hdb Υ
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  intro cb
  let s₁ := powerScaledConstellation 4 1 (by omega) one_pos Υ
  have h1 : (∑ d : Fin M, ‖s₁ d‖ ^ 2) = 4 * (M : ℝ) := sum_norm_sq_powerScaled_one hΥ
  refine subblockEnergy_eq_four_of_rows cb (traditional41Codebook_patternCount L₂ db hdb Υ)
    (traditional41Codebook_dataCount L₂ db hdb Υ) (fun u d ρ ↦ vec41 u (s₁ d) ρ) (fun _ _ ↦ rfl)
    (fun u ↦ ?_) cb.dataCount_pos
  fin_cases u <;> simp [vec41, Fin.sum_univ_four, h1]

/-- For every compression factor `α : ℝ` and subblock count `G > 0`, `traditional41Codebook`
maintains unit expected SEFDM time-domain sample power (`= 1`) when `Υ` is zero-mean and
unit-energy. -/
theorem expected_traditional41_sefdm_avgSamplePower_eq_one {G M : ℕ} (hG : 0 < G) (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (α : ℝ)
    {Υ : Constellation M} (hzero : Υ.IsZeroMean) (hunit : Υ.IsUnitEnergy) :
    let cb := traditional41Codebook L₂ db hdb Υ
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 :=
  let s₁ := powerScaledConstellation 4 1 (by omega) one_pos Υ
  expected_fin4_sefdm_avgSamplePower_eq_one hG α (traditional41Codebook L₂ db hdb Υ)
    (traditional41Codebook_patternCount L₂ db hdb Υ) (traditional41Codebook_dataCount L₂ db hdb Υ)
    (fun u d ρ ↦ vec41 u (s₁ d) ρ) (fun _ _ ↦ rfl)
    (vec41_zero_and_orth s₁ (sum_powerScaled_eq_zero 1 one_pos hzero))
    (traditional41Codebook_avgSubblockEnergy L₂ db hdb hunit)

/-- Average subblock energy of `traditional42Codebook` equals `4 = K` whenever `Υ` has unit
average energy. -/
theorem traditional42Codebook_avgSubblockEnergy {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    let cb := traditional42Codebook L₂ db hdb Υ
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  intro cb
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  have h2 : (∑ d : Fin (M ^ 2),
      (‖s₂ ((pairEquiv M).symm d).1‖ ^ 2 + ‖s₂ ((pairEquiv M).symm d).2‖ ^ 2)) =
      4 * (M : ℝ) ^ 2 := by
    simpa only [Fintype.card_fin, Nat.cast_pow] using sum_pairEquiv_sq hΥ
  refine subblockEnergy_eq_four_of_rows cb (traditional42Codebook_patternCount L₂ db hdb Υ)
    (traditional42Codebook_dataCount L₂ db hdb Υ)
    (fun u d ρ ↦ vec42 u (s₂ ((pairEquiv M).symm d).1) (s₂ ((pairEquiv M).symm d).2) ρ)
    (fun _ _ ↦ rfl) (fun u ↦ ?_) cb.dataCount_pos
  fin_cases u <;> simp [vec42, Fin.sum_univ_four, h2]

/-- For every compression factor `α : ℝ` and subblock count `G > 0`, `traditional42Codebook`
maintains unit expected SEFDM time-domain sample power (`= 1`) when `Υ` is zero-mean and
unit-energy. -/
theorem expected_traditional42_sefdm_avgSamplePower_eq_one {G M : ℕ} (hG : 0 < G) (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (α : ℝ)
    {Υ : Constellation M} (hzero : Υ.IsZeroMean) (hunit : Υ.IsUnitEnergy) :
    let cb := traditional42Codebook L₂ db hdb Υ
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 := by
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  have hz := sum_powerScaled_eq_zero 2 (by omega) hzero
  obtain ⟨h1, h2, h12, h21⟩ := sum_equiv_two_zero_and_orth (pairEquiv M) s₂ s₂ hz hz
  exact expected_fin4_sefdm_avgSamplePower_eq_one hG α (traditional42Codebook L₂ db hdb Υ)
    (traditional42Codebook_patternCount L₂ db hdb Υ) (traditional42Codebook_dataCount L₂ db hdb Υ)
    (fun u d ρ ↦ vec42 u (s₂ ((pairEquiv M).symm d).1) (s₂ ((pairEquiv M).symm d).2) ρ)
    (fun _ _ ↦ rfl) (vec42_zero_and_orth _ _ h1 h2 h12 h21)
    (traditional42Codebook_avgSubblockEnergy L₂ db hdb hunit)

/-- Average subblock energy of `traditional43Codebook` equals `4 = K` whenever `Υ` has unit
average energy. -/
theorem traditional43Codebook_avgSubblockEnergy {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 3) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    let cb := traditional43Codebook L₂ db hdb Υ
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  intro cb
  let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
  let e3' : (Fin M × Fin M) × Fin M ≃ Fin (M ^ 3) :=
    (Equiv.prodAssoc _ _ _).trans (tripleEquiv M)
  have h3 : (∑ m : Fin M, ‖s₃ m‖ ^ 2) = (4 / 3 : ℝ) * (Fintype.card (Fin M) : ℝ) := by
    rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_three hΥ
  have hsum := sum_triple_equiv_sq e3' (fun m ↦ ‖s₃ m‖ ^ 2) (fun m ↦ ‖s₃ m‖ ^ 2)
    (fun m ↦ ‖s₃ m‖ ^ 2) h3 h3 h3 (by simp; ring)
  refine subblockEnergy_eq_four_of_rows cb (traditional43Codebook_patternCount L₂ db hdb Υ)
    (traditional43Codebook_dataCount L₂ db hdb Υ)
    (fun u d ρ ↦ vec43 u (s₃ (e3'.symm d).1.1) (s₃ (e3'.symm d).1.2) (s₃ (e3'.symm d).2) ρ)
    (fun _ _ ↦ rfl) (fun u ↦ ?_) cb.dataCount_pos
  fin_cases u <;> simp [vec43, Fin.sum_univ_four, hsum]

/-- For every compression factor `α : ℝ` and subblock count `G > 0`, `traditional43Codebook`
maintains unit expected SEFDM time-domain sample power (`= 1`) when `Υ` is zero-mean and
unit-energy. -/
theorem expected_traditional43_sefdm_avgSamplePower_eq_one {G M : ℕ} (hG : 0 < G) (L₂ : ℕ)
    (db : Fin (M ^ 3) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db) (α : ℝ)
    {Υ : Constellation M} (hzero : Υ.IsZeroMean) (hunit : Υ.IsUnitEnergy) :
    let cb := traditional43Codebook L₂ db hdb Υ
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 := by
  let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
  have hz := sum_powerScaled_eq_zero 3 (by omega) hzero
  let e3' : (Fin M × Fin M) × Fin M ≃ Fin (M ^ 3) :=
    (Equiv.prodAssoc _ _ _).trans (tripleEquiv M)
  obtain ⟨h1, h2, h3, h12, h21, h13, h31, h23, h32⟩ :=
    sum_triple_equiv_zero_and_orth e3' s₃ s₃ s₃ hz hz hz
  exact expected_fin4_sefdm_avgSamplePower_eq_one hG α (traditional43Codebook L₂ db hdb Υ)
    (traditional43Codebook_patternCount L₂ db hdb Υ) (traditional43Codebook_dataCount L₂ db hdb Υ)
    (fun u d ρ ↦ vec43 u (s₃ (e3'.symm d).1.1) (s₃ (e3'.symm d).1.2) (s₃ (e3'.symm d).2) ρ)
    (fun _ _ ↦ rfl) (vec43_zero_and_orth _ _ _ h1 h2 h3 h12 h21 h13 h31 h23 h32)
    (traditional43Codebook_avgSubblockEnergy L₂ db hdb hunit)

/-- Average subblock energy of `proposed412MixedCodebook` equals `4 = K` whenever `Υ_A, Υ_B, Υ_C`
have unit average energy. -/
theorem proposed412MixedCodebook_avgSubblockEnergy (p : SefdmIm3Params412) (L₂ : ℕ)
    (db : Fin p.M_A → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ_A : Constellation p.M_A} {Υ_B : Constellation p.M_B} {Υ_C : Constellation p.M_C}
    (hA : Υ_A.IsUnitEnergy) (hB : Υ_B.IsUnitEnergy) (hC : Υ_C.IsUnitEnergy) :
    let cb := proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  let sA := powerScaledConstellation 4 1 (by omega) one_pos Υ_A
  let sB := powerScaledConstellation 4 2 (by omega) (by omega) Υ_B
  let sC := powerScaledConstellation 4 2 (by omega) (by omega) Υ_C
  have hBC := sum_equiv_two_sq (mixed412Equiv p) 0 2 2 (fun b ↦ ‖sB b‖ ^ 2) (fun c ↦ ‖sC c‖ ^ 2)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_two hB)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_two hC)
    (by simp only [Fintype.card_fin]; exact_mod_cast p.prod_eq) (by norm_num)
  exact sum_vec412_energy (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C)
    (proposed412MixedCodebook_patternCount p L₂ db hdb Υ_A Υ_B Υ_C)
    (proposed412MixedCodebook_dataCount p L₂ db hdb Υ_A Υ_B Υ_C)
    sA (fun d ↦ sB ((mixed412Equiv p).symm d).1) (fun d ↦ sC ((mixed412Equiv p).symm d).2)
    (fun _ _ ↦ rfl) (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_one hA)
    (by simpa only [zero_add] using hBC) p.hA_pos

/-- For every compression factor `α : ℝ` and subblock count `G > 0`, `proposed412MixedCodebook`
maintains unit expected SEFDM time-domain sample power (`= 1`) when `Υ_A, Υ_B, Υ_C` are zero-mean
and unit-energy. -/
theorem expected_proposed412Mixed_sefdm_avgSamplePower_eq_one {G : ℕ} (hG : 0 < G)
    (p : SefdmIm3Params412) (L₂ : ℕ) (db : Fin p.M_A → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (α : ℝ) {Υ_A : Constellation p.M_A}
    {Υ_B : Constellation p.M_B} {Υ_C : Constellation p.M_C}
    (hAz : Υ_A.IsZeroMean) (hBz : Υ_B.IsZeroMean) (hCz : Υ_C.IsZeroMean)
    (hAu : Υ_A.IsUnitEnergy) (hBu : Υ_B.IsUnitEnergy) (hCu : Υ_C.IsUnitEnergy) :
    let cb := proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 := by
  let sA := powerScaledConstellation 4 1 (by omega) one_pos Υ_A
  let sB := powerScaledConstellation 4 2 (by omega) (by omega) Υ_B
  let sC := powerScaledConstellation 4 2 (by omega) (by omega) Υ_C
  obtain ⟨hsB, hsC, hsBC, hsCB⟩ := sum_equiv_two_zero_and_orth (mixed412Equiv p) sB sC
    (sum_powerScaled_eq_zero 2 (by omega) hBz) (sum_powerScaled_eq_zero 2 (by omega) hCz)
  exact expected_fin4_sefdm_avgSamplePower_eq_one hG α
    (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C)
    (proposed412MixedCodebook_patternCount p L₂ db hdb Υ_A Υ_B Υ_C)
    (proposed412MixedCodebook_dataCount p L₂ db hdb Υ_A Υ_B Υ_C)
    (fun u d ρ ↦ vec412 u (sA d) (sB ((mixed412Equiv p).symm d).1)
      (sC ((mixed412Equiv p).symm d).2) ρ) (fun _ _ ↦ rfl)
    (vec412_zero_and_orth sA _ _ (sum_powerScaled_eq_zero 1 one_pos hAz) hsB hsC hsBC hsCB)
    (proposed412MixedCodebook_avgSubblockEnergy p L₂ db hdb hAu hBu hCu)

/-- Average subblock energy of `proposed423MixedCodebook` equals `4 = K` whenever
`Υ_A, Υ_B, Υ_C, Υ_D` have unit average energy. -/
theorem proposed423MixedCodebook_avgSubblockEnergy (p : SefdmIm3Params423) (L₂ : ℕ)
    (db : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ_A : Constellation p.M_A} {Υ_B : Constellation p.M_B}
    {Υ_C : Constellation p.M_C} {Υ_D : Constellation p.M_D}
    (hA : Υ_A.IsUnitEnergy) (hB : Υ_B.IsUnitEnergy)
    (hC : Υ_C.IsUnitEnergy) (hD : Υ_D.IsUnitEnergy) :
    let cb := proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  let sA := powerScaledConstellation 4 2 (by omega) (by omega) Υ_A
  let sB := powerScaledConstellation 4 3 (by omega) (by omega) Υ_B
  let sC := powerScaledConstellation 4 3 (by omega) (by omega) Υ_C
  let sD := powerScaledConstellation 4 3 (by omega) (by omega) Υ_D
  have hBCD := sum_triple_equiv_sq (mixed423Equiv p) (fun b ↦ ‖sB b‖ ^ 2) (fun c ↦ ‖sC c‖ ^ 2)
    (fun d ↦ ‖sD d‖ ^ 2)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_three hB)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_three hC)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_three hD)
    (by simp only [Fintype.card_fin, Nat.cast_pow]; exact_mod_cast p.prod_eq)
  exact sum_vec423_energy (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D)
    (proposed423MixedCodebook_patternCount p L₂ db hdb Υ_A Υ_B Υ_C Υ_D)
    (proposed423MixedCodebook_dataCount p L₂ db hdb Υ_A Υ_B Υ_C Υ_D)
    (fun d ↦ sA ((pairEquiv p.M_A).symm d).1) (fun d ↦ sA ((pairEquiv p.M_A).symm d).2)
    (fun d ↦ sB ((mixed423Equiv p).symm d).1.1) (fun d ↦ sC ((mixed423Equiv p).symm d).1.2)
    (fun d ↦ sD ((mixed423Equiv p).symm d).2) (fun _ _ ↦ rfl)
    (sum_pairEquiv_sq hA) hBCD (pow_pos p.hA_pos 2)

/-- For every compression factor `α : ℝ` and subblock count `G > 0`, `proposed423MixedCodebook`
maintains unit expected SEFDM time-domain sample power (`= 1`) when `Υ_A, Υ_B, Υ_C, Υ_D` are
zero-mean and unit-energy. -/
theorem expected_proposed423Mixed_sefdm_avgSamplePower_eq_one {G : ℕ} (hG : 0 < G)
    (p : SefdmIm3Params423) (L₂ : ℕ) (db : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2)
    (hdb : Function.Bijective db) (α : ℝ) {Υ_A : Constellation p.M_A}
    {Υ_B : Constellation p.M_B} {Υ_C : Constellation p.M_C} {Υ_D : Constellation p.M_D}
    (hAz : Υ_A.IsZeroMean) (hBz : Υ_B.IsZeroMean) (hCz : Υ_C.IsZeroMean)
    (hDz : Υ_D.IsZeroMean) (hAu : Υ_A.IsUnitEnergy) (hBu : Υ_B.IsUnitEnergy)
    (hCu : Υ_C.IsUnitEnergy) (hDu : Υ_D.IsUnitEnergy) :
    let cb := proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 := by
  let sA := powerScaledConstellation 4 2 (by omega) (by omega) Υ_A
  let sB := powerScaledConstellation 4 3 (by omega) (by omega) Υ_B
  let sC := powerScaledConstellation 4 3 (by omega) (by omega) Υ_C
  let sD := powerScaledConstellation 4 3 (by omega) (by omega) Υ_D
  have hzA := sum_powerScaled_eq_zero 2 (by omega) hAz
  obtain ⟨hA1, hA2, hA12, hA21⟩ := sum_equiv_two_zero_and_orth (pairEquiv p.M_A) sA sA hzA hzA
  obtain ⟨hB, hC, hD, hBC, hCB, hBD, hDB, hCD, hDC⟩ := sum_triple_equiv_zero_and_orth
    (mixed423Equiv p) sB sC sD (sum_powerScaled_eq_zero 3 (by omega) hBz)
    (sum_powerScaled_eq_zero 3 (by omega) hCz) (sum_powerScaled_eq_zero 3 (by omega) hDz)
  exact expected_fin4_sefdm_avgSamplePower_eq_one hG α
    (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D)
    (proposed423MixedCodebook_patternCount p L₂ db hdb Υ_A Υ_B Υ_C Υ_D)
    (proposed423MixedCodebook_dataCount p L₂ db hdb Υ_A Υ_B Υ_C Υ_D)
    (fun u d ρ ↦ vec423 u (sA ((pairEquiv p.M_A).symm d).1) (sA ((pairEquiv p.M_A).symm d).2)
      (sB ((mixed423Equiv p).symm d).1.1) (sC ((mixed423Equiv p).symm d).1.2)
      (sD ((mixed423Equiv p).symm d).2) ρ) (fun _ _ ↦ rfl)
    (vec423_zero_and_orth _ _ _ _ _ hA1 hA2 hB hC hD hA12 hA21 hBC hCB hBD hDB hCD hDC)
    (proposed423MixedCodebook_avgSubblockEnergy p L₂ db hdb hAu hBu hCu hDu)

/-- Average subblock energy of `proposed412RepetitionCodebook` equals `4 = K` whenever `Υ` has
unit average energy (yielding unit expected OFDM sample power via
`expected_codebook_ofdm_avgSamplePower_eq_one`). -/
theorem proposed412RepetitionCodebook_avgSubblockEnergy {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    let cb := proposed412RepetitionCodebook L₂ db hdb Υ
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  intro cb
  let s₁ := powerScaledConstellation 4 1 (by omega) one_pos Υ
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  have h2 : (∑ d : Fin M, (‖s₂ d‖ ^ 2 + ‖s₂ d‖ ^ 2)) = 4 * (Fintype.card (Fin M) : ℝ) := by
    rw [Finset.sum_add_distrib, sum_norm_sq_powerScaled_two hΥ, Fintype.card_fin]; ring
  exact sum_vec412_energy cb (proposed412RepetitionCodebook_patternCount L₂ db hdb Υ)
    (proposed412RepetitionCodebook_dataCount L₂ db hdb Υ) s₁ s₂ s₂ (fun _ _ ↦ rfl)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_one hΥ) h2 cb.dataCount_pos

/-- Average subblock energy of `proposed412SignalingCodebook` equals `4 = K` whenever `Υ` has
unit average energy and `‖sig‖ = 1`. -/
theorem proposed412SignalingCodebook_avgSubblockEnergy {M : ℕ} (L₂ : ℕ)
    (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) {sig : ℂ} (hsig : ‖sig‖ = 1) :
    let cb := proposed412SignalingCodebook L₂ db hdb Υ sig
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  intro cb
  let s₁ := powerScaledConstellation 4 1 (by omega) one_pos Υ
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  have hsig_sq : ‖(Real.sqrt 2 : ℂ) * sig‖ ^ 2 = 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsig, mul_one,
      Real.sq_sqrt (by norm_num)]
  have h2 : (∑ _d : Fin M, (‖(Real.sqrt 2 : ℂ) * sig‖ ^ 2 + ‖s₂ _d‖ ^ 2)) =
      4 * (Fintype.card (Fin M) : ℝ) := by
    dsimp only [s₂]
    simp_rw [hsig_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_norm_sq_powerScaled_two hΥ]; ring
  exact sum_vec412_energy cb (proposed412SignalingCodebook_patternCount L₂ db hdb Υ sig)
    (proposed412SignalingCodebook_dataCount L₂ db hdb Υ sig) s₁ _ s₂ (fun _ _ ↦ rfl)
    (by rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_one hΥ) h2 cb.dataCount_pos

/-- Average subblock energy of `proposed423RepetitionCodebook` equals `4 = K` whenever `Υ` has
unit average energy. -/
theorem proposed423RepetitionCodebook_avgSubblockEnergy {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    let cb := proposed423RepetitionCodebook L₂ db hdb Υ
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  intro cb
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
  have h3 : (∑ m : Fin M, ‖s₃ m‖ ^ 2) = (4 / 3 : ℝ) * (Fintype.card (Fin M) : ℝ) := by
    rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_three hΥ
  have hrep := sum_equiv_two_sq (pairEquiv M) 0 (8 / 3) (4 / 3) (fun m ↦ ‖s₃ m‖ ^ 2 + ‖s₃ m‖ ^ 2)
    (fun m ↦ ‖s₃ m‖ ^ 2) (by rw [Finset.sum_add_distrib, h3]; ring) h3 (by simp; ring)
    (by norm_num)
  exact sum_vec423_energy cb (proposed423RepetitionCodebook_patternCount L₂ db hdb Υ)
    (proposed423RepetitionCodebook_dataCount L₂ db hdb Υ)
    (fun d ↦ s₂ ((pairEquiv M).symm d).1) (fun d ↦ s₂ ((pairEquiv M).symm d).2)
    (fun d ↦ s₃ ((pairEquiv M).symm d).1) (fun d ↦ s₃ ((pairEquiv M).symm d).1)
    (fun d ↦ s₃ ((pairEquiv M).symm d).2) (fun _ _ ↦ rfl)
    (sum_pairEquiv_sq hΥ) (by simpa only [zero_add] using hrep) cb.dataCount_pos

/-- Average subblock energy of `proposed423SignalingCodebook` equals `4 = K` whenever `Υ` has
unit average energy and `‖sig‖ = 1`. -/
theorem proposed423SignalingCodebook_avgSubblockEnergy {M : ℕ} (L₂ : ℕ)
    (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) {sig : ℂ} (hsig : ‖sig‖ = 1) :
    let cb := proposed423SignalingCodebook L₂ db hdb Υ sig
    (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, ∑ ρ : Fin 4,
      ‖cb.subblockVector u d ρ‖ ^ 2) / (cb.patternCount * cb.dataCount : ℝ) = 4 := by
  intro cb
  let s₂ := powerScaledConstellation 4 2 (by omega) (by omega) Υ
  let s₃ := powerScaledConstellation 4 3 (by omega) (by omega) Υ
  have hsig_sq : ‖(Real.sqrt ((4 : ℝ) / 3) : ℂ) * sig‖ ^ 2 = 4 / 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsig, mul_one,
      Real.sq_sqrt (by norm_num)]
  have h3 : (∑ m : Fin M, ‖s₃ m‖ ^ 2) = (4 / 3 : ℝ) * (Fintype.card (Fin M) : ℝ) := by
    rw [Fintype.card_fin]; exact sum_norm_sq_powerScaled_three hΥ
  have hsig_sum := sum_equiv_two_sq (pairEquiv M) (4 / 3) (4 / 3) (4 / 3)
    (fun m ↦ ‖s₃ m‖ ^ 2) (fun m ↦ ‖s₃ m‖ ^ 2) h3 h3 (by simp; ring) (by norm_num)
  exact sum_vec423_energy cb (proposed423SignalingCodebook_patternCount L₂ db hdb Υ sig)
    (proposed423SignalingCodebook_dataCount L₂ db hdb Υ sig)
    (fun d ↦ s₂ ((pairEquiv M).symm d).1) (fun d ↦ s₂ ((pairEquiv M).symm d).2)
    (fun _ ↦ (Real.sqrt ((4 : ℝ) / 3) : ℂ) * sig) (fun d ↦ s₃ ((pairEquiv M).symm d).1)
    (fun d ↦ s₃ ((pairEquiv M).symm d).2) (fun _ _ ↦ rfl)
    (sum_pairEquiv_sq hΥ) (by simp_rw [hsig_sq]; exact hsig_sum) cb.dataCount_pos

end Papers.arxiv_2204_08213
