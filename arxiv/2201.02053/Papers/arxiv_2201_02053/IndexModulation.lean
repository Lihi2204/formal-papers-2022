module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Miaowen Wen, Ertugrul Basar,
   George C. Alexandropoulos, Kyeong Jin Kim, H. Vincent Poor, "Channel Estimation and Multipath
   Diversity Reception for RIS-Empowered Broadband Wireless Systems Based on Cyclic-Prefixed
   Single-Carrier Transmission", arXiv:2201.02053 (v1), https://arxiv.org/abs/2201.02053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2201_02053.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Index Modulation for RIS-Empowered Cyclic-Prefixed Single-Carrier Systems

Formalizes the signal-model and algebraic components of Section IV of Li et al.
(`arXiv:2201.02053v1`): index-modulated cyclic delay permutations across RIS reflecting groups,
codebook bit-capacity and strict spectral efficiency gain over CPSC-RIS, anchor-point phase
rotation `exp(j π / M)` with optimal constellation separation and resolution of cyclic-shift
ambiguity, index-modulated equivalent channel impulse response and received-signal identity, and
unitarity of the delay permutation matrix `P_k`. Detection and performance analysis continue in
`Papers.arxiv_2201_02053.IndexModulationDetection`.

## Main declarations

- `Papers.arxiv_2201_02053.imCyclicDelay`,
  `Papers.arxiv_2201_02053.two_pow_floor_log2_factorial_le`: permuted cyclic delay
  $\Delta_r = k_r \Delta$ (`CPSC-RIS.tex`, eq. `(31)`) and $b_1 = \lfloor \log_2(R!) \rfloor$
  codebook embedding (`CPSC-RIS.tex`, Table 1).
- `Papers.arxiv_2201_02053.spectralEfficiencyIM`,
  `Papers.arxiv_2201_02053.spectralEfficiencyIM_ge_spectralEfficiency`,
  `Papers.arxiv_2201_02053.spectralEfficiency_lt_spectralEfficiencyIM`: CPSC-RIS-IM spectral
  efficiency $(N \log_2 M + \lfloor \log_2(R!) \rfloor) / (N + L)$ (`CPSC-RIS.tex`, eq. `(32)`)
  and strict spectral-efficiency gain over CPSC-RIS for $R \ge 2$.
- `Papers.arxiv_2201_02053.anchorRotate`,
  `Papers.arxiv_2201_02053.norm_anchorRotate_zero_sub_psk_ge`,
  `Papers.arxiv_2201_02053.anchorRotate_zero_optimal_separation`,
  `Papers.arxiv_2201_02053.anchorRotate_cyclicTranslate_injective`: anchor-point phase rotation
  $\tilde{\mathbf{x}} = \mathbf{x} \odot [e^{j\pi/M}, 1, \ldots, 1]^T$, optimal minimum Euclidean
  distance $2\sin(\pi / (2M))$ from the $M$-PSK constellation, and injectivity of cyclic shifts.
- `Papers.arxiv_2201_02053.imEquivCIR`,
  `Papers.arxiv_2201_02053.imReceivedSignal_sum_eq_mulVec_imEquivCIR`,
  `Papers.arxiv_2201_02053.imEquivCIR_injective_of_nonzero_links`: index-modulated composite
  channel impulse response $\mathbf{g}_{eq,\mathbf{k}}$, received-signal equivalence
  (`CPSC-RIS.tex`, eqs. `(33)`–`(34)`), and injectivity in $\mathbf{k}$.
- `Papers.arxiv_2201_02053.delayPermEquiv`, `Papers.arxiv_2201_02053.delayPermMatrix`,
  `Papers.arxiv_2201_02053.delayPermMatrix_conjTranspose_mul_self`,
  `Papers.arxiv_2201_02053.delayPermMatrix_mul_conjTranspose`,
  `Papers.arxiv_2201_02053.delayPermMatrix_mulVec_equivCIR`,
  `Papers.arxiv_2201_02053.imReceivedSignal_eq_mulVec_delayPermMatrix`: unitary block
  permutation matrix $\mathbf{P}_{\mathbf{k}}$ satisfying $\mathbf{P}_{\mathbf{k}}\mathbf{g}_{eq}
  = \mathbf{g}_{eq,\mathbf{k}}$ (`CPSC-RIS.tex`, eqs. `(33)` and `(35)`).

## Source correspondence

- `CPSC-RIS.tex`, Section IV (`L291-L337`, `L366-L370`),
  equations `(31)`–`(35)` and Table 1.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ZMod

namespace Papers.arxiv_2201_02053

/-! ### Index-Modulated Cyclic Delays and Spectral Efficiency (Section IV, eqs. `(31)`–`(32)`) -/

/-- Index-modulated cyclic delay `Δ_r` for the `r`-th link (`r = 0` is the direct link with delay
`0`, and `r = 1, ..., R` uses the permuted delay `k_r * Δ`, `CPSC-RIS.tex`, eq. `(31)`). -/
def imCyclicDelay (Δ : ℕ) {R : ℕ} (k : Equiv.Perm (Fin R)) (r : Fin (R + 1)) : ℕ :=
  if h : r = 0 then 0 else ((k ⟨(r : ℕ) - 1, by omega⟩ : ℕ) + 1) * Δ

theorem imCyclicDelay_def (Δ : ℕ) {R : ℕ} (k : Equiv.Perm (Fin R)) (r : Fin (R + 1)) :
    imCyclicDelay Δ k r =
      if h : r = 0 then 0 else ((k ⟨(r : ℕ) - 1, by omega⟩ : ℕ) + 1) * Δ := by
  rfl

@[simp]
theorem imCyclicDelay_zero (Δ : ℕ) {R : ℕ} (k : Equiv.Perm (Fin R)) :
    imCyclicDelay Δ k 0 = 0 := by
  rfl

@[simp]
theorem imCyclicDelay_succ (Δ : ℕ) {R : ℕ} (k : Equiv.Perm (Fin R)) (r : Fin R) :
    imCyclicDelay Δ k r.succ = ((k r : ℕ) + 1) * Δ := by
  simp [imCyclicDelay]

theorem imCyclicDelay_one (Δ : ℕ) {R : ℕ} (r : Fin (R + 1)) :
    imCyclicDelay Δ (1 : Equiv.Perm (Fin R)) r = (r : ℕ) * Δ := by
  refine Fin.cases ?_ ?_ r
  · simp
  · intro i; simp

/-- Spectral efficiency of CPSC-RIS-IM in bits/s/Hz (`CPSC-RIS.tex`, eq. `(32)`):
`F_{CPSC-RIS-IM} = (N * log₂(M) + ⌊log₂(R!)⌋) / (N + L)`. -/
noncomputable def spectralEfficiencyIM (N M L R : ℕ) : ℝ :=
  ((N : ℝ) * Real.logb 2 (M : ℝ) + (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ)) /
    ((N : ℝ) + (L : ℝ))

theorem spectralEfficiencyIM_def (N M L R : ℕ) :
    spectralEfficiencyIM N M L R =
      ((N : ℝ) * Real.logb 2 (M : ℝ) + (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ)) /
        ((N : ℝ) + (L : ℝ)) := by
  rfl

/-- CPSC-RIS-IM achieves at least the spectral efficiency of CPSC-RIS for every `R : ℕ`
(`CPSC-RIS.tex`, eq. `(32)`). -/
theorem spectralEfficiencyIM_ge_spectralEfficiency (N M L R : ℕ) :
    spectralEfficiency N M L ≤ spectralEfficiencyIM N M L R := by
  rw [spectralEfficiency_def, spectralEfficiencyIM_def]
  have hfact : (1 : ℝ) ≤ (Nat.factorial R : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos R)
  have hlog : 0 ≤ Real.logb 2 (Nat.factorial R : ℝ) := Real.logb_nonneg (by norm_num) hfact
  have hfloor : (0 : ℝ) ≤ (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hlog
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hfloor) (by positivity)

/-- **Index-Modulation Codebook Bit Capacity** (`CPSC-RIS.tex`, lines 292–296, Table 1):
the `b_1 = ⌊log₂(R!)⌋` index-modulation bits encode at most `2^{b_1} ≤ R!` distinct cyclic delay
permutations of the `R` RIS reflecting groups. -/
theorem two_pow_floor_log2_factorial_le (R : ℕ) :
    2 ^ Int.toNat ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ ≤ Nat.factorial R := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial R : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hfloor_nonneg : 0 ≤ ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ :=
    Int.floor_nonneg.mpr (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Nat.factorial_pos R)))
  have hcast_le : ((Int.toNat ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℕ) : ℝ) ≤
      Real.logb 2 (Nat.factorial R : ℝ) := by
    have hfloor_eq : ((Int.toNat ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℕ) : ℤ) =
        ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ := Int.toNat_of_nonneg hfloor_nonneg
    calc ((Int.toNat ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℕ) : ℝ)
        = (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ) := by exact_mod_cast hfloor_eq
      _ ≤ Real.logb 2 (Nat.factorial R : ℝ) := Int.floor_le _
  have hrpow : (2 : ℝ) ^ ((Int.toNat ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ Real.logb 2 (Nat.factorial R : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hcast_le
  rw [Real.rpow_logb zero_lt_two (by norm_num) hfact_pos, Real.rpow_natCast] at hrpow
  norm_cast at hrpow

/-- **Strict Spectral Efficiency Gain of CPSC-RIS-IM** (`CPSC-RIS.tex`, eq. `(32)` and line 318):
whenever `R ≥ 2` and `N + L > 0`, CPSC-RIS-IM strictly exceeds the spectral efficiency of
CPSC-RIS because `⌊log₂(R!)⌋ ≥ 1`. -/
theorem spectralEfficiency_lt_spectralEfficiencyIM {N M L R : ℕ}
    (hNL : 0 < N + L) (hR : 2 ≤ R) :
    spectralEfficiency N M L < spectralEfficiencyIM N M L R := by
  rw [spectralEfficiency_def, spectralEfficiencyIM_def]
  have hfact_ge : 2 ≤ Nat.factorial R := by simpa using Nat.factorial_le hR
  have hlog : 1 ≤ Real.logb 2 (Nat.factorial R : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hfact_ge)
  have hfloor_pos : (0 : ℝ) < (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ) := by
    have h1 : (1 : ℤ) ≤ ⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hlog)
    have h1r : (1 : ℝ) ≤ (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ) := by exact_mod_cast h1
    linarith
  have hden : (0 : ℝ) < (N : ℝ) + (L : ℝ) := by exact_mod_cast hNL
  exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hfloor_pos) hden

/-! ### Anchor-Point Phase Rotation and Ambiguity Resolution (`CPSC-RIS.tex`, line 326) -/

/-- Anchor-point phase rotation `x_tilde = x ⊙ [exp(j π / M), 1, ..., 1]^T` applied at the
CPSC transmitter to eliminate cyclic-shift ambiguity (`CPSC-RIS.tex`, line 326). -/
noncomputable def anchorRotate {N : ℕ} (M : ℕ) (x : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  if n = 0 then x 0 * Complex.exp (Real.pi * Complex.I / (M : ℂ)) else x n

theorem anchorRotate_def {N : ℕ} (M : ℕ) (x : ZMod N → ℂ) :
    anchorRotate M x =
      fun n ↦ if n = 0 then x 0 * Complex.exp (Real.pi * Complex.I / (M : ℂ)) else x n := by
  rfl

@[simp]
theorem anchorRotate_zero {N : ℕ} (M : ℕ) (x : ZMod N → ℂ) :
    anchorRotate M x 0 = x 0 * Complex.exp (Real.pi * Complex.I / (M : ℂ)) := by
  simp [anchorRotate]

@[simp]
theorem anchorRotate_of_ne_zero {N : ℕ} (M : ℕ) (x : ZMod N → ℂ) {n : ZMod N} (hn : n ≠ 0) :
    anchorRotate M x n = x n :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

theorem anchorRotate_mem_psk_of_ne_zero {N : ℕ} {M : ℕ} {x : ZMod N → ℂ}
    (hx : IsPSKVector M x) {n : ZMod N} (hn : n ≠ 0) :
    ∃ m : Fin M, anchorRotate M x n = pskSymbol M m := by
  rw [anchorRotate_of_ne_zero M x hn, isPSKVector_def] at *
  exact hx n

private theorem norm_exp_sub_exp_ofReal_mul_I (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((α - β) / 2)| := by
  set mid : ℂ := (((α + β) / 2 : ℝ) : ℂ) * Complex.I
  set diff : ℂ := (((α - β) / 2 : ℝ) : ℂ)
  have h1 : Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp mid * Complex.exp (diff * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; dsimp [mid, diff]; push_cast; ring
  have h2 : Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp mid * Complex.exp (-(diff * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [mid, diff]; push_cast; ring
  have hsin : Complex.exp (diff * Complex.I) - Complex.exp (-(diff * Complex.I)) =
      2 * Complex.I * Complex.sin diff := by rw [Complex.sin]; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, h2, ← mul_sub, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  dsimp [diff]; rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]

private theorem sin_pi_div_two_mul_le_abs_sin_odd {M : ℕ} (hM : 2 ≤ M) {d : ℤ}
    (hd_lo : -((M : ℤ) - 1) ≤ d) (hd_hi : d ≤ (M : ℤ) - 1) :
    Real.sin (Real.pi / (2 * (M : ℝ))) ≤
      |Real.sin ((2 * (d : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))| := by
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hneg_half : -(Real.pi / 2) ≤ Real.pi / (2 * (M : ℝ)) := by
    have : 0 ≤ Real.pi / (2 * (M : ℝ)) := by positivity
    linarith [Real.pi_pos]
  have hsymm : ∀ θ : ℝ, Real.pi / (2 * (M : ℝ)) ≤ θ →
      θ ≤ Real.pi - Real.pi / (2 * (M : ℝ)) →
      Real.sin (Real.pi / (2 * (M : ℝ))) ≤ Real.sin θ := by
    intro θ hlo hhi
    rcases le_total θ (Real.pi / 2) with hle | hge
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hneg_half hle hlo
    · rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two hneg_half (by linarith) (by linarith)
  rcases le_or_gt (0 : ℤ) d with hd0 | hdneg
  · have hd0' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
    have hd_hi' : (d : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hd_hi
    have hlo : Real.pi / (2 * (M : ℝ)) ≤ (2 * (d : ℝ) + 1) * Real.pi / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) h2M_pos.le
    have hhi : (2 * (d : ℝ) + 1) * Real.pi / (2 * (M : ℝ)) ≤
        Real.pi - Real.pi / (2 * (M : ℝ)) := by
      rw [le_sub_iff_add_le]
      field_simp [h2M_pos.ne']
      nlinarith [Real.pi_pos]
    exact (hsymm _ hlo hhi).trans (le_abs_self _)
  · have hd_le : d ≤ -1 := by omega
    have hd_le' : (d : ℝ) ≤ -1 := by exact_mod_cast hd_le
    have hd_lo' : -((M : ℝ) - 1) ≤ (d : ℝ) := by exact_mod_cast hd_lo
    set φ : ℝ := (2 * (d : ℝ) + 1) * Real.pi / (2 * (M : ℝ))
    have hneg_eq : -φ = (-2 * (d : ℝ) - 1) * Real.pi / (2 * (M : ℝ)) := by dsimp [φ]; ring
    have hlo : Real.pi / (2 * (M : ℝ)) ≤ -φ := by
      rw [hneg_eq]; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) h2M_pos.le
    have hhi : -φ ≤ Real.pi - Real.pi / (2 * (M : ℝ)) := by
      rw [hneg_eq, le_sub_iff_add_le]
      field_simp [h2M_pos.ne']
      nlinarith [Real.pi_pos]
    have hle := hsymm (-φ) hlo hhi
    rw [Real.sin_neg] at hle
    exact hle.trans (neg_le_abs _)

/-- **Constellation Separation of the Rotated Anchor Symbol** (`CPSC-RIS.tex`, line 326):
for any `M`-PSK vector `x` (`M ≥ 2`), the phase-rotated anchor entry `anchorRotate M x 0` lies at
Euclidean distance at least `2 sin(π / (2M)) > 0` from every symbol of the `M`-PSK constellation. -/
theorem norm_anchorRotate_zero_sub_psk_ge {N M : ℕ} (hM : 2 ≤ M)
    {x : ZMod N → ℂ} (hx : IsPSKVector M x) (m : Fin M) :
    2 * Real.sin (Real.pi / (2 * (M : ℝ))) ≤ ‖anchorRotate M x 0 - pskSymbol M m‖ ∧
      0 < 2 * Real.sin (Real.pi / (2 * (M : ℝ))) := by
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hsin_pos : 0 < 2 * Real.sin (Real.pi / (2 * (M : ℝ))) := by
    refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_lt_iff₀ h2M_pos]
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    nlinarith [Real.pi_pos]
  refine ⟨?_, hsin_pos⟩
  rw [isPSKVector_def] at hx
  rcases hx 0 with ⟨m₀, hm₀⟩
  rw [anchorRotate_zero, hm₀, pskSymbol_def, pskSymbol_def, ← Complex.exp_add]
  have hα : 2 * Real.pi * Complex.I * (m₀ : ℂ) / (M : ℂ) + Real.pi * Complex.I / (M : ℂ) =
      (((2 * (m₀ : ℝ) + 1) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hβ : 2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ) =
      (((2 * (m : ℝ)) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hα, hβ, norm_exp_sub_exp_ofReal_mul_I]
  have hdiff : ((2 * (m₀ : ℝ) + 1) * Real.pi / (M : ℝ) -
      2 * (m : ℝ) * Real.pi / (M : ℝ)) / 2 =
      (2 * (((m₀ : ℤ) - (m : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (2 * (M : ℝ)) := by push_cast; ring
  rw [hdiff]
  refine mul_le_mul_of_nonneg_left (sin_pi_div_two_mul_le_abs_sin_odd hM ?_ ?_) zero_le_two
  · have : (m : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr m.isLt
    have : (0 : ℤ) ≤ (m₀ : ℤ) := Int.natCast_nonneg _
    omega
  · have : (m₀ : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr m₀.isLt
    have : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg _
    omega

/-- The rotated anchor symbol `anchorRotate M x 0` does not belong to the `M`-PSK constellation. -/
theorem anchorRotate_zero_ne_pskSymbol {N M : ℕ} (hM : 2 ≤ M)
    {x : ZMod N → ℂ} (hx : IsPSKVector M x) (m : Fin M) :
    anchorRotate M x 0 ≠ pskSymbol M m := by
  intro heq
  obtain ⟨hle, hpos⟩ := norm_anchorRotate_zero_sub_psk_ge hM hx m
  rw [heq, sub_self, norm_zero] at hle
  linarith

/-- **Optimality of the `π / M` Anchor Phase Shift** (`CPSC-RIS.tex`, line 326):
for any `M`-PSK vector `x` (`M ≥ 2`) and any phase shift `θ : ℝ`, there is an `M`-PSK symbol
within Euclidean distance `2 sin(π / (2M))` of `x 0 * exp(j θ)`. Combined with
`norm_anchorRotate_zero_sub_psk_ge`, this shows `θ = π / M` maximizes the minimum distance to
the `M`-PSK constellation. -/
theorem anchorRotate_zero_optimal_separation {N M : ℕ} (hM : 2 ≤ M)
    {x : ZMod N → ℂ} (hx : IsPSKVector M x) (θ : ℝ) :
    ∃ m : Fin M,
      ‖x 0 * Complex.exp (Complex.I * (θ : ℂ)) - pskSymbol M m‖ ≤
        2 * Real.sin (Real.pi / (2 * (M : ℝ))) := by
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  rw [isPSKVector_def] at hx
  rcases hx 0 with ⟨m₀, hm₀⟩
  set α : ℝ := 2 * Real.pi * (m₀ : ℝ) / (M : ℝ) + θ
  set t : ℝ := α * (M : ℝ) / (2 * Real.pi)
  set k : ℤ := ⌊t + 1 / 2⌋
  have htk : |t - (k : ℝ)| ≤ 1 / 2 := by
    have h1 : (k : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have h2 : t + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrem_nonneg : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by omega)
  have hrem_lt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k (by omega)
  let m : Fin M := ⟨Int.toNat (k % (M : ℤ)), by omega⟩
  refine ⟨m, ?_⟩
  set q : ℤ := k / (M : ℤ)
  have hk_decomp : (k : ℝ) = (q : ℝ) * (M : ℝ) + (m : ℝ) := by
    have hm_int : ((m : ℕ) : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    have hq : k = q * (M : ℤ) + ((m : ℕ) : ℤ) := by
      rw [hm_int]; exact (Int.ediv_mul_add_emod k (M : ℤ)).symm
    exact_mod_cast hq
  set β : ℝ := 2 * Real.pi * (k : ℝ) / (M : ℝ)
  have hx_eq : x 0 * Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp ((α : ℂ) * Complex.I) := by
    rw [hm₀, pskSymbol_def, ← Complex.exp_add]; congr 1; dsimp [α]; push_cast; ring
  have hpsk_eq : pskSymbol M m = Complex.exp ((β : ℂ) * Complex.I) := by
    rw [pskSymbol_def]
    have harg : (β : ℂ) * Complex.I =
        (q : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ) := by
      dsimp [β]; rw [hk_decomp]; push_cast; field_simp [hM_ne]
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul]
  rw [hx_eq, hpsk_eq, norm_exp_sub_exp_ofReal_mul_I]
  have hdiff : α - β = (t - (k : ℝ)) * (2 * Real.pi / (M : ℝ)) := by
    dsimp [β, t]; field_simp [Real.pi_pos.ne', hM_real.ne']
  have hu_le : |(α - β) / 2| ≤ Real.pi / (2 * (M : ℝ)) := by
    rw [hdiff, show (t - (k : ℝ)) * (2 * Real.pi / (M : ℝ)) / 2 =
      (t - (k : ℝ)) * (Real.pi / (M : ℝ)) by ring, abs_mul,
      abs_of_pos (div_pos Real.pi_pos hM_real)]
    exact (mul_le_mul_of_nonneg_right htk (by positivity)).trans_eq (by ring)
  have hpi_le : Real.pi / (2 * (M : ℝ)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two
      (by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith)
  have hsin_le : |Real.sin ((α - β) / 2)| ≤ Real.sin (Real.pi / (2 * (M : ℝ))) := by
    rcases le_total 0 ((α - β) / 2) with hu | hu
    · rw [abs_of_nonneg hu] at hu_le
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi_le hu_le
    · rw [abs_of_nonpos hu] at hu_le
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hu) (by linarith [Real.pi_pos])
      rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hnn]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi_le hu_le
  exact mul_le_mul_of_nonneg_left hsin_le zero_le_two

/-- **Cyclic-Shift Ambiguity Resolution** (`CPSC-RIS.tex`, line 326):
for any `M`-PSK vector `x` (`M ≥ 2`), including constant symbol blocks `x(0) = ... = x(N-1)`,
the cyclic translates of `anchorRotate M x` by `r * Δ` (`r = 0, ..., R`) are pairwise distinct
whenever `R * Δ < N` and `(R = 0 ∨ 0 < Δ)`. -/
theorem anchorRotate_cyclicTranslate_injective {N R Δ M : ℕ} (hM : 2 ≤ M)
    (hΔ : R = 0 ∨ 0 < Δ) (hN : R * Δ < N) {x : ZMod N → ℂ} (hx : IsPSKVector M x) :
    Function.Injective fun r : Fin (R + 1) ↦
      ZMod.cyclicTranslate (((r : ℕ) * Δ : ℕ) : ZMod N) (anchorRotate M x) := by
  rcases hΔ with rfl | hΔpos
  · exact fun r₁ r₂ _ ↦ Fin.ext (by omega)
  · intro r₁ r₂ heq
    by_contra hne
    have hmul_ne : (r₁ : ℕ) * Δ ≠ (r₂ : ℕ) * Δ := fun hmul ↦
      hne (Fin.ext ((Nat.mul_left_inj hΔpos.ne').mp hmul))
    have hr₁N : (r₁ : ℕ) * Δ < N :=
      lt_of_le_of_lt (Nat.mul_le_mul_right Δ (Nat.le_of_lt_succ r₁.isLt)) hN
    have hr₂N : (r₂ : ℕ) * Δ < N :=
      lt_of_le_of_lt (Nat.mul_le_mul_right Δ (Nat.le_of_lt_succ r₂.isLt)) hN
    let d₁ : ZMod N := (((r₁ : ℕ) * Δ : ℕ) : ZMod N)
    let d₂ : ZMod N := (((r₂ : ℕ) * Δ : ℕ) : ZMod N)
    have hd_ne : d₁ - d₂ ≠ 0 := by
      intro hsub
      have hval := congrArg ZMod.val (sub_eq_zero.mp hsub)
      dsimp [d₁, d₂] at hval
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr₁N, Nat.mod_eq_of_lt hr₂N] at hval
      exact hmul_ne hval
    have hval_eq := congr_fun heq d₁
    simp only [ZMod.cyclicTranslate_apply] at hval_eq
    change anchorRotate M x (d₁ - d₁) = anchorRotate M x (d₁ - d₂) at hval_eq
    rw [sub_self, anchorRotate_of_ne_zero M x hd_ne] at hval_eq
    have hx' := hx
    rw [isPSKVector_def] at hx'
    rcases hx' (d₁ - d₂) with ⟨m, hm⟩
    exact anchorRotate_zero_ne_pskSymbol hM hx m (hval_eq.trans hm)

/-! ### Index-Modulated Equivalent CIR and Block Permutation Matrix (eqs. `(33)`–`(35)`) -/

/-- Index-modulated equivalent composite channel impulse response
`g_{eq,k} = ∑_{r=0}^R g_r^0(Δ_r)` where `Δ_0 = 0` and `Δ_r = k_r * Δ` (`CPSC-RIS.tex`,
eq. `(34)`). -/
def imEquivCIR (N R Δ : ℕ) {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) (k : Equiv.Perm (Fin R)) : ZMod N → ℂ :=
  ∑ r : Fin (R + 1),
    ZMod.cyclicTranslate ((imCyclicDelay Δ k r : ℕ) : ZMod N)
      (zeroPadChannel N (L_tap r) (g r))

theorem imEquivCIR_def (N R Δ : ℕ) {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) (k : Equiv.Perm (Fin R)) :
    imEquivCIR N R Δ g k = ∑ r : Fin (R + 1),
      ZMod.cyclicTranslate ((imCyclicDelay Δ k r : ℕ) : ZMod N)
        (zeroPadChannel N (L_tap r) (g r)) := by
  rfl

/-- Under the identity permutation `k = 1`, `imEquivCIR` reduces to `equivCIR`. -/
theorem imEquivCIR_one (N R Δ : ℕ) {L_tap : Fin (R + 1) → ℕ}
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) :
    imEquivCIR N R Δ g 1 = equivCIR N R Δ g := by
  rw [imEquivCIR_def, equivCIR_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [imCyclicDelay_one]

/-- **Received Signal Model for CPSC-RIS-IM** (`CPSC-RIS.tex`, eqs. `(33)`–`(34)`):
summing the per-link circulant channel convolutions with index-modulated cyclic shifts
equals multiplying `cir(anchorRotate M x)` by `imEquivCIR N R Δ g k` plus noise `w`. -/
theorem imReceivedSignal_sum_eq_mulVec_imEquivCIR {N R Δ M : ℕ} [NeZero N]
    {L_tap : Fin (R + 1) → ℕ} (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (k : Equiv.Perm (Fin R)) (x w : ZMod N → ℂ) :
    (∑ r : Fin (R + 1),
      Matrix.circulant (zeroPadChannel N (L_tap r) (g r)) *ᵥ
        ZMod.cyclicTranslate ((imCyclicDelay Δ k r : ℕ) : ZMod N) (anchorRotate M x)) + w =
      Matrix.circulant (anchorRotate M x) *ᵥ imEquivCIR N R Δ g k + w := by
  congr 1
  rw [imEquivCIR_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact circulant_mulVec_cyclicTranslate _ _ _

/-- Disjoint block concatenation formula for `imEquivCIR` when `L_tap r ≤ Δ` and
`(R + 1) * Δ ≤ N`: block `0` contains `g 0`, and for `b : Fin R`, block `b + 1` contains
`g (k.symm b).succ`. -/
theorem imEquivCIR_eq_blockConcat {N R Δ : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ) (hN : (R + 1) * Δ ≤ N)
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) (k : Equiv.Perm (Fin R)) (n : ZMod N) :
    imEquivCIR N R Δ g k n =
      if hb0 : n.val / Δ = 0 then
        if hl : n.val % Δ < L_tap 0 then g 0 ⟨n.val % Δ, hl⟩ else 0
      else if hb : n.val / Δ < R + 1 then
        let r_src : Fin (R + 1) :=
          (k.symm ⟨n.val / Δ - 1,
            Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr hb0) hb⟩).succ
        if hl : n.val % Δ < L_tap r_src then g r_src ⟨n.val % Δ, hl⟩ else 0
      else 0 := by
  let perm_idx : Fin (R + 1) ≃ Fin (R + 1) :=
    { toFun := fun r ↦ if h : r = 0 then 0 else (k ⟨(r : ℕ) - 1, by omega⟩).succ
      invFun := fun r ↦ if h : r = 0 then 0 else (k.symm ⟨(r : ℕ) - 1, by omega⟩).succ
      left_inv := fun r ↦ Fin.cases (by simp) (fun _ ↦ by simp) r
      right_inv := fun r ↦ Fin.cases (by simp) (fun _ ↦ by simp) r }
  have hdelay : ∀ r : Fin (R + 1), imCyclicDelay Δ k r = (perm_idx r : ℕ) * Δ := fun r ↦
    Fin.cases (by simp [perm_idx]) (fun _ ↦ by simp [perm_idx]) r
  have him_eq : imEquivCIR N R Δ g k n =
      equivCIR N R Δ (fun r' : Fin (R + 1) ↦ g (perm_idx.symm r')) n := by
    rw [imEquivCIR_def, equivCIR_def, Finset.sum_apply, Finset.sum_apply]
    refine Eq.trans ?_ (Equiv.sum_comp perm_idx fun r' ↦
      ZMod.cyclicTranslate (((r' : ℕ) * Δ : ℕ) : ZMod N)
        (zeroPadChannel N (L_tap (perm_idx.symm r')) (g (perm_idx.symm r'))) n)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hdelay r]
    generalize hr : perm_idx.symm (perm_idx r) = r'
    have hrr' : r = r' := (Equiv.symm_apply_apply perm_idx r).symm.trans hr
    subst hrr'
    rfl
  rw [him_eq, equivCIR_eq_blockConcat (fun r' ↦ hL _) hN]
  by_cases hb0 : n.val / Δ = 0
  · have hr : n.val / Δ < R + 1 := by omega
    have h0 : (⟨n.val / Δ, hr⟩ : Fin (R + 1)) = 0 := Fin.ext hb0
    have hsrc0 : perm_idx.symm ⟨n.val / Δ, hr⟩ = 0 := by rw [h0]; simp [perm_idx]
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hb0)]
    refine dite_congr (by rw [hsrc0]) (fun _ ↦ ?_) (fun _ ↦ rfl)
    congr 1
    exact (Fin.heq_ext_iff (by rw [hsrc0])).mpr rfl
  · by_cases hb : n.val / Δ < R + 1
    · have hne0 : (⟨n.val / Δ, hb⟩ : Fin (R + 1)) ≠ 0 := fun h ↦ hb0 (congrArg Fin.val h)
      have hsrc : perm_idx.symm ⟨n.val / Δ, hb⟩ =
          (k.symm ⟨n.val / Δ - 1,
            Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr hb0) hb⟩).succ := by
        dsimp [perm_idx]
        split_ifs with h
        · exact absurd h hne0
        · rfl
      rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_right_of_eq_false (eq_false hb0),
        dite_eq_left_of_eq_true (eq_true hb)]
      refine dite_congr (by rw [hsrc]) (fun _ ↦ ?_) (fun _ ↦ rfl)
      congr 1
      exact (Fin.heq_ext_iff (by rw [hsrc])).mpr rfl
    · rw [dite_eq_right_of_eq_false (eq_false hb), dite_eq_right_of_eq_false (eq_false hb0),
        dite_eq_right_of_eq_false (eq_false hb)]

/-- **Injectivity of `imEquivCIR` in the Delay Permutation** (`CPSC-RIS.tex`, Section IV):
when the `R` RIS reflecting links have nonzero and pairwise distinct channel impulse responses
within non-overlapping delay windows (`L_tap r ≤ Δ`, `(R + 1) * Δ ≤ N`), distinct permutations
`k₁ ≠ k₂` produce distinct equivalent channel impulse responses `g_{eq,k₁} ≠ g_{eq,k₂}`. -/
theorem imEquivCIR_injective_of_nonzero_links {N R Δ : ℕ} [NeZero N]
    {L_tap : Fin (R + 1) → ℕ} (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ)
    (hN : (R + 1) * Δ ≤ N) {g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ}
    (hdistinct : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ →
      zeroPadChannel N (L_tap r₁.succ) (g r₁.succ) ≠
        zeroPadChannel N (L_tap r₂.succ) (g r₂.succ)) :
    Function.Injective (imEquivCIR N R Δ g) := by
  intro k₁ k₂ heq
  by_contra hk_ne
  have hex : ∃ r : Fin R, k₁ r ≠ k₂ r := by
    by_contra hall; push Not at hall; exact hk_ne (Equiv.ext hall)
  rcases hex with ⟨r, hr⟩
  let r' : Fin R := k₂.symm (k₁ r)
  have hr'r : r' ≠ r := fun h ↦ hr ((k₂.apply_symm_apply _).symm.trans (congrArg k₂ h))
  have hex_tap : ∃ l < Δ,
      zeroPadChannel N (L_tap r'.succ) (g r'.succ) (l : ZMod N) ≠
        zeroPadChannel N (L_tap r.succ) (g r.succ) (l : ZMod N) := by
    by_contra hall; push Not at hall
    apply hdistinct r' r hr'r
    ext n
    by_cases hnΔ : n.val < Δ
    · simpa [ZMod.natCast_zmod_val] using hall n.val hnΔ
    · have h1 : ¬ n.val < L_tap r'.succ := not_lt.mpr ((hL r'.succ).trans (not_lt.mp hnΔ))
      have h2 : ¬ n.val < L_tap r.succ := not_lt.mpr ((hL r.succ).trans (not_lt.mp hnΔ))
      simp [zeroPadChannel_apply, h1, h2]
  rcases hex_tap with ⟨l, hlΔ, hl_ne⟩
  have hΔpos : 0 < Δ := Nat.zero_lt_of_lt hlΔ
  let m : ℕ := ((k₁ r : ℕ) + 1) * Δ + l
  have hk_le : (k₁ r : ℕ) + 2 ≤ R + 1 := Nat.succ_le_of_lt (Nat.succ_lt_succ (k₁ r).isLt)
  have hmN : m < N := by
    have hmul : ((k₁ r : ℕ) + 1) * Δ + Δ ≤ (R + 1) * Δ := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right Δ hk_le
    omega
  have hlN : l < N := by
    have : Δ ≤ (R + 1) * Δ := Nat.le_mul_of_pos_left Δ (Nat.succ_pos R)
    omega
  let n : ZMod N := (m : ZMod N)
  have hn_val : n.val = m := by dsimp [n]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmN]
  have hn_div : n.val / Δ = (k₁ r : ℕ) + 1 := by
    rw [hn_val]; dsimp [m]; rw [Nat.mul_comm _ Δ, Nat.mul_add_div hΔpos, Nat.div_eq_of_lt hlΔ,
      Nat.add_zero]
  have hn_mod : n.val % Δ = l := by
    rw [hn_val]; dsimp [m]; rw [Nat.mul_comm _ Δ, Nat.mul_add_mod, Nat.mod_eq_of_lt hlΔ]
  have hl_val : (l : ZMod N).val = l := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlN]
  have hb0 : n.val / Δ ≠ 0 := by omega
  have hb : n.val / Δ < R + 1 := by omega
  have hidx : (⟨n.val / Δ - 1, by rw [hn_div]; exact (k₁ r).isLt⟩ : Fin R) = k₁ r :=
    Fin.ext (Nat.sub_eq_of_eq_add hn_div)
  have heval : ∀ k' : Equiv.Perm (Fin R), imEquivCIR N R Δ g k' n =
      zeroPadChannel N (L_tap (k'.symm (k₁ r)).succ) (g (k'.symm (k₁ r)).succ) (l : ZMod N) := by
    intro k'
    rw [imEquivCIR_eq_blockConcat hL hN]
    simp only [hb0, hb, dite_false, dite_true, hn_mod, zeroPadChannel_apply, hl_val]
    generalize hj : (⟨n.val / Δ - 1, _⟩ : Fin R) = j; rw [hidx] at hj; subst hj; rfl
  have h1 := heval k₁; rw [Equiv.symm_apply_apply] at h1
  have h2 := heval k₂
  exact hl_ne ((h2.symm.trans (congr_fun heq n).symm).trans h1)

private def delayPermStep (R Δ : ℕ) (k : Equiv.Perm (Fin R)) (v : ℕ) : ℕ :=
  if h : 1 ≤ v / Δ ∧ v / Δ < R + 1 then
    ((k.symm ⟨v / Δ - 1, by omega⟩ : ℕ) + 1) * Δ + v % Δ
  else v

private theorem delayPermBlock_lt {N R Δ : ℕ} (hN : (R + 1) * Δ ≤ N)
    (b : Fin R) (rem : ℕ) (hrem : rem < Δ) : ((b : ℕ) + 1) * Δ + rem < N := by
  have hmul : ((b : ℕ) + 1) * Δ + Δ ≤ (R + 1) * Δ := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right Δ (Nat.succ_le_of_lt (Nat.succ_lt_succ b.isLt))
  omega

private theorem delayPermStep_lt {N R Δ : ℕ} (hN : (R + 1) * Δ ≤ N) (k : Equiv.Perm (Fin R))
    {v : ℕ} (hv : v < N) : delayPermStep R Δ k v < N := by
  dsimp [delayPermStep]; split_ifs with hb
  · exact delayPermBlock_lt hN _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb))
  · exact hv

private theorem delayPermStep_left_inv (R Δ : ℕ) (k : Equiv.Perm (Fin R)) (v : ℕ) :
    delayPermStep R Δ k.symm (delayPermStep R Δ k v) = v := by
  dsimp [delayPermStep]; split_ifs with hb hb'
  · have hΔpos : 0 < Δ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb
    set b : Fin R := ⟨v / Δ - 1, by omega⟩
    set m : ℕ := ((k.symm b : ℕ) + 1) * Δ + v % Δ
    have hm_div : m / Δ = (k.symm b : ℕ) + 1 := by
      dsimp [m]; rw [Nat.mul_comm _ Δ, Nat.mul_add_div hΔpos, Nat.div_eq_of_lt (Nat.mod_lt _ hΔpos),
        Nat.add_zero]
    have hm_mod : m % Δ = v % Δ := by
      dsimp [m]; rw [Nat.mul_comm _ Δ, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hΔpos)]
    have hb'_eq : (⟨m / Δ - 1, by rw [hm_div]; exact (k.symm b).isLt⟩ : Fin R) = k.symm b :=
      Fin.ext (Nat.sub_eq_of_eq_add hm_div)
    rw [hb'_eq, Equiv.apply_symm_apply, hm_mod]
    have hb_plus : (b : ℕ) + 1 = v / Δ := by dsimp [b]; omega
    rw [hb_plus, Nat.mul_comm (v / Δ) Δ, Nat.div_add_mod]
  · exfalso; apply hb'
    have hΔpos : 0 < Δ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb
    set b : Fin R := ⟨v / Δ - 1, by omega⟩
    have hm_div : (((k.symm b : ℕ) + 1) * Δ + v % Δ) / Δ = (k.symm b : ℕ) + 1 := by
      rw [Nat.mul_comm _ Δ, Nat.mul_add_div hΔpos, Nat.div_eq_of_lt (Nat.mod_lt _ hΔpos),
        Nat.add_zero]
    have hk_lt : (k.symm b : ℕ) < R := (k.symm b).isLt; omega
  · rfl

private def delayPermFun (N R Δ : ℕ) (k : Equiv.Perm (Fin R)) (n : ZMod N) : ZMod N :=
  if (R + 1) * Δ ≤ N then (delayPermStep R Δ k n.val : ZMod N) else n

private theorem delayPermFun_left_inv (N R Δ : ℕ) [NeZero N] (k : Equiv.Perm (Fin R)) (n : ZMod N) :
    delayPermFun N R Δ k.symm (delayPermFun N R Δ k n) = n := by
  dsimp [delayPermFun]
  split_ifs with hN
  · have hval : ((delayPermStep R Δ k n.val : ℕ) : ZMod N).val = delayPermStep R Δ k n.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (delayPermStep_lt hN k n.val_lt)]
    rw [hval, delayPermStep_left_inv, ZMod.natCast_zmod_val]
  · rfl

/-- Coordinate permutation on `ZMod N` that permutes the `R` RIS delay blocks `[r Δ, (r+1)Δ)`
(`r = 1, ..., R`) according to `k` while fixing block `0` and all coordinates `≥ (R + 1) * Δ`. -/
def delayPermEquiv (N R Δ : ℕ) [NeZero N] (k : Equiv.Perm (Fin R)) : ZMod N ≃ ZMod N where
  toFun := delayPermFun N R Δ k
  invFun := delayPermFun N R Δ k.symm
  left_inv := delayPermFun_left_inv N R Δ k
  right_inv := delayPermFun_left_inv N R Δ k.symm

/-- Permutation matrix `P_k` of size `N × N` representing the cyclic-delay permutation `k`
(`CPSC-RIS.tex`, eq. `(35)`). -/
noncomputable def delayPermMatrix (N R Δ : ℕ) [NeZero N] (k : Equiv.Perm (Fin R)) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Equiv.Perm.permMatrix ℂ (delayPermEquiv N R Δ k)

theorem delayPermMatrix_def (N R Δ : ℕ) [NeZero N] (k : Equiv.Perm (Fin R)) :
    delayPermMatrix N R Δ k = Equiv.Perm.permMatrix ℂ (delayPermEquiv N R Δ k) := by
  rfl

theorem delayPermMatrix_mulVec_apply (N R Δ : ℕ) [NeZero N] (k : Equiv.Perm (Fin R))
    (v : ZMod N → ℂ) (n : ZMod N) :
    (delayPermMatrix N R Δ k *ᵥ v) n = v (delayPermEquiv N R Δ k n) := by
  rw [delayPermMatrix_def, Matrix.permMatrix_mulVec, Function.comp_apply]

/-- Left unitarity `P_kᴴ * P_k = I` of the cyclic-delay permutation matrix. -/
theorem delayPermMatrix_conjTranspose_mul_self (N R Δ : ℕ) [NeZero N] (k : Equiv.Perm (Fin R)) :
    (delayPermMatrix N R Δ k)ᴴ * delayPermMatrix N R Δ k = 1 := by
  rw [delayPermMatrix_def, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

/-- Right unitarity `P_k * P_kᴴ = I` of the cyclic-delay permutation matrix. -/
theorem delayPermMatrix_mul_conjTranspose (N R Δ : ℕ) [NeZero N] (k : Equiv.Perm (Fin R)) :
    delayPermMatrix N R Δ k * (delayPermMatrix N R Δ k)ᴴ = 1 := by
  rw [delayPermMatrix_def, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- **Permutation Factorization of the Index-Modulated CIR** (`CPSC-RIS.tex`, Section IV-C):
`P_k *ᵥ g_eq = g_{eq,k}` whenever `L_tap r ≤ Δ` and `(R + 1) * Δ ≤ N`. -/
theorem delayPermMatrix_mulVec_equivCIR {N R Δ : ℕ} [NeZero N]
    {L_tap : Fin (R + 1) → ℕ} (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ)
    (hN : (R + 1) * Δ ≤ N) (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (k : Equiv.Perm (Fin R)) :
    delayPermMatrix N R Δ k *ᵥ equivCIR N R Δ g = imEquivCIR N R Δ g k := by
  ext n
  have hfun : delayPermEquiv N R Δ k n = (delayPermStep R Δ k n.val : ZMod N) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hN h
  by_cases hb0 : n.val / Δ = 0
  · have hstep : delayPermStep R Δ k n.val = n.val := by
      dsimp [delayPermStep]; split_ifs <;> [omega; rfl]
    rw [delayPermMatrix_mulVec_apply, hfun, hstep, ZMod.natCast_zmod_val,
      equivCIR_eq_blockConcat hL hN, imEquivCIR_eq_blockConcat hL hN]
    have hr : n.val / Δ < R + 1 := by omega
    have h0 : (⟨n.val / Δ, hr⟩ : Fin (R + 1)) = 0 := Fin.ext hb0
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hb0)]
    refine dite_congr (by rw [h0]) (fun _ ↦ ?_) (fun _ ↦ rfl)
    congr 1
    exact (Fin.heq_ext_iff (by rw [h0])).mpr rfl
  · by_cases hb : n.val / Δ < R + 1
    · have hboth : 1 ≤ n.val / Δ ∧ n.val / Δ < R + 1 :=
        ⟨Nat.one_le_iff_ne_zero.mpr hb0, hb⟩
      have hΔpos : 0 < Δ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hboth
      set b : Fin R := ⟨n.val / Δ - 1, by omega⟩
      set m : ℕ := ((k.symm b : ℕ) + 1) * Δ + n.val % Δ
      have hstep : delayPermStep R Δ k n.val = m := by
        dsimp [delayPermStep]; split_ifs; rfl
      rw [delayPermMatrix_mulVec_apply, hfun, hstep, equivCIR_eq_blockConcat hL hN,
        imEquivCIR_eq_blockConcat hL hN]
      have hmN : m < N := delayPermBlock_lt hN (k.symm b) _ (Nat.mod_lt _ hΔpos)
      have hm_div : (m : ZMod N).val / Δ = (k.symm b : ℕ) + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmN]; dsimp [m]
        rw [Nat.mul_comm _ Δ, Nat.mul_add_div hΔpos, Nat.div_eq_of_lt (Nat.mod_lt _ hΔpos),
          Nat.add_zero]
      have hm_mod : (m : ZMod N).val % Δ = n.val % Δ := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmN]; dsimp [m]
        rw [Nat.mul_comm _ Δ, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hΔpos)]
      have hm_lt : (m : ZMod N).val / Δ < R + 1 := by have := (k.symm b).isLt; omega
      have hidx : (⟨(m : ZMod N).val / Δ, hm_lt⟩ : Fin (R + 1)) = (k.symm b).succ :=
        Fin.ext hm_div
      rw [dite_eq_left_of_eq_true (eq_true hm_lt), dite_eq_right_of_eq_false (eq_false hb0),
        dite_eq_left_of_eq_true (eq_true hb)]
      refine dite_congr (by rw [hm_mod, hidx]) (fun _ ↦ ?_) (fun _ ↦ rfl)
      congr 1
      exact (Fin.heq_ext_iff (by rw [hidx])).mpr hm_mod
    · have hstep : delayPermStep R Δ k n.val = n.val := by
        dsimp [delayPermStep]; split_ifs <;> [omega; rfl]
      rw [delayPermMatrix_mulVec_apply, hfun, hstep, ZMod.natCast_zmod_val,
        equivCIR_eq_blockConcat hL hN, imEquivCIR_eq_blockConcat hL hN]
      rw [dite_eq_right_of_eq_false (eq_false hb), dite_eq_right_of_eq_false (eq_false hb0),
        dite_eq_right_of_eq_false (eq_false hb)]

/-- **Equivalent CPSC-RIS-IM Received Signal Model** (`CPSC-RIS.tex`, eqs. `(33)` and `(35)`):
`y = X_tilde g_{eq,k} + w = X_tilde P_k g_eq + w`. -/
theorem imReceivedSignal_eq_mulVec_delayPermMatrix {N R Δ M : ℕ} [NeZero N]
    {L_tap : Fin (R + 1) → ℕ} (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ)
    (hN : (R + 1) * Δ ≤ N) (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (k : Equiv.Perm (Fin R)) (x w : ZMod N → ℂ) :
    Matrix.circulant (anchorRotate M x) *ᵥ imEquivCIR N R Δ g k + w =
      (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k) *ᵥ
        equivCIR N R Δ g + w := by
  rw [← delayPermMatrix_mulVec_equivCIR hL hN g k, Matrix.mulVec_mulVec]

end Papers.arxiv_2201_02053

end
