module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "Multicarrier
   Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions",
   arXiv:2206.13382 (v1), https://arxiv.org/abs/2206.13382. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13382.Defs
public import Papers.arxiv_2206_13382.PulseOrthogonality

/-!
# ODDM Digital Sequence, PS-OFDM Symbols, and Transmit Waveforms

Staggered upsampled-OFDM digital sequence, pulse-shaped OFDM (PS-OFDM) symbols `\tilde x_m(t)`,
ODDM transmit waveform `x(t)` (eq. (3)), cyclic-prefix ODDM waveform `x_{cp}(t)` (eq. (4)),
time-support bounds, and the Section IV `a(t)`-filtering approximation bound from Hai Lin and
Jinhong Yuan, *Multicarrier Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine
Resolutions* (`arXiv:2206.13382v1`).

## Main definitions

- `psOfdmSymbol`: `m`-th PS-OFDM symbol `\tilde x_m(t)` shaped by `u(t)` (Section II-C).
- `oddmWaveform`: ODDM analog frame `x(t)` formed by `M` staggered PS-OFDM symbols (eq. (3)).
- `cpOddmWaveform`: cyclic-prefix ODDM waveform `x_{cp}(t)` shaped by `u_{cp}(t)` (eq. (4)).
- `oddmDigitalSeq`: staggered upsampled-OFDM digital sequence of length `M * N` (Section II-B,
  Fig. 1).
- `discreteFilteredWaveform`: analog signal obtained by filtering `oddmDigitalSeq` with `a(t)`
  (Section IV).

## Main theorems

- `oddmWaveform_eq_sum_psOfdmSymbol`: `x(t) = ∑_{m=0}^{M-1} \tilde x_m(t - m T / M)`.
- `oddmWaveform_eq_zero_of_lt`, `oddmWaveform_eq_zero_of_gt`: support of `x(t)` inside
  `[-Q T / M, N T + Q T / M]` (eq. (3)).
- `cpOddmWaveform_eq_zero_of_lt`, `cpOddmWaveform_cpSpan_subset`,
  `cpOddmWaveform_eq_zero_of_lt_of_ge`, `cpOddmWaveform_eq_zero_of_gt`,
  `cpOddmWaveform_eq_oddmWaveform_of_gt`: support of `x_{cp}(t)` inside
  `[-T - Q T / M, N T + Q T / M]`, containment of `[-(L + Q - 1) T / M, N T + Q T / M]` for
  `L ≤ M`, and agreement with `x(t)` after the guard interval (eq. (4)).
- `oddmDigitalSeq_idx`, `discreteFilteredWaveform_eq_sum`: indexing of the staggered
  upsampled-OFDM sequence at `k = \dot n M + m`.
- `norm_oddmWaveform_sub_discreteFilteredWaveform_le`: quantitative Section IV approximation bound
  between `u(t)`-shaped ODDM and `a(t)`-filtered digital OTFS/ODDM.

## Source correspondence

From `icc2022_CR.tex` (`arXiv:2206.13382v1`):
- Section II-B (`icc2022_CR.tex:498-501`) & Fig. 1 (`oddm_iccv2.eps`): `oddmDigitalSeq`,
  `oddmDigitalSeq_idx`.
- Section II-C (`icc2022_CR.tex:547-553`), eq. (3): `psOfdmSymbol`,
  `oddmWaveform`, `oddmWaveform_eq_sum_psOfdmSymbol`, `oddmWaveform_eq_zero_of_lt`,
  `oddmWaveform_eq_zero_of_gt`.
- Section II-C (`icc2022_CR.tex:553-561`), eq. (4): `cpOddmWaveform`,
  `cpOddmWaveform_eq_zero_of_lt`, `cpOddmWaveform_cpSpan_subset`,
  `cpOddmWaveform_eq_zero_of_lt_of_ge`, `cpOddmWaveform_eq_zero_of_gt`,
  `cpOddmWaveform_eq_oddmWaveform_of_gt`.
- Section IV (`icc2022_CR.tex:653`): `discreteFilteredWaveform`,
  `discreteFilteredWaveform_eq_sum`, `norm_oddmWaveform_sub_discreteFilteredWaveform_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_13382

/-! ### 1. PS-OFDM Symbols and ODDM Transmit Waveform (eq. (3)) -/

/-- The `m`-th pulse-shaped OFDM (PS-OFDM) symbol `\tilde x_m(t)` with subcarrier spacing
`1 / (N T)` shaped by `u(t)` (Section II-C). -/
def psOfdmSymbol (P : DDSystemParams) (u : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (t : ℝ) : ℂ :=
  ∑ n : Fin P.N,
    X m n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * t) / ((P.N : ℝ) * P.T))) *
      (u t : ℂ)

theorem psOfdmSymbol_def (P : DDSystemParams) (u : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) :
    psOfdmSymbol P u X m =
      fun t : ℝ ↦ ∑ n : Fin P.N,
        X m n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * t) / ((P.N : ℝ) * P.T))) *
          (u t : ℂ) := by
  unfold psOfdmSymbol; rfl

@[simp]
theorem psOfdmSymbol_apply (P : DDSystemParams) (u : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) (t : ℝ) :
    psOfdmSymbol P u X m t =
      ∑ n : Fin P.N,
        X m n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * t) / ((P.N : ℝ) * P.T))) *
          (u t : ℂ) := by
  unfold psOfdmSymbol; rfl

/-- ODDM transmit waveform `x(t)` formed by staggering `M` PS-OFDM symbols at interval `T / M`
(Section II-C, eq. (3)). -/
def oddmWaveform (P : DDSystemParams) (u : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) : ℂ :=
  ∑ m : Fin P.M, ∑ n : Fin P.N,
    X m n * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))

theorem oddmWaveform_def (P : DDSystemParams) (u : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ) :
    oddmWaveform P u X =
      fun t : ℝ ↦ ∑ m : Fin P.M, ∑ n : Fin P.N,
        X m n * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold oddmWaveform; rfl

@[simp]
theorem oddmWaveform_apply (P : DDSystemParams) (u : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (t : ℝ) :
    oddmWaveform P u X t =
      ∑ m : Fin P.M, ∑ n : Fin P.N,
        X m n * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold oddmWaveform; rfl

/-- Decomposition of the ODDM waveform `x(t)` as the sum of `M` staggered PS-OFDM symbols
`\tilde x_m(t - m T / M)` (Section II-C, eq. (3)). -/
theorem oddmWaveform_eq_sum_psOfdmSymbol (P : DDSystemParams) (u : ℝ → ℝ)
    (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) :
    oddmWaveform P u X t =
      ∑ m : Fin P.M, psOfdmSymbol P u X m (t - (m : ℝ) * P.delayRes) := by
  rw [oddmWaveform_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [psOfdmSymbol_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast
  ring

/-- `x(t) = 0` for `t < -Q * (T / M)` (Section II-C, eq. (3)). -/
theorem oddmWaveform_eq_zero_of_lt {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) {t : ℝ} (ht : t < -(P.Q * P.delayRes)) :
    oddmWaveform P (pulseTrain P a) X t = 0 := by
  rw [oddmWaveform_apply]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) * P.delayRes :=
    mul_nonneg (Nat.cast_nonneg _) P.delayRes_pos.le
  rw [pulseTrain_eq_zero_of_lt a (by linarith), Complex.ofReal_zero, mul_zero, zero_mul]

/-- `x(t) = 0` for `t > N * T + Q * (T / M)` (Section II-C, eq. (3)). -/
theorem oddmWaveform_eq_zero_of_gt {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) {t : ℝ} (ht : P.frameDuration + P.Q * P.delayRes < t) :
    oddmWaveform P (pulseTrain P a) X t = 0 := by
  rw [oddmWaveform_apply]
  rw [DDSystemParams.frameDuration_def] at ht
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  have hm_lt : (m : ℝ) < (P.M : ℝ) := Nat.cast_lt.mpr m.isLt
  have hmT : (m : ℝ) * P.delayRes < P.T := by
    calc (m : ℝ) * P.delayRes < (P.M : ℝ) * P.delayRes :=
          mul_lt_mul_of_pos_right hm_lt P.delayRes_pos
      _ = P.T := P.natCast_M_mul_delayRes
  have hgt : ((P.N : ℝ) - 1) * P.T + P.Q * P.delayRes < t - (m : ℝ) * P.delayRes := by
    linarith
  rw [pulseTrain_eq_zero_of_gt a hgt, Complex.ofReal_zero, mul_zero, zero_mul]

/-! ### 2. Cyclic-Prefix ODDM Waveform (eq. (4)) -/

/-- Cyclic-prefix included ODDM transmit waveform `x_{cp}(t)` obtained by replacing `u(t)` with
`u_{cp}(t)` (Section II-C, eq. (4)). -/
def cpOddmWaveform (P : DDSystemParams) (ucp : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) : ℂ :=
  ∑ m : Fin P.M, ∑ n : Fin P.N,
    X m n * (ucp (t - (m : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))

theorem cpOddmWaveform_def (P : DDSystemParams) (ucp : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ) :
    cpOddmWaveform P ucp X =
      fun t : ℝ ↦ ∑ m : Fin P.M, ∑ n : Fin P.N,
        X m n * (ucp (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold cpOddmWaveform; rfl

@[simp]
theorem cpOddmWaveform_apply (P : DDSystemParams) (ucp : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (t : ℝ) :
    cpOddmWaveform P ucp X t =
      ∑ m : Fin P.M, ∑ n : Fin P.N,
        X m n * (ucp (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold cpOddmWaveform; rfl

/-- Decomposition of `x_{cp}(t)` into staggered PS-OFDM symbols shaped by `u_{cp}(t)`. -/
theorem cpOddmWaveform_eq_sum_psOfdmSymbol (P : DDSystemParams) (ucp : ℝ → ℝ)
    (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) :
    cpOddmWaveform P ucp X t =
      ∑ m : Fin P.M, psOfdmSymbol P ucp X m (t - (m : ℝ) * P.delayRes) := by
  rw [cpOddmWaveform_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [psOfdmSymbol_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast
  ring

/-- `x_{cp}(t) = 0` for `t < -T - Q * (T / M)` (Section II-C, eq. (4)). -/
theorem cpOddmWaveform_eq_zero_of_lt {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) {t : ℝ} (ht : t < -P.T - P.Q * P.delayRes) :
    cpOddmWaveform P (cpPulseTrain P a) X t = 0 := by
  rw [cpOddmWaveform_apply]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) * P.delayRes :=
    mul_nonneg (Nat.cast_nonneg _) P.delayRes_pos.le
  rw [cpPulseTrain_eq_zero_of_lt a (by linarith), Complex.ofReal_zero, mul_zero, zero_mul]

/-- For CP parameter `L ≤ M`, the active CP frame interval
`[-(L + Q - 1) * (T / M), N T + Q * (T / M)]` is contained in
`[-T - Q * (T / M), N T + Q * (T / M)]` (Section II-C, eq. (4)). -/
theorem cpOddmWaveform_cpSpan_subset (P : DDSystemParams) {L : ℕ} (hL : L ≤ P.M) :
    Set.Icc (-((((L : ℤ) + (P.Q : ℤ) - 1 : ℤ) : ℝ) * P.delayRes))
      (P.frameDuration + P.Q * P.delayRes) ⊆
    Set.Icc (-P.T - P.Q * P.delayRes) (P.frameDuration + P.Q * P.delayRes) := by
  intro t ht
  refine ⟨?_, ht.2⟩
  have hLT : (L : ℝ) * P.delayRes ≤ P.T := by
    calc (L : ℝ) * P.delayRes ≤ (P.M : ℝ) * P.delayRes :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) P.delayRes_pos.le
      _ = P.T := P.natCast_M_mul_delayRes
  have hLT' : -P.T ≤ -((L : ℝ) * P.delayRes) := neg_le_neg hLT
  have h1 := ht.1
  push_cast at h1
  ring_nf at h1
  linarith [P.delayRes_pos]

/-- When `M + 1 ≤ L` (covering full `T`-length CP), `x_{cp}(t) = 0` for
`t < -(L + Q - 1) * (T / M)` (Section II-C, eq. (4)). -/
theorem cpOddmWaveform_eq_zero_of_lt_of_ge {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) {L : ℕ} (hL : P.M + 1 ≤ L) {t : ℝ}
    (ht : t < -((((L : ℤ) + (P.Q : ℤ) - 1 : ℤ) : ℝ) * P.delayRes)) :
    cpOddmWaveform P (cpPulseTrain P a) X t = 0 := by
  refine cpOddmWaveform_eq_zero_of_lt a X ?_
  have hLT : P.T + P.delayRes ≤ (L : ℝ) * P.delayRes := by
    calc P.T + P.delayRes = ((P.M : ℝ) + 1) * P.delayRes := by
          rw [add_mul, one_mul, P.natCast_M_mul_delayRes]
      _ ≤ (L : ℝ) * P.delayRes := by
          have hcast : (((P.M + 1 : ℕ) : ℝ)) ≤ (L : ℝ) := Nat.cast_le.mpr hL
          push_cast at hcast
          exact mul_le_mul_of_nonneg_right hcast P.delayRes_pos.le
  have hLT' : -((L : ℝ) * P.delayRes) ≤ -(P.T + P.delayRes) := neg_le_neg hLT
  push_cast at ht
  ring_nf at ht
  linarith [P.delayRes_pos]

/-- `x_{cp}(t) = 0` for `t > N * T + Q * (T / M)` (Section II-C, eq. (4)). -/
theorem cpOddmWaveform_eq_zero_of_gt {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) {t : ℝ} (ht : P.frameDuration + P.Q * P.delayRes < t) :
    cpOddmWaveform P (cpPulseTrain P a) X t = 0 := by
  rw [cpOddmWaveform_apply]
  rw [DDSystemParams.frameDuration_def] at ht
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  have hm_lt : (m : ℝ) < (P.M : ℝ) := Nat.cast_lt.mpr m.isLt
  have hmT : (m : ℝ) * P.delayRes < P.T := by
    calc (m : ℝ) * P.delayRes < (P.M : ℝ) * P.delayRes :=
          mul_lt_mul_of_pos_right hm_lt P.delayRes_pos
      _ = P.T := P.natCast_M_mul_delayRes
  have hgt : ((P.N : ℝ) - 1) * P.T + P.Q * P.delayRes < t - (m : ℝ) * P.delayRes := by
    linarith
  rw [cpPulseTrain_eq_zero_of_gt a hgt, Complex.ofReal_zero, mul_zero, zero_mul]

/-- After the cyclic-prefix guard interval (`t > (Q - 1) * (T / M)`), `x_{cp}(t)` coincides
pointwise with the unprefixed ODDM waveform `x(t)` (Section II-C). -/
theorem cpOddmWaveform_eq_oddmWaveform_of_gt {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (X : Fin P.M → Fin P.N → ℂ) {t : ℝ}
    (ht : (((P.Q : ℤ) - 1 : ℤ) : ℝ) * P.delayRes < t) :
    cpOddmWaveform P (cpPulseTrain P a) X t = oddmWaveform P (pulseTrain P a) X t := by
  rw [cpOddmWaveform_apply, oddmWaveform_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hm_le : (m : ℝ) ≤ (P.M : ℝ) - 1 := by
    have hlt : (m : ℕ) + 1 ≤ P.M := m.isLt
    have hcast : (((m : ℕ) + 1 : ℕ) : ℝ) ≤ (P.M : ℝ) := Nat.cast_le.mpr hlt
    push_cast at hcast
    linarith
  have hmT : (m : ℝ) * P.delayRes ≤ P.T - P.delayRes := by
    calc (m : ℝ) * P.delayRes ≤ ((P.M : ℝ) - 1) * P.delayRes :=
          mul_le_mul_of_nonneg_right hm_le P.delayRes_pos.le
      _ = (P.M : ℝ) * P.delayRes - P.delayRes := by ring
      _ = P.T - P.delayRes := by rw [P.natCast_M_mul_delayRes]
  push_cast at ht
  have hgt : -P.T + P.Q * P.delayRes < t - (m : ℝ) * P.delayRes := by
    linarith
  rw [cpPulseTrain_eq_pulseTrain_of_gt a hgt]

/-! ### 3. Staggered Upsampled-OFDM Digital Sequence and Section IV Approximation -/

/-- Index bound `nDot * M + m < M * N` for `m : Fin M` and `nDot < N`. -/
lemma mul_M_add_lt_mul (P : DDSystemParams) (m : Fin P.M) {nDot : ℕ} (hnDot : nDot < P.N) :
    nDot * P.M + (m : ℕ) < P.M * P.N := by
  have hm : (m : ℕ) < P.M := m.isLt
  have hn : nDot + 1 ≤ P.N := hnDot
  nlinarith [P.hM]

/-- ODDM digital domain sequence of length `M * N`: column-wise `N`-point IDFT of `X^T`
upsampled by `M` and staggered by `T / M`, placing sample `(m, nDot)` at `k = nDot * M + m`
(Section II-B, Fig. 1). -/
def oddmDigitalSeq (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (k : Fin (P.M * P.N)) : ℂ :=
  let m : Fin P.M := ⟨k.1 % P.M, Nat.mod_lt k.1 P.hM⟩
  let nDot : ℕ := k.1 / P.M
  ∑ n : Fin P.N,
    X m n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))

theorem oddmDigitalSeq_def (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ) :
    oddmDigitalSeq P X =
      fun k : Fin (P.M * P.N) ↦
        let m : Fin P.M := ⟨k.1 % P.M, Nat.mod_lt k.1 P.hM⟩
        let nDot : ℕ := k.1 / P.M
        ∑ n : Fin P.N,
          X m n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) := by
  unfold oddmDigitalSeq; rfl

@[simp]
theorem oddmDigitalSeq_apply (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (k : Fin (P.M * P.N)) :
    oddmDigitalSeq P X k =
      let m : Fin P.M := ⟨k.1 % P.M, Nat.mod_lt k.1 P.hM⟩
      let nDot : ℕ := k.1 / P.M
      ∑ n : Fin P.N,
        X m n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) := by
  unfold oddmDigitalSeq; rfl

/-- Evaluation of `oddmDigitalSeq` at the staggered index `k = nDot * M + m`
(Section II-B, Fig. 1). -/
theorem oddmDigitalSeq_idx (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (m : Fin P.M) {nDot : ℕ} (hk : nDot * P.M + (m : ℕ) < P.M * P.N) :
    oddmDigitalSeq P X ⟨nDot * P.M + (m : ℕ), hk⟩ =
      ∑ n : Fin P.N,
        X m n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) := by
  rw [oddmDigitalSeq_apply]
  dsimp only
  have hmod : (nDot * P.M + (m : ℕ)) % P.M = (m : ℕ) := by
    rw [Nat.mul_comm nDot P.M, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hdiv : (nDot * P.M + (m : ℕ)) / P.M = nDot := by
    rw [Nat.mul_comm nDot P.M, Nat.mul_add_div P.hM, Nat.div_eq_of_lt m.isLt, add_zero]
  have hm_eq : (⟨(nDot * P.M + (m : ℕ)) % P.M, Nat.mod_lt _ P.hM⟩ : Fin P.M) = m :=
    Fin.ext hmod
  rw [hm_eq, hdiv]

/-- Continuous-time signal obtained by filtering the staggered digital sequence `oddmDigitalSeq`
directly with the square-root Nyquist pulse `a(t)` at symbol interval `T / M` (Section IV). -/
def discreteFilteredWaveform (P : DDSystemParams) (a : ℝ → ℝ)
    (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin (P.M * P.N), oddmDigitalSeq P X k * (a (t - (k : ℝ) * P.delayRes) : ℂ)

theorem discreteFilteredWaveform_def (P : DDSystemParams) (a : ℝ → ℝ)
    (X : Fin P.M → Fin P.N → ℂ) :
    discreteFilteredWaveform P a X =
      fun t : ℝ ↦
        ∑ k : Fin (P.M * P.N), oddmDigitalSeq P X k * (a (t - (k : ℝ) * P.delayRes) : ℂ) := by
  unfold discreteFilteredWaveform; rfl

@[simp]
theorem discreteFilteredWaveform_apply (P : DDSystemParams) (a : ℝ → ℝ)
    (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) :
    discreteFilteredWaveform P a X t =
      ∑ k : Fin (P.M * P.N), oddmDigitalSeq P X k * (a (t - (k : ℝ) * P.delayRes) : ℂ) := by
  unfold discreteFilteredWaveform; rfl

/-- Decomposition of `discreteFilteredWaveform` over delay index `m : Fin M` and frame index
`nDot ∈ range N` (Section IV). -/
theorem discreteFilteredWaveform_eq_sum (P : DDSystemParams) (a : ℝ → ℝ)
    (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) :
    discreteFilteredWaveform P a X t =
      ∑ m : Fin P.M, ∑ nDot ∈ Finset.range P.N,
        (∑ n : Fin P.N,
          X m n * Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) *
        (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) := by
  rw [discreteFilteredWaveform_apply, Finset.sum_comm, ← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun (p : ℕ × Fin P.M) (hp : p ∈ Finset.range P.N ×ˢ (Finset.univ : Finset (Fin P.M))) ↦
      (⟨p.1 * P.M + (p.2 : ℕ), mul_M_add_lt_mul P p.2
        (Finset.mem_range.mp (Finset.mem_product.mp hp).1)⟩ : Fin (P.M * P.N)))
    ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro p1 hp1 p2 hp2 heq
    have hval : p1.1 * P.M + (p1.2 : ℕ) = p2.1 * P.M + (p2.2 : ℕ) :=
      congrArg Fin.val heq
    have hdiv : p1.1 = p2.1 := by
      have h1 := congrArg (· / P.M) hval
      rwa [Nat.mul_comm p1.1 P.M, Nat.mul_add_div P.hM, Nat.div_eq_of_lt p1.2.isLt, add_zero,
        Nat.mul_comm p2.1 P.M, Nat.mul_add_div P.hM, Nat.div_eq_of_lt p2.2.isLt, add_zero] at h1
    have hmod : p1.2 = p2.2 := by
      ext
      have h2 := congrArg (· % P.M) hval
      rwa [Nat.mul_comm p1.1 P.M, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.2.isLt,
        Nat.mul_comm p2.1 P.M, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.2.isLt] at h2
    exact Prod.ext hdiv hmod
  · intro k _
    refine ⟨(k.1 / P.M, ⟨k.1 % P.M, Nat.mod_lt k.1 P.hM⟩), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
      exact Nat.div_lt_of_lt_mul k.isLt
    · ext
      dsimp only
      linarith [Nat.div_add_mod k.1 P.M]
  · intro p hp
    rcases p with ⟨nDot, m⟩
    dsimp only
    rw [oddmDigitalSeq_idx]
    congr 1
    push_cast
    have hshift :
        ((nDot : ℝ) * (P.M : ℝ) + (m : ℝ)) * P.delayRes =
          (m : ℝ) * P.delayRes + (nDot : ℝ) * P.T := by
      calc ((nDot : ℝ) * (P.M : ℝ) + (m : ℝ)) * P.delayRes
          = (m : ℝ) * P.delayRes + (nDot : ℝ) * ((P.M : ℝ) * P.delayRes) := by ring
        _ = (m : ℝ) * P.delayRes + (nDot : ℝ) * P.T := by rw [P.natCast_M_mul_delayRes]
    exact congrArg (fun x : ℝ ↦ (a x : ℂ)) (by linarith)

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rwa [h2] at h
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    have habs2 : |Real.sin (θ / 2)| ^ 2 = (Real.sin (θ / 2)) ^ 2 := sq_abs _
    rw [hcos, hsin2]
    linear_combination 4 * (Real.sin (θ / 2)) ^ 2 * hcs - 4 * habs2
  have hnonneg1 : 0 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  have heq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    nlinarith
  rw [heq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at hsin
  linarith

/-- Quantitative Section IV approximation bound comparing the `u(t)`-shaped ODDM waveform `x(t)`
to the `a(t)`-filtered staggered digital sequence (`Q ≪ M / 2`). -/
theorem norm_oddmWaveform_sub_discreteFilteredWaveform_le {P : DDSystemParams}
    (a : SqrtNyquistPulse P) (X : Fin P.M → Fin P.N → ℂ) (t : ℝ) :
    ‖oddmWaveform P (pulseTrain P a) X t - discreteFilteredWaveform P a X t‖ ≤
      (2 * Real.pi * (P.Q : ℝ) / (P.M : ℝ)) *
        ∑ m : Fin P.M, ∑ n : Fin P.N,
          ‖X m n‖ * ((n : ℝ) / (P.N : ℝ)) *
            pulseTrain P (fun τ ↦ |a τ|) (t - (m : ℝ) * P.delayRes) := by
  have hdiff_eq :
      oddmWaveform P (pulseTrain P a) X t - discreteFilteredWaveform P a X t =
        ∑ m : Fin P.M, ∑ n : Fin P.N, ∑ nDot ∈ Finset.range P.N,
          X m n * (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) -
             Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) := by
    rw [oddmWaveform_apply, discreteFilteredWaveform_eq_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [Finset.sum_mul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [pulseTrain_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun nDot _ ↦ ?_
    ring
  rw [hdiff_eq]
  have htri :
      ‖∑ m : Fin P.M, ∑ n : Fin P.N, ∑ nDot ∈ Finset.range P.N,
        X m n * (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) -
           Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))))‖ ≤
      ∑ m : Fin P.M, ∑ n : Fin P.N, ∑ nDot ∈ Finset.range P.N,
        (2 * Real.pi * (P.Q : ℝ) / (P.M : ℝ)) *
          (‖X m n‖ * ((n : ℝ) / (P.N : ℝ)) *
            |a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T)|) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun nDot _ ↦ ?_)
    let τ : ℝ := t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T
    by_cases hsupp : P.Q * P.delayRes < |τ|
    · have ha0 : a τ = 0 := a.eq_zero_of_abs_gt hsupp
      simp [τ, ha0]
    · push Not at hsupp
      have hfactor :
          Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) -
            Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) =
          Complex.exp ((((2 * Real.pi * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) : ℝ) : ℂ) *
              Complex.I) *
            (Complex.exp ((((2 * Real.pi * ((n : ℝ) * τ) / ((P.N : ℝ) * P.T)) : ℝ) : ℂ) *
              Complex.I) - 1) := by
        symm
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1
        · congr 1
          dsimp only [τ]
          push_cast
          field_simp [P.N_ne_zero, P.T_ne_zero]
          ring
        · congr 1
          push_cast
          ring
      have hnorm_diff :
          ‖Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) -
            Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))‖ ≤
            (2 * Real.pi * (P.Q : ℝ) / (P.M : ℝ)) * ((n : ℝ) / (P.N : ℝ)) := by
        rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (norm_exp_ofReal_mul_I_sub_one_le _).trans ?_
        have habs : |2 * Real.pi * ((n : ℝ) * τ) / ((P.N : ℝ) * P.T)| =
            (2 * Real.pi * (n : ℝ) * |τ|) / ((P.N : ℝ) * P.T) := by
          rw [abs_div, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (mul_pos P.N_pos_real P.hT)]
          ring
        rw [habs]
        have h1 : 2 * Real.pi * (n : ℝ) * |τ| ≤
            2 * Real.pi * (n : ℝ) * (P.Q * P.delayRes) :=
          mul_le_mul_of_nonneg_left hsupp (by positivity)
        have h2 : (2 * Real.pi * (n : ℝ) * |τ|) / ((P.N : ℝ) * P.T) ≤
            (2 * Real.pi * (n : ℝ) * (P.Q * P.delayRes)) / ((P.N : ℝ) * P.T) :=
          div_le_div_of_nonneg_right h1 (mul_pos P.N_pos_real P.hT).le
        refine h2.trans_eq ?_
        rw [DDSystemParams.delayRes_def]
        field_simp [P.M_ne_zero, P.N_ne_zero, P.T_ne_zero]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnonneg : 0 ≤ ‖X m n‖ * |a τ| :=
        mul_nonneg (norm_nonneg _) (abs_nonneg _)
      calc ‖X m n‖ * |a τ| *
            ‖Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) -
             Complex.exp (2 * Real.pi * Complex.I *
              (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))‖
          ≤ ‖X m n‖ * |a τ| *
              ((2 * Real.pi * (P.Q : ℝ) / (P.M : ℝ)) * ((n : ℝ) / (P.N : ℝ))) :=
            mul_le_mul_of_nonneg_left hnorm_diff hnonneg
        _ = (2 * Real.pi * (P.Q : ℝ) / (P.M : ℝ)) *
              (‖X m n‖ * ((n : ℝ) / (P.N : ℝ)) * |a τ|) := by
            ring
  refine htri.trans_eq ?_
  simp_rw [← Finset.mul_sum, pulseTrain_apply]

/-- Zero-Doppler exactness: when only the `n = 0` Doppler bin carries nonzero symbols, `x(t)`
equals the `a(t)`-filtered staggered digital sequence identically. -/
theorem oddmWaveform_eq_discreteFilteredWaveform_of_zero_doppler {P : DDSystemParams}
    (a : SqrtNyquistPulse P) (X : Fin P.M → Fin P.N → ℂ)
    (hX : ∀ (m : Fin P.M) (n : Fin P.N), n.1 ≠ 0 → X m n = 0) (t : ℝ) :
    oddmWaveform P (pulseTrain P a) X t = discreteFilteredWaveform P a X t := by
  have hle := norm_oddmWaveform_sub_discreteFilteredWaveform_le a X t
  have hrhs :
      (2 * Real.pi * (P.Q : ℝ) / (P.M : ℝ)) *
        ∑ m : Fin P.M, ∑ n : Fin P.N,
          ‖X m n‖ * ((n : ℝ) / (P.N : ℝ)) *
            pulseTrain P (fun τ ↦ |a τ|) (t - (m : ℝ) * P.delayRes) = 0 := by
    suffices hsum :
        (∑ m : Fin P.M, ∑ n : Fin P.N,
          ‖X m n‖ * ((n : ℝ) / (P.N : ℝ)) *
            pulseTrain P (fun τ ↦ |a τ|) (t - (m : ℝ) * P.delayRes)) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hn : n.1 = 0
    · simp [hn]
    · simp [hX m n hn]
  rw [hrhs] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Papers.arxiv_2206_13382
end
end
