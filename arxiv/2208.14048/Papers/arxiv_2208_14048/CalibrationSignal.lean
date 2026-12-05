module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Cao, Pan Wang, Kang Zheng, Xianghu Liang, Dongjie Liu, Mengting Lou, Jing Jin, Qixing Wang,
Dongming Wang, Yongming Huang, Xiaohu You, and Jiangzhou Wang, "Experimental Performance Evaluation
of Cell-free Massive MIMO Systems Using COTS RRU with OTA Reciprocity Calibration and Phase
Synchronization", arXiv:2208.14048 (v1), https://arxiv.org/abs/2208.14048. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# 5G NR Special-Slot Configuration and Two-Symbol CARS Design (`arXiv:2208.14048v1`)

This module formalizes the over-the-air (OTA) calibration reference signal (CARS) slot structure
and two-symbol frequency-domain waveform design for cell-free massive MIMO systems:

1. **5G NR Special-Slot (S-slot) Configuration**:
   the 3-state OFDM symbol direction carrier `Papers.arxiv_2208_14048.SymbolDir` (`dlSymbol`,
   `ulSymbol`, `gpSymbol`) and the 14-symbol S-slot schedules
   `Papers.arxiv_2208_14048.group1SlotSchedule` (single guard period at symbol `7`) and
   `Papers.arxiv_2208_14048.group2SlotSchedule` (dual guard periods at symbols `5` and `9`),
   proving guard-period counts, cross-group duplex transmission windows on symbols `5..6` and
   `7..8`, and alignment on normal downlink and uplink symbols (`0..4` and `10..13`).
2. **Two-Symbol Frequency-Domain CARS and IDFT Left Cyclic Shift**:
   the frequency-domain second CARS symbol `Papers.arxiv_2208_14048.carsSecondSymbol` defined via
   `ZMod.freqModulate (L_CP : ZMod N_FFT) x`, its explicit complex exponential form
   $x[n] \exp(2\pi i L_{\mathrm{CP}} n / N_{\mathrm{FFT}})$, comparison with the literal
   1-based indexed formula `Papers.arxiv_2208_14048.carsSecondSymbolOneBased`, and the exact
   time-domain inverse DFT left cyclic shift `Papers.arxiv_2208_14048.invDFT_carsSecondSymbol`.
3. **Cyclic-Prefix Concatenation, Periodic Extension, and Timing-Advance Recovery**:
   cyclic-prefix prepending `Papers.arxiv_2208_14048.ofdmSymbolWithCP`, two-symbol concatenation
   `Papers.arxiv_2208_14048.twoSymbolCARSBuffer`, proof that for
   $L_{\mathrm{CP}} \le N_{\mathrm{FFT}}$ the concatenated buffer forms a seamless periodic
   extension
   of the first symbol's IDFT
   (`Papers.arxiv_2208_14048.twoSymbolCARSBuffer_eq_periodic_extension`), cyclic translation of
   any $N_{\mathrm{FFT}}$-sample FFT window
   (`Papers.arxiv_2208_14048.twoSymbolCARSWindow_eq_cyclicTranslate`), exact per-subcarrier
   phase-rotation recovery (`Papers.arxiv_2208_14048.dft_twoSymbolCARSWindow_recover`), and a
   concrete 5G NR Option 7-2 witness (`N_FFT = 8`, `L_CP = 2`, `k₀ = 1`).

## Main declarations

* `Papers.arxiv_2208_14048.SymbolDir`, `Papers.arxiv_2208_14048.dlSymbol`,
  `Papers.arxiv_2208_14048.ulSymbol`, `Papers.arxiv_2208_14048.gpSymbol`,
  `Papers.arxiv_2208_14048.group1SlotSchedule`,
  `Papers.arxiv_2208_14048.group2SlotSchedule`:
  5G NR special-slot symbol directions and two-group S-slot schedules.
* `Papers.arxiv_2208_14048.card_group1_gp`, `Papers.arxiv_2208_14048.card_group2_gp`,
  `Papers.arxiv_2208_14048.cars_group1_to_group2_duplex`,
  `Papers.arxiv_2208_14048.cars_group2_to_group1_duplex`,
  `Papers.arxiv_2208_14048.normal_symbols_aligned`,
  `Papers.arxiv_2208_14048.cars_window_half_duplex`: guard-period counts, half-duplex
  calibration window, and inter-group duplex properties.
* `Papers.arxiv_2208_14048.carsSecondSymbol`,
  `Papers.arxiv_2208_14048.carsSecondSymbol_eq_exp`,
  `Papers.arxiv_2208_14048.carsSecondSymbolOneBased`,
  `Papers.arxiv_2208_14048.carsSecondSymbolOneBased_eq_mul`,
  `Papers.arxiv_2208_14048.carsSecondSymbolOneBased_ne_carsSecondSymbol`,
  `Papers.arxiv_2208_14048.invDFT_carsSecondSymbol`,
  `Papers.arxiv_2208_14048.invDFT_carsSecondSymbolOneBased`: frequency-domain CARS phase
  modulation, 1-based indexing comparison, and time-domain IDFT left cyclic shift.
* `Papers.arxiv_2208_14048.ofdmSymbolWithCP`,
  `Papers.arxiv_2208_14048.twoSymbolCARSBuffer`,
  `Papers.arxiv_2208_14048.twoSymbolCARSBuffer_eq_periodic_extension`,
  `Papers.arxiv_2208_14048.twoSymbolCARSWindow`,
  `Papers.arxiv_2208_14048.twoSymbolCARSWindow_eq_cyclicTranslate`,
  `Papers.arxiv_2208_14048.dft_twoSymbolCARSWindow_recover`,
  `Papers.arxiv_2208_14048.option72_witness_recover`:
  CP concatenation, periodic extension, timing-advance window recovery, and Option 7-2 witness.

## Source correspondence

* `Experimental.tex` (`arXiv:2208.14048v1`):
  - Section II-B,  (lines 91–102): `Papers.arxiv_2208_14048.SymbolDir`,
    `Papers.arxiv_2208_14048.dlSymbol`, `Papers.arxiv_2208_14048.ulSymbol`,
    `Papers.arxiv_2208_14048.gpSymbol`, `Papers.arxiv_2208_14048.group1SlotSchedule`,
    `Papers.arxiv_2208_14048.group2SlotSchedule`, `Papers.arxiv_2208_14048.card_group1_gp`,
    `Papers.arxiv_2208_14048.card_group2_gp`,
    `Papers.arxiv_2208_14048.cars_group1_to_group2_duplex`,
    `Papers.arxiv_2208_14048.cars_group2_to_group1_duplex`,
    `Papers.arxiv_2208_14048.normal_symbols_aligned`,
    `Papers.arxiv_2208_14048.cars_window_half_duplex`.
  - Section II-C, – (lines 119–128):
    `Papers.arxiv_2208_14048.carsSecondSymbol`,
    `Papers.arxiv_2208_14048.carsSecondSymbol_eq_exp`,
    `Papers.arxiv_2208_14048.carsSecondSymbolOneBased`,
    `Papers.arxiv_2208_14048.carsSecondSymbolOneBased_eq_mul`,
    `Papers.arxiv_2208_14048.carsSecondSymbolOneBased_ne_carsSecondSymbol`,
    `Papers.arxiv_2208_14048.invDFT_carsSecondSymbol`,
    `Papers.arxiv_2208_14048.invDFT_carsSecondSymbol_apply`,
    `Papers.arxiv_2208_14048.invDFT_carsSecondSymbolOneBased`.
  - Section II-C, – (lines 127–136):
    `Papers.arxiv_2208_14048.ofdmSymbolWithCP`,
    `Papers.arxiv_2208_14048.twoSymbolCARSBuffer`,
    `Papers.arxiv_2208_14048.twoSymbolCARSBuffer_eq_periodic_extension`,
    `Papers.arxiv_2208_14048.twoSymbolCARSWindow`,
    `Papers.arxiv_2208_14048.twoSymbolCARSWindow_eq_cyclicTranslate`,
    `Papers.arxiv_2208_14048.dft_twoSymbolCARSWindow_recover`,
    `Papers.arxiv_2208_14048.option72_witness_recover`.

## Formalization notes

* In `Experimental.tex` (`arXiv:2208.14048v1`), Section II-C introduces 1-based vector components
  $x_{i,1}, \ldots, x_{i,N_{\mathrm{FFT}}}$ and writes $\tilde{x}_{i,n} = x_{i,n}
  \exp(\iota \frac{2\pi L_{\mathrm{CP}}}{N_{\mathrm{FFT}}} n)$. Under standard 0-based DFT
  indexing $n \in \{0, \ldots, N_{\mathrm{FFT}} - 1\}$, the exact $L_{\mathrm{CP}}$-sample
  time-domain cyclic shift requires $n \in \{0, \ldots, N_{\mathrm{FFT}} - 1\}$
  (`Papers.arxiv_2208_14048.carsSecondSymbol`); literal 1-based indexing $n \mapsto n + 1$
  (`Papers.arxiv_2208_14048.carsSecondSymbolOneBased`) introduces an extraneous global phase
  rotation $\exp(2\pi i L_{\mathrm{CP}} / N_{\mathrm{FFT}}) \neq 1$ whenever
  $0 < L_{\mathrm{CP}} < N_{\mathrm{FFT}}$
  (`Papers.arxiv_2208_14048.carsSecondSymbolOneBased_eq_mul`,
  `Papers.arxiv_2208_14048.carsSecondSymbolOneBased_ne_carsSecondSymbol`).
-/

public section

open scoped ZMod

namespace Papers.arxiv_2208_14048

/-! ### 5G NR Special-Slot (S-Slot) Configuration -/

section SpecialSlot

/-- OFDM symbol direction in a 5G NR special slot: downlink (`0`), uplink (`1`), or guard
period (`2`). -/
abbrev SymbolDir := Fin 3

/-- Downlink (`D`) OFDM symbol direction in a 5G NR special slot. -/
@[expose] def dlSymbol : SymbolDir := 0

/-- Definitional equation for `Papers.arxiv_2208_14048.dlSymbol`. -/
theorem dlSymbol_def : dlSymbol = 0 := rfl

/-- Value of `Papers.arxiv_2208_14048.dlSymbol` in `ℕ`. -/
@[simp]
theorem dlSymbol_val : dlSymbol.val = 0 := rfl

/-- Uplink (`U`) OFDM symbol direction in a 5G NR special slot. -/
@[expose] def ulSymbol : SymbolDir := 1

/-- Definitional equation for `Papers.arxiv_2208_14048.ulSymbol`. -/
theorem ulSymbol_def : ulSymbol = 1 := rfl

/-- Value of `Papers.arxiv_2208_14048.ulSymbol` in `ℕ`. -/
@[simp]
theorem ulSymbol_val : ulSymbol.val = 1 := rfl

/-- Guard-period (`G`) OFDM symbol direction in a 5G NR special slot. -/
@[expose] def gpSymbol : SymbolDir := 2

/-- Definitional equation for `Papers.arxiv_2208_14048.gpSymbol`. -/
theorem gpSymbol_def : gpSymbol = 2 := rfl

/-- Value of `Papers.arxiv_2208_14048.gpSymbol` in `ℕ`. -/
@[simp]
theorem gpSymbol_val : gpSymbol.val = 2 := rfl

/-- Special-slot OFDM symbol schedule for RRU Group 1 (`0..6 ↦ dlSymbol`, `7 ↦ gpSymbol`,
`8..13 ↦ ulSymbol`), using a conventional single guard period at symbol `7`. -/
@[expose] def group1SlotSchedule (k : Fin 14) : SymbolDir :=
  if k.val < 7 then dlSymbol else if k.val = 7 then gpSymbol else ulSymbol

/-- Function-level definitional formula for `Papers.arxiv_2208_14048.group1SlotSchedule`. -/
theorem group1SlotSchedule_def :
    group1SlotSchedule = fun k : Fin 14 ↦
      if k.val < 7 then dlSymbol else if k.val = 7 then gpSymbol else ulSymbol := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.group1SlotSchedule`. -/
@[simp, grind =]
theorem group1SlotSchedule_apply (k : Fin 14) :
    group1SlotSchedule k =
      if k.val < 7 then dlSymbol else if k.val = 7 then gpSymbol else ulSymbol := rfl

/-- Special-slot OFDM symbol schedule for RRU Group 2 (`0..4 ↦ dlSymbol`, `5 ↦ gpSymbol`,
`6 ↦ ulSymbol`, `7..8 ↦ dlSymbol`, `9 ↦ gpSymbol`, `10..13 ↦ ulSymbol`), inserting two guard
periods at symbols `5` and `9` to enable bidirectional inter-group CARS exchange. -/
@[expose] def group2SlotSchedule (k : Fin 14) : SymbolDir :=
  if k.val ≤ 4 then dlSymbol
  else if k.val = 5 then gpSymbol
  else if k.val = 6 then ulSymbol
  else if k.val ≤ 8 then dlSymbol
  else if k.val = 9 then gpSymbol
  else ulSymbol

/-- Function-level definitional formula for `Papers.arxiv_2208_14048.group2SlotSchedule`. -/
theorem group2SlotSchedule_def :
    group2SlotSchedule = fun k : Fin 14 ↦
      if k.val ≤ 4 then dlSymbol
      else if k.val = 5 then gpSymbol
      else if k.val = 6 then ulSymbol
      else if k.val ≤ 8 then dlSymbol
      else if k.val = 9 then gpSymbol
      else ulSymbol := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.group2SlotSchedule`. -/
@[simp, grind =]
theorem group2SlotSchedule_apply (k : Fin 14) :
    group2SlotSchedule k =
      if k.val ≤ 4 then dlSymbol
      else if k.val = 5 then gpSymbol
      else if k.val = 6 then ulSymbol
      else if k.val ≤ 8 then dlSymbol
      else if k.val = 9 then gpSymbol
      else ulSymbol := rfl

/-- RRU Group 1 has a single guard-period symbol in the 14-symbol special slot. -/
theorem card_group1_gp :
    (Finset.univ.filter fun k ↦ group1SlotSchedule k = gpSymbol).card = 1 := by
  decide

/-- RRU Group 2 has two guard-period symbols in the 14-symbol special slot. -/
theorem card_group2_gp :
    (Finset.univ.filter fun k ↦ group2SlotSchedule k = gpSymbol).card = 2 := by
  decide

/-- During symbols `5` and `6`, RRU Group 1 transmits (`dlSymbol`) while RRU Group 2 is in the
guard period (`gpSymbol`) at symbol `5` (absorbing uplink timing advance) and receives (`ulSymbol`)
at symbol `6`. -/
theorem cars_group1_to_group2_duplex :
    group1SlotSchedule 5 = dlSymbol ∧ group2SlotSchedule 5 = gpSymbol ∧
      group1SlotSchedule 6 = dlSymbol ∧ group2SlotSchedule 6 = ulSymbol := by
  decide

/-- During symbols `7` and `8`, RRU Group 2 transmits (`dlSymbol`) while RRU Group 1 is in the
guard period (`gpSymbol`) at symbol `7` and receives (`ulSymbol`) at symbol `8`. -/
theorem cars_group2_to_group1_duplex :
    group2SlotSchedule 7 = dlSymbol ∧ group1SlotSchedule 7 = gpSymbol ∧
      group2SlotSchedule 8 = dlSymbol ∧ group1SlotSchedule 8 = ulSymbol := by
  decide

/-- On all normal downlink (`0..4`) and uplink (`10..13`) symbols outside the calibration window,
both RRU groups have identical symbol directions. -/
theorem normal_symbols_aligned (k : Fin 14) (hk : k.val ≤ 4 ∨ 10 ≤ k.val) :
    group1SlotSchedule k = group2SlotSchedule k := by
  fin_cases k <;> simp at hk ⊢

/-- Across the entire calibration window (symbols `5..9`), RRU Group 1 and RRU Group 2 never
transmit simultaneously. -/
theorem cars_window_half_duplex (k : Fin 14) (hk : 5 ≤ k.val ∧ k.val ≤ 9) :
    ¬ (group1SlotSchedule k = dlSymbol ∧ group2SlotSchedule k = dlSymbol) := by
  fin_cases k <;> simp at hk <;> decide

end SpecialSlot

/-! ### Two-Symbol Frequency-Domain CARS and IDFT Left Cyclic Shift -/

section FrequencyDomainCARS

/-- Second frequency-domain CARS symbol `CARS₂`, obtained by applying a linear frequency-domain
phase ramp of `L_CP` samples (`ZMod.freqModulate (L_CP : ZMod N_FFT) x`) to the first CARS
symbol `x : ZMod N_FFT → ℂ`. -/
@[expose] noncomputable def carsSecondSymbol {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) : ZMod N_FFT → ℂ :=
  ZMod.freqModulate (L_CP : ZMod N_FFT) x

/-- Function-level definitional formula for `Papers.arxiv_2208_14048.carsSecondSymbol`. -/
theorem carsSecondSymbol_def {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) :
    carsSecondSymbol L_CP x = ZMod.freqModulate (L_CP : ZMod N_FFT) x := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.carsSecondSymbol`. -/
@[simp, grind =]
theorem carsSecondSymbol_apply {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) (n : ZMod N_FFT) :
    carsSecondSymbol L_CP x n = ZMod.stdAddChar ((L_CP : ZMod N_FFT) * n) * x n := by
  rw [carsSecondSymbol_def, ZMod.freqModulate_apply, smul_eq_mul]

/-- Explicit complex exponential representation of `Papers.arxiv_2208_14048.carsSecondSymbol`:
`carsSecondSymbol L_CP x n = x n * exp (I * (2π L_CP / N_FFT) * n.val)`. -/
theorem carsSecondSymbol_eq_exp {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) (n : ZMod N_FFT) :
    carsSecondSymbol L_CP x n =
      x n * Complex.exp
        (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) * (n.val : ℂ)) := by
  rw [carsSecondSymbol_apply, mul_comm]
  congr 1
  have hcast : (L_CP : ZMod N_FFT) * n = (((L_CP * n.val : ℕ) : ℤ) : ZMod N_FFT) := by
    simp
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Literal 1-based indexed second CARS formula obtained by substituting `n.val + 1` for the
subcarrier index in `exp (I * (2π L_CP / N_FFT) * (n.val + 1))`. -/
@[expose] noncomputable def carsSecondSymbolOneBased {N_FFT : ℕ} (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) (n : ZMod N_FFT) : ℂ :=
  x n * Complex.exp
    (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) * ((n.val + 1 : ℕ) : ℂ))

/-- Function-level definitional formula for
`Papers.arxiv_2208_14048.carsSecondSymbolOneBased`. -/
theorem carsSecondSymbolOneBased_def {N_FFT : ℕ} (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) :
    carsSecondSymbolOneBased L_CP x = fun n ↦
      x n * Complex.exp
        (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) * ((n.val + 1 : ℕ) : ℂ)) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.carsSecondSymbolOneBased`. -/
@[simp, grind =]
theorem carsSecondSymbolOneBased_apply {N_FFT : ℕ} (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) (n : ZMod N_FFT) :
    carsSecondSymbolOneBased L_CP x n =
      x n * Complex.exp
        (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) * ((n.val + 1 : ℕ) : ℂ)) := rfl

/-- `Papers.arxiv_2208_14048.carsSecondSymbolOneBased` equals
`Papers.arxiv_2208_14048.carsSecondSymbol` multiplied by the constant global phase rotation
`exp (I * (2π L_CP / N_FFT))`. -/
theorem carsSecondSymbolOneBased_eq_mul {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) (n : ZMod N_FFT) :
    carsSecondSymbolOneBased L_CP x n =
      Complex.exp (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ))) *
        carsSecondSymbol L_CP x n := by
  rw [carsSecondSymbolOneBased_apply, carsSecondSymbol_eq_exp]
  have hexp :
      Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) * ((n.val + 1 : ℕ) : ℂ) =
        Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) * (n.val : ℂ) +
          Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

/-- For `0 < L_CP < N_FFT` and any subcarrier `n` with `x n ≠ 0`, the literal 1-based formula
`Papers.arxiv_2208_14048.carsSecondSymbolOneBased L_CP x n` differs from
`Papers.arxiv_2208_14048.carsSecondSymbol L_CP x n`. -/
theorem carsSecondSymbolOneBased_ne_carsSecondSymbol {N_FFT : ℕ} [NeZero N_FFT]
    {L_CP : ℕ} (hL₀ : 0 < L_CP) (hLN : L_CP < N_FFT)
    {x : ZMod N_FFT → ℂ} {n : ZMod N_FFT} (hx : x n ≠ 0) :
    carsSecondSymbolOneBased L_CP x n ≠ carsSecondSymbol L_CP x n := by
  intro heq
  rw [carsSecondSymbolOneBased_eq_mul] at heq
  have hcars : carsSecondSymbol L_CP x n ≠ 0 := by
    rw [carsSecondSymbol_eq_exp]
    exact mul_ne_zero hx (Complex.exp_ne_zero _)
  have hphase : Complex.exp (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ))) = 1 := by
    have hmul :
        Complex.exp (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ))) *
            carsSecondSymbol L_CP x n =
          1 * carsSecondSymbol L_CP x n := by
      simpa [one_mul] using heq
    exact mul_right_cancel₀ hcars hmul
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hphase
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : (L_CP : ℂ) / (N_FFT : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpiI
    calc
      (2 * Real.pi * Complex.I : ℂ) * ((L_CP : ℂ) / (N_FFT : ℂ))
          = Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ)) := by ring
      _ = k * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
  have hN0 : (N_FFT : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_FFT)
  have hmulC : (L_CP : ℂ) = (k : ℂ) * (N_FFT : ℂ) := (div_eq_iff hN0).mp hdiv
  have hmulZ : (L_CP : ℤ) = k * (N_FFT : ℤ) := by exact_mod_cast hmulC
  rcases le_or_gt k 0 with hk0 | hk1
  · have hle : k * (N_FFT : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (Nat.cast_nonneg N_FFT)
    omega
  · have hge : (N_FFT : ℤ) ≤ k * (N_FFT : ℤ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg N_FFT) hk1
    omega

/-- Time-domain IDFT left cyclic shift: taking the inverse DFT `𝓕⁻` of `carsSecondSymbol L_CP x`
yields `ZMod.cyclicTranslate (-(L_CP : ZMod N_FFT)) (𝓕⁻ x)`. -/
theorem invDFT_carsSecondSymbol {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) :
    𝓕⁻ (carsSecondSymbol L_CP x) =
      ZMod.cyclicTranslate (-(L_CP : ZMod N_FFT)) (𝓕⁻ x) := by
  apply ZMod.dft.injective
  ext k
  rw [ZMod.dft.apply_symm_apply, ZMod.dft_cyclicTranslate, ZMod.dft.apply_symm_apply,
    carsSecondSymbol_apply, smul_eq_mul, neg_mul, neg_neg]

/-- Pointwise time-domain IDFT left cyclic shift property of
`Papers.arxiv_2208_14048.carsSecondSymbol`:
`𝓕⁻ (carsSecondSymbol L_CP x) j = 𝓕⁻ x (j + L_CP)`. -/
theorem invDFT_carsSecondSymbol_apply {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) (j : ZMod N_FFT) :
    𝓕⁻ (carsSecondSymbol L_CP x) j = 𝓕⁻ x (j + (L_CP : ZMod N_FFT)) := by
  rw [invDFT_carsSecondSymbol, ZMod.cyclicTranslate_apply, sub_neg_eq_add]

/-- Taking the inverse DFT `𝓕⁻` of the literal 1-based indexed CARS formula
`Papers.arxiv_2208_14048.carsSecondSymbolOneBased L_CP x` multiplies the time-domain left cyclic
shift by the constant global phase factor `exp (I * (2π L_CP / N_FFT))`. -/
theorem invDFT_carsSecondSymbolOneBased {N_FFT : ℕ} [NeZero N_FFT] (L_CP : ℕ)
    (x : ZMod N_FFT → ℂ) :
    𝓕⁻ (carsSecondSymbolOneBased L_CP x) =
      Complex.exp (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ))) •
        ZMod.cyclicTranslate (-(L_CP : ZMod N_FFT)) (𝓕⁻ x) := by
  have hfun :
      carsSecondSymbolOneBased L_CP x =
        Complex.exp (Complex.I * (2 * Real.pi * (L_CP : ℂ) / (N_FFT : ℂ))) •
          carsSecondSymbol L_CP x := by
    ext n
    simpa [Pi.smul_apply, smul_eq_mul] using carsSecondSymbolOneBased_eq_mul L_CP x n
  rw [hfun, map_smul, invDFT_carsSecondSymbol]

end FrequencyDomainCARS

/-! ### Cyclic-Prefix Concatenation, Periodic Extension, and Timing-Advance Recovery -/

section TimingAdvanceRecovery

/-- Time-domain OFDM symbol of length `L_CP + N_FFT` formed by prepending a cyclic prefix of
length `L_CP` (the last `L_CP` samples of `s : ZMod N_FFT → ℂ`) before the `N_FFT` data
samples. -/
@[expose] def ofdmSymbolWithCP (N_FFT L_CP : ℕ) (s : ZMod N_FFT → ℂ)
    (t : Fin (L_CP + N_FFT)) : ℂ :=
  if t.val < L_CP then s ((N_FFT - L_CP + t.val : ℕ) : ZMod N_FFT)
  else s ((t.val - L_CP : ℕ) : ZMod N_FFT)

/-- Function-level definitional formula for `Papers.arxiv_2208_14048.ofdmSymbolWithCP`. -/
theorem ofdmSymbolWithCP_def (N_FFT L_CP : ℕ) (s : ZMod N_FFT → ℂ) :
    ofdmSymbolWithCP N_FFT L_CP s = fun t : Fin (L_CP + N_FFT) ↦
      if t.val < L_CP then s ((N_FFT - L_CP + t.val : ℕ) : ZMod N_FFT)
      else s ((t.val - L_CP : ℕ) : ZMod N_FFT) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.ofdmSymbolWithCP`. -/
@[simp, grind =]
theorem ofdmSymbolWithCP_apply (N_FFT L_CP : ℕ) (s : ZMod N_FFT → ℂ)
    (t : Fin (L_CP + N_FFT)) :
    ofdmSymbolWithCP N_FFT L_CP s t =
      if t.val < L_CP then s ((N_FFT - L_CP + t.val : ℕ) : ZMod N_FFT)
      else s ((t.val - L_CP : ℕ) : ZMod N_FFT) := rfl

/-- When `L_CP ≤ N_FFT`, prepending a cyclic prefix of length `L_CP` evaluates at every sample
`t : Fin (L_CP + N_FFT)` to `s ((t.val : ℤ) - (L_CP : ℤ))` in `ZMod N_FFT`. -/
theorem ofdmSymbolWithCP_eq_sub {N_FFT L_CP : ℕ} (hLN : L_CP ≤ N_FFT)
    (s : ZMod N_FFT → ℂ) (t : Fin (L_CP + N_FFT)) :
    ofdmSymbolWithCP N_FFT L_CP s t = s (((t.val : ℤ) - (L_CP : ℤ)) : ZMod N_FFT) := by
  rw [ofdmSymbolWithCP_apply]
  split_ifs with ht
  · congr 1
    apply eq_sub_of_add_eq
    have hnat : N_FFT - L_CP + t.val + L_CP = N_FFT + t.val := by omega
    have hmod :
        ((N_FFT - L_CP + t.val : ℕ) : ZMod N_FFT) + (L_CP : ZMod N_FFT) =
          (t.val : ZMod N_FFT) := by
      calc
        ((N_FFT - L_CP + t.val : ℕ) : ZMod N_FFT) + (L_CP : ZMod N_FFT)
            = ((N_FFT - L_CP + t.val + L_CP : ℕ) : ZMod N_FFT) := by rw [← Nat.cast_add]
        _ = ((N_FFT + t.val : ℕ) : ZMod N_FFT) := by rw [hnat]
        _ = (N_FFT : ZMod N_FFT) + (t.val : ZMod N_FFT) := by rw [Nat.cast_add]
        _ = (t.val : ZMod N_FFT) := by rw [ZMod.natCast_self, zero_add]
    simpa using hmod
  · congr 1
    apply eq_sub_of_add_eq
    have hnat : t.val - L_CP + L_CP = t.val := by omega
    have hmod :
        ((t.val - L_CP : ℕ) : ZMod N_FFT) + (L_CP : ZMod N_FFT) = (t.val : ZMod N_FFT) := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod N_FFT)) hnat
    simpa using hmod

/-- Concatenated time-domain buffer of length `2 * (L_CP + N_FFT)` consisting of two consecutive
CP-prepended OFDM symbols `s₁` (`CARS₁`) followed by `s₂` (`CARS₂`). -/
@[expose] def twoSymbolCARSBuffer (N_FFT L_CP : ℕ) (s₁ s₂ : ZMod N_FFT → ℂ)
    (t : Fin (2 * (L_CP + N_FFT))) : ℂ :=
  if h : t.val < L_CP + N_FFT then
    ofdmSymbolWithCP N_FFT L_CP s₁ ⟨t.val, h⟩
  else
    ofdmSymbolWithCP N_FFT L_CP s₂ ⟨t.val - (L_CP + N_FFT), by omega⟩

/-- Function-level definitional formula for `Papers.arxiv_2208_14048.twoSymbolCARSBuffer`. -/
theorem twoSymbolCARSBuffer_def (N_FFT L_CP : ℕ)
    (s₁ s₂ : ZMod N_FFT → ℂ) :
    twoSymbolCARSBuffer N_FFT L_CP s₁ s₂ = fun t : Fin (2 * (L_CP + N_FFT)) ↦
      if h : t.val < L_CP + N_FFT then
        ofdmSymbolWithCP N_FFT L_CP s₁ ⟨t.val, h⟩
      else
        ofdmSymbolWithCP N_FFT L_CP s₂ ⟨t.val - (L_CP + N_FFT), by omega⟩ := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.twoSymbolCARSBuffer`. -/
@[simp, grind =]
theorem twoSymbolCARSBuffer_apply (N_FFT L_CP : ℕ)
    (s₁ s₂ : ZMod N_FFT → ℂ) (t : Fin (2 * (L_CP + N_FFT))) :
    twoSymbolCARSBuffer N_FFT L_CP s₁ s₂ t =
      if h : t.val < L_CP + N_FFT then
        ofdmSymbolWithCP N_FFT L_CP s₁ ⟨t.val, h⟩
      else
        ofdmSymbolWithCP N_FFT L_CP s₂ ⟨t.val - (L_CP + N_FFT), by omega⟩ := rfl

/-- Seamless periodic-extension property of the two-symbol CARS buffer: when `L_CP ≤ N_FFT`,
`s₁ = 𝓕⁻ x`, and `s₂ = 𝓕⁻ (carsSecondSymbol L_CP x)`, every sample `t` in the concatenated
`2 * (L_CP + N_FFT)`-sample buffer equals `s₁ (((t.val : ℤ) - (L_CP : ℤ)) : ZMod N_FFT)`, so
the valid data of `CARS₁` forms the cyclic prefix of `CARS₂`. -/
theorem twoSymbolCARSBuffer_eq_periodic_extension
    {N_FFT L_CP : ℕ} [NeZero N_FFT] (hLN : L_CP ≤ N_FFT)
    {x s₁ s₂ : ZMod N_FFT → ℂ}
    (hs₁ : s₁ = 𝓕⁻ x) (hs₂ : s₂ = 𝓕⁻ (carsSecondSymbol L_CP x))
    (t : Fin (2 * (L_CP + N_FFT))) :
    twoSymbolCARSBuffer N_FFT L_CP s₁ s₂ t =
      s₁ (((t.val : ℤ) - (L_CP : ℤ)) : ZMod N_FFT) := by
  rw [twoSymbolCARSBuffer_apply]
  split_ifs with ht
  · exact ofdmSymbolWithCP_eq_sub hLN s₁ ⟨t.val, ht⟩
  · rw [ofdmSymbolWithCP_eq_sub hLN s₂ ⟨t.val - (L_CP + N_FFT), by omega⟩,
      hs₂, invDFT_carsSecondSymbol_apply, ← hs₁]
    congr 1
    apply eq_sub_of_add_eq
    have hnat : t.val - (L_CP + N_FFT) + L_CP + N_FFT = t.val := by omega
    have hmod :
        ((t.val - (L_CP + N_FFT) : ℕ) : ZMod N_FFT) + (L_CP : ZMod N_FFT) +
          (N_FFT : ZMod N_FFT) = (t.val : ZMod N_FFT) := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod N_FFT)) hnat
    rw [ZMod.natCast_self, add_zero] at hmod
    have hsub :
        ((((t.val - (L_CP + N_FFT) : ℕ) : ℤ) - (L_CP : ℤ)) : ZMod N_FFT) +
          (L_CP : ZMod N_FFT) + (L_CP : ZMod N_FFT) = (t.val : ZMod N_FFT) := by
      push_cast
      simpa [sub_add_cancel] using hmod
    simpa [sub_add_cancel] using hsub

/-- Received `N_FFT`-sample FFT window starting at buffer index `k₀` (`k₀ + N_FFT ≤
2 * (L_CP + N_FFT)`) within the two-symbol CARS time-domain buffer. -/
@[expose] def twoSymbolCARSWindow (N_FFT L_CP : ℕ) [NeZero N_FFT]
    (s₁ s₂ : ZMod N_FFT → ℂ) (k₀ : ℕ) (hk₀ : k₀ + N_FFT ≤ 2 * (L_CP + N_FFT))
    (j : ZMod N_FFT) : ℂ :=
  twoSymbolCARSBuffer N_FFT L_CP s₁ s₂
    ⟨k₀ + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ZMod.val_lt j) k₀) hk₀⟩

/-- Function-level definitional formula for `Papers.arxiv_2208_14048.twoSymbolCARSWindow`. -/
theorem twoSymbolCARSWindow_def (N_FFT L_CP : ℕ) [NeZero N_FFT]
    (s₁ s₂ : ZMod N_FFT → ℂ) (k₀ : ℕ) (hk₀ : k₀ + N_FFT ≤ 2 * (L_CP + N_FFT)) :
    twoSymbolCARSWindow N_FFT L_CP s₁ s₂ k₀ hk₀ = fun j : ZMod N_FFT ↦
      twoSymbolCARSBuffer N_FFT L_CP s₁ s₂
        ⟨k₀ + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ZMod.val_lt j) k₀) hk₀⟩ :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.twoSymbolCARSWindow`. -/
@[simp, grind =]
theorem twoSymbolCARSWindow_apply (N_FFT L_CP : ℕ) [NeZero N_FFT]
    (s₁ s₂ : ZMod N_FFT → ℂ) (k₀ : ℕ) (hk₀ : k₀ + N_FFT ≤ 2 * (L_CP + N_FFT))
    (j : ZMod N_FFT) :
    twoSymbolCARSWindow N_FFT L_CP s₁ s₂ k₀ hk₀ j =
      twoSymbolCARSBuffer N_FFT L_CP s₁ s₂
        ⟨k₀ + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ZMod.val_lt j) k₀) hk₀⟩ :=
  rfl

/-- For any FFT window start index `k₀` with `k₀ + N_FFT ≤ 2 * (L_CP + N_FFT)` (covering every
uplink timing advance `τ ≤ L_CP + N_FFT` into `CARS₁` before `CARS₂`), the received `N_FFT`-sample
window equals `ZMod.cyclicTranslate (-(((k₀ : ℤ) - (L_CP : ℤ)) : ZMod N_FFT)) s₁`. -/
theorem twoSymbolCARSWindow_eq_cyclicTranslate
    {N_FFT L_CP : ℕ} [NeZero N_FFT] (hLN : L_CP ≤ N_FFT)
    {x s₁ s₂ : ZMod N_FFT → ℂ}
    (hs₁ : s₁ = 𝓕⁻ x) (hs₂ : s₂ = 𝓕⁻ (carsSecondSymbol L_CP x))
    (k₀ : ℕ) (hk₀ : k₀ + N_FFT ≤ 2 * (L_CP + N_FFT)) :
    twoSymbolCARSWindow N_FFT L_CP s₁ s₂ k₀ hk₀ =
      ZMod.cyclicTranslate (-(((k₀ : ℤ) - (L_CP : ℤ)) : ZMod N_FFT)) s₁ := by
  ext j
  rw [twoSymbolCARSWindow_apply, ZMod.cyclicTranslate_apply,
    twoSymbolCARSBuffer_eq_periodic_extension hLN hs₁ hs₂]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val j]
  ring

/-- Exact frequency-domain recovery from any `N_FFT`-sample FFT window starting at buffer index
`k₀` (`k₀ + N_FFT ≤ 2 * (L_CP + N_FFT)`): multiplying `𝓕 r k` by the linear phase compensation
`ZMod.stdAddChar (-((((k₀ : ℤ) - (L_CP : ℤ)) : ZMod N_FFT) * k))` recovers `x k` on every
subcarrier `k : ZMod N_FFT`. -/
theorem dft_twoSymbolCARSWindow_recover
    {N_FFT L_CP : ℕ} [NeZero N_FFT] (hLN : L_CP ≤ N_FFT)
    {x s₁ s₂ : ZMod N_FFT → ℂ}
    (hs₁ : s₁ = 𝓕⁻ x) (hs₂ : s₂ = 𝓕⁻ (carsSecondSymbol L_CP x))
    (k₀ : ℕ) (hk₀ : k₀ + N_FFT ≤ 2 * (L_CP + N_FFT)) (k : ZMod N_FFT) :
    ZMod.stdAddChar (-((((k₀ : ℤ) - (L_CP : ℤ)) : ZMod N_FFT) * k)) *
        𝓕 (twoSymbolCARSWindow N_FFT L_CP s₁ s₂ k₀ hk₀) k =
      x k := by
  rw [twoSymbolCARSWindow_eq_cyclicTranslate hLN hs₁ hs₂ k₀ hk₀,
    ZMod.dft_cyclicTranslate, hs₁, ZMod.dft.apply_symm_apply, smul_eq_mul,
    ← mul_assoc, ← AddChar.map_add_eq_mul]
  have hzero :
      -((((k₀ : ℤ) - (L_CP : ℤ)) : ZMod N_FFT) * k) +
        -(-(((k₀ : ℤ) - (L_CP : ℤ)) : ZMod N_FFT) * k) = 0 := by
    ring
  rw [hzero, AddChar.map_zero_eq_one, one_mul]

/-- Timing-advance parameterization of FFT window recovery: when the receiver window starts `τ`
samples before `CARS₂`'s OFDM symbol (`k₀ = 2 * L_CP + N_FFT - τ` with `τ ≤ L_CP + N_FFT`),
multiplying `𝓕 r k` by `ZMod.stdAddChar (-((((L_CP : ℤ) - (τ : ℤ)) : ZMod N_FFT) * k))`
recovers `x k` on every subcarrier `k : ZMod N_FFT`. -/
theorem dft_twoSymbolCARSWindow_timingAdvance_recover
    {N_FFT L_CP : ℕ} [NeZero N_FFT] (hLN : L_CP ≤ N_FFT)
    {x s₁ s₂ : ZMod N_FFT → ℂ}
    (hs₁ : s₁ = 𝓕⁻ x) (hs₂ : s₂ = 𝓕⁻ (carsSecondSymbol L_CP x))
    (τ : ℕ) (hτ : τ ≤ L_CP + N_FFT) (k : ZMod N_FFT) :
    ZMod.stdAddChar (-((((L_CP : ℤ) - (τ : ℤ)) : ZMod N_FFT) * k)) *
        𝓕 (twoSymbolCARSWindow N_FFT L_CP s₁ s₂ (2 * L_CP + N_FFT - τ) (by omega)) k =
      x k := by
  have hidx :
      (((2 * L_CP + N_FFT - τ : ℕ) : ℤ) - (L_CP : ℤ) : ZMod N_FFT) =
        (((L_CP : ℤ) - (τ : ℤ)) : ZMod N_FFT) := by
    have hnat : 2 * L_CP + N_FFT - τ + τ = L_CP + N_FFT + L_CP := by omega
    have hmod :
        ((2 * L_CP + N_FFT - τ : ℕ) : ZMod N_FFT) + (τ : ZMod N_FFT) =
          (L_CP : ZMod N_FFT) + (N_FFT : ZMod N_FFT) + (L_CP : ZMod N_FFT) := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod N_FFT)) hnat
    rw [ZMod.natCast_self, add_zero] at hmod
    push_cast
    calc
      ((2 * L_CP + N_FFT - τ : ℕ) : ZMod N_FFT) - (L_CP : ZMod N_FFT)
          = ((2 * L_CP + N_FFT - τ : ℕ) : ZMod N_FFT) + (τ : ZMod N_FFT) -
              (τ : ZMod N_FFT) - (L_CP : ZMod N_FFT) := by ring
      _ = (L_CP : ZMod N_FFT) + (L_CP : ZMod N_FFT) - (τ : ZMod N_FFT) -
            (L_CP : ZMod N_FFT) := by rw [hmod]
      _ = (L_CP : ZMod N_FFT) - (τ : ZMod N_FFT) := by ring
  rw [← hidx]
  exact dft_twoSymbolCARSWindow_recover hLN hs₁ hs₂ (2 * L_CP + N_FFT - τ) (by omega) k

/-- Concrete 8-subcarrier frequency-domain pilot vector `k ↦ (k.val + 1 : ℂ)` for the 5G NR
Option 7-2 witness. -/
@[expose] def option72WitnessSignal : ZMod 8 → ℂ :=
  fun k ↦ ((k.val + 1 : ℕ) : ℂ)

/-- Function-level definitional formula for `Papers.arxiv_2208_14048.option72WitnessSignal`. -/
theorem option72WitnessSignal_def :
    option72WitnessSignal = fun k : ZMod 8 ↦ ((k.val + 1 : ℕ) : ℂ) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2208_14048.option72WitnessSignal`. -/
@[simp, grind =]
theorem option72WitnessSignal_apply (k : ZMod 8) :
    option72WitnessSignal k = ((k.val + 1 : ℕ) : ℂ) := rfl

/-- Every subcarrier of `Papers.arxiv_2208_14048.option72WitnessSignal` is non-zero. -/
theorem option72WitnessSignal_ne_zero (k : ZMod 8) : option72WitnessSignal k ≠ 0 := by
  rw [option72WitnessSignal_apply]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val)

/-- On the concrete 5G NR Option 7-2 witness (`N_FFT = 8`, `L_CP = 2`), the literal 1-based
indexed CARS formula differs from `Papers.arxiv_2208_14048.carsSecondSymbol` at
subcarrier `1`. -/
theorem option72_witness_oneBased_ne :
    carsSecondSymbolOneBased 2 option72WitnessSignal 1 ≠
      carsSecondSymbol 2 option72WitnessSignal 1 :=
  carsSecondSymbolOneBased_ne_carsSecondSymbol (by decide) (by decide)
    (option72WitnessSignal_ne_zero 1)

/-- Concrete 5G NR Option 7-2 witness (`N_FFT = 8`, `L_CP = 2`, `k₀ = 1`) verifying exact
frequency-domain recovery via phase rotation compensation. -/
theorem option72_witness_recover (k : ZMod 8) :
    ZMod.stdAddChar (-((((1 : ℤ) - (2 : ℤ)) : ZMod 8) * k)) *
        𝓕 (twoSymbolCARSWindow 8 2 (𝓕⁻ option72WitnessSignal)
          (𝓕⁻ (carsSecondSymbol 2 option72WitnessSignal)) 1 (by decide)) k =
      option72WitnessSignal k :=
  dft_twoSymbolCARSWindow_recover (by decide) rfl rfl 1 (by decide) k

/-- Concrete 5G NR Option 7-2 witness (`N_FFT = 8`, `L_CP = 2`, `k₀ = 11`, i.e., 1-sample timing
advance before `CARS₂`'s OFDM symbol) verifying exact frequency-domain recovery across the
inter-symbol boundary. -/
theorem option72_witness_timingAdvance_one_recover (k : ZMod 8) :
    ZMod.stdAddChar (-((((11 : ℤ) - (2 : ℤ)) : ZMod 8) * k)) *
        𝓕 (twoSymbolCARSWindow 8 2 (𝓕⁻ option72WitnessSignal)
          (𝓕⁻ (carsSecondSymbol 2 option72WitnessSignal)) 11 (by decide)) k =
      option72WitnessSignal k :=
  dft_twoSymbolCARSWindow_recover (by decide) rfl rfl 11 (by decide) k

end TimingAdvanceRecovery

end Papers.arxiv_2208_14048

end
