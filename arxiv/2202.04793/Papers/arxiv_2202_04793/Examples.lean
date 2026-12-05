module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04793.AmbiguityZone
public import Papers.arxiv_2202_04793.CubicQuadratic
public import Papers.arxiv_2202_04793.SpectralConstructions
public import Papers.arxiv_2202_04793.SpectralBounds
public import Papers.arxiv_2202_04793.UnimodularBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Numerical Examples and Source Discrepancy Counterexamples

This module formalizes Section VII-A and Section VII-B (Examples 1–5) of `arXiv:2202.04793v1`,
together with explicit Lean counterexamples accompanying `README.md#formalization-notes` for
the proof statements in Construction 2 and Construction 4, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04793.example1Family`,
  `Papers.arxiv_2202_04793.isZeroAutoAmbiguityZone_example1_u`,
  `Papers.arxiv_2202_04793.isZeroAmbiguityZone_example1`, and
  `Papers.arxiv_2202_04793.example1_achieves_zaz_bound`: Example 1 (`N = 32, M = 2, a = 2`),
  its ZAAZ `(-8, 8) × (-4, 4)`, ZAZ `(-4, 4) × (-4, 4)`, Figure 4 peaks, and ZAZ optimality.
* `Papers.arxiv_2202_04793.example2SeqU`, `Papers.arxiv_2202_04793.example2SeqV`,
  `Papers.arxiv_2202_04793.example2Pair`,
  `Papers.arxiv_2202_04793.norm_periodicAutoAmbiguity_example2_u`,
  `Papers.arxiv_2202_04793.example2_u_achieves_corollary1_bound`, and
  `Papers.arxiv_2202_04793.isLowAmbiguityZone_example2`: Example 2 (`p = 31`) auto-ambiguity
  distribution, Corollary 1 optimality, and two-sequence LAZ `(-31, 31) × (-15, 15)`.
* `Papers.arxiv_2202_04793.example3DiffSet`,
  `Papers.arxiv_2202_04793.isDifferenceSet_example3DiffSet`,
  `Papers.arxiv_2202_04793.example3TimeSeq`,
  `Papers.arxiv_2202_04793.norm_periodicAutoAmbiguity_example3`, and
  `Papers.arxiv_2202_04793.example3_achieves_theorem3_bound`: Example 3 (`(13, 4, 1)` cyclic
  difference set `{4, 5, 8, 10}`), its three-valued auto-ambiguity magnitudes, and Theorem 3
  optimality.
* `Papers.arxiv_2202_04793.example4BaseFamily`,
  `Papers.arxiv_2202_04793.example4FreqFamily`,
  `Papers.arxiv_2202_04793.example4TimeFamily`,
  `Papers.arxiv_2202_04793.isZeroAmbiguityZone_example4TimeFamily`, and
  `Papers.arxiv_2202_04793.example4TimeFamily_achieves_theorem2_zaz_bound`: Example 4
  (`N = 8, M = 2, k = 2`), explicit time-domain forms, Figure 8 ZAZ `(-2, 2) × (-2, 2)`, ZAAZ
  `(-4, 4) × (-2, 2)`, and Theorem 2 ZAZ optimality.
* `Papers.arxiv_2202_04793.example5Signs`, `Papers.arxiv_2202_04793.example5BinarySeq`,
  `Papers.arxiv_2202_04793.example5Family`,
  `Papers.arxiv_2202_04793.isAperiodicLowAmbiguityZone_example5Family_seven_halves`,
  `Papers.arxiv_2202_04793.isAperiodicLowAmbiguityZone_example5Family`, and
  `Papers.arxiv_2202_04793.three_lt_norm_aperiodicAutoAmbiguity_example5_peak`: Example 5
  (length-128 binary sequence), verified aperiodic LAZ on `(-4, 4) × (-4, 4)` with threshold
  `7 / 2` (and `4`), and strict lower bound `3 < ‖AF~(1, -2)‖` matching Figure 9 (`3.37458`).
* `Papers.arxiv_2202_04793.walsh2BaseFamily`,
  `Papers.arxiv_2202_04793.isOrthogonalUnimodularFamily_walsh2BaseFamily`,
  `Papers.arxiv_2202_04793.erratum_construction2_div_counterexample`,
  `Papers.arxiv_2202_04793.erratum_construction2_nondiv_counterexample`,
  `Papers.arxiv_2202_04793.erratum_construction2_nondiv_r_gt_one_counterexample`,
  `Papers.arxiv_2202_04793.erratum_construction4_square_counterexample`, and
  `Papers.arxiv_2202_04793.erratum_construction4_zero_doppler_counterexample`: compiling
  counterexamples for Construction 2's proof and Construction 4's proof.

## Source correspondence

* Section VII-A, Example 1 (, Eq. (72)) and Fig. 4 (, `ZC.eps.png`):
  `example1Family`, `example1SeqU`, `example1SeqV`, `isZeroAutoAmbiguityZone_example1_u`,
  `isZeroAutoAmbiguityZone_example1_v`, `isZeroAmbiguityZone_example1`, `rectZoneArea_example1`,
  `example1_achieves_zaz_bound`, `norm_periodicAutoAmbiguity_example1_peaks`,
  `norm_periodicCrossAmbiguity_example1_peak_4_0`.
* Section VII-A, Example 2 (, Eqs. (73)–(74)) and Figs. 5–6 (,
  , `cubic31.eps.png`, `cubic2.eps.png`): `example2SeqU`, `example2SeqV`,
  `example2Pair`, `norm_periodicAutoAmbiguity_example2_u`, `norm_periodicAutoAmbiguity_example2_v`,
  `example2_u_achieves_corollary1_bound`, `isLowAmbiguityZone_example2`,
  `norm_periodicCrossAmbiguity_example2_peak_0_15`.
* Section VII-A, Example 3 (, Eqs. (75)–(76)) and Fig. 7 (,
  `SCS13.eps.png`): `example3DiffSet`, `isDifferenceSet_example3DiffSet`, `example3FreqSeq`,
  `example3TimeSeq`, `example3FreqSeq_apply_eq`, `isSpectrallyConstrainedSeq_example3`,
  `norm_periodicAutoAmbiguity_example3`, `autoAmbiguityMax_example3`,
  `example3_achieves_theorem3_bound`.
* Section VII-A, Example 4 (, Eqs. (77)–(78)) and Fig. 8 (,
  `SCSZAZ.eps.png`): `example4BaseFamily`, `example4FreqFamily`, `example4TimeFamily`,
  `example4FreqFamily_apply_eq`, `isZeroAmbiguityZone_example4TimeFamily`,
  `isZeroAutoAmbiguityZone_example4TimeFamily`, `rectZoneArea_example4`,
  `example4TimeFamily_achieves_theorem2_zaz_bound`.
* Section VII-B, Example 5 (, Eq. (79)) and Fig. 9 (, `apLAZ128.eps.png`):
  `example5Signs`, `length_example5Signs`, `example5BinarySeq`, `example5Family`,
  `isAperiodicLowAmbiguityZone_example5Family_seven_halves`,
  `isAperiodicLowAmbiguityZone_example5Family`,
  `three_lt_norm_aperiodicAutoAmbiguity_example5_peak`.
* `README.md#formalization-notes`: `erratum_construction2_div_counterexample`,
  `erratum_construction2_nondiv_counterexample`,
  `erratum_construction2_nondiv_r_gt_one_counterexample`,
  `erratum_construction4_square_counterexample`,
  `erratum_construction4_zero_doppler_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`. This module commits compiling counterexamples for the
proof statements in Construction 2 (`JSAC1570751880_final.tex:781-786`) and Construction 4
(`JSAC1570751880_final.tex:857-873`, Eq. (71)).
-/

@[expose] public section

namespace Papers.arxiv_2202_04793

open Complex BigOperators

/-! ### 1. Section VII-A, Example 1: Quadratic Phase ZAZ Family (N = 32, M = 2, a = 2) -/

/-- Quadratic phase sequence family `example1Family` with $N = 32$, $M = 2$, and $a = 2$:
$u(t) = \omega_{32}^{2 t^2}$ and $v(t) = \omega_{32}^{2 t^2 + 16 t}$. -/
noncomputable def example1Family : Fin 2 → ZMod 32 → ℂ :=
  quadraticPhaseZazFamily 32 2 2

/-- Unfolding lemma for `example1Family`. -/
theorem example1Family_def : example1Family = quadraticPhaseZazFamily 32 2 2 := rfl

/-- First quadratic phase sequence $u(t) = \omega_{32}^{2 t^2}$ in `example1Family`. -/
noncomputable def example1SeqU (t : ZMod 32) : ℂ :=
  quadraticPhaseSeq (N := 32) 2 0 t

/-- Unfolding lemma for `example1SeqU`. -/
theorem example1SeqU_def (t : ZMod 32) :
    example1SeqU t = quadraticPhaseSeq (N := 32) 2 0 t := rfl

/-- Second quadratic phase sequence $v(t) = \omega_{32}^{2 t^2 + 16 t}$ in `example1Family`. -/
noncomputable def example1SeqV (t : ZMod 32) : ℂ :=
  quadraticPhaseSeq (N := 32) 2 16 t

/-- Unfolding lemma for `example1SeqV`. -/
theorem example1SeqV_def (t : ZMod 32) :
    example1SeqV t = quadraticPhaseSeq (N := 32) 2 16 t := rfl

/-- Identification of member `0` of `example1Family` with `example1SeqU`. -/
@[simp]
theorem example1Family_zero : example1Family 0 = example1SeqU := by
  ext t
  simp [example1Family_def, example1SeqU_def]

/-- Identification of member `1` of `example1Family` with `example1SeqV`. -/
@[simp]
theorem example1Family_one : example1Family 1 = example1SeqV := by
  ext t
  simp [example1Family_def, example1SeqV_def]

/-- The quadratic phase family `example1Family` is unimodular. -/
theorem isUnimodularFamily_example1 : IsUnimodularFamily example1Family :=
  isUnimodularFamily_quadraticPhaseZazFamily 32 2 2

/-- Both sequences in `example1Family` are pairwise distinct. -/
theorem injective_example1 : Function.Injective example1Family :=
  injective_quadraticPhaseZazFamily (by decide) (by decide)

/-- Zero auto-ambiguity zone `(-8, 8) × (-4, 4)` of `example1SeqU`. -/
theorem isZeroAutoAmbiguityZone_example1_u :
    IsZeroAutoAmbiguityZone example1SeqU (rectZone 8 4) := by
  have hu : example1SeqU = quadraticPhaseSeq (N := 32) 2 0 := funext example1SeqU_def
  rw [hu]
  exact isZeroAutoAmbiguityZone_quadraticPhaseSeq (N := 32) 2 0

/-- Zero auto-ambiguity zone `(-8, 8) × (-4, 4)` of `example1SeqV`. -/
theorem isZeroAutoAmbiguityZone_example1_v :
    IsZeroAutoAmbiguityZone example1SeqV (rectZone 8 4) := by
  have hv : example1SeqV = quadraticPhaseSeq (N := 32) 2 16 := funext example1SeqV_def
  rw [hv]
  exact isZeroAutoAmbiguityZone_quadraticPhaseSeq (N := 32) 2 16

/-- Zero ambiguity zone `(-4, 4) × (-4, 4)` of `example1Family`. -/
theorem isZeroAmbiguityZone_example1 :
    IsZeroAmbiguityZone example1Family (rectZone 4 4) := by
  simpa [example1Family_def] using
    (isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd (N := 32) (M := 2) (a := 2) (by decide))

/-- Area `64 = 4 * 32 / 2` of the zero ambiguity zone `(-4, 4) × (-4, 4)`. -/
theorem rectZoneArea_example1 : rectZoneArea 4 4 = 64 ∧ rectZoneArea 4 4 = 4 * 32 / 2 := by
  simp [rectZoneArea_def]

/-- `example1Family` achieves the multi-sequence unimodular ZAZ bound $M Z_x Z_y \le 32$ and area
bound `4 * 32 / 2`. -/
theorem example1_achieves_zaz_bound :
    IsZeroAmbiguityZone example1Family (rectZone 4 4) ∧
      2 * 4 * 4 = 32 ∧
      (rectZoneArea 4 4 : ℝ) = 4 * (32 : ℝ) / (2 : ℝ) ∧
      (∀ Zx' Zy' : ℕ, 1 ≤ Zx' → 1 ≤ Zy' → Zy' ≤ 32 →
        IsZeroAmbiguityZone example1Family (rectZone Zx' Zy') →
          2 * Zx' * Zy' ≤ 32 ∧ (rectZoneArea Zx' Zy' : ℝ) ≤ 4 * (32 : ℝ) / (2 : ℝ)) := by
  simpa [example1Family_def] using
    (quadraticPhaseZazFamily_achieves_zaz_bound (N := 32) (M := 2) (a := 2) (by decide))

/-- Auto-ambiguity boundary peaks at `(8, 0)` and `(1, 4)` for `example1SeqU`. -/
theorem norm_periodicAutoAmbiguity_example1_peaks :
    ‖periodicAutoAmbiguity example1SeqU (8 : ZMod 32) 0‖ = 32 ∧
      ‖periodicAutoAmbiguity example1SeqU (1 : ZMod 32) (4 : ZMod 32)‖ = 32 := by
  have hu : example1SeqU = quadraticPhaseSeq (N := 32) 2 0 := funext example1SeqU_def
  refine ⟨?_, ?_⟩
  · rw [hu, norm_periodicAutoAmbiguity_quadraticPhaseSeq]
    exact ite_eq_left (by decide)
  · rw [hu, norm_periodicAutoAmbiguity_quadraticPhaseSeq]
    exact ite_eq_left (by decide)

/-- Cross-ambiguity boundary peak at `(4, 0)` between `example1SeqU` and `example1SeqV`. -/
theorem norm_periodicCrossAmbiguity_example1_peak_4_0 :
    ‖periodicCrossAmbiguity example1SeqU example1SeqV (4 : ZMod 32) 0‖ = 32 := by
  have hu : example1SeqU = quadraticPhaseSeq (N := 32) 2 0 := funext example1SeqU_def
  have hv : example1SeqV = quadraticPhaseSeq (N := 32) 2 16 := funext example1SeqV_def
  rw [hu, hv, norm_periodicCrossAmbiguity_quadraticPhaseSeq]
  exact ite_eq_left (by decide)

/-! ### 2. Cubic Sequences over ZMod 31 -/

/-- Cubic sequence $u(t) = \omega_{31}^{t^3}$ over $\mathrm{ZMod}\, 31$. -/
noncomputable def example2SeqU (t : ZMod 31) : ℂ :=
  genericCubicSeq (N := 31) 1 0 0 t

/-- Unfolding lemma for `example2SeqU`. -/
theorem example2SeqU_def (t : ZMod 31) :
    example2SeqU t = genericCubicSeq (N := 31) 1 0 0 t := rfl

/-- Cubic sequence $v(t) = \omega_{31}^{t^3 + 15 t}$ over $\mathrm{ZMod}\, 31$. -/
noncomputable def example2SeqV (t : ZMod 31) : ℂ :=
  genericCubicSeq (N := 31) 1 0 15 t

/-- Unfolding lemma for `example2SeqV`. -/
theorem example2SeqV_def (t : ZMod 31) :
    example2SeqV t = genericCubicSeq (N := 31) 1 0 15 t := rfl

/-- The two-sequence cubic family `{example2SeqU, example2SeqV}` over $\mathrm{ZMod}\, 31$. -/
noncomputable def example2Pair : Fin 2 → ZMod 31 → ℂ :=
  ![example2SeqU, example2SeqV]

/-- Unfolding lemma for `example2Pair`. -/
theorem example2Pair_def : example2Pair = ![example2SeqU, example2SeqV] := rfl

/-- The two-sequence cubic family `example2Pair` is unimodular. -/
theorem isUnimodularFamily_example2Pair : IsUnimodularFamily example2Pair := by
  intro j
  fin_cases j
  · exact isUnimodularSeq_genericCubicSeq (N := 31) 1 0 0
  · exact isUnimodularSeq_genericCubicSeq (N := 31) 1 0 15

/-- The sequences `example2SeqU` and `example2SeqV` are distinct. -/
theorem injective_example2Pair : Function.Injective example2Pair := by
  intro j k hjk
  fin_cases j <;> fin_cases k
  · rfl
  · exfalso
    have h1 : example2Pair 0 1 = example2Pair 1 1 := congrFun hjk 1
    simp only [example2Pair_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      example2SeqU_def, example2SeqV_def, genericCubicSeq_apply] at h1
    have harg := ZMod.injective_stdAddChar h1
    simp only [one_pow, mul_one, add_zero] at harg
    exact absurd harg (by decide)
  · exfalso
    have h1 : example2Pair 1 1 = example2Pair 0 1 := congrFun hjk 1
    simp only [example2Pair_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      example2SeqU_def, example2SeqV_def, genericCubicSeq_apply] at h1
    have harg := ZMod.injective_stdAddChar h1
    simp only [one_pow, mul_one, add_zero] at harg
    exact absurd harg (by decide)
  · rfl

/-- Three-valued auto-ambiguity distribution of `example2SeqU`. -/
theorem norm_periodicAutoAmbiguity_example2_u (τ ν : ZMod 31) :
    ‖periodicAutoAmbiguity example2SeqU τ ν‖ =
      if τ = 0 ∧ ν = 0 then 31
      else if τ = 0 ∧ ν ≠ 0 then 0
      else Real.sqrt 31 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hu : example2SeqU = genericCubicSeq (N := 31) 1 0 0 := funext example2SeqU_def
  rw [hu]
  exact norm_periodicAutoAmbiguity_genericCubicSeq (p := 31) (by decide)
    (a := (1 : ZMod 31)) one_ne_zero 0 0 τ ν

/-- Three-valued auto-ambiguity distribution of `example2SeqV`. -/
theorem norm_periodicAutoAmbiguity_example2_v (τ ν : ZMod 31) :
    ‖periodicAutoAmbiguity example2SeqV τ ν‖ =
      if τ = 0 ∧ ν = 0 then 31
      else if τ = 0 ∧ ν ≠ 0 then 0
      else Real.sqrt 31 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hv : example2SeqV = genericCubicSeq (N := 31) 1 0 15 := funext example2SeqV_def
  rw [hv]
  exact norm_periodicAutoAmbiguity_genericCubicSeq (p := 31) (by decide)
    (a := (1 : ZMod 31)) one_ne_zero 0 15 τ ν

/-- Single-sequence global ambiguity optimality of `example2SeqU` ($\theta_{\max} = \sqrt{31}$).
-/
theorem example2_u_achieves_corollary1_bound :
    globalAmbiguityMax (fun _ : Fin 1 ↦ example2SeqU) = Real.sqrt 31 ∧
      (∀ θ : ℝ, IsLowAmbiguityZone (fun _ : Fin 1 ↦ example2SeqU) (rectZone 31 31) θ →
        Real.sqrt 31 ≤ θ) := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have h := genericCubicSeq_achieves_corollary1_bound (p := 31) (by decide)
    (a := (1 : ZMod 31)) one_ne_zero 0 0
  have heq : (fun _ : Fin 1 ↦ example2SeqU) =
      fun _ : Fin 1 ↦ genericCubicSeq (N := 31) 1 0 0 := by
    funext _; exact funext example2SeqU_def
  rw [heq]
  exact ⟨by simpa using h.2.1, fun θ hLAZ ↦ by simpa using h.2.2 θ hLAZ⟩

/-- The two-sequence family `example2Pair` forms a `(31, 2, √31, (-31, 31) × (-15, 15))`
periodic LAZ set. -/
theorem isLowAmbiguityZone_example2 :
    IsLowAmbiguityZone example2Pair (rectZone 31 15) (Real.sqrt 31) := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have h := isLowAmbiguityZone_cubicPair (p := 31) (by decide) (c := 15) (by decide)
  have hmin : min 15 (31 - 15) = 15 := by decide
  rw [hmin] at h
  have heq :
      (![genericCubicSeq (N := 31) 1 0 0,
          genericCubicSeq (N := 31) 1 0 ((15 : ℕ) : ZMod 31)] :
        Fin 2 → ZMod 31 → ℂ) = example2Pair := by
    funext j t
    fin_cases j <;> simp [example2Pair_def, example2SeqU_def, example2SeqV_def]
  rwa [heq] at h

/-- Cross-ambiguity peak at the Doppler boundary `(0, 15)` between `example2SeqU` and
`example2SeqV`. -/
theorem norm_periodicCrossAmbiguity_example2_peak_0_15 :
    ‖periodicCrossAmbiguity example2SeqU example2SeqV 0 (15 : ZMod 31)‖ = 31 := by
  have h := norm_periodicCrossAmbiguity_genericCubicSeq_eq_prime (p := 31)
    (a₁ := 1) (b₁ := 0) (c₁ := 0) (a₂ := 1) (b₂ := 0) (c₂ := 15) (τ := 0) (ν := 15)
    rfl (by simp [cubicCrossShiftX_def]) (by simp [cubicCrossShiftY_def])
  have heqU : example2SeqU = genericCubicSeq (N := 31) 1 0 0 := funext example2SeqU_def
  have heqV : example2SeqV = genericCubicSeq (N := 31) 1 0 15 := funext example2SeqV_def
  rw [heqU, heqV]
  exact h

/-! ### 3. Section VII-A, Example 3: (13, 4, 1) Difference Set SCS -/

/-- Cyclic difference set $\mathcal{D} = \{4, 5, 8, 10\} \subseteq \mathrm{ZMod}\, 13$ with
parameters $(13, 4, 1)$. -/
def example3DiffSet : Finset (ZMod 13) :=
  {4, 5, 8, 10}

/-- Unfolding lemma for `example3DiffSet`. -/
theorem example3DiffSet_def : example3DiffSet = ({4, 5, 8, 10} : Finset (ZMod 13)) := rfl

/-- Verification that `example3DiffSet` is a `(13, 4, 1)` cyclic difference set in `ZMod 13`. -/
theorem isDifferenceSet_example3DiffSet : example3DiffSet.IsDifferenceSet 13 4 1 := by
  rw [isDifferenceSet_zmod_iff]
  exact ⟨by decide, by decide⟩

/-- Frequency-domain difference-set sequence `C(f)` over $\mathrm{ZMod}\, 13$. -/
noncomputable def example3FreqSeq : ZMod 13 → ℂ :=
  diffSetFreqSeq example3DiffSet 4

/-- Unfolding lemma for `example3FreqSeq`. -/
theorem example3FreqSeq_def : example3FreqSeq = diffSetFreqSeq example3DiffSet 4 := rfl

/-- Time-domain dual sequence `c = IDFT(C)` over $\mathrm{ZMod}\, 13$. -/
noncomputable def example3TimeSeq : ZMod 13 → ℂ :=
  diffSetTimeSeq example3DiffSet 4

/-- Unfolding lemma for `example3TimeSeq`. -/
theorem example3TimeSeq_def : example3TimeSeq = diffSetTimeSeq example3DiffSet 4 := rfl

/-- Pointwise verification that `example3FreqSeq` matches the 13-entry vector
`[0, 0, 0, 0, √(13/4), -√(13/4), 0, 0, √(13/4), 0, √(13/4), 0, 0]`. -/
theorem example3FreqSeq_apply_eq (f : ZMod 13) :
    example3FreqSeq f =
      if f = 4 ∨ f = 8 ∨ f = 10 then (Real.sqrt ((13 : ℝ) / 4) : ℂ)
      else if f = 5 then -(Real.sqrt ((13 : ℝ) / 4) : ℂ)
      else 0 := by
  have hp4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  have hp8 : (-1 : ℂ) ^ 8 = 1 := by norm_num
  have hp10 : (-1 : ℂ) ^ 10 = 1 := by norm_num
  have hp5 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  rw [example3FreqSeq_def, diffSetFreqSeq_def, example3DiffSet_def]
  by_cases h4 : f = 4
  · subst h4
    have hv : (4 : ZMod 13).val = 4 := by decide
    simp [hv, hp4]
  by_cases h8 : f = 8
  · subst h8
    have hv : (8 : ZMod 13).val = 8 := by decide
    simp [hv, hp8]
  by_cases h10 : f = 10
  · subst h10
    have hv : (10 : ZMod 13).val = 10 := by decide
    simp [hv, hp10]
  by_cases h5 : f = 5
  · subst h5
    have hv : (5 : ZMod 13).val = 5 := by decide
    have hmem : (5 : ZMod 13) ∈ ({4, 5, 8, 10} : Finset (ZMod 13)) := by decide
    simp [hmem, hv, hp5, h4, h8, h10]
  have hnot : f ∉ ({4, 5, 8, 10} : Finset (ZMod 13)) := by
    simp [h4, h5, h8, h10]
  simp [hnot, h4, h8, h10, h5]

/-- The sequence `example3TimeSeq` is spectrally constrained with forbidden carrier set
`example3DiffSetᶜ`. -/
theorem isSpectrallyConstrainedSeq_example3 :
    IsSpectrallyConstrainedSeq example3DiffSetᶜ example3TimeSeq := by
  rw [example3TimeSeq_def]
  exact isSpectrallyConstrainedSeq_diffSetTimeSeq isDifferenceSet_example3DiffSet.card

/-- Three-valued auto-ambiguity magnitude distribution of `example3TimeSeq`:
$13$ at $(0, 0)$, $13\sqrt{3}/4$ at $\tau \ne 0, \nu = 0$, and $13/4$ otherwise. -/
theorem norm_periodicAutoAmbiguity_example3 (τ ν : ZMod 13) :
    ‖periodicAutoAmbiguity example3TimeSeq τ ν‖ =
      if τ = 0 ∧ ν = 0 then 13
      else if τ ≠ 0 ∧ ν = 0 then 13 * Real.sqrt 3 / 4
      else 13 / 4 := by
  have h := norm_periodicAutoAmbiguity_diffSetTimeSeq isDifferenceSet_example3DiffSet
    (by decide : 0 < 4) τ ν
  have hsub : ((4 : ℝ) - 1) = 3 := by norm_num
  simpa [example3TimeSeq_def, hsub] using h

/-- Maximum auto-ambiguity sidelobe magnitude of `example3TimeSeq`: $\theta_A = 13\sqrt{3}/4$. -/
theorem autoAmbiguityMax_example3 :
    autoAmbiguityMax (fun _ : Fin 1 ↦ example3TimeSeq) = 13 * Real.sqrt 3 / 4 := by
  have h := autoAmbiguityMax_diffSetTimeSeq isDifferenceSet_example3DiffSet (by decide : 1 < 13)
  have hsub : ((4 : ℝ) - 1) = 3 := by norm_num
  simpa [example3TimeSeq_def, hsub] using h

/-- `example3TimeSeq` achieves the global SCS auto-ambiguity lower bound with exact equality. -/
theorem example3_achieves_theorem3_bound :
    IsSpectrallyConstrainedFamily example3DiffSetᶜ (fun _ : Fin 1 ↦ example3TimeSeq) ∧
      example3DiffSetᶜ.card < 13 ∧
      autoAmbiguityMax (fun _ : Fin 1 ↦ example3TimeSeq) = 13 * Real.sqrt 3 / 4 ∧
      (∀ (M : ℕ) (c : Fin M → ZMod 13 → ℂ),
        1 ≤ M → IsSpectrallyConstrainedFamily example3DiffSetᶜ c →
          autoAmbiguityMax (fun _ : Fin 1 ↦ example3TimeSeq) ≤ autoAmbiguityMax c) := by
  have h := scs_global_autoAmbiguity_bound_tight_of_isDifferenceSet
    isDifferenceSet_example3DiffSet (by decide : 1 < 13)
  refine ⟨?_, h.2.1, autoAmbiguityMax_example3, ?_⟩
  · simpa [example3TimeSeq_def] using h.1
  · intro M c hM hc
    simpa [example3TimeSeq_def] using h.2.2.2 M c hM hc

/-! ### 4. Comb-Spectrum SCS Family (N = 8, M = 2, k = 2) -/

/-- Orthogonal unimodular base family of period `4` and size `2`:
$O_0 = [1, 1, 1, 1]$ and $O_1 = [1, -1, 1, -1]$. -/
noncomputable def example4BaseFamily (i : Fin 2) (g : ZMod 4) : ℂ :=
  if i = 0 then 1 else (-1 : ℂ) ^ g.val

/-- Unfolding lemma for `example4BaseFamily`. -/
theorem example4BaseFamily_def (i : Fin 2) (g : ZMod 4) :
    example4BaseFamily i g = if i = 0 then 1 else (-1 : ℂ) ^ g.val := rfl

private lemma example4BaseFamily_star (j : Fin 2) (g : ZMod 4) :
    star (example4BaseFamily j g) = example4BaseFamily j g := by
  rw [example4BaseFamily_def]
  split_ifs <;> simp

private lemma sum_zmod4_eval (f : ZMod 4 → ℂ) :
    (∑ g : ZMod 4, f g) = f 0 + f 1 + f 2 + f 3 := by
  have h4 : (∑ g : ZMod 4, f g) = ∑ n ∈ Finset.range 4, f (n : ZMod 4) := by
    refine Finset.sum_nbij (fun g : ZMod 4 ↦ g.val)
      (fun g _ ↦ Finset.mem_range.mpr (ZMod.val_lt g))
      (fun _ _ _ _ h ↦ ZMod.val_injective 4 h)
      (fun n hn ↦ ⟨(n : ZMod 4), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
      (fun g _ ↦ by rw [ZMod.natCast_zmod_val])
  rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]

/-- Frequency-domain comb-spectrum sequences `T_0, T_1` of period `8` (`k = 2, N_base = 4`):
`T_0 = √2 · [1, 0, 1, 0, 1, 0, 1, 0]` and `T_1 = √2 · [1, 0, -1, 0, 1, 0, -1, 0]`. -/
noncomputable def example4FreqFamily (i : Fin 2) : ZMod (2 * 4) → ℂ :=
  combFreqSeq (k := 2) example4BaseFamily i

/-- Unfolding lemma for `example4FreqFamily`. -/
theorem example4FreqFamily_def (i : Fin 2) :
    example4FreqFamily i = combFreqSeq (k := 2) example4BaseFamily i := rfl

/-- Time-domain dual SCS family `t_0, t_1` of period `8` generated by `example4FreqFamily`. -/
noncomputable def example4TimeFamily (i : Fin 2) : ZMod (2 * 4) → ℂ :=
  combTimeFamily (k := 2) example4BaseFamily i

/-- Unfolding lemma for `example4TimeFamily`. -/
theorem example4TimeFamily_def (i : Fin 2) :
    example4TimeFamily i = combTimeFamily (k := 2) example4BaseFamily i := rfl

/-- Pointwise check showing `example4FreqFamily 0` matches `√2 · [1, 0, 1, 0, 1, 0, 1, 0]` and
`example4FreqFamily 1` matches `√2 · [1, 0, -1, 0, 1, 0, -1, 0]`. -/
theorem example4FreqFamily_apply_eq (f : ZMod (2 * 4)) :
    (example4FreqFamily 0 f = if 2 ∣ f.val then (Real.sqrt 2 : ℂ) else 0) ∧
    (example4FreqFamily 1 f =
      if 2 ∣ f.val then (Real.sqrt 2 : ℂ) * (-1 : ℂ) ^ (f.val / 2) else 0) := by
  refine ⟨?_, ?_⟩
  · rw [example4FreqFamily_def, combFreqSeq_def]
    simp [example4BaseFamily_def]
  · rw [example4FreqFamily_def, combFreqSeq_def]
    split_ifs with h
    · have hlt : f.val / 2 < 4 := by
        have hv := ZMod.val_lt f
        omega
      simp [example4BaseFamily_def, Nat.mod_eq_of_lt hlt]
    · rfl

/-- `example4BaseFamily` is an orthogonal unimodular sequence family of period `4`. -/
theorem isOrthogonalUnimodularFamily_example4BaseFamily :
    IsOrthogonalUnimodularFamily example4BaseFamily := by
  refine ⟨fun i g ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [example4BaseFamily_def]
    split_ifs <;> simp
  · simp only [periodicCrossCorrSeq_def, add_zero]
    rw [sum_zmod4_eval]
    simp only [example4BaseFamily_def]
    have hv0 : (0 : ZMod 4).val = 0 := by decide
    have hv1 : (1 : ZMod 4).val = 1 := by decide
    have hv2 : (2 : ZMod 4).val = 2 := by decide
    have hv3 : (3 : ZMod 4).val = 3 := by decide
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, Fin.reduceEq, one_mul, hv0,
        hv1, hv2, hv3]
      norm_num
    · simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, hv0,
        hv1, hv2, hv3]
      norm_num
    · exact absurd rfl hij

/-- `example4TimeFamily` is a spectrally-constrained family with forbidden carrier set
`combForbiddenSet 2 4`. -/
theorem isSpectrallyConstrainedFamily_example4TimeFamily :
    IsSpectrallyConstrainedFamily (combForbiddenSet 2 4) example4TimeFamily :=
  isSpectrallyConstrainedFamily_combTimeFamily isOrthogonalUnimodularFamily_example4BaseFamily.1

/-- Both sequences in `example4TimeFamily` are distinct. -/
theorem injective_example4TimeFamily : Function.Injective example4TimeFamily :=
  injective_combTimeFamily isOrthogonalUnimodularFamily_example4BaseFamily

private lemma stdAddChar4_one_eq_I :
    (ZMod.stdAddChar (N := 4) (1 : ZMod 4) : ℂ) = Complex.I := by
  have hcoe := ZMod.stdAddChar_coe (N := 4) 1
  simp only [Int.cast_one] at hcoe
  have h4 : ((4 : ℕ) : ℂ) = 4 := by norm_num
  have harg : (2 * ↑Real.pi * I * 1 / ((4 : ℕ) : ℂ)) = ↑(Real.pi / 2) * I := by
    rw [h4]; push_cast; ring
  rw [hcoe, harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma stdAddChar4_neg_mul (g : ZMod 4) (m : ℕ) :
    (ZMod.stdAddChar (N := 4) (-(g * (m : ZMod 4))) : ℂ) =
      Complex.I ^ ((4 - (g.val * m) % 4) % 4) := by
  have harg : -(g * (m : ZMod 4)) =
      (((4 - (g.val * m) % 4 : ℕ) : ZMod 4)) := by
    have hg : (g.val : ZMod 4) = g := ZMod.natCast_zmod_val g
    have h4 : (4 : ZMod 4) = 0 := by decide
    have h4n : ((4 : ℕ) : ZMod 4) = 0 := by decide
    have hlt : (g.val * m) % 4 ≤ 4 := le_of_lt (Nat.mod_lt _ (by decide))
    rw [neg_eq_iff_eq_neg]
    conv_lhs => rw [← hg]
    rw [Nat.cast_sub hlt, h4n, zero_sub, ← Nat.cast_mul, neg_neg]
    have : (((g.val * m : ℕ) : ZMod 4)) = (((g.val * m) % 4 : ℕ) : ZMod 4) := by
      have hdiv := Nat.div_add_mod (g.val * m) 4
      conv_lhs => rw [← hdiv]
      push_cast
      rw [h4, zero_mul, zero_add]
    exact this
  rw [harg]
  have hmod : (((4 - (g.val * m) % 4 : ℕ) : ZMod 4)) =
      (((4 - (g.val * m) % 4) % 4 : ℕ) • (1 : ZMod 4)) := by
    rw [nsmul_eq_mul, mul_one]
    have hdiv := Nat.div_add_mod (4 - (g.val * m) % 4) 4
    conv_lhs => rw [← hdiv]
    have h4 : (4 : ZMod 4) = 0 := by decide
    push_cast
    rw [h4, zero_mul, zero_add]
  rw [hmod, AddChar.map_nsmul_eq_pow, stdAddChar4_one_eq_I]

private lemma example4_base_factor_int (m g : ZMod 4) :
    (-1 : ℤ) ^ (g - m).val = (-1 : ℤ) ^ m.val * (-1 : ℤ) ^ g.val := by
  fin_cases g <;> fin_cases m <;> decide

private lemma example4_base_factor (i : Fin 2) (m g : ZMod 4) :
    example4BaseFamily i (g - m) =
      (if i = 0 then (1 : ℂ) else (-1 : ℂ) ^ m.val) * example4BaseFamily i g := by
  fin_cases i
  · simp [example4BaseFamily_def]
  · simp only [example4BaseFamily_def, Fin.mk_one, one_ne_zero, ↓reduceIte]
    exact_mod_cast example4_base_factor_int m g

private lemma example4_eval_sum (i j : Fin 2) (r : Fin 4) :
    ‖((2 : ℕ) : ℂ) * ∑ g : ZMod 4,
      example4BaseFamily i g * star (example4BaseFamily j g) *
        Complex.I ^ ((4 - (g.val * r.val) % 4) % 4)‖ =
      if (i = j ∧ r.val = 0) ∨ (i ≠ j ∧ r.val = 2) then 8 else 0 := by
  have h2c : ((2 : ℕ) : ℂ) = 2 := by norm_num
  have hv0 : (0 : ZMod 4).val = 0 := by decide
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  have hv2 : (2 : ZMod 4).val = 2 := by decide
  have hv3 : (3 : ZMod 4).val = 3 := by decide
  rw [h2c, sum_zmod4_eval]
  simp_rw [example4BaseFamily_star, example4BaseFamily_def]
  rw [hv0, hv1, hv2, hv3]
  fin_cases i <;> fin_cases j <;> fin_cases r
  all_goals
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
    dsimp only
    norm_num

/-- Exact periodic auto- and cross-ambiguity magnitudes of `example4TimeFamily` for all shifts
`τ, ν : ZMod 8`. -/
theorem norm_periodicCrossAmbiguity_example4 (i j : Fin 2) (τ ν : ZMod (2 * 4)) :
    ‖periodicCrossAmbiguity (example4TimeFamily i) (example4TimeFamily j) τ ν‖ =
      if 2 ∣ ν.val ∧ ((i = j ∧ τ.val % 4 = 0) ∨ (i ≠ j ∧ τ.val % 4 = 2)) then 8 else 0 := by
  rw [example4TimeFamily_def, example4TimeFamily_def, norm_periodicCrossAmbiguity_combTimeFamily]
  by_cases hν : 2 ∣ ν.val
  · rw [ite_eq_left hν]
    set m : ZMod 4 := ((ν.val / 2 : ℕ) : ZMod 4)
    set c : ℂ := if i = 0 then (1 : ℂ) else (-1 : ℂ) ^ m.val
    have hc_norm : ‖c‖ = 1 := by
      dsimp [c]
      split_ifs <;> simp
    have hpull :
        (∑ g : ZMod 4,
          example4BaseFamily i (g - m) * star (example4BaseFamily j g) *
            (ZMod.stdAddChar (N := 4) (-(g * (τ.val : ZMod 4))) : ℂ)) =
        c * ∑ g : ZMod 4,
          example4BaseFamily i g * star (example4BaseFamily j g) *
            (ZMod.stdAddChar (N := 4) (-(g * (τ.val : ZMod 4))) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [example4_base_factor i m g]
      ring
    rw [hpull, ← mul_assoc, mul_comm ((2 : ℕ) : ℂ) c, mul_assoc, norm_mul, hc_norm, one_mul]
    simp_rw [stdAddChar4_neg_mul]
    have hmod_eq : ∀ g : ZMod 4,
        (g.val * τ.val) % 4 = (g.val * (τ.val % 4)) % 4 := fun g ↦ by
      conv_lhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt (ZMod.val_lt g)]
    simp_rw [hmod_eq]
    set r : Fin 4 := ⟨τ.val % 4, Nat.mod_lt _ (by decide)⟩
    have hrval : r.val = τ.val % 4 := rfl
    rw [← hrval, example4_eval_sum i j r, hrval]
    by_cases hcond : (i = j ∧ τ.val % 4 = 0) ∨ (i ≠ j ∧ τ.val % 4 = 2)
    · rw [ite_eq_left hcond, ite_eq_left ⟨hν, hcond⟩]
    · rw [ite_eq_right hcond, ite_eq_right (fun h ↦ hcond h.2)]
  · simp [hν]

/-- Zero ambiguity zone `(-2, 2) × (-2, 2)` of `example4TimeFamily`. -/
theorem isZeroAmbiguityZone_example4TimeFamily :
    IsZeroAmbiguityZone example4TimeFamily (rectZone 2 2) := by
  rw [isZeroAmbiguityZone_iff]
  refine ⟨?_, ?_⟩
  · rintro i ⟨τ, ν⟩ hp hp0
    rw [mem_rectZone] at hp
    rw [periodicAutoAmbiguity_def, ← norm_eq_zero, norm_periodicCrossAmbiguity_example4]
    have hcases : (τ = -1 ∨ τ = 0 ∨ τ = 1) ∧ (ν = -1 ∨ ν = 0 ∨ ν = 1) := by omega
    fin_cases i
    all_goals
      rcases hcases with ⟨hτ | hτ | hτ, hν | hν | hν⟩ <;> subst hτ <;> subst hν
    all_goals
      first | exact absurd rfl hp0 | exact ite_eq_right fun h ↦ absurd h (by decide)
  · rintro i j hij ⟨τ, ν⟩ hp
    rw [mem_rectZone] at hp
    rw [← norm_eq_zero, norm_periodicCrossAmbiguity_example4]
    have hcases : (τ = -1 ∨ τ = 0 ∨ τ = 1) ∧ (ν = -1 ∨ ν = 0 ∨ ν = 1) := by omega
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rcases hcases with ⟨hτ | hτ | hτ, hν | hν | hν⟩ <;> subst hτ <;> subst hν <;>
        exact ite_eq_right fun h ↦ absurd h (by decide)
    · rcases hcases with ⟨hτ | hτ | hτ, hν | hν | hν⟩ <;> subst hτ <;> subst hν <;>
        exact ite_eq_right fun h ↦ absurd h (by decide)
    · exact absurd rfl hij

/-- Zero auto-ambiguity zone `(-4, 4) × (-2, 2)` of `example4TimeFamily`. -/
theorem isZeroAutoAmbiguityZone_example4TimeFamily (i : Fin 2) :
    IsZeroAutoAmbiguityZone (example4TimeFamily i) (rectZone 4 2) := by
  rintro ⟨τ, ν⟩ hp hp0
  rw [mem_rectZone] at hp
  rw [periodicAutoAmbiguity_def, ← norm_eq_zero, norm_periodicCrossAmbiguity_example4]
  have hτ_cases : τ = -3 ∨ τ = -2 ∨ τ = -1 ∨ τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by omega
  have hν_cases : ν = -1 ∨ ν = 0 ∨ ν = 1 := by omega
  fin_cases i
  all_goals
    rcases hτ_cases with hτ | hτ | hτ | hτ | hτ | hτ | hτ <;>
      rcases hν_cases with hν | hν | hν <;>
      subst hτ <;> subst hν
  all_goals
    first | exact absurd rfl hp0 | exact ite_eq_right fun h ↦ absurd h (by decide)

/-- Area `16 = 4 * 8 / 2` of the zero ambiguity zone `(-2, 2) × (-2, 2)` of
`example4TimeFamily`. -/
theorem rectZoneArea_example4 : rectZoneArea 2 2 = 16 ∧ rectZoneArea 2 2 = 4 * 8 / 2 := by
  simp [rectZoneArea_def]

/-- `example4TimeFamily` achieves the spectrally-constrained ZAZ bound $M Z_x Z_y \le N$ and area
bound `4 N / M` with $N = 8$ and $M = 2$ on `(-2, 2) × (-2, 2)`. -/
theorem example4TimeFamily_achieves_theorem2_zaz_bound :
    IsSpectrallyConstrainedFamily (combForbiddenSet 2 4) example4TimeFamily ∧
      IsZeroAmbiguityZone example4TimeFamily (rectZone 2 2) ∧
      2 * 2 * 2 = 2 * 4 ∧
      (rectZoneArea 2 2 : ℝ) = 4 * ((2 * 4 : ℕ) : ℝ) / (2 : ℝ) ∧
      (∀ Zx' Zy' : ℕ, 1 ≤ Zx' → 1 ≤ Zy' →
        IsZeroAmbiguityZone example4TimeFamily (rectZone Zx' Zy') →
          2 * Zx' * Zy' ≤ 2 * 4 ∧
            (rectZoneArea Zx' Zy' : ℝ) ≤ 4 * ((2 * 4 : ℕ) : ℝ) / (2 : ℝ)) := by
  have hc := isSpectrallyConstrainedFamily_example4TimeFamily
  have hΩ : (combForbiddenSet 2 4).card < 2 * 4 := by
    rw [card_combForbiddenSet]; decide
  refine ⟨hc, isZeroAmbiguityZone_example4TimeFamily, by decide, ?_, ?_⟩
  · norm_num [rectZoneArea_def]
  · intro Zx' Zy' hZx hZy hZAZ
    exact ⟨scs_zaz_mul_le hc hΩ (by decide) hZx hZy hZAZ,
      scs_zaz_rectZoneArea_le hc hΩ (by decide) hZx hZy hZAZ⟩

/-! ### 5. Length-128 Binary Sequence with Aperiodic LAZ -/

/-- The 128-bit bipolar sequence `s ∈ {-1, 1}^{128}`. -/
def example5Signs : List ℤ :=
  [ -1,  1, -1, -1,  1,  1, -1,  1, -1,  1,  1,  1,  1,  1,  1, -1, -1, -1,  1, -1, -1,  1,  1,
    -1,  1, -1, -1, -1,  1,  1, -1,  1, -1,  1,  1,  1,  1,  1,  1, -1, -1,  1,  1, -1,  1, -1,
    -1, -1, -1,  1, -1,  1,  1,  1, -1, -1,  1, -1, -1, -1, -1, -1,  1,  1, -1,  1, -1,  1,  1,
     1,  1, -1, -1,  1, -1, -1, -1,  1, -1,  1,  1,  1, -1, -1,  1, -1,  1,  1,  1,  1,  1, -1,
     1, -1, -1,  1,  1,  1, -1,  1,  1,  1, -1, -1,  1, -1,  1,  1,  1,  1,  1, -1, -1,  1, -1,
     1,  1,  1, -1,  1,  1,  1,  1,  1, -1, -1, -1,  1 ]

/-- Length verification `example5Signs.length = 128`. -/
theorem length_example5Signs : example5Signs.length = 128 := by decide +kernel

private lemma example5Signs_all :
    example5Signs.all (fun x ↦ x == 1 || x == -1) = true := by decide +kernel

private lemma example5Signs_mem_pm_one : ∀ x ∈ example5Signs, x = 1 ∨ x = -1 := by
  intro x hx
  simpa using (List.all_eq_true.mp example5Signs_all) x hx

/-- The binary sequence `example5BinarySeq : ZMod 128 → ℂ` taking values `±1`. -/
noncomputable def example5BinarySeq (t : ZMod 128) : ℂ :=
  ((example5Signs.getD t.val 0 : ℤ) : ℂ)

/-- Unfolding lemma for `example5BinarySeq`. -/
theorem example5BinarySeq_def (t : ZMod 128) :
    example5BinarySeq t = ((example5Signs.getD t.val 0 : ℤ) : ℂ) := rfl

/-- Singleton family wrapping `example5BinarySeq` for `IsAperiodicLowAmbiguityZone`. -/
noncomputable def example5Family : Fin 1 → ZMod 128 → ℂ :=
  fun _ ↦ example5BinarySeq

/-- Unfolding lemma for `example5Family`. -/
theorem example5Family_def : example5Family = fun _ ↦ example5BinarySeq := rfl

private lemma example5BinarySeq_real (t : ZMod 128) :
    star (example5BinarySeq t) = example5BinarySeq t := by
  simp [example5BinarySeq_def]

/-- `example5BinarySeq` takes values in `{-1, 1}` and is therefore unimodular. -/
theorem isUnimodularSeq_example5BinarySeq : IsUnimodularSeq example5BinarySeq := by
  intro t
  have hlt : t.val < example5Signs.length := by rw [length_example5Signs]; exact ZMod.val_lt t
  have hmem : example5Signs.getD t.val 0 ∈ example5Signs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  rcases example5Signs_mem_pm_one _ hmem with h1 | hm1
  · rw [example5BinarySeq_def, h1]; simp
  · rw [example5BinarySeq_def, hm1]; simp

/-- `example5Family` is a unimodular sequence family. -/
theorem isUnimodularFamily_example5Family : IsUnimodularFamily example5Family :=
  fun _ ↦ isUnimodularSeq_example5BinarySeq

private def table64 : List (ℤ × ℤ) :=
  [ (1000000, 0), (998795, 49068), (995184, 98018), (989175, 146732),
    (980783, 195092), (970028, 242982), (956936, 290287), (941539, 336892),
    (923874, 382685), (903983, 427557), (881914, 471398), (857721, 514104),
    (831461, 555571), (803198, 595700), (773000, 634394), (740940, 671559),
    (707095, 707106), (671547, 740950), (634381, 773009), (595687, 803205),
    (555558, 831466), (514090, 857724), (471384, 881916), (427542, 903983),
    (382670, 923872), (336876, 941536), (290271, 956931), (242967, 970021),
    (195077, 980774), (146717, 989164), (98004, 995171), (49055, 998781),
    (-12, 999984), (-49079, 998778), (-98028, 995166), (-146741, 989157),
    (-195100, 980765), (-242989, 970010), (-290293, 956918), (-336897, 941521),
    (-382690, 923856), (-427561, 903965), (-471402, 881896), (-514107, 857703),
    (-555573, 831443), (-595701, 803180), (-634394, 772982), (-671558, 740922),
    (-707104, 707077), (-740947, 671529), (-773005, 634363), (-803200, 595669),
    (-831460, 555540), (-857717, 514072), (-881908, 471366), (-903974, 427525),
    (-923863, 382654), (-941526, 336861), (-956921, 290256), (-970010, 242952),
    (-980762, 195063), (-989152, 146704), (-995159, 97992), (-998768, 49043) ]

private noncomputable def table64C (k : ℕ) : ℂ :=
  let p := table64.getD k (0, 0)
  ((p.1 : ℝ) / 1000000 : ℝ) + ((p.2 : ℝ) / 1000000 : ℝ) * Complex.I

private lemma table64_norm_le_one_all :
    (List.range 64).all (fun k ↦
      let p := table64.getD k (0, 0)
      decide (p.1 ^ 2 + p.2 ^ 2 ≤ (1000000 : ℤ) ^ 2)) = true := by
  decide +kernel

private lemma table64_norm_le_one :
    ∀ k ∈ List.range 64,
      (table64.getD k (0, 0)).1 ^ 2 + (table64.getD k (0, 0)).2 ^ 2 ≤ (1000000 : ℤ) ^ 2 := by
  intro k hk
  simpa using (List.all_eq_true.mp table64_norm_le_one_all) k hk

private lemma table64_step_err_all :
    (List.range 63).all (fun k ↦
      let p1 := table64.getD 1 (0, 0)
      let pk := table64.getD k (0, 0)
      let psucc := table64.getD (k + 1) (0, 0)
      decide ((1000000 * psucc.1 - (p1.1 * pk.1 - p1.2 * pk.2)) ^ 2 +
        (1000000 * psucc.2 - (p1.1 * pk.2 + p1.2 * pk.1)) ^ 2 ≤ (1000000 : ℤ) ^ 2)) = true := by
  decide +kernel

private lemma table64_step_err :
    ∀ k ∈ List.range 63,
      let p1 := table64.getD 1 (0, 0)
      let pk := table64.getD k (0, 0)
      let psucc := table64.getD (k + 1) (0, 0)
      (1000000 * psucc.1 - (p1.1 * pk.1 - p1.2 * pk.2)) ^ 2 +
        (1000000 * psucc.2 - (p1.1 * pk.2 + p1.2 * pk.1)) ^ 2 ≤ (1000000 : ℤ) ^ 2 := by
  intro k hk
  simpa using (List.all_eq_true.mp table64_step_err_all) k hk

private lemma norm_table64C_le_one {k : ℕ} (hk : k < 64) : ‖table64C k‖ ≤ 1 := by
  dsimp [table64C]
  rw [Complex.norm_add_mul_I]
  apply Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  have hle := table64_norm_le_one k (List.mem_range.mpr hk)
  have hleR : ((table64.getD k (0, 0)).1 : ℝ) ^ 2 +
      ((table64.getD k (0, 0)).2 : ℝ) ^ 2 ≤ (1000000 : ℝ) ^ 2 := by
    exact_mod_cast hle
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  simpa using hleR

private lemma norm_table64C_step_le {k : ℕ} (hk : k < 63) :
    ‖table64C 1 * table64C k - table64C (k + 1)‖ ≤ (1 : ℝ) / 1000000 := by
  dsimp [table64C]
  set p1 := table64.getD 1 (0, 0)
  set pk := table64.getD k (0, 0)
  set psucc := table64.getD (k + 1) (0, 0)
  have heq :
      ((((p1.1 : ℝ) / 1000000 : ℝ) + ((p1.2 : ℝ) / 1000000 : ℝ) * I) *
        (((pk.1 : ℝ) / 1000000 : ℝ) + ((pk.2 : ℝ) / 1000000 : ℝ) * I) -
        (((psucc.1 : ℝ) / 1000000 : ℝ) + ((psucc.2 : ℝ) / 1000000 : ℝ) * I)) =
      ↑((((p1.1 : ℝ) * (pk.1 : ℝ) - (p1.2 : ℝ) * (pk.2 : ℝ) - 1000000 * (psucc.1 : ℝ)) /
          (1000000 : ℝ) ^ 2 : ℝ)) +
        ↑((((p1.1 : ℝ) * (pk.2 : ℝ) + (p1.2 : ℝ) * (pk.1 : ℝ) - 1000000 * (psucc.2 : ℝ)) /
          (1000000 : ℝ) ^ 2 : ℝ)) * I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [heq, Complex.norm_add_mul_I]
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hle := table64_step_err k (List.mem_range.mpr hk)
  have hleR :
      (1000000 * (psucc.1 : ℝ) - ((p1.1 : ℝ) * (pk.1 : ℝ) - (p1.2 : ℝ) * (pk.2 : ℝ))) ^ 2 +
        (1000000 * (psucc.2 : ℝ) - ((p1.1 : ℝ) * (pk.2 : ℝ) + (p1.2 : ℝ) * (pk.1 : ℝ))) ^ 2 ≤
      (1000000 : ℝ) ^ 2 := by
    exact_mod_cast hle
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  nlinarith

private lemma norm_stdAddChar128_one_sub_table64C_one_le :
    ‖(ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) - table64C 1‖ ≤ (21 : ℝ) / 1000000 := by
  set θ : ℝ := Real.pi / 64
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ_lo : (49087 : ℝ) / 1000000 < θ := by dsimp [θ]; linarith
  have hθ_hi : θ < (49088 : ℝ) / 1000000 := by dsimp [θ]; linarith
  have hθ_nonneg : 0 ≤ θ := by linarith
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_nonneg
  have hsin_abs := Real.abs_sub_sin_le θ
  have hθ_cube : |θ| ^ 3 / 6 ≤ (20 : ℝ) / 1000000 := by
    rw [abs_of_nonneg hθ_nonneg]
    have h1 : θ ^ 3 ≤ ((49088 : ℝ) / 1000000) ^ 3 :=
      pow_le_pow_left₀ hθ_nonneg hθ_hi.le 3
    linarith
  have hsin_lo : (49067 : ℝ) / 1000000 ≤ Real.sin θ := by
    have hsub := (abs_le.mp hsin_abs).2
    linarith
  have hsin_hi : Real.sin θ ≤ (49088 : ℝ) / 1000000 := by linarith
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsin_sq_lo : ((49067 : ℝ) / 1000000) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
  have hsin_sq_hi : Real.sin θ ^ 2 ≤ ((49088 : ℝ) / 1000000) ^ 2 := by nlinarith
  have hcos_lo : (998793 : ℝ) / 1000000 ≤ Real.cos θ := by
    by_contra hlt; push Not at hlt
    have : Real.cos θ ^ 2 < ((998793 : ℝ) / 1000000) ^ 2 := by nlinarith
    linarith
  have hcos_hi : Real.cos θ ≤ (998797 : ℝ) / 1000000 := by
    by_contra hlt; push Not at hlt
    have : ((998797 : ℝ) / 1000000) ^ 2 < Real.cos θ ^ 2 := by nlinarith
    linarith
  have hstd : (ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) =
      ↑(Real.cos θ) + ↑(Real.sin θ) * I := by
    have hcoe := ZMod.stdAddChar_coe (N := 128) 1
    simp only [Int.cast_one] at hcoe
    have h128 : ((128 : ℕ) : ℂ) = 128 := by norm_num
    have harg : (2 * ↑Real.pi * I * 1 / ((128 : ℕ) : ℂ)) = ↑θ * I := by
      rw [h128]; simp only [θ]; push_cast; ring
    rw [hcoe, harg, Complex.exp_ofReal_mul_I]
  have ht1 : table64C 1 =
      ↑((998795 : ℝ) / 1000000) + ↑((49068 : ℝ) / 1000000) * I := by
    simp [table64C, table64]
  rw [hstd, ht1]
  have hdiff :
      (↑(Real.cos θ) + ↑(Real.sin θ) * I) -
        (↑((998795 : ℝ) / 1000000) + ↑((49068 : ℝ) / 1000000) * I) =
      ↑(Real.cos θ - 998795 / 1000000) + ↑(Real.sin θ - 49068 / 1000000) * I := by
    push_cast; ring
  rw [hdiff, Complex.norm_add_mul_I]
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hdc : (Real.cos θ - 998795 / 1000000) ^ 2 ≤ (2 / 1000000 : ℝ) ^ 2 := by
    rw [← sq_abs]; gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hds : (Real.sin θ - 49068 / 1000000) ^ 2 ≤ (20 / 1000000 : ℝ) ^ 2 := by
    rw [← sq_abs]; gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma norm_stdAddChar128_pow_sub_table64C_le :
    ∀ k : ℕ, k < 64 →
      ‖(ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) ^ k - table64C k‖ ≤
        (k : ℝ) * ((22 : ℝ) / 1000000) := by
  set ζ : ℂ := ZMod.stdAddChar (N := 128) (1 : ZMod 128)
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  intro k hk
  induction k with
  | zero =>
    simp [table64C, table64]
  | succ k ih =>
    have hk64 : k < 64 := by omega
    have hk63 : k < 63 := by omega
    have ihk := ih hk64
    have hpow : ζ ^ (k + 1) - table64C (k + 1) =
        ζ * (ζ ^ k - table64C k) + (ζ - table64C 1) * table64C k +
          (table64C 1 * table64C k - table64C (k + 1)) := by ring
    have htri := norm_add_le (ζ * (ζ ^ k - table64C k) + (ζ - table64C 1) * table64C k)
      (table64C 1 * table64C k - table64C (k + 1))
    have htri1 := norm_add_le (ζ * (ζ ^ k - table64C k)) ((ζ - table64C 1) * table64C k)
    have ht1 : ‖ζ * (ζ ^ k - table64C k)‖ ≤ (k : ℝ) * ((22 : ℝ) / 1000000) := by
      rw [norm_mul, hζ_norm, one_mul]; exact ihk
    have ht2 : ‖(ζ - table64C 1) * table64C k‖ ≤ (21 : ℝ) / 1000000 := by
      rw [norm_mul]
      calc
        ‖ζ - table64C 1‖ * ‖table64C k‖
          ≤ ‖ζ - table64C 1‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_table64C_le_one hk64) (norm_nonneg _)
        _ = ‖ζ - table64C 1‖ := mul_one _
        _ ≤ (21 : ℝ) / 1000000 := norm_stdAddChar128_one_sub_table64C_one_le
    have ht3 := norm_table64C_step_le hk63
    rw [hpow]
    have hsum : ‖ζ * (ζ ^ k - table64C k) + (ζ - table64C 1) * table64C k +
        (table64C 1 * table64C k - table64C (k + 1))‖ ≤
        (k : ℝ) * ((22 : ℝ) / 1000000) + (21 : ℝ) / 1000000 + (1 : ℝ) / 1000000 := by
      linarith
    refine hsum.trans ?_
    push_cast
    linarith

private lemma stdAddChar128_pow_64 :
    (ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) ^ 64 = -1 := by
  have h1 := AddChar.map_nsmul_eq_pow (ZMod.stdAddChar (N := 128)) 64 (1 : ZMod 128)
  have h64 : (64 • (1 : ZMod 128)) = ((64 : ℤ) : ZMod 128) := by simp
  have h128 : ((128 : ℕ) : ℂ) = 128 := by norm_num
  have harg : (2 * ↑Real.pi * I * ((64 : ℤ) : ℂ) / ((128 : ℕ) : ℂ)) = ↑Real.pi * I := by
    rw [h128]; push_cast; ring
  rw [← h1, h64, ZMod.stdAddChar_coe, harg]
  exact Complex.exp_pi_mul_I

private lemma stdAddChar128_mul_eq (ν t : ℕ) :
    (ZMod.stdAddChar (N := 128) ((ν : ZMod 128) * (t : ZMod 128)) : ℂ) =
      (if (ν * t) % 128 < 64 then (1 : ℂ) else -1) *
        (ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) ^ ((ν * t) % 64) := by
  set ζ : ℂ := ZMod.stdAddChar (N := 128) (1 : ZMod 128)
  have hmul : ((ν : ZMod 128) * (t : ZMod 128)) = ((ν * t : ℕ) • (1 : ZMod 128)) := by
    rw [nsmul_eq_mul, mul_one, Nat.cast_mul]
  rw [hmul, AddChar.map_nsmul_eq_pow]
  have h128 : ζ ^ 128 = 1 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, stdAddChar128_pow_64]; norm_num
  have hdiv := Nat.div_add_mod (ν * t) 128
  conv_lhs => rw [← hdiv, pow_add, pow_mul, h128, one_pow, one_mul]
  by_cases hlt : (ν * t) % 128 < 64
  · rw [ite_eq_left hlt, one_mul]
    have hm : (ν * t) % 128 = (ν * t) % 64 := by omega
    rw [hm]
  · rw [ite_eq_right hlt]
    have hm : (ν * t) % 128 = 64 + (ν * t) % 64 := by omega
    rw [hm, pow_add, stdAddChar128_pow_64]

private def approxPair (τ ν : ℕ) : ℤ × ℤ :=
  let prods := List.zipWith (· * ·) example5Signs (example5Signs.drop τ)
  let rec go (t : ℕ) : List ℤ → ℤ × ℤ
    | [] => (0, 0)
    | a :: rest =>
      let r := go (t + 1) rest
      let k := (ν * t) % 64
      let sg : ℤ := if (ν * t) % 128 < 64 then a else -a
      let p := table64.getD k (0, 0)
      (sg * p.1 + r.1, sg * p.2 + r.2)
  go 0 prods

private def mod64Sum (τ ν : ℕ) : ℕ :=
  let rec go (t n : ℕ) : ℕ :=
    match n with
    | 0 => 0
    | n + 1 => (ν * t) % 64 + go (t + 1) n
  go 0 (128 - τ)

private def corrZeroSum (τ : ℕ) : ℤ :=
  (List.zipWith (· * ·) example5Signs (example5Signs.drop τ)).sum

private lemma approxPair_eq_sum_range (τ ν : ℕ) :
    let prods := List.zipWith (· * ·) example5Signs (example5Signs.drop τ)
    let P := approxPair τ ν
    (((P.1 : ℝ) / 1000000 : ℝ) + ((P.2 : ℝ) / 1000000 : ℝ) * Complex.I) =
      ∑ t ∈ Finset.range (128 - τ),
        ((prods.getD t 0 : ℤ) : ℂ) *
          ((if (ν * t) % 128 < 64 then (1 : ℂ) else -1) * table64C ((ν * t) % 64)) := by
  intro prods P
  have hlen : prods.length = 128 - τ := by
    simp [prods, length_example5Signs]
  have hgo : ∀ (t₀ : ℕ) (l : List ℤ),
      let Q := approxPair.go ν t₀ l
      (((Q.1 : ℝ) / 1000000 : ℝ) + ((Q.2 : ℝ) / 1000000 : ℝ) * Complex.I) =
        ∑ i ∈ Finset.range l.length,
          ((l.getD i 0 : ℤ) : ℂ) *
            ((if (ν * (t₀ + i)) % 128 < 64 then (1 : ℂ) else -1) *
              table64C ((ν * (t₀ + i)) % 64)) := by
    intro t₀ l
    induction l generalizing t₀ with
    | nil => simp [approxPair.go]
    | cons a rest ih =>
      simp only [approxPair.go, List.length_cons, Finset.sum_range_succ', add_zero,
        List.getD_cons_zero]
      have ih1 := ih (t₀ + 1)
      have hrest :
          (∑ x ∈ Finset.range rest.length,
            ((a :: rest).getD (x + 1) 0 : ℂ) *
              ((if (ν * (t₀ + (x + 1))) % 128 < 64 then (1 : ℂ) else -1) *
                table64C ((ν * (t₀ + (x + 1))) % 64))) =
          ∑ x ∈ Finset.range rest.length,
            ((rest.getD x 0 : ℤ) : ℂ) *
              ((if (ν * (t₀ + 1 + x)) % 128 < 64 then (1 : ℂ) else -1) *
                table64C ((ν * (t₀ + 1 + x)) % 64)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show t₀ + (x + 1) = t₀ + 1 + x by ring]
        rfl
      rw [hrest, ← ih1]
      dsimp only [table64C]
      split_ifs <;>
        (push_cast; apply Complex.ext <;> simp <;> ring)
  simpa [P, approxPair, prods, hlen] using hgo 0 prods

private lemma mod64Sum_eq_sum_range (τ ν : ℕ) :
    (mod64Sum τ ν : ℝ) = ∑ t ∈ Finset.range (128 - τ), (((ν * t) % 64 : ℕ) : ℝ) := by
  have hgo : ∀ (t₀ n : ℕ),
      (mod64Sum.go ν t₀ n : ℝ) = ∑ i ∈ Finset.range n, (((ν * (t₀ + i)) % 64 : ℕ) : ℝ) := by
    intro t₀ n
    induction n generalizing t₀ with
    | zero => simp [mod64Sum.go]
    | succ n ih =>
      have hsub :
          (mod64Sum.go ν t₀ (n + 1) : ℝ) =
            (mod64Sum.go ν (t₀ + 1) n : ℝ) + (((ν * t₀) % 64 : ℕ) : ℝ) := by
        simp only [mod64Sum.go, Nat.cast_add]
        ring
      rw [hsub, ih (t₀ + 1), Finset.sum_range_succ']
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      ring
  simpa [mod64Sum] using hgo 0 (128 - τ)

private lemma aperiodicAutoAmbiguity_example5_eq_sum {τ ν : ℕ} (hτ : τ < 128) :
    let prods := List.zipWith (· * ·) example5Signs (example5Signs.drop τ)
    aperiodicAutoAmbiguity example5BinarySeq τ ν =
      ∑ t ∈ Finset.range (128 - τ),
        ((prods.getD t 0 : ℤ) : ℂ) *
          ((if (ν * t) % 128 < 64 then (1 : ℂ) else -1) *
            (ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) ^ ((ν * t) % 64)) := by
  intro prods
  rw [aperiodicAutoAmbiguity_def, aperiodicCrossAmbiguity_of_nonneg _ _ (Nat.cast_nonneg τ)
    (by exact_mod_cast hτ) ν]
  simp only [Int.toNat_natCast]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_lt : t < 128 - τ := Finset.mem_range.mp ht
  have ht128 : t < 128 := by omega
  have hτt128 : t + τ < 128 := by omega
  have hcast_t : ((t : ZMod 128)).val = t := ZMod.val_natCast_of_lt ht128
  have hcast_tτ : ((((t : ℤ) + (τ : ℤ) : ℤ) : ZMod 128)).val = t + τ := by
    have : (((t : ℤ) + (τ : ℤ) : ℤ) : ZMod 128) = ((t + τ : ℕ) : ZMod 128) := by push_cast; rfl
    rw [this, ZMod.val_natCast_of_lt hτt128]
  have hprod_eq : prods.getD t 0 = example5Signs.getD t 0 * example5Signs.getD (t + τ) 0 := by
    simp only [prods, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_drop,
      Nat.add_comm τ t]
    have hlen : example5Signs.length = 128 := length_example5Signs
    have h1 : example5Signs[t]? = some (example5Signs.getD t 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have h2 : example5Signs[t + τ]? = some (example5Signs.getD (t + τ) 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1, h2]
    rfl
  rw [hprod_eq, example5BinarySeq_def, example5BinarySeq_def, hcast_t, hcast_tτ]
  simp only [Int.cast_mul, Complex.star_def, map_intCast, Int.cast_natCast]
  rw [stdAddChar128_mul_eq ν t]

private lemma example5_prods_abs_eq_one {τ t : ℕ} (hτ : τ < 128) (ht : t < 128 - τ) :
    ‖(((List.zipWith (· * ·) example5Signs (example5Signs.drop τ)).getD t 0 : ℤ) : ℂ)‖ = 1 := by
  have hs : example5Signs.length = 128 := length_example5Signs
  have h1 : t < example5Signs.length := by omega
  have h2 : τ + t < example5Signs.length := by omega
  have hmin : min example5Signs.length (example5Signs.drop τ).length = 128 - τ := by simp [hs]
  have hltp : t < (List.zipWith (· * ·) example5Signs (example5Signs.drop τ)).length := by
    simp only [List.length_zipWith, hmin]; exact ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltp, List.getElem_zipWith,
    List.getElem_drop, Option.getD_some]
  have hp1 : example5Signs[t] = 1 ∨ example5Signs[t] = -1 :=
    example5Signs_mem_pm_one _ (List.getElem_mem h1)
  have hp2 : example5Signs[τ + t] = 1 ∨ example5Signs[τ + t] = -1 :=
    example5Signs_mem_pm_one _ (List.getElem_mem h2)
  rcases hp1 with h | h <;> rcases hp2 with h' | h' <;> simp [h, h']

private lemma norm_aperiodicAutoAmbiguity_example5_sub_approx_le
    {τ ν : ℕ} (hτ : τ < 128) :
    let P := approxPair τ ν
    ‖aperiodicAutoAmbiguity example5BinarySeq τ ν -
        (((P.1 : ℝ) / 1000000 : ℝ) + ((P.2 : ℝ) / 1000000 : ℝ) * Complex.I)‖ ≤
      (mod64Sum τ ν : ℝ) * ((22 : ℝ) / 1000000) := by
  intro P
  rw [aperiodicAutoAmbiguity_example5_eq_sum hτ, approxPair_eq_sum_range τ ν,
    ← Finset.sum_sub_distrib, mod64Sum_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
  have ht_lt : t < 128 - τ := Finset.mem_range.mp ht
  let prods := List.zipWith (· * ·) example5Signs (example5Signs.drop τ)
  have hfact :
      ((prods.getD t 0 : ℤ) : ℂ) *
          ((if (ν * t) % 128 < 64 then (1 : ℂ) else -1) *
            (ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) ^ ((ν * t) % 64)) -
        ((prods.getD t 0 : ℤ) : ℂ) *
          ((if (ν * t) % 128 < 64 then (1 : ℂ) else -1) * table64C ((ν * t) % 64)) =
      ((prods.getD t 0 : ℤ) : ℂ) *
        (if (ν * t) % 128 < 64 then (1 : ℂ) else -1) *
        ((ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) ^ ((ν * t) % 64) -
          table64C ((ν * t) % 64)) := by
    ring
  change ‖((prods.getD t 0 : ℤ) : ℂ) *
      ((if (ν * t) % 128 < 64 then (1 : ℂ) else -1) *
        (ZMod.stdAddChar (N := 128) (1 : ZMod 128) : ℂ) ^ ((ν * t) % 64)) -
    ((prods.getD t 0 : ℤ) : ℂ) *
      ((if (ν * t) % 128 < 64 then (1 : ℂ) else -1) * table64C ((ν * t) % 64))‖ ≤ _
  rw [hfact, norm_mul, norm_mul, example5_prods_abs_eq_one hτ ht_lt, one_mul]
  have hsg : ‖if (ν * t) % 128 < 64 then (1 : ℂ) else -1‖ = 1 := by
    split_ifs <;> simp
  rw [hsg, one_mul]
  exact norm_stdAddChar128_pow_sub_table64C_le ((ν * t) % 64) (Nat.mod_lt _ (by decide))

private lemma example5_zero_doppler_check_all :
    ([1, 2, 3] : List ℕ).all (fun τ ↦ decide ((corrZeroSum τ).natAbs ≤ 2)) = true := by
  decide +kernel

private lemma example5_zero_doppler_check :
    ∀ τ ∈ ([1, 2, 3] : List ℕ), (corrZeroSum τ).natAbs ≤ 2 := by
  intro τ hτ
  simpa using (List.all_eq_true.mp example5_zero_doppler_check_all) τ hτ

private lemma example5_grid_approx_le_all :
    ([1, 2, 3] : List ℕ).all (fun τ ↦
      ([1, 2, 3] : List ℕ).all (fun ν ↦
        let P := approxPair τ ν
        decide (P.1 ^ 2 + P.2 ^ 2 ≤ (3400000 : ℤ) ^ 2 ∧ mod64Sum τ ν ≤ 4000))) = true := by
  decide +kernel

private lemma example5_grid_approx_le :
    ∀ τ ∈ ([1, 2, 3] : List ℕ), ∀ ν ∈ ([1, 2, 3] : List ℕ),
      let P := approxPair τ ν
      P.1 ^ 2 + P.2 ^ 2 ≤ (3400000 : ℤ) ^ 2 ∧ mod64Sum τ ν ≤ 4000 := by
  intro τ hτ ν hν
  have h1 := (List.all_eq_true.mp example5_grid_approx_le_all) τ hτ
  have h2 := (List.all_eq_true.mp h1) ν hν
  simpa using h2

private lemma example5_peak_approx_ge :
    let P := approxPair 1 2
    (3370000 : ℤ) ^ 2 ≤ P.1 ^ 2 + P.2 ^ 2 ∧ mod64Sum 1 2 ≤ 4000 := by
  decide +kernel

private lemma corrZeroSum_cast_eq_sum (τ : ℕ) :
    (∑ t ∈ Finset.range (128 - τ),
      (((List.zipWith (· * ·) example5Signs (example5Signs.drop τ)).getD t 0 : ℤ) : ℂ)) =
      (corrZeroSum τ : ℂ) := by
  set prods := List.zipWith (· * ·) example5Signs (example5Signs.drop τ)
  have hlen : prods.length = 128 - τ := by simp [prods, length_example5Signs]
  have hsum_list : ∀ l : List ℤ,
      (∑ t ∈ Finset.range l.length, ((l.getD t 0 : ℤ) : ℂ)) = (l.sum : ℂ) := fun l ↦ by
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
        List.sum_cons, Int.cast_add]
      have hrest :
          (∑ x ∈ Finset.range rest.length, (((a :: rest).getD (x + 1) 0 : ℤ) : ℂ)) =
            ∑ x ∈ Finset.range rest.length, ((rest.getD x 0 : ℤ) : ℂ) := rfl
      rw [hrest, ih, add_comm]
  rw [corrZeroSum, ← hlen]
  exact hsum_list prods

/-- On the delay-Doppler box `rectZone 4 4` (`(-4, 4) × (-4, 4)`), all non-origin aperiodic
auto-ambiguity sidelobes of `example5BinarySeq` have magnitude at most `7 / 2` (and hence at most
`4`). -/
theorem isAperiodicLowAmbiguityZone_example5Family_seven_halves :
    IsAperiodicLowAmbiguityZone example5Family (rectZone 4 4) ((7 : ℝ) / 2) := by
  refine ⟨by norm_num, ?_, fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim⟩
  rintro _ ⟨τ, ν⟩ hp hp0
  rw [mem_rectZone] at hp
  dsimp only [example5Family_def]
  have hreal : ∀ t : ZMod 128, star (example5BinarySeq t) = example5BinarySeq t :=
    example5BinarySeq_real
  have hreduce :
      ‖aperiodicAutoAmbiguity example5BinarySeq τ ν‖ =
        ‖aperiodicAutoAmbiguity example5BinarySeq τ.natAbs ν.natAbs‖ := by
    have h1 : ‖aperiodicAutoAmbiguity example5BinarySeq τ ν‖ =
        ‖aperiodicAutoAmbiguity example5BinarySeq τ (ν.natAbs : ℤ)‖ := by
      rcases Int.natAbs_eq ν with hpos | hneg
      · conv_lhs => rw [hpos]
      · conv_lhs => rw [hneg, norm_aperiodicAutoAmbiguity_neg_right hreal]
    rw [h1]
    rcases Int.natAbs_eq τ with hpos | hneg
    · conv_lhs => rw [hpos]
    · have hτ_lt : (τ.natAbs : ℤ) < 128 := by omega
      conv_lhs => rw [hneg, norm_aperiodicAutoAmbiguity_neg_left hreal (Nat.cast_nonneg _) hτ_lt]
  rw [hreduce]
  have hτ_cases : τ.natAbs = 0 ∨ τ.natAbs = 1 ∨ τ.natAbs = 2 ∨ τ.natAbs = 3 := by omega
  have hν_cases : ν.natAbs = 0 ∨ ν.natAbs = 1 ∨ ν.natAbs = 2 ∨ ν.natAbs = 3 := by omega
  rcases hτ_cases with hτ0 | hτ1 | hτ2 | hτ3
  · have hν_ne0 : ν.natAbs ≠ 0 := fun h ↦ hp0 (Prod.ext (by omega) (by omega))
    have hν_zmod : ((ν.natAbs : ℤ) : ZMod 128) ≠ 0 := by
      apply intCast_zmod_ne_zero_of_mem_Ioo (N := 128) (Z := 4) (by decide)
      · rw [Finset.mem_Ioo]; omega
      · exact_mod_cast hν_ne0
    rw [hτ0, Nat.cast_zero,
      isUnimodularSeq_example5BinarySeq.aperiodicAutoAmbiguity_zero_left_of_ne_zero hν_zmod,
      norm_zero]
    norm_num
  all_goals
    rcases hν_cases with hν0 | hν1 | hν2 | hν3
    · rw [hν0, aperiodicAutoAmbiguity_example5_eq_sum (τ := τ.natAbs) (ν := 0) (by omega)]
      simp only [zero_mul, Nat.zero_mod, Nat.ofNat_pos, ↓reduceIte, pow_zero, mul_one]
      rw [corrZeroSum_cast_eq_sum, Complex.norm_intCast]
      have hc : (corrZeroSum τ.natAbs).natAbs ≤ 2 := by
        apply example5_zero_doppler_check
        first | (rw [hτ1]; decide) | (rw [hτ2]; decide) | (rw [hτ3]; decide)
      have hcast : |(corrZeroSum τ.natAbs : ℝ)| ≤ 2 := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hc
      linarith
    all_goals
      have hbound :
          (approxPair τ.natAbs ν.natAbs).1 ^ 2 + (approxPair τ.natAbs ν.natAbs).2 ^ 2 ≤
            (3400000 : ℤ) ^ 2 ∧ mod64Sum τ.natAbs ν.natAbs ≤ 4000 := by
        apply example5_grid_approx_le
        · first | (rw [hτ1]; decide) | (rw [hτ2]; decide) | (rw [hτ3]; decide)
        · first | (rw [hν1]; decide) | (rw [hν2]; decide) | (rw [hν3]; decide)
      have hnorm_P :
          ‖(((approxPair τ.natAbs ν.natAbs).1 : ℝ) / 1000000 : ℝ) +
              (((approxPair τ.natAbs ν.natAbs).2 : ℝ) / 1000000 : ℝ) * Complex.I‖ ≤
            (34 : ℝ) / 10 := by
        rw [Complex.norm_add_mul_I]
        apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have hR : ((approxPair τ.natAbs ν.natAbs).1 : ℝ) ^ 2 +
            ((approxPair τ.natAbs ν.natAbs).2 : ℝ) ^ 2 ≤ (3400000 : ℝ) ^ 2 := by
          exact_mod_cast hbound.1
        rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
        linarith
      have hdiff := norm_aperiodicAutoAmbiguity_example5_sub_approx_le
        (τ := τ.natAbs) (ν := ν.natAbs) (by omega)
      have herr : (mod64Sum τ.natAbs ν.natAbs : ℝ) * ((22 : ℝ) / 1000000) ≤
          (4000 : ℝ) * ((22 : ℝ) / 1000000) := by
        have hm : (mod64Sum τ.natAbs ν.natAbs : ℝ) ≤ 4000 := by exact_mod_cast hbound.2
        linarith
      have htri := norm_add_le
        (aperiodicAutoAmbiguity example5BinarySeq τ.natAbs ν.natAbs -
          ((((approxPair τ.natAbs ν.natAbs).1 : ℝ) / 1000000 : ℝ) +
            (((approxPair τ.natAbs ν.natAbs).2 : ℝ) / 1000000 : ℝ) * Complex.I))
        ((((approxPair τ.natAbs ν.natAbs).1 : ℝ) / 1000000 : ℝ) +
          (((approxPair τ.natAbs ν.natAbs).2 : ℝ) / 1000000 : ℝ) * Complex.I)
      rw [sub_add_cancel] at htri
      linarith

/-- On `rectZone 4 4` (`(-4, 4) × (-4, 4)`), `example5Family` satisfies the aperiodic LAZ
bound with threshold `4`. -/
theorem isAperiodicLowAmbiguityZone_example5Family :
    IsAperiodicLowAmbiguityZone example5Family (rectZone 4 4) 4 := by
  have h := isAperiodicLowAmbiguityZone_example5Family_seven_halves
  refine ⟨by norm_num, fun j p hp hp0 ↦ ?_, fun j k hjk p hp ↦ ?_⟩
  · exact le_trans (h.2.1 j p hp hp0) (by norm_num)
  · exact le_trans (h.2.2 j k hjk p hp) (by norm_num)

/-- At `(τ, ν) = (1, -2)`, the aperiodic auto-ambiguity magnitude of `example5BinarySeq` strictly
exceeds `3` and is bounded by `7 / 2`. -/
theorem three_lt_norm_aperiodicAutoAmbiguity_example5_peak :
    3 < ‖aperiodicAutoAmbiguity example5BinarySeq 1 (-2)‖ ∧
      ‖aperiodicAutoAmbiguity example5BinarySeq 1 (-2)‖ ≤ (7 : ℝ) / 2 := by
  refine ⟨?_, ?_⟩
  · rw [norm_aperiodicAutoAmbiguity_neg_right example5BinarySeq_real]
    have hge := example5_peak_approx_ge
    have hnorm_P :
        (337 : ℝ) / 100 ≤
          ‖(((approxPair 1 2).1 : ℝ) / 1000000 : ℝ) +
            (((approxPair 1 2).2 : ℝ) / 1000000 : ℝ) * Complex.I‖ := by
      rw [Complex.norm_add_mul_I]
      refine Real.le_sqrt_of_sq_le ?_
      have hR : (3370000 : ℝ) ^ 2 ≤
          ((approxPair 1 2).1 : ℝ) ^ 2 + ((approxPair 1 2).2 : ℝ) ^ 2 := by
        exact_mod_cast hge.1
      simp_rw [div_pow]
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hdiff := norm_aperiodicAutoAmbiguity_example5_sub_approx_le (τ := 1) (ν := 2) (by decide)
    have herr : (mod64Sum 1 2 : ℝ) * ((22 : ℝ) / 1000000) ≤
        (4000 : ℝ) * ((22 : ℝ) / 1000000) := by
      have hm : (mod64Sum 1 2 : ℝ) ≤ 4000 := by exact_mod_cast hge.2
      linarith
    have htri := norm_add_le
      (aperiodicAutoAmbiguity example5BinarySeq 1 2)
      ((((approxPair 1 2).1 : ℝ) / 1000000 : ℝ) +
        (((approxPair 1 2).2 : ℝ) / 1000000 : ℝ) * Complex.I -
        aperiodicAutoAmbiguity example5BinarySeq 1 2)
    rw [add_sub_cancel, norm_sub_rev] at htri
    linarith
  · exact isAperiodicLowAmbiguityZone_example5Family_seven_halves.2.1 0 (1, -2)
      (by simp) (by decide)

/-! ### 6. Compiling Counterexamples for Source Discrepancies -/

/-- Counterexample for the naive quadratic phase ZAZ zone formula when $M \mid N$: with $N = 12$,
$M = 2$, $a = 2$, and $r = \gcd(4, 12) = 4$, the shift $(\tau, \nu) = (1, -2)$ satisfies
$|\tau| < \lfloor N/M \rfloor / r = 3/2$ and $|\nu| < r = 4$, yet
`‖AF_{s_0, s_1}(1, -2)‖ = 12 ≠ 0`. -/
theorem erratum_construction2_div_counterexample :
    (2 : ℕ) ∣ 12 ∧
      (-(((12 / 2 : ℕ) : ℚ) / (Nat.gcd (2 * 2) 12 : ℚ)) < (1 : ℚ) ∧
        (1 : ℚ) < ((12 / 2 : ℕ) : ℚ) / (Nat.gcd (2 * 2) 12 : ℚ)) ∧
      (-(Nat.gcd (2 * 2) 12 : ℚ) < (-2 : ℚ) ∧ (-2 : ℚ) < (Nat.gcd (2 * 2) 12 : ℚ)) ∧
      ‖periodicCrossAmbiguity (quadraticPhaseZazFamily 12 2 2 0)
        (quadraticPhaseZazFamily 12 2 2 1) 1 (-2)‖ = 12 := by
  refine ⟨by decide, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [quadraticPhaseZazFamily_def, quadraticPhaseZazFamily_def,
    norm_periodicCrossAmbiguity_quadraticPhaseSeq]
  exact ite_eq_left (by decide)

/-- Counterexample for the naive quadratic phase ZAZ zone formula when $M \nmid N$: with
$N = 15$, $M = 2$, and $a = 1$, we have $\lfloor N/M \rfloor = 7$ and $r = \gcd(2a, N) = 1 \mid 7$,
yet $(\tau, \nu) = (4, 0) \in (-7, 7) \times (-1, 1)$ satisfies
`‖AF_{s_0, s_1}(4, 0)‖ = 15 ≠ 0`. -/
theorem erratum_construction2_nondiv_counterexample :
    ¬ ((2 : ℕ) ∣ 15) ∧
      ((4 : ℤ), (0 : ℤ)) ∈
        rectZone ((15 / 2) / Nat.gcd (2 * 1) 15) (Nat.gcd (2 * 1) 15) ∧
      ‖periodicCrossAmbiguity (quadraticPhaseZazFamily 15 2 1 0)
        (quadraticPhaseZazFamily 15 2 1 1) 4 0‖ = 15 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [quadraticPhaseZazFamily_def, quadraticPhaseZazFamily_def,
    norm_periodicCrossAmbiguity_quadraticPhaseSeq]
  exact ite_eq_left (by decide)

/-- Counterexample for the naive quadratic phase ZAZ zone formula when $M \nmid N$, $r > 1$, and
$r \mid \lfloor N / M \rfloor$: with $N = 26$, $M = 4$, and $a = 4$, we have
$r = \gcd(8, 26) = 2 > 1$ and $2 \mid \lfloor 26 / 4 \rfloor = 6$, yet
$(\tau, \nu) = (1, 0) \in (-3, 3) \times (-2, 2)$ satisfies `‖AF_{s_0, s_3}(1, 0)‖ = 26 ≠ 0`. -/
theorem erratum_construction2_nondiv_r_gt_one_counterexample :
    ¬ ((4 : ℕ) ∣ 26) ∧
      1 < Nat.gcd (2 * 4) 26 ∧
      Nat.gcd (2 * 4) 26 ∣ (26 / 4) ∧
      ((1 : ℤ), (0 : ℤ)) ∈
        rectZone ((26 / 4) / Nat.gcd (2 * 4) 26) (Nat.gcd (2 * 4) 26) ∧
      ‖periodicCrossAmbiguity (quadraticPhaseZazFamily 26 4 4 0)
        (quadraticPhaseZazFamily 26 4 4 3) 1 0‖ = 26 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [quadraticPhaseZazFamily_def, quadraticPhaseZazFamily_def,
    norm_periodicCrossAmbiguity_quadraticPhaseSeq]
  exact ite_eq_left (by decide)

/-- Two-by-two Walsh–Hadamard orthogonal unimodular base family of period `2` and size `2`:
$O_0 = [1, 1]$ and $O_1 = [1, -1]$. -/
noncomputable def walsh2BaseFamily (i : Fin 2) (g : ZMod 2) : ℂ :=
  if i = 0 then 1 else (-1 : ℂ) ^ g.val

/-- Unfolding lemma for `walsh2BaseFamily`. -/
theorem walsh2BaseFamily_def (i : Fin 2) (g : ZMod 2) :
    walsh2BaseFamily i g = if i = 0 then 1 else (-1 : ℂ) ^ g.val := rfl

private lemma sum_zmod2_eval (f : ZMod 2 → ℂ) :
    (∑ g : ZMod 2, f g) = f 0 + f 1 := by
  have h2 : (∑ g : ZMod 2, f g) = ∑ n ∈ Finset.range 2, f (n : ZMod 2) := by
    refine Finset.sum_nbij (fun g : ZMod 2 ↦ g.val)
      (fun g _ ↦ Finset.mem_range.mpr (ZMod.val_lt g))
      (fun _ _ _ _ h ↦ ZMod.val_injective 2 h)
      (fun n hn ↦ ⟨(n : ZMod 2), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
      (fun g _ ↦ by rw [ZMod.natCast_zmod_val])
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one]

/-- `walsh2BaseFamily` is an orthogonal unimodular sequence family of period `2` and size `2`. -/
theorem isOrthogonalUnimodularFamily_walsh2BaseFamily :
    IsOrthogonalUnimodularFamily walsh2BaseFamily := by
  refine ⟨fun i g ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [walsh2BaseFamily_def]
    split_ifs <;> simp
  · simp only [periodicCrossCorrSeq_def, add_zero]
    rw [sum_zmod2_eval]
    simp only [walsh2BaseFamily_def]
    have hv0 : (0 : ZMod 2).val = 0 := by decide
    have hv1 : (1 : ZMod 2).val = 1 := by decide
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, Fin.reduceEq, one_mul,
        hv0, hv1]
      norm_num
    · simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, hv0, hv1]
      norm_num
    · exact absurd rfl hij

/-- Counterexample showing that for an `M = N = 2` orthogonal unimodular base family
(`walsh2BaseFamily`, `k = 2`, total period `4`), zero-Doppler cross-ambiguity
`‖AF_{t_0, t_1}(τ, 0)‖` does not vanish for all `τ`: at `τ = 1`, `‖AF_{t_0, t_1}(1, 0)‖ = 4 ≠ 0`. -/
theorem erratum_construction4_square_counterexample :
    IsOrthogonalUnimodularFamily walsh2BaseFamily ∧
      (0 : Fin 2) ≠ (1 : Fin 2) ∧
      ‖periodicCrossAmbiguity (combTimeFamily (k := 2) walsh2BaseFamily 0)
        (combTimeFamily (k := 2) walsh2BaseFamily 1) 1 0‖ = 4 := by
  refine ⟨isOrthogonalUnimodularFamily_walsh2BaseFamily, by decide, ?_⟩
  rw [norm_periodicCrossAmbiguity_combTimeFamily]
  have hν : 2 ∣ (0 : ZMod (2 * 2)).val := by decide
  rw [ite_eq_left hν]
  have hdiv : (((0 : ZMod (2 * 2)).val / 2 : ℕ) : ZMod 2) = 0 := by decide
  have hτ : (((1 : ZMod (2 * 2)).val : ZMod 2)) = 1 := by decide
  rw [hdiv, hτ, sum_zmod2_eval]
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have hstd0 : (ZMod.stdAddChar (N := 2) (-((0 : ZMod 2) * 1)) : ℂ) = 1 := by
    simp
  have hstd1 : (ZMod.stdAddChar (N := 2) (-((1 : ZMod 2) * 1)) : ℂ) = -1 := by
    have hneg : -((1 : ZMod 2) * 1) = ((1 : ℤ) : ZMod 2) := by decide
    rw [hneg, ZMod.stdAddChar_coe]
    have h2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
    have harg : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
        ↑Real.pi * Complex.I := by
      rw [h2]; push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  simp only [sub_zero, walsh2BaseFamily_def, Fin.isValue, ↓reduceIte, Fin.reduceEq, hv0, hv1,
    hstd0, hstd1, pow_zero, pow_one, star_one, star_neg]
  norm_num

/-- Counterexample showing that for the comb-spectrum family `example4TimeFamily` (`k = 2, N = 4`,
total period `8`), zero-Doppler cross-ambiguity `‖AF_{t_0, t_1}(τ, 0)‖` does not vanish for all `τ`:
at `τ = 2`, `‖AF_{t_0, t_1}(2, 0)‖ = 8 ≠ 0`. -/
theorem erratum_construction4_zero_doppler_counterexample :
    IsOrthogonalUnimodularFamily example4BaseFamily ∧
      (0 : Fin 2) ≠ (1 : Fin 2) ∧
      ‖periodicCrossAmbiguity (example4TimeFamily 0) (example4TimeFamily 1) 2 0‖ = 8 := by
  refine ⟨isOrthogonalUnimodularFamily_example4BaseFamily, by decide, ?_⟩
  rw [norm_periodicCrossAmbiguity_example4]
  exact ite_eq_left (by decide)

end Papers.arxiv_2202_04793
