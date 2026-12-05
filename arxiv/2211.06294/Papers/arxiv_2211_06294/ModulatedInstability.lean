module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2211_06294.FictitiousGauge

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Floquet--Bloch Dispersion Shearing, Complex-`(Q, Ω)` Instability, and Erratum 2b

Formalizes Section 4.3 (lines 640--653) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`)
under standard Lean axioms:

1. **Floquet--Bloch dispersion shearing (, lines 640--645)**:
   `IsBlochEigenmode`, `phaseIntegral_add_period`, `blochShearing_eq_main`, and real-`Q` spectral
   stability `real_bloch_stable_of_neg_fictitious` when `-k̄ > 0, -ρ̄ > 0`.
2. **Complex-`(Q, Ω)` instability witness (lines 652--653)**:
   explicit `C^∞` `2π`-periodic positive profiles `instabStiff`, `instabDensity` and
   `exists_stable_fictitious_unstable_modulated` realizing `(Q, Ω) = (2i, i)` with `q = 0 ∈ ℝ`,
   `ω = i` (`ω.im = 1 > 0`).
3. **Fictitious speed, impedance invariance, and Erratum 2b (line 650)**:
   `sqrt_fictitiousStiff_div_fictitiousDensity`, subsonic repair
   `sqrt_fictitiousStiff_div_fictitiousDensity_subsonic`, and `erratum2b_counterexample`.

## Main declarations

* `Papers.arxiv_2211_06294.IsBlochEigenmode`,
  `Papers.arxiv_2211_06294.phaseIntegral_add_period`,
  `Papers.arxiv_2211_06294.blochShearing_eq_main`,
  `Papers.arxiv_2211_06294.real_bloch_stable_of_neg_fictitious`.
* `Papers.arxiv_2211_06294.instabFictStiff`, `Papers.arxiv_2211_06294.instabFictDensity`,
  `Papers.arxiv_2211_06294.instabModSpeed`, `Papers.arxiv_2211_06294.instabStiff`,
  `Papers.arxiv_2211_06294.instabDensity`,
  `Papers.arxiv_2211_06294.exists_stable_fictitious_unstable_modulated`.
* `Papers.arxiv_2211_06294.sqrt_fictitiousStiff_div_fictitiousDensity`,
  `Papers.arxiv_2211_06294.sqrt_fictitiousStiff_div_fictitiousDensity_subsonic`,
  `Papers.arxiv_2211_06294.erratum2b_counterexample`.

## Source correspondence

`main.tex` (`arXiv:2211.06294v1`), Section 4.3 (lines
640--653): .

## Formalization Notes

* **Section 4.3, line 650 (`arXiv:2211.06294v1`)**: `main.tex` states unconditionally
  $\bar{z} = z$ and $\bar{s} = s - c^2 / s$ for $\bar{s} = \sqrt{\bar{k}/\bar{\rho}}$; on
  supersonic $k \equiv 1$, $\rho \equiv 1$, $c = 2$, $\bar{s} = 3 \neq -3$ and
  $\bar{\rho} \bar{s} = -1 \neq 1 = z$ (`erratum2b_counterexample`). The stated formulas hold
  for $|c| < s$ (`sqrt_fictitiousStiff_div_fictitiousDensity_subsonic`).
-/

public section

namespace Papers.arxiv_2211_06294

open Filter

noncomputable section

/-! ### Section 4.3 (continued): Floquet–Bloch Shearing, Instability Witness, and Erratum 2b -/

section BlochShearing

/-- Spatial `L`-Bloch eigenmode condition with wavenumber `Q`. -/
def IsBlochEigenmode (L : ℝ) (Q : ℂ) (V S : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, V (x + L) = Complex.exp (Complex.I * Q * L) * V x) ∧
  (∀ x : ℝ, S (x + L) = Complex.exp (Complex.I * Q * L) * S x)

theorem isBlochEigenmode_def (L : ℝ) (Q : ℂ) (V S : ℝ → ℂ) :
    IsBlochEigenmode L Q V S =
      ((∀ x : ℝ, V (x + L) = Complex.exp (Complex.I * Q * L) * V x) ∧
       (∀ x : ℝ, S (x + L) = Complex.exp (Complex.I * Q * L) * S x)) := by rfl

@[simp, grind =] theorem isBlochEigenmode_iff (L : ℝ) (Q : ℂ) (V S : ℝ → ℂ) :
    IsBlochEigenmode L Q V S ↔
      (∀ x : ℝ, V (x + L) = Complex.exp (Complex.I * Q * L) * V x) ∧
      (∀ x : ℝ, S (x + L) = Complex.exp (Complex.I * Q * L) * S x) := by rfl

/-- Period-shift identity for `phaseIntegral` when `k, ρ` are `L`-periodic continuous. -/
theorem phaseIntegral_add_period {k ρ : ℝ → ℝ} (hkc : Continuous k) (hρc : Continuous ρ)
    (hρ0 : ∀ t, ρ t ≠ 0) {c : ℝ} (hs : ∀ t, localSoundSpeed k ρ t ^ 2 ≠ c ^ 2) {L : ℝ}
    (hL : L ≠ 0) (hkper : Function.Periodic k L) (hρper : Function.Periodic ρ L) (x : ℝ) :
    phaseIntegral k ρ c (x + L) =
      phaseIntegral k ρ c x +
        L * cellAvg L (fun t ↦ c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)
  have hf_per : Function.Periodic f L := fun t ↦ by
    simp [f, localSoundSpeed_apply, hkper t, hρper t]
  have hf_int : ∀ t₁ t₂, IntervalIntegrable f MeasureTheory.volume t₁ t₂ := fun t₁ t₂ ↦
    (continuous_phaseIntegrand hkc hρc hρ0 hs).intervalIntegrable t₁ t₂
  rw [phaseIntegral_apply, phaseIntegral_apply, cellAvg_apply, mul_inv_cancel_left₀ hL]
  simpa only [zero_add] using hf_per.intervalIntegral_add_eq_add 0 x hf_int

private theorem periodic_mul_exp_neg_of_bloch {L : ℝ} {q : ℂ} {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, f (x + L) = Complex.exp (Complex.I * q * L) * f x) :
    Function.Periodic (fun y ↦ f y * Complex.exp (-Complex.I * q * y)) L := fun y ↦ by
  dsimp only; rw [hf y]
  have hexp : Complex.exp (Complex.I * q * L) *
      Complex.exp (-Complex.I * q * ((y + L : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * q * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (Complex.I * q * L) * f y *
        Complex.exp (-Complex.I * q * ((y + L : ℝ) : ℂ))
      = f y * (Complex.exp (Complex.I * q * L) *
          Complex.exp (-Complex.I * q * ((y + L : ℝ) : ℂ))) := by ring
    _ = f y * Complex.exp (-Complex.I * q * (y : ℂ)) := by rw [hexp]

/-- **Floquet--Bloch dispersion shearing theorem (, `lines 640--645`)**:
every `Q`-Bloch mode `(V, S)` maps under `invFictitiousTransform` to a `(q, ω)`-Bloch wave
`(v, σ)` with `L`-periodic envelopes of `x - c t`. -/
theorem blochShearing_eq_main {k ρ : ℝ → ℝ} (hkc : Continuous k) (hρc : Continuous ρ)
    (hρ0 : ∀ t, ρ t ≠ 0) {c : ℝ} (hs : ∀ t, localSoundSpeed k ρ t ^ 2 ≠ c ^ 2) {L : ℝ}
    (hL : L ≠ 0) (hkper : Function.Periodic k L) (hρper : Function.Periodic ρ L)
    {Ω Q : ℂ} {V S : ℝ → ℂ} (hbloch : IsBlochEigenmode L Q V S) :
    let v := (invFictitiousTransform k ρ c Ω V S).1
    let σ := (invFictitiousTransform k ρ c Ω V S).2
    let q := shearedWavenumber k ρ L c Ω Q
    let ω := shearedFreq k ρ L c Ω Q
    let vEnv : ℝ → ℂ := fun y ↦ v y * Complex.exp (-Complex.I * q * y)
    let σEnv : ℝ → ℂ := fun y ↦ σ y * Complex.exp (-Complex.I * q * y)
    IsBlochEigenmode L q v σ ∧ Function.Periodic vEnv L ∧ Function.Periodic σEnv L ∧
      (∀ x t, progWaveAnsatz c Ω v x t =
        vEnv (x - c * t) * Complex.exp (Complex.I * (q * x - ω * t))) ∧
      (∀ x t, progWaveAnsatz c Ω σ x t =
        σEnv (x - c * t) * Complex.exp (Complex.I * (q * x - ω * t))) ∧
      (∀ x t, progWaveAnsatz c Ω v (x + L) t =
        Complex.exp (Complex.I * q * L) * progWaveAnsatz c Ω v x t) ∧
      (∀ x t, progWaveAnsatz c Ω σ (x + L) t =
        Complex.exp (Complex.I * q * L) * progWaveAnsatz c Ω σ x t) := by
  intro v σ q ω vEnv σEnv
  have hphase : ∀ y : ℝ, (phaseFactor k ρ c Ω (y + L))⁻¹ =
      Complex.exp (Complex.I * Ω * ((cellAvg L (fun t ↦
        c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)) : ℝ) : ℂ) * L) *
        (phaseFactor k ρ c Ω y)⁻¹ := fun y ↦ by
    rw [phaseFactor_apply, phaseFactor_apply, ← Complex.exp_neg, ← Complex.exp_neg,
      phaseIntegral_add_period hkc hρc hρ0 hs hL hkper hρper y, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hq_exp : Complex.exp (Complex.I * Q * L) *
      Complex.exp (Complex.I * Ω * ((cellAvg L (fun t ↦
        c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)) : ℝ) : ℂ) * L) =
      Complex.exp (Complex.I * q * L) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [q]; rw [shearedWavenumber_apply]; ring
  have hv_bloch : ∀ x : ℝ, v (x + L) = Complex.exp (Complex.I * q * L) * v x := fun x ↦ by
    dsimp only [v]; rw [invFictitiousTransform_fst, invFictitiousTransform_fst, hbloch.1 x,
      hbloch.2 x, hkper x, localSoundSpeed_apply, localSoundSpeed_apply, hkper x, hρper x,
      hphase x, ← hq_exp]; ring
  have hσ_bloch : ∀ x : ℝ, σ (x + L) = Complex.exp (Complex.I * q * L) * σ x := fun x ↦ by
    dsimp only [σ]; rw [invFictitiousTransform_snd, invFictitiousTransform_snd, hbloch.1 x,
      hbloch.2 x, hρper x, localSoundSpeed_apply, localSoundSpeed_apply, hkper x, hρper x,
      hphase x, ← hq_exp]; ring
  have hqc_sub_ω : q * (c : ℂ) - ω = -Ω := by
    dsimp only [q, ω]; rw [shearedWavenumber_apply, shearedFreq_apply]
    have hcell : (c * cellAvg L (fun t ↦ c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)) : ℂ) =
        (cellAvg L (fun t ↦ c ^ 2 / (localSoundSpeed k ρ t ^ 2 - c ^ 2)) : ℂ) := by
      exact_mod_cast (by
        rw [cellAvg_apply, cellAvg_apply, mul_left_comm, ← intervalIntegral.integral_const_mul]
        congr 1; exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
          ring) :
        c * cellAvg L (fun t ↦ c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)) =
          cellAvg L (fun t ↦ c ^ 2 / (localSoundSpeed k ρ t ^ 2 - c ^ 2)))
    linear_combination Ω * hcell
  refine ⟨⟨hv_bloch, hσ_bloch⟩, periodic_mul_exp_neg_of_bloch hv_bloch,
    periodic_mul_exp_neg_of_bloch hσ_bloch, ?_, ?_, ?_, ?_⟩
  · intro x t; dsimp only [vEnv]; rw [progWaveAnsatz_apply, mul_assoc (v (x - c * t)),
      ← Complex.exp_add]; congr 2; push_cast; linear_combination -Complex.I * (t : ℂ) * hqc_sub_ω
  · intro x t; dsimp only [σEnv]; rw [progWaveAnsatz_apply, mul_assoc (σ (x - c * t)),
      ← Complex.exp_add]; congr 2; push_cast; linear_combination -Complex.I * (t : ℂ) * hqc_sub_ω
  · intro x t; simp only [progWaveAnsatz_apply]
    rw [show x + L - c * t = (x - c * t) + L by ring, hv_bloch]; ring
  · intro x t; simp only [progWaveAnsatz_apply]
    rw [show x + L - c * t = (x - c * t) + L by ring, hσ_bloch]; ring

/-- **Real-`Q` spectral stability of negative fictitious media (`-k̄ > 0, -ρ̄ > 0`)**:
every nontrivial real-`Q` Bloch eigenmode of `V' = i Ω S / kF`, `S' = i Ω ρF V` has `Ω.im = 0`. -/
theorem real_bloch_stable_of_neg_fictitious {L : ℝ} (hL : 0 < L) {kF ρF : ℝ → ℝ}
    (hkFc : Continuous kF) (hρFc : Continuous ρF) (hkF : ∀ x, 0 < kF x) (hρF : ∀ x, 0 < ρF x)
    {Q : ℝ} {Ω : ℂ} {V S : ℝ → ℂ}
    (hV : ∀ x, HasDerivAt V (Complex.I * Ω * (S x / (kF x : ℂ))) x)
    (hS : ∀ x, HasDerivAt S (Complex.I * Ω * ((ρF x : ℂ) * V x)) x)
    (hbloch : IsBlochEigenmode L (Q : ℂ) V S) (hne : ∃ x : ℝ, V x ≠ 0 ∨ S x ≠ 0) :
    Ω.im = 0 := by
  by_cases hΩ0 : Ω = 0
  · simp [hΩ0]
  have hV_ne : ∃ x : ℝ, V x ≠ 0 := by
    by_contra hV0; push Not at hV0
    obtain ⟨x₀, hv | hs⟩ := hne
    · exact hv (hV0 x₀)
    · have hVd : deriv V x₀ = 0 := by rw [funext hV0]; simp
      rw [(hV x₀).deriv] at hVd
      exact hs ((div_eq_zero_iff.1 ((mul_eq_zero.1 hVd).resolve_left
        (mul_ne_zero Complex.I_ne_zero hΩ0))).resolve_right
          (Complex.ofReal_ne_zero.2 (hkF x₀).ne'))
  have hV_Icc : ∃ y ∈ Set.Icc (0 : ℝ) L, V y ≠ 0 := by
    obtain ⟨x, hx⟩ := hV_ne; let m : ℤ := ⌊x / L⌋; let y : ℝ := x - m • L
    have hy0 : 0 ≤ y := by
      have := (le_div_iff₀ hL).1 (Int.floor_le (x / L))
      dsimp only [y]; rw [zsmul_eq_mul]; linarith
    have hyL : y ≤ L := by
      have := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (x / L))
      dsimp only [y]; rw [zsmul_eq_mul]; linarith
    have hy_eq : V y * Complex.exp (-Complex.I * (Q : ℂ) * y) =
        V x * Complex.exp (-Complex.I * (Q : ℂ) * x) :=
      (periodic_mul_exp_neg_of_bloch hbloch.1).sub_zsmul_eq m
    refine ⟨y, ⟨hy0, hyL⟩, fun hy0' ↦ ?_⟩
    rw [hy0', zero_mul] at hy_eq; exact mul_ne_zero hx (Complex.exp_ne_zero _) hy_eq.symm
  have hV_cont : Continuous V := continuous_iff_continuousAt.2 fun x ↦ (hV x).continuousAt
  have hS_cont : Continuous S := continuous_iff_continuousAt.2 fun x ↦ (hS x).continuousAt
  have hVd_cont : Continuous (deriv V) := by
    rw [show deriv V = fun x ↦ Complex.I * Ω * (S x / (kF x : ℂ)) from funext fun x ↦
      (hV x).deriv]
    exact continuous_const.mul (hS_cont.div (Complex.continuous_ofReal.comp hkFc)
      fun x ↦ Complex.ofReal_ne_zero.2 (hkF x).ne')
  let W : ℝ → ℂ := fun x ↦ Complex.I * Ω * S x * starRingEnd ℂ (V x)
  let W' : ℝ → ℂ := fun x ↦
    -Ω ^ 2 * ((ρF x * Complex.normSq (V x) : ℝ) : ℂ) +
      ((kF x * Complex.normSq (deriv V x) : ℝ) : ℂ)
  have hW_deriv : ∀ x : ℝ, HasDerivAt W (W' x) x := fun x ↦ by
    have hVconj :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hV x).differentiableAt.hasDerivAt
    refine (((hS x).const_mul (Complex.I * Ω)).mul hVconj).congr_deriv ?_
    have hkFc' : (kF x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hkF x).ne'
    have hSigma : Complex.I * Ω * S x = (kF x : ℂ) * deriv V x := by
      rw [(hV x).deriv]; field_simp [hkFc']
    dsimp only [W']; rw [hSigma, Complex.ofReal_mul, Complex.ofReal_mul,
      ← Complex.mul_conj (deriv V x), ← Complex.mul_conj (V x)]
    calc Complex.I * Ω * (Complex.I * Ω * ((ρF x : ℂ) * V x)) * starRingEnd ℂ (V x) +
          (kF x : ℂ) * deriv V x * starRingEnd ℂ (deriv V x)
        = (Complex.I * Complex.I) * Ω ^ 2 * (ρF x : ℂ) * (V x * starRingEnd ℂ (V x)) +
            (kF x : ℂ) * (deriv V x * starRingEnd ℂ (deriv V x)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hW_per : W L = W 0 := by
    dsimp only [W]
    have hVL : V L = Complex.exp (Complex.I * (Q : ℂ) * L) * V 0 := by simpa using hbloch.1 0
    have hSL : S L = Complex.exp (Complex.I * (Q : ℂ) * L) * S 0 := by simpa using hbloch.2 0
    have hunit : Complex.exp (Complex.I * (Q : ℂ) * L) *
        starRingEnd ℂ (Complex.exp (Complex.I * (Q : ℂ) * L)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show Complex.I * (Q : ℂ) * (L : ℂ) = ((Q * L : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    rw [hVL, hSL, map_mul]
    calc Complex.I * Ω * (Complex.exp (Complex.I * (Q : ℂ) * L) * S 0) *
          (starRingEnd ℂ (Complex.exp (Complex.I * (Q : ℂ) * L)) * starRingEnd ℂ (V 0))
        = (Complex.exp (Complex.I * (Q : ℂ) * L) *
            starRingEnd ℂ (Complex.exp (Complex.I * (Q : ℂ) * L))) *
            (Complex.I * Ω * S 0 * starRingEnd ℂ (V 0)) := by ring
      _ = _ := by rw [hunit, one_mul]
  have hf1_cont := hρFc.mul (Complex.continuous_normSq.comp hV_cont)
  have hf2_cont := hkFc.mul (Complex.continuous_normSq.comp hVd_cont)
  have hint_zero : ∫ x in (0 : ℝ)..L, W' x = 0 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hW_deriv x)
      (((continuous_const.mul (Complex.continuous_ofReal.comp hf1_cont)).add
        (Complex.continuous_ofReal.comp hf2_cont)).intervalIntegrable 0 L)).trans
      (sub_eq_zero.2 hW_per)
  let I₁ : ℝ := ∫ x in (0 : ℝ)..L, ρF x * Complex.normSq (V x)
  let I₂ : ℝ := ∫ x in (0 : ℝ)..L, kF x * Complex.normSq (deriv V x)
  have hI_eq : -Ω ^ 2 * (I₁ : ℂ) + (I₂ : ℂ) = 0 := by
    have hcont1 : Continuous fun x ↦ -Ω ^ 2 * ((ρF x * Complex.normSq (V x) : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hf1_cont)
    have hcont2 : Continuous fun x ↦ ((kF x * Complex.normSq (deriv V x) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hf2_cont
    have hadd : ∫ x in (0 : ℝ)..L, W' x =
        (∫ x in (0 : ℝ)..L, -Ω ^ 2 * ((ρF x * Complex.normSq (V x) : ℝ) : ℂ)) +
          ∫ x in (0 : ℝ)..L, ((kF x * Complex.normSq (deriv V x) : ℝ) : ℂ) :=
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 L) (hcont2.intervalIntegrable 0 L)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal] at hadd
    exact hadd.symm.trans hint_zero
  have hI1_pos : 0 < I₁ := by
    obtain ⟨y, hy_mem, hy_ne⟩ := hV_Icc
    exact intervalIntegral.integral_pos hL hf1_cont.continuousOn
      (fun x _ ↦ mul_nonneg (hρF x).le (Complex.normSq_nonneg _))
      ⟨y, hy_mem, mul_pos (hρF y) (Complex.normSq_pos.2 hy_ne)⟩
  have hI2_nonneg : 0 ≤ I₂ := intervalIntegral.integral_nonneg hL.le fun x _ ↦
    mul_nonneg (hkF x).le (Complex.normSq_nonneg _)
  have hΩsq : Ω ^ 2 = ((I₂ / I₁ : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 hI1_pos.ne') (by linear_combination -hI_eq)
  have hre_sq : Ω.re ^ 2 - Ω.im ^ 2 = I₂ / I₁ := by
    simpa [pow_two, Complex.mul_re] using congrArg Complex.re hΩsq
  have him_sq : Ω.re * Ω.im = 0 := by
    have h := congrArg Complex.im hΩsq
    simp only [pow_two, Complex.mul_im, Complex.ofReal_im] at h; linarith
  by_contra him_ne
  have hre0 : Ω.re = 0 := (mul_eq_zero.1 him_sq).resolve_right him_ne
  rw [hre0, zero_pow (by norm_num), zero_sub] at hre_sq
  linarith [div_nonneg hI2_nonneg hI1_pos.le, sq_pos_iff.2 him_ne]

end BlochShearing

section InstabilityWitness

open scoped ContDiff

/-- Fictitious-medium stiffness magnitude `kF(x) = exp(-2 sin x) / (2 - cos x)`. -/
def instabFictStiff (x : ℝ) : ℝ := Real.exp (-2 * Real.sin x) / (2 - Real.cos x)

theorem instabFictStiff_def :
    instabFictStiff = fun x ↦ Real.exp (-2 * Real.sin x) / (2 - Real.cos x) := by rfl

@[simp, grind =] theorem instabFictStiff_apply (x : ℝ) :
    instabFictStiff x = Real.exp (-2 * Real.sin x) / (2 - Real.cos x) := by rfl

/-- Fictitious-medium mass density magnitude `ρF(x) = exp(-2 sin x) * (2 + cos x)`. -/
def instabFictDensity (x : ℝ) : ℝ := Real.exp (-2 * Real.sin x) * (2 + Real.cos x)

theorem instabFictDensity_def :
    instabFictDensity = fun x ↦ Real.exp (-2 * Real.sin x) * (2 + Real.cos x) := by rfl

@[simp, grind =] theorem instabFictDensity_apply (x : ℝ) :
    instabFictDensity x = Real.exp (-2 * Real.sin x) * (2 + Real.cos x) := by rfl

/-- Reconstructed local sound speed `s(c, x) = (√(sF(x)^2 + 4 c^2) - sF(x)) / 2`. -/
def instabModSpeed (c x : ℝ) : ℝ :=
  (Real.sqrt (localSoundSpeed instabFictStiff instabFictDensity x ^ 2 + 4 * c ^ 2) -
    localSoundSpeed instabFictStiff instabFictDensity x) / 2

theorem instabModSpeed_def (c : ℝ) :
    instabModSpeed c = fun x ↦
      (Real.sqrt (localSoundSpeed instabFictStiff instabFictDensity x ^ 2 + 4 * c ^ 2) -
        localSoundSpeed instabFictStiff instabFictDensity x) / 2 := by rfl

@[simp, grind =] theorem instabModSpeed_apply (c x : ℝ) :
    instabModSpeed c x =
      (Real.sqrt (localSoundSpeed instabFictStiff instabFictDensity x ^ 2 + 4 * c ^ 2) -
        localSoundSpeed instabFictStiff instabFictDensity x) / 2 := by rfl

/-- Modulated stiffness `k(c, x) = kF(x) s(c, x)^2 / (c^2 - s(c, x)^2)`. -/
def instabStiff (c x : ℝ) : ℝ :=
  instabFictStiff x * instabModSpeed c x ^ 2 / (c ^ 2 - instabModSpeed c x ^ 2)

theorem instabStiff_def (c : ℝ) :
    instabStiff c =
      fun x ↦ instabFictStiff x * instabModSpeed c x ^ 2 / (c ^ 2 - instabModSpeed c x ^ 2) := by
  rfl

@[simp, grind =] theorem instabStiff_apply (c x : ℝ) :
    instabStiff c x =
      instabFictStiff x * instabModSpeed c x ^ 2 / (c ^ 2 - instabModSpeed c x ^ 2) := by rfl

/-- Modulated density `ρ(c, x) = ρF(x) (c^2 - s(c, x)^2) / s(c, x)^2`. -/
def instabDensity (c x : ℝ) : ℝ :=
  instabFictDensity x * (c ^ 2 - instabModSpeed c x ^ 2) / instabModSpeed c x ^ 2

theorem instabDensity_def (c : ℝ) :
    instabDensity c =
      fun x ↦ instabFictDensity x * (c ^ 2 - instabModSpeed c x ^ 2) / instabModSpeed c x ^ 2 :=
  by rfl

@[simp, grind =] theorem instabDensity_apply (c x : ℝ) :
    instabDensity c x =
      instabFictDensity x * (c ^ 2 - instabModSpeed c x ^ 2) / instabModSpeed c x ^ 2 := by rfl

private theorem instabFictStiff_pos (x : ℝ) : 0 < instabFictStiff x :=
  div_pos (Real.exp_pos _) (by linarith [Real.cos_le_one x])

private theorem instabFictDensity_pos (x : ℝ) : 0 < instabFictDensity x :=
  mul_pos (Real.exp_pos _) (by linarith [Real.neg_one_le_cos x])

private theorem contDiff_instabFictStiff : ContDiff ℝ ∞ instabFictStiff := by
  rw [instabFictStiff_def]
  exact ((contDiff_const.mul Real.contDiff_sin).exp).div (contDiff_const.sub Real.contDiff_cos)
    fun x ↦ by linarith [Real.cos_le_one x]

private theorem contDiff_instabFictDensity : ContDiff ℝ ∞ instabFictDensity := by
  rw [instabFictDensity_def]
  exact ((contDiff_const.mul Real.contDiff_sin).exp).mul (contDiff_const.add Real.contDiff_cos)

private theorem inv_soundSpeed_instabFict (x : ℝ) :
    (localSoundSpeed instabFictStiff instabFictDensity x)⁻¹ = Real.sqrt (4 - Real.cos x ^ 2) := by
  rw [localSoundSpeed_apply, instabFictStiff_apply, instabFictDensity_apply]
  have hdiv : Real.exp (-2 * Real.sin x) / (2 - Real.cos x) /
      (Real.exp (-2 * Real.sin x) * (2 + Real.cos x)) = (4 - Real.cos x ^ 2)⁻¹ := by
    have h4 : 4 - Real.cos x ^ 2 ≠ 0 := by linarith [Real.cos_sq_le_one x]
    field_simp [(Real.exp_pos (-2 * Real.sin x)).ne',
      (by linarith [Real.cos_le_one x] : 2 - Real.cos x ≠ 0),
      (by linarith [Real.neg_one_le_cos x] : 2 + Real.cos x ≠ 0), h4]; ring
  rw [hdiv, Real.sqrt_inv, inv_inv]

private theorem soundSpeed_instabFict_pos (x : ℝ) :
    0 < localSoundSpeed instabFictStiff instabFictDensity x :=
  localSoundSpeed_pos (instabFictStiff_pos x) (instabFictDensity_pos x)

private theorem contDiff_soundSpeed_instabFict :
    ContDiff ℝ ∞ (localSoundSpeed instabFictStiff instabFictDensity) := by
  rw [localSoundSpeed_def]
  exact (contDiff_instabFictStiff.div contDiff_instabFictDensity
    fun x ↦ (instabFictDensity_pos x).ne').sqrt fun x ↦
      (div_pos (instabFictStiff_pos x) (instabFictDensity_pos x)).ne'

private theorem instabModSpeed_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < instabModSpeed c x := by
  let sF := localSoundSpeed instabFictStiff instabFictDensity x
  have hsF : 0 < sF := soundSpeed_instabFict_pos x
  have hsqrt : sF < Real.sqrt (sF ^ 2 + 4 * c ^ 2) := by
    have hlt : sF ^ 2 < sF ^ 2 + 4 * c ^ 2 := lt_add_of_pos_right (sF ^ 2) (by positivity)
    exact (Real.sqrt_sq hsF.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg sF) hlt)
  dsimp only [instabModSpeed]; linarith

private theorem instabModSpeed_lt {c : ℝ} (hc : 0 < c) (x : ℝ) : instabModSpeed c x < c := by
  let sF := localSoundSpeed instabFictStiff instabFictDensity x
  have hsF : 0 < sF := soundSpeed_instabFict_pos x
  have hsqrt : Real.sqrt (sF ^ 2 + 4 * c ^ 2) < sF + 2 * c := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  dsimp only [instabModSpeed]; linarith

private theorem sq_sub_instabModSpeed_sq (c x : ℝ) :
    c ^ 2 - instabModSpeed c x ^ 2 =
      localSoundSpeed instabFictStiff instabFictDensity x * instabModSpeed c x := by
  let sF := localSoundSpeed instabFictStiff instabFictDensity x
  have hsq : Real.sqrt (sF ^ 2 + 4 * c ^ 2) ^ 2 = sF ^ 2 + 4 * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  dsimp only [instabModSpeed]; linear_combination -(1 / 4 : ℝ) * hsq

private theorem inv_instabModSpeed_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    c / (c ^ 2 - instabModSpeed c x ^ 2) =
      (Real.sqrt (localSoundSpeed instabFictStiff instabFictDensity x ^ 2 + 4 * c ^ 2) +
        localSoundSpeed instabFictStiff instabFictDensity x) /
        (2 * c * localSoundSpeed instabFictStiff instabFictDensity x) := by
  let sF := localSoundSpeed instabFictStiff instabFictDensity x
  have hsF_pos : 0 < sF := soundSpeed_instabFict_pos x
  have hsq : Real.sqrt (sF ^ 2 + 4 * c ^ 2) ^ 2 = sF ^ 2 + 4 * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsub_ne : Real.sqrt (sF ^ 2 + 4 * c ^ 2) - sF ≠ 0 := by
    have := instabModSpeed_pos hc x; dsimp only [instabModSpeed] at this; linarith
  rw [sq_sub_instabModSpeed_sq c x]; dsimp only [instabModSpeed]
  rw [div_eq_div_iff (mul_ne_zero hsF_pos.ne' (div_ne_zero hsub_ne two_ne_zero)) (by positivity)]
  linear_combination -(sF / 2) * hsq

private theorem instabStiff_props {c : ℝ} (hc : 0 < c) :
    (∀ x, 0 < instabStiff c x) ∧ (∀ x, 0 < instabDensity c x) ∧
    ContDiff ℝ ∞ (instabStiff c) ∧ ContDiff ℝ ∞ (instabDensity c) ∧
    Function.Periodic (instabStiff c) (2 * Real.pi) ∧
    Function.Periodic (instabDensity c) (2 * Real.pi) ∧
    (∀ x, localSoundSpeed (instabStiff c) (instabDensity c) x = instabModSpeed c x) ∧
    (∀ x, fictitiousStiff (instabStiff c) (instabDensity c) c x = -instabFictStiff x) ∧
    (∀ x, fictitiousDensity (instabStiff c) (instabDensity c) c x = -instabFictDensity x) := by
  have hs_pos := instabModSpeed_pos hc
  have hdiff_pos : ∀ x, 0 < c ^ 2 - instabModSpeed c x ^ 2 := fun x ↦ by
    nlinarith [hs_pos x, instabModSpeed_lt hc x]
  have hcd_s : ContDiff ℝ ∞ (instabModSpeed c) := by
    rw [instabModSpeed_def]
    exact ((((contDiff_soundSpeed_instabFict.pow 2).add contDiff_const).sqrt fun x ↦ by
      positivity).sub contDiff_soundSpeed_instabFict).div_const 2
  have hcd_k : ContDiff ℝ ∞ (instabStiff c) := by
    rw [instabStiff_def]
    exact (contDiff_instabFictStiff.mul (hcd_s.pow 2)).div (contDiff_const.sub (hcd_s.pow 2))
      fun x ↦ (hdiff_pos x).ne'
  have hcd_ρ : ContDiff ℝ ∞ (instabDensity c) := by
    rw [instabDensity_def]
    exact (contDiff_instabFictDensity.mul (contDiff_const.sub (hcd_s.pow 2))).div (hcd_s.pow 2)
      fun x ↦ (sq_pos_of_pos (hs_pos x)).ne'
  have hper_k : Function.Periodic instabFictStiff (2 * Real.pi) := fun x ↦ by
    simp [instabFictStiff_apply, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hper_ρ : Function.Periodic instabFictDensity (2 * Real.pi) := fun x ↦ by
    simp [instabFictDensity_apply, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hper_s : Function.Periodic (instabModSpeed c) (2 * Real.pi) := fun x ↦ by
    simp [instabModSpeed_apply, localSoundSpeed_apply]
  have hspeed : ∀ x, localSoundSpeed (instabStiff c) (instabDensity c) x =
      instabModSpeed c x := fun x ↦ by
    have hdiv : instabStiff c x / instabDensity c x = instabModSpeed c x ^ 2 := by
      have hkF_eq : instabFictStiff x =
          localSoundSpeed instabFictStiff instabFictDensity x ^ 2 * instabFictDensity x := by
        rw [sq_localSoundSpeed (instabFictStiff_pos x).le (instabFictDensity_pos x),
          div_mul_cancel₀ _ (instabFictDensity_pos x).ne']
      have hρF0 : instabFictDensity x ≠ 0 := (instabFictDensity_pos x).ne'
      have hsF0 : localSoundSpeed instabFictStiff instabFictDensity x ≠ 0 :=
        (soundSpeed_instabFict_pos x).ne'
      have hs0 : instabModSpeed c x ≠ 0 := (hs_pos x).ne'
      have hden_ne : instabDensity c x ≠ 0 := by
        rw [instabDensity_apply]
        exact div_ne_zero (mul_ne_zero hρF0 (hdiff_pos x).ne') (pow_ne_zero 2 hs0)
      rw [div_eq_iff hden_ne, instabStiff_apply, instabDensity_apply,
        sq_sub_instabModSpeed_sq c x, hkF_eq, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hs0),
        div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hsF0 hs0)]
      ring
    rw [localSoundSpeed_apply, hdiv, Real.sqrt_sq (hs_pos x).le]
  refine ⟨fun x ↦ div_pos (mul_pos (instabFictStiff_pos x) (sq_pos_of_pos (hs_pos x)))
      (hdiff_pos x),
    fun x ↦ div_pos (mul_pos (instabFictDensity_pos x) (hdiff_pos x)) (sq_pos_of_pos (hs_pos x)),
    hcd_k, hcd_ρ, fun x ↦ by simp only [instabStiff_apply, hper_k x, hper_s x],
    fun x ↦ by simp only [instabDensity_apply, hper_ρ x, hper_s x], hspeed, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [fictitiousStiff_apply, hspeed x, instabStiff_apply,
      div_eq_iff (sq_pos_of_pos (hs_pos x)).ne', div_mul_eq_mul_div,
      div_eq_iff (hdiff_pos x).ne']
    ring
  · rw [fictitiousDensity_apply, hspeed x, instabDensity_apply,
      div_eq_iff (sub_ne_zero.2 (by linarith [hdiff_pos x] : instabModSpeed c x ^ 2 ≠ c ^ 2)),
      div_mul_cancel₀ _ (sq_pos_of_pos (hs_pos x)).ne']
    ring

private theorem instab_c_exists :
    ∃ c ∈ Set.Icc (1 / 4 : ℝ) 16,
      cellAvg (2 * Real.pi)
        (fun x ↦ c / (localSoundSpeed (instabStiff c) (instabDensity c) x ^ 2 - c ^ 2)) = -2 := by
  let sF : ℝ → ℝ := localSoundSpeed instabFictStiff instabFictDensity
  let g : ℝ → ℝ := fun c ↦ cellAvg (2 * Real.pi) (fun x ↦
    (Real.sqrt (sF x ^ 2 + 4 * c ^ 2) + sF x) / (2 * max c (1 / 4) * sF x))
  have hsF_c : Continuous sF := contDiff_soundSpeed_instabFict.continuous
  have hg_cont : Continuous g := by
    rw [show g = fun c ↦ (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.sqrt (sF x ^ 2 + 4 * c ^ 2) + sF x) / (2 * max c (1 / 4) * sF x) from
      funext fun c ↦ by simp [g, cellAvg_apply]]
    have hnum : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (sF p.2 ^ 2 + 4 * p.1 ^ 2) + sF p.2 :=
      (((hsF_c.comp continuous_snd).pow 2).fun_add
        (continuous_const.fun_mul (continuous_fst.pow 2))).sqrt.fun_add
          (hsF_c.comp continuous_snd)
    have hden : Continuous fun p : ℝ × ℝ ↦ 2 * max p.1 (1 / 4) * sF p.2 :=
      (continuous_const.mul (continuous_fst.max continuous_const)).mul (hsF_c.comp continuous_snd)
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hnum.div hden fun p ↦ mul_ne_zero (mul_ne_zero (by norm_num)
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_right p.1 _)).ne')
          (soundSpeed_instabFict_pos p.2).ne') 0 (2 * Real.pi))
  have hg_eq : ∀ c ∈ Set.Icc (1 / 4 : ℝ) 16,
      g c = -cellAvg (2 * Real.pi)
        (fun x ↦ c / (localSoundSpeed (instabStiff c) (instabDensity c) x ^ 2 - c ^ 2)) := by
    intro c hc; have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) hc.1
    have hsp := (instabStiff_props hc_pos).2.2.2.2.2.2.1
    dsimp only [g]; rw [cellAvg_apply, cellAvg_apply, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
    rw [max_eq_left hc.1, hsp x,
      show instabModSpeed c x ^ 2 - c ^ 2 = -(c ^ 2 - instabModSpeed c x ^ 2) by ring,
      div_neg, neg_neg, ← inv_instabModSpeed_mul hc_pos x]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hc_int : ∀ c : ℝ, Continuous (fun x : ℝ ↦
      (Real.sqrt (sF x ^ 2 + 4 * c ^ 2) + sF x) / (2 * max c (1 / 4) * sF x)) := fun c ↦
    (((hsF_c.pow 2).add continuous_const).sqrt.add hsF_c).div (continuous_const.mul hsF_c)
      fun x ↦ mul_ne_zero (mul_ne_zero (by norm_num)
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_right c _)).ne')
        (soundSpeed_instabFict_pos x).ne'
  have hg_low : 2 ≤ g (1 / 4) := by
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (4 : ℝ) ≤
        (Real.sqrt (sF x ^ 2 + 4 * (1 / 4) ^ 2) + sF x) / (2 * max (1 / 4) (1 / 4) * sF x) :=
      fun x _ ↦ by
        have hsF_pos : 0 < sF x := soundSpeed_instabFict_pos x
        have hle' : sF x ^ 2 ≤ sF x ^ 2 + 4 * (1 / 4) ^ 2 :=
          le_add_of_nonneg_right (by positivity)
        have hsqrt : sF x ≤ Real.sqrt (sF x ^ 2 + 4 * (1 / 4) ^ 2) :=
          (Real.sqrt_sq hsF_pos.le).symm.trans_le (Real.sqrt_le_sqrt hle')
        rw [max_self, le_div_iff₀ (by positivity)]; linarith
    have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      intervalIntegrable_const ((hc_int (1 / 4)).intervalIntegrable 0 (2 * Real.pi)) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have hcell : (4 : ℝ) ≤ g (1 / 4) := by
      dsimp only [g]; rw [cellAvg_apply]
      have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul] at hmul
    linarith
  have hg_high : g 16 ≤ 2 := by
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (Real.sqrt (sF x ^ 2 + 4 * 16 ^ 2) + sF x) / (2 * max 16 (1 / 4) * sF x) ≤
          (1 / 16 : ℝ) + (2 - (1 / 4 : ℝ) * Real.cos x ^ 2) := fun x _ ↦ by
      have hsF_pos : 0 < sF x := soundSpeed_instabFict_pos x
      have hsqrt : Real.sqrt (sF x ^ 2 + 4 * 16 ^ 2) ≤ sF x + 32 := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      have h1 : (Real.sqrt (sF x ^ 2 + 4 * 16 ^ 2) + sF x) / (2 * 16 * sF x) ≤
          (sF x + 32 + sF x) / (2 * 16 * sF x) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : (sF x + 32 + sF x) / (2 * 16 * sF x) = 1 / 16 + (sF x)⁻¹ := by
        field_simp [hsF_pos.ne']; ring
      have hinv_le : (sF x)⁻¹ ≤ 2 - (1 / 4 : ℝ) * Real.cos x ^ 2 := by
        rw [inv_soundSpeed_instabFict x, Real.sqrt_le_iff]
        refine ⟨by linarith [Real.cos_sq_le_one x], ?_⟩
        have hcos4 : 0 ≤ (1 / 16 : ℝ) * Real.cos x ^ 4 := by positivity
        linarith [show (2 - (1 / 4 : ℝ) * Real.cos x ^ 2) ^ 2 =
          4 - Real.cos x ^ 2 + (1 / 16) * Real.cos x ^ 4 by ring]
      rw [max_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 16)]; linarith
    have hc2 : Continuous (fun x : ℝ ↦ (1 / 16 : ℝ) + (2 - (1 / 4 : ℝ) * Real.cos x ^ 2)) :=
      continuous_const.fun_add (continuous_const.fun_sub
        (continuous_const.fun_mul (Real.continuous_cos.pow 2)))
    have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((hc_int 16).intervalIntegrable 0 (2 * Real.pi))
      (hc2.intervalIntegrable 0 (2 * Real.pi)) hpt
    have hrhs : cellAvg (2 * Real.pi)
        (fun x : ℝ ↦ (1 / 16 : ℝ) + (2 - (1 / 4 : ℝ) * Real.cos x ^ 2)) = 31 / 16 := by
      have hcos_int : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
        rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]; ring
      have hsub_int : IntervalIntegrable (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.cos x ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * Real.pi)
      rw [cellAvg_apply, show (fun x : ℝ ↦ (1 / 16 : ℝ) + (2 - (1 / 4 : ℝ) * Real.cos x ^ 2)) =
          fun x ↦ (33 / 16 : ℝ) - (1 / 4 : ℝ) * Real.cos x ^ 2 by funext x; ring,
        intervalIntegral.integral_sub intervalIntegrable_const hsub_int,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos_int]
      simp only [sub_zero, smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring
    have hgle : g 16 ≤ 31 / 16 := by
      rw [← hrhs]; dsimp only [g]; rw [cellAvg_apply, cellAvg_apply]
      exact mul_le_mul_of_nonneg_left hint (by positivity)
    linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 16)
    hg_cont.continuousOn ⟨hg_high, hg_low⟩
  exact ⟨c, hc_mem, by linarith [(hg_eq c hc_mem).symm.trans hc_eq]⟩

/-- **Complex-`(Q, Ω)` instability witness (`main.tex`, lines 652--653)**:
there exist smooth `C^∞` `2π`-periodic positive `(k, ρ)` and `c ∈ [1/4, 16]` (`s(x) < c`, so
`-k̄ > 0, -ρ̄ > 0`) such that the fictitious medium is real-`Q` stable yet admits complex
`(Q, Ω) = (2i, i)` with `q = 0 ∈ ℝ` and `ω = i` (`ω.im = 1 > 0`). -/
theorem exists_stable_fictitious_unstable_modulated :
    ∃ (c : ℝ) (k ρ : ℝ → ℝ) (Ω Q : ℂ) (V S : ℝ → ℂ),
      c ∈ Set.Icc (1 / 4 : ℝ) 16 ∧ (∀ x, 0 < k x) ∧ (∀ x, 0 < ρ x) ∧
      ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ ρ ∧
      Function.Periodic k (2 * Real.pi) ∧ Function.Periodic ρ (2 * Real.pi) ∧
      (∀ x, localSoundSpeed k ρ x < c) ∧
      (∀ x, fictitiousStiff k ρ c x < 0) ∧ (∀ x, fictitiousDensity k ρ c x < 0) ∧
      (∀ (Q' : ℝ) (Ω' : ℂ) (V' S' : ℝ → ℂ),
        IsFictitiousSol k ρ c Ω' V' S' → IsBlochEigenmode (2 * Real.pi) (Q' : ℂ) V' S' →
        (∃ x, V' x ≠ 0 ∨ S' x ≠ 0) → Ω'.im = 0) ∧
      IsFictitiousSol k ρ c Ω V S ∧ IsBlochEigenmode (2 * Real.pi) Q V S ∧
      V 0 = 1 ∧ S 0 = 1 ∧
      shearedWavenumber k ρ (2 * Real.pi) c Ω Q = 0 ∧
      shearedFreq k ρ (2 * Real.pi) c Ω Q = Complex.I := by
  obtain ⟨c, hc_mem, havg⟩ := instab_c_exists
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) hc_mem.1
  have hprops := instabStiff_props hc_pos
  let k := instabStiff c; let ρ := instabDensity c
  let Ω : ℂ := Complex.I; let Q : ℂ := 2 * Complex.I
  let V : ℝ → ℂ := fun x ↦ ((Real.exp (Real.sin x - 2 * x) : ℝ) : ℂ)
  let S : ℝ → ℂ := fun x ↦ ((Real.exp (-Real.sin x - 2 * x) : ℝ) : ℂ)
  have hstab : ∀ (Q' : ℝ) (Ω' : ℂ) (V' S' : ℝ → ℂ),
      IsFictitiousSol k ρ c Ω' V' S' → IsBlochEigenmode (2 * Real.pi) (Q' : ℂ) V' S' →
      (∃ x, V' x ≠ 0 ∨ S' x ≠ 0) → Ω'.im = 0 := fun Q' Ω' V' S' hsol hbloch hne ↦
    real_bloch_stable_of_neg_fictitious (by positivity : (0 : ℝ) < 2 * Real.pi)
      contDiff_instabFictStiff.continuous contDiff_instabFictDensity.continuous
      instabFictStiff_pos instabFictDensity_pos
      (fun x ↦ (((isFictitiousSol_iff k ρ c Ω' V' S').1 hsol x).1).congr_deriv
        (by rw [hprops.2.2.2.2.2.2.2.1 x, Complex.ofReal_neg]; ring))
      (fun x ↦ (((isFictitiousSol_iff k ρ c Ω' V' S').1 hsol x).2).congr_deriv
        (by rw [hprops.2.2.2.2.2.2.2.2 x, Complex.ofReal_neg]; ring))
      hbloch hne
  have hI2 : -Complex.I * Ω = (1 : ℂ) := by dsimp only [Ω]; rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hV_sol : ∀ x, HasDerivAt V (-Complex.I * Ω * (S x / (fictitiousStiff k ρ c x : ℂ))) x :=
    fun x ↦ by
      refine ((((Real.hasDerivAt_sin x).fun_sub
        (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))).exp).ofReal_comp).congr_deriv ?_
      rw [hprops.2.2.2.2.2.2.2.1 x, hI2, one_mul, Complex.ofReal_neg]
      have he : Real.exp (Real.sin x - 2 * x) =
          Real.exp (-Real.sin x - 2 * x) / Real.exp (-2 * Real.sin x) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hec : (Real.exp (-2 * Real.sin x) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
      have hcosc : (2 - (Real.cos x : ℂ)) ≠ 0 := by
        exact_mod_cast (by linarith [Real.cos_le_one x] : (2 - Real.cos x : ℝ) ≠ 0)
      dsimp only [S]; rw [instabFictStiff_apply, he]; push_cast; field_simp [hec, hcosc]; ring
  have hS_sol : ∀ x, HasDerivAt S (-Complex.I * Ω * ((fictitiousDensity k ρ c x : ℂ) * V x)) x :=
    fun x ↦ by
      refine ((((Real.hasDerivAt_sin x).fun_neg.fun_sub
        (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))).exp).ofReal_comp).congr_deriv ?_
      rw [hprops.2.2.2.2.2.2.2.2 x, hI2, one_mul, Complex.ofReal_neg]
      have he : Real.exp (-Real.sin x - 2 * x) =
          Real.exp (-2 * Real.sin x) * Real.exp (Real.sin x - 2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [V]; rw [instabFictDensity_apply, he]; push_cast; ring
  have hbloch : IsBlochEigenmode (2 * Real.pi) Q V S := by
    have hexpQ : Complex.exp (Complex.I * Q * ((2 * Real.pi : ℝ) : ℂ)) =
        ((Real.exp (-(4 * Real.pi)) : ℝ) : ℂ) := by
      rw [show Complex.I * Q * ((2 * Real.pi : ℝ) : ℂ) = ((-(4 * Real.pi) : ℝ) : ℂ) by
        dsimp only [Q]; calc Complex.I * (2 * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)
            = 4 * (Complex.I * Complex.I) * (Real.pi : ℂ) := by push_cast; ring
          _ = _ := by rw [Complex.I_mul_I]; push_cast; ring, Complex.ofReal_exp]
    rw [isBlochEigenmode_iff, hexpQ]; constructor <;> intro x <;>
      · dsimp only [V, S]; rw [← Complex.ofReal_mul, ← Real.exp_add, Real.sin_add_two_pi]
        congr 2; ring
  have hq0 : shearedWavenumber k ρ (2 * Real.pi) c Ω Q = 0 := by
    rw [shearedWavenumber_apply, havg]; dsimp only [Ω, Q]; push_cast; ring
  have hωI : shearedFreq k ρ (2 * Real.pi) c Ω Q = Complex.I := by
    rw [shearedFreq_apply]
    have hcell : cellAvg (2 * Real.pi) (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
        -2 * c := by
      change cellAvg (2 * Real.pi) (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) = -2 at havg
      rw [cellAvg_apply] at havg ⊢
      have hmul : ∀ x, c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) =
          c * (c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := fun x ↦ by ring
      calc (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
            c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)
          = c * ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
              c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
              simp_rw [hmul, intervalIntegral.integral_const_mul]; ring
        _ = -2 * c := by rw [havg]; ring
    rw [hcell]; dsimp only [Ω, Q]; push_cast; ring
  refine ⟨c, k, ρ, Ω, Q, V, S, hc_mem, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
    hprops.2.2.2.2.1, hprops.2.2.2.2.2.1,
    fun x ↦ hprops.2.2.2.2.2.2.1 x ▸ instabModSpeed_lt hc_pos x,
    fun x ↦ by rw [hprops.2.2.2.2.2.2.2.1 x]; linarith [instabFictStiff_pos x],
    fun x ↦ by rw [hprops.2.2.2.2.2.2.2.2 x]; linarith [instabFictDensity_pos x],
    hstab, (isFictitiousSol_iff k ρ c Ω V S).2 fun x ↦ ⟨hV_sol x, hS_sol x⟩, hbloch, by simp [V],
    by simp [S], hq0, hωI⟩

end InstabilityWitness

section Erratum2b

/-- **Fictitious wave speed formula (`Erratum 2b`, `main.tex:650`)**:
whenever `0 < k x`, `0 < ρ x`, and `s(x)^2 ≠ c^2`, `√(k̄(x) / ρ̄(x)) = |s(x)^2 - c^2| / s(x)`. -/
theorem sqrt_fictitiousStiff_div_fictitiousDensity {k ρ : ℝ → ℝ} {c x : ℝ}
    (hk : 0 < k x) (hρ : 0 < ρ x) (hne : localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) :
    Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) =
      |localSoundSpeed k ρ x ^ 2 - c ^ 2| / localSoundSpeed k ρ x := by
  let s := localSoundSpeed k ρ x
  have hs : 0 < s := localSoundSpeed_pos hk hρ
  have hs2 : s ^ 2 = k x / ρ x := sq_localSoundSpeed hk.le hρ
  have hd : s ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.2 hne
  have hdiv : fictitiousStiff k ρ c x / fictitiousDensity k ρ c x =
      ((s ^ 2 - c ^ 2) / s) ^ 2 := by
    rw [fictitiousStiff_apply, fictitiousDensity_apply]
    change (k x * (s ^ 2 - c ^ 2) / s ^ 2) / (ρ x * s ^ 2 / (s ^ 2 - c ^ 2)) =
      ((s ^ 2 - c ^ 2) / s) ^ 2
    have h1 : (k x * (s ^ 2 - c ^ 2) / s ^ 2) / (ρ x * s ^ 2 / (s ^ 2 - c ^ 2)) =
        (k x / ρ x) * ((s ^ 2 - c ^ 2) ^ 2 / s ^ 4) := by field_simp [hρ.ne', hs.ne', hd]
    rw [h1, ← hs2]; field_simp [hs.ne']
  rw [hdiv, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hs]

/-- **Subsonic fictitious wave speed and impedance invariance (`main.tex:650`)**:
when `0 < k x`, `0 < ρ x`, and `|c| < s(x)`, `√(k̄(x) / ρ̄(x)) = s(x) - c^2 / s(x)` and
`ρ̄(x) * √(k̄(x) / ρ̄(x)) = z(x)`. -/
theorem sqrt_fictitiousStiff_div_fictitiousDensity_subsonic {k ρ : ℝ → ℝ} {c x : ℝ}
    (hk : 0 < k x) (hρ : 0 < ρ x) (hsub : |c| < localSoundSpeed k ρ x) :
    Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) =
        localSoundSpeed k ρ x - c ^ 2 / localSoundSpeed k ρ x ∧
      fictitiousDensity k ρ c x *
          Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) =
        localImpedance k ρ x := by
  let s := localSoundSpeed k ρ x
  have hs : 0 < s := localSoundSpeed_pos hk hρ
  have hc2 : c ^ 2 < s ^ 2 := by
    dsimp only [s]; simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg c]) hsub
  have hne : s ^ 2 ≠ c ^ 2 := hc2.ne'
  have hsqrt : Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) =
      s - c ^ 2 / s := by
    rw [sqrt_fictitiousStiff_div_fictitiousDensity hk hρ hne]
    dsimp only [s] at hc2 ⊢; rw [abs_of_pos (sub_pos.2 hc2)]; field_simp [hs.ne']
  refine ⟨hsqrt, ?_⟩
  rw [hsqrt, fictitiousDensity_apply, localImpedance_apply]
  change (ρ x * s ^ 2 / (s ^ 2 - c ^ 2)) * (s - c ^ 2 / s) = ρ x * s
  field_simp [hs.ne', sub_ne_zero.2 hne]

/-- **Erratum 2b (`main.tex`, line 650)**: on constant `k ≡ 1`, `ρ ≡ 1`, `c = 2` (supersonic
`|c| > s = 1`), `√(k̄ / ρ̄) = 3 ≠ -3 = s - c^2 / s` and `ρ̄ √(k̄ / ρ̄) = -1 ≠ 1 = z`. -/
theorem erratum2b_counterexample :
    let k : ℝ → ℝ := fun _ ↦ 1
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ := 2
    let x : ℝ := 0
    localSoundSpeed k ρ x = 1 ∧ fictitiousStiff k ρ c x = -3 ∧
      fictitiousDensity k ρ c x = -(1 / 3) ∧
      Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) = 3 ∧
      localSoundSpeed k ρ x - c ^ 2 / localSoundSpeed k ρ x = -3 ∧
      Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) ≠
        localSoundSpeed k ρ x - c ^ 2 / localSoundSpeed k ρ x ∧
      fictitiousDensity k ρ c x *
          Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) = -1 ∧
      localImpedance k ρ x = 1 ∧
      fictitiousDensity k ρ c x *
          Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) ≠
        localImpedance k ρ x := by
  intro k ρ c x
  have hs : localSoundSpeed k ρ x = 1 := by simp [k, ρ, localSoundSpeed_apply]
  have hkbar : fictitiousStiff k ρ c x = -3 := by rw [fictitiousStiff_apply, hs]; norm_num [k, c]
  have hρbar : fictitiousDensity k ρ c x = -(1 / 3) := by
    rw [fictitiousDensity_apply, hs]; norm_num [ρ, c]
  have hsqrt : Real.sqrt (fictitiousStiff k ρ c x / fictitiousDensity k ρ c x) = 3 := by
    rw [hkbar, hρbar, show (-3 : ℝ) / -(1 / 3 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hz : localImpedance k ρ x = 1 := by rw [localImpedance_apply, hs]; norm_num [ρ]
  refine ⟨hs, hkbar, hρbar, hsqrt, ?_, ?_, ?_, hz, ?_⟩
  · rw [hs]; norm_num [c]
  · rw [hsqrt, hs]; norm_num [c]
  · rw [hsqrt, hρbar]; norm_num
  · rw [hsqrt, hρbar, hz]; norm_num

end Erratum2b

end

end Papers.arxiv_2211_06294
