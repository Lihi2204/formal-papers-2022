module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12476.Defs
public import Papers.arxiv_2212_12476.ConstVolSubalgebra1
public import Papers.arxiv_2212_12476.ConstVolSubalgebras23
public import Papers.arxiv_2212_12476.ConstVolSubalgebras45
public import Papers.arxiv_2212_12476.RecipNonzeroWhittaker
public import Papers.arxiv_2212_12476.RecipNonzeroEuler23
public import Papers.arxiv_2212_12476.RecipNonzeroSubalgebra4
public import Papers.arxiv_2212_12476.RecipNonzeroSubalgebras56
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind

import Papers.arxiv_2212_12476.ReductionCalculus
import Papers.arxiv_2212_12476.RecipNonzeroAlgebra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Disproofs: Subsections 2.1 and 2.2

Explicit standard-Lean-axioms counterexamples (`0` sorrys, `0` extra axioms) refuting the 12
printed discrepancies in Subsections 2.1 (`f = f₀`) and 2.2 (`f = k / (y - m)`, `g ≠ 0`) of
L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton
equation for European options* (`arXiv:2212.12476v1`), under all standing parameter and domain
hypotheses (`|ρ| < 1`, `f₀ ≠ 0`, `k ≠ 0`, `β ≠ 0`, `g ≠ 0`, `0 < x`, `m < y`, nonneg discriminants).

## Main declarations

- Erratum 1 (`main.tex:231`): `constVolPaperOde1`, `erratum1_constVol_ode1_missing_f0`.
- Erratum 2 (`main.tex:266`): `erratum2_constVol_subalgebra3_sign`.
- Erratum 3 (`main.tex:314`): `constVolPaperOde4`, `erratum3_constVol_ode4_constant_term`.
- Erratum 4 (`main.tex:337-345`): `constVolPaperPsi5`, `constVolPaperPhi5`, `constVolPaperAnsatz5`,
  `constVolPot5_eq_paperPsi5_add_paperPhi5_div`, `erratum4_constVol_ansatz5_phi_denom`.
- Erratum 5 (`main.tex:353`): `constVolPaperClosedSol5`, `erratum5_constVol_sol5_missing_t`.
- Erratum 6 (`main.tex:388`): `recipNonzeroPaperX4X5Bracket`,
  `erratum6_recipNonzero_bracket_X4_X5`.
- Erratum 7 (`main.tex:412`): `recipNonzeroPaperWhittakerSol`,
  `erratum7_recipNonzero_whittaker_gamma`.
- Erratum 8 (`main.tex:432`): `recipNonzeroPaperOde2`, `erratum8_recipNonzero_ode2_rg`.
- Erratum 9 (`main.tex:450`): `recipNonzeroPaperOde3`, `erratum9_recipNonzero_ode3_b_sub_one`.
- Erratum 10 (`main.tex:479`): `recipNonzeroPaperBesselSol`,
  `erratum10_recipNonzero_bessel_order`.
- Erratum 11 (`main.tex:495`): `recipNonzeroPaperOde5`, `erratum11_recipNonzero_ode5_g_sub_4r`.
- Erratum 12 (`main.tex:519`): `recipNonzeroPaperOde6`, `erratum12_recipNonzero_ode6_factor`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

/-! ### Erratum 1 (`main.tex:231`): 2.1.1 ODE omits `f₀` on `w` -/

/-- Literal printed ODE in Subsection 2.1.1 (`main.tex:229-231`), omitting the factor `f₀` on
the `w` term. -/
@[expose] noncomputable def constVolPaperOde1 (r ρ m mu alpha beta f₀ k₁ k₂ : ℝ)
    (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  beta ^ 2 * f₀ * deriv (deriv w) y +
    2 * (ρ * beta * f₀ ^ 2 * k₂ + alpha * (m - y) * f₀ + beta * ρ * (r - mu)) * deriv w y +
    ((k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r) + 2 * k₁) * w y

lemma constVolPaperOde1_def (r ρ m mu alpha beta f₀ k₁ k₂ : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    constVolPaperOde1 r ρ m mu alpha beta f₀ k₁ k₂ w y =
      beta ^ 2 * f₀ * deriv (deriv w) y +
        2 * (ρ * beta * f₀ ^ 2 * k₂ + alpha * (m - y) * f₀ + beta * ρ * (r - mu)) * deriv w y +
        ((k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r) + 2 * k₁) * w y := rfl

/-- **Erratum 1** (`main.tex:231`): `constVolPaperOde1` omits `f₀` on `w`: at `f₀ = 2`,
`k₁ = 3, w = id` satisfies `constVolPaperOde1 = 0` everywhere while `bsmPde ≠ 0`; conversely,
`k₁ = 2, w = id` solves `bsmPde = 0` everywhere while `constVolPaperOde1 ... 1 = -2 ≠ 0`. -/
theorem erratum1_constVol_ode1_missing_f0 :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 1
    let alpha : ℝ := 1; let beta : ℝ := 1; let f₀ : ℝ := 2; let k₂ : ℝ := 0
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ alpha ≠ 0 ∧ beta ≠ 0 ∧ f₀ ≠ 0 ∧
      (z, (0 : ℝ)) ∈ bsmGeneralDomain (fun _ ↦ f₀) ∧
      (∀ y : ℝ, constVolPaperOde1 r ρ m mu alpha beta f₀ 3 k₂ id y = 0) ∧
      constVolReducedOde1 r ρ m mu alpha beta f₀ 3 k₂ id (z 1) ≠ 0 ∧
      bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (jet3Ext (constVolAnsatz1 3 k₂ id) z) ≠ 0 ∧
      (∀ q : Fin 3 → ℝ, 0 < q 0 →
        bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (jet3Ext (constVolAnsatz1 2 k₂ id) q) = 0) ∧
      constVolPaperOde1 r ρ m mu alpha beta f₀ 2 k₂ id (z 1) = -2 := by
  intro r ρ m mu alpha beta f₀ k₂ z
  have hd1 : ∀ y : ℝ, deriv (id : ℝ → ℝ) y = 1 := fun y ↦ congrFun deriv_id'' y
  have hd2 : ∀ y : ℝ, deriv (deriv (id : ℝ → ℝ)) y = 0 := fun y ↦ by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext hd1, deriv_const]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp [z, f₀], ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [constVolPaperOde1_def, hd2 y, hd1 y]
    dsimp only [r, ρ, m, mu, alpha, beta, f₀, k₂, id_eq]
    ring
  · rw [constVolReducedOde1_def, hd2 (z 1), hd1 (z 1)]
    dsimp only [r, ρ, m, mu, alpha, beta, f₀, k₂, z, id_eq]
    norm_num
  · intro h
    rw [bsmPde_constVolAnsatz1_iff 1 (1 / 2) 0 1 1 1 2 3 0
      (by simp : (0 : ℝ) < ![1, 1, 0] 0) (by norm_num) (contDiff_id.contDiffAt)] at h
    rw [constVolReducedOde1_def, hd2 (z 1), hd1 (z 1)] at h
    dsimp only [z, id_eq] at h
    norm_num at h
  · intro q hq
    rw [bsmPde_constVolAnsatz1_iff 1 (1 / 2) 0 1 1 1 2 2 0 hq (by norm_num)
      (contDiff_id.contDiffAt)]
    rw [constVolReducedOde1_def, hd2 (q 1), hd1 (q 1)]
    dsimp only [id_eq]
    ring
  · rw [constVolPaperOde1_def, hd2 (z 1), hd1 (z 1)]
    dsimp only [r, ρ, m, mu, alpha, beta, f₀, k₂, z, id_eq]
    norm_num

/-! ### Erratum 2 (`main.tex:266`): 2.1.3 writes `X₆ + k X₃` instead of `X₆ - k X₃` -/

/-- **Erratum 2** (`main.tex:266`): the invariant ansatz `constVolAnsatz3` (`main.tex:270-272`)
solves `bsmPde` and is invariant under `bsmConstX6 - k • bsmX3`, whereas `bsmConstX6 + k • bsmX3`
fails to annihilate it (`2 * u(z) ≠ 0`). -/
theorem erratum2_constVol_subalgebra3_sign :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1; let beta : ℝ := 1; let f₀ : ℝ := 1
    let k : ℝ := 1; let k₂ : ℝ := 0; let C : ℝ := 1
    let w := constVolClosedSol3 r ρ m mu alpha beta f₀ k k₂ C
    let u := constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ alpha ≠ 0 ∧ beta ≠ 0 ∧ f₀ ≠ 0 ∧
      (z, u z) ∈ bsmGeneralDomain (fun _ ↦ f₀) ∧
      bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (jet3Ext u z) = 0 ∧
      (bsmConstX6 r ρ m mu alpha beta f₀ - k • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - u q.1) z (u z) = 0 ∧
      (bsmConstX6 r ρ m mu alpha beta f₀ + k • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - u q.1) z (u z) = 2 * u z ∧
      u z ≠ 0 := by
  intro r ρ m mu alpha beta f₀ k k₂ C w u z
  have hx : 0 < z 0 := by simp [z]
  obtain ⟨hd, _⟩ := constVolClosedSol3_solves_reducedOde3 r ρ m mu alpha beta f₀ k k₂ C (z 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hinv := constVolAnsatz3_invariant r ρ m mu alpha beta f₀ k k₂ hx (by norm_num)
    (by norm_num) hd
  have hw_pos : 0 < w (z 2) := by
    dsimp only [w]
    rw [constVolClosedSol3_def]
    dsimp only [C]
    exact mul_pos zero_lt_one (Real.exp_pos _)
  have hu_pos : 0 < u z := by
    dsimp only [u]
    rw [constVolAnsatz3_def]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx k₂)) hw_pos
  have hu_diff : DifferentiableAt ℝ u z := by
    have hd0 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0) z := diffAt_coord 0 z
    have hd1 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 1) z := diffAt_coord 1 z
    have hd2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 2) z := diffAt_coord 2 z
    have hnum : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
        (2 * alpha * f₀ * m + k * Real.exp (-alpha * q 2)) / (beta ^ 2 * f₀) +
          2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀)) z := by
      fun_prop (disch := norm_num [beta, f₀])
    have hexp : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
        Real.exp (alpha / beta ^ 2 * (q 1) ^ 2 -
          ((2 * alpha * f₀ * m + k * Real.exp (-alpha * q 2)) / (beta ^ 2 * f₀) +
            2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀)) * q 1)) z :=
      (((hd1.pow 2).const_mul (alpha / beta ^ 2)).sub (hnum.mul hd1)).exp
    have hpow : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ (q 0) ^ k₂) z :=
      hd0.rpow_const (Or.inl hx.ne')
    have hw_comp : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ w (q 2)) z := by
      simpa [Function.comp_def] using hd.comp z hd2
    exact (hexp.mul hpow).mul hw_comp
  have hadd : (bsmConstX6 r ρ m mu alpha beta f₀ + k • bsmX3).actionBase
      (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - u q.1) z (u z) = 2 * u z := by
    have hinv2 := hinv.2
    rw [actionBase_sub_graph hu_diff] at hinv2
    rw [actionBase_sub_graph hu_diff]
    simp only [ScalarPdeVectorField.add_eta, ScalarPdeVectorField.add_xi,
      ScalarPdeVectorField.sub_eta, ScalarPdeVectorField.sub_xi,
      ScalarPdeVectorField.smul_eta, ScalarPdeVectorField.smul_xi,
      bsmX3_eta, bsmX3_xi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, sub_zero] at hinv2 ⊢
    dsimp only [k] at hinv2 ⊢
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp [z, f₀],
    constVolClosedSol3_solves_bsmPde r ρ m mu alpha beta f₀ k k₂ C hx
      (by norm_num) (by norm_num) (by norm_num),
    hinv.2, hadd, hu_pos.ne'⟩

/-! ### Erratum 3 (`main.tex:314`): 2.1.4 ODE `- 1` instead of `+ k f₀³ β ρ³` -/

/-- Literal printed ODE in Subsection 2.1.4 (`main.tex:306-323`), with `- 1` in place of
`+ k f₀³ β ρ³`. -/
@[expose] noncomputable def constVolPaperOde4 (r ρ m mu alpha beta f₀ k : ℝ)
    (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  8 * f₀ ^ 2 * (ρ ^ 2 + alpha * t) ^ 2 * deriv w t +
    (4 * Real.exp (2 * alpha * t) * k ^ 2 * f₀ ^ 2 * beta ^ 2 *
      (alpha ^ 2 * t ^ 2 + ρ ^ 2 - ρ ^ 4) +
      4 * Real.exp (alpha * t) *
        (k * f₀ * alpha ^ 2 *
          (beta * f₀ ^ 2 * ρ + 2 * f₀ * alpha * m - 2 * ρ * beta * mu) * t ^ 2 +
          k * alpha * ρ ^ 2 * f₀ *
            (beta * f₀ ^ 2 * ρ + 4 * alpha * f₀ * m + 2 * beta * ρ * (r - 2 * mu)) * t +
          (2 * k * f₀ ^ 2 * alpha * m * ρ ^ 4 -
            2 * k * beta * ρ ^ 3 * f₀ * (ρ ^ 2 * (mu - r) + r) - 1)) -
      (alpha ^ 2 * (2 * r + f₀ ^ 2) ^ 2 * t ^ 2 +
        2 * alpha *
          (f₀ ^ 4 * ρ ^ 2 + 2 * f₀ ^ 2 * (2 * r * ρ ^ 2 - alpha) + 4 * r ^ 2 * ρ ^ 2) * t +
        4 * f₀ ^ 2 * ρ ^ 2 * (2 * r * ρ ^ 2 - alpha))) * w t

lemma constVolPaperOde4_def (r ρ m mu alpha beta f₀ k : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    constVolPaperOde4 r ρ m mu alpha beta f₀ k w t =
      8 * f₀ ^ 2 * (ρ ^ 2 + alpha * t) ^ 2 * deriv w t +
        (4 * Real.exp (2 * alpha * t) * k ^ 2 * f₀ ^ 2 * beta ^ 2 *
          (alpha ^ 2 * t ^ 2 + ρ ^ 2 - ρ ^ 4) +
          4 * Real.exp (alpha * t) *
            (k * f₀ * alpha ^ 2 *
              (beta * f₀ ^ 2 * ρ + 2 * f₀ * alpha * m - 2 * ρ * beta * mu) * t ^ 2 +
              k * alpha * ρ ^ 2 * f₀ *
                (beta * f₀ ^ 2 * ρ + 4 * alpha * f₀ * m +
                  2 * beta * ρ * (r - 2 * mu)) * t +
              (2 * k * f₀ ^ 2 * alpha * m * ρ ^ 4 -
                2 * k * beta * ρ ^ 3 * f₀ * (ρ ^ 2 * (mu - r) + r) - 1)) -
          (alpha ^ 2 * (2 * r + f₀ ^ 2) ^ 2 * t ^ 2 +
            2 * alpha *
              (f₀ ^ 4 * ρ ^ 2 + 2 * f₀ ^ 2 * (2 * r * ρ ^ 2 - alpha) +
                4 * r ^ 2 * ρ ^ 2) * t +
            4 * f₀ ^ 2 * ρ ^ 2 * (2 * r * ρ ^ 2 - alpha))) * w t := rfl

/-- **Erratum 3** (`main.tex:314`): the exact integrating-factor solution `w(t)` on `t > -1 / 4`
solves `constVolReducedOde4` and yields a `{X₅, X₄ + k X₃}`-invariant solution of `bsmPde` at
`z = ![1, 0, 0]`, whereas `constVolPaperOde4 ... w 0 = -9 / 2 ≠ 0`. -/
theorem erratum3_constVol_ode4_constant_term :
    let r : ℝ := 0; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1; let beta : ℝ := 1; let f₀ : ℝ := 1; let k : ℝ := 1
    let z : Fin 3 → ℝ := ![1, 0, 0]
    ∃ w : ℝ → ℝ,
      |ρ| < 1 ∧ alpha ≠ 0 ∧ beta ≠ 0 ∧ f₀ ≠ 0 ∧ ρ ^ 2 + alpha * z 2 ≠ 0 ∧
        (z, constVolAnsatz4 r ρ alpha beta f₀ k w z) ∈ bsmGeneralDomain (fun _ ↦ f₀) ∧
        DifferentiableAt ℝ w (z 2) ∧
        constVolReducedOde4 r ρ m mu alpha beta f₀ k w (z 2) = 0 ∧
        bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
          (jet3Ext (constVolAnsatz4 r ρ alpha beta f₀ k w) z) = 0 ∧
        constVolPaperOde4 r ρ m mu alpha beta f₀ k w (z 2) = -9 / 2 := by
  let C4 : ℝ → ℝ := fun s ↦ constVolReducedOde4 0 (1 / 2) 0 0 1 1 1 1 (fun _ ↦ 1) s
  let g : ℝ → ℝ := fun s ↦ C4 s / (8 * (1 / 4 + s) ^ 2)
  let w : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, g s)
  have hC4_eq : C4 = fun s ↦ 4 * Real.exp (2 * s) * (s ^ 2 + 3 / 16) +
      4 * Real.exp s * ((1 / 2 : ℝ) * s ^ 2 + (1 / 8 : ℝ) * s + 1 / 8) -
      (s ^ 2 - (7 / 2 : ℝ) * s - 1) := by
    ext s; dsimp [C4]; rw [constVolReducedOde4_def]; simp only [deriv_const]; ring
  have hC4_cont : Continuous C4 := by rw [hC4_eq]; fun_prop
  have hg_contOn : ContinuousOn g (Set.Ioi (-(1 / 4 : ℝ))) :=
    hC4_cont.continuousOn.div (by fun_prop) fun s hs ↦ by
      have : 0 < 1 / 4 + s := by linarith [Set.mem_Ioi.mp hs]
      positivity
  have h0_mem : (0 : ℝ) ∈ Set.Ioi (-(1 / 4 : ℝ)) := by norm_num
  have ht_deriv : ∀ t ∈ Set.Ioi (-(1 / 4 : ℝ)),
      HasDerivAt w (-g t * w t) t := fun t ht ↦ by
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Ioi (-(1 / 4 : ℝ)) :=
      Set.ordConnected_Ioi.uIcc_subset h0_mem ht
    have hint : IntervalIntegrable g MeasureTheory.volume 0 t :=
      (hg_contOn.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t) MeasureTheory.volume :=
      hg_contOn.stronglyMeasurableAtFilter isOpen_Ioi t ht
    have hI := intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hg_contOn.continuousAt (isOpen_Ioi.mem_nhds ht))
    exact (hI.neg.exp).congr_deriv (by simp [w]; ring)
  have hhd0 := ht_deriv 0 h0_mem
  have hode0 : constVolReducedOde4 0 (1 / 2) 0 0 1 1 1 1 w 0 = 0 := by
    have hC4_0 : C4 0 = constVolReducedOde4 0 (1 / 2) 0 0 1 1 1 1 (fun _ ↦ 1) 0 := rfl
    rw [constVolReducedOde4_def] at hC4_0
    simp only [deriv_const] at hC4_0
    rw [constVolReducedOde4_def, hhd0.deriv]
    dsimp only [g]
    rw [hC4_0]
    field_simp
    ring
  have hpde0 : bsmPde 0 (1 / 2) 0 0 1 1 (fun _ ↦ 1)
      (jet3Ext (constVolAnsatz4 0 (1 / 2) 1 1 1 1 w) ![1, 0, 0]) = 0 :=
    (bsmPde_constVolAnsatz4_iff 0 (1 / 2) 0 0 1 1 1 1 (by simp) (by norm_num) (by norm_num)
      hhd0.differentiableAt).mpr hode0
  have hw0 : w 0 = 1 := by simp [w]
  have hpap0 : constVolPaperOde4 0 (1 / 2) 0 0 1 1 1 1 w 0 = -9 / 2 := by
    have hdiff : constVolPaperOde4 0 (1 / 2) 0 0 1 1 1 1 w 0 -
        constVolReducedOde4 0 (1 / 2) 0 0 1 1 1 1 w 0 = (-9 / 2 : ℝ) * w 0 := by
      rw [constVolPaperOde4_def, constVolReducedOde4_def]; norm_num; ring
    linarith [hdiff, hode0, hw0]
  refine ⟨w, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp,
    hhd0.differentiableAt, hode0, hpde0, hpap0⟩

/-! ### Erratum 4 (`main.tex:337-345`): 2.1.5 `φ(x,y,t)` omits `2 β² f₀² (α t - ρ²)` -/

/-- Literal `ψ` in Subsection 2.1.5 (`main.tex:337`). -/
@[expose] noncomputable def constVolPaperPsi5 (r ρ m mu alpha beta f₀ y t : ℝ) : ℝ :=
  ((t * (r - (1 / 2 : ℝ) * f₀ ^ 2) * beta - 2 * ρ * f₀ * (m - y)) * alpha +
    2 * beta * ρ ^ 2 * (mu - r)) / (f₀ ^ 2 * (ρ ^ 2 - alpha * t) * beta)

lemma constVolPaperPsi5_def (r ρ m mu alpha beta f₀ y t : ℝ) :
    constVolPaperPsi5 r ρ m mu alpha beta f₀ y t =
      ((t * (r - (1 / 2 : ℝ) * f₀ ^ 2) * beta - 2 * ρ * f₀ * (m - y)) * alpha +
        2 * beta * ρ ^ 2 * (mu - r)) / (f₀ ^ 2 * (ρ ^ 2 - alpha * t) * beta) := rfl

/-- Literal `φ(x, y, t)` in Subsection 2.1.5 (`main.tex:340-344`), omitting the denominator
`2 β² f₀² (α t - ρ²)`. -/
@[expose] noncomputable def constVolPaperPhi5 (r ρ m mu alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  alpha * beta ^ 2 * (Real.log (z 0)) ^ 2 -
    2 * z 1 * f₀ * ((ρ ^ 2 + alpha * z 2) * (2 * m - z 1) * alpha * f₀ +
      alpha * beta * ρ * (f₀ ^ 2 - 2 * mu) * z 2 + 2 * ρ ^ 3 * beta * (r - mu))

lemma constVolPaperPhi5_def (r ρ m mu alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) :
    constVolPaperPhi5 r ρ m mu alpha beta f₀ z =
      alpha * beta ^ 2 * (Real.log (z 0)) ^ 2 -
        2 * z 1 * f₀ * ((ρ ^ 2 + alpha * z 2) * (2 * m - z 1) * alpha * f₀ +
          alpha * beta * ρ * (f₀ ^ 2 - 2 * mu) * z 2 + 2 * ρ ^ 3 * beta * (r - mu)) := rfl

/-- Literal ansatz `u(x, y, t) = x^{ψ(t)} exp(φ(x, y, t)) w(t)` of `main.tex:331-345`. -/
@[expose] noncomputable def constVolPaperAnsatz5 (r ρ m mu alpha beta f₀ : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  (z 0) ^ (constVolPaperPsi5 r ρ m mu alpha beta f₀ (z 1) (z 2)) *
    Real.exp (constVolPaperPhi5 r ρ m mu alpha beta f₀ z) * w (z 2)

lemma constVolPaperAnsatz5_def (r ρ m mu alpha beta f₀ : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    constVolPaperAnsatz5 r ρ m mu alpha beta f₀ w z =
      (z 0) ^ (constVolPaperPsi5 r ρ m mu alpha beta f₀ (z 1) (z 2)) *
        Real.exp (constVolPaperPhi5 r ρ m mu alpha beta f₀ z) * w (z 2) := rfl

/-- Exact algebraic comparison proving `ψ(t)` (`main.tex:337`) is exact and only `φ(x, y, t)`
(`main.tex:340-344`) omits dividing by `2 β² f₀² (α t - ρ²)`. -/
theorem constVolPot5_eq_paperPsi5_add_paperPhi5_div (r ρ m mu alpha beta f₀ : ℝ)
    (z : Fin 3 → ℝ) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0) (hΔ : alpha * z 2 - ρ ^ 2 ≠ 0) :
    constVolPot5 r ρ m mu alpha beta f₀ z =
      constVolPaperPsi5 r ρ m mu alpha beta f₀ (z 1) (z 2) * Real.log (z 0) +
        constVolPaperPhi5 r ρ m mu alpha beta f₀ z /
          (2 * beta ^ 2 * f₀ ^ 2 * (alpha * z 2 - ρ ^ 2)) := by
  have hΔ' : ρ ^ 2 - alpha * z 2 ≠ 0 := by intro h; exact hΔ (by linarith)
  rw [constVolPot5_def, constVolPaperPsi5_def, constVolPaperPhi5_def]
  field_simp [hbeta, hf₀, hΔ, hΔ']
  ring

/-- **Erratum 4** (`main.tex:340-345`): the exact `constVolAnsatz5` with `constVolClosedSol5` is
`{X₅, X₆}`-invariant and solves `bsmPde`, whereas `constVolPaperAnsatz5` violates `X₅` invariance,
`X₆` invariance, and `bsmPde` at `z = ![1, 1, 1]`. -/
theorem erratum4_constVol_ansatz5_phi_denom :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1; let beta : ℝ := 1; let f₀ : ℝ := 1; let C : ℝ := 1
    let w := constVolClosedSol5 r ρ m mu alpha beta f₀ C
    let up := constVolPaperAnsatz5 r ρ m mu alpha beta f₀ w
    let z : Fin 3 → ℝ := ![1, 1, 1]
    |ρ| < 1 ∧ alpha ≠ 0 ∧ beta ≠ 0 ∧ f₀ ≠ 0 ∧ 0 < alpha * z 2 - ρ ^ 2 ∧
      (z, up z) ∈ bsmGeneralDomain (fun _ ↦ f₀) ∧
      (bsmConstX5 r ρ alpha beta f₀).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - up q.1) z (up z) ≠ 0 ∧
      (bsmConstX6 r ρ m mu alpha beta f₀).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - up q.1) z (up z) ≠ 0 ∧
      bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (jet3Ext up z) ≠ 0 := by
  intro r ρ m mu alpha beta f₀ C w up z
  obtain ⟨hdw, hode⟩ := constVolClosedSol5_solves_reducedOde5 r ρ m mu alpha beta f₀ C 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdw_z : DifferentiableAt ℝ w (z 2) := by
    rw [show z 2 = 1 from rfl]; exact hdw
  have hw_pos : 0 < w 1 := by
    dsimp only [w]
    rw [constVolClosedSol5_def]
    dsimp only [r, ρ, m, mu, alpha, beta, f₀, C]
    exact div_pos (mul_pos zero_lt_one (Real.exp_pos _)) (Real.sqrt_pos.mpr (by norm_num))
  have hdw1 : deriv w 1 = -(2 / 3 : ℝ) * w 1 := by
    rw [constVolReducedOde5_def] at hode
    have h' := hode
    dsimp only [r, ρ, m, mu, alpha, beta, f₀] at h'
    norm_num at h'
    linarith
  set P : (Fin 3 → ℝ) → ℝ := fun q ↦
    constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2) * Real.log (q 0) +
      constVolPaperPhi5 r ρ m mu alpha beta f₀ q
  have hev : up =ᶠ[𝓝 z] fun q ↦ Real.exp (P q) * w (q 2) := by
    refine (eventually_pos_coord0 (by simp [z] : (0 : ℝ) < z 0)).mono fun q hq ↦ ?_
    simp only [up, constVolPaperAnsatz5_def, P]
    rw [Real.rpow_def_of_pos hq, ← Real.exp_add]
    ring_nf
  have hz_denom : (1 / 4 : ℝ) - z 2 ≠ 0 := by norm_num [z]
  have hP_cd : ContDiffAt ℝ 2 P z := by
    have hy0 := (contDiffAt_coord 0 z).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    have hy1 := (contDiffAt_coord 1 z).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    have hy2 := (contDiffAt_coord 2 z).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    have hlog := hy0.log (by simp [z] : z 0 ≠ 0)
    have hpsi : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦
        constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2)) z := by
      have heq : (fun q : Fin 3 → ℝ ↦ constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2)) =
          fun q ↦ ((q 2 * (1 / 2 : ℝ) + q 1) - 1 / 2) / (1 / 4 - q 2) := by
        ext q; rw [constVolPaperPsi5_def]; dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
      rw [heq]
      exact (((hy2.mul contDiffAt_const).add hy1).sub contDiffAt_const).div
        (contDiffAt_const.sub hy2) hz_denom
    have hphi : ContDiffAt ℝ 2 (constVolPaperPhi5 r ρ m mu alpha beta f₀) z := by
      have heq : constVolPaperPhi5 r ρ m mu alpha beta f₀ =
          fun q ↦ (Real.log (q 0)) ^ 2 + 2 * ((1 / 4 : ℝ) + q 2) * (q 1) ^ 2 -
            (q 2 + 1 / 2) * q 1 := by
        ext q; rw [constVolPaperPhi5_def]; dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
      rw [heq]
      exact ((hlog.pow 2).add ((contDiffAt_const.mul (contDiffAt_const.add hy2)).mul
        (hy1.pow 2))).sub ((hy2.add contDiffAt_const).mul hy1)
    exact (hpsi.mul hlog).add hphi
  have hP0 : spatialPartial 0 P z = -(4 / 3 : ℝ) := by
    have hpsi0 : HasSpatialDerivAt 0 (fun q : Fin 3 → ℝ ↦
        constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hlog0 := (hasSpatialDerivAt_coord_self 0 z).log (by simp [z] : z 0 ≠ 0)
    have hphi0 : HasSpatialDerivAt 0 (constVolPaperPhi5 r ρ m mu alpha beta f₀) 0 z := by
      have heq : constVolPaperPhi5 r ρ m mu alpha beta f₀ =
          fun q ↦ (Real.log (q 0)) ^ 2 + 2 * ((1 / 4 : ℝ) + q 2) * (q 1) ^ 2 -
            (q 2 + 1 / 2) * q 1 := by
        ext q; rw [constVolPaperPhi5_def]; dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
      rw [heq]
      have h1 := ((hlog0.pow 2).add (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun q ↦ 2 * ((1 / 4 : ℝ) + q 2) * (q 1) ^ 2) fun τ ↦ by simp)).sub
        (hasSpatialDerivAt_const_of_indep (i := 0)
          (u := fun q ↦ (q 2 + 1 / 2 : ℝ) * q 1) fun τ ↦ by simp)
      refine h1.congr_deriv ?_
      simp [z]
    exact (((hpsi0.mul hlog0).add hphi0).congr_deriv (by
      simp only [constVolPaperPsi5_def, z, r, ρ, m, mu, alpha, beta, f₀]
      norm_num)).spatialPartial_eq
  have hP1 : spatialPartial 1 P z = 7 / 2 := by
    have heq : P = fun q ↦ ((q 2 * (1 / 2 : ℝ) + q 1 - 1 / 2) / (1 / 4 - q 2)) * Real.log (q 0) +
        (Real.log (q 0)) ^ 2 + 2 * ((1 / 4 : ℝ) + q 2) * (q 1) ^ 2 - (q 2 + 1 / 2) * q 1 := by
      ext q; simp only [P, constVolPaperPsi5_def, constVolPaperPhi5_def]
      dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
    rw [heq]
    have hpsi1 := (((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun q ↦ q 2 * (1 / 2 : ℝ))
      fun τ ↦ by simp).add (hasSpatialDerivAt_coord_self 1 z)).sub
      (hasSpatialDerivAt_const 1 (1 / 2 : ℝ) z)).div_const (1 / 4 - z 2)
    have hd1_mul : HasSpatialDerivAt 1 (fun q ↦
        (q 2 * (1 / 2 : ℝ) + q 1 - 1 / 2) / (1 / 4 - z 2) * Real.log (q 0)) 0 z := by
      refine (hpsi1.mul (hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun q ↦ Real.log (q 0)) fun τ ↦ by simp)).congr_deriv ?_
      simp [z]
    have hd1 : HasSpatialDerivAt 1 (fun q ↦
        (q 2 * (1 / 2 : ℝ) + q 1 - 1 / 2) / (1 / 4 - q 2) * Real.log (q 0)) 0 z :=
      hasSpatialDerivAt_of_eq (fun τ ↦ by simp) hd1_mul
    have hsq1 := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun q ↦ 2 * ((1 / 4 : ℝ) + q 2))
      fun τ ↦ by simp).mul ((hasSpatialDerivAt_coord_self 1 z).pow 2)
    have hlin1 := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun q ↦ q 2 + (1 / 2 : ℝ))
      fun τ ↦ by simp).mul (hasSpatialDerivAt_coord_self 1 z)
    exact ((((hd1.add (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)).add hsq1).sub
      hlin1).congr_deriv (by norm_num [z])).spatialPartial_eq
  have hP00 : spatialPartial 0 (spatialPartial 0 P) z = 10 / 3 := by
    have hU : IsOpen {q : Fin 3 → ℝ | 0 < q 0 ∧ q 2 ≠ 1 / 4} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_ne.preimage (continuous_apply 2))
    have hP0_eq : ∀ q ∈ {q : Fin 3 → ℝ | 0 < q 0 ∧ q 2 ≠ 1 / 4}, HasSpatialDerivAt 0 P
        ((constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2) + 2 * Real.log (q 0)) * (q 0)⁻¹)
        q := fun q ⟨hq0, _⟩ ↦ by
      have hpsi0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦
          constVolPaperPsi5 r ρ m mu alpha beta f₀ (v 1) (v 2)) 0 q :=
        hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
      have hlog0 := (hasSpatialDerivAt_coord_self 0 q).log hq0.ne'
      have hphi0 : HasSpatialDerivAt 0 (constVolPaperPhi5 r ρ m mu alpha beta f₀)
          (2 * Real.log (q 0) * (q 0)⁻¹) q := by
        have heq : constVolPaperPhi5 r ρ m mu alpha beta f₀ =
            fun v ↦ (Real.log (v 0)) ^ 2 + 2 * ((1 / 4 : ℝ) + v 2) * (v 1) ^ 2 -
              (v 2 + 1 / 2) * v 1 := by
          ext v; rw [constVolPaperPhi5_def]; dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
        rw [heq]
        refine (((hlog0.pow 2).add (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)).sub
          (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)).congr_deriv ?_
        field_simp [hq0.ne']; ring
      refine ((hpsi0.mul hlog0).add hphi0).congr_deriv ?_
      field_simp [hq0.ne']; ring
    have hinv := (hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv (by simp [z]))
    have hlog := (hasSpatialDerivAt_coord_self 0 z).log (by simp [z] : z 0 ≠ 0)
    have hnum := (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v ↦
      constVolPaperPsi5 r ρ m mu alpha beta f₀ (v 1) (v 2)) fun τ ↦ by simp).add
      (hlog.const_mul 2)
    refine spatialPartial_eq_of_forall_mem hU ⟨by simp [z], by simp [z]⟩ hP0_eq
      ((hnum.mul hinv).congr_deriv ?_)
    simp only [constVolPaperPsi5_def, z, r, ρ, m, mu, alpha, beta, f₀]; norm_num
  have hP1_U : IsOpen {q : Fin 3 → ℝ | 0 < q 0 ∧ q 2 ≠ 1 / 4} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_ne.preimage (continuous_apply 2))
  have hP1_eq : ∀ q ∈ {q : Fin 3 → ℝ | 0 < q 0 ∧ q 2 ≠ 1 / 4}, HasSpatialDerivAt 1 P
      (Real.log (q 0) / (1 / 4 - q 2) + 4 * ((1 / 4 : ℝ) + q 2) * q 1 - (q 2 + 1 / 2)) q :=
    fun q _ ↦ by
      have heq : P = fun v ↦ ((v 2 * (1 / 2 : ℝ) + v 1 - 1 / 2) / (1 / 4 - v 2)) *
          Real.log (v 0) + (Real.log (v 0)) ^ 2 + 2 * ((1 / 4 : ℝ) + v 2) * (v 1) ^ 2 -
          (v 2 + 1 / 2) * v 1 := by
        ext v; simp only [P, constVolPaperPsi5_def, constVolPaperPhi5_def]
        dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
      rw [heq]
      have hpsi := (((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v ↦ v 2 * (1 / 2 : ℝ))
        fun τ ↦ by simp).add (hasSpatialDerivAt_coord_self 1 q)).sub
        (hasSpatialDerivAt_const 1 (1 / 2 : ℝ) q)).div_const (1 / 4 - q 2)
      have h1_mul : HasSpatialDerivAt 1
          (fun v ↦ (v 2 * (1 / 2 : ℝ) + v 1 - 1 / 2) / (1 / 4 - q 2) * Real.log (v 0))
          (Real.log (q 0) / (1 / 4 - q 2)) q := by
        refine (hpsi.mul (hasSpatialDerivAt_const_of_indep (i := 1)
          (u := fun v ↦ Real.log (v 0)) fun τ ↦ by simp)).congr_deriv ?_
        ring
      have h1 : HasSpatialDerivAt 1
          (fun v ↦ (v 2 * (1 / 2 : ℝ) + v 1 - 1 / 2) / (1 / 4 - v 2) * Real.log (v 0))
          (Real.log (q 0) / (1 / 4 - q 2)) q :=
        hasSpatialDerivAt_of_eq (fun τ ↦ by simp) h1_mul
      have h3 := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v ↦ 2 * ((1 / 4 : ℝ) + v 2))
        fun τ ↦ by simp).mul ((hasSpatialDerivAt_coord_self 1 q).pow 2)
      have h4 := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v ↦ v 2 + (1 / 2 : ℝ))
        fun τ ↦ by simp).mul (hasSpatialDerivAt_coord_self 1 q)
      refine (((h1.add (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)).add h3).sub
        h4).congr_deriv ?_
      ring
  have hP01 : spatialPartial 0 (spatialPartial 1 P) z = -(4 / 3 : ℝ) := by
    have hlog := (hasSpatialDerivAt_coord_self 0 z).log (by simp [z] : z 0 ≠ 0)
    refine spatialPartial_eq_of_forall_mem hP1_U ⟨by simp [z], by simp [z]⟩ hP1_eq ?_
    have h1 := (hlog.div_const (1 / 4 - z 2)).add (hasSpatialDerivAt_const_of_indep (i := 0)
      (u := fun v ↦ 4 * ((1 / 4 : ℝ) + v 2) * v 1) fun τ ↦ by simp)
    have h2 : HasSpatialDerivAt 0 (fun v ↦ Real.log (v 0) / (1 / 4 - v 2) +
        4 * ((1 / 4 : ℝ) + v 2) * v 1 - (v 2 + 1 / 2)) (-(4 / 3 : ℝ)) z := by
      refine (hasSpatialDerivAt_of_eq (fun τ ↦ by simp)
        (h1.sub (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v ↦ v 2 + (1 / 2 : ℝ))
          fun τ ↦ by simp))).congr_deriv ?_
      norm_num [z]
    exact h2
  have hP11 : spatialPartial 1 (spatialPartial 1 P) z = 5 := by
    refine spatialPartial_eq_of_forall_mem hP1_U ⟨by simp [z], by simp [z]⟩ hP1_eq ?_
    have h1 := ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v ↦ Real.log (v 0) /
      (1 / 4 - v 2)) fun τ ↦ by simp).add ((hasSpatialDerivAt_const_of_indep (i := 1)
      (u := fun v ↦ 4 * ((1 / 4 : ℝ) + v 2)) fun τ ↦ by simp).mul
      (hasSpatialDerivAt_coord_self 1 z))).sub
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v ↦ v 2 + (1 / 2 : ℝ)) fun τ ↦ by simp)
    refine h1.congr_deriv ?_; norm_num [z]
  have hP2 : spatialPartial 2 P z = 1 := by
    have heq : P = fun q ↦ constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2) * Real.log (q 0) +
        ((Real.log (q 0)) ^ 2 + 2 * ((1 / 4 : ℝ) + q 2) * (q 1) ^ 2 - (q 2 + 1 / 2) * q 1) := by
      ext q; simp only [P, constVolPaperPhi5_def]; dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
    rw [heq]
    have hpsi2 : HasSpatialDerivAt 2 (fun q : Fin 3 → ℝ ↦
        constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2)) (10 / 9 : ℝ) z := by
      have heq' : (fun q : Fin 3 → ℝ ↦ constVolPaperPsi5 r ρ m mu alpha beta f₀ (q 1) (q 2)) =
          fun q ↦ ((1 / 2 : ℝ) * q 2 + q 1 - 1 / 2) / (1 / 4 - q 2) := by
        ext q; rw [constVolPaperPsi5_def]; dsimp [r, ρ, m, mu, alpha, beta, f₀]; ring
      rw [heq']
      have hnum := (((hasSpatialDerivAt_coord_self 2 z).const_mul (1 / 2 : ℝ)).add
        (hasSpatialDerivAt_coord_ne (i := 2) 1 (by decide) z)).sub
        (hasSpatialDerivAt_const 2 (1 / 2 : ℝ) z)
      have hden := (hasSpatialDerivAt_const 2 (1 / 4 : ℝ) z).sub (hasSpatialDerivAt_coord_self 2 z)
      refine (hnum.div hden hz_denom).congr_deriv ?_; norm_num [z]
    have h1 := hpsi2.mul (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun q ↦ Real.log (q 0))
      fun τ ↦ by simp)
    have h2 := ((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun q ↦ (Real.log (q 0)) ^ 2)
      fun τ ↦ by simp).add (((hasSpatialDerivAt_const 2 2 z).mul
        ((hasSpatialDerivAt_const 2 (1 / 4 : ℝ) z).add (hasSpatialDerivAt_coord_self 2 z))).mul
        (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun q ↦ (q 1) ^ 2)
          fun τ ↦ by simp))).sub
      (((hasSpatialDerivAt_coord_self 2 z).add (hasSpatialDerivAt_const 2 (1 / 2 : ℝ) z)).mul
        (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun q ↦ q 1) fun τ ↦ by simp))
    exact ((h1.add h2).congr_deriv (by norm_num [z])).spatialPartial_eq
  have hΨ_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.exp (P q) * w (q 2)) z := by
    have hP_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.exp (P q)) z :=
      (hP_cd.differentiableAt (by norm_num)).exp
    have hw_comp : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ w (q 2)) z := by
      simpa [Function.comp_def] using hdw_z.comp z (diffAt_coord 2 z)
    exact hP_diff.mul hw_comp
  have up_val : up z = Real.exp (P z) * w (z 2) := hev.eq_of_nhds
  have up_pos : 0 < up z := by
    rw [up_val]; exact mul_pos (Real.exp_pos _) (by rw [show z 2 = 1 from rfl]; exact hw_pos)
  obtain ⟨hu0, _, hu1, _, _, _⟩ := spatialPartial_exp_mul_time hP_cd hdw_z
  have hX5 : (bsmConstX5 r ρ alpha beta f₀).actionBase
      (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - up q.1) z (up z) ≠ 0 := by
    rw [actionBase_sub_graph_congr_nhds hev hΨ_diff, actionBase_sub_graph hΨ_diff]
    simp only [bsmConstX5_eta, bsmConstX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hP0, hP1]
    have hval : (1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0)) *
        (Real.exp (P z) * w (z 2)) - (f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) * z 0 *
          (Real.exp (P z) * -(4 / 3 : ℝ) * w (z 2)) +
        f₀ * ρ * beta * (Real.exp (P z) * (7 / 2 : ℝ) * w (z 2)) +
        0 * spatialPartial 2 (fun q ↦ Real.exp (P q) * w (q 2)) z) =
        -(7 / 12 : ℝ) * (Real.exp (P z) * w (z 2)) := by
      simp [z, r, ρ, alpha, beta, f₀]; ring
    rw [hval, ← up_val]
    exact mul_ne_zero (by norm_num) up_pos.ne'
  have hX6 : (bsmConstX6 r ρ m mu alpha beta f₀).actionBase
      (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - up q.1) z (up z) ≠ 0 := by
    rw [actionBase_sub_graph_congr_nhds hev hΨ_diff, actionBase_sub_graph hΨ_diff]
    simp only [bsmConstX6_eta, bsmConstX6_xi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hP0, hP1]
    have hval : -2 * Real.exp (alpha * z 2) * (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) *
        (Real.exp (P z) * w (z 2)) - (2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * z 2) * z 0 *
          (Real.exp (P z) * -(4 / 3 : ℝ) * w (z 2)) +
        beta ^ 2 * f₀ * Real.exp (alpha * z 2) * (Real.exp (P z) * (7 / 2 : ℝ) * w (z 2)) +
        0 * spatialPartial 2 (fun q ↦ Real.exp (P q) * w (q 2)) z) =
        -(7 / 6 : ℝ) * Real.exp 1 * (Real.exp (P z) * w (z 2)) := by
      simp [z, r, ρ, m, mu, alpha, beta, f₀]; ring
    rw [hval, ← up_val]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero 1)) up_pos.ne'
  have hPde : bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (jet3Ext up z) ≠ 0 := by
    rw [jet3Ext_congr_nhds hev, bsmPde_exp_mul_time_of_partials r ρ m mu alpha beta f₀ hP_cd
      hdw_z hP0 hP00 hP1 hP01 hP11 hP2]
    have hval : Real.exp (P z) * (deriv w (z 2) + ((1 / 2 : ℝ) * f₀ ^ 2 * z 0 ^ 2 *
        (10 / 3 + (-(4 / 3 : ℝ)) ^ 2) + ρ * beta * z 0 * f₀ * (-(4 / 3) + -(4 / 3) * (7 / 2)) +
        (1 / 2 : ℝ) * beta ^ 2 * (5 + (7 / 2 : ℝ) ^ 2) + r * z 0 * -(4 / 3) +
        (alpha * (m - z 1) - beta * ρ * (mu - r) / f₀) * (7 / 2) - r + 1) * w (z 2)) =
        (319 / 72 : ℝ) * (Real.exp (P z) * w (z 2)) := by
      have hz2 : z 2 = 1 := rfl
      rw [hz2, hdw1]
      simp [z, r, ρ, m, mu, alpha, beta, f₀]; ring
    rw [hval, ← up_val]
    exact mul_ne_zero (by norm_num) up_pos.ne'
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp [z, alpha, ρ]; norm_num,
    by simp [z, f₀], hX5, hX6, hPde⟩

/-! ### Erratum 5 (`main.tex:353`): 2.1.5 `ξ(t)` omits factor `t` -/

/-- Literal closed-form `w(t)` in Subsection 2.1.5 (`main.tex:348-354`), omitting the factor `t`
before `(α t - ρ²)` in `ξ(t)` (`main.tex:353`). -/
@[expose] noncomputable def constVolPaperClosedSol5 (r ρ m mu alpha beta f₀ C t : ℝ) : ℝ :=
  let ξ := (1 / 8 : ℝ) *
    (alpha * beta ^ 2 * (alpha * t - ρ ^ 2) * ((2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha) +
      ρ ^ 2 * (beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m) ^ 2)
  C * Real.exp (ξ / (alpha * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2))) /
    Real.sqrt (alpha * t - ρ ^ 2)

lemma constVolPaperClosedSol5_def (r ρ m mu alpha beta f₀ C t : ℝ) :
    constVolPaperClosedSol5 r ρ m mu alpha beta f₀ C t =
      C * Real.exp (((1 / 8 : ℝ) *
        (alpha * beta ^ 2 * (alpha * t - ρ ^ 2) * ((2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha) +
          ρ ^ 2 * (beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m) ^ 2)) /
        (alpha * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2))) /
        Real.sqrt (alpha * t - ρ ^ 2) := rfl

/-- **Erratum 5** (`main.tex:353`): `constVolPaperClosedSol5` fails both `constVolReducedOde5`
and `bsmPde` at `z = ![1, 0, 1]`. -/
theorem erratum5_constVol_sol5_missing_t :
    let r : ℝ := 0; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1; let beta : ℝ := 1; let f₀ : ℝ := 1; let C : ℝ := 1
    let wp := constVolPaperClosedSol5 r ρ m mu alpha beta f₀ C
    let z : Fin 3 → ℝ := ![1, 0, 1]
    |ρ| < 1 ∧ alpha ≠ 0 ∧ beta ≠ 0 ∧ f₀ ≠ 0 ∧ 0 < alpha * z 2 - ρ ^ 2 ∧
      (z, constVolAnsatz5 r ρ m mu alpha beta f₀ wp z) ∈ bsmGeneralDomain (fun _ ↦ f₀) ∧
      constVolReducedOde5 r ρ m mu alpha beta f₀ wp (z 2) ≠ 0 ∧
      bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
        (jet3Ext (constVolAnsatz5 r ρ m mu alpha beta f₀ wp) z) ≠ 0 := by
  intro r ρ m mu alpha beta f₀ C wp z
  have hΔ : (0 : ℝ) < 1 - 1 / 4 := by norm_num
  have hlin_val : alpha * 1 - ρ ^ 2 = 1 - 1 / 4 := by norm_num [alpha, ρ]
  set K : ℝ := beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m
  set M : ℝ := (2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha
  set Q : ℝ → ℝ := fun s ↦ ((1 / 8 : ℝ) * (alpha * beta ^ 2 * (alpha * s - ρ ^ 2) * M +
    ρ ^ 2 * K ^ 2)) / (alpha * beta ^ 2 * f₀ ^ 2 * (alpha * s - ρ ^ 2))
  have hQ : HasDerivAt Q (-(ρ ^ 2 * K ^ 2) / (8 * beta ^ 2 * f₀ ^ 2 * (1 - 1 / 4 : ℝ) ^ 2)) 1 := by
    have hlin := ((hasDerivAt_id' (1 : ℝ)).const_mul alpha).sub_const (ρ ^ 2)
    have hnum := (((hlin.const_mul (alpha * beta ^ 2)).mul_const M).add_const
      (ρ ^ 2 * K ^ 2)).const_mul (1 / 8 : ℝ)
    have hden := hlin.const_mul (alpha * beta ^ 2 * f₀ ^ 2)
    refine (hnum.div hden (by simp [alpha, beta, f₀, ρ]; norm_num)).congr_deriv ?_
    simp [K, M, alpha, beta, f₀, ρ]; ring
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (alpha * s - ρ ^ 2))
      ((2 * Real.sqrt (1 - 1 / 4 : ℝ))⁻¹ * alpha) 1 := by
    have hlin := ((hasDerivAt_id' (1 : ℝ)).const_mul alpha).sub_const (ρ ^ 2)
    have hrt := Real.hasDerivAt_sqrt hΔ.ne'
    rw [← hlin_val] at hrt
    refine (hrt.comp 1 hlin).congr_deriv ?_
    rw [hlin_val]; simp [alpha]
  have hwp_eq : wp = fun s ↦ C * Real.exp (Q s) / Real.sqrt (alpha * s - ρ ^ 2) := by
    ext s; simp only [wp, constVolPaperClosedSol5_def, Q, K, M]
  have hwp_hd : HasDerivAt wp (((C * (Real.exp (Q 1) * (-(ρ ^ 2 * K ^ 2) /
      (8 * beta ^ 2 * f₀ ^ 2 * (1 - 1 / 4 : ℝ) ^ 2)))) * Real.sqrt (1 - 1 / 4 : ℝ) -
      C * Real.exp (Q 1) * ((2 * Real.sqrt (1 - 1 / 4 : ℝ))⁻¹ * alpha)) /
      (Real.sqrt (1 - 1 / 4 : ℝ)) ^ 2) 1 := by
    rw [hwp_eq]
    have h1 := ((hQ.exp).const_mul C).div hsq (by dsimp only [alpha, ρ]; positivity)
    convert h1 using 1; simp only [alpha, ρ]; norm_num
  have hwp_pos : 0 < wp 1 := by
    simp only [wp, constVolPaperClosedSol5_def]; norm_num [r, ρ, m, mu, alpha, beta, f₀, C]
    positivity
  have hode_ne : constVolReducedOde5 r ρ m mu alpha beta f₀ wp (z 2) ≠ 0 := by
    have hz2 : z 2 = 1 := rfl
    rw [hz2, constVolReducedOde5_def, hwp_hd.deriv]
    have hsq_eq : Real.sqrt ((4 - 1) / 4 : ℝ) ^ 2 = 3 / 4 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt_ne : Real.sqrt (1 - 1 / 4 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
    have hval : 8 * beta ^ 2 * f₀ ^ 2 * (alpha * 1 - ρ ^ 2) ^ 2 *
        (((C * (Real.exp (Q 1) * (-(ρ ^ 2 * K ^ 2) /
          (8 * beta ^ 2 * f₀ ^ 2 * (1 - 1 / 4 : ℝ) ^ 2)))) * Real.sqrt (1 - 1 / 4 : ℝ) -
          C * Real.exp (Q 1) * ((2 * Real.sqrt (1 - 1 / 4 : ℝ))⁻¹ * alpha)) /
          (Real.sqrt (1 - 1 / 4 : ℝ)) ^ 2) +
        (4 * alpha * beta ^ 2 * f₀ ^ 2 * (alpha * 1 - ρ ^ 2) +
          ρ ^ 2 * (beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m) ^ 2 -
          beta ^ 2 * (alpha * 1 - ρ ^ 2) ^ 2 * ((2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha)) *
          wp 1 = (63 / 16 : ℝ) * wp 1 := by
      rw [hwp_eq]
      dsimp only [Q, K, M, r, ρ, m, mu, alpha, beta, f₀, C]
      rw [show (1 : ℝ) * 1 - (1 / 2) ^ 2 = 1 - 1 / 4 by norm_num]
      field_simp [hsqrt_ne]
      rw [hsq_eq]
      ring
    rw [hval]
    exact mul_ne_zero (by norm_num) hwp_pos.ne'
  have hpde_ne : bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
      (jet3Ext (constVolAnsatz5 r ρ m mu alpha beta f₀ wp) z) ≠ 0 :=
    (bsmPde_constVolAnsatz5_iff r ρ m mu alpha beta f₀ (w := wp) (z := z) (by simp [z])
      (by norm_num) (by norm_num) (by simp [z, alpha, ρ]; norm_num)
      (by rw [show z 2 = 1 from rfl]; exact hwp_hd.differentiableAt)).not.mpr hode_ne
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp [z, alpha, ρ]; norm_num,
    by simp [z, f₀], hode_ne, hpde_ne⟩

/-! ### Erratum 6 (`main.tex:388`): 2.2 `[X₄, X₅]` `X₂` coefficient has `2 r` instead of `2 g r` -/

/-- Literal `X` combination printed in Subsection 2.2 (`main.tex:388`), with `2 r` instead of
`2 g r` in the `X₂` coefficient. -/
@[expose] noncomputable def recipNonzeroPaperX4X5Bracket (r ρ beta k g : ℝ) :
    ScalarPdeVectorField 3 :=
  (2 * g) • bsmX1 + (g ^ 2 * ρ * k / beta + 2 * r) • bsmX2 +
    (-(1 / 2 : ℝ) * g * (g - 4 * r)) • bsmX3

lemma recipNonzeroPaperX4X5Bracket_def (r ρ beta k g : ℝ) :
    recipNonzeroPaperX4X5Bracket r ρ beta k g =
      (2 * g) • bsmX1 + (g ^ 2 * ρ * k / beta + 2 * r) • bsmX2 +
        (-(1 / 2 : ℝ) * g * (g - 4 * r)) • bsmX3 := rfl

/-- **Erratum 6** (`main.tex:388`): the `X₂` coefficient in `[X₄, X₅]` is `g² ρ k / β + 2 g r`
rather than `g² ρ k / β + 2 r`; at `g = 3, r = 1, x = 1`, the `∂_x` components differ by `4 ≠ 0`.
-/
theorem erratum6_recipNonzero_bracket_X4_X5 :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 2; let beta : ℝ := 1; let k : ℝ := 1
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 3 ∧ g ≠ 0 ∧ (z, (0 : ℝ)) ∈ bsmReciprocalDomain m ∧
      ((bsmRecipNonzeroX4 r m g).lieBracket (bsmRecipNonzeroX5 r ρ m beta k g)).xi z 0 0 -
        (recipNonzeroPaperX4X5Bracket r ρ beta k g).xi z 0 0 = 4 ∧
      (bsmRecipNonzeroX4 r m g).lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) ≠
        recipNonzeroPaperX4X5Bracket r ρ beta k g := by
  intro r ρ m mu alpha beta k g z
  have hg : g = 3 := by simp [g, bsmReciprocalSlope_def, r, ρ, mu, alpha, beta, k]; norm_num
  have hbr := lieBracket_bsmRecipNonzeroX4_bsmRecipNonzeroX5 r ρ m beta k g (by norm_num)
  have hdiff : ((bsmRecipNonzeroX4 r m g).lieBracket (bsmRecipNonzeroX5 r ρ m beta k g)).xi z 0 0 -
      (recipNonzeroPaperX4X5Bracket r ρ beta k g).xi z 0 0 = 4 := by
    rw [hbr, recipNonzeroPaperX4X5Bracket_def, hg]
    simp [bsmX1_xi, bsmX2_xi, bsmX3_xi, r, ρ, beta, k, z]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hg, by rw [hg]; norm_num, by simp [z, m], hdiff,
    fun h ↦ ?_⟩
  have := congrArg (fun V : ScalarPdeVectorField 3 ↦ V.xi z 0 0) h
  linarith

/-! ### Erratum 7 (`main.tex:412`): 2.2.1 Whittaker exponent `γ = -1 / 2 + k b ρ / β` -/

/-- Literal Whittaker solution in Subsection 2.2.1 (`main.tex:408-418`), with `+ k b ρ / β`
instead of `- k b ρ / β` in `γ`. -/
@[expose] noncomputable def recipNonzeroPaperWhittakerSol
    (r ρ m beta k g a b C₁ C₂ y : ℝ) : ℝ :=
  let γ := -(1 / 2 : ℝ) + k * b * ρ / beta
  let κ := ((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta)
  let ν := Real.sqrt (beta ^ 2 + 4 * k * (k - ρ * beta) * b - 4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)) /
    (4 * beta)
  let ζ := g * (y - m) ^ 2 / (2 * beta ^ 2)
  Real.exp (g * (y - m) ^ 2 / (4 * beta ^ 2)) * (y - m) ^ γ *
    (C₁ * Real.whittakerM κ ν ζ + C₂ * Real.whittakerW κ ν ζ)

lemma recipNonzeroPaperWhittakerSol_def (r ρ m beta k g a b C₁ C₂ y : ℝ) :
    recipNonzeroPaperWhittakerSol r ρ m beta k g a b C₁ C₂ y =
      Real.exp (g * (y - m) ^ 2 / (4 * beta ^ 2)) *
        (y - m) ^ (-(1 / 2 : ℝ) + k * b * ρ / beta) *
        (C₁ * Real.whittakerM
            (((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta))
            (Real.sqrt (beta ^ 2 + 4 * k * (k - ρ * beta) * b -
              4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)) / (4 * beta))
            (g * (y - m) ^ 2 / (2 * beta ^ 2)) +
          C₂ * Real.whittakerW
            (((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta))
            (Real.sqrt (beta ^ 2 + 4 * k * (k - ρ * beta) * b -
              4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)) / (4 * beta))
            (g * (y - m) ^ 2 / (2 * beta ^ 2))) := rfl

/-- **Erratum 7** (`main.tex:412`): `recipNonzeroPaperWhittakerSol` with `γ = -1 / 2 + k b ρ / β`
simplifies to `2 y` at `κ = 1 / 2, ν = 0, C₁ = C₂ = 1`, violating `recipNonzeroOde1` (`-2 ≠ 0`)
and `bsmReciprocalPde` (`≠ 0`), whereas `recipNonzeroWhittakerSol` solves both. -/
theorem erratum7_recipNonzero_whittaker_gamma :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 2
    let alpha : ℝ := 1 / 2; let beta : ℝ := 1; let k : ℝ := 1
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let a : ℝ := 0; let b : ℝ := 1
    let wp := recipNonzeroPaperWhittakerSol r ρ m beta k g a b 1 1
    let z : Fin 3 → ℝ := ![1, 1, 1]
    |ρ| < 1 ∧ k ≠ 0 ∧ 0 < beta ∧ g = 2 ∧
      0 ≤ beta ^ 2 + 4 * k * (k - ρ * beta) * b - 4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2) ∧
      (z, (0 : ℝ)) ∈ bsmReciprocalDomain m ∧
      recipNonzeroOde1 r ρ m beta k g a b wp (z 1) = -2 ∧
      bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz1 a b wp) z) ≠ 0 := by
  intro r ρ m mu alpha beta k g a b wp z
  have hg : g = 2 := by simp [g, bsmReciprocalSlope_def, r, ρ, mu, alpha, beta, k]; norm_num
  have hwp_pos : ∀ y : ℝ, 0 < y → wp y = 2 * y := fun y hy ↦ by
    have hre : 0 < ((y ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact sq_pos_of_pos hy
    have hM := congrArg Complex.re (Complex.whittakerM_add_half (0 : ℂ) ((y ^ 2 : ℝ) : ℂ))
    have hW := congrArg Complex.re (Complex.whittakerW_add_half (0 : ℂ) hre)
    have hpow : ((y ^ 2 : ℝ) : ℂ) ^ (0 + 1 / 2 : ℂ) = ((y : ℝ) : ℂ) := by
      have hy2 : (0 : ℝ) < y ^ 2 := sq_pos_of_pos hy
      have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [zero_add, hc, ← Complex.ofReal_cpow hy2.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hy.le]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (0 : ℂ) + 1 / 2 := by push_cast; ring
    have hrexp : Complex.exp (-((y ^ 2 : ℝ) : ℂ) / 2) = ((Real.exp (-(y ^ 2) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hM_re : Real.whittakerM (1 / 2) 0 (y ^ 2) = Real.exp (-(y ^ 2) / 2) * y := by
      rw [Real.whittakerM_def, hhalf, Complex.ofReal_zero, hM, hpow, hrexp, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hW_re : Real.whittakerW (1 / 2) 0 (y ^ 2) = Real.exp (-(y ^ 2) / 2) * y := by
      rw [Real.whittakerW_def, hhalf, Complex.ofReal_zero, hW, hpow, hrexp, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [show wp y = recipNonzeroPaperWhittakerSol r ρ m beta k g a b 1 1 y from rfl,
      recipNonzeroPaperWhittakerSol_def, hg]
    have hparam : (((beta + 2 * k * b * ρ) * 2 + 4 * beta * (a + r * (b - 1))) / (4 * 2 * beta) :
        ℝ) = 1 / 2 := by norm_num [beta, k, b, ρ, a, r]
    have hnu : Real.sqrt (beta ^ 2 + 4 * k * (k - ρ * beta) * b -
        4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)) / (4 * beta) = 0 := by
      norm_num [beta, k, b, ρ]
    have harg : (2 * (y - m) ^ 2 / (2 * beta ^ 2) : ℝ) = y ^ 2 := by norm_num [m, beta]
    have hgam : (-(1 / 2 : ℝ) + k * b * ρ / beta : ℝ) = 0 := by norm_num [k, b, ρ, beta]
    rw [hparam, hnu, harg, hgam, Real.rpow_zero, mul_one, hM_re, hW_re]
    have hexp : Real.exp (2 * (y - m) ^ 2 / (4 * beta ^ 2)) * Real.exp (-(y ^ 2) / 2) = 1 := by
      rw [show (2 * (y - m) ^ 2 / (4 * beta ^ 2) : ℝ) = y ^ 2 / 2 by norm_num [m, beta]; ring,
        ← Real.exp_add]
      ring_nf; exact Real.exp_zero
    calc Real.exp (2 * (y - m) ^ 2 / (4 * beta ^ 2)) *
          (1 * (Real.exp (-(y ^ 2) / 2) * y) + 1 * (Real.exp (-(y ^ 2) / 2) * y))
        = 2 * (Real.exp (2 * (y - m) ^ 2 / (4 * beta ^ 2)) * Real.exp (-(y ^ 2) / 2)) * y := by
            ring
      _ = 2 * y := by rw [hexp, mul_one]
  have hw_diff : ∀ y : ℝ, m < y → DifferentiableAt ℝ wp y := fun y hy ↦ by
    have hev : wp =ᶠ[𝓝 y] fun s ↦ 2 * s :=
      (eventually_gt_nhds (by simpa [m] using hy)).mono fun s hs ↦ hwp_pos s hs
    exact hev.differentiableAt_iff.mpr (differentiableAt_id.const_mul 2)
  have hev1 : wp =ᶠ[𝓝 1] fun s ↦ 2 * s := (eventually_gt_nhds one_pos).mono fun s hs ↦ hwp_pos s hs
  have hd1 : deriv wp 1 = 2 := by rw [hev1.deriv_eq]; simp
  have hd2_ev : deriv wp =ᶠ[𝓝 1] fun _ ↦ (2 : ℝ) := by
    refine (eventually_gt_nhds one_pos).mono fun s hs ↦ ?_
    have hevs : wp =ᶠ[𝓝 s] fun t ↦ 2 * t :=
      (eventually_gt_nhds hs).mono fun t ht ↦ hwp_pos t ht
    rw [hevs.deriv_eq]; simp
  have hd2 : deriv (deriv wp) 1 = 0 := by rw [hd2_ev.deriv_eq, deriv_const]
  have hdw2 : DifferentiableAt ℝ (deriv wp) 1 :=
    hd2_ev.differentiableAt_iff.mpr (differentiableAt_const 2)
  have hode_val : recipNonzeroOde1 r ρ m beta k g a b wp (z 1) = -2 := by
    have hz1 : z 1 = 1 := rfl
    rw [recipNonzeroOde1_def, hz1, hd1, hd2, hwp_pos 1 one_pos, hg]
    norm_num [r, ρ, m, beta, k, a, b]
  have hpde_ne : bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz1 a b wp) z) ≠ 0 := by
    rw [bsmReciprocalPde_recipNonzeroAnsatz1 r ρ m beta k g a b hw_diff (by simp [z])
      (by simp [z, m]) hdw2, hode_val]
    have hz0 : z 0 = 1 := rfl
    have hz1 : z 1 = 1 := rfl
    have hz2 : z 2 = 1 := rfl
    rw [hz0, hz1, hz2]; norm_num [a, b, m]
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by norm_num [beta, k, ρ, b], by simp [z, m],
    hode_val, hpde_ne⟩

/-! ### Erratum 8 (`main.tex:432`): 2.2.2 Euler ODE `2a - g(r+1), a - g(r+1)` -/

/-- Literal printed Euler ODE in Subsection 2.2.2 (`main.tex:431-432`). -/
@[expose] noncomputable def recipNonzeroPaperOde2 (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  r ^ 2 * (4 * beta ^ 2 * r ^ 2 + g ^ 2 * k ^ 2 + 4 * r * k * g * ρ * beta) * h ^ 2 *
      deriv (deriv w) h -
    r * (k ^ 2 * g * (2 * a - g * (r + 1)) + 4 * r * ρ * beta * (a - g * (r + 1)) * k -
      2 * r ^ 2 * beta ^ 2 * (2 * r - 1)) * h * deriv w h +
    a * k ^ 2 * (a - r) * w h

lemma recipNonzeroPaperOde2_def (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroPaperOde2 r ρ beta k g a w h =
      r ^ 2 * (4 * beta ^ 2 * r ^ 2 + g ^ 2 * k ^ 2 + 4 * r * k * g * ρ * beta) * h ^ 2 *
          deriv (deriv w) h -
        r * (k ^ 2 * g * (2 * a - g * (r + 1)) + 4 * r * ρ * beta * (a - g * (r + 1)) * k -
          2 * r ^ 2 * beta ^ 2 * (2 * r - 1)) * h * deriv w h +
        a * k ^ 2 * (a - r) * w h := rfl

/-- **Erratum 8** (`main.tex:432`): `w = id` solves `recipNonzeroOde2` everywhere and induces a
solution of `bsmReciprocalPde` at `z = ![1, 1, 0]`, whereas
`recipNonzeroPaperOde2 ... id 1 = 3 / 4`. -/
theorem erratum8_recipNonzero_ode2_rg :
    let r : ℝ := 1 / 2; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 1 / 2
    let alpha : ℝ := 1 / 3; let beta : ℝ := 1; let k : ℝ := 3; let a : ℝ := 1 / 2
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ r ≠ 0 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 2 / 3 ∧ g ≠ 0 ∧
      (z, (0 : ℝ)) ∈ bsmReciprocalDomain m ∧
      (∀ h : ℝ, recipNonzeroOde2 r ρ beta k g a id h = 0) ∧
      bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz2 r g a m id) z) = 0 ∧
      recipNonzeroPaperOde2 r ρ beta k g a id 1 = 3 / 4 := by
  intro r ρ m mu alpha beta k a g z
  have hg : g = 2 / 3 := by simp [g, bsmReciprocalSlope_def, r, ρ, mu, alpha, beta, k]; norm_num
  have hd1 : ∀ h : ℝ, deriv (id : ℝ → ℝ) h = 1 := fun h ↦ congrFun deriv_id'' h
  have hd2 : ∀ h : ℝ, deriv (deriv (id : ℝ → ℝ)) h = 0 := fun h ↦ by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext hd1, deriv_const]
  have hode : ∀ h : ℝ, recipNonzeroOde2 r ρ beta k g a id h = 0 := fun h ↦ by
    rw [recipNonzeroOde2_def, hd1 h, hd2 h, hg]; norm_num [r, ρ, beta, k, a]
  have hid1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext hd1
  have hpde : bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz2 r g a m id) z) = 0 :=
    bsmReciprocalPde_recipNonzeroAnsatz2_eq_zero r ρ m beta k g a (by norm_num)
      (fun y _ ↦ differentiableAt_id) (by simp [z]) (by simp [z, m])
      (by rw [hid1]; exact differentiableAt_const 1) (hode _)
  have hpap : recipNonzeroPaperOde2 r ρ beta k g a id 1 = 3 / 4 := by
    rw [recipNonzeroPaperOde2_def, hd1 1, hd2 1, hg]; norm_num [r, ρ, beta, k, a]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hg, by rw [hg]; norm_num,
    by simp [z, m], hode, hpde, hpap⟩

/-! ### Erratum 9 (`main.tex:450`): 2.2.3 Euler ODE omits `(b - 1)` factor -/

/-- Literal printed Euler ODE in Subsection 2.2.3 (`main.tex:448-450`), omitting `(b - 1)`. -/
@[expose] noncomputable def recipNonzeroPaperOde3 (r ρ beta k g b : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  4 * beta ^ 2 * g ^ 2 * h ^ 2 * deriv (deriv w) h +
    2 * g * beta * (g * (2 * b * k * ρ + beta) + 4 * r * beta * (b - 1)) * h * deriv w h +
    (b * (k ^ 2 * g ^ 2 + 4 * r ^ 2 * beta ^ 2 + 4 * k * g * r * ρ * beta) -
      2 * r * beta ^ 2 * (2 * r + g)) * w h

lemma recipNonzeroPaperOde3_def (r ρ beta k g b : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroPaperOde3 r ρ beta k g b w h =
      4 * beta ^ 2 * g ^ 2 * h ^ 2 * deriv (deriv w) h +
        2 * g * beta * (g * (2 * b * k * ρ + beta) + 4 * r * beta * (b - 1)) * h * deriv w h +
        (b * (k ^ 2 * g ^ 2 + 4 * r ^ 2 * beta ^ 2 + 4 * k * g * r * ρ * beta) -
          2 * r * beta ^ 2 * (2 * r + g)) * w h := rfl

/-- **Erratum 9** (`main.tex:450`): at `b = 1`, `w = fun _ ↦ 1` satisfies `recipNonzeroOde3` and
`bsmReciprocalPde`, whereas `recipNonzeroPaperOde3 ... (fun _ ↦ 1) 1 = 20 ≠ 0`. -/
theorem erratum9_recipNonzero_ode3_b_sub_one :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 1
    let alpha : ℝ := 1; let beta : ℝ := 1; let k : ℝ := 2; let b : ℝ := 1
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 2 ∧ g ≠ 0 ∧ (z, (0 : ℝ)) ∈ bsmReciprocalDomain m ∧
      (∀ h : ℝ, recipNonzeroOde3 r ρ beta k g b (fun _ ↦ 1) h = 0) ∧
      bsmReciprocalPde r ρ m beta k g
        (jet3Ext (recipNonzeroAnsatz3 r g b m (fun _ ↦ 1)) z) = 0 ∧
      recipNonzeroPaperOde3 r ρ beta k g b (fun _ ↦ 1) 1 = 20 := by
  intro r ρ m mu alpha beta k b g z
  have hg : g = 2 := by simp [g, bsmReciprocalSlope_def, r, ρ, mu, alpha, beta, k]
  have hode : ∀ h : ℝ, recipNonzeroOde3 r ρ beta k g b (fun _ ↦ 1) h = 0 := fun h ↦ by
    simp [recipNonzeroOde3_def, b]
  have hc1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun x ↦ deriv_const x 1
  have hpde : bsmReciprocalPde r ρ m beta k g
      (jet3Ext (recipNonzeroAnsatz3 r g b m (fun _ ↦ 1)) z) = 0 :=
    bsmReciprocalPde_recipNonzeroAnsatz3_eq_zero r ρ m beta k g b (by rw [hg]; norm_num)
      (fun y _ ↦ differentiableAt_const 1) (by simp [z]) (by simp [z, m])
      (by rw [hc1]; exact differentiableAt_const 0) (hode _)
  have hpap : recipNonzeroPaperOde3 r ρ beta k g b (fun _ ↦ 1) 1 = 20 := by
    simp [recipNonzeroPaperOde3_def, hg, r, ρ, beta, k, b]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by rw [hg]; norm_num, by simp [z, m], hode,
    hpde, hpap⟩

/-! ### Erratum 10 (`main.tex:479`): 2.2.4 Bessel order `n` radicand `- 4 k (4 β ρ - k) b` -/

/-- Literal Bessel solution in Subsection 2.2.4 (`main.tex:475-479`), with radicand
`4 (ρ² - 1) k² b² - 4 k (4 β ρ - k) b + β²` inside `n`. -/
@[expose] noncomputable def recipNonzeroPaperBesselSol (r ρ beta k g b p C₁ C₂ h : ℝ) : ℝ :=
  let γ := ((4 * r * (b - 1) + 3 * g) * beta + 2 * b * k * g * ρ) / (4 * g * beta)
  let n := Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 - 4 * k * (4 * beta * ρ - k) * b +
    beta ^ 2) / (2 * beta)
  let ξ := Real.sqrt (2 * p * h) / beta
  h ^ γ * (C₁ * Real.besselJ n ξ + C₂ * Real.besselY n ξ)

lemma recipNonzeroPaperBesselSol_def (r ρ beta k g b p C₁ C₂ h : ℝ) :
    recipNonzeroPaperBesselSol r ρ beta k g b p C₁ C₂ h =
      h ^ (((4 * r * (b - 1) + 3 * g) * beta + 2 * b * k * g * ρ) / (4 * g * beta)) *
        (C₁ * Real.besselJ
            (Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 - 4 * k * (4 * beta * ρ - k) * b +
              beta ^ 2) / (2 * beta))
            (Real.sqrt (2 * p * h) / beta) +
          C₂ * Real.besselY
            (Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 - 4 * k * (4 * beta * ρ - k) * b +
              beta ^ 2) / (2 * beta))
            (Real.sqrt (2 * p * h) / beta)) := rfl

/-- **Erratum 10** (`main.tex:479`): `recipNonzeroPaperBesselSol` reduces on `0 < h` to
`√(2 / π) * h * sin (√h)` at `n = 1 / 2`, failing `recipNonzeroOde4` (`-16 * √(2/π) * sin 1 < 0`)
and `bsmReciprocalPde` (`≠ 0`), whereas `recipNonzeroBesselSol` solves both. -/
theorem erratum10_recipNonzero_bessel_order :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 1
    let alpha : ℝ := 1; let beta : ℝ := 1; let k : ℝ := 4; let b : ℝ := 2 / 3
    let p : ℝ := 1 / 2; let g := bsmReciprocalSlope r ρ mu alpha beta k
    let wp := recipNonzeroPaperBesselSol r ρ beta k g b p 1 0
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ k ≠ 0 ∧ 0 < beta ∧ 0 < p ∧ g = 2 ∧
      0 ≤ 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2 ∧
      (z, (0 : ℝ)) ∈ bsmReciprocalDomain m ∧
      recipNonzeroOde4 r ρ beta k g b p wp 1 = -16 * Real.sqrt (2 / Real.pi) * Real.sin 1 ∧
      recipNonzeroOde4 r ρ beta k g b p wp 1 ≠ 0 ∧
      bsmReciprocalPde r ρ m beta k g
        (jet3Ext (recipNonzeroAnsatz4 r ρ m beta k g b p wp) z) ≠ 0 := by
  intro r ρ m mu alpha beta k b p g wp z
  have hg : g = 2 := by simp [g, bsmReciprocalSlope_def, r, ρ, mu, alpha, beta, k]
  let c : ℝ := Real.sqrt (2 / Real.pi)
  let we : ℝ → ℝ := fun h ↦ c * h * Real.sin (Real.sqrt h)
  have hwp_eq : ∀ h : ℝ, 0 < h → wp h = we h := fun h hh ↦ by
    rw [show wp h = recipNonzeroPaperBesselSol r ρ beta k g b p 1 0 h from rfl,
      recipNonzeroPaperBesselSol_def, hg]
    have hgam : (((4 * r * (b - 1) + 3 * 2) * beta + 2 * b * k * 2 * ρ) /
        (4 * 2 * beta) : ℝ) = 5 / 4 := by norm_num [r, b, beta, k, ρ]
    have hnp : Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 - 4 * k * (4 * beta * ρ - k) * b +
        beta ^ 2) / (2 * beta) = 1 / 2 := by norm_num [ρ, k, b, beta]
    have hxi : Real.sqrt (2 * p * h) / beta = Real.sqrt h := by norm_num [p, beta]
    rw [hgam, hnp, hxi, zero_mul, add_zero, one_mul,
      Real.besselJ_one_half (Real.sqrt_pos.mpr hh)]
    have hq4 : Real.sqrt (Real.sqrt h) = h ^ (1 / 4 : ℝ) := by
      have hsq : Real.sqrt h = (h ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, Real.sqrt_eq_rpow]; norm_num
      rw [hsq, Real.sqrt_sq (Real.rpow_nonneg hh.le _)]
    have h54 : h ^ (5 / 4 : ℝ) = h * h ^ (1 / 4 : ℝ) := by
      have hadd : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [hadd, Real.rpow_add hh, Real.rpow_one]
    have hdiv : Real.sqrt (2 / (Real.pi * Real.sqrt h)) =
        Real.sqrt (2 / Real.pi) / Real.sqrt (Real.sqrt h) := by
      rw [show (2 : ℝ) / (Real.pi * Real.sqrt h) = (2 / Real.pi) / Real.sqrt h by ring,
        Real.sqrt_div (div_nonneg two_pos.le Real.pi_pos.le)]
    have hq4_ne : h ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    rw [h54, hdiv, hq4]
    dsimp [we, c]; field_simp [hq4_ne]
  have hwe_d1 : ∀ h : ℝ, 0 < h → HasDerivAt we
      (c * (Real.sin (Real.sqrt h) + (Real.sqrt h / 2) * Real.cos (Real.sqrt h))) h := fun h hh ↦ by
    have hsq := Real.hasDerivAt_sqrt hh.ne'
    have hsin := (Real.hasDerivAt_sin (Real.sqrt h)).comp h hsq
    refine (((hasDerivAt_id' h).const_mul c).mul hsin).congr_deriv ?_
    have hsr : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    have hsq2 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    dsimp only [Function.comp_apply]
    field_simp [hsr]; linear_combination c * Real.cos (Real.sqrt h) * hsq2.symm
  have hwe_d2 : HasDerivAt
      (fun h ↦ c * (Real.sin (Real.sqrt h) + (Real.sqrt h / 2) * Real.cos (Real.sqrt h)))
      (c * ((3 / 4 : ℝ) * Real.cos 1 - (1 / 4 : ℝ) * Real.sin 1)) 1 := by
    have hsq := Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)
    have hsin := (Real.hasDerivAt_sin (Real.sqrt 1)).comp 1 hsq
    have hcos := (Real.hasDerivAt_cos (Real.sqrt 1)).comp 1 hsq
    refine ((hsin.add ((hsq.div_const 2).mul hcos)).const_mul c).congr_deriv ?_
    simp only [Function.comp_apply, Real.sqrt_one]; ring
  have hwp_diff : ∀ h : ℝ, 0 < h → DifferentiableAt ℝ wp h := fun h hh ↦ by
    have hev : wp =ᶠ[𝓝 h] we := (eventually_gt_nhds hh).mono fun s hs ↦ hwp_eq s hs
    exact hev.differentiableAt_iff.mpr (hwe_d1 h hh).differentiableAt
  have hev1 : wp =ᶠ[𝓝 1] we := (eventually_gt_nhds one_pos).mono fun s hs ↦ hwp_eq s hs
  have hd1_ev : deriv wp =ᶠ[𝓝 1]
      fun h ↦ c * (Real.sin (Real.sqrt h) + (Real.sqrt h / 2) * Real.cos (Real.sqrt h)) := by
    refine ((eventually_gt_nhds one_pos).and (eventually_eventually_nhds.mpr hev1)).mono
      fun s hs ↦ ?_
    have hev_s : wp =ᶠ[𝓝 s] we := (eventually_gt_nhds hs.1).mono fun t ht ↦ hwp_eq t ht
    rw [hev_s.deriv_eq, (hwe_d1 s hs.1).deriv]
  have hd1 : deriv wp 1 = c * (Real.sin 1 + (1 / 2 : ℝ) * Real.cos 1) := by
    simpa [Real.sqrt_one] using hd1_ev.eq_of_nhds
  have hd2 : deriv (deriv wp) 1 = c * ((3 / 4 : ℝ) * Real.cos 1 - (1 / 4 : ℝ) * Real.sin 1) := by
    rw [hd1_ev.deriv_eq, hwe_d2.deriv]
  have hdw2 : DifferentiableAt ℝ (deriv wp) 1 :=
    hd1_ev.differentiableAt_iff.mpr hwe_d2.differentiableAt
  have hode_val : recipNonzeroOde4 r ρ beta k g b p wp 1 =
      -16 * Real.sqrt (2 / Real.pi) * Real.sin 1 := by
    rw [recipNonzeroOde4_def, hd2, hd1, hwp_eq 1 one_pos, hg]
    dsimp [we, c, r, ρ, beta, k, b, p]; simp only [Real.sqrt_one]; ring
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  have hode_ne : recipNonzeroOde4 r ρ beta k g b p wp 1 ≠ 0 := by
    rw [hode_val]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hc_pos) hsin1).ne
  have hpde_ne : bsmReciprocalPde r ρ m beta k g
      (jet3Ext (recipNonzeroAnsatz4 r ρ m beta k g b p wp) z) ≠ 0 := by
    have hz_arg : (z 1 - m) ^ 2 * Real.exp (-g * z 2) = 1 := by simp [z, m]
    rw [bsmReciprocalPde_recipNonzeroAnsatz4 r ρ m beta k g b p (by rw [hg]; norm_num)
      (by norm_num) hwp_diff (by simp [z]) (by simp [z, m]) (by rw [hz_arg]; exact hdw2),
      hz_arg, hode_val]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero
      (Real.rpow_pos_of_pos (by simp [z]) _).ne'
      (Real.rpow_pos_of_pos (by simp [z, m]) _).ne') (Real.exp_ne_zero _))
      (by norm_num [z, m, hg])) (by rw [← hode_val]; exact hode_ne)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hg, by norm_num [ρ, k, b, beta],
    by simp [z, m], hode_val, hode_ne, hpde_ne⟩

/-! ### Erratum 11 (`main.tex:495`): 2.2.5 Euler ODE `2 g β²` instead of `2 (g - 4 r) β²` -/

/-- Literal printed Euler ODE in Subsection 2.2.5 (`main.tex:493-497`). -/
@[expose] noncomputable def recipNonzeroPaperOde5 (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  g ^ 2 * ((4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 -
      4 * beta * (g * k * ρ + 2 * beta * r) * a + 4 * beta ^ 2) * h ^ 2 * deriv (deriv w) h +
    g * (g * (4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 +
      (k ^ 2 * g ^ 2 + 8 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta -
        6 * g * r * beta ^ 2 - 4 * k * g ^ 2 * ρ * beta) * a + 2 * g * beta ^ 2) * h * deriv w h +
    2 * r * beta ^ 2 * (2 * r + g) * w h

lemma recipNonzeroPaperOde5_def (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroPaperOde5 r ρ beta k g a w h =
      g ^ 2 * ((4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 -
          4 * beta * (g * k * ρ + 2 * beta * r) * a + 4 * beta ^ 2) * h ^ 2 *
        deriv (deriv w) h +
        g * (g * (4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 +
          (k ^ 2 * g ^ 2 + 8 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta -
            6 * g * r * beta ^ 2 - 4 * k * g ^ 2 * ρ * beta) * a +
          2 * g * beta ^ 2) * h * deriv w h +
        2 * r * beta ^ 2 * (2 * r + g) * w h := rfl

/-- **Erratum 11** (`main.tex:495`): `w = id` solves `recipNonzeroOde5` everywhere and
`bsmReciprocalPde` at `z = ![1, 1, 0]`, whereas `recipNonzeroPaperOde5 ... id 1 = 16 ≠ 0`. -/
theorem erratum11_recipNonzero_ode5_g_sub_4r :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 1
    let alpha : ℝ := 1; let beta : ℝ := 1; let k : ℝ := 1; let a : ℝ := 0
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 2 ∧ g ≠ 0 ∧ (z, (0 : ℝ)) ∈ bsmReciprocalDomain m ∧
      (∀ h : ℝ, recipNonzeroOde5 r ρ beta k g a id h = 0) ∧
      bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz5 r g a m id) z) = 0 ∧
      recipNonzeroPaperOde5 r ρ beta k g a id 1 = 16 := by
  intro r ρ m mu alpha beta k a g z
  have hg : g = 2 := by simp [g, bsmReciprocalSlope_def, r, ρ, mu, alpha, beta, k]
  have hd1 : ∀ h : ℝ, deriv (id : ℝ → ℝ) h = 1 := fun h ↦ congrFun deriv_id'' h
  have hd2 : ∀ h : ℝ, deriv (deriv (id : ℝ → ℝ)) h = 0 := fun h ↦ by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext hd1, deriv_const]
  have hode : ∀ h : ℝ, recipNonzeroOde5 r ρ beta k g a id h = 0 := fun h ↦ by
    rw [recipNonzeroOde5_def, hd1 h, hd2 h, hg]; norm_num [r, ρ, beta, k, a]
  have hid1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext hd1
  have hpde : bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz5 r g a m id) z) = 0 :=
    bsmReciprocalPde_recipNonzeroAnsatz5_eq_zero r ρ m beta k g a (by rw [hg]; norm_num)
      (fun y _ ↦ differentiableAt_id) (by simp [z]) (by simp [z, m])
      (by rw [hid1]; exact differentiableAt_const 1) (hode _)
  have hpap : recipNonzeroPaperOde5 r ρ beta k g a id 1 = 16 := by
    rw [recipNonzeroPaperOde5_def, hd1 1, hd2 1, hg]; norm_num [r, ρ, beta, k, a]
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by rw [hg]; norm_num, by simp [z, m], hode,
    hpde, hpap⟩

/-! ### Erratum 12 (`main.tex:519`): 2.2.6 Euler ODE omits `2 g² β²` -/

/-- Literal printed Euler ODE in Subsection 2.2.6 (`main.tex:515-519`), omitting `2 g² β²` on `w`.
-/
@[expose] noncomputable def recipNonzeroPaperOde6 (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  g ^ 4 * beta ^ 2 * (a ^ 2 * (4 * r ^ 2 * beta ^ 2 + 4 * r * g * k * beta * ρ + k ^ 2 * g ^ 2) -
      4 * a * beta * (g * k * ρ + 2 * beta * r) + 4 * beta ^ 2) * h ^ 2 * deriv (deriv w) h +
    g ^ 3 * beta * (4 * g * (a * r - 1) ^ 2 * beta ^ 3 +
      2 * (a * r - 1) * (2 * a * g ^ 2 * k * ρ + 4 * r - 3 * g) * beta ^ 2 +
      a * g * k * (a * k * g ^ 2 + 4 * ρ * (r - g)) * beta + k ^ 2 * g ^ 2 * a) * h * deriv w h +
    (g - r) * (g - 2 * r) * w h

lemma recipNonzeroPaperOde6_def (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroPaperOde6 r ρ beta k g a w h =
      g ^ 4 * beta ^ 2 *
          (a ^ 2 * (4 * r ^ 2 * beta ^ 2 + 4 * r * g * k * beta * ρ + k ^ 2 * g ^ 2) -
          4 * a * beta * (g * k * ρ + 2 * beta * r) + 4 * beta ^ 2) * h ^ 2 *
        deriv (deriv w) h +
        g ^ 3 * beta * (4 * g * (a * r - 1) ^ 2 * beta ^ 3 +
          2 * (a * r - 1) * (2 * a * g ^ 2 * k * ρ + 4 * r - 3 * g) * beta ^ 2 +
          a * g * k * (a * k * g ^ 2 + 4 * ρ * (r - g)) * beta + k ^ 2 * g ^ 2 * a) * h *
          deriv w h +
        (g - r) * (g - 2 * r) * w h := rfl

/-- **Erratum 12** (`main.tex:519`): `w = id` solves `recipNonzeroOde6` everywhere and
`bsmReciprocalPde` at `z = ![1, 1, 0]`, whereas `recipNonzeroPaperOde6 ... id 1 = -3 ≠ 0`. -/
theorem erratum12_recipNonzero_ode6_factor :
    let r : ℝ := 2; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 1
    let alpha : ℝ := 1; let beta : ℝ := 1; let k : ℝ := 1; let a : ℝ := 0
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let z : Fin 3 → ℝ := ![1, 1, 0]
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 1 ∧ g ≠ 0 ∧ (z, (0 : ℝ)) ∈ bsmReciprocalDomain m ∧
      (∀ h : ℝ, recipNonzeroOde6 r ρ beta k g a id h = 0) ∧
      bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz6 r ρ m beta k g a id) z) = 0 ∧
      recipNonzeroPaperOde6 r ρ beta k g a id 1 = -3 := by
  intro r ρ m mu alpha beta k a g z
  have hg : g = 1 := by simp [g, bsmReciprocalSlope_def, r, ρ, mu, alpha, beta, k]; norm_num
  have hd1 : ∀ h : ℝ, deriv (id : ℝ → ℝ) h = 1 := fun h ↦ congrFun deriv_id'' h
  have hd2 : ∀ h : ℝ, deriv (deriv (id : ℝ → ℝ)) h = 0 := fun h ↦ by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext hd1, deriv_const]
  have hode : ∀ h : ℝ, recipNonzeroOde6 r ρ beta k g a id h = 0 := fun h ↦ by
    rw [recipNonzeroOde6_def, hd1 h, hd2 h, hg]; norm_num [r, ρ, beta, k, a]
  have hid1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext hd1
  have hpde : bsmReciprocalPde r ρ m beta k g
      (jet3Ext (recipNonzeroAnsatz6 r ρ m beta k g a id) z) = 0 :=
    bsmReciprocalPde_recipNonzeroAnsatz6_eq_zero r ρ m beta k g a (by rw [hg]; norm_num)
      (by norm_num) (fun y _ ↦ differentiableAt_id) (by simp [z]) (by simp [z, m])
      (by rw [hid1]; exact differentiableAt_const 1) (hode _)
  have hpap : recipNonzeroPaperOde6 r ρ beta k g a id 1 = -3 := by
    rw [recipNonzeroPaperOde6_def, hd1 1, hd2 1, hg]; norm_num [r, ρ, beta, k, a]
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by rw [hg]; norm_num, by simp [z, m], hode,
    hpde, hpap⟩

end Papers.arxiv_2212_12476
