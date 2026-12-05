module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.LeviCivitaCorrespondence
public import Papers.arxiv_2203_02950.ScalingCorrespondence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scaled ODE Uniqueness and Angular-Momentum Collision Characterization

Formalizes local-to-global Cauchy-Lipschitz uniqueness for the scaled synodic Levi-Civita RTBP and
Hill systems without a priori bounds on the comparison trajectory, Hill-lobe energy confinement
for both synodic and regularized systems, and the bidirectional angular-momentum characterization
of primary collision (`**Lemma 1**`, , `main.tex:645–681`) at both the scaled
and physical synodic levels under standard Lean axioms.

## Main declarations

- Local-to-global Cauchy-Lipschitz uniqueness: `eqOn_of_isScaledRTBPSolutionOn`,
  `eqOn_of_isScaledHillSolutionOn`.
- Scaled radial stationary/acceleration conditions and Lemma 1 characterizations:
  `IsScaledRTBPSolutionOn.radial_deriv_and_second_deriv_of_isLocalMin`,
  `IsScaledHillSolutionOn.radial_deriv_and_second_deriv_of_isLocalMin`,
  `angMom_eq_zero_iff_collision_of_radial_min_rtbp`,
  `angMom_eq_zero_iff_collision_of_radial_min_hill`,
  `IsScaledRTBPSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision`,
  `IsScaledHillSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision`,
  `IsScaledRTBPSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection`,
  `IsScaledHillSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection`.
- Hill-lobe energy confinement: `norm_sub_rtbpPrimary1_lt_of_jacobi_ge`,
  `norm_lt_of_hillJacobi_ge`, `IsRTBPLeviCivitaSolutionOn.norm_sq_lt_of_jacobi_ge`,
  `IsHillLeviCivitaSolutionOn.norm_sq_lt_of_jacobi_ge`,
  `IsScaledRTBPSolutionOn.sq_dist_lt_two_of_ejection`,
  `IsScaledHillSolutionOn.sq_dist_lt_two_of_ejection`.
- Physical synodic and pushforward Lemma 1 characterizations:
  `rtbp_ejection_angMom_ne_zero_of_isLocalMin`, `hill_ejection_angMom_ne_zero_of_isLocalMin`,
  `IsRTBPLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero`,
  `IsHillLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero`,
  `rtbp_synodic_ec_orbit_has_angMom_tendsto_zero`,
  `hill_synodic_ec_orbit_has_angMom_tendsto_zero`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- **Lemma 1** (, `main.tex:645–681`):
  `IsScaledRTBPSolutionOn.radial_deriv_and_second_deriv_of_isLocalMin`,
  `IsScaledHillSolutionOn.radial_deriv_and_second_deriv_of_isLocalMin`,
  `angMom_eq_zero_iff_collision_of_radial_min_rtbp`,
  `angMom_eq_zero_iff_collision_of_radial_min_hill`,
  `IsScaledRTBPSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision`,
  `IsScaledHillSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision`,
  `IsScaledRTBPSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection`,
  `IsScaledHillSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection`,
  `rtbp_ejection_angMom_ne_zero_of_isLocalMin`, `hill_ejection_angMom_ne_zero_of_isLocalMin`,
  `IsRTBPLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero`,
  `IsHillLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero`,
  `rtbp_synodic_ec_orbit_has_angMom_tendsto_zero`,
  `hill_synodic_ec_orbit_has_angMom_tendsto_zero`.
- Section 7 (`main.tex:1132–1201`) and Section 8 (`main.tex:1715–1727`), `\eqref{eqtbs}`,
  `\eqref{ic}`, `\eqref{eq:sistemaHillCanvi1}`: `eqOn_of_isScaledRTBPSolutionOn`,
  `eqOn_of_isScaledHillSolutionOn`, and Hill-lobe energy confinement bounds.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Local-to-global Cauchy-Lipschitz ODE uniqueness without a priori bounds -/

private lemma abs_le_two_of_sq_add_sq_le_four {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 4) :
    |a| ≤ 2 ∧ |b| ≤ 2 :=
  ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩,
   abs_le.mpr ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩⟩

private lemma sum_sq_le_sixteen_mul_of_coord_abs_le {M : ℝ} {u v : Fin 4 → ℝ}
    (h : ∀ i : Fin 4, |u i| ≤ M * ∑ j : Fin 4, |v j|) :
    ∑ i : Fin 4, (u i) ^ 2 ≤ (16 * M ^ 2) * ∑ j : Fin 4, (v j) ^ 2 := by
  have hS : 0 ≤ ∑ j : Fin 4, |v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : (∑ j : Fin 4, |v j|) ^ 2 ≤ 4 * ∑ j : Fin 4, (v j) ^ 2 := by
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 0| - |v 2|), sq_nonneg (|v 0| - |v 3|),
      sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 1| - |v 3|), sq_nonneg (|v 2| - |v 3|),
      sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), sq_abs (v 3)]
  have hi : ∀ i : Fin 4, (u i) ^ 2 ≤ (4 * M ^ 2) * ∑ j : Fin 4, (v j) ^ 2 := fun i ↦ by
    have h1 : (u i) ^ 2 ≤ (M * ∑ j : Fin 4, |v j|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    nlinarith [sq_nonneg M]
  simp only [Fin.sum_univ_four] at hi ⊢; linarith [hi 0, hi 1, hi 2, hi 3]

private lemma unpertF0_coord_lip_box {n : ℕ} {ξ : ℝ} (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5)
    {z₁ z₂ : Fin 4 → ℝ}
    (h₁ : z₁ 0 ^ 2 + z₁ 1 ^ 2 ≤ 4 ∧ |z₁ 2| ≤ 3 * (n : ℝ) ∧ |z₁ 3| ≤ 3 * (n : ℝ))
    (h₂ : z₂ 0 ^ 2 + z₂ 1 ^ 2 ≤ 4 ∧ |z₂ 2| ≤ 3 * (n : ℝ) ∧ |z₂ 3| ≤ 3 * (n : ℝ))
    (i : Fin 4) :
    |unpertF0 n ξ z₁ i - unpertF0 n ξ z₂ i| ≤
      (2000 * (n : ℝ) ^ 2) * ∑ j : Fin 4, |z₁ j - z₂ j| := by
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ3 : |ξ| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg ξ) (by linarith)
  have hξ6 : |ξ| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg ξ) (by linarith)
  obtain ⟨hu₁, hv₁⟩ := abs_le_two_of_sq_add_sq_le_four h₁.1
  obtain ⟨hu₂, hv₂⟩ := abs_le_two_of_sq_add_sq_le_four h₂.1
  set D := ∑ j : Fin 4, |z₁ j - z₂ j|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hDj : ∀ j : Fin 4, |z₁ j - z₂ j| ≤ D := fun j ↦ by
    fin_cases j <;>
      simp only [D, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      linarith [abs_nonneg (z₁ 0 - z₂ 0), abs_nonneg (z₁ 1 - z₂ 1),
        abs_nonneg (z₁ 2 - z₂ 2), abs_nonneg (z₁ 3 - z₂ 3)]
  set r₁ := z₁ 0 ^ 2 + z₁ 1 ^ 2; set r₂ := z₂ 0 ^ 2 + z₂ 1 ^ 2
  have hr₁_nn : 0 ≤ r₁ := by dsimp [r₁]; positivity
  have hr₂_nn : 0 ≤ r₂ := by dsimp [r₂]; positivity
  have hr_diff : |r₁ - r₂| ≤ 8 * D := by
    calc |r₁ - r₂| = |(z₁ 0 + z₂ 0) * (z₁ 0 - z₂ 0) + (z₁ 1 + z₂ 1) * (z₁ 1 - z₂ 1)| := by
          dsimp [r₁, r₂]; ring_nf
      _ ≤ |z₁ 0 + z₂ 0| * |z₁ 0 - z₂ 0| + |z₁ 1 + z₂ 1| * |z₁ 1 - z₂ 1| := by
          simpa only [abs_mul] using
            abs_add_le ((z₁ 0 + z₂ 0) * (z₁ 0 - z₂ 0)) ((z₁ 1 + z₂ 1) * (z₁ 1 - z₂ 1))
      _ ≤ 4 * D + 4 * D := add_le_add
          (mul_le_mul ((abs_add_le _ _).trans (by linarith)) (hDj 0) (abs_nonneg _) (by norm_num))
          (mul_le_mul ((abs_add_le _ _).trans (by linarith)) (hDj 1) (abs_nonneg _) (by norm_num))
      _ = 8 * D := by ring
  have hcubic : ∀ c : Fin 4, |z₁ c| ≤ 3 * (n : ℝ) → |r₁ * z₁ c - r₂ * z₂ c| ≤ 28 * (n : ℝ) * D :=
    fun c hbc ↦ by
      calc |r₁ * z₁ c - r₂ * z₂ c| = |(r₁ - r₂) * z₁ c + r₂ * (z₁ c - z₂ c)| := by ring_nf
        _ ≤ |r₁ - r₂| * |z₁ c| + r₂ * |z₁ c - z₂ c| := by
            have ha := abs_add_le ((r₁ - r₂) * z₁ c) (r₂ * (z₁ c - z₂ c))
            rwa [abs_mul, abs_mul, abs_of_nonneg hr₂_nn] at ha
        _ ≤ (8 * D) * (3 * (n : ℝ)) + 4 * D := add_le_add
            (mul_le_mul hr_diff hbc (abs_nonneg _) (by positivity))
            (mul_le_mul h₂.1 (hDj c) (abs_nonneg _) (by norm_num))
        _ ≤ 28 * (n : ℝ) * D := by nlinarith
  have hquint : ∀ c : Fin 4, |z₁ c| ≤ 2 → |r₁ ^ 2 * z₁ c - r₂ ^ 2 * z₂ c| ≤ 144 * D :=
    fun c hbc ↦ by
      calc |r₁ ^ 2 * z₁ c - r₂ ^ 2 * z₂ c| =
            |(r₁ + r₂) * (r₁ - r₂) * z₁ c + r₂ ^ 2 * (z₁ c - z₂ c)| := by ring_nf
        _ ≤ |(r₁ + r₂) * (r₁ - r₂) * z₁ c| + |r₂ ^ 2 * (z₁ c - z₂ c)| := abs_add_le _ _
        _ = (r₁ + r₂) * |r₁ - r₂| * |z₁ c| + r₂ ^ 2 * |z₁ c - z₂ c| := by
            simp only [abs_mul, abs_sq, abs_of_nonneg (add_nonneg hr₁_nn hr₂_nn)]
        _ ≤ 8 * (8 * D) * 2 + 16 * D := add_le_add
            (mul_le_mul
              (mul_le_mul (by linarith [h₁.1, h₂.1]) hr_diff (abs_nonneg _) (by norm_num))
              hbc (abs_nonneg _) (by positivity))
            (mul_le_mul (by nlinarith [h₂.1]) (hDj c) (abs_nonneg _) (by norm_num))
        _ = 144 * D := by ring
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  fin_cases i
  · have := hDj 2; simp only [Fin.zero_eta, Fin.isValue, unpertF0_apply_zero]; nlinarith
  · have := hDj 3; simp only [Fin.mk_one, Fin.isValue, unpertF0_apply_one]; nlinarith
  · change |unpertF0 n ξ z₁ 2 - unpertF0 n ξ z₂ 2| ≤ _
    rw [unpertF0_apply_two, unpertF0_apply_two]
    calc |-(n : ℝ) ^ 2 * z₁ 0 + 8 * r₁ * z₁ 3 * ξ ^ 3 + 12 * r₁ ^ 2 * z₁ 0 * ξ ^ 6 -
            (-(n : ℝ) ^ 2 * z₂ 0 + 8 * r₂ * z₂ 3 * ξ ^ 3 + 12 * r₂ ^ 2 * z₂ 0 * ξ ^ 6)|
        = |(-(n : ℝ) ^ 2) * (z₁ 0 - z₂ 0) + 8 * ((r₁ * z₁ 3 - r₂ * z₂ 3) * ξ ^ 3) +
            12 * ((r₁ ^ 2 * z₁ 0 - r₂ ^ 2 * z₂ 0) * ξ ^ 6)| := by ring_nf
      _ ≤ (n : ℝ) ^ 2 * |z₁ 0 - z₂ 0| + 8 * (|r₁ * z₁ 3 - r₂ * z₂ 3| * |ξ| ^ 3) +
            12 * (|r₁ ^ 2 * z₁ 0 - r₂ ^ 2 * z₂ 0| * |ξ| ^ 6) := by
          have ha1 := abs_add_le
            ((-(n : ℝ) ^ 2) * (z₁ 0 - z₂ 0) + 8 * ((r₁ * z₁ 3 - r₂ * z₂ 3) * ξ ^ 3))
            (12 * ((r₁ ^ 2 * z₁ 0 - r₂ ^ 2 * z₂ 0) * ξ ^ 6))
          have ha2 := abs_add_le ((-(n : ℝ) ^ 2) * (z₁ 0 - z₂ 0))
            (8 * ((r₁ * z₁ 3 - r₂ * z₂ 3) * ξ ^ 3))
          simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg hn_nn, Nat.abs_ofNat] at ha1 ha2
          linarith
      _ ≤ (n : ℝ) ^ 2 * D + 8 * ((28 * (n : ℝ) * D) * 1) + 12 * ((144 * D) * 1) := by
          gcongr
          · exact hDj 0
          · exact hcubic 3 h₁.2.2
          · exact hquint 0 hu₁
      _ ≤ (2000 * (n : ℝ) ^ 2) * D := by nlinarith
  · change |unpertF0 n ξ z₁ 3 - unpertF0 n ξ z₂ 3| ≤ _
    rw [unpertF0_apply_three, unpertF0_apply_three]
    calc |-(n : ℝ) ^ 2 * z₁ 1 - 8 * r₁ * z₁ 2 * ξ ^ 3 + 12 * r₁ ^ 2 * z₁ 1 * ξ ^ 6 -
            (-(n : ℝ) ^ 2 * z₂ 1 - 8 * r₂ * z₂ 2 * ξ ^ 3 + 12 * r₂ ^ 2 * z₂ 1 * ξ ^ 6)|
        = |(-(n : ℝ) ^ 2) * (z₁ 1 - z₂ 1) + (-(8 * ((r₁ * z₁ 2 - r₂ * z₂ 2) * ξ ^ 3))) +
            12 * ((r₁ ^ 2 * z₁ 1 - r₂ ^ 2 * z₂ 1) * ξ ^ 6)| := by ring_nf
      _ ≤ (n : ℝ) ^ 2 * |z₁ 1 - z₂ 1| + 8 * (|r₁ * z₁ 2 - r₂ * z₂ 2| * |ξ| ^ 3) +
            12 * (|r₁ ^ 2 * z₁ 1 - r₂ ^ 2 * z₂ 1| * |ξ| ^ 6) := by
          have ha1 := abs_add_le
            ((-(n : ℝ) ^ 2) * (z₁ 1 - z₂ 1) + (-(8 * ((r₁ * z₁ 2 - r₂ * z₂ 2) * ξ ^ 3))))
            (12 * ((r₁ ^ 2 * z₁ 1 - r₂ ^ 2 * z₂ 1) * ξ ^ 6))
          have ha2 := abs_add_le ((-(n : ℝ) ^ 2) * (z₁ 1 - z₂ 1))
            (-(8 * ((r₁ * z₁ 2 - r₂ * z₂ 2) * ξ ^ 3)))
          simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg hn_nn, Nat.abs_ofNat] at ha1 ha2
          linarith
      _ ≤ (n : ℝ) ^ 2 * D + 8 * ((28 * (n : ℝ) * D) * 1) + 12 * ((144 * D) * 1) := by
          gcongr
          · exact hDj 1
          · exact hcubic 2 h₁.2.1
          · exact hquint 1 hv₁
      _ ≤ (2000 * (n : ℝ) ^ 2) * D := by nlinarith

private lemma gronwall_box_eqOn {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {B : Set (Fin 4 → ℝ)} {K a b : ℝ}
    (hab : a ≤ b)
    (hF : ∀ z₁ ∈ B, ∀ z₂ ∈ B,
      ∑ i : Fin 4, (F z₁ i - F z₂ i) ^ 2 ≤ K * ∑ i : Fin 4, (z₁ i - z₂ i) ^ 2)
    {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hd₁ : ∀ t ∈ Icc a b, HasDerivWithinAt U₁ (F (U₁ t)) (Icc a b) t)
    (hd₂ : ∀ t ∈ Icc a b, HasDerivWithinAt U₂ (F (U₂ t)) (Icc a b) t)
    (hb₁ : ∀ t ∈ Icc a b, U₁ t ∈ B) (hb₂ : ∀ t ∈ Icc a b, U₂ t ∈ B)
    (ha : U₁ a = U₂ a) : ∀ t ∈ Icc a b, U₁ t = U₂ t := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(1 + K) * (t - a))
  let D : ℝ → ℝ := fun t ↦ ∑ i : Fin 4, (U₁ t i - U₂ t i) ^ 2
  have hg_d : ∀ t : ℝ, HasDerivWithinAt g (-(1 + K) * g t) (Icc a b) t := fun t ↦
    ((((hasDerivAt_id t).sub_const a).const_mul (-(1 + K))).exp.hasDerivWithinAt
      (s := Icc a b)).congr_deriv (by simp [g]; ring)
  have hD_i : ∀ t ∈ Icc a b, ∀ i : Fin 4,
      HasDerivWithinAt (fun s ↦ (U₁ s i - U₂ s i) ^ 2)
        (2 * (U₁ t i - U₂ t i) * (F (U₁ t) i - F (U₂ t) i)) (Icc a b) t := fun t ht i ↦
    (((hasDerivWithinAt_pi.mp (hd₁ t ht) i).sub
      (hasDerivWithinAt_pi.mp (hd₂ t ht) i)).pow 2).congr_deriv (by simp)
  have hD_d : ∀ t ∈ Icc a b, HasDerivWithinAt D
      (∑ i : Fin 4, 2 * (U₁ t i - U₂ t i) * (F (U₁ t) i - F (U₂ t) i)) (Icc a b) t :=
    fun t ht ↦ (HasDerivWithinAt.sum fun i (_ : i ∈ Finset.univ) ↦
      hD_i t ht i).congr_of_eventuallyEq (.of_forall fun s ↦ by simp [D]) (by simp [D])
  have hneg_d : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ -(g s * D s))
      (-((-(1 + K) * g t) * D t +
        g t * ∑ i : Fin 4, 2 * (U₁ t i - U₂ t i) * (F (U₁ t) i - F (U₂ t) i))) (Icc a b) t :=
    fun t ht ↦ ((hg_d t).mul (hD_d t ht)).neg
  have hmono : MonotoneOn (fun s ↦ -(g s * D s)) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht ↦ (hneg_d t ht).continuousWithinAt)
      (fun t ht ↦ (hneg_d t (interior_subset ht)).mono interior_subset) (fun t ht ↦ ?_)
    have htm := interior_subset ht
    have hlip := hF (U₁ t) (hb₁ t htm) (U₂ t) (hb₂ t htm)
    have hcs : ∑ i : Fin 4, 2 * (U₁ t i - U₂ t i) * (F (U₁ t) i - F (U₂ t) i) ≤
        D t + ∑ i : Fin 4, (F (U₁ t) i - F (U₂ t) i) ^ 2 := by
      simp only [D, Fin.sum_univ_four]
      nlinarith [sq_nonneg (U₁ t 0 - U₂ t 0 - (F (U₁ t) 0 - F (U₂ t) 0)),
        sq_nonneg (U₁ t 1 - U₂ t 1 - (F (U₁ t) 1 - F (U₂ t) 1)),
        sq_nonneg (U₁ t 2 - U₂ t 2 - (F (U₁ t) 2 - F (U₂ t) 2)),
        sq_nonneg (U₁ t 3 - U₂ t 3 - (F (U₁ t) 3 - F (U₂ t) 3))]
    have hg_pos : 0 < g t := Real.exp_pos _
    nlinarith
  intro t ht
  have h0 : D a = 0 := by simp [D, ha]
  have hle : -(g a * D a) ≤ -(g t * D t) := hmono (left_mem_Icc.mpr hab) ht ht.1
  rw [h0, mul_zero, neg_zero] at hle
  have hD_le : D t ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (Real.exp_pos _)
  ext i; refine sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  fin_cases i <;>
    · simp only [D, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] at hD_le ⊢
      linarith [sq_nonneg (U₁ t 0 - U₂ t 0), sq_nonneg (U₁ t 1 - U₂ t 1),
        sq_nonneg (U₁ t 2 - U₂ t 2), sq_nonneg (U₁ t 3 - U₂ t 3)]

private lemma eqOn_unpertF0_add_pert {n : ℕ} {ξ T_max T_col : ℝ} {pert : ℝ → ℝ → (Fin 4 → ℝ)}
    {U_ref U_any : ℝ → (Fin 4 → ℝ)}
    (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5) (hT_max : 0 < T_max) (hT_col : 0 < T_col)
    (hpert : ∀ u₁ v₁ u₂ v₂ : ℝ, u₁ ^ 2 + v₁ ^ 2 ≤ 4 → u₂ ^ 2 + v₂ ^ 2 ≤ 4 → ∀ i : Fin 4,
      |pert u₁ v₁ i - pert u₂ v₂ i| ≤ 500000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|))
    (hd_ref : ∀ T ∈ Icc 0 T_max,
      HasDerivWithinAt U_ref (unpertF0 n ξ (U_ref T) + pert (U_ref T 0) (U_ref T 1))
        (Icc 0 T_max) T)
    (hb : ∀ T ∈ Icc 0 T_max,
      U_ref T 0 ^ 2 + U_ref T 1 ^ 2 ≤ 2 ∧ |U_ref T 2| ≤ 2 * (n : ℝ) ∧ |U_ref T 3| ≤ 2 * (n : ℝ))
    (hd_any : ∀ T ∈ Icc 0 T_col,
      HasDerivWithinAt U_any (unpertF0 n ξ (U_any T) + pert (U_any T 0) (U_any T 1))
        (Icc 0 T_col) T)
    (hinit : U_any 0 = U_ref 0) :
    ∀ T ∈ Icc 0 (min T_col T_max), U_any T = U_ref T := by
  let F : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun z ↦ unpertF0 n ξ z + pert (z 0) (z 1)
  let T_end := min T_col T_max
  have hT_end : 0 < T_end := lt_min hT_col hT_max
  let B := {z : Fin 4 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ 4 ∧ |z 2| ≤ 3 * (n : ℝ) ∧ |z 3| ≤ 3 * (n : ℝ)}
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hξ6 : |ξ| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg ξ) (by linarith)
  have hF_lip : ∀ z₁ ∈ B, ∀ z₂ ∈ B,
      ∑ i : Fin 4, (F z₁ i - F z₂ i) ^ 2 ≤
        (16 * (502000 * (n : ℝ) ^ 2) ^ 2) * ∑ i : Fin 4, (z₁ i - z₂ i) ^ 2 :=
    fun z₁ hz₁ z₂ hz₂ ↦ by
      refine sum_sq_le_sixteen_mul_of_coord_abs_le fun i ↦ ?_
      set D := ∑ j : Fin 4, |z₁ j - z₂ j|
      have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsum : |z₁ 0 - z₂ 0| + |z₁ 1 - z₂ 1| ≤ D := by
        simp only [D, Fin.sum_univ_four]
        linarith [abs_nonneg (z₁ 2 - z₂ 2), abs_nonneg (z₁ 3 - z₂ 3)]
      have hf0 := unpertF0_coord_lip_box hn hξ hz₁ hz₂ i
      have hf1 := hpert (z₁ 0) (z₁ 1) (z₂ 0) (z₂ 1) hz₁.1 hz₂.1 i
      have htri := abs_add_le (unpertF0 n ξ z₁ i - unpertF0 n ξ z₂ i)
        (pert (z₁ 0) (z₁ 1) i - pert (z₂ 0) (z₂ 1) i)
      have htri' : |F z₁ i - F z₂ i| ≤ |unpertF0 n ξ z₁ i - unpertF0 n ξ z₂ i| +
          |pert (z₁ 0) (z₁ 1) i - pert (z₂ 0) (z₂ 1) i| := by
        dsimp [F]; convert htri using 2; ring
      have hf1_bd : |pert (z₁ 0) (z₁ 1) i - pert (z₂ 0) (z₂ 1) i| ≤ 500000 * D :=
        hf1.trans (by nlinarith [pow_nonneg (abs_nonneg ξ) 6,
          show 0 ≤ |z₁ 0 - z₂ 0| + |z₁ 1 - z₂ 1| by positivity])
      nlinarith
  have hd_any' : ∀ t ∈ Icc 0 T_end, HasDerivWithinAt U_any (F (U_any t)) (Icc 0 T_end) t :=
    fun t ht ↦ (hd_any t ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩).mono
      (Icc_subset_Icc_right (min_le_left _ _))
  have hd_ref' : ∀ t ∈ Icc 0 T_end, HasDerivWithinAt U_ref (F (U_ref t)) (Icc 0 T_end) t :=
    fun t ht ↦ (hd_ref t ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩).mono
      (Icc_subset_Icc_right (min_le_right _ _))
  have hb_ref : ∀ t ∈ Icc 0 T_end,
      U_ref t 0 ^ 2 + U_ref t 1 ^ 2 ≤ 2 ∧
        |U_ref t 2| ≤ 2 * (n : ℝ) ∧ |U_ref t 3| ≤ 2 * (n : ℝ) :=
    fun t ht ↦ hb t ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩
  let A := {τ ∈ Icc 0 T_end | ∀ t ∈ Icc 0 τ, U_any t = U_ref t}
  have h0A : 0 ∈ A := ⟨left_mem_Icc.mpr hT_end.le, fun t ht ↦ by
    rw [show t = 0 by linarith [ht.1, ht.2]]; exact hinit⟩
  have hbdd : BddAbove A := ⟨T_end, fun _ h ↦ h.1.2⟩
  set τs := sSup A
  have hτ0 : 0 ≤ τs := le_csSup hbdd h0A
  have hτT : τs ≤ T_end := csSup_le ⟨0, h0A⟩ fun _ h ↦ h.1.2
  have hcont_any : ContinuousOn U_any (Icc 0 T_end) := fun t ht ↦ (hd_any' t ht).continuousWithinAt
  have hcont_ref : ContinuousOn U_ref (Icc 0 T_end) := fun t ht ↦ (hd_ref' t ht).continuousWithinAt
  have h_eq_lt : ∀ t ∈ Ico 0 τs, U_any t = U_ref t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hinit
    · obtain ⟨τ, hτA, htτ⟩ := (lt_csSup_iff hbdd ⟨0, h0A⟩).mp ht.2
      exact hτA.2 t ⟨ht.1, htτ.le⟩
  have h_eq_τs : U_any τs = U_ref τs := by
    rcases eq_or_lt_of_le hτ0 with h0 | hpos
    · rw [← h0]; exact hinit
    · let seq : ℕ → ℝ := fun k ↦ τs * (((k : ℝ) + 1) / ((k : ℝ) + 2))
      have hseq_mem : ∀ k : ℕ, seq k ∈ Icc 0 T_end := fun k ↦ by
        have hk2 : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
        refine ⟨by dsimp [seq]; positivity, ?_⟩
        calc seq k ≤ τs * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr hk2.le) hτ0
          _ ≤ T_end := by simpa using hτT
      have hseq_eq : ∀ k : ℕ, U_any (seq k) = U_ref (seq k) := fun k ↦
        h_eq_lt (seq k) ⟨(hseq_mem k).1,
          mul_lt_of_lt_one_right hpos ((div_lt_one (by linarith)).mpr (by linarith))⟩
      have htend : Tendsto seq atTop (𝓝 τs) := by
        have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1) using 2
          simp [one_div]; ring
        have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h0
        rw [sub_zero] at h1
        have h2 : Tendsto (fun k : ℕ ↦ τs * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (τs * 1)) :=
          tendsto_const_nhds.mul h1
        rw [mul_one] at h2
        exact h2.congr fun k ↦ by dsimp [seq]; field_simp; ring
      have ha_lim := (hcont_any τs ⟨hτ0, hτT⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (.of_forall hseq_mem))
      have hr_lim := (hcont_ref τs ⟨hτ0, hτT⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (.of_forall hseq_mem))
      simp only [Function.comp_def, hseq_eq] at ha_lim
      exact tendsto_nhds_unique ha_lim hr_lim
  have hτs_eq : τs = T_end := by
    by_contra hne
    have hlt : τs < T_end := lt_of_le_of_ne hτT hne
    let φ : ℝ → ℝ := fun t ↦ max (U_any t 0 ^ 2 + U_any t 1 ^ 2 - 4)
      (max (|U_any t 2| - 3 * (n : ℝ)) (|U_any t 3| - 3 * (n : ℝ)))
    have hφ_cont : ContinuousOn φ (Icc 0 T_end) := by
      have hc0 := (continuous_apply 0).comp_continuousOn hcont_any
      have hc1 := (continuous_apply 1).comp_continuousOn hcont_any
      have hc2 := (continuous_apply 2).comp_continuousOn hcont_any
      have hc3 := (continuous_apply 3).comp_continuousOn hcont_any
      exact ((hc0.pow 2).add (hc1.pow 2) |>.sub continuousOn_const).sup
        ((hc2.abs.sub continuousOn_const).sup (hc3.abs.sub continuousOn_const))
    have hφ_neg : φ τs < 0 := by
      have hbr := hb_ref τs ⟨hτ0, hτT⟩
      dsimp [φ]; rw [h_eq_τs]
      exact max_lt (by linarith [hbr.1]) (max_lt (by linarith [hbr.2.1]) (by linarith [hbr.2.2]))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hφ_cont τs ⟨hτ0, hτT⟩) (-φ τs) (neg_pos.mpr hφ_neg)
    let b := min T_end (τs + δ / 2)
    have hτb : τs < b := lt_min hlt (by linarith)
    have hbT : b ≤ T_end := min_le_left _ _
    have hsub : Icc τs b ⊆ Icc 0 T_end := fun t ht ↦ ⟨le_trans hτ0 ht.1, le_trans ht.2 hbT⟩
    have hb_any : ∀ t ∈ Icc τs b, U_any t ∈ B := fun t ht ↦ by
      have hdist : dist t τs < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_right T_end (τs + δ / 2)]
      have hφt : φ t < 0 := by
        have hd := hδ (hsub ht) hdist; rw [Real.dist_eq, abs_lt] at hd; linarith
      dsimp [φ] at hφt
      have h1 := lt_of_le_of_lt (le_max_left _ _) hφt
      have h2 := lt_of_le_of_lt (le_max_right _ _) hφt
      exact ⟨by linarith,
        by linarith [le_max_left (|U_any t 2| - 3 * (n : ℝ)) (|U_any t 3| - 3 * (n : ℝ))],
        by linarith [le_max_right (|U_any t 2| - 3 * (n : ℝ)) (|U_any t 3| - 3 * (n : ℝ))]⟩
    have hb_refB : ∀ t ∈ Icc τs b, U_ref t ∈ B := fun t ht ↦ by
      have h := hb_ref t (hsub ht)
      exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
    have heq_sub := gronwall_box_eqOn hτb.le hF_lip
      (fun t ht ↦ (hd_any' t (hsub ht)).mono hsub)
      (fun t ht ↦ (hd_ref' t (hsub ht)).mono hsub) hb_any hb_refB h_eq_τs
    have hbA : b ∈ A := ⟨⟨le_trans hτ0 hτb.le, hbT⟩, fun t ht ↦ by
      rcases le_or_gt t τs with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact h_eq_τs
        · exact h_eq_lt t ⟨ht.1, hlt'⟩
      · exact heq_sub t ⟨hgt.le, ht.2⟩⟩
    linarith [le_csSup hbdd hbA]
  intro t ht; change t ∈ Icc 0 T_end at ht; rw [← hτs_eq] at ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact h_eq_τs
  · exact h_eq_lt t ⟨ht.1, hlt⟩

/-- **Local-to-global uniqueness for scaled RTBP trajectories without a priori bounds**:
if a reference trajectory `U_ref` remains in `u ^ 2 + v ^ 2 ≤ 2`, `|u'| ≤ 2n`, `|v'| ≤ 2n` on
`[0, T_max]` (`μ ∈ (0, 1)`, `1 ≤ n`, `|ξ| ≤ 1 / 5`) and any comparison trajectory `U_any` solves
`IsScaledRTBPSolutionOn` on `[0, T_col]` with `U_any 0 = U_ref 0`, then `U_any` and `U_ref` agree
identically on `[0, min T_col T_max]`. -/
theorem eqOn_of_isScaledRTBPSolutionOn {μ ξ T_max T_col : ℝ} {n : ℕ}
    {U_ref U_any : ℝ → (Fin 4 → ℝ)}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5) (hT_max : 0 < T_max) (hT_col : 0 < T_col)
    (href : IsScaledRTBPSolutionOn μ n ξ (Icc 0 T_max) U_ref)
    (hb : ∀ T ∈ Icc 0 T_max,
      U_ref T 0 ^ 2 + U_ref T 1 ^ 2 ≤ 2 ∧ |U_ref T 2| ≤ 2 * (n : ℝ) ∧ |U_ref T 3| ≤ 2 * (n : ℝ))
    (hany : IsScaledRTBPSolutionOn μ n ξ (Icc 0 T_col) U_any)
    (hinit : U_any 0 = U_ref 0) :
    ∀ T ∈ Icc 0 (min T_col T_max), U_any T = U_ref T :=
  eqOn_unpertF0_add_pert (pert := fun u v ↦ μ • scaledF1 μ n ξ u v)
    hn hξ hT_max hT_col (fun u₁ v₁ u₂ v₂ hu₁ hu₂ i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hμ.1]
      calc μ * |scaledF1 μ n ξ u₁ v₁ i - scaledF1 μ n ξ u₂ v₂ i|
          ≤ 1 * (500000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|)) :=
            mul_le_mul hμ.2.le (abs_scaledF1_sub_scaledF1_le hμ hn hu₁ hu₂ hξ i)
              (abs_nonneg _) zero_le_one
        _ = 500000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := one_mul _)
    href.2 hb hany.2 hinit

/-- **Local-to-global uniqueness for scaled Hill trajectories without a priori bounds**:
if a reference trajectory `U_ref` remains in `u ^ 2 + v ^ 2 ≤ 2`, `|u'| ≤ 2n`, `|v'| ≤ 2n` on
`[0, T_max]` (`1 ≤ n`, `|ξ| ≤ 1 / 5`) and any comparison trajectory `U_any` solves
`IsScaledHillSolutionOn` on `[0, T_col]` with `U_any 0 = U_ref 0`, then `U_any` and `U_ref` agree
identically on `[0, min T_col T_max]`. -/
theorem eqOn_of_isScaledHillSolutionOn {ξ T_max T_col : ℝ} {n : ℕ}
    {U_ref U_any : ℝ → (Fin 4 → ℝ)}
    (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5) (hT_max : 0 < T_max) (hT_col : 0 < T_col)
    (href : IsScaledHillSolutionOn n ξ (Icc 0 T_max) U_ref)
    (hb : ∀ T ∈ Icc 0 T_max,
      U_ref T 0 ^ 2 + U_ref T 1 ^ 2 ≤ 2 ∧ |U_ref T 2| ≤ 2 * (n : ℝ) ∧ |U_ref T 3| ≤ 2 * (n : ℝ))
    (hany : IsScaledHillSolutionOn n ξ (Icc 0 T_col) U_any)
    (hinit : U_any 0 = U_ref 0) :
    ∀ T ∈ Icc 0 (min T_col T_max), U_any T = U_ref T :=
  eqOn_unpertF0_add_pert (pert := leadF1 ξ)
    hn hξ hT_max hT_col (fun _ _ _ _ hu₁ hu₂ i ↦ abs_leadF1_sub_leadF1_le (ξ := ξ) hu₁ hu₂ i)
    href hb hany hinit

/-! ### 2. Angular-momentum characterization of primary collision at a distance minimum -/

private lemma radial_min_first_second_deriv {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hF0 : ∀ z, F z 0 = z 2) (hF1 : ∀ z, F z 1 = z 3)
    {T_max T_min : ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hdU : ∀ T ∈ Icc 0 T_max, HasDerivWithinAt U (F (U T)) (Icc 0 T_max) T)
    (hTmin : T_min ∈ Ioo 0 T_max)
    (hmin : IsLocalMin (fun T ↦ U T 0 ^ 2 + U T 1 ^ 2) T_min) :
    U T_min 0 * U T_min 2 + U T_min 1 * U T_min 3 = 0 ∧
      0 ≤ U T_min 0 * F (U T_min) 2 + U T_min 2 ^ 2 +
        U T_min 1 * F (U T_min) 3 + U T_min 3 ^ 2 := by
  let R : ℝ → ℝ := fun T ↦ U T 0 ^ 2 + U T 1 ^ 2
  let dR : ℝ → ℝ := fun T ↦ 2 * (U T 0 * U T 2 + U T 1 * U T 3)
  let ddR : ℝ → ℝ := fun T ↦
    2 * (U T 0 * F (U T) 2 + U T 2 ^ 2 + U T 1 * F (U T) 3 + U T 3 ^ 2)
  have hdc : ∀ T ∈ Icc 0 T_max, ∀ i : Fin 4,
      HasDerivWithinAt (fun s ↦ U s i) (F (U T) i) (Icc 0 T_max) T := fun T hT i ↦
    (hasDerivWithinAt_pi.mp (hdU T hT)) i
  have hR_d : ∀ T ∈ Icc 0 T_max, HasDerivWithinAt R (dR T) (Icc 0 T_max) T := fun T hT ↦ by
    have h0 := hdc T hT 0; rw [hF0] at h0
    have h1 := hdc T hT 1; rw [hF1] at h1
    exact ((h0.pow 2).add (h1.pow 2)).congr_deriv (by dsimp [dR]; ring)
  have hdR_d : ∀ T ∈ Icc 0 T_max, HasDerivWithinAt dR (ddR T) (Icc 0 T_max) T := fun T hT ↦ by
    have h0 := hdc T hT 0; rw [hF0] at h0
    have h1 := hdc T hT 1; rw [hF1] at h1
    exact (((h0.mul (hdc T hT 2)).add (h1.mul (hdc T hT 3))).const_mul 2).congr_deriv
      (by dsimp [ddR]; ring)
  have hnhds : Icc 0 T_max ∈ 𝓝 T_min :=
    Filter.mem_of_superset (Ioo_mem_nhds hTmin.1 hTmin.2) Ioo_subset_Icc_self
  have hdR0 : dR T_min = 0 :=
    hmin.hasDerivAt_eq_zero ((hR_d T_min (Ioo_subset_Icc_self hTmin)).hasDerivAt hnhds)
  refine ⟨by dsimp [dR] at hdR0; linarith, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hddR_neg : ddR T_min < 0 := by dsimp [ddR]; linarith
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope_zero.mp
      ((hdR_d T_min (Ioo_subset_Icc_self hTmin)).hasDerivAt hnhds))
    (-ddR T_min) (neg_pos.mpr hddR_neg)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hmin
  let δ := min δ₁ (T_max - T_min)
  let h := min (δ / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hTmin.2)
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  have hδ_le : δ ≤ T_max - T_min := min_le_right _ _
  have hsub : Icc T_min (T_min + h) ⊆ Icc 0 T_max := fun t ht ↦
    ⟨le_trans hTmin.1.le ht.1, by linarith [ht.2, min_le_left (δ / 2) (ε / 2), hδ_le]⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope R dR (by linarith : T_min < T_min + h)
    (fun t ht ↦ (hR_d t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht ↦ (hR_d t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hsub)))
  have hct_pos : 0 < c - T_min := sub_pos.mpr hc_mem.1
  have hct_lt : c - T_min < δ₁ := by
    linarith [hc_mem.2, min_le_left (δ / 2) (ε / 2), min_le_left δ₁ (T_max - T_min)]
  have hsl := hslope (x := c - T_min) (Set.mem_compl_singleton_iff.mpr hct_pos.ne')
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hct_pos]; exact hct_lt)
  rw [Real.dist_eq, abs_lt] at hsl
  have hdRc_neg : dR c < 0 := by
    have h1 : (c - T_min)⁻¹ * dR c - ddR T_min < -ddR T_min := by
      simpa [smul_eq_mul, add_sub_cancel, hdR0] using hsl.2
    nlinarith [inv_pos.mpr hct_pos]
  have hR_lt : R (T_min + h) < R T_min := by
    rw [hc_eq, div_lt_iff₀ (by linarith : 0 < (T_min + h) - T_min)] at hdRc_neg; linarith
  have hR_ge : R T_min ≤ R (T_min + h) := hε (y := T_min + h) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
    linarith [min_le_right (δ / 2) (ε / 2)])
  linarith

/-- First and second radial derivatives at an interior local minimum of squared distance along a
scaled RTBP trajectory. -/
theorem IsScaledRTBPSolutionOn.radial_deriv_and_second_deriv_of_isLocalMin {μ ξ T_max T_min : ℝ}
    {n : ℕ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n ξ (Icc 0 T_max) U) (hTmin : T_min ∈ Ioo 0 T_max)
    (hmin : IsLocalMin (fun T ↦ U T 0 ^ 2 + U T 1 ^ 2) T_min) :
    U T_min 0 * U T_min 2 + U T_min 1 * U T_min 3 = 0 ∧
      0 ≤ U T_min 0 * scaledRTBPField μ n ξ (U T_min) 2 + U T_min 2 ^ 2 +
        U T_min 1 * scaledRTBPField μ n ξ (U T_min) 3 + U T_min 3 ^ 2 :=
  radial_min_first_second_deriv (scaledRTBPField_apply_zero μ n ξ)
    (scaledRTBPField_apply_one μ n ξ) hsol.2 hTmin hmin

/-- First and second radial derivatives at an interior local minimum of squared distance along a
scaled Hill trajectory. -/
theorem IsScaledHillSolutionOn.radial_deriv_and_second_deriv_of_isLocalMin {ξ T_max T_min : ℝ}
    {n : ℕ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n ξ (Icc 0 T_max) U) (hTmin : T_min ∈ Ioo 0 T_max)
    (hmin : IsLocalMin (fun T ↦ U T 0 ^ 2 + U T 1 ^ 2) T_min) :
    U T_min 0 * U T_min 2 + U T_min 1 * U T_min 3 = 0 ∧
      0 ≤ U T_min 0 * scaledHillField n ξ (U T_min) 2 + U T_min 2 ^ 2 +
        U T_min 1 * scaledHillField n ξ (U T_min) 3 + U T_min 3 ^ 2 :=
  radial_min_first_second_deriv (scaledHillField_apply_zero n ξ)
    (scaledHillField_apply_one n ξ) hsol hTmin hmin

private lemma angMom_eq_zero_iff_collision_core {n : ℕ} {ξ u v du dv p2 p3 : ℝ}
    (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 12) (huv : u ^ 2 + v ^ 2 ≤ 4)
    (hp2 : |p2| ≤ 500000 * |ξ| ^ 6 * (|u| + |v|))
    (hp3 : |p3| ≤ 500000 * |ξ| ^ 6 * (|u| + |v|))
    (hrad0 : u * du + v * dv = 0)
    (hrad2 : 0 ≤ u * (-(n : ℝ) ^ 2 * u + 8 * (u ^ 2 + v ^ 2) * dv * ξ ^ 3 +
        12 * (u ^ 2 + v ^ 2) ^ 2 * u * ξ ^ 6 + p2) + du ^ 2 +
      v * (-(n : ℝ) ^ 2 * v - 8 * (u ^ 2 + v ^ 2) * du * ξ ^ 3 +
        12 * (u ^ 2 + v ^ 2) ^ 2 * v * ξ ^ 6 + p3) + dv ^ 2) :
    u * dv - v * du = 0 ↔ (u = 0 ∧ v = 0) := by
  refine ⟨fun hang ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]; ring⟩
  by_contra hnc
  have hr2_pos : 0 < u ^ 2 + v ^ 2 := by
    rcases lt_or_eq_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with hpos | heq
    · exact hpos
    · exfalso; exact hnc ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v]),
        sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])⟩
  have hlag : (u ^ 2 + v ^ 2) * (du ^ 2 + dv ^ 2) = 0 := by
    linear_combination (u * du + v * dv) * hrad0 + (u * dv - v * du) * hang
  have hd_zero : du ^ 2 + dv ^ 2 = 0 := (mul_eq_zero.mp hlag).resolve_left hr2_pos.ne'
  have hdu0 : du = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg du, sq_nonneg dv])
  have hdv0 : dv = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg du, sq_nonneg dv])
  rw [hdu0, hdv0] at hrad2
  have hξ6 : |ξ| ^ 6 ≤ (1 / 12 : ℝ) ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
  have hξ6_eq : ξ ^ 6 ≤ |ξ| ^ 6 := by rw [← abs_pow]; exact le_abs_self _
  have habs_sq : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have hp_bd : |u * p2 + v * p3| ≤ 1000000 * |ξ| ^ 6 * (u ^ 2 + v ^ 2) := by
    have htri := abs_add_le (u * p2) (v * p3); rw [abs_mul, abs_mul] at htri
    nlinarith [abs_nonneg u, abs_nonneg v, pow_nonneg (abs_nonneg ξ) 6]
  have hp_le : u * p2 + v * p3 ≤ 1000000 * |ξ| ^ 6 * (u ^ 2 + v ^ 2) :=
    (le_abs_self _).trans hp_bd
  have hquart : (u ^ 2 + v ^ 2) ^ 3 * ξ ^ 6 ≤ 16 * |ξ| ^ 6 * (u ^ 2 + v ^ 2) := by
    have h1 : (u ^ 2 + v ^ 2) ^ 2 ≤ 16 := by nlinarith
    calc (u ^ 2 + v ^ 2) ^ 3 * ξ ^ 6 = (u ^ 2 + v ^ 2) ^ 2 * ((u ^ 2 + v ^ 2) * ξ ^ 6) := by ring
      _ ≤ 16 * ((u ^ 2 + v ^ 2) * |ξ| ^ 6) := by gcongr
      _ = 16 * |ξ| ^ 6 * (u ^ 2 + v ^ 2) := by ring
  have hn1_cast : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith [abs_nonneg (u * p2 + v * p3)]

/-- **Lemma 1** (, `main.tex:645–681`), pointwise scaled RTBP form: at a radial
stationary point with non-negative radial acceleration inside `u ^ 2 + v ^ 2 ≤ 4` (for
`μ ∈ (0, 1)`, `1 ≤ n`, `|ξ| ≤ 1 / 12`), vanishing angular momentum `u * dv - v * du = 0` is
equivalent to primary collision `u = 0 ∧ v = 0`. -/
theorem angMom_eq_zero_iff_collision_of_radial_min_rtbp {μ ξ u v du dv : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 12) (huv : u ^ 2 + v ^ 2 ≤ 4)
    (hrad0 : u * du + v * dv = 0)
    (hrad2 : 0 ≤ u * scaledRTBPField μ n ξ ![u, v, du, dv] 2 + du ^ 2 +
      v * scaledRTBPField μ n ξ ![u, v, du, dv] 3 + dv ^ 2) :
    u * dv - v * du = 0 ↔ (u = 0 ∧ v = 0) := by
  have hp : ∀ c : Fin 4, |μ * scaledF1 μ n ξ u v c| ≤ 500000 * |ξ| ^ 6 * (|u| + |v|) := fun c ↦ by
    rw [abs_mul, abs_of_pos hμ.1]
    have h0 : scaledF1 μ n ξ 0 0 c = 0 := by
      fin_cases c <;> simp [scaledF1_apply_zero, scaledF1_apply_one, scaledF1_apply_two,
        scaledF1_apply_three]
    have h := abs_scaledF1_sub_scaledF1_le (u₂ := 0) (v₂ := 0) hμ hn huv (by norm_num)
      (le_trans hξ (by norm_num)) c
    rw [h0, sub_zero, sub_zero, sub_zero] at h
    exact (mul_le_mul hμ.2.le h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [scaledRTBPField_two_eq, scaledRTBPField_three_eq] at hrad2
  exact angMom_eq_zero_iff_collision_core hn hξ huv (hp 2) (hp 3) hrad0 hrad2

/-- **Lemma 1** (, `main.tex:645–681`), pointwise scaled Hill form: at a radial
stationary point with non-negative radial acceleration inside `u ^ 2 + v ^ 2 ≤ 4` (for `1 ≤ n`,
`|ξ| ≤ 1 / 12`), vanishing angular momentum `u * dv - v * du = 0` is equivalent to primary
collision `u = 0 ∧ v = 0`. -/
theorem angMom_eq_zero_iff_collision_of_radial_min_hill {ξ u v du dv : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 12) (huv : u ^ 2 + v ^ 2 ≤ 4)
    (hrad0 : u * du + v * dv = 0)
    (hrad2 : 0 ≤ u * scaledHillField n ξ ![u, v, du, dv] 2 + du ^ 2 +
      v * scaledHillField n ξ ![u, v, du, dv] 3 + dv ^ 2) :
    u * dv - v * du = 0 ↔ (u = 0 ∧ v = 0) := by
  have hp : ∀ c : Fin 4, |leadF1 ξ u v c| ≤ 500000 * |ξ| ^ 6 * (|u| + |v|) := fun c ↦ by
    have h0 : leadF1 ξ 0 0 c = 0 := by
      fin_cases c <;>
        simp [leadF1_apply_zero, leadF1_apply_one, leadF1_apply_two, leadF1_apply_three]
    have h := abs_leadF1_sub_leadF1_le (ξ := ξ) (u₂ := 0) (v₂ := 0) huv (by norm_num) c
    rwa [h0, sub_zero, sub_zero, sub_zero] at h
  rw [scaledHillField_two_eq, scaledHillField_three_eq] at hrad2
  exact angMom_eq_zero_iff_collision_core hn hξ huv (hp 2) (hp 3) hrad0 hrad2

/-- **Lemma 1** (, `main.tex:645–681`), trajectory scaled RTBP form: along a
scaled RTBP trajectory with `μ ∈ (0, 1)`, `1 ≤ n`, `|ξ| ≤ 1 / 12`, and
`U T_min 0 ^ 2 + U T_min 1 ^ 2 ≤ 4` at an interior point `T_min ∈ Ioo 0 T_max`, being a local
minimum of squared distance with zero angular momentum is equivalent to primary collision
`U T_min 0 = 0 ∧ U T_min 1 = 0`. -/
theorem IsScaledRTBPSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision {μ ξ T_max T_min : ℝ}
    {n : ℕ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n ξ (Icc 0 T_max) U)
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 12)
    (hTmin : T_min ∈ Ioo 0 T_max) (huv : U T_min 0 ^ 2 + U T_min 1 ^ 2 ≤ 4) :
    (IsLocalMin (fun T ↦ U T 0 ^ 2 + U T 1 ^ 2) T_min ∧
        U T_min 0 * U T_min 3 - U T_min 1 * U T_min 2 = 0) ↔
      (U T_min 0 = 0 ∧ U T_min 1 = 0) := by
  refine ⟨fun ⟨hmin, hang⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · obtain ⟨hrad0, hrad2⟩ := hsol.radial_deriv_and_second_deriv_of_isLocalMin hTmin hmin
    have hvec : ![U T_min 0, U T_min 1, U T_min 2, U T_min 3] = U T_min := by
      ext i; fin_cases i <;> rfl
    rw [← hvec] at hrad2
    exact (angMom_eq_zero_iff_collision_of_radial_min_rtbp hμ hn hξ huv hrad0 hrad2).mp hang
  · refine ⟨Filter.Eventually.of_forall fun T ↦ ?_, by rw [hu, hv]; ring⟩
    simp only [hu, hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    positivity

/-- **Lemma 1** (, `main.tex:645–681`), trajectory scaled Hill form: along a
scaled Hill trajectory with `1 ≤ n`, `|ξ| ≤ 1 / 12`, and `U T_min 0 ^ 2 + U T_min 1 ^ 2 ≤ 4` at an
interior point `T_min ∈ Ioo 0 T_max`, being a local minimum of squared distance with zero angular
momentum is equivalent to primary collision `U T_min 0 = 0 ∧ U T_min 1 = 0`. -/
theorem IsScaledHillSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision {ξ T_max T_min : ℝ}
    {n : ℕ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n ξ (Icc 0 T_max) U)
    (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 12)
    (hTmin : T_min ∈ Ioo 0 T_max) (huv : U T_min 0 ^ 2 + U T_min 1 ^ 2 ≤ 4) :
    (IsLocalMin (fun T ↦ U T 0 ^ 2 + U T 1 ^ 2) T_min ∧
        U T_min 0 * U T_min 3 - U T_min 1 * U T_min 2 = 0) ↔
      (U T_min 0 = 0 ∧ U T_min 1 = 0) := by
  refine ⟨fun ⟨hmin, hang⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · obtain ⟨hrad0, hrad2⟩ := hsol.radial_deriv_and_second_deriv_of_isLocalMin hTmin hmin
    have hvec : ![U T_min 0, U T_min 1, U T_min 2, U T_min 3] = U T_min := by
      ext i; fin_cases i <;> rfl
    rw [← hvec] at hrad2
    exact (angMom_eq_zero_iff_collision_of_radial_min_hill hn hξ huv hrad0 hrad2).mp hang
  · refine ⟨Filter.Eventually.of_forall fun T ↦ ?_, by rw [hu, hv]; ring⟩
    simp only [hu, hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    positivity

/-! ### 3. Hill-lobe energy confinement and unconstrained scaled Lemma 1 -/

private lemma rtbp_radius_le_quarter_cbrt {μ C : ℝ} (hμ : μ ∈ Ioo 0 1)
    (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C) :
    let ε := (1 - μ) ^ (1 / 3 : ℝ)
    0 < ε ∧ ε < 1 ∧ ε ^ 2 = (1 - μ) ^ (2 / 3 : ℝ) ∧ ε ^ 3 = 1 - μ ∧
      0 < C - 3 * μ ∧ 4 * (1 - μ) / (C - 3 * μ) ≤ ε / 4 := by
  intro ε; have h1m := sub_pos.mpr hμ.2; have hε := Real.rpow_pos_of_pos h1m (1 / 3 : ℝ)
  have hε2 : ε ^ 2 = (1 - μ) ^ (2 / 3 : ℝ) := by
    dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]; norm_num
  have hε3 : ε ^ 3 = 1 - μ := by
    dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]; norm_num
  have hCm : 16 * ε ^ 2 ≤ C - 3 * μ := by rw [hε2]; linarith
  refine ⟨hε, Real.rpow_lt_one h1m.le (by linarith [hμ.1]) (by norm_num), hε2, hε3,
    lt_of_lt_of_le (by positivity) hCm, ?_⟩
  rw [← hε3]; exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hCm).trans_eq
    (by field_simp [hε.ne']; ring)

private lemma rtbp_primary2_dist_bounds (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    1 - ‖y - Dynamics.rtbpPrimary1 μ‖ ≤ ‖y - Dynamics.rtbpPrimary2 μ‖ ∧
      ‖y - Dynamics.rtbpPrimary2 μ‖ ≤ 1 + ‖y - Dynamics.rtbpPrimary1 μ‖ := by
  have hP12 : ‖Dynamics.rtbpPrimary1 μ - Dynamics.rtbpPrimary2 μ‖ = 1 := by
    rw [show Dynamics.rtbpPrimary1 μ - Dynamics.rtbpPrimary2 μ = Dynamics.planarVec 1 0 from
      Dynamics.planarVec_ext (by simp) (by simp), Dynamics.norm_planarVec]; norm_num
  have h1 := norm_sub_le (y - Dynamics.rtbpPrimary2 μ) (y - Dynamics.rtbpPrimary1 μ)
  have h2 := norm_add_le (y - Dynamics.rtbpPrimary1 μ) (Dynamics.rtbpPrimary1 μ -
    Dynamics.rtbpPrimary2 μ)
  rw [show (y - Dynamics.rtbpPrimary2 μ) - (y - Dynamics.rtbpPrimary1 μ) =
    Dynamics.rtbpPrimary1 μ - Dynamics.rtbpPrimary2 μ by abel, hP12] at h1
  rw [show (y - Dynamics.rtbpPrimary1 μ) + (Dynamics.rtbpPrimary1 μ - Dynamics.rtbpPrimary2 μ) =
    y - Dynamics.rtbpPrimary2 μ by abel, hP12] at h2
  exact ⟨by linarith, by linarith⟩

private lemma rtbpPotential_barrier_lt {μ C : ℝ} (hμ : μ ∈ Ioo 0 1)
    (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y - Dynamics.rtbpPrimary1 μ‖ = 4 * (1 - μ) / (C - 3 * μ)) :
    y ≠ Dynamics.rtbpPrimary1 μ ∧ y ≠ Dynamics.rtbpPrimary2 μ ∧
      2 * Dynamics.rtbpPotential μ y < C := by
  obtain ⟨hε_pos, hε_lt, hε2, _, hCm_pos, hR_le⟩ := rtbp_radius_le_quarter_cbrt hμ hC
  set ε := (1 - μ) ^ (1 / 3 : ℝ); set R := 4 * (1 - μ) / (C - 3 * μ); have h1m := sub_pos.mpr hμ.2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_lt : R < 1 / 4 := hR_le.trans_lt (by linarith)
  have hCm : 16 * ε ^ 2 ≤ C - 3 * μ := by rw [hε2]; linarith
  have hy1 : y ≠ Dynamics.rtbpPrimary1 μ := fun h ↦ by rw [h, sub_self, norm_zero] at hy; linarith
  obtain ⟨hr₂_ge, hr₂_le⟩ := rtbp_primary2_dist_bounds μ y
  rw [hy] at hr₂_ge hr₂_le; set r₂ := ‖y - Dynamics.rtbpPrimary2 μ‖
  have hr₂_pos : 0 < r₂ := by linarith
  have hy2 : y ≠ Dynamics.rtbpPrimary2 μ := fun h ↦ by
    have h0 : r₂ = 0 := by dsimp [r₂]; rw [h, sub_self, norm_zero]
    linarith
  refine ⟨hy1, hy2, ?_⟩
  rw [Dynamics.rtbpPotential_eq_barycentric, hy]
  change 2 * ((1 / 2) * ((1 - μ) * R ^ 2 + μ * r₂ ^ 2) + (1 - μ) / R + μ / r₂) < C
  have hmain : 2 * ((1 - μ) / R) = (C - 3 * μ) / 2 := by
    dsimp [R]; field_simp [h1m.ne', hCm_pos.ne']; ring
  have hr₂_id : μ * r₂ ^ 2 + 2 * (μ / r₂) = 3 * μ + μ * ((r₂ - 1) ^ 2 * (r₂ + 2) / r₂) := by
    field_simp [hr₂_pos.ne']; ring
  have hd2 : (r₂ - 1) ^ 2 ≤ (ε / 4) ^ 2 := by
    rw [← sq_abs (r₂ -
      1)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have hrat_le : (r₂ - 1) ^ 2 * (r₂ + 2) / r₂ ≤ (5 / 16) * ε ^ 2 :=
    (div_le_iff₀ hr₂_pos).mpr ((mul_le_mul hd2 (by linarith : r₂ + 2 ≤ 5 * r₂) (by linarith)
      (by positivity)).trans_eq (by ring))
  have h1m_term : (1 - μ) * R ^ 2 ≤ (1 / 16) * ε ^ 2 := by
    have hR2 := pow_le_pow_left₀ hR_pos.le hR_le 2; nlinarith [h1m, show 1 -
      μ < 1 by linarith [hμ.1]]
  have hμ_rat : μ * ((r₂ - 1) ^ 2 * (r₂ + 2) / r₂) ≤ (5 / 16) * ε ^ 2 :=
    (mul_le_mul hμ.2.le hrat_le (div_nonneg (mul_nonneg (sq_nonneg (r₂ - 1)) (by linarith))
      hr₂_pos.le) zero_le_one).trans_eq (one_mul _)
  rw [show 2 * ((1 / 2) * ((1 - μ) * R ^ 2 + μ * r₂ ^ 2) + (1 - μ) / R + μ / r₂) =
    (1 - μ) * R ^ 2 + (μ * r₂ ^ 2 + 2 * (μ / r₂)) + 2 * ((1 - μ) / R) by ring, hmain, hr₂_id]
  linarith [sq_pos_of_pos hε_pos]

private lemma hillPotential_barrier_lt {K : ℝ} (hK : 16 ≤ K) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ = 4 / K) : y ≠ 0 ∧ 2 * Dynamics.hillPotential y < K := by
  have hK_pos : 0 < K := by linarith
  refine ⟨norm_pos_iff.mp (by rw [hy]; positivity), ?_⟩
  rw [Dynamics.hillPotential_def, show 2 * ((3 / 2) * y 0 ^ 2 + ‖y‖⁻¹) = 3 * y 0 ^ 2 + 2 * ‖y‖⁻¹
    by ring, hy, inv_div, show 2 * (K / 4) = K / 2 by ring]
  have hy0_sq : y 0 ^ 2 ≤ (4 / K) ^ 2 := by
    have h := Dynamics.norm_sq_eq_coords y; rw [hy] at h; linarith [sq_nonneg (y 1)]
  have h48 : 48 / K ^ 2 ≤ 3 / 16 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith : (256 : ℝ) ≤ K ^ 2)).trans_eq (by norm_num)
  linarith [hy0_sq, show 3 * (4 / K) ^ 2 = 48 / K ^ 2 by ring]

private lemma confinement_of_potential_barrier {P₀ : EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {C R T_max : ℝ}
    (hR : 0 < R) (hT : 0 < T_max) (hq_cont : ContinuousOn q (Icc 0 T_max)) (hq0 : q 0 = P₀)
    (hpot : ∀ t ∈ Ioo 0 T_max, C ≤ 2 * V (q t))
    (hbar : ∀ y, ‖y - P₀‖ = R → 2 * V y < C ∧ ContinuousAt V y) :
    ∀ t ∈ Icc 0 T_max, ‖q t - P₀‖ < R := by
  let f : ℝ → ℝ := fun τ ↦ ‖q τ - P₀‖
  have hf_cont : ContinuousOn f (Icc 0 T_max) := (hq_cont.sub continuousOn_const).norm
  have hf0 : f 0 = 0 := by simp [f, hq0]
  have hoo : ∀ t ∈ Ioo 0 T_max, f t < R := fun t ht ↦ by
    by_contra! hge
    obtain ⟨u, hu, huR⟩ := intermediate_value_Icc ht.1.le
      (hf_cont.mono (Icc_subset_Icc_right ht.2.le)) ⟨by rw [hf0]; exact hR.le, hge⟩
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, hf0] at huR; linarith
    linarith [hpot u ⟨lt_of_le_of_ne hu.1 hu0.symm, hu.2.trans_lt ht.2⟩, (hbar (q u) huR).1]
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simpa [f, hq0] using hR
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · have hle : 𝓝[<] t ≤ 𝓝[Icc 0 t] t := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self))
    have hf_le : f t ≤ R := le_of_tendsto ((hf_cont t ⟨hT.le, le_rfl⟩).tendsto.mono_left hle)
      (by filter_upwards [Ioo_mem_nhdsLT hT] with τ hτ; exact (hoo τ hτ).le)
    refine lt_of_le_of_ne hf_le fun heq ↦ ?_
    obtain ⟨hV_lt, hV_cont⟩ := hbar (q t) heq
    linarith [ge_of_tendsto ((hV_cont.tendsto.comp
        ((hq_cont t ⟨hT.le, le_rfl⟩).tendsto.mono_left hle)).const_mul 2)
      (by filter_upwards [Ioo_mem_nhdsLT hT] with τ hτ; exact hpot τ hτ)]
  · exact hoo t ⟨ht0, htT⟩

/-- **Pure synodic RTBP Hill-lobe energy confinement**: for `μ ∈ (0, 1)` and
`3 * μ + 16 * (1 - μ) ^ (2 / 3) ≤ C`, `‖q t - rtbpPrimary1 μ‖ < 4 * (1 - μ) / (C - 3 * μ)`. -/
theorem norm_sub_rtbpPrimary1_lt_of_jacobi_ge {μ C T_max : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ Ioo 0 1) (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C) (hT : 0 < T_max)
    (hq_cont : ContinuousOn q (Icc 0 T_max)) (hq0 : q 0 = Dynamics.rtbpPrimary1 μ)
    (hreg : ∀ t ∈ Ioo 0 T_max, q t ≠ Dynamics.rtbpPrimary1 μ ∧ q t ≠ Dynamics.rtbpPrimary2 μ ∧
      C ≤ 2 * Dynamics.rtbpPotential μ (q t)) :
    ∀ t ∈ Icc 0 T_max, ‖q t - Dynamics.rtbpPrimary1 μ‖ < 4 * (1 - μ) / (C - 3 * μ) := by
  have h1m := sub_pos.mpr hμ.2; have hCm_pos := (rtbp_radius_le_quarter_cbrt hμ hC).2.2.2.2.1
  refine confinement_of_potential_barrier (by positivity) hT hq_cont hq0
    (fun t ht ↦ (hreg t ht).2.2) fun y hy ↦ ?_
  obtain ⟨hy1, hy2, hlt⟩ := rtbpPotential_barrier_lt hμ hC hy
  exact ⟨hlt, (Dynamics.hasFDerivAt_rtbpPotential μ hy1 hy2).continuousAt⟩

/-- **Pure synodic Hill-lobe energy confinement**: for `16 ≤ K`, `‖q t‖ < 4 / K` on `[0, T_max]`. -/
theorem norm_lt_of_hillJacobi_ge {K T_max : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK : 16 ≤ K) (hT : 0 < T_max) (hq_cont : ContinuousOn q (Icc 0 T_max)) (hq0 : q 0 = 0)
    (hreg : ∀ t ∈ Ioo 0 T_max, q t ≠ 0 ∧ K ≤ 2 * Dynamics.hillPotential (q t)) :
    ∀ t ∈ Icc 0 T_max, ‖q t‖ < 4 / K := by
  have hK_pos : 0 < K := by linarith
  simpa only [sub_zero] using confinement_of_potential_barrier (P₀ := 0) (V :=
    Dynamics.hillPotential)
    (by positivity) hT hq_cont hq0 (fun t ht ↦ (hreg t ht).2) fun y hy ↦ by
      rw [sub_zero] at hy; obtain ⟨hy0, hlt⟩ := hillPotential_barrier_lt hK hy
      exact ⟨hlt, (Dynamics.hasFDerivAt_hillPotential hy0).continuousAt⟩

private lemma reg_norm_sq_lt_of_barrier {E : EuclideanSpace ℝ (Fin 2) → ℝ} {S : Set ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {R_sq s₀ : ℝ}
    (hR : 0 < R_sq) (hS : IsPreconnected S) (hw_cont : ContinuousOn w S)
    (hs₀ : s₀ ∈ S) (hw₀ : w s₀ = 0) (hen_nn : ∀ s ∈ S, 0 ≤ E (w s))
    (hbar : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = R_sq → E y < 0) :
    ∀ s ∈ S, ‖w s‖ ^ 2 < R_sq := by
  intro s hs; by_contra! hge
  obtain ⟨u, huS, huR⟩ := hS.intermediate_value hs₀ hs hw_cont.norm
    (⟨by rw [hw₀, norm_zero]; exact (Real.sqrt_pos.mpr hR).le,
      by rw [← Real.sqrt_sq (norm_nonneg (w s))]; exact Real.sqrt_le_sqrt hge⟩ :
        √R_sq ∈ Icc ‖w s₀‖ ‖w s‖)
  linarith [hen_nn u huS, hbar (w u) (by dsimp only at huR; rw [huR, Real.sq_sqrt hR.le])]

/-- **Regularized RTBP Hill-lobe energy confinement**: for `μ ∈ (0, 1)` and
`3 * μ + 16 * (1 - μ) ^ (2 / 3) ≤ C`, `‖w s‖ ^ 2 < 4 * (1 - μ) / (C - 3 * μ)` on `S`. -/
theorem IsRTBPLeviCivitaSolutionOn.norm_sq_lt_of_jacobi_ge {μ C s₀ : ℝ} {S : Set ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : Dynamics.IsRTBPLeviCivitaSolutionOn μ C S w) (hμ : μ ∈ Ioo 0 1)
    (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C) (hS : IsPreconnected S) (hs₀ : s₀ ∈ S)
    (hw₀ : w s₀ = 0) :
    ∀ s ∈ S, ‖w s‖ ^ 2 < 4 * (1 - μ) / (C - 3 * μ) := by
  have h1m := sub_pos.mpr hμ.2; have hCm_pos := (rtbp_radius_le_quarter_cbrt hμ hC).2.2.2.2.1
  have hR_pos : 0 < 4 * (1 - μ) / (C - 3 * μ) := by positivity
  refine reg_norm_sq_lt_of_barrier hR_pos hS hsol.continuousOn hs₀ hw₀
    (fun s hs ↦ hsol.rtbpLeviCivitaEnergy_nonneg hs) fun y hy ↦ ?_
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, zero_pow (by decide)] at hy; linarith
  have hbar := (rtbpPotential_barrier_lt hμ hC
    (by rw [add_sub_cancel_left, Dynamics.norm_leviCivitaSq, hy])).2.2
  rw [Dynamics.rtbpLeviCivitaEnergy_eq_mul_potential μ C hy_ne]
  exact mul_neg_of_pos_of_neg (by positivity [norm_pos_iff.mpr hy_ne]) (by linarith)

/-- **Regularized Hill-lobe energy confinement**: for `16 ≤ K`, `‖w s‖ ^ 2 < 4 / K` on `S`. -/
theorem IsHillLeviCivitaSolutionOn.norm_sq_lt_of_jacobi_ge {K s₀ : ℝ} {S : Set ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : Dynamics.IsHillLeviCivitaSolutionOn K S w) (hK : 16 ≤ K) (hS : IsPreconnected S)
    (hs₀ : s₀ ∈ S) (hw₀ : w s₀ = 0) :
    ∀ s ∈ S, ‖w s‖ ^ 2 < 4 / K := by
  have hK_pos : 0 < K := by linarith
  have hR_pos : 0 < 4 / K := by positivity
  refine reg_norm_sq_lt_of_barrier hR_pos hS hsol.continuousOn hs₀ hw₀
    (fun s hs ↦ hsol.hillLeviCivitaEnergy_nonneg hs) fun y hy ↦ ?_
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, zero_pow (by decide)] at hy; linarith
  have hbar := (hillPotential_barrier_lt hK (by rw [Dynamics.norm_leviCivitaSq, hy])).2
  rw [Dynamics.hillLeviCivitaEnergy_eq_mul_potential K hy_ne]
  exact mul_neg_of_pos_of_neg (by positivity [norm_pos_iff.mpr hy_ne]) (by linarith)

/-- **Scaled RTBP Hill-lobe confinement**: any scaled ejection trajectory with `1 ≤ n`, `0 < L`,
`16 ≤ L * (n : ℝ) ^ (2 / 3 : ℝ)`, and `U 0 = scaledEjectionInit n θ₀` stays in `u² + v² < 2`. -/
theorem IsScaledRTBPSolutionOn.sq_dist_lt_two_of_ejection {μ L T_max θ₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n (1 / √L) (Icc 0 T_max) U)
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L)
    (hLn : 16 ≤ L * (n : ℝ) ^ (2 / 3 : ℝ)) (hT : 0 ≤ T_max)
    (hinit : U 0 = scaledEjectionInit n θ₀) :
    ∀ T ∈ Icc 0 T_max, U T 0 ^ 2 + U T 1 ^ 2 < 2 := by
  have h1m := sub_pos.mpr hμ.2; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1m13 := Real.rpow_pos_of_pos h1m (1 / 3 : ℝ); have h1m23 :=
    Real.rpow_pos_of_pos h1m (2 / 3 : ℝ)
  have hn23 := Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ); have hsL := Real.sqrt_pos.mpr hL
  let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ))
  let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
  have hβσ : β * σ = 1 := by dsimp [β, σ]; field_simp [hn23.ne', hsL.ne', h1m13.ne']
  obtain ⟨hw_sol, _, _, hw0, _, _, _, _⟩ :=
    isRTBPLeviCivitaSolutionOn_scaleToLeviCivitaRTBP hμ hn hL hT hsol hinit
  have hw_bd := IsRTBPLeviCivitaSolutionOn.norm_sq_lt_of_jacobi_ge hw_sol hμ
    (by nlinarith [hLn, h1m23]) isPreconnected_Icc ⟨le_rfl, mul_nonneg (by positivity) hT⟩ hw0
  intro T hTm
  have hws := hw_bd (σ * T) ⟨mul_nonneg (by positivity) hTm.1,
    mul_le_mul_of_nonneg_left hTm.2 (by positivity)⟩
  let α := √2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))
  have hα_sq : α ^ 2 = 2 * (1 - μ) ^ (1 / 3 : ℝ) / (L * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    dsimp [α]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hL.le,
      ← Real.rpow_natCast ((1 - μ) ^ _), ← Real.rpow_mul h1m.le,
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
  have hnorm_w : ‖scaleToLeviCivitaRTBP μ n L U (σ * T)‖ ^ 2 = α ^ 2 * (U T 0 ^ 2 + U T 1 ^ 2) := by
    rw [scaleToLeviCivitaRTBP_def]
    change ‖Dynamics.planarVec (α * U (β * (σ * T)) 0) (α * U (β * (σ * T)) 1)‖ ^ 2 = _
    rw [← mul_assoc, hβσ, one_mul, Dynamics.norm_planarVec_sq]; ring
  have hpow : 1 - μ = (1 - μ) ^ (1 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add h1m]; norm_num
  have hrhs : 4 * (1 - μ) / (3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ) - 3 * μ) =
    α ^ 2 * 2 :=
    calc _ = 4 * ((1 - μ) ^ (1 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)) /
              (L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)) := by rw [← hpow]; ring
      _ = α ^ 2 * 2 := by rw [hα_sq]; field_simp [hL.ne', hn23.ne', h1m23.ne', h1m13.ne']; ring
  rw [hnorm_w, hrhs] at hws; exact lt_of_mul_lt_mul_left hws (sq_nonneg α)

/-- **Scaled Hill Hill-lobe confinement**: any scaled Hill ejection trajectory with `1 ≤ n`,
`0 < L`, `16 ≤ L * (n : ℝ) ^ (2 / 3 : ℝ)`, and `U 0 = scaledEjectionInit n θ₀` stays inside
`U T 0 ^ 2 + U T 1 ^ 2 < 2`. -/
theorem IsScaledHillSolutionOn.sq_dist_lt_two_of_ejection {L T_max θ₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n (1 / √L) (Icc 0 T_max) U)
    (hn : 1 ≤ n) (hL : 0 < L) (hLn : 16 ≤ L * (n : ℝ) ^ (2 / 3 : ℝ)) (hT : 0 ≤ T_max)
    (hinit : U 0 = scaledEjectionInit n θ₀) :
    ∀ T ∈ Icc 0 T_max, U T 0 ^ 2 + U T 1 ^ 2 < 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn23 := Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ); have hsL := Real.sqrt_pos.mpr hL
  let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L); let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)
  have hβσ : β * σ = 1 := by dsimp [β, σ]; field_simp [hn23.ne', hsL.ne']
  obtain ⟨hw_sol, _, _, hw0, _, _, _, _⟩ :=
    isHillLeviCivitaSolutionOn_scaleToLeviCivitaHill hn hL hT hsol hinit
  have hw_bd := IsHillLeviCivitaSolutionOn.norm_sq_lt_of_jacobi_ge hw_sol hLn
    isPreconnected_Icc ⟨le_rfl, mul_nonneg (by positivity) hT⟩ hw0
  intro T hTm
  have hws := hw_bd (σ * T) ⟨mul_nonneg (by positivity) hTm.1,
    mul_le_mul_of_nonneg_left hTm.2 (by positivity)⟩
  let α := √2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ))
  have hα_sq : α ^ 2 = 2 / (L * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    dsimp [α]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hL.le,
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
  have hnorm_w : ‖scaleToLeviCivitaHill n L U (σ * T)‖ ^ 2 = α ^ 2 * (U T 0 ^ 2 + U T 1 ^ 2) := by
    rw [scaleToLeviCivitaHill_def]
    change ‖Dynamics.planarVec (α * U (β * (σ * T)) 0) (α * U (β * (σ * T)) 1)‖ ^ 2 = _
    rw [← mul_assoc, hβσ, one_mul, Dynamics.norm_planarVec_sq]; ring
  rw [hnorm_w, show 4 / (L * (n : ℝ) ^ (2 / 3 : ℝ)) = α ^ 2 * 2 by rw [hα_sq]; ring] at hws
  exact lt_of_mul_lt_mul_left hws (sq_nonneg α)

private lemma abs_inv_sqrt_le_inv_twelve {L : ℝ} (hL : 144 ≤ L) : 0 < L ∧ |1 / √L| ≤ 1 / 12 := by
  have hL_pos : 0 < L := by linarith
  refine ⟨hL_pos, ?_⟩
  rw [abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hL_pos))]
  have h12 : (12 : ℝ) = √144 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (h12 ▸ Real.sqrt_le_sqrt hL)

/-- **Lemma 1** (, `main.tex:645–681`), unconstrained scaled RTBP ejection
form. -/
theorem IsScaledRTBPSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection
    {μ L T_max T_min θ₀ : ℝ} {n : ℕ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n (1 / √L) (Icc 0 T_max) U)
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 144 ≤ L)
    (hTmin : T_min ∈ Ioo 0 T_max) (hinit : U 0 = scaledEjectionInit n θ₀) :
    (IsLocalMin (fun T ↦ U T 0 ^ 2 + U T 1 ^ 2) T_min ∧
        U T_min 0 * U T_min 3 - U T_min 1 * U T_min 2 = 0) ↔
      (U T_min 0 = 0 ∧ U T_min 1 = 0) := by
  obtain ⟨hL_pos, hξ⟩ := abs_inv_sqrt_le_inv_twelve hL
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  exact hsol.isLocalMin_and_angMom_eq_zero_iff_collision hμ hn hξ hTmin
    ((hsol.sq_dist_lt_two_of_ejection hμ hn hL_pos (by nlinarith) (hTmin.1.trans hTmin.2).le hinit
      T_min (Ioo_subset_Icc_self hTmin)).le.trans (by norm_num))

/-- **Lemma 1** (, `main.tex:645–681`), unconstrained scaled Hill ejection
form. -/
theorem IsScaledHillSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection
    {L T_max T_min θ₀ : ℝ} {n : ℕ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n (1 / √L) (Icc 0 T_max) U)
    (hn : 1 ≤ n) (hL : 144 ≤ L)
    (hTmin : T_min ∈ Ioo 0 T_max) (hinit : U 0 = scaledEjectionInit n θ₀) :
    (IsLocalMin (fun T ↦ U T 0 ^ 2 + U T 1 ^ 2) T_min ∧
        U T_min 0 * U T_min 3 - U T_min 1 * U T_min 2 = 0) ↔
      (U T_min 0 = 0 ∧ U T_min 1 = 0) := by
  obtain ⟨hL_pos, hξ⟩ := abs_inv_sqrt_le_inv_twelve hL
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  exact hsol.isLocalMin_and_angMom_eq_zero_iff_collision hn hξ hTmin
    ((hsol.sq_dist_lt_two_of_ejection hn hL_pos (by nlinarith) (hTmin.1.trans hTmin.2).le hinit
      T_min (Ioo_subset_Icc_self hTmin)).le.trans (by norm_num))

/-! ### 4. Physical synodic Lemma 1 characterizations -/

private lemma inner_grad_nonneg_of_radial_min_angMom_zero {T_max t_min : ℝ}
    {z q' : ℝ → EuclideanSpace ℝ (Fin 2)} {g₀ : EuclideanSpace ℝ (Fin 2)}
    (ht_min : t_min ∈ Ioo 0 T_max) (hmin : IsLocalMin (fun τ ↦ ‖z τ‖) t_min)
    (hz_ne : z t_min ≠ 0) (hdz : ∀ t ∈ Ioo 0 T_max, HasDerivAt z (q' t) t)
    (hdq' : HasDerivAt q' (g₀ - (2 : ℝ) • Dynamics.planarJ (q' t_min)) t_min)
    (hang : z t_min 0 * q' t_min 1 - z t_min 1 * q' t_min 0 = 0) :
    0 ≤ ⟪z t_min, g₀⟫ := by
  let f : ℝ → ℝ := fun τ ↦ ‖z τ‖ ^ 2; let f' : ℝ → ℝ := fun τ ↦ 2 * ⟪z τ, q' τ⟫
  let dd := 2 * (‖q' t_min‖ ^ 2 + ⟪z t_min, g₀ - (2 : ℝ) • Dynamics.planarJ (q' t_min)⟫)
  have hmin_sq : IsLocalMin f t_min := by
    filter_upwards [hmin] with τ hτ; exact pow_le_pow_left₀ (norm_nonneg _) hτ 2
  have hf : ∀ t ∈ Ioo 0 T_max, HasDerivAt f (f' t) t := fun t ht ↦
    ((hasStrictFDerivAt_norm_sq (z t)).hasFDerivAt.comp_hasDerivAt t
      (hdz t ht)).congr_deriv (by simp [f', nsmul_eq_mul])
  have hf' : HasDerivAt f' dd t_min :=
    (((hdz t_min ht_min).inner ℝ hdq').const_mul 2).congr_deriv
      (by dsimp [dd]; rw [real_inner_self_eq_norm_sq]; ring)
  have hf'0 : f' t_min = 0 := hmin_sq.hasDerivAt_eq_zero (hf t_min ht_min)
  have hdd_nn : 0 ≤ dd := by
    by_contra! hneg
    obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hf') (-dd) (neg_pos.mpr hneg)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hmin_sq
    let δ : ℝ := min δ₁ (T_max - t_min); let h : ℝ := min (δ / 2) (ε / 2)
    have hδ1 : δ ≤ δ₁ := min_le_left _ _; have hδ2 : δ ≤ T_max - t_min := min_le_right _ _
    have hh1 : h ≤ δ / 2 := min_le_left _ _; have hh2 : h ≤ ε / 2 := min_le_right _ _
    have hh : 0 < h := lt_min (half_pos (lt_min hδ₁ (sub_pos.mpr ht_min.2))) (half_pos hε_pos)
    have hsub : Icc t_min (t_min + h) ⊆ Ioo 0 T_max :=
      fun t ht ↦ ⟨lt_of_lt_of_le ht_min.1 ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t_min < t_min + h)
      (fun t ht ↦ (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (hsub (Ioo_subset_Icc_self ht)))
    have hct := sub_pos.mpr hc_mem.1
    have hsl := hslope (x := c - t_min) (Set.mem_compl_singleton_iff.mpr hct.ne')
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hct]; linarith [hc_mem.2])
    rw [Real.dist_eq, abs_lt] at hsl
    have hf'c : f' c < 0 := by
      have h1 : (c - t_min)⁻¹ * f' c - dd < -dd := by
        simpa [smul_eq_mul, add_sub_cancel, hf'0] using hsl.2
      nlinarith [inv_pos.mpr hct]
    have hf_lt : f (t_min + h) < f t_min := by
      rw [hc_eq, div_lt_iff₀ (by linarith : 0 < (t_min + h) - t_min)] at hf'c; linarith
    linarith [hε (y :=
      t_min + h) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]; linarith)]
  have hdot : z t_min 0 * q' t_min 0 + z t_min 1 * q' t_min 1 = 0 := by
    have hi : ⟪z t_min, q' t_min⟫ = z t_min 0 * q' t_min 0 + z t_min 1 * q' t_min 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    dsimp [f'] at hf'0; linarith
  have hlag : ‖z t_min‖ ^ 2 * ‖q' t_min‖ ^ 2 = 0 := by
    rw [Dynamics.norm_sq_eq_coords (z t_min), Dynamics.norm_sq_eq_coords (q' t_min)]
    linear_combination (z t_min 0 * q' t_min 0 + z t_min 1 * q' t_min 1) * hdot +
      (z t_min 0 * q' t_min 1 - z t_min 1 * q' t_min 0) * hang
  have hq'_zero : q' t_min = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hlag).resolve_left (sq_pos_of_pos (norm_pos_iff.mpr hz_ne)).ne'))
  dsimp [dd] at hdd_nn
  rw [hq'_zero, Dynamics.planarJ_zero, smul_zero, sub_zero, norm_zero, zero_pow (by decide),
    zero_add] at hdd_nn; linarith

private lemma inner_rtbpPotentialGrad_lt_zero {μ C : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ Ioo 0 1) (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C)
    (hy1 : y ≠ Dynamics.rtbpPrimary1 μ)
    (hyR : ‖y - Dynamics.rtbpPrimary1 μ‖ < 4 * (1 - μ) / (C - 3 * μ)) :
    ⟪y - Dynamics.rtbpPrimary1 μ, Dynamics.rtbpPotentialGrad μ y⟫ < 0 := by
  obtain ⟨hε_pos, hε_lt, _, hε3, _, hR_le⟩ := rtbp_radius_le_quarter_cbrt hμ hC
  set ε := (1 - μ) ^ (1 / 3 : ℝ); set z := y - Dynamics.rtbpPrimary1 μ; set r := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hy1)
  have hr_eps : r < ε / 4 := hyR.trans_le hR_le; have hr_lt : r < 1 / 4 :=
    hr_eps.trans (by linarith)
  obtain ⟨hR₂_ge, hR₂_le⟩ := rtbp_primary2_dist_bounds μ y
  rw [show ‖y - Dynamics.rtbpPrimary1 μ‖ = r from rfl] at hR₂_ge hR₂_le
  set R₂ := ‖y - Dynamics.rtbpPrimary2 μ‖; have hR₂_pos : 0 < R₂ := by linarith
  have hinner : ⟪z, Dynamics.rtbpPotentialGrad μ y⟫ =
      r ^ 2 + μ * z 0 - (1 - μ) / r - μ * (r ^ 2 + z 0) / R₂ ^ 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Dynamics.rtbpPotentialGrad_zero_apply,
      Dynamics.rtbpPotentialGrad_one_apply]
    have hy0 : y 0 = μ + z 0 := by simp [z]
    have hy1c : y 1 = z 1 := by simp [z]
    have hns : z 0 ^ 2 + z 1 ^ 2 = r ^ 2 := (Dynamics.norm_sq_eq_coords z).symm
    have h1 : (y 0 - μ) * z 0 + y 1 * z 1 = r ^ 2 := by rw [hy0, hy1c]; linear_combination hns
    have h2 : y 0 * z 0 + y 1 * z 1 = r ^ 2 + μ * z 0 := by rw [hy0, hy1c]; linear_combination hns
    have h3 : (y 0 - μ + 1) * z 0 + y 1 * z 1 = r ^ 2 + z 0 := by
      rw [hy0, hy1c]; linear_combination hns
    rw [show ‖y - Dynamics.rtbpPrimary1 μ‖ = r from rfl, show ‖y - Dynamics.rtbpPrimary2 μ‖ =
      R₂ from rfl]
    calc _ = (y 0 * z 0 + y 1 * z 1) - (1 - μ) * ((y 0 - μ) * z 0 + y 1 * z 1) / r ^ 3 -
              μ * ((y 0 - μ + 1) * z 0 + y 1 * z 1) / R₂ ^ 3 := by ring
      _ = (r ^ 2 + μ * z 0) - (1 - μ) * r ^ 2 / r ^ 3 - μ * (r ^ 2 + z 0) / R₂ ^ 3 := by
        rw [h1, h2, h3]
      _ = _ := by field_simp [hr_pos.ne', hR₂_pos.ne']
  have habs_z0 : |z 0| ≤ r := by
    have hs : |z 0| ^ 2 ≤ r ^ 2 := by
      rw [sq_abs, Dynamics.norm_sq_eq_coords]; linarith [sq_nonneg (z 1)]
    nlinarith [abs_nonneg (z 0), hr_pos]
  have hdiff3_le : |R₂ ^ 3 - 1| ≤ 4 * r := by
    have h2 : |R₂ ^ 2 + R₂ + 1| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith [hr_lt, hR₂_le, hR₂_pos]
    rw [show R₂ ^ 3 - 1 = (R₂ - 1) * (R₂ ^ 2 + R₂ + 1) by ring, abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) h2 (abs_nonneg _) hr_pos.le).trans_eq
      (mul_comm _ _)
  have hR₂3_ge : (27 / 64 : ℝ) ≤ R₂ ^ 3 := by
    rw [show (27 / 64 : ℝ) =
      (3 / 4) ^ 3 by norm_num]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hcross_le : μ * z 0 * (R₂ ^ 3 - 1) / R₂ ^ 3 ≤ 10 * r ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hμ.1, abs_of_pos (pow_pos hR₂_pos 3),
      div_le_iff₀ (pow_pos hR₂_pos 3)]
    calc μ * |z 0| * |R₂ ^ 3 - 1| ≤ 1 * r * (4 * r) := by gcongr; exact hμ.2.le
      _ ≤ 10 * r ^ 2 * (27 / 64) := by nlinarith [sq_nonneg r]
      _ ≤ 10 * r ^ 2 * R₂ ^ 3 := by gcongr
  have hpot_le : ⟪z, Dynamics.rtbpPotentialGrad μ y⟫ ≤ 11 * r ^ 2 - (1 - μ) / r := by
    rw [hinner, show r ^ 2 + μ * z 0 - (1 - μ) / r - μ * (r ^ 2 + z 0) / R₂ ^ 3 =
      r ^ 2 - μ * r ^ 2 / R₂ ^ 3 + μ * z 0 * (R₂ ^ 3 - 1) / R₂ ^ 3 - (1 - μ) / r by
        field_simp [hR₂_pos.ne']; ring]
    linarith [div_nonneg (mul_nonneg hμ.1.le (sq_nonneg r)) (pow_pos hR₂_pos 3).le]
  have hr2_lt : 11 * r ^ 2 < (11 / 16) * ε ^ 2 := by
    linarith [pow_lt_pow_left₀ hr_eps hr_pos.le (by decide : 2 ≠ 0)]
  have hinv_gt : 4 * ε ^ 2 < (1 - μ) / r := by
    rw [lt_div_iff₀ hr_pos,
      ← hε3]; nlinarith [mul_lt_mul_of_pos_left hr_eps (by positivity : 0 < 4 * ε ^ 2)]
  change ⟪z, Dynamics.rtbpPotentialGrad μ y⟫ < 0; linarith [sq_pos_of_pos hε_pos]

/-- **Lemma 1** (, `main.tex:645–681`), pure synodic RTBP radial-minimum form. -/
theorem rtbp_ejection_angMom_ne_zero_of_isLocalMin {μ C T_max t_min : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ Ioo 0 1) (hC : 3 * μ + 16 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C) (hT : 0 < T_max)
    (hq_cont : ContinuousOn q (Icc 0 T_max)) (hq0 : q 0 = Dynamics.rtbpPrimary1 μ)
    (hsol : Dynamics.IsRTBPSolutionOn μ (Ioo 0 T_max) q)
    (hjac : ∀ t ∈ Ioo 0 T_max, Dynamics.rtbpJacobi μ (q t) (deriv q t) = C)
    (ht_min : t_min ∈ Ioo 0 T_max)
    (hmin : IsLocalMin (fun τ ↦ ‖q τ - Dynamics.rtbpPrimary1 μ‖) t_min) :
    (∀ t ∈ Icc 0 T_max, ‖q t - Dynamics.rtbpPrimary1 μ‖ < 4 * (1 - μ) / (C - 3 * μ)) ∧
      (q t_min - Dynamics.rtbpPrimary1 μ) 0 * deriv q t_min 1 -
        (q t_min - Dynamics.rtbpPrimary1 μ) 1 * deriv q t_min 0 ≠ 0 := by
  obtain ⟨hq_ne, q', hdq_w, hdq'_w⟩ := Dynamics.isRTBPSolutionOn_def _ _ _ ▸ hsol
  have hdq : ∀ t ∈ Ioo 0 T_max, HasDerivAt q (q' t) t :=
    fun t ht ↦ (hdq_w t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hconf := norm_sub_rtbpPrimary1_lt_of_jacobi_ge hμ hC hT hq_cont hq0 fun t ht ↦
    ⟨(hq_ne t ht).1, (hq_ne t ht).2, by
      have hj := hjac t ht; rw [Dynamics.rtbpJacobi_def] at hj; linarith [sq_nonneg ‖deriv q t‖]⟩
  refine ⟨hconf, fun hang ↦ ?_⟩
  rw [(hdq t_min ht_min).deriv] at hang
  have hnn := inner_grad_nonneg_of_radial_min_angMom_zero ht_min hmin
    (sub_ne_zero.mpr (hq_ne t_min ht_min).1) (fun t ht ↦ (hdq t ht).sub_const _)
    ((hdq'_w t_min ht_min).hasDerivAt (Ioo_mem_nhds ht_min.1 ht_min.2)) hang
  linarith [inner_rtbpPotentialGrad_lt_zero hμ hC (hq_ne t_min ht_min).1
    (hconf t_min (Ioo_subset_Icc_self ht_min))]

/-- **Lemma 1** (, `main.tex:645–681`), pure synodic Hill radial-minimum form. -/
theorem hill_ejection_angMom_ne_zero_of_isLocalMin {K T_max t_min : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK : 16 ≤ K) (hT : 0 < T_max) (hq_cont : ContinuousOn q (Icc 0 T_max)) (hq0 : q 0 = 0)
    (hsol : Dynamics.IsHillSolutionOn (Ioo 0 T_max) q)
    (hjac : ∀ t ∈ Ioo 0 T_max, Dynamics.hillJacobi (q t) (deriv q t) = K)
    (ht_min : t_min ∈ Ioo 0 T_max)
    (hmin : IsLocalMin (fun τ ↦ ‖q τ‖) t_min) :
    (∀ t ∈ Icc 0 T_max, ‖q t‖ < 4 / K) ∧
      q t_min 0 * deriv q t_min 1 - q t_min 1 * deriv q t_min 0 ≠ 0 := by
  obtain ⟨hq_ne, q', hdq_w, hdq'_w⟩ := Dynamics.isHillSolutionOn_def _ _ ▸ hsol
  have hdq : ∀ t ∈ Ioo 0 T_max, HasDerivAt q (q' t) t :=
    fun t ht ↦ (hdq_w t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hconf := norm_lt_of_hillJacobi_ge hK hT hq_cont hq0 fun t ht ↦ ⟨hq_ne t ht, by
    have hj := hjac t ht; rw [Dynamics.hillJacobi_def] at hj; linarith [sq_nonneg ‖deriv q t‖]⟩
  refine ⟨hconf, fun hang ↦ ?_⟩
  rw [(hdq t_min ht_min).deriv] at hang
  have hnn := inner_grad_nonneg_of_radial_min_angMom_zero ht_min hmin (hq_ne t_min ht_min) hdq
    ((hdq'_w t_min ht_min).hasDerivAt (Ioo_mem_nhds ht_min.1 ht_min.2)) hang
  have hq_pos := norm_pos_iff.mpr (hq_ne t_min ht_min)
  have hinner : ⟪q t_min, Dynamics.hillPotentialGrad (q t_min)⟫ =
    3 * q t_min 0 ^ 2 - 1 / ‖q t_min‖ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Dynamics.hillPotentialGrad_zero_apply,
      Dynamics.hillPotentialGrad_one_apply]
    field_simp [hq_pos.ne']; linear_combination -(Dynamics.norm_sq_eq_coords (q t_min)).symm
  have hr_lt := hconf t_min (Ioo_subset_Icc_self ht_min)
  have h0 : q t_min 0 ^ 2 ≤ ‖q t_min‖ ^ 2 := by
    rw [Dynamics.norm_sq_eq_coords]; linarith [sq_nonneg (q t_min 1)]
  have h3q0 : 3 * q t_min 0 ^ 2 < 48 / K ^ 2 := by
    linarith [h0, pow_lt_pow_left₀ hr_lt hq_pos.le (by decide : 2 ≠ 0), show 3 * (4 / K) ^ 2 =
      48 / K ^ 2 by ring]
  have hK_pos : 0 < K := by linarith
  have hinv_gt : K / 4 < 1 / ‖q t_min‖ := by
    rw [lt_div_iff₀ hq_pos]; linarith [mul_lt_mul_of_pos_left hr_lt hK_pos, show K * (4 / K) =
      4 by field_simp [hK_pos.ne']]
  have h48 : 48 / K ^ 2 ≤ 3 / 16 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith : (256 : ℝ) ≤
      K ^ 2)).trans_eq (by norm_num)
  linarith

private lemma exists_polar_angle_of_norm_sq {v : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hv : ‖v‖ ^ 2 = R ^ 2) :
    ∃ θ₀ : ℝ, v = Dynamics.planarVec (R * Real.cos θ₀) (R * Real.sin θ₀) := by
  have habs0 : |v 0| ≤ R := by
    have hsq : |v 0| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs, ← hv, Dynamics.norm_sq_eq_coords]; linarith [sq_nonneg (v 1)]
    nlinarith [abs_nonneg (v 0)]
  let α := Real.arccos (v 0 / R)
  have hcos : R * Real.cos α = v 0 := by
    rw [Real.cos_arccos ((le_div_iff₀ hR).mpr (by linarith [neg_le_of_abs_le habs0]))
      ((div_le_one hR).mpr (le_of_abs_le habs0))]; field_simp [hR.ne']
  have hsin_sq : 1 - (v 0 / R) ^ 2 = (v 1 / R) ^ 2 := by
    have hns := Dynamics.norm_sq_eq_coords v; rw [hv] at hns; field_simp [hR.ne']; linarith
  have hsin : R * Real.sin α = |v 1| := by
    rw [Real.sin_arccos, hsin_sq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hR]; field_simp [hR.ne']
  by_cases hv1 : 0 ≤ v 1
  · exact ⟨α, Dynamics.planarVec_ext (by simp [hcos]) (by simp [hsin, abs_of_nonneg hv1])⟩
  · push Not at hv1
    exact ⟨-α, Dynamics.planarVec_ext (by simp [Real.cos_neg, hcos]) (by simp [Real.sin_neg, hsin,
      abs_of_neg hv1])⟩

private lemma scaleFrom_localMin_angMom_collision {invα invγ σ s_min T_min : ℝ}
    {w w' : ℝ → EuclideanSpace ℝ (Fin 2)} {U : ℝ → (Fin 4 → ℝ)}
    (hinvα : 0 < invα) (hσT : σ * T_min = s_min)
    (hU0 : ∀ τ, U τ 0 = invα * w (σ * τ) 0) (hU1 : ∀ τ, U τ 1 = invα * w (σ * τ) 1)
    (hU2 : U T_min 2 = invγ * w' s_min 0) (hU3 : U T_min 3 = invγ * w' s_min 1)
    (hmin : IsLocalMin (fun s ↦ ‖w s‖ ^ 2) s_min) (hdw : HasDerivAt w (w' s_min) s_min)
    (hang : w s_min 0 * deriv w s_min 1 - w s_min 1 * deriv w s_min 0 = 0)
    (hiff : (IsLocalMin (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T_min ∧
      U T_min 0 * U T_min 3 - U T_min 1 * U T_min 2 = 0) ↔ (U T_min 0 = 0 ∧ U T_min 1 = 0)) :
    w s_min = 0 := by
  have hU_sq : ∀ τ, U τ 0 ^ 2 + U τ 1 ^ 2 = invα ^ 2 * ‖w (σ * τ)‖ ^ 2 :=
    fun τ ↦ by rw [hU0 τ, hU1 τ, Dynamics.norm_sq_eq_coords]; ring
  have htend : Tendsto (fun τ : ℝ ↦ σ * τ) (𝓝 T_min) (𝓝 s_min) := by
    simpa [hσT] using ((hasDerivAt_id T_min).const_mul σ).continuousAt.tendsto
  have hU_min : IsLocalMin (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T_min := by
    filter_upwards [htend.eventually hmin] with τ hτ
    rw [hU_sq τ, hU_sq T_min, hσT]; exact mul_le_mul_of_nonneg_left hτ (sq_nonneg invα)
  rw [hdw.deriv] at hang
  have hU_ang : U T_min 0 * U T_min 3 - U T_min 1 * U T_min 2 = 0 := by
    rw [hU0 T_min, hU1 T_min, hU2, hU3, hσT]; linear_combination (invα * invγ) * hang
  obtain ⟨hz0, hz1⟩ := hiff.mp ⟨hU_min, hU_ang⟩
  rw [hU0 T_min, hσT, mul_eq_zero] at hz0; rw [hU1 T_min, hσT, mul_eq_zero] at hz1
  exact Dynamics.planarVec_ext (by simpa using hz0.resolve_left hinvα.ne')
    (by simpa using hz1.resolve_left hinvα.ne')

/-- **Lemma 1** (, `main.tex:645–681`), end-to-end regularized/pushforward RTBP
ejection-collision characterization for `μ ∈ (0, 1)` and `3 * μ + 144 * (1 - μ) ^ (2 / 3) ≤ C`. -/
theorem IsRTBPLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero
    {μ C S_max s_min : ℝ} {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : Dynamics.IsRTBPLeviCivitaSolutionOn μ C (Icc 0 S_max) w)
    (hμ : μ ∈ Ioo 0 1) (hC : 3 * μ + 144 * (1 - μ) ^ (2 / 3 : ℝ) ≤ C)
    (hS : 0 < S_max) (hw0 : w 0 = 0) (hs_min : s_min ∈ Ioo 0 S_max)
    (hne : ∀ s ∈ Ioo 0 s_min, w s ≠ 0) :
    let q := Dynamics.rtbpLeviCivitaPushOrbit μ s_min w
    let T := Dynamics.leviCivitaPushTime w s_min
    (IsLocalMin (fun s ↦ ‖w s‖ ^ 2) s_min ∧
        w s_min 0 * deriv w s_min 1 - w s_min 1 * deriv w s_min 0 = 0) ↔
      (w s_min = 0 ∧ 0 < T ∧ ContinuousOn q (Icc 0 T) ∧
        q 0 = Dynamics.rtbpPrimary1 μ ∧ q T = Dynamics.rtbpPrimary1 μ ∧
        (∀ t ∈ Ioo 0 T, q t ≠ Dynamics.rtbpPrimary1 μ ∧ q t ≠ Dynamics.rtbpPrimary2 μ) ∧
        Dynamics.IsRTBPSolutionOn μ (Ioo 0 T) q ∧
        ∀ t ∈ Ioo 0 T, Dynamics.rtbpJacobi μ (q t) (deriv q t) = C) := by
  intro q T
  refine ⟨fun ⟨hmin, hang⟩ ↦ ?_, fun ⟨hw_s, _⟩ ↦ ⟨?_, by simp [hw_s]⟩⟩
  · obtain ⟨hr2, w', hdw, hdw', hen⟩ := Dynamics.isRTBPLeviCivitaSolutionOn_def _ _ _ _ ▸ hsol
    have h1m := sub_pos.mpr hμ.2; have h1m13 := Real.rpow_pos_of_pos h1m (1 / 3 : ℝ)
    have h1m23 := Real.rpow_pos_of_pos h1m (2 / 3 : ℝ); let L := (C - 3 * μ) / (1 - μ) ^ (2 / 3 : ℝ)
    have hL : 144 ≤ L := (le_div_iff₀ h1m23).mpr (by linarith)
    have hL_pos : 0 < L := by linarith
    have hsL := Real.sqrt_pos.mpr hL_pos
    have hC_eq : 3 * μ + L * ((1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ) = C := by
      dsimp [L]; simp only [Nat.cast_one, Real.one_rpow,
        mul_one]; rw [div_mul_cancel₀ _ h1m23.ne']; ring
    let σ := ((1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ))
    let T_max := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) * S_max; let T_min :=
      2 * √L * (1 - μ) ^ (1 / 3 : ℝ) * s_min
    have hσ_Tmax : σ * T_max = S_max := by
      dsimp [σ, T_max]; simp only [Nat.cast_one, Real.one_rpow]; field_simp [hsL.ne', h1m13.ne']
    have hσ_Tmin : σ * T_min = s_min := by
      dsimp [σ, T_min]; simp only [Nat.cast_one, Real.one_rpow]; field_simp [hsL.ne', h1m13.ne']
    have hw'0_sq : ‖w' 0‖ ^ 2 = (2 * √(2 * (1 - μ))) ^ 2 := by
      rw [hen 0 ⟨le_rfl, hS.le⟩, hw0, Dynamics.rtbpLeviCivitaEnergy_zero, mul_pow,
        Real.sq_sqrt (by positivity)]; ring
    obtain ⟨θ₀, hθ₀⟩ := exists_polar_angle_of_norm_sq (by positivity) hw'0_sq
    obtain ⟨hU_sol, hU0, _, _, _⟩ := isScaledRTBPSolutionOn_scaleFromLeviCivitaRTBP
      (n := 1) (L := L) (T_max := T_max) hμ le_rfl hL_pos (fun s hs ↦ hr2 s (hσ_Tmax ▸ hs))
      (fun s hs ↦ (hdw s (hσ_Tmax ▸ hs)).mono (by rw [hσ_Tmax]))
      (fun s hs ↦ by rw [hC_eq]; exact (hdw' s (hσ_Tmax ▸ hs)).mono (by rw [hσ_Tmax])) hw0 hθ₀
    let invα := √L * ((1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (√2 * (1 - μ) ^ (1 / 6 : ℝ))
    let invγ := ((1 : ℕ) : ℝ) / (2 * √(2 * (1 - μ)))
    have hw_smin : w s_min = 0 := scaleFrom_localMin_angMom_collision (invα := invα)
      (invγ := invγ) (σ := σ) (by dsimp [invα]; simp only [Nat.cast_one, Real.one_rpow]; positivity)
      hσ_Tmin (fun τ ↦ by rw [scaleFromLeviCivitaRTBP_def]; rfl)
        (fun τ ↦ by rw [scaleFromLeviCivitaRTBP_def]; rfl)
      (by rw [scaleFromLeviCivitaRTBP_def]; change invγ * w' (σ * T_min) 0 = _; rw [hσ_Tmin])
      (by rw [scaleFromLeviCivitaRTBP_def]; change invγ * w' (σ * T_min) 1 = _; rw [hσ_Tmin])
      hmin ((hdw s_min (Ioo_subset_Icc_self hs_min)).hasDerivAt
        (Icc_mem_nhds hs_min.1 hs_min.2)) hang
      (IsScaledRTBPSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection hU_sol hμ
        le_rfl hL ⟨by dsimp [T_min]; positivity [hs_min.1],
          mul_lt_mul_of_pos_left hs_min.2 (by positivity)⟩ hU0)
    have hsub : Icc 0 s_min ⊆ Icc 0 S_max := Icc_subset_Icc_right hs_min.2.le
    have hsol_sub : Dynamics.IsRTBPLeviCivitaSolutionOn μ C (Icc 0 s_min) w := by
      rw [Dynamics.isRTBPLeviCivitaSolutionOn_def]
      exact ⟨fun s hs ↦ hr2 s (hsub hs), w', fun s hs ↦ (hdw s (hsub hs)).mono hsub,
        fun s hs ↦ (hdw' s (hsub hs)).mono hsub, fun s hs ↦ hen s (hsub hs)⟩
    obtain ⟨hT_pos, hqc, hq0, hqT, hq_ne, hq_sol, hq_jac, _, _⟩ :=
      hsol_sub.pushOrbit_collision hs_min.1 hw0 hw_smin hne
    exact ⟨hw_smin, hT_pos, hqc, hq0, hqT, hq_ne, hq_sol, hq_jac⟩
  · refine Filter.Eventually.of_forall fun s ↦ ?_; simp only [hw_s, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]; positivity

/-- **Lemma 1** (, `main.tex:645–681`), end-to-end regularized/pushforward Hill
ejection-collision characterization for `144 ≤ K`. -/
theorem IsHillLeviCivitaSolutionOn.pushOrbit_isEC_iff_isLocalMin_and_angMom_eq_zero
    {K S_max s_min : ℝ} {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : Dynamics.IsHillLeviCivitaSolutionOn K (Icc 0 S_max) w)
    (hK : 144 ≤ K) (hS : 0 < S_max) (hw0 : w 0 = 0) (hs_min : s_min ∈ Ioo 0 S_max)
    (hne : ∀ s ∈ Ioo 0 s_min, w s ≠ 0) :
    let q := Dynamics.hillLeviCivitaPushOrbit s_min w
    let T := Dynamics.leviCivitaPushTime w s_min
    (IsLocalMin (fun s ↦ ‖w s‖ ^ 2) s_min ∧
        w s_min 0 * deriv w s_min 1 - w s_min 1 * deriv w s_min 0 = 0) ↔
      (w s_min = 0 ∧ 0 < T ∧ ContinuousOn q (Icc 0 T) ∧ q 0 = 0 ∧ q T = 0 ∧
        (∀ t ∈ Ioo 0 T, q t ≠ 0) ∧ Dynamics.IsHillSolutionOn (Ioo 0 T) q ∧
        ∀ t ∈ Ioo 0 T, Dynamics.hillJacobi (q t) (deriv q t) = K) := by
  intro q T
  refine ⟨fun ⟨hmin, hang⟩ ↦ ?_, fun ⟨hw_s, _⟩ ↦ ⟨?_, by simp [hw_s]⟩⟩
  · obtain ⟨w', hdw, hdw', hen⟩ := Dynamics.isHillLeviCivitaSolutionOn_def _ _ _ ▸ hsol
    have hK_pos : 0 < K := by linarith
    have hsK := Real.sqrt_pos.mpr hK_pos
    have hK_eq : K * ((1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = K := by simp
    let σ := ((1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) / (2 * √K)
    let T_max := 2 * √K * S_max; let T_min := 2 * √K * s_min
    have hσ_Tmax : σ * T_max = S_max := by
      dsimp [σ, T_max]; simp only [Nat.cast_one, Real.one_rpow]; field_simp [hsK.ne']
    have hσ_Tmin : σ * T_min = s_min := by
      dsimp [σ, T_min]; simp only [Nat.cast_one, Real.one_rpow]; field_simp [hsK.ne']
    have hw'0_sq : ‖w' 0‖ ^ 2 = (2 * √2) ^ 2 := by
      rw [hen 0 ⟨le_rfl, hS.le⟩, hw0, Dynamics.hillLeviCivitaEnergy_zero, mul_pow,
        Real.sq_sqrt zero_le_two]; ring
    obtain ⟨θ₀, hθ₀⟩ := exists_polar_angle_of_norm_sq (by positivity) hw'0_sq
    obtain ⟨hU_sol, hU0, _, _, _⟩ := isScaledHillSolutionOn_scaleFromLeviCivitaHill
      (n := 1) (L := K) (T_max :=
        T_max) le_rfl hK_pos (fun s hs ↦ (hdw s (hσ_Tmax ▸ hs)).mono (by rw [hσ_Tmax]))
      (fun s hs ↦ by rw [hK_eq]; exact (hdw' s (hσ_Tmax ▸ hs)).mono (by rw [hσ_Tmax])) hw0 hθ₀
    let invα := √K * ((1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / √2; let invγ := ((1 : ℕ) : ℝ) / (2 * √2)
    have hw_smin : w s_min = 0 := scaleFrom_localMin_angMom_collision (invα := invα)
      (invγ := invγ) (σ := σ) (by dsimp [invα]; simp only [Nat.cast_one, Real.one_rpow]; positivity)
      hσ_Tmin (fun τ ↦ by rw [scaleFromLeviCivitaHill_def]; rfl)
        (fun τ ↦ by rw [scaleFromLeviCivitaHill_def]; rfl)
      (by rw [scaleFromLeviCivitaHill_def]; change invγ * w' (σ * T_min) 0 = _; rw [hσ_Tmin])
      (by rw [scaleFromLeviCivitaHill_def]; change invγ * w' (σ * T_min) 1 = _; rw [hσ_Tmin])
      hmin ((hdw s_min (Ioo_subset_Icc_self hs_min)).hasDerivAt
        (Icc_mem_nhds hs_min.1 hs_min.2)) hang
      (IsScaledHillSolutionOn.isLocalMin_and_angMom_eq_zero_iff_collision_of_ejection hU_sol le_rfl
        hK ⟨by dsimp [T_min]; positivity [hs_min.1],
          mul_lt_mul_of_pos_left hs_min.2 (by positivity)⟩ hU0)
    have hsub : Icc 0 s_min ⊆ Icc 0 S_max := Icc_subset_Icc_right hs_min.2.le
    have hsol_sub : Dynamics.IsHillLeviCivitaSolutionOn K (Icc 0 s_min) w := by
      rw [Dynamics.isHillLeviCivitaSolutionOn_def]
      exact ⟨w', fun s hs ↦ (hdw s (hsub hs)).mono hsub, fun s hs ↦ (hdw' s (hsub hs)).mono hsub,
        fun s hs ↦ hen s (hsub hs)⟩
    obtain ⟨hT_pos, hqc, hq0, hqT, hq_ne, hq_sol, hq_jac, _, _⟩ :=
      hsol_sub.pushOrbit_collision hs_min.1 hw0 hw_smin hne
    exact ⟨hw_smin, hT_pos, hqc, hq0, hqT, hq_ne, hq_sol, hq_jac⟩
  · refine Filter.Eventually.of_forall fun s ↦ ?_; simp only [hw_s, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]; positivity

private lemma tendsto_synodic_angMom_zero_of_lift {S_max T_col : ℝ}
    (P₀ : EuclideanSpace ℝ (Fin 2)) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    {w w' : ℝ → EuclideanSpace ℝ (Fin 2)} (hS : 0 < S_max) (hT : 0 < T_col)
    (hw_cont : ContinuousOn w (Icc 0 S_max)) (hw'_cont : ContinuousOn w' (Icc 0 S_max))
    (hwS : w S_max = 0) (hne : ∀ s ∈ Ioo 0 S_max, w s ≠ 0)
    (hdw : ∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s)
    (hT_eq : Dynamics.leviCivitaPushTime w S_max = T_col)
    (hq_eq : ∀ t ∈ Icc 0 T_col,
      q t = P₀ + Dynamics.leviCivitaSq (w (Dynamics.sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max t))) :
    Tendsto (fun t ↦ (q t - P₀) 0 * deriv q t 1 - (q t - P₀) 1 * deriv q t 0)
      (𝓝[<] T_col) (𝓝 0) := by
  let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2; let σ := Dynamics.sundmanInv g S_max
  have hg_cont : ContinuousOn g (Icc 0 S_max) := continuousOn_const.mul (hw_cont.norm.pow 2)
  have hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s :=
    fun s hs ↦ by dsimp [g]; positivity [norm_pos_iff.mpr (hne s hs)]
  have hT_sun : Dynamics.sundmanTime g S_max = T_col := by
    simpa [Dynamics.leviCivitaPushTime_def] using hT_eq
  have hσ_mono := Dynamics.strictMonoOn_sundmanInv hS hg_cont hg_pos
  have hσ_oo : ∀ t ∈ Ioo 0 T_col, σ t ∈ Ioo 0 S_max := fun t ht ↦ by
    have ht_sun : t ∈ Ioo 0 (Dynamics.sundmanTime g S_max) := hT_sun.symm ▸ ht
    exact ⟨by simpa [σ, Dynamics.sundmanInv_zero hS hg_cont hg_pos] using
        hσ_mono ⟨le_rfl, (hT_sun ▸ hT).le⟩ (Ioo_subset_Icc_self ht_sun) ht_sun.1,
      by simpa [σ, Dynamics.sundmanInv_sundmanTime hS hg_cont hg_pos ⟨hS.le, le_rfl⟩] using
        hσ_mono (Ioo_subset_Icc_self ht_sun) ⟨(hT_sun ▸ hT).le, le_rfl⟩ ht_sun.2⟩
  have h_ang_eq : ∀ t ∈ Ioo 0 T_col,
      (q t - P₀) 0 * deriv q t 1 - (q t - P₀) 1 * deriv q t 0 =
        (1 / 2) * (w (σ t) 0 * w' (σ t) 1 - w (σ t) 1 * w' (σ t) 0) := fun t ht ↦ by
    have hs_oo := hσ_oo t ht
    have hdw_t := (hdw (σ t) (Ioo_subset_Icc_self hs_oo)).hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
    have hdq_t : HasDerivAt q ((g (σ t))⁻¹ • Dynamics.leviCivitaDeriv (w (σ t)) (w' (σ t))) t :=
      (((Dynamics.hasDerivAt_leviCivitaSq_comp hdw_t).scomp t
        (Dynamics.hasDerivAt_sundmanInv hS hg_cont hg_pos
          (hT_sun.symm ▸ ht))).const_add P₀).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
            exact hq_eq τ (Ioo_subset_Icc_self hτ))
    have ha_sq : ‖w (σ t)‖ ^ 2 = w (σ t) 0 ^ 2 + w (σ t) 1 ^ 2 :=
      Dynamics.norm_sq_eq_coords (w (σ t))
    have ha_ne : w (σ t) 0 ^ 2 + w (σ t) 1 ^ 2 ≠ 0 := by
      rw [← ha_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne (σ t) hs_oo))
    rw [hq_eq t (Ioo_subset_Icc_self ht), add_sub_cancel_left, hdq_t.deriv]
    simp only [PiLp.smul_apply, smul_eq_mul, Dynamics.leviCivitaSq_zero_apply,
      Dynamics.leviCivitaSq_one_apply, Dynamics.leviCivitaDeriv_zero_apply,
      Dynamics.leviCivitaDeriv_one_apply, g, ha_sq]
    field_simp [ha_ne]; ring
  have hc (i : Fin 2) : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) :=
    (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous
  let M : ℝ → ℝ := fun s ↦ (1 / 2) * (w s 0 * w' s 1 - w s 1 * w' s 0)
  have hMσ_cont : ContinuousOn (fun t ↦ M (σ t)) (Icc 0 T_col) :=
    (continuousOn_const.mul (((hc 0).comp_continuousOn hw_cont |>.mul
        ((hc 1).comp_continuousOn hw'_cont)).sub
      (((hc 1).comp_continuousOn hw_cont).mul ((hc 0).comp_continuousOn hw'_cont)))).comp
      (hT_sun ▸ Dynamics.continuousOn_sundmanInv hS hg_cont hg_pos)
      fun t ht ↦ (Dynamics.sundmanTime_sundmanInv hS hg_cont hg_pos (hT_sun.symm ▸ ht)).1
  have hσT : σ T_col = S_max :=
    hT_sun ▸ Dynamics.sundmanInv_sundmanTime hS hg_cont hg_pos ⟨hS.le, le_rfl⟩
  have hlim_M : Tendsto (fun t ↦ M (σ t)) (𝓝[<] T_col) (𝓝 0) := by
    have ht := (hMσ_cont T_col ⟨hT.le, le_rfl⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self)))
    rwa [show M (σ T_col) = 0 by simp [M, hσT, hwS]] at ht
  exact hlim_M.congr' (by filter_upwards [Ioo_mem_nhdsLT hT] with t ht; exact (h_ang_eq t ht).symm)

/-- **Lemma 1** (, `main.tex:645–681`), reverse pure-synodic RTBP EC
characterization. -/
theorem rtbp_synodic_ec_orbit_has_angMom_tendsto_zero {μ C T_col : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hμ : μ < 1) (hT : 0 < T_col)
    (hq_cont : ContinuousOn q (Icc 0 T_col)) (hq0 : q 0 = Dynamics.rtbpPrimary1 μ)
    (hqT : q T_col = Dynamics.rtbpPrimary1 μ)
    (hsol : Dynamics.IsRTBPSolutionOn μ (Ioo 0 T_col) q)
    (hjac : ∀ t ∈ Ioo 0 T_col, Dynamics.rtbpJacobi μ (q t) (deriv q t) = C) :
    (∀ t ∈ Icc 0 T_col, ‖q T_col - Dynamics.rtbpPrimary1 μ‖ ≤ ‖q t - Dynamics.rtbpPrimary1 μ‖) ∧
      Tendsto (fun t ↦ (q t - Dynamics.rtbpPrimary1 μ) 0 * deriv q t 1 -
        (q t - Dynamics.rtbpPrimary1 μ) 1 * deriv q t 0) (𝓝[<] T_col) (𝓝 0) ∧
      ∃ S_max > 0, ∃ w w' : ℝ → EuclideanSpace ℝ (Fin 2),
        Dynamics.IsRTBPLeviCivitaSolutionOn μ C (Icc 0 S_max) w ∧
        (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
        w 0 = 0 ∧ w S_max = 0 ∧ (∀ s ∈ Ioo 0 S_max, w s ≠ 0) ∧
        Dynamics.leviCivitaPushTime w S_max = T_col ∧
        (∀ t ∈ Icc 0 T_col, Dynamics.rtbpLeviCivitaPushOrbit μ S_max w t = q t) ∧
        IsLocalMin (fun s ↦ ‖w s‖ ^ 2) S_max ∧
        w S_max 0 * w' S_max 1 - w S_max 1 * w' S_max 0 = 0 := by
  obtain ⟨S_max, hS, _, _, w, w', _, hdw, hdw', _, hw_sol, hw0, hwS, hne, _, hT_eq, hq_push, _⟩ :=
    Dynamics.exists_isRTBPLeviCivitaSolutionOn_of_collision hμ hT hq_cont hq0 hqT hsol hjac
  have hlim := tendsto_synodic_angMom_zero_of_lift (Dynamics.rtbpPrimary1 μ) q hS hT
    hw_sol.continuousOn (fun s hs ↦ (hdw' s hs).continuousWithinAt) hwS hne hdw hT_eq fun t ht ↦ by
      rw [← hq_push t ht, Dynamics.rtbpLeviCivitaPushOrbit_def]
  refine ⟨fun t _ ↦ by simp [hqT], hlim, S_max, hS, w, w', hw_sol, hdw, hw0, hwS, hne, hT_eq,
    hq_push, Filter.Eventually.of_forall fun s ↦ ?_, by simp [hwS]⟩
  simp only [hwS, norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity

/-- **Lemma 1** (, `main.tex:645–681`), reverse pure-synodic Hill EC
characterization. -/
theorem hill_synodic_ec_orbit_has_angMom_tendsto_zero {K T_col : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hT : 0 < T_col)
    (hq_cont : ContinuousOn q (Icc 0 T_col)) (hq0 : q 0 = 0) (hqT : q T_col = 0)
    (hsol : Dynamics.IsHillSolutionOn (Ioo 0 T_col) q)
    (hjac : ∀ t ∈ Ioo 0 T_col, Dynamics.hillJacobi (q t) (deriv q t) = K) :
    (∀ t ∈ Icc 0 T_col, ‖q T_col‖ ≤ ‖q t‖) ∧
      Tendsto (fun t ↦ q t 0 * deriv q t 1 - q t 1 * deriv q t 0) (𝓝[<] T_col) (𝓝 0) ∧
      ∃ S_max > 0, ∃ w w' : ℝ → EuclideanSpace ℝ (Fin 2),
        Dynamics.IsHillLeviCivitaSolutionOn K (Icc 0 S_max) w ∧
        (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
        w 0 = 0 ∧ w S_max = 0 ∧ (∀ s ∈ Ioo 0 S_max, w s ≠ 0) ∧
        Dynamics.leviCivitaPushTime w S_max = T_col ∧
        (∀ t ∈ Icc 0 T_col, Dynamics.hillLeviCivitaPushOrbit S_max w t = q t) ∧
        IsLocalMin (fun s ↦ ‖w s‖ ^ 2) S_max ∧
        w S_max 0 * w' S_max 1 - w S_max 1 * w' S_max 0 = 0 := by
  obtain ⟨S_max, hS, _, _, w, w', hdw, hdw', _, hw_sol, hw0, hwS, hne, _, hT_eq, hq_push, _⟩ :=
    Dynamics.exists_isHillLeviCivitaSolutionOn_of_collision hT hq_cont hq0 hqT hsol hjac
  have hlim := tendsto_synodic_angMom_zero_of_lift 0 q hS hT hw_sol.continuousOn
    (fun s hs ↦ (hdw' s hs).continuousWithinAt) hwS hne hdw hT_eq fun t ht ↦ by
      rw [← hq_push t ht, Dynamics.hillLeviCivitaPushOrbit_def, zero_add]
  simp only [sub_zero] at hlim
  refine ⟨fun t _ ↦ by simp [hqT], hlim, S_max, hS, w, w', hw_sol, hdw, hw0, hwS, hne, hT_eq,
    hq_push, Filter.Eventually.of_forall fun s ↦ ?_, by simp [hwS]⟩
  simp only [hwS, norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity

end

end Papers.arxiv_2203_02950
