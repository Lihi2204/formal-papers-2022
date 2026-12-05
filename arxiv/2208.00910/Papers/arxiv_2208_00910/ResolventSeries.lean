module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.HaagerupBounds
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.RadialWalk

import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Step-2 Operator Recurrence, Explicit Resolvent Series, and `ℓ^p` Spectral Inclusion

Formalization of the step-2 operator recurrence (`eq:recurrence_for_M1^2`), commutativity of
`μ_1^2` with `S_{2m}^+`, the explicit geometric resolvent series `resolventSeriesPlusCLM` on
`ℓ^p(V_±)` (`1 ≤ p ≤ ∞`), and the `ℓ^p` spectral inclusion `spectrum ℂ (laplacianCLM h p) ⊆
{γ | γ^2 ∈ Σ_p} ∪ {0}` (`prop:spectra`, `prop:spectrum_of_M1^2`) from Casadio Tarabusi and
Picardello (`arXiv:2208.00910v1`) under standard Lean axioms.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
`Sec:Spectrum_of_M2`, `eq:recurrence_for_M1^2`, `prop:spectra`, and `prop:spectrum_of_M1^2`.
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Step-2 Operator Identities, Resolvent Series, and Spectral Inclusion -/

section ResolventSeries

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

local notation "S₊[" G ", " o "]" => evenParitySet G o
local notation "S₋[" G ", " o "]" => (evenParitySet G o)ᶜ
local notation "ℓp₊[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o) ↦ ℂ) p
local notation "ℓp₋[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o)ᶜ ↦ ℂ) p

omit [G.LocallyFinite] in
private lemma even_dist_iff_of_dist_two_mul (hG : G.IsTree) (o u y : V) (m : ℕ)
    (hdy : G.dist u y = 2 * m) : Even (G.dist o u) ↔ Even (G.dist o y) := by
  have hconf := hG.dist_add_two_mul_dist_confluent o u y
  simp only [Nat.even_iff] at *; omega

private def plusSphereCard (qPlus qMinus m : ℕ) : ℕ :=
  if m = 0 then 1 else (qPlus + 1) * (qPlus * qMinus) ^ (m - 1) * qMinus

private lemma plusSphereCard_pos {qPlus qMinus : ℕ} (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    (m : ℕ) : 0 < plusSphereCard qPlus qMinus m := by
  cases m with
  | zero => simp [plusSphereCard]
  | succ k => simp only [plusSphereCard, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
              exact Nat.mul_pos (Nat.mul_pos (by omega)
                (Nat.pow_pos (Nat.mul_pos hqPlus hqMinus))) hqMinus

private lemma card_levelFinset_even_eq_plusSphereCard (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    {u : V} (hu : Even (G.dist o u)) (m : ℕ) :
    (h.isTree.levelFinset u (2 * m)).card = plusSphereCard qPlus qMinus m := by
  cases m with
  | zero => simp [plusSphereCard]
  | succ k =>
    simp only [plusSphereCard, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [h.card_levelFinset_center_two_mul_succ u k, h.degAt_of_even hu, h.oppDegAt_of_even hu]

private lemma extendCLM_sphereSumPlusCLM_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ℓp₊[G, o, p]) (w : V) :
    lp.extendCLM p S₊[G, o] (sphereSumPlusCLM h m p f) w =
      (plusSphereCard qPlus qMinus m : ℂ) *
        sphereAvg h.isTree (2 * m) (lp.extendCLM p S₊[G, o] f) w := by
  by_cases hw : w ∈ S₊[G, o]
  · rw [lp.extendCLM_apply_mem p S₊[G, o] _ hw, sphereSumPlusCLM_apply, sphereAvg_def,
      card_levelFinset_even_eq_plusSphereCard h (mem_evenParitySet_iff.mp hw) m]
    have hpos : (plusSphereCard qPlus qMinus m : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (plusSphereCard_pos hqPlus hqMinus m).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  · rw [lp.extendCLM_apply_notMem p S₊[G, o] _ hw, sphereAvg_def]
    have hsum0 : ∑ y ∈ h.isTree.levelFinset w (2 * m), lp.extendCLM p S₊[G, o] f y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ lp.extendCLM_apply_notMem p S₊[G, o] f <| by
        rw [mem_evenParitySet_iff] at hw ⊢
        exact mt (even_dist_iff_of_dist_two_mul h.isTree o w y m
          (h.isTree.mem_levelFinset_iff.mp hy)).mpr hw
    rw [hsum0, mul_zero, mul_zero]

private lemma laplacianAvg_const_mul (G : SimpleGraph V) [G.LocallyFinite] (c : ℂ) (g : V → ℂ)
    (v : V) : laplacianAvg G (fun w ↦ c * g w) v = c * laplacianAvg G g v := by
  simp [laplacianAvg_def, ← Finset.mul_sum]; ring

/-- Relation between `halvedLaplacianPlusCLM` and `sphereSumPlusCLM` at radius `2`. -/
theorem halvedLaplacianPlusCLM_eq_sphereSumPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (_hqMinus : 1 ≤ qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    halvedLaplacianPlusCLM h p = (((qPlus + 1) * qMinus : ℕ) : ℂ)⁻¹ • sphereSumPlusCLM h 1 p := by
  ext f u
  change halvedLaplacianPlusCLM h p f u =
    (((qPlus + 1) * qMinus : ℕ) : ℂ)⁻¹ * sphereSumPlusCLM h 1 p f u
  rw [halvedLaplacianPlusCLM_apply, sphereSumPlusCLM_apply, sphereAvg_def, mul_one,
    show (h.isTree.levelFinset u.1 2).card = (qPlus + 1) * qMinus by
      simpa [plusSphereCard] using
        card_levelFinset_even_eq_plusSphereCard h (mem_evenParitySet_iff.mp u.2) 1]

/-- Base `m = 0` identity `μ_1^2 ∘ S_0^+ = ((q_+ + 1)(q_- + 1))⁻¹ ((q_+ + 1) I + S_2^+)`. -/
theorem laplacianSqPlusCLM_comp_sphereSumPlusCLM_zero (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqMinus : 1 ≤ qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    laplacianSqPlusCLM h p ∘L sphereSumPlusCLM h 0 p =
      (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ)⁻¹ •
        (((qPlus + 1 : ℕ) : ℂ) • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] +
          sphereSumPlusCLM h 1 p) := by
  rw [sphereSumPlusCLM_zero, ContinuousLinearMap.comp_id,
    laplacianSqPlusCLM_eq_halvedLaplacianPlusCLM,
    halvedLaplacianPlusCLM_eq_sphereSumPlusCLM h hqMinus p]
  ext f u
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hqp1 : ((qPlus + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqm1 : ((qMinus + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hqp1, hqm1, hqm0]

/-- Step-2 recurrence on `V_+` for `m ≥ 1`:
`μ_1^2 ∘ S_{2m}^+ = ((q_+ + 1)(q_- + 1))⁻¹ (c_m S_{2m-2}^+ + (q_+ + q_-) S_{2m}^+ + S_{2m+2}^+)`.
-/
theorem laplacianSqPlusCLM_comp_sphereSumPlusCLM_of_pos
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    {m : ℕ} (hm : 1 ≤ m) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    laplacianSqPlusCLM h p ∘L sphereSumPlusCLM h m p =
      (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ)⁻¹ •
        (((if m = 1 then (qPlus + 1) * qMinus else qPlus * qMinus : ℕ) : ℂ) •
            sphereSumPlusCLM h (m - 1) p +
          ((qPlus + qMinus : ℕ) : ℂ) • sphereSumPlusCLM h m p +
          sphereSumPlusCLM h (m + 1) p) := by
  ext f u
  let g : V → ℂ := lp.extendCLM p S₊[G, o] f
  have hex : (lp.extendCLM p S₊[G, o] (sphereSumPlusCLM h m p f) : V → ℂ) =
      fun w ↦ (plusSphereCard qPlus qMinus m : ℂ) * sphereAvg h.isTree (2 * m) g w :=
    funext (extendCLM_sphereSumPlusCLM_eq h hqPlus hqMinus m p f)
  have havg_sum : ∀ k : ℕ, sphereAvg h.isTree (2 * k) g u.1 =
      ((plusSphereCard qPlus qMinus k : ℂ))⁻¹ * sphereSumPlusCLM h k p f u := fun k ↦ by
    rw [sphereSumPlusCLM_apply, sphereAvg_def,
      card_levelFinset_even_eq_plusSphereCard h (mem_evenParitySet_iff.mp u.2) k]
  have h1 : laplacianSqPlusCLM h p (sphereSumPlusCLM h m p f) u =
      (plusSphereCard qPlus qMinus m : ℂ) *
        (((qPlus + 1 : ℕ) : ℂ) * ((qMinus + 1 : ℕ) : ℂ))⁻¹ *
        (sphereAvg h.isTree (2 * (m - 1)) g u.1 +
          ((qPlus + qMinus : ℕ) : ℂ) * sphereAvg h.isTree (2 * m) g u.1 +
          ((qPlus * qMinus : ℕ) : ℂ) * sphereAvg h.isTree (2 * (m + 1)) g u.1) := by
    rw [laplacianSqPlusCLM_apply, hex]
    have hinner : laplacianAvg G (fun w ↦ (plusSphereCard qPlus qMinus m : ℂ) *
        sphereAvg h.isTree (2 * m) g w) =
        fun w ↦ (plusSphereCard qPlus qMinus m : ℂ) *
          laplacianAvg G (sphereAvg h.isTree (2 * m) g) w :=
      funext (laplacianAvg_const_mul G _ _)
    rw [hinner, laplacianAvg_const_mul,
      laplacianAvg_laplacianAvg_sphereAvg_even h hqPlus hqMinus hm g u.1,
      show 2 * m - 2 = 2 * (m - 1) by omega, show 2 * m + 2 = 2 * (m + 1) by omega]; ring
  change laplacianSqPlusCLM h p (sphereSumPlusCLM h m p f) u =
    (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ)⁻¹ *
      (((if m = 1 then (qPlus + 1) * qMinus else qPlus * qMinus : ℕ) : ℂ) *
          sphereSumPlusCLM h (m - 1) p f u +
        ((qPlus + qMinus : ℕ) : ℂ) * sphereSumPlusCLM h m p f u +
        sphereSumPlusCLM h (m + 1) p f u)
  rw [h1, havg_sum (m - 1), havg_sum m, havg_sum (m + 1)]
  have hqp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hqm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.sub_self, ite_true, plusSphereCard, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel, Nat.cast_one, Nat.cast_mul, Nat.cast_add, pow_zero, pow_one, mul_one,
      one_mul, inv_one]
    field_simp [hqp0, hqm0, hqp1, hqm1]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hne : k + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      show k + 2 - 1 = k + 1 by omega, show k + 2 + 1 = k + 3 by omega]
    have hpc1 : (plusSphereCard qPlus qMinus (k + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (plusSphereCard_pos hqPlus hqMinus (k + 1)).ne'
    have hpc2 : (plusSphereCard qPlus qMinus (k + 2) : ℂ) =
        ((qPlus * qMinus : ℕ) : ℂ) * (plusSphereCard qPlus qMinus (k + 1) : ℂ) := by
      simp only [plusSphereCard, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast; ring
    have hpc3 : (plusSphereCard qPlus qMinus (k + 3) : ℂ) =
        ((qPlus * qMinus : ℕ) : ℂ) * (plusSphereCard qPlus qMinus (k + 2) : ℂ) := by
      simp only [plusSphereCard, Nat.succ_ne_zero, ite_false]
      push_cast; ring
    rw [hpc3, hpc2]; push_cast; field_simp [hqp0, hqm0, hqp1, hqm1, hpc1]

/-- Commutativity of `laplacianSqPlusCLM h p` with `sphereSumPlusCLM h m p` for all `m : ℕ`. -/
theorem commute_laplacianSqPlusCLM_sphereSumPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    laplacianSqPlusCLM h p ∘L sphereSumPlusCLM h m p =
      sphereSumPlusCLM h m p ∘L laplacianSqPlusCLM h p := by
  let M := laplacianSqPlusCLM h p
  let C : ℂ := (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ)
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  change M ∘L sphereSumPlusCLM h m p = sphereSumPlusCLM h m p ∘L M
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 =>
      have h0 := laplacianSqPlusCLM_comp_sphereSumPlusCLM_zero h hqMinus p
      rw [sphereSumPlusCLM_zero, ContinuousLinearMap.comp_id] at h0
      have hS1 : sphereSumPlusCLM h 1 p =
          C • M - ((qPlus + 1 : ℕ) : ℂ) • ContinuousLinearMap.id ℂ _ := by
        change M = C⁻¹ • (((qPlus + 1 : ℕ) : ℂ) • ContinuousLinearMap.id ℂ _ +
          sphereSumPlusCLM h 1 p) at h0
        rw [h0, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hC, one_smul, add_sub_cancel_left]
      rw [hS1]; simp [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    | k + 2 =>
      have hk1 := laplacianSqPlusCLM_comp_sphereSumPlusCLM_of_pos h hqPlus hqMinus
        (by omega : 1 ≤ k + 1) p
      set c₁ : ℂ := ((if k + 1 = 1 then (qPlus + 1) * qMinus else qPlus * qMinus : ℕ) : ℂ)
      change M ∘L sphereSumPlusCLM h (k + 1) p = C⁻¹ • (c₁ • sphereSumPlusCLM h k p +
        ((qPlus + qMinus : ℕ) : ℂ) • sphereSumPlusCLM h (k + 1) p +
        sphereSumPlusCLM h (k + 2) p) at hk1
      have hSk2 : sphereSumPlusCLM h (k + 2) p =
          C • (M ∘L sphereSumPlusCLM h (k + 1) p) - c₁ • sphereSumPlusCLM h k p -
            ((qPlus + qMinus : ℕ) : ℂ) • sphereSumPlusCLM h (k + 1) p := by
        rw [hk1, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hC, one_smul]; abel
      have ih_k := ih k (by omega)
      have ih_k1 := ih (k + 1) (by omega)
      rw [hSk2]
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ih_k]
      have hassoc : M ∘L (M ∘L sphereSumPlusCLM h (k + 1) p) =
          (M ∘L sphereSumPlusCLM h (k + 1) p) ∘L M := by
        calc M ∘L (M ∘L sphereSumPlusCLM h (k + 1) p)
            = M ∘L (sphereSumPlusCLM h (k + 1) p ∘L M) := by rw [ih_k1]
          _ = (M ∘L sphereSumPlusCLM h (k + 1) p) ∘L M :=
              (ContinuousLinearMap.comp_assoc M (sphereSumPlusCLM h (k + 1) p) M).symm
      rw [hassoc, ih_k1]

/-- Geometric convergence of the even-sphere sum series when `‖r‖ * 𝔮 ^ τ(p) < 1`. -/
theorem summable_sphereSumPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℂ}
    (hr : ‖r‖ * (qmean qPlus qMinus) ^ tauExp p < 1) :
    Summable fun m : ℕ ↦ (r / (qmean qPlus qMinus : ℂ)) ^ m • sphereSumPlusCLM h m p := by
  let C₀ : ℝ := (((max qPlus qMinus + 1) * max qPlus qMinus : ℕ) : ℝ)
  let ρ : ℝ := ‖r‖ * (qmean qPlus qMinus) ^ tauExp p
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hqPlus hqMinus
  have hρ_nn : 0 ≤ ρ := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hqm_pos.le _)
  have hρ_norm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ_nn]
  have hs0 : Summable fun m : ℕ ↦ ρ ^ m := summable_geometric_of_lt_one hρ_nn hr
  have hs1 : Summable fun m : ℕ ↦ (m : ℝ) * ρ ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hρ_norm
  have hdom : Summable fun m : ℕ ↦ C₀ * (2 * (m : ℝ) + 1) * ρ ^ m := by
    rw [show (fun m : ℕ ↦ C₀ * (2 * (m : ℝ) + 1) * ρ ^ m) =
        fun m : ℕ ↦ (2 * C₀) * ((m : ℝ) * ρ ^ m) + C₀ * ρ ^ m by ext m; ring]
    exact (hs1.mul_left (2 * C₀)).add (hs0.mul_left C₀)
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  have hrpow_lin : (2 * (m : ℝ) + 1) ^ (1 - tauExp p) ≤ 2 * (m : ℝ) + 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith [tauExp_nonneg p])).trans_eq (Real.rpow_one _)
  have hpow_q : (‖r‖ / qmean qPlus qMinus) ^ m * (qmean qPlus qMinus) ^ ((1 + tauExp p) * m) =
      ρ ^ m := by
    rw [div_pow, div_mul_eq_mul_div, ← Real.rpow_natCast (qmean qPlus qMinus) m,
      div_eq_mul_inv, ← Real.rpow_neg hqm_pos.le, mul_assoc, ← Real.rpow_add hqm_pos,
      show (1 + tauExp p) * (m : ℝ) + -(m : ℝ) = tauExp p * (m : ℝ) by ring,
      Real.rpow_mul hqm_pos.le, Real.rpow_natCast, ← mul_pow]
  calc ‖(r / (qmean qPlus qMinus : ℂ)) ^ m • sphereSumPlusCLM h m p‖
      = (‖r‖ / qmean qPlus qMinus) ^ m * ‖sphereSumPlusCLM h m p‖ := by
        rw [norm_smul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hqm_pos.le]
    _ ≤ (‖r‖ / qmean qPlus qMinus) ^ m * (C₀ * (2 * (m : ℝ) + 1) ^ (1 - tauExp p) *
          (qmean qPlus qMinus) ^ ((1 + tauExp p) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (norm_sphereSumPlusCLM_le h hqPlus hqMinus m p) (by positivity)
    _ ≤ (‖r‖ / qmean qPlus qMinus) ^ m * (C₀ * (2 * (m : ℝ) + 1) *
          (qmean qPlus qMinus) ^ ((1 + tauExp p) * (m : ℝ))) := by gcongr
    _ = C₀ * (2 * (m : ℝ) + 1) * ρ ^ m := by rw [← hpow_q]; ring

/-- Explicit geometric resolvent series on `ℓ^p(V_+)`:
`R_+(\gamma) = ∑_{m=0}^∞ (\mathfrak{B}(\gamma)/\mathfrak{q})^m S_{2m}^+`. -/
noncomputable def resolventSeriesPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℂ) : ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
  ∑' m : ℕ, (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ m • sphereSumPlusCLM h m p

/-- Definitional unfolding of `resolventSeriesPlusCLM`. -/
theorem resolventSeriesPlusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℂ) :
    resolventSeriesPlusCLM h p γ =
      ∑' m : ℕ, (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ m •
        sphereSumPlusCLM h m p := by rw [resolventSeriesPlusCLM]

private lemma resolvent_quadratic_coeff (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (γ : ℂ) :
    let z := hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)
    let C : ℂ := (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ)
    γ ^ 2 * z - C⁻¹ * (1 + ((qPlus + qMinus : ℕ) : ℂ) * z) =
      C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ 2) := by
  intro z C
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (qmean_pos hqPlus hqMinus).ne'
  have hC_ne : C ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hqmsq : ((qPlus * qMinus : ℕ) : ℂ) = (qmean qPlus qMinus : ℂ) ^ 2 := by
    push_cast; exact_mod_cast (qmean_sq qPlus qMinus).symm
  have hBsq := hitProdB_sq hqPlus hqMinus γ
  rw [gammaSqParam_def] at hBsq
  change γ ^ 2 * z - C⁻¹ * (1 + ((qPlus + qMinus : ℕ) : ℂ) * z) =
    C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ 2)
  rw [hqmsq]; dsimp [z, C]; push_cast; field_simp [hqm_ne, hC_ne] at hBsq ⊢
  linear_combination -hBsq

private lemma summable_resolventSeriesPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] {γ : ℂ}
    (hγ : γ ^ 2 ∉ sigmaEllipse qPlus qMinus p) :
    Summable fun m : ℕ ↦
      (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ m • sphereSumPlusCLM h m p := by
  have hB_lt : ‖hitProdB qPlus qMinus γ‖ < (qmean qPlus qMinus) ^ (-tauExp p) :=
    lt_of_not_ge (mt (sq_mem_sigmaEllipse_iff_norm_hitProdB hqPlus hqMinus).mpr hγ)
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hqPlus hqMinus
  have hr_lt : ‖hitProdB qPlus qMinus γ‖ * (qmean qPlus qMinus) ^ tauExp p < 1 := by
    have hrpow := Real.rpow_pos_of_pos hqm_pos (tauExp p)
    calc ‖hitProdB qPlus qMinus γ‖ * (qmean qPlus qMinus) ^ tauExp p
        < (qmean qPlus qMinus) ^ (-tauExp p) * (qmean qPlus qMinus) ^ tauExp p := by gcongr
      _ = 1 := by rw [← Real.rpow_add hqm_pos, neg_add_cancel, Real.rpow_zero]
  exact summable_sphereSumPlusCLM h hqPlus hqMinus p hr_lt

private lemma sub_laplacianSqPlusCLM_comp_partialSum
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℂ) (N : ℕ) :
    let z := hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)
    let C : ℂ := (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ)
    let denom := γ ^ 2 - (1 + (qMinus : ℂ) * z) / ((qMinus : ℂ) + 1)
    (γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p) ∘L
        (∑ m ∈ Finset.range (N + 2), z ^ m • sphereSumPlusCLM h m p) =
      denom • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] +
        (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ (N + 2))) • sphereSumPlusCLM h (N + 1) p -
        (C⁻¹ * z ^ (N + 1)) • sphereSumPlusCLM h (N + 2) p := by
  intro z C denom
  let S := fun m ↦ sphereSumPlusCLM h m p
  let A := γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p
  have hCeq : (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ) = C := rfl
  have hquad := resolvent_quadratic_coeff hqPlus hqMinus γ
  have h0 : A ∘L S 0 = (γ ^ 2 - C⁻¹ * ((qPlus + 1 : ℕ) : ℂ)) • S 0 - C⁻¹ • S 1 := by
    have hz0 := laplacianSqPlusCLM_comp_sphereSumPlusCLM_zero h hqMinus p
    rw [hCeq] at hz0
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      hz0, ← sphereSumPlusCLM_zero h p]
    simp only [smul_add, smul_smul]; module
  have h1 : A ∘L S 1 = -(C⁻¹ * (((qPlus + 1) * qMinus : ℕ) : ℂ)) • S 0 +
      (γ ^ 2 - C⁻¹ * ((qPlus + qMinus : ℕ) : ℂ)) • S 1 - C⁻¹ • S 2 := by
    have hz1 := laplacianSqPlusCLM_comp_sphereSumPlusCLM_of_pos h hqPlus hqMinus le_rfl p
    simp only [Nat.sub_self, ite_true] at hz1; rw [hCeq] at hz1
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      hz1]
    simp only [smul_add, smul_smul]; module
  have hs : ∀ k : ℕ, A ∘L S (k + 2) = -(C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ))) • S (k + 1) +
      (γ ^ 2 - C⁻¹ * ((qPlus + qMinus : ℕ) : ℂ)) • S (k + 2) - C⁻¹ • S (k + 3) := fun k ↦ by
    have hzk := laplacianSqPlusCLM_comp_sphereSumPlusCLM_of_pos h hqPlus hqMinus
      (by omega : 1 ≤ k + 2) p
    have hne : k + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      show k + 2 - 1 = k + 1 by omega, show k + 2 + 1 = k + 3 by omega, hCeq] at hzk
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      hzk]
    simp only [smul_add, smul_smul]; module
  have hqp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hqm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have hI_c : γ ^ 2 - C⁻¹ * ((qPlus + 1 : ℕ) : ℂ) -
      z * (C⁻¹ * (((qPlus + 1) * qMinus : ℕ) : ℂ)) = denom := by
    dsimp [denom, C]; push_cast; field_simp [hqp1, hqm1]; ring
  have hS1_c : z * γ ^ 2 - C⁻¹ - z * (C⁻¹ * ((qPlus + qMinus : ℕ) : ℂ)) =
      C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ 2) := by
    dsimp [z, C] at hquad ⊢; linear_combination hquad
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one]
    change A ∘L (S 0 + z • S 1) = denom • ContinuousLinearMap.id ℂ _ +
      (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ 2)) • S 1 - (C⁻¹ * z) • S 2
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, h0, h1,
      ← sphereSumPlusCLM_zero h p, ← hI_c, ← hS1_c]
    simp only [smul_sub, smul_add, smul_smul, mul_comm]; module
  | succ k ih =>
    change A ∘L (∑ m ∈ Finset.range (k + 3), z ^ m • S m) =
      denom • ContinuousLinearMap.id ℂ _ +
        (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ (k + 3))) • S (k + 2) -
        (C⁻¹ * z ^ (k + 2)) • S (k + 3)
    rw [Finset.sum_range_succ, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    change A ∘L (∑ m ∈ Finset.range (k + 2), z ^ m • S m) + z ^ (k + 2) • (A ∘L S (k + 2)) = _
    rw [ih, hs k]
    have hk : z ^ (k + 2) * γ ^ 2 - C⁻¹ * z ^ (k + 1) -
        z ^ (k + 2) * (C⁻¹ * ((qPlus + qMinus : ℕ) : ℂ)) =
        C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ (k + 3)) := by
      have hmul := congrArg (fun x ↦ z ^ (k + 1) * x) hquad
      dsimp [z, C] at hmul ⊢; linear_combination hmul
    rw [← hk]; dsimp [S]; simp only [smul_sub, smul_add, smul_smul,
      mul_comm, mul_left_comm, mul_assoc]; module

/-- Left-inverse resolvent identity for `laplacianSqPlusCLM` outside `Σ_p`. -/
theorem sub_laplacianSqPlusCLM_comp_resolventSeriesPlusCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {γ : ℂ} (hγ : γ ^ 2 ∉ sigmaEllipse qPlus qMinus p) :
    (γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p) ∘L
        resolventSeriesPlusCLM h p γ =
      (γ ^ 2 - (1 + (qMinus : ℂ) * (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ))) /
        ((qMinus : ℂ) + 1)) • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] := by
  have hsumm := summable_resolventSeriesPlusCLM h hqPlus hqMinus p hγ
  set z : ℂ := hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)
  set C : ℂ := (((qPlus + 1) * (qMinus + 1) : ℕ) : ℂ)
  set A : ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
    γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p
  set R_N : ℕ → ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
    fun N ↦ ∑ m ∈ Finset.range (N + 2), z ^ m • sphereSumPlusCLM h m p
  have hR_lim : Tendsto R_N atTop (𝓝 (resolventSeriesPlusCLM h p γ)) :=
    (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
  have hLHS_lim : Tendsto (fun N ↦ A ∘L R_N N) atTop (𝓝 (A ∘L resolventSeriesPlusCLM h p γ)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hR_lim
  have ht_zero := hsumm.tendsto_atTop_zero
  have hz_ne : z ≠ 0 := by
    have hmul := hitProdB_mul_tilde hqPlus hqMinus γ
    exact div_ne_zero (fun h0 ↦ by simp [h0] at hmul)
      (Complex.ofReal_ne_zero.mpr (qmean_pos hqPlus hqMinus).ne')
  have ht1 : Tendsto (fun N : ℕ ↦ (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ (N + 2))) •
      sphereSumPlusCLM h (N + 1) p) atTop (𝓝 0) := by
    rw [show (fun N : ℕ ↦ (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ (N + 2))) •
        sphereSumPlusCLM h (N + 1) p) = fun N : ℕ ↦ (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z)) •
          (z ^ (N + 1) • sphereSumPlusCLM h (N + 1) p) by
      ext N; simp [pow_succ, smul_smul, mul_assoc, mul_left_comm, mul_comm]]
    have h' := (ht_zero.comp (tendsto_add_atTop_nat 1)).const_smul
      (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z))
    rw [smul_zero] at h'
    exact h'
  have ht2 : Tendsto (fun N : ℕ ↦ (C⁻¹ * z ^ (N + 1)) • sphereSumPlusCLM h (N + 2) p)
      atTop (𝓝 0) := by
    rw [show (fun N : ℕ ↦ (C⁻¹ * z ^ (N + 1)) • sphereSumPlusCLM h (N + 2) p) =
        fun N : ℕ ↦ (C⁻¹ * z⁻¹) • (z ^ (N + 2) • sphereSumPlusCLM h (N + 2) p) by
      funext N; rw [smul_smul]; congr 1; field_simp [hz_ne]; ring]
    have h' := (ht_zero.comp (tendsto_add_atTop_nat 2)).const_smul (C⁻¹ * z⁻¹)
    rw [smul_zero] at h'
    exact h'
  have hRHS_lim : Tendsto (fun N : ℕ ↦
      (γ ^ 2 - (1 + (qMinus : ℂ) * z) / ((qMinus : ℂ) + 1)) •
          ContinuousLinearMap.id ℂ ℓp₊[G, o, p] +
        (C⁻¹ * (((qPlus * qMinus : ℕ) : ℂ) * z ^ (N + 2))) • sphereSumPlusCLM h (N + 1) p -
        (C⁻¹ * z ^ (N + 1)) • sphereSumPlusCLM h (N + 2) p) atTop
      (𝓝 ((γ ^ 2 - (1 + (qMinus : ℂ) * z) / ((qMinus : ℂ) + 1)) •
          ContinuousLinearMap.id ℂ ℓp₊[G, o, p])) := by
    simpa using (tendsto_const_nhds.add ht1).sub ht2
  rw [funext (sub_laplacianSqPlusCLM_comp_partialSum h hqPlus hqMinus p γ)] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- Right-inverse resolvent identity for `laplacianSqPlusCLM` outside `Σ_p`. -/
theorem resolventSeriesPlusCLM_comp_sub_laplacianSqPlusCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {γ : ℂ} (hγ : γ ^ 2 ∉ sigmaEllipse qPlus qMinus p) :
    resolventSeriesPlusCLM h p γ ∘L
        (γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p) =
      (γ ^ 2 - (1 + (qMinus : ℂ) * (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ))) /
        ((qMinus : ℂ) + 1)) • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] := by
  have hsumm := summable_resolventSeriesPlusCLM h hqPlus hqMinus p hγ
  set z : ℂ := hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)
  set A : ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
    γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p
  set R_N : ℕ → ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
    fun N ↦ ∑ m ∈ Finset.range (N + 2), z ^ m • sphereSumPlusCLM h m p
  have hR_lim : Tendsto R_N atTop (𝓝 (resolventSeriesPlusCLM h p γ)) :=
    (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
  have hcomm_N : ∀ N, A ∘L R_N N = R_N N ∘L A := fun N ↦ by
    change A * (∑ m ∈ Finset.range (N + 2), z ^ m • sphereSumPlusCLM h m p) =
      (∑ m ∈ Finset.range (N + 2), z ^ m • sphereSumPlusCLM h m p) * A
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    change A ∘L (z ^ m • sphereSumPlusCLM h m p) = (z ^ m • sphereSumPlusCLM h m p) ∘L A
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]; congr 1; dsimp [A]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
      commute_laplacianSqPlusCLM_sphereSumPlusCLM h hqPlus hqMinus m p]
  have h1 : Tendsto (fun N ↦ A ∘L R_N N) atTop (𝓝 (A ∘L resolventSeriesPlusCLM h p γ)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hR_lim
  have h2 : Tendsto (fun N ↦ R_N N ∘L A) atTop (𝓝 (resolventSeriesPlusCLM h p γ ∘L A)) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.comp hR_lim
  rw [funext hcomm_N] at h1; rw [← tendsto_nhds_unique h1 h2]
  exact sub_laplacianSqPlusCLM_comp_resolventSeriesPlusCLM h hqPlus hqMinus p hγ

/-- For `1 < qPlus, 1 < qMinus` and `γ ≠ 0`, `γ - genHitMinus qPlus qMinus γ ≠ 0`. -/
theorem sub_genHitMinus_ne_zero {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) : γ - genHitMinus qPlus qMinus γ ≠ 0 := by
  intro heq
  have hgm : genHitMinus qPlus qMinus γ = γ := (sub_eq_zero.mp heq).symm
  have hquad := genHitPlus_quadratic_eq (by omega : 0 < qPlus) (by omega : 0 < qMinus) hγ
  rw [hgm] at hquad
  have hqp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hF0 : γ * genHitPlus qPlus qMinus γ = 1 := by
    field_simp [hqp1] at hquad; linear_combination hquad
  have hB : hitProdB qPlus qMinus γ = (qmean qPlus qMinus : ℂ) := by
    rw [hitProdB_eq_qmean_mul_genHit (by omega) (by omega) hγ, mul_assoc, hgm,
      mul_comm _ γ, hF0, mul_one]
  have hle := norm_hitProdB_le_one (by omega : 0 < qPlus) (by omega : 0 < qMinus) γ
  rw [hB, Complex.norm_real, Real.norm_of_nonneg (qmean_nonneg _ _)] at hle
  have hqm1 : 1 < qmean qPlus qMinus := by
    rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
    exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (by omega))
  linarith

private lemma resolventDenom_ne_zero {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {γ : ℂ} (hcond : γ ^ 2 ≠ 0 ∨ qMinus < qPlus) :
    γ ^ 2 - (1 + (qMinus : ℂ) * (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ))) /
      ((qMinus : ℂ) + 1) ≠ 0 := by
  have hqm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos (by omega) (by omega)
  by_cases hγ : γ = 0
  · subst hγ; have hlt : qMinus < qPlus := hcond.resolve_left (by simp)
    rw [hitProdB_zero_eq (by omega) (by omega), zero_pow (by norm_num), zero_sub, neg_ne_zero,
      min_eq_right hlt.le]
    have hqmsq : (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * (qMinus : ℂ) := by
      exact_mod_cast qmean_sq qPlus qMinus
    have h1 : 1 + (qMinus : ℂ) * (-((((qMinus : ℝ) / qmean qPlus qMinus : ℝ) : ℂ)) /
        (qmean qPlus qMinus : ℂ)) = ((qPlus : ℂ) - (qMinus : ℂ)) / (qPlus : ℂ) := by
      have hqp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqm0 : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqm_pos.ne'
      push_cast; field_simp [hqp0, hqm0]; rw [hqmsq]; ring
    rw [h1]
    exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hlt.ne'))
      (Nat.cast_ne_zero.mpr (by omega))) hqm1
  · have hdiv := hitProdB_div_qmean_eq_minus (by omega : 0 < qPlus) (by omega : 0 < qMinus) hγ
    have hqm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 + (qMinus : ℂ) * (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ))) /
        ((qMinus : ℂ) + 1) = γ * genHitMinus qPlus qMinus γ by
      rw [hdiv]; field_simp [hqm0, hqm1]; ring,
      show γ ^ 2 - γ * genHitMinus qPlus qMinus γ = γ * (γ - genHitMinus qPlus qMinus γ) by ring]
    exact mul_ne_zero hγ (sub_genHitMinus_ne_zero hp hm hγ)

private lemma exists_sq_eq (w : ℂ) : ∃ γ : ℂ, γ ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log w / 2) = Complex.log w by ring,
      Complex.exp_log hw]

/-- Any `w ∉ Σ_p` (with `w ≠ 0 ∨ q_- < q_+`) lies outside `spectrum ℂ (laplacianSqPlusCLM h p)`. -/
theorem not_mem_spectrum_laplacianSqPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∉ sigmaEllipse qPlus qMinus p) (hcond : w ≠ 0 ∨ qMinus < qPlus) :
    w ∉ spectrum ℂ (laplacianSqPlusCLM h p) := by
  obtain ⟨γ, rfl⟩ := exists_sq_eq w; rw [spectrum.mem_iff, not_not]
  have h1 := sub_laplacianSqPlusCLM_comp_resolventSeriesPlusCLM h
    (by omega : 1 ≤ qPlus) (by omega : 1 ≤ qMinus) p hw
  have h2 := resolventSeriesPlusCLM_comp_sub_laplacianSqPlusCLM h
    (by omega : 1 ≤ qPlus) (by omega : 1 ≤ qMinus) p hw
  set d := γ ^ 2 - (1 + (qMinus : ℂ) * (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ))) /
    ((qMinus : ℂ) + 1)
  have hd : d ≠ 0 := resolventDenom_ne_zero hqPlus hqMinus hcond
  refine ⟨⟨algebraMap ℂ (ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p]) (γ ^ 2) - laplacianSqPlusCLM h p,
      d⁻¹ • resolventSeriesPlusCLM h p γ, ?_, ?_⟩, rfl⟩
  · change (γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p) ∘L
        (d⁻¹ • resolventSeriesPlusCLM h p γ) = ContinuousLinearMap.id ℂ ℓp₊[G, o, p]
    rw [ContinuousLinearMap.comp_smul, h1, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · change (d⁻¹ • resolventSeriesPlusCLM h p γ) ∘L
        (γ ^ 2 • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p) =
      ContinuousLinearMap.id ℂ ℓp₊[G, o, p]
    rw [ContinuousLinearMap.smul_comp, h2, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Spectral inclusion `spectrum ℂ (laplacianSqPlusCLM h p) ⊆ Σ_p ∪ {0}` for all `1 ≤ p ≤ ∞`. -/
theorem spectrum_laplacianSqPlusCLM_subset (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianSqPlusCLM h p) ⊆ sigmaEllipse qPlus qMinus p ∪ {0} := fun w hw ↦ by
  by_cases hw0 : w = 0
  · exact Or.inr hw0
  · by_contra hnot
    exact not_mem_spectrum_laplacianSqPlusCLM h hqPlus hqMinus p
      (fun hmem ↦ hnot (Or.inl hmem)) (Or.inl hw0) hw

/-- Spectral inclusion `spectrum ℂ (laplacianSqPlusCLM h p) ⊆ Σ_p` when `qMinus < qPlus`. -/
theorem spectrum_laplacianSqPlusCLM_subset_of_lt (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) (hlt : qMinus < qPlus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianSqPlusCLM h p) ⊆ sigmaEllipse qPlus qMinus p := fun _ hw ↦ by
  by_contra hnot; exact not_mem_spectrum_laplacianSqPlusCLM h hqPlus hqMinus p hnot (Or.inr hlt) hw

private lemma sigmaEllipse_swap (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    sigmaEllipse qMinus qPlus p = sigmaEllipse qPlus qMinus p := by
  ext w; rw [sigmaEllipse_def, sigmaEllipse_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    qmean_swap qMinus qPlus, show deltaParam qMinus qPlus w = deltaParam qPlus qMinus w by
      rw [deltaParam_def, deltaParam_def, qmean_swap qMinus qPlus]; ring]

/-- Re-rooting at an odd neighbor `v₁` of `o` swaps `qPlus` and `qMinus`, conjugates
`laplacianSqMinusCLM h p` to `laplacianSqPlusCLM h' p`, and preserves `laplacianCLM` spectrum. -/
theorem exists_reroot_odd_spectrum_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (v₁ : V) (h' : G.IsSemiHomogeneousTree v₁ qMinus qPlus),
      G.Adj o v₁ ∧
        spectrum ℂ (laplacianSqMinusCLM h p) = spectrum ℂ (laplacianSqPlusCLM h' p) ∧
        spectrum ℂ (laplacianCLM h p) = spectrum ℂ (laplacianCLM h' p) := by
  have hne : (G.neighborFinset o).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, h.degree_even (by simp)]
    exact Nat.succ_pos qPlus
  obtain ⟨v₁, hv₁⟩ := hne
  have hadj : G.Adj o v₁ := (mem_neighborFinset G o v₁).mp hv₁
  let h' : G.IsSemiHomogeneousTree v₁ qMinus qPlus :=
    h.reroot_odd (by rw [dist_eq_one_iff_adj.mpr hadj]; exact odd_one)
  have hS_eq : S₋[G, o] = S₊[G, v₁] := Set.ext fun u ↦ by
    rw [Set.mem_compl_iff, mem_evenParitySet_iff, mem_evenParitySet_iff]
    have hstep := h.isTree.dist_eq_add_one_or_add_one_eq_of_adj u hadj
    rw [G.dist_comm (u := u) (v := v₁), G.dist_comm (u := u) (v := o)] at hstep
    rcases hstep with he | he <;> { simp only [he, Nat.even_iff]; omega }
  let fwd : ℓp₋[G, o, p] →L[ℂ] ℓp₊[G, v₁, p] :=
    lp.restrictCLM p S₊[G, v₁] ∘L lp.extendCLM p S₋[G, o]
  let bwd : ℓp₊[G, v₁, p] →L[ℂ] ℓp₋[G, o, p] :=
    lp.restrictCLM p S₋[G, o] ∘L lp.extendCLM p S₊[G, v₁]
  let e : ℓp₋[G, o, p] ≃L[ℂ] ℓp₊[G, v₁, p] := ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun f ↦ lp.ext <| funext fun u ↦ by
      have hu' : u.1 ∈ S₊[G, v₁] := hS_eq ▸ u.2; simp [fwd, bwd, hu', u.2])
    (fun g ↦ lp.ext <| funext fun u ↦ by
      have hu' : u.1 ∈ S₋[G, o] := hS_eq.symm ▸ u.2; simp [fwd, bwd, hu', u.2])
  have hconj : e.conjContinuousAlgEquiv (laplacianSqMinusCLM h p) = laplacianSqPlusCLM h' p := by
    ext g u; have hu' : u.1 ∈ S₋[G, o] := hS_eq.symm ▸ u.2
    have hex_eq : lp.extendCLM p S₋[G, o] (bwd g) = lp.extendCLM p S₊[G, v₁] g := by
      ext x; by_cases hx : x ∈ S₋[G, o]
      · have hx' : x ∈ S₊[G, v₁] := hS_eq ▸ hx; simp [bwd, hx, hx']
      · have hx' : x ∉ S₊[G, v₁] := fun hm ↦ hx (hS_eq.symm ▸ hm); simp [hx, hx']
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
    change lp.restrictCLM p S₊[G, v₁]
      (lp.extendCLM p S₋[G, o] (laplacianSqMinusCLM h p (bwd g))) u = laplacianSqPlusCLM h' p g u
    rw [lp.restrictCLM_apply, lp.extendCLM_apply_mem _ _ _ hu',
      laplacianSqMinusCLM_apply, laplacianSqPlusCLM_apply, hex_eq]
  have hspec_sq := (AlgEquiv.spectrum_eq e.conjContinuousAlgEquiv.toAlgEquiv _).symm.trans
    (congrArg (spectrum ℂ) hconj)
  have hspec_lap : spectrum ℂ (laplacianCLM h p) = spectrum ℂ (laplacianCLM h' p) := by
    rw [show laplacianCLM h p = laplacianCLM h' p by
      ext f x; rw [laplacianCLM_apply, laplacianCLM_apply]]
  exact ⟨v₁, h', hadj, hspec_sq, hspec_lap⟩

/-- Spectral inclusion `spectrum ℂ (laplacianSqMinusCLM h p) ⊆ Σ_p ∪ {0}` for all `1 ≤ p ≤ ∞`. -/
theorem spectrum_laplacianSqMinusCLM_subset (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianSqMinusCLM h p) ⊆ sigmaEllipse qPlus qMinus p ∪ {0} := fun w hw ↦ by
  by_cases hw0 : w = 0
  · exact Or.inr hw0
  · have hmem : w ∈ spectrum ℂ (laplacianSqPlusCLM h p) \ {0} := by
      rw [spectrum_nonzero_laplacianSqPlusCLM_eq_minus]; exact ⟨hw, hw0⟩
    exact spectrum_laplacianSqPlusCLM_subset h hqPlus hqMinus p hmem.1

/-- Spectral inclusion `spectrum ℂ (laplacianSqMinusCLM h p) ⊆ Σ_p` when `qPlus < qMinus`. -/
theorem spectrum_laplacianSqMinusCLM_subset_of_lt (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) (hlt : qPlus < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianSqMinusCLM h p) ⊆ sigmaEllipse qPlus qMinus p := by
  obtain ⟨_v₁, h', _hadj, hspec, _⟩ := exists_reroot_odd_spectrum_eq h p
  rw [hspec, ← sigmaEllipse_swap qPlus qMinus p]
  exact spectrum_laplacianSqPlusCLM_subset_of_lt h' hqMinus hqPlus hlt p

/-- Full `1 ≤ p ≤ ∞` spectral inclusion for `laplacianCLM`:
`spectrum ℂ (laplacianCLM h p) ⊆ {γ : ℂ | γ ^ 2 ∈ Σ_p} ∪ {0}`. -/
theorem spectrum_laplacianCLM_subset (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianCLM h p) ⊆ {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} ∪ {0} := by
  intro γ hγ
  by_cases hγ0 : γ = 0
  · exact Or.inr hγ0
  · rw [mem_spectrum_laplacianCLM_iff_sq] at hγ
    have hsq0 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
    rcases hγ with hplus | hminus
    · exact Or.inl
        ((spectrum_laplacianSqPlusCLM_subset h hqPlus hqMinus p hplus).resolve_right hsq0)
    · exact Or.inl
        ((spectrum_laplacianSqMinusCLM_subset h hqPlus hqMinus p hminus).resolve_right hsq0)

end ResolventSeries

end Papers.arxiv_2208_00910
