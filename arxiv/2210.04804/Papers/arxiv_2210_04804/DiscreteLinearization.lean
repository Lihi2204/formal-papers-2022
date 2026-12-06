module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04804.NormEquivalence
public import Papers.arxiv_2210_04804.NonlinearCocycle
public import Papers.arxiv_2210_04804.ExponentialLinearization

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Discrete Smooth and Differentiable/Hölder Linearization under Polynomial Dichotomy

Theorem 3 (`\label{theo: main linearization discrete}`, `main.tex:707-735, 855-948`), Theorem 4
(`\label{theo: diff+holder linearization}`, `main.tex:977-1074`), and their infinite-dimensional
real Hilbert space extensions (Section 3.3, `main.tex:1078-1091`)
of Backes, Dragičević, and Zhang (`arXiv:2210.04804v1`), together with the norm-sequence forms
`exists_poly_c1_linearization_of_normSeq` and `exists_poly_holder_diff_linearization_of_normSeq`.
In Theorem 4, `hα₁_le_one : α₁ ≤ 1` repairs `\eqref{alpha1}` (cf.
`PaperLib.Dynamics.not_exists_injective_closedBall_holder_of_one_lt`; see
`README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2210_04804
open Asymptotics Dynamics Filter Function Set
open scoped Topology

/-! ### 1. Dyadic reduction, conjugacy interpolation, and block norm helpers -/

section DyadicInterpolationHelpers

private lemma band_pos_and_le {r k : ℕ} {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) :
    ∀ i : Fin r, 0 < a_sp i ∧ a_sp i ≤ b_sp i := by
  obtain ⟨_, hk_lt, ha0, hle, hsep, _, _⟩ := isSpectralBandFamily_iff.mp hband
  refine fun i ↦ ⟨?_, hle i⟩
  rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi_pos
  · rwa [show i = ⟨0, by omega⟩ from Fin.ext hi0.symm]
  · exact (ha0.trans_le (hle ⟨0, by omega⟩)).trans
      (hsep ⟨0, by omega⟩ i (show (⟨0, by omega⟩ : Fin r) < i from hi_pos))
private lemma sq_le_rpow_mul_rpow {s δ ϱ : ℝ} (hs : 0 ≤ s) (hle : s ≤ δ)
    (hϱ_pos : 0 < ϱ) (hϱ_lt : ϱ < 1) : s ^ 2 ≤ δ ^ (1 - ϱ) * s ^ (1 + ϱ) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Real.zero_rpow (by linarith : 1 + ϱ ≠ 0)]
  · rw [show s ^ 2 = s ^ ((1 - ϱ) + (1 + ϱ)) by
        rw [show (1 - ϱ) + (1 + ϱ) = (2 : ℝ) by ring, Real.rpow_two], Real.rpow_add hs_pos]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs hle (by linarith)) (by positivity)
private lemma coe_le_two_mul_dyadicPNat (k : ℕ+) :
    (k : ℕ) ≤ 2 * (dyadicPNat (dyadicIndex k) : ℕ) := by
  have hk := lt_dyadicPNat_dyadicIndex_succ k
  rw [pow_succ'] at hk; rw [coe_dyadicPNat]; exact hk.le
private lemma div_dyadicPNat_le_two (k : ℕ+) :
    (k : ℝ) / (dyadicPNat (dyadicIndex k) : ℝ) ≤ 2 :=
  (div_le_iff₀ (Nat.cast_pos.mpr (dyadicPNat (dyadicIndex k)).pos)).mpr
    (by exact_mod_cast coe_le_two_mul_dyadicPNat k)
private lemma dyadic_ratio_rpow_le (k : ℕ+) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ((k : ℝ) / (dyadicPNat (dyadicIndex k) : ℝ)) ^ p ≤ (2 : ℝ) ^ q :=
  (Real.rpow_le_rpow (by positivity) (div_dyadicPNat_le_two k) hp).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpq)
private lemma c_mul_C_mul_K_le_one {c C K' a : ℝ} (hc : 0 < c) (hC : 0 < C) (hK' : 0 < K')
    (ha : 0 < a) (hc_small : c * C * K' * (2 : ℝ) ^ a ≤ 1 / 2) : c * C * K' ≤ 1 := by
  have h2a : (1 : ℝ) ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha.le
  linarith [mul_le_mul_of_nonneg_left h2a (by positivity : 0 ≤ c * C * K')]
private lemma exists_small_c_threshold {C K' a η₀ η_coeff : ℝ} (hC : 0 < C) (hK' : 0 < K')
    (hη₀ : 0 < η₀) (hη_coeff : 0 < η_coeff) :
    ∃ c₀ > 0, ∀ {c : ℝ}, c ≤ c₀ →
      c ≤ 1 ∧ c * C * K' * (2 : ℝ) ^ a ≤ 1 / 2 ∧ η_coeff * c ≤ η₀ := by
  refine ⟨min 1 (min (1 / (2 * (C * K' * (2 : ℝ) ^ a))) (η₀ / η_coeff)),
    lt_min zero_lt_one (lt_min (by positivity) (div_pos hη₀ hη_coeff)), fun {c} hc_le ↦
      ⟨hc_le.trans (min_le_left _ _), ?_, ?_⟩⟩
  · have hpos : 0 < C * K' * (2 : ℝ) ^ a := by positivity
    have hmul := mul_le_mul_of_nonneg_right
      (hc_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hpos.le
    rwa [show 1 / (2 * (C * K' * (2 : ℝ) ^ a)) * (C * K' * (2 : ℝ) ^ a) = 1 / 2 by
      field_simp [hpos.ne'], ← mul_assoc, ← mul_assoc] at hmul
  · exact (mul_le_mul_of_nonneg_left
      (hc_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hη_coeff.le).trans_eq
      (mul_div_cancel₀ _ hη_coeff.ne')

section NormedHelpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma isEquivToNorm_dyadicNormSeq {S : ℕ+ → ModuleNorm ℝ X} {C ε : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖) (n : ℕ) :
    (dyadicNormSeq S n).IsEquivToNorm :=
  ModuleNorm.isEquivToNorm_iff.mpr ⟨1, zero_lt_one, C * (dyadicPNat n : ℝ) ^ (2 * ε),
    mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (dyadicPNat n).pos) _),
    fun x ↦ ⟨by simpa [dyadicNormSeq_apply] using (hS (dyadicPNat n) x).1,
      by simpa [dyadicNormSeq_apply] using (hS (dyadicPNat n) x).2⟩⟩
private lemma normSeq_le_of_norm_le_div {S : ℕ+ → ModuleNorm ℝ X} {C ε r : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    {k : ℕ+} {x : X} (hx : ‖x‖ ≤ r / (k : ℝ) ^ (2 * ε)) : S k x ≤ C * r := by
  have hrpow : 0 < (k : ℝ) ^ (2 * ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.pos) _
  exact ((hS k x).2.trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans_eq
    (by field_simp [hrpow.ne'])
private lemma cocycle_dyadic_forward_le {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {K' a : ℝ} (hbg : HasPNatPolyGrowthWith S A K' a) (k : ℕ+) (z : X) :
    S k (pnatCocycle A k (dyadicPNat (dyadicIndex k)) z) ≤
      K' * (2 : ℝ) ^ a * S (dyadicPNat (dyadicIndex k)) z := by
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  exact ((hgrowth k _ (dyadicPNat_dyadicIndex_le k)).1 z).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyadic_ratio_rpow_le k ha.le le_rfl) hK'.le)
      ((S _).apply_nonneg z))
private lemma cocycle_dyadic_backward_le {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {K' a : ℝ} (hbg : HasPNatPolyGrowthWith S A K' a) (k : ℕ+) (z : X) :
    S (dyadicPNat (dyadicIndex k)) (pnatCocycle A (dyadicPNat (dyadicIndex k)) k z) ≤
      K' * (2 : ℝ) ^ a * S k z := by
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  exact ((hgrowth k _ (dyadicPNat_dyadicIndex_le k)).2 z).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyadic_ratio_rpow_le k ha.le le_rfl) hK'.le)
      ((S k).apply_nonneg z))
omit [NormedSpace ℝ X] in
private lemma isLittleO_of_unif_scaled_tan {ψ : ℕ+ → (X ≃ₜ X)} {ε ϱ : ℝ}
    (hunif : ∀ c_o > 0, ∃ δ_o > 0, ∀ (n : ℕ+) (x : X), ‖x‖ ≤ δ_o / (n : ℝ) ^ (2 * ε) →
      ‖ψ n x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
      ‖(ψ n).symm x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ)) (n : ℕ+) :
    ((fun x : X ↦ ψ n x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ))) ∧
      ((fun x : X ↦ (ψ n).symm x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ))) := by
  have hn_rpow : 0 < (n : ℝ) ^ (2 * ε * (1 + ϱ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) _
  have hn_eps : 0 < (n : ℝ) ^ (2 * ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) _
  refine ⟨IsLittleO.of_bound fun c' hc' ↦ ?_, IsLittleO.of_bound fun c' hc' ↦ ?_⟩ <;>
    obtain ⟨δ_o, hδ_o, hbd⟩ := hunif (c' / (n : ℝ) ^ (2 * ε * (1 + ϱ))) (div_pos hc' hn_rpow) <;>
    (filter_upwards [Metric.ball_mem_nhds (0 : X) (div_pos hδ_o hn_eps)] with x hx;
     have hx_le : ‖x‖ ≤ δ_o / (n : ℝ) ^ (2 * ε) := (by simpa [dist_zero_right] using hx :
       ‖x‖ < _).le)
  · exact (hbd n x hx_le).1.trans_eq (by
      rw [div_mul_cancel₀ _ hn_rpow.ne', Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)])
  · exact (hbd n x hx_le).2.trans_eq (by
      rw [div_mul_cancel₀ _ hn_rpow.ne', Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)])
end NormedHelpers

section CompleteHelpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)} {g : ℕ+ → X → X} {C ε K' a c L : ℝ}
  (hC : 0 < C) (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
  (hbg : HasPNatPolyGrowthWith S A K' a) (hg : IsPolyC11Perturbation ε c L g)
  (hc_small : c * C * K' * (2 : ℝ) ^ a ≤ 1 / 2)
private lemma isNatC11Perturbation_dyadic (hc_one : c ≤ 1) :
    IsNatC11Perturbation (dyadicNormSeq S)
      (K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K' + 1) * c)
      (K' ^ 3 * L * C * (2 : ℝ) ^ (2 * a + 3 * C * K' + 1))
      (dyadicNonlinearPerturbation hC hS hbg hg hc_small) := by
  obtain ⟨hK', _, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  obtain ⟨hc_pos, hL_pos, _, _, _, _⟩ := isPolyC11Perturbation_iff.mp hg
  exact isNatC11Perturbation_iff.mpr
    ⟨by positivity, by positivity, contDiff_dyadicNonlinearPerturbation hC hS hbg hg hc_small,
      dyadicNonlinearPerturbation_zero_and_fderiv_zero hC hS hbg hg hc_small,
      fderiv_dyadicNonlinearPerturbation_apply_le hC hS hbg hg hc_small hc_one,
      fderiv_dyadicNonlinearPerturbation_sub_apply_le hC hS hbg hg hc_small hc_one⟩
private lemma nonlinear_dyadic_forward_fderiv_le (k : ℕ+) (x v : X) :
    S k (fderiv ℝ
        (polyNonlinearCocycle hC hS hbg hg hc_small k (dyadicPNat (dyadicIndex k))) x v) ≤
      K' * (2 : ℝ) ^ (a + 1) * S (dyadicPNat (dyadicIndex k)) v := by
  obtain ⟨hK', ha, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos := (isPolyC11Perturbation_iff.mp hg).1
  have hc1 := c_mul_C_mul_K_le_one hc_pos hC hK' ha hc_small
  exact (fderiv_polyNonlinearCocycle_apply_le hC hS hbg hg hc_small
    (dyadicPNat_dyadicIndex_le k) x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyadic_ratio_rpow_le k (by positivity) (by linarith)) hK'.le)
      ((S _).apply_nonneg v))
private lemma nonlinear_dyadic_backward_fderiv_le (k : ℕ+) (x v : X) :
    S (dyadicPNat (dyadicIndex k)) (fderiv ℝ
        (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k) x v) ≤
      K' * (2 : ℝ) ^ (a + 1) * S k v := by
  obtain ⟨hK', ha, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos := (isPolyC11Perturbation_iff.mp hg).1
  exact (fderiv_polyNonlinearCocycle_backward_apply_le hC hS hbg hg hc_small
    (dyadicPNat_dyadicIndex_le k) x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyadic_ratio_rpow_le k (by positivity) (by linarith)) hK'.le)
      ((S k).apply_nonneg v))
private lemma nonlinear_dyadic_forward_sub_le (k : ℕ+) (x y : X) :
    S k (polyNonlinearCocycle hC hS hbg hg hc_small k (dyadicPNat (dyadicIndex k)) x -
        polyNonlinearCocycle hC hS hbg hg hc_small k (dyadicPNat (dyadicIndex k)) y) ≤
      K' * (2 : ℝ) ^ (a + 1) * S (dyadicPNat (dyadicIndex k)) (x - y) := by
  obtain ⟨hK', ha, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos := (isPolyC11Perturbation_iff.mp hg).1
  have hc1 := c_mul_C_mul_K_le_one hc_pos hC hK' ha hc_small
  exact (polyNonlinearCocycle_sub_le hC hS hbg hg hc_small
    (dyadicPNat_dyadicIndex_le k) x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyadic_ratio_rpow_le k (by positivity) (by linarith)) hK'.le)
      ((S _).apply_nonneg _))
private lemma nonlinear_dyadic_backward_sub_le (k : ℕ+) (x y : X) :
    S (dyadicPNat (dyadicIndex k))
        (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k x -
          polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k y) ≤
      K' * (2 : ℝ) ^ (a + 1) * S k (x - y) := by
  obtain ⟨hK', ha, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos := (isPolyC11Perturbation_iff.mp hg).1
  exact (polyNonlinearCocycle_backward_sub_le hC hS hbg hg hc_small
    (dyadicPNat_dyadicIndex_le k) x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyadic_ratio_rpow_le k (by positivity) (by linarith)) hK'.le)
      ((S k).apply_nonneg _))
private lemma nonlinear_dyadic_backward_apply_le (k : ℕ+) (x : X) :
    S (dyadicPNat (dyadicIndex k))
        (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k x) ≤
      K' * (2 : ℝ) ^ (a + 1) * S k x := by
  simpa using nonlinear_dyadic_backward_sub_le hC hS hbg hg hc_small k x 0
private noncomputable def polyConjugacyHomeo (h : ℕ → (X ≃ₜ X)) (k : ℕ+) : X ≃ₜ X :=
  ((polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k).toHomeomorph).trans
    ((h (dyadicIndex k)).trans (pnatCocycle A k (dyadicPNat (dyadicIndex k))).toHomeomorph)
private noncomputable def polyConjugacyDiffeo (h : ℕ → ContDiffDiffeomorph ℝ 1 X X) (k : ℕ+) :
    ContDiffDiffeomorph ℝ 1 X X :=
  (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k).trans
    ((h (dyadicIndex k)).trans
      (ContDiffDiffeomorph.ofContinuousLinearEquiv 1
        (pnatCocycle A k (dyadicPNat (dyadicIndex k)))))
private lemma polyConjugacyHomeo_apply (h : ℕ → (X ≃ₜ X)) (k : ℕ+) (x : X) :
    polyConjugacyHomeo hC hS hbg hg hc_small h k x =
      pnatCocycle A k (dyadicPNat (dyadicIndex k)) (h (dyadicIndex k)
        (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k x)) := rfl
private lemma polyConjugacyHomeo_symm_apply (h : ℕ → (X ≃ₜ X)) (k : ℕ+) (x : X) :
    (polyConjugacyHomeo hC hS hbg hg hc_small h k).symm x =
      polyNonlinearCocycle hC hS hbg hg hc_small k (dyadicPNat (dyadicIndex k))
        ((h (dyadicIndex k)).symm (pnatCocycle A (dyadicPNat (dyadicIndex k)) k x)) := by
  change ((polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (dyadicIndex k)) k).symm
    ((h (dyadicIndex k)).symm ((pnatCocycle A k (dyadicPNat (dyadicIndex k))).symm x))) = _
  rw [polyNonlinearCocycle_symm, pnatCocycle_symm]
private lemma polyConjugacyHomeo_conj_and_zero (h : ℕ → (X ≃ₜ X))
    (h0 : ∀ n : ℕ, h n 0 = 0 ∧ (h n).symm 0 = 0)
    (hconj : ∀ (n : ℕ) (v : X),
      h (n + 1) (dyadicBlockOp A n v + dyadicNonlinearPerturbation hC hS hbg hg hc_small n v) =
        dyadicBlockOp A n (h n v)) :
    (∀ (k : ℕ+) (x : X),
      polyConjugacyHomeo hC hS hbg hg hc_small h (k + 1) (A k x + g k x) =
        A k (polyConjugacyHomeo hC hS hbg hg hc_small h k x)) ∧
      (∀ k : ℕ+, polyConjugacyHomeo hC hS hbg hg hc_small h k 0 = 0 ∧
        (polyConjugacyHomeo hC hS hbg hg hc_small h k).symm 0 = 0) := by
  have hh_eq (n : ℕ) (v : X) :
      h (n + 1)
        (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (n + 1)) (dyadicPNat n) v) =
        pnatCocycle A (dyadicPNat (n + 1)) (dyadicPNat n) (h n v) := by
    simpa only [dyadicNonlinearPerturbation_apply, add_sub_cancel, dyadicBlockOp_apply] using
      hconj n v
  refine ⟨fun k x ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · let n := dyadicIndex k; let d := dyadicPNat n
    have hstep_x : A k x + g k x = polyNonlinearCocycle hC hS hbg hg hc_small (k + 1) k x := by
      rw [polyNonlinearCocycle_add_one_self, polyStepDiffeo_apply]
    have hcoe_succ : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := rfl
    rcases Nat.lt_or_eq_of_le (Nat.add_one_le_of_lt (lt_dyadicPNat_dyadicIndex_succ k)) with
      hlt | heq
    · have hidx : dyadicIndex (k + 1) = n := dyadicIndex_eq_iff.mpr
        ⟨(two_pow_dyadicIndex_le k).trans (Nat.le_succ (k : ℕ)), hcoe_succ ▸ hlt⟩
      rw [polyConjugacyHomeo_apply, polyConjugacyHomeo_apply, hidx, hstep_x,
        polyNonlinearCocycle_comp_apply, pnatCocycle_add_one_left]
    · have hk1 : k + 1 = dyadicPNat (n + 1) :=
        Subtype.ext (hcoe_succ.trans (heq.trans (coe_dyadicPNat (n + 1)).symm))
      have hidx : dyadicIndex (k + 1) = n + 1 := by rw [hk1, dyadicIndex_dyadicPNat]
      rw [polyConjugacyHomeo_apply, polyConjugacyHomeo_apply, hidx, ← hk1, pnatCocycle_self,
        ContinuousLinearEquiv.refl_apply, hstep_x, polyNonlinearCocycle_self,
        ContDiffDiffeomorph.refl_apply, hk1,
        ← polyNonlinearCocycle_comp_apply hC hS hbg hg hc_small (dyadicPNat (n + 1)) d k x,
        hh_eq n _, ← hk1, pnatCocycle_add_one_left]
  · rw [polyConjugacyHomeo_apply, polyNonlinearCocycle_zero, (h0 _).1, map_zero]
  · rw [polyConjugacyHomeo_symm_apply, map_zero, (h0 _).2, polyNonlinearCocycle_zero]

private lemma polyConjugacyHomeo_holder_le (h : ℕ → (X ≃ₜ X)) {L_hol ρ α₁ : ℝ}
    (hL_hol : 0 < L_hol) (hρ : 0 < ρ) (hα₁_pos : 0 < α₁)
    (hhol : ∀ (n : ℕ) (x y : X), dyadicNormSeq S n x ≤ ρ → dyadicNormSeq S n y ≤ ρ →
      dyadicNormSeq S n (h n x - h n y) ≤ L_hol * (dyadicNormSeq S n (x - y)) ^ α₁ ∧
      dyadicNormSeq S n ((h n).symm x - (h n).symm y) ≤
        L_hol * (dyadicNormSeq S n (x - y)) ^ α₁) :
    ∃ (L' ρ' : ℝ), 0 < L' ∧ 0 < ρ' ∧ ∀ (m : ℕ+) (x y : X),
      ‖x‖ ≤ ρ' / (m : ℝ) ^ (2 * ε) → ‖y‖ ≤ ρ' / (m : ℝ) ^ (2 * ε) →
      ‖polyConjugacyHomeo hC hS hbg hg hc_small h m x -
          polyConjugacyHomeo hC hS hbg hg hc_small h m y‖ ≤
        L' * (m : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ ∧
      ‖(polyConjugacyHomeo hC hS hbg hg hc_small h m).symm x -
          (polyConjugacyHomeo hC hS hbg hg hc_small h m).symm y‖ ≤
        L' * (m : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ := by
  obtain ⟨hK', _, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  obtain ⟨B, hB_pos, hKa1_le_B, hKa_le_B⟩ :
      ∃ B : ℝ, 0 < B ∧ K' * (2 : ℝ) ^ (a + 1) ≤ B ∧ K' * (2 : ℝ) ^ a ≤ B :=
    ⟨max 1 (K' * (2 : ℝ) ^ (a + 1)), lt_max_of_lt_left zero_lt_one, le_max_right _ _,
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        hK'.le).trans (le_max_right _ _)⟩
  refine ⟨B * L_hol * (B * C) ^ α₁, ρ / (B * C), by positivity, by positivity,
    fun m x y hx hy ↦ ?_⟩
  have hSm_ρ {z : X} (hz : ‖z‖ ≤ (ρ / (B * C)) / (m : ℝ) ^ (2 * ε)) : B * S m z ≤ ρ :=
    (mul_le_mul_of_nonneg_left (normSeq_le_of_norm_le_div hC hS hz) hB_pos.le).trans_eq
      (by field_simp [hB_pos.ne', hC.ne'])
  let n := dyadicIndex m; let d := dyadicPNat n
  have h𝒢_ρ {z : X} (hz : B * S m z ≤ ρ) :
      dyadicNormSeq S n (polyNonlinearCocycle hC hS hbg hg hc_small d m z) ≤ ρ := by
    rw [dyadicNormSeq_apply]
    exact (nonlinear_dyadic_backward_apply_le hC hS hbg hg hc_small m z).trans
      ((mul_le_mul_of_nonneg_right hKa1_le_B ((S m).apply_nonneg z)).trans hz)
  have hA_ρ {z : X} (hz : B * S m z ≤ ρ) : dyadicNormSeq S n (pnatCocycle A d m z) ≤ ρ := by
    rw [dyadicNormSeq_apply]
    exact (cocycle_dyadic_backward_le hbg m z).trans
      ((mul_le_mul_of_nonneg_right hKa_le_B ((S m).apply_nonneg z)).trans hz)
  have hrpow_xy :
      (B * S m (x - y)) ^ α₁ ≤ (B * C) ^ α₁ * (m : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ := by
    refine (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (hS m (x - y)).2 hB_pos.le) hα₁_pos.le).trans_eq ?_
    rw [show B * (C * (m : ℝ) ^ (2 * ε) * ‖x - y‖) = (B * C) * (m : ℝ) ^ (2 * ε) * ‖x - y‖ by ring,
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg m) _),
      ← Real.rpow_mul (Nat.cast_nonneg m)]
  refine ⟨?_, ?_⟩
  · have hh_hol : S d (h n (polyNonlinearCocycle hC hS hbg hg hc_small d m x) -
        h n (polyNonlinearCocycle hC hS hbg hg hc_small d m y)) ≤
        L_hol * (S d (polyNonlinearCocycle hC hS hbg hg hc_small d m x -
          polyNonlinearCocycle hC hS hbg hg hc_small d m y)) ^ α₁ := by
      simpa [dyadicNormSeq_apply, d] using (hhol n _ _ (h𝒢_ρ (hSm_ρ hx)) (h𝒢_ρ (hSm_ρ hy))).1
    have h𝒢_sub : S d (polyNonlinearCocycle hC hS hbg hg hc_small d m x -
        polyNonlinearCocycle hC hS hbg hg hc_small d m y) ≤ B * S m (x - y) :=
      (nonlinear_dyadic_backward_sub_le hC hS hbg hg hc_small m x y).trans
        (mul_le_mul_of_nonneg_right hKa1_le_B ((S m).apply_nonneg _))
    calc ‖polyConjugacyHomeo hC hS hbg hg hc_small h m x -
            polyConjugacyHomeo hC hS hbg hg hc_small h m y‖
        ≤ S m (pnatCocycle A m d (h n (polyNonlinearCocycle hC hS hbg hg hc_small d m x) -
            h n (polyNonlinearCocycle hC hS hbg hg hc_small d m y))) := by
          rw [polyConjugacyHomeo_apply, polyConjugacyHomeo_apply, ← map_sub]; exact (hS m _).1
      _ ≤ B * (L_hol * (B * S m (x - y)) ^ α₁) :=
          ((cocycle_dyadic_forward_le hbg m _).trans
            (mul_le_mul_of_nonneg_right hKa_le_B ((S d).apply_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hh_hol.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow ((S d).apply_nonneg _) h𝒢_sub hα₁_pos.le) hL_hol.le)) hB_pos.le)
      _ ≤ B * L_hol * (B * C) ^ α₁ * (m : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_xy hL_hol.le)
            hB_pos.le).trans_eq (by ring)
  · have hh_hol : S d ((h n).symm (pnatCocycle A d m x) - (h n).symm (pnatCocycle A d m y)) ≤
        L_hol * (S d (pnatCocycle A d m (x - y))) ^ α₁ := by
      simpa [dyadicNormSeq_apply, d, map_sub] using
        (hhol n _ _ (hA_ρ (hSm_ρ hx)) (hA_ρ (hSm_ρ hy))).2
    have hA_sub : S d (pnatCocycle A d m (x - y)) ≤ B * S m (x - y) :=
      (cocycle_dyadic_backward_le hbg m (x - y)).trans
        (mul_le_mul_of_nonneg_right hKa_le_B ((S m).apply_nonneg _))
    calc ‖(polyConjugacyHomeo hC hS hbg hg hc_small h m).symm x -
            (polyConjugacyHomeo hC hS hbg hg hc_small h m).symm y‖
        ≤ S m (polyNonlinearCocycle hC hS hbg hg hc_small m d
            ((h n).symm (pnatCocycle A d m x)) -
          polyNonlinearCocycle hC hS hbg hg hc_small m d
            ((h n).symm (pnatCocycle A d m y))) := by
          rw [polyConjugacyHomeo_symm_apply, polyConjugacyHomeo_symm_apply]; exact (hS m _).1
      _ ≤ B * S d ((h n).symm (pnatCocycle A d m x) - (h n).symm (pnatCocycle A d m y)) :=
          (nonlinear_dyadic_forward_sub_le hC hS hbg hg hc_small m _ _).trans
            (mul_le_mul_of_nonneg_right hKa1_le_B ((S d).apply_nonneg _))
      _ ≤ B * (L_hol * (B * S m (x - y)) ^ α₁) :=
          mul_le_mul_of_nonneg_left (hh_hol.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ((S d).apply_nonneg _) hA_sub hα₁_pos.le) hL_hol.le)) hB_pos.le
      _ ≤ B * L_hol * (B * C) ^ α₁ * (m : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_xy hL_hol.le)
            hB_pos.le).trans_eq (by ring)

private lemma polyConjugacyHomeo_unif_tan (h : ℕ → (X ≃ₜ X)) {ϱ δ₀ : ℝ} {ω : ℝ → ℝ}
    (hϱ_pos : 0 < ϱ) (hϱ_lt : ϱ < 1) (hδ₀ : 0 < δ₀) (hω_nn : ∀ s : ℝ, 0 ≤ ω s)
    (hω_o : ω =o[𝓝 0] (fun s : ℝ ↦ |s| ^ (1 + ϱ)))
    (hmod : ∀ (n : ℕ) (v : X), dyadicNormSeq S n v ≤ δ₀ →
      dyadicNormSeq S n (h n v - v) ≤ ω (dyadicNormSeq S n v) ∧
      dyadicNormSeq S n ((h n).symm v - v) ≤ ω (dyadicNormSeq S n v))
    {c_o : ℝ} (hc_o : 0 < c_o) :
    ∃ δ_o > 0, ∀ (m : ℕ+) (x : X), ‖x‖ ≤ δ_o / (m : ℝ) ^ (2 * ε) →
      ‖polyConjugacyHomeo hC hS hbg hg hc_small h m x - x‖ ≤
        c_o * (m : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
      ‖(polyConjugacyHomeo hC hS hbg hg hc_small h m).symm x - x‖ ≤
        c_o * (m : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) := by
  obtain ⟨hK', _, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hL_pos : 0 < L := (isPolyC11Perturbation_iff.mp hg).2.1
  obtain ⟨B, hB_one, hB_pos, hKa1_le_B, hKa_le_B⟩ :
      ∃ B : ℝ, 1 ≤ B ∧ 0 < B ∧ K' * (2 : ℝ) ^ (a + 1) ≤ B ∧ K' * (2 : ℝ) ^ a ≤ B :=
    ⟨max 1 (K' * (2 : ℝ) ^ (a + 1)), le_max_left _ _, lt_max_of_lt_left zero_lt_one,
      le_max_right _ _, (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hK'.le).trans
        (le_max_right _ _)⟩
  obtain ⟨C_rem, hC_rem, hC_rem_eq⟩ :
      ∃ C_rem : ℝ, 0 < C_rem ∧ C_rem = K' ^ 3 * L * C * (2 : ℝ) ^ (3 * a + 2) :=
    ⟨K' ^ 3 * L * C * (2 : ℝ) ^ (3 * a + 2), by positivity, rfl⟩
  obtain ⟨c_t, hc_t, hc_t_mul⟩ : ∃ c_t : ℝ, 0 < c_t ∧ c_t * C ^ (1 + ϱ) = c_o :=
    ⟨c_o / C ^ (1 + ϱ), div_pos hc_o (Real.rpow_pos_of_pos hC _),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hC _).ne'⟩
  obtain ⟨ε_ω, hε_ω_pos, hε_ω_one, hε_ω_ct⟩ :
      ∃ ε_ω : ℝ, 0 < ε_ω ∧ ε_ω ≤ 1 ∧ B * B ^ (1 + ϱ) * ε_ω ≤ c_t / 2 := by
    have hpos : 0 < B * B ^ (1 + ϱ) := by positivity
    exact ⟨min 1 (c_t / (2 * (B * B ^ (1 + ϱ)))), lt_min zero_lt_one (by positivity),
      min_le_left _ _, (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le).trans_eq
        (by field_simp [hpos.ne'])⟩
  obtain ⟨δ_ω, hδ_ω_pos, hδ_ω⟩ := Metric.eventually_nhds_iff.mp (hω_o.bound hε_ω_pos)
  obtain ⟨δ_quad, hδ_quad_pos, hδ_quad_pow⟩ :
      ∃ δ_quad : ℝ, 0 < δ_quad ∧ 4 * B ^ 2 * C_rem * δ_quad ^ (1 - ϱ) = c_t / 2 := by
    refine ⟨((c_t / 2) / (4 * B ^ 2 * C_rem)) ^ ((1 - ϱ)⁻¹),
      Real.rpow_pos_of_pos (by positivity) _, ?_⟩
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one]
    field_simp [(by positivity : 4 * B ^ 2 * C_rem ≠ 0)]
  obtain ⟨δ_S, hδ_S_pos, hδ_S_1, hδ_S_2, hδ_S_3⟩ :
      ∃ δ_S : ℝ, 0 < δ_S ∧ B * δ_S ≤ min 1 δ₀ ∧ B * δ_S < δ_ω ∧ δ_S ≤ δ_quad := by
    let s₀ : ℝ := min (min 1 δ₀ / B) (min (δ_ω / (2 * B)) δ_quad)
    refine ⟨s₀, lt_min (div_pos (lt_min zero_lt_one hδ₀) hB_pos)
        (lt_min (div_pos hδ_ω_pos (by positivity)) hδ_quad_pos),
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hB_pos.le).trans_eq
        (mul_div_cancel₀ _ hB_pos.ne'), ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    have h1 : B * s₀ ≤ δ_ω / 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hB_pos.le).trans_eq
        (by field_simp [hB_pos.ne'])
    linarith
  refine ⟨δ_S / C, div_pos hδ_S_pos hC, fun m x hx ↦ ?_⟩
  have hSm_le : S m x ≤ δ_S :=
    (normSeq_le_of_norm_le_div hC hS hx).trans_eq (mul_div_cancel₀ _ hC.ne')
  have hBSm_min : B * S m x ≤ min 1 δ₀ :=
    (mul_le_mul_of_nonneg_left hSm_le hB_pos.le).trans hδ_S_1
  have hBSm_ω : B * S m x < δ_ω := (mul_le_mul_of_nonneg_left hSm_le hB_pos.le).trans_lt hδ_S_2
  have hω_le {s : ℝ} (hs0 : 0 ≤ s) (hsB : s ≤ B * S m x) : ω s ≤ ε_ω * s ^ (1 + ϱ) := by
    have hb := hδ_ω (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hsB.trans_lt hBSm_ω)
    rwa [Real.norm_of_nonneg (hω_nn s), abs_of_nonneg hs0,
      Real.norm_of_nonneg (Real.rpow_nonneg hs0 _)] at hb
  have hquad_rpow : 4 * B ^ 2 * C_rem * (S m x) ^ 2 ≤ (c_t / 2) * (S m x) ^ (1 + ϱ) :=
    (mul_le_mul_of_nonneg_left (sq_le_rpow_mul_rpow ((S m).apply_nonneg x)
      (hSm_le.trans hδ_S_3) hϱ_pos hϱ_lt) (by positivity)).trans_eq
      (by rw [← mul_assoc, hδ_quad_pow])
  have hscale_out {z : X} (hz : S m z ≤ c_t * (S m x) ^ (1 + ϱ)) :
      ‖z‖ ≤ c_o * (m : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) := by
    refine ((hS m z).1.trans (hz.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ((S m).apply_nonneg x) (hS m x).2 (by positivity)) hc_t.le))).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg x),
      Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg m) _),
      show c_t * (C ^ (1 + ϱ) * ((m : ℝ) ^ (2 * ε)) ^ (1 + ϱ) * ‖x‖ ^ (1 + ϱ)) =
        (c_t * C ^ (1 + ϱ)) * ((m : ℝ) ^ (2 * ε)) ^ (1 + ϱ) * ‖x‖ ^ (1 + ϱ) by ring,
      hc_t_mul, ← Real.rpow_mul (Nat.cast_nonneg m)]
  let n := dyadicIndex m; let d := dyadicPNat n
  have hdm : d ≤ m := dyadicPNat_dyadicIndex_le m
  have hm2d : (m : ℕ) ≤ 2 * (d : ℕ) := coe_le_two_mul_dyadicPNat m
  have hlin_step {z : X} (hz : S d z ≤ ε_ω * B ^ (1 + ϱ) * (S m x) ^ (1 + ϱ)) :
      S m (pnatCocycle A m d z) ≤ (c_t / 2) * (S m x) ^ (1 + ϱ) :=
    (((cocycle_dyadic_forward_le hbg m z).trans
      (mul_le_mul_of_nonneg_right hKa_le_B ((S d).apply_nonneg z))).trans
      (mul_le_mul_of_nonneg_left hz hB_pos.le)).trans
      ((by ring : B * (ε_ω * B ^ (1 + ϱ) * (S m x) ^ (1 + ϱ)) =
        (B * B ^ (1 + ϱ) * ε_ω) * (S m x) ^ (1 + ϱ)).trans_le
        (mul_le_mul_of_nonneg_right hε_ω_ct (by positivity)))
  refine ⟨hscale_out ?_, hscale_out ?_⟩
  · set u := polyNonlinearCocycle hC hS hbg hg hc_small d m x
    have hSd_u : S d u ≤ B * S m x :=
      (nonlinear_dyadic_backward_apply_le hC hS hbg hg hc_small m x).trans
        (mul_le_mul_of_nonneg_right hKa1_le_B ((S m).apply_nonneg x))
    have hSd_δ₀ : dyadicNormSeq S n u ≤ δ₀ := by
      rw [dyadicNormSeq_apply]; exact hSd_u.trans (hBSm_min.trans (min_le_right _ _))
    have hmod_u : S d (h n u - u) ≤ ε_ω * B ^ (1 + ϱ) * (S m x) ^ (1 + ϱ) := by
      have h1 : S d (h n u - u) ≤ ω (S d u) := by
        simpa [dyadicNormSeq_apply, d] using (hmod n u hSd_δ₀).1
      exact ((h1.trans (hω_le ((S d).apply_nonneg u) hSd_u)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ((S d).apply_nonneg u) hSd_u (by positivity))
          hε_ω_pos.le)).trans_eq (by rw [Real.mul_rpow hB_pos.le ((S m).apply_nonneg x)]; ring)
    have hrem : S m (pnatCocycle A m d u - x) ≤ (c_t / 2) * (S m x) ^ (1 + ϱ) := by
      have h0 : S m (pnatCocycle A m d u - x) ≤ C_rem * (S m x) ^ 2 := by
        rw [hC_rem_eq]
        exact polyNonlinearCocycle_backward_quad_rem_le hC hS hbg hg hc_small hdm hm2d x
      exact (h0.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hC_rem.le (by nlinarith [hB_one])) (sq_nonneg _))).trans hquad_rpow
    rw [show polyConjugacyHomeo hC hS hbg hg hc_small h m x - x =
        pnatCocycle A m d (h n u - u) + (pnatCocycle A m d u - x) by
      rw [polyConjugacyHomeo_apply, map_sub]; abel]
    exact ((S m).apply_add_le _ _).trans ((add_le_add (hlin_step hmod_u) hrem).trans_eq (by ring))
  · set y := pnatCocycle A d m x; set w := (h n).symm y
    have hSd_y : S d y ≤ B * S m x :=
      (cocycle_dyadic_backward_le hbg m x).trans
        (mul_le_mul_of_nonneg_right hKa_le_B ((S m).apply_nonneg x))
    have hSd_y_δ₀ : dyadicNormSeq S n y ≤ δ₀ := by
      rw [dyadicNormSeq_apply]; exact hSd_y.trans (hBSm_min.trans (min_le_right _ _))
    have hmod_y_raw : S d (w - y) ≤ ε_ω * (S d y) ^ (1 + ϱ) := by
      have h1 : S d (w - y) ≤ ω (S d y) := by
        simpa [dyadicNormSeq_apply, d, w] using (hmod n y hSd_y_δ₀).2
      exact h1.trans (hω_le ((S d).apply_nonneg y) hSd_y)
    have hmod_y : S d (w - y) ≤ ε_ω * B ^ (1 + ϱ) * (S m x) ^ (1 + ϱ) :=
      (hmod_y_raw.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ((S d).apply_nonneg y) hSd_y (by positivity)) hε_ω_pos.le)).trans_eq
        (by rw [Real.mul_rpow hB_pos.le ((S m).apply_nonneg x)]; ring)
    have hSd_w : S d w ≤ 2 * B * S m x := by
      have hrpow_le_self : (S d y) ^ (1 + ϱ) ≤ S d y := by
        rcases eq_or_lt_of_le ((S d).apply_nonneg y) with hy0 | hy_pos
        · rw [← hy0, Real.zero_rpow (by linarith)]
        · exact (Real.rpow_le_rpow_of_exponent_ge hy_pos
            (hSd_y.trans (hBSm_min.trans (min_le_left _ _))) (by linarith)).trans_eq
            (Real.rpow_one _)
      have hwy_le : S d (w - y) ≤ S d y :=
        hmod_y_raw.trans ((mul_le_mul hε_ω_one hrpow_le_self (by positivity) zero_le_one).trans_eq
          (one_mul _))
      have htri : S d w ≤ S d (w - y) + S d y := by simpa using (S d).apply_add_le (w - y) y
      linarith
    have hterm1 : S m (polyNonlinearCocycle hC hS hbg hg hc_small m d w - pnatCocycle A m d w) ≤
        (c_t / 2) * (S m x) ^ (1 + ϱ) := by
      have hrem : S m (polyNonlinearCocycle hC hS hbg hg hc_small m d w - pnatCocycle A m d w) ≤
          C_rem * (S d w) ^ 2 := by
        rw [hC_rem_eq]
        exact polyNonlinearCocycle_forward_quad_rem_le hC hS hbg hg hc_small hdm hm2d w
      have hsq : (S d w) ^ 2 ≤ 4 * B ^ 2 * (S m x) ^ 2 :=
        (pow_le_pow_left₀ ((S d).apply_nonneg w) hSd_w 2).trans_eq (by ring)
      exact (hrem.trans ((mul_le_mul_of_nonneg_left hsq hC_rem.le).trans_eq (by ring))).trans
        hquad_rpow
    rw [show (polyConjugacyHomeo hC hS hbg hg hc_small h m).symm x - x =
        (polyNonlinearCocycle hC hS hbg hg hc_small m d w - pnatCocycle A m d w) +
          pnatCocycle A m d (w - y) by
      rw [polyConjugacyHomeo_symm_apply, map_sub, pnatCocycle_comp_apply A m d m x,
        pnatCocycle_self, ContinuousLinearEquiv.refl_apply]
      dsimp only [d, n, y, w]; abel]
    exact ((S m).apply_add_le _ _).trans
      ((add_le_add hterm1 (hlin_step hmod_y)).trans_eq (by ring))
end CompleteHelpers
end DyadicInterpolationHelpers

/-! ### 2. Norm-sequence `C^1` linearization (`exists_poly_c1_linearization_of_normSeq`) -/

section NormSeqC1Linearization

/-- Norm-sequence form of Theorem 3 (`\label{theo: main linearization discrete}`,
`main.tex:707-735, 855-948, 1078-1091`) over a real Hilbert space `X`. -/
theorem exists_poly_c1_linearization_of_normSeq
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S : ℕ+ → ModuleNorm ℝ X) {C ε : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    (A : ℕ+ → (X ≃L[ℝ] X)) (hdich : HasStrongPolyDichotomy S A) {r k : ℕ} {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hgap : HasSpectralBandGap r k a_sp b_sp)
    (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : polyDichotomySpectrum S A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {L : ℝ} (hL : 0 < L) :
    ∃ c₀ > 0, ∀ {c : ℝ} {g : ℕ+ → X → X}, IsPolyC11Perturbation ε c L g → c ≤ c₀ →
      ∃ (ψ : ℕ+ → ContDiffDiffeomorph ℝ 1 X X) (M_tilde ρ_tilde : ℝ), 0 < M_tilde ∧ 0 < ρ_tilde ∧
        (∀ (n : ℕ+) (x : X), ψ (n + 1) (A n x + g n x) = A n (ψ n x)) ∧
        (∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) ∧
        (∀ (n : ℕ+) (x : X), ‖x‖ ≤ ρ_tilde / (n : ℝ) ^ (2 * ε) →
          ‖fderiv ℝ (ψ n) x‖ ≤ M_tilde * (n : ℝ) ^ (2 * ε) ∧
          ‖fderiv ℝ (ψ n).symm x‖ ≤ M_tilde * (n : ℝ) ^ (2 * ε)) := by
  obtain ⟨_, K', a, lam, hdichW⟩ := hasStrongPolyDichotomy_iff.mp hdich
  obtain ⟨hK', hlam, hle_la, _, _, _, hgrowth⟩ := hasStrongPolyDichotomyWith_iff.mp hdichW
  have ha : 0 < a := hlam.trans_le hle_la
  have hbg : HasPNatPolyGrowthWith S A K' a := hasPNatPolyGrowthWith_iff.mpr ⟨hK', ha, hgrowth⟩
  obtain ⟨η₀, hη₀, hlin⟩ := exists_nat_c1_linearization (dyadicNormSeq S)
    (isEquivToNorm_dyadicNormSeq hC hS) (dyadicBlockOp A) hdich.hasNatStrongExpDichotomy_dyadic
    hband hgap hnarrow ((polyDichotomySpectrum_eq_iUnion_iff_dyadic hdich.hasPNatPolyGrowth
      (band_pos_and_le hband)).mp hspec)
    (L := K' ^ 3 * L * C * (2 : ℝ) ^ (2 * a + 3 * C * K' + 1)) (by positivity)
  obtain ⟨c₀, hc₀_pos, hc₀_spec⟩ := exists_small_c_threshold hC hK' (a := a) hη₀
    (η_coeff := K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K' + 1)) (by positivity)
  refine ⟨c₀, hc₀_pos, fun {c g} hg hc_le ↦ ?_⟩
  obtain ⟨hc_one, hc_small, hη_le⟩ := hc₀_spec hc_le
  obtain ⟨h, M, ρ, hM, hρ, h0, hconj, hderiv⟩ :=
    hlin (isNatC11Perturbation_dyadic hC hS hbg hg hc_small hc_one) hη_le
  let ψ := polyConjugacyDiffeo hC hS hbg hg hc_small h
  have hcz := polyConjugacyHomeo_conj_and_zero hC hS hbg hg hc_small
    (fun n ↦ (h n).toHomeomorph) h0 hconj
  let M_tilde : ℝ := C * K' ^ 2 * M * (2 : ℝ) ^ (2 * a + 1)
  let ρ_tilde : ℝ := ρ / (C * K' * (2 : ℝ) ^ (a + 1))
  refine ⟨ψ, M_tilde, ρ_tilde, by positivity, by positivity, hcz.1, hcz.2, fun m x hx ↦ ?_⟩
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  let n := dyadicIndex m; let d := dyadicPNat n
  have hSm_x : S m x ≤ C * ρ_tilde := normSeq_le_of_norm_le_div hC hS hx
  have hCR_eq : K' * (2 : ℝ) ^ (a + 1) * (C * ρ_tilde) = ρ := by
    dsimp [ρ_tilde]; field_simp [(by positivity : C * K' * (2 : ℝ) ^ (a + 1) ≠ 0)]
  have hSd_𝒢 : dyadicNormSeq S n (𝒢 d m x) ≤ ρ := by
    rw [dyadicNormSeq_apply]; exact (nonlinear_dyadic_backward_apply_le hC hS hbg hg hc_small m
      x).trans ((mul_le_mul_of_nonneg_left hSm_x (by positivity)).trans_eq hCR_eq)
  have hSd_A : dyadicNormSeq S n (pnatCocycle A d m x) ≤ ρ := by
    rw [dyadicNormSeq_apply]; exact (cocycle_dyadic_backward_le hbg m x).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        hK'.le) hSm_x ((S m).apply_nonneg x) (by positivity)).trans_eq hCR_eq)
  have h2a1 : (2 : ℝ) ^ a * (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (2 * a + 1) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hm_pos : 0 ≤ M_tilde * (m : ℝ) ^ (2 * ε) :=
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr m.pos) _).le
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hm_pos fun v ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ hm_pos fun v ↦ ?_⟩
  · have hfd_map : HasFDerivAt (ψ m) (((pnatCocycle A m d : X →L[ℝ] X).comp
        (fderiv ℝ (h n) (𝒢 d m x))).comp (fderiv ℝ (𝒢 d m) x)) x :=
      (pnatCocycle A m d : X →L[ℝ] X).hasFDerivAt.comp x
        (((h n).differentiable le_rfl (𝒢 d m x)).hasFDerivAt.comp x
          ((𝒢 d m).differentiable le_rfl x).hasFDerivAt)
    have h2 : S d (fderiv ℝ (h n) (𝒢 d m x) (fderiv ℝ (𝒢 d m) x v)) ≤
        M * S d (fderiv ℝ (𝒢 d m) x v) := by
      simpa [dyadicNormSeq_apply, d] using (hderiv n (𝒢 d m x) (fderiv ℝ (𝒢 d m) x v) hSd_𝒢).1
    calc ‖fderiv ℝ (ψ m) x v‖ ≤ S m (fderiv ℝ (ψ m) x v) := (hS m _).1
      _ ≤ K' * (2 : ℝ) ^ a * (M * (K' * (2 : ℝ) ^ (a + 1) * S m v)) := by
          rw [hfd_map.fderiv]; change S m (pnatCocycle A m d _) ≤ _
          exact (cocycle_dyadic_forward_le hbg m _).trans (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left
              (nonlinear_dyadic_backward_fderiv_le hC hS hbg hg hc_small m x v) hM.le))
            (by positivity))
      _ ≤ M_tilde * (m : ℝ) ^ (2 * ε) * ‖v‖ :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hS m v).2 (by positivity)) hM.le)
            (by positivity)).trans_eq (by dsimp [M_tilde]; rw [← h2a1]; ring)
  · have hfd_map : HasFDerivAt (ψ m).symm
        (((fderiv ℝ (𝒢 m d) ((h n).symm (pnatCocycle A d m x))).comp
          (fderiv ℝ (h n).symm (pnatCocycle A d m x))).comp (pnatCocycle A d m : X →L[ℝ] X)) x := by
      have hfun : ((ψ m).symm : X → X) =
          (𝒢 m d : X → X) ∘ ((h n).symm : X → X) ∘ (pnatCocycle A d m : X → X) := by
        ext y; exact polyConjugacyHomeo_symm_apply hC hS hbg hg hc_small
          (fun j ↦ (h j).toHomeomorph) m y
      rw [hfun]; exact ((𝒢 m d).differentiable le_rfl _).hasFDerivAt.comp x
        (((h n).symm.differentiable le_rfl _).hasFDerivAt.comp x
          (pnatCocycle A d m : X →L[ℝ] X).hasFDerivAt)
    have h2 : S d (fderiv ℝ (h n).symm (pnatCocycle A d m x) (pnatCocycle A d m v)) ≤
        M * S d (pnatCocycle A d m v) := by
      simpa [dyadicNormSeq_apply, d] using
        (hderiv n (pnatCocycle A d m x) (pnatCocycle A d m v) hSd_A).2
    calc ‖fderiv ℝ (ψ m).symm x v‖ ≤ S m (fderiv ℝ (ψ m).symm x v) := (hS m _).1
      _ ≤ K' * (2 : ℝ) ^ (a + 1) * (M * (K' * (2 : ℝ) ^ a * S m v)) := by
          rw [hfd_map.fderiv]; change S m (fderiv ℝ (𝒢 m d) _ _) ≤ _
          exact (nonlinear_dyadic_forward_fderiv_le hC hS hbg hg hc_small m _ _).trans
            (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
              (cocycle_dyadic_backward_le hbg m v) hM.le)) (by positivity))
      _ ≤ M_tilde * (m : ℝ) ^ (2 * ε) * ‖v‖ :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hS m v).2 (by positivity)) hM.le)
            (by positivity)).trans_eq (by dsimp [M_tilde]; rw [← h2a1]; ring)

end NormSeqC1Linearization

/-! ### 3. Norm-sequence differentiable and Hölder linearization -/

section NormSeqHolderLinearization

/-- Norm-sequence form of Theorem 4 (`\label{theo: diff+holder linearization}`,
`main.tex:980-1074, 1078-1091`, with `α₁ ≤ 1`) over a real Hilbert space `X`, establishing both
pointwise tangency at `0` and uniform scaled-ball tangency `\eqref{000}`. -/
theorem exists_poly_holder_diff_linearization_of_normSeq
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S : ℕ+ → ModuleNorm ℝ X) {C ε : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    (A : ℕ+ → (X ≃L[ℝ] X)) (hdich : HasStrongPolyDichotomy S A)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : polyDichotomySpectrum S A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a_sp b_sp) {L : ℝ} (hL : 0 < L) :
    ∃ c₀ > 0, ∀ {c : ℝ} {g : ℕ+ → X → X}, IsPolyC11Perturbation ε c L g → c ≤ c₀ →
      ∃ (ψ : ℕ+ → (X ≃ₜ X)) (L' ϱ ρ' : ℝ), 0 < L' ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ' ∧
        (∀ (n : ℕ+) (x : X), ψ (n + 1) (A n x + g n x) = A n (ψ n x)) ∧
        (∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) ∧
        (∀ n : ℕ+, ((fun x : X ↦ ψ n x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ((fun x : X ↦ (ψ n).symm x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ)))) ∧
        (∀ c_o > 0, ∃ δ_o > 0, ∀ (n : ℕ+) (x : X), ‖x‖ ≤ δ_o / (n : ℝ) ^ (2 * ε) →
          ‖ψ n x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
          ‖(ψ n).symm x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ)) ∧
        (∀ (n : ℕ+) (x y : X), ‖x‖ ≤ ρ' / (n : ℝ) ^ (2 * ε) → ‖y‖ ≤ ρ' / (n : ℝ) ^ (2 * ε) →
          ‖ψ n x - ψ n y‖ ≤ L' * (n : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ ∧
          ‖(ψ n).symm x - (ψ n).symm y‖ ≤ L' * (n : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁) := by
  obtain ⟨_, K', a, lam, hdichW⟩ := hasStrongPolyDichotomy_iff.mp hdich
  obtain ⟨hK', hlam, hle_la, _, _, _, hgrowth⟩ := hasStrongPolyDichotomyWith_iff.mp hdichW
  have ha : 0 < a := hlam.trans_le hle_la
  have hbg : HasPNatPolyGrowthWith S A K' a := hasPNatPolyGrowthWith_iff.mpr ⟨hK', ha, hgrowth⟩
  obtain ⟨η₀, hη₀, hlin⟩ := exists_nat_holder_diff_linearization (dyadicNormSeq S)
    (isEquivToNorm_dyadicNormSeq hC hS) (dyadicBlockOp A) hdich.hasNatStrongExpDichotomy_dyadic
    hk_pos hk_lt hband hnarrow ((polyDichotomySpectrum_eq_iUnion_iff_dyadic hdich.hasPNatPolyGrowth
      (band_pos_and_le hband)).mp hspec) hα₁_pos hα₁_le_one hα₁_lt
    (L := K' ^ 3 * L * C * (2 : ℝ) ^ (2 * a + 3 * C * K' + 1)) (by positivity)
  obtain ⟨c₀, hc₀_pos, hc₀_spec⟩ := exists_small_c_threshold hC hK' (a := a) hη₀
    (η_coeff := K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K' + 1)) (by positivity)
  refine ⟨c₀, hc₀_pos, fun {c g} hg hc_le ↦ ?_⟩
  obtain ⟨hc_one, hc_small, hη_le⟩ := hc₀_spec hc_le
  obtain ⟨h, L_hol, ϱ, ρ, δ₀, ω, hL_hol, hϱ_pos, hϱ_lt, hρ, hδ₀, hω_nn, _, hω_o,
    h0, hconj, _, hmod, hhol⟩ :=
      hlin (isNatC11Perturbation_dyadic hC hS hbg hg hc_small hc_one) hη_le
  have hcz := polyConjugacyHomeo_conj_and_zero hC hS hbg hg hc_small h h0 hconj
  have hunif : ∀ c_o > 0, ∃ δ_o > 0, ∀ (n : ℕ+) (x : X), ‖x‖ ≤ δ_o / (n : ℝ) ^ (2 * ε) →
      ‖polyConjugacyHomeo hC hS hbg hg hc_small h n x - x‖ ≤
        c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
      ‖(polyConjugacyHomeo hC hS hbg hg hc_small h n).symm x - x‖ ≤
        c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) :=
    fun _ hc_o ↦ polyConjugacyHomeo_unif_tan hC hS hbg hg hc_small h hϱ_pos hϱ_lt hδ₀ hω_nn hω_o
      hmod hc_o
  obtain ⟨L', ρ', hL', hρ', hholder⟩ :=
    polyConjugacyHomeo_holder_le hC hS hbg hg hc_small h hL_hol hρ hα₁_pos hhol
  exact ⟨polyConjugacyHomeo hC hS hbg hg hc_small h, L', ϱ, ρ', hL', hϱ_pos, hϱ_lt, hρ',
    hcz.1, hcz.2, isLittleO_of_unif_scaled_tan hunif, hunif, hholder⟩

end NormSeqHolderLinearization

/-! ### 4. Theorems 3 and 4 under nonuniform strong polynomial dichotomy -/

section MainDiscreteTheorems

/-- `C^1` linearization under nonuniform strong polynomial dichotomy on a real Hilbert space
(Theorem 3, `main.tex:707-735, 1078-1091`). -/
theorem exists_poly_c1_linearization
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hdich : HasNonunifStrongPolyDichotomyWith A P K a lam ε) {r k : ℕ} {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hgap : HasSpectralBandGap r k a_sp b_sp)
    (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : polyDichotomySpectrum (polyLyapunovNormSeq hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {L : ℝ} (hL : 0 < L) :
    ∃ c₀ > 0, ∀ {c : ℝ} {g : ℕ+ → X → X}, IsPolyC11Perturbation ε c L g → c ≤ c₀ →
      ∃ (ψ : ℕ+ → ContDiffDiffeomorph ℝ 1 X X) (M_tilde ρ_tilde : ℝ), 0 < M_tilde ∧ 0 < ρ_tilde ∧
        (∀ (n : ℕ+) (x : X), ψ (n + 1) (A n x + g n x) = A n (ψ n x)) ∧
        (∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) ∧
        (∀ (n : ℕ+) (x : X), ‖x‖ ≤ ρ_tilde / (n : ℝ) ^ (2 * ε) →
          ‖fderiv ℝ (ψ n) x‖ ≤ M_tilde * (n : ℝ) ^ (2 * ε) ∧
          ‖fderiv ℝ (ψ n).symm x‖ ≤ M_tilde * (n : ℝ) ^ (2 * ε)) :=
  have hK : 0 < K := (hasNonunifStrongPolyDichotomyWith_iff.mp hdich).1
  let hlyap := polyLyapunovNormSeq_spec hdich
  exists_poly_c1_linearization_of_normSeq (polyLyapunovNormSeq hdich) (C := 2 * (K + K ^ 2))
    (by positivity) hlyap.1 A hlyap.2.2.2 hband hgap hnarrow hspec hL

/-- Euclidean-space (`ℝ^d`) form of Theorem 3 (`\label{theo: main linearization discrete}`,
`main.tex:707-735`). -/
theorem exists_poly_c1_linearization_euclidean {d : ℕ}
    {A : ℕ+ → (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))}
    {P : ℕ+ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} {K a lam ε : ℝ}
    (hdich : HasNonunifStrongPolyDichotomyWith A P K a lam ε) {r k : ℕ} {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hgap : HasSpectralBandGap r k a_sp b_sp)
    (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : polyDichotomySpectrum (polyLyapunovNormSeq hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {L : ℝ} (hL : 0 < L) :
    ∃ c₀ > 0, ∀ {c : ℝ} {g : ℕ+ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsPolyC11Perturbation ε c L g → c ≤ c₀ →
      ∃ (ψ : ℕ+ → ContDiffDiffeomorph ℝ 1 (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (M_tilde ρ_tilde : ℝ), 0 < M_tilde ∧ 0 < ρ_tilde ∧
        (∀ (n : ℕ+) x, ψ (n + 1) (A n x + g n x) = A n (ψ n x)) ∧
        (∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) ∧
        (∀ (n : ℕ+) x, ‖x‖ ≤ ρ_tilde / (n : ℝ) ^ (2 * ε) →
          ‖fderiv ℝ (ψ n) x‖ ≤ M_tilde * (n : ℝ) ^ (2 * ε) ∧
          ‖fderiv ℝ (ψ n).symm x‖ ≤ M_tilde * (n : ℝ) ^ (2 * ε)) :=
  exists_poly_c1_linearization hdich hband hgap hnarrow hspec hL

/-- Differentiable-at-`0` and locally `α₁`-Hölder linearization under nonuniform strong polynomial
dichotomy on a real Hilbert space without spectral gap (Theorem 4, `main.tex:980-995, 1078-1091`,
with `α₁ ≤ 1`). -/
theorem exists_poly_holder_diff_linearization
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hdich : HasNonunifStrongPolyDichotomyWith A P K a lam ε)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : polyDichotomySpectrum (polyLyapunovNormSeq hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a_sp b_sp) {L : ℝ} (hL : 0 < L) :
    ∃ c₀ > 0, ∀ {c : ℝ} {g : ℕ+ → X → X}, IsPolyC11Perturbation ε c L g → c ≤ c₀ →
      ∃ (ψ : ℕ+ → (X ≃ₜ X)) (L' ϱ ρ' : ℝ), 0 < L' ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ' ∧
        (∀ (n : ℕ+) (x : X), ψ (n + 1) (A n x + g n x) = A n (ψ n x)) ∧
        (∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) ∧
        (∀ n : ℕ+, ((fun x : X ↦ ψ n x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ((fun x : X ↦ (ψ n).symm x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ)))) ∧
        (∀ c_o > 0, ∃ δ_o > 0, ∀ (n : ℕ+) (x : X), ‖x‖ ≤ δ_o / (n : ℝ) ^ (2 * ε) →
          ‖ψ n x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
          ‖(ψ n).symm x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ)) ∧
        (∀ (n : ℕ+) (x y : X), ‖x‖ ≤ ρ' / (n : ℝ) ^ (2 * ε) → ‖y‖ ≤ ρ' / (n : ℝ) ^ (2 * ε) →
          ‖ψ n x - ψ n y‖ ≤ L' * (n : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ ∧
          ‖(ψ n).symm x - (ψ n).symm y‖ ≤ L' * (n : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁) :=
  have hK : 0 < K := (hasNonunifStrongPolyDichotomyWith_iff.mp hdich).1
  let hlyap := polyLyapunovNormSeq_spec hdich
  exists_poly_holder_diff_linearization_of_normSeq (polyLyapunovNormSeq hdich)
    (C := 2 * (K + K ^ 2)) (by positivity) hlyap.1 A hlyap.2.2.2 hk_pos hk_lt hband hnarrow hspec
    hα₁_pos hα₁_le_one hα₁_lt hL

/-- Euclidean-space (`ℝ^d`) form of Theorem 4 (`\label{theo: diff+holder linearization}`,
`main.tex:980-995`, with `α₁ ≤ 1`). -/
theorem exists_poly_holder_diff_linearization_euclidean {d : ℕ}
    {A : ℕ+ → (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))}
    {P : ℕ+ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} {K a lam ε : ℝ}
    (hdich : HasNonunifStrongPolyDichotomyWith A P K a lam ε)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : polyDichotomySpectrum (polyLyapunovNormSeq hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a_sp b_sp) {L : ℝ} (hL : 0 < L) :
    ∃ c₀ > 0, ∀ {c : ℝ} {g : ℕ+ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsPolyC11Perturbation ε c L g → c ≤ c₀ →
      ∃ (ψ : ℕ+ → (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))) (L' ϱ ρ' : ℝ),
        0 < L' ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ' ∧
        (∀ (n : ℕ+) x, ψ (n + 1) (A n x + g n x) = A n (ψ n x)) ∧
        (∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) ∧
        (∀ n : ℕ+, ((fun x ↦ ψ n x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ((fun x ↦ (ψ n).symm x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ)))) ∧
        (∀ c_o > 0, ∃ δ_o > 0, ∀ (n : ℕ+) x, ‖x‖ ≤ δ_o / (n : ℝ) ^ (2 * ε) →
          ‖ψ n x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
          ‖(ψ n).symm x - x‖ ≤ c_o * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ)) ∧
        (∀ (n : ℕ+) x y, ‖x‖ ≤ ρ' / (n : ℝ) ^ (2 * ε) → ‖y‖ ≤ ρ' / (n : ℝ) ^ (2 * ε) →
          ‖ψ n x - ψ n y‖ ≤ L' * (n : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁ ∧
          ‖(ψ n).symm x - (ψ n).symm y‖ ≤ L' * (n : ℝ) ^ (2 * ε * α₁) * ‖x - y‖ ^ α₁) :=
  exists_poly_holder_diff_linearization hdich hk_pos hk_lt hband hnarrow hspec
    hα₁_pos hα₁_le_one hα₁_lt hL

end MainDiscreteTheorems
end Papers.arxiv_2210_04804
