module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.Conservation2D2V
public import Papers.arxiv_2201_10397.FluxAndTimeSBP
public import Papers.arxiv_2201_10397.HTFormatDefs
public import Papers.arxiv_2201_10397.HTInner2D2V
public import Papers.arxiv_2201_10397.LocalConservation2D2V
public import Papers.arxiv_2201_10397.VelocitySBP
public import Papers.arxiv_2201_10397.VlasovOp2D2V

import Papers.arxiv_2201_10397.Discrete1D1V
import Papers.arxiv_2201_10397.DiscreteProjection1D1V

/-!
# Concrete `Tensor4D 2 2 7 7` Conservation and Collar Witnesses (2D2V)

Formalizes non-vacuous concrete `Tensor4D 2 2 7 7` witnesses for 2D2V conservative low-rank
Vlasov–Poisson stepping (`tensor4d_2_2_7_7_vp_step_witness`) and stage-wise collar-vanishing
Shu–Osher Runge–Kutta mass conservation (`prop_cons_2d2v_shuOsherTruncStages_collar_witness`) from
Guo--Qiu (`arXiv:2201.10397`, Section 4.2).

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators

/-! ### 1. Concrete Non-Degenerate `Tensor4D 2 2 7 7` Witnesses -/

section Witness2D2V

private def fin7Rev2D : Fin 7 ≃ Fin 7 where
  toFun j := ⟨6 - j.1, by omega⟩
  invFun j := ⟨6 - j.1, by omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

private lemma fin7Rev2D_v_neg (j : Fin 7) :
    (fun k : Fin 7 ↦ (k.1 : ℝ) - 3) (fin7Rev2D j) = -(fun k : Fin 7 ↦ (k.1 : ℝ) - 3) j := by
  fin_cases j <;> simp [fin7Rev2D] <;> norm_num

/-- **Non-vacuous `Tensor4D 2 2 7 7` 2D2V VP step witness**: on `hx₁ = hx₂ = hv = 1`, `w = 1`,
`v j = j - 3`, periodic spatial operators `finPeriodicFluxDiffLM 1 LinearMap.id`, 5th-order linear
upwind velocity operators `upwind5PosOp 1`, `upwind5NegOp 1`, nonzero `(E₁, E₂)`, and
collar-vanishing 4D states, forward Euler + `consTrunc2D2V` satisfies exact local `(ρ, J₁, J₂)`
balance and periodic total mass conservation (`= 5`), and `sspML2` preserves periodic mass `= 5`. -/
theorem tensor4d_2_2_7_7_vp_step_witness (dt tol : ℝ) :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    let w : Fin 7 → ℝ := 1
    let Dx : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := finPeriodicFluxDiffLM 1 LinearMap.id
    let Dv_pos : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5PosOp 1
    let Dv_neg : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5NegOp 1
    let E1 : Fin 2 → Fin 2 → ℝ := fun i1 _ ↦ if i1 = 0 then 1 else -1
    let E2 : Fin 2 → Fin 2 → ℝ := fun _ i2 ↦ if i2 = 0 then 2 else -2
    let δ3 : Fin 7 → ℝ := fun j ↦ if j = 3 then 1 else 0
    let a0 : Fin 2 → Fin 2 → ℝ := fun i1 i2 ↦ if i1 = 0 ∧ i2 = 0 then 2 else if i1 = 1 ∧ i2 = 1
      then 3 else 0
    let a2 : Fin 2 → Fin 2 → ℝ := fun i1 i2 ↦ if i1 = 0 ∧ i2 = 1 then 1 else if i1 = 1 ∧ i2 = 0
      then 4 else 0
    let f₀ : Tensor4D 2 2 7 7 := fun x ↦ a0 (x 0) (x 1) * δ3 (x 2) * δ3 (x 3)
    let f₂ : Tensor4D 2 2 7 7 := fun x ↦ a2 (x 0) (x 1) * δ3 (x 2) * δ3 (x 3)
    let L := fun g ↦ -(vlasovOp2D2V Dx Dx Dx Dx Dv_pos Dv_neg Dv_pos Dv_neg v v E1 E2 g)
    let fNext := consTrunc2D2V 1 w v (forwardEulerStep L dt f₀) tol
    let u : Fin 3 → Tensor4D 2 2 7 7 := ![f₀, f₀, f₂]
    let fML := consTrunc2D2V 1 w v (linearMultistepStep sspML2 L dt u) tol
    E1 ≠ 0 ∧ E2 ≠ 0 ∧ f₀ ≠ 0 ∧ u 0 ≠ u 2 ∧
      (∀ i1 i2 j2, VanishesOnCollar 3 (fun j1 ↦ f₀ (idx4D i1 i2 j1 j2))) ∧
      (∀ i1 i2 j1, VanishesOnCollar 3 (fun j2 ↦ f₀ (idx4D i1 i2 j1 j2))) ∧
      discRho2D 1 1 fNext = discRho2D 1 1 f₀ - dt • divX2D Dx Dx Dx Dx
          (discJ1Pos2D 1 1 v f₀) (discJ1Neg2D 1 1 v f₀)
          (discJ2Pos2D 1 1 v f₀) (discJ2Neg2D 1 1 v f₀) ∧
      discJ1_2D 1 1 v fNext = discJ1_2D 1 1 v f₀ - dt • (divX2D Dx Dx Dx Dx
          (discSigma11Pos2D 1 1 v f₀) (discSigma11Neg2D 1 1 v f₀)
          (discSigma12Pos2D 1 1 v v f₀) (discSigma12Neg2D 1 1 v v f₀) -
          fun i1 i2 ↦ discRho2D 1 1 f₀ i1 i2 * E1 i1 i2) ∧
      discJ2_2D 1 1 v fNext = discJ2_2D 1 1 v f₀ - dt • (divX2D Dx Dx Dx Dx
          (discSigma21Pos2D 1 1 v v f₀) (discSigma21Neg2D 1 1 v v f₀)
          (discSigma22Pos2D 1 1 v f₀) (discSigma22Neg2D 1 1 v f₀) -
          fun i1 i2 ↦ discRho2D 1 1 f₀ i1 i2 * E2 i1 i2) ∧
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, 1 * 1 * discRho2D 1 1 fNext i1 i2) = 5 ∧
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, 1 * 1 * discRho2D 1 1 fML i1 i2) = 5 := by
  intro v w Dx Dv_pos Dv_neg E1 E2 δ3 a0 a2 f₀ f₂ L fNext u fML
  have hw : ∀ j : Fin 7, 0 < w j := fun _ ↦ zero_lt_one
  have hsum : 0 < ∑ j : Fin 7, w j * (v j) ^ 2 := by
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv (σ := fin7Rev2D) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev2D j) = w j)) fin7Rev2D_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv (σ := fin7Rev2D) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev2D j) = w j)) fin7Rev2D_v_neg
  have hc : discOrthoConst 1 w v = 4 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_succ, discV3_apply, hc, w, v]; norm_num
  have hv_unif : ∀ k : Fin (7 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hDp := hasVelSBP_upwind5PosOp 1 v hv_unif
  have hDm := hasVelSBP_upwind5NegOp 1 v hv_unif
  have hDx_per : IsFinPeriodicFluxDiffOp (Dx : (Fin 2 → ℝ) → Fin 2 → ℝ) 1 :=
    isFinPeriodicFluxDiffOp_finPeriodicFluxDiffLM 1 LinearMap.id
  have hδ3_col : VanishesOnCollar 3 δ3 := fun j hj ↦ by fin_cases j <;> simp_all [δ3]
  have hf0_c1 : ∀ i1 i2 j2, VanishesOnCollar 3 (fun j1 ↦ f₀ (idx4D i1 i2 j1 j2)) :=
    fun i1 i2 j2 j1 hj1 ↦ by simp [f₀, hδ3_col j1 hj1]
  have hf0_c2 : ∀ i1 i2 j1, VanishesOnCollar 3 (fun j2 ↦ f₀ (idx4D i1 i2 j1 j2)) :=
    fun i1 i2 j1 j2 hj2 ↦ by simp [f₀, hδ3_col j2 hj2]
  have hf2_c1 : ∀ i1 i2 j2, VanishesOnCollar 3 (fun j1 ↦ f₂ (idx4D i1 i2 j1 j2)) :=
    fun i1 i2 j2 j1 hj1 ↦ by simp [f₂, hδ3_col j1 hj1]
  have hf2_c2 : ∀ i1 i2 j1, VanishesOnCollar 3 (fun j2 ↦ f₂ (idx4D i1 i2 j1 j2)) :=
    fun i1 i2 j1 j2 hj2 ↦ by simp [f₂, hδ3_col j2 hj2]
  have hu1 : ∀ m : Fin 3, ∀ i1 i2 j2, VanishesOnCollar 3 (fun j1 ↦ u m (idx4D i1 i2 j1 j2)) :=
    fun m ↦ by fin_cases m <;> [exact hf0_c1; exact hf0_c1; exact hf2_c1]
  have hu2 : ∀ m : Fin 3, ∀ i1 i2 j1, VanishesOnCollar 3 (fun j2 ↦ u m (idx4D i1 i2 j1 j2)) :=
    fun m ↦ by fin_cases m <;> [exact hf0_c2; exact hf0_c2; exact hf2_c2]
  obtain ⟨hr, hj1, hj2, _⟩ := prop_cons_2d2v_forwardEuler zero_lt_one hw hsum hv3 h1v hv2v
    Dx Dx Dx Dx hDp hDm hDp hDm E1 E2 hf0_c1 hf0_c2 dt tol
  have hper_fe := (prop_cons_2d2v_forwardEuler_periodic zero_lt_one hw hsum hv3 h1v hv2v
    Dx Dx Dx Dx hDx_per hDx_per hDx_per hDx_per hDp hDm hDp hDm E1 E2 hf0_c1 hf0_c2 dt tol).1
  have hδ3_sum : ∑ j : Fin 7, δ3 j = 1 := by simp [δ3]
  have hrho_sep : ∀ (a : Fin 2 → Fin 2 → ℝ) (i1 i2 : Fin 2),
      discRho2D 1 1 (fun x ↦ a (x 0) (x 1) * δ3 (x 2) * δ3 (x 3)) i1 i2 = a i1 i2 := by
    intro a i1 i2
    simp only [discRho2D_apply, discInner2D_def, velSlice4D_apply, idx4D_zero, idx4D_one,
      idx4D_two, idx4D_three, one_mul, mul_one]
    simp_rw [← Finset.mul_sum, hδ3_sum, mul_one, ← Finset.mul_sum, hδ3_sum, mul_one]
  have hmass_f0 : ∑ i1 : Fin 2, ∑ i2 : Fin 2, 1 * 1 * discRho2D 1 1 f₀ i1 i2 = 5 := by
    simp only [one_mul, f₀, hrho_sep a0, Fin.sum_univ_two, a0]; norm_num
  have hmass_f2 : ∑ i1 : Fin 2, ∑ i2 : Fin 2, 1 * 1 * discRho2D 1 1 f₂ i1 i2 = 5 := by
    simp only [one_mul, f₂, hrho_sep a2, Fin.sum_univ_two, a2]; norm_num
  have hper_ml := (prop_cons_2d2v_sspML2_periodic zero_lt_one hw hsum hv3 h1v hv2v
    Dx Dx Dx Dx hDx_per hDx_per hDx_per hDx_per hDp hDm hDp hDm
    (fun _ ↦ E1) (fun _ ↦ E2) dt tol u hu1 hu2).2 5 (fun m ↦ by
      fin_cases m <;> [exact hmass_f0; exact hmass_f0; exact hmass_f2])
  refine ⟨fun h ↦ by have hp := congr_fun₂ h 0 0; norm_num [E1] at hp,
    fun h ↦ by have hp := congr_fun₂ h 0 0; norm_num [E2] at hp,
    fun h ↦ by have hp := congr_fun h (idx4D 0 0 3 3); simp [f₀, a0, δ3] at hp,
    fun h ↦ by have hp := congr_fun h (idx4D 0 0 3 3); simp [u, f₀, f₂, a0, a2, δ3] at hp,
    hf0_c1, hf0_c2, hr, hj1, hj2, hper_fe.trans hmass_f0, hper_ml⟩

/-- **Non-vacuous stage-wise Shu–Osher 2D2V collar witness**: instantiates
`prop_cons_2d2v_shuOsherTruncStages` on `Tensor4D 2 2 7 7` with `s = 1`, `α = 1`, `β = 0`,
`Dv1_pos = Dv2_pos = upwind5PosOp 1`, `Dv1_neg = Dv2_neg = upwind5NegOp 1`, `VanishesOnCollar 3`,
and `u₀ x = if (x 2).1 = 3 ∧ (x 3).1 = 3 then 1 else 0`, verifying both stage-wise collar
hypotheses and nonzero conserved periodic mass `= 4` at both `m = 0` and `m = 1`. -/
theorem prop_cons_2d2v_shuOsherTruncStages_collar_witness (dt tol : ℝ) :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    let w : Fin 7 → ℝ := fun _ ↦ 1
    let Dx1_pos : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := finPeriodicFluxDiffLM 1 LinearMap.id
    let Dx1_neg : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := finPeriodicFluxDiffLM 1 LinearMap.id
    let Dx2_pos : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := finPeriodicFluxDiffLM 1 LinearMap.id
    let Dx2_neg : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := finPeriodicFluxDiffLM 1 LinearMap.id
    let Dv1_pos : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5PosOp 1
    let Dv1_neg : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5NegOp 1
    let Dv2_pos : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5PosOp 1
    let Dv2_neg : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5NegOp 1
    let E1_fn : Tensor4D 2 2 7 7 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    let E2_fn : Tensor4D 2 2 7 7 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    let α : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let β : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    let u₀ : Tensor4D 2 2 7 7 := fun x ↦ if (x 2).1 = 3 ∧ (x 3).1 = 3 then 1 else 0
    let L := fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v (E1_fn g) (E2_fn g) g)
    let Tc := fun g ↦ consTrunc2D2V 1 w v g tol
    (∀ k < 1, ∀ i1 i2 j2,
      VanishesOnCollar 3 (fun j1 ↦ shuOsherTruncStages α β L Tc dt u₀ k (idx4D i1 i2 j1 j2))) ∧
    (∀ k < 1, ∀ i1 i2 j1,
      VanishesOnCollar 3 (fun j2 ↦ shuOsherTruncStages α β L Tc dt u₀ k (idx4D i1 i2 j1 j2))) ∧
    (∑ i1 : Fin 2, ∑ i2 : Fin 2,
      (1 : ℝ) * 1 * discRho2D 1 1 (shuOsherTruncStages α β L Tc dt u₀ 0) i1 i2) = 4 ∧
    (∑ i1 : Fin 2, ∑ i2 : Fin 2,
      (1 : ℝ) * 1 * discRho2D 1 1 (shuOsherTruncStages α β L Tc dt u₀ 1) i1 i2) = 4 := by
  intro v w Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
    E1_fn E2_fn α β u₀ L Tc
  have hw : ∀ j : Fin 7, 0 < w j := fun _ ↦ zero_lt_one
  have hsum : 0 < ∑ j : Fin 7, w j * (v j) ^ 2 := by
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv (σ := fin7Rev2D) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev2D j) = w j)) fin7Rev2D_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv (σ := fin7Rev2D) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev2D j) = w j)) fin7Rev2D_v_neg
  have hc : discOrthoConst 1 w v = 4 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_succ, discV3_apply, hc, w, v]; norm_num
  have hv_unif : ∀ k : Fin (7 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hDp := hasVelSBP_upwind5PosOp 1 v hv_unif
  have hDm := hasVelSBP_upwind5NegOp 1 v hv_unif
  have hDx_per : IsFinPeriodicFluxDiffOp (Dx1_pos : (Fin 2 → ℝ) → Fin 2 → ℝ) 1 :=
    isFinPeriodicFluxDiffOp_finPeriodicFluxDiffLM 1 LinearMap.id
  have hα_sum : ∀ i, 1 ≤ i → i ≤ 1 → (∑ k : Fin i, α i k) = 1 := by
    intro i hi1 hi2; obtain rfl : i = 1 := Nat.le_antisymm hi2 hi1; simp [α]
  have hstages1 : ∀ k < 1, ∀ i1 i2 j2, VanishesOnCollar 3
      (fun j1 ↦ shuOsherTruncStages α β L Tc dt u₀ k (idx4D i1 i2 j1 j2)) := by
    intro k hk i1 i2 j2
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [shuOsherTruncStages_zero]
    intro j1 hj1
    have hj1_ne : j1.1 ≠ 3 := by omega
    simp only [u₀, idx4D_two, hj1_ne, false_and, ↓reduceIte]
  have hstages2 : ∀ k < 1, ∀ i1 i2 j1, VanishesOnCollar 3
      (fun j2 ↦ shuOsherTruncStages α β L Tc dt u₀ k (idx4D i1 i2 j1 j2)) := by
    intro k hk i1 i2 j1
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [shuOsherTruncStages_zero]
    intro j2 hj2
    have hj2_ne : j2.1 ≠ 3 := by omega
    simp only [u₀, idx4D_three, hj2_ne, and_false, ↓reduceIte]
  have hcons := prop_cons_2d2v_shuOsherTruncStages zero_lt_one hw hsum hv3 h1v hv2v
    Dx1_pos Dx1_neg Dx2_pos Dx2_neg hDx_per hDx_per hDx_per hDx_per hDp hDm hDp hDm
    E1_fn E2_fn hα_sum dt tol u₀ hstages1 hstages2
  have hmass0 : ∑ i1 : Fin 2, ∑ i2 : Fin 2, (1 : ℝ) * 1 * discRho2D 1 1 u₀ i1 i2 = 4 := by
    have hcell : ∀ i1 i2 : Fin 2, discRho2D 1 1 u₀ i1 i2 = 1 := fun i1 i2 ↦ by
      simp only [discRho2D_apply, discInner2D_def, velSlice4D_apply, u₀, idx4D_two, idx4D_three,
        mul_one, one_mul]
      rw [Finset.sum_eq_single (3 : Fin 7)]
      · rw [Finset.sum_eq_single (3 : Fin 7)]
        · simp
        · intro j2 _ hj2
          have hne : j2.1 ≠ 3 := fun h ↦ hj2 (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j1 _ hj1
        refine Finset.sum_eq_zero fun j2 _ ↦ ?_
        have hne : j1.1 ≠ 3 := fun h ↦ hj1 (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [hcell, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  exact ⟨hstages1, hstages2, (hcons 0 (Nat.zero_le 1)).trans hmass0,
    (hcons 1 (le_refl 1)).trans hmass0⟩

end Witness2D2V

end Papers.arxiv_2201_10397
