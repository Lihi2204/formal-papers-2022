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

public import Papers.arxiv_2201_10397.ConservativeTrunc1D1V
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteFluxOps
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V
public import Papers.arxiv_2201_10397.FluxAndTimeSBP
public import Papers.arxiv_2201_10397.LocalConservation1D1V
public import Papers.arxiv_2201_10397.VelocitySBP
public import Papers.arxiv_2201_10397.VlasovOp1D

/-!
# Concrete `ZMod 4 × Fin 7` Conservation and Collar Witnesses

Formalizes non-vacuous concrete `ZMod 4 × Fin 7` witnesses for 1D1V conservative low-rank
Vlasov–Poisson stepping (`zmod4_fin7_vp_step_witness`) and stage-wise collar-vanishing
Shu–Osher Runge–Kutta mass conservation (`prop_cons_shuOsherTruncStages_collar_witness`) from
Guo--Qiu (`arXiv:2201.10397`, Section 3.3, `\label{prop: cons}`).

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators Matrix

section Witness

private def fin7Rev : Fin 7 ≃ Fin 7 where
  toFun j := ⟨6 - j.1, by omega⟩
  invFun j := ⟨6 - j.1, by omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

private lemma fin7Rev_v_neg (j : Fin 7) :
    (fun k : Fin 7 ↦ (k.1 : ℝ) - 3) (fin7Rev j) = -(fun k : Fin 7 ↦ (k.1 : ℝ) - 3) j := by
  fin_cases j <;> simp [fin7Rev] <;> norm_num

/-- **Non-vacuous `ZMod 4 × Fin 7` VP step witness**: on `hx = hv = 1`, `w = 1`,
`v j = j - 3`, `Dx = periodicFluxDiffLM 1 LinearMap.id`, `Dv_pos = upwind5PosOp 1`,
`Dv_neg = upwind5NegOp 1`, with nonzero `E` and collar-vanishing low-rank states,
`lowRankAddBasis1D` agrees with `forwardEulerStep`, `consTrunc1D` satisfies `eq:rhofd2`,
`eq:Jfd2`, and periodic total mass conservation, and `sspML2` preserves periodic mass `= 3`. -/
theorem zmod4_fin7_vp_step_witness (dt tol : ℝ) :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    let w : Fin 7 → ℝ := 1
    let Dx : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := periodicFluxDiffLM 1 LinearMap.id
    let Dv_pos : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5PosOp 1
    let Dv_neg : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5NegOp 1
    let E : ZMod 4 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
    let C₀ : Fin 1 → ℝ := ![1]
    let U1₀ : Fin 1 → ZMod 4 → ℝ := ![fun i ↦ if i = 0 then 1 else if i = 2 then 2 else 0]
    let U2₀ : Fin 1 → Fin 7 → ℝ := ![![0, 0, 0, 1, 0, 0, 0]]
    let f₀ : Matrix (ZMod 4) (Fin 7) ℝ := lowRankMat C₀ U1₀ U2₀
    let fStar := lowRankAddBasis1D Dx Dx Dv_pos Dv_neg v E dt C₀ U1₀ U2₀
    let fNext := consTrunc1D 1 w v fStar tol
    let u : Fin 3 → Matrix (ZMod 4) (Fin 7) ℝ :=
      ![f₀, f₀, lowRankMat ![1] ![fun i ↦ if i = 1 then 1 else if i = 3 then 2 else 0] U2₀]
    let fML := consTrunc1D 1 w v
      (linearMultistepStep sspML2 (fun g ↦ -(vlasovOp1D Dx Dx Dv_pos Dv_neg v E g)) dt u) tol
    E ≠ 0 ∧ f₀ ≠ 0 ∧ (∀ i : ZMod 4, VanishesOnCollar 3 (f₀ i)) ∧ u 0 ≠ u 2 ∧
      fStar = forwardEulerStep (fun g ↦ -(vlasovOp1D Dx Dx Dv_pos Dv_neg v E g)) dt f₀ ∧
      discRho 1 fNext = discRho 1 f₀ - dt • Dx (discJ 1 v f₀) ∧
      discJ 1 v fNext = discJ 1 v f₀ -
        dt • (Dx (discSigma 1 v f₀) - fun i ↦ discRho 1 f₀ i * E i) ∧
      (∑ i : ZMod 4, 1 * discRho 1 fNext i) = 3 ∧
      (∑ i : ZMod 4, 1 * discRho 1 fML i) = 3 := by
  intro v w Dx Dv_pos Dv_neg E C₀ U1₀ U2₀ f₀ fStar fNext u fML
  have hw : ∀ j : Fin 7, 0 < w j := fun _ ↦ zero_lt_one
  have hsum : 0 < ∑ j : Fin 7, w j * (v j) ^ 2 := by
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv (σ := fin7Rev) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev j) = w j)) fin7Rev_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv (σ := fin7Rev) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev j) = w j)) fin7Rev_v_neg
  have hc : discOrthoConst 1 w v = 4 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_succ, discV3_apply, hc, w, v]; norm_num
  have hv_unif : ∀ k : Fin (7 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hDp := hasVelSBP_upwind5PosOp 1 v hv_unif
  have hDm := hasVelSBP_upwind5NegOp 1 v hv_unif
  have hDx_per : IsPeriodicFluxDiffOp (Dx : (ZMod 4 → ℝ) → ZMod 4 → ℝ) 1 :=
    isPeriodicFluxDiffOp_periodicFluxDiff 1 (LinearMap.id : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ))
  have hU2_col : VanishesOnCollar 3 (U2₀ 0) := fun j hj ↦ by fin_cases j <;> simp_all [U2₀]
  have hf_col : ∀ M : Matrix (ZMod 4) (Fin 7) ℝ,
      (∀ U1 : ZMod 4 → ℝ, M = lowRankMat ![1] ![U1] U2₀ → ∀ i, VanishesOnCollar 3 (M i)) := by
    intro M U1 hM i j hj; rw [hM, lowRankMat_apply, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, hU2_col j hj, mul_zero]
  have hf0_col : ∀ i : ZMod 4, VanishesOnCollar 3 (f₀ i) := hf_col f₀ (U1₀ 0) rfl
  have hu_col : ∀ k : Fin 3, ∀ i : ZMod 4, VanishesOnCollar 3 (u k i) := fun k i ↦ by
    fin_cases k
    · exact hf0_col i
    · exact hf0_col i
    · exact hf_col (u 2) (fun i ↦ if i = 1 then 1 else if i = 3 then 2 else 0) rfl i
  have hfStar_eq := lowRankAddBasis1D_eq_forwardEulerStep Dx Dx Dv_pos Dv_neg v E dt C₀ U1₀ U2₀
  have hnext_eq : fNext = consTrunc1D 1 w v
      (forwardEulerStep (fun g ↦ -(vlasovOp1D Dx Dx Dv_pos Dv_neg v E g)) dt f₀) tol := by
    dsimp only [fNext, fStar]; rw [hfStar_eq]
  obtain ⟨_, _, hcons_rho, hcons_J⟩ := prop_cons_forwardEuler_eq_op zero_lt_one hw hsum hv3 h1v hv2v
    Dx hDp hDm E hf0_col dt tol
  have hper_fe := (prop_cons_forwardEuler_periodic zero_lt_one hw hsum hv3 h1v hv2v Dx Dx
    hDx_per hDx_per hDp hDm E hf0_col dt tol).1
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  have hcard4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hmass_f0 : ∑ i : ZMod 4, 1 * discRho 1 f₀ i = 3 := by
    rw [hcard4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [discRho_apply, discInner_eq_sum, Fin.sum_univ_succ, f₀, lowRankMat_apply, C₀, U1₀, U2₀,
      h12, h01.symm, h02.symm, h03.symm, h23.symm]
    norm_num
  have hmass_u2 : ∑ i : ZMod 4, 1 * discRho 1 (u 2) i = 3 := by
    rw [hcard4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [u, discRho_apply, discInner_eq_sum, Fin.sum_univ_succ, lowRankMat_apply, U2₀,
      h01, h03, h23, h12.symm, h13.symm]
    norm_num
  have hper_ml := (prop_cons_sspML2_periodic zero_lt_one hw hsum hv3 h1v hv2v Dx Dx
    hDx_per hDx_per hDp hDm (fun _ ↦ E) dt tol u hu_col).2 3 (fun k ↦ by
    fin_cases k <;> [exact hmass_f0; exact hmass_f0; exact hmass_u2])
  refine ⟨fun h ↦ by have hp0 := congr_fun h 0; norm_num [E] at hp0,
    fun h ↦ by have hp03 := congr_fun₂ h 0 3; simp [f₀, lowRankMat_apply, C₀, U1₀, U2₀] at hp03,
    hf0_col,
    fun h ↦ by
      have hp03 := congr_fun₂ h 0 3
      simp [u, f₀, lowRankMat_apply, C₀, U1₀, U2₀, h01, h03] at hp03,
    hfStar_eq, hnext_eq ▸ hcons_rho, hnext_eq ▸ hcons_J,
    by rw [hnext_eq, hper_fe, hmass_f0], hper_ml⟩

/-- **Non-vacuous stage-wise Shu–Osher collar witness**: instantiates
`prop_cons_shuOsherTruncStages` on `ZMod 4 × Fin 7` with `s = 1`, `α = 1`, `β = 0`,
`Dv_pos = upwind5PosOp 1`, `Dv_neg = upwind5NegOp 1`, `VanishesOnCollar 3`, and
`u₀ i j = if j.1 = 3 then 1 else 0`, verifying the stage-wise collar hypothesis and
nonzero conserved periodic mass `= 4` at both `m = 0` and `m = 1`. -/
theorem prop_cons_shuOsherTruncStages_collar_witness (dt tol : ℝ) :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    let w : Fin 7 → ℝ := fun _ ↦ 1
    let Dx_pos : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := periodicFluxDiffLM 1 LinearMap.id
    let Dx_neg : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := periodicFluxDiffLM 1 LinearMap.id
    let Dv_pos : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5PosOp 1
    let Dv_neg : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5NegOp 1
    let E_fn : Matrix (ZMod 4) (Fin 7) ℝ → ZMod 4 → ℝ := fun _ _ ↦ 0
    let α : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let β : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    let u₀ : Matrix (ZMod 4) (Fin 7) ℝ := Matrix.of fun _ j ↦ if j.1 = 3 then 1 else 0
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let Tc := fun g ↦ consTrunc1D 1 w v g tol
    (∀ k < 1, ∀ i : ZMod 4, VanishesOnCollar 3 (shuOsherTruncStages α β L Tc dt u₀ k i)) ∧
      (∑ i : ZMod 4, (1 : ℝ) * discRho 1 (shuOsherTruncStages α β L Tc dt u₀ 0) i) = 4 ∧
      (∑ i : ZMod 4, (1 : ℝ) * discRho 1 (shuOsherTruncStages α β L Tc dt u₀ 1) i) = 4 := by
  intro v w Dx_pos Dx_neg Dv_pos Dv_neg E_fn α β u₀ L Tc
  have hw : ∀ j : Fin 7, 0 < w j := fun _ ↦ zero_lt_one
  have hsum : 0 < ∑ j : Fin 7, w j * (v j) ^ 2 := by
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv (σ := fin7Rev) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev j) = w j)) fin7Rev_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv (σ := fin7Rev) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev j) = w j)) fin7Rev_v_neg
  have hc : discOrthoConst 1 w v = 4 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_succ, discV3_apply, hc, w, v]; norm_num
  have hv_unif : ∀ k : Fin (7 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hDp := hasVelSBP_upwind5PosOp 1 v hv_unif
  have hDm := hasVelSBP_upwind5NegOp 1 v hv_unif
  have hDx_per : IsPeriodicFluxDiffOp (Dx_pos : (ZMod 4 → ℝ) → ZMod 4 → ℝ) 1 :=
    isPeriodicFluxDiffOp_periodicFluxDiff 1 (LinearMap.id : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ))
  have hα_sum : ∀ i, 1 ≤ i → i ≤ 1 → (∑ k : Fin i, α i k) = 1 := by
    intro i hi1 hi2
    obtain rfl : i = 1 := Nat.le_antisymm hi2 hi1
    simp [α]
  have hstages : ∀ k < 1, ∀ i : ZMod 4,
      VanishesOnCollar 3 (shuOsherTruncStages α β L Tc dt u₀ k i) := by
    intro k hk i
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [shuOsherTruncStages_zero]
    intro j hj
    fin_cases j <;> simp_all [u₀]
  have hcons := prop_cons_shuOsherTruncStages zero_lt_one hw hsum hv3 h1v hv2v Dx_pos Dx_neg
    hDx_per hDx_per hDp hDm E_fn hα_sum dt tol u₀ hstages
  have hmass0 : ∑ i : ZMod 4, (1 : ℝ) * discRho 1 u₀ i = 4 := by
    have hrow : ∀ i : ZMod 4, discRho 1 u₀ i = 1 := fun i ↦ by
      simp only [discRho_apply, discInner_eq_sum, Pi.one_apply, mul_one, one_mul,
        Fin.sum_univ_succ, Fin.sum_univ_zero, u₀, Matrix.of_apply]
      norm_num
    simp only [hrow, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  exact ⟨hstages, (hcons 0 (Nat.zero_le 1)).trans hmass0, (hcons 1 (le_refl 1)).trans hmass0⟩

end Witness

end Papers.arxiv_2201_10397
