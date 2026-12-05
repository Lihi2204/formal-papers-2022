module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02954.TVDLimiter
public import Papers.arxiv_2207_02954.EulerFluxes

/-!
# Characteristic-Variable TVD and TVB Limiting for Systems

Characteristic-variable TVD and TVB nodal slope limiters for `d`-component hyperbolic conservation
law systems, exact vector cell-average conservation whenever `R * L = 1` and the quadrature rule is
exact of degree `1`, and explicit 1D Euler Roe-eigensystem instantiation.

## Main declarations

* `Papers.«arxiv-2207.02954».charTVDLimitedNodalValues`,
  `Papers.«arxiv-2207.02954».charTVBLimitedNodalValues`: characteristic-variable TVD and TVB
  nodal post-processing maps.
* `Papers.«arxiv-2207.02954».charTVBLimitedNodalValues_zero_eq_charTVDLimitedNodalValues`:
  recovery of characteristic TVD limiting when `M = 0`.
* `Papers.«arxiv-2207.02954».sum_weights_smul_charTVDLimitedNodalValues`,
  `Papers.«arxiv-2207.02954».sum_weights_smul_charTVBLimitedNodalValues`: vector cell-average
  conservation under characteristic limiting.
* `Papers.«arxiv-2207.02954».euler1D_charTVDLimited_conservation`,
  `Papers.«arxiv-2207.02954».euler1D_gl_one_charTVD_witness`: 1D Euler Roe-eigensystem
  instantiation and non-vacuity contact-wave witness on `N = 1` Gauss–Legendre nodes.

## Source correspondence

* `paper.tex` (`\label{sec:lim}`, lines 735–736):
  `charTVDLimitedNodalValues`, `charTVBLimitedNodalValues`,
  `sum_weights_smul_charTVDLimitedNodalValues`, `sum_weights_smul_charTVBLimitedNodalValues`,
  `euler1D_charTVDLimited_conservation`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2207_02954

section CharacteristicLimiting

/-- Characteristic-variable TVD nodal limiter for a `d`-component conservation-law system:
transforms nodal states and neighbor cell averages via `L *ᵥ`, applies scalar
`tvdLimitedNodalValues` componentwise, and maps back to conserved variables via `R *ᵥ`. -/
noncomputable def charTVDLimitedNodalValues {N d : ℕ} (Q : Quadrature.UnitRule (N + 1))
    (L R : Matrix (Fin d) (Fin d) ℝ) (uAvgL uAvgR : Fin d → ℝ)
    (u : Fin (N + 1) → Fin d → ℝ) : Fin (N + 1) → Fin d → ℝ :=
  fun j ↦ R *ᵥ fun k ↦
    tvdLimitedNodalValues Q ((L *ᵥ uAvgL) k) ((L *ᵥ uAvgR) k) (fun m ↦ (L *ᵥ u m) k) j

theorem charTVDLimitedNodalValues_def {N d : ℕ} (Q : Quadrature.UnitRule (N + 1))
    (L R : Matrix (Fin d) (Fin d) ℝ) (uAvgL uAvgR : Fin d → ℝ) (u : Fin (N + 1) → Fin d → ℝ) :
    charTVDLimitedNodalValues Q L R uAvgL uAvgR u = fun j ↦ R *ᵥ fun k ↦
      tvdLimitedNodalValues Q ((L *ᵥ uAvgL) k) ((L *ᵥ uAvgR) k) (fun m ↦ (L *ᵥ u m) k) j := rfl

/-- Characteristic-variable TVB nodal limiter for a `d`-component conservation-law system. -/
noncomputable def charTVBLimitedNodalValues {N d : ℕ} (M dx : ℝ)
    (Q : Quadrature.UnitRule (N + 1)) (L R : Matrix (Fin d) (Fin d) ℝ) (uAvgL uAvgR : Fin d → ℝ)
    (u : Fin (N + 1) → Fin d → ℝ) : Fin (N + 1) → Fin d → ℝ :=
  fun j ↦ R *ᵥ fun k ↦
    tvbLimitedNodalValues M dx Q ((L *ᵥ uAvgL) k) ((L *ᵥ uAvgR) k) (fun m ↦ (L *ᵥ u m) k) j

theorem charTVBLimitedNodalValues_def {N d : ℕ} (M dx : ℝ) (Q : Quadrature.UnitRule (N + 1))
    (L R : Matrix (Fin d) (Fin d) ℝ) (uAvgL uAvgR : Fin d → ℝ) (u : Fin (N + 1) → Fin d → ℝ) :
    charTVBLimitedNodalValues M dx Q L R uAvgL uAvgR u = fun j ↦ R *ᵥ fun k ↦
      tvbLimitedNodalValues M dx Q ((L *ᵥ uAvgL) k) ((L *ᵥ uAvgR) k) (fun m ↦ (L *ᵥ u m) k) j :=
  rfl

@[simp, grind =]
theorem charTVBLimitedNodalValues_zero_eq_charTVDLimitedNodalValues {N d : ℕ} (dx : ℝ)
    (Q : Quadrature.UnitRule (N + 1)) (L R : Matrix (Fin d) (Fin d) ℝ) (uAvgL uAvgR : Fin d → ℝ)
    (u : Fin (N + 1) → Fin d → ℝ) :
    charTVBLimitedNodalValues 0 dx Q L R uAvgL uAvgR u =
      charTVDLimitedNodalValues Q L R uAvgL uAvgR u := by
  simp only [charTVBLimitedNodalValues_def, charTVDLimitedNodalValues_def,
    tvbLimitedNodalValues_zero_eq_tvdLimitedNodalValues]

private lemma sum_weights_smul_char_eq {N d : ℕ} (Q : Quadrature.UnitRule (N + 1))
    {L R : Matrix (Fin d) (Fin d) ℝ} (hRL : R * L = 1) (u : Fin (N + 1) → Fin d → ℝ)
    (wLim : Fin d → Fin (N + 1) → ℝ)
    (hw : ∀ k : Fin d, ∑ j : Fin (N + 1), Q.weights j * wLim k j =
      ∑ j : Fin (N + 1), Q.weights j * (L *ᵥ u j) k) :
    ∑ j : Fin (N + 1), Q.weights j • (R *ᵥ fun k ↦ wLim k j) =
      ∑ j : Fin (N + 1), Q.weights j • u j := by
  ext i
  have hR : ∀ v : Fin d → ℝ, (R *ᵥ v) i = ∑ k : Fin d, R i k * v k := fun _ ↦ rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin (N + 1), Q.weights j * (R *ᵥ fun k ↦ wLim k j) i
      = ∑ k : Fin d, R i k * ∑ j : Fin (N + 1), Q.weights j * wLim k j := by
          simp_rw [hR, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ = ∑ k : Fin d, R i k * ∑ j : Fin (N + 1), Q.weights j * (L *ᵥ u j) k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hw k]
    _ = ∑ j : Fin (N + 1), Q.weights j * (R *ᵥ (L *ᵥ u j)) i := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [hR, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ = ∑ j : Fin (N + 1), Q.weights j * u j i := by simp [Matrix.mulVec_mulVec, hRL]

/-- **Vector cell-average conservation for characteristic TVD limiting**: whenever `Q` is exact
of degree `1` and `R * L = 1`, `charTVDLimitedNodalValues` preserves the vector cell average. -/
theorem sum_weights_smul_charTVDLimitedNodalValues {N d : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree 1) {L R : Matrix (Fin d) (Fin d) ℝ} (hRL : R * L = 1)
    (uAvgL uAvgR : Fin d → ℝ) (u : Fin (N + 1) → Fin d → ℝ) :
    ∑ j : Fin (N + 1), Q.weights j • charTVDLimitedNodalValues Q L R uAvgL uAvgR u j =
      ∑ j : Fin (N + 1), Q.weights j • u j :=
  sum_weights_smul_char_eq Q hRL u _ fun k ↦
    sum_weights_mul_tvdLimitedNodalValues hQ ((L *ᵥ uAvgL) k) ((L *ᵥ uAvgR) k)
      (fun m ↦ (L *ᵥ u m) k)

/-- **Vector cell-average conservation for characteristic TVB limiting**: whenever `Q` is exact
of degree `1` and `R * L = 1`, `charTVBLimitedNodalValues` preserves the vector cell average. -/
theorem sum_weights_smul_charTVBLimitedNodalValues {N d : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree 1) (M dx : ℝ) {L R : Matrix (Fin d) (Fin d) ℝ} (hRL : R * L = 1)
    (uAvgL uAvgR : Fin d → ℝ) (u : Fin (N + 1) → Fin d → ℝ) :
    ∑ j : Fin (N + 1), Q.weights j • charTVBLimitedNodalValues M dx Q L R uAvgL uAvgR u j =
      ∑ j : Fin (N + 1), Q.weights j • u j :=
  sum_weights_smul_char_eq Q hRL u _ fun k ↦
    sum_weights_mul_tvbLimitedNodalValues hQ M dx ((L *ᵥ uAvgL) k) ((L *ᵥ uAvgR) k)
      (fun m ↦ (L *ᵥ u m) k)

/-- **1D Euler characteristic TVD cell-average conservation**: using the Roe-averaged left and
right eigenvector matrices `(roeLeftEig, roeRightEig)` at positive densities and pressures
(`1 < γ`), characteristic TVD limiting exactly preserves the physical conserved cell average. -/
theorem euler1D_charTVDLimited_conservation {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree 1) {γ : ℝ} (hγ : 1 < γ) {uAvgL uAvgR : Fin 3 → ℝ}
    (hρL : 0 < uAvgL 0) (hρR : 0 < uAvgR 0)
    (hpL : 0 < euler1DPressure γ uAvgL) (hpR : 0 < euler1DPressure γ uAvgR)
    (u : Fin (N + 1) → Fin 3 → ℝ) :
    let v := roeAvgVel uAvgL uAvgR
    let H := roeAvgEnthalpy γ uAvgL uAvgR
    let c := Real.sqrt (roeAvgSoundSpeedSq γ uAvgL uAvgR)
    ∑ j : Fin (N + 1),
        Q.weights j • charTVDLimitedNodalValues Q (roeLeftEig γ v c) (roeRightEig v H c)
          uAvgL uAvgR u j =
      ∑ j : Fin (N + 1), Q.weights j • u j := by
  have hc2_pos := roeAvgSoundSpeedSq_pos hγ hρL hρR hpL hpR
  have hc_ne : Real.sqrt (roeAvgSoundSpeedSq γ uAvgL uAvgR) ≠ 0 :=
    (Real.sqrt_pos.mpr hc2_pos).ne'
  have hc2 : Real.sqrt (roeAvgSoundSpeedSq γ uAvgL uAvgR) ^ 2 =
      (γ - 1) * (roeAvgEnthalpy γ uAvgL uAvgR - (1 / 2 : ℝ) * roeAvgVel uAvgL uAvgR ^ 2) := by
    rw [Real.sq_sqrt hc2_pos.le, roeAvgSoundSpeedSq_def]
  exact sum_weights_smul_charTVDLimitedNodalValues hQ
    (roeRightEig_mul_roeLeftEig hc_ne hc2) uAvgL uAvgR u

/-- **1D Euler characteristic TVD witness on `N = 1` Gauss–Legendre nodes**: across the stationary
contact states `euler1DConserved (7 / 5) 1 0 1` and `euler1DConserved (7 / 5) 2 0 1`, an
oscillatory steep density profile triggers nontrivial characteristic limiting while conserving the
physical vector cell average `euler1DConserved (7 / 5) (3 / 2) 0 1`. -/
theorem euler1D_gl_one_charTVD_witness :
    let Q := Quadrature.gaussLegendreUnitRule 1
    let uAvgL := euler1DConserved (7 / 5) 1 0 1
    let uAvgR := euler1DConserved (7 / 5) 2 0 1
    let v := roeAvgVel uAvgL uAvgR
    let H := roeAvgEnthalpy (7 / 5) uAvgL uAvgR
    let c := Real.sqrt (roeAvgSoundSpeedSq (7 / 5) uAvgL uAvgR)
    let L := roeLeftEig (7 / 5) v c
    let R := roeRightEig v H c
    let u : Fin 2 → Fin 3 → ℝ :=
      fun j ↦ euler1DConserved (7 / 5) (3 / 2 + 2 * (2 * Q.nodes j - 1)) 0 1
    let uLim := charTVDLimitedNodalValues Q L R uAvgL uAvgR u
    R * L = 1 ∧ uLim ≠ u ∧
      ∑ j : Fin 2, Q.weights j • uLim j = euler1DConserved (7 / 5) (3 / 2) 0 1 := by
  set Q := Quadrature.gaussLegendreUnitRule 1
  let uAvgL := euler1DConserved (7 / 5) 1 0 1
  let uAvgR := euler1DConserved (7 / 5) 2 0 1
  let v := roeAvgVel uAvgL uAvgR
  let H := roeAvgEnthalpy (7 / 5) uAvgL uAvgR
  let c := Real.sqrt (roeAvgSoundSpeedSq (7 / 5) uAvgL uAvgR)
  let L := roeLeftEig (7 / 5) v c
  let R := roeRightEig v H c
  let u : Fin 2 → Fin 3 → ℝ :=
    fun j ↦ euler1DConserved (7 / 5) (3 / 2 + 2 * (2 * Q.nodes j - 1)) 0 1
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hρL : 0 < uAvgL 0 := by simp [uAvgL]
  have hρR : 0 < uAvgR 0 := by simp [uAvgR]
  have hpL : 0 < euler1DPressure (7 / 5) uAvgL := by simp [uAvgL, hγ.ne']
  have hpR : 0 < euler1DPressure (7 / 5) uAvgR := by simp [uAvgR, hγ.ne']
  have hQ : Q.IsExactOfDegree 1 :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).mono (by decide)
  have hξ : Function.Injective Q.nodes := Quadrature.injective_gaussLegendreUnitNodes 1
  have hc2_pos := roeAvgSoundSpeedSq_pos hγ hρL hρR hpL hpR
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr hc2_pos).ne'
  have hc2 : c ^ 2 = (7 / 5 - 1) * (H - (1 / 2 : ℝ) * v ^ 2) := by
    rw [Real.sq_sqrt hc2_pos.le, roeAvgSoundSpeedSq_def]
  have hRL : R * L = 1 := roeRightEig_mul_roeLeftEig hc_ne hc2
  have hLR : L * R = 1 := roeLeftEig_mul_roeRightEig hc_ne hc2
  have hu_avg : ∑ j : Fin 2, Q.weights j • u j = euler1DConserved (7 / 5) (3 / 2) 0 1 := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; fin_cases i
    · simpa [u, Q, Quadrature.UnitRule.eval_apply, smul_eq_mul, limitedLinearPoly_eval] using
        quadEval_limitedLinearPoly_gaussLegendre 1 (3 / 2) 2 2
    · simp [u]
    · simp [u, ← Finset.sum_mul, hQ.sum_weights]
  have hcons : ∑ j : Fin 2, Q.weights j • charTVDLimitedNodalValues Q L R uAvgL uAvgR u j =
      euler1DConserved (7 / 5) (3 / 2) 0 1 := by
    rw [euler1D_charTVDLimited_conservation hQ hγ hρL hρR hpL hpR u, hu_avg]
  have hne : charTVDLimitedNodalValues Q L R uAvgL uAvgR u ≠ u := by
    intro heq
    have hv : v = 0 := by simp [v, uAvgL, uAvgR, roeAvgVel_def]
    set b2 : ℝ := (7 / 5 - 1) / c ^ 2
    have hL1 : ∀ x : Fin 3 → ℝ, (L *ᵥ x) 1 = x 0 - b2 * x 2 := fun x ↦ by
      simp [L, hv, Matrix.mulVec, dotProduct, Fin.sum_univ_three, roeLeftEig_apply, b2]; ring
    have hw_eq : tvdLimitedNodalValues Q ((L *ᵥ uAvgL) 1) ((L *ᵥ uAvgR) 1)
        (fun m ↦ (L *ᵥ u m) 1) = fun m ↦ (L *ᵥ u m) 1 := by
      ext j
      simpa [charTVDLimitedNodalValues_def, Matrix.mulVec_mulVec, hLR] using
        congrArg (fun f ↦ (L *ᵥ f j) 1) heq
    have hmem := vandermondeLeft_tvdLimitedNodalValues_mem_Icc le_rfl hξ
      ((L *ᵥ uAvgL) 1) ((L *ᵥ uAvgR) 1) (fun m ↦ (L *ᵥ u m) 1)
    rw [hw_eq] at hmem
    have huL_poly : (fun m : Fin 2 ↦ (L *ᵥ u m) 1) =
        fun m ↦ (limitedLinearPoly (3 / 2 - b2 * (5 / 2)) 2 2).eval (Q.nodes m) := by
      ext m; rw [hL1, limitedLinearPoly_eval]; simp [u]; ring
    have htrace : vandermondeLeft Q.nodes ⬝ᵥ (fun m ↦ (L *ᵥ u m) 1) =
        -(1 / 2 : ℝ) - b2 * (5 / 2) := by
      rw [huL_poly, dotProduct_vandermondeLeft_poly hξ
        ((natDegree_limitedLinearPoly_le _ 2 2).trans le_rfl), limitedLinearPoly_eval_zero]; ring
    have hw_avg : ∑ j : Fin 2, Q.weights j * (L *ᵥ u j) 1 = 3 / 2 - b2 * (5 / 2) := by
      simp only [congrFun huL_poly]
      simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul] using
        quadEval_limitedLinearPoly hQ (3 / 2 - b2 * (5 / 2)) 2 2
    have hw_L : (L *ᵥ uAvgL) 1 = 1 - b2 * (5 / 2) := by rw [hL1]; simp [uAvgL]; norm_num
    have hw_R : (L *ᵥ uAvgR) 1 = 2 - b2 * (5 / 2) := by rw [hL1]; simp [uAvgR]; norm_num
    rw [htrace, hw_avg, hw_L, hw_R, Set.mem_Icc] at hmem
    linarith [hmem.1, le_min (le_refl (1 - b2 * (5 / 2)))
      (le_min (by linarith : 1 - b2 * (5 / 2) ≤ 3 / 2 - b2 * (5 / 2))
        (by linarith : 1 - b2 * (5 / 2) ≤ 2 - b2 * (5 / 2)))]
  exact ⟨hRL, hne, hcons⟩

end CharacteristicLimiting

end Papers.arxiv_2207_02954
