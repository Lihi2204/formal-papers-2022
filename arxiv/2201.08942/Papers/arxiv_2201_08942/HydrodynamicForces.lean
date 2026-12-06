module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08942.Kinematics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Power Take-Off and Hydrodynamic Generalized Forces for Spherical VSB WECs

Formalization of Subsections 4.1 and 4.2.3 (and harvested PTO power/energy in Section 6) of
Mohamed A. Shabara and Ossama Abdelkhalik, *On The Dynamics Of Variable-Shape Wave Energy
Converters* (`arXiv:2201.08942v2`, `bare_jrnl_new_sample4.tex`).

## Main declarations

- **Subsection 4.1 (Virtual work, passive PTO force, and harvested energy)**:
  `virtualWorkGenForce`, `pointGenForce`, `comPos`, `comPosJacobian`, `ptoForce`, `ptoGenForce`,
  `ptoGenForce_eq_sumElim`, `ptoPower`, `ptoPower_nonneg`, `ptoHarvestedEnergy`,
  `ptoHarvestedEnergy_nonneg`, `ptoHarvestedEnergy_pos_of_continuousOn`.
- **Subsection 4.2.3 (Nodal buoyant/hydrodynamic forces & axisymmetric generalized force)**:
  `nodalBuoyantForce`, `nodalBuoyantForce_eq_nodalHydroForce_zero_wave`,
  `nodalBuoyantForce_trans_two_eq_archimedes`, `printedEq68BuoyantForce`,
  `printed_eq68_buoyancy_points_downward`, `nodalHydroMag`, `nodalHydroForce`, `surfacePointPos`,
  `surfacePointJacobian`, `axisymmetricNormal`, `pointGenForce_nodalHydro_trans_zero`,
  `pointGenForce_nodalHydro_trans_one`, `pointGenForce_nodalHydro_trans_two`,
  `pointGenForce_nodalHydro_rot`, `pointGenForce_nodalHydro_modal`,
  `integral_virtualWorkGenForce_axisymmetricNormal_trans_zero`,
  `integral_virtualWorkGenForce_axisymmetricNormal_trans_one`, `hydroGenForce`,
  `hydroGenForce_eq_virtualWorkGenForce`, `printedEq81ThirdComp`,
  `printed_eq81_buoyancy_points_downward`, `hydroGenForce_trans_two_eq_archimedes_at_zero_wave`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eqs. (91)–(94): `virtualWorkGenForce`, `pointGenForce`, `comPos`, `comPosJacobian`, `ptoForce`,
  `ptoGenForce`, `ptoGenForce_eq_sumElim`, `ptoPower`, `ptoHarvestedEnergy`.
- Eq. (95) (`bare_jrnl_new_sample4.tex:648`, repaired sign matching
  `bare_jrnl_new_sample4.tex:736`): `nodalBuoyantForce`,
  `nodalBuoyantForce_eq_nodalHydroForce_zero_wave`, `nodalBuoyantForce_trans_two_eq_archimedes`,
  `printedEq68BuoyantForce`, `printed_eq68_buoyancy_points_downward`.
- Eqs. (109)–(112): `nodalHydroMag`, `nodalHydroForce`, `surfacePointPos`, `surfacePointJacobian`,
  `hydroGenForce`, `hydroGenForce_eq_virtualWorkGenForce`, `printedEq81ThirdComp`,
  `printed_eq81_buoyancy_points_downward`, `hydroGenForce_trans_two_eq_archimedes_at_zero_wave`.
-/

public section

namespace Papers.arxiv_2201_08942

open Matrix

section GeneralizedCoordsAndPTO

/-- Virtual-work generalized force `Q_j = ∑ i, f_i ⋅ ∂r_i/∂q_j`. -/
def virtualWorkGenForce {ι QIdx : Type*} [Fintype ι] (f : ι → Fin 3 → ℝ)
    (dr_dq : ι → QIdx → Fin 3 → ℝ) (j : QIdx) : ℝ := ∑ i, dotProduct (f i) (dr_dq i j)

theorem virtualWorkGenForce_def {ι QIdx : Type*} [Fintype ι] (f : ι → Fin 3 → ℝ)
    (dr_dq : ι → QIdx → Fin 3 → ℝ) :
    virtualWorkGenForce f dr_dq = fun j ↦ ∑ i, dotProduct (f i) (dr_dq i j)  := by rfl
@[simp, grind =] theorem virtualWorkGenForce_apply {ι QIdx : Type*} [Fintype ι] (f : ι → Fin 3 → ℝ)
    (dr_dq : ι → QIdx → Fin 3 → ℝ) (j : QIdx) :
    virtualWorkGenForce f dr_dq j = ∑ i, dotProduct (f i) (dr_dq i j)  := by rfl

/-- Single-point virtual-work generalized force `Q_j = f ⋅ ∂r/∂q_j`. -/
def pointGenForce {QIdx : Type*} (f : Fin 3 → ℝ) (dr_dq : QIdx → Fin 3 → ℝ) (j : QIdx) : ℝ :=
  dotProduct f (dr_dq j)

theorem pointGenForce_def {QIdx : Type*} (f : Fin 3 → ℝ) (dr_dq : QIdx → Fin 3 → ℝ) :
    pointGenForce f dr_dq = fun j ↦ dotProduct f (dr_dq j)  := by rfl
@[simp, grind =] theorem pointGenForce_apply {QIdx : Type*} (f : Fin 3 → ℝ)
    (dr_dq : QIdx → Fin 3 → ℝ) (j : QIdx) : pointGenForce f dr_dq j = dotProduct f (dr_dq j)  :=
  by rfl

/-- Virtual-work generalized force over a singleton index type reduces to
`pointGenForce`. -/
theorem virtualWorkGenForce_unique {ι QIdx : Type*} [Fintype ι] [Unique ι]
    (f : ι → Fin 3 → ℝ) (dr_dq : ι → QIdx → Fin 3 → ℝ) (j : QIdx) :
    virtualWorkGenForce f dr_dq j = pointGenForce (f default) (dr_dq default) j := by simp

/-- Center-of-mass inertial position `r_sa(q)` extracted from generalized coordinates `q`. -/
def comPos {N : ℕ} (q : GeneralizedCoordIdx N → ℝ) : Fin 3 → ℝ := fun a ↦ q (Sum.inl (Sum.inl a))

theorem comPos_def {N : ℕ} (q : GeneralizedCoordIdx N → ℝ) :
    comPos q = fun a ↦ q (Sum.inl (Sum.inl a))  := by rfl
@[simp, grind =] theorem comPos_apply {N : ℕ} (q : GeneralizedCoordIdx N → ℝ) (a : Fin 3) :
    comPos q a = q (Sum.inl (Sum.inl a))  := by rfl

private def comPosCLM (N : ℕ) : (GeneralizedCoordIdx N → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun := comPos
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun a ↦ continuous_apply (Sum.inl (Sum.inl a))

/-- Exact partial derivative `∂r_sa/∂q_j` via `fderiv ℝ (comPos (N := N))`. -/
noncomputable def comPosJacobian (N : ℕ) (j : GeneralizedCoordIdx N) : Fin 3 → ℝ :=
  fderiv ℝ (comPos (N := N)) 0 (Pi.single j 1)

theorem comPosJacobian_def (N : ℕ) (j : GeneralizedCoordIdx N) :
    comPosJacobian N j = fderiv ℝ (comPos (N := N)) 0 (Pi.single j 1)  := by rfl

/-- The Fréchet directional derivative of `comPos` at any `q` equals
`comPosJacobian N j`. -/
theorem fderiv_comPos_apply (N : ℕ) (q : GeneralizedCoordIdx N → ℝ) (j : GeneralizedCoordIdx N) :
    fderiv ℝ (comPos (N := N)) q (Pi.single j 1) = comPosJacobian N j := by
  have hq : HasFDerivAt (comPos (N := N)) (comPosCLM N) q := (comPosCLM N).hasFDerivAt
  have h0 : HasFDerivAt (comPos (N := N)) (comPosCLM N) 0 := (comPosCLM N).hasFDerivAt
  rw [comPosJacobian, hq.fderiv, h0.fderiv]

@[simp, grind =] theorem comPosJacobian_trans (N : ℕ) (i : Fin 3) :
    comPosJacobian N (Sum.inl (Sum.inl i)) = Pi.single i (1 : ℝ) := by
  have h0 : HasFDerivAt (comPos (N := N)) (comPosCLM N) 0 := (comPosCLM N).hasFDerivAt
  rw [comPosJacobian, h0.fderiv]; ext a
  change comPos (N := N) (Pi.single (Sum.inl (Sum.inl i)) (1 : ℝ)) a =
    (Pi.single i (1 : ℝ) : Fin 3 → ℝ) a
  simp [comPos, Pi.single_apply]

@[simp, grind =] theorem comPosJacobian_rot (N : ℕ) (i : Fin 3) :
    comPosJacobian N (Sum.inl (Sum.inr i)) = 0 := by
  have h0 : HasFDerivAt (comPos (N := N)) (comPosCLM N) 0 := (comPosCLM N).hasFDerivAt
  rw [comPosJacobian, h0.fderiv]; ext a
  change comPos (N := N) (Pi.single (Sum.inl (Sum.inr i)) (1 : ℝ)) a = 0; simp [comPos]

@[simp, grind =] theorem comPosJacobian_modal (N : ℕ) (k : Fin N) :
    comPosJacobian N (Sum.inr k) = 0 := by
  have h0 : HasFDerivAt (comPos (N := N)) (comPosCLM N) 0 := (comPosCLM N).hasFDerivAt
  rw [comPosJacobian, h0.fderiv]; ext a
  change comPos (N := N) (Pi.single (Sum.inr k) (1 : ℝ)) a = 0; simp [comPos]

/-- Passive heave-only Power Take-Off damping force `f^{pto} = -c v_{sa,3} a_3`. -/
def ptoForce (c : ℝ) (v_sa : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, 0, -c * v_sa 2]

theorem ptoForce_def (c : ℝ) (v_sa : Fin 3 → ℝ) : ptoForce c v_sa = ![0, 0, -c * v_sa 2]  := by rfl
@[simp, grind =] theorem ptoForce_zero (c : ℝ) (v_sa : Fin 3 → ℝ) : ptoForce c v_sa 0 = 0  := by rfl
@[simp, grind =] theorem ptoForce_one (c : ℝ) (v_sa : Fin 3 → ℝ) : ptoForce c v_sa 1 = 0  := by rfl
@[simp, grind =] theorem ptoForce_two (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoForce c v_sa 2 = -c * v_sa 2  := by rfl

/-- Generalized PTO force vector `Q^{pto}` obtained by virtual work against `comPosJacobian`. -/
noncomputable def ptoGenForce {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) : GeneralizedCoordIdx N → ℝ :=
  pointGenForce (ptoForce c v_sa) (comPosJacobian N)

theorem ptoGenForce_def {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoGenForce (N := N) c v_sa = pointGenForce (ptoForce c v_sa) (comPosJacobian N)  := by rfl
@[simp, grind =] theorem ptoGenForce_trans_zero {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoGenForce (N := N) c v_sa (Sum.inl (Sum.inl 0)) = 0 := by
  simp [ptoGenForce, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem ptoGenForce_trans_one {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoGenForce (N := N) c v_sa (Sum.inl (Sum.inl 1)) = 0 := by
  simp [ptoGenForce, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem ptoGenForce_trans_two {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoGenForce (N := N) c v_sa (Sum.inl (Sum.inl 2)) = -c * v_sa 2 := by
  simp [ptoGenForce, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem ptoGenForce_rot {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) (i : Fin 3) :
    ptoGenForce (N := N) c v_sa (Sum.inl (Sum.inr i)) = 0 := by simp [ptoGenForce]
@[simp, grind =] theorem ptoGenForce_modal {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) (k : Fin N) :
    ptoGenForce (N := N) c v_sa (Sum.inr k) = 0 := by simp [ptoGenForce]

/-- Block representation of `ptoGenForce` matching `[-c v_{sa,3} 1_3; 0; 0]`. -/
theorem ptoGenForce_eq_sumElim {N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoGenForce (N := N) c v_sa = Sum.elim (Sum.elim ![0, 0, -c * v_sa 2] 0) 0 := by
  ext j; rcases j with (i | i) | k
  · fin_cases i <;> simp
  · simp
  · simp

/-- Instantaneous mechanical power harvested by the passive PTO damper,
`-f^{pto} ⋅ v_{sa} = c v_{sa,3}^2`. -/
def ptoPower (c : ℝ) (v_sa : Fin 3 → ℝ) : ℝ := -dotProduct (ptoForce c v_sa) v_sa

theorem ptoPower_def (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoPower c v_sa = -dotProduct (ptoForce c v_sa) v_sa  := by rfl
@[simp, grind =] theorem ptoPower_eq (c : ℝ) (v_sa : Fin 3 → ℝ) :
    ptoPower c v_sa = c * v_sa 2 ^ 2 := by simp [ptoPower, dotProduct, Fin.sum_univ_three]; ring

/-- Nonnegativity of instantaneous PTO harvested power for nonnegative damping `0 ≤ c`. -/
theorem ptoPower_nonneg {c : ℝ} (hc : 0 ≤ c) (v_sa : Fin 3 → ℝ) : 0 ≤ ptoPower c v_sa := by
  rw [ptoPower_eq]; exact mul_nonneg hc (sq_nonneg _)

/-- Total mechanical energy harvested by the passive PTO over `[0, T]`. -/
noncomputable def ptoHarvestedEnergy (c : ℝ) (v_sa : ℝ → Fin 3 → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ptoPower c (v_sa t)

theorem ptoHarvestedEnergy_def (c : ℝ) (v_sa : ℝ → Fin 3 → ℝ) (T : ℝ) :
    ptoHarvestedEnergy c v_sa T = ∫ t in (0 : ℝ)..T, ptoPower c (v_sa t)  := by rfl

/-- Integral evaluation `ptoHarvestedEnergy c v_sa T = ∫ t in 0..T, c * v_sa t 2 ^ 2`. -/
theorem ptoHarvestedEnergy_eq (c : ℝ) (v_sa : ℝ → Fin 3 → ℝ) (T : ℝ) :
    ptoHarvestedEnergy c v_sa T = ∫ t in (0 : ℝ)..T, c * v_sa t 2 ^ 2 := by
  simp [ptoHarvestedEnergy]

/-- Nonnegativity of PTO harvested energy over `[0, T]` when `0 ≤ c` and `0 ≤ T`. -/
theorem ptoHarvestedEnergy_nonneg {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (v_sa : ℝ → Fin 3 → ℝ) : 0 ≤ ptoHarvestedEnergy c v_sa T := by
  rw [ptoHarvestedEnergy_def]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦ ptoPower_nonneg hc (v_sa t)

/-- Strict positivity of PTO harvested energy when `0 < c`, `0 < T`, and the heave velocity is
continuous and somewhere nonzero on `[0, T]`. -/
theorem ptoHarvestedEnergy_pos_of_continuousOn {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {v_sa : ℝ → Fin 3 → ℝ} (hcont : ContinuousOn (fun t ↦ v_sa t 2) (Set.Icc 0 T))
    (hne : ∃ t ∈ Set.Icc 0 T, v_sa t 2 ≠ 0) : 0 < ptoHarvestedEnergy c v_sa T := by
  rw [ptoHarvestedEnergy_eq]; obtain ⟨t₀, ht₀, hvt₀⟩ := hne
  exact intervalIntegral.integral_pos hT (continuousOn_const.mul (hcont.pow 2))
    (fun t _ ↦ mul_nonneg hc.le (sq_nonneg _)) ⟨t₀, ht₀, mul_pos hc (sq_pos_of_ne_zero hvt₀)⟩

end GeneralizedCoordsAndPTO


section HydroGeneralizedForces

/-- Repaired nodal buoyant force vector
`f^b_i = -(\rho_w V_{s,i} g / \cos(\pi - \psi_i)) \hat{c}_{3,i}` (restoring the inward/upward
leading minus sign from `f^{hydro}_i` at zero wave excitation). -/
noncomputable def nodalBuoyantForce (ρ_w V_si g ψ_i : ℝ) (c3_i : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(ρ_w * V_si * g / Real.cos (Real.pi - ψ_i))) • c3_i

theorem nodalBuoyantForce_def (ρ_w V_si g ψ_i : ℝ) (c3_i : Fin 3 → ℝ) :
    nodalBuoyantForce ρ_w V_si g ψ_i c3_i =
      (-(ρ_w * V_si * g / Real.cos (Real.pi - ψ_i))) • c3_i  := by rfl
@[simp, grind =] theorem nodalBuoyantForce_apply (ρ_w V_si g ψ_i : ℝ) (c3_i : Fin 3 → ℝ)
    (a : Fin 3) : nodalBuoyantForce ρ_w V_si g ψ_i c3_i a =
      (-(ρ_w * V_si * g / Real.cos (Real.pi - ψ_i))) * c3_i a  := by rfl

/-- Literal un-negated nodal buoyant force vector
`(\rho_w V_{s,i} g / \cos(\pi - \psi_i)) \hat{c}_{3,i}` from `bare_jrnl_new_sample4.tex:648`
omitting the leading minus sign. -/
noncomputable def printedEq68BuoyantForce (ρ_w V_si g ψ_i : ℝ) (c3_i : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (ρ_w * V_si * g / Real.cos (Real.pi - ψ_i)) • c3_i

theorem printedEq68BuoyantForce_def (ρ_w V_si g ψ_i : ℝ) (c3_i : Fin 3 → ℝ) :
    printedEq68BuoyantForce ρ_w V_si g ψ_i c3_i =
      (ρ_w * V_si * g / Real.cos (Real.pi - ψ_i)) • c3_i  := by rfl

/-- Scalar hydrodynamic force magnitude `F_{hydro,i} = f_{ex,i} \cos(\omega t) +
\rho_w V_{s,i} g / \cos(\pi - \psi_i)`. -/
noncomputable def nodalHydroMag (f_ex_i ω t ρ_w V_si g ψ_i : ℝ) : ℝ :=
  f_ex_i * Real.cos (ω * t) + ρ_w * V_si * g / Real.cos (Real.pi - ψ_i)

theorem nodalHydroMag_def (f_ex_i ω t ρ_w V_si g ψ_i : ℝ) :
    nodalHydroMag f_ex_i ω t ρ_w V_si g ψ_i =
      f_ex_i * Real.cos (ω * t) + ρ_w * V_si * g / Real.cos (Real.pi - ψ_i)  := by rfl
@[simp, grind =] theorem nodalHydroMag_zero_wave (ω t ρ_w V_si g ψ_i : ℝ) :
    nodalHydroMag 0 ω t ρ_w V_si g ψ_i = -(ρ_w * V_si * g / Real.cos ψ_i) := by
  simp [nodalHydroMag, Real.cos_pi_sub, div_neg]

/-- Nodal hydrodynamic force vector `f^{hydro}_i = -F_{hydro,i} \hat{c}_{3,i}`. -/
noncomputable def nodalHydroForce (f_ex_i ω t ρ_w V_si g ψ_i : ℝ) (c3_i : Fin 3 → ℝ) :
    Fin 3 → ℝ := (-nodalHydroMag f_ex_i ω t ρ_w V_si g ψ_i) • c3_i

theorem nodalHydroForce_def (f_ex_i ω t ρ_w V_si g ψ_i : ℝ) (c3_i : Fin 3 → ℝ) :
    nodalHydroForce f_ex_i ω t ρ_w V_si g ψ_i c3_i =
      (-nodalHydroMag f_ex_i ω t ρ_w V_si g ψ_i) • c3_i  := by rfl

/-- Exact agreement between `nodalBuoyantForce` and `nodalHydroForce` at zero wave excitation
(`f_{ex,i} = 0`). -/
theorem nodalBuoyantForce_eq_nodalHydroForce_zero_wave (ω t ρ_w V_si g ψ_i : ℝ)
    (c3_i : Fin 3 → ℝ) :
    nodalBuoyantForce ρ_w V_si g ψ_i c3_i =
      nodalHydroForce 0 ω t ρ_w V_si g ψ_i c3_i := by
  simp [nodalBuoyantForce, nodalHydroForce, nodalHydroMag]

/-- Whenever `\cos \psi_i \ne 0` and `\hat{c}_{3,i,3} = \cos \psi_i`, the vertical component of
`nodalBuoyantForce` equals the upward Archimedes buoyant force `+\rho_w V_{s,i} g`. -/
theorem nodalBuoyantForce_trans_two_eq_archimedes {ρ_w V_si g ψ_i : ℝ} {c3_i : Fin 3 → ℝ}
    (hcos : Real.cos ψ_i ≠ 0) (hc3 : c3_i 2 = Real.cos ψ_i) :
    nodalBuoyantForce ρ_w V_si g ψ_i c3_i 2 = ρ_w * V_si * g := by
  rw [nodalBuoyantForce_apply, Real.cos_pi_sub, hc3]
  field_simp [hcos]

/-- Counterexample showing that the literal un-negated expression `printedEq68BuoyantForce`
at the bottom pole (`\rho_w = 1000`, `V_s = 1`, `g = 9.81`, `\psi = \pi`,
`\hat{c}_3 = [0, 0, -1]^T`) has vertical component `-9810 < 0` (pointing downward), whereas the
repaired `nodalBuoyantForce` equals `+9810 > 0` (pointing upward) and agrees with
`nodalHydroForce` at zero wave excitation. -/
theorem printed_eq68_buoyancy_points_downward (ω t : ℝ) :
    let c3 : Fin 3 → ℝ := ![Real.sin Real.pi, 0, Real.cos Real.pi]
    printedEq68BuoyantForce 1000 1 (981 / 100) Real.pi c3 2 = -9810 ∧
      printedEq68BuoyantForce 1000 1 (981 / 100) Real.pi c3 2 < 0 ∧
      nodalBuoyantForce 1000 1 (981 / 100) Real.pi c3 2 = 9810 ∧
      printedEq68BuoyantForce 1000 1 (981 / 100) Real.pi c3 ≠
        nodalHydroForce 0 ω t 1000 1 (981 / 100) Real.pi c3 := by
  dsimp only
  have hp : printedEq68BuoyantForce 1000 1 (981 / 100) Real.pi
      ![Real.sin Real.pi, 0, Real.cos Real.pi] 2 = -9810 := by
    simp [printedEq68BuoyantForce, Real.cos_pi]; norm_num
  have hr : nodalBuoyantForce 1000 1 (981 / 100) Real.pi
      ![Real.sin Real.pi, 0, Real.cos Real.pi] 2 = 9810 := by
    simp [nodalBuoyantForce, Real.cos_pi]; norm_num
  refine ⟨hp, by linarith, hr, ?_⟩
  intro heq
  have h2 := congrFun heq 2
  rw [← nodalBuoyantForce_eq_nodalHydroForce_zero_wave ω t, hp, hr] at h2
  norm_num at h2

/-- Non-rotating heave surface position `r_{dma}(q) = r_{sa} + r_{cs} + Φ_e η`. -/
def surfacePointPos {N : ℕ} (r_cs : Fin 3 → ℝ) (Φ_e : Matrix (Fin 3) (Fin N) ℝ)
    (q : GeneralizedCoordIdx N → ℝ) : Fin 3 → ℝ :=
  comPos q + r_cs + Φ_e *ᵥ fun k ↦ q (Sum.inr k)

theorem surfacePointPos_def {N : ℕ} (r_cs : Fin 3 → ℝ) (Φ_e : Matrix (Fin 3) (Fin N) ℝ)
    (q : GeneralizedCoordIdx N → ℝ) :
    surfacePointPos r_cs Φ_e q = comPos q + r_cs + Φ_e *ᵥ fun k ↦ q (Sum.inr k)  := by rfl

private def surfacePointCLM {N : ℕ} (Φ_e : Matrix (Fin 3) (Fin N) ℝ) :
    (GeneralizedCoordIdx N → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun q := comPos q + Φ_e *ᵥ fun k ↦ q (Sum.inr k)
  map_add' q₁ q₂ := by
    ext a; simp [comPos, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]; ring
  map_smul' c q := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, comPos, Matrix.mulVec, dotProduct,
      RingHom.id_apply]
    have hsum : ∑ x : Fin N, Φ_e a x * (c * q (Sum.inr x)) =
        c * ∑ x : Fin N, Φ_e a x * q (Sum.inr x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring
  cont := by
    refine continuous_pi fun a ↦ (continuous_apply _).add ?_
    have hmul : Continuous (fun q : GeneralizedCoordIdx N → ℝ ↦
        ∑ k : Fin N, Φ_e a k * q (Sum.inr k)) :=
      continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (continuous_apply (Sum.inr k))
    simpa [Matrix.mulVec, dotProduct] using hmul

/-- Exact partial derivative `∂r_{dma}/∂q_j` of `surfacePointPos` via `fderiv`. -/
noncomputable def surfacePointJacobian {N : ℕ} (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) (j : GeneralizedCoordIdx N) : Fin 3 → ℝ :=
  fderiv ℝ (surfacePointPos r_cs Φ_e) 0 (Pi.single j 1)

theorem surfacePointJacobian_def {N : ℕ} (r_cs : Fin 3 → ℝ) (Φ_e : Matrix (Fin 3) (Fin N) ℝ)
    (j : GeneralizedCoordIdx N) :
    surfacePointJacobian r_cs Φ_e j =
      fderiv ℝ (surfacePointPos r_cs Φ_e) 0 (Pi.single j 1)  := by rfl

private lemma hasFDerivAt_surfacePointPos {N : ℕ} (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) (q : GeneralizedCoordIdx N → ℝ) :
    HasFDerivAt (surfacePointPos r_cs Φ_e) (surfacePointCLM Φ_e) q := by
  have heq : surfacePointPos r_cs Φ_e = fun x ↦ surfacePointCLM Φ_e x + r_cs := by
    ext x a; change comPos x a + r_cs a + (Φ_e *ᵥ fun k ↦ x (Sum.inr k)) a =
      (comPos x a + (Φ_e *ᵥ fun k ↦ x (Sum.inr k)) a) + r_cs a; ring
  rw [heq]; exact (surfacePointCLM Φ_e).hasFDerivAt.add_const r_cs

/-- The Fréchet directional derivative of `surfacePointPos` at any `q` equals
`surfacePointJacobian r_cs Φ_e j`. -/
theorem fderiv_surfacePointPos_apply {N : ℕ} (r_cs : Fin 3 → ℝ) (Φ_e : Matrix (Fin 3) (Fin N) ℝ)
    (q : GeneralizedCoordIdx N → ℝ) (j : GeneralizedCoordIdx N) :
    fderiv ℝ (surfacePointPos r_cs Φ_e) q (Pi.single j 1) =
      surfacePointJacobian r_cs Φ_e j := by
  rw [surfacePointJacobian, (hasFDerivAt_surfacePointPos r_cs Φ_e q).fderiv,
    (hasFDerivAt_surfacePointPos r_cs Φ_e 0).fderiv]

@[simp, grind =] theorem surfacePointJacobian_trans {N : ℕ} (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) (i : Fin 3) :
    surfacePointJacobian r_cs Φ_e (Sum.inl (Sum.inl i)) = Pi.single i (1 : ℝ) := by
  rw [surfacePointJacobian, (hasFDerivAt_surfacePointPos r_cs Φ_e 0).fderiv]; ext a
  change comPos (N := N) (Pi.single (Sum.inl (Sum.inl i)) (1 : ℝ)) a +
      (Φ_e *ᵥ fun k ↦ (Pi.single (Sum.inl (Sum.inl i)) (1 : ℝ) :
        GeneralizedCoordIdx N → ℝ) (Sum.inr k)) a = (Pi.single i (1 : ℝ) : Fin 3 → ℝ) a
  simp [comPos, Matrix.mulVec, dotProduct, Pi.single_apply]

@[simp, grind =] theorem surfacePointJacobian_rot {N : ℕ} (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) (i : Fin 3) :
    surfacePointJacobian r_cs Φ_e (Sum.inl (Sum.inr i)) = 0 := by
  rw [surfacePointJacobian, (hasFDerivAt_surfacePointPos r_cs Φ_e 0).fderiv]; ext a
  change comPos (N := N) (Pi.single (Sum.inl (Sum.inr i)) (1 : ℝ)) a +
      (Φ_e *ᵥ fun k ↦ (Pi.single (Sum.inl (Sum.inr i)) (1 : ℝ) :
        GeneralizedCoordIdx N → ℝ) (Sum.inr k)) a = 0
  simp [comPos, Matrix.mulVec, dotProduct]

@[simp, grind =] theorem surfacePointJacobian_modal {N : ℕ} (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) (k : Fin N) :
    surfacePointJacobian r_cs Φ_e (Sum.inr k) = fun a ↦ Φ_e a k := by
  rw [surfacePointJacobian, (hasFDerivAt_surfacePointPos r_cs Φ_e 0).fderiv]; ext a
  change comPos (N := N) (Pi.single (Sum.inr k) (1 : ℝ)) a +
      (Φ_e *ᵥ fun m ↦ (Pi.single (Sum.inr k) (1 : ℝ) :
        GeneralizedCoordIdx N → ℝ) (Sum.inr m)) a = Φ_e a k
  simp [comPos, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- First translational virtual-work component `Q_{1,i}^{hydro} = -F_i \sin \psi_i`. -/
theorem pointGenForce_nodalHydro_trans_zero {N : ℕ} (F_i ψ_i : ℝ) (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) :
    pointGenForce ((-F_i) • ![Real.sin ψ_i, 0, Real.cos ψ_i])
      (surfacePointJacobian r_cs Φ_e) (Sum.inl (Sum.inl 0)) = -F_i * Real.sin ψ_i := by
  simp [pointGenForce, dotProduct, Fin.sum_univ_three]
/-- Second translational virtual-work component `Q_{2,i}^{hydro} = 0`. -/
theorem pointGenForce_nodalHydro_trans_one {N : ℕ} (F_i ψ_i : ℝ) (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) :
    pointGenForce ((-F_i) • ![Real.sin ψ_i, 0, Real.cos ψ_i])
      (surfacePointJacobian r_cs Φ_e) (Sum.inl (Sum.inl 1)) = 0 := by
  simp [pointGenForce, dotProduct, Fin.sum_univ_three]
/-- Third translational virtual-work component `Q_{3,i}^{hydro} = -F_i \cos \psi_i`. -/
theorem pointGenForce_nodalHydro_trans_two {N : ℕ} (F_i ψ_i : ℝ) (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) :
    pointGenForce ((-F_i) • ![Real.sin ψ_i, 0, Real.cos ψ_i])
      (surfacePointJacobian r_cs Φ_e) (Sum.inl (Sum.inl 2)) = -F_i * Real.cos ψ_i := by
  simp [pointGenForce, dotProduct, Fin.sum_univ_three]
/-- Rotational virtual-work components `Q_{4..6,i}^{hydro} = 0`. -/
theorem pointGenForce_nodalHydro_rot {N : ℕ} (F_i : ℝ) (c3_i r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) (i : Fin 3) :
    pointGenForce ((-F_i) • c3_i) (surfacePointJacobian r_cs Φ_e) (Sum.inl (Sum.inr i)) = 0 := by
  simp [pointGenForce]
/-- Modal virtual-work components `Q_{6+k,i}^{hydro} = -F_i \hat{c}_{3,i} ⋅ Φ_e(:, k)`. -/
theorem pointGenForce_nodalHydro_modal {N : ℕ} (F_i : ℝ) (c3_i r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) (k : Fin N) :
    pointGenForce ((-F_i) • c3_i) (surfacePointJacobian r_cs Φ_e) (Sum.inr k) =
      -F_i * dotProduct c3_i (fun a ↦ Φ_e a k) := by simp [pointGenForce, smul_dotProduct]

/-- Azimuthal surface normal `[\sin \psi_i \cos \theta, \sin \psi_i \sin \theta, \cos \psi_i]`. -/
noncomputable def axisymmetricNormal (ψ_i θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin ψ_i * Real.cos θ, Real.sin ψ_i * Real.sin θ, Real.cos ψ_i]

theorem axisymmetricNormal_def (ψ_i θ : ℝ) :
    axisymmetricNormal ψ_i θ =
      ![Real.sin ψ_i * Real.cos θ, Real.sin ψ_i * Real.sin θ, Real.cos ψ_i]  := by rfl
@[simp, grind =] theorem axisymmetricNormal_zero (ψ_i : ℝ) :
    axisymmetricNormal ψ_i 0 = ![Real.sin ψ_i, 0, Real.cos ψ_i] := by simp [axisymmetricNormal]

/-- Azimuthal ring cancellation: `∫_0^{2\pi} \sin \psi_i \cos \theta \, d\theta = 0`. -/
theorem integral_sin_mul_cos_two_pi (ψ_i : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ψ_i * Real.cos θ = 0 := by
  rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
    sub_self, mul_zero]

/-- Azimuthal ring cancellation: `∫_0^{2\pi} \sin \psi_i \sin \theta \, d\theta = 0`. -/
theorem integral_sin_mul_sin_two_pi (ψ_i : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ψ_i * Real.sin θ = 0 := by
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_two_pi, Real.cos_zero,
    sub_self, mul_zero]

/-- Azimuthal ring cancellation of the `x`-translational virtual-work integral. -/
theorem integral_virtualWorkGenForce_axisymmetricNormal_trans_zero {m N : ℕ}
    (F_hydro ψ : Fin m → ℝ) (r_cs : Fin m → Fin 3 → ℝ)
    (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      virtualWorkGenForce (fun i ↦ (-F_hydro i) • axisymmetricNormal (ψ i) θ)
        (fun i ↦ surfacePointJacobian (r_cs i) (Φ_e i)) (Sum.inl (Sum.inl 0)) = 0 := by
  have heq : (fun θ : ℝ ↦ virtualWorkGenForce (fun i ↦ (-F_hydro i) • axisymmetricNormal (ψ i) θ)
      (fun i ↦ surfacePointJacobian (r_cs i) (Φ_e i)) (Sum.inl (Sum.inl 0))) =
      fun θ ↦ ∑ i : Fin m, -F_hydro i * (Real.sin (ψ i) * Real.cos θ) := by
    ext θ; simp [virtualWorkGenForce, axisymmetricNormal, dotProduct, Fin.sum_univ_three]
  rw [heq, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos_two_pi, mul_zero]
  · exact fun _ _ ↦
      (continuous_const.mul (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _

/-- Azimuthal ring cancellation of the `y`-translational virtual-work integral. -/
theorem integral_virtualWorkGenForce_axisymmetricNormal_trans_one {m N : ℕ}
    (F_hydro ψ : Fin m → ℝ) (r_cs : Fin m → Fin 3 → ℝ)
    (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      virtualWorkGenForce (fun i ↦ (-F_hydro i) • axisymmetricNormal (ψ i) θ)
        (fun i ↦ surfacePointJacobian (r_cs i) (Φ_e i)) (Sum.inl (Sum.inl 1)) = 0 := by
  have heq : (fun θ : ℝ ↦ virtualWorkGenForce (fun i ↦ (-F_hydro i) • axisymmetricNormal (ψ i) θ)
      (fun i ↦ surfacePointJacobian (r_cs i) (Φ_e i)) (Sum.inl (Sum.inl 1))) =
      fun θ ↦ ∑ i : Fin m, -F_hydro i * (Real.sin (ψ i) * Real.sin θ) := by
    ext θ; simp [virtualWorkGenForce, axisymmetricNormal, dotProduct, Fin.sum_univ_three]
  rw [heq, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin_two_pi, mul_zero]
  · exact fun _ _ ↦
      (continuous_const.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _

/-- Repaired axisymmetric generalized hydrodynamic force vector:
`Q_trans = [0, 0, -∑_i F_{hydro,i} \cos \psi_i]`, `Q_rot = 0`, and
`Q_modal k = -∑_i F_{hydro,i} \hat{c}_{3,i} ⋅ Φ_{e,i}(:, k)`. -/
noncomputable def hydroGenForce {m N : ℕ} (F_hydro ψ : Fin m → ℝ) (c3 : Fin m → Fin 3 → ℝ)
    (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) : GeneralizedCoordIdx N → ℝ :=
  Sum.elim (Sum.elim ![0, 0, -∑ i : Fin m, F_hydro i * Real.cos (ψ i)] 0)
    (fun k ↦ -∑ i : Fin m, F_hydro i * dotProduct (c3 i) (fun a ↦ Φ_e i a k))

theorem hydroGenForce_def {m N : ℕ} (F_hydro ψ : Fin m → ℝ) (c3 : Fin m → Fin 3 → ℝ)
    (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) :
    hydroGenForce F_hydro ψ c3 Φ_e =
      Sum.elim (Sum.elim ![0, 0, -∑ i : Fin m, F_hydro i * Real.cos (ψ i)] 0)
        (fun k ↦ -∑ i : Fin m, F_hydro i * dotProduct (c3 i) (fun a ↦ Φ_e i a k))  := by rfl
@[simp, grind =] theorem hydroGenForce_trans_zero {m N : ℕ} (F_hydro ψ : Fin m → ℝ)
    (c3 : Fin m → Fin 3 → ℝ) (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) :
    hydroGenForce F_hydro ψ c3 Φ_e (Sum.inl (Sum.inl 0)) = 0  := by rfl
@[simp, grind =] theorem hydroGenForce_trans_one {m N : ℕ} (F_hydro ψ : Fin m → ℝ)
    (c3 : Fin m → Fin 3 → ℝ) (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) :
    hydroGenForce F_hydro ψ c3 Φ_e (Sum.inl (Sum.inl 1)) = 0  := by rfl
@[simp, grind =] theorem hydroGenForce_trans_two {m N : ℕ} (F_hydro ψ : Fin m → ℝ)
    (c3 : Fin m → Fin 3 → ℝ) (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) :
    hydroGenForce F_hydro ψ c3 Φ_e (Sum.inl (Sum.inl 2)) =
      -∑ i : Fin m, F_hydro i * Real.cos (ψ i)  := by rfl
@[simp, grind =] theorem hydroGenForce_rot {m N : ℕ} (F_hydro ψ : Fin m → ℝ)
    (c3 : Fin m → Fin 3 → ℝ) (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) (i : Fin 3) :
    hydroGenForce F_hydro ψ c3 Φ_e (Sum.inl (Sum.inr i)) = 0  := by rfl
@[simp, grind =] theorem hydroGenForce_modal {m N : ℕ} (F_hydro ψ : Fin m → ℝ)
    (c3 : Fin m → Fin 3 → ℝ) (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) (k : Fin N) :
    hydroGenForce F_hydro ψ c3 Φ_e (Sum.inr k) =
      -∑ i : Fin m, F_hydro i * dotProduct (c3 i) (fun a ↦ Φ_e i a k)  := by rfl

/-- On heave, rotational, and modal coordinates, `hydroGenForce` agrees identically with
`virtualWorkGenForce` over all shell partitions when `c3 i 2 = \cos(\psi_i)`. -/
theorem hydroGenForce_eq_virtualWorkGenForce {m N : ℕ} (F_hydro ψ : Fin m → ℝ)
    (c3 : Fin m → Fin 3 → ℝ) (r_cs : Fin m → Fin 3 → ℝ)
    (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ) (hc3 : ∀ i, c3 i 2 = Real.cos (ψ i)) :
    (hydroGenForce F_hydro ψ c3 Φ_e (Sum.inl (Sum.inl 2)) =
      virtualWorkGenForce (fun i ↦ (-F_hydro i) • c3 i)
        (fun i ↦ surfacePointJacobian (r_cs i) (Φ_e i)) (Sum.inl (Sum.inl 2))) ∧
    (∀ i : Fin 3, hydroGenForce F_hydro ψ c3 Φ_e (Sum.inl (Sum.inr i)) =
      virtualWorkGenForce (fun i ↦ (-F_hydro i) • c3 i)
        (fun i ↦ surfacePointJacobian (r_cs i) (Φ_e i)) (Sum.inl (Sum.inr i))) ∧
    (∀ k : Fin N, hydroGenForce F_hydro ψ c3 Φ_e (Sum.inr k) =
      virtualWorkGenForce (fun i ↦ (-F_hydro i) • c3 i)
        (fun i ↦ surfacePointJacobian (r_cs i) (Φ_e i)) (Sum.inr k)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [virtualWorkGenForce, dotProduct, Fin.sum_univ_three, hc3, Finset.sum_neg_distrib]
  · intro i; simp [virtualWorkGenForce]
  · intro k; simp [virtualWorkGenForce, smul_dotProduct, Finset.sum_neg_distrib]

/-- Double-negated third translational component `-∑ i, (-F_{hydro,i} \cos \psi_i)`. -/
noncomputable def printedEq81ThirdComp {m : ℕ} (F_hydro ψ : Fin m → ℝ) : ℝ :=
  -∑ i : Fin m, (-F_hydro i * Real.cos (ψ i))

theorem printedEq81ThirdComp_def {m : ℕ} (F_hydro ψ : Fin m → ℝ) :
    printedEq81ThirdComp F_hydro ψ = -∑ i : Fin m, (-F_hydro i * Real.cos (ψ i))  := by rfl

/-- Counterexample showing that at zero wave excitation (`f_{ex} = 0`, `m = 1`, `\rho_w = 1000`,
`V_s = 1`, `g = 9.81`, `\psi = \pi`), the double-negated vertical component evaluates to
`-9810 < 0` (pointing downward), contradicting the upward single-node virtual-work component. -/
theorem printed_eq81_buoyancy_points_downward {N : ℕ} (ω t : ℝ) (r_cs : Fin 3 → ℝ)
    (Φ_e : Matrix (Fin 3) (Fin N) ℝ) :
    let V_s : Fin 1 → ℝ := fun _ ↦ 1
    let ψ : Fin 1 → ℝ := fun _ ↦ Real.pi
    let F_hydro : Fin 1 → ℝ := fun i ↦ nodalHydroMag 0 ω t 1000 (V_s i) (981 / 100) (ψ i)
    let c3 : Fin 1 → Fin 3 → ℝ := fun i ↦ ![Real.sin (ψ i), 0, Real.cos (ψ i)]
    printedEq81ThirdComp F_hydro ψ = -9810 ∧
      printedEq81ThirdComp F_hydro ψ < 0 ∧
      printedEq81ThirdComp F_hydro ψ ≠
        pointGenForce (nodalHydroForce 0 ω t 1000 (V_s 0) (981 / 100) (ψ 0) (c3 0))
          (surfacePointJacobian r_cs Φ_e) (Sum.inl (Sum.inl 2)) := by
  dsimp only
  have hF0 : nodalHydroMag 0 ω t 1000 1 (981 / 100) Real.pi = 9810 := by
    simp [nodalHydroMag]; norm_num
  have hprinted : printedEq81ThirdComp
      (fun _ : Fin 1 ↦ nodalHydroMag 0 ω t 1000 1 (981 / 100) Real.pi) (fun _ ↦ Real.pi) =
      -9810 := by simp [printedEq81ThirdComp, hF0]
  have hsingle : pointGenForce
      (nodalHydroForce 0 ω t 1000 1 (981 / 100) Real.pi ![Real.sin Real.pi, 0, Real.cos Real.pi])
      (surfacePointJacobian r_cs Φ_e) (Sum.inl (Sum.inl 2)) = 9810 := by
    simp [pointGenForce, nodalHydroForce, dotProduct, Fin.sum_univ_three, hF0, Real.cos_pi]
  exact ⟨hprinted, by linarith, by rw [hprinted, hsingle]; norm_num⟩

/-- **Archimedes Upward Buoyancy Theorem**: at zero wave excitation (`f_{ex} = 0`) and whenever
`\cos(\psi_i) ≠ 0` for all `i`, the repaired vertical hydrodynamic generalized force
`hydroGenForce` equals `+∑ i, \rho_w V_{s,i} g = \rho_w (\sum_i V_{s,i}) g`. -/
theorem hydroGenForce_trans_two_eq_archimedes_at_zero_wave {m N : ℕ} (ω t ρ_w g : ℝ)
    (V_s ψ : Fin m → ℝ) (c3 : Fin m → Fin 3 → ℝ) (Φ_e : Fin m → Matrix (Fin 3) (Fin N) ℝ)
    (hcos : ∀ i, Real.cos (ψ i) ≠ 0) :
    hydroGenForce (fun i ↦ nodalHydroMag 0 ω t ρ_w (V_s i) g (ψ i)) ψ c3 Φ_e
        (Sum.inl (Sum.inl 2)) = ∑ i : Fin m, ρ_w * V_s i * g ∧
      hydroGenForce (fun i ↦ nodalHydroMag 0 ω t ρ_w (V_s i) g (ψ i)) ψ c3 Φ_e
        (Sum.inl (Sum.inl 2)) = ρ_w * (∑ i : Fin m, V_s i) * g := by
  have hsum : ∑ i : Fin m, nodalHydroMag 0 ω t ρ_w (V_s i) g (ψ i) * Real.cos (ψ i) =
      -∑ i : Fin m, ρ_w * V_s i * g := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nodalHydroMag_zero_wave]; field_simp [hcos i]
  have h1 : hydroGenForce (fun i ↦ nodalHydroMag 0 ω t ρ_w (V_s i) g (ψ i)) ψ c3 Φ_e
      (Sum.inl (Sum.inl 2)) = ∑ i : Fin m, ρ_w * V_s i * g := by
    rw [hydroGenForce_trans_two, hsum, neg_neg]
  refine ⟨h1, ?_⟩
  rw [h1, Finset.mul_sum, Finset.sum_mul]

end HydroGeneralizedForces

attribute [nolint defsWithUnderscore]
  virtualWorkGenForce pointGenForce comPos comPosJacobian ptoForce ptoGenForce ptoPower
  ptoHarvestedEnergy nodalBuoyantForce printedEq68BuoyantForce nodalHydroMag nodalHydroForce
  surfacePointPos surfacePointJacobian axisymmetricNormal hydroGenForce printedEq81ThirdComp

end Papers.arxiv_2201_08942
