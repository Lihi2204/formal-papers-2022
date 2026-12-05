module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v1),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10875.CoupleEquilibria
public import Papers.arxiv_2205_10875.EnergyAndSymmetry

/-!
# Viscoelastic Static Reduction and Double-Stranded DNA Material Model

This module formalizes the formal viscoelastic constitutive extensions of Section 5.1
("Mathematical perspectives") and the double-stranded DNA material parameter model of Section 5.2
("Modeling perspectives") of K. R. Rajagopal and Casey Rodriguez, *"On an elastic strain-limiting
special Cosserat rod model"* (`arXiv:2205.10875v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.IsImplicitStrainRateRelation`,
  `Papers.arxiv_2205_10875.IsKelvinVoigtRelation`, and
  `Papers.arxiv_2205_10875.kelvinVoigtDissipationRate`: implicit strain-rate and Kelvin–Voigt
  viscoelastic extensions reducing identically to the static strain-limiting constitutive laws at
  zero strain rates.
- `Papers.arxiv_2205_10875.dsDNARod` and `Papers.arxiv_2205_10875.dsDNARod_properties`:
  double-stranded DNA material constants (`γ α² = 185`, `γ β² = 447`, `γ η² = 1000`, `γ ι = -70`)
  satisfying 1D orientation preservation and chiral Poynting elongation under `M₃ > 0`.

## Source correspondence

- Section 5.1 (`Strain_Limited_SCRod.tex`, lines 1381–1391): viscoelastic relations
   and  (with two-parameter damping coefficients
  `(α_d, β_d)` in `IsImplicitStrainRateRelation`, matching lines 1389–1390 prose `α, β ≥ 0`).
- Section 5.2 (`Strain_Limited_SCRod.tex`, lines 1396–1401): dsDNA constants .

## Formalization Notes

Line 1384 prints both `v + α ∂_t v = ∂W*/∂n(m, n)` without the
reference shift `-[0, 0, 1]^*` (whereas `∂W*/∂n = [v₁, v₂, v₃ - 1]^*` in lines 619–623) and `α`
in both `u + α ∂_t u` and `v + α ∂_t v` (whereas lines 1389–1390 state `α, β, μ, ν ≥ 0`).
`IsImplicitStrainRateRelation` repairs both (`v - ![0, 0, 1]` and `(α_d, β_d)`), and
`exists_printed_implicitdiss_counterexample` exhibits an unstressed straight-rod equilibrium where
the printed unshifted relation fails at zero strain rates (`du_dt = 0`, `dv_dt = 0`).
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace


/-! ## Viscoelastic Static Reduction and Double-Stranded DNA Material Model -/

/-- Implicit strain-rate viscoelastic constitutive relation coupling `(u, v)` and rates
`(du_dt, dv_dt)` to partial derivatives of `complementaryEnergy P`. -/
def IsImplicitStrainRateRelation (P : RodMaterialConstants) (α_d β_d : ℝ)
    (u v du_dt dv_dt m n : Fin 3 → ℝ) : Prop :=
  (∀ k : Fin 3,
      u k + α_d * du_dt k =
        deriv (fun s : ℝ ↦ complementaryEnergy P (Function.update m k s) n) (m k)) ∧
    ∀ k : Fin 3,
      (v k - (![0, 0, 1] : Fin 3 → ℝ) k) + β_d * dv_dt k =
        deriv (fun s : ℝ ↦ complementaryEnergy P m (Function.update n k s)) (n k)

@[simp]
theorem isImplicitStrainRateRelation_iff (P : RodMaterialConstants) (α_d β_d : ℝ)
    (u v du_dt dv_dt m n : Fin 3 → ℝ) :
    IsImplicitStrainRateRelation P α_d β_d u v du_dt dv_dt m n ↔
      (∀ k : Fin 3,
          u k + α_d * du_dt k =
            deriv (fun s : ℝ ↦ complementaryEnergy P (Function.update m k s) n) (m k)) ∧
        ∀ k : Fin 3,
          (v k - (![0, 0, 1] : Fin 3 → ℝ) k) + β_d * dv_dt k =
            deriv (fun s : ℝ ↦ complementaryEnergy P m (Function.update n k s)) (n k) := by rfl

/-- Kelvin–Voigt viscoelastic constitutive relation coupling `(m, n)` to partial derivatives of
`storedEnergy P` plus linear viscous damping `(μ • du_dt, ν • dv_dt)`. -/
def IsKelvinVoigtRelation (P : RodMaterialConstants) (μ ν : ℝ)
    (u v du_dt dv_dt m n : Fin 3 → ℝ) : Prop :=
  (∀ k : Fin 3,
      m k = deriv (fun s : ℝ ↦ storedEnergy P (Function.update u k s) v) (u k) + μ * du_dt k) ∧
    ∀ k : Fin 3,
      n k = deriv (fun s : ℝ ↦ storedEnergy P u (Function.update v k s)) (v k) + ν * dv_dt k

@[simp]
theorem isKelvinVoigtRelation_iff (P : RodMaterialConstants) (μ ν : ℝ)
    (u v du_dt dv_dt m n : Fin 3 → ℝ) :
    IsKelvinVoigtRelation P μ ν u v du_dt dv_dt m n ↔
      (∀ k : Fin 3,
          m k =
            deriv (fun s : ℝ ↦ storedEnergy P (Function.update u k s) v) (u k) + μ * du_dt k) ∧
        ∀ k : Fin 3,
          n k =
            deriv (fun s : ℝ ↦ storedEnergy P u (Function.update v k s)) (v k) + ν * dv_dt k := by
  rfl

/-- Mechanical dissipation rate `μ ∑_k (∂_t u_k)² + ν ∑_k (∂_t v_k)²` of the Kelvin–Voigt
viscoelastic constitutive law. -/
def kelvinVoigtDissipationRate (μ ν : ℝ) (du_dt dv_dt : Fin 3 → ℝ) : ℝ :=
  μ * (∑ k : Fin 3, du_dt k ^ 2) + ν * (∑ k : Fin 3, dv_dt k ^ 2)

/-- Definitional formula for `kelvinVoigtDissipationRate`. -/
theorem kelvinVoigtDissipationRate_def (μ ν : ℝ) (du_dt dv_dt : Fin 3 → ℝ) :
    kelvinVoigtDissipationRate μ ν du_dt dv_dt =
      μ * (∑ k : Fin 3, du_dt k ^ 2) + ν * (∑ k : Fin 3, dv_dt k ^ 2) := by rfl

/-- Nonnegativity of `kelvinVoigtDissipationRate` for nonnegative viscosities `μ ≥ 0, ν ≥ 0`. -/
theorem kelvinVoigtDissipationRate_nonneg {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (du_dt dv_dt : Fin 3 → ℝ) : 0 ≤ kelvinVoigtDissipationRate μ ν du_dt dv_dt := by
  rw [kelvinVoigtDissipationRate_def]
  exact add_nonneg (mul_nonneg hμ (Finset.sum_nonneg fun k _ ↦ sq_nonneg (du_dt k)))
    (mul_nonneg hν (Finset.sum_nonneg fun k _ ↦ sq_nonneg (dv_dt k)))

/-- At zero strain rates (`du_dt = 0`, `dv_dt = 0`), the implicit strain-rate viscoelastic
relation reduces identically to the static forward constitutive law
`u = strainFromStressU P m n ∧ v = strainFromStressV P m n`. -/
theorem isImplicitStrainRateRelation_zero_rates_iff (P : RodMaterialConstants) (α_d β_d : ℝ)
    (u v m n : Fin 3 → ℝ) :
    IsImplicitStrainRateRelation P α_d β_d u v 0 0 m n ↔
      u = strainFromStressU P m n ∧ v = strainFromStressV P m n := by
  rw [isImplicitStrainRateRelation_iff]
  have hd_m : ∀ k : Fin 3,
      deriv (fun s : ℝ ↦ complementaryEnergy P (Function.update m k s) n) (m k) =
        strainFromStressU P m n k := fun k ↦ (hasDerivAt_complementaryEnergy_m P m n k).deriv
  have hd_n : ∀ k : Fin 3,
      deriv (fun s : ℝ ↦ complementaryEnergy P m (Function.update n k s)) (n k) =
        strainFromStressV P m n k - (![0, 0, 1] : Fin 3 → ℝ) k :=
    fun k ↦ (hasDerivAt_complementaryEnergy_n P m n k).deriv
  simp only [Pi.zero_apply, mul_zero, add_zero, hd_m, hd_n, sub_left_inj]
  exact ⟨fun ⟨hu, hv⟩ ↦ ⟨funext hu, funext hv⟩,
    fun ⟨hu, hv⟩ ↦ ⟨fun k ↦ congr_fun hu k, fun k ↦ congr_fun hv k⟩⟩

/-- Counterexample showing that the unshifted printed rate relation
`v + β_d * ∂_t v = ∂W*/∂n(m, n)` fails at zero strain rates on the unstressed static straight rod
(`u = 0, v = ![0, 0, 1], m = 0, n = 0`), whereas the shifted relation `IsImplicitStrainRateRelation`
holds. -/
theorem exists_printed_implicitdiss_counterexample (P : RodMaterialConstants)
    (α_d β_d : ℝ) :
    let cfg := straightRod 1 one_pos
    let eq := unstressedStraightRod 1 one_pos
    cfg.IsOrientationPreserving ∧
      IsStrainLimitedEquilibrium P cfg eq ∧
      IsImplicitStrainRateRelation P α_d β_d (cfg.strainU 0) (cfg.strainV 0) 0 0
        (eq.coupleComp 0) (eq.forceComp 0) ∧
      cfg.strainV 0 2 + β_d * 0 ≠
        deriv (fun s : ℝ ↦
          complementaryEnergy P (eq.coupleComp 0) (Function.update (eq.forceComp 0) 2 s))
          (eq.forceComp 0 2) := by
  dsimp only
  have hconst : IsStrainLimitedEquilibrium P (straightRod 1 one_pos)
      (unstressedStraightRod 1 one_pos) :=
    unstressedStraightRod_isStrainLimitedEquilibrium P 1 one_pos
  have hc0 : (unstressedStraightRod 1 one_pos).coupleComp 0 = 0 := by ext k; simp
  have hf0 : (unstressedStraightRod 1 one_pos).forceComp 0 = 0 := by ext k; simp
  have hhd : deriv (fun s : ℝ ↦ complementaryEnergy P 0 (Function.update (0 : Fin 3 → ℝ) 2 s)) 0 =
      0 := by
    have hderiv := (hasDerivAt_complementaryEnergy_n P 0 0 2).deriv
    simp only [Pi.zero_apply] at hderiv
    rw [hderiv]
    simp
  refine ⟨straightRod_isOrientationPreserving 1 one_pos, hconst, ?_, ?_⟩
  · rw [isImplicitStrainRateRelation_zero_rates_iff]
    exact (isStrainLimitedEquilibrium_iff P _ _).mp hconst 0
      ⟨le_rfl, by rw [straightRod_L]; exact zero_le_one⟩
  · rw [straightRod_strainV, hc0, hf0]
    simp only [Pi.zero_apply]
    rw [hhd]
    norm_num

/-- On the admissible strain domain `strainQuadForm P u v < 1`, at zero strain rates (`du_dt = 0`,
`dv_dt = 0`), the Kelvin–Voigt viscoelastic relation reduces identically to both the inverse
constitutive law `m = stressFromStrainM P u v ∧ n = stressFromStrainN P u v` and the forward law
`u = strainFromStressU P m n ∧ v = strainFromStressV P m n`. -/
theorem isKelvinVoigtRelation_zero_rates_iff (P : RodMaterialConstants) (μ ν : ℝ)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (m n : Fin 3 → ℝ) :
    (IsKelvinVoigtRelation P μ ν u v 0 0 m n ↔
        m = stressFromStrainM P u v ∧ n = stressFromStrainN P u v) ∧
      (IsKelvinVoigtRelation P μ ν u v 0 0 m n ↔
        u = strainFromStressU P m n ∧ v = strainFromStressV P m n) := by
  have hd_u : ∀ k : Fin 3,
      deriv (fun s : ℝ ↦ storedEnergy P (Function.update u k s) v) (u k) =
        stressFromStrainM P u v k := fun k ↦ (hasDerivAt_storedEnergy_u P hq k).deriv
  have hd_v : ∀ k : Fin 3,
      deriv (fun s : ℝ ↦ storedEnergy P u (Function.update v k s)) (v k) =
        stressFromStrainN P u v k := fun k ↦ (hasDerivAt_storedEnergy_v P hq k).deriv
  have hinv : IsKelvinVoigtRelation P μ ν u v 0 0 m n ↔
      m = stressFromStrainM P u v ∧ n = stressFromStrainN P u v := by
    rw [isKelvinVoigtRelation_iff]; simp only [Pi.zero_apply, mul_zero, add_zero, hd_u, hd_v]
    exact ⟨fun ⟨hm, hn⟩ ↦ ⟨funext hm, funext hn⟩,
      fun ⟨hm, hn⟩ ↦ ⟨fun k ↦ congr_fun hm k, fun k ↦ congr_fun hn k⟩⟩
  refine ⟨hinv, hinv.trans ⟨?_, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(strainFromStressU_stressFromStrain P hq).symm,
      (strainFromStressV_stressFromStrain P hq).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(stressFromStrainM_strainFromStress P m n).symm,
      (stressFromStrainN_strainFromStress P m n).symm⟩

/-- Strain-limiting Cosserat rod material constants for double-stranded DNA (dsDNA) in pN–nm units
(`γ = 1`, `γ α² = 185`, `γ β² = 447`, `γ η² = 1000`, `γ ι = -70`) for any exponent `p > 0` and
shearing parameter `ζ > 0`. -/
noncomputable def dsDNARod (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) : RodMaterialConstants :=
  { p := p, α := Real.sqrt 185, β := Real.sqrt 447, γ := 1, ζ := ζ, η := Real.sqrt 1000,
    ι := -70, hp := hp, hα := Real.sqrt_pos.mpr (by norm_num),
    hβ := Real.sqrt_pos.mpr (by norm_num), hγ := one_pos, hζ := hζ,
    hη := Real.sqrt_pos.mpr (by norm_num),
    hΔ := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 447), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000)]
      norm_num }

@[simp] theorem dsDNARod_p (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    (dsDNARod p ζ hp hζ).p = p := by rfl
@[simp] theorem dsDNARod_α (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    (dsDNARod p ζ hp hζ).α = Real.sqrt 185 := by rfl
@[simp] theorem dsDNARod_β (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    (dsDNARod p ζ hp hζ).β = Real.sqrt 447 := by rfl
@[simp] theorem dsDNARod_γ (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    (dsDNARod p ζ hp hζ).γ = 1 := by rfl
@[simp] theorem dsDNARod_ζ (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    (dsDNARod p ζ hp hζ).ζ = ζ := by rfl
@[simp] theorem dsDNARod_η (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    (dsDNARod p ζ hp hζ).η = Real.sqrt 1000 := by rfl
@[simp] theorem dsDNARod_ι (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    (dsDNARod p ζ hp hζ).ι = -70 := by rfl

/-- Exact small-strain bending, twisting, extensional, and twist-stretch moduli of `dsDNARod`,
together with 1D orientation preservation (`1 + ι² / β² < η²`) and chiral Poynting elongation under
any positive twisting couple `M₃ > 0`. -/
theorem dsDNARod_properties (p ζ : ℝ) (hp : 0 < p) (hζ : 0 < ζ) :
    let P := dsDNARod p ζ hp hζ
    P.γ * P.α ^ 2 = 185 ∧ P.γ * P.β ^ 2 = 447 ∧ P.γ * P.η ^ 2 = 1000 ∧ P.γ * P.ι = -70 ∧
      1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 ∧
      (∀ {cfg : RodConfiguration} {eq : RodEquilibrium cfg},
        IsStrainLimitedEquilibrium P cfg eq → cfg.IsOrientationPreserving) ∧
      ∀ (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ : ℝ)
        {M₃ : ℝ}, 0 < M₃ →
        let cfg := pureTwistCoupleConfig P 1 one_pos g hg r₀ θ₀ ψ₀ M₃
        1 < pureCoupleDilatationV3 P M₃ ∧ cfg.IsOrientationPreserving ∧
          1 < ∫ s in (0 : ℝ)..1, ‖deriv cfg.r s‖ := by
  dsimp only
  let P := dsDNARod p ζ hp hζ
  have hα2 : P.α ^ 2 = 185 := Real.sq_sqrt (by norm_num)
  have hβ2 : P.β ^ 2 = 447 := Real.sq_sqrt (by norm_num)
  have hη2 : P.η ^ 2 = 1000 := Real.sq_sqrt (by norm_num)
  have hcrit : 1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 := by rw [dsDNARod_ι, hβ2, hη2]; norm_num
  refine ⟨by rw [dsDNARod_γ, hα2]; ring, by rw [dsDNARod_γ, hβ2]; ring,
    by rw [dsDNARod_γ, hη2]; ring, by rw [dsDNARod_γ, dsDNARod_ι]; ring, hcrit,
    fun hconst ↦ hconst.isOrientationPreserving hcrit, fun g hg r₀ θ₀ ψ₀ M₃ hM₃ ↦ ?_⟩
  exact pureTwistCoupleConfig_poynting_elongation P rfl g hg r₀ θ₀ ψ₀ M₃
    (by rw [dsDNARod_ι]; linarith)

end Papers.arxiv_2205_10875
