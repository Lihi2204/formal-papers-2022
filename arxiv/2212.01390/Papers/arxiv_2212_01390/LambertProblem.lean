module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Pasiecznik, Simone Servadio, Richard
   Linares, "A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials",
   arXiv:2212.01390, https://arxiv.org/abs/2212.01390. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2212_01390.TwoBodyKoopman

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Single- and Multiple-Revolution Lambert's Problem, Specific Energy, and Curtis Benchmark

Formalizes Sections 4 and 5 of Pasiecznik, Servadio, and Linares (*A Lambert's Problem Solution via
the Koopman Operator with Orthogonal Polynomials*, `arXiv:2212.01390`):
1. True anomaly deviation $\Delta\theta = \arccos\left(\frac{\mathbf{r}_0 \cdot \mathbf{r}_f}
   {\|\mathbf{r}_0\|\,\|\mathbf{r}_f\|}\right)$ (Eq. (26)) and multi-revolution transfer angle
   $\Delta\theta_N = \Delta\theta + 2\pi N$ (Section 5.1), including $[0, \pi]$ and
   $[2\pi N, (2N+1)\pi]$ bounds, cosine invariance, and strict monotonicity in $N$.
2. Semi-major axis
   $a = \left(\frac{2}{\|\mathbf{r}_0\|} - \frac{\|\mathbf{v}_0\|^2}{\mu}\right)^{-1}$ (Eq. (28)),
   specific orbital energy $E = -\frac{\mu}{2a}$ (Eq. (27)), Keplerian orbital period
   $T = 2\pi\sqrt{a^3/\mu}$, exact vis-viva equivalence
   $E = \frac{\|\mathbf{v}_0\|^2}{2} - \frac{\mu}{\|\mathbf{r}_0\|}$, elliptical orbit criterion
   $E < 0 \iff a > 0 \iff \|\mathbf{v}_0\|^2 < 2\mu/\|\mathbf{r}_0\|$, and conservation of
   specific energy along two-body Cartesian trajectories.
3. Single- and multi-revolution Lambert boundary-value formulations, the Koopman true-anomaly
   radial matching condition at $\Delta\theta_N$, the minimum-energy ellipse bound
   $a \ge \frac{\|\mathbf{r}_0\| + \|\mathbf{r}_f\| + \|\mathbf{r}_f - \mathbf{r}_0\|}{4}$ proved
   from `TauCeti.rungeLenz`, focus sharpness, and circular non-vacuity witnesses.
4. Concrete instantiation on Curtis Example 5.2 ($\mathbf{r}_0 = [5000, 10000, 2100]$,
   $\mathbf{r}_f = [-14600, 2500, 7000]$, $\Delta t = 3600\text{ s}$), proving obtuse transfer
   geometry ($\Delta\theta > \pi/2$), $12327 < a_{\min} < 12328\text{ km}$, and
   $-16.2 < E_{\min} < -16.1\text{ kJ/kg}$.

## Main declarations

- `Papers.arxiv_2212_01390.cos_trueAnomalyDeviation`,
  `Papers.arxiv_2212_01390.cos_multiRevTransferAngle`,
  `Papers.arxiv_2212_01390.multiRevTransferAngle_bounds`,
  `Papers.arxiv_2212_01390.multiRevTransferAngle_strictMono`,
  `Papers.arxiv_2212_01390.trueAnomalyDeviation_gt_half_pi_of_inner_neg`.
- `Papers.arxiv_2212_01390.specificEnergy_eq_visVivaEnergy`,
  `Papers.arxiv_2212_01390.specificEnergy_neg_iff_elliptic`,
  `Papers.arxiv_2212_01390.visVivaEnergy_const_of_isTwoBodyCartesianOrbit`,
  `Papers.arxiv_2212_01390.orbitalPeriod_pos`,
  `Papers.arxiv_2212_01390.orbitalPeriod_sq`,
  `Papers.arxiv_2212_01390.orbitalPeriod_strictMono`.
- `Papers.arxiv_2212_01390.IsLambertTransferVelocity`,
  `Papers.arxiv_2212_01390.IsKoopmanMultiRevTransfer`,
  `Papers.arxiv_2212_01390.visVivaEnergy_terminal_eq_specificEnergy_of_isLambertTransferVelocity`,
  `Papers.arxiv_2212_01390.minEnergySemiMajorAxis_le_of_ellipse`,
  `Papers.arxiv_2212_01390.minSpecificEnergy_le_of_ellipse`,
  `Papers.arxiv_2212_01390.minEnergySemiMajorAxis_le_of_isLambertTransferVelocity`,
  `Papers.arxiv_2212_01390.minSpecificEnergy_le_of_isLambertTransferVelocity`,
  `Papers.arxiv_2212_01390.exists_minEnergy_ellipse_focus`,
  `Papers.arxiv_2212_01390.isKoopmanMultiRevTransfer_iff_zero`,
  `Papers.arxiv_2212_01390.isKoopmanMultiRevTransfer_of_isSphericalJ2HamiltonTraj_zero`,
  `Papers.arxiv_2212_01390.lambertTransfer_circular_witness`,
  `Papers.arxiv_2212_01390.koopmanMultiRevTransfer_circular_witness`.
- `Papers.arxiv_2212_01390.curtisR0`, `Papers.arxiv_2212_01390.curtisRf`,
  `Papers.arxiv_2212_01390.curtisTof`, `Papers.arxiv_2212_01390.curtisMu`,
  `Papers.arxiv_2212_01390.curtis_trueAnomalyDeviation_gt_half_pi`,
  `Papers.arxiv_2212_01390.curtis_minEnergySemiMajorAxis_bounds`,
  `Papers.arxiv_2212_01390.curtis_minSpecificEnergy_bounds`.

## Source correspondence

- `main.tex` (Sections 4 and 5, Eqs. (26)–(28)):
  - Eq. (26) & Section 5.1 (line 463): `cos_trueAnomalyDeviation`,
    `cos_multiRevTransferAngle`, `multiRevTransferAngle_bounds`, `multiRevTransferAngle_strictMono`,
    `isKoopmanMultiRevTransfer_iff_zero`,
    `isKoopmanMultiRevTransfer_of_isSphericalJ2HamiltonTraj_zero`.
  - Eqs. (27)–(28) & elliptical criterion (line 387): `specificEnergy_eq_visVivaEnergy`,
    `specificEnergy_neg_iff_elliptic`, `visVivaEnergy_const_of_isTwoBodyCartesianOrbit`,
    `orbitalPeriod_pos`, `orbitalPeriod_sq`, `orbitalPeriod_strictMono`.
  - Minimum-energy transfer & Curtis Example 5.2 (Section 4.1, lines 334–336, 387):
    `minEnergySemiMajorAxis_le_of_ellipse`, `minSpecificEnergy_le_of_ellipse`,
    `minEnergySemiMajorAxis_le_of_isLambertTransferVelocity`,
    `minSpecificEnergy_le_of_isLambertTransferVelocity`, `exists_minEnergy_ellipse_focus`,
    `curtisR0`, `curtisRf`, `curtis_minEnergySemiMajorAxis_bounds`,
    `curtis_minSpecificEnergy_bounds`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_01390

/-! ### 1. True Anomaly Deviation and Multi-Revolution Transfer Angles -/

/-- `0 ≤ Δθ` for all `r₀, r_f`. -/
theorem trueAnomalyDeviation_nonneg (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ trueAnomalyDeviation r₀ rf :=
  Real.arccos_nonneg _

/-- `Δθ ≤ π` for all `r₀, r_f`. -/
theorem trueAnomalyDeviation_le_pi (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    trueAnomalyDeviation r₀ rf ≤ Real.pi :=
  Real.arccos_le_pi _

private lemma inner_div_norm_mul_norm_mem_Icc (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ r₀ rf / (‖r₀‖ * ‖rf‖) ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases h0 : ‖r₀‖ * ‖rf‖ = 0
  · rw [h0, div_zero]
    exact ⟨by norm_num, by norm_num⟩
  · have hcs : |inner ℝ r₀ rf| ≤ ‖r₀‖ * ‖rf‖ := abs_real_inner_le_norm r₀ rf
    have hpos : 0 < ‖r₀‖ * ‖rf‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg r₀) (norm_nonneg rf)) (Ne.symm h0)
    rw [abs_le] at hcs
    exact ⟨(le_div_iff₀' hpos).mpr (by linarith [hcs.1]), (div_le_one hpos).mpr hcs.2⟩

/-- Cosine of the true anomaly deviation recovers the normalized inner product
`cos(Δθ) = (r₀ · r_f) / (‖r₀‖ ‖r_f‖)`. -/
theorem cos_trueAnomalyDeviation (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    Real.cos (trueAnomalyDeviation r₀ rf) = inner ℝ r₀ rf / (‖r₀‖ * ‖rf‖) := by
  have hmem := inner_div_norm_mul_norm_mem_Icc r₀ rf
  exact Real.cos_arccos hmem.1 hmem.2

/-- Cosine invariance under adding `2π N` complete revolutions:
`cos(Δθ + 2π N) = cos(Δθ) = (r₀ · r_f) / (‖r₀‖ ‖r_f‖)`. -/
theorem cos_multiRevTransferAngle (r₀ rf : EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    Real.cos (multiRevTransferAngle r₀ rf N) = inner ℝ r₀ rf / (‖r₀‖ * ‖rf‖) := by
  rw [multiRevTransferAngle_def]
  have hper : Real.cos (trueAnomalyDeviation r₀ rf + 2 * Real.pi * (N : ℝ)) =
      Real.cos (trueAnomalyDeviation r₀ rf) := by
    have h1 : trueAnomalyDeviation r₀ rf + 2 * Real.pi * (N : ℝ) =
        trueAnomalyDeviation r₀ rf + (N : ℝ) * (2 * Real.pi) := by ring
    rw [h1]
    exact Real.cos_add_nat_mul_two_pi (trueAnomalyDeviation r₀ rf) N
  rw [hper, cos_trueAnomalyDeviation]

/-- Enclosure `2π N ≤ Δθ_N ≤ 2π N + π` of the `N`-revolution transfer angle. -/
theorem multiRevTransferAngle_bounds (r₀ rf : EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    2 * Real.pi * (N : ℝ) ≤ multiRevTransferAngle r₀ rf N ∧
      multiRevTransferAngle r₀ rf N ≤ 2 * Real.pi * (N : ℝ) + Real.pi := by
  rw [multiRevTransferAngle_def]
  have h0 := trueAnomalyDeviation_nonneg r₀ rf
  have hpi := trueAnomalyDeviation_le_pi r₀ rf
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of the multi-revolution transfer angle `N ↦ Δθ + 2π N`. -/
theorem multiRevTransferAngle_strictMono (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    StrictMono (multiRevTransferAngle r₀ rf) := by
  intro N₁ N₂ hN
  simp only [multiRevTransferAngle_def]
  have hcast : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hN
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

/-- Obtuse transfer geometry: whenever `r₀ ≠ 0`, `r_f ≠ 0`, and `r₀ · r_f < 0`, the true anomaly
deviation satisfies `π / 2 < Δθ`. -/
theorem trueAnomalyDeviation_gt_half_pi_of_inner_neg {r₀ rf : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : r₀ ≠ 0) (hrf : rf ≠ 0) (hinner : inner ℝ r₀ rf < 0) :
    Real.pi / 2 < trueAnomalyDeviation r₀ rf := by
  have hden : 0 < ‖r₀‖ * ‖rf‖ := mul_pos (norm_pos_iff.mpr hr₀) (norm_pos_iff.mpr hrf)
  have hneg : inner ℝ r₀ rf / (‖r₀‖ * ‖rf‖) < 0 := div_neg_of_neg_of_pos hinner hden
  rw [trueAnomalyDeviation_def]
  exact Real.pi_div_two_lt_arccos.mpr hneg

/-! ### 2. Semi-Major Axis, Specific Energy, Orbital Period, and Conservation Laws -/

/-- **Vis-viva identity**: whenever `μ ≠ 0` and `r₀ ≠ 0`, the semi-major-axis energy formula
`E = -μ / (2 a)` equals `‖v₀‖² / 2 - μ / ‖r₀‖`. -/
theorem specificEnergy_eq_visVivaEnergy {μ : ℝ} (hμ : μ ≠ 0) {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : r₀ ≠ 0) :
    specificEnergy μ r₀ v₀ = visVivaEnergy μ r₀ v₀ := by
  have hr_ne : ‖r₀‖ ≠ 0 := norm_ne_zero_iff.mpr hr₀
  rw [specificEnergy_def, semiMajorAxis_def, visVivaEnergy_def]
  field_simp [hμ, hr_ne]
  ring

/-- **Elliptical orbit criterion (Section 4.1, line 387)**: for `0 < μ` and `r₀ ≠ 0`, negative
specific energy characterizes positive semi-major axis and sub-escape velocity
`‖v₀‖² < 2 μ / ‖r₀‖`. -/
theorem specificEnergy_neg_iff_elliptic {μ : ℝ} (hμ : 0 < μ) {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : r₀ ≠ 0) :
    specificEnergy μ r₀ v₀ < 0 ↔
      0 < semiMajorAxis μ r₀ v₀ ∧ ‖v₀‖ ^ 2 < 2 * μ / ‖r₀‖ := by
  have hr_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀
  constructor
  · intro hE
    rw [specificEnergy_eq_visVivaEnergy hμ.ne' hr₀, visVivaEnergy_def] at hE
    have hv : ‖v₀‖ ^ 2 < 2 * μ / ‖r₀‖ := by
      rw [lt_div_iff₀ hr_pos]
      have h1 : ‖v₀‖ ^ 2 / 2 < μ / ‖r₀‖ := sub_neg.mp hE
      rw [div_lt_div_iff₀ (by norm_num) hr_pos] at h1
      linarith
    have ha : 0 < semiMajorAxis μ r₀ v₀ := by
      rw [semiMajorAxis_def, one_div_pos, sub_pos, div_lt_div_iff₀ hμ hr_pos]
      rw [lt_div_iff₀ hr_pos] at hv
      linarith
    exact ⟨ha, hv⟩
  · rintro ⟨ha, _⟩
    rw [specificEnergy_def]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hμ) (mul_pos (by norm_num) ha)

/-- Positivity of the Keplerian orbital period `T = 2π √(a³ / μ)` for `0 < μ` and `0 < a`. -/
theorem orbitalPeriod_pos {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) : 0 < orbitalPeriod μ a := by
  rw [orbitalPeriod_def]
  positivity

/-- Kepler's third-law squared period relation `T² = 4π² a³ / μ` for `0 ≤ μ` and `0 ≤ a`. -/
theorem orbitalPeriod_sq {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a) :
    orbitalPeriod μ a ^ 2 = 4 * Real.pi ^ 2 * a ^ 3 / μ := by
  rw [orbitalPeriod_def, mul_pow, Real.sq_sqrt (div_nonneg (pow_nonneg ha 3) hμ)]
  ring

/-- Strict monotonicity of the Keplerian orbital period `a ↦ 2π √(a³ / μ)` on `[0, ∞)`. -/
theorem orbitalPeriod_strictMono {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (orbitalPeriod μ) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have ha₁_nonneg : 0 ≤ a₁ := ha₁
  have hpow : a₁ ^ 3 < a₂ ^ 3 := pow_lt_pow_left₀ hlt ha₁_nonneg (by norm_num)
  have hdiv : a₁ ^ 3 / μ < a₂ ^ 3 / μ := div_lt_div_of_pos_right hpow hμ
  have hsqrt : Real.sqrt (a₁ ^ 3 / μ) < Real.sqrt (a₂ ^ 3 / μ) :=
    Real.sqrt_lt_sqrt (div_nonneg (pow_nonneg ha₁_nonneg 3) hμ.le) hdiv
  rw [orbitalPeriod_def, orbitalPeriod_def]
  exact mul_lt_mul_of_pos_left hsqrt (by positivity)

/-- **Conservation of specific orbital energy** along any two-body Cartesian trajectory:
`‖v(t)‖² / 2 - μ / ‖r(t)‖ = ‖v(0)‖² / 2 - μ / ‖r(0)‖` for all `t : ℝ`. -/
theorem visVivaEnergy_const_of_isTwoBodyCartesianOrbit {μ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (horb : IsTwoBodyCartesianOrbit μ r v) (t : ℝ) :
    visVivaEnergy μ (r t) (v t) = visVivaEnergy μ (r 0) (v 0) := by
  let E : ℝ → ℝ := fun s ↦ visVivaEnergy μ (r s) (v s)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E 0 s := by
    intro s
    obtain ⟨hrs_ne, hdr, hdv⟩ := horb s
    have hnr : ‖r s‖ ≠ 0 := norm_ne_zero_iff.mpr hrs_ne
    have hnorm_sq : HasDerivAt (fun u : ℝ ↦ ‖r u‖ ^ 2) (2 * inner ℝ (r s) (v s)) s := by
      simpa [real_inner_comm] using hdr.norm_sq
    have hnorm : HasDerivAt (fun u : ℝ ↦ ‖r u‖) (inner ℝ (r s) (v s) / ‖r s‖) s := by
      have h1 := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnr)).comp s hnorm_sq
      have hfun : (Real.sqrt ∘ fun u : ℝ ↦ ‖r u‖ ^ 2) = fun u : ℝ ↦ ‖r u‖ := by
        ext u; exact Real.sqrt_sq (norm_nonneg (r u))
      rw [hfun, Real.sqrt_sq (norm_nonneg (r s))] at h1
      convert h1 using 1
      field_simp [hnr]
    have hkin : HasDerivAt (fun u : ℝ ↦ ‖v u‖ ^ 2 / 2)
        (inner ℝ (v s) (-(μ / ‖r s‖ ^ 3) • r s)) s := by
      have h1 := hdv.norm_sq.div_const (2 : ℝ)
      convert h1 using 1
      rw [real_inner_comm]
      ring
    have hpot : HasDerivAt (fun u : ℝ ↦ μ / ‖r u‖)
        (-μ * (inner ℝ (r s) (v s) / ‖r s‖) / ‖r s‖ ^ 2) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ μ / ‖r u‖)
          (μ * (-(inner ℝ (r s) (v s) / ‖r s‖) / ‖r s‖ ^ 2)) s := by
        simpa only [div_eq_mul_inv, Pi.inv_apply] using (hnorm.inv hnr).const_mul μ
      convert h1 using 1
      ring
    have hsub : HasDerivAt E
        (inner ℝ (v s) (-(μ / ‖r s‖ ^ 3) • r s) -
          (-μ * (inner ℝ (r s) (v s) / ‖r s‖) / ‖r s‖ ^ 2)) s :=
      hkin.sub hpot
    convert hsub using 1
    rw [inner_smul_right, real_inner_comm (v s) (r s)]
    field_simp [hnr]
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
    (fun s ↦ (hE_deriv s).deriv) t 0

/-! ### 3. Lambert Boundary Value Problem and Minimum-Energy Transfer Bound -/

/-- Exact Cartesian boundary-value condition for Lambert's problem: an initial velocity `v₀`
generates a two-body trajectory departing `r₀` at `t = 0` and arriving at `r_f` at `t = Δt`. -/
def IsLambertTransferVelocity (μ : ℝ) (r₀ rf : EuclideanSpace ℝ (Fin 3)) (Δt : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (r v : ℝ → EuclideanSpace ℝ (Fin 3)),
    IsTwoBodyCartesianOrbit μ r v ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r Δt = rf

/-- Koopman multi-revolution radial transfer condition: propagating `q₀` through true anomaly
`Δθ_N = Δθ + 2π N` under `unperturbedOrbitalFlow` matches the initial position `r₀` and the
target orbital radius `‖r_f‖`. -/
def IsKoopmanMultiRevTransfer (μ Rₑ : ℝ) (q₀ : SphericalState)
    (r₀ rf : EuclideanSpace ℝ (Fin 3)) (N : ℕ) : Prop :=
  let y := unperturbedOrbitalFlow (multiRevTransferAngle r₀ rf N) (toArnasLinares μ Rₑ q₀)
  sphericalPos q₀ = r₀ ∧ ‖rf‖ = Rₑ / (y.kappa * (y.lamElem + y.kappa))

/-- **Terminal vis-viva energy conservation for Lambert transfers**: any witnessing two-body
trajectory for `IsLambertTransferVelocity μ r₀ rf Δt v₀` arrives at `rf` with vis-viva energy
equal to the initial specific orbital energy `specificEnergy μ r₀ v₀`. -/
theorem visVivaEnergy_terminal_eq_specificEnergy_of_isLambertTransferVelocity
    {μ : ℝ} (hμ : μ ≠ 0) {r₀ rf : EuclideanSpace ℝ (Fin 3)} {Δt : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hlam : IsLambertTransferVelocity μ r₀ rf Δt v₀) :
    ∃ r v : ℝ → EuclideanSpace ℝ (Fin 3),
      IsTwoBodyCartesianOrbit μ r v ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r Δt = rf ∧
        visVivaEnergy μ rf (v Δt) = specificEnergy μ r₀ v₀ := by
  obtain ⟨r, v, horb, hr₀_eq, hv₀_eq, hrf_eq⟩ := hlam
  have hr₀_ne : r₀ ≠ 0 := hr₀_eq ▸ (horb 0).1
  refine ⟨r, v, horb, hr₀_eq, hv₀_eq, hrf_eq, ?_⟩
  rw [← hrf_eq, visVivaEnergy_const_of_isTwoBodyCartesianOrbit horb Δt, hr₀_eq, hv₀_eq,
    specificEnergy_eq_visVivaEnergy hμ hr₀_ne]

/-- **Minimum-energy semi-major axis bound**: for any elliptical orbit with semi-major axis `a`
and second focus `F₂` passing through `r₀` and `r_f` (so `‖r₀‖ + ‖r₀ - F₂‖ = 2a` and
`‖r_f‖ + ‖r_f - F₂‖ = 2a`), `minEnergySemiMajorAxis r₀ rf ≤ a`. -/
theorem minEnergySemiMajorAxis_le_of_ellipse {r₀ rf F₂ : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hf₁ : ‖r₀‖ + ‖r₀ - F₂‖ = 2 * a) (hf₂ : ‖rf‖ + ‖rf - F₂‖ = 2 * a) :
    minEnergySemiMajorAxis r₀ rf ≤ a := by
  have htri : ‖rf - r₀‖ ≤ ‖r₀ - F₂‖ + ‖rf - F₂‖ := by
    have heq : rf - r₀ = (rf - F₂) - (r₀ - F₂) := by abel
    rw [heq]
    calc
      ‖(rf - F₂) - (r₀ - F₂)‖ ≤ ‖rf - F₂‖ + ‖r₀ - F₂‖ := norm_sub_le _ _
      _ = ‖r₀ - F₂‖ + ‖rf - F₂‖ := add_comm _ _
  rw [minEnergySemiMajorAxis_def]
  linarith

/-- **Minimum specific energy bound**: under `0 < μ` and `0 < minEnergySemiMajorAxis r₀ rf`,
every elliptical transfer orbit passing through `r₀` and `r_f` has specific energy at least
`minSpecificEnergy μ r₀ rf`. -/
theorem minSpecificEnergy_le_of_ellipse {μ : ℝ} (hμ : 0 < μ)
    {r₀ rf F₂ : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hmin_pos : 0 < minEnergySemiMajorAxis r₀ rf)
    (hf₁ : ‖r₀‖ + ‖r₀ - F₂‖ = 2 * a) (hf₂ : ‖rf‖ + ‖rf - F₂‖ = 2 * a) :
    minSpecificEnergy μ r₀ rf ≤ -μ / (2 * a) := by
  have ha_ge : minEnergySemiMajorAxis r₀ rf ≤ a := minEnergySemiMajorAxis_le_of_ellipse hf₁ hf₂
  have ha_pos : 0 < a := lt_of_lt_of_le hmin_pos ha_ge
  rw [minSpecificEnergy_def]
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hμ.le (mul_pos (by norm_num) hmin_pos)
    (mul_le_mul_of_nonneg_left ha_ge (by norm_num))

private lemma exists_ellipse_focus_of_isLambertTransferVelocity {μ : ℝ} (hμ : 0 < μ)
    {r₀ rf : EuclideanSpace ℝ (Fin 3)} (hr₀ : r₀ ≠ 0) {Δt : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hlam : IsLambertTransferVelocity μ r₀ rf Δt v₀)
    (hell : specificEnergy μ r₀ v₀ < 0) :
    ∃ F₂ : EuclideanSpace ℝ (Fin 3),
      ‖r₀‖ + ‖r₀ - F₂‖ = 2 * semiMajorAxis μ r₀ v₀ ∧
        ‖rf‖ + ‖rf - F₂‖ = 2 * semiMajorAxis μ r₀ v₀ := by
  obtain ⟨r, v, horb, hr₀_eq, hv₀_eq, hrf_eq⟩ := hlam
  obtain ⟨ha_pos, _⟩ := (specificEnergy_neg_iff_elliptic hμ hr₀).mp hell
  let a : ℝ := semiMajorAxis μ r₀ v₀
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let A : EuclideanSpace ℝ (Fin 3) := TauCeti.rungeLenz 1 μ (r₀, v₀)
  let F₂ : EuclideanSpace ℝ (Fin 3) := -(2 * a / μ) • A
  have hH_const : ∀ t : ℝ,
      TauCeti.centralForceHamiltonian 1 (fun u ↦ -μ / u) (r t, v t) = -μ / (2 * a) := by
    intro t
    rw [TauCeti.centralForceHamiltonian_apply, mul_one, neg_div, ← sub_eq_add_neg]
    change visVivaEnergy μ (r t) (v t) = -μ / (2 * a)
    rw [visVivaEnergy_const_of_isTwoBodyCartesianOrbit horb t, hr₀_eq, hv₀_eq,
      ← specificEnergy_eq_visVivaEnergy hμ.ne' hr₀, specificEnergy_def]
  have hA_const : ∀ t : ℝ, TauCeti.rungeLenz 1 μ (r t, v t) = A := by
    intro t
    rw [rungeLenz_const_of_isTwoBodyCartesianOrbit horb t, hr₀_eq, hv₀_eq]
  have hfocal : ∀ t : ℝ, ‖r t‖ + ‖r t - F₂‖ = 2 * a := by
    intro t
    have hrt_ne : r t ≠ 0 := (horb t).1
    have hH_t := hH_const t
    have hH_neg : TauCeti.centralForceHamiltonian 1 (fun u ↦ -μ / u) (r t, v t) < 0 := by
      rw [hH_t]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hμ) (mul_pos (by norm_num) ha_pos)
    have hr_le : ‖r t‖ ≤ 2 * a := by
      have hle := TauCeti.norm_fst_le_div_neg_centralForceHamiltonian (m := 1) (κ := μ)
        (by norm_num) hH_neg
      rw [hH_t] at hle
      have hdiv : μ / -(-μ / (2 * a)) = 2 * a := by
        field_simp [hμ.ne', ha_ne]
      rwa [hdiv] at hle
    have hinner_A : inner ℝ A (r t) =
        ‖r t‖ ^ 2 * ‖v t‖ ^ 2 - inner ℝ (r t) (v t) ^ 2 - μ * ‖r t‖ := by
      have h1 := TauCeti.inner_rungeLenz_fst (V := EuclideanSpace ℝ (Fin 3)) 1 μ (r t, v t)
      rw [hA_const t, one_mul] at h1
      exact h1
    have hnorm_A_sq : ‖A‖ ^ 2 =
        μ ^ 2 - (μ / a) * (‖r t‖ ^ 2 * ‖v t‖ ^ 2 - inner ℝ (r t) (v t) ^ 2) := by
      have h1 := TauCeti.norm_rungeLenz_sq (V := EuclideanSpace ℝ (Fin 3))
        one_ne_zero μ hrt_ne (x := (r t, v t))
      rw [hA_const t, hH_t, one_mul] at h1
      rw [h1]
      field_simp [ha_ne]
      ring
    have hsq : ‖r t - F₂‖ ^ 2 = (2 * a - ‖r t‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_self_eq_norm_sq (r t), real_inner_self_eq_norm_sq F₂]
      have hinner_F2 : inner ℝ F₂ (r t) = -(2 * a / μ) * inner ℝ A (r t) := by
        simp only [F₂, real_inner_smul_left]
      have hinner_F2' : inner ℝ (r t) F₂ = -(2 * a / μ) * inner ℝ A (r t) := by
        rw [real_inner_comm]
        exact hinner_F2
      have hnorm_F2 : ‖F₂‖ ^ 2 = (2 * a / μ) ^ 2 * ‖A‖ ^ 2 := by
        simp only [F₂, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq]
      rw [hinner_F2, hinner_F2', hnorm_F2, hinner_A, hnorm_A_sq]
      field_simp [hμ.ne', ha_ne]
      ring
    have hdiff : ‖r t - F₂‖ = 2 * a - ‖r t‖ :=
      (sq_eq_sq₀ (norm_nonneg (r t - F₂)) (sub_nonneg.mpr hr_le)).mp hsq
    linarith
  refine ⟨F₂, ?_, ?_⟩
  · simpa [a, hr₀_eq] using hfocal 0
  · simpa [a, hrf_eq] using hfocal Δt

/-- **Minimum-energy semi-major axis bound for Lambert transfer velocities**: every elliptical
two-body Lambert transfer connecting `r₀` and `r_f` satisfies `a_min ≤ a`. -/
theorem minEnergySemiMajorAxis_le_of_isLambertTransferVelocity {μ : ℝ} (hμ : 0 < μ)
    {r₀ rf : EuclideanSpace ℝ (Fin 3)} (hr₀ : r₀ ≠ 0) (_hrf : rf ≠ 0) {Δt : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hlam : IsLambertTransferVelocity μ r₀ rf Δt v₀)
    (hell : specificEnergy μ r₀ v₀ < 0) :
    minEnergySemiMajorAxis r₀ rf ≤ semiMajorAxis μ r₀ v₀ := by
  obtain ⟨F₂, hf₁, hf₂⟩ := exists_ellipse_focus_of_isLambertTransferVelocity hμ hr₀ hlam hell
  exact minEnergySemiMajorAxis_le_of_ellipse hf₁ hf₂

/-- **Minimum specific energy bound for Lambert transfer velocities**: every elliptical two-body
Lambert transfer connecting `r₀` and `r_f` satisfies `E_min ≤ E`. -/
theorem minSpecificEnergy_le_of_isLambertTransferVelocity {μ : ℝ} (hμ : 0 < μ)
    {r₀ rf : EuclideanSpace ℝ (Fin 3)} (hr₀ : r₀ ≠ 0) (_hrf : rf ≠ 0) {Δt : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hlam : IsLambertTransferVelocity μ r₀ rf Δt v₀)
    (hell : specificEnergy μ r₀ v₀ < 0) :
    minSpecificEnergy μ r₀ rf ≤ specificEnergy μ r₀ v₀ := by
  obtain ⟨F₂, hf₁, hf₂⟩ := exists_ellipse_focus_of_isLambertTransferVelocity hμ hr₀ hlam hell
  have hmin_pos : 0 < minEnergySemiMajorAxis r₀ rf := by
    rw [minEnergySemiMajorAxis_def]
    have hr₀_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀
    linarith [norm_nonneg rf, norm_nonneg (rf - r₀)]
  rw [specificEnergy_def]
  exact minSpecificEnergy_le_of_ellipse hμ hmin_pos hf₁ hf₂

/-- **Sharpness of the minimum-energy ellipse bound**: for any endpoints `r₀, r_f ∈ ℝ³`, there
exists a second focus `F₂` realizing the minimum-energy ellipse
`‖r₀‖ + ‖r₀ - F₂‖ = 2 a_min` and `‖r_f‖ + ‖r_f - F₂‖ = 2 a_min`. -/
theorem exists_minEnergy_ellipse_focus (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    ∃ F₂ : EuclideanSpace ℝ (Fin 3),
      ‖r₀‖ + ‖r₀ - F₂‖ = 2 * minEnergySemiMajorAxis r₀ rf ∧
        ‖rf‖ + ‖rf - F₂‖ = 2 * minEnergySemiMajorAxis r₀ rf := by
  by_cases h_eq : rf = r₀
  · refine ⟨r₀, ?_, ?_⟩
    · rw [sub_self, norm_zero, add_zero, h_eq, minEnergySemiMajorAxis_def, sub_self, norm_zero]
      ring
    · rw [h_eq, sub_self, norm_zero, add_zero, minEnergySemiMajorAxis_def, sub_self, norm_zero]
      ring
  · have hc_pos : 0 < ‖rf - r₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)
    let t : ℝ := (‖rf‖ + ‖rf - r₀‖ - ‖r₀‖) / (2 * ‖rf - r₀‖)
    let F₂ : EuclideanSpace ℝ (Fin 3) := r₀ + t • (rf - r₀)
    have ht_nonneg : 0 ≤ t := by
      have htri : ‖r₀‖ ≤ ‖rf‖ + ‖rf - r₀‖ := by
        calc
          ‖r₀‖ = ‖rf - (rf - r₀)‖ := by abel_nf
          _ ≤ ‖rf‖ + ‖rf - r₀‖ := norm_sub_le _ _
      exact div_nonneg (sub_nonneg.mpr htri) (by positivity)
    have h1_sub_t_nonneg : 0 ≤ 1 - t := by
      have htri : ‖rf‖ ≤ ‖r₀‖ + ‖rf - r₀‖ := by
        calc
          ‖rf‖ = ‖r₀ + (rf - r₀)‖ := by abel_nf
          _ ≤ ‖r₀‖ + ‖rf - r₀‖ := norm_add_le _ _
      have ht_le_one : t ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hnorm₁ : ‖r₀ - F₂‖ = (‖rf‖ + ‖rf - r₀‖ - ‖r₀‖) / 2 := by
      have hsub : r₀ - F₂ = (-t) • (rf - r₀) := by
        simp only [F₂, neg_smul]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht_nonneg]
      dsimp only [t]
      field_simp [hc_pos.ne']
    have hnorm₂ : ‖rf - F₂‖ = (‖r₀‖ + ‖rf - r₀‖ - ‖rf‖) / 2 := by
      have hsub : rf - F₂ = (1 - t) • (rf - r₀) := by
        simp only [F₂, sub_smul, one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_sub_t_nonneg]
      dsimp only [t]
      field_simp [hc_pos.ne']
      ring
    refine ⟨F₂, ?_, ?_⟩
    · rw [hnorm₁, minEnergySemiMajorAxis_def]
      ring
    · rw [hnorm₂, minEnergySemiMajorAxis_def]
      ring

/-- **Multi-revolution Koopman equivalence**: because `unperturbedOrbitalFlow` is
`2π N`-periodic in true anomaly, the `N`-revolution Koopman matching condition is equivalent to
the `0`-revolution matching condition. -/
theorem isKoopmanMultiRevTransfer_iff_zero (μ Rₑ : ℝ) (q₀ : SphericalState)
    (r₀ rf : EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    IsKoopmanMultiRevTransfer μ Rₑ q₀ r₀ rf N ↔ IsKoopmanMultiRevTransfer μ Rₑ q₀ r₀ rf 0 := by
  have hflow : unperturbedOrbitalFlow (multiRevTransferAngle r₀ rf N) (toArnasLinares μ Rₑ q₀) =
      unperturbedOrbitalFlow (multiRevTransferAngle r₀ rf 0) (toArnasLinares μ Rₑ q₀) := by
    rw [multiRevTransferAngle_def, multiRevTransferAngle_def, Nat.cast_zero, mul_zero, add_zero,
      unperturbedOrbitalFlow_add, unperturbedOrbitalFlow_two_pi_mul_nat]
  dsimp only [IsKoopmanMultiRevTransfer]
  rw [hflow]

/-- **Bridge from physical spherical Hamilton trajectories to Koopman multi-revolution transfers**:
any unperturbed (`J₂ = 0`) spherical Hamilton trajectory from `r₀` at `t = 0` to `r_f` at `t = Δt`
whose accumulated true anomaly equals `Δθ_N` satisfies `IsKoopmanMultiRevTransfer`. -/
theorem isKoopmanMultiRevTransfer_of_isSphericalJ2HamiltonTraj_zero
    {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ) {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q) (hpθ : ∀ t : ℝ, 0 < angularMomentumMag (q t))
    (θ : ℝ → ℝ) (hθ₀ : θ 0 = 0)
    (hθ : ∀ t : ℝ, HasDerivAt θ (angularMomentumMag (q t) / (q t).r ^ 2) t)
    {r₀ rf : EuclideanSpace ℝ (Fin 3)} {Δt : ℝ} {N : ℕ}
    (hΔt_r : 0 < (q Δt).r) (hr₀ : sphericalPos (q 0) = r₀) (hrf : sphericalPos (q Δt) = rf)
    (hθ_eq : θ Δt = multiRevTransferAngle r₀ rf N) :
    IsKoopmanMultiRevTransfer μ Rₑ (q 0) r₀ rf N := by
  have hcore := toArnasLinares_core_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero
    hμ hR hq hpθ θ hθ₀ hθ Δt
  rcases hcore with ⟨hlam, _, _, _, hkappa, _⟩
  rw [hθ_eq] at hlam hkappa
  have hnorm : ‖rf‖ = (q Δt).r := by
    rw [← hrf, norm_sphericalPos hΔt_r.le]
  refine ⟨hr₀, ?_⟩
  rw [hnorm, ← toArnasLinares_r_eq hμ hR hΔt_r (hpθ Δt), hlam, hkappa]

/-- **Non-vacuity witness for `IsLambertTransferVelocity`**: unit equatorial circular transfer
from `(1, 0, 0)` to `(0, 1, 0)` over `Δt = π / 2 + 2π N` with initial velocity `(0, 1, 0)`. -/
theorem lambertTransfer_circular_witness (N : ℕ) :
    IsLambertTransferVelocity 1 (!₂[1, 0, 0]) (!₂[0, 1, 0])
      (Real.pi / 2 + 2 * Real.pi * (N : ℝ)) (!₂[0, 1, 0]) := by
  refine ⟨fun t ↦ sphericalPos (equatorialCircularSphericalTraj 1 1 t),
    fun t ↦ sphericalVel (equatorialCircularSphericalTraj 1 1 t),
    isTwoBodyCartesianOrbit_unit_circle, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp
  · have hcos : Real.cos (Real.pi / 2 + 2 * Real.pi * (N : ℝ)) = 0 := by
      have h1 : Real.pi / 2 + 2 * Real.pi * (N : ℝ) = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
        ring
      rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hsin : Real.sin (Real.pi / 2 + 2 * Real.pi * (N : ℝ)) = 1 := by
      have h1 : Real.pi / 2 + 2 * Real.pi * (N : ℝ) = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
        ring
      rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp [hcos, hsin]

/-- **Non-vacuity witness for `IsKoopmanMultiRevTransfer`**: unit equatorial circular transfer
from `(1, 0, 0)` to `(0, 1, 0)` for any revolution count `N : ℕ`. -/
theorem koopmanMultiRevTransfer_circular_witness (N : ℕ) :
    IsKoopmanMultiRevTransfer 1 1 (equatorialCircularSphericalTraj 1 1 0)
      (!₂[1, 0, 0]) (!₂[0, 1, 0]) N := by
  let q := equatorialCircularSphericalTraj 1 1
  have hq : IsSphericalJ2HamiltonTraj 1 1 0 q := by
    refine isSphericalJ2HamiltonTraj_equatorialCircular one_ne_zero ?_
    norm_num
  have hpθ_one : ∀ t : ℝ, angularMomentumMag (q t) = 1 := fun t ↦ by
    rw [angularMomentumMag_def]
    simp [q]
  have hpθ : ∀ t : ℝ, 0 < angularMomentumMag (q t) := fun t ↦ by
    rw [hpθ_one t]
    exact zero_lt_one
  have hθ : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u) (angularMomentumMag (q t) / (q t).r ^ 2) t :=
    fun t ↦ by
      rw [hpθ_one t]
      simp only [q, equatorialCircularSphericalTraj_r, one_pow, div_one]
      exact hasDerivAt_id t
  have hr₀ : sphericalPos (q 0) = !₂[1, 0, 0] := by
    ext i
    fin_cases i <;> simp [q]
  have hΔt : sphericalPos (q (Real.pi / 2 + 2 * Real.pi * (N : ℝ))) = !₂[0, 1, 0] := by
    have hcos : Real.cos (Real.pi / 2 + 2 * Real.pi * (N : ℝ)) = 0 := by
      have h1 : Real.pi / 2 + 2 * Real.pi * (N : ℝ) = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
        ring
      rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hsin : Real.sin (Real.pi / 2 + 2 * Real.pi * (N : ℝ)) = 1 := by
      have h1 : Real.pi / 2 + 2 * Real.pi * (N : ℝ) = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
        ring
      rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp [q, hcos, hsin]
  have hθ_eq : (Real.pi / 2 + 2 * Real.pi * (N : ℝ)) =
      multiRevTransferAngle (!₂[1, 0, 0]) (!₂[0, 1, 0]) N := by
    have hinner : inner ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Fin.sum_univ_three, dotProduct]
    rw [multiRevTransferAngle_def, trueAnomalyDeviation_def, hinner, zero_div, Real.arccos_zero]
  exact isKoopmanMultiRevTransfer_of_isSphericalJ2HamiltonTraj_zero
    zero_lt_one zero_lt_one hq hpθ (fun u : ℝ ↦ u) rfl hθ (by simp [q]) hr₀ hΔt hθ_eq

/-! ### 4. Curtis Example 5.2 Benchmark Case Study -/

/-- Initial position vector `r₀ = [5000, 10000, 2100]` km from Curtis Example 5.2
(Section 4.1, line 335). -/
noncomputable def curtisR0 : EuclideanSpace ℝ (Fin 3) :=
  !₂[5000, 10000, 2100]

/-- Desired final position vector `r_f = [-14600, 2500, 7000]` km from Curtis Example 5.2
(Section 4.1, line 335). -/
noncomputable def curtisRf : EuclideanSpace ℝ (Fin 3) :=
  !₂[-14600, 2500, 7000]

/-- Nominal time of flight `Δt = 3600` s in Curtis Example 5.2 (Section 4.1, line 336). -/
def curtisTof : ℝ := 3600

/-- Standard Earth gravitational parameter `μ = 398600` km³/s² used for the Curtis benchmark. -/
def curtisMu : ℝ := 398600

theorem curtisR0_ne_zero : curtisR0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
  simp [curtisR0] at h0

theorem curtisRf_ne_zero : curtisRf ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
  simp [curtisRf] at h0

/-- Exact inner product `r₀ · r_f = -33,300,000` km² for the Curtis Example 5.2 endpoints. -/
theorem inner_curtisR0_curtisRf : inner ℝ curtisR0 curtisRf = -33300000 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [curtisR0, curtisRf, Fin.sum_univ_three, dotProduct]
  norm_num

/-- Curtis Example 5.2 has an obtuse transfer angle `π / 2 < Δθ`. -/
theorem curtis_trueAnomalyDeviation_gt_half_pi :
    Real.pi / 2 < trueAnomalyDeviation curtisR0 curtisRf :=
  trueAnomalyDeviation_gt_half_pi_of_inner_neg curtisR0_ne_zero curtisRf_ne_zero
    (by rw [inner_curtisR0_curtisRf]; norm_num)

private lemma norm_curtisR0_sq : ‖curtisR0‖ ^ 2 = 129410000 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [curtisR0, Fin.sum_univ_three]
  norm_num

private lemma norm_curtisRf_sq : ‖curtisRf‖ ^ 2 = 268410000 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [curtisRf, Fin.sum_univ_three]
  norm_num

private lemma norm_curtisRf_sub_curtisR0_sq : ‖curtisRf - curtisR0‖ ^ 2 = 464420000 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [curtisR0, curtisRf, Fin.sum_univ_three]
  norm_num

/-- Quantitative verification of the minimum-energy semi-major axis `12327 < a_min < 12328` km
for Curtis Example 5.2 (matching Section 4.1's reported `12,328` km). -/
theorem curtis_minEnergySemiMajorAxis_bounds :
    12327 < minEnergySemiMajorAxis curtisR0 curtisRf ∧
      minEnergySemiMajorAxis curtisR0 curtisRf < 12328 := by
  have hr0_nonneg : 0 ≤ ‖curtisR0‖ := norm_nonneg _
  have hrf_nonneg : 0 ≤ ‖curtisRf‖ := norm_nonneg _
  have hc_nonneg : 0 ≤ ‖curtisRf - curtisR0‖ := norm_nonneg _
  have hr0_lo : (11375.85 : ℝ) < ‖curtisR0‖ := by
    nlinarith [norm_curtisR0_sq]
  have hr0_hi : ‖curtisR0‖ < (11375.86 : ℝ) := by
    nlinarith [norm_curtisR0_sq]
  have hrf_lo : (16383.22 : ℝ) < ‖curtisRf‖ := by
    nlinarith [norm_curtisRf_sq]
  have hrf_hi : ‖curtisRf‖ < (16383.23 : ℝ) := by
    nlinarith [norm_curtisRf_sq]
  have hc_lo : (21550.40 : ℝ) < ‖curtisRf - curtisR0‖ := by
    nlinarith [norm_curtisRf_sub_curtisR0_sq]
  have hc_hi : ‖curtisRf - curtisR0‖ < (21550.41 : ℝ) := by
    nlinarith [norm_curtisRf_sub_curtisR0_sq]
  rw [minEnergySemiMajorAxis_def]
  exact ⟨by linarith, by linarith⟩

/-- Quantitative verification of the minimum specific energy `-16.2 < E_min < -16.1` kJ/kg
for Curtis Example 5.2 (matching Section 4.1's reported `-16.2` kJ/kg). -/
theorem curtis_minSpecificEnergy_bounds :
    -16.2 < minSpecificEnergy curtisMu curtisR0 curtisRf ∧
      minSpecificEnergy curtisMu curtisR0 curtisRf < -16.1 := by
  obtain ⟨ha_lo, ha_hi⟩ := curtis_minEnergySemiMajorAxis_bounds
  rw [minSpecificEnergy_def]
  unfold curtisMu
  constructor
  · rw [neg_div, lt_neg]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · rw [neg_div, neg_lt]
    rw [lt_div_iff₀ (by linarith)]
    linarith

end Papers.arxiv_2212_01390
