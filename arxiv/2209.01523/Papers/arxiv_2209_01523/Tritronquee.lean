module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.BoutrouxSeries
public import PaperLib.Analysis.ODE.IrregularSingularExistence
public import PaperLib.Analysis.ODE.PowerPotentialWKB

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Tronquée and Tritronquée Solutions, Discrete Symmetry, and Negative-Axis Oscillations

Existence of tronquée solutions, termwise `k`-th derivative Poincaré asymptotics (Corollary 3.6),
existence and uniqueness of the tritronquée solution on interior closed subsectors
`|\arg x| \le \delta < 2\pi / (\mu + 2)`, the discrete rotational symmetry, and Section 2
oscillatory asymptotics along the negative real axis for Holroyd and Joshi (`arXiv:2209.01523v1`),
*On the Perturbed Second Painlevé Equation*, under standard Lean axioms (Section 2, Propositions
3.4 and 3.7, Corollary 3.6, Eq. (3.5), `main.tex:153-158, 213-296`; see
`README.md#formalization-notes`: Proposition 3.7 uses interior closed subsectors
`|\arg x| \le \delta < 2\pi/(\mu+2)` as in its proof).
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2209_01523

/-! ### 1. Existence of Tronquée Solutions -/

section Prop34Tronquee

private lemma boutrouxCoeff_zero_sq (μ : ℕ) : boutrouxCoeff μ 0 ^ 2 = -(1 / 2 : ℂ) := by
  rw [boutrouxCoeff_zero, div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma boutrouxShiftedRHS_residual_eq (μ : ℕ) (w w₁ w₂ z : ℂ) :
    w₂ - (Complex.I * Real.sqrt 2) ^ 2 * w - boutrouxShiftedRHS μ (z⁻¹, w, w₁) =
      w₂ - (2 * (w + boutrouxCoeff μ 0) ^ 3 + (w + boutrouxCoeff μ 0) -
        (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (w₁ / z) -
        ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) *
          ((w + boutrouxCoeff μ 0) / z ^ 2)) := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h6a0 : 6 * boutrouxCoeff μ 0 = 3 * Complex.I * Real.sqrt 2 := by
    rw [boutrouxCoeff_zero]; field_simp [hsqrt_ne]; rw [hsqrt2]; ring
  have hlam2 : (Complex.I * Real.sqrt 2) ^ 2 = -2 := by rw [mul_pow, Complex.I_sq, hsqrt2]; ring
  rw [boutrouxShiftedRHS_apply, hlam2, ← h6a0, ← boutrouxCoeff_zero μ]
  linear_combination (6 * w + 2 * boutrouxCoeff μ 0) * boutrouxCoeff_zero_sq μ

private lemma inv_boutrouxZ_pow_two_mul (θ₀ : ℝ) (μ n : ℕ) (x : ℂ) :
    (boutrouxZ θ₀ μ x ^ (2 * n))⁻¹ =
      (((μ : ℂ) + 2) / 2) ^ (2 * n) / x ^ ((μ + 2) * n) := by
  have hsq := sq_sectorBranchPow_div_two θ₀ (μ + 2) x
  rw [Nat.cast_add, Nat.cast_ofNat] at hsq
  rw [pow_mul, boutrouxZ_apply, mul_pow, hsq, mul_pow, mul_inv, ← pow_mul, ← inv_pow, inv_div,
    ← pow_mul, ← div_eq_mul_inv]

private lemma painleveFormalCoeff_mul_scale_eq (θ₀ : ℝ) (μ n : ℕ) (x : ℂ) :
    painleveFormalCoeff μ n * painleveSectorScale θ₀ μ n x =
      sectorBranchPow θ₀ ((μ : ℝ) / 2) x *
        (boutrouxCoeff μ n * (boutrouxZ θ₀ μ x ^ (2 * n))⁻¹) := by
  rw [painleveFormalCoeff_apply, painleveSectorScale_apply, inv_boutrouxZ_pow_two_mul]; ring

private lemma norm_boutrouxZ_ge (θ₀ : ℝ) (μ : ℕ) {R₁ : ℝ} (x : ℂ)
    (hx : max 1 ((max R₁ 1 * (((μ : ℝ) + 2) / 2)) ^ (((μ : ℝ) + 2) / 2)⁻¹) ≤ ‖x‖) :
    R₁ ≤ ‖boutrouxZ θ₀ μ x‖ := by
  let α : ℝ := ((μ : ℝ) + 2) / 2; have hα : 0 < α := by positivity
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_left _ _).trans hx))
  have hpow := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx) hα.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hpow
  rw [norm_boutrouxZ θ₀ μ hx0]
  have hcan : (2 / ((μ : ℝ) + 2)) * (max R₁ 1 * α) = max R₁ 1 := by
    dsimp only [α]; field_simp [(by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne']
  exact (le_max_left R₁ 1).trans (hcan ▸ mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma tendsto_boutrouxZ_closedSectorAtInfFilter (θ₀ δ : ℝ) (μ : ℕ) :
    Tendsto (boutrouxZ θ₀ μ) (Asymptotics.closedSectorAtInfFilter θ₀ δ)
      (Asymptotics.closedSectorAtInfFilter (((μ : ℝ) + 2) / 2 * θ₀)
        (((μ : ℝ) + 2) / 2 * δ)) := by
  rw [Filter.tendsto_def]; intro s hs
  obtain ⟨R₁, hR₁⟩ := Asymptotics.eventually_closedSectorAtInfFilter_iff.mp hs
  let R : ℝ := max 1 ((max R₁ 1 * (((μ : ℝ) + 2) / 2)) ^ (((μ : ℝ) + 2) / 2)⁻¹)
  refine Filter.mem_of_superset
    (Asymptotics.truncatedRotatedClosedSector_mem_closedSectorAtInfFilter θ₀ δ R) fun x hx ↦ ?_
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_left _ _).trans hx.1))
  exact hR₁ _ ⟨norm_boutrouxZ_ge θ₀ μ x hx.1, boutrouxZ_mem_rotatedClosedSector μ hx.2 hx0⟩

private lemma hasAllOrdersPoincareExpansion_boutrouxYFromU {θ₀ δ : ℝ} {μ : ℕ} {w : ℂ → ℂ}
    (hw : Asymptotics.HasAllOrdersPoincareExpansion
      (Asymptotics.closedSectorAtInfFilter (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ))
      (fun m z ↦ (z ^ m)⁻¹) w (boutrouxShiftedSeq μ)) :
    Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter θ₀ δ)
      (painleveSectorScale θ₀ μ) (boutrouxYFromU θ₀ μ (fun z ↦ boutrouxCoeff μ 0 + w z))
      (painleveFormalCoeff μ) := fun N ↦ by
  have hlim := tendsto_boutrouxZ_closedSectorAtInfFilter θ₀ δ μ
  have ha0 : boutrouxShiftedSeq μ 0 = 0 := by simp [boutrouxShiftedSeq_apply]
  rw [Asymptotics.hasPoincareExpansion_iff]
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · have hw0 := Asymptotics.hasPoincareExpansion_iff.mp (hw 0)
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, inv_one] at hw0
    exact ((Asymptotics.isBigO_refl (sectorBranchPow θ₀ ((μ : ℝ) / 2)) _).mul
      (((Asymptotics.isBigO_const_one ℂ (boutrouxCoeff μ 0) _).add hw0).comp_tendsto hlim)).congr
      (fun x ↦ by simp [boutrouxYFromU_apply]) (fun x ↦ by simp [painleveSectorScale_apply])
  · have hw2N := (Asymptotics.hasPoincareExpansion_iff.mp (hw (2 * N))).comp_tendsto hlim
    have hrem : (fun x ↦ boutrouxYFromU θ₀ μ (fun z ↦ boutrouxCoeff μ 0 + w z) x -
          ∑ n ∈ Finset.range N, painleveSectorScale θ₀ μ n x • painleveFormalCoeff μ n) =
        (fun x ↦ sectorBranchPow θ₀ ((μ : ℝ) / 2) x * (w (boutrouxZ θ₀ μ x) -
          ∑ k ∈ Finset.range (2 * N), (boutrouxZ θ₀ μ x ^ k)⁻¹ • boutrouxShiftedSeq μ k)) := by
      ext x
      have hpart : (∑ n ∈ Finset.range N, painleveSectorScale θ₀ μ n x • painleveFormalCoeff μ n) =
          sectorBranchPow θ₀ ((μ : ℝ) / 2) x * boutrouxPartialSum μ N (boutrouxZ θ₀ μ x) := by
        rw [boutrouxPartialSum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [smul_eq_mul, mul_comm (painleveSectorScale θ₀ μ n x), painleveFormalCoeff_mul_scale_eq]
      rw [hpart, boutrouxPartialSum_eq_add_irregularPartialSum μ hN,
        ODE.irregularPartialSum_eq_sum_range ha0, boutrouxYFromU_apply]; ring
    refine (((Asymptotics.isBigO_refl (sectorBranchPow θ₀ ((μ : ℝ) / 2)) _).mul hw2N).congr_left
      (congrFun hrem.symm)).trans (Asymptotics.IsBigO.of_bound ‖(((μ : ℂ) + 2) / 2) ^ (2 * N)‖
      (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only [Function.comp_def]
    rw [inv_boutrouxZ_pow_two_mul, show sectorBranchPow θ₀ ((μ : ℝ) / 2) x *
          ((((μ : ℂ) + 2) / 2) ^ (2 * N) / x ^ ((μ + 2) * N)) =
        (((μ : ℂ) + 2) / 2) ^ (2 * N) * painleveSectorScale θ₀ μ N x by
          rw [painleveSectorScale_apply]; ring, norm_mul]

/-- Monotonicity of `IsTronqueeSolution` in the half-opening angle (`δ' ≤ δ`). -/
theorem IsTronqueeSolution.mono {μ : ℕ} {θ₀ δ' δ : ℝ} {y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsTronqueeSolution μ θ₀ δ y U) (hδ : δ' ≤ δ) :
    IsTronqueeSolution μ θ₀ δ' y U := by
  rw [isTronqueeSolution_iff] at hy ⊢; obtain ⟨R, hR, hsub, hode, hexp⟩ := hy
  exact ⟨R, hR, (Complex.truncatedRotatedClosedSector_mono hδ le_rfl).trans hsub, hode, fun N ↦
    Asymptotics.hasPoincareExpansion_iff.mpr ((Asymptotics.hasPoincareExpansion_iff.mp
      (hexp N)).mono (Asymptotics.closedSectorAtInfFilter_mono hδ))⟩

/-- Every `IsTronqueeSolution` admits an all-orders Poincaré expansion on the open sectorial filter
`sectorAtInfFilter θ₀ δ`. -/
theorem IsTronqueeSolution.hasAllOrdersPoincareExpansion_sectorAtInfFilter {μ : ℕ} {θ₀ δ : ℝ}
    {y : ℂ → ℂ} {U : Set ℂ} (hy : IsTronqueeSolution μ θ₀ δ y U) :
    Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.sectorAtInfFilter θ₀ δ)
      (painleveSectorScale θ₀ μ) y (painleveFormalCoeff μ) := fun N ↦ by
  rw [isTronqueeSolution_iff] at hy; obtain ⟨_, _, _, _, hexp⟩ := hy
  exact Asymptotics.hasPoincareExpansion_iff.mpr ((Asymptotics.hasPoincareExpansion_iff.mp
    (hexp N)).mono (Asymptotics.sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ))

/-- Open-neighborhood existence of a tronquée solution: for `1 ≤ μ`, `θ₀ : ℝ`, and
`0 ≤ δ < π / (μ + 2)`, there exist a slightly larger angle `δ₁ ∈ (δ, π / (μ + 2))`, `R > 0`, and
a holomorphic solution `y` on an open set `U ⊇ Σ(θ₀, δ₁; R)` that is tronquée on both `δ₁` and
`δ`. -/
theorem exists_tronquee_solution_open {μ : ℕ} (hμ : 1 ≤ μ) (θ₀ : ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / ((μ : ℝ) + 2)) :
    ∃ δ₁ > δ, δ₁ < Real.pi / ((μ : ℝ) + 2) ∧ ∃ R > (0 : ℝ), ∃ y U,
      Complex.truncatedRotatedOpenSector θ₀ δ₁ R ⊆ U ∧
      IsTronqueeSolution μ θ₀ δ₁ y U ∧ IsTronqueeSolution μ θ₀ δ y U ∧
      Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.sectorAtInfFilter θ₀ δ₁)
        (painleveSectorScale θ₀ μ) y (painleveFormalCoeff μ) := by
  let θ_max : ℝ := Real.pi / ((μ : ℝ) + 2)
  let δ₁ : ℝ := (δ + θ_max) / 2; let δ₂ : ℝ := (δ₁ + θ_max) / 2
  have hδ_lt_δ₁ : δ < δ₁ := by dsimp only [δ₁]; linarith
  have hδ₁_lt_δ₂ : δ₁ < δ₂ := by dsimp only [δ₁, δ₂]; linarith
  have hδ₂_lt : δ₂ < θ_max := by dsimp only [δ₁, δ₂]; linarith
  let α : ℝ := ((μ : ℝ) + 2) / 2; have hα : 0 < α := by positivity
  have h2 : α * θ_max = Real.pi / 2 := by
    dsimp only [α, θ_max]; field_simp [(by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne']
  have hη : α * δ₁ < Real.pi / 2 :=
    h2 ▸ mul_lt_mul_of_pos_left (hδ₁_lt_δ₂.trans hδ₂_lt) hα
  have hlam : Complex.I * Real.sqrt 2 ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  obtain ⟨R_V, _, V, hV_open, hV_sub, hV_ne, w, hw_diff, _, hode, hw_exp, _⟩ :=
    ODE.exists_holomorphic_irregularSingularSector hlam
      (isSuperlinearIrregularRHS_boutrouxShiftedRHS μ) (isFormalIrregularSol_boutrouxShiftedSeq μ)
      (α * θ₀) (mul_nonneg hα.le (hδ0.trans hδ_lt_δ₁.le)) hη
  let u : ℂ → ℂ := fun z ↦ boutrouxCoeff μ 0 + w z; let y : ℂ → ℂ := boutrouxYFromU θ₀ μ u
  let U : Set ℂ := {x ∈ Complex.rotatedOpenSector θ₀ δ₂ | boutrouxZ θ₀ μ x ∈ V}
  have hδ₂_pi : δ₂ ≤ Real.pi := hδ₂_lt.le.trans
    (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ μ + 2)))
  have hz_diff : DifferentiableOn ℂ (boutrouxZ θ₀ μ) (Complex.rotatedOpenSector θ₀ δ₂) :=
    fun _ hx ↦ (hasDerivAt_boutrouxZ μ (Complex.rotatedOpenSector_mono hδ₂_pi
      hx)).differentiableAt.differentiableWithinAt
  have hU_open := hz_diff.continuousOn.isOpen_inter_preimage
    (Complex.isOpen_rotatedOpenSector θ₀ δ₂) hV_open
  have hu_sol : IsBoutrouxSolOn μ u V := (isBoutrouxSolOn_iff _ _ _).mpr
    ⟨hV_open, fun h0 ↦ hV_ne 0 h0 rfl, (differentiableOn_const _).add hw_diff, fun z hz ↦ by
      have hres := boutrouxShiftedRHS_residual_eq μ (w z) (deriv w z) (deriv (deriv w) z) z
      rw [hode z hz, sub_self] at hres; rw [deriv_const_add']; dsimp only [u]
      rw [add_comm (boutrouxCoeff μ 0) (w z)]; linear_combination -hres⟩
  let R : ℝ := max 1 ((max R_V 1 * α) ^ α⁻¹)
  have hclosed_sub : Complex.truncatedRotatedClosedSector θ₀ δ₁ R ⊆ U := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_left _ _).trans hx.1))
    exact ⟨Complex.rotatedClosedSector_diff_zero_subset_rotatedOpenSector hδ₁_lt_δ₂ hx.2 hx0,
      hV_sub ((ODE.closedTruncatedSector_eq_truncatedRotatedClosedSector _ _ _).symm ▸
        ⟨norm_boutrouxZ_ge θ₀ μ x hx.1, boutrouxZ_mem_rotatedClosedSector μ hx.2 hx0⟩)⟩
  have hy_tronq : IsTronqueeSolution μ θ₀ δ₁ y U := (isTronqueeSolution_iff _ _ _ _ _).mpr
    ⟨R, zero_lt_one.trans_le (le_max_left _ _), hclosed_sub, isComplexPainleveIIMuOn_boutrouxYFromU
      hu_sol hU_open (fun _ hx ↦ Complex.rotatedOpenSector_mono hδ₂_pi hx.1) (fun _ hx ↦ hx.2),
      hasAllOrdersPoincareExpansion_boutrouxYFromU hw_exp⟩
  exact ⟨δ₁, hδ_lt_δ₁, hδ₁_lt_δ₂.trans hδ₂_lt, R, zero_lt_one.trans_le (le_max_left _ _), y, U,
    (Complex.truncatedRotatedOpenSector_subset_truncatedRotatedClosedSector θ₀ δ₁ R).trans
      hclosed_sub, hy_tronq, hy_tronq.mono hδ_lt_δ₁.le,
    hy_tronq.hasAllOrdersPoincareExpansion_sectorAtInfFilter⟩

/-- Existence of a tronquée solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ for every `1 ≤ μ`,
`θ₀ : ℝ`, and `0 ≤ δ < π / (μ + 2)` on an open neighborhood of a truncated closed sector. -/
theorem prop_tronquee_existence {μ : ℕ} (hμ : 1 ≤ μ) (θ₀ : ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / ((μ : ℝ) + 2)) :
    ∃ y U, IsTronqueeSolution μ θ₀ δ y U :=
  let ⟨_, _, _, _, _, y, U, _, _, hy, _⟩ := exists_tronquee_solution_open hμ θ₀ hδ0 hδ
  ⟨y, U, hy⟩

end Prop34Tronquee

/-! ### 2. Termwise `k`-th Derivative Asymptotics -/

section Corollary35Derivatives

/-- Exact `k`-th complex derivative of `painleveSectorScale θ₀ μ n` on
`Complex.rotatedOpenSector θ₀ Real.pi`. -/
theorem iteratedDeriv_painleveSectorScale_of_mem_rotatedOpenSector (θ₀ : ℝ) (μ n k : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    iteratedDeriv k (painleveSectorScale θ₀ μ n) x =
      Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) *
        ((∏ j ∈ Finset.range k,
            ((((μ : ℝ) / 2 - (j : ℝ) - ((μ : ℝ) + 2) * (n : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k *
          Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2 - (k : ℝ)) ((μ : ℝ) + 2) n x) := by
  let c := Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I)
  have hev : painleveSectorScale θ₀ μ n =ᶠ[𝓝 x]
      fun w ↦ c * Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2) ((μ : ℝ) + 2) n w := by
    filter_upwards [(Complex.isOpen_rotatedOpenSector θ₀ Real.pi).mem_nhds hx] with w hw
    exact painleveSectorScale_eq_mul_sectorCpowScale μ n hw
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field c _,
    Asymptotics.iteratedDeriv_sectorCpowScale_of_mem_rotatedOpenSector le_rfl _ _ n k hx]

/-- Termwise derivative coefficient identity on `Complex.rotatedOpenSector θ₀ Real.pi`. -/
theorem painleveFormalCoeff_mul_iteratedDeriv_scale (θ₀ : ℝ) (μ n k : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    painleveFormalCoeff μ n * iteratedDeriv k (painleveSectorScale θ₀ μ n) x =
      Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2 - (k : ℝ)) ((μ : ℝ) + 2) n x •
        (((∏ j ∈ Finset.range k,
            ((((μ : ℝ) / 2 - (j : ℝ) - ((μ : ℝ) + 2) * (n : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k) *
        (Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) *
          painleveFormalCoeff μ n)) := by
  rw [iteratedDeriv_painleveSectorScale_of_mem_rotatedOpenSector θ₀ μ n k hx, smul_eq_mul]; ring

private lemma hasAllOrders_painleve_to_sectorCpowScale {θ₀ δ₁ : ℝ} (hδ₁ : δ₁ ≤ Real.pi)
    {μ : ℕ} {y : ℂ → ℂ}
    (hy : Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.sectorAtInfFilter θ₀ δ₁)
      (painleveSectorScale θ₀ μ) y (painleveFormalCoeff μ)) :
    Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.sectorAtInfFilter θ₀ δ₁)
      (Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2) ((μ : ℝ) + 2)) y
      (fun n ↦ Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) *
        painleveFormalCoeff μ n) := fun N ↦ by
  rw [Asymptotics.hasPoincareExpansion_iff]
  have hev_mem : Complex.rotatedOpenSector θ₀ δ₁ ∈ Asymptotics.sectorAtInfFilter θ₀ δ₁ :=
    Filter.mem_of_superset (Asymptotics.truncatedRotatedOpenSector_mem_sectorAtInfFilter θ₀ δ₁ 0)
      (Complex.truncatedRotatedOpenSector_subset_rotatedOpenSector θ₀ δ₁ 0)
  have hsum : (fun x ↦ y x - ∑ n ∈ Finset.range N,
        Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2) ((μ : ℝ) + 2) n x •
          (Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) *
            painleveFormalCoeff μ n)) =ᶠ[Asymptotics.sectorAtInfFilter θ₀ δ₁]
      (fun x ↦ y x - ∑ n ∈ Finset.range N,
        painleveSectorScale θ₀ μ n x • painleveFormalCoeff μ n) := by
    filter_upwards [hev_mem] with x hx; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul,
      painleveSectorScale_eq_mul_sectorCpowScale μ n (Complex.rotatedOpenSector_mono hδ₁ hx)]; ring
  refine ((Asymptotics.hasPoincareExpansion_iff.mp (hy N)).congr' hsum.symm EventuallyEq.rfl).trans
    (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [hev_mem] with x hx
  simp only [painleveSectorScale_eq_mul_sectorCpowScale μ N (Complex.rotatedOpenSector_mono hδ₁ hx),
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

/-- All-orders termwise `k`-th derivative Poincaré expansion for any tronquée solution `y`
along `closedSectorAtInfFilter θ₀ δ` (`0 ≤ δ < δ₁ ≤ π`). -/
theorem IsTronqueeSolution.iteratedDeriv_poincareExpansion {μ : ℕ} {θ₀ δ δ₁ : ℝ}
    {y : ℂ → ℂ} {U : Set ℂ} (hy : IsTronqueeSolution μ θ₀ δ₁ y U)
    (hδ0 : 0 ≤ δ) (hδ : δ < δ₁) (hδ₁ : δ₁ ≤ Real.pi) (k : ℕ) :
    Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter θ₀ δ)
      (Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2 - (k : ℝ)) ((μ : ℝ) + 2)) (iteratedDeriv k y)
      (fun n ↦
        ((∏ j ∈ Finset.range k,
            ((((μ : ℝ) / 2 - (j : ℝ) - ((μ : ℝ) + 2) * (n : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k) *
        (Complex.exp ((((μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ)) * θ₀ : ℝ) * Complex.I) *
          painleveFormalCoeff μ n)) := by
  have hy_open := hy.hasAllOrdersPoincareExpansion_sectorAtInfFilter
  rw [isTronqueeSolution_iff] at hy; obtain ⟨R, _, hsub, hode, _⟩ := hy
  rw [isComplexPainleveIIMuOn_iff] at hode
  simpa only [smul_eq_mul] using
    (hasAllOrders_painleve_to_sectorCpowScale hδ₁ hy_open).iteratedDeriv_sectorCpowScale
      (hode.2.1.mono ((Complex.truncatedRotatedOpenSector_subset_truncatedRotatedClosedSector
        θ₀ δ₁ R).trans hsub)) hδ0 hδ hδ₁ k

/-- Explicit termwise derivative `BigO` remainder for `iteratedDeriv k y` on any proper closed
subsector `0 ≤ δ < δ₁ ≤ π`. -/
theorem IsTronqueeSolution.iteratedDeriv_termwise_isBigO {μ : ℕ} {θ₀ δ δ₁ : ℝ}
    {y : ℂ → ℂ} {U : Set ℂ} (hy : IsTronqueeSolution μ θ₀ δ₁ y U)
    (hδ0 : 0 ≤ δ) (hδ : δ < δ₁) (hδ₁ : δ₁ ≤ Real.pi) (k N : ℕ) :
    (fun x ↦ iteratedDeriv k y x - ∑ n ∈ Finset.range N,
        painleveFormalCoeff μ n * iteratedDeriv k (painleveSectorScale θ₀ μ n) x)
      =O[Asymptotics.closedSectorAtInfFilter θ₀ δ]
      (Asymptotics.sectorCpowScale θ₀ ((μ : ℝ) / 2 - (k : ℝ)) ((μ : ℝ) + 2) N) := by
  have hev_mem : Complex.rotatedOpenSector θ₀ δ₁ ∈ Asymptotics.closedSectorAtInfFilter θ₀ δ :=
    Filter.mem_of_superset (Asymptotics.truncatedRotatedClosedSector_mem_closedSectorAtInfFilter
      θ₀ δ 1) fun x hx ↦ Complex.rotatedClosedSector_diff_zero_subset_rotatedOpenSector hδ hx.2
      (norm_pos_iff.mp (zero_lt_one.trans_le hx.1))
  refine (Asymptotics.hasPoincareExpansion_iff.mp
    (hy.iteratedDeriv_poincareExpansion hδ0 hδ hδ₁ k N)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_mem] with x hx; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ (painleveFormalCoeff_mul_iteratedDeriv_scale θ₀ μ n k
    (Complex.rotatedOpenSector_mono hδ₁ hx)).symm

end Corollary35Derivatives

/-! ### 3. Tritronquée Existence, Uniqueness, and Discrete Symmetry -/

section Prop36TritronqueeAndSymmetry

private lemma painleve_ofReal_deriv (μ : ℕ) {y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsComplexPainleveIIMuOn μ y U) {R : ℝ} (hray : ∀ x : ℝ, R ≤ x → (x : ℂ) ∈ U) :
    (∀ x ≥ R, ContDiffAt ℝ 2 (fun t : ℝ ↦ y (t : ℂ)) x) ∧
    ∀ x ≥ R, deriv (deriv (fun t : ℝ ↦ y (t : ℂ))) x =
      2 * y (x : ℂ) ^ 3 + (x : ℂ) ^ μ * y (x : ℂ) := by
  rw [isComplexPainleveIIMuOn_iff] at hy; rcases hy with ⟨hU, hy_diff, hy_ode⟩
  refine ⟨fun x hx ↦ (((hy_diff.contDiffOn hU).contDiffAt
    (hU.mem_nhds (hray x hx))).restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt,
    fun x hx ↦ ?_⟩
  have hev : deriv (fun t : ℝ ↦ y (t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦ deriv y (t : ℂ) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hray x hx))] with t ht
    exact ((hy_diff.differentiableAt (hU.mem_nhds ht)).hasDerivAt.comp_ofReal).deriv
  have hd2 :=
    (((hy_diff.deriv hU).differentiableAt (hU.mem_nhds (hray x hx))).hasDerivAt).comp_ofReal
  rw [hev.deriv_eq, hd2.deriv, hy_ode (x : ℂ) (hray x hx)]

private lemma order_one_ray_bounds {μ : ℕ} {y : ℂ → ℂ}
    (hexp : Asymptotics.HasPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 0)
      (painleveSectorScale 0 μ) y (painleveFormalCoeff μ) 1) :
    ∃ C ≥ (0 : ℝ), ∃ R₀ ≥ (1 : ℝ), ∀ x : ℝ, R₀ ≤ x →
      ‖y (x : ℂ) - (Complex.I / Real.sqrt 2) * (x : ℂ) ^ (((μ : ℝ) / 2 : ℝ) : ℂ)‖ ≤
        C * x ^ (-(μ : ℝ) / 2 - 2) ∧ ‖y (x : ℂ)‖ ≤ (1 / Real.sqrt 2 + C) * x ^ ((μ : ℝ) / 2) := by
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp (Asymptotics.hasPoincareExpansion_iff.mp hexp)
  obtain ⟨R₁, hR₁⟩ := Asymptotics.eventually_closedSectorAtInfFilter_iff.mp hC_ev
  refine ⟨max C 0, le_max_right _ _, max R₁ 1, le_max_right _ _, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_right R₁ 1).trans hx; have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  let s : ℂ := (Complex.I / Real.sqrt 2) * (x : ℂ) ^ (((μ : ℝ) / 2 : ℝ) : ℂ)
  have hbd := hR₁ (x : ℂ) (by
    rw [Complex.mem_truncatedRotatedClosedSector_iff, Complex.rotatedClosedSector_zero,
      Complex.closedSector_zero_eq, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact ⟨(le_max_left R₁ 1).trans hx, hx_pos.le, rfl⟩)
  have hsum : ∑ n ∈ Finset.range 1,
      painleveSectorScale 0 μ n (x : ℂ) • painleveFormalCoeff μ n = s := by
    simp [s, painleveSectorScale_apply, painleveFormalCoeff_apply, boutrouxCoeff_zero, mul_comm]
  have hscale : ‖painleveSectorScale 0 μ 1 (x : ℂ)‖ = x ^ (-(μ : ℝ) / 2 - 2) := by
    rw [painleveSectorScale_apply, sectorBranchPow_zero_left, mul_one, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hx_pos.le, ← Real.rpow_natCast x (μ + 2), ← Real.rpow_sub hx_pos]
    simp only [Complex.ofReal_re, Nat.cast_add, Nat.cast_ofNat]; congr 1; ring
  rw [hsum, hscale] at hbd
  have hbd' := hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hlead : ‖s‖ = 1 / Real.sqrt 2 * x ^ ((μ : ℝ) / 2) := by
    dsimp only [s]; rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      Complex.ofReal_re]
  have hpow_le := Real.rpow_le_rpow_of_exponent_le hx1
    (by linarith [Nat.cast_nonneg (α := ℝ) μ] : -(μ : ℝ) / 2 - 2 ≤ (μ : ℝ) / 2)
  have htri : ‖y (x : ℂ)‖ ≤ ‖y (x : ℂ) - s‖ + ‖s‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y (x : ℂ) - s) s
  have hbd'' := hbd'.trans (mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0))
  refine ⟨hbd', htri.trans ?_⟩; rw [hlead, add_mul]; linarith

private lemma frequently_eq_of_ray {y₁ y₂ : ℂ → ℂ} {x₁ R : ℝ}
    (hx₁ : R ≤ x₁) (hray : ∀ x : ℝ, R ≤ x → y₁ (x : ℂ) = y₂ (x : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (x₁ : ℂ), y₁ z = y₂ z := by
  have hlim : Tendsto (fun n : ℕ ↦ ((x₁ + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (x₁ : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.continuousAt.tendsto.comp (by
      simpa using (tendsto_const_nhds (x := x₁)).add tendsto_one_div_add_atTop_nhds_zero_nat)),
      Filter.Eventually.of_forall fun n ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
  intro hne; obtain ⟨n, hn⟩ := (hlim.eventually hne).exists
  exact hn (hray _ (hx₁.trans (le_add_of_nonneg_right (by positivity))))

/-- Uniqueness of two solutions of $\mathrm{P}_{\mathrm{II}}(\mu)$ sharing the leading order-$1$
Poincaré asymptotics along `[R, ∞)`, first along `[R, ∞)` and then on any open preconnected
subset `W ⊆ U₁ ∩ U₂` meeting `[R, ∞)`. -/
theorem eqOn_of_two_tritronquee_ray {μ : ℕ} {y₁ y₂ : ℂ → ℂ} {U₁ U₂ W : Set ℂ} {R : ℝ} (hR : 0 < R)
    (hy₁ : IsComplexPainleveIIMuOn μ y₁ U₁) (hy₂ : IsComplexPainleveIIMuOn μ y₂ U₂)
    (hexp₁ : Asymptotics.HasPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 0)
      (painleveSectorScale 0 μ) y₁ (painleveFormalCoeff μ) 1)
    (hexp₂ : Asymptotics.HasPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 0)
      (painleveSectorScale 0 μ) y₂ (painleveFormalCoeff μ) 1)
    (hray : ∀ x : ℝ, R ≤ x → (x : ℂ) ∈ U₁ ∩ U₂) (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    (hW_sub : W ⊆ U₁ ∩ U₂) {x₁ : ℝ} (hx₁ : R ≤ x₁) (hx₁_W : (x₁ : ℂ) ∈ W) :
    (∀ x : ℝ, R ≤ x → y₁ (x : ℂ) = y₂ (x : ℂ)) ∧ Set.EqOn y₁ y₂ W := by
  obtain ⟨C₁, hC₁0, R₁, hR₁, hb₁⟩ := order_one_ray_bounds hexp₁
  obtain ⟨C₂, hC₂0, R₂, hR₂, hb₂⟩ := order_one_ray_bounds hexp₂
  let x₀ : ℝ := max R (max R₁ R₂); have hx₀_pos : 0 < x₀ := hR.trans_le (le_max_left _ _)
  have hx₀_ge1 : 1 ≤ x₀ := (hR₁.trans (le_max_left _ _)).trans (le_max_right _ _)
  have hray_x₀ : ∀ x : ℝ, x₀ ≤ x → (x : ℂ) ∈ U₁ ∩ U₂ :=
    fun x hx ↦ hray x ((le_max_left R _).trans hx)
  obtain ⟨hv₁_c2, hv₁_ode⟩ := painleve_ofReal_deriv μ hy₁ fun x hx ↦ (hray_x₀ x hx).1
  obtain ⟨hv₂_c2, hv₂_ode⟩ := painleve_ofReal_deriv μ hy₂ fun x hx ↦ (hray_x₀ x hx).2
  let v : ℝ → ℂ := fun x ↦ y₁ (x : ℂ) - y₂ (x : ℂ)
  let g : ℝ → ℂ := fun x ↦
    2 * y₁ (x : ℂ) ^ 2 + 2 * y₁ (x : ℂ) * y₂ (x : ℂ) + 2 * y₂ (x : ℂ) ^ 2 + 3 * (x : ℂ) ^ μ
  have hv_c2 : ∀ x ≥ x₀, ContDiffAt ℝ 2 v x := fun x hx ↦ (hv₁_c2 x hx).sub (hv₂_c2 x hx)
  have hv_ode : ∀ x ≥ x₀, deriv (deriv v) x + (Real.sqrt 2 ^ 2 * x ^ (μ : ℝ)) • v x =
      g x * v x := fun x hx ↦ by
    have hev : deriv v =ᶠ[𝓝 x]
        fun t ↦ deriv (fun s : ℝ ↦ y₁ (s : ℂ)) t - deriv (fun s : ℝ ↦ y₂ (s : ℂ)) t := by
      filter_upwards [(hv₁_c2 x hx).eventually (by decide),
        (hv₂_c2 x hx).eventually (by decide)] with t ht₁ ht₂
      exact deriv_fun_sub (ht₁.differentiableAt (by decide)) (ht₂.differentiableAt (by decide))
    rw [hev.deriv_eq, deriv_fun_sub
      (((hv₁_c2 x hx).derivWithin (by norm_num)).differentiableAt one_ne_zero)
      (((hv₂_c2 x hx).derivWithin (by norm_num)).differentiableAt one_ne_zero),
      hv₁_ode x hx, hv₂_ode x hx, Real.sq_sqrt (by norm_num), Real.rpow_natCast, Complex.real_smul]
    push_cast; dsimp only [g, v]; ring
  have hy₁' := hy₁; have hy₂' := hy₂; rw [isComplexPainleveIIMuOn_iff] at hy₁' hy₂'
  have hg_cont : ContinuousOn g (Ici x₀) := by
    have h₁ : ContinuousOn (fun x : ℝ ↦ y₁ (x : ℂ)) (Ici x₀) :=
      hy₁'.2.1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ (hray_x₀ x hx).1
    have h₂ : ContinuousOn (fun x : ℝ ↦ y₂ (x : ℂ)) (Ici x₀) :=
      hy₂'.2.1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ (hray_x₀ x hx).2
    exact ((((continuousOn_const.mul (h₁.pow 2)).add ((continuousOn_const.mul h₁).mul h₂)).add
      (continuousOn_const.mul (h₂.pow 2))).add
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow μ)))
  let M₀ : ℝ := 1 / Real.sqrt 2; let M₁ : ℝ := M₀ + C₁; let M₂ : ℝ := M₀ + C₂
  let K : ℝ := 2 * (C₁ * (M₁ + M₂ + M₀) + C₂ * (M₂ + 2 * M₀))
  have hg_int : IntegrableOn (fun x ↦ x ^ (-(μ : ℝ) / 2) * ‖g x‖) (Ici x₀) := by
    have hg_c : ContinuousOn (fun x ↦ x ^ (-(μ : ℝ) / 2) * ‖g x‖) (Ici x₀) :=
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hx₀_pos.trans_le hx).ne').mul hg_cont.norm
    have hdom : IntegrableOn (fun x : ℝ ↦ K * x ^ (-2 : ℝ)) (Ici x₀) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx₀_pos).const_mul K)
    refine hdom.mono' (hg_c.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx_pos := hx₀_pos.trans_le hx; have hx1 : 1 ≤ x := hx₀_ge1.trans hx
    obtain ⟨hr₁, hy₁_bd⟩ := hb₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    obtain ⟨hr₂, hy₂_bd⟩ := hb₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
    let s : ℂ := (Complex.I / Real.sqrt 2) * (x : ℂ) ^ (((μ : ℝ) / 2 : ℝ) : ℂ)
    let r₁ : ℂ := y₁ (x : ℂ) - s; let r₂ : ℂ := y₂ (x : ℂ) - s
    have hs_zero : 6 * s ^ 2 + 3 * (x : ℂ) ^ μ = 0 := by
      have hcp : ((x : ℂ) ^ (((μ : ℝ) / 2 : ℝ) : ℂ)) ^ 2 = (x : ℂ) ^ μ := by
        rw [← Complex.ofReal_cpow hx_pos.le, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
          Complex.ofReal_inj, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
          show (μ : ℝ) / 2 * ((2 : ℕ) : ℝ) = (μ : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hc2 : (Complex.I / (Real.sqrt 2 : ℂ)) ^ 2 = -(1 / 2 : ℂ) := by
        simpa [boutrouxCoeff_zero] using boutrouxCoeff_zero_sq μ
      dsimp only [s]; rw [mul_pow, hc2, hcp]; ring
    let err : ℂ := r₁ * (y₁ (x : ℂ) + y₂ (x : ℂ) + s) + r₂ * (y₂ (x : ℂ) + 2 * s)
    have hs_norm : ‖s‖ = M₀ * x ^ ((μ : ℝ) / 2) := by
      dsimp only [s, M₀]; rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        Complex.ofReal_re]
    have hmul_bd : ∀ {a b : ℂ} {A B : ℝ}, 0 ≤ A → 0 ≤ B → ‖a‖ ≤ A * x ^ (-(μ : ℝ) / 2 - 2) →
        ‖b‖ ≤ B * x ^ ((μ : ℝ) / 2) → ‖a * b‖ ≤ A * B * x ^ (-2 : ℝ) := by
      intro a b A B hA _ ha hb
      have hpow_neg2 : x ^ (-(μ : ℝ) / 2 - 2) * x ^ ((μ : ℝ) / 2) = x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      rw [norm_mul, show A * B * x ^ (-2 : ℝ) = (A * x ^ (-(μ : ℝ) / 2 - 2)) *
        (B * x ^ ((μ : ℝ) / 2)) by rw [← hpow_neg2]; ring]
      exact mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hA (by positivity))
    have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
    have hg_le : ‖g x‖ ≤ K * x ^ (-2 : ℝ) := by
      rw [show g x = 2 * err from
        sub_eq_zero.mp (by dsimp only [g, err, r₁, r₂]; linear_combination hs_zero),
        norm_mul, Complex.norm_ofNat]
      have hb_y12s : ‖y₁ (x : ℂ) + y₂ (x : ℂ) + s‖ ≤ (M₁ + M₂ + M₀) * x ^ ((μ : ℝ) / 2) :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (by rw [hs_norm]; linarith [hy₁_bd, hy₂_bd])
      have hb_y2s : ‖y₂ (x : ℂ) + 2 * s‖ ≤ (M₂ + 2 * M₀) * x ^ ((μ : ℝ) / 2) :=
        (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat, hs_norm]; linarith [hy₂_bd])
      have h1 := hmul_bd hC₁0 (by dsimp only [M₁, M₂]; linarith) hr₁ hb_y12s
      have h2 := hmul_bd hC₂0 (by dsimp only [M₂]; linarith) hr₂ hb_y2s
      have herr : ‖err‖ ≤ C₁ * (M₁ + M₂ + M₀) * x ^ (-2 : ℝ) +
          C₂ * (M₂ + 2 * M₀) * x ^ (-2 : ℝ) := (norm_add_le _ _).trans (add_le_add h1 h2)
      dsimp only [K]; linarith
    have hpow_le1 : x ^ (-(μ : ℝ) / 2) ≤ 1 := Real.rpow_zero x ▸ Real.rpow_le_rpow_of_exponent_le
      hx1 (by linarith [Nat.cast_nonneg (α := ℝ) μ])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hpow_le1 hg_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hv_zero_lim : Tendsto (fun x : ℝ ↦ x ^ ((μ : ℝ) / 4) • v x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ (C₁ + C₂) * x ^ (-2 : ℝ)) ?_
      (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul (C₁ + C₂))
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hx_pos := hx₀_pos.trans_le hx; have hx1 : 1 ≤ x := hx₀_ge1.trans hx
    obtain ⟨hr₁, _⟩ := hb₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    obtain ⟨hr₂, _⟩ := hb₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
    let s : ℂ := (Complex.I / Real.sqrt 2) * (x : ℂ) ^ (((μ : ℝ) / 2 : ℝ) : ℂ)
    have hv_norm : ‖v x‖ ≤ (C₁ + C₂) * x ^ (-(μ : ℝ) / 2 - 2) := by
      rw [show v x = (y₁ (x : ℂ) - s) - (y₂ (x : ℂ) - s) by dsimp only [v]; ring]
      exact (norm_sub_le _ _).trans (by linarith)
    have hpow_le : x ^ ((μ : ℝ) / 4) * x ^ (-(μ : ℝ) / 2 - 2) ≤ x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [Nat.cast_nonneg (α := ℝ) μ])
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    exact (mul_le_mul_of_nonneg_left hv_norm (Real.rpow_nonneg hx_pos.le _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hpow_le (add_nonneg hC₁0 hC₂0))
  have hvanish := ODE.eq_zero_of_wkb_oscillatory_power_pos_tendsto_zero
    (Real.sqrt_pos.mpr (by norm_num)) (by linarith [Nat.cast_nonneg (α := ℝ) μ]) hx₀_pos
    hg_cont hg_int hv_c2 hv_ode hv_zero_lim
  let U₀ : Set ℂ := connectedComponentIn (U₁ ∩ U₂) (x₀ : ℂ)
  have hU₀_open : IsOpen U₀ := (hy₁'.1.inter hy₂'.1).connectedComponentIn
  have hU₀_sub : U₀ ⊆ U₁ ∩ U₂ := connectedComponentIn_subset _ _
  have hU₀_eq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((hy₁'.2.1.mono (hU₀_sub.trans inter_subset_left)).analyticOnNhd hU₀_open)
    ((hy₂'.2.1.mono (hU₀_sub.trans inter_subset_right)).analyticOnNhd hU₀_open)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn (hray_x₀ x₀ le_rfl))
    (frequently_eq_of_ray le_rfl fun x hx ↦ sub_eq_zero.mp (hvanish x hx))
  have hray_sub : (fun x : ℝ ↦ (x : ℂ)) '' Ici R ⊆ U₀ :=
    (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨x₀, le_max_left _ _, rfl⟩ fun _ ⟨t, ht, hzt⟩ ↦ hzt ▸ hray t ht
  have hray_eq : ∀ x : ℝ, R ≤ x → y₁ (x : ℂ) = y₂ (x : ℂ) :=
    fun x hx ↦ hU₀_eq (hray_sub ⟨x, hx, rfl⟩)
  exact ⟨hray_eq, AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((hy₁'.2.1.mono (hW_sub.trans inter_subset_left)).analyticOnNhd hW_open)
    ((hy₂'.2.1.mono (hW_sub.trans inter_subset_right)).analyticOnNhd hW_open)
    hW_conn hx₁_W (frequently_eq_of_ray hx₁ hray_eq)⟩

private lemma arg_mul_exp_neg_of_abs_sub_lt {θ₀ : ℝ} {x : ℂ} (hx0 : x ≠ 0)
    (hlt : |x.arg - θ₀| < Real.pi) :
    (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg = x.arg - θ₀ := by
  have hw_eq : x * Complex.exp (-((θ₀ : ℂ) * Complex.I)) =
      (‖x‖ : ℂ) * Complex.exp (((x.arg - θ₀ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have h := abs_lt.mp hlt
  rw [hw_eq, Complex.arg_real_mul _ (norm_pos_iff.mpr hx0), Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩

private lemma sectorBranchPow_eq_zero_left_of_abs_arg_add {θ₀ α : ℝ} {x : ℂ} (hx0 : x ≠ 0)
    (harg : |x.arg| + |θ₀| < Real.pi) : sectorBranchPow θ₀ α x = sectorBranchPow 0 α x := by
  let w : ℂ := x * Complex.exp (-((θ₀ : ℂ) * Complex.I))
  have hw0 : w ≠ 0 := mul_ne_zero hx0 (Complex.exp_ne_zero _)
  have hw_norm : ‖w‖ = ‖x‖ := by
    dsimp only [w]; rw [norm_mul,
      show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_arg : w.arg = x.arg - θ₀ := arg_mul_exp_neg_of_abs_sub_lt hx0
    ((abs_sub x.arg θ₀).trans_lt (by simpa only [sub_eq_add_neg] using harg))
  rw [sectorBranchPow_apply, sectorBranchPow_zero_left, Complex.cpow_def_of_ne_zero hw0,
    Complex.cpow_def_of_ne_zero hx0, ← Complex.exp_add,
    show Complex.log w = (Real.log ‖x‖ : ℂ) + ((x.arg - θ₀ : ℝ) : ℂ) * Complex.I by
      rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im, hw_norm, hw_arg],
    show Complex.log x = (Real.log ‖x‖ : ℂ) + (x.arg : ℂ) * Complex.I by
      rw [← Complex.re_add_im (Complex.log x), Complex.log_re, Complex.log_im]]
  congr 1; push_cast; ring

private lemma painleveSectorScale_eq_zero_left {θ₀ : ℝ} (μ n : ℕ) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |x.arg| + |θ₀| < Real.pi) :
    painleveSectorScale θ₀ μ n x = painleveSectorScale 0 μ n x := by
  rw [painleveSectorScale_apply, painleveSectorScale_apply,
    sectorBranchPow_eq_zero_left_of_abs_arg_add hx0 harg]

private lemma mem_rotatedOpenSector_iff_arg_sub {θ₀ δ : ℝ} (hsum : |θ₀| + δ ≤ Real.pi)
    {x : ℂ} : x ∈ Complex.rotatedOpenSector θ₀ δ ↔ x ≠ 0 ∧ |x.arg - θ₀| < δ := by
  rw [← Complex.mul_exp_neg_mem_openSector_iff, neg_mul, Complex.mem_openSector_iff]
  let w : ℂ := x * Complex.exp (-((θ₀ : ℂ) * Complex.I))
  constructor
  · rintro ⟨hw0, hwarg⟩
    have hδ : 0 < δ := (abs_nonneg w.arg).trans_lt hwarg
    have hexp : (Complex.exp ((θ₀ : ℂ) * Complex.I)).arg = θ₀ := by
      have h := abs_lt.mp (by linarith : |θ₀| < Real.pi)
      rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩
    have h := abs_lt.mp ((abs_add_le w.arg θ₀).trans_lt
      (by linarith [abs_nonneg θ₀] : |w.arg| + |θ₀| < Real.pi))
    have hx_arg : x.arg = w.arg + θ₀ := by
      conv_lhs => rw [show x = w * Complex.exp ((θ₀ : ℂ) * Complex.I) by
        dsimp only [w]; rw [mul_assoc, ← Complex.exp_add]; simp]
      rw [Complex.arg_mul hw0 (Complex.exp_ne_zero _) (by rw [hexp]; exact ⟨h.1, h.2.le⟩), hexp]
    exact ⟨left_ne_zero_of_mul hw0, by rwa [hx_arg, add_sub_cancel_right]⟩
  · rintro ⟨hx0, hxarg⟩
    exact ⟨mul_ne_zero hx0 (Complex.exp_ne_zero _), (arg_mul_exp_neg_of_abs_sub_lt hx0
      (hxarg.trans_le (le_trans (by linarith [abs_nonneg θ₀]) hsum))).symm ▸ hxarg⟩

private lemma isPreconnected_polarBox {a b R : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    (hR : 0 ≤ R) : IsPreconnected {x : ℂ | x ≠ 0 ∧ R < ‖x‖ ∧ a < x.arg ∧ x.arg < b} := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hcont : Continuous Φ := (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const))
  have himg : Φ '' (Set.Ioi R ×ˢ Set.Ioo a b) =
      {x : ℂ | x ≠ 0 ∧ R < ‖x‖ ∧ a < x.arg ∧ x.arg < b} := by
    ext x; refine ⟨?_, fun ⟨_, hxR, hax, hxb⟩ ↦ ⟨(‖x‖, x.arg), ⟨hxR, hax, hxb⟩,
      Complex.norm_mul_exp_arg_mul_I x⟩⟩
    rintro ⟨⟨r, t⟩, ⟨hr, hat, htb⟩, rfl⟩; have hr_pos : 0 < r := hR.trans_lt hr
    have harg : (Φ (r, t)).arg = t := by
      rw [show Φ (r, t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) from rfl,
        Complex.arg_real_mul _ hr_pos, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨ha.trans_lt hat, (htb.trans_le hb).le⟩
    have hnorm : ‖Φ (r, t)‖ = r := by
      simp [Φ, Real.norm_of_nonneg hr_pos.le]
    exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _),
      hnorm.symm ▸ hr, harg.symm ▸ hat, harg.symm ▸ htb⟩
  rw [← himg]
  exact ((convex_Ioi R).isPreconnected.prod (convex_Ioo a b).isPreconnected).image Φ
    hcont.continuousOn

private lemma isPreconnected_truncatedRotatedOpenSector_zero {δ R : ℝ} (hδ : δ ≤ Real.pi)
    (hR : 0 ≤ R) : IsPreconnected (Complex.truncatedRotatedOpenSector 0 δ R) := by
  rw [show Complex.truncatedRotatedOpenSector 0 δ R =
      {x : ℂ | x ≠ 0 ∧ R < ‖x‖ ∧ -δ < x.arg ∧ x.arg < δ} by
    ext x; rw [Complex.mem_truncatedRotatedOpenSector_iff, Complex.rotatedOpenSector_zero,
      Complex.mem_openSector_iff, abs_lt]; simp only [Set.mem_ofPred_eq]; tauto]
  exact isPreconnected_polarBox (by linarith) hδ hR

private lemma isTronquee_closedZero_of_rotated {μ : ℕ} {θ₀ α₁ : ℝ} {y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsTronqueeSolution μ θ₀ α₁ y U) (hsum : |θ₀| + α₁ ≤ Real.pi) (hlt : |θ₀| < α₁) :
    Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 0)
      (painleveSectorScale 0 μ) y (painleveFormalCoeff μ) := by
  have harg0 : ∀ {x : ℂ}, x ∈ Complex.rotatedClosedSector 0 0 → x ≠ 0 →
      x.arg = 0 ∧ |x.arg| + |θ₀| < Real.pi := fun hx hx0 ↦ by
    rw [Complex.rotatedClosedSector_zero, Complex.mem_closedSector_iff, abs_nonpos_iff]
      at hx
    have h0 := hx.resolve_left hx0
    exact ⟨h0, by rw [h0, abs_zero, zero_add]; linarith [abs_nonneg θ₀, Real.pi_pos]⟩
  have hle : Asymptotics.closedSectorAtInfFilter 0 0 ≤
      Asymptotics.closedSectorAtInfFilter θ₀ α₁ := by
    refine Filter.le_def.mpr fun s hs ↦ ?_
    obtain ⟨R₁, hR₁⟩ := Asymptotics.eventually_closedSectorAtInfFilter_iff.mp hs
    refine Asymptotics.eventually_closedSectorAtInfFilter_iff.mpr ⟨max R₁ 1, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_right R₁ 1).trans hx.1))
    exact hR₁ x ⟨(le_max_left R₁ 1).trans hx.1,
      Complex.rotatedOpenSector_subset_rotatedClosedSector θ₀ α₁
        ((mem_rotatedOpenSector_iff_arg_sub hsum).mpr
          ⟨hx0, by simpa [(harg0 hx.2 hx0).1] using hlt⟩)⟩
  rw [isTronqueeSolution_iff] at hy; obtain ⟨_, _, _, _, hy_exp⟩ := hy; intro N
  have hmem := Asymptotics.truncatedRotatedClosedSector_mem_closedSectorAtInfFilter 0 0 1
  have hsum_eq : (fun x ↦ y x - ∑ n ∈ Finset.range N, painleveSectorScale 0 μ n x •
        painleveFormalCoeff μ n) =ᶠ[Asymptotics.closedSectorAtInfFilter 0 0]
      (fun x ↦ y x - ∑ n ∈ Finset.range N,
        painleveSectorScale θ₀ μ n x • painleveFormalCoeff μ n) := by
    filter_upwards [hmem] with x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx.1)
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [painleveSectorScale_eq_zero_left μ n hx0 (harg0 hx.2 hx0).2]
  refine Asymptotics.hasPoincareExpansion_iff.mpr
    ((((Asymptotics.hasPoincareExpansion_iff.mp (hy_exp N)).mono hle).congr'
      hsum_eq.symm EventuallyEq.rfl).trans (Asymptotics.IsBigO.of_bound 1 ?_))
  filter_upwards [hmem] with x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx.1)
  rw [painleveSectorScale_eq_zero_left μ N hx0 (harg0 hx.2 hx0).2, one_mul]

private lemma isTronquee_sub_norm_bound {μ : ℕ} {θ₀ α : ℝ} {y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsTronqueeSolution μ θ₀ α y U) (N : ℕ) :
    ∃ C Ra, ∀ x ∈ Complex.truncatedRotatedClosedSector θ₀ α Ra,
      ‖y x - ∑ n ∈ Finset.range N, painleveSectorScale θ₀ μ n x • painleveFormalCoeff μ n‖ ≤
        C * ‖painleveSectorScale θ₀ μ N x‖ := by
  rw [isTronqueeSolution_iff] at hy; obtain ⟨_, _, _, _, hy_exp⟩ := hy
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (Asymptotics.hasPoincareExpansion_iff.mp (hy_exp N))
  exact ⟨C, Asymptotics.eventually_closedSectorAtInfFilter_iff.mp hC⟩

private lemma ofReal_mem_truncatedRotatedOpenSector_zero {δ R x : ℝ} (hδ : 0 < δ)
    (hx_pos : 0 < x) (hx : R < x) : (x : ℂ) ∈ Complex.truncatedRotatedOpenSector 0 δ R := by
  rw [Complex.mem_truncatedRotatedOpenSector_iff, Complex.rotatedOpenSector_zero,
    Complex.mem_openSector_iff, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
    Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]
  exact ⟨hx, Complex.ofReal_ne_zero.mpr hx_pos.ne', hδ⟩

private lemma isComplexPainleveIIMuOn_of_local {μ : ℕ} {Y : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hloc : ∀ x ∈ S, ∃ (y : ℂ → ℂ) (U : Set ℂ),
      IsComplexPainleveIIMuOn μ y U ∧ x ∈ U ∧ Y =ᶠ[𝓝 x] y) :
    IsComplexPainleveIIMuOn μ Y S := by
  rw [isComplexPainleveIIMuOn_iff]; refine ⟨hS, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    · obtain ⟨y, U, hy, hxU, hev⟩ := hloc x hx; rw [isComplexPainleveIIMuOn_iff] at hy
      first
      | exact ((hy.2.1.differentiableAt (hy.1.mem_nhds hxU)).congr_of_eventuallyEq
          hev).differentiableWithinAt
      | rw [hev.deriv.deriv.eq_of_nhds, hev.eq_of_nhds, hy.2.2 x hxU]

private lemma exists_tritronquee_piece {μ : ℕ} (hμ : 1 ≤ μ) (k : ℕ) :
    let θ : ℝ := 2 * Real.pi / ((μ : ℝ) + 2)
    let δ_k : ℝ := θ * (1 - 1 / ((k : ℝ) + 2))
    let ε_k : ℝ := (θ - δ_k) / 4
    ∃ R_k ≥ (1 : ℝ), ∃ Y_k : ℂ → ℂ,
      IsComplexPainleveIIMuOn μ Y_k (Complex.truncatedRotatedOpenSector 0 (δ_k + ε_k) R_k) ∧
      Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter 0 δ_k)
        (painleveSectorScale 0 μ) Y_k (painleveFormalCoeff μ) := by
  intro θ δ_k ε_k
  have hθ_pos : 0 < θ := div_pos (by positivity) (by positivity)
  have hθ_le : θ ≤ 2 * Real.pi / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by exact_mod_cast (by omega : 3 ≤ μ + 2))
  have hδk_pos : 0 < δ_k := mul_pos hθ_pos (by
    rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδk_lt : δ_k < θ := mul_lt_of_lt_one_right hθ_pos (sub_lt_self 1 (by positivity))
  have hεk_pos : 0 < ε_k := by dsimp only [ε_k]; linarith
  have hhalf_eq : Real.pi / ((μ : ℝ) + 2) = θ / 2 := by dsimp only [θ]; ring
  have hhalf_lt : δ_k / 2 + ε_k < Real.pi / ((μ : ℝ) + 2) := by
    dsimp only [ε_k]; rw [hhalf_eq]; linarith
  obtain ⟨α₁, hα₁_gt, hα₁_lt, R₁, _, y₁, U₁, hU₁_open, hy₁_tronq, _, _⟩ :=
    exists_tronquee_solution_open hμ (δ_k / 2) (by positivity) hhalf_lt
  obtain ⟨α₂, hα₂_gt, hα₂_lt, R₂, _, y₂, U₂, hU₂_open, hy₂_tronq, _, _⟩ :=
    exists_tronquee_solution_open hμ (-δ_k / 2) (by positivity) hhalf_lt
  obtain ⟨R₁', _, _, hy₁_ode, _⟩ := (isTronqueeSolution_iff _ _ _ _ _).mp hy₁_tronq
  obtain ⟨R₂', _, _, hy₂_ode, _⟩ := (isTronqueeSolution_iff _ _ _ _ _).mp hy₂_tronq
  let R_k : ℝ := max 1 (max (max R₁ R₁') (max R₂ R₂'))
  have hRk_ge1 : 1 ≤ R_k := le_max_left _ _; have hRk_pos : 0 < R_k := zero_lt_one.trans_le hRk_ge1
  have h_abs_pos : |δ_k / 2| = δ_k / 2 := abs_of_pos (by positivity)
  have h_abs_neg : |-δ_k / 2| = δ_k / 2 := by rw [neg_div, abs_neg, h_abs_pos]
  have hsum_α₁ : |δ_k / 2| + α₁ ≤ Real.pi := by
    rw [h_abs_pos]; linarith [hθ_le, hhalf_eq, Real.pi_pos]
  have hsum_α₂ : |-δ_k / 2| + α₂ ≤ Real.pi := by
    rw [h_abs_neg]; linarith [hθ_le, hhalf_eq, Real.pi_pos]
  let S₁ := Complex.truncatedRotatedOpenSector (δ_k / 2) α₁ R_k
  let S₂ := Complex.truncatedRotatedOpenSector (-δ_k / 2) α₂ R_k
  let S := Complex.truncatedRotatedOpenSector 0 (δ_k + ε_k) R_k
  have hS₁_sub : S₁ ⊆ U₁ := (Complex.truncatedRotatedOpenSector_mono le_rfl
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hU₁_open
  have hS₂_sub : S₂ ⊆ U₂ := (Complex.truncatedRotatedOpenSector_mono le_rfl
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hU₂_open
  have hS_sub_union : S ⊆ S₁ ∪ S₂ := fun x hx ↦ by
    have hx_arg := (Complex.mem_openSector_iff.mp
      (by simpa only [Complex.rotatedOpenSector_zero] using hx.2)).2
    have hx0 := Complex.ne_zero_of_mem_truncatedRotatedOpenSector hx
    rcases le_total 0 x.arg with hpos | hneg
    · exact Or.inl ⟨hx.1, (mem_rotatedOpenSector_iff_arg_sub hsum_α₁).mpr ⟨hx0,
        abs_sub_lt_iff.mpr ⟨by linarith [(abs_lt.mp hx_arg).2], by linarith⟩⟩⟩
    · exact Or.inr ⟨hx.1, (mem_rotatedOpenSector_iff_arg_sub hsum_α₂).mpr ⟨hx0,
        abs_sub_lt_iff.mpr ⟨by linarith, by linarith [(abs_lt.mp hx_arg).1]⟩⟩⟩
  have hS₁₂_eq_box : S₁ ∩ S₂ =
      {x : ℂ | x ≠ 0 ∧ R_k < ‖x‖ ∧ max (δ_k / 2 - α₁) (-δ_k / 2 - α₂) < x.arg ∧
        x.arg < min (δ_k / 2 + α₁) (-δ_k / 2 + α₂)} := by
    ext x; simp only [S₁, S₂, Set.mem_inter_iff, Complex.mem_truncatedRotatedOpenSector_iff,
      mem_rotatedOpenSector_iff_arg_sub hsum_α₁, mem_rotatedOpenSector_iff_arg_sub hsum_α₂,
      Set.mem_ofPred_eq, abs_sub_lt_iff, lt_min_iff, max_lt_iff]
    exact ⟨fun ⟨⟨hxR, hx0, h1, h2⟩, ⟨_, _, h3, h4⟩⟩ ↦ ⟨hx0, hxR, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, fun ⟨hx0, hxR, ⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦
      ⟨⟨hxR, hx0, by linarith, by linarith⟩, ⟨hxR, hx0, by linarith, by linarith⟩⟩⟩
  have hW_conn : IsPreconnected (S₁ ∩ S₂) := by
    rw [hS₁₂_eq_box]; refine isPreconnected_polarBox ?_ ?_ hRk_pos.le
    · refine le_max_of_le_left ?_; rw [h_abs_pos] at hsum_α₁; linarith
    · refine min_le_of_left_le ?_; rw [h_abs_pos] at hsum_α₁; linarith
  have hS₁₂_ray : ∀ x : ℝ, R_k + 1 ≤ x → (x : ℂ) ∈ S₁ ∩ S₂ := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    have hx_norm : R_k < ‖(x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]; linarith
    have hx_arg := Complex.arg_ofReal_of_nonneg hx_pos.le
    exact ⟨⟨hx_norm, (mem_rotatedOpenSector_iff_arg_sub hsum_α₁).mpr
      ⟨Complex.ofReal_ne_zero.mpr hx_pos.ne', by
        rw [hx_arg, zero_sub, abs_neg, h_abs_pos]; linarith⟩⟩,
      ⟨hx_norm, (mem_rotatedOpenSector_iff_arg_sub hsum_α₂).mpr
      ⟨Complex.ofReal_ne_zero.mpr hx_pos.ne', by
        rw [hx_arg, zero_sub, abs_neg, h_abs_neg]; linarith⟩⟩⟩
  have hagree : Set.EqOn y₁ y₂ (S₁ ∩ S₂) :=
    (eqOn_of_two_tritronquee_ray (by positivity : (0 : ℝ) < R_k + 1) hy₁_ode hy₂_ode
      (isTronquee_closedZero_of_rotated hy₁_tronq hsum_α₁ (by rw [h_abs_pos]; linarith) 1)
      (isTronquee_closedZero_of_rotated hy₂_tronq hsum_α₂ (by rw [h_abs_neg]; linarith) 1)
      (fun x hx ↦ ⟨hS₁_sub (hS₁₂_ray x hx).1, hS₂_sub (hS₁₂_ray x hx).2⟩)
      ((Complex.isOpen_truncatedRotatedOpenSector _ _ _).inter
        (Complex.isOpen_truncatedRotatedOpenSector _ _ _))
      hW_conn (inter_subset_inter hS₁_sub hS₂_sub) le_rfl (hS₁₂_ray (R_k + 1) le_rfl)).2
  classical
  let Y_k : ℂ → ℂ := fun x ↦ if x ∈ S₁ then y₁ x else y₂ x
  have hY₁ : Set.EqOn Y_k y₁ S₁ := fun _ hx ↦ by dsimp only [Y_k]; split_ifs; rfl
  have hY₂ : Set.EqOn Y_k y₂ S₂ := fun _ hx ↦ by
    dsimp only [Y_k]; split_ifs with h1
    · exact hagree ⟨h1, hx⟩
    · rfl
  have hY_ode : IsComplexPainleveIIMuOn μ Y_k S := isComplexPainleveIIMuOn_of_local
    (Complex.isOpen_truncatedRotatedOpenSector 0 (δ_k + ε_k) R_k) fun x hx ↦ by
      rcases hS_sub_union hx with h1 | h2
      · exact ⟨y₁, U₁, hy₁_ode, hS₁_sub h1, Filter.eventually_of_mem
          ((Complex.isOpen_truncatedRotatedOpenSector _ _ _).mem_nhds h1) fun _ ht ↦ hY₁ ht⟩
      · exact ⟨y₂, U₂, hy₂_ode, hS₂_sub h2, Filter.eventually_of_mem
          ((Complex.isOpen_truncatedRotatedOpenSector _ _ _).mem_nhds h2) fun _ ht ↦ hY₂ ht⟩
  have hY_exp : Asymptotics.HasAllOrdersPoincareExpansion
      (Asymptotics.closedSectorAtInfFilter 0 δ_k) (painleveSectorScale 0 μ) Y_k
      (painleveFormalCoeff μ) := fun N ↦ by
    obtain ⟨C₁, Ra, hRa⟩ := isTronquee_sub_norm_bound hy₁_tronq N
    obtain ⟨C₂, Rb, hRb⟩ := isTronquee_sub_norm_bound hy₂_tronq N
    rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
    refine ⟨max C₁ C₂, Asymptotics.eventually_closedSectorAtInfFilter_iff.mpr
      ⟨max (R_k + 1) (max Ra Rb), fun x hx ↦ ?_⟩⟩
    have hx_norm : R_k < ‖x‖ := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hx.1)
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hRk_pos.trans hx_norm)
    have hx_arg : |x.arg| ≤ δ_k := by
      have hx' := hx.2
      rw [Complex.rotatedClosedSector_zero, Complex.mem_closedSector_iff] at hx'
      exact hx'.resolve_left hx0
    have hside : ∀ {θ₀ α R₀ : ℝ} {y : ℂ → ℂ} {C₀ : ℝ},
        |θ₀| + α ≤ Real.pi → |x.arg - θ₀| < α → |x.arg| + |θ₀| < Real.pi → R₀ ≤ ‖x‖ →
        Set.EqOn Y_k y (Complex.truncatedRotatedOpenSector θ₀ α R_k) →
        (∀ z ∈ Complex.truncatedRotatedClosedSector θ₀ α R₀,
          ‖y z - ∑ n ∈ Finset.range N, painleveSectorScale θ₀ μ n z • painleveFormalCoeff μ n‖ ≤
            C₀ * ‖painleveSectorScale θ₀ μ N z‖) →
        ‖Y_k x - ∑ n ∈ Finset.range N, painleveSectorScale 0 μ n x • painleveFormalCoeff μ n‖ ≤
          C₀ * ‖painleveSectorScale 0 μ N x‖ :=
      fun {θ₀ α R₀ y C₀} hsum hsub_arg harg0 hR0 hYeq hbound ↦ by
      have hxS : x ∈ Complex.truncatedRotatedOpenSector θ₀ α R_k :=
        ⟨hx_norm, (mem_rotatedOpenSector_iff_arg_sub hsum).mpr ⟨hx0, hsub_arg⟩⟩
      have hbd := hbound x ⟨hR0, Complex.rotatedOpenSector_subset_rotatedClosedSector _ _ hxS.2⟩
      have hsum_eq : ∑ n ∈ Finset.range N, painleveSectorScale 0 μ n x • painleveFormalCoeff μ n =
          ∑ n ∈ Finset.range N, painleveSectorScale θ₀ μ n x • painleveFormalCoeff μ n :=
        Finset.sum_congr rfl fun n _ ↦ by rw [painleveSectorScale_eq_zero_left μ n hx0 harg0]
      rw [hYeq hxS, hsum_eq]; rwa [painleveSectorScale_eq_zero_left μ N hx0 harg0] at hbd
    rcases le_total 0 x.arg with hpos | hneg
    · exact (hside hsum_α₁ (abs_sub_lt_iff.mpr ⟨by linarith [(abs_le.mp hx_arg).2], by linarith⟩)
        (by rw [h_abs_pos]; linarith) ((le_max_left _ _).trans ((le_max_right _ _).trans hx.1))
        hY₁ hRa).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hside hsum_α₂ (abs_sub_lt_iff.mpr ⟨by linarith, by linarith [(abs_le.mp hx_arg).1]⟩)
        (by rw [h_abs_neg]; linarith) ((le_max_right _ _).trans ((le_max_right _ _).trans hx.1))
        hY₂ hRb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  exact ⟨R_k, hRk_ge1, Y_k, hY_ode, hY_exp⟩

/-- Existence of a tritronquée solution `Y` of $\mathrm{P}_{\mathrm{II}}(\mu)$ on an open domain
`U` covering every interior closed subsector `|\arg x| ≤ δ < 2π / (μ + 2)` (`1 ≤ μ`). -/
theorem exists_tritronquee_solution {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃ Y U, IsTritronqueeSolution μ Y U := by
  let θ : ℝ := 2 * Real.pi / ((μ : ℝ) + 2)
  let δ : ℕ → ℝ := fun k ↦ θ * (1 - 1 / ((k : ℝ) + 2))
  let ε : ℕ → ℝ := fun k ↦ (θ - δ k) / 4
  choose R_seq hR_ge1 Y_seq hY_ode hY_exp using fun k ↦ exists_tritronquee_piece hμ k
  let U_seq : ℕ → Set ℂ := fun k ↦ Complex.truncatedRotatedOpenSector 0 (δ k + ε k) (R_seq k)
  let U : Set ℂ := ⋃ k : ℕ, U_seq k
  have hU_seq_open : ∀ k, IsOpen (U_seq k) := fun k ↦
    Complex.isOpen_truncatedRotatedOpenSector 0 (δ k + ε k) (R_seq k)
  have hθ_pos : 0 < θ := div_pos (by positivity) (by positivity)
  have hδ_lt : ∀ k : ℕ, δ k < θ :=
    fun k ↦ mul_lt_of_lt_one_right hθ_pos (sub_lt_self 1 (by positivity))
  have hδε_le_pi : ∀ k : ℕ, δ k + ε k ≤ Real.pi := fun k ↦ by
    have hθ_le : θ ≤ 2 * Real.pi / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by exact_mod_cast (by omega : 3 ≤ μ + 2))
    dsimp only [ε]; linarith [hδ_lt k, Real.pi_pos]
  have hδ_nn : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ mul_nonneg hθ_pos.le
    (sub_nonneg.mpr (div_le_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have hδε_pos : ∀ k : ℕ, 0 < δ k + ε k := fun k ↦ by
    have := hδ_lt k; dsimp only [ε]; linarith [hδ_nn k]
  have hpiece_eq : ∀ k₁ k₂ : ℕ, Set.EqOn (Y_seq k₁) (Y_seq k₂) (U_seq k₁ ∩ U_seq k₂) := by
    intro k₁ k₂; let Rm := max (R_seq k₁) (R_seq k₂)
    have h_eq : U_seq k₁ ∩ U_seq k₂ =
        Complex.truncatedRotatedOpenSector 0 (min (δ k₁ + ε k₁) (δ k₂ + ε k₂)) Rm := by
      ext x; simp only [U_seq, Set.mem_inter_iff, Complex.mem_truncatedRotatedOpenSector_iff,
        Complex.rotatedOpenSector_zero, Complex.mem_openSector_iff, Rm, lt_min_iff, max_lt_iff]
      tauto
    have hW_conn : IsPreconnected (U_seq k₁ ∩ U_seq k₂) := h_eq ▸
      isPreconnected_truncatedRotatedOpenSector_zero ((min_le_left _ _).trans (hδε_le_pi k₁))
        (zero_le_one.trans (le_max_of_le_left (hR_ge1 k₁)))
    have hray : ∀ x : ℝ, Rm + 1 ≤ x → (x : ℂ) ∈ U_seq k₁ ∩ U_seq k₂ := fun x hx ↦ h_eq ▸
      ofReal_mem_truncatedRotatedOpenSector_zero (lt_min (hδε_pos k₁) (hδε_pos k₂))
        (by linarith [hR_ge1 k₁, le_max_left (R_seq k₁) (R_seq k₂)]) (by linarith)
    exact (eqOn_of_two_tritronquee_ray (by linarith [hR_ge1 k₁, le_max_left (R_seq k₁) (R_seq k₂)])
      (hY_ode k₁) (hY_ode k₂) ((Asymptotics.hasPoincareExpansion_iff.mp (hY_exp k₁ 1)).mono
        (Asymptotics.closedSectorAtInfFilter_mono (hδ_nn k₁)))
      ((Asymptotics.hasPoincareExpansion_iff.mp (hY_exp k₂ 1)).mono
        (Asymptotics.closedSectorAtInfFilter_mono (hδ_nn k₂)))
      hray ((hU_seq_open k₁).inter (hU_seq_open k₂)) hW_conn subset_rfl le_rfl
      (hray (Rm + 1) le_rfl)).2
  classical
  let Y : ℂ → ℂ := fun x ↦
    if hx : x ∈ U then Y_seq (Classical.choose (Set.mem_iUnion.mp hx)) x else 0
  have hY_agree : ∀ k : ℕ, Set.EqOn Y (Y_seq k) (U_seq k) := fun k x hx ↦ by
    have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨k, hx⟩
    dsimp only [Y]; split_ifs
    exact hpiece_eq (Classical.choose (Set.mem_iUnion.mp hxU)) k
      ⟨Classical.choose_spec (Set.mem_iUnion.mp hxU), hx⟩
  have hY_all_ode : IsComplexPainleveIIMuOn μ Y U :=
    isComplexPainleveIIMuOn_of_local (isOpen_iUnion hU_seq_open) fun x hx ↦ by
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      exact ⟨Y_seq k, U_seq k, hY_ode k, hxk,
        Filter.eventually_of_mem ((hU_seq_open k).mem_nhds hxk) fun _ ht ↦ hY_agree k ht⟩
  have htend : Tendsto δ atTop (𝓝 θ) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp; ring_nf
    dsimp only [δ]; simpa using
      (tendsto_const_nhds (x := θ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  refine ⟨Y, U, (isTritronqueeSolution_iff μ Y U).mpr ⟨hY_all_ode, fun δ' hδ' ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hδ'.2)).exists
  have hsub_k := Complex.truncatedRotatedClosedSector_subset_truncatedRotatedOpenSector (θ₀ := 0)
    (by dsimp only [ε]; linarith [hδ_lt k] : δ' < δ k + ε k) (by linarith [hR_ge1 k])
    (by linarith : R_seq k < R_seq k + 1)
  have hev_eq : Y =ᶠ[Asymptotics.closedSectorAtInfFilter 0 δ'] Y_seq k := by
    filter_upwards [Asymptotics.truncatedRotatedClosedSector_mem_closedSectorAtInfFilter
      0 δ' (R_seq k + 1)] with x hx; exact hY_agree k (hsub_k hx)
  exact ⟨R_seq k + 1, by linarith [hR_ge1 k], hsub_k.trans (Set.subset_iUnion U_seq k), fun N ↦
    Asymptotics.hasPoincareExpansion_iff.mpr (((Asymptotics.hasPoincareExpansion_iff.mp
      (hY_exp k N)).mono (Asymptotics.closedSectorAtInfFilter_mono hk.le)).congr'
      (by filter_upwards [hev_eq] with x hx; rw [hx]) EventuallyEq.rfl)⟩

/-- Open-preconnected uniqueness for two tritronquée solutions containing a positive ray. -/
theorem tritronquee_eqOn {μ : ℕ} {Y₁ Y₂ : ℂ → ℂ} {U₁ U₂ W : Set ℂ}
    (hY₁ : IsTritronqueeSolution μ Y₁ U₁) (hY₂ : IsTritronqueeSolution μ Y₂ U₂)
    (hW_open : IsOpen W) (hW_conn : IsPreconnected W) (hW_sub : W ⊆ U₁ ∩ U₂)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hray : ∀ x : ℝ, x₀ ≤ x → (x : ℂ) ∈ W) : Set.EqOn Y₁ Y₂ W := by
  rw [isTritronqueeSolution_iff] at hY₁ hY₂
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)) :=
    ⟨le_rfl, div_pos (by positivity) (by positivity)⟩
  obtain ⟨_, _, _, hexp₁⟩ := hY₁.2 0 h0_mem; obtain ⟨_, _, _, hexp₂⟩ := hY₂.2 0 h0_mem
  exact (eqOn_of_two_tritronquee_ray hx₀ hY₁.1 hY₂.1 (hexp₁ 1) (hexp₂ 1)
    (fun x hx ↦ hW_sub (hray x hx)) hW_open hW_conn hW_sub le_rfl (hray x₀ le_rfl)).2

/-- Eventual equality along `tritronqueeFilter μ` for any two tritronquée solutions. -/
theorem tritronquee_eventuallyEq {μ : ℕ} {Y₁ Y₂ : ℂ → ℂ} {U₁ U₂ : Set ℂ}
    (hY₁ : IsTritronqueeSolution μ Y₁ U₁) (hY₂ : IsTritronqueeSolution μ Y₂ U₂) :
    Y₁ =ᶠ[tritronqueeFilter μ] Y₂ := by
  rw [tritronqueeFilter_apply, Filter.eventuallyEq_iff_exists_mem]
  refine ⟨{x | Y₁ x = Y₂ x}, ?_, fun _ hx ↦ hx⟩
  change ∀ᶠ x in ⨆ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)),
      Asymptotics.closedSectorAtInfFilter 0 δ, Y₁ x = Y₂ x
  rw [Filter.eventually_iSup]; intro δ; rw [Filter.eventually_iSup]; intro hδ
  let θ : ℝ := 2 * Real.pi / ((μ : ℝ) + 2); let δ' : ℝ := (δ + θ) / 2
  have hδ_lt_δ' : δ < δ' := by dsimp only [δ']; linarith [hδ.2]
  have hδ'_mem : δ' ∈ Set.Ico (0 : ℝ) θ :=
    ⟨hδ.1.trans hδ_lt_δ'.le, by dsimp only [δ']; linarith [hδ.2]⟩
  have hY₁' := hY₁; have hY₂' := hY₂; rw [isTritronqueeSolution_iff] at hY₁' hY₂'
  obtain ⟨R₁, hR₁, hsub₁, _⟩ := hY₁'.2 δ' hδ'_mem; obtain ⟨R₂, _, hsub₂, _⟩ := hY₂'.2 δ' hδ'_mem
  let Rm : ℝ := max R₁ R₂; have hRm_pos : 0 < Rm := hR₁.trans_le (le_max_left _ _)
  have hθ_pi : θ ≤ Real.pi := by
    dsimp only [θ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (μ : ℝ) + 2)]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) μ]
  have heq_W := tritronquee_eqOn hY₁ hY₂ (Complex.isOpen_truncatedRotatedOpenSector 0 δ' Rm)
    (isPreconnected_truncatedRotatedOpenSector_zero (hδ'_mem.2.le.trans hθ_pi) hRm_pos.le)
    (fun _ hx ↦ ⟨hsub₁ (Complex.truncatedRotatedClosedSector_mono le_rfl (le_max_left _ _)
        (Complex.truncatedRotatedOpenSector_subset_truncatedRotatedClosedSector _ _ _ hx)),
      hsub₂ (Complex.truncatedRotatedClosedSector_mono le_rfl (le_max_right _ _)
        (Complex.truncatedRotatedOpenSector_subset_truncatedRotatedClosedSector _ _ _ hx))⟩)
    (x₀ := Rm + 1) (by linarith) fun x hx ↦ ofReal_mem_truncatedRotatedOpenSector_zero
      (by linarith [hδ.1, hδ_lt_δ']) (by linarith) (by linarith)
  exact Asymptotics.eventually_closedSectorAtInfFilter_iff.mpr ⟨Rm + 1, fun _ hx ↦
    heq_W (Complex.truncatedRotatedClosedSector_subset_truncatedRotatedOpenSector
      hδ_lt_δ' hRm_pos.le (by linarith) hx)⟩

/-- Existence and uniqueness of the tritronquée germ along `tritronqueeFilter μ` (`1 ≤ μ`). -/
theorem existsUnique_tritronquee_germ {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃! g : Filter.Germ (tritronqueeFilter μ) ℂ, IsTritronqueeGerm μ g := by
  obtain ⟨Y, U, hY⟩ := exists_tritronquee_solution hμ
  refine ⟨(Y : Filter.Germ (tritronqueeFilter μ) ℂ),
    (isTritronqueeGerm_iff μ _).mpr ⟨Y, U, hY, rfl⟩, fun g hg ↦ ?_⟩
  dsimp only at hg; rw [isTritronqueeGerm_iff] at hg; obtain ⟨Y', U', hY', rfl⟩ := hg
  exact Filter.Germ.coe_eq.mpr (tritronquee_eventuallyEq hY' hY)

private lemma painleveSymmetryFactor_eq_exp (μ : ℕ) (n : ℤ) :
    painleveSymmetryFactor μ n =
      Complex.exp (((-(2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2)) : ℝ) : ℂ) * Complex.I) := by
  rw [painleveSymmetryFactor_apply]; push_cast; ring_nf

private lemma painleveSymmetryFactor_mul_mem_truncatedRotatedClosedSector (θ₀ δ R : ℝ) (μ : ℕ)
    (n : ℤ) {x : ℂ} (hx : x ∈ Complex.truncatedRotatedClosedSector
      (θ₀ + 2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2)) δ R) :
    painleveSymmetryFactor μ n * x ∈ Complex.truncatedRotatedClosedSector θ₀ δ R := by
  rw [Complex.mem_truncatedRotatedClosedSector_iff] at hx ⊢
  rw [painleveSymmetryFactor_eq_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ⟨hx.1, by simpa only [add_neg_cancel_right] using
    (Complex.exp_mul_I_mul_mem_rotatedClosedSector_iff (θ₀ + 2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2))
      δ (-(2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2))) x).mpr hx.2⟩

/-- Algebraic rotation identity for `painleveSectorScale` under the discrete symmetry. -/
theorem painleveSymmetryFactor_mul_painleveSectorScale (θ₀ : ℝ) (μ k : ℕ) (n : ℤ) (x : ℂ) :
    painleveSymmetryFactor μ n * painleveSectorScale θ₀ μ k (painleveSymmetryFactor μ n * x) =
      (-1 : ℂ) ^ n *
        painleveSectorScale (θ₀ + 2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2)) μ k x := by
  let θ_n : ℝ := 2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2); let ζ : ℂ := painleveSymmetryFactor μ n
  have hζ_eq : ζ = Complex.exp (-((θ_n : ℂ) * Complex.I)) := by
    dsimp only [ζ, θ_n]; rw [painleveSymmetryFactor_eq_exp]; push_cast; ring_nf
  have harg_mul : (μ : ℝ) / 2 * θ_n + θ_n = (n : ℝ) * Real.pi := by
    dsimp only [θ_n]; field_simp [(by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne']
  have hexp_n : Complex.exp (-((n : ℝ) * Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ n := by
    rw [show -((n : ℝ) * Real.pi : ℂ) * Complex.I = ((-n : ℤ) : ℂ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow,
      inv_neg, inv_one]
  have hbranch : ζ * sectorBranchPow θ₀ ((μ : ℝ) / 2) (ζ * x) =
      (-1 : ℂ) ^ n * sectorBranchPow (θ₀ + θ_n) ((μ : ℝ) / 2) x := by
    rw [sectorBranchPow_apply, sectorBranchPow_apply]
    have hinner : ζ * x * Complex.exp (-((θ₀ : ℂ) * Complex.I)) =
        x * Complex.exp (-(((θ₀ + θ_n : ℝ) : ℂ) * Complex.I)) := by
      rw [hζ_eq, mul_assoc, mul_left_comm _ x, ← Complex.exp_add]; congr 3; push_cast; ring
    have houter : ζ * Complex.exp ((((μ : ℝ) / 2 * θ₀ : ℝ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ n * Complex.exp ((((μ : ℝ) / 2 * (θ₀ + θ_n) : ℝ) : ℂ) * Complex.I) := by
      have hc : (n : ℂ) * (Real.pi : ℂ) = (μ : ℂ) / 2 * (θ_n : ℂ) + (θ_n : ℂ) := by
        have h := congrArg Complex.ofReal harg_mul.symm; push_cast at h; exact h
      rw [hζ_eq, ← Complex.exp_add, ← hexp_n, ← Complex.exp_add]; congr 1; push_cast; rw [hc]; ring
    rw [hinner, ← mul_assoc, houter, mul_assoc]
  have hden : (ζ * x) ^ ((μ + 2) * k) = x ^ ((μ + 2) * k) := by
    rw [mul_pow, pow_mul, painleveSymmetryFactor_pow μ n, one_pow, one_mul]
  change ζ * painleveSectorScale θ₀ μ k (ζ * x) = (-1 : ℂ) ^ n * painleveSectorScale _ μ k x
  rw [painleveSectorScale_apply, painleveSectorScale_apply, ← mul_div_assoc, hbranch, hden,
    mul_div_assoc]

private lemma tendsto_painleveSymmetryFactor_mul_closedSector (θ₀ δ : ℝ) (μ : ℕ) (n : ℤ) :
    Tendsto (fun x : ℂ ↦ painleveSymmetryFactor μ n * x)
      (Asymptotics.closedSectorAtInfFilter (θ₀ + 2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2)) δ)
      (Asymptotics.closedSectorAtInfFilter θ₀ δ) := by
  rw [Filter.tendsto_def]; intro s hs
  obtain ⟨R, hR⟩ := Asymptotics.eventually_closedSectorAtInfFilter_iff.mp hs
  exact Asymptotics.eventually_closedSectorAtInfFilter_iff.mpr ⟨R, fun _ hx ↦
    hR _ (painleveSymmetryFactor_mul_mem_truncatedRotatedClosedSector θ₀ δ R μ n hx)⟩

/-- Discrete symmetry for tronquée solutions: `rotatedPainleveSol μ n Y` solves
$\mathrm{P}_{\mathrm{II}}(\mu)$ on the rotated domain `{x | painleveSymmetryFactor μ n * x ∈ U}`,
has the rotated all-orders Poincaré expansion with sign `(-1)^n`, and `(-1)^n • Y_n` is an
`IsTronqueeSolution` on the rotated sector centered at `θ₀ + 2π n / (μ + 2)`. -/
theorem IsTronqueeSolution.rotated {μ : ℕ} {θ₀ δ : ℝ} {Y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsTronqueeSolution μ θ₀ δ Y U) (n : ℤ) :
    let θ_n : ℝ := 2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2)
    let V : Set ℂ := {x : ℂ | painleveSymmetryFactor μ n * x ∈ U}
    IsComplexPainleveIIMuOn μ (rotatedPainleveSol μ n Y) V ∧
    Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter (θ₀ + θ_n) δ)
      (painleveSectorScale (θ₀ + θ_n) μ) (rotatedPainleveSol μ n Y)
      (fun k ↦ (-1 : ℂ) ^ n * painleveFormalCoeff μ k) ∧
    IsTronqueeSolution μ (θ₀ + θ_n) δ (fun x ↦ (-1 : ℂ) ^ n * rotatedPainleveSol μ n Y x) V := by
  intro θ_n V; rw [isTronqueeSolution_iff] at hy; rcases hy with ⟨R, hR, hsub, hode, hexp⟩
  have hV_ode : IsComplexPainleveIIMuOn μ (rotatedPainleveSol μ n Y) V := hode.rotated μ n
  have hexp_rot : Asymptotics.HasAllOrdersPoincareExpansion
      (Asymptotics.closedSectorAtInfFilter (θ₀ + θ_n) δ)
      (painleveSectorScale (θ₀ + θ_n) μ) (rotatedPainleveSol μ n Y)
      (fun k ↦ (-1 : ℂ) ^ n * painleveFormalCoeff μ k) := fun N ↦ by
    rw [Asymptotics.hasPoincareExpansion_iff]
    have hbig := ((Asymptotics.hasPoincareExpansion_iff.mp (hexp N)).comp_tendsto
      (tendsto_painleveSymmetryFactor_mul_closedSector θ₀ δ μ n)).const_mul_left
      (painleveSymmetryFactor μ n)
    have hsum : ∀ x : ℂ, painleveSymmetryFactor μ n * (Y (painleveSymmetryFactor μ n * x) -
          ∑ k ∈ Finset.range N, painleveSectorScale θ₀ μ k (painleveSymmetryFactor μ n * x) •
            painleveFormalCoeff μ k) = rotatedPainleveSol μ n Y x - ∑ k ∈ Finset.range N,
          painleveSectorScale (θ₀ + θ_n) μ k x • ((-1 : ℂ) ^ n * painleveFormalCoeff μ k) :=
      fun x ↦ by
        rw [mul_sub, Finset.mul_sum, rotatedPainleveSol_apply]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, painleveSymmetryFactor_mul_painleveSectorScale]
        ring
    refine (hbig.congr hsum fun _ ↦ rfl).trans
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_))
    have hζ_norm : ‖painleveSymmetryFactor μ n‖ = 1 := by
      rw [painleveSymmetryFactor_eq_exp, Complex.norm_exp_ofReal_mul_I]
    have h1 := congrArg norm (painleveSymmetryFactor_mul_painleveSectorScale θ₀ μ N n x)
    rw [norm_mul, hζ_norm, one_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul] at h1
    dsimp only [Function.comp_def]; rw [h1, one_mul]
  have hneg_ode : IsComplexPainleveIIMuOn μ
      (fun x ↦ (-1 : ℂ) ^ n * rotatedPainleveSol μ n Y x) V := by
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (-1 : ℂ) ^ (m + m) = 1 := by rw [← two_mul, zpow_mul]; simp
      simpa only [h1, one_mul] using hV_ode
    · have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [zpow_add₀ (by norm_num), zpow_mul]; simp
      rw [show (fun x ↦ (-1 : ℂ) ^ (2 * m + 1) * rotatedPainleveSol μ (2 * m + 1) Y x) =
          -rotatedPainleveSol μ (2 * m + 1) Y by ext x; rw [h1, neg_one_mul, Pi.neg_apply]]
      exact hV_ode.neg
  refine ⟨hV_ode, hexp_rot, (isTronqueeSolution_iff _ _ _ _ _).mpr ⟨R, hR, fun _ hx ↦
    hsub (painleveSymmetryFactor_mul_mem_truncatedRotatedClosedSector θ₀ δ R μ n hx), hneg_ode,
    fun N ↦ ((hexp_rot N).const_smul ((-1 : ℂ) ^ n)).congr_coeff fun k _ ↦ by
      rw [smul_eq_mul, ← mul_assoc, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; simp⟩⟩

/-- Discrete symmetry for tritronquée solutions: `rotatedPainleveSol μ n Y` is a rotated
tritronquée solution centered on the ray `arg x = 2π n / (μ + 2)`. -/
theorem IsTritronqueeSolution.rotated {μ : ℕ} {Y : ℂ → ℂ} {U : Set ℂ}
    (hY : IsTritronqueeSolution μ Y U) (n : ℤ) :
    let θ_n : ℝ := 2 * Real.pi * (n : ℝ) / ((μ : ℝ) + 2)
    let V : Set ℂ := {x : ℂ | painleveSymmetryFactor μ n * x ∈ U}
    IsComplexPainleveIIMuOn μ (rotatedPainleveSol μ n Y) V ∧
    ∀ δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi / ((μ : ℝ) + 2)),
      IsTronqueeSolution μ θ_n δ (fun x ↦ (-1 : ℂ) ^ n * rotatedPainleveSol μ n Y x) V ∧
      ∃ R > (0 : ℝ), Complex.truncatedRotatedClosedSector θ_n δ R ⊆ V ∧
        Asymptotics.HasAllOrdersPoincareExpansion (Asymptotics.closedSectorAtInfFilter θ_n δ)
          (painleveSectorScale θ_n μ) (rotatedPainleveSol μ n Y)
          (fun k ↦ (-1 : ℂ) ^ n * painleveFormalCoeff μ k) := by
  intro θ_n V; refine ⟨((isTritronqueeSolution_iff μ Y U).mp hY).1.rotated μ n, fun δ hδ ↦ ?_⟩
  have htr := (hY.isTronqueeSolution hδ).rotated n
  have htr1 := htr.2.1; have htr2 := htr.2.2; rw [zero_add] at htr1 htr2
  obtain ⟨R, hR, hsub, _⟩ := (isTronqueeSolution_iff _ _ _ _ _).mp htr2
  exact ⟨htr2, R, hR, hsub, htr1⟩

end Prop36TritronqueeAndSymmetry

/-! ### 4. Negative-Real-Axis Oscillatory Decay (`eq:expOscillatory`) -/

section Section2OscillatoryAtBot

private lemma odd_neg_real_ode {μ : ℕ} (hμ : Odd μ) {x₀ : ℝ} (_hx₀ : 0 < x₀) {y : ℝ → ℝ}
    (hy_ode : ∀ x ≤ -x₀, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x) : ∀ x ≤ -x₀,
    deriv (deriv y) x + ((1 : ℝ) ^ 2 * (-x) ^ (μ : ℝ)) * y x = (2 * y x ^ 2) * y x := fun x hx ↦ by
  have hx_pow : x ^ μ = -((-x) ^ μ) := by
    rw [show x = (-1 : ℝ) * (-x) by ring, mul_pow, hμ.neg_one_pow]; ring
  rw [hy_ode x hx, hx_pow, one_pow, one_mul, Real.rpow_natCast]; ring

private lemma integrableOn_rpow_mul_sq_Iic {μ : ℕ} (hμ3 : 3 ≤ μ) {x₀ M : ℝ} (hx₀ : 0 < x₀)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Iic (-x₀))) (hy_bdd : ∀ x ≤ -x₀, |y x| ≤ M) :
    IntegrableOn (fun x ↦ (-x) ^ (-(μ : ℝ) / 2) * y x ^ 2) (Iic (-x₀)) := by
  have h_c : ContinuousOn (fun x ↦ (-x) ^ (-(μ : ℝ) / 2) * y x ^ 2) (Iic (-x₀)) :=
    (continuousOn_id.neg.rpow_const fun x hx ↦
      Or.inl (by linarith [Set.mem_Iic.mp hx] : -x ≠ 0)).mul (hy_cont.pow 2)
  have hpos_int : IntegrableOn (fun t : ℝ ↦ M ^ 2 * t ^ (-(μ : ℝ) / 2)) (Ici x₀) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi ((integrableOn_Ioi_rpow_of_lt
      (by linarith [show (3 : ℝ) ≤ (μ : ℝ) from by exact_mod_cast hμ3]) hx₀).const_mul (M ^ 2))
  have hdom : IntegrableOn (fun x : ℝ ↦ M ^ 2 * (-x) ^ (-(μ : ℝ) / 2)) (Iic (-x₀)) :=
    (show (Neg.neg : ℝ → ℝ) ⁻¹' Ici x₀ = Iic (-x₀) by ext x; simp [Set.mem_Iic]) ▸
      ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_int
  refine hdom.mono' (h_c.aestronglyMeasurable measurableSet_Iic) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hnx : 0 ≤ -x := by linarith [Set.mem_Iic.mp hx]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnx _) (sq_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((hy_bdd x hx).trans (le_abs_self M))) (Real.rpow_nonneg hnx _)

/-- Integrable-perturbation variant of oscillatory asymptotics along `(-∞, -x₀]` for odd
`μ ≥ 1`. -/
theorem exists_oscillatory_asymptotics_atBot_of_integrable {μ : ℕ} (hμ_odd : Odd μ) {x₀ : ℝ}
    (hx₀ : 0 < x₀) {y : ℝ → ℝ} (hy_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 y x)
    (hy_ode : ∀ x ≤ -x₀, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x)
    (hy_int : IntegrableOn (fun x ↦ (-x) ^ (-(μ : ℝ) / 2) * y x ^ 2) (Iic (-x₀))) :
    ∃ A ≥ (0 : ℝ), ∃ φ₀ : ℝ, Tendsto (fun x : ℝ ↦ (-x) ^ ((μ : ℝ) / 4) * y x -
      A * Real.sin (ODE.lgPowerPhase 1 μ (-x) - φ₀)) atBot (𝓝 0) := by
  have hy_cont : ContinuousOn y (Iic (-x₀)) :=
    fun x hx ↦ (hy_c2 x hx).continuousAt.continuousWithinAt
  have hg_int' : IntegrableOn (fun x ↦ (-x) ^ (-(μ : ℝ) / 2) * |2 * y x ^ 2|) (Iic (-x₀)) :=
    IntegrableOn.congr_fun (hy_int.const_mul 2)
      (fun x _ ↦ by rw [abs_of_nonneg (by positivity)]; ring) measurableSet_Iic
  exact ODE.exists_wkb_oscillatory_power_neg_real one_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) μ]) hx₀ (continuousOn_const.mul (hy_cont.pow 2))
    hg_int' hy_c2 (odd_neg_real_ode hμ_odd hx₀ hy_ode)

/-- Negative-real-axis oscillatory asymptotics for odd `μ ≥ 3`: every bounded `C²` solution of
$\mathrm{P}_{\mathrm{II}}(\mu)$ on `(-∞, -x₀]` (`x₀ > 0`) satisfies
`(-x)^{μ/4} y(x) - A sin((2/(μ+2)) (-x)^{(μ+2)/2} - φ₀) → 0` as `x → -∞`. -/
theorem exists_oscillatory_asymptotics_atBot_of_bounded {μ : ℕ} (hμ_odd : Odd μ) (hμ3 : 3 ≤ μ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {y : ℝ → ℝ} (hy_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 y x)
    (hy_ode : ∀ x ≤ -x₀, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x)
    (hy_bdd : ∃ M : ℝ, ∀ x ≤ -x₀, |y x| ≤ M) : ∃ A ≥ (0 : ℝ), ∃ φ₀ : ℝ,
      Tendsto (fun x : ℝ ↦ (-x) ^ ((μ : ℝ) / 4) * y x -
        A * Real.sin (ODE.lgPowerPhase 1 μ (-x) - φ₀)) atBot (𝓝 0) :=
  exists_oscillatory_asymptotics_atBot_of_integrable hμ_odd hx₀ hy_c2 hy_ode
    (integrableOn_rpow_mul_sq_Iic hμ3 hx₀ (fun x hx ↦ (hy_c2 x hx).continuousAt.continuousWithinAt)
      hy_bdd.choose_spec)

/-- Nonnegative decaying-solution vanishing on `(-∞, -x₀]` for odd `μ ≥ 3`: any `C²`
solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ on `(-∞, -x₀]` that stays nonnegative and satisfies
`y(x) → 0` as `x → -∞` must vanish identically on `(-∞, -x₀]`. -/
theorem eq_zero_of_decaying_nonneg_atBot_of_odd {μ : ℕ} (hμ_odd : Odd μ) (hμ3 : 3 ≤ μ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {y : ℝ → ℝ} (hy_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 y x)
    (hy_ode : ∀ x ≤ -x₀, deriv (deriv y) x = 2 * y x ^ 3 + x ^ μ * y x)
    (hy_nonneg : ∀ x ≤ -x₀, 0 ≤ y x) (hy_zero : Tendsto y atBot (𝓝 0)) : ∀ x ≤ -x₀, y x = 0 := by
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp (Metric.tendsto_nhds.mp hy_zero 1 zero_lt_one)
  have hy_cont : ContinuousOn y (Iic (-x₀)) :=
    fun x hx ↦ (hy_c2 x hx).continuousAt.continuousWithinAt
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn ⟨-x₀, neg_le_neg (le_max_left _ _), le_rfl⟩
    (hy_cont.norm.mono fun _ hx ↦ hx.2 : ContinuousOn (fun x ↦ ‖y x‖) (Icc (-max x₀ (-B)) (-x₀)))
  let M : ℝ := max 1 ‖y xm‖
  have hy_bdd : ∀ x ≤ -x₀, |y x| ≤ M := fun x hx ↦ by
    rcases le_or_gt x (-max x₀ (-B)) with hle | hgt
    · have hlt := hB x (hle.trans (by linarith [le_max_right x₀ (-B)]))
      rw [Real.dist_eq, sub_zero] at hlt; exact hlt.le.trans (le_max_left _ _)
    · exact (hxm ⟨hgt.le, hx⟩).trans (le_max_right _ _)
  obtain ⟨A, hA0, φ₀, hosc⟩ :=
    exists_oscillatory_asymptotics_atBot_of_bounded hμ_odd hμ3 hx₀ hy_c2 hy_ode ⟨M, hy_bdd⟩
  have hA_zero : A = 0 := by
    by_contra hAne; have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAne)
    obtain ⟨X₁, hX₁⟩ :=
      Filter.eventually_atBot.mp (Metric.tendsto_nhds.mp hosc (A / 2) (half_pos hA_pos))
    let X : ℝ := max x₀ (-X₁); have hX_pos : 0 < X := hx₀.trans_le (le_max_left _ _)
    have hα : -2 < (μ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) μ]
    obtain ⟨k, hk⟩ :=
      exists_nat_gt ((ODE.lgPowerPhase 1 μ X - φ₀ - 3 * Real.pi / 2) / (2 * Real.pi))
    let ξ₀ : ℝ := 2 * Real.pi * (k : ℝ) + φ₀ + 3 * Real.pi / 2
    have hξ_ge : ODE.lgPowerPhase 1 μ X ≤ ξ₀ := by
      have hk' := (div_lt_iff₀ Real.two_pi_pos).mp hk; dsimp only [ξ₀]; linarith
    have hξ_pos : 0 < ξ₀ := (ODE.lgPowerPhase_pos one_pos hα hX_pos).trans_le hξ_ge
    let t : ℝ := ODE.lgPowerCoord 1 μ ξ₀
    have ht_ge_X : X ≤ t := by
      dsimp only [t]; rw [← ODE.lgPowerCoord_lgPowerPhase one_pos hα hX_pos,
        ODE.lgPowerCoord_apply, ODE.lgPowerCoord_apply]
      exact Real.rpow_le_rpow
        (mul_nonneg (by positivity) (ODE.lgPowerPhase_pos one_pos hα hX_pos).le)
        (mul_le_mul_of_nonneg_left hξ_ge (by positivity)) (by positivity)
    have hsin : Real.sin (ODE.lgPowerPhase 1 μ (-(-t)) - φ₀) = -1 := by
      rw [neg_neg, ODE.lgPowerPhase_lgPowerCoord one_pos hα hξ_pos, show ξ₀ - φ₀ =
        3 * Real.pi / 2 + ((k : ℤ) : ℝ) * (2 * Real.pi) by dsimp only [ξ₀]; push_cast; ring,
        Real.sin_add_int_mul_two_pi, show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]; ring
    have hdist := hX₁ (-t) ((neg_le_neg ht_ge_X).trans (by linarith [le_max_right x₀ (-X₁)]))
    rw [Real.dist_eq, sub_zero, hsin, mul_neg_one, sub_neg_eq_add] at hdist
    have hterm_nn : 0 ≤ (-(-t)) ^ ((μ : ℝ) / 4) * y (-t) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hX_pos.trans_le ht_ge_X]) _)
        (hy_nonneg (-t) ((neg_le_neg ht_ge_X).trans (neg_le_neg (le_max_left _ _))))
    linarith [(le_abs_self _).trans hdist.le]
  have hpow_zero : Tendsto (fun x : ℝ ↦ (-x) ^ ((μ : ℝ) / 4) • y x) atBot (𝓝 0) := by
    rw [hA_zero] at hosc; simpa only [zero_mul, sub_zero, smul_eq_mul] using hosc
  have hg_int : IntegrableOn (fun x : ℝ ↦ (-x) ^ (-(μ : ℝ) / 2) * ‖2 * y x ^ 2‖) (Iic (-x₀)) :=
    IntegrableOn.congr_fun ((integrableOn_rpow_mul_sq_Iic hμ3 hx₀ hy_cont hy_bdd).const_mul 2)
      (fun x _ ↦ by rw [Real.norm_of_nonneg (by positivity)]; ring) measurableSet_Iic
  exact ODE.eq_zero_of_wkb_oscillatory_power_neg_tendsto_zero one_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) μ]) hx₀
    (show ContinuousOn (fun x : ℝ ↦ 2 * y x ^ 2) (Iic (-x₀)) from
      continuousOn_const.mul (hy_cont.pow 2))
    hg_int hy_c2 (by simpa only [smul_eq_mul] using odd_neg_real_ode hμ_odd hx₀ hy_ode) hpow_zero

end Section2OscillatoryAtBot

end Papers.arxiv_2209_01523
