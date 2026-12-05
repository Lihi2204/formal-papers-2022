module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12418.EnergyPreHilbert

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Deny–Cartan Strong Completeness, Perfectness, and Cone Projection

This module establishes the Deny–Cartan completeness of the positive finite-energy cone
$\mathcal{E}^+_\alpha$ and orthogonal cone projection onto the strong energy closure
$\mathcal{E}'_A$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Deny–Cartan perfectness and strong completeness**: strong convergence in $\mathcal{E}^+_\alpha$
   (`TendstoStrongly`) implies vague convergence (`tendstoVaguely_of_tendstoStrongly`), every strong
   Cauchy sequence and every strong Cauchy filter on $\mathcal{E}^+_\alpha$ converges both strongly
   and vaguely to a unique limit in $\mathcal{E}^+_\alpha$.
2. **Strong energy closure $\mathcal{E}'_A$ and Hilbert cone projection**: convexity and strong
   completeness of $\mathcal{E}'_A$, vague identification $\mathcal{E}'_F = \mathcal{E}^+_F$ for
   closed sets $F$, and existence, uniqueness, and variational characterization of the orthogonal
   projection onto $\mathcal{E}'_A$ in $\mathcal{E}_\alpha$.

## Main declarations
* `Papers.arxiv_2202_12418.TendstoStrongly`,
  `Papers.arxiv_2202_12418.tendstoVaguely_of_tendstoStrongly`,
  `Papers.arxiv_2202_12418.existsUnique_tendstoStrongly_atTop_of_cauchy`,
  `Papers.arxiv_2202_12418.existsUnique_tendstoStrongly_of_cauchy`
* `Papers.arxiv_2202_12418.MemStrongEnergyClosure`,
  `Papers.arxiv_2202_12418.memStrongEnergyClosure_iff_of_isClosed`,
  `Papers.arxiv_2202_12418.existsUnique_memStrongEnergyClosure_projection`

## Source correspondence
* Section 2, `\label{sec-prel'}`: `TendstoStrongly`, `tendstoVaguely_of_tendstoStrongly`,
  `existsUnique_tendstoStrongly_atTop_of_cauchy`, `existsUnique_tendstoStrongly_of_cauchy`
* Section 3, Eq. `\label{pr-cl}`, Footnote `\label{Fo1}`:
  `MemStrongEnergyClosure`, `memStrongEnergyClosure_iff_of_isClosed`,
  `existsUnique_memStrongEnergyClosure_projection`

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported InnerProductSpace

/-! ### 1. Deny–Cartan strong completeness and perfectness of `ℰ⁺_α` -/

private theorem abs_integral_sub_le_of_compact_mass {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {M : ℝ≥0∞} (hM_top : M ≠ ⊤) (hμK : μ K ≤ M)
    {f g : C_c(EuclideanSpace ℝ (Fin n), ℝ)}
    (hfK : tsupport (f : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ K)
    (hgK : tsupport (g : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ K)
    {ε : ℝ} (hε : 0 ≤ ε) (hfg : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ M.toReal * ε := by
  have hsub : tsupport ((f - g : C_c(EuclideanSpace ℝ (Fin n), ℝ)) :
      EuclideanSpace ℝ (Fin n) → ℝ) ⊆ K :=
    (tsupport_sub (f : _ → ℝ) (g : _ → ℝ)).trans (union_subset hfK hgK)
  have hfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμK.trans_lt hM_top.lt_top⟩
  have heq : (∫ x, f x ∂μ) - (∫ x, g x ∂μ) = ∫ x in K, ((f - g : C_c(_, ℝ)) : _ → ℝ) x ∂μ := by
    rw [← integral_sub f.integrable g.integrable]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK ↦
      image_eq_zero_of_notMem_tsupport fun hxt ↦ hxK (hsub hxt)).symm
  rw [heq]
  calc |∫ x in K, ((f - g : C_c(_, ℝ)) : _ → ℝ) x ∂μ|
      = ‖∫ x, ((f - g : C_c(_, ℝ)) : _ → ℝ) x ∂(μ.restrict K)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ε * (μ.restrict K).real univ :=
        norm_integral_le_of_norm_le_const (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, coe_sub, Pi.sub_apply]; exact hfg x)
    _ = (μ K).toReal * ε := by rw [Measure.real_def, Measure.restrict_apply_univ, mul_comm]
    _ ≤ M.toReal * ε := mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM_top hμK) hε

private theorem exists_subseq_tendstoVaguely_of_compact_bdd {n : ℕ}
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))) [∀ k, IsLocallyFiniteMeasure (μs k)]
    (hbdd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ k, μs k K ≤ M) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ),
      ν.Regular ∧ IsLocallyFiniteMeasure ν ∧ StrictMono φ ∧
        TendstoVaguely atTop (fun j ↦ μs (φ j)) ν := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨D, hD⟩ := MeasureTheory.exists_countable_dense_compactlySupported (α := E)
  choose MD hMD_lt hMD using fun m : ℕ ↦ hbdd (tsupport (D m : E → ℝ)) (D m).hasCompactSupport
  let C : ℕ → ℝ := fun m ↦ (MD m).toReal * ‖(D m).toBoundedContinuousFunction‖
  have hD_le : ∀ m k, |∫ x, D m x ∂(μs k)| ≤ C m := fun m k ↦ by
    have hsub : |(∫ x, D m x ∂(μs k)) - ∫ x, (0 : C_c(E, ℝ)) x ∂(μs k)| ≤
        (MD m).toReal * ‖(D m).toBoundedContinuousFunction‖ :=
      abs_integral_sub_le_of_compact_mass (hMD_lt m).ne (hMD m k) subset_rfl
        (by simp) (norm_nonneg _) fun x ↦ by
          simpa [Real.norm_eq_abs] using
            BoundedContinuousFunction.norm_coe_le_norm (D m).toBoundedContinuousFunction x
    simpa [C] using hsub
  let X := ∀ m : ℕ, Icc (-C m) (C m)
  have : ∀ m : ℕ, CompactSpace (Icc (-C m) (C m)) :=
    fun _ ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨L, φ, hφ_mono, hφ_lim⟩ := SeqCompactSpace.tendsto_subseq
    (fun k : ℕ ↦ (fun m : ℕ ↦ ⟨∫ x, D m x ∂(μs k), abs_le.mp (hD_le m k)⟩ : X))
  have hφ_m : ∀ m : ℕ, Tendsto (fun j ↦ ∫ x, D m x ∂(μs (φ j))) atTop (𝓝 (L m).1) :=
    fun m ↦ continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hφ_lim m)
  have hcauchy : ∀ f : C_c(E, ℝ), CauchySeq (fun j ↦ ∫ x, f x ∂(μs (φ j))) := fun f ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hKc, hfK, hDf⟩ := hD f; obtain ⟨M, hM_lt, hMK⟩ := hbdd K hKc
    let δ : ℝ := ε / (3 * (M.toReal + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨m, hmK, hmf⟩ := hDf δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hφ_m m).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩; rw [Real.dist_eq]
    have hMδ : M.toReal * δ ≤ ε / 3 := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 := (abs_integral_sub_le_of_compact_mass hM_lt.ne (hMK (φ i)) hfK hmK hδ.le
      hmf).trans hMδ
    have h2 := (abs_integral_sub_le_of_compact_mass hM_lt.ne (hMK (φ j)) hfK hmK hδ.le
      hmf).trans hMδ
    have h3 : |(∫ x, D m x ∂(μs (φ i))) - (∫ x, D m x ∂(μs (φ j)))| < ε / 3 := by
      simpa [Real.dist_eq] using hN i hi j hj
    linarith [abs_sub_le (∫ x, f x ∂(μs (φ i))) (∫ x, D m x ∂(μs (φ i)))
        (∫ x, f x ∂(μs (φ j))),
      abs_sub_le (∫ x, D m x ∂(μs (φ i))) (∫ x, D m x ∂(μs (φ j)))
        (∫ x, f x ∂(μs (φ j))),
      abs_sub_comm (∫ x, f x ∂(μs (φ j))) (∫ x, D m x ∂(μs (φ j)))]
  choose Λfun hΛlim using fun f ↦ cauchySeq_tendsto_of_complete (hcauchy f)
  let Λ : C_c(E, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := Λfun
      map_add' := fun f g ↦ tendsto_nhds_unique (hΛlim (f + g)) <|
        ((hΛlim f).add (hΛlim g)).congr fun j ↦
          (integral_add f.integrable g.integrable).symm
      map_smul' := fun c f ↦ by
        simpa [smul_eq_mul] using tendsto_nhds_unique (hΛlim (c • f)) <| by
          simpa only [coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul] using
            tendsto_const_nhds.mul (hΛlim f) }
    fun f hf ↦ ge_of_tendsto' (hΛlim f) fun j ↦ integral_nonneg fun x ↦ hf x
  let ν : Measure E := RealRMK.rieszMeasure Λ
  exact ⟨ν, φ, inferInstance, inferInstance, hφ_mono,
    tendstoVaguely_iff.mpr fun f ↦ RealRMK.integral_rieszMeasure Λ f ▸ hΛlim f⟩

/-- Strong energy convergence of a filter-indexed family `μs` to `μ` in $\mathcal{E}^+_\alpha$.
-/
def TendstoStrongly {n : ℕ} (α : ℝ) {ι : Type*} (l : Filter ι)
    (μs : ι → Measure (EuclideanSpace ℝ (Fin n))) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Tendsto (fun i ↦ rieszEnergyDistSq n α (μs i) μ) l (𝓝 0)

theorem tendstoStrongly_def {n : ℕ} (α : ℝ) {ι : Type*} (l : Filter ι)
    (μs : ι → Measure (EuclideanSpace ℝ (Fin n))) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    TendstoStrongly α l μs μ = Tendsto (fun i ↦ rieszEnergyDistSq n α (μs i) μ) l (𝓝 0) := rfl

@[simp, grind =] theorem tendstoStrongly_iff {n : ℕ} {α : ℝ} {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    TendstoStrongly α l μs μ ↔ Tendsto (fun i ↦ rieszEnergyDistSq n α (μs i) μ) l (𝓝 0) :=
  Iff.rfl

private theorem gaussian_tail_le_of_rieszEnergy_le {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {B : ℝ≥0∞} (hB : B < ⊤) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR1 : 1 ≤ R) (hRz : 2 * ‖z‖ ≤ R)
    {ρ : Measure (EuclideanSpace ℝ (Fin n))}
    (hρ : IsFiniteRieszEnergy n α ρ) (hρB : rieszEnergy n α ρ ≤ B) :
    ∫⁻ x in {x | R < ‖x‖}, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂ρ ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) - α + ((n : ℝ) - α) ^ 2 / (4 * t)) * √B.toReal *
        (1 - Real.exp (-(t / 4)))⁻¹ * Real.exp (-(t / 4) * R ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin n); let β : ℝ := (n : ℝ) - α
  have hβ : 0 < β := sub_pos.mpr hαn; have := hρ.isLocallyFiniteMeasure
  let S : ℕ → Set E := fun m ↦ {x | R + (m : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ R + (m : ℝ) + 1}
  have hcov : {x : E | R < ‖x‖} ⊆ ⋃ m : ℕ, S m := fun x hx ↦ by
    refine mem_iUnion.mpr ⟨⌊‖x‖ - R⌋₊, ⟨?_, ?_⟩⟩
    · linarith [Nat.floor_le (sub_nonneg.mpr (le_of_lt (show R < ‖x‖ from hx)))]
    · linarith [Nat.lt_floor_add_one (‖x‖ - R)]
  let q : ℝ := Real.exp (-(t / 4))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le; have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K₀ : ℝ := Real.exp (β + β ^ 2 / (4 * t)) * √B.toReal * Real.exp (-(t / 4) * R ^ 2)
  have hshell : ∀ m : ℕ, ∫⁻ x in S m, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂ρ ≤
      ENNReal.ofReal (K₀ * q ^ m) := fun m ↦ by
    let u : ℝ := R + (m : ℝ)
    have hu1 : 1 ≤ u := le_trans hR1 (le_add_of_nonneg_right (Nat.cast_nonneg m))
    have hu_pos : 0 < u + 1 := by positivity
    have hpt : ∀ x ∈ S m, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ≤
        ENNReal.ofReal (Real.exp (-(t / 2) * u ^ 2)) := fun x hx ↦ by
      have hxz : u / 2 ≤ ‖x - z‖ := by
        have h1 := norm_sub_norm_le x z; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [hx.1]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hsq : (u / 2) ^ 2 ≤ ‖x - z‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x - z), hu1]) hxz
      nlinarith
    have hmass_sq : (ρ (closedBall 0 (u + 1))) ^ 2 ≤
        ENNReal.ofReal ((2 * (u + 1)) ^ β * B.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB.ne]
      exact (measure_closedBall_sq_le_rieszEnergy hαn hu_pos hρ 0).trans (mul_le_mul_right hρB _)
    have hmass : ρ (S m) ≤ ENNReal.ofReal ((2 * (u + 1)) ^ (β / 2) * √B.toReal) := by
      refine (measure_mono (fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2 :
        S m ⊆ closedBall 0 (u + 1))).trans ?_
      have hrp := ENNReal.rpow_le_rpow hmass_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hrp
      by_cases hB0 : B.toReal = 0
      · have hmass_eq0 : ρ (closedBall 0 (u + 1)) = 0 := by simpa [hB0] using hmass_sq
        simp [hmass_eq0]
      · have hBpos : 0 < B.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hB0)
        have hpos : 0 < (2 * (u + 1)) ^ β * B.toReal := by positivity
        have h1 : ENNReal.ofReal ((2 * (u + 1)) ^ β * B.toReal) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (((2 * (u + 1)) ^ β * B.toReal) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_pos hpos (p := 1 / 2)
        have h2 : ((2 * (u + 1)) ^ β * B.toReal) ^ (1 / 2 : ℝ) =
            (2 * (u + 1)) ^ (β / 2) * √B.toReal := by
          rw [Real.mul_rpow (Real.rpow_pos_of_pos (by positivity) _).le hBpos.le,
            ← Real.rpow_mul (by positivity), show β * (1 / 2 : ℝ) = β / 2 by ring,
            ← Real.sqrt_eq_rpow]
        exact hrp.trans_eq (h1.trans (congrArg ENNReal.ofReal h2))
    have hS_meas : MeasurableSet (S m) :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have halg : Real.exp (-(t / 2) * u ^ 2) * ((2 * (u + 1)) ^ (β / 2) * √B.toReal) ≤
        K₀ * q ^ m := by
      have h2u : (2 * (u + 1)) ^ (β / 2) ≤ Real.exp (β + (β / 2) * u) := by
        have hle : 2 * (u + 1) ≤ Real.exp 2 * Real.exp u := by
          have h_e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h_e2 : (4 : ℝ) ≤ Real.exp 2 := by
            have h11 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 : ℝ)]
          have h_u : 1 + u ≤ Real.exp u := by rw [add_comm]; exact Real.add_one_le_exp u
          nlinarith [Real.exp_pos u]
        calc (2 * (u + 1)) ^ (β / 2)
            ≤ (Real.exp (2 + u)) ^ (β / 2) :=
              Real.rpow_le_rpow (by positivity) (hle.trans_eq (Real.exp_add 2 u).symm)
                (by positivity)
          _ = Real.exp (β + (β / 2) * u) := by rw [← Real.exp_mul]; congr 1; ring
      have hexp_u : Real.exp (-(t / 2) * u ^ 2 + (β + (β / 2) * u)) ≤
          Real.exp (β + β ^ 2 / (4 * t)) * Real.exp (-(t / 4) * R ^ 2) * q ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq1 : 0 ≤ (t / 4) * (u - β / t) ^ 2 := by positivity
        have hexp1 : (t / 4) * (u - β / t) ^ 2 =
            (t / 4) * u ^ 2 - (β / 2) * u + β ^ 2 / (4 * t) := by field_simp [ht.ne']; ring
        have huR : R ^ 2 + (m : ℝ) ≤ u ^ 2 := by
          dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith
      calc Real.exp (-(t / 2) * u ^ 2) * ((2 * (u + 1)) ^ (β / 2) * √B.toReal)
          ≤ Real.exp (-(t / 2) * u ^ 2) * (Real.exp (β + (β / 2) * u) * √B.toReal) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2u (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        _ = Real.exp (-(t / 2) * u ^ 2 + (β + (β / 2) * u)) * √B.toReal := by
            rw [← mul_assoc, ← Real.exp_add]
        _ ≤ (Real.exp (β + β ^ 2 / (4 * t)) * Real.exp (-(t / 4) * R ^ 2) * q ^ m) *
              √B.toReal := mul_le_mul_of_nonneg_right hexp_u (Real.sqrt_nonneg _)
        _ = K₀ * q ^ m := by dsimp only [K₀]; ring
    calc ∫⁻ x in S m, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂ρ
        ≤ ∫⁻ _ in S m, ENNReal.ofReal (Real.exp (-(t / 2) * u ^ 2)) ∂ρ :=
          setLIntegral_mono' hS_meas hpt
      _ = ENNReal.ofReal (Real.exp (-(t / 2) * u ^ 2)) * ρ (S m) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(t / 2) * u ^ 2)) *
            ENNReal.ofReal ((2 * (u + 1)) ^ (β / 2) * √B.toReal) := mul_le_mul_right hmass _
      _ = ENNReal.ofReal (Real.exp (-(t / 2) * u ^ 2) *
            ((2 * (u + 1)) ^ (β / 2) * √B.toReal)) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (K₀ * q ^ m) := ENNReal.ofReal_le_ofReal halg
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  calc ∫⁻ x in {x | R < ‖x‖}, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂ρ
      ≤ ∫⁻ x in ⋃ m : ℕ, S m, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂ρ :=
        lintegral_mono_set hcov
    _ ≤ ∑' m : ℕ, ∫⁻ x in S m, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂ρ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (K₀ * q ^ m) := tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' m : ℕ, K₀ * q ^ m) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg hK₀_nn (pow_nonneg hq0 m))
          ((summable_geometric_of_lt_one hq0 hq1).mul_left K₀)).symm
    _ = ENNReal.ofReal (K₀ * (1 - q)⁻¹) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = _ := by dsimp only [K₀, q, β]; congr 1; ring

private theorem lintegral_gaussian_tendsto_of_tendstoVaguely {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ k, IsFiniteRieszEnergy n α (μs k)) (hν : IsFiniteRieszEnergy n α ν)
    {B : ℝ≥0∞} (hB : B < ⊤) (hBμ : ∀ k, rieszEnergy n α (μs k) ≤ B)
    (hBν : rieszEnergy n α ν ≤ B) (hvag : TendstoVaguely atTop μs ν)
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂(μs k)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (-2 * t * ‖x - z‖ ^ 2)) ∂ν)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hν.isLocallyFiniteMeasure; have : ∀ k, IsLocallyFiniteMeasure (μs k) :=
    fun k ↦ (hμs k).isLocallyFiniteMeasure
  let g : E → ℝ := fun x ↦ Real.exp (-2 * t * ‖x - z‖ ^ 2)
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ (Real.exp_pos _).le
  have hg_cont : Continuous g := Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  let C_tail : ℝ := Real.exp ((n : ℝ) - α + ((n : ℝ) - α) ^ 2 / (4 * t)) * √B.toReal *
    (1 - Real.exp (-(t / 4)))⁻¹
  have hC_tail_nn : 0 ≤ C_tail := by
    have hq1 : Real.exp (-(t / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [C_tail]; positivity
  have htail_lim : Tendsto (fun R : ℝ ↦ C_tail * Real.exp (-(t / 4) * R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -(t / 4) * R ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_pow_atTop two_ne_zero |>.comp tendsto_id)
    have h2 : Tendsto (fun R : ℝ ↦ C_tail * Real.exp (-(t / 4) * R ^ 2)) atTop (𝓝 (C_tail * 0)) :=
      (Real.tendsto_exp_atBot.comp h1).const_mul C_tail
    simpa only [mul_zero] using h2
  have hg_int : ∀ {ρ : Measure E}, IsFiniteRieszEnergy n α ρ → rieszEnergy n α ρ ≤ B →
      Integrable g ρ ∧
        ∀ R : ℝ, 1 ≤ R → 2 * ‖z‖ ≤ R →
          ∫ x in {x | R < ‖x‖}, g x ∂ρ ≤ C_tail * Real.exp (-(t / 4) * R ^ 2) :=
    fun {ρ} hρ hρB ↦ by
      have := hρ.isLocallyFiniteMeasure
      let R₀ : ℝ := max 1 (2 * ‖z‖)
      have htail0 := gaussian_tail_le_of_rieszEnergy_le hαn hB ht z
        (le_max_left 1 (2 * ‖z‖)) (le_max_right 1 (2 * ‖z‖)) hρ hρB
      have hball_lt : ∫⁻ x in closedBall (0 : E) R₀, ENNReal.ofReal (g x) ∂ρ < ⊤ :=
        (setLIntegral_mono' measurableSet_closedBall fun x _ ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
            (by nlinarith [sq_nonneg ‖x - z‖]))).trans_lt
          (by rw [setLIntegral_const, ENNReal.ofReal_one, one_mul]
              exact (isCompact_closedBall (0 : E) R₀).measure_lt_top)
      have htot_lt : ∫⁻ x, ENNReal.ofReal (g x) ∂ρ < ⊤ := by
        have hdisj : Disjoint (closedBall (0 : E) R₀) {x : E | R₀ < ‖x‖} :=
          Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ (not_lt.mpr (mem_closedBall_zero_iff.mp hx₁)) hx₂
        have hunion : closedBall (0 : E) R₀ ∪ {x : E | R₀ < ‖x‖} = univ := by
          ext x; simp [le_or_gt]
        calc ∫⁻ x, ENNReal.ofReal (g x) ∂ρ
            = ∫⁻ x in closedBall (0 : E) R₀ ∪ {x : E | R₀ < ‖x‖}, ENNReal.ofReal (g x) ∂ρ := by
              rw [hunion, Measure.restrict_univ]
          _ = (∫⁻ x in closedBall (0 : E) R₀, ENNReal.ofReal (g x) ∂ρ) +
                ∫⁻ x in {x | R₀ < ‖x‖}, ENNReal.ofReal (g x) ∂ρ :=
              lintegral_union (isOpen_lt continuous_const continuous_norm).measurableSet hdisj
          _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hball_lt, htail0.trans_lt ENNReal.ofReal_lt_top⟩
      have hint : Integrable g ρ := ⟨hg_cont.aestronglyMeasurable, by
        rw [HasFiniteIntegral]
        exact (lintegral_congr fun x ↦ Real.eNorm_of_nonneg (hg_nn x)).trans_lt htot_lt⟩
      refine ⟨hint, fun R hR1 hRz ↦ ?_⟩
      have htailR := gaussian_tail_le_of_rieszEnergy_le hαn hB ht z hR1 hRz hρ hρB
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint.integrableOn (.of_forall fun _ ↦ hg_nn _)]
      exact htailR
  have hμs_int : ∀ k, Integrable g (μs k) := fun k ↦ (hg_int (hμs k) (hBμ k)).1
  have hν_int : Integrable g ν := (hg_int hν hBν).1
  have h_real_lim : Tendsto (fun k ↦ ∫ x, g x ∂(μs k)) atTop (𝓝 (∫ x, g x ∂ν)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, hR_tail⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by positivity)
    let R₁ : ℝ := max (max 1 (2 * ‖z‖)) R
    have hR₁_1 : 1 ≤ R₁ := (le_max_left 1 (2 * ‖z‖)).trans (le_max_left _ R)
    have hR₁_z : 2 * ‖z‖ ≤ R₁ := (le_max_right 1 (2 * ‖z‖)).trans (le_max_left _ R)
    have hR₁_R : R ≤ R₁ := le_max_right _ R
    have hR_le : max 0 R ≤ R₁ := max_le (by linarith) hR₁_R
    have htail_val : C_tail * Real.exp (-(t / 4) * R₁ ^ 2) < ε / 4 := by
      have hexp_le : Real.exp (-(t / 4) * R₁ ^ 2) ≤ Real.exp (-(t / 4) * (max 0 R) ^ 2) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
        exact pow_le_pow_left₀ (le_max_left 0 R) hR_le 2
      have hbd := hR_tail (max 0 R) (le_max_right 0 R)
      rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hC_tail_nn (Real.exp_pos _).le)] at hbd
      exact (mul_le_mul_of_nonneg_left hexp_le hC_tail_nn).trans_lt hbd
    let χ : E → ℝ := fun x ↦ min 1 (max 0 (R₁ + 1 - ‖x‖))
    have hχ_cont : Continuous χ :=
      continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))
    have hχ_supp : HasCompactSupport χ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R₁ + 1))
        fun x hx ↦ ?_
      rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
      apply hx; dsimp only [χ]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    let φ : C_c(E, ℝ) := ⟨⟨fun x ↦ χ x * g x, hχ_cont.mul hg_cont⟩, hχ_supp.mul_right⟩
    have hφ_lim := tendstoVaguely_iff.mp hvag φ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
    have herr : ∀ {ρ : Measure E}, IsFiniteRieszEnergy n α ρ → rieszEnergy n α ρ ≤ B →
        Integrable g ρ → |(∫ x, g x ∂ρ) - (∫ x, φ x ∂ρ)| ≤ C_tail * Real.exp (-(t / 4) * R₁ ^ 2) :=
      fun {ρ} hρ hρB hρ_int ↦ by
        have := hρ.isLocallyFiniteMeasure
        have hφ_int : Integrable φ ρ := φ.integrable
        rw [← integral_sub hρ_int hφ_int]
        have hdiff_nn : ∀ x : E, 0 ≤ g x - φ x := fun x ↦ by
          change 0 ≤ g x - χ x * g x
          have hχ1 : χ x ≤ 1 := min_le_left _ _
          nlinarith [hg_nn x]
        rw [abs_of_nonneg (integral_nonneg hdiff_nn)]
        have hdiff_le : ∀ x : E, g x - φ x ≤ {x : E | R₁ < ‖x‖}.indicator g x := fun x ↦ by
          by_cases hx : R₁ < ‖x‖
          · rw [indicator_of_mem hx]
            have hχ0 : 0 ≤ χ x := le_min zero_le_one (le_max_left _ _)
            change g x - χ x * g x ≤ g x; nlinarith [hg_nn x]
          · push Not at hx
            have hχ1 : χ x = 1 := by
              dsimp only [χ]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
            change g x - χ x * g x ≤ _
            rw [hχ1, one_mul, sub_self, indicator_of_notMem (not_lt.mpr hx)]
        have hind_int : Integrable ({x : E | R₁ < ‖x‖}.indicator g) ρ :=
          hρ_int.indicator (isOpen_lt continuous_const continuous_norm).measurableSet
        calc ∫ x, (g x - φ x) ∂ρ ≤ ∫ x, {x : E | R₁ < ‖x‖}.indicator g x ∂ρ :=
              integral_mono (hρ_int.sub hφ_int) hind_int hdiff_le
          _ = ∫ x in {x | R₁ < ‖x‖}, g x ∂ρ :=
              integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet
          _ ≤ C_tail * Real.exp (-(t / 4) * R₁ ^ 2) := (hg_int hρ hρB).2 R₁ hR₁_1 hR₁_z
    have h1 := herr (hμs k) (hBμ k) (hμs_int k)
    have h2 := herr hν hBν hν_int
    have h3 : |(∫ x, φ x ∂(μs k)) - (∫ x, φ x ∂ν)| < ε / 2 := by simpa [Real.dist_eq] using hN k hk
    linarith [abs_sub_le (∫ x, g x ∂(μs k)) (∫ x, φ x ∂(μs k)) (∫ x, g x ∂ν),
      abs_sub_le (∫ x, φ x ∂(μs k)) (∫ x, φ x ∂ν) (∫ x, g x ∂ν),
      abs_sub_comm (∫ x, g x ∂ν) (∫ x, φ x ∂ν)]
  have hof_lim : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, g x ∂(μs k))) atTop
      (𝓝 (ENNReal.ofReal (∫ x, g x ∂ν))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real_lim
  rw [← ofReal_integral_eq_lintegral_ofReal hν_int (.of_forall hg_nn)]
  exact hof_lim.congr fun k ↦ ofReal_integral_eq_lintegral_ofReal (hμs_int k) (.of_forall hg_nn)

/-- **Cartan–Deny strong completeness of $\mathcal{E}^+_\alpha$ along Cauchy sequences**: for
$0 < \alpha < n$, every strong Cauchy sequence in $\mathcal{E}^+_\alpha$ converges both strongly and
vaguely to a unique measure $\mu \in \mathcal{E}^+_\alpha$. -/
theorem existsUnique_tendstoStrongly_atTop_of_cauchy {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ k, IsFiniteRieszEnergy n α (μs k))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, rieszEnergyDistSq n α (μs i) (μs j) < ε) :
    ∃! μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteRieszEnergy n α μ ∧ TendstoStrongly α atTop μs μ ∧ TendstoVaguely atTop μs μ := by
  let E := EuclideanSpace ℝ (Fin n); let σ := rieszFeatureMeasure n
  have h_uniq : ∀ {μ₁ μ₂}, IsFiniteRieszEnergy n α μ₁ → IsFiniteRieszEnergy n α μ₂ →
      TendstoStrongly α atTop μs μ₁ → TendstoStrongly α atTop μs μ₂ → μ₁ = μ₂ := by
    intro μ₁ μ₂ hμ₁ hμ₂ h1 h2
    have htri : ∀ k : ℕ, √(rieszEnergyDistSq n α μ₁ μ₂) ≤
        √(rieszEnergyDistSq n α μ₁ (μs k)) + √(rieszEnergyDistSq n α (μs k) μ₂) :=
      fun k ↦ sqrt_rieszEnergyDistSq_le_add hαn hμ₁ (hμs k) hμ₂
    have hlim : Tendsto (fun k ↦ √(rieszEnergyDistSq n α μ₁ (μs k)) +
        √(rieszEnergyDistSq n α (μs k) μ₂)) atTop (𝓝 0) := by
      have h1' : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (μs k) μ₁)) atTop (𝓝 0) := by
        have h' := Real.continuous_sqrt.continuousAt.tendsto.comp h1
        simpa only [Function.comp_def, Real.sqrt_zero] using h'
      have h2' : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (μs k) μ₂)) atTop (𝓝 0) := by
        have h' := Real.continuous_sqrt.continuousAt.tendsto.comp h2
        simpa only [Function.comp_def, Real.sqrt_zero] using h'
      have := h1'.add h2'; simp only [add_zero] at this
      refine this.congr fun k ↦ ?_
      have := (hμs k).isLocallyFiniteMeasure; have := hμ₁.isLocallyFiniteMeasure
      rw [rieszEnergyDistSq_comm μ₁ (μs k)]
    have hle0 : √(rieszEnergyDistSq n α μ₁ μ₂) ≤ 0 := ge_of_tendsto hlim (.of_forall htri)
    have h0 : rieszEnergyDistSq n α μ₁ μ₂ = 0 := by
      have hnn := rieszEnergyDistSq_nonneg hαn hμ₁ hμ₂
      nlinarith [Real.sqrt_nonneg (rieszEnergyDistSq n α μ₁ μ₂), Real.sq_sqrt hnn]
    exact (rieszEnergyDistSq_eq_zero_iff hα0 hαn hμ₁ hμ₂).mp h0
  -- Boundedness in energy:
  obtain ⟨N₀, hN₀⟩ := hcauchy 1 one_pos
  let B₀ : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    (fun i ↦ (rieszEnergy n α (μs i)).toReal)
  let Rbd : ℝ := max 0 (B₀ + 2 * √((rieszEnergy n α (μs N₀)).toReal + 1) + 2)
  have hB_le : ∀ k, rieszEnergy n α (μs k) ≤ ENNReal.ofReal Rbd := fun k ↦ by
    rw [← ENNReal.ofReal_toReal (hμs k).rieszEnergy_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right 0 _))
    by_cases hk : k ≤ N₀
    · have hle : (rieszEnergy n α (μs k)).toReal ≤ B₀ :=
        Finset.le_sup' (fun i ↦ (rieszEnergy n α (μs i)).toReal)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      have hnn : 0 ≤ √((rieszEnergy n α (μs N₀)).toReal + 1) := Real.sqrt_nonneg _
      linarith
    · push Not at hk
      let hFa : Fact (0 < α) := ⟨hα0⟩; let hFb : Fact (α < (n : ℝ)) := ⟨hαn⟩
      have htri : ‖FiniteEnergySignedMeasure.ofMeasure (μs k) (hμs k)‖ ≤
          ‖FiniteEnergySignedMeasure.ofMeasure (μs k) (hμs k) -
            FiniteEnergySignedMeasure.ofMeasure (μs N₀) (hμs N₀)‖ +
            ‖FiniteEnergySignedMeasure.ofMeasure (μs N₀) (hμs N₀)‖ := by
        calc ‖FiniteEnergySignedMeasure.ofMeasure (μs k) (hμs k)‖
            = ‖(FiniteEnergySignedMeasure.ofMeasure (μs k) (hμs k) -
                  FiniteEnergySignedMeasure.ofMeasure (μs N₀) (hμs N₀)) +
                FiniteEnergySignedMeasure.ofMeasure (μs N₀) (hμs N₀)‖ := by
                simp [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have hdiff1 : ‖FiniteEnergySignedMeasure.ofMeasure (μs k) (hμs k) -
          FiniteEnergySignedMeasure.ofMeasure (μs N₀) (hμs N₀)‖ ≤ 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), FiniteEnergySignedMeasure.norm_ofMeasure_sub_sq]
        exact (Real.sqrt_le_sqrt (hN₀ k hk.le N₀ le_rfl).le).trans_eq Real.sqrt_one
      have hk_sq : ‖FiniteEnergySignedMeasure.ofMeasure (μs k) (hμs k)‖ ^ 2 =
          (rieszEnergy n α (μs k)).toReal := by
        rw [FiniteEnergySignedMeasure.norm_sq_eq_rieszSignedInner,
          rieszSignedInner_ofMeasure, rieszEnergy_def]
      have hN₀_sq : ‖FiniteEnergySignedMeasure.ofMeasure (μs N₀) (hμs N₀)‖ ^ 2 =
          (rieszEnergy n α (μs N₀)).toReal := by
        rw [FiniteEnergySignedMeasure.norm_sq_eq_rieszSignedInner,
          rieszSignedInner_ofMeasure, rieszEnergy_def]
      have hN₀_n : ‖FiniteEnergySignedMeasure.ofMeasure (μs N₀) (hμs N₀)‖ ≤
          √((rieszEnergy n α (μs N₀)).toReal + 1) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hN₀_sq]
        exact Real.sqrt_le_sqrt (by linarith)
      have hB₀_nn : 0 ≤ B₀ := (ENNReal.toReal_nonneg).trans
        (Finset.le_sup' (fun i ↦ (rieszEnergy n α (μs i)).toReal)
          (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
      have h_est : ‖FiniteEnergySignedMeasure.ofMeasure (μs k) (hμs k)‖ ≤
          1 + √((rieszEnergy n α (μs N₀)).toReal + 1) := by linarith
      have h_sq_est : (rieszEnergy n α (μs k)).toReal ≤
          (1 + √((rieszEnergy n α (μs N₀)).toReal + 1)) ^ 2 := by
        rw [← hk_sq]; exact pow_le_pow_left₀ (norm_nonneg _) h_est 2
      have h_sqrt_sq : (√((rieszEnergy n α (μs N₀)).toReal + 1)) ^ 2 =
          (rieszEnergy n α (μs N₀)).toReal + 1 :=
        Real.sq_sqrt (by positivity)
      have hN₀_le : (rieszEnergy n α (μs N₀)).toReal ≤ B₀ :=
        Finset.le_sup' (fun i ↦ (rieszEnergy n α (μs i)).toReal)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))
      nlinarith [Real.sqrt_nonneg ((rieszEnergy n α (μs N₀)).toReal + 1)]
  have : ∀ k, IsLocallyFiniteMeasure (μs k) := fun k ↦ (hμs k).isLocallyFiniteMeasure
  obtain ⟨ν, φ, _, _, hφ_mono, hφ_vag⟩ :=
    exists_subseq_tendstoVaguely_of_compact_bdd μs fun K hK ↦ by
      obtain ⟨M, hM_lt, hMK⟩ :=
        exists_measure_compact_le_of_rieszEnergy_le hαn hK ENNReal.ofReal_lt_top
      exact ⟨M, hM_lt, fun k ↦ hMK (μs k) (hμs k) (hB_le k)⟩
  have hν_fin : IsFiniteRieszEnergy n α ν := ⟨inferInstance,
    (rieszEnergy_le_liminf_of_tendstoVaguely hφ_vag).trans_lt <|
      (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ hB_le (φ j))).trans_lt
        ENNReal.ofReal_lt_top⟩
  have hL2_cauchy : CauchySeq (fun k ↦ rieszLpFeature hαn (hμs k)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
      ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hμs i) (hμs j)]
    exact (Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hμs i) (hμs j)) (hN i hi j hj)).trans_eq
      (Real.sqrt_sq hε.le)
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hL2_cauchy
  have hsub_ae : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ p ∂σ, Tendsto (fun j ↦ (rieszLpFeature hαn (hμs (φ (ψ j))) : ℝ × E → ℝ) p)
        atTop (𝓝 ((w : ℝ × E → ℝ) p)) := by
    have hL2_sub := hw_lim.comp hφ_mono.tendsto_atTop
    have h_inMeas := tendstoInMeasure_of_tendsto_Lp hL2_sub
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ := h_inMeas.exists_seq_tendsto_ae
    exact ⟨ψ, hψ_mono, hψ_ae⟩
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hsub_ae
  have hφψ_vag : TendstoVaguely atTop (fun j ↦ μs (φ (ψ j))) ν := fun f ↦
    (tendstoVaguely_iff.mp hφ_vag f).comp hψ_mono.tendsto_atTop
  have hw_eq : w = rieszLpFeature hαn hν_fin := by
    refine Lp.ext ?_
    have hν_ae : ∀ᵐ p ∂σ, Tendsto (fun j ↦
        (rieszLpFeature hαn (hμs (φ (ψ j))) : ℝ × E → ℝ) p) atTop
        (𝓝 (rieszRealFeature n α ν p)) := by
      have hae_meas : ∀ᵐ p ∂σ, 0 < p.1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      have hae_fin : ∀ᵐ p ∂σ, ∀ j,
          (rieszLpFeature hαn (hμs (φ (ψ j))) : ℝ × E → ℝ) p =
            rieszRealFeature n α (μs (φ (ψ j))) p :=
        ae_all_iff.mpr fun j ↦ coeFn_rieszLpFeature hαn (hμs (φ (ψ j)))
      filter_upwards [hae_meas, hae_fin] with p hp_pos hp_eq
      have h_eq' : (fun j ↦ (rieszLpFeature hαn (hμs (φ (ψ j))) : ℝ × E → ℝ) p) =
          fun j ↦ rieszRealFeature n α (μs (φ (ψ j))) p := funext fun j ↦ hp_eq j
      rw [h_eq', rieszRealFeature_def, rieszGaussianFeature_def]
      have hlim_le : rieszEnergy n α ν ≤ ENNReal.ofReal Rbd :=
        (rieszEnergy_le_liminf_of_tendstoVaguely hφ_vag).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ hB_le (φ j)))
      have hlint_lim := lintegral_gaussian_tendsto_of_tendstoVaguely hαn
        (fun j ↦ hμs (φ (ψ j))) hν_fin ENNReal.ofReal_lt_top (fun j ↦ hB_le (φ (ψ j)))
        hlim_le hφψ_vag hp_pos p.2
      have htop_lim : Tendsto (fun j ↦ rieszGaussianFeature n α (μs (φ (ψ j))) p) atTop
          (𝓝 (rieszGaussianFeature n α ν p)) :=
        ENNReal.Tendsto.const_mul hlint_lim (Or.inr ENNReal.ofReal_ne_top)
      have hν_fin_p : rieszGaussianFeature n α ν p ≠ ⊤ := by
        have hbd1 : ENNReal.ofReal (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) *
            (4 * p.1) ^ ((n : ℝ) / 4)) ≠ ⊤ := ENNReal.ofReal_ne_top
        have hν_int : Integrable (fun x : E ↦ Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2)) ν :=
          integrable_exp_neg_mul_norm_sub_sq_of_isRieszAdmissible hα0 hαn hν_fin.isRieszAdmissible
            hp_pos p.2
        have hlint_lt : ∫⁻ x, ENNReal.ofReal (Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2)) ∂ν < ⊤ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hν_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_lt_top
        exact (ENNReal.mul_lt_top hbd1.lt_top hlint_lt).ne
      exact (ENNReal.continuousAt_toReal hν_fin_p).tendsto.comp htop_lim |>.const_mul _
    have hae_eq : (w : ℝ × E → ℝ) =ᵐ[σ] fun p ↦ rieszRealFeature n α ν p := by
      filter_upwards [hψ_ae, hν_ae] with p h1 h2
      exact tendsto_nhds_unique h1 h2
    exact hae_eq.trans (coeFn_rieszLpFeature hαn hν_fin).symm
  have hstr : TendstoStrongly α atTop μs ν := by
    rw [tendstoStrongly_iff]
    have hnorm_lim : Tendsto (fun k ↦ ‖rieszLpFeature hαn (hμs k) - rieszLpFeature hαn hν_fin‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ‖rieszLpFeature hαn (hμs k) - rieszLpFeature hαn hν_fin‖) atTop
          (𝓝 ‖rieszLpFeature hαn hν_fin - rieszLpFeature hαn hν_fin‖) :=
        ((hw_eq ▸ hw_lim).sub tendsto_const_nhds).norm
      rw [sub_self, norm_zero] at h0
      simpa using h0.pow 2
    exact hnorm_lim.congr fun k ↦ (rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hμs k) hν_fin).symm
  have hvag_full : TendstoVaguely atTop μs ν := by
    rw [tendstoVaguely_iff]; intro f
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hex⟩ := hnot
    choose next hnext_ge hnext_far using fun m : ℕ ↦ hex m
    let ρ : ℕ → ℕ := Nat.rec (next 0) (fun _ a ↦ next (a + 1))
    have hρ_mono : StrictMono ρ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (ρ k + 1))
    have hρ_far : ∀ k : ℕ, ε ≤ dist (∫ x, f x ∂(μs (ρ k))) (∫ x, f x ∂ν) := fun k ↦ by
      cases k with
      | zero => exact hnext_far 0
      | succ m => exact hnext_far (ρ m + 1)
    obtain ⟨ν', θ, _, _, hθ_mono, hθ_vag⟩ :=
      exists_subseq_tendstoVaguely_of_compact_bdd (fun k ↦ μs (ρ k)) fun K hK ↦ by
        obtain ⟨M, hM_lt, hMK⟩ :=
          exists_measure_compact_le_of_rieszEnergy_le hαn hK ENNReal.ofReal_lt_top
        exact ⟨M, hM_lt, fun k ↦ hMK (μs (ρ k)) (hμs (ρ k)) (hB_le (ρ k))⟩
    have hν'_fin : IsFiniteRieszEnergy n α ν' := ⟨inferInstance,
      (rieszEnergy_le_liminf_of_tendstoVaguely hθ_vag).trans_lt <|
        (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ hB_le (ρ (θ j)))).trans_lt
          ENNReal.ofReal_lt_top⟩
    have hL2_sub' := (hw_eq ▸ hw_lim).comp (hρ_mono.comp hθ_mono).tendsto_atTop
    obtain ⟨ψ', hψ'_mono, hψ'_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hL2_sub').exists_seq_tendsto_ae
    have hw_eq' : rieszLpFeature hαn hν_fin = rieszLpFeature hαn hν'_fin := by
      refine Lp.ext ?_
      have hν'_ae : ∀ᵐ p ∂σ, Tendsto (fun j ↦
          (rieszLpFeature hαn (hμs (ρ (θ (ψ' j)))) : ℝ × E → ℝ) p) atTop
          (𝓝 (rieszRealFeature n α ν' p)) := by
        have hae_meas : ∀ᵐ p ∂σ, 0 < p.1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
        have hae_fin : ∀ᵐ p ∂σ, ∀ j,
            (rieszLpFeature hαn (hμs (ρ (θ (ψ' j)))) : ℝ × E → ℝ) p =
              rieszRealFeature n α (μs (ρ (θ (ψ' j)))) p :=
          ae_all_iff.mpr fun j ↦ coeFn_rieszLpFeature hαn (hμs (ρ (θ (ψ' j))))
        filter_upwards [hae_meas, hae_fin] with p hp_pos hp_eq
        have h_eq' : (fun j ↦ (rieszLpFeature hαn (hμs (ρ (θ (ψ' j)))) : ℝ × E → ℝ) p) =
            fun j ↦ rieszRealFeature n α (μs (ρ (θ (ψ' j)))) p := funext fun j ↦ hp_eq j
        rw [h_eq', rieszRealFeature_def, rieszGaussianFeature_def]
        have hlim_le' : rieszEnergy n α ν' ≤ ENNReal.ofReal Rbd :=
          (rieszEnergy_le_liminf_of_tendstoVaguely hθ_vag).trans
            (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ hB_le (ρ (θ j))))
        have hlint_lim := lintegral_gaussian_tendsto_of_tendstoVaguely hαn
          (fun j ↦ hμs (ρ (θ (ψ' j)))) hν'_fin ENNReal.ofReal_lt_top
          (fun j ↦ hB_le (ρ (θ (ψ' j)))) hlim_le'
          (fun g ↦ (tendstoVaguely_iff.mp hθ_vag g).comp hψ'_mono.tendsto_atTop) hp_pos p.2
        have htop_lim : Tendsto (fun j ↦ rieszGaussianFeature n α (μs (ρ (θ (ψ' j)))) p) atTop
            (𝓝 (rieszGaussianFeature n α ν' p)) :=
          ENNReal.Tendsto.const_mul hlint_lim (Or.inr ENNReal.ofReal_ne_top)
        have hν'_fin_p : rieszGaussianFeature n α ν' p ≠ ⊤ := by
          have hν'_int : Integrable (fun x : E ↦ Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2)) ν' :=
            integrable_exp_neg_mul_norm_sub_sq_of_isRieszAdmissible hα0 hαn
              hν'_fin.isRieszAdmissible hp_pos p.2
          have hlint_lt : ∫⁻ x, ENNReal.ofReal (Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2)) ∂ν' < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hν'_int
              (.of_forall fun _ ↦ (Real.exp_pos _).le)]
            exact ENNReal.ofReal_lt_top
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top.lt_top hlint_lt).ne
        exact (ENNReal.continuousAt_toReal hν'_fin_p).tendsto.comp htop_lim |>.const_mul _
      have hae_eq : (rieszLpFeature hαn hν_fin : ℝ × E → ℝ) =ᵐ[σ]
          fun p ↦ rieszRealFeature n α ν' p := by
        filter_upwards [hψ'_ae, hν'_ae] with p h1 h2
        exact tendsto_nhds_unique h1 h2
      exact hae_eq.trans (coeFn_rieszLpFeature hαn hν'_fin).symm
    have hν'_eq : ν' = ν := by
      have h0 : rieszEnergyDistSq n α ν ν' = 0 := by
        rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hν_fin hν'_fin, hw_eq', sub_self, norm_zero,
          sq, zero_mul]
      exact ((rieszEnergyDistSq_eq_zero_iff hα0 hαn hν_fin hν'_fin).mp h0).symm
    have hlim_f := hν'_eq ▸ tendstoVaguely_iff.mp hθ_vag f
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hlim_f ε hε
    exact not_lt.mpr (hρ_far (θ j)) (hj j le_rfl)
  exact ⟨ν, ⟨hν_fin, hstr, hvag_full⟩, fun μ' ⟨hμ', hstr', _⟩ ↦ h_uniq hμ' hν_fin hstr' hstr⟩

/-- **Perfectness of the $\alpha$-Riesz kernel**: for $0 < \alpha < n$, strong convergence of a
filter-indexed family in $\mathcal{E}^+_\alpha$ implies vague convergence. -/
theorem tendstoVaguely_of_tendstoStrongly {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ι : Type*} {l : Filter ι} {μs : ι → Measure (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ i, IsFiniteRieszEnergy n α (μs i)) (hμ : IsFiniteRieszEnergy n α μ)
    (hstr : TendstoStrongly α l μs μ) : TendstoVaguely l μs μ := by
  rw [tendstoVaguely_iff]; intro f
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq_seq : ∀ k : ℕ, ∃ i : ι,
      rieszEnergyDistSq n α (μs i) μ < (1 / ((k : ℝ) + 1)) ^ 2 ∧
        ε ≤ dist (∫ x, f x ∂(μs i)) (∫ x, f x ∂μ) := fun k ↦ by
    have h1 : ∀ᶠ i in l, rieszEnergyDistSq n α (μs i) μ < (1 / ((k : ℝ) + 1)) ^ 2 :=
      (tendstoStrongly_iff.mp hstr) (Iio_mem_nhds (by positivity))
    obtain ⟨i, hi1, hi2⟩ := (hfreq.and_eventually h1).exists
    exact ⟨i, hi2, hi1⟩
  choose idx hidx_d hidx_f using hfreq_seq
  have hcauchy : ∀ δ > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      rieszEnergyDistSq n α (μs (idx i)) (μs (idx j)) < δ := fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < √δ / 2)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have htri := sqrt_rieszEnergyDistSq_le_add hαn (hμs (idx i)) hμ (hμs (idx j))
    have hi_lt : √(rieszEnergyDistSq n α (μs (idx i)) μ) < √δ / 2 := by
      calc √(rieszEnergyDistSq n α (μs (idx i)) μ)
          < √((1 / ((i : ℝ) + 1)) ^ 2) :=
            Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hμs (idx i)) hμ) (hidx_d i)
        _ = 1 / ((i : ℝ) + 1) := Real.sqrt_sq (by positivity)
        _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hi 1)
        _ < √δ / 2 := hN
    have hj_lt : √(rieszEnergyDistSq n α μ (μs (idx j))) < √δ / 2 := by
      have := (hμs (idx j)).isLocallyFiniteMeasure; have := hμ.isLocallyFiniteMeasure
      rw [rieszEnergyDistSq_comm]
      calc √(rieszEnergyDistSq n α (μs (idx j)) μ)
          < √((1 / ((j : ℝ) + 1)) ^ 2) :=
            Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hμs (idx j)) hμ) (hidx_d j)
        _ = 1 / ((j : ℝ) + 1) := Real.sqrt_sq (by positivity)
        _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hj 1)
        _ < √δ / 2 := hN
    have hsq_lt : √(rieszEnergyDistSq n α (μs (idx i)) (μs (idx j))) < √δ := by linarith
    calc rieszEnergyDistSq n α (μs (idx i)) (μs (idx j))
        = (√(rieszEnergyDistSq n α (μs (idx i)) (μs (idx j)))) ^ 2 :=
          (Real.sq_sqrt (rieszEnergyDistSq_nonneg hαn (hμs (idx i)) (hμs (idx j)))).symm
      _ < (√δ) ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (rieszEnergyDistSq n α (μs (idx i))
            (μs (idx j)))]) hsq_lt
      _ = δ := Real.sq_sqrt hδ.le
  obtain ⟨μ', ⟨hμ', hstr', hvag'⟩, _⟩ :=
    existsUnique_tendstoStrongly_atTop_of_cauchy hα0 hαn (fun k ↦ hμs (idx k)) hcauchy
  have hstr_μ : TendstoStrongly α atTop (fun k ↦ μs (idx k)) μ := by
    rw [tendstoStrongly_iff]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.trans_eq (by simp))
      (fun k ↦ rieszEnergyDistSq_nonneg hαn (hμs (idx k)) hμ) fun k ↦ (hidx_d k).le
  have htri : ∀ k : ℕ, √(rieszEnergyDistSq n α μ μ') ≤
      √(rieszEnergyDistSq n α μ (μs (idx k))) + √(rieszEnergyDistSq n α (μs (idx k)) μ') :=
    fun k ↦ sqrt_rieszEnergyDistSq_le_add hαn hμ (hμs (idx k)) hμ'
  have h0_lim : Tendsto (fun k ↦ √(rieszEnergyDistSq n α μ (μs (idx k))) +
      √(rieszEnergyDistSq n α (μs (idx k)) μ')) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (μs (idx k)) μ)) atTop (𝓝 0) := by
      have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hstr_μ
      simpa only [Function.comp_def, Real.sqrt_zero] using h'
    have h2 : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (μs (idx k)) μ')) atTop (𝓝 0) := by
      have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hstr'
      simpa only [Function.comp_def, Real.sqrt_zero] using h'
    have := h1.add h2; simp only [add_zero] at this
    refine this.congr fun k ↦ ?_
    have := (hμs (idx k)).isLocallyFiniteMeasure; have := hμ.isLocallyFiniteMeasure
    rw [rieszEnergyDistSq_comm μ (μs (idx k))]
  have hμ'_eq : μ' = μ := by
    have hle0 : √(rieszEnergyDistSq n α μ μ') ≤ 0 := ge_of_tendsto h0_lim (.of_forall htri)
    have h0 : rieszEnergyDistSq n α μ μ' = 0 := by
      nlinarith [Real.sqrt_nonneg (rieszEnergyDistSq n α μ μ'),
        Real.sq_sqrt (rieszEnergyDistSq_nonneg hαn hμ hμ')]
    exact ((rieszEnergyDistSq_eq_zero_iff hα0 hαn hμ hμ').mp h0).symm
  have hlim_f := hμ'_eq ▸ tendstoVaguely_iff.mp hvag' f
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim_f ε hε
  exact not_lt.mpr (hidx_f k) (hk k le_rfl)

/-- **Deny–Cartan strong completeness of $\mathcal{E}^+_\alpha$ along nets / general Cauchy
filters**: for $0 < \alpha < n$ and any `NeBot` filter $l$, every strong Cauchy net/filter in
$\mathcal{E}^+_\alpha$ converges both strongly and vaguely to a unique limit in
$\mathcal{E}^+_\alpha$. -/
theorem existsUnique_tendstoStrongly_of_cauchy {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ι : Type*} (l : Filter ι) [l.NeBot] {μs : ι → Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ i, IsFiniteRieszEnergy n α (μs i))
    (hcauchy : ∀ ε > 0, ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, rieszEnergyDistSq n α (μs i) (μs j) < ε) :
    ∃! μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteRieszEnergy n α μ ∧ TendstoStrongly α l μs μ ∧ TendstoVaguely l μs μ := by
  have hex_seq : ∀ k : ℕ, ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s,
      rieszEnergyDistSq n α (μs i) (μs j) < (1 / ((k : ℝ) + 1)) ^ 2 :=
    fun k ↦ hcauchy _ (by positivity)
  choose sk hsk_mem hsk_lt using hex_seq
  let S : ℕ → Set ι := fun k ↦ ⋂ m ≤ k, sk m
  have hS_mem : ∀ k, S k ∈ l := fun k ↦
    (Filter.biInter_mem (finite_le_nat k)).mpr fun m _ ↦ hsk_mem m
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ l.nonempty_of_mem (hS_mem k)
  choose rep hrep using hS_ne
  have hcauchy_rep : ∀ δ > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      rieszEnergyDistSq n α (μs (rep i)) (μs (rep j)) < δ := fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hδ)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hi_mem : rep i ∈ sk N := (mem_iInter₂.mp (hrep i)) N hi
    have hj_mem : rep j ∈ sk N := (mem_iInter₂.mp (hrep j)) N hj
    have hd : rieszEnergyDistSq n α (μs (rep i)) (μs (rep j)) < (1 / ((N : ℝ) + 1)) ^ 2 :=
      hsk_lt N (rep i) hi_mem (rep j) hj_mem
    have hsq : (1 / ((N : ℝ) + 1)) ^ 2 < (√δ) ^ 2 :=
      sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity, Real.sqrt_pos.mpr hδ])
        hN
    exact hd.trans (hsq.trans_eq (Real.sq_sqrt hδ.le))
  obtain ⟨μ, ⟨hμ, hstr_rep, _⟩, huniq_seq⟩ :=
    existsUnique_tendstoStrongly_atTop_of_cauchy hα0 hαn (fun k ↦ hμs (rep k)) hcauchy_rep
  have hstr : TendstoStrongly α l μs μ := by
    rw [tendstoStrongly_iff, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK1⟩ := exists_nat_one_div_lt (by positivity : 0 < √ε / 2)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendstoStrongly_iff.mp hstr_rep) (ε / 4)
      (by positivity)
    let N : ℕ := max K M
    have hinv_s : ∀ i ∈ S N, rieszEnergyDistSq n α (μs i) μ < ε := fun i hi ↦ by
      have hi_mem : i ∈ sk N := (mem_iInter₂.mp hi) N le_rfl
      have hrep_mem : rep N ∈ sk N := (mem_iInter₂.mp (hrep N)) N le_rfl
      have h1 : √(rieszEnergyDistSq n α (μs i) (μs (rep N))) < √ε / 2 := by
        have hd1 : rieszEnergyDistSq n α (μs i) (μs (rep N)) < (1 / ((N : ℝ) + 1)) ^ 2 :=
          hsk_lt N i hi_mem (rep N) hrep_mem
        calc √(rieszEnergyDistSq n α (μs i) (μs (rep N)))
            < √((1 / ((N : ℝ) + 1)) ^ 2) :=
              Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hμs i) (hμs (rep N))) hd1
          _ = 1 / ((N : ℝ) + 1) := Real.sqrt_sq (by positivity)
          _ ≤ 1 / ((K : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_max_left K M) 1)
          _ < √ε / 2 := hK1
      have h2 : √(rieszEnergyDistSq n α (μs (rep N)) μ) < √ε / 2 := by
        have hd2 := hM N (le_max_right K M)
        rw [Real.dist_0_eq_abs, abs_of_nonneg (rieszEnergyDistSq_nonneg hαn (hμs (rep N)) hμ)]
          at hd2
        calc √(rieszEnergyDistSq n α (μs (rep N)) μ) < √(ε / 4) :=
              Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hμs (rep N)) hμ) hd2
          _ = √ε / 2 := by
              rw [Real.sqrt_div hε.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have htri := (sqrt_rieszEnergyDistSq_le_add hαn (hμs i) (hμs (rep N)) hμ).trans_lt
        (add_lt_add h1 h2)
      rw [add_halves] at htri
      rw [← Real.sq_sqrt (rieszEnergyDistSq_nonneg hαn (hμs i) hμ)]
      exact (sq_lt_sq' (by linarith [Real.sqrt_nonneg (rieszEnergyDistSq n α (μs i) μ)])
        htri).trans_eq (Real.sq_sqrt hε.le)
    refine Filter.mem_of_superset (hS_mem N) fun i hi ↦ ?_
    change dist (rieszEnergyDistSq n α (μs i) μ) 0 < ε
    rw [Real.dist_0_eq_abs, abs_of_nonneg (rieszEnergyDistSq_nonneg hαn (hμs i) hμ)]
    exact hinv_s i hi
  refine ⟨μ, ⟨hμ, hstr, tendstoVaguely_of_tendstoStrongly hα0 hαn hμs hμ hstr⟩,
    fun μ' ⟨hμ', hstr', _⟩ ↦ ?_⟩
  have htri : ∀ ε > 0, √(rieszEnergyDistSq n α μ μ') < ε := fun ε hε ↦ by
    have h1 : ∀ᶠ i in l, rieszEnergyDistSq n α (μs i) μ < (ε / 2) ^ 2 :=
      (tendstoStrongly_iff.mp hstr) (Iio_mem_nhds (by positivity))
    have h2 : ∀ᶠ i in l, rieszEnergyDistSq n α (μs i) μ' < (ε / 2) ^ 2 :=
      (tendstoStrongly_iff.mp hstr') (Iio_mem_nhds (by positivity))
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    have htri' := sqrt_rieszEnergyDistSq_le_add hαn hμ (hμs i) hμ'
    have := (hμs i).isLocallyFiniteMeasure; have := hμ.isLocallyFiniteMeasure
    rw [rieszEnergyDistSq_comm μ (μs i)] at htri'
    have hs1 : √(rieszEnergyDistSq n α (μs i) μ) < ε / 2 :=
      (Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hμs i) hμ) hi1).trans_eq
        (Real.sqrt_sq (by positivity))
    have hs2 : √(rieszEnergyDistSq n α (μs i) μ') < ε / 2 :=
      (Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hμs i) hμ') hi2).trans_eq
        (Real.sqrt_sq (by positivity))
    linarith
  have hle0 : √(rieszEnergyDistSq n α μ μ') ≤ 0 := le_of_forall_pos_lt_add fun ε hε ↦ by
    simpa only [zero_add] using htri ε hε
  have h0 : rieszEnergyDistSq n α μ μ' = 0 := by
    nlinarith [Real.sqrt_nonneg (rieszEnergyDistSq n α μ μ'),
      Real.sq_sqrt (rieszEnergyDistSq_nonneg hαn hμ hμ')]
  exact ((rieszEnergyDistSq_eq_zero_iff hα0 hαn hμ hμ').mp h0).symm

/-! ### 2. Strong energy closure `ℰ'_A` and orthogonal cone projection -/

/-- A measure $\mu$ belongs to the strong energy closure $\mathcal{E}'_A$ (with parameter
$\alpha$) if $\mu \in \mathcal{E}^+_\alpha$ and there exists a sequence $(\mu_k)_{k \in \mathbb{N}}$
in $\mathcal{E}^+_A$ converging strongly to $\mu$. -/
def MemStrongEnergyClosure (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsFiniteRieszEnergy n α μ ∧ ∃ μs : ℕ → Measure (EuclideanSpace ℝ (Fin n)),
    (∀ k, IsFiniteRieszEnergy n α (μs k) ∧ IsConcentratedOn (μs k) A) ∧
      TendstoStrongly α atTop μs μ

theorem memStrongEnergyClosure_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    MemStrongEnergyClosure n α A μ = (IsFiniteRieszEnergy n α μ ∧
      ∃ μs : ℕ → Measure (EuclideanSpace ℝ (Fin n)),
        (∀ k, IsFiniteRieszEnergy n α (μs k) ∧ IsConcentratedOn (μs k) A) ∧
          TendstoStrongly α atTop μs μ) := rfl

theorem MemStrongEnergyClosure.isFiniteRieszEnergy {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MemStrongEnergyClosure n α A μ) : IsFiniteRieszEnergy n α μ := hμ.1

theorem memStrongEnergyClosure_of_isConcentratedOn {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hA : IsConcentratedOn μ A) :
    MemStrongEnergyClosure n α A μ :=
  ⟨hμ, fun _ ↦ μ, fun _ ↦ ⟨hμ, hA⟩, by simp [TendstoStrongly]⟩

@[simp] theorem memStrongEnergyClosure_zero (n : ℕ) (α : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : MemStrongEnergyClosure n α A 0 :=
  memStrongEnergyClosure_of_isConcentratedOn (isFiniteRieszEnergy_zero n α)
    (by rw [isConcentratedOn_iff]; simp)

theorem MemStrongEnergyClosure.mono {n : ℕ} {α : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MemStrongEnergyClosure n α A μ) :
    MemStrongEnergyClosure n α B μ := by
  obtain ⟨hfin, μs, hμs, hlim⟩ := hμ
  exact ⟨hfin, μs, fun k ↦ ⟨(hμs k).1, by
    rw [isConcentratedOn_iff]; exact measure_mono_null (compl_subset_compl.mpr hAB) (hμs k).2⟩,
    hlim⟩

theorem MemStrongEnergyClosure.isConcentratedOn_closure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {A : Set (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MemStrongEnergyClosure n α A μ) :
    IsConcentratedOn μ (closure A) := by
  obtain ⟨hfin, μs, hμs, hlim⟩ := hμ
  have hvag := tendstoVaguely_of_tendstoStrongly hα0 hαn (fun k ↦ (hμs k).1) hfin hlim
  have := hfin.isLocallyFiniteMeasure
  have : ∀ k, IsLocallyFiniteMeasure (μs k) := fun k ↦ (hμs k).1.isLocallyFiniteMeasure
  exact isConcentratedOn_of_tendstoVaguely_of_isClosed isClosed_closure hvag fun k ↦ by
    rw [isConcentratedOn_iff]
    exact measure_mono_null (compl_subset_compl.mpr subset_closure) (hμs k).2

/-- For a closed set $F \subseteq \mathbb{R}^n$, $\mathcal{E}'_F = \mathcal{E}^+_F$. -/
theorem memStrongEnergyClosure_iff_of_isClosed {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    MemStrongEnergyClosure n α F μ ↔ IsFiniteRieszEnergy n α μ ∧ IsConcentratedOn μ F :=
  ⟨fun h ↦ ⟨h.1, hF.closure_eq ▸ h.isConcentratedOn_closure hα0 hαn⟩,
    fun ⟨h1, h2⟩ ↦ memStrongEnergyClosure_of_isConcentratedOn h1 h2⟩

theorem MemStrongEnergyClosure.add {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MemStrongEnergyClosure n α A μ) (hν : MemStrongEnergyClosure n α A ν) :
    MemStrongEnergyClosure n α A (μ + ν) := by
  obtain ⟨hμ_f, μs, hμs, hμ_lim⟩ := hμ; obtain ⟨hν_f, νs, hνs, hν_lim⟩ := hν
  refine ⟨hμ_f.add hν_f, fun k ↦ μs k + νs k, fun k ↦
    ⟨(hμs k).1.add (hνs k).1, by
      rw [isConcentratedOn_iff, _root_.add_apply, (hμs k).2, (hνs k).2, add_zero]⟩, ?_⟩
  rw [tendstoStrongly_iff]
  have hbd : ∀ k, rieszEnergyDistSq n α (μs k + νs k) (μ + ν) ≤
      2 * (rieszEnergyDistSq n α (μs k) μ + rieszEnergyDistSq n α (νs k) ν) := fun k ↦ by
    rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn ((hμs k).1.add (hνs k).1) (hμ_f.add hν_f),
      rieszLpFeature_add hαn (hμs k).1 (hνs k).1, rieszLpFeature_add hαn hμ_f hν_f,
      rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hμs k).1 hμ_f,
      rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hνs k).1 hν_f]
    let u := rieszLpFeature hαn (hμs k).1 - rieszLpFeature hαn hμ_f
    let v := rieszLpFeature hαn (hνs k).1 - rieszLpFeature hαn hν_f
    have heq : (rieszLpFeature hαn (hμs k).1 + rieszLpFeature hαn (hνs k).1) -
        (rieszLpFeature hαn hμ_f + rieszLpFeature hαn hν_f) = u + v := by dsimp [u, v]; abel
    rw [heq]; linarith [parallelogram_law_with_norm ℝ u v, sq_nonneg ‖u - v‖]
  have hlim0 : Tendsto (fun k ↦ 2 * (rieszEnergyDistSq n α (μs k) μ +
      rieszEnergyDistSq n α (νs k) ν)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hμ_lim.add hν_lim).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
    (fun k ↦ rieszEnergyDistSq_nonneg hαn ((hμs k).1.add (hνs k).1) (hμ_f.add hν_f)) hbd

theorem MemStrongEnergyClosure.smul {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MemStrongEnergyClosure n α A μ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    MemStrongEnergyClosure n α A (c • μ) := by
  obtain ⟨hμ_f, μs, hμs, hμ_lim⟩ := hμ
  refine ⟨hμ_f.smul hc, fun k ↦ c • μs k, fun k ↦
    ⟨(hμs k).1.smul hc, by
      rw [isConcentratedOn_iff, _root_.smul_apply, (hμs k).2, smul_eq_mul, mul_zero]⟩, ?_⟩
  rw [tendstoStrongly_iff]
  have heq : ∀ k, rieszEnergyDistSq n α (c • μs k) (c • μ) =
      c.toReal ^ 2 * rieszEnergyDistSq n α (μs k) μ := fun k ↦ by
    rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn ((hμs k).1.smul hc) (hμ_f.smul hc),
      rieszLpFeature_smul hαn (hμs k).1 hc, rieszLpFeature_smul hαn hμ_f hc, ← smul_sub,
      norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_pow,
      rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hμs k).1 hμ_f]
  simp_rw [heq]; simpa only [mul_zero] using hμ_lim.const_mul (c.toReal ^ 2)

/-- Convex-cone and strong-limit closure of $\mathcal{E}'_A$. -/
theorem memStrongEnergyClosure_of_tendstoStrongly {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) {A : Set (EuclideanSpace ℝ (Fin n))}
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hμs : ∀ k, MemStrongEnergyClosure n α A (μs k))
    (hlim : TendstoStrongly α atTop μs μ) : MemStrongEnergyClosure n α A μ := by
  choose νs hνs hνs_lim using fun k ↦ (hμs k).2
  have hex : ∀ k : ℕ, ∃ m : ℕ,
      rieszEnergyDistSq n α (νs k m) (μs k) < (1 / ((k : ℝ) + 1)) ^ 2 := fun k ↦ by
    have h1 : ∀ᶠ m in atTop,
        rieszEnergyDistSq n α (νs k m) (μs k) < (1 / ((k : ℝ) + 1)) ^ 2 :=
      (tendstoStrongly_iff.mp (hνs_lim k)) (Iio_mem_nhds (by positivity))
    exact h1.exists
  choose mk hmk using hex
  refine ⟨hμ, fun k ↦ νs k (mk k), fun k ↦ hνs k (mk k), ?_⟩
  rw [tendstoStrongly_iff]
  have htri : ∀ k : ℕ, √(rieszEnergyDistSq n α (νs k (mk k)) μ) ≤
      1 / ((k : ℝ) + 1) + √(rieszEnergyDistSq n α (μs k) μ) := fun k ↦ by
    have h1 := sqrt_rieszEnergyDistSq_le_add hαn (hνs k (mk k)).1 (hμs k).1 hμ
    have h2 : √(rieszEnergyDistSq n α (νs k (mk k)) (μs k)) ≤ 1 / ((k : ℝ) + 1) :=
      (Real.sqrt_le_sqrt (hmk k).le).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have h0_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + √(rieszEnergyDistSq n α (μs k) μ))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (μs k) μ)) atTop (𝓝 0) := by
      have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
      simpa only [Function.comp_def, Real.sqrt_zero] using h'
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.add h2
  have hsq_lim : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (νs k (mk k)) μ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_lim
      (fun k ↦ Real.sqrt_nonneg _) htri
  simpa using (hsq_lim.pow 2).congr fun k ↦
    Real.sq_sqrt (rieszEnergyDistSq_nonneg hαn (hνs k (mk k)).1 hμ)

/-- Embedded cone `K'_A ⊆ ℰ_α` corresponding to `MemStrongEnergyClosure n α A`. -/
def strongEnergyClosureSubcone (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (FiniteEnergySignedMeasure n α) :=
  {ν | ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), ∃ hμ : IsFiniteRieszEnergy n α μ,
    MemStrongEnergyClosure n α A μ ∧ ν = FiniteEnergySignedMeasure.ofMeasure μ hμ}

private theorem mem_strongEnergyClosureSubcone_ofMeasure {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {hμ : IsFiniteRieszEnergy n α μ} :
    FiniteEnergySignedMeasure.ofMeasure μ hμ ∈ strongEnergyClosureSubcone n α A ↔
      MemStrongEnergyClosure n α A μ :=
  ⟨fun ⟨μ', hμ', hmem, heq⟩ ↦ by
    have : μ = μ' := by
      have := hμ.isLocallyFiniteMeasure; have := hμ'.isLocallyFiniteMeasure
      have heq' := congrArg (fun ξ ↦ ξ.toSignedRadonMeasure.posPart) heq
      simpa [FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure] using heq'
    exact this ▸ hmem, fun hmem ↦ ⟨μ, hμ, hmem, rfl⟩⟩

private theorem isComplete_strongEnergyClosureSubcone {n : ℕ} {α : ℝ}
    [Fact (0 < α)] [Fact (α < (n : ℝ))] (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsComplete (strongEnergyClosureSubcone n α A) := by
  have hα0 : 0 < α := Fact.out; have hαn : α < (n : ℝ) := Fact.out
  intro f hf hfk
  classical
  rw [Metric.cauchy_iff] at hf
  have hc_dist : ∀ ε > 0, ∃ S ∈ f, ∀ ξ ∈ S, ∀ η ∈ S, dist ξ η < ε := fun ε hε ↦ by
    obtain ⟨t, ht, htd⟩ := hf.2 ε hε; exact ⟨t, ht, fun ξ hξ η hη ↦ htd ξ hξ η hη⟩
  have : f.NeBot := hf.1
  let K := strongEnergyClosureSubcone n α A
  have h_meas : ∀ x ∈ K, ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      ∃ hμ : IsFiniteRieszEnergy n α μ,
        MemStrongEnergyClosure n α A μ ∧ x = FiniteEnergySignedMeasure.ofMeasure μ hμ :=
    fun _ hx ↦ hx
  let pickM : FiniteEnergySignedMeasure n α → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ if hx : x ∈ K then (h_meas x hx).choose else 0
  have hpickM_fin : ∀ x, IsFiniteRieszEnergy n α (pickM x) := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [show pickM x = (h_meas x hx).choose from dite_eq_left hx]
      exact (h_meas x hx).choose_spec.1
    · rw [show pickM x = 0 from dite_eq_right hx]
      exact isFiniteRieszEnergy_zero n α
  have hpickM_mem : ∀ x ∈ K, MemStrongEnergyClosure n α A (pickM x) := fun x hx ↦ by
    rw [show pickM x = (h_meas x hx).choose from dite_eq_left hx]
    exact (h_meas x hx).choose_spec.2.1
  have hpickM_eq : ∀ x ∈ K,
      FiniteEnergySignedMeasure.ofMeasure (pickM x) (hpickM_fin x) = x := fun x hx ↦ by
    have h1 := (h_meas x hx).choose_spec.2.2
    have hpick : pickM x = (h_meas x hx).choose := dite_eq_left hx
    have hof : FiniteEnergySignedMeasure.ofMeasure (pickM x) (hpickM_fin x) =
        FiniteEnergySignedMeasure.ofMeasure (h_meas x hx).choose (h_meas x hx).choose_spec.1 := by
      have := (h_meas x hx).choose_spec.1.isLocallyFiniteMeasure
      have := (hpickM_fin x).isLocallyFiniteMeasure
      ext g
      simp only [FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure,
        SignedRadonMeasure.toLinearMap_ofMeasure_apply, hpick]
    exact hof.trans h1.symm
  have hcauchy_M : ∀ ε > 0, ∃ s ∈ f, ∀ x ∈ s, ∀ y ∈ s,
      rieszEnergyDistSq n α (pickM x) (pickM y) < ε := fun ε hε ↦ by
    obtain ⟨s, hs_mem, hs_d⟩ := hc_dist (√ε) (Real.sqrt_pos.mpr hε)
    have hKf : K ∈ f := Filter.le_principal_iff.mp hfk
    refine ⟨s ∩ K, Filter.inter_mem hs_mem hKf, fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ ↦ ?_⟩
    have hd := hs_d x hx1 y hy1
    have hxy : FiniteEnergySignedMeasure.ofMeasure (pickM x) (hpickM_fin x) -
        FiniteEnergySignedMeasure.ofMeasure (pickM y) (hpickM_fin y) = x - y := by
      rw [hpickM_eq x hx2, hpickM_eq y hy2]
    rw [← FiniteEnergySignedMeasure.norm_ofMeasure_sub_sq (hpickM_fin x) (hpickM_fin y), hxy]
    rw [dist_eq_norm] at hd
    rw [← Real.sq_sqrt hε.le]
    exact sq_lt_sq' (by linarith [norm_nonneg (x - y)]) hd
  obtain ⟨μ, ⟨hμ, hstr_μ, _⟩, _⟩ :=
    existsUnique_tendstoStrongly_of_cauchy hα0 hαn f hpickM_fin hcauchy_M
  have hμ_mem : MemStrongEnergyClosure n α A μ := by
    have hKf : ∀ᶠ x in f, x ∈ K := Filter.le_principal_iff.mp hfk
    have hex_seq : ∀ k : ℕ, ∃ x ∈ K,
        rieszEnergyDistSq n α (pickM x) μ < (1 / ((k : ℝ) + 1)) ^ 2 := fun k ↦ by
      have h1 : ∀ᶠ x in f, rieszEnergyDistSq n α (pickM x) μ < (1 / ((k : ℝ) + 1)) ^ 2 :=
        (tendstoStrongly_iff.mp hstr_μ) (Iio_mem_nhds (by positivity))
      obtain ⟨x, hx1, hx2⟩ := (h1.and hKf).exists
      exact ⟨x, hx2, hx1⟩
    choose xseq hxK hx_dist using hex_seq
    refine memStrongEnergyClosure_of_tendstoStrongly hαn hμ
      (fun k ↦ hpickM_mem (xseq k) (hxK k)) ?_
    rw [tendstoStrongly_iff]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.trans_eq (by simp))
      (fun k ↦ rieszEnergyDistSq_nonneg hαn (hpickM_fin (xseq k)) hμ) fun k ↦ (hx_dist k).le
  refine ⟨FiniteEnergySignedMeasure.ofMeasure μ hμ, ⟨μ, hμ, hμ_mem, rfl⟩, ?_⟩
  rw [← Filter.tendsto_id', Metric.tendsto_nhds]; intro ε hε
  have hKf : ∀ᶠ x in f, x ∈ K := Filter.le_principal_iff.mp hfk
  have hf_ev : ∀ᶠ x in f, rieszEnergyDistSq n α (pickM x) μ < ε ^ 2 :=
    (tendstoStrongly_iff.mp hstr_μ) (Iio_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hf_ev, hKf] with x hx_d hx_K
  change dist x (FiniteEnergySignedMeasure.ofMeasure μ hμ) < ε
  rw [dist_eq_norm, ← hpickM_eq x hx_K, ← Real.sqrt_sq (norm_nonneg _),
    FiniteEnergySignedMeasure.norm_ofMeasure_sub_sq (hpickM_fin x) hμ]
  exact (Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hpickM_fin x) hμ) hx_d).trans_eq
    (Real.sqrt_sq hε.le)

/-- **Hilbert cone projection onto $\mathcal{E}'_A$**: for $0 < \alpha < n$, every
$\sigma \in \mathcal{E}^+_\alpha$ and arbitrary $A \subseteq \mathbb{R}^n$, there exists a unique
projection $\sigma^A \in \mathcal{E}'_A$ minimizing $\|\sigma - \nu\|^2$ over
$\nu \in \mathcal{E}'_A$, characterized equivalently by the variational inequalities
$\langle \sigma - \sigma^A, \nu - \sigma^A \rangle \le 0$ for all $\nu \in \mathcal{E}'_A$, i.e.,
$\kappa_\alpha(\sigma^A, \sigma^A) = \kappa_\alpha(\sigma, \sigma^A)$ and
$\kappa_\alpha(\sigma, \nu) \le \kappa_\alpha(\sigma^A, \nu)$ for all $\nu \in \mathcal{E}'_A$. -/
theorem existsUnique_memStrongEnergyClosure_projection {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ : Measure (EuclideanSpace ℝ (Fin n))} (hσ : IsFiniteRieszEnergy n α σ) :
    ∃! π : Measure (EuclideanSpace ℝ (Fin n)),
      MemStrongEnergyClosure n α A π ∧
        (∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α A ν →
          rieszEnergyDistSq n α σ π ≤ rieszEnergyDistSq n α σ ν) ∧
        (rieszEnergy n α π = rieszMutualEnergy n α σ π ∧
          ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α A ν →
            rieszMutualEnergy n α σ ν ≤ rieszMutualEnergy n α π ν) := by
  let hFa : Fact (0 < α) := ⟨hα0⟩; let hFb : Fact (α < (n : ℝ)) := ⟨hαn⟩
  let K : Set (FiniteEnergySignedMeasure n α) := strongEnergyClosureSubcone n α A
  have hK_ne : K.Nonempty := ⟨0, 0, isFiniteRieszEnergy_zero n α,
    memStrongEnergyClosure_zero n α A, by
      ext f
      simp [FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure,
        SignedRadonMeasure.toLinearMap_ofMeasure_apply]⟩
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨μ₁, hμ₁, hm₁, rfl⟩ _ ⟨μ₂, hμ₂, hm₂, rfl⟩ a b ha hb hab
    have h1 := hm₁.smul hαn (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
    have h2 := hm₂.smul hαn (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top
    refine ⟨ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂, h1.1.add h2.1, h1.add hαn h2, ?_⟩
    have := hμ₁.isLocallyFiniteMeasure; have := hμ₂.isLocallyFiniteMeasure
    have := h1.1.isLocallyFiniteMeasure; have := h2.1.isLocallyFiniteMeasure
    ext f
    simp [FiniteEnergySignedMeasure.toSignedRadonMeasure_add,
      FiniteEnergySignedMeasure.toSignedRadonMeasure_smul,
      FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure,
      SignedRadonMeasure.toLinearMap_ofMeasure_apply,
      integral_add_measure (f.integrable) (f.integrable),
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  let σ₀ := FiniteEnergySignedMeasure.ofMeasure σ hσ
  obtain ⟨v, hvK, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne
    (isComplete_strongEnergyClosureSubcone A) hK_conv σ₀
  obtain ⟨π, hπ_fin, hπ_mem, rfl⟩ := hvK
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hK_conv
    (mem_strongEnergyClosureSubcone_ofMeasure.mpr hπ_mem)).mp hv_min
  have hmin_dist : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α A ν →
      rieszEnergyDistSq n α σ π ≤ rieszEnergyDistSq n α σ ν := fun ν hν ↦ by
    have hν₀ : FiniteEnergySignedMeasure.ofMeasure ν hν.1 ∈ K :=
      mem_strongEnergyClosureSubcone_ofMeasure.mpr hν
    have hle : ‖σ₀ - FiniteEnergySignedMeasure.ofMeasure π hπ_fin‖ ≤
        ‖σ₀ - FiniteEnergySignedMeasure.ofMeasure ν hν.1‖ := by
      have hbd : BddBelow (Set.range fun w : K ↦ ‖σ₀ - (w : FiniteEnergySignedMeasure n α)‖) :=
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      exact hv_min ▸ ciInf_le hbd ⟨FiniteEnergySignedMeasure.ofMeasure ν hν.1, hν₀⟩
    rw [← FiniteEnergySignedMeasure.norm_ofMeasure_sub_sq hσ hπ_fin,
      ← FiniteEnergySignedMeasure.norm_ofMeasure_sub_sq hσ hν.1]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hinner_0 : rieszEnergy n α π = rieszMutualEnergy n α σ π := by
    have h0 := hvar 0 ⟨0, isFiniteRieszEnergy_zero n α, memStrongEnergyClosure_zero n α A, by
      ext f
      simp [FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure,
        SignedRadonMeasure.toLinearMap_ofMeasure_apply]⟩
    have h2 := hvar (FiniteEnergySignedMeasure.ofMeasure (2 • π) (hπ_fin.smul (by norm_num)))
      (mem_strongEnergyClosureSubcone_ofMeasure.mpr (hπ_mem.smul hαn (by norm_num)))
    have h2_eq : FiniteEnergySignedMeasure.ofMeasure (2 • π) (hπ_fin.smul (by norm_num)) =
        (2 : ℝ) • FiniteEnergySignedMeasure.ofMeasure π hπ_fin := by
      have := hπ_fin.isLocallyFiniteMeasure
      ext f
      simp [FiniteEnergySignedMeasure.toSignedRadonMeasure_smul,
        FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure,
        SignedRadonMeasure.toLinearMap_ofMeasure_apply, integral_smul_measure]
    rw [zero_sub, inner_neg_right, Left.neg_nonpos_iff, inner_sub_left,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      rieszSignedInner_ofMeasure hσ hπ_fin, rieszSignedInner_ofMeasure hπ_fin hπ_fin] at h0
    rw [h2_eq, two_smul, add_sub_cancel_right, inner_sub_left,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      rieszSignedInner_ofMeasure hσ hπ_fin, rieszSignedInner_ofMeasure hπ_fin hπ_fin] at h2
    have heq_real : (rieszEnergy n α π).toReal = (rieszMutualEnergy n α σ π).toReal := by
      rw [rieszEnergy_def]; linarith
    rw [← ENNReal.ofReal_toReal hπ_fin.rieszEnergy_lt_top.ne,
      ← ENNReal.ofReal_toReal (rieszMutualEnergy_lt_top hσ hπ_fin).ne, heq_real]
  have hvar_mut : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α A ν →
      rieszMutualEnergy n α σ ν ≤ rieszMutualEnergy n α π ν := fun ν hν ↦ by
    have hle := hvar (FiniteEnergySignedMeasure.ofMeasure ν hν.1)
      (mem_strongEnergyClosureSubcone_ofMeasure.mpr hν)
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      FiniteEnergySignedMeasure.inner_eq_rieszSignedInner,
      rieszSignedInner_ofMeasure hσ hν.1, rieszSignedInner_ofMeasure hσ hπ_fin,
      rieszSignedInner_ofMeasure hπ_fin hν.1, rieszSignedInner_ofMeasure hπ_fin hπ_fin,
      ← rieszEnergy_def, hinner_0] at hle
    rw [← ENNReal.ofReal_toReal (rieszMutualEnergy_lt_top hσ hν.1).ne,
      ← ENNReal.ofReal_toReal (rieszMutualEnergy_lt_top hπ_fin hν.1).ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨π, ⟨hπ_mem, hmin_dist, hinner_0, hvar_mut⟩, fun π' ⟨hπ'_mem, hπ'_min, _⟩ ↦ ?_⟩
  have hmid : MemStrongEnergyClosure n α A ((ENNReal.ofReal (1 / 2)) • (π + π')) :=
    (hπ_mem.add hαn hπ'_mem).smul hαn ENNReal.ofReal_ne_top
  have h_par := rieszEnergyDistSq_add_rieszEnergyDistSq hαn hσ hσ hπ_fin hπ'_mem.1
  have h_le1 := hmin_dist π' hπ'_mem; have h_le2 := hπ'_min π hπ_mem
  have hmid_le := hmin_dist _ hmid
  have hmid_eq : rieszEnergyDistSq n α σ ((ENNReal.ofReal (1 / 2)) • (π + π')) =
      (1 / 2 : ℝ) ^ 2 * rieszEnergyDistSq n α (σ + σ) (π + π') := by
    have heq_f : rieszLpFeature hαn hσ - rieszLpFeature hαn hmid.1 =
        (1 / 2 : ℝ) • (rieszLpFeature hαn (hσ.add hσ) -
          rieszLpFeature hαn (hπ_fin.add hπ'_mem.1)) := by
      rw [rieszLpFeature_smul hαn (hπ_fin.add hπ'_mem.1) ENNReal.ofReal_ne_top,
        rieszLpFeature_add hαn hσ hσ, ENNReal.toReal_ofReal (by norm_num)]
      module
    rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hσ hmid.1, heq_f, norm_smul,
      Real.norm_of_nonneg (by norm_num), mul_pow,
      ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hσ.add hσ) (hπ_fin.add hπ'_mem.1)]
  have hdiff0 : rieszEnergyDistSq n α (σ + π') (π + σ) = rieszEnergyDistSq n α π π' := by
    rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hσ.add hπ'_mem.1) (hπ_fin.add hσ),
      rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hπ_fin hπ'_mem.1,
      rieszLpFeature_add hαn hσ hπ'_mem.1, rieszLpFeature_add hαn hπ_fin hσ]
    have : (rieszLpFeature hαn hσ + rieszLpFeature hαn hπ'_mem.1) -
        (rieszLpFeature hαn hπ_fin + rieszLpFeature hαn hσ) =
        -(rieszLpFeature hαn hπ_fin - rieszLpFeature hαn hπ'_mem.1) := by abel
    rw [this, norm_neg]
  rw [hdiff0] at h_par
  have h0 : rieszEnergyDistSq n α π π' = 0 := by
    have hnn := rieszEnergyDistSq_nonneg hαn hπ_fin hπ'_mem.1; linarith
  exact ((rieszEnergyDistSq_eq_zero_iff hα0 hαn hπ_fin hπ'_mem.1).mp h0).symm

end Papers.arxiv_2202_12418
