module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemBenchmarkHat
public import Papers.arxiv_2205_11294.CemOnlineScheme

/-!
# Section 5 Non-Vacuity Synthesis for Single- and Dual-Continuum Benchmarks

Combines the Section 5 constitutive laws, finite element spaces, multiscale basis construction,
contraction analysis, and online CEM-GMsFEM trajectory existence on $\Omega = (0, 1)^2$
(`arXiv:2205.11294v1`, Section 5) under standard Lean axioms:

1. Channelized $1$-continuum exponential Richards solvability (`\eqref{eq:original0}` with
   constant forcing $1$ and `\eqref{eq:original00}` with nonzero sinusoidal forcing
   `sinusoidalForcingL2`) on `multiContinuumQ1Submodule 1 benchmarkFineGrid`.
2. A $4 \times 4$ coarse `multiscaleSubmodule` ($m = 3$, $L_{\mathrm{aux}} = 4$,
   $\dim(\mathbf{V}_{\mathrm{ms}}) = 64$) supporting a $20$-step asymmetric Gardner--Basha
   backward-Euler trajectory (`\eqref{nex2}`, $\sigma = 100$, $\tau = 1/10$, $M = 1/8 < 1/4$).
3. Discrete CEM geometric Picard contraction ($\lambda_{\mathrm{Pic}} < 1$) and an explicit
   halted `IsCemOnlineTrajectory` for the asymmetric Gardner--Basha/rational-exchange law
   (`truncatedGardnerBashaConductivity` and `truncatedRationalExchange`) at tolerance
   `benchmarkPicardTolerance` ($\delta_0 = 10^{-5}$) on `W_skew ≤ multiContinuumQ1Submodule 2
   benchmarkFineGrid`, with nonvanishing exact solution `p_sol ≠ 0` and halted state `p_ms 1 ≠ 0`.

## Main declarations

- `Papers.arxiv_2205_11294.exists_benchmark_singleContinuum_expRichards`: channelized
  exponential $1$-continuum steady and backward-Euler solvability on `benchmarkFineGrid`.
- `Papers.arxiv_2205_11294.exists_benchmark_multiscale_gardnerBasha_trajectory`: $64$-dimensional
  $4 \times 4$ `multiscaleSubmodule` and $20$-step asymmetric Gardner--Basha trajectory.
- `Papers.arxiv_2205_11294.exists_benchmark_dualContinuum_onlineTrajectory`: discrete CEM
  geometric Picard contraction and halted online trajectory at tolerance $\delta_0 = 10^{-5}$.
- `Papers.arxiv_2205_11294.exists_benchmark_cemOnline_pipeline`: unified end-to-end Section 5
  non-vacuity synthesis.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`):
  - Section 5 (, lines 1750--2410): `\eqref{eq:original0}`,
    `\eqref{eq:original00}`, `\eqref{nex2}`, `\eqref{Kr}`, and Tables 1--4.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

section BenchmarkSynthesis

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma clm_smul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (c d : ℝ) (u v : E) :
    B (c • u) (d • v) = c * (d * B u v) := by
  rw [B.map_smul c u, smul_apply, (B u).map_smul d v, smul_eq_mul, smul_eq_mul]

private lemma isInitialCemProjection_zero {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Submodule ℝ (MultiContinuumSpace N Ω))
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) :
    IsInitialCemProjection W κ Q 0 (0 : W) :=
  (isInitialCemProjection_iff_coupledRichardsForm W hκ hQ 0 0).mpr fun v ↦
    congrArg (fun z ↦ coupledRichardsForm hκ hQ Ω 0 z v.1) Submodule.coe_zero

private lemma steady_fin_one_ne_zero_of_inner_pos {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Submodule ℝ (MultiContinuumSpace 1 Ω))
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {f : MultiContinuumL2 1 Ω} {p_st : W}
    (hp : IsSubspaceSteadySolution W κ₁ Q₁ f p_st)
    {v : MultiContinuumSpace 1 Ω} (hv : v ∈ W)
    (hpos : 0 < ⟪f 0, TauCeti.W1p0.valueL (v 0)⟫_ℝ) : p_st ≠ 0 := by
  intro h0
  have htest := ((isSubspaceSteadySolution_of_fin_one W f p_st).mp hp) v hv
  have hp0 : (p_st : MultiContinuumSpace 1 Ω) 0 = 0 :=
    congrArg (fun z : W ↦ z.1 0) h0
  have hz : richardsDiffusionIntegral κ₁ Ω 0 0 0 (v 0) = 0 :=
    richardsDiffusionIntegral_zero_left κ₁ Ω 0 0 (v 0)
  have hdiff0 : richardsDiffusionIntegral κ₁ Ω 0 ((p_st : MultiContinuumSpace 1 Ω) 0)
      ((p_st : MultiContinuumSpace 1 Ω) 0) (v 0) = 0 :=
    (congrArg (fun z ↦ richardsDiffusionIntegral κ₁ Ω 0 z z (v 0)) hp0).trans hz
  exact hpos.ne' (htest.2.symm.trans hdiff0)

private lemma backwardEuler_zero_ne_zero_of_inner_pos {d N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (W : Submodule ℝ (MultiContinuumSpace N Ω))
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    {τ : ℝ} {f : MultiContinuumL2 N Ω} {p_sol : W}
    (hp : IsSubspaceBackwardEulerStep W κ Q τ 0 f p_sol)
    {v : MultiContinuumSpace N Ω} (hv : v ∈ W)
    (hpos : 0 < ⟪f, multiContinuumValueL N Ω v⟫_ℝ) : p_sol ≠ 0 := by
  intro h0
  have htest := ((isSubspaceBackwardEulerStep_iff_coupledRichardsForm W hκ hQ τ 0 f p_sol).mp
    hp).2 v hv
  have hp0 : (p_sol : MultiContinuumSpace N Ω) = 0 :=
    (congrArg Subtype.val h0).trans Submodule.coe_zero
  have ht1 : τ⁻¹ * ⟪multiContinuumValueL N Ω ((p_sol : MultiContinuumSpace N Ω) - 0),
      multiContinuumValueL N Ω v⟫_ℝ = 0 := by
    have hm : multiContinuumValueL N Ω ((p_sol : MultiContinuumSpace N Ω) - 0) = 0 :=
      (congrArg (fun z ↦ multiContinuumValueL N Ω (z - 0)) hp0).trans
        ((congrArg (multiContinuumValueL N Ω) (sub_zero _)).trans
          (multiContinuumValueL N Ω).map_zero)
    exact (congrArg (fun z ↦ τ⁻¹ * ⟪z, multiContinuumValueL N Ω v⟫_ℝ) hm).trans
      ((congrArg (τ⁻¹ * ·) (inner_zero_left _)).trans (mul_zero _))
  have ht2 : coupledRichardsForm hκ hQ Ω (p_sol : MultiContinuumSpace N Ω)
      (p_sol : MultiContinuumSpace N Ω) v = 0 := by
    have h0' : coupledRichardsForm hκ hQ Ω (0 : MultiContinuumSpace N Ω) 0 v = 0 := by
      rw [(coupledRichardsForm hκ hQ Ω 0).map_zero, zero_apply]
    exact (congrArg (fun z ↦ coupledRichardsForm hκ hQ Ω z z v) hp0).trans h0'
  exact hpos.ne' (htest.symm.trans ((congrArg₂ (· + ·) ht1 ht2).trans (add_zero _)))

private lemma sin_pi_pos_on_unitSquare {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain)
    (r : Fin 2) : 0 ≤ Real.sin (Real.pi * x r) := by
  have hx' := mem_unitSquareDomain_iff.mp hx r
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx'.1.le)
    (mul_le_of_le_one_right Real.pi_pos.le hx'.2.le)

private lemma inner_pos_sinusoidal_benchmarkFineHat :
    0 < ⟪sinusoidalForcingL2 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ := by
  refine inner_pos_benchmarkFineHat
    ((Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj 0).continuous)).mul
      (Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj 1).continuous)))
    (sinusoidalForcingL2_ae_and_ne_zero.1.mono fun x hx ↦ hx.trans (sinusoidalForcingFun_apply x))
    (fun x hx ↦ mul_nonneg (sin_pi_pos_on_unitSquare hx 0) (sin_pi_pos_on_unitSquare hx 1)) ?_
  change 0 < Real.sin (Real.pi * (1 / 128 : ℝ)) * Real.sin (Real.pi * (1 / 128 : ℝ))
  have hs : 0 < Real.sin (Real.pi * (1 / 128 : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by norm_num))
      (mul_lt_of_lt_one_right Real.pi_pos (by norm_num))
  exact mul_pos hs hs

private lemma continuous_truncatedExpConductivity (κ_sp : EuclideanSpace ℝ (Fin 2) → ℝ)
    (M : ℝ) (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun s ↦ truncatedExpConductivity κ_sp M i x s) := by
  simp only [truncatedExpConductivity_apply]
  exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.max (continuous_const.min continuous_id)))

private lemma memLp_constOne_unitSquare :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr isBounded_unitSquareDomain.measure_lt_top.ne
  exact MemLp.of_bound aestronglyMeasurable_const (1 : ℝ)
    (Filter.Eventually.of_forall fun _ ↦ by norm_num)

private def constOneForcingL2 : MultiContinuumL2 1 unitSquareDomain :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ memLp_constOne_unitSquare.toLp (fun _ ↦ 1)

private lemma constOneForcingL2_ae :
    (constOneForcingL2 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) :=
  MemLp.coeFn_toLp memLp_constOne_unitSquare

private lemma inner_pos_constOne_benchmarkFineHat :
    0 < ⟪constOneForcingL2 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ :=
  inner_pos_benchmarkFineHat continuous_const constOneForcingL2_ae (fun _ _ ↦ zero_le_one)
    zero_lt_one

private lemma constOneForcingL2_ne_zero : constOneForcingL2 ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun z : MultiContinuumL2 1 unitSquareDomain ↦
    ⟪z 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ) h0
  rw [PiLp.zero_apply, inner_zero_left] at h1
  exact inner_pos_constOne_benchmarkFineHat.ne' h1

/-- End-to-end Section 5.1 channelized exponential single-continuum Richards verification on
`multiContinuumQ1Submodule 1 benchmarkFineGrid`: constructs a two-phase permeability field
$\kappa_1 \in \{10, 1000\}$ on $(0, 1)^2$, verifies `IsConductivityFamily` for the truncated
exponential conductivity $\kappa_1(x) e^p$, proves strict forcing pairings against
`benchmarkFineHat`, and yields nonvanishing steady (`\eqref{eq:original0}` with constant forcing
$1$) and backward-Euler (`\eqref{eq:original00}` with sinusoidal forcing) fine-grid solutions. -/
theorem exists_benchmark_singleContinuum_expRichards :
    ∃ κ₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsChannelPermeability κ₁ 10 1000 ∧
      sinusoidalForcingL2 ≠ 0 ∧
      0 < ⟪sinusoidalForcingL2 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ ∧
      ∀ {M : ℝ}, 0 ≤ M →
        let Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ _ _ _ _ ↦ 1
        IsConductivityFamily (truncatedExpConductivity κ₁ M)
          (10 * Real.exp (-M)) (1000 * Real.exp M) ∧
        (∃ (f_st : MultiContinuumL2 1 unitSquareDomain)
            (p_st : multiContinuumQ1Submodule 1 benchmarkFineGrid),
          f_st ≠ 0 ∧
          ((f_st 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
            volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ 1) ∧
          p_st ≠ 0 ∧
          IsSubspaceSteadySolution (multiContinuumQ1Submodule 1 benchmarkFineGrid)
            (truncatedExpConductivity κ₁ M) Q₁ f_st p_st) ∧
        ∀ {τ : ℝ}, 0 < τ → ∀ p_prev : MultiContinuumSpace 1 unitSquareDomain,
          ∃ p_sol : multiContinuumQ1Submodule 1 benchmarkFineGrid,
            IsSubspaceBackwardEulerStep (multiContinuumQ1Submodule 1 benchmarkFineGrid)
              (truncatedExpConductivity κ₁ M) Q₁ τ p_prev sinusoidalForcingL2 p_sol ∧
            (p_prev = 0 → p_sol ≠ 0) := by
  let hex_k := exists_isChannelPermeability_unitSquare
    (κ_bg := 10) (κ_ch := 1000) (by norm_num) (by norm_num)
  let κ₁ := hex_k.choose
  have hκ₁ := hex_k.choose_spec.1
  refine ⟨κ₁, hκ₁, sinusoidalForcingL2_ae_and_ne_zero.2,
    inner_pos_sinusoidal_benchmarkFineHat, fun {M} hM ↦ ?_⟩
  dsimp only
  have hκ_fam := (isConductivityFamily_truncatedExpConductivity hκ₁ hM).2.1
  have hQ₁ : IsExchangeFamily (d := 2) (N := 1) (fun _ _ _ _ _ ↦ 1) 1 1 :=
    isExchangeFamily_iff.mpr
      ⟨zero_lt_one, fun _ _ ↦ measurable_const, fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hQ₁_symm : IsSymmetricExchange (d := 2) (N := 1) (fun _ _ _ _ _ ↦ 1) :=
    isSymmetricExchange_iff.mpr fun _ _ _ _ _ ↦ rfl
  have hex_st := exists_subspaceSteadySolution_of_symmetric
    (multiContinuumQ1Submodule 1 benchmarkFineGrid) hκ_fam hQ₁ hQ₁_symm (by decide)
    isBounded_unitSquareDomain (continuous_truncatedExpConductivity κ₁ M)
    (fun _ _ _ ↦ continuous_const) constOneForcingL2
  let p_st := hex_st.choose
  have hp_st := hex_st.choose_spec
  let hat1 : MultiContinuumSpace 1 unitSquareDomain :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkFineHat
  have hhat1_mem : hat1 ∈ multiContinuumQ1Submodule 1 benchmarkFineGrid :=
    (mem_multiContinuumQ1Submodule_iff benchmarkFineGrid).mpr
      fun _ ↦ benchmarkFineHat_mem_bilinearQ1
  have hpst_ne : p_st ≠ 0 :=
    steady_fin_one_ne_zero_of_inner_pos (multiContinuumQ1Submodule 1 benchmarkFineGrid) hp_st
      hhat1_mem inner_pos_constOne_benchmarkFineHat
  refine ⟨hκ_fam, ⟨constOneForcingL2, p_st, constOneForcingL2_ne_zero, constOneForcingL2_ae,
      hpst_ne, hp_st⟩, fun {τ} hτ p_prev ↦ ?_⟩
  have hex_sol := exists_isSubspaceBackwardEulerStep_of_symmetric
    (multiContinuumQ1Submodule 1 benchmarkFineGrid) hκ_fam hQ₁ hQ₁_symm
    (continuous_truncatedExpConductivity κ₁ M) (fun _ _ _ ↦ continuous_const) hτ p_prev
    sinusoidalForcingL2
  let p_sol := hex_sol.choose
  have hp_sol := hex_sol.choose_spec
  refine ⟨p_sol, hp_sol, fun hp_prev0 ↦ ?_⟩
  have hp_sol0 : IsSubspaceBackwardEulerStep (multiContinuumQ1Submodule 1 benchmarkFineGrid)
      (truncatedExpConductivity κ₁ M) (fun _ _ _ _ _ ↦ 1) τ 0 sinusoidalForcingL2 p_sol := by
    subst hp_prev0; exact hp_sol
  have hpos_sin : 0 < ⟪sinusoidalForcingL2, multiContinuumValueL 1 unitSquareDomain hat1⟫_ℝ := by
    have hsum := inner_multiContinuumValueL_eq_sum sinusoidalForcingL2 hat1
    have hfun := Fin.sum_univ_one fun i : Fin 1 ↦
      ⟪sinusoidalForcingL2 i, TauCeti.W1p0.valueL (hat1 i)⟫_ℝ
    have hhat0 : ⟪sinusoidalForcingL2 0, TauCeti.W1p0.valueL (hat1 0)⟫_ℝ =
        ⟪sinusoidalForcingL2 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ := rfl
    exact lt_of_lt_of_eq inner_pos_sinusoidal_benchmarkFineHat
      (hsum.trans (hfun.trans hhat0)).symm
  exact backwardEuler_zero_ne_zero_of_inner_pos (multiContinuumQ1Submodule 1 benchmarkFineGrid)
    hκ_fam hQ₁ hp_sol0 hhat1_mem hpos_sin

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
  match k with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))

private def quadLo {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex) (k : Fin 4)
    (r : Fin 2) : ℝ :=
  let lo := G.knot r (j r).castSucc
  let mid := (G.knot r (j r).castSucc + G.knot r (j r).succ) / 2
  if r = 0 then (if k = 0 ∨ k = 2 then lo else mid)
  else (if k = 0 ∨ k = 1 then lo else mid)

private def quadHi {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex) (k : Fin 4)
    (r : Fin 2) : ℝ :=
  let mid := (G.knot r (j r).castSucc + G.knot r (j r).succ) / 2
  let hi := G.knot r (j r).succ
  if r = 0 then (if k = 0 ∨ k = 2 then mid else hi)
  else (if k = 0 ∨ k = 1 then mid else hi)

private def quadSubBox {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox (quadLo G j k) (quadHi G j k)

private lemma quadSubBox_lt {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) (r : Fin 2) : quadLo G j k r < quadHi G j k r := by
  have hlt : G.knot r (j r).castSucc < G.knot r (j r).succ :=
    G.knot_strictMono r (j r).castSucc_lt_succ
  rcases fin2_cases r with rfl | rfl <;> rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [quadLo, quadHi] <;> norm_num <;> linarith only [hlt]

private lemma quadSubBox_nonempty {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : (quadSubBox G j k : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  FiniteElement.nonempty_openBox (quadSubBox_lt G j k)

private lemma quadSubBox_le_cellBox {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : quadSubBox G j k ≤ G.cellBox j := by
  intro x hx
  rw [quadSubBox, FiniteElement.mem_openBox_iff] at hx
  rw [CartesianBoxGrid.mem_cellBox_iff]
  intro r
  have hxr := hx r
  have hlt : G.knot r (j r).castSucc < G.knot r (j r).succ :=
    G.knot_strictMono r (j r).castSucc_lt_succ
  rcases fin2_cases r with rfl | rfl <;> rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [quadLo, quadHi] at hxr <;> norm_num at hxr <;>
    constructor <;> linarith only [hxr.1, hxr.2, hlt]

private lemma quadSubBox_disjoint {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    {k l : Fin 4} (hkl : k ≠ l) :
    Disjoint (quadSubBox G j k : Set (EuclideanSpace ℝ (Fin 2)))
      (quadSubBox G j l : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Set.disjoint_left]
  intro x hxk hxl
  rw [SetLike.mem_coe, quadSubBox, FiniteElement.mem_openBox_iff] at hxk hxl
  have hxk0 := hxk 0
  have hxk1 := hxk 1
  have hxl0 := hxl 0
  have hxl1 := hxl 1
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    simp only [quadLo, quadHi] at hxk0 hxk1 hxl0 hxl1 <;>
    norm_num at hxk0 hxk1 hxl0 hxl1 <;>
    first | exact absurd rfl hkl | linarith only [hxk0.1, hxk0.2, hxl0.1, hxl0.2] |
      linarith only [hxk1.1, hxk1.2, hxl1.1, hxl1.2]

private def quadModeRaw {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : RichardsSpace (quadSubBox G j k) :=
  (TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := quadSubBox G j k) (p := 2)
    (quadSubBox_nonempty G j k)).choose

private lemma quadModeRaw_ne {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : TauCeti.W1p.value (quadModeRaw G j k).1 ≠ 0 :=
  (TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := quadSubBox G j k) (p := 2)
    (quadSubBox_nonempty G j k)).choose_spec

private def quadModeExt {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : RichardsSpace (G.cellBox j) :=
  TauCeti.W1p0.extendByZeroL (quadSubBox_le_cellBox G j k) (quadModeRaw G j k)

private def quadModeLoc {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : LocalContinuumSpace 2 (G.cellBox j) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (quadModeExt G j k).1 else 0

private lemma quadModeLoc_zero {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : quadModeLoc G j k 0 = (quadModeExt G j k).1 := by
  rfl

private lemma quadModeLoc_one {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (k : Fin 4) : quadModeLoc G j k 1 = 0 := by
  rfl

private lemma quadModeLoc_l2_ne_zero {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b)
    (j : G.CellIndex) (k : Fin 4) :
    localMultiContinuumValueL (quadModeLoc G j k) ≠ 0 := by
  intro h0
  have hc0 : (localMultiContinuumValueL (quadModeLoc G j k)) 0 = 0 := by
    rw [h0, PiLp.zero_apply]
  rw [localMultiContinuumValueL_apply, quadModeLoc_zero, quadModeExt,
    TauCeti.W1p0.value_extendByZeroL] at hc0
  let E := TauCeti.extendByZeroLpₗᵢ (F := ℝ) ℝ volume
    (quadSubBox G j k).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (quadSubBox_le_cellBox G j k)) (p := (2 : ℝ≥0∞))
  have hc0' : E (TauCeti.W1p.value (quadModeRaw G j k).1) = 0 := hc0
  exact quadModeRaw_ne G j k (E.injective (hc0'.trans E.map_zero.symm))

private lemma quadModeExt_ae_eq_zero_of_notMem {a b : Fin 2 → ℝ} (G : CartesianBoxGrid 2 a b)
    (j : G.CellIndex) (k : Fin 4) :
    ∀ᵐ x ∂volume.restrict (G.cellBox j : Set (EuclideanSpace ℝ (Fin 2))),
      x ∉ (quadSubBox G j k : Set (EuclideanSpace ℝ (Fin 2))) →
      TauCeti.W1p.value (quadModeExt G j k).1 x = 0 := by
  have h1 : TauCeti.W1p.value (quadModeExt G j k).1 =
      TauCeti.extendByZeroLpₗᵢ (F := ℝ) ℝ volume
        (quadSubBox G j k).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (quadSubBox_le_cellBox G j k)) (p := (2 : ℝ≥0∞))
        (TauCeti.W1p.value (quadModeRaw G j k).1) := by
    rw [quadModeExt, TauCeti.W1p0.value_extendByZeroL]
  have h2 := TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem (F := ℝ) ℝ (μ := volume)
    (quadSubBox G j k).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (quadSubBox_le_cellBox G j k)) (p := (2 : ℝ≥0∞))
    (TauCeti.W1p.value (quadModeRaw G j k).1)
  filter_upwards [h2] with x hx hnot
  have hfn : TauCeti.W1p.value (quadModeExt G j k).1 x =
      TauCeti.extendByZeroLpₗᵢ (F := ℝ) ℝ volume
        (quadSubBox G j k).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (quadSubBox_le_cellBox G j k)) (p := (2 : ℝ≥0∞))
        (TauCeti.W1p.value (quadModeRaw G j k).1) x :=
    congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x) h1
  exact hfn.trans (hx hnot)

private lemma sampleLocalMassH1Form_fin_two_eq_zero {a b : Fin 2 → ℝ}
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {κ_min κ_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox a b)) (weights : Fin 1 → ℝ)
    (u v : LocalContinuumSpace 2 (G.cellBox j)) (hu1 : u 1 = 0)
    (h0 : localSpectralWeightForm hκ G j 0
      (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) 0) (u 0) (v 0) = 0) :
    sampleLocalMassH1Form hκ G j samples weights u v = 0 := by
  have h1 : sampleLocalMassH1Form hκ G j samples weights u v =
      ∑ s : Fin 1, weights s *
        localCoupledWeightForm hκ G j
          (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s)) u v :=
    sampleLocalMassH1Form_apply hκ G j samples weights u v
  have h2 : (∑ s : Fin 1, weights s *
        localCoupledWeightForm hκ G j
          (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s)) u v) =
      weights 0 * localCoupledWeightForm hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0)) u v :=
    Fin.sum_univ_one (fun s : Fin 1 ↦ weights s *
      localCoupledWeightForm hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s)) u v)
  have h3 : localCoupledWeightForm hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0)) u v =
      ∑ i : Fin 2, localSpectralWeightForm hκ G j i
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) i) (u i) (v i) :=
    localCoupledWeightForm_apply hκ G j _ u v
  have h4 : (∑ i : Fin 2, localSpectralWeightForm hκ G j i
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) i) (u i) (v i)) =
      localSpectralWeightForm hκ G j 0
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) 0) (u 0) (v 0) +
      localSpectralWeightForm hκ G j 1
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) 1) (u 1) (v 1) :=
    Fin.sum_univ_two (fun i : Fin 2 ↦ localSpectralWeightForm hκ G j i
      (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) i) (u i) (v i))
  have h5 : localSpectralWeightForm hκ G j 1
      (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) 1) (u 1) (v 1) = 0 := by
    let B := localSpectralWeightForm hκ G j 1
      (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples 0) 1)
    exact (congrArg (fun x ↦ B x (v 1)) hu1).trans
      ((congrArg (fun f : TauCeti.W1p volume (G.cellBox j) 2 →L[ℝ] ℝ ↦ f (v 1)) B.map_zero).trans
        (zero_apply (v 1)))
  rw [h1, h2, h3, h4, h0, h5, add_zero, mul_zero]

private lemma quadModeLoc_mass_eq_zero_of_ne {a b : Fin 2 → ℝ}
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {κ_min κ_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox a b)) (weights : Fin 1 → ℝ)
    {k l : Fin 4} (hkl : k ≠ l) :
    sampleLocalMassH1Form hκ G j samples weights (quadModeLoc G j k) (quadModeLoc G j l) = 0 := by
  refine sampleLocalMassH1Form_fin_two_eq_zero hκ G j samples weights _ _
    (quadModeLoc_one G j k) ?_
  rw [localSpectralWeightForm_apply, quadModeLoc_zero, quadModeLoc_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [quadModeExt_ae_eq_zero_of_notMem G j k,
    quadModeExt_ae_eq_zero_of_notMem G j l] with x hxk hxl
  by_cases hmem : x ∈ (quadSubBox G j k : Set (EuclideanSpace ℝ (Fin 2)))
  · have hnot : x ∉ (quadSubBox G j l : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Set.disjoint_left.mp (quadSubBox_disjoint G j hkl)) hmem
    rw [Pi.zero_apply, hxl hnot, mul_zero]
  · rw [Pi.zero_apply, hxk hmem, mul_zero, zero_mul]

private lemma quadModeLoc_mass_pos {a b : Fin 2 → ℝ}
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {κ_min κ_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid 2 a b) (j : G.CellIndex)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox a b)) {weights : Fin 1 → ℝ}
    (hw : ∀ s, 0 < weights s) (k : Fin 4) :
    0 < sampleLocalMassH1Form hκ G j samples weights (quadModeLoc G j k) (quadModeLoc G j k) := by
  obtain ⟨cR, hcR_pos, hcR⟩ :=
    isCoercive_sampleLocalMassForm (by decide : 0 < 2) Nat.one_pos hκ G j samples hw
  have hnorm_pos : 0 < ‖localMultiContinuumValueL (quadModeLoc G j k)‖ :=
    norm_pos_iff.mpr (quadModeLoc_l2_ne_zero G j k)
  have hle := hcR (localMultiContinuumValueL (quadModeLoc G j k))
  have heq : sampleLocalMassForm hκ G j samples weights
        (localMultiContinuumValueL (quadModeLoc G j k))
        (localMultiContinuumValueL (quadModeLoc G j k)) =
      sampleLocalMassH1Form hκ G j samples weights (quadModeLoc G j k) (quadModeLoc G j k) := by
    simp only [sampleLocalMassH1Form_apply, sampleLocalMassForm_apply,
      localCoupledWeightForm_apply, localCoupledWeightL2Form_apply,
      localSpectralWeightForm_apply, localMultiContinuumValueL_apply]
  rw [← heq]
  exact lt_of_lt_of_le (mul_pos (mul_pos hcR_pos hnorm_pos) hnorm_pos) hle

private def quadAuxBasis {a b : Fin 2 → ℝ}
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {κ_min κ_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid 2 a b)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox a b)) (weights : Fin 1 → ℝ)
    (j : G.CellIndex) (k : Fin 4) : LocalContinuumSpace 2 (G.cellBox j) :=
  (Real.sqrt (sampleLocalMassH1Form hκ G j samples weights (quadModeLoc G j k)
    (quadModeLoc G j k)))⁻¹ • quadModeLoc G j k

private lemma quadAuxBasis_ortho {a b : Fin 2 → ℝ}
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {κ_min κ_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid 2 a b)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox a b)) {weights : Fin 1 → ℝ}
    (hw : ∀ s, 0 < weights s) (j : G.CellIndex) (k l : Fin 4) :
    sampleLocalMassH1Form hκ G j samples weights
      (quadAuxBasis hκ G samples weights j k) (quadAuxBasis hκ G samples weights j l) =
      if k = l then 1 else 0 := by
  have hmul : sampleLocalMassH1Form hκ G j samples weights
        (quadAuxBasis hκ G samples weights j k) (quadAuxBasis hκ G samples weights j l) =
      (Real.sqrt (sampleLocalMassH1Form hκ G j samples weights (quadModeLoc G j k)
          (quadModeLoc G j k)))⁻¹ *
        ((Real.sqrt (sampleLocalMassH1Form hκ G j samples weights (quadModeLoc G j l)
            (quadModeLoc G j l)))⁻¹ *
          sampleLocalMassH1Form hκ G j samples weights (quadModeLoc G j k)
            (quadModeLoc G j l)) :=
    clm_smul_smul (sampleLocalMassH1Form hκ G j samples weights) _ _
      (quadModeLoc G j k) (quadModeLoc G j l)
  by_cases hkl : k = l
  · subst hkl
    have hpos := quadModeLoc_mass_pos hκ G j samples hw k
    have hit : (if k = k then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    refine hmul.trans ?_ |>.trans hit.symm
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · have hit : (if k = l then (1 : ℝ) else 0) = 0 := ite_eq_right hkl
    have h0 := quadModeLoc_mass_eq_zero_of_ne hκ G j samples weights hkl
    exact (hmul.trans ((congrArg (_ * ·) ((congrArg (_ * ·) h0).trans (mul_zero _))).trans
      (mul_zero _))).trans hit.symm

private lemma continuous_truncatedGardnerBashaConductivity
    (κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (α_G M : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun s ↦ truncatedGardnerBashaConductivity κ_sp α_G M i x s) := by
  simp only [truncatedGardnerBashaConductivity_apply, gardnerBashaKr_apply]
  exact continuous_const.mul (continuous_const.max
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))

private lemma continuous_truncatedRationalExchange (σ M : ℝ) (i l : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (hM : 0 ≤ M) :
    Continuous (fun p : ℝ × ℝ ↦ truncatedRationalExchange σ M i l x p.1 p.2) := by
  simp only [truncatedRationalExchange_apply]
  exact continuous_const.div (continuous_const.add (continuous_const.min continuous_fst.abs))
    fun p ↦ (add_pos_of_pos_of_nonneg zero_lt_one (le_min hM (abs_nonneg p.1))).ne'

private lemma exp_gb_conduct_exchange_data :
    ∃ (κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsChannelPermeability (κ_sp 0) 10 10000 ∧
      IsChannelPermeability (κ_sp 1) 1 10 ∧
      IsConductivityFamily (truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8))
        (1 * Real.exp (-(1 / 10) * (1 / 8))) 10000 ∧
      IsStateLipschitzConductivity (truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8)) 1000 ∧
      IsExchangeFamily (truncatedRationalExchange 100 (1 / 8)) (100 / (1 + 1 / 8)) 100 ∧
      ¬ IsSymmetricExchange (truncatedRationalExchange 100 (1 / 8)) ∧
      IsStateLipschitzExchange (truncatedRationalExchange 100 (1 / 8)) 100 := by
  obtain ⟨κ₁, hκ₁, _, _⟩ :=
    exists_isChannelPermeability_unitSquare (κ_bg := 10) (κ_ch := 10000) (by norm_num) (by norm_num)
  obtain ⟨κ₂, hκ₂, _, _⟩ :=
    exists_isChannelPermeability_unitSquare (κ_bg := 1) (κ_ch := 10) (by norm_num) (by norm_num)
  let κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ if i = 0 then κ₁ else κ₂
  have hmeas : ∀ i, Measurable (κ_sp i) := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact (isChannelPermeability_iff.mp hκ₁).1
    · exact (isChannelPermeability_iff.mp hκ₂).1
  have hbds : ∀ i x, 1 ≤ κ_sp i x ∧ κ_sp i x ≤ 10000 := fun i x ↦ by
    rcases fin2_cases i with rfl | rfl
    · have hb := hκ₁.bounds x
      change 1 ≤ κ₁ x ∧ κ₁ x ≤ 10000
      exact ⟨by linarith only [hb.2.1], hb.2.2⟩
    · have hb := hκ₂.bounds x
      change 1 ≤ κ₂ x ∧ κ₂ x ≤ 10000
      exact ⟨hb.2.1, by linarith only [hb.2.2]⟩
  obtain ⟨_, hκ_fam, hκ_lip⟩ := isConductivityFamily_and_lipschitz_truncatedGardnerBashaConductivity
    (by norm_num) hmeas hbds (α_G := 1 / 10) (M := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨_, hQ_fam, hQ_asymm, hQ_lip⟩ :=
    isExchangeFamily_and_asymmetric_truncatedRationalExchange (σ := 100) (M := 1 / 8)
      (by norm_num) (by norm_num)
  refine ⟨κ_sp, hκ₁, hκ₂, hκ_fam, isStateLipschitzConductivity_iff.mpr ⟨by norm_num, fun i x p₁ p₂ ↦
    (hκ_lip i x p₁ p₂).trans_eq (by norm_num)⟩, hQ_fam, hQ_asymm,
    isStateLipschitzExchange_iff.mpr ⟨by norm_num, fun i l x s₁ s₂ t₁ t₂ ↦
      le_trans (hQ_lip i l x s₁ s₂ t₁ t₂) (mul_le_mul_of_nonneg_left
        ((Real.sqrt_sq_eq_abs (s₁ - t₁)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))) (by norm_num))⟩⟩

/-- Section 5.2 non-vacuity synthesis on the $4 \times 4$ coarse grid ($H = 1/4$, $m = 3$,
$L_{\mathrm{aux}} = 4$): constructs a $64$-dimensional `multiscaleSubmodule` ($64 =
\mathrm{multiscaleBasisCount}\ G_4\ 4$) together with a $20$-step asymmetric Gardner--Basha
backward-Euler CEM trajectory `IsCemBackwardEulerTrajectory` (`\eqref{nex2}`, $\sigma = 100$,
$T = 2$, $S = 20$, $\tau = 1/10$, $M = 1/8 < 1/4$) driven by `expSourceSinkL2`. -/
theorem exists_benchmark_multiscale_gardnerBasha_trajectory :
    let G4 := benchmarkCoarseGrid 4 (by norm_num)
    ∃ (κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsChannelPermeability (κ_sp 0) 10 10000 ∧
      IsChannelPermeability (κ_sp 1) 1 10 ∧
      let κ_gb := truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8)
      let Q_gb := truncatedRationalExchange 100 (1 / 8)
      ¬ IsSymmetricExchange Q_gb ∧
      ∃ (hκ_gb : IsConductivityFamily κ_gb (1 * Real.exp (-(1 / 10) * (1 / 8))) 10000)
        (Q₀ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
        (hQ₀ : IsExchangeFamily Q₀ 100 100) (hQ₀_symm : IsSymmetricExchange Q₀)
        (samples : Fin 1 → MultiContinuumSpace 2 unitSquareDomain)
        (φ : ∀ j : G4.CellIndex, Fin 4 → LocalContinuumSpace 2 (G4.cellBox j))
        (hortho : ∀ j k l,
          sampleLocalMassH1Form hκ_gb G4 j samples steadySampleWeight (φ j k) (φ j l) =
            if k = l then 1 else 0),
        let W_ms := multiscaleSubmodule (by decide) Nat.one_pos hκ_gb hQ₀ hQ₀_symm G4 samples
          steadySampleWeight_pos hortho 3
        Module.finrank ℝ W_ms = 64 ∧
        64 = multiscaleBasisCount G4 4 ∧
        ∃ p_ms : ℕ → W_ms,
          IsCemBackwardEulerTrajectory W_ms κ_gb Q_gb 2 20 0 (fun _ ↦ expSourceSinkL2) p_ms := by
  intro G4
  obtain ⟨κ_sp, hκ₁, hκ₂, hκ_gb, _, hQ_gb, hQ_gb_asymm, _⟩ := exp_gb_conduct_exchange_data
  let κ_gb := truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8)
  let Q_gb := truncatedRationalExchange 100 (1 / 8)
  let Q₀ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ _ _ _ _ ↦ 100
  have hQ₀ : IsExchangeFamily Q₀ 100 100 := isExchangeFamily_iff.mpr
    ⟨by norm_num, fun _ _ ↦ measurable_const, fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hQ₀_symm : IsSymmetricExchange Q₀ := isSymmetricExchange_iff.mpr fun _ _ _ _ _ ↦ rfl
  let samples : Fin 1 → MultiContinuumSpace 2 unitSquareDomain := fun _ ↦ 0
  let φ := quadAuxBasis hκ_gb G4 samples steadySampleWeight
  have hortho : ∀ j k l,
      sampleLocalMassH1Form hκ_gb G4 j samples steadySampleWeight (φ j k) (φ j l) =
        if k = l then 1 else 0 :=
    quadAuxBasis_ortho hκ_gb G4 samples steadySampleWeight_pos
  let W_ms : Submodule ℝ (MultiContinuumSpace 2 unitSquareDomain) :=
    multiscaleSubmodule (by decide) Nat.one_pos hκ_gb hQ₀ hQ₀_symm G4 samples
      steadySampleWeight_pos hortho 3
  have hfin64 : Module.finrank ℝ W_ms = 64 := by
    rw [finrank_multiscaleSubmodule]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [mul_comm, ← multiscaleBasisCount_apply G4 4, multiscaleBasisCount_benchmarkTables.1.1]
  have hgard : ((2 : ℕ) - 1 : ℝ) * (100 - 100 / (1 + 1 / 8)) / 2 < (temporalStepSize 2 20)⁻¹ := by
    have hg := (gardnerBasha_sigma100_garding_iff (M := 1 / 8) (by norm_num)).mpr (by norm_num)
    linarith only [hg]
  have hstep : ∀ (p_prev : MultiContinuumSpace 2 unitSquareDomain),
      ∃ p_sol : W_ms, IsSubspaceBackwardEulerStep W_ms κ_gb Q_gb (temporalStepSize 2 20) p_prev
        expSourceSinkL2 p_sol := fun p_prev ↦
    exists_isSubspaceBackwardEulerStep_multiscale_of_asymmetric (by decide) Nat.one_pos hκ_gb hQ₀
      hQ₀_symm G4 samples steadySampleWeight_pos hortho 3 hκ_gb hQ_gb (by decide)
      (continuous_truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8))
      (fun i l x ↦ continuous_truncatedRationalExchange 100 (1 / 8) i l x (by norm_num))
      hgard p_prev expSourceSinkL2
  let p_ms : ℕ → W_ms := Nat.rec 0 (fun _ p_s ↦ (hstep p_s.1).choose)
  have hinit0 : IsInitialCemProjection W_ms κ_gb Q_gb 0 (p_ms 0) :=
    isInitialCemProjection_zero W_ms hκ_gb hQ_gb
  refine ⟨κ_sp, hκ₁, hκ₂, hQ_gb_asymm, hκ_gb, Q₀, hQ₀, hQ₀_symm, samples, φ, hortho, hfin64,
    multiscaleBasisCount_benchmarkTables.1.1.symm, p_ms,
    (isCemBackwardEulerTrajectory_iff).mpr ⟨by norm_num, by decide, hinit0, fun s _ ↦
      (hstep (p_ms s).1).choose_spec⟩⟩

private lemma inner_pos_expSourceSink_skewHat :
    let skewHat : MultiContinuumSpace 2 unitSquareDomain :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then benchmarkFineHat else -benchmarkFineHat
    0 < ⟪expSourceSinkL2, multiContinuumValueL 2 unitSquareDomain skewHat⟫_ℝ := by
  intro skewHat
  have hsum := inner_multiContinuumValueL_eq_sum expSourceSinkL2 skewHat
  have hcont_exp : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0 + x 1)) :=
    Real.continuous_exp.comp ((EuclideanSpace.proj 0).continuous.add
      (EuclideanSpace.proj 1).continuous)
  have hpos0 : 0 < ⟪expSourceSinkL2 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ := by
    refine inner_pos_benchmarkFineHat hcont_exp ?_ (fun x _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _)
    filter_upwards [expSourceSinkL2_ae_and_ne_zero.1 0] with x hx
    exact hx.trans (by rw [expSourceSinkFun_apply]; exact ite_eq_left rfl)
  have hpos1 : 0 < ⟪expSourceSinkL2 1, TauCeti.W1p0.valueL (-benchmarkFineHat)⟫_ℝ := by
    have hval_neg : TauCeti.W1p0.valueL (-benchmarkFineHat) =
        -TauCeti.W1p0.valueL benchmarkFineHat :=
      (TauCeti.W1p0.valueL (mu := volume) (Omega := unitSquareDomain) (p := 2)).map_neg
        benchmarkFineHat
    have hneg : ⟪expSourceSinkL2 1, TauCeti.W1p0.valueL (-benchmarkFineHat)⟫_ℝ =
        ⟪-expSourceSinkL2 1, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ :=
      (congrArg (⟪expSourceSinkL2 1, ·⟫_ℝ) hval_neg).trans
        ((inner_neg_right (expSourceSinkL2 1) (TauCeti.W1p0.valueL benchmarkFineHat)).trans
          (inner_neg_left (expSourceSinkL2 1) (TauCeti.W1p0.valueL benchmarkFineHat)).symm)
    refine lt_of_lt_of_eq (inner_pos_benchmarkFineHat hcont_exp ?_ (fun x _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _)) hneg.symm
    filter_upwards [Lp.coeFn_neg (expSourceSinkL2 1), expSourceSinkL2_ae_and_ne_zero.1 1]
      with x h1 h2
    rw [h1, Pi.neg_apply, h2, expSourceSinkFun_apply,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), neg_neg]
  have hs0 : ⟪expSourceSinkL2 0, TauCeti.W1p0.valueL (skewHat 0)⟫_ℝ =
      ⟪expSourceSinkL2 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ := rfl
  have hs1 : ⟪expSourceSinkL2 1, TauCeti.W1p0.valueL (skewHat 1)⟫_ℝ =
      ⟪expSourceSinkL2 1, TauCeti.W1p0.valueL (-benchmarkFineHat)⟫_ℝ := rfl
  have hfun := Fin.sum_univ_two fun i : Fin 2 ↦
    ⟪expSourceSinkL2 i, TauCeti.W1p0.valueL (skewHat i)⟫_ℝ
  exact lt_of_lt_of_eq (add_pos hpos0 hpos1)
    (hsum.trans (hfun.trans (congrArg₂ (· + ·) hs0 hs1))).symm

private lemma skewHat_comps_ne_zero (W_skew : Submodule ℝ (MultiContinuumSpace 2 unitSquareDomain))
    (hW : W_skew = Submodule.span ℝ {
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then benchmarkFineHat else -benchmarkFineHat})
    {p_sol : W_skew} (hp_ne : p_sol ≠ 0) : ∀ i : Fin 2, p_sol.1 i ≠ 0 := by
  subst hW
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p_sol.2
  have hc0 : c ≠ 0 := fun h0 ↦ hp_ne (Subtype.ext (by rw [← hc, h0, zero_smul]; rfl))
  intro i
  have hpi : p_sol.1 i = c • (WithLp.toLp 2 fun j : Fin 2 ↦
      if j = 0 then benchmarkFineHat else -benchmarkFineHat) i := by
    rw [← hc]; rfl
  rw [hpi]
  rcases fin2_cases i with rfl | rfl
  · exact smul_ne_zero hc0 benchmarkFineHat_ne_zero
  · exact smul_ne_zero hc0 (neg_ne_zero.mpr benchmarkFineHat_ne_zero)

private lemma halting_next_ne_zero {N : ℕ} (hN : 0 < N)
    {W : Submodule ℝ (MultiContinuumSpace N unitSquareDomain)} {u v : W}
    (hstop : MeetsPicardStoppingCriterion unitSquareDomain benchmarkPicardTolerance u.1 v.1) :
    v ≠ 0 := by
  intro h0
  let i₀ : Fin N := ⟨0, hN⟩
  have hnext0 : v.1 i₀ = 0 := congrArg (fun z : W ↦ z.1 i₀) h0
  obtain ⟨_, hst⟩ := meetsPicardStoppingCriterion_iff.mp hstop
  obtain ⟨hnz, hle⟩ := hst i₀
  have hdiff : TauCeti.W1p0.valueL (v.1 i₀ - u.1 i₀) = -TauCeti.W1p0.valueL (u.1 i₀) := by
    have hsub : v.1 i₀ - u.1 i₀ = -(u.1 i₀) := (congrArg (· - u.1 i₀) hnext0).trans (zero_sub _)
    exact (congrArg TauCeti.W1p0.valueL hsub).trans
      ((TauCeti.W1p0.valueL (mu := volume) (Omega := unitSquareDomain) (p := 2)).map_neg (u.1 i₀))
  rw [hdiff, norm_neg, div_self hnz.ne', benchmarkPicardTolerance_def] at hle
  norm_num at hle

/-- End-to-end discrete CEM geometric contraction ($\lambda_{\mathrm{Pic}} < 1$) and halted
online trajectory `IsCemOnlineTrajectory` for the asymmetric Gardner--Basha / rational-exchange
model (`\eqref{nex2}`, `\eqref{Kr}`, $\sigma = 100$, $M = 1/8$) at stopping tolerance
`benchmarkPicardTolerance` ($\delta_0 = 10^{-5}$) on the nontrivial discrete subspace
`W_skew ≤ multiContinuumQ1Submodule 2 benchmarkFineGrid`, with geometric $L^2$ convergence to the
nonvanishing step solution `p_sol ≠ 0` and nonvanishing halted iterate `p_ms 1 ≠ 0`. -/
theorem exists_benchmark_dualContinuum_onlineTrajectory :
    ∃ (κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsChannelPermeability (κ_sp 0) 10 10000 ∧
      IsChannelPermeability (κ_sp 1) 1 10 ∧
      let κ_gb := truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8)
      let Q_gb := truncatedRationalExchange 100 (1 / 8)
      ¬ IsSymmetricExchange Q_gb ∧
      ∃ (W_skew : Submodule ℝ (MultiContinuumSpace 2 unitSquareDomain)),
        W_skew ≤ multiContinuumQ1Submodule 2 benchmarkFineGrid ∧
        expSourceSinkL2 ≠ 0 ∧
        ∃ (τ C_lip : ℝ), 0 < τ ∧ 0 ≤ C_lip ∧
          picardContractionRate C_lip 200 τ < 1 ∧
          ∃ (p_sol : W_skew) (iter : ℕ → ℕ → W_skew) (p_ms : ℕ → W_skew),
            p_sol ≠ 0 ∧ p_ms 1 ≠ 0 ∧
            IsSubspaceBackwardEulerStep W_skew κ_gb Q_gb τ 0 expSourceSinkL2 p_sol ∧
            (∀ n : ℕ, ‖multiContinuumValueL 2 unitSquareDomain ((iter 0 n - p_sol : W_skew) :
                MultiContinuumSpace 2 unitSquareDomain)‖ ≤
              (picardContractionRate C_lip 200 τ) ^ n *
                ‖multiContinuumValueL 2 unitSquareDomain ((0 - p_sol : W_skew) :
                  MultiContinuumSpace 2 unitSquareDomain)‖) ∧
            Filter.Tendsto (iter 0) Filter.atTop (nhds p_sol) ∧
            IsCemOnlineTrajectory W_skew κ_gb Q_gb τ 1 benchmarkPicardTolerance 0
              (fun _ ↦ expSourceSinkL2) (fun _ ↦ 0) iter p_ms := by
  let κ_sp := exp_gb_conduct_exchange_data.choose
  have hgb := exp_gb_conduct_exchange_data.choose_spec
  have hκ₁ := hgb.1
  have hκ₂ := hgb.2.1
  have hκ_gb := hgb.2.2.1
  have hκ_gb_lip := hgb.2.2.2.1
  have hQ_gb := hgb.2.2.2.2.1
  have hQ_gb_asymm := hgb.2.2.2.2.2.1
  have hQ_gb_lip := hgb.2.2.2.2.2.2
  let κ_gb := truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8)
  let Q_gb := truncatedRationalExchange 100 (1 / 8)
  let skewHat : MultiContinuumSpace 2 unitSquareDomain :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then benchmarkFineHat else -benchmarkFineHat
  let W_skew : Submodule ℝ (MultiContinuumSpace 2 unitSquareDomain) :=
    Submodule.span ℝ {skewHat}
  have hle_q1 : W_skew ≤ multiContinuumQ1Submodule 2 benchmarkFineGrid :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((mem_multiContinuumQ1Submodule_iff benchmarkFineGrid).mpr fun i ↦ by
        rcases fin2_cases i with rfl | rfl
        · exact benchmarkFineHat_mem_bilinearQ1
        · exact Submodule.neg_mem _ benchmarkFineHat_mem_bilinearQ1))
  have : FiniteDimensional ℝ W_skew := Submodule.finiteDimensional_of_le hle_q1
  have : CompleteSpace W_skew := (Submodule.isClosed_of_finiteDimensional W_skew).completeSpace_coe
  have hex_pic :=
    existsUnique_discreteCem_backwardEuler_picard_of_asymmetric benchmarkFineGrid W_skew hle_q1
      (by decide : 1 ≤ 2) hκ_gb hκ_gb_lip hQ_gb hQ_gb_lip 0 expSourceSinkL2
  let C_lip := hex_pic.choose
  have hC_lip := hex_pic.choose_spec.1
  let τ_max := hex_pic.choose_spec.2.choose
  have hτ_max := hex_pic.choose_spec.2.choose_spec.1
  let τ : ℝ := τ_max / 2
  have hτ : 0 < τ := half_pos hτ_max
  have hp_pack := hex_pic.choose_spec.2.choose_spec.2 (τ := τ) hτ (half_lt_self hτ_max)
  have hτ_asym := hp_pack.choose
  have hlam := hp_pack.choose_spec.2.1
  let p_sol := hp_pack.choose_spec.2.2.1.choose
  have hp_sol := hp_pack.choose_spec.2.2.1.choose_spec.1
  have hp_conv := hp_pack.choose_spec.2.2.2
  have hcb : (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) * 100 = 200 := by norm_num
  have hlam' : picardContractionRate C_lip 200 τ < 1 :=
    lt_of_eq_of_lt (congrArg (fun x ↦ picardContractionRate C_lip x τ) hcb.symm) hlam
  have hpsol_ne : p_sol ≠ 0 :=
    backwardEuler_zero_ne_zero_of_inner_pos W_skew hκ_gb hQ_gb hp_sol
      (Submodule.subset_span rfl) inner_pos_expSourceSink_skewHat
  have hcomps_ne : ∀ i : Fin 2, p_sol.1 i ≠ 0 :=
    skewHat_comps_ne_zero W_skew rfl hpsol_ne
  let hcoerc := isCoercive_picardStepForm_of_asymmetric hκ_gb hQ_gb (by decide : 1 ≤ 2)
    unitSquareDomain hτ_asym
  let seq := picardIterates W_skew hκ_gb hQ_gb τ hcoerc 0 expSourceSinkL2 0
  have hconv0 := hp_conv p_sol hp_sol 0
  have htend_l2 : Filter.Tendsto (fun n ↦ multiContinuumValueL 2 unitSquareDomain (seq n).1)
      Filter.atTop (nhds (multiContinuumValueL 2 unitSquareDomain p_sol.1)) :=
    (((multiContinuumValueL 2 unitSquareDomain).comp W_skew.subtypeL).continuous.tendsto
      p_sol).comp hconv0.2
  have hlim_nz : ∀ i : Fin 2, multiContinuumValueL 2 unitSquareDomain p_sol.1 i ≠ 0 := fun i h0 ↦
    hcomps_ne i (w1p0_valueL_injective unitSquareDomain
      ((multiContinuumValueL_apply_eq_valueL p_sol.1 i).symm.trans (h0.trans (map_zero _).symm)))
  have hhalt := exists_halting_step_of_tendsto htend_l2 hlim_nz temporalStepSize_benchmark.2
  let n₀ := hhalt.choose
  have hn₀ := hhalt.choose_spec
  have hτ1 : temporalStepSize τ 1 = τ := by rw [temporalStepSize_def, Nat.cast_one, div_one]
  let iter : ℕ → ℕ → W_skew := fun _ n ↦ seq n
  let p_ms : ℕ → W_skew := fun s ↦ if s = 0 then 0 else seq (n₀ + 1)
  have hpms0 : p_ms 0 = 0 := ite_eq_left rfl
  have hpms1 : p_ms 1 = seq (n₀ + 1) := ite_eq_right (by decide : (1 : ℕ) ≠ 0)
  have hpms1_ne : p_ms 1 ≠ 0 := fun h ↦ halting_next_ne_zero (by decide) hn₀ (hpms1.symm.trans h)
  refine ⟨κ_sp, hκ₁, hκ₂, hQ_gb_asymm, W_skew, hle_q1, expSourceSinkL2_ae_and_ne_zero.2,
    τ, C_lip, hτ, hC_lip, hlam', p_sol, iter, p_ms, hpsol_ne, hpms1_ne, hp_sol, fun n ↦ ?_,
    hconv0.2, ?_⟩
  · have hgn := hconv0.1 n
    exact (hgn).trans_eq (congrArg (fun x ↦ (picardContractionRate C_lip x τ) ^ n *
      ‖multiContinuumValueL 2 unitSquareDomain ((0 - p_sol : W_skew) :
        MultiContinuumSpace 2 unitSquareDomain)‖) hcb)
  · refine (isCemOnlineTrajectory_iff).mpr ⟨hτ, Nat.one_pos, temporalStepSize_benchmark.2,
      ?_, fun s hs ↦ ?_⟩
    · rw [hpms0]; exact isInitialCemProjection_zero W_skew hκ_gb hQ_gb
    · have hs0 : s = 0 := Nat.lt_one_iff.mp hs
      subst hs0
      have hpms0_val : (p_ms 0 : MultiContinuumSpace 2 unitSquareDomain) = 0 :=
        (congrArg Subtype.val hpms0).trans Submodule.coe_zero
      refine ⟨picardIterates_zero _ _ _ _ _ _ _ _, fun n ↦ ?_, n₀, hn₀, hpms1⟩
      rw [hτ1, hpms0_val]
      exact isCemPicardStep_picardIterates W_skew hκ_gb hQ_gb τ hτ hcoerc 0 expSourceSinkL2 0 n

/-- Unified end-to-end Section 5 non-vacuity synthesis combining fine/coarse discretization
parameters (`benchmarkFineGrid`, `multiscaleBasisCount_benchmarkTables`,
`oversamplingLayerFormula_properties`), single-continuum exponential Richards solvability
(`exists_benchmark_singleContinuum_expRichards`), $64$-dimensional $4 \times 4$
`multiscaleSubmodule` Gardner--Basha trajectory existence
(`exists_benchmark_multiscale_gardnerBasha_trajectory`), and asymmetric dual-continuum online CEM
Picard convergence (`exists_benchmark_dualContinuum_onlineTrajectory`). -/
theorem exists_benchmark_cemOnline_pipeline :
    (benchmarkFineGrid.gridMeshSize = 1 / 128 ∧
      Fintype.card benchmarkFineGrid.CellIndex = 16384 ∧
      Fintype.card benchmarkFineGrid.InteriorVertexIndex = 16129) ∧
    (multiscaleBasisCount (benchmarkCoarseGrid 4 (by norm_num)) 4 = 64 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 32 (by norm_num)) 6 = 6144 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 32 (by norm_num)) 6 <
        Fintype.card benchmarkFineGrid.InteriorVertexIndex) ∧
    (∀ k : ℕ, oversamplingLayerFormula ((1 / 2 : ℝ) ^ k) = 5 * (k : ℝ) / 3) ∧
    (∃ κ₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsChannelPermeability κ₁ 10 1000 ∧
      sinusoidalForcingL2 ≠ 0 ∧
      0 < ⟪sinusoidalForcingL2 0, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ ∧
      ∀ {M : ℝ}, 0 ≤ M →
        let Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ _ _ _ _ ↦ 1
        IsConductivityFamily (truncatedExpConductivity κ₁ M)
          (10 * Real.exp (-M)) (1000 * Real.exp M) ∧
        (∃ (f_st : MultiContinuumL2 1 unitSquareDomain)
            (p_st : multiContinuumQ1Submodule 1 benchmarkFineGrid),
          f_st ≠ 0 ∧
          ((f_st 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
            volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ 1) ∧
          p_st ≠ 0 ∧
          IsSubspaceSteadySolution (multiContinuumQ1Submodule 1 benchmarkFineGrid)
            (truncatedExpConductivity κ₁ M) Q₁ f_st p_st) ∧
        ∀ {τ : ℝ}, 0 < τ → ∀ p_prev : MultiContinuumSpace 1 unitSquareDomain,
          ∃ p_sol : multiContinuumQ1Submodule 1 benchmarkFineGrid,
            IsSubspaceBackwardEulerStep (multiContinuumQ1Submodule 1 benchmarkFineGrid)
              (truncatedExpConductivity κ₁ M) Q₁ τ p_prev sinusoidalForcingL2 p_sol ∧
            (p_prev = 0 → p_sol ≠ 0)) ∧
    (let G4 := benchmarkCoarseGrid 4 (by norm_num)
      ∃ (κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
        IsChannelPermeability (κ_sp 0) 10 10000 ∧
        IsChannelPermeability (κ_sp 1) 1 10 ∧
        let κ_gb := truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8)
        let Q_gb := truncatedRationalExchange 100 (1 / 8)
        ¬ IsSymmetricExchange Q_gb ∧
        ∃ (hκ_gb : IsConductivityFamily κ_gb (1 * Real.exp (-(1 / 10) * (1 / 8))) 10000)
          (Q₀ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
          (hQ₀ : IsExchangeFamily Q₀ 100 100) (hQ₀_symm : IsSymmetricExchange Q₀)
          (samples : Fin 1 → MultiContinuumSpace 2 unitSquareDomain)
          (φ : ∀ j : G4.CellIndex, Fin 4 → LocalContinuumSpace 2 (G4.cellBox j))
          (hortho : ∀ j k l,
            sampleLocalMassH1Form hκ_gb G4 j samples steadySampleWeight (φ j k) (φ j l) =
              if k = l then 1 else 0),
          let W_ms := multiscaleSubmodule (by decide) Nat.one_pos hκ_gb hQ₀ hQ₀_symm G4 samples
            steadySampleWeight_pos hortho 3
          Module.finrank ℝ W_ms = 64 ∧
          64 = multiscaleBasisCount G4 4 ∧
          ∃ p_ms : ℕ → W_ms,
            IsCemBackwardEulerTrajectory W_ms κ_gb Q_gb 2 20 0 (fun _ ↦ expSourceSinkL2) p_ms) ∧
    (∃ (κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsChannelPermeability (κ_sp 0) 10 10000 ∧
      IsChannelPermeability (κ_sp 1) 1 10 ∧
      let κ_gb := truncatedGardnerBashaConductivity κ_sp (1 / 10) (1 / 8)
      let Q_gb := truncatedRationalExchange 100 (1 / 8)
      ¬ IsSymmetricExchange Q_gb ∧
      ∃ (W_skew : Submodule ℝ (MultiContinuumSpace 2 unitSquareDomain)),
        W_skew ≤ multiContinuumQ1Submodule 2 benchmarkFineGrid ∧
        expSourceSinkL2 ≠ 0 ∧
        ∃ (τ C_lip : ℝ), 0 < τ ∧ 0 ≤ C_lip ∧
          picardContractionRate C_lip 200 τ < 1 ∧
          ∃ (p_sol : W_skew) (iter : ℕ → ℕ → W_skew) (p_ms : ℕ → W_skew),
            p_sol ≠ 0 ∧ p_ms 1 ≠ 0 ∧
            IsSubspaceBackwardEulerStep W_skew κ_gb Q_gb τ 0 expSourceSinkL2 p_sol ∧
            (∀ n : ℕ, ‖multiContinuumValueL 2 unitSquareDomain ((iter 0 n - p_sol : W_skew) :
                MultiContinuumSpace 2 unitSquareDomain)‖ ≤
              (picardContractionRate C_lip 200 τ) ^ n *
                ‖multiContinuumValueL 2 unitSquareDomain ((0 - p_sol : W_skew) :
                  MultiContinuumSpace 2 unitSquareDomain)‖) ∧
            Filter.Tendsto (iter 0) Filter.atTop (nhds p_sol) ∧
            IsCemOnlineTrajectory W_skew κ_gb Q_gb τ 1 benchmarkPicardTolerance 0
              (fun _ ↦ expSourceSinkL2) (fun _ ↦ 0) iter p_ms) :=
  ⟨⟨card_and_meshSize_benchmarkFineGrid.1, card_and_meshSize_benchmarkFineGrid.2.2.1,
      card_and_meshSize_benchmarkFineGrid.2.2.2.2⟩,
    ⟨multiscaleBasisCount_benchmarkTables.1.1, multiscaleBasisCount_benchmarkTables.2.2.1.2.2.2,
      multiscaleBasisCount_benchmarkTables.2.2.2⟩,
    oversamplingLayerFormula_properties.2.2,
    exists_benchmark_singleContinuum_expRichards,
    exists_benchmark_multiscale_gardnerBasha_trajectory,
    exists_benchmark_dualContinuum_onlineTrajectory⟩

end BenchmarkSynthesis

end Papers.arxiv_2205_11294
