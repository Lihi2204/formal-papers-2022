module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_13947.Defs
public import Papers.arxiv_2204_13947.ExponentialSeries
public import Papers.arxiv_2204_13947.PoissonPointProcess

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Extremal Eigenvalue Behavior for Exponential-Tail Potentials

Proof of Theorem 4(1)–(2) and Lemma 5 of Kawaai, Maruyama, and Nakano (`arXiv:2204.13947`,
Sections 1 and 5) for the exponential tail family $f_\delta(x) = \exp(x^\delta)$.

## Main declarations

* Theorem 4(1): `assumption1_fExp`, `theorem4_part1_assumption2`, `theorem4_part1`,
  `theorem4_part1_hamiltonianPointProcess_tendsto_poisson`, and `exists_iid_fExp`.
* Lemma 5: `prob_eigenvalues₀_potentialMatrixInf_le`,
  `prob_iInter_eigenvalues₀_potentialMatrixInf_le`,
  `eigenvalues₀_potentialMatrixInf_le_subset_hamiltonianMatrixInf_le`, and
  `lemma5_shift_reduction`.
* Theorem 4(2) and consequences: `theorem4_part2`,
  `tendsto_prob_forall_eigenvalues₀_hamiltonianMatrixInf_le_one`, and
  `prob_forall_eigenvalues₀_hamiltonianMatrixInf_le_lt_one`.

## Source correspondence

* Section 1 (`main.tex` lines 743–857): exponential tail family $f_\delta(x) = \exp(x^\delta)$,
  $\ell^\infty$-bracket potential, Theorem 4(1)–(2), and asymptotic boundedness / non-a.s.
  uniform boundedness consequences (lines 846–857).
* Section 5 (`main.tex` lines 3159–3756): reduction from $E_1^{H, \infty}(L)$ to
  $E_1^{V, \infty}(L)$ (Lemma 5) and asymptotic lower and upper bounds for Theorem 4(2).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Theorem 4(1): `Assumption1` and `Assumption2` at `α = 0` -/

private lemma card_box_pos (d L : ℕ) : 0 < ((box d L).card : ℝ) := by
  rw [card_box]
  exact Nat.cast_pos.mpr (Nat.pow_pos (by omega))

private lemma tendsto_card_box_atTop {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun L ↦ ((box d L).card : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun L ↦ ?_) tendsto_natCast_atTop_atTop
  have hle : L ≤ (box d L).card := by
    rw [card_box]
    calc
      L ≤ (2 * L + 1) ^ 1 := by simp only [pow_one]; omega
      _ ≤ (2 * L + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
  exact_mod_cast hle

/-- For `d ≥ 1` and `0 < δ < 1`, `(fExp δ, L ↦ |box d L|)` satisfies `Assumption1`. -/
theorem assumption1_fExp {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Assumption1 d (fExp δ) (fun L ↦ ((box d L).card : ℝ)) := by
  rw [assumption1_def]
  refine ⟨fun x _ ↦ fExp_pos δ x, ?_, tendsto_fExp_atTop hδ0, contDiffOn_fExp δ,
    tendsto_card_box_atTop hd, isLittleO_deriv_fExp hδ0 hδ1,
    shift_bound_fExp hδ0 hδ1 (by positivity)⟩
  exact ⟨1, zero_lt_one, (strictMonoOn_fExp hδ0).mono fun x hx ↦ zero_le_one.trans hx⟩

private lemma fExp_le_iff_rpow_log_le {δ t u : ℝ} (hδ0 : 0 < δ) (hu : 1 < u) :
    (0 < t ∧ u ≤ fExp δ t) ↔ (Real.log u) ^ (1 / δ) ≤ t := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  have hinv_pos : 0 < 1 / δ := one_div_pos.mpr hδ0
  set y : ℝ := (Real.log u) ^ (1 / δ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hlog_pos (1 / δ)
  have hy_pow : y ^ δ = Real.log u := by
    dsimp only [y]
    rw [← Real.rpow_mul hlog_pos.le, one_div_mul_cancel hδ0.ne', Real.rpow_one]
  constructor
  · rintro ⟨ht0, hle⟩
    rw [fExp_def, ← Real.log_le_iff_le_exp hu0] at hle
    calc
      y = (Real.log u) ^ (1 / δ) := rfl
      _ ≤ (t ^ δ) ^ (1 / δ) := Real.rpow_le_rpow hlog_pos.le hle hinv_pos.le
      _ = t := by rw [← Real.rpow_mul ht0.le, mul_one_div_cancel hδ0.ne', Real.rpow_one]
  · intro hyt
    have ht0 : 0 < t := hy_pos.trans_le hyt
    refine ⟨ht0, ?_⟩
    rw [fExp_def, ← Real.log_le_iff_le_exp hu0, ← hy_pow]
    exact Real.rpow_le_rpow hy_pos.le hyt hδ0.le

/-- For `d ≥ 1`, `δ > 0`, and identically distributed `{X n}` with tail inverse `fExp δ`,
`(fExp δ, L ↦ |box d L|)` satisfies `Assumption2` at `α = 0`. -/
theorem theorem4_part1_assumption2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) :
    Assumption2 P 0 X (fExp δ) (fun L ↦ ((box d L).card : ℝ)) := by
  rw [assumption2_def]
  intro x hx
  let Γ : ℕ → ℝ := fun L ↦ ((box d L).card : ℝ)
  have hΓ_top : Filter.Tendsto (fun L ↦ x * Γ L) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hx (tendsto_card_box_atTop hd)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_atTop.mp hΓ_top) 2] with L hL2
  have hu : 1 < x * Γ L := by linarith
  have hΓ_pos : 0 < Γ L := card_box_pos d L
  set y : ℝ := (Real.log (x * Γ L)) ^ (1 / δ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (Real.log_pos hu) (1 / δ)
  have hfy : fExp δ y = x * Γ L := by
    rw [fExp_def]
    have hy_pow : y ^ δ = Real.log (x * Γ L) := by
      dsimp only [y]
      rw [← Real.rpow_mul (Real.log_nonneg hu.le), one_div_mul_cancel hδ0.ne', Real.rpow_one]
    rw [hy_pow, Real.exp_log (zero_lt_one.trans hu)]
  have hsite (n : Fin d → ℤ) : siteExceedProb P 0 X (fExp δ) Γ L n x = 1 / (x * Γ L) := by
    rw [siteExceedProb_def]
    have hset : {ω | 0 < potentialVal 0 (fun m ↦ X m ω) n ∧
        x ≤ fExp δ (potentialVal 0 (fun m ↦ X m ω) n) / Γ L} = X n ⁻¹' Set.Ici y := by
      ext ω
      simp only [potentialVal_def, Real.rpow_zero, div_one, le_div_iff₀ hΓ_pos, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.mem_Ici]
      exact fExp_le_iff_rpow_log_le hδ0 hu
    rw [hset, Measure.real, ← Measure.map_apply_of_aemeasurable (hIdent n).aemeasurable_fst
      measurableSet_Ici, (hIdent n).map_eq, ← Measure.real, (hasTailInv_def _ _).mp hTail y hy_pos,
      hfy]
  have hsum : ∑ n ∈ box d L, siteExceedProb P 0 X (fExp δ) Γ L n x =
      ∑ _n ∈ box d L, 1 / (x * Γ L) :=
    Finset.sum_congr rfl fun n _ ↦ hsite n
  symm
  change ∑ n ∈ box d L, siteExceedProb P 0 X (fExp δ) Γ L n x = 1 / x
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  change Γ L * (1 / (x * Γ L)) = 1 / x
  field_simp [hΓ_pos.ne', hx.ne']

/-- **Theorem 4(1)**: for `d ≥ 1`, `0 < δ < 1`, `α = 0`, and i.i.d. variables with tail inverse
`fExp δ`, `(fExp δ, L ↦ |box d L|)` satisfies both `Assumption1` and `Assumption2`. -/
theorem theorem4_part1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) :
    Assumption1 d (fExp δ) (fun L ↦ ((box d L).card : ℝ)) ∧
      Assumption2 P 0 X (fExp δ) (fun L ↦ ((box d L).card : ℝ)) :=
  ⟨assumption1_fExp hd hδ0 hδ1, theorem4_part1_assumption2 hd hδ0 hIdent hTail⟩

/-- **Theorem 4(1) + Theorem 2**: for `d ≥ 1`, `0 < δ < 1`, `α = 0`, and i.i.d. variables with tail
inverse `fExp δ`, the rescaled Hamiltonian extremal eigenvalue point process converges in
distribution to `poissonPointProcessNu`. -/
theorem theorem4_part1_hamiltonianPointProcess_tendsto_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) :
    Filter.Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω ↦ hamiltonianPointProcess d L 0 (fExp δ) (fun M ↦ ((box d M).card : ℝ))
          (fun m ↦ X m ω)) :
          ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      Filter.atTop (𝓝 poissonPointProcessNu) := by
  obtain ⟨hA1, hA2⟩ := theorem4_part1 hd hδ0 hδ1 hIdent hTail
  exact theorem2_hamiltonianPointProcess_tendsto_poisson le_rfl hX hIndep hIdent hTail hA1 hA2

/-- Existence of an i.i.d. real-valued random field `{X n}` on `ℤ^d` whose marginal law satisfies
`HasTailInv (P.map (X 0)) (fExp δ)` for any `δ > 0`. -/
theorem exists_iid_fExp (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin d → ℤ) → Ω → ℝ),
      (∀ n, Measurable (X n)) ∧ ProbabilityTheory.iIndepFun X P ∧
      (∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) ∧
      HasTailInv (P.map (X 0)) (fExp δ) := by
  refine exists_iid_of_tailInv d (fun x _ ↦ fExp_pos δ x) (strictMonoOn_fExp hδ).monotoneOn ?_
    (fExp_zero_right hδ.ne') (tendsto_fExp_atTop hδ)
  exact (Real.continuous_exp.comp (Real.continuous_rpow_const hδ.le)).continuousOn

/-! ### 2. Lemma 5: Potential product identity and Weyl shift reduction -/

private lemma measureReal_Iic_of_tailInv {μ : Measure ℝ} (hμ : μ Set.univ = 1)
    {δ z : ℝ} (hTail : HasTailInv μ (fExp δ)) (hz : 0 < z) :
    μ.real (Set.Iic z) = 1 - 1 / fExp δ z := by
  have hμ_finite : IsFiniteMeasure μ := ⟨hμ.symm ▸ ENNReal.one_lt_top⟩
  let S : ℕ → Set ℝ := fun k ↦ Set.Ici (z + 1 / ((k : ℝ) + 1))
  have hmono : Monotone S := by
    intro a b hab t ht
    have hstep : z + 1 / ((b : ℝ) + 1) ≤ z + 1 / ((a : ℝ) + 1) := by
      gcongr
    exact hstep.trans ht
  have hunion : (⋃ k : ℕ, S k) = Set.Ioi z := by
    ext t
    simp only [S, Set.mem_iUnion, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro ⟨k, hk⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      exact ⟨k, by linarith⟩
  have hmeas_tendsto : Filter.Tendsto (fun k ↦ μ (S k)) Filter.atTop (𝓝 (μ (Set.Ioi z))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have hreal_tendsto :
      Filter.Tendsto (fun k ↦ μ.real (S k)) Filter.atTop (𝓝 (μ.real (Set.Ioi z))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ (Set.Ioi z))).tendsto.comp hmeas_tendsto
  have hval (k : ℕ) : μ.real (S k) = 1 / fExp δ (z + 1 / ((k : ℝ) + 1)) := by
    have hk_pos : 0 < z + 1 / ((k : ℝ) + 1) := by positivity
    exact (hasTailInv_def _ _).mp hTail _ hk_pos
  have hlim_step : Filter.Tendsto (fun k : ℕ ↦ z + 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 z) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hcont : Continuous (fun t : ℝ ↦ 1 / fExp δ t) := by
    refine continuous_const.div ?_ (fun t ↦ (fExp_pos δ t).ne')
    rw [show fExp δ = fun t ↦ Real.exp (t ^ δ) from funext (fExp_def δ)]
    exact Real.continuous_exp.comp (Real.continuous_rpow_const (by
      by_cases hδ0 : 0 ≤ δ
      · exact hδ0
      · exfalso
        have h1 := (hasTailInv_def _ _).mp hTail z hz
        have h2 := (hasTailInv_def _ _).mp hTail (z + 1) (by linarith)
        have hmono_ray : μ.real (Set.Ici (z + 1)) ≤ μ.real (Set.Ici z) :=
          measureReal_mono (Set.Ici_subset_Ici.mpr (by linarith))
        rw [h1, h2] at hmono_ray
        have hlt : z < z + 1 := by linarith
        have hrpow_lt : (z + 1) ^ δ < z ^ δ := Real.rpow_lt_rpow_of_neg hz hlt (not_le.mp hδ0)
        have hf_lt : fExp δ (z + 1) < fExp δ z := by
          rw [fExp_def, fExp_def]
          exact Real.exp_lt_exp.mpr hrpow_lt
        have hinv_gt : 1 / fExp δ z < 1 / fExp δ (z + 1) :=
          one_div_lt_one_div_of_lt (fExp_pos δ _) hf_lt
        linarith))
  have hioi : μ.real (Set.Ioi z) = 1 / fExp δ z :=
    tendsto_nhds_unique (hreal_tendsto.congr hval) (hcont.continuousAt.tendsto.comp hlim_step)
  have hcompl : (Set.Iic z) = (Set.Ioi z)ᶜ := Set.compl_Ioi.symm
  rw [hcompl, measureReal_compl measurableSet_Ioi, Measure.real, hμ, ENNReal.toReal_one, hioi]

/-- For i.i.d. `{X n}` with tail inverse `fExp δ` and `y > 0`, the probability that the
ground-state potential eigenvalue `E_1^{V,∞}(L)` is at most `y` equals `expProd d α δ L y`. -/
theorem prob_eigenvalues₀_potentialMatrixInf_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (L : ℕ) (α δ : ℝ)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) {y : ℝ} (hy : 0 < y) :
    P.real {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ y} = expProd d α δ L y := by
  let z : (Fin d → ℤ) → ℝ := fun n ↦ (bracketInf n) ^ α * y
  have hz_pos (n : Fin d → ℤ) : 0 < z n :=
    mul_pos (Real.rpow_pos_of_pos (bracketInf_pos n) α) hy
  have hevent : {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ y} = ⋂ n ∈ box d L, X n ⁻¹' Set.Iic (z n) := by
    ext ω
    simp only [Set.mem_ofPred_eq, eigenvalues₀_potentialMatrixInf_zero_le_iff, potentialValInf_def,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    refine forall₂_congr fun n _ ↦ ?_
    exact div_le_iff₀' (Real.rpow_pos_of_pos (bracketInf_pos n) α)
  rw [hevent, Measure.real,
    (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIndep) (box d L)
      (fun _ _ ↦ measurableSet_Iic),
    ENNReal.toReal_prod]
  rw [expProd_def]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hmap_univ : (P.map (X n)) Set.univ = 1 := by
    rw [Measure.map_apply (hX n) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hmap_tail : HasTailInv (P.map (X n)) (fExp δ) := by
    rw [(hIdent n).map_eq]
    exact hTail
  rw [← Measure.map_apply (hX n) measurableSet_Iic, ← Measure.real,
    measureReal_Iic_of_tailInv hmap_univ hmap_tail (hz_pos n), fExp_def, one_div, ← Real.exp_neg]
  congr 2
  dsimp only [z]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos (bracketInf_pos n) α).le hy.le,
    ← Real.rpow_mul (bracketInf_pos n).le]
  ring

/-- For i.i.d. `{X n}` with tail inverse `fExp δ` and `y > 0`, the probability that
`E_1^{V,∞}(L) ≤ y` holds for all `L ≥ 1` equals `expProdLim d α δ y`. -/
theorem prob_iInter_eigenvalues₀_potentialMatrixInf_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (α δ : ℝ)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) {y : ℝ} (hy : 0 < y) :
    P.real (⋂ L ≥ 1, {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ y}) = expProdLim d α δ y := by
  let E : ℕ → Set Ω := fun L ↦
    {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ y}
  have hE_anti : Antitone E := by
    intro L₁ L₂ hL ω hω
    change (isHermitian_potentialMatrixInf d L₂ α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ y at hω
    change (isHermitian_potentialMatrixInf d L₁ α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ y
    rw [eigenvalues₀_potentialMatrixInf_zero_le_iff] at hω ⊢
    exact fun n hn ↦ hω n (box_mono hL hn)
  have hE_meas (L : ℕ) : MeasurableSet (E L) := by
    have h0 : Measurable (fun ω ↦
        (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩) :=
      (measurable_pi_apply (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ↥(box d L)))).comp
        (measurable_eigenvalues₀_potentialMatrixInf α hX)
    exact measurableSet_le h0 measurable_const
  have hinter_eq : (⋂ L ≥ 1, E L) = ⋂ L : ℕ, E L := by
    ext ω
    simp only [Set.mem_iInter]
    exact ⟨fun h L ↦ by
        cases L with
        | zero => exact hE_anti (Nat.zero_le 1) (h 1 le_rfl)
        | succ n => exact h (n + 1) (by omega),
      fun h L _ ↦ h L⟩
  have hmeas_tendsto : Filter.Tendsto (fun L ↦ P (E L)) Filter.atTop (𝓝 (P (⋂ L : ℕ, E L))) :=
    tendsto_measure_iInter_atTop (fun L ↦ (hE_meas L).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top P (E 0)⟩
  have hreal_tendsto :
      Filter.Tendsto (fun L ↦ P.real (E L)) Filter.atTop (𝓝 (P.real (⋂ L : ℕ, E L))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P (⋂ L : ℕ, E L))).tendsto.comp hmeas_tendsto
  have hlim_eq : P.real (⋂ L : ℕ, E L) = expProdLim d α δ y :=
    tendsto_nhds_unique
      (hreal_tendsto.congr fun L ↦
        prob_eigenvalues₀_potentialMatrixInf_le L α δ hX hIndep hIdent hTail hy)
      (tendsto_expProd hy)
  change P.real (⋂ L ≥ 1, E L) = expProdLim d α δ y
  rw [hinter_eq, hlim_eq]

/-- Weyl shift inclusions for ground-state eigenvalue sublevel sets:
`{E_1^{V,∞}(L) ≤ x - 2d} ⊆ {E_1^{H,∞}(L) ≤ x} ⊆ {E_1^{V,∞}(L) ≤ x + 2d}`. -/
theorem eigenvalues₀_potentialMatrixInf_le_subset_hamiltonianMatrixInf_le {Ω : Type*}
    (d L : ℕ) (α x : ℝ) (X : (Fin d → ℤ) → Ω → ℝ) :
    {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x - 2 * (d : ℝ)} ⊆
      {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x} ∧
    {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x} ⊆
      {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x + 2 * (d : ℝ)} := by
  constructor
  · intro ω hω
    have hweyl := abs_eigenvalues₀_hamiltonianInf_sub_potentialInf_le d L α (fun m ↦ X m ω)
      ⟨0, Fintype.card_pos⟩
    have hdiff := (abs_le.mp hweyl).2
    change (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x - 2 * (d : ℝ) at hω
    change (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x
    linarith
  · intro ω hω
    have hweyl := abs_eigenvalues₀_hamiltonianInf_sub_potentialInf_le d L α (fun m ↦ X m ω)
      ⟨0, Fintype.card_pos⟩
    have hdiff := (abs_le.mp hweyl).1
    change (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x at hω
    change (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x + 2 * (d : ℝ)
    linarith

private lemma expProdLim_sub_le_prob_hamiltonianMatrixInf_le_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (α δ : ℝ)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) {x : ℝ} (hx : 2 * (d : ℝ) < x) :
    expProdLim d α δ (x - 2 * (d : ℝ)) ≤
      P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x}) ∧
    P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x}) ≤
      expProdLim d α δ (x + 2 * (d : ℝ)) := by
  have hx_sub : 0 < x - 2 * (d : ℝ) := sub_pos.mpr hx
  have hx_add : 0 < x + 2 * (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hsub1 : (⋂ L ≥ 1, {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x - 2 * (d : ℝ)}) ⊆
    (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x}) :=
    Set.iInter₂_mono fun L _ ↦
      (eigenvalues₀_potentialMatrixInf_le_subset_hamiltonianMatrixInf_le d L α x X).1
  have hsub2 : (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x}) ⊆
    (⋂ L ≥ 1, {ω | (isHermitian_potentialMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ x + 2 * (d : ℝ)}) :=
    Set.iInter₂_mono fun L _ ↦
      (eigenvalues₀_potentialMatrixInf_le_subset_hamiltonianMatrixInf_le d L α x X).2
  refine ⟨?_, ?_⟩
  · rw [← prob_iInter_eigenvalues₀_potentialMatrixInf_le α δ hX hIndep hIdent hTail hx_sub]
    exact measureReal_mono hsub1
  · rw [← prob_iInter_eigenvalues₀_potentialMatrixInf_le α δ hX hIndep hIdent hTail hx_add]
    exact measureReal_mono hsub2

/-- Lemma 5 of Kawaai–Maruyama–Nakano: two-sided asymptotic bounds on `expProdLim d α δ`
transfer via the `±2d` Weyl shift inclusions to two-sided asymptotic bounds on
`P(⋂_{L ≥ 1} {E_1^{H,∞}(L) ≤ x})`. -/
theorem lemma5_shift_reduction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ))
    (hLim : ∃ C₁₀ > 0, ∃ C₂₀ > 0, ∀ᶠ x in Filter.atTop,
      1 - C₁₀ * Real.exp (-x ^ δ) ≤ expProdLim d α δ x ∧
      expProdLim d α δ x ≤
        Real.exp (-C₂₀ * x ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * x ^ δ))) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ x in Filter.atTop,
      1 - C₁ * Real.exp (-x ^ δ) ≤
        P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ ≤ x}) ∧
      P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ ≤ x}) ≤
        Real.exp (-C₂ * x ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * x ^ δ)) := by
  obtain ⟨C₁₀, hC₁₀, C₂₀, hC₂₀, hev⟩ := hLim
  set K : ℝ := 2 * (d : ℝ)
  have hK_pos : 0 < K := by
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  set C₁ : ℝ := C₁₀ * Real.exp (K ^ δ)
  set C₂ : ℝ := C₂₀ * (2 : ℝ) ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * K ^ δ)
  have hev_sub : ∀ᶠ x in Filter.atTop,
      1 - C₁₀ * Real.exp (-(x - K) ^ δ) ≤ expProdLim d α δ (x - K) :=
    ((Filter.tendsto_atTop_add_const_right Filter.atTop (-K) Filter.tendsto_id).eventually hev).mono
      fun x hx ↦ by simpa only [id_eq, sub_eq_add_neg] using hx.1
  have hev_add : ∀ᶠ x in Filter.atTop, expProdLim d α δ (x + K) ≤
      Real.exp (-C₂₀ * (x + K) ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * (x + K) ^ δ)) :=
    ((Filter.tendsto_atTop_add_const_right Filter.atTop K Filter.tendsto_id).eventually hev).mono
      fun x hx ↦ hx.2
  refine ⟨C₁, by positivity, C₂, by positivity, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop K, hev_sub, hev_add] with x hxK hsub hadd
  have hx0 : 0 < x := hK_pos.trans hxK
  have hsand := expProdLim_sub_le_prob_hamiltonianMatrixInf_le_add α δ hX hIndep hIdent hTail hxK
  constructor
  · have hrpow_sub : x ^ δ ≤ (x - K) ^ δ + K ^ δ := by
      have heq : x = (x - K) + K := by ring
      conv_lhs => rw [heq]
      exact Real.rpow_add_le_add_rpow (by linarith) hK_pos.le hδ0.le hδ1
    have hexp_sub : Real.exp (-(x - K) ^ δ) ≤ Real.exp (K ^ δ) * Real.exp (-x ^ δ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul_sub : C₁₀ * Real.exp (-(x - K) ^ δ) ≤ C₁ * Real.exp (-x ^ δ) := by
      calc
        C₁₀ * Real.exp (-(x - K) ^ δ) ≤ C₁₀ * (Real.exp (K ^ δ) * Real.exp (-x ^ δ)) :=
          mul_le_mul_of_nonneg_left hexp_sub hC₁₀.le
        _ = C₁ * Real.exp (-x ^ δ) := by simp [C₁, mul_assoc]
    linarith [hsub, hsand.1]
  · have hadd_le_two : x + K ≤ 2 * x := by linarith
    have hexp_neg_nonpos : -(d : ℝ) / α ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hα.le
    have hrpow_x : (2 * x) ^ (-(d : ℝ) / α) ≤ (x + K) ^ (-(d : ℝ) / α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hadd_le_two hexp_neg_nonpos
    have hmul_rpow : (2 * x) ^ (-(d : ℝ) / α) =
        (2 : ℝ) ^ (-(d : ℝ) / α) * x ^ (-(d : ℝ) / α) :=
      Real.mul_rpow zero_le_two hx0.le
    have hrpow_add : (x + K) ^ δ ≤ x ^ δ + K ^ δ :=
      Real.rpow_add_le_add_rpow hx0.le hK_pos.le hδ0.le hδ1
    have hexp_add : Real.exp (-2 * expDConst α δ * K ^ δ) *
        Real.exp (-2 * expDConst α δ * x ^ δ) ≤
        Real.exp (-2 * expDConst α δ * (x + K) ^ δ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hD_pos : 0 < expDConst α δ := expDConst_pos α δ
      nlinarith
    refine hsand.2.trans (hadd.trans (Real.exp_le_exp.mpr ?_))
    have hinner : C₂ * x ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * x ^ δ) ≤
        C₂₀ * (x + K) ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * (x + K) ^ δ) := by
      calc
        C₂ * x ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * x ^ δ)
          = C₂₀ * ((2 : ℝ) ^ (-(d : ℝ) / α) * x ^ (-(d : ℝ) / α)) *
              (Real.exp (-2 * expDConst α δ * K ^ δ) *
                Real.exp (-2 * expDConst α δ * x ^ δ)) := by
            simp only [C₂]
            ring
        _ = C₂₀ * (2 * x) ^ (-(d : ℝ) / α) *
              (Real.exp (-2 * expDConst α δ * K ^ δ) *
                Real.exp (-2 * expDConst α δ * x ^ δ)) := by
            rw [hmul_rpow]
        _ ≤ C₂₀ * (x + K) ^ (-(d : ℝ) / α) *
              Real.exp (-2 * expDConst α δ * (x + K) ^ δ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_x hC₂₀.le) hexp_add
              (by positivity) (by positivity)
    linarith

/-! ### 3. Theorem 4(2): Asymptotic bounds for `α > 0` and `0 < δ ≤ 1` -/

/-- Theorem 4(2) of Kawaai–Maruyama–Nakano: for `d ≥ 1`, `α > 0`, `0 < δ ≤ 1`, and i.i.d.
`{X n}` with tail inverse `fExp δ`, there exist `C₁, C₂ > 0` such that for all sufficiently
large `x`, `1 - C₁ e^{-x^δ} ≤ P(⋂_{L ≥ 1} {E_1^{H,∞}(L) ≤ x}) ≤
exp(-C₂ x^{-d/α} e^{-2 D_{α,δ} x^δ})`. -/
theorem theorem4_part2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ x in Filter.atTop,
      1 - C₁ * Real.exp (-x ^ δ) ≤
        P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ ≤ x}) ∧
      P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ ≤ x}) ≤
        Real.exp (-C₂ * x ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * x ^ δ)) := by
  obtain ⟨C₁₀, hC₁₀, hlo⟩ := expProdLim_lower_bound hd hα hδ0
  obtain ⟨C₂₀, hC₂₀, hhi⟩ := expProdLim_upper_bound hd hα hδ0
  refine lemma5_shift_reduction hd hα hδ0 hδ1 hX hIndep hIdent hTail ⟨C₁₀, hC₁₀, C₂₀, hC₂₀, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  exact ⟨hlo x hx, hhi x hx⟩

/-- First consequence of Theorem 4(2) (`main.tex` lines 846–851): for `α > 0` and `0 < δ ≤ 1`,
`P(⋂_{L ≥ 1} {E_1^{H,∞}(L) ≤ x}) → 1` as `x → ∞`. -/
theorem tendsto_prob_forall_eigenvalues₀_hamiltonianMatrixInf_le_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) :
    Filter.Tendsto (fun x ↦
      P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x})) Filter.atTop (𝓝 1) := by
  obtain ⟨C₁, _, _, _, hev⟩ := theorem4_part2 hd hα hδ0 hδ1 hX hIndep hIdent hTail
  have hlo : Filter.Tendsto (fun x : ℝ ↦ 1 - C₁ * Real.exp (-x ^ δ)) Filter.atTop (𝓝 1) := by
    have hexp0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x ^ δ)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hδ0))
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hev.mono fun x hx ↦ hx.1) (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Second consequence of Theorem 4(2) (`main.tex` lines 852–856): for `α > 0` and `0 < δ ≤ 1`,
there is no deterministic constant `M` such that `E_1^{H,∞}(L) ≤ M` for all `L ≥ 1` almost surely,
i.e., `P(⋂_{L ≥ 1} {E_1^{H,∞}(L) ≤ M}) < 1` for every `M : ℝ`. -/
theorem prob_forall_eigenvalues₀_hamiltonianMatrixInf_le_lt_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fExp δ)) (M : ℝ) :
    P.real (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ M}) < 1 := by
  obtain ⟨_, _, C₂, hC₂, hev⟩ := theorem4_part2 hd hα hδ0 hδ1 hX hIndep hIdent hTail
  obtain ⟨x, ⟨hxM, hx1⟩, hhi⟩ :=
    (((Filter.eventually_ge_atTop M).and (Filter.eventually_ge_atTop 1)).and hev).exists
  have hsub : (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ M}) ⊆
      (⋂ L ≥ 1, {ω | (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ x}) :=
    Set.iInter₂_mono fun _ _ _ hω ↦ hω.trans hxM
  have hmono : P.real (⋂ L ≥ 1, {ω |
        (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ ≤ M}) ≤
      P.real (⋂ L ≥ 1, {ω |
        (isHermitian_hamiltonianMatrixInf d L α (fun m ↦ X m ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ ≤ x}) :=
    measureReal_mono hsub
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have harg_pos : 0 < C₂ * x ^ (-(d : ℝ) / α) * Real.exp (-2 * expDConst α δ * x ^ δ) :=
    mul_pos (mul_pos hC₂ (Real.rpow_pos_of_pos hx0 _)) (Real.exp_pos _)
  have hexp_lt : Real.exp (-C₂ * x ^ (-(d : ℝ) / α) *
      Real.exp (-2 * expDConst α δ * x ^ δ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  exact (hmono.trans hhi.2).trans_lt hexp_lt

end Papers.arxiv_2204_13947
