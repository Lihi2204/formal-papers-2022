module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.LocalizationOpInterp

/-!
# The Landau–Pollak–Slepian Operator on $\mathbb{Z}^n$

This module formalizes Section 5 of `arXiv:2202.10791v2` (`main.tex:628-762`): $\ell^1$ balls
`ballZn` and `ballTn`, frequency and time projections `freqProj` (`eq19`) and `timeProj` (`eq20`),
Proposition 5.1 (`prop5_1_projections`), the operators `lpsOp` ($P_\Omega Q_T P_\Omega$) and
`dualLpsOp` ($Q_{2T} P_\Omega Q_{2T}$), `locOp_lps_shifted_average_formula`,
`locOp_lps_eq_of_T_lt_half`, and the disproof `thm5_2_counterexample`
(`thm5_2_counterexample_nonvacuous`) of Theorem 5.2 (`main.tex:695-718`, proof
`main.tex:720-762`, specifically `main.tex:742-747`) for every dimension $n \ge 1$ (see
`README.md` `## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2202_10791.ballZn`, `Papers.arxiv_2202_10791.ballTn`: $\ell^1$ balls.
* `Papers.arxiv_2202_10791.freqProj`, `Papers.arxiv_2202_10791.timeProj`: projections
  $P_\Omega$ and $Q_T$ (`eq19`, `eq20`).
* `Papers.arxiv_2202_10791.prop5_1_projections`: Proposition 5.1.
* `Papers.arxiv_2202_10791.lpsOp`, `Papers.arxiv_2202_10791.dualLpsOp`,
  `Papers.arxiv_2202_10791.lpsWindow`, `Papers.arxiv_2202_10791.lpsSymbol`: LPS operators,
  window, and symbol.
* `Papers.arxiv_2202_10791.locOp_lps_shifted_average_formula`,
  `Papers.arxiv_2202_10791.locOp_lps_eq_of_T_lt_half`: shifted-average identity and $T < 1/2$.
* `Papers.arxiv_2202_10791.thm5_2_counterexample`,
  `Papers.arxiv_2202_10791.thm5_2_counterexample_nonvacuous`: disproof of Theorem 5.2.

## Source correspondence

* `main.tex` (`arXiv:2202.10791v2`):
  * Section 5 definitions (`main.tex:628-646`, labels `sec5`, `eq19`, `eq20`), Proposition 5.1
    (`main.tex:647-691`), and Theorem 5.2 (`main.tex:695-718`; proof `main.tex:720-762`,
    specifically `main.tex:742-747`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. $\ell^1$ Balls on $\mathbb{Z}^n$ and $\mathbb{T}^n$ -/

/-- The discrete $\ell^1$ ball $B_T = \{k \in \mathbb{Z}^n : |k| \le T\}$. -/
def ballZn (n : ℕ) (T : ℝ) : Set (Lat n) := {k : Lat n | l1NormReal k ≤ T}

theorem ballZn_def (n : ℕ) (T : ℝ) : ballZn n T = {k : Lat n | l1NormReal k ≤ T} := by rw [ballZn]

theorem mem_ballZn_iff {n : ℕ} {T : ℝ} {k : Lat n} :
    k ∈ ballZn n T ↔ (∑ i : Fin n, |(k i : ℝ)|) ≤ T := by
  rw [ballZn_def, Set.mem_ofPred_eq, l1NormReal_def]

theorem finite_ballZn (n : ℕ) (T : ℝ) : (ballZn n T).Finite := finite_l1NormReal_le n T

/-- Finite set representation of the discrete $\ell^1$ ball $B_T \subseteq \mathbb{Z}^n$. -/
def finset_ballZn (n : ℕ) (T : ℝ) : Finset (Lat n) := (finite_ballZn n T).toFinset

@[simp]
theorem mem_finset_ballZn {n : ℕ} {T : ℝ} {k : Lat n} :
    k ∈ finset_ballZn n T ↔ k ∈ ballZn n T :=
  (finite_ballZn n T).mem_toFinset

theorem zero_mem_ballZn {n : ℕ} {T : ℝ} (hT : 0 ≤ T) : (0 : Lat n) ∈ ballZn n T := by
  rw [ballZn_def, Set.mem_ofPred_eq, l1NormReal_zero]; exact hT

theorem ballZn_eq_singleton_zero_of_lt_one {n : ℕ} {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) :
    ballZn n T = {0} := by
  ext k; rw [ballZn_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hk
    rw [l1NormReal_eq_natCast] at hk
    have hnat : l1Norm k = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hk.trans_lt hT1)
    rw [l1Norm_def, Finset.sum_eq_zero_iff] at hnat
    ext i; exact Int.natAbs_eq_zero.mp (hnat i (Finset.mem_univ i))
  · rintro rfl; rw [l1NormReal_zero]; exact hT0

private lemma l1Norm_pi_single_int {n : ℕ} (i : Fin n) (c : ℤ) :
    l1Norm (Pi.single i c) = c.natAbs := by
  rw [l1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem finset_ballZn_one_card (n : ℕ) : (finset_ballZn n 1).card = 2 * n + 1 := by
  let φ : Option (Fin n × Bool) → Lat n
    | none => 0
    | some (i, true) => Pi.single i (1 : ℤ)
    | some (i, false) => Pi.single i (-1 : ℤ)
  have hφ_inj : Function.Injective φ := by
    rintro (_ | ⟨i, b₁⟩) (_ | ⟨j, b₂⟩) h
    · rfl
    · have hj := congrFun h j; cases b₂ <;> simp [φ] at hj
    · have hi := congrFun h i; cases b₁ <;> simp [φ] at hi
    · by_cases hij : i = j
      · subst hij; have hi := congrFun h i; cases b₁ <;> cases b₂ <;> simp [φ] at hi <;> rfl
      · have hi := congrFun h i; cases b₁ <;> cases b₂ <;> simp [φ, hij] at hi
  have heq : finset_ballZn n 1 = Finset.univ.image φ := by
    ext k
    simp only [mem_finset_ballZn, ballZn_def, Set.mem_ofPred_eq, l1NormReal_eq_natCast,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk) with h0 | h1
      · refine ⟨none, ?_⟩
        rw [l1Norm_def, Finset.sum_eq_zero_iff] at h0
        ext i; exact (Int.natAbs_eq_zero.mp (h0 i (Finset.mem_univ i))).symm
      · rw [l1Norm_def] at h1
        obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
          (∑ i : Fin n, (k i).natAbs) ≠ 0)
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (k j).natAbs)
          (Finset.mem_univ i)
        rw [h1] at hsplit
        have hi_ge : 1 ≤ (k i).natAbs := Nat.pos_of_ne_zero hi_ne
        have hi1 : (k i).natAbs = 1 := by omega
        have hrest0 : ∑ j ∈ Finset.univ.erase i, (k j).natAbs = 0 := by omega
        rw [Finset.sum_eq_zero_iff] at hrest0
        have hother : ∀ j, j ≠ i → k j = 0 := fun j hj ↦
          Int.natAbs_eq_zero.mp (hrest0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
        rcases Int.natAbs_eq_iff.mp hi1 with hik | hik
        · exact ⟨some (i, true), by ext j; by_cases hji : j = i <;> simp [φ, hji, hik, hother]⟩
        · exact ⟨some (i, false), by ext j; by_cases hji : j = i <;> simp [φ, hji, hik, hother]⟩
    · rintro ⟨_ | ⟨i, _ | _⟩, rfl⟩
      · norm_num [φ, l1Norm_zero]
      · simp [φ, l1Norm_pi_single_int]
      · simp [φ, l1Norm_pi_single_int]
  rw [heq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The torus $\ell^1$ ball $B_\Omega = \{w \in \mathbb{T}^n : |w| \le \Omega\}$. -/
def ballTn (n : ℕ) (Ω : ℝ) : Set (Torus n) := {w : Torus n | torusL1Norm w ≤ Ω}

theorem ballTn_def (n : ℕ) (Ω : ℝ) : ballTn n Ω = {w : Torus n | torusL1Norm w ≤ Ω} := by
  rw [ballTn]

theorem mem_ballTn_iff {n : ℕ} {Ω : ℝ} {w : Torus n} :
    w ∈ ballTn n Ω ↔ (∑ i : Fin n, ‖w i‖) ≤ Ω := by
  rw [ballTn_def, Set.mem_ofPred_eq, torusL1Norm_def]

theorem measurableSet_ballTn (n : ℕ) (Ω : ℝ) : MeasurableSet (ballTn n Ω) := by
  rw [ballTn_def]; exact measurableSet_le (measurable_torusL1Norm n) measurable_const

theorem zero_mem_ballTn {n : ℕ} {Ω : ℝ} (hΩ : 0 ≤ Ω) : (0 : Torus n) ∈ ballTn n Ω := by
  rw [ballTn_def, Set.mem_ofPred_eq, torusL1Norm_zero]; exact hΩ

theorem pos_volume_ballTn {n : ℕ} {Ω : ℝ} (hΩ : 0 < Ω) :
    0 < (volume : Measure (Torus n)) (ballTn n Ω) := by
  let U : Set (Torus n) := {w : Torus n | torusL1Norm w < Ω}
  have hU_open : IsOpen U := isOpen_lt (continuous_torusL1Norm n) continuous_const
  have h0 : (0 : Torus n) ∈ U := by simpa [U, torusL1Norm_zero] using hΩ
  have hsub : U ⊆ ballTn n Ω := fun w hw ↦ by
    rw [ballTn_def, Set.mem_ofPred_eq]; exact le_of_lt hw
  exact (hU_open.measure_pos volume ⟨0, h0⟩).trans_le (measure_mono hsub)

theorem pos_volume_toReal_ballTn {n : ℕ} {Ω : ℝ} (hΩ : 0 < Ω) :
    0 < ((volume : Measure (Torus n)) (ballTn n Ω)).toReal :=
  ENNReal.toReal_pos (pos_volume_ballTn hΩ).ne' (measure_lt_top volume _).ne

/-! ### 2. Frequency and Time Cutoff Projections (`eq19`, `eq20`, Proposition 5.1) -/

private def torusCutoffFun (n : ℕ) (Ω : ℝ) (f : L2Torus n) : L2Torus n :=
  ((Lp.memLp f).indicator (measurableSet_ballTn n Ω).nullMeasurableSet).toLp
    ((ballTn n Ω).indicator (⇑f))

private lemma torusCutoffFun_ae {n : ℕ} (Ω : ℝ) (f : L2Torus n) :
    (torusCutoffFun n Ω f : Torus n → ℂ) =ᵐ[volume]
      (ballTn n Ω).indicator (fun w ↦ (f : Torus n → ℂ) w) :=
  ((Lp.memLp f).indicator (measurableSet_ballTn n Ω).nullMeasurableSet).coeFn_toLp

private def torusCutoffL2 (n : ℕ) (Ω : ℝ) : L2Torus n →L[ℂ] L2Torus n :=
  LinearMap.mkContinuous
    { toFun := torusCutoffFun n Ω
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [torusCutoffFun_ae Ω (f + g), torusCutoffFun_ae Ω f,
          torusCutoffFun_ae Ω g, Lp.coeFn_add (torusCutoffFun n Ω f) (torusCutoffFun n Ω g),
          Lp.coeFn_add f g] with w hwfg hwf hwg hwsum hwfg'
        classical
        rw [hwfg, hwsum, Pi.add_apply, hwf, hwg]
        by_cases hw : w ∈ ballTn n Ω
        · simp only [Set.indicator_of_mem hw]; rw [hwfg', Pi.add_apply]
        · simp [Set.indicator_of_notMem hw]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [torusCutoffFun_ae Ω (c • f), torusCutoffFun_ae Ω f,
          Lp.coeFn_smul c (torusCutoffFun n Ω f), Lp.coeFn_smul c f] with w hwc hwf hws hwf'
        classical
        rw [hwc, RingHom.id_apply, hws, Pi.smul_apply, smul_eq_mul, hwf]
        by_cases hw : w ∈ ballTn n Ω
        · simp only [Set.indicator_of_mem hw]; rw [hwf', Pi.smul_apply, smul_eq_mul]
        · simp [Set.indicator_of_notMem hw] }
    1
    (fun f ↦ by
      rw [one_mul]
      change ‖torusCutoffFun n Ω f‖ ≤ ‖f‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (torusCutoffFun_ae Ω f)]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
        (eLpNorm_indicator_le (⇑f) (measurableSet_ballTn n Ω).nullMeasurableSet))

/-- The frequency localization projection $P_\Omega : \ell^2(\mathbb{Z}^n) \to
\ell^2(\mathbb{Z}^n)$ multiplying $\hat{f}$ by $\chi_{B_\Omega}$ (`main.tex:633-638`, `eq19`). -/
def freqProj (n : ℕ) (Ω : ℝ) : ell2 n →L[ℂ] ell2 n :=
  (fourierTnL2 n).toLinearIsometry.toContinuousLinearMap ∘L torusCutoffL2 n Ω ∘L
    (fourierZnL2 n).toLinearIsometry.toContinuousLinearMap

theorem freqProj_ae {n : ℕ} (Ω : ℝ) (f : ell2 n) :
    (fourierZnL2 n (freqProj n Ω f) : Torus n → ℂ) =ᵐ[volume]
      (ballTn n Ω).indicator (fun w ↦ (fourierZnL2 n f : Torus n → ℂ) w) := by
  have heq : fourierZnL2 n (freqProj n Ω f) = torusCutoffL2 n Ω (fourierZnL2 n f) := by
    rw [freqProj]
    change fourierZnL2 n (fourierTnL2 n (torusCutoffL2 n Ω (fourierZnL2 n f))) = _
    rw [fourierZnL2_fourierTnL2]
  rw [heq]; exact torusCutoffFun_ae Ω (fourierZnL2 n f)

theorem norm_freqProj_le (n : ℕ) (Ω : ℝ) : ‖freqProj n Ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, freqProj]
  change ‖fourierTnL2 n (torusCutoffL2 n Ω (fourierZnL2 n f))‖ ≤ ‖f‖
  rw [norm_fourierTnL2]
  calc ‖torusCutoffL2 n Ω (fourierZnL2 n f)‖
      ≤ ‖torusCutoffL2 n Ω‖ * ‖fourierZnL2 n f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖fourierZnL2 n f‖ := by
        gcongr; rw [torusCutoffL2]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    _ = ‖f‖ := by rw [one_mul, norm_fourierZnL2]

/-- The time localization projection $Q_T : \ell^2(\mathbb{Z}^n) \to \ell^2(\mathbb{Z}^n)$
multiplying $f$ by $\chi_{B_T}$ (`main.tex:640-645`, `eq20`). -/
def timeProj (n : ℕ) (T : ℝ) : ell2 n →L[ℂ] ell2 n := by
  classical
  have hmem : ∀ f : ell2 n, Memℓp ((ballZn n T).indicator (⇑f)) 2 := fun f ↦
    (lp.memℓp f).mono' fun k ↦ by by_cases hk : k ∈ ballZn n T <;> simp [Set.indicator, hk]
  exact LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨(ballZn n T).indicator (⇑f), hmem f⟩
      map_add' := fun f g ↦ by
        ext k
        change (ballZn n T).indicator (⇑(f + g)) k =
          (ballZn n T).indicator (⇑f) k + (ballZn n T).indicator (⇑g) k
        by_cases hk : k ∈ ballZn n T <;> simp [Set.indicator, hk]
      map_smul' := fun c f ↦ by
        ext k
        change (ballZn n T).indicator (⇑(c • f)) k = c * (ballZn n T).indicator (⇑f) k
        by_cases hk : k ∈ ballZn n T <;> simp [Set.indicator, hk] }
    1
    (fun f ↦ by
      rw [one_mul]
      have hpr : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hpr, lp.norm_eq_tsum_rpow hpr]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((lp.memℓp (⟨(ballZn n T).indicator (⇑f), hmem f⟩ : ell2 n)).summable hpr)
        ((lp.memℓp f).summable hpr)
      by_cases hk : k ∈ ballZn n T <;> simp [Set.indicator, hk])

@[simp]
theorem timeProj_apply {n : ℕ} (T : ℝ) (f : ell2 n) (k : Lat n) :
    timeProj n T f k = (ballZn n T).indicator (⇑f) k := by
  rw [timeProj, LinearMap.mkContinuous_apply]; rfl

theorem norm_timeProj_le (n : ℕ) (T : ℝ) : ‖timeProj n T‖ ≤ 1 := by
  rw [timeProj]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem freqProj_isSelfAdjoint (n : ℕ) (Ω : ℝ) : IsSelfAdjoint (freqProj n Ω) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_fourierZnL2, ← inner_fourierZnL2,
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [freqProj_ae Ω f, freqProj_ae Ω h] with w hwf hwh
  simp only [RCLike.inner_apply, hwf, hwh]
  by_cases hw : w ∈ ballTn n Ω <;> simp [Set.indicator, hw]

theorem freqProj_comp_freqProj (n : ℕ) (Ω : ℝ) :
    freqProj n Ω ∘L freqProj n Ω = freqProj n Ω := by
  classical
  refine ContinuousLinearMap.ext fun f ↦ (fourierZnL2 n).injective ?_
  ext1
  filter_upwards [freqProj_ae Ω (freqProj n Ω f), freqProj_ae Ω f] with w hw1 hw2
  change (fourierZnL2 n (freqProj n Ω (freqProj n Ω f)) : Torus n → ℂ) w = _
  rw [hw1]
  by_cases hw : w ∈ ballTn n Ω
  · rw [Set.indicator_of_mem hw, hw2, Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem hw, hw2, Set.indicator_of_notMem hw]

theorem timeProj_isSelfAdjoint (n : ℕ) (T : ℝ) : IsSelfAdjoint (timeProj n T) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [RCLike.inner_apply, timeProj_apply]
  by_cases hk : k ∈ ballZn n T <;> simp [Set.indicator, hk]

theorem timeProj_comp_timeProj (n : ℕ) (T : ℝ) :
    timeProj n T ∘L timeProj n T = timeProj n T := by
  classical
  ext f k; by_cases hk : k ∈ ballZn n T <;> simp [timeProj_apply, Set.indicator, hk]

/-- **Proposition 5.1** (`main.tex:647-691`): $P_\Omega$ and $Q_T$ are self-adjoint projections on
$\ell^2(\mathbb{Z}^n)$. -/
theorem prop5_1_projections (n : ℕ) (Ω T : ℝ) :
    IsSelfAdjoint (freqProj n Ω) ∧ freqProj n Ω ∘L freqProj n Ω = freqProj n Ω ∧
      IsSelfAdjoint (timeProj n T) ∧ timeProj n T ∘L timeProj n T = timeProj n T :=
  ⟨freqProj_isSelfAdjoint n Ω, freqProj_comp_freqProj n Ω,
    timeProj_isSelfAdjoint n T, timeProj_comp_timeProj n T⟩

/-! ### 3. Landau–Pollak–Slepian Operators, Window, and Shifted-Average Formula -/

/-- The Landau–Pollak–Slepian operator $P_\Omega Q_T P_\Omega$ on $\ell^2(\mathbb{Z}^n)$
(`main.tex:693`). -/
def lpsOp (n : ℕ) (Ω T : ℝ) : ell2 n →L[ℂ] ell2 n :=
  freqProj n Ω ∘L timeProj n T ∘L freqProj n Ω

theorem lpsOp_def (n : ℕ) (Ω T : ℝ) :
    lpsOp n Ω T = freqProj n Ω ∘L timeProj n T ∘L freqProj n Ω := by rw [lpsOp]

/-- The dual time-frequency localized operator $Q_{2T} P_\Omega Q_{2T}$ on $\ell^2(\mathbb{Z}^n)$
considered in Theorem 5.2 (`main.tex:693-713`). -/
def dualLpsOp (n : ℕ) (Ω T : ℝ) : ell2 n →L[ℂ] ell2 n :=
  timeProj n (2 * T) ∘L freqProj n Ω ∘L timeProj n (2 * T)

theorem dualLpsOp_def (n : ℕ) (Ω T : ℝ) :
    dualLpsOp n Ω T = timeProj n (2 * T) ∘L freqProj n Ω ∘L timeProj n (2 * T) := by
  rw [dualLpsOp]

/-- The normalized characteristic window $g(k) = |B_T|^{-1/2} \chi_{B_T}(k)$ for $T \ge 0$
(`main.tex:697`). -/
def lpsWindow (n : ℕ) (T : ℝ) (_hT : 0 ≤ T) : ell2 n := by
  classical
  let c : ℂ := ((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ)
  exact ⟨(ballZn n T).indicator (fun _ ↦ c),
    (memℓp_zero ((finite_ballZn n T).subset fun k hk ↦ by
      simp only [Set.mem_ofPred_eq] at hk ⊢
      by_contra hnb; exact hk (Set.indicator_of_notMem hnb _))).of_exponent_ge (by norm_num)⟩

@[simp]
theorem lpsWindow_apply {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (k : Lat n) :
    lpsWindow n T hT k =
      (ballZn n T).indicator (fun _ ↦ ((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ)) k := by
  rw [lpsWindow]

theorem norm_lpsWindow_eq_one {n : ℕ} {T : ℝ} (hT : 0 ≤ T) : ‖lpsWindow n T hT‖ = 1 := by
  classical
  have hpos_card : (0 : ℝ) < (finset_ballZn n T).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, mem_finset_ballZn.mpr (zero_mem_ballZn hT)⟩
  have hpr : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖lpsWindow n T hT‖ ^ 2 = 1 := by
    rw [lp.norm_eq_tsum_rpow hpr]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
      Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), Real.rpow_one,
      tsum_eq_sum (s := finset_ballZn n T)]
    · have hterm : ∀ k ∈ finset_ballZn n T,
          ‖lpsWindow n T hT k‖ ^ (2 : ℝ) = ((finset_ballZn n T).card : ℝ)⁻¹ := fun k hk ↦ by
        rw [mem_finset_ballZn] at hk
        rw [lpsWindow_apply hT k, Set.indicator_of_mem hk, ← Complex.ofReal_inv,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_two, inv_pow,
          Real.sq_sqrt hpos_card.le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos_card.ne']
    · intro k hk; rw [mem_finset_ballZn] at hk; simp [hk]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (lpsWindow n T hT)])

/-- The indicator symbol $\varsigma = \chi_{B_T \times B_\Omega} \in L^\infty(\mathbb{Z}^n \times
\mathbb{T}^n)$ (`main.tex:706-712`). -/
def lpsSymbol (n : ℕ) (Ω T : ℝ) : PhaseLp n ∞ := by
  classical
  let φ : Lat n × Torus n → ℂ := (ballZn n T ×ˢ ballTn n Ω).indicator (fun _ ↦ (1 : ℂ))
  have hmeas : Measurable φ :=
    measurable_const.indicator (MeasurableSet.of_discrete.prod (measurableSet_ballTn n Ω))
  exact (memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
    dsimp only [φ]; by_cases hz : z ∈ ballZn n T ×ˢ ballTn n Ω <;> simp [Set.indicator, hz])).toLp φ

theorem lpsSymbol_ae (n : ℕ) (Ω T : ℝ) :
    (lpsSymbol n Ω T : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n]
      (ballZn n T ×ˢ ballTn n Ω).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [lpsSymbol]; exact MemLp.coeFn_toLp _

/-- Slice an a.e. property on `phaseMeas n` to a fixed lattice coordinate `m : Lat n`. -/
theorem ae_slice_phaseMeas {n : ℕ} {P : Lat n × Torus n → Prop}
    (h : ∀ᵐ z ∂phaseMeas n, P z) (m : Lat n) : ∀ᵐ w : Torus n, P (m, w) := by
  let S : Set (Lat n × Torus n) := toMeasurable (phaseMeas n) {z | ¬ P z}
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
  have hlin0 : ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂phaseMeas n = 0 := by
    rw [lintegral_indicator hS_meas, setLIntegral_one, measure_toMeasurable, ae_iff.mp h]
  rw [lintegral_phaseMeas (measurable_const.indicator hS_meas)] at hlin0
  have hslice_meas : MeasurableSet {w : Torus n | (m, w) ∈ S} :=
    hS_meas.preimage (measurable_const.prodMk measurable_id)
  have hvol0 : (volume : Measure (Torus n)) {w : Torus n | (m, w) ∈ S} = 0 := by
    rw [← setLIntegral_one, ← lintegral_indicator hslice_meas]
    convert (tsum_eq_zero_iff.mp hlin0) m using 1
    exact lintegral_congr_ae (Eventually.of_forall fun w ↦ by
      by_cases hw : (m, w) ∈ S <;> simp [Set.indicator, hw])
  exact ae_iff.mpr (measure_mono_null (fun w hw ↦
    subset_toMeasurable (phaseMeas n) {z | ¬ P z} hw) hvol0)

private def shiftedProj (n : ℕ) (T : ℝ) (m : Lat n) : ell2 n →L[ℂ] ell2 n :=
  (transOp m).toLinearIsometry.toContinuousLinearMap ∘L timeProj n T ∘L
    (transOp (-m)).toLinearIsometry.toContinuousLinearMap

private lemma shiftedProj_apply {n : ℕ} (T : ℝ) (m : Lat n) (f : ell2 n) (k : Lat n) :
    shiftedProj n T m f k = (ballZn n T).indicator (fun j ↦ f (j + m)) (k - m) := by
  change transOp m (timeProj n T (transOp (-m) f)) k = _
  rw [transOp_apply, timeProj_apply]
  by_cases hk : k - m ∈ ballZn n T
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, transOp_apply, sub_neg_eq_add]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]

private lemma shiftedProj_isSelfAdjoint {n : ℕ} (T : ℝ) (m : Lat n) :
    IsSelfAdjoint (shiftedProj n T m) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [RCLike.inner_apply, shiftedProj_apply]
  by_cases hk : k - m ∈ ballZn n T <;> simp [hk, sub_add_cancel]

private lemma stftFun_lpsWindow_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (m : Lat n) (w : Torus n)
    (f : ell2 n) :
    stftFun (⇑(lpsWindow n T hT)) (⇑f) (m, w) =
      ((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ) *
        fourierZn (⇑(shiftedProj n T m f)) w := by
  classical
  rw [stftFun_apply, fourierZn_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [lpsWindow_apply hT (k - m), shiftedProj_apply]
  by_cases hk : k - m ∈ ballZn n T
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, sub_add_cancel,
      ← Complex.ofReal_inv, Complex.conj_ofReal]; ring
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]; simp

private lemma summable_shiftedProj {n : ℕ} (T : ℝ) (m : Lat n) (f : ell2 n) :
    Summable fun k : Lat n ↦ ‖shiftedProj n T m f k‖ := by
  refine summable_of_ne_finset_zero (s := (finset_ballZn n T).image (· + m)) fun k hk ↦ ?_
  have hnb : k - m ∉ ballZn n T := fun hmem ↦
    hk (Finset.mem_image.mpr ⟨k - m, mem_finset_ballZn.mpr hmem, sub_add_cancel k m⟩)
  rw [shiftedProj_apply, Set.indicator_of_notMem hnb, norm_zero]

private lemma locOp_lps_slice_inner_mem {n : ℕ} (Ω : ℝ) {T : ℝ} (hT : 0 ≤ T) (f h : ell2 n)
    {m : Lat n} (hm : m ∈ ballZn n T) :
    (∫ w : Torus n, (lpsSymbol n Ω T : Lat n × Torus n → ℂ) (m, w) *
        stftFun (⇑(lpsWindow n T hT)) (⇑f) (m, w) *
        conj (stftFun (⇑(lpsWindow n T hT)) (⇑h) (m, w))) =
      (((finset_ballZn n T).card : ℝ)⁻¹ : ℂ) *
        ⟪h, (shiftedProj n T m ∘L freqProj n Ω ∘L shiftedProj n T m) f⟫_ℂ := by
  classical
  have hpos_card : (0 : ℝ) < (finset_ballZn n T).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, mem_finset_ballZn.mpr (zero_mem_ballZn hT)⟩
  let pf := shiftedProj n T m f; let ph := shiftedProj n T m h
  have hint_eq :
      (∫ w : Torus n, (lpsSymbol n Ω T : Lat n × Torus n → ℂ) (m, w) *
          stftFun (⇑(lpsWindow n T hT)) (⇑f) (m, w) *
          conj (stftFun (⇑(lpsWindow n T hT)) (⇑h) (m, w))) =
        (((finset_ballZn n T).card : ℝ)⁻¹ : ℂ) *
          ∫ w : Torus n, conj ((fourierZnL2 n ph : Torus n → ℂ) w) *
            (fourierZnL2 n (freqProj n Ω pf) : Torus n → ℂ) w := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_slice_phaseMeas (lpsSymbol_ae n Ω T) m,
      fourierZnL2_eq_toLp_of_summable pf (summable_shiftedProj T m f),
      fourierZnL2_eq_toLp_of_summable ph (summable_shiftedProj T m h),
      freqProj_ae Ω pf] with w hws hwf hwh hwfreq
    rw [hws, stftFun_lpsWindow_eq hT m w f, stftFun_lpsWindow_eq hT m w h, ← hwf, ← hwh, hwfreq]
    have hc : ((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ) *
        conj ((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ) =
        (((finset_ballZn n T).card : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hpos_card.le, Complex.ofReal_inv]
    by_cases hwb : w ∈ ballTn n Ω
    · rw [Set.indicator_of_mem (⟨hm, hwb⟩ : (m, w) ∈ ballZn n T ×ˢ ballTn n Ω),
        Set.indicator_of_mem hwb, one_mul, map_mul]
      calc (((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ) *
              (fourierZnL2 n pf : Torus n → ℂ) w) *
            (conj ((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ) *
              conj ((fourierZnL2 n ph : Torus n → ℂ) w))
          = (((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ) *
              conj ((Real.sqrt (finset_ballZn n T).card : ℝ)⁻¹ : ℂ)) *
              (conj ((fourierZnL2 n ph : Torus n → ℂ) w) *
                (fourierZnL2 n pf : Torus n → ℂ) w) := by ring
        _ = _ := by rw [hc]
    · have hnot : (m, w) ∉ ballZn n T ×ˢ ballTn n Ω := fun hmw ↦ hwb hmw.2
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hwb]; ring
  rw [hint_eq, integral_conj_fourierZnL2_mul]; congr 1
  have hadj_op : ContinuousLinearMap.adjoint (shiftedProj n T m) = shiftedProj n T m :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (shiftedProj_isSelfAdjoint T m)
  calc ⟪ph, freqProj n Ω pf⟫_ℂ
      = ⟪h, (ContinuousLinearMap.adjoint (shiftedProj n T m)) (freqProj n Ω pf)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = _ := by rw [hadj_op]; rfl

private lemma locOp_lps_slice_inner_notMem {n : ℕ} (Ω : ℝ) {T : ℝ} (hT : 0 ≤ T) (f h : ell2 n)
    {m : Lat n} (hm : m ∉ ballZn n T) :
    (∫ w : Torus n, (lpsSymbol n Ω T : Lat n × Torus n → ℂ) (m, w) *
        stftFun (⇑(lpsWindow n T hT)) (⇑f) (m, w) *
        conj (stftFun (⇑(lpsWindow n T hT)) (⇑h) (m, w))) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_slice_phaseMeas (lpsSymbol_ae n Ω T) m] with w hws
  have hnot : (m, w) ∉ ballZn n T ×ˢ ballTn n Ω := fun hmw ↦ hm hmw.1
  change (lpsSymbol n Ω T : Lat n × Torus n → ℂ) (m, w) * _ * _ = 0
  rw [hws, Set.indicator_of_notMem hnot, zero_mul, zero_mul]

/-- **Exact shifted-average identity for the localization operator of Theorem 5.2**:
for $T \ge 0$, $\Omega \in \mathbb{R}$, $g = |B_T|^{-1/2}\chi_{B_T}$, and
$\varsigma = \chi_{B_T \times B_\Omega}$,
$\mathfrak{L}^{g, g}_\varsigma = \frac{1}{|B_T|} \sum_{m \in B_T}
(T_m Q_T T_{-m}) P_\Omega (T_m Q_T T_{-m})$. -/
theorem locOp_lps_shifted_average_formula (n : ℕ) (Ω : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    locOpLInf (lpsSymbol n Ω T) (lpsWindow n T hT) (lpsWindow n T hT) =
      (((finset_ballZn n T).card : ℝ)⁻¹ : ℂ) • ∑ m ∈ finset_ballZn n T,
        ((transOp m).toLinearIsometry.toContinuousLinearMap ∘L timeProj n T ∘L
            (transOp (-m)).toLinearIsometry.toContinuousLinearMap) ∘L
          freqProj n Ω ∘L
          ((transOp m).toLinearIsometry.toContinuousLinearMap ∘L timeProj n T ∘L
            (transOp (-m)).toLinearIsometry.toContinuousLinearMap) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [locOpLInf_inner, tsum_eq_sum (s := finset_ballZn n T) fun m hm ↦
    locOp_lps_slice_inner_notMem Ω hT f h (by simpa [mem_finset_ballZn] using hm)]
  have hsum : (∑ m ∈ finset_ballZn n T, ∫ w : Torus n,
        (lpsSymbol n Ω T : Lat n × Torus n → ℂ) (m, w) *
          stftFun (⇑(lpsWindow n T hT)) (⇑f) (m, w) *
          conj (stftFun (⇑(lpsWindow n T hT)) (⇑h) (m, w))) =
      (((finset_ballZn n T).card : ℝ)⁻¹ : ℂ) * ∑ m ∈ finset_ballZn n T,
        ⟪h, (shiftedProj n T m ∘L freqProj n Ω ∘L shiftedProj n T m) f⟫_ℂ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦
      locOp_lps_slice_inner_mem Ω hT f h (mem_finset_ballZn.mp hm)
  rw [hsum]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, inner_smul_right, inner_sum]
  rfl

/-- For $0 \le T < 1/2$, $B_T = B_{2T} = \{0\}$ and Theorem 5.2 holds. -/
theorem locOp_lps_eq_of_T_lt_half (n : ℕ) (Ω : ℝ) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1 / 2) :
    dualLpsOp n Ω T = locOpLInf (lpsSymbol n Ω T) (lpsWindow n T hT0) (lpsWindow n T hT0) := by
  have hB1 : ballZn n T = {0} := ballZn_eq_singleton_zero_of_lt_one hT0 (by linarith)
  have hB2 : ballZn n (2 * T) = {0} :=
    ballZn_eq_singleton_zero_of_lt_one (by linarith) (by linarith)
  have hfin : finset_ballZn n T = {0} := by ext k; simp [mem_finset_ballZn, hB1]
  have hQ : timeProj n (2 * T) = timeProj n T := by
    ext f k; rw [timeProj_apply, timeProj_apply, hB1, hB2]
  have hT0_clm : (transOp (n := n) (p := 2) 0).toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (ell2 n) := by
    ext f k; change (transOp (n := n) (p := 2) 0 f) k = f k; simp
  rw [locOp_lps_shifted_average_formula n Ω hT0, hfin, Finset.card_singleton,
    Finset.sum_singleton, neg_zero, hT0_clm, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, dualLpsOp_def, hQ]
  simp

/-! ### 4. Disproof of Theorem 5.2 for All $n \ge 1$ (`main.tex:695-718`) -/

/-- First coordinate unit vector $e_1 \in \mathbb{Z}^n$. -/
def axisOne {n : ℕ} : Lat n := fun i ↦ if i.val = 0 then 1 else 0

@[simp]
theorem axisOne_apply {n : ℕ} (i : Fin n) :
    axisOne (n := n) i = if i.val = 0 then 1 else 0 := by rw [axisOne]

/-- Standard unit vector $\delta_k \in \ell^2(\mathbb{Z}^n)$ supported at $k \in \mathbb{Z}^n$. -/
def ell2Single {n : ℕ} (k : Lat n) : ell2 n :=
  ⟨fun j ↦ if j = k then 1 else 0,
    (memℓp_zero ((Set.finite_singleton k).subset fun j hj ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj ⊢
      by_contra hne; simp [hne] at hj)).of_exponent_ge (by norm_num)⟩

@[simp]
theorem ell2Single_apply {n : ℕ} (k j : Lat n) :
    ell2Single k j = if j = k then 1 else 0 := by rw [ell2Single]

theorem norm_ell2Single_eq_one {n : ℕ} (k : Lat n) : ‖ell2Single k‖ = 1 := by
  have hpr : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖ell2Single k‖ ^ 2 = 1 := by
    rw [lp.norm_eq_tsum_rpow hpr]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
      Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), Real.rpow_one, tsum_eq_single k]
    · simp
    · intro j hj; simp [hj]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (ell2Single k)])

private lemma l1NormReal_axisOne {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    l1NormReal (c • axisOne (n := n)) = |(c : ℝ)| := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [l1NormReal_def, Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro i _ hi; simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

private lemma two_axisOne_sub_mem_ballZn_one_iff {n : ℕ} (hn : 1 ≤ n) {m : Lat n}
    (hm : m ∈ ballZn n 1) :
    2 • axisOne (n := n) - m ∈ ballZn n 1 ↔ m = axisOne := by
  let i₀ : Fin n := ⟨0, hn⟩
  constructor
  · intro hsub
    rw [ballZn_def, Set.mem_ofPred_eq, l1NormReal_def] at hm hsub
    have hm_i0 : |(m i₀ : ℝ)| ≤ 1 :=
      (Finset.single_le_sum (f := fun i : Fin n ↦ |(m i : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)).trans hm
    have hs_i0 : |((2 - m i₀ : ℤ) : ℝ)| ≤ 1 := by
      simpa [i₀] using (Finset.single_le_sum
        (f := fun i : Fin n ↦ |(((2 • axisOne (n := n) - m) i : ℤ) : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)).trans hsub
    have hm0_le : m i₀ ≤ 1 := by exact_mod_cast (abs_le.mp hm_i0).2
    have hm0_ge : 1 ≤ m i₀ := by
      have := (abs_le.mp hs_i0).2; push_cast at this
      exact_mod_cast (show (1 : ℝ) ≤ (m i₀ : ℝ) by linarith)
    have hm0_eq : m i₀ = 1 := le_antisymm hm0_le hm0_ge
    have hrest : ∑ i ∈ Finset.univ.erase i₀, |(m i : ℝ)| = 0 := by
      have hsum := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ |(m i : ℝ)|)
        (Finset.mem_univ i₀)
      have h1 : |((1 : ℤ) : ℝ)| = 1 := by norm_num
      rw [hm0_eq, h1] at hsum
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, |(m i : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hrest
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [hm0_eq, i₀]
    · have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hmi : m i = 0 := by
        exact_mod_cast abs_eq_zero.mp (hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
      simp [hmi, hi0]
  · rintro rfl
    rw [ballZn_def, Set.mem_ofPred_eq, two_smul, add_sub_cancel_right,
      ← one_smul ℤ (axisOne (n := n)), l1NormReal_axisOne hn]
    norm_num

private lemma inner_freqProj_ell2Single {n : ℕ} {Ω : ℝ} (k : Lat n) :
    ⟪ell2Single k, freqProj n Ω (ell2Single k)⟫_ℂ =
      (((volume : Measure (Torus n)) (ballTn n Ω)).toReal : ℂ) := by
  classical
  let f : ell2 n := ell2Single k
  have hsum : Summable fun j : Lat n ↦ ‖f j‖ :=
    summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp [f, Finset.mem_singleton.not.mp hj]
  rw [← inner_fourierZnL2, L2.inner_def]
  have hint : (∫ w : Torus n, ⟪(fourierZnL2 n f : Torus n → ℂ) w,
        (fourierZnL2 n (freqProj n Ω f) : Torus n → ℂ) w⟫_ℂ) =
      ∫ w : Torus n, (ballTn n Ω).indicator (fun _ ↦ (1 : ℂ)) w := by
    refine integral_congr_ae ?_
    filter_upwards [fourierZnL2_eq_toLp_of_summable f hsum, freqProj_ae Ω f] with w hwf hwfreq
    rw [RCLike.inner_apply, hwfreq]
    have hfour : fourierZn (⇑f) w = UnitAddTorus.mFourier (-k) w := by
      rw [fourierZn_apply, tsum_eq_single k]
      · simp [f]
      · intro j hj; simp [f, hj]
    by_cases hw : w ∈ ballTn n Ω
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, hwf, hfour, conj_mFourier, neg_neg,
        ← UnitAddTorus.mFourier_add, neg_add_cancel, UnitAddTorus.mFourier_zero]; simp
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul]
  rw [hint, integral_indicator (measurableSet_ballTn n Ω), setIntegral_const, Complex.real_smul,
    mul_one, Measure.real_def]

/-- Exact diagonal value of $Q_2 P_{1/2} Q_2$ on $\delta_{2 e_1}$ for $n \ge 1$. -/
theorem dualLpsOp_counterexample_inner {n : ℕ} (hn : 1 ≤ n) :
    let f := ell2Single (2 • axisOne (n := n))
    ⟪f, (timeProj n (2 * 1) ∘L freqProj n (1 / 2) ∘L timeProj n (2 * 1)) f⟫_ℂ =
      (((volume : Measure (Torus n)) (ballTn n (1 / 2))).toReal : ℂ) := by
  intro f
  have hmem : 2 • axisOne (n := n) ∈ ballZn n (2 * 1) := by
    rw [ballZn_def, Set.mem_ofPred_eq, show (2 : ℕ) • axisOne (n := n) = (2 : ℤ) • axisOne from
      rfl, l1NormReal_axisOne hn]; norm_num
  have hQf : timeProj n (2 * 1) f = f := by
    ext j; rw [timeProj_apply]
    by_cases hj : j = 2 • axisOne
    · subst hj; rw [Set.indicator_of_mem hmem]
    · by_cases hjb : j ∈ ballZn n (2 * 1)
      · rw [Set.indicator_of_mem hjb]
      · rw [Set.indicator_of_notMem hjb, ell2Single_apply,
          ite_eq_right_of_eq_false _ _ (eq_false hj)]
  have hadj_op : ContinuousLinearMap.adjoint (timeProj n (2 * 1)) = timeProj n (2 * 1) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (timeProj_isSelfAdjoint n (2 * 1))
  calc ⟪f, (timeProj n (2 * 1) ∘L freqProj n (1 / 2) ∘L timeProj n (2 * 1)) f⟫_ℂ
      = ⟪f, (ContinuousLinearMap.adjoint (timeProj n (2 * 1)))
          (freqProj n (1 / 2) (timeProj n (2 * 1) f))⟫_ℂ := by rw [hadj_op]; rfl
    _ = ⟪timeProj n (2 * 1) f, freqProj n (1 / 2) (timeProj n (2 * 1) f)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪f, freqProj n (1 / 2) f⟫_ℂ := by rw [hQf]
    _ = (((volume : Measure (Torus n)) (ballTn n (1 / 2))).toReal : ℂ) :=
        inner_freqProj_ell2Single _

private lemma shiftedProj_two_axisOne {n : ℕ} (hn : 1 ≤ n) {m : Lat n} (hm : m ∈ ballZn n 1) :
    shiftedProj n 1 m (ell2Single (2 • axisOne (n := n))) =
      if m = axisOne then ell2Single (2 • axisOne (n := n)) else 0 := by
  classical
  by_cases hma : m = axisOne
  · subst hma; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hmem := (two_axisOne_sub_mem_ballZn_one_iff hn hm).mpr rfl
    ext j; rw [shiftedProj_apply]
    by_cases hj : j = 2 • axisOne
    · subst hj; rw [Set.indicator_of_mem hmem, sub_add_cancel]
    · by_cases hjb : j - axisOne ∈ ballZn n 1
      · rw [Set.indicator_of_mem hjb, sub_add_cancel]
      · simp only [Set.indicator_of_notMem hjb, ell2Single_apply, hj, ↓reduceIte]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hma)]
    have hnot : 2 • axisOne (n := n) - m ∉ ballZn n 1 := fun hmem ↦
      hma ((two_axisOne_sub_mem_ballZn_one_iff hn hm).mp hmem)
    ext j; rw [shiftedProj_apply, lp.coeFn_zero, Pi.zero_apply]
    by_cases hj : j = 2 • axisOne
    · subst hj; rw [Set.indicator_of_notMem hnot]
    · by_cases hjb : j - m ∈ ballZn n 1
      · simp only [Set.indicator_of_mem hjb, sub_add_cancel, ell2Single_apply, hj, ↓reduceIte]
      · rw [Set.indicator_of_notMem hjb]

/-- Exact diagonal value of $\mathfrak{L}^{g, g}_\varsigma$ on $\delta_{2 e_1}$ for $n \ge 1$,
showing the $(2n + 1)^{-1}$ attenuation compared to `dualLpsOp_counterexample_inner`. -/
theorem locOp_lps_counterexample_inner {n : ℕ} (hn : 1 ≤ n) :
    let g := lpsWindow n 1 (by norm_num)
    let ς := lpsSymbol n (1 / 2) 1
    let f := ell2Single (2 • axisOne (n := n))
    ⟪f, locOpLInf ς g g f⟫_ℂ =
      ((2 * n + 1 : ℝ)⁻¹ : ℂ) *
        (((volume : Measure (Torus n)) (ballTn n (1 / 2))).toReal : ℂ) := by
  classical
  intro g ς f
  rw [locOp_lps_shifted_average_formula n (1 / 2) (by norm_num)]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, inner_smul_right, inner_sum]
  have hterm : ∀ m ∈ finset_ballZn n 1,
      ⟪f, (shiftedProj n 1 m ∘L freqProj n (1 / 2) ∘L shiftedProj n 1 m) f⟫_ℂ =
        if m = axisOne then (((volume : Measure (Torus n)) (ballTn n (1 / 2))).toReal : ℂ)
        else 0 := fun m hm ↦ by
    have hadj := ContinuousLinearMap.isSelfAdjoint_iff'.mp (shiftedProj_isSelfAdjoint (n := n) 1 m)
    rw [show (shiftedProj n 1 m ∘L freqProj n (1 / 2) ∘L shiftedProj n 1 m) f =
        (ContinuousLinearMap.adjoint (shiftedProj n 1 m))
          (freqProj n (1 / 2) (shiftedProj n 1 m f)) from by rw [hadj]; rfl,
      ContinuousLinearMap.adjoint_inner_right, shiftedProj_two_axisOne hn (mem_finset_ballZn.mp hm)]
    by_cases hma : m = axisOne
    · subst hma; simp only [↓reduceIte, inner_freqProj_ell2Single]
    · simp only [hma, ↓reduceIte, map_zero, inner_zero_right]
  have hax : axisOne (n := n) ∈ finset_ballZn n 1 := by
    rw [mem_finset_ballZn, ballZn_def, Set.mem_ofPred_eq,
      ← one_smul ℤ (axisOne (n := n)), l1NormReal_axisOne hn]; norm_num
  rw [Finset.sum_congr rfl fun m hm ↦ by exact hterm m hm,
    Finset.sum_ite_eq' (finset_ballZn n 1) axisOne
      (fun _ ↦ (((volume : Measure (Torus n)) (ballTn n (1 / 2))).toReal : ℂ)),
    ite_eq_left_of_eq_true _ _ (eq_true hax), finset_ballZn_one_card]
  push_cast; rfl

/-- **Disproof of Theorem 5.2** (`main.tex:695-718`, proof `main.tex:720-762`, specifically
`main.tex:742-747`): for every dimension $n \ge 1$, taking $T = 1$, $\Omega = 1/2$,
$g = |B_1|^{-1/2} \chi_{B_1}$, and $\varsigma = \chi_{B_1 \times B_{1/2}}$, we have
$Q_{2T} P_\Omega Q_{2T} \ne \mathfrak{L}^{g, g}_\varsigma$. -/
theorem thm5_2_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let g := lpsWindow n 1 (by norm_num)
    let ς := lpsSymbol n (1 / 2) 1
    timeProj n (2 * 1) ∘L freqProj n (1 / 2) ∘L timeProj n (2 * 1) ≠ locOpLInf ς g g := by
  intro g ς heq
  let f : ell2 n := ell2Single (2 • axisOne (n := n))
  have h1 := congrArg (fun T : ell2 n →L[ℂ] ell2 n ↦ ⟪f, T f⟫_ℂ) heq
  rw [dualLpsOp_counterexample_inner hn, locOp_lps_counterexample_inner hn] at h1
  have hvol_ne : (((volume : Measure (Torus n)) (ballTn n (1 / 2))).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pos_volume_toReal_ballTn (by norm_num)).ne'
  have hinv : (1 : ℂ) = ((2 * n + 1 : ℝ)⁻¹ : ℂ) :=
    mul_right_cancel₀ hvol_ne (by simpa [one_mul] using h1)
  have hreal : (1 : ℝ) = (2 * (n : ℝ) + 1)⁻¹ := by exact_mod_cast hinv
  have hden : 2 * (n : ℝ) + 1 = 1 :=
    (inv_inv (2 * (n : ℝ) + 1)).symm.trans (by rw [← hreal, inv_one])
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- **Non-vacuity witness for the Theorem 5.2 disproof** (`main.tex:695-718`): all standing
hypotheses ($1 \le n$, $T > 0$, $\Omega > 0$, unit-norm window $\Vert g \Vert_{\ell^2} = 1$,
indicator symbol $\varsigma = \chi_{B_1 \times B_{1/2}}$, and non-degenerate test vector
$\delta_{2 e_1}$) hold jointly on the counterexample parameters of `thm5_2_counterexample`. -/
theorem thm5_2_counterexample_nonvacuous {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      ‖lpsWindow n 1 (by norm_num)‖ = 1 ∧
      (lpsSymbol n (1 / 2) 1 : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n]
        (ballZn n 1 ×ˢ ballTn n (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) ∧
      0 < ((volume : Measure (Torus n)) (ballTn n (1 / 2))).toReal ∧
      l1NormReal (2 • axisOne (n := n)) = 2 ∧
      ‖ell2Single (2 • axisOne (n := n))‖ = 1 :=
  ⟨by norm_num, by norm_num, norm_lpsWindow_eq_one (by norm_num), lpsSymbol_ae n (1 / 2) 1,
    pos_volume_toReal_ballTn (by norm_num),
    by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using l1NormReal_axisOne hn 2,
    norm_ell2Single_eq_one (2 • axisOne)⟩

end Papers.arxiv_2202_10791

end
