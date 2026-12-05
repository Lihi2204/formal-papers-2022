module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erin George, Yotam Yaniv, Deanna Needell, "Multi-Randomized Kaczmarz for Latent Class
Regression", arXiv:2212.03962v1 (2022-12-07), https://arxiv.org/abs/2212.03962. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_03962.ConditionalExpectation
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Almost Sure Convergence of Multi-Randomized Kaczmarz

Formalizes Lemma 1 (`lem:bdd_op_norms`) and Theorem 2 (`thm:almost_sure`) of Erin
George, Yotam Yaniv, and Deanna Needell, *"Multi-Randomized Kaczmarz for Latent Class
Regression"* (`arXiv:2212.03962`, `AsilomarArxivVersion.tex`), together with an end-to-end
intended-domain instantiation on the concrete non-degenerate two-class system from
`Uniqueness.lean`:

1. **Bounded operator norms for Kaczmarz sequences (`bdd_op_norms_kaczmarz_seq`)**: connects
   `Matrix.exists_kaczmarzSeq_contraction_bounds` directly to the restricted `ℓ²` operator norm
   `‖kaczmarzSeqRestrictedOp M R‖` on `Matrix.rowSpanSubmodule M R` (`ContinuousLinearMap.opNorm`).
2. **Filtration uniform-lower-bound criterion (`ae_of_forall_piLE_lower_bound`)**: any measurable
   event `E` whose conditional real probability given `Filtration.piLE t` has a uniform positive
   lower bound `p₀ > 0` across all `t : ℕ` holds almost surely (`∀ᵐ ω ∂μ, ω ∈ E`), proved via
   Mathlib's ring-of-sets approximation theorem
   `exists_measure_symmDiff_lt_of_generateFrom_isSetRing`.
3. **Almost sure convergence (`almostSure_mrk_convergence`, Theorem 2)**: using the uniform
   reachability norm bound (`exists_norm_bound_of_mrkReachable`), compactness of the permutation
   non-basin set `{x | (∀ i, ‖x i‖ ≤ D_bd) ∧ ε_basin ≤ mrkPermSqError x_star x}`, positive
   minimum `c_min > 0` of `mrkMinStepNorm` thereon (`exists_perm_of_mrkMinStepNorm_eq_zero`),
   one-step obtuse-triangle descent, and the permutation-basin convergence probability `≥ 1 / 2`
   (`exists_mrk_perm_basin_prob`), establishes a uniform probability `p₀ > 0` of converging to a
   relabeling `x_star ∘ σ` from every reachable state, and hence almost sure convergence from every
   initial state `x₀ : MRKState n d` for `r ∈ (0, r')`.
4. **Intended-domain instantiation (`almostSure_nondegenerate_witness`)**: verifies joint
   non-vacuity of all standing assumptions on the `6 × 2` two-class witness.

## Main declarations

- `Papers.arxiv_2212_03962.kaczmarzSeqRestrictedOp`
- `Papers.arxiv_2212_03962.bdd_op_norms_kaczmarz_seq`
- `Papers.arxiv_2212_03962.almostSure_mrk_convergence`
- `Papers.arxiv_2212_03962.almostSure_nondegenerate_witness`

## Source correspondence

- `AsilomarArxivVersion.tex`:
  - Section 3.2, Lemma 1 (`lem:bdd_op_norms`): `kaczmarzSeqRestrictedOp`,
    `bdd_op_norms_kaczmarz_seq`.
  - Section 2 / Section 3.2, Theorem 2 (`thm:almost_sure`):
    `almostSure_mrk_convergence`.
-/

@[expose] public section

namespace Papers.arxiv_2212_03962

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology InnerProductSpace symmDiff

/-! ### 1. Lemma 1: Restricted `ℓ²` Operator Norms of Kaczmarz Sequences -/

section BoundedOpNorms

/-- Continuous linear restriction of `Matrix.kaczmarzSeqLinear M R` to its invariant subspace
`Matrix.rowSpanSubmodule M R`. -/
noncomputable def kaczmarzSeqRestrictedOp {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (R : List (Fin m)) :
    ↥(Matrix.rowSpanSubmodule M R) →L[ℝ] ↥(Matrix.rowSpanSubmodule M R) :=
  ((Matrix.kaczmarzSeqLinear M R).restrict
    (fun _ hv ↦ Matrix.kaczmarzSeqLinear_mem_rowSpanSubmodule M R hv)).mkContinuous 1
    (fun v ↦ by simpa [one_mul] using Matrix.norm_kaczmarzSeqLinear_le M R v.1)

theorem kaczmarzSeqRestrictedOp_def {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (R : List (Fin m)) :
    kaczmarzSeqRestrictedOp M R =
      ((Matrix.kaczmarzSeqLinear M R).restrict
        (fun _ hv ↦ Matrix.kaczmarzSeqLinear_mem_rowSpanSubmodule M R hv)).mkContinuous 1
        (fun v ↦ by simpa [one_mul] using Matrix.norm_kaczmarzSeqLinear_le M R v.1) :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqRestrictedOp_apply {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (R : List (Fin m)) (v : ↥(Matrix.rowSpanSubmodule M R)) :
    ((kaczmarzSeqRestrictedOp M R v : ↥(Matrix.rowSpanSubmodule M R)) :
        EuclideanSpace ℝ (Fin d)) =
      Matrix.kaczmarzSeqLinear M R v.1 :=
  rfl

/-- **Bounded operator norms of Kaczmarz sequences**: for any `M : Matrix (Fin m) (Fin d) ℝ`
with nonzero rows and `b : Fin m → ℝ`, there exist constants `c r ∈ (0, 1)` and `B r ≥ 0`
(`1 ≤ r ≤ d`) such that every nonempty row sequence `R` yields the affine representation
`v ↦ T_R v + v_R` with `1 ≤ r ≤ d`, `‖v_R‖ ≤ B r`, and restricted `ℓ²` operator norm
`‖kaczmarzSeqRestrictedOp M R‖ ≤ c r`, where
`r = Module.finrank ℝ (Matrix.rowSpanSubmodule M R)`. -/
theorem bdd_op_norms_kaczmarz_seq {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b : Fin m → ℝ) :
    ∃ (c : ℕ → ℝ) (B : ℕ → ℝ),
      (∀ r : ℕ, 1 ≤ r → r ≤ d → c r ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ B r) ∧
        ∀ (R : List (Fin m)), R ≠ [] →
          let r := Module.finrank ℝ (Matrix.rowSpanSubmodule M R)
          1 ≤ r ∧ r ≤ d ∧
            (∀ v : EuclideanSpace ℝ (Fin d),
              Matrix.kaczmarzSeqApply M b R v =
                Matrix.kaczmarzSeqLinear M R v + Matrix.kaczmarzSeqOffset M b R) ∧
            ‖Matrix.kaczmarzSeqOffset M b R‖ ≤ B r ∧
            ‖kaczmarzSeqRestrictedOp M R‖ ≤ c r := by
  obtain ⟨c, B, hcb, hR⟩ := Matrix.exists_kaczmarzSeq_contraction_bounds M hM b
  refine ⟨c, B, fun r hr1 hrd ↦ hcb r hr1 (by simpa using hrd), fun R hRne ↦ ?_⟩
  obtain ⟨hr1, hrd, hOff, hLin⟩ := hR R hRne
  have hrd' : Module.finrank ℝ (Matrix.rowSpanSubmodule M R) ≤ d := by simpa using hrd
  have hc_pos : 0 ≤ c (Module.finrank ℝ (Matrix.rowSpanSubmodule M R)) :=
    (hcb _ hr1 hrd).1.1.le
  refine ⟨hr1, hrd', fun v ↦ Matrix.kaczmarzSeqApply_eq_add M b R v, hOff, ?_⟩
  rw [ContinuousLinearMap.opNorm_le_iff hc_pos]
  intro v
  exact hLin v.1 v.2

end BoundedOpNorms

/-! ### 2. Filtration Uniform-Lower-Bound Zero–One Lemma -/

section FiltrationZeroOne

private lemma ae_of_forall_piLE_lower_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ] {E : Set (ℕ → α)} (hE : MeasurableSet E)
    {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hbound : ∀ (t : ℕ) {A : Set (ℕ → α)},
      MeasurableSet[Filtration.piLE t] A → p₀ * μ.real A ≤ μ.real (A ∩ E)) :
    ∀ᵐ ω ∂μ, ω ∈ E := by
  let F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) := Filtration.piLE
  let C : Set (Set (ℕ → α)) := {A | ∃ t : ℕ, MeasurableSet[F t] A}
  have hC_ring : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty _ (F 0)⟩, ?_, ?_⟩
    · rintro A B ⟨t₁, hA⟩ ⟨t₂, hB⟩
      refine ⟨max t₁ t₂, @MeasurableSet.union _ (F (max t₁ t₂)) _ _
        (F.mono (le_max_left t₁ t₂) _ hA) (F.mono (le_max_right t₁ t₂) _ hB)⟩
    · rintro A B ⟨t₁, hA⟩ ⟨t₂, hB⟩
      refine ⟨max t₁ t₂, @MeasurableSet.diff _ (F (max t₁ t₂)) _ _
        (F.mono (le_max_left t₁ t₂) _ hA) (F.mono (le_max_right t₁ t₂) _ hB)⟩
  have hgen : (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A ⟨t, hA⟩ ↦ Filtration.le F t _ hA)
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, S, hS, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨n, (Filtration.adapted_piLE n) hS⟩
  have h'C : ∃ D : Set (Set (ℕ → α)), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, fun A hA ↦ by
      rcases hA with rfl
      exact ⟨0, @MeasurableSet.univ _ (F 0)⟩, by simp⟩
  rw [ae_iff]
  by_contra hne
  have hpos : 0 < μ Eᶜ := pos_iff_ne_zero.mpr hne
  have hq_pos : 0 < μ.real Eᶜ := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ Eᶜ)
  let q : ℝ := μ.real Eᶜ
  let δ : ℝ := p₀ * q / (2 * (1 + p₀))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨A, ⟨t, hAt⟩, hsymm⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring h'C hgen hE.compl
      (ENNReal.ofReal_pos.mpr hδ_pos)
  have hsymm_real : μ.real (A ∆ Eᶜ) < δ := by
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsymm
    simpa [measureReal_def, ENNReal.toReal_ofReal hδ_pos.le] using hlt
  have hA_inter_sub : A ∩ E ⊆ A ∆ Eᶜ := fun ω ⟨hωA, hωE⟩ ↦
    Or.inl ⟨hωA, fun h ↦ h hωE⟩
  have hA_inter_lt : μ.real (A ∩ E) < δ :=
    (measureReal_mono hA_inter_sub (measure_ne_top μ _)).trans_lt hsymm_real
  have hcompl_sub : Eᶜ ⊆ A ∪ (A ∆ Eᶜ) := fun ω hωE ↦ by
    by_cases hωA : ω ∈ A
    · exact Or.inl hωA
    · exact Or.inr (Or.inr ⟨hωE, hωA⟩)
  have hq_lt : q < μ.real A + δ := by
    have h1 : q ≤ μ.real (A ∪ (A ∆ Eᶜ)) :=
      measureReal_mono hcompl_sub (measure_ne_top μ _)
    have h2 : μ.real (A ∪ (A ∆ Eᶜ)) ≤ μ.real A + μ.real (A ∆ Eᶜ) :=
      measureReal_union_le A (A ∆ Eᶜ)
    linarith
  have hlb := hbound t hAt
  have hp_mul : p₀ * q < (1 + p₀) * δ := by nlinarith
  have heq_rhs : (1 + p₀) * δ = p₀ * q / 2 := by
    dsimp only [δ]
    have hne1 : 1 + p₀ ≠ 0 := by linarith
    field_simp [hne1]
  rw [heq_rhs] at hp_mul
  linarith [mul_pos hp₀ hq_pos]

end FiltrationZeroOne

/-! ### 3. Theorem 2: Almost Sure Convergence of MRK -/

section AlmostSureConvergence

variable {n d m : ℕ}

private lemma measurableSet_mrkConvEvent (x_star : MRKState n d) :
    MeasurableSet {ω : ℕ → MRKState n d |
      ∃ σ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))} := by
  let E_conv : Set (ℕ → MRKState n d) :=
    {ω | ∃ τ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ τ))}
  have hset : E_conv = ⋃ τ : Equiv.Perm (Fin (n + 1)), ⋂ i : Fin (n + 1),
      ⋂ q : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
        {ω : ℕ → MRKState n d | ‖ω k i - x_star (τ i)‖ < (q + 1 : ℝ)⁻¹} := by
    ext ω
    simp only [E_conv, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    simp_rw [tendsto_pi_nhds, Metric.tendsto_atTop, dist_eq_norm]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨τ, fun i q ↦ ?_⟩
      obtain ⟨N, hN⟩ := hτ i ((q + 1 : ℝ)⁻¹) (by positivity)
      exact ⟨N, hN⟩
    · rintro ⟨τ, hτ⟩
      refine ⟨τ, fun i ε hε ↦ ?_⟩
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hτ i q
      exact ⟨N, fun k hk ↦ (hN k hk).trans (by simpa [one_div] using hq)⟩
  change MeasurableSet E_conv
  rw [hset]
  exact MeasurableSet.iUnion fun τ ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun q ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        let hmeas_ki : Measurable (fun ω : ℕ → MRKState n d ↦ ω k i) :=
          (measurable_pi_apply i).comp (measurable_pi_apply k)
        measurableSet_lt (hmeas_ki.sub measurable_const).norm measurable_const

private lemma preimage_shift_iterate_mrkConvEvent (x_star : MRKState n d) (t : ℕ) :
    (shift (MRKState n d))^[t] ⁻¹'
        {ω : ℕ → MRKState n d |
          ∃ σ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))} =
      {ω : ℕ → MRKState n d |
        ∃ σ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine exists_congr fun σ ↦ ?_
  have hfun : (fun k : ℕ ↦ ((shift (MRKState n d))^[t] ω) k) = fun k ↦ ω (k + t) := by
    ext k
    simp [shift_iterate_apply]
  rw [hfun]
  exact tendsto_add_atTop_iff_nat t

private lemma mrkPathLaw_real_convEvent_step_le {M : Matrix (Fin m) (Fin d) ℝ}
    (b_vec : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x_star x : MRKState n d) (ℓ : Fin m) (t : Fin (n + 1)) :
    let x' := mrkUpdate M b_vec x ℓ (mrkSelectMin M b_vec x ℓ) t
    let E_conv : Set (ℕ → MRKState n d) :=
      {ω | ∃ σ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))}
    (D ℓ).toReal * (r / (n + 1 : ℝ)) * (mrkPathLaw M b_vec D r hr0 hr1 x').real E_conv ≤
      (mrkPathLaw M b_vec D r hr0 hr1 x).real E_conv := by
  intro x' E_conv
  set κ := mrkKernel (n := n) M b_vec D r hr0 hr1
  have hE_meas : MeasurableSet E_conv := measurableSet_mrkConvEvent x_star
  have hshift_eq :
      (mrkPathLaw M b_vec D r hr0 hr1 x) E_conv =
        ((mrkPathLaw M b_vec D r hr0 hr1 x).map (shift (MRKState n d))^[1]) E_conv := by
    rw [Measure.map_apply (measurable_shift_iterate 1) hE_meas,
      preimage_shift_iterate_mrkConvEvent]
  have hlaw_shift :
      (mrkPathLaw M b_vec D r hr0 hr1 x).map (shift (MRKState n d))^[1] =
        κ.markovChainKernel ∘ₘ (κ x) := by
    rw [mrkPathLaw_def, Measure.markovChainLaw_map_shift_iterate, pow_one,
      Measure.dirac_bind κ.measurable, Measure.markovChainLaw_eq_comp]
  have hbind :
      (κ.markovChainKernel ∘ₘ (κ x)) E_conv =
        ∫⁻ y, (mrkPathLaw M b_vec D r hr0 hr1 y) E_conv ∂(κ x) := by
    rw [Measure.bind_apply hE_meas κ.markovChainKernel.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.markovChainKernel_apply, mrkPathLaw_def]
  have hsingleton_le :
      κ x {x'} * (mrkPathLaw M b_vec D r hr0 hr1 x') E_conv ≤
        ∫⁻ y, (mrkPathLaw M b_vec D r hr0 hr1 y) E_conv ∂(κ x) := by
    have hmeas_f : Measurable fun y : MRKState n d ↦ (mrkPathLaw M b_vec D r hr0 hr1 y) E_conv := by
      have h_eq : (fun y : MRKState n d ↦ (mrkPathLaw M b_vec D r hr0 hr1 y) E_conv) =
          fun y ↦ κ.markovChainKernel y E_conv := by
        funext y
        rw [Kernel.markovChainKernel_apply, mrkPathLaw_def]
      rw [h_eq]
      exact κ.markovChainKernel.measurable_coe hE_meas
    calc κ x {x'} * (mrkPathLaw M b_vec D r hr0 hr1 x') E_conv
        = ∫⁻ y in ({x'} : Set (MRKState n d)),
            (mrkPathLaw M b_vec D r hr0 hr1 y) E_conv ∂(κ x) := by
          rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' x' hmeas_f,
            smul_eq_mul]
      _ ≤ ∫⁻ y, (mrkPathLaw M b_vec D r hr0 hr1 y) E_conv ∂(κ x) :=
          setLIntegral_le_lintegral {x'} _
  have hw_le :
      D ℓ * swapChoicePMF r hr0 hr1 (mrkSelectMin M b_vec x ℓ) t ≤ κ x {x'} := by
    dsimp only [κ]
    rw [mrkKernel_eq_sum, Measure.sum_apply _ (measurableSet_singleton x'), tsum_fintype]
    have hsingle := Finset.single_le_sum
      (f := fun p : Fin m × Fin (n + 1) ↦
        ((D p.1 * swapChoicePMF r hr0 hr1 (mrkSelectMin M b_vec x p.1) p.2) •
          Measure.dirac (mrkUpdate M b_vec x p.1 (mrkSelectMin M b_vec x p.1) p.2)) {x'})
      (fun _ _ ↦ bot_le) (Finset.mem_univ (ℓ, t))
    simpa [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x'), x']
      using hsingle
  have hswap_le :
      ENNReal.ofReal ((D ℓ).toReal * (r / (n + 1 : ℝ))) ≤
        D ℓ * swapChoicePMF r hr0 hr1 (mrkSelectMin M b_vec x ℓ) t := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (D.apply_ne_top ℓ)]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [← ENNReal.ofReal_toReal ((swapChoicePMF r hr0 hr1 _).apply_ne_top t)]
    exact ENNReal.ofReal_le_ofReal (swapChoicePMF_toReal_ge r hr0 hr1 _ t)
  have hmeas_le :
      ENNReal.ofReal ((D ℓ).toReal * (r / (n + 1 : ℝ))) *
          (mrkPathLaw M b_vec D r hr0 hr1 x') E_conv ≤
        (mrkPathLaw M b_vec D r hr0 hr1 x) E_conv := by
    rw [hshift_eq, hlaw_shift, hbind]
    exact (mul_le_mul_of_nonneg_right (hswap_le.trans hw_le) bot_le).trans hsingleton_le
  have hreal := ENNReal.toReal_mono
    (measure_ne_top (mrkPathLaw M b_vec D r hr0 hr1 x) E_conv) hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg ENNReal.toReal_nonneg (div_nonneg hr0 (by positivity)))] at hreal
  exact hreal

private lemma mrkSqError_update_add_le {M : Matrix (Fin m) (Fin d) ℝ} {b_vec : Fin m → ℝ}
    {x x_star : MRKState n d} {ℓ : Fin m} (hM : M ℓ ≠ 0) {t : Fin (n + 1)}
    (ht : IsInClass M b_vec x_star ℓ t) :
    let s := mrkSelectMin M b_vec x ℓ
    let x' := mrkUpdate M b_vec x ℓ s t
    mrkSqError x_star x' + mrkResidual M b_vec x ℓ s ^ 2 ≤ mrkSqError x_star x := by
  intro s x'
  simp only [mrkSqError_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ ‖x' j - x_star j‖ ^ 2) (Finset.mem_univ t)
  have hsplit0 := Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ ‖x j - x_star j‖ ^ 2) (Finset.mem_univ t)
  have hrest :
      ∑ j ∈ Finset.univ.erase t, ‖x' j - x_star j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase t, ‖x j - x_star j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [x']
    rw [mrkUpdate_apply_ne M b_vec x ℓ s t j (Finset.ne_of_mem_erase hj)]
  have hstep := norm_sq_mrkUpdate_add_residual_sq_le hM (mrkSelectMin_spec M b_vec x ℓ t) ht
  change ‖x' t - x_star t‖ ^ 2 + mrkResidual M b_vec x ℓ s ^ 2 ≤ ‖x t - x_star t‖ ^ 2 at hstep
  linarith

private lemma exists_permNonBasin_min_stepNorm {n d m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin d) ℝ} (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b_vec : Fin m → ℝ)
    {x_star : MRKState n d} (huniq : IsUniqueUpToRelabeling M b_vec x_star)
    (D_bd : ℝ) {ε_basin : ℝ} (hε_basin : 0 < ε_basin) :
    ∃ c_min : ℝ, 0 < c_min ∧
      ∀ x ∈ {x : MRKState n d |
          (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) ∧ ε_basin ≤ mrkPermSqError x_star x},
        c_min ≤ mrkMinStepNorm M b_vec x := by
  let ballBox : Set (MRKState n d) := {x | ∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd}
  have hball_eq : ballBox = Set.univ.pi fun _ : Fin (n + 1) ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D_bd := by
    ext x
    simp [ballBox, Metric.mem_closedBall, dist_zero_right]
  have hball_comp : IsCompact ballBox := by
    rw [hball_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 D_bd
  let C_perm : Set (MRKState n d) :=
    {x | (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) ∧ ε_basin ≤ mrkPermSqError x_star x}
  have hC_comp : IsCompact C_perm :=
    hball_comp.inter_right (isClosed_le continuous_const (continuous_mrkPermSqError x_star))
  by_cases hC_ne : C_perm.Nonempty
  · obtain ⟨x_min, hx_mem, hx_min⟩ :=
      hC_comp.exists_isMinOn hC_ne (continuous_mrkMinStepNorm M b_vec).continuousOn
    refine ⟨mrkMinStepNorm M b_vec x_min, ?_, fun x hx ↦ hx_min hx⟩
    refine lt_of_le_of_ne (mrkMinStepNorm_nonneg M b_vec x_min) ?_
    intro hzero
    obtain ⟨σ, hσ⟩ := exists_perm_of_mrkMinStepNorm_eq_zero hm hM huniq hzero.symm
    have hperm0 : mrkPermSqError x_star x_min = 0 := by
      refine le_antisymm ?_ (mrkPermSqError_nonneg x_star x_min)
      calc mrkPermSqError x_star x_min
          ≤ mrkSqError (x_star ∘ σ) x_min := mrkPermSqError_le x_star x_min σ
        _ = 0 := by rw [hσ, mrkSqError_self]
    have hx_ge : ε_basin ≤ mrkPermSqError x_star x_min := hx_mem.2
    linarith
  · exact ⟨1, one_pos, fun x hx ↦ absurd ⟨x, hx⟩ hC_ne⟩

private lemma mrkPathLaw_perm_convEvent_prob_step_ind {n d m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin d) ℝ} (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b_vec : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) {x_star x₀ : MRKState n d}
    (hcons : IsConsistentMultiSystem M b_vec x_star) {D_bd ε_basin c_min d_min : ℝ}
    (hc_min_pos : 0 < c_min)
    (hD_bd : ∀ y : MRKState n d, mrkReachable M b_vec x₀ y → ∀ i : Fin (n + 1), ‖y i‖ ≤ D_bd)
    (hd_min_le : ∀ ℓ : Fin m, d_min ≤ (D ℓ).toReal)
    (hd_min_pos : 0 < d_min) (hd_min_le_one : d_min ≤ 1)
    (hc_min_le : ∀ x : MRKState n d,
      (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) → ε_basin ≤ mrkPermSqError x_star x →
      c_min ≤ mrkMinStepNorm M b_vec x)
    (hbasin_x : ∀ x : MRKState n d, mrkPermSqError x_star x < ε_basin →
      (1 / 2 : ℝ) ≤ (mrkPathLaw M b_vec D r hr0.le hr1 x).real
        {ω | ∃ σ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))}) :
    ∀ (k : ℕ) (x : MRKState n d), mrkReachable M b_vec x₀ x →
      mrkSqError x_star x < ε_basin + (k : ℝ) * c_min ^ 2 →
      (1 / 2 : ℝ) * (d_min * (r / (n + 1 : ℝ))) ^ k ≤
        (mrkPathLaw M b_vec D r hr0.le hr1 x).real
          {ω | ∃ σ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))} := by
  let q : ℝ := d_min * (r / (n + 1 : ℝ))
  have hq_pos : 0 < q := mul_pos hd_min_pos (div_pos hr0 (by positivity))
  have hq_le_one : q ≤ 1 := by
    have hr_div_le : r / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul hd_min_le_one hr_div_le
      (div_nonneg hr0.le (by positivity)) zero_le_one).trans_eq (mul_one 1)
  intro k
  induction k with
  | zero =>
    intro x _ hx_err
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hx_err ⊢
    exact hbasin_x x ((mrkPermSqError_le x_star x (Equiv.refl _)).trans_lt hx_err)
  | succ k ih =>
    intro x hx_reach hx_err
    by_cases hbasin_mem : mrkPermSqError x_star x < ε_basin
    · have hhalf : (1 / 2 : ℝ) * q ^ (k + 1) ≤ 1 / 2 := by
        nlinarith [pow_le_one₀ (n := k + 1) hq_pos.le hq_le_one]
      exact hhalf.trans (hbasin_x x hbasin_mem)
    · push Not at hbasin_mem
      have hc_le : c_min ≤ mrkMinStepNorm M b_vec x :=
        hc_min_le x (hD_bd x hx_reach) hbasin_mem
      obtain ⟨ℓ, hℓ_res⟩ := exists_forall_le_mrkResidual_of_pos hm M b_vec x
      obtain ⟨t, ht_in⟩ := hcons ℓ
      let s := mrkSelectMin M b_vec x ℓ
      let x' := mrkUpdate M b_vec x ℓ s t
      have hsq_ge : c_min ^ 2 ≤ mrkResidual M b_vec x ℓ s ^ 2 :=
        pow_le_pow_left₀ hc_min_pos.le (hc_le.trans (hℓ_res s)) 2
      have herr_step := mrkSqError_update_add_le (hM ℓ) ht_in (x := x)
      have hx'_err : mrkSqError x_star x' < ε_basin + (k : ℝ) * c_min ^ 2 := by
        have hcast : ((k + 1 : ℕ) : ℝ) * c_min ^ 2 = (k : ℝ) * c_min ^ 2 + c_min ^ 2 := by
          push_cast; ring
        linarith
      have hih := ih x' (hx_reach.step ℓ t) hx'_err
      have hstep_prob := mrkPathLaw_real_convEvent_step_le (M := M) b_vec D r hr0.le hr1
        x_star x ℓ t
      have hq_le_step : q ≤ (D ℓ).toReal * (r / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hd_min_le ℓ) (div_nonneg hr0.le (by positivity))
      calc (1 / 2 : ℝ) * q ^ (k + 1)
          = q * ((1 / 2 : ℝ) * q ^ k) := by rw [pow_succ]; ring
        _ ≤ q * (mrkPathLaw M b_vec D r hr0.le hr1 x').real _ :=
            mul_le_mul_of_nonneg_left hih hq_pos.le
        _ ≤ ((D ℓ).toReal * (r / (n + 1 : ℝ))) *
              (mrkPathLaw M b_vec D r hr0.le hr1 x').real _ :=
            mul_le_mul_of_nonneg_right hq_le_step measureReal_nonneg
        _ ≤ (mrkPathLaw M b_vec D r hr0.le hr1 x).real _ := hstep_prob

/-- **Almost sure MRK convergence**: under `0 < d`, nonzero rows, full-support row sampling `D`,
`IsConsistentMultiSystem`, and `IsUniqueUpToRelabeling`, there exists `r' ∈ (0, 1)` such that
whenever `r ∈ (0, r')`, from every initial state `x₀ : MRKState n d` the MRK trajectory converges
almost surely to a relabeling `x_star ∘ σ` of the unique class solutions. -/
theorem almostSure_mrk_convergence (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b_vec : Fin m → ℝ} {D : PMF (Fin m)}
    (hD : ∀ ℓ : Fin m, 0 < D ℓ) {x_star : MRKState n d}
    (hcons : IsConsistentMultiSystem M b_vec x_star)
    (huniq : IsUniqueUpToRelabeling M b_vec x_star) :
    ∃ r', ∃ hr' : r' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : ℝ) (hr0 : 0 < r) (hr_lt : r < r'),
        let hr1 : r ≤ 1 := (hr_lt.trans hr'.2).le
        ∀ x₀ : MRKState n d,
          ∀ᵐ ω ∂(mrkPathLaw M b_vec D r hr0.le hr1 x₀),
            ∃ σ : Equiv.Perm (Fin (n + 1)),
              Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ)) := by
  classical
  have hm : 0 < m := nonempty_rows_of_isUniqueUpToRelabeling hd huniq
  obtain ⟨r', hr', hbasin⟩ := exists_mrk_perm_basin_prob hd hM hD hcons huniq
  refine ⟨r', hr', fun r hr0 hr_lt x₀ ↦ ?_⟩
  have hr1 : r ≤ 1 := (hr_lt.trans hr'.2).le
  obtain ⟨ε_basin, hε_basin, hbasin_x⟩ := hbasin r hr0.le hr_lt
  obtain ⟨D_bd, _, hD_bd⟩ := exists_norm_bound_of_mrkReachable hM b_vec x₀
  let E_conv : Set (ℕ → MRKState n d) :=
    {ω | ∃ σ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))}
  have hE_meas : MeasurableSet E_conv := measurableSet_mrkConvEvent x_star
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin m ↦ (D ℓ).toReal
  have hd_min_pos : 0 < d_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ℓ _ ↦
      ENNReal.toReal_pos (hD ℓ).ne' (D.apply_ne_top ℓ)
  have hd_min_le_one : d_min ≤ 1 := by
    have h0 : d_min ≤ (D ⟨0, hm⟩).toReal :=
      Finset.inf'_le (fun ℓ : Fin m ↦ (D ℓ).toReal) (Finset.mem_univ ⟨0, hm⟩)
    exact h0.trans ((ENNReal.toReal_mono ENNReal.one_ne_top (D.coe_le_one ⟨0, hm⟩)).trans_eq
      ENNReal.toReal_one)
  let q : ℝ := d_min * (r / (n + 1 : ℝ))
  have hq_pos : 0 < q := mul_pos hd_min_pos (div_pos hr0 (by positivity))
  obtain ⟨c_min, hc_min_pos, hc_min_le⟩ :=
    exists_permNonBasin_min_stepNorm hm hM b_vec huniq D_bd hε_basin
  have hind := mrkPathLaw_perm_convEvent_prob_step_ind hm hM b_vec D r hr0 hr1 hcons hc_min_pos
    hD_bd (fun ℓ ↦ Finset.inf'_le (fun ℓ' : Fin m ↦ (D ℓ').toReal) (Finset.mem_univ ℓ))
    hd_min_pos hd_min_le_one (fun x hbd herr ↦ hc_min_le x ⟨hbd, herr⟩) hbasin_x
  let C_x : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦ ‖x_star i‖
  let B_err : ℝ := (n + 1 : ℝ) * (D_bd + C_x) ^ 2
  have herr_reach_bound : ∀ x : MRKState n d, mrkReachable M b_vec x₀ x →
      mrkSqError x_star x ≤ B_err := fun x hx_reach ↦ by
    rw [mrkSqError_def]
    have hterm : ∀ i : Fin (n + 1), ‖x i - x_star i‖ ^ 2 ≤ (D_bd + C_x) ^ 2 := fun i ↦ by
      have htri := (norm_sub_le (x i) (x_star i)).trans (add_le_add (hD_bd x hx_reach i)
        (Finset.le_sup' (fun j ↦ ‖x_star j‖) (Finset.mem_univ i)))
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc ∑ i : Fin (n + 1), ‖x i - x_star i‖ ^ 2
        ≤ ∑ _i : Fin (n + 1), (D_bd + C_x) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = B_err := by simp [B_err]
  obtain ⟨K, hK⟩ := exists_nat_gt (B_err / c_min ^ 2)
  have hK_err : B_err < ε_basin + (K : ℝ) * c_min ^ 2 := by
    have hmul : B_err < (K : ℝ) * c_min ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc_min_pos)).mp hK
    linarith
  let p₀ : ℝ := (1 / 2 : ℝ) * q ^ K
  have hp₀_pos : 0 < p₀ := mul_pos (by norm_num) (pow_pos hq_pos K)
  have huniform : ∀ x : MRKState n d, mrkReachable M b_vec x₀ x →
      p₀ ≤ (mrkPathLaw M b_vec D r hr0.le hr1 x).real E_conv := fun x hx_reach ↦
    hind K x hx_reach ((herr_reach_bound x hx_reach).trans_lt hK_err)
  set μ := mrkPathLaw M b_vec D r hr0.le hr1 x₀
  refine ae_of_forall_piLE_lower_bound hE_meas hp₀_pos fun t A hA ↦ ?_
  have hcond := Measure.condExp_indicator_shift_iterate_markovChainLaw (Measure.dirac x₀)
    (mrkKernel M b_vec D r hr0.le hr1) t hE_meas
  rw [preimage_shift_iterate_mrkConvEvent] at hcond
  have hae_reach := ae_mrkReachable_mrkPathLaw M b_vec D r hr0.le hr1 x₀ t
  have hae_lb : ∀ᵐ ω ∂μ, p₀ ≤ μ[E_conv.indicator (1 : (ℕ → MRKState n d) → ℝ) |
      Filtration.piLE t] ω := by
    filter_upwards [hae_reach, hcond] with ω hω_reach hω_eq
    dsimp only [μ] at hω_eq ⊢
    rw [mrkPathLaw_def, hω_eq]
    exact huniform (ω t) hω_reach
  have hInt_ind : Integrable (E_conv.indicator (1 : (ℕ → MRKState n d) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hmono :
      ∫ _ω in A, p₀ ∂μ ≤
        ∫ ω in A, μ[E_conv.indicator (1 : (ℕ → MRKState n d) → ℝ) | Filtration.piLE t] ω ∂μ :=
    setIntegral_mono_ae (integrable_const p₀).integrableOn
      integrable_condExp.integrableOn hae_lb
  have hcond_int :
      ∫ ω in A, μ[E_conv.indicator (1 : (ℕ → MRKState n d) → ℝ) | Filtration.piLE t] ω ∂μ =
        ∫ ω in A, E_conv.indicator (1 : (ℕ → MRKState n d) → ℝ) ω ∂μ :=
    setIntegral_condExp (Filtration.le _ t) hInt_ind hA
  have hset_ind :
      ∫ ω in A, E_conv.indicator (1 : (ℕ → MRKState n d) → ℝ) ω ∂μ = μ.real (A ∩ E_conv) := by
    rw [setIntegral_indicator hE_meas]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have hconst_A : ∫ _ω in A, p₀ ∂μ = p₀ * μ.real A := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith

end AlmostSureConvergence

/-! ### 4. Joint Non-Degenerate Two-Class Instantiation Witness -/

section Witness

/-- Joint concrete witness verifying that the non-degenerate two-class system from
`exists_nondegenerate_mrk_system` simultaneously satisfies all hypotheses of
`bdd_op_norms_kaczmarz_seq`, `condExp_mrk_convergence`, and `almostSure_mrk_convergence`,
yielding concrete convergence thresholds `r₀, r' ∈ (0, 1)` and almost sure convergence to a
relabeled solution from every initial iterate `x₀ : MRKState 1 2`. -/
theorem almostSure_nondegenerate_witness :
    ∃ (M : Matrix (Fin 6) (Fin 2) ℝ) (b : Fin 6 → ℝ) (D : PMF (Fin 6)) (x_star : MRKState 1 2),
      x_star 0 ≠ x_star 1 ∧
        (∃ (c : ℕ → ℝ) (B : ℕ → ℝ),
          (∀ r : ℕ, 1 ≤ r → r ≤ 2 → c r ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ B r) ∧
          ∀ (R : List (Fin 6)), R ≠ [] →
            let r := Module.finrank ℝ (Matrix.rowSpanSubmodule M R)
            1 ≤ r ∧ r ≤ 2 ∧
              ‖Matrix.kaczmarzSeqOffset M b R‖ ≤ B r ∧
              ‖kaczmarzSeqRestrictedOp M R‖ ≤ c r) ∧
        (∃ r₀, ∃ hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr_lt : r < r₀),
            let hr1 : r ≤ 1 := (hr_lt.trans hr₀.2).le
            ∃ C₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ c ∈ Set.Ioo C₀ 1, ∀ δ : ℝ, 0 < δ →
              ∃ ε : ℝ, 0 < ε ∧ ∀ x₀ : MRKState 1 2, mrkSqError x_star x₀ < ε →
                let μ := mrkPathLaw M b D r hr0 hr1 x₀
                ∃ A_δ : Set (ℕ → MRKState 1 2),
                  MeasurableSet A_δ ∧ 1 - δ ≤ μ.real A_δ ∧
                    ∀ k : ℕ,
                      ∫ ω, mrkSqError x_star (ω k) ∂(μ[|A_δ]) ≤ c ^ k * mrkSqError x_star x₀) ∧
        (∃ r', ∃ hr' : r' ∈ Set.Ioo (0 : ℝ) 1,
          ∀ (r : ℝ) (hr0 : 0 < r) (hr_lt : r < r'),
            let hr1 : r ≤ 1 := (hr_lt.trans hr'.2).le
            ∀ x₀ : MRKState 1 2,
              ∀ᵐ ω ∂(mrkPathLaw M b D r hr0.le hr1 x₀),
                ∃ σ : Equiv.Perm (Fin 2), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))) := by
  obtain ⟨M, b, D, x_star, hM, hD, hcons, huniq, hne⟩ := exists_nondegenerate_mrk_system
  obtain ⟨c, B, hcb, hR⟩ := bdd_op_norms_kaczmarz_seq M hM b
  obtain ⟨r₀, hr₀, hcond⟩ := condExp_mrk_convergence (by decide) hM hD hcons huniq
  obtain ⟨r', hr', has⟩ := almostSure_mrk_convergence (by decide) hM hD hcons huniq
  refine ⟨M, b, D, x_star, hne, ⟨c, B, hcb, fun R hRne ↦ ?_⟩,
    ⟨r₀, hr₀, fun r hr0 hr_lt ↦ ?_⟩, ⟨r', hr', has⟩⟩
  · obtain ⟨hr1, hr2, _, hOff, hOp⟩ := hR R hRne
    exact ⟨hr1, hr2, hOff, hOp⟩
  · obtain ⟨C₀, hC₀, hbody⟩ := hcond r hr0 hr_lt
    refine ⟨C₀, hC₀, fun c₀ hc₀ δ hδ ↦ ?_⟩
    obtain ⟨ε, hε, hx⟩ := hbody c₀ hc₀ δ hδ
    refine ⟨ε, hε, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨A_δ, hA_meas, hA_prob, hA_bd, _⟩ := hx x₀ hx₀
    exact ⟨A_δ, hA_meas, hA_prob, hA_bd⟩

end Witness

end Papers.arxiv_2212_03962
