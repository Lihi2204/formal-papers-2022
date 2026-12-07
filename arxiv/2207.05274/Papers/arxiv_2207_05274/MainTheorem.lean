module

public import Papers.arxiv_2207_05274.DiskAutomorphismDynamics
public import Papers.arxiv_2207_05274.HardyCompositionClaimOne

/-!
# Hypercyclic and Mixing Composition Operators on $H^p(\mathbb{D})$ (`arXiv:2207.05274`)

This module formalizes Claim 2, the main characterization (**Theorem 1.1**), and concrete
non-vacuity witnesses from Zhen Rong, *Hypercyclic and mixing composition operators on $H^p$*
(`arXiv:2207.05274v2`, Section 1 & Section 2), building on the composition operator and Claim 1
density results in `Papers.arxiv_2207_05274.HardyCompositionClaimOne`:

1. **Orbital decay on $X_0(w_0)$ (`Claim 2`)**: if $\varphi \in \mathrm{Aut}(\mathbb{D})$ fixes
   $w_0 \in \mathbb{T}$ and satisfies $\varphi^n(z) \to w_0$ for all
   $z \in \mathbb{T} \setminus \{w_1\}$, then $(C_\varphi)^n f \to 0$ in $H^p(\mathbb{D})$ for
   every $f \in X_0(w_0)$ (`tendsto_compOpOfUnitDiscAut_pow_zero_of_mem`).
2. **Main characterization (`Theorem 1.1`)**: for every `1 ≤ p < ∞` and
   `φ : TauCeti.unitDiscAut`, the following are equivalent (`compositionOperator_hypercyclic_tfae`):
   - (1) $C_\varphi$ is hypercyclic on $H^p(\mathbb{D})$;
   - (2) $C_\varphi$ is topologically mixing on $H^p(\mathbb{D})$;
   - (3) $\varphi$ has no fixed point in $\mathbb{D}$.
3. **Non-vacuity witnesses**: concrete hyperbolic (`hyperbolicHalfAut`) and identity (`1`)
   automorphisms illustrating both branches of Theorem 1.1 for every `1 ≤ p < ∞`.

## Main declarations

* `Papers.arxiv_2207_05274.tendsto_compOpOfUnitDiscAut_pow_zero_of_mem`: convergence
  `(compOpOfUnitDiscAut p φ ^ n) f → 0` for `f ∈ analyticNhdClosedDiskVanishingAt p w₀`
  (**Claim 2**).
* `Papers.arxiv_2207_05274.compositionOperator_hypercyclic_tfae`: equivalence of hypercyclicity,
  topological mixing, and absence of interior fixed points (**Theorem 1.1**).
* `Papers.arxiv_2207_05274.compositionOperator_isHypercyclic_iff_no_fixedPt`,
  `Papers.arxiv_2207_05274.compositionOperator_isTopologicallyMixing_iff_no_fixedPt`:
  explicit pairwise equivalences `(1) ↔ (3)` and `(2) ↔ (3)`.
* `Papers.arxiv_2207_05274.hyperbolicHalfAut_compOp_isHypercyclic_and_mixing`,
  `Papers.arxiv_2207_05274.idAut_compOp_not_isHypercyclic`:
  unconditional non-vacuity witnesses on `Complex.DiskHardySpace p` for every `1 ≤ p < ∞`.

## Source correspondence

In `main.tex`:
* Theorem 1.1 (lines 354–362) & proof (lines 566–625): `compositionOperator_hypercyclic_tfae`.
* Claim 2 (lines 615–620): `tendsto_compOpOfUnitDiscAut_pow_zero_of_mem`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_05274

/-! ### 4. Claim 2: Orbital Decay on $X_0(w_0)$ -/

section Claim2

/-- **Claim 2** (lines 615–620 of `arXiv:2207.05274`): if `φ : TauCeti.unitDiscAut` satisfies
`(TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z → w₀` for every `‖z‖ = 1, z ≠ w₁`
(with `‖w₀‖ = 1`), then `(compOpOfUnitDiscAut p φ ^ n) f → 0` in `Complex.DiskHardySpace p` for
every `f ∈ analyticNhdClosedDiskVanishingAt p w₀`. -/
theorem tendsto_compOpOfUnitDiscAut_pow_zero_of_mem (p : ℝ) [Fact (1 ≤ p)]
    {φ : TauCeti.unitDiscAut} {w₀ w₁ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (horbit : ∀ z : ℂ, ‖z‖ = 1 → z ≠ w₁ →
      Tendsto (fun n : ℕ ↦ (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z) atTop (𝓝 w₀))
    {f : Complex.DiskHardySpace p} (hf : f ∈ analyticNhdClosedDiskVanishingAt p w₀) :
    Tendsto (fun n : ℕ ↦ (compOpOfUnitDiscAut p φ ^ n) f) atTop (nhds 0) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  obtain ⟨U, F, hU_open, hU_sub, hF_diff, hF_eq, hF_w₀⟩ := hf
  have hφ_iter_maps_cl : ∀ n : ℕ,
      MapsTo ((TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n]) (Metric.closedBall (0 : ℂ) 1)
        (Metric.closedBall (0 : ℂ) 1) := by
    intro n z hz
    induction n with
    | zero => exact hz
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_closedBall φ ih
  have hφ_iter_cont : ∀ n : ℕ,
      ContinuousOn ((TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n])
        (Metric.closedBall (0 : ℂ) 1) := by
    intro n
    induction n with
    | zero => exact continuousOn_id
    | succ n ih =>
        rw [Function.iterate_succ']
        exact (TauCeti.unitDiscAut.continuousOn_unitDiscAutFormula_closedBall φ).comp ih
          (hφ_iter_maps_cl n)
  -- Uniform bound `‖F ζ‖ ≤ M` on compact `closedBall 0 1`
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hF_diff.continuousOn.mono hU_sub)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  -- Formula `‖(C_φ)^n f‖^p = ∫ θ, ‖F(φ^[n](e^{2πiθ}))‖^p dθ` (Prop 2.7)
  have hnorm_rpow : ∀ n : ℕ,
      ‖(compOpOfUnitDiscAut p φ ^ n) f‖ ^ p =
        ∫ θ, ‖F ((TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] (circleChar θ))‖ ^ p
          ∂unitCircleMeasure := by
    intro n
    refine norm_rpow_eq_integral_circle_of_continuousOn p ((compOpOfUnitDiscAut p φ ^ n) f)
      (g := F ∘ (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n]) ?_ ?_
    · exact (hF_diff.continuousOn.mono hU_sub).comp (hφ_iter_cont n) (hφ_iter_maps_cl n)
    · intro z hz
      rw [compOpOfUnitDiscAut_pow_apply_of_mem p φ n f hz, Function.comp_apply]
      have hiter_ball :
          (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z ∈ Metric.ball (0 : ℂ) 1 := by
        induction n with
        | zero => exact hz
        | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball φ ihk
      exact hF_eq _ hiter_ball
  -- Dominated convergence on `unitCircleMeasure` (`circleChar θ = w₁` for at most one `θ`)
  have hae_lim : ∀ᵐ θ : AddCircle (1 : ℝ) ∂unitCircleMeasure,
      Tendsto (fun n : ℕ ↦
        ‖F ((TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] (circleChar θ))‖ ^ p) atTop (𝓝 0) := by
    have hinj : Function.Injective (circleChar : AddCircle (1 : ℝ) → ℂ) := by
      intro θ₁ θ₂ h
      rw [circleChar_def, fourier_apply, one_zsmul, circleChar_def, fourier_apply, one_zsmul] at h
      exact AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) (Subtype.ext h)
    have hmeas0 : unitCircleMeasure {θ : AddCircle (1 : ℝ) | circleChar θ = w₁} = 0 := by
      by_cases hex : ∃ θ₁ : AddCircle (1 : ℝ), circleChar θ₁ = w₁
      · obtain ⟨θ₁, rfl⟩ := hex
        have hset : {θ : AddCircle (1 : ℝ) | circleChar θ = circleChar θ₁} = {θ₁} := by
          ext θ
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact hinj.eq_iff
        rw [hset]
        have h_int : ∫ θ : AddCircle (1 : ℝ),
            ({θ₁} : Set (AddCircle (1 : ℝ))).indicator (fun _ ↦ (1 : ℝ)) θ
              ∂unitCircleMeasure = 0 := by
          rw [unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
            ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
          simp only [inv_one, one_smul]
          have hae_zero : ∀ᵐ x : ℝ ∂volume,
              ({θ₁} : Set (AddCircle (1 : ℝ))).indicator (fun _ ↦ (1 : ℝ))
                (x : AddCircle (1 : ℝ)) = 0 := by
            have hcnt :
                {x : ℝ | (x : AddCircle (1 : ℝ)) ∈ ({θ₁} : Set (AddCircle (1 : ℝ)))}.Countable := by
              obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
              have hsub : {x : ℝ | (x : AddCircle (1 : ℝ)) ∈ ({(x₀ : AddCircle (1 : ℝ))} :
                  Set (AddCircle (1 : ℝ)))} ⊆
                  Set.range (fun k : ℤ ↦ x₀ + (k : ℝ)) := by
                intro x hx
                simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
                  QuotientAddGroup.eq, neg_add_eq_sub, AddSubgroup.mem_zmultiples_iff,
                  zsmul_eq_mul, mul_one] at hx
                rcases hx with ⟨k, hk⟩
                refine ⟨-k, ?_⟩
                push_cast
                linarith
              exact (Set.countable_range _).mono hsub
            filter_upwards [hcnt.ae_notMem volume] with x hx
            exact Set.indicator_of_notMem hx _
          rw [intervalIntegral.integral_congr_ae (hae_zero.mono fun _ hx _ ↦ hx),
            intervalIntegral.integral_zero]
        rw [integral_indicator (measurableSet_singleton θ₁), setIntegral_const,
          measureReal_def, smul_eq_mul, mul_one] at h_int
        exact (ENNReal.toReal_eq_zero_iff _).mp h_int |>.resolve_right
          (measure_ne_top unitCircleMeasure {θ₁})
      · push Not at hex
        have hemp : {θ : AddCircle (1 : ℝ) | circleChar θ = w₁} = ∅ :=
          Set.eq_empty_of_forall_notMem hex
        rw [hemp, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hmeas0] with θ hθ_ne
    have hne_w₁ : circleChar θ ≠ w₁ := hθ_ne
    have hlim_z := horbit (circleChar θ) (norm_circleChar θ) hne_w₁
    have hw₀_mem : w₀ ∈ U := hU_sub (by simp [hw₀])
    have hF_cont_w₀ : ContinuousAt F w₀ :=
      (hF_diff.differentiableAt (hU_open.mem_nhds hw₀_mem)).continuousAt
    have hlim_F : Tendsto
        (fun n : ℕ ↦ ‖F ((TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] (circleChar θ))‖ ^ p)
        atTop (𝓝 (‖F w₀‖ ^ p)) :=
      ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((continuous_norm.tendsto _).comp (hF_cont_w₀.tendsto.comp hlim_z))
    rwa [hF_w₀, norm_zero, Real.zero_rpow hp0.ne'] at hlim_F
  have hint_lim : Tendsto (fun n : ℕ ↦ ‖(compOpOfUnitDiscAut p φ ^ n) f‖ ^ p) atTop (𝓝 0) := by
    simp_rw [hnorm_rpow]
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : AddCircle (1 : ℝ) ↦ M ^ p)
      (F := fun n θ ↦ ‖F ((TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] (circleChar θ))‖ ^ p)
      (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (((hF_diff.continuousOn.mono hU_sub).comp (hφ_iter_cont n)
        (hφ_iter_maps_cl n)).comp_continuous continuous_circleChar
        fun θ ↦ by rw [mem_closedBall_zero_iff, norm_circleChar]).norm.rpow_const
        (fun _ ↦ Or.inr hp0.le) |>.aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (hM _ (hφ_iter_maps_cl n (by rw [mem_closedBall_zero_iff, norm_circleChar]))) hp0.le)
      hae_lim
    simpa only [integral_zero] using hdom
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hcomp := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).tendsto 0).comp
    hint_lim
  simpa only [Function.comp_def, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] using hcomp

end Claim2

/-! ### 5. Main Result: Theorem 1.1 -/

section MainTheorem

/-- **Theorem 1.1** (lines 355–366 and 566–625 of `arXiv:2207.05274`): for every `1 ≤ p < ∞`
and every biholomorphic automorphism `φ : TauCeti.unitDiscAut` of the open unit disc $\mathbb{D}$,
the following three statements are equivalent:
1. $C_\varphi$ is hypercyclic on $H^p(\mathbb{D})$;
2. $C_\varphi$ is topologically mixing on $H^p(\mathbb{D})$;
3. $\varphi$ has no fixed point in $\mathbb{D}$. -/
theorem compositionOperator_hypercyclic_tfae (p : ℝ) [Fact (1 ≤ p)] (φ : TauCeti.unitDiscAut) :
    List.TFAE
      [ Dynamics.IsHypercyclic (compOpOfUnitDiscAut p φ),
        Dynamics.IsTopologicallyMixing (⇑(compOpOfUnitDiscAut p φ)),
        ∀ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a ≠ a ] := by
  tfae_have 2 → 1 := by
    intro hmix
    have _ : TopologicalSpace.SeparableSpace (Complex.DiskHardySpace p) :=
      separableSpace_diskHardySpace p
    have _ : SecondCountableTopology (Complex.DiskHardySpace p) :=
      UniformSpace.secondCountable_of_separable (Complex.DiskHardySpace p)
    exact (Dynamics.isHypercyclic_iff_isTopologicallyTransitive
      (compOpOfUnitDiscAut p φ)).mpr hmix.isTopologicallyTransitive
  tfae_have 1 → 3 := by
    intro hhyper a hfix
    obtain ⟨f, hf_hc⟩ := Dynamics.isHypercyclic_iff.mp hhyper
    have hdense : Dense (Set.range (fun n : ℕ ↦ (compOpOfUnitDiscAut p φ ^ n) f)) :=
      Dynamics.isHypercyclicVector_iff.mp hf_hc
    have ha_ball : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using a.norm_lt_one
    have hiter_a : ∀ n : ℕ,
        (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] (a : ℂ) = (a : ℂ) := by
      intro n
      induction n with
      | zero => rfl
      | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm,
            TauCeti.unitDiscAut.unitDiscAutFormula_eqOn_unitDisc φ a, hfix]
    let g : Complex.DiskHardySpace p :=
      (f (a : ℂ) + 1) • Complex.DiskHardySpace.monomial p 0
    have hg_ne : g (a : ℂ) ≠ f (a : ℂ) := by
      dsimp only [g]
      rw [Complex.DiskHardySpace.smul_apply,
        Complex.DiskHardySpace.monomial_apply_of_mem 0 ha_ball, pow_zero, mul_one]
      exact add_ne_left.mpr one_ne_zero
    have heval_cont : Continuous (fun u : Complex.DiskHardySpace p ↦ u (a : ℂ)) :=
      continuous_pointEval p ha_ball
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hdense g)
    have hu_eval : Tendsto (fun k : ℕ ↦ (u k) (a : ℂ)) atTop (𝓝 (g (a : ℂ))) :=
      (heval_cont.tendsto g).comp hu_lim
    have hu_const : (fun k : ℕ ↦ (u k) (a : ℂ)) = fun _ : ℕ ↦ f (a : ℂ) := by
      funext k
      rcases hu_mem k with ⟨n, hnk⟩
      rw [← hnk, compOpOfUnitDiscAut_pow_apply_of_mem p φ n f ha_ball, hiter_a n]
    rw [hu_const] at hu_eval
    exact hg_ne (tendsto_nhds_unique hu_eval tendsto_const_nhds)
  tfae_have 3 → 2 := by
    intro hno_fix
    obtain ⟨w₀, w₁, hw₀, hw₁, _, hfix₁, hfwd, hbwd⟩ :=
      exists_boundary_fixedPts_and_orbit_limits_of_no_disc_fixedPt hno_fix
    let X₀ : Set (Complex.DiskHardySpace p) :=
      (analyticNhdClosedDiskVanishingAt p w₀ : Submodule ℂ (Complex.DiskHardySpace p))
    let Y₀ : Set (Complex.DiskHardySpace p) :=
      (analyticNhdClosedDiskVanishingAt p w₁ : Submodule ℂ (Complex.DiskHardySpace p))
    have hX₀_dense : Dense X₀ := dense_analyticNhdClosedDiskVanishingAt p hw₀
    have hY₀_dense : Dense Y₀ := dense_analyticNhdClosedDiskVanishingAt p hw₁
    have hfix₁_inv : TauCeti.unitDiscAut.unitDiscAutFormula φ⁻¹ w₁ = w₁ := by
      have hinv := TauCeti.unitDiscAut.unitDiscAutFormula_inv φ
        (mem_closedBall_zero_iff.mpr hw₁.le)
      rwa [hfix₁] at hinv
    let S : Y₀ → Y₀ := fun y ↦
      ⟨compOpOfUnitDiscAut p φ⁻¹ y.1,
        compOpOfUnitDiscAut_mem_analyticNhdClosedDiskVanishingAt p hfix₁_inv y.2⟩
    have hS_iter : ∀ (n : ℕ) (y : Y₀),
        ((S^[n]) y : Complex.DiskHardySpace p) = (compOpOfUnitDiscAut p φ⁻¹ ^ n) y.1 := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
          intro y
          rw [Function.iterate_succ_apply, ih (S y), pow_succ]
          rfl
    have hT0 : ∀ x ∈ X₀,
        Tendsto (fun n : ℕ ↦ (compOpOfUnitDiscAut p φ ^ n) x) atTop (nhds 0) :=
      fun x hx ↦ tendsto_compOpOfUnitDiscAut_pow_zero_of_mem p hw₀ hfwd hx
    have hS0 : ∀ y : Y₀,
        Tendsto (fun n : ℕ ↦ ((S^[n]) y : Complex.DiskHardySpace p)) atTop (nhds 0) := by
      intro y
      simp_rw [hS_iter]
      exact tendsto_compOpOfUnitDiscAut_pow_zero_of_mem p hw₁ hbwd y.2
    have hTS : ∀ y : Y₀, (compOpOfUnitDiscAut p φ) (S y) = y :=
      fun y ↦ compOpOfUnitDiscAut_comp_inv p φ y.1
    exact kitai_criterion_mixing hX₀_dense hY₀_dense S hT0 hS0 hTS
  tfae_finish

/-- Equivalence of hypercyclicity of `compOpOfUnitDiscAut p φ` and absence of interior fixed points
of `φ` in `Complex.UnitDisc` (`(1) ↔ (3)` of Theorem 1.1). -/
theorem compositionOperator_isHypercyclic_iff_no_fixedPt (p : ℝ) [Fact (1 ≤ p)]
    (φ : TauCeti.unitDiscAut) :
    Dynamics.IsHypercyclic (compOpOfUnitDiscAut p φ) ↔
      ∀ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a ≠ a :=
  (compositionOperator_hypercyclic_tfae p φ).out 1 3

/-- Equivalence of topological mixing of `compOpOfUnitDiscAut p φ` and absence of interior fixed
points of `φ` in `Complex.UnitDisc` (`(2) ↔ (3)` of Theorem 1.1). -/
theorem compositionOperator_isTopologicallyMixing_iff_no_fixedPt (p : ℝ) [Fact (1 ≤ p)]
    (φ : TauCeti.unitDiscAut) :
    Dynamics.IsTopologicallyMixing (⇑(compOpOfUnitDiscAut p φ)) ↔
      ∀ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a ≠ a :=
  (compositionOperator_hypercyclic_tfae p φ).out 2 3

end MainTheorem

/-! ### 6. Concrete Non-Vacuity Witnesses on $\mathrm{Aut}(\mathbb{D})$ -/

section NonVacuity

/-- The point `1 / 2` in `Complex.UnitDisc`. -/
noncomputable def halfUnitDisc : Complex.UnitDisc := ⟨1 / 2, by norm_num⟩

/-- A concrete hyperbolic disk automorphism `φ(z) = (z + 1/2) / (1 + (1/2) z)` in
`TauCeti.unitDiscAut` with fixed points `±1` on `∂𝔻` and no fixed point in `Complex.UnitDisc`. -/
noncomputable def hyperbolicHalfAut : TauCeti.unitDiscAut :=
  ⟨TauCeti.unitDiscStandardAutomorphismEquiv 1 (-halfUnitDisc),
    TauCeti.mem_unitDiscAut_iff.mpr ⟨1, -halfUnitDisc, rfl⟩⟩

theorem hyperbolicHalfAut_no_fixedPt :
    ∀ a : Complex.UnitDisc,
      (hyperbolicHalfAut : Equiv.Perm Complex.UnitDisc) a ≠ a := by
  intro a hfix
  have hval :
      (((TauCeti.unitDiscStandardAutomorphismEquiv 1 (-halfUnitDisc)) a : Complex.UnitDisc) :
        ℂ) = (a : ℂ) :=
    congrArg (fun u : Complex.UnitDisc ↦ (u : ℂ)) hfix
  have hneg_half : ((-halfUnitDisc : Complex.UnitDisc) : ℂ) = -(1 / 2 : ℂ) := rfl
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply 1 (-halfUnitDisc) a,
    hneg_half, Circle.coe_one, one_mul] at hval
  have hden : 1 - starRingEnd ℂ (-(1 / 2 : ℂ)) * (a : ℂ) ≠ 0 := by
    intro h0
    have heq : 1 = starRingEnd ℂ (-(1 / 2 : ℂ)) * (a : ℂ) := sub_eq_zero.mp h0
    have hn : (1 : ℝ) = ‖starRingEnd ℂ (-(1 / 2 : ℂ)) * (a : ℂ)‖ := by
      simpa using congrArg norm heq
    rw [norm_mul, Complex.norm_conj] at hn
    have ha1 := a.norm_lt_one
    have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf] at hn
    linarith
  have hmul := (div_eq_iff hden).mp hval
  have hconj : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [map_neg, map_div₀, map_one, map_ofNat]
  rw [hconj] at hmul
  have hsq : (a : ℂ) ^ 2 = 1 := by
    linear_combination -2 * hmul
  have hn := congrArg norm hsq
  rw [norm_pow, norm_one] at hn
  have ha1 := a.norm_lt_one
  nlinarith [norm_nonneg (a : ℂ)]

/-- Non-vacuity witness for **Theorem 1.1**: for every `1 ≤ p < ∞`, the composition operator
induced by `hyperbolicHalfAut` on `Complex.DiskHardySpace p` is both hypercyclic and
topologically mixing. -/
theorem hyperbolicHalfAut_compOp_isHypercyclic_and_mixing (p : ℝ) [Fact (1 ≤ p)] :
    Dynamics.IsHypercyclic (compOpOfUnitDiscAut p hyperbolicHalfAut) ∧
      Dynamics.IsTopologicallyMixing (⇑(compOpOfUnitDiscAut p hyperbolicHalfAut)) :=
  ⟨(compositionOperator_isHypercyclic_iff_no_fixedPt p hyperbolicHalfAut).mpr
      hyperbolicHalfAut_no_fixedPt,
   (compositionOperator_isTopologicallyMixing_iff_no_fixedPt p hyperbolicHalfAut).mpr
      hyperbolicHalfAut_no_fixedPt⟩

/-- Non-hypercyclicity witness for **Theorem 1.1**: for every `1 ≤ p < ∞`, the identity
automorphism fixes `0 : Complex.UnitDisc` and hence its composition operator is not hypercyclic. -/
theorem idAut_compOp_not_isHypercyclic (p : ℝ) [Fact (1 ≤ p)] :
    ¬ Dynamics.IsHypercyclic (compOpOfUnitDiscAut p 1) := by
  rw [compositionOperator_isHypercyclic_iff_no_fixedPt]
  push Not
  exact ⟨0, by simp⟩

end NonVacuity

end Papers.arxiv_2207_05274
