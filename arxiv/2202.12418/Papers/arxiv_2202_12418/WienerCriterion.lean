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

public import Papers.arxiv_2202_12418.InnerRegularity
public import Papers.arxiv_2202_12418.KelvinTransform

/-!
# Wiener-Type Regularity Criterion and Boundary Inclusion

This module builds on `Papers.arxiv_2202_12418.InnerRegularity` and
`Papers.arxiv_2202_12418.KelvinTransform` to establish the Wiener-type criterion for inner
$\alpha$-regularity ($0 < \alpha \le 2$, $\alpha < n$) on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Zero–one law for the center atom of inner $\alpha$-harmonic measure**:
   if $y \notin A^r$, then $\varepsilon_y^A(\{y\}) = 0$.
2. **Wiener-type criterion and frontier inclusion**:
   $y \notin A^r \iff \sum_{j \in \mathbb{N}} c_\alpha(A_j) / q^{j(n - \alpha)} < \infty$ for
   $q \in (0, 1)$ and $A_j = A \cap \{x : q^{j+1} < \|x - y\| \le q^j\}$, together with
   $A_I \subseteq \partial A$.

## Main declarations
* `Papers.arxiv_2202_12418.innerHarmonicMeasure_singleton_eq_zero_of_not_isInnerRieszRegular`,
  `Papers.arxiv_2202_12418.notMem_innerRieszRegularPoints_iff_summable`,
  `Papers.arxiv_2202_12418.innerRieszIrregularPoints_subset_frontier`

## Source correspondence
* Section 3, Eq. `\label{w}` (Wiener-type criterion and $A_I \subseteq \partial A$):
  `notMem_innerRieszRegularPoints_iff_summable`, `innerRieszIrregularPoints_subset_frontier`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported InnerProductSpace

private theorem rieszPotential_volume_restrict_closedBall_lt_top {n : ℕ} {α r : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (hr : 0 < r) (y : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (volume.restrict (closedBall y r)) y < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : 0 < n := Nat.cast_pos.mp (hα0.trans hαn)
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let Sk : ℕ → Set E := fun k ↦
    {z | (1 / 2 : ℝ) ^ (k + 1) * r < ‖z - y‖ ∧ ‖z - y‖ ≤ (1 / 2 : ℝ) ^ k * r}
  have hcov : closedBall y r ⊆ {y} ∪ ⋃ k : ℕ, Sk k := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rcases eq_or_ne z y with rfl | hzy
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hpos : 0 < ‖z - y‖ / r := div_pos (norm_sub_pos_iff.mpr hzy) hr
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * r < ‖z - y‖ :=
        ⟨m, by
          rw [← lt_div_iff₀ hr]
          exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
            (Nat.lt_succ_self m)).trans hm⟩
      classical
      let k₀ := Nat.find hex
      refine mem_iUnion.mpr ⟨k₀, Nat.find_spec hex, ?_⟩
      rcases eq_or_ne k₀ 0 with hk0 | hk0
      · simpa [hk0] using hz
      · have hnot := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
        rw [show k₀ - 1 + 1 = k₀ by omega] at hnot
        exact not_lt.mp hnot
  let v1 : ℝ≥0∞ := volume (closedBall (0 : E) 1)
  have hv1_top : v1 < ⊤ := measure_closedBall_lt_top
  let C : ℝ := ((1 / 2 : ℝ) ^ (α - (n : ℝ))) * (r ^ α) * v1.toReal
  have hC_nn : 0 ≤ C := by positivity
  have hterm : ∀ k : ℕ,
      (∫⁻ z in Sk k, rieszKernel n α y z ∂volume) ≤
        ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ α) ^ k) := fun k ↦ by
    have hSk_sub : Sk k ⊆ closedBall y ((1 / 2 : ℝ) ^ k * r) := fun _ hz ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hz.2
    have hvol : volume (Sk k) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ k * r) ^ n) * v1 := by
      refine (measure_mono hSk_sub).trans_eq ?_
      have hv1_eq : v1 = volume (Metric.ball (0 : E) 1) := by
        dsimp only [v1]
        rw [Measure.addHaar_closedBall volume (0 : E) zero_lt_one.le,
          finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul]
      rw [Measure.addHaar_closedBall volume y (by positivity), finrank_euclideanSpace_fin, hv1_eq]
    have hker : ∀ z ∈ Sk k,
        rieszKernel n α y z ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1) * r) ^ (α - (n : ℝ))) :=
      fun z hz ↦ by
        have hne : y ≠ z := fun h ↦ by
          subst h; simp only [Sk, mem_ofPred_eq, sub_self, norm_zero] at hz
          linarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)) hr]
        rw [rieszKernel_of_ne hne, norm_sub_rev y z]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hz.1.le
          (sub_nonpos.mpr hαn.le))
    have hprod : (((1 / 2 : ℝ) ^ (k + 1) * r) ^ (α - (n : ℝ))) *
        (((1 / 2 : ℝ) ^ k * r) ^ n) * v1.toReal = C * ((1 / 2 : ℝ) ^ α) ^ k := by
      dsimp only [C]
      rw [Real.mul_rpow (by positivity) hr.le, mul_pow,
        ← Real.rpow_natCast (1 / 2 : ℝ) (k + 1), ← Real.rpow_natCast (1 / 2 : ℝ) k,
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (k : ℝ)) n,
        ← Real.rpow_natCast r n, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ α) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h12 : (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (α - (n : ℝ))) *
          (1 / 2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) =
          (1 / 2 : ℝ) ^ (α - (n : ℝ)) * (1 / 2 : ℝ) ^ (α * (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      have hr_eq : r ^ (α - (n : ℝ)) * r ^ (n : ℝ) = r ^ α := by
        rw [← Real.rpow_add hr, sub_add_cancel]
      calc (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (α - (n : ℝ))) * r ^ (α - (n : ℝ)) *
            ((1 / 2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) * r ^ (n : ℝ)) * v1.toReal
          = ((1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (α - (n : ℝ))) *
              (1 / 2 : ℝ) ^ ((k : ℝ) * (n : ℝ))) * (r ^ (α - (n : ℝ)) * r ^ (n : ℝ)) *
              v1.toReal := by ring
        _ = (1 / 2 : ℝ) ^ (α - (n : ℝ)) * r ^ α * v1.toReal * (1 / 2 : ℝ) ^ (α * (k : ℝ)) := by
            rw [h12, hr_eq]; ring
    calc (∫⁻ z in Sk k, rieszKernel n α y z ∂volume)
        ≤ ∫⁻ _ in Sk k, ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1) * r) ^ (α - (n : ℝ))) ∂volume :=
          setLIntegral_mono' ((measurableSet_lt measurable_const
            (continuous_id.sub continuous_const).norm.measurable).inter
            (measurableSet_le
              (continuous_id.sub continuous_const).norm.measurable measurable_const))
            hker
      _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1) * r) ^ (α - (n : ℝ))) * volume (Sk k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1) * r) ^ (α - (n : ℝ))) *
            (ENNReal.ofReal (((1 / 2 : ℝ) ^ k * r) ^ n) * v1) :=
          mul_le_mul_of_nonneg_left hvol zero_le
      _ = ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ α) ^ k) := by
          rw [← ENNReal.ofReal_toReal hv1_top.ne, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hprod]
  have hsum_geom : Summable (fun k : ℕ ↦ C * ((1 / 2 : ℝ) ^ α) ^ k) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hα0)).mul_left C
  calc rieszPotential n α (volume.restrict (closedBall y r)) y
      = ∫⁻ z in closedBall y r, rieszKernel n α y z ∂volume := by rw [rieszPotential_def]
    _ ≤ ∫⁻ z in {y} ∪ ⋃ k : ℕ, Sk k, rieszKernel n α y z ∂volume := lintegral_mono_set hcov
    _ ≤ (∫⁻ z in {y}, rieszKernel n α y z ∂volume) +
          ∫⁻ z in ⋃ k : ℕ, Sk k, rieszKernel n α y z ∂volume := lintegral_union_le _ _ _
    _ ≤ 0 + ∑' k : ℕ, ∫⁻ z in Sk k, rieszKernel n α y z ∂volume := by
        rw [setLIntegral_measure_zero _ _ (measure_singleton y)]
        exact add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ α) ^ k) := by
        rw [zero_add]; exact tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, C * ((1 / 2 : ℝ) ^ α) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC_nn (by positivity)) hsum_geom).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private theorem one_le_measure_singleton_of_rieszKernel_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (y : EuclideanSpace ℝ (Fin n))
    (hker : ∀ x : EuclideanSpace ℝ (Fin n), rieszKernel n α x y ≤ rieszPotential n α μ x) :
    1 ≤ μ {y} := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ.isLocallyFiniteMeasure
  by_contra hlt1
  push Not at hlt1
  let c : ℝ≥0∞ := μ {y}
  let ρ : Measure E := μ.restrict {y}ᶜ
  have hμ_decomp : c • Measure.dirac y + ρ = μ := by
    have h := Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton y)
    rwa [Measure.restrict_singleton] at h
  have hc_top : c ≠ ⊤ := (hlt1.trans ENNReal.one_lt_top).ne
  have h1c_pos : 0 < 1 - c := tsub_pos_of_lt hlt1
  have h1c_top : 1 - c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hρ_ge : ∀ x : E, x ≠ y → (1 - c) * rieszKernel n α x y ≤ rieszPotential n α ρ x := by
    intro x hxy
    have hker_top : rieszKernel n α x y ≠ ⊤ := (rieszKernel_lt_top_iff hαn).mpr hxy |>.ne
    have hsum : c * rieszKernel n α x y + (1 - c) * rieszKernel n α x y ≤
        c * rieszKernel n α x y + rieszPotential n α ρ x := by
      rw [← add_mul, add_tsub_cancel_of_le hlt1.le, one_mul,
        ← rieszPotential_dirac n α y x, ← rieszPotential_smul, ← rieszPotential_add,
        hμ_decomp, rieszPotential_dirac]
      exact hker x
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hc_top hker_top)).mp hsum
  let τ : Measure E := (1 - c)⁻¹ • kelvinTransform α y ρ
  have hτ_adm : IsRieszAdmissible n α τ :=
    ((hμ.restrict {y}ᶜ).kelvinTransform hα0 hαn y).smul (ENNReal.inv_ne_top.mpr h1c_pos.ne')
  have hτ_ge1 : ∀ z : E, z ≠ y → 1 ≤ rieszPotential n α τ z := by
    intro z hzy
    let x : E := sphereInversion y z
    have hxy : x ≠ y := sphereInversion_ne_center_iff.mpr hzy
    have hxz : sphereInversion y x = z := sphereInversion_involutive y z
    dsimp only [τ]
    rw [← hxz, rieszPotential_smul, rieszPotential_kelvinTransform_sphereInversion hαn hxy,
      Measure.restrict_restrict (measurableSet_singleton y).compl, inter_self]
    have hcancel1 : (1 - c)⁻¹ * (1 - c) = 1 := ENNReal.inv_mul_cancel h1c_pos.ne' h1c_top
    have hcancel2 : ‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x y = 1 := by
      have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
      rw [rieszKernel_def, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
        ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hpos, sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
    calc (1 : ℝ≥0∞) = (1 - c)⁻¹ * ((1 - c) * 1) := by rw [mul_one, hcancel1]
      _ = (1 - c)⁻¹ * (‖x - y‖ₑ ^ ((n : ℝ) - α) * ((1 - c) * rieszKernel n α x y)) := by
          congr 1; rw [mul_left_comm, hcancel2, mul_one]
      _ ≤ (1 - c)⁻¹ * (‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszPotential n α ρ x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hρ_ge x hxy) zero_le) zero_le
  have ht := tendsto_order.mp (tendsto_annulus_avg_rieszPotential_atTop hα0 hαn hτ_adm)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (ht.2 (1 / 2 : ℝ≥0∞) (by norm_num))
  let R : ℝ := max R₀ (2 * ‖y‖ + 2)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let SR : Set E := {z | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hSR_meas : MeasurableSet SR :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hn_pos : 0 < n := Nat.cast_pos.mp (hα0.trans hαn)
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let eR : E := EuclideanSpace.single ⟨0, hn_pos⟩ (3 * R / 4 : ℝ)
  have hball_SR : ball eR (R / 8) ⊆ SR := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have heR : ‖eR‖ = 3 * R / 4 := by
      dsimp only [eR]
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine ⟨?_, ?_⟩
    · have h1 : ‖eR‖ ≤ ‖eR - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (eR - z) z
      rw [norm_sub_rev] at h1; linarith
    · have h1 : ‖z‖ ≤ ‖z - eR‖ + ‖eR‖ :=
        (norm_le_insert' z eR).trans_eq (add_comm _ _)
      linarith
  have hSR_pos : 0 < volume SR :=
    (measure_ball_pos volume eR (by positivity)).trans_le (measure_mono hball_SR)
  have hSR_top : volume SR < ⊤ :=
    (measure_mono (fun _ hz ↦ by
      rw [mem_closedBall, dist_zero_right]; exact hz.2)).trans_lt measure_closedBall_lt_top
  have havg_ge1 : (1 : ℝ≥0∞) ≤ (volume SR)⁻¹ * ∫⁻ z in SR, rieszPotential n α τ z ∂volume := by
    calc (1 : ℝ≥0∞) = (volume SR)⁻¹ * volume SR :=
          (ENNReal.inv_mul_cancel hSR_pos.ne' hSR_top.ne).symm
      _ = (volume SR)⁻¹ * ∫⁻ _ in SR, (1 : ℝ≥0∞) ∂volume := by rw [setLIntegral_one]
      _ ≤ (volume SR)⁻¹ * ∫⁻ z in SR, rieszPotential n α τ z ∂volume := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' hSR_meas fun z hz ↦ ?_) zero_le
          refine hτ_ge1 z fun hzy ↦ ?_
          subst hzy
          have h1 : 2 * ‖z‖ + 2 ≤ R := le_max_right _ _
          have h2 : R / 2 ≤ ‖z‖ := hz.1
          linarith [norm_nonneg z]
  exact not_lt.mpr havg_ge1 ((hR₀ R (le_max_left _ _)).trans (by norm_num))

private theorem not_isInnerRieszRegular_of_summable {n : ℕ} {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (hq : q ∈ Ioo (0 : ℝ) 1)
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n))
    (hsum : Summable (fun j : ℕ ↦
      (innerRieszCapacity n α
        (A ∩ {x | q ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j})).toReal /
          q ^ ((j : ℝ) * ((n : ℝ) - α)))) :
    ¬ IsInnerRieszRegular n α A y := by
  intro hy
  let E := EuclideanSpace ℝ (Fin n)
  let Aj : ℕ → Set E := fun j ↦ A ∩ {x | q ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j}
  let aj : ℕ → ℝ := fun j ↦
    (innerRieszCapacity n α (Aj j)).toReal / q ^ ((j : ℝ) * ((n : ℝ) - α))
  have haj_nn : ∀ j, 0 ≤ aj j := fun _ ↦
    div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hq.1.le _)
  have hAj_bdd : ∀ j, Bornology.IsBounded (Aj j) := fun j ↦
    (isBounded_closedBall (x := y) (r := q ^ j)).subset fun _ hx ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hx.2.2
  have hex_γ : ∀ j : ℕ, ∃ γ : Measure E,
      MemStrongEnergyClosure n α (Aj j) γ ∧
      (∀ x, rieszPotential n α γ x ≤ 1) ∧
      NearlyEverywhereOn n α (Aj j) (fun x ↦ rieszPotential n α γ x = 1) ∧
      γ univ = innerRieszCapacity n α (Aj j) := fun j ↦ by
    obtain ⟨γ, h1, h2, h3, _, h5⟩ :=
      exists_equilibriumMeasure_of_isBounded hα0 hα2 hαn (hAj_bdd j)
    exact ⟨γ, h1, h2, h3, h5⟩
  choose γ hγ_mem hγ_le1 hγ_ne1 hγ_cap using hex_γ
  have hγ_pot_y : ∀ j : ℕ,
      rieszPotential n α (γ j) y ≤ ENNReal.ofReal (q ^ (α - (n : ℝ)) * aj j) := fun j ↦ by
    have hconc := (hγ_mem j).isConcentratedOn_closure hα0 hαn
    have hsub_cl : closure (Aj j) ⊆ {x | q ^ (j + 1) ≤ ‖x - y‖} :=
      (isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm).closure_subset_iff.mpr
        fun _ hx ↦ hx.2.1.le
    have hae_cl : ∀ᵐ z ∂(γ j), q ^ (j + 1) ≤ ‖z - y‖ :=
      (ae_iff.mpr (isConcentratedOn_iff.mp hconc)).mono fun _ hz ↦ hsub_cl hz
    have hker_le : ∀ᵐ z ∂(γ j),
        rieszKernel n α y z ≤ ENNReal.ofReal ((q ^ (j + 1)) ^ (α - (n : ℝ))) :=
      hae_cl.mono fun z hz ↦ by
        have hpos : 0 < q ^ (j + 1) := pow_pos hq.1 (j + 1)
        have hne : y ≠ z := fun hzy ↦ by subst hzy; simp at hz; linarith
        rw [rieszKernel_of_ne hne, norm_sub_rev y z]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hpos hz (sub_nonpos.mpr hαn.le))
    have hcap_top : innerRieszCapacity n α (Aj j) ≠ ⊤ :=
      (innerRieszCapacity_lt_top_of_isBounded hαn (hAj_bdd j)).ne
    have hmul_eq : (q ^ (j + 1)) ^ (α - (n : ℝ)) * (innerRieszCapacity n α (Aj j)).toReal =
        q ^ (α - (n : ℝ)) * aj j := by
      dsimp only [aj]
      have hpow : (q ^ (j + 1)) ^ (α - (n : ℝ)) =
          q ^ (α - (n : ℝ)) * (q ^ ((j : ℝ) * ((n : ℝ) - α)))⁻¹ := by
        rw [← Real.rpow_natCast q (j + 1), ← Real.rpow_mul hq.1.le,
          ← Real.rpow_neg hq.1.le, ← Real.rpow_add hq.1]
        congr 1; push_cast; ring
      rw [hpow, div_eq_mul_inv]; ring
    calc rieszPotential n α (γ j) y
        = ∫⁻ z, rieszKernel n α y z ∂(γ j) := rfl
      _ ≤ ∫⁻ _, ENNReal.ofReal ((q ^ (j + 1)) ^ (α - (n : ℝ))) ∂(γ j) := lintegral_mono_ae hker_le
      _ = ENNReal.ofReal ((q ^ (j + 1)) ^ (α - (n : ℝ))) * (γ j) univ := lintegral_const _
      _ = ENNReal.ofReal ((q ^ (j + 1)) ^ (α - (n : ℝ))) *
            ENNReal.ofReal (innerRieszCapacity n α (Aj j)).toReal := by
          rw [hγ_cap j, ENNReal.ofReal_toReal hcap_top]
      _ = ENNReal.ofReal (q ^ (α - (n : ℝ)) * aj j) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hq.1.le _) _), hmul_eq]
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, aj (N + k)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∑' k : ℕ, aj (N + k)) =
        fun N : ℕ ↦ (∑' k : ℕ, aj k) - ∑ j ∈ Finset.range N, aj j := funext fun N ↦
      eq_sub_of_add_eq' (by simpa only [add_comm _ N] using hsum.sum_add_tsum_nat_add N)
    rw [heq, ← sub_self (∑' k : ℕ, aj k)]
    exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN_lt⟩ := Metric.tendsto_atTop.mp htail_lim
    ((1 / 2 : ℝ) * q ^ ((n : ℝ) - α))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hq.1 _))
  have hN_sum_lt : ∑' k : ℕ, aj (N + k) < (1 / 2 : ℝ) * q ^ ((n : ℝ) - α) := by
    have h1 := hN_lt N le_rfl
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ haj_nn _)] at h1
  have hsum_shift : Summable (fun k : ℕ ↦ aj (N + k)) := by
    simpa only [add_comm _ N] using (summable_nat_add_iff N).mpr hsum
  let νN : Measure E := Measure.sum (fun k : ℕ ↦ γ (N + k))
  have hνN_fin : IsFiniteMeasure νN := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hle : ∀ k : ℕ, (γ (N + k)) univ ≤ ENNReal.ofReal (aj (N + k)) := fun k ↦ by
      have hcap_top : innerRieszCapacity n α (Aj (N + k)) ≠ ⊤ :=
        (innerRieszCapacity_lt_top_of_isBounded hαn (hAj_bdd (N + k))).ne
      rw [hγ_cap (N + k), ← ENNReal.ofReal_toReal hcap_top]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [aj]
      have hpow_le : q ^ (((N + k : ℕ) : ℝ) * ((n : ℝ) - α)) ≤ 1 :=
        Real.rpow_le_one hq.1.le hq.2.le (by positivity)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hq.1 _)]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg hpow_le
    calc ∑' k : ℕ, (γ (N + k)) univ
        ≤ ∑' k : ℕ, ENNReal.ofReal (aj (N + k)) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' k : ℕ, aj (N + k)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ haj_nn _) hsum_shift).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hνN_adm : IsRieszAdmissible n α νN := isRieszAdmissible_of_isFiniteMeasure hα0 hαn νN
  have hνN_pot : ∀ x : E, rieszPotential n α νN x = ∑' k : ℕ, rieszPotential n α (γ (N + k)) x :=
    fun x ↦ by
      rw [rieszPotential_def, lintegral_sum_measure (rieszKernel n α x)]
      rfl
  have hνN_pot_y : rieszPotential n α νN y ≤ ENNReal.ofReal (1 / 2) := by
    rw [hνN_pot y]
    calc ∑' k : ℕ, rieszPotential n α (γ (N + k)) y
        ≤ ∑' k : ℕ, ENNReal.ofReal (q ^ (α - (n : ℝ)) * aj (N + k)) :=
          tsum_le_tsum fun k ↦ hγ_pot_y (N + k)
      _ = ENNReal.ofReal (∑' k : ℕ, q ^ (α - (n : ℝ)) * aj (N + k)) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ mul_nonneg (Real.rpow_nonneg hq.1.le _) (haj_nn _))
            (hsum_shift.mul_left _)).symm
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          have h1 : q ^ (α - (n : ℝ)) * ∑' k : ℕ, aj (N + k) <
              q ^ (α - (n : ℝ)) * ((1 / 2 : ℝ) * q ^ ((n : ℝ) - α)) :=
            mul_lt_mul_of_pos_left hN_sum_lt (Real.rpow_pos_of_pos hq.1 _)
          have hcancel : q ^ (α - (n : ℝ)) * q ^ ((n : ℝ) - α) = 1 := by
            rw [← Real.rpow_add hq.1, sub_add_sub_cancel, sub_self, Real.rpow_zero]
          linarith [show q ^ (α - (n : ℝ)) * ((1 / 2 : ℝ) * q ^ ((n : ℝ) - α)) = 1 / 2 by
            calc q ^ (α - (n : ℝ)) * ((1 / 2 : ℝ) * q ^ ((n : ℝ) - α))
                = (1 / 2 : ℝ) * (q ^ (α - (n : ℝ)) * q ^ ((n : ℝ) - α)) := by ring
              _ = 1 / 2 := by rw [hcancel, mul_one]]
  let S_in : Set E := {x | 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ N}
  have hS_in_eq : A ∩ S_in = ⋃ k : ℕ, Aj (N + k) := by
    ext x; refine ⟨fun ⟨hxA, hx0, hxN⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx0 hq.2
      have hex_k : ∃ k : ℕ, q ^ (N + k + 1) < ‖x - y‖ := ⟨m, by
        refine (pow_le_pow_of_le_one hq.1.le hq.2.le ?_).trans_lt hm
        omega⟩
      classical
      let k₀ := Nat.find hex_k
      refine mem_iUnion.mpr ⟨k₀, hxA, Nat.find_spec hex_k, ?_⟩
      rcases eq_or_ne k₀ 0 with hk0 | hk0
      · simpa [hk0] using hxN
      · have hk1 : k₀ - 1 < k₀ := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
        have hnot := Nat.find_min hex_k hk1
        rw [show N + (k₀ - 1) + 1 = N + k₀ by omega] at hnot
        exact not_lt.mp hnot
    · obtain ⟨k, hxA, hxk1, hxk⟩ := mem_iUnion.mp hx
      exact ⟨hxA, (pow_pos hq.1 (N + k + 1)).trans hxk1,
        hxk.trans (pow_le_pow_of_le_one hq.1.le hq.2.le (by omega))⟩
  have hνN_ne_in : NearlyEverywhereOn n α (A ∩ S_in) (fun x ↦ 1 ≤ rieszPotential n α νN x) := by
    rw [nearlyEverywhereOn_iff]
    let B_k : ℕ → Set E := fun k ↦ {x | q ^ (N + k + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ (N + k)}
    have hB_meas : ∀ k : ℕ, MeasurableSet (B_k k) := fun _ ↦
      (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable).inter
        (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const)
    let F_in : Set E := {x ∈ A | ¬ (1 ≤ rieszPotential n α νN x)}
    have hsub_in : {x ∈ A ∩ S_in | ¬ (1 ≤ rieszPotential n α νN x)} ⊆ ⋃ k : ℕ, F_in ∩ B_k k := by
      intro x ⟨hxAS, hx_not⟩
      have hx_u : x ∈ ⋃ k : ℕ, Aj (N + k) := hS_in_eq ▸ hxAS
      obtain ⟨k, hxA, hxk1, hxk2⟩ := mem_iUnion.mp hx_u
      exact mem_iUnion.mpr ⟨k, ⟨hxA, hx_not⟩, hxk1, hxk2⟩
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub_in).trans_eq
      (innerRieszCapacity_iUnion_inter_borel_eq_zero (A := F_in) hα0 hαn hB_meas fun k ↦ ?_))
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq (hγ_ne1 (N + k)))
    rintro x ⟨⟨hxA, hnot⟩, hxk⟩
    exact ⟨⟨hxA, hxk⟩, fun h1 ↦ hnot (by
      rw [← h1, hνN_pot x]; exact le_tsum (fun j ↦ rieszPotential n α (γ (N + j)) x) k)⟩
  let A₁ : Set E := A ∩ closedBall y (q ^ N)
  let A₂ : Set E := A \ closedBall y (q ^ N)
  let ε₁ : Measure E := innerHarmonicMeasure n α A₁ y
  let ε₂ : Measure E := innerHarmonicMeasure n α A₂ y
  have hε₁_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A₁ y
  have hε₂_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A₂ y
  have hsum_mem : ε₁ + ε₂ ∈ BalayageSuperharmonicClass n α A (Measure.dirac y) := by
    refine ⟨hε₁_adm.add hα0 hαn hε₂_adm, ?_⟩
    rw [nearlyEverywhereOn_iff]
    let B_split : ℕ → Set E :=
      fun m ↦ if m = 0 then closedBall y (q ^ N) else (closedBall y (q ^ N))ᶜ
    have hB_meas : ∀ m : ℕ, MeasurableSet (B_split m) := fun m ↦ by
      dsimp only [B_split]; split_ifs
      · exact measurableSet_closedBall
      · exact measurableSet_closedBall.compl
    let F_err : Set E :=
      {x ∈ A | ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α (ε₁ + ε₂) x)}
    have hsub : F_err ⊆ ⋃ m : ℕ, F_err ∩ B_split m := by
      intro x hx
      by_cases hxb : x ∈ closedBall y (q ^ N)
      · exact mem_iUnion.mpr
          ⟨0, hx, by dsimp only [B_split]; rw [ite_eq_left_iff.mpr (by simp)]; exact hxb⟩
      · exact mem_iUnion.mpr
          ⟨1, hx, by dsimp only [B_split]; rw [ite_eq_right_iff.mpr (by simp)]; exact hxb⟩
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub).trans_eq
      (innerRieszCapacity_iUnion_inter_borel_eq_zero (A := F_err) hα0 hαn hB_meas fun m ↦ ?_))
    dsimp only [B_split]; split_ifs
    · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq
        (nearlyEverywhereOn_rieszPotential_innerHarmonicMeasure_eq hα0 hα2 hαn A₁ y))
      rintro x ⟨⟨hxA, hnot⟩, hxb⟩
      exact ⟨⟨hxA, hxb⟩, fun heq ↦
        hnot (by rw [rieszPotential_dirac, rieszPotential_add, ← heq]; exact le_self_add)⟩
    · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq
        (nearlyEverywhereOn_rieszPotential_innerHarmonicMeasure_eq hα0 hα2 hαn A₂ y))
      rintro x ⟨⟨hxA, hnot⟩, hxb⟩
      exact ⟨⟨hxA, hxb⟩, fun heq ↦
        hnot (by rw [rieszPotential_dirac, rieszPotential_add, ← heq]; exact le_add_self)⟩
  have hker_le_sum : ∀ x : E, rieszKernel n α x y ≤ rieszPotential n α (ε₁ + ε₂) x := by
    intro x
    have h1 := rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn A
      (isRieszAdmissible_dirac hα0 hαn y) hsum_mem x
    rw [← innerHarmonicMeasure_def, isInnerRieszRegular_iff.mp hy, rieszPotential_dirac] at h1
    exact h1
  have hsing_ge1 : 1 ≤ (ε₁ + ε₂) {y} :=
    one_le_measure_singleton_of_rieszKernel_le hα0 hαn (hε₁_adm.add hα0 hαn hε₂_adm) y hker_le_sum
  have hε₂_y : ε₂ {y} = 0 := by
    have hconc := isConcentratedOn_innerHarmonicMeasure_closure hα0 hα2 hαn A₂ y
    have hsub_cl : closure A₂ ⊆ (ball y (q ^ N))ᶜ :=
      isOpen_ball.isClosed_compl.closure_subset_iff.mpr fun z hz hb ↦
        hz.2 (ball_subset_closedBall hb)
    have hynot : y ∉ closure A₂ := fun hmem ↦
      hsub_cl hmem (mem_ball_self (pow_pos hq.1 N))
    exact measure_mono_null (singleton_subset_iff.mpr hynot) (isConcentratedOn_iff.mp hconc)
  have hε₁_eq : ε₁ = innerHarmonicMeasure n α (A₁ \ {y}) y := by
    have hclass : BalayageSuperharmonicClass n α A₁ (Measure.dirac y) =
        BalayageSuperharmonicClass n α (A₁ \ {y}) (Measure.dirac y) := by
      ext ν
      simp only [mem_balayageSuperharmonicClass_iff, and_congr_right_iff]
      intro _
      refine ⟨fun h ↦ h.mono sdiff_subset, fun h ↦ ?_⟩
      rw [nearlyEverywhereOn_iff] at h ⊢
      have hsub : {x ∈ A₁ | ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α ν x)} ⊆
          {y} ∪ {x ∈ A₁ \ {y} |
            ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α ν x)} := by
        intro x ⟨hx1, hx2⟩
        by_cases hxy : x = y
        · exact Or.inl hxy
        · exact Or.inr ⟨⟨hx1, hxy⟩, hx2⟩
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub).trans ?_)
      have hB : ∀ m : ℕ, MeasurableSet (if m = 0 then {y} else {y}ᶜ) := fun m ↦ by
        split_ifs
        · exact measurableSet_singleton y
        · exact (measurableSet_singleton y).compl
      have hsub2 : {y} ∪ {x ∈ A₁ \ {y} | ¬ (rieszPotential n α (Measure.dirac y) x ≤
          rieszPotential n α ν x)} ⊆ ⋃ m : ℕ, ({y} ∪ {x ∈ A₁ \ {y} |
            ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α ν x)}) ∩
              (if m = 0 then {y} else {y}ᶜ) := by
        intro x hx
        by_cases hxy : x = y
        · exact mem_iUnion.mpr ⟨0, hx, by simp [hxy]⟩
        · exact mem_iUnion.mpr ⟨1, hx, by simp [hxy]⟩
      refine (innerRieszCapacity_mono hsub2).trans_eq
        (innerRieszCapacity_iUnion_inter_borel_eq_zero hα0 hαn hB fun m ↦ ?_)
      split_ifs
      · exact nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono inter_subset_right).trans_eq
          (innerRieszCapacity_singleton hαn y))
      · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq h)
        intro x ⟨hx_or, hxy⟩
        rcases hx_or with rfl | hx_mem
        · exact False.elim (hxy rfl)
        · exact hx_mem
    have hbal1 := isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn A₁
      (isRieszAdmissible_dirac hα0 hαn y)
    rw [isInnerRieszBalayage_iff, hclass, ← isInnerRieszBalayage_iff] at hbal1
    exact (innerRieszBalayage_of_exists hα0 hα2 hαn hbal1).symm
  have hε₁_univ : ε₁ univ ≤ ENNReal.ofReal (1 / 2) := by
    have : IsLocallyFiniteMeasure (innerRieszBalayage n α (A₁ \ {y}) (Measure.dirac y)) :=
      (isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn (A₁ \ {y}) y).isLocallyFiniteMeasure
    rw [hε₁_eq, innerHarmonicMeasure_def]
    have hvag := tendstoVaguely_innerRieszBalayage_compact hα0 hα2 hαn (A₁ \ {y})
      (isRieszAdmissible_dirac hα0 hαn y)
    have hne : Nonempty {K : Set E // IsCompact K ∧ K ⊆ A₁ \ {y}} :=
      ⟨⟨∅, isCompact_empty, empty_subset _⟩⟩
    have hdir : IsDirectedOrder {K : Set E // IsCompact K ∧ K ⊆ A₁ \ {y}} :=
      ⟨fun K₁ K₂ ↦ ⟨⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, union_subset K₁.2.2 K₂.2.2⟩,
        subset_union_left, subset_union_right⟩⟩
    refine (measure_univ_le_liminf_of_tendstoVaguely hvag).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨K, hK⟩ := hb.exists
    refine hK.trans ?_
    let εK : Measure E := innerHarmonicMeasure n α K.1 y
    have hεK_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn K.1 y
    have hεK_conc : IsConcentratedOn εK K.1 := by
      have hc := isConcentratedOn_innerHarmonicMeasure_closure hα0 hα2 hαn K.1 y
      rwa [K.2.1.isClosed.closure_eq] at hc
    have hynotK : y ∉ K.1 := fun hyK ↦ (K.2.2 hyK).2 rfl
    obtain ⟨rK, hrK_pos, hrK_disj⟩ := Metric.isOpen_iff.mp K.2.1.isClosed.isOpen_compl y hynotK
    have hεK_fin : IsFiniteRieszEnergy n α εK := by
      refine ⟨hεK_adm.isLocallyFiniteMeasure, ?_⟩
      rw [rieszEnergy_def, rieszMutualEnergy_def]
      have hae_K : ∀ᵐ x ∂εK, x ∈ K.1 := ae_iff.mpr (isConcentratedOn_iff.mp hεK_conc)
      have hae_le : ∀ᵐ x ∂εK, rieszPotential n α εK x ≤ ENNReal.ofReal (rK ^ (α - (n : ℝ))) := by
        filter_upwards [hae_K] with x hxK
        have hdist : rK ≤ ‖x - y‖ := by
          by_contra hlt; push Not at hlt
          exact hrK_disj (by rw [mem_ball, dist_eq_norm]; exact hlt) hxK
        calc rieszPotential n α εK x
            ≤ rieszKernel n α x y :=
              rieszPotential_innerHarmonicMeasure_le hα0 hα2 hαn K.1 y x
          _ = ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) := by
              rw [rieszKernel_def, ← ofReal_norm,
                ENNReal.ofReal_rpow_of_pos (hrK_pos.trans_le hdist)]
          _ ≤ ENNReal.ofReal (rK ^ (α - (n : ℝ))) :=
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hrK_pos hdist
                (sub_nonpos.mpr hαn.le))
      calc ∫⁻ x, rieszPotential n α εK x ∂εK
          ≤ ∫⁻ _, ENNReal.ofReal (rK ^ (α - (n : ℝ))) ∂εK := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (rK ^ (α - (n : ℝ))) * εK univ := lintegral_const _
        _ ≤ ENNReal.ofReal (rK ^ (α - (n : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left
              (measure_univ_innerHarmonicMeasure_le hα0 hα2 hαn K.1 y) zero_le
        _ < ⊤ := by rw [mul_one]; exact ENNReal.ofReal_lt_top
    have hA₁_sub : A₁ \ {y} ⊆ A ∩ S_in := by
      intro x ⟨⟨hxA, hxb⟩, hxy⟩
      rw [mem_closedBall, dist_eq_norm] at hxb
      exact ⟨hxA, norm_sub_pos_iff.mpr hxy, hxb⟩
    have hνN_ne_K : NearlyEverywhereOn n α K.1 (fun x ↦ 1 ≤ rieszPotential n α νN x) :=
      hνN_ne_in.mono (K.2.2.trans hA₁_sub)
    have hae_1 : ∀ᵐ x ∂εK, 1 ≤ rieszPotential n α νN x :=
      ae_of_nearlyEverywhereOn_of_isConcentratedOn
        (measurableSet_le measurable_const (measurable_rieszPotential n α νN)).compl
        hνN_ne_K hεK_fin hεK_conc
    have := hεK_adm.isLocallyFiniteMeasure
    have := hνN_adm.isLocallyFiniteMeasure
    have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn K.1 hνN_adm).isLocallyFiniteMeasure
    calc innerRieszBalayage n α K.1 (Measure.dirac y) univ
        = εK univ := rfl
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂εK := (lintegral_one).symm
      _ ≤ ∫⁻ x, rieszPotential n α νN x ∂εK := lintegral_mono_ae hae_1
      _ = rieszMutualEnergy n α νN εK := by rw [rieszMutualEnergy_comm, rieszMutualEnergy_def]
      _ = rieszMutualEnergy n α (innerRieszBalayage n α K.1 νN) (Measure.dirac y) :=
          (rieszMutualEnergy_innerRieszBalayage_comm hα0 hα2 hαn K.1 hνN_adm
            (isRieszAdmissible_dirac hα0 hαn y)).symm
      _ = rieszPotential n α (innerRieszBalayage n α K.1 νN) y := by
          rw [rieszMutualEnergy_comm, rieszMutualEnergy_def,
            lintegral_dirac' _ (measurable_rieszPotential n α _)]
      _ ≤ rieszPotential n α νN y :=
          rieszPotential_innerRieszBalayage_le hα0 hα2 hαn K.1 hνN_adm y
      _ ≤ ENNReal.ofReal (1 / 2) := hνN_pot_y
  have hsum_le : (ε₁ + ε₂) {y} ≤ ENNReal.ofReal (1 / 2) := by
    rw [_root_.add_apply, hε₂_y, add_zero]
    exact (measure_mono (subset_univ _)).trans hε₁_univ
  have hhalf_lt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  exact not_lt.mpr (hsing_ge1.trans hsum_le) hhalf_lt

private theorem summable_wiener_of_singleton_eq_zero {n : ℕ} {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (hq : q ∈ Ioo (0 : ℝ) 1)
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n))
    (hy0 : innerHarmonicMeasure n α A y {y} = 0) :
    Summable (fun j : ℕ ↦
      (innerRieszCapacity n α
        (A ∩ {x | q ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j})).toReal /
          q ^ ((j : ℝ) * ((n : ℝ) - α))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ε : Measure E := innerHarmonicMeasure n α A y
  have hε_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A y
  have hε_univ : ε univ ≤ 1 := measure_univ_innerHarmonicMeasure_le hα0 hα2 hαn A y
  have := hε_adm.isLocallyFiniteMeasure
  have : IsFiniteMeasure ε := ⟨hε_univ.trans_lt ENNReal.one_lt_top⟩
  let Aj : ℕ → Set E := fun j ↦ A ∩ {x | q ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j}
  let aj : ℕ → ℝ := fun j ↦
    (innerRieszCapacity n α (Aj j)).toReal / q ^ ((j : ℝ) * ((n : ℝ) - α))
  have haj_nn : ∀ j, 0 ≤ aj j := fun _ ↦
    div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hq.1.le _)
  by_contra hnot_sum
  have hAj_bdd : ∀ j, Bornology.IsBounded (Aj j) := fun j ↦
    (isBounded_closedBall (x := y) (r := q ^ j)).subset fun _ hx ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hx.2.2
  have hex_γ : ∀ j : ℕ, ∃ γ : Measure E,
      MemStrongEnergyClosure n α (Aj j) γ ∧
      (∀ x, rieszPotential n α γ x ≤ 1) ∧
      NearlyEverywhereOn n α (Aj j) (fun x ↦ rieszPotential n α γ x = 1) ∧
      γ univ = rieszEnergy n α γ ∧
      γ univ = innerRieszCapacity n α (Aj j) := fun j ↦
    exists_equilibriumMeasure_of_isBounded hα0 hα2 hαn (hAj_bdd j)
  choose γ hγ_mem hγ_le1 hγ_ne1 hγ_E hγ_cap using hex_γ
  have hγ_fin : ∀ j : ℕ, IsFiniteMeasure (γ j) := fun j ↦
    ⟨(hγ_cap j).trans_lt (innerRieszCapacity_lt_top_of_isBounded hαn (hAj_bdd j))⟩
  have hγ_mut_ε : ∀ j : ℕ,
      ENNReal.ofReal (aj j) ≤ rieszMutualEnergy n α (γ j) ε :=
    fun j ↦ by
      have hcap_top : innerRieszCapacity n α (Aj j) ≠ ⊤ :=
        (innerRieszCapacity_lt_top_of_isBounded hαn (hAj_bdd j)).ne
      let Cj : ℝ≥0∞ := ENNReal.ofReal (q ^ ((j : ℝ) * ((n : ℝ) - α)))
      have hCj_pos : 0 < Cj := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hq.1 _)
      have hCj_top : Cj ≠ ⊤ := ENNReal.ofReal_ne_top
      have hγ_bal : γ j = innerRieszBalayage n α (Aj j) (γ j) :=
        eq_innerRieszBalayage_of_memStrongEnergyClosure hα0 hα2 hαn (Aj j) (hγ_mem j).1
          (hγ_mem j) (by simp)
      have hCjε_mem : Cj • ε ∈ BalayageSuperharmonicClass n α (Aj j) (γ j) := by
        refine ⟨hε_adm.smul hCj_top, ?_⟩
        have heq_A :=
          (nearlyEverywhereOn_rieszPotential_innerHarmonicMeasure_eq hα0 hα2 hαn A y).mono
          (inter_subset_left : Aj j ⊆ A)
        refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq heq_A)
        intro x ⟨hxAj, hx_not⟩
        refine ⟨hxAj, fun hpot ↦ hx_not ?_⟩
        have hxy : x ≠ y := fun h ↦ by
          subst h; have h1 := hxAj.2.1; simp at h1; linarith [pow_pos hq.1 (j + 1)]
        have hker : ENNReal.ofReal ((q ^ j) ^ (α - (n : ℝ))) ≤ rieszKernel n α x y := by
          rw [rieszKernel_of_ne hxy]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
            (norm_sub_pos_iff.mpr hxy) hxAj.2.2 (sub_nonpos.mpr hαn.le))
        have hcancel : Cj * ENNReal.ofReal ((q ^ j) ^ (α - (n : ℝ))) = 1 := by
          dsimp only [Cj]
          rw [← Real.rpow_natCast q j, ← Real.rpow_mul hq.1.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hq.1.le _), ← Real.rpow_add hq.1]
          have hexp : (j : ℝ) * ((n : ℝ) - α) + (j : ℝ) * (α - (n : ℝ)) = 0 := by ring
          rw [hexp, Real.rpow_zero, ENNReal.ofReal_one]
        calc rieszPotential n α (γ j) x ≤ 1 := hγ_le1 j x
          _ = Cj * ENNReal.ofReal ((q ^ j) ^ (α - (n : ℝ))) := hcancel.symm
          _ ≤ Cj * rieszKernel n α x y := mul_le_mul_of_nonneg_left hker zero_le
          _ = rieszPotential n α (Cj • ε) x := by rw [rieszPotential_smul, hpot]
      have hpot_le : ∀ x : E, rieszPotential n α (γ j) x ≤ Cj * rieszPotential n α ε x := fun x ↦ by
        rw [hγ_bal, ← rieszPotential_smul]
        exact rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn (Aj j)
          (hγ_mem j).1.isRieszAdmissible hCjε_mem x
      have := (hγ_mem j).1.isLocallyFiniteMeasure
      have hE_le : (γ j) univ ≤ Cj * rieszMutualEnergy n α (γ j) ε := by
        calc (γ j) univ = rieszEnergy n α (γ j) := hγ_E j
          _ = ∫⁻ x, rieszPotential n α (γ j) x ∂(γ j) := rfl
          _ ≤ ∫⁻ x, Cj * rieszPotential n α ε x ∂(γ j) := lintegral_mono hpot_le
          _ = Cj * rieszMutualEnergy n α (γ j) ε :=
              lintegral_const_mul _ (measurable_rieszPotential n α ε)
      have haj_eq : ENNReal.ofReal (aj j) = Cj⁻¹ * (γ j) univ := by
        dsimp only [aj]
        rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hq.1 _),
          ENNReal.ofReal_toReal hcap_top, ← hγ_cap j, ENNReal.div_eq_inv_mul]
      have hinv : Cj⁻¹ * Cj = 1 := ENNReal.inv_mul_cancel hCj_pos.ne' hCj_top
      calc ENNReal.ofReal (aj j)
          = Cj⁻¹ * (γ j) univ := haj_eq
        _ ≤ Cj⁻¹ * (Cj * rieszMutualEnergy n α (γ j) ε) := mul_le_mul_right hE_le Cj⁻¹
        _ = rieszMutualEnergy n α (γ j) ε := by rw [← mul_assoc, hinv, one_mul]
  let Cq : ℝ := max (q ^ (α - (n : ℝ)))
    (max (((1 - q) * q) ^ (α - (n : ℝ))) (((1 - q) / q) ^ (α - (n : ℝ))))
  have hCq_pos : 0 < Cq := lt_of_lt_of_le (Real.rpow_pos_of_pos hq.1 _) (le_max_left _ _)
  have hγ_pot_z : ∀ (j : ℕ) (z : E),
      rieszPotential n α (γ j) z ≤
        ENNReal.ofReal (Cq * aj j) +
          if |((j : ℤ) - Int.floor (Real.log ‖z - y‖ / Real.log q))| ≤ 1 ∧ z ≠ y then 1 else 0 :=
    fun j z ↦ by
      have hconc := (hγ_mem j).isConcentratedOn_closure hα0 hαn
      have hsub_ann : closure (Aj j) ⊆ {x | q ^ (j + 1) ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j} :=
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le
            (continuous_id.sub continuous_const).norm continuous_const)).closure_subset_iff.mpr
          fun _ hx ↦ ⟨hx.2.1.le, hx.2.2⟩
      have hae_ann : ∀ᵐ x ∂(γ j), q ^ (j + 1) ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j :=
        (ae_iff.mpr (isConcentratedOn_iff.mp hconc)).mono fun _ hx ↦ hsub_ann hx
      have hcap_top : innerRieszCapacity n α (Aj j) ≠ ⊤ :=
        (innerRieszCapacity_lt_top_of_isBounded hαn (hAj_bdd j)).ne
      have hmass_eq : (γ j) univ = ENNReal.ofReal (aj j * q ^ ((j : ℝ) * ((n : ℝ) - α))) := by
        rw [hγ_cap j, ← ENNReal.ofReal_toReal hcap_top]; congr 1; dsimp only [aj]
        exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hq.1 _).ne').symm
      rcases eq_or_ne z y with rfl | hzy
      · simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        have hker : ∀ᵐ x ∂(γ j),
            rieszKernel n α z x ≤ ENNReal.ofReal ((q ^ (j + 1)) ^ (α - (n : ℝ))) :=
          hae_ann.mono fun x ⟨hx1, _⟩ ↦ by
            have hxz : z ≠ x := fun h ↦ by subst h; simp at hx1; linarith [pow_pos hq.1 (j + 1)]
            rw [rieszKernel_of_ne hxz]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
              (pow_pos hq.1 (j + 1)) (norm_sub_rev z x ▸ hx1) (sub_nonpos.mpr hαn.le))
        calc rieszPotential n α (γ j) z
            ≤ ∫⁻ _, ENNReal.ofReal ((q ^ (j + 1)) ^ (α - (n : ℝ))) ∂(γ j) :=
              lintegral_mono_ae hker
          _ = ENNReal.ofReal ((q ^ (j + 1)) ^ (α - (n : ℝ))) * (γ j) univ := lintegral_const _
          _ = ENNReal.ofReal (q ^ (α - (n : ℝ)) * aj j) := by
              rw [hmass_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hq.1.le _) _),
                ← Real.rpow_natCast q (j + 1), ← Real.rpow_mul hq.1.le, mul_comm (aj j),
                ← mul_assoc, ← Real.rpow_add hq.1]; congr 2; push_cast; ring_nf
          _ ≤ ENNReal.ofReal (Cq * aj j) := ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (haj_nn j))
      · let j₀ : ℤ := Int.floor (Real.log ‖z - y‖ / Real.log q)
        have hlogq : Real.log q < 0 := Real.log_neg hq.1 hq.2
        have hr_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
        have hr_le : ‖z - y‖ ≤ q ^ j₀ := by
          have h1 : Real.log ‖z - y‖ ≤ (j₀ : ℝ) * Real.log q :=
            (le_div_iff_of_neg hlogq).mp (Int.floor_le _)
          rw [← Real.rpow_intCast q j₀, Real.rpow_def_of_pos hq.1]
          exact (Real.log_le_iff_le_exp hr_pos).mp (by rwa [mul_comm])
        have hr_gt : q ^ (j₀ + 1) < ‖z - y‖ := by
          have h1 : ((j₀ : ℝ) + 1) * Real.log q < Real.log ‖z - y‖ :=
            (div_lt_iff_of_neg hlogq).mp (Int.lt_floor_add_one _)
          rw [← Real.rpow_intCast q (j₀ + 1), Real.rpow_def_of_pos hq.1]
          exact (Real.lt_log_iff_exp_lt hr_pos).mp (by push_cast; linarith)
        by_cases hmid : |(j : ℤ) - j₀| ≤ 1
        · simp only [j₀] at hmid
          rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hmid, hzy⟩)]
          exact (hγ_le1 j z).trans le_add_self
        · push Not at hmid
          have h1q : 0 < 1 - q := sub_pos.mpr hq.2
          rcases lt_abs.mp hmid with h_j_gt | h_j_lt
          · have hj_ge : j₀ + 2 ≤ (j : ℤ) := by omega
            have hker : ∀ᵐ x ∂(γ j),
                rieszKernel n α z x ≤ ENNReal.ofReal ((((1 - q) / q) * q ^ j) ^ (α - (n : ℝ))) :=
              hae_ann.mono fun x ⟨_, hx2⟩ ↦ by
                have hxq_le : q ^ j ≤ q * ‖z - y‖ := by
                  have hpow : q ^ (j : ℤ) ≤ q ^ (j₀ + 2) :=
                    zpow_le_zpow_right_of_le_one₀ hq.1 hq.2.le hj_ge
                  rw [zpow_natCast] at hpow
                  have heq : q ^ (j₀ + 2) = q * q ^ (j₀ + 1) := by
                    rw [show j₀ + 2 = 1 + (j₀ + 1) by ring, zpow_add₀ hq.1.ne', zpow_one]
                  exact hpow.trans_lt (heq ▸ mul_lt_mul_of_pos_left hr_gt hq.1) |>.le
                have hdist : ((1 - q) / q) * q ^ j ≤ ‖z - x‖ := by
                  have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub z x y
                  have h1 : (1 - q) * ‖z - y‖ ≤ ‖z - x‖ := by linarith
                  have h2 : ((1 - q) / q) * q ^ j ≤ (1 - q) * ‖z - y‖ := by
                    rw [div_mul_eq_mul_div, div_le_iff₀ hq.1]
                    linarith [mul_le_mul_of_nonneg_left hxq_le h1q.le]
                  exact h2.trans h1
                have hxz : z ≠ x := fun h ↦ by
                  subst h; simp at hdist; linarith [mul_pos (div_pos h1q hq.1) (pow_pos hq.1 j)]
                rw [rieszKernel_of_ne hxz]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
                  (mul_pos (div_pos h1q hq.1) (pow_pos hq.1 j)) hdist (sub_nonpos.mpr hαn.le))
            calc rieszPotential n α (γ j) z
                ≤ ENNReal.ofReal ((((1 - q) / q) * q ^ j) ^ (α - (n : ℝ))) * (γ j) univ :=
                  (lintegral_mono_ae hker).trans_eq (lintegral_const _)
              _ = ENNReal.ofReal (((1 - q) / q) ^ (α - (n : ℝ)) * aj j) := by
                  rw [hmass_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg
                      (mul_nonneg (div_nonneg h1q.le hq.1.le) (pow_nonneg hq.1.le _)) _),
                    Real.mul_rpow (div_nonneg h1q.le hq.1.le) (pow_nonneg hq.1.le _),
                    ← Real.rpow_natCast q j, ← Real.rpow_mul hq.1.le]; congr 1
                  have heq_p :
                      q ^ ((j : ℝ) * (α - (n : ℝ))) * q ^ ((j : ℝ) * ((n : ℝ) - α)) = 1 := by
                    rw [← Real.rpow_add hq.1, show (j : ℝ) * (α - (n : ℝ)) +
                      (j : ℝ) * ((n : ℝ) - α) = 0 by ring, Real.rpow_zero]
                  calc ((1 - q) / q) ^ (α - (n : ℝ)) * q ^ ((j : ℝ) * (α - (n : ℝ))) *
                        (aj j * q ^ ((j : ℝ) * ((n : ℝ) - α)))
                      = ((1 - q) / q) ^ (α - (n : ℝ)) * (q ^ ((j : ℝ) * (α - (n : ℝ))) *
                          q ^ ((j : ℝ) * ((n : ℝ) - α))) * aj j := by ring
                    _ = ((1 - q) / q) ^ (α - (n : ℝ)) * aj j := by rw [heq_p, mul_one]
              _ ≤ ENNReal.ofReal (Cq * aj j) := ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                    (haj_nn j))
              _ ≤ _ := le_self_add
          · have hj_le : (j : ℤ) + 2 ≤ j₀ := by omega
            have hker : ∀ᵐ x ∂(γ j),
                rieszKernel n α z x ≤ ENNReal.ofReal (((1 - q) * q ^ (j + 1)) ^ (α - (n : ℝ))) :=
              hae_ann.mono fun x ⟨hx1, _⟩ ↦ by
                have hrz_le : ‖z - y‖ ≤ q * q ^ (j + 1) := by
                  have hpow : q ^ j₀ ≤ q ^ ((j : ℤ) + 2) :=
                    zpow_le_zpow_right_of_le_one₀ hq.1 hq.2.le hj_le
                  have heq : q ^ ((j : ℤ) + 2) = q * q ^ (j + 1) := by
                    rw [show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
                      zpow_natCast, pow_succ']
                  exact hr_le.trans (hpow.trans_eq heq)
                have hdist : (1 - q) * q ^ (j + 1) ≤ ‖z - x‖ := by
                  have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x z y
                  rw [norm_sub_rev x z] at htri; nlinarith [pow_pos hq.1 (j + 1)]
                have hxz : z ≠ x := fun h ↦ by
                  subst h; simp at hdist; linarith [mul_pos h1q (pow_pos hq.1 (j + 1))]
                rw [rieszKernel_of_ne hxz]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
                  (mul_pos h1q (pow_pos hq.1 (j + 1))) hdist (sub_nonpos.mpr hαn.le))
            calc rieszPotential n α (γ j) z
                ≤ ENNReal.ofReal (((1 - q) * q ^ (j + 1)) ^ (α - (n : ℝ))) * (γ j) univ :=
                  (lintegral_mono_ae hker).trans_eq (lintegral_const _)
              _ = ENNReal.ofReal (((1 - q) * q) ^ (α - (n : ℝ)) * aj j) := by
                  rw [hmass_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg
                      (mul_nonneg h1q.le (pow_nonneg hq.1.le _)) _),
                    Real.mul_rpow h1q.le (pow_nonneg hq.1.le _),
                    Real.mul_rpow h1q.le hq.1.le, ← Real.rpow_natCast q (j + 1),
                    ← Real.rpow_mul hq.1.le]; congr 1
                  have heq_p : q ^ (((j + 1 : ℕ) : ℝ) * (α - (n : ℝ))) *
                      q ^ ((j : ℝ) * ((n : ℝ) - α)) = q ^ (α - (n : ℝ)) := by
                    rw [← Real.rpow_add hq.1]; congr 1; push_cast; ring
                  calc (1 - q) ^ (α - (n : ℝ)) * q ^ (((j + 1 : ℕ) : ℝ) * (α - (n : ℝ))) *
                        (aj j * q ^ ((j : ℝ) * ((n : ℝ) - α)))
                      = (1 - q) ^ (α - (n : ℝ)) * (q ^ (((j + 1 : ℕ) : ℝ) * (α - (n : ℝ))) *
                          q ^ ((j : ℝ) * ((n : ℝ) - α))) * aj j := by ring
                    _ = ((1 - q) ^ (α - (n : ℝ)) * q ^ (α - (n : ℝ))) * aj j := by rw [heq_p]
              _ ≤ ENNReal.ofReal (Cq * aj j) := ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
                    (haj_nn j))
              _ ≤ _ := le_self_add
  have hball_tendsto : Tendsto (fun N : ℕ ↦ ε (closedBall y (q ^ N))) atTop (𝓝 0) := by
    have hinter : (⋂ N : ℕ, closedBall y (q ^ N)) = {y} := by
      ext z; simp only [mem_iInter, mem_closedBall, dist_eq_norm, mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h N ↦ by subst h; simp [pow_nonneg hq.1.le]⟩
      by_contra hzy
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_sub_pos_iff.mpr hzy) hq.2
      exact not_lt.mpr (h N) hN
    have hlim := tendsto_measure_iInter_atTop (s := fun N : ℕ ↦ closedBall y (q ^ N))
      (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun _ _ h ↦ closedBall_subset_closedBall (pow_le_pow_of_le_one hq.1.le hq.2.le h))
      ⟨0, measure_ne_top ε _⟩
    rwa [hinter, hy0] at hlim
  have hball_real : Tendsto (fun N : ℕ ↦ (ε (closedBall y (q ^ N))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hball_tendsto
  obtain ⟨N, hN_ball⟩ := Metric.tendsto_atTop.mp (hball_real.mul_const (Cq + 1)) (1 / 2 : ℝ)
    (by positivity)
  have hN_in : (ε (closedBall y (q ^ N))).toReal * (Cq + 1) < 1 / 2 := by
    have h1 := hN_ball N le_rfl
    rwa [zero_mul, Real.dist_0_eq_abs,
      abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity))] at h1
  let D_N : ℝ := ((1 - q ^ 2) * q ^ N) ^ (α - (n : ℝ))
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 two_ne_zero)
  have hDN_pos : 0 < D_N := Real.rpow_pos_of_pos (mul_pos h1q2 (pow_pos hq.1 N)) _
  have hM_lim : Tendsto (fun M : ℕ ↦ D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun M : ℕ ↦ q ^ ((M : ℝ) * ((n : ℝ) - α))) atTop (𝓝 0) := by
      have heq : (fun M : ℕ ↦ q ^ ((M : ℝ) * ((n : ℝ) - α))) =
          fun M : ℕ ↦ (q ^ ((n : ℝ) - α)) ^ M := funext fun M ↦ by
        rw [← Real.rpow_natCast (q ^ ((n : ℝ) - α)) M, ← Real.rpow_mul hq.1.le, mul_comm]
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq.1.le _)
        (Real.rpow_lt_one hq.1.le hq.2 (sub_pos.mpr hαn))
    simpa only [mul_zero] using hpow_lim.const_mul D_N
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hM_lim (1 / 4 : ℝ) (by positivity)
  let M : ℕ := max (N + 2) M₀
  have hM_out : D_N * q ^ ((M : ℝ) * ((n : ℝ) - α)) < 1 / 4 := by
    have h1 := hM₀ M (le_max_right _ _)
    rwa [Real.dist_0_eq_abs,
      abs_of_nonneg (mul_nonneg hDN_pos.le (Real.rpow_nonneg hq.1.le _))] at h1
  have hS_lim : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.Icc M K, aj j) atTop atTop := by
    have hnot_shift : ¬ Summable (fun k : ℕ ↦ aj (M + k)) := fun hs ↦
      hnot_sum ((summable_nat_add_iff M).mp (by simpa only [add_comm M _] using hs))
    have hlim_nat :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ haj_nn _) |>.mp hnot_shift
    rw [tendsto_atTop_atTop] at hlim_nat ⊢
    intro b; obtain ⟨K₀, hK₀⟩ := hlim_nat b
    refine ⟨M + K₀, fun K hK ↦ (hK₀ K₀ le_rfl).trans ?_⟩
    have himg : (Finset.range K₀).image (fun k ↦ M + k) ⊆ Finset.Icc M K := by
      intro j hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    calc ∑ k ∈ Finset.range K₀, aj (M + k)
        = ∑ j ∈ (Finset.range K₀).image (fun k ↦ M + k), aj j :=
          (Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)).symm
      _ ≤ ∑ j ∈ Finset.Icc M K, aj j :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ haj_nn _
  obtain ⟨K₁, hK₁⟩ := tendsto_atTop_atTop.mp hS_lim 16
  let K : ℕ := max M K₁
  have hK_ge : M ≤ K := le_max_left M K₁
  have hSK_ge : 16 ≤ ∑ j ∈ Finset.Icc M K, aj j := hK₁ K (le_max_right M K₁)
  let S : ℝ := ∑ j ∈ Finset.Icc M K, aj j
  have hS_pos : 0 < S := by linarith
  have hlint_fsum : ∀ (s : Finset ℕ) (f : E → ℝ≥0∞),
      (∫⁻ x, f x ∂(∑ j ∈ s, γ j)) = ∑ j ∈ s, ∫⁻ x, f x ∂(γ j) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]
  have hsum_fin : IsFiniteMeasure (∑ j ∈ Finset.Icc M K, γ j) := by
    refine ⟨?_⟩
    have h1 := hlint_fsum (Finset.Icc M K) (fun _ ↦ 1)
    simp only [lintegral_one] at h1; rw [h1]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ (hγ_fin j).measure_univ_lt_top
  let σ : Measure E := (ENNReal.ofReal S⁻¹) • ∑ j ∈ Finset.Icc M K, γ j
  have hlow_σ : 1 ≤ rieszMutualEnergy n α σ ε := by
    dsimp only [σ]; rw [rieszMutualEnergy_smul_left]
    have hsum_mut : rieszMutualEnergy n α (∑ j ∈ Finset.Icc M K, γ j) ε =
        ∑ j ∈ Finset.Icc M K, rieszMutualEnergy n α (γ j) ε := by
      have hpot_fsum : ∀ x : E,
          rieszPotential n α (∑ j ∈ Finset.Icc M K, γ j) x =
            ∑ j ∈ Finset.Icc M K, rieszPotential n α (γ j) x :=
        fun x ↦ hlint_fsum (Finset.Icc M K) (rieszKernel n α x)
      rw [rieszMutualEnergy_comm, rieszMutualEnergy_def]
      simp_rw [hpot_fsum]
      have hlint_sum_pot : ∀ s : Finset ℕ,
          (∫⁻ x, ∑ j ∈ s, rieszPotential n α (γ j) x ∂ε) =
            ∑ j ∈ s, ∫⁻ x, rieszPotential n α (γ j) x ∂ε := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [lintegral_add_left (measurable_rieszPotential n α (γ a)), ih]
      rw [hlint_sum_pot]
      exact Finset.sum_congr rfl fun j _ ↦ rieszMutualEnergy_comm ε (γ j)
    rw [hsum_mut]
    have hsum_ge : ENNReal.ofReal S ≤ ∑ j ∈ Finset.Icc M K, rieszMutualEnergy n α (γ j) ε := by
      dsimp only [S]
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ haj_nn j)]
      exact Finset.sum_le_sum fun j _ ↦ hγ_mut_ε j
    calc (1 : ℝ≥0∞) = ENNReal.ofReal S⁻¹ * ENNReal.ofReal S := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le), inv_mul_cancel₀ hS_pos.ne',
            ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal S⁻¹ * ∑ j ∈ Finset.Icc M K, rieszMutualEnergy n α (γ j) ε :=
          mul_le_mul_of_nonneg_left hsum_ge zero_le
  have hpot_σ_all : ∀ z : E, rieszPotential n α σ z ≤ ENNReal.ofReal (Cq + 1) := fun z ↦ by
    dsimp only [σ]; rw [rieszPotential_smul, rieszPotential_def, hlint_fsum]
    have hsum_le : ∑ j ∈ Finset.Icc M K, rieszPotential n α (γ j) z ≤
        ENNReal.ofReal (Cq * S + 3) := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc M K) ↦ hγ_pot_z j z
      rw [Finset.sum_add_distrib] at h1
      have hpart1 : ∑ j ∈ Finset.Icc M K, ENNReal.ofReal (Cq * aj j) = ENNReal.ofReal (Cq * S) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hCq_pos.le (haj_nn j)),
          ← Finset.mul_sum]
      have hpart2 : (∑ j ∈ Finset.Icc M K,
          if |((j : ℤ) - Int.floor (Real.log ‖z - y‖ / Real.log q))| ≤ 1 ∧ z ≠ y
          then (1 : ℝ≥0∞) else 0) ≤ 3 := by
        by_cases hzy : z = y
        · simp [hzy]
        · let j₀ : ℤ := Int.floor (Real.log ‖z - y‖ / Real.log q)
          have hsub_fin : (Finset.Icc M K).filter
              (fun j : ℕ ↦ |((j : ℤ) - j₀)| ≤ 1 ∧ z ≠ y) ⊆
              ({Int.toNat (j₀ - 1), Int.toNat j₀, Int.toNat (j₀ + 1)} : Finset ℕ) := by
            intro j hj; rw [Finset.mem_filter] at hj
            have habs := abs_le.mp hj.2.1
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have hcard_le : ((Finset.Icc M K).filter
              (fun j : ℕ ↦ |((j : ℤ) - j₀)| ≤ 1 ∧ z ≠ y)).card ≤ 3 :=
            (Finset.card_le_card hsub_fin).trans
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (by simp))))
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact Nat.cast_le.mpr hcard_le
      calc ∑ j ∈ Finset.Icc M K, rieszPotential n α (γ j) z
          ≤ ENNReal.ofReal (Cq * S) + 3 := h1.trans (add_le_add hpart1.le hpart2)
        _ = ENNReal.ofReal (Cq * S + 3) := by
            rw [ENNReal.ofReal_add (mul_nonneg hCq_pos.le hS_pos.le) zero_le_three,
              ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal S⁻¹ * ∑ j ∈ Finset.Icc M K, rieszPotential n α (γ j) z
        ≤ ENNReal.ofReal S⁻¹ * ENNReal.ofReal (Cq * S + 3) :=
          mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = ENNReal.ofReal (Cq + 3 / S) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le)]; congr 1; field_simp [hS_pos.ne']
      _ ≤ ENNReal.ofReal (Cq + 1) := ENNReal.ofReal_le_ofReal (by
          have : 3 / S ≤ 1 := (div_le_one hS_pos).mpr (by linarith); linarith)
  have hpot_σ_out : ∀ z ∈ (closedBall y (q ^ N))ᶜ,
      rieszPotential n α σ z ≤ ENNReal.ofReal (1 / 4) := fun z hz ↦ by
    have hz_gt : q ^ N < ‖z - y‖ := by
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm] at hz; exact not_le.mp hz
    dsimp only [σ]; rw [rieszPotential_smul, rieszPotential_def, hlint_fsum]
    have hterm : ∀ j ∈ Finset.Icc M K,
        rieszPotential n α (γ j) z ≤
          ENNReal.ofReal ((D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) * aj j) :=
      fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hconc := (hγ_mem j).isConcentratedOn_closure hα0 hαn
        have hsub_cl : closure (Aj j) ⊆ closedBall y (q ^ (N + 2)) :=
          isClosed_closedBall.closure_subset_iff.mpr fun x hx ↦ by
            rw [mem_closedBall, dist_eq_norm]
            exact hx.2.2.trans (pow_le_pow_of_le_one hq.1.le hq.2.le (by omega))
        have hae_cl : ∀ᵐ x ∂(γ j), x ∈ closedBall y (q ^ (N + 2)) :=
          (ae_iff.mpr (isConcentratedOn_iff.mp hconc)).mono fun _ hx ↦ hsub_cl hx
        have hker : ∀ᵐ x ∂(γ j), rieszKernel n α z x ≤ ENNReal.ofReal D_N :=
          hae_cl.mono fun x hx ↦ by
            rw [mem_closedBall, dist_eq_norm] at hx
            have hdist : (1 - q ^ 2) * q ^ N ≤ ‖z - x‖ := by
              have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub z x y
              have hpow_eq : q ^ (N + 2) = q ^ 2 * q ^ N := by rw [pow_add, mul_comm]
              linarith
            have hxz : z ≠ x := fun h ↦ by
              subst h; simp at hdist; linarith [mul_pos h1q2 (pow_pos hq.1 N)]
            rw [rieszKernel_of_ne hxz]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
              (mul_pos h1q2 (pow_pos hq.1 N)) hdist (sub_nonpos.mpr hαn.le))
        have hcap_top : innerRieszCapacity n α (Aj j) ≠ ⊤ :=
          (innerRieszCapacity_lt_top_of_isBounded hαn (hAj_bdd j)).ne
        have hmass_le : (γ j) univ ≤
            ENNReal.ofReal (aj j * q ^ ((M : ℝ) * ((n : ℝ) - α))) := by
          rw [hγ_cap j, ← ENNReal.ofReal_toReal hcap_top]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (innerRieszCapacity n α (Aj j)).toReal
              = aj j * q ^ ((j : ℝ) * ((n : ℝ) - α)) := by
                dsimp only [aj]; exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hq.1 _).ne').symm
            _ ≤ aj j * q ^ ((M : ℝ) * ((n : ℝ) - α)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2.le
                    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.1) (sub_nonneg.mpr hαn.le)))
                  (haj_nn j)
        calc rieszPotential n α (γ j) z
            ≤ ENNReal.ofReal D_N * (γ j) univ :=
              (lintegral_mono_ae hker).trans_eq (lintegral_const _)
          _ ≤ ENNReal.ofReal D_N * ENNReal.ofReal (aj j * q ^ ((M : ℝ) * ((n : ℝ) - α))) :=
              mul_le_mul_of_nonneg_left hmass_le zero_le
          _ = ENNReal.ofReal ((D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) * aj j) := by
              rw [← ENNReal.ofReal_mul hDN_pos.le]; congr 1; ring
    have hsum_le : ∑ j ∈ Finset.Icc M K, rieszPotential n α (γ j) z ≤
        ENNReal.ofReal ((D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) * S) := by
      calc ∑ j ∈ Finset.Icc M K, rieszPotential n α (γ j) z
          ≤ ∑ j ∈ Finset.Icc M K,
              ENNReal.ofReal ((D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) * aj j) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal ((D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) * S) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
              mul_nonneg (mul_nonneg hDN_pos.le (Real.rpow_nonneg hq.1.le _)) (haj_nn j)),
              ← Finset.mul_sum]
    calc ENNReal.ofReal S⁻¹ * ∑ j ∈ Finset.Icc M K, rieszPotential n α (γ j) z
        ≤ ENNReal.ofReal S⁻¹ * ENNReal.ofReal ((D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) * S) :=
          mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = ENNReal.ofReal (D_N * q ^ ((M : ℝ) * ((n : ℝ) - α))) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le)]; congr 1; field_simp [hS_pos.ne']
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hM_out.le
  have hup_σ : rieszMutualEnergy n α σ ε < 1 := by
    have hsplit_int : (∫⁻ z, rieszPotential n α σ z ∂ε) =
        (∫⁻ z in closedBall y (q ^ N), rieszPotential n α σ z ∂ε) +
          (∫⁻ z in (closedBall y (q ^ N))ᶜ, rieszPotential n α σ z ∂ε) :=
      (lintegral_add_compl (rieszPotential n α σ) measurableSet_closedBall).symm
    rw [rieszMutualEnergy_comm, rieszMutualEnergy_def, hsplit_int]
    have h1 : (∫⁻ z in closedBall y (q ^ N), rieszPotential n α σ z ∂ε) ≤
        ENNReal.ofReal ((ε (closedBall y (q ^ N))).toReal * (Cq + 1)) := by
      calc (∫⁻ z in closedBall y (q ^ N), rieszPotential n α σ z ∂ε)
          ≤ ∫⁻ _ in closedBall y (q ^ N), ENNReal.ofReal (Cq + 1) ∂ε :=
            setLIntegral_mono' measurableSet_closedBall fun z _ ↦ hpot_σ_all z
        _ = ENNReal.ofReal (Cq + 1) * ε (closedBall y (q ^ N)) := setLIntegral_const _ _
        _ = ENNReal.ofReal ((ε (closedBall y (q ^ N))).toReal * (Cq + 1)) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top ε _)]
            rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    have h2 : (∫⁻ z in (closedBall y (q ^ N))ᶜ, rieszPotential n α σ z ∂ε) ≤
        ENNReal.ofReal (1 / 4) := by
      calc (∫⁻ z in (closedBall y (q ^ N))ᶜ, rieszPotential n α σ z ∂ε)
          ≤ ∫⁻ _ in (closedBall y (q ^ N))ᶜ, ENNReal.ofReal (1 / 4) ∂ε :=
            setLIntegral_mono' measurableSet_closedBall.compl hpot_σ_out
        _ = ENNReal.ofReal (1 / 4) * ε (closedBall y (q ^ N))ᶜ := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (1 / 4) * 1 :=
            mul_le_mul_of_nonneg_left ((measure_mono (subset_univ _)).trans hε_univ) zero_le
        _ = ENNReal.ofReal (1 / 4) := mul_one _
    calc (∫⁻ z in closedBall y (q ^ N), rieszPotential n α σ z ∂ε) +
          (∫⁻ z in (closedBall y (q ^ N))ᶜ, rieszPotential n α σ z ∂ε)
        ≤ ENNReal.ofReal ((ε (closedBall y (q ^ N))).toReal * (Cq + 1)) +
            ENNReal.ofReal (1 / 4) := add_le_add h1 h2
      _ = ENNReal.ofReal ((ε (closedBall y (q ^ N))).toReal * (Cq + 1) + 1 / 4) :=
          (ENNReal.ofReal_add
            (mul_nonneg ENNReal.toReal_nonneg (by positivity)) (by positivity)).symm
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
      _ = 1 := ENNReal.ofReal_one
  exact not_lt.mpr hlow_σ hup_σ

/-- **Zero–one law for the center atom of inner $\alpha$-harmonic measure**: at every point
$y \in \mathbb{R}^n$ that is not inner $\alpha$-regular for $A \subseteq \mathbb{R}^n$,
$\varepsilon_y^A(\{y\}) = 0$. -/
theorem innerHarmonicMeasure_singleton_eq_zero_of_not_isInnerRieszRegular {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n))
    (hreg : ¬ IsInnerRieszRegular n α A y) :
    innerHarmonicMeasure n α A y {y} = 0 := by
  rw [isInnerRieszRegular_iff] at hreg
  let ε := innerHarmonicMeasure n α A y
  have hε_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A y
  have hε_univ : ε univ ≤ 1 := measure_univ_innerHarmonicMeasure_le hα0 hα2 hαn A y
  have := hε_adm.isLocallyFiniteMeasure
  let c : ℝ≥0∞ := ε {y}
  let ρ : Measure (EuclideanSpace ℝ (Fin n)) := ε.restrict {y}ᶜ
  have hε_decomp : c • Measure.dirac y + ρ = ε := by
    have h := Measure.restrict_add_restrict_compl (μ := ε) (measurableSet_singleton y)
    rwa [Measure.restrict_singleton] at h
  have hc_le1 : c ≤ 1 := (measure_mono (subset_univ _)).trans hε_univ
  have hc_lt1 : c < 1 := by
    refine lt_of_le_of_ne hc_le1 fun hc1 ↦ hreg ?_
    have hρ0 : ρ = 0 := by
      have hsum := measure_add_measure_compl (μ := ε) (measurableSet_singleton y)
      have hρu : ρ univ = ε {y}ᶜ := by dsimp only [ρ]; rw [Measure.restrict_apply_univ]
      have hρ_univ0 : ρ univ = 0 := by
        rw [hρu]
        have h1 : (1 : ℝ≥0∞) + ε {y}ᶜ ≤ 1 + 0 := by
          calc (1 : ℝ≥0∞) + ε {y}ᶜ = c + ε {y}ᶜ := by rw [hc1]
            _ = ε univ := hsum
            _ ≤ 1 + 0 := by rw [add_zero]; exact hε_univ
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h1)
      exact Measure.measure_univ_eq_zero.mp hρ_univ0
    change ε = Measure.dirac y
    rw [← hε_decomp, hc1, hρ0, one_smul, add_zero]
  have hc_top : c ≠ ⊤ := (hc_lt1.trans ENNReal.one_lt_top).ne
  by_contra hc_pos
  have hc_gt0 : 0 < c := pos_iff_ne_zero.mpr hc_pos
  have htop : rieszPotential n α ε y = ⊤ := by
    rw [← hε_decomp, rieszPotential_add, rieszPotential_smul, rieszPotential_dirac,
      rieszKernel_diag_eq_top hαn y, ENNReal.mul_top hc_pos, top_add]
  have h1c_pos : 0 < 1 - c := tsub_pos_of_lt hc_lt1
  have h1c_top : 1 - c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hρ_le : ∀ x : EuclideanSpace ℝ (Fin n),
      rieszPotential n α ρ x ≤ (1 - c) * rieszKernel n α x y := fun x ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · rw [rieszKernel_diag_eq_top hαn, ENNReal.mul_top h1c_pos.ne']; exact le_top
    · have hker_top : rieszKernel n α x y ≠ ⊤ := (rieszKernel_lt_top_iff hαn).mpr hxy |>.ne
      have hsum : c * rieszKernel n α x y + rieszPotential n α ρ x ≤
          c * rieszKernel n α x y + (1 - c) * rieszKernel n α x y := by
        rw [← add_mul, add_tsub_cancel_of_le hc_le1, one_mul,
          ← rieszPotential_dirac n α y x, ← rieszPotential_smul, ← rieszPotential_add,
          hε_decomp, rieszPotential_dirac]
        exact rieszPotential_innerHarmonicMeasure_le hα0 hα2 hαn A y x
      exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hc_top hker_top)).mp hsum
  let σ : Measure (EuclideanSpace ℝ (Fin n)) := (1 - c)⁻¹ • kelvinTransform α y ρ
  have hρ_adm : IsRieszAdmissible n α ρ := hε_adm.restrict {y}ᶜ
  have hσ_adm : IsRieszAdmissible n α σ :=
    (hρ_adm.kelvinTransform hα0 hαn y).smul (ENNReal.inv_ne_top.mpr h1c_pos.ne')
  have hσ_ne : NearlyEverywhereOn n α (invertedSet y A)
      (fun z ↦ 1 ≤ rieszPotential n α σ z) := by
    have heq_A := nearlyEverywhereOn_rieszPotential_innerHarmonicMeasure_eq hα0 hα2 hαn A y
    have hρ_ne : NearlyEverywhereOn n α A
        (fun x ↦ x ≠ y → (1 - c) * rieszKernel n α x y ≤ rieszPotential n α ρ x) := by
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq heq_A)
      intro x ⟨hxA, hx_not⟩
      refine ⟨hxA, fun hpot ↦ hx_not fun hxy ↦ ?_⟩
      have hker_top : rieszKernel n α x y ≠ ⊤ := (rieszKernel_lt_top_iff hαn).mpr hxy |>.ne
      have hsum : c * rieszKernel n α x y + (1 - c) * rieszKernel n α x y =
          c * rieszKernel n α x y + rieszPotential n α ρ x := by
        rw [← add_mul, add_tsub_cancel_of_le hc_le1, one_mul,
          ← rieszPotential_dirac n α y x, ← rieszPotential_smul, ← rieszPotential_add,
          hε_decomp, rieszPotential_dirac, hpot]
      exact ((ENNReal.add_right_inj (ENNReal.mul_ne_top hc_top hker_top)).mp hsum).le
    rw [nearlyEverywhereOn_invertedSet_iff hα0 hαn y A, nearlyEverywhereOn_iff]
    let B_split : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun m ↦ if m = 0 then {y} else {y}ᶜ
    have hB_meas : ∀ m : ℕ, MeasurableSet (B_split m) := fun m ↦ by
      dsimp only [B_split]; split_ifs
      · exact measurableSet_singleton y
      · exact (measurableSet_singleton y).compl
    let F_s : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ A | ¬ (1 ≤ rieszPotential n α σ (sphereInversion y x))}
    have hsub_s : F_s ⊆ ⋃ m : ℕ, F_s ∩ B_split m := fun x hx ↦ by
      rcases eq_or_ne x y with rfl | hxy
      · exact mem_iUnion.mpr ⟨0, hx, by simp [B_split]⟩
      · exact mem_iUnion.mpr ⟨1, hx, by simp [B_split, hxy]⟩
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub_s).trans_eq
      (innerRieszCapacity_iUnion_inter_borel_eq_zero (A := F_s) hα0 hαn hB_meas fun m ↦ ?_))
    dsimp only [B_split]; split_ifs
    · exact nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono inter_subset_right).trans_eq
        (innerRieszCapacity_singleton hαn y))
    · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hρ_ne)
      intro x hx
      have hxA : x ∈ A := hx.1.1
      have hx_not : ¬ (1 ≤ rieszPotential n α σ (sphereInversion y x)) := hx.1.2
      have hxy : x ≠ y := by simpa [B_split] using hx.2
      refine ⟨hxA, fun himpl ↦ hx_not ?_⟩
      rw [rieszPotential_smul, rieszPotential_kelvinTransform_sphereInversion hαn hxy,
        Measure.restrict_restrict (measurableSet_singleton y).compl, inter_self]
      have hcancel1 : (1 - c)⁻¹ * (1 - c) = 1 := ENNReal.inv_mul_cancel h1c_pos.ne' h1c_top
      have hcancel2 : ‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x y = 1 := by
        have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        rw [rieszKernel_def, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
          ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add hpos, sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
      calc (1 : ℝ≥0∞) = (1 - c)⁻¹ * ((1 - c) * 1) := by rw [mul_one, hcancel1]
        _ = (1 - c)⁻¹ * (‖x - y‖ₑ ^ ((n : ℝ) - α) * ((1 - c) * rieszKernel n α x y)) := by
            congr 1; rw [mul_left_comm, hcancel2, mul_one]
        _ ≤ (1 - c)⁻¹ * (‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszPotential n α ρ x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (himpl hxy) zero_le) zero_le
  let νσ : Measure (EuclideanSpace ℝ (Fin n)) := kelvinTransform α y σ
  have hνσ_adm : IsRieszAdmissible n α νσ := hσ_adm.kelvinTransform hα0 hαn y
  have hνσ_eq : νσ = (1 - c)⁻¹ • ρ := by
    dsimp only [νσ, σ]
    rw [kelvinTransform_smul, kelvinTransform_kelvinTransform,
      Measure.restrict_restrict (measurableSet_singleton y).compl, inter_self]
  have hνσ_mem : νσ ∈ BalayageSuperharmonicClass n α A (Measure.dirac y) := by
    refine ⟨hνσ_adm, ?_⟩
    have hne_back := (nearlyEverywhereOn_invertedSet_iff hα0 hαn y A
      (fun z ↦ 1 ≤ rieszPotential n α σ z)).mp hσ_ne
    let B_split : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun m ↦ if m = 0 then {y} else {y}ᶜ
    have hB_meas : ∀ m : ℕ, MeasurableSet (B_split m) := fun m ↦ by
      dsimp only [B_split]; split_ifs
      · exact measurableSet_singleton y
      · exact (measurableSet_singleton y).compl
    let F_u : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ A | ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α νσ x)}
    have hsub_u : F_u ⊆ ⋃ m : ℕ, F_u ∩ B_split m := fun x hx ↦ by
      rcases eq_or_ne x y with rfl | hxy
      · exact mem_iUnion.mpr ⟨0, hx, by simp [B_split]⟩
      · exact mem_iUnion.mpr ⟨1, hx, by simp [B_split, hxy]⟩
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub_u).trans_eq
      (innerRieszCapacity_iUnion_inter_borel_eq_zero (A := F_u) hα0 hαn hB_meas fun m ↦ ?_))
    dsimp only [B_split]; split_ifs
    · exact nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono inter_subset_right).trans_eq
        (innerRieszCapacity_singleton hαn y))
    · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hne_back)
      intro x hx
      have hxA : x ∈ A := hx.1.1
      have hx_not : ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α νσ x) := hx.1.2
      have hxy : x ≠ y := by simpa [B_split] using hx.2
      refine ⟨hxA, fun himpl ↦ hx_not ?_⟩
      have hσ_y0 : σ {y} = 0 := by
        dsimp only [σ]
        rw [_root_.smul_apply, kelvinTransform_singleton_center, smul_zero]
      calc rieszPotential n α (Measure.dirac y) x
          = rieszKernel n α x y := rieszPotential_dirac n α y x
        _ = ‖x - y‖ₑ ^ (α - (n : ℝ)) * 1 := by
            rw [rieszKernel_def, mul_one]
        _ ≤ ‖x - y‖ₑ ^ (α - (n : ℝ)) * rieszPotential n α σ (sphereInversion y x) :=
            mul_le_mul_of_nonneg_left himpl zero_le
        _ = rieszPotential n α (kelvinTransform α y σ) x :=
            (rieszPotential_kelvinTransform_of_ne_of_singleton_eq_zero hαn hxy hσ_y0).symm
  exact absurd (by
    have hmin := rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn A
      (isRieszAdmissible_dirac hα0 hαn y) hνσ_mem
    refine eq_of_rieszPotential_eq hα0 hα2 hαn hε_adm (isRieszAdmissible_dirac hα0 hαn y)
      fun x ↦ le_antisymm
        ((rieszPotential_innerHarmonicMeasure_le hα0 hα2 hαn A y x).trans_eq
          (rieszPotential_dirac n α y x).symm) ?_
    rcases eq_or_ne x y with rfl | hxy
    · rw [rieszPotential_dirac n α x x, rieszKernel_diag_eq_top hαn x, htop]
    · have hx_min := hmin x
      rw [hνσ_eq, rieszPotential_smul] at hx_min
      have hdecomp_x : rieszPotential n α ε x =
          c * rieszKernel n α x y + rieszPotential n α ρ x := by
        rw [← hε_decomp, rieszPotential_add, rieszPotential_smul, rieszPotential_dirac]
      change rieszPotential n α ε x ≤ _ at hx_min
      rw [hdecomp_x] at hx_min
      have hker_top : rieszKernel n α x y ≠ ⊤ := (rieszKernel_lt_top_iff hαn).mpr hxy |>.ne
      have hρx_top : rieszPotential n α ρ x ≠ ⊤ :=
        ((hρ_le x).trans_lt (ENNReal.mul_lt_top h1c_top.lt_top hker_top.lt_top)).ne
      have hmul_1c := mul_le_mul_right hx_min (1 - c)
      rw [mul_add, ENNReal.mul_inv_cancel_left h1c_pos.ne' h1c_top] at hmul_1c
      have hrhs_split : rieszPotential n α ρ x =
          (1 - c) * rieszPotential n α ρ x + c * rieszPotential n α ρ x := by
        rw [← add_mul, tsub_add_cancel_of_le hc_le1, one_mul]
      conv_rhs at hmul_1c => rw [hrhs_split]
      have hfin_left : (1 - c) * rieszPotential n α ρ x ≠ ⊤ :=
        ENNReal.mul_ne_top h1c_top hρx_top
      conv_rhs at hmul_1c => rw [add_comm]
      have hcancel_add : (1 - c) * (c * rieszKernel n α x y) ≤
          c * rieszPotential n α ρ x :=
        (ENNReal.add_le_add_iff_right hfin_left).mp hmul_1c
      rw [mul_left_comm] at hcancel_add
      have hρ_ge : (1 - c) * rieszKernel n α x y ≤ rieszPotential n α ρ x :=
        (ENNReal.mul_le_mul_iff_right hc_gt0.ne' hc_top).mp hcancel_add
      have hρ_eq : rieszPotential n α ρ x = (1 - c) * rieszKernel n α x y :=
        le_antisymm (hρ_le x) hρ_ge
      rw [rieszPotential_dirac]
      change rieszKernel n α x y ≤ rieszPotential n α ε x
      rw [hdecomp_x, hρ_eq, ← add_mul, add_tsub_cancel_of_le hc_le1, one_mul]) hreg

/-- **Wiener-type criterion for inner $\alpha$-regularity** (Section 3, Eq. `\label{w}`): for any
$q \in (0, 1)$, $y \notin A^r$ if and only if
$\sum_{j \in \mathbb{N}} c_\alpha(A_j) / q^{j(n - \alpha)} < \infty$, where
$A_j := A \cap \{x \in \mathbb{R}^n : q^{j+1} < \|x - y\| \le q^j\}$. -/
theorem notMem_innerRieszRegularPoints_iff_summable {n : ℕ} {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (hq : q ∈ Ioo (0 : ℝ) 1)
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    y ∉ innerRieszRegularPoints n α A ↔
      Summable (fun j : ℕ ↦
        (innerRieszCapacity n α
          (A ∩ {x | q ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j})).toReal /
            q ^ ((j : ℝ) * ((n : ℝ) - α))) := by
  rw [mem_innerRieszRegularPoints_iff]
  refine ⟨fun hnot_reg ↦ summable_wiener_of_singleton_eq_zero hα0 hα2 hαn hq A y
      (innerHarmonicMeasure_singleton_eq_zero_of_not_isInnerRieszRegular hα0 hα2 hαn A y hnot_reg),
    fun hsum ↦ not_isInnerRieszRegular_of_summable hα0 hα2 hαn hq A y hsum⟩

/-- Every inner $\alpha$-irregular point for $A$ lies in the Euclidean boundary $\partial A$
(Section 3, line 457). -/
theorem innerRieszIrregularPoints_subset_frontier {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszIrregularPoints n α A ⊆ frontier A := by
  intro y ⟨hy_cl, hy_nreg⟩; refine ⟨hy_cl, fun hy_int ↦ hy_nreg ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
  let B := closedBall y (r / 2)
  have hBA : B ⊆ A := (closedBall_subset_ball (half_lt_self hr_pos)).trans
    (hr_sub.trans interior_subset)
  suffices hyB : IsInnerRieszRegular n α B y from
    mem_innerRieszRegularPoints_iff.mpr (isInnerRieszRegular_mono_set hα0 hα2 hαn hBA hyB)
  by_contra hyB_not
  have hsum := (notMem_innerRieszRegularPoints_iff_summable hα0 hα2 hαn
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) B y).mp hyB_not
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ ≤ 1}
  have hS₀_pos : 0 < innerRieszCapacity n α S₀ := by
    have hn_pos : 0 < n := Nat.cast_pos.mp (hα0.trans hαn)
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (3 / 4 : ℝ)
    have hball_sub : closedBall e₀ (1 / 8) ⊆ S₀ := by
      intro x hx; rw [mem_closedBall, dist_eq_norm] at hx
      have he₀ : ‖e₀‖ = 3 / 4 := by simp [e₀, PiLp.norm_single]
      refine ⟨?_, ?_⟩
      · have h1 : ‖e₀‖ ≤ ‖x - e₀‖ + ‖x‖ := by
          have h2 : e₀ = (e₀ - x) + x := (sub_add_cancel e₀ x).symm
          calc ‖e₀‖ = ‖(e₀ - x) + x‖ := congrArg norm h2
            _ ≤ ‖e₀ - x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x - e₀‖ + ‖x‖ := by rw [norm_sub_rev]
        linarith
      · have h1 : ‖x‖ ≤ ‖x - e₀‖ + ‖e₀‖ := (norm_le_insert' x e₀).trans_eq (add_comm _ _)
        linarith
    have hfin := isFiniteRieszEnergy_volume_restrict_closedBall hα0 hαn e₀ (1 / 8)
    have hv_pos : 0 < volume (closedBall e₀ (1 / 8)) :=
      measure_closedBall_pos volume e₀ (by norm_num)
    have hv_top : volume (closedBall e₀ (1 / 8)) < ⊤ := measure_closedBall_lt_top
    let μ₀ := (volume (closedBall e₀ (1 / 8)))⁻¹ • volume.restrict (closedBall e₀ (1 / 8))
    have hμ₀_fin : IsFiniteRieszEnergy n α μ₀ := hfin.smul (ENNReal.inv_ne_top.mpr hv_pos.ne')
    have hS₀_meas : MeasurableSet S₀ :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hμ₀_conc : IsConcentratedOn μ₀ S₀ := by
      rw [isConcentratedOn_iff]; dsimp only [μ₀]
      have hemp_sdiff : closedBall e₀ (1 / 8) ∩ S₀ᶜ = ∅ := by
        rw [inter_comm, ← sdiff_eq_compl_inter, sdiff_eq_empty.mpr hball_sub]
      rw [_root_.smul_apply, Measure.restrict_apply hS₀_meas.compl, inter_comm,
        hemp_sdiff, measure_empty, smul_zero]
    have hμ₀_1 : μ₀ univ = 1 := by
      dsimp only [μ₀]; rw [_root_.smul_apply, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hv_pos.ne' hv_top.ne
    rw [innerRieszCapacity_def]
    have hle : (rieszEnergy n α μ₀)⁻¹ ≤
        ⨆ (μ) (_ : IsFiniteRieszEnergy n α μ) (_ : IsConcentratedOn μ S₀) (_ : μ univ = 1),
          (rieszEnergy n α μ)⁻¹ :=
      (le_iSup (fun _ : μ₀ univ = 1 ↦ (rieszEnergy n α μ₀)⁻¹) hμ₀_1).trans
        ((le_iSup (fun _ : IsConcentratedOn μ₀ S₀ ↦
            ⨆ (_ : μ₀ univ = 1), (rieszEnergy n α μ₀)⁻¹) hμ₀_conc).trans
          ((le_iSup (fun _ : IsFiniteRieszEnergy n α μ₀ ↦
              ⨆ (_ : IsConcentratedOn μ₀ S₀) (_ : μ₀ univ = 1),
                (rieszEnergy n α μ₀)⁻¹) hμ₀_fin).trans
            (le_iSup (fun μ ↦ ⨆ (_ : IsFiniteRieszEnergy n α μ)
              (_ : IsConcentratedOn μ S₀) (_ : μ univ = 1), (rieszEnergy n α μ)⁻¹) μ₀)))
    exact lt_of_lt_of_le (ENNReal.inv_pos.mpr hμ₀_fin.rieszEnergy_lt_top.ne) hle
  have hS₀_top : innerRieszCapacity n α S₀ ≠ ⊤ :=
    (innerRieszCapacity_lt_top_of_isBounded hαn ((isBounded_closedBall (x := 0) (r := 1)).subset
      fun _ hx ↦ by rw [mem_closedBall, dist_zero_right]; exact hx.2)).ne
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hr_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hterm_eq : ∀ j ≥ N,
      (innerRieszCapacity n α
        (B ∩ {x | (1 / 2 : ℝ) ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ (1 / 2 : ℝ) ^ j})).toReal /
          (1 / 2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) = (innerRieszCapacity n α S₀).toReal := by
    intro j hj
    have hj_le : (1 / 2 : ℝ) ^ j ≤ r / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans hN.le
    have hset_eq : B ∩ {x | (1 / 2 : ℝ) ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ (1 / 2 : ℝ) ^ j} =
        (· + y) '' (((1 / 2 : ℝ) ^ j • ·) '' S₀) := by
      ext x
      simp only [B, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_image, mem_ofPred_eq, S₀]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, ?_⟩
      · refine ⟨(1 / 2 : ℝ) ^ j • (((1 / 2 : ℝ) ^ j)⁻¹ • (x - y)),
          ⟨((1 / 2 : ℝ) ^ j)⁻¹ • (x - y), ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (by positivity),
            lt_inv_mul_iff₀ (pow_pos (by norm_num) j), ← pow_succ]; exact h1
        · rw [norm_smul, Real.norm_of_nonneg (by positivity),
            inv_mul_le_iff₀ (pow_pos (by norm_num) j), mul_one]; exact h2
        · rw [smul_smul, mul_inv_cancel₀ (pow_pos (by norm_num) j).ne', one_smul, sub_add_cancel]
      · rintro ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩
        have hnorm : ‖((1 / 2 : ℝ) ^ j • u + y) - y‖ = (1 / 2 : ℝ) ^ j * ‖u‖ := by
          rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        refine ⟨?_, ?_, ?_⟩
        · rw [hnorm]; exact (mul_le_of_le_one_right (by positivity) hu2).trans hj_le
        · rw [hnorm, pow_succ]; exact mul_lt_mul_of_pos_left hu1 (pow_pos (by norm_num) j)
        · rw [hnorm]; exact mul_le_of_le_one_right (by positivity) hu2
    rw [hset_eq, innerRieszCapacity_translate,
      innerRieszCapacity_smul α (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_natCast (1 / 2 : ℝ) j, ← Real.rpow_mul (by norm_num),
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']
  have hlim0 := hsum.tendsto_atTop_zero
  have hlim_c : Tendsto (fun j : ℕ ↦
      (innerRieszCapacity n α
        (B ∩ {x | (1 / 2 : ℝ) ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ (1 / 2 : ℝ) ^ j})).toReal /
          (1 / 2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α))) atTop
      (𝓝 (innerRieszCapacity n α S₀).toReal) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun j hj ↦ (hterm_eq j hj).symm⟩)
  exact (ENNReal.toReal_pos hS₀_pos.ne' hS₀_top).ne' (tendsto_nhds_unique hlim_c hlim0)

end Papers.arxiv_2202_12418
