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

public import Papers.arxiv_2202_12418.InnerRieszCapacity
public import Papers.arxiv_2202_12418.PotentialUniqueness

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Excessive Representation, Monotone Net Convergence, and Complete Maximum Principle

This module builds on `Papers.arxiv_2202_12418.InnerRieszCapacity` and
`Papers.arxiv_2202_12418.PotentialUniqueness` to establish the potential-theoretic pillars for
$\alpha$-Riesz potentials ($0 < \alpha \le 2$, $\alpha < n$) on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Finite-energy domination and countable separating family in $\mathcal{E}^+_\alpha$**:
   domination of self-energy by potential domination, and existence of a sequence
   $(\nu_j)_{j \in \mathbb{N}} \subset \mathcal{E}^+_\alpha$ whose mutual energies separate all
   measures in $\mathfrak{M}^+$.
2. **Lower semicontinuity of $P_t u$ and Hunt's excessive representation theorem**: preservation of
   lower semicontinuity by `stableSemigroupOp`, and unique Riesz-potential representation
   $w = \kappa_\alpha \mu_0$ ($\mu_0 \in \mathfrak{M}^+$) for every lower semicontinuous
   $P_t$-excessive function dominated by the potential of some $\nu \in \mathfrak{M}^+$.
3. **Directed monotone net convergence, minimum of potentials, and finite-energy approximation**:
   pointwise and vague convergence of upward-directed potential nets dominated in $\mathfrak{M}^+$,
   Riesz-potential representation of $\min(\kappa_\alpha \mu_1, \kappa_\alpha \mu_2 + q)$, and
   monotone approximation of any $\mu \in \mathfrak{M}^+$ by a sequence in $\mathcal{E}^+_\alpha$.
4. **Complete maximum principle and polarity of the infinite-potential locus**: the complete maximum
   principle (along with the domination and Frostman maximum principles), inner $\alpha$-Riesz
   polarity $c_\alpha(\{\kappa_\alpha \mu = \infty\}) = 0$ for $\mu \in \mathfrak{M}^+$, and
   nearly-everywhere finiteness of signed Riesz potentials $\kappa_\alpha \xi$ for
   $\xi \in \mathfrak{M}$.

## Main declarations
* `Papers.arxiv_2202_12418.rieszEnergy_le_of_rieszPotential_le`,
  `Papers.arxiv_2202_12418.isFiniteRieszEnergy_of_rieszPotential_le`,
  `Papers.arxiv_2202_12418.exists_seq_isFiniteRieszEnergy_separating_rieszAdmissible`,
  `Papers.arxiv_2202_12418.eq_of_rieszMutualEnergy_eq_forall_isFiniteRieszEnergy`
* `Papers.arxiv_2202_12418.lowerSemicontinuous_stableSemigroupOp`,
  `Papers.arxiv_2202_12418.exists_isRieszAdmissible_of_excessive`
* `Papers.arxiv_2202_12418.exists_isRieszAdmissible_tendsto_of_monotone_net`,
  `Papers.arxiv_2202_12418.exists_rieszPotential_eq_min`,
  `Papers.arxiv_2202_12418.exists_rieszPotential_eq_min_add_const`,
  `Papers.arxiv_2202_12418.exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto`
* `Papers.arxiv_2202_12418.rieszPotential_le_add_of_ae_le`,
  `Papers.arxiv_2202_12418.rieszPotential_le_add_ofReal_of_ae_le`,
  `Papers.arxiv_2202_12418.rieszPotential_ereal_le_add_of_ae_le`,
  `Papers.arxiv_2202_12418.rieszPotential_le_of_ae_le`,
  `Papers.arxiv_2202_12418.rieszPotential_le_const_of_ae_le`
* `Papers.arxiv_2202_12418.innerRieszCapacity_rieszPotential_eq_top`,
  `Papers.arxiv_2202_12418.nearlyEverywhereOn_rieszPotential_lt_top`,
  `Papers.arxiv_2202_12418.nearlyEverywhereOn_rieszPotential_posPart_and_negPart_lt_top`,
  `Papers.arxiv_2202_12418.nearlyEverywhereOn_rieszSignedPotential_ne_top_and_ne_bot`

## Source correspondence
* Section 1, `\label{intr}` (polarity of $\{\kappa_\alpha \mu = \infty\}$ and nearly-everywhere
  finiteness of $\kappa_\alpha \xi$ for $\xi \in \mathfrak{M}$):
  `innerRieszCapacity_rieszPotential_eq_top`, `nearlyEverywhereOn_rieszPotential_lt_top`,
  `nearlyEverywhereOn_rieszPotential_posPart_and_negPart_lt_top`,
  `nearlyEverywhereOn_rieszSignedPotential_ne_top_and_ne_bot`.
* Section 2, Theorem `\label{3.9}`:
  `lowerSemicontinuous_stableSemigroupOp`, `exists_isRieszAdmissible_of_excessive`,
  `exists_isRieszAdmissible_tendsto_of_monotone_net`.
* Section 2, Theorem `\label{dom}` (complete maximum, domination, and Frostman
  maximum principles): `rieszPotential_le_add_of_ae_le`, `rieszPotential_le_add_ofReal_of_ae_le`,
  `rieszPotential_ereal_le_add_of_ae_le`, `rieszPotential_le_of_ae_le`,
  `rieszPotential_le_const_of_ae_le`.
* Section 3, Theorem `\label{th-bal}`(b), Eq. `\label{eq-mon}`, and Footnote 8
  (minimum of potentials and monotone finite-energy approximation):
  `rieszEnergy_le_of_rieszPotential_le`, `isFiniteRieszEnergy_of_rieszPotential_le`,
  `exists_rieszPotential_eq_min`, `exists_rieszPotential_eq_min_add_const`,
  `exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto`.
* Section 3, Remark 3.9 (countable separating family in $\mathcal{E}^+_\alpha$):
  `exists_seq_isFiniteRieszEnergy_separating_rieszAdmissible`,
  `eq_of_rieszMutualEnergy_eq_forall_isFiniteRieszEnergy`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

/-! ### 1. Finite-energy domination and countable separating family in $\mathcal{E}^+_\alpha$ -/

/-- Self-energy monotonicity under pointwise potential domination for s-finite Borel measures:
if $\kappa_\alpha \rho \le \kappa_\alpha \sigma$ everywhere on $\mathbb{R}^n$, then
$\kappa_\alpha(\rho, \rho) \le \kappa_\alpha(\sigma, \sigma)$. -/
theorem rieszEnergy_le_of_rieszPotential_le {n : ℕ} {α : ℝ}
    {ρ σ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite ρ] [SFinite σ]
    (hle : ∀ x, rieszPotential n α ρ x ≤ rieszPotential n α σ x) :
    rieszEnergy n α ρ ≤ rieszEnergy n α σ := by
  calc rieszEnergy n α ρ = ∫⁻ x, rieszPotential n α ρ x ∂ρ := rfl
    _ ≤ ∫⁻ x, rieszPotential n α σ x ∂ρ := lintegral_mono hle
    _ = rieszMutualEnergy n α σ ρ := rieszMutualEnergy_comm ρ σ
    _ ≤ ∫⁻ x, rieszPotential n α σ x ∂σ := lintegral_mono hle
    _ = rieszEnergy n α σ := rfl

/-- If $\rho \in \mathfrak{M}^+$ has potential dominated everywhere by the potential of
$\sigma \in \mathcal{E}^+_\alpha$, then $\rho \in \mathcal{E}^+_\alpha$. -/
theorem isFiniteRieszEnergy_of_rieszPotential_le {n : ℕ} {α : ℝ}
    {ρ σ : Measure (EuclideanSpace ℝ (Fin n))}
    (hρ : IsRieszAdmissible n α ρ) (hσ : IsFiniteRieszEnergy n α σ)
    (hle : ∀ x, rieszPotential n α ρ x ≤ rieszPotential n α σ x) :
    IsFiniteRieszEnergy n α ρ := by
  have := hρ.isLocallyFiniteMeasure; have := hσ.isLocallyFiniteMeasure
  exact ⟨hρ.isLocallyFiniteMeasure,
    (rieszEnergy_le_of_rieszPotential_le hle).trans_lt hσ.rieszEnergy_lt_top⟩

private theorem setLIntegral_compact_rieszPotential_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    ∫⁻ z in K, rieszPotential n α μ z ∂volume < ⊤ := by
  obtain ⟨g, hg1, hg2, _, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let χ : C_c(EuclideanSpace ℝ (Fin n), ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
  refine (le_trans ?_ le_rfl).trans_lt (lintegral_ofReal_mul_rieszPotential_lt_top hα0 hαn χ hμ)
  rw [← lintegral_indicator hK.measurableSet]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, show χ z = 1 from hg1 hz, ENNReal.ofReal_one, one_mul]
  · simp [hz]

private theorem isLocallyFiniteMeasure_withDensity_rieszPotential {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    IsLocallyFiniteMeasure (volume.withDensity (rieszPotential n α μ)) :=
  ⟨fun z ↦ ⟨closedBall z 1, closedBall_mem_nhds z one_pos, by
    rw [withDensity_apply _ measurableSet_closedBall]
    exact setLIntegral_compact_rieszPotential_lt_top hα0 hαn (isCompact_closedBall z 1) hμ⟩⟩

private theorem ae_le_of_withDensity_eq {n : ℕ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (hfin₁ : ∀ᵐ z ∂volume, v₁ z < ⊤) (hwd : volume.withDensity v₁ = volume.withDensity v₂) :
    v₁ ≤ᵐ[volume] v₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : ℕ → ℕ → ℕ → Set E := fun k m r ↦
    closedBall (0 : E) k ∩ {z | v₁ z ≤ (r : ℝ≥0∞) ∧ v₂ z + ((m : ℝ≥0∞) + 1)⁻¹ ≤ v₁ z}
  have hT_meas : ∀ k m r, MeasurableSet (T k m r) := fun k m r ↦
    measurableSet_closedBall.inter ((measurableSet_le hv₁ measurable_const).inter
      (measurableSet_le (hv₂.add measurable_const) hv₁))
  have hT_null : ∀ k m r, volume (T k m r) = 0 := fun k m r ↦ by
    let S := T k m r; have hS_meas := hT_meas k m r
    have hS_lt : volume S < ⊤ :=
      (measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top
    have hint_lt : ∫⁻ z in S, v₁ z ∂volume < ⊤ :=
      ((setLIntegral_mono' hS_meas fun z hz ↦ hz.2.1).trans_eq (setLIntegral_const S _)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top r) hS_lt)
    have hint_eq : ∫⁻ z in S, v₂ z ∂volume = ∫⁻ z in S, v₁ z ∂volume := by
      rw [← withDensity_apply _ hS_meas, ← withDensity_apply _ hS_meas, hwd]
    have hadd_le : (∫⁻ z in S, v₂ z ∂volume) + ((m : ℝ≥0∞) + 1)⁻¹ * volume S ≤
        ∫⁻ z in S, v₁ z ∂volume := by
      rw [← setLIntegral_const, ← lintegral_add_left hv₂]
      exact setLIntegral_mono' hS_meas fun z hz ↦ hz.2.2
    rw [hint_eq] at hadd_le
    have heq : (∫⁻ z in S, v₁ z ∂volume) + ((m : ℝ≥0∞) + 1)⁻¹ * volume S =
        (∫⁻ z in S, v₁ z ∂volume) + 0 :=
      le_antisymm (by rwa [add_zero]) (by rw [add_zero]; exact le_self_add)
    have hinv_ne : ((m : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩)
    exact (mul_eq_zero.mp ((ENNReal.add_right_inj hint_lt.ne).mp heq)).resolve_left hinv_ne
  rw [Filter.EventuallyLE, ae_iff]
  have hsub : {z : E | ¬ v₁ z ≤ v₂ z} ⊆
      {z : E | ¬ v₁ z < ⊤} ∪ ⋃ k : ℕ, ⋃ m : ℕ, ⋃ r : ℕ, T k m r := fun z hz ↦ by
    by_cases htop : v₁ z < ⊤
    · right
      have hlt : v₂ z < v₁ z := not_le.mp hz
      have hv₂_top : v₂ z < ⊤ := hlt.trans htop
      have hpos_diff : 0 < (v₁ z).toReal - (v₂ z).toReal :=
        sub_pos.mpr ((ENNReal.toReal_lt_toReal hv₂_top.ne htop.ne).mpr hlt)
      obtain ⟨m, hm⟩ := exists_nat_gt (((v₁ z).toReal - (v₂ z).toReal)⁻¹)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hgap : ((m : ℝ) + 1)⁻¹ ≤ (v₁ z).toReal - (v₂ z).toReal :=
        (inv_le_comm₀ hpos_diff hm1).mp (hm.trans (by linarith)).le
      have h_enn : v₂ z + ((m : ℝ≥0∞) + 1)⁻¹ ≤ v₁ z := by
        have hinv_eq : ((m : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (((m : ℝ) + 1)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos hm1, ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rw [hinv_eq, ← ENNReal.ofReal_toReal hv₂_top.ne, ← ENNReal.ofReal_toReal htop.ne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (inv_nonneg.mpr hm1.le)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hr : v₁ z ≤ (⌈(v₁ z).toReal⌉₊ : ℝ≥0∞) := by
        calc v₁ z = ENNReal.ofReal (v₁ z).toReal := (ENNReal.ofReal_toReal htop.ne).symm
          _ ≤ ENNReal.ofReal (⌈(v₁ z).toReal⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
          _ = (⌈(v₁ z).toReal⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast _
      exact mem_iUnion.mpr ⟨⌈‖z‖⌉₊, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨⌈(v₁ z).toReal⌉₊,
        by simpa [mem_closedBall_zero_iff] using Nat.le_ceil ‖z‖, hr, h_enn⟩⟩⟩
    · exact Or.inl htop
  exact measure_mono_null hsub (measure_union_null (ae_iff.mp hfin₁)
    (measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ measure_iUnion_null (hT_null k m)))

/-- Existence of a sequence $(\nu_j)_{j \in \mathbb{N}}$ in $\mathcal{E}^+_\alpha$ whose mutual
energies separate all admissible measures in $\mathfrak{M}^+$ ($0 < \alpha \le 2$, $\alpha < n$). -/
theorem exists_seq_isFiniteRieszEnergy_separating_rieszAdmissible {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) :
    ∃ νs : ℕ → Measure (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsFiniteRieszEnergy n α (νs j)) ∧
      ∀ {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))},
        IsRieszAdmissible n α μ₁ → IsRieszAdmissible n α μ₂ →
        (∀ j, rieszMutualEnergy n α μ₁ (νs j) = rieszMutualEnergy n α μ₂ (νs j)) →
        μ₁ = μ₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨D, hD⟩ := MeasureTheory.exists_countable_dense_compactlySupported (α := E)
  let φ : ℕ → C_c(E, ℝ) := fun j ↦
    ⟨⟨fun x ↦ max (D j x) 0, (D j).continuous.max continuous_const⟩,
      HasCompactSupport.of_support_subset_isCompact (D j).hasCompactSupport fun x hx ↦
        subset_tsupport (D j) (Function.mem_support.mpr fun h0 ↦
          Function.mem_support.mp hx (by simp [h0]))⟩
  have hφ_nn : ∀ j x, 0 ≤ φ j x := fun _ _ ↦ le_max_right _ _
  have hφ_meas : ∀ j, Measurable (fun z : E ↦ ENNReal.ofReal (φ j z)) :=
    fun j ↦ (map_continuous (φ j)).measurable.ennreal_ofReal
  have hφ_supp : ∀ j, tsupport (φ j : E → ℝ) ⊆ tsupport (D j : E → ℝ) := fun j ↦
    closure_mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by change max (D j x) 0 = 0; simp [h0])
  let νs : ℕ → Measure E := fun j ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (φ j x))
  have hνs_fin : ∀ j, IsFiniteRieszEnergy n α (νs j) := fun j ↦ by
    obtain ⟨R, hR⟩ := (φ j).hasCompactSupport.isBounded.subset_closedBall (0 : E)
    let M : ℝ := ‖(φ j).toBoundedContinuousFunction‖
    have hle_meas : νs j ≤ ENNReal.ofReal M • volume.restrict (closedBall (0 : E) R) := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [withDensity_apply _ hs, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
        inter_comm, ← setLIntegral_const, ← Measure.restrict_restrict measurableSet_closedBall,
        ← lintegral_indicator measurableSet_closedBall]
      refine setLIntegral_mono' hs fun x _ ↦ ?_
      by_cases hx : x ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans ((φ j).toBoundedContinuousFunction.norm_coe_le_norm x))
      · simp [image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hR hxt), hx]
    exact ((isFiniteRieszEnergy_volume_restrict_closedBall hα0 hαn 0 R).smul
      ENNReal.ofReal_ne_top).mono hle_meas
  refine ⟨νs, hνs_fin, fun {μ₁ μ₂} hμ₁ hμ₂ heq ↦ ?_⟩
  have := hμ₁.isLocallyFiniteMeasure; have := hμ₂.isLocallyFiniteMeasure
  let m₁ : Measure E := volume.withDensity (rieszPotential n α μ₁)
  let m₂ : Measure E := volume.withDensity (rieszPotential n α μ₂)
  have : IsLocallyFiniteMeasure m₁ := isLocallyFiniteMeasure_withDensity_rieszPotential hα0 hαn hμ₁
  have : IsLocallyFiniteMeasure m₂ := isLocallyFiniteMeasure_withDensity_rieszPotential hα0 hαn hμ₂
  have : m₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₁
  have : m₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₂
  have hφ_int_eq : ∀ j, ∫ z, φ j z ∂m₁ = ∫ z, φ j z ∂m₂ := fun j ↦ by
    have hid : ∀ (μ : Measure E), IsRieszAdmissible n α μ →
        ∀ [IsLocallyFiniteMeasure (volume.withDensity (rieszPotential n α μ))],
        ENNReal.ofReal (∫ z, φ j z ∂(volume.withDensity (rieszPotential n α μ))) =
          rieszMutualEnergy n α μ (νs j) := fun μ hμ _ ↦ by
      have := hμ.isLocallyFiniteMeasure; have := (hνs_fin j).isLocallyFiniteMeasure
      rw [ofReal_integral_eq_lintegral_ofReal (φ j).integrable (ae_of_all _ (hφ_nn j)),
        lintegral_withDensity_eq_lintegral_mul₀ (measurable_rieszPotential n α μ).aemeasurable
          (hφ_meas j).aemeasurable,
        rieszMutualEnergy_comm μ (νs j), rieszMutualEnergy_def,
        lintegral_withDensity_eq_lintegral_mul₀ (hφ_meas j).aemeasurable
          (measurable_rieszPotential n α μ).aemeasurable]
      exact lintegral_congr fun _ ↦ mul_comm _ _
    have h1 := congrArg ENNReal.toReal
      (show ENNReal.ofReal (∫ z, φ j z ∂m₁) = ENNReal.ofReal (∫ z, φ j z ∂m₂) by
        rw [hid μ₁ hμ₁, hid μ₂ hμ₂, heq j])
    rwa [ENNReal.toReal_ofReal (integral_nonneg (hφ_nn j)),
      ENNReal.toReal_ofReal (integral_nonneg (hφ_nn j))] at h1
  have hnn_eq : ∀ f : C_c(E, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂m₁ = ∫ x, f x ∂m₂ :=
    fun f hf_nn ↦ by
      obtain ⟨K, hKc, hfK, hDf⟩ := hD f
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      let C : ℝ := m₁.real K + m₂.real K + 1
      have hC_pos : 0 < C := by positivity
      let δ : ℝ := ε / C
      have hδ_pos : 0 < δ := div_pos hε hC_pos
      obtain ⟨j, hDjK, hDj_approx⟩ := hDf δ hδ_pos
      have hφjK : tsupport (φ j : E → ℝ) ⊆ K := (hφ_supp j).trans hDjK
      have hφj_approx : ∀ x : E, |f x - φ j x| ≤ δ := fun x ↦ by
        have h1 := hDj_approx x; change |f x - max (D j x) 0| ≤ δ
        rcases le_or_gt 0 (D j x) with hnn | hneg
        · rwa [max_eq_left hnn]
        · rw [max_eq_right hneg.le, sub_zero, abs_of_nonneg (hf_nn x)]
          linarith [le_abs_self (f x - D j x)]
      have hbound_m : ∀ (m : Measure E) [IsLocallyFiniteMeasure m],
          |(∫ x, f x ∂m) - (∫ x, φ j x ∂m)| ≤ δ * m.real K := fun m _ ↦ by
        have : Fact (m K < ⊤) := ⟨hKc.measure_lt_top⟩
        rw [← integral_sub f.integrable (φ j).integrable,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hfK hxt),
              image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hφjK hxt), sub_self]]
        calc |∫ x in K, (f x - φ j x) ∂m|
            = ‖∫ x, (f x - φ j x) ∂(m.restrict K)‖ := (Real.norm_eq_abs _).symm
          _ ≤ δ * (m.restrict K).real univ :=
              norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs]; exact hφj_approx x)
          _ = δ * m.real K := by rw [Measure.real_def, Measure.restrict_apply_univ]; rfl
      rw [Real.dist_eq]
      have htri : |(∫ x, f x ∂m₁) - (∫ x, f x ∂m₂)| ≤
          |(∫ x, f x ∂m₁) - (∫ x, φ j x ∂m₁)| + |(∫ x, f x ∂m₂) - (∫ x, φ j x ∂m₂)| := by
        rw [hφ_int_eq j]
        exact (abs_sub_le (∫ x, f x ∂m₁) (∫ x, φ j x ∂m₂) (∫ x, f x ∂m₂)).trans_eq
          (by rw [abs_sub_comm (∫ x, φ j x ∂m₂)])
      have hsum_le : δ * m₁.real K + δ * m₂.real K ≤ ε := by
        calc δ * m₁.real K + δ * m₂.real K = δ * (m₁.real K + m₂.real K) := by ring
          _ ≤ δ * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) hδ_pos.le
          _ = ε := div_mul_cancel₀ ε hC_pos.ne'
      linarith [hbound_m m₁, hbound_m m₂]
  have hm_eq : m₁ = m₂ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    let gpos : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ max (g x) 0, g.continuous.max continuous_const⟩,
        HasCompactSupport.of_support_subset_isCompact g.hasCompactSupport fun x hx ↦
          subset_tsupport g (Function.mem_support.mpr fun h0 ↦
            Function.mem_support.mp hx (by simp [h0]))⟩
    let gneg : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ max (-g x) 0, g.continuous.neg.max continuous_const⟩,
        HasCompactSupport.of_support_subset_isCompact g.hasCompactSupport fun x hx ↦
          subset_tsupport g (Function.mem_support.mpr fun h0 ↦
            Function.mem_support.mp hx (by simp [h0]))⟩
    have hdec : ∀ x : E, g x = gpos x - gneg x := fun x ↦ by
      change g x = max (g x) 0 - max (-g x) 0; cases le_total 0 (g x) <;> simp [*]
    calc ∫ x, g x ∂m₁ = ∫ x, (gpos x - gneg x) ∂m₁ := by simp_rw [hdec]
      _ = ∫ x, gpos x ∂m₁ - ∫ x, gneg x ∂m₁ := integral_sub gpos.integrable gneg.integrable
      _ = ∫ x, gpos x ∂m₂ - ∫ x, gneg x ∂m₂ := by
          rw [hnn_eq gpos (fun _ ↦ le_max_right _ _), hnn_eq gneg (fun _ ↦ le_max_right _ _)]
      _ = ∫ x, (gpos x - gneg x) ∂m₂ := (integral_sub gpos.integrable gneg.integrable).symm
      _ = ∫ x, g x ∂m₂ := by simp_rw [← hdec]
  have hae₁ := ae_le_of_withDensity_eq (measurable_rieszPotential n α μ₁)
    (measurable_rieszPotential n α μ₂) (ae_rieszPotential_lt_top hα0 hαn hμ₁) hm_eq
  have hae₂ := ae_le_of_withDensity_eq (measurable_rieszPotential n α μ₂)
    (measurable_rieszPotential n α μ₁) (ae_rieszPotential_lt_top hα0 hαn hμ₂) hm_eq.symm
  exact eq_of_rieszPotential_ae_eq hα0 hα2 hαn hμ₁ hμ₂
    (hae₁.mp (hae₂.mono fun _ h₂ h₁ ↦ le_antisymm h₁ h₂))

/-- Two admissible measures $\mu_1, \mu_2 \in \mathfrak{M}^+$ having equal mutual Riesz energy
against every $\sigma \in \mathcal{E}^+_\alpha$ coincide ($0 < \alpha \le 2$, $\alpha < n$). -/
theorem eq_of_rieszMutualEnergy_eq_forall_isFiniteRieszEnergy {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRieszAdmissible n α μ₁) (hμ₂ : IsRieszAdmissible n α μ₂)
    (heq : ∀ σ, IsFiniteRieszEnergy n α σ →
      rieszMutualEnergy n α μ₁ σ = rieszMutualEnergy n α μ₂ σ) :
    μ₁ = μ₂ := by
  obtain ⟨νs, hνs_fin, hνs_sep⟩ :=
    exists_seq_isFiniteRieszEnergy_separating_rieszAdmissible hα0 hα2 hαn
  exact hνs_sep hμ₁ hμ₂ fun j ↦ heq (νs j) (hνs_fin j)

/-! ### 2. Lower semicontinuity of $P_t u$ and Hunt's excessive representation theorem -/

/-- For $0 < \alpha \le 2$ and $t > 0$, the stable semigroup operator $P_t$ preserves lower
semicontinuity of `[0, ∞]`-valued functions on $\mathbb{R}^n$. -/
theorem lowerSemicontinuous_stableSemigroupOp {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (stableSemigroupOp n α t u) := by
  rw [lowerSemicontinuous_iff_le_liminf]; intro x
  have hsc : stableSemigroupOp n α t u = fun x' ↦
      ∫⁻ v, ENNReal.ofReal (isotropicStableKernel n α 1 0 v) *
        u (x' + t ^ (1 / α) • v) ∂volume :=
    funext (stableSemigroupOp_eq_lintegral_scale hα0 hα2 ht hu.measurable)
  rw [hsc]
  refine (lintegral_mono fun v ↦ ?_).trans (lintegral_liminf_le fun _ ↦
    ((measurable_isotropicStableKernel_right hα0 hα2 1 0).ennreal_ofReal).mul
      (hu.measurable.comp (measurable_const.add (measurable_const_smul _))))
  let c : ℝ≥0∞ := ENNReal.ofReal (isotropicStableKernel n α 1 0 v)
  have hlsc_v : LowerSemicontinuous (fun x' ↦ u (x' + t ^ (1 / α) • v)) :=
    hu.comp (continuous_id.add continuous_const)
  refine (mul_le_mul_right (hlsc_v.le_liminf x) c).trans ?_
  rw [liminf_eq, liminf_eq, ENNReal.mul_sSup]
  exact iSup₂_le fun a ha ↦ le_sSup (ha.mono fun _ hx' ↦ mul_le_mul_right hx' c)

private theorem setLIntegral_Ioc_shift (F : ℝ → ℝ≥0∞) (a b t : ℝ) :
    ∫⁻ r in Ioc a b, F (r + t) = ∫⁻ u in Ioc (a + t) (b + t), F u := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self (μ := volume) (fun u ↦ (Ioc (a + t) (b + t)).indicator F u) t]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ Ioc a b
  · have hrt : r + t ∈ Ioc (a + t) (b + t) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [indicator_of_mem hr, indicator_of_mem hrt]
  · have hrt : r + t ∉ Ioc (a + t) (b + t) := fun h ↦ hr ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hr, indicator_of_notMem hrt]

private theorem setLIntegral_Ioc_split (F : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ u in Ioc a c, F u = (∫⁻ u in Ioc a b, F u) + (∫⁻ u in Ioc b c, F u) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact lintegral_union measurableSet_Ioc
    (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioc b c) ↦ (not_lt.mpr h1.2) h2.1)

private theorem tendsto_setLIntegral_Ioc_ioi {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {a b : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_anti : Antitone a) (hb_mono : Monotone b)
    (ha_lim : Tendsto a atTop (𝓝 0)) (hb_lim : Tendsto b atTop atTop) :
    Tendsto (fun m ↦ ∫⁻ r in Ioc (a m) (b m), F r) atTop (𝓝 (∫⁻ r in Ioi (0 : ℝ), F r)) := by
  have hind_mono : Monotone (fun m r ↦ (Ioc (a m) (b m)).indicator F r) := fun _ _ hm r ↦
    indicator_le_indicator_of_subset (Ioc_subset_Ioc (ha_anti hm) (hb_mono hm)) (fun _ ↦ zero_le) r
  have hind_sup : ∀ r, (⨆ m, (Ioc (a m) (b m)).indicator F r) = (Ioi (0 : ℝ)).indicator F r :=
    fun r ↦ by
      by_cases hr : 0 < r
      · obtain ⟨m₁, hm₁⟩ := (tendsto_order.mp ha_lim).2 r hr |>.exists
        obtain ⟨m₂, hm₂⟩ := (tendsto_atTop.mp hb_lim r).exists
        have hmem : r ∈ Ioc (a (max m₁ m₂)) (b (max m₁ m₂)) :=
          ⟨(ha_anti (le_max_left m₁ m₂)).trans_lt hm₁, hm₂.trans (hb_mono (le_max_right m₁ m₂))⟩
        refine le_antisymm (iSup_le fun k ↦ ?_) ?_
        · by_cases hk : r ∈ Ioc (a k) (b k)
          · rw [indicator_of_mem hk, indicator_of_mem hr]
          · rw [indicator_of_notMem hk]; exact zero_le
        · rw [indicator_of_mem hr, ← indicator_of_mem hmem F]
          exact le_iSup (fun k ↦ (Ioc (a k) (b k)).indicator F r) (max m₁ m₂)
      · rw [indicator_of_notMem hr]
        exact nonpos_iff_eq_zero.mp (iSup_le fun k ↦
          (indicator_of_notMem (fun (hk : r ∈ Ioc (a k) (b k)) ↦ hr ((ha_pos k).trans hk.1)) F).le)
  have hsup_int : (⨆ m, ∫⁻ r in Ioc (a m) (b m), F r) = ∫⁻ r in Ioi (0 : ℝ), F r := by
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    rw [← lintegral_iSup (fun _ ↦ hF.indicator measurableSet_Ioc) hind_mono,
      ← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr hind_sup
  rw [← hsup_int]
  exact tendsto_atTop_iSup fun _ _ hm ↦
    lintegral_mono_set (Ioc_subset_Ioc (ha_anti hm) (hb_mono hm))

private theorem tendsto_setLIntegral_Ioc_left {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {a : ℕ → ℝ} {t : ℝ} (ha_pos : ∀ m, 0 < a m) (ha_anti : Antitone a)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫⁻ u in Ioc (a m) t, F u) atTop (𝓝 (∫⁻ u in Ioc 0 t, F u)) := by
  have hind_mono : Monotone (fun m u ↦ (Ioc (a m) t).indicator F u) := fun _ _ hm u ↦
    indicator_le_indicator_of_subset (Ioc_subset_Ioc (ha_anti hm) le_rfl) (fun _ ↦ zero_le) u
  have hind_sup : ∀ u, (⨆ m, (Ioc (a m) t).indicator F u) = (Ioc 0 t).indicator F u := fun u ↦ by
    by_cases hu : u ∈ Ioc 0 t
    · obtain ⟨m, hm⟩ := (tendsto_order.mp ha_lim).2 u hu.1 |>.exists
      refine le_antisymm (iSup_le fun k ↦ ?_) ?_
      · by_cases hk : u ∈ Ioc (a k) t
        · rw [indicator_of_mem hk, indicator_of_mem hu]
        · rw [indicator_of_notMem hk]; exact zero_le
      · rw [indicator_of_mem hu, ← indicator_of_mem (s := Ioc (a m) t) ⟨hm, hu.2⟩ F]
        exact le_iSup (fun k ↦ (Ioc (a k) t).indicator F u) m
    · rw [indicator_of_notMem hu]
      exact nonpos_iff_eq_zero.mp (iSup_le fun k ↦
        (indicator_of_notMem (fun (hk : u ∈ Ioc (a k) t) ↦ hu ⟨(ha_pos k).trans hk.1, hk.2⟩) F).le)
  rw [← show (⨆ m, ∫⁻ u in Ioc (a m) t, F u) = ∫⁻ u in Ioc 0 t, F u by
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    rw [← lintegral_iSup (fun _ ↦ hF.indicator measurableSet_Ioc) hind_mono]
    exact lintegral_congr hind_sup]
  exact tendsto_atTop_iSup fun _ _ hm ↦ lintegral_mono_set (Ioc_subset_Ioc (ha_anti hm) le_rfl)

private theorem lintegral_withDensity_kernel_Ioi_eq {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (c₁ c₂ : ℝ≥0∞) (hc₂ : c₂ ≠ ⊤)
    (ker : E → ℝ≥0∞) (hker : Measurable ker)
    (K : ℝ → E → ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (hker_eq : ∀ z, c₁ * ker z = ∫⁻ r in Ioi (0 : ℝ), K r z)
    (d : E → ℝ≥0∞) (hd : Measurable d) :
    (∫⁻ z, ker z ∂(μ.withDensity fun z ↦ c₁ * c₂ * d z)) =
      c₂ * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ z, K r z * d z ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul μ (hd.const_mul (c₁ * c₂)) hker]
  have hstep_z : ∀ z, c₁ * c₂ * d z * ker z = c₂ * ∫⁻ r in Ioi (0 : ℝ), K r z * d z := fun z ↦ by
    have hm_r : Measurable (fun r : ℝ ↦ K r z) := hK.comp (measurable_id.prodMk measurable_const)
    have hmul : c₁ * c₂ * d z * ker z = c₂ * ((c₁ * ker z) * d z) := by
      rw [mul_comm c₁ c₂, mul_assoc, mul_assoc, mul_comm (d z), mul_assoc]
    rw [hmul, hker_eq z, ← lintegral_mul_const (d z) hm_r]
  change (∫⁻ z, c₁ * c₂ * d z * ker z ∂μ) = _
  rw [lintegral_congr hstep_z, lintegral_const_mul' _ _ hc₂]
  congr 1
  have hm_zr : Measurable (Function.uncurry fun (z : E) (r : ℝ) ↦ K r z * d z) :=
    (hK.comp (measurable_snd.prodMk measurable_fst)).mul (hd.comp measurable_fst)
  exact lintegral_lintegral_swap hm_zr.aemeasurable

private def stableKernelENNReal (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (isotropicStableKernel n α r x z)

private theorem measurable_stableKernelENNReal {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (Function.uncurry (stableKernelENNReal n α x)) :=
  ((measurable_isotropicStableKernel hα0 hα2).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal

private theorem lintegral_stableKernelENNReal_Ioi_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (x z : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (rieszGreenConst n α) * rieszKernel n α x z =
      ∫⁻ r in Ioi (0 : ℝ), stableKernelENNReal n α x r z :=
  (lintegral_isotropicStableKernel_Ioi_eq hα0 hα2 hαn x z).symm

private theorem rieszPotential_withDensity_eq_lintegral_stableSemigroupOp {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (ht : 0 < t)
    {d : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hd : Measurable d)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α
        (volume.withDensity fun z ↦
          ENNReal.ofReal (rieszGreenConst n α) * (ENNReal.ofReal t)⁻¹ * d z) x =
      (ENNReal.ofReal t)⁻¹ * ∫⁻ r in Ioi (0 : ℝ), stableSemigroupOp n α r d x := by
  rw [rieszPotential_def, lintegral_withDensity_kernel_Ioi_eq volume
    (ENNReal.ofReal (rieszGreenConst n α)) (ENNReal.ofReal t)⁻¹
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')
    (rieszKernel n α x) (measurable_rieszKernel n α).of_uncurry_left
    (stableKernelENNReal n α x) (measurable_stableKernelENNReal hα0 hα2 x)
    (lintegral_stableKernelENNReal_Ioi_eq hα0 hα2 hαn x) d hd]
  rfl

private theorem rieszPotential_withDensity_excessive_diff {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (ht : 0 < t)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsRieszAdmissible n α ν)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw_lsc : LowerSemicontinuous w)
    (hex : ∀ s > 0, ∀ x, stableSemigroupOp n α s w x ≤ w x)
    (hle : ∀ x, w x ≤ rieszPotential n α ν x) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α
        (volume.withDensity fun z ↦ ENNReal.ofReal (rieszGreenConst n α) *
          (ENNReal.ofReal t)⁻¹ * (w z - stableSemigroupOp n α t w z)) x =
      (ENNReal.ofReal t)⁻¹ * ∫⁻ u in Ioc 0 t, stableSemigroupOp n α u w x ∂volume := by
  have hw_meas : Measurable w := hw_lsc.measurable
  have hd_meas : Measurable (fun z ↦ w z - stableSemigroupOp n α t w z) :=
    hw_meas.sub (measurable_stableSemigroupOp hα0 hα2 t hw_meas)
  rw [rieszPotential_withDensity_eq_lintegral_stableSemigroupOp hα0 hα2 hαn ht hd_meas x]
  congr 1
  have hd_add : (fun z ↦ w z - stableSemigroupOp n α t w z) + stableSemigroupOp n α t w = w :=
    funext fun z ↦ tsub_add_cancel_of_le (hex t ht z)
  have hPr_eq : ∀ r > 0,
      stableSemigroupOp n α r (fun z ↦ w z - stableSemigroupOp n α t w z) x +
        stableSemigroupOp n α (r + t) w x = stableSemigroupOp n α r w x := fun r hr ↦ by
    rw [← stableSemigroupOp_comp hα0 hα2 hr ht hw_meas x,
      ← stableSemigroupOp_add hα0 hα2 r hd_meas x, hd_add]
  have hanti : AntitoneOn (fun u ↦ stableSemigroupOp n α u w x) (Ioi 0) :=
    antitoneOn_stableSemigroupOp_of_excessive hα0 hα2 hw_meas hex x
  have hPw_meas : Measurable (fun u : ℝ ↦ stableSemigroupOp n α u w x) :=
    ((((measurable_isotropicStableKernel hα0 hα2).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal).mul
      (hw_meas.comp measurable_snd)).lintegral_prod_right'
  have hPd_meas : Measurable (fun r : ℝ ↦
      stableSemigroupOp n α r (fun z ↦ w z - stableSemigroupOp n α t w z) x) :=
    ((((measurable_isotropicStableKernel hα0 hα2).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal).mul
      (hd_meas.comp measurable_snd)).lintegral_prod_right'
  let a : ℕ → ℝ := fun m ↦ t / ((m : ℝ) + 2)
  let b : ℕ → ℝ := fun m ↦ 2 * t + (m : ℝ) + 1
  have ha_pos : ∀ m, 0 < a m := fun _ ↦ by dsimp only [a]; positivity
  have ha_lt_t : ∀ m, a m < t := fun m ↦
    div_lt_self ht (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hat_lt_b : ∀ m, a m + t < b m := fun m ↦ by
    have := ha_lt_t m; dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha_anti : Antitone a := fun _ _ hm ↦
    div_le_div_of_nonneg_left ht.le (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).mpr hm])
  have hb_mono : Monotone b := fun _ _ hm ↦ by
    dsimp only [b]; linarith [(Nat.cast_le (α := ℝ)).mpr hm]
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ t * ((m : ℝ) + 2)⁻¹) atTop (𝓝 (t * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).const_mul t
    rw [mul_zero] at h1
    exact h1.congr fun m ↦ (div_eq_mul_inv t ((m : ℝ) + 2)).symm
  have hb_lim : Tendsto b atTop atTop :=
    (tendsto_atTop_add_const_right atTop (2 * t + 1) tendsto_natCast_atTop_atTop).congr
      fun m ↦ by dsimp only [b]; ring
  have hPt_fin : stableSemigroupOp n α t (rieszPotential n α ν) x < ⊤ :=
    stableSemigroupOp_rieszPotential_lt_top hα0 hα2 hαn hν ht x
  have hstep_m : ∀ m : ℕ,
      (∫⁻ r in Ioc (a m) (b m),
          stableSemigroupOp n α r (fun z ↦ w z - stableSemigroupOp n α t w z) x) +
        (∫⁻ u in Ioc (b m) (b m + t), stableSemigroupOp n α u w x) =
      (∫⁻ u in Ioc (a m) t, stableSemigroupOp n α u w x) +
        (∫⁻ u in Ioc t (a m + t), stableSemigroupOp n α u w x) := fun m ↦ by
    have hsum1 : (∫⁻ r in Ioc (a m) (b m),
          stableSemigroupOp n α r (fun z ↦ w z - stableSemigroupOp n α t w z) x) +
        (∫⁻ r in Ioc (a m) (b m), stableSemigroupOp n α (r + t) w x) =
        ∫⁻ r in Ioc (a m) (b m), stableSemigroupOp n α r w x := by
      rw [← lintegral_add_left hPd_meas]
      exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hPr_eq r ((ha_pos m).trans hr.1)
    rw [setLIntegral_Ioc_shift (fun u ↦ stableSemigroupOp n α u w x) (a m) (b m) t,
      setLIntegral_Ioc_split (fun u ↦ stableSemigroupOp n α u w x)
        (by linarith [ht]) (hat_lt_b m).le,
      setLIntegral_Ioc_split (fun u ↦ stableSemigroupOp n α u w x)
        (hat_lt_b m).le (by linarith [ht])] at hsum1
    have hImid_lt : ∫⁻ u in Ioc (a m + t) (b m), stableSemigroupOp n α u w x < ⊤ :=
      ((setLIntegral_mono' measurableSet_Ioc fun u hu ↦
        (hanti ht (mem_Ioi.mpr (by linarith [ha_pos m, hu.1]))
          (by linarith [ha_pos m, hu.1])).trans
          (stableSemigroupOp_mono hle x)).trans_eq (setLIntegral_const _ _)).trans_lt
        (ENNReal.mul_lt_top hPt_fin measure_Ioc_lt_top)
    rw [← add_assoc, add_right_comm] at hsum1
    have hcancel := (ENNReal.add_left_inj hImid_lt.ne).mp hsum1
    rwa [setLIntegral_Ioc_split (fun u ↦ stableSemigroupOp n α u w x)
      (ha_lt_t m).le (by linarith [ha_pos m])] at hcancel
  have hlim_D := tendsto_setLIntegral_Ioc_ioi hPd_meas ha_pos ha_anti hb_mono ha_lim hb_lim
  have hlim_L1 := @tendsto_setLIntegral_Ioc_left _ hPw_meas a t ha_pos ha_anti ha_lim
  have hlim_R : Tendsto (fun m ↦ ∫⁻ u in Ioc (b m) (b m + t), stableSemigroupOp n α u w x)
      atTop (𝓝 0) := by
    have hpb : Tendsto (fun m ↦ stableSemigroupOp n α (b m) (rieszPotential n α ν) x *
        ENNReal.ofReal t) atTop (𝓝 (0 * ENNReal.ofReal t)) :=
      ENNReal.Tendsto.mul_const
        ((tendsto_stableSemigroupOp_rieszPotential_atTop hα0 hα2 hαn hν x).comp hb_lim)
        (Or.inr ENNReal.ofReal_ne_top)
    rw [zero_mul] at hpb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpb
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun m ↦ ?_)
    have hbm_pos : 0 < b m := by dsimp only [b]; positivity
    refine ((setLIntegral_mono' measurableSet_Ioc fun u hu ↦
      (hanti hbm_pos (hbm_pos.trans hu.1) hu.1.le).trans
        (stableSemigroupOp_mono hle x)).trans_eq (setLIntegral_const _ _)).trans_eq ?_
    rw [Real.volume_Ioc, add_sub_cancel_left]
  have hlim_L2 : Tendsto (fun m ↦ ∫⁻ u in Ioc t (a m + t), stableSemigroupOp n α u w x)
      atTop (𝓝 0) := by
    have ha_enn : Tendsto (fun m ↦ ENNReal.ofReal (a m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp ha_lim
    have hpa : Tendsto (fun m ↦ stableSemigroupOp n α t (rieszPotential n α ν) x *
        ENNReal.ofReal (a m)) atTop
        (𝓝 (stableSemigroupOp n α t (rieszPotential n α ν) x * 0)) :=
      ENNReal.Tendsto.const_mul ha_enn (Or.inr hPt_fin.ne)
    rw [mul_zero] at hpa
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpa
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun m ↦ ?_)
    refine ((setLIntegral_mono' measurableSet_Ioc fun u hu ↦
      (hanti ht (ht.trans hu.1) hu.1.le).trans
        (stableSemigroupOp_mono hle x)).trans_eq (setLIntegral_const _ _)).trans_eq ?_
    rw [Real.volume_Ioc, add_sub_cancel_right]
  have heq := tendsto_nhds_unique (hlim_D.add hlim_R)
    ((hlim_L1.add hlim_L2).congr fun m ↦ (hstep_m m).symm)
  rw [add_zero, add_zero] at heq
  exact heq

private theorem exists_subseq_tendstoVaguely_of_closedBall_le {n : ℕ}
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n))) [∀ k, IsLocallyFiniteMeasure (μ k)]
    {M : ℕ → ℝ≥0∞} (hM_top : ∀ m, M m ≠ ⊤)
    (hμ : ∀ (m : ℕ) (k : ℕ), μ k (closedBall 0 (m : ℝ)) ≤ M m) :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ),
      IsLocallyFiniteMeasure μ₀ ∧ StrictMono φ ∧
      TendstoVaguely atTop (fun k ↦ μ (φ k)) μ₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ f : C_c(E, ℝ), ∃ ℓ : ℝ,
        Tendsto (fun k ↦ ∫ x, f x ∂((μ (ψ (τ k))).restrict (closedBall 0 (m : ℝ)))) atTop (𝓝 ℓ) :=
    fun m ψ _ ↦ by
      have hmass : ∀ k, ((μ (ψ k)).restrict (closedBall (0 : E) (m : ℝ))) univ ≤ M m := fun k ↦ by
        rw [Measure.restrict_apply_univ]; exact hμ m (ψ k)
      obtain ⟨ν, τ, _, _, _, hτ_mono, hvag⟩ := MeasureTheory.exists_subseq_vague_tendsto
        (fun k ↦ (μ (ψ k)).restrict (closedBall (0 : E) (m : ℝ))) (hM_top m) hmass
      exact ⟨τ, hτ_mono, fun f ↦ ⟨∫ x, f x ∂ν, hvag f⟩⟩
  let SubType (m : ℕ) :=
    { ψ : ℕ → ℕ // StrictMono ψ ∧ ∀ f : C_c(E, ℝ), ∃ ℓ : ℝ,
        Tendsto (fun k ↦ ∫ x, f x ∂((μ (ψ k)).restrict (closedBall 0 (m : ℝ)))) atTop (𝓝 ℓ) }
  let base : SubType 0 :=
    let h := hstep 0 id strictMono_id; ⟨Classical.choose h, Classical.choose_spec h⟩
  let step : (m : ℕ) → SubType m → SubType (m + 1) := fun m prev ↦
    let h := hstep (m + 1) prev.1 prev.2.1
    ⟨prev.1 ∘ Classical.choose h,
      prev.2.1.comp (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
  let build : (m : ℕ) → SubType m := Nat.rec base step
  have hsub : ∀ m₁ m₂, m₁ ≤ m₂ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (build m₂).1 = (build m₁).1 ∘ ρ := by
    intro m₁ m₂ hm
    induction hm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m₂ _ ih =>
      obtain ⟨ρ, hρ_mono, hρ_eq⟩ := ih
      let h := hstep (m₂ + 1) (build m₂).1 (build m₂).2.1
      refine ⟨ρ ∘ Classical.choose h, hρ_mono.comp (Classical.choose_spec h).1, funext fun j ↦ ?_⟩
      change (build m₂).1 (Classical.choose h j) = (build m₁).1 (ρ (Classical.choose h j))
      exact congrFun hρ_eq (Classical.choose h j)
  let φ : ℕ → ℕ := fun k ↦ (build k).1 k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hsub k (k + 1) (Nat.le_succ k)
    have h1 : φ (k + 1) = (build k).1 (ρ (k + 1)) := congrFun hρ_eq (k + 1)
    rw [h1]; exact (build k).2.1 ((Nat.lt_succ_self k).trans_le (hρ_mono.id_le (k + 1)))
  have hex_lim : ∀ f : C_c(E, ℝ), ∃ ℓ : ℝ, Tendsto (fun k ↦ ∫ x, f x ∂(μ (φ k))) atTop (𝓝 ℓ) :=
    fun f ↦ by
      obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : E)
      let m : ℕ := ⌈max R 0⌉₊
      have hm : tsupport (f : E → ℝ) ⊆ closedBall (0 : E) (m : ℝ) :=
        hR.trans (closedBall_subset_closedBall ((le_max_left R 0).trans (Nat.le_ceil _)))
      obtain ⟨ℓ, hℓ⟩ := (build m).2.2 f
      refine ⟨ℓ, ?_⟩
      have hrest : ∀ σ : Measure E,
          ∫ x, f x ∂(σ.restrict (closedBall 0 (m : ℝ))) = ∫ x, f x ∂σ :=
        fun σ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hm hxt)
      rw [Metric.tendsto_atTop] at hℓ ⊢; intro ε hε
      obtain ⟨N, hN⟩ := hℓ ε hε
      refine ⟨max m N, fun k hk ↦ ?_⟩
      obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hsub m k ((le_max_left m N).trans hk)
      have hφk : φ k = (build m).1 (ρ k) := congrFun hρ_eq k
      rw [← hrest (μ (φ k)), hφk]
      exact hN (ρ k) ((le_max_right m N).trans (hk.trans (hρ_mono.id_le k)))
  choose Λfun hΛlim using hex_lim
  let Λ : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := Λfun
        map_add' := fun f g ↦ tendsto_nhds_unique (hΛlim (f + g)) <| by
          have heq : (fun k ↦ ∫ x, (f + g) x ∂(μ (φ k))) =
              fun k ↦ (∫ x, f x ∂(μ (φ k))) + (∫ x, g x ∂(μ (φ k))) :=
            funext fun _ ↦ integral_add f.integrable g.integrable
          rw [heq]; exact (hΛlim f).add (hΛlim g)
        map_smul' := fun c f ↦ by
          have hsmul : Tendsto (fun k ↦ ∫ x, (c • f) x ∂(μ (φ k))) atTop (𝓝 (c * Λfun f)) := by
            have heq : (fun k ↦ ∫ x, (c • f) x ∂(μ (φ k))) =
                fun k ↦ c * (∫ x, f x ∂(μ (φ k))) :=
              funext fun _ ↦ by simpa [smul_eq_mul] using integral_const_mul c f
            rw [heq]; exact tendsto_const_nhds.mul (hΛlim f)
          simpa [smul_eq_mul] using tendsto_nhds_unique (hΛlim (c • f)) hsmul }
      fun f hf ↦ ge_of_tendsto' (hΛlim f) fun _ ↦ integral_nonneg fun x ↦ hf x
  exact ⟨RealRMK.rieszMeasure Λ, φ, inferInstance, hφ_mono, fun f ↦ by
    rw [RealRMK.integral_rieszMeasure Λ f]; exact hΛlim f⟩

private theorem tendsto_stableSemigroupOp_rieszPotential_of_tendstoVaguely {n : ℕ} {α s : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (hs : 0 < s)
    {ρs : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    {μ₀ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hρs : ∀ k, IsRieszAdmissible n α (ρs k))
    (hμ₀ : IsRieszAdmissible n α μ₀) (hν : IsRieszAdmissible n α ν)
    (hle_k : ∀ k x, rieszPotential n α (ρs k) x ≤ rieszPotential n α ν x)
    (hle_0 : ∀ x, rieszPotential n α μ₀ x ≤ rieszPotential n α ν x)
    (hv : TendstoVaguely atTop ρs μ₀) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ stableSemigroupOp n α s (rieszPotential n α (ρs k)) x) atTop
      (𝓝 (stableSemigroupOp n α s (rieszPotential n α μ₀) x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ₀.isLocallyFiniteMeasure; have := fun k ↦ (hρs k).isLocallyFiniteMeasure
  let c : ℝ≥0∞ := ENNReal.ofReal (rieszGreenConst n α)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (rieszGreenConst_pos hα0 hα2 hαn)).ne'
  have hexp_lt : -(n : ℝ) / α < -1 := (div_lt_iff₀ hα0).mpr (by linarith)
  let dom_r : ℝ → ℝ := fun r ↦ isotropicStableKernel n α 1 0 0 * r ^ (-(n : ℝ) / α)
  have hdom_int : IntegrableOn dom_r (Ioi s) volume :=
    (integrableOn_Ioi_rpow_of_lt hexp_lt hs).const_mul _
  have hker_le_dom : ∀ y : E, ∀ r ∈ Ioi s, isotropicStableKernel n α r x y ≤ dom_r r :=
    fun y r (hr : s < r) ↦ (isotropicStableKernel_le_onDiag hα0 hα2 r x y).trans_eq <| by
      rw [isotropicStableKernel_scale hα0 hα2 (hs.trans hr) 0 0, smul_zero, mul_comm]
  have hker_int : ∀ y : E,
      IntegrableOn (fun r ↦ isotropicStableKernel n α r x y) (Ioi s) volume := fun y ↦
    hdom_int.mono'
      (((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        rw [Real.norm_of_nonneg (isotropicStableKernel_nonneg α r x y)]; exact hker_le_dom y r hr)
  let gs : E → ℝ := fun y ↦ ∫ r in Ioi s, isotropicStableKernel n α r x y ∂volume
  have hgs_nn : ∀ y : E, 0 ≤ gs y := fun y ↦
    integral_nonneg fun r ↦ isotropicStableKernel_nonneg α r x y
  have hgs_ofReal : ∀ y : E,
      ENNReal.ofReal (gs y) = ∫⁻ r in Ioi s, ENNReal.ofReal (isotropicStableKernel n α r x y) :=
    fun y ↦ ofReal_integral_eq_lintegral_ofReal (hker_int y)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ isotropicStableKernel_nonneg α r x y)
  have hgs_cont : Continuous gs := by
    rw [continuous_iff_continuousAt]; intro y₀
    exact continuousAt_of_dominated (F := fun y r ↦ isotropicStableKernel n α r x y)
      (Eventually.of_forall fun y ↦ (hker_int y).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        rw [Real.norm_of_nonneg (isotropicStableKernel_nonneg α r x y)]; exact hker_le_dom y r hr)
      hdom_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : s < r) ↦ by
        have hmem : (r, (x, y₀)) ∈ Ioi (0 : ℝ) ×ˢ ((univ : Set E) ×ˢ (univ : Set E)) :=
          ⟨hs.trans hr, trivial, trivial⟩
        have hc_joint := (continuousOn_isotropicStableKernel hα0 hα2).continuousAt
          ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds hmem)
        exact ContinuousAt.comp (f := fun y : E ↦ (r, (x, y))) hc_joint
          (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)))
  have hgs_int_meas : ∀ {σ : Measure E}, IsRieszAdmissible n α σ →
      Integrable gs σ ∧ ENNReal.ofReal (∫ y, gs y ∂σ) =
        ∫⁻ y, (∫⁻ r in Ioi s, ENNReal.ofReal (isotropicStableKernel n α r x y)) ∂σ :=
    fun {σ} hσ ↦ by
      have := hσ.isLocallyFiniteMeasure
      have hlt : ∫⁻ y, ENNReal.ofReal (gs y) ∂σ < ⊤ := by
        simp_rw [hgs_ofReal]
        have hfin := stableSemigroupOp_rieszPotential_lt_top hα0 hα2 hαn hσ hs x
        rw [stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn hs σ x] at hfin
        by_contra htop
        rw [top_unique (not_lt.mp htop), ENNReal.mul_top (ENNReal.inv_ne_zero.mpr
          ENNReal.ofReal_ne_top)] at hfin
        exact lt_irrefl ⊤ hfin
      have hint : Integrable gs σ := ⟨hgs_cont.aestronglyMeasurable, by
        rw [HasFiniteIntegral]; refine (lintegral_mono fun y ↦ ?_).trans_lt hlt
        rw [Real.eNorm_eq_ofReal (hgs_nn y)]⟩
      exact ⟨hint, (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hgs_nn)).trans
        (lintegral_congr hgs_ofReal)⟩
  let Cfar : ℝ≥0∞ := c * ENNReal.ofReal (2 ^ ((n : ℝ) - α)) *
    ENNReal.ofReal ((3 / 2 : ℝ) ^ ((n : ℝ) - α))
  have hCfar_top : Cfar < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  let avgν : ℝ → ℝ≥0∞ := fun R ↦
    (volume {z : E | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R})⁻¹ *
      ∫⁻ z in {z | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}, rieszPotential n α ν z ∂volume
  have hfar_est : ∀ {R : ℝ}, max 1 ‖x‖ < R → ∀ {σ : Measure E},
      IsRieszAdmissible n α σ → (∀ z, rieszPotential n α σ z ≤ rieszPotential n α ν z) →
      ∫⁻ y in {y : E | 2 * R ≤ ‖y‖}, ENNReal.ofReal (gs y) ∂σ ≤ Cfar * avgν R :=
    fun {R} hR {σ} _ hle_σ ↦ by
      have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_left 1 ‖x‖)).trans hR
      have hxR : ‖x‖ < R := (le_max_right 1 ‖x‖).trans_lt hR
      have h1 : ∫⁻ y in {y : E | 2 * R ≤ ‖y‖}, ENNReal.ofReal (gs y) ∂σ ≤
          (c * ENNReal.ofReal (2 ^ ((n : ℝ) - α))) *
            ∫⁻ y in {y : E | 2 * R ≤ ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂σ := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top)]
        refine setLIntegral_mono' (isClosed_le continuous_const continuous_norm).measurableSet
          fun y (hy : 2 * R ≤ ‖y‖) ↦ ?_
        have hy_pos : 0 < ‖y‖ := by linarith
        have hxy_half : ‖y‖ / 2 ≤ ‖x - y‖ := by
          have := norm_sub_rev x y ▸ norm_sub_norm_le y x; linarith
        have hxy_ne : x ≠ y := fun heq ↦ by rw [heq, sub_self, norm_zero] at hxy_half; linarith
        rw [hgs_ofReal y]
        refine (lintegral_mono_set (Ioi_subset_Ioi hs.le)).trans ?_
        rw [lintegral_isotropicStableKernel_Ioi_eq hα0 hα2 hαn x y, rieszKernel_of_ne hxy_ne,
          mul_assoc]
        refine mul_le_mul_right ?_ c
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_half
          (sub_nonpos.mpr hαn.le)).trans_eq ?_)
        rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
      exact (h1.trans (mul_le_mul_right (setLIntegral_farField_le_annulus_avg hα0 hαn hle_σ hR_pos)
        _)).trans_eq (by dsimp only [Cfar, avgν]; ring)
  have hreal_lim : Tendsto (fun k ↦ ∫ y, gs y ∂(ρs k)) atTop (𝓝 (∫ y, gs y ∂μ₀)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have havg_lim : Tendsto (fun R : ℝ ↦ Cfar * avgν R) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (tendsto_annulus_avg_rieszPotential_atTop hα0 hαn hν)
        (Or.inr hCfar_top.ne)
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      (havg_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 3))))
    let R : ℝ := max R₁ (max 1 ‖x‖ + 1)
    have hR_gt : max 1 ‖x‖ < R := (lt_add_one _).trans_le (le_max_right _ _)
    have hR_small : Cfar * avgν R < ENNReal.ofReal (ε / 3) := hR₁ R (le_max_left _ _)
    let χ : C_c(E, ℝ) :=
      ⟨⟨fun y ↦ max 0 (min 1 (2 * R + 1 - ‖y‖)),
        continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))⟩,
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R + 1))
          fun y hy ↦ by
            rw [Function.mem_support] at hy; rw [mem_closedBall_zero_iff]
            by_contra! hgt
            exact hy (max_eq_left ((min_le_right _ _).trans (by linarith)))⟩
    let fR : C_c(E, ℝ) :=
      ⟨⟨fun y ↦ gs y * χ y, hgs_cont.mul χ.continuous⟩, χ.hasCompactSupport.mul_left⟩
    have hrem : ∀ {σ : Measure E}, IsRieszAdmissible n α σ →
        (∀ z, rieszPotential n α σ z ≤ rieszPotential n α ν z) →
        |(∫ y, gs y ∂σ) - (∫ y, fR y ∂σ)| ≤ ε / 3 := fun {σ} hσ hle_σ ↦ by
      have := hσ.isLocallyFiniteMeasure
      obtain ⟨hint_σ, _⟩ := hgs_int_meas hσ
      have hdiff_nn : ∀ y : E, 0 ≤ gs y - fR y := fun y ↦ by
        change 0 ≤ gs y - gs y * max 0 (min 1 (2 * R + 1 - ‖y‖))
        exact sub_nonneg.mpr (mul_le_of_le_one_right (hgs_nn y)
          (max_le zero_le_one (min_le_left _ _)))
      have hdiff_le : ∀ y : E, gs y - fR y ≤ ({y : E | 2 * R ≤ ‖y‖}).indicator gs y := fun y ↦ by
        by_cases hy : 2 * R ≤ ‖y‖
        · rw [indicator_of_mem hy]
          have : 0 ≤ fR y := mul_nonneg (hgs_nn y) (le_max_left _ _); linarith
        · rw [indicator_of_notMem hy]
          have hχ1 : χ y = 1 := by
            change max 0 (min 1 (2 * R + 1 - ‖y‖)) = 1
            rw [min_eq_left (by linarith [not_le.mp hy]), max_eq_right zero_le_one]
          change gs y - gs y * χ y ≤ 0; rw [hχ1, mul_one, sub_self]
      have hint_diff : Integrable (fun y ↦ gs y - fR y) σ := hint_σ.sub fR.integrable
      rw [← integral_sub hint_σ fR.integrable, abs_of_nonneg (integral_nonneg hdiff_nn)]
      have h_ofReal : ENNReal.ofReal (∫ y, (gs y - fR y) ∂σ) ≤ ENNReal.ofReal (ε / 3) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ hdiff_nn)]
        refine ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hdiff_le y)).trans ?_).trans
          hR_small.le
        have hind_eq : (fun y : E ↦ ENNReal.ofReal (({y : E | 2 * R ≤ ‖y‖}).indicator gs y)) =
            ({y : E | 2 * R ≤ ‖y‖}).indicator (fun y ↦ ENNReal.ofReal (gs y)) := by
          ext y; by_cases hy : 2 * R ≤ ‖y‖ <;> simp [hy]
        rw [hind_eq,
          lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]
        exact hfar_est hR_gt hσ hle_σ
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_ofReal
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hv fR) (ε / 3) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h3 : |(∫ y, fR y ∂(ρs k)) - (∫ y, fR y ∂μ₀)| < ε / 3 := by
      simpa [Real.dist_eq] using hN k hk
    have htri1 := abs_sub_le (∫ y, gs y ∂(ρs k)) (∫ y, fR y ∂(ρs k)) (∫ y, gs y ∂μ₀)
    have htri2 := abs_sub_le (∫ y, fR y ∂(ρs k)) (∫ y, fR y ∂μ₀) (∫ y, gs y ∂μ₀)
    rw [abs_sub_comm (∫ y, fR y ∂μ₀) (∫ y, gs y ∂μ₀)] at htri2
    linarith [hrem (hρs k) (hle_k k), hrem hμ₀ hle_0]
  have henn_lim : Tendsto (fun k ↦ c⁻¹ * ENNReal.ofReal (∫ y, gs y ∂(ρs k))) atTop
      (𝓝 (c⁻¹ * ENNReal.ofReal (∫ y, gs y ∂μ₀))) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hreal_lim)
      (Or.inr (ENNReal.inv_ne_top.mpr hc0))
  rw [stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn hs μ₀ x, ← (hgs_int_meas hμ₀).2]
  exact henn_lim.congr fun k ↦ by
    rw [stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn hs (ρs k) x,
      (hgs_int_meas (hρs k)).2]

/-- **Hunt's excessive representation theorem for $\alpha$-Riesz potentials**: for
$0 < \alpha \le 2$ and $\alpha < n$, every lower semicontinuous $P_t$-excessive function
$w : \mathbb{R}^n \to [0, \infty]$ dominated everywhere by $\kappa_\alpha \nu$ for some
$\nu \in \mathfrak{M}^+$ is the Riesz potential of a unique measure $\mu_0 \in \mathfrak{M}^+$. -/
theorem exists_isRieszAdmissible_of_excessive {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsRieszAdmissible n α ν)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw_lsc : LowerSemicontinuous w)
    (hex : ∀ t > 0, ∀ x, stableSemigroupOp n α t w x ≤ w x)
    (hle : ∀ x, w x ≤ rieszPotential n α ν x) :
    ∃! μ₀ : Measure (EuclideanSpace ℝ (Fin n)),
      IsRieszAdmissible n α μ₀ ∧ ∀ x, rieszPotential n α μ₀ x = w x := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨x₀, hx₀⟩ := hν.2
  let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ht_pos : ∀ k, 0 < tseq k := fun _ ↦ by dsimp only [tseq]; positivity
  have ht_lim : Tendsto tseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let ρ : ℕ → Measure E := fun k ↦
    volume.withDensity fun z ↦ ENNReal.ofReal (rieszGreenConst n α) *
      (ENNReal.ofReal (tseq k))⁻¹ * (w z - stableSemigroupOp n α (tseq k) w z)
  have hpot_ρ : ∀ k x, rieszPotential n α (ρ k) x =
      (ENNReal.ofReal (tseq k))⁻¹ *
        ∫⁻ u in Ioc 0 (tseq k), stableSemigroupOp n α u w x ∂volume :=
    fun k x ↦ rieszPotential_withDensity_excessive_diff hα0 hα2 hαn (ht_pos k) hν hw_lsc hex hle x
  obtain ⟨hanti_all, hiSup_w⟩ := iSup_stableSemigroupOp_of_lowerSemicontinuous hα0 hα2 hw_lsc hex
  have hlow_ρ : ∀ k x, stableSemigroupOp n α (tseq k) w x ≤ rieszPotential n α (ρ k) x :=
    fun k x ↦ by
      rw [hpot_ρ k x]
      have h1 : stableSemigroupOp n α (tseq k) w x * ENNReal.ofReal (tseq k) ≤
          ∫⁻ u in Ioc 0 (tseq k), stableSemigroupOp n α u w x ∂volume := by
        have hvol : volume (Ioc (0 : ℝ) (tseq k)) = ENNReal.ofReal (tseq k) := by
          rw [Real.volume_Ioc, sub_zero]
        rw [← hvol, ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ioc fun u hu ↦ hanti_all x hu.1 (ht_pos k) hu.2
      calc stableSemigroupOp n α (tseq k) w x
          = (ENNReal.ofReal (tseq k))⁻¹ *
              (ENNReal.ofReal (tseq k) * stableSemigroupOp n α (tseq k) w x) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (ht_pos k)).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := mul_le_mul_right (by rwa [mul_comm]) _
  have hup_ρ : ∀ k x, rieszPotential n α (ρ k) x ≤ w x := fun k x ↦ by
    rw [hpot_ρ k x]
    have h1 : ∫⁻ u in Ioc 0 (tseq k), stableSemigroupOp n α u w x ∂volume ≤
        w x * ENNReal.ofReal (tseq k) := by
      refine ((setLIntegral_mono' measurableSet_Ioc fun u hu ↦ hex u hu.1 x).trans_eq
        (setLIntegral_const _ _)).trans_eq ?_
      rw [Real.volume_Ioc, sub_zero]
    calc (ENNReal.ofReal (tseq k))⁻¹ *
            ∫⁻ u in Ioc 0 (tseq k), stableSemigroupOp n α u w x ∂volume
        ≤ (ENNReal.ofReal (tseq k))⁻¹ * (ENNReal.ofReal (tseq k) * w x) :=
          mul_le_mul_right (by rwa [mul_comm]) _
      _ = w x := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (ht_pos k)).ne'
            ENNReal.ofReal_ne_top, one_mul]
  have hρ_le_ν : ∀ k x, rieszPotential n α (ρ k) x ≤ rieszPotential n α ν x :=
    fun k x ↦ (hup_ρ k x).trans (hle x)
  have hρ_adm : ∀ k, IsRieszAdmissible n α (ρ k) := fun k ↦
    isRieszAdmissible_of_exists_rieszPotential_lt_top hαn ⟨x₀, (hρ_le_ν k x₀).trans_lt hx₀⟩
  have := fun k ↦ (hρ_adm k).isLocallyFiniteMeasure
  let M : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (((1 + (m : ℝ)) * (1 + ‖x₀‖)) ^ ((n : ℝ) - α)) * rieszPotential n α ν x₀
  have hM_top : ∀ m, M m ≠ ⊤ := fun _ ↦ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀).ne
  have hρ_ball : ∀ (m : ℕ) (k : ℕ), ρ k (closedBall 0 (m : ℝ)) ≤ M m := fun m k ↦
    (measure_closedBall_le_rieszPotential hαn (Nat.cast_nonneg m) (ρ k) x₀).trans
      (mul_le_mul_right (hρ_le_ν k x₀) _)
  obtain ⟨μ₀, φ, hμ₀_loc, hφ_mono, hv⟩ :=
    exists_subseq_tendstoVaguely_of_closedBall_le ρ hM_top hρ_ball
  have hμ₀_le_w : ∀ x, rieszPotential n α μ₀ x ≤ w x := fun x ↦
    (rieszPotential_le_liminf_of_tendstoVaguely hv x).trans <|
      (liminf_le_liminf (Eventually.of_forall fun k ↦ hup_ρ (φ k) x)).trans_eq
        (liminf_const (f := atTop) (w x))
  have hμ₀_le_ν : ∀ x, rieszPotential n α μ₀ x ≤ rieszPotential n α ν x :=
    fun x ↦ (hμ₀_le_w x).trans (hle x)
  have hμ₀_adm : IsRieszAdmissible n α μ₀ := ⟨hμ₀_loc, x₀, (hμ₀_le_ν x₀).trans_lt hx₀⟩
  have hw_le_μ₀ : ∀ x, w x ≤ rieszPotential n α μ₀ x := fun x ↦ by
    rw [← hiSup_w x]; refine iSup_le fun u ↦ ?_
    let s : ℝ := u.1 / 2
    have hs : 0 < s := half_pos u.2
    have hPs_lim := tendsto_stableSemigroupOp_rieszPotential_of_tendstoVaguely
      hα0 hα2 hαn hs (fun k ↦ hρ_adm (φ k)) hμ₀_adm hν
      (fun k z ↦ hρ_le_ν (φ k) z) hμ₀_le_ν hv x
    have hev_le : ∀ᶠ k in atTop, stableSemigroupOp n α u.1 w x ≤
        stableSemigroupOp n α s (rieszPotential n α (ρ (φ k))) x := by
      filter_upwards [(ht_lim.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hs)]
        with k (htk : tseq (φ k) < s)
      calc stableSemigroupOp n α u.1 w x
          = stableSemigroupOp n α (2 * s) w x := by rw [mul_div_cancel₀ u.1 two_ne_zero]
        _ ≤ stableSemigroupOp n α (s + tseq (φ k)) w x :=
            hanti_all x (add_pos hs (ht_pos (φ k))) (mul_pos two_pos hs) (by linarith)
        _ = stableSemigroupOp n α s (stableSemigroupOp n α (tseq (φ k)) w) x :=
            (stableSemigroupOp_comp hα0 hα2 hs (ht_pos (φ k)) hw_lsc.measurable x).symm
        _ ≤ stableSemigroupOp n α s (rieszPotential n α (ρ (φ k))) x :=
            stableSemigroupOp_mono (hlow_ρ (φ k)) x
    exact (ge_of_tendsto hPs_lim hev_le).trans
      (stableSemigroupOp_rieszPotential_le hα0 hα2 hαn s μ₀ x)
  have hμ₀_eq : ∀ x, rieszPotential n α μ₀ x = w x :=
    fun x ↦ le_antisymm (hμ₀_le_w x) (hw_le_μ₀ x)
  exact ⟨μ₀, ⟨hμ₀_adm, hμ₀_eq⟩, fun μ' ⟨hμ'_adm, hμ'_eq⟩ ↦
    eq_of_rieszPotential_eq hα0 hα2 hαn hμ'_adm hμ₀_adm fun x ↦ (hμ'_eq x).trans (hμ₀_eq x).symm⟩

/-! ### 3. Directed monotone net convergence, minimum of potentials, and approximation -/

private theorem lowerSemicontinuous_ennreal_mul {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ≥0∞} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ f x * g x) := by
  intro x r hr
  have hg_pos : 0 < g x := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hr
  have hex_pq : ∃ q p : ℝ≥0, r < (q : ℝ≥0∞) * (p : ℝ≥0∞) ∧
      (q : ℝ≥0∞) < f x ∧ (p : ℝ≥0∞) < g x := by
    by_cases hftop : f x = ⊤
    · obtain ⟨p, hp0, hpg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min zero_lt_one hg_pos)
      have hp_pos : (0 : ℝ≥0∞) < (p : ℝ≥0∞) := hp0
      obtain ⟨q, hqr, hqtop⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
        (ENNReal.mul_lt_top (hr.trans_le le_top) (ENNReal.inv_lt_top.mpr hp_pos))
      refine ⟨q, p, ?_, hftop ▸ hqtop, hpg.trans_le (min_le_right _ _)⟩
      calc r = (r * (p : ℝ≥0∞)⁻¹) * (p : ℝ≥0∞) := by
              rw [mul_assoc, ENNReal.inv_mul_cancel hp_pos.ne' ENNReal.coe_ne_top, mul_one]
        _ < (q : ℝ≥0∞) * (p : ℝ≥0∞) := ENNReal.mul_lt_mul_left hp_pos.ne' ENNReal.coe_ne_top hqr
    · have hf_pos : 0 < f x := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hr
      have h1 : (f x)⁻¹ * r < g x := by
        calc (f x)⁻¹ * r < (f x)⁻¹ * (f x * g x) :=
              ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hftop)
                (ENNReal.inv_ne_top.mpr hf_pos.ne') hr
          _ = g x := by rw [← mul_assoc, ENNReal.inv_mul_cancel hf_pos.ne' hftop, one_mul]
      obtain ⟨p, hpr, hpg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h1
      have hp_pos : (0 : ℝ≥0∞) < (p : ℝ≥0∞) := zero_le.trans_lt hpr
      have hlt_fp : r < f x * (p : ℝ≥0∞) := by
        calc r = f x * ((f x)⁻¹ * r) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel hf_pos.ne' hftop, one_mul]
          _ < f x * (p : ℝ≥0∞) := ENNReal.mul_lt_mul_right hf_pos.ne' hftop hpr
      have h2 : r * (p : ℝ≥0∞)⁻¹ < f x := by
        calc r * (p : ℝ≥0∞)⁻¹ < (f x * (p : ℝ≥0∞)) * (p : ℝ≥0∞)⁻¹ :=
              ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
                (ENNReal.inv_ne_top.mpr hp_pos.ne') hlt_fp
          _ = f x := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hp_pos.ne' ENNReal.coe_ne_top, mul_one]
      obtain ⟨q, hqr, hqf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h2
      refine ⟨q, p, ?_, hqf, hpg⟩
      calc r = (r * (p : ℝ≥0∞)⁻¹) * (p : ℝ≥0∞) := by
              rw [mul_assoc, ENNReal.inv_mul_cancel hp_pos.ne' ENNReal.coe_ne_top, mul_one]
        _ < (q : ℝ≥0∞) * (p : ℝ≥0∞) := ENNReal.mul_lt_mul_left hp_pos.ne' ENNReal.coe_ne_top hqr
  obtain ⟨q, p, hr_qp, hqf, hpg⟩ := hex_pq
  filter_upwards [hf x (q : ℝ≥0∞) hqf, hg x (p : ℝ≥0∞) hpg] with x' hx'f hx'g
  exact hr_qp.trans_le (mul_le_mul hx'f.le hx'g.le zero_le zero_le)

private theorem lowerSemicontinuous_add_const {X : Type*} [TopologicalSpace X]
    {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) (q : ℝ≥0∞) :
    LowerSemicontinuous (fun x ↦ f x + q) := by
  intro x r hr
  by_cases hq_lt : r < q
  · exact Eventually.of_forall fun _ ↦ hq_lt.trans_le le_add_self
  · have hq_le : q ≤ r := not_lt.mp hq_lt
    have hq_top : q ≠ ⊤ := fun htop ↦ not_top_lt ((htop ▸ hq_le).trans_lt hr)
    have hsub : r - q < f x :=
      lt_of_add_lt_add_right (by rwa [tsub_add_cancel_of_le hq_le])
    filter_upwards [hf x (r - q) hsub] with x' hx'
    calc r = (r - q) + q := (tsub_add_cancel_of_le hq_le).symm
      _ < f x' + q := ENNReal.add_lt_add_right hq_top hx'

/-- **Monotone net convergence theorem for $\alpha$-Riesz potentials**: if $(\mu_s)_{s \in S}$ is a
family in $\mathfrak{M}^+$ indexed by a nonempty upward-directed preorder $S$ whose potentials
$\kappa_\alpha \mu_s$ increase with $s$ and are majorized by $\kappa_\alpha \nu$ for some
$\nu \in \mathfrak{M}^+$ ($0 < \alpha \le 2$, $\alpha < n$), then there exists a unique
$\mu_0 \in \mathfrak{M}^+$ such that $\kappa_\alpha \mu_0 = \sup_s \kappa_\alpha \mu_s$,
$\kappa_\alpha \mu_s \to \kappa_\alpha \mu_0$ pointwise along $S$, and $\mu_s \to \mu_0$ vaguely
along $S$. -/
theorem exists_isRieszAdmissible_tendsto_of_monotone_net {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {S : Type*} [Preorder S] [IsDirected S (· ≤ ·)] [Nonempty S]
    {μs : S → Measure (EuclideanSpace ℝ (Fin n))} (hμs : ∀ s, IsRieszAdmissible n α (μs s))
    (hmono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → ∀ x,
      rieszPotential n α (μs s₁) x ≤ rieszPotential n α (μs s₂) x)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsRieszAdmissible n α ν)
    (hle : ∀ s x, rieszPotential n α (μs s) x ≤ rieszPotential n α ν x) :
    ∃! μ₀ : Measure (EuclideanSpace ℝ (Fin n)),
      IsRieszAdmissible n α μ₀ ∧
      (∀ x, rieszPotential n α μ₀ x = ⨆ s, rieszPotential n α (μs s) x) ∧
      (∀ x, Tendsto (fun s ↦ rieszPotential n α (μs s) x) atTop
        (𝓝 (rieszPotential n α μ₀ x))) ∧
      TendstoVaguely atTop μs μ₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let w : E → ℝ≥0∞ := fun x ↦ ⨆ s, rieszPotential n α (μs s) x
  have hw_lsc : LowerSemicontinuous w :=
    lowerSemicontinuous_iSup fun s ↦ lowerSemicontinuous_rieszPotential n α (μs s)
  have hw_le : ∀ x, w x ≤ rieszPotential n α ν x := fun x ↦ iSup_le fun s ↦ hle s x
  have hPt_sup : ∀ t > 0, ∀ x : E,
      stableSemigroupOp n α t w x =
        ⨆ s, stableSemigroupOp n α t (rieszPotential n α (μs s)) x := fun t ht x ↦ by
    have hker_cont : Continuous (fun z : E ↦ ENNReal.ofReal (isotropicStableKernel n α t x z)) := by
      refine ENNReal.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
      have hmem : (t, (x, z₀)) ∈ Ioi (0 : ℝ) ×ˢ ((univ : Set E) ×ˢ (univ : Set E)) :=
        ⟨ht, trivial, trivial⟩
      have hc_joint := (continuousOn_isotropicStableKernel hα0 hα2).continuousAt
        ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds hmem)
      exact ContinuousAt.comp (f := fun z : E ↦ (t, (x, z))) hc_joint
        (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
    let f : S → E → ℝ≥0∞ := fun s z ↦
      ENNReal.ofReal (isotropicStableKernel n α t x z) * rieszPotential n α (μs s) z
    have hf_dir : Directed (· ≤ ·) f := fun s₁ s₂ ↦ by
      obtain ⟨s₃, hs₁₃, hs₂₃⟩ := directed_of (· ≤ ·) s₁ s₂
      exact ⟨s₃, fun z ↦ mul_le_mul_right (hmono hs₁₃ z) _,
        fun z ↦ mul_le_mul_right (hmono hs₂₃ z) _⟩
    have hf_lsc : ∀ s, LowerSemicontinuous (f s) := fun s ↦
      lowerSemicontinuous_ennreal_mul hker_cont.lowerSemicontinuous
        (lowerSemicontinuous_rieszPotential n α (μs s))
    rw [stableSemigroupOp_def]; simp_rw [w, ENNReal.mul_iSup]
    exact lintegral_iSup_directed_of_lowerSemicontinuous hf_dir hf_lsc
  have hex : ∀ t > 0, ∀ x : E, stableSemigroupOp n α t w x ≤ w x := fun t ht x ↦ by
    rw [hPt_sup t ht x]; refine iSup_le fun s ↦ ?_
    have := (hμs s).isLocallyFiniteMeasure
    exact (stableSemigroupOp_rieszPotential_le hα0 hα2 hαn t (μs s) x).trans
      (le_iSup (fun s' ↦ rieszPotential n α (μs s') x) s)
  obtain ⟨μ₀, ⟨hμ₀_adm, hμ₀_eq⟩, hμ₀_uniq⟩ :=
    exists_isRieszAdmissible_of_excessive hα0 hα2 hαn hν hw_lsc hex hw_le
  have hpt_lim : ∀ x : E,
      Tendsto (fun s ↦ rieszPotential n α (μs s) x) atTop (𝓝 (rieszPotential n α μ₀ x)) :=
    fun x ↦ hμ₀_eq x ▸ tendsto_atTop_iSup (fun _ _ hs ↦ hmono hs x)
  have hvag : TendstoVaguely atTop μs μ₀ := by
    refine tendstoVaguely_of_lintegral_rieszPotential_tendsto hα0 hα2 hαn hμs hμ₀_adm hν hle
      (fun φ _ ↦ ?_) (fun φ _ h hh ↦ ?_)
    · have hφ_lsc : LowerSemicontinuous (fun z : E ↦ ENNReal.ofReal (φ z)) :=
        (ENNReal.continuous_ofReal.comp φ.continuous).lowerSemicontinuous
      let F : S → E → ℝ≥0∞ := fun s z ↦ ENNReal.ofReal (φ z) * rieszPotential n α (μs s) z
      have hF_mono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → F s₁ ≤ F s₂ := fun _ _ hs z ↦
        mul_le_mul_right (hmono hs z) _
      have hF_dir : Directed (· ≤ ·) F := fun s₁ s₂ ↦ by
        obtain ⟨s₃, hs₁₃, hs₂₃⟩ := directed_of (· ≤ ·) s₁ s₂
        exact ⟨s₃, hF_mono hs₁₃, hF_mono hs₂₃⟩
      have hF_lsc : ∀ s, LowerSemicontinuous (F s) := fun s ↦
        lowerSemicontinuous_ennreal_mul hφ_lsc (lowerSemicontinuous_rieszPotential n α (μs s))
      have hsup_eq : ∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α μ₀ z ∂volume =
          ⨆ s, ∫⁻ z, F s z ∂volume := by
        simp_rw [hμ₀_eq, w, ENNReal.mul_iSup]
        exact lintegral_iSup_directed_of_lowerSemicontinuous hF_dir hF_lsc
      rw [hsup_eq]; exact tendsto_atTop_iSup fun _ _ hs ↦ lintegral_mono (hF_mono hs)
    · have hφ_lsc : LowerSemicontinuous (fun z : E ↦ ENNReal.ofReal (φ z)) :=
        (ENNReal.continuous_ofReal.comp φ.continuous).lowerSemicontinuous
      let G : S → E → ℝ≥0∞ := fun s z ↦
        ENNReal.ofReal (φ z) * stableSemigroupOp n α h (rieszPotential n α (μs s)) z
      have hG_mono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → G s₁ ≤ G s₂ := fun _ _ hs z ↦
        mul_le_mul_right (stableSemigroupOp_mono (hmono hs) z) _
      have hG_dir : Directed (· ≤ ·) G := fun s₁ s₂ ↦ by
        obtain ⟨s₃, hs₁₃, hs₂₃⟩ := directed_of (· ≤ ·) s₁ s₂
        exact ⟨s₃, hG_mono hs₁₃, hG_mono hs₂₃⟩
      have hG_lsc : ∀ s, LowerSemicontinuous (G s) := fun s ↦
        lowerSemicontinuous_ennreal_mul hφ_lsc (lowerSemicontinuous_stableSemigroupOp hα0 hα2 hh
          (lowerSemicontinuous_rieszPotential n α (μs s)))
      have hsup_eq : ∫⁻ z, ENNReal.ofReal (φ z) *
            stableSemigroupOp n α h (rieszPotential n α μ₀) z ∂volume =
          ⨆ s, ∫⁻ z, G s z ∂volume := by
        have hcongr : stableSemigroupOp n α h (rieszPotential n α μ₀) =
            stableSemigroupOp n α h w := funext fun z ↦ by
          rw [stableSemigroupOp_def, stableSemigroupOp_def]
          exact lintegral_congr fun y ↦ by rw [hμ₀_eq y]
        rw [hcongr]; simp_rw [hPt_sup h hh, ENNReal.mul_iSup]
        exact lintegral_iSup_directed_of_lowerSemicontinuous hG_dir hG_lsc
      rw [hsup_eq]; exact tendsto_atTop_iSup fun _ _ hs ↦ lintegral_mono (hG_mono hs)
  exact ⟨μ₀, ⟨hμ₀_adm, hμ₀_eq, hpt_lim, hvag⟩, fun μ' ⟨hμ'_adm, hμ'_eq, _, _⟩ ↦
    hμ₀_uniq μ' ⟨hμ'_adm, hμ'_eq⟩⟩

/-- For any $\mu_1, \mu_2 \in \mathfrak{M}^+$ and $q \in [0, \infty]$ ($0 < \alpha \le 2$,
$\alpha < n$), the pointwise minimum $\min(\kappa_\alpha \mu_1, \kappa_\alpha \mu_2 + q)$ is the
$\alpha$-Riesz potential of a unique measure $\mu_0 \in \mathfrak{M}^+$. -/
theorem exists_rieszPotential_eq_min_add_const {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRieszAdmissible n α μ₁) (hμ₂ : IsRieszAdmissible n α μ₂) (q : ℝ≥0∞) :
    ∃! μ₀ : Measure (EuclideanSpace ℝ (Fin n)),
      IsRieszAdmissible n α μ₀ ∧
      ∀ x, rieszPotential n α μ₀ x = min (rieszPotential n α μ₁ x) (rieszPotential n α μ₂ x + q) :=
  by
  have := hμ₁.isLocallyFiniteMeasure; have := hμ₂.isLocallyFiniteMeasure
  let w := fun x ↦ min (rieszPotential n α μ₁ x) (rieszPotential n α μ₂ x + q)
  have hw_lsc : LowerSemicontinuous w := fun x r hr ↦
    ((lowerSemicontinuous_rieszPotential n α μ₁ x r (hr.trans_le (min_le_left _ _))).and
      (lowerSemicontinuous_add_const (lowerSemicontinuous_rieszPotential n α μ₂) q x r
        (hr.trans_le (min_le_right _ _)))).mono fun _ ⟨h1, h2⟩ ↦ lt_min h1 h2
  have hex : ∀ t > 0, ∀ x, stableSemigroupOp n α t w x ≤ w x := fun t ht x ↦
    le_min
      ((stableSemigroupOp_mono (fun _ ↦ min_le_left _ _) x).trans
        (stableSemigroupOp_rieszPotential_le hα0 hα2 hαn t μ₁ x))
      ((stableSemigroupOp_mono (u := w) (v := rieszPotential n α μ₂ + fun _ ↦ q)
          (fun _ ↦ min_le_right _ _) x).trans <|
        (stableSemigroupOp_add hα0 hα2 t (measurable_rieszPotential n α μ₂) x).trans_le <| by
          rw [stableSemigroupOp_const hα0 hα2 ht q x]
          exact add_le_add_left (stableSemigroupOp_rieszPotential_le hα0 hα2 hαn t μ₂ x) q)
  exact exists_isRieszAdmissible_of_excessive hα0 hα2 hαn hμ₁ hw_lsc hex fun _ ↦ min_le_left _ _

/-- For any $\mu_1, \mu_2 \in \mathfrak{M}^+$ ($0 < \alpha \le 2$, $\alpha < n$), the pointwise
minimum $\min(\kappa_\alpha \mu_1, \kappa_\alpha \mu_2)$ is the $\alpha$-Riesz potential of a
unique measure $\mu_0 \in \mathfrak{M}^+$. -/
theorem exists_rieszPotential_eq_min {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRieszAdmissible n α μ₁) (hμ₂ : IsRieszAdmissible n α μ₂) :
    ∃! μ₀ : Measure (EuclideanSpace ℝ (Fin n)),
      IsRieszAdmissible n α μ₀ ∧
      ∀ x, rieszPotential n α μ₀ x = min (rieszPotential n α μ₁ x) (rieszPotential n α μ₂ x) := by
  simpa only [add_zero] using exists_rieszPotential_eq_min_add_const hα0 hα2 hαn hμ₁ hμ₂ 0

/-- Every admissible measure $\mu \in \mathfrak{M}^+$ ($0 < \alpha \le 2$, $\alpha < n$) is
approximated by a sequence $(\mu_j)_{j \in \mathbb{N}}$ in $\mathcal{E}^+_\alpha$ whose Riesz
potentials increase pointwise on $\mathbb{R}^n$ to $\kappa_\alpha \mu$ and which converges vaguely
to $\mu$. -/
theorem exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    ∃ μs : ℕ → Measure (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsFiniteRieszEnergy n α (μs j)) ∧
      (∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → ∀ x,
        rieszPotential n α (μs j₁) x ≤ rieszPotential n α (μs j₂) x) ∧
      (∀ j x, rieszPotential n α (μs j) x ≤ rieszPotential n α μ x) ∧
      (∀ x, (⨆ j, rieszPotential n α (μs j) x) = rieszPotential n α μ x) ∧
      (∀ x, Tendsto (fun j ↦ rieszPotential n α (μs j) x) atTop
        (𝓝 (rieszPotential n α μ x))) ∧
      TendstoVaguely atTop μs μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let lam : Measure E := volume.restrict (closedBall (0 : E) 1)
  have hlam_fin : IsFiniteRieszEnergy n α lam :=
    isFiniteRieszEnergy_volume_restrict_closedBall hα0 hαn 0 1
  have hlam_pos : ∀ x : E, 0 < rieszPotential n α lam x := fun x ↦ by
    have hvol_pos : 0 < volume (closedBall (0 : E) 1) := measure_closedBall_pos volume 0 one_pos
    have hc_pos : 0 < ENNReal.ofReal ((‖x‖ + 1) ^ (α - (n : ℝ))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    refine (ENNReal.mul_pos hc_pos.ne' hvol_pos.ne').trans_le ?_
    rw [rieszPotential_def, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_
    rcases eq_or_ne x y with rfl | hxy
    · rw [rieszKernel_diag_eq_top hαn]; exact le_top
    · rw [rieszKernel_of_ne hxy]
      have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hy
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hxy)
        ((norm_sub_le x y).trans (by linarith)) (sub_nonpos.mpr hαn.le))
  have hex_j : ∀ j : ℕ, ∃ μj : Measure E, IsRieszAdmissible n α μj ∧
      ∀ x, rieszPotential n α μj x =
        min (rieszPotential n α μ x) (rieszPotential n α ((j : ℝ≥0∞) • lam) x) :=
    fun j ↦ (exists_rieszPotential_eq_min hα0 hα2 hαn hμ
      (hlam_fin.smul (ENNReal.natCast_ne_top j)).isRieszAdmissible).exists
  choose μs hμs_adm hμs_eq using hex_j
  have hμs_fin : ∀ j, IsFiniteRieszEnergy n α (μs j) := fun j ↦
    isFiniteRieszEnergy_of_rieszPotential_le (hμs_adm j)
      (hlam_fin.smul (ENNReal.natCast_ne_top j)) fun x ↦ (hμs_eq j x).trans_le (min_le_right _ _)
  have hμs_mono : ∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → ∀ x,
      rieszPotential n α (μs j₁) x ≤ rieszPotential n α (μs j₂) x := fun j₁ j₂ hj x ↦ by
    rw [hμs_eq j₁ x, hμs_eq j₂ x, rieszPotential_smul, rieszPotential_smul]
    exact min_le_min_left _ (mul_le_mul_left (Nat.cast_le.mpr hj) _)
  have hμs_le : ∀ j x, rieszPotential n α (μs j) x ≤ rieszPotential n α μ x :=
    fun j x ↦ (hμs_eq j x).trans_le (min_le_left _ _)
  have hμs_sup : ∀ x, (⨆ j, rieszPotential n α (μs j) x) = rieszPotential n α μ x := fun x ↦ by
    refine le_antisymm (iSup_le fun j ↦ hμs_le j x) (le_of_forall_lt fun c hc ↦ ?_)
    have htop : (⨆ j : ℕ, (j : ℝ≥0∞) * rieszPotential n α lam x) = ⊤ := by
      rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul (hlam_pos x).ne']
    obtain ⟨j, hj⟩ := lt_iSup_iff.mp (htop ▸ hc.trans_le le_top)
    refine (lt_min hc hj).trans_le ?_
    rw [← rieszPotential_smul, ← hμs_eq j x]
    exact le_iSup (fun k ↦ rieszPotential n α (μs k) x) j
  obtain ⟨μ₀, ⟨hμ₀_adm, hμ₀_sup, hμ₀_lim, hμ₀_vag⟩, _⟩ :=
    exists_isRieszAdmissible_tendsto_of_monotone_net hα0 hα2 hαn hμs_adm hμs_mono hμ hμs_le
  have hμ₀_eq_μ : μ₀ = μ := eq_of_rieszPotential_eq hα0 hα2 hαn hμ₀_adm hμ
    fun x ↦ (hμ₀_sup x).trans (hμs_sup x)
  subst hμ₀_eq_μ
  exact ⟨μs, hμs_fin, hμs_mono, hμs_le, hμs_sup, hμ₀_lim, hμ₀_vag⟩

/-! ### 4. Complete maximum principle and polarity of the infinite-potential locus -/

/-- **Complete maximum principle for $\alpha$-Riesz potentials**: if $\mu \in \mathcal{E}^+_\alpha$,
$\nu \in \mathfrak{M}^+$, $q \in [0, \infty]$ ($0 < \alpha \le 2$, $\alpha < n$), and
$\kappa_\alpha \mu \le \kappa_\alpha \nu + q$ holds $\mu$-almost everywhere, then
$\kappa_\alpha \mu \le \kappa_\alpha \nu + q$ holds everywhere on $\mathbb{R}^n$. -/
theorem rieszPotential_le_add_of_ae_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsRieszAdmissible n α ν) {q : ℝ≥0∞}
    (hae : ∀ᵐ x ∂μ, rieszPotential n α μ x ≤ rieszPotential n α ν x + q) :
    ∀ x, rieszPotential n α μ x ≤ rieszPotential n α ν x + q := by
  obtain ⟨μ₀, ⟨hμ₀_adm, hμ₀_eq⟩, _⟩ :=
    exists_rieszPotential_eq_min_add_const hα0 hα2 hαn hμ.isRieszAdmissible hν q
  have hμ₀_le_μ : ∀ x, rieszPotential n α μ₀ x ≤ rieszPotential n α μ x :=
    fun x ↦ (hμ₀_eq x).trans_le (min_le_left _ _)
  have hμ₀ : IsFiniteRieszEnergy n α μ₀ :=
    isFiniteRieszEnergy_of_rieszPotential_le hμ₀_adm hμ hμ₀_le_μ
  have := hμ.isLocallyFiniteMeasure; have := hμ₀.isLocallyFiniteMeasure
  have hmut : rieszMutualEnergy n α μ μ₀ = rieszEnergy n α μ :=
    lintegral_congr_ae (hae.mono fun x hx ↦ (hμ₀_eq x).trans (min_eq_left hx))
  have hE_le : rieszEnergy n α μ₀ ≤ rieszEnergy n α μ := by
    calc rieszEnergy n α μ₀ = ∫⁻ x, rieszPotential n α μ₀ x ∂μ₀ := rfl
      _ ≤ ∫⁻ x, rieszPotential n α μ x ∂μ₀ := lintegral_mono hμ₀_le_μ
      _ = rieszMutualEnergy n α μ μ₀ := rieszMutualEnergy_comm μ₀ μ
      _ = rieszEnergy n α μ := hmut
  have hdist_le : rieszEnergyDistSq n α μ μ₀ ≤ 0 := by
    rw [rieszEnergyDistSq_def, hmut]
    linarith [ENNReal.toReal_mono hμ.rieszEnergy_lt_top.ne hE_le]
  have hμμ₀ : μ = μ₀ := (rieszEnergyDistSq_eq_zero_iff hα0 hαn hμ hμ₀).mp
    (le_antisymm hdist_le (rieszEnergyDistSq_nonneg hαn hμ hμ₀))
  intro x; rw [hμμ₀, hμ₀_eq x]; exact min_le_right _ _

/-- Real-constant `ENNReal.ofReal` form of the complete maximum principle for $\alpha$-Riesz
potentials ($0 < \alpha \le 2$, $\alpha < n$). -/
theorem rieszPotential_le_add_ofReal_of_ae_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsRieszAdmissible n α ν) {q : ℝ}
    (hae : ∀ᵐ x ∂μ, rieszPotential n α μ x ≤ rieszPotential n α ν x + ENNReal.ofReal q) :
    ∀ x, rieszPotential n α μ x ≤ rieszPotential n α ν x + ENNReal.ofReal q :=
  rieszPotential_le_add_of_ae_le hα0 hα2 hαn hμ hν hae

/-- `EReal`-valued complete maximum principle for $\alpha$-Riesz potentials with a nonnegative real
constant $q \ge 0$ ($0 < \alpha \le 2$, $\alpha < n$). -/
theorem rieszPotential_ereal_le_add_of_ae_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsRieszAdmissible n α ν) {q : ℝ} (hq : 0 ≤ q)
    (hae : ∀ᵐ x ∂μ,
      (rieszPotential n α μ x : EReal) ≤ (rieszPotential n α ν x : EReal) + (q : EReal)) :
    ∀ x, (rieszPotential n α μ x : EReal) ≤ (rieszPotential n α ν x : EReal) + (q : EReal) := by
  have hq_eq : (q : EReal) = ((ENNReal.ofReal q) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hq]
  have hae' : ∀ᵐ x ∂μ, rieszPotential n α μ x ≤ rieszPotential n α ν x + ENNReal.ofReal q :=
    hae.mono fun x hx ↦ by
      rw [hq_eq, ← EReal.coe_ennreal_add] at hx
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hx
  intro x; rw [hq_eq, ← EReal.coe_ennreal_add]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (rieszPotential_le_add_of_ae_le hα0 hα2 hαn hμ hν hae' x)

/-- **Domination principle for $\alpha$-Riesz potentials**: if $\mu \in \mathcal{E}^+_\alpha$,
$\nu \in \mathfrak{M}^+$ ($0 < \alpha \le 2$, $\alpha < n$), and
$\kappa_\alpha \mu \le \kappa_\alpha \nu$ holds $\mu$-almost everywhere, then
$\kappa_\alpha \mu \le \kappa_\alpha \nu$ holds everywhere on $\mathbb{R}^n$. -/
theorem rieszPotential_le_of_ae_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsRieszAdmissible n α ν)
    (hae : ∀ᵐ x ∂μ, rieszPotential n α μ x ≤ rieszPotential n α ν x) :
    ∀ x, rieszPotential n α μ x ≤ rieszPotential n α ν x := by
  simpa only [add_zero] using rieszPotential_le_add_of_ae_le hα0 hα2 hαn hμ hν (q := 0)
    (by simpa only [add_zero] using hae)

/-- **Frostman maximum principle for $\alpha$-Riesz potentials**: if $\mu \in \mathcal{E}^+_\alpha$,
$q \in [0, \infty]$ ($0 < \alpha \le 2$, $\alpha < n$), and $\kappa_\alpha \mu \le q$ holds
$\mu$-almost everywhere, then $\kappa_\alpha \mu \le q$ holds everywhere on $\mathbb{R}^n$. -/
theorem rieszPotential_le_const_of_ae_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) {q : ℝ≥0∞}
    (hae : ∀ᵐ x ∂μ, rieszPotential n α μ x ≤ q) :
    ∀ x, rieszPotential n α μ x ≤ q := by
  simpa only [rieszPotential_zero, zero_add] using
    rieszPotential_le_add_of_ae_le hα0 hα2 hαn hμ (isRieszAdmissible_zero n α) (q := q)
      (by simpa only [rieszPotential_zero, zero_add] using hae)

/-- **Polarity of the infinite-potential locus**: for $0 < \alpha \le 2$, $\alpha < n$, and any
$\mu \in \mathfrak{M}^+$, the set $\{x \in \mathbb{R}^n \mid \kappa_\alpha \mu(x) = \infty\}$ has
inner $\alpha$-Riesz capacity zero. -/
theorem innerRieszCapacity_rieszPotential_eq_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    innerRieszCapacity n α {x | rieszPotential n α μ x = ⊤} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ.isLocallyFiniteMeasure
  rw [innerRieszCapacity_eq_zero_iff_forall_compact]
  intro K hKc hKsub τ hτ hτ_conc
  have := hτ.isLocallyFiniteMeasure
  by_contra hτ_ne
  have hτK_pos : 0 < τ K := by
    have hsum := measure_add_measure_compl (μ := τ) hKc.measurableSet
    rw [hτ_conc, add_zero] at hsum
    exact pos_iff_ne_zero.mpr fun h0 ↦ hτ_ne (Measure.measure_univ_eq_zero.mp (hsum.symm.trans h0))
  have hτ_fin_ae : ∀ᵐ x ∂τ, rieszPotential n α τ x < ⊤ :=
    ae_lt_top (measurable_rieszPotential n α τ) hτ.rieszEnergy_lt_top.ne
  let EM : ℕ → Set E := fun M ↦ {x ∈ K | rieszPotential n α τ x ≤ (M : ℝ≥0∞)}
  have hEM_meas : ∀ M, MeasurableSet (EM M) := fun _ ↦
    hKc.measurableSet.inter (measurableSet_le (measurable_rieszPotential n α τ) measurable_const)
  have hex_M : ∃ M : ℕ, 0 < τ (EM M) := by
    by_contra hno; push Not at hno
    have h0_M : ∀ M, τ (EM M) = 0 := fun M ↦ nonpos_iff_eq_zero.mp (hno M)
    have hK_sub : K ⊆ {x : E | ¬ rieszPotential n α τ x < ⊤} ∪ ⋃ M : ℕ, EM M := fun x hxK ↦ by
      by_cases hlt : rieszPotential n α τ x < ⊤
      · right
        have hle : rieszPotential n α τ x ≤ (⌈(rieszPotential n α τ x).toReal⌉₊ : ℝ≥0∞) := by
          calc rieszPotential n α τ x
              = ENNReal.ofReal (rieszPotential n α τ x).toReal :=
                (ENNReal.ofReal_toReal hlt.ne).symm
            _ ≤ ENNReal.ofReal (⌈(rieszPotential n α τ x).toReal⌉₊ : ℝ) :=
                ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
            _ = (⌈(rieszPotential n α τ x).toReal⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast _
        exact mem_iUnion.mpr ⟨⌈(rieszPotential n α τ x).toReal⌉₊, hxK, hle⟩
      · exact Or.inl hlt
    exact hτK_pos.ne' (measure_mono_null hK_sub
      (measure_union_null (ae_iff.mp hτ_fin_ae) (measure_iUnion_null h0_M)))
  obtain ⟨M, hEM_pos⟩ := hex_M
  let τ' : Measure E := τ.restrict (EM M)
  have hτ' : IsFiniteRieszEnergy n α τ' := hτ.restrict (EM M)
  have := hτ'.isLocallyFiniteMeasure
  have hτ'_univ_lt : τ' univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show EM M ⊆ K from fun _ hx ↦ hx.1)).trans_lt hKc.measure_lt_top
  have hτ'_le_M : ∀ y : E, rieszPotential n α τ' y ≤ (M : ℝ≥0∞) :=
    rieszPotential_le_const_of_ae_le hα0 hα2 hαn hτ' <| by
      filter_upwards [ae_restrict_mem (hEM_meas M)] with x hx
      exact (rieszPotential_mono Measure.restrict_le_self x).trans hx.2
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 (max R₀ 0)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hEM_R : EM M ⊆ closedBall (0 : E) R := fun x hx ↦
    closedBall_subset_closedBall ((le_max_left R₀ 0).trans (le_max_right 1 _)) (hR₀ hx.1)
  have hmut_lt : rieszMutualEnergy n α μ τ' < ⊤ := by
    have hfar := (isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn μ).mp hμ
    rw [rieszMutualEnergy_def, ← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : E))
      (ε := 2 * R))]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine ((lintegral_mono hτ'_le_M).trans_eq (setLIntegral_const _ _)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M)
          (isCompact_closedBall (0 : E) (2 * R)).measure_lt_top)
    · let C : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((n : ℝ) - α)) * τ' univ
      have hC_top : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hτ'_univ_lt
      have hsub_far : (closedBall (0 : E) (2 * R))ᶜ ⊆ {y : E | 1 < ‖y‖} := fun y hy ↦
        (by linarith : (1 : ℝ) ≤ 2 * R).trans_lt (by simpa [mem_closedBall_zero_iff] using hy)
      refine ((setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_).trans_eq
        (lintegral_const_mul' C (fun y : E ↦ ‖y‖ₑ ^ (α - (n : ℝ))) hC_top.ne)).trans_lt
        ((mul_le_mul_right (lintegral_mono_set hsub_far) _).trans_lt
          (ENNReal.mul_lt_top hC_top hfar))
      have hyR : 2 * R < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
      have hy_pos : 0 < ‖y‖ := by linarith
      have hrest_τ' : τ' = τ'.restrict (EM M) := by
        dsimp only [τ']; rw [Measure.restrict_restrict (hEM_meas M), inter_self]
      rw [rieszPotential_def, hrest_τ']
      have hker_bd : ∀ x ∈ EM M, rieszKernel n α y x ≤
          ENNReal.ofReal (2 ^ ((n : ℝ) - α)) * ‖y‖ₑ ^ (α - (n : ℝ)) := fun x hx ↦ by
        have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hEM_R hx
        have hyx_half : ‖y‖ / 2 ≤ ‖y - x‖ := by have := norm_sub_norm_le y x; linarith
        have hyx_ne : y ≠ x := fun heq ↦ by
          rw [heq] at hy_pos; rw [heq, sub_self, norm_zero] at hyx_half; linarith
        rw [rieszKernel_of_ne hyx_ne, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hyx_half
          (sub_nonpos.mpr hαn.le)).trans_eq ?_)
        rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
      calc ∫⁻ x in EM M, rieszKernel n α y x ∂τ'
          ≤ ∫⁻ _x in EM M, ENNReal.ofReal (2 ^ ((n : ℝ) - α)) * ‖y‖ₑ ^ (α - (n : ℝ)) ∂τ' :=
            setLIntegral_mono' (hEM_meas M) hker_bd
        _ ≤ (ENNReal.ofReal (2 ^ ((n : ℝ) - α)) * ‖y‖ₑ ^ (α - (n : ℝ))) * τ' univ := by
            rw [setLIntegral_const]; exact mul_le_mul_right (measure_mono (subset_univ _)) _
        _ = C * ‖y‖ₑ ^ (α - (n : ℝ)) := by dsimp only [C]; ring
  have hmut_top : rieszMutualEnergy n α μ τ' = ⊤ := by
    rw [rieszMutualEnergy_comm μ τ', rieszMutualEnergy_def]; dsimp only [τ']
    rw [setLIntegral_congr_fun (hEM_meas M) (g := fun _ ↦ (⊤ : ℝ≥0∞))
      (fun _ hx ↦ hKsub hx.1), setLIntegral_const, ENNReal.top_mul hEM_pos.ne']
  exact hmut_lt.ne hmut_top

/-- For $0 < \alpha \le 2$, $\alpha < n$, and $\mu \in \mathfrak{M}^+$,
$\kappa_\alpha \mu(x) < \infty$ holds nearly everywhere on $\mathbb{R}^n$. -/
theorem nearlyEverywhereOn_rieszPotential_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    NearlyEverywhereOn n α univ (fun x ↦ rieszPotential n α μ x < ⊤) := by
  rw [nearlyEverywhereOn_iff, show {x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) |
      ¬ rieszPotential n α μ x < ⊤} = {x | rieszPotential n α μ x = ⊤} by
    ext x; simp [lt_top_iff_ne_top]]
  exact innerRieszCapacity_rieszPotential_eq_top hα0 hα2 hαn hμ

/-- For $0 < \alpha \le 2$, $\alpha < n$, and any signed measure $\xi \in \mathfrak{M}$, both
Jordan potentials $\kappa_\alpha \xi^+$ and $\kappa_\alpha \xi^-$ are finite nearly everywhere on
$\mathbb{R}^n$. -/
theorem nearlyEverywhereOn_rieszPotential_posPart_and_negPart_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {ξ : SignedRadonMeasure n} (hξ : ξ ∈ rieszSignedSubmodule n α) :
    NearlyEverywhereOn n α univ
      (fun x ↦ rieszPotential n α ξ.posPart x < ⊤ ∧ rieszPotential n α ξ.negPart x < ⊤) := by
  have hne := nearlyEverywhereOn_rieszPotential_lt_top hα0 hα2 hαn
    ((mem_rieszSignedSubmodule_iff hα0 hαn).mp hξ)
  rw [nearlyEverywhereOn_iff] at hne ⊢
  rwa [show {x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) |
      ¬ (rieszPotential n α ξ.posPart x < ⊤ ∧ rieszPotential n α ξ.negPart x < ⊤)} =
      {x ∈ univ | ¬ rieszPotential n α ξ.totalVariation x < ⊤} by
    ext x
    simp only [SignedRadonMeasure.totalVariation_def, rieszPotential_add, ENNReal.add_lt_top]]

/-- For $0 < \alpha \le 2$, $\alpha < n$, and any signed measure $\xi \in \mathfrak{M}$, the signed
Riesz potential $\kappa_\alpha \xi$ is finite ($\ne \pm\infty$) nearly everywhere on
$\mathbb{R}^n$. -/
theorem nearlyEverywhereOn_rieszSignedPotential_ne_top_and_ne_bot {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {ξ : SignedRadonMeasure n} (hξ : ξ ∈ rieszSignedSubmodule n α) :
    NearlyEverywhereOn n α univ
      (fun x ↦ rieszSignedPotential n α ξ x ≠ ⊤ ∧ rieszSignedPotential n α ξ x ≠ ⊥) := by
  have hboth := nearlyEverywhereOn_rieszPotential_posPart_and_negPart_lt_top hα0 hα2 hαn hξ
  rw [nearlyEverywhereOn_iff] at hboth ⊢
  have hcoe : ∀ {a : ℝ≥0∞}, a ≠ ⊤ → (a : EReal) = ((a.toReal : ℝ) : EReal) := fun {a} ha ↦ by
    conv_lhs => rw [← ENNReal.ofReal_toReal ha]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  have hsub : {x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) |
        ¬ (rieszSignedPotential n α ξ x ≠ ⊤ ∧ rieszSignedPotential n α ξ x ≠ ⊥)} ⊆
      {x ∈ univ | ¬ (rieszPotential n α ξ.posPart x < ⊤ ∧ rieszPotential n α ξ.negPart x < ⊤)} :=
    fun x hx ↦ ⟨trivial, fun hfin ↦ hx.2 (by
      rw [rieszSignedPotential_def, hcoe hfin.1.ne, hcoe hfin.2.ne, ← EReal.coe_sub]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)⟩
  exact nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub).trans_eq hboth)

end Papers.arxiv_2202_12418
