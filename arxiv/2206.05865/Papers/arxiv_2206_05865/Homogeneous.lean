module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05865.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.List.TFAE
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.FreeModule.Determinant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Group.Units

/-!
# Section 2: Homogeneous Functions and Multivariate Generalizations (`arxiv-2206.05865`)

Formalization of Section 2 of Randles–Saloff-Coste (`arXiv:2206.05865`), *On-diagonal
asymptotics for heat kernels of a class of inhomogeneous partial differential operators*:

## Main declarations

- `IsNonExpanding.trace_nonneg`, `IsContracting.trace_pos`: trace bounds for one-parameter groups.
- `polar_decomp`, `polar_decomp_unique`, `polar_decomp_sphere`: polar decompositions.
- `posHomChar`, `nmhChar`: five- and six-way `List.TFAE` characterizations.
- `symSubgroup`, `isCompact_symSet`, `isCompact_symSubgroup`, `trace_eq_of_mem_expSet`,
  `homOrder`: compactness of `Sym(P)`, trace invariance, and homogeneous order.
- `integrable_exp_neg_mul`, `integral_exp_neg_mul`: exponential integrability and Gamma formula.
- `comp_nmh`, `comp_neg_nmh`: composition with nondegenerate multivariate homogeneous maps.
- `IsPositiveHomogeneous.const_mul`, `IsPositiveHomogeneous.comp_neg`,
  `IsPositiveHomogeneous.prod_add`, `IsPositiveHomogeneous.comp_continuousLinearEquiv`,
  `IsPositiveHomogeneous.add_of_mem_expSet`: scaling, negation, direct-sum, and equivalence API.

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`: Prop. at L317–330, `prop:PosHomChar`, `prop:HomOrder`,
  `lem:ExpIntegrability`, `prop:NMHChar`, `prop:CompIsPosHom`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2206_05865

open Bornology Filter MeasureTheory Topology

public section

/-! ### Contracting groups, trace bounds, and sphere polar decomposition -/

section OneParamGroupBasicAsymp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `{t^E}` is contracting, then `oneParamGroup E t → 0` as `t → 0⁺`. -/
theorem IsContracting.tendsto_oneParamGroup {E : V →L[ℝ] V} (hE : IsContracting E) :
    Tendsto (oneParamGroup E) (𝓝[>] 0) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (isContracting_iff.mp hE)

/-- If `{t^E}` is contracting, then `t^E v → 0` as `t → 0⁺` for every `v : V`. -/
theorem IsContracting.tendsto_apply {E : V →L[ℝ] V} (hE : IsContracting E) (v : V) :
    Tendsto (fun t => oneParamGroup E t v) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun _ => ContinuousLinearMap.le_opNorm _ _) ?_
  simpa using (isContracting_iff.mp hE).mul_const ‖v‖

/-- `{t^I}` is contracting on `ℝ`. -/
theorem isContracting_id_real : IsContracting (ContinuousLinearMap.id ℝ ℝ) := by
  rw [isContracting_iff]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  refine ContinuousLinearMap.opNorm_le_bound _ ht.1.le fun x => ?_
  have hid : oneParamGroup (ContinuousLinearMap.id ℝ ℝ) t x = t • x := by
    simpa [one_smul, Real.rpow_one] using oneParamGroup_smul_id 1 ht.1 x
  rw [hid, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1, id_eq, Real.norm_eq_abs]

/-- Any exponent `E ∈ Exp(P)` forces `P 0 = 0`. -/
theorem map_zero_of_mem_expSet {P : V → ℝ} {E : V →L[ℝ] V} (hE : E ∈ ExpSet P) : P 0 = 0 := by
  have h2 := (mem_expSet_iff.mp hE) 2 (by norm_num) 0; rw [map_zero] at h2; linarith

end OneParamGroupBasicAsymp

section OneParamGroupAsymptotics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- If `{t^E}` is contracting and `v ≠ 0`, then `‖t^E v‖ → ∞` as `t → ∞`. -/
theorem IsContracting.tendsto_norm_apply_atTop {E : V →L[ℝ] V} (hE : IsContracting E)
    {v : V} (hv : v ≠ 0) : Tendsto (fun t => ‖oneParamGroup E t v‖) atTop atTop := by
  rw [tendsto_atTop]; intro M
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let B : ℝ := max M 1 + 1; have hBpos : 0 < B := by positivity
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (isContracting_iff.mp hE) (‖v‖ / B) (by positivity)
  refine eventually_atTop.mpr ⟨max 1 (2 / δ), fun t ht => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht)
  have ht_inv : t⁻¹ < δ := (inv_lt_comm₀ hδpos ht_pos).mp
    (lt_of_lt_of_le (by simpa [one_div] using div_lt_div_of_pos_right one_lt_two hδpos)
      (le_trans (le_max_right _ _) ht))
  have hnorm_inv : ‖oneParamGroup E t⁻¹‖ < ‖v‖ / B := by
    simpa [Real.dist_eq, abs_of_pos (inv_pos.mpr ht_pos)] using
      hδ (inv_pos.mpr ht_pos) (by rwa [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr ht_pos)])
  have hlt : ‖v‖ ≤ (‖v‖ / B) * ‖oneParamGroup E t v‖ := calc
    ‖v‖ = ‖oneParamGroup E t⁻¹ (oneParamGroup E t v)‖ := by
        rw [oneParamGroup_inv, oneParamGroup_apply_neg_cancel E ht_pos]
    _ ≤ ‖oneParamGroup E t⁻¹‖ * ‖oneParamGroup E t v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖v‖ / B) * ‖oneParamGroup E t v‖ :=
        mul_le_mul_of_nonneg_right hnorm_inv.le (norm_nonneg _)
  have h1 : ‖v‖ * B ≤ ‖v‖ * ‖oneParamGroup E t v‖ := by
    have hmul := mul_le_mul_of_nonneg_right hlt hBpos.le
    rwa [mul_right_comm (‖v‖ / B), div_mul_cancel₀ _ hBpos.ne'] at hmul
  exact le_trans (le_max_left M 1) (le_trans (by linarith) (le_of_mul_le_mul_left h1 hvpos))

/-- Conjugating a generator `E` by a continuous linear equivalence `L` conjugates `t^E`. -/
theorem oneParamGroup_conj {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W ≃L[ℝ] V) (E : V →L[ℝ] V) (t : ℝ) :
    oneParamGroup (L.symm.toContinuousLinearMap ∘L E ∘L L.toContinuousLinearMap) t =
      L.symm.toContinuousLinearMap ∘L oneParamGroup E t ∘L L.toContinuousLinearMap := by
  let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (W →L[ℝ] W) := .restrictScalars ℚ ℝ _
  let φ : (V →L[ℝ] V) →ₐ[ℝ] (W →L[ℝ] W) :=
    { toFun := fun A => L.symm.toContinuousLinearMap ∘L A ∘L L.toContinuousLinearMap
      map_one' := by ext w; simp
      map_mul' := fun _ _ => by ext w; simp
      map_zero' := by ext w; simp
      map_add' := fun _ _ => by ext w; simp
      commutes' := fun _ => by ext w; simp }
  have hcont : Continuous φ :=
    (ContinuousLinearMap.compL ℝ W V W L.symm.toContinuousLinearMap).continuous.comp
      ((ContinuousLinearMap.compL ℝ W V V).flip L.toContinuousLinearMap).continuous
  have hsmul : φ ((Real.log t) • E) =
      (Real.log t) • (L.symm.toContinuousLinearMap ∘L E ∘L L.toContinuousLinearMap) :=
    map_smul φ _ _
  rw [oneParamGroup_def, oneParamGroup_def, ← hsmul]
  exact (NormedSpace.map_exp φ hcont ((Real.log t) • E)).symm

/-- Sphere polar decomposition (Bui–Randles Prop. A.5, existence): every nonzero `v` equals
`t^E η` for some `t > 0` and `‖η‖ = 1` when `{t^E}` is contracting. -/
theorem polar_decomp_sphere_exists {E : V →L[ℝ] V} (hE : IsContracting E) {v : V} (hv : v ≠ 0) :
    ∃ (t : ℝ) (η : V), 0 < t ∧ ‖η‖ = 1 ∧ v = oneParamGroup E t η := by
  have hg_cont : ContinuousOn (fun s => ‖oneParamGroup E s v‖) (Set.Ioi 0) :=
    ((continuousOn_oneParamGroup E).clm_apply continuousOn_const).norm
  have hg_zero : Tendsto (fun s => ‖oneParamGroup E s v‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hE.tendsto_apply v)
  obtain ⟨s₁, hs₁_g, hs₁_pos⟩ :=
    ((hg_zero.eventually (Iio_mem_nhds zero_lt_one)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨s₂, hs₂_gt, hs₂_gt1⟩ := ((Filter.eventually_gt_atTop (max s₁ 1)).and
    ((hE.tendsto_norm_apply_atTop hv) (Filter.Ioi_mem_atTop 1))).exists
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Ioi 0 := fun _ hs => lt_of_lt_of_le hs₁_pos.1 hs.1
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc
    (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hs₂_gt)) (hg_cont.mono hsub)
    ⟨hs₁_g.le, hs₂_gt1.le⟩
  refine ⟨s⁻¹, oneParamGroup E s v, inv_pos.mpr (hsub hs_mem), hs_eq, ?_⟩
  rw [oneParamGroup_inv]; exact (oneParamGroup_apply_neg_cancel E (hsub hs_mem) v).symm

/-- Growth property of sphere polar decomposition: for contracting `E` and `T > 0`, large `‖v‖`
forces `T < t` whenever `v = t^E η` with `‖η‖ = 1` and `t > 0`. -/
theorem polar_decomp_sphere_growth {E : V →L[ℝ] V} (hE : IsContracting E) {T : ℝ} (hT : 0 < T) :
    ∃ R : ℝ, 0 < R ∧ ∀ {v : V} {t : ℝ} {η : V},
      R < ‖v‖ → 0 < t → ‖η‖ = 1 → v = oneParamGroup E t η → T < t := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (isContracting_iff.mp hE) 1 zero_lt_one
  let m := min (δ / 2) T; have hm_pos : 0 < m := lt_min (half_pos hδpos) hT
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuousOn_oneParamGroup E).norm.mono fun s (hs : s ∈ Set.Icc m T) =>
      lt_of_lt_of_le hm_pos hs.1)).bddAbove
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro v t η hv ht hη heq; by_contra hle; push Not at hle
  have hnorm_t : ‖oneParamGroup E t‖ ≤ max 1 M := by
    by_cases htm : t < m
    · have htδ : t < δ := lt_of_lt_of_le htm (le_trans (min_le_left _ _) (by linarith))
      have h1 : ‖oneParamGroup E t‖ < 1 := by
        simpa [Real.dist_eq, abs_of_pos ht] using
          hδ ht (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
      exact le_trans h1.le (le_max_left _ _)
    · push Not at htm; exact le_trans (hM ⟨t, ⟨htm, hle⟩, rfl⟩) (le_max_right _ _)
  exact not_lt_of_ge (heq ▸ (ContinuousLinearMap.le_opNorm _ _).trans
    (by rw [hη, mul_one]; exact hnorm_t)) hv

/-- Combined sphere polar decomposition (Bui–Randles Prop. A.5): for contracting `E` and `T > 0`,
large `v` admit `v = t^E η` with `T < t` and `‖η‖ = 1`. -/
theorem polar_decomp_sphere {E : V →L[ℝ] V} (hE : IsContracting E) {T : ℝ} (hT : 0 < T) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : V, R < ‖v‖ →
      ∃ (t : ℝ) (η : V), T < t ∧ ‖η‖ = 1 ∧ v = oneParamGroup E t η := by
  obtain ⟨R, hRpos, hgrowth⟩ := polar_decomp_sphere_growth hE hT
  refine ⟨R, hRpos, fun v hv => ?_⟩
  obtain ⟨t, η, ht, hη, heq⟩ :=
    polar_decomp_sphere_exists hE (norm_pos_iff.mp (lt_trans hRpos hv))
  exact ⟨t, η, hgrowth hv ht hη heq, hη, heq⟩

end OneParamGroupAsymptotics

section TraceBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Proposition 2.2 (non-expanding part): if `{t^E}` is non-expanding, then `tr E ≥ 0`. -/
theorem IsNonExpanding.trace_nonneg {E : V →L[ℝ] V} (hE : IsNonExpanding E) :
    0 ≤ LinearMap.trace ℝ V E.toLinearMap := by
  obtain ⟨M, hM⟩ := isNonExpanding_iff.mp hE
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : V →L[ℝ] V) M).image
    ContinuousLinearMap.continuous_det).bddAbove
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ (LinearMap.trace ℝ V E.toLinearMap) ≤ C := fun t ht =>
    oneParamGroup_det E ht.1 ▸ hC ⟨oneParamGroup E t,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hM t ht, rfl⟩
  by_contra hneg; push Not at hneg
  let B : ℝ := max C 1 + 1; have hBpos : 0 < B := by positivity
  let t : ℝ := (B ^ ((-LinearMap.trace ℝ V E.toLinearMap)⁻¹))⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (Real.rpow_pos_of_pos hBpos _)
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow
    (by dsimp [B]; linarith [le_max_right C 1]) (inv_nonneg.mpr (neg_pos.mpr hneg).le))
  have htr : t ^ (LinearMap.trace ℝ V E.toLinearMap) = B := by
    dsimp [t]; rw [Real.inv_rpow (Real.rpow_nonneg hBpos.le _), ← Real.rpow_mul hBpos.le,
      inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne, Real.rpow_neg_one, inv_inv]
  linarith [htr ▸ hbound t ⟨ht_pos, ht_le1⟩, le_max_left C 1]

/-- Proposition 2.2 (contracting part): on nontrivial `V`, if `{t^E}` is contracting,
then `tr E > 0`. -/
theorem IsContracting.trace_pos [Nontrivial V] {E : V →L[ℝ] V} (hE : IsContracting E) :
    0 < LinearMap.trace ℝ V E.toLinearMap := by
  rcases hE.isNonExpanding.trace_nonneg.eq_or_lt with hzero | hpos
  · have hlim : Tendsto (fun t : ℝ => LinearMap.det (oneParamGroup E t).toLinearMap)
        (𝓝[>] 0) (𝓝 (LinearMap.det (0 : V →ₗ[ℝ] V))) :=
      (ContinuousLinearMap.continuous_det.continuousAt (x := (0 : V →L[ℝ] V))).tendsto.comp
        hE.tendsto_oneParamGroup
    have hdet0 : LinearMap.det (0 : V →ₗ[ℝ] V) = 0 := by
      rw [LinearMap.det_zero, zero_pow (Module.finrank_pos (R := ℝ) (M := V)).ne']
    have hlim1 : Tendsto (fun t : ℝ => LinearMap.det (oneParamGroup E t).toLinearMap)
        (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [oneParamGroup_det E ht, ← hzero, Real.rpow_zero])
    exact absurd (tendsto_nhds_unique (hdet0 ▸ hlim) hlim1) zero_ne_one
  · exact hpos

private lemma tendsto_sum_zero_of_forall {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∑ i ∈ s, f i t) (𝓝[>] 0) (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_seq_not_tendsto_of_not_isContracting {E : V →L[ℝ] V}
    (hE : ¬ IsContracting E) : ∃ (v : V) (ε : ℝ) (t : ℕ → ℝ),
      0 < ε ∧ (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        ∀ k, ε ≤ ‖oneParamGroup E (t k) v‖ := by
  let b := Module.finBasis ℝ V
  have hnot : ¬ ∀ i, Tendsto (fun t => ‖oneParamGroup E t (b i)‖) (𝓝[>] 0) (𝓝 0) := by
    intro hall; apply hE; rw [isContracting_iff]
    let L : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := b.equivFunL.toContinuousLinearMap
    have hbound : ∀ t : ℝ, ‖oneParamGroup E t‖ ≤ ‖L‖ * ∑ i, ‖oneParamGroup E t (b i)‖ := by
      intro t; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hmap : oneParamGroup E t v = ∑ i, b.repr v i • oneParamGroup E t (b i) := by
        conv_lhs => rw [← b.sum_repr v]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.map_smul _ _ _
      rw [hmap]
      calc ‖∑ i, b.repr v i • oneParamGroup E t (b i)‖
          ≤ ∑ i, ‖b.repr v i‖ * ‖oneParamGroup E t (b i)‖ := by
            simpa [norm_smul] using
              norm_sum_le Finset.univ (fun i => b.repr v i • oneParamGroup E t (b i))
        _ ≤ ∑ i, (‖L‖ * ‖v‖) * ‖oneParamGroup E t (b i)‖ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right ((norm_le_pi_norm (L v) i).trans
              (ContinuousLinearMap.le_opNorm L v)) (norm_nonneg _)
        _ = (‖L‖ * ∑ i, ‖oneParamGroup E t (b i)‖) * ‖v‖ := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    simpa using tendsto_const_nhds.mul (tendsto_sum_zero_of_forall Finset.univ fun i _ => hall i)
  push Not at hnot; obtain ⟨i, hi⟩ := hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hi; push Not at hi; obtain ⟨ε, hεpos, hε⟩ := hi
  have hex : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < (k + 1 : ℝ)⁻¹ ∧ ε ≤ ‖oneParamGroup E t (b i)‖ := by
    intro k; obtain ⟨t, ht_mem, ht_dist, ht_ge⟩ := hε (k + 1 : ℝ)⁻¹ (by positivity)
    exact ⟨t, ht_mem, by simpa [Real.dist_eq, abs_of_pos ht_mem] using ht_dist,
      by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using ht_ge⟩
  choose t ht_pos ht_lt ht_ge using hex
  exact ⟨b i, ε, t, hεpos, ht_pos, squeeze_zero (fun k => (ht_pos k).le) (fun k => (ht_lt k).le)
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)), ht_ge⟩

end TraceBounds

/-! ### Polar decomposition, `posHomChar` (Prop. 2.3), and `nmhChar` (Prop. 2.9) -/

section PosHomChar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- `P`-level-set polar decomposition: every nonzero `ξ` factors as `(P ξ)^E η` with `η ∈ S_P`. -/
theorem polar_decomp {P : V → ℝ} (hPd : IsPositiveDefinite P) {E : V →L[ℝ] V} (hE : E ∈ ExpSet P)
    {ξ : V} (hξ : ξ ≠ 0) :
    0 < P ξ ∧ oneParamGroup E (P ξ)⁻¹ ξ ∈ unitalLevelSet P ∧
      ξ = oneParamGroup E (P ξ) (oneParamGroup E (P ξ)⁻¹ ξ) := by
  have hPpos : 0 < P ξ := ((isPositiveDefinite_iff.mp hPd).1 ξ).lt_of_ne'
    fun h => hξ ((isPositiveDefinite_iff.mp hPd).2 ξ |>.mp h)
  refine ⟨hPpos, ?_, ?_⟩
  · rw [mem_unitalLevelSet_iff, ← (mem_expSet_iff.mp hE) (P ξ)⁻¹ (inv_pos.mpr hPpos) ξ]
    exact inv_mul_cancel₀ hPpos.ne'
  · rw [oneParamGroup_inv]; exact (oneParamGroup_neg_apply_cancel E hPpos ξ).symm

/-- Uniqueness of the `P`-level-set polar decomposition. -/
theorem polar_decomp_unique {P : V → ℝ} {E : V →L[ℝ] V} (hE : E ∈ ExpSet P)
    {ξ η : V} {r : ℝ} (hr : 0 < r) (hη : η ∈ unitalLevelSet P)
    (heq : ξ = oneParamGroup E r η) :
    r = P ξ ∧ η = oneParamGroup E (P ξ)⁻¹ ξ := by
  have hPξ : P ξ = r := by
    rw [heq, ← (mem_expSet_iff.mp hE) r hr η, mem_unitalLevelSet_iff.mp hη, mul_one]
  refine ⟨hPξ.symm, ?_⟩
  rw [hPξ, heq, oneParamGroup_inv]; exact (oneParamGroup_apply_neg_cancel E hr η).symm

/-- Membership in a sublevel set `{ξ | P ξ < t₀}` in polar coordinates. -/
theorem mem_sublevel_iff_polar {P : V → ℝ} (hPd : IsPositiveDefinite P) {E : V →L[ℝ] V}
    (hE : E ∈ ExpSet P) {t₀ : ℝ} {ξ : V} (hξ : ξ ≠ 0) :
    P ξ < t₀ ↔ ∃ t ∈ Set.Ioo 0 t₀, ∃ η ∈ unitalLevelSet P, ξ = oneParamGroup E t η := by
  constructor
  · intro hlt; obtain ⟨hPpos, hη, heq⟩ := polar_decomp hPd hE hξ
    exact ⟨P ξ, ⟨hPpos, hlt⟩, oneParamGroup E (P ξ)⁻¹ ξ, hη, heq⟩
  · rintro ⟨t, ⟨ht_pos, ht_lt⟩, η, hη, rfl⟩
    rwa [← (mem_expSet_iff.mp hE) t ht_pos η, mem_unitalLevelSet_iff.mp hη, mul_one]

end PosHomChar

section PosHomBasic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The unit ball `B_P = {ξ | P ξ < 1}` of a positive homogeneous function is open. -/
theorem IsPositiveHomogeneous.isOpen_unitBall {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    IsOpen (unitBall P) := by
  rw [unitBall_def]; exact isOpen_lt (isPositiveHomogeneous_iff.mp hP).1 continuous_const

end PosHomBasic

private lemma isBounded_of_tendsto_cobounded {W : Type*} [NormedAddCommGroup W] {f : W → ℝ}
    (hf : Tendsto f (cobounded W) atTop) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : W, R < ‖x‖ → B < f x := by
  obtain ⟨R, _, hR⟩ := (hasBasis_cobounded_norm.tendsto_iff atTop_basis).mp hf (B + 1) trivial
  exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => by
    have hfx : B + 1 ≤ f x := hR x (le_trans (le_max_left R 1) hx.le); linarith⟩

section CharHelpers

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma isPathConnected_compl_closedBall_of_two_le_finrank
    (hfin : 2 ≤ Module.finrank ℝ W) (M : ℝ) :
    IsPathConnected (Metric.closedBall (0 : W) M)ᶜ := by
  rcases lt_or_ge M 0 with hMneg | hMnonneg
  · have hcompl : (Metric.closedBall (0 : W) M)ᶜ = Set.univ := by
      ext x; simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
        Set.mem_univ, iff_true]; exact lt_of_lt_of_le hMneg (norm_nonneg x)
    exact hcompl ▸ isPathConnected_univ
  · have hrank : 1 < Module.rank ℝ W := by rw [← Module.finrank_eq_rank]; exact_mod_cast hfin
    let R : ℝ := M + 1; have hR_pos : 0 < R := by linarith
    have hsphere := isPathConnected_sphere hrank (0 : W) hR_pos.le
    obtain ⟨y₀, hy₀⟩ := hsphere.nonempty
    have hy₀_norm : ‖y₀‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hy₀
    have hy₀_mem : y₀ ∈ (Metric.closedBall (0 : W) M)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hy₀_norm]; linarith
    refine ⟨y₀, hy₀_mem, fun {x} hx => ?_⟩
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hMnonneg hx
    let x' : W := (R / ‖x‖) • x
    have hx'_sphere : x' ∈ Metric.sphere (0 : W) R := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR_pos.le hx_pos.le), div_mul_cancel₀ R hx_pos.ne']
    have hjoin1 : JoinedIn (Metric.closedBall (0 : W) M)ᶜ x x' := by
      refine ⟨⟨⟨fun s => ((1 - (s : ℝ)) + (s : ℝ) * (R / ‖x‖)) • x, by fun_prop⟩,
        by simp, by simp [x']⟩, fun s => ?_⟩
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
        Path.coe_mk_mk]
      have hs_nn : 0 ≤ (1 - (s : ℝ)) + (s : ℝ) * (R / ‖x‖) :=
        add_nonneg (sub_nonneg.mpr s.2.2) (mul_nonneg s.2.1 (div_nonneg hR_pos.le hx_pos.le))
      rw [norm_smul, Real.norm_of_nonneg hs_nn, add_mul, mul_assoc, div_mul_cancel₀ R hx_pos.ne']
      rcases eq_or_lt_of_le s.2.1 with hs0 | _
      · simp [← hs0, hx]
      · nlinarith [s.2.2]
    have hjoin2 : JoinedIn (Metric.closedBall (0 : W) M)ᶜ x' y₀ :=
      (hsphere.joinedIn x' hx'_sphere y₀ hy₀).mono fun z hz => by
        have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hzR]; linarith
    exact (hjoin1.trans hjoin2).symm

private lemma clm_eq_smul_id_of_finrank_eq_one (hfin : Module.finrank ℝ W = 1)
    (A : W →L[ℝ] W) : ∃ a : ℝ, A = a • ContinuousLinearMap.id ℝ W := by
  let b := Module.finBasisOfFinrankEq ℝ W hfin
  refine ⟨b.repr (A (b 0)) 0, ?_⟩; ext x
  have hx : x = (b.repr x 0) • b 0 := by simpa using (b.sum_repr x).symm
  have hAe : A (b 0) = (b.repr (A (b 0)) 0) • b 0 := by simpa using (b.sum_repr (A (b 0))).symm
  conv_lhs => rw [hx, map_smul, hAe, smul_smul, mul_comm]
  rw [smul_apply, ContinuousLinearMap.id_apply]; conv_rhs => rw [hx, smul_smul]

private lemma exists_norm_gt_imp_one_lt_of_isCompact_level {f : W → ℝ} (hf_cont : Continuous f)
    (hComp : IsCompact {ζ : W | f ζ = 1}) {E' : W →L[ℝ] W}
    (hLim : ∀ v : W, v ≠ 0 → Tendsto (fun t => f (oneParamGroup E' t v)) atTop atTop) :
    ∃ M : ℝ, 0 < M ∧ ∀ ζ : W, M < ‖ζ‖ → 1 < f ζ := by
  by_cases hsub : Subsingleton W
  · exact ⟨1, zero_lt_one, fun ζ hζ => by simp [Subsingleton.elim ζ 0] at hζ; linarith⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨M₀, hM₀⟩ := hComp.isBounded.subset_closedBall 0
    let M : ℝ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hne1 : ∀ ζ : W, M < ‖ζ‖ → f ζ ≠ 1 := fun ζ hζ hf1 => not_lt_of_ge (le_trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ hf1) (le_max_left _ _)) hζ
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : W) M).image hf_cont).bddAbove
    have hgt1 : ∀ v : W, v ≠ 0 →
        ∃ t : ℝ, 0 < t ∧ M < ‖oneParamGroup E' t v‖ ∧ 1 < f (oneParamGroup E' t v) := by
      intro v hv
      obtain ⟨t, ht1, ht_gt⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
        ((hLim v hv) (Filter.Ioi_mem_atTop (max 1 C)))).exists
      refine ⟨t, ht1, ?_, lt_of_le_of_lt (le_max_left 1 C) ht_gt⟩
      by_contra hle; push Not at hle
      exact not_lt_of_ge
        (hC ⟨_, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩)
        (lt_of_le_of_lt (le_max_right 1 C) ht_gt)
    refine ⟨M, hM_pos, fun ζ hζ => ?_⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := W))) with h1 | h2
    · have hfin1 : Module.finrank ℝ W = 1 := h1.symm
      let b := Module.finBasisOfFinrankEq ℝ W hfin1
      have hζ_eq : ζ = (b.repr ζ 0) • b 0 := by simpa using (b.sum_repr ζ).symm
      let c : ℝ := b.repr ζ 0
      have hc_ne : c ≠ 0 := fun hc0 => by
        have hc0' : b.repr ζ 0 = 0 := hc0
        have h0 : ζ = 0 := by rw [hζ_eq, hc0', zero_smul]
        rw [h0, norm_zero] at hζ; exact not_lt_of_ge hM_pos.le hζ
      let v : W := if 0 < c then b 0 else -b 0
      have hv_ne : v ≠ 0 := by dsimp [v]; split_ifs <;> simp [b.ne_zero 0]
      have hζ_smul : ζ = |c| • v := by
        dsimp [v]; split_ifs with hcpos
        · rwa [abs_of_pos hcpos]
        · push Not at hcpos
          rwa [abs_of_neg (lt_of_le_of_ne hcpos hc_ne), neg_smul, smul_neg, neg_neg]
      obtain ⟨a, ha⟩ := clm_eq_smul_id_of_finrank_eq_one hfin1 E'
      obtain ⟨t, ht_pos, hMt, hft⟩ := hgt1 v hv_ne
      have htE : oneParamGroup E' t v = (t ^ a) • v := by
        rw [ha]; exact oneParamGroup_smul_id a ht_pos v
      have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht_pos a
      have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
      let γ : ℝ → W := fun u => ((1 - u) * t ^ a + u * |c|) • v
      have hγ_ne1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, f (γ u) ≠ 1 := fun u hu => hne1 (γ u) (by
        have hnorm0 : M < ‖(t ^ a) • v‖ := htE ▸ hMt
        have hnorm1 : M < ‖|c| • v‖ := hζ_smul ▸ hζ
        rw [norm_smul, Real.norm_of_nonneg hta_pos.le] at hnorm0
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le] at hnorm1
        have hcoeff_nn : 0 ≤ (1 - u) * t ^ a + u * |c| := by
          have := hu.1; have := hu.2; positivity
        dsimp [γ]; rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        rcases eq_or_lt_of_le hu.1 with rfl | _; · simpa using hnorm0
        · have := hu.2; nlinarith)
      by_contra hle1; push Not at hle1
      have hlt1 : f (γ 1) < 1 := lt_of_le_of_ne (by simpa [γ, hζ_smul] using hle1)
        (by simpa [γ, hζ_smul] using hne1 ζ hζ)
      have hgt1' : 1 < f (γ 0) := by simpa [γ, htE] using hft
      have hcontγ : Continuous (fun u : ℝ => ((1 - u) * t ^ a + u * |c|) • v) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).smul continuous_const
      obtain ⟨u, hu, hu1⟩ := (intermediate_value_Icc' zero_le_one
        (hf_cont.comp hcontγ).continuousOn) ⟨hlt1.le, hgt1'.le⟩
      exact hγ_ne1 u hu hu1
    · obtain ⟨v, hv⟩ := exists_ne (0 : W); obtain ⟨t, _, hMt, hft⟩ := hgt1 v hv
      obtain ⟨γ, hγ_mem⟩ := (isPathConnected_compl_closedBall_of_two_le_finrank h2 M).joinedIn
        (oneParamGroup E' t v) (by simpa [Metric.mem_closedBall, dist_zero_right] using hMt) ζ
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
      by_contra hle1; push Not at hle1
      let g : ℝ → ℝ := fun u => f (γ (Set.projIcc 0 1 zero_le_one u))
      have hg : Continuous g := hf_cont.comp (γ.continuous.comp continuous_projIcc)
      obtain ⟨u, _, hu1⟩ := (intermediate_value_Icc' zero_le_one hg.continuousOn)
        (show (1 : ℝ) ∈ Set.Icc (g 1) (g 0) by
          simp only [g, Set.projIcc_left, Set.projIcc_right]
          change f (γ 1) ≤ 1 ∧ 1 ≤ f (γ 0)
          rw [γ.target, γ.source]
          exact ⟨(lt_of_le_of_ne hle1 (hne1 ζ hζ)).le, hft.le⟩)
      exact hne1 _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hγ_mem _) hu1

private lemma isContracting_of_exists_norm_gt_imp_one_lt {f : W → ℝ} (hf_cont : Continuous f)
    (hf0 : ∀ ζ : W, f ζ = 0 → ζ = 0)
    (hM : ∃ M : ℝ, 0 < M ∧ ∀ ζ : W, M < ‖ζ‖ → 1 < f ζ) {E' : W →L[ℝ] W}
    (hZero : ∀ (v : W) (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun k => f (oneParamGroup E' (t k) v)) atTop (𝓝 0)) : IsContracting E' := by
  obtain ⟨M, _, hM⟩ := hM; by_contra hnot
  obtain ⟨v, ε, t, hεpos, ht_pos, ht_lim, hge⟩ := exists_seq_not_tendsto_of_not_isContracting hnot
  let ζ : ℕ → W := fun k => oneParamGroup E' (t k) v
  have hfζ_lim := hZero v t ht_pos ht_lim
  by_cases hbdd : ∃ R : ℝ, ∀ k : ℕ, ‖ζ k‖ ≤ R
  · obtain ⟨R, hR⟩ := hbdd
    obtain ⟨ζ₀, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : W) R).tendsto_subseq
      fun k => by simpa [Metric.mem_closedBall, dist_zero_right] using hR k
    have hε_le : ε ≤ ‖ζ₀‖ := ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun k => hge (φ k))
    have hf0_eq : f ζ₀ = 0 := tendsto_nhds_unique
      (hf_cont.continuousAt.tendsto.comp hφ_lim) (hfζ_lim.comp hφ_mono.tendsto_atTop)
    exact (norm_pos_iff.mp (lt_of_lt_of_le hεpos hε_le)) (hf0 ζ₀ hf0_eq)
  · push Not at hbdd
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hfζ_lim (Iio_mem_nhds zero_lt_one))
    obtain ⟨k, hk⟩ := hbdd (max M (∑ j ∈ Finset.range K, ‖ζ j‖))
    have hk_ge : K ≤ k := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (ζ j))
        (Finset.mem_range.mpr hlt)) (le_max_right _ _)) hk
    exact not_lt_of_ge (hK k hk_ge).le (hM (ζ k) (lt_of_le_of_lt (le_max_left _ _) hk))

end CharHelpers

section PosHomCharFinDim

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Proposition 2.3 (`posHomChar`): five-way characterization of positive homogeneity. -/
theorem posHomChar {P : V → ℝ} (hCont : Continuous P) (hPd : IsPositiveDefinite P)
    (hExp : (ExpSet P).Nonempty) :
    List.TFAE [
      IsCompact (unitalLevelSet P),
      ∃ M : ℝ, 0 < M ∧ ∀ ξ : V, M < ‖ξ‖ → 1 < P ξ,
      ∀ E ∈ ExpSet P, IsContracting E,
      ∃ E ∈ ExpSet P, IsContracting E,
      Tendsto P (cobounded V) atTop
    ] := by
  tfae_have 1 → 2 := fun hComp => by
    obtain ⟨E, hE⟩ := hExp
    refine exists_norm_gt_imp_one_lt_of_isCompact_level hCont
      (by simpa [unitalLevelSet_def] using hComp) (E' := E) fun v hv => ?_
    have hPv : 0 < P v := ((isPositiveDefinite_iff.mp hPd).1 v).lt_of_ne'
      fun h => hv ((isPositiveDefinite_iff.mp hPd).2 v |>.mp h)
    refine (tendsto_id.atTop_mul_const hPv).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    exact (mem_expSet_iff.mp hE) t ht v
  tfae_have 2 → 3 := fun hM E hE => isContracting_of_exists_norm_gt_imp_one_lt hCont
    (fun ξ h => (isPositiveDefinite_iff.mp hPd).2 ξ |>.mp h) hM fun v t ht_pos ht_lim => by
      have heq : (fun k => P (oneParamGroup E (t k) v)) = fun k => t k * P v :=
        funext fun k => ((mem_expSet_iff.mp hE) (t k) (ht_pos k) v).symm
      rw [heq]; simpa using ht_lim.mul_const (P v)
  tfae_have 3 → 4 := fun h => let ⟨E, hE⟩ := hExp; ⟨E, hE, h E hE⟩
  tfae_have 4 → 5 := by
    rintro ⟨E, hE, hEc⟩
    by_cases hsub : Subsingleton V
    · rw [hasBasis_cobounded_norm.tendsto_iff atTop_basis]
      exact fun M _ => ⟨1, trivial, fun ξ hξ => by simp [Subsingleton.elim ξ 0] at hξ; linarith⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨η₀, hη₀_mem, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one) hCont.continuousOn
      have hη₀_ne : η₀ ≠ 0 := norm_pos_iff.mp (by
        have : ‖η₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hη₀_mem
        linarith)
      have hc_pos : 0 < P η₀ := ((isPositiveDefinite_iff.mp hPd).1 η₀).lt_of_ne'
        fun h => hη₀_ne ((isPositiveDefinite_iff.mp hPd).2 η₀ |>.mp h)
      rw [hasBasis_cobounded_norm.tendsto_iff atTop_basis]; intro M _
      let T : ℝ := max M 0 / P η₀ + 1
      obtain ⟨R, _, hR⟩ := polar_decomp_sphere hEc (by positivity : 0 < T)
      refine ⟨R + 1, trivial, fun ξ hξ => ?_⟩
      obtain ⟨t, η, ht, hη, rfl⟩ := hR ξ (by linarith [show R + 1 ≤ ‖ξ‖ from hξ])
      have ht_pos : 0 < t := lt_trans (by positivity) ht
      rw [Set.mem_Ici, ← (mem_expSet_iff.mp hE) t ht_pos η]
      have hmul : T * P η₀ ≤ t * P η :=
        mul_le_mul ht.le (hmin (by simpa [Metric.mem_sphere, dist_zero_right] using hη))
          hc_pos.le ht_pos.le
      have hTmul : T * P η₀ = max M 0 + P η₀ := by
        dsimp [T]; rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', one_mul]
      linarith [le_max_left M 0]
  tfae_have 5 → 1 := fun hlim => by
    obtain ⟨R, _, hR⟩ := isBounded_of_tendsto_cobounded hlim 2
    refine (isCompact_closedBall (0 : V) R).of_isClosed_subset
      (by rw [unitalLevelSet_def]; exact isClosed_singleton.preimage hCont) fun ξ hξ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
    have h2 : 2 < P ξ := hR ξ hgt; rw [mem_unitalLevelSet_iff.mp hξ] at h2; norm_num at h2
  tfae_finish

/-- Positive homogeneity gives compactness of the unital level set `S_P`. -/
theorem IsPositiveHomogeneous.isCompact_unitalLevelSet {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) : IsCompact (unitalLevelSet P) := by
  obtain ⟨hC, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  have h := (posHomChar hC hPd ⟨E, hE⟩).out 1 4; exact h.mpr ⟨E, hE, hEc⟩

/-- Positive homogeneity gives `∃ M > 0, ∀ ξ, M < ‖ξ‖ → 1 < P ξ`. -/
theorem IsPositiveHomogeneous.exists_norm_gt_imp_one_lt {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) : ∃ M : ℝ, 0 < M ∧ ∀ ξ : V, M < ‖ξ‖ → 1 < P ξ := by
  obtain ⟨hC, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  have h := (posHomChar hC hPd ⟨E, hE⟩).out 2 4; exact h.mpr ⟨E, hE, hEc⟩

/-- Every exponent `E ∈ Exp(P)` of a positive homogeneous function is contracting. -/
theorem IsPositiveHomogeneous.isContracting_of_mem_expSet {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ ExpSet P) : IsContracting E := by
  obtain ⟨hC, hPd, E₀, hE₀, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  have h := (posHomChar hC hPd ⟨E₀, hE₀⟩).out 3 4; exact h.mpr ⟨E₀, hE₀, hEc⟩ E hE

/-- Positive homogeneity gives `P(ξ) → ∞` as `‖ξ‖ → ∞`. -/
theorem IsPositiveHomogeneous.tendsto_atTop {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) : Tendsto P (cobounded V) atTop := by
  obtain ⟨hC, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  have h := (posHomChar hC hPd ⟨E, hE⟩).out 5 4; exact h.mpr ⟨E, hE, hEc⟩

/-- `P` is positive homogeneous if continuous, positive definite, `Exp(P).Nonempty`, and `S_P`
compact. -/
theorem IsPositiveHomogeneous.of_isCompact_unitalLevelSet {P : V → ℝ}
    (hCont : Continuous P) (hPd : IsPositiveDefinite P) (hExp : (ExpSet P).Nonempty)
    (hComp : IsCompact (unitalLevelSet P)) : IsPositiveHomogeneous P := by
  have h := (posHomChar hCont hPd hExp).out 4 1
  obtain ⟨E, hE, hEc⟩ := h.mpr hComp
  exact isPositiveHomogeneous_iff.mpr ⟨hCont, hPd, E, hE, hEc⟩

/-- `P` is positive homogeneous if continuous, positive definite, `Exp(P).Nonempty`, and
`P(ξ) → ∞`. -/
theorem IsPositiveHomogeneous.of_tendsto_atTop {P : V → ℝ}
    (hCont : Continuous P) (hPd : IsPositiveDefinite P) (hExp : (ExpSet P).Nonempty)
    (hLim : Tendsto P (cobounded V) atTop) : IsPositiveHomogeneous P := by
  have h := (posHomChar hCont hPd hExp).out 4 5
  obtain ⟨E, hE, hEc⟩ := h.mpr hLim
  exact isPositiveHomogeneous_iff.mpr ⟨hCont, hPd, E, hE, hEc⟩

/-- The unit ball `B_P = {ξ | P ξ < 1}` of a positive homogeneous function is bounded. -/
theorem IsPositiveHomogeneous.isBounded_unitBall {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    Bornology.IsBounded (unitBall P) := by
  obtain ⟨M, _, hM⟩ := hP.exists_norm_gt_imp_one_lt
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun ξ hξ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
  exact not_lt_of_ge (mem_unitBall_iff.mp hξ).le (hM ξ hgt)

/-- The unit ball `B_P` of a positive homogeneous function is relatively compact. -/
theorem IsPositiveHomogeneous.isCompact_closure_unitBall {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) : IsCompact (closure (unitBall P)) :=
  let ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hP.isBounded_unitBall
  (isCompact_closedBall (0 : V) M).of_isClosed_subset isClosed_closure
    (closure_minimal hM Metric.isClosed_closedBall)

end PosHomCharFinDim

/-! ### Proposition 2.5: Symmetry group `Sym(P)`, trace invariance, and homogeneous order -/

section SymAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every symmetry `O ∈ Sym(P)` of a positive-definite function is injective. -/
theorem injective_of_mem_symSet {P : V → ℝ} (hPd : IsPositiveDefinite P)
    {O : V →L[ℝ] V} (hO : O ∈ SymSet P) : Function.Injective O := by
  intro x y hxy
  have hP0 : P (x - y) = 0 := by
    rw [← (mem_symSet_iff.mp hO) (x - y), map_sub, hxy, sub_self,
      (isPositiveDefinite_iff.mp hPd).2 0 |>.mpr rfl]
  exact sub_eq_zero.mp ((isPositiveDefinite_iff.mp hPd).2 (x - y) |>.mp hP0)

/-- The symmetry group `Sym(P)` as a subgroup of `(V →L[ℝ] V)ˣ`. -/
def symSubgroup (P : V → ℝ) : Subgroup (V →L[ℝ] V)ˣ where
  carrier := {u | (u : V →L[ℝ] V) ∈ SymSet P}
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, mem_symSet_iff] at hu hv ⊢
    intro ξ; rw [Units.val_mul, mul_apply_eq_comp, hu, hv]
  one_mem' := by rw [Set.mem_ofPred_eq, mem_symSet_iff]; intro ξ; simp
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, mem_symSet_iff] at hu ⊢; intro ξ
    have h := hu ((u⁻¹ : (V →L[ℝ] V)ˣ).val ξ)
    have hcancel : (u : V →L[ℝ] V) ((u⁻¹ : (V →L[ℝ] V)ˣ).val ξ) = ξ := by
      rw [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self]
    rwa [hcancel, eq_comm] at h

@[simp]
theorem mem_symSubgroup_iff {P : V → ℝ} {u : (V →L[ℝ] V)ˣ} :
    u ∈ symSubgroup P ↔ (u : V →L[ℝ] V) ∈ SymSet P := Iff.rfl

/-- Homogeneous order `μ_P = tr E` of a positive homogeneous function `P` (`0` otherwise). -/
noncomputable def homOrder (P : V → ℝ) : ℝ :=
  @dite ℝ (IsPositiveHomogeneous P) (Classical.propDecidable _)
    (fun h => LinearMap.trace ℝ V (isPositiveHomogeneous_iff.mp h).2.2.choose.toLinearMap)
    (fun _ => 0)

theorem homOrder_def (P : V → ℝ) :
    homOrder P = @dite ℝ (IsPositiveHomogeneous P) (Classical.propDecidable _)
      (fun h => LinearMap.trace ℝ V (isPositiveHomogeneous_iff.mp h).2.2.choose.toLinearMap)
      (fun _ => 0) := by rfl

/-- If `¬ IsPositiveHomogeneous P`, then `homOrder P = 0`. -/
theorem homOrder_eq_zero_of_not {P : V → ℝ} (hP : ¬ IsPositiveHomogeneous P) :
    homOrder P = 0 := by
  rw [homOrder_def, dite_eq_right]; intro h; exact absurd h hP

end SymAlgebra

section HomOrder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every symmetry `O ∈ Sym(P)` of a positive-definite function is invertible (`IsUnit O`). -/
theorem isUnit_of_mem_symSet {P : V → ℝ} (hPd : IsPositiveDefinite P)
    {O : V →L[ℝ] V} (hO : O ∈ SymSet P) : IsUnit O := by
  have hinj : Function.Injective O.toLinearMap := injective_of_mem_symSet hPd hO
  let e : V ≃L[ℝ] V := (LinearEquiv.ofBijective O.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have he : (e : V →L[ℝ] V) = O := by ext v; rfl
  exact ⟨⟨O, e.symm.toContinuousLinearMap, by ext v; simp [← he], by ext v; simp [← he]⟩, rfl⟩

/-- Proposition 2.5(1): `Sym(P)` is compact in `V →L[ℝ] V`. -/
theorem isCompact_symSet {P : V → ℝ} (hP : IsPositiveHomogeneous P) : IsCompact (SymSet P) := by
  have hCont : Continuous P := (isPositiveHomogeneous_iff.mp hP).1
  have hclosed : IsClosed (SymSet P) := by
    have heq : SymSet P = ⋂ ξ : V, {O : V →L[ℝ] V | P (O ξ) = P ξ} := by
      ext O; simp [mem_symSet_iff]
    rw [heq]; exact isClosed_iInter fun ξ => isClosed_singleton.preimage
      (hCont.comp (ContinuousLinearMap.apply ℝ V ξ).continuous)
  by_cases hsub : Subsingleton V
  · refine (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset hclosed fun O _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro v; simp [Subsingleton.elim v 0]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨M, _, hM⟩ := hP.exists_norm_gt_imp_one_lt
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hCont.continuousAt 1 zero_lt_one
    refine (isCompact_closedBall (0 : V →L[ℝ] V) (M / (r / 2))).of_isClosed_subset hclosed ?_
    intro O hO; rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    · let c : ℝ := (r / 2) / ‖v‖; have hc_pos : 0 < c := by positivity
      have hcv_norm : ‖c • v‖ = r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le,
          div_mul_cancel₀ _ (norm_pos_iff.mpr hv0).ne']
      have hPcv : P (c • v) < 1 := by
        have h1 := hr (by rw [dist_zero_right, hcv_norm]; linarith)
        rwa [(isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP).2.1).2 0 |>.mpr rfl,
          Real.dist_eq, sub_zero, abs_of_nonneg
          ((isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP).2.1).1 (c • v))] at h1
      have hOcv_le : ‖O (c • v)‖ ≤ M := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge ((mem_symSet_iff.mp hO (c • v)) ▸ hPcv).le (hM _ hgt)
      rw [O.map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le] at hOcv_le
      calc ‖O v‖ = c⁻¹ * (c * ‖O v‖) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left hOcv_le (inv_nonneg.mpr hc_pos.le)
        _ = M / (r / 2) * ‖v‖ := by dsimp [c]; field_simp

/-- Proposition 2.5(1): `Sym(P)` is a compact subgroup of `GL(V)`. -/
theorem isCompact_symSubgroup {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    IsCompact (symSubgroup P : Set (V →L[ℝ] V)ˣ) := by
  have heq : (symSubgroup P : Set (V →L[ℝ] V)ˣ) =
      Units.embedProduct (V →L[ℝ] V) ⁻¹' ((SymSet P) ×ˢ (MulOpposite.op '' SymSet P)) := by
    ext u
    simp only [SetLike.mem_coe, mem_symSubgroup_iff, Set.mem_preimage, Set.mem_prod,
      Units.embedProduct_apply, Set.mem_image, MulOpposite.op_inj, exists_eq_right]
    exact ⟨fun hu => ⟨hu, mem_symSubgroup_iff.mp
      ((symSubgroup P).inv_mem (mem_symSubgroup_iff.mpr hu))⟩, fun h => h.1⟩
  rw [heq]
  exact (Units.isClosedEmbedding_embedProduct).isProperMap.isCompact_preimage
    ((isCompact_symSet hP).prod ((isCompact_symSet hP).image MulOpposite.continuous_op))

/-- Proposition 2.5(1): `symSubgroup P` is a compact topological group. -/
theorem compactSpace_symSubgroup {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    CompactSpace (symSubgroup P) :=
  isCompact_iff_compactSpace.mp (isCompact_symSubgroup hP)

/-- Proposition 2.5(2): all exponents `E ∈ Exp(P)` have the same trace. -/
theorem trace_eq_of_mem_expSet {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E₁ E₂ : V →L[ℝ] V} (hE₁ : E₁ ∈ ExpSet P) (hE₂ : E₂ ∈ ExpSet P) :
    LinearMap.trace ℝ V E₁.toLinearMap = LinearMap.trace ℝ V E₂.toLinearMap := by
  obtain ⟨C, hC⟩ := ((isCompact_symSet hP).image ContinuousLinearMap.continuous_det).bddAbove
  have hmem : ∀ t : ℝ, 0 < t → oneParamGroup E₁ t * oneParamGroup (-E₂) t ∈ SymSet P :=
    fun t ht => mem_symSet_iff.mpr fun ξ => by
      rw [mul_apply_eq_comp, ← (mem_expSet_iff.mp hE₁) t ht _,
        ← oneParamGroup_inv, ← (mem_expSet_iff.mp hE₂) t⁻¹ (inv_pos.mpr ht) ξ,
        ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hdet_le : ∀ t : ℝ, 0 < t →
      t ^ (LinearMap.trace ℝ V E₁.toLinearMap - LinearMap.trace ℝ V E₂.toLinearMap) ≤ C := by
    intro t ht
    have hcomp : (oneParamGroup E₁ t * oneParamGroup (-E₂) t).toLinearMap =
        (oneParamGroup E₁ t).toLinearMap.comp (oneParamGroup (-E₂) t).toLinearMap := rfl
    have hdet : LinearMap.det (oneParamGroup E₁ t * oneParamGroup (-E₂) t).toLinearMap =
        t ^ (LinearMap.trace ℝ V E₁.toLinearMap - LinearMap.trace ℝ V E₂.toLinearMap) := by
      rw [hcomp, LinearMap.det_comp, oneParamGroup_det E₁ ht, oneParamGroup_det (-E₂) ht]
      simp only [ContinuousLinearMap.toLinearMap_neg, map_neg, sub_eq_add_neg, Real.rpow_add ht]
    exact hdet ▸ hC ⟨oneParamGroup E₁ t * oneParamGroup (-E₂) t, hmem t ht, rfl⟩
  by_contra hne
  let d : ℝ := LinearMap.trace ℝ V E₁.toLinearMap - LinearMap.trace ℝ V E₂.toLinearMap
  let B : ℝ := max C 1 + 1; have hBpos : 0 < B := by positivity
  have hpow : (B ^ d⁻¹) ^ d = B := by
    rw [← Real.rpow_mul hBpos.le, inv_mul_cancel₀ (sub_ne_zero.mpr hne), Real.rpow_one]
  linarith [hpow ▸ hdet_le (B ^ d⁻¹) (Real.rpow_pos_of_pos hBpos _), le_max_left C 1]

/-- For a positive homogeneous function `P` and any `E ∈ Exp(P)`, `homOrder P = tr E`. -/
theorem homOrder_eq_trace {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ ExpSet P) :
    homOrder P = LinearMap.trace ℝ V E.toLinearMap := by
  simp only [homOrder_def, hP, ↓reduceDIte]
  exact trace_eq_of_mem_expSet hP (isPositiveHomogeneous_iff.mp hP).2.2.choose_spec.1 hE

/-- On a nontrivial finite-dimensional space `V`, `homOrder P > 0`. -/
theorem homOrder_pos [Nontrivial V] {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    0 < homOrder P := by
  obtain ⟨_, _, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  rw [homOrder_eq_trace hP hE]; exact hEc.trace_pos

/-- `homOrder P ≥ 0` for any positive homogeneous function `P`. -/
theorem homOrder_nonneg {P : V → ℝ} (hP : IsPositiveHomogeneous P) : 0 ≤ homOrder P := by
  obtain ⟨_, _, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  rw [homOrder_eq_trace hP hE]; exact hEc.isNonExpanding.trace_nonneg

end HomOrder

/-! ### Lemma 2.8 (`lem:ExpIntegrability`): exponential integrability and exact integral -/

section ExpIntegrability

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The unit ball `B_P` has strictly positive Haar measure. -/
theorem measure_unitBall_pos {P : V → ℝ} (hP : IsPositiveHomogeneous P) : 0 < μ (unitBall P) :=
  hP.isOpen_unitBall.measure_pos μ ⟨0, by
    rw [mem_unitBall_iff, (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP).2.1).2 0
      |>.mpr rfl]; exact zero_lt_one⟩

omit [BorelSpace V] in
/-- The unit ball `B_P` has finite Haar measure. -/
theorem measure_unitBall_lt_top {P : V → ℝ} (hP : IsPositiveHomogeneous P) : μ (unitBall P) < ⊤ :=
  lt_of_le_of_lt (measure_mono subset_closure) hP.isCompact_closure_unitBall.measure_lt_top

omit [BorelSpace V] in
/-- The real-valued Haar measure `μ.real (unitBall P)` is strictly positive. -/
theorem measure_real_unitBall_pos {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    0 < μ.real (unitBall P) :=
  ENNReal.toReal_pos (measure_unitBall_pos μ hP).ne' (measure_unitBall_lt_top μ hP).ne

/-- Scaling of sublevel-set measure under `t > 0`. -/
theorem measure_sublevel_lt {P : V → ℝ} (hP : IsPositiveHomogeneous P) {t : ℝ} (ht : 0 < t) :
    μ {ξ | P ξ < t} = ENNReal.ofReal (t ^ homOrder P) * μ (unitBall P) := by
  obtain ⟨_, _, E, hE, _⟩ := isPositiveHomogeneous_iff.mp hP
  have hpre : {ξ : V | P ξ < t} = (oneParamGroup (-E) t) ⁻¹' unitBall P := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_unitBall_iff]
    rw [← oneParamGroup_inv, ← (mem_expSet_iff.mp hE) t⁻¹ (inv_pos.mpr ht) ξ]
    exact ⟨fun h => (mul_lt_mul_of_pos_left h (inv_pos.mpr ht)).trans_eq (inv_mul_cancel₀ ht.ne'),
      fun h => by
        have h1 := mul_lt_mul_of_pos_left h ht
        rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_one] at h1⟩
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (oneParamGroup_det_pos (-E) ht).ne'
  have hmap_apply : (Measure.map (oneParamGroup (-E) t).toLinearMap μ) (unitBall P) =
      μ ((oneParamGroup (-E) t) ⁻¹' unitBall P) :=
    Measure.map_apply (oneParamGroup (-E) t).continuous.measurable
      hP.isOpen_unitBall.measurableSet
  rw [hpre, ← hmap_apply, hmap, smul_apply, smul_eq_mul]
  congr 1; rw [oneParamGroup_det (-E) ht, ContinuousLinearMap.toLinearMap_neg, map_neg,
    Real.rpow_neg ht.le, inv_inv, abs_of_pos (Real.rpow_pos_of_pos ht _),
    homOrder_eq_trace hP hE]

/-- `ℝ≥0∞` integral evaluation of `exp (-ε * P ξ)` via Tonelli, Haar scaling, and `Gamma`. -/
theorem lintegral_exp_neg_mul {P : V → ℝ} (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (-ε * P ξ)) ∂μ =
      μ (unitBall P) * ENNReal.ofReal (Real.Gamma (homOrder P + 1) / ε ^ homOrder P) := by
  have hCont : Continuous P := (isPositiveHomogeneous_iff.mp hP).1
  have hPd : IsPositiveDefinite P := (isPositiveHomogeneous_iff.mp hP).2.1
  let F : V → ℝ → ENNReal :=
    fun ξ t => if P ξ < t then ENNReal.ofReal (ε * Real.exp (-ε * t)) else 0
  have hlayer : ∀ ξ : V, ENNReal.ofReal (Real.exp (-ε * P ξ)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), F ξ t := fun ξ => by
    have hsub := Set.Ioi_subset_Ioi ((isPositiveDefinite_iff.mp hPd).1 ξ)
    have hind : (fun t : ℝ => F ξ t) =
        (Set.Ioi (P ξ)).indicator (fun t => ENNReal.ofReal (ε * Real.exp (-ε * t))) := by
      ext t; simp [F, Set.indicator, Set.mem_Ioi]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr hsub]
    have hint_on : IntegrableOn (fun t : ℝ => ε * Real.exp (-ε * t)) (Set.Ioi (P ξ)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) (P ξ)).const_mul ε
    have heval : ∫ t in Set.Ioi (P ξ), ε * Real.exp (-ε * t) = Real.exp (-ε * P ξ) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hε) (P ξ)]; field_simp
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (Eventually.of_forall fun t => mul_nonneg hε.le (Real.exp_pos _).le), heval]
  simp_rw [hlayer]
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt (hCont.measurable.comp measurable_fst) measurable_snd)
      ((Real.continuous_exp.measurable.comp
        (measurable_snd.const_mul (-ε))).const_mul ε).ennreal_ofReal measurable_const
  rw [lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    hF_meas.aemeasurable]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ ξ, F ξ t ∂μ) = ENNReal.ofReal (ε * Real.exp (-ε * t) * t ^ homOrder P) *
        μ (unitBall P) := fun t ht => by
    have hind : (fun ξ : V => F ξ t) =
        {ξ : V | P ξ < t}.indicator (fun _ => ENNReal.ofReal (ε * Real.exp (-ε * t))) := by
      ext ξ; simp [F, Set.indicator]
    rw [hind, lintegral_indicator (measurableSet_lt hCont.measurable measurable_const),
      lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      measure_sublevel_lt μ hP ht, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hε.le (Real.exp_pos _).le)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_mul_const'' _ (by fun_prop),
    mul_comm _ (μ (unitBall P))]
  congr 1
  have hγ_pos : 0 < homOrder P + 1 := by linarith [homOrder_nonneg hP]
  have hint_gamma : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ homOrder P) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent hγ_pos
  have hcomp_int : IntegrableOn (fun t : ℝ => Real.exp (-(ε * t)) * (ε * t) ^ homOrder P)
      (Set.Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hind : (Set.Ioi (0 : ℝ)).indicator
          (fun t => Real.exp (-(ε * t)) * (ε * t) ^ homOrder P) =
        fun t => ((Set.Ioi (0 : ℝ)).indicator
          (fun s => Real.exp (-s) * s ^ homOrder P)) (ε * t) := by
      ext t; simp only [Set.indicator, Set.mem_Ioi, mul_pos_iff_of_pos_left hε]
    rw [hind, MeasureTheory.integrable_comp_mul_left_iff _ hε.ne',
      integrable_indicator_iff measurableSet_Ioi]
    exact hint_gamma
  have heq_fun : Set.EqOn (fun t : ℝ => ε * Real.exp (-ε * t) * t ^ homOrder P)
      (fun t => (ε * ε ^ (-homOrder P)) * (Real.exp (-(ε * t)) * (ε * t) ^ homOrder P))
      (Set.Ioi 0) := fun t ht => by
    dsimp only
    have hpow : ε ^ (-homOrder P) * ε ^ homOrder P = 1 := by
      rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    rw [Real.mul_rpow hε.le (le_of_lt ht)]
    calc ε * Real.exp (-ε * t) * t ^ homOrder P
        = ε * (ε ^ (-homOrder P) * ε ^ homOrder P) * Real.exp (-ε * t) * t ^ homOrder P := by
            rw [hpow, mul_one]
      _ = (ε * ε ^ (-homOrder P)) * (Real.exp (-(ε * t)) *
            (ε ^ homOrder P * t ^ homOrder P)) := by rw [neg_mul]; ring
  have hint_scaled : IntegrableOn (fun t : ℝ => ε * Real.exp (-ε * t) * t ^ homOrder P)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul hcomp_int (ε * ε ^ (-homOrder P)))
      heq_fun.symm measurableSet_Ioi
  have heval_int : ∫ t in Set.Ioi (0 : ℝ), ε * Real.exp (-ε * t) * t ^ homOrder P =
      Real.Gamma (homOrder P + 1) / ε ^ homOrder P := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_fun, integral_const_mul,
      integral_comp_mul_left_Ioi (fun s => Real.exp (-s) * s ^ homOrder P) 0 hε,
      mul_zero, smul_eq_mul]
    have hgam : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ homOrder P =
        Real.Gamma (homOrder P + 1) := by
      simpa [add_sub_cancel_right] using (Real.Gamma_eq_integral hγ_pos).symm
    have hscale : ε * ε ^ (-homOrder P) * ε⁻¹ = (ε ^ homOrder P)⁻¹ := by
      rw [mul_comm ε, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one, Real.rpow_neg hε.le]
    rw [hgam, ← mul_assoc, hscale, mul_comm, div_eq_mul_inv]
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ ε * Real.exp (-ε * t) * t ^ homOrder P :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_scaled hnn, heval_int]

/-- Lemma 2.8 (`lem:ExpIntegrability`, integrability): `ξ ↦ exp (-ε * P ξ)` is `L¹(μ)`. -/
theorem integrable_exp_neg_mul {P : V → ℝ} (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => Real.exp (-ε * P ξ)) μ := by
  refine ⟨(Real.continuous_exp.comp
    (continuous_const.mul (isPositiveHomogeneous_iff.mp hP).1)).aestronglyMeasurable, ?_⟩
  have hfin : ∫⁻ ξ, ENNReal.ofReal (Real.exp (-ε * P ξ)) ∂μ < ⊤ := by
    rw [lintegral_exp_neg_mul μ hP hε]
    exact ENNReal.mul_lt_top (measure_unitBall_lt_top μ hP) ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (lintegral_mono fun ξ => by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]) hfin

/-- Lemma 2.8 (`lem:ExpIntegrability`, formula):
`∫ exp (-ε * P ξ) ∂μ = μ.real (B_P) * Γ(μ_P + 1) / ε ^ μ_P`. -/
theorem integral_exp_neg_mul {P : V → ℝ} (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    ∫ ξ, Real.exp (-ε * P ξ) ∂μ =
      μ.real (unitBall P) * (Real.Gamma (homOrder P + 1) / ε ^ homOrder P) := by
  have hof : ENNReal.ofReal (∫ ξ, Real.exp (-ε * P ξ) ∂μ) =
      μ (unitBall P) * ENNReal.ofReal (Real.Gamma (homOrder P + 1) / ε ^ homOrder P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul μ hP hε)
      (Eventually.of_forall fun ξ => (Real.exp_pos _).le)]; exact lintegral_exp_neg_mul μ hP hε
  have hval := congr_arg ENNReal.toReal hof
  have hgam_nn : 0 ≤ Real.Gamma (homOrder P + 1) / ε ^ homOrder P :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith [homOrder_nonneg hP])).le
      (Real.rpow_nonneg hε.le _)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ξ => (Real.exp_pos _).le),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hgam_nn] at hval
  simpa [Measure.real] using hval

/-- Positivity of `∫ exp (-ε * P ξ) ∂μ` for positive homogeneous `P` and `ε > 0`. -/
theorem integral_exp_neg_mul_pos {P : V → ℝ} (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ ξ, Real.exp (-ε * P ξ) ∂μ := by
  rw [integral_exp_neg_mul μ hP hε]
  exact mul_pos (measure_real_unitBall_pos μ hP) (div_pos
    (Real.Gamma_pos_of_pos (by linarith [homOrder_nonneg hP])) (Real.rpow_pos_of_pos hε _))

/-- Specialization of Lemma 2.8 at `ε = 1`: `ξ ↦ exp (-P ξ)` is integrable. -/
theorem integrable_exp_neg {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    Integrable (fun ξ => Real.exp (-P ξ)) μ := by
  simpa using integrable_exp_neg_mul μ hP zero_lt_one

/-- Specialization of Lemma 2.8 at `ε = 1`: `∫ exp (-P ξ) ∂μ = μ.real (B_P) * Γ(μ_P + 1)`. -/
theorem integral_exp_neg {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    ∫ ξ, Real.exp (-P ξ) ∂μ = μ.real (unitBall P) * Real.Gamma (homOrder P + 1) := by
  simpa using integral_exp_neg_mul μ hP zero_lt_one

/-- Specialization of Lemma 2.8 at `ε = 1`: `0 < ∫ exp (-P ξ) ∂μ`. -/
theorem integral_exp_neg_pos {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    0 < ∫ ξ, Real.exp (-P ξ) ∂μ := by
  simpa using integral_exp_neg_mul_pos μ hP zero_lt_one

end ExpIntegrability

/-! ### Proposition 2.9 (`nmhChar`), Proposition 2.14 (`comp_nmh`), and operations -/

section MultivariateBasic

/-- Negating the output of a map preserves nondegeneracy. -/
theorem isNondegenerate_neg_iff {V W : Type*} [AddGroup V] [Zero W] {Q : W → V} :
    IsNondegenerate (fun ζ => -Q ζ) ↔ IsNondegenerate Q := by
  simp [isNondegenerate_iff]

section NormedMultivariate

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Negating the output of a map preserves homogeneity with respect to `(E, E')`. -/
theorem isHomogeneousPair_neg_iff {Q : W → V} {E : V →L[ℝ] V} {E' : W →L[ℝ] W} :
    IsHomogeneousPair (fun ζ => -Q ζ) E E' ↔ IsHomogeneousPair Q E E' := by
  simp only [isHomogeneousPair_iff, map_neg, neg_inj]

/-- Negating the output of a map preserves nondegenerate multivariate homogeneity. -/
theorem isNondegenerateMultivariateHomogeneous_neg_iff {Q : W → V} :
    IsNondegenerateMultivariateHomogeneous (fun ζ => -Q ζ) ↔
      IsNondegenerateMultivariateHomogeneous Q := by
  simp only [isNondegenerateMultivariateHomogeneous_iff, isNondegenerate_neg_iff,
    isHomogeneousPair_neg_iff]
  exact and_congr_left fun _ => ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

end NormedMultivariate

/-- Every positive homogeneous function is nondegenerate multivariate homogeneous (`V → ℝ`). -/
theorem IsPositiveHomogeneous.isNondegenerateMultivariateHomogeneous
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) : IsNondegenerateMultivariateHomogeneous P := by
  obtain ⟨hCont, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  refine isNondegenerateMultivariateHomogeneous_iff.mpr ⟨hCont,
    isNondegenerate_iff.mpr fun ξ hξ hP0 => hξ ((isPositiveDefinite_iff.mp hPd).2 ξ |>.mp hP0),
    ContinuousLinearMap.id ℝ ℝ, E, isHomogeneousPair_iff.mpr fun t ht ξ => ?_,
    isContracting_id_real, hEc⟩
  have hid : oneParamGroup (ContinuousLinearMap.id ℝ ℝ) t (P ξ) = t * P ξ := by
    simpa [one_smul, Real.rpow_one] using oneParamGroup_smul_id 1 ht (P ξ)
  rw [hid, (mem_expSet_iff.mp hE) t ht ξ]

end MultivariateBasic

section MultivariateChar

variable {V W : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Proposition 2.9 (`nmhChar`): six-way characterization of nondegenerate multivariate
homogeneous maps `Q : W → V`. -/
theorem nmhChar {Q : W → V} (hCont : Continuous Q) (hNd : IsNondegenerate Q)
    (hPair : ∃ (E : V →L[ℝ] V) (E' : W →L[ℝ] W),
      IsHomogeneousPair Q E E' ∧ IsContracting E) :
    List.TFAE [
      ∀ K : Set V, IsCompact K → IsCompact (Q ⁻¹' K),
      IsCompact (mvUnitalLevelSet Q),
      ∃ M : ℝ, 0 < M ∧ ∀ ζ : W, M < ‖ζ‖ → 1 < ‖Q ζ‖,
      ∀ (E : V →L[ℝ] V) (E' : W →L[ℝ] W),
        IsHomogeneousPair Q E E' → IsContracting E → IsContracting E',
      ∃ (E : V →L[ℝ] V) (E' : W →L[ℝ] W),
        IsHomogeneousPair Q E E' ∧ IsContracting E ∧ IsContracting E',
      Tendsto (fun ζ => ‖Q ζ‖) (cobounded W) atTop
    ] := by
  tfae_have 1 → 2 := fun hK => by
    rw [mvUnitalLevelSet_def]
    simpa [Metric.sphere, dist_zero_right] using
      hK (Metric.sphere (0 : V) 1) (isCompact_sphere 0 1)
  tfae_have 2 → 3 := fun hComp => by
    obtain ⟨E, E', hHom, hEc⟩ := hPair
    refine exists_norm_gt_imp_one_lt_of_isCompact_level hCont.norm
      (by simpa [mvUnitalLevelSet_def] using hComp) (E' := E') fun v hv => ?_
    refine (hEc.tendsto_norm_apply_atTop (isNondegenerate_iff.mp hNd v hv)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [(isHomogeneousPair_iff.mp hHom) t ht v]
  tfae_have 3 → 4 := fun hM E E' hHom hEc =>
    isContracting_of_exists_norm_gt_imp_one_lt hCont.norm
      (fun ζ h => by_contra fun hne => isNondegenerate_iff.mp hNd ζ hne (norm_eq_zero.mp h))
      hM fun v t ht_pos ht_lim => by
        have heq : (fun k => ‖Q (oneParamGroup E' (t k) v)‖) =
            fun k => ‖oneParamGroup E (t k) (Q v)‖ :=
          funext fun k => congr_arg norm ((isHomogeneousPair_iff.mp hHom) (t k) (ht_pos k) v).symm
        rw [heq]; exact tendsto_zero_iff_norm_tendsto_zero.mp ((hEc.tendsto_apply (Q v)).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
            (Eventually.of_forall ht_pos)))
  tfae_have 4 → 5 := fun h =>
    let ⟨E, E', hHom, hEc⟩ := hPair; ⟨E, E', hHom, hEc, h E E' hHom hEc⟩
  tfae_have 5 → 6 := by
    rintro ⟨E, E', hHom, hEc, hE'c⟩
    by_cases hsub : Subsingleton W
    · rw [hasBasis_cobounded_norm.tendsto_iff atTop_basis]
      exact fun M _ => ⟨1, trivial, fun ζ hζ => by simp [Subsingleton.elim ζ 0] at hζ; linarith⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨η₀, hη₀_mem, hmin⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one) hCont.norm.continuousOn
      have hη₀_ne : η₀ ≠ 0 := norm_pos_iff.mp (by
        have : ‖η₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hη₀_mem
        linarith)
      have hc_pos : 0 < ‖Q η₀‖ := norm_pos_iff.mpr (isNondegenerate_iff.mp hNd η₀ hη₀_ne)
      rw [hasBasis_cobounded_norm.tendsto_iff atTop_basis]; intro M _
      let B : ℝ := max M 0 + 1; have hB_pos : 0 < B := by positivity
      obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (isContracting_iff.mp hEc)
        (‖Q η₀‖ / B) (by positivity)
      obtain ⟨R, _, hR⟩ := polar_decomp_sphere hE'c (inv_pos.mpr hδpos)
      refine ⟨R + 1, trivial, fun ζ hζ => ?_⟩
      obtain ⟨t, η, ht, hη, rfl⟩ := hR ζ (by linarith [show R + 1 ≤ ‖ζ‖ from hζ])
      have ht_pos : 0 < t := lt_trans (inv_pos.mpr hδpos) ht
      have ht_inv_lt : t⁻¹ < δ := (inv_lt_comm₀ hδpos ht_pos).mp ht
      have hnorm_inv : ‖oneParamGroup E t⁻¹‖ < ‖Q η₀‖ / B := by
        simpa [Real.dist_eq, abs_of_pos (inv_pos.mpr ht_pos)] using hδ (inv_pos.mpr ht_pos)
          (by rwa [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr ht_pos)])
      have hQη_eq : Q η = oneParamGroup E t⁻¹ (Q (oneParamGroup E' t η)) := by
        rw [← (isHomogeneousPair_iff.mp hHom) t ht_pos η, oneParamGroup_inv]
        exact (oneParamGroup_apply_neg_cancel E ht_pos (Q η)).symm
      have hc_le : ‖Q η₀‖ ≤ (‖Q η₀‖ / B) * ‖Q (oneParamGroup E' t η)‖ := calc
        ‖Q η₀‖ ≤ ‖Q η‖ := hmin (by simpa [Metric.mem_sphere, dist_zero_right] using hη)
        _ = ‖oneParamGroup E t⁻¹ (Q (oneParamGroup E' t η))‖ := congr_arg norm hQη_eq
        _ ≤ ‖oneParamGroup E t⁻¹‖ * ‖Q (oneParamGroup E' t η)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Q η₀‖ / B) * ‖Q (oneParamGroup E' t η)‖ :=
            mul_le_mul_of_nonneg_right hnorm_inv.le (norm_nonneg _)
      have hB_le : B ≤ ‖Q (oneParamGroup E' t η)‖ := by
        have hmul := mul_le_mul_of_nonneg_right hc_le hB_pos.le
        rw [mul_right_comm (‖Q η₀‖ / B), div_mul_cancel₀ _ hB_pos.ne'] at hmul
        exact le_of_mul_le_mul_left hmul hc_pos
      rw [Set.mem_Ici]; linarith [le_max_left M 0]
  tfae_have 6 → 1 := fun hlim K hK => by
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨R, _, hR⟩ := isBounded_of_tendsto_cobounded hlim (max B 0)
    refine (isCompact_closedBall (0 : W) R).of_isClosed_subset (hK.isClosed.preimage hCont)
      fun ζ hζ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
    have hle : ‖Q ζ‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hζ
    linarith [hR ζ hgt, le_max_left B 0]
  tfae_finish

/-- For a nondegenerate multivariate homogeneous map `Q`, preimages of compact sets are
compact. -/
theorem IsNondegenerateMultivariateHomogeneous.isCompact_preimage {Q : W → V}
    (hQ : IsNondegenerateMultivariateHomogeneous Q) {K : Set V} (hK : IsCompact K) :
    IsCompact (Q ⁻¹' K) := by
  obtain ⟨hC, hNd, E, E', hHom, hEc, hE'c⟩ := isNondegenerateMultivariateHomogeneous_iff.mp hQ
  have h := (nmhChar hC hNd ⟨E, E', hHom, hEc⟩).out 1 5
  exact h.mpr ⟨E, E', hHom, hEc, hE'c⟩ K hK

/-- For a nondegenerate multivariate homogeneous map `Q`, `S_Q` is compact. -/
theorem IsNondegenerateMultivariateHomogeneous.isCompact_mvUnitalLevelSet {Q : W → V}
    (hQ : IsNondegenerateMultivariateHomogeneous Q) : IsCompact (mvUnitalLevelSet Q) := by
  obtain ⟨hC, hNd, E, E', hHom, hEc, hE'c⟩ := isNondegenerateMultivariateHomogeneous_iff.mp hQ
  have h := (nmhChar hC hNd ⟨E, E', hHom, hEc⟩).out 2 5
  exact h.mpr ⟨E, E', hHom, hEc, hE'c⟩

/-- For a nondegenerate multivariate homogeneous map `Q`, `∃ M > 0, ∀ ζ, M < ‖ζ‖ → 1 < ‖Q ζ‖`. -/
theorem IsNondegenerateMultivariateHomogeneous.exists_norm_gt_imp_one_lt {Q : W → V}
    (hQ : IsNondegenerateMultivariateHomogeneous Q) :
    ∃ M : ℝ, 0 < M ∧ ∀ ζ : W, M < ‖ζ‖ → 1 < ‖Q ζ‖ := by
  obtain ⟨hC, hNd, E, E', hHom, hEc, hE'c⟩ := isNondegenerateMultivariateHomogeneous_iff.mp hQ
  have h := (nmhChar hC hNd ⟨E, E', hHom, hEc⟩).out 3 5
  exact h.mpr ⟨E, E', hHom, hEc, hE'c⟩

/-- Proposition 2.9(4): if `Q` is nondegenerate multivariate homogeneous and homogeneous with
respect to `(E, E')` with `{t^E}` contracting, then `{t^{E'}}` is also contracting. -/
theorem IsNondegenerateMultivariateHomogeneous.isContracting_right {Q : W → V}
    (hQ : IsNondegenerateMultivariateHomogeneous Q) {E : V →L[ℝ] V} {E' : W →L[ℝ] W}
    (hHom : IsHomogeneousPair Q E E') (hEc : IsContracting E) : IsContracting E' := by
  obtain ⟨hC, hNd, E₀, E₀', hHom₀, hEc₀, hE'c₀⟩ :=
    isNondegenerateMultivariateHomogeneous_iff.mp hQ
  have h := (nmhChar hC hNd ⟨E₀, E₀', hHom₀, hEc₀⟩).out 4 5
  exact h.mpr ⟨E₀, E₀', hHom₀, hEc₀, hE'c₀⟩ E E' hHom hEc

/-- For a nondegenerate multivariate homogeneous map `Q`, `‖Q ζ‖ → ∞` as `‖ζ‖ → ∞`. -/
theorem IsNondegenerateMultivariateHomogeneous.tendsto_norm_atTop {Q : W → V}
    (hQ : IsNondegenerateMultivariateHomogeneous Q) :
    Tendsto (fun ζ => ‖Q ζ‖) (cobounded W) atTop := by
  obtain ⟨hC, hNd, E, E', hHom, hEc, hE'c⟩ := isNondegenerateMultivariateHomogeneous_iff.mp hQ
  have h := (nmhChar hC hNd ⟨E, E', hHom, hEc⟩).out 6 5
  exact h.mpr ⟨E, E', hHom, hEc, hE'c⟩

/-- Proposition 2.14 (`comp_nmh`): `P ∘ Q` is positive homogeneous with `E' ∈ Exp(P ∘ Q)` and
`homOrder (P ∘ Q) = tr E'`. -/
theorem comp_nmh {P : V → ℝ} {Q : W → V} {E : V →L[ℝ] V} {E' : W →L[ℝ] W}
    (hP : IsPositiveHomogeneous P) (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE : E ∈ ExpSet P) (hPair : IsHomogeneousPair Q E E') :
    IsPositiveHomogeneous (P ∘ Q) ∧ E' ∈ ExpSet (P ∘ Q) ∧
      homOrder (P ∘ Q) = LinearMap.trace ℝ W E'.toLinearMap := by
  obtain ⟨hPCont, hPd, _⟩ := isPositiveHomogeneous_iff.mp hP
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hQNd := isNondegenerate_iff.mp (isNondegenerateMultivariateHomogeneous_iff.mp hQ).2.1
  have hEc := hP.isContracting_of_mem_expSet hE
  have hE' : E' ∈ ExpSet (P ∘ Q) := mem_expSet_iff.mpr fun t ht ζ => by
    simp only [Function.comp_apply]
    rw [← (isHomogeneousPair_iff.mp hPair) t ht ζ, (mem_expSet_iff.mp hE) t ht (Q ζ)]
  have hQ0 : Q 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(isHomogeneousPair_iff.mp hPair) t ht 0, map_zero])) (hEc.tendsto_apply (Q 0))
  have hPQPd : IsPositiveDefinite (P ∘ Q) := isPositiveDefinite_iff.mpr
    ⟨fun ζ => (isPositiveDefinite_iff.mp hPd).1 (Q ζ), fun ζ =>
      ⟨fun h0 => by_contra fun hne =>
          hQNd ζ hne ((isPositiveDefinite_iff.mp hPd).2 (Q ζ) |>.mp h0),
        fun h0 => by
          rw [h0, Function.comp_apply, hQ0, (isPositiveDefinite_iff.mp hPd).2 0 |>.mpr rfl]⟩⟩
  have hPQ : IsPositiveHomogeneous (P ∘ Q) := isPositiveHomogeneous_iff.mpr
    ⟨hPCont.comp hQCont, hPQPd, E', hE', hQ.isContracting_right hPair hEc⟩
  exact ⟨hPQ, hE', homOrder_eq_trace hPQ hE'⟩

/-- Proposition 2.14 (`P ∘ (-Q)` part): `P ∘ (-Q)` is positive homogeneous with order `tr E'`. -/
theorem comp_neg_nmh {P : V → ℝ} {Q : W → V} {E : V →L[ℝ] V} {E' : W →L[ℝ] W}
    (hP : IsPositiveHomogeneous P) (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE : E ∈ ExpSet P) (hPair : IsHomogeneousPair Q E E') :
    IsPositiveHomogeneous (P ∘ fun ζ => -Q ζ) ∧ E' ∈ ExpSet (P ∘ fun ζ => -Q ζ) ∧
      homOrder (P ∘ fun ζ => -Q ζ) = LinearMap.trace ℝ W E'.toLinearMap :=
  comp_nmh hP (isNondegenerateMultivariateHomogeneous_neg_iff.mpr hQ) hE
    (isHomogeneousPair_neg_iff.mpr hPair)

/-- Equal homogeneous orders for `P ∘ (-Q)` and `P ∘ Q` under Proposition 2.14. -/
theorem homOrder_comp_neg_nmh {P : V → ℝ} {Q : W → V}
    (hP : IsPositiveHomogeneous P) (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E : V →L[ℝ] V} {E' : W →L[ℝ] W} (hE : E ∈ ExpSet P) (hPair : IsHomogeneousPair Q E E') :
    homOrder (P ∘ fun ζ => -Q ζ) = homOrder (P ∘ Q) := by
  rw [(comp_neg_nmh hP hQ hE hPair).2.2, (comp_nmh hP hQ hE hPair).2.2]

end MultivariateChar

section ScalingAndOpsBasic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scaling by a nonzero scalar preserves `ExpSet P`. -/
theorem expSet_const_mul (P : V → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ExpSet (fun ξ => c * P ξ) = ExpSet P := by
  ext E; simp only [mem_expSet_iff]
  exact ⟨fun h t ht ξ => mul_left_cancel₀ hc
      (by have h1 := h t ht ξ; linarith : c * (t * P ξ) = c * P (oneParamGroup E t ξ)),
    fun h t ht ξ => by calc t * (c * P ξ) = c * (t * P ξ) := by ring
      _ = c * P (oneParamGroup E t ξ) := by rw [h t ht ξ]⟩

/-- Positive-scalar scaling of a positive homogeneous function is positive homogeneous. -/
theorem IsPositiveHomogeneous.const_mul {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {c : ℝ} (hc : 0 < c) : IsPositiveHomogeneous (fun ξ => c * P ξ) := by
  obtain ⟨hCont, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  refine isPositiveHomogeneous_iff.mpr ⟨continuous_const.mul hCont,
    isPositiveDefinite_iff.mpr ⟨fun ξ => mul_nonneg hc.le ((isPositiveDefinite_iff.mp hPd).1 ξ),
      fun ξ => by rw [mul_eq_zero, or_iff_right hc.ne', (isPositiveDefinite_iff.mp hPd).2 ξ]⟩,
    E, (Set.ext_iff.mp (expSet_const_mul P hc.ne') E).mpr hE, hEc⟩

/-- Positive-scalar scaling preserves positive homogeneity (`↔`). -/
theorem isPositiveHomogeneous_const_mul_iff {P : V → ℝ} {c : ℝ} (hc : 0 < c) :
    IsPositiveHomogeneous (fun ξ => c * P ξ) ↔ IsPositiveHomogeneous P := by
  refine ⟨fun h => ?_, fun h => h.const_mul hc⟩
  have heq : P = fun ξ => c⁻¹ * (c * P ξ) := by ext ξ; field_simp
  rw [heq]; exact h.const_mul (inv_pos.mpr hc)

/-- Argument negation preserves `ExpSet P`. -/
@[simp]
theorem expSet_comp_neg (P : V → ℝ) : ExpSet (fun ξ => P (-ξ)) = ExpSet P := by
  ext E; simp only [mem_expSet_iff]
  exact ⟨fun h t ht ξ => by simpa [map_neg] using h t ht (-ξ),
    fun h t ht ξ => by simpa [map_neg] using h t ht (-ξ)⟩

/-- Argument negation preserves positive homogeneity. -/
theorem IsPositiveHomogeneous.comp_neg {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    IsPositiveHomogeneous (fun ξ => P (-ξ)) := by
  obtain ⟨hCont, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  refine isPositiveHomogeneous_iff.mpr ⟨hCont.comp continuous_neg,
    isPositiveDefinite_iff.mpr ⟨fun ξ => (isPositiveDefinite_iff.mp hPd).1 (-ξ),
      fun ξ => by rw [(isPositiveDefinite_iff.mp hPd).2 (-ξ), neg_eq_zero]⟩,
    E, (Set.ext_iff.mp (expSet_comp_neg P) E).mpr hE, hEc⟩

/-- Argument negation preserves positive homogeneity (`↔`). -/
theorem isPositiveHomogeneous_comp_neg_iff {P : V → ℝ} :
    IsPositiveHomogeneous (fun ξ => P (-ξ)) ↔ IsPositiveHomogeneous P :=
  ⟨fun h => by simpa using h.comp_neg, fun h => h.comp_neg⟩

end ScalingAndOpsBasic

section ScalingAndOpsComplete

variable {V W : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Product exponent `E₁.prodMap E₂` belongs to `Exp(P₁ ⊕ P₂)`. -/
theorem prodMap_mem_expSet {P₁ : V → ℝ} {P₂ : W → ℝ} {E₁ : V →L[ℝ] V} {E₂ : W →L[ℝ] W}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂) :
    E₁.prodMap E₂ ∈ ExpSet (fun p : V × W => P₁ p.1 + P₂ p.2) := by
  rw [mem_expSet_iff]; intro t ht p
  rw [oneParamGroup_prodMap, ← (mem_expSet_iff.mp hE₁) t ht p.1,
    ← (mem_expSet_iff.mp hE₂) t ht p.2, mul_add]

/-- Direct-sum of two positive homogeneous functions on `V × W` is positive homogeneous. -/
theorem IsPositiveHomogeneous.prod_add {P₁ : V → ℝ} {P₂ : W → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂) :
    IsPositiveHomogeneous (fun p : V × W => P₁ p.1 + P₂ p.2) := by
  obtain ⟨hCont₁, hPd₁, E₁, hE₁, hEc₁⟩ := isPositiveHomogeneous_iff.mp hP₁
  obtain ⟨hCont₂, hPd₂, E₂, hE₂, hEc₂⟩ := isPositiveHomogeneous_iff.mp hP₂
  refine isPositiveHomogeneous_iff.mpr
    ⟨(hCont₁.comp continuous_fst).add (hCont₂.comp continuous_snd),
      isPositiveDefinite_iff.mpr ⟨fun p => add_nonneg ((isPositiveDefinite_iff.mp hPd₁).1 p.1)
        ((isPositiveDefinite_iff.mp hPd₂).1 p.2), fun p => ?_⟩,
      E₁.prodMap E₂, prodMap_mem_expSet hE₁ hE₂, isContracting_prodMap hEc₁ hEc₂⟩
  rw [add_eq_zero_iff_of_nonneg ((isPositiveDefinite_iff.mp hPd₁).1 p.1)
    ((isPositiveDefinite_iff.mp hPd₂).1 p.2), (isPositiveDefinite_iff.mp hPd₁).2 p.1,
    (isPositiveDefinite_iff.mp hPd₂).2 p.2, Prod.ext_iff]; rfl

omit [CompleteSpace W] in
/-- Precomposing a positive homogeneous function with a continuous linear equivalence preserves
positive homogeneity. -/
theorem IsPositiveHomogeneous.comp_continuousLinearEquiv {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) (L : W ≃L[ℝ] V) : IsPositiveHomogeneous (P ∘ L) := by
  obtain ⟨hCont, hPd, E, hE, hEc⟩ := isPositiveHomogeneous_iff.mp hP
  let E' : W →L[ℝ] W := L.symm.toContinuousLinearMap ∘L E ∘L L.toContinuousLinearMap
  have hE' : E' ∈ ExpSet (P ∘ L) := mem_expSet_iff.mpr fun t ht w => by
    simp only [Function.comp_apply, E', oneParamGroup_conj, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact (mem_expSet_iff.mp hE) t ht (L w)
  have hE'c : IsContracting E' := by
    rw [isContracting_iff]
    have hbound : ∀ t : ℝ, ‖oneParamGroup E' t‖ ≤
        ‖(L.symm : V →L[ℝ] W)‖ * ‖(L : W →L[ℝ] V)‖ * ‖oneParamGroup E t‖ := by
      intro t; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      simp only [E', oneParamGroup_conj, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
      calc ‖L.symm (oneParamGroup E t (L w))‖
          ≤ ‖(L.symm : V →L[ℝ] W)‖ * ‖oneParamGroup E t (L w)‖ :=
            L.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖(L.symm : V →L[ℝ] W)‖ * (‖oneParamGroup E t‖ * ‖L w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖(L.symm : V →L[ℝ] W)‖ * (‖oneParamGroup E t‖ * (‖(L : W →L[ℝ] V)‖ * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (L.toContinuousLinearMap.le_opNorm w) (norm_nonneg _)) (norm_nonneg _)
        _ = (‖(L.symm : V →L[ℝ] W)‖ * ‖(L : W →L[ℝ] V)‖ * ‖oneParamGroup E t‖) * ‖w‖ := by ring
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    simpa using tendsto_const_nhds.mul (isContracting_iff.mp hEc)
  refine isPositiveHomogeneous_iff.mpr ⟨hCont.comp L.continuous, isPositiveDefinite_iff.mpr
    ⟨fun w => (isPositiveDefinite_iff.mp hPd).1 (L w), fun w => ?_⟩, E', hE', hE'c⟩
  simp only [Function.comp_apply]
  rw [(isPositiveDefinite_iff.mp hPd).2 (L w), map_eq_zero_iff L L.injective]

end ScalingAndOpsComplete

section ScalingAndOpsFinDim

variable {V W : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

@[simp]
theorem homOrder_const_mul (P : V → ℝ) {c : ℝ} (hc : 0 < c) :
    homOrder (fun ξ => c * P ξ) = homOrder P := by
  by_cases hP : IsPositiveHomogeneous P
  · obtain ⟨_, _, E, hE, _⟩ := isPositiveHomogeneous_iff.mp hP
    rw [homOrder_eq_trace (hP.const_mul hc)
        ((Set.ext_iff.mp (expSet_const_mul P hc.ne') E).mpr hE), homOrder_eq_trace hP hE]
  · rw [homOrder_eq_zero_of_not ((isPositiveHomogeneous_const_mul_iff hc).not.mpr hP),
      homOrder_eq_zero_of_not hP]

@[simp]
theorem homOrder_neg (P : V → ℝ) : homOrder (fun ξ => P (-ξ)) = homOrder P := by
  by_cases hP : IsPositiveHomogeneous P
  · obtain ⟨_, _, E, hE, _⟩ := isPositiveHomogeneous_iff.mp hP
    rw [homOrder_eq_trace hP.comp_neg ((Set.ext_iff.mp (expSet_comp_neg P) E).mpr hE),
      homOrder_eq_trace hP hE]
  · rw [homOrder_eq_zero_of_not (isPositiveHomogeneous_comp_neg_iff.not.mpr hP),
      homOrder_eq_zero_of_not hP]

/-- Homogeneous order of a direct sum `P₁ ⊕ P₂` equals `homOrder P₁ + homOrder P₂`. -/
theorem homOrder_prod_add {P₁ : V → ℝ} {P₂ : W → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂) :
    homOrder (fun p : V × W => P₁ p.1 + P₂ p.2) = homOrder P₁ + homOrder P₂ := by
  obtain ⟨_, _, E₁, hE₁, _⟩ := isPositiveHomogeneous_iff.mp hP₁
  obtain ⟨_, _, E₂, hE₂, _⟩ := isPositiveHomogeneous_iff.mp hP₂
  rw [homOrder_eq_trace (hP₁.prod_add hP₂) (prodMap_mem_expSet hE₁ hE₂),
    homOrder_eq_trace hP₁ hE₁, homOrder_eq_trace hP₂ hE₂]
  exact LinearMap.trace_prodMap' E₁.toLinearMap E₂.toLinearMap

/-- Homogeneous order is invariant under continuous linear equivalences. -/
theorem homOrder_comp_continuousLinearEquiv {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) (L : W ≃L[ℝ] V) : homOrder (P ∘ L) = homOrder P := by
  obtain ⟨_, _, E, hE, _⟩ := isPositiveHomogeneous_iff.mp hP
  let E' : W →L[ℝ] W := L.symm.toContinuousLinearMap ∘L E ∘L L.toContinuousLinearMap
  have hE' : E' ∈ ExpSet (P ∘ L) := mem_expSet_iff.mpr fun t ht w => by
    simp only [Function.comp_apply, E', oneParamGroup_conj, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact (mem_expSet_iff.mp hE) t ht (L w)
  rw [homOrder_eq_trace (hP.comp_continuousLinearEquiv L) hE', homOrder_eq_trace hP hE]
  have hL : L.toContinuousLinearMap.toLinearMap ∘ₗ L.symm.toContinuousLinearMap.toLinearMap =
      LinearMap.id := by ext v; simp
  have hE'_lin : E'.toLinearMap =
      (L.symm.toContinuousLinearMap.toLinearMap ∘ₗ E.toLinearMap) ∘ₗ
        L.toContinuousLinearMap.toLinearMap := rfl
  rw [hE'_lin, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hL, LinearMap.id_comp]

/-- Pointwise sum of positive homogeneous functions sharing an exponent `E` is positive
homogeneous. -/
theorem IsPositiveHomogeneous.add_of_mem_expSet {P₁ P₂ : V → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂) {E : V →L[ℝ] V}
    (hE₁ : E ∈ ExpSet P₁) (hE₂ : E ∈ ExpSet P₂) :
    IsPositiveHomogeneous (fun ξ => P₁ ξ + P₂ ξ) := by
  obtain ⟨hCont₁, hPd₁, _⟩ := isPositiveHomogeneous_iff.mp hP₁
  obtain ⟨hCont₂, hPd₂, _⟩ := isPositiveHomogeneous_iff.mp hP₂
  refine isPositiveHomogeneous_iff.mpr ⟨hCont₁.add hCont₂, isPositiveDefinite_iff.mpr
    ⟨fun ξ => add_nonneg ((isPositiveDefinite_iff.mp hPd₁).1 ξ)
      ((isPositiveDefinite_iff.mp hPd₂).1 ξ), fun ξ => ?_⟩,
    E, mem_expSet_iff.mpr fun t ht ξ => by
      rw [mul_add, (mem_expSet_iff.mp hE₁) t ht ξ, (mem_expSet_iff.mp hE₂) t ht ξ],
    hP₁.isContracting_of_mem_expSet hE₁⟩
  rw [add_eq_zero_iff_of_nonneg ((isPositiveDefinite_iff.mp hPd₁).1 ξ)
    ((isPositiveDefinite_iff.mp hPd₂).1 ξ), (isPositiveDefinite_iff.mp hPd₁).2 ξ,
    (isPositiveDefinite_iff.mp hPd₂).2 ξ, and_self]

end ScalingAndOpsFinDim

end

end Papers.arxiv_2206_05865
