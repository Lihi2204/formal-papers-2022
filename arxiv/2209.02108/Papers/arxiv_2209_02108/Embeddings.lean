module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02108.WeightedSobolev
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Appendix Embeddings of `H^1_\alpha` into `H^1(a, 1)` and `C^{0,1/2}([a, 1])`

This module formalizes the Appendix of Araújo, Demarque, and Viana (`arXiv:2209.02108`):

- `toW1p` and `lemma_im_ha_h1`: the continuous embedding `H^1_\alpha ↪ H^1(a, 1)` with explicit
  bound `‖u‖_{H^1(a,1)} ≤ √(max{1, 1/a^\alpha}) ‖u‖_{H^1_\alpha}` for `α ∈ (0, 2)` and `a ∈ (0, 1)`.
- `rep_sub_abs_le`, `rep_abs_le_of_mem_Icc`, `toHolderSpace`, `holderSeminorm_toHolderSpace_le`,
  `lemma_ineq_holder_repaired`, and `lemma_ineq_holder_max_norm`: the pointwise Hölder and
  supremum estimates and sharp continuous embedding `H^1_\alpha ↪ C^{0,1/2}([a, 1])`.
- `lemma_ineq_holder_literal_false_sdc` and `lemma_ineq_holder_literal_false_wdc`: counterexamples
  in both the strongly degenerate (`α = 1`, `a = 1/4`) and weakly degenerate (`α = 1/2`, `a = 1/4`)
  regimes showing that the literal constant `max{(1-a)^{-1/2}, (1-a)^{1/2}/a^{\alpha/2}}` is too
  small for the Hölder seminorm (and hence for the full `C^{0,1/2}([a, 1])` norm), whereas the
  supremum bound `rep_abs_le_paper_const` holds with that constant.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Auxiliary `L^2` and power-weight helpers -/

private lemma l2Unit_norm_sq_eq (g : L2Unit) :
    ‖g‖ ^ 2 = ∫ s in unitIoo, (g s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change ⟪g s, g s⟫_ℝ = (g s) ^ 2
  rw [RCLike.inner_apply, conj_trivial, sq]

private lemma sq_integral_mul_le_of_memLp {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ s, f s * g s ∂μ) ^ 2 ≤ (∫ s, (f s) ^ 2 ∂μ) * ∫ s, (g s) ^ 2 ∂μ := by
  have hcs : |⟪hf.toLp f, hg.toLp g⟫_ℝ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ :=
    abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ s, f s * g s ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with s hfs hgs
    change ⟪(hf.toLp f) s, (hg.toLp g) s⟫_ℝ = f s * g s
    rw [RCLike.inner_apply, conj_trivial, hfs, hgs, mul_comm]
  have hf_sq : ‖hf.toLp f‖ ^ 2 = ∫ s, (f s) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with s hfs
    change ⟪(hf.toLp f) s, (hf.toLp f) s⟫_ℝ = (f s) ^ 2
    rw [RCLike.inner_apply, conj_trivial, hfs, sq]
  have hg_sq : ‖hg.toLp g‖ ^ 2 = ∫ s, (g s) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with s hgs
    change ⟪(hg.toLp g) s, (hg.toLp g) s⟫_ℝ = (g s) ^ 2
    rw [RCLike.inner_apply, conj_trivial, hgs, sq]
  rw [hinner] at hcs
  calc (∫ s, f s * g s ∂μ) ^ 2 = |∫ s, f s * g s ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 := by gcongr
    _ = ‖hf.toLp f‖ ^ 2 * ‖hg.toLp g‖ ^ 2 := mul_pow _ _ 2
    _ = (∫ s, (f s) ^ 2 ∂μ) * ∫ s, (g s) ^ 2 ∂μ := by rw [hf_sq, hg_sq]

private lemma rpow_neg_half_le_of_le {α a x : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (hax : a ≤ x) :
    x ^ (-(α / 2)) ≤ 1 / a ^ (α / 2) := by
  rw [one_div, ← Real.rpow_neg ha0.le]
  exact Real.rpow_le_rpow_of_nonpos ha0 hax (by linarith)

private lemma rpow_neg_le_of_le {α a x : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (hax : a ≤ x) :
    x ^ (-α) ≤ 1 / a ^ α := by
  rw [one_div, ← Real.rpow_neg ha0.le]
  exact Real.rpow_le_rpow_of_nonpos ha0 hax (by linarith)

private lemma rpow_neg_half_sq {α s : ℝ} (hs0 : 0 ≤ s) :
    (s ^ (-(α / 2))) ^ 2 = s ^ (-α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
  congr 1; ring

private lemma one_div_rpow_half_sq {α a : ℝ} (ha0 : 0 ≤ a) :
    (1 / a ^ (α / 2)) ^ 2 = 1 / a ^ α := by
  rw [div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
  congr 2; ring

/-! ### Part 1: Embedding `H^1_\alpha ↪ H^1(a, 1)` (Appendix Lemma A.1) -/

/-- The open subinterval `(a, 1)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev subOpens (a : ℝ) : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a 1, isOpen_Ioo⟩

private lemma rep_memLp_Ioo {α a : ℝ} (ha0 : 0 < a) (u : WeightedH1 α) :
    MemLp u.rep 2 (volume.restrict (Set.Ioo a 1)) := by
  have hval : MemLp (u.val : ℝ → ℝ) 2 (volume.restrict (Set.Ioo a 1)) :=
    (Lp.memLp u.val).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0.le) le_rfl)
  exact hval.ae_eq (ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioo_left ha0.le) u.rep_ae_eq_val.symm)

private lemma unweightDeriv_memLp_Ioo {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (u : WeightedH1 α) :
    MemLp (fun x : ℝ => x ^ (-(α / 2)) * u.wDeriv x) 2 (volume.restrict (Set.Ioo a 1)) := by
  have hw : MemLp (u.wDeriv : ℝ → ℝ) 2 (volume.restrict (Set.Ioo a 1)) :=
    (Lp.memLp u.wDeriv).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0.le) le_rfl)
  have hmeas_w : AEStronglyMeasurable (fun x : ℝ => x ^ (-(α / 2)))
      (volume.restrict (Set.Ioo a 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    exact (Real.continuousAt_rpow_const x (-(α / 2))
      (Or.inl (lt_trans ha0 hx.1).ne')).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ (-(α / 2)) * u.wDeriv x)
      (volume.restrict (Set.Ioo a 1)) := hmeas_w.mul hw.aestronglyMeasurable
  refine (hw.norm.const_mul (1 / a ^ (α / 2))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := lt_trans ha0 hx.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (rpow_neg_half_le_of_le hα0 ha0 hx.1.le) (abs_nonneg _)

private lemma hasWeakFDerivOn_toW1p {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    TauCeti.HasWeakFDerivOn volume (subOpens a)
      ((rep_memLp_Ioo ha0 u).toLp u.rep)
      (fun x => innerSL ℝ
        (((unweightDeriv_memLp_Ioo hα0 ha0 u).toLp
          (fun t : ℝ => t ^ (-(α / 2)) * u.wDeriv t)) x)) := by
  let gfun : ℝ → ℝ := fun t => t ^ (-(α / 2)) * u.wDeriv t
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : IntegrableOn gfun (Set.Ioo a 1) volume :=
    (unweightDeriv_memLp_Ioo hα0 ha0 u).integrable one_le_two
  let t₀ : ℝ := (a + 1) / 2
  have ht₀ : t₀ ∈ Set.Ioo a 1 :=
    ⟨show a < (a + 1) / 2 by linarith, show (a + 1) / 2 < 1 by linarith⟩
  have hint_line : TauCeti.HasWeakLineDerivOn volume (subOpens a)
      (fun t => ∫ s in t₀..t, gfun s) gfun 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral hg_int.locallyIntegrableOn ht₀
  have hconst_line : TauCeti.HasWeakLineDerivOn volume (subOpens a)
      (fun _ => u.rep t₀) (fun _ => 0) 1 :=
    TauCeti.hasWeakLineDerivOn_const (u.rep t₀)
  have hsum_line : TauCeti.HasWeakLineDerivOn volume (subOpens a)
      (fun t => u.rep t₀ + ∫ s in t₀..t, gfun s) gfun 1 := by
    have h := hconst_line.add hint_line
    have h0 : (fun _ : ℝ => (0 : ℝ)) + gfun = gfun := by funext x; simp
    rwa [h0] at h
  have hrep_ae : (fun t => u.rep t₀ + ∫ s in t₀..t, gfun s) =ᵐ[volume.restrict (Set.Ioo a 1)]
      u.rep := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht₀0 : 0 < t₀ := lt_trans ha0 ht₀.1
    have ht0 : 0 < t := lt_trans ha0 ht.1
    have hsub := u.rep_sub_eq_integral ht₀0 ht₀.2.le ht0 ht.2.le
    linarith
  have hval_ae : u.rep =ᵐ[volume.restrict (Set.Ioo a 1)]
      ((rep_memLp_Ioo ha0 u).toLp u.rep : ℝ → ℝ) :=
    (MemLp.coeFn_toLp (rep_memLp_Ioo ha0 u)).symm
  have hg_ae : gfun =ᵐ[volume.restrict (Set.Ioo a 1)]
      ((unweightDeriv_memLp_Ioo hα0 ha0 u).toLp gfun : ℝ → ℝ) :=
    (MemLp.coeFn_toLp (unweightDeriv_memLp_Ioo hα0 ha0 u)).symm
  have hline' : TauCeti.HasWeakLineDerivOn volume (subOpens a)
      ((rep_memLp_Ioo ha0 u).toLp u.rep : ℝ → ℝ)
      ((unweightDeriv_memLp_Ioo hα0 ha0 u).toLp gfun : ℝ → ℝ) 1 :=
    (hsum_line.congr_ae (hrep_ae.trans hval_ae)).congr_ae_deriv hg_ae
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hv := hline'.smul_direction v
  have hv_dir : v • (1 : ℝ) = v := mul_one v
  have hv_fun : (v • ((unweightDeriv_memLp_Ioo hα0 ha0 u).toLp gfun : ℝ → ℝ)) =
      fun x => innerSL ℝ (((unweightDeriv_memLp_Ioo hα0 ha0 u).toLp gfun) x) v := by
    funext x
    simp [innerSL_apply_apply]
  rwa [hv_dir, hv_fun] at hv

private def toW1pFun {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) : TauCeti.W1p volume (subOpens a) 2 :=
  TauCeti.W1p.mk
    ((rep_memLp_Ioo ha0 u).toLp u.rep)
    ((unweightDeriv_memLp_Ioo hα0 ha0 u).toLp (fun x : ℝ => x ^ (-(α / 2)) * u.wDeriv x))
    (hasWeakFDerivOn_toW1p hα0 ha0 ha1 u)

private lemma toW1pFun_value_ae {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    (TauCeti.W1p.value (toW1pFun hα0 ha0 ha1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      u.rep := by
  unfold toW1pFun
  rw [TauCeti.W1p.value_mk]
  exact MemLp.coeFn_toLp (rep_memLp_Ioo ha0 u)

private lemma toW1pFun_gradient_ae {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    (TauCeti.W1p.gradient (toW1pFun hα0 ha0 ha1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      fun x => x ^ (-(α / 2)) * u.wDeriv x := by
  unfold toW1pFun
  rw [TauCeti.W1p.gradient_mk]
  exact MemLp.coeFn_toLp (unweightDeriv_memLp_Ioo hα0 ha0 u)

private lemma toW1pFun_value_ae_val {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    (TauCeti.W1p.value (toW1pFun hα0 ha0 ha1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      (u.val : ℝ → ℝ) :=
  (toW1pFun_value_ae hα0 ha0 ha1 u).trans
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha0.le) u.rep_ae_eq_val)

private lemma toW1pFun_add {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u v : WeightedH1 α) :
    toW1pFun hα0 ha0 ha1 (u + v) = toW1pFun hα0 ha0 ha1 u + toW1pFun hα0 ha0 ha1 v := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have h1 := toW1pFun_value_ae_val hα0 ha0 ha1 (u + v)
  have h2 := toW1pFun_value_ae_val hα0 ha0 ha1 u
  have h3 := toW1pFun_value_ae_val hα0 ha0 ha1 v
  have h4 := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha0.le)
    (Lp.coeFn_add u.val v.val)
  have h5 := TauCeti.W1p.value_add_ae (toW1pFun hα0 ha0 ha1 u) (toW1pFun hα0 ha0 ha1 v)
  filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, WeightedH1.val_add, hx4, Pi.add_apply, hx5, Pi.add_apply, hx2, hx3]

private lemma toW1pFun_smul {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (c : ℝ) (u : WeightedH1 α) :
    toW1pFun hα0 ha0 ha1 (c • u) = c • toW1pFun hα0 ha0 ha1 u := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have h1 := toW1pFun_value_ae_val hα0 ha0 ha1 (c • u)
  have h2 := toW1pFun_value_ae_val hα0 ha0 ha1 u
  have h3 := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha0.le)
    (Lp.coeFn_smul c u.val)
  have h4 := TauCeti.W1p.value_smul_ae c (toW1pFun hα0 ha0 ha1 u)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, WeightedH1.val_smul, hx3, Pi.smul_apply, hx4, Pi.smul_apply, hx2]

private lemma norm_toW1pFun_le {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    ‖toW1pFun hα0 ha0 ha1 u‖ ≤ Real.sqrt (max 1 (1 / a ^ α)) * ‖u‖ := by
  have hval_sq : ‖TauCeti.W1p.value (toW1pFun hα0 ha0 ha1 u)‖ ^ 2 ≤ ‖u.val‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, l2Unit_norm_sq_eq]
    change ∫ x in Set.Ioo a 1, (TauCeti.W1p.value (toW1pFun hα0 ha0 ha1 u) x) ^ 2 ≤ _
    have heq : ∫ x in Set.Ioo a 1, (TauCeti.W1p.value (toW1pFun hα0 ha0 ha1 u) x) ^ 2 =
        ∫ x in Set.Ioo a 1, (u.val x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [toW1pFun_value_ae_val hα0 ha0 ha1 u] with x hx
      rw [hx]
    rw [heq]
    exact setIntegral_mono_set (Lp.memLp u.val).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_left ha0.le))
  have hgrad_sq : ‖TauCeti.W1p.gradient (toW1pFun hα0 ha0 ha1 u)‖ ^ 2 ≤
      (1 / a ^ α) * ‖u.wDeriv‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, l2Unit_norm_sq_eq]
    change ∫ x in Set.Ioo a 1, ‖TauCeti.W1p.gradient (toW1pFun hα0 ha0 ha1 u) x‖ ^ 2 ≤ _
    have hint_g : IntegrableOn (fun x => (u.wDeriv x) ^ 2) (Set.Ioo a 1) volume :=
      IntegrableOn.mono_set (Lp.memLp u.wDeriv).integrable_sq (Set.Ioo_subset_Ioo_left ha0.le)
    have hint_lhs : IntegrableOn
        (fun x => ‖TauCeti.W1p.gradient (toW1pFun hα0 ha0 ha1 u) x‖ ^ 2) (Set.Ioo a 1) volume := by
      refine (unweightDeriv_memLp_Ioo hα0 ha0 u).integrable_sq.congr ?_
      filter_upwards [toW1pFun_gradient_ae hα0 ha0 ha1 u] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hle : ∫ x in Set.Ioo a 1, ‖TauCeti.W1p.gradient (toW1pFun hα0 ha0 ha1 u) x‖ ^ 2 ≤
        ∫ x in Set.Ioo a 1, (1 / a ^ α) * (u.wDeriv x) ^ 2 := by
      refine integral_mono_ae hint_lhs (hint_g.const_mul _) ?_
      filter_upwards [toW1pFun_gradient_ae hα0 ha0 ha1 u,
        ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      have hx0 : 0 < x := lt_trans ha0 hxIoo.1
      rw [hx, Real.norm_eq_abs, sq_abs, mul_pow, rpow_neg_half_sq hx0.le]
      exact mul_le_mul_of_nonneg_right (rpow_neg_le_of_le hα0 ha0 hxIoo.1.le) (sq_nonneg _)
    calc ∫ x in Set.Ioo a 1, ‖TauCeti.W1p.gradient (toW1pFun hα0 ha0 ha1 u) x‖ ^ 2
        ≤ ∫ x in Set.Ioo a 1, (1 / a ^ α) * (u.wDeriv x) ^ 2 := hle
      _ = (1 / a ^ α) * ∫ x in Set.Ioo a 1, (u.wDeriv x) ^ 2 := integral_const_mul _ _
      _ ≤ (1 / a ^ α) * ∫ x in unitIoo, (u.wDeriv x) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set (Lp.memLp u.wDeriv).integrable_sq
          (ae_of_all _ fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_left ha0.le))
  have hsq : ‖toW1pFun hα0 ha0 ha1 u‖ ^ 2 ≤ (Real.sqrt (max 1 (1 / a ^ α)) * ‖u‖) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_pow,
      Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _)), WeightedH1.norm_sq_eq, mul_add]
    have h1 : ‖u.val‖ ^ 2 ≤ max 1 (1 / a ^ α) * ‖u.val‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (1 / a ^ α)) (sq_nonneg ‖u.val‖)
    have h2 : (1 / a ^ α) * ‖u.wDeriv‖ ^ 2 ≤ max 1 (1 / a ^ α) * ‖u.wDeriv‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right 1 (1 / a ^ α)) (sq_nonneg ‖u.wDeriv‖)
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Continuous linear embedding `H^1_\alpha ↪ H^1(a, 1)` for `α ∈ (0, 2)` and `a ∈ (0, 1)`. -/
def toW1p (α : ℝ) (hα0 : 0 < α) (_hα2 : α < 2) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    WeightedH1 α →L[ℝ] TauCeti.W1p volume (subOpens a) 2 :=
  LinearMap.mkContinuous
    { toFun := toW1pFun hα0 ha0 ha1
      map_add' := toW1pFun_add hα0 ha0 ha1
      map_smul' := toW1pFun_smul hα0 ha0 ha1 }
    (Real.sqrt (max 1 (1 / a ^ α)))
    (norm_toW1pFun_le hα0 ha0 ha1)

theorem toW1p_value_ae (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    (TauCeti.W1p.value (toW1p α hα0 hα2 ha0 ha1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      u.rep :=
  toW1pFun_value_ae hα0 ha0 ha1 u

theorem toW1p_gradient_ae (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    (TauCeti.W1p.gradient (toW1p α hα0 hα2 ha0 ha1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      fun x => x ^ (-(α / 2)) * u.wDeriv x :=
  toW1pFun_gradient_ae hα0 ha0 ha1 u

/-- Explicit norm bound for the embedding `H^1_\alpha ↪ H^1(a, 1)`. -/
theorem lemma_im_ha_h1 (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    ‖toW1p α hα0 hα2 ha0 ha1 u‖ ≤ Real.sqrt (max 1 (1 / a ^ α)) * ‖u‖ :=
  norm_toW1pFun_le hα0 ha0 ha1 u

/-! ### Part 2: Pointwise Hölder and Supremum Estimates and Embedding into `C^{0,1/2}([a, 1])` -/

private lemma rep_sub_abs_le_of_le {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a)
    (u : WeightedH1 α) {x y : ℝ} (hy : y ∈ Set.Icc a 1) (hx : x ∈ Set.Icc a 1) (hyx : y ≤ x) :
    |u.rep x - u.rep y| ≤ (1 / a ^ (α / 2)) * ‖u.wDeriv‖ * |x - y| ^ (1 / 2 : ℝ) := by
  have hy0 : 0 < y := lt_of_lt_of_le ha0 hy.1
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
  rw [u.rep_sub_eq_integral hy0 hy.2 hx0 hx.2, intervalIntegral.integral_of_le hyx,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub : Set.Ioo y x ⊆ unitIoo := fun s hs =>
    ⟨lt_trans hy0 hs.1, lt_of_lt_of_le hs.2 hx.2⟩
  have h1 : MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict (Set.Ioo y x)) := by
    have hcont : ContinuousOn (fun s : ℝ => s ^ (-(α / 2))) (Set.Icc y x) := fun s hs =>
      (Real.continuousAt_rpow_const s (-(α / 2))
        (Or.inl (lt_of_lt_of_le hy0 hs.1).ne')).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo y x)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound
      ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hC s (Set.Ioo_subset_Icc_self hs)
  have h2 : MemLp (u.wDeriv : ℝ → ℝ) 2 (volume.restrict (Set.Ioo y x)) :=
    (Lp.memLp u.wDeriv).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hcs := sq_integral_mul_le_of_memLp h1 h2
  have hpow : ∫ s in Set.Ioo y x, (s ^ (-(α / 2))) ^ 2 ≤ (1 / a ^ α) * (x - y) := by
    have hint_lhs : IntegrableOn (fun s : ℝ => (s ^ (-(α / 2))) ^ 2) (Set.Ioo y x) volume :=
      h1.integrable_sq
    have hint_rhs : IntegrableOn (fun _ : ℝ => 1 / a ^ α) (Set.Ioo y x) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    calc ∫ s in Set.Ioo y x, (s ^ (-(α / 2))) ^ 2
        ≤ ∫ _ in Set.Ioo y x, (1 / a ^ α) := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs => ?_
          have hs0 : 0 < s := lt_trans hy0 hs.1
          rw [rpow_neg_half_sq hs0.le]
          exact rpow_neg_le_of_le hα0 ha0 (le_trans hy.1 hs.1.le)
      _ = (volume (Set.Ioo y x)).toReal * (1 / a ^ α) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (1 / a ^ α) * (x - y) := by
          rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hyx), mul_comm]
  have hw_le : ∫ s in Set.Ioo y x, (u.wDeriv s) ^ 2 ≤ ‖u.wDeriv‖ ^ 2 := by
    rw [l2Unit_norm_sq_eq]
    exact setIntegral_mono_set (Lp.memLp u.wDeriv).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have hsq : |∫ s in Set.Ioo y x, s ^ (-(α / 2)) * u.wDeriv s| ^ 2 ≤
      ((1 / a ^ (α / 2)) * ‖u.wDeriv‖ * |x - y| ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [sq_abs]
    have hmul : (∫ s in Set.Ioo y x, (s ^ (-(α / 2))) ^ 2) *
        ∫ s in Set.Ioo y x, (u.wDeriv s) ^ 2 ≤ ((1 / a ^ α) * (x - y)) * ‖u.wDeriv‖ ^ 2 :=
      mul_le_mul hpow hw_le (integral_nonneg fun _ => sq_nonneg _)
        (mul_nonneg (by positivity) (sub_nonneg.mpr hyx))
    have hrpow_sq : (|x - y| ^ (1 / 2 : ℝ)) ^ 2 = x - y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    refine le_trans hcs (le_trans hmul (le_of_eq ?_))
    rw [mul_pow, mul_pow, one_div_rpow_half_sq ha0.le, hrpow_sq]
    ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact pointwise `1/2`-Hölder estimate on `[a, 1]` in terms of `‖u.wDeriv‖`. -/
theorem rep_sub_abs_le {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a)
    (u : WeightedH1 α) {x y : ℝ} (hx : x ∈ Set.Icc a 1) (hy : y ∈ Set.Icc a 1) :
    |u.rep x - u.rep y| ≤ (1 / a ^ (α / 2)) * ‖u.wDeriv‖ * |x - y| ^ (1 / 2 : ℝ) := by
  rcases le_total y x with hyx | hxy
  · exact rep_sub_abs_le_of_le hα0 ha0 u hy hx hyx
  · rw [abs_sub_comm (u.rep x), abs_sub_comm x]
    exact rep_sub_abs_le_of_le hα0 ha0 u hx hy hxy

/-- Pointwise `1/2`-Hölder estimate on `[a, 1]` in terms of `‖u‖`. -/
theorem rep_sub_abs_le_norm {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a)
    (u : WeightedH1 α) {x y : ℝ} (hx : x ∈ Set.Icc a 1) (hy : y ∈ Set.Icc a 1) :
    |u.rep x - u.rep y| ≤ (1 / a ^ (α / 2)) * ‖u‖ * |x - y| ^ (1 / 2 : ℝ) := by
  refine le_trans (rep_sub_abs_le hα0 ha0 u hx hy) ?_
  have h1 : 0 ≤ 1 / a ^ (α / 2) := by positivity
  have h2 : 0 ≤ |x - y| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u.norm_wDeriv_le h1) h2

/-- Exact pointwise supremum estimate on `[a, 1]` in terms of `‖u.wDeriv‖`. -/
theorem rep_abs_le_of_mem_Icc {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) {x : ℝ} (hx : x ∈ Set.Icc a 1) :
    |u.rep x| ≤ (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u.wDeriv‖ := by
  have h1 : (1 : ℝ) ∈ Set.Icc a 1 := ⟨ha1.le, le_rfl⟩
  have hsub := rep_sub_abs_le hα0 ha0 u hx h1
  rw [u.rep_one, sub_zero] at hsub
  have habs : |x - 1| ≤ 1 - a := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1]
  have hrpow : |x - 1| ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 - a) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
  calc |u.rep x| ≤ (1 / a ^ (α / 2)) * ‖u.wDeriv‖ * |x - 1| ^ (1 / 2 : ℝ) := hsub
    _ ≤ (1 / a ^ (α / 2)) * ‖u.wDeriv‖ * Real.sqrt (1 - a) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u.wDeriv‖ := by ring

/-- Supremum bound on `[a, 1]` with the constant from the Appendix proof. -/
theorem rep_abs_le_paper_const {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) {x : ℝ} (hx : x ∈ Set.Icc a 1) :
    |u.rep x| ≤ max (1 / Real.sqrt (1 - a)) (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u‖ := by
  calc |u.rep x| ≤ (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u.wDeriv‖ :=
        rep_abs_le_of_mem_Icc hα0 ha0 ha1 u hx
    _ ≤ (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u‖ :=
        mul_le_mul_of_nonneg_left u.norm_wDeriv_le (by positivity)
    _ ≤ max (1 / Real.sqrt (1 - a)) (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)

private lemma rep_holderWith_Icc {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (u : WeightedH1 α) :
    HolderWith (Real.toNNReal ((1 / a ^ (α / 2)) * ‖u.wDeriv‖)) (1 / 2 : ℝ≥0)
      (fun x : Set.Icc a 1 => u.rep x) := by
  intro x y
  have hr : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [edist_dist, edist_dist, Real.dist_eq, hr,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdist : dist x y = |(x : ℝ) - (y : ℝ)| := Real.dist_eq x.1 y.1
  rw [hdist]
  exact rep_sub_abs_le hα0 ha0 u x.2 y.2

private lemma rep_add_of_pos {α : ℝ} (u v : WeightedH1 α) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (u + v).rep x = u.rep x + v.rep x := by
  rw [WeightedH1.rep_eq_neg_integral (u + v) hx0 hx1,
    WeightedH1.rep_eq_neg_integral u hx0 hx1, WeightedH1.rep_eq_neg_integral v hx0 hx1,
    intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1,
    intervalIntegral.integral_of_le hx1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hw_mem : MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict (Set.Ioo x 1)) := by
    have hcont : ContinuousOn (fun s : ℝ => s ^ (-(α / 2))) (Set.Icc x 1) := fun s hs =>
      (Real.continuousAt_rpow_const s (-(α / 2))
        (Or.inl (lt_of_lt_of_le hx0 hs.1).ne')).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo x 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound
      ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hC s (Set.Ioo_subset_Icc_self hs)
  have hu_int : Integrable (fun s : ℝ => s ^ (-(α / 2)) * u.wDeriv s)
      (volume.restrict (Set.Ioo x 1)) :=
    hw_mem.integrable_mul ((Lp.memLp u.wDeriv).mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx0.le) le_rfl))
  have hv_int : Integrable (fun s : ℝ => s ^ (-(α / 2)) * v.wDeriv s)
      (volume.restrict (Set.Ioo x 1)) :=
    hw_mem.integrable_mul ((Lp.memLp v.wDeriv).mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx0.le) le_rfl))
  have hae : (fun s : ℝ => s ^ (-(α / 2)) * (u + v).wDeriv s) =ᵐ[volume.restrict (Set.Ioo x 1)]
      fun s => s ^ (-(α / 2)) * u.wDeriv s + s ^ (-(α / 2)) * v.wDeriv s := by
    have hadd := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hx0.le)
      (Lp.coeFn_add u.wDeriv v.wDeriv)
    filter_upwards [hadd] with s hs
    rw [WeightedH1.wDeriv_add, hs, Pi.add_apply, mul_add]
  rw [integral_congr_ae hae, integral_add hu_int hv_int]
  ring

private lemma rep_smul_of_pos {α : ℝ} (c : ℝ) (u : WeightedH1 α) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (c • u).rep x = c * u.rep x := by
  rw [WeightedH1.rep_eq_neg_integral (c • u) hx0 hx1, WeightedH1.rep_eq_neg_integral u hx0 hx1,
    intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae : (fun s : ℝ => s ^ (-(α / 2)) * (c • u).wDeriv s) =ᵐ[volume.restrict (Set.Ioo x 1)]
      fun s => c * (s ^ (-(α / 2)) * u.wDeriv s) := by
    have hsmul := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hx0.le)
      (Lp.coeFn_smul c u.wDeriv)
    filter_upwards [hsmul] with s hs
    rw [WeightedH1.wDeriv_smul, hs, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  ring

private def toHolderSpaceFun {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (Set.Icc a 1) ℝ :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound
      ⟨fun x : Set.Icc a 1 => u.rep x, (rep_holderWith_Icc hα0 ha0 u).continuous (by norm_num)⟩
      (2 * ((Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u.wDeriv‖))
      (fun x y => by
        rw [Real.dist_eq]
        have hx := rep_abs_le_of_mem_Icc hα0 ha0 ha1 u x.2
        have hy := rep_abs_le_of_mem_Icc hα0 ha0 ha1 u y.2
        calc |u.rep x - u.rep y| ≤ |u.rep x| + |u.rep y| := abs_sub _ _
          _ ≤ _ := by linarith))
    (rep_holderWith_Icc hα0 ha0 u).memHolder

private lemma toHolderSpaceFun_apply {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) (x : Set.Icc a 1) :
    toHolderSpaceFun hα0 ha0 ha1 u x = u.rep x :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

private lemma toHolderSpaceFun_holderWith {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    HolderWith (Real.toNNReal ((1 / a ^ (α / 2)) * ‖u‖)) (1 / 2 : ℝ≥0)
      (toHolderSpaceFun hα0 ha0 ha1 u : Set.Icc a 1 → ℝ) := by
  have hfun : (toHolderSpaceFun hα0 ha0 ha1 u : Set.Icc a 1 → ℝ) =
      fun x : Set.Icc a 1 => u.rep x := by
    funext x
    exact toHolderSpaceFun_apply hα0 ha0 ha1 u x
  rw [hfun]
  exact (rep_holderWith_Icc hα0 ha0 u).mono
    (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left u.norm_wDeriv_le (by positivity)))

private lemma norm_toHolderSpaceFun_le {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (u : WeightedH1 α) :
    ‖toHolderSpaceFun hα0 ha0 ha1 u‖ ≤ ((1 + Real.sqrt (1 - a)) / a ^ (α / 2)) * ‖u‖ := by
  have hM : ∀ x : Set.Icc a 1,
      ‖toHolderSpaceFun hα0 ha0 ha1 u x‖ ≤ (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u‖ := by
    intro x
    rw [toHolderSpaceFun_apply, Real.norm_eq_abs]
    exact le_trans (rep_abs_le_of_mem_Icc hα0 ha0 ha1 u x.2)
      (mul_le_mul_of_nonneg_left u.norm_wDeriv_le (by positivity))
  have hle := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (by positivity) hM
    (toHolderSpaceFun_holderWith hα0 ha0 ha1 u)
  rw [Real.coe_toNNReal _ (by positivity)] at hle
  refine le_trans hle (le_of_eq ?_)
  ring

/-- Continuous linear embedding `H^1_\alpha ↪ C^{0,1/2}([a, 1])` for `α ∈ (0, 2)` and
`a ∈ (0, 1)`. -/
def toHolderSpace (α : ℝ) (hα0 : 0 < α) (_hα2 : α < 2) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    WeightedH1 α →L[ℝ] TauCeti.HolderSpace (1 / 2 : ℝ≥0) (Set.Icc a 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := toHolderSpaceFun hα0 ha0 ha1
      map_add' := fun u v => by
        apply TauCeti.HolderSpace.ext
        intro x
        rw [TauCeti.HolderSpace.add_apply, toHolderSpaceFun_apply, toHolderSpaceFun_apply,
          toHolderSpaceFun_apply]
        exact rep_add_of_pos u v (lt_of_lt_of_le ha0 x.2.1) x.2.2
      map_smul' := fun c u => by
        apply TauCeti.HolderSpace.ext
        intro x
        rw [RingHom.id_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul,
          toHolderSpaceFun_apply, toHolderSpaceFun_apply]
        exact rep_smul_of_pos c u (lt_of_lt_of_le ha0 x.2.1) x.2.2 }
    ((1 + Real.sqrt (1 - a)) / a ^ (α / 2))
    (norm_toHolderSpaceFun_le hα0 ha0 ha1)

@[simp]
theorem toHolderSpace_apply (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (u : WeightedH1 α) (x : Set.Icc a 1) :
    toHolderSpace α hα0 hα2 ha0 ha1 u x = u.rep x :=
  toHolderSpaceFun_apply hα0 ha0 ha1 u x

/-- Sharp `1/2`-Hölder seminorm bound on `[a, 1]`. -/
theorem holderSeminorm_toHolderSpace_le (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (u : WeightedH1 α) :
    (nnHolderNorm (1 / 2 : ℝ≥0)
      (toHolderSpace α hα0 hα2 ha0 ha1 u : Set.Icc a 1 → ℝ) : ℝ) ≤
      (1 / a ^ (α / 2)) * ‖u‖ := by
  have hle : (nnHolderNorm (1 / 2 : ℝ≥0)
      (toHolderSpace α hα0 hα2 ha0 ha1 u : Set.Icc a 1 → ℝ) : ℝ) ≤
      (Real.toNNReal ((1 / a ^ (α / 2)) * ‖u‖) : ℝ) := by
    exact_mod_cast (toHolderSpaceFun_holderWith hα0 ha0 ha1 u).nnholderNorm_le
  rwa [Real.coe_toNNReal _ (by positivity)] at hle

/-- Sharp repaired norm bound for the embedding `H^1_\alpha ↪ C^{0,1/2}([a, 1])` with respect to
the sum norm `‖u‖_{C^{0,1/2}} = ‖u‖_∞ + [u]_{C^{0,1/2}}`. -/
theorem lemma_ineq_holder_repaired (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (u : WeightedH1 α) :
    ‖toHolderSpace α hα0 hα2 ha0 ha1 u‖ ≤ ((1 + Real.sqrt (1 - a)) / a ^ (α / 2)) * ‖u‖ :=
  norm_toHolderSpaceFun_le hα0 ha0 ha1 u

/-- Sharp bound for the max norm `max(‖u‖_∞, [u]_{C^{0,1/2}})` on `[a, 1]`. -/
theorem lemma_ineq_holder_max_norm (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (u : WeightedH1 α) :
    max ‖(toHolderSpace α hα0 hα2 ha0 ha1 u).toBoundedContinuousFunction‖
      (nnHolderNorm (1 / 2 : ℝ≥0)
        (toHolderSpace α hα0 hα2 ha0 ha1 u : Set.Icc a 1 → ℝ) : ℝ) ≤
      (1 / a ^ (α / 2)) * ‖u‖ := by
  refine max_le ?_ (holderSeminorm_toHolderSpace_le α hα0 hα2 ha0 ha1 u)
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro x
  rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, toHolderSpace_apply, Real.norm_eq_abs]
  have hsqrt : Real.sqrt (1 - a) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  calc |u.rep x| ≤ (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u.wDeriv‖ :=
        rep_abs_le_of_mem_Icc hα0 ha0 ha1 u x.2
    _ ≤ (Real.sqrt (1 - a) / a ^ (α / 2)) * ‖u‖ :=
        mul_le_mul_of_nonneg_left u.norm_wDeriv_le (by positivity)
    _ ≤ (1 / a ^ (α / 2)) * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hsqrt (by positivity)) (norm_nonneg u)

/-! ### Part 3: Counterexamples to the Literal Constant of Lemma A.2 (SDC and WDC) -/

private lemma indicator_Ioo_memLp (c d : ℝ) :
    MemLp (Set.indicator (Set.Ioo c d) (fun _ : ℝ => (1 : ℝ))) 2 (volume.restrict unitIoo) := by
  have hfin : IsFiniteMeasure (volume.restrict unitIoo) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound ((aestronglyMeasurable_const).indicator measurableSet_Ioo) 1 ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioo c d
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private lemma integrableOn_rpow_Ioo {p c d : ℝ} (hc0 : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ p) (Set.Ioo c d) volume := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc c d) := fun t ht =>
    (Real.continuousAt_rpow_const t p (Or.inl (lt_of_lt_of_le hc0 ht.1).ne')).continuousWithinAt
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integrableOn_indicator_rpow_unit {p c d : ℝ} (hc0 : 0 < c) (hd1 : d ≤ 1) :
    IntegrableOn (Set.indicator (Set.Ioo c d) (fun t : ℝ => t ^ p)) unitIoo volume := by
  have hsub : Set.Ioo c d ⊆ unitIoo := fun s hs => ⟨lt_trans hc0 hs.1, lt_of_lt_of_le hs.2 hd1⟩
  have hm : NullMeasurableSet (Set.Ioo c d) volume := measurableSet_Ioo.nullMeasurableSet
  rw [integrableOn_indicator_iff hm, Set.inter_eq_left.mpr hsub]
  exact integrableOn_rpow_Ioo hc0

private lemma integrableOn_indicator_one_unit {c d : ℝ} (hc0 : 0 ≤ c) (hd1 : d ≤ 1) :
    IntegrableOn (Set.indicator (Set.Ioo c d) (fun _ : ℝ => (1 : ℝ))) unitIoo volume := by
  have hsub : Set.Ioo c d ⊆ unitIoo := fun s hs =>
    ⟨lt_of_le_of_lt hc0 hs.1, lt_of_lt_of_le hs.2 hd1⟩
  have hm : NullMeasurableSet (Set.Ioo c d) volume := measurableSet_Ioo.nullMeasurableSet
  rw [integrableOn_indicator_iff hm, Set.inter_eq_left.mpr hsub]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)

private lemma val_norm_sq_le_of_rep_bound {α M : ℝ} (u : WeightedH1 α)
    (hrep : ∀ x ∈ unitIoo, |u.rep x| ≤ M) :
    ‖u.val‖ ^ 2 ≤ M ^ 2 := by
  rw [l2Unit_norm_sq_eq]
  have h1 : ∫ x in unitIoo, (u.val x) ^ 2 = ∫ x in unitIoo, (u.rep x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [u.rep_ae_eq_val] with x hx
    rw [hx]
  have hint_rep : IntegrableOn (fun x => (u.rep x) ^ 2) unitIoo volume := by
    refine (Lp.memLp u.val).integrable_sq.congr ?_
    filter_upwards [u.rep_ae_eq_val] with x hx
    rw [hx]
  rw [h1]
  calc ∫ x in unitIoo, (u.rep x) ^ 2
      ≤ ∫ _ in unitIoo, M ^ 2 := by
        refine setIntegral_mono_on hint_rep
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioo fun x hx => ?_
        have hsq : |u.rep x| ^ 2 ≤ M ^ 2 := by gcongr; exact hrep x hx
        rwa [sq_abs] at hsq
    _ = M ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num)]
        ring

private lemma nnHolderNorm_ge_of_pair {α a : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ha0 : 0 < a) (ha1 : a < 1) (u : WeightedH1 α)
    {x₁ x₂ : Set.Icc a 1} (hne : x₁ ≠ x₂) :
    |u.rep x₂ - u.rep x₁| / Real.sqrt |(x₂ : ℝ) - (x₁ : ℝ)| ≤
      (nnHolderNorm (1 / 2 : ℝ≥0)
        (toHolderSpace α hα0 hα2 ha0 ha1 u : Set.Icc a 1 → ℝ) : ℝ) := by
  have hpos : 0 < |(x₂ : ℝ) - (x₁ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h => hne (Subtype.ext h.symm))
  have hsqrt_pos : 0 < Real.sqrt |(x₂ : ℝ) - (x₁ : ℝ)| := Real.sqrt_pos.mpr hpos
  rw [div_le_iff₀ hsqrt_pos]
  have hH := (toHolderSpace α hα0 hα2 ha0 ha1 u).holderWith.dist_le x₂ x₁
  have h1 : dist (toHolderSpace α hα0 hα2 ha0 ha1 u x₂)
      (toHolderSpace α hα0 hα2 ha0 ha1 u x₁) = |u.rep x₂ - u.rep x₁| := by
    rw [toHolderSpace_apply, toHolderSpace_apply, Real.dist_eq]
  have h2 : dist x₂ x₁ ^ ((1 / 2 : ℝ≥0) : ℝ) = Real.sqrt |(x₂ : ℝ) - (x₁ : ℝ)| := by
    rw [Real.sqrt_eq_rpow]
    have hd : dist x₂ x₁ = |(x₂ : ℝ) - (x₁ : ℝ)| := Real.dist_eq x₂.1 x₁.1
    rw [hd]
    norm_num
  rwa [h1, h2] at hH

private lemma paper_const_sdc_eq :
    max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
      (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 : ℝ) / 2)) = Real.sqrt 3 := by
  have h1 : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (1 - (1 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2, show (Real.sqrt 3 / 2) / (1 / 2) = Real.sqrt 3 by ring, max_eq_right_iff]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma paper_const_wdc_eq :
    max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
      (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) / 2)) =
      Real.sqrt (3 / 2) := by
  have h2 : Real.sqrt (1 - (1 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) / 2) = 1 / Real.sqrt 2 := by
    have hsq : ((1 / 4 : ℝ) ^ ((1 / 2 : ℝ) / 2)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hexp : ((1 / 2 : ℝ) / 2) * (2 : ℕ) = 1 / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge (by positivity))
  have h3 : (Real.sqrt 3 / 2) / (1 / Real.sqrt 2) = Real.sqrt (3 / 2) := by
    have hsq : ((Real.sqrt 3 / 2) / (1 / Real.sqrt 2)) ^ 2 = (Real.sqrt (3 / 2)) ^ 2 := by
      rw [div_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge (by positivity))
  rw [h1, h2, h3, max_eq_right_iff]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (3 / 2) * (Real.sqrt 3 / 2)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact le_of_sq_le_sq hsq (by positivity)

private def sdcWitness : WeightedH1 1 :=
  WeightedH1.ofWDeriv (by norm_num) (by norm_num)
    ((indicator_Ioo_memLp (1 / 4) (26 / 100)).toLp
      (Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun _ => (1 : ℝ))))
    (fun h => absurd h (lt_irrefl _))

private lemma sdcWitness_wDeriv_ae :
    (sdcWitness.wDeriv : ℝ → ℝ) =ᵐ[volume.restrict unitIoo]
      Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun _ => (1 : ℝ)) := by
  unfold sdcWitness
  rw [WeightedH1.wDeriv_ofWDeriv]
  exact MemLp.coeFn_toLp (indicator_Ioo_memLp (1 / 4) (26 / 100))

private lemma sdcWitness_wDeriv_norm_sq : ‖sdcWitness.wDeriv‖ ^ 2 = 1 / 100 := by
  rw [l2Unit_norm_sq_eq]
  have hI_sub : Set.Ioo (1 / 4 : ℝ) (26 / 100) ⊆ unitIoo :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : ∫ s in unitIoo, (sdcWitness.wDeriv s) ^ 2 =
      ∫ s in unitIoo, Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun _ : ℝ => (1 : ℝ)) s := by
    refine integral_congr_ae ?_
    filter_upwards [sdcWitness_wDeriv_ae] with s hs
    rw [hs]
    by_cases hI : s ∈ Set.Ioo (1 / 4 : ℝ) (26 / 100)
    · rw [Set.indicator_of_mem hI]; norm_num
    · rw [Set.indicator_of_notMem hI]; norm_num
  rw [h1, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI_sub,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma sdcWitness_rep_bound (x : ℝ) (hx : x ∈ unitIoo) :
    |sdcWitness.rep x| ≤ 2 / 100 := by
  have hI_sub : Set.Ioo (1 / 4 : ℝ) (26 / 100) ⊆ unitIoo :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [WeightedH1.rep_eq_neg_integral sdcWitness hx.1 hx.2.le, abs_neg,
    intervalIntegral.integral_of_le hx.2.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub_x : Set.Ioo x 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left hx.1.le
  have h1 : ∫ s in Set.Ioo x 1, s ^ (-((1 : ℝ) / 2)) * sdcWitness.wDeriv s =
      ∫ s in Set.Ioo x 1,
        Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun t : ℝ => t ^ (-((1 : ℝ) / 2))) s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_x sdcWitness_wDeriv_ae] with s hs
    rw [hs]
    by_cases hI : s ∈ Set.Ioo (1 / 4 : ℝ) (26 / 100)
    · rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI, mul_one]
    · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI, mul_zero]
  rw [h1]
  have hnonneg_pt : ∀ s,
      0 ≤ Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100))
        (fun t : ℝ => t ^ (-((1 : ℝ) / 2))) s := fun s => by
    by_cases hI : s ∈ Set.Ioo (1 / 4 : ℝ) (26 / 100)
    · rw [Set.indicator_of_mem hI]; exact Real.rpow_nonneg (by linarith [hI.1]) _
    · rw [Set.indicator_of_notMem hI]
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ => hnonneg_pt s)]
  have hint_I := integrableOn_indicator_rpow_unit (p := -((1 : ℝ) / 2)) (c := 1 / 4)
    (d := 26 / 100) (by norm_num) (by norm_num)
  calc ∫ s in Set.Ioo x 1,
          Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun t : ℝ => t ^ (-((1 : ℝ) / 2))) s
      ≤ ∫ s in unitIoo,
          Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun t : ℝ => t ^ (-((1 : ℝ) / 2))) s :=
        setIntegral_mono_set hint_I (ae_of_all _ hnonneg_pt) (Filter.Eventually.of_forall hsub_x)
    _ = ∫ s in Set.Ioo (1 / 4 : ℝ) (26 / 100), s ^ (-((1 : ℝ) / 2)) := by
        rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI_sub]
    _ ≤ ∫ _ in Set.Ioo (1 / 4 : ℝ) (26 / 100), (2 : ℝ) := by
        refine setIntegral_mono_on (integrableOn_rpow_Ioo (by norm_num))
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioo fun s hs => ?_
        have hle := rpow_neg_half_le_of_le (α := 1) (a := 1 / 4) (by norm_num) (by norm_num) hs.1.le
        have hval : (1 : ℝ) / (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
        linarith
    _ = 2 / 100 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num

private lemma sdcWitness_diff_ge :
    (1 / 10 : ℝ) / Real.sqrt 26 ≤ sdcWitness.rep (26 / 100) - sdcWitness.rep (1 / 4) := by
  have hI_sub : Set.Ioo (1 / 4 : ℝ) (26 / 100) ⊆ unitIoo :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [sdcWitness.rep_sub_eq_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have h1 : ∫ s in Set.Ioo (1 / 4 : ℝ) (26 / 100), s ^ (-((1 : ℝ) / 2)) * sdcWitness.wDeriv s =
      ∫ s in Set.Ioo (1 / 4 : ℝ) (26 / 100), s ^ (-((1 : ℝ) / 2)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI_sub sdcWitness_wDeriv_ae,
      ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs, Set.indicator_of_mem hsI, mul_one]
  rw [h1]
  have hrpow : (26 / 100 : ℝ) ^ (-((1 : ℝ) / 2)) = 10 / Real.sqrt 26 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), inv_div]
  calc (1 / 10 : ℝ) / Real.sqrt 26
      = ∫ _ in Set.Ioo (1 / 4 : ℝ) (26 / 100), (26 / 100 : ℝ) ^ (-((1 : ℝ) / 2)) := by
        rw [hrpow, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num)]
        ring
    _ ≤ ∫ s in Set.Ioo (1 / 4 : ℝ) (26 / 100), s ^ (-((1 : ℝ) / 2)) := by
        refine setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          (integrableOn_rpow_Ioo (by norm_num)) measurableSet_Ioo fun s hs =>
            Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) hs.2.le (by norm_num)

/-- Counterexample in the strongly degenerate case (`α = 1`, `a = 1/4`) showing that the literal
constant `max{(1-a)^{-1/2}, (1-a)^{1/2}/a^{\alpha/2}}` is strictly exceeded by the `1/2`-Hölder
seminorm (and hence by the full `C^{0,1/2}([a, 1])` norm). -/
theorem lemma_ineq_holder_literal_false_sdc :
    ∃ u : WeightedH1 1,
      max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
          (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 : ℝ) / 2)) * ‖u‖ <
        (nnHolderNorm (1 / 2 : ℝ≥0)
          (toHolderSpace 1 (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num) (by norm_num) u :
            Set.Icc (1 / 4 : ℝ) 1 → ℝ) : ℝ) ∧
      max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
          (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 : ℝ) / 2)) * ‖u‖ <
        ‖toHolderSpace 1 (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num)
          (by norm_num) u‖ := by
  refine ⟨sdcWitness, ?_⟩
  have hval_sq : ‖sdcWitness.val‖ ^ 2 ≤ (2 / 100 : ℝ) ^ 2 :=
    val_norm_sq_le_of_rep_bound sdcWitness sdcWitness_rep_bound
  have hu_sq : ‖sdcWitness‖ ^ 2 ≤ 104 / 10000 := by
    rw [WeightedH1.norm_sq_eq, sdcWitness_wDeriv_norm_sq]
    linarith
  let x₁ : Set.Icc (1 / 4 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let x₂ : Set.Icc (1 / 4 : ℝ) 1 := ⟨26 / 100, by norm_num, by norm_num⟩
  have hsemi_ge : 1 / Real.sqrt 26 ≤
      (nnHolderNorm (1 / 2 : ℝ≥0)
        (toHolderSpace 1 (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num) (by norm_num)
          sdcWitness : Set.Icc (1 / 4 : ℝ) 1 → ℝ) : ℝ) := by
    have hge := nnHolderNorm_ge_of_pair (α := 1) (a := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) sdcWitness (x₁ := x₁) (x₂ := x₂)
      (by intro h; have := congr_arg Subtype.val h; norm_num at this)
    refine le_trans ?_ hge
    have hd : Real.sqrt |(x₂ : ℝ) - (x₁ : ℝ)| = 1 / 10 := by
      have : |(x₂ : ℝ) - (x₁ : ℝ)| = (1 / 10 : ℝ) ^ 2 := by norm_num [x₁, x₂]
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hd, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 10)]
    have habs : (1 / 10 : ℝ) / Real.sqrt 26 ≤ |sdcWitness.rep x₂ - sdcWitness.rep x₁| :=
      le_trans sdcWitness_diff_ge (le_abs_self _)
    linarith [show (1 : ℝ) / Real.sqrt 26 * (1 / 10) = (1 / 10) / Real.sqrt 26 by ring]
  have hstrict :
      max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
          (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 : ℝ) / 2)) * ‖sdcWitness‖ <
        (nnHolderNorm (1 / 2 : ℝ≥0)
          (toHolderSpace 1 (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num) (by norm_num)
            sdcWitness : Set.Icc (1 / 4 : ℝ) 1 → ℝ) : ℝ) := by
    rw [paper_const_sdc_eq]
    have hlt_sq : (Real.sqrt 3 * ‖sdcWitness‖) ^ 2 < (1 / Real.sqrt 26) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hlt : Real.sqrt 3 * ‖sdcWitness‖ < 1 / Real.sqrt 26 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg sdcWitness),
        show (0 : ℝ) < 1 / Real.sqrt 26 by positivity]
    exact lt_of_lt_of_le hlt hsemi_ge
  refine ⟨hstrict, lt_of_lt_of_le hstrict ?_⟩
  have hle := TauCeti.HolderSpace.nnHolderNorm_le
    (toHolderSpace 1 (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num) (by norm_num)
      sdcWitness)
  rwa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] at hle

private def wdcA : ℝ := ∫ s in Set.Ioo (1 / 4 : ℝ) (26 / 100), s ^ (-((1 / 2 : ℝ) / 2))
private def wdcB : ℝ := ∫ s in Set.Ioo (1 / 2 : ℝ) 1, s ^ (-((1 / 2 : ℝ) / 2))
private def wdcC : ℝ := wdcA / wdcB

private lemma wdcA_nonneg : 0 ≤ wdcA :=
  setIntegral_nonneg measurableSet_Ioo fun s hs => Real.rpow_nonneg (by linarith [hs.1]) _

private lemma wdcA_le : wdcA ≤ 2 / 100 := by
  calc wdcA ≤ ∫ _ in Set.Ioo (1 / 4 : ℝ) (26 / 100), (2 : ℝ) := by
        refine setIntegral_mono_on (integrableOn_rpow_Ioo (by norm_num))
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioo fun s hs => ?_
        have h1 : s ^ (-((1 / 2 : ℝ) / 2)) ≤ (1 / 4 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs.1.le (by norm_num)
        have h2 : (1 / 4 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) ≤ 2 := by
          have hsq : ((1 / 4 : ℝ) ^ (-((1 / 2 : ℝ) / 2))) ^ 2 ≤ (2 : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            have hexp : (-((1 / 2 : ℝ) / 2)) * (2 : ℕ) = -(1 / 2 : ℝ) := by norm_num
            rw [hexp, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
              show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            norm_num
          exact le_of_sq_le_sq hsq (by norm_num)
        linarith
    _ = 2 / 100 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num

private lemma wdcA_ge : (1 / 100 : ℝ) * (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) ≤ wdcA := by
  calc (1 / 100 : ℝ) * (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2))
      = ∫ _ in Set.Ioo (1 / 4 : ℝ) (26 / 100), (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
    _ ≤ wdcA := by
        refine setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          (integrableOn_rpow_Ioo (by norm_num)) measurableSet_Ioo fun s hs =>
            Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) hs.2.le (by norm_num)

private lemma wdcB_ge : 1 / 2 ≤ wdcB := by
  calc (1 / 2 : ℝ) = ∫ _ in Set.Ioo (1 / 2 : ℝ) 1, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
    _ ≤ wdcB := by
        refine setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          (integrableOn_rpow_Ioo (by norm_num)) measurableSet_Ioo fun s hs => ?_
        have h1 : (1 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) ≤ s ^ (-((1 / 2 : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) hs.2.le (by norm_num)
        simpa using h1

private lemma wdcB_pos : 0 < wdcB := by linarith [wdcB_ge]
private lemma wdcC_nonneg : 0 ≤ wdcC := div_nonneg wdcA_nonneg wdcB_pos.le

private lemma wdcC_le : wdcC ≤ 4 / 100 := by
  rw [wdcC, div_le_iff₀ wdcB_pos]
  nlinarith [wdcA_le, wdcB_ge]

private def wdcGFun (s : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun _ => (1 : ℝ)) s -
    wdcC * Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ => (1 : ℝ)) s

private lemma wdcGFun_memLp : MemLp wdcGFun 2 (volume.restrict unitIoo) :=
  (indicator_Ioo_memLp (1 / 4) (26 / 100)).sub
    ((indicator_Ioo_memLp (1 / 2) 1).const_mul wdcC)

private lemma rpow_mul_wdcGFun_eq (s : ℝ) :
    s ^ (-((1 / 2 : ℝ) / 2)) * wdcGFun s =
      Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s -
        wdcC * Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s := by
  unfold wdcGFun
  rw [mul_sub]
  congr 1
  · by_cases h : s ∈ Set.Ioo (1 / 4 : ℝ) (26 / 100)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  · by_cases h : s ∈ Set.Ioo (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring

private lemma wdc_orthog :
    (1 / 2 : ℝ) < 1 →
      ∫ s in (0 : ℝ)..1, s ^ (-((1 / 2 : ℝ) / 2)) * (wdcGFun_memLp.toLp wdcGFun) s = 0 := by
  intro _
  have hI₁_sub : Set.Ioo (1 / 4 : ℝ) (26 / 100) ⊆ unitIoo :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI₂_sub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ unitIoo := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have h1 : ∫ s in unitIoo, s ^ (-((1 / 2 : ℝ) / 2)) * (wdcGFun_memLp.toLp wdcGFun) s =
      ∫ s in unitIoo,
        (Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100))
            (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s -
          wdcC * Set.indicator (Set.Ioo (1 / 2 : ℝ) 1)
            (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s) := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp wdcGFun_memLp] with s hs
    rw [hs, rpow_mul_wdcGFun_eq]
  have hint1 := integrableOn_indicator_rpow_unit (p := -((1 / 2 : ℝ) / 2)) (c := 1 / 4)
    (d := 26 / 100) (by norm_num) (by norm_num)
  have hint2 := integrableOn_indicator_rpow_unit (p := -((1 / 2 : ℝ) / 2)) (c := 1 / 2)
    (d := 1) (by norm_num) (by norm_num)
  rw [h1, integral_sub hint1 (hint2.const_mul wdcC), integral_const_mul,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₁_sub,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₂_sub]
  change wdcA - (wdcA / wdcB) * wdcB = 0
  rw [div_mul_cancel₀ wdcA wdcB_pos.ne', sub_self]

private def wdcWitness : WeightedH1 (1 / 2) :=
  WeightedH1.ofWDeriv (by norm_num) (by norm_num) (wdcGFun_memLp.toLp wdcGFun) wdc_orthog

private lemma wdcWitness_wDeriv_ae :
    (wdcWitness.wDeriv : ℝ → ℝ) =ᵐ[volume.restrict unitIoo] wdcGFun := by
  unfold wdcWitness
  rw [WeightedH1.wDeriv_ofWDeriv]
  exact MemLp.coeFn_toLp wdcGFun_memLp

private lemma wdcWitness_wDeriv_norm_sq : ‖wdcWitness.wDeriv‖ ^ 2 ≤ 108 / 10000 := by
  have hI₁_sub : Set.Ioo (1 / 4 : ℝ) (26 / 100) ⊆ unitIoo :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI₂_sub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ unitIoo := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hdisj : Disjoint (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (Set.Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, hs2.1]
  rw [l2Unit_norm_sq_eq]
  have h1 : ∫ s in unitIoo, (wdcWitness.wDeriv s) ^ 2 =
      ∫ s in unitIoo,
        (Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun _ : ℝ => (1 : ℝ)) s +
          wdcC ^ 2 * Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s) := by
    refine integral_congr_ae ?_
    filter_upwards [wdcWitness_wDeriv_ae] with s hs
    rw [hs]
    unfold wdcGFun
    by_cases h1s : s ∈ Set.Ioo (1 / 4 : ℝ) (26 / 100)
    · have h2s : s ∉ Set.Ioo (1 / 2 : ℝ) 1 := Set.disjoint_left.mp hdisj h1s
      rw [Set.indicator_of_mem h1s, Set.indicator_of_notMem h2s]; ring
    · by_cases h2s : s ∈ Set.Ioo (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_notMem h1s, Set.indicator_of_mem h2s]; ring
      · rw [Set.indicator_of_notMem h1s, Set.indicator_of_notMem h2s]; ring
  have hint_i1 := integrableOn_indicator_one_unit (c := 1 / 4) (d := 26 / 100)
    (by norm_num) (by norm_num)
  have hint_i2 := integrableOn_indicator_one_unit (c := 1 / 2) (d := 1)
    (by norm_num) (by norm_num)
  rw [h1, integral_add hint_i1 (hint_i2.const_mul _), integral_const_mul,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₁_sub,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₂_sub,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.real, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  nlinarith [wdcC_nonneg, wdcC_le]

private lemma wdcWitness_rep_bound (x : ℝ) (hx : x ∈ unitIoo) :
    |wdcWitness.rep x| ≤ 4 / 100 := by
  have hI₁_sub : Set.Ioo (1 / 4 : ℝ) (26 / 100) ⊆ unitIoo :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI₂_sub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ unitIoo := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  rw [WeightedH1.rep_eq_neg_integral wdcWitness hx.1 hx.2.le, abs_neg,
    intervalIntegral.integral_of_le hx.2.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub_x : Set.Ioo x 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left hx.1.le
  have h1 : ∫ s in Set.Ioo x 1, s ^ (-((1 / 2 : ℝ) / 2)) * wdcWitness.wDeriv s =
      ∫ s in Set.Ioo x 1,
        (Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100))
            (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s -
          wdcC * Set.indicator (Set.Ioo (1 / 2 : ℝ) 1)
            (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_x wdcWitness_wDeriv_ae] with s hs
    rw [hs, rpow_mul_wdcGFun_eq]
  have hint1 := integrableOn_indicator_rpow_unit (p := -((1 / 2 : ℝ) / 2)) (c := 1 / 4)
    (d := 26 / 100) (by norm_num) (by norm_num)
  have hint2 := integrableOn_indicator_rpow_unit (p := -((1 / 2 : ℝ) / 2)) (c := 1 / 2)
    (d := 1) (by norm_num) (by norm_num)
  rw [h1, integral_sub (hint1.mono_set hsub_x) ((hint2.mono_set hsub_x).const_mul wdcC),
    integral_const_mul]
  have hnn1 : ∀ s,
      0 ≤ Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100))
        (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s := fun s => by
    by_cases h : s ∈ Set.Ioo (1 / 4 : ℝ) (26 / 100)
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg (by linarith [h.1]) _
    · rw [Set.indicator_of_notMem h]
  have hnn2 : ∀ s,
      0 ≤ Set.indicator (Set.Ioo (1 / 2 : ℝ) 1)
        (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s := fun s => by
    by_cases h : s ∈ Set.Ioo (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg (by linarith [h.1]) _
    · rw [Set.indicator_of_notMem h]
  have hnonneg1 : 0 ≤ ∫ s in Set.Ioo x 1,
      Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s :=
    setIntegral_nonneg measurableSet_Ioo fun s _ => hnn1 s
  have hnonneg2 : 0 ≤ ∫ s in Set.Ioo x 1,
      Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s :=
    setIntegral_nonneg measurableSet_Ioo fun s _ => hnn2 s
  have hle1 : ∫ s in Set.Ioo x 1,
      Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100))
        (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s ≤ wdcA := by
    calc ∫ s in Set.Ioo x 1,
            Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100))
              (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s
        ≤ ∫ s in unitIoo,
            Set.indicator (Set.Ioo (1 / 4 : ℝ) (26 / 100))
              (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s :=
          setIntegral_mono_set hint1 (ae_of_all _ hnn1) (Filter.Eventually.of_forall hsub_x)
      _ = wdcA := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₁_sub]
          rfl
  have hle2 : ∫ s in Set.Ioo x 1,
      Set.indicator (Set.Ioo (1 / 2 : ℝ) 1)
        (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s ≤ wdcB := by
    calc ∫ s in Set.Ioo x 1,
            Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s
        ≤ ∫ s in unitIoo,
            Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s :=
          setIntegral_mono_set hint2 (ae_of_all _ hnn2) (Filter.Eventually.of_forall hsub_x)
      _ = wdcB := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₂_sub]
          rfl
  have hcB : wdcC * wdcB = wdcA := div_mul_cancel₀ wdcA wdcB_pos.ne'
  have hc2 : wdcC * ∫ s in Set.Ioo x 1,
      Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun t : ℝ => t ^ (-((1 / 2 : ℝ) / 2))) s ≤ wdcA := by
    rw [← hcB]; exact mul_le_mul_of_nonneg_left hle2 wdcC_nonneg
  rw [abs_le]
  constructor <;> linarith [wdcA_le, mul_nonneg wdcC_nonneg hnonneg2]

private lemma wdcWitness_diff_eq :
    wdcWitness.rep (26 / 100) - wdcWitness.rep (1 / 4) = wdcA := by
  have hI₁_sub : Set.Ioo (1 / 4 : ℝ) (26 / 100) ⊆ unitIoo :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdisj : Disjoint (Set.Ioo (1 / 4 : ℝ) (26 / 100)) (Set.Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, hs2.1]
  rw [wdcWitness.rep_sub_eq_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hI₁_sub wdcWitness_wDeriv_ae,
    ae_restrict_mem measurableSet_Ioo] with s hs hsI₁
  have hsI₂ : s ∉ Set.Ioo (1 / 2 : ℝ) 1 := Set.disjoint_left.mp hdisj hsI₁
  rw [hs, rpow_mul_wdcGFun_eq, Set.indicator_of_mem hsI₁, Set.indicator_of_notMem hsI₂]
  ring

/-- Counterexample in the weakly degenerate case (`α = 1/2`, `a = 1/4`) showing that the literal
constant `max{(1-a)^{-1/2}, (1-a)^{1/2}/a^{\alpha/2}}` is strictly exceeded by the `1/2`-Hölder
seminorm (and hence by the full `C^{0,1/2}([a, 1])` norm). -/
theorem lemma_ineq_holder_literal_false_wdc :
    ∃ u : WeightedH1 (1 / 2),
      max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
          (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) / 2)) * ‖u‖ <
        (nnHolderNorm (1 / 2 : ℝ≥0)
          (toHolderSpace (1 / 2) (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num)
            (by norm_num) u : Set.Icc (1 / 4 : ℝ) 1 → ℝ) : ℝ) ∧
      max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
          (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) / 2)) * ‖u‖ <
        ‖toHolderSpace (1 / 2) (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num)
          (by norm_num) u‖ := by
  refine ⟨wdcWitness, ?_⟩
  have hval_sq : ‖wdcWitness.val‖ ^ 2 ≤ (4 / 100 : ℝ) ^ 2 :=
    val_norm_sq_le_of_rep_bound wdcWitness wdcWitness_rep_bound
  have hu_sq : ‖wdcWitness‖ ^ 2 ≤ 124 / 10000 := by
    rw [WeightedH1.norm_sq_eq]
    linarith [wdcWitness_wDeriv_norm_sq]
  let x₁ : Set.Icc (1 / 4 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let x₂ : Set.Icc (1 / 4 : ℝ) 1 := ⟨26 / 100, by norm_num, by norm_num⟩
  have hsemi_ge : (1 / 10 : ℝ) * (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) ≤
      (nnHolderNorm (1 / 2 : ℝ≥0)
        (toHolderSpace (1 / 2) (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num)
          (by norm_num) wdcWitness : Set.Icc (1 / 4 : ℝ) 1 → ℝ) : ℝ) := by
    have hge := nnHolderNorm_ge_of_pair (α := 1 / 2) (a := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) wdcWitness (x₁ := x₁) (x₂ := x₂)
      (by intro h; have := congr_arg Subtype.val h; norm_num at this)
    refine le_trans ?_ hge
    have hd : Real.sqrt |(x₂ : ℝ) - (x₁ : ℝ)| = 1 / 10 := by
      have : |(x₂ : ℝ) - (x₁ : ℝ)| = (1 / 10 : ℝ) ^ 2 := by norm_num [x₁, x₂]
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hd, show wdcWitness.rep x₂ - wdcWitness.rep x₁ = wdcA from wdcWitness_diff_eq,
      abs_of_nonneg wdcA_nonneg, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [wdcA_ge]
  have hstrict :
      max (1 / Real.sqrt (1 - (1 / 4 : ℝ)))
          (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) / 2)) * ‖wdcWitness‖ <
        (nnHolderNorm (1 / 2 : ℝ≥0)
          (toHolderSpace (1 / 2) (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num)
            (by norm_num) wdcWitness : Set.Icc (1 / 4 : ℝ) 1 → ℝ) : ℝ) := by
    rw [paper_const_wdc_eq]
    have hrpow_sq : ((26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2))) ^ 2 = 10 / Real.sqrt 26 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 26 / 100)]
      have hexp : (-((1 / 2 : ℝ) / 2)) * (2 : ℕ) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), inv_div]
    have hrhs_sq : ((1 / 10 : ℝ) * (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2))) ^ 2 =
        1 / (10 * Real.sqrt 26) := by
      rw [mul_pow, hrpow_sq]
      ring
    have hlt_sq : (Real.sqrt (3 / 2) * ‖wdcWitness‖) ^ 2 <
        ((1 / 10 : ℝ) * (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2))) ^ 2 := by
      rw [hrhs_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : (3 / 2 : ℝ) * ‖wdcWitness‖ ^ 2 ≤ 186 / 10000 := by linarith
      have h2 : (186 / 10000 : ℝ) < 1 / (10 * Real.sqrt 26) := by
        rw [lt_div_iff₀ (by positivity)]
        have hsq : ((186 / 10000 : ℝ) * (10 * Real.sqrt 26)) ^ 2 < (1 : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [show (0 : ℝ) ≤ (186 / 10000 : ℝ) * (10 * Real.sqrt 26) by positivity]
      linarith
    have hlt : Real.sqrt (3 / 2) * ‖wdcWitness‖ <
        (1 / 10 : ℝ) * (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (3 / 2)) (norm_nonneg wdcWitness),
        show (0 : ℝ) < (1 / 10 : ℝ) * (26 / 100 : ℝ) ^ (-((1 / 2 : ℝ) / 2)) by positivity]
    exact lt_of_lt_of_le hlt hsemi_ge
  refine ⟨hstrict, lt_of_lt_of_le hstrict ?_⟩
  have hle := TauCeti.HolderSpace.nnHolderNorm_le
    (toHolderSpace (1 / 2) (by norm_num) (by norm_num) (a := 1 / 4) (by norm_num) (by norm_num)
      wdcWitness)
  rwa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] at hle

end Papers.arxiv_2209_02108

end
