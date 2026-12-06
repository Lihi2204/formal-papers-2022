module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Michel Mandjes, Liron
   Ravner, "Input estimation from discrete workload observations in a L\'evy-driven storage
   system", arXiv:2205.09980, https://arxiv.org/abs/2205.09980, DOI:
   https://doi.org/10.1016/j.spl.2024.110250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09980.SmallTimeBounds

import PaperLib.Probability.LevyProcess.SkorokhodDifferential
import PaperLib.Probability.LevyProcess.StorageErgodic

/-!
# Stationary Grid-vs-Poisson Workload Discrepancy Bounds `A(Δ)` and `B(Δ)`

Formalizes the stationary two-time marginal reduction and grid-discrepancy estimates of Section 5
(`\ref{sec:clt}`) of Nieman, Mandjes, and Ravner:
- Measurable Skorokhod representation of workload functionals on past and future Lévy increments.
- Stationary two-time marginal identity `integral_stationary_pair_workload`.
- Stationary exponential grid-discrepancy bound `A(Δ) = O(Δ)`
  (`integral_abs_exp_neg_gridWorkload_sub_poissonWorkload_le`).
- Stationary emptiness grid-discrepancy bound `B(Δ) = O(Δ^{1 - ε})`
  (`integral_abs_ind_zero_gridWorkload_sub_poissonWorkload_le`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_09980

/-! ### Stationary Two-Time Workload Marginal -/

section StationaryPairLaw

private theorem bdd_Icc_cadlag {f : ℝ → ℝ} (hf : IsCadlag (fun r : ℝ≥0 ↦ f (r : ℝ))) {t : ℝ}
    (ht : 0 ≤ t) : BddAbove (f '' Icc 0 t) ∧ BddBelow (f '' Icc 0 t) := by
  have hbd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun r : ℝ≥0 ↦ f (r : ℝ)) '' Icc 0 ⟨t, ht⟩ = f '' Icc 0 t from ext fun _ ↦
    ⟨fun ⟨r, ⟨_, h⟩, hr⟩ ↦ ⟨r, ⟨r.2, h⟩, hr⟩,
     fun ⟨r, ⟨h0, h⟩, hr⟩ ↦ ⟨⟨r, h0⟩, ⟨bot_le, h⟩, hr⟩⟩] at hbd
  exact ⟨hbd.bddAbove, hbd.bddBelow⟩

private theorem neg_sInf_sub_eq_sSup (f : ℝ → ℝ) (t : ℝ) :
    -sInf ((fun s ↦ f s - s) '' Icc 0 t) = sSup ((fun s ↦ s - f s) '' Icc 0 t) := by
  rw [← Real.sSup_neg]; congr 1; ext v; simp only [mem_image, Set.mem_neg]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩⟩

private theorem cadlag_sSup_Icc_eq_iSup_dense {u : ℝ} (hu : 0 ≤ u) :
    ∃ d : ℕ → ℝ, (∀ n : ℕ, d n ∈ Icc 0 u) ∧ ∀ {f : ℝ → ℝ},
      IsCadlag (fun r : ℝ≥0 ↦ f (r : ℝ)) → 0 ≤ sSup (f '' Icc 0 u) →
      sSup (f '' Icc 0 u) = sSup (range fun n ↦ max 0 (f (d n))) := by
  let D : Set ℝ := (range ((↑) : ℚ → ℝ) ∩ Icc (0 : ℝ) u) ∪ {u}
  have hDsub : D ⊆ Icc 0 u :=
    union_subset inter_subset_right (singleton_subset_iff.mpr ⟨hu, le_rfl⟩)
  obtain ⟨d, hd⟩ := (((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left).union
    (countable_singleton u)).exists_eq_range ⟨u, Or.inr rfl⟩
  have hd_eq : D = range d := hd
  have hd_mem (n : ℕ) : d n ∈ Icc 0 u := hDsub (hd_eq ▸ ⟨n, rfl⟩)
  refine ⟨d, hd_mem, fun {f} hf hf0 ↦ ?_⟩
  have hbdd := (bdd_Icc_cadlag hf hu).1
  have hIm : sSup (f '' Icc 0 u) = sSup (range fun n ↦ f (d n)) := by
    rw [show (range fun n ↦ f (d n)) = f '' D from by rw [hd_eq, ← Set.range_comp]; rfl]
    refine le_antisymm (csSup_le ⟨f u, ⟨u, ⟨hu, le_rfl⟩, rfl⟩⟩ ?_)
      (csSup_le_csSup hbdd ⟨f u, u, Or.inr rfl, rfl⟩ (image_mono hDsub))
    rintro _ ⟨r, ⟨hr0, hru⟩, rfl⟩
    rcases eq_or_lt_of_le hru with rfl | hlt
    · exact le_csSup (hbdd.mono (image_mono hDsub)) ⟨r, Or.inr rfl, rfl⟩
    · by_contra! hgt
      have hrc : ContinuousWithinAt f (Ici r) r := by
        have hrc0 : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici r.toNNReal) r.toNNReal :=
          Ioi_union_left (a := r.toNNReal) ▸ continuousWithinAt_union.mpr
            ⟨hf.isRightContinuous r.toNNReal, continuousWithinAt_singleton⟩
        simpa [ContinuousWithinAt, Real.coe_toNNReal r hr0] using (hrc0.tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto r).mono_left
            nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ (hs : r ≤ _) ↦
              Real.toNNReal_le_toNNReal hs⟩)).congr' (eventually_nhdsWithin_of_forall
          fun s (hs : r ≤ s) ↦ by
            change f (s.toNNReal : ℝ) = f s; rw [Real.coe_toNNReal s (hr0.trans hs)])
      obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hrc.mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hgt))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (show r < r + δ by linarith))
      exact not_lt_of_ge (le_csSup (hbdd.mono (image_mono hDsub)) ⟨(q : ℝ),
        Or.inl ⟨mem_range_self q, ⟨hr0.trans hq1.le, hq2.le.trans (min_le_left _ _)⟩⟩, rfl⟩)
        (hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
                   linarith [lt_of_lt_of_le hq2 (min_le_right _ _)], hq1⟩)
  have hbdR : BddAbove (range fun n ↦ max 0 (f (d n))) := ⟨sSup (f '' Icc 0 u), by
    rintro _ ⟨n, rfl⟩; exact max_le hf0 (le_csSup hbdd ⟨d n, hd_mem n, rfl⟩)⟩
  refine le_antisymm ?_ (csSup_le ⟨max 0 (f (d 0)), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦
    hn ▸ max_le hf0 (le_csSup hbdd ⟨d n, hd_mem n, rfl⟩))
  rw [hIm]; exact csSup_le ⟨f (d 0), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦
    hn ▸ (le_max_right 0 _).trans (le_csSup hbdR ⟨n, rfl⟩)

private theorem measurable_workload_eval_le {t : ℝ} (ht : 0 ≤ t) :
    ∃ fX : ℝ × (Set.Iic (⟨t, ht⟩ : ℝ≥0) → ℝ) → ℝ, Measurable fX ∧
      ∀ {Ω : Type*} (x : ℝ) {K : ℝ → Ω → ℝ},
        (∀ ω, IsCadlag (fun r : ℝ≥0 ↦ K r ω)) → (∀ ω, K 0 ω = 0) →
        ∀ ω, fX (x, fun u ↦ K u.1 ω) = ProbabilityTheory.storageWorkload (max x 0) K t ω := by
  let t' : ℝ≥0 := ⟨t, ht⟩
  obtain ⟨dt, hdt_mem, hdt⟩ := cadlag_sSup_Icc_eq_iSup_dense ht
  let idx (n : ℕ) : Set.Iic t' := ⟨⟨dt n, (hdt_mem n).1⟩, (hdt_mem n).2⟩
  let idxT : Set.Iic t' := ⟨t', le_rfl⟩
  let fX (q : ℝ × (Set.Iic t' → ℝ)) : ℝ :=
    max (max q.1 0 + (q.2 idxT - t)) ((q.2 idxT - t) +
      (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - q.2 (idx n)))).toReal)
  have hm : Measurable fX := by
    have h1 : Measurable fun q : ℝ × (Set.Iic t' → ℝ) ↦ max q.1 0 :=
      measurable_fst.max measurable_const
    have h2 : Measurable fun q : ℝ × (Set.Iic t' → ℝ) ↦ q.2 idxT - t :=
      ((measurable_pi_apply idxT).comp measurable_snd).sub measurable_const
    have h3 : Measurable fun q : ℝ × (Set.Iic t' → ℝ) ↦
        (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - q.2 (idx n)))).toReal :=
      (Measurable.iSup fun n : ℕ ↦ ENNReal.measurable_ofReal.comp
        (measurable_const.max (measurable_const.sub
          ((measurable_pi_apply (idx n)).comp measurable_snd)))).ennreal_toReal
    exact (h1.add h2).max (h2.add h3)
  refine ⟨fX, hm, fun {Ω} x K hKcad hK0 ω ↦ ?_⟩
  have hcad := NNReal.continuous_coe.isCadlag.sub (hKcad ω)
  have hS0 : 0 ≤ sSup ((fun r ↦ r - K r ω) '' Icc 0 t) :=
    le_csSup (bdd_Icc_cadlag hcad ht).1 ⟨0, ⟨le_rfl, ht⟩, by simp [hK0 ω]⟩
  have hbd : BddAbove (range fun n ↦ max 0 (dt n - K (dt n) ω)) :=
    ⟨sSup ((fun r ↦ r - K r ω) '' Icc 0 t), by
      rintro _ ⟨n, rfl⟩
      exact max_le hS0 (le_csSup (bdd_Icc_cadlag hcad ht).1 ⟨dt n, hdt_mem n, rfl⟩)⟩
  have hnt : (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - K (dt n) ω))) ≠ ⊤ := ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨n, rfl⟩))
  have heq : (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - K (dt n) ω))).toReal =
      sSup (range fun n ↦ max 0 (dt n - K (dt n) ω)) := le_antisymm
    (ENNReal.toReal_le_of_le_ofReal (le_csSup_of_le hbd ⟨0, rfl⟩ (le_max_left _ _))
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨n, rfl⟩)))
    (csSup_le ⟨max 0 (dt 0 - K (dt 0) ω), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦ hn ▸
      (ENNReal.ofReal_le_iff_le_toReal hnt).mp
        (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (max 0 (dt m - K (dt m) ω))) n))
  change max (max x 0 + (K t ω - t)) ((K t ω - t) +
    (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - K (dt n) ω))).toReal) =
    ProbabilityTheory.storageWorkload (max x 0) K t ω
  rw [heq, ← hdt hcad hS0, ProbabilityTheory.storageWorkload_apply,
    ProbabilityTheory.skorokhodReflect_eq_max_sub_sInf, sub_eq_add_neg (K t ω - t),
    neg_sInf_sub_eq_sSup]

private theorem measurable_future_workload_eval {s : ℝ} (hs : 0 ≤ s) :
    ∃ Φ : ℝ × (ℝ≥0 → ℝ) → ℝ, Measurable Φ ∧
      ∀ {Ω : Type*} (x : ℝ) {K : ℝ → Ω → ℝ},
        (∀ ω, IsCadlag (fun r : ℝ≥0 ↦ K r ω)) → (∀ ω, K 0 ω = 0) →
        ∀ ω, Φ (x, fun r : ℝ≥0 ↦ K r ω) = ProbabilityTheory.storageWorkload (max x 0) K s ω := by
  obtain ⟨fX, hfXm, hfXeq⟩ := measurable_workload_eval_le hs
  let res : ℝ × (ℝ≥0 → ℝ) → ℝ × (Set.Iic (⟨s, hs⟩ : ℝ≥0) → ℝ) :=
    fun q ↦ (q.1, fun u ↦ q.2 u.1)
  have hrm : Measurable res :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1).comp measurable_snd)
  exact ⟨fX ∘ res, hfXm.comp hrm, fun x K hKc hK0 ω ↦ hfXeq x hKc hK0 ω⟩

private theorem map_shift_increments_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J) {t : ℝ} (ht : 0 ≤ t) :
    P.map (fun ω (r : ℝ≥0) ↦ J (t + r) ω - J t ω) = P.map (fun ω (r : ℝ≥0) ↦ J r ω) := by
  have := hJ.isProbabilityMeasure
  let Z : Ω → ℝ≥0 → ℝ := fun ω r ↦ J (t + r) ω - J t ω
  let Jp : Ω → ℝ≥0 → ℝ := fun ω r ↦ J r ω
  have hZm : Measurable Z :=
    measurable_pi_iff.mpr fun r ↦
      (hJ.measurable_eval (add_nonneg ht r.2)).sub (hJ.measurable_eval ht)
  have hJm : Measurable Jp := measurable_pi_iff.mpr fun r ↦ hJ.measurable_eval r.2
  have hI (I : Finset ℝ≥0) : (P.map Z).map I.restrict = (P.map Jp).map I.restrict := by
    have hrm : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
    rw [Measure.map_map hrm hZm, Measure.map_map hrm hJm]
    exact (hJ.identDistrib_shift_fin ht I).map_eq
  have : ∀ I : Finset ℝ≥0, IsFiniteMeasure ((P.map Z).map I.restrict) := fun _ ↦ inferInstance
  exact IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 ↦ (P.map Z).map I.restrict)
    (fun _ ↦ rfl) (fun I ↦ (hI I).symm)

private theorem measurable_storageWorkload_fst_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun q : ℝ × Ω ↦ ProbabilityTheory.storageWorkload (max q.1 0) J s q.2) := by
  rw [show (fun q : ℝ × Ω ↦ ProbabilityTheory.storageWorkload (max q.1 0) J s q.2) =
      fun q ↦ ProbabilityTheory.storageWorkload (max q.1 0) J (max s 0) q.2 from
    funext fun q ↦ by simp [max_eq_left hs]]
  exact hJ.measurable_storageWorkload_uncurry.comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := s))))

private theorem measurable_workload_fst_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun q : ℝ × Ω ↦ workload q.1 J s q.2) := by
  rw [show (fun q : ℝ × Ω ↦ workload q.1 J s q.2) =
      fun q ↦ workload q.1 J (max s 0) q.2 from funext fun q ↦ by simp [max_eq_left hs]]
  exact (measurable_workload_uncurry hJ).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := s))))

private theorem integral_stationary_pair_workload {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {Ψ : ℝ × ℝ → ℝ} (hΨ_m : Measurable Ψ)
    {M : ℝ} (hΨ_bd : ∀ a b, |Ψ (a, b)| ≤ M) :
    ∫ q : ℝ × Ω, Ψ (workload q.1 J t q.2, workload q.1 J (t + s) q.2)
        ∂((ProbabilityTheory.stationaryStorageLaw P J).prod P) =
      ∫ x, ∫ ω, Ψ (max x 0, workload x J s ω) ∂P
        ∂(ProbabilityTheory.stationaryStorageLaw P J) := by
  let stat := ProbabilityTheory.stationaryStorageLaw P J
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  obtain ⟨Φ, hΦ_m, hΦ_eq⟩ := measurable_future_workload_eval hs
  obtain ⟨fX, hfX_m, hfX_eq⟩ := measurable_workload_eval_le ht
  let Z : Ω → ℝ≥0 → ℝ := fun ω r ↦ J (t + r) ω - J t ω
  let Jp : Ω → ℝ≥0 → ℝ := fun ω r ↦ J r ω
  have hZm : Measurable Z :=
    measurable_pi_iff.mpr fun r ↦ (h.isLevyProcess.measurable_eval (add_nonneg ht r.2)).sub
      (h.isLevyProcess.measurable_eval ht)
  have hJm : Measurable Jp := measurable_pi_iff.mpr fun r ↦ h.isLevyProcess.measurable_eval r.2
  let F : ℝ → ℝ := fun w ↦ ∫ ω', Ψ (max w 0, ProbabilityTheory.storageWorkload (max w 0) J s ω') ∂P
  have hF_m : Measurable F := by
    let G : ℝ × Ω → ℝ :=
      fun p ↦ Ψ (max p.1 0, ProbabilityTheory.storageWorkload (max p.1 0) J s p.2)
    have hGm : Measurable G := hΨ_m.comp ((measurable_fst.max measurable_const).prodMk
      (measurable_storageWorkload_fst_snd h.isLevyProcess hs))
    exact hGm.stronglyMeasurable.integral_prod_right.measurable
  have hF_bd (w : ℝ) : |F w| ≤ M := by
    calc |∫ ω', Ψ (max w 0, ProbabilityTheory.storageWorkload (max w 0) J s ω') ∂P|
        ≤ ∫ ω', |Ψ (max w 0, ProbabilityTheory.storageWorkload (max w 0) J s ω')| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω', M ∂P := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const M) (ae_of_all _ fun _ ↦ hΨ_bd _ _)
      _ = M := by simp
  have hstat_nn : ∀ᵐ x ∂stat, 0 ≤ x := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
      (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
  have hstep (x : ℝ) :
      ∫ ω, Ψ (ProbabilityTheory.storageWorkload (max x 0) J t ω,
          ProbabilityTheory.storageWorkload (max x 0) J (t + s) ω) ∂P =
        ∫ ω, F (ProbabilityTheory.storageWorkload (max x 0) J t ω) ∂P := by
    let Wx : Ω → ℝ := fun ω ↦ ProbabilityTheory.storageWorkload (max x 0) J t ω
    have hWx_m : Measurable Wx := h.isLevyProcess.measurable_storageWorkload (max x 0) ht
    have hind : ProbabilityTheory.IndepFun Wx Z P := by
      rw [show Wx = (fun g : Set.Iic (⟨t, ht⟩ : ℝ≥0) → ℝ ↦ fX (x, g)) ∘
          (fun ω u ↦ J u.1 ω) from funext fun ω ↦
        (hfX_eq x h.isLevyProcess.isCadlag h.isLevyProcess.zero_apply ω).symm]
      exact (h.isLevyProcess.indepFun_past_future_increments ht).symm.comp
        (hfX_m.comp measurable_prodMk_left) measurable_id
    have hmap : P.map (fun ω ↦ (Wx ω, Z ω)) = (P.map Wx).prod (P.map Jp) := by
      rw [hind.map_prod_eq_prod_map_map hWx_m.aemeasurable hZm.aemeasurable,
        map_shift_increments_eq h.isLevyProcess ht]
    let H : ℝ × (ℝ≥0 → ℝ) → ℝ := fun pair ↦ Ψ (pair.1, Φ pair)
    have hHm : Measurable H := hΨ_m.comp (measurable_fst.prodMk hΦ_m)
    have hHint : Integrable H ((P.map Wx).prod (P.map Jp)) :=
      Integrable.of_bound hHm.aestronglyMeasurable M
        (ae_of_all _ fun pair ↦ by simpa [Real.norm_eq_abs] using hΨ_bd _ _)
    have hLHS : ∫ ω, Ψ (Wx ω, ProbabilityTheory.storageWorkload (max x 0) J (t + s) ω) ∂P =
        ∫ pair, H pair ∂((P.map Wx).prod (P.map Jp)) := by
      have hadd (ω : Ω) : ProbabilityTheory.storageWorkload (max x 0) J (t + s) ω =
          Φ (Wx ω, Z ω) := by
        have hZsh := hΦ_eq (K := fun u ω' ↦ J (t + u) ω' - J t ω') (Wx ω)
          (h.isLevyProcess.isLevyProcess_shift ht).isCadlag
          (h.isLevyProcess.isLevyProcess_shift ht).zero_apply ω
        have hnn := ProbabilityTheory.storageWorkload_nonneg (x := max x 0)
          (h.isLevyProcess.isCadlag ω) ht
        change _ = Φ (Wx ω, fun r : ℝ≥0 ↦ J (t + r) ω - J t ω)
        rw [hZsh, max_eq_left hnn,
          ProbabilityTheory.storageWorkload_add (x := max x 0) ht hs (h.isLevyProcess.isCadlag ω),
          ← ProbabilityTheory.storageWorkload_apply
            (ProbabilityTheory.storageWorkload (max x 0) J t ω)
            (fun u ω' ↦ J (t + u) ω' - J t ω') s ω]
      simp_rw [hadd]
      rw [← hmap, integral_map (hWx_m.prodMk hZm).aemeasurable hHm.aestronglyMeasurable]
    have hRHS : ∫ pair, H pair ∂((P.map Wx).prod (P.map Jp)) =
        ∫ ω, F (Wx ω) ∂P := by
      rw [integral_prod _ hHint]
      have hinner (w : ℝ) :
          ∫ f, H (w, f) ∂(P.map Jp) =
            ∫ ω', Ψ (w, ProbabilityTheory.storageWorkload (max w 0) J s ω') ∂P := by
        change ∫ f, (H ∘ Prod.mk w) f ∂(P.map Jp) = _
        rw [integral_map hJm.aemeasurable (hHm.comp measurable_prodMk_left).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
        dsimp only [Function.comp_def, H, Jp]
        rw [hΦ_eq w h.isLevyProcess.isCadlag h.isLevyProcess.zero_apply ω']
      have hW_nn : ∀ᵐ w ∂(P.map Wx), 0 ≤ w :=
        (ae_map_iff hWx_m.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun ω ↦
          ProbabilityTheory.storageWorkload_nonneg (h.isLevyProcess.isCadlag ω) ht)
      have hmap_F : ∫ w, ∫ f, H (w, f) ∂(P.map Jp) ∂(P.map Wx) = ∫ w, F w ∂(P.map Wx) := by
        simp_rw [hinner]
        refine integral_congr_ae (hW_nn.mono fun w hw ↦ ?_)
        dsimp only [F]
        rw [max_eq_left hw]
      rw [hmap_F, integral_map hWx_m.aemeasurable hF_m.aestronglyMeasurable]
    exact hLHS.trans hRHS
  have hLHS_m :
      Measurable (fun q : ℝ × Ω ↦ Ψ (workload q.1 J t q.2, workload q.1 J (t + s) q.2)) :=
    hΨ_m.comp ((measurable_workload_fst_snd h.isLevyProcess ht).prodMk
      (measurable_workload_fst_snd h.isLevyProcess (add_nonneg ht hs)))
  have hLHS_int : Integrable (fun q : ℝ × Ω ↦
      Ψ (workload q.1 J t q.2, workload q.1 J (t + s) q.2)) (stat.prod P) :=
    Integrable.of_bound hLHS_m.aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hΨ_bd _ _)
  have hFW_m :
      Measurable (fun q : ℝ × Ω ↦ F (ProbabilityTheory.storageWorkload (max q.1 0) J t q.2)) :=
    hF_m.comp (measurable_storageWorkload_fst_snd h.isLevyProcess ht)
  have hFW_int : Integrable (fun q : ℝ × Ω ↦
      F (ProbabilityTheory.storageWorkload (max q.1 0) J t q.2)) (stat.prod P) :=
    Integrable.of_bound hFW_m.aestronglyMeasurable M
      (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hF_bd _)
  have hq_eq : ∀ᵐ q : ℝ × Ω ∂(stat.prod P),
      Ψ (workload q.1 J t q.2, workload q.1 J (t + s) q.2) =
        Ψ (ProbabilityTheory.storageWorkload (max q.1 0) J t q.2,
          ProbabilityTheory.storageWorkload (max q.1 0) J (t + s) q.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hstat_nn).mono fun q hq ↦ by
      simp only [workload_apply, max_eq_left hq]
  have hcongr_lhs : ∫ q : ℝ × Ω, Ψ (workload q.1 J t q.2, workload q.1 J (t + s) q.2)
      ∂(stat.prod P) =
      ∫ q : ℝ × Ω, Ψ (ProbabilityTheory.storageWorkload (max q.1 0) J t q.2,
        ProbabilityTheory.storageWorkload (max q.1 0) J (t + s) q.2) ∂(stat.prod P) :=
    integral_congr_ae hq_eq
  have hS_int : Integrable (fun q : ℝ × Ω ↦
      Ψ (ProbabilityTheory.storageWorkload (max q.1 0) J t q.2,
        ProbabilityTheory.storageWorkload (max q.1 0) J (t + s) q.2)) (stat.prod P) :=
    hLHS_int.congr hq_eq
  rw [hcongr_lhs, integral_prod _ hS_int]
  simp_rw [hstep]
  rw [← integral_prod _ hFW_int]
  have hW_tot_m := measurable_storageWorkload_fst_snd h.isLevyProcess ht
  rw [← integral_map hW_tot_m.aemeasurable hF_m.aestronglyMeasurable,
    h.map_storageWorkload_stationaryStorageLaw_eq hmean hlt ht]
  refine integral_congr_ae (hstat_nn.mono fun x hx ↦ ?_)
  dsimp only [F]
  rw [max_eq_left hx]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [workload_apply]

end StationaryPairLaw

/-! ### Stationary Grid-vs-Poisson Discrepancy Bounds `A(Δ)` and `B(Δ)` -/

section StationaryPairDiscrepancy

private theorem integral_stationary_pair_symmetric_le {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hv₀_law : ProbabilityTheory.HasLaw v₀ (ProbabilityTheory.stationaryStorageLaw P J) P₀)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) {Ψ : ℝ × ℝ → ℝ} (hΨ_m : Measurable Ψ)
    (hΨ_symm : ∀ a b, Ψ (a, b) = Ψ (b, a)) {M : ℝ} (hΨ_bd : ∀ a b, |Ψ (a, b)| ≤ M)
    {Δ B_err : ℝ} (hΔ : 0 < Δ)
    (hB_err : ∀ {s : ℝ}, 0 ≤ s → s ≤ Δ / 2 →
      ∫ x, ∫ ω, Ψ (max x 0, workload x J s ω) ∂P ∂(ProbabilityTheory.stationaryStorageLaw P J) ≤
        B_err)
    (i : ℕ) :
    ∫ p, Ψ (gridWorkload v₀ J T Δ i p, poissonWorkload v₀ J T i p)
        ∂((P₀.prod P).prod P_T) ≤ B_err := by
  let stat := ProbabilityTheory.stationaryStorageLaw P J
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  let f : ((Ω₀ × Ω) × ΩT) → ℝ :=
    fun p ↦ Ψ (gridWorkload v₀ J T Δ i p, poissonWorkload v₀ J T i p)
  have hf_m : Measurable f :=
    hΨ_m.comp ((measurable_gridWorkload h.isLevyProcess hv₀_m hT_m Δ i).prodMk
      (measurable_poissonWorkload h.isLevyProcess hv₀_m hT_m i))
  have hf_int : Integrable f ((P₀.prod P).prod P_T) :=
    Integrable.of_bound hf_m.aestronglyMeasurable M
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hΨ_bd _ _)
  rw [show ∫ p, Ψ (gridWorkload v₀ J T Δ i p, poissonWorkload v₀ J T i p)
      ∂((P₀.prod P).prod P_T) = ∫ p, f p ∂((P₀.prod P).prod P_T) from rfl,
    integral_prod_symm f hf_int]
  refine (integral_mono hf_int.integral_prod_right (integrable_const B_err) fun ωT ↦ ?_).trans_eq
    (by simp)
  let t₁ : ℝ := roundedProbeTime Δ (probeTime T i ωT)
  let t₂ : ℝ := probeTime T i ωT
  have ht₁ : 0 ≤ t₁ := roundedProbeTime_nonneg Δ (probeTime_nonneg T i ωT)
  have ht₂ : 0 ≤ t₂ := probeTime_nonneg T i ωT
  let u : ℝ := min t₁ t₂
  let s : ℝ := |t₁ - t₂|
  have hu : 0 ≤ u := le_min ht₁ ht₂
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs_le : s ≤ Δ / 2 := abs_roundedProbeTime_sub_le hΔ ht₂
  let g : ℝ × Ω → ℝ := fun q ↦ Ψ (workload q.1 J u q.2, workload q.1 J (u + s) q.2)
  have hg_m : Measurable g :=
    hΨ_m.comp ((measurable_workload_fst_snd h.isLevyProcess hu).prodMk
      (measurable_workload_fst_snd h.isLevyProcess (add_nonneg hu hs0)))
  have hsymm_eq (q : Ω₀ × Ω) :
      f (q, ωT) = g (Prod.map v₀ id q) := by
    dsimp only [f, g, Prod.map]
    rw [gridWorkload_apply, poissonWorkload_apply]
    change Ψ (workload (v₀ q.1) J t₁ q.2, workload (v₀ q.1) J t₂ q.2) =
      Ψ (workload (v₀ q.1) J u q.2, workload (v₀ q.1) J (u + s) q.2)
    rcases le_total t₁ t₂ with hle | hlt_swap
    · have hu_eq : u = t₁ := min_eq_left hle
      have hus_eq : u + s = t₂ := by
        dsimp only [u, s]; rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      rw [hus_eq, hu_eq]
    · have hu_eq : u = t₂ := min_eq_right hlt_swap
      have hus_eq : u + s = t₁ := by
        dsimp only [u, s]; rw [min_eq_right hlt_swap, abs_of_nonneg (sub_nonneg.mpr hlt_swap)]; ring
      rw [hus_eq, hu_eq, hΨ_symm]
  have hmap : (P₀.prod P).map (Prod.map v₀ id) = stat.prod P := by
    rw [← Measure.map_prod_map P₀ P hv₀_m measurable_id, Measure.map_id, hv₀_law.map_eq]
  have hinner : ∫ q : Ω₀ × Ω, f (q, ωT) ∂(P₀.prod P) = ∫ q : ℝ × Ω, g q ∂(stat.prod P) := by
    simp_rw [hsymm_eq]
    rw [← hmap, integral_map (hv₀_m.prodMap measurable_id).aemeasurable hg_m.aestronglyMeasurable]
  rw [hinner, integral_stationary_pair_workload h hmean hlt hu hs0 hΨ_m hΨ_bd]
  exact hB_err hs0 hs_le

/-- Stationary exponential grid-discrepancy bound `A(Δ)`: under `v₀ ~ stationaryStorageLaw P J`,
`E|exp (-α V_i^Δ) - exp (-α V_i)| ≤ (α + ∫_{y > 0} (1 - exp (-α y)) dQ) * (Δ / 2)`. -/
theorem integral_abs_exp_neg_gridWorkload_sub_poissonWorkload_le {Ω₀ Ω ΩT : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT}
    [IsProbabilityMeasure P_T] {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hv₀_law : ProbabilityTheory.HasLaw v₀ (ProbabilityTheory.stationaryStorageLaw P J) P₀)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) {Δ α : ℝ} (hΔ : 0 < Δ) (hα : 0 ≤ α)
    (i : ℕ) :
    ∫ p, |Real.exp (-α * gridWorkload v₀ J T Δ i p) -
        Real.exp (-α * poissonWorkload v₀ J T i p)| ∂((P₀.prod P).prod P_T) ≤
      (α + ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q) * (Δ / 2) := by
  let stat := ProbabilityTheory.stationaryStorageLaw P J
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  let Ψ : ℝ × ℝ → ℝ := fun q ↦ |Real.exp (-α * max q.1 0) - Real.exp (-α * max q.2 0)|
  have hΨ_m : Measurable Ψ := continuous_abs.measurable.comp
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_fst.max measurable_const))).sub
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_snd.max measurable_const))))
  have hΨ_symm (a b : ℝ) : Ψ (a, b) = Ψ (b, a) := abs_sub_comm _ _
  have hΨ_bd (a b : ℝ) : |Ψ (a, b)| ≤ 1 := by
    dsimp only [Ψ]; rw [abs_abs]
    have h1 : Real.exp (-α * max a 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (le_max_right _ _))
    have h2 : Real.exp (-α * max b 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (le_max_right _ _))
    exact abs_le.mpr
      ⟨by linarith [Real.exp_pos (-α * max a 0)], by linarith [Real.exp_pos (-α * max b 0)]⟩
  have hQ_nn : 0 ≤ ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hy.le]))
  have hstat_nn : ∀ᵐ x ∂stat, 0 ≤ x := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
      (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
  have hB_err : ∀ {s : ℝ}, 0 ≤ s → s ≤ Δ / 2 →
      ∫ x, ∫ ω, Ψ (max x 0, workload x J s ω) ∂P ∂stat ≤
        (α + ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q) * (Δ / 2) := by
    intro s hs hs_le
    let F_s : ℝ → ℝ := fun x ↦ ∫ ω, Ψ (max x 0, workload x J s ω) ∂P
    have hG_m : Measurable (fun q : ℝ × Ω ↦ Ψ (max q.1 0, workload q.1 J s q.2)) :=
      hΨ_m.comp ((measurable_fst.max measurable_const).prodMk
        (measurable_workload_fst_snd h.isLevyProcess hs))
    have hF_m : Measurable F_s := hG_m.stronglyMeasurable.integral_prod_right.measurable
    have hF_bd (x : ℝ) : |F_s x| ≤ 1 := by
      refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
        (ae_of_all _ fun ω ↦ hΨ_bd _ _)).trans_eq (by simp))
    have hF_int : Integrable F_s stat :=
      Integrable.of_bound hF_m.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hF_bd x)
    let bnd : ℝ := (α + ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q) * (Δ / 2)
    refine (integral_mono_ae hF_int (integrable_const bnd) (hstat_nn.mono fun x hx ↦ ?_)).trans_eq
      (by simp [bnd])
    have hcongr : F_s x = ∫ ω, |Real.exp (-α * workload x J s ω) - Real.exp (-α * x)| ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hw_nn : 0 ≤ workload x J s ω := workload_nonneg (h.isLevyProcess.isCadlag ω) hs
      simp only [Ψ, max_eq_left hx, max_eq_left hw_nn, abs_sub_comm]
    rw [hcongr]
    exact (integral_abs_exp_neg_workload_sub_le h hα hx hs).trans
      (mul_le_mul_of_nonneg_left hs_le (add_nonneg hα hQ_nn))
  have hmain := integral_stationary_pair_symmetric_le (P_T := P_T) hv₀_m h hv₀_law hmean hlt hT_m
    hΨ_m hΨ_symm hΨ_bd hΔ hB_err i
  refine (le_of_eq ?_).trans hmain
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hg_nn : 0 ≤ gridWorkload v₀ J T Δ i p :=
    gridWorkload_nonneg v₀ T Δ i (h.isLevyProcess.isCadlag p.1.2)
  have hp_nn : 0 ≤ poissonWorkload v₀ J T i p :=
    poissonWorkload_nonneg v₀ T i (h.isLevyProcess.isCadlag p.1.2)
  simp only [Ψ, max_eq_left hg_nn, max_eq_left hp_nn]

/-- Stationary emptiness grid-discrepancy bound `B(Δ)`: under `v₀ ~ stationaryStorageLaw P J`,
`blumenthalGetoorIndex Q < ε ≤ 1`, and `0 < Δ ≤ 1`,
`E|1_{V_i^Δ = 0} - 1_{V_i = 0}| ≤ (2 * C) * Δ ^ (1 - ε)`. -/
theorem integral_abs_ind_zero_gridWorkload_sub_poissonWorkload_le {Ω₀ Ω ΩT : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT}
    [IsProbabilityMeasure P_T] {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hv₀_law : ProbabilityTheory.HasLaw v₀ (ProbabilityTheory.stationaryStorageLaw P J) P₀)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) {ε : ℝ}
    (hε : ProbabilityTheory.blumenthalGetoorIndex Q < ε) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Δ : ℝ}, 0 < Δ → Δ ≤ 1 → ∀ i : ℕ,
      ∫ p, |(if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) -
          (if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0)| ∂((P₀.prod P).prod P_T) ≤
        C * Δ ^ (1 - ε) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := probReal_storageWorkload_zero_pos_le_rpow h hε hε0 hε1
  refine ⟨2 * C₀, mul_pos two_pos hC₀_pos, fun {Δ} hΔ hΔ1 i ↦ ?_⟩
  let stat := ProbabilityTheory.stationaryStorageLaw P J
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  let Ψ : ℝ × ℝ → ℝ := fun q ↦
    |(if q.1 = 0 then (1 : ℝ) else 0) - (if q.2 = 0 then (1 : ℝ) else 0)|
  have hΨ_m : Measurable Ψ := continuous_abs.measurable.comp
    ((Measurable.ite (measurable_fst (measurableSet_singleton 0))
        measurable_const measurable_const).sub
      (Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
        measurable_const))
  have hΨ_symm (a b : ℝ) : Ψ (a, b) = Ψ (b, a) := abs_sub_comm _ _
  have hΨ_bd (a b : ℝ) : |Ψ (a, b)| ≤ 1 := by
    dsimp only [Ψ]; rw [abs_abs]; split_ifs <;> norm_num
  have hstat_nn : ∀ᵐ x ∂stat, 0 ≤ x := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
      (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
  have hB_err : ∀ {s : ℝ}, 0 ≤ s → s ≤ Δ / 2 →
      ∫ x, ∫ ω, Ψ (max x 0, workload x J s ω) ∂P ∂stat ≤ (2 * C₀) * Δ ^ (1 - ε) := by
    intro s hs hs_le
    let f₁ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    let f₂ : ℝ → ℝ := fun x ↦ ∫ ω, (if workload (max x 0) J s ω = 0 then (1 : ℝ) else 0) ∂P
    let f₃ : ℝ → ℝ := fun x ↦ (if x = 0 then 1 else 0) * P.real {ω | workload 0 J s ω = 0}
    have hf₁_m : Measurable f₁ := Measurable.ite (measurableSet_singleton 0)
      measurable_const measurable_const
    have hf₁_int : Integrable f₁ stat :=
      Integrable.of_bound hf₁_m.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by dsimp [f₁]; split_ifs <;> norm_num)
    have hf₁_val : ∫ x, f₁ x ∂stat = stat.real {0} := by
      rw [← mul_one (stat.real {0}), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator (measurableSet_singleton 0)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [f₁, Set.indicator_apply])
    have hW_m : Measurable
        (fun q : ℝ × Ω ↦ ProbabilityTheory.storageWorkload (max q.1 0) J s q.2) :=
      measurable_storageWorkload_fst_snd h.isLevyProcess hs
    have hInd_m : Measurable (fun q : ℝ × Ω ↦
        if ProbabilityTheory.storageWorkload (max q.1 0) J s q.2 = 0 then (1 : ℝ) else 0) :=
      Measurable.ite (hW_m (measurableSet_singleton 0)) measurable_const measurable_const
    have hInd_int : Integrable (fun q : ℝ × Ω ↦
        if ProbabilityTheory.storageWorkload (max q.1 0) J s q.2 = 0 then (1 : ℝ) else 0)
        (stat.prod P) :=
      Integrable.of_bound hInd_m.aestronglyMeasurable 1
        (ae_of_all _ fun q ↦ by split_ifs <;> norm_num)
    have hf₂_m : Measurable f₂ := by
      have hm : Measurable (fun q : ℝ × Ω ↦
          if workload (max q.1 0) J s q.2 = 0 then (1 : ℝ) else 0) := by
        simpa only [workload_apply] using hInd_m
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    have hf₂_int : Integrable f₂ stat :=
      Integrable.of_bound hf₂_m.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
          (ae_of_all _ fun ω ↦ by dsimp only; split_ifs <;> norm_num)).trans_eq (by simp)))
    have hf₂_val : ∫ x, f₂ x ∂stat = stat.real {0} := by
      have hrew : ∫ x, f₂ x ∂stat = ∫ q : ℝ × Ω,
          (if ProbabilityTheory.storageWorkload (max q.1 0) J s q.2 = 0 then (1 : ℝ) else 0)
          ∂(stat.prod P) := by
        rw [integral_prod _ hInd_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [f₂, workload_apply]
      rw [hrew, ← integral_map hW_m.aemeasurable hf₁_m.aestronglyMeasurable,
        h.map_storageWorkload_stationaryStorageLaw_eq hmean hlt hs]
      exact hf₁_val
    have hf₃_int : Integrable f₃ stat := hf₁_int.mul_const _
    have hf₃_val : ∫ x, f₃ x ∂stat = stat.real {0} * P.real {ω | workload 0 J s ω = 0} := by
      change ∫ x, f₁ x * P.real {ω | workload 0 J s ω = 0} ∂stat = _
      rw [integral_mul_const, hf₁_val]
    have hw_m (x : ℝ) : Measurable (fun ω ↦ workload x J s ω) := by
      rw [show (fun ω ↦ workload x J s ω) = fun ω ↦ workload x J (max s 0) ω from
        funext fun ω ↦ by simp [max_eq_left hs]]
      exact (measurable_workload_uncurry h.isLevyProcess).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hsplit (x : ℝ) (hx : 0 ≤ x) :
        ∫ ω, Ψ (max x 0, workload x J s ω) ∂P = f₁ x + f₂ x - 2 * f₃ x := by
      have hint1 : Integrable (fun _ : Ω ↦ if x = 0 then (1 : ℝ) else 0) P := integrable_const _
      have hm2 : Measurable (fun ω ↦ if workload x J s ω = 0 then (1 : ℝ) else 0) :=
        Measurable.ite ((hw_m x) (measurableSet_singleton 0)) measurable_const measurable_const
      have hint2 : Integrable (fun ω ↦ if workload x J s ω = 0 then (1 : ℝ) else 0) P :=
        Integrable.of_bound hm2.aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
      have hint12 : Integrable (fun ω ↦
          (if x = 0 then (1 : ℝ) else 0) + (if workload x J s ω = 0 then (1 : ℝ) else 0)) P :=
        hint1.add hint2
      have hint3 : Integrable (fun ω ↦
          2 * ((if x = 0 then (1 : ℝ) else 0) * (if workload x J s ω = 0 then (1 : ℝ) else 0))) P :=
        (hint2.const_mul _).const_mul 2
      have hpt (ω : Ω) : Ψ (max x 0, workload x J s ω) =
          ((if x = 0 then (1 : ℝ) else 0) + (if workload x J s ω = 0 then (1 : ℝ) else 0)) -
            2 * ((if x = 0 then (1 : ℝ) else 0) *
              (if workload x J s ω = 0 then (1 : ℝ) else 0)) := by
        dsimp only [Ψ]; rw [max_eq_left hx]
        split_ifs <;> norm_num
      simp_rw [hpt]
      rw [integral_sub hint12 hint3, integral_add hint1 hint2, integral_const,
        probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul]
      have hf₂x : ∫ ω, (if workload x J s ω = 0 then (1 : ℝ) else 0) ∂P = f₂ x := by
        dsimp only [f₂]; rw [max_eq_left hx]
      have hf₃x : (if x = 0 then (1 : ℝ) else 0) *
          ∫ ω, (if workload x J s ω = 0 then (1 : ℝ) else 0) ∂P = f₃ x := by
        dsimp only [f₃]; by_cases hx0 : x = 0
        · subst hx0; simp only [↓reduceIte, one_mul]
          have hm : MeasurableSet {ω | workload 0 J s ω = 0} :=
            (hw_m 0) (measurableSet_singleton 0)
          rw [← mul_one (P.real _), ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Set.indicator_apply])
        · simp [hx0]
      rw [hf₃x, hf₂x]
    have hL_eq : ∫ x, ∫ ω, Ψ (max x 0, workload x J s ω) ∂P ∂stat =
        2 * stat.real {0} * (1 - P.real {ω | workload 0 J s ω = 0}) := by
      have hf₁₂_int : Integrable (fun x ↦ f₁ x + f₂ x) stat := hf₁_int.add hf₂_int
      have hf₃2_int : Integrable (fun x ↦ 2 * f₃ x) stat := hf₃_int.const_mul 2
      rw [integral_congr_ae (hstat_nn.mono hsplit), integral_sub hf₁₂_int hf₃2_int,
        integral_add hf₁_int hf₂_int, integral_const_mul, hf₁_val, hf₂_val, hf₃_val]
      ring
    have hcompl : 1 - P.real {ω | workload 0 J s ω = 0} = P.real {ω | 0 < workload 0 J s ω} := by
      have hm : MeasurableSet {ω | workload 0 J s ω = 0} :=
        (hw_m 0) (measurableSet_singleton 0)
      rw [← probReal_compl_eq_one_sub hm]
      congr 1; ext ω; simp only [mem_compl_iff, mem_ofPred_eq]
      have hnn := workload_nonneg (v₀ := 0) (h.isLevyProcess.isCadlag ω) hs
      exact ⟨fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne), fun hlt0 ↦ hlt0.ne'⟩
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, hs_le.trans (by linarith)⟩
    have hs_pow : s ^ (1 - ε) ≤ Δ ^ (1 - ε) :=
      Real.rpow_le_rpow hs (hs_le.trans (by linarith)) (sub_nonneg.mpr hε1)
    rw [hL_eq, hcompl]
    calc 2 * stat.real {0} * P.real {ω | 0 < workload 0 J s ω}
        ≤ 2 * 1 * P.real {ω | 0 < workload 0 J s ω} := by
          gcongr; exact measureReal_le_one
      _ = 2 * P.real {ω | 0 < workload 0 J s ω} := by ring
      _ ≤ 2 * (C₀ * s ^ (1 - ε)) := mul_le_mul_of_nonneg_left (hC₀ s hs1) zero_le_two
      _ ≤ 2 * (C₀ * Δ ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_pow hC₀_pos.le) zero_le_two
      _ = (2 * C₀) * Δ ^ (1 - ε) := by ring
  exact integral_stationary_pair_symmetric_le (P_T := P_T) hv₀_m h hv₀_law hmean hlt hT_m hΨ_m
    hΨ_symm hΨ_bd hΔ hB_err i

end StationaryPairDiscrepancy

end Papers.arxiv_2205_09980
