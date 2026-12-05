module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinzhuang Yi, Shumon Koga, Bogdan Gavrea,
   Nikolay Atanasov, "Control Synthesis for Stability and Safety by Differential Complementarity
   Problem", arXiv:2210.01978 (v3), https://arxiv.org/abs/2210.01978, DOI:
   https://doi.org/10.1109/LCSYS.2022.3228726. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_01978.Defs
public import Papers.arxiv_2210_01978.LocallyLipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Closed-Form CBF-QP Safety Filter, Equilibria, and Forward Invariance

Formalization of the closed-form CBF-QP feedback controller, its equivalence with the canonical
`Dynamics.affineSafetyFilter` halfspace projection, origin equilibrium via CLF decay and
Picard–Lindelöf existence, characterization of all closed-loop equilibria on the domain, and
forward invariance of the safe set for *Control Synthesis for Stability and Safety by Differential
Complementarity Problem* (`arXiv:2210.01978v3`), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_01978.cbfQpControl_eq_affineSafetyFilter`:
  pointwise identity between `cbfQpControl` and `Dynamics.affineSafetyFilter` at zero disturbance.
* `Papers.arxiv_2210_01978.cbfQp_isSafetyFilterMinimizer`,
  `Papers.arxiv_2210_01978.cbfQp_eq_of_isSafetyFilterMinimizer`,
  `Papers.arxiv_2210_01978.cbfQp_unique_minimizer`,
  `Papers.arxiv_2210_01978.prop_cbfQp_unique_closed_form`,
  `Papers.arxiv_2210_01978.cbfQp_mem_cbfInputSet`:
  existence, optimality, uniqueness, and CBF-constraint feasibility of the closed-form CBF-QP
  controller under the relative-degree-one safety assumption.
* `Papers.arxiv_2210_01978.nominalClosedLoop_zero_eq_zero`,
  `Papers.arxiv_2210_01978.cbfQpClosedLoop_zero_eq_zero`:
  equilibrium at the origin for the nominal CLF and CBF-QP closed-loop vector fields.
* `Papers.arxiv_2210_01978.prop_cbfQp_equilibria`:
  exact characterization of all closed-loop equilibria of the CBF-QP feedback law on `D` as the
  origin together with active-constraint boundary points satisfying the collinearity identity.
* `Papers.arxiv_2210_01978.cbfQp_safeSet_forward_invariant`:
  forward invariance of `Dynamics.safeSet h` along closed-loop CBF-QP trajectories in `D`.

## Source correspondence

* `tex/Problem.tex` (`arXiv:2210.01978v3`):
  - Proposition 1 (`\label{sol: QP}`, eq. `\label{sol: CBF-QP}`):
    `cbfQpControl_eq_affineSafetyFilter`, `cbfQp_isSafetyFilterMinimizer`,
    `cbfQp_unique_minimizer`, `prop_cbfQp_unique_closed_form`, `cbfQp_mem_cbfInputSet`.
  - Proposition 2 (`\label{prop: local_equi}`, eq. `\label{criteria: LE-QP}`):
    `nominalClosedLoop_zero_eq_zero`, `cbfQpClosedLoop_zero_eq_zero`, `prop_cbfQp_equilibria`.
* `tex/Background.tex` (`arXiv:2210.01978v3`):
  - Forward invariance of $\mathcal{C}$ under safe feedback laws:
    `cbfQp_safeSet_forward_invariant`.

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2210_01978

/-! ### Bridge to `Dynamics.affineSafetyFilter` and Closed-Form CBF-QP Optimality -/

section SafetyFilterBridge

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))}
variable {h : EuclideanSpace ℝ (Fin n) → ℝ} {α_h : ℝ → ℝ}

/-- The closed-form CBF-QP controller coincides pointwise with `Dynamics.affineSafetyFilter` at
zero disturbance bound `dBar = 0`. -/
theorem cbfQpControl_eq_affineSafetyFilter
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α_h : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    cbfQpControl f G h α_h r x = Dynamics.affineSafetyFilter f G h 0 α_h r x := by
  rw [cbfQpControl_def, cbfQpActiveInput_def, Dynamics.affineSafetyFilter_def,
    Dynamics.halfspaceProj_def]
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ h x).comp (G x)) =
        lieDerivGVec G h x := by
    rw [← ODE.lieDerivMap_def, ← lieDerivGVec_def]
  rw [hdual]
  have hval :
      inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x) =
        inner ℝ (lieDerivGVec G h x) (r x) -
          (-Dynamics.lieDeriv f h x + ‖fderiv ℝ h x‖ * 0 - α_h (h x)) := by
    rw [nominalClosedLoop_apply, inner_gradient_affine, inner_lieDerivGVec]
    ring
  rw [hval]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (sub_nonneg.mp h1) h2
  · exact absurd (sub_nonneg.mpr h2) h1
  · rw [sub_eq_add_neg, ← neg_smul, ← neg_div, neg_sub]

/-- Under the regular relative-degree-one CBF assumption, `cbfQpControl` is a minimum-norm
safety-filter minimizer at every state `x ∈ D`. -/
theorem cbfQp_isSafetyFilterMinimizer
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hReg : IsRegularCBFOn f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    Dynamics.IsSafetyFilterMinimizer (fun y v ↦ f y + G y v) h 0 α_h r x
      (cbfQpControl f G h α_h r x) := by
  rw [cbfQpControl_eq_affineSafetyFilter]
  refine Dynamics.isSafetyFilterMinimizer_affineSafetyFilter f G h 0 α_h r x (Or.inr ?_)
  rw [← ODE.lieDerivMap_def]
  exact (isRegularCBFOn_iff.mp hReg).2.2.2 x hx

/-- Any safety-filter minimizer for the disturbance-free control-affine CBF-QP coincides with
`cbfQpControl`. -/
theorem cbfQp_eq_of_isSafetyFilterMinimizer
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hu : Dynamics.IsSafetyFilterMinimizer (fun y v ↦ f y + G y v) h 0 α_h r x u) :
    u = cbfQpControl f G h α_h r x := by
  rw [cbfQpControl_eq_affineSafetyFilter]
  exact Dynamics.eq_affineSafetyFilter_of_isSafetyFilterMinimizer hu

/-- Under the regular relative-degree-one CBF assumption, `cbfQpControl` is the unique
safety-filter minimizer equal to the closed-form feedback law at every `x ∈ D`. -/
theorem cbfQp_unique_minimizer
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hReg : IsRegularCBFOn f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    ∃! u : EuclideanSpace ℝ (Fin m),
      Dynamics.IsSafetyFilterMinimizer (fun y v ↦ f y + G y v) h 0 α_h r x u ∧
        u = cbfQpControl f G h α_h r x :=
  ⟨cbfQpControl f G h α_h r x,
    ⟨cbfQp_isSafetyFilterMinimizer r hReg hx, rfl⟩,
    fun _ hu ↦ hu.2⟩

/-- Closed-form existence and uniqueness for the disturbance-free CBF-QP: at every `x ∈ D` under
the regular relative-degree-one CBF assumption, there exists a unique safety-filter minimizer, and
it equals `cbfQpControl f G h α_h r x`. -/
theorem prop_cbfQp_unique_closed_form
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hReg : IsRegularCBFOn f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    (∃! u : EuclideanSpace ℝ (Fin m),
      Dynamics.IsSafetyFilterMinimizer (fun y v ↦ f y + G y v) h 0 α_h r x u) ∧
      Dynamics.IsSafetyFilterMinimizer (fun y v ↦ f y + G y v) h 0 α_h r x
        (cbfQpControl f G h α_h r x) := by
  have hmin := cbfQp_isSafetyFilterMinimizer r hReg hx
  exact ⟨⟨cbfQpControl f G h α_h r x, hmin,
    fun _ hu ↦ cbfQp_eq_of_isSafetyFilterMinimizer hu⟩, hmin⟩

/-- Under the regular relative-degree-one CBF assumption, `cbfQpControl` belongs to the safe input
set `cbfInputSet f G h α_h x` at every `x ∈ D`. -/
theorem cbfQp_mem_cbfInputSet
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hReg : IsRegularCBFOn f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    cbfQpControl f G h α_h r x ∈ cbfInputSet f G h α_h x := by
  have hcbf := (Dynamics.isSafetyFilterMinimizer_iff ..).mp
    (cbfQp_isSafetyFilterMinimizer r hReg hx) |>.1
  rw [Dynamics.cbfCondition_apply, mul_zero, sub_zero, Dynamics.lieDeriv_def, map_add,
    ← Dynamics.lieDeriv_def, ← ContinuousLinearMap.comp_apply, ← ODE.lieDerivMap_apply] at hcbf
  rw [mem_cbfInputSet_iff]
  linarith

end SafetyFilterBridge

/-! ### Origin Equilibrium via CLF Decay and Picard–Lindelöf Existence -/

section OriginEquilibrium

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))}
variable {V h : EuclideanSpace ℝ (Fin n) → ℝ} {α_l α_h : ℝ → ℝ}
variable {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Any locally Lipschitz stabilizing feedback `r` taking values in `clfInputSet` on `D \ {0}` for
a CLF `V` vanishes in closed loop at the origin: `nominalClosedLoop f G r 0 = 0`. -/
theorem nominalClosedLoop_zero_eq_zero
    (hCLF : IsCLF f G D V α_l)
    (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G)
    (hr_lip : LocallyLipschitzOn D r)
    (hr_clf : ∀ x ∈ D \ {0}, r x ∈ clfInputSet f G V α_l x) :
    nominalClosedLoop f G r 0 = 0 := by
  obtain ⟨hD_open, _hD_conn, h0_mem, hV_c1, hV_pd, hα_l, _hinf⟩ := isCLF_iff.mp hCLF
  obtain ⟨hV0, hV_pos⟩ := ODE.isPositiveDefiniteOn_iff.mp hV_pd
  set e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := nominalClosedLoop f G r
  have he_eq : e = fun x ↦ f x + G x (r x) :=
    funext fun x ↦ nominalClosedLoop_apply f G r x
  have he_lip0 : VariationalAnalysis.LocallyLipschitzAt e 0 := by
    rw [he_eq]
    exact (hf_lip.locallyLipschitzAt 0).add
      (locallyLipschitzAt_clm_apply (hG_lip.locallyLipschitzAt 0)
        (locallyLipschitzAt_of_locallyLipschitzOn_open hD_open hr_lip h0_mem))
  by_contra he0_ne
  obtain ⟨K, s, hs, hKs⟩ := VariationalAnalysis.locallyLipschitzAt_iff.mp he_lip0
  obtain ⟨L, sb, hsb, hLb⟩ := locallyLipschitzAt_exists_nhds_bounded he_lip0
  have hnhds : D ∩ (s ∩ sb) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    inter_mem (hD_open.mem_nhds h0_mem) (inter_mem hs hsb)
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let a : ℝ≥0 := ⟨ρ / 2, by positivity⟩
  have ha_pos : (0 : ℝ) < a := half_pos hρ_pos
  have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (a : ℝ) ⊆ D ∩ (s ∩ sb) :=
    (closedBall_subset_ball (half_lt_self hρ_pos)).trans hball
  have hb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (a : ℝ), ‖e x‖ ≤ L :=
    fun x hx ↦ hLb x (hcb_sub hx).2.2
  have hl : LipschitzOnWith K e (closedBall (0 : EuclideanSpace ℝ (Fin n)) (a : ℝ)) :=
    hKs.mono fun x hx ↦ (hcb_sub hx).2.1
  let T : ℝ := (a : ℝ) / ((L : ℝ) + 1)
  have hT_pos : 0 < T := div_pos ha_pos (by positivity)
  have hm : (L : ℝ) * max (T - 0) (0 - 0) ≤ ((a : ℝ) - ((0 : ℝ≥0) : ℝ)) := by
    simp only [sub_zero, max_eq_left hT_pos.le, NNReal.coe_zero]
    calc
      (L : ℝ) * ((a : ℝ) / ((L : ℝ) + 1)) = ((L : ℝ) / ((L : ℝ) + 1)) * (a : ℝ) := by ring
      _ ≤ 1 * (a : ℝ) := by
            gcongr
            rw [div_le_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
            linarith
      _ = (a : ℝ) := one_mul _
  have hPL : IsPicardLindelof (fun _ ↦ e) (tmin := 0) (tmax := T)
      ⟨0, ⟨le_rfl, hT_pos.le⟩⟩ (0 : EuclideanSpace ℝ (Fin n)) a 0 L K :=
    IsPicardLindelof.of_time_independent hb hl hm
  obtain ⟨γ, hγ0, hγ_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ_deriv0 : HasDerivWithinAt γ (e 0) (Icc 0 T) 0 := by
    simpa only [hγ0] using hγ_deriv 0 ⟨le_rfl, hT_pos.le⟩
  have hγ_in_D : ∀ᶠ t in 𝓝[Icc 0 T] (0 : ℝ), γ t ∈ D := by
    have hD_nhds : D ∈ 𝓝 (γ 0) := by
      rw [hγ0]
      exact hD_open.mem_nhds h0_mem
    exact hγ_deriv0.continuousWithinAt.preimage_mem_nhdsWithin hD_nhds
  have hslope_ne : ∀ᶠ t in 𝓝[Icc 0 T \ {0}] (0 : ℝ), slope γ 0 t ≠ 0 := by
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hγ_deriv0
    exact htend.eventually (isOpen_ne.mem_nhds he0_ne)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp hγ_in_D
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.mp hslope_ne
  let δ : ℝ := min (min (r₁ / 2) (r₂ / 2)) T
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)) hT_pos
  have hδ_le_T : δ ≤ T := min_le_right _ _
  have hδ_lt_r₁ : δ < r₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁_pos)
  have hδ_lt_r₂ : δ < r₂ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂_pos)
  have hγ_mem : ∀ t ∈ Ioc 0 δ, γ t ∈ D \ {0} := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.trans hδ_le_T⟩
    have hdist : dist t 0 = t := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    have ht_D : γ t ∈ D := hr₁ ⟨by rw [mem_ball, hdist]; exact ht.2.trans_lt hδ_lt_r₁, ht_Icc⟩
    have ht_slope : slope γ 0 t ≠ 0 :=
      hr₂ ⟨by rw [mem_ball, hdist]; exact ht.2.trans_lt hδ_lt_r₂, ⟨ht_Icc, ne_of_gt ht.1⟩⟩
    refine ⟨ht_D, fun hγt0 ↦ ht_slope ?_⟩
    rw [slope_def_module, hγt0, hγ0, sub_self, smul_zero]
  have hγ_cont : ContinuousOn γ (Icc 0 δ) := by
    intro t ht
    exact (hγ_deriv t ⟨ht.1, ht.2.trans hδ_le_T⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right hδ_le_T)
  have hVγ_cont : ContinuousOn (fun t ↦ V (γ t)) (Icc 0 δ) :=
    hV_c1.continuous.comp_continuousOn hγ_cont
  have hVγ_deriv : ∀ t ∈ Ioo 0 δ,
      HasDerivAt (fun s ↦ V (γ s)) (fderiv ℝ V (γ t) (e (γ t))) t := by
    intro t ht
    have hγ_at : HasDerivAt γ (e (γ t)) t :=
      (hγ_deriv t ⟨ht.1.le, ht.2.le.trans hδ_le_T⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hδ_le_T))
    simpa only [Function.comp_def] using
      (hV_c1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ_at
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ V (γ t))
    (fun t ↦ fderiv ℝ V (γ t) (e (γ t))) hδ_pos hVγ_cont hVγ_deriv
  have hslope_pos : 0 < (V (γ δ) - V (γ 0)) / (δ - 0) := by
    rw [hγ0, hV0, sub_zero, sub_zero]
    have hγδ := hγ_mem δ ⟨hδ_pos, le_rfl⟩
    exact div_pos (hV_pos (γ δ) hγδ.1 hγδ.2) hδ_pos
  have hc_mem : γ c ∈ D \ {0} := hγ_mem c ⟨hc.1, hc.2.le⟩
  have hderiv_le : fderiv ℝ V (γ c) (e (γ c)) ≤ -α_l (V (γ c)) := by
    have hrc := mem_clfInputSet_iff.mp (hr_clf (γ c) hc_mem)
    have hsplit : fderiv ℝ V (γ c) (e (γ c)) =
        Dynamics.lieDeriv f V (γ c) + ODE.lieDerivMap G V (γ c) (r (γ c)) := by
      rw [he_eq, map_add, Dynamics.lieDeriv_def, ODE.lieDerivMap_apply,
        ContinuousLinearMap.comp_apply]
    linarith
  have hα_pos : 0 < α_l (V (γ c)) := hα_l.pos (hV_pos (γ c) hc_mem.1 hc_mem.2)
  linarith

/-- Under the CLF and regular CBF assumptions with locally Lipschitz dynamics and nominal
stabilizing feedback, the origin is an equilibrium of the closed-loop CBF-QP system. -/
theorem cbfQpClosedLoop_zero_eq_zero
    (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G)
    (hr_lip : LocallyLipschitzOn D r)
    (hr_clf : ∀ x ∈ D \ {0}, r x ∈ clfInputSet f G V α_l x) :
    f 0 + G 0 (cbfQpControl f G h α_h r 0) = 0 := by
  have he0 : nominalClosedLoop f G r 0 = 0 :=
    nominalClosedLoop_zero_eq_zero hCLF hf_lip hG_lip hr_lip hr_clf
  have hCBF := (isRegularCBFOn_iff.mp hReg).2.1
  have hα_h := (isCBF_iff.mp hCBF).2.1
  have hh0 : 0 < h 0 := (isRegularCBFOn_iff.mp hReg).2.2.1
  have hnonneg :
      0 ≤ inner ℝ (gradient h 0) (nominalClosedLoop f G r 0) + α_h (h 0) := by
    rw [he0, inner_zero_right, zero_add]
    exact hα_h.nonneg_of_nonneg hh0.le
  rw [cbfQpControl_of_nonneg hnonneg, ← nominalClosedLoop_apply, he0]

end OriginEquilibrium

/-! ### Characterization of Closed-Loop CBF-QP Equilibria -/

section Equilibria

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))}
variable {V h : EuclideanSpace ℝ (Fin n) → ℝ} {α_l α_h : ℝ → ℝ}
variable {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

private lemma activeClosedLoop_eq (x : EuclideanSpace ℝ (Fin n)) :
    f x + G x (cbfQpActiveInput f G h α_h r x) =
      nominalClosedLoop f G r x -
        ((inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x)) /
          ‖lieDerivGVec G h x‖ ^ 2) • G x (lieDerivGVec G h x) := by
  rw [cbfQpActiveInput_def, map_sub, map_smul, nominalClosedLoop_apply, add_sub_assoc]

/-- Exact characterization of the equilibria of the closed-loop CBF-QP system on `D`: a state
`x ∈ D` is an equilibrium if and only if either `x = 0` or `x` lies on the boundary
`frontier (Dynamics.safeSet h)` with strictly negative nominal barrier drift and nominal velocity
collinear with `G x (lieDerivGVec G h x)`. -/
theorem prop_cbfQp_equilibria
    (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G)
    (hr_lip : LocallyLipschitzOn D r)
    (hr_clf : ∀ x ∈ D \ {0}, r x ∈ clfInputSet f G V α_l x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    f x + G x (cbfQpControl f G h α_h r x) = 0 ↔
      x = 0 ∨
        (x ∈ frontier (Dynamics.safeSet h) ∧
          inner ℝ (gradient h x) (nominalClosedLoop f G r x) < 0 ∧
          nominalClosedLoop f G r x =
            (inner ℝ (gradient h x) (nominalClosedLoop f G r x) /
              ‖lieDerivGVec G h x‖ ^ 2) •
              G x (lieDerivGVec G h x)) := by
  have hCBF := (isRegularCBFOn_iff.mp hReg).2.1
  have hα_h := (isCBF_iff.mp hCBF).2.1
  constructor
  · intro heq
    by_cases hcond :
        0 ≤ inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x)
    · left
      rw [cbfQpControl_of_nonneg hcond, ← nominalClosedLoop_apply] at heq
      by_contra hx0
      obtain ⟨_, _, _, _, hV_pd, hα_l, _⟩ := isCLF_iff.mp hCLF
      have hx_diff : x ∈ D \ {0} := ⟨hx, hx0⟩
      have hrc := mem_clfInputSet_iff.mp (hr_clf x hx_diff)
      have hzero : Dynamics.lieDeriv f V x + ODE.lieDerivMap G V x (r x) = 0 := by
        rw [← inner_gradient_affine, ← nominalClosedLoop_apply, heq, inner_zero_right]
      have hVpos : 0 < V x := (ODE.isPositiveDefiniteOn_iff.mp hV_pd).2 x hx hx0
      have hαpos : 0 < α_l (V x) := hα_l.pos hVpos
      linarith
    · right
      have hlt : inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x) < 0 :=
        lt_of_not_ge hcond
      rw [cbfQpControl_of_neg hlt, activeClosedLoop_eq] at heq
      have hnorm_ne : ‖lieDerivGVec G h x‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hReg.lieDerivGVec_ne_zero hx))
      have hinner0 :
          inner ℝ (gradient h x)
            (nominalClosedLoop f G r x -
              ((inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x)) /
                ‖lieDerivGVec G h x‖ ^ 2) • G x (lieDerivGVec G h x)) = 0 := by
        rw [heq, inner_zero_right]
      rw [inner_sub_right, inner_smul_right, ← lieDerivMap_eq_inner_gradient,
        lieDerivMap_lieDerivGVec, div_mul_cancel₀ _ hnorm_ne] at hinner0
      have hα0 : α_h (h x) = 0 := by linarith
      have hh0 : h x = 0 := hα_h.strictMono.injective (hα0.trans hα_h.map_zero.symm)
      refine ⟨(hReg.mem_frontier_safeSet_iff hx).mpr hh0, by linarith, ?_⟩
      rw [hα0, add_zero] at heq
      exact sub_eq_zero.mp heq
  · rintro (rfl | ⟨hfr, hlt, hcol⟩)
    · exact cbfQpClosedLoop_zero_eq_zero hCLF hReg hf_lip hG_lip hr_lip hr_clf
    · have hh0 : h x = 0 := (hReg.mem_frontier_safeSet_iff hx).mp hfr
      have hα0 : α_h (h x) = 0 := by rw [hh0, hα_h.map_zero]
      have hact : inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x) < 0 := by
        linarith
      rw [cbfQpControl_of_neg hact, activeClosedLoop_eq, hα0, add_zero, sub_eq_zero]
      exact hcol

end Equilibria

/-! ### Forward Invariance of the Safe Set under CBF-QP -/

section ForwardInvariance

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))}
variable {h : EuclideanSpace ℝ (Fin n) → ℝ} {α_h : ℝ → ℝ}
variable {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Forward invariance of `Dynamics.safeSet h` along any trajectory of the closed-loop CBF-QP
system remaining in `D` on `(a, b)`. -/
theorem cbfQp_safeSet_forward_invariant
    (hReg : IsRegularCBFOn f G D h α_h)
    {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxCont : ContinuousOn x (Icc a b))
    (hxa : x a ∈ Dynamics.safeSet h)
    (hxD : ∀ t ∈ Ioo a b, x t ∈ D)
    (hxDeriv : ∀ t ∈ Ioo a b,
      HasDerivAt x (f (x t) + G (x t) (cbfQpControl f G h α_h r (x t))) t) :
    ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet h := by
  have hCBF := (isRegularCBFOn_iff.mp hReg).2.1
  obtain ⟨hh_c1, hα_h, _⟩ := isCBF_iff.mp hCBF
  exact Dynamics.mem_safeSet_of_cbfCondition
    (f := fun y v ↦ f y + G y v) (dBar := 0) (d := fun _ ↦ 0)
    (u := fun t ↦ cbfQpControl f G h α_h r (x t))
    hab (isExtendedClassK_dynamics_of_ode hα_h) hxCont hh_c1.continuous.continuousOn hxa
    (fun t ht ↦ by simpa only [add_zero] using hxDeriv t ht)
    (fun t _ ↦ hh_c1.differentiable one_ne_zero (x t))
    (fun _ _ ↦ by simp)
    (fun t ht ↦
      ((Dynamics.isSafetyFilterMinimizer_iff ..).mp
        (cbfQp_isSafetyFilterMinimizer r hReg (hxD t ht))).1)

end ForwardInvariance

end Papers.arxiv_2210_01978
