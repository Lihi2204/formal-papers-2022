module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.Counterexamples

/-!
# Formalization Note 2 Counterexample: Transport PDE Time-Derivative Domain Regularity

This module constructs an explicit solution of the transport PDE $\dot{x} = -\partial_s x$,
$x(t, 0) = 0$ on $[0, 1]$ under literal Definition 4 (`SatisfiesPDE`) whose $L_2$-Fréchet time
derivative $\dot{x}(t) = -\mathbf{1}_{(t, 1)}$ fails to lie in $W_1^1[0, 1]$ and hence fails to
lie in $\mathrm{range}(\mathcal{T})$ or `SatisfiesRegularPDE`.

## Main declarations

- `transportDynamicsParams`: transport PDE dynamics parameters on $[0, 1]$ with $n = (0, 1, 0)$.
- `transportGrad`, `transportState`: weak spatial derivative $\mathbf{1}_{(t, 1)}$ and half-wave
  trajectory $x(t, s) = \max(0, s - t)$.
- `transport_isPDESolution`, `transport_satisfiesPDE`: proof that $x(t, s) = \max(0, s - t)$
  satisfies literal `IsPDESolution` / `SatisfiesPDE`.
- `transport_satisfiesPDE_not_satisfiesPIE`: proof that $\mathcal{D}x$ does not solve the PIE.
- `transport_satisfiesPDE_not_regular`: proof that `x` fails `SatisfiesRegularPDE`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section IV–V (`\label{defn:PDE}`, Definition 4; `\label{thm:equivalence}`, Theorem 1):
    time-derivative domain regularity $\dot{\mathbf{x}}(t) \in X$ in the forward PDE-to-PIE
    map.

## Formalization notes

Supports Note 2 in `Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-- Dynamics parameters for the transport PDE $\dot{x}(t, s) = -\partial_s x(t, s)$ on $[0, 1]$. -/
def transportDynamicsParams : PDEDynamicsParams 0 1 0 1 0 :=
  mckendrickDynamicsParams 0

private def transportGradFun (t s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (if t < s then 1 else 0)

private lemma transportGrad_memLp (t : ℝ) :
    MemLp (transportGradFun t) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmeas : AEStronglyMeasurable (transportGradFun t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show transportGradFun t =
        fun s ↦ (euclidSingleCLM (0 : Fin 1)) (if t < s then 1 else 0) from
      funext fun s ↦ by simp [transportGradFun, euclidSingleCLM_apply]]
    exact ((euclidSingleCLM (0 : Fin 1)).continuous.measurable.comp
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)).aestronglyMeasurable
  refine (memLp_top_of_bound hmeas 1 (Filter.Eventually.of_forall fun s ↦ ?_)).mono_exponent le_top
  simp only [transportGradFun]
  split_ifs <;> simp

/-- Spatial gradient $\mathbf{1}_{(t, 1)}$ in $L_2[0, 1]$ of the half-wave transport trajectory
`transportState t`. -/
def transportGrad (t : ℝ) : IntervalL2 0 1 1 :=
  (transportGrad_memLp t).toLp (transportGradFun t)

/-- Half-wave transport trajectory $\mathbf{x}(t, s) = \max(0, s - t)$ in $W^n[0, 1]$ for
$n = (0, 1, 0)$. -/
def transportState (t : ℝ) : SobolevState 0 1 0 1 0 where
  x0 := 0
  x1 := IntervalH1.ofPrimitive zero_le_one 0 (transportGrad t)
  x2 := 0

private lemma transportState_inPDEDomain (t : ℝ) :
    inPDEDomain dirichletLeftBoundaryParams (transportState t) := by
  rw [inPDEDomain_iff]
  have hBI : (∫ s in (0 : ℝ)..1,
      dirichletLeftBoundaryParams.BI s ((transportState t).allDerivs s)) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hae : (fun s ↦ dirichletLeftBoundaryParams.BI s ((transportState t).allDerivs s)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [IntervalLinfty.coeFn_const 0 1
        (0 : EuclideanSpace ℝ (Fin (xdDim 0 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1))] with s hs
      rw [dirichletLeftBoundaryParams_BI, hs]
      simp
    rw [integral_congr_ae hae]
    simp
  rw [hBI, dirichletLeftBoundaryParams_B, SobolevState.boundaryVec_def]
  rw [matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_one_apply,
    matrixToEuclideanCLM_zero_apply, add_zero, SobolevState.contTraceAt_def]
  have hx1 : IntervalH1.contRep (transportState t).x1 0 = 0 := by
    rw [← IntervalH1.evalLeft_def]
    dsimp only [transportState]
    exact IntervalH1.evalLeft_ofPrimitive zero_lt_one 0 (transportGrad t)
  have hx2a : IntervalH1.contRep (IntervalH2.lowerOrder (transportState t).x2) 0 = 0 := by
    ext i; exact Fin.elim0 i
  have hx2b : IntervalH1.contRep (IntervalH2.derivH1 (transportState t).x2) 0 = 0 := by
    ext i; exact Fin.elim0 i
  rw [hx1, hx2a, hx2b, map_zero, map_zero, map_zero, add_zero, add_zero]

private lemma pdeRHS_transportState (t : ℝ) :
    pdeRHS transportDynamicsParams (transportState t) = -(transportGrad t) := by
  dsimp only [transportDynamicsParams]
  rw [pdeRHS_def, mckendrickDynamicsParams_A0, mckendrickDynamicsParams_A1,
    mckendrickDynamicsParams_A2, threePIOp_zero_kernels, IntervalLinfty.mulCLM_const]
  apply Lp.ext_iff.mpr
  let M := matrixToEuclideanCLM
    (block1x2 ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
      (-(1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))
  let y := transportState t
  have hy_deriv : IntervalH1.deriv y.x1 = transportGrad t := by
    dsimp only [y, transportState]
    rw [IntervalH1.deriv_ofPrimitive]
  filter_upwards [M.coeFn_compLpL (SobolevState.allDerivs y),
    Lp.coeFn_neg (transportGrad t),
    IntervalL2.coeFn_inclLeft (SobolevState.toL2 y),
    IntervalL2.coeFn_inclRight
      (IntervalL2.incl30 (IntervalH1.deriv y.x1) +
        IntervalL2.incl31 (IntervalH2.deriv y.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 y.x2)),
    Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 y)) _,
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv y.x1))
      (IntervalL2.incl31 (IntervalH2.deriv y.x2)),
    Lp.coeFn_add
      (IntervalL2.incl30 (IntervalH1.deriv y.x1) + IntervalL2.incl31 (IntervalH2.deriv y.x2))
      (IntervalL2.incl32 (IntervalH2.deriv2 y.x2)),
    IntervalL2.coeFn_incl30 (IntervalH1.deriv y.x1),
    IntervalL2.coeFn_incl31 (IntervalH2.deriv y.x2),
    IntervalL2.coeFn_incl32 (IntervalH2.deriv2 y.x2)] with
    s hM hneg hil hir hadd1 hadd2 hadd3 hi0 hi1 hi2
  rw [hM, hneg, Pi.neg_apply]
  have hall_s : SobolevState.allDerivs y s =
      euclidInclLeft (SobolevState.toL2 y s) + euclidInclRight (transportGrad t s) := by
    rw [SobolevState.allDerivs_def, hadd1, Pi.add_apply, hil, hir]
    congr 1
    rw [hadd3, Pi.add_apply, hadd2, Pi.add_apply, hi0, hi1, hi2, hy_deriv]
    have hx2a : IntervalH2.deriv y.x2 s = 0 := by ext i; exact Fin.elim0 i
    have hx2b : IntervalH2.deriv2 y.x2 s = 0 := by ext i; exact Fin.elim0 i
    congr 1
    ext i; fin_cases i
    simp only [hx2a, hx2b, map_zero, add_zero]
    exact euclidIncl30_zero_apply _
  rw [hall_s]
  dsimp only [M]
  rw [matrixToEuclideanCLM_block1x2_apply, zero_smul, matrixToEuclideanCLM_zero_apply, zero_add]
  ext i; fin_cases i
  simp

private lemma transportState_toL2_ae {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      SobolevState.toL2 (transportState t) s = EuclideanSpace.single 0 (max 0 (s - t)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  filter_upwards [Lp.coeFn_add
      (IntervalL2.incl30 (transportState t).x0 +
        IntervalL2.incl31 (IntervalH1.value (transportState t).x1))
      (IntervalL2.incl32 (IntervalH2.value (transportState t).x2)),
    Lp.coeFn_add (IntervalL2.incl30 (transportState t).x0)
      (IntervalL2.incl31 (IntervalH1.value (transportState t).x1)),
    IntervalL2.coeFn_incl30 (transportState t).x0,
    IntervalL2.coeFn_incl31 (IntervalH1.value (transportState t).x1),
    IntervalL2.coeFn_incl32 (IntervalH2.value (transportState t).x2),
    IntervalH1.value_ofPrimitive_ae zero_le_one 0 (transportGrad t),
    ae_restrict_mem measurableSet_Ioo] with s ha1 ha2 hi0 hi1 hi2 hprim hmem
  rw [SobolevState.toL2_def, ha1, Pi.add_apply, ha2, Pi.add_apply, hi0, hi1, hi2]
  dsimp only [transportState] at hprim ⊢
  rw [hprim]
  have hx0 : (0 : IntervalH0 0 1 0) s = 0 := by ext i; exact Fin.elim0 i
  have hx2 : IntervalH2.value (0 : IntervalH2 0 1 0) s = 0 := by ext i; exact Fin.elim0 i
  have hsum : euclidIncl30 (m₁ := 1) (m₂ := 0) ((0 : IntervalH0 0 1 0) s) +
      euclidIncl31 (m₀ := 0) (m₂ := 0) (0 + ∫ θ in (0 : ℝ)..s, transportGrad t θ) +
      euclidIncl32 (m₀ := 0) (m₁ := 1) (IntervalH2.value (0 : IntervalH2 0 1 0) s) =
      euclidIncl31 (m₀ := 0) (m₂ := 0) (∫ θ in (0 : ℝ)..s, transportGrad t θ) := by
    rw [hx0, hx2, map_zero, map_zero]
    ext i; fin_cases i
    simp
  rw [hsum]
  have hint : ∫ θ in (0 : ℝ)..s, transportGrad t θ =
      EuclideanSpace.single 0 (max 0 (s - t)) := by
    have hsub : Set.Ioo 0 s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo le_rfl hmem.2.le
    have hgrad_ae := ae_restrict_of_ae_restrict_of_subset hsub
      (MemLp.coeFn_toLp (transportGrad_memLp t))
    rw [intervalIntegral.integral_of_le hmem.1.le, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ θ in Set.Ioo 0 s, transportGrad t θ =
        ∫ θ in Set.Ioo 0 s, transportGradFun t θ := integral_congr_ae hgrad_ae
    rw [hcongr]
    have hgrad_int : IntegrableOn (transportGradFun t) (Set.Ioo (0 : ℝ) s) volume :=
      IntegrableOn.mono_set ((transportGrad_memLp t).integrable one_le_two) hsub
    have hcomm := ((euclidCoordCLM 0).integral_comp_comm hgrad_int).symm
    have h0 : (∫ θ in Set.Ioo 0 s, transportGradFun t θ).ofLp 0 = max 0 (s - t) := by
      have h0_eq : (∫ θ in Set.Ioo 0 s, transportGradFun t θ).ofLp 0 =
          (euclidCoordCLM 0) (∫ θ in Set.Ioo 0 s, transportGradFun t θ) :=
        (euclidCoordCLM_apply 0 _).symm
      rw [h0_eq, hcomm]
      have hfn : (fun θ ↦ (euclidCoordCLM 0) (transportGradFun t θ)) =
          (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
        funext θ
        by_cases hlt : t < θ <;> simp [transportGradFun, hlt]
      rw [hfn, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        setIntegral_const, smul_eq_mul, mul_one]
      by_cases hts : t < s
      · have hinter : Set.Ioi t ∩ Set.Ioo (0 : ℝ) s = Set.Ioo t s := by
          ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt ht h1, h2⟩⟩
        rw [hinter, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hts.le), max_eq_right (sub_nonneg.mpr hts.le)]
      · have hinter : Set.Ioi t ∩ Set.Ioo (0 : ℝ) s = ∅ := by
          ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro h1 _ h2
          exact hts (lt_trans h1 h2)
        rw [hinter, max_eq_left (sub_nonpos.mpr (not_lt.mp hts))]
        simp [Measure.real_def]
    ext i; fin_cases i
    simpa [PiLp.ofLp_single] using h0
  rw [hint]
  ext i; fin_cases i
  have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
  change (euclidIncl31 (m₀ := 0) (m₁ := 1) (m₂ := 0)
    (EuclideanSpace.single 0 (max 0 (s - t)))) (Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1))) = _
  rw [← euclidProj31_apply, euclidProj31_euclidIncl31]
  simp

private lemma transport_diff_norm_sq_le {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    ‖SobolevState.toL2 (transportState t) - SobolevState.toL2 (transportState t₀) -
      (t - t₀) • (-(transportGrad t₀))‖ ^ 2 ≤ 4 * |t - t₀| ^ 3 := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let err : IntervalL2 0 1 1 := SobolevState.toL2 (transportState t) -
    SobolevState.toL2 (transportState t₀) - (t - t₀) • (-(transportGrad t₀))
  let I : Set ℝ := Set.Icc (min t₀ t) (max t₀ t)
  have hae_norm : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖err s‖ ^ 2 ≤ I.indicator (fun _ ↦ 4 * |t - t₀| ^ 2) s := by
    filter_upwards [Lp.coeFn_sub
        (SobolevState.toL2 (transportState t) - SobolevState.toL2 (transportState t₀))
        ((t - t₀) • (-(transportGrad t₀))),
      Lp.coeFn_sub (SobolevState.toL2 (transportState t)) (SobolevState.toL2 (transportState t₀)),
      Lp.coeFn_smul (t - t₀) (-(transportGrad t₀)),
      Lp.coeFn_neg (transportGrad t₀),
      transportState_toL2_ae ht, transportState_toL2_ae ht₀,
      MemLp.coeFn_toLp (transportGrad_memLp t₀)] with s hsub1 hsub2 hsm hneg hst hst₀ hgrad
    have herr_s : err s = EuclideanSpace.single 0
        (max 0 (s - t) - max 0 (s - t₀) + (t - t₀) * (if t₀ < s then 1 else 0)) := by
      dsimp only [err]
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsm, Pi.smul_apply, hneg, Pi.neg_apply,
        hst, hst₀]
      dsimp only [transportGrad]
      rw [hgrad]
      ext i; fin_cases i
      simp [transportGradFun]
    rw [herr_s, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp only [PiLp.ofLp_single, Pi.single_eq_same, Real.norm_eq_abs, sq_abs]
    by_cases hsI : s ∈ I
    · rw [Set.indicator_of_mem hsI]
      have hmax_le : |max 0 (s - t) - max 0 (s - t₀)| ≤ |t - t₀| := by
        rw [abs_le]
        rcases le_or_gt 0 (s - t) with h1 | h1 <;> rcases le_or_gt 0 (s - t₀) with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2]
          constructor <;> linarith [neg_abs_le (t - t₀), le_abs_self (t - t₀)]
        · rw [max_eq_right h1, max_eq_left h2.le]
          constructor <;> linarith [neg_abs_le (t - t₀), le_abs_self (t - t₀)]
        · rw [max_eq_left h1.le, max_eq_right h2]
          constructor <;> linarith [neg_abs_le (t - t₀), le_abs_self (t - t₀)]
        · rw [max_eq_left h1.le, max_eq_left h2.le, sub_self]
          constructor <;> linarith [abs_nonneg (t - t₀)]
      have hmul_le : |(t - t₀) * (if t₀ < s then (1 : ℝ) else 0)| ≤ |t - t₀| := by
        split_ifs <;> simp [abs_nonneg]
      have hsum_le : |max 0 (s - t) - max 0 (s - t₀) + (t - t₀) * (if t₀ < s then 1 else 0)| ≤
          2 * |t - t₀| := by
        calc
          _ ≤ |max 0 (s - t) - max 0 (s - t₀)| +
                |(t - t₀) * (if t₀ < s then (1 : ℝ) else 0)| := abs_add_le _ _
          _ ≤ |t - t₀| + |t - t₀| := add_le_add hmax_le hmul_le
          _ = 2 * |t - t₀| := by ring
      have hsq : (max 0 (s - t) - max 0 (s - t₀) + (t - t₀) * (if t₀ < s then 1 else 0)) ^ 2 ≤
          (2 * |t - t₀|) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hsum_le
      rw [mul_pow, sq_abs] at hsq
      linarith
    · rw [Set.indicator_of_notMem hsI]
      simp only [I, Set.mem_Icc, not_and_or, not_le] at hsI
      rcases hsI with hs_lt | hs_gt
      · have hs1 : s - t ≤ 0 := by linarith [lt_min_iff.mp hs_lt]
        have hs2 : s - t₀ ≤ 0 := by linarith [lt_min_iff.mp hs_lt]
        have hs3 : ¬ t₀ < s := not_lt.mpr (by linarith [lt_min_iff.mp hs_lt])
        simp [max_eq_left hs1, max_eq_left hs2, hs3]
      · have hs1 : 0 ≤ s - t := by linarith [max_lt_iff.mp hs_gt]
        have hs2 : 0 ≤ s - t₀ := by linarith [max_lt_iff.mp hs_gt]
        have hs3 : t₀ < s := by linarith [max_lt_iff.mp hs_gt]
        simp only [max_eq_right hs1, max_eq_right hs2, hs3, ↓reduceIte, mul_one]
        have hzero : (s - t - (s - t₀) + (t - t₀)) ^ 2 = 0 := by ring_nf
        exact hzero.le
  have hint_norm : Integrable (fun s ↦ ‖err s‖ ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hae_eq : (fun s ↦ ‖err s‖ ^ 2) = fun s ↦ inner ℝ (err s) (err s) := by
      funext s; exact (real_inner_self_eq_norm_sq (err s)).symm
    rw [hae_eq]
    exact L2.integrable_inner err err
  have hint_ind : Integrable (I.indicator fun _ : ℝ ↦ 4 * |t - t₀| ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrable_const _).indicator measurableSet_Icc
  calc
    ‖err‖ ^ 2 = ∫ s in (0 : ℝ)..1, ‖err s‖ ^ 2 :=
      IntervalL2.norm_sq_eq_intervalIntegral zero_le_one err
    _ = ∫ s in Set.Ioo (0 : ℝ) 1, ‖err s‖ ^ 2 := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, I.indicator (fun _ ↦ 4 * |t - t₀| ^ 2) s :=
          integral_mono_ae hint_norm hint_ind hae_norm
    _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).real I * (4 * |t - t₀| ^ 2) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    _ ≤ volume.real I * (4 * |t - t₀| ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine ENNReal.toReal_mono ?_ (Measure.restrict_apply_le _ _)
          simp only [I, Real.volume_Icc]
          exact ENNReal.ofReal_ne_top
    _ = 4 * |t - t₀| ^ 3 := by
          rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal
            (sub_nonneg.mpr (min_le_max))]
          have hlen : max t₀ t - min t₀ t = |t - t₀| := by
            rcases le_or_gt t₀ t with hle | hlt
            · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
            · rw [max_eq_left hlt.le, min_eq_right hlt.le, abs_of_neg (sub_neg.mpr hlt)]
              ring
          rw [hlen]
          ring

private lemma transport_hasDerivAt_of_mem_Ioo {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ SobolevState.toL2 (transportState τ)) (-(transportGrad t₀)) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (min t₀ (1 - t₀)) (c ^ 2 / 5), lt_min (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
    (by positivity), fun {h} hh ↦ ?_⟩
  simp only [Real.norm_eq_abs, dist_zero_right] at hh ⊢
  have h1 : |h| < t₀ := lt_of_lt_of_le hh (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : |h| < c ^ 2 / 5 := lt_of_lt_of_le hh (min_le_right _ _)
  have ht_nonneg : 0 ≤ t₀ + h := by linarith [neg_abs_le h]
  have hbound := transport_diff_norm_sq_le ht₀.1.le ht_nonneg
  have hdiff : t₀ + h - t₀ = h := by ring
  rw [hdiff] at hbound
  have h4 : 4 * |h| ^ 3 ≤ (c * |h|) ^ 2 := by
    have hc4 : 4 * |h| ≤ c ^ 2 := by linarith [sq_pos_of_pos hc]
    calc
      4 * |h| ^ 3 = (4 * |h|) * |h| ^ 2 := by ring
      _ ≤ c ^ 2 * |h| ^ 2 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg _)
      _ = (c * |h|) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (abs_nonneg h))).mp (le_trans hbound h4)

private lemma transport_hasDerivAt_of_gt_one {t₀ : ℝ} (ht₀ : 1 < t₀) :
    HasDerivAt (fun τ ↦ SobolevState.toL2 (transportState τ)) (-(transportGrad t₀)) t₀ := by
  have hgrad_zero : ∀ τ : ℝ, 1 < τ → transportGrad τ = 0 := by
    intro τ hτ
    apply Lp.ext_iff.mpr
    filter_upwards [MemLp.coeFn_toLp (transportGrad_memLp τ),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ae_restrict_mem measurableSet_Ioo] with s hs hz hmem
    dsimp only [transportGrad]
    rw [hs, hz, Pi.zero_apply]
    have hnot : ¬ τ < s := not_lt.mpr (lt_trans hmem.2 hτ).le
    simp [transportGradFun, hnot]
  have hstate_zero : ∀ τ : ℝ, 1 < τ → SobolevState.toL2 (transportState τ) = 0 := by
    intro τ hτ
    apply Lp.ext_iff.mpr
    filter_upwards [transportState_toL2_ae (by linarith : 0 ≤ τ),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ae_restrict_mem measurableSet_Ioo] with s hs hz hmem
    rw [hs, hz, Pi.zero_apply]
    have hle : s - τ ≤ 0 := by linarith [hmem.2]
    rw [max_eq_left hle]
    ext i; fin_cases i; simp
  rw [hgrad_zero t₀ ht₀, neg_zero]
  refine (hasDerivAt_const t₀ (0 : IntervalL2 0 1 1)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht₀] with τ hτ
  exact hstate_zero τ hτ

/-- The half-wave transport trajectory $\mathbf{x}(t, s) = \max(0, s - t)$ satisfies the
unregularized PDE solution predicate (`IsPDESolution`) for $\dot{x} = -\partial_s x$,
$x(t, 0) = 0$ on $[0, 1]$ almost everywhere. -/
theorem transport_isPDESolution :
    IsPDESolution dirichletLeftBoundaryParams transportDynamicsParams
      (transportState 0) transportState (fun t ↦ -(transportGrad t)) where
  in_domain := fun t _ ↦ transportState_inPDEDomain t
  ic := rfl
  ae_diff := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ HasDerivAt (fun τ ↦ SobolevState.toL2 (transportState τ))
        (-(transportGrad t)) t} ∩ Set.Ici (0 : ℝ) ⊆ ({0, 1} : Set ℝ) := by
      intro t ⟨hnot, hge⟩
      rcases eq_or_lt_of_le hge with rfl | hgt0
      · exact Or.inl rfl
      · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
        · exact False.elim (hnot (transport_hasDerivAt_of_mem_Ioo ⟨hgt0, hlt1⟩))
        · exact Or.inr rfl
        · exact False.elim (hnot (transport_hasDerivAt_of_gt_one hgt1))
    rw [Measure.restrict_apply' measurableSet_Ici]
    have hnull : volume ({0, 1} : Set ℝ) = 0 := by
      rw [Set.insert_eq]
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    exact measure_mono_null hsub hnull
  ae_eq := ae_of_all _ fun t ↦ (pdeRHS_transportState t).symm

/-- Existence form showing `transportState` satisfies the unregularized PDE solution predicate
`SatisfiesPDE` for $\dot{x} = -\partial_s x$, $x(t, 0) = 0$. -/
theorem transport_satisfiesPDE :
    SatisfiesPDE dirichletLeftBoundaryParams transportDynamicsParams
      (transportState 0) transportState :=
  (satisfiesPDE_iff ..).mpr ⟨fun t ↦ -(transportGrad t), transport_isPDESolution⟩

private lemma continuousOn_eq_const_on_Ioo_of_ae_eq {c a₁ b₁ : ℝ} (h₁ : a₁ < b₁)
    (hsub : Set.Ioo a₁ b₁ ⊆ Set.Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hae : ∀ᵐ s ∂volume.restrict (Set.Ioo a₁ b₁), f s = c) :
    ∀ s ∈ Set.Ioo a₁ b₁, f s = c := by
  intro s hs
  by_contra hne
  have hcont : ContinuousAt f s := hf.continuousAt (Icc_mem_nhds (hsub hs).1 (hsub hs).2)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont |f s - c|
    (abs_pos.mpr (sub_ne_zero.mpr hne))
  let u := max a₁ (s - r)
  let v := min b₁ (s + r)
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    exact ⟨⟨h₁, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
  have hsub_u : Set.Ioo u v ⊆ Set.Ioo a₁ b₁ := by
    intro y hy
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
  have hpos : 0 < volume (Set.Ioo u v) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hae_uv : ∀ᵐ y ∂volume.restrict (Set.Ioo u v), f y = c :=
    ae_restrict_of_ae_restrict_of_subset hsub_u hae
  have hne_uv : ∀ y ∈ Set.Ioo u v, f y ≠ c := by
    intro y hy heq
    have hy_ball : dist y s < r := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith [lt_of_lt_of_le hy.2 (min_le_right _ _)]
      · linarith [lt_of_le_of_lt (le_max_right _ _) hy.1]
    have hlt := hr hy_ball
    rw [heq, Real.dist_eq, abs_sub_comm] at hlt
    exact lt_irrefl _ hlt
  have hnull : volume (Set.Ioo u v) = 0 := by
    have hmeas_rest : volume.restrict (Set.Ioo a₁ b₁) {y : ℝ | f y ≠ c} = 0 := by
      rwa [← ae_iff]
    rw [Measure.restrict_apply' measurableSet_Ioo] at hmeas_rest
    refine measure_mono_null ?_ hmeas_rest
    intro y hy
    exact ⟨hne_uv y hy, hsub_u hy⟩
  exact hpos.ne' hnull

private lemma transportDx_not_in_Sobolev {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (d : SobolevState 0 1 0 1 0) :
    SobolevState.toL2 d ≠ -(transportGrad t) := by
  intro heq
  have hval_eq : IntervalH1.value d.x1 = -(transportGrad t) := by
    have hproj := congrArg IntervalL2.proj31 heq
    rw [SobolevState.toL2_def, map_add, map_add, IntervalL2.proj31_incl30,
      IntervalL2.proj31_incl31, IntervalL2.proj31_incl32, zero_add, add_zero] at hproj
    have hneg : IntervalL2.proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (-(transportGrad t)) =
        -(transportGrad t) := by
      rw [map_neg]
      congr 1
      apply Lp.ext_iff.mpr
      filter_upwards [IntervalL2.coeFn_proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0)
        (transportGrad t)] with s hs
      rw [hs]
      ext i; fin_cases i
      change (euclidProj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (transportGrad t s)) 0 = _
      rw [euclidProj31_apply]
      rfl
    rwa [hneg] at hproj
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (IntervalH1.contRep d.x1 s).ofLp 0 = -(if t < s then (1 : ℝ) else 0) := by
    filter_upwards [IntervalH1.value_ae_eq_contRep d.x1,
      Lp.coeFn_neg (transportGrad t),
      MemLp.coeFn_toLp (transportGrad_memLp t)] with s hs1 hneg hs2
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hs1
    have h2 := congrArg (fun u : IntervalL2 0 1 1 ↦ (u s).ofLp 0) hval_eq
    change (IntervalH1.value d.x1 s).ofLp 0 = _ at h1
    rw [h2, hneg, Pi.neg_apply, PiLp.neg_apply] at h1
    dsimp only [transportGrad] at h1
    rw [hs2] at h1
    simpa [transportGradFun] using h1.symm
  let g : ℝ → ℝ := fun s ↦ (IntervalH1.contRep d.x1 s).ofLp 0
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
      |>.comp_continuousOn (IntervalH1.continuousOn_contRep d.x1)
  have hg_left : ∀ s ∈ Set.Ioo 0 t, g s = 0 := by
    refine continuousOn_eq_const_on_Ioo_of_ae_eq ht.1
      (Set.Ioo_subset_Ioo le_rfl ht.2.le) hg_cont ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo le_rfl ht.2.le) hae,
      ae_restrict_mem measurableSet_Ioo] with s hs hmem
    dsimp only [g]
    rw [hs]
    split_ifs with hlt
    · exact absurd hlt hmem.2.not_gt
    · norm_num
  have hg_right : ∀ s ∈ Set.Ioo t 1, g s = -1 := by
    refine continuousOn_eq_const_on_Ioo_of_ae_eq ht.2
      (Set.Ioo_subset_Ioo ht.1.le le_rfl) hg_cont ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo ht.1.le le_rfl) hae,
      ae_restrict_mem measurableSet_Ioo] with s hs hmem
    dsimp only [g]
    rw [hs]
    split_ifs with hlt
    · rfl
    · exact absurd hmem.1 hlt
  have hgt_left : g t = 0 := by
    have hseq : Filter.Tendsto (fun n : ℕ ↦ t - t / ((n : ℝ) + 2)) Filter.atTop (nhds t) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hdiv
    have hmem_Icc : ∀ n : ℕ, t - t / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : t / ((n : ℝ) + 2) ≤ t := div_le_self ht.1.le (by linarith)
      have h2 : 0 ≤ t / ((n : ℝ) + 2) := div_nonneg ht.1.le hpos.le
      exact ⟨by linarith, by linarith [ht.2]⟩
    have hmem_Ioo : ∀ n : ℕ, t - t / ((n : ℝ) + 2) ∈ Set.Ioo 0 t := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : t / ((n : ℝ) + 2) < t := div_lt_self ht.1 (by linarith)
      have hgt0 : 0 < t / ((n : ℝ) + 2) := div_pos ht.1 hpos
      exact ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto (fun n : ℕ ↦ g (t - t / ((n : ℝ) + 2))) Filter.atTop (nhds (g t)) :=
      (hg_cont t (Set.Ioo_subset_Icc_self ht)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall hmem_Icc))
    have heq0 : (fun n : ℕ ↦ g (t - t / ((n : ℝ) + 2))) = fun _ ↦ 0 :=
      funext fun n ↦ hg_left _ (hmem_Ioo n)
    rw [heq0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hgt_right : g t = -1 := by
    have hseq : Filter.Tendsto (fun n : ℕ ↦ t + (1 - t) / ((n : ℝ) + 2)) Filter.atTop (nhds t) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 - t) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add hdiv
    have hmem_Icc : ∀ n : ℕ, t + (1 - t) / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1 : (1 - t) / ((n : ℝ) + 2) ≤ 1 - t := div_le_self h1t.le (by linarith)
      have h2 : 0 ≤ (1 - t) / ((n : ℝ) + 2) := div_nonneg h1t.le hpos.le
      exact ⟨by linarith [ht.1], by linarith⟩
    have hmem_Ioo : ∀ n : ℕ, t + (1 - t) / ((n : ℝ) + 2) ∈ Set.Ioo t 1 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hlt : (1 - t) / ((n : ℝ) + 2) < 1 - t := div_lt_self h1t (by linarith)
      have hgt0 : 0 < (1 - t) / ((n : ℝ) + 2) := div_pos h1t hpos
      exact ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto (fun n : ℕ ↦ g (t + (1 - t) / ((n : ℝ) + 2)))
        Filter.atTop (nhds (g t)) :=
      (hg_cont t (Set.Ioo_subset_Icc_self ht)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall hmem_Icc))
    have heq1 : (fun n : ℕ ↦ g (t + (1 - t) / ((n : ℝ) + 2))) = fun _ ↦ -1 :=
      funext fun n ↦ hg_right _ (hmem_Ioo n)
    rw [heq1] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  linarith

/-- Although `transportState` satisfies `SatisfiesPDE`, its spatial derivative
$\mathcal{D}\mathbf{x}$ does **not** satisfy the PIE because $\dot{\mathbf{x}}(t) =
-\mathbf{1}_{(t, 1)} \notin \mathrm{range}(\mathcal{T})$ for $t \in (0, 1)$. -/
theorem transport_satisfiesPDE_not_satisfiesPIE :
    ¬ SatisfiesPIE (piTOp 0 1 dirichletLeftBoundaryParams)
        (piAOp 0 1 dirichletLeftBoundaryParams transportDynamicsParams)
        (SobolevState.diffOp (transportState 0))
        (fun t ↦ SobolevState.diffOp (transportState t)) := by
  intro hpie
  obtain ⟨dxf, hdxf⟩ := (satisfiesPIE_iff ..).mp hpie
  have hae_eq : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      piTOp 0 1 dirichletLeftBoundaryParams (dxf t) = -(transportGrad t) := by
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ici (0 : ℝ) := fun _ ht ↦ ht.1.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdxf.ae_diff,
      ae_restrict_mem measurableSet_Ioo] with t hdiff ht
    have hdiff' : HasDerivAt (fun τ ↦ SobolevState.toL2 (transportState τ))
        (piTOp 0 1 dirichletLeftBoundaryParams (dxf t)) t := by
      refine (HasTDerivAt_iff ..).mp hdiff |>.congr_of_eventuallyEq ?_
      filter_upwards with τ
      exact (piTOp_diffOp 0 1 zero_lt_one isAdmissibleBC_dirichletLeft
        (transportState_inPDEDomain τ)).symm
    exact hdiff'.unique (transport_hasDerivAt_of_mem_Ioo ht)
  have hae_mem : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ piTOp 0 1 dirichletLeftBoundaryParams (dxf t) = -(transportGrad t) :=
    (ae_restrict_mem measurableSet_Ioo).and hae_eq
  rw [ae_iff] at hae_mem
  have hne_empty : {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
      piTOp 0 1 dirichletLeftBoundaryParams (dxf t) = -(transportGrad t)}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcompl : {t : ℝ | ¬ (t ∈ Set.Ioo (0 : ℝ) 1 ∧
        piTOp 0 1 dirichletLeftBoundaryParams (dxf t) = -(transportGrad t))} = Set.univ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun hm ↦ (Set.eq_empty_iff_forall_notMem.mp hemp t) hm
    rw [hcompl, Measure.restrict_apply_univ] at hae_mem
    have h1 : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp
    rw [h1] at hae_mem
    exact one_ne_zero hae_mem
  rcases hne_empty with ⟨t, ht_mem, ht_eq⟩
  rw [← toL2_piState 0 1 zero_lt_one dirichletLeftBoundaryParams (dxf t)] at ht_eq
  exact transportDx_not_in_Sobolev ht_mem _ ht_eq

/-- Moreover, `transportState` does not satisfy `SatisfiesRegularPDE`, proving that
`HasPDEDomainDeriv` is strictly stronger than `SatisfiesPDE`. -/
theorem transport_satisfiesPDE_not_regular :
    ¬ SatisfiesRegularPDE dirichletLeftBoundaryParams transportDynamicsParams
        (transportState 0) transportState := by
  intro hreg
  exact transport_satisfiesPDE_not_satisfiesPIE
    (regularPDESolution_to_satisfiesPIE 0 1 zero_lt_one isAdmissibleBC_dirichletLeft
      transportDynamicsParams hreg)

end Papers.arxiv_2212_08119
