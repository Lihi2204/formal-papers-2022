module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.Examples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Formalization Note 4 Counterexample: Square-Integrable Boundary Weight

This module constructs an explicit square-integrable, non-essentially-bounded boundary weight
$B_I(s) = \begin{bmatrix} 0 & s^{-1/4} \end{bmatrix} \in L_2^{1 \times 2}[0, 1] \setminus
L_\infty^{1 \times 2}[0, 1]$ and proves that the associated state-reconstruction operator
$\mathcal{T}_{\text{sing}}\hat{x}(s) = \int_0^1 \theta^{-1/4}\hat{x}(\theta)\,d\theta +
\int_0^s \hat{x}(\theta)\,d\theta$ does not belong to $[\Pi_3]_{1, 1}$ for any $L_\infty$
3-PI kernels $(R_0, R_1, R_2)$.

## Main declarations

- `sNegQuarterWeight`, `sNegQuarterBI`, `sNegQuarterL2`: singular weight $s^{-1/4}$ in
  $L_2[0, 1]$.
- `sNegQuarterBI_not_Linfty`: proof that `sNegQuarterWeight ∉ L_∞(0, 1)`.
- `sNegQuarterTOp`, `sNegQuarterTOp_diffOp`: boundary-induced state reconstruction operator and
  its identity on $W_1^1[0, 1]$ satisfying
  $u(0) = \int_0^1 \theta^{-1/4}\partial_s u(\theta)\,d\theta$.
- `sNegQuarter_not_threePIOp`: proof that `threePIOp R₀ R₁ R₂ ≠ sNegQuarterTOp` for all $L_\infty$
  kernels and `¬ IsThreePIOp sNegQuarterTOp`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section III (`\label{def:3PI}`, Definition 2): $[\Pi_3]_{p, q}$ operators require
    $L_\infty$ kernels.
  - Section IV.2: square-integrable boundary integral weight
    $B_I \in L_2[a, b]^{n_{BC} \times (n_{\mathbf{x}} + n_S)}$.

## Formalization notes

Supports Note 4 in `Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal
open MeasureTheory

private lemma lp_top_ae_norm_le_loc {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have hmeas := Lp.aestronglyMeasurable f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : α → E)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  have hne : eLpNormEssSup (f : α → E) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]
    exact Lp.eLpNorm_ne_top f
  exact ENNReal.toReal_mono hne hx

private lemma exists_of_ae_Ioo {a₁ b₁ : ℝ} (h₁ : a₁ < b₁) {P : ℝ → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Set.Ioo a₁ b₁), P s) :
    ∃ s ∈ Set.Ioo a₁ b₁, P s := by
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo a₁ b₁), s ∈ Set.Ioo a₁ b₁ ∧ P s :=
    (ae_restrict_mem measurableSet_Ioo).and h
  rw [ae_iff] at hae
  by_contra hnone
  push Not at hnone
  have hcompl : {s : ℝ | ¬ (s ∈ Set.Ioo a₁ b₁ ∧ P s)} = Set.univ := by
    ext s; simp only [Set.mem_ofPred_eq, not_and, Set.mem_univ, iff_true]
    exact hnone s
  rw [hcompl, Measure.restrict_apply_univ, Real.volume_Ioo] at hae
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h₁)).ne' hae

private def oneL2_01 : IntervalL2 0 1 1 :=
  IntervalL2.ofContinuousOn (fun _ ↦ EuclideanSpace.single 0 1) continuousOn_const

/-- Singular square-integrable operator weight $B_I(s) = \begin{bmatrix} 0 & s^{-1/4}
\end{bmatrix}$ on $(0, 1)$ for $n = (0, 1, 0)$. -/
def sNegQuarterWeight (s : ℝ) :
    EuclideanSpace ℝ (Fin (xdDim 0 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (euclidSingleCLM (0 : Fin 1)).comp ((s ^ (-1 / 4 : ℝ)) • euclidCoordCLM 1)

private lemma sNegQuarterWeight_apply (s : ℝ) (v : EuclideanSpace ℝ (Fin (xdDim 0 1 0))) :
    sNegQuarterWeight s v = EuclideanSpace.single 0 (s ^ (-1 / 4 : ℝ) * v.ofLp 1) := by
  ext i; fin_cases i
  simp [sNegQuarterWeight, euclidSingleCLM_apply, euclidCoordCLM_apply]

private lemma sNegQuarterWeight_norm_eq {s : ℝ} (hs : 0 < s) :
    ‖sNegQuarterWeight s‖ = s ^ (-1 / 4 : ℝ) := by
  have hrpos : 0 ≤ s ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hs.le _
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hrpos fun v ↦ ?_
    rw [sNegQuarterWeight_apply]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (s ^ (-1 / 4 : ℝ) * v.ofLp 1)‖ =
        |s ^ (-1 / 4 : ℝ) * v.ofLp 1| := by
      rw [PiLp.norm_single, Real.norm_eq_abs]
    rw [hnorm, abs_mul, abs_of_nonneg hrpos]
    refine mul_le_mul_of_nonneg_left ?_ hrpos
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin (xdDim 0 1 0))
  · let e₁ : EuclideanSpace ℝ (Fin (xdDim 0 1 0)) := EuclideanSpace.single 1 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hle := ContinuousLinearMap.unit_le_opNorm (sNegQuarterWeight s) e₁ he₁_norm.le
    rw [sNegQuarterWeight_apply] at hle
    simpa [e₁, abs_of_nonneg hrpos] using hle

private lemma sNegQuarterWeight_memLp :
    MemLp sNegQuarterWeight 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hcont : ContinuousOn sNegQuarterWeight (Set.Ioo (0 : ℝ) 1) := by
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ (-1 / 4 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      fun s hs ↦ (Real.continuousAt_rpow_const s (-1 / 4) (Or.inl hs.1.ne')).continuousWithinAt
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (xdDim 0 1 0))) ℝ
      (EuclideanSpace ℝ (Fin 1)) (euclidSingleCLM 0)).continuous.comp_continuousOn
      (hpow.smul continuousOn_const)
  have hmeas : AEStronglyMeasurable sNegQuarterWeight (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hsq_int : IntervalIntegrable (fun s : ℝ ↦ ‖sNegQuarterWeight s‖ ^ 2) volume 0 1 := by
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hpow_int.congr ?_
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    dsimp only
    rw [sNegQuarterWeight_norm_eq hs.1, ← Real.rpow_natCast (s ^ (-1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hs.1.le]
    norm_num
  have hmem : MemLp (fun s ↦ ‖sNegQuarterWeight s‖) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas.norm).mpr ?_
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (by simpa [Real.norm_eq_abs, sq_abs] using hsq_int)
  exact hmem.mono' hmeas (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- The square-integrable boundary weight $B_I \in L_2^{1 \times 2}[0, 1]$ corresponding to
$x(0) = \int_0^1 s^{-1/4}\partial_s x(s)\,ds$. -/
def sNegQuarterBI : IntervalL2Matrix 0 1 1 (xdDim 0 1 0) :=
  sNegQuarterWeight_memLp.toLp sNegQuarterWeight

private def sNegQuarterScalarFun (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (s ^ (-1 / 4 : ℝ))

private lemma sNegQuarterScalarFun_memLp :
    MemLp sNegQuarterScalarFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hcont : ContinuousOn sNegQuarterScalarFun (Set.Ioo (0 : ℝ) 1) := by
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ (-1 / 4 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      fun s hs ↦ (Real.continuousAt_rpow_const s (-1 / 4) (Or.inl hs.1.ne')).continuousWithinAt
    have hfn : sNegQuarterScalarFun = fun s ↦ euclidSingleCLM (0 : Fin 1) (s ^ (-1 / 4 : ℝ)) := by
      funext s; simp [sNegQuarterScalarFun, euclidSingleCLM_apply]
    rw [hfn]
    exact (euclidSingleCLM (0 : Fin 1)).continuous.comp_continuousOn hpow
  have hmeas : AEStronglyMeasurable sNegQuarterScalarFun
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hsq_int : IntervalIntegrable (fun s : ℝ ↦ ‖sNegQuarterScalarFun s‖ ^ 2) volume 0 1 := by
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hpow_int.congr ?_
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hr : ‖sNegQuarterScalarFun s‖ = s ^ (-1 / 4 : ℝ) := by
      simp [sNegQuarterScalarFun, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    dsimp only
    rw [hr, ← Real.rpow_natCast (s ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hs.1.le]
    norm_num
  have hmem : MemLp (fun s ↦ ‖sNegQuarterScalarFun s‖) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas.norm).mpr ?_
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (by simpa [Real.norm_eq_abs, sq_abs] using hsq_int)
  exact hmem.mono' hmeas (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- Scalar $L_2[0, 1]$ kernel vector $q(s) = s^{-1/4}$. -/
def sNegQuarterL2 : IntervalL2 0 1 1 :=
  sNegQuarterScalarFun_memLp.toLp sNegQuarterScalarFun

/-- `sNegQuarterWeight` (and hence `sNegQuarterBI`) is unbounded near $0$ and therefore does not
belong to $L_\infty[0, 1]$. -/
theorem sNegQuarterBI_not_Linfty :
    ¬ MemLp sNegQuarterWeight ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  intro hmem
  let C := (eLpNorm sNegQuarterWeight ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal
  have hC_def : C =
      (eLpNormEssSup sNegQuarterWeight (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal := by
    dsimp only [C]
    rw [eLpNorm_exponent_top hmem.aestronglyMeasurable]
  have hC : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ‖sNegQuarterWeight s‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := sNegQuarterWeight)
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))] with s hs
    have hne : eLpNormEssSup sNegQuarterWeight (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]
      exact hmem.eLpNorm_ne_top
    rw [hC_def]
    simpa using ENNReal.toReal_mono hne hs
  let M := max C 1 + 1
  let ε := min (1 / 2 : ℝ) (M ^ (-4 : ℝ))
  have hM : 1 < M := by linarith [le_max_right C 1]
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hsub : Set.Ioo 0 ε ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo le_rfl (le_trans (min_le_left _ _) (by norm_num))
  obtain ⟨s, hs, hsC⟩ := exists_of_ae_Ioo hε_pos (ae_restrict_of_ae_restrict_of_subset hsub hC)
  rw [sNegQuarterWeight_norm_eq hs.1] at hsC
  have hs_lt : s < M ^ (-4 : ℝ) := lt_of_lt_of_le hs.2 (min_le_right _ _)
  have h14 : s ^ (1 / 4 : ℝ) ≤ M ^ (-1 : ℝ) := by
    calc
      s ^ (1 / 4 : ℝ) ≤ (M ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hs.1.le hs_lt.le (by norm_num)
      _ = M ^ (-1 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
  have hprod_eq : s ^ (1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hs.1]
    norm_num
  have hCM : C < M := by linarith [le_max_left C 1]
  have hprod_lt : s ^ (1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) < 1 := by
    calc
      s ^ (1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) ≤ M ^ (-1 : ℝ) * C :=
        mul_le_mul h14 hsC (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (by positivity) _)
      _ < M ^ (-1 : ℝ) * M :=
        mul_lt_mul_of_pos_left hCM (Real.rpow_pos_of_pos (by positivity) _)
      _ = 1 := by
        rw [Real.rpow_neg_one, inv_mul_cancel₀ (by linarith)]
  linarith

private def eyeLinfty2_01 : IntervalLinfty2 0 1 1 1 :=
  IntervalLinfty2.ofContinuousOn (a := 0) (b := 1)
    (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) continuousOn_const

/-- State reconstruction operator $\mathcal{T}_{\text{sing}}\hat{x}(s) = \int_0^1 \theta^{-1/4}
\hat{x}(\theta)\,d\theta + \int_0^s \hat{x}(\theta)\,d\theta$ induced by $B_I(s) =
[0\ s^{-1/4}] \in L_2 \setminus L_\infty$. -/
def sNegQuarterTOp : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 :=
  (innerSL ℝ sNegQuarterL2).smulRight oneL2_01 + volterraLowerCLM eyeLinfty2_01

private lemma inner_euclid1_eq (x y : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ)]
  simp [dotProduct, mul_comm]

/-- Action of `sNegQuarterTOp` on $\partial_s u$ for $u \in W_1^1[0, 1]$ satisfying the $L_2$
boundary condition $u(0) = \int_0^1 \theta^{-1/4}\partial_s u(\theta)\,d\theta$. -/
theorem sNegQuarterTOp_diffOp {u : IntervalH1 0 1 1}
    (hbc : IntervalH1.evalLeft u =
      ∫ θ in (0 : ℝ)..1, (sNegQuarterL2 θ 0) • IntervalH1.deriv u θ) :
    sNegQuarterTOp (IntervalH1.deriv u) = IntervalH1.value u := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  apply Lp.ext_iff.mpr
  have hconst_eval : (innerSL ℝ sNegQuarterL2) (IntervalH1.deriv u) =
      (IntervalH1.evalLeft u).ofLp 0 := by
    have hint : IntervalIntegrable (fun θ ↦ (sNegQuarterL2 θ 0) • IntervalH1.deriv u θ)
        volume 0 1 := by
      have h1 := L2.integrable_inner (𝕜 := ℝ) sNegQuarterL2 (IntervalH1.deriv u)
      have h2 : (fun θ ↦ inner ℝ (sNegQuarterL2 θ) (IntervalH1.deriv u θ)) =
          fun θ ↦ (sNegQuarterL2 θ 0) * ((IntervalH1.deriv u θ).ofLp 0) := by
        funext θ
        rw [inner_euclid1_eq]
      have hint_on : Integrable (fun θ ↦ (sNegQuarterL2 θ 0) *
          ((IntervalH1.deriv u θ).ofLp 0)) (volume.restrict (Set.Ioo 0 1)) := by
        rw [← h2]
        exact h1
      have hclm : (fun θ ↦ (sNegQuarterL2 θ 0) • IntervalH1.deriv u θ) =
          fun θ ↦ ((sNegQuarterL2 θ 0) * ((IntervalH1.deriv u θ).ofLp 0)) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        funext θ; ext i; fin_cases i; simp
      rw [hclm]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (hint_on.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    have heval := congrArg (euclidCoordCLM (0 : Fin 1)) hbc
    have hcomm := ((euclidCoordCLM 0).intervalIntegral_comp_comm hint).symm
    rw [hcomm, euclidCoordCLM_apply] at heval
    rw [innerSL_apply_apply, IntervalL2.inner_eq_intervalIntegral zero_le_one, heval]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with θ _
    rw [inner_euclid1_eq, euclidCoordCLM_apply]
    rfl
  have hK := Measure.ae_ae_of_ae_prod
    (IntervalLinfty2.coeFn_ofContinuousOn (a := 0) (b := 1)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) continuousOn_const)
  filter_upwards [Lp.coeFn_add ((innerSL ℝ sNegQuarterL2).smulRight oneL2_01
      (IntervalH1.deriv u)) _,
    Lp.coeFn_smul ((innerSL ℝ sNegQuarterL2) (IntervalH1.deriv u)) oneL2_01,
    IntervalL2.coeFn_ofContinuousOn (fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1)
      continuousOn_const,
    coeFn_volterraLowerCLM eyeLinfty2_01 (IntervalH1.deriv u),
    hK,
    IntervalH1.value_ae_eq_taylor zero_le_one u,
    ae_restrict_mem measurableSet_Ioo] with s hadd hsm hone hvolt hKs htay hmem
  rw [sNegQuarterTOp, add_apply, hadd, Pi.add_apply]
  change (((innerSL ℝ sNegQuarterL2) (IntervalH1.deriv u)) • oneL2_01) s +
      (volterraLowerCLM eyeLinfty2_01 (IntervalH1.deriv u)) s = _
  have hone' : oneL2_01 s = EuclideanSpace.single (0 : Fin 1) 1 := hone
  rw [hsm, Pi.smul_apply, hone', hconst_eval, hvolt, htay]
  have hleft : (IntervalH1.evalLeft u).ofLp 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
      IntervalH1.evalLeft u := by
    ext i; fin_cases i; simp
  have hright : ∫ θ in (0 : ℝ)..s, eyeLinfty2_01 (s, θ) (IntervalH1.deriv u θ) =
      ∫ θ in (0 : ℝ)..s, IntervalH1.deriv u θ := by
    rw [intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo le_rfl hmem.2.le) hKs] with θ hθ
    have hθ' : eyeLinfty2_01 (s, θ) = matrixToEuclideanCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) := hθ
    rw [hθ', matrixToEuclideanCLM_one, ContinuousLinearMap.id_apply]
  rw [hleft, hright]

/-- For every choice of $L_\infty$ 3-PI kernels $(R_0, R_1, R_2)$, `threePIOp R₀ R₁ R₂` differs
from `sNegQuarterTOp`; hence `sNegQuarterTOp ∉ [Π_3]_{1, 1}`. -/
theorem sNegQuarter_not_threePIOp :
    (∀ (R₀ : IntervalLinfty 0 1 1 1) (R₁ R₂ : IntervalLinfty2 0 1 1 1),
      threePIOp R₀ R₁ R₂ ≠ sNegQuarterTOp) ∧
    ¬ IsThreePIOp sNegQuarterTOp := by
  have hmain : ∀ (R₀ : IntervalLinfty 0 1 1 1) (R₁ R₂ : IntervalLinfty2 0 1 1 1),
      threePIOp R₀ R₁ R₂ ≠ sNegQuarterTOp := by
    intro R₀ R₁ R₂ hEq
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    let ε := min (1 / 4 : ℝ) ((1 / (‖R₁‖ + 2)) ^ 4)
    have hε_pos : 0 < ε := lt_min (by norm_num) (pow_pos (by positivity) 4)
    have hε_le : ε ≤ 1 / 4 := min_le_left _ _
    let vFun : ℝ → EuclideanSpace ℝ (Fin 1) :=
      (Set.Ioo (0 : ℝ) ε).indicator (fun _ ↦ EuclideanSpace.single 0 1)
    have hv_memLp : MemLp vFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hmeas : AEStronglyMeasurable vFun (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable)
      refine (memLp_top_of_bound hmeas 1 (Filter.Eventually.of_forall fun s ↦ ?_)).mono_exponent
        le_top
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) ε
      · simp [vFun, hs]
      · simp [vFun, hs]
    let v : IntervalL2 0 1 1 := hv_memLp.toLp vFun
    have hv_apply := congrArg (fun P ↦ P v) hEq
    have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo (by norm_num) le_rfl
    have hinner_val : inner ℝ sNegQuarterL2 v = (4 / 3 : ℝ) * ε ^ (3 / 4 : ℝ) := by
      rw [IntervalL2.inner_eq_intervalIntegral zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ θ in Set.Ioo (0 : ℝ) 1, inner ℝ (sNegQuarterL2 θ) (v θ) =
          ∫ θ in Set.Ioo (0 : ℝ) ε, θ ^ (-1 / 4 : ℝ) := by
        have h12 : ∫ θ in Set.Ioo (0 : ℝ) 1, inner ℝ (sNegQuarterL2 θ) (v θ) =
            ∫ θ in Set.Ioo (0 : ℝ) 1,
              (Set.Ioo (0 : ℝ) ε).indicator (fun θ ↦ θ ^ (-1 / 4 : ℝ)) θ := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hv_memLp,
            MemLp.coeFn_toLp sNegQuarterScalarFun_memLp,
            ae_restrict_mem measurableSet_Ioo] with θ hvθ hqθ _
          dsimp only [sNegQuarterL2, v]
          rw [hvθ, hqθ, inner_euclid1_eq]
          by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) ε
          · simp [vFun, sNegQuarterScalarFun, hθ]
          · simp [vFun, hθ]
        rw [h12, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
        have hinter : Set.Ioo (0 : ℝ) ε ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) ε :=
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (by linarith))
        rw [hinter]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_pos.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 4)),
        show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
      ring
    have hK_prod := Measure.ae_ae_of_ae_prod
      (IntervalLinfty2.coeFn_ofContinuousOn (a := 0) (b := 1)
        (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) continuousOn_const)
    have hR1_prod := Measure.ae_ae_of_ae_prod (lp_top_ae_norm_le_loc R₁)
    have hae_s : ∀ᵐ s ∂volume.restrict (Set.Ioo (1 / 2 : ℝ) 1),
        (4 / 3 : ℝ) * ε ^ (3 / 4 : ℝ) + ε ≤ ‖R₁‖ * ε := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (coeFn_threePIOp R₀ R₁ R₂ v),
        ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_add ((innerSL ℝ sNegQuarterL2).smulRight oneL2_01 v)
            (volterraLowerCLM eyeLinfty2_01 v)),
        ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_smul ((innerSL ℝ sNegQuarterL2) v) oneL2_01),
        ae_restrict_of_ae_restrict_of_subset hsub
          (IntervalL2.coeFn_ofContinuousOn (fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1)
            continuousOn_const),
        ae_restrict_of_ae_restrict_of_subset hsub (coeFn_volterraLowerCLM eyeLinfty2_01 v),
        ae_restrict_of_ae_restrict_of_subset hsub hK_prod,
        ae_restrict_of_ae_restrict_of_subset hsub hR1_prod,
        ae_restrict_of_ae_restrict_of_subset hsub (MemLp.coeFn_toLp hv_memLp),
        ae_restrict_mem measurableSet_Ioo] with s h3pi hsadd hsm hone hvolt hKs hR1s hvs hsmem
      have hEq_s : (threePIOp R₀ R₁ R₂ v) s = (sNegQuarterTOp v) s :=
        congrArg (fun u : IntervalL2 0 1 1 ↦ u s) hv_apply
      have hRHS_val : (sNegQuarterTOp v s).ofLp 0 = (4 / 3 : ℝ) * ε ^ (3 / 4 : ℝ) + ε := by
        rw [sNegQuarterTOp, add_apply, hsadd, Pi.add_apply]
        change (((innerSL ℝ sNegQuarterL2) v • oneL2_01) s +
          volterraLowerCLM eyeLinfty2_01 v s).ofLp 0 = _
        have hone' : oneL2_01 s = EuclideanSpace.single (0 : Fin 1) 1 := hone
        rw [PiLp.add_apply, hsm, Pi.smul_apply, hone', hvolt]
        have hI_volt : ∫ θ in (0 : ℝ)..s, eyeLinfty2_01 (s, θ) (v θ) =
            EuclideanSpace.single 0 ε := by
          have hsub_s : Set.Ioo 0 s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo le_rfl hsmem.2.le
          rw [intervalIntegral.integral_of_le (by linarith [hsmem.1]), integral_Ioc_eq_integral_Ioo]
          have hcongr_v : ∫ θ in Set.Ioo 0 s, eyeLinfty2_01 (s, θ) (v θ) =
              ∫ θ in Set.Ioo 0 s, vFun θ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_s hKs,
              ae_restrict_of_ae_restrict_of_subset hsub_s (MemLp.coeFn_toLp hv_memLp)] with
              θ hKθ hvθ
            have hKθ' : eyeLinfty2_01 (s, θ) =
                matrixToEuclideanCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) := hKθ
            rw [hKθ', matrixToEuclideanCLM_one, ContinuousLinearMap.id_apply, hvθ]
          rw [hcongr_v]
          have hinter : Set.Ioo (0 : ℝ) ε ∩ Set.Ioo (0 : ℝ) s = Set.Ioo (0 : ℝ) ε :=
            Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (by linarith [hsmem.1]))
          rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            hinter, integral_const, Measure.real_def, Measure.restrict_apply_univ,
            Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hε_pos.le]
          ext i; fin_cases i; simp
        rw [hI_volt, PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply, hinner_val]
        simp
      have hRHS_norm : (4 / 3 : ℝ) * ε ^ (3 / 4 : ℝ) + ε ≤ ‖sNegQuarterTOp v s‖ := by
        have h1 := PiLp.norm_apply_le (sNegQuarterTOp v s) (0 : Fin 1)
        rw [hRHS_val, Real.norm_eq_abs] at h1
        exact le_trans (le_abs_self _) h1
      have hLHS_norm : ‖threePIOp R₀ R₁ R₂ v s‖ ≤ ‖R₁‖ * ε := by
        have hvs_zero : v s = 0 := by
          have hs_not : s ∉ Set.Ioo (0 : ℝ) ε := by
            intro hmem
            linarith [hsmem.1, hmem.2]
          rw [hvs]
          simp [vFun, hs_not]
        have hupper_zero : ∫ θ in s..1, R₂ (s, θ) (v θ) = 0 := by
          rw [intervalIntegral.integral_of_le hsmem.2.le, integral_Ioc_eq_integral_Ioo]
          have hsub_s1 : Set.Ioo s 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
            Set.Ioo_subset_Ioo (by linarith [hsmem.1]) le_rfl
          have hae0 : ∀ᵐ θ ∂volume.restrict (Set.Ioo s 1), R₂ (s, θ) (v θ) = 0 := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_s1
                (MemLp.coeFn_toLp hv_memLp),
              ae_restrict_mem measurableSet_Ioo] with θ hvθ hθm
            have hθ_not : θ ∉ Set.Ioo (0 : ℝ) ε := by
              intro hmem
              linarith [hsmem.1, hθm.1, hmem.2]
            rw [hvθ]
            simp [vFun, hθ_not]
          rw [integral_congr_ae hae0, integral_zero]
        rw [h3pi, hvs_zero, map_zero, zero_add, hupper_zero, add_zero,
          intervalIntegral.integral_of_le (by linarith [hsmem.1]), integral_Ioc_eq_integral_Ioo]
        have hsub_s : Set.Ioo 0 s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo le_rfl hsmem.2.le
        have hint_bnd : Integrable (fun θ ↦ (Set.Ioo (0 : ℝ) ε).indicator (fun _ ↦ ‖R₁‖) θ)
            (volume.restrict (Set.Ioo 0 s)) :=
          (integrable_const _).indicator measurableSet_Ioo
        have hae_bnd : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 s),
            ‖R₁ (s, θ) (v θ)‖ ≤ (Set.Ioo (0 : ℝ) ε).indicator (fun _ ↦ ‖R₁‖) θ := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_s hR1s,
            ae_restrict_of_ae_restrict_of_subset hsub_s (MemLp.coeFn_toLp hv_memLp)] with
            θ hR1θ hvθ
          refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
          rw [hvθ]
          by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) ε
          · simp only [vFun, Set.indicator_of_mem hθ, PiLp.norm_single, Real.norm_eq_abs, abs_one,
              mul_one]
            exact hR1θ
          · simp [vFun, hθ]
        calc
          ‖∫ θ in Set.Ioo 0 s, R₁ (s, θ) (v θ)‖
              ≤ ∫ θ in Set.Ioo 0 s, ‖R₁ (s, θ) (v θ)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ θ in Set.Ioo 0 s, (Set.Ioo (0 : ℝ) ε).indicator (fun _ ↦ ‖R₁‖) θ :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  hint_bnd hae_bnd
          _ = ‖R₁‖ * ε := by
                have hinter : Set.Ioo (0 : ℝ) ε ∩ Set.Ioo (0 : ℝ) s = Set.Ioo (0 : ℝ) ε :=
                  Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (by linarith [hsmem.1]))
                rw [integral_indicator measurableSet_Ioo,
                  Measure.restrict_restrict measurableSet_Ioo, hinter, integral_const,
                  Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
                  sub_zero, ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, mul_comm]
      rw [hEq_s] at hLHS_norm
      exact le_trans hRHS_norm hLHS_norm
    obtain ⟨_, _, hineq⟩ := exists_of_ae_Ioo (by norm_num : (1 / 2 : ℝ) < 1) hae_s
    have hdiv : (4 / 3 : ℝ) * ε ^ (3 / 4 : ℝ) ≤ ‖R₁‖ * ε := by linarith
    have hsplit : ε = ε ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hε_pos]
      norm_num
    have hε34 : 0 < ε ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hε_pos _
    have hq_le : (4 / 3 : ℝ) ≤ ‖R₁‖ * ε ^ (1 / 4 : ℝ) := by
      conv_rhs at hdiv => rw [hsplit]
      have hsub' : (4 / 3 : ℝ) * ε ^ (3 / 4 : ℝ) ≤ (‖R₁‖ * ε ^ (1 / 4 : ℝ)) * ε ^ (3 / 4 : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hsub' hε34
    have hε14_le : ε ^ (1 / 4 : ℝ) ≤ 1 / (‖R₁‖ + 2) := by
      have hpow4 : ε ≤ (1 / (‖R₁‖ + 2)) ^ 4 := min_le_right _ _
      have hr : ε ^ (1 / 4 : ℝ) ≤ ((1 / (‖R₁‖ + 2)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hε_pos.le (by simpa using hpow4) (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hr
    have hprod_lt : ‖R₁‖ * ε ^ (1 / 4 : ℝ) < 1 := by
      have h1 : ‖R₁‖ * ε ^ (1 / 4 : ℝ) ≤ ‖R₁‖ * (1 / (‖R₁‖ + 2)) :=
        mul_le_mul_of_nonneg_left hε14_le (norm_nonneg _)
      have h2 : ‖R₁‖ * (1 / (‖R₁‖ + 2)) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith [norm_nonneg R₁])]
        linarith
      exact lt_of_le_of_lt h1 h2
    linarith
  refine ⟨hmain, ?_⟩
  rw [isThreePIOp_iff]
  rintro ⟨R₀, R₁, R₂, _, _, hEq⟩
  exact hmain R₀ R₁ R₂ hEq.symm

end Papers.arxiv_2212_08119
