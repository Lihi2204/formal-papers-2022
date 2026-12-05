module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria T. Nowak, Paweł Sobolewski, and
   Andrzej Sołtysiak, "Schmidt subspaces of Hankel operators", arXiv:2205.09105v1,
   https://arxiv.org/abs/2205.09105v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09105.Defs
public import PaperLib.Analysis.DeBrangesRovnyak.Basic
public import PaperLib.Analysis.DeBrangesRovnyak.ExtremeSymbol
public import PaperLib.Analysis.DeBrangesRovnyak.OperatorRange

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Range of Conjugated Hankel Operators in de Branges–Rovnyak Spaces

Formalizes Section 2 (Theorem 1) of Nowak, Sobolewski, and Sołtysiak,
*Schmidt subspaces of Hankel operators* (`arXiv:2205.09105`).

## Main declarations

- `Papers.«arxiv-2205.09105».mem_range_toHardy_iff_adjoint_mem_range_coSpace`,
  `Papers.«arxiv-2205.09105».norm_sq_deBrangesRovnyak_eq`: characterization of $\mathcal{H}(b)$
  via $\mathcal{H}(\bar{b})$ and $\|g\|_b^2 = \|g\|_2^2 + \|T_{\bar{b}} g\|_{\bar{b}}^2$.
- `Papers.«arxiv-2205.09105».adjoint_analyticToeplitz_hankelConj_hankel_conj`,
  `Papers.«arxiv-2205.09105».projection_one_sub_sq_mem_range_coSpace`:
  $T_{\bar{b}}(C H_{\bar{b}} f) = -P_+((1 - |b|^2) C f)$ and membership in $\mathcal{H}(\bar{b})$.
- `Papers.«arxiv-2205.09105».hankelConj_hankel_conj_mem_range_toHardy`,
  `Papers.«arxiv-2205.09105».hankelConjToDeBrangesRovnyak`,
  `Papers.«arxiv-2205.09105».toHardy_hankelConjToDeBrangesRovnyak`,
  `Papers.«arxiv-2205.09105».norm_hankelConjToDeBrangesRovnyak_le`: Theorem 1 (first part) and
  the lifted contractive anti-linear operator $C H_{\bar{b}} : H^2 \to \mathcal{H}(b)$.
- `Papers.«arxiv-2205.09105».hankelConjToDeBrangesRovnyak_reproducingKernel`:
  $C H_{\bar{b}} k_\lambda = Q_\lambda^b$.
- `Papers.«arxiv-2205.09105».log_norm_integrable_of_hardySpace_ne_zero`,
  `Papers.«arxiv-2205.09105».backwardShift_comp_adjoint_add_rankOne`,
  `Papers.«arxiv-2205.09105».backwardShift_reproducingKernel_zero`,
  `Papers.«arxiv-2205.09105».dense_span_diffQuotientSymbol_of_mem_extremePoints`,
  `Papers.«arxiv-2205.09105».dense_range_hankelConjToDeBrangesRovnyak_of_mem_extremePoints`,
  `Papers.«arxiv-2205.09105».surjective_hankelConjToDeBrangesRovnyak_of_isInnerElement`:
  completeness of $\{Q_\lambda^b\}$ for extreme $b$, Theorem 1 (second part), and inner
  surjectivity.

## Source correspondence

- `main.tex` (`arXiv:2205.09105`), Section 2 (lines 199–298):
  - Eq. `(\ref{norm})` (lines 243–250): `mem_range_toHardy_iff_adjoint_mem_range_coSpace`,
    `norm_sq_deBrangesRovnyak_eq`.
  - Lines 251–275: `adjoint_analyticToeplitz_hankelConj_hankel_conj`,
    `projection_one_sub_sq_mem_range_coSpace`, `hankelConj_hankel_conj_mem_range_toHardy`,
    `hankelConjToDeBrangesRovnyak`, `surjective_hankelConjToDeBrangesRovnyak_of_isInnerElement`.
  - Eq. `(\ref{four})` (lines 277–286): `hankelConjToDeBrangesRovnyak_reproducingKernel`.
  - Theorem 1 (lines 237–240, 287–298): `dense_span_diffQuotientSymbol_of_mem_extremePoints`,
    `dense_range_hankelConjToDeBrangesRovnyak_of_mem_extremePoints`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap DeBrangesRovnyak Filter InnerProductSpace MeasureTheory Metric
open Set Submodule TauCeti Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2205_09105

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev HInfty := HInftyBanachAlg (ball (0 : ℂ) 1)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
private lemma smul_smul_L2 (a b : LinfT) (f : L2T) : a • (b • f) = (a * b) • f := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← comp_apply,
    Lp.multiplicationOperator_comp_multiplicationOperator, Lp.multiplicationOperator_apply]
private lemma smul_comm_L2 (a b : LinfT) (f : L2T) : a • (b • f) = b • (a • f) := by
  rw [smul_smul_L2, mul_comm, ← smul_smul_L2]
private lemma one_smul_L2 (f : L2T) : (1 : LinfT) • f = f := by
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae (1 : LinfT) f,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hm h1
  rw [Lp.multiplicationOperator_apply] at hm; rw [hm, h1, Pi.one_apply, one_smul]
private lemma sub_smul_L2 (a b : LinfT) (f : L2T) : (a - b) • f = a • f - b • f := by
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae (a - b) f, Lp.multiplicationOperator_ae a f,
    Lp.multiplicationOperator_ae b f, Lp.coeFn_sub (a • f) (b • f), Lp.coeFn_sub a b]
    with t h1 h2 h3 h4 h5
  rw [Lp.multiplicationOperator_apply] at h1 h2 h3
  rw [h1, h4, Pi.sub_apply, h2, h3, h5, Pi.sub_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    sub_mul]
private lemma inner_smul_L2_right (a : LinfT) (f g : L2T) : ⟪f, a • g⟫_ℂ = ⟪star a • f, g⟫_ℂ := by
  rw [← Lp.multiplicationOperator_apply, ← adjoint_inner_left, Lp.adjoint_multiplicationOperator,
    Lp.multiplicationOperator_apply]
private lemma norm_fourierLp_smul (n : ℤ) (f : L2T) : ‖fourierLp (T := 1) ∞ n • f‖ = ‖f‖ := by
  rw [← Lp.multiplicationOperator_apply,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (TauCeti.ae_norm_fourierLp_eq_one ∞ n)]
private lemma coe_analyticToeplitz (b : HInfty) (h : HardySpace) :
    ((analyticToeplitz b h : HardySpace) : L2T) = (hInftyBoundaryEquiv b : LinfT) • (h : L2T) := by
  rw [analyticToeplitz_def,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hInftyBoundaryEquiv b).2,
    Lp.multiplicationOperator_apply]
private lemma norm_analyticToeplitz_le_one {b : HInfty} (hb : b ∈ closedBall 0 1) :
    ‖analyticToeplitz b‖ ≤ 1 := (norm_analyticToeplitz b).trans_le (mem_closedBall_zero_iff.mp hb)
private lemma adjoint_sqrt_coDefectOp (b : HInfty) :
    (CFC.sqrt (coDefectOp b))† = CFC.sqrt (coDefectOp b) := ContinuousLinearMap.adjoint_sqrt _
private lemma sqrt_coDefectOp_comp_sqrt_coDefectOp {b : HInfty} (hb : b ∈ closedBall 0 1) :
    CFC.sqrt (coDefectOp b) ∘L CFC.sqrt (coDefectOp b) = coDefectOp b :=
  ContinuousLinearMap.sqrt_comp_sqrt (coDefectOp_nonneg hb)
private lemma adjoint_comp_sqrt_defectOp {b : HInfty} (hb : b ∈ closedBall 0 1) :
    (analyticToeplitz b)† ∘L CFC.sqrt (defectOp b) =
      CFC.sqrt (coDefectOp b) ∘L (analyticToeplitz b)† := by
  rw [defectOp_def, coDefectOp_def]
  exact ContinuousLinearMap.adjoint_comp_sqrt_one_sub_comp_adjoint (norm_analyticToeplitz_le_one hb)
private lemma sqrt_defectOp_comp_analyticToeplitz {b : HInfty} (hb : b ∈ closedBall 0 1) :
    CFC.sqrt (defectOp b) ∘L analyticToeplitz b =
      analyticToeplitz b ∘L CFC.sqrt (coDefectOp b) := by
  rw [defectOp_def, coDefectOp_def]
  exact ContinuousLinearMap.sqrt_one_sub_comp_adjoint_comp (norm_analyticToeplitz_le_one hb)
private lemma norm_sqrt_defectOp_sq {b : HInfty} (hb : b ∈ closedBall 0 1) (v : HardySpace) :
    ‖CFC.sqrt (defectOp b) v‖ ^ 2 = ‖v‖ ^ 2 - ‖((analyticToeplitz b)†) v‖ ^ 2 := by
  have hsa : IsSelfAdjoint (CFC.sqrt (defectOp b)) := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← comp_apply (f := CFC.sqrt (defectOp b)), sqrt_defectOp_comp_sqrt_defectOp hb, defectOp_apply,
    inner_sub_left, map_sub, inner_self_eq_norm_sq, ← adjoint_inner_right (analyticToeplitz b),
    inner_self_eq_norm_sq]
private lemma norm_sqrt_coDefectOp_sq {b : HInfty} (hb : b ∈ closedBall 0 1) (u : HardySpace) :
    ‖CFC.sqrt (coDefectOp b) u‖ ^ 2 = ‖u‖ ^ 2 - ‖analyticToeplitz b u‖ ^ 2 := by
  have hsa : IsSelfAdjoint (CFC.sqrt (coDefectOp b)) := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← comp_apply (f := CFC.sqrt (coDefectOp b)), sqrt_coDefectOp_comp_sqrt_coDefectOp hb,
    coDefectOp_def, sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    inner_self_eq_norm_sq, adjoint_inner_left, inner_self_eq_norm_sq]
private lemma integrable_norm_sq_L2 (u : L2T) : Integrable (fun t : UnitAddCircle ↦ ‖u t‖ ^ 2) μT :=
  (Lp.memLp u).norm.integrable_sq
private lemma one_sub_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (T : E →L[ℂ] E) (x : E) : ((1 : E →L[ℂ] E) - c • T) x = x - c • T x := by
  rw [sub_apply, one_apply_eq_self, smul_apply]
private lemma norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) (x : E) (n : ℕ) : ‖(T ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    exact (T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans ih)
private lemma adjoint_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (n : ℕ) : (T†) ^ n = (T ^ n)† := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_def, adjoint_id]
  | succ k ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      adjoint_comp, ih]
private lemma eq_of_isUnit_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} (hA : IsUnit A) {x y : E} (h : A x = A y) : x = y := by
  have hmul : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hA
  simpa only [← comp_apply, ← ContinuousLinearMap.mul_def, hmul, one_apply_eq_self] using
    congrArg (fun z ↦ (Ring.inverse A) z) h

private lemma operator_eq_one_of_sandwich {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ι : E →L[ℂ] F) (hι_inj : Function.Injective ι) (X : E →L[ℂ] E) (v₀ : E) (S S' D : F →L[ℂ] F)
    (hX : ι ∘L X = S ∘L ι) (hD : ι ∘L ι† = D) (hS : S† = S')
    (hid : S ∘L D ∘L S' + rankOne ℂ (ι v₀) (ι v₀) = D) {α : Type*} (k : α → F)
    (hdense : Dense (Submodule.span ℂ (Set.range fun a ↦ (ι†) (k a)) : Set E)) :
    X ∘L X† + rankOne ℂ v₀ v₀ = 1 := by
  let LHS : E →L[ℂ] E := X ∘L X† + rankOne ℂ v₀ v₀
  have hcomp : ι ∘L LHS ∘L ι† = D := by
    have h1 : ι ∘L (X ∘L X†) ∘L ι† = S ∘L D ∘L S' := by
      calc ι ∘L (X ∘L X†) ∘L ι† = (ι ∘L X) ∘L (ι ∘L X)† := by
              rw [adjoint_comp, comp_assoc, comp_assoc]
        _ = (S ∘L ι) ∘L (S ∘L ι)† := by rw [hX]
        _ = S ∘L (ι ∘L ι†) ∘L S† := by rw [adjoint_comp, comp_assoc, comp_assoc]
        _ = S ∘L D ∘L S' := by rw [hD, hS]
    have h2 : ι ∘L rankOne ℂ v₀ v₀ ∘L ι† = rankOne ℂ (ι v₀) (ι v₀) := by
      ext u; simp only [comp_apply, rankOne_apply, map_smul, adjoint_inner_right]
    dsimp only [LHS]; rw [add_comp, comp_add, h1, h2, hid]
  have hker : ∀ a : α, LHS ((ι†) (k a)) = (ι†) (k a) := fun a ↦ hι_inj <| by
    have h1 := DFunLike.congr_fun hcomp (k a); have h2 := DFunLike.congr_fun hD (k a)
    simpa only [comp_apply] using h1.trans h2.symm
  have hspan : ∀ f ∈ Submodule.span ℂ (Set.range fun a ↦ (ι†) (k a)), LHS f = f := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem _ h => obtain ⟨a, rfl⟩ := h; exact hker a
    | zero => exact map_zero LHS
    | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2]
    | smul c _ _ ih => rw [map_smul, ih]
  exact ContinuousLinearMap.ext fun f ↦
    (hdense.closure_eq ▸ (isClosed_eq LHS.continuous continuous_id).closure_subset_iff.mpr hspan)
      (Set.mem_univ f)

private lemma inverse_one_sub_smul_eq_tsum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (v₀ : E) :
    Ring.inverse ((1 : E →L[ℂ] E) - w • X) v₀ = ∑' n : ℕ, w ^ n • ((X ^ n) v₀) := by
  have hlt : ‖w • X‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg w) hX).trans_lt (mem_ball_zero_iff.mp hw)
  have hunit : IsUnit ((1 : E →L[ℂ] E) - w • X) := (Units.oneSub (w • X) hlt).isUnit
  have hsum : Summable fun n : ℕ ↦ w ^ n • ((X ^ n) v₀) :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)).mul_right ‖v₀‖)
      fun n ↦ by
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (norm_pow_apply_le hX v₀ n) (pow_nonneg (norm_nonneg _) n)
  let s := ∑' n : ℕ, w ^ n • ((X ^ n) v₀)
  have hXs : (w • X) s = ∑' n : ℕ, w ^ (n + 1) • ((X ^ (n + 1)) v₀) := by
    refine (ContinuousLinearMap.map_tsum (w • X) hsum).trans (tsum_congr fun n ↦ ?_)
    rw [smul_apply, map_smul, smul_smul, pow_succ', pow_succ', ContinuousLinearMap.mul_def,
      comp_apply]
  have hs_split : s = v₀ + (w • X) s := by
    rw [hXs]; simpa only [pow_zero, one_smul, one_apply_eq_self] using hsum.tsum_eq_zero_add
  refine eq_of_isUnit_apply_eq hunit ?_
  have hmul : ((1 : E →L[ℂ] E) - w • X) * Ring.inverse ((1 : E →L[ℂ] E) - w • X) = 1 :=
    Ring.mul_inverse_cancel _ hunit
  rw [← comp_apply, ← ContinuousLinearMap.mul_def, hmul, one_apply_eq_self, sub_apply,
    one_apply_eq_self]
  exact eq_sub_of_add_eq hs_split.symm

private lemma power_series_coeff_eq_zero {c : ℕ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K) (hzero : ∀ w : ball (0 : ℂ) 1, ∑' n : ℕ, (w : ℂ) ^ n * c n = 0) :
    ∀ n : ℕ, c n = 0 := fun n ↦ by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have htail : ∀ r : ℝ, 0 < r → r < 1 → ‖c n‖ ≤ r / (1 - r) * K := fun r hr0 hr1 ↦ by
      let w : ball (0 : ℂ) 1 := ⟨(r : ℂ), mem_ball_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)⟩
      have hgeom : ∀ a : ℕ, Summable fun m : ℕ ↦ (w : ℂ) ^ m * c (m + a) := fun a ↦
        Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_right K) fun m ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact mul_le_mul_of_nonneg_left (hc (m + a)) (pow_nonneg hr0.le m)
      have hgeom0 : Summable fun m : ℕ ↦ (w : ℂ) ^ m * c m := by simpa only [add_zero] using hgeom 0
      have h0 := hzero w
      rw [← hgeom0.sum_add_tsum_nat_add n,
        Finset.sum_eq_zero (fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), mul_zero]), zero_add,
        show (∑' m : ℕ, (w : ℂ) ^ (m + n) * c (m + n)) =
          (w : ℂ) ^ n * ∑' m : ℕ, (w : ℂ) ^ m * c (m + n) by
          rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_add]; ring] at h0
      have hrem : ∑' m : ℕ, (w : ℂ) ^ m * c (m + n) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne'))
      rw [(hgeom n).tsum_eq_zero_add, pow_zero, one_mul, zero_add] at hrem
      rw [eq_neg_of_add_eq_zero_left hrem, norm_neg]
      have hsum_tail : Summable fun m : ℕ ↦ r ^ (m + 1) * K := by
        simpa [pow_succ'] using ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_right K
      have hnt : ∀ m : ℕ, ‖(w : ℂ) ^ (m + 1) * c (m + 1 + n)‖ ≤ r ^ (m + 1) * K := fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact mul_le_mul_of_nonneg_left (hc _) (pow_nonneg hr0.le _)
      have hsn := hsum_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnt
      refine ((norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hnt hsn hsum_tail)).trans_eq
        ?_
      simp_rw [pow_succ']
      rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    set r := min (1 / 2) (ε / (2 * (K + 1)))
    have hr0 : 0 < r := lt_min (by norm_num) (div_pos hε (by linarith))
    have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1 : r / (1 - r) ≤ 2 * r := (div_le_iff₀ (by linarith)).mpr
      (by nlinarith [min_le_left (1 / 2 : ℝ) (ε / (2 * (K + 1)))])
    have h2 : 2 * r * (K + 1) ≤ ε := by
      have hr2 : r ≤ ε / (2 * (K + 1)) := min_le_right _ _
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (K + 1))).mp hr2; nlinarith
    nlinarith [htail r hr0 hr1]

private lemma exists_shift_orbit_of_orth_resolvent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) {v₀ k₀ : E} {c₀ : ℂ}
    (hid : X ∘L X† + rankOne ℂ v₀ v₀ = 1) (hk₀ : X k₀ = c₀ • v₀) {f : E}
    (hf : ∀ w : ball (0 : ℂ) 1, ⟪f, Ring.inverse ((1 : E →L[ℂ] E) - (w : ℂ) • X) v₀⟫_ℂ = 0) :
    ∃ seq : ℕ → E, seq 0 = f ∧ (∀ N, X (seq (N + 1)) = seq N) ∧
      (∀ N, ⟪k₀, seq (N + 1)⟫_ℂ = 0) ∧ (∀ N, ‖seq N‖ = ‖f‖) := by
  have hf_pow : ∀ n : ℕ, ⟪f, (X ^ n) v₀⟫_ℂ = 0 :=
    power_series_coeff_eq_zero (mul_nonneg (norm_nonneg f) (norm_nonneg v₀))
      (fun n ↦ (norm_inner_le_norm f ((X ^ n) v₀)).trans
        (mul_le_mul_of_nonneg_left (norm_pow_apply_le hX v₀ n) (norm_nonneg f)))
      fun w ↦ by
        have hsum : Summable fun n : ℕ ↦ (w : ℂ) ^ n • ((X ^ n) v₀) :=
          Summable.of_norm_bounded
            ((summable_geometric_of_lt_one (norm_nonneg (w : ℂ))
              (mem_ball_zero_iff.mp w.2)).mul_right ‖v₀‖) fun n ↦ by
            rw [norm_smul, norm_pow]
            exact mul_le_mul_of_nonneg_left (norm_pow_apply_le hX v₀ n)
              (pow_nonneg (norm_nonneg _) n)
        have h0 := hf w
        rw [inverse_one_sub_smul_eq_tsum hX w.2 v₀, ← innerSL_apply_apply ℂ,
          ContinuousLinearMap.map_tsum _ hsum] at h0
        simpa only [innerSL_apply_apply, inner_smul_right] using h0
  let seq : ℕ → E := fun N ↦ ((X†) ^ N) f
  have hseq_orth : ∀ N : ℕ, ⟪v₀, seq N⟫_ℂ = 0 := fun N ↦ by
    dsimp only [seq]; rw [adjoint_pow, adjoint_inner_right, ← inner_conj_symm, hf_pow N, map_zero]
  have hseq_step : ∀ N : ℕ, X (seq (N + 1)) = seq N := fun N ↦ by
    dsimp only [seq]; rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    have h0 : ⟪v₀, ((X†) ^ N) f⟫_ℂ = 0 := hseq_orth N
    simpa only [add_apply, comp_apply, rankOne_apply, one_apply_eq_self, h0, zero_smul,
      add_zero] using DFunLike.congr_fun hid (((X†) ^ N) f)
  refine ⟨seq, by simp [seq], hseq_step, fun N ↦ ?_, fun N ↦ ?_⟩
  · dsimp only [seq]
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, adjoint_inner_right, hk₀,
      inner_smul_left, hseq_orth N, mul_zero]
  · have hXadj : ‖X†‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
    induction N with
    | zero => simp [seq]
    | succ k ih =>
      refine le_antisymm ?_ ?_
      · dsimp only [seq]; rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
        exact ((X†).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hXadj).trans ih.le)
      · rw [← ih, ← hseq_step k]
        exact (X.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hX)

/-! ### 1. Sarason / Fricain–Mashreghi characterization of $\mathcal{H}(b)$ -/

/-- **Sarason / Fricain–Mashreghi membership criterion.** For $b \in \overline{B}_{H^\infty}(0,1)$
and $g \in H^2$, $g \in \mathcal{H}(b)$ if and only if $T_{\bar{b}} g \in \mathcal{H}(\bar{b})$. -/
theorem mem_range_toHardy_iff_adjoint_mem_range_coSpace
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) (g : HardySpace) :
    g ∈ LinearMap.range
        ((DeBrangesRovnyakSpace.toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace) ↔
      ((analyticToeplitz b)†) g ∈ LinearMap.range
        ((toHardyCoSpace b : DeBrangesRovnyakCoSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakCoSpace b →ₗ[ℂ] HardySpace) := by
  rw [DeBrangesRovnyakSpace.range_toHardy, toHardyCoSpace_def, OperatorRange.range_inclusionCLM]
  constructor
  · rintro ⟨v, hv⟩; refine ⟨((analyticToeplitz b)†) v, ?_⟩
    change CFC.sqrt (coDefectOp b) (((analyticToeplitz b)†) v) = ((analyticToeplitz b)†) g
    have hint := DFunLike.congr_fun (adjoint_comp_sqrt_defectOp hb) v
    simp only [comp_apply] at hint; rw [← hint]; exact congrArg ((analyticToeplitz b)†) hv
  · rintro ⟨u, hu⟩; change CFC.sqrt (coDefectOp b) u = ((analyticToeplitz b)†) g at hu
    refine ⟨CFC.sqrt (defectOp b) g + analyticToeplitz b u, ?_⟩
    change CFC.sqrt (defectOp b) (CFC.sqrt (defectOp b) g + analyticToeplitz b u) = g
    have hint := DFunLike.congr_fun (sqrt_defectOp_comp_analyticToeplitz hb) u
    simp only [comp_apply] at hint
    rw [map_add, ← comp_apply (f := CFC.sqrt (defectOp b)), sqrt_defectOp_comp_sqrt_defectOp hb,
      defectOp_apply, hint, hu, sub_add_cancel]

/-- **Exact de Branges–Rovnyak norm identity** (eq. `(\ref{norm})`). For $g \in \mathcal{H}(b)$
and $w \in \mathcal{H}(\bar{b})$ with $w = T_{\bar{b}} g$ in $H^2$,
$\|g\|_b^2 = \|g\|_2^2 + \|w\|_{\bar{b}}^2$. -/
theorem norm_sq_deBrangesRovnyak_eq
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (g : DeBrangesRovnyakSpace b) (w : DeBrangesRovnyakCoSpace b)
    (hw : toHardyCoSpace b w = ((analyticToeplitz b)†) (DeBrangesRovnyakSpace.toHardy b g)) :
    ‖g‖ ^ 2 = ‖DeBrangesRovnyakSpace.toHardy b g‖ ^ 2 + ‖w‖ ^ 2 := by
  set Dstar : HardySpace →L[ℂ] HardySpace := CFC.sqrt (defectOp b)
  set D : HardySpace →L[ℂ] HardySpace := CFC.sqrt (coDefectOp b)
  let v := OperatorRange.preimageOrth Dstar g
  have hv_apply : Dstar v.1 = DeBrangesRovnyakSpace.toHardy b g := by
    rw [DeBrangesRovnyakSpace.toHardy_apply]; exact OperatorRange.apply_preimageOrth Dstar g
  have hx_orth : ((analyticToeplitz b)†) v.1 ∈ (D.ker)ᗮ := by
    refine ((D.ker).mem_orthogonal' _).mpr fun u hu ↦ ?_
    have hTu_ker : analyticToeplitz b u ∈ Dstar.ker := by
      change Dstar (analyticToeplitz b u) = 0
      have hint := DFunLike.congr_fun (sqrt_defectOp_comp_analyticToeplitz hb) u
      simp only [comp_apply] at hint; rw [hint, show D u = 0 from hu, map_zero]
    rw [adjoint_inner_left]; exact (Dstar.ker.mem_orthogonal' v.1).mp v.2 _ hTu_ker
  have hw_eq : w = OperatorRange.ofApply D (((analyticToeplitz b)†) v.1) := by
    apply OperatorRange.val_injective
    rw [OperatorRange.val_ofApply, ← toHardyCoSpace_apply, hw, ← hv_apply]
    simpa only [comp_apply] using DFunLike.congr_fun (adjoint_comp_sqrt_defectOp hb) v.1
  have hsq := norm_sqrt_defectOp_sq hb v.1; rw [hv_apply, Submodule.norm_coe] at hsq
  rw [OperatorRange.norm_def, hw_eq, OperatorRange.norm_ofApply_of_mem_orthogonal hx_orth]
  linarith

/-! ### 2. Conjugated Hankel projection identity and weighted Riesz projections -/

private lemma coe_hankelConjToHardy_hankel_conj (b : HInfty) (f : HardySpace) :
    (hankelConjToHardy (hankel (star (hInftyBoundaryEquiv b : LinfT)) f) : L2T) =
      hardySubmodule.starProjection
        ((hInftyBoundaryEquiv b : LinfT) • (hankelConjToOrth f : L2T)) := by
  rw [coe_hankelConjToHardy, TauCeti.coe_hankel_apply, ← Submodule.starProjection_orthogonal_val,
    hankelConjugation_starProjection_hardyOrth, hankelConjugation_smul, star_star,
    coe_hankelConjToOrth]

/-- **Section 2 key identity.** For $b \in H^\infty(\mathbb{D})$ and $f \in H^2$,
$T_{\bar{b}} (C H_{\bar{b}} f) = - P_+((1 - |b|^2) C f)$. -/
theorem adjoint_analyticToeplitz_hankelConj_hankel_conj
    (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : HardySpace) :
    ((analyticToeplitz b)†)
        (hankelConjToHardy
          (hankel (star (hInftyBoundaryEquiv b :
            Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) f)) =
      - hardySubmodule.orthogonalProjectionOnto
          ((1 - star (hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) *
              (hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) •
            (hankelConjToOrth f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT); set cf : L2T := (hankelConjToOrth f : L2T)
  set g : HardySpace := hankelConjToHardy (hankel (star bB) f)
  refine ext_inner_right ℂ fun h ↦ ?_
  have hbh_mem : bB • (h : L2T) ∈ hardySubmodule := by
    rw [← coe_analyticToeplitz b h]; exact (analyticToeplitz b h).2
  have hcf_orth : ⟪cf, (h : L2T)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (hardySubmodule.mem_orthogonal cf).mp (hankelConjToOrth f).2 _ h.2,
      map_zero]
  have hproj_rhs :
      ⟪-hardySubmodule.orthogonalProjectionOnto ((1 - star bB * bB) • cf), h⟫_ℂ =
        -⟪(1 - star bB * bB) • cf, (h : L2T)⟫_ℂ := by
    rw [inner_neg_left]
    change -⟪(hardySubmodule.orthogonalProjectionOnto ((1 - star bB * bB) • cf) : L2T),
        (h : L2T)⟫_ℂ = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.inner_starProjection_left_eq_right,
      hardySubmodule.starProjection_eq_self_iff.mpr h.2]
  calc ⟪((analyticToeplitz b)†) g, h⟫_ℂ
      = ⟪g, analyticToeplitz b h⟫_ℂ := adjoint_inner_left _ _ _
    _ = ⟪(g : L2T), bB • (h : L2T)⟫_ℂ := by
          change ⟪(g : L2T), ((analyticToeplitz b h : HardySpace) : L2T)⟫_ℂ = _
          rw [coe_analyticToeplitz]
    _ = ⟪hardySubmodule.starProjection (bB • cf), bB • (h : L2T)⟫_ℂ := by
          rw [coe_hankelConjToHardy_hankel_conj]
    _ = ⟪bB • cf, bB • (h : L2T)⟫_ℂ := by
          rw [Submodule.inner_starProjection_left_eq_right,
            hardySubmodule.starProjection_eq_self_iff.mpr hbh_mem]
    _ = ⟪(star bB * bB) • cf, (h : L2T)⟫_ℂ := by rw [inner_smul_L2_right, smul_smul_L2]
    _ = -⟪(1 - star bB * bB) • cf, (h : L2T)⟫_ℂ := by
          rw [sub_smul_L2, one_smul_L2, inner_sub_left, hcf_orth, zero_sub, neg_neg]
    _ = ⟪-hardySubmodule.orthogonalProjectionOnto ((1 - star bB * bB) • cf), h⟫_ℂ := hproj_rhs.symm

private lemma ae_norm_hInftyBoundaryEquiv_le_one {b : HInfty} (hb : b ∈ closedBall 0 1) :
    ∀ᵐ t ∂μT, ‖(hInftyBoundaryEquiv b : LinfT) t‖ ≤ 1 := by
  filter_upwards [ae_hInftyBoundaryEquiv b] with t ht
  rw [ht]; exact (norm_radialBoundaryValue_le_norm b t).trans (mem_closedBall_zero_iff.mp hb)
private lemma defectSqrt_memLp {b : HInfty} (hb : b ∈ closedBall 0 1) :
    MemLp (fun t : UnitAddCircle ↦
      ((Real.sqrt (1 - ‖(hInftyBoundaryEquiv b : LinfT) t‖ ^ 2) : ℝ) : ℂ)) ∞ μT :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub ((Lp.aestronglyMeasurable _).norm.pow 2)))) 1
    ((ae_norm_hInftyBoundaryEquiv_le_one hb).mono fun t _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖(hInftyBoundaryEquiv b : LinfT) t‖]))
private def defectSqrt (b : HInfty) (hb : b ∈ closedBall 0 1) : LinfT :=
  (defectSqrt_memLp hb).toLp _
private lemma ae_defectSqrt {b : HInfty} (hb : b ∈ closedBall 0 1) :
    ∀ᵐ t ∂μT, (defectSqrt b hb : LinfT) t =
      ((Real.sqrt (1 - ‖(hInftyBoundaryEquiv b : LinfT) t‖ ^ 2) : ℝ) : ℂ) :=
  (defectSqrt_memLp hb).coeFn_toLp
private lemma star_defectSqrt {b : HInfty} (hb : b ∈ closedBall 0 1) :
    star (defectSqrt b hb) = defectSqrt b hb := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (defectSqrt b hb), ae_defectSqrt hb] with t hst hs
  rw [hst, Pi.star_apply, hs, Complex.star_def, Complex.conj_ofReal]
private lemma defectSqrt_mul_self {b : HInfty} (hb : b ∈ closedBall 0 1) :
    defectSqrt b hb * defectSqrt b hb =
      1 - star (hInftyBoundaryEquiv b : LinfT) * (hInftyBoundaryEquiv b : LinfT) := by
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT); apply Lp.ext
  filter_upwards [Lp.coeFn_mul (defectSqrt b hb) (defectSqrt b hb), ae_defectSqrt hb,
    Lp.coeFn_sub (1 : LinfT) (star bB * bB), Lp.coeFn_one (E := ℂ) (μ := μT),
    Lp.coeFn_mul (star bB) bB, Lp.coeFn_star bB, ae_norm_hInftyBoundaryEquiv_le_one hb]
    with t hm hs hsub h1 hmb hst hle
  rw [hm, Pi.mul_apply, hs, hsub, Pi.sub_apply, h1, Pi.one_apply, hmb, Pi.mul_apply, hst,
    Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by nlinarith [norm_nonneg (bB t)]), Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]
private lemma norm_defectSqrt_smul_sq {b : HInfty} (hb : b ∈ closedBall 0 1) (u : L2T) :
    ‖defectSqrt b hb • u‖ ^ 2 = ‖u‖ ^ 2 - ‖(hInftyBoundaryEquiv b : LinfT) • u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_smul_L2_right, star_defectSqrt, smul_smul_L2,
    defectSqrt_mul_self hb, sub_smul_L2, one_smul_L2, inner_sub_left, map_sub,
    inner_self_eq_norm_sq, ← smul_smul_L2, ← inner_smul_L2_right, inner_self_eq_norm_sq]
private lemma norm_defectSqrt_smul_hardy {b : HInfty} (hb : b ∈ closedBall 0 1) (h : HardySpace) :
    ‖defectSqrt b hb • (h : L2T)‖ = ‖CFC.sqrt (coDefectOp b) h‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_defectSqrt_smul_sq hb, norm_sqrt_coDefectOp_sq hb, Submodule.norm_coe,
    ← Submodule.norm_coe (analyticToeplitz b h), coe_analyticToeplitz]

private lemma exists_coSpace_eq_projection_one_sub_sq {b : HInfty} (hb : b ∈ closedBall 0 1)
    (u : L2T) :
    ∃ w : DeBrangesRovnyakCoSpace b,
      toHardyCoSpace b w =
        hardySubmodule.orthogonalProjectionOnto
          ((1 - star (hInftyBoundaryEquiv b : LinfT) * (hInftyBoundaryEquiv b : LinfT)) • u) ∧
      ‖w‖ ≤ ‖defectSqrt b hb • u‖ := by
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT); set s : LinfT := defectSqrt b hb
  set w₀ : HardySpace := hardySubmodule.orthogonalProjectionOnto ((1 - star bB * bB) • u)
  let OpA : ℂ →L[ℂ] HardySpace := rankOne ℂ w₀ (1 : ℂ)
  let OpB : HardySpace →L[ℂ] HardySpace := CFC.sqrt (coDefectOp b)
  have hAdj : ∀ h : HardySpace, ‖(OpA†) h‖ ≤ ‖s • u‖ * ‖(OpB†) h‖ := fun h ↦ by
    have hAadj : (OpA†) h = ⟪w₀, h⟫_ℂ • (1 : ℂ) := by
      dsimp only [OpA]; rw [adjoint_rankOne, rankOne_apply]
    have hBadj : (OpB†) h = OpB h := by dsimp only [OpB]; rw [adjoint_sqrt_coDefectOp]
    rw [hAadj, hBadj, norm_smul, norm_one, mul_one, ← norm_defectSqrt_smul_hardy hb h]
    have hw₀ : ⟪w₀, h⟫_ℂ = ⟪s • u, s • (h : L2T)⟫_ℂ := by
      change ⟪(w₀ : L2T), (h : L2T)⟫_ℂ = _; dsimp only [w₀]
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.inner_starProjection_left_eq_right,
        hardySubmodule.starProjection_eq_self_iff.mpr h.2, ← defectSqrt_mul_self hb,
        ← smul_smul_L2, inner_smul_L2_right, star_defectSqrt]
    rw [hw₀]; exact norm_inner_le_norm (s • u) (s • (h : L2T))
  obtain ⟨E, hE_comp, hE_norm⟩ :=
    ((douglas_range_le_tfae OpA OpB (norm_nonneg _)).out 1 3).mp hAdj
  have hEq : OpB (E (1 : ℂ)) = w₀ := (DFunLike.congr_fun hE_comp (1 : ℂ)).trans <| by
    dsimp only [OpA]; rw [rankOne_apply, inner_self_eq_norm_sq_to_K, norm_one]; norm_num
  exact ⟨OperatorRange.ofApply OpB (E (1 : ℂ)),
    by rw [toHardyCoSpace_apply, OperatorRange.val_ofApply, hEq],
    (OperatorRange.norm_ofApply_le OpB _).trans
      ((E.le_opNorm (1 : ℂ)).trans (by simpa [norm_one] using hE_norm))⟩

/-- **Weighted Riesz projections lie in $\mathcal{H}(\bar{b})$.** For
$b \in \overline{B}_{H^\infty}(0,1)$ and any $u \in L^2(\mathbb{T})$,
$P_+((1 - |b|^2) u) \in \mathcal{H}(\bar{b})$. -/
theorem projection_one_sub_sq_mem_range_coSpace
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hardySubmodule.orthogonalProjectionOnto
        ((1 - star (hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) *
            (hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) • u) ∈
      LinearMap.range
        ((toHardyCoSpace b : DeBrangesRovnyakCoSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakCoSpace b →ₗ[ℂ] HardySpace) := by
  obtain ⟨w, hw, _⟩ := exists_coSpace_eq_projection_one_sub_sq hb u; exact ⟨w, hw⟩

/-! ### 3. Theorem 1, Part 1: $C H_{\bar{b}}(H^2) \subseteq \mathcal{H}(b)$ -/

/-- **Theorem 1 (first part).** If $b \in \overline{B}_{H^\infty}(0, 1)$, then
$C H_{\bar{b}}$ maps $H^2$ into $\mathcal{H}(b)$. -/
theorem hankelConj_hankel_conj_mem_range_toHardy
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) (f : HardySpace) :
    hankelConjToHardy
        (hankel (star (hInftyBoundaryEquiv b :
          Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) f) ∈
      LinearMap.range
        ((DeBrangesRovnyakSpace.toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace) := by
  rw [mem_range_toHardy_iff_adjoint_mem_range_coSpace hb,
    adjoint_analyticToeplitz_hankelConj_hankel_conj]
  exact Submodule.neg_mem _ (projection_one_sub_sq_mem_range_coSpace hb _)

/-- The lifted anti-linear operator $C H_{\bar{b}} : H^2 \to \mathcal{H}(b)$ for
$b \in \overline{B}_{H^\infty}(0, 1)$. -/
def hankelConjToDeBrangesRovnyak
    (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) :
    HardySpace →ₛₗ[starRingEnd ℂ] DeBrangesRovnyakSpace b where
  toFun f := ⟨hankelConjToHardy (hankel (star (hInftyBoundaryEquiv b : LinfT)) f), by
    have hmem := hankelConj_hankel_conj_mem_range_toHardy hb f
    change _ ∈ (DeBrangesRovnyakSpace.toHardy b).range at hmem
    rwa [DeBrangesRovnyakSpace.range_toHardy] at hmem⟩
  map_add' f g := OperatorRange.ext (by simp only [OperatorRange.val_add, map_add])
  map_smul' c f := OperatorRange.ext (by simp only [OperatorRange.val_smul, map_smul, map_smulₛₗ])

/-- Ambient `HardySpace` value of `hankelConjToDeBrangesRovnyak`. -/
theorem toHardy_hankelConjToDeBrangesRovnyak
    (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) (f : HardySpace) :
    DeBrangesRovnyakSpace.toHardy b (hankelConjToDeBrangesRovnyak b hb f) =
      hankelConjToHardy
        (hankel (star (hInftyBoundaryEquiv b :
          Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) f) := by
  rw [DeBrangesRovnyakSpace.toHardy_apply]; rfl

/-- Contractivity of the lifted map $C H_{\bar{b}} : H^2 \to \mathcal{H}(b)$:
$\|C H_{\bar{b}} f\|_b \le \|f\|_2$. -/
theorem norm_hankelConjToDeBrangesRovnyak_le
    (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) (f : HardySpace) :
    ‖hankelConjToDeBrangesRovnyak b hb f‖ ≤ ‖f‖ := by
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT); set cf : L2T := (hankelConjToOrth f : L2T)
  set g := hankelConjToDeBrangesRovnyak b hb f
  obtain ⟨w, hw_eq, hw_norm⟩ := exists_coSpace_eq_projection_one_sub_sq hb cf
  have hneg_w : toHardyCoSpace b (-w) =
      ((analyticToeplitz b)†) (DeBrangesRovnyakSpace.toHardy b g) := by
    rw [map_neg, hw_eq, toHardy_hankelConjToDeBrangesRovnyak,
      adjoint_analyticToeplitz_hankelConj_hankel_conj]
  have hnorm_sq := norm_sq_deBrangesRovnyak_eq hb g (-w) hneg_w; rw [norm_neg] at hnorm_sq
  have hg_le : ‖DeBrangesRovnyakSpace.toHardy b g‖ ^ 2 ≤ ‖bB • cf‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by
      rw [← Submodule.norm_coe, toHardy_hankelConjToDeBrangesRovnyak,
        coe_hankelConjToHardy_hankel_conj]
      exact hardySubmodule.norm_starProjection_apply_le (bB • cf)) 2
  have hcf_norm : ‖cf‖ = ‖f‖ := by
    change ‖(hankelConjToOrth f : L2T)‖ = ‖f‖; rw [Submodule.norm_coe, hankelConjToOrth.norm_map]
  have hw_le : ‖w‖ ^ 2 ≤ ‖f‖ ^ 2 - ‖bB • cf‖ ^ 2 := by
    rw [← hcf_norm, ← norm_defectSqrt_smul_sq hb cf]
    exact pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-! ### 4. Formula (\ref{four}): $C H_{\bar{b}} k_\lambda = Q_\lambda^b$ -/

private lemma reproducingKernel_sub_smul_hardyShift (w : ball (0 : ℂ) 1) :
    HardySpace.reproducingKernel w -
        starRingEnd ℂ (w : ℂ) • hardyShift (HardySpace.reproducingKernel w) = hardyBasis 0 := by
  refine hardyBasis.repr.injective ?_; ext n
  rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self, lp.single_apply]
  cases n with
  | zero =>
    have hS0 : hardyBasis.repr (hardyShift (HardySpace.reproducingKernel w)) 0 = 0 := by
      rw [HilbertBasis.repr_apply_apply, ← adjoint_inner_left hardyShift, ← hardyBackwardShift_def,
        hardyBackwardShift_hardyBasis_zero, inner_zero_left]
    simp [hS0]
  | succ k =>
    have hSk : hardyBasis.repr (hardyShift (HardySpace.reproducingKernel w)) (k + 1) =
        starRingEnd ℂ (w : ℂ) ^ k := by
      rw [HilbertBasis.repr_apply_apply, ← adjoint_inner_left hardyShift, ← hardyBackwardShift_def,
        hardyBackwardShift_hardyBasis_succ, ← HilbertBasis.repr_apply_apply,
        HardySpace.hardyBasis_repr_reproducingKernel]
    rw [hSk, pow_succ', Pi.single_eq_of_ne (Nat.succ_ne_zero k), sub_self]

/-- **Formula `(\ref{four})`.** For every $b \in \overline{B}_{H^\infty}(0, 1)$ and
$w \in \mathbb{D}$, $C H_{\bar{b}} k_w = Q_w^b$ in $\mathcal{H}(b)$. -/
theorem hankelConjToDeBrangesRovnyak_reproducingKernel
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) (w : ball (0 : ℂ) 1) :
    hankelConjToDeBrangesRovnyak b hb (HardySpace.reproducingKernel w) =
      diffQuotientSymbol b hb w := by
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT); set kw := HardySpace.reproducingKernel w
  set g : HardySpace := hankelConjToHardy (hankel (star bB) kw)
  have hkw_conj_shift : fourierLp (T := 1) ∞ 1 • hankelConjugation (kw : L2T) -
      (w : ℂ) • hankelConjugation (kw : L2T) = (hardyBasis 0 : L2T) := by
    have h0 := congrArg (fun x : HardySpace ↦ (x : L2T)) (reproducingKernel_sub_smul_hardyShift w)
    rw [Submodule.coe_sub, Submodule.coe_smul, TauCeti.coe_hardyShift_apply] at h0
    have h1 := congrArg hankelConjugation h0
    rw [map_sub, map_smulₛₗ, starRingEnd_self_apply, hankelConjugation_smul,
      TauCeti.star_fourierLp, TauCeti.coe_hardyBasis, Nat.cast_zero,
      hankelConjugation_fourierBasis] at h1
    have h2 := congrArg (fun x : L2T ↦ fourierLp (T := 1) ∞ 1 • x) h1
    rw [← Lp.multiplicationOperator_apply, map_sub, map_smul, Lp.multiplicationOperator_apply,
      Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierLp_smul, add_neg_cancel,
      TauCeti.fourierLp_zero_smul, TauCeti.fourierLp_smul_fourierBasis] at h2
    simpa [TauCeti.coe_hardyBasis] using h2
  have hg_coe : (g : L2T) =
      bB • hankelConjugation (kw : L2T) - evalHInftyDisc b w • hankelConjugation (kw : L2T) := by
    have hsplit := TauCeti.coe_toeplitz_add_coe_hankel (star bB) kw
    have htoep : toeplitz (star bB) kw = starRingEnd ℂ (evalHInftyDisc b w) • kw := by
      rw [← TauCeti.adjoint_toeplitz, ← analyticToeplitz_def,
        adjoint_analyticToeplitz_reproducingKernel]
    rw [htoep, Submodule.coe_smul] at hsplit
    rw [coe_hankelConjToHardy, eq_sub_of_add_eq' hsplit, map_sub, hankelConjugation_smul,
      star_star, map_smulₛₗ, starRingEnd_self_apply]
  have hshift_g :
      hardyShift g - (w : ℂ) • g = symbolHardy b - evalHInftyDisc b w • hardyBasis 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_smul,
      TauCeti.coe_hardyShift_apply, symbolHardy_def, coe_analyticToeplitz]
    set ck : L2T := hankelConjugation (kw : L2T); set z1 : LinfT := fourierLp (T := 1) ∞ 1
    have hbw : (w : ℂ) • (bB • ck) = bB • ((w : ℂ) • ck) := by
      rw [← Lp.multiplicationOperator_apply (a := bB), ← map_smul, Lp.multiplicationOperator_apply]
    have hsub_bB : bB • (z1 • ck - (w : ℂ) • ck) = bB • (z1 • ck) - bB • ((w : ℂ) • ck) := by
      rw [← Lp.multiplicationOperator_apply, map_sub, Lp.multiplicationOperator_apply,
        Lp.multiplicationOperator_apply]
    calc z1 • (g : L2T) - (w : ℂ) • (g : L2T)
        = bB • (z1 • ck - (w : ℂ) • ck) - evalHInftyDisc b w • (z1 • ck - (w : ℂ) • ck) := by
            rw [hg_coe, ← Lp.multiplicationOperator_apply (a := z1), map_sub, map_smul,
              Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, smul_comm_L2,
              smul_sub, hbw, smul_comm (w : ℂ) (evalHInftyDisc b w), hsub_bB, smul_sub]; abel
      _ = bB • (hardyBasis 0 : L2T) - evalHInftyDisc b w • (hardyBasis 0 : L2T) := by
            rw [hkw_conj_shift]
  have hback := congrArg hardyBackwardShift hshift_g
  rw [map_sub, map_smul, hardyBackwardShift_hardyShift, map_sub, map_smul,
    hardyBackwardShift_hardyBasis_zero, smul_zero, sub_zero, ← shiftedSymbolHardy_def] at hback
  refine eq_of_isUnit_apply_eq
    (DeBrangesRovnyakSpace.isUnit_one_sub_smul_backwardShift b hb w.2) ?_
  rw [one_sub_smul_backwardShift_diffQuotientSymbol, one_sub_smul_apply]
  apply DeBrangesRovnyakSpace.injective_toHardy b
  rw [map_sub, map_smul, DeBrangesRovnyakSpace.toHardy_backwardShift,
    toHardy_hankelConjToDeBrangesRovnyak, DeBrangesRovnyakSpace.toHardy_shiftedSymbolVec]
  exact hback

/-! ### 5. Completeness of $\{Q_\lambda^b\}$ for extreme $b$ and Theorem 1, Part 2 -/

private lemma radialBoundaryValue_zero (t : UnitAddCircle) :
    radialBoundaryValue (0 : HInfty) t = 0 :=
  (show HasRadialBoundaryLimitAt (0 : HInfty) t 0 by
    rw [hasRadialBoundaryLimitAt_iff]; simp_rw [← evalHInftyDisc_def, evalHInftyDisc_zero]
    exact tendsto_const_nhds).radialBoundaryValue_eq

/-- **Szegő log-integrability for nonzero Hardy functions.** For every nonzero $h \in H^2$,
$\log \|h(\cdot)\| \in L^1(\mathbb{T})$. -/
theorem log_norm_integrable_of_hardySpace_ne_zero {h : HardySpace} (hh : h ≠ 0) :
    Integrable
      (fun t : UnitAddCircle ↦
        Real.log ‖(h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖) volume := by
  let u : UnitAddCircle → ℝ := fun t ↦ -Real.log (max 1 ‖(h : L2T) t‖)
  have hu_int : Integrable u volume := by
    have hdom : Integrable (fun t : UnitAddCircle ↦ (1 : ℝ) + ‖(h : L2T) t‖) volume := by
      rw [haar_vol]
      exact (integrable_const (1 : ℝ)).add ((Lp.memLp (h : L2T)).integrable one_le_two).norm
    refine hdom.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · have hh_meas : AEMeasurable (fun t : UnitAddCircle ↦ ‖(h : L2T) t‖) volume := by
        rw [haar_vol]; exact (Lp.aestronglyMeasurable (h : L2T)).norm.aemeasurable
      exact (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.max hh_meas)).aestronglyMeasurable.neg
    · have h1 : 1 ≤ max 1 ‖(h : L2T) t‖ := le_max_left _ _
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
      have hmax : max 1 ‖(h : L2T) t‖ ≤ 1 + ‖(h : L2T) t‖ :=
        max_le (by linarith [norm_nonneg ((h : L2T) t)]) (by linarith)
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)]
  obtain ⟨v, _, hv_bd, _⟩ := exists_outer_norm_le_and_ae_radialBoundaryValue_eq hu_int (M := 0)
    (Eventually.of_forall fun t ↦ neg_nonpos.mpr (Real.log_nonneg (le_max_left 1 _)))
  let g : HardySpace := analyticToeplitz v h
  have hg_ae : ∀ᵐ t ∂μT, ‖(g : L2T) t‖ = Real.exp (u t) * ‖(h : L2T) t‖ := by
    have hv_bd' : ∀ᵐ t ∂μT, ‖radialBoundaryValue v t‖ = Real.exp (u t) := by
      rw [← haar_vol]; exact hv_bd
    filter_upwards [Lp.multiplicationOperator_ae (hInftyBoundaryEquiv v : LinfT) (h : L2T),
      ae_hInftyBoundaryEquiv v, hv_bd'] with t ht hv1 hv2
    rw [Lp.multiplicationOperator_apply, ← coe_analyticToeplitz v h] at ht
    rw [ht, smul_eq_mul, norm_mul, hv1, hv2]
  have hg_memLp : MemLp (g : L2T) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (g : L2T)) 1 <| hg_ae.mono fun t ht ↦ by
      have hpos : 0 < max 1 ‖(h : L2T) t‖ := zero_lt_one.trans_le (le_max_left _ _)
      rw [ht, show Real.exp (u t) = (max 1 ‖(h : L2T) t‖)⁻¹ by
        dsimp only [u]; rw [Real.exp_neg, Real.exp_log hpos], inv_mul_le_iff₀ hpos, mul_one]
      exact le_max_right _ _
  let g_inf : LinfT := hg_memLp.toLp (g : L2T)
  have hg_mult : g_inf ∈ hardyMultiplierAlgebra := by
    rw [TauCeti.mem_hardyMultiplierAlgebra_iff]; intro n hn
    have hfc : fourierCoeff (g_inf : UnitAddCircle → ℂ) n =
        fourierCoeff ((g : L2T) : UnitAddCircle → ℂ) n :=
      integral_congr_ae (hg_memLp.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
    rw [hfc]; exact (TauCeti.mem_hardySubmodule_iff (g : L2T)).mp g.2 n hn
  let g₀ : HInfty := hInftyBoundaryEquiv.symm ⟨g_inf, hg_mult⟩
  have hg₀_bd : ∀ᵐ t ∂volume, radialBoundaryValue g₀ t = (g : L2T) t := by
    have h1 := ae_hInftyBoundaryEquiv g₀; rw [AlgEquiv.apply_symm_apply] at h1; rw [haar_vol]
    filter_upwards [h1, hg_memLp.coeFn_toLp] with t ht1 ht2; exact ht1.symm.trans ht2
  have hh_ne_vol : ∀ᵐ t ∂volume, (h : L2T) t ≠ 0 := by rw [haar_vol]; exact HardySpace.ae_ne_zero hh
  have hg_ae_vol : ∀ᵐ t ∂volume, ‖(g : L2T) t‖ = Real.exp (u t) * ‖(h : L2T) t‖ := by
    rw [haar_vol]; exact hg_ae
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    have hzero : ∀ᵐ t ∂volume, radialBoundaryValue g₀ t = 0 := by
      rw [h0]; exact Eventually.of_forall radialBoundaryValue_zero
    obtain ⟨t, h1, h2, h3, h4⟩ := (hg₀_bd.and (hzero.and (hh_ne_vol.and hg_ae_vol))).exists
    rw [h2] at h1; have hgt0 : ‖(g : L2T) t‖ = 0 := by rw [← h1, norm_zero]
    rw [hgt0] at h4; exact (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr h3)).ne h4
  obtain ⟨C_in, u_out, hC_in, hu_out, hg₀_fac⟩ := exists_inner_outer_mul_eq hg₀_ne
  refine (hu_out.2.2.2.1.sub hu_int).congr ?_
  filter_upwards [hg₀_bd, hg_ae_vol, hh_ne_vol, hC_in.2, fatouRadialLimitProperty u_out]
    with t hbd hga hhne ⟨LC, hLC, hnC⟩ ⟨Lu, hLu⟩
  have hmul := hLC.mul hLu; rw [← hg₀_fac] at hmul
  have hu_eq : ‖radialBoundaryValue u_out t‖ = Real.exp (u t) * ‖(h : L2T) t‖ := by
    conv_lhs =>
      rw [hLu.radialBoundaryValue_eq, ← one_mul ‖Lu‖, ← hnC, ← norm_mul,
        ← hmul.radialBoundaryValue_eq, hbd, hga]
  dsimp only [Pi.sub_apply]
  rw [hu_eq, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hhne), Real.log_exp]; ring

/-- **Backward-shift defect identity on $\mathcal{H}(b)$.** For
$b \in \overline{B}_{H^\infty}(0,1)$,
$X_b X_b^* + (S^* b) \otimes (S^* b)^* = I_{\mathcal{H}(b)}$. -/
theorem backwardShift_comp_adjoint_add_rankOne
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) :
    DeBrangesRovnyakSpace.backwardShift b hb ∘L
        (DeBrangesRovnyakSpace.backwardShift b hb)† +
      rankOne ℂ (DeBrangesRovnyakSpace.shiftedSymbolVec b hb)
        (DeBrangesRovnyakSpace.shiftedSymbolVec b hb) = 1 :=
  operator_eq_one_of_sandwich (DeBrangesRovnyakSpace.toHardy b)
    (DeBrangesRovnyakSpace.injective_toHardy b)
    (DeBrangesRovnyakSpace.backwardShift b hb) (DeBrangesRovnyakSpace.shiftedSymbolVec b hb)
    hardyBackwardShift hardyShift (defectOp b)
    (DeBrangesRovnyakSpace.toHardy_comp_backwardShift b hb)
    (DeBrangesRovnyakSpace.toHardy_comp_adjoint_toHardy hb)
    (by rw [hardyBackwardShift_def, adjoint_adjoint])
    (by rw [DeBrangesRovnyakSpace.toHardy_shiftedSymbolVec]
        exact hardyBackwardShift_comp_defectOp_comp_hardyShift b)
    HardySpace.reproducingKernel
    (by
      have hfun : (fun a ↦ ((DeBrangesRovnyakSpace.toHardy b)†) (HardySpace.reproducingKernel a)) =
          DeBrangesRovnyakSpace.reproducingKernel b :=
        funext fun a ↦ (DeBrangesRovnyakSpace.reproducingKernel_def b a).symm
      rw [hfun]; exact DeBrangesRovnyakSpace.dense_span_reproducingKernel b)

private lemma hardySpace_reproducingKernel_zero :
    HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩ = hardyBasis 0 := by
  refine hardyBasis.repr.injective ?_; ext n
  rw [HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self, lp.single_apply]
  cases n <;> simp

/-- Action of $X_b$ on the origin reproducing kernel $k_0^b$:
$X_b k_0^b = -\overline{b(0)} \, S^* b$. -/
theorem backwardShift_reproducingKernel_zero
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) :
    DeBrangesRovnyakSpace.backwardShift b hb
        (DeBrangesRovnyakSpace.reproducingKernel b ⟨0, mem_ball_self zero_lt_one⟩) =
      -(starRingEnd ℂ (evalHInftyDisc b 0)) • DeBrangesRovnyakSpace.shiftedSymbolVec b hb := by
  apply DeBrangesRovnyakSpace.injective_toHardy b
  rw [DeBrangesRovnyakSpace.toHardy_backwardShift,
    DeBrangesRovnyakSpace.toHardy_reproducingKernel hb, hardySpace_reproducingKernel_zero,
    map_sub, map_smul, hardyBackwardShift_hardyBasis_zero, zero_sub, ← symbolHardy_def,
    ← shiftedSymbolHardy_def, map_smul, DeBrangesRovnyakSpace.toHardy_shiftedSymbolVec, neg_smul]

private lemma coe_pow_hardyShift_apply (N : ℕ) (h : HardySpace) :
    ((hardyShift ^ N) h : L2T) = fourierLp (T := 1) ∞ (N : ℤ) • (h : L2T) := by
  induction N with
  | zero => rw [pow_zero, one_apply_eq_self, Nat.cast_zero, TauCeti.fourierLp_zero_smul]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, TauCeti.coe_hardyShift_apply, ih,
      TauCeti.fourierLp_smul_fourierLp_smul]; congr 2; omega

private lemma fourierLp_smul_mem_hardySubmodule_of_span
    {q : L2T} (hq : q ∈ Submodule.span ℂ (Set.range (fourierBasis (T := 1)))) :
    ∃ N : ℕ, fourierLp (T := 1) ∞ (N : ℤ) • q ∈ hardySubmodule := by
  have hmul_mem : ∀ (k : ℕ) {v : L2T}, v ∈ hardySubmodule →
      fourierLp (T := 1) ∞ (k : ℤ) • v ∈ hardySubmodule := fun k {v} hv ↦ by
    have h1 := (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (k : ℤ)).mpr (Int.natCast_nonneg k)
    simpa only [Lp.multiplicationOperator_apply, SetLike.mem_coe] using
      ((TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff _).mpr
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp h1)) hv
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx; refine ⟨k.natAbs, ?_⟩
    rw [TauCeti.fourierLp_smul_fourierBasis, TauCeti.mem_hardySubmodule_iff]
    intro m hm; rw [coe_fourierBasis, TauCeti.fourierCoeff_fourierLp]; exact ite_eq_right (by omega)
  | zero =>
    exact ⟨0, by rw [← Lp.multiplicationOperator_apply, map_zero]; exact hardySubmodule.zero_mem⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Nx, hNx⟩ := ihx; obtain ⟨Ny, hNy⟩ := ihy; refine ⟨Nx + Ny, ?_⟩
    rw [← Lp.multiplicationOperator_apply, map_add, Lp.multiplicationOperator_apply,
      Lp.multiplicationOperator_apply]
    refine hardySubmodule.add_mem ?_ ?_
    · rw [show ((Nx + Ny : ℕ) : ℤ) = (Ny : ℤ) + (Nx : ℤ) by omega,
        ← TauCeti.fourierLp_smul_fourierLp_smul]; exact hmul_mem Ny hNx
    · rw [show ((Nx + Ny : ℕ) : ℤ) = (Nx : ℤ) + (Ny : ℤ) by omega,
        ← TauCeti.fourierLp_smul_fourierLp_smul]; exact hmul_mem Nx hNy
  | smul c x _ ihx =>
    obtain ⟨Nx, hNx⟩ := ihx; refine ⟨Nx, ?_⟩
    rw [← Lp.multiplicationOperator_apply, map_smul, Lp.multiplicationOperator_apply]
    exact hardySubmodule.smul_mem c hNx

private lemma l2_bound_of_orth_diffQuotient {b : HInfty} (hb : b ∈ closedBall 0 1)
    {f : DeBrangesRovnyakSpace b}
    (hf_orth_Q : ∀ w : ball (0 : ℂ) 1, ⟪f, diffQuotientSymbol b hb w⟫_ℂ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : L2T,
      ‖⟪star (hInftyBoundaryEquiv b : LinfT) • (DeBrangesRovnyakSpace.toHardy b f : L2T), q⟫_ℂ‖ ^ 2
        ≤ C * (‖q‖ ^ 2 - ‖(hInftyBoundaryEquiv b : LinfT) • q‖ ^ 2) := by
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT); set h := DeBrangesRovnyakSpace.toHardy b f
  obtain ⟨seq, hseq0, hseq_step, hseq_k₀, hseq_norm⟩ := exists_shift_orbit_of_orth_resolvent
    (DeBrangesRovnyakSpace.opNorm_backwardShift_le_one b hb)
    (backwardShift_comp_adjoint_add_rankOne hb) (backwardShift_reproducingKernel_zero hb)
    (fun w ↦ by simpa only [diffQuotientSymbol_def] using hf_orth_Q w)
  have hseq_toHardy : ∀ N : ℕ, DeBrangesRovnyakSpace.toHardy b (seq N) = (hardyShift ^ N) h := by
    intro N; induction N with
    | zero => rw [hseq0, pow_zero, one_apply_eq_self]
    | succ k ih =>
      have hback : hardyBackwardShift (DeBrangesRovnyakSpace.toHardy b (seq (k + 1))) =
          (hardyShift ^ k) h := by
        rw [← DeBrangesRovnyakSpace.toHardy_backwardShift b hb, hseq_step k, ih]
      have h0_eval : ⟪hardyBasis 0, DeBrangesRovnyakSpace.toHardy b (seq (k + 1))⟫_ℂ = 0 := by
        rw [← hardySpace_reproducingKernel_zero, HardySpace.inner_reproducingKernel,
          ← DeBrangesRovnyakSpace.diskFunction_def, ← DeBrangesRovnyakSpace.inner_reproducingKernel]
        exact hseq_k₀ k
      have hdec := DFunLike.congr_fun hardyShift_comp_hardyBackwardShift_add_rankOne
        (DeBrangesRovnyakSpace.toHardy b (seq (k + 1)))
      simp only [add_apply, comp_apply, rankOne_apply, one_apply_eq_self] at hdec
      rw [hback, h0_eval, zero_smul, add_zero] at hdec
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, hdec]
  set C : ℝ := ‖f‖ ^ 2 - ‖h‖ ^ 2
  have hC_nn : 0 ≤ C := by
    have := DeBrangesRovnyakSpace.norm_toHardy_le hb f; nlinarith [norm_nonneg h, norm_nonneg f]
  have hSn_norm : ∀ N : ℕ, ‖(hardyShift ^ N) h‖ = ‖h‖ := fun N ↦ by
    induction N with
    | zero => rw [pow_zero, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply,
        isometry_hardyShift.norm_map_of_map_zero (map_zero _), ih]
  have hhardy_bd : ∀ (N : ℕ) (u : HardySpace),
      ‖⟪(hardyShift ^ N) h, analyticToeplitz b u⟫_ℂ‖ ^ 2 ≤
        C * (‖u‖ ^ 2 - ‖analyticToeplitz b u‖ ^ 2) := fun N u ↦ by
    obtain ⟨wN, hwN⟩ := (mem_range_toHardy_iff_adjoint_mem_range_coSpace hb _).mp ⟨seq N, rfl⟩
    change toHardyCoSpace b wN = ((analyticToeplitz b)†) (DeBrangesRovnyakSpace.toHardy b (seq N))
      at hwN
    have hnsq := norm_sq_deBrangesRovnyak_eq hb (seq N) wN hwN
    rw [hseq_norm N, hseq_toHardy N, hSn_norm N] at hnsq
    set D : HardySpace →L[ℂ] HardySpace := CFC.sqrt (coDefectOp b)
    let vN := OperatorRange.preimageOrth D wN
    have hvN_apply : D vN.1 = ((analyticToeplitz b)†) ((hardyShift ^ N) h) := by
      rw [OperatorRange.apply_preimageOrth D wN, ← toHardyCoSpace_apply, hwN, hseq_toHardy N]
    have hvN_norm : ‖vN.1‖ ^ 2 = C := by rw [Submodule.norm_coe, ← OperatorRange.norm_def]; linarith
    have hD_sa : IsSelfAdjoint D := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hinner_eq : ⟪(hardyShift ^ N) h, analyticToeplitz b u⟫_ℂ = ⟪vN.1, D u⟫_ℂ := by
      rw [← adjoint_inner_left (analyticToeplitz b), ← hvN_apply, hD_sa.isSymmetric.apply_clm]
    rw [hinner_eq, ← norm_sqrt_coDefectOp_sq hb u, ← hvN_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm vN.1 (D u)) 2
  refine ⟨C, hC_nn, ?_⟩
  have hspan_bd : ∀ q ∈ Submodule.span ℂ (Set.range (fourierBasis (T := 1))),
      ‖⟪star bB • (h : L2T), q⟫_ℂ‖ ^ 2 ≤ C * (‖q‖ ^ 2 - ‖bB • q‖ ^ 2) := fun q hq ↦ by
    obtain ⟨N, hN⟩ := fourierLp_smul_mem_hardySubmodule_of_span hq
    let u : HardySpace := ⟨fourierLp (T := 1) ∞ (N : ℤ) • q, hN⟩
    have h1 := hhardy_bd N u
    have hu_norm : ‖u‖ = ‖q‖ := norm_fourierLp_smul (N : ℤ) q
    have hTu_coe : ((analyticToeplitz b u : HardySpace) : L2T) =
        fourierLp (T := 1) ∞ (N : ℤ) • (bB • q) := by
      rw [coe_analyticToeplitz]; exact smul_comm_L2 bB (fourierLp (T := 1) ∞ (N : ℤ)) q
    have hTu_norm : ‖analyticToeplitz b u‖ = ‖bB • q‖ := by
      rw [← Submodule.norm_coe, hTu_coe, norm_fourierLp_smul]
    have hinner_eq : ⟪(hardyShift ^ N) h, analyticToeplitz b u⟫_ℂ =
        ⟪star bB • (h : L2T), q⟫_ℂ := by
      change ⟪((hardyShift ^ N) h : L2T), ((analyticToeplitz b u : HardySpace) : L2T)⟫_ℂ = _
      rw [coe_pow_hardyShift_apply, hTu_coe, inner_smul_L2_right, TauCeti.star_fourierLp,
        TauCeti.fourierLp_smul_fourierLp_smul, neg_add_cancel, TauCeti.fourierLp_zero_smul,
        inner_smul_L2_right]
    rwa [hu_norm, hTu_norm, hinner_eq] at h1
  have hmul_cont : Continuous fun q : L2T ↦ bB • q :=
    (Lp.multiplicationOperator (E := ℂ) bB).continuous.congr
      (fun q ↦ Lp.multiplicationOperator_apply bB q)
  have hclosed : IsClosed {q : L2T |
      ‖⟪star bB • (h : L2T), q⟫_ℂ‖ ^ 2 ≤ C * (‖q‖ ^ 2 - ‖bB • q‖ ^ 2)} :=
    isClosed_le (((innerSL ℂ (star bB • (h : L2T))).continuous.norm).pow 2)
      (continuous_const.mul ((continuous_norm.pow 2).sub ((hmul_cont.norm).pow 2)))
  have hdense : Dense (Submodule.span ℂ (Set.range (fourierBasis (T := 1))) : Set L2T) :=
    dense_iff_topologicalClosure_eq_top.mpr (fourierBasis (T := 1)).dense_span
  intro q; exact (hdense.closure_eq ▸ hclosed.closure_subset_iff.mpr hspan_bd) (Set.mem_univ q)

private lemma lintegral_reg_quotient_le {b : HInfty} (hb : b ∈ closedBall 0 1) {h : HardySpace}
    {C : ℝ} (hC_nn : 0 ≤ C) (hL2_bd : ∀ q : L2T,
      ‖⟪star (hInftyBoundaryEquiv b : LinfT) • (h : L2T), q⟫_ℂ‖ ^ 2 ≤
        C * (‖q‖ ^ 2 - ‖(hInftyBoundaryEquiv b : LinfT) • q‖ ^ 2)) (n : ℕ) :
    ∫⁻ t : UnitAddCircle, ENNReal.ofReal (‖(hInftyBoundaryEquiv b : LinfT) t‖ ^ 2 *
      ‖(h : L2T) t‖ ^ 2 / (1 - ‖(hInftyBoundaryEquiv b : LinfT) t‖ ^ 2 + 1 / ((n : ℝ) + 1)))
        ∂volume ≤ ENNReal.ofReal C := by
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT); set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  set denom : UnitAddCircle → ℝ := fun t ↦ 1 - ‖bB t‖ ^ 2 + ε
  set φn : UnitAddCircle → ℂ := fun t ↦ ((denom t : ℂ)⁻¹) * (star (bB t) * (h : L2T) t)
  set gn : UnitAddCircle → ℝ := fun t ↦ ‖bB t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 / denom t
  have hdenom_ge : ∀ᵐ t ∂μT, ε ≤ denom t :=
    (ae_norm_hInftyBoundaryEquiv_le_one hb).mono fun t ht ↦ by
      dsimp only [denom]; nlinarith [norm_nonneg (bB t)]
  have hden_meas : AEStronglyMeasurable denom μT :=
    (aestronglyMeasurable_const.sub ((Lp.aestronglyMeasurable bB).norm.pow 2)).add
      aestronglyMeasurable_const
  have hφn_memLp : MemLp φn 2 μT :=
    ((Lp.memLp (h : L2T)).const_mul ((ε⁻¹ : ℝ) : ℂ)).mono
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable hden_meas).aemeasurable.inv.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable bB)).aemeasurable.mul
          (Lp.aestronglyMeasurable (h : L2T)).aemeasurable)).aestronglyMeasurable) <| by
      filter_upwards [ae_norm_hInftyBoundaryEquiv_le_one hb, hdenom_ge] with t hbt hd
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hε_pos.trans_le hd).le,
        norm_mul, norm_star, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      exact mul_le_mul (inv_anti₀ hε_pos hd) (mul_le_of_le_one_left (norm_nonneg _) hbt)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hε_pos.le)
  let qn : L2T := hφn_memLp.toLp φn
  have hgn_int : Integrable gn μT :=
    ((integrable_norm_sq_L2 (h : L2T)).const_mul ε⁻¹).mono'
      ((((Lp.aestronglyMeasurable bB).norm.aemeasurable.pow_const 2).mul
        ((Lp.aestronglyMeasurable (h : L2T)).norm.aemeasurable.pow_const 2)).div
        hden_meas.aemeasurable).aestronglyMeasurable <| by
      filter_upwards [ae_norm_hInftyBoundaryEquiv_le_one hb, hdenom_ge] with t hbt hd
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (hε_pos.trans_le hd).le), div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ hε_pos hd)
        (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (bB t)]))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr hε_pos.le)
  have hgn_nn : ∀ᵐ t ∂μT, 0 ≤ gn t := hdenom_ge.mono fun t hd ↦
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hε_pos.trans_le hd).le
  have hIn_eq : ⟪star bB • (h : L2T), qn⟫_ℂ = ((∫ t : UnitAddCircle, gn t ∂μT : ℝ) : ℂ) := by
    rw [L2.inner_def]; change _ = Complex.ofRealCLM (∫ t : UnitAddCircle, gn t ∂μT)
    rw [← Complex.ofRealCLM.integral_comp_comm hgn_int]; refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae (star bB) (h : L2T), Lp.coeFn_star bB,
      hφn_memLp.coeFn_toLp] with t hmul hst hq
    rw [Lp.multiplicationOperator_apply] at hmul
    rw [hmul, smul_eq_mul, hst, Pi.star_apply, hq]; dsimp only [φn, gn]
    rw [RCLike.inner_apply, map_mul, starRingEnd_apply, star_star]
    have h1 : bB t * starRingEnd ℂ (bB t) = ((‖bB t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have h2 : starRingEnd ℂ ((h : L2T) t) * (h : L2T) t = ((‖(h : L2T) t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    change _ = ((‖bB t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 / denom t : ℝ) : ℂ)
    rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, ← h1, ← h2]
    simp only [Complex.star_def]; ring
  have hRHS_le : ‖qn‖ ^ 2 - ‖bB • qn‖ ^ 2 ≤ ∫ t : UnitAddCircle, gn t ∂μT := by
    rw [← norm_defectSqrt_smul_sq hb qn, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_mono_ae (integrable_norm_sq_L2 _) hgn_int ?_
    filter_upwards [Lp.multiplicationOperator_ae (defectSqrt b hb) qn, ae_defectSqrt hb,
      ae_norm_hInftyBoundaryEquiv_le_one hb, hdenom_ge, hφn_memLp.coeFn_toLp]
      with t hsm hs hbt hd hq
    have hd_pos : 0 < denom t := hε_pos.trans_le hd
    rw [Lp.multiplicationOperator_apply] at hsm
    rw [hsm, smul_eq_mul, hs, hq]; dsimp only [φn, gn]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by nlinarith [norm_nonneg (bB t)]), norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hd_pos.le, norm_mul, norm_star, mul_pow, inv_pow, mul_pow, div_eq_inv_mul]
    have hfrac : (1 - ‖bB t‖ ^ 2) * ((denom t) ^ 2)⁻¹ ≤ (denom t)⁻¹ := by
      rw [mul_inv_le_iff₀ (sq_pos_of_pos hd_pos), inv_mul_eq_div, div_eq_mul_inv, sq (denom t),
        mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]; dsimp only [denom]; linarith
    have := mul_le_mul_of_nonneg_right hfrac
      (mul_nonneg (sq_nonneg ‖bB t‖) (sq_nonneg ‖(h : L2T) t‖))
    linarith
  have hJ_nn : 0 ≤ ∫ t : UnitAddCircle, gn t ∂μT := integral_nonneg_of_ae hgn_nn
  have hbd_n := hL2_bd qn; rw [hIn_eq, Complex.norm_real, Real.norm_of_nonneg hJ_nn] at hbd_n
  have hJ_le_C : ∫ t : UnitAddCircle, gn t ∂μT ≤ C := by
    have hsq := hbd_n.trans (mul_le_mul_of_nonneg_left hRHS_le hC_nn)
    rcases eq_or_lt_of_le hJ_nn with h0 | hpos <;> nlinarith
  rw [haar_vol, ← ofReal_integral_eq_lintegral_ofReal hgn_int hgn_nn]
  exact ENNReal.ofReal_le_ofReal hJ_le_C

private lemma not_mem_extremePoints_of_l2_bound {b : HInfty} (hb : b ∈ closedBall 0 1)
    {h : HardySpace} (hh : h ≠ 0) {C : ℝ} (hC_nn : 0 ≤ C) (hL2_bd : ∀ q : L2T,
      ‖⟪star (hInftyBoundaryEquiv b : LinfT) • (h : L2T), q⟫_ℂ‖ ^ 2 ≤
        C * (‖q‖ ^ 2 - ‖(hInftyBoundaryEquiv b : LinfT) • q‖ ^ 2)) :
    b ∉ extremePoints ℝ (closedBall 0 1) := by
  intro hext; set bB : LinfT := (hInftyBoundaryEquiv b : LinfT)
  let F : ℕ → UnitAddCircle → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (‖bB t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 / (1 - ‖bB t‖ ^ 2 + 1 / ((n : ℝ) + 1)))
  have hF_meas : ∀ n, AEMeasurable (F n) volume := fun n ↦ by
    rw [haar_vol]
    have hb2 := (Lp.aestronglyMeasurable bB).norm.aemeasurable.pow_const 2
    have hh2 := (Lp.aestronglyMeasurable (h : L2T)).norm.aemeasurable.pow_const 2
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((hb2.mul hh2).div ((aemeasurable_const.sub hb2).add aemeasurable_const))
  have hb_le1_vol : ∀ᵐ t ∂volume, ‖bB t‖ ≤ 1 := by
    rw [haar_vol]; exact ae_norm_hInftyBoundaryEquiv_le_one hb
  have hb_ae_vol : ∀ᵐ t ∂volume, bB t = radialBoundaryValue b t := by
    rw [haar_vol]; exact ae_hInftyBoundaryEquiv b
  have hh_ne_vol : ∀ᵐ t ∂volume, (h : L2T) t ≠ 0 := by rw [haar_vol]; exact HardySpace.ae_ne_zero hh
  have hF_mono : ∀ᵐ t ∂volume, Monotone fun n ↦ F n t :=
    hb_le1_vol.mono fun t hbt m n hmn ↦ ENNReal.ofReal_le_ofReal <|
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by
        have h0 : 0 ≤ 1 - ‖bB t‖ ^ 2 := by nlinarith [norm_nonneg (bB t)]
        positivity) (by gcongr)
  have hsup_le : ∫⁻ t : UnitAddCircle, (⨆ n : ℕ, F n t) ∂volume ≤ ENNReal.ofReal C := by
    rw [lintegral_iSup' hF_meas hF_mono]; exact iSup_le (lintegral_reg_quotient_le hb hC_nn hL2_bd)
  have hsup_lt_top : ∀ᵐ t ∂volume, (⨆ n : ℕ, F n t) < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup hF_meas) (hsup_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hb_ne : b ≠ 0 := fun h0 ↦ not_mem_extremePoints_closedBall_of_norm_lt_one (b := 0)
    (by rw [norm_zero]; exact zero_lt_one) (h0 ▸ hext)
  obtain ⟨Cb, ub, hCb, hub, hb_fac⟩ := exists_inner_outer_mul_eq hb_ne
  have hb_ae_ub : ∀ᵐ t ∂volume, ‖radialBoundaryValue b t‖ = ‖radialBoundaryValue ub t‖ := by
    filter_upwards [hCb.2, fatouRadialLimitProperty ub] with t ⟨LC, hLC, hnC⟩ ⟨Lu, hLu⟩
    have hmul := hLC.mul hLu; rw [← hb_fac] at hmul
    rw [hmul.radialBoundaryValue_eq, norm_mul, hnC, one_mul, hLu.radialBoundaryValue_eq]
  have hb_ae_ne : ∀ᵐ t ∂volume, radialBoundaryValue b t ≠ 0 :=
    (hb_ae_ub.and hub.2.2.1).mono fun t ⟨heq, hne⟩ ↦
      norm_ne_zero_iff.mp (heq ▸ norm_ne_zero_iff.mpr hne)
  have hb_log_int : Integrable (fun t ↦ Real.log ‖radialBoundaryValue b t‖) volume :=
    hub.2.2.2.1.congr (hb_ae_ub.mono fun t ht ↦ congrArg Real.log ht.symm)
  have hh_log_int := log_norm_integrable_of_hardySpace_ne_zero hh
  have hae_lt1 : ∀ᵐ t ∂volume, ‖radialBoundaryValue b t‖ < 1 := by
    filter_upwards [hsup_lt_top, hb_ae_vol, hb_le1_vol, hb_ae_ne, hh_ne_vol]
      with t hlt hbd hle1 _ hhne
    by_contra hge
    have h1 : ‖bB t‖ = 1 := le_antisymm hle1 (by rw [hbd]; linarith)
    have hp : 0 < ‖bB t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 :=
      mul_pos (by rw [h1]; norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hhne))
    obtain ⟨N, hN⟩ := exists_nat_gt ((⨆ n : ℕ, F n t).toReal / (‖bB t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2))
    have hFn : F N t = ENNReal.ofReal (((N : ℝ) + 1) * (‖bB t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2)) := by
      dsimp only [F]; congr 1
      rw [h1, one_pow, sub_self, zero_add, one_mul, div_eq_mul_inv, one_div, inv_inv]; ring
    have hgt : (⨆ n : ℕ, F n t) < F N t := by
      rw [hFn, ← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by have := (div_lt_iff₀ hp).mp hN; nlinarith)
    exact (le_iSup (fun n ↦ F n t) N).not_gt hgt
  let Q : UnitAddCircle → ℝ := fun t ↦
    ‖radialBoundaryValue b t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 / (1 - ‖radialBoundaryValue b t‖ ^ 2)
  have hQ_le_sup : ∀ᵐ t ∂volume, ENNReal.ofReal (Q t) ≤ ⨆ n : ℕ, F n t := by
    filter_upwards [hae_lt1, hb_ae_vol] with t hlt hbd
    have hd_pos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 := by
      nlinarith [norm_nonneg (radialBoundaryValue b t)]
    have hden : Tendsto (fun n : ℕ ↦ 1 - ‖bB t‖ ^ 2 + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (1 - ‖bB t‖ ^ 2)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim : Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 (ENNReal.ofReal (Q t))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp <| by
        dsimp only [Q]; rw [← hbd]
        exact tendsto_const_nhds.div hden (by rw [hbd]; exact hd_pos.ne')
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ le_iSup (fun k ↦ F k t) n)
  have hQ_int : Integrable Q volume := by
    have hb2m : AEMeasurable (fun t : UnitAddCircle ↦ ‖radialBoundaryValue b t‖ ^ 2) volume :=
      (integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable.pow_const 2
    have hh2m : AEMeasurable (fun t : UnitAddCircle ↦ ‖(h : L2T) t‖ ^ 2) volume := by
      rw [haar_vol]; exact (Lp.aestronglyMeasurable (h : L2T)).norm.aemeasurable.pow_const 2
    refine ⟨((hb2m.mul hh2m).div (aemeasurable_const.sub hb2m)).aestronglyMeasurable, ?_⟩
    have hcongr : (fun t ↦ ‖Q t‖ₑ) =ᵐ[volume] fun t ↦ ENNReal.ofReal (Q t) :=
      hae_lt1.mono fun t hlt ↦ by
        dsimp only; rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
          (sq_nonneg _)) (by nlinarith [norm_nonneg (radialBoundaryValue b t)]))]
    exact ((lintegral_congr_ae hcongr).trans_le (lintegral_mono_ae hQ_le_sup)).trans_lt
      (hsup_le.trans_lt ENNReal.ofReal_lt_top)
  have hlog_def_int :
      Integrable (fun t : UnitAddCircle ↦ Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2)) volume := by
    refine ((hQ_int.sub (hb_log_int.const_mul 2)).sub (hh_log_int.const_mul 2)).mono'
      (Real.measurable_log.comp_aemeasurable (aemeasurable_const.sub
        ((integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable.pow_const
          2))).aestronglyMeasurable ?_
    filter_upwards [hae_lt1, hb_ae_ne, hh_ne_vol] with t hlt hbne hhne
    have hd_pos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 := by
      nlinarith [norm_nonneg (radialBoundaryValue b t)]
    have hb_pos : 0 < ‖radialBoundaryValue b t‖ := norm_pos_iff.mpr hbne
    have hh_pos : 0 < ‖(h : L2T) t‖ := norm_pos_iff.mpr hhne
    have hQ_pos : 0 < Q t :=
      div_pos (mul_pos (sq_pos_of_pos hb_pos) (sq_pos_of_pos hh_pos)) hd_pos
    have hlogQ : Real.log (Q t) = 2 * Real.log ‖radialBoundaryValue b t‖ +
        2 * Real.log ‖(h : L2T) t‖ - Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2) := by
      dsimp only [Q]
      rw [Real.log_div (mul_pos (sq_pos_of_pos hb_pos) (sq_pos_of_pos hh_pos)).ne' hd_pos.ne',
        Real.log_mul (sq_pos_of_pos hb_pos).ne' (sq_pos_of_pos hh_pos).ne',
        Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hd_pos.le
      (by nlinarith [sq_nonneg ‖radialBoundaryValue b t‖]))]
    dsimp only [Pi.sub_apply]; linarith [Real.log_le_sub_one_of_pos hQ_pos]
  exact (not_mem_extremePoints_closedBall_hInfty_iff_integrable hb).mpr ⟨hae_lt1, hlog_def_int⟩ hext

/-- **Completeness of difference quotients for extreme symbols** ([FM, Cor. 26.18]).
If $b \in \overline{B}_{H^\infty}(0, 1)$ is an extreme point of the closed unit ball, then
$\{Q_\lambda^b : \lambda \in \mathbb{D}\}$ has dense linear span in $\mathcal{H}(b)$. -/
theorem dense_span_diffQuotientSymbol_of_mem_extremePoints
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hext : b ∈ extremePoints ℝ (closedBall 0 1)) :
    Dense (Submodule.span ℂ (Set.range (diffQuotientSymbol b hb)) :
      Set (DeBrangesRovnyakSpace b)) := by
  set S := Submodule.span ℂ (Set.range (diffQuotientSymbol b hb)); set Ksub := S.topologicalClosure
  have : CompleteSpace Ksub := S.isClosed_topologicalClosure.completeSpace_coe
  rw [dense_iff_topologicalClosure_eq_top]; change Ksub = ⊤
  suffices horth : Ksubᗮ = ⊥ by
    rw [← Submodule.orthogonal_orthogonal Ksub, horth, Submodule.bot_orthogonal_eq_top]
  refine (Submodule.eq_bot_iff _).mpr fun f hf_mem ↦ ?_; by_contra hf_ne
  have hh_ne : DeBrangesRovnyakSpace.toHardy b f ≠ 0 := fun h0 ↦ hf_ne <|
    DeBrangesRovnyakSpace.injective_toHardy b (h0.trans (map_zero _).symm)
  have hf_orth_Q : ∀ w : ball (0 : ℂ) 1, ⟪f, diffQuotientSymbol b hb w⟫_ℂ = 0 := fun w ↦ by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal Ksub f).mp hf_mem (diffQuotientSymbol b hb w)
      (Submodule.le_topologicalClosure S (Submodule.subset_span ⟨w, rfl⟩)), map_zero]
  obtain ⟨C, hC_nn, hL2_bd⟩ := l2_bound_of_orth_diffQuotient hb hf_orth_Q
  exact not_mem_extremePoints_of_l2_bound hb hh_ne hC_nn hL2_bd hext

/-- **Theorem 1 (second part).** If $b \in \overline{B}_{H^\infty}(0, 1)$ is an extreme point of
the closed unit ball, then the range of $C H_{\bar{b}} : H^2 \to \mathcal{H}(b)$ is dense in
$\mathcal{H}(b)$. -/
theorem dense_range_hankelConjToDeBrangesRovnyak_of_mem_extremePoints
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hext : b ∈ extremePoints ℝ (closedBall 0 1)) :
    Dense (Set.range (hankelConjToDeBrangesRovnyak b hb)) := by
  refine (dense_span_diffQuotientSymbol_of_mem_extremePoints hb hext).mono ?_
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    exact ⟨HardySpace.reproducingKernel w, hankelConjToDeBrangesRovnyak_reproducingKernel hb w⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨f₁, rfl⟩ := ih₁; obtain ⟨f₂, rfl⟩ := ih₂; exact ⟨f₁ + f₂, map_add _ f₁ f₂⟩
  | smul c _ _ ih =>
    obtain ⟨f, rfl⟩ := ih; exact ⟨starRingEnd ℂ c • f, by rw [map_smulₛₗ, starRingEnd_self_apply]⟩

/-- **Inner special case** (eq. `(\ref{range})`). When $b$ is an inner function, the lifted
anti-linear map $C H_{\bar{b}} : H^2 \to \mathcal{H}(b)$ is surjective. -/
theorem surjective_hankelConjToDeBrangesRovnyak_of_isInnerElement
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsInnerElement b) :
    Function.Surjective
      (hankelConjToDeBrangesRovnyak b (mem_closedBall_zero_iff.mpr hb.norm_le_one)) := by
  have hb1 : b ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr hb.norm_le_one
  set bB : LinfT := (hInftyBoundaryEquiv b : LinfT)
  have hco0 : coDefectOp b = 0 := by
    rw [coDefectOp_def,
      (isometry_iff_adjoint_comp_self _).mp (isometry_analyticToeplitz_of_isInnerElement hb)]
    exact sub_self _
  have hunit : bB * star bB = 1 := by
    have hinner : TauCeti.IsInnerMultiplier bB := isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hb
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul bB (star bB), Lp.coeFn_star bB,
      Lp.coeFn_one (E := ℂ) (μ := μT), hinner.ae_norm_eq_one] with t hmul hst h1 hn1
    rw [hmul, Pi.mul_apply, hst, Pi.star_apply, h1, Pi.one_apply, Complex.star_def,
      Complex.mul_conj', hn1]; norm_num
  intro g
  have hadj0 : ((analyticToeplitz b)†) (DeBrangesRovnyakSpace.toHardy b g) = 0 := by
    obtain ⟨w, hw⟩ := (mem_range_toHardy_iff_adjoint_mem_range_coSpace hb1
      (DeBrangesRovnyakSpace.toHardy b g)).mp ⟨g, rfl⟩
    change toHardyCoSpace b w = _ at hw; rw [← hw, toHardyCoSpace_apply]
    obtain ⟨u, hu⟩ := w.property; change CFC.sqrt (coDefectOp b) u = w.val at hu
    rw [← hu, hco0, CFC.sqrt_zero, zero_apply]
  have horth : star bB • (DeBrangesRovnyakSpace.toHardy b g : L2T) ∈ hardySubmoduleᗮ := by
    rw [← Submodule.starProjection_apply_eq_zero_iff]
    have htoep : toeplitz (star bB) (DeBrangesRovnyakSpace.toHardy b g) = 0 := by
      rwa [← TauCeti.adjoint_toeplitz, ← analyticToeplitz_def]
    simpa only [TauCeti.toeplitz_apply, comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, Lp.multiplicationOperator_apply,
      Submodule.coe_zero] using congrArg (fun x : HardySpace ↦ (x : L2T)) htoep
  let f : HardySpace :=
    hankelConjToHardy ⟨star bB • (DeBrangesRovnyakSpace.toHardy b g : L2T), horth⟩
  refine ⟨f, DeBrangesRovnyakSpace.injective_toHardy b (Subtype.ext ?_)⟩
  rw [toHardy_hankelConjToDeBrangesRovnyak, coe_hankelConjToHardy_hankel_conj,
    hankelConjToOrth_hankelConjToHardy]
  change hardySubmodule.starProjection
      (bB • (star bB • (DeBrangesRovnyakSpace.toHardy b g : L2T))) = _
  rw [smul_smul_L2, hunit, one_smul_L2,
    hardySubmodule.starProjection_eq_self_iff.mpr (DeBrangesRovnyakSpace.toHardy b g).2]

end Papers.arxiv_2205_09105
