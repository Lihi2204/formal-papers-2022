module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Bobrov, Boris Chinyaev, Viktor
   Kuznetsov, Dmitrii Minenkov, Daniil Yudakov, "Power Allocation Algorithms for Massive MIMO
   Systems with Multi-Antenna Users", arXiv:2201.08068 (v4), https://arxiv.org/abs/2201.08068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Papers.arxiv_2201_08068.AsymptoticPrecoding
public import Papers.arxiv_2201_08068.LowCorrelatedSINR
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
/-!
# Per-Antenna Power Constraints, KKT Optimality, and Intersection Method

Sections 4.3 and 4.5 (Algorithm 1) of Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Dmitrii
Minenkov, and Daniil Yudakov, *"Power Allocation Algorithms for Massive MIMO Systems with
Multi-Antenna Users"* (`arXiv:2201.08068v4`).

## Source correspondence
- `interacttfssample.tex:679-713` (`\label{opt4}`, `\label{lagrang}`, `\label{system_KKT_2}`):
  `mimoPowerGainMatrix`, `papcLogProgram`, `papcLagrangian`, `papcLogProgram_lagrangian_eq`,
  `IsPAPCKKTSolution`, `isPAPCKKTSolution_iff_mulVec`, `isPAPCKKTSolution_iff_isKKTPoint`.
- `interacttfssample.tex:671-715` (Theorem 9): `existsUnique_papc_maximizer`,
  `papcLogProgram_hasMFCQ_of_pos`, `IsPAPCKKTSolution.sum_log_le_of_feasible`,
  `IsPAPCKKTSolution.eq_of_sum_log_eq`, `exists_isPAPCKKTSolution_of_isMax`,
  `exists_papcKKTSolution`, `IsPAPCKKTSolution.sum_lam_eq`, `IsPAPCKKTSolution.exists_pos_lam`,
  `eventually_mimoSpectralEfficiency_lt_of_isPAPCKKTSolution`,
  `exists_papcKKTSolution_asymptotic_mimoSpectralEfficiency_opt`.
- `interacttfssample.tex:716-740` (4 cases & Eq. (30) `\label{1lambd}`): `mimoActiveGainSubmatrix`,
  `not_exists_papcKKTSolution_of_not_mem_range_active`, `papcKKTSolution_unique_of_isUnit_det`,
  `exists_isPAPCKKTSolution_linearIndependent_support`,
  `existsUnique_active_antenna_eq_of_isUnit_det`, `IsPAPCKKTSolution.active_mulVec_and_ker_orthog`,
  `IsPAPCKKTSolution.eq_single_active_closed_form`.
- `interacttfssample.tex:842-870` (Algorithm 1 `\label{OPT Scheme}`): `papcHyperplaneOpt`,
  `papcHyperplaneOpt_isMax_of_feasible`, `papcRawStart`, `papcEqualStart`, `papcRayStep`,
  `papcEqualStart_isPerAntennaPowerFeasible`, `papcIntersectionAlg1`,
  `papcIntersectionAlg1_eq_hyperplaneOpt_of_feasible`, `papcIntersectionAlg1_feasible_and_improves`,
  `papcIntersectionAlg1_strict_improves`.
-/
public section
open Filter Set Matrix
open scoped BigOperators Topology
namespace Papers.arxiv_2201_08068
variable {T : ℕ} {ιL : Type*}

/-! ### 1. Power-Gain Matrix, Nonlinear Program, Lagrangian, and KKT System -/
/-- Squared-magnitude power-gain matrix $\bm A$ with entries $A_{t,l} = |W'_{t,l}|^2$. -/
def mimoPowerGainMatrix (W' : Matrix (Fin T) ιL ℂ) : Matrix (Fin T) ιL ℝ :=
  .of fun t l ↦ Complex.normSq (W' t l)
theorem mimoPowerGainMatrix_def (W' : Matrix (Fin T) ιL ℂ) :
    mimoPowerGainMatrix W' = Matrix.of fun t l ↦ Complex.normSq (W' t l) := by rfl
@[simp, grind =] theorem mimoPowerGainMatrix_apply (W' : Matrix (Fin T) ιL ℂ) (t : Fin T) (l : ιL) :
    mimoPowerGainMatrix W' t l = Complex.normSq (W' t l) := by rfl
/-- Nonnegativity of every entry of `mimoPowerGainMatrix`. -/
theorem mimoPowerGainMatrix_nonneg (W' : Matrix (Fin T) ιL ℂ) (t : Fin T) (l : ιL) :
    0 ≤ mimoPowerGainMatrix W' t l := Complex.normSq_nonneg (W' t l)
/-- Matrix-vector product identity $(\bm A \bm p)_t = \sum_l |W'_{t,l}|^2 p_l$. -/
@[simp] theorem mimoPowerGainMatrix_mulVec [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ)
    (t : Fin T) : (mimoPowerGainMatrix W').mulVec p t = mimoAntennaPower W' p t := by
  rw [Matrix.mulVec, dotProduct, mimoAntennaPower_def]; rfl
/-- Smooth NLP on `EuclideanSpace ℝ ιL` minimizing $-\sum_l \ln(x_l)$ subject to PAPC. -/
noncomputable def papcLogProgram [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ ιL) (Fin 0) (Fin T) where
  obj x := -∑ l, Real.log (x l); eqCon := Fin.elim0
  ineqCon t x := P_tot / (T : ℝ) - mimoAntennaPower W' (fun l ↦ x l) t
theorem papcLogProgram_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) :
    papcLogProgram W' P_tot =
      { obj := fun x ↦ -∑ l, Real.log (x l), eqCon := Fin.elim0,
        ineqCon := fun t x ↦ P_tot / (T : ℝ) - mimoAntennaPower W' (fun l ↦ x l) t } := by rfl
/-- Lagrangian $-\sum_l \ln(p_l) + \sum_t \lambda_t ((\bm A \bm p)_t - P_{\mathrm{tot}} / T)$. -/
noncomputable def papcLagrangian [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (p : ιL → ℝ)
    (lam : Fin T → ℝ) : ℝ :=
  -(∑ l, Real.log (p l)) + ∑ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ))
theorem papcLagrangian_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (p : ιL → ℝ)
    (lam : Fin T → ℝ) : papcLagrangian W' P_tot p lam =
      -(∑ l, Real.log (p l)) + ∑ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ)) := by rfl
/-- Agreement between `Optimization.NonlinearProgram.lagrangian` and `papcLagrangian`. -/
theorem papcLogProgram_lagrangian_eq [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (p : ιL → ℝ) (μ : Fin 0 → ℝ) (lam : Fin T → ℝ) :
    (papcLogProgram W' P_tot).lagrangian (WithLp.toLp 2 p) μ lam =
      papcLagrangian W' P_tot p lam := by
  rw [Optimization.NonlinearProgram.lagrangian_apply, papcLogProgram_def, papcLagrangian_def]
  dsimp only; rw [Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, sub_zero, sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- First-order PAPC KKT stationarity, complementary slackness, and dual nonnegativity. -/
def IsPAPCKKTSolution [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (p : ιL → ℝ)
    (lam : Fin T → ℝ) : Prop := (∀ l, p l * (∑ t, Complex.normSq (W' t l) * lam t) = 1) ∧
  (∀ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ)) = 0) ∧ (∀ t, 0 ≤ lam t)
theorem isPAPCKKTSolution_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (p : ιL → ℝ)
    (lam : Fin T → ℝ) : IsPAPCKKTSolution W' P_tot p lam =
      ((∀ l, p l * (∑ t, Complex.normSq (W' t l) * lam t) = 1) ∧
        (∀ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ)) = 0) ∧ (∀ t, 0 ≤ lam t)) := by rfl
@[simp, grind =] theorem isPAPCKKTSolution_iff [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (p : ιL → ℝ) (lam : Fin T → ℝ) : IsPAPCKKTSolution W' P_tot p lam ↔
      (∀ l, p l * (∑ t, Complex.normSq (W' t l) * lam t) = 1) ∧
        (∀ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ)) = 0) ∧ (∀ t, 0 ≤ lam t) := by rfl
/-- Equivalence between `IsPAPCKKTSolution` and its matrix-Hadamard form. -/
theorem isPAPCKKTSolution_iff_mulVec [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    {p : ιL → ℝ} (hp : ∀ l, p l ≠ 0) (lam : Fin T → ℝ) :
    IsPAPCKKTSolution W' P_tot p lam ↔ (mimoPowerGainMatrix W')ᵀ.mulVec lam = (fun l ↦ (p l)⁻¹) ∧
      (∀ t, lam t * ((mimoPowerGainMatrix W').mulVec p t - P_tot / (T : ℝ)) = 0) ∧
      (∀ t, 0 ≤ lam t) := by
  rw [isPAPCKKTSolution_iff, funext_iff]; refine and_congr (forall_congr' fun l ↦ ?_)
    (and_congr (forall_congr' fun _ ↦ by rw [mimoPowerGainMatrix_mulVec]) Iff.rfl)
  rw [show (mimoPowerGainMatrix W')ᵀ.mulVec lam l = ∑ t, Complex.normSq (W' t l) * lam t by
    simp [Matrix.mulVec, dotProduct]]
  exact ⟨eq_inv_of_mul_eq_one_right, fun h ↦ by rw [h, mul_inv_cancel₀ (hp l)]⟩
private noncomputable abbrev euclidProj (l : ιL) : StrongDual ℝ (EuclideanSpace ℝ ιL) :=
  EuclideanSpace.proj (𝕜 := ℝ) l
private lemma hasFDerivAt_papcObj [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    {x : EuclideanSpace ℝ ιL} (hx : ∀ l, 0 < x l) :
    HasFDerivAt (papcLogProgram W' P_tot).obj (-∑ l, (x l)⁻¹ • euclidProj l) x :=
  papcLogProgram_def W' P_tot ▸
    (HasFDerivAt.fun_sum fun l _ ↦ (euclidProj l).hasFDerivAt.log (hx l).ne').fun_neg
private lemma hasFDerivAt_papcIneq [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (t : Fin T) (x : EuclideanSpace ℝ ιL) : HasFDerivAt ((papcLogProgram W' P_tot).ineqCon t)
      (-∑ l, Complex.normSq (W' t l) • euclidProj l) x := by
  rw [papcLogProgram_def]; dsimp only; simpa [mimoAntennaPower_def] using
    (hasFDerivAt_const (P_tot / (T : ℝ)) x).fun_sub
      (HasFDerivAt.fun_sum fun l _ ↦ (euclidProj l).hasFDerivAt.const_mul _)
/-- Equivalence between `IsPAPCKKTSolution` and `Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem isPAPCKKTSolution_iff_isKKTPoint [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    {p : ιL → ℝ} (hFeas : IsPerAntennaPowerFeasible W' p P_tot) (lam : Fin T → ℝ) :
    IsPAPCKKTSolution W' P_tot p lam ↔
      (papcLogProgram W' P_tot).IsKKTPoint (WithLp.toLp 2 p) Fin.elim0 lam := by
  classical
  obtain ⟨hp_pos, hp_ant⟩ := (isPerAntennaPowerFeasible_iff W' p P_tot).mp hFeas
  have hEval (v : ιL → ℝ) : (fderiv ℝ (papcLogProgram W' P_tot).obj (WithLp.toLp 2 p) -
      (∑ i : Fin 0, (Fin.elim0 i : ℝ) •
        fderiv ℝ ((papcLogProgram W' P_tot).eqCon i) (WithLp.toLp 2 p)) -
      ∑ t : Fin T, lam t • fderiv ℝ ((papcLogProgram W' P_tot).ineqCon t) (WithLp.toLp 2 p))
        (WithLp.toLp 2 v) = ∑ l, (-(p l)⁻¹ + ∑ t, Complex.normSq (W' t l) * lam t) * v l := by
    rw [(hasFDerivAt_papcObj W' P_tot hp_pos).fderiv]
    simp_rw [fun t ↦ (hasFDerivAt_papcIneq W' P_tot t (WithLp.toLp 2 p)).fderiv]
    have hpr : ∀ l, euclidProj l (WithLp.toLp 2 v) = v l := fun _ ↦ rfl
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, sub_apply, neg_apply,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpr,
      mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    have hsw : ∑ t, lam t * ∑ l, Complex.normSq (W' t l) * v l =
        ∑ l, (∑ t, Complex.normSq (W' t l) * lam t) * v l := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change -(∑ l, (p l)⁻¹ * v l) + ∑ t, lam t * ∑ l, Complex.normSq (W' t l) * v l = _
    rw [hsw, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [isPAPCKKTSolution_iff, Optimization.NonlinearProgram.isKKTPoint_iff]
  refine ⟨fun ⟨hStat, hCompl, hNonneg⟩ ↦ ⟨⟨fun i ↦ Fin.elim0 i, fun t ↦ by
      rw [papcLogProgram_def]; exact sub_nonneg.mpr (hp_ant t)⟩,
    hNonneg, fun t ↦ by rw [papcLogProgram_def]; dsimp only; linarith [hCompl t], ?_⟩,
    fun ⟨_, hNonneg, hCompl, hStat⟩ ↦ ⟨fun l ↦ ?_, fun t ↦ by
      have hc := hCompl t; rw [papcLogProgram_def] at hc; dsimp only at hc; linarith, hNonneg⟩⟩
  · ext v; rw [hEval fun l ↦ v l, zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [eq_inv_of_mul_eq_one_right (hStat l)]; ring
  · have h := congr_arg (· (WithLp.toLp 2 (Pi.single l 1))) hStat; rw [hEval, zero_apply] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h; rw [show ∑ t, Complex.normSq (W' t l) * lam t = (p l)⁻¹ by linarith,
      mul_inv_cancel₀ (hp_pos l).ne']
/-! ### 2. Global Attainment, Uniqueness, Automatic MFCQ, and KKT Equivalence -/
private lemma strict_concave_papc_sum_log [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ} {P_tot : ℝ}
    {p q : ιL → ℝ} (hp : IsPerAntennaPowerFeasible W' p P_tot)
    (hq : IsPerAntennaPowerFeasible W' q P_tot) (hpq : p ≠ q) :
    IsPerAntennaPowerFeasible W' (fun l ↦ (p l + q l) / 2) P_tot ∧
      (∑ l, Real.log (p l) + ∑ l, Real.log (q l)) / 2 < ∑ l, Real.log ((p l + q l) / 2) := by
  obtain ⟨hp_pos, hp_ant⟩ := (isPerAntennaPowerFeasible_iff W' p P_tot).mp hp
  obtain ⟨hq_pos, hq_ant⟩ := (isPerAntennaPowerFeasible_iff W' q P_tot).mp hq
  refine ⟨(isPerAntennaPowerFeasible_iff W' _ P_tot).mpr ⟨fun l ↦ by linarith [hp_pos l, hq_pos l],
    fun t ↦ ?_⟩, ?_⟩
  · have : mimoAntennaPower W' (fun l ↦ (p l + q l) / 2) t =
        (mimoAntennaPower W' p t + mimoAntennaPower W' q t) / 2 := by
      simp only [mimoAntennaPower_def, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hp_ant t, hq_ant t]
  · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hpq; rw [← Finset.sum_add_distrib, Finset.sum_div]
    have h2 : (0 : ℝ) < 1 / 2 := by norm_num
    refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨l₀, Finset.mem_univ l₀, ?_⟩
    · have hc := strictConcaveOn_log_Ioi.concaveOn.2 (hp_pos l) (hq_pos l) h2.le h2.le (by norm_num)
      simp only [smul_eq_mul] at hc
      rw [show (1 / 2 : ℝ) * p l + (1 / 2 : ℝ) * q l = (p l + q l) / 2 by ring] at hc
      linarith
    · have hs := strictConcaveOn_log_Ioi.2 (hp_pos l₀) (hq_pos l₀) hl₀ h2 h2 (by norm_num)
      simp only [smul_eq_mul] at hs
      rw [show (1 / 2 : ℝ) * p l₀ + (1 / 2 : ℝ) * q l₀ = (p l₀ + q l₀) / 2 by ring] at hs
      linarith
/-- Existence and uniqueness of the global maximizer of $\sum_l \ln(p_l)$ under PAPC. -/
theorem existsUnique_papc_maximizer [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (hT : 0 < T) (hP : 0 < P_tot) (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) :
    ∃! p_star : ιL → ℝ, IsPerAntennaPowerFeasible W' p_star P_tot ∧ ∀ p,
      IsPerAntennaPowerFeasible W' p P_tot → ∑ l, Real.log (p l) ≤ ∑ l, Real.log (p_star l) := by
  classical
  let B : ℝ := 1 + ∑ t, ∑ l, Complex.normSq (W' t l); have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  let c : ℝ := P_tot / ((T : ℝ) * B); have hc : 0 < c := div_pos hP (mul_pos hTp hB)
  let p₀ : ιL → ℝ := fun _ ↦ c; have hp₀ (t) : mimoAntennaPower W' p₀ t ≤ P_tot / (T : ℝ) := by
    rw [mimoAntennaPower_def, ← Finset.sum_mul]
    have hR : ∑ l, Complex.normSq (W' t l) ≤ B := le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun t' : Fin T ↦ ∑ l, Complex.normSq (W' t' l))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ t))
    exact (mul_le_mul_of_nonneg_right hR hc.le).trans_eq
      (by dsimp [c]; field_simp [hB.ne', hTp.ne'])
  let M : ιL → ℝ := fun l ↦ max c (P_tot / mimoColNormSq W' l); let δ : ιL → ℝ := fun l ↦
    min c (Real.exp ((∑ j, Real.log (p₀ j)) - (∑ j, Real.log (M j)) + Real.log (M l) - 1))
  have hδ : ∀ l, 0 < δ l := fun _ ↦ lt_min hc (Real.exp_pos _)
  let K : Set (ιL → ℝ) := {p | ∀ l, p l ∈ Icc (δ l) (M l)} ∩
    ⋂ t, {p | mimoAntennaPower W' p t ≤ P_tot / (T : ℝ)}
  have hp₀K : p₀ ∈ K := ⟨fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩, mem_iInter.mpr hp₀⟩
  have hKc : IsCompact K := by
    refine (isCompact_pi_infinite fun _ ↦ isCompact_Icc).inter_right
      (isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const)
    simp only [mimoAntennaPower_def]
    exact continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l)
  obtain ⟨p_star, hpK, hp_max⟩ := hKc.exists_isMaxOn ⟨p₀, hp₀K⟩
    (continuousOn_finsetSum _ fun l _ ↦ ContinuousOn.comp Real.continuousOn_log
      (continuous_apply l).continuousOn fun _ hp ↦ ((hδ l).trans_le (hp.1 l).1).ne')
  have hp_feas : IsPerAntennaPowerFeasible W' p_star P_tot := (isPerAntennaPowerFeasible_iff
    W' p_star P_tot).mpr ⟨fun l ↦ (hδ l).trans_le (hpK.1 l).1, mem_iInter.mp hpK.2⟩
  have hp_glob : ∀ p, IsPerAntennaPowerFeasible W' p P_tot →
      ∑ l, Real.log (p l) ≤ ∑ l, Real.log (p_star l) := fun p hpf ↦ by
    obtain ⟨hp_pos, hp_ant⟩ := (isPerAntennaPowerFeasible_iff W' p P_tot).mp hpf
    have hp_up (l) : p l ≤ M l := by
      have hTot := ((isTotalPowerFeasible_iff W' p P_tot).mp (hpf.toTotalPowerFeasible hT)).2
      rw [mimoTotalPower_def] at hTot; have hS := Finset.single_le_sum (f := fun j ↦
        mimoColNormSq W' j * p j) (fun j _ ↦ mul_nonneg (mimoColNormSq_nonneg W' j) (hp_pos j).le)
          (Finset.mem_univ l)
      exact ((le_div_iff₀ (hCol l)).mpr (by linarith [hS.trans hTot])).trans (le_max_right _ _)
    by_cases hIn : ∀ l, δ l ≤ p l
    · exact hp_max ⟨fun l ↦ ⟨hIn l, hp_up l⟩, mem_iInter.mpr hp_ant⟩
    · push Not at hIn; obtain ⟨l₀, hl₀⟩ := hIn
      have hlt := (Real.log_lt_iff_lt_exp (hp_pos l₀)).mpr (hl₀.trans_le (min_le_right _ _))
      have hsp := Finset.add_sum_erase Finset.univ (fun l ↦ Real.log (p l)) (Finset.mem_univ l₀)
      have hsM := Finset.add_sum_erase Finset.univ (fun l ↦ Real.log (M l)) (Finset.mem_univ l₀)
      have her := Finset.sum_le_sum (s := Finset.univ.erase l₀) fun l _ ↦
        Real.log_le_log (hp_pos l) (hp_up l)
      exact ((show ∑ l, Real.log (p l) < ∑ j, Real.log (p₀ j) by linarith).trans_le
        (hp_max hp₀K)).le
  refine ⟨p_star, ⟨hp_feas, hp_glob⟩, fun q ⟨hqf, hqm⟩ ↦ ?_⟩; by_contra hne
  obtain ⟨hmf, hml⟩ := strict_concave_papc_sum_log hqf hp_feas hne
  linarith [hp_glob _ hmf, hp_glob q hqf, hqm p_star hp_feas]
/-- Automatic MFCQ (`HasMFCQ`) for `papcLogProgram` at every `p` when $T, P_{\mathrm{tot}} > 0$. -/
theorem papcLogProgram_hasMFCQ_of_pos [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (hT : 0 < T) (hP : 0 < P_tot) (p : ιL → ℝ) :
    (papcLogProgram W' P_tot).HasMFCQ (WithLp.toLp 2 p) := by
  rw [Optimization.NonlinearProgram.hasMFCQ_iff]
  refine ⟨linearIndependent_empty_type, -WithLp.toLp 2 p, fun i ↦ Fin.elim0 i, fun t ht ↦ ?_⟩
  rw [Optimization.NonlinearProgram.mem_activeSet_iff, papcLogProgram_def] at ht; dsimp only at ht
  rw [(hasFDerivAt_papcIneq W' P_tot t (WithLp.toLp 2 p)).fderiv]
  simp only [map_neg, neg_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, neg_neg]; change 0 < ∑ l, Complex.normSq (W' t l) * p l
  rw [← mimoAntennaPower_def, show mimoAntennaPower W' p t = P_tot / (T : ℝ) by linarith]
  exact div_pos hP (Nat.cast_pos.mpr hT)
private lemma sum_log_sub_le_sum_div_sub_one [Fintype ιL] {a b : ιL → ℝ} (ha : ∀ l, 0 < a l)
    (hb : ∀ l, 0 < b l) : ∑ l, Real.log (a l) - ∑ l, Real.log (b l) ≤ ∑ l, (a l / b l - 1) := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun l _ ↦
    Real.log_div (ha l).ne' (hb l).ne' ▸ Real.log_le_sub_one_of_pos (div_pos (ha l) (hb l))
/-- Sufficiency of the PAPC KKT system for global log-sum optimality over PAPC-feasible `q`. -/
theorem IsPAPCKKTSolution.sum_log_le_of_feasible [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ}
    {P_tot : ℝ} {p q : ιL → ℝ} {lam : Fin T → ℝ} (hKKT : IsPAPCKKTSolution W' P_tot p lam)
    (hp : IsPerAntennaPowerFeasible W' p P_tot) (hq : IsPerAntennaPowerFeasible W' q P_tot) :
    ∑ l, Real.log (q l) ≤ ∑ l, Real.log (p l) := by
  obtain ⟨hStat, hCompl, hNonneg⟩ := hKKT
  obtain ⟨hp_pos, _⟩ := (isPerAntennaPowerFeasible_iff W' p P_tot).mp hp
  obtain ⟨hq_pos, hq_ant⟩ := (isPerAntennaPowerFeasible_iff W' q P_tot).mp hq
  have hlin : ∑ l, (q l / p l - 1) ≤ 0 := by
    have hrew (l) : q l / p l - 1 = (q l - p l) * ∑ t, Complex.normSq (W' t l) * lam t := by
      rw [eq_inv_of_mul_eq_one_right (hStat l)]; field_simp [(hp_pos l).ne']
    simp_rw [hrew, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_nonpos fun t _ ↦ ?_
    have : ∑ l, (q l - p l) * (Complex.normSq (W' t l) * lam t) =
        lam t * (mimoAntennaPower W' q t - mimoAntennaPower W' p t) := by
      simp only [mimoAntennaPower_def, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [mul_nonpos_of_nonneg_of_nonpos (hNonneg t) (sub_nonpos.mpr (hq_ant t)), hCompl t]
  linarith [sum_log_sub_le_sum_div_sub_one hq_pos hp_pos]
/-- Strict sufficiency: any PAPC-feasible `q` matching the log-sum value of KKT point `p` is `p`. -/
theorem IsPAPCKKTSolution.eq_of_sum_log_eq [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ} {P_tot : ℝ}
    {p q : ιL → ℝ} {lam : Fin T → ℝ} (hKKT : IsPAPCKKTSolution W' P_tot p lam)
    (hp : IsPerAntennaPowerFeasible W' p P_tot) (hq : IsPerAntennaPowerFeasible W' q P_tot)
    (hEqObj : ∑ l, Real.log (q l) = ∑ l, Real.log (p l)) : q = p := by
  by_contra hne; obtain ⟨hmid_feas, hmid_lt⟩ := strict_concave_papc_sum_log hq hp hne
  linarith [hKKT.sum_log_le_of_feasible hp hmid_feas]
/-- Necessity of the PAPC KKT system at any global PAPC maximizer `p_star`. -/
theorem exists_isPAPCKKTSolution_of_isMax [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (hT : 0 < T) (hP : 0 < P_tot) {p_star : ιL → ℝ}
    (hFeas : IsPerAntennaPowerFeasible W' p_star P_tot) (hMax : ∀ p,
      IsPerAntennaPowerFeasible W' p P_tot → ∑ l, Real.log (p l) ≤ ∑ l, Real.log (p_star l)) :
    ∃ lam : Fin T → ℝ, IsPAPCKKTSolution W' P_tot p_star lam := by
  let x_star : EuclideanSpace ℝ ιL := WithLp.toLp 2 p_star
  obtain ⟨hp_pos, hp_ant⟩ := (isPerAntennaPowerFeasible_iff W' p_star P_tot).mp hFeas
  have hOpen : IsOpen {y : EuclideanSpace ℝ ιL | ∀ l, 0 < y l} :=
    (show {y : EuclideanSpace ℝ ιL | ∀ l, 0 < y l} = ⋂ l, {y | 0 < y l} by ext y; simp) ▸
      isOpen_iInter_of_finite fun l ↦ isOpen_lt continuous_const (euclidProj l).continuous
  have hMin : IsLocalMinOn (papcLogProgram W' P_tot).obj
      (papcLogProgram W' P_tot).feasibleSet x_star := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [hOpen.mem_nhds hp_pos] with y hy_pos hy_feas
    have hle := hMax (fun l ↦ y l) ((isPerAntennaPowerFeasible_iff W' _ P_tot).mpr
      ⟨hy_pos, fun t ↦ by have ht := hy_feas.2 t; rw [papcLogProgram_def] at ht; linarith⟩)
    change -(∑ l, Real.log (p_star l)) ≤ -(∑ l, Real.log (y l)); linarith
  have hCD : ∀ t, ContDiffAt ℝ 1 ((papcLogProgram W' P_tot).ineqCon t) x_star := fun t ↦ by
    rw [papcLogProgram_def]; dsimp only; simp only [mimoAntennaPower_def]
    exact contDiffAt_const.sub
      (ContDiffAt.sum fun l _ ↦ contDiffAt_const.mul (euclidProj l).contDiff.contDiffAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    (papcLogProgram W' P_tot).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      ⟨fun i ↦ Fin.elim0 i, fun t ↦ by rw [papcLogProgram_def]; exact sub_nonneg.mpr (hp_ant t)⟩
      hMin (hasFDerivAt_papcObj W' P_tot hp_pos).differentiableAt (fun i ↦ Fin.elim0 i) hCD
      (papcLogProgram_hasMFCQ_of_pos W' P_tot hT hP p_star)
  rw [show μ = Fin.elim0 from funext fun i ↦ Fin.elim0 i] at hkkt
  exact ⟨lam, (isPAPCKKTSolution_iff_isKKTPoint W' P_tot hFeas lam).mpr hkkt⟩
/-- Existence of a primal-feasible KKT solution `(p, lam)` and uniqueness of its primal part `p`. -/
theorem exists_papcKKTSolution [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (hT : 0 < T) (hP : 0 < P_tot) (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) :
    ∃ p lam, IsPerAntennaPowerFeasible W' p P_tot ∧ IsPAPCKKTSolution W' P_tot p lam ∧ ∀ q lam',
      IsPerAntennaPowerFeasible W' q P_tot → IsPAPCKKTSolution W' P_tot q lam' → q = p := by
  obtain ⟨p_star, ⟨hFeas, hMax⟩, _⟩ := existsUnique_papc_maximizer W' P_tot hT hP hCol
  obtain ⟨lam, hKKT⟩ := exists_isPAPCKKTSolution_of_isMax W' P_tot hT hP hFeas hMax
  exact ⟨p_star, lam, hFeas, hKKT, fun q _ hqF hqK ↦ hKKT.eq_of_sum_log_eq hFeas hqF
    (le_antisymm (hMax q hqF) (hqK.sum_log_le_of_feasible hqF hFeas))⟩
/-- Dual-multiplier sum identity: $\sum_{t=1}^T \lambda_t = T L / P_{\mathrm{tot}}$. -/
theorem IsPAPCKKTSolution.sum_lam_eq [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ} {P_tot : ℝ}
    {p : ιL → ℝ} {lam : Fin T → ℝ} (hKKT : IsPAPCKKTSolution W' P_tot p lam) (hT : 0 < T)
    (hP : P_tot ≠ 0) : ∑ t : Fin T, lam t = (T : ℝ) * (Fintype.card ιL : ℝ) / P_tot := by
  obtain ⟨hStat, hCompl, _⟩ := hKKT
  have hsumL : (Fintype.card ιL : ℝ) = ∑ l, p l * ∑ t, Complex.normSq (W' t l) * lam t := by
    simp_rw [hStat]; simp
  have hswap : (∑ l, p l * ∑ t, Complex.normSq (W' t l) * lam t) =
      (P_tot / (T : ℝ)) * ∑ t, lam t := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have : ∑ l, p l * (Complex.normSq (W' t l) * lam t) = lam t * mimoAntennaPower W' p t := by
      simp only [mimoAntennaPower_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hCompl t]
  have hTn : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [eq_div_iff hP, ← mul_comm P_tot, ← mul_div_cancel₀ P_tot hTn, mul_assoc, hswap.symm, ← hsumL]
/-- Existence of at least one strictly positive multiplier $\lambda_t > 0$ when $L \ge 1$. -/
theorem IsPAPCKKTSolution.exists_pos_lam [Fintype ιL] [Nonempty ιL] {W' : Matrix (Fin T) ιL ℂ}
    {P_tot : ℝ} {p : ιL → ℝ} {lam : Fin T → ℝ} (hKKT : IsPAPCKKTSolution W' P_tot p lam)
    (hT : 0 < T) (hP : 0 < P_tot) : ∃ t : Fin T, 0 < lam t := by
  by_contra h; push Not at h; linarith [Finset.sum_nonpos (s := Finset.univ) fun t _ ↦ h t,
    hKKT.sum_lam_eq hT hP.ne', div_pos (mul_pos (Nat.cast_pos.mpr hT)
      (Nat.cast_pos.mpr (Fintype.card_pos (α := ιL)))) hP]
/-- Strict base-2 log gap $\sum_l \log_2(p_l / q_l) > 0$ at any PAPC KKT point for $q \ne p$. -/
theorem IsPAPCKKTSolution.sum_logb_div_pos_of_ne [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ}
    {P_tot : ℝ} {p q : ιL → ℝ} {lam : Fin T → ℝ} (hKKT : IsPAPCKKTSolution W' P_tot p lam)
    (hp : IsPerAntennaPowerFeasible W' p P_tot) (hq : IsPerAntennaPowerFeasible W' q P_tot)
    (hne : q ≠ p) : 0 < ∑ l : ιL, Real.logb 2 (p l / q l) := by
  obtain ⟨hp_pos, _⟩ := (isPerAntennaPowerFeasible_iff W' p P_tot).mp hp
  obtain ⟨hq_pos, _⟩ := (isPerAntennaPowerFeasible_iff W' q P_tot).mp hq
  have hlt : ∑ l, Real.log (q l) < ∑ l, Real.log (p l) := lt_of_le_of_ne
    (hKKT.sum_log_le_of_feasible hp hq) fun hEq ↦ hne (hKKT.eq_of_sum_log_eq hp hq hEq)
  have hEqDiv : (∑ l : ιL, Real.logb 2 (p l / q l)) =
      ((∑ l, Real.log (p l)) - ∑ l, Real.log (q l)) / Real.log 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Real.logb, Real.log_div (hp_pos l).ne' (hq_pos l).ne']
  rw [hEqDiv]; exact div_pos (sub_pos.mpr hlt) (Real.log_pos one_lt_two)
/-- Theorem 9 asymptotic Spectral Efficiency optimality: at any PAPC KKT solution `(p_star, lam)`,
for every PAPC-feasible `q ≠ p_star`, under asymptotic diagonalization and Conjugate Detection,
$\mathrm{SE}(\bm W_q(\lambda)) < \mathrm{SE}(\bm W_{p^*}(\lambda))$ eventually as
$\lambda = \sigma^2 / P \to 0^+$. -/
theorem eventually_mimoSpectralEfficiency_lt_of_isPAPCKKTSolution {K : ℕ} {R L : Fin K → ℕ}
    (d : MimoChannelDecomposition K T R) (hL : ∀ k : Fin K, L k ≤ R k) (hLk : ∀ k : Fin K, 0 < L k)
    {W' : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ} {P_tot : ℝ} (hP : 0 < P_tot)
    {p_star q : (Σ k : Fin K, Fin (L k)) → ℝ} {lam_kkt : Fin T → ℝ}
    (hp_feas : IsPerAntennaPowerFeasible W' p_star P_tot)
    (hKKT : IsPAPCKKTSolution W' P_tot p_star lam_kkt)
    (hq_feas : IsPerAntennaPowerFeasible W' q P_tot) (hne : q ≠ p_star)
    {W_star W_q : ℝ → Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ}
    (hW_star : IsAsymptoticDiag (d.tildeV hL) W_star (mimoPowerMatrix p_star))
    (hW_q : IsAsymptoticDiag (d.tildeV hL) W_q (mimoPowerMatrix q)) :
    ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W_q lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ q ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)) <
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W_star lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ p_star ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)) := by
  have hp_pos := ((isPerAntennaPowerFeasible_iff W' p_star P_tot).mp hp_feas).1
  have hq_pos := ((isPerAntennaPowerFeasible_iff W' q P_tot).mp hq_feas).1
  have hDiff := tendsto_mimoSpectralEfficiency_diff d hL hLk hP hp_pos hq_pos
    ((isAsymptoticDiag_iff _ _ _).mp hW_star) ((isAsymptoticDiag_iff _ _ _).mp hW_q)
  exact (hDiff.eventually_const_lt
    (hKKT.sum_logb_div_pos_of_ne hp_feas hq_feas hne)).mono fun _ hPos ↦ sub_pos.mp hPos
/-- Theorem 9 existential formulation: there exists a unique PAPC-feasible primal KKT allocation
`p_star` (with dual multiplier `lam_kkt`) that strictly outperforms every other PAPC-feasible
allocation `q ≠ p_star` on the unsimplified sum Spectral Efficiency functional as $\lambda \to 0^+$
for any asymptotically diagonalizing family `W_alloc`. -/
theorem exists_papcKKTSolution_asymptotic_mimoSpectralEfficiency_opt {K : ℕ} {R L : Fin K → ℕ}
    (d : MimoChannelDecomposition K T R) (hL : ∀ k : Fin K, L k ≤ R k) (hLk : ∀ k : Fin K, 0 < L k)
    (W' : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) (P_tot : ℝ) (hT : 0 < T) (hP : 0 < P_tot)
    (hCol : ∀ i, 0 < mimoColNormSq W' i) :
    ∃ p_star lam_kkt, IsPerAntennaPowerFeasible W' p_star P_tot ∧
      IsPAPCKKTSolution W' P_tot p_star lam_kkt ∧
      (∀ q lam', IsPerAntennaPowerFeasible W' q P_tot →
        IsPAPCKKTSolution W' P_tot q lam' → q = p_star) ∧
      ∀ (W_alloc : ((Σ k : Fin K, Fin (L k)) → ℝ) → ℝ → Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ),
        (∀ p, IsPerAntennaPowerFeasible W' p P_tot →
          IsAsymptoticDiag (d.tildeV hL) (W_alloc p) (mimoPowerMatrix p)) →
        ∀ q, IsPerAntennaPowerFeasible W' q P_tot → q ≠ p_star →
          ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
            mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦
              mimoSymbolSINR (W_alloc q lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
                (mimoPowerMatrix (fun j ↦ q ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)) <
            mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦
              mimoSymbolSINR (W_alloc p_star lam) (d.user k).H
                ((d.user k).detectionConjugate (hL k)
                  (mimoPowerMatrix (fun j ↦ p_star ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)) := by
  obtain ⟨p_star, lam_kkt, hp_feas, hKKT, hUniq⟩ := exists_papcKKTSolution W' P_tot hT hP hCol
  exact ⟨p_star, lam_kkt, hp_feas, hKKT, hUniq, fun W_alloc hDiag q hq_feas hne ↦
    eventually_mimoSpectralEfficiency_lt_of_isPAPCKKTSolution d hL hLk hP hp_feas hKKT hq_feas hne
      (hDiag p_star hp_feas) (hDiag q hq_feas)⟩
/-! ### 3. Four-Case Active-Multiplier Analysis and Single-Active Closed Form -/
/-- Active-antenna row submatrix $\bm A_S \in \mathbb{R}^{|S| \times L}$ on `S : Finset (Fin T)`. -/
def mimoActiveGainSubmatrix (W' : Matrix (Fin T) ιL ℂ) (S : Finset (Fin T)) : Matrix S ιL ℝ :=
  .of fun t l ↦ Complex.normSq (W' t.1 l)
theorem mimoActiveGainSubmatrix_def (W' : Matrix (Fin T) ιL ℂ) (S : Finset (Fin T)) :
    mimoActiveGainSubmatrix W' S = Matrix.of fun t l ↦ Complex.normSq (W' t.1 l) := by rfl
@[simp, grind =] theorem mimoActiveGainSubmatrix_apply (W' : Matrix (Fin T) ιL ℂ)
    (S : Finset (Fin T)) (t : S) (l : ιL) :
    mimoActiveGainSubmatrix W' S t l = Complex.normSq (W' t.1 l) := by rfl
/-- Matrix-vector product $(\bm A_S \bm p)_t = (\bm A \bm p)_t$ on the active antenna subset `S`. -/
@[simp] theorem mimoActiveGainSubmatrix_mulVec [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ)
    (S : Finset (Fin T)) (p : ιL → ℝ) (t : S) :
    (mimoActiveGainSubmatrix W' S).mulVec p t = mimoAntennaPower W' p t.1 := by
  rw [Matrix.mulVec, dotProduct, mimoAntennaPower_def]; rfl
/-- Non-existence of active-set KKT solutions off $\mathrm{range}(\bm A_S)$. -/
theorem not_exists_papcKKTSolution_of_not_mem_range_active [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ)
    (P_tot : ℝ) (S : Finset (Fin T))
    (hOut : (fun _ : S ↦ P_tot / (T : ℝ)) ∉ Set.range (mimoActiveGainSubmatrix W' S).mulVec) :
    (¬ ∃ p, ∀ t ∈ S, mimoAntennaPower W' p t = P_tot / (T : ℝ)) ∧
      ¬ ∃ p lam, IsPAPCKKTSolution W' P_tot p lam ∧ ∀ t ∈ S, lam t ≠ 0 := by
  have hNoP : ¬ ∃ p, ∀ t ∈ S, mimoAntennaPower W' p t = P_tot / (T : ℝ) := fun ⟨p, hp⟩ ↦
    hOut ⟨p, funext fun t ↦ by rw [mimoActiveGainSubmatrix_mulVec, hp t.1 t.2]⟩
  exact ⟨hNoP, fun ⟨p, lam, ⟨_, hCompl, _⟩, hSupp⟩ ↦ hNoP ⟨p, fun t ht ↦ by
    linarith [(mul_eq_zero.mp (hCompl t)).resolve_left (hSupp t ht)]⟩⟩
private lemma papc_caratheodory_reduce [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ} {P_tot : ℝ}
    {p : ιL → ℝ} : ∀ n : ℕ, ∀ lam : Fin T → ℝ, IsPAPCKKTSolution W' P_tot p lam →
      (Finset.univ.filter fun t : Fin T ↦ lam t ≠ 0).card ≤ n →
      ∃ lam', IsPAPCKKTSolution W' P_tot p lam' ∧
        LinearIndependent ℝ (fun t : {t : Fin T // lam' t ≠ 0} ↦ fun l ↦ Complex.normSq (W' t.1 l))
  | 0, lam, hKKT, hCard => by
      have : IsEmpty {t : Fin T // lam t ≠ 0} := ⟨fun t ↦ by
        have hpos : 0 < (Finset.univ.filter fun t' : Fin T ↦ lam t' ≠ 0).card :=
          Finset.card_pos.mpr ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ t.1, t.2⟩⟩; omega⟩
      exact ⟨lam, hKKT, linearIndependent_empty_type⟩
  | n + 1, lam, hKKT, hCard => by
      classical
      let S := Finset.univ.filter fun t : Fin T ↦ lam t ≠ 0
      by_cases hIndep : LinearIndependent ℝ
          (fun t : {t : Fin T // lam t ≠ 0} ↦ fun l : ιL ↦ Complex.normSq (W' t.1 l))
      · exact ⟨lam, hKKT, hIndep⟩
      · rw [Fintype.linearIndependent_iff] at hIndep; push Not at hIndep
        obtain ⟨c0, hc0_sum, t₀, ht₀_ne⟩ := hIndep; let sgn : ℝ := if 0 < c0 t₀ then 1 else -1
        let c : Fin T → ℝ := fun t ↦ if h : lam t ≠ 0 then sgn * c0 ⟨t, h⟩ else 0
        have hc0 : ∀ t, lam t = 0 → c t = 0 := fun t ht ↦ by simp [c, ht]
        have hc_t0 : 0 < c t₀.1 := by
          rw [show c t₀.1 = sgn * c0 t₀ by simp [c, t₀.2]]; dsimp only [sgn]
          split_ifs <;> [linarith; rcases lt_or_gt_of_ne ht₀_ne with h | h <;> linarith]
        obtain ⟨tM, htM_mem, htM_le⟩ := (Finset.univ.filter fun t ↦ 0 < c t).exists_min_image
          (fun t ↦ lam t / c t) ⟨t₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_t0⟩⟩
        have htM_pos : 0 < c tM := (Finset.mem_filter.mp htM_mem).2
        have htM_ne : lam tM ≠ 0 := fun h0 ↦ by linarith [hc0 tM h0]
        let θ : ℝ := lam tM / c tM; let lam1 : Fin T → ℝ := fun t ↦ lam t - θ * c t
        have hθ : 0 < θ := div_pos (lt_of_le_of_ne (hKKT.2.2 tM) htM_ne.symm) htM_pos
        have h1_z : ∀ t, lam t = 0 → lam1 t = 0 := fun t ht ↦ by simp [lam1, hc0 t ht, ht]
        have hsum_c : ∀ l, ∑ t, Complex.normSq (W' t l) * c t = 0 := fun l ↦ by
          have hl := congr_fun hc0_sum l
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
          rw [(Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ by
              rw [hc0 t (not_not.mp fun h ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)),
                mul_zero]).symm, show ∑ t ∈ S, Complex.normSq (W' t l) * c t =
              sgn * ∑ t : {t : Fin T // lam t ≠ 0}, c0 t * Complex.normSq (W' t.1 l) by
                rw [Finset.mul_sum]; exact Finset.sum_bij
                  (fun t ht ↦ ⟨t, (Finset.mem_filter.mp ht).2⟩) (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
                  (fun t _ ↦ ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
                  fun t ht ↦ by simp [c, (Finset.mem_filter.mp ht).2]; ring, hl, mul_zero]
        have hKKT1 : IsPAPCKKTSolution W' P_tot p lam1 := ⟨fun l ↦ by
          have hd : ∑ t, Complex.normSq (W' t l) * lam1 t =
              (∑ t, Complex.normSq (W' t l) * lam t) - θ * ∑ t, Complex.normSq (W' t l) * c t := by
            simp only [lam1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hd, hsum_c l, mul_zero, sub_zero]; exact hKKT.1 l, fun t ↦ by
            by_cases h : lam t = 0 <;> [rw [h1_z t h, zero_mul];
              rw [(mul_eq_zero.mp (hKKT.2.1 t)).resolve_left h, mul_zero]], fun t ↦ by
            by_cases hcp : 0 < c t
            · dsimp only [lam1, θ]; linarith [(le_div_iff₀ hcp).mp
                (htM_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩))]
            · dsimp only [lam1]; nlinarith [hKKT.2.2 t, hθ]⟩
        have hSub : (Finset.univ.filter fun t : Fin T ↦ lam1 t ≠ 0) ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t,
            fun h0 ↦ (Finset.mem_filter.mp ht).2 (h1_z t h0)⟩, fun hEq ↦ by
            have hM : tM ∈ Finset.univ.filter fun t : Fin T ↦ lam1 t ≠ 0 := by
              rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htM_ne⟩
            exact (Finset.mem_filter.mp hM).2
              (by dsimp only [lam1, θ]; rw [div_mul_cancel₀ _ htM_pos.ne', sub_self])⟩
        exact papc_caratheodory_reduce n lam1 hKKT1
          (Nat.le_of_lt_succ ((Finset.card_lt_card hSub).trans_le hCard))
/-- Unconditional Carathéodory support reduction to linearly independent active rows ($m \le L$). -/
theorem exists_isPAPCKKTSolution_linearIndependent_support [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ)
    (P_tot : ℝ) (hT : 0 < T) (hP : 0 < P_tot) (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) :
    ∃ p lam, IsPerAntennaPowerFeasible W' p P_tot ∧ IsPAPCKKTSolution W' P_tot p lam ∧
      LinearIndependent ℝ (fun t : {t : Fin T // lam t ≠ 0} ↦ fun l ↦ Complex.normSq (W' t.1 l)) ∧
      (Finset.univ.filter fun t : Fin T ↦ lam t ≠ 0).card ≤ Fintype.card ιL := by
  classical
  obtain ⟨p, lam0, hFeas, hKKT0, _⟩ := exists_papcKKTSolution W' P_tot hT hP hCol
  obtain ⟨lam, hKKT, hIndep⟩ := papc_caratheodory_reduce T lam0 hKKT0
    ((Finset.card_filter_le _ _).trans (by simp))
  have hCard := hIndep.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_subtype] at hCard; exact ⟨p, lam, hFeas, hKKT, hIndep, hCard⟩
/-- Square invertible active-set uniqueness of $(\bm A_S \bm p)_t = P_{\mathrm{tot}} / T$. -/
theorem existsUnique_active_antenna_eq_of_isUnit_det [Fintype ιL] [DecidableEq ιL]
    (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (S : Finset (Fin T)) (e : S ≃ ιL)
    (hUnit : IsUnit ((mimoActiveGainSubmatrix W' S).submatrix e.symm id).det) :
    ∃! p : ιL → ℝ, ∀ t ∈ S, mimoAntennaPower W' p t = P_tot / (T : ℝ) := by
  let M : Matrix ιL ιL ℝ := (mimoActiveGainSubmatrix W' S).submatrix e.symm id
  have hMV : ∀ p l, M.mulVec p l = mimoAntennaPower W' p (e.symm l).1 := fun _ _ ↦ by
    rw [Matrix.mulVec, dotProduct, mimoAntennaPower_def]; rfl
  let rhs : ιL → ℝ := fun _ ↦ P_tot / (T : ℝ); refine ⟨M⁻¹.mulVec rhs, fun t ht ↦ ?_, fun q hq ↦ ?_⟩
  · simpa [hMV, rhs] using congr_fun (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hUnit,
      Matrix.one_mulVec] : M.mulVec (M⁻¹.mulVec rhs) = rhs) (e ⟨t, ht⟩)
  · rw [← Matrix.one_mulVec q, ← Matrix.nonsing_inv_mul M hUnit, ← Matrix.mulVec_mulVec,
      show M.mulVec q = rhs from funext fun l ↦ by rw [hMV]; exact hq (e.symm l).1 (e.symm l).2]
/-- Square invertible active-set uniqueness of `(p, lam)` for exact support `S`. -/
theorem papcKKTSolution_unique_of_isUnit_det [Fintype ιL] [DecidableEq ιL]
    (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (S : Finset (Fin T)) (e : S ≃ ιL)
    (hUnit : IsUnit ((mimoActiveGainSubmatrix W' S).submatrix e.symm id).det) {p₁ p₂ : ιL → ℝ}
    {lam₁ lam₂ : Fin T → ℝ} (hKKT₁ : IsPAPCKKTSolution W' P_tot p₁ lam₁)
    (hKKT₂ : IsPAPCKKTSolution W' P_tot p₂ lam₂) (hSupp₁ : ∀ t, t ∈ S ↔ lam₁ t ≠ 0)
    (hSupp₂ : ∀ t, t ∈ S ↔ lam₂ t ≠ 0) : p₁ = p₂ ∧ lam₁ = lam₂ := by
  obtain ⟨_, _, hpU⟩ := existsUnique_active_antenna_eq_of_isUnit_det W' P_tot S e hUnit
  have hact (p) (lam) (hK : IsPAPCKKTSolution W' P_tot p lam) (hS : ∀ t, t ∈ S ↔ lam t ≠ 0) :
      ∀ t ∈ S, mimoAntennaPower W' p t = P_tot / (T : ℝ) := fun t ht ↦ by
    linarith [(mul_eq_zero.mp (hK.2.1 t)).resolve_left ((hS t).mp ht)]
  have hp_eq := (hpU p₁ (hact p₁ lam₁ hKKT₁ hSupp₁)).trans (hpU p₂ (hact p₂ lam₂ hKKT₂ hSupp₂)).symm
  subst hp_eq; refine ⟨rfl, ?_⟩; let M : Matrix ιL ιL ℝ :=
    (mimoActiveGainSubmatrix W' S).submatrix e.symm id
  have hUnitT : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have hMT (lam) (hK : IsPAPCKKTSolution W' P_tot p₁ lam) (hOff : ∀ t ∉ S, lam t = 0) :
      Mᵀ.mulVec (fun l ↦ lam (e.symm l).1) = fun l ↦ (p₁ l)⁻¹ := funext fun l ↦ by
    rw [← eq_inv_of_mul_eq_one_right (hK.1 l), Matrix.mulVec, dotProduct,
      (Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ by rw [hOff t ht, mul_zero]).symm]
    exact Finset.sum_bij (fun k _ ↦ (e.symm k).1) (fun k _ ↦ (e.symm k).2)
      (fun _ _ _ _ h ↦ e.symm.injective (Subtype.ext h))
      (fun t ht ↦ ⟨e ⟨t, ht⟩, Finset.mem_univ _, by simp⟩) fun _ _ ↦ rfl
  have hOff1 : ∀ t ∉ S, lam₁ t = 0 := fun t ht ↦ not_not.mp fun hne ↦ ht ((hSupp₁ t).mpr hne)
  have hOff2 : ∀ t ∉ S, lam₂ t = 0 := fun t ht ↦ not_not.mp fun hne ↦ ht ((hSupp₂ t).mpr hne)
  let u₁ : ιL → ℝ := fun l ↦ lam₁ (e.symm l).1; let u₂ : ιL → ℝ := fun l ↦ lam₂ (e.symm l).1
  have hu_eq : u₁ = u₂ := by
    rw [← Matrix.one_mulVec u₁, ← Matrix.nonsing_inv_mul Mᵀ hUnitT, ← Matrix.mulVec_mulVec,
      hMT lam₁ hKKT₁ hOff1, ← hMT lam₂ hKKT₂ hOff2, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul Mᵀ hUnitT, Matrix.one_mulVec]
  funext t; by_cases ht : t ∈ S <;> [simpa [u₁, u₂] using congr_fun hu_eq (e ⟨t, ht⟩);
    rw [hOff1 t ht, hOff2 t ht]]
/-- Active-set equations and orthogonality $(p_l^{-1}) \perp \ker(\bm A_S)$ on support `S`. -/
theorem IsPAPCKKTSolution.active_mulVec_and_ker_orthog [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ}
    {P_tot : ℝ} {p : ιL → ℝ} {lam : Fin T → ℝ} (hKKT : IsPAPCKKTSolution W' P_tot p lam)
    (S : Finset (Fin T)) (hSupp : ∀ t : Fin T, t ∈ S ↔ lam t ≠ 0) :
    (mimoActiveGainSubmatrix W' S).mulVec p = (fun _ : S ↦ P_tot / (T : ℝ)) ∧
      ∀ u, (mimoActiveGainSubmatrix W' S).mulVec u = 0 → dotProduct u (fun l ↦ (p l)⁻¹) = 0 := by
  refine ⟨funext fun t ↦ by
      rw [mimoActiveGainSubmatrix_mulVec]
      linarith [(mul_eq_zero.mp (hKKT.2.1 t.1)).resolve_left ((hSupp t.1).mp t.2)], fun u hu ↦ ?_⟩
  rw [dotProduct]; simp_rw [fun l ↦ (eq_inv_of_mul_eq_one_right (hKKT.1 l)).symm, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t _ ↦ ?_; by_cases ht : t ∈ S
  · have hrow : ∑ l, u l * (Complex.normSq (W' t l) * lam t) =
        lam t * (mimoActiveGainSubmatrix W' S).mulVec u ⟨t, ht⟩ := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [mimoActiveGainSubmatrix_apply]; ring
    rw [hrow, congr_fun hu ⟨t, ht⟩, Pi.zero_apply, mul_zero]
  · simp [not_not.mp fun hne ↦ ht ((hSupp t).mpr hne)]
/-- Closed-form allocation $p_l = P_{\mathrm{tot}}/(T L |W'_{i,l}|^2)$ for one active antenna. -/
theorem IsPAPCKKTSolution.eq_single_active_closed_form [Fintype ιL] [Nonempty ιL]
    {W' : Matrix (Fin T) ιL ℂ} {P_tot : ℝ} {p : ιL → ℝ} {lam : Fin T → ℝ}
    (hKKT : IsPAPCKKTSolution W' P_tot p lam) (hT : 0 < T) (hP : P_tot ≠ 0) (i : Fin T)
    (hOnly : ∀ t : Fin T, t ≠ i → lam t = 0) :
    (∀ l, W' i l ≠ 0) ∧ lam i = (T : ℝ) * (Fintype.card ιL : ℝ) / P_tot ∧
      (∀ l, p l = 1 / (lam i * Complex.normSq (W' i l))) ∧
      (∀ l, p l = P_tot / ((T : ℝ) * (Fintype.card ιL : ℝ) * Complex.normSq (W' i l))) := by
  have hlami : lam i = (T : ℝ) * (Fintype.card ιL : ℝ) / P_tot :=
    (Finset.sum_eq_single i (fun t _ hne ↦ hOnly t hne) fun h ↦ absurd (Finset.mem_univ i) h) ▸
      hKKT.sum_lam_eq hT hP
  have hStat_i (l) : p l * (Complex.normSq (W' i l) * lam i) = 1 := by
    have hSum : ∑ t, Complex.normSq (W' t l) * lam t = Complex.normSq (W' i l) * lam i :=
      Finset.sum_eq_single i (fun t _ hne ↦ by rw [hOnly t hne, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h)
    simpa only [hSum] using hKKT.1 l
  have hWne (l) : W' i l ≠ 0 := fun h0 ↦ by
    have h := hStat_i l; rw [h0, map_zero, zero_mul, mul_zero] at h; norm_num at h
  have hNSne (l) : Complex.normSq (W' i l) ≠ 0 := (Complex.normSq_pos.mpr (hWne l)).ne'
  have hL : (Fintype.card ιL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hTn : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hp1 (l) : p l = 1 / (lam i * Complex.normSq (W' i l)) :=
    (eq_div_iff (mul_ne_zero (hlami ▸ div_ne_zero (mul_ne_zero hTn hL) hP) (hNSne l))).mpr
      (by linarith [hStat_i l])
  exact ⟨hWne, hlami, hp1, fun l ↦ by rw [hp1 l, hlami]; field_simp [hTn, hL, hP, hNSne l]⟩
/-! ### 4. Heuristic Intersection Method of Power Allocation -/
/-- Single-hyperplane optimal allocation $p_2(i)_l = P_{\mathrm{tot}} / (T L |W'_{i,l}|^2)$. -/
noncomputable def papcHyperplaneOpt [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (i : Fin T) (l : ιL) : ℝ := P_tot / ((T : ℝ) * (Fintype.card ιL : ℝ) * Complex.normSq (W' i l))
theorem papcHyperplaneOpt_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (i : Fin T)
    (l : ιL) : papcHyperplaneOpt W' P_tot i l =
      P_tot / ((T : ℝ) * (Fintype.card ιL : ℝ) * Complex.normSq (W' i l)) := by rfl
private lemma mimoAntennaPower_papcHyperplaneOpt [Fintype ιL] [Nonempty ιL]
    (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (hT : 0 < T) (i : Fin T) (hWi : ∀ l, W' i l ≠ 0) :
    mimoAntennaPower W' (papcHyperplaneOpt W' P_tot i) i = P_tot / (T : ℝ) := by
  have hTn : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hLn : (Fintype.card ιL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heach (l) : Complex.normSq (W' i l) * papcHyperplaneOpt W' P_tot i l =
      P_tot / ((T : ℝ) * (Fintype.card ιL : ℝ)) := by
    rw [papcHyperplaneOpt_def]; field_simp [hTn, hLn, (Complex.normSq_pos.mpr (hWi l)).ne']
  rw [mimoAntennaPower_def]; simp_rw [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hTn, hLn]
/-- Exact global optimality of `papcHyperplaneOpt` whenever it is PAPC-feasible. -/
theorem papcHyperplaneOpt_isMax_of_feasible [Fintype ιL] [Nonempty ιL] (W' : Matrix (Fin T) ιL ℂ)
    (P_tot : ℝ) (hT : 0 < T) (hP : 0 < P_tot) (i : Fin T)
    (hFeas : IsPerAntennaPowerFeasible W' (papcHyperplaneOpt W' P_tot i) P_tot) :
    (∀ q, IsPerAntennaPowerFeasible W' q P_tot →
      ∑ l, Real.log (q l) ≤ ∑ l, Real.log (papcHyperplaneOpt W' P_tot i l)) ∧
      mimoAntennaPower W' (papcHyperplaneOpt W' P_tot i) i = P_tot / (T : ℝ) := by
  classical
  obtain ⟨hp_pos, _⟩ := (isPerAntennaPowerFeasible_iff W' _ P_tot).mp hFeas
  have hWi (l) : W' i l ≠ 0 := fun h0 ↦ by
    have h := hp_pos l; rw [papcHyperplaneOpt_def, h0, map_zero, mul_zero, div_zero] at h; linarith
  have hAnt_i := mimoAntennaPower_papcHyperplaneOpt W' P_tot hT i hWi
  have hTn : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hLn : (Fintype.card ιL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let lam : Fin T → ℝ := fun t ↦ if t = i then (T : ℝ) * (Fintype.card ιL : ℝ) / P_tot else 0
  have hKKT : IsPAPCKKTSolution W' P_tot (papcHyperplaneOpt W' P_tot i) lam := ⟨fun l ↦ by
    have hs : ∑ t : Fin T, Complex.normSq (W' t l) * lam t =
        Complex.normSq (W' i l) * lam i :=
      Finset.sum_eq_single i (fun t _ hne ↦ by simp [lam, hne])
        fun h ↦ absurd (Finset.mem_univ i) h
    rw [hs, papcHyperplaneOpt_def]; simp only [lam, ↓reduceIte]
    field_simp [hTn, hLn, hP.ne', (Complex.normSq_pos.mpr (hWi l)).ne'],
    fun t ↦ by dsimp only [lam]; split_ifs with h <;> [simp [h, hAnt_i]; simp], fun t ↦ by
      dsimp only [lam]; split_ifs <;> [exact div_nonneg (by positivity) hP.le; exact le_rfl]⟩
  exact ⟨fun q hq ↦ hKKT.sum_log_le_of_feasible hFeas hq, hAnt_i⟩
/-- Equal-column-power starting vector $P_{\mathrm{tot}} / (T L \|\bm w'_l\|^2)$ (Algorithms
1–2). -/
noncomputable def papcRawStart [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (l : ιL) : ℝ :=
  P_tot / ((T : ℝ) * (Fintype.card ιL : ℝ) * mimoColNormSq W' l)
theorem papcRawStart_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (l : ιL) :
    papcRawStart W' P_tot l =
      P_tot / ((T : ℝ) * (Fintype.card ιL : ℝ) * mimoColNormSq W' l) := by rfl
/-- Boundary-normalized equal-column-power starting point scaled onto its argmax hyperplane. -/
noncomputable def papcEqualStart [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (hT : 0 < T)
    (l : ιL) : ℝ := ((P_tot / (T : ℝ)) / Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      fun t ↦ mimoAntennaPower W' (papcRawStart W' P_tot) t) * papcRawStart W' P_tot l
theorem papcEqualStart_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (hT : 0 < T)
    (l : ιL) : papcEqualStart W' P_tot hT l = ((P_tot / (T : ℝ)) /
      Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        fun t ↦ mimoAntennaPower W' (papcRawStart W' P_tot) t) * papcRawStart W' P_tot l := by rfl
/-- `papcEqualStart` is PAPC-feasible and saturates its argmax antenna hyperplane $i$. -/
theorem papcEqualStart_isPerAntennaPowerFeasible [Fintype ιL] [Nonempty ιL]
    (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (hT : 0 < T) (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) :
    IsPerAntennaPowerFeasible W' (papcEqualStart W' P_tot hT) P_tot ∧
      ∃ i : Fin T, mimoAntennaPower W' (papcEqualStart W' P_tot hT) i = P_tot / (T : ℝ) := by
  let hU : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  let f : Fin T → ℝ := fun t ↦ mimoAntennaPower W' (papcRawStart W' P_tot) t
  let m : ℝ := Finset.univ.sup' hU f; have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hLp : (0 : ℝ) < Fintype.card ιL := Nat.cast_pos.mpr Fintype.card_pos
  have hRaw (l) : 0 < papcRawStart W' P_tot l :=
    div_pos hP (mul_pos (mul_pos hTp hLp) (hCol l))
  have hSum : 0 < ∑ t, f t := by
    rw [show ∑ t, f t = mimoTotalPower W' (papcRawStart W' P_tot) from
      sum_mimoAntennaPower_eq_mimoTotalPower W' _, mimoTotalPower_def]
    exact Finset.sum_pos (fun l _ ↦ mul_pos (hCol l) (hRaw l)) Finset.univ_nonempty
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' hU f; have hm : 0 < m := by
    by_contra hle; push Not at hle; linarith [Finset.sum_nonpos (s := Finset.univ) fun t _ ↦
      (Finset.le_sup' (f := f) (Finset.mem_univ t)).trans hle]
  have hSc : 0 < (P_tot / (T : ℝ)) / m := div_pos (div_pos hP hTp) hm
  have hAnt (t) : mimoAntennaPower W' (papcEqualStart W' P_tot hT) t =
      ((P_tot / (T : ℝ)) / m) * f t := by
    simp only [papcEqualStart_def, mimoAntennaPower_def, Finset.mul_sum, f, m]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨(isPerAntennaPowerFeasible_iff W' _ P_tot).mpr ⟨fun l ↦ mul_pos hSc (hRaw l), fun t ↦ by
    rw [hAnt t]; have := mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) (Finset.mem_univ t))
      hSc.le; rwa [div_mul_cancel₀ _ hm.ne'] at this⟩,
    i, by rw [hAnt i, ← hi_eq, div_mul_cancel₀ _ hm.ne']⟩
/-- Ray intersection step size $\alpha^* \in [0, 1]$ onto the first violated antenna hyperplane. -/
noncomputable def papcRayStep [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (p₁ p₂ : ιL → ℝ) : ℝ := by
  classical
  let V := Finset.univ.filter fun t : Fin T ↦ P_tot / (T : ℝ) < mimoAntennaPower W' p₂ t
  exact if hV : V.Nonempty then V.inf' hV fun t ↦ (P_tot / (T : ℝ) - mimoAntennaPower W' p₁ t) /
    (mimoAntennaPower W' p₂ t - mimoAntennaPower W' p₁ t) else 1
theorem papcRayStep_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (p₁ p₂ : ιL → ℝ) :
    papcRayStep W' P_tot p₁ p₂ = by
      classical
      let V := Finset.univ.filter fun t : Fin T ↦ P_tot / (T : ℝ) < mimoAntennaPower W' p₂ t
      exact if hV : V.Nonempty then V.inf' hV fun t ↦ (P_tot / (T : ℝ) - mimoAntennaPower W' p₁ t) /
        (mimoAntennaPower W' p₂ t - mimoAntennaPower W' p₁ t) else 1 := by rfl
/-- Heuristic Intersection Method output $\bm p_1 + \alpha^* (\bm p_2 - \bm p_1)$ on `i`. -/
noncomputable def papcIntersectionAlg1 [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (p₁ : ιL → ℝ) (i : Fin T) (l : ιL) : ℝ := p₁ l +
  papcRayStep W' P_tot p₁ (papcHyperplaneOpt W' P_tot i) * (papcHyperplaneOpt W' P_tot i l - p₁ l)
theorem papcIntersectionAlg1_def [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ)
    (p₁ : ιL → ℝ) (i : Fin T) (l : ιL) : papcIntersectionAlg1 W' P_tot p₁ i l = p₁ l +
      papcRayStep W' P_tot p₁ (papcHyperplaneOpt W' P_tot i) *
        (papcHyperplaneOpt W' P_tot i l - p₁ l) := by rfl
/-- When `papcHyperplaneOpt W' P_tot i` is PAPC-feasible, `papcIntersectionAlg1` returns it. -/
theorem papcIntersectionAlg1_eq_hyperplaneOpt_of_feasible [Fintype ιL] (W' : Matrix (Fin T) ιL ℂ)
    (P_tot : ℝ) (p₁ : ιL → ℝ) (i : Fin T)
    (hFeas : IsPerAntennaPowerFeasible W' (papcHyperplaneOpt W' P_tot i) P_tot) :
    papcIntersectionAlg1 W' P_tot p₁ i = papcHyperplaneOpt W' P_tot i := by
  classical
  have hEmpty : ¬ (Finset.univ.filter fun t : Fin T ↦
      P_tot / (T : ℝ) < mimoAntennaPower W' (papcHyperplaneOpt W' P_tot i) t).Nonempty :=
    fun ⟨t, ht⟩ ↦ not_lt_of_ge (((isPerAntennaPowerFeasible_iff W' _ P_tot).mp hFeas).2 t)
      (Finset.mem_filter.mp ht).2
  funext l; rw [papcIntersectionAlg1_def, show papcRayStep W' P_tot p₁
    (papcHyperplaneOpt W' P_tot i) = 1 by simp [papcRayStep_def, hEmpty]]; ring
private lemma papc_alg1_core [Fintype ιL] [Nonempty ιL] {W' : Matrix (Fin T) ιL ℂ} {P_tot : ℝ}
    (hT : 0 < T) (hP : 0 < P_tot) (i : Fin T) (hWi : ∀ l : ιL, W' i l ≠ 0) {p₁ : ιL → ℝ}
    (hp₁ : IsPerAntennaPowerFeasible W' p₁ P_tot)
    (hOn : mimoAntennaPower W' p₁ i = P_tot / (T : ℝ)) :
    let p₂ := papcHyperplaneOpt W' P_tot i; let α := papcRayStep W' P_tot p₁ p₂
    (∀ l, 0 < p₁ l) ∧ (∀ l, 0 < p₂ l) ∧ 0 ≤ α ∧ α ≤ 1 ∧
      IsPerAntennaPowerFeasible W' (papcIntersectionAlg1 W' P_tot p₁ i) P_tot ∧
      mimoAntennaPower W' (papcIntersectionAlg1 W' P_tot p₁ i) i = P_tot / (T : ℝ) ∧
      ∑ l : ιL, (p₁ l / p₂ l - 1) = 0 ∧ (1 - α) * ∑ l, Real.log (p₁ l) +
        α * ∑ l, Real.log (p₂ l) ≤ ∑ l, Real.log (papcIntersectionAlg1 W' P_tot p₁ i l) := by
  classical
  dsimp only; obtain ⟨hp₁_pos, hp₁_ant⟩ := (isPerAntennaPowerFeasible_iff W' p₁ P_tot).mp hp₁
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hLp : (0 : ℝ) < Fintype.card ιL := Nat.cast_pos.mpr Fintype.card_pos
  let p₂ := papcHyperplaneOpt W' P_tot i; let α := papcRayStep W' P_tot p₁ p₂
  have hp₂_pos (l) : 0 < p₂ l :=
    div_pos hP (mul_pos (mul_pos hTp hLp) (Complex.normSq_pos.mpr (hWi l)))
  let V := Finset.univ.filter fun t : Fin T ↦ P_tot / (T : ℝ) < mimoAntennaPower W' p₂ t
  have hLine (t) : mimoAntennaPower W' (papcIntersectionAlg1 W' P_tot p₁ i) t =
      (1 - α) * mimoAntennaPower W' p₁ t + α * mimoAntennaPower W' p₂ t := by
    simp only [papcIntersectionAlg1_def, mimoAntennaPower_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, p₂, α]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨hα_nn, hα_le1, hAnt_le⟩ : 0 ≤ α ∧ α ≤ 1 ∧
      ∀ t, mimoAntennaPower W' (papcIntersectionAlg1 W' P_tot p₁ i) t ≤ P_tot / (T : ℝ) := by
    by_cases hV : V.Nonempty
    · have hα_eq : α = V.inf' hV fun t ↦ (P_tot / (T : ℝ) - mimoAntennaPower W' p₁ t) /
          (mimoAntennaPower W' p₂ t - mimoAntennaPower W' p₁ t) := by
        simp [α, papcRayStep_def, V, hV]
      have hα_nn : 0 ≤ α := by
        rw [hα_eq, Finset.le_inf'_iff]; exact fun t ht ↦ div_nonneg (sub_nonneg.mpr (hp₁_ant t))
          (by linarith [(Finset.mem_filter.mp ht).2, hp₁_ant t])
      obtain ⟨t₀, ht₀⟩ := hV; have hgt₀ := (Finset.mem_filter.mp ht₀).2
      have hα_le1 : α ≤ 1 := (hα_eq ▸ Finset.inf'_le _ ht₀).trans
        ((div_lt_one (by linarith [hp₁_ant t₀])).mpr (by linarith)).le
      refine ⟨hα_nn, hα_le1, fun t ↦ ?_⟩; rw [hLine t]; by_cases ht : t ∈ V
      · have hle : α ≤ (P_tot / (T : ℝ) - mimoAntennaPower W' p₁ t) /
            (mimoAntennaPower W' p₂ t - mimoAntennaPower W' p₁ t) := hα_eq ▸ Finset.inf'_le _ ht
        linarith [(le_div_iff₀ (by linarith [(Finset.mem_filter.mp ht).2, hp₁_ant t])).mp hle]
      · nlinarith [hp₁_ant t, hα_nn, hα_le1, show mimoAntennaPower W' p₂ t ≤ P_tot / (T : ℝ) from
          not_lt.mp fun hlt ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)]
    · have hα_eq : α = 1 := by simp [α, papcRayStep_def, V, hV]
      refine ⟨by rw [hα_eq]; norm_num, by rw [hα_eq], fun t ↦ ?_⟩; rw [hLine t, hα_eq]
      linarith [show mimoAntennaPower W' p₂ t ≤ P_tot / (T : ℝ) from
        not_lt.mp fun hlt ↦ hV ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩⟩]
  have hOut_pos (l) : 0 < papcIntersectionAlg1 W' P_tot p₁ i l := by
    change 0 < p₁ l + α * (p₂ l - p₁ l); rcases eq_or_lt_of_le hα_nn with h0 | hpos
    · rw [← h0]; linarith [hp₁_pos l]
    · nlinarith [hp₁_pos l, hp₂_pos l, hα_le1]
  refine ⟨hp₁_pos, hp₂_pos, hα_nn, hα_le1,
    (isPerAntennaPowerFeasible_iff W' _ P_tot).mpr ⟨hOut_pos, hAnt_le⟩,
    by rw [hLine i, hOn, mimoAntennaPower_papcHyperplaneOpt W' P_tot hT i hWi]; ring, ?_, ?_⟩
  · have hterm (l) : p₁ l / papcHyperplaneOpt W' P_tot i l =
        ((T : ℝ) * (Fintype.card ιL : ℝ) / P_tot) * (Complex.normSq (W' i l) * p₁ l) := by
      rw [papcHyperplaneOpt_def]; field_simp [hP.ne', hTp.ne', hLp.ne',
        (Complex.normSq_pos.mpr (hWi l)).ne']
    rw [Finset.sum_sub_distrib]; simp_rw [hterm, ← Finset.mul_sum, ← mimoAntennaPower_def, hOn]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hP.ne', hTp.ne']; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (hp₁_pos l) (hp₂_pos l)
      (sub_nonneg.mpr hα_le1) hα_nn (sub_add_cancel 1 _)
    simp only [smul_eq_mul] at hconc
    rwa [show (1 - α) * p₁ l + α * p₂ l = papcIntersectionAlg1 W' P_tot p₁ i l by
      rw [papcIntersectionAlg1_def]; dsimp only [p₂, α]; ring] at hconc
/-- Feasibility, hyperplane preservation, and log-sum improvement of `papcIntersectionAlg1`. -/
theorem papcIntersectionAlg1_feasible_and_improves [Fintype ιL] [Nonempty ιL]
    (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (hT : 0 < T) (hP : 0 < P_tot) (i : Fin T)
    (hWi : ∀ l : ιL, W' i l ≠ 0) {p₁ : ιL → ℝ} (hp₁ : IsPerAntennaPowerFeasible W' p₁ P_tot)
    (hOn : mimoAntennaPower W' p₁ i = P_tot / (T : ℝ)) :
    IsPerAntennaPowerFeasible W' (papcIntersectionAlg1 W' P_tot p₁ i) P_tot ∧
      mimoAntennaPower W' (papcIntersectionAlg1 W' P_tot p₁ i) i = P_tot / (T : ℝ) ∧
      ∑ l, Real.log (p₁ l) ≤ ∑ l, Real.log (papcIntersectionAlg1 W' P_tot p₁ i l) := by
  obtain ⟨hp₁_pos, hp₂_pos, _, _, hOut_feas, hOut_on, _, _⟩ := papc_alg1_core hT hP i hWi hp₁ hOn
  exact ⟨hOut_feas, hOut_on, by nlinarith [sum_log_sub_le_sum_div_sub_one hp₁_pos hp₂_pos]⟩
/-- Strict log-sum improvement of `papcIntersectionAlg1` under strict off-`i` feasibility. -/
theorem papcIntersectionAlg1_strict_improves [Fintype ιL] [Nonempty ιL] (W' : Matrix (Fin T) ιL ℂ)
    (P_tot : ℝ) (hT : 0 < T) (hP : 0 < P_tot) (i : Fin T) (hWi : ∀ l : ιL, W' i l ≠ 0)
    {p₁ : ιL → ℝ} (hp₁ : IsPerAntennaPowerFeasible W' p₁ P_tot)
    (hOn : mimoAntennaPower W' p₁ i = P_tot / (T : ℝ))
    (hStrictOther : ∀ t : Fin T, t ≠ i → mimoAntennaPower W' p₁ t < P_tot / (T : ℝ))
    (hNe : papcHyperplaneOpt W' P_tot i ≠ p₁) :
    ∑ l, Real.log (p₁ l) < ∑ l, Real.log (papcIntersectionAlg1 W' P_tot p₁ i l) := by
  classical
  obtain ⟨hp₁_pos, hp₂_pos, _, _, _, _, hZero, hSeg⟩ := papc_alg1_core hT hP i hWi hp₁ hOn
  have hAnt_p₂ := mimoAntennaPower_papcHyperplaneOpt W' P_tot hT i hWi
  have hα_pos : 0 < papcRayStep W' P_tot p₁ (papcHyperplaneOpt W' P_tot i) := by
    let V := Finset.univ.filter fun t ↦
      P_tot / (T : ℝ) < mimoAntennaPower W' (papcHyperplaneOpt W' P_tot i) t
    by_cases hV : V.Nonempty
    · rw [show papcRayStep W' P_tot p₁ (papcHyperplaneOpt W' P_tot i) = V.inf' hV fun t ↦
        (P_tot / (T : ℝ) - mimoAntennaPower W' p₁ t) /
          (mimoAntennaPower W' (papcHyperplaneOpt W' P_tot i) t - mimoAntennaPower W' p₁ t) by
        simp [papcRayStep_def, V, hV], Finset.lt_inf'_iff]
      intro t ht; have hgt := (Finset.mem_filter.mp ht).2
      have hne_i : t ≠ i := fun hEq ↦ lt_irrefl _ (hEq ▸ hAnt_p₂ ▸ hgt)
      exact div_pos (sub_pos.mpr (hStrictOther t hne_i)) (by linarith [hStrictOther t hne_i])
    · simp [papcRayStep_def, V, hV]
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hNe.symm
  have hne1 : p₁ l₀ / papcHyperplaneOpt W' P_tot i l₀ ≠ 1 := fun h1 ↦
    hl₀ ((div_eq_one_iff_eq (hp₂_pos l₀).ne').mp h1)
  have hdiff : ∑ l, Real.log (p₁ l) - ∑ l, Real.log (papcHyperplaneOpt W' P_tot i l) <
      ∑ l, (p₁ l / papcHyperplaneOpt W' P_tot i l - 1) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_lt_sum (fun l _ ↦
      Real.log_div (hp₁_pos l).ne' (hp₂_pos l).ne' ▸
        Real.log_le_sub_one_of_pos (div_pos (hp₁_pos l) (hp₂_pos l)))
      ⟨l₀, Finset.mem_univ l₀, Real.log_div (hp₁_pos l₀).ne' (hp₂_pos l₀).ne' ▸
        Real.log_lt_sub_one_of_pos (div_pos (hp₁_pos l₀) (hp₂_pos l₀)) hne1⟩
  nlinarith
end Papers.arxiv_2201_08068
