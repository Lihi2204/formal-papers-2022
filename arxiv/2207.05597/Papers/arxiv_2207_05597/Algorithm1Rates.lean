module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05597.LocalConvergenceRates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lifted Case Equivalence (Lemma 3.6) and Algorithm 1 Convergence Rate (Corollary 3.7)

Equivalence of the ill and well cases between `(TRS)` and its lifted $2n$-dimensional reformulation
`(D')` (Lemma 3.6), continuity of the closed-form solution recovery map when `y* ≠ 0`, and
almost-sure global convergence together with local linear/sublinear convergence rates for
Algorithm 1 under uniform random initialization on $B_{2n}$ (Corollary 3.7).

## Main declarations

- **Lifted case equivalence (Lemma 3.6)**: `isIllCase_lifted_iff`, `isWellCase_lifted_iff`.
- **Recovery continuity & deterministic Algorithm 1 rate**:
  `tendsto_recoverTrsSol_of_tendsto_of_snd_ne_zero`,
  `algorithm1_convergence_and_rate_of_tendsto_liftedGlobalMin`.
- **Almost-sure convergence and local rate of Algorithm 1 (Corollary 3.7)**:
  `algorithm1_ae_convergence_and_rate`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`):
  - Lemma 3.6 (lines 620–646): `isIllCase_lifted_iff`, `isWellCase_lifted_iff`.
  - Corollary 3.7 (lines 649–652): `algorithm1_ae_convergence_and_rate`.

## Formalization Notes

- `algorithm1_convergence_and_rate_of_tendsto_liftedGlobalMin` and
  `algorithm1_ae_convergence_and_rate` (Corollary 3.7) inherit from Lemma 2.2
  (`jiang_li_local_convergence_rate`) the corrected well-case exponent `k - K` (refuting the
  printed `k` at `TRS_Solving_0711.tex:229`) and the uniform problem-and-stepsize quantification
  of the rate constant `M > 0`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

section LiftedCaseEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma liftMat_mul (B C : Matrix ι ι ℝ) :
    liftMat B * liftMat C = liftMat (B * C) := by
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [liftMat_def, Matrix.mul_apply, Fintype.sum_sum_type]

omit [Fintype ι] in
private lemma liftMat_sub_smul_one (H : Matrix ι ι ℝ) (lam : ℝ) :
    liftMat H - lam • 1 = liftMat (H - lam • 1) := by
  ext s t
  rcases s with i | i <;> rcases t with j | j <;> simp [liftMat_def, Matrix.one_apply]

omit [Fintype ι] in
private lemma liftMat_add_smul_one (H : Matrix ι ι ℝ) (lam : ℝ) :
    liftMat H + lam • 1 = liftMat (H + lam • 1) := by
  ext s t
  rcases s with i | i <;> rcases t with j | j <;> simp [liftMat_def, Matrix.one_apply]

omit [DecidableEq ι] in
private lemma liftMat_mulVec_elim (H : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (liftMat H).mulVec (Sum.elim u v) = Sum.elim (H.mulVec u) (H.mulVec v) := by
  ext s
  rcases s with i | i <;>
    simp [liftMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq ι] in
private lemma pinv_liftMat (M : Matrix ι ι ℝ) :
    (liftMat M).pinv = liftMat M.pinv := by
  classical
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
  · rw [liftMat_mul, liftMat_mul, M.mul_pinv_mul_self]
  · rw [liftMat_mul, liftMat_mul, M.pinv_mul_self_mul_pinv]
  · rw [liftMat_mul]
    exact liftMat_isHermitian M.isHermitian_mul_pinv
  · rw [liftMat_mul]
    exact liftMat_isHermitian M.isHermitian_pinv_mul

private lemma inShiftedRange_lifted_iff [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) :
    inShiftedRange (liftMat H) (liftVec c) ↔ inShiftedRange H c := by
  rw [inShiftedRange_def, inShiftedRange_def, minEig_liftMat hH, liftMat_sub_smul_one]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun i ↦ z (Sum.inl i), ?_⟩
    have hz_eq : z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) := by
      ext s; cases s <;> rfl
    rw [hz_eq, liftMat_mulVec_elim] at hz
    ext i
    simpa [liftVec_def] using congrFun hz (Sum.inl i)
  · rintro ⟨u, hu⟩
    refine ⟨Sum.elim u 0, ?_⟩
    rw [liftMat_mulVec_elim, hu, mulVec_zero, liftVec_def]

private lemma exists_gmin_neg_minEig_lifted_iff [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (c : ι → ℝ) :
    (∃ z lam, IsTrsGlobalMin (liftMat H) (liftVec c) z ∧
      IsTrsKKT (liftMat H) (liftVec c) z lam ∧ lam = -minEig (liftMat H)) ↔
    (∃ x lam, IsTrsGlobalMin H c x ∧ IsTrsKKT H c x lam ∧ lam = -minEig H) := by
  have hA := liftMat_isHermitian hH
  rw [minEig_liftMat hH]
  constructor
  · rintro ⟨z, lam, hgmin, hKKT, hlam⟩
    have hz_pair : z = pairToLifted (liftedFst z) (liftedSnd z) :=
      (pairToLifted_liftedFst_liftedSnd z).symm
    have hgmin' : IsLiftedGlobalMin H c (pairToLifted (liftedFst z) (liftedSnd z)) := by
      rwa [← hz_pair]
    obtain ⟨hx_gmin, _⟩ := isTrsGlobalMin_recoverTrsSol hH hgmin'
    set xTilde := liftedFst z
    set yTilde := liftedSnd z
    rw [isTrsKKT_iff] at hKKT
    have hstat_x : (H + lam • 1).mulVec xTilde.ofLp = -c := by
      ext i
      have hi := congrFun hKKT.2.1 (Sum.inl i)
      rw [hz_pair, pairToLifted_def, liftMat_add_smul_one, liftMat_mulVec_elim] at hi
      simpa [liftVec_def] using hi
    have hstat_y : (H + lam • 1).mulVec yTilde.ofLp = 0 := by
      ext i
      have hi := congrFun hKKT.2.1 (Sum.inr i)
      rw [hz_pair, pairToLifted_def, liftMat_add_smul_one, liftMat_mulVec_elim] at hi
      simpa [liftVec_def] using hi
    have hsum_sq : ‖xTilde‖ ^ 2 + ‖yTilde‖ ^ 2 ≤ 1 := by
      rw [← norm_pairToLifted_sq, ← hz_pair]
      nlinarith [norm_nonneg z, hKKT.2.2.1]
    have hx_le1 : ‖xTilde‖ ≤ 1 := by nlinarith [norm_nonneg xTilde, sq_nonneg ‖yTilde‖]
    refine ⟨recoverTrsSol xTilde yTilde, lam, hx_gmin, ?_, hlam⟩
    rw [isTrsKKT_iff]
    by_cases hy0 : yTilde = 0
    · rw [recoverTrsSol_of_eq_zero hy0]
      have hnorm_eq : ‖z‖ = ‖xTilde‖ := by
        have h1 : ‖z‖ ^ 2 = ‖xTilde‖ ^ 2 := by
          rw [hz_pair, norm_pairToLifted_sq, hy0, norm_zero, zero_pow two_ne_zero, add_zero]
        nlinarith [norm_nonneg z, norm_nonneg xTilde]
      exact ⟨hKKT.1, hstat_x, hx_le1, hnorm_eq ▸ hKKT.2.2.2⟩
    · have hrec_norm : ‖recoverTrsSol xTilde yTilde‖ = 1 :=
        recoverTrsSol_norm_eq_one hx_le1 hy0
      refine ⟨hKKT.1, ?_, hrec_norm.le, by simp [hrec_norm]⟩
      rw [recoverTrsSol_of_ne_zero hy0]
      set θ := (Real.sqrt ((inner ℝ xTilde yTilde) ^ 2 +
        inner ℝ yTilde yTilde * (1 - inner ℝ xTilde xTilde)) -
        inner ℝ xTilde yTilde) / inner ℝ yTilde yTilde
      have hof : (xTilde + θ • yTilde).ofLp = xTilde.ofLp + θ • yTilde.ofLp := rfl
      rw [hof, mulVec_add, mulVec_smul, hstat_x, hstat_y, smul_zero, add_zero]
  · rintro ⟨x, lam, _, hKKT, hlam⟩
    rw [isTrsKKT_iff] at hKKT
    have hnorm_z : ‖pairToLifted x 0‖ = ‖x‖ := by
      have h1 : ‖pairToLifted x 0‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_pairToLifted_sq, norm_zero, zero_pow two_ne_zero, add_zero]
      nlinarith [norm_nonneg (pairToLifted x 0), norm_nonneg x]
    have hKKT_z : IsTrsKKT (liftMat H) (liftVec c) (pairToLifted x 0) lam := by
      rw [isTrsKKT_iff]
      refine ⟨hKKT.1, ?_, by rw [hnorm_z]; exact hKKT.2.2.1, by rw [hnorm_z]; exact hKKT.2.2.2⟩
      rw [pairToLifted_def, liftMat_add_smul_one, liftMat_mulVec_elim, hKKT.2.1, WithLp.ofLp_zero,
        mulVec_zero, liftVec_def]
      ext s
      rcases s with i | i <;> simp
    have hgmin_z : IsTrsGlobalMin (liftMat H) (liftVec c) (pairToLifted x 0) :=
      isTrsGlobalMin_of_kkt_ge_neg_minEig hA hKKT_z (by rw [minEig_liftMat hH]; linarith)
    exact ⟨pairToLifted x 0, lam, hgmin_z, hKKT_z, hlam⟩

/-- **Lemma 3.6**: `(TRS)` is in the ill case if and only if its lifted
$2n$-dimensional reformulation `(D')` is in the ill case. -/
theorem isIllCase_lifted_iff [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ) :
    IsIllCase (liftMat H) (liftVec c) ↔ IsIllCase H c := by
  have hhard : IsHardCase (liftMat H) (liftVec c) ↔ IsHardCase H c := by
    rw [isHardCase_def, isHardCase_def]
    exact inShiftedRange_lifted_iff hH c
  have hex := exists_gmin_neg_minEig_lifted_iff hH c
  have hpinv_norm :
      ‖WithLp.toLp 2 ((liftMat H - minEig (liftMat H) • 1).pinv.mulVec (liftVec c))‖ =
        ‖WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)‖ := by
    rw [minEig_liftMat hH, liftMat_sub_smul_one, pinv_liftMat, liftVec_def, liftMat_mulVec_elim,
      mulVec_zero]
    have heq : WithLp.toLp 2 (Sum.elim ((H - minEig H • 1).pinv.mulVec c) 0) =
        pairToLifted (WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)) 0 := by
      ext s
      rcases s with i | i <;> rfl
    rw [heq]
    have hsq : ‖pairToLifted (WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)) 0‖ ^ 2 =
        ‖WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)‖ ^ 2 := by
      rw [norm_pairToLifted_sq, norm_zero, zero_pow two_ne_zero, add_zero]
    nlinarith [norm_nonneg (pairToLifted (WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)) 0),
      norm_nonneg (WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c))]
  exact and_congr hhard (and_congr hex (by rw [hpinv_norm]))

/-- Complementary equivalence for the well case between `(TRS)` and `(D')`. -/
theorem isWellCase_lifted_iff [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ) :
    IsWellCase (liftMat H) (liftVec c) ↔ IsWellCase H c := by
  rw [isWellCase_iff_not_isIllCase (liftMat_isHermitian hH) (liftVec c),
    isWellCase_iff_not_isIllCase hH c, isIllCase_lifted_iff hH c]

end LiftedCaseEquivalence

/-! ### Recovery Map Continuity (`y* ≠ 0`) and Corollary 3.7 -/

section Algorithm1ConvergenceAndRates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_liftedFst :
    Continuous (liftedFst : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι) := by
  rw [funext fun z ↦ liftedFst_def z]
  have heval : ∀ i : ι, Continuous (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ z.ofLp (Sum.inl i)) :=
    fun i ↦ (continuous_apply (Sum.inl i)).comp (EuclideanSpace.equiv (ι ⊕ ι) ℝ).continuous
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi heval)

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_liftedSnd :
    Continuous (liftedSnd : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι) := by
  rw [funext fun z ↦ liftedSnd_def z]
  have heval : ∀ i : ι, Continuous (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ z.ofLp (Sum.inr i)) :=
    fun i ↦ (continuous_apply (Sum.inr i)).comp (EuclideanSpace.equiv (ι ⊕ ι) ℝ).continuous
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi heval)

omit [DecidableEq ι] in
/-- Continuity of the Algorithm 1 recovery map along any convergent sequence whose limit has
nonzero second component `liftedSnd zStar ≠ 0` (the hard-case (ii) branch of Theorem 3.2). -/
theorem tendsto_recoverTrsSol_of_tendsto_of_snd_ne_zero {z : ℕ → EuclideanSpace ℝ (ι ⊕ ι)}
    {zStar : EuclideanSpace ℝ (ι ⊕ ι)} (hlim : Tendsto z atTop (𝓝 zStar))
    (hy0 : liftedSnd zStar ≠ 0) :
    Tendsto (fun k ↦ recoverTrsSol (liftedFst (z k)) (liftedSnd (z k))) atTop
      (𝓝 (recoverTrsSol (liftedFst zStar) (liftedSnd zStar))) := by
  have hx_lim : Tendsto (fun k ↦ liftedFst (z k)) atTop (𝓝 (liftedFst zStar)) :=
    (continuous_liftedFst.tendsto zStar).comp hlim
  have hy_lim : Tendsto (fun k ↦ liftedSnd (z k)) atTop (𝓝 (liftedSnd zStar)) :=
    (continuous_liftedSnd.tendsto zStar).comp hlim
  rw [recoverTrsSol_of_ne_zero hy0]
  have hev_ne : ∀ᶠ k in atTop, liftedSnd (z k) ≠ 0 :=
    hy_lim.eventually (isOpen_ne.mem_nhds hy0)
  have hxy : Tendsto (fun k ↦ inner ℝ (liftedFst (z k)) (liftedSnd (z k))) atTop
      (𝓝 (inner ℝ (liftedFst zStar) (liftedSnd zStar))) :=
    hx_lim.inner hy_lim
  have hyy : Tendsto (fun k ↦ inner ℝ (liftedSnd (z k)) (liftedSnd (z k))) atTop
      (𝓝 (inner ℝ (liftedSnd zStar) (liftedSnd zStar))) :=
    hy_lim.inner hy_lim
  have hxx : Tendsto (fun k ↦ inner ℝ (liftedFst (z k)) (liftedFst (z k))) atTop
      (𝓝 (inner ℝ (liftedFst zStar) (liftedFst zStar))) :=
    hx_lim.inner hx_lim
  have hyy_ne : inner ℝ (liftedSnd zStar) (liftedSnd zStar) ≠ 0 :=
    inner_self_ne_zero.mpr hy0
  have hθ : Tendsto (fun k ↦
      (Real.sqrt ((inner ℝ (liftedFst (z k)) (liftedSnd (z k))) ^ 2 +
        inner ℝ (liftedSnd (z k)) (liftedSnd (z k)) *
          (1 - inner ℝ (liftedFst (z k)) (liftedFst (z k)))) -
        inner ℝ (liftedFst (z k)) (liftedSnd (z k))) /
        inner ℝ (liftedSnd (z k)) (liftedSnd (z k))) atTop
      (𝓝 ((Real.sqrt ((inner ℝ (liftedFst zStar) (liftedSnd zStar)) ^ 2 +
        inner ℝ (liftedSnd zStar) (liftedSnd zStar) *
          (1 - inner ℝ (liftedFst zStar) (liftedFst zStar))) -
        inner ℝ (liftedFst zStar) (liftedSnd zStar)) /
        inner ℝ (liftedSnd zStar) (liftedSnd zStar))) :=
    ((((hxy.pow 2).add (hyy.mul (tendsto_const_nhds.sub hxx))).sqrt).sub hxy).div hyy hyy_ne
  have hlim_eq : Tendsto (fun k ↦ liftedFst (z k) +
      ((Real.sqrt ((inner ℝ (liftedFst (z k)) (liftedSnd (z k))) ^ 2 +
        inner ℝ (liftedSnd (z k)) (liftedSnd (z k)) *
          (1 - inner ℝ (liftedFst (z k)) (liftedFst (z k)))) -
        inner ℝ (liftedFst (z k)) (liftedSnd (z k))) /
        inner ℝ (liftedSnd (z k)) (liftedSnd (z k))) • liftedSnd (z k)) atTop
      (𝓝 (liftedFst zStar +
        ((Real.sqrt ((inner ℝ (liftedFst zStar) (liftedSnd zStar)) ^ 2 +
          inner ℝ (liftedSnd zStar) (liftedSnd zStar) *
            (1 - inner ℝ (liftedFst zStar) (liftedFst zStar))) -
          inner ℝ (liftedFst zStar) (liftedSnd zStar)) /
          inner ℝ (liftedSnd zStar) (liftedSnd zStar)) • liftedSnd zStar)) :=
    hx_lim.add (hθ.smul hy_lim)
  refine hlim_eq.congr' (hev_ne.mono fun k hk ↦ ?_)
  dsimp only
  rw [recoverTrsSol_of_ne_zero hk]

private lemma lifted_rate_helper [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {seq : ℕ → EuclideanSpace ℝ (ι ⊕ ι)}, seq 0 ∈ unitBall (ι ⊕ ι) →
        (∀ k : ℕ, seq (k + 1) = pgStep (liftMat H) (liftVec c) η (seq k)) →
        ∀ {zStar : EuclideanSpace ℝ (ι ⊕ ι)}, IsLiftedGlobalMin H c zStar →
          Tendsto seq atTop (𝓝 zStar) →
          IsTrsGlobalMin H c (recoverTrsSol (liftedFst zStar) (liftedSnd zStar)) ∧
            (liftedSnd zStar ≠ 0 →
              Tendsto (fun k ↦ recoverTrsSol (liftedFst (seq k)) (liftedSnd (seq k))) atTop
                (𝓝 (recoverTrsSol (liftedFst zStar) (liftedSnd zStar)))) ∧
            ∀ {ε : ℝ}, 0 < ε →
              ∃ K : ℕ,
                (∀ k ≥ K, seq k ∈ Metric.closedBall zStar ε) ∧
                (IsIllCase H c → ∀ k ≥ K,
                  liftedObj H c (seq k) - trsOptVal H c ≤
                    1 / (((k - K : ℕ) : ℝ) /
                      (2 * M ^ 2 + (3 / 2) *
                        Real.sqrt (liftedObj H c (seq K) - trsOptVal H c)) +
                      1 / Real.sqrt (liftedObj H c (seq K) - trsOptVal H c)) ^ 2) ∧
                (IsWellCase H c → ∀ k ≥ K,
                  liftedObj H c (seq k) - trsOptVal H c ≤
                    (M ^ 2 / (M ^ 2 + 1)) ^ (k - K) *
                      (liftedObj H c (seq K) - trsOptVal H c)) := by
  have hA := liftMat_isHermitian hH
  have hAL : opNormMat (liftMat H) ≤ L := (opNormMat_liftMat H).le.trans hHL
  obtain ⟨M, hM_pos, hrate⟩ :=
    jiang_li_local_convergence_rate hA (liftVec c) hL hAL hη0 hηL
  have hopt_lift : trsOptVal (liftMat H) (liftVec c) = trsOptVal H c :=
    (trsOptVal_eq_liftedOptVal hH c).symm
  refine ⟨M, hM_pos, fun {seq} hseq0 hstep {zStar} hzStar hlim ↦ ?_⟩
  have hzStar_pair : zStar = pairToLifted (liftedFst zStar) (liftedSnd zStar) :=
    (pairToLifted_liftedFst_liftedSnd zStar).symm
  have hzStar' : IsLiftedGlobalMin H c (pairToLifted (liftedFst zStar) (liftedSnd zStar)) := by
    rwa [← hzStar_pair]
  obtain ⟨hrec_min, _⟩ := isTrsGlobalMin_recoverTrsSol hH hzStar'
  have hzStar_trs : IsTrsGlobalMin (liftMat H) (liftVec c) zStar := hzStar
  refine ⟨hrec_min, fun hy0 ↦ tendsto_recoverTrsSol_of_tendsto_of_snd_ne_zero hlim hy0,
    fun {ε} hε ↦ ?_⟩
  obtain ⟨K, hball_K, hill_rate, hwell_rate⟩ := hrate hseq0 hstep hzStar_trs hlim hε
  refine ⟨K, hball_K, ?_, ?_⟩
  · intro hill k hk
    have h1 := hill_rate ((isIllCase_lifted_iff hH c).mpr hill) k hk
    rw [liftedObj_def, ← hopt_lift]
    exact h1
  · intro hwell k hk
    have h1 := hwell_rate ((isWellCase_lifted_iff hH c).mpr hwell) k hk
    rw [liftedObj_def, ← hopt_lift]
    exact h1

omit [DecidableEq ι] in
private lemma algorithm1Seq_zero (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) :
    algorithm1Seq H c η z₀ 0 = z₀ := rfl

omit [DecidableEq ι] in
private lemma algorithm1Seq_succ (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) (k : ℕ) :
    algorithm1Seq H c η z₀ (k + 1) =
      pgStep (liftMat H) (liftVec c) η (algorithm1Seq H c η z₀ k) := rfl

/-- Deterministic global optimality, recovery convergence, and local linear/sublinear rates for
Algorithm 1 whenever `(PG2)` converges to a global minimizer `zStar` of `(D')`, with a rate
constant `M > 0` depending only on the `(TRS)` problem data and stepsize `η`. -/
theorem algorithm1_convergence_and_rate_of_tendsto_liftedGlobalMin [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {z₀ : EuclideanSpace ℝ (ι ⊕ ι)}, z₀ ∈ unitBall (ι ⊕ ι) →
        ∀ {zStar : EuclideanSpace ℝ (ι ⊕ ι)}, IsLiftedGlobalMin H c zStar →
          Tendsto (algorithm1Seq H c η z₀) atTop (𝓝 zStar) →
          IsTrsGlobalMin H c (recoverTrsSol (liftedFst zStar) (liftedSnd zStar)) ∧
            (liftedSnd zStar ≠ 0 → Tendsto (algorithm1Out H c η z₀) atTop
              (𝓝 (recoverTrsSol (liftedFst zStar) (liftedSnd zStar)))) ∧
            ∀ {ε : ℝ}, 0 < ε →
              ∃ K : ℕ,
                (∀ k ≥ K, algorithm1Seq H c η z₀ k ∈ Metric.closedBall zStar ε) ∧
                (IsIllCase H c → ∀ k ≥ K,
                  liftedObj H c (algorithm1Seq H c η z₀ k) - trsOptVal H c ≤
                    1 / (((k - K : ℕ) : ℝ) /
                      (2 * M ^ 2 + (3 / 2) *
                        Real.sqrt (liftedObj H c (algorithm1Seq H c η z₀ K) - trsOptVal H c)) +
                      1 / Real.sqrt
                        (liftedObj H c (algorithm1Seq H c η z₀ K) - trsOptVal H c)) ^ 2) ∧
                (IsWellCase H c → ∀ k ≥ K,
                  liftedObj H c (algorithm1Seq H c η z₀ k) - trsOptVal H c ≤
                    (M ^ 2 / (M ^ 2 + 1)) ^ (k - K) *
                      (liftedObj H c (algorithm1Seq H c η z₀ K) - trsOptVal H c)) := by
  obtain ⟨M, hM_pos, hhelper⟩ := lifted_rate_helper hH c hL hHL hη0 hηL
  exact ⟨M, hM_pos, fun {z₀} hz₀ {zStar} hzStar hlim ↦
    hhelper (by rw [algorithm1Seq_zero]; exact hz₀) (algorithm1Seq_succ H c η z₀) hzStar hlim⟩

/-- **Corollary 3.7**: there exists a problem-and-stepsize constant `M > 0` such that, initialized
with a point `z₀` uniformly and randomly selected from `B_{2n}`, the sequence generated by
Algorithm 1 converges with probability one to a point `zStar` from which
`recoverTrsSol (liftedFst zStar) (liftedSnd zStar)` recovers the global minimizer of `(TRS)`, with
local linear convergence rate in the well case and local sublinear convergence rate in the ill
case. -/
theorem algorithm1_ae_convergence_and_rate [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    ∃ M : ℝ, 0 < M ∧
      ∀ᵐ z₀ ∂(volume.restrict (unitBall (ι ⊕ ι))),
        ∃ zStar : EuclideanSpace ℝ (ι ⊕ ι),
          IsLiftedGlobalMin H c zStar ∧
          IsTrsGlobalMin H c (recoverTrsSol (liftedFst zStar) (liftedSnd zStar)) ∧
          Tendsto (algorithm1Seq H c η z₀) atTop (𝓝 zStar) ∧
          (liftedSnd zStar ≠ 0 → Tendsto (algorithm1Out H c η z₀) atTop
            (𝓝 (recoverTrsSol (liftedFst zStar) (liftedSnd zStar)))) ∧
          ∀ {ε : ℝ}, 0 < ε →
            ∃ K : ℕ,
              (∀ k ≥ K, algorithm1Seq H c η z₀ k ∈ Metric.closedBall zStar ε) ∧
              (IsIllCase H c → ∀ k ≥ K,
                liftedObj H c (algorithm1Seq H c η z₀ k) - trsOptVal H c ≤
                  1 / (((k - K : ℕ) : ℝ) /
                    (2 * M ^ 2 + (3 / 2) *
                      Real.sqrt (liftedObj H c (algorithm1Seq H c η z₀ K) - trsOptVal H c)) +
                    1 / Real.sqrt (liftedObj H c (algorithm1Seq H c η z₀ K) - trsOptVal H c)) ^ 2) ∧
              (IsWellCase H c → ∀ k ≥ K,
                liftedObj H c (algorithm1Seq H c η z₀ k) - trsOptVal H c ≤
                  (M ^ 2 / (M ^ 2 + 1)) ^ (k - K) *
                    (liftedObj H c (algorithm1Seq H c η z₀ K) - trsOptVal H c)) := by
  obtain ⟨M, hM_pos, hdet⟩ :=
    algorithm1_convergence_and_rate_of_tendsto_liftedGlobalMin hH c hL hHL hη0 hηL
  refine ⟨M, hM_pos, ?_⟩
  have hae_ball : ∀ᵐ z₀ ∂(volume.restrict (unitBall (ι ⊕ ι))), z₀ ∈ unitBall (ι ⊕ ι) :=
    ae_restrict_mem (isClosed_unitBall (ι ⊕ ι)).measurableSet
  filter_upwards [hae_ball, ae_tendsto_liftedGlobalMin hH c hL hHL hη0 hηL] with z₀ hz₀ hconv
  obtain ⟨zStar, hzStar, hlim⟩ := hconv
  obtain ⟨hrec_min, hrec_lim, hrate⟩ := hdet hz₀ hzStar hlim
  exact ⟨zStar, hzStar, hrec_min, hlim, hrec_lim, hrate⟩

end Algorithm1ConvergenceAndRates

end Papers.arxiv_2207_05597
