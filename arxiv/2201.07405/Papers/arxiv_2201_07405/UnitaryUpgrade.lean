module

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2201_07405.Neumann

import Mathlib.Analysis.Analytic.Binomial

/-!
# Banach-Algebra Inverse Square Root and Unitary Upgrade (`Section 6`)

Constructs the positive binomial inverse square root `(1 + a)^{-1/2}` in any complex unital Banach
algebra for `‖a‖ ≤ 1 / 2` and proves the real-symmetric unitary upgrade `U = Q (Q^t Q)^{-1/2}` from
Section 6 of Shi (`Theorem \label{mthm1}` and `Theorem \label{mthm2}`), preserving Sobolev
regularity, reality, intertwining with arbitrary (possibly unbounded) diagonal potentials, and
quantitative closeness `‖U - I‖_s ≤ (8 + K_1(s)) ‖Q - I‖_s`.

## Main declarations

- **Banach-algebra binomial inverse square root**:
  `Papers.«arxiv-2201.07405».invSqrtElem`,
  `Papers.«arxiv-2201.07405».norm_invSqrtElem_sub_one_le`,
  `Papers.«arxiv-2201.07405».toSeq_invSqrtElem_of_real`,
  `Papers.«arxiv-2201.07405».isReal_invSqrtElem_of_real`,
  `Papers.«arxiv-2201.07405».invSqrtElem_sq_mul_one_add_of_real`.
- **Unitary upgrade (`U = Q (Q^t Q)^{-1/2}`)**:
  `Papers.«arxiv-2201.07405».unitaryMatrixOf`,
  `Papers.«arxiv-2201.07405».commMatrix_diagMatrix_transposeMatrix_mul_eq_zero`,
  `Papers.«arxiv-2201.07405».memDiagInf_transposeMatrix_mul_of_intertwine`,
  `Papers.«arxiv-2201.07405».unitary_upgrade_of_intertwine`.

## Source correspondence

- `main.tex`:
  - Section 6, Proof of Theorem `\label{mthm1}` (lines 1952–2023): `invSqrtElem`, `unitaryMatrixOf`,
    `commMatrix_diagMatrix_transposeMatrix_mul_eq_zero`, `unitary_upgrade_of_intertwine`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07405

/-! ### 1. Binomial inverse square root `(1 + a)^{-1/2}` in Banach algebras -/

section InvSqrt

private lemma choose_succ_right_real (r : ℝ) (n : ℕ) :
    Ring.choose r (n + 1) = Ring.choose r n * (r - (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ n)
  rw [show n.succ - n = 1 by omega, Nat.choose_succ_self_right, Ring.choose_one_right,
    nsmul_eq_mul] at h
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hne, mul_comm]; exact h

private lemma abs_choose_neg_half_le_one (n : ℕ) : |Ring.choose (-(1 / 2 : ℝ)) n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_right_real, mul_div_assoc, abs_mul, abs_div]
    have hnum : |-(1 / 2 : ℝ) - (n : ℝ)| = (n : ℝ) + 1 / 2 := by
      rw [show -(1 / 2 : ℝ) - (n : ℝ) = -((n : ℝ) + 1 / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    have hden : |((n + 1 : ℕ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast; exact abs_of_pos (by positivity)
    rw [hnum, hden]
    have hfrac : ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |Ring.choose (-(1 / 2 : ℝ)) n| * (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1))
        ≤ 1 * 1 := mul_le_mul ih hfrac (by positivity) zero_le_one
      _ = 1 := one_mul 1

private lemma hasSum_invSqrt_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (-(1 / 2 : ℝ)) n * x ^ n) ((1 + x) ^ (-(1 / 2 : ℝ))) := by
  have hball := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))
  have hx_mem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one]
    exact hx
  have hsum := hball.hasSum hx_mem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, smul_eq_mul, mul_comm, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Binomial inverse square root `∑' n, (Ring.choose (-1/2) n : ℂ) • a ^ n` of `1 + a` in a
complex normed algebra `B`. Converges absolutely in a Banach algebra for `‖a‖ < 1`. -/
noncomputable def invSqrtElem {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] (a : B) : B :=
  ∑' n : ℕ, ((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) • a ^ n

theorem invSqrtElem_def {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] (a : B) :
    invSqrtElem a = ∑' n : ℕ, ((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) • a ^ n := rfl

section InvSqrtAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]

omit [NormedAlgebra ℂ B] [CompleteSpace B] in
private lemma norm_pow_le_rpow {a : B} (n : ℕ) : ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg a))

omit [CompleteSpace B] in
private lemma summable_norm_invSqrtTerm {a : B} (ha : ‖a‖ ≤ 1 / 2) :
    Summable fun n : ℕ ↦ ‖((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) • a ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |Ring.choose (-(1 / 2 : ℝ)) n| * ‖a ^ n‖
      ≤ 1 * ‖a‖ ^ n :=
        mul_le_mul (abs_choose_neg_half_le_one n) (norm_pow_le_rpow n) (norm_nonneg _) zero_le_one
    _ ≤ (1 / 2 : ℝ) ^ n := by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg a) ha n

/-- Quantitative norm estimate `‖(1 + a)^{-1/2} - 1‖ ≤ 2 ‖a‖` for `‖a‖ ≤ 1 / 2`. -/
theorem norm_invSqrtElem_sub_one_le {a : B} (ha : ‖a‖ ≤ 1 / 2) :
    ‖invSqrtElem a - 1‖ ≤ 2 * ‖a‖ := by
  have hsum : Summable fun n : ℕ ↦ ((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) • a ^ n :=
    (summable_norm_invSqrtTerm ha).of_norm
  have hsub : invSqrtElem a - 1 =
      ∑' n : ℕ, ((Ring.choose (-(1 / 2 : ℝ)) (n + 1) : ℝ) : ℂ) • a ^ (n + 1) := by
    rw [invSqrtElem_def, hsum.tsum_eq_zero_add]
    simp
  rw [hsub]
  have hsum_shift : Summable fun n : ℕ ↦
      ‖((Ring.choose (-(1 / 2 : ℝ)) (n + 1) : ℝ) : ℂ) • a ^ (n + 1)‖ :=
    (summable_norm_invSqrtTerm ha).comp_injective Nat.succ_injective
  have hgeom : Summable fun n : ℕ ↦ ‖a‖ * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ‖a‖
  calc ‖∑' n : ℕ, ((Ring.choose (-(1 / 2 : ℝ)) (n + 1) : ℝ) : ℂ) • a ^ (n + 1)‖
      ≤ ∑' n : ℕ, ‖((Ring.choose (-(1 / 2 : ℝ)) (n + 1) : ℝ) : ℂ) • a ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm hsum_shift
    _ ≤ ∑' n : ℕ, ‖a‖ * (1 / 2 : ℝ) ^ n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_shift hgeom
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |Ring.choose (-(1 / 2 : ℝ)) (n + 1)| * ‖a ^ (n + 1)‖
            ≤ 1 * ‖a‖ ^ (n + 1) :=
              mul_le_mul (abs_choose_neg_half_le_one (n + 1)) (norm_pow_le_rpow (n + 1))
                (norm_nonneg _) zero_le_one
          _ = ‖a‖ * ‖a‖ ^ n := by rw [one_mul, pow_succ']
          _ ≤ ‖a‖ * (1 / 2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha n) (norm_nonneg a)
    _ = ‖a‖ * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * ‖a‖ := by ring

section SeqEval

variable {d : ℕ} [TransInvSeqBanachAlgebra d B]

/-- Pointwise evaluation of `invSqrtElem a` for a real-valued sequence `a ∈ B` with `‖a‖ ≤ 1 / 2`:
`(toSeq (invSqrtElem a)) i = (1 + (toSeq a i).re)^{-1/2}`. -/
theorem toSeq_invSqrtElem_of_real {a : B} (ha : ‖a‖ ≤ 1 / 2)
    (hr : ∀ i : Fin d → ℤ, (TransInvSeqBanachAlgebra.toSeq a i).im = 0) (i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (invSqrtElem a) i =
      (((1 + (TransInvSeqBanachAlgebra.toSeq a i).re) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  let evL : B →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun b ↦ TransInvSeqBanachAlgebra.toSeq b i
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
    1 (fun b ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_toSeq_le b i)
  have hsum : Summable fun n : ℕ ↦ ((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) • a ^ n :=
    (summable_norm_invSqrtTerm ha).of_norm
  have hev : TransInvSeqBanachAlgebra.toSeq (invSqrtElem a) i =
      ∑' n : ℕ, ((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) *
        (TransInvSeqBanachAlgebra.toSeq a i) ^ n := by
    change evL (invSqrtElem a) = _
    rw [invSqrtElem_def, evL.map_tsum hsum]
    refine tsum_congr fun n ↦ ?_
    change TransInvSeqBanachAlgebra.toSeq (((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) • a ^ n) i = _
    rw [map_smul, map_pow]
    rfl
  rw [hev]
  set x : ℝ := (TransInvSeqBanachAlgebra.toSeq a i).re
  have hax : TransInvSeqBanachAlgebra.toSeq a i = (x : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [hr i]
  have hx_lt : |x| < 1 := by
    have hle : |x| ≤ ‖a‖ := by
      have h1 := norm_toSeq_le a i
      rwa [hax, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hreal_sum := hasSum_invSqrt_real hx_lt
  have hcomplex_sum :
      HasSum (fun n : ℕ ↦ ((Ring.choose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) * (x : ℂ) ^ n)
        (((1 + x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    refine (hreal_sum.map Complex.ofRealCLM Complex.continuous_ofReal).congr_fun fun n ↦ ?_
    simp
  simp_rw [hax]
  exact hcomplex_sum.tsum_eq

/-- For a real-valued `a ∈ B` with `‖a‖ ≤ 1 / 2`, `invSqrtElem a` is real-valued. -/
theorem isReal_invSqrtElem_of_real {a : B} (ha : ‖a‖ ≤ 1 / 2)
    (hr : ∀ i : Fin d → ℤ, (TransInvSeqBanachAlgebra.toSeq a i).im = 0) (i : Fin d → ℤ) :
    (TransInvSeqBanachAlgebra.toSeq (invSqrtElem a) i).im = 0 := by
  rw [toSeq_invSqrtElem_of_real ha hr i, Complex.ofReal_im]

/-- Exact Banach-algebra identity `(invSqrtElem a)^2 * (1 + a) = 1` for real-valued `a ∈ B`
with `‖a‖ ≤ 1 / 2`. -/
theorem invSqrtElem_sq_mul_one_add_of_real {a : B} (ha : ‖a‖ ≤ 1 / 2)
    (hr : ∀ i : Fin d → ℤ, (TransInvSeqBanachAlgebra.toSeq a i).im = 0) :
    invSqrtElem a ^ 2 * (1 + a) = 1 := by
  refine TransInvSeqBanachAlgebra.toSeq_inj fun i ↦ ?_
  simp only [map_mul, map_pow, map_add, map_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply,
    Pi.one_apply, toSeq_invSqrtElem_of_real ha hr i]
  set x : ℝ := (TransInvSeqBanachAlgebra.toSeq a i).re
  have hax : TransInvSeqBanachAlgebra.toSeq a i = (x : ℂ) := by
    apply Complex.ext <;> simp [x, hr i]
  have hx_pos : 0 < 1 + x := by
    have hle : |x| ≤ ‖a‖ := by
      have h1 := norm_toSeq_le a i
      rwa [hax, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [(abs_le.mp (hle.trans ha)).1]
  rw [hax]
  norm_cast
  rw [← Real.rpow_natCast ((1 + x) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hx_pos.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ hx_pos.ne']

end SeqEval

end InvSqrtAPI

end InvSqrt

/-! ### 2. Real-symmetric unitary upgrade `U = Q (Q^t Q)^{-1/2}` -/

section UnitaryUpgrade

/-- The polar/unitary upgrade `U = Q (Q^t Q)^{-1/2}` defined via the diagonal inverse square root
of `Q^t Q = I + (Q^t Q - I)` in `B`. -/
noncomputable def unitaryMatrixOf {d : ℕ} (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (Q : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  mulMatrix Q (diagOfElem B (invSqrtElem (diagElem B (mulMatrix (transposeMatrix Q) Q -
    idMatrix d) 0)))

theorem unitaryMatrixOf_def {d : ℕ} (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (Q : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    unitaryMatrixOf B Q =
      mulMatrix Q (diagOfElem B (invSqrtElem (diagElem B (mulMatrix (transposeMatrix Q) Q -
        idMatrix d) 0))) := rfl

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private lemma transposeMatrix_neg' (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    transposeMatrix (-A) = -transposeMatrix A := by
  ext i j; rfl

private lemma commMatrix_diagMatrix_transposeMatrix (p : (Fin d → ℤ) → ℂ)
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    commMatrix (diagMatrix p) (transposeMatrix A) =
      -transposeMatrix (commMatrix (diagMatrix p) A) := by
  ext i j
  simp only [commMatrix_diagMatrix_left, transposeMatrix_apply, Pi.neg_apply]
  ring

/-- Entrywise intertwining `M Q = -[diag(p), Q]` with left inverse `Qinv Q = I` implies both
parenthesizations of the conjugation identity `Qinv (M + diag(p)) Q = diag(p)`. -/
theorem mulMatrix_conj_diag_of_intertwine {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {M Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hM : MemSobolev B α₀ M) (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hQiQ : mulMatrix Qinv Q = idMatrix d)
    (hinter : mulMatrix M Q = -commMatrix (diagMatrix p) Q) :
    mulMatrix Qinv (mulMatrix (M + diagMatrix p) Q) = diagMatrix p ∧
      mulMatrix (mulMatrix Qinv (M + diagMatrix p)) Q = diagMatrix p := by
  have hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q) := by
    have heq : commMatrix (diagMatrix p) Q = -mulMatrix M Q := by rw [hinter, neg_neg]
    rw [heq]; exact (memSobolev_mulMatrix hα₀ le_rfl hM hQ).neg
  have hQiM := memSobolev_mulMatrix hα₀ le_rfl hQi hM
  have hMQ := memSobolev_mulMatrix hα₀ le_rfl hM hQ
  have hQiQ_ij : ∀ i j, (∑' m, Qinv i m * Q m j) * p j = diagMatrix p i j := fun i j ↦ by
    have h := congrFun (congrFun hQiQ i) j
    rw [mulMatrix_apply] at h; rw [h]; by_cases hij : i = j <;> simp [hij]
  have hzero :
      mulMatrix (mulMatrix Qinv M) Q + mulMatrix Qinv (commMatrix (diagMatrix p) Q) = 0 := by
    rw [mulMatrix_assoc hα₀ hQi hM hQ, hinter, mulMatrix_neg_right, neg_add_cancel]
  have h_mid : ∀ m j, mulMatrix (M + diagMatrix p) Q m j =
      mulMatrix M Q m j + commMatrix (diagMatrix p) Q m j + Q m j * p j := fun m j ↦ by
    rw [mulMatrix_apply]
    have hsplit : (fun r ↦ (M + diagMatrix p) m r * Q r j) =
        fun r ↦ M m r * Q r j + diagMatrix p m r * Q r j := by
      ext r; simp only [Pi.add_apply]; ring
    have hs1 := summable_mulMatrix_entry hα₀ hM hQ m j
    have hs2 : Summable fun r ↦ diagMatrix p m r * Q r j :=
      summable_of_ne_finset_zero (s := {m}) fun r hr ↦ by
        simp [diagMatrix_apply, Ne.symm (Finset.mem_singleton.not.mp hr)]
    have hts2 : (∑' r, diagMatrix p m r * Q r j) = p m * Q m j := by
      rw [tsum_eq_single m (fun r hr ↦ by simp [diagMatrix_apply, hr.symm]),
        diagMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hsplit, hs1.tsum_add hs2, hts2, commMatrix_diagMatrix_left, mulMatrix_apply]
    ring
  have h_left : ∀ i m, mulMatrix Qinv (M + diagMatrix p) i m =
      mulMatrix Qinv M i m + Qinv i m * p m := fun i m ↦ by
    rw [mulMatrix_apply]
    have hsplit : (fun r ↦ Qinv i r * (M + diagMatrix p) r m) =
        fun r ↦ Qinv i r * M r m + Qinv i r * diagMatrix p r m := by
      ext r; simp only [Pi.add_apply]; ring
    have hs1 := summable_mulMatrix_entry hα₀ hQi hM i m
    have hs2 : Summable fun r ↦ Qinv i r * diagMatrix p r m :=
      summable_of_ne_finset_zero (s := {m}) fun r hr ↦ by
        simp [diagMatrix_apply, Finset.mem_singleton.not.mp hr]
    have hts2 : (∑' r, Qinv i r * diagMatrix p r m) = Qinv i m * p m := by
      rw [tsum_eq_single m (fun r hr ↦ by simp [diagMatrix_apply, hr]),
        diagMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hsplit, hs1.tsum_add hs2, hts2, mulMatrix_apply]
  have hassoc := mulMatrix_assoc hα₀ hQi hM hQ
  constructor <;>
  · ext i j
    have hsA := summable_mulMatrix_entry hα₀ hQi hMQ i j
    have hsA' := summable_mulMatrix_entry hα₀ hQiM hQ i j
    have hsB := summable_mulMatrix_entry hα₀ hQi hDQ i j
    have hsC := (summable_mulMatrix_entry hα₀ hQi hQ i j).mul_right (p j)
    rw [mulMatrix_apply]
    have hpt1 : (fun m ↦ Qinv i m * mulMatrix (M + diagMatrix p) Q m j) =
        fun m ↦ Qinv i m * mulMatrix M Q m j +
          (Qinv i m * commMatrix (diagMatrix p) Q m j + Qinv i m * Q m j * p j) := by
      ext m; rw [h_mid m j]; ring
    have hpt2 : (fun m ↦ mulMatrix Qinv (M + diagMatrix p) i m * Q m j) =
        fun m ↦ mulMatrix Qinv M i m * Q m j +
          (Qinv i m * commMatrix (diagMatrix p) Q m j + Qinv i m * Q m j * p j) := by
      ext m; rw [h_left i m, commMatrix_diagMatrix_left]; ring
    have hz := congrFun (congrFun hzero i) j
    simp only [Pi.add_apply, Pi.zero_apply] at hz
    first
    | rw [hpt1, hsA.tsum_add (hsB.add hsC), hsB.tsum_add hsC, tsum_mul_right, hQiQ_ij i j,
        ← mulMatrix_apply, ← mulMatrix_apply, ← hassoc]
    | rw [hpt2, hsA'.tsum_add (hsB.add hsC), hsB.tsum_add hsC, tsum_mul_right, hQiQ_ij i j,
        ← mulMatrix_apply, ← mulMatrix_apply]
    linear_combination hz

/-- Symmetry commutator identity: if `M ∈ ℳ^{α₀}` is symmetric (`M^t = M`), `Q, Qinv ∈ ℳ^{α₀}`
are mutual inverses, and `M Q = -[diag(p), Q]`, then `[diag(p), Q^t Q] = 0`. -/
theorem commMatrix_diagMatrix_transposeMatrix_mul_eq_zero {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {M Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hM : MemSobolev B α₀ M) (hMsym : IsSymmMatrix M)
    (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hQiQ : mulMatrix Qinv Q = idMatrix d) (hQQi : mulMatrix Q Qinv = idMatrix d)
    (hinter : mulMatrix M Q = -commMatrix (diagMatrix p) Q) :
    commMatrix (diagMatrix p) (mulMatrix (transposeMatrix Q) Q) = 0 := by
  have hQt : MemSobolev B α₀ (transposeMatrix Q) := memSobolev_transposeMatrix_iff.mpr hQ
  have hQit : MemSobolev B α₀ (transposeMatrix Qinv) := memSobolev_transposeMatrix_iff.mpr hQi
  have hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q) := by
    have heq : commMatrix (diagMatrix p) Q = -mulMatrix M Q := by rw [hinter, neg_neg]
    rw [heq]; exact (memSobolev_mulMatrix hα₀ le_rfl hM hQ).neg
  have hDQt : MemSobolev B α₀ (commMatrix (diagMatrix p) (transposeMatrix Q)) := by
    rw [commMatrix_diagMatrix_transposeMatrix]; exact (memSobolev_transposeMatrix_iff.mpr hDQ).neg
  have hM_eq : M = -mulMatrix (commMatrix (diagMatrix p) Q) Qinv := by
    calc M = mulMatrix M (idMatrix d) := (mulMatrix_idMatrix_right M).symm
      _ = mulMatrix M (mulMatrix Q Qinv) := by rw [hQQi]
      _ = mulMatrix (mulMatrix M Q) Qinv := (mulMatrix_assoc hα₀ hM hQ hQi).symm
      _ = mulMatrix (-commMatrix (diagMatrix p) Q) Qinv := by rw [hinter]
      _ = -mulMatrix (commMatrix (diagMatrix p) Q) Qinv := mulMatrix_neg_left _ _
  have hMt_eq : M =
      mulMatrix (transposeMatrix Qinv) (commMatrix (diagMatrix p) (transposeMatrix Q)) := by
    have ht := congrArg transposeMatrix hM_eq
    rw [hMsym, transposeMatrix_neg', transposeMatrix_mulMatrix] at ht
    rw [ht, commMatrix_diagMatrix_transposeMatrix, mulMatrix_neg_right]
  have hQtQit : mulMatrix (transposeMatrix Q) (transposeMatrix Qinv) = idMatrix d := by
    rw [← transposeMatrix_mulMatrix, hQiQ, isSymmMatrix_idMatrix]
  have h1 : mulMatrix (transposeMatrix Q) (mulMatrix M Q) =
      -mulMatrix (transposeMatrix Q) (commMatrix (diagMatrix p) Q) := by
    rw [hinter, mulMatrix_neg_right]
  have h2 : mulMatrix (transposeMatrix Q) (mulMatrix M Q) =
      mulMatrix (commMatrix (diagMatrix p) (transposeMatrix Q)) Q := by
    rw [hMt_eq, ← mulMatrix_assoc hα₀ hQt (memSobolev_mulMatrix hα₀ le_rfl hQit hDQt) hQ,
      ← mulMatrix_assoc hα₀ hQt hQit hDQt, hQtQit, mulMatrix_idMatrix_left]
  rw [commMatrix_diagMatrix_mulMatrix hα₀ hQt hQ hDQt hDQ, ← h2, h1, neg_add_cancel]

/-- If `M` is symmetric, `M Q = -[diag(p), Q]`, and `p` is injective, then `Q^t Q ∈ ℳ_0^∞`. -/
theorem memDiagInf_transposeMatrix_mul_of_intertwine {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {M Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hM : MemSobolev B α₀ M) (hMsym : IsSymmMatrix M)
    (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hQiQ : mulMatrix Qinv Q = idMatrix d) (hQQi : mulMatrix Q Qinv = idMatrix d)
    (hp_inj : Function.Injective p)
    (hinter : mulMatrix M Q = -commMatrix (diagMatrix p) Q) :
    MemDiagInf B (mulMatrix (transposeMatrix Q) Q) := by
  have hcomm := commMatrix_diagMatrix_transposeMatrix_mul_eq_zero hα₀ hM hMsym hQ hQi hQiQ hQQi
    hinter
  have hQtQ : MemSobolev B α₀ (mulMatrix (transposeMatrix Q) Q) :=
    memSobolev_mulMatrix hα₀ le_rfl (memSobolev_transposeMatrix_iff.mpr hQ) hQ
  have hdiag : mainDiag (mulMatrix (transposeMatrix Q) Q) = mulMatrix (transposeMatrix Q) Q := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [mainDiag_apply, hij, ↓reduceIte]
      have h0 := congrFun (congrFun hcomm i) j
      simp only [commMatrix_diagMatrix_left, Pi.zero_apply] at h0
      have hne : p i - p j ≠ 0 := sub_ne_zero.mpr fun heq ↦ hij (hp_inj heq)
      exact ((mul_eq_zero.mp h0).resolve_left hne).symm
  exact ⟨hdiag ▸ memSobolevInf_mainDiag hQtQ.memToeplitz, hdiag⟩

/-- Unitary upgrade: under real-symmetric intertwining `M Q = -[diag(p), Q]`
with injective `p`, `Q ∈ ℳ^s` (`s ≥ α₀ > d / 2`), and `‖Q - I‖_{α₀} ≤ 1 / (8 C₀)`, the matrix
`U = unitaryMatrixOf B Q = Q (Q^t Q)^{-1/2}` is real orthogonal (`U^t U = U U^t = I`), lies in
`ℳ^s`, intertwines `M + diag(p)` with `diag(p)`, and satisfies
`‖U - I‖_s ≤ (8 + K_1(s)) ‖Q - I‖_s` and `‖U^t - I‖_s = ‖U - I‖_s`. -/
theorem unitary_upgrade_of_intertwine {α₀ s : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hs : α₀ ≤ s)
    {p : (Fin d → ℤ) → ℂ} {M Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hM : MemSobolev B α₀ M) (hMsym : IsSymmMatrix M)
    (hQ : MemSobolev B s Q) (hQi : MemSobolev B α₀ Qinv) (hQr : IsRealMatrix Q)
    (hQiQ : mulMatrix Qinv Q = idMatrix d) (hQQi : mulMatrix Q Qinv = idMatrix d)
    (hp_inj : Function.Injective p)
    (hinter : mulMatrix M Q = -commMatrix (diagMatrix p) Q)
    (hQ_small : sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / (8 * tameC0 d α₀)) :
    let U := unitaryMatrixOf B Q
    MemSobolev B s U ∧ IsRealMatrix U ∧
      mulMatrix (transposeMatrix U) U = idMatrix d ∧
      mulMatrix U (transposeMatrix U) = idMatrix d ∧
      mulMatrix M U = -commMatrix (diagMatrix p) U ∧
      mulMatrix (transposeMatrix U) (mulMatrix (M + diagMatrix p) U) = diagMatrix p ∧
      mulMatrix (mulMatrix (transposeMatrix U) (M + diagMatrix p)) U = diagMatrix p ∧
      sobolevNorm B s (U - idMatrix d) ≤ (8 + tameK1 d α₀ s) * sobolevNorm B s (Q - idMatrix d) ∧
      sobolevNorm B s (transposeMatrix U - idMatrix d) = sobolevNorm B s (U - idMatrix d) := by
  intro U
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hs_pos : 0 < s := hα₀_pos.trans_le hs
  have hQ_α₀ : MemSobolev B α₀ Q := hQ.mono hα₀_pos.le hs
  have hQt_α₀ : MemSobolev B α₀ (transposeMatrix Q) := memSobolev_transposeMatrix_iff.mpr hQ_α₀
  have hI_α₀ : MemSobolev B α₀ (idMatrix d) := memSobolev_idMatrix hα₀_pos.le
  have hI_s : MemSobolev B s (idMatrix d) := memSobolev_idMatrix hs_pos.le
  have hQtQ_diag : MemDiagInf B (mulMatrix (transposeMatrix Q) Q) :=
    memDiagInf_transposeMatrix_mul_of_intertwine hα₀ hM hMsym hQ_α₀ hQi hQiQ hQQi hp_inj hinter
  set P := mulMatrix (transposeMatrix Q) Q - idMatrix d
  have hP_diag : MemDiagInf B P := by
    refine ⟨fun r hr ↦ (hQtQ_diag.1 r hr).sub (memSobolev_idMatrix hr), ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have h0 : mulMatrix (transposeMatrix Q) Q i j = 0 := by
        have := congrFun (congrFun hQtQ_diag.2 i) j
        simpa [mainDiag_apply, hij] using this.symm
      simp [P, hij, h0]
  set a : B := diagElem B P 0
  have hP_eq : P = diagOfElem B a := by
    rw [← hP_diag.2, mainDiag_eq_diagOfElem hP_diag.1.memToeplitz]
  have hQtQ_eq : mulMatrix (transposeMatrix Q) Q = diagOfElem B (1 + a) := by
    have h1 : mulMatrix (transposeMatrix Q) Q = idMatrix d + P := by
      dsimp only [P]; abel
    rw [h1, hP_eq, ← diagOfElem_one (B := B)]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hQmI_α₀ : MemSobolev B α₀ (Q - idMatrix d) := hQ_α₀.sub hI_α₀
  have hQmI_s : MemSobolev B s (Q - idMatrix d) := hQ.sub hI_s
  have hQtmI_α₀ : MemSobolev B α₀ (transposeMatrix Q - idMatrix d) := hQt_α₀.sub hI_α₀
  have hQtmI_norm : sobolevNorm B α₀ (transposeMatrix Q - idMatrix d) =
      sobolevNorm B α₀ (Q - idMatrix d) := by
    have heq : transposeMatrix Q - idMatrix d = transposeMatrix (Q - idMatrix d) := by
      ext i j; simp [eq_comm]
    rw [heq, sobolevNorm_transposeMatrix]
  have hP_decomp : P = mulMatrix (transposeMatrix Q - idMatrix d) (Q - idMatrix d) +
      (transposeMatrix Q - idMatrix d) + (Q - idMatrix d) := by
    dsimp only [P]
    rw [mulMatrix_sub_right hα₀ hQtmI_α₀ hQ_α₀ hI_α₀,
      mulMatrix_sub_left hα₀ hQt_α₀ hI_α₀ hQ_α₀,
      mulMatrix_sub_left hα₀ hQt_α₀ hI_α₀ hI_α₀,
      mulMatrix_idMatrix_left, mulMatrix_idMatrix_right, mulMatrix_idMatrix_left]
    abel
  have hC0_gt1 : 1 < tameC0 d α₀ := one_lt_tameC0 hα₀
  have hC0_pos : 0 < tameC0 d α₀ := zero_lt_one.trans hC0_gt1
  have hP_norm_le : sobolevNorm B α₀ P ≤ 3 * sobolevNorm B α₀ (Q - idMatrix d) := by
    have hprod_mem := memSobolev_mulMatrix hα₀ le_rfl hQtmI_α₀ hQmI_α₀
    have hprod_bd : sobolevNorm B α₀ (mulMatrix (transposeMatrix Q - idMatrix d) (Q - idMatrix d)) ≤
        sobolevNorm B α₀ (Q - idMatrix d) := by
      have h1 := sobolevNorm_mulMatrix_base_le hα₀ hQtmI_α₀ hQmI_α₀
      rw [hQtmI_norm] at h1
      have h2 : tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hQ_small hC0_pos.le
        have hdiv : tameC0 d α₀ * (1 / (8 * tameC0 d α₀)) = 1 / 8 := by field_simp [hC0_pos.ne']
        linarith
      calc sobolevNorm B α₀ (mulMatrix (transposeMatrix Q - idMatrix d) (Q - idMatrix d))
          ≤ tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) *
              sobolevNorm B α₀ (Q - idMatrix d) := h1
        _ ≤ 1 * sobolevNorm B α₀ (Q - idMatrix d) :=
            mul_le_mul_of_nonneg_right h2 (sobolevNorm_nonneg _ _)
        _ = sobolevNorm B α₀ (Q - idMatrix d) := one_mul _
    rw [hP_decomp]
    have htri1 := sobolevNorm_add_le (hprod_mem.add hQtmI_α₀) hQmI_α₀
    have htri2 := sobolevNorm_add_le hprod_mem hQtmI_α₀
    linarith [hQtmI_norm]
  have ha_norm_eq : ‖a‖ = sobolevNorm B α₀ P := by
    rw [hP_eq, sobolevNorm_diagOfElem]
  have ha_le_half : ‖a‖ ≤ 1 / 2 := by
    have h1 : 3 * sobolevNorm B α₀ (Q - idMatrix d) ≤ 3 / (8 * tameC0 d α₀) := by
      have h := mul_le_mul_of_nonneg_left hQ_small (by norm_num : (0 : ℝ) ≤ 3)
      rwa [mul_one_div] at h
    have h2 : 3 / (8 * tameC0 d α₀) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [ha_norm_eq, hP_norm_le]
  have ha_real : ∀ i : Fin d → ℤ, (TransInvSeqBanachAlgebra.toSeq a i).im = 0 := by
    intro i
    have hPr : IsRealMatrix P :=
      ((isRealMatrix_transposeMatrix_iff.mpr hQr).mulMatrix hα₀ hQt_α₀ hQ_α₀ hQr).sub
        isRealMatrix_idMatrix
    have hPii : P i i = TransInvSeqBanachAlgebra.toSeq a i := by
      rw [hP_eq, diagOfElem_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [← hPii]; exact hPr i i
  set b : B := invSqrtElem a
  have hb_real : ∀ i : Fin d → ℤ, (TransInvSeqBanachAlgebra.toSeq b i).im = 0 :=
    isReal_invSqrtElem_of_real ha_le_half ha_real
  have hb_sq : b ^ 2 * (1 + a) = 1 := invSqrtElem_sq_mul_one_add_of_real ha_le_half ha_real
  have hb_sub_norm : ‖b - 1‖ ≤ 6 * sobolevNorm B α₀ (Q - idMatrix d) := by
    calc ‖b - 1‖ ≤ 2 * ‖a‖ := norm_invSqrtElem_sub_one_le ha_le_half
      _ = 2 * sobolevNorm B α₀ P := by rw [ha_norm_eq]
      _ ≤ 2 * (3 * sobolevNorm B α₀ (Q - idMatrix d)) := by linarith
      _ = 6 * sobolevNorm B α₀ (Q - idMatrix d) := by ring
  set Dinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := diagOfElem B b
  have hU_eq : U = mulMatrix Q Dinv := rfl
  have hDinv_s : MemSobolev B s Dinv := memSobolev_diagOfElem hs_pos.le b
  have hDinv_α₀ : MemSobolev B α₀ Dinv := memSobolev_diagOfElem hα₀_pos.le b
  have hDinv_r : IsRealMatrix Dinv := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [Dinv, hb_real i]
    · simp [Dinv, hij]
  have hU_s : MemSobolev B s U := memSobolev_mulMatrix hα₀ hs hQ hDinv_s
  have hU_α₀ : MemSobolev B α₀ U := hU_s.mono hα₀_pos.le hs
  have hU_r : IsRealMatrix U := hQr.mulMatrix hα₀ hQ_α₀ hDinv_α₀ hDinv_r
  have hDinv_mul : ∀ x y : B,
      mulMatrix (diagOfElem B x) (diagOfElem B y) = diagOfElem B (x * y) := by
    intro x y; ext i j
    rw [mulMatrix_apply, tsum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro m hm; simp [hm.symm]
  have hUtU : mulMatrix (transposeMatrix U) U = idMatrix d := by
    rw [hU_eq, transposeMatrix_mulMatrix, isSymmMatrix_diagOfElem,
      mulMatrix_assoc hα₀ hDinv_α₀ hQt_α₀ (memSobolev_mulMatrix hα₀ le_rfl hQ_α₀ hDinv_α₀),
      ← mulMatrix_assoc hα₀ hQt_α₀ hQ_α₀ hDinv_α₀, hQtQ_eq, hDinv_mul, hDinv_mul,
      show b * ((1 + a) * b) = b ^ 2 * (1 + a) by ring, hb_sq, diagOfElem_one]
  have hUUt : mulMatrix U (transposeMatrix U) = idMatrix d := by
    set Rinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := mulMatrix (diagOfElem B (b * (1 + a))) Qinv
    have hRinv_α₀ : MemSobolev B α₀ Rinv :=
      memSobolev_mulMatrix hα₀ le_rfl (memSobolev_diagOfElem hα₀_pos.le _) hQi
    have hUR : mulMatrix U Rinv = idMatrix d := by
      rw [hU_eq, mulMatrix_assoc hα₀ hQ_α₀ hDinv_α₀ hRinv_α₀,
        ← mulMatrix_assoc hα₀ hDinv_α₀ (memSobolev_diagOfElem hα₀_pos.le _) hQi, hDinv_mul,
        show b * (b * (1 + a)) = b ^ 2 * (1 + a) by ring, hb_sq, diagOfElem_one,
        mulMatrix_idMatrix_left, hQQi]
    have hUt_eq_R : transposeMatrix U = Rinv :=
      mulMatrix_inv_unique hα₀ hU_α₀ (memSobolev_transposeMatrix_iff.mpr hU_α₀) hRinv_α₀ hUtU hUR
    rwa [hUt_eq_R]
  have hU_inter : mulMatrix M U = -commMatrix (diagMatrix p) U := by
    rw [hU_eq, ← mulMatrix_assoc hα₀ hM hQ_α₀ hDinv_α₀, hinter, mulMatrix_neg_left]
    have hcomm_D : commMatrix (diagMatrix p) Dinv = 0 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [commMatrix_diagMatrix_left]
      · simp [Dinv, commMatrix_diagMatrix_left, hij]
    have hDQ_α₀ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q) := by
      have heq : commMatrix (diagMatrix p) Q = -mulMatrix M Q := by rw [hinter, neg_neg]
      rw [heq]; exact (memSobolev_mulMatrix hα₀ le_rfl hM hQ_α₀).neg
    have hcomm_D_mem : MemSobolev B α₀ (commMatrix (diagMatrix p) Dinv) := by
      rw [hcomm_D]; exact MemSobolev.zero hα₀_pos.le
    rw [commMatrix_diagMatrix_mulMatrix hα₀ hQ_α₀ hDinv_α₀ hDQ_α₀ hcomm_D_mem, hcomm_D,
      mulMatrix_zero_right, add_zero]
  have hconj := mulMatrix_conj_diag_of_intertwine hα₀ hM hU_α₀
    (memSobolev_transposeMatrix_iff.mpr hU_α₀) hUtU hU_inter
  have hU_sub : sobolevNorm B s (U - idMatrix d) ≤
      (8 + tameK1 d α₀ s) * sobolevNorm B s (Q - idMatrix d) := by
    set P' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := diagOfElem B (b - 1)
    have hP'_eq : Dinv - idMatrix d = P' := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Dinv, P']
      · simp [Dinv, P', hij]
    have hP'_s : MemSobolev B s P' := memSobolev_diagOfElem hs_pos.le (b - 1)
    have hP'_α₀ : MemSobolev B α₀ P' := memSobolev_diagOfElem hα₀_pos.le (b - 1)
    have hU_decomp : U - idMatrix d = (Q - idMatrix d) + P' + mulMatrix (Q - idMatrix d) P' := by
      have hDinv_add : Dinv = idMatrix d + P' := by rw [← hP'_eq]; abel
      have hQ_add : Q = idMatrix d + (Q - idMatrix d) := by abel
      rw [hU_eq, hDinv_add, mulMatrix_add_right hα₀ hQ_α₀ hI_α₀ hP'_α₀, mulMatrix_idMatrix_right]
      conv_lhs => rw [hQ_add]
      rw [mulMatrix_add_left hα₀ hI_α₀ hQmI_α₀ hP'_α₀, mulMatrix_idMatrix_left]
      abel
    have hP'_norm_s : sobolevNorm B s P' ≤ 6 * sobolevNorm B s (Q - idMatrix d) := by
      rw [sobolevNorm_diagOfElem]
      exact hb_sub_norm.trans (mul_le_mul_of_nonneg_left (sobolevNorm_mono hs hQmI_s) (by norm_num))
    have hP'_norm_α₀ : sobolevNorm B α₀ P' ≤ 1 := by
      rw [sobolevNorm_diagOfElem]
      have h1 : 6 * sobolevNorm B α₀ (Q - idMatrix d) ≤ 6 / (8 * tameC0 d α₀) := by
        have h := mul_le_mul_of_nonneg_left hQ_small (by norm_num : (0 : ℝ) ≤ 6)
        rwa [mul_one_div] at h
      have h2 : 6 / (8 * tameC0 d α₀) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact hb_sub_norm.trans (h1.trans h2)
    have hprod_bd : sobolevNorm B s (mulMatrix (Q - idMatrix d) P') ≤
        (1 + tameK1 d α₀ s) * sobolevNorm B s (Q - idMatrix d) := by
      have htame := sobolevNorm_mulMatrix_le hα₀ hs hQmI_s hP'_s
      have hK0_le : tameK0 d α₀ ≤ tameC0 d α₀ := by
        rw [tameC0_def]; linarith [tameK1_pos hα₀ hα₀_pos]
      have hterm1 : tameK0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) * sobolevNorm B s P' ≤
          sobolevNorm B s (Q - idMatrix d) := by
        have hK0q : tameK0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / 8 := by
          have h1 := mul_le_mul_of_nonneg_left hQ_small (tameK0_pos hα₀).le
          have h2 : tameK0 d α₀ * (1 / (8 * tameC0 d α₀)) ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact h1.trans h2
        calc tameK0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) * sobolevNorm B s P'
            ≤ (1 / 8 : ℝ) * (6 * sobolevNorm B s (Q - idMatrix d)) :=
              mul_le_mul hK0q hP'_norm_s (sobolevNorm_nonneg _ _) (by norm_num)
          _ ≤ sobolevNorm B s (Q - idMatrix d) := by
              linarith [sobolevNorm_nonneg (B := B) s (Q - idMatrix d)]
      have hterm2 : tameK1 d α₀ s * sobolevNorm B s (Q - idMatrix d) * sobolevNorm B α₀ P' ≤
          tameK1 d α₀ s * sobolevNorm B s (Q - idMatrix d) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hP'_norm_α₀
          (mul_nonneg (tameK1_pos hα₀ hs_pos).le (sobolevNorm_nonneg _ _))
      linarith
    rw [hU_decomp]
    have htri1 := sobolevNorm_add_le (hQmI_s.add hP'_s) (memSobolev_mulMatrix hα₀ hs hQmI_s hP'_s)
    have htri2 := sobolevNorm_add_le hQmI_s hP'_s
    linarith
  have hUt_norm : sobolevNorm B s (transposeMatrix U - idMatrix d) =
      sobolevNorm B s (U - idMatrix d) := by
    have heq : transposeMatrix U - idMatrix d = transposeMatrix (U - idMatrix d) := by
      ext i j; simp [eq_comm]
    rw [heq, sobolevNorm_transposeMatrix]
  exact ⟨hU_s, hU_r, hUtU, hUUt, hU_inter, hconj.1, hconj.2, hU_sub, hUt_norm⟩

end UnitaryUpgrade

end Papers.arxiv_2201_07405
end
