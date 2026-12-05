module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2201_13126.TBADressing

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# TBA Dressing Operator and Woodbury Inversion

Formalizes the Thermodynamic Bethe Ansatz (TBA) dressing operator $G = (I + M\hat{y})^{-1}$, its
symmetric Hilbert-space representation via $I + \hat{y}^{1/2} M \hat{y}^{1/2}$ on
$\ell^2(\mathbb{N})$ and the Lax--Milgram theorem, the matrix resolvent $G + GM\hat{y} = I$,
and the symmetry $GM = (GM)^t$ (`arXiv:2201.13126`).

## Main declarations

- `BoxBallSystem.L2Seq`, `BoxBallSystem.dressingBilin`, `BoxBallSystem.dressingL2Equiv`:
  symmetric coercive $\ell^2$ bilinear form for $I + \hat{y}^{1/2} M \hat{y}^{1/2}$ and its
  Lax--Milgram continuous linear equivalence.
- `BoxBallSystem.dressingOp`, `BoxBallSystem.dressingOp_add_kernelM_tsum`,
  `BoxBallSystem.dressingOp_left_inv`: Woodbury dressing operator $o^{\mathrm{dr}} = (I +
  M\hat{y})^{-1} o$ on linearly bounded sequences and two-sided inverse uniqueness.
- `BoxBallSystem.dressingMatrixEntry`, `BoxBallSystem.dressingGM`, `BoxBallSystem.dressingGM_comm`:
  matrix entries $G_{i,k}$, $(GM)_{i,j} = \sum_k G_{i,k} M_{k+1,j+1}$, and symmetry $GM = (GM)^t$.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.2.3 (, , lines 402--428): dressing operator
  $G = (1 + M\hat{y})^{-1}$ and symmetry $GM = (GM)^t$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter Finset
open scoped Topology ENNReal InnerProductSpace

/-! ### 1. Hilbert-Space $\ell^2$ Kernel and Woodbury Dressing Operator -/

/-- The real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ of square-summable sequences. -/
abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma kernelM_nonneg (i k : ℕ) : 0 ≤ kernelM i k := by
  rw [kernelM_def]; positivity

private lemma kernelM_le_two_mul_left (i k : ℕ) :
    kernelM (i + 1) (k + 1) ≤ 2 * ((i : ℝ) + 1) := by
  rw [kernelM_def]
  have h : ((min (i + 1) (k + 1) : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by
    exact_mod_cast min_le_left (i + 1) (k + 1)
  linarith

private lemma kernelM_le_two_mul_right (i k : ℕ) :
    kernelM (i + 1) (k + 1) ≤ 2 * ((k : ℝ) + 1) := by
  rw [kernelM_comm]; exact kernelM_le_two_mul_left k i

private lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memL2_of_summable_sq {f : ℕ → ℝ} (hf : Summable fun k : ℕ ↦ f k ^ 2) :
    Memℓp f 2 := by
  refine (memℓp_gen_iff two_toReal_pos).2 ?_
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using hf

private lemma holderConj_two_two :
    Real.HolderConjugate (2 : ℝ≥0∞).toReal (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]; norm_num

private noncomputable def weightL2 (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) : L2Seq :=
  ⟨fun k : ℕ ↦ ((k : ℝ) + 1) * Real.sqrt (y k), memL2_of_summable_sq <|
    hy_sum.congr fun k ↦ by rw [mul_pow, Real.sq_sqrt (hy0 k)]⟩

private lemma summable_succ_mul_sqrt_mul {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u : L2Seq) :
    Summable (fun i : ℕ ↦ ((i : ℝ) + 1) * Real.sqrt (y i) * |u i|) ∧
      ∑' i : ℕ, ((i : ℝ) + 1) * Real.sqrt (y i) * |u i| ≤ ‖weightL2 y hy0 hy_sum‖ * ‖u‖ := by
  have hcs := lp.tsum_mul_le_mul_norm holderConj_two_two (weightL2 y hy0 hy_sum) u
  have hcongr : (fun i : ℕ ↦ ‖weightL2 y hy0 hy_sum i‖ * ‖u i‖) =
      fun i : ℕ ↦ ((i : ℝ) + 1) * Real.sqrt (y i) * |u i| := by
    ext i
    have h0 : 0 ≤ ((i : ℝ) + 1) * Real.sqrt (y i) :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    simp only [weightL2, Real.norm_eq_abs, abs_of_nonneg h0]
  rwa [hcongr] at hcs

private lemma summable_sqrt_mul {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u : L2Seq) :
    Summable fun i : ℕ ↦ Real.sqrt (y i) * u i := by
  refine .of_norm_bounded (summable_succ_mul_sqrt_mul hy0 hy_sum u).1 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
  exact (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) h1).trans_eq
    (mul_assoc _ _ _).symm

private lemma summable_tailSqrt_piece {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u : L2Seq) (m : ℕ) :
    Summable fun i : ℕ ↦ if m ≤ i then Real.sqrt (y i) * u i else 0 := by
  refine .of_norm_bounded (summable_sqrt_mul hy0 hy_sum u).abs fun i ↦ ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [norm_zero]; exact abs_nonneg _

private lemma summable_tailSqrtSum {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u : L2Seq) :
    Summable (fun m ↦ |∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0|) ∧
      ∑' m, |∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0| ≤
        ‖weightL2 y hy0 hy_sum‖ * ‖u‖ := by
  have h1 := summable_succ_mul_sqrt_mul hy0 hy_sum u
  have hbound : ∀ N, ∑ m ∈ Finset.range N,
      |∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0| ≤ ‖weightL2 y hy0 hy_sum‖ * ‖u‖ := by
    intro N
    have hstep1 : ∑ m ∈ Finset.range N, |∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0| ≤
        ∑ m ∈ Finset.range N, ∑' i, (if m ≤ i then Real.sqrt (y i) * |u i| else 0) := by
      refine Finset.sum_le_sum fun m _ ↦ (norm_tsum_le_tsum_norm
        (summable_tailSqrt_piece hy0 hy_sum u m).norm).trans_eq (tsum_congr fun i ↦ ?_)
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      · simp
    have hpiece : ∀ m ∈ Finset.range N,
        Summable fun i : ℕ ↦ if m ≤ i then Real.sqrt (y i) * |u i| else 0 := fun m _ ↦
      Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) (fun i ↦ by
        split_ifs
        · have h1i : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) h1i
        · positivity) h1.1
    have hsum_s := (hasSum_sum fun m hm ↦ (hpiece m hm).hasSum).summable
    refine hstep1.trans ((Summable.tsum_finsetSum hpiece).symm ▸ (hsum_s.tsum_le_tsum (fun i ↦ ?_)
      h1.1).trans h1.2)
    have hle : ∑ m ∈ Finset.range N, (if m ≤ i then (1 : ℝ) else 0) ≤ (i : ℝ) + 1 := by
      rw [Finset.sum_boole]
      have hsub : ((Finset.range N).filter (· ≤ i)).card ≤ (Finset.range (i + 1)).card :=
        Finset.card_le_card fun m hm ↦ Finset.mem_range.mpr (by
          simp only [Finset.mem_filter] at hm; omega)
      exact (Nat.cast_le (α := ℝ).mpr hsub).trans_eq (by simp)
    calc
      ∑ m ∈ Finset.range N, (if m ≤ i then Real.sqrt (y i) * |u i| else 0)
          = (∑ m ∈ Finset.range N, (if m ≤ i then (1 : ℝ) else 0)) *
              (Real.sqrt (y i) * |u i|) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
      _ ≤ ((i : ℝ) + 1) * Real.sqrt (y i) * |u i| := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle (by positivity)
  exact ⟨summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hbound,
    Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) hbound⟩

private lemma summable_tailSqrt_mul {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u v : L2Seq) :
    Summable (fun m ↦ (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
        (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)) ∧
      ‖∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
        (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)‖ ≤
        ‖weightL2 y hy0 hy_sum‖ ^ 2 * ‖u‖ * ‖v‖ := by
  have hu := summable_tailSqrtSum hy0 hy_sum u; have hv := summable_tailSqrtSum hy0 hy_sum v
  have hle_m : ∀ m, |∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0| ≤
      ‖weightL2 y hy0 hy_sum‖ * ‖u‖ := fun m ↦ (hu.1.le_tsum m fun _ _ ↦ abs_nonneg _).trans hu.2
  have hnorm_sum : Summable fun m ↦ ‖(∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
      (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hle_m m) (abs_nonneg _))
      (hv.1.mul_left _)
  refine ⟨hnorm_sum.of_norm, (norm_tsum_le_tsum_norm hnorm_sum).trans ?_⟩
  calc
    ∑' m, ‖(∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
        (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)‖
        ≤ ∑' m, (‖weightL2 y hy0 hy_sum‖ * ‖u‖) *
            |∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0| :=
      hnorm_sum.tsum_le_tsum (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hle_m m) (abs_nonneg _))
        (hv.1.mul_left _)
    _ = (‖weightL2 y hy0 hy_sum‖ * ‖u‖) *
          ∑' m, |∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0| := tsum_mul_left
    _ ≤ (‖weightL2 y hy0 hy_sum‖ * ‖u‖) * (‖weightL2 y hy0 hy_sum‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hv.2 (by positivity)
    _ = ‖weightL2 y hy0 hy_sum‖ ^ 2 * ‖u‖ * ‖v‖ := by ring

private lemma tailSqrt_add {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u₁ u₂ : L2Seq) (m : ℕ) :
    (∑' i, if m ≤ i then Real.sqrt (y i) * (u₁ + u₂) i else 0) =
      (∑' i, if m ≤ i then Real.sqrt (y i) * u₁ i else 0) +
        (∑' i, if m ≤ i then Real.sqrt (y i) * u₂ i else 0) := by
  rw [← (summable_tailSqrt_piece hy0 hy_sum u₁ m).tsum_add
    (summable_tailSqrt_piece hy0 hy_sum u₂ m)]
  exact tsum_congr fun i ↦ by simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> ring

private lemma tailSqrt_smul (y : ℕ → ℝ) (c : ℝ) (u : L2Seq) (m : ℕ) :
    (∑' i, if m ≤ i then Real.sqrt (y i) * (c • u) i else 0) =
      c * (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) := by
  rw [← tsum_mul_left]
  exact tsum_congr fun i ↦ by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Symmetric positive semidefinite bounded bilinear form on $\ell^2(\mathbb{N})$ representing
$I + \hat{y}^{1/2} M \hat{y}^{1/2}$ via its rank-sum factorization. -/
noncomputable def dressingBilin (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    L2Seq →L[ℝ] L2Seq →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫_ℝ + 2 * ∑' m : ℕ,
            (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
              (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)
          map_add' := fun v₁ v₂ ↦ by
            have h := ((summable_tailSqrt_mul hy0 hy_sum u v₁).1.tsum_add
              (summable_tailSqrt_mul hy0 hy_sum u v₂).1).symm
            have hcongr : ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
                (∑' k, if m ≤ k then Real.sqrt (y k) * (v₁ + v₂) k else 0) = _ :=
              (tsum_congr fun m ↦ by rw [tailSqrt_add hy0 hy_sum v₁ v₂ m, mul_add]).trans h.symm
            rw [inner_add_right, hcongr]; ring
          map_smul' := fun c v ↦ by
            have hcongr : ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
                (∑' k, if m ≤ k then Real.sqrt (y k) * (c • v) k else 0) =
                c * ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
                  (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0) :=
              (tsum_congr fun m ↦ by rw [tailSqrt_smul, mul_left_comm]).trans tsum_mul_left
            rw [inner_smul_right, hcongr, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have h := ((summable_tailSqrt_mul hy0 hy_sum u₁ v).1.tsum_add
          (summable_tailSqrt_mul hy0 hy_sum u₂ v).1).symm
        have hcongr : ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * (u₁ + u₂) i else 0) *
            (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0) = _ :=
          (tsum_congr fun m ↦ by rw [tailSqrt_add hy0 hy_sum u₁ u₂ m, add_mul]).trans h.symm
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left, hcongr]
        ring
      map_smul' := fun c u ↦ by
        ext v
        have hcongr : ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * (c • u) i else 0) *
            (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0) =
            c * ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
              (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0) :=
          (tsum_congr fun m ↦ by rw [tailSqrt_smul, mul_assoc]).trans tsum_mul_left
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, inner_smul_left, starRingEnd_apply, star_trivial, hcongr]; ring }
    (1 + 2 * ‖weightL2 y hy0 hy_sum‖ ^ 2)
    (fun u v ↦ by
      have h1 := norm_inner_le_norm (𝕜 := ℝ) u v
      have h2 := (summable_tailSqrt_mul hy0 hy_sum u v).2
      change ‖⟪u, v⟫_ℝ + 2 * ∑' m : ℕ,
          (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
            (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)‖ ≤ _
      have hnorm : ‖⟪u, v⟫_ℝ + 2 * ∑' m : ℕ,
          (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
            (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)‖ ≤
          ‖⟪u, v⟫_ℝ‖ + 2 * ‖∑' m : ℕ,
            (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
              (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)‖ := by
        simpa [norm_mul, Real.norm_ofNat] using norm_add_le (⟪u, v⟫_ℝ)
          (2 * ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
            (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0))
      linarith)

/-- Definitional equality for `BoxBallSystem.dressingBilin`. -/
lemma dressingBilin_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u v : L2Seq) :
    dressingBilin y hy0 hy_sum u v = ⟪u, v⟫_ℝ + 2 * ∑' m : ℕ,
      (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
        (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0) := by rfl

private lemma tsum_ite_min_le_one (i k : ℕ) :
    (∑' m : ℕ, if m ≤ i ∧ m ≤ k then (1 : ℝ) else 0) = (min (i + 1) (k + 1) : ℕ) := by
  rw [tsum_eq_sum (s := Finset.range (min i k + 1)) fun m hm ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.2 (by omega)) hm]
  rw [Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun h ↦
    absurd (by have := Finset.mem_range.1 hm; omega) h, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, show min i k + 1 = min (i + 1) (k + 1) by omega]

private lemma summable_kernelM_sqrt_prod {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u v : L2Seq) :
    Summable fun p : ℕ × ℕ ↦
      kernelM (p.1 + 1) (p.2 + 1) * Real.sqrt (y p.1) * Real.sqrt (y p.2) * u p.1 * v p.2 := by
  have hu := (summable_succ_mul_sqrt_mul hy0 hy_sum u).1
  have hv := (summable_succ_mul_sqrt_mul hy0 hy_sum v).1
  refine .of_norm_bounded ((hu.mul_left 2).mul_of_nonneg hv
    (fun i : ℕ ↦ by positivity) (fun k : ℕ ↦ by positivity)) fun p ↦ ?_
  have hm : (min (p.1 + 1) (p.2 + 1) : ℝ) ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) :=
    (show (min (p.1 + 1) (p.2 + 1) : ℝ) ≤ (p.1 : ℝ) + 1 by exact_mod_cast min_le_left _ _).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hk0 := kernelM_nonneg (p.1 + 1) (p.2 + 1)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk0,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), kernelM_def]
  push_cast
  calc
    2 * (min ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1)) * Real.sqrt (y p.1) * Real.sqrt (y p.2) *
        |u p.1| * |v p.2|
        = 2 * (min ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1)) *
            (Real.sqrt (y p.1) * |u p.1| * (Real.sqrt (y p.2) * |v p.2|)) := by ring
    _ ≤ 2 * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) *
          (Real.sqrt (y p.1) * |u p.1| * (Real.sqrt (y p.2) * |v p.2|)) := by gcongr
    _ = 2 * (((p.1 : ℝ) + 1) * Real.sqrt (y p.1) * |u p.1|) *
          (((p.2 : ℝ) + 1) * Real.sqrt (y p.2) * |v p.2|) := by ring

/-- Double-sum representation of `dressingBilin` via the collision shift kernel `kernelM`. -/
theorem dressingBilin_eq_tsum_kernelM (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u v : L2Seq) :
    dressingBilin y hy0 hy_sum u v = ⟪u, v⟫_ℝ + ∑' i, ∑' k,
      kernelM (i + 1) (k + 1) * Real.sqrt (y i) * Real.sqrt (y k) * u i * v k := by
  rw [dressingBilin_def]; congr 1
  let T : ℕ → ℕ × ℕ → ℝ := fun m p ↦
    if m ≤ p.1 ∧ m ≤ p.2 then Real.sqrt (y p.1) * u p.1 * (Real.sqrt (y p.2) * v p.2) else 0
  have hT_col : ∀ p : ℕ × ℕ, Summable fun m ↦ T m p := fun p ↦
    summable_of_ne_finset_zero (s := Finset.range (min p.1 p.2 + 1)) fun m hm ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.2 (by omega)) hm
  have hT_row : ∀ m : ℕ, Summable (T m) := fun m ↦
    (summable_mul_of_summable_norm (summable_tailSqrt_piece hy0 hy_sum u m).norm
      (summable_tailSqrt_piece hy0 hy_sum v m).norm).congr fun p ↦ by
        simp only [T]; split_ifs with h1 h2 h2 <;> simp_all
  have hT_tsum : ∀ p : ℕ × ℕ, (∑' m : ℕ, T m p) =
      ((min (p.1 + 1) (p.2 + 1) : ℕ) : ℝ) *
        (Real.sqrt (y p.1) * u p.1 * (Real.sqrt (y p.2) * v p.2)) := fun p ↦ by
    rw [← tsum_ite_min_le_one p.1 p.2, ← tsum_mul_right]
    exact tsum_congr fun m ↦ by simp only [T]; split_ifs <;> simp
  have hT_abs : Summable fun q : (ℕ × ℕ) × ℕ ↦ ‖T q.2 q.1‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun p ↦ (hT_col p).norm, ?_⟩
    refine (((summable_kernelM_sqrt_prod hy0 hy_sum u v).norm).mul_left (1 / 2)).congr fun p ↦ ?_
    have hnorm : (∑' m, ‖T m p‖) = ((min (p.1 + 1) (p.2 + 1) : ℕ) : ℝ) *
        |Real.sqrt (y p.1) * u p.1 * (Real.sqrt (y p.2) * v p.2)| := by
      rw [← tsum_ite_min_le_one p.1 p.2, ← tsum_mul_right]
      exact tsum_congr fun m ↦ by simp only [T, Real.norm_eq_abs]; split_ifs <;> simp
    rw [hnorm, kernelM_def, Real.norm_eq_abs, show 2 * ((min (p.1 + 1) (p.2 + 1) : ℕ) : ℝ) *
        Real.sqrt (y p.1) * Real.sqrt (y p.2) * u p.1 * v p.2 =
        (2 * ((min (p.1 + 1) (p.2 + 1) : ℕ) : ℝ)) *
          (Real.sqrt (y p.1) * u p.1 * (Real.sqrt (y p.2) * v p.2)) by ring,
      abs_mul, abs_of_nonneg (by positivity)]; ring
  have hT_unc : Summable (Function.uncurry T) :=
    (Equiv.prodComm (ℕ × ℕ) ℕ).summable_iff.1 hT_abs.of_norm
  calc
    2 * ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
        (∑' k, if m ≤ k then Real.sqrt (y k) * v k else 0)
        = 2 * ∑' m : ℕ, ∑' p : ℕ × ℕ, T m p := by
      congr 1; refine tsum_congr fun m ↦ ?_
      rw [tsum_mul_tsum_of_summable_norm (summable_tailSqrt_piece hy0 hy_sum u m).norm
        (summable_tailSqrt_piece hy0 hy_sum v m).norm]
      exact tsum_congr fun p ↦ by simp only [T]; split_ifs <;> simp_all
    _ = ∑' p : ℕ × ℕ, 2 * ∑' m : ℕ, T m p := by
      rw [← hT_unc.tsum_comm' hT_row hT_col, tsum_mul_left]
    _ = ∑' p : ℕ × ℕ, kernelM (p.1 + 1) (p.2 + 1) * Real.sqrt (y p.1) *
        Real.sqrt (y p.2) * u p.1 * v p.2 :=
      tsum_congr fun p ↦ by rw [hT_tsum p, kernelM_def]; ring
    _ = _ := (summable_kernelM_sqrt_prod hy0 hy_sum u v).tsum_prod

/-- Symmetry `dressingBilin u v = dressingBilin v u` of the $\ell^2$ dressing bilinear form. -/
theorem dressingBilin_comm (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u v : L2Seq) :
    dressingBilin y hy0 hy_sum u v = dressingBilin y hy0 hy_sum v u := by
  rw [dressingBilin_def, dressingBilin_def, real_inner_comm u v]
  congr 2; exact tsum_congr fun m ↦ mul_comm _ _

/-- Diagonal lower bound `‖u‖ ^ 2 ≤ dressingBilin u u`. -/
theorem dressingBilin_self_ge_norm_sq (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u : L2Seq) :
    ‖u‖ ^ 2 ≤ dressingBilin y hy0 hy_sum u u := by
  rw [dressingBilin_def, real_inner_self_eq_norm_sq u]
  have hts : 0 ≤ ∑' m : ℕ, (∑' i, if m ≤ i then Real.sqrt (y i) * u i else 0) *
      (∑' k, if m ≤ k then Real.sqrt (y k) * u k else 0) :=
    tsum_nonneg fun m ↦ mul_self_nonneg _
  linarith [hts]

/-- Coercivity of `dressingBilin` with constant $1$. -/
theorem dressingBilin_isCoercive (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    IsCoercive (dressingBilin y hy0 hy_sum) :=
  ⟨1, zero_lt_one, fun u ↦ by
    simpa only [one_mul, ← sq] using dressingBilin_self_ge_norm_sq y hy0 hy_sum u⟩

/-- Lax--Milgram continuous linear equivalence on $\ell^2(\mathbb{N})$ associated with
$I + \hat{y}^{1/2} M \hat{y}^{1/2}$. -/
noncomputable def dressingL2Equiv (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) : L2Seq ≃L[ℝ] L2Seq :=
  (dressingBilin_isCoercive y hy0 hy_sum).continuousLinearEquivOfBilin

/-- Definitional equality for `BoxBallSystem.dressingL2Equiv`. -/
lemma dressingL2Equiv_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    dressingL2Equiv y hy0 hy_sum =
      (dressingBilin_isCoercive y hy0 hy_sum).continuousLinearEquivOfBilin := by rfl

/-- Inner product characterization of `dressingL2Equiv`. -/
theorem inner_dressingL2Equiv (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (u v : L2Seq) :
    ⟪dressingL2Equiv y hy0 hy_sum u, v⟫_ℝ = dressingBilin y hy0 hy_sum u v :=
  (dressingBilin_isCoercive y hy0 hy_sum).continuousLinearEquivOfBilin_apply u v

/-- Self-adjointness of `(dressingL2Equiv y hy0 hy_sum).symm` on $\ell^2(\mathbb{N})$. -/
theorem inner_dressingL2Equiv_symm_comm (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (a b : L2Seq) :
    ⟪(dressingL2Equiv y hy0 hy_sum).symm a, b⟫_ℝ =
      ⟪a, (dressingL2Equiv y hy0 hy_sum).symm b⟫_ℝ := by
  set u := (dressingL2Equiv y hy0 hy_sum).symm a
  set v := (dressingL2Equiv y hy0 hy_sum).symm b
  calc
    ⟪u, b⟫_ℝ = ⟪u, dressingL2Equiv y hy0 hy_sum v⟫_ℝ := by simp [v]
    _ = ⟪dressingL2Equiv y hy0 hy_sum v, u⟫_ℝ := real_inner_comm _ _
    _ = dressingBilin y hy0 hy_sum v u := inner_dressingL2Equiv y hy0 hy_sum v u
    _ = dressingBilin y hy0 hy_sum u v := dressingBilin_comm y hy0 hy_sum v u
    _ = ⟪dressingL2Equiv y hy0 hy_sum u, v⟫_ℝ := (inner_dressingL2Equiv y hy0 hy_sum u v).symm
    _ = ⟪a, v⟫_ℝ := by simp [u]

/-- Weighted $\ell^2$ sequence $k \mapsto \sqrt{y_k} o_k$ for a linearly bounded bare vector $o$. -/
noncomputable def dressingRhs (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) : L2Seq :=
  ⟨fun k : ℕ ↦ Real.sqrt (y k) * o k, memL2_of_summable_sq <| by
    rcases ho with ⟨C, hC⟩
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hy_sum.mul_left (C ^ 2))
    have habs : |o k| ≤ |C| * ((k : ℝ) + 1) :=
      (hC k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have hsq : o k ^ 2 ≤ C ^ 2 * ((k : ℝ) + 1) ^ 2 := by
      rw [← sq_abs (o k), ← sq_abs C, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_pow, Real.sq_sqrt (hy0 k)]
    exact (mul_le_mul_of_nonneg_left hsq (hy0 k)).trans_eq (by ring)⟩

/-- Definitional equality for `BoxBallSystem.dressingRhs`. -/
lemma dressingRhs_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (k : ℕ) :
    dressingRhs y hy0 hy_sum o ho k = Real.sqrt (y k) * o k := by rfl

@[simp, grind =] lemma dressingRhs_apply (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (k : ℕ) :
    dressingRhs y hy0 hy_sum o ho k = Real.sqrt (y k) * o k := by rfl

/-- Row vector $k \mapsto M_{i+1,k+1}\sqrt{y_k}$ in $\ell^2(\mathbb{N})$. -/
noncomputable def dressingRowM (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i : ℕ) : L2Seq :=
  ⟨fun k : ℕ ↦ kernelM (i + 1) (k + 1) * Real.sqrt (y k), memL2_of_summable_sq <|
    .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have hsq : kernelM (i + 1) (k + 1) ^ 2 ≤ (2 * ((k : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (kernelM_nonneg _ _) (kernelM_le_two_mul_right i k) 2
      rw [mul_pow, Real.sq_sqrt (hy0 k)]
      exact (mul_le_mul_of_nonneg_right hsq (hy0 k)).trans_eq (by ring)) (hy_sum.mul_left 4)⟩

/-- Definitional equality for `BoxBallSystem.dressingRowM`. -/
lemma dressingRowM_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i k : ℕ) :
    dressingRowM y hy0 hy_sum i k = kernelM (i + 1) (k + 1) * Real.sqrt (y k) := by rfl

@[simp, grind =] lemma dressingRowM_apply (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i k : ℕ) :
    dressingRowM y hy0 hy_sum i k = kernelM (i + 1) (k + 1) * Real.sqrt (y k) := by rfl

/-- Woodbury TBA dressing operator $(I + M\hat{y})^{-1} o$ evaluated at index $i$ (species $i + 1$)
for a linearly bounded bare observable $o$. -/
noncomputable def dressingOp (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) : ℝ :=
  o i - ∑' k, kernelM (i + 1) (k + 1) * Real.sqrt (y k) *
    ((dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho) k)

/-- Definitional equality for `BoxBallSystem.dressingOp`. -/
lemma dressingOp_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp y hy0 hy_sum o ho i = o i - ∑' k, kernelM (i + 1) (k + 1) * Real.sqrt (y k) *
      ((dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho) k) := by rfl

@[simp, grind =] lemma dressingOp_zero (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (ho : ∃ C, ∀ k, |(0 : ℕ → ℝ) k| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp y hy0 hy_sum 0 ho i = 0 := by
  have hrhs : dressingRhs y hy0 hy_sum 0 ho = 0 := by ext k; simp [dressingRhs_apply]
  rw [dressingOp_def, hrhs, map_zero]; simp

private lemma dressingOp_eq_sub_inner (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp y hy0 hy_sum o ho i = o i - ⟪dressingRowM y hy0 hy_sum i,
      (dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho)⟫_ℝ := by
  rw [dressingOp_def, lp.inner_eq_tsum]; congr 1
  exact tsum_congr fun k ↦ by rw [Real.inner_apply, dressingRowM_apply]

private lemma dressingBilin_single_right (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (w : L2Seq) (i : ℕ) :
    dressingBilin y hy0 hy_sum w (lp.single 2 i (1 : ℝ)) =
      w i + Real.sqrt (y i) * ⟪dressingRowM y hy0 hy_sum i, w⟫_ℝ := by
  let e : L2Seq := lp.single 2 i (1 : ℝ)
  change dressingBilin y hy0 hy_sum w e = _
  rw [dressingBilin_eq_tsum_kernelM, lp.inner_single_right, Real.inner_apply, mul_one]
  congr 1
  have hinner : ∀ m : ℕ, (∑' k : ℕ, kernelM (m + 1) (k + 1) * Real.sqrt (y m) *
      Real.sqrt (y k) * w m * e k) =
      Real.sqrt (y i) * (kernelM (i + 1) (m + 1) * Real.sqrt (y m) * w m) := fun m ↦ by
    rw [tsum_eq_single i fun k hk ↦ by simp [e, hk],
      show e i = 1 from lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 i 1,
      mul_one, kernelM_comm (m + 1) (i + 1)]; ring
  simp_rw [hinner, tsum_mul_left, lp.inner_eq_tsum]
  congr 1; exact tsum_congr fun m ↦ by rw [Real.inner_apply, dressingRowM_apply]

/-- Linear growth bound for `dressingOp`. -/
theorem dressingOp_linearly_bounded (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) :
    ∃ C, ∀ i, |dressingOp y hy0 hy_sum o ho i| ≤ C * (i + 1) := by
  rcases ho with ⟨C, hC⟩
  set w := (dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ⟨C, hC⟩)
  have hsqrt := summable_sqrt_mul hy0 hy_sum w
  refine ⟨C + 2 * ∑' k, |Real.sqrt (y k) * w k|, fun i ↦ ?_⟩
  rw [dressingOp_def]
  have hterm : Summable fun k : ℕ ↦ kernelM (i + 1) (k + 1) * Real.sqrt (y k) * w k :=
    .of_norm_bounded (hsqrt.abs.mul_left (2 * ((i : ℝ) + 1))) fun k ↦ by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (kernelM_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (kernelM_le_two_mul_left i k) (abs_nonneg _)
  have hsum_le : |∑' k, kernelM (i + 1) (k + 1) * Real.sqrt (y k) * w k| ≤
      2 * ((i : ℝ) + 1) * ∑' k, |Real.sqrt (y k) * w k| := by
    refine (norm_tsum_le_tsum_norm hterm.norm).trans ((hterm.norm.tsum_le_tsum (fun k ↦ ?_)
      (hsqrt.abs.mul_left _)).trans_eq tsum_mul_left)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (kernelM_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (kernelM_le_two_mul_left i k) (abs_nonneg _)
  calc
    |o i - ∑' k, kernelM (i + 1) (k + 1) * Real.sqrt (y k) * w k|
        ≤ |o i| + |∑' k, kernelM (i + 1) (k + 1) * Real.sqrt (y k) * w k| := abs_sub _ _
    _ ≤ C * ((i : ℝ) + 1) + 2 * ((i : ℝ) + 1) * ∑' k, |Real.sqrt (y k) * w k| :=
      add_le_add (hC i) hsum_le
    _ = (C + 2 * ∑' k, |Real.sqrt (y k) * w k|) * (i + 1) := by ring

private lemma dressingL2Sol_eq_sqrt_mul_dressingOp (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) :
    ((dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho)) i =
      Real.sqrt (y i) * dressingOp y hy0 hy_sum o ho i := by
  set w := (dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho)
  have heq : ⟪dressingL2Equiv y hy0 hy_sum w, lp.single 2 i 1⟫_ℝ =
      ⟪dressingRhs y hy0 hy_sum o ho, lp.single 2 i 1⟫_ℝ := by simp [w]
  rw [inner_dressingL2Equiv, dressingBilin_single_right, lp.inner_single_right, Real.inner_apply,
    mul_one, dressingRhs_apply] at heq
  rw [dressingOp_eq_sub_inner]; linarith

/-- Summability of the kernel series `(I + M ŷ) u` for any linearly bounded sequence `u`. -/
lemma summable_kernelM_mul_linearly_bounded (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (u : ℕ → ℝ) (hu : ∃ C, ∀ k, |u k| ≤ C * (k + 1)) (i : ℕ) :
    Summable fun k : ℕ ↦ kernelM (i + 1) (k + 1) * y k * u k := by
  rcases hu with ⟨C, hC⟩
  refine .of_norm_bounded (hy_sum.mul_left (2 * ((i : ℝ) + 1) * |C|)) fun k ↦ ?_
  have hyk := hy0 k; have hm0 := kernelM_nonneg (i + 1) (k + 1)
  have h1 : |u k| ≤ |C| * ((k : ℝ) + 1) :=
    (hC k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hk1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg hyk]
  calc
    kernelM (i + 1) (k + 1) * y k * |u k|
        ≤ (2 * ((i : ℝ) + 1)) * y k * (|C| * ((k : ℝ) + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (kernelM_le_two_mul_left i k) hyk) h1
        (abs_nonneg _) (by positivity)
    _ ≤ (2 * ((i : ℝ) + 1)) * y k * (|C| * ((k : ℝ) + 1) ^ 2) := by gcongr
    _ = 2 * ((i : ℝ) + 1) * |C| * (((k + 1 : ℝ) ^ 2) * y k) := by ring

/-- Right-inverse identity `(I + M \hat{y}) o^{\mathrm{dr}} = o` for `dressingOp`. -/
theorem dressingOp_add_kernelM_tsum (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp y hy0 hy_sum o ho i +
        ∑' k, kernelM (i + 1) (k + 1) * y k * dressingOp y hy0 hy_sum o ho k = o i := by
  have hdef := dressingOp_def y hy0 hy_sum o ho i
  have hcongr : (∑' k, kernelM (i + 1) (k + 1) * Real.sqrt (y k) *
      ((dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho) k)) =
      ∑' k, kernelM (i + 1) (k + 1) * y k * dressingOp y hy0 hy_sum o ho k :=
    tsum_congr fun k ↦ by
      rw [dressingL2Sol_eq_sqrt_mul_dressingOp, ← mul_assoc, mul_assoc (kernelM (i + 1) (k + 1)),
        Real.mul_self_sqrt (hy0 k)]
  rw [hcongr] at hdef; linarith

/-- Uniqueness (left inverse) of linearly bounded solutions to `(I + M \hat{y}) u = o`. -/
theorem dressingOp_left_inv (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1))
    (u : ℕ → ℝ) (hu : ∃ C, ∀ k, |u k| ≤ C * (k + 1))
    (heq : ∀ i, u i + ∑' k, kernelM (i + 1) (k + 1) * y k * u k = o i) (i : ℕ) :
    u i = dressingOp y hy0 hy_sum o ho i := by
  let w' := dressingRhs y hy0 hy_sum u hu
  have hw' : w' = (dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho) := by
    refine (dressingL2Equiv y hy0 hy_sum).eq_symm_apply.2 ?_
    ext j
    have hj : ⟪dressingL2Equiv y hy0 hy_sum w', lp.single 2 j 1⟫_ℝ =
        ⟪dressingRhs y hy0 hy_sum o ho, lp.single 2 j 1⟫_ℝ := by
      rw [inner_dressingL2Equiv, dressingBilin_single_right, lp.inner_single_right,
        Real.inner_apply, mul_one, dressingRhs_apply, lp.inner_eq_tsum]
      have hts : (∑' k, inner ℝ (dressingRowM y hy0 hy_sum j k) (w' k)) =
          ∑' k, kernelM (j + 1) (k + 1) * y k * u k := tsum_congr fun k ↦ by
        rw [Real.inner_apply, dressingRowM_apply, dressingRhs_apply]
        calc
          kernelM (j + 1) (k + 1) * Real.sqrt (y k) * (Real.sqrt (y k) * u k)
              = kernelM (j + 1) (k + 1) * (Real.sqrt (y k) * Real.sqrt (y k)) * u k := by ring
          _ = kernelM (j + 1) (k + 1) * y k * u k := by rw [Real.mul_self_sqrt (hy0 k)]
      rw [hts, dressingRhs_apply, ← mul_add, heq j]
    simpa [lp.inner_single_right, Real.inner_apply] using hj
  have hterm : (∑' k, kernelM (i + 1) (k + 1) * Real.sqrt (y k) *
      ((dressingL2Equiv y hy0 hy_sum).symm (dressingRhs y hy0 hy_sum o ho) k)) =
      ∑' k, kernelM (i + 1) (k + 1) * y k * u k := by
    rw [← hw']; refine tsum_congr fun k ↦ ?_
    rw [dressingRhs_apply]
    calc
      kernelM (i + 1) (k + 1) * Real.sqrt (y k) * (Real.sqrt (y k) * u k)
          = kernelM (i + 1) (k + 1) * (Real.sqrt (y k) * Real.sqrt (y k)) * u k := by ring
      _ = kernelM (i + 1) (k + 1) * y k * u k := by rw [Real.mul_self_sqrt (hy0 k)]
  rw [dressingOp_def, hterm]; linarith [heq i]

/-- Congruence of `dressingOp` with respect to pointwise equal profiles and observables. -/
theorem dressingOp_congr {y₁ y₂ : ℕ → ℝ} (hy1 : ∀ k, 0 ≤ y₁ k) (hy2 : ∀ k, 0 ≤ y₂ k)
    (hs1 : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y₁ k)
    (hs2 : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y₂ k) (hy_eq : ∀ k, y₁ k = y₂ k)
    {o₁ o₂ : ℕ → ℝ} (ho1 : ∃ C, ∀ k, |o₁ k| ≤ C * (k + 1))
    (ho2 : ∃ C, ∀ k, |o₂ k| ≤ C * (k + 1)) (ho_eq : ∀ k, o₁ k = o₂ k) (i : ℕ) :
    dressingOp y₁ hy1 hs1 o₁ ho1 i = dressingOp y₂ hy2 hs2 o₂ ho2 i := by
  refine dressingOp_left_inv y₂ hy2 hs2 o₂ ho2
    (dressingOp y₁ hy1 hs1 o₁ ho1) (dressingOp_linearly_bounded y₁ hy1 hs1 o₁ ho1) (fun j ↦ ?_) i
  have hts : (∑' k, kernelM (j + 1) (k + 1) * y₂ k * dressingOp y₁ hy1 hs1 o₁ ho1 k) =
      ∑' k, kernelM (j + 1) (k + 1) * y₁ k * dressingOp y₁ hy1 hs1 o₁ ho1 k :=
    tsum_congr fun k ↦ by rw [hy_eq k]
  rw [hts, ← ho_eq j]
  exact dressingOp_add_kernelM_tsum y₁ hy1 hs1 o₁ ho1 j

/-- Additivity of `dressingOp` in the bare observable. -/
theorem dressingOp_add (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o₁ o₂ : ℕ → ℝ) (ho1 : ∃ C, ∀ k, |o₁ k| ≤ C * (k + 1))
    (ho2 : ∃ C, ∀ k, |o₂ k| ≤ C * (k + 1))
    (ho12 : ∃ C, ∀ k, |o₁ k + o₂ k| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp y hy0 hy_sum (fun k ↦ o₁ k + o₂ k) ho12 i =
      dressingOp y hy0 hy_sum o₁ ho1 i + dressingOp y hy0 hy_sum o₂ ho2 i := by
  symm
  rcases dressingOp_linearly_bounded y hy0 hy_sum o₁ ho1 with ⟨C₁, hC₁⟩
  rcases dressingOp_linearly_bounded y hy0 hy_sum o₂ ho2 with ⟨C₂, hC₂⟩
  refine dressingOp_left_inv y hy0 hy_sum (fun k ↦ o₁ k + o₂ k) ho12
    (fun k ↦ dressingOp y hy0 hy_sum o₁ ho1 k + dressingOp y hy0 hy_sum o₂ ho2 k)
    ⟨C₁ + C₂, fun k ↦ (abs_add_le _ _).trans (by linarith [hC₁ k, hC₂ k])⟩ (fun j ↦ ?_) i
  have hs1 := summable_kernelM_mul_linearly_bounded y hy0 hy_sum _ ⟨C₁, hC₁⟩ j
  have hs2 := summable_kernelM_mul_linearly_bounded y hy0 hy_sum _ ⟨C₂, hC₂⟩ j
  have hsum : (∑' k, kernelM (j + 1) (k + 1) * y k *
      (dressingOp y hy0 hy_sum o₁ ho1 k + dressingOp y hy0 hy_sum o₂ ho2 k)) =
      (∑' k, kernelM (j + 1) (k + 1) * y k * dressingOp y hy0 hy_sum o₁ ho1 k) +
        (∑' k, kernelM (j + 1) (k + 1) * y k * dressingOp y hy0 hy_sum o₂ ho2 k) :=
    (tsum_congr fun k ↦ by ring).trans (hs1.tsum_add hs2)
  rw [hsum]
  linarith [dressingOp_add_kernelM_tsum y hy0 hy_sum o₁ ho1 j,
    dressingOp_add_kernelM_tsum y hy0 hy_sum o₂ ho2 j]

/-- Scalar homogeneity of `dressingOp` in the bare observable. -/
theorem dressingOp_const_mul (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (c : ℝ)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1))
    (hco : ∃ C, ∀ k, |c * o k| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp y hy0 hy_sum (fun k ↦ c * o k) hco i = c * dressingOp y hy0 hy_sum o ho i := by
  symm
  rcases dressingOp_linearly_bounded y hy0 hy_sum o ho with ⟨C, hC⟩
  refine dressingOp_left_inv y hy0 hy_sum (fun k ↦ c * o k) hco
    (fun k ↦ c * dressingOp y hy0 hy_sum o ho k)
    ⟨|c| * C, fun k ↦ by
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg c)⟩
    (fun j ↦ ?_) i
  rw [show (∑' k, kernelM (j + 1) (k + 1) * y k * (c * dressingOp y hy0 hy_sum o ho k)) =
      c * ∑' k, kernelM (j + 1) (k + 1) * y k * dressingOp y hy0 hy_sum o ho k from
    (tsum_congr fun k ↦ by ring).trans tsum_mul_left, ← mul_add,
    dressingOp_add_kernelM_tsum y hy0 hy_sum o ho j]

/-- Matrix element $G_{i,k} = ((I + M\hat{y})^{-1})_{i+1,k+1}$ of the dressing operator. -/
noncomputable def dressingMatrixEntry (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i k : ℕ) : ℝ :=
  dressingOp y hy0 hy_sum (fun j ↦ if j = k then 1 else 0)
    ⟨1, fun j ↦ by split_ifs <;> simp; linarith⟩ i

/-- Definitional equality for `BoxBallSystem.dressingMatrixEntry`. -/
lemma dressingMatrixEntry_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i k : ℕ) :
    dressingMatrixEntry y hy0 hy_sum i k =
      dressingOp y hy0 hy_sum (fun j ↦ if j = k then 1 else 0)
        ⟨1, fun j ↦ by split_ifs <;> simp; linarith⟩ i := by rfl

/-- Explicit Woodbury formula $G_{i,k} = \delta_{i,k} - \sqrt{y_k} ((I+K)^{-1} M_{i,\cdot})_k$. -/
theorem dressingMatrixEntry_eq_delta_sub (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i k : ℕ) :
    dressingMatrixEntry y hy0 hy_sum i k = (if i = k then 1 else 0) -
      Real.sqrt (y k) * ((dressingL2Equiv y hy0 hy_sum).symm (dressingRowM y hy0 hy_sum i) k) := by
  let hej : ∃ C, ∀ j : ℕ, |if j = k then (1 : ℝ) else 0| ≤ C * (j + 1) :=
    ⟨1, fun j ↦ by split_ifs <;> simp; linarith⟩
  rw [dressingMatrixEntry_def, dressingOp_eq_sub_inner]
  have hrhs : dressingRhs y hy0 hy_sum (fun j ↦ if j = k then 1 else 0) hej =
      Real.sqrt (y k) • (lp.single 2 k (1 : ℝ) : L2Seq) := by
    ext j; simp only [dressingRhs_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [hrhs, map_smul, inner_smul_right, ← inner_dressingL2Equiv_symm_comm,
    lp.inner_single_right, Real.inner_apply, mul_one]

/-- Infinite-sum representation $(G o)_i = \sum_k G_{i,k} o_k$ for linearly bounded $o$. -/
theorem hasSum_dressingMatrixEntry_mul (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) :
    HasSum (fun k ↦ dressingMatrixEntry y hy0 hy_sum i k * o k)
      (dressingOp y hy0 hy_sum o ho i) := by
  let psi := (dressingL2Equiv y hy0 hy_sum).symm (dressingRowM y hy0 hy_sum i)
  have h1 : HasSum (fun k ↦ if k = i then o i else 0) (o i) := hasSum_ite_eq i (o i)
  have h2 : HasSum (fun k ↦ psi k * (Real.sqrt (y k) * o k))
      ⟪psi, dressingRhs y hy0 hy_sum o ho⟫_ℝ := by
    simpa [Real.inner_apply, dressingRhs_apply, mul_comm] using
      lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) psi (dressingRhs y hy0 hy_sum o ho)
  rw [dressingOp_eq_sub_inner, ← inner_dressingL2Equiv_symm_comm y hy0 hy_sum _ _]
  refine (h1.sub h2).congr_fun fun k ↦ ?_
  rw [dressingMatrixEntry_eq_delta_sub]
  by_cases hik : i = k
  · subst hik; simp [psi]; ring
  · simp [hik, Ne.symm hik, psi]; ring

/-- Series identity $\sum_k G_{i,k} o_k = (G o)_i$ for linearly bounded $o$. -/
theorem tsum_dressingMatrixEntry_mul (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) :
    ∑' k, dressingMatrixEntry y hy0 hy_sum i k * o k = dressingOp y hy0 hy_sum o ho i :=
  (hasSum_dressingMatrixEntry_mul y hy0 hy_sum o ho i).tsum_eq

/-- Matrix product $(GM)_{i,j} = \sum_k G_{i,k} M_{k+1,j+1}$. -/
noncomputable def dressingGM (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) : ℝ :=
  ∑' k, dressingMatrixEntry y hy0 hy_sum i k * kernelM (k + 1) (j + 1)

/-- Definitional equality for `BoxBallSystem.dressingGM`. -/
lemma dressingGM_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    dressingGM y hy0 hy_sum i j =
      ∑' k, dressingMatrixEntry y hy0 hy_sum i k * kernelM (k + 1) (j + 1) := by rfl

/-- Linear growth bound for $k \mapsto M_{k+1, j+1}$. -/
lemma linearly_bounded_kernelM (j : ℕ) :
    ∃ C, ∀ k, |kernelM (k + 1) (j + 1)| ≤ C * (k + 1) :=
  ⟨2 * ((j : ℝ) + 1), fun k ↦ by
    rw [abs_of_nonneg (kernelM_nonneg _ _)]
    exact (kernelM_le_two_mul_right k j).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))⟩

/-- Linear growth bound for $k \mapsto \kappa^{(l)}_{k+1}$. -/
lemma linearly_bounded_kappaBare (l : ℕ) :
    ∃ C, ∀ k, |kappaBare l (k + 1)| ≤ C * (k + 1) :=
  ⟨1, fun k ↦ by
    rw [kappaBare_def, abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast min_le_left (k + 1) l⟩

/-- Linear growth bound for $k \mapsto \kappa^{(\infty)}_{k+1}$. -/
lemma linearly_bounded_kappaInf : ∃ C, ∀ k, |kappaInf (k + 1)| ≤ C * (k + 1) :=
  ⟨1, fun k ↦ by rw [kappaInf_def, abs_of_nonneg (by positivity)]; push_cast; linarith⟩

/-- Identification of $(GM)_{i,j}$ with the dressing operator applied to $M_{\cdot+1, j+1}$. -/
theorem dressingGM_eq_dressingOp (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ)
    (ho : ∃ C, ∀ k, |kernelM (k + 1) (j + 1)| ≤ C * (k + 1)) :
    dressingGM y hy0 hy_sum i j =
      dressingOp y hy0 hy_sum (fun k ↦ kernelM (k + 1) (j + 1)) ho i :=
  tsum_dressingMatrixEntry_mul y hy0 hy_sum (fun k ↦ kernelM (k + 1) (j + 1)) ho i

/-- Resolvent identity $G_{i,j} + (GM)_{i,j} y_j = \delta_{i,j}$ ($G + GM\hat{y} = \mathrm{Id}$). -/
theorem dressingMatrixEntry_add_dressingGM_mul (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    dressingMatrixEntry y hy0 hy_sum i j + dressingGM y hy0 hy_sum i j * y j =
      if i = j then 1 else 0 := by
  have hej_le : ∀ k : ℕ, |if k = j then (1 : ℝ) else 0| ≤ 1 * (k + 1) := fun k ↦ by
    split_ifs <;> simp; linarith
  have hej : ∃ C, ∀ k, |(if k = j then (1 : ℝ) else 0)| ≤ C * (k + 1) := ⟨1, hej_le⟩
  rcases linearly_bounded_kernelM j with ⟨Cm, hCm⟩
  have hcm_le : ∀ k : ℕ, |y j * kernelM (k + 1) (j + 1)| ≤ (|y j| * Cm) * (k + 1) := fun k ↦ by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hCm k) (abs_nonneg _)
  have hcm : ∃ C, ∀ k, |y j * kernelM (k + 1) (j + 1)| ≤ C * (k + 1) := ⟨|y j| * Cm, hcm_le⟩
  have hsum : ∃ C, ∀ k, |(if k = j then 1 else 0) + y j * kernelM (k + 1) (j + 1)| ≤
      C * (k + 1) :=
    ⟨1 + |y j| * Cm, fun k ↦ (abs_add_le _ _).trans (by linarith [hej_le k, hcm_le k])⟩
  have hid := dressingOp_left_inv y hy0 hy_sum _ hsum (fun k ↦ if k = j then 1 else 0) hej
    (fun a ↦ by
      rw [tsum_eq_single j fun k hk ↦ by simp [hk]]
      by_cases haj : a = j <;> simp [haj, mul_comm]) i
  rw [dressingGM_eq_dressingOp y hy0 hy_sum i j ⟨Cm, hCm⟩, dressingMatrixEntry_def,
    mul_comm _ (y j), ← dressingOp_const_mul y hy0 hy_sum (y j) _ ⟨Cm, hCm⟩ hcm i,
    ← dressingOp_add y hy0 hy_sum _ _ hej hcm hsum i, ← hid]

/-- Symmetry $(GM)_{i,j} = (GM)_{j,i}$ (`eq:GM_sym`). -/
theorem dressingGM_comm (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    dressingGM y hy0 hy_sum i j = dressingGM y hy0 hy_sum j i := by
  have hj := linearly_bounded_kernelM j; have hi := linearly_bounded_kernelM i
  rw [dressingGM_eq_dressingOp y hy0 hy_sum i j hj,
    dressingGM_eq_dressingOp y hy0 hy_sum j i hi,
    dressingOp_eq_sub_inner, dressingOp_eq_sub_inner]
  have hrow_j : dressingRhs y hy0 hy_sum (fun k ↦ kernelM (k + 1) (j + 1)) hj =
      dressingRowM y hy0 hy_sum j := by
    ext k; simp only [dressingRhs_apply, dressingRowM_apply]; rw [kernelM_comm, mul_comm]
  have hrow_i : dressingRhs y hy0 hy_sum (fun k ↦ kernelM (k + 1) (i + 1)) hi =
      dressingRowM y hy0 hy_sum i := by
    ext k; simp only [dressingRhs_apply, dressingRowM_apply]; rw [kernelM_comm, mul_comm]
  rw [hrow_j, hrow_i, kernelM_comm (i + 1) (j + 1), ← inner_dressingL2Equiv_symm_comm,
    real_inner_comm ((dressingL2Equiv y hy0 hy_sum).symm (dressingRowM y hy0 hy_sum i))]


end BoxBallSystem

end Papers.arxiv_2201_13126
