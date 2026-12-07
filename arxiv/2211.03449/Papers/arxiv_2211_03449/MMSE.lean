module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ali Bereyhi, Saba
   Asaad, Ralf R. Mueller, "How to Coordinate Edge Devices for Over-the-Air Federated
   Learning?", arXiv:2211.03449 (v2), https://arxiv.org/abs/2211.03449. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03449.Defs

/-!
# MMSE Coordination for Over-the-Air Federated Learning

Existence, structural optimality properties, and subset-induced closed-form representation of
MMSE coordination for multi-antenna over-the-air federated learning.

## Main results

* `Papers.«arxiv-2211.03449».exists_isMMSEOptimal`: existence of an MMSE-optimal receiver and
  transmit scaling vector via coercivity and compactness.
* `Papers.«arxiv-2211.03449».lemma1_mmse_nonempty_maxPowerSet`: at least one non-degenerate
  device transmits at maximum power `P` and `m ≠ 0`.
* `Papers.«arxiv-2211.03449».lemma2_mmse_subPower_zf` and
  `Papers.«arxiv-2211.03449».lemma2_mmse_subPower_eq_div`: zero-forcing characterization for
  sub-power devices `ℓ ∉ maxPowerSet P b`.
* `Papers.«arxiv-2211.03449».subsetReceiver_restricted_quad_sub`,
  `Papers.«arxiv-2211.03449».subsetReceiver_isMin_restricted`: optimality of `subsetReceiver`
  for the subset-restricted regularized quadratic objective.
* `Papers.«arxiv-2211.03449».opt_com_eq_subsetReceiver`,
  `Papers.«arxiv-2211.03449».opt_com_span_conjVec`,
  `Papers.«arxiv-2211.03449».mmse_closed_form`: repaired conjugated span theorem (`conjVec`)
  and closed-form MMSE receiver on `maxPowerSet P b`.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v2`),
Section II.C (`MMSE_problem`) and Section III (`lemma1`, `lemma2`, `opt_com`, `eq:mmse_final`).
-/

public section

namespace Papers.arxiv_2211_03449

open Matrix
open scoped ComplexOrder InnerProductSpace

private lemma continuous_finset_sum' {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_bilinearPair {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    Continuous fun m : EuclideanSpace ℂ (Fin N) ↦ bilinearPair m h := by
  simp_rw [bilinearPair_def]
  exact continuous_finset_sum' Finset.univ fun i _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) i).mul continuous_const

private lemma continuous_aggrError {N L : ℕ} (h : Fin L → EuclideanSpace ℂ (Fin N))
    (phi : Fin L → ℂ) (σSq : ℝ) :
    Continuous fun p : EuclideanSpace ℂ (Fin N) × (Fin L → ℂ) ↦
      aggrError h phi σSq p.1 p.2 := by
  simp_rw [aggrError_def]
  refine Continuous.add ?_ (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2))
  refine continuous_finset_sum' Finset.univ fun ℓ _ ↦ ?_
  have h1 : Continuous fun p : EuclideanSpace ℂ (Fin N) × (Fin L → ℂ) ↦
      bilinearPair p.1 (h ℓ) * p.2 ℓ - phi ℓ :=
    (((continuous_bilinearPair (h ℓ)).comp continuous_fst).mul
      ((continuous_apply ℓ).comp continuous_snd)).sub continuous_const
  exact (continuous_norm.comp h1).pow 2

private lemma norm_sq_add_real_smul_complex (z d : ℂ) (t : ℝ) :
    ‖z + (t : ℂ) * d‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * (star z * d).re + t ^ 2 * ‖d‖ ^ 2 := by
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = (star w * w).re := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq w),
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hre : (star z * d + star d * z).re = 2 * (star z * d).re := by
    have hre_eq : (star d * z).re = (star z * d).re := by
      rw [← show star (star z * d) = star d * z by simp [mul_comm]]; simp
    rw [Complex.add_re, hre_eq]; ring
  have hmul : star (z + (t : ℂ) * d) * (z + (t : ℂ) * d) =
      star z * z + (t : ℂ) * (star z * d + star d * z) + ((t ^ 2 : ℝ) : ℂ) * (star d * d) := by
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring
  rw [hnorm (z + (t : ℂ) * d), hnorm z, hnorm d, hmul, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre]; ring

private lemma quadObj_add_real_smul {N L : ℕ} (h : Fin L → EuclideanSpace ℂ (Fin N))
    (phi : Fin L → ℂ) (σSq : ℝ) (S : Finset (Fin L)) (w : S → ℂ)
    (m v : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    (∑ ℓ : S, ‖bilinearPair (m + (t : ℂ) • v) (h ℓ.1) * w ℓ - phi ℓ.1‖ ^ 2 +
        σSq * ‖m + (t : ℂ) • v‖ ^ 2) =
      (∑ ℓ : S, ‖bilinearPair m (h ℓ.1) * w ℓ - phi ℓ.1‖ ^ 2 + σSq * ‖m‖ ^ 2) +
        t * (2 * (∑ ℓ : S, star (bilinearPair m (h ℓ.1) * w ℓ - phi ℓ.1) *
            (bilinearPair v (h ℓ.1) * w ℓ) + (σSq : ℂ) * ⟪m, v⟫_ℂ).re) +
        t ^ 2 * (∑ ℓ : S, ‖bilinearPair v (h ℓ.1) * w ℓ‖ ^ 2 + σSq * ‖v‖ ^ 2) := by
  have hsum : ∀ ℓ : S,
      ‖bilinearPair (m + (t : ℂ) • v) (h ℓ.1) * w ℓ - phi ℓ.1‖ ^ 2 =
        ‖bilinearPair m (h ℓ.1) * w ℓ - phi ℓ.1‖ ^ 2 +
          2 * t * (star (bilinearPair m (h ℓ.1) * w ℓ - phi ℓ.1) *
            (bilinearPair v (h ℓ.1) * w ℓ)).re +
          t ^ 2 * ‖bilinearPair v (h ℓ.1) * w ℓ‖ ^ 2 := fun ℓ ↦ by
    have hlin : bilinearPair (m + (t : ℂ) • v) (h ℓ.1) * w ℓ - phi ℓ.1 =
        (bilinearPair m (h ℓ.1) * w ℓ - phi ℓ.1) +
          (t : ℂ) * (bilinearPair v (h ℓ.1) * w ℓ) := by
      simp only [bilinearPair_add_left, bilinearPair_smul_left]; ring
    rw [hlin, norm_sq_add_real_smul_complex]
  have hm : ‖m + (t : ℂ) • v‖ ^ 2 = ‖m‖ ^ 2 + 2 * t * (⟪m, v⟫_ℂ).re + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp [RCLike.re_to_complex]; ring
  simp_rw [hsum]; rw [hm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

private lemma quadObj_univ_add_real_smul {N L : ℕ} (h : Fin L → EuclideanSpace ℂ (Fin N))
    (phi : Fin L → ℂ) (σSq : ℝ) (w : Fin L → ℂ)
    (m v : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    (∑ ℓ : Fin L, ‖bilinearPair (m + (t : ℂ) • v) (h ℓ) * w ℓ - phi ℓ‖ ^ 2 +
        σSq * ‖m + (t : ℂ) • v‖ ^ 2) =
      (∑ ℓ : Fin L, ‖bilinearPair m (h ℓ) * w ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2) +
        t * (2 * (∑ ℓ : Fin L, star (bilinearPair m (h ℓ) * w ℓ - phi ℓ) *
            (bilinearPair v (h ℓ) * w ℓ) + (σSq : ℂ) * ⟪m, v⟫_ℂ).re) +
        t ^ 2 * (∑ ℓ : Fin L, ‖bilinearPair v (h ℓ) * w ℓ‖ ^ 2 + σSq * ‖v‖ ^ 2) := by
  have hexp := quadObj_add_real_smul h phi σSq Finset.univ (fun ℓ ↦ w ℓ.1) m v t
  rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin L))
        fun ℓ ↦ ‖bilinearPair (m + (t : ℂ) • v) (h ℓ) * w ℓ - phi ℓ‖ ^ 2,
      Finset.sum_coe_sort (Finset.univ : Finset (Fin L))
        fun ℓ ↦ ‖bilinearPair m (h ℓ) * w ℓ - phi ℓ‖ ^ 2,
      Finset.sum_coe_sort (Finset.univ : Finset (Fin L))
        fun ℓ ↦ star (bilinearPair m (h ℓ) * w ℓ - phi ℓ) * (bilinearPair v (h ℓ) * w ℓ),
      Finset.sum_coe_sort (Finset.univ : Finset (Fin L))
        fun ℓ ↦ ‖bilinearPair v (h ℓ) * w ℓ‖ ^ 2] at hexp
  exact hexp

private lemma eq_zero_of_forall_add_mul_sq_nonneg {a q : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * q) : a = 0 := by
  by_contra ha
  have hpos : 0 < |q| + 1 := by positivity
  let t : ℝ := -a / (2 * (|q| + 1))
  have ht := h t
  have ht2 : t ^ 2 * q ≤ t ^ 2 * (|q| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self q]) (sq_nonneg t)
  have hval : t * a + t ^ 2 * (|q| + 1) = -(a ^ 2) / (4 * (|q| + 1)) := by
    dsimp [t]; field_simp [hpos.ne']; ring
  have hneg : -(a ^ 2) / (4 * (|q| + 1)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero ha)) (by positivity)
  linarith

private lemma powerFeasible_update_of_le {L : ℕ} {P : ℝ} {b : Fin L → ℂ} (hb : PowerFeasible P b)
    (hP : 0 ≤ P) (ℓ : Fin L) {z : ℂ} (hz : ‖z‖ ≤ Real.sqrt P) :
    PowerFeasible P (Function.update b ℓ z) := by
  rw [powerFeasible_iff]; intro k
  by_cases hk : k = ℓ
  · subst hk; rw [Function.update_self]
    calc ‖z‖ ^ 2 ≤ (Real.sqrt P) ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hz
      _ = P := Real.sq_sqrt hP
  · rw [Function.update_of_ne hk]; exact powerFeasible_iff.mp hb k

private lemma eq_of_quad_le {N : ℕ} {σSq q c0 c1 : ℝ} (hσ : 0 < σSq) (hq : 0 ≤ q)
    {m m0 : EuclideanSpace ℂ (Fin N)} (h0 : c1 ≤ c0)
    (hid : c1 = c0 + (q + σSq * ‖m - m0‖ ^ 2)) : m = m0 := by
  have hnorm0 : ‖m - m0‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hσ
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (m - m0)]))

/-- Existence of an MMSE-optimal receiver and scaling vector whenever `0 ≤ P` and `0 < σSq`. -/
theorem exists_isMMSEOptimal {N L : ℕ} (h : Fin L → EuclideanSpace ℂ (Fin N))
    (phi : Fin L → ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    ∃ (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ), IsMMSEOptimal h phi P σSq m b := by
  let c0 : ℝ := aggrError h phi σSq 0 0
  have hc0 : 0 ≤ c0 := aggrError_nonneg hσ.le 0 0
  let R : ℝ := Real.sqrt (c0 / σSq)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let Bm : Set (EuclideanSpace ℂ (Fin N)) := Metric.closedBall 0 R
  let Bb : Set (Fin L → ℂ) := Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) (Real.sqrt P)
  have hBb_iff : ∀ b' : Fin L → ℂ, b' ∈ Bb ↔ PowerFeasible P b' := fun b' ↦ by
    simp only [Bb, Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right,
      forall_true_left, powerFeasible_iff]
    refine forall_congr' fun ℓ ↦ ⟨fun hle ↦ ?_, fun hsq ↦ ?_⟩
    · calc ‖b' ℓ‖ ^ 2 ≤ (Real.sqrt P) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (b' ℓ)]) hle
        _ = P := Real.sq_sqrt hP
    · rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
  have hK_comp : IsCompact (Bm ×ˢ Bb) :=
    (isCompact_closedBall 0 R).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) (Real.sqrt P))
  have h0_mem : ((0 : EuclideanSpace ℂ (Fin N)), (fun _ : Fin L ↦ (0 : ℂ))) ∈ Bm ×ˢ Bb := by
    refine ⟨by simp [Bm, hR], (hBb_iff _).mpr ?_⟩
    rw [powerFeasible_iff]; intro _; simpa using hP
  obtain ⟨⟨m, b⟩, hmb_mem, hmin⟩ := hK_comp.exists_isMinOn ⟨_, h0_mem⟩
    (continuous_aggrError h phi σSq).continuousOn
  refine ⟨m, b, ?_⟩
  rw [isMMSEOptimal_iff]
  refine ⟨(hBb_iff b).mp hmb_mem.2, fun m' b' hb' ↦ ?_⟩
  by_cases hm' : ‖m'‖ ≤ R
  · have hm'_mem : (m', b') ∈ Bm ×ˢ Bb := by
      refine ⟨?_, (hBb_iff b').mpr hb'⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hm'
    exact hmin hm'_mem
  · have hsq : R ^ 2 < ‖m'‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg m']) (lt_of_not_ge hm')
    rw [Real.sq_sqrt (div_nonneg hc0 hσ.le), div_lt_iff₀' hσ] at hsq
    have hm_le_c0 : aggrError h phi σSq m b ≤ c0 := hmin h0_mem
    have hσ_le : σSq * ‖m'‖ ^ 2 ≤ aggrError h phi σSq m' b' := by
      rw [aggrError_def]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- Under non-degeneracy `∃ ℓ, phi ℓ ≠ 0 ∧ h ℓ ≠ 0`, any MMSE-optimal solution satisfies
`m ≠ 0` and `(maxPowerSet P b).Nonempty`. -/
theorem lemma1_mmse_nonempty_maxPowerSet {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq)
    (hne : ∃ ℓ : Fin L, phi ℓ ≠ 0 ∧ h ℓ ≠ 0) :
    m ≠ 0 ∧ (maxPowerSet P b).Nonempty := by
  rw [isMMSEOptimal_iff] at hopt
  have hm0 : m ≠ 0 := by
    intro hm
    obtain ⟨ℓ₀, hphi, hh⟩ := hne
    classical
    let b' : Fin L → ℂ := fun ℓ ↦ if ℓ = ℓ₀ then (Real.sqrt P : ℂ) else 0
    have hb' : PowerFeasible P b' := by
      rw [powerFeasible_iff]; intro ℓ; dsimp [b']; split_ifs
      · simp [Real.sq_sqrt hP.le]
      · simpa using hP.le
    have hh2 : 0 < ‖h ℓ₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hh)
    let A : ℝ := ‖h ℓ₀‖ ^ 2 * Real.sqrt P
    have hA : 0 < A := mul_pos hh2 (Real.sqrt_pos.mpr hP)
    let B : ℝ := ‖h ℓ₀‖ ^ 4 * P + σSq * ‖h ℓ₀‖ ^ 2
    have hB : 0 < B := by positivity
    let t : ℝ := A / B
    let m' : EuclideanSpace ℂ (Fin N) := ((t : ℂ) * phi ℓ₀) • conjVec (h ℓ₀)
    have hpair0 : bilinearPair m' (h ℓ₀) * b' ℓ₀ - phi ℓ₀ =
        ((t * A - 1 : ℝ) : ℂ) * phi ℓ₀ := by
      have hb0 : b' ℓ₀ = (Real.sqrt P : ℂ) := by simp [b']
      rw [hb0, bilinearPair_smul_left, bilinearPair_conjVec_self]; push_cast [A]; ring
    have hterm0 : ‖bilinearPair m' (h ℓ₀) * b' ℓ₀ - phi ℓ₀‖ ^ 2 =
        (t * A - 1) ^ 2 * ‖phi ℓ₀‖ ^ 2 := by
      rw [hpair0, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm_m' : ‖m'‖ ^ 2 = t ^ 2 * ‖phi ℓ₀‖ ^ 2 * ‖h ℓ₀‖ ^ 2 := by
      dsimp [m']
      rw [norm_smul, norm_conjVec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs]
    have hsum_b' : ∑ ℓ : Fin L, ‖bilinearPair m' (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 =
        (∑ ℓ ∈ Finset.univ.erase ℓ₀, ‖phi ℓ‖ ^ 2) + (t * A - 1) ^ 2 * ‖phi ℓ₀‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₀), add_comm, hterm0]
      refine congrArg (· + (t * A - 1) ^ 2 * ‖phi ℓ₀‖ ^ 2)
        (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
      simp [b', (Finset.mem_erase.mp hℓ).1]
    have hsum_0 : ∑ ℓ : Fin L, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 =
        (∑ ℓ ∈ Finset.univ.erase ℓ₀, ‖phi ℓ‖ ^ 2) + ‖phi ℓ₀‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₀), add_comm]; simp [hm]
    have hopt_le := hopt.2 m' b' hb'
    rw [aggrError_def, aggrError_def, hsum_b', hsum_0, hm, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, hnorm_m'] at hopt_le
    have hA2 : A ^ 2 = ‖h ℓ₀‖ ^ 4 * P := by
      dsimp [A]; rw [mul_pow, Real.sq_sqrt hP.le]; ring
    have hquad : -2 * A * t + B * t ^ 2 = -(A ^ 2) / B := by
      dsimp [t]; field_simp [hB.ne']; ring
    have hdiff : ((t * A - 1) ^ 2 - 1) * ‖phi ℓ₀‖ ^ 2 +
        σSq * (t ^ 2 * ‖phi ℓ₀‖ ^ 2 * ‖h ℓ₀‖ ^ 2) = ‖phi ℓ₀‖ ^ 2 * (-(A ^ 2) / B) := by
      rw [← hquad]; dsimp [B]; rw [← hA2]; ring
    have hphi2 : 0 < ‖phi ℓ₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hphi)
    have hneg : ‖phi ℓ₀‖ ^ 2 * (-(A ^ 2) / B) < 0 :=
      mul_neg_of_pos_of_neg hphi2
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hA)) hB)
    linarith
  refine ⟨hm0, ?_⟩
  by_contra hne_D
  rw [Finset.not_nonempty_iff_eq_empty] at hne_D
  have hlt_P : ∀ ℓ : Fin L, ‖b ℓ‖ ^ 2 < P := fun ℓ ↦ by
    have hnot : ℓ ∉ maxPowerSet P b := by simp [hne_D]
    rw [mem_maxPowerSet] at hnot
    exact lt_of_le_of_ne (powerFeasible_iff.mp hopt.1 ℓ) hnot
  by_cases hb0 : ∀ ℓ : Fin L, b ℓ = 0
  · have hopt_le := hopt.2 0 b hopt.1
    rw [aggrError_def, aggrError_def] at hopt_le
    have hsum_eq :
        ∑ ℓ : Fin L, ‖bilinearPair 0 (h ℓ) * b ℓ - phi ℓ‖ ^ 2 =
          ∑ ℓ : Fin L, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by simp [hb0 ℓ]
    have hm_pos : 0 < σSq * ‖m‖ ^ 2 :=
      mul_pos hσ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hm0))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hopt_le
    linarith
  · push Not at hb0
    obtain ⟨ℓ₀, hℓ₀⟩ := hb0
    have : Nonempty (Fin L) := ⟨ℓ₀⟩
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ℓ ↦ ‖b ℓ‖ ^ 2
    have hM_pos : 0 < M :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hℓ₀))
        (Finset.le_sup' (fun ℓ ↦ ‖b ℓ‖ ^ 2) (Finset.mem_univ ℓ₀))
    have hM_lt : M < P := (Finset.sup'_lt_iff _).mpr fun ℓ _ ↦ hlt_P ℓ
    let κ : ℝ := Real.sqrt (P / M)
    have hκ_gt : 1 < κ := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hM_pos).mpr hM_lt)
    have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ_gt
    let b' : Fin L → ℂ := fun ℓ ↦ (κ : ℂ) * b ℓ
    let m' : EuclideanSpace ℂ (Fin N) := ((κ⁻¹ : ℝ) : ℂ) • m
    have hb' : PowerFeasible P b' := by
      rw [powerFeasible_iff]; intro ℓ; dsimp [b']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le, mul_pow,
        Real.sq_sqrt (div_pos hP hM_pos).le]
      calc (P / M) * ‖b ℓ‖ ^ 2 ≤ (P / M) * M :=
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ ‖b k‖ ^ 2) (Finset.mem_univ ℓ)) (div_pos hP hM_pos).le
        _ = P := div_mul_cancel₀ P hM_pos.ne'
    have hopt_le := hopt.2 m' b' hb'
    rw [aggrError_def, aggrError_def] at hopt_le
    have hsum_eq :
        ∑ ℓ : Fin L, ‖bilinearPair m' (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 =
          ∑ ℓ : Fin L, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      change ‖bilinearPair (((κ⁻¹ : ℝ) : ℂ) • m) (h ℓ) * ((κ : ℂ) * b ℓ) - phi ℓ‖ ^ 2 = _
      rw [bilinearPair_smul_left]
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
      have hmul : ((κ⁻¹ : ℝ) : ℂ) * bilinearPair m (h ℓ) * ((κ : ℂ) * b ℓ) =
          bilinearPair m (h ℓ) * b ℓ := by push_cast; field_simp [hκc]
      rw [hmul]
    have hκinv_lt : (κ⁻¹) ^ 2 < 1 := by
      have h1 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ_gt
      have h0 : 0 < κ⁻¹ := inv_pos.mpr hκ_pos
      nlinarith
    have hm_pos : 0 < ‖m‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hm0)
    have hnorm_m' : ‖m'‖ ^ 2 < ‖m‖ ^ 2 := by
      change ‖((κ⁻¹ : ℝ) : ℂ) • m‖ ^ 2 < ‖m‖ ^ 2
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le), mul_pow]
      nlinarith
    have hσ_lt : σSq * ‖m'‖ ^ 2 < σSq * ‖m‖ ^ 2 := mul_lt_mul_of_pos_left hnorm_m' hσ
    linarith

private lemma lemma2_mmse_bilinearPair_ne_zero {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ} {ℓ : Fin L}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hℓ : ℓ ∉ maxPowerSet P b)
    (hphi : phi ℓ ≠ 0) (hh : h ℓ ≠ 0) :
    bilinearPair m (h ℓ) ≠ 0 := by
  rw [isMMSEOptimal_iff] at hopt
  intro hzero
  rw [mem_maxPowerSet] at hℓ
  have hltP : ‖b ℓ‖ ^ 2 < P := lt_of_le_of_ne (powerFeasible_iff.mp hopt.1 ℓ) hℓ
  have hP : 0 < P := lt_of_le_of_lt (sq_nonneg _) hltP
  have hlt_sqrt : ‖b ℓ‖ < Real.sqrt P := by
    calc ‖b ℓ‖ = Real.sqrt (‖b ℓ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ < Real.sqrt P := Real.sqrt_lt_sqrt (sq_nonneg _) hltP
  let δ : ℝ := Real.sqrt P - ‖b ℓ‖
  have hδ : 0 < δ := sub_pos.mpr hlt_sqrt
  let C : ℂ := ∑ k ∈ Finset.univ.erase ℓ,
      star (bilinearPair m (h k) * b k - phi k) * bilinearPair (conjVec (h ℓ)) (h k) * b k
  let Z0 : ℂ := C - ((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * b ℓ
  let w : ℂ := if Z0 = 0 then (δ : ℂ) else 0
  let b' : Fin L → ℂ := Function.update b ℓ (b ℓ + w)
  have hb' : PowerFeasible P b' := by
    refine powerFeasible_update_of_le hopt.1 hP.le ℓ ?_
    dsimp [w]; split_ifs
    · calc ‖b ℓ + (δ : ℂ)‖ ≤ ‖b ℓ‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
        _ = ‖b ℓ‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
        _ = Real.sqrt P := by simp [δ]
    · simpa using hlt_sqrt.le
  let Z : ℂ := C - ((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (b ℓ + w)
  have hZ : Z ≠ 0 := by
    dsimp [Z, w]; split_ifs with hZ0
    · have hZeq : C - ((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (b ℓ + (δ : ℂ)) =
          -((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (δ : ℂ) := by
        have hsub : C - ((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (b ℓ + (δ : ℂ)) =
            Z0 - ((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (δ : ℂ) := by dsimp [Z0]; ring
        rw [hsub, hZ0, zero_sub]; ring
      change C - ((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (b ℓ + (δ : ℂ)) ≠ 0
      rw [hZeq]
      refine mul_ne_zero (mul_ne_zero ?_ (star_ne_zero.mpr hphi))
        (Complex.ofReal_ne_zero.mpr hδ.ne')
      simp [hh]
    · simpa [Z0] using hZ0
  let u : ℂ := -star Z
  let v : EuclideanSpace ℂ (Fin N) := u • conjVec (h ℓ)
  have hinner0 : ⟪m, v⟫_ℂ = 0 := by
    dsimp [v]; rw [inner_smul_right]
    have hmc : ⟪m, conjVec (h ℓ)⟫_ℂ = star (bilinearPair m (h ℓ)) := by
      rw [bilinearPair_eq_inner_conjVec_right, ← inner_conj_symm]; rfl
    rw [hmc, hzero, star_zero, mul_zero]
  have hlin_val :
      (∑ k : Fin L, star (bilinearPair m (h k) * b' k - phi k) *
          (bilinearPair v (h k) * b' k) + (σSq : ℂ) * ⟪m, v⟫_ℂ).re =
        -(‖Z‖ ^ 2) := by
    rw [hinner0, mul_zero, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
    have hterm_ℓ : star (bilinearPair m (h ℓ) * b' ℓ - phi ℓ) *
        (bilinearPair v (h ℓ) * b' ℓ) =
        u * (-((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (b ℓ + w)) := by
      have hvℓ : bilinearPair v (h ℓ) = u * ((‖h ℓ‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [v]; rw [bilinearPair_smul_left, bilinearPair_conjVec_self]; push_cast; rfl
      rw [show b' ℓ = b ℓ + w from Function.update_self ℓ _ b, hzero, zero_mul, zero_sub,
        star_neg, hvℓ]; ring
    have hterm_rest :
        ∑ k ∈ Finset.univ.erase ℓ,
          star (bilinearPair m (h k) * b' k - phi k) * (bilinearPair v (h k) * b' k) =
          u * C := by
      dsimp [C]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ ℓ := (Finset.mem_erase.mp hk).1
      have hvk : bilinearPair v (h k) = u * bilinearPair (conjVec (h ℓ)) (h k) := by
        dsimp [v]; rw [bilinearPair_smul_left]
      rw [show b' k = b k from Function.update_of_ne hne _ b, hvk]; ring
    rw [hterm_ℓ, hterm_rest, show u * (-((‖h ℓ‖ ^ 2 : ℝ) : ℂ) * star (phi ℓ) * (b ℓ + w)) +
      u * C = u * Z by dsimp [Z]; ring]
    dsimp [u]
    rw [neg_mul, mul_comm, Complex.neg_re, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have haggr_m : aggrError h phi σSq m b' = aggrError h phi σSq m b := by
    rw [aggrError_def, aggrError_def]
    refine congrArg (· + σSq * ‖m‖ ^ 2) ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
    have h1 : ∑ k ∈ Finset.univ.erase ℓ, ‖bilinearPair m (h k) * b' k - phi k‖ ^ 2 =
        ∑ k ∈ Finset.univ.erase ℓ, ‖bilinearPair m (h k) * b k - phi k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        dsimp [b']; rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    simp [hzero, h1]
  have hfor : ∀ t : ℝ,
      0 ≤ t * (-2 * ‖Z‖ ^ 2) +
        t ^ 2 * (∑ k : Fin L, ‖bilinearPair v (h k) * b' k‖ ^ 2 + σSq * ‖v‖ ^ 2) := by
    intro t
    have hopt_t := hopt.2 (m + (t : ℂ) • v) b' hb'
    rw [aggrError_def, aggrError_def, quadObj_univ_add_real_smul, hlin_val] at hopt_t
    have haggr_m' :
        (∑ k : Fin L, ‖bilinearPair m (h k) * b' k - phi k‖ ^ 2 + σSq * ‖m‖ ^ 2) =
          ∑ k : Fin L, ‖bilinearPair m (h k) * b k - phi k‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
      simpa only [aggrError_def] using haggr_m
    rw [haggr_m'] at hopt_t; linarith
  have hZ0 := eq_zero_of_forall_add_mul_sq_nonneg hfor
  exact hZ (norm_eq_zero.mp (by nlinarith [norm_nonneg Z]))

/-- Zero-forcing identity for sub-power devices in an MMSE-optimal solution. -/
theorem lemma2_mmse_subPower_zf {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ} {ℓ : Fin L}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hℓ : ℓ ∉ maxPowerSet P b)
    (hnondeg : phi ℓ = 0 ∨ h ℓ ≠ 0) :
    bilinearPair m (h ℓ) * b ℓ = phi ℓ := by
  by_cases ha : bilinearPair m (h ℓ) = 0
  · rcases hnondeg with hphi | hh
    · simp [ha, hphi]
    · by_cases hphi : phi ℓ = 0
      · simp [ha, hphi]
      · exact False.elim (lemma2_mmse_bilinearPair_ne_zero hopt hℓ hphi hh ha)
  · rw [isMMSEOptimal_iff] at hopt
    by_contra hne
    have hltP : ‖b ℓ‖ ^ 2 < P := by
      rw [mem_maxPowerSet] at hℓ
      exact lt_of_le_of_ne (powerFeasible_iff.mp hopt.1 ℓ) hℓ
    have hP : 0 < P := lt_of_le_of_lt (sq_nonneg _) hltP
    have hlt_sqrt : ‖b ℓ‖ < Real.sqrt P := by
      calc ‖b ℓ‖ = Real.sqrt (‖b ℓ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ < Real.sqrt P := Real.sqrt_lt_sqrt (sq_nonneg _) hltP
    let d : ℂ := phi ℓ / bilinearPair m (h ℓ) - b ℓ
    let t : ℝ := min 1 ((Real.sqrt P - ‖b ℓ‖) / (‖d‖ + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt_sqrt) (by positivity))
    have ht_le : t ≤ 1 := min_le_left _ _
    have ht_bound : t * ‖d‖ ≤ Real.sqrt P - ‖b ℓ‖ := by
      have hd1 : 0 < ‖d‖ + 1 := by positivity
      calc t * ‖d‖ ≤ ((Real.sqrt P - ‖b ℓ‖) / (‖d‖ + 1)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg d)
        _ = (Real.sqrt P - ‖b ℓ‖) * (‖d‖ / (‖d‖ + 1)) := by ring
        _ ≤ (Real.sqrt P - ‖b ℓ‖) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hd1).mpr (by linarith))
              (sub_nonneg.mpr hlt_sqrt.le)
        _ = Real.sqrt P - ‖b ℓ‖ := mul_one _
    let b' : Fin L → ℂ := Function.update b ℓ (b ℓ + (t : ℂ) * d)
    have hb' : PowerFeasible P b' := by
      refine powerFeasible_update_of_le hopt.1 hP.le ℓ ?_
      calc ‖b ℓ + (t : ℂ) * d‖ ≤ ‖b ℓ‖ + ‖(t : ℂ) * d‖ := norm_add_le _ _
        _ = ‖b ℓ‖ + t * ‖d‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        _ ≤ Real.sqrt P := by linarith
    have hopt_le := hopt.2 m b' hb'
    rw [aggrError_def, aggrError_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)] at hopt_le
    have hrest :
        ∑ k ∈ Finset.univ.erase ℓ, ‖bilinearPair m (h k) * b' k - phi k‖ ^ 2 =
          ∑ k ∈ Finset.univ.erase ℓ, ‖bilinearPair m (h k) * b k - phi k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        dsimp [b']; rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    have hterm :
        ‖bilinearPair m (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 =
          (1 - t) ^ 2 * ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 := by
      have hlin : bilinearPair m (h ℓ) * (b ℓ + (t : ℂ) * d) - phi ℓ =
          ((1 - t : ℝ) : ℂ) * (bilinearPair m (h ℓ) * b ℓ - phi ℓ) := by
        dsimp [d]; push_cast; field_simp [ha]; ring
      rw [show b' ℓ = b ℓ + (t : ℂ) * d from Function.update_self ℓ _ b, hlin, norm_mul,
        mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1t_lt : (1 - t) ^ 2 < 1 := by nlinarith
    have hdiff_pos : 0 < ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hlt_term : ‖bilinearPair m (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 <
        ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 := by rw [hterm]; nlinarith
    rw [hrest] at hopt_le; linarith

/-- Closed-form scaling coefficient `b ℓ = phi ℓ / bilinearPair m (h ℓ)` for sub-power devices
with `phi ℓ ≠ 0` and `h ℓ ≠ 0`. -/
theorem lemma2_mmse_subPower_eq_div {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ} {ℓ : Fin L}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hℓ : ℓ ∉ maxPowerSet P b)
    (hphi : phi ℓ ≠ 0) (hh : h ℓ ≠ 0) :
    bilinearPair m (h ℓ) ≠ 0 ∧ b ℓ = phi ℓ / bilinearPair m (h ℓ) := by
  have ha := lemma2_mmse_bilinearPair_ne_zero hopt hℓ hphi hh
  exact ⟨ha, (eq_div_iff ha).mpr
    (mul_comm (b ℓ) (bilinearPair m (h ℓ)) ▸ lemma2_mmse_subPower_zf hopt hℓ (Or.inr hh))⟩

/-- Under sub-power non-degeneracy, `aggrError` restricts to `maxPowerSet P b`. -/
theorem mmse_aggrError_eq_maxPowerSet {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b)
    (hnondeg : ∀ ℓ ∉ maxPowerSet P b, phi ℓ = 0 ∨ h ℓ ≠ 0) :
    aggrError h phi σSq m b =
      ∑ ℓ ∈ maxPowerSet P b, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  classical
  rw [aggrError_def, ← Finset.sum_sdiff (Finset.subset_univ (maxPowerSet P b)),
    Finset.sum_eq_zero fun ℓ hℓ ↦ ?_, zero_add]
  have hnot := (Finset.mem_sdiff.mp hℓ).2
  rw [lemma2_mmse_subPower_zf hopt hnot (hnondeg ℓ hnot), sub_self, norm_zero, sq, mul_zero]

/-- `subsetReceiver` lies in the `ℂ`-span of `{conjVec (h ℓ) | ℓ ∈ S}` with explicit
coefficients. -/
theorem subsetReceiver_eq_sum_conjVec {N L : ℕ}
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P reg : ℝ) (S : Finset (Fin L)) (u : S → ℂ) :
    subsetReceiver h phi P reg S u =
      ∑ ℓ : S,
        ((1 / (Real.sqrt P : ℂ)) *
          ((gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ))⁻¹ *ᵥ
            fun j : S ↦ star (u j) * phi j.1) ℓ) •
          conjVec (h ℓ.1) := by
  let y : S → ℂ := (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ))⁻¹ *ᵥ
      fun j : S ↦ star (u j) * phi j.1
  rw [subsetReceiver_def]; ext i
  change ((1 / (Real.sqrt P : ℂ)) • (((subChannelMatrix h S).map star) *ᵥ y)) i =
      (∑ ℓ : S, ((1 / (Real.sqrt P : ℂ)) * y ℓ) • conjVec (h ℓ.1)) i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
    subChannelMatrix_apply]
  have hsum : (∑ ℓ : S, ((1 / (Real.sqrt P : ℂ)) * y ℓ) • conjVec (h ℓ.1)) i =
      ∑ ℓ : S, ((1 / (Real.sqrt P : ℂ)) * y ℓ) * star (h ℓ.1 i) := by
    induction (Finset.univ : Finset S) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          conjVec_apply, ih]
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- `subsetReceiver` is a `ℂ`-linear combination of `{conjVec (h ℓ.1) | ℓ : S}`. -/
theorem subsetReceiver_mem_span_conjVec {N L : ℕ}
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P reg : ℝ) (S : Finset (Fin L)) (u : S → ℂ) :
    ∃ α : S → ℂ, subsetReceiver h phi P reg S u = ∑ ℓ : S, α ℓ • conjVec (h ℓ.1) :=
  ⟨_, subsetReceiver_eq_sum_conjVec h phi P reg S u⟩

/-- Exact quadratic completion for the `S`-restricted regularized objective around
`subsetReceiver h phi P (σSq / P) S u`. -/
theorem subsetReceiver_restricted_quad_sub {N L : ℕ}
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (S : Finset (Fin L)) {u : S → ℂ} (hu : ∀ ℓ : S, ‖u ℓ‖ = 1)
    (m' : EuclideanSpace ℂ (Fin N)) :
    let m0 := subsetReceiver h phi P (σSq / P) S u
    ∑ ℓ : S, ‖bilinearPair m' (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2 +
        σSq * ‖m'‖ ^ 2 =
      (∑ ℓ : S, ‖bilinearPair m0 (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2 +
          σSq * ‖m0‖ ^ 2) +
        (∑ ℓ : S, ‖bilinearPair (m' - m0) (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ)‖ ^ 2 +
          σSq * ‖m' - m0‖ ^ 2) := by
  intro m0
  let w : S → ℂ := fun ℓ ↦ (Real.sqrt P : ℂ) * u ℓ
  let reg : ℝ := σSq / P
  let A : Matrix S S ℂ := gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)
  let y : S → ℂ := A⁻¹ *ᵥ fun j : S ↦ star (u j) * phi j.1
  have hAy : A *ᵥ y = fun j : S ↦ star (u j) * phi j.1 := by
    have hAdet : IsUnit A.det :=
      (Matrix.isUnit_iff_isUnit_det (A := A)).mp (isUnit_gramConj_add_smul h S (div_pos hσ hP))
    dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (A := A) hAdet, Matrix.one_mulVec]
  have hm0_sum : m0 = ∑ ℓ : S, ((1 / (Real.sqrt P : ℂ)) * y ℓ) • conjVec (h ℓ.1) := by
    simpa [m0, reg, A, y] using subsetReceiver_eq_sum_conjVec h phi P (σSq / P) S u
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
  have hm0_pair : ∀ j : S,
      bilinearPair m0 (h j.1) = (1 / (Real.sqrt P : ℂ)) * (gramConj h S *ᵥ y) j := by
    intro j; rw [hm0_sum, bilinearPair_sum_left]
    have hterm : ∀ k : S,
        bilinearPair (((1 / (Real.sqrt P : ℂ)) * y k) • conjVec (h k.1)) (h j.1) =
          (1 / (Real.sqrt P : ℂ)) * (gramConj h S j k * y k) := fun k ↦ by
      rw [bilinearPair_smul_left, bilinearPair_conjVec_left]
      have hgram : gramConj h S j k = ⟪h k.1, h j.1⟫_ℂ := by
        rw [gramConj_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun n _ ↦ by simp [RCLike.inner_apply]
      rw [hgram]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  have hres : ∀ j : S,
      bilinearPair m0 (h j.1) * w j - phi j.1 = -((reg : ℂ) * (u j * y j)) := fun j ↦ by
    have hu_sq : u j * star (u j) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu j]; simp
    have hgram_y : (gramConj h S *ᵥ y) j = star (u j) * phi j.1 - (reg : ℂ) * y j := by
      have hAj := congrFun hAy j
      have hA_eq : (A *ᵥ y) j = (gramConj h S *ᵥ y) j + (reg : ℂ) * y j := by
        dsimp [A]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; simp
      rw [hA_eq] at hAj; exact eq_sub_of_add_eq hAj
    dsimp [w]; rw [hm0_pair j, hgram_y]
    calc (1 / (Real.sqrt P : ℂ)) * (star (u j) * phi j.1 - (reg : ℂ) * y j) *
          ((Real.sqrt P : ℂ) * u j) - phi j.1
        = ((Real.sqrt P : ℂ) / (Real.sqrt P : ℂ)) * (u j * star (u j)) * phi j.1 -
            ((Real.sqrt P : ℂ) / (Real.sqrt P : ℂ)) * ((reg : ℂ) * (u j * y j)) - phi j.1 := by
          ring
      _ = 1 * 1 * phi j.1 - 1 * ((reg : ℂ) * (u j * y j)) - phi j.1 := by
          rw [div_self hsqrt_ne, hu_sq]
      _ = -((reg : ℂ) * (u j * y j)) := by ring
  have hgrad0 : ∀ v : EuclideanSpace ℂ (Fin N),
      ∑ j : S, star (bilinearPair m0 (h j.1) * w j - phi j.1) * (bilinearPair v (h j.1) * w j) +
        (σSq : ℂ) * ⟪m0, v⟫_ℂ = 0 := fun v ↦ by
    have hinner : ⟪m0, v⟫_ℂ =
        (1 / (Real.sqrt P : ℂ)) * ∑ j : S, star (y j) * bilinearPair v (h j.1) := by
      rw [hm0_sum, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, ← bilinearPair_eq_inner_conjVec_right]
      simp only [one_div, map_mul, map_inv₀, Complex.conj_ofReal, Complex.star_def]; ring
    have hreg_mul : ((reg : ℂ) * (Real.sqrt P : ℂ)) = (σSq : ℂ) / (Real.sqrt P : ℂ) := by
      dsimp [reg]
      have hPeq : (Real.sqrt P : ℂ) * (Real.sqrt P : ℂ) = (P : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt hP.le
      push_cast; rw [← hPeq]; field_simp [hsqrt_ne]
    have hsum :
        ∑ j : S, star (bilinearPair m0 (h j.1) * w j - phi j.1) *
            (bilinearPair v (h j.1) * w j) =
          -((σSq : ℂ) / (Real.sqrt P : ℂ)) * ∑ j : S, star (y j) * bilinearPair v (h j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hu_sq : star (u j) * u j = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu j]; simp
      rw [hres j]; dsimp [w]
      calc star (-((reg : ℂ) * (u j * y j))) *
            (bilinearPair v (h j.1) * ((Real.sqrt P : ℂ) * u j))
          = -(((reg : ℂ) * (Real.sqrt P : ℂ)) * (star (u j) * u j) *
              star (y j) * bilinearPair v (h j.1)) := by
            simp only [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        _ = -((σSq : ℂ) / (Real.sqrt P : ℂ)) * (star (y j) * bilinearPair v (h j.1)) := by
            rw [hreg_mul, hu_sq]; ring
    rw [hsum, hinner]; ring
  have hexp := quadObj_add_real_smul h phi σSq S w m0 (m' - m0) 1
  have hm' : m0 + ((1 : ℝ) : ℂ) • (m' - m0) = m' := by simp
  rw [hm', hgrad0 (m' - m0)] at hexp
  simpa [w] using hexp

/-- `subsetReceiver h phi P (σSq / P) S u` minimizes the `S`-restricted regularized quadratic
for any `S : Finset (Fin L)` and unit phases `u : S → ℂ`. -/
theorem subsetReceiver_isMin_restricted {N L : ℕ}
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (S : Finset (Fin L)) {u : S → ℂ} (hu : ∀ ℓ : S, ‖u ℓ‖ = 1)
    (m' : EuclideanSpace ℂ (Fin N)) :
    ∑ ℓ : S, ‖bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ.1) *
        ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2 +
        σSq * ‖subsetReceiver h phi P (σSq / P) S u‖ ^ 2 ≤
      ∑ ℓ : S, ‖bilinearPair m' (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2 +
        σSq * ‖m'‖ ^ 2 := by
  rw [subsetReceiver_restricted_quad_sub h phi hP hσ S hu m']
  exact le_add_of_nonneg_right
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hσ.le (sq_nonneg _)))

/-- Uniqueness of the minimizer of the `S`-restricted regularized quadratic. -/
theorem subsetReceiver_eq_of_isMin_restricted {N L : ℕ}
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (S : Finset (Fin L)) {u : S → ℂ} (hu : ∀ ℓ : S, ‖u ℓ‖ = 1)
    {m : EuclideanSpace ℂ (Fin N)}
    (hmin : ∑ ℓ : S, ‖bilinearPair m (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2 +
        σSq * ‖m‖ ^ 2 ≤
      ∑ ℓ : S, ‖bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ.1) *
          ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2 +
        σSq * ‖subsetReceiver h phi P (σSq / P) S u‖ ^ 2) :
    m = subsetReceiver h phi P (σSq / P) S u :=
  eq_of_quad_le hσ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hmin
    (subsetReceiver_restricted_quad_sub h phi hP hσ S hu m)

/-- Fixed-phase quadratic completion identity around `mmseSubsetReceiver h phi P σSq S`. -/
theorem mmseSubsetReceiver_restricted_quad_sub {N L : ℕ}
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (S : Finset (Fin L)) (m' : EuclideanSpace ℂ (Fin N)) :
    let m0 := mmseSubsetReceiver h phi P σSq S
    ∑ ℓ : S, ‖bilinearPair m' (h ℓ.1) * (Real.sqrt P : ℂ) - phi ℓ.1‖ ^ 2 + σSq * ‖m'‖ ^ 2 =
      (∑ ℓ : S, ‖bilinearPair m0 (h ℓ.1) * (Real.sqrt P : ℂ) - phi ℓ.1‖ ^ 2 +
          σSq * ‖m0‖ ^ 2) +
        (∑ ℓ : S, ‖bilinearPair (m' - m0) (h ℓ.1) * (Real.sqrt P : ℂ)‖ ^ 2 +
          σSq * ‖m' - m0‖ ^ 2) := by
  simpa [mmseSubsetReceiver_def] using
    subsetReceiver_restricted_quad_sub h phi hP hσ S (fun _ ↦ norm_one) m'

/-- `mmseSubsetReceiver h phi P σSq S` minimizes the fixed-phase `S`-restricted regularized
quadratic. -/
theorem mmseSubsetReceiver_isMin_restricted {N L : ℕ}
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (S : Finset (Fin L)) (m' : EuclideanSpace ℂ (Fin N)) :
    ∑ ℓ : S, ‖bilinearPair (mmseSubsetReceiver h phi P σSq S) (h ℓ.1) *
        (Real.sqrt P : ℂ) - phi ℓ.1‖ ^ 2 +
        σSq * ‖mmseSubsetReceiver h phi P σSq S‖ ^ 2 ≤
      ∑ ℓ : S, ‖bilinearPair m' (h ℓ.1) * (Real.sqrt P : ℂ) - phi ℓ.1‖ ^ 2 +
        σSq * ‖m'‖ ^ 2 := by
  simpa [mmseSubsetReceiver_def] using
    subsetReceiver_isMin_restricted h phi hP hσ S (fun _ ↦ norm_one) m'

/-- Every maximum-power scaling coefficient `b ℓ` (`ℓ ∈ maxPowerSet P b`) has unit normalized
phase `u ℓ = b ℓ / √P`. -/
theorem opt_com_unit_phase {L : ℕ} {P : ℝ} {b : Fin L → ℂ} (hP : 0 < P) :
    let D := maxPowerSet P b
    let u : D → ℂ := fun ℓ ↦ b ℓ.1 / (Real.sqrt P : ℂ)
    (∀ ℓ : D, ‖u ℓ‖ = 1) ∧ (∀ ℓ : D, (Real.sqrt P : ℂ) * u ℓ = b ℓ.1) := by
  intro D u
  have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ mul_div_cancel₀ _ hsqrt_ne⟩
  have hnorm : ‖b ℓ.1‖ = Real.sqrt P := by
    rw [← Real.sqrt_sq (norm_nonneg _), mem_maxPowerSet.mp ℓ.2]
  dsimp [u]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hnorm, div_self hsqrt_pos.ne']

/-- Any MMSE-optimal receiver `m` is the unique minimizer of the `maxPowerSet P b`-restricted
regularized quadratic objective. -/
theorem opt_com_isUniqueMin_restricted {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hσ : 0 < σSq) :
    let D := maxPowerSet P b
    (∀ m' : EuclideanSpace ℂ (Fin N),
      ∑ ℓ ∈ D, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2 ≤
        ∑ ℓ ∈ D, ‖bilinearPair m' (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m'‖ ^ 2) ∧
    (∀ m' : EuclideanSpace ℂ (Fin N),
      (∑ ℓ ∈ D, ‖bilinearPair m' (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m'‖ ^ 2 ≤
        ∑ ℓ ∈ D, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2) → m' = m) := by
  classical
  have hopt' := isMMSEOptimal_iff.mp hopt
  intro D
  have hgrad : ∀ v : EuclideanSpace ℂ (Fin N),
      2 * (∑ ℓ ∈ D, star (bilinearPair m (h ℓ) * b ℓ - phi ℓ) *
          (bilinearPair v (h ℓ) * b ℓ) + (σSq : ℂ) * ⟪m, v⟫_ℂ).re = 0 := fun v ↦ by
    have hfor : ∀ t : ℝ,
        0 ≤ t * (2 * (∑ ℓ : Fin L, star (bilinearPair m (h ℓ) * b ℓ - phi ℓ) *
              (bilinearPair v (h ℓ) * b ℓ) + (σSq : ℂ) * ⟪m, v⟫_ℂ).re) +
          t ^ 2 * (∑ ℓ : Fin L, ‖bilinearPair v (h ℓ) * b ℓ‖ ^ 2 + σSq * ‖v‖ ^ 2) := fun t ↦ by
      have hopt_t := hopt'.2 (m + (t : ℂ) • v) b hopt'.1
      rw [aggrError_def, aggrError_def, quadObj_univ_add_real_smul] at hopt_t; linarith
    have hfull0 := eq_zero_of_forall_add_mul_sq_nonneg hfor
    have hsplit :
        ∑ ℓ : Fin L, star (bilinearPair m (h ℓ) * b ℓ - phi ℓ) * (bilinearPair v (h ℓ) * b ℓ) =
          ∑ ℓ ∈ D, star (bilinearPair m (h ℓ) * b ℓ - phi ℓ) * (bilinearPair v (h ℓ) * b ℓ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ D)]
      have hrest0 :
          ∑ ℓ ∈ Finset.univ \ D,
            star (bilinearPair m (h ℓ) * b ℓ - phi ℓ) * (bilinearPair v (h ℓ) * b ℓ) = 0 :=
        Finset.sum_eq_zero fun ℓ hℓ ↦ by
          have hnot := (Finset.mem_sdiff.mp hℓ).2
          by_cases hh : h ℓ = 0
          · simp [hh]
          · rw [lemma2_mmse_subPower_zf hopt hnot (Or.inr hh), sub_self, star_zero, zero_mul]
      rw [hrest0, zero_add]
    rwa [hsplit] at hfull0
  have hdiff_id : ∀ m' : EuclideanSpace ℂ (Fin N),
      ∑ ℓ ∈ D, ‖bilinearPair m' (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m'‖ ^ 2 =
        (∑ ℓ ∈ D, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2) +
          (∑ ℓ ∈ D, ‖bilinearPair (m' - m) (h ℓ) * b ℓ‖ ^ 2 + σSq * ‖m' - m‖ ^ 2) := fun m' ↦ by
    have hexp := quadObj_add_real_smul h phi σSq D (fun ℓ ↦ b ℓ.1) m (m' - m) 1
    have hm' : m + ((1 : ℝ) : ℂ) • (m' - m) = m' := by simp
    rw [hm',
      Finset.sum_coe_sort D fun ℓ ↦ ‖bilinearPair m' (h ℓ) * b ℓ - phi ℓ‖ ^ 2,
      Finset.sum_coe_sort D fun ℓ ↦ ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2,
      Finset.sum_coe_sort D fun ℓ ↦
        star (bilinearPair m (h ℓ) * b ℓ - phi ℓ) * (bilinearPair (m' - m) (h ℓ) * b ℓ),
      Finset.sum_coe_sort D fun ℓ ↦ ‖bilinearPair (m' - m) (h ℓ) * b ℓ‖ ^ 2,
      hgrad (m' - m)] at hexp
    linarith
  refine ⟨fun m' ↦ ?_, fun m' hle ↦
    eq_of_quad_le hσ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle (hdiff_id m')⟩
  rw [hdiff_id m']
  exact le_add_of_nonneg_right
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hσ.le (sq_nonneg _)))

/-- Closed-form representation of an MMSE-optimal receiver via `subsetReceiver` on
`maxPowerSet P b` with the unit phases `u ℓ = b ℓ / √P`. -/
theorem opt_com_eq_subsetReceiver {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq) :
    let D := maxPowerSet P b
    let u : D → ℂ := fun ℓ ↦ b ℓ.1 / (Real.sqrt P : ℂ)
    m = subsetReceiver h phi P (σSq / P) D u := by
  intro D u
  obtain ⟨hu_norm, hu_mul⟩ := opt_com_unit_phase (b := b) hP
  refine subsetReceiver_eq_of_isMin_restricted h phi hP hσ D hu_norm ?_
  have hrew : ∀ m₀ : EuclideanSpace ℂ (Fin N),
      ∑ ℓ : D, ‖bilinearPair m₀ (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2 =
        ∑ ℓ ∈ D, ‖bilinearPair m₀ (h ℓ) * b ℓ - phi ℓ‖ ^ 2 := fun m₀ ↦ by
    calc ∑ ℓ : D, ‖bilinearPair m₀ (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) - phi ℓ.1‖ ^ 2
        = ∑ ℓ : D, ‖bilinearPair m₀ (h ℓ.1) * b ℓ.1 - phi ℓ.1‖ ^ 2 :=
            Finset.sum_congr rfl fun ℓ _ ↦ by rw [hu_mul ℓ]
      _ = ∑ ℓ ∈ D, ‖bilinearPair m₀ (h ℓ) * b ℓ - phi ℓ‖ ^ 2 :=
            Finset.sum_coe_sort D fun ℓ ↦ ‖bilinearPair m₀ (h ℓ) * b ℓ - phi ℓ‖ ^ 2
  rw [hrew m, hrew (subsetReceiver h phi P (σSq / P) D u)]
  exact (opt_com_isUniqueMin_restricted hopt hσ).1 (subsetReceiver h phi P (σSq / P) D u)

/-- Repaired `opt_com`: an MMSE-optimal receiver `m` lies in the `ℂ`-span of the conjugated
channel vectors `{conjVec (h ℓ) | ℓ ∈ maxPowerSet P b}`. -/
theorem opt_com_span_conjVec {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq) :
    let D := maxPowerSet P b
    ∃ α : D → ℂ, m = ∑ ℓ : D, α ℓ • conjVec (h ℓ.1) := by
  intro D
  rw [opt_com_eq_subsetReceiver hopt hP hσ]
  exact subsetReceiver_mem_span_conjVec h phi P (σSq / P) D _

/-- Fixed-phase closed-form MMSE receiver: when `b ℓ = √P` on `maxPowerSet P b`, `m` equals
`mmseSubsetReceiver h phi P σSq (maxPowerSet P b)`. -/
theorem mmse_closed_form {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq)
    (hphase : ∀ ℓ ∈ maxPowerSet P b, b ℓ = (Real.sqrt P : ℂ)) :
    m = mmseSubsetReceiver h phi P σSq (maxPowerSet P b) := by
  rw [opt_com_eq_subsetReceiver hopt hP hσ, mmseSubsetReceiver_def]
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
  have hu : (fun ℓ : maxPowerSet P b ↦ b ℓ.1 / (Real.sqrt P : ℂ)) = fun _ ↦ 1 :=
    funext fun ℓ ↦ by rw [hphase ℓ.1 ℓ.2, div_self hsqrt_ne]
  rw [hu]

/-- Under sub-power non-degeneracy, an MMSE-optimal pair induces an
`IsMMSEPhaseFeasibleSetting` on `maxPowerSet P b`. -/
theorem isMMSEPhaseFeasibleSetting_of_isMMSEOptimal {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq)
    (hnondeg : ∀ ℓ ∉ maxPowerSet P b, phi ℓ = 0 ∨ h ℓ ≠ 0) :
    IsMMSEPhaseFeasibleSetting h phi P σSq (maxPowerSet P b)
      (fun ℓ ↦ b ℓ.1 / (Real.sqrt P : ℂ)) b := by
  have hopt' := isMMSEOptimal_iff.mp hopt
  rw [isMMSEPhaseFeasibleSetting_iff]
  obtain ⟨hu_norm, hu_mul⟩ := opt_com_unit_phase (b := b) hP
  refine ⟨fun ℓ ↦ ⟨hu_norm ℓ, (hu_mul ℓ).symm⟩, fun ℓ hℓ ↦ ?_⟩
  rw [← opt_com_eq_subsetReceiver hopt hP hσ]
  exact ⟨lemma2_mmse_subPower_zf hopt hℓ (hnondeg ℓ hℓ),
    lt_of_le_of_ne (powerFeasible_iff.mp hopt'.1 ℓ) (mt mem_maxPowerSet.mpr hℓ)⟩

/-- Under fixed phases `b ℓ = √P` on `maxPowerSet P b` and sub-power non-degeneracy, an
MMSE-optimal pair induces `IsMMSEFeasibleSetting`. -/
theorem isMMSEFeasibleSetting_of_isMMSEOptimal {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq)
    (hphase : ∀ ℓ ∈ maxPowerSet P b, b ℓ = (Real.sqrt P : ℂ))
    (hnondeg : ∀ ℓ ∉ maxPowerSet P b, phi ℓ = 0 ∨ h ℓ ≠ 0) :
    IsMMSEFeasibleSetting h phi P σSq (maxPowerSet P b) b := by
  have hopt' := isMMSEOptimal_iff.mp hopt
  rw [isMMSEFeasibleSetting_iff]
  refine ⟨hphase, fun ℓ hℓ ↦ ?_⟩
  rw [← mmse_closed_form hopt hP hσ hphase]
  exact ⟨lemma2_mmse_subPower_zf hopt hℓ (hnondeg ℓ hℓ),
    lt_of_le_of_ne (powerFeasible_iff.mp hopt'.1 ℓ) (mt mem_maxPowerSet.mpr hℓ)⟩

end Papers.arxiv_2211_03449
