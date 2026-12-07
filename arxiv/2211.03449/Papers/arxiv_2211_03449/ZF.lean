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

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Order.Compact

/-!
# Zero-Forcing Coordination for Over-the-Air Federated Learning

Formalization of the zero-forcing (ZF) coordination analysis and subset selection theorems for
multi-antenna over-the-air federated learning (OTA-FL).

## Main declarations

* `Papers.«arxiv-2211.03449».exists_isZFOptimal_of_exists_isZFFeasible`: existence of an optimal
  ZF receiver and scaling vector whenever the ZF problem is feasible.
* `Papers.«arxiv-2211.03449».lemma4_zf_nonempty_maxPowerSet`: nonemptiness of the maximum-power
  device set `maxPowerSet P b` in any optimal ZF solution with nontrivial targets.
* `Papers.«arxiv-2211.03449».zf_span_conjVec_of_isZFOptimal`,
  `Papers.«arxiv-2211.03449».lemma_zf_m_closed_form`: characterization of optimal ZF receivers in
  the conjugated span of active channel vectors and their closed-form Gram inverse expression.
* `Papers.«arxiv-2211.03449».lemFeasibleZF_subproblem`,
  `Papers.«arxiv-2211.03449».lemFeasibleZF_unique`,
  `Papers.«arxiv-2211.03449».zfSubsetReceiver_isZFFeasible_iff`,
  `Papers.«arxiv-2211.03449».zf_univ_isZFFeasible`,
  `Papers.«arxiv-2211.03449».card_le_of_linearIndependent`: subset-induced ZF subproblem
  minimality, uniqueness, full-set feasibility, and antenna-count cardinality bound.
* `Papers.«arxiv-2211.03449».th1_zf_closed_form`,
  `Papers.«arxiv-2211.03449».th1_homogeneous_one_antenna`: closed-form rank-one ZF solution when
  the weakest-channel normalized inner products attain their minimum at the weakest device.
* `Papers.«arxiv-2211.03449».lemm_ZF_2_card_ge_two`: necessity of at least two maximum-power
  devices when the closed-form condition fails under equal target magnitudes.
* `Papers.«arxiv-2211.03449».norm_sq_subsetReceiver_zero_mono`,
  `Papers.«arxiv-2211.03449».lemma_two_set_zf`: monotonicity of minimum receiver norm and
  aggregation MSE under subset inclusion.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v2`),
Sections II–IV (`ZF_problem`, `lemma4`, `lemma_zf_m`, `def:1`, `lemFeasibleZF`, `th1`,
`lemm_ZF_2`, `remark1`, `lemma_two_set`).
-/

public section

namespace Papers.arxiv_2211_03449

open Matrix
open scoped ComplexOrder InnerProductSpace

section ZFHelpers

variable {N L : ℕ}

private lemma norm_sq_add_of_inner_eq_zero {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), hxy]
  simp

private lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz]
  norm_num

private lemma star_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, unit_mul_star hz]

private lemma subsetReceiver_zero_eq_sum (h : Fin L → EuclideanSpace ℂ (Fin N))
    (phi : Fin L → ℂ) (P : ℝ) (S : Finset (Fin L)) (u : S → ℂ) :
    subsetReceiver h phi P 0 S u =
      ∑ j : S, ((1 / (Real.sqrt P : ℂ)) *
        (((gramConj h S)⁻¹ *ᵥ fun ℓ : S ↦ star (u ℓ) * phi ℓ.1) j)) • conjVec (h j.1) := by
  rw [subsetReceiver_def]
  ext i
  simp only [Complex.ofReal_zero, zero_smul, add_zero]
  let w : S → ℂ := (gramConj h S)⁻¹ *ᵥ fun ℓ : S ↦ star (u ℓ) * phi ℓ.1
  change (1 / (Real.sqrt P : ℂ)) * (((subChannelMatrix h S).map star) *ᵥ w) i =
    (∑ j : S, ((1 / (Real.sqrt P : ℂ)) * w j) • conjVec (h j.1)).ofLp i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, subChannelMatrix_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, conjVec_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma subsetReceiver_zero_mem_span (h : Fin L → EuclideanSpace ℂ (Fin N))
    (phi : Fin L → ℂ) (P : ℝ) (S : Finset (Fin L)) (u : S → ℂ) :
    subsetReceiver h phi P 0 S u ∈ Submodule.span ℂ (Set.range fun j : S ↦ conjVec (h j.1)) := by
  rw [subsetReceiver_zero_eq_sum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma bilinearPair_subsetReceiver_zero_of_mem {h : Fin L → EuclideanSpace ℂ (Fin N)}
    (phi : Fin L → ℂ) (P : ℝ) {S : Finset (Fin L)}
    (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) (u : S → ℂ) (i : S) :
    bilinearPair (subsetReceiver h phi P 0 S u) (h i.1) =
      (1 / (Real.sqrt P : ℂ)) * (star (u i) * phi i.1) := by
  rw [subsetReceiver_def]
  have hzero : gramConj h S + ((0 : ℝ) : ℂ) • (1 : Matrix S S ℂ) = gramConj h S := by simp
  have hvec :
      WithLp.toLp 2
          (((1 / (Real.sqrt P : ℂ))) •
            (((subChannelMatrix h S).map star) *ᵥ
              ((gramConj h S + ((0 : ℝ) : ℂ) • (1 : Matrix S S ℂ))⁻¹ *ᵥ
                fun ℓ : S ↦ star (u ℓ) * phi ℓ.1))) =
        (1 / (Real.sqrt P : ℂ)) •
          WithLp.toLp 2
            (((subChannelMatrix h S).map star) *ᵥ
              ((gramConj h S)⁻¹ *ᵥ fun ℓ : S ↦ star (u ℓ) * phi ℓ.1)) := by
    rw [hzero]; rfl
  rw [hvec, bilinearPair_smul_left, bilinearPair_subChannelConj_mulVec]
  congr 1
  let w : S → ℂ := (gramConj h S)⁻¹ *ᵥ fun ℓ : S ↦ star (u ℓ) * phi ℓ.1
  have hsum : ∑ j : S, w j * ⟪h j.1, h i.1⟫_ℂ = (gramConj h S *ᵥ w) i := by
    simp only [Matrix.mulVec, dotProduct, gramConj_apply, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum]
  have hu : IsUnit (gramConj h S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramConj_of_linearIndependent hli)
  have hinv : gramConj h S *ᵥ w = fun ℓ : S ↦ star (u ℓ) * phi ℓ.1 := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  exact congrFun hinv i

private lemma bilinearPair_subsetReceiver_zero_eq_phi {h : Fin L → EuclideanSpace ℂ (Fin N)}
    (phi : Fin L → ℂ) {P : ℝ} (hP : 0 < P) {S : Finset (Fin L)}
    (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) {u : S → ℂ} (hu : ∀ ℓ : S, ‖u ℓ‖ = 1)
    (i : S) :
    bilinearPair (subsetReceiver h phi P 0 S u) (h i.1) * ((Real.sqrt P : ℂ) * u i) =
      phi i.1 := by
  rw [bilinearPair_subsetReceiver_zero_of_mem phi P hli u i]
  have hsqrt : (Real.sqrt P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hP))
  calc
    (1 / (Real.sqrt P : ℂ)) * (star (u i) * phi i.1) * ((Real.sqrt P : ℂ) * u i)
      = ((1 / (Real.sqrt P : ℂ)) * (Real.sqrt P : ℂ)) * (star (u i) * u i) * phi i.1 := by ring
    _ = 1 * 1 * phi i.1 := by rw [one_div_mul_cancel hsqrt, star_mul_unit (hu i)]
    _ = phi i.1 := by ring

private lemma norm_sq_subsetReceiver_zero {h : Fin L → EuclideanSpace ℂ (Fin N)}
    (phi : Fin L → ℂ) {P : ℝ} (hP : 0 < P) {S : Finset (Fin L)}
    (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) (u : S → ℂ) :
    ‖subsetReceiver h phi P 0 S u‖ ^ 2 =
      (1 / P) *
        (star (fun ℓ : S ↦ star (u ℓ) * phi ℓ.1) ⬝ᵥ
          ((gramConj h S)⁻¹ *ᵥ fun ℓ : S ↦ star (u ℓ) * phi ℓ.1)).re := by
  rw [subsetReceiver_def]
  have hzero : gramConj h S + ((0 : ℝ) : ℂ) • (1 : Matrix S S ℂ) = gramConj h S := by simp
  let v : S → ℂ := fun ℓ : S ↦ star (u ℓ) * phi ℓ.1
  let w : S → ℂ := (gramConj h S)⁻¹ *ᵥ v
  have hvec :
      (WithLp.toLp 2
          (((1 / (Real.sqrt P : ℂ))) •
            (((subChannelMatrix h S).map star) *ᵥ
              ((gramConj h S + ((0 : ℝ) : ℂ) • (1 : Matrix S S ℂ))⁻¹ *ᵥ v))) :
        EuclideanSpace ℂ (Fin N)) =
        (1 / (Real.sqrt P : ℂ)) •
          WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ w) := by
    rw [hzero]; rfl
  rw [hvec, norm_smul, mul_pow, norm_sq_subChannelConj_mulVec]
  have hnorm_c : ‖1 / (Real.sqrt P : ℂ)‖ ^ 2 = 1 / P := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
      div_pow, one_pow, Real.sq_sqrt (le_of_lt hP)]
  rw [hnorm_c]
  congr 1
  have hu : IsUnit (gramConj h S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramConj_of_linearIndependent hli)
  have hinv : gramConj h S *ᵥ w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [hinv]
  have hconj : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by simp [dotProduct, mul_comm]
  rw [hconj, Complex.star_def, Complex.conj_re]
  rfl

end ZFHelpers

section ExistenceAndSupport

variable {N L : ℕ}

private lemma isCompact_powerFeasible (L : ℕ) (P : ℝ) :
    IsCompact {b : Fin L → ℂ | PowerFeasible P b} := by
  by_cases hP : 0 ≤ P
  · have hBeq : {b : Fin L → ℂ | PowerFeasible P b} =
        Set.pi Set.univ (fun _ : Fin L ↦ Metric.closedBall (0 : ℂ) (Real.sqrt P)) := by
      ext b
      simp only [Set.mem_ofPred_eq, powerFeasible_iff, Set.mem_pi, Set.mem_univ,
        Metric.mem_closedBall, dist_zero_right, forall_true_left]
      refine forall_congr' fun ℓ ↦ ⟨Real.le_sqrt_of_sq_le, fun hb ↦ ?_⟩
      have hsq := pow_le_pow_left₀ (norm_nonneg (b ℓ)) hb 2
      rwa [Real.sq_sqrt hP] at hsq
    rw [hBeq]
    exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (Real.sqrt P)
  · push Not at hP
    by_cases hL : Nonempty (Fin L)
    · rcases hL with ⟨ℓ₀⟩
      have hBempty : {b : Fin L → ℂ | PowerFeasible P b} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, powerFeasible_iff, Set.mem_empty_iff_false, iff_false]
        intro hb
        linarith [hb ℓ₀, sq_nonneg ‖b ℓ₀‖]
      rw [hBempty]
      exact isCompact_empty
    · rw [not_nonempty_iff] at hL
      exact (Set.toFinite _).isCompact

private lemma isClosed_zfConstraint (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) :
    IsClosed {p : EuclideanSpace ℂ (Fin N) × (Fin L → ℂ) |
      ∀ ℓ : Fin L, bilinearPair p.1 (h ℓ) * p.2 ℓ = phi ℓ} := by
  have hZeq : {p : EuclideanSpace ℂ (Fin N) × (Fin L → ℂ) |
      ∀ ℓ : Fin L, bilinearPair p.1 (h ℓ) * p.2 ℓ = phi ℓ} =
      ⋂ ℓ : Fin L, {p : EuclideanSpace ℂ (Fin N) × (Fin L → ℂ) |
        bilinearPair p.1 (h ℓ) * p.2 ℓ = phi ℓ} := by
    ext p; simp
  rw [hZeq]
  refine isClosed_iInter fun ℓ ↦ isClosed_eq ?_ continuous_const
  have hbil : Continuous fun m : EuclideanSpace ℂ (Fin N) ↦ bilinearPair m (h ℓ) := by
    simp_rw [bilinearPair_def]
    refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) a).mul continuous_const).add ih
  exact (hbil.comp continuous_fst).mul ((continuous_apply ℓ).comp continuous_snd)

/-- Existence of an optimal ZF receiver and transmit scaling vector whenever at least one
feasible ZF setting exists (`ZF_problem`). -/
theorem exists_isZFOptimal_of_exists_isZFFeasible
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    (hex : ∃ m b, IsZFFeasible h phi P m b) :
    ∃ mStar bStar, IsZFOptimal h phi P mStar bStar := by
  rcases hex with ⟨m₀, b₀, h₀⟩
  let C : Set (EuclideanSpace ℂ (Fin N)) := {m | ‖m‖ ≤ ‖m₀‖}
  let B : Set (Fin L → ℂ) := {b | PowerFeasible P b}
  let Z : Set (EuclideanSpace ℂ (Fin N) × (Fin L → ℂ)) :=
    {p | ∀ ℓ : Fin L, bilinearPair p.1 (h ℓ) * p.2 ℓ = phi ℓ}
  let K : Set (EuclideanSpace ℂ (Fin N) × (Fin L → ℂ)) := (C ×ˢ B) ∩ Z
  have hC_compact : IsCompact C := by
    have hCeq : C = Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) ‖m₀‖ := by
      ext m; simp [C, Metric.mem_closedBall, dist_zero_right]
    rw [hCeq]
    exact isCompact_closedBall 0 ‖m₀‖
  have hK_compact : IsCompact K :=
    (hC_compact.prod (isCompact_powerFeasible L P)).inter_right (isClosed_zfConstraint h phi)
  rw [isZFFeasible_iff] at h₀
  have hmem₀ : (m₀, b₀) ∈ K := ⟨⟨(le_rfl : ‖m₀‖ ≤ ‖m₀‖), h₀.1⟩, h₀.2⟩
  have hf_cont : Continuous fun p : EuclideanSpace ℂ (Fin N) × (Fin L → ℂ) ↦ ‖p.1‖ ^ 2 :=
    (continuous_norm.comp continuous_fst).pow 2
  rcases hK_compact.exists_isMinOn ⟨(m₀, b₀), hmem₀⟩ hf_cont.continuousOn with
    ⟨pStar, hpStar, hmin⟩
  refine ⟨pStar.1, pStar.2, ?_⟩
  rw [isZFOptimal_iff, isZFFeasible_iff]
  refine ⟨⟨hpStar.1.2, hpStar.2⟩, fun m' b' h' ↦ ?_⟩
  rw [isZFFeasible_iff] at h'
  by_cases hm' : ‖m'‖ ≤ ‖m₀‖
  · have hmem' : (m', b') ∈ K := ⟨⟨hm', h'.1⟩, h'.2⟩
    convert hmin hmem'
  · push Not at hm'
    exact le_trans (hmin hmem₀) (pow_le_pow_left₀ (norm_nonneg m₀) (le_of_lt hm') 2)

/-- Lemma 4 (`lemma4`): in any optimal ZF solution with `0 < P` and at least one nonzero target
`φ_ℓ ≠ 0`, the receiver `m` is nonzero and at least one device transmits at maximum power `P`. -/
theorem lemma4_zf_nonempty_maxPowerSet
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsZFOptimal h phi P m b) (hP : 0 < P) (hphi : ∃ ℓ : Fin L, phi ℓ ≠ 0) :
    m ≠ 0 ∧ (maxPowerSet P b).Nonempty := by
  rw [isZFOptimal_iff, isZFFeasible_iff, powerFeasible_iff] at hopt
  rcases hopt with ⟨⟨hpow, hzf⟩, hmin⟩
  rcases hphi with ⟨ℓ₀, hphi₀⟩
  have hm : m ≠ 0 := by
    intro hm0
    have heq := hzf ℓ₀
    rw [hm0, bilinearPair_zero_left, zero_mul] at heq
    exact hphi₀ heq.symm
  refine ⟨hm, ?_⟩
  by_contra hD
  rw [Finset.not_nonempty_iff_eq_empty] at hD
  have hlt : ∀ ℓ : Fin L, ‖b ℓ‖ ^ 2 < P := by
    intro ℓ
    have hnot : ℓ ∉ maxPowerSet P b := by simp [hD]
    rw [mem_maxPowerSet] at hnot
    exact lt_of_le_of_ne (hpow ℓ) hnot
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨ℓ₀, Finset.mem_univ ℓ₀⟩
  let M : ℝ := Finset.univ.sup' hne fun ℓ ↦ ‖b ℓ‖ ^ 2
  have hM_nonneg : 0 ≤ M := le_trans (sq_nonneg _) (Finset.le_sup' (fun ℓ ↦ ‖b ℓ‖ ^ 2)
    (Finset.mem_univ ℓ₀))
  have hM_lt : M < P := (Finset.sup'_lt_iff hne).2 fun ℓ _ ↦ hlt ℓ
  let q : ℝ := (M / P + 1) / 2
  have hMP_lt : M / P < 1 := (div_lt_one hP).2 hM_lt
  have hMP_nonneg : 0 ≤ M / P := div_nonneg hM_nonneg (le_of_lt hP)
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  let α : ℝ := Real.sqrt q
  have hα_pos : 0 < α := Real.sqrt_pos.2 hq_pos
  have hα_sq : α ^ 2 = q := Real.sq_sqrt (le_of_lt hq_pos)
  let m' : EuclideanSpace ℂ (Fin N) := (α : ℂ) • m
  let b' : Fin L → ℂ := fun ℓ ↦ ((1 / α : ℝ) : ℂ) * b ℓ
  have hzf' : IsZFFeasible h phi P m' b' := by
    rw [isZFFeasible_iff, powerFeasible_iff]
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · dsimp [b']
      rw [norm_mul, Complex.norm_of_nonneg (one_div_nonneg.2 (le_of_lt hα_pos)),
        mul_pow, div_pow, one_pow, hα_sq]
      have hℓ_le : ‖b ℓ‖ ^ 2 ≤ M :=
        Finset.le_sup' (fun j ↦ ‖b j‖ ^ 2) (Finset.mem_univ ℓ)
      have hMP_lt_q : M / P < q := by dsimp [q]; linarith
      have hM_lt_qP : M < q * P := (div_lt_iff₀ hP).1 hMP_lt_q
      have hle_q : 1 / q * ‖b ℓ‖ ^ 2 ≤ 1 / q * M :=
        mul_le_mul_of_nonneg_left hℓ_le (one_div_nonneg.2 (le_of_lt hq_pos))
      have hlt_P : 1 / q * M < P := by
        rw [one_div, inv_mul_lt_iff₀ hq_pos]
        linarith
      linarith
    · have hbil' : bilinearPair m' (h ℓ) = (α : ℂ) * bilinearPair m (h ℓ) :=
        bilinearPair_smul_left (α : ℂ) m (h ℓ)
      dsimp [b']
      rw [hbil']
      have hαC : (α : ℂ) * ((1 / α : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hα_pos), Complex.ofReal_one]
      calc
        (α : ℂ) * bilinearPair m (h ℓ) * (((1 / α : ℝ) : ℂ) * b ℓ)
          = ((α : ℂ) * ((1 / α : ℝ) : ℂ)) * (bilinearPair m (h ℓ) * b ℓ) := by ring
        _ = 1 * phi ℓ := by rw [hαC, hzf ℓ]
        _ = phi ℓ := one_mul _
  have hnorm_lt : ‖m'‖ ^ 2 < ‖m‖ ^ 2 := by
    dsimp [m']
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos), mul_pow, hα_sq]
    have hm_sq_pos : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hm)
    nlinarith
  exact not_lt_of_ge (hmin m' b' hzf') hnorm_lt

/-- Any optimal ZF receiver lies in the complex span of
`{conjVec (h ℓ) | ℓ ∈ maxPowerSet P b}`. -/
theorem zf_span_conjVec_of_isZFOptimal
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsZFOptimal h phi P m b) (hP : 0 < P) :
    ∃ α : maxPowerSet P b → ℂ,
      m = ∑ ℓ : maxPowerSet P b, α ℓ • conjVec (h ℓ.1) := by
  classical
  rw [isZFOptimal_iff, isZFFeasible_iff] at hopt
  rcases hopt with ⟨⟨hpow, hzf⟩, hmin⟩
  rw [powerFeasible_iff] at hpow
  let D : Finset (Fin L) := maxPowerSet P b
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    Submodule.span ℂ (Set.range fun ℓ : D ↦ conjVec (h ℓ.1))
  rcases Submodule.exists_add_mem_mem_orthogonal (K := K) m with ⟨mK, hmK, mPerp, hmPerp, hm_eq⟩
  have hortho_bil : ∀ ℓ : D, bilinearPair mPerp (h ℓ.1) = 0 := fun ℓ ↦ by
    rw [bilinearPair_eq_inner_conjVec_right]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self ℓ)) hmPerp
  have hmPerp_zero : mPerp = 0 := by
    by_contra hne_perp
    let off : Finset (Fin L) := Finset.univ.filter fun ℓ ↦ ℓ ∉ D ∧ phi ℓ ≠ 0
    have hδ_pos : ∀ ℓ ∈ off,
        0 < (‖bilinearPair m (h ℓ)‖ * Real.sqrt P - ‖phi ℓ‖) /
          (Real.sqrt P * (‖bilinearPair mPerp (h ℓ)‖ + 1)) := by
      intro ℓ hℓ
      simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      rcases hℓ with ⟨hnotD, hphiℓ⟩
      have hb_lt : ‖b ℓ‖ ^ 2 < P :=
        lt_of_le_of_ne (hpow ℓ) (by simpa [D] using hnotD)
      have hb_norm_lt : ‖b ℓ‖ < Real.sqrt P := by
        rw [← Real.sqrt_sq (norm_nonneg (b ℓ))]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hb_lt
      have ha_ne : bilinearPair m (h ℓ) ≠ 0 := fun ha0 ↦
        hphiℓ (by have heq := hzf ℓ; rw [ha0, zero_mul] at heq; exact heq.symm)
      have ha_pos : 0 < ‖bilinearPair m (h ℓ)‖ := norm_pos_iff.2 ha_ne
      have hphi_eq : ‖phi ℓ‖ = ‖bilinearPair m (h ℓ)‖ * ‖b ℓ‖ := by rw [← hzf ℓ, norm_mul]
      have hnum_pos : 0 < ‖bilinearPair m (h ℓ)‖ * Real.sqrt P - ‖phi ℓ‖ := by
        rw [hphi_eq]; nlinarith
      have hden_pos : 0 < Real.sqrt P * (‖bilinearPair mPerp (h ℓ)‖ + 1) :=
        mul_pos (Real.sqrt_pos.2 hP) (by linarith [norm_nonneg (bilinearPair mPerp (h ℓ))])
      exact div_pos hnum_pos hden_pos
    let δ : ℝ :=
      if hoff : off.Nonempty then
        min (1 / 2)
          (off.inf' hoff fun ℓ ↦
            (‖bilinearPair m (h ℓ)‖ * Real.sqrt P - ‖phi ℓ‖) /
              (Real.sqrt P * (‖bilinearPair mPerp (h ℓ)‖ + 1)))
      else 1 / 2
    have hδ_gt : 0 < δ := by
      dsimp [δ]; split_ifs with hoff
      · exact lt_min (by norm_num) ((Finset.lt_inf'_iff hoff).2 hδ_pos)
      · norm_num
    have hδ_le_half : δ ≤ 1 / 2 := by
      dsimp [δ]; split_ifs with hoff
      · exact min_le_left _ _
      · exact le_rfl
    let t : ℝ := 1 - δ / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt_one : t < 1 := by dsimp [t]; linarith
    have h1mt_lt_δ : 1 - t < δ := by dsimp [t]; linarith
    let m' : EuclideanSpace ℂ (Fin N) := mK + (t : ℂ) • mPerp
    let b' : Fin L → ℂ := fun ℓ ↦
      if ℓ ∈ D then b ℓ
      else if phi ℓ = 0 then 0
      else phi ℓ / bilinearPair m' (h ℓ)
    have hm'_bil : ∀ ℓ : Fin L,
        bilinearPair m' (h ℓ) =
          bilinearPair m (h ℓ) - ((1 - t : ℝ) : ℂ) * bilinearPair mPerp (h ℓ) := by
      intro ℓ
      have hm'_eq : m' = m - ((1 - t : ℝ) : ℂ) • mPerp := by
        dsimp [m']; rw [hm_eq]; module
      rw [hm'_eq, bilinearPair_sub_left, bilinearPair_smul_left]
    have hlower : ∀ ℓ ∈ off, ‖phi ℓ‖ / Real.sqrt P ≤ ‖bilinearPair m' (h ℓ)‖ := by
      intro ℓ hℓ_off
      have hδ_le : δ ≤ (‖bilinearPair m (h ℓ)‖ * Real.sqrt P - ‖phi ℓ‖) /
          (Real.sqrt P * (‖bilinearPair mPerp (h ℓ)‖ + 1)) := by
        dsimp [δ]; split_ifs with hoff
        · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hℓ_off)
        · exact False.elim (hoff ⟨ℓ, hℓ_off⟩)
      have h1mt_nonneg : 0 ≤ 1 - t := by linarith
      have hden_pos : 0 < Real.sqrt P * (‖bilinearPair mPerp (h ℓ)‖ + 1) :=
        mul_pos (Real.sqrt_pos.2 hP) (by linarith [norm_nonneg (bilinearPair mPerp (h ℓ))])
      have hstep1 :
          (1 - t) * ‖bilinearPair mPerp (h ℓ)‖ ≤
            (‖bilinearPair m (h ℓ)‖ * Real.sqrt P - ‖phi ℓ‖) / Real.sqrt P := by
        have hmul : (1 - t) * (Real.sqrt P * (‖bilinearPair mPerp (h ℓ)‖ + 1)) ≤
            ‖bilinearPair m (h ℓ)‖ * Real.sqrt P - ‖phi ℓ‖ :=
          (le_div_iff₀ hden_pos).1 (le_trans (le_of_lt h1mt_lt_δ) hδ_le)
        rw [le_div_iff₀ (Real.sqrt_pos.2 hP)]
        nlinarith [norm_nonneg (bilinearPair mPerp (h ℓ)), Real.sqrt_pos.2 hP]
      rw [hm'_bil ℓ]
      have hrev := norm_sub_norm_le (bilinearPair m (h ℓ))
        (((1 - t : ℝ) : ℂ) * bilinearPair mPerp (h ℓ))
      rw [norm_mul, Complex.norm_of_nonneg h1mt_nonneg] at hrev
      have hdiv :
          (‖bilinearPair m (h ℓ)‖ * Real.sqrt P - ‖phi ℓ‖) / Real.sqrt P =
            ‖bilinearPair m (h ℓ)‖ - ‖phi ℓ‖ / Real.sqrt P := by
        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt (Real.sqrt_pos.2 hP))]
      linarith
    have hzf' : IsZFFeasible h phi P m' b' := by
      rw [isZFFeasible_iff, powerFeasible_iff]
      refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
      · dsimp [b']
        split_ifs with hℓD hphiℓ
        · exact hpow ℓ
        · simp [le_of_lt hP]
        · have hlow := hlower ℓ (by simp [off, hℓD, hphiℓ])
          have hbil'_pos : 0 < ‖bilinearPair m' (h ℓ)‖ :=
            lt_of_lt_of_le (div_pos (norm_pos_iff.2 hphiℓ) (Real.sqrt_pos.2 hP)) hlow
          rw [norm_div, div_pow, div_le_iff₀ (sq_pos_of_pos hbil'_pos)]
          have hmul_le : ‖phi ℓ‖ ≤ ‖bilinearPair m' (h ℓ)‖ * Real.sqrt P :=
            (div_le_iff₀ (Real.sqrt_pos.2 hP)).1 hlow
          have hsq := pow_le_pow_left₀ (norm_nonneg (phi ℓ)) hmul_le 2
          rw [mul_pow, Real.sq_sqrt (le_of_lt hP), mul_comm] at hsq
          exact hsq
      · dsimp [b']
        split_ifs with hℓD hphiℓ
        · rw [hm'_bil ℓ, hortho_bil ⟨ℓ, hℓD⟩, mul_zero, sub_zero, hzf ℓ]
        · rw [mul_zero, hphiℓ]
        · have hlow := hlower ℓ (by simp [off, hℓD, hphiℓ])
          have hbil'_ne : bilinearPair m' (h ℓ) ≠ 0 := by
            intro h0
            have hpos := div_pos (norm_pos_iff.2 hphiℓ) (Real.sqrt_pos.2 hP)
            rw [h0, norm_zero] at hlow
            linarith
          exact mul_div_cancel₀ _ hbil'_ne
    have hreal : (t • mPerp : EuclideanSpace ℂ (Fin N)) = (t : ℂ) • mPerp := rfl
    have hortho_m : ⟪mK, mPerp⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hmK hmPerp
    have hortho_m' : ⟪mK, t • mPerp⟫_ℂ = 0 := by
      rw [hreal, inner_smul_right, hortho_m, mul_zero]
    have hnorm_m : ‖m‖ ^ 2 = ‖mK‖ ^ 2 + ‖mPerp‖ ^ 2 := by
      rw [hm_eq, norm_sq_add_of_inner_eq_zero hortho_m]
    have hnorm_m' : ‖m'‖ ^ 2 = ‖mK‖ ^ 2 + t ^ 2 * ‖mPerp‖ ^ 2 := by
      have hm'_real : m' = mK + t • mPerp := congrArg (mK + ·) hreal
      rw [hm'_real, norm_sq_add_of_inner_eq_zero hortho_m', norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos), mul_pow]
    have hperp_sq_pos : 0 < ‖mPerp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne_perp)
    have ht_sq_lt : t ^ 2 < 1 := by nlinarith
    have hnorm_lt : ‖m'‖ ^ 2 < ‖m‖ ^ 2 := by
      rw [hnorm_m, hnorm_m']; nlinarith
    exact not_lt_of_ge (hmin m' b' hzf') hnorm_lt
  have hm_mem : m ∈ K := by
    rw [hm_eq, hmPerp_zero, add_zero]; exact hmK
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm_mem with ⟨α, hα⟩
  exact ⟨α, hα.symm⟩

/-- Lemma 5 (`lemma_zf_m`, repaired for phase freedom and Gram invertibility): when the active
channel columns on `D := maxPowerSet P b` are linearly independent, any optimal ZF receiver equals
`subsetReceiver h phi P 0 D u` for the unit phases `u ℓ := b ℓ.1 / √P`, and its aggregation error
equals `(σ² / P) Re(vᴴ (H_Dᵀ H_D*)⁻¹ v)` where `v ℓ = star (u ℓ) * φ_ℓ`. -/
theorem lemma_zf_m_closed_form
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsZFOptimal h phi P m b) (hP : 0 < P)
    (hli : LinearIndependent ℂ (fun x : maxPowerSet P b ↦ h x.1)) :
    let D := maxPowerSet P b
    let u : D → ℂ := fun ℓ ↦ b ℓ.1 / (Real.sqrt P : ℂ)
    let v : D → ℂ := fun ℓ ↦ star (u ℓ) * phi ℓ.1
    m = subsetReceiver h phi P 0 D u ∧
      aggrError h phi σSq m b = (σSq / P) * (star v ⬝ᵥ ((gramConj h D)⁻¹ *ᵥ v)).re := by
  dsimp only
  let D : Finset (Fin L) := maxPowerSet P b
  let u : D → ℂ := fun ℓ ↦ b ℓ.1 / (Real.sqrt P : ℂ)
  let v : D → ℂ := fun ℓ ↦ star (u ℓ) * phi ℓ.1
  rcases zf_span_conjVec_of_isZFOptimal hopt hP with ⟨α, hm_sum⟩
  rw [isZFOptimal_iff, isZFFeasible_iff] at hopt
  rcases hopt with ⟨⟨hpow, hzf⟩, hmin⟩
  have hu_norm : ∀ ℓ : D, ‖u ℓ‖ = 1 := by
    intro ℓ
    have hℓP : ‖b ℓ.1‖ ^ 2 = P := mem_maxPowerSet.1 ℓ.2
    have hbnorm : ‖b ℓ.1‖ = Real.sqrt P := by rw [← hℓP, Real.sqrt_sq (norm_nonneg _)]
    dsimp [u]
    rw [norm_div, hbnorm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
      div_self (ne_of_gt (Real.sqrt_pos.2 hP))]
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hP))
  have hb_eq : ∀ ℓ : D, b ℓ.1 = (Real.sqrt P : ℂ) * u ℓ := fun ℓ ↦ by
    dsimp [u]; exact (mul_div_cancel₀ _ hsqrt_ne).symm
  have hgram_eq : gramConj h D *ᵥ α = (1 / (Real.sqrt P : ℂ)) • v := by
    ext i
    have hbil_i : bilinearPair m (h i.1) = ∑ j : D, α j * ⟪h j.1, h i.1⟫_ℂ := by
      rw [hm_sum, bilinearPair_sum_left]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [bilinearPair_smul_left, bilinearPair_conjVec_left]
    have hmul_i : bilinearPair m (h i.1) * ((Real.sqrt P : ℂ) * u i) = phi i.1 := by
      rw [← hb_eq i]; exact hzf i.1
    have hbil_val : bilinearPair m (h i.1) = (1 / (Real.sqrt P : ℂ)) * v i := by
      dsimp [v]
      have hu1 : u i * star (u i) = 1 := unit_mul_star (hu_norm i)
      calc
        bilinearPair m (h i.1)
          = bilinearPair m (h i.1) *
              (((Real.sqrt P : ℂ) * (1 / (Real.sqrt P : ℂ))) * (u i * star (u i))) := by
            rw [mul_one_div_cancel hsqrt_ne, hu1, mul_one, mul_one]
        _ = (bilinearPair m (h i.1) * ((Real.sqrt P : ℂ) * u i)) *
              ((1 / (Real.sqrt P : ℂ)) * star (u i)) := by ring
        _ = (1 / (Real.sqrt P : ℂ)) * (star (u i) * phi i.1) := by rw [hmul_i]; ring
    simp only [Matrix.mulVec, dotProduct, gramConj_apply, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply, Pi.smul_apply, smul_eq_mul] at hbil_i ⊢
    rw [← hbil_val, hbil_i]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hunit : IsUnit (gramConj h D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramConj_of_linearIndependent hli)
  have hα_eq : α = (1 / (Real.sqrt P : ℂ)) • ((gramConj h D)⁻¹ *ᵥ v) := by
    calc
      α = ((gramConj h D)⁻¹ * gramConj h D) *ᵥ α := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (gramConj h D)⁻¹ *ᵥ (gramConj h D *ᵥ α) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (1 / (Real.sqrt P : ℂ)) • ((gramConj h D)⁻¹ *ᵥ v) := by
          rw [hgram_eq, Matrix.mulVec_smul]
  have hm_eq : m = subsetReceiver h phi P 0 D u := by
    rw [subsetReceiver_zero_eq_sum, hm_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_eq, Pi.smul_apply, smul_eq_mul]
  refine ⟨hm_eq, ?_⟩
  rw [aggrError_of_isZFFeasible (isZFFeasible_iff.mpr ⟨hpow, hzf⟩) σSq, hm_eq,
    norm_sq_subsetReceiver_zero phi hP hli u]
  change σSq * (1 / P * (star v ⬝ᵥ ((gramConj h D)⁻¹ *ᵥ v)).re) =
    σSq / P * (star v ⬝ᵥ ((gramConj h D)⁻¹ *ᵥ v)).re
  ring

/-- Fixed-phase (`b ℓ = √P` on `maxPowerSet P b`) specialization of `lemma_zf_m_closed_form`. -/
theorem lemma_zf_m_fixedPhase
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsZFOptimal h phi P m b) (hP : 0 < P)
    (hli : LinearIndependent ℂ (fun x : maxPowerSet P b ↦ h x.1))
    (hphase : ∀ ℓ ∈ maxPowerSet P b, b ℓ = (Real.sqrt P : ℂ)) :
    let D := maxPowerSet P b
    let phiD : D → ℂ := fun ℓ ↦ phi ℓ.1
    m = zfSubsetReceiver h phi P D ∧
      aggrError h phi σSq m b = (σSq / P) * (star phiD ⬝ᵥ ((gramConj h D)⁻¹ *ᵥ phiD)).re := by
  dsimp only
  have hcf := lemma_zf_m_closed_form (σSq := σSq) hopt hP hli
  dsimp only at hcf
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hP))
  have hu_one : ∀ ℓ : maxPowerSet P b, b ℓ.1 / (Real.sqrt P : ℂ) = 1 := fun ℓ ↦ by
    rw [hphase ℓ.1 ℓ.2, div_self hsqrt_ne]
  simp only [hu_one, star_one, one_mul] at hcf
  exact ⟨by rw [zfSubsetReceiver_def]; exact hcf.1, hcf.2⟩

end ExistenceAndSupport

section SubsetSelection

variable {N L : ℕ}

/-- Canonical scaling coefficients `b_ℓ` associated with subset `S`, unit phases `u : S → ℂ`,
and subset receiver `m = subsetReceiver h phi P 0 S u`. -/
noncomputable def zfSubsetScaling (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) (u : S → ℂ) (ℓ : Fin L) : ℂ :=
  if hℓ : ℓ ∈ S then (Real.sqrt P : ℂ) * u ⟨ℓ, hℓ⟩
  else phi ℓ / bilinearPair (subsetReceiver h phi P 0 S u) (h ℓ)

lemma zfSubsetScaling_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) (u : S → ℂ) (ℓ : Fin L) :
    zfSubsetScaling h phi P S u ℓ =
      if hℓ : ℓ ∈ S then (Real.sqrt P : ℂ) * u ⟨ℓ, hℓ⟩
      else phi ℓ / bilinearPair (subsetReceiver h phi P 0 S u) (h ℓ) := by
  rfl

@[simp]
lemma zfSubsetScaling_apply_mem (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) {S : Finset (Fin L)} (u : S → ℂ) {ℓ : Fin L} (hℓ : ℓ ∈ S) :
    zfSubsetScaling h phi P S u ℓ = (Real.sqrt P : ℂ) * u ⟨ℓ, hℓ⟩ := by
  rw [zfSubsetScaling_def]; split_ifs; rfl

@[simp]
lemma zfSubsetScaling_apply_notMem (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) {S : Finset (Fin L)} (u : S → ℂ) {ℓ : Fin L} (hℓ : ℓ ∉ S) :
    zfSubsetScaling h phi P S u ℓ =
      phi ℓ / bilinearPair (subsetReceiver h phi P 0 S u) (h ℓ) := by
  rw [zfSubsetScaling_def]; split_ifs; rfl

/-- Subset ZF subproblem optimality and uniqueness: among all receivers `m` satisfying the ZF
equations on `S` with full-power scalings `b ℓ = √P * u ℓ` (`‖u ℓ‖ = 1`),
`subsetReceiver h phi P 0 S u` is the unique minimum-norm receiver. -/
theorem lemFeasibleZF_subproblem
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    {S : Finset (Fin L)} (hli : LinearIndependent ℂ (fun x : S ↦ h x.1))
    {u : S → ℂ} (hu : ∀ ℓ : S, ‖u ℓ‖ = 1) (hP : 0 < P) :
    let mStar := subsetReceiver h phi P 0 S u
    (∀ ℓ : S, bilinearPair mStar (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) = phi ℓ.1) ∧
      ∀ m : EuclideanSpace ℂ (Fin N),
        (∀ ℓ : S, bilinearPair m (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) = phi ℓ.1) →
          ‖mStar‖ ^ 2 ≤ ‖m‖ ^ 2 ∧ (‖m‖ ^ 2 ≤ ‖mStar‖ ^ 2 → m = mStar) := by
  dsimp only
  let mStar := subsetReceiver h phi P 0 S u
  have hsat : ∀ ℓ : S, bilinearPair mStar (h ℓ.1) * ((Real.sqrt P : ℂ) * u ℓ) = phi ℓ.1 :=
    fun ℓ ↦ bilinearPair_subsetReceiver_zero_eq_phi phi hP hli hu ℓ
  refine ⟨hsat, fun m hm ↦ ?_⟩
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hP))
  have hu_ne : ∀ ℓ : S, u ℓ ≠ 0 := fun ℓ ↦ norm_pos_iff.1 (by simp [hu ℓ])
  have hdiff_bil : ∀ ℓ : S, bilinearPair (m - mStar) (h ℓ.1) = 0 := fun ℓ ↦ by
    rw [bilinearPair_sub_left, sub_eq_zero]
    exact mul_right_cancel₀ (mul_ne_zero hsqrt_ne (hu_ne ℓ)) ((hm ℓ).trans (hsat ℓ).symm)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    Submodule.span ℂ (Set.range fun ℓ : S ↦ conjVec (h ℓ.1))
  have hdiff_ortho : m - mStar ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ ?_) (fun c y _ hy ↦ ?_) hx
    · rintro _ ⟨ℓ, rfl⟩
      rw [← bilinearPair_eq_inner_conjVec_right, hdiff_bil ℓ]
    · rw [inner_add_left, hy, hz, add_zero]
    · rw [inner_smul_left, hy, mul_zero]
  have hinner : ⟪mStar, m - mStar⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (subsetReceiver_zero_mem_span h phi P S u) hdiff_ortho
  have hpyth : ‖m‖ ^ 2 = ‖mStar‖ ^ 2 + ‖m - mStar‖ ^ 2 := by
    conv_lhs => rw [(add_sub_cancel mStar m).symm]
    exact norm_sq_add_of_inner_eq_zero hinner
  refine ⟨by linarith [sq_nonneg ‖m - mStar‖], fun hle ↦ ?_⟩
  have hdiff_sq : ‖m - mStar‖ ^ 2 = 0 := by linarith [sq_nonneg ‖m - mStar‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))

/-- Lemma 6 (`lemFeasibleZF`, repaired): characterization of ZF feasibility for the subset
receiver `subsetReceiver h phi P 0 S u` together with `zfSubsetScaling h phi P S u`. -/
theorem lemFeasibleZF_unique
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    {S : Finset (Fin L)} (hli : LinearIndependent ℂ (fun x : S ↦ h x.1))
    {u : S → ℂ} (hu : ∀ ℓ : S, ‖u ℓ‖ = 1) (hP : 0 < P) :
    IsZFFeasible h phi P (subsetReceiver h phi P 0 S u) (zfSubsetScaling h phi P S u) ↔
      ∀ ℓ ∉ S, ‖phi ℓ‖ ^ 2 ≤ P * ‖bilinearPair (subsetReceiver h phi P 0 S u) (h ℓ)‖ ^ 2 := by
  let mStar := subsetReceiver h phi P 0 S u
  have hsub := (lemFeasibleZF_subproblem (phi := phi) hli hu hP).1
  constructor
  · intro hzf ℓ hℓ
    rw [isZFFeasible_iff, powerFeasible_iff] at hzf
    have hpow := hzf.1 ℓ
    have heq := hzf.2 ℓ
    rw [zfSubsetScaling_apply_notMem h phi P u hℓ] at hpow heq
    by_cases hphiℓ : phi ℓ = 0
    · simp [hphiℓ, mul_nonneg (le_of_lt hP) (sq_nonneg _)]
    · have hbil_ne : bilinearPair mStar (h ℓ) ≠ 0 := by
        intro h0
        rw [h0, div_zero, mul_zero] at heq
        exact hphiℓ heq.symm
      rw [norm_div, div_pow, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hbil_ne))] at hpow
      linarith
  · intro hout
    rw [isZFFeasible_iff, powerFeasible_iff]
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · by_cases hℓ : ℓ ∈ S
      · rw [zfSubsetScaling_apply_mem h phi P u hℓ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg P), hu ⟨ℓ, hℓ⟩, mul_one,
          Real.sq_sqrt (le_of_lt hP)]
      · rw [zfSubsetScaling_apply_notMem h phi P u hℓ]
        by_cases hphiℓ : phi ℓ = 0
        · simp [hphiℓ, le_of_lt hP]
        · have hle := hout ℓ hℓ
          have hbil_ne : bilinearPair mStar (h ℓ) ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hle
            linarith [sq_pos_of_pos (norm_pos_iff.2 hphiℓ)]
          rw [norm_div, div_pow, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hbil_ne))]
          linarith
    · by_cases hℓ : ℓ ∈ S
      · rw [zfSubsetScaling_apply_mem h phi P u hℓ]; exact hsub ⟨ℓ, hℓ⟩
      · rw [zfSubsetScaling_apply_notMem h phi P u hℓ]
        by_cases hphiℓ : phi ℓ = 0
        · simp [hphiℓ]
        · have hle := hout ℓ hℓ
          have hbil_ne : bilinearPair mStar (h ℓ) ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hle
            linarith [sq_pos_of_pos (norm_pos_iff.2 hphiℓ)]
          exact mul_div_cancel₀ _ hbil_ne

/-- Fixed-phase (`u = 1`, `m = zfSubsetReceiver h phi P S`) feasibility equivalence. -/
theorem zfSubsetReceiver_isZFFeasible_iff
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    {S : Finset (Fin L)} (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) (hP : 0 < P) :
    IsZFFeasible h phi P (zfSubsetReceiver h phi P S) (zfSubsetScaling h phi P S (fun _ ↦ 1)) ↔
      ∀ ℓ ∉ S, ‖phi ℓ‖ ^ 2 ≤ P * ‖bilinearPair (zfSubsetReceiver h phi P S) (h ℓ)‖ ^ 2 := by
  rw [zfSubsetReceiver_def]
  exact lemFeasibleZF_unique hli (fun _ ↦ norm_one) hP

/-- Full-set feasibility (`S = Finset.univ`, Section IV-A): when all channel columns are linearly
independent and `0 < P`, `zfSubsetReceiver h phi P Finset.univ` with `b_ℓ = √P` is always ZF
feasible. -/
theorem zf_univ_isZFFeasible
    {h : Fin L → EuclideanSpace ℂ (Fin N)} (phi : Fin L → ℂ) {P : ℝ}
    (hli : LinearIndependent ℂ h) (hP : 0 < P) :
    IsZFFeasible h phi P (zfSubsetReceiver h phi P Finset.univ) (fun _ ↦ (Real.sqrt P : ℂ)) := by
  have hli_univ : LinearIndependent ℂ (fun x : (Finset.univ : Finset (Fin L)) ↦ h x.1) :=
    hli.comp (fun x : (Finset.univ : Finset (Fin L)) ↦ x.1) Subtype.val_injective
  have hfeas := (zfSubsetReceiver_isZFFeasible_iff (phi := phi) hli_univ hP).2 (by simp)
  have hscale : zfSubsetScaling h phi P Finset.univ (fun _ ↦ 1) = fun _ ↦ (Real.sqrt P : ℂ) := by
    ext ℓ; simp
  rwa [hscale] at hfeas

/-- Remark 1 (`remark1`): any subset `S` whose channel vectors are linearly independent in `ℂ^N`
satisfies `|S| ≤ N`. -/
theorem card_le_of_linearIndependent
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {S : Finset (Fin L)}
    (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) :
    S.card ≤ N := by
  have hcard := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at hcard

end SubsetSelection

section ClosedFormAndTwoSet

variable {N L : ℕ}

/-- Theorem 1 (`th1`): if `s` has minimum channel norm (`h s ≠ 0`) and also minimizes
`‖g ℓ‖ = ‖⟪h s, h ℓ⟫_ℂ / φ_ℓ‖`, then the rank-one matched receiver
`mStar = (φ_s / (√P ‖h_s‖²)) conjVec(h_s)` is ZF optimal with
`maxPowerSet P bStar = {ℓ | ‖g ℓ‖ = ‖g s‖}`, and every optimal ZF solution achieves the same
minimum norm and maximum-power subset. -/
theorem th1_zf_closed_form
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ} {s : Fin L}
    (hP : 0 < P) (hs_ne : h s ≠ 0) (hphi : ∀ ℓ : Fin L, phi ℓ ≠ 0)
    (hmin_g : ∀ ℓ : Fin L, ‖⟪h s, h s⟫_ℂ / phi s‖ ≤ ‖⟪h s, h ℓ⟫_ℂ / phi ℓ‖) :
    let g : Fin L → ℂ := fun ℓ ↦ ⟪h s, h ℓ⟫_ℂ / phi ℓ
    let mStar : EuclideanSpace ℂ (Fin N) :=
      (phi s / ((Real.sqrt P : ℂ) * (‖h s‖ ^ 2 : ℂ))) • conjVec (h s)
    let bStar : Fin L → ℂ := fun ℓ ↦ phi ℓ / bilinearPair mStar (h ℓ)
    IsZFOptimal h phi P mStar bStar ∧
      maxPowerSet P bStar = Finset.univ.filter (fun ℓ ↦ ‖g ℓ‖ = ‖g s‖) ∧
      ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
        IsZFOptimal h phi P m' b' →
          maxPowerSet P b' = Finset.univ.filter (fun ℓ ↦ ‖g ℓ‖ = ‖g s‖) ∧
            ‖m'‖ ^ 2 = ‖mStar‖ ^ 2 ∧
            m' = (phi s / (b' s * (‖h s‖ ^ 2 : ℂ))) • conjVec (h s) := by
  classical
  dsimp only
  let g : Fin L → ℂ := fun ℓ ↦ ⟪h s, h ℓ⟫_ℂ / phi ℓ
  let mStar : EuclideanSpace ℂ (Fin N) :=
    (phi s / ((Real.sqrt P : ℂ) * (‖h s‖ ^ 2 : ℂ))) • conjVec (h s)
  let bStar : Fin L → ℂ := fun ℓ ↦ phi ℓ / bilinearPair mStar (h ℓ)
  have hhs_pos : 0 < ‖h s‖ := norm_pos_iff.2 hs_ne
  have hhs_sq_pos : 0 < ‖h s‖ ^ 2 := sq_pos_of_pos hhs_pos
  have hhs_sq_ne : (‖h s‖ ^ 2 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hhs_sq_pos)
  have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_pos)
  have hgs_eq : g s = (‖h s‖ ^ 2 : ℂ) / phi s := by
    dsimp [g]; rw [inner_self_eq_norm_sq_to_K]; simp
  have hgs_norm : ‖g s‖ = ‖h s‖ ^ 2 / ‖phi s‖ := by
    rw [hgs_eq, norm_div, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hhs_sq_pos)]
  have hgs_pos : 0 < ‖g s‖ := by
    rw [hgs_norm]; exact div_pos hhs_sq_pos (norm_pos_iff.2 (hphi s))
  have hg_pos : ∀ ℓ : Fin L, 0 < ‖g ℓ‖ := fun ℓ ↦ lt_of_lt_of_le hgs_pos (hmin_g ℓ)
  have hinner_ne : ∀ ℓ : Fin L, ⟪h s, h ℓ⟫_ℂ ≠ 0 := by
    intro ℓ h0
    have : ‖g ℓ‖ = 0 := by simp [g, h0]
    linarith [hg_pos ℓ]
  have hbilStar : ∀ ℓ : Fin L,
      bilinearPair mStar (h ℓ) = (phi s / ((Real.sqrt P : ℂ) * (‖h s‖ ^ 2 : ℂ))) * ⟪h s, h ℓ⟫_ℂ :=
    fun ℓ ↦ by dsimp [mStar]; rw [bilinearPair_smul_left, bilinearPair_conjVec_left]
  have hbilStar_ne : ∀ ℓ : Fin L, bilinearPair mStar (h ℓ) ≠ 0 := fun ℓ ↦ by
    rw [hbilStar ℓ]
    exact mul_ne_zero (div_ne_zero (hphi s) (mul_ne_zero hsqrt_ne hhs_sq_ne)) (hinner_ne ℓ)
  have hbStar_eq : ∀ ℓ : Fin L, bStar ℓ = (Real.sqrt P : ℂ) * (g s / g ℓ) := by
    intro ℓ
    dsimp [bStar, g]
    rw [hbilStar ℓ, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]
    have hphis := hphi s; have hphiℓ := hphi ℓ; have hinn := hinner_ne ℓ
    field_simp [hphis, hphiℓ, hinn, hsqrt_ne, hhs_sq_ne]
  have hbStar_norm_sq : ∀ ℓ : Fin L, ‖bStar ℓ‖ ^ 2 = P * (‖g s‖ / ‖g ℓ‖) ^ 2 := fun ℓ ↦ by
    rw [hbStar_eq ℓ, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsqrt_pos), mul_pow, Real.sq_sqrt (le_of_lt hP)]
  have hzfStar : IsZFFeasible h phi P mStar bStar := by
    rw [isZFFeasible_iff, powerFeasible_iff]
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ mul_div_cancel₀ _ (hbilStar_ne ℓ)⟩
    rw [hbStar_norm_sq ℓ]
    have hdiv_le : ‖g s‖ / ‖g ℓ‖ ≤ 1 := (div_le_one (hg_pos ℓ)).2 (hmin_g ℓ)
    have hsq_le : (‖g s‖ / ‖g ℓ‖) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg (le_of_lt hgs_pos) (le_of_lt (hg_pos ℓ))]
    nlinarith
  have hmStar_norm : ‖mStar‖ = ‖phi s‖ / (Real.sqrt P * ‖h s‖) := by
    dsimp [mStar]
    rw [norm_smul, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsqrt_pos), ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hhs_sq_pos), norm_conjVec]
    field_simp [ne_of_gt hsqrt_pos, ne_of_gt hhs_pos]
  have hlb : ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
      IsZFFeasible h phi P m' b' → ‖mStar‖ ≤ ‖m'‖ := by
    intro m' b' hzf'
    rw [isZFFeasible_iff, powerFeasible_iff] at hzf'
    have hphis_eq : ‖phi s‖ = ‖bilinearPair m' (h s)‖ * ‖b' s‖ := by rw [← hzf'.2 s, norm_mul]
    have hprod : ‖phi s‖ ≤ ‖m'‖ * (‖h s‖ * Real.sqrt P) := by
      calc
        ‖phi s‖ = ‖bilinearPair m' (h s)‖ * ‖b' s‖ := hphis_eq
        _ ≤ (‖m'‖ * ‖h s‖) * Real.sqrt P :=
          mul_le_mul (norm_bilinearPair_le m' (h s)) (Real.le_sqrt_of_sq_le (hzf'.1 s))
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖m'‖ * (‖h s‖ * Real.sqrt P) := by ring
    rw [hmStar_norm, div_le_iff₀ (mul_pos hsqrt_pos hhs_pos)]
    linarith
  have hoptStar : IsZFOptimal h phi P mStar bStar :=
    isZFOptimal_iff.mpr
      ⟨hzfStar, fun m' b' hzf' ↦ pow_le_pow_left₀ (norm_nonneg mStar) (hlb m' b' hzf') 2⟩
  have hmaxStar : maxPowerSet P bStar = Finset.univ.filter (fun ℓ ↦ ‖g ℓ‖ = ‖g s‖) := by
    ext ℓ
    simp only [mem_maxPowerSet, hbStar_norm_sq ℓ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq, div_self (ne_of_gt hgs_pos)]; ring⟩
    have hsq1 : (‖g s‖ / ‖g ℓ‖) ^ 2 = 1 := by have hPne : P ≠ 0 := ne_of_gt hP; nlinarith
    have hdiv1 : ‖g s‖ / ‖g ℓ‖ = 1 := by
      nlinarith [div_nonneg (le_of_lt hgs_pos) (le_of_lt (hg_pos ℓ))]
    exact ((div_eq_one_iff_eq (ne_of_gt (hg_pos ℓ))).1 hdiv1).symm
  refine ⟨hoptStar, hmaxStar, fun m' b' hopt' ↦ ?_⟩
  rw [isZFOptimal_iff, isZFFeasible_iff, powerFeasible_iff] at hopt'
  rcases hopt' with ⟨⟨hpow', hzf'⟩, hmin'⟩
  have hnorm_sq_eq : ‖m'‖ ^ 2 = ‖mStar‖ ^ 2 :=
    le_antisymm (hmin' mStar bStar hzfStar)
      ((isZFOptimal_iff.mp hoptStar).2 m' b'
        (isZFFeasible_iff.mpr ⟨powerFeasible_iff.mpr hpow', hzf'⟩))
  have hnorm_eq : ‖m'‖ = ‖mStar‖ := by nlinarith [norm_nonneg m', norm_nonneg mStar]
  have hm'_pos : 0 < ‖m'‖ := by
    rw [hnorm_eq, hmStar_norm]
    exact div_pos (norm_pos_iff.2 (hphi s)) (mul_pos hsqrt_pos hhs_pos)
  have hm'_ne : m' ≠ 0 := norm_pos_iff.1 hm'_pos
  have hphis_eq : ‖phi s‖ = ‖bilinearPair m' (h s)‖ * ‖b' s‖ := by rw [← hzf' s, norm_mul]
  have htop : (‖m'‖ * ‖h s‖) * Real.sqrt P = ‖phi s‖ := by
    rw [hnorm_eq, hmStar_norm]; field_simp [ne_of_gt hsqrt_pos, ne_of_gt hhs_pos]
  have hbs_norm : ‖b' s‖ = Real.sqrt P := by
    refine le_antisymm (Real.le_sqrt_of_sq_le (hpow' s)) (le_of_not_gt fun hlt ↦ ?_)
    have h1 : ‖bilinearPair m' (h s)‖ * ‖b' s‖ ≤ (‖m'‖ * ‖h s‖) * ‖b' s‖ :=
      mul_le_mul_of_nonneg_right (norm_bilinearPair_le m' (h s)) (norm_nonneg _)
    have h2 : (‖m'‖ * ‖h s‖) * ‖b' s‖ < (‖m'‖ * ‖h s‖) * Real.sqrt P :=
      mul_lt_mul_of_pos_left hlt (mul_pos hm'_pos hhs_pos)
    linarith
  have hconj_ne : conjVec m' ≠ 0 := fun h0 ↦ hm'_ne (by simpa using congrArg conjVec h0)
  have hinner_cs : ‖⟪conjVec m', h s⟫_ℂ‖ = ‖conjVec m'‖ * ‖h s‖ := by
    rw [hbs_norm] at hphis_eq
    have hcs_eq : ‖bilinearPair m' (h s)‖ = ‖m'‖ * ‖h s‖ :=
      mul_right_cancel₀ (ne_of_gt hsqrt_pos) (hphis_eq.symm.trans htop.symm)
    rwa [← bilinearPair_eq_inner_conjVec_left, norm_conjVec]
  rcases (norm_inner_eq_norm_iff (𝕜 := ℂ) hconj_ne hs_ne).1 hinner_cs with ⟨r, hr_ne, hr_eq⟩
  have hm'_col : m' = (star r)⁻¹ • conjVec (h s) := by
    rw [hr_eq, conjVec_smul, conjVec_conjVec, inv_smul_smul₀ (star_ne_zero.mpr hr_ne)]
  have hbs_ne : b' s ≠ 0 := norm_pos_iff.1 (by linarith)
  have hr_val : (star r)⁻¹ = phi s / (b' s * (‖h s‖ ^ 2 : ℂ)) := by
    have hmul_s := hzf' s
    rw [hm'_col, bilinearPair_smul_left, bilinearPair_conjVec_self] at hmul_s
    rw [eq_div_iff (mul_ne_zero hbs_ne hhs_sq_ne)]
    calc
      (star r)⁻¹ * (b' s * (‖h s‖ ^ 2 : ℂ)) = (star r)⁻¹ * (‖h s‖ ^ 2 : ℂ) * b' s := by ring
      _ = phi s := hmul_s
  have hm'_formula : m' = (phi s / (b' s * (‖h s‖ ^ 2 : ℂ))) • conjVec (h s) := by
    rw [hm'_col, hr_val]
  let u_s : ℂ := b' s / (Real.sqrt P : ℂ)
  have hus_norm : ‖u_s‖ = 1 := by
    dsimp [u_s]; rw [norm_div, hbs_norm, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsqrt_pos), div_self (ne_of_gt hsqrt_pos)]
  have hus_ne : u_s ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm'_scale : m' = u_s⁻¹ • mStar := by
    rw [hm'_formula]; dsimp [mStar, u_s]; rw [smul_smul]; congr 1
    field_simp [hbs_ne, hsqrt_ne, hhs_sq_ne]
  have hb'_scale : ∀ ℓ : Fin L, b' ℓ = u_s * bStar ℓ := fun ℓ ↦ by
    have heq₁ := hzf' ℓ; have heq₂ := (isZFFeasible_iff.mp hzfStar).2 ℓ
    rw [hm'_scale, bilinearPair_smul_left] at heq₁
    have hcancel : u_s⁻¹ * b' ℓ = bStar ℓ :=
      mul_left_cancel₀ (hbilStar_ne ℓ) (by linear_combination heq₁ - heq₂)
    calc
      b' ℓ = u_s * (u_s⁻¹ * b' ℓ) := by rw [← mul_assoc, mul_inv_cancel₀ hus_ne, one_mul]
      _ = u_s * bStar ℓ := by rw [hcancel]
  have hmax' : maxPowerSet P b' = maxPowerSet P bStar := by
    ext ℓ; simp only [mem_maxPowerSet, hb'_scale ℓ, norm_mul, hus_norm, one_mul]
  exact ⟨hmax'.trans hmaxStar, hnorm_sq_eq, hm'_formula⟩

/-- Homogeneous single-antenna specialization (`N = 1`, `φ_ℓ = φ_s`, Section IV): if `s` has
minimum channel norm (`h s ≠ 0`) and constant target `φ_ℓ = φ_s ≠ 0`, the sufficient condition of
Theorem 1 (`‖g s‖ ≤ ‖g ℓ‖`) holds automatically for all `ℓ`. -/
theorem th1_homogeneous_one_antenna
    {h : Fin L → EuclideanSpace ℂ (Fin 1)} {phi : Fin L → ℂ} {s : Fin L}
    (hmin_h : ∀ ℓ : Fin L, ‖h s‖ ≤ ‖h ℓ‖)
    (hphi_const : ∀ ℓ : Fin L, phi ℓ = phi s) :
    ∀ ℓ : Fin L, ‖⟪h s, h s⟫_ℂ / phi s‖ ≤ ‖⟪h s, h ℓ⟫_ℂ / phi ℓ‖ := by
  intro ℓ
  have hnorm_1 : ∀ x : EuclideanSpace ℂ (Fin 1), ‖x‖ = ‖x 0‖ := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton]
    exact Real.sqrt_sq (norm_nonneg _)
  have hinner_1 : ‖⟪h s, h ℓ⟫_ℂ‖ = ‖h s‖ * ‖h ℓ‖ := by
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, RCLike.inner_apply,
      norm_mul, RCLike.norm_conj]
    change ‖h ℓ 0‖ * ‖h s 0‖ = ‖h s‖ * ‖h ℓ‖
    rw [← hnorm_1 (h s), ← hnorm_1 (h ℓ), mul_comm]
  rw [hphi_const ℓ, norm_div, norm_div, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), hinner_1, sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hmin_h ℓ) (norm_nonneg _)) (norm_nonneg _)

/-- Lemma 7 (`lemm_ZF_2`, repaired for equal target magnitudes): under equal target magnitudes
`‖φ_ℓ‖ = ‖φ_s‖ > 0` where `s` minimizes `‖h_ℓ‖`, if the Theorem 1 condition fails
(`∃ k, ‖g_k‖ < ‖g_s‖`), then every optimal ZF solution has at least two devices transmitting at
maximum power `P`. -/
theorem lemm_ZF_2_card_ge_two
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ} {s : Fin L}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsZFOptimal h phi P m b) (hP : 0 < P)
    (hs_ne : h s ≠ 0) (hmin_h : ∀ ℓ : Fin L, ‖h s‖ ≤ ‖h ℓ‖)
    (hphis_ne : phi s ≠ 0) (hphi_mag : ∀ ℓ : Fin L, ‖phi ℓ‖ = ‖phi s‖)
    (hfail : ∃ k : Fin L, ‖⟪h s, h k⟫_ℂ / phi k‖ < ‖⟪h s, h s⟫_ℂ / phi s‖) :
    2 ≤ (maxPowerSet P b).card := by
  rcases hfail with ⟨k, hk_lt⟩
  have hne : (maxPowerSet P b).Nonempty :=
    (lemma4_zf_nonempty_maxPowerSet hopt hP ⟨s, hphis_ne⟩).2
  by_contra hlt2
  push Not at hlt2
  have hcard_one : (maxPowerSet P b).card = 1 :=
    le_antisymm (Nat.lt_succ_iff.1 hlt2) (Finset.one_le_card.2 hne)
  rcases Finset.card_eq_one.1 hcard_one with ⟨r, hD_eq⟩
  rcases zf_span_conjVec_of_isZFOptimal hopt hP with ⟨α, hm_sum⟩
  rw [isZFOptimal_iff, isZFFeasible_iff] at hopt
  rcases hopt with ⟨⟨hpow, hzf⟩, _⟩
  rw [powerFeasible_iff] at hpow
  have hr_mem : r ∈ maxPowerSet P b := by simp [hD_eq]
  let c : ℂ := α ⟨r, hr_mem⟩
  have hm_col : m = c • conjVec (h r) := by
    rw [hm_sum]
    have huniv : (Finset.univ : Finset (maxPowerSet P b)) = {⟨r, hr_mem⟩} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
      exact Finset.mem_singleton.1 (hD_eq ▸ x.2)
    rw [huniv, Finset.sum_singleton]
  have hbr_norm : ‖b r‖ = Real.sqrt P := by
    rw [← mem_maxPowerSet.1 hr_mem, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hhs_pos : 0 < ‖h s‖ := norm_pos_iff.2 hs_ne
  have hhr_pos : 0 < ‖h r‖ := lt_of_lt_of_le hhs_pos (hmin_h r)
  have hhr_sq_ne : (‖h r‖ ^ 2 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos hhr_pos))
  have hc_val : c = phi r / (b r * (‖h r‖ ^ 2 : ℂ)) := by
    have hmul_r := hzf r
    rw [hm_col, bilinearPair_smul_left, bilinearPair_conjVec_self] at hmul_r
    rw [eq_div_iff (mul_ne_zero (norm_pos_iff.1 (by linarith)) hhr_sq_ne)]
    calc
      c * (b r * (‖h r‖ ^ 2 : ℂ)) = c * (‖h r‖ ^ 2 : ℂ) * b r := by ring
      _ = phi r := hmul_r
  have hc_norm : ‖c‖ = ‖phi s‖ / (Real.sqrt P * ‖h r‖ ^ 2) := by
    rw [hc_val, norm_div, norm_mul, hphi_mag r, hbr_norm, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hphis_pos : 0 < ‖phi s‖ := norm_pos_iff.2 hphis_ne
  have hphis_cs :
      ‖phi s‖ ≤ ‖phi s‖ * (‖h s‖ / ‖h r‖) * (‖b s‖ / Real.sqrt P) := by
    have hmul_s := hzf s
    rw [hm_col, bilinearPair_smul_left, bilinearPair_conjVec_left] at hmul_s
    have hnorm_s : ‖phi s‖ = ‖c‖ * ‖⟪h r, h s⟫_ℂ‖ * ‖b s‖ := by rw [← hmul_s, norm_mul, norm_mul]
    calc
      ‖phi s‖ = (‖phi s‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖⟪h r, h s⟫_ℂ‖ * ‖b s‖ := by
        conv_lhs => rw [hnorm_s, hc_norm]
      _ ≤ (‖phi s‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * (‖h r‖ * ‖h s‖) * ‖b s‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
            (div_nonneg (le_of_lt hphis_pos) (by positivity))) (norm_nonneg _)
      _ = ‖phi s‖ * (‖h s‖ / ‖h r‖) * (‖b s‖ / Real.sqrt P) := by
        field_simp [ne_of_gt hsqrt_pos, ne_of_gt hhr_pos]
  have hprod_le_1 : (‖h s‖ / ‖h r‖) * (‖b s‖ / Real.sqrt P) ≤ ‖b s‖ / Real.sqrt P :=
    mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (le_of_lt hsqrt_pos))
      ((div_le_one hhr_pos).2 (hmin_h r))
  have hbs_div_ge : 1 ≤ ‖b s‖ / Real.sqrt P := by
    have hmul_le : ‖phi s‖ ≤ ‖phi s‖ * (‖b s‖ / Real.sqrt P) := by
      refine le_trans hphis_cs ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_le_1 (le_of_lt hphis_pos)
    exact (le_mul_iff_one_le_right hphis_pos).1 hmul_le
  have hbs_norm : ‖b s‖ = Real.sqrt P :=
    (div_eq_one_iff_eq (ne_of_gt hsqrt_pos)).1
      (le_antisymm ((div_le_one hsqrt_pos).2 (Real.le_sqrt_of_sq_le (hpow s))) hbs_div_ge)
  have hs_mem : s ∈ maxPowerSet P b := by
    rw [mem_maxPowerSet, hbs_norm, Real.sq_sqrt (le_of_lt hP)]
  have hrs : r = s := (Finset.mem_singleton.1 (hD_eq ▸ hs_mem)).symm
  subst hrs
  have hmul_k := hzf k
  rw [hm_col, bilinearPair_smul_left, bilinearPair_conjVec_left] at hmul_k
  have hnorm_k : ‖phi r‖ = (‖phi r‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖⟪h r, h k⟫_ℂ‖ * ‖b k‖ := by
    calc
      ‖phi r‖ = ‖phi k‖ := (hphi_mag k).symm
      _ = ‖c‖ * ‖⟪h r, h k⟫_ℂ‖ * ‖b k‖ := by rw [← hmul_k, norm_mul, norm_mul]
      _ = (‖phi r‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖⟪h r, h k⟫_ℂ‖ * ‖b k‖ := by rw [hc_norm]
  have hgs_norm : ‖⟪h r, h r⟫_ℂ / phi r‖ = ‖h r‖ ^ 2 / ‖phi r‖ := by
    rw [norm_div, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hgk_lt : ‖⟪h r, h k⟫_ℂ‖ < ‖h r‖ ^ 2 := by
    rw [norm_div, hphi_mag k, hgs_norm] at hk_lt
    exact (div_lt_div_iff_of_pos_right hphis_pos).1 hk_lt
  have hstep1 :
      (‖phi r‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖⟪h r, h k⟫_ℂ‖ * ‖b k‖ ≤
        (‖phi r‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖⟪h r, h k⟫_ℂ‖ * Real.sqrt P :=
    mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hpow k))
      (mul_nonneg (div_nonneg (le_of_lt hphis_pos) (by positivity)) (norm_nonneg _))
  have hstep2 :
      (‖phi r‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖⟪h r, h k⟫_ℂ‖ * Real.sqrt P <
        (‖phi r‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖h r‖ ^ 2 * Real.sqrt P :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hgk_lt
        (div_pos hphis_pos (mul_pos hsqrt_pos (sq_pos_of_pos hhs_pos)))) hsqrt_pos
  have halg :
      (‖phi r‖ / (Real.sqrt P * ‖h r‖ ^ 2)) * ‖h r‖ ^ 2 * Real.sqrt P = ‖phi r‖ := by
    field_simp [ne_of_gt hsqrt_pos, ne_of_gt hhs_pos]
  linarith

/-- Monotonicity of minimum receiver norm squared under subset inclusion `S₁ ⊆ S₂` with
consistent unit phases. -/
theorem norm_sq_subsetReceiver_zero_mono
    {h : Fin L → EuclideanSpace ℂ (Fin N)} (phi : Fin L → ℂ) {P : ℝ}
    {S₁ S₂ : Finset (Fin L)} (hsub : S₁ ⊆ S₂)
    (hli₂ : LinearIndependent ℂ (fun x : S₂ ↦ h x.1))
    {u₂ : S₂ → ℂ} (hu₂ : ∀ ℓ : S₂, ‖u₂ ℓ‖ = 1) (hP : 0 < P) :
    ‖subsetReceiver h phi P 0 S₁ (fun ℓ : S₁ ↦ u₂ ⟨ℓ.1, hsub ℓ.2⟩)‖ ^ 2 ≤
      ‖subsetReceiver h phi P 0 S₂ u₂‖ ^ 2 := by
  let u₁ : S₁ → ℂ := fun ℓ : S₁ ↦ u₂ ⟨ℓ.1, hsub ℓ.2⟩
  have hli₁ : LinearIndependent ℂ (fun x : S₁ ↦ h x.1) :=
    hli₂.comp (fun x : S₁ ↦ (⟨x.1, hsub x.2⟩ : S₂))
      (fun _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
  have hu₁ : ∀ ℓ : S₁, ‖u₁ ℓ‖ = 1 := fun ℓ ↦ hu₂ ⟨ℓ.1, hsub ℓ.2⟩
  have hsat₂ := (lemFeasibleZF_subproblem (phi := phi) hli₂ hu₂ hP).1
  have hmin₁ := (lemFeasibleZF_subproblem (phi := phi) hli₁ hu₁ hP).2
  exact (hmin₁ (subsetReceiver h phi P 0 S₂ u₂) (fun ℓ : S₁ ↦ hsat₂ ⟨ℓ.1, hsub ℓ.2⟩)).1

/-- Lemma 8 (`lemma_two_set`, repaired): if `S₁ ⊆ S₂` and both `subsetReceiver h phi P 0 S₁ u₁`
and `subsetReceiver h phi P 0 S₂ u₂` belong to feasible ZF settings with consistent phases
`u₁ ℓ = u₂ ℓ` on `S₁`, then `aggrError` on `S₁` is at most `aggrError` on `S₂`. -/
theorem lemma_two_set_zf
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S₁ S₂ : Finset (Fin L)} (hsub : S₁ ⊆ S₂)
    (hli₂ : LinearIndependent ℂ (fun x : S₂ ↦ h x.1))
    {u₂ : S₂ → ℂ} (hu₂ : ∀ ℓ : S₂, ‖u₂ ℓ‖ = 1)
    {b₁ b₂ : Fin L → ℂ} (hP : 0 < P) (hσ : 0 ≤ σSq)
    (hzf₁ :
      IsZFFeasible h phi P (subsetReceiver h phi P 0 S₁ (fun ℓ : S₁ ↦ u₂ ⟨ℓ.1, hsub ℓ.2⟩)) b₁)
    (hzf₂ : IsZFFeasible h phi P (subsetReceiver h phi P 0 S₂ u₂) b₂) :
    aggrError h phi σSq (subsetReceiver h phi P 0 S₁ (fun ℓ : S₁ ↦ u₂ ⟨ℓ.1, hsub ℓ.2⟩)) b₁ ≤
      aggrError h phi σSq (subsetReceiver h phi P 0 S₂ u₂) b₂ := by
  rw [aggrError_of_isZFFeasible hzf₁ σSq, aggrError_of_isZFFeasible hzf₂ σSq]
  exact mul_le_mul_of_nonneg_left
    (norm_sq_subsetReceiver_zero_mono phi hsub hli₂ hu₂ hP) hσ

/-- Fixed-phase (`u₂ = 1`, `zfSubsetReceiver`) specialization of `lemma_two_set_zf`. -/
theorem lemma_two_set_zf_fixedPhase
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S₁ S₂ : Finset (Fin L)} (hsub : S₁ ⊆ S₂)
    (hli₂ : LinearIndependent ℂ (fun x : S₂ ↦ h x.1))
    {b₁ b₂ : Fin L → ℂ} (hP : 0 < P) (hσ : 0 ≤ σSq)
    (hzf₁ : IsZFFeasible h phi P (zfSubsetReceiver h phi P S₁) b₁)
    (hzf₂ : IsZFFeasible h phi P (zfSubsetReceiver h phi P S₂) b₂) :
    aggrError h phi σSq (zfSubsetReceiver h phi P S₁) b₁ ≤
      aggrError h phi σSq (zfSubsetReceiver h phi P S₂) b₂ := by
  simp only [zfSubsetReceiver_def] at hzf₁ hzf₂ ⊢
  exact lemma_two_set_zf hsub hli₂ (fun _ ↦ norm_one) hP hσ hzf₁ hzf₂

end ClosedFormAndTwoSet

end Papers.arxiv_2211_03449
