module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2211_04406.Capacity

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2211_04406.GaussianLowerBound
import Papers.arxiv_2211_04406.Preliminaries
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Unbounded Periodic Cube-Tiling Lower Bound

This module formalizes Section 3.2 (`\label{eqn:compare-lb-ppp}`) of `arXiv:2211.04406` under
standard Lean axioms: the exact finite-`L` unbounded average-radius multiple-packing lower bound
`(1 / 2) * log ((L - 1) / (2πe N L)) - log L / (2 * (L - 1))`, proved via uniform cube sampling,
orthogonal centering-basis volume estimation, probabilistic expurgation, and periodic
`(A √n) ℤⁿ` tiling, together with its large-`L` convergence and quantitative convergence rate.

## Main declarations

- `Papers.«arxiv-2211.04406».unboundedPPPLowerBound`, `unboundedPPPLowerBound_def`: exact
  finite-`L` unbounded average-radius lower bound
  `(1 / 2) * log ((L - 1) / (2πe N L)) - log L / (2 * (L - 1))` (`\label{eqn:compare-lb-ppp}`).
- `Papers.«arxiv-2211.04406».lb_unbounded_avgRad_periodic`: achievability of
  `unboundedPPPLowerBound N L` for both `unboundedAvgRadCapacity N L` and `unboundedCapacity N L`.
- `Papers.«arxiv-2211.04406».tendsto_unboundedPPPLowerBound_atTop`: convergence of
  `unboundedPPPLowerBound N L` to `(1 / 2) * log (1 / (2πe N))` as `L → ∞`.
- `Papers.«arxiv-2211.04406».unboundedPPPLowerBound_large_L_gap`: quantitative large-`L` gap
  showing `L ≥ ⌈(1 / ε) * log (1 / ε)⌉₊ + 1` achieves `(1 / 2) * log (1 / (2πe N)) - (5 / 2) * ε`.

## Source correspondence

Corresponds to Section 3.2 (`\label{eqn:compare-lb-ppp}`) of `arXiv:2211.04406`.
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Private Helpers: Arithmetic and `EReal` Limit Plumbing -/

private lemma log_div_le_half_ll {x : ℝ} (hx : 0 < x) : Real.log x / x ≤ 1 / 2 := by
  have hlog := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at hlog
  rw [div_le_iff₀ hx]; linarith [Real.log_le_sub_one_of_pos two_pos]

private lemma log_two_gt_half_ll : (1 / 2 : ℝ) < Real.log 2 := by
  have h : (3 / 4 : ℝ) ≤ Real.exp (-((1 : ℝ) / 4)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 4))]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (-((1 : ℝ) / 4)) = -((1 : ℝ) / 2) by norm_num,
    Real.exp_neg, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (1 / 2 : ℝ)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith)

private lemma smul_closedBall_zero_one_ll {n : ℕ} {K : ℝ} (hK : 0 < K) :
    K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) K := by
  ext x; simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨K⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hK.ne',
    one_smul]⟩⟩
  · subst h; rw [norm_smul, Real.norm_of_nonneg hK.le]; nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK.le), inv_mul_le_iff₀ hK]; simpa using hx

private lemma le_limsup_ereal_of_tendsto {f : ℝ → ℝ} {g : ℝ → EReal} {R₀ : ℝ}
    (hf : Tendsto f atTop (nhds R₀)) (hle : ∀ᶠ K : ℝ in atTop, (f K : EReal) ≤ g K) :
    (R₀ : EReal) ≤ Filter.limsup g atTop := by
  have hstep : ∀ m : ℝ, m < R₀ → (m : EReal) ≤ Filter.limsup g atTop := fun m hm ↦
    Filter.le_limsup_of_frequently_le <|
      (hle.and (hf.eventually (Ioi_mem_nhds hm))).frequently.mono
        fun _ ⟨hK, hKm⟩ ↦ (EReal.coe_le_coe_iff.2 hKm.le).trans hK
  refine le_of_forall_lt fun a ha ↦ ?_
  induction a using EReal.rec with
  | bot => exact (EReal.bot_lt_coe _).trans_le (hstep (R₀ - 1) (by linarith))
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    have hr := EReal.coe_lt_coe_iff.1 ha
    exact (EReal.coe_lt_coe_iff.2 (by linarith : r < (r + R₀) / 2)).trans_le
      (hstep _ (by linarith))

private lemma tendsto_log_add_div_zero (a : ℝ) :
    Tendsto (fun K : ℝ ↦ Real.log ((K + a) / K)) atTop (nhds 0) := by
  have h1 : Tendsto (fun K : ℝ ↦ 1 + a / K) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun K : ℝ ↦ (K + a) / K) atTop (nhds 1) :=
    h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ by field_simp [hK.ne'])
  simpa [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp h2

/-! ### Private Helpers: Cube Measure and Orthogonal Centering-Basis Volume Bound -/

private def cubeBox (n : ℕ) (W : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin n, x j ∈ Icc (0 : ℝ) W}

private lemma measurableSet_cubeBox (n : ℕ) (W : ℝ) : MeasurableSet (cubeBox n W) := by
  have hpre : cubeBox n W = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Icc (0 : ℝ) W) := by
    ext x; simp only [cubeBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable

private lemma volume_cubeBox (n : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    volume (cubeBox n W) = ENNReal.ofReal (W ^ n) := by
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' cubeBox n W =
      Set.univ.pi (fun _ : Fin n ↦ Icc (0 : ℝ) W) := by
    ext x; simp only [cubeBox, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (measurableSet_cubeBox n W).nullMeasurableSet, hpre, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hW]

private noncomputable def uniformCubeMeasure (n : ℕ) (W : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (ENNReal.ofReal (W ^ n))⁻¹ • volume.restrict (cubeBox n W)

private lemma isProbabilityMeasure_uniformCubeMeasure (n : ℕ) {W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (uniformCubeMeasure n W) :=
  ⟨by rw [uniformCubeMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_cubeBox n hW.le,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hW n)).ne' ENNReal.ofReal_ne_top]⟩

private lemma pi_uniformCubeMeasure_eq (n L : ℕ) {W : ℝ} (hW : 0 < W) :
    Measure.pi (fun _ : Fin L ↦ uniformCubeMeasure n W) =
      (ENNReal.ofReal (W ^ (n * L)))⁻¹ •
        (volume : Measure (Fin L → EuclideanSpace ℝ (Fin n))).restrict
          (Set.univ.pi fun _ : Fin L ↦ cubeBox n W) := by
  have _ : IsProbabilityMeasure (uniformCubeMeasure n W) :=
    isProbabilityMeasure_uniformCubeMeasure n hW
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    ← Set.pi_inter_distrib, volume_pi, Measure.pi_pi]
  simp_rw [uniformCubeMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply (hs _),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← ENNReal.inv_pow, ← ENNReal.ofReal_pow (pow_nonneg hW.le n), ← pow_mul]

private lemma exists_centering_orthonormalBasis {L : ℕ} (hL : 1 ≤ L) :
    ∃ b : OrthonormalBasis (Fin L) ℝ (EuclideanSpace ℝ (Fin L)),
      ∀ j : Fin L, b ⟨0, hL⟩ j = (Real.sqrt (L : ℝ))⁻¹ := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  let u : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun _ : Fin L ↦ (Real.sqrt (L : ℝ))⁻¹)
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [u, inv_pow, Real.sq_sqrt hLpos.le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hLpos.ne']
    nlinarith [norm_nonneg u]
  let i₀ : Fin L := ⟨0, hL⟩
  have hv : Orthonormal ℝ (({i₀} : Set (Fin L)).domRestrict (fun _ : Fin L ↦ u)) := by
    rw [orthonormal_iff_ite]; intro a b
    have ha : a = ⟨i₀, Set.mem_singleton i₀⟩ := Subtype.ext (Set.mem_singleton_iff.1 a.2)
    have hb : b = ⟨i₀, Set.mem_singleton i₀⟩ := Subtype.ext (Set.mem_singleton_iff.1 b.2)
    subst ha; subst hb; simp [Set.domRestrict_apply, hu_norm]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, fun j ↦ by rw [hb i₀ (Set.mem_singleton i₀)]⟩

private lemma measurePreserving_cubeCenteringSplit (n : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (Q : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L))
    (e_rem : {i : Fin L // i ≠ ⟨0, hL⟩} ≃ Fin (L - 1)) :
    MeasurePreserving
      (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦
        ((fun j : Fin n ↦ Q (WithLp.toLp 2 (fun i : Fin L ↦ x i j)) ⟨0, hL⟩),
         WithLp.toLp 2 fun idx : Fin (n * (L - 1)) ↦
           Q (WithLp.toLp 2 (fun i : Fin L ↦ x i (finProdFinEquiv.symm idx).1))
             (e_rem.symm (finProdFinEquiv.symm idx).2).1))
      volume volume := by
  let i₀ : Fin L := ⟨0, hL⟩
  let e_prod : (Fin n × Fin (L - 1)) ≃ Fin (n * (L - 1)) := finProdFinEquiv
  let e_sig : ((_ : Fin n) × Fin L) ≃ Fin n ⊕ Fin (n * (L - 1)) :=
    { toFun := fun p ↦
        if h : p.2 = i₀ then Sum.inl p.1 else Sum.inr (e_prod (p.1, e_rem ⟨p.2, h⟩))
      invFun := fun s ↦ match s with
        | Sum.inl j => ⟨j, i₀⟩
        | Sum.inr idx => ⟨(e_prod.symm idx).1, (e_rem.symm (e_prod.symm idx).2).1⟩
      left_inv := fun ⟨j, i⟩ ↦ by
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun s ↦ by
        rcases s with j | idx
        · simp
        · have hne : (e_rem.symm (e_prod.symm idx).2).1 ≠ i₀ :=
            (e_rem.symm (e_prod.symm idx).2).2
          simp [hne] }
  let eSwap : ((_ : Fin L) × Fin n) ≃ ((_ : Fin n) × Fin L) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩, invFun := fun p ↦ ⟨p.2, p.1⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have htr : MeasurePreserving (fun (x : Fin L → Fin n → ℝ) (j : Fin n) (i : Fin L) ↦ x i j)
      volume volume := by
    have hcomp := (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin L) ↦
      (volume : Measure ℝ))).comp
      ((MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : (_ : Fin n) × Fin L ↦ (volume : Measure ℝ)) eSwap).comp
        (TauCeti.measurePreserving_piCurry (fun (_ : Fin L) (_ : Fin n) ↦
          (volume : Measure ℝ))).symm)
    have hfn :
        ⇑(MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin L) ↦ ℝ)) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin L ↦ ℝ) eSwap) ∘
          ⇑(MeasurableEquiv.piCurry (fun (_ : Fin L) (_ : Fin n) ↦ ℝ)).symm =
        fun (x : Fin L → Fin n → ℝ) (j : Fin n) (i : Fin L) ↦ x i j := by
      funext x j i
      change (Equiv.piCongrLeft (fun _ : (_ : Fin n) × Fin L ↦ ℝ) eSwap (Sigma.uncurry x))
        (eSwap ⟨i, j⟩) = x i j
      rw [Equiv.piCongrLeft_apply_apply]; rfl
    rwa [hfn] at hcomp
  have hmp_coord : MeasurePreserving
      (fun (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) ↦
        WithLp.toLp 2 (fun i : Fin L ↦ x i j)) volume volume :=
    (MeasureTheory.volume_preserving_pi fun _ ↦ PiLp.volume_preserving_toLp (Fin L)).comp
      (htr.comp (MeasureTheory.volume_preserving_pi fun _ ↦ PiLp.volume_preserving_ofLp (Fin n)))
  have hmp_rot : MeasurePreserving
      (fun (y : Fin n → EuclideanSpace ℝ (Fin L)) (j : Fin n) ↦ WithLp.ofLp (Q (y j)))
      volume volume :=
    MeasureTheory.volume_preserving_pi fun _ ↦
      (PiLp.volume_preserving_ofLp (Fin L)).comp Q.measurePreserving
  have hmp_split : MeasurePreserving
      (fun z : Fin n → Fin L → ℝ ↦
        (fun j : Fin n ↦ z j i₀,
          WithLp.toLp 2 fun idx ↦ z (e_prod.symm idx).1 (e_rem.symm (e_prod.symm idx).2).1))
      volume volume := by
    have hcomp := ((MeasurePreserving.id volume).prod
        (PiLp.volume_preserving_toLp (Fin (n * (L - 1))))).comp
      ((MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
          (fun _ : Fin n ⊕ Fin (n * (L - 1)) ↦ ℝ)).comp
        ((MeasureTheory.volume_measurePreserving_piCongrLeft
            (fun _ : Fin n ⊕ Fin (n * (L - 1)) ↦ ℝ) e_sig).comp
          (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin L) ↦
            (volume : Measure ℝ))).symm))
    have hfn :
        (Prod.map id
            (WithLp.toLp 2 : (Fin (n * (L - 1)) → ℝ) → EuclideanSpace ℝ (Fin (n * (L - 1))))) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (n * (L - 1)) ↦ ℝ)) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin (n * (L - 1)) ↦ ℝ) e_sig) ∘
          ⇑(MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin L) ↦ ℝ)).symm =
        fun z : Fin n → Fin L → ℝ ↦
          (fun j ↦ z j i₀,
            WithLp.toLp 2 fun idx ↦
              z (e_prod.symm idx).1 (e_rem.symm (e_prod.symm idx).2).1) := by
      funext z; apply Prod.ext
      · funext j
        change (Equiv.piCongrLeft (fun _ : Fin n ⊕ Fin (n * (L - 1)) ↦ ℝ) e_sig
          (Sigma.uncurry z)) (Sum.inl j) = z j i₀
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
      · apply WithLp.ofLp_injective; funext idx
        change (Equiv.piCongrLeft (fun _ : Fin n ⊕ Fin (n * (L - 1)) ↦ ℝ) e_sig
          (Sigma.uncurry z)) (Sum.inr idx) = _
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
    rwa [hfn] at hcomp
  exact hmp_split.comp (hmp_rot.comp hmp_coord)

private lemma volume_cubeBox_avgRadSq_le {n L : ℕ} (hL : 2 ≤ L) {W r : ℝ} (hW : 0 < W) :
    volume ({x : Fin L → EuclideanSpace ℝ (Fin n) |
        (∀ i : Fin L, x i ∈ cubeBox n W) ∧ avgRadSq x ≤ r}) ≤
      ENNReal.ofReal ((L : ℝ) ^ ((n : ℝ) / 2) * W ^ n *
        (Real.sqrt ((L : ℝ) * r)) ^ (n * (L - 1)) * Metric.unitBallVolume (n * (L - 1))) := by
  have h1L : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 h1L
  obtain ⟨b, hb0⟩ := exists_centering_orthonormalBasis h1L
  let Q : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L) := b.repr
  let i₀ : Fin L := ⟨0, h1L⟩
  have hQ0 : ∀ t : EuclideanSpace ℝ (Fin L), Q t i₀ = (Real.sqrt (L : ℝ))⁻¹ * ∑ i : Fin L, t i :=
    fun t ↦ by
      rw [show Q t i₀ = ⟪b i₀, t⟫ from OrthonormalBasis.repr_apply_apply b t i₀, PiLp.inner_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show (b i₀).ofLp j = (Real.sqrt (L : ℝ))⁻¹ from hb0 j, mul_comm]
  let e_rem : {i : Fin L // i ≠ i₀} ≃ Fin (L - 1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, Fintype.card_fin])
  let Φ : (Fin L → EuclideanSpace ℝ (Fin n)) →
      (Fin n → ℝ) × EuclideanSpace ℝ (Fin (n * (L - 1))) :=
    fun x ↦ (fun j ↦ Q (WithLp.toLp 2 (fun i : Fin L ↦ x i j)) i₀,
      WithLp.toLp 2 fun idx ↦
        Q (WithLp.toLp 2 (fun i : Fin L ↦ x i (finProdFinEquiv.symm idx).1))
          (e_rem.symm (finProdFinEquiv.symm idx).2).1)
  have hmp_Φ : MeasurePreserving Φ volume volume :=
    measurePreserving_cubeCenteringSplit n h1L Q e_rem
  let A_box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Icc (0 : ℝ) (Real.sqrt (L : ℝ) * W))
  let B_rad : Set (EuclideanSpace ℝ (Fin (n * (L - 1)))) := closedBall 0 (Real.sqrt ((L : ℝ) * r))
  have hsub : {x : Fin L → EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin L, x i ∈ cubeBox n W) ∧ avgRadSq x ≤ r} ⊆ Φ ⁻¹' (A_box ×ˢ B_rad) := by
    intro x ⟨hxBox, hxRad⟩
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · change Q (WithLp.toLp 2 (fun i : Fin L ↦ x i j)) i₀ ∈ Icc (0 : ℝ) (Real.sqrt (L : ℝ) * W)
      rw [hQ0]
      have hsum_hi : ∑ i : Fin L, x i j ≤ (L : ℝ) * W :=
        (Finset.sum_le_sum fun i _ ↦ (hxBox i j).2).trans_eq (by simp [Finset.sum_const])
      refine ⟨mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ (hxBox i j).1), ?_⟩
      calc (Real.sqrt (L : ℝ))⁻¹ * ∑ i : Fin L, x i j
          ≤ (Real.sqrt (L : ℝ))⁻¹ * ((L : ℝ) * W) :=
            mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.2 (Real.sqrt_nonneg _))
        _ = Real.sqrt (L : ℝ) * W := by
            rw [← mul_assoc]; congr 1
            rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.2 hLpos).ne',
              Real.mul_self_sqrt hLpos.le]
    · rw [mem_closedBall_zero_iff]; refine Real.le_sqrt_of_sq_le ?_
      have hnorm_sq : ‖(Φ x).2‖ ^ 2 = (L : ℝ) * avgRadSq x := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsum_eq : ∑ idx : Fin (n * (L - 1)), (Φ x).2 idx ^ 2 =
            ∑ j : Fin n, ∑ k : {i : Fin L // i ≠ i₀},
              (Q (WithLp.toLp 2 (fun i : Fin L ↦ x i j)) k.1) ^ 2 := by
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← e_rem.sum_comp]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [Φ]
        rw [hsum_eq, mul_avgRadSq_eq_sum_centeringMatrix h1L x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        let col : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun i : Fin L ↦ x i j)
        have hnormQ : ∑ i : Fin L, (Q col i) ^ 2 = ∑ i : Fin L, (x i j) ^ 2 := by
          have h1 : ‖Q col‖ ^ 2 = ‖col‖ ^ 2 := by rw [Q.norm_map]
          rwa [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h1
        have hsplit_sum : ∑ i : Fin L, (Q col i) ^ 2 =
            (Q col i₀) ^ 2 + ∑ k : {i : Fin L // i ≠ i₀}, (Q col k.1) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; congr 1
          exact (Finset.sum_nbij (fun k : {i : Fin L // i ≠ i₀} ↦ k.1)
            (fun k _ ↦ Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.1 hi).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        rw [centeringMatrix_quadForm]; simp only [coordCol_apply]
        have hq0_sq : (Q col i₀) ^ 2 = (L : ℝ)⁻¹ * (∑ i : Fin L, x i j) ^ 2 := by
          rw [hQ0 col, mul_pow, inv_pow, Real.sq_sqrt hLpos.le]
        linarith
      rw [hnorm_sq]; exact mul_le_mul_of_nonneg_left hxRad hLpos.le
  have hmeas_prod : MeasurableSet (A_box ×ˢ B_rad) :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod isClosed_closedBall.measurableSet
  calc volume ({x : Fin L → EuclideanSpace ℝ (Fin n) |
        (∀ i : Fin L, x i ∈ cubeBox n W) ∧ avgRadSq x ≤ r})
      ≤ volume (Φ ⁻¹' (A_box ×ˢ B_rad)) := measure_mono hsub
    _ = volume (A_box ×ˢ B_rad) := hmp_Φ.measure_preimage hmeas_prod.nullMeasurableSet
    _ = volume A_box * volume B_rad := by
        rw [Measure.volume_eq_prod (Fin n → ℝ) (EuclideanSpace ℝ (Fin (n * (L - 1)))),
          Measure.prod_prod]
    _ = ENNReal.ofReal ((L : ℝ) ^ ((n : ℝ) / 2) * W ^ n *
          (Real.sqrt ((L : ℝ) * r)) ^ (n * (L - 1)) * Metric.unitBallVolume (n * (L - 1))) := by
        have hvolA : volume A_box = ENNReal.ofReal ((L : ℝ) ^ ((n : ℝ) / 2) * W ^ n) := by
          rw [volume_pi, Measure.pi_pi]
          simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) hW.le),
            mul_pow]
          congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          congr 1; ring
        have hvolB : volume B_rad = ENNReal.ofReal ((Real.sqrt ((L : ℝ) * r)) ^ (n * (L - 1)) *
            Metric.unitBallVolume (n * (L - 1))) := by
          rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
            volume_real_closedBall_eq (n * (L - 1)) (Real.sqrt_nonneg _) 0]
        rw [hvolA, hvolB, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma prob_uniformCubeMeasure_avgRadSq_le {n L : ℕ} (hL : 2 ≤ L) {W N : ℝ}
    (hW : 0 < W) :
    (Measure.pi (fun _ : Fin L ↦ uniformCubeMeasure n W)).real
        {x : Fin L → EuclideanSpace ℝ (Fin n) | avgRadSq x ≤ (n : ℝ) * N} ≤
      (L : ℝ) ^ ((n : ℝ) / 2) * W ^ (-((n * (L - 1) : ℕ) : ℝ)) *
        (Real.sqrt ((L : ℝ) * ((n : ℝ) * N))) ^ (n * (L - 1)) *
        Metric.unitBallVolume (n * (L - 1)) := by
  have hVnn : 0 ≤ Metric.unitBallVolume (n * (L - 1)) := (Metric.unitBallVolume_pos _).le
  rw [Measure.real, pi_uniformCubeMeasure_eq n L hW, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_le (measurable_avgRadSq n L) measurable_const)]
  have hinter : {x : Fin L → EuclideanSpace ℝ (Fin n) | avgRadSq x ≤ (n : ℝ) * N} ∩
      (Set.univ.pi fun _ : Fin L ↦ cubeBox n W) =
      {x | (∀ i : Fin L, x i ∈ cubeBox n W) ∧ avgRadSq x ≤ (n : ℝ) * N} := by
    ext x; simp [and_comm]
  rw [hinter]
  have hmul_le : (ENNReal.ofReal (W ^ (n * L)))⁻¹ *
        volume {x : Fin L → EuclideanSpace ℝ (Fin n) |
          (∀ i : Fin L, x i ∈ cubeBox n W) ∧ avgRadSq x ≤ (n : ℝ) * N} ≤
      ENNReal.ofReal ((L : ℝ) ^ ((n : ℝ) / 2) * W ^ (-((n * (L - 1) : ℕ) : ℝ)) *
        (Real.sqrt ((L : ℝ) * ((n : ℝ) * N))) ^ (n * (L - 1)) *
        Metric.unitBallVolume (n * (L - 1))) := by
    refine (mul_le_mul_right (volume_cubeBox_avgRadSq_le (n := n) hL hW) _).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos hW _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow : (W ^ (n * L))⁻¹ * W ^ n = W ^ (-((n * (L - 1) : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hW.le, Real.rpow_natCast,
        show n * L = n + n * (L - 1) by
          have : 1 + (L - 1) = L := by omega
          calc n * L = n * (1 + (L - 1)) := by rw [this]
            _ = n + n * (L - 1) := by ring, pow_add]
      field_simp [(pow_pos hW n).ne', (pow_pos hW (n * (L - 1))).ne']
    rw [← hpow]; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### Private Helpers: Periodic Cube Tiling, Tail Rate, and Expurgated Cube Code -/

private def periodicTiling (n : ℕ) (W : ℝ) (C₀ : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ z : Fin n → ℤ, (· + WithLp.toLp 2 (fun j : Fin n ↦ W * (z j : ℝ))) '' C₀

private lemma isUnboundedAvgRadPacking_periodicTiling {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    {W N : ℝ} (hN : 0 < N) (hW : ((L : ℝ) + 1) * Real.sqrt ((n : ℝ) * N) < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hC₀_box : C₀ ⊆ cubeBox n (W - ((L : ℝ) + 1) * Real.sqrt ((n : ℝ) * N)))
    (hC₀_pack : IsUnboundedAvgRadPacking n N L C₀) :
    IsUnboundedAvgRadPacking n N L (periodicTiling n W C₀) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1L : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 h1L
  rw [isUnboundedAvgRadPacking_iff]
  intro x hinj hx
  have hrep : ∀ i : Fin L, ∃ z : Fin n → ℤ, ∃ c ∈ C₀,
      c + WithLp.toLp 2 (fun j : Fin n ↦ W * (z j : ℝ)) = x i := fun i ↦ by
    rcases Set.mem_iUnion.1 (hx i) with ⟨z, c, hc, hcx⟩; exact ⟨z, c, hc, hcx⟩
  choose z c hcC hxc using hrep
  by_cases hsame : ∀ a b : Fin L, z a = z b
  · have hshift : x = fun i ↦ c i + WithLp.toLp 2 (fun j : Fin n ↦ W * (z ⟨0, h1L⟩ j : ℝ)) := by
      funext i; rw [← hxc i, hsame i ⟨0, h1L⟩]
    rw [hshift, avgRadSq_add_const h1L]
    exact (isUnboundedAvgRadPacking_iff.1 hC₀_pack) c
      (fun i j hij ↦ hinj <| by rw [hshift]; dsimp only; rw [hij]) hcC
  · push Not at hsame
    obtain ⟨a, b, hab_z⟩ := hsame
    have hab : a ≠ b := fun h ↦ hab_z (congrArg z h)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, z a j ≠ z b j := by
      by_contra hall; push Not at hall; exact hab_z (funext hall)
    have hz_ge : (1 : ℝ) ≤ |(z a j : ℝ) - (z b j : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj)
    have hca := hC₀_box (hcC a) j; have hcb := hC₀_box (hcC b) j
    have hc_diff : |c a j - c b j| ≤ W - ((L : ℝ) + 1) * Real.sqrt ((n : ℝ) * N) :=
      abs_sub_le_iff.2 ⟨by linarith [hca.2, hcb.1], by linarith [hcb.2, hca.1]⟩
    have hW_pos : 0 < W := lt_trans (by positivity) hW
    have habs_x : ((L : ℝ) + 1) * Real.sqrt ((n : ℝ) * N) ≤ |x a j - x b j| := by
      have htri := abs_sub_abs_le_abs_add (W * ((z a j : ℝ) - (z b j : ℝ))) (c a j - c b j)
      have hcomm : W * ((z a j : ℝ) - (z b j : ℝ)) + (c a j - c b j) = x a j - x b j := by
        rw [← hxc a, ← hxc b]; simp only [PiLp.add_apply]; ring
      rw [hcomm, abs_mul, abs_of_pos hW_pos] at htri
      linarith [le_mul_of_one_le_right hW_pos.le hz_ge]
    have hnorm_ge : (((L : ℝ) + 1) ^ 2) * ((n : ℝ) * N) ≤ ‖x a - x b‖ ^ 2 := by
      have hsq1 : (((L : ℝ) + 1) * Real.sqrt ((n : ℝ) * N)) ^ 2 ≤ (x a j - x b j) ^ 2 := by
        rw [← sq_abs (x a j - x b j)]; exact pow_le_pow_left₀ (by positivity) habs_x 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq1
      have hsq2 : (x a j - x b j) ^ 2 ≤ ‖x a - x b‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [PiLp.sub_apply] using
          Finset.single_le_sum (f := fun k : Fin n ↦ ((x a - x b) k) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact hsq1.trans hsq2
    rw [avgRadSq_eq_pairwise_dist_sq h1L x]
    have hsub_pair : ({(a, b), (b, a)} : Finset (Fin L × Fin L)) ⊆
        (Finset.univ : Finset (Fin L)).offDiag := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩
      · rw [Finset.mem_singleton.1 hp']
        exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hab.symm⟩
    have hsum_ge : 2 * ((((L : ℝ) + 1) ^ 2) * ((n : ℝ) * N)) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p : Fin L × Fin L ↦ ‖x p.1 - x p.2‖ ^ 2) hsub_pair (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair (fun h ↦ hab (congrArg Prod.fst h)), norm_sub_rev (x b) (x a)] at h2
      linarith
    have hlt_fac : (n : ℝ) * N <
        (1 / (2 * (L : ℝ) ^ 2)) * (2 * ((((L : ℝ) + 1) ^ 2) * ((n : ℝ) * N))) := by
      rw [show (1 / (2 * (L : ℝ) ^ 2)) * (2 * ((((L : ℝ) + 1) ^ 2) * ((n : ℝ) * N))) =
          (((L : ℝ) + 1) / (L : ℝ)) ^ 2 * ((n : ℝ) * N) by field_simp [hLpos.ne']]
      have h1 : 1 < ((L : ℝ) + 1) / (L : ℝ) := by rw [one_lt_div hLpos]; linarith
      exact lt_mul_of_one_lt_left (mul_pos hn_pos hN) (by nlinarith)
    exact lt_of_lt_of_le hlt_fac (mul_le_mul_of_nonneg_left hsum_ge (by positivity))

private lemma unboundedRate_periodicTiling_ge {n : ℕ} (hn : 1 ≤ n) {W : ℝ} (hW : 0 < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))} (hC₀_fin : C₀.Finite) (hC₀_ne : C₀.Nonempty)
    (hC₀_sub : ∀ c ∈ C₀, ∀ j : Fin n, c j ∈ Ico (0 : ℝ) W) :
    (((n : ℝ)⁻¹ * Real.log (C₀.ncard : ℝ) - Real.log W : ℝ) : EReal) ≤
      unboundedRate n (periodicTiling n W C₀) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let shift (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j : Fin n ↦ W * (z j : ℝ))
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ j : Fin n, y j ∈ Ico (0 : ℝ) W}
  have hvolQ : volume Q = ENNReal.ofReal (W ^ n) := by
    have hQ_meas : MeasurableSet Q := by
      have hpre : Q = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ⁻¹'
          Set.univ.pi (fun _ : Fin n ↦ Ico (0 : ℝ) W) := by
        ext x; simp only [Q, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      rw [hpre]
      exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
    have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' Q =
        Set.univ.pi (fun _ : Fin n ↦ Ico (0 : ℝ) W) := by
      ext x; simp only [Q, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hQ_meas.nullMeasurableSet,
      hpre, volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ico, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow hW.le]
  set D : ℝ := Real.sqrt (n : ℝ) * W
  have hD_pos : 0 < D := mul_pos (Real.sqrt_pos.2 hn_pos) hW
  have hQ_ball : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ Q → y ∈ closedBall 0 D := fun y hy ↦ by
    rw [mem_closedBall_zero_iff]
    refine (Real.le_sqrt_of_sq_le ?_).trans_eq (Real.sqrt_sq hD_pos.le)
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin n, y j ^ 2 ≤ ∑ _j : Fin n, W ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by have := hy j; nlinarith [this.1, this.2]
      _ = (n : ℝ) * W ^ 2 := by simp [Finset.sum_const]
      _ = D ^ 2 := by dsimp [D]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have hC₀_pos : 0 < C₀.ncard := (Set.ncard_pos hC₀_fin).2 hC₀_ne
  set R₀ : ℝ := (n : ℝ)⁻¹ * Real.log (C₀.ncard : ℝ) - Real.log W
  rw [unboundedRate_def, unboundedRateWith_def]
  refine le_limsup_ereal_of_tendsto (f := fun K : ℝ ↦ Real.log ((K + -(2 * D)) / K) + R₀)
    (by simpa using (tendsto_log_add_div_zero (-(2 * D))).add tendsto_const_nhds) ?_
  filter_upwards [eventually_gt_atTop (2 * D)] with K hKD
  have hK_pos : 0 < K := by linarith
  have hKsub : 0 < K - 2 * D := sub_pos.2 hKD
  rw [smul_closedBall_zero_one_ll hK_pos]
  let M : ℤ := (Nat.ceil ((K - D) / W) : ℤ) + 1
  let S : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-M) M).filter fun z ↦
      shift z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - D)
  have hcov : closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - 2 * D) ⊆
      ⋃ z ∈ S, (· + shift z) '' Q := by
    intro y hy
    let z : Fin n → ℤ := fun j ↦ Int.floor (y j / W)
    have hrem : y - shift z ∈ Q := fun j ↦ by
      have hfl := Int.floor_le (y j / W); have hlt := Int.lt_floor_add_one (y j / W)
      have hmul : y j / W * W = y j := div_mul_cancel₀ (y j) hW.ne'
      simp only [PiLp.sub_apply, shift, mem_Ico]
      exact ⟨by nlinarith, by nlinarith⟩
    have hz_ball : shift z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - D) := by
      rw [mem_closedBall_zero_iff]
      have hy1 : ‖y‖ ≤ K - 2 * D := mem_closedBall_zero_iff.1 hy
      have hr1 : ‖y - shift z‖ ≤ D := mem_closedBall_zero_iff.1 (hQ_ball _ hrem)
      have hEq : shift z = y - (y - shift z) := by abel
      rw [hEq]; linarith [norm_sub_le y (y - shift z)]
    have hzS : z ∈ S := by
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ?_, hz_ball⟩
      have hcoord : W * |(z j : ℝ)| ≤ K - D := by
        have hle := PiLp.norm_apply_le (shift z) j
        rw [Real.norm_eq_abs] at hle
        have h1 : |(shift z) j| = W * |(z j : ℝ)| := by
          simp only [shift, abs_mul, abs_of_pos hW]
        linarith [mem_closedBall_zero_iff.1 hz_ball]
      have habs_lt : |(z j : ℝ)| < (M : ℝ) := by
        have h1 : |(z j : ℝ)| ≤ (K - D) / W := (le_div_iff₀ hW).2 (by linarith)
        have h2 : (K - D) / W ≤ (Nat.ceil ((K - D) / W) : ℝ) := Nat.le_ceil _
        dsimp [M]; push_cast; linarith
      have habs_le := abs_le.1 habs_lt.le
      exact ⟨by exact_mod_cast habs_le.1, by exact_mod_cast habs_le.2⟩
    exact Set.mem_iUnion₂.2 ⟨z, hzS, y - shift z, hrem, sub_add_cancel y (shift z)⟩
  have hvol_le : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - 2 * D)) ≤
      (S.card : ℝ≥0∞) * ENNReal.ofReal (W ^ n) := by
    calc volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - 2 * D))
        ≤ volume (⋃ z ∈ S, (· + shift z) '' Q) := measure_mono hcov
      _ ≤ ∑ z ∈ S, volume ((· + shift z) '' Q) := measure_biUnion_finset_le S _
      _ = ∑ _z ∈ S, ENNReal.ofReal (W ^ n) := Finset.sum_congr rfl fun z _ ↦ by
          have himg : (· + shift z) '' Q = (· + (-shift z)) ⁻¹' Q := by
            ext x; simp only [Set.mem_image, Set.mem_preimage]
            exact ⟨fun ⟨q, hq, hqx⟩ ↦ by rwa [← hqx, add_neg_cancel_right],
              fun hx ↦ ⟨x + (-shift z), hx, neg_add_cancel_right x (shift z)⟩⟩
          rw [himg, MeasureTheory.measure_preimage_add_right volume (-shift z) Q, hvolQ]
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (W ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod_le : (C₀.ncard : ℝ≥0∞) * (S.card : ℝ≥0∞) ≤
      ENat.toENNReal ((periodicTiling n W C₀ ∩ closedBall 0 K).encard) := by
    let φ : EuclideanSpace ℝ (Fin n) × (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ p.1 + shift p.2
    have hmaps : Set.MapsTo φ (C₀ ×ˢ (S : Set (Fin n → ℤ)))
        (periodicTiling n W C₀ ∩ closedBall 0 K) := by
      rintro ⟨c, z⟩ ⟨hcC, hzS⟩
      refine ⟨Set.mem_iUnion.2 ⟨z, c, hcC, rfl⟩, ?_⟩
      rw [mem_closedBall_zero_iff]
      have hcD : ‖c‖ ≤ D := mem_closedBall_zero_iff.1 (hQ_ball c (hC₀_sub c hcC))
      have hzKD : ‖shift z‖ ≤ K - D := mem_closedBall_zero_iff.1 (Finset.mem_filter.1 hzS).2
      linarith [norm_add_le c (shift z)]
    have hinj : Set.InjOn φ (C₀ ×ˢ (S : Set (Fin n → ℤ))) := by
      rintro ⟨c₁, z₁⟩ ⟨hc₁, _⟩ ⟨c₂, z₂⟩ ⟨hc₂, _⟩ hEq
      have hz_eq : z₁ = z₂ := funext fun j ↦ by
        have hj := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) hEq
        simp only [φ, PiLp.add_apply, shift] at hj
        have h1 := hC₀_sub c₁ hc₁ j; have h2 := hC₀_sub c₂ hc₂ j
        have habs : W * |(z₁ j : ℝ) - (z₂ j : ℝ)| = |c₂ j - c₁ j| := by
          rw [← abs_of_pos hW, ← abs_mul]; congr 1; linarith
        have hltW : |c₂ j - c₁ j| < W :=
          abs_sub_lt_iff.2 ⟨by linarith [h2.2, h1.1], by linarith [h1.2, h2.1]⟩
        by_contra hne
        have hge1 : (1 : ℝ) ≤ |(z₁ j : ℝ) - (z₂ j : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
        nlinarith
      exact Prod.ext (by simpa [φ, hz_eq] using hEq) hz_eq
    have hC₀_enc : (C₀.ncard : ℝ≥0∞) = ENat.toENNReal C₀.encard := by
      rw [hC₀_fin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card C₀ hC₀_fin]; simp
    have hS_enc : (S.card : ℝ≥0∞) = ENat.toENNReal (S : Set (Fin n → ℤ)).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard]; simp
    rw [hC₀_enc, hS_enc, ← ENat.toENNReal_mul, ← Set.encard_prod]
    refine ENat.toENNReal_mono ?_
    rw [← hinj.encard_image]; exact Set.encard_le_encard hmaps.image_subset
  have hcount : (C₀.ncard : ℝ≥0∞) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - 2 * D)) ≤
      ENat.toENNReal ((periodicTiling n W C₀ ∩ closedBall 0 K).encard) *
        ENNReal.ofReal (W ^ n) :=
    (mul_le_mul_right hvol_le _).trans (by rw [← mul_assoc]; exact mul_le_mul_left hprod_le _)
  have hvolB : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - 2 * D)) =
      ENNReal.ofReal ((K - 2 * D) ^ n * Metric.unitBallVolume n) := by
    rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
      volume_real_closedBall_eq n hKsub.le]
  have hvolK : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) =
      ENNReal.ofReal (K ^ n * Metric.unitBallVolume n) := by
    rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
      volume_real_closedBall_eq n hK_pos.le]
  have hV_ball_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  have hdiv_le : ENNReal.ofReal ((C₀.ncard : ℝ) * ((K - 2 * D) / K) ^ n / W ^ n) ≤
      ENat.toENNReal (periodicTiling n W C₀ ∩ closedBall 0 K).encard /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by rw [hvolK]; exact (ENNReal.ofReal_pos.2
        (by positivity)).ne')) (Or.inl measure_closedBall_lt_top.ne)]
    refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 (pow_pos hW n)).ne'
      ENNReal.ofReal_ne_top).1 ?_
    have hmul_eq : ENNReal.ofReal ((C₀.ncard : ℝ) * ((K - 2 * D) / K) ^ n / W ^ n) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) * ENNReal.ofReal (W ^ n) =
        (C₀.ncard : ℝ≥0∞) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - 2 * D)) := by
      rw [hvolK, hvolB, ← ENNReal.ofReal_natCast C₀.ncard,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [div_pow]; field_simp [hK_pos.ne', (pow_pos hW n).ne']
    rwa [hmul_eq]
  have hlog := ENNReal.logOrderIso.monotone hdiv_le
  dsimp [ENNReal.logOrderIso] at hlog
  rw [ENNReal.log_ofReal_of_pos (by positivity)] at hlog
  have halg : (n : ℝ)⁻¹ * Real.log ((C₀.ncard : ℝ) * ((K - 2 * D) / K) ^ n / W ^ n) =
      Real.log ((K + -(2 * D)) / K) + R₀ := by
    rw [Real.log_div (mul_pos (Nat.cast_pos.2 hC₀_pos) (pow_pos (div_pos hKsub hK_pos) n)).ne'
        (pow_pos hW n).ne',
      Real.log_mul (Nat.cast_pos.2 hC₀_pos).ne' (pow_ne_zero n (div_pos hKsub hK_pos).ne'),
      Real.log_pow, Real.log_pow, ← sub_eq_add_neg]
    dsimp [R₀]; field_simp [hn_pos.ne']; ring
  rw [← halg]
  rcases hv : ENNReal.log (ENat.toENNReal (periodicTiling n W C₀ ∩ closedBall 0 K).encard /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)) with _ | (_ | r)
  · rw [hv] at hlog; exact absurd hlog (not_le_of_gt (EReal.bot_lt_coe _))
  · change (((n : ℝ)⁻¹ * Real.log _ : ℝ) : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * (⊤ : EReal)
    rw [EReal.coe_mul_top_of_pos (inv_pos.2 hn_pos)]; exact le_top
  · change (((n : ℝ)⁻¹ * Real.log _ : ℝ) : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * (r : EReal)
    rw [hv] at hlog; rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hlog) (inv_nonneg.2 hn_pos.le)

private lemma tendsto_cube_bad_prob_rate {L : ℕ} (hL : 2 ≤ L) {N c : ℝ}
    (hN : 0 < N) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log
          ((L : ℝ) ^ ((n : ℝ) / 2) * c ^ (-((n * (L - 1) : ℕ) : ℝ)) *
            (Real.sqrt ((L : ℝ) * ((n : ℝ) * N))) ^ (n * (L - 1)) *
            Metric.unitBallVolume (n * (L - 1))))
      atTop
      (nhds (((L : ℝ) - 1) *
        ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * N * (L : ℝ) / ((L : ℝ) - 1)) -
          Real.log c) + Real.log (L : ℝ) / 2)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hLm1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  have hLm1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  set r₀ : ℝ := (L : ℝ) * N / ((L : ℝ) - 1)
  have hvol_lim := (tendsto_log_closedBall_volume (by positivity : 0 < r₀)).comp
    (tendsto_id.atTop_mul_const' (show 0 < L - 1 by omega))
  have htarget_lim : Tendsto
      (fun n : ℕ ↦ ((L : ℝ) - 1) *
        ((((n * (L - 1) : ℕ) : ℝ))⁻¹ * Real.log
          (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n * (L - 1))))
            (Real.sqrt (((n * (L - 1) : ℕ) : ℝ) * r₀)))).toReal - Real.log c) +
        Real.log (L : ℝ) / 2)
      atTop
      (nhds (((L : ℝ) - 1) *
        ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * N * (L : ℝ) / ((L : ℝ) - 1)) -
          Real.log c) + Real.log (L : ℝ) / 2)) := by
    rw [show 2 * Real.pi * Real.exp 1 * N * (L : ℝ) / ((L : ℝ) - 1) =
        2 * Real.pi * Real.exp 1 * r₀ by dsimp [r₀]; ring]
    exact ((hvol_lim.sub tendsto_const_nhds).const_mul ((L : ℝ) - 1)).add tendsto_const_nhds
  refine htarget_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrad_eq : Real.sqrt (((n * (L - 1) : ℕ) : ℝ) * r₀) =
      Real.sqrt ((L : ℝ) * ((n : ℝ) * N)) := by
    congr 1; rw [Nat.cast_mul, hLm1_cast]; dsimp [r₀]; field_simp [hLm1.ne']
  rw [volume_real_closedBall_eq (n * (L - 1)) (Real.sqrt_nonneg _) 0, hrad_eq]
  have hVpos : 0 < Metric.unitBallVolume (n * (L - 1)) := Metric.unitBallVolume_pos _
  have hsq_pos : 0 < Real.sqrt ((L : ℝ) * ((n : ℝ) * N)) := Real.sqrt_pos.2 (by positivity)
  rw [Real.log_mul (pow_pos hsq_pos _).ne' hVpos.ne', Real.log_pow,
    Real.log_mul (by positivity) hVpos.ne', Real.log_mul (by positivity) (pow_pos hsq_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hLpos _).ne' (Real.rpow_pos_of_pos hc _).ne',
    Real.log_rpow hLpos, Real.log_rpow hc, Real.log_pow, Nat.cast_mul, hLm1_cast]
  field_simp [hn_pos.ne', hLm1.ne']; ring

private lemma exists_expurgated_cube_avgRad_code {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    {W' N M_real q : ℝ} (hW' : 0 < W') (hN : 0 < N) (hM4 : 4 ≤ M_real)
    (hML : (L : ℝ) ≤ M_real / (4 * ((L - 1 : ℕ) : ℝ)))
    (hprob : (Measure.pi (fun _ : Fin L ↦ uniformCubeMeasure n W')).real
        {x | avgRadSq x ≤ (n : ℝ) * N} ≤ q)
    (hq_small : M_real ^ (L - 1) * q ≤ 1 / 4) :
    ∃ C₀ : Set (EuclideanSpace ℝ (Fin n)),
      C₀.Finite ∧ C₀.Nonempty ∧ C₀ ⊆ cubeBox n W' ∧ IsUnboundedAvgRadPacking n N L C₀ ∧
      M_real / (4 * ((L - 1 : ℕ) : ℝ)) ≤ (C₀.ncard : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1L : 1 ≤ L := by omega
  have hLm1_nat_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
  have _ : IsProbabilityMeasure (uniformCubeMeasure n W') :=
    isProbabilityMeasure_uniformCubeMeasure n hW'
  have hbox_ball : cubeBox n W' ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Real.sqrt ((n : ℝ) * W' ^ 2)) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]; refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin n, x j ^ 2 ≤ ∑ _j : Fin n, W' ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by have := hx j; nlinarith [this.1, this.2]
      _ = (n : ℝ) * W' ^ 2 := by simp [Finset.sum_const]
  let M : ℕ := Nat.floor M_real
  have hM_le : (M : ℝ) ≤ M_real := Nat.floor_le (by linarith)
  have hM_ge_half : M_real / 2 ≤ (M : ℝ) := by linarith [Nat.sub_one_lt_floor M_real]
  have hM_pos : (0 : ℝ) < M := by linarith
  let B_pi : Set (Fin L → EuclideanSpace ℝ (Fin n)) := Set.univ.pi fun _ : Fin L ↦ cubeBox n W'
  let φ_box : (Fin L → EuclideanSpace ℝ (Fin n)) → ℝ := fun x ↦ if x ∈ B_pi then avgRadSq x else 0
  have hφ_perm : ∀ x (e : Fin L ≃ Fin L), φ_box (x ∘ e) = φ_box x := fun x e ↦ by
    dsimp only [φ_box]
    have hiff : x ∘ e ∈ B_pi ↔ x ∈ B_pi := by
      simp only [B_pi, Set.mem_univ_pi, Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩
    by_cases h : x ∈ B_pi
    · simp only [h, hiff.2 h, ↓reduceIte, avgRadSq_comp_equiv]
    · simp only [h, mt hiff.1 h, ↓reduceIte]
  obtain ⟨C₀, hC₀_fin, _, hC₀_good, hC₀_size⟩ := exists_expurgated_code hL hN.le
    (uniformCubeMeasure n W') φ_box
    (Measurable.ite (MeasurableSet.univ_pi fun _ ↦ measurableSet_cubeBox n W')
      (measurable_avgRadSq n L) measurable_const)
    hφ_perm (fun v ↦ by dsimp only [φ_box]; split_ifs <;> simp [avgRadSq_const h1L])
    (M := M) (P := W' ^ 2)
  have hout_zero : (uniformCubeMeasure n W').real
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * W' ^ 2)))ᶜ = 0 := by
    rw [Measure.real, uniformCubeMeasure, smul_apply, smul_eq_mul,
      Measure.restrict_apply isClosed_closedBall.measurableSet.compl,
      Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_compl_left_iff_subset.2 hbox_ball),
      measure_empty, mul_zero, ENNReal.toReal_zero]
  have hprob_φ : (Measure.pi (fun _ : Fin L ↦ uniformCubeMeasure n W')).real
      {x | φ_box x ≤ (n : ℝ) * N} ≤ q := by
    have hae_box : ∀ᵐ x ∂(Measure.pi fun _ : Fin L ↦ uniformCubeMeasure n W'), x ∈ B_pi := by
      rw [ae_iff]; change (Measure.pi fun _ : Fin L ↦ uniformCubeMeasure n W') B_piᶜ = 0
      rw [pi_uniformCubeMeasure_eq n L hW', smul_apply, smul_eq_mul,
        Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_cubeBox n W').compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae <|
      hae_box.mono fun x hx hφx ↦ by simpa [φ_box, hx] using hφx)).trans hprob
  have hbad_rad : (Nat.choose M L : ℝ) *
      (Measure.pi (fun _ : Fin L ↦ uniformCubeMeasure n W')).real
        {x | φ_box x ≤ (n : ℝ) * N} ≤ (M : ℝ) / 4 := by
    have hchoose_le : (Nat.choose M L : ℝ) ≤ (M : ℝ) ^ L := by
      exact_mod_cast (Nat.choose_le_descFactorial M L).trans (Nat.descFactorial_le_pow M L)
    have hMpow : (M : ℝ) ^ L = (M : ℝ) * (M : ℝ) ^ (L - 1) := by
      conv_lhs => rw [show L = 1 + (L - 1) by omega, pow_add, pow_one]
    calc (Nat.choose M L : ℝ) *
          (Measure.pi (fun _ : Fin L ↦ uniformCubeMeasure n W')).real
            {x | φ_box x ≤ (n : ℝ) * N}
        ≤ (M : ℝ) ^ L * q :=
          mul_le_mul hchoose_le hprob_φ measureReal_nonneg (pow_nonneg hM_pos.le L)
      _ = (M : ℝ) * ((M : ℝ) ^ (L - 1) * q) := by rw [hMpow]; ring
      _ ≤ (M : ℝ) * (M_real ^ (L - 1) * q) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM_pos.le hM_le _)
            (le_trans measureReal_nonneg hprob)) hM_pos.le
      _ ≤ (M : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hq_small hM_pos.le
      _ = (M : ℝ) / 4 := by ring
  have hC₀_card_ge : M_real / (4 * ((L - 1 : ℕ) : ℝ)) ≤ (C₀.ncard : ℝ) := by
    rw [hout_zero, mul_zero, zero_add] at hC₀_size
    rw [div_le_iff₀ (by positivity)]; linarith
  have hC₀_geL : L ≤ C₀.ncard := by exact_mod_cast hML.trans hC₀_card_ge
  have hC₀_box : C₀ ⊆ cubeBox n W' := fun z hz ↦ by
    by_contra hz_not
    have hC₀_toF : hC₀_fin.toFinset.card = C₀.ncard :=
      (Set.ncard_eq_toFinset_card C₀ hC₀_fin).symm
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
      (show L - 1 ≤ (hC₀_fin.toFinset.erase z).card by
        rw [Finset.card_erase_of_mem (hC₀_fin.mem_toFinset.2 hz), hC₀_toF]; omega)
    have hz_not_s : z ∉ s := fun h ↦ (Finset.mem_erase.1 (hs_sub h)).1 rfl
    let t : Finset (EuclideanSpace ℝ (Fin n)) := insert z s
    have ht_card : t.card = L := by rw [Finset.card_insert_of_notMem hz_not_s, hs_card]; omega
    let e : Fin L ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
    let x : Fin L → EuclideanSpace ℝ (Fin n) := fun i ↦ (e i).1
    have hx_mem : ∀ i, x i ∈ C₀ := fun i ↦ by
      rcases Finset.mem_insert.1 (e i).2 with h | h
      · change (e i).1 ∈ C₀; rwa [h]
      · exact hC₀_fin.mem_toFinset.1 (Finset.mem_of_mem_erase (hs_sub h))
    have hgt := hC₀_good x (fun i j hij ↦ e.injective (Subtype.ext hij)) hx_mem
    have hnot_B : x ∉ B_pi := fun hall ↦ hz_not <| by
      have hiz : x (e.symm ⟨z, Finset.mem_insert_self z s⟩) = z := by
        simp only [x, Equiv.apply_symm_apply]
      exact hiz ▸ hall (e.symm ⟨z, Finset.mem_insert_self z s⟩) (Set.mem_univ _)
    simp only [φ_box, hnot_B, ↓reduceIte] at hgt; linarith [mul_pos hn_pos hN]
  refine ⟨C₀, hC₀_fin, (Set.ncard_pos hC₀_fin).1 (by omega), hC₀_box, ?_, hC₀_card_ge⟩
  rw [isUnboundedAvgRadPacking_iff]
  exact fun x hinj hx ↦ by
    simpa [φ_box, show x ∈ B_pi from fun i _ ↦ hC₀_box (hx i)] using hC₀_good x hinj hx

public section

/-! ### Exact Finite-`L` Unbounded Average-Radius Lower Bound (`\label{eqn:compare-lb-ppp}`) -/

/-- The exact finite-`L` unbounded average-radius multiple-packing lower bound
`\frac{1}{2} \ln \frac{L - 1}{2 \pi e N L} - \frac{\ln L}{2(L - 1)}`
(`\label{eqn:compare-lb-ppp}`). -/
noncomputable def unboundedPPPLowerBound (N : ℝ) (L : ℕ) : ℝ :=
  (1 / 2) * Real.log (((L : ℝ) - 1) / (2 * Real.pi * Real.exp 1 * N * (L : ℝ))) -
    Real.log (L : ℝ) / (2 * ((L : ℝ) - 1))

theorem unboundedPPPLowerBound_def (N : ℝ) (L : ℕ) :
    unboundedPPPLowerBound N L =
      (1 / 2) * Real.log (((L : ℝ) - 1) / (2 * Real.pi * Real.exp 1 * N * (L : ℝ))) -
        Real.log (L : ℝ) / (2 * ((L : ℝ) - 1)) := by
  rfl

/-- Exact finite-`L` unbounded average-radius lower bound (`\label{eqn:compare-lb-ppp}`):
for every `2 ≤ L` and `0 < N`,
`(1 / 2) * log ((L - 1) / (2πe N L)) - log L / (2 * (L - 1)) ≤ unboundedAvgRadCapacity N L`
(and hence also `≤ unboundedCapacity N L`). -/
theorem lb_unbounded_avgRad_periodic {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L) :
    ((unboundedPPPLowerBound N L : ℝ) : EReal) ≤ unboundedAvgRadCapacity N L ∧
      ((unboundedPPPLowerBound N L : ℝ) : EReal) ≤ unboundedCapacity N L := by
  have h1L : 1 ≤ L := by omega
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  have hLm1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub h1L, Nat.cast_one]
  have havg : ((unboundedPPPLowerBound N L : ℝ) : EReal) ≤ unboundedAvgRadCapacity N L := by
    rw [unboundedAvgRadCapacity_def]
    refine le_unboundedAvgRadCapacityWith_of_eventually fun ε hε ↦ ?_
    set R_ppp : ℝ := unboundedPPPLowerBound N L
    set M_marg : ℝ := ((L : ℝ) + 1) * Real.sqrt N
    have hMmarg_pos : 0 < M_marg := mul_pos (by positivity) (Real.sqrt_pos.2 hN)
    set c : ℝ := max (M_marg * (Real.exp (ε / 4) - 1)⁻¹ + 1) (Real.exp (2 - R_ppp + ε / 2))
    have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    set A : ℝ := c + M_marg
    have hA_pos : 0 < A := by linarith
    have hlog_Ac : Real.log (A / c) < ε / 4 := by
      have hsub_pos : 0 < Real.exp (ε / 4) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
      have hc_ge : M_marg * (Real.exp (ε / 4) - 1)⁻¹ + 1 ≤ c := le_max_left _ _
      have hdiv_lt : M_marg / c < Real.exp (ε / 4) - 1 := by
        rw [div_lt_iff₀ hc_pos]
        have h1 : M_marg = M_marg * (Real.exp (ε / 4) - 1)⁻¹ * (Real.exp (ε / 4) - 1) := by
          field_simp [hsub_pos.ne']
        nlinarith
      have hAc_lt : A / c < Real.exp (ε / 4) := by
        rw [show A / c = 1 + M_marg / c by dsimp [A]; field_simp [hc_pos.ne']]; linarith
      simpa only [Real.log_exp] using Real.log_lt_log (div_pos hA_pos hc_pos) hAc_lt
    set E_box : ℝ := ((L : ℝ) - 1) * (R_ppp + Real.log c)
    have hE_eq : -(((L : ℝ) - 1) *
        ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * N * (L : ℝ) / ((L : ℝ) - 1)) -
          Real.log c) + Real.log (L : ℝ) / 2) = E_box := by
      dsimp [E_box, R_ppp]; rw [unboundedPPPLowerBound_def]
      rw [show Real.log (2 * Real.pi * Real.exp 1 * N * (L : ℝ) / ((L : ℝ) - 1)) =
          -Real.log (((L : ℝ) - 1) / (2 * Real.pi * Real.exp 1 * N * (L : ℝ))) by
        rw [← Real.log_inv, inv_div]]
      field_simp [hLm1_pos.ne']; ring
    set R_in : ℝ := R_ppp + Real.log c - ε / 2
    have hR_in_pos : 0 < R_in := by
      have hlogc : 2 - R_ppp + ε / 2 ≤ Real.log c := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right
          (M_marg * (Real.exp (ε / 4) - 1)⁻¹ + 1) (Real.exp (2 - R_ppp + ε / 2)))
      dsimp [R_in]; linarith
    set η : ℝ := ((L : ℝ) - 1) * (ε / 4)
    have hgap : 0 < (E_box - η) - ((L : ℝ) - 1) * R_in := by dsimp [E_box, η, R_in]; nlinarith
    have hev_prob : ∀ᶠ n : ℕ in atTop,
        (Measure.pi (fun _ : Fin L ↦ uniformCubeMeasure n (c * Real.sqrt (n : ℝ)))).real
            {x | avgRadSq x ≤ (n : ℝ) * N} ≤
          (Real.sqrt (n : ℝ)) ^ (-((n * (L - 1) : ℕ) : ℝ)) *
            Real.exp (-(n : ℝ) * (E_box - η)) := by
      filter_upwards [eventually_ge_atTop 1,
        (tendsto_cube_bad_prob_rate hL hN hc_pos).eventually (Iio_mem_nhds (show
          ((L : ℝ) - 1) *
            ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * N * (L : ℝ) / ((L : ℝ) - 1)) -
              Real.log c) + Real.log (L : ℝ) / 2 < -(E_box - η) by
          have : 0 < η := mul_pos hLm1_pos (by positivity); linarith))] with n hn hlt
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
      refine (prob_uniformCubeMeasure_avgRadSq_le hL (mul_pos hc_pos hsqn_pos)).trans ?_
      rw [Real.mul_rpow hc_pos.le hsqn_pos.le]
      have hV : 0 < Metric.unitBallVolume (n * (L - 1)) := Metric.unitBallVolume_pos _
      have hval_pos : 0 < (L : ℝ) ^ ((n : ℝ) / 2) * c ^ (-((n * (L - 1) : ℕ) : ℝ)) *
          (Real.sqrt ((L : ℝ) * ((n : ℝ) * N))) ^ (n * (L - 1)) *
          Metric.unitBallVolume (n * (L - 1)) := by positivity
      rw [show (L : ℝ) ^ ((n : ℝ) / 2) *
            (c ^ (-((n * (L - 1) : ℕ) : ℝ)) * (Real.sqrt (n : ℝ)) ^ (-((n * (L - 1) : ℕ) : ℝ))) *
            (Real.sqrt ((L : ℝ) * ((n : ℝ) * N))) ^ (n * (L - 1)) *
            Metric.unitBallVolume (n * (L - 1)) =
          (Real.sqrt (n : ℝ)) ^ (-((n * (L - 1) : ℕ) : ℝ)) *
            ((L : ℝ) ^ ((n : ℝ) / 2) * c ^ (-((n * (L - 1) : ℕ) : ℝ)) *
              (Real.sqrt ((L : ℝ) * ((n : ℝ) * N))) ^ (n * (L - 1)) *
              Metric.unitBallVolume (n * (L - 1))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hsqn_pos.le _)
      rw [← Real.exp_log hval_pos]; refine Real.exp_le_exp.2 ?_
      have hmul := mul_le_mul_of_nonneg_left hlt.le hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul; linarith
    have h_exp_small : ∀ᶠ n : ℕ in atTop,
        Real.exp (-(n : ℝ) * ((E_box - η) - ((L : ℝ) - 1) * R_in)) ≤ 1 / 4 := by
      have htend : Tendsto
          (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ((E_box - η) - ((L : ℝ) - 1) * R_in)))
          atTop (nhds 0) := by
        convert Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.atTop_mul_const hgap tendsto_natCast_atTop_atTop)) using 1
        funext n; simp [neg_mul]
      exact (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
    have h_slack : ∀ᶠ n : ℕ in atTop,
        Real.log (4 * ((L - 1 : ℕ) : ℝ)) ≤ (n : ℝ) * (ε / 4) ∧
        max (4 : ℝ) (4 * ((L - 1 : ℕ) : ℝ) * (L : ℝ)) ≤ Real.exp ((n : ℝ) * R_in) ∧ 1 ≤ n :=
      ((Tendsto.atTop_mul_const (by positivity : 0 < ε / 4)
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)).and <|
      ((Real.tendsto_exp_atTop.comp
        (Tendsto.atTop_mul_const hR_in_pos tendsto_natCast_atTop_atTop)).eventually
        (eventually_ge_atTop _)).and (eventually_ge_atTop 1)
    filter_upwards [hev_prob, h_exp_small, h_slack] with
      n hn_prob hn_small ⟨hlog_sl, hexp_big, hn1⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le zero_lt_one hsqn_ge1
    set W_n : ℝ := A * Real.sqrt (n : ℝ)
    set W'_n : ℝ := c * Real.sqrt (n : ℝ)
    have hW_diff : W_n - ((L : ℝ) + 1) * Real.sqrt ((n : ℝ) * N) = W'_n := by
      dsimp [W_n, W'_n, A, M_marg]; rw [Real.sqrt_mul hn_pos.le N]; ring
    set M_real : ℝ := (Real.sqrt (n : ℝ)) ^ n * Real.exp ((n : ℝ) * R_in)
    have hMreal_ge_exp : Real.exp ((n : ℝ) * R_in) ≤ M_real :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hsqn_ge1)
    have hLm1_nat_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    have hq_small : M_real ^ (L - 1) *
        ((Real.sqrt (n : ℝ)) ^ (-((n * (L - 1) : ℕ) : ℝ)) *
          Real.exp (-(n : ℝ) * (E_box - η))) ≤ 1 / 4 := by
      have hpow : M_real ^ (L - 1) =
          (Real.sqrt (n : ℝ)) ^ (n * (L - 1)) * Real.exp ((n : ℝ) * (((L : ℝ) - 1) * R_in)) := by
        dsimp [M_real]; rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        congr 2; rw [hLm1_cast]; ring
      have hsq_cancel : (Real.sqrt (n : ℝ)) ^ (n * (L - 1)) *
          (Real.sqrt (n : ℝ)) ^ (-((n * (L - 1) : ℕ) : ℝ)) = 1 := by
        rw [Real.rpow_neg hsqn_pos.le, Real.rpow_natCast,
          mul_inv_cancel₀ (pow_pos hsqn_pos _).ne']
      rw [hpow, show (Real.sqrt (n : ℝ)) ^ (n * (L - 1)) *
            Real.exp ((n : ℝ) * (((L : ℝ) - 1) * R_in)) *
            ((Real.sqrt (n : ℝ)) ^ (-((n * (L - 1) : ℕ) : ℝ)) *
              Real.exp (-(n : ℝ) * (E_box - η))) =
          ((Real.sqrt (n : ℝ)) ^ (n * (L - 1)) *
              (Real.sqrt (n : ℝ)) ^ (-((n * (L - 1) : ℕ) : ℝ))) *
            (Real.exp ((n : ℝ) * (((L : ℝ) - 1) * R_in)) *
              Real.exp (-(n : ℝ) * (E_box - η))) by ring,
        hsq_cancel, one_mul, ← Real.exp_add,
        show (n : ℝ) * (((L : ℝ) - 1) * R_in) + -(n : ℝ) * (E_box - η) =
          -(n : ℝ) * ((E_box - η) - ((L : ℝ) - 1) * R_in) by ring]
      exact hn_small
    obtain ⟨C₀, hC₀_fin, hC₀_ne, hC₀_box, hC₀_pack, hC₀_card_ge⟩ :=
      exists_expurgated_cube_avgRad_code hn1 hL (mul_pos hc_pos hsqn_pos) hN
        (((le_max_left _ _).trans hexp_big).trans hMreal_ge_exp)
        (by rw [le_div_iff₀ (by positivity)]
            linarith [((le_max_right _ _).trans hexp_big).trans hMreal_ge_exp])
        hn_prob hq_small
    refine ⟨periodicTiling n W_n C₀, isUnboundedAvgRadPacking_periodicTiling hn1 hL hN
      (by linarith [mul_pos hc_pos hsqn_pos]) (hW_diff.symm ▸ hC₀_box) hC₀_pack, ?_⟩
    rw [← unboundedRate_def]
    refine le_trans ?_ (unboundedRate_periodicTiling_ge hn1 (mul_pos hA_pos hsqn_pos)
      hC₀_fin hC₀_ne fun u hu j ↦ ⟨(hC₀_box hu j).1, lt_of_le_of_lt (hC₀_box hu j).2
        (by dsimp [W'_n, W_n, A]; nlinarith [hMmarg_pos, hsqn_pos])⟩)
    rw [EReal.coe_le_coe_iff]
    have hlog_card : (n : ℝ) * (Real.log (Real.sqrt (n : ℝ)) + R_in) -
        Real.log (4 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (C₀.ncard : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hC₀_card_ge
      rw [Real.log_div (by positivity) (by positivity),
        show Real.log M_real = (n : ℝ) * (Real.log (Real.sqrt (n : ℝ)) + R_in) by
          dsimp [M_real]
          rw [Real.log_mul (pow_pos hsqn_pos n).ne' (Real.exp_pos _).ne',
            Real.log_pow, Real.log_exp]; ring] at h1
      exact h1
    have hdiv : Real.log (Real.sqrt (n : ℝ)) + R_in - ε / 4 ≤
        (n : ℝ)⁻¹ * Real.log (C₀.ncard : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hn_pos]; nlinarith
    have hlog_Wn : Real.log W_n = Real.log A + Real.log (Real.sqrt (n : ℝ)) := by
      dsimp [W_n]; rw [Real.log_mul hA_pos.ne' hsqn_pos.ne']
    have hlog_Ac_sub : Real.log A - Real.log c < ε / 4 := by
      rwa [← Real.log_div hA_pos.ne' hc_pos.ne']
    dsimp [R_in] at hdiv; linarith
  exact ⟨havg, havg.trans (unboundedAvgRadCapacity_le_unboundedCapacity hN.le h1L)⟩

/-- Large-`L` convergence of `unboundedPPPLowerBound N L` to `(1 / 2) * log (1 / (2πe N))`. -/
theorem tendsto_unboundedPPPLowerBound_atTop {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ unboundedPPPLowerBound N L) atTop
      (nhds ((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos; have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hfrac : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1) / (L : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℕ ↦ (1 : ℝ) - (L : ℝ)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    exact h1.congr' ((eventually_ge_atTop 1).mono fun L hL ↦ by
      field_simp [Nat.cast_ne_zero.2 (by omega : L ≠ 0)])
  have hlog1 : Tendsto
      (fun L : ℕ ↦ (1 / 2 : ℝ) *
        Real.log ((((L : ℝ) - 1) / (L : ℝ)) / (2 * Real.pi * Real.exp 1 * N)))
      atTop (nhds ((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)))) :=
    ((Real.continuousAt_log (by positivity)).tendsto.comp
      (hfrac.div_const (2 * Real.pi * Real.exp 1 * N))).const_mul (1 / 2 : ℝ)
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h; exact h.comp tendsto_natCast_atTop_atTop
  have htail : Tendsto
      (fun L : ℕ ↦ (1 / 2 : ℝ) * (((L : ℝ) / ((L : ℝ) - 1)) * (Real.log (L : ℝ) / (L : ℝ))))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun L : ℕ ↦ (L : ℝ) / ((L : ℝ) - 1)) atTop (nhds 1) := by
      simpa [inv_div] using hfrac.inv₀ one_ne_zero
    simpa only [one_mul, mul_zero] using (hinv.mul hlog_div).const_mul (1 / 2 : ℝ)
  have hsub : Tendsto
      (fun L : ℕ ↦ (1 / 2 : ℝ) *
          Real.log ((((L : ℝ) - 1) / (L : ℝ)) / (2 * Real.pi * Real.exp 1 * N)) -
        (1 / 2 : ℝ) * (((L : ℝ) / ((L : ℝ) - 1)) * (Real.log (L : ℝ) / (L : ℝ))))
      atTop (nhds ((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)))) := by
    simpa only [sub_zero] using hlog1.sub htail
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hLm1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  rw [unboundedPPPLowerBound_def,
    show (((L : ℝ) - 1) / (L : ℝ)) / (2 * Real.pi * Real.exp 1 * N) =
      ((L : ℝ) - 1) / (2 * Real.pi * Real.exp 1 * N * (L : ℝ)) by
      field_simp [hLpos.ne', hpi.ne', he.ne', hN.ne']]
  congr 1; field_simp [hLpos.ne', hLm1.ne']

/-- Quantitative large-`L` gap for `unboundedPPPLowerBound`: for `0 < N`, `0 < ε ≤ 1 / 2`, and
`⌈(1 / ε) * log (1 / ε)⌉₊ + 1 ≤ L`,
`(1 / 2) * log (1 / (2πe N)) - (5 / 2) * ε ≤ unboundedPPPLowerBound N L`. -/
theorem unboundedPPPLowerBound_large_L_gap {N ε : ℝ} (hN : 0 < N) (hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) {L : ℕ} (hL_ge : Nat.ceil ((1 / ε) * Real.log (1 / ε)) + 1 ≤ L) :
    (1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) - (5 / 2) * ε ≤
      unboundedPPPLowerBound N L := by
  have hpi : 0 < Real.pi := Real.pi_pos; have he : 0 < Real.exp 1 := Real.exp_pos 1
  set u : ℝ := 1 / ε
  have hu_ge_two : 2 ≤ u := by dsimp [u]; rw [le_div_iff₀ hε0]; linarith
  have hu_pos : 0 < u := by linarith
  have hlog_u_gt : 1 / 2 < Real.log u :=
    lt_of_lt_of_le log_two_gt_half_ll (Real.log_le_log two_pos hu_ge_two)
  set m : ℝ := u * Real.log u
  have hm_gt : 1 < m := by dsimp [m]; nlinarith
  have hm_pos : 0 < m := by linarith
  have hLm1_ge_m : m ≤ (L : ℝ) - 1 := by
    have hcast : (Nat.ceil m : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈m⌉₊ ≤ L - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hcast
    exact (Nat.le_ceil m).trans hcast
  have hLm1_pos : 0 < (L : ℝ) - 1 := by linarith
  have hL_pos : 0 < (L : ℝ) := by linarith
  have hdecomp : unboundedPPPLowerBound N L =
      (1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) -
        (1 / 2) * (Real.log (L : ℝ) / ((L : ℝ) - 1) + Real.log ((L : ℝ) / ((L : ℝ) - 1))) := by
    rw [unboundedPPPLowerBound_def,
      show ((L : ℝ) - 1) / (2 * Real.pi * Real.exp 1 * N * (L : ℝ)) =
        (1 / (2 * Real.pi * Real.exp 1 * N)) / ((L : ℝ) / ((L : ℝ) - 1)) by
        field_simp [hL_pos.ne', hLm1_pos.ne', hpi.ne', he.ne', hN.ne'],
      Real.log_div (by positivity) (div_pos hL_pos hLm1_pos).ne']
    field_simp [hLm1_pos.ne']; ring
  have hlog_ratio_le : Real.log ((L : ℝ) / ((L : ℝ) - 1)) ≤ 1 / ((L : ℝ) - 1) := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hL_pos hLm1_pos),
      show (L : ℝ) / ((L : ℝ) - 1) - 1 = 1 / ((L : ℝ) - 1) by field_simp [hLm1_pos.ne']; ring]
  have hlogL_split : Real.log (L : ℝ) ≤ Real.log ((L : ℝ) - 1) + 1 / ((L : ℝ) - 1) := by
    linarith [Real.log_div hL_pos.ne' hLm1_pos.ne']
  set r : ℝ := ((L : ℝ) - 1) / m
  have hr_ge_one : 1 ≤ r := (one_le_div hm_pos).2 hLm1_ge_m
  have hlog_Lm1_div :
      Real.log ((L : ℝ) - 1) / ((L : ℝ) - 1) ≤ Real.log m / m + (1 / 2) * (1 / m) := by
    rw [show (L : ℝ) - 1 = m * r by dsimp [r]; field_simp [hm_pos.ne'],
      Real.log_mul hm_pos.ne' (by linarith), add_div]
    have h1 : Real.log m / (m * r) ≤ Real.log m / m :=
      div_le_div_of_nonneg_left (Real.log_nonneg hm_gt.le) hm_pos
        (le_mul_of_one_le_right hm_pos.le hr_ge_one)
    have h2 : Real.log r / (m * r) ≤ (1 / 2) * (1 / m) := by
      rw [show Real.log r / (m * r) = (Real.log r / r) * (1 / m) by
        rw [div_mul_div_comm, mul_one, mul_comm r m]]
      exact mul_le_mul_of_nonneg_right (log_div_le_half_ll (by linarith)) (by positivity)
    linarith
  have hinv_Lm1_le : 1 / ((L : ℝ) - 1) ≤ 1 / m := one_div_le_one_div_of_le hm_pos hLm1_ge_m
  have hsq_Lm1_le : 1 / ((L : ℝ) - 1) ^ 2 ≤ 1 / m :=
    one_div_le_one_div_of_le hm_pos (by nlinarith)
  have hlog_m_le : Real.log m / m ≤ 2 * ε - 1 / m := by
    have hm_eq := Real.log_mul hu_pos.ne' (by positivity : Real.log u ≠ 0)
    have hllu := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log u)
    calc Real.log m / m ≤ (2 * Real.log u - 1) / m :=
          div_le_div_of_nonneg_right (by dsimp [m] at *; linarith) hm_pos.le
      _ = 2 * ε - 1 / m := by
          have hlu_ne : Real.log u ≠ 0 := by positivity
          rw [show (2 * Real.log u - 1) / m = 2 * (1 / u) - 1 / m by
            dsimp [m]; field_simp [hu_pos.ne', hlu_ne], one_div_one_div]
  have hinv_m_le : 1 / m ≤ 2 * ε := by
    rw [show 1 / m = ε / Real.log u by
      dsimp [m, u]; field_simp [hε0.ne', (by positivity : Real.log (1 / ε) ≠ 0)],
      div_le_iff₀ (by positivity)]
    nlinarith
  have h1 : Real.log (L : ℝ) / ((L : ℝ) - 1) ≤
      Real.log ((L : ℝ) - 1) / ((L : ℝ) - 1) + 1 / ((L : ℝ) - 1) ^ 2 :=
    (div_le_div_of_nonneg_right hlogL_split hLm1_pos.le).trans_eq (by field_simp [hLm1_pos.ne'])
  rw [hdecomp]; linarith

end

end Papers.arxiv_2211_04406
