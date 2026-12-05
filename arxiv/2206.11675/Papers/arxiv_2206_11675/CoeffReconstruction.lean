module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.SemiDiscreteOperators
public import Papers.arxiv_2206_11675.LogTransform

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semi-Discrete Attenuation Coefficient Reconstruction `(3.46)`--`(3.48)`

This module formalizes the semi-discrete attenuation reconstruction formula `(3.46)`--`(3.48)` from
`arXiv:2206.11675v1`, mapping any semi-discrete modal field $W^h \in H_N^{1,h}(\Omega^h)$ into the
canonical scalar space $L^{2,h}(\Omega^h) = \mathrm{SemiDiscreteL2}\,1\,n\,m\,a\,b$:
$$a^h(\mathbf{x}^h) = -\frac{1}{2d} \int_{-d}^d \nu(\mathbf{x}^h, \alpha) \cdot
  \nabla_{\mathbf{x}^h} w^h(\mathbf{x}^h, \alpha)\,d\alpha
  + \frac{1}{2d} \int_{-d}^d e^{-w^h(\mathbf{x}^h, \alpha)} \mu_s(\mathbf{x}^h)
  \int_{-d}^d K(\mathbf{x}^h, \alpha, \beta) e^{w^h(\mathbf{x}^h, \beta)}\,d\beta\,d\alpha.$$

We prove:
1. $L^{2,h}(\Omega^h)$ well-posedness (`memLp_rteReconstructCoeff`, `rteReconstructCoeff`), together
   with `rteReconstructCoeff_def` and `rteReconstructCoeff_apply_ae`.
2. Consistency with the continuous logarithmic RTE `(3.2)` via `aCoeff_eq_integral_of_log_rte`
   (`rteReconstructCoeff_eq_of_log_rte`), a quantitative bound under horizontal centered-difference
   error (`rteReconstructCoeff_sub_aTrue_ae_le_of_log_rte`), and a constructive vertical realization
   (`exists_semiDiscreteH1_reconstruct_eq_of_vertical_log_rte`).
3. Uniform bounded-ball Lipschitz continuity on $\{W^h : \|W^h\|_{H_N^{1,h}} \le R\}$ with a
   positive constant independent of $W_1^h, W_2^h, \lambda, m, h$
   (`exists_lip_rteReconstructCoeff`).
4. Explicit zero-scattering single-mode formula and lower bounds for $\mu_s = 0, N = 1, m = 2$,
   whose constant blows up like $d^{-1/2}$ as $d \to 0^+$.

## Main declarations

* `memLp_rteReconstructCoeff`, `rteReconstructCoeff`, `rteReconstructCoeff_def`,
  `rteReconstructCoeff_apply_ae`, `rteReconstructCoeff_apply_ae_of_zero_mu`:
  semi-discrete attenuation reconstruction `(3.46)`--`(3.48)`.
* `rteReconstructCoeff_eq_of_log_rte`, `rteReconstructCoeff_sub_aTrue_ae_le_of_log_rte`,
  `exists_semiDiscreteH1_reconstruct_eq_of_vertical_log_rte`:
  consistency with `(3.2)` via `aCoeff_eq_integral_of_log_rte`.
* `exists_lip_rteReconstructCoeff`: bounded-ball Lipschitz continuity in $H_N^{1,h} \to L^{2,h}$.
* `rteZeroMuLowerConst`, `tendsto_rteZeroMuLowerConst_atTop`, `rteZeroMuLowerConst_ge_of_le_one`,
  `tendsto_rteZeroMuLowerConst_unif_atTop`, `rteReconstructCoeff_apply_ae_of_zero_mu_one_mode`,
  `norm_rteReconstructCoeff_ge_of_zero_mu_one_mode`,
  `norm_rteReconstructCoeff_ge_of_zero_mu_one_mode_m_two`,
  `norm_value_le_sub_mul_norm_derivY_of_H10`, `norm_rteReconstructCoeff_ge_H10_m_two`:
  zero-scattering single-mode formula, $d \to 0^+$ divergence, and $H_{N,0}^{1,h}$ lower bounds.

## Source correspondence

* `arXiv:2206.11675v1`, Section 3.4, `(3.46)`--`(3.48)`: `rteReconstructCoeff`,
  `rteReconstructCoeff_apply_ae`, `rteReconstructCoeff_eq_of_log_rte`.
* `arXiv:2206.11675v1`, Section 4, Theorem 4.5 and `(4.22)`:
  `exists_lip_rteReconstructCoeff`, `norm_rteReconstructCoeff_ge_H10_m_two`.

## Formalization notes

* Formalization note on `arXiv:2206.11675v1`, Section 4, Theorem 4.3 and Theorem 4.5 (`(4.31)`,
  `\label{4.22}`):
  both print $L_N^{2,h}(\Omega^h)$ for the scalar-valued attenuation field $a^h(\mathbf{x}^h)$ in
  `(3.48)`; the canonical scalar space is
  $L^{2,h}(\Omega^h) = \mathrm{SemiDiscreteL2}\,1\,n\,m\,a\,b$. Moreover, `(4.22)` omits the
  Lipschitz factor $C_a$ multiplying $\theta^n \|W_0^h - W_{\min,\lambda_2}^h\|_{H_N^{1,h}}$;
  `norm_rteReconstructCoeff_ge_H10_m_two` and `tendsto_rteZeroMuLowerConst_atTop` capture the
  $O(d^{-1/2})$ growth as $d \to 0^+$ even for $\mu_s = 0, N = 1, m = 2$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology Interval InnerProductSpace ENNReal Gradient

namespace Papers.arxiv_2206_11675

open TauCeti

local instance instIsFiniteMeasureIooCoeff (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩

/-! ### Private Helpers: Continuity, Integrability, and Pointwise Bounds -/

private lemma continuousOn_intervalIntegral {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set P} {a b : ℝ} (hab : a ≤ b)
    {f : P → ℝ → E} (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Icc a b)) :
    ContinuousOn (fun p ↦ ∫ t in a..b, f p t) s := by
  intro q hq; rw [Metric.continuousWithinAt_iff']; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_mul_lt hε |b - a|
  obtain ⟨v, hv_mem, hv⟩ :=
    (isCompact_Icc (a := a) (b := b)).mem_uniformity_of_prod hf hq (dist_mem_uniformity hδ_pos)
  have hint : ∀ p ∈ s, IntervalIntegrable (f p) volume a b := fun p hp ↦
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hp, ht⟩)
  filter_upwards [hv_mem, self_mem_nhdsWithin] with p hp_v hp_s
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint p hp_s) (hint q hq)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun t ht ↦ ?_).trans_lt
    (by linarith [mul_comm δ |b - a|])
  exact dist_eq_norm (f p t) (f q t) ▸
    (hv p hp_v t (Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc ht)).le

private lemma continuousOn_rteRayDir_coord {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (k : Fin (n + 1)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteRayDir n q.1 q.2 k)
      (rteClosedPrism n A a b ×ˢ univ) := fun _ hq ↦
  ((PiLp.continuous_apply 2 _ k).continuousAt.comp
    (contDiffAt_rteRayDir (rteSourcePoint_ne_of_last_pos hn
      (ha.trans_le (mem_rteClosedPrism.mp hq.1).2.1))).continuousAt).continuousWithinAt

private lemma continuous_rteRayDir_at_pos_y {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : 0 < x (Fin.last n)) :
    Continuous (rteRayDir n x) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (contDiffAt_rteRayDir (rteSourcePoint_ne_of_last_pos hn hx)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)

private lemma continuous_rteRayDir_coord_at_pos_y {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : 0 < x (Fin.last n)) (k : Fin (n + 1)) :
    Continuous (fun α ↦ rteRayDir n x α k) :=
  (PiLp.continuous_apply 2 _ k).comp (continuous_rteRayDir_at_pos_y hn hx)

private lemma intervalIntegral_rayDir_mul_modalExpansion {n N : ℕ} {d : ℝ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : 0 < x (Fin.last n)) (k : Fin (n + 1))
    (u : Fin N → ℝ) :
    ∫ α in (-d)..d, rteRayDir n x α k * rteModalExpansion d u α =
      ∑ r : Fin N, (∫ α in (-d)..d, rteRayDir n x α k * klibanovBasis d r α) * u r := by
  have hcRay := continuous_rteRayDir_coord_at_pos_y hn hx k
  have hfun : (fun α ↦ rteRayDir n x α k * rteModalExpansion d u α) =
      fun α ↦ ∑ r : Fin N, u r * (rteRayDir n x α k * klibanovBasis d r α) := by
    ext α; rw [rteModalExpansion_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hInt : ∀ r : Fin N, IntervalIntegrable
      (fun α ↦ u r * (rteRayDir n x α k * klibanovBasis d r α)) volume (-d) d := fun r ↦
    (continuous_const.mul (hcRay.mul (continuous_klibanovBasis d r))).intervalIntegrable (-d) d
  rw [hfun, intervalIntegral.integral_finsetSum fun r _ ↦ hInt r]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm (u r)]

private lemma continuousOn_rayDir_klibanovBasis_integral {n m N : ℕ} {A a b d : ℝ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hd : 0 < d)
    (j : InteriorGridIndex n m) (k : Fin (n + 1)) (r : Fin N) :
    ContinuousOn (fun y ↦
      ∫ α in (-d)..d, rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α k *
        klibanovBasis d r α) (Icc a b) := by
  refine continuousOn_intervalIntegral (by linarith) ?_
  have hray : ContinuousOn (fun p : ℝ × ℝ ↦
      rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) p.1) p.2 k)
      (Icc a b ×ˢ Icc (-d) d) :=
    (continuousOn_rteRayDir_coord hn ha k).comp
      (((continuous_rteGridPoint A (interiorToFullGrid hm j)).comp
        continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ ⟨rteGridPoint_mem_rteClosedPrism hA _ hp.1, trivial⟩
  exact hray.mul ((continuous_klibanovBasis d r).comp continuous_snd).continuousOn

private lemma memLp_continuousOn_mul_Lp {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    MemLp (fun y ↦ g y * f y) 2 (volume.restrict (Ioo a b)) := by
  have hm := ((hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
    (Lp.aestronglyMeasurable f)
  by_cases hab : a ≤ b
  · obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg
    refine MemLp.of_le ((Lp.memLp f).const_mul (max 0 B)) hm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_left 0 B)]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs (g y) ▸ hB y (Set.Ioo_subset_Icc_self hy)).trans (le_max_right 0 B))
      (abs_nonneg _)
  · exact MemLp.of_le ((Lp.memLp f).const_mul 0) hm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy ↦ absurd (hy.1.trans hy.2).le hab)

private lemma finset_sum_coeff_memLp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun y ↦ ∑ i ∈ s, f i y) 2 μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih hf ↦ ?_
  have h := (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
  rwa [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y from
    funext fun y ↦ Finset.sum_insert ha]

private lemma intervalCauchySchwarz_sq_of_le {c d : ℝ} (hcd : c ≤ d) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume c d)
    (hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume c d) :
    (∫ t in c..d, f t) ^ 2 ≤ (d - c) * ∫ t in c..d, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  · have hpos : 0 < d - c := sub_pos.mpr hlt
    let t : ℝ := (d - c)⁻¹ * ∫ x in c..d, f x
    have hint : 0 ≤ ∫ x in c..d, (f x - t) ^ 2 :=
      intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
    have hfun : (fun x ↦ (f x - t) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * t * f x + t ^ 2 := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add (hf2.sub (hf.const_mul (2 * t)))
        intervalIntegrable_const, intervalIntegral.integral_sub hf2 (hf.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
    have hI : ∫ x in c..d, f x = (d - c) * t := by
      dsimp [t]; rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hI] at hint ⊢
    nlinarith

private lemma intervalCauchySchwarz_sq {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-d) d)
    (hf2 : IntervalIntegrable (fun α ↦ (f α) ^ 2) volume (-d) d) :
    (∫ α in (-d)..d, f α) ^ 2 ≤ (2 * d) * ∫ α in (-d)..d, (f α) ^ 2 := by
  simpa [sub_neg_eq_add, two_mul] using intervalCauchySchwarz_sq_of_le (by linarith) hf hf2

private lemma transport_pt_sq_le {n N : ℕ} {d : ℝ} (hn : 1 ≤ n) (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : 0 < x (Fin.last n))
    (dy : Fin N → ℝ) (dx : Fin n → Fin N → ℝ) :
    (-(2 * d)⁻¹ * ∫ α in (-d)..d,
        (rteRayDir n x α (Fin.last n) * rteModalExpansion d dy α +
          ∑ i : Fin n, rteRayDir n x α i.castSucc * rteModalExpansion d (dx i) α)) ^ 2 ≤
      (2 * d)⁻¹ * ((∑ r : Fin N, dy r ^ 2) + ∑ i : Fin n, ∑ r : Fin N, dx i r ^ 2) := by
  have hle : -d ≤ d := by linarith
  let g : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun α ↦
    WithLp.toLp 2 (Fin.lastCases (rteModalExpansion d dy α)
      fun i : Fin n ↦ rteModalExpansion d (dx i) α)
  have hinner : ∀ α, (rteRayDir n x α (Fin.last n) * rteModalExpansion d dy α +
      ∑ i : Fin n, rteRayDir n x α i.castSucc * rteModalExpansion d (dx i) α) =
      ⟪rteRayDir n x α, g α⟫_ℝ := fun α ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [g, mul_comm, add_comm]
  simp_rw [hinner]
  have hf_cont : Continuous (fun α ↦ ⟪rteRayDir n x α, g α⟫_ℝ) := by
    have hg_cont : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      refine Fin.lastCases ?_ ?_ i
      · simpa using continuous_rteModalExpansion d dy
      · intro k; simpa using continuous_rteModalExpansion d (dx k))
    exact (continuous_rteRayDir_at_pos_y hn hx).inner hg_cont
  have hcs := intervalCauchySchwarz_sq hd (hf_cont.intervalIntegrable (-d) d)
    ((hf_cont.pow 2).intervalIntegrable (-d) d)
  have hgnorm_sq : ∀ α, ‖g α‖ ^ 2 = (rteModalExpansion d dy α) ^ 2 +
      ∑ i : Fin n, (rteModalExpansion d (dx i) α) ^ 2 := fun α ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp [g, Real.norm_eq_abs, sq_abs, add_comm]
  have hpt : ∀ α, (⟪rteRayDir n x α, g α⟫_ℝ) ^ 2 ≤ ‖g α‖ ^ 2 := fun α ↦ by
    have hnorm := abs_real_inner_le_norm (rteRayDir n x α) (g α)
    rw [norm_rteRayDir_eq_one (rteSourcePoint_ne_of_last_pos hn hx), one_mul] at hnorm
    exact (sq_abs ⟪rteRayDir n x α, g α⟫_ℝ).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) hnorm 2)
  have hI1 : IntervalIntegrable (fun α ↦ (rteModalExpansion d dy α) ^ 2) volume (-d) d :=
    ((continuous_rteModalExpansion d dy).pow 2).intervalIntegrable (-d) d
  have hI2i (i : Fin n) : IntervalIntegrable
      (fun α ↦ (rteModalExpansion d (dx i) α) ^ 2) volume (-d) d :=
    ((continuous_rteModalExpansion d (dx i)).pow 2).intervalIntegrable (-d) d
  have hI2 : IntervalIntegrable (fun α ↦ ∑ i : Fin n, (rteModalExpansion d (dx i) α) ^ 2)
      volume (-d) d :=
    (continuous_finsetSum univ fun i _ ↦
      (continuous_rteModalExpansion d _).pow 2).intervalIntegrable (-d) d
  have hint_g : ∫ α in (-d)..d, (⟪rteRayDir n x α, g α⟫_ℝ) ^ 2 ≤
      (∑ r : Fin N, dy r ^ 2) + ∑ i : Fin n, ∑ r : Fin N, dx i r ^ 2 := by
    refine (intervalIntegral.integral_mono_on hle
      ((hf_cont.pow 2).intervalIntegrable (-d) d) (by simp_rw [hgnorm_sq]; exact hI1.add hI2)
      fun α _ ↦ hpt α).trans_eq ?_
    simp_rw [hgnorm_sq]
    rw [intervalIntegral.integral_add hI1 hI2,
      intervalIntegral.integral_finsetSum fun i _ ↦ hI2i i,
      intervalIntegral_rteModalExpansion_sq hd dy]
    exact congrArg _
      (Finset.sum_congr rfl fun i _ ↦ intervalIntegral_rteModalExpansion_sq hd (dx i))
  rw [mul_pow, neg_sq, inv_pow]
  calc ((2 * d) ^ 2)⁻¹ * (∫ α in (-d)..d, ⟪rteRayDir n x α, g α⟫_ℝ) ^ 2
      ≤ ((2 * d) ^ 2)⁻¹ * ((2 * d) * ∫ α in (-d)..d, (⟪rteRayDir n x α, g α⟫_ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (2 * d)⁻¹ * ∫ α in (-d)..d, (⟪rteRayDir n x α, g α⟫_ℝ) ^ 2 := by
        field_simp [(by positivity : 0 < 2 * d).ne']
    _ ≤ (2 * d)⁻¹ * ((∑ r : Fin N, dy r ^ 2) + ∑ i : Fin n, ∑ r : Fin N, dx i r ^ 2) :=
        mul_le_mul_of_nonneg_left hint_g (by positivity)

private lemma memLp_transport_coeff {n m N : ℕ} {A a b d : ℝ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (hd : 0 < d) (h : ℝ) (W : SemiDiscreteH1 N n m a b)
    (j : InteriorGridIndex n m) :
    MemLp (fun y ↦ -(2 * d)⁻¹ * ∫ α in (-d)..d,
        (rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
            rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
          ∑ i : Fin n,
            rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
              rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α))
      2 (volume.restrict (Ioo a b)) := by
  have hMemY : MemLp (fun y ↦ ∑ r : Fin N,
      (∫ α in (-d)..d, rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
        klibanovBasis d r α) * (semiDiscreteDerivY hm W j r : ℝ → ℝ) y)
      2 (volume.restrict (Ioo a b)) :=
    finset_sum_coeff_memLp univ fun r _ ↦ memLp_continuousOn_mul_Lp
      (continuousOn_rayDir_klibanovBasis_integral hm hn hA ha hd j (Fin.last n) r)
      (semiDiscreteDerivY hm W j r)
  have hMemX : MemLp (fun y ↦ ∑ i : Fin n, ∑ r : Fin N,
      (∫ α in (-d)..d, rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
        klibanovBasis d r α) * (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y)
      2 (volume.restrict (Ioo a b)) :=
    finset_sum_coeff_memLp univ fun i _ ↦ finset_sum_coeff_memLp univ fun r _ ↦
      memLp_continuousOn_mul_Lp
        (continuousOn_rayDir_klibanovBasis_integral hm hn hA ha hd j i.castSucc r)
        (semiDiscreteDiffX hm h i W j r)
  refine ((hMemY.add hMemX).const_mul (-(2 * d)⁻¹)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy_pos : 0 < rteGridPoint A (interiorToFullGrid hm j) y (Fin.last n) := by
    simpa [rteGridPoint_last] using ha.trans hy.1
  let x := rteGridPoint A (interiorToFullGrid hm j) y
  have hInt (k : Fin (n + 1)) (u : Fin N → ℝ) : IntervalIntegrable
      (fun α ↦ rteRayDir n x α k * rteModalExpansion d u α) volume (-d) d :=
    ((continuous_rteRayDir_coord_at_pos_y hn hy_pos k).mul
      (continuous_rteModalExpansion d u)).intervalIntegrable _ _
  have hIntSumX : IntervalIntegrable (fun α ↦ ∑ i : Fin n, rteRayDir n x α i.castSucc *
      rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α)
      volume (-d) d :=
    (continuous_finsetSum univ fun i _ ↦
      (continuous_rteRayDir_coord_at_pos_y hn hy_pos i.castSucc).mul
        (continuous_rteModalExpansion d _)).intervalIntegrable (-d) d
  dsimp only [Pi.mul_apply, Pi.add_apply]; congr 1
  rw [intervalIntegral.integral_add (hInt (Fin.last n) _) hIntSumX,
    intervalIntegral.integral_finsetSum fun i _ ↦ hInt i.castSucc _,
    intervalIntegral_rayDir_mul_modalExpansion hn hy_pos (Fin.last n)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    (intervalIntegral_rayDir_mul_modalExpansion hn hy_pos i.castSucc _).symm)

private lemma memLp_scattering_coeff {n m N : ℕ} {A a b d : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    (hab : a < b) (hd : 0 < d) {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) :
    MemLp (fun y ↦ (2 * d)⁻¹ * ∫ α in (-d)..d,
      Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab W j y) α) *
        μs (rteGridPoint A (interiorToFullGrid hm j) y) *
        ∫ β in (-d)..d,
          K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
            Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab W j y) β))
      2 (volume.restrict (Ioo a b)) := by
  have hlt : -d ≤ d := by linarith
  have hModal : Continuous (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦
      rteModalExpansion d q.1 q.2) := by
    simp_rw [rteModalExpansion_def]
    exact continuous_finsetSum univ fun s _ ↦ (((continuous_apply s).comp
      (PiLp.continuous_ofLp 2 _)).comp continuous_fst).mul
      ((continuous_klibanovBasis d s).comp continuous_snd)
  have hRepCont := continuous_semiDiscreteRepVec hm hab W j
  have hGridCont := continuous_rteGridPoint A (interiorToFullGrid hm j)
  have hExpPos : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab W j q.1.1) q.2)) :=
    Real.continuous_exp.comp
      (hModal.comp ((hRepCont.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
  have hExpNeg : Continuous (fun q : ℝ × ℝ ↦
      Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab W j q.1) q.2)) :=
    Real.continuous_exp.comp
      ((hModal.comp ((hRepCont.comp continuous_fst).prodMk continuous_snd)).neg)
  have hK_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      K (rteGridPoint A (interiorToFullGrid hm j) q.1.1) q.1.2 q.2)
      ((Icc a b ×ˢ Icc (-d) d) ×ˢ Icc (-d) d) :=
    hK.comp ((hGridCont.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
      fun _ hq ↦ ⟨rteGridPoint_mem_rteClosedPrism hA _ hq.1.1, hq.1.2, hq.2⟩
  have hμ_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      μs (rteGridPoint A (interiorToFullGrid hm j) q.1)) (Icc a b ×ˢ Icc (-d) d) :=
    hμ.comp (hGridCont.comp continuous_fst).continuousOn
      fun _ hq ↦ rteGridPoint_mem_rteClosedPrism hA _ hq.1
  have hc : ContinuousOn (fun y ↦ (2 * d)⁻¹ * ∫ α in (-d)..d,
      Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab W j y) α) *
        μs (rteGridPoint A (interiorToFullGrid hm j) y) *
        ∫ β in (-d)..d,
          K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
            Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab W j y) β)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_intervalIntegral hlt
      ((hExpNeg.continuousOn.mul hμ_cont).mul
        (continuousOn_intervalIntegral hlt (hK_cont.mul hExpPos.continuousOn))))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    B (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ hB y (Set.Ioo_subset_Icc_self hy))

/-! ### Section 1: Semi-Discrete Attenuation Reconstruction `(3.46)`--`(3.48)` -/

/-- `L²(a, b)` integrability of the pointwise attenuation reconstruction formula along every
interior spatial grid line. -/
theorem memLp_rteReconstructCoeff (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (_s : Fin 1) :
    MemLp (fun y ↦
      (-(2 * d)⁻¹ * ∫ α in (-d)..d,
          (rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
              rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
            ∑ i : Fin n,
              rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
                rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α)) +
        (2 * d)⁻¹ * ∫ α in (-d)..d,
          Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab W j y) α) *
            μs (rteGridPoint A (interiorToFullGrid hm j) y) *
            ∫ β in (-d)..d,
              K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
                Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab W j y) β))
      2 (volume.restrict (Ioo a b)) :=
  ((memLp_transport_coeff hm hn hA ha hd h W j).add
    (memLp_scattering_coeff hm hA hab hd hμ hK W j)).ae_eq (Eventually.of_forall fun _ ↦ rfl)

/-- Semi-discrete attenuation coefficient reconstruction, mapping any
`W : SemiDiscreteH1 N n m a b` into the canonical scalar space `SemiDiscreteL2 1 n m a b`. -/
def rteReconstructCoeff (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) : SemiDiscreteL2 1 n m a b :=
  mkSemiDiscreteL2
    (fun j _ y ↦
      (-(2 * d)⁻¹ * ∫ α in (-d)..d,
          (rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
              rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
            ∑ i : Fin n,
              rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
                rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α)) +
        (2 * d)⁻¹ * ∫ α in (-d)..d,
          Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab W j y) α) *
            μs (rteGridPoint A (interiorToFullGrid hm j) y) *
            ∫ β in (-d)..d,
              K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
                Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab W j y) β))
    (memLp_rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W)

/-- Definitional formula for `rteReconstructCoeff`. -/
theorem rteReconstructCoeff_def (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W =
      mkSemiDiscreteL2
        (fun j _ y ↦
          (-(2 * d)⁻¹ * ∫ α in (-d)..d,
              (rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
                  rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
                ∑ i : Fin n,
                  rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
                    rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α)) +
            (2 * d)⁻¹ * ∫ α in (-d)..d,
              Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab W j y) α) *
                μs (rteGridPoint A (interiorToFullGrid hm j) y) *
                ∫ β in (-d)..d,
                  K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
                    Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab W j y) β))
        (memLp_rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W) := by rfl

/-- Almost-everywhere evaluation of `rteReconstructCoeff` along every interior vertical grid line
`j` on `(a, b)`. -/
theorem rteReconstructCoeff_apply_ae {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin 1) :
    (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W j s : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] fun y ↦
        (-(2 * d)⁻¹ * ∫ α in (-d)..d,
            (rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
                rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
              ∑ i : Fin n,
                rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
                  rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α)) +
          (2 * d)⁻¹ * ∫ α in (-d)..d,
            Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab W j y) α) *
              μs (rteGridPoint A (interiorToFullGrid hm j) y) *
              ∫ β in (-d)..d,
                K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
                  Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab W j y) β) := by
  rw [rteReconstructCoeff_def]
  exact mkSemiDiscreteL2_apply_ae _ _ j s

/-- Almost-everywhere simplification of `rteReconstructCoeff` when `μs = 0` (pure absorption). -/
theorem rteReconstructCoeff_apply_ae_of_zero_mu {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin 1) :
    (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd 0 hμ K hK h W j s : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] fun y ↦
        -(2 * d)⁻¹ * ∫ α in (-d)..d,
          (rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
              rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
            ∑ i : Fin n,
              rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
                rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α) := by
  filter_upwards [rteReconstructCoeff_apply_ae hm hn hA ha hab hd 0 hμ K hK h W j s] with y hy
  simpa using hy

/-! ### Section 2: Consistency with `(3.2)` via `aCoeff_eq_integral_of_log_rte` -/

private lemma transport_integrand_eq_inner_gradient {n N : ℕ} (d : ℝ)
    {W_cont : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W_cont x) (α : ℝ) :
    ⟪rteRayDir n x α, ∇ (fun z ↦ rteModalExpansion d (fun r ↦ W_cont z r) α) x⟫_ℝ =
      rteRayDir n x α (Fin.last n) * rteModalExpansion d (rteSpatialDerivY W_cont x) α +
        ∑ i : Fin n, rteRayDir n x α i.castSucc *
          rteModalExpansion d (rteSpatialDerivX i W_cont x) α := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [Real.inner_apply, gradient_rteModalExpansion_last d hW α,
    gradient_rteModalExpansion_castSucc d _ hW α, mul_comm]
  rw [add_comm]

private lemma intervalIntegrable_transport_cont {n N : ℕ} {d : ℝ} (hn : 1 ≤ n)
    {W_cont : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : 0 < x (Fin.last n))
    (hW : DifferentiableAt ℝ W_cont x) :
    IntervalIntegrable
      (fun α ↦ ⟪rteRayDir n x α, ∇ (fun z ↦ rteModalExpansion d (fun r ↦ W_cont z r) α) x⟫_ℝ)
      volume (-d) d := by
  simp_rw [transport_integrand_eq_inner_gradient d hW]
  exact (((continuous_rteRayDir_coord_at_pos_y hn hx (Fin.last n)).mul
    (continuous_rteModalExpansion d _)).add (continuous_finsetSum univ fun i _ ↦
      (continuous_rteRayDir_coord_at_pos_y hn hx i.castSucc).mul
        (continuous_rteModalExpansion d _))).intervalIntegrable (-d) d

/-- Quantitative logarithmic-RTE consistency error bound along every interior grid line: if a
differentiable modal ansatz `W_cont` solves the logarithmic RTE with attenuation `aTrue` on
interior grid lines and `W` agrees `a.e.` with `W_cont` and `∂_y W_cont`, while
`semiDiscreteDiffX` approximates `∂_{x_i} W_cont` within `ε_FD` almost everywhere on `(a, b)`,
then `rteReconstructCoeff` agrees with `aTrue` up to
`Real.sqrt ((n : ℝ) * (N : ℝ) / (2 * d)) * ε_FD`. -/
theorem rteReconstructCoeff_sub_aTrue_ae_le_of_log_rte {n m : ℕ} {A a b d : ℝ} {N : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b)
    (W_cont : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (aTrue : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hdiff : ∀ j : InteriorGridIndex n m, ∀ y ∈ Ioo a b,
      DifferentiableAt ℝ W_cont (rteGridPoint A (interiorToFullGrid hm j) y))
    (hrte : ∀ j : InteriorGridIndex n m, ∀ y ∈ Ioo a b, ∀ α ∈ Ioo (-d) d,
      ⟪rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α,
          ∇ (fun z ↦ rteModalExpansion d (fun r ↦ W_cont z r) α)
            (rteGridPoint A (interiorToFullGrid hm j) y)⟫_ℝ +
        aTrue (rteGridPoint A (interiorToFullGrid hm j) y) =
      Real.exp (-rteModalExpansion d (fun r ↦ W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r)
          α) *
        μs (rteGridPoint A (interiorToFullGrid hm j) y) *
        ∫ β in (-d)..d, K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
          Real.exp (rteModalExpansion d
            (fun r ↦ W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r) β))
    (hval : ∀ j : InteriorGridIndex n m, ∀ r : Fin N,
      (semiDiscreteValue hm W j r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r)
    (hdy : ∀ j : InteriorGridIndex n m, ∀ r : Fin N,
      (semiDiscreteDerivY hm W j r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ rteSpatialDerivY W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r)
    {ε_FD : ℝ} (hε : 0 ≤ ε_FD)
    (hdx : ∀ j : InteriorGridIndex n m, ∀ i : Fin n, ∀ r : Fin N,
      ∀ᵐ y ∂volume.restrict (Ioo a b),
        |(semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y -
          rteSpatialDerivX i W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r| ≤ ε_FD)
    (j : InteriorGridIndex n m) (s : Fin 1) :
    ∀ᵐ y ∂volume.restrict (Ioo a b),
      |(rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W j s : ℝ → ℝ) y -
        aTrue (rteGridPoint A (interiorToFullGrid hm j) y)| ≤
        Real.sqrt ((n : ℝ) * (N : ℝ) / (2 * d)) * ε_FD := by
  have hrep_ae : ∀ r : Fin N,
      (fun y ↦ semiDiscreteRepVec hm hab W j y r) =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r := fun r ↦ by
    filter_upwards [value_ae_eq_semiDiscreteRep hab W (interiorToFullGrid hm j) r, hval j r,
      ae_restrict_mem measurableSet_Ioo] with y hrep hv _
    rw [semiDiscreteRepVec_apply, ← hrep]
    simpa [semiDiscreteValue_apply] using hv
  filter_upwards [rteReconstructCoeff_apply_ae hm hn hA ha hab hd μs hμ K hK h W j s,
    eventually_all.mpr hrep_ae, eventually_all.mpr (hdy j),
    eventually_all.mpr fun i : Fin n ↦ eventually_all.mpr (hdx j i),
    ae_restrict_mem measurableSet_Ioo] with y hy hrep hdy_y hdx_y hyI
  let x := rteGridPoint A (interiorToFullGrid hm j) y
  have hx_pos : 0 < x (Fin.last n) := by simpa [x, rteGridPoint_last] using ha.trans hyI.1
  have hWx := hdiff j y hyI
  have haTrue_eq := aCoeff_eq_integral_of_log_rte hd (hrte j y hyI)
    (intervalIntegrable_transport_cont hn hx_pos hWx)
  let err : Fin n → Fin N → ℝ := fun i r ↦
    (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y - rteSpatialDerivX i W_cont x r
  have hint1 : IntervalIntegrable (fun α ↦
      rteRayDir n x α (Fin.last n) * rteModalExpansion d (rteSpatialDerivY W_cont x) α +
        ∑ i : Fin n, rteRayDir n x α i.castSucc *
          rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α)
      volume (-d) d :=
    (((continuous_rteRayDir_coord_at_pos_y hn hx_pos (Fin.last n)).mul
      (continuous_rteModalExpansion d _)).add (continuous_finsetSum univ fun i _ ↦
        (continuous_rteRayDir_coord_at_pos_y hn hx_pos i.castSucc).mul
          (continuous_rteModalExpansion d _))).intervalIntegrable (-d) d
  have hint2 := intervalIntegrable_transport_cont (d := d) hn hx_pos hWx
  have hsub_eq :
      (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W j s : ℝ → ℝ) y -
        aTrue x =
      -(2 * d)⁻¹ * ∫ α in (-d)..d,
        (rteRayDir n x α (Fin.last n) * rteModalExpansion d (0 : Fin N → ℝ) α +
          ∑ i : Fin n, rteRayDir n x α i.castSucc * rteModalExpansion d (err i) α) := by
    rw [hy, haTrue_eq,
      show ⇑(semiDiscreteRepVec hm hab W j y) = fun r ↦ W_cont x r from funext hrep,
      show (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) = rteSpatialDerivY W_cont x from
        funext hdy_y]
    rw [show ∀ a1 b1 s1 : ℝ, (-(2 * d)⁻¹ * a1 + (2 * d)⁻¹ * s1) -
        (-(2 * d)⁻¹ * b1 + (2 * d)⁻¹ * s1) = -(2 * d)⁻¹ * (a1 - b1) from fun _ _ _ ↦ by ring,
      ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [transport_integrand_eq_inner_gradient d hWx α, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, show rteModalExpansion d (0 : Fin N → ℝ) α = 0 by
        simp [rteModalExpansion_apply], mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, ← rteModalExpansion_sub]; rfl
  rw [hsub_eq]
  have herr_sum : ∑ i : Fin n, ∑ r : Fin N, (err i r) ^ 2 ≤ (n : ℝ) * (N : ℝ) * ε_FD ^ 2 :=
    calc ∑ i : Fin n, ∑ r : Fin N, (err i r) ^ 2
        ≤ ∑ _i : Fin n, ∑ _r : Fin N, ε_FD ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
            (sq_abs (err i r)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hdx_y i r) 2)
      _ = (n : ℝ) * (N : ℝ) * ε_FD ^ 2 := by simp [mul_assoc]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hε)
  rw [sq_abs, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  refine (transport_pt_sq_le hn hd hx_pos (0 : Fin N → ℝ) err).trans ?_
  rw [show (∑ r : Fin N, (0 : Fin N → ℝ) r ^ 2) = 0 by simp, zero_add]
  refine (mul_le_mul_of_nonneg_left herr_sum (by positivity)).trans_eq ?_
  field_simp [hd.ne']

/-- Exact logarithmic-RTE consistency: when a differentiable modal ansatz `W_cont` solves the
logarithmic RTE with attenuation `aTrue` along interior grid lines and `W` matches `W_cont`,
`∂_y W_cont`, and `∂_{x_i} W_cont` almost everywhere on `(a, b)`, `rteReconstructCoeff` agrees
almost everywhere with `aTrue`. -/
theorem rteReconstructCoeff_eq_of_log_rte {n m : ℕ} {A a b d : ℝ} {N : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b)
    (W_cont : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (aTrue : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hdiff : ∀ j : InteriorGridIndex n m, ∀ y ∈ Ioo a b,
      DifferentiableAt ℝ W_cont (rteGridPoint A (interiorToFullGrid hm j) y))
    (hrte : ∀ j : InteriorGridIndex n m, ∀ y ∈ Ioo a b, ∀ α ∈ Ioo (-d) d,
      ⟪rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α,
          ∇ (fun z ↦ rteModalExpansion d (fun r ↦ W_cont z r) α)
            (rteGridPoint A (interiorToFullGrid hm j) y)⟫_ℝ +
        aTrue (rteGridPoint A (interiorToFullGrid hm j) y) =
      Real.exp (-rteModalExpansion d (fun r ↦ W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r)
          α) *
        μs (rteGridPoint A (interiorToFullGrid hm j) y) *
        ∫ β in (-d)..d, K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
          Real.exp (rteModalExpansion d
            (fun r ↦ W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r) β))
    (hval : ∀ j : InteriorGridIndex n m, ∀ r : Fin N,
      (semiDiscreteValue hm W j r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r)
    (hdy : ∀ j : InteriorGridIndex n m, ∀ r : Fin N,
      (semiDiscreteDerivY hm W j r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ rteSpatialDerivY W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r)
    (hdx : ∀ j : InteriorGridIndex n m, ∀ i : Fin n, ∀ r : Fin N,
      (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ rteSpatialDerivX i W_cont (rteGridPoint A (interiorToFullGrid hm j) y) r)
    (j : InteriorGridIndex n m) (s : Fin 1) :
    (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W j s : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] fun y ↦ aTrue (rteGridPoint A (interiorToFullGrid hm j) y) := by
  have hdx0 : ∀ j' : InteriorGridIndex n m, ∀ i : Fin n, ∀ r : Fin N,
      ∀ᵐ y ∂volume.restrict (Ioo a b),
        |(semiDiscreteDiffX hm h i W j' r : ℝ → ℝ) y -
          rteSpatialDerivX i W_cont (rteGridPoint A (interiorToFullGrid hm j') y) r| ≤ 0 :=
    fun j' i r ↦ by filter_upwards [hdx j' i r] with y hy; rw [hy, sub_self, abs_zero]
  filter_upwards [rteReconstructCoeff_sub_aTrue_ae_le_of_log_rte hm hn hA ha hab hd μs hμ K hK h W
    W_cont aTrue hdiff hrte hval hdy le_rfl hdx0 j s] with y hy
  rw [mul_zero] at hy
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hy)

/-- Constructive consistency realization: for any `C¹` vertical modal profile
`W_vert : ℝ → EuclideanSpace ℝ (Fin N)` solving the logarithmic RTE on interior grid lines with
attenuation `aTrue`, there exists `W : SemiDiscreteH1 N n m a b` whose `rteReconstructCoeff`
agrees almost everywhere on `(a, b)` with `aTrue`. -/
theorem exists_semiDiscreteH1_reconstruct_eq_of_vertical_log_rte {n m : ℕ} {A a b d : ℝ} {N : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W_vert : ℝ → EuclideanSpace ℝ (Fin N)) (hW_c1 : ContDiff ℝ 1 W_vert)
    (aTrue : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hrte : ∀ j : InteriorGridIndex n m, ∀ y ∈ Ioo a b, ∀ α ∈ Ioo (-d) d,
      ⟪rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α,
          ∇ (fun z ↦ rteModalExpansion d (fun r ↦ W_vert (z (Fin.last n)) r) α)
            (rteGridPoint A (interiorToFullGrid hm j) y)⟫_ℝ +
        aTrue (rteGridPoint A (interiorToFullGrid hm j) y) =
      Real.exp (-rteModalExpansion d (W_vert y) α) *
        μs (rteGridPoint A (interiorToFullGrid hm j) y) *
        ∫ β in (-d)..d, K (rteGridPoint A (interiorToFullGrid hm j) y) α β *
          Real.exp (rteModalExpansion d (W_vert y) β)) :
    ∃ W : SemiDiscreteH1 N n m a b, ∀ (j : InteriorGridIndex n m) (s : Fin 1),
      (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W j s : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)]
          fun y ↦ aTrue (rteGridPoint A (interiorToFullGrid hm j) y) := by
  have hcomp : ∀ r : Fin N, ∃ v : W1p volume (rteIntervalOpen a b) 2,
      (W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ W_vert t r) ∧
      (W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] gradient (fun t ↦ W_vert t r) :=
    fun r ↦ W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
      ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hW_c1).contDiffOn
      isCompact_Icc Set.Ioo_subset_Icc_self (subset_univ _)
  choose v hv_val hv_grad using hcomp
  let W : SemiDiscreteH1 N n m a b := fun _ r ↦ v r
  let W_cont : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ W_vert (z (Fin.last n))
  let hproj_last : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
  have hproj_fd : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w (Fin.last n)) hproj_last z :=
    fun z ↦ by
      simpa only [hproj_last, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).hasFDerivAt
  have hfd_cont : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      HasFDerivAt W_cont ((fderiv ℝ W_vert (z (Fin.last n))).comp hproj_last) z := fun z ↦
    (hW_c1.differentiable one_ne_zero (z (Fin.last n))).hasFDerivAt.comp z (hproj_fd z)
  refine ⟨W, fun j s ↦ rteReconstructCoeff_eq_of_log_rte hm hn hA ha hab hd μs hμ K hK h W
    W_cont aTrue (fun j' y _ ↦ (hfd_cont _).differentiableAt) ?_ ?_ ?_ ?_ j s⟩
  · intro j' y hy α hα
    simpa [W_cont, rteGridPoint_last] using hrte j' y hy α hα
  · intro j' r
    simpa [W, W_cont, semiDiscreteValue_apply, rteGridPoint_last] using hv_val r
  · intro j' r
    filter_upwards [hv_grad r] with y hy
    let x := rteGridPoint A (interiorToFullGrid hm j') y
    have hfd_w := (hW_c1.differentiable one_ne_zero y).hasFDerivAt
    have h1 : deriv (fun t ↦ W_vert t r) y = (deriv W_vert y).ofLp r := by
      have hd1 := ((EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp y hfd_w).hasDerivAt
      change HasDerivAt (fun t ↦ W_vert t r) _ y at hd1
      rw [hd1.deriv, ContinuousLinearMap.comp_apply, ← hfd_w.hasDerivAt.deriv]; rfl
    have hdir : hproj_last (EuclideanSpace.single (Fin.last n) 1) = 1 := by simp [hproj_last]
    have hx_last : x (Fin.last n) = y := by simp [x, rteGridPoint_last]
    rw [semiDiscreteDerivY_apply, rteSpatialDerivY_def, (hfd_cont x).fderiv,
      ContinuousLinearMap.comp_apply, hdir, hx_last, ← hfd_w.hasDerivAt.deriv]
    dsimp only [W]
    rw [hy, gradient_eq_deriv', h1]
  · intro j' i r
    have hzero : semiDiscreteDiffX hm h i W j' r = 0 := by rw [semiDiscreteDiffX_apply]; simp [W]
    have hx_zero : ∀ y : ℝ,
        rteSpatialDerivX i W_cont (rteGridPoint A (interiorToFullGrid hm j') y) r = 0 := fun y ↦ by
      rw [rteSpatialDerivX_def, (hfd_cont (rteGridPoint A (interiorToFullGrid hm j') y)).fderiv]
      simp [hproj_last]
    rw [hzero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy
    rw [hy, Pi.zero_apply, hx_zero y]

/-! ### Section 3: Bounded-Ball Lipschitz Continuity -/

private lemma exists_bound_klibanovBasis (d : ℝ) (N : ℕ) :
    ∃ BΨ ≥ 0, ∀ s : Fin N, ∀ α ∈ Icc (-d) d, |klibanovBasis d s α| ≤ BΨ := by
  have h1 : ∀ s : Fin N, ∃ c ≥ 0, ∀ α ∈ Icc (-d) d, |klibanovBasis d s α| ≤ c := fun s ↦ by
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := -d) (b := d)).exists_bound_of_continuousOn
      (continuous_klibanovBasis d s).continuousOn
    exact ⟨max 0 c, le_max_left _ _, fun α hα ↦
      (Real.norm_eq_abs _ ▸ hc α hα).trans (le_max_right 0 c)⟩
  choose c hc_nn hc using h1
  exact ⟨∑ s : Fin N, c s, Finset.sum_nonneg fun s _ ↦ hc_nn s, fun s α hα ↦
    (hc s α hα).trans (Finset.single_le_sum (fun r _ ↦ hc_nn r) (Finset.mem_univ s))⟩

private lemma abs_exp_sub_exp_le {R a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |Real.exp a - Real.exp b| ≤ Real.exp R * |a - b| := by
  have hderiv : ∀ x ∈ Icc (-R) R, ‖deriv Real.exp x‖ ≤ Real.exp R := fun x hx ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  simpa only [Real.norm_eq_abs] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ Real.differentiableAt_exp) hderiv (abs_le.mp hb) (abs_le.mp ha)

private lemma abs_modalExpansion_le {N : ℕ} {d BΨ : ℝ}
    (hBΨ : ∀ s : Fin N, ∀ α ∈ Icc (-d) d, |klibanovBasis d s α| ≤ BΨ)
    (v : EuclideanSpace ℝ (Fin N)) {α : ℝ} (hα : α ∈ Icc (-d) d) :
    |rteModalExpansion d v α| ≤ (N : ℝ) * BΨ * ‖v‖ := by
  rw [rteModalExpansion_apply]
  calc |∑ s : Fin N, v s * klibanovBasis d s α|
      ≤ ∑ s : Fin N, |v s * klibanovBasis d s α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin N, ‖v‖ * BΨ := Finset.sum_le_sum fun s _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v s) (hBΨ s α hα)
          (abs_nonneg _) (norm_nonneg v)
    _ = (N : ℝ) * BΨ * ‖v‖ := by simp; ring

private lemma scattering_pointwise_lip {n : ℕ} {A a b d : ℝ} {N : ℕ} (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {Bμ BK BΨ M : ℝ} (hBμ_nn : 0 ≤ Bμ) (hBK_nn : 0 ≤ BK) (hBΨ_nn : 0 ≤ BΨ)
    (hBμ : ∀ x ∈ rteClosedPrism n A a b, |μs x| ≤ Bμ)
    (hBK : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Icc (-d) d, ∀ β ∈ Icc (-d) d, |K x α β| ≤ BK)
    (hBΨ : ∀ s : Fin N, ∀ α ∈ Icc (-d) d, |klibanovBasis d s α| ≤ BΨ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (hKx : ContinuousOn (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Icc (-d) d ×ˢ Icc (-d) d))
    {v₁ v₂ : EuclideanSpace ℝ (Fin N)} (hv₁ : ‖v₁‖ ≤ M) (hv₂ : ‖v₂‖ ≤ M) :
    |((2 * d)⁻¹ * ∫ α in (-d)..d,
          Real.exp (-rteModalExpansion d v₁ α) * μs x *
            ∫ β in (-d)..d, K x α β * Real.exp (rteModalExpansion d v₁ β)) -
        ((2 * d)⁻¹ * ∫ α in (-d)..d,
          Real.exp (-rteModalExpansion d v₂ α) * μs x *
            ∫ β in (-d)..d, K x α β * Real.exp (rteModalExpansion d v₂ β))| ≤
      (2 * Bμ * BK * Real.exp ((N : ℝ) * BΨ * M) ^ 2 * ((N : ℝ) * BΨ) * (2 * d)) *
        ‖v₁ - v₂‖ := by
  let LΨ : ℝ := (N : ℝ) * BΨ; let RM : ℝ := LΨ * M; let EM : ℝ := Real.exp RM
  have hLΨ_nn : 0 ≤ LΨ := by positivity
  have hEM_pos : 0 < EM := Real.exp_pos RM
  have hlt : -d ≤ d := by linarith
  have hlen : |d - -d| = 2 * d := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  let I : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun v α ↦
    ∫ β in (-d)..d, K x α β * Real.exp (rteModalExpansion d v β)
  have hI_int : ∀ (v : EuclideanSpace ℝ (Fin N)) (α : ℝ), α ∈ Icc (-d) d →
      IntervalIntegrable (fun β ↦ K x α β * Real.exp (rteModalExpansion d v β)) volume (-d) d :=
    fun v α hα ↦ ContinuousOn.intervalIntegrable_of_Icc hlt <|
      (hKx.comp (continuousOn_const.prodMk continuousOn_id) fun _ hβ ↦ ⟨hα, hβ⟩).mul
        (Real.continuous_exp.comp (continuous_rteModalExpansion d v)).continuousOn
  have hO_int : ∀ v : EuclideanSpace ℝ (Fin N), IntervalIntegrable (fun α ↦
      Real.exp (-rteModalExpansion d v α) * μs x * I v α) volume (-d) d := fun v ↦
    ContinuousOn.intervalIntegrable_of_Icc hlt <|
      ((Real.continuous_exp.comp (continuous_rteModalExpansion d v).neg).continuousOn.mul
        continuousOn_const).mul <| continuousOn_intervalIntegral hlt
        (hKx.mul ((Real.continuous_exp.comp (continuous_rteModalExpansion d v)).comp
          continuous_snd).continuousOn)
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
    ← intervalIntegral.integral_sub (hO_int v₁) (hO_int v₂)]
  let C_out : ℝ := 2 * Bμ * BK * EM ^ 2 * LΨ * (2 * d) * ‖v₁ - v₂‖
  have hw_le : ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ M → ∀ γ ∈ Icc (-d) d,
      |rteModalExpansion d v γ| ≤ RM := fun v hv γ hγ ↦
    (abs_modalExpansion_le hBΨ v hγ).trans (mul_le_mul_of_nonneg_left hv hLΨ_nn)
  have hbound : |∫ α in (-d)..d,
      (Real.exp (-rteModalExpansion d v₁ α) * μs x * I v₁ α -
        Real.exp (-rteModalExpansion d v₂ α) * μs x * I v₂ α)| ≤ C_out * (2 * d) := by
    rw [← Real.norm_eq_abs, show C_out * (2 * d) = C_out * |d - -d| from hlen ▸ rfl]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := C_out) fun α hα_mem ↦ ?_
    have hα : α ∈ Icc (-d) d := Set.uIcc_of_le hlt ▸ Set.uIoc_subset_uIcc hα_mem
    have hw₁ : |-rteModalExpansion d v₁ α| ≤ RM := by rw [abs_neg]; exact hw_le v₁ hv₁ α hα
    have hw₂ : |-rteModalExpansion d v₂ α| ≤ RM := by rw [abs_neg]; exact hw_le v₂ hv₂ α hα
    have hw_diff : |-rteModalExpansion d v₁ α - -rteModalExpansion d v₂ α| ≤ LΨ * ‖v₁ - v₂‖ := by
      rw [neg_sub_neg, abs_sub_comm, ← rteModalExpansion_sub]
      exact abs_modalExpansion_le hBΨ (v₁ - v₂) hα
    have hexp_diff : |Real.exp (-rteModalExpansion d v₁ α) -
        Real.exp (-rteModalExpansion d v₂ α)| ≤ EM * LΨ * ‖v₁ - v₂‖ :=
      ((abs_exp_sub_exp_le hw₁ hw₂).trans
        (mul_le_mul_of_nonneg_left hw_diff hEM_pos.le)).trans_eq (by ring)
    have hexp₂ : |Real.exp (-rteModalExpansion d v₂ α)| ≤ EM := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (abs_le.mp hw₂).2
    have hI₁ : |I v₁ α| ≤ BK * EM * (2 * d) := by
      rw [← Real.norm_eq_abs, show BK * EM * (2 * d) = (BK * EM) * |d - -d| from hlen ▸ rfl]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ_mem ↦ ?_
      have hβ : β ∈ Icc (-d) d := Set.uIcc_of_le hlt ▸ Set.uIoc_subset_uIcc hβ_mem
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hBK x hx α hα β hβ)
        (Real.exp_le_exp.mpr (abs_le.mp (hw_le v₁ hv₁ β hβ)).2) (Real.exp_pos _).le hBK_nn
    have hI_diff : |I v₁ α - I v₂ α| ≤ BK * EM * LΨ * (2 * d) * ‖v₁ - v₂‖ := by
      dsimp [I]
      rw [← Real.norm_eq_abs, ← intervalIntegral.integral_sub (hI_int v₁ α hα) (hI_int v₂ α hα),
        show BK * EM * LΨ * (2 * d) * ‖v₁ - v₂‖ = (BK * EM * LΨ * ‖v₁ - v₂‖) * |d - -d| by
          rw [hlen]; ring]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ_mem ↦ ?_
      have hβ : β ∈ Icc (-d) d := Set.uIcc_of_le hlt ▸ Set.uIoc_subset_uIcc hβ_mem
      have hw_diffβ : |rteModalExpansion d v₁ β - rteModalExpansion d v₂ β| ≤ LΨ * ‖v₁ - v₂‖ := by
        rw [← rteModalExpansion_sub]; exact abs_modalExpansion_le hBΨ (v₁ - v₂) hβ
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact (mul_le_mul (hBK x hx α hα β hβ)
        ((abs_exp_sub_exp_le (hw_le v₁ hv₁ β hβ) (hw_le v₂ hv₂ β hβ)).trans
          (mul_le_mul_of_nonneg_left hw_diffβ hEM_pos.le)) (abs_nonneg _) hBK_nn).trans_eq
        (by ring)
    have hmul_sub : |Real.exp (-rteModalExpansion d v₁ α) * I v₁ α -
          Real.exp (-rteModalExpansion d v₂ α) * I v₂ α| ≤
        |Real.exp (-rteModalExpansion d v₁ α) - Real.exp (-rteModalExpansion d v₂ α)| * |I v₁ α| +
          |Real.exp (-rteModalExpansion d v₂ α)| * |I v₁ α - I v₂ α| := by
      rw [show Real.exp (-rteModalExpansion d v₁ α) * I v₁ α -
            Real.exp (-rteModalExpansion d v₂ α) * I v₂ α =
          (Real.exp (-rteModalExpansion d v₁ α) - Real.exp (-rteModalExpansion d v₂ α)) *
            I v₁ α + Real.exp (-rteModalExpansion d v₂ α) * (I v₁ α - I v₂ α) by ring]
      exact (abs_add_le (_ : ℝ) _).trans_eq (by rw [abs_mul, abs_mul])
    rw [Real.norm_eq_abs, show Real.exp (-rteModalExpansion d v₁ α) * μs x * I v₁ α -
        Real.exp (-rteModalExpansion d v₂ α) * μs x * I v₂ α =
        μs x * (Real.exp (-rteModalExpansion d v₁ α) * I v₁ α -
          Real.exp (-rteModalExpansion d v₂ α) * I v₂ α) by ring, abs_mul]
    refine (mul_le_mul (hBμ x hx) hmul_sub (abs_nonneg _) hBμ_nn).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hexp_diff hI₁ (abs_nonneg _) (by positivity))
      (mul_le_mul hexp₂ hI_diff (abs_nonneg _) hEM_pos.le)) hBμ_nn).trans_eq ?_
    dsimp [C_out]; ring
  calc (2 * d)⁻¹ * |∫ α in (-d)..d, _|
      ≤ (2 * d)⁻¹ * (C_out * (2 * d)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = C_out := by field_simp [hd.ne']

private lemma lip_line_sq_bound {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    {Bμ BK BΨ M L₂ R h : ℝ} (hBμ_nn : 0 ≤ Bμ) (hBK_nn : 0 ≤ BK) (hBΨ_nn : 0 ≤ BΨ)
    (hBμ : ∀ x ∈ rteClosedPrism n A a b, |μs x| ≤ Bμ)
    (hBK : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Icc (-d) d, ∀ β ∈ Icc (-d) d, |K x α β| ≤ BK)
    (hBΨ : ∀ s : Fin N, ∀ α ∈ Icc (-d) d, |klibanovBasis d s α| ≤ BΨ)
    (hM_def : M = Real.sqrt N * TauCeti.sobolevIntervalConst (b - a) * R)
    (hL₂_def : L₂ = 2 * Bμ * BK * Real.exp ((N : ℝ) * BΨ * M) ^ 2 * ((N : ℝ) * BΨ) * (2 * d))
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hW₁ : semiDiscreteH1Norm hm h W₁ ≤ R) (hW₂ : semiDiscreteH1Norm hm h W₂ ≤ R)
    (j : InteriorGridIndex n m) (s : Fin 1) :
    ∫ y in Ioo a b, ((rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ -
        rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂) j s y) ^ 2 ≤
      2 * (2 * d)⁻¹ * ((∑ r : Fin N,
          ∫ y in Ioo a b, (semiDiscreteDerivY hm (W₁ - W₂) j r y) ^ 2) +
        ∑ i : Fin n, ∑ r : Fin N,
          ∫ y in Ioo a b, (semiDiscreteDiffX hm h i (W₁ - W₂) j r y) ^ 2) +
      2 * L₂ ^ 2 * ∑ r : Fin N, ∫ y in Ioo a b, (semiDiscreteValue hm (W₁ - W₂) j r y) ^ 2 := by
  have hLpSq : ∀ f : Lp ℝ 2 (volume.restrict (Ioo a b)),
      Integrable (fun y ↦ (f y) ^ 2) (volume.restrict (Ioo a b)) := fun f ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_sq
  have hV := fun r ↦ hLpSq (semiDiscreteValue hm (W₁ - W₂) j r)
  have hY := fun r ↦ hLpSq (semiDiscreteDerivY hm (W₁ - W₂) j r)
  have hX := fun i r ↦ hLpSq (semiDiscreteDiffX hm h i (W₁ - W₂) j r)
  have hV_sum := integrable_finsetSum univ fun r _ ↦ hV r
  have hY_sum := integrable_finsetSum univ fun r _ ↦ hY r
  have hX_sum := integrable_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun r _ ↦ hX i r
  have hYX_sum : Integrable (fun y ↦ 2 * (2 * d)⁻¹ *
      ((∑ r : Fin N, (semiDiscreteDerivY hm (W₁ - W₂) j r y) ^ 2) +
        ∑ i : Fin n, ∑ r : Fin N, (semiDiscreteDiffX hm h i (W₁ - W₂) j r y) ^ 2))
      (volume.restrict (Ioo a b)) := (hY_sum.add hX_sum).const_mul _
  have hV_mul : Integrable (fun y ↦ 2 * L₂ ^ 2 *
      ∑ r : Fin N, (semiDiscreteValue hm (W₁ - W₂) j r y) ^ 2)
      (volume.restrict (Ioo a b)) := hV_sum.const_mul _
  simp_rw [← integral_finsetSum univ fun r _ ↦ hX _ r]
  rw [← integral_finsetSum univ fun r _ ↦ hV r, ← integral_finsetSum univ fun r _ ↦ hY r,
    ← integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun r _ ↦ hX i r,
    ← integral_add hY_sum hX_sum, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hYX_sum hV_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hYX_sum.add hV_mul) ?_
  have hdy_ae : ∀ r : Fin N, ∀ᵐ y ∂volume.restrict (Ioo a b),
      (semiDiscreteDerivY hm W₁ j r : ℝ → ℝ) y - (semiDiscreteDerivY hm W₂ j r : ℝ → ℝ) y =
        (semiDiscreteDerivY hm (W₁ - W₂) j r : ℝ → ℝ) y := fun r ↦ by
    rw [map_sub]; filter_upwards [Lp.coeFn_sub (semiDiscreteDerivY hm W₁ j r)
      (semiDiscreteDerivY hm W₂ j r)] with _ hy; exact hy.symm
  have hdx_ae : ∀ i : Fin n, ∀ r : Fin N, ∀ᵐ y ∂volume.restrict (Ioo a b),
      (semiDiscreteDiffX hm h i W₁ j r : ℝ → ℝ) y -
        (semiDiscreteDiffX hm h i W₂ j r : ℝ → ℝ) y =
        (semiDiscreteDiffX hm h i (W₁ - W₂) j r : ℝ → ℝ) y := fun i r ↦ by
    rw [map_sub]; filter_upwards [Lp.coeFn_sub (semiDiscreteDiffX hm h i W₁ j r)
      (semiDiscreteDiffX hm h i W₂ j r)] with _ hy; exact hy.symm
  have hrep_diff : ∀ r : Fin N, ∀ᵐ y ∂volume.restrict (Ioo a b),
      semiDiscreteRepVec hm hab W₁ j y r - semiDiscreteRepVec hm hab W₂ j y r =
        (semiDiscreteValue hm (W₁ - W₂) j r : ℝ → ℝ) y := fun r ↦ by
    filter_upwards [value_ae_eq_semiDiscreteRep hab (W₁ - W₂) (interiorToFullGrid hm j) r]
      with y hy
    rw [semiDiscreteRepVec_apply, semiDiscreteRepVec_apply, semiDiscreteRep_def,
      semiDiscreteRep_def, ← ContinuousMap.sub_apply, ← map_sub]
    exact hy.symm
  filter_upwards [Lp.coeFn_sub
      (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ j s)
      (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂ j s),
    rteReconstructCoeff_apply_ae hm hn hA ha hab hd μs hμ K hK h W₁ j s,
    rteReconstructCoeff_apply_ae hm hn hA ha hab hd μs hμ K hK h W₂ j s,
    eventually_all.mpr hdy_ae, eventually_all.mpr fun i ↦ eventually_all.mpr (hdx_ae i),
    eventually_all.mpr hrep_diff, ae_restrict_mem measurableSet_Ioo]
    with y hsub h1 h2 hdy_y hdx_y hrep_y hyI
  let x := rteGridPoint A (interiorToFullGrid hm j) y
  have hx_prism : x ∈ rteClosedPrism n A a b :=
    rteGridPoint_mem_rteClosedPrism hA (interiorToFullGrid hm j) (Set.Ioo_subset_Icc_self hyI)
  have hx_pos : 0 < x (Fin.last n) := by simpa [x, rteGridPoint_last] using ha.trans hyI.1
  have hpi : ((rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ -
        rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂) j s : ℝ → ℝ) y =
      (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ j s : ℝ → ℝ) y -
        (rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂ j s : ℝ → ℝ) y := by
    rw [PiLp.sub_apply, PiLp.sub_apply, hsub, Pi.sub_apply]
  have hint : ∀ U : SemiDiscreteH1 N n m a b, IntervalIntegrable (fun α ↦
      rteRayDir n x α (Fin.last n) *
          rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm U j r : ℝ → ℝ) y) α +
        ∑ i : Fin n, rteRayDir n x α i.castSucc *
          rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i U j r : ℝ → ℝ) y) α)
      volume (-d) d := fun U ↦
    (((continuous_rteRayDir_coord_at_pos_y hn hx_pos (Fin.last n)).mul
      (continuous_rteModalExpansion d _)).add (continuous_finsetSum univ fun i _ ↦
        (continuous_rteRayDir_coord_at_pos_y hn hx_pos i.castSucc).mul
          (continuous_rteModalExpansion d _))).intervalIntegrable (-d) d
  let T : SemiDiscreteH1 N n m a b → ℝ := fun U ↦ -(2 * d)⁻¹ * ∫ α in (-d)..d,
    (rteRayDir n x α (Fin.last n) *
        rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm U j r : ℝ → ℝ) y) α +
      ∑ i : Fin n, rteRayDir n x α i.castSucc *
        rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i U j r : ℝ → ℝ) y) α)
  let S : SemiDiscreteH1 N n m a b → ℝ := fun U ↦ (2 * d)⁻¹ * ∫ α in (-d)..d,
    Real.exp (-rteModalExpansion d (semiDiscreteRepVec hm hab U j y) α) * μs x *
      ∫ β in (-d)..d,
        K x α β * Real.exp (rteModalExpansion d (semiDiscreteRepVec hm hab U j y) β)
  have hdiff_split : ((rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ -
      rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂) j s : ℝ → ℝ) y =
      (T W₁ - T W₂) + (S W₁ - S W₂) := by rw [hpi, h1, h2]; dsimp [T, S, x]; ring
  have hT_eq : T W₁ - T W₂ = -(2 * d)⁻¹ * ∫ α in (-d)..d, (rteRayDir n x α (Fin.last n) *
      rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm (W₁ - W₂) j r : ℝ → ℝ) y) α +
    ∑ i : Fin n, rteRayDir n x α i.castSucc *
      rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i (W₁ - W₂) j r : ℝ → ℝ) y) α) := by
    dsimp only [T]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hint W₁) (hint W₂)]
    congr 1; refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [add_sub_add_comm, ← mul_sub, ← rteModalExpansion_sub, ← Finset.sum_sub_distrib,
      show (fun r ↦ (semiDiscreteDerivY hm W₁ j r : ℝ → ℝ) y) -
        (fun r ↦ (semiDiscreteDerivY hm W₂ j r : ℝ → ℝ) y) =
        fun r ↦ (semiDiscreteDerivY hm (W₁ - W₂) j r : ℝ → ℝ) y from funext hdy_y]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← rteModalExpansion_sub,
      show (fun r ↦ (semiDiscreteDiffX hm h i W₁ j r : ℝ → ℝ) y) -
        (fun r ↦ (semiDiscreteDiffX hm h i W₂ j r : ℝ → ℝ) y) =
        fun r ↦ (semiDiscreteDiffX hm h i (W₁ - W₂) j r : ℝ → ℝ) y from funext (hdx_y i)]
  have hT_sq : (T W₁ - T W₂) ^ 2 ≤ (2 * d)⁻¹ *
      ((∑ r : Fin N, (semiDiscreteDerivY hm (W₁ - W₂) j r : ℝ → ℝ) y ^ 2) +
        ∑ i : Fin n, ∑ r : Fin N, (semiDiscreteDiffX hm h i (W₁ - W₂) j r : ℝ → ℝ) y ^ 2) := by
    rw [hT_eq]; exact transport_pt_sq_le hn hd hx_pos _ _
  have hM_nn := mul_nonneg (Real.sqrt_nonneg N) (TauCeti.sobolevIntervalConst_nonneg (b - a))
  have hS_lip := scattering_pointwise_lip hd hBμ_nn hBK_nn hBΨ_nn hBμ hBK hBΨ hx_prism
    (hK.comp (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hx_prism, hq⟩)
    ((norm_semiDiscreteRepVec_le hm hab h W₁ j y).trans
      ((mul_le_mul_of_nonneg_left hW₁ hM_nn).trans_eq hM_def.symm))
    ((norm_semiDiscreteRepVec_le hm hab h W₂ j y).trans
      ((mul_le_mul_of_nonneg_left hW₂ hM_nn).trans_eq hM_def.symm))
  have hnorm_sq : ‖semiDiscreteRepVec hm hab W₁ j y - semiDiscreteRepVec hm hab W₂ j y‖ ^ 2 =
      ∑ r : Fin N, (semiDiscreteValue hm (W₁ - W₂) j r y) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [PiLp.sub_apply, hrep_y r, Real.norm_eq_abs, sq_abs]
  have hS_sq : (S W₁ - S W₂) ^ 2 ≤
      L₂ ^ 2 * ∑ r : Fin N, (semiDiscreteValue hm (W₁ - W₂) j r y) ^ 2 := by
    rw [← sq_abs, ← hnorm_sq, hL₂_def, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hS_lip 2
  rw [hdiff_split]
  calc ((T W₁ - T W₂) + (S W₁ - S W₂)) ^ 2 ≤ 2 * (T W₁ - T W₂) ^ 2 + 2 * (S W₁ - S W₂) ^ 2 := by
        nlinarith [sq_nonneg ((T W₁ - T W₂) - (S W₁ - S W₂))]
    _ ≤ 2 * ((2 * d)⁻¹ * ((∑ r : Fin N, (semiDiscreteDerivY hm (W₁ - W₂) j r : ℝ → ℝ) y ^ 2) +
          ∑ i : Fin n, ∑ r : Fin N, (semiDiscreteDiffX hm h i (W₁ - W₂) j r : ℝ → ℝ) y ^ 2)) +
        2 * (L₂ ^ 2 * ∑ r : Fin N, (semiDiscreteValue hm (W₁ - W₂) j r y) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hT_sq (by norm_num))
          (mul_le_mul_of_nonneg_left hS_sq (by norm_num))
    _ = _ := by ring

/-- Uniform bounded-ball Lipschitz continuity of `rteReconstructCoeff`: for every `R : ℝ`, there
exists `C_a > 0` depending only on `R, A, d, N, n, a, b, μs, K` (independent of `W₁, W₂, λ, m, h`)
such that on `{W | semiDiscreteH1Norm hm h W ≤ R}`,
`‖rteReconstructCoeff ... W₁ - rteReconstructCoeff ... W₂‖ ≤ C_a * ‖W₁ - W₂‖`. -/
theorem exists_lip_rteReconstructCoeff {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (R : ℝ) :
    ∃ Ca > 0, ∀ (m : ℕ) (hm : 2 ≤ m) (h : ℝ) (W₁ W₂ : SemiDiscreteH1 N n m a b),
      semiDiscreteH1Norm hm h W₁ ≤ R → semiDiscreteH1Norm hm h W₂ ≤ R →
      ‖rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ -
          rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂‖ ≤
        Ca * semiDiscreteH1Norm hm h (W₁ - W₂) := by
  obtain ⟨Bμ₀, hBμ₀⟩ := (isCompact_rteClosedPrism n A a b).exists_bound_of_continuousOn hμ
  let Bμ : ℝ := max 0 Bμ₀
  have hBμ : ∀ x ∈ rteClosedPrism n A a b, |μs x| ≤ Bμ := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hBμ₀ x hx).trans (le_max_right 0 Bμ₀)
  obtain ⟨BK₀, hBK₀⟩ := ((isCompact_rteClosedPrism n A a b).prod ((isCompact_Icc (a := -d)
    (b := d)).prod (isCompact_Icc (a := -d) (b := d)))).exists_bound_of_continuousOn hK
  let BK : ℝ := max 0 BK₀
  have hBK : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Icc (-d) d, ∀ β ∈ Icc (-d) d, |K x α β| ≤ BK :=
    fun x hx α hα β hβ ↦
      (Real.norm_eq_abs _ ▸ hBK₀ (x, (α, β)) ⟨hx, hα, hβ⟩).trans (le_max_right 0 BK₀)
  obtain ⟨BΨ, hBΨ_nn, hBΨ⟩ := exists_bound_klibanovBasis d N
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = Real.sqrt N * TauCeti.sobolevIntervalConst (b - a) * R :=
    ⟨_, rfl⟩
  obtain ⟨L₂, hL₂_def⟩ : ∃ L₂ : ℝ,
      L₂ = 2 * Bμ * BK * Real.exp ((N : ℝ) * BΨ * M) ^ 2 * ((N : ℝ) * BΨ) * (2 * d) := ⟨_, rfl⟩
  let Ca : ℝ := Real.sqrt (2 * ((2 * d)⁻¹ + L₂ ^ 2))
  have hCa_pos : 0 < Ca := Real.sqrt_pos.mpr (by positivity)
  refine ⟨Ca, hCa_pos, fun m hm h W₁ W₂ hW₁ hW₂ ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hCa_pos.le (semiDiscreteH1Norm_nonneg hm h _))
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_eq_sum_integral]
  calc ∑ j : InteriorGridIndex n m, ∑ s : Fin 1,
          ∫ y in Ioo a b, ((rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ -
              rteReconstructCoeff n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂) j s y) ^ 2
      ≤ ∑ j : InteriorGridIndex n m, ∑ _s : Fin 1, (2 * (2 * d)⁻¹ *
          ((∑ r : Fin N, ∫ y in Ioo a b, (semiDiscreteDerivY hm (W₁ - W₂) j r y) ^ 2) +
            ∑ i : Fin n, ∑ r : Fin N,
              ∫ y in Ioo a b, (semiDiscreteDiffX hm h i (W₁ - W₂) j r y) ^ 2) +
          2 * L₂ ^ 2 * ∑ r : Fin N, ∫ y in Ioo a b, (semiDiscreteValue hm (W₁ - W₂) j r y) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦
          lip_line_sq_bound hm hn hA ha hab hd hμ hK (le_max_left 0 Bμ₀) (le_max_left 0 BK₀)
            hBΨ_nn hBμ hBK hBΨ hM_def hL₂_def hW₁ hW₂ j s
    _ = 2 * (2 * d)⁻¹ * (‖semiDiscreteDerivY hm (W₁ - W₂)‖ ^ 2 +
            ∑ i : Fin n, ‖semiDiscreteDiffX hm h i (W₁ - W₂)‖ ^ 2) +
          2 * L₂ ^ 2 * ‖semiDiscreteValue hm (W₁ - W₂)‖ ^ 2 := by
        simp only [Fin.sum_univ_one, Finset.sum_add_distrib, ← Finset.mul_sum,
          norm_sq_eq_sum_integral]
        congr 2; congr 1; exact Finset.sum_comm
    _ ≤ 2 * ((2 * d)⁻¹ + L₂ ^ 2) * semiDiscreteH1Norm hm h (W₁ - W₂) ^ 2 := by
        rw [semiDiscreteH1Norm_sq, semiDiscreteH1NormSq_def]
        have h1 : 0 ≤ ‖semiDiscreteDerivY hm (W₁ - W₂)‖ ^ 2 +
            ∑ i : Fin n, ‖semiDiscreteDiffX hm h i (W₁ - W₂)‖ ^ 2 :=
          add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith [inv_pos.mpr (by positivity : 0 < 2 * d), sq_nonneg L₂,
          sq_nonneg ‖semiDiscreteValue hm (W₁ - W₂)‖]

/-! ### Section 4: Zero-Scattering Single-Mode Explicit Formula and `d → 0⁺` Lower Bound -/

/-- Explicit lower-bound factor for `‖rteReconstructCoeff‖ / ‖semiDiscreteDerivY‖` when `μs = 0`,
`N = 1`, and centered horizontal differences vanish (`m = 2` on `SemiDiscreteH10`). -/
def rteZeroMuLowerConst (n : ℕ) (A d a b : ℝ) : ℝ :=
  (a / Real.sqrt (n * (A + d) ^ 2 + b ^ 2)) * (Real.exp (-2 * d) / Real.sqrt (2 * d))

/-- Definitional formula for `rteZeroMuLowerConst`. -/
theorem rteZeroMuLowerConst_def (n : ℕ) (A d a b : ℝ) :
    rteZeroMuLowerConst n A d a b =
      (a / Real.sqrt (n * (A + d) ^ 2 + b ^ 2)) * (Real.exp (-2 * d) / Real.sqrt (2 * d)) := by rfl

/-- Strict positivity of `rteZeroMuLowerConst n A d a b` for `0 < a < b` and `0 < d`. -/
theorem rteZeroMuLowerConst_pos (n : ℕ) {A d a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) : 0 < rteZeroMuLowerConst n A d a b := by
  have hb_pos : 0 < b := ha.trans hab
  have hden_pos : 0 < (n : ℝ) * (A + d) ^ 2 + b ^ 2 := by positivity
  rw [rteZeroMuLowerConst_def]
  exact mul_pos (div_pos ha (Real.sqrt_pos.mpr hden_pos))
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))

/-- Uniform lower bound on `rteZeroMuLowerConst` independent of `a` whenever `0 < d ≤ 1`,
`A + 1 ≤ a`, and `b = a + 1`. -/
theorem rteZeroMuLowerConst_ge_of_le_one (n : ℕ) {A d a : ℝ} (hA : 0 ≤ A) (hd0 : 0 < d)
    (hd1 : d ≤ 1) (ha : A + 1 ≤ a) :
    (Real.sqrt ((n : ℝ) + 4))⁻¹ * (Real.exp (-2 * d) / Real.sqrt (2 * d)) ≤
      rteZeroMuLowerConst n A d a (a + 1) := by
  have ha_pos : 0 < a := by linarith
  have hsq : (n : ℝ) * (A + d) ^ 2 + (a + 1) ^ 2 ≤ ((n : ℝ) + 4) * a ^ 2 := by
    have h1 : (A + d) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (a + 1) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hden_pos : 0 < (n : ℝ) * (A + d) ^ 2 + (a + 1) ^ 2 := by positivity
  have hsqrt_le : Real.sqrt ((n : ℝ) * (A + d) ^ 2 + (a + 1) ^ 2) ≤
      Real.sqrt ((n : ℝ) + 4) * a := by
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha_pos.le]
  have hratio : (Real.sqrt ((n : ℝ) + 4))⁻¹ ≤
      a / Real.sqrt ((n : ℝ) * (A + d) ^ 2 + (a + 1) ^ 2) := by
    calc (Real.sqrt ((n : ℝ) + 4))⁻¹
        = a / (Real.sqrt ((n : ℝ) + 4) * a) := by
          field_simp [ha_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ) + 4)).ne']
      _ ≤ a / Real.sqrt ((n : ℝ) * (A + d) ^ 2 + (a + 1) ^ 2) :=
          div_le_div_of_nonneg_left ha_pos.le (Real.sqrt_pos.mpr hden_pos) hsqrt_le
  rw [rteZeroMuLowerConst_def]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

private lemma tendsto_inv_sqrt_two_mul_atTop :
    Tendsto (fun d : ℝ ↦ (Real.sqrt (2 * d))⁻¹) (𝓝[>] 0) atTop := by
  refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_,
    eventually_of_mem self_mem_nhdsWithin fun d hd ↦
      Real.sqrt_pos.mpr (by positivity [mem_Ioi.mp hd])⟩)
  simpa using ((by fun_prop : Continuous (fun d : ℝ ↦ Real.sqrt (2 * d))).continuousAt
    (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- Divergence `rteZeroMuLowerConst n A d a b → +∞` as `d → 0⁺` for fixed `A ≥ 0` and
`0 < a < b`. -/
theorem tendsto_rteZeroMuLowerConst_atTop (n : ℕ) {A a b : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hab : a < b) :
    Tendsto (fun d ↦ rteZeroMuLowerConst n A d a b) (𝓝[>] 0) atTop := by
  have hb_pos : 0 < b := ha.trans hab
  let c₀ : ℝ := a / Real.sqrt ((n : ℝ) * (A + 1) ^ 2 + b ^ 2) * Real.exp (-2)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (tendsto_inv_sqrt_two_mul_atTop.const_mul_atTop (by positivity : 0 < c₀))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with d hd
  have h1 : Real.exp (-2) ≤ Real.exp (-2 * d) := Real.exp_le_exp.mpr (by linarith [hd.2])
  have h2 : (n : ℝ) * (A + d) ^ 2 + b ^ 2 ≤ (n : ℝ) * (A + 1) ^ 2 + b ^ 2 := by
    have hsq : (A + d) ^ 2 ≤ (A + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hA, hd.1]) (by linarith [hd.2]) 2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : a / Real.sqrt ((n : ℝ) * (A + 1) ^ 2 + b ^ 2) ≤
      a / Real.sqrt ((n : ℝ) * (A + d) ^ 2 + b ^ 2) := div_le_div_of_nonneg_left ha.le
    (Real.sqrt_pos.mpr (by positivity [hd.1])) (Real.sqrt_le_sqrt h2)
  rw [rteZeroMuLowerConst_def]
  calc c₀ * (Real.sqrt (2 * d))⁻¹
      = (a / Real.sqrt ((n : ℝ) * (A + 1) ^ 2 + b ^ 2)) * (Real.exp (-2) / Real.sqrt (2 * d)) := by
        dsimp [c₀]; ring
    _ ≤ (a / Real.sqrt ((n : ℝ) * (A + d) ^ 2 + b ^ 2)) *
          (Real.exp (-2 * d) / Real.sqrt (2 * d)) := by gcongr

/-- Divergence of the uniform `a`-independent factor as `d → 0⁺`. -/
theorem tendsto_rteZeroMuLowerConst_unif_atTop (n : ℕ) :
    Tendsto (fun d : ℝ ↦ (Real.sqrt ((n : ℝ) + 4))⁻¹ * (Real.exp (-2 * d) / Real.sqrt (2 * d)))
      (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_inv_sqrt_two_mul_atTop.const_mul_atTop
    (by positivity : 0 < (Real.sqrt ((n : ℝ) + 4))⁻¹ * Real.exp (-2)))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with d hd
  have h1 : Real.exp (-2) ≤ Real.exp (-2 * d) := Real.exp_le_exp.mpr (by linarith [hd.2])
  rw [mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _))
    (by positivity)

private lemma klibanovBasis_zero_eq_const_exp {d : ℝ} (hd : 0 < d) (α : ℝ) :
    klibanovBasis d 0 α = (klibanovPoly d 0).leadingCoeff * Real.exp α := by
  have hdeg : (klibanovPoly d 0).natDegree = 0 := natDegree_klibanovPoly hd 0
  rw [klibanovBasis_apply, Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C,
    Polynomial.leadingCoeff_C]

private lemma intervalIntegral_abs_klibanovBasis_zero_ge {d : ℝ} (hd : 0 < d) :
    Real.exp (-2 * d) / Real.sqrt (2 * d) ≤
      (2 * d)⁻¹ * ∫ α in (-d)..d, |klibanovBasis d 0 α| := by
  let c₀ : ℝ := (klibanovPoly d 0).leadingCoeff
  have hc₀_pos : 0 < |c₀| := abs_pos.mpr (leadingCoeff_klibanovPoly_ne_zero hd 0)
  have hle : -d ≤ d := by linarith
  have hnorm : 1 = ∫ α in (-d)..d, klibanovBasis d 0 α * klibanovBasis d 0 α :=
    (intervalIntegral_klibanovBasis_mul hd 0 0).symm.trans (by simp)
  have hup : ∫ α in (-d)..d, klibanovBasis d 0 α * klibanovBasis d 0 α ≤
      c₀ ^ 2 * Real.exp (2 * d) * (2 * d) := by
    have hi := intervalIntegral.integral_mono_on hle
      (((continuous_klibanovBasis d 0).mul (continuous_klibanovBasis d 0)).intervalIntegrable
        (-d) d)
      (intervalIntegrable_const (c := c₀ ^ 2 * Real.exp (2 * d)) (μ := volume)) fun α hα ↦ by
        dsimp only [Pi.mul_apply]
        rw [klibanovBasis_zero_eq_const_exp hd α,
          show (c₀ * Real.exp α) * (c₀ * Real.exp α) = c₀ ^ 2 * Real.exp (2 * α) by
            rw [two_mul, Real.exp_add]; ring]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hα.2])) (sq_nonneg c₀)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    exact hi.trans_eq (by ring)
  have hone_le : 1 ≤ c₀ ^ 2 * Real.exp (2 * d) * (2 * d) := hnorm ▸ hup
  have hlow : |c₀| * Real.exp (-d) ≤ (2 * d)⁻¹ * ∫ α in (-d)..d, |klibanovBasis d 0 α| := by
    have hi := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
      ((continuous_klibanovBasis d 0).abs.intervalIntegrable (-d) d) fun α hα ↦ by
        rw [klibanovBasis_zero_eq_const_exp hd α, abs_mul, abs_of_pos (Real.exp_pos α)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hα.1) hc₀_pos.le
    rw [intervalIntegral.integral_const, smul_eq_mul, show d - -d = 2 * d by ring] at hi
    have hmul := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2 * d)⁻¹)
    rwa [← mul_assoc, mul_comm (2 * d)⁻¹ (2 * d), mul_inv_cancel₀ (by positivity), one_mul] at hmul
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hle fun α _ ↦ abs_nonneg _))
  have hsq : (Real.exp (-2 * d) / Real.sqrt (2 * d)) ^ 2 ≤ (|c₀| * Real.exp (-d)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, sq_abs, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    push_cast
    rw [show Real.exp (2 * (-2 * d)) / (2 * d) =
        (Real.exp (2 * d) * (2 * d))⁻¹ * Real.exp (2 * -d) by
      rw [div_eq_mul_inv, mul_inv,
        show Real.exp (2 * (-2 * d)) = (Real.exp (2 * d))⁻¹ * Real.exp (2 * -d) by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]; ring]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)) (Real.exp_pos _).le
  exact hsq.trans (pow_le_pow_left₀ (by positivity) hlow 2)

private lemma rayDir_last_ge_of_mem_closedPrism {n : ℕ} {A a b d : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) {α : ℝ} (hα : α ∈ Icc (-d) d) :
    a / Real.sqrt (n * (A + d) ^ 2 + b ^ 2) ≤ rteRayDir n x α (Fin.last n) := by
  have hx' := mem_rteClosedPrism.mp hx
  have hy_pos : 0 < x (Fin.last n) := ha.trans_le hx'.2.1
  have hnorm_pos : 0 < ‖x - rteSourcePoint n α‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (rteSourcePoint_ne_of_last_pos hn hy_pos))
  have hnorm_sq : ‖x - rteSourcePoint n α‖ ^ 2 ≤ (n : ℝ) * (A + d) ^ 2 + b ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    have hd_nn : 0 ≤ d := by linarith [hα.1, hα.2]
    have hlast : ‖(x - rteSourcePoint n α) (Fin.last n)‖ ^ 2 ≤ b ^ 2 := by
      rw [PiLp.sub_apply, rteSourcePoint_last_eq_zero hn α, sub_zero, Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ hy_pos.le hx'.2.2 2
    have hpt : ∀ i : Fin n, ‖(x - rteSourcePoint n α) i.castSucc‖ ^ 2 ≤ (A + d) ^ 2 := fun i ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← sq_abs (x i.castSucc - _)]
      have hsrc : |rteSourcePoint n α i.castSucc| ≤ d := by
        rw [rteSourcePoint_apply]; split_ifs
        · exact abs_le.mpr hα
        · simpa using hd_nn
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (abs_le.mpr (hx'.1 i)) hsrc)) 2
    have hcast : ∑ i : Fin n, ‖(x - rteSourcePoint n α) i.castSucc‖ ^ 2 ≤ (n : ℝ) * (A + d) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp)
    linarith
  have hnorm_le : ‖x - rteSourcePoint n α‖ ≤ Real.sqrt (n * (A + d) ^ 2 + b ^ 2) :=
    (Real.sqrt_sq (norm_nonneg (x - rteSourcePoint n α))).symm ▸ Real.sqrt_le_sqrt hnorm_sq
  rw [rteRayDir_last_eq hn x α]
  exact (div_le_div_of_nonneg_left ha.le hnorm_pos hnorm_le).trans
    (div_le_div_of_nonneg_right hx'.2.1 hnorm_pos.le)

/-- Explicit `a.e.` evaluation of `rteReconstructCoeff` when `μs = 0`, `N = 1`, and all centered
horizontal differences vanish (`∀ i, semiDiscreteDiffX hm h i W = 0`). -/
theorem rteReconstructCoeff_apply_ae_of_zero_mu_one_mode {n m : ℕ} {A a b d : ℝ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 1 n m a b) (hdx : ∀ i : Fin n, semiDiscreteDiffX hm h i W = 0)
    (j : InteriorGridIndex n m) (s : Fin 1) :
    (rteReconstructCoeff n m A a b d 1 hm hn hA ha hab hd 0 hμ K hK h W j s : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] fun y ↦
        -((2 * d)⁻¹ * ∫ α in (-d)..d,
            rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
              klibanovBasis d 0 α) *
          (semiDiscreteDerivY hm W j 0 : ℝ → ℝ) y := by
  have hdx_ae : ∀ i : Fin n,
      (semiDiscreteDiffX hm h i W j 0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] 0 := fun i ↦ by
    rw [show semiDiscreteDiffX hm h i W j 0 = 0 by rw [hdx i]; rfl]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))
  filter_upwards [rteReconstructCoeff_apply_ae_of_zero_mu hm hn hA ha hab hd hμ K hK h W j s,
    eventually_all.mpr hdx_ae] with y hy hdx_y
  rw [hy]
  have hcongr : EqOn (fun α ↦ rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α
          (Fin.last n) * rteModalExpansion d (fun r : Fin 1 ↦
            (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
          ∑ i : Fin n, rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
            rteModalExpansion d (fun r : Fin 1 ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α)
      (fun α ↦ (semiDiscreteDerivY hm W j 0 : ℝ → ℝ) y *
        (rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
          klibanovBasis d 0 α)) (Set.uIcc (-d) d) := fun α _ ↦ by
    have hdx0 (i : Fin n) : rteModalExpansion d
        (fun r : Fin 1 ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α = 0 := by
      rw [rteModalExpansion_apply, Fin.sum_univ_one, hdx_y i, Pi.zero_apply, zero_mul]
    simp_rw [hdx0, mul_zero, Finset.sum_const_zero, add_zero]
    rw [rteModalExpansion_apply, Fin.sum_univ_one]; simp only [Fin.val_zero]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]; ring

/-- Sharp lower bound on `‖rteReconstructCoeff‖` when `μs = 0`, `N = 1`, and
`∀ i, semiDiscreteDiffX hm h i W = 0`. -/
theorem norm_rteReconstructCoeff_ge_of_zero_mu_one_mode {n m : ℕ} {A a b d : ℝ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 1 n m a b) (hdx : ∀ i : Fin n, semiDiscreteDiffX hm h i W = 0) :
    rteZeroMuLowerConst n A d a b * ‖semiDiscreteDerivY hm W‖ ≤
      ‖rteReconstructCoeff n m A a b d 1 hm hn hA ha hab hd 0 hμ K hK h W‖ := by
  let c : ℝ := rteZeroMuLowerConst n A d a b
  have hc_pos : 0 < c := rteZeroMuLowerConst_pos n ha hab hd
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, norm_sq_eq_sum_integral, norm_sq_eq_sum_integral, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Fin.sum_univ_one]
  have hr : Integrable (fun y ↦
      (rteReconstructCoeff n m A a b d 1 hm hn hA ha hab hd 0 hμ K hK h W j 0 y) ^ 2)
      (volume.restrict (Ioo a b)) := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp _).integrable_sq
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg c) (sq_nonneg _)) hr ?_
  filter_upwards [rteReconstructCoeff_apply_ae_of_zero_mu_one_mode hm hn hA ha hab hd hμ K hK h W
    hdx j 0, ae_restrict_mem measurableSet_Ioo] with y hy hyI
  have hy_pos : 0 < rteGridPoint A (interiorToFullGrid hm j) y (Fin.last n) := by
    simpa [rteGridPoint_last] using ha.trans hyI.1
  have hx_prism :=
    rteGridPoint_mem_rteClosedPrism hA (interiorToFullGrid hm j) (Set.Ioo_subset_Icc_self hyI)
  have hcoeff_ge : c ≤ |(2 * d)⁻¹ * ∫ α in (-d)..d,
      rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
        klibanovBasis d 0 α| := by
    let α_min : ℝ := a / Real.sqrt (n * (A + d) ^ 2 + b ^ 2)
    let c₀ : ℝ := (klibanovPoly d 0).leadingCoeff
    have habs_int : |∫ α in (-d)..d,
        rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
          klibanovBasis d 0 α| =
        ∫ α in (-d)..d,
          rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
            |klibanovBasis d 0 α| := by
      have heq1 : (fun α ↦ rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
          klibanovBasis d 0 α) = fun α ↦ c₀ * (rteRayDir n
            (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) * Real.exp α) := by
        ext α; rw [klibanovBasis_zero_eq_const_exp hd α]; ring
      have heq2 : (fun α ↦ rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
          |klibanovBasis d 0 α|) = fun α ↦ |c₀| * (rteRayDir n
            (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) * Real.exp α) := by
        ext α
        rw [klibanovBasis_zero_eq_const_exp hd α, abs_mul, abs_of_pos (Real.exp_pos α)]; ring
      rw [heq1, heq2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        abs_mul, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun α hα ↦
          mul_nonneg ((by positivity : 0 ≤ α_min).trans
            (rayDir_last_ge_of_mem_closedPrism hn ha hx_prism hα)) (Real.exp_pos α).le)]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * d)⁻¹), habs_int]
    have hi := intervalIntegral.integral_mono_on (by linarith)
      (((continuous_klibanovBasis d 0).abs.const_mul α_min).intervalIntegrable (μ := volume) (-d) d)
      (((continuous_rteRayDir_coord_at_pos_y hn hy_pos (Fin.last n)).mul
        (continuous_klibanovBasis d 0).abs).intervalIntegrable (μ := volume) (-d) d) fun α hα ↦
      mul_le_mul_of_nonneg_right (rayDir_last_ge_of_mem_closedPrism hn ha hx_prism hα)
        (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hi
    have hmul := (mul_left_comm α_min (2 * d)⁻¹ _).trans_le
      (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2 * d)⁻¹))
    exact (mul_le_mul_of_nonneg_left (intervalIntegral_abs_klibanovBasis_zero_ge hd)
      (by positivity : 0 ≤ α_min)).trans hmul
  rw [hy, mul_pow, neg_sq, ← sq_abs ((2 * d)⁻¹ * _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_pos.le hcoeff_ge 2) (sq_nonneg _)

/-- Specialization to `m = 2` and `u : SemiDiscreteH10 1 n 2 a b h`, where `u.diffX = 0`
automatically (`diffX_eq_zero_of_m_eq_two`). -/
theorem norm_rteReconstructCoeff_ge_of_zero_mu_one_mode_m_two {n : ℕ} {A a b d : ℝ}
    (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (u : SemiDiscreteH10 1 n 2 a b h) :
    rteZeroMuLowerConst n A d a b * ‖u.derivY‖ ≤
      ‖rteReconstructCoeff n 2 A a b d 1 (by norm_num) hn hA ha hab hd 0 hμ K hK h
        (u.toH1 (by norm_num))‖ := by
  rw [u.derivY_eq_semiDiscreteDerivY (by norm_num)]
  refine norm_rteReconstructCoeff_ge_of_zero_mu_one_mode (by norm_num) hn hA ha hab hd hμ K hK h
    (u.toH1 (by norm_num)) fun i ↦ ?_
  rw [← u.diffX_eq_semiDiscreteDiffX (by norm_num) i, diffX_eq_zero_of_m_eq_two u i]

/-- One-dimensional Poincaré inequality on `SemiDiscreteH10`: `‖u.value‖ ≤ (b - a) * ‖u.derivY‖`. -/
theorem norm_value_le_sub_mul_norm_derivY_of_H10 {N n m : ℕ} {a b h : ℝ}
    (hab : a < b) (u : SemiDiscreteH10 N n m a b h) :
    ‖u.value‖ ≤ (b - a) * ‖u.derivY‖ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  refine le_of_sq_le_sq ?_ (mul_nonneg hba_pos.le (norm_nonneg _))
  rw [mul_pow, norm_sq_eq_sum_integral, norm_sq_eq_sum_integral, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let q : W1p volume (rteIntervalOpen a b) 2 := u.toInterior j s
  let _ : IsFiniteMeasure (volume.restrict (rteIntervalOpen a b : Set ℝ)) := by
    rw [coe_rteIntervalOpen]; infer_instance
  have hq_a : W1p.intervalRepresentativeL hab q ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
    simpa [W1p.intervalTraceL_apply] using congrArg Prod.fst
      (W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (u.toInterior j s).2)
  have hf1_int : IntegrableOn (W1p.gradient q : ℝ → ℝ) (Ioo a b) volume := by
    simpa only [IntegrableOn, coe_rteIntervalOpen] using
      (Lp.memLp (W1p.gradient q)).integrable one_le_two
  have hf2_int : IntegrableOn (fun t ↦ (W1p.gradient q t) ^ 2) (Ioo a b) volume := by
    simpa [IntegrableOn, coe_rteIntervalOpen, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (W1p.gradient q)).integrable_sq
  have hq_pt : ∀ (y : ℝ) (hy : y ∈ Ioo a b),
      (W1p.intervalRepresentativeL hab q ⟨y, Set.Ioo_subset_Icc_self hy⟩) ^ 2 ≤
        (b - a) * ∫ t in Ioo a b, (W1p.gradient q t) ^ 2 := fun y hy ↦ by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab q
      ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨y, Set.Ioo_subset_Icc_self hy⟩
    rw [hq_a, sub_zero] at hftc
    have hsub : Ioc a y ⊆ Ioo a b := Set.Ioc_subset_Ioo_right hy.2
    have hcs := intervalCauchySchwarz_sq_of_le hy.1.le
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).2 (hf1_int.mono_set hsub))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).2 (hf2_int.mono_set hsub))
    have hint_le :
        ∫ t in a..y, (W1p.gradient q t) ^ 2 ≤ ∫ t in Ioo a b, (W1p.gradient q t) ^ 2 := by
      rw [intervalIntegral.integral_of_le hy.1.le]
      exact setIntegral_mono_set hf2_int (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    rw [← hftc]
    exact hcs.trans (mul_le_mul (by linarith [hy.2]) hint_le
      (intervalIntegral.integral_nonneg hy.1.le fun _ _ ↦ sq_nonneg _) hba_pos.le)
  have hval_le : ∫ y in Ioo a b, (u.value j s y) ^ 2 ≤
      ∫ _y in Ioo a b, (b - a) * ∫ t in Ioo a b, (W1p.gradient q t) ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _) ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab q,
      ae_restrict_mem measurableSet_Ioo] with y hy hyI
    change (W1p.value q y) ^ 2 ≤ _
    rw [hy, projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hyI)]; exact hq_pt y hyI
  refine hval_le.trans_eq ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal hba_pos.le, smul_eq_mul]
  have hder : ∀ t, (u.derivY j s : ℝ → ℝ) t = W1p.gradient q t := fun _ ↦ rfl
  simp_rw [hder]; ring

/-- Full `SemiDiscreteH10` lower bound at `m = 2`, `N = 1`, `μs = 0`:
`(rteZeroMuLowerConst n A d a b / √((b - a)² + 1)) * ‖u‖ ≤ ‖rteReconstructCoeff ... (u.toH1 _)‖`. -/
theorem norm_rteReconstructCoeff_ge_H10_m_two {n : ℕ} {A a b d : ℝ}
    (hn : 1 ≤ n) (hA : 0 ≤ A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (u : SemiDiscreteH10 1 n 2 a b h) :
    (rteZeroMuLowerConst n A d a b / Real.sqrt ((b - a) ^ 2 + 1)) * ‖u‖ ≤
      ‖rteReconstructCoeff n 2 A a b d 1 (by norm_num) hn hA ha hab hd 0 hμ K hK h
        (u.toH1 (by norm_num))‖ := by
  have hden_pos : 0 < Real.sqrt ((b - a) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hu_le : ‖u‖ ≤ Real.sqrt ((b - a) ^ 2 + 1) * ‖u.derivY‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hden_pos.le (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), u.norm_sq_eq]
    have hdx0 : ∑ k : Fin n, ‖u.diffX k‖ ^ 2 = 0 := by simp [diffX_eq_zero_of_m_eq_two u]
    have hv := pow_le_pow_left₀ (norm_nonneg _) (norm_value_le_sub_mul_norm_derivY_of_H10 hab u) 2
    rw [mul_pow] at hv; linarith
  have h1 : (rteZeroMuLowerConst n A d a b / Real.sqrt ((b - a) ^ 2 + 1)) * ‖u‖ ≤
      rteZeroMuLowerConst n A d a b * ‖u.derivY‖ := by
    refine (mul_le_mul_of_nonneg_left hu_le (div_nonneg
      (rteZeroMuLowerConst_pos n ha hab hd).le hden_pos.le)).trans_eq ?_
    field_simp [hden_pos.ne']
  exact h1.trans (norm_rteReconstructCoeff_ge_of_zero_mu_one_mode_m_two hn hA ha hab hd hμ K hK h u)

end Papers.arxiv_2206_11675
end
