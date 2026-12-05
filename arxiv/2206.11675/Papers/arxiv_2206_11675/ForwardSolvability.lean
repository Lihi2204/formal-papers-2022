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

public import Papers.arxiv_2206_11675.ForwardProblem
public import Papers.arxiv_2206_11675.ForwardRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence, Uniqueness, Regularity, and Sharp Positivity of the Forward RTE Solution

This module proves Theorem 2.1 (`existsUnique_forwardRTESolution`) for the stationary radiative
transport equation `(2.7)` and `(2.14)` on $\overline{D^{n+1}} \times [-d, d]$, using a weighted
Bielecki contraction on $C([a, b] \times [-X, X]^n \times [-d, d], \mathbb{R})$ together with
regularity and positivity propagation across $y \in [0, b]$.

## Main declarations

* `existsUnique_forwardRTESolution`: Theorem 2.1 — global existence and uniqueness of a solution
  $u$ to `IsForwardRTESolution n b d ε μa μs K u`, continuity on
  $\overline{D^{n+1}} \times [-d, d]$, joint $C^1$ regularity on
  $(\overline{D^{n+1}} \times [-d, d]) \setminus \{\mathbf{x} = \mathbf{x}_\alpha\}$,
  ballistic radiance formula on $y \in [0, a]$, the sharp attenuated positivity bound
  $u(\mathbf{x}, \alpha) \ge \exp(-p(\mathbf{x}, \alpha)) m_0 > 0$ on
  $\overline{\Omega} \times [-d, d]$, and far-field value $u(\mathbf{x}, \alpha) = m_0$ on rays
  disjoint from $\Omega$.

## Source correspondence

* `arXiv:2206.11675v1`, Section 2, `(2.16)`--`(2.33)`: `existsUnique_forwardRTESolution`.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open Filter MeasureTheory Metric Set intervalIntegral
open scoped Topology Interval RealInnerProductSpace

/-! ### Section 1: Box Geometry and Volterra Kernel Setup -/

private def rteSourcePointCLM'' (n : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := rteSourcePoint n
      map_add' := fun a b ↦ by ext k; simp [rteSourcePoint_apply]; split_ifs <;> ring
      map_smul' := fun c a ↦ by ext k; simp [rteSourcePoint_apply] }

private lemma coe_rteSourcePointCLM'' (n : ℕ) : ⇑(rteSourcePointCLM'' n) = rteSourcePoint n := rfl

private lemma cont_rteSourcePoint {n : ℕ} : Continuous (rteSourcePoint n) :=
  coe_rteSourcePointCLM'' n ▸ (rteSourcePointCLM'' n).continuous

private def rteJoin {n : ℕ} (x' : Fin n → ℝ) (y : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases y x')

@[simp] private lemma rteJoin_castSucc {n : ℕ} (x' : Fin n → ℝ) (y : ℝ) (i : Fin n) :
    rteJoin x' y i.castSucc = x' i := by simp [rteJoin]

@[simp] private lemma rteJoin_last {n : ℕ} (x' : Fin n → ℝ) (y : ℝ) :
    rteJoin x' y (Fin.last n) = y := by simp [rteJoin]

private def rteJoinCLM (n : ℕ) : (Fin n → ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ rteJoin p.1 p.2
      map_add' := fun p q ↦ by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [rteJoin]
      map_smul' := fun r p ↦ by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [rteJoin] }

private lemma coe_rteJoinCLM (n : ℕ) :
    ⇑(rteJoinCLM n) = fun p : (Fin n → ℝ) × ℝ ↦ rteJoin p.1 p.2 := rfl

private lemma cont_rteJoin (n : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ rteJoin p.1 p.2) :=
  coe_rteJoinCLM n ▸ (rteJoinCLM n).continuous

private lemma rteJoin_horiz_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteJoin (fun i : Fin n ↦ x i.castSucc) (x (Fin.last n)) = x := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [rteJoin]

private def rteClamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma continuous_rteClamp01 : Continuous rteClamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma rteClamp01_mem (t : ℝ) : rteClamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma rteClamp01_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : rteClamp01 t = t := by
  simp [rteClamp01, min_eq_right ht.2, max_eq_right ht.1]

private def rteRayZ {n : ℕ} (x' : Fin n → ℝ) (y α z : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  rteRayPoint n (rteJoin x' y) α (rteClamp01 (z / y))

private abbrev RteDom (n : ℕ) (X d : ℝ) := (Fin n → Set.Icc (-X) X) × Set.Icc (-d) d

private abbrev RteBoxDom (n : ℕ) (a b X d : ℝ) := Set.Icc a b × RteDom n X d

private def rteProjDom (n : ℕ) {X d : ℝ} (hX : 0 ≤ X) (hd : 0 ≤ d)
    (x' : Fin n → ℝ) (β : ℝ) : RteDom n X d :=
  (fun i ↦ Set.projIcc (-X) X (by linarith) (x' i), Set.projIcc (-d) d (by linarith) β)

private lemma continuous_rteProjDom (n : ℕ) {X d : ℝ} (hX : 0 ≤ X) (hd : 0 ≤ d) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ rteProjDom n hX hd p.1 p.2) :=
  Continuous.prodMk
    (continuous_pi fun i ↦
      continuous_projIcc.comp (f := fun p : (Fin n → ℝ) × ℝ ↦ p.1 i)
        ((continuous_apply i).comp continuous_fst))
    (continuous_projIcc.comp continuous_snd)

private lemma rteRayZ_mem_box {n : ℕ} {X d : ℝ} (hXd : d ≤ X)
    {x' : Fin n → ℝ} (hx' : ∀ i, x' i ∈ Set.Icc (-X) X) {α : ℝ} (hα : α ∈ Set.Icc (-d) d)
    (y z : ℝ) (i : Fin n) :
    rteRayZ x' y α z i.castSucc ∈ Set.Icc (-X) X := by
  have ht := rteClamp01_mem (z / y)
  have hsrc : rteSourcePoint n α i.castSucc ∈ Set.Icc (-X) X := by
    rw [rteSourcePoint_apply]; split_ifs
    · exact ⟨(neg_le_neg hXd).trans hα.1, hα.2.trans hXd⟩
    · exact ⟨by linarith [hXd, hα.1, hα.2], by linarith [hXd, hα.1, hα.2]⟩
  rw [rteRayZ, rteRayPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    rteJoin_castSucc]
  constructor <;> nlinarith [ht.1, ht.2, hsrc.1, hsrc.2, (hx' i).1, (hx' i).2]

private lemma continuous_rteIntegratingFactor_pair {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : Continuous aCoeff) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteIntegratingFactor aCoeff p.1 p.2) := by
  simp_rw [rteIntegratingFactor_def, rteOpticalDepth_def, rteRayPoint_def]
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      p.1 - rteSourcePoint n p.2) :=
    continuous_fst.sub (cont_rteSourcePoint.comp continuous_snd)
  refine Real.continuous_exp.comp (hsub.norm.mul ?_)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) ?_ 0 1
  exact ha.comp ((cont_rteSourcePoint.comp (continuous_snd.comp continuous_fst)).add
    (continuous_snd.smul ((continuous_fst.comp continuous_fst).sub
      (cont_rteSourcePoint.comp (continuous_snd.comp continuous_fst)))))

private lemma rte_u_src_cont {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : Continuous aCoeff) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      (rteIntegratingFactor aCoeff p.1 p.2)⁻¹ * rteBallisticRadiance n ε p.1 p.2) := by
  simp_rw [rteBallisticRadiance_def]
  have hc := (continuous_rteIntegratingFactor_pair (n := n) ha).inv₀
    fun p ↦ (rteIntegratingFactor_pos aCoeff p.1 p.2).ne'
  have hnorm : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ‖p.1 - rteSourcePoint n p.2‖) :=
    (continuous_fst.sub (cont_rteSourcePoint.comp continuous_snd)).norm
  have hint : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ∫ t in (0 : ℝ)..1, rteSourceMollifier n ε (t • (p.1 - rteSourcePoint n p.2))) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) ?_ 0 1
    exact (contDiff_rteSourceMollifier hε).continuous.comp (continuous_snd.smul
      ((continuous_fst.comp continuous_fst).sub
        (cont_rteSourcePoint.comp (continuous_snd.comp continuous_fst))))
  exact hc.mul (hnorm.mul hint)

private lemma continuous_rteScatCoeff {n : ℕ} {A a b d : ℝ}
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0) :
    Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × Set.Icc (-d) d × Set.Icc (-d) d ↦
      μs q.1 * K q.1 (q.2.1 : ℝ) (q.2.2 : ℝ)) := by
  classical
  have hS1 : IsClosed ((Prod.fst : EuclideanSpace ℝ (Fin (n + 1)) ×
      Set.Icc (-d) d × Set.Icc (-d) d → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
      rteClosedPrism n A a b) :=
    (isClosed_rteClosedPrism n A a b).preimage continuous_fst
  have hS2 : IsClosed ((Prod.fst : EuclideanSpace ℝ (Fin (n + 1)) ×
      Set.Icc (-d) d × Set.Icc (-d) d → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
      (rtePrism n A a b)ᶜ) :=
    (isOpen_rtePrism n A a b).isClosed_compl.preimage continuous_fst
  have hUn : (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)) × Set.Icc (-d) d × Set.Icc (-d) d)) =
      (Prod.fst ⁻¹' rteClosedPrism n A a b) ∪ (Prod.fst ⁻¹' (rtePrism n A a b)ᶜ) := by
    ext q; simp only [Set.mem_univ, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, true_iff]
    exact if h : q.1 ∈ rtePrism n A a b
      then Or.inl (rtePrism_subset_rteClosedPrism n A a b h) else Or.inr h
  have ht1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
      Set.Icc (-d) d × Set.Icc (-d) d ↦ μs q.1 * K q.1 (q.2.1 : ℝ) (q.2.2 : ℝ))
      (Prod.fst ⁻¹' rteClosedPrism n A a b) := by
    have hmap : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
        Set.Icc (-d) d × Set.Icc (-d) d ↦ (q.1, (q.2.1 : ℝ), (q.2.2 : ℝ))) :=
      continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    exact (hμs_cont.comp continuous_fst).continuousOn.mul
      (hK_cont.comp hmap.continuousOn fun q hq ↦ ⟨hq, ⟨q.2.1.2, q.2.2.2⟩⟩)
  have ht2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
      Set.Icc (-d) d × Set.Icc (-d) d ↦ μs q.1 * K q.1 (q.2.1 : ℝ) (q.2.2 : ℝ))
      (Prod.fst ⁻¹' (rtePrism n A a b)ᶜ) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by simp [hμs0 q.1 hq]
  exact continuousOn_univ.mp (hUn ▸ ht1.union_of_isClosed ht2 hS1 hS2)

private def rteWeight (lam a y : ℝ) : ℝ := Real.exp (-(lam * (y - a)))

private def rteUnweight (lam a y : ℝ) : ℝ := Real.exp (lam * (y - a))

private lemma rteWeight_mul_unweight (lam a y : ℝ) :
    rteWeight lam a y * rteUnweight lam a y = 1 := by
  rw [rteWeight, rteUnweight, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma rteWeight_pos (lam a y : ℝ) : 0 < rteWeight lam a y := Real.exp_pos _

private lemma continuous_rteWeight (lam a : ℝ) : Continuous (rteWeight lam a) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)).neg

private lemma continuous_rteUnweight (lam a : ℝ) : Continuous (rteUnweight lam a) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))

private lemma integral_exp_sub_le {lam a y : ℝ} (hlam : 0 < lam) :
    ∫ z in a..y, Real.exp (lam * (z - y)) ≤ 1 / lam := by
  have h : ∫ z in a..y, Real.exp (lam * (z - y)) =
      (∫ z in a..y, Real.exp (lam * z)) * Real.exp (-(lam * y)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [← Real.exp_add]; ring_nf
  rw [h, intervalIntegral.integral_comp_mul_left Real.exp hlam.ne', integral_exp, smul_eq_mul]
  have h1 : Real.exp (lam * y) * Real.exp (-(lam * y)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 0 ≤ Real.exp (lam * a) * Real.exp (-(lam * y)) := by positivity
  rw [mul_assoc, sub_mul, h1]
  have h3 : lam⁻¹ * (1 - Real.exp (lam * a) * Real.exp (-(lam * y))) ≤ lam⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left (sub_le_self 1 h2) (inv_nonneg.mpr hlam.le)
  simpa [div_eq_mul_inv] using h3

private def rteBoxY {n : ℕ} {a b X d : ℝ} (q : RteBoxDom n a b X d) : ℝ := q.1

private def rteBoxX' {n : ℕ} {a b X d : ℝ} (q : RteBoxDom n a b X d) : Fin n → ℝ :=
  fun i ↦ q.2.1 i

private def rteBoxAlpha {n : ℕ} {a b X d : ℝ} (q : RteBoxDom n a b X d) : ℝ := q.2.2

private def rteBoxX {n : ℕ} {a b X d : ℝ} (q : RteBoxDom n a b X d) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  rteJoin (rteBoxX' q) (rteBoxY q)

private lemma continuous_rteBoxY {n : ℕ} {a b X d : ℝ} :
    Continuous (rteBoxY (n := n) (a := a) (b := b) (X := X) (d := d)) :=
  continuous_subtype_val.comp continuous_fst

private lemma continuous_rteBoxAlpha {n : ℕ} {a b X d : ℝ} :
    Continuous (rteBoxAlpha (n := n) (a := a) (b := b) (X := X) (d := d)) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_snd)

private lemma continuous_rteBoxX' {n : ℕ} {a b X d : ℝ} :
    Continuous (rteBoxX' (n := n) (a := a) (b := b) (X := X) (d := d)) :=
  continuous_pi fun i ↦
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))

private lemma continuous_rteBoxX {n : ℕ} {a b X d : ℝ} :
    Continuous (rteBoxX (n := n) (a := a) (b := b) (X := X) (d := d)) :=
  (cont_rteJoin n).comp (continuous_rteBoxX'.prodMk continuous_rteBoxY)

private def rteBoxKer {n : ℕ} (d : ℝ) (hd : 0 ≤ d)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (x' : Fin n → ℝ) (y α z β : ℝ) : ℝ :=
  let x := rteJoin x' y
  let c := rteIntegratingFactor (rteAttenuation μa μs)
  let r := rteRayZ x' y α z
  (c x α)⁻¹ * (‖x - rteSourcePoint n α‖ / y) * c r α *
    (μs r * K r α (Set.projIcc (-d) d (by linarith) β))

private def rteBoxIntegrand {n : ℕ} (d X a b : ℝ) (hX0 : 0 ≤ X) (hd : 0 ≤ d) (hab : a ≤ b)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : C(RteBoxDom n a b X d, ℝ)) (q : RteBoxDom n a b X d) (z β : ℝ) : ℝ :=
  rteBoxKer d hd μa μs K (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z β *
    v ⟨Set.projIcc a b hab z, rteProjDom n hX0 hd
      (fun i ↦ rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z i.castSucc) β⟩

private def rteBoxInner {n : ℕ} (d X a b : ℝ) (hX0 : 0 ≤ X) (hd : 0 ≤ d) (hab : a ≤ b)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : C(RteBoxDom n a b X d, ℝ)) (q : RteBoxDom n a b X d) (z : ℝ) : ℝ :=
  ∫ β in (-d)..d, rteBoxIntegrand d X a b hX0 hd hab μa μs K v q z β

private def rteBoxApply {n : ℕ} (d X a b : ℝ) (hX0 : 0 ≤ X) (hd : 0 ≤ d) (hab : a ≤ b)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : C(RteBoxDom n a b X d, ℝ)) (q : RteBoxDom n a b X d) : ℝ :=
  ∫ z in a..q.1, rteBoxInner d X a b hX0 hd hab μa μs K v q z

private def rteBoxSrc {n : ℕ} (ε : ℝ) (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a b X d : ℝ) (q : RteBoxDom n a b X d) : ℝ :=
  (rteIntegratingFactor (rteAttenuation μa μs) (rteBoxX q) (rteBoxAlpha q))⁻¹ *
    rteBallisticRadiance n ε (rteBoxX q) (rteBoxAlpha q)

private lemma continuous_rteRayZ_box {n : ℕ} {a b X d : ℝ} (ha : 0 < a) :
    Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦
      rteRayZ (rteBoxX' p.1.1) (rteBoxY p.1.1) (rteBoxAlpha p.1.1) p.1.2) := by
  have hq : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hy := continuous_rteBoxY.comp hq
  have hx := continuous_rteBoxX.comp hq
  have hsrc : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦
      rteSourcePoint n (rteBoxAlpha p.1.1)) :=
    (cont_rteSourcePoint (n := n)).comp (continuous_rteBoxAlpha.comp hq)
  simp_rw [rteRayZ, rteRayPoint_def]
  exact hsrc.add ((continuous_rteClamp01.comp ((continuous_snd.comp continuous_fst).div hy
    fun p ↦ (ha.trans_le p.1.1.1.2.1).ne')).smul (hx.sub hsrc))

private lemma continuous_rteBoxKer {n : ℕ} {A a b d X : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0) :
    Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦
      rteBoxKer d hd μa μs K (rteBoxX' p.1.1) (rteBoxY p.1.1) (rteBoxAlpha p.1.1) p.1.2 p.2) := by
  have ha_cont : Continuous (rteAttenuation μa μs) := by
    simpa only [rteAttenuation_def] using hμa_cont.fun_add hμs_cont
  have hc_cont := continuous_rteIntegratingFactor_pair (n := n) ha_cont
  have hscat := continuous_rteScatCoeff (A := A) (a := a) (b := b) (d := d) hμs_cont hK_cont hμs0
  have hq : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hy := continuous_rteBoxY.comp hq
  have hx := continuous_rteBoxX.comp hq
  have hα := continuous_rteBoxAlpha.comp hq
  have hsrc : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦
      rteSourcePoint n (rteBoxAlpha p.1.1)) :=
    (cont_rteSourcePoint (n := n)).comp hα
  have hr := continuous_rteRayZ_box (n := n) (a := a) (b := b) (X := X) (d := d) ha
  have h1 := ((hc_cont.comp (hx.prodMk hα)).inv₀ fun p ↦
    (rteIntegratingFactor_pos _ _ _).ne').mul
    ((hx.sub hsrc).norm.div hy fun p ↦ (ha.trans_le p.1.1.1.2.1).ne')
  have hα_sub : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦ p.1.1.2.2) :=
    (continuous_snd.comp continuous_snd).comp hq
  have hβ_sub : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦
      Set.projIcc (-d) d (by linarith) p.2) := continuous_projIcc.comp continuous_snd
  exact (h1.mul (hc_cont.comp (hr.prodMk hα))).mul
    (hscat.comp (hr.prodMk (hα_sub.prodMk hβ_sub)))

private lemma continuous_rteBoxIntegrand {n : ℕ} {A a b d X : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0) (v : C(RteBoxDom n a b X d, ℝ)) :
    Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦
      rteBoxIntegrand d X a b (hd.trans hXd) hd hab μa μs K v p.1.1 p.1.2 p.2) := by
  have hk := continuous_rteBoxKer (A := A) (X := X) ha hd hμa_cont hμs_cont hK_cont hμs0
  have hr := continuous_rteRayZ_box (n := n) (a := a) (b := b) (X := X) (d := d) ha
  have hrh : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦ fun i : Fin n ↦
      (rteRayZ (rteBoxX' p.1.1) (rteBoxY p.1.1) (rteBoxAlpha p.1.1) p.1.2) i.castSucc) :=
    continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.castSucc).comp hr
  have hz_sub : Continuous (fun p : (RteBoxDom n a b X d × ℝ) × ℝ ↦ Set.projIcc a b hab p.1.2) :=
    continuous_projIcc.comp (continuous_snd.comp continuous_fst)
  exact hk.mul (v.continuous.comp (hz_sub.prodMk
    ((continuous_rteProjDom n (hd.trans hXd) hd).comp (hrh.prodMk continuous_snd))))

private lemma continuous_rteBoxInner {n : ℕ} {A a b d X : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0) (v : C(RteBoxDom n a b X d, ℝ)) :
    Continuous (Function.uncurry (rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (continuous_rteBoxIntegrand (A := A) ha hab hd hXd hμa_cont hμs_cont hK_cont hμs0 v) (-d) d

private lemma continuous_rteBoxApply {n : ℕ} {A a b d X : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0) (v : C(RteBoxDom n a b X d, ℝ)) :
    Continuous (rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := a)
    (continuous_rteBoxInner (A := A) ha hab hd hXd hμa_cont hμs_cont hK_cont hμs0 v)
    (continuous_subtype_val.comp continuous_fst)

private lemma continuous_rteBoxSrc {n : ℕ} {ε a b X d : ℝ} (hε : 0 < ε)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμa : Continuous μa) (hμs : Continuous μs) :
    Continuous (rteBoxSrc ε μa μs a b X d) := by
  have ha_cont : Continuous (rteAttenuation μa μs) := by
    simpa only [rteAttenuation_def] using hμa.fun_add hμs
  have h1 : Continuous (fun q : RteBoxDom n a b X d ↦ (rteBoxX q, rteBoxAlpha q)) :=
    continuous_rteBoxX.prodMk continuous_rteBoxAlpha
  exact (rte_u_src_cont hε ha_cont).comp h1

private lemma rteBoxKer_bound {n : ℕ} {A a b d X : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : RteBoxDom n a b X d) (z : Set.Icc a b) (β : Set.Icc (-d) d),
      |rteBoxKer d hd μa μs K (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z β| ≤ B := by
  have hk := continuous_rteBoxKer (A := A) (X := X) ha hd hμa_cont hμs_cont hK_cont hμs0
  let φ : RteBoxDom n a b X d × Set.Icc a b × Set.Icc (-d) d →
      (RteBoxDom n a b X d × ℝ) × ℝ :=
    fun p ↦ ((p.1, (p.2.1 : ℝ)), (p.2.2 : ℝ))
  have hφ : Continuous φ :=
    (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hk.comp hφ).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun q z β ↦ ?_⟩
  exact (Real.norm_eq_abs _).symm.trans_le ((hB (q, z, β) trivial).trans (le_max_right _ _))

private def rteWeightMap {n : ℕ} {a b X d : ℝ} (lam : ℝ) (v : C(RteBoxDom n a b X d, ℝ)) :
    C(RteBoxDom n a b X d, ℝ) :=
  ContinuousMap.mk (fun r : RteBoxDom n a b X d ↦ rteWeight lam a r.1 * v r)
    (((continuous_rteWeight lam a).comp (continuous_subtype_val.comp continuous_fst)).mul
      v.continuous)

private lemma rteWeightMap_apply {n : ℕ} {a b X d : ℝ} (lam : ℝ)
    (v : C(RteBoxDom n a b X d, ℝ)) (r : RteBoxDom n a b X d) :
    rteWeightMap lam v r = rteWeight lam a r.1 * v r := rfl

private lemma abs_le_unweight_norm {n : ℕ} {a b X d : ℝ} (lam : ℝ)
    (v : C(RteBoxDom n a b X d, ℝ)) (r : RteBoxDom n a b X d) :
    |v r| ≤ rteUnweight lam a r.1 * ‖rteWeightMap lam v‖ := by
  have hW : |rteWeight lam a r.1 * v r| ≤ ‖rteWeightMap lam v‖ := by
    rw [← Real.norm_eq_abs, ← rteWeightMap_apply lam v r]
    exact (rteWeightMap lam v).norm_coe_le_norm r
  rw [abs_mul, abs_of_pos (rteWeight_pos lam a r.1)] at hW
  calc |v r| = rteUnweight lam a r.1 * (rteWeight lam a r.1 * |v r|) := by
        rw [← mul_assoc, mul_comm (rteUnweight lam a r.1), rteWeight_mul_unweight, one_mul]
    _ ≤ rteUnweight lam a r.1 * ‖rteWeightMap lam v‖ :=
        mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le

private lemma rteBoxApply_weighted_bound {n : ℕ} {A a b d X : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (v : C(RteBoxDom n a b X d, ℝ)) (lam : ℝ), 0 < lam →
      ∀ q : RteBoxDom n a b X d,
        rteWeight lam a q.1 * |rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v q| ≤
          (M / lam) * ‖rteWeightMap lam v‖ := by
  obtain ⟨B, hB0, hB⟩ := rteBoxKer_bound (A := A) (X := X) ha hd hμa_cont hμs_cont hK_cont hμs0
  let M₀ : ℝ := B * (2 * d) + 1
  refine ⟨M₀, by positivity, fun v lam hlam q ↦ ?_⟩
  let Wnorm : ℝ := ‖rteWeightMap lam v‖
  have hG_cont : Continuous (rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v q) :=
    (continuous_rteBoxInner (A := A) ha hab hd hXd hμa_cont hμs_cont hK_cont hμs0 v).comp
      (continuous_const.prodMk continuous_id)
  have hGz : ∀ z ∈ Set.Icc a q.1,
      |rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v q z| ≤
        B * (2 * d) * (rteUnweight lam a z * Wnorm) := by
    intro z hz
    have hz_ab : z ∈ Set.Icc a b := ⟨hz.1, hz.2.trans q.1.2.2⟩
    refine (Real.norm_eq_abs _).symm.trans_le <|
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * (rteUnweight lam a z * Wnorm))
        fun β hβ ↦ ?_).trans_eq (by rw [abs_of_nonneg (by linarith : 0 ≤ d - -d)]; ring)
    rw [Set.uIoc_of_le (by linarith : -d ≤ d)] at hβ
    have hβm : β ∈ Set.Icc (-d) d := Set.Ioc_subset_Icc_self hβ
    let q' : RteBoxDom n a b X d := ⟨Set.projIcc a b hab z, rteProjDom n (hd.trans hXd) hd
      (fun i ↦ rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z i.castSucc) β⟩
    have hq'1 : (q'.1 : ℝ) = z := congrArg Subtype.val (Set.projIcc_of_mem hab hz_ab)
    have hvq' : |v q'| ≤ rteUnweight lam a z * Wnorm :=
      hq'1 ▸ abs_le_unweight_norm lam v q'
    rw [Real.norm_eq_abs]; dsimp [rteBoxIntegrand]; rw [abs_mul]
    exact mul_le_mul (hB q ⟨z, hz_ab⟩ ⟨β, hβm⟩) hvq' (abs_nonneg _) hB0
  have h_abs : |rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v q| ≤
      B * (2 * d) * Wnorm * ∫ z in a..q.1, rteUnweight lam a z := by
    have h1 : |∫ z in a..q.1, rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v q z| ≤
        ∫ z in a..q.1, |rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v q z| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v q) q.1.2.1
    have h2 : (∫ z in a..q.1, |rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v q z|) ≤
        ∫ z in a..q.1, B * (2 * d) * (rteUnweight lam a z * Wnorm) :=
      intervalIntegral.integral_mono_on q.1.2.1 (hG_cont.abs.intervalIntegrable a q.1)
        ((continuous_const.mul ((continuous_rteUnweight lam a).mul
          continuous_const)).intervalIntegrable a q.1) hGz
    refine h1.trans (h2.trans_eq ?_)
    have heq : (fun z ↦ B * (2 * d) * (rteUnweight lam a z * Wnorm)) =
        fun z ↦ (B * (2 * d) * Wnorm) * rteUnweight lam a z := by ext z; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left h_abs (rteWeight_pos lam a q.1).le
  have hcongr : rteWeight lam a q.1 * (∫ z in a..q.1, rteUnweight lam a z) =
      ∫ z in a..q.1, Real.exp (lam * (z - q.1)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by
      rw [rteWeight, rteUnweight, ← Real.exp_add]; ring_nf
  have hexp : rteWeight lam a q.1 * |rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v q| ≤
      (B * (2 * d) / lam) * Wnorm := by
    calc rteWeight lam a q.1 * |rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v q|
        ≤ rteWeight lam a q.1 * (B * (2 * d) * Wnorm * ∫ z in a..q.1, rteUnweight lam a z) := hmul
      _ = B * (2 * d) * Wnorm * (rteWeight lam a q.1 * ∫ z in a..q.1, rteUnweight lam a z) := by
          ring
      _ = B * (2 * d) * Wnorm * ∫ z in a..q.1, Real.exp (lam * (z - q.1)) := by rw [hcongr]
      _ ≤ B * (2 * d) * Wnorm * (1 / lam) :=
          mul_le_mul_of_nonneg_left (integral_exp_sub_le hlam) (by positivity)
      _ = (B * (2 * d) / lam) * Wnorm := by ring
  have hM : B * (2 * d) ≤ M₀ := by dsimp [M₀]; linarith
  exact hexp.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM hlam.le)
    (norm_nonneg _))

/-! ### Section 2: Weighted Bielecki Contraction on the Box -/

private def rteUnweightMap {n : ℕ} {a b X d : ℝ} (lam : ℝ) (w : C(RteBoxDom n a b X d, ℝ)) :
    C(RteBoxDom n a b X d, ℝ) :=
  ContinuousMap.mk (fun r : RteBoxDom n a b X d ↦ rteUnweight lam a r.1 * w r)
    (((continuous_rteUnweight lam a).comp (continuous_subtype_val.comp continuous_fst)).mul
      w.continuous)

private lemma rteUnweightMap_apply {n : ℕ} {a b X d : ℝ} (lam : ℝ)
    (w : C(RteBoxDom n a b X d, ℝ)) (r : RteBoxDom n a b X d) :
    rteUnweightMap lam w r = rteUnweight lam a r.1 * w r := rfl

private lemma rteWeightMap_unweightMap {n : ℕ} {a b X d : ℝ} (lam : ℝ)
    (w : C(RteBoxDom n a b X d, ℝ)) :
    rteWeightMap lam (rteUnweightMap lam w) = w := by
  ext r
  simp only [rteWeightMap_apply, rteUnweightMap_apply, ← mul_assoc, rteWeight_mul_unweight,
    one_mul]

private lemma rteUnweightMap_weightMap {n : ℕ} {a b X d : ℝ} (lam : ℝ)
    (v : C(RteBoxDom n a b X d, ℝ)) :
    rteUnweightMap lam (rteWeightMap lam v) = v := by
  ext r
  rw [rteUnweightMap_apply, rteWeightMap_apply, ← mul_assoc,
    mul_comm (rteUnweight lam a r.1), rteWeight_mul_unweight, one_mul]

private lemma rteUnweightMap_sub {n : ℕ} {a b X d : ℝ} (lam : ℝ)
    (w₁ w₂ : C(RteBoxDom n a b X d, ℝ)) :
    rteUnweightMap lam w₁ - rteUnweightMap lam w₂ = rteUnweightMap lam (w₁ - w₂) := by
  ext r
  simp only [ContinuousMap.coe_sub, Pi.sub_apply, rteUnweightMap_apply, mul_sub]

private lemma rteBoxApply_sub {n : ℕ} {A a b d X : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    (v₁ v₂ : C(RteBoxDom n a b X d, ℝ)) (q : RteBoxDom n a b X d) :
    rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v₁ q -
      rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v₂ q =
      rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K (v₁ - v₂) q := by
  have hinner_int : ∀ v : C(RteBoxDom n a b X d, ℝ),
      IntervalIntegrable (fun z ↦ rteBoxInner d X a b (hd.trans hXd) hd hab μa μs K v q z)
        volume a q.1 := fun v ↦
    ((continuous_rteBoxInner (A := A) ha hab hd hXd hμa_cont hμs_cont hK_cont hμs0 v).comp
      (f := fun z : ℝ ↦ (q, z)) (continuous_const.prodMk continuous_id)).intervalIntegrable a q.1
  have hinteg_int : ∀ (v : C(RteBoxDom n a b X d, ℝ)) (z : ℝ),
      IntervalIntegrable (fun β ↦ rteBoxIntegrand d X a b (hd.trans hXd) hd hab μa μs K v q z β)
        volume (-d) d := fun v z ↦
    ((continuous_rteBoxIntegrand (A := A) ha hab hd hXd hμa_cont hμs_cont hK_cont hμs0 v).comp
      (f := fun β : ℝ ↦ ((q, z), β))
      (continuous_const.prodMk continuous_id)).intervalIntegrable (-d) d
  dsimp only [rteBoxApply]
  rw [← intervalIntegral.integral_sub (hinner_int v₁) (hinner_int v₂)]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  dsimp only [rteBoxInner]
  rw [← intervalIntegral.integral_sub (hinteg_int v₁ z) (hinteg_int v₂ z)]
  refine intervalIntegral.integral_congr fun β _ ↦ ?_
  dsimp only [rteBoxIntegrand]
  rw [ContinuousMap.coe_sub, Pi.sub_apply, mul_sub]

private lemma rteBallisticRadiance_nonneg {n : ℕ} {ε : ℝ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    0 ≤ rteBallisticRadiance n ε x α := by
  rw [rteBallisticRadiance_def]
  exact mul_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ rteSourceMollifier_nonneg ε _)

private lemma rteBoxSrc_nonneg {n : ℕ} {ε a b X d : ℝ}
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (q : RteBoxDom n a b X d) :
    0 ≤ rteBoxSrc ε μa μs a b X d q :=
  mul_nonneg (inv_nonneg.mpr (rteIntegratingFactor_pos _ _ _).le)
    (rteBallisticRadiance_nonneg _ _)

private lemma rteBoxApply_nonneg {n : ℕ} {A a b d X : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμs_nn : ∀ x, 0 ≤ μs x) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_nn : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      0 ≤ K x α β)
    {v : C(RteBoxDom n a b X d, ℝ)} (hv : ∀ r, 0 ≤ v r) (q : RteBoxDom n a b X d) :
    0 ≤ rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v q := by
  refine intervalIntegral.integral_nonneg q.1.2.1 fun z _ ↦ ?_
  refine intervalIntegral.integral_nonneg (by linarith) fun β _ ↦ ?_
  dsimp only [rteBoxIntegrand, rteBoxKer]
  have h1 : 0 ≤ (rteIntegratingFactor (rteAttenuation μa μs) (rteBoxX q) (rteBoxAlpha q))⁻¹ :=
    inv_nonneg.mpr (rteIntegratingFactor_pos _ _ _).le
  have h2 : 0 ≤ ‖rteBoxX q - rteSourcePoint n (rteBoxAlpha q)‖ / rteBoxY q :=
    div_nonneg (norm_nonneg _) (ha.le.trans q.1.2.1)
  have h3 : 0 ≤ rteIntegratingFactor (rteAttenuation μa μs)
      (rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z) (rteBoxAlpha q) :=
    (rteIntegratingFactor_pos _ _ _).le
  have h4 : 0 ≤ μs (rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z) *
      K (rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z) (rteBoxAlpha q)
        (Set.projIcc (-d) d (by linarith) β) := by
    by_cases hmem : rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z ∈ rtePrism n A a b
    · exact mul_nonneg (hμs_nn _) (hK_nn _ (rtePrism_subset_rteClosedPrism n A a b hmem)
        (rteBoxAlpha q) q.2.2.2 _ (Set.projIcc (-d) d (by linarith) β).2)
    · rw [hμs0 _ hmem, zero_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) (hv _)

private lemma existsUnique_rteBox_fixedPoint {n : ℕ} {A a b d ε X : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hε : 0 < ε) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    (hμs_nn : ∀ x, 0 ≤ μs x) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_nn : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      0 ≤ K x α β)
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))) :
    ∃ u_box : C(RteBoxDom n a b X d, ℝ),
      (∀ q, u_box q = rteBoxSrc ε μa μs a b X d q +
        rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K u_box q) ∧
      (∀ v : C(RteBoxDom n a b X d, ℝ),
        (∀ q, v q = rteBoxSrc ε μa μs a b X d q +
          rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v q) → v = u_box) ∧
      (∀ q, rteBoxSrc ε μa μs a b X d q ≤ u_box q) := by
  obtain ⟨M, hM_pos, hM⟩ := rteBoxApply_weighted_bound (A := A) (X := X) ha hab hd hXd
    hμa_cont hμs_cont hK_cont hμs0
  let lam : ℝ := 2 * M
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  let srcC : C(RteBoxDom n a b X d, ℝ) :=
    ContinuousMap.mk (rteBoxSrc ε μa μs a b X d) (continuous_rteBoxSrc hε hμa_cont hμs_cont)
  let step : C(RteBoxDom n a b X d, ℝ) → C(RteBoxDom n a b X d, ℝ) := fun v ↦
    srcC + ContinuousMap.mk (rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K v)
      (continuous_rteBoxApply (A := A) ha hab hd hXd hμa_cont hμs_cont hK_cont hμs0 v)
  let Φ : C(RteBoxDom n a b X d, ℝ) → C(RteBoxDom n a b X d, ℝ) := fun w ↦
    rteWeightMap lam (step (rteUnweightMap lam w))
  have hContr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun q ↦ ?_
    rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hdiff : Φ w₁ q - Φ w₂ q = rteWeight lam a q.1 *
        rteBoxApply d X a b (hd.trans hXd) hd hab μa μs K (rteUnweightMap lam (w₁ - w₂)) q := by
      simp only [Φ, step, rteWeightMap_apply, ContinuousMap.coe_add, Pi.add_apply,
        ContinuousMap.coe_mk]
      rw [← mul_sub, add_sub_add_left_eq_sub,
        rteBoxApply_sub (A := A) ha hab hd hXd hμa_cont hμs_cont hK_cont hμs0,
        rteUnweightMap_sub]
    rw [hdiff, abs_mul, abs_of_pos (rteWeight_pos lam a q.1)]
    have hbd := hM (rteUnweightMap lam (w₁ - w₂)) lam hlam q
    rw [rteWeightMap_unweightMap] at hbd
    have hhalf : M / lam = (1 / 2 : ℝ) := by dsimp only [lam]; field_simp
    simpa only [hhalf, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hbd
  let wStar : C(RteBoxDom n a b X d, ℝ) := hContr.fixedPoint Φ
  let u_box : C(RteBoxDom n a b X d, ℝ) := rteUnweightMap lam wStar
  have hu_fix : step u_box = u_box := by
    have hfw : Φ wStar = wStar := hContr.fixedPoint_isFixedPt
    calc step u_box = rteUnweightMap lam (rteWeightMap lam (step u_box)) :=
          (rteUnweightMap_weightMap lam _).symm
      _ = rteUnweightMap lam (Φ wStar) := rfl
      _ = u_box := by rw [hfw]
  refine ⟨u_box, fun q ↦ ?_, fun v hv ↦ ?_, fun q ↦ ?_⟩
  · exact (congrArg (fun f : C(RteBoxDom n a b X d, ℝ) ↦ f q) hu_fix).symm
  · have hstep_v : step v = v := by ext r; exact (hv r).symm
    have hw_fix : Function.IsFixedPt Φ (rteWeightMap lam v) := by
      dsimp only [Function.IsFixedPt, Φ]
      rw [rteUnweightMap_weightMap, hstep_v]
    have hw_eq : rteWeightMap lam v = wStar := hContr.fixedPoint_unique hw_fix
    calc v = rteUnweightMap lam (rteWeightMap lam v) := (rteUnweightMap_weightMap lam v).symm
      _ = u_box := by rw [hw_eq]
  · let w₀ : C(RteBoxDom n a b X d, ℝ) := rteWeightMap lam srcC
    have hiter : ∀ k : ℕ, ∀ r : RteBoxDom n a b X d,
        rteWeight lam a r.1 * rteBoxSrc ε μa μs a b X d r ≤ (Φ^[k] w₀) r := by
      intro k
      induction k with
      | zero =>
        intro r
        simp [w₀, srcC, rteWeightMap_apply]
      | succ k ih =>
        intro r
        rw [Function.iterate_succ_apply']
        have hvn : ∀ s : RteBoxDom n a b X d, 0 ≤ rteUnweightMap lam (Φ^[k] w₀) s := fun s ↦ by
          rw [rteUnweightMap_apply]
          exact mul_nonneg (Real.exp_pos _).le
            ((mul_nonneg (rteWeight_pos lam a s.1).le (rteBoxSrc_nonneg μa μs s)).trans (ih s))
        have happ := rteBoxApply_nonneg (μa := μa) ha hab hd hXd hμs_nn hμs0 hK_nn hvn r
        simp only [Φ, step, rteWeightMap_apply, ContinuousMap.coe_add, Pi.add_apply,
          ContinuousMap.coe_mk]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right happ) (rteWeight_pos lam a r.1).le
    have htend : Tendsto (fun k ↦ (Φ^[k] w₀) q) atTop (𝓝 (wStar q)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hContr.tendsto_iterate_fixedPoint w₀) δ hδ
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle : dist ((Φ^[k] w₀) q) (wStar q) ≤ dist (Φ^[k] w₀) wStar := by
        rw [dist_eq_norm, dist_eq_norm]
        simpa only [ContinuousMap.coe_sub, Pi.sub_apply] using
          (Φ^[k] w₀ - wStar).norm_coe_le_norm q
      exact hle.trans_lt (hN k hk)
    have hw_ge : rteWeight lam a q.1 * rteBoxSrc ε μa μs a b X d q ≤ wStar q :=
      ge_of_tendsto' htend fun k ↦ hiter k q
    have hmul := mul_le_mul_of_nonneg_left hw_ge (Real.exp_pos (lam * (q.1 - a))).le
    calc rteBoxSrc ε μa μs a b X d q
        = rteUnweight lam a q.1 * (rteWeight lam a q.1 * rteBoxSrc ε μa μs a b X d q) := by
          rw [← mul_assoc, mul_comm (rteUnweight lam a q.1), rteWeight_mul_unweight, one_mul]
      _ ≤ rteUnweight lam a q.1 * wStar q := hmul
      _ = u_box q := rfl

/-! ### Section 3: Far-Field Ray Disengagement and Box-Integral Identification -/

private lemma abs_rteSourcePoint_castSucc_le {n : ℕ} {d α : ℝ} (hα : α ∈ Set.Icc (-d) d)
    (i : Fin n) : |rteSourcePoint n α i.castSucc| ≤ d := by
  have hd : 0 ≤ d := by linarith [hα.1, hα.2]
  rw [rteSourcePoint_apply]
  split_ifs
  · exact abs_le.mpr hα
  · simpa using hd

private lemma rteRayPoint_notMem_rtePrism_of_far {n : ℕ} {A a b d : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteSlab n b)
    {α : ℝ} (hα : α ∈ Set.Icc (-d) d)
    (hfar : ∃ i : Fin n, (b / a) * (A + d) + 1 ≤ |x i.castSucc|)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rteRayPoint n x α t ∉ rtePrism n A a b := by
  intro hmem
  have hb : 0 < b := ha.trans hab
  have hy_gt : a < t * x (Fin.last n) := by
    rw [← rteRayPoint_last hn x α t]
    exact (mem_rtePrism.mp hmem).2.1
  have htb : a < t * b := hy_gt.trans_le (mul_le_mul_of_nonneg_left (mem_rteSlab.mp hx).2 ht.1)
  have ht_gt : a / b < t := (div_lt_iff₀ hb).mpr htb
  have ht_pos : 0 < t := (div_pos ha hb).trans ht_gt
  obtain ⟨i, hi⟩ := hfar
  have hcoord : |rteRayPoint n x α t i.castSucc| < A :=
    abs_lt.mpr ((mem_rtePrism.mp hmem).1 i)
  have hsrc : |rteSourcePoint n α i.castSucc| ≤ d := abs_rteSourcePoint_castSucc_le hα i
  have hrew : t * x i.castSucc = rteRayPoint n x α t i.castSucc -
      (1 - t) * rteSourcePoint n α i.castSucc := by
    rw [rteRayPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    ring
  have h_upper : t * |x i.castSucc| < A + d := by
    have h1 : t * |x i.castSucc| = |t * x i.castSucc| := by
      rw [abs_mul, abs_of_pos ht_pos]
    have h2 : |(1 - t) * rteSourcePoint n α i.castSucc| ≤ d := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      nlinarith [ht.1, ht.2, hsrc, abs_nonneg (rteSourcePoint n α i.castSucc)]
    calc t * |x i.castSucc|
        = |rteRayPoint n x α t i.castSucc - (1 - t) * rteSourcePoint n α i.castSucc| := by
          rw [h1, hrew]
      _ ≤ |rteRayPoint n x α t i.castSucc| + |(1 - t) * rteSourcePoint n α i.castSucc| :=
          abs_sub _ _
      _ < A + d := by linarith
  have hX₀_pos : 0 < (b / a) * (A + d) + 1 := by positivity
  have h_lower : A + d < t * |x i.castSucc| := by
    have hmul : (a / b) * ((b / a) * (A + d) + 1) < t * |x i.castSucc| :=
      (mul_lt_mul_of_pos_right ht_gt hX₀_pos).trans_le (mul_le_mul_of_nonneg_left hi ht_pos.le)
    have hsimp : (a / b) * ((b / a) * (A + d) + 1) = A + d + a / b := by
      field_simp
    have hab_pos : 0 < a / b := div_pos ha hb
    linarith
  linarith

private lemma rteRayPoint_notMem_rtePrism_of_outside {n : ℕ} {A a b d : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteSlab n b)
    {α : ℝ} (hα : α ∈ Set.Icc (-d) d)
    (hout : x (Fin.last n) ≤ a ∨ ∃ i : Fin n, (b / a) * (A + d) + 1 ≤ |x i.castSucc|)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rteRayPoint n x α t ∉ rtePrism n A a b := by
  rcases hout with hxa | hfar
  · intro hmem
    have hy : a < t * x (Fin.last n) := by
      rw [← rteRayPoint_last hn x α t]
      exact (mem_rtePrism.mp hmem).2.1
    nlinarith [(mem_rteSlab.mp hx).1, hxa, ht.1, ht.2]
  · exact rteRayPoint_notMem_rtePrism_of_far hn hA ha hab hd hx hα hfar ht

private lemma rteIntegralRHS_eq_ballistic_of_ray_disjoint {n : ℕ} {A a b d ε : ℝ}
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, rteRayPoint n x α t ∉ rtePrism n A a b) :
    rteIntegralRHS n d ε μa μs K v x α = rteBallisticRadiance n ε x α := by
  have hop : rteOpticalDepth (rteAttenuation μa μs) x α = 0 := by
    rw [rteOpticalDepth_def]
    have hint : ∫ t in (0 : ℝ)..1, rteAttenuation μa μs (rteRayPoint n x α t) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact rteAttenuation_eq_zero_of_notMem hμa0 hμs0 (hray t ht)
    rw [hint, mul_zero]
  have hcf : rteIntegratingFactor (rteAttenuation μa μs) x α = 1 := by
    rw [rteIntegratingFactor_def, hop, Real.exp_zero]
  have hscat : (∫ t in (0 : ℝ)..1,
      rteIntegratingFactor (rteAttenuation μa μs) (rteRayPoint n x α t) α *
        μs (rteRayPoint n x α t) *
        ∫ β in (-d)..d, K (rteRayPoint n x α t) α β * v (rteRayPoint n x α t) β) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp [hμs0 _ (hray t ht)]
  rw [rteIntegralRHS_def, hcf, hscat]
  ring

private lemma rteBox_eq_ballistic_of_boundary {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : C(RteBoxDom n a b ((b / a) * (A + d) + 1) d, ℝ))
    (hX₀ : 0 ≤ (b / a) * (A + d) + 1)
    {q : RteBoxDom n a b ((b / a) * (A + d) + 1) d}
    (hbdy : (q.1 : ℝ) ≤ a ∨ ∃ i : Fin n, (b / a) * (A + d) + 1 ≤ |(q.2.1 i : ℝ)|) :
    rteBoxSrc ε μa μs a b ((b / a) * (A + d) + 1) d q +
      rteBoxApply d ((b / a) * (A + d) + 1) a b hX₀ hd.le hab.le μa μs K v q =
      rteBallisticRadiance n ε (rteBoxX q) (rteBoxAlpha q) := by
  have hx_slab : rteBoxX q ∈ rteSlab n b := by
    rw [mem_rteSlab, rteBoxX, rteJoin_last]
    exact ⟨ha.le.trans q.1.2.1, q.1.2.2⟩
  have hout : rteBoxX q (Fin.last n) ≤ a ∨
      ∃ i : Fin n, (b / a) * (A + d) + 1 ≤ |rteBoxX q i.castSucc| := by
    rcases hbdy with hle | ⟨i, hi⟩
    · exact Or.inl (by simpa [rteBoxX, rteBoxY] using hle)
    · exact Or.inr ⟨i, by simpa [rteBoxX, rteBoxX'] using hi⟩
  have hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      rteRayPoint n (rteBoxX q) (rteBoxAlpha q) t ∉ rtePrism n A a b :=
    fun t ht ↦ rteRayPoint_notMem_rtePrism_of_outside hn hA ha hab hd hx_slab q.2.2.2 hout ht
  have hcf : rteIntegratingFactor (rteAttenuation μa μs) (rteBoxX q) (rteBoxAlpha q) = 1 := by
    rw [rteIntegratingFactor_def, rteOpticalDepth_def]
    have hint : ∫ t in (0 : ℝ)..1,
        rteAttenuation μa μs (rteRayPoint n (rteBoxX q) (rteBoxAlpha q) t) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact rteAttenuation_eq_zero_of_notMem hμa0 hμs0 (hray t ht)
    rw [hint, mul_zero, Real.exp_zero]
  have hsrc : rteBoxSrc ε μa μs a b ((b / a) * (A + d) + 1) d q =
      rteBallisticRadiance n ε (rteBoxX q) (rteBoxAlpha q) := by
    rw [rteBoxSrc, hcf, inv_one, one_mul]
  have happ : rteBoxApply d ((b / a) * (A + d) + 1) a b hX₀ hd.le hab.le μa μs K v q = 0 := by
    dsimp only [rteBoxApply]
    refine (intervalIntegral.integral_congr fun z hz ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le q.1.2.1] at hz
    have hy_pos : 0 < rteBoxY q := ha.trans_le q.1.2.1
    have hzy : z / rteBoxY q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (ha.le.trans hz.1) hy_pos.le, (div_le_one hy_pos).mpr hz.2⟩
    have hr_not : rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z ∉ rtePrism n A a b := by
      rw [rteRayZ, rteClamp01_of_mem hzy]
      exact hray (z / rteBoxY q) hzy
    dsimp only [rteBoxInner]
    refine (intervalIntegral.integral_congr fun β _ ↦ ?_).trans intervalIntegral.integral_zero
    dsimp only [rteBoxIntegrand, rteBoxKer]
    simp [hμs0 _ hr_not]
  rw [hsrc, happ, add_zero]

private lemma rteIntegralRHS_eq_boxStep {n : ℕ} {A a b d ε X : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) (hd : 0 ≤ d) (hXd : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cont : Continuous μa) (hμs_cont : Continuous μs)
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {v_box : C(RteBoxDom n a b X d, ℝ)}
    (hagree : ∀ r : RteBoxDom n a b X d, v (rteBoxX r) (rteBoxAlpha r) = v_box r)
    (q : RteBoxDom n a b X d) :
    rteIntegralRHS n d ε μa μs K v (rteBoxX q) (rteBoxAlpha q) =
      rteBoxSrc ε μa μs a b X d q +
        rteBoxApply d X a b (hd.trans hXd) hd hab.le μa μs K v_box q := by
  let x := rteBoxX q
  let α := rteBoxAlpha q
  let y := rteBoxY q
  let c := rteIntegratingFactor (rteAttenuation μa μs)
  have hy_pos : 0 < y := ha.trans_le q.1.2.1
  let g : ℝ → ℝ := fun t ↦ c (rteRayPoint n x α t) α * μs (rteRayPoint n x α t) *
    ∫ β in (-d)..d, K (rteRayPoint n x α t) α β * v (rteRayPoint n x α t) β
  let F : ℝ → ℝ := fun z ↦ (c x α)⁻¹ * (‖x - rteSourcePoint n α‖ / y) * g (z / y)
  have hsc : (c x α)⁻¹ * (‖x - rteSourcePoint n α‖ * ∫ t in (0 : ℝ)..1, g t) =
      ∫ z in (0 : ℝ)..y, F z := by
    have hmul := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (f := F) y
    rw [zero_mul, one_mul] at hmul
    rw [← hmul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [F]
    rw [mul_div_cancel_right₀ t hy_pos.ne']
    field_simp
  have hF_zero : ∀ z ∈ Set.Icc (0 : ℝ) a, F z = 0 := fun z hz ↦ by
    have hnot : rteRayPoint n x α (z / y) ∉ rtePrism n A a b := by
      intro hmem
      have hlast : rteRayPoint n x α (z / y) (Fin.last n) = z := by
        rw [rteRayPoint_last hn x α (z / y)]
        have hxlast : x (Fin.last n) = y := rteJoin_last _ _
        rw [hxlast, div_mul_cancel₀ z hy_pos.ne']
      exact not_le.mpr (hlast ▸ (mem_rtePrism.mp hmem).2.1) hz.2
    simp [F, g, hμs0 _ hnot]
  have hF_box : ∀ z ∈ Set.Icc a y,
      F z = rteBoxInner d X a b (hd.trans hXd) hd hab.le μa μs K v_box q z := fun z hz ↦ by
    have hz_ab : z ∈ Set.Icc a b := ⟨hz.1, hz.2.trans q.1.2.2⟩
    have hzy : z / y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (ha.le.trans hz.1) hy_pos.le, (div_le_one hy_pos).mpr hz.2⟩
    have hray : rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z =
        rteRayPoint n x α (z / y) := by
      rw [rteRayZ, rteClamp01_of_mem hzy]; rfl
    dsimp only [F, g, rteBoxInner]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -d ≤ d)] at hβ
    let r := rteRayZ (rteBoxX' q) (rteBoxY q) (rteBoxAlpha q) z
    let q' : RteBoxDom n a b X d := ⟨Set.projIcc a b hab.le z, rteProjDom n (hd.trans hXd) hd
      (fun i ↦ r i.castSucc) β⟩
    have hq'y : rteBoxY q' = r (Fin.last n) := by
      have h1 : (Set.projIcc a b hab.le z : ℝ) = z :=
        congrArg Subtype.val (Set.projIcc_of_mem hab.le hz_ab)
      have h2 : r (Fin.last n) = z := by
        rw [show r = rteRayPoint n x α (z / y) from hray, rteRayPoint_last hn x α (z / y),
          show x (Fin.last n) = y from rteJoin_last _ _, div_mul_cancel₀ z hy_pos.ne']
      exact h1.trans h2.symm
    have hq'x' : rteBoxX' q' = fun i ↦ r i.castSucc := by
      ext i
      have hmem := rteRayZ_mem_box hXd (fun j ↦ (q.2.1 j).2) q.2.2.2 (rteBoxY q) z i
      exact congrArg Subtype.val (Set.projIcc_of_mem (by linarith) hmem)
    have hq'x : rteBoxX q' = r := by
      rw [rteBoxX, hq'x', hq'y, rteJoin_horiz_last]
    have hq'α : rteBoxAlpha q' = β :=
      congrArg Subtype.val (Set.projIcc_of_mem (by linarith) hβ)
    have hv_eq : v r β = v_box q' := by
      rw [← hq'x, ← hq'α, hagree q']
    have hβ_proj : (Set.projIcc (-d) d (by linarith) β : ℝ) = β := hq'α
    dsimp only [r, q'] at hv_eq
    dsimp only [rteBoxIntegrand, rteBoxKer]
    rw [hray] at hv_eq ⊢
    rw [hβ_proj, ← hv_eq]
    dsimp only [x, α, y, c, rteBoxX]
    ring
  have hInt1 : IntervalIntegrable F volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun z hz ↦
      (hF_zero z (Set.Ioc_subset_Icc_self (Set.uIoc_of_le ha.le ▸ hz))).symm
  have hInt2 : IntervalIntegrable F volume a y := by
    have hcont : IntervalIntegrable
        (rteBoxInner d X a b (hd.trans hXd) hd hab.le μa μs K v_box q) volume a y :=
      ((continuous_rteBoxInner (A := A) ha hab.le hd hXd hμa_cont hμs_cont hK_cont hμs0 v_box).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable a y
    exact hcont.congr fun z hz ↦
      (hF_box z (Set.Ioc_subset_Icc_self (Set.uIoc_of_le q.1.2.1 ▸ hz))).symm
  have hI0a : ∫ z in (0 : ℝ)..a, F z = 0 :=
    (intervalIntegral.integral_congr fun z hz ↦ hF_zero z (Set.uIcc_of_le ha.le ▸ hz)).trans
      intervalIntegral.integral_zero
  have hIay : ∫ z in a..y, F z =
      rteBoxApply d X a b (hd.trans hXd) hd hab.le μa μs K v_box q :=
    intervalIntegral.integral_congr fun z hz ↦ hF_box z (Set.uIcc_of_le q.1.2.1 ▸ hz)
  have htot : ∫ z in (0 : ℝ)..y, F z =
      rteBoxApply d X a b (hd.trans hXd) hd hab.le μa μs K v_box q := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hI0a, zero_add, hIay]
  rw [rteIntegralRHS_def, mul_add]
  change (c x α)⁻¹ * (‖x - rteSourcePoint n α‖ * ∫ t in (0 : ℝ)..1, g t) +
      rteBoxSrc ε μa μs a b X d q = _
  rw [hsc, htot, add_comm]

private lemma continuous_rteBallisticRadiance_pair {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteBallisticRadiance n ε p.1 p.2) := by
  have h0 := rte_u_src_cont (n := n) hε (aCoeff := fun _ ↦ (0 : ℝ)) continuous_const
  refine h0.congr fun p ↦ ?_
  have hop : rteOpticalDepth (fun _ ↦ (0 : ℝ)) p.1 p.2 = 0 := by
    simp [rteOpticalDepth_def]
  simp [rteIntegratingFactor_def, hop]

private lemma continuous_rteOpticalDepth_pair {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : Continuous aCoeff) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteOpticalDepth aCoeff p.1 p.2) := by
  simp_rw [rteOpticalDepth_def, rteRayPoint_def]
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      p.1 - rteSourcePoint n p.2) :=
    continuous_fst.sub (cont_rteSourcePoint.comp continuous_snd)
  refine hsub.norm.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) ?_ 0 1
  exact ha.comp ((cont_rteSourcePoint.comp (continuous_snd.comp continuous_fst)).add
    (continuous_snd.smul ((continuous_fst.comp continuous_fst).sub
      (cont_rteSourcePoint.comp (continuous_snd.comp continuous_fst)))))

/-! ### Section 4: Theorem 2.1 — Global Existence, Uniqueness, Regularity, and Positivity -/

/-- Global existence, uniqueness, regularity, ballistic formula, sharp attenuated positivity, and
far-field constant behavior for the forward stationary radiative transport problem. -/
theorem existsUnique_forwardRTESolution {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hε : 0 < ε) (hεa : ε ≤ a)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμs_nn : ∀ x, 0 ≤ μs x)
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_nn : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      0 ≤ K x α β)
    (hK_cd : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))) :
    ∃ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ,
      IsForwardRTESolution n b d ε μa μs K u ∧
      (∀ u', IsForwardRTESolution n b d ε μa μs K u' →
        ∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d, u' x α = u x α) ∧
      (∀ x ∈ rteSlab n b, x (Fin.last n) ≤ a → ∀ α ∈ Set.Icc (-d) d,
        u x α = rteBallisticRadiance n ε x α) ∧
      (∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d,
        Real.exp (-rteOpticalDepth (rteAttenuation μa μs) x α) * rteBallisticConstant n ε ≤
          u x α ∧ 0 < u x α) ∧
      (∃ m_att > 0, ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d, m_att ≤ u x α) ∧
      (∃ X > A, ∀ x ∈ rteSlab n b, (∀ i : Fin n, X < |x i.castSucc|) →
        ∀ α ∈ Set.Icc (-d) d, u x α = rteBallisticConstant n ε) := by
  classical
  have hb : 0 ≤ b := (ha.trans hab).le
  have hba_gt : 1 < b / a := (one_lt_div ha).mpr hab
  let X₀ : ℝ := (b / a) * (A + d) + 1
  have hAX₀ : A < X₀ := by dsimp only [X₀]; nlinarith
  have hdX₀ : d ≤ X₀ := by dsimp only [X₀]; nlinarith
  have hX₀_pos : 0 < X₀ := hA.trans hAX₀
  have hK_cont := hK_cd.continuousOn
  obtain ⟨u_box, hu_box_eq, hu_box_uniq, hu_box_ge⟩ :=
    existsUnique_rteBox_fixedPoint ha hab.le hd.le hε hdX₀ hμa_cd.continuous hμs_cd.continuous
      hμs_nn hμs0 hK_nn hK_cont
  let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ := fun x α ↦
    if h : x (Fin.last n) ∈ Set.Icc a b ∧
        (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-X₀) X₀) ∧ α ∈ Set.Icc (-d) d
    then u_box ⟨⟨x (Fin.last n), h.1⟩, fun i ↦ ⟨x i.castSucc, h.2.1 i⟩, ⟨α, h.2.2⟩⟩
    else rteBallisticRadiance n ε x α
  have hu_agree : ∀ q : RteBoxDom n a b X₀ d, u (rteBoxX q) (rteBoxAlpha q) = u_box q := fun q ↦ by
    have hmem : rteBoxX q (Fin.last n) ∈ Set.Icc a b ∧
        (∀ i : Fin n, rteBoxX q i.castSucc ∈ Set.Icc (-X₀) X₀) ∧
        rteBoxAlpha q ∈ Set.Icc (-d) d :=
      ⟨by simp [rteBoxX, rteBoxY], fun i ↦ by simp [rteBoxX, rteBoxX'], q.2.2.2⟩
    dsimp only [u]
    rw [dite_eq_left hmem]
    congr 1
    apply Prod.ext
    · exact Subtype.ext (rteJoin_last _ _)
    · apply Prod.ext
      · funext i; exact Subtype.ext (rteJoin_castSucc _ _ i)
      · exact Subtype.ext rfl
  have hu_outside : ∀ {x α}, x ∈ rteSlab n b → α ∈ Set.Icc (-d) d →
      (x (Fin.last n) ≤ a ∨ ∃ i : Fin n, X₀ ≤ |x i.castSucc|) →
      u x α = rteBallisticRadiance n ε x α := by
    intro x α hx hα hout
    dsimp only [u]
    by_cases hmem : x (Fin.last n) ∈ Set.Icc a b ∧
        (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-X₀) X₀) ∧ α ∈ Set.Icc (-d) d
    · rw [dite_eq_left hmem]
      let q : RteBoxDom n a b X₀ d :=
        ⟨⟨x (Fin.last n), hmem.1⟩, fun i ↦ ⟨x i.castSucc, hmem.2.1 i⟩, ⟨α, hmem.2.2⟩⟩
      have hqx : rteBoxX q = x := rteJoin_horiz_last x
      have hqα : rteBoxAlpha q = α := rfl
      have hbdy : (q.1 : ℝ) ≤ a ∨ ∃ i : Fin n, X₀ ≤ |(q.2.1 i : ℝ)| := hout
      change u_box q = _
      rw [hu_box_eq q, rteBox_eq_ballistic_of_boundary hn hA ha hab hd hμa0 hμs0 K u_box
        hX₀_pos.le hbdy, hqx, hqα]
    · rw [dite_eq_right hmem]
  have hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u p.1 p.2)
      (rteSlab n b ×ˢ Set.Icc (-d) d) := by
    let S := rteSlab n b ×ˢ Set.Icc (-d) d
    let C₁ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
      S ∩ {p | p.1 (Fin.last n) ∈ Set.Icc a b ∧ ∀ i : Fin n, p.1 i.castSucc ∈ Set.Icc (-X₀) X₀}
    let C₂ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
      S ∩ {p | p.1 (Fin.last n) ≤ a ∨ ∃ i : Fin n, X₀ ≤ |p.1 i.castSucc|}
    have hS_closed : IsClosed S := (isClosed_rteSlab n b).prod isClosed_Icc
    have hC₁_closed : IsClosed C₁ := by
      have hhoriz : IsClosed {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ |
          ∀ i : Fin n, p.1 i.castSucc ∈ Set.Icc (-X₀) X₀} := by
        have heq : {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ |
            ∀ i : Fin n, p.1 i.castSucc ∈ Set.Icc (-X₀) X₀} =
            ⋂ i : Fin n, (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
              p.1 i.castSucc) ⁻¹' Set.Icc (-X₀) X₀ := by ext p; simp
        rw [heq]
        exact isClosed_iInter fun i ↦
          isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_fst)
      exact hS_closed.inter <|
        (isClosed_Icc.preimage
          ((PiLp.continuous_apply 2 _ (Fin.last n)).comp continuous_fst)).inter hhoriz
    have hC₂_closed : IsClosed C₂ := by
      have hfar : IsClosed {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ |
          ∃ i : Fin n, X₀ ≤ |p.1 i.castSucc|} := by
        have heq : {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ |
            ∃ i : Fin n, X₀ ≤ |p.1 i.castSucc|} =
            ⋃ i : Fin n, {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ |
              X₀ ≤ |p.1 i.castSucc|} := by ext p; simp
        rw [heq]
        exact isClosed_iUnion_of_finite fun i ↦
          isClosed_le continuous_const
            (((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_fst).abs)
      exact hS_closed.inter <|
        (isClosed_le ((PiLp.continuous_apply 2 _ (Fin.last n)).comp continuous_fst)
          continuous_const).union hfar
    have hUn : S = C₁ ∪ C₂ := by
      ext p
      simp only [C₁, C₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases h1 : a ≤ p.1 (Fin.last n) ∧ ∀ i : Fin n, p.1 i.castSucc ∈ Set.Icc (-X₀) X₀
      · exact Or.inl ⟨hp, ⟨h1.1, (mem_rteSlab.mp hp.1).2⟩, h1.2⟩
      · refine Or.inr ⟨hp, ?_⟩
        by_cases ha_le : a ≤ p.1 (Fin.last n)
        · right
          have hnot : ¬ ∀ i : Fin n, p.1 i.castSucc ∈ Set.Icc (-X₀) X₀ :=
            fun hall ↦ h1 ⟨ha_le, hall⟩
          push Not at hnot
          obtain ⟨i, hi⟩ := hnot
          refine ⟨i, ?_⟩
          by_cases hneg : p.1 i.castSucc < -X₀
          · rw [abs_of_neg (by linarith)]; linarith
          · have hpos : X₀ < p.1 i.castSucc := by
              by_contra hle; exact hi ⟨not_lt.mp hneg, not_lt.mp hle⟩
            rw [abs_of_pos (hX₀_pos.trans hpos)]; linarith
        · exact Or.inl (le_of_not_ge ha_le)
    have hcont₁ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u p.1 p.2) C₁ := by
      let proj : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → RteBoxDom n a b X₀ d := fun p ↦
        ⟨Set.projIcc a b hab.le (p.1 (Fin.last n)),
          rteProjDom n hX₀_pos.le hd.le (fun i ↦ p.1 i.castSucc) p.2⟩
      have hproj_cont : Continuous proj :=
        (continuous_projIcc.comp ((PiLp.continuous_apply 2 _ (Fin.last n)).comp continuous_fst))
          |>.prodMk ((continuous_rteProjDom n hX₀_pos.le hd.le).comp
            ((continuous_pi fun i ↦
              (PiLp.continuous_apply 2 _ i.castSucc).comp continuous_fst).prodMk continuous_snd))
      refine (u_box.continuous.comp hproj_cont).continuousOn.congr fun p hp ↦ ?_
      have hmem : p.1 (Fin.last n) ∈ Set.Icc a b ∧
          (∀ i : Fin n, p.1 i.castSucc ∈ Set.Icc (-X₀) X₀) ∧ p.2 ∈ Set.Icc (-d) d :=
        ⟨hp.2.1, hp.2.2, hp.1.2⟩
      dsimp only [u, proj, Function.comp_apply]
      rw [dite_eq_left hmem]
      congr 1
      apply Prod.ext
      · exact (Set.projIcc_of_mem hab.le hmem.1).symm
      · apply Prod.ext
        · funext i
          exact (Set.projIcc_of_mem (by linarith) (hmem.2.1 i)).symm
        · exact (Set.projIcc_of_mem (by linarith) hmem.2.2).symm
    have hcont₂ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u p.1 p.2) C₂ :=
      (continuous_rteBallisticRadiance_pair hε).continuousOn.congr fun p hp ↦
        hu_outside hp.1.1 hp.1.2 hp.2
    change ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u p.1 p.2) S
    rw [hUn]
    exact hcont₁.union_of_isClosed hcont₂ hC₁_closed hC₂_closed
  have hu_eq : ∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d,
      u x α = rteIntegralRHS n d ε μa μs K u x α := by
    intro x hx α hα
    by_cases hout : x (Fin.last n) ≤ a ∨ ∃ i : Fin n, X₀ ≤ |x i.castSucc|
    · rw [hu_outside hx hα hout, rteIntegralRHS_eq_ballistic_of_ray_disjoint hμa0 hμs0 K u
        fun t ht ↦ rteRayPoint_notMem_rtePrism_of_outside hn hA ha hab hd hx hα hout ht]
    · push Not at hout
      have hmem : x (Fin.last n) ∈ Set.Icc a b ∧
          (∀ i : Fin n, x i.castSucc ∈ Set.Icc (-X₀) X₀) ∧ α ∈ Set.Icc (-d) d :=
        ⟨⟨hout.1.le, (mem_rteSlab.mp hx).2⟩,
          fun i ↦ abs_le.mp (hout.2 i).le, hα⟩
      let q : RteBoxDom n a b X₀ d :=
        ⟨⟨x (Fin.last n), hmem.1⟩, fun i ↦ ⟨x i.castSucc, hmem.2.1 i⟩, ⟨α, hmem.2.2⟩⟩
      have hqx : rteBoxX q = x := rteJoin_horiz_last x
      have hqα : rteBoxAlpha q = α := rfl
      rw [← hqx, ← hqα, hu_agree q, hu_box_eq q,
        rteIntegralRHS_eq_boxStep hn ha hab hd.le hdX₀ hμa_cd.continuous hμs_cd.continuous
          hμs0 hK_cont hu_agree q]
  have hu_cd := contDiffOn_of_eq_rteIntegralRHS hn hA ha hab hd hε hμa_cd hμs_cd hμa0 hμs0
    hK_cd hu_cont hu_eq
  have hu_sol : IsForwardRTESolution n b d ε μa μs K u :=
    isForwardRTESolution_of_eq_rteIntegralRHS hn hb hε hεa hμa_cd hμs_cd hμa0 hμs0 hK_cont
      hu_cont hu_cd hu_eq
  have hu_uniq : ∀ u', IsForwardRTESolution n b d ε μa μs K u' →
      ∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d, u' x α = u x α := by
    intro u' hu'
    have hu'_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u' p.1 p.2)
        (rteSlab n b ×ˢ Set.Icc (-d) d) :=
      ((isForwardRTESolution_iff n b d ε μa μs K u').mp hu').1
    have hu'_eq : ∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d,
        u' x α = rteIntegralRHS n d ε μa μs K u' x α := fun x hx α hα ↦
      forwardRTESolution_eq_rteIntegralRHS hn hb hε hεa hμa_cd hμs_cd hμa0 hμs0 hK_cont hu' hx hα
    let v_box : C(RteBoxDom n a b X₀ d, ℝ) :=
      ContinuousMap.mk (fun q : RteBoxDom n a b X₀ d ↦ u' (rteBoxX q) (rteBoxAlpha q))
        (hu'_cont.comp_continuous (continuous_rteBoxX.prodMk continuous_rteBoxAlpha) fun q ↦
          ⟨by rw [mem_rteSlab, rteBoxX, rteJoin_last]; exact ⟨ha.le.trans q.1.2.1, q.1.2.2⟩,
            q.2.2.2⟩)
    have hv_eq : v_box = u_box := hu_box_uniq v_box fun q ↦ by
      have hslab : rteBoxX q ∈ rteSlab n b := by
        rw [mem_rteSlab, rteBoxX, rteJoin_last]; exact ⟨ha.le.trans q.1.2.1, q.1.2.2⟩
      calc v_box q = u' (rteBoxX q) (rteBoxAlpha q) := rfl
        _ = rteIntegralRHS n d ε μa μs K u' (rteBoxX q) (rteBoxAlpha q) :=
            hu'_eq (rteBoxX q) hslab (rteBoxAlpha q) q.2.2.2
        _ = rteBoxSrc ε μa μs a b X₀ d q +
              rteBoxApply d X₀ a b hX₀_pos.le hd.le hab.le μa μs K v_box q :=
            rteIntegralRHS_eq_boxStep hn ha hab hd.le hdX₀ hμa_cd.continuous hμs_cd.continuous
              hμs0 hK_cont (fun _ ↦ rfl) q
    intro x hx α hα
    by_cases hout : x (Fin.last n) ≤ a ∨ ∃ i : Fin n, X₀ ≤ |x i.castSucc|
    · rw [hu'_eq x hx α hα,
        rteIntegralRHS_eq_ballistic_of_ray_disjoint hμa0 hμs0 K u'
          fun t ht ↦ rteRayPoint_notMem_rtePrism_of_outside hn hA ha hab hd hx hα hout ht,
        hu_outside hx hα hout]
    · push Not at hout
      let q : RteBoxDom n a b X₀ d :=
        ⟨⟨x (Fin.last n), ⟨hout.1.le, (mem_rteSlab.mp hx).2⟩⟩,
          fun i ↦ ⟨x i.castSucc, abs_le.mp (hout.2 i).le⟩, ⟨α, hα⟩⟩
      have hqx : rteBoxX q = x := rteJoin_horiz_last x
      have hqα : rteBoxAlpha q = α := rfl
      calc u' x α = v_box q := by rw [← hqx, ← hqα]; rfl
        _ = u_box q := by rw [hv_eq]
        _ = u x α := by rw [← hu_agree q, hqx, hqα]
  have hu_pos_att : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d,
      Real.exp (-rteOpticalDepth (rteAttenuation μa μs) x α) * rteBallisticConstant n ε ≤
        u x α ∧ 0 < u x α := by
    intro x hx α hα
    have hx' := mem_rteClosedPrism.mp hx
    let q : RteBoxDom n a b X₀ d :=
      ⟨⟨x (Fin.last n), hx'.2⟩,
        fun i ↦ ⟨x i.castSucc, ⟨by linarith [(hx'.1 i).1, hAX₀], by linarith [(hx'.1 i).2, hAX₀]⟩⟩,
        ⟨α, hα⟩⟩
    have hqx : rteBoxX q = x := rteJoin_horiz_last x
    have hqα : rteBoxAlpha q = α := rfl
    have hge : rteBoxSrc ε μa μs a b X₀ d q ≤ u x α := by
      rw [← hqx, ← hqα, hu_agree q]
      exact hu_box_ge q
    have hsrc_eq : rteBoxSrc ε μa μs a b X₀ d q =
        Real.exp (-rteOpticalDepth (rteAttenuation μa μs) x α) * rteBallisticConstant n ε := by
      rw [rteBoxSrc, hqx, hqα, rteIntegratingFactor_def, ← Real.exp_neg,
        rteBallisticRadiance_eq_constant_of_last_ge hn hε hεa hx'.2.1 α]
    rw [hsrc_eq] at hge
    exact ⟨hge, (mul_pos (Real.exp_pos _) (rteBallisticConstant_pos hε)).trans_le hge⟩
  have hu_unif : ∃ m_att > 0, ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d,
      m_att ≤ u x α := by
    have ha_cont : Continuous (rteAttenuation μa μs) := by
      simpa only [rteAttenuation_def] using hμa_cd.continuous.fun_add hμs_cd.continuous
    have hcomp : IsCompact (rteClosedPrism n A a b ×ˢ Set.Icc (-d) d) :=
      (isCompact_rteClosedPrism n A a b).prod isCompact_Icc
    obtain ⟨P_max, hP⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_rteOpticalDepth_pair (n := n) ha_cont).continuousOn
    refine ⟨Real.exp (-P_max) * rteBallisticConstant n ε,
      mul_pos (Real.exp_pos _) (rteBallisticConstant_pos hε), fun x hx α hα ↦ ?_⟩
    have hle : rteOpticalDepth (rteAttenuation μa μs) x α ≤ P_max :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hP (x, α) ⟨hx, hα⟩))
    have hexp : Real.exp (-P_max) ≤ Real.exp (-rteOpticalDepth (rteAttenuation μa μs) x α) :=
      Real.exp_le_exp.mpr (neg_le_neg hle)
    exact (mul_le_mul_of_nonneg_right hexp (rteBallisticConstant_pos hε).le).trans
      (hu_pos_att x hx α hα).1
  have hu_far : ∃ X > A, ∀ x ∈ rteSlab n b, (∀ i : Fin n, X < |x i.castSucc|) →
      ∀ α ∈ Set.Icc (-d) d, u x α = rteBallisticConstant n ε := by
    let X : ℝ := max X₀ (d + ε) + 1
    refine ⟨X, lt_of_lt_of_le hAX₀ (by dsimp only [X]; linarith [le_max_left X₀ (d + ε)]),
      fun x hx hfar α hα ↦ ?_⟩
    let i₀ : Fin n := ⟨0, hn⟩
    have hi₀ : X < |x i₀.castSucc| := hfar i₀
    have hX₀_lt : X₀ ≤ |x i₀.castSucc| := by
      dsimp only [X] at hi₀; linarith [le_max_left X₀ (d + ε)]
    have hdε_lt : d + ε < |x i₀.castSucc| := by
      dsimp only [X] at hi₀; linarith [le_max_right X₀ (d + ε)]
    rw [hu_outside hx hα (Or.inr ⟨i₀, hX₀_lt⟩)]
    refine rteBallisticRadiance_eq_constant hε ?_
    have hsrc : |rteSourcePoint n α i₀.castSucc| ≤ d := abs_rteSourcePoint_castSucc_le hα i₀
    have hcoord : |x i₀.castSucc - rteSourcePoint n α i₀.castSucc| ≤
        ‖x - rteSourcePoint n α‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (x - rteSourcePoint n α) i₀.castSucc
    have htri : |x i₀.castSucc| - |rteSourcePoint n α i₀.castSucc| ≤
        |x i₀.castSucc - rteSourcePoint n α i₀.castSucc| := abs_sub_abs_le_abs_sub _ _
    linarith
  exact ⟨u, hu_sol, hu_uniq, fun x hx hxa α hα ↦ hu_outside hx hα (Or.inl hxa),
    hu_pos_att, hu_unif, hu_far⟩

end Papers.arxiv_2206_11675
