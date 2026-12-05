module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.AdmissiblePotential

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weighted Hilbert Space $E$ and Local Compactness

This module constructs the weighted Hilbert space $E = \{u \in D^{1,2}(\mathbb{R}^N) \mid
\int_{\mathbb{R}^N} V^+(x) u^2\,dx < \infty\}$ of Section 2 (`WeightedD12 N V`), proves its inner
product structure, completeness, continuous embeddings into $D^{1,2}(\mathbb{R}^N)$ and
$L^{2^*}(\mathbb{R}^N)$ with uniform constants under `SatisfiesV1With`, test-function inclusion,
and the weak/local-$L^\sigma$/a.e. compactness theorem.

## Main declarations

* `Papers.arxiv_2212_13300.MemWeightedD12`,
  `Papers.arxiv_2212_13300.memWeightedD12_iff_integrable_pot_mul_sq`,
  `Papers.arxiv_2212_13300.WeightedD12`.
* `Papers.arxiv_2212_13300.WeightedD12.coercivity_d12`,
  `Papers.arxiv_2212_13300.WeightedD12.coercivity_d12_of_satisfiesV1With`,
  `Papers.arxiv_2212_13300.WeightedD12.toD12L`,
  `Papers.arxiv_2212_13300.WeightedD12.toL2StarL`,
  `Papers.arxiv_2212_13300.WeightedD12.norm_toL2Star_sq_le_of_satisfiesV1With`,
  `Papers.arxiv_2212_13300.WeightedD12.ofTestFunctionₗ`.
* `Papers.arxiv_2212_13300.WeightedD12.exists_subseq_weak_and_local_lp_ae`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`), Section 2
  (`\label{E-D12}`, `(2.17)` `\label{conv}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Definition and vector-space operations of `WeightedD12 N V` (`E`) -/

/-- Membership predicate for `E`: `u ∈ D^{1,2}(ℝ^N)` satisfies `∫ max (V x) 0 * u² < ∞`. -/
def MemWeightedD12 (N : ℕ) (hN : 3 ≤ N) (V : RN N → ℝ) (u : D12 N) : Prop :=
  Integrable (fun x ↦ max (V x) 0 * (d12Val hN u x) ^ 2) volume

/-- Unfolding equivalence for `Papers.arxiv_2212_13300.MemWeightedD12`. -/
theorem memWeightedD12_def {N : ℕ} (hN : 3 ≤ N) (V : RN N → ℝ) (u : D12 N) :
    MemWeightedD12 N hN V u ↔
      Integrable (fun x ↦ max (V x) 0 * (d12Val hN u x) ^ 2) volume := by rfl

/-- The weighted Hilbert Sobolev space `E = {u ∈ D^{1,2}(ℝ^N) | ∫ V⁺ u² < ∞}`. -/
@[ext]
structure WeightedD12 (N : ℕ) (V : RN N → ℝ) (hV : IsAdmissiblePot N V) where
  /-- Underlying homogeneous Sobolev element in `D^{1,2}(ℝ^N)`. -/
  toD12 : D12 N
  /-- Weighted `L²(V⁺ dx)` integrability witness. -/
  mem : MemWeightedD12 N hV.dim_ge V toD12

namespace MemWeightedD12

variable {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)

/-- `0 ∈ E`. -/
theorem zero : MemWeightedD12 N hV.dim_ge V 0 :=
  (integrable_zero _ ℝ volume).congr <| (d12Val_zero_ae hV.dim_ge).mono fun _ hx ↦ by simp [hx]

/-- Closure of `MemWeightedD12` under addition. -/
theorem add {u v : D12 N}
    (hu : MemWeightedD12 N hV.dim_ge V u) (hv : MemWeightedD12 N hV.dim_ge V v) :
    MemWeightedD12 N hV.dim_ge V (u + v) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ max (V x) 0 * (d12Val hV.dim_ge (u + v) x) ^ 2) volume :=
    ((hV.continuous.max continuous_const).aestronglyMeasurable).mul
      ((memLp_d12Val hV.dim_ge (u + v)).aestronglyMeasurable.pow 2)
  refine ((hu.const_mul 2).add (hv.const_mul 2)).mono' hmeas ?_
  filter_upwards [d12Val_add_ae hV.dim_ge u v] with x hadd
  rw [hadd, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
  have hsq : (d12Val hV.dim_ge u x + d12Val hV.dim_ge v x) ^ 2 ≤
      2 * (d12Val hV.dim_ge u x) ^ 2 + 2 * (d12Val hV.dim_ge v x) ^ 2 := by
    nlinarith [sq_nonneg (d12Val hV.dim_ge u x - d12Val hV.dim_ge v x)]
  change _ ≤ 2 * (max (V x) 0 * d12Val hV.dim_ge u x ^ 2) +
    2 * (max (V x) 0 * d12Val hV.dim_ge v x ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left hsq (le_max_right (V x) 0)]

/-- Closure of `MemWeightedD12` under negation. -/
theorem neg {u : D12 N} (hu : MemWeightedD12 N hV.dim_ge V u) :
    MemWeightedD12 N hV.dim_ge V (-u) :=
  hu.congr ((d12Val_neg_ae hV.dim_ge u).mono fun _ hx ↦ by simp [hx])

/-- Closure of `MemWeightedD12` under scalar multiplication. -/
theorem smul (c : ℝ) {u : D12 N} (hu : MemWeightedD12 N hV.dim_ge V u) :
    MemWeightedD12 N hV.dim_ge V (c • u) :=
  (hu.const_mul (c ^ 2)).congr ((d12Val_smul_ae hV.dim_ge c u).mono fun _ hx ↦ by
    simp only [hx]; ring)

/-- Pointwise a.e. domination preserves membership in `WeightedD12`. -/
theorem of_abs_le {u w : D12 N} {M : ℝ}
    (hu : MemWeightedD12 N hV.dim_ge V u)
    (hle : ∀ᵐ x, |d12Val hV.dim_ge w x| ≤ M * |d12Val hV.dim_ge u x|) :
    MemWeightedD12 N hV.dim_ge V w := by
  have hmeas : AEStronglyMeasurable (fun x ↦ max (V x) 0 * (d12Val hV.dim_ge w x) ^ 2) volume :=
    ((hV.continuous.max continuous_const).aestronglyMeasurable).mul
      ((memLp_d12Val hV.dim_ge w).aestronglyMeasurable.pow 2)
  refine (hu.const_mul (M ^ 2)).mono' hmeas (hle.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
  have hsq : (d12Val hV.dim_ge w x) ^ 2 ≤ M ^ 2 * (d12Val hV.dim_ge u x) ^ 2 := by
    rw [← sq_abs (d12Val hV.dim_ge w x), ← sq_abs (d12Val hV.dim_ge u x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  change _ ≤ M ^ 2 * (max (V x) 0 * d12Val hV.dim_ge u x ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left hsq (le_max_right (V x) 0)]

end MemWeightedD12

namespace WeightedD12

section VectorSpace

variable {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}

/-- Function representative `u.val : ℝ^N → ℝ` of `u ∈ WeightedD12 N V hV`. -/
@[expose] def val (u : WeightedD12 N V hV) : RN N → ℝ := d12Val hV.dim_ge u.toD12

/-- Unfolding lemma for `WeightedD12.val`. -/
theorem val_def (u : WeightedD12 N V hV) : u.val = d12Val hV.dim_ge u.toD12 := by rfl

/-- Weak gradient representative `u.grad : ℝ^N → ℝ^N` of `u ∈ WeightedD12 N V hV`. -/
@[expose] def grad (u : WeightedD12 N V hV) : RN N → RN N := d12Grad u.toD12

/-- Unfolding lemma for `WeightedD12.grad`. -/
theorem grad_def (u : WeightedD12 N V hV) : u.grad = d12Grad u.toD12 := by rfl

/-- Zero element of `WeightedD12 N V hV`. -/
instance instZero : Zero (WeightedD12 N V hV) where zero := ⟨0, MemWeightedD12.zero hV⟩

/-- Addition on `WeightedD12 N V hV`. -/
instance instAdd : Add (WeightedD12 N V hV) where
  add u v := ⟨u.toD12 + v.toD12, MemWeightedD12.add hV u.mem v.mem⟩

/-- Negation on `WeightedD12 N V hV`. -/
instance instNeg : Neg (WeightedD12 N V hV) where neg u := ⟨-u.toD12, MemWeightedD12.neg hV u.mem⟩

/-- Subtraction on `WeightedD12 N V hV`. -/
instance instSub : Sub (WeightedD12 N V hV) where
  sub u v := ⟨u.toD12 - v.toD12,
    by rw [sub_eq_add_neg]; exact MemWeightedD12.add hV u.mem (MemWeightedD12.neg hV v.mem)⟩

/-- Real scalar multiplication on `WeightedD12 N V hV`. -/
instance instSMulReal : SMul ℝ (WeightedD12 N V hV) where
  smul c u := ⟨c • u.toD12, MemWeightedD12.smul hV c u.mem⟩

/-- Natural scalar multiplication on `WeightedD12 N V hV`. -/
instance instSMulNat : SMul ℕ (WeightedD12 N V hV) where
  smul n u := ⟨n • u.toD12,
    by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact MemWeightedD12.smul hV (n : ℝ) u.mem⟩

/-- Integer scalar multiplication on `WeightedD12 N V hV`. -/
instance instSMulInt : SMul ℤ (WeightedD12 N V hV) where
  smul z u := ⟨z • u.toD12,
    by rw [← Int.cast_smul_eq_zsmul ℝ]; exact MemWeightedD12.smul hV (z : ℝ) u.mem⟩

@[simp] theorem toD12_zero : ((0 : WeightedD12 N V hV).toD12) = 0 := by rfl
@[simp] theorem toD12_add (u v : WeightedD12 N V hV) :
    (u + v).toD12 = u.toD12 + v.toD12 := by rfl
@[simp] theorem toD12_neg (u : WeightedD12 N V hV) : (-u).toD12 = -u.toD12 := by rfl
@[simp] theorem toD12_sub (u v : WeightedD12 N V hV) :
    (u - v).toD12 = u.toD12 - v.toD12 := by rfl
@[simp] theorem toD12_smul (c : ℝ) (u : WeightedD12 N V hV) :
    (c • u).toD12 = c • u.toD12 := by rfl

/-- Injectivity of the projection `WeightedD12.toD12`. -/
theorem toD12_injective : Function.Injective (toD12 (N := N) (V := V) (hV := hV)) :=
  fun _ _ h ↦ WeightedD12.ext h

/-- Additive commutative group instance on `WeightedD12 N V hV`. -/
instance instAddCommGroup : AddCommGroup (WeightedD12 N V hV) :=
  fast_instance% toD12_injective.addCommGroup _ toD12_zero toD12_add toD12_neg toD12_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module instance on `WeightedD12 N V hV`. -/
instance instModule : Module ℝ (WeightedD12 N V hV) :=
  fast_instance% toD12_injective.module ℝ
    { toFun := toD12, map_zero' := toD12_zero, map_add' := toD12_add } toD12_smul

@[simp] theorem val_zero_ae : (0 : WeightedD12 N V hV).val =ᵐ[volume] 0 := d12Val_zero_ae hV.dim_ge
@[simp] theorem grad_zero_ae : (0 : WeightedD12 N V hV).grad =ᵐ[volume] 0 := d12Grad_zero_ae

/-- Almost-everywhere additivity of `WeightedD12.val`. -/
theorem val_add_ae (u v : WeightedD12 N V hV) :
    (u + v).val =ᵐ[volume] fun x ↦ u.val x + v.val x := d12Val_add_ae hV.dim_ge _ _

/-- Almost-everywhere additivity of `WeightedD12.grad`. -/
theorem grad_add_ae (u v : WeightedD12 N V hV) :
    (u + v).grad =ᵐ[volume] fun x ↦ u.grad x + v.grad x := d12Grad_add_ae _ _

/-- Almost-everywhere negation of `WeightedD12.val`. -/
theorem val_neg_ae (u : WeightedD12 N V hV) : (-u).val =ᵐ[volume] fun x ↦ -u.val x :=
  d12Val_neg_ae hV.dim_ge _

/-- Almost-everywhere negation of `WeightedD12.grad`. -/
theorem grad_neg_ae (u : WeightedD12 N V hV) : (-u).grad =ᵐ[volume] fun x ↦ -u.grad x :=
  d12Grad_neg_ae _

/-- Almost-everywhere subtraction of `WeightedD12.val`. -/
theorem val_sub_ae (u v : WeightedD12 N V hV) :
    (u - v).val =ᵐ[volume] fun x ↦ u.val x - v.val x := d12Val_sub_ae hV.dim_ge _ _

/-- Almost-everywhere subtraction of `WeightedD12.grad`. -/
theorem grad_sub_ae (u v : WeightedD12 N V hV) :
    (u - v).grad =ᵐ[volume] fun x ↦ u.grad x - v.grad x := d12Grad_sub_ae _ _

/-- Almost-everywhere scalar multiplication of `WeightedD12.val`. -/
theorem val_smul_ae (c : ℝ) (u : WeightedD12 N V hV) :
    (c • u).val =ᵐ[volume] fun x ↦ c * u.val x := d12Val_smul_ae hV.dim_ge _ _

/-- Almost-everywhere scalar multiplication of `WeightedD12.grad`. -/
theorem grad_smul_ae (c : ℝ) (u : WeightedD12 N V hV) :
    (c • u).grad =ᵐ[volume] fun x ↦ c • u.grad x := d12Grad_smul_ae _ _

/-- `u.val` belongs to `L^{2^*}(ℝ^N)`. -/
theorem memLp_val (u : WeightedD12 N V hV) : MemLp u.val (d12Exp N) volume :=
  memLp_d12Val hV.dim_ge u.toD12

/-- `u.grad` belongs to `L²(ℝ^N, ℝ^N)`. -/
theorem memLp_grad (u : WeightedD12 N V hV) : MemLp u.grad 2 volume :=
  memLp_d12Grad u.toD12

end VectorSpace

/-! ### 2. Hilbert structure, coercivity `(2.3)`, completeness, and continuous embeddings -/

section HilbertAndEmbeddings

private theorem pot_split_eq (r : ℝ) : r = max r 0 - max (-r) 0 := by
  rcases le_or_gt r 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le), sub_zero]

variable {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}

private theorem memLp_sqrtVPos (u : WeightedD12 N V hV) :
    MemLp (fun x ↦ Real.sqrt (max (V x) 0) * u.val x) 2 volume :=
  (memLp_two_iff_integrable_sq
    (((Real.continuous_sqrt.comp (hV.continuous.max continuous_const)).aestronglyMeasurable).mul
      (memLp_d12Val hV.dim_ge u.toD12).aestronglyMeasurable)).mpr
    (((memWeightedD12_def hV.dim_ge V u.toD12).mp u.mem).congr (.of_forall fun x ↦ by
      change max (V x) 0 * u.val x ^ 2 = (Real.sqrt (max (V x) 0) * u.val x) ^ 2
      rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]))

private def sqrtVPosLp (u : WeightedD12 N V hV) :
    Lp ℝ 2 (volume : Measure (RN N)) := (memLp_sqrtVPos u).toLp _

private theorem sqrtVPosLp_ae (u : WeightedD12 N V hV) :
    (sqrtVPosLp u : RN N → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (max (V x) 0) * u.val x := (memLp_sqrtVPos u).coeFn_toLp

private def sqrtVPosLM :
    WeightedD12 N V hV →ₗ[ℝ] Lp ℝ 2 (volume : Measure (RN N)) where
  toFun := sqrtVPosLp
  map_add' u v := Lp.ext <| by
    filter_upwards [sqrtVPosLp_ae (u + v), sqrtVPosLp_ae u, sqrtVPosLp_ae v,
      Lp.coeFn_add (sqrtVPosLp u) (sqrtVPosLp v), val_add_ae u v] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, mul_add]
  map_smul' c u := Lp.ext <| by
    filter_upwards [sqrtVPosLp_ae (c • u), sqrtVPosLp_ae u,
      Lp.coeFn_smul c (sqrtVPosLp u), val_smul_ae c u] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, smul_eq_mul, mul_left_comm]

private theorem norm_sqrtVPosLM_sq (u : WeightedD12 N V hV) :
    ‖sqrtVPosLM u‖ ^ 2 = ∫ x, max (V x) 0 * (u.val x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((sqrtVPosLp_ae u).mono fun x hx ↦ ?_)
  change ((sqrtVPosLp u : _ → ℝ) x) * ((sqrtVPosLp u : _ → ℝ) x) = _
  rw [hx, show Real.sqrt (max (V x) 0) * u.val x * (Real.sqrt (max (V x) 0) * u.val x) =
    Real.sqrt (max (V x) 0) ^ 2 * (u.val x) ^ 2 by ring, Real.sq_sqrt (le_max_right _ _)]

/-- Integrability of `V u v` on `ℝ^N` for `u, v ∈ WeightedD12 N V hV`. -/
theorem integrable_pot_mul_mul (u v : WeightedD12 N V hV) :
    Integrable (fun x ↦ V x * u.val x * v.val x) volume := by
  have hpos : Integrable (fun x ↦ max (V x) 0 * u.val x * v.val x) volume := by
    refine (L2.integrable_inner (sqrtVPosLM u) (sqrtVPosLM v)).congr ?_
    filter_upwards [sqrtVPosLp_ae u, sqrtVPosLp_ae v] with x hu hv
    change (sqrtVPosLp v : _ → ℝ) x * (sqrtVPosLp u : _ → ℝ) x = _
    rw [hu, hv, show Real.sqrt (max (V x) 0) * v.val x * (Real.sqrt (max (V x) 0) * u.val x) =
      Real.sqrt (max (V x) 0) ^ 2 * u.val x * v.val x by ring, Real.sq_sqrt (le_max_right _ _)]
  have hneg : Integrable (fun x ↦ max (-V x) 0 * u.val x * v.val x) volume := by
    have hdom := ((integrable_negPart_pot_mul_sq hV u.toD12).add
      (integrable_negPart_pot_mul_sq hV v.toD12)).div_const 2
    have hmeas : AEStronglyMeasurable (fun x ↦ max (-V x) 0 * u.val x * v.val x) volume :=
      (((hV.continuous.neg.max continuous_const).aestronglyMeasurable).mul
        (memLp_d12Val hV.dim_ge u.toD12).aestronglyMeasurable).mul
        (memLp_d12Val hV.dim_ge v.toD12).aestronglyMeasurable
    refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right _ _)]
    have hab : |u.val x| * |v.val x| ≤ ((u.val x) ^ 2 + (v.val x) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|u.val x| - |v.val x|), sq_abs (u.val x), sq_abs (v.val x)]
    change max (-V x) 0 * |u.val x| * |v.val x| ≤
      (max (-V x) 0 * u.val x ^ 2 + max (-V x) 0 * v.val x ^ 2) / 2
    nlinarith [mul_le_mul_of_nonneg_left hab (le_max_right (-V x) 0)]
  refine (hpos.sub hneg).congr (.of_forall fun x ↦ ?_)
  change max (V x) 0 * u.val x * v.val x - max (-V x) 0 * u.val x * v.val x =
    V x * u.val x * v.val x
  conv_rhs => rw [pot_split_eq (V x)]
  ring

/-- Integrability of the bilinear energy integrand `⟪∇u, ∇v⟫ + V u v`. -/
theorem integrable_inner_add_pot (u v : WeightedD12 N V hV) :
    Integrable (fun x ↦ ⟪u.grad x, v.grad x⟫_ℝ + V x * u.val x * v.val x) volume :=
  ((memLp_d12Grad u.toD12).integrable_inner (memLp_d12Grad v.toD12)).add
    (integrable_pot_mul_mul u v)

/-- Integrability of `‖u.grad x‖²` on `ℝ^N`. -/
theorem integrable_norm_grad_sq (u : WeightedD12 N V hV) :
    Integrable (fun x ↦ ‖u.grad x‖ ^ 2) volume := by
  simpa only [grad_def] using (memLp_d12Grad u.toD12).norm.integrable_sq

/-- Integrability of `V⁺ u²` on `ℝ^N`. -/
theorem integrable_posPart_pot_sq (u : WeightedD12 N V hV) :
    Integrable (fun x ↦ max (V x) 0 * (u.val x) ^ 2) volume := by
  simpa only [val_def] using (memWeightedD12_def hV.dim_ge V u.toD12).mp u.mem

/-- Integrability of `V⁻ u²` on `ℝ^N`. -/
theorem integrable_negPart_pot_sq (u : WeightedD12 N V hV) :
    Integrable (fun x ↦ max (-V x) 0 * (u.val x) ^ 2) volume := by
  simpa only [val_def] using integrable_negPart_pot_mul_sq hV u.toD12

/-- For any admissible potential `V` satisfying `(V_1)`, `MemWeightedD12 N hV.dim_ge V u` is
equivalent to integrability of `V x * u(x)^2` over `ℝ^N` (`main.tex` line 315). -/
theorem memWeightedD12_iff_integrable_pot_mul_sq {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) (u : D12 N) :
    MemWeightedD12 N hV.dim_ge V u ↔
      Integrable (fun x ↦ V x * (d12Val hV.dim_ge u x) ^ 2) volume := by
  have hneg := integrable_negPart_pot_mul_sq hV u
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have hpos := (memWeightedD12_def hV.dim_ge V u).mp hu
    refine (hpos.sub hneg).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply]
    conv_rhs => rw [pot_split_eq (V x)]
    ring
  · refine (memWeightedD12_def hV.dim_ge V u).mpr ((hv.add hneg).congr (.of_forall fun x ↦ ?_))
    simp only [Pi.add_apply]
    nth_rw 1 [pot_split_eq (V x)]
    ring

private theorem integral_self_energy_eq_decomp (u : WeightedD12 N V hV) :
    (∫ x, (⟪u.grad x, u.grad x⟫_ℝ + V x * u.val x * u.val x)) =
      (‖u.toD12‖ ^ 2 + ∫ x, max (V x) 0 * (u.val x) ^ 2) -
        ∫ x, max (-V x) 0 * (u.val x) ^ 2 := by
  have h1 := integrable_norm_grad_sq u
  have h2 := integrable_posPart_pot_sq u
  have hpt1 : (fun x ↦ ⟪u.grad x, u.grad x⟫_ℝ + V x * u.val x * u.val x) =
      (fun x ↦ (‖u.grad x‖ ^ 2 + max (V x) 0 * u.val x ^ 2) -
        max (-V x) 0 * u.val x ^ 2) := by
    ext x; rw [real_inner_self_eq_norm_sq]; have hsp := pot_split_eq (V x); nlinarith
  have hsub := integral_sub (h1.add h2) (integrable_negPart_pot_sq u)
  have hadd := integral_add h1 h2
  have hd12 : ∫ x, ‖u.grad x‖ ^ 2 = ‖u.toD12‖ ^ 2 := (d12_norm_sq_eq_integral u.toD12).symm
  rw [hpt1]
  have hsum_eq : (fun x ↦ ‖u.grad x‖ ^ 2 + max (V x) 0 * u.val x ^ 2) =
      (fun x ↦ ‖u.grad x‖ ^ 2) + fun x ↦ max (V x) 0 * u.val x ^ 2 := rfl
  calc (∫ x, (‖u.grad x‖ ^ 2 + max (V x) 0 * u.val x ^ 2) - max (-V x) 0 * u.val x ^ 2)
      = (∫ x, ((fun y ↦ ‖u.grad y‖ ^ 2) + fun y ↦ max (V y) 0 * u.val y ^ 2) x) -
          ∫ x, max (-V x) 0 * u.val x ^ 2 := hsub
    _ = ((∫ x, ‖u.grad x‖ ^ 2) + ∫ x, max (V x) 0 * u.val x ^ 2) -
          ∫ x, max (-V x) 0 * u.val x ^ 2 := by rw [← hsum_eq, hadd]
    _ = _ := by rw [hd12]

/-- The `InnerProductSpace.Core` structure for `WeightedD12 N V hV`. -/
@[expose, instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (WeightedD12 N V hV) where
  inner u v := ∫ x, (⟪u.grad x, v.grad x⟫_ℝ + V x * u.val x * v.val x)
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [real_inner_comm]; ring)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]; rw [integral_self_energy_eq_decomp]
    have hneg : ∫ x, max (-V x) 0 * (u.val x) ^ 2 ≤
        (1 - hV.coercivityConst) * ‖u.toD12‖ ^ 2 := by
      simpa only [val_def] using integral_negPart_pot_mul_sq_le_default hV u.toD12
    have hpos : 0 ≤ ∫ x, max (V x) 0 * (u.val x) ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)
    linarith [hneg, hpos,
      mul_nonneg hV.coercivityConst_pos.le (sq_nonneg ‖u.toD12‖)]
  definite u hu := by
    change (∫ x, (⟪u.grad x, u.grad x⟫_ℝ + V x * u.val x * u.val x)) = 0 at hu
    rw [integral_self_energy_eq_decomp] at hu
    have hneg : ∫ x, max (-V x) 0 * (u.val x) ^ 2 ≤
        (1 - hV.coercivityConst) * ‖u.toD12‖ ^ 2 := by
      simpa only [val_def] using integral_negPart_pot_mul_sq_le_default hV u.toD12
    have hpos : 0 ≤ ∫ x, max (V x) 0 * (u.val x) ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)
    have hnsq : ‖u.toD12‖ ^ 2 ≤ 0 := by
      by_contra hgt; rw [not_le] at hgt
      linarith [mul_pos hV.coercivityConst_pos hgt]
    exact toD12_injective (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnsq (sq_nonneg _))))
  add_left u v w := by
    rw [← integral_add (integrable_inner_add_pot u w) (integrable_inner_add_pot v w)]
    refine integral_congr_ae ?_
    filter_upwards [grad_add_ae u v, val_add_ae u v] with x hgx hvx
    change ⟪(u + v).grad x, w.grad x⟫_ℝ + V x * (u + v).val x * w.val x =
      (⟪u.grad x, w.grad x⟫_ℝ + V x * u.val x * w.val x) +
        (⟪v.grad x, w.grad x⟫_ℝ + V x * v.val x * w.val x)
    rw [hgx, hvx, inner_add_left]; ring
  smul_left u v r := by
    simp only [conj_trivial, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [grad_smul_ae r u, val_smul_ae r u] with x hgx hvx
    change ⟪(r • u).grad x, v.grad x⟫_ℝ + V x * (r • u).val x * v.val x =
      r * (⟪u.grad x, v.grad x⟫_ℝ + V x * u.val x * v.val x)
    rw [hgx, hvx, real_inner_smul_left]; ring

/-- Normed additive commutative group structure on `WeightedD12 N V hV`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedD12 N V hV) :=
  fast_instance% @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedD12 N V hV) _ _ _ innerCore

/-- Real inner product space structure on `WeightedD12 N V hV`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (WeightedD12 N V hV) :=
  fast_instance% @InnerProductSpace.ofCore ℝ (WeightedD12 N V hV) _ _ _ innerCore.toCore

/-- Inner product formula `⟪u, v⟫ = ∫ (⟪∇u, ∇v⟫ + V u v)` on `WeightedD12 N V hV`. -/
theorem inner_eq_integral (u v : WeightedD12 N V hV) :
    ⟪u, v⟫_ℝ = ∫ x, (⟪u.grad x, v.grad x⟫_ℝ + V x * u.val x * v.val x) := by rfl

/-- Squared norm formula `‖u‖² = ∫ (‖∇u‖² + V u²)` on `WeightedD12 N V hV`. -/
theorem norm_sq_eq_integral (u : WeightedD12 N V hV) :
    ‖u‖ ^ 2 = ∫ x, (‖u.grad x‖ ^ 2 + V x * (u.val x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]; ring)

/-- Decomposition `‖u‖² = ‖u.toD12‖² + ∫ V⁺ u² - ∫ V⁻ u²`. -/
theorem norm_sq_eq_decomp (u : WeightedD12 N V hV) :
    ‖u‖ ^ 2 = (‖u.toD12‖ ^ 2 + ∫ x, max (V x) 0 * (u.val x) ^ 2) -
      ∫ x, max (-V x) 0 * (u.val x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]; exact integral_self_energy_eq_decomp u

/-- **Coercivity (2.3)**:
`(1 - α |{V < 0}|^{2/N} / S) * ∫ ‖∇u‖² ≤ ‖u‖²`. -/
theorem coercivity_d12 (u : WeightedD12 N V hV) :
    hV.coercivityConst * ‖u.toD12‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_decomp]
  have hneg : ∫ x, max (-V x) 0 * (u.val x) ^ 2 ≤
      (1 - hV.coercivityConst) * ‖u.toD12‖ ^ 2 := by
    simpa only [val_def] using integral_negPart_pot_mul_sq_le_default hV u.toD12
  have hpos : 0 ≤ ∫ x, max (V x) 0 * (u.val x) ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)
  linarith [hneg, hpos]

/-- Explicit-`α` coercivity `(1 - α |{V < 0}|^{2/N} / S) ∫ ‖∇u‖² ≤ ‖u‖²`. -/
theorem coercivity_d12_of_alpha {α : ℝ} (hα0 : 0 ≤ α) (hαV : ∀ x, V x < 0 → -α ≤ V x)
    (u : WeightedD12 N V hV) :
    (1 - α * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) *
      TauCeti.sharpSobolevConst N 2 ^ 2) * ∫ x, ‖u.grad x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  change _ * ∫ x, ‖d12Grad u.toD12 x‖ ^ 2 ≤ _
  rw [← d12_norm_sq_eq_integral u.toD12, norm_sq_eq_decomp]
  have hneg : ∫ x, max (-V x) 0 * (u.val x) ^ 2 ≤
      α * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) *
        TauCeti.sharpSobolevConst N 2 ^ 2 * ‖u.toD12‖ ^ 2 := by
    simpa only [val_def] using integral_negPart_pot_mul_sq_le hV hα0 hαV u.toD12
  have hpos : 0 ≤ ∫ x, max (V x) 0 * (u.val x) ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)
  linarith [hneg, hpos]

/-- Potential-independent coercivity `(1 - α ω^{2/N} / S) ‖u.toD12‖² ≤ ‖u‖²` under
`SatisfiesV1With`. -/
theorem coercivity_d12_of_satisfiesV1With {x₀ : RN N} {r₀ V_inf α volBd : ℝ}
    (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd) (u : WeightedD12 N V hV) :
    (1 - α * volBd ^ ((2 : ℝ) / (N : ℝ)) / bestSobolevConst N) * ‖u.toD12‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rcases hVW with ⟨_, _, _, _, hα0, _, _, hvol_le, hαV, _⟩
  have h1 := coercivity_d12_of_alpha hα0 hαV u
  change _ * ∫ x, ‖d12Grad u.toD12 x‖ ^ 2 ≤ _ at h1
  rw [← d12_norm_sq_eq_integral u.toD12] at h1
  have hrpow : (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) ≤
      volBd ^ ((2 : ℝ) / (N : ℝ)) :=
    Real.rpow_le_rpow measureReal_nonneg (by simpa only [negPotSet_def] using hvol_le)
      (by positivity)
  have hcoef : 1 - α * volBd ^ ((2 : ℝ) / (N : ℝ)) / bestSobolevConst N ≤
      1 - α * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) *
        TauCeti.sharpSobolevConst N 2 ^ 2 := by
    rw [div_eq_mul_inv, inv_bestSobolevConst_eq]
    have hmul : α * (volume.real {x | V x < 0}) ^ ((2 : ℝ) / (N : ℝ)) *
          TauCeti.sharpSobolevConst N 2 ^ 2 ≤
        α * volBd ^ ((2 : ℝ) / (N : ℝ)) * TauCeti.sharpSobolevConst N 2 ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hα0) (sq_nonneg _)
    linarith
  exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans h1

/-- Estimate `∫ V⁺ u² ≤ ‖u‖²` on `WeightedD12 N V hV`. -/
theorem integral_posPart_pot_sq_le (u : WeightedD12 N V hV) :
    ∫ x, max (V x) 0 * (u.val x) ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_decomp]
  have hneg : ∫ x, max (-V x) 0 * (u.val x) ^ 2 ≤
      (1 - hV.coercivityConst) * ‖u.toD12‖ ^ 2 := by
    simpa only [val_def] using integral_negPart_pot_mul_sq_le_default hV u.toD12
  have h2 : 0 ≤ hV.coercivityConst * ‖u.toD12‖ ^ 2 :=
    mul_nonneg hV.coercivityConst_pos.le (sq_nonneg _)
  linarith [hneg, h2]

/-- Continuous linear embedding `WeightedD12 N V hV →L[ℝ] D12 N`. -/
@[expose] def toD12L : WeightedD12 N V hV →L[ℝ] D12 N :=
  LinearMap.mkContinuous { toFun := toD12, map_add' := toD12_add, map_smul' := toD12_smul }
    (Real.sqrt hV.coercivityConst⁻¹) fun u ↦ by
      have hc := hV.coercivityConst_pos
      have hsq : ‖u.toD12‖ ^ 2 ≤
          (Real.sqrt hV.coercivityConst⁻¹ * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
        exact (le_inv_mul_iff₀ hc).mpr (coercivity_d12 u)
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Evaluation of `WeightedD12.toD12L`. -/
theorem toD12L_apply (u : WeightedD12 N V hV) : toD12L u = u.toD12 := by rfl

private def sqrtVPosCLM :
    WeightedD12 N V hV →L[ℝ] Lp ℝ 2 (volume : Measure (RN N)) :=
  sqrtVPosLM.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    exact le_of_sq_le_sq ((norm_sqrtVPosLM_sq u).le.trans (integral_posPart_pot_sq_le u))
      (norm_nonneg u)

private theorem sqrtVPosCLM_apply (u : WeightedD12 N V hV) : sqrtVPosCLM u = sqrtVPosLM u := rfl

/-- Completeness of the weighted Hilbert space `WeightedD12 N V hV`. -/
instance instCompleteSpace : CompleteSpace (WeightedD12 N V hV) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete (toD12L.uniformContinuous.comp_cauchySeq hu)
  have hval := ((d12ValL hV.dim_ge).continuous.tendsto w₀).comp hw₀
  obtain ⟨g₀, hg₀⟩ :=
    cauchySeq_tendsto_of_complete (sqrtVPosCLM.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨φ, hφ, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg₀.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂volume, ∀ k : ℕ,
      (sqrtVPosLp (u (φ (ψ k))) : _ → ℝ) x = Real.sqrt (max (V x) 0) * (u (φ (ψ k))).val x :=
    ae_all_iff.mpr fun k ↦ sqrtVPosLp_ae (u (φ (ψ k)))
  have hg₀_ae :
      (g₀ : _ → ℝ) =ᵐ[volume] fun x ↦ Real.sqrt (max (V x) 0) * d12Val hV.dim_ge w₀ x := by
    filter_upwards [ae_volume_of_restrict_top hφ_ae, hψ_ae, hall] with x hx_w hx_g hx_eq
    exact tendsto_nhds_unique hx_g
      (((hx_w.comp hψ.tendsto_atTop).const_mul (Real.sqrt (max (V x) 0))).congr
        fun k ↦ (hx_eq k).symm)
  have hint_w₀ : MemWeightedD12 N hV.dim_ge V w₀ := by
    rw [memWeightedD12_def]
    refine (Lp.memLp g₀).integrable_sq.congr ?_
    filter_upwards [hg₀_ae] with x hx; rw [hx, mul_pow, Real.sq_sqrt (le_max_right _ _)]
  let u₀ : WeightedD12 N V hV := ⟨w₀, hint_w₀⟩
  have hsqrt_u₀ : sqrtVPosLM u₀ = g₀ := Lp.ext ((sqrtVPosLp_ae u₀).trans hg₀_ae.symm)
  refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq_le : ∀ n : ℕ, ‖u n - u₀‖ ^ 2 ≤
      ‖(u n).toD12 - w₀‖ ^ 2 + ‖sqrtVPosLM (u n) - g₀‖ ^ 2 := fun n ↦ by
    have hnsq : ‖sqrtVPosLM (u n) - g₀‖ ^ 2 = ∫ x, max (V x) 0 * ((u n - u₀).val x) ^ 2 := by
      rw [← hsqrt_u₀, ← map_sub]; exact norm_sqrtVPosLM_sq (u n - u₀)
    rw [norm_sq_eq_decomp, toD12_sub, hnsq]
    exact sub_le_self _ (integral_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _))
  have hw₀_zero : Tendsto (fun n ↦ ‖(u n).toD12 - w₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, toD12L_apply, zero_pow two_ne_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hw₀).pow 2
  have hg₀_zero : Tendsto (fun n ↦ ‖sqrtVPosLM (u n) - g₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sqrtVPosCLM_apply, zero_pow two_ne_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hg₀).pow 2
  have hsq_zero : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le (by simpa using hw₀_zero.add hg₀_zero)
  exact ((Real.continuous_sqrt.tendsto 0).comp hsq_zero |>.congr fun n ↦
    Real.sqrt_sq (norm_nonneg _)).trans (by simp)

/-- Continuous Sobolev embedding `WeightedD12 N V hV →L[ℝ] L^{2^*}(ℝ^N)`. -/
@[expose] def toL2StarL :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
    WeightedD12 N V hV →L[ℝ] Lp ℝ (d12Exp N) (volume.restrict ((⊤ : Opens (RN N)) : Set (RN N))) :=
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  (d12ValL hV.dim_ge).comp toD12L

/-- Evaluation of `WeightedD12.toL2StarL`. -/
theorem toL2StarL_apply (u : WeightedD12 N V hV) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
    toL2StarL u = d12ValL hV.dim_ge u.toD12 := by rfl

/-- `L^{2^*}` embedding bound `‖toL2StarL u‖² ≤ S⁻¹ (hV.coercivityConst)⁻¹ ‖u‖²`. -/
theorem norm_toL2Star_sq_le (u : WeightedD12 N V hV) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
    ‖toL2StarL u‖ ^ 2 ≤
      TauCeti.sharpSobolevConst N 2 ^ 2 * hV.coercivityConst⁻¹ * ‖u‖ ^ 2 := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  rw [toL2StarL_apply]
  have h2 := (le_inv_mul_iff₀ hV.coercivityConst_pos).mpr (coercivity_d12 u)
  calc ‖d12ValL hV.dim_ge u.toD12‖ ^ 2
      ≤ TauCeti.sharpSobolevConst N 2 ^ 2 * ‖u.toD12‖ ^ 2 := d12_sobolev_sq hV.dim_ge u.toD12
    _ ≤ TauCeti.sharpSobolevConst N 2 ^ 2 * (hV.coercivityConst⁻¹ * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- Potential-independent `L^{2^*}` bound `(S - α ω^{2/N}) ‖toL2StarL u‖² ≤ ‖u‖²` under
`SatisfiesV1With`. -/
theorem norm_toL2Star_sq_le_of_satisfiesV1With {x₀ : RN N} {r₀ V_inf α volBd : ℝ}
    (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd) (u : WeightedD12 N V hV) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
    (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ))) * ‖toL2StarL u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  have hS := bestSobolevConst_pos hV.dim_ge
  have hsub_pos : 0 < bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)) :=
    sub_pos.mpr hVW.2.2.2.2.2.2.2.2.2
  have hsob := d12_sobolev_sq hV.dim_ge u.toD12
  rw [← inv_bestSobolevConst_eq N] at hsob
  have hd12 : bestSobolevConst N * ‖d12ValL hV.dim_ge u.toD12‖ ^ 2 ≤ ‖u.toD12‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsob hS.le
    rwa [← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul] at hmul
  have hcoerc := coercivity_d12_of_satisfiesV1With hVW u
  have hfactor : 1 - α * volBd ^ ((2 : ℝ) / (N : ℝ)) / bestSobolevConst N =
      (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ))) / bestSobolevConst N := by
    field_simp [hS.ne']
  rw [toL2StarL_apply]
  calc (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ))) * ‖d12ValL hV.dim_ge u.toD12‖ ^ 2
      = ((bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ))) / bestSobolevConst N) *
          (bestSobolevConst N * ‖d12ValL hV.dim_ge u.toD12‖ ^ 2) := by
            field_simp [hS.ne']
    _ ≤ (1 - α * volBd ^ ((2 : ℝ) / (N : ℝ)) / bestSobolevConst N) * ‖u.toD12‖ ^ 2 := by
          rw [hfactor]
          exact mul_le_mul_of_nonneg_left hd12 (div_pos hsub_pos hS).le
    _ ≤ ‖u‖ ^ 2 := hcoerc

/-- `L^{2^*}` norm power identity `‖toL2StarL u‖^{2^*} = ∫ |u.val|^{2^*}`. -/
theorem l2star_norm_rpow_eq_integral (u : WeightedD12 N V hV) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
    ‖toL2StarL u‖ ^ (TauCeti.sobolevConjugate N 2) =
      ∫ x, |u.val x| ^ (TauCeti.sobolevConjugate N 2) :=
  d12_l2star_norm_rpow hV.dim_ge u.toD12

end HilbertAndEmbeddings

section TestFunctions

variable {N : ℕ} {V : RN N → ℝ}

/-- Linear inclusion of smooth compactly supported test functions
`𝓓(⊤, ℝ) →ₗ[ℝ] WeightedD12 N V hV`. -/
@[expose] def ofTestFunctionₗ (hV : IsAdmissiblePot N V) :
    𝓓((⊤ : Opens (RN N)), ℝ) →ₗ[ℝ] WeightedD12 N V hV where
  toFun φ := ⟨TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ, by
    rw [memWeightedD12_def]
    have hcpt : HasCompactSupport (fun x ↦ (φ : _ → ℝ) x ^ 2) :=
      φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    have hcont : Continuous (fun x ↦ max (V x) (0 : ℝ) * (φ : _ → ℝ) x ^ 2) :=
      (hV.continuous.max continuous_const).mul (φ.continuous.pow 2)
    have hint : Integrable (fun x ↦ max (V x) (0 : ℝ) * (φ : _ → ℝ) x ^ 2) volume :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.mul_left hcpt)
    exact hint.congr ((d12Val_ofTestFunctionₗ_ae hV.dim_ge φ).mono fun x hx ↦ by
      dsimp only; rw [hx])⟩
  map_add' φ ψ := WeightedD12.ext (map_add _ φ ψ)
  map_smul' c φ := WeightedD12.ext (map_smul _ c φ)

@[simp] theorem toD12_ofTestFunctionₗ {hV : IsAdmissiblePot N V}
    (φ : 𝓓((⊤ : Opens (RN N)), ℝ)) :
    (ofTestFunctionₗ hV φ).toD12 =
      TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ := by rfl

/-- Representative of `WeightedD12.ofTestFunctionₗ hV φ` equals `φ` a.e. -/
theorem val_ofTestFunctionₗ_ae (hV : IsAdmissiblePot N V) (φ : 𝓓((⊤ : Opens (RN N)), ℝ)) :
    (ofTestFunctionₗ hV φ).val =ᵐ[volume] (φ : _ → ℝ) :=
  d12Val_ofTestFunctionₗ_ae hV.dim_ge φ

/-- Weak gradient representative of `WeightedD12.ofTestFunctionₗ hV φ` equals `∇φ` a.e. -/
theorem grad_ofTestFunctionₗ_ae (hV : IsAdmissiblePot N V) (φ : 𝓓((⊤ : Opens (RN N)), ℝ)) :
    (ofTestFunctionₗ hV φ).grad =ᵐ[volume] ∇ (φ : _ → ℝ) :=
  d12Grad_ofTestFunctionₗ_ae φ

end TestFunctions

/-! ### 3. Compactness `(2.17)` -/

section Compactness

variable {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}

/-- **Equation**: every bounded sequence in `WeightedD12 N V hV` admits a
subsequence converging weakly in `WeightedD12 N V hV`, strongly in `L^σ(K)` on every compact
`K ⊆ ℝ^N` for every `1 ≤ σ < 2^*`, and almost everywhere on `ℝ^N`. -/
theorem exists_subseq_weak_and_local_lp_ae {u : ℕ → WeightedD12 N V hV} {C : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (u₀ : WeightedD12 N V hV) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ v : WeightedD12 N V hV, Tendsto (fun n ↦ ⟪u (φ n), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) ∧
      (∀ K : Set (RN N), IsCompact K → ∀ σ : ℝ,
        1 ≤ σ → σ < TauCeti.sobolevConjugate N 2 →
          Tendsto (fun n ↦ eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x)
            (ENNReal.ofReal σ) (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ᵐ x, Tendsto (fun n ↦ (u (φ n)).val x) atTop (𝓝 (u₀.val x))) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  obtain ⟨u₀, _, φ₁, hφ₁, hweak₁⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hu
  have hweak_d12 : Tendsto (fun n ↦ toWeakSpace ℝ (D12 N) ((u (φ₁ n)).toD12)) atTop
      (𝓝 (toWeakSpace ℝ (D12 N) u₀.toD12)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak₁ ⊢
    intro f; simpa only [ContinuousLinearMap.comp_apply, toD12L_apply] using hweak₁ (f.comp toD12L)
  obtain ⟨hloc2, φ₂, hφ₂, hae⟩ := TauCeti.D1p0.exists_subseq_local_lp_and_ae_tendsto
    (mu := volume) (E := RN N) (by norm_num : (1 : ℝ≥0∞) < 2) d12Exp_ne_top
    (d12Exp_eq hV.dim_ge) hweak_d12
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  refine ⟨u₀, φ, hφ₁.comp hφ₂, fun v ↦ ?_, ?_, hae⟩
  · have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (hweak₁.comp hφ₂.tendsto_atTop)) (innerSL ℝ v)
    simpa only [φ, Function.comp_apply, innerSL_apply_apply, real_inner_comm] using hev
  intro K hK σ hσ1 hσ_lt
  let _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hloc2_sub : Tendsto (fun n ↦ eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x) 2
      (volume.restrict K)) atTop (𝓝 0) := (hloc2 K hK).comp hφ₂.tendsto_atTop
  have hmeas_diff : ∀ n, AEStronglyMeasurable (fun x ↦ (u (φ n)).val x - u₀.val x)
      (volume.restrict K) := fun n ↦
    ((memLp_d12Val hV.dim_ge _).aestronglyMeasurable.sub
      (memLp_d12Val hV.dim_ge _).aestronglyMeasurable).mono_measure Measure.restrict_le_self
  rcases le_or_gt σ 2 with hσ2 | hσ2
  · have hle_2 : ENNReal.ofReal σ ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hσ2
    have hK_fin : (volume.restrict K univ) ^ (1 / (ENNReal.ofReal σ).toReal -
        1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ?_)
        (by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top.ne)
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofNat]
      exact one_div_le_one_div_of_le (zero_lt_one.trans_le hσ1) hσ2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hloc2_sub (Or.inr hK_fin)) (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle_2 (hmeas_diff n)
  · have h2_star := two_lt_sobolevConjugate_two hV.dim_ge
    let θ : ℝ := (1 / 2 - 1 / σ) / (1 / 2 - 1 / TauCeti.sobolevConjugate N 2)
    have hdenom : 0 < 1 / (2 : ℝ) - 1 / TauCeti.sobolevConjugate N 2 :=
      sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two h2_star)
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hσ2)) hdenom
    have hθ1 : θ < 1 := (div_lt_one hdenom).mpr
      (sub_lt_sub_left (one_div_lt_one_div_of_lt (by linarith) hσ_lt) _)
    have h_inv_eq : (ENNReal.ofReal σ)⁻¹ =
        ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (d12Exp N)⁻¹ := by
      have h_real : 1 / σ = (1 - θ) * (1 / 2) + θ * (1 / TauCeti.sobolevConjugate N 2) := by
        dsimp only [θ]; field_simp [hdenom.ne']; ring
      have h2_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat, one_div]
      have hstar_eq : (d12Exp N)⁻¹ = ENNReal.ofReal (1 / TauCeti.sobolevConjugate N 2) := by
        rw [d12Exp_def, one_div, ENNReal.ofReal_inv_of_pos (zero_lt_two.trans h2_star)]
      rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← one_div, h_real, h2_eq, hstar_eq,
        ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1.le) (by positivity))
          (mul_nonneg hθ0.le (by positivity)),
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1.le), ← ENNReal.ofReal_mul hθ0.le]
    let B : ℝ≥0∞ := ENNReal.ofReal (2 * (TauCeti.sharpSobolevConst N 2 * ‖toD12L (hV := hV)‖ *
      max C 0 + ‖d12ValL hV.dim_ge u₀.toD12‖))
    have h_eLp_star : ∀ n, eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x) (d12Exp N)
        (volume.restrict K) ≤ B := fun n ↦ by
      have htri : eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x) (d12Exp N) (volume.restrict K) ≤
          eLpNorm (d12Val hV.dim_ge (u (φ n)).toD12) (d12Exp N) volume +
            eLpNorm (d12Val hV.dim_ge u₀.toD12) (d12Exp N) volume :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_sub_le (one_le_d12Exp hV.dim_ge))
      have hn1 : ∀ w : D12 N, eLpNorm (d12Val hV.dim_ge w) (d12Exp N) volume =
          ‖d12ValL hV.dim_ge w‖ₑ := fun w ↦ by
        rw [Lp.eNorm_def]; exact congrArg (fun ν ↦ eLpNorm _ _ ν) (restrict_top_eq N).symm
      rw [hn1, hn1, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at htri
      refine htri.trans (ENNReal.ofReal_le_ofReal ?_)
      have hS_pos := (TauCeti.sharpSobolevConst_pos one_lt_two
        (two_lt_cast_of_three_le hV.dim_ge)).le
      have hsob_n : ‖d12ValL hV.dim_ge (u (φ n)).toD12‖ ≤
          TauCeti.sharpSobolevConst N 2 * ‖(u (φ n)).toD12‖ := by
        have hsq := d12_sobolev_sq hV.dim_ge (u (φ n)).toD12
        rw [← mul_pow] at hsq; exact le_of_sq_le_sq hsq (mul_nonneg hS_pos (norm_nonneg _))
      have hd12_n : ‖(u (φ n)).toD12‖ ≤ ‖toD12L (hV := hV)‖ * max C 0 :=
        (toD12L.le_opNorm (u (φ n))).trans (mul_le_mul_of_nonneg_left
          ((hu (φ n)).trans (le_max_left _ _)) (norm_nonneg _))
      have h_le1 : ‖d12ValL hV.dim_ge (u (φ n)).toD12‖ ≤
          TauCeti.sharpSobolevConst N 2 * ‖toD12L (hV := hV)‖ * max C 0 :=
        hsob_n.trans (by nlinarith [mul_le_mul_of_nonneg_left hd12_n hS_pos])
      linarith [norm_nonneg (d12ValL hV.dim_ge u₀.toD12),
        show 0 ≤ TauCeti.sharpSobolevConst N 2 * ‖toD12L (hV := hV)‖ * max C 0 by positivity]
    have hpow2 : Tendsto (fun n ↦ eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x) 2
        (volume.restrict K) ^ (1 - θ)) atTop (𝓝 0) := by
      rw [← ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ1)]
      exact (ENNReal.continuous_rpow_const (y := 1 - θ)).continuousAt.tendsto.comp hloc2_sub
    have hmul : Tendsto (fun n ↦ eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x) 2
        (volume.restrict K) ^ (1 - θ) * B ^ θ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hpow2
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ0.le ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun n ↦ (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ0.le, hθ1.le⟩ h_inv_eq).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (h_eLp_star n) hθ0.le) bot_le

end Compactness

end WeightedD12

end Papers.arxiv_2212_13300

end
