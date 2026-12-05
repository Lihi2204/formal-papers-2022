module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graeme W. Milton, Mihai Putinar, "A theory
   of composites perspective on matrix valued Stieltjes functions", arXiv:2206.02926,
   https://arxiv.org/abs/2206.02926, DOI: https://doi.org/10.1016/j.exmath.2022.12.005. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2206_02926.StieltjesCharacterization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Full Rational Two-Kernel Characterization & Analytic Stieltjes Converse

Removes the pre-assumed partial-fraction representation from **Corollary 4.2** and
**Proposition 4.1** in `StieltjesCharacterization.lean`.

## Main declarations

* `Papers.«arxiv-2206.02926».evalRatMatrix`: evaluation `(q(z))⁻¹ • P(z)` of `P(z) / q(z)`.
* `Papers.«arxiv-2206.02926».exists_classGRep_of_rational_two_kernel_pos`: full converse of
  **Corollary 4.2** (`RationalFunction11.tex`, lines 832–835).
* `Papers.«arxiv-2206.02926».isInClassG_of_reduced_rational_two_kernel_pos` and
  `Papers.«arxiv-2206.02926».isInClassG_iff_two_kernel_pos_of_reduced_rational`: full
  `IsInClassG` characterization for reduced rational functions.
* `Papers.«arxiv-2206.02926».exists_rationalStieltjesRep_of_analytic_props` and
  `Papers.«arxiv-2206.02926».isInClassG_iff_div_z_analytic_stieltjes_of_reduced_rational`: full
  analytic converse and equivalence of **Proposition 4.1** (`RationalFunction11.tex`, lines
  815–828).
-/

public section

namespace Papers.arxiv_2206_02926

open scoped ComplexOrder Matrix
open Filter Topology
open Complex (I exp ofReal_ne_zero ofReal_re ofReal_im ofReal_div ofReal_neg ofReal_pow ofReal_inv
  ofReal_zero ofReal_sum im_ofReal_mul re_ofReal_mul continuous_im continuous_re continuous_ofReal
  exp_ne_zero exp_ofReal_mul_I_re exp_ofReal_mul_I_im star_def conj_re conj_im conj_ofReal conj_I
  im_sum re_sum nonneg_iff inv_I I_ne_zero I_sq I_mul_im add_re add_im sub_re sub_im mul_re mul_im
  neg_re neg_im)

/-- Evaluation `q(z)⁻¹ • P(z)` of a matrix-valued rational function `P(z) / q(z)`. -/
@[expose] noncomputable def evalRatMatrix {n : Type*} (P : Matrix n n (Polynomial ℂ))
    (q : Polynomial ℂ) (z : ℂ) : Matrix n n ℂ :=
  (q.eval z)⁻¹ • P.map (Polynomial.eval z)

theorem evalRatMatrix_def {n : Type*} (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ)
    (z : ℂ) : evalRatMatrix P q z = (q.eval z)⁻¹ • P.map (Polynomial.eval z) := rfl

section Helpers

private lemma tend_sum {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) (f : ι → α → E) (c : ι → E)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tend_invC : Tendsto (fun R : ℝ => (R : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
    (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero

private lemma tend_real0 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) :=
  (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tend_ray0 (a u : ℂ) : Tendsto (fun r : ℝ => a + (r : ℂ) * u) (𝓝[>] 0) (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).add (tend_real0.mul (tendsto_const_nhds (x := u)))

private lemma tend_lin_top (S : Finset ℂ) (r : ℂ → ℝ) :
    Tendsto (fun x : ℝ => ∑ a ∈ S, r a / (x - a.re)) atTop (𝓝 0) := by
  simpa using tend_sum (l := atTop) S (fun a (x : ℝ) => r a / (x - a.re)) (fun _ => 0) fun a _ =>
    by simpa [div_eq_mul_inv, Function.comp_def, sub_eq_add_neg] using
      (tendsto_const_nhds (x := r a)).mul (tendsto_inv_atTop_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a.re))))

private lemma tend_cplx_top (L : Finset ℝ) (γ : ℝ → ℂ) :
    Tendsto (fun R : ℝ => ∑ μ ∈ L, γ μ * ((R : ℂ) + (μ : ℂ))⁻¹) atTop (𝓝 0) := by
  simpa using tend_sum (l := atTop) L (fun μ (R : ℝ) => γ μ * ((R : ℂ) + (μ : ℂ))⁻¹)
    (fun _ => 0) fun μ _ => by
      have hsub : Tendsto (fun R : ℝ => (1 : ℂ) + (μ : ℂ) * (R : ℂ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_const_nhds.mul tend_invC)
      have hm := (tendsto_const_nhds (x := γ μ)).mul (tend_invC.mul (hsub.inv₀ one_ne_zero))
      simp only [inv_one, mul_one, mul_zero] at hm
      refine hm.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
      dsimp only; rw [← mul_inv]; congr 2
      rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (ofReal_ne_zero.mpr hR.ne'), mul_one]

private lemma ofReal_sub_real {a : ℂ} (ha : a.im = 0) (x : ℝ) :
    (x : ℂ) - a = ((x - a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [ha])

private lemma neg_of_im_zero {a : ℂ} (ha : a.im = 0) : -a = ((-a.re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [ha])

private lemma ne_star_im {z : ℂ} (hz : z.im ≠ 0) : z ≠ star z :=
  fun h0 => hz (by simp [Complex.ext_iff] at h0; linarith)

private lemma exp_inv_pow_eq (θ : ℝ) (m : ℕ) :
    (exp ((θ : ℂ) * I))⁻¹ ^ m = exp (((-(m * θ) : ℝ) : ℂ) * I) := by
  simp only [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma im_mul_exp_eq (w : ℂ) (α : ℝ) :
    (w * exp ((α : ℂ) * I)).im = w.im * Real.cos α + w.re * Real.sin α := by
  rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; ring

private noncomputable def pfVal (a₁ a₀ : ℝ) (S : Finset ℂ) (c : ℂ → ℝ) (z : ℂ) : ℂ :=
  (a₁ : ℂ) * z + (a₀ : ℂ) + ∑ a ∈ S, (c a : ℂ) / (z - a)

private lemma cont_pf {a₁ a₀ : ℝ} {S : Finset ℂ} {c : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) :
    ContinuousAt (pfVal a₁ a₀ S c) z :=
  ((continuous_const.mul continuous_id).add continuous_const).continuousAt.add <|
    tend_sum S _ _ fun _ ha => tendsto_const_nhds.div
      (continuous_id.sub continuous_const).continuousAt (sub_ne_zero.mpr fun h => hz (h ▸ ha))

private lemma cont_rep {n : Type*} [Fintype n] {d : ℕ} (rep : ClassGRep n d)
    {z : ℂ} (hz : z ∉ rep.poleSet) (i j : n) : ContinuousAt (fun w => rep.eval w i j) z := by
  simp only [ClassGRep.eval_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  exact ((continuous_id.mul continuous_const).add continuous_const).continuousAt.sub <|
    tend_sum _ _ _ fun k _ => ((continuous_id.add continuous_const).continuousAt.inv₀
      fun h0 => hz ⟨k, (eq_neg_of_add_eq_zero_left h0).symm⟩).mul continuousAt_const

private lemma qf_pol {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (i j : n) :
    let e : n → n → ℂ := fun k => Pi.single k (1 : ℂ)
    (4 : ℂ) * M i j = (star (e i + e j) ⬝ᵥ M *ᵥ (e i + e j)) -
      (star (e i - e j) ⬝ᵥ M *ᵥ (e i - e j)) -
      I * (star (e i + I • e j) ⬝ᵥ M *ᵥ (e i + I • e j)) +
      I * (star (e i - I • e j) ⬝ᵥ M *ᵥ (e i - I • e j)) := by
  intro e
  have h1 : ∀ a b : ℂ, star (a • e i + b • e j) ⬝ᵥ M *ᵥ (a • e i + b • e j) =
      star a * a * M i i + star a * b * M i j + star b * a * M j i + star b * b * M j j := by
    intro a b
    have hs : ∀ x : n, (∑ y : n, M x y * (a * e i y + b * e j y)) = a * M x i + b * M x j :=
      fun x => by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (M x _), ← Finset.mul_sum]
        simp [e, Pi.single_apply]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      star_add, star_mul']
    simp_rw [hs, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp [e, Pi.single_apply]; ring
  have he1 := h1 1 1; have he2 := h1 1 (-1); have he3 := h1 1 I; have he4 := h1 1 (-I)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, star_one, star_neg, star_def, conj_I]
    at he1 he2 he3 he4
  rw [he1, he2, he3, he4]
  apply Complex.ext <;> simp [add_re, add_im, sub_re, sub_im, mul_re, mul_im] <;> ring

private lemma star_dot_mv {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
  calc star v ⬝ᵥ (Mᴴ *ᵥ v) = (star v ᵥ* Mᴴ) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = star (M *ᵥ v) ⬝ᵥ star (star v) := by rw [Matrix.star_mulVec, star_star]
    _ = star (star v ⬝ᵥ (M *ᵥ v)) := by simp [dotProduct, mul_comm]

private lemma herm_of_im0 {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (h : ∀ v : n → ℂ, (star v ⬝ᵥ M *ᵥ v).im = 0) : M.IsHermitian := by
  classical
  have hc : ∀ v : n → ℂ, star v ⬝ᵥ Mᴴ *ᵥ v = star v ⬝ᵥ M *ᵥ v := fun v => by
    rw [star_dot_mv]; exact Complex.ext rfl (by simp [h v])
  ext i j; have hM := qf_pol M j i; have hMh := qf_pol Mᴴ j i; simp only [hc] at hMh
  simpa [Matrix.conjTranspose_apply, star_def] using
    (congrArg star (mul_left_cancel₀ (by norm_num) (hMh.trans hM.symm))).symm

private lemma psd_of_quad {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hh : M.IsHermitian) {f : (n → ℂ) → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hq : ∀ v, star v ⬝ᵥ M *ᵥ v = (f v : ℂ)) : M.PosSemidef :=
  posSemidef_of_isHermitian_of_forall_dotProduct hh fun v => by
    rw [hq v]; exact nonneg_iff.mpr ⟨hf v, rfl⟩

private noncomputable def quadPoly {n : Type*} [Fintype n]
    (P : Matrix n n (Polynomial ℂ)) (v : n → ℂ) : Polynomial ℂ :=
  ∑ i : n, ∑ j : n, Polynomial.C (star (v i) * v j) * P i j

private lemma quadPoly_eval_div {n : Type*} [Fintype n]
    (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ) (v : n → ℂ) (z : ℂ) :
    star v ⬝ᵥ (evalRatMatrix P q z *ᵥ v) = (quadPoly P v).eval z / q.eval z := by
  rw [evalRatMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]; congr 1
  have hev : (quadPoly P v).eval z = ∑ i : n, ∑ j : n, star (v i) * v j * (P i j).eval z := by
    rw [quadPoly, ← Polynomial.coe_evalRingHom, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hev]; simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma dot_sub_ct {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) (α β : ℂ) :
    star v ⬝ᵥ ((α • M - β • Mᴴ) *ᵥ v) =
      α * (star v ⬝ᵥ M *ᵥ v) - β * star (star v ⬝ᵥ M *ᵥ v) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, star_dot_mv, smul_eq_mul, smul_eq_mul]

private lemma dot_one_sub_ct {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((M - Mᴴ) *ᵥ v) = 2 * I * ((star v ⬝ᵥ (M *ᵥ v)).im : ℂ) := by
  rw [show M - Mᴴ = (1 : ℂ) • M - (1 : ℂ) • Mᴴ by simp, dot_sub_ct]
  apply Complex.ext <;> simp [mul_re, mul_im]; ring

private lemma dot_k1_nn {n : Type*} [Fintype n] {M : Matrix n n ℂ} {z : ℂ}
    (hz : z.im ≠ 0) (hk : (firstKernel M z).PosSemidef) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ (M *ᵥ v)).im / z.im := by
  have hnn := (nonneg_iff.mp (posSemidef_dotProduct_mulVec_nonneg hk v)).1
  have hzdiff : z - star z = 2 * I * (z.im : ℂ) := by apply Complex.ext <;> simp; ring
  have hfk : firstKernel M z = (z - star z)⁻¹ • (M - Mᴴ) := rfl
  have hval : star v ⬝ᵥ ((firstKernel M z) *ᵥ v) = (((star v ⬝ᵥ (M *ᵥ v)).im / z.im : ℝ) : ℂ) := by
    rw [hfk, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dot_one_sub_ct, hzdiff, ofReal_div]
    field_simp [show (2 : ℂ) * I ≠ 0 by simp [I_ne_zero], ofReal_ne_zero.mpr hz]
  rwa [hval, ofReal_re] at hnn

private lemma dot_k2_nn {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    {z : ℂ} (hz : z.im ≠ 0) (hk : (-secondKernel M z).PosSemidef) (v : n → ℂ) :
    0 ≤ -((star z * (star v ⬝ᵥ (M *ᵥ v))).im / z.im) := by
  have hnn := (nonneg_iff.mp (posSemidef_dotProduct_mulVec_nonneg hk v)).1
  have hzdiff : z - star z = 2 * I * (z.im : ℂ) := by apply Complex.ext <;> simp; ring
  have hsub : star v ⬝ᵥ ((star z • M - z • Mᴴ) *ᵥ v) =
      2 * I * ((star z * (star v ⬝ᵥ (M *ᵥ v))).im : ℂ) := by
    rw [dot_sub_ct]; apply Complex.ext <;> simp [mul_re, mul_im]; ring
  have hsk : secondKernel M z = (z - star z)⁻¹ • (star z • M - z • Mᴴ) := rfl
  have hval : star v ⬝ᵥ ((-secondKernel M z) *ᵥ v) =
      ((-((star z * (star v ⬝ᵥ (M *ᵥ v))).im / z.im) : ℝ) : ℂ) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, hsk, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hsub, hzdiff, ofReal_neg, ofReal_div]
    field_simp [show (2 : ℂ) * I ≠ 0 by simp [I_ne_zero], ofReal_ne_zero.mpr hz]
  rwa [hval, ofReal_re] at hnn

private lemma dot_hi_nn {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hk : (-hermIm M).PosSemidef) (v : n → ℂ) : 0 ≤ -(star v ⬝ᵥ (M *ᵥ v)).im := by
  have hnn := (nonneg_iff.mp (posSemidef_dotProduct_mulVec_nonneg hk v)).1
  have hval : star v ⬝ᵥ ((-hermIm M) *ᵥ v) = ((-(star v ⬝ᵥ (M *ᵥ v)).im : ℝ) : ℂ) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, hermIm_def, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, dot_one_sub_ct, ofReal_neg]
    field_simp [show (2 : ℂ) * I ≠ 0 by simp [I_ne_zero]]
  rwa [hval, ofReal_re] at hnn

private lemma eval_ne_rt {q : Polynomial ℂ} (hq : q ≠ 0) {z : ℂ} (hz : z ∉ q.roots.toFinset) :
    q.eval z ≠ 0 := fun h0 => hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))

private lemma ev_ray_pos (F : Finset ℂ) (z₀ u : ℂ) (hu : u ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, z₀ + (r : ℂ) * u ∉ F := by
  classical
  let T := (F.image (fun w => ((w - z₀) / u).re)).filter (0 < ·)
  have hre : ∀ r : ℝ, (((z₀ + (r : ℂ) * u) - z₀) / u).re = r := fun r => by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hu, ofReal_re]
  by_cases hT : T.Nonempty
  · exact Filter.Eventually.mono (Ioo_mem_nhdsGT (Finset.mem_filter.mp (T.min'_mem hT)).2)
      fun r hr hmem => absurd (T.min'_le r (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨_, hmem, hre r⟩, hr.1⟩)) (not_le_of_gt hr.2)
  · exact Filter.Eventually.mono self_mem_nhdsWithin fun r hr hmem =>
      hT ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hmem, hre r⟩, hr⟩⟩

private lemma ev_ray_top (F : Finset ℂ) (z₀ u : ℂ) (hu : u ≠ 0) :
    ∀ᶠ r : ℝ in atTop, z₀ + (r : ℂ) * u ∉ F := by
  refine (eventually_ge_atTop (1 + ∑ w ∈ F, |((w - z₀) / u).re|)).mono fun r hr hmem => ?_
  have hre : (((z₀ + (r : ℂ) * u) - z₀) / u).re = r := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hu, ofReal_re]
  have hle := hre ▸ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun w => |((w - z₀) / u).re|) (fun _ _ => abs_nonneg _) hmem)
  linarith

private lemma ev_q_pos (q : Polynomial ℂ) (hq : q ≠ 0) (z₀ u : ℂ) (hu : u ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, q.eval (z₀ + (r : ℂ) * u) ≠ 0 := by
  classical
  exact (ev_ray_pos q.roots.toFinset z₀ u hu).mono fun r hr => eval_ne_rt hq hr

private lemma ev_q_top (q : Polynomial ℂ) (hq : q ≠ 0) (z₀ u : ℂ) (hu : u ≠ 0) :
    ∀ᶠ r : ℝ in atTop, q.eval (z₀ + (r : ℂ) * u) ≠ 0 := by
  classical
  exact (ev_ray_top q.roots.toFinset z₀ u hu).mono fun r hr => eval_ne_rt hq hr

private lemma eq0_im_exp {w : ℂ} {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 ≤ (w * exp ((θ : ℂ) * (N : ℂ) * I)).im) : w = 0 := by
  have him : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      0 ≤ w.im * Real.cos (N * θ) + w.re * Real.sin (N * θ) := fun θ h1 h2 => by
    have h0 := h θ h1 h2
    rwa [show exp ((θ : ℂ) * (N : ℂ) * I) = exp (((N * θ : ℝ) : ℂ) * I) by
      congr 1; push_cast; ring, im_mul_exp_eq] at h0
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNg : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 := him (Real.pi / (2 * N)) (by positivity) (div_lt_self Real.pi_pos (by linarith))
  have h2 := him (3 * Real.pi / (2 * N)) (by positivity)
    (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)]; nlinarith [Real.pi_pos])
  rw [show (N : ℝ) * (Real.pi / (2 * N)) = Real.pi / 2 by field_simp [hNp.ne'],
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at h1
  rw [show (N : ℝ) * (3 * Real.pi / (2 * N)) = Real.pi / 2 + Real.pi by field_simp [hNp.ne']; ring,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, neg_zero, mul_zero,
    zero_add] at h2
  have hwre : w.re = 0 := by linarith
  have h3 := him (Real.pi / N) (by positivity) (div_lt_self Real.pi_pos (by linarith))
  have h4 := him (Real.pi / (4 * N)) (by positivity) (div_lt_self Real.pi_pos (by linarith))
  rw [show (N : ℝ) * (Real.pi / N) = Real.pi by field_simp [hNp.ne'], hwre, Real.cos_pi,
    Real.sin_pi, zero_mul, add_zero, mul_neg_one] at h3
  rw [show (N : ℝ) * (Real.pi / (4 * N)) = Real.pi / 4 by field_simp [hNp.ne'], hwre, zero_mul,
    add_zero] at h4
  have hwim : w.im = 0 := by
    have := nonneg_of_mul_nonneg_left h4
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    linarith
  exact Complex.ext hwre hwim

private lemma re_nn_im_exp {w : ℂ}
    (h : ∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 ≤ (w * exp ((θ : ℂ) * I)).im) :
    w.im = 0 ∧ 0 ≤ w.re := by
  have him : ∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 ≤ w.im * Real.cos θ + w.re * Real.sin θ :=
    fun θ h1 h2 => (im_mul_exp_eq w θ) ▸ h θ h1 h2
  have hc : Continuous (fun θ : ℝ => w.im * Real.cos θ + w.re * Real.sin θ) := by fun_prop
  have hw1 : 0 ≤ w.im := ge_of_tendsto (by simpa using
    (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (Filter.Eventually.mono (Ioo_mem_nhdsGT Real.pi_pos) fun θ hθ => him θ hθ.1 hθ.2)
  have hw2 : 0 ≤ -w.im := ge_of_tendsto (by simpa [Real.cos_pi, Real.sin_pi] using
    (hc.continuousAt (x := Real.pi)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio Real.pi)))
    (Filter.Eventually.mono (Ioo_mem_nhdsLT Real.pi_pos) fun θ hθ => him θ hθ.1 hθ.2)
  have hpi2 := him (Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at hpi2
  exact ⟨by linarith, hpi2⟩

end Helpers

section PartialFractions

open Polynomial

private lemma mset_prod_eq {α β : Type*} [DecidableEq α] [CommMonoid β]
    (s : Multiset α) (g : α → β) (hg : Function.Injective g) :
    (s.map g).prod = ∏ a ∈ s.toFinset, g a ^ s.count a := by
  classical
  rw [Finset.prod_multiset_count, Multiset.toFinset_map, Finset.prod_image (fun _ _ _ _ h => hg h)]
  exact Finset.prod_congr rfl fun a _ => by rw [Multiset.count_map_eq_count' g s hg a]

private lemma poly_div_pow_linear (p : Polynomial ℂ) (a : ℂ) (m : ℕ) :
    ∃ (poly : Polynomial ℂ) (coeff : ℕ → ℂ), ∀ z : ℂ, z ≠ a →
      p.eval z / (z - a) ^ m = poly.eval z + ∑ k ∈ Finset.range m, coeff k / (z - a) ^ (k + 1) := by
  induction m generalizing p with
  | zero => exact ⟨p, fun _ => 0, fun _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr (by simp : (p - C (p.eval a)).IsRoot a)
    obtain ⟨poly, coeff', hih⟩ := ih q₁
    refine ⟨poly, fun k => if k = m then p.eval a else coeff' k, fun z hza => ?_⟩
    have hpeq : p.eval z = (z - a) * q₁.eval z + p.eval a := by
      have h := congrArg (eval z) hq₁; simp only [eval_sub, eval_mul, eval_X, eval_C] at h
      linear_combination h
    rw [hpeq, add_div, pow_succ', mul_div_mul_left _ _ (sub_ne_zero.mpr hza), hih z hza,
      Finset.sum_range_succ, add_assoc]; simp only [↓reduceIte, ← pow_succ']; congr 2
    exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_range.mp hk).ne]

private lemma pf_aux (c : ℂ) (hc : c ≠ 0) (m : ℂ → ℕ) :
    ∀ (S : Finset ℂ) (p : Polynomial ℂ), ∃ (poly : Polynomial ℂ) (coeff : ℂ → ℕ → ℂ),
      ∀ z ∉ S, p.eval z / (c * ∏ a ∈ S, (z - a) ^ m a) =
        poly.eval z + ∑ a ∈ S, ∑ k ∈ Finset.range (m a), coeff a k / (z - a) ^ (k + 1) := by
  classical
  intro S; induction S using Finset.induction_on with
  | empty => intro p; exact ⟨C c⁻¹ * p, fun _ _ => 0, fun z _ => by simp [div_eq_inv_mul]⟩
  | @insert a S' ha ih =>
    intro p
    have hcop_lin : ∀ b ∈ S', IsCoprime (X - C a) (X - C b) := fun b hb => by
      have hab : a - b ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hb))
      exact ⟨-C (a - b)⁻¹, C (a - b)⁻¹, by rw [← C_1, ← inv_mul_cancel₀ hab, C_mul, C_sub]; ring⟩
    have hcop_C : IsCoprime ((X - C a) ^ m a) (C c) :=
      ⟨0, C c⁻¹, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
    obtain ⟨u, v, huv⟩ :=
      hcop_C.mul_right (IsCoprime.prod_right fun b hb => (hcop_lin b hb).pow (n := m b))
    obtain ⟨poly₁, coeff₁, hdiv₁⟩ := poly_div_pow_linear (p * v) a (m a)
    obtain ⟨poly₂, coeff₂, hdiv₂⟩ := ih (p * u)
    refine ⟨poly₁ + poly₂, fun x k => if x = a then coeff₁ k else coeff₂ x k, fun z hz => ?_⟩
    rw [Finset.mem_insert, not_or] at hz
    have hRa : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz.1)
    have hQ' : c * ∏ b ∈ S', (z - b) ^ m b ≠ 0 := mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr
      fun b hb => pow_ne_zero _ (sub_ne_zero.mpr fun h => hz.2 (h ▸ hb)))
    have hp_split : p.eval z =
        (p * v).eval z * (c * ∏ b ∈ S', (z - b) ^ m b) + (p * u).eval z * (z - a) ^ m a := by
      have hev := congrArg (eval z) huv
      simp only [eval_add, eval_mul, eval_one, eval_pow, eval_sub, eval_X, eval_C, eval_prod] at hev
      rw [← mul_one (p.eval z), ← hev]; simp only [eval_mul]; ring
    rw [Finset.prod_insert ha, ← mul_left_comm, hp_split, add_div, mul_div_mul_right _ _ hQ',
      mul_comm ((z - a) ^ m a), mul_div_mul_right _ _ hRa, hdiv₁ z hz.1, hdiv₂ z hz.2,
      Finset.sum_insert ha, eval_add]
    have hsc : (∑ x ∈ S', ∑ k ∈ Finset.range (m x),
        (if x = a then coeff₁ k else coeff₂ x k) / (z - x) ^ (k + 1)) =
        ∑ x ∈ S', ∑ k ∈ Finset.range (m x), coeff₂ x k / (z - x) ^ (k + 1) :=
      Finset.sum_congr rfl fun x hx => by simp [show x ≠ a from fun h => ha (h ▸ hx)]
    simp only [↓reduceIte, hsc]; ring

private lemma tend_pf_pow (S : Finset ℂ) (m : ℂ → ℕ) (coeff : ℂ → ℕ → ℂ)
    (poly : Polynomial ℂ) (a : ℂ) (ha : a ∈ S) (hMa : 1 ≤ m a) (u : ℂ) :
    Tendsto (fun r : ℝ => (r : ℂ) ^ m a * (poly.eval (a + (r : ℂ) * u) +
        ∑ b ∈ S, ∑ k ∈ Finset.range (m b), coeff b k / ((a + (r : ℂ) * u) - b) ^ (k + 1)))
      (𝓝[>] 0) (𝓝 (coeff a (m a - 1) * u⁻¹ ^ m a)) := by
  let tail : ℂ → ℂ := fun z =>
    poly.eval z + ∑ b ∈ S.erase a, ∑ k ∈ Finset.range (m b), coeff b k / (z - b) ^ (k + 1)
  have htail_tend : Tendsto tail (𝓝 a) (𝓝 (tail a)) :=
    poly.continuous.continuousAt.tendsto.add <| tend_sum _ _ _ fun b hb =>
      tend_sum _ _ _ fun k _ => tendsto_const_nhds.div
        ((continuous_id.sub continuous_const).pow (k + 1)).continuousAt.tendsto
        (pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm))
  have htail0 : Tendsto (fun r : ℝ => (r : ℂ) ^ m a * tail (a + (r : ℂ) * u)) (𝓝[>] 0) (𝓝 0) := by
    rw [show m a = (m a - 1) + 1 from (Nat.sub_add_cancel hMa).symm]
    simpa [zero_pow (Nat.succ_ne_zero _)] using
      (tend_real0.pow (m a - 1 + 1)).mul (htail_tend.comp (tend_ray0 a u))
  have hlow : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range (m a - 1),
      coeff a k * u⁻¹ ^ (k + 1) * (r : ℂ) ^ (m a - (k + 1))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tend_sum (Finset.range (m a - 1))
      (fun k (r : ℝ) => coeff a k * u⁻¹ ^ (k + 1) * (r : ℂ) ^ (m a - (k + 1))) (fun _ => 0)
      fun k hk => by
        have hpos : 0 < m a - (k + 1) := by have := Finset.mem_range.mp hk; omega
        simpa only [mul_zero, zero_pow hpos.ne'] using
          tendsto_const_nhds.mul (tend_real0.pow (m a - (k + 1)))
  have htot := htail0.add ((tendsto_const_nhds (x := coeff a (m a - 1) * u⁻¹ ^ m a)).add hlow)
  simp only [zero_add, add_zero] at htot
  refine htot.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun r hrpos => ?_)
  have hrC := ofReal_ne_zero.mpr hrpos.ne'; have hma : m a = (m a - 1) + 1 := by omega
  have hterm : ∀ k : ℕ, k + 1 ≤ m a → (r : ℂ) ^ m a * (coeff a k / ((r : ℂ) * u) ^ (k + 1)) =
      coeff a k * u⁻¹ ^ (k + 1) * (r : ℂ) ^ (m a - (k + 1)) := fun k hle => by
    rw [mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
    calc (r : ℂ) ^ m a * (coeff a k * ((r : ℂ)⁻¹ ^ (k + 1) * u⁻¹ ^ (k + 1)))
        = coeff a k * u⁻¹ ^ (k + 1) * ((r : ℂ) ^ m a * ((r : ℂ) ^ (k + 1))⁻¹) := by
            rw [inv_pow]; ring
      _ = _ := by rw [← pow_sub₀ _ hrC hle]
  have hmain : (r : ℂ) ^ m a * ∑ k ∈ Finset.range (m a),
      coeff a k / ((a + (r : ℂ) * u) - a) ^ (k + 1) = coeff a (m a - 1) * u⁻¹ ^ m a +
        ∑ k ∈ Finset.range (m a - 1), coeff a k * u⁻¹ ^ (k + 1) * (r : ℂ) ^ (m a - (k + 1)) := by
    conv_lhs => rw [hma, Finset.sum_range_succ]
    rw [mul_add, Finset.mul_sum]; simp only [add_sub_cancel_left]
    have h0 := hterm (m a - 1) (by omega)
    rw [show m a - (m a - 1 + 1) = 0 by omega, pow_zero, mul_one, ← hma] at h0
    rw [← hma, h0, add_comm]; congr 1
    exact Finset.sum_congr rfl fun k hk => hterm k (by have := Finset.mem_range.mp hk; omega)
  dsimp only; rw [← Finset.add_sum_erase S _ ha, mul_add, mul_add, ← hmain]; ring

private lemma nev_pole
    (S E' : Finset ℂ) (m : ℂ → ℕ) (coeff : ℂ → ℕ → ℂ) (p₀ q₀ : Polynomial ℂ)
    (hm_pos : ∀ a ∈ S, 0 < m a) (hne_top : ∀ a ∈ S, coeff a (m a - 1) ≠ 0)
    (hnevan₀ : ∀ z : ℂ, z.im ≠ 0 → z ∉ E' → 0 ≤ (p₀.eval z / q₀.eval z).im / z.im)
    (hlim_ray : ∀ a ∈ S, ∀ u : ℂ, u ≠ 0 → Tendsto (fun r : ℝ =>
      (r : ℂ) ^ m a * (p₀.eval (a + (r : ℂ) * u) / q₀.eval (a + (r : ℂ) * u)))
      (𝓝[>] 0) (𝓝 (coeff a (m a - 1) * u⁻¹ ^ m a))) {a : ℂ} (ha : a ∈ S) :
    m a = 1 ∧ a.im = 0 ∧ (coeff a 0).im = 0 ∧ (coeff a 0).re < 0 := by
  have hctop := hne_top a ha; have haim : a.im = 0 := by
    by_contra haim_ne
    have hray : ∀ θ : ℝ, 0 ≤ (coeff a (m a - 1) * exp (((-(m a * θ) : ℝ) : ℂ) * I)).im / a.im :=
      fun θ => by
        let u := exp ((θ : ℂ) * I); have hu : u ≠ 0 := exp_ne_zero _
        have h2 : Tendsto (fun r : ℝ => (a + (r : ℂ) * u).im) (𝓝[>] 0) (𝓝 a.im) := by
          have hc : Continuous (fun r : ℝ => (a + (r : ℂ) * u).im) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        rw [← exp_inv_pow_eq θ (m a)]
        refine ge_of_tendsto ((continuous_im.continuousAt.tendsto.comp (hlim_ray a ha u hu)).div
          h2 haim_ne) ?_
        filter_upwards [ev_ray_pos E' a u hu, self_mem_nhdsWithin,
          (continuous_im.continuousAt.tendsto.comp (tend_ray0 a u)).eventually_ne haim_ne]
          with r hrE hrpos hzim
        change 0 ≤ ((r : ℂ) ^ m a * (p₀.eval (a + (r : ℂ) * u) / q₀.eval (a + (r : ℂ) * u))).im /
          (a + (r : ℂ) * u).im
        rw [← ofReal_pow, im_ofReal_mul, mul_div_assoc]
        exact mul_nonneg (pow_nonneg hrpos.le _) (hnevan₀ _ hzim hrE)
    have hmpos : (m a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos a ha).ne'
    have hang : ∀ θ : ℝ, (coeff a (m a - 1) * exp (((-(m a * θ) : ℝ) : ℂ) * I)).im =
        (coeff a (m a - 1)).im * Real.cos (m a * θ) -
          (coeff a (m a - 1)).re * Real.sin (m a * θ) := fun θ => by
      rw [im_mul_exp_eq, Real.cos_neg, Real.sin_neg]; ring
    have hdiv0 : ∀ x : ℝ, 0 ≤ x / a.im → 0 ≤ (-x) / a.im → x = 0 := fun x hx1 hx2 => by
      rcases lt_or_gt_of_ne haim_ne with hn | hp
      · have := mul_nonpos_of_nonneg_of_nonpos hx1 hn.le
        have := mul_nonpos_of_nonneg_of_nonpos hx2 hn.le
        rw [div_mul_cancel₀ _ haim_ne] at *; linarith
      · have := mul_nonneg hx1 hp.le; have := mul_nonneg hx2 hp.le
        rw [div_mul_cancel₀ _ haim_ne] at *; linarith
    have h0 := hray 0; rw [hang, mul_zero, Real.cos_zero, Real.sin_zero] at h0
    have h1 := hray (Real.pi / m a); rw [hang, mul_div_cancel₀ _ hmpos, Real.cos_pi,
      Real.sin_pi] at h1
    have him0 := hdiv0 _ (by simpa using h0) (by simpa using h1)
    have h2 := hray (Real.pi / (2 * m a))
    rw [hang, show (m a : ℝ) * (Real.pi / (2 * m a)) = Real.pi / 2 by field_simp [hmpos],
      him0, Real.cos_pi_div_two, Real.sin_pi_div_two] at h2
    have h3 := hray (3 * Real.pi / (2 * m a))
    rw [hang, show (m a : ℝ) * (3 * Real.pi / (2 * m a)) = Real.pi / 2 + Real.pi by
      field_simp [hmpos]; ring, him0, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at h3
    exact hctop (Complex.ext (hdiv0 _ (by simpa using h3) (by simpa using h2)) him0)
  have hup : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      0 ≤ ((-star (coeff a (m a - 1))) * exp ((θ : ℂ) * (m a : ℂ) * I)).im := fun θ hθ1 hθ2 => by
    let u := exp ((θ : ℂ) * I); have hu : u ≠ 0 := exp_ne_zero _; have hu_im : 0 < u.im := by
      simpa [u, exp_ofReal_mul_I_im] using Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2
    have hge0 : 0 ≤ (coeff a (m a - 1) * u⁻¹ ^ m a).im := by
      refine ge_of_tendsto (continuous_im.continuousAt.tendsto.comp (hlim_ray a ha u hu)) ?_
      filter_upwards [ev_ray_pos E' a u hu, self_mem_nhdsWithin] with r hrE hrpos
      have hzp : 0 < (a + (r : ℂ) * u).im := by simp [haim, mul_pos hrpos hu_im]
      have him_nn := mul_nonneg (hnevan₀ _ hzp.ne' hrE) hzp.le
      rw [div_mul_cancel₀ _ hzp.ne'] at him_nn
      change 0 ≤ ((r : ℂ) ^ m a * (p₀.eval (a + (r : ℂ) * u) / q₀.eval (a + (r : ℂ) * u))).im
      rw [← ofReal_pow, im_ofReal_mul]; exact mul_nonneg (pow_nonneg hrpos.le _) him_nn
    rw [show exp ((θ : ℂ) * (m a : ℂ) * I) = exp (((m a * θ : ℝ) : ℂ) * I) by
      congr 1; push_cast; ring, im_mul_exp_eq]
    rw [exp_inv_pow_eq θ (m a), im_mul_exp_eq, Real.cos_neg, Real.sin_neg] at hge0
    simp only [neg_re, neg_im, star_def, conj_re, conj_im] at hge0 ⊢; linarith
  have hma_eq : m a = 1 := by
    by_contra hne1
    have h0 := eq0_im_exp (Nat.lt_of_le_of_ne (hm_pos a ha) (Ne.symm hne1)) hup
    exact hctop (star_injective (by simpa using neg_eq_zero.mp h0))
  have h1 : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      0 ≤ ((-star (coeff a 0)) * exp ((θ : ℂ) * I)).im := by simpa [hma_eq] using hup
  have hre_im := re_nn_im_exp h1
  simp only [neg_im, neg_re, star_def, conj_im, conj_re, neg_neg] at hre_im
  exact ⟨hma_eq, haim, hre_im.1, lt_of_le_of_ne (by linarith [hre_im.2])
    fun h0 => hctop (by simpa [hma_eq] using Complex.ext h0 hre_im.1)⟩

private lemma nev_deg1
    (S E' : Finset ℂ) (coeff : ℂ → ℕ → ℂ) (poly p₀ q₀ : Polynomial ℂ)
    (hp₀ : ∀ z ∉ S, p₀.eval z / q₀.eval z = poly.eval z + ∑ a ∈ S, ((coeff a 0).re : ℂ) / (z - a))
    (hnevan₀ : ∀ z : ℂ, z.im ≠ 0 → z ∉ E' → 0 ≤ (p₀.eval z / q₀.eval z).im / z.im)
    (N : ℕ) (hNpos : 1 ≤ N) (hNdeg : poly.natDegree ≤ N) (θ : ℝ) (hθ1 : 0 < θ) (hθ2 : θ < Real.pi) :
    0 ≤ (poly.coeff N * exp ((θ : ℂ) * (N : ℂ) * I)).im := by
  let u := exp ((θ : ℂ) * I); have hu : u ≠ 0 := exp_ne_zero _; have hu_im : 0 < u.im := by
    simpa [u, exp_ofReal_mul_I_im] using Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2
  have hpoly : Tendsto (fun R : ℝ => (R : ℂ)⁻¹ ^ N * poly.eval ((R : ℂ) * u))
      atTop (𝓝 (poly.coeff N * u ^ N)) := by
    have hlow : Tendsto (fun R : ℝ => ∑ k ∈ Finset.range N,
        poly.coeff k * u ^ k * (R : ℂ)⁻¹ ^ (N - k)) atTop (𝓝 0) := by
      simpa using tend_sum (Finset.range N)
        (fun k (R : ℝ) => poly.coeff k * u ^ k * (R : ℂ)⁻¹ ^ (N - k)) (fun _ => 0) fun k hk => by
          simpa [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne'] using
            tendsto_const_nhds.mul (tend_invC.pow (N - k))
    have htot := hlow.add (tendsto_const_nhds (x := poly.coeff N * u ^ N)); rw [zero_add] at htot
    refine htot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
    have hR0 := ofReal_ne_zero.mpr hR.ne'
    dsimp only; rw [eval_eq_sum_range' (Nat.lt_succ_of_le hNdeg), Finset.sum_range_succ, mul_add,
      Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hps : (R : ℂ)⁻¹ ^ N * (R : ℂ) ^ k = (R : ℂ)⁻¹ ^ (N - k) := by
        conv_lhs => rw [show N = (N - k) + k from
          (Nat.sub_add_cancel (Finset.mem_range.mp hk).le).symm]
        rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hR0, one_pow, mul_one]
      rw [mul_pow, ← hps]; ring
    · have h1 : (R : ℂ)⁻¹ ^ N * (R : ℂ) ^ N = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hR0, one_pow]
      rw [mul_pow]; linear_combination -poly.coeff N * u ^ N * h1
  have hpoles : Tendsto (fun R : ℝ =>
      (R : ℂ)⁻¹ ^ N * ∑ a ∈ S, ((coeff a 0).re : ℂ) / ((R : ℂ) * u - a)) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun R : ℝ => ∑ a ∈ S, ((coeff a 0).re : ℂ) / ((R : ℂ) * u - a))
        atTop (𝓝 0) := by
      simpa using tend_sum (l := atTop) S
        (fun a (R : ℝ) => ((coeff a 0).re : ℂ) / ((R : ℂ) * u - a)) (fun _ => 0) fun a _ => by
          have hsub : Tendsto (fun R : ℝ => u - a * (R : ℂ)⁻¹) atTop (𝓝 u) := by
            simpa using (tendsto_const_nhds (x := u)).sub (tendsto_const_nhds.mul tend_invC)
          have hmul := (tendsto_const_nhds (x := ((coeff a 0).re : ℂ))).mul
            (tend_invC.mul (hsub.inv₀ hu))
          rw [zero_mul, mul_zero] at hmul
          refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
          dsimp only; rw [div_eq_mul_inv,
            ← mul_inv]; congr 2; field_simp [ofReal_ne_zero.mpr hR.ne']
    simpa [zero_pow (by omega : N ≠ 0)] using (tend_invC.pow N).mul hsum0
  have htot : Tendsto (fun R : ℝ =>
      ((R : ℂ)⁻¹ ^ N * (p₀.eval ((R : ℂ) * u) / q₀.eval ((R : ℂ) * u))).im)
      atTop (𝓝 (poly.coeff N * exp ((θ : ℂ) * (N : ℂ) * I)).im) := by
    have hadd := hpoly.add hpoles; rw [add_zero] at hadd
    have hsum_add : Tendsto (fun R : ℝ => (R : ℂ)⁻¹ ^ N *
        (p₀.eval ((R : ℂ) * u) / q₀.eval ((R : ℂ) * u))) atTop (𝓝 (poly.coeff N * u ^ N)) :=
      hadd.congr' ((ev_ray_top S 0 u hu).mono fun R hR => by
        rw [zero_add] at hR; dsimp only; rw [hp₀ _ hR, mul_add])
    simpa [Function.comp_def, u, ← Complex.exp_nat_mul, show (N : ℂ) * ((θ : ℂ) * I) =
      (θ : ℂ) * (N : ℂ) * I by ring] using continuous_im.continuousAt.tendsto.comp hsum_add
  refine ge_of_tendsto htot ?_
  filter_upwards [ev_ray_top E' 0 u hu, eventually_gt_atTop (0 : ℝ)] with R hR hRp
  rw [zero_add] at hR
  have hzp : 0 < ((R : ℂ) * u).im := by rw [im_ofReal_mul]; exact mul_pos hRp hu_im
  have him_nn := mul_nonneg (hnevan₀ _ hzp.ne' hR) hzp.le; rw [div_mul_cancel₀ _ hzp.ne'] at him_nn
  change 0 ≤ ((R : ℂ)⁻¹ ^ N * _).im; rw [inv_pow, ← ofReal_pow, ← ofReal_inv, im_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hRp.le _)) him_nn

private lemma scalar_nev_pf (p q : Polynomial ℂ) (hq : q ≠ 0) (E : Finset ℂ)
    (hnevan : ∀ z : ℂ, z.im ≠ 0 → z ∉ E → 0 ≤ (p.eval z / q.eval z).im / z.im) :
    ∃ (S : Finset ℂ) (a₁ a₀ : ℝ) (c : ℂ → ℝ),
      (∀ a ∈ S, a.im = 0 ∧ c a < 0 ∧ q.eval a = 0) ∧ 0 ≤ a₁ ∧
      (∀ z : ℂ, q.eval z ≠ 0 → p.eval z / q.eval z = pfVal a₁ a₀ S c z) := by
  classical
  let g := EuclideanDomain.gcd p q; let p₀ := p / g; let q₀ := q / g
  have hg_ne : g ≠ 0 := fun h0 => hq (eq_zero_of_zero_dvd (h0 ▸ EuclideanDomain.gcd_dvd_right p q))
  have hp_eq : p = g * p₀ :=
    (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left p q)).symm
  have hq_eq : q = g * q₀ :=
    (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right p q)).symm
  have hq₀_ne : q₀ ≠ 0 := fun h0 => hq (by rw [hq_eq, h0, mul_zero])
  have hcop_eval : ∀ a : ℂ, q₀.eval a = 0 → p₀.eval a ≠ 0 := fun a hqa hpa => by
    have h1 : g * 1 = g * (p₀ * EuclideanDomain.gcdA p q + q₀ * EuclideanDomain.gcdB p q) := by
      rw [mul_one]; calc g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
            EuclideanDomain.gcd_eq_gcd_ab p q
        _ = _ := by rw [hp_eq, hq_eq]; ring
    have hev := congrArg (eval a) (mul_left_cancel₀ hg_ne h1)
    simp only [eval_one, eval_add, eval_mul, hpa, hqa, zero_mul,
      add_zero] at hev; exact one_ne_zero hev
  have hq₀_prod : q₀ =
    C q₀.leadingCoeff * ∏ a ∈ q₀.roots.toFinset, (X - C a) ^ q₀.roots.count a := by
    conv_lhs => rw [(IsAlgClosed.splits q₀).eq_prod_roots]
    exact congrArg _ (mset_prod_eq q₀.roots (fun a => X - C a)
      fun _ _ h => by simpa using congrArg (eval 0) h)
  let S := q₀.roots.toFinset; let m : ℂ → ℕ := fun a => q₀.roots.count a; let lead :=
    q₀.leadingCoeff
  have hlead_ne : lead ≠ 0 := leadingCoeff_ne_zero.mpr hq₀_ne
  have hm_pos : ∀ a ∈ S, 0 < m a := fun a ha => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
  have hq₀_eval : ∀ z : ℂ, q₀.eval z = lead * ∏ a ∈ S, (z - a) ^ m a := fun z => by
    conv_lhs => rw [hq₀_prod]
    simp only [eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X, S, m, lead]
  obtain ⟨poly, coeff, hpf⟩ := pf_aux lead hlead_ne m S p₀
  have hp₀_div : ∀ z ∉ S, p₀.eval z / q₀.eval z =
      poly.eval z + ∑ a ∈ S, ∑ k ∈ Finset.range (m a), coeff a k / (z - a) ^ (k + 1) :=
    fun z hz => by rw [hq₀_eval z]; exact hpf z hz
  have hratio_eq : ∀ z : ℂ, q.eval z ≠ 0 → p.eval z / q.eval z = p₀.eval z / q₀.eval z :=
    fun z hqz => by
      have hg0 : g.eval z ≠ 0 := fun h0 => hqz (by rw [hq_eq, eval_mul, h0, zero_mul])
      rw [hp_eq, hq_eq, eval_mul, eval_mul, mul_div_mul_left _ _ hg0]
  have hq_eval_S : ∀ a ∈ S, q.eval a = 0 := fun a ha => by
    rw [hq_eq, eval_mul, isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha), mul_zero]
  let E' := E ∪ q.roots.toFinset
  have hnevan₀ : ∀ z : ℂ, z.im ≠ 0 → z ∉ E' → 0 ≤ (p₀.eval z / q₀.eval z).im / z.im :=
    fun z hzim hzE' => by
      rw [Finset.mem_union, not_or] at hzE'
      rw [← hratio_eq z (eval_ne_rt hq hzE'.2)]; exact hnevan z hzim hzE'.1
  have hlim_ray : ∀ a ∈ S, ∀ u : ℂ, u ≠ 0 → Tendsto (fun r : ℝ =>
      (r : ℂ) ^ m a * (p₀.eval (a + (r : ℂ) * u) / q₀.eval (a + (r : ℂ) * u)))
      (𝓝[>] 0) (𝓝 (coeff a (m a - 1) * u⁻¹ ^ m a)) := fun a ha u hu =>
    (tend_pf_pow S m coeff poly a ha (hm_pos a ha) u).congr'
      ((ev_ray_pos S a u hu).mono fun r hr => by dsimp only; rw [hp₀_div _ hr])
  have hne_top : ∀ a ∈ S, coeff a (m a - 1) ≠ 0 := fun a ha => by
    let Qrest := C lead * ∏ b ∈ S.erase a, (X - C b) ^ m b; have hQr : Qrest.eval a ≠ 0 := by
      simp only [Qrest, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X]
      exact mul_ne_zero hlead_ne (Finset.prod_ne_zero_iff.mpr fun b hb =>
        pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm))
    have hlhs : Tendsto (fun r : ℝ => (r : ℂ) ^ m a *
        (p₀.eval (a + (r : ℂ) * 1) / q₀.eval (a + (r : ℂ) * 1)))
        (𝓝[>] 0) (𝓝 (p₀.eval a / Qrest.eval a)) := by
      refine ((p₀.continuous.continuousAt.div Qrest.continuous.continuousAt hQr).tendsto.comp
        (tend_ray0 a 1)).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun r hrpos => ?_)
      have hq_sp : q₀.eval (a + (r : ℂ) * 1) = (r : ℂ) ^ m a * Qrest.eval (a + (r : ℂ) * 1) := by
        rw [hq₀_eval, ← Finset.mul_prod_erase S _ ha]
        simp only [Qrest, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X,
          add_sub_cancel_left, mul_one]; ring
      dsimp only [Function.comp_def]
      calc p₀.eval (a + (r : ℂ) * 1) / Qrest.eval (a + (r : ℂ) * 1)
          = ((r : ℂ) ^ m a * p₀.eval (a + (r : ℂ) * 1)) /
              ((r : ℂ) ^ m a * Qrest.eval (a + (r : ℂ) * 1)) :=
            (mul_div_mul_left _ _ (pow_ne_zero _ (ofReal_ne_zero.mpr hrpos.ne'))).symm
        _ = _ := by rw [hq_sp, mul_div_assoc']
    have heq := tendsto_nhds_unique hlhs (hlim_ray a ha 1 one_ne_zero)
    simp only [inv_one, one_pow, mul_one] at heq; rw [← heq]
    exact div_ne_zero (hcop_eval a (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha))) hQr
  have hpp : ∀ a ∈ S, m a = 1 ∧ a.im = 0 ∧ (coeff a 0).im = 0 ∧ (coeff a 0).re < 0 := fun a ha =>
    nev_pole S E' m coeff p₀ q₀ hm_pos hne_top hnevan₀ hlim_ray ha
  have hS_simp : ∀ z ∉ S, p₀.eval z / q₀.eval z =
      poly.eval z + ∑ a ∈ S, ((coeff a 0).re : ℂ) / (z - a) := fun z hz => by
    rw [hp₀_div z hz]; congr 1; refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hma, _, hcim, _⟩ := hpp a ha
    rw [hma, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    exact congrArg (· / (z - a)) (Complex.ext rfl (by simp [hcim]))
  have hlim_inf := fun N hNpos hNdeg θ hθ1 hθ2 =>
    nev_deg1 S E' coeff poly p₀ q₀ hS_simp hnevan₀ N hNpos hNdeg θ hθ1 hθ2
  have hdeg_le : poly.natDegree ≤ 1 := by
    by_contra hgt; have hge2 : 2 ≤ poly.natDegree := by omega
    exact (leadingCoeff_ne_zero.mpr (by intro h0; subst h0; simp at hge2))
      (eq0_im_exp hge2 (hlim_inf poly.natDegree (by omega) le_rfl))
  have ha₁ := re_nn_im_exp (by simpa using hlim_inf 1 le_rfl hdeg_le)
  have hpoly_eq : ∀ z : ℂ, poly.eval z = ((poly.coeff 1).re : ℂ) * z + poly.coeff 0 := fun z => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one, add_comm (poly.coeff 0)]
    exact congrArg (· * z + poly.coeff 0) (Complex.ext rfl (by simp [ha₁.1]))
  have ha₀_im : (poly.coeff 0).im = 0 := by
    let x₀ : ℝ := 1 + ∑ a ∈ S, |a.re|
    have hx₀ : (x₀ : ℂ) ∉ S := fun hmem => by
      have hle : x₀ ≤ ∑ a ∈ S, |a.re| := (le_abs_self x₀).trans <| by
        simpa only [(hpp _ hmem).2.1, ofReal_re] using
          Finset.single_le_sum (f := fun a : ℂ => |a.re|) (fun _ _ => abs_nonneg _) hmem
      linarith
    let F : ℂ → ℂ := fun z => pfVal (poly.coeff 1).re 0 S (fun a => (coeff a 0).re) z + poly.coeff 0
    have hval_im : (F (x₀ : ℂ)).im = (poly.coeff 0).im := by
      have hsum_im : (∑ a ∈ S, ((coeff a 0).re : ℂ) / ((x₀ : ℂ) - a)).im = 0 := by
        rw [im_sum]; exact Finset.sum_eq_zero fun a ha => by
          rw [ofReal_sub_real (hpp a ha).2.1 x₀, ← ofReal_div, ofReal_im]
      simp [F, pfVal, hsum_im]
    have hray : ∀ u : ℂ, u.im ≠ 0 → Tendsto (fun ε : ℝ =>
        (p₀.eval ((x₀ : ℂ) + (ε : ℂ) * u) / q₀.eval ((x₀ : ℂ) + (ε : ℂ) * u)).im)
        (𝓝[>] 0) (𝓝 (F (x₀ : ℂ)).im) := fun u hu_im => by
      refine (continuous_im.continuousAt.tendsto.comp
        (((cont_pf hx₀).add continuousAt_const).tendsto.comp (tend_ray0 (x₀ : ℂ) u))).congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
      have hnotS : (x₀ : ℂ) + (ε : ℂ) * u ∉ S := fun hmem => by
        have h0 := (hpp _ hmem).2.1; simp [hε.ne', hu_im] at h0
      dsimp only [Function.comp_def, Pi.add_apply, F, pfVal]
      congr 1; rw [hS_simp _ hnotS, hpoly_eq, ofReal_zero]; ring
    have him_ge : 0 ≤ (F (x₀ : ℂ)).im := by
      refine ge_of_tendsto (hray I (by simp)) ?_
      filter_upwards [ev_ray_pos E' x₀ I I_ne_zero, self_mem_nhdsWithin] with ε hεE hε
      have hzim : ((x₀ : ℂ) + (ε : ℂ) * I).im = ε := by simp
      have h := mul_nonneg (hnevan₀ _ (by rw [hzim]; exact hε.ne') hεE) hε.le
      rwa [hzim, div_mul_cancel₀ _ hε.ne'] at h
    have him_le : (F (x₀ : ℂ)).im ≤ 0 := by
      refine le_of_tendsto (hray (-I) (by simp)) ?_
      filter_upwards [ev_ray_pos E' x₀ (-I) (neg_ne_zero.mpr I_ne_zero),
        self_mem_nhdsWithin] with ε hεE hε
      have hzim : ((x₀ : ℂ) + (ε : ℂ) * (-I)).im = -ε := by simp
      have hεpos : 0 < ε := hε; have hneg : -ε < 0 := by linarith
      have h := mul_nonpos_of_nonneg_of_nonpos (hnevan₀ _ (by rw [hzim]; exact hneg.ne) hεE) hneg.le
      rwa [hzim, div_mul_cancel₀ _ hneg.ne] at h
    linarith [hval_im]
  refine ⟨S, (poly.coeff 1).re, (poly.coeff 0).re, fun a => (coeff a 0).re,
    fun a ha => ⟨(hpp a ha).2.1, (hpp a ha).2.2.2, hq_eval_S a ha⟩, ha₁.2, fun z hqz => ?_⟩
  rw [hratio_eq z hqz, hS_simp z (fun hmem => hqz (hq_eval_S z hmem)), hpoly_eq z, pfVal]
  exact congrArg (fun c0 => ((poly.coeff 1).re : ℂ) * z + c0 +
    ∑ a ∈ S, ((coeff a 0).re : ℂ) / (z - a)) (Complex.ext rfl (by simp [ha₀_im]))

end PartialFractions

section MatrixLift

private noncomputable def polarizeMatrix {n : Type*} [DecidableEq n] (φ : (n → ℂ) → ℂ) :
    Matrix n n ℂ := fun i j =>
  let e : n → n → ℂ := fun k => Pi.single k 1
  (4 : ℂ)⁻¹ * (φ (e i + e j) - φ (e i - e j) -
    Complex.I * φ (e i + Complex.I • e j) + Complex.I * φ (e i - Complex.I • e j))

private lemma pol_eq0 {n : Type*} [Fintype n] (M : Matrix n n ℂ)
    (h : ∀ v : n → ℂ, star v ⬝ᵥ M *ᵥ v = 0) : M = 0 := by
  classical
  ext i j; apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  have hp := qf_pol M i j; simp only [h, sub_zero, mul_zero, add_zero] at hp; simpa using hp

private lemma eq_sum_pol {n ι : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (s : Finset ι) (w : ι → ℂ) (φ : ι → (n → ℂ) → ℂ)
    (h : ∀ v : n → ℂ, star v ⬝ᵥ M *ᵥ v = ∑ r ∈ s, w r * φ r v) :
    M = ∑ r ∈ s, w r • polarizeMatrix (φ r) := by
  ext i j; apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0); rw [qf_pol M i j, h, h, h, h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, polarizeMatrix, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

private noncomputable def negRoots (q : Polynomial ℂ) : Finset ℝ := by
  classical
  exact (q.roots.toFinset.filter (fun w => w.im = 0 ∧ w.re < 0)).image (fun w => -w.re)

private lemma negRoots_pos (q : Polynomial ℂ) : ∀ μ ∈ negRoots q, 0 < μ := by
  classical
  intro μ hμ; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hμ
  linarith [(Finset.mem_filter.mp hw).2.2]

private lemma sum_nonpos_poles (q : Polynomial ℂ) (hq : q ≠ 0) (S : Finset ℂ) (r : ℂ → ℝ)
    (hS : ∀ a ∈ S, a.im = 0 ∧ a.re ≤ 0 ∧ q.eval a = 0) (z : ℂ) :
    let c₀ : ℝ := if 0 ∈ S then r 0 else 0
    let c_ext : ℝ → ℝ := fun μ => if -(μ : ℂ) ∈ S then r (-(μ : ℂ)) else 0
    ∑ a ∈ S, (r a : ℂ) / (z - a) =
      (c₀ : ℂ) * z⁻¹ + ∑ μ ∈ negRoots q, (c_ext μ : ℂ) * (z + (μ : ℂ))⁻¹ := by
  classical
  intro c₀ c_ext
  have hsub : ∀ a ∈ S, a ≠ 0 → -a.re ∈ negRoots q ∧ -((-a.re : ℝ) : ℂ) = a := fun a ha ha0 => by
    obtain ⟨hi, hl, hq0⟩ := hS a ha
    exact ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hq0), hi,
        lt_of_le_of_ne hl fun h0 => ha0 (Complex.ext h0 hi)⟩, rfl⟩,
      Complex.ext (by simp) (by simp [hi])⟩
  have hsplit : ∑ a ∈ S, (r a : ℂ) / (z - a) =
      (c₀ : ℂ) * z⁻¹ + ∑ a ∈ S.erase 0, (r a : ℂ) / (z - a) := by
    dsimp only [c₀]; split_ifs with h0
    · rw [← Finset.add_sum_erase S _ h0, sub_zero, div_eq_mul_inv]
    · rw [Finset.erase_eq_of_notMem h0, Complex.ofReal_zero, zero_mul, zero_add]
  rw [hsplit]; congr 1
  have h1 : ∑ μ ∈ negRoots q, (c_ext μ : ℂ) * (z + (μ : ℂ))⁻¹ =
      ∑ μ ∈ (S.erase 0).image (fun a => -a.re), (c_ext μ : ℂ) * (z + (μ : ℂ))⁻¹ := by
    refine (Finset.sum_subset (fun μ hμ => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hμ
      exact (hsub a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)).1)
      fun μ hμL hnot => ?_).symm
    have hns : -(μ : ℂ) ∉ S := fun hm => hnot <| Finset.mem_image.mpr
      ⟨-(μ : ℂ), Finset.mem_erase.mpr ⟨by simp [(negRoots_pos q μ hμL).ne'], hm⟩, by simp⟩
    simp [c_ext, hns]
  rw [h1, Finset.sum_image]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have haS := Finset.mem_of_mem_erase ha
    have heq := (hsub a haS (Finset.ne_of_mem_erase ha)).2
    have hce : c_ext (-a.re) = r a := by
      have hre : (a.re : ℂ) = a := Complex.ext rfl (by simp [(hS a haS).1])
      dsimp only [c_ext]; simp only [Complex.ofReal_neg, neg_neg, hre, haS, ↓reduceIte]
    rw [hce, div_eq_mul_inv]; congr 2; rw [Complex.ext_iff]
    simp [(hS a haS).1, sub_eq_add_neg]
  · exact fun a ha b hb _ => Complex.ext (by linarith)
      (by rw [(hS a (Finset.mem_of_mem_erase ha)).1, (hS b (Finset.mem_of_mem_erase hb)).1])

private lemma pf_coeff_uniq (α₁ α₀ γ₀ : ℂ) (L : Finset ℝ) (hL : ∀ μ ∈ L, 0 < μ)
    (γ : ℝ → ℂ) (F : Finset ℂ) (hzero : ∀ z ∉ F,
      α₁ * z + α₀ + γ₀ * z⁻¹ + ∑ μ ∈ L, γ μ * (z + (μ : ℂ))⁻¹ = 0) :
    α₁ = 0 ∧ α₀ = 0 ∧ γ₀ = 0 ∧ ∀ μ ∈ L, γ μ = 0 := by
  classical
  have hα₁ : α₁ = 0 := by
    have h1 := (((tendsto_const_nhds (x := α₁)).mul (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun R hR =>
        (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne')).symm))).add
      ((tendsto_const_nhds (x := α₀)).mul tend_invC)).add
      ((tendsto_const_nhds (x := γ₀)).mul (tend_invC.mul tend_invC))
    have htot := h1.add (by simpa using tend_invC.mul (tend_cplx_top L γ))
    simp only [mul_one, mul_zero, add_zero] at htot
    have htend : Tendsto (fun R : ℝ => (R : ℂ)⁻¹ * (α₁ * (R : ℂ) + α₀ + γ₀ * (R : ℂ)⁻¹ +
        ∑ μ ∈ L, γ μ * ((R : ℂ) + (μ : ℂ))⁻¹)) atTop (𝓝 α₁) :=
      htot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by
        dsimp only; field_simp [Complex.ofReal_ne_zero.mpr hR.ne'])
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
      ((ev_ray_top F 0 1 one_ne_zero).mono fun R hR => by
        rw [zero_add, mul_one] at hR; simp [hzero (R : ℂ) hR]))
  have hα₀ : α₀ = 0 := tendsto_nhds_unique (by simpa using ((tendsto_const_nhds (x := α₀)).add
    ((tendsto_const_nhds (x := γ₀)).mul tend_invC)).add (tend_cplx_top L γ))
    (tendsto_const_nhds.congr' ((ev_ray_top F 0 1 one_ne_zero).mono fun R hR => by
      rw [zero_add, mul_one] at hR; simpa [hα₁] using (hzero (R : ℂ) hR).symm))
  let L' : Finset ℝ := insert 0 L; let γ' : ℝ → ℂ := fun μ => if μ = 0 then γ₀ else γ μ
  have h0_notL : (0 : ℝ) ∉ L := fun h => (hL 0 h).false
  have hγ' : ∀ μ ∈ L', γ' μ = 0 := fun μ hμ => by
    have hsum : Tendsto (fun ε : ℝ => ∑ ν ∈ L'.erase μ, γ' ν * ((-(μ : ℂ) +
        (ε : ℂ) * Complex.I) + (ν : ℂ))⁻¹) (𝓝[>] 0)
        (𝓝 (∑ ν ∈ L'.erase μ, γ' ν * (-(μ : ℂ) + (ν : ℂ))⁻¹)) :=
      tend_sum _ _ _ fun ν hν => tendsto_const_nhds.mul <| by
        have hne : -(μ : ℂ) + (ν : ℂ) ≠ 0 := fun h0 => (Finset.mem_erase.mp hν).1 <| by
          have := congrArg Complex.re h0; simp at this; linarith
        simpa using (((tendsto_const_nhds (x := -(μ : ℂ))).add
          (tend_real0.mul (tendsto_const_nhds (x := Complex.I)))).add
          (tendsto_const_nhds (x := (ν : ℂ)))).inv₀ (by simpa using hne)
    have hsum0 : Tendsto (fun ε : ℝ => ((ε : ℂ) * Complex.I) * ∑ ν ∈ L'.erase μ,
        γ' ν * ((-(μ : ℂ) + (ε : ℂ) * Complex.I) + (ν : ℂ))⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tend_real0.mul (tendsto_const_nhds (x := Complex.I))).mul hsum
    refine tendsto_nhds_unique (by simpa using (tendsto_const_nhds (x := γ' μ)).add hsum0)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev_ray_pos F (-(μ : ℂ)) Complex.I Complex.I_ne_zero,
      self_mem_nhdsWithin] with ε hεF hε
    have h := hzero (-(μ : ℂ) + (ε : ℂ) * Complex.I) hεF
    have hrew : ∑ ν ∈ L', γ' ν * ((-(μ : ℂ) + (ε : ℂ) * Complex.I) + (ν : ℂ))⁻¹ =
        γ₀ * (-(μ : ℂ) + (ε : ℂ) * Complex.I)⁻¹ +
          ∑ ν ∈ L, γ ν * ((-(μ : ℂ) + (ε : ℂ) * Complex.I) + (ν : ℂ))⁻¹ := by
      rw [Finset.sum_insert h0_notL]; simp only [γ', ↓reduceIte, Complex.ofReal_zero, add_zero]
      exact congrArg _ (Finset.sum_congr rfl fun ν hν => by simp [(hL ν hν).ne'])
    rw [hα₁, hα₀, zero_mul, add_zero, zero_add, ← hrew, ← Finset.add_sum_erase L' _ hμ] at h
    have hεI := mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') Complex.I_ne_zero
    calc (0 : ℂ) = ((ε : ℂ) * Complex.I) * (γ' μ * ((-(μ : ℂ) + (ε : ℂ) * Complex.I) + (μ : ℂ))⁻¹ +
            ∑ ν ∈ L'.erase μ, γ' ν * ((-(μ : ℂ) + (ε : ℂ) * Complex.I) + (ν : ℂ))⁻¹) := by
          rw [h, mul_zero]
      _ = _ := by rw [mul_add, neg_add_cancel_comm, mul_left_comm, mul_inv_cancel₀ hεI, mul_one]
  exact ⟨hα₁, hα₀, by simpa [γ'] using hγ' 0 (Finset.mem_insert_self 0 L),
    fun μ hμ => by simpa [γ', (hL μ hμ).ne'] using hγ' μ (Finset.mem_insert_of_mem hμ)⟩

private lemma mat_lift {n : Type*} [Fintype n] (P : Matrix n n (Polynomial ℂ))
    (q : Polynomial ℂ) (hq : q ≠ 0) (L : Finset ℝ) (hL : ∀ μ ∈ L, 0 < μ)
    (a₁ a₀ c₀ : (n → ℂ) → ℝ) (c : (n → ℂ) → ℝ → ℝ)
    (hrep_v : ∀ v z, z ≠ 0 → q.eval z ≠ 0 → (∀ μ ∈ L, z + (μ : ℂ) ≠ 0) →
      star v ⬝ᵥ (evalRatMatrix P q z *ᵥ v) = (a₁ v : ℂ) * z + (a₀ v : ℂ) +
        (c₀ v : ℂ) * z⁻¹ + ∑ μ ∈ L, (c v μ : ℂ) * (z + (μ : ℂ))⁻¹) :
    ∃ (d : ℕ) (lam : Fin d → ℝ) (A B C₀ : Matrix n n ℂ) (C : Fin d → Matrix n n ℂ),
      (∀ j, 0 < lam j) ∧ Function.Injective lam ∧
      (∀ φ : ℝ → ℂ, ∑ j, φ (lam j) = ∑ μ ∈ L, φ μ) ∧
      A.IsHermitian ∧ B.IsHermitian ∧ C₀.IsHermitian ∧ (∀ j, (C j).IsHermitian) ∧
      (∀ v, star v ⬝ᵥ A *ᵥ v = (a₁ v : ℂ)) ∧ (∀ v, star v ⬝ᵥ B *ᵥ v = (a₀ v : ℂ)) ∧
      (∀ v, star v ⬝ᵥ C₀ *ᵥ v = (c₀ v : ℂ)) ∧ (∀ j v, star v ⬝ᵥ (C j) *ᵥ v = (c v (lam j) : ℂ)) ∧
      (∀ z : ℂ, z ≠ 0 → q.eval z ≠ 0 → (∀ j, z + (lam j : ℂ) ≠ 0) →
        evalRatMatrix P q z = z • A + B + z⁻¹ • C₀ + ∑ j, (z + (lam j : ℂ))⁻¹ • C j) := by
  classical
  let iso : Fin L.card ≃o L := L.orderIsoOfFin rfl; let lam : Fin L.card → ℝ := fun j => (iso j : ℝ)
  let A := polarizeMatrix (fun v => (a₁ v : ℂ)); let B := polarizeMatrix (fun v => (a₀ v : ℂ))
  let C₀ := polarizeMatrix (fun v => (c₀ v : ℂ))
  let C_val : ℝ → Matrix n n ℂ := fun μ => polarizeMatrix (fun v => (c v μ : ℂ))
  let C : Fin L.card → Matrix n n ℂ := fun j => C_val (lam j)
  have hsum_lam : ∀ φ : ℝ → ℂ, ∑ j, φ (lam j) = ∑ μ ∈ L, φ μ := fun φ => by
    have hcomp := Equiv.sum_comp iso.toEquiv (fun x : L => φ (x : ℝ))
    simp only [RelIso.coe_fn_toEquiv] at hcomp; exact hcomp.trans (Finset.sum_coe_sort L φ)
  have hmat_eq : ∀ z : ℂ, z ≠ 0 → q.eval z ≠ 0 → (∀ j, z + (lam j : ℂ) ≠ 0) →
      evalRatMatrix P q z = z • A + B + z⁻¹ • C₀ + ∑ j, (z + (lam j : ℂ))⁻¹ • C j := by
    intro z hz0 hqz hzlam; have hzL : ∀ μ ∈ L, z + (μ : ℂ) ≠ 0 := fun μ hμ => by
      have hcoe : lam (iso.symm ⟨μ, hμ⟩) = μ := congrArg Subtype.val (iso.apply_symm_apply ⟨μ, hμ⟩)
      simpa [hcoe] using hzlam (iso.symm ⟨μ, hμ⟩)
    let w : Fin 3 ⊕ Fin L.card → ℂ
      | Sum.inl 0 => z | Sum.inl 1 => 1 | Sum.inl 2 => z⁻¹
      | Sum.inr j => (z + (lam j : ℂ))⁻¹
    let φ : Fin 3 ⊕ Fin L.card → (n → ℂ) → ℂ
      | Sum.inl 0 => fun v => (a₁ v : ℂ) | Sum.inl 1 => fun v => (a₀ v : ℂ)
      | Sum.inl 2 => fun v => (c₀ v : ℂ) | Sum.inr j => fun v => (c v (lam j) : ℂ)
    have hquad := eq_sum_pol (evalRatMatrix P q z) Finset.univ w φ fun v => by
      rw [hrep_v v z hz0 hqz hzL, Fintype.sum_sum_type, Fin.sum_univ_three]
      simp only [w, φ, one_mul]
      rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _,
        ← hsum_lam (fun μ => (z + (μ : ℂ))⁻¹ * (c v μ : ℂ))]; ring
    rw [hquad, Fintype.sum_sum_type, Fin.sum_univ_three]
    simp only [w, φ, one_smul, A, B, C₀, C, C_val]
  have hquad_eq (v : n → ℂ) : star v ⬝ᵥ A *ᵥ v = (a₁ v : ℂ) ∧ star v ⬝ᵥ B *ᵥ v = (a₀ v : ℂ) ∧
      star v ⬝ᵥ C₀ *ᵥ v = (c₀ v : ℂ) ∧ ∀ μ ∈ L, star v ⬝ᵥ (C_val μ) *ᵥ v = (c v μ : ℂ) := by
    let F := {0} ∪ q.roots.toFinset ∪ L.image (fun μ : ℝ => -(μ : ℂ))
    have hzero : ∀ z ∉ F, (star v ⬝ᵥ A *ᵥ v - (a₁ v : ℂ)) * z +
        (star v ⬝ᵥ B *ᵥ v - (a₀ v : ℂ)) + (star v ⬝ᵥ C₀ *ᵥ v - (c₀ v : ℂ)) * z⁻¹ +
        ∑ μ ∈ L, (star v ⬝ᵥ C_val μ *ᵥ v - (c v μ : ℂ)) * (z + (μ : ℂ))⁻¹ = 0 := fun z hzF => by
      simp only [F, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, not_or] at hzF
      have hzL : ∀ μ ∈ L, z + (μ : ℂ) ≠ 0 := fun μ hμ h0 =>
        hzF.2 ⟨μ, hμ, (eq_neg_of_add_eq_zero_left h0).symm⟩
      have hm := congrArg (fun M : Matrix n n ℂ => star v ⬝ᵥ M *ᵥ v)
        (hmat_eq z hzF.1.1 (eval_ne_rt hq hzF.1.2) fun j => hzL (iso j : ℝ) (iso j).2)
      rw [hrep_v v z hzF.1.1 (eval_ne_rt hq hzF.1.2) hzL] at hm
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_sum, smul_eq_mul] at hm
      rw [hsum_lam (fun μ => (z + (μ : ℂ))⁻¹ * (star v ⬝ᵥ C_val μ *ᵥ v))] at hm
      have hsub : ∑ μ ∈ L, (star v ⬝ᵥ C_val μ *ᵥ v - (c v μ : ℂ)) * (z + (μ : ℂ))⁻¹ =
          (∑ μ ∈ L, (z + (μ : ℂ))⁻¹ * (star v ⬝ᵥ C_val μ *ᵥ v)) -
            ∑ μ ∈ L, (c v μ : ℂ) * (z + (μ : ℂ))⁻¹ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hsub]; linear_combination -hm
    obtain ⟨h1, h2, h3, h4⟩ := pf_coeff_uniq _ _ _ L hL _ F hzero
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3,
      fun μ hμ => sub_eq_zero.mp (h4 μ hμ)⟩
  refine ⟨L.card, lam, A, B, C₀, C, fun j => hL _ (iso j).2,
    fun _ _ h => iso.injective (Subtype.ext h), hsum_lam,
    herm_of_im0 fun v => by rw [(hquad_eq v).1, Complex.ofReal_im],
    herm_of_im0 fun v => by rw [(hquad_eq v).2.1, Complex.ofReal_im],
    herm_of_im0 fun v => by rw [(hquad_eq v).2.2.1, Complex.ofReal_im],
    fun j => herm_of_im0 fun v => by rw [(hquad_eq v).2.2.2 _ (iso j).2, Complex.ofReal_im],
    fun v => (hquad_eq v).1, fun v => (hquad_eq v).2.1, fun v => (hquad_eq v).2.2.1,
    fun j v => (hquad_eq v).2.2.2 _ (iso j).2, hmat_eq⟩

end MatrixLift

section Corollary4_2Full

open Complex (I ofReal_ne_zero ofReal_div ofReal_neg ofReal_sum ofReal_inv continuous_im
  continuous_re im_ofReal_mul star_def conj_ofReal conj_I nonneg_iff inv_I I_ne_zero I_sq I_mul_im)

private lemma tend_pole_ray (S : Finset ℂ) (a₁ a₀ : ℝ) (c : ℂ → ℝ)
    (a : ℂ) (ha : a ∈ S) (u : ℂ) (hu : u ≠ 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * pfVal a₁ a₀ S c (a + (ε : ℂ) * u))
      (𝓝[>] 0) (𝓝 ((c a : ℂ) / u)) := by
  let tail : ℂ → ℂ := fun z => (a₁ : ℂ) * z + (a₀ : ℂ) + ∑ b ∈ S.erase a, (c b : ℂ) / (z - b)
  have htail_cont : ContinuousAt tail a :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.add <|
      tend_sum _ _ _ fun b hb => tendsto_const_nhds.div
        (continuous_id.sub continuous_const).continuousAt
        (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
  have htail0 : Tendsto (fun ε : ℝ => (ε : ℂ) * tail (a + (ε : ℂ) * u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tend_real0.mul (htail_cont.tendsto.comp (tend_ray0 a u))
  have htot := (tendsto_const_nhds (x := (c a : ℂ) / u)).add htail0; rw [add_zero] at htot
  refine htot.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
  have hterm : (ε : ℂ) * ((c a : ℂ) / (a + (ε : ℂ) * u - a)) = (c a : ℂ) / u := by
    rw [add_sub_cancel_left]; field_simp [ofReal_ne_zero.mpr hε.ne', hu]
  dsimp only [pfVal]; rw [← Finset.add_sum_erase S _ ha, ← hterm]; dsimp only [tail]; ring

private lemma k2_pole_info (q : Polynomial ℂ) (hq : q ≠ 0) (S : Finset ℂ) (a₁ a₀ : ℝ) (c : ℂ → ℝ)
    (hS : ∀ a ∈ S, a.im = 0 ∧ c a < 0 ∧ q.eval a = 0)
    (hk2 : ∀ z : ℂ, z.im ≠ 0 → q.eval z ≠ 0 → 0 ≤ -((star z * pfVal a₁ a₀ S c z).im / z.im)) :
    (∀ a ∈ S, a.re < 0) ∧ 0 ≤ a₀ + ∑ a ∈ S, c a / (-a.re) := by
  have hneg_root : ∀ a ∈ S, a.re < 0 := fun a ha => by
    obtain ⟨haim, hca_neg, _⟩ := hS a ha; by_contra ha_nonneg; push Not at ha_nonneg
    rcases eq_or_lt_of_le ha_nonneg with ha0 | hapos
    · have haC : a = 0 := Complex.ext ha0.symm haim
      let u : ℂ := 1 + I
      have hu : u ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [u] at this
      have hc : -(star u * ((c a : ℂ) / u)).im = c a := by
        have hI : star u / u = -I := by
          rw [div_eq_iff hu]; simp only [u, star_def, map_add, map_one, conj_I]
          ring_nf; rw [I_sq]; ring
        rw [mul_div_assoc', mul_comm (star u), ← mul_div_assoc', hI]; simp
      have htend : Tendsto (fun ε : ℝ =>
          -(star ((ε : ℂ) * u) * pfVal a₁ a₀ S c ((ε : ℂ) * u)).im) (𝓝[>] 0) (𝓝 (c a)) := by
        rw [← hc]
        refine (continuous_im.continuousAt.tendsto.comp ((tendsto_const_nhds (x := star u)).mul
          (tend_pole_ray S a₁ a₀ c a ha u hu)).neg).congr'
          (Filter.Eventually.mono self_mem_nhdsWithin fun ε _ => ?_)
        dsimp only [Function.comp_def]; rw [Complex.neg_im, haC, zero_add]; congr 2
        rw [star_mul, star_def, conj_ofReal]; ring
      have hge : 0 ≤ c a := ge_of_tendsto htend <| by
        filter_upwards [ev_q_pos q hq 0 u hu, self_mem_nhdsWithin] with ε hqz hε
        rw [zero_add] at hqz; have hzim : ((ε : ℂ) * u).im = ε := by simp [u]
        have h := mul_nonneg (hk2 ((ε : ℂ) * u) (by rw [hzim]; exact hε.ne') hqz) hε.le
        rwa [hzim, neg_mul, div_mul_cancel₀ _ hε.ne'] at h
      linarith
    · have hstar : Tendsto (fun ε : ℝ => star (a + (ε : ℂ) * I)) (𝓝[>] 0) (𝓝 a) := by
        have hst : starRingEnd ℂ a = a := Complex.ext rfl (by simp [haim])
        simpa [Function.comp_def, star_def, hst] using
          continuous_star.continuousAt.tendsto.comp (tend_ray0 a I)
      have hc : -(a * ((c a : ℂ) / I)).im = a.re * c a := by
        rw [div_eq_mul_inv, inv_I]; simp [haim, Complex.mul_im]
      have htend : Tendsto (fun ε : ℝ => -(ε * (star (a + (ε : ℂ) * I) *
          pfVal a₁ a₀ S c (a + (ε : ℂ) * I)).im)) (𝓝[>] 0) (𝓝 (a.re * c a)) := by
        rw [← hc]; refine (continuous_im.continuousAt.tendsto.comp (hstar.mul
          (tend_pole_ray S a₁ a₀ c a ha I I_ne_zero)).neg).congr'
          (Filter.Eventually.mono self_mem_nhdsWithin fun ε _ => ?_)
        dsimp only [Function.comp_def]; rw [Complex.neg_im, ← im_ofReal_mul]; congr 2; ring
      have hge : 0 ≤ a.re * c a := ge_of_tendsto htend <| by
        filter_upwards [ev_q_pos q hq a I I_ne_zero, self_mem_nhdsWithin] with ε hqz hε
        have hzim : (a + (ε : ℂ) * I).im = ε := by simp [haim]
        have h := mul_nonneg (hk2 _ (by rw [hzim]; exact hε.ne') hqz) (sq_nonneg ε)
        rw [hzim] at h
        have h2 : -(ε * (star (a + (ε : ℂ) * I) * pfVal a₁ a₀ S c (a + (ε : ℂ) * I)).im) =
            -((star (a + (ε : ℂ) * I) * pfVal a₁ a₀ S c (a + (ε : ℂ) * I)).im / ε) * ε ^ 2 := by
          field_simp [hε.ne']
        rw [h2]; exact h
      linarith [mul_neg_of_pos_of_neg hapos hca_neg]
  have hzero_val : 0 ≤ a₀ + ∑ a ∈ S, c a / (-a.re) := by
    have h0_notS : (0 : ℂ) ∉ S := fun hmem => by have := hneg_root 0 hmem; simp at this
    have hval_re : (pfVal a₁ a₀ S c 0).re = a₀ + ∑ a ∈ S, c a / (-a.re) := by
      simp only [pfVal, mul_zero, zero_add, zero_sub, Complex.add_re, Complex.ofReal_re,
        Complex.re_sum]
      exact congrArg _ (Finset.sum_congr rfl fun a ha => by
        rw [neg_of_im_zero (hS a ha).1, ← ofReal_div, Complex.ofReal_re])
    have htend : Tendsto (fun ε : ℝ =>
        -((star ((ε : ℂ) * I) * pfVal a₁ a₀ S c ((ε : ℂ) * I)).im / ε))
        (𝓝[>] 0) (𝓝 (a₀ + ∑ a ∈ S, c a / (-a.re))) := by
      rw [← hval_re]
      refine (continuous_re.continuousAt.tendsto.comp ((cont_pf h0_notS).tendsto.comp
        (tend_ray0 0 I))).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
      have hmul : star ((ε : ℂ) * I) * pfVal a₁ a₀ S c ((ε : ℂ) * I) =
          -((ε : ℂ) * (I * pfVal a₁ a₀ S c ((ε : ℂ) * I))) := by
        rw [star_mul, star_def, conj_ofReal, conj_I]; ring
      dsimp only [Function.comp_def]; rw [zero_add]
      change (pfVal a₁ a₀ S c ((ε : ℂ) * I)).re = -((star ((ε : ℂ) * I) * _).im / ε)
      rw [hmul, Complex.neg_im, im_ofReal_mul, I_mul_im, neg_div, neg_neg,
        mul_div_cancel_left₀ _ hε.ne']
    refine ge_of_tendsto htend ?_
    filter_upwards [ev_q_pos q hq 0 I I_ne_zero, self_mem_nhdsWithin] with ε hqz hε
    rw [zero_add] at hqz; have hzim : ((ε : ℂ) * I).im = ε := by simp
    simpa [hzim] using hk2 ((ε : ℂ) * I) (by rw [hzim]; exact hε.ne') hqz
  exact ⟨hneg_root, hzero_val⟩

/-- **Corollary 4.2 (Full Rational Converse, `RationalFunction11.tex`, lines 832–835)**:
any rational `M_n(ℂ)`-valued function `P(z) / q(z)` (`q ≠ 0`) satisfying the two pointwise
kernel positivity conditions off `ℝ` and the roots of `q` agrees with a `ClassGRep n d`
representation away from `q.roots` and `rep.poleSet`. -/
theorem exists_classGRep_of_rational_two_kernel_pos
    {n : Type*} [Fintype n] (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ) (hq : q ≠ 0)
    (hk1 : ∀ z : ℂ, z ≠ star z → q.eval z ≠ 0 → (firstKernel (evalRatMatrix P q z) z).PosSemidef)
    (hk2 : ∀ z : ℂ, z ≠ star z → q.eval z ≠ 0 →
      (-secondKernel (evalRatMatrix P q z) z).PosSemidef) :
    ∃ (d : ℕ) (rep : ClassGRep n d),
      ∀ z : ℂ, q.eval z ≠ 0 → z ∉ rep.poleSet → evalRatMatrix P q z = rep.eval z := by
  classical
  have hscalar : ∀ v : n → ℂ, ∃ (S : Finset ℂ) (a₁ a₀ : ℝ) (c : ℂ → ℝ),
      (∀ a ∈ S, a.im = 0 ∧ a.re < 0 ∧ c a < 0 ∧ q.eval a = 0) ∧
      0 ≤ a₁ ∧ 0 ≤ a₀ + ∑ a ∈ S, c a / (-a.re) ∧
      (∀ z : ℂ, q.eval z ≠ 0 → star v ⬝ᵥ (evalRatMatrix P q z *ᵥ v) = pfVal a₁ a₀ S c z) := by
    intro v
    obtain ⟨S, a₁, a₀, c, hS, ha₁, hpf⟩ := scalar_nev_pf (quadPoly P v) q hq q.roots.toFinset
      fun z hzim hz => by
        rw [← quadPoly_eval_div]
        exact dot_k1_nn hzim (hk1 z (ne_star_im hzim) (eval_ne_rt hq hz)) v
    obtain ⟨hneg_root, hzero_val⟩ := k2_pole_info q hq S a₁ a₀ c hS fun z hzim hqz => by
      rw [← hpf z hqz, ← quadPoly_eval_div]; exact dot_k2_nn hzim (hk2 z (ne_star_im hzim) hqz) v
    exact ⟨S, a₁, a₀, c, fun a ha => ⟨(hS a ha).1, hneg_root a ha, (hS a ha).2.1, (hS a ha).2.2⟩,
      ha₁, hzero_val, fun z hqz => by rw [quadPoly_eval_div, hpf z hqz]⟩
  choose S a₁ a₀ c hS ha₁ hzero_val hrep_v using hscalar
  let c_ext : (n → ℂ) → ℝ → ℝ := fun v μ => if -(μ : ℂ) ∈ S v then c v (-(μ : ℂ)) else 0
  have hsum_eq : ∀ v z, ∑ a ∈ S v, (c v a : ℂ) / (z - a) =
      ∑ μ ∈ negRoots q, (c_ext v μ : ℂ) * (z + (μ : ℂ))⁻¹ := fun v z => by
    have h0 : (0 : ℂ) ∉ S v := fun hmem => by have := (hS v 0 hmem).2.1; simp at this
    simpa [h0, c_ext] using sum_nonpos_poles q hq (S v) (c v)
      (fun a ha => ⟨(hS v a ha).1, (hS v a ha).2.1.le, (hS v a ha).2.2.2⟩) z
  obtain ⟨d, lam, A, B, C₀, C, hlam_pos, hlam_inj, hsum_lam, hA_h, hB_h, _, hC_h,
      hAq, hBq, hC₀q, hCq, hmat⟩ :=
    mat_lift P q hq (negRoots q) (negRoots_pos q) a₁ a₀ (fun _ => 0) c_ext fun v z _ hqz _ => by
      rw [hrep_v v z hqz, pfVal, hsum_eq v z, Complex.ofReal_zero, zero_mul, add_zero]
  have hC₀_zero : C₀ = 0 := pol_eq0 C₀ (by simpa using hC₀q)
  have hC_pos : ∀ j, (-C j).PosSemidef := fun j =>
    psd_of_quad (hC_h j).neg (f := fun v => -(c_ext v (lam j))) (fun v => by
        dsimp only [c_ext]; split_ifs with hmem
        · linarith [(hS v _ hmem).2.2.1]
        · simp)
      (fun v => by rw [Matrix.neg_mulVec, dotProduct_neg, hCq j v, ofReal_neg])
  have h0_pos : (B - ∑ j, ((lam j : ℂ)⁻¹) • (-C j)).PosSemidef := by
    have hherm : (B - ∑ j, ((lam j : ℂ)⁻¹) • (-C j)).IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.IsHermitian.apply hB_h, Matrix.IsHermitian.apply (hC_h _)]
    refine posSemidef_of_isHermitian_of_forall_dotProduct hherm fun v => ?_
    simp only [Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_sum, dotProduct_smul, smul_eq_mul, hBq v, Matrix.neg_mulVec, dotProduct_neg,
      hCq _ v, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    have hsum_L0 : ∑ j : Fin d, (lam j : ℂ)⁻¹ * (c_ext v (lam j) : ℂ) =
        ∑ a ∈ S v, ((c v a / (-a.re) : ℝ) : ℂ) := by
      rw [hsum_lam (fun μ => (μ : ℂ)⁻¹ * (c_ext v μ : ℂ))]
      have h0 := (hsum_eq v 0).symm; simp only [zero_sub, zero_add] at h0
      rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _, h0]
      exact Finset.sum_congr rfl fun a ha => by rw [neg_of_im_zero (hS v a ha).1, ← ofReal_div]
    rw [hsum_L0, ← ofReal_sum, ← Complex.ofReal_add]; exact nonneg_iff.mpr ⟨hzero_val v, rfl⟩
  have hB_pos : B.PosSemidef := by
    rw [show B = (B - ∑ j, ((lam j : ℂ)⁻¹) • (-C j)) + ∑ j, ((lam j : ℂ)⁻¹) • (-C j) by abel]
    exact h0_pos.add (Matrix.posSemidef_sum _ fun j _ => by
      simpa only [ofReal_inv] using
        posSemidef_smul_real (hC_pos j) (inv_nonneg.mpr (hlam_pos j).le))
  let rep : ClassGRep n d :=
    { A := A, B := B, lam := lam, C := fun j => -C j, lam_pos := hlam_pos,
      lam_injective := hlam_inj, A_posSemidef := psd_of_quad hA_h ha₁ hAq,
      B_posSemidef := hB_pos, C_posSemidef := hC_pos, at_zero_posSemidef := h0_pos }
  refine ⟨d, rep, fun z hqz hzpole => ?_⟩
  have hne : ∀ j, z + (lam j : ℂ) ≠ 0 :=
    fun j h0 => hzpole ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
  have hrep_eq : z • A + B + z⁻¹ • C₀ + ∑ j, (z + (lam j : ℂ))⁻¹ • C j = rep.eval z := by
    rw [hC₀_zero, smul_zero, add_zero, ClassGRep.eval_def]
    simp only [rep, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg, neg_neg]
  by_cases hz0 : z = 0
  · subst hz0; ext i j
    have hev : Tendsto (fun ε : ℝ => evalRatMatrix P q ((ε : ℂ) * I) i j)
        (𝓝[>] 0) (𝓝 (evalRatMatrix P q 0 i j)) := by
      have hc : ContinuousAt (fun w : ℂ => evalRatMatrix P q w i j) 0 := by
        simp only [evalRatMatrix_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        exact (q.continuous.continuousAt.inv₀ hqz).mul (P i j).continuous.continuousAt
      simpa [Function.comp_def] using hc.tendsto.comp (tend_ray0 0 I)
    have hrep_tend : Tendsto (fun ε : ℝ => rep.eval ((ε : ℂ) * I) i j) (𝓝[>] 0)
        (𝓝 (rep.eval 0 i j)) := by
      simpa [Function.comp_def] using (cont_rep rep hzpole i j).tendsto.comp (tend_ray0 0 I)
    refine tendsto_nhds_unique hev (hrep_tend.congr' ?_)
    filter_upwards [ev_q_pos q hq 0 I I_ne_zero, self_mem_nhdsWithin] with ε hqz' hε
    rw [zero_add] at hqz'
    have hmat' := hmat ((ε : ℂ) * I) (mul_ne_zero (ofReal_ne_zero.mpr hε.ne') I_ne_zero) hqz'
      fun k h0 => by have him := congrArg Complex.im h0; simp [hε.ne'] at him
    rw [hC₀_zero, smul_zero, add_zero] at hmat'
    rw [hmat', ClassGRep.eval_def]; simp [rep, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  · rw [hmat z hz0 hqz hne, hrep_eq]

/-- **Corollary 4.2 (Reduced Rational Characterization, `RationalFunction11.tex`, lines 832–835)**:
if `P(z) / q(z)` is reduced (`q(a) = 0 → ∃ i j, P_{ij}(a) ≠ 0`) and satisfies the two pointwise
kernel positivity conditions off `ℝ` and the roots of `q`, then `evalRatMatrix P q ∈ 𝒢`. -/
theorem isInClassG_of_reduced_rational_two_kernel_pos
    {n : Type*} [Fintype n] (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ) (hq : q ≠ 0)
    (hred : ∀ a : ℂ, q.eval a = 0 → ∃ i j, (P i j).eval a ≠ 0)
    (hk1 : ∀ z : ℂ, z ≠ star z → q.eval z ≠ 0 → (firstKernel (evalRatMatrix P q z) z).PosSemidef)
    (hk2 : ∀ z : ℂ, z ≠ star z → q.eval z ≠ 0 →
      (-secondKernel (evalRatMatrix P q z) z).PosSemidef) :
    IsInClassG (evalRatMatrix P q) := by
  obtain ⟨d, rep, hrep⟩ := exists_classGRep_of_rational_two_kernel_pos P q hq hk1 hk2
  have hroot_in_pole : ∀ a : ℂ, q.eval a = 0 → a ∈ rep.poleSet := fun a ha => by
    by_contra hnot; obtain ⟨i, j, hij⟩ := hred a ha
    have hcont : ContinuousAt (fun w : ℂ => q.eval w * rep.eval w i j) a :=
      q.continuous.continuousAt.mul (cont_rep rep hnot i j)
    have hlim0 : Tendsto (fun ε : ℝ => (P i j).eval (a + (ε : ℂ) * I))
        (𝓝[>] 0) (𝓝 (q.eval a * rep.eval a i j)) := by
      refine (hcont.tendsto.comp (tend_ray0 a I)).congr' ?_
      filter_upwards [ev_ray_pos (q.roots.toFinset ∪ Finset.univ.image
        (fun k => -(rep.lam k : ℂ))) a I I_ne_zero] with ε hε
      rw [Finset.mem_union, Finset.mem_image, not_or] at hε
      have hqz := eval_ne_rt hq hε.1
      have hev := congrFun
        (congrFun (hrep _ hqz fun ⟨k, hk⟩ => hε.2 ⟨k, Finset.mem_univ k, hk⟩) i) j
      simp only [evalRatMatrix_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hev
      change q.eval (a + (ε : ℂ) * I) * rep.eval (a + (ε : ℂ) * I) i j =
        (P i j).eval (a + (ε : ℂ) * I)
      rw [← hev, ← mul_assoc, mul_inv_cancel₀ hqz, one_mul]
    have heq := tendsto_nhds_unique ((P i j).continuous.continuousAt.tendsto.comp (tend_ray0 a I))
      hlim0
    rw [ha, zero_mul] at heq; exact hij heq
  exact ⟨d, rep, fun z hz => hrep z (fun hq0 => hz (hroot_in_pole z hq0)) hz⟩

/-- **Corollary 4.2 (Full Reduced Rational Equivalence, `RationalFunction11.tex`, lines 832–835)**:
a reduced rational `M_n(ℂ)`-valued function `P(z) / q(z)` belongs to `𝒢` if and only if
`(f(z) - f(z)ᴴ) / (z - conj z) ≥ 0` and `(conj z · f(z) - z · f(z)ᴴ) / (z - conj z) ≤ 0`
for all `z ≠ conj z` with `q(z) ≠ 0`. -/
theorem isInClassG_iff_two_kernel_pos_of_reduced_rational
    {n : Type*} [Fintype n] (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ) (hq : q ≠ 0)
    (hred : ∀ a : ℂ, q.eval a = 0 → ∃ i j, (P i j).eval a ≠ 0) :
    IsInClassG (evalRatMatrix P q) ↔ ∀ z : ℂ, z ≠ star z → q.eval z ≠ 0 →
        (firstKernel (evalRatMatrix P q z) z).PosSemidef ∧
          (-secondKernel (evalRatMatrix P q z) z).PosSemidef :=
  ⟨fun ⟨_, _, hrep⟩ _ hz _ => classG_two_kernel_pos hrep hz,
   fun h => isInClassG_of_reduced_rational_two_kernel_pos P q hq hred
     (fun z hz hqz => (h z hz hqz).1) (fun z hz hqz => (h z hz hqz).2)⟩

end Corollary4_2Full

section Proposition4_1Converse

private lemma schwarz_poly {n : Type*} [Fintype n]
    (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ) (hq : q ≠ 0) (v : n → ℂ)
    (hpos : ∀ x : ℝ, 0 < x → q.eval (x : ℂ) ≠ 0 → (evalRatMatrix P q (x : ℂ)).PosSemidef) :
    quadPoly P v * q.map (starRingEnd ℂ) = (quadPoly P v).map (starRingEnd ℂ) * q := by
  classical
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
  let M₀ : ℝ := 1 + ∑ w ∈ q.roots.toFinset, |w.re|; let f : ℕ → ℂ := fun k => ((M₀ + k : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    have hre := congrArg Complex.re h; simp only [f, Complex.ofReal_re] at hre
    exact Nat.cast_injective (add_left_cancel hre)
  refine (Set.infinite_range_of_injective hf_inj).mono ?_; rintro z ⟨k, rfl⟩
  have hxk_pos : 0 < M₀ + k := by
    have : 0 ≤ ∑ w ∈ q.roots.toFinset, |w.re| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hqz : q.eval (f k) ≠ 0 := fun h0 => by
    have hmem := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)
    have hle := (le_abs_self (f k).re).trans (Finset.single_le_sum
      (f := fun w : ℂ => |w.re|) (fun _ _ => abs_nonneg _) hmem)
    simp only [f, Complex.ofReal_re] at hle; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have him0 : ((quadPoly P v).eval (f k) / q.eval (f k)).im = 0 := by
    rw [← quadPoly_eval_div]; have hstar : star (star v ⬝ᵥ evalRatMatrix P q (f k) *ᵥ v) =
        star v ⬝ᵥ evalRatMatrix P q (f k) *ᵥ v := by
      rw [← star_dot_mv, (hpos (M₀ + k) hxk_pos hqz).isHermitian]
    have him' := congrArg Complex.im hstar; simp at him'; linarith
  have hrat_star : star ((quadPoly P v).eval (f k) / q.eval (f k)) =
      (quadPoly P v).eval (f k) / q.eval (f k) :=
    Complex.ext (by rw [Complex.star_def, Complex.conj_re])
      (by rw [Complex.star_def, Complex.conj_im, him0, neg_zero])
  have hp_st : ((quadPoly P v).map (starRingEnd ℂ)).eval (f k) =
      star ((quadPoly P v).eval (f k)) := by
    simpa [f] using Polynomial.eval_map_apply (p := quadPoly P v) (f := starRingEnd ℂ) (f k)
  have hq_st : (q.map (starRingEnd ℂ)).eval (f k) = star (q.eval (f k)) := by
    simpa [f] using Polynomial.eval_map_apply (p := q) (f := starRingEnd ℂ) (f k)
  change (quadPoly P v * q.map (starRingEnd ℂ) -
    (quadPoly P v).map (starRingEnd ℂ) * q).eval (f k) = 0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, hp_st, hq_st]
  have hdiv_eq : star ((quadPoly P v).eval (f k)) / star (q.eval (f k)) =
      (quadPoly P v).eval (f k) / q.eval (f k) := by rw [← star_div₀]; exact hrat_star
  linear_combination -(div_eq_div_iff (star_ne_zero.mpr hqz) hqz).mp hdiv_eq

/-- **Proposition 4.1 (Full Analytic Converse, `RationalFunction11.tex`, lines 815–828)**:
any rational `M_n(ℂ)`-valued function `P(z) / q(z)` (`q ≠ 0`) with non-positive Hermitian
imaginary part in the upper half-plane and positive semidefinite values on `(0, ∞)` agrees
with a `RationalStieltjesRep n d` representation away from `{0}`, `q.roots`, and `srep.poleSet`. -/
theorem exists_rationalStieltjesRep_of_analytic_props
    {n : Type*} [Fintype n] (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ) (hq : q ≠ 0)
    (him : ∀ z : ℂ, 0 < z.im → q.eval z ≠ 0 → (-hermIm (evalRatMatrix P q z)).PosSemidef)
    (hpos : ∀ x : ℝ, 0 < x → q.eval (x : ℂ) ≠ 0 → (evalRatMatrix P q (x : ℂ)).PosSemidef) :
    ∃ (d : ℕ) (srep : RationalStieltjesRep n d),
      ∀ z : ℂ, z ≠ 0 → q.eval z ≠ 0 → z ∉ srep.poleSet → evalRatMatrix P q z = srep.eval z := by
  classical
  have hscalar : ∀ v : n → ℂ, ∃ (S : Finset ℂ) (a₀ : ℝ) (r : ℂ → ℝ),
      (∀ a ∈ S, a.im = 0 ∧ a.re ≤ 0 ∧ 0 < r a ∧ q.eval a = 0) ∧ 0 ≤ a₀ ∧
      (∀ z : ℂ, q.eval z ≠ 0 → star v ⬝ᵥ (evalRatMatrix P q z *ᵥ v) = pfVal 0 a₀ S r z) := by
    intro v; let p := quadPoly P v; have hpq_schwarz := schwarz_poly P q hq v hpos
    let E := q.roots.toFinset ∪ q.roots.toFinset.image star
    have hnevan_neg : ∀ z : ℂ, z.im ≠ 0 → z ∉ E → 0 ≤ ((-p).eval z / q.eval z).im / z.im :=
      fun z hzim hzE => by
        simp only [E, Finset.mem_union, Finset.mem_image, not_or] at hzE
        have hqz := eval_ne_rt hq hzE.1
        have hqst : q.eval (star z) ≠ 0 := fun h0 => hzE.2
          ⟨star z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0), star_star z⟩
        rcases lt_or_gt_of_ne hzim with hzneg | hzpos
        · have him_le : (p.eval (star z) / q.eval (star z)).im ≤ 0 := by
            have h := dot_hi_nn (him (star z) (by simp [hzneg]) hqst) v
            rw [quadPoly_eval_div] at h; linarith
          have hp_st : (p.map (starRingEnd ℂ)).eval z = star (p.eval (star z)) := by
            simpa [p] using Polynomial.eval_map_apply (p := p) (f := starRingEnd ℂ) (star z)
          have hq_st : (q.map (starRingEnd ℂ)).eval z = star (q.eval (star z)) := by
            simpa using Polynomial.eval_map_apply (p := q) (f := starRingEnd ℂ) (star z)
          have hev := congrArg (Polynomial.eval z) hpq_schwarz
          simp only [Polynomial.eval_mul] at hev
          have hdiv : p.eval z / q.eval z = star (p.eval (star z) / q.eval (star z)) := by
            rw [star_div₀, ← hp_st, ← hq_st,
              div_eq_div_iff hqz (by rw [hq_st]; exact star_ne_zero.mpr hqst)]; exact hev
          have hneg_im : ((-p).eval z / q.eval z).im ≤ 0 := by
            rw [Polynomial.eval_neg, neg_div, Complex.neg_im, hdiv, Complex.star_def,
              Complex.conj_im, neg_neg]; exact him_le
          exact div_nonneg_of_nonpos hneg_im hzneg.le
        · have h := dot_hi_nn (him z hzpos hqz) v; rw [quadPoly_eval_div] at h
          rw [Polynomial.eval_neg, neg_div, Complex.neg_im]; exact div_nonneg h hzpos.le
    obtain ⟨S, a₁', a₀', c', hS', _, hpf_neg⟩ := scalar_nev_pf (-p) q hq E hnevan_neg
    let a₀ := -a₀'; let r : ℂ → ℝ := fun a => -c' a
    have hpf : ∀ z : ℂ, q.eval z ≠ 0 → p.eval z / q.eval z = pfVal (-a₁') a₀ S r z :=
      fun z hqz => by
        have hsum_neg : -(∑ a ∈ S, (c' a : ℂ) / (z - a)) = ∑ a ∈ S, (r a : ℂ) / (z - a) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun a _ => by simp only [r, Complex.ofReal_neg, neg_div]
        rw [show p.eval z / q.eval z = -((-p).eval z / q.eval z) by
            rw [Polynomial.eval_neg, neg_div, neg_neg], hpf_neg z hqz]
        simp only [pfVal, neg_add, ← hsum_neg, a₀, Complex.ofReal_neg]; ring
    have hpos_re : ∀ x : ℝ, 0 < x → q.eval (x : ℂ) ≠ 0 → 0 ≤ (pfVal (-a₁') a₀ S r (x : ℂ)).re :=
      fun x hx hqx => by
        rw [← hpf (x : ℂ) hqx, ← quadPoly_eval_div]
        exact (Complex.nonneg_iff.mp (posSemidef_dotProduct_mulVec_nonneg (hpos x hx hqx) v)).1
    have hre_sum : ∀ x : ℝ, (∑ a ∈ S, (r a : ℂ) / ((x : ℂ) - a)).re =
        ∑ a ∈ S, r a / (x - a.re) := fun x => by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun a ha => by
        rw [ofReal_sub_real (hS' a ha).1 x, ← Complex.ofReal_div, Complex.ofReal_re]
    have ha₁0 : a₁' = 0 := by
      have htend : Tendsto (fun x : ℝ => x⁻¹ * (pfVal (-a₁') a₀ S r (x : ℂ)).re)
          atTop (𝓝 (-a₁')) := by
        have htot := ((tendsto_const_nhds (x := -a₁')).add (tendsto_inv_atTop_zero.mul
          (tendsto_const_nhds (x := a₀)))).add (tendsto_inv_atTop_zero.mul (tend_lin_top S r))
        simp only [zero_mul, add_zero] at htot
        refine htot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
        simp only [pfVal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, hre_sum x]; field_simp [hx.ne']
      have hle : 0 ≤ -a₁' := ge_of_tendsto htend <| by
        filter_upwards [ev_q_top q hq 0 1 one_ne_zero, eventually_gt_atTop (0 : ℝ)] with x hqx hx
        rw [zero_add, mul_one] at hqx; exact mul_nonneg (inv_nonneg.mpr hx.le) (hpos_re x hx hqx)
      linarith
    have ha₀_nonneg : 0 ≤ a₀ := by
      have htend : Tendsto (fun x : ℝ => (pfVal (-a₁') a₀ S r (x : ℂ)).re) atTop (𝓝 a₀) := by
        have htot := (tendsto_const_nhds (x := a₀)).add (tend_lin_top S r); rw [add_zero] at htot
        exact htot.congr fun x => by simp [pfVal, ha₁0, hre_sum x]
      refine ge_of_tendsto htend ?_
      filter_upwards [ev_q_top q hq 0 1 one_ne_zero, eventually_gt_atTop (0 : ℝ)] with x hqx hx
      rw [zero_add, mul_one] at hqx; exact hpos_re x hx hqx
    have hnonpos_root : ∀ a ∈ S, a.re ≤ 0 := fun a ha => by
      by_contra hpos_a; push Not at hpos_a
      have htend : Tendsto (fun ε : ℝ => ε * (pfVal (-a₁') a₀ S r ((a.re - ε : ℝ) : ℂ)).re)
          (𝓝[>] 0) (𝓝 (-r a)) := by
        rw [show -r a = ((r a : ℂ) / (-1)).re by
          rw [div_neg, div_one, Complex.neg_re, Complex.ofReal_re]]
        refine (Complex.continuous_re.continuousAt.tendsto.comp
          (tend_pole_ray S (-a₁') a₀ r a ha (-1) (neg_ne_zero.mpr one_ne_zero))).congr'
          (Filter.Eventually.mono self_mem_nhdsWithin fun ε _ => ?_)
        have haC : a + (ε : ℂ) * (-1) = ((a.re - ε : ℝ) : ℂ) :=
          Complex.ext (by simp; ring) (by simp [(hS' a ha).1])
        dsimp only [Function.comp_def]; rw [← Complex.re_ofReal_mul, haC]
      have hge : 0 ≤ -r a := ge_of_tendsto htend <| by
        filter_upwards [ev_q_pos q hq a (-1) (neg_ne_zero.mpr one_ne_zero),
          Ioo_mem_nhdsGT hpos_a] with ε hqz hε
        have haC : a + (ε : ℂ) * (-1) = ((a.re - ε : ℝ) : ℂ) :=
          Complex.ext (by simp; ring) (by simp [(hS' a ha).1])
        rw [haC] at hqz; exact mul_nonneg hε.1.le (hpos_re (a.re - ε) (sub_pos.mpr hε.2) hqz)
      linarith [neg_pos.mpr (hS' a ha).2.1]
    refine ⟨S, a₀, r, fun a ha => ⟨(hS' a ha).1, hnonpos_root a ha,
      neg_pos.mpr (hS' a ha).2.1, (hS' a ha).2.2⟩, ha₀_nonneg, fun z hqz => ?_⟩
    rw [quadPoly_eval_div, hpf z hqz, ha₁0]; simp [pfVal]
  choose S a₀ r hS ha₀ hrep_v using hscalar
  let c₀ : (n → ℂ) → ℝ := fun v => if 0 ∈ S v then r v 0 else 0
  let c_ext : (n → ℂ) → ℝ → ℝ := fun v μ => if -(μ : ℂ) ∈ S v then r v (-(μ : ℂ)) else 0
  have hsum_eq : ∀ v z, ∑ a ∈ S v, (r v a : ℂ) / (z - a) =
      (c₀ v : ℂ) * z⁻¹ + ∑ μ ∈ negRoots q, (c_ext v μ : ℂ) * (z + (μ : ℂ))⁻¹ := fun v z =>
    sum_nonpos_poles q hq (S v) (r v)
      (fun a ha => ⟨(hS v a ha).1, (hS v a ha).2.1, (hS v a ha).2.2.2⟩) z
  obtain ⟨d, lam, A_lin, A, A₀, A_pole, hlam_pos, hlam_inj, _, _, hA_h, hA₀_h, hAp_h,
      hAlinq, hAq, hA₀q, hApq, hmat⟩ :=
    mat_lift P q hq (negRoots q) (negRoots_pos q) (fun _ => 0) a₀ c₀ c_ext
      fun v z _ hqz _ => by
        rw [hrep_v v z hqz, pfVal, hsum_eq v z, Complex.ofReal_zero, zero_mul, zero_add]; ring
  have hAlin_zero : A_lin = 0 := pol_eq0 A_lin (by simpa using hAlinq)
  have hA₀_pos := psd_of_quad hA₀_h (fun v => by
    dsimp only [c₀]; split_ifs with hmem; exacts [(hS v 0 hmem).2.2.1.le, le_rfl]) hA₀q
  have hAp_pos : ∀ j, (A_pole j).PosSemidef := fun j => psd_of_quad (hAp_h j) (fun v => by
    dsimp only [c_ext]; split_ifs with hmem; exacts [(hS v _ hmem).2.2.1.le, le_rfl]) (hApq j)
  let srep : RationalStieltjesRep n d :=
    { A := A, A₀ := A₀, lam := lam, A_pole := A_pole,
      A_posSemidef := psd_of_quad hA_h ha₀ hAq, A₀_posSemidef := hA₀_pos,
      lam_pos := hlam_pos, lam_injective := hlam_inj, A_pole_posSemidef := hAp_pos }
  refine ⟨d, srep, fun z hz0 hqz hzpole => ?_⟩
  have hne : ∀ j, z + (lam j : ℂ) ≠ 0 :=
    fun j h0 => hzpole ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
  rw [hmat z hz0 hqz hne, hAlin_zero, smul_zero, zero_add, RationalStieltjesRep.eval_def]

/-- **Proposition 4.1 (Full Reduced Rational Equivalence, `RationalFunction11.tex`, lines
815–828)**: a reduced rational `M_n(ℂ)`-valued function `f(z) = P(z) / q(z)` belongs to `𝒢` if
and only if `h(z) = f(z) / z` satisfies the analytic Stieltjes conditions (non-positive Hermitian
imaginary part on the upper half-plane and positive semidefinite values on `(0, ∞)`). -/
theorem isInClassG_iff_div_z_analytic_stieltjes_of_reduced_rational
    {n : Type*} [Fintype n] (P : Matrix n n (Polynomial ℂ)) (q : Polynomial ℂ) (hq : q ≠ 0)
    (hred : ∀ a : ℂ, q.eval a = 0 → ∃ i j, (P i j).eval a ≠ 0) :
    IsInClassG (evalRatMatrix P q) ↔
      (∀ z : ℂ, 0 < z.im → q.eval z ≠ 0 → (-hermIm (z⁻¹ • evalRatMatrix P q z)).PosSemidef) ∧
      (∀ x : ℝ, 0 < x → q.eval (x : ℂ) ≠ 0 →
        (((x : ℂ)⁻¹) • evalRatMatrix P q (x : ℂ)).PosSemidef) := by
  classical
  constructor
  · rintro ⟨d, rep, hrep⟩
    refine ⟨fun z hz _ => ?_, fun x hx _ => ?_⟩
    · have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
      have hzpole : z ∉ rep.poleSet := rep.not_mem_poleSet_of_im_ne_zero hz.ne'
      have hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0 :=
        fun j h0 => hzpole ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
      rw [hrep z hzpole, ← rep.smul_toRationalStieltjesRep_eval hz0 hpole, smul_smul,
        inv_mul_cancel₀ hz0, one_smul]
      exact rep.toRationalStieltjesRep.im_nonpos_of_im_pos hz
    · have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
      have hxpole : (x : ℂ) ∉ rep.poleSet := rep.not_mem_poleSet_of_nonneg hx.le
      have hpole : ∀ j, (x : ℂ) + (rep.lam j : ℂ) ≠ 0 :=
        fun j h0 => hxpole ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
      rw [hrep (x : ℂ) hxpole, ← rep.smul_toRationalStieltjesRep_eval hx0 hpole, smul_smul,
        inv_mul_cancel₀ hx0, one_smul]
      exact rep.toRationalStieltjesRep.posSemidef_of_pos hx
  · rintro ⟨him, hpos⟩
    have hXq : Polynomial.X * q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hq
    have hev_div : ∀ z : ℂ, evalRatMatrix P (Polynomial.X * q) z = z⁻¹ • evalRatMatrix P q z := by
      intro z
      simp only [evalRatMatrix_def, Polynomial.eval_mul, Polynomial.eval_X, mul_inv_rev,
        smul_smul, mul_comm]
    obtain ⟨d, srep, hsrep⟩ :=
      exists_rationalStieltjesRep_of_analytic_props P (Polynomial.X * q) hXq
      (fun z hz hqz => by
        rw [hev_div z]
        exact him z hz fun h0 => hqz (by simp [Polynomial.eval_mul, h0]))
      (fun x hx hqx => by
        rw [hev_div (x : ℂ)]
        exact hpos x hx fun h0 => hqx (by simp [Polynomial.eval_mul, h0]))
    have hagree : ∀ z : ℂ, z ≠ 0 → q.eval z ≠ 0 → z ∉ srep.toClassGRep.poleSet →
        evalRatMatrix P q z = srep.toClassGRep.eval z := by
      intro z hz0 hqz hzpole
      have hXqz : (Polynomial.X * q).eval z ≠ 0 := by
        simpa [Polynomial.eval_mul] using mul_ne_zero hz0 hqz
      have hsz := hsrep z hz0 hXqz hzpole
      rw [hev_div z] at hsz
      rw [srep.toClassGRep_eval_eq_smul hz0 hzpole, ← hsz, smul_smul, mul_inv_cancel₀ hz0, one_smul]
    have hroot_in_pole : ∀ a : ℂ, q.eval a = 0 → a ∈ srep.toClassGRep.poleSet := fun a ha => by
      by_contra hnot; obtain ⟨i, j, hij⟩ := hred a ha
      have hcont : ContinuousAt (fun w : ℂ => q.eval w * srep.toClassGRep.eval w i j) a :=
        q.continuous.continuousAt.mul (cont_rep srep.toClassGRep hnot i j)
      have hlim0 : Tendsto (fun ε : ℝ => (P i j).eval (a + (ε : ℂ) * I))
          (𝓝[>] 0) (𝓝 (q.eval a * srep.toClassGRep.eval a i j)) := by
        refine (hcont.tendsto.comp (tend_ray0 a I)).congr' ?_
        filter_upwards [ev_ray_pos ({0} ∪ q.roots.toFinset ∪ Finset.univ.image
          (fun k => -(srep.toClassGRep.lam k : ℂ))) a I I_ne_zero] with ε hε
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, not_or] at hε
        have hqz := eval_ne_rt hq hε.1.2
        have hev := congrFun (congrFun (hagree _ hε.1.1 hqz
          fun ⟨k, hk⟩ => hε.2 ⟨k, Finset.mem_univ k, hk⟩) i) j
        simp only [evalRatMatrix_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hev
        change q.eval (a + (ε : ℂ) * I) * srep.toClassGRep.eval (a + (ε : ℂ) * I) i j =
          (P i j).eval (a + (ε : ℂ) * I)
        rw [← hev, ← mul_assoc, mul_inv_cancel₀ hqz, one_mul]
      have heq := tendsto_nhds_unique ((P i j).continuous.continuousAt.tendsto.comp (tend_ray0 a I))
        hlim0
      rw [ha, zero_mul] at heq; exact hij heq
    refine ⟨d, srep.toClassGRep, fun z hzpole => ?_⟩
    have hqz : q.eval z ≠ 0 := fun h0 => hzpole (hroot_in_pole z h0)
    by_cases hz0 : z = 0
    · subst hz0; ext i j
      have hc : ContinuousAt (fun w : ℂ => evalRatMatrix P q w i j) 0 := by
        simp only [evalRatMatrix_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        exact (q.continuous.continuousAt.inv₀ hqz).mul (P i j).continuous.continuousAt
      have hev : Tendsto (fun ε : ℝ => evalRatMatrix P q ((ε : ℂ) * I) i j)
          (𝓝[>] 0) (𝓝 (evalRatMatrix P q 0 i j)) := by
        simpa [Function.comp_def] using hc.tendsto.comp (tend_ray0 0 I)
      have hrep_tend : Tendsto (fun ε : ℝ => srep.toClassGRep.eval ((ε : ℂ) * I) i j)
          (𝓝[>] 0) (𝓝 (srep.toClassGRep.eval 0 i j)) := by
        simpa [Function.comp_def] using (cont_rep srep.toClassGRep hzpole i j).tendsto.comp
          (tend_ray0 0 I)
      refine tendsto_nhds_unique hev (hrep_tend.congr' ?_)
      filter_upwards [ev_q_pos q hq 0 I I_ne_zero, self_mem_nhdsWithin] with ε hqz' hε
      rw [zero_add] at hqz'
      exact congrFun (congrFun (hagree ((ε : ℂ) * I)
        (mul_ne_zero (ofReal_ne_zero.mpr hε.ne') I_ne_zero) hqz'
        (srep.toClassGRep.not_mem_poleSet_of_im_ne_zero (by simp [hε.ne']))).symm i) j
    · exact hagree z hz0 hqz hzpole

end Proposition4_1Converse

end Papers.arxiv_2206_02926
