module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07316.BasicProperties
public import Papers.arxiv_2202_07316.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Basic

/-!
# Algebraic and Composition Closure of Convertible Nonconvex Functions

Formalization of Section 2.3 (Propositions 2.3–2.7) of *Optimization Conditions and Decomposable
Algorithms for Convertible Nonconvex Optimization* (`arXiv:2202.07316`):
- **Proposition 2.3**: negation `-f` of an exact CN function `f` is exact CN;
- **Proposition 2.4**: positive conic combinations `α₁ • f₁ + α₂ • f₂` (`α₁, α₂ > 0`) preserve
  CN, weak uniform CN, strong uniform CN, uniform CN, and their exact counterparts; real linear
  combinations of exact CN functions are exact CN for all `α₁, α₂ ∈ ℝ`;
- **Proposition 2.5**: the product `f₁ * f₂` of exact CN functions (in particular, weak uniform or
  strong uniform exact CN functions) is a weak uniform exact CN function;
- **Proposition 2.6**: the quotient `f₁ / f₂` of exact CN functions with `∀ x ∈ S₁, f₂ x ≠ 0` is
  a weak uniform exact CN function;
- **Proposition 2.7**: composition `φ ∘ f` with a monotone increasing convex function `φ : ℝ → ℝ`
  preserves CN, weak uniform CN, and their exact counterparts (using an auxiliary scalar
  epigraph variable for the weak uniform cases without assuming differentiability of `φ`),
  preserves strong uniform CN (exact) when `φ` is differentiable with `0 < deriv φ t` for all `t`,
  and preserves uniform CN (exact) when `∃ c > 0, ∀ t, c ≤ deriv φ t`.

## Main declarations

* **Proposition 2.3**: `Papers.arxiv_2202_07316.IsExactCNOn.neg`.
* **Proposition 2.4**: `Papers.arxiv_2202_07316.IsCNOn.pos_comb`,
  `IsWeakUniformCNOn.pos_comb`, `IsStrongUniformCNOn.pos_comb`, `IsUniformCNOn.pos_comb`,
  `IsExactCNOn.pos_comb`, `IsWeakUniformExactCNOn.pos_comb`,
  `IsStrongUniformExactCNOn.pos_comb`, `IsUniformExactCNOn.pos_comb`, `IsExactCNOn.linear_comb`.
* **Proposition 2.5**: `Papers.arxiv_2202_07316.IsExactCNOn.mul`,
  `IsWeakUniformExactCNOn.mul`, `IsStrongUniformExactCNOn.mul`, `IsUniformExactCNOn.mul`.
* **Proposition 2.6**: `Papers.arxiv_2202_07316.IsExactCNOn.inv`,
  `IsExactCNOn.div`, `IsWeakUniformExactCNOn.div`, `IsStrongUniformExactCNOn.div`,
  `IsUniformExactCNOn.div` (under the standard well-definedness hypothesis `∀ x ∈ S₁, f₂ x ≠ 0`).
* **Proposition 2.7**: `Papers.arxiv_2202_07316.IsCNOn.comp_convexOn_monotone`,
  `IsExactCNOn.comp_convexOn_monotone`, `IsWeakUniformCNOn.comp_convexOn_monotone`,
  `IsWeakUniformExactCNOn.comp_convexOn_monotone`, `IsStrongUniformCNOn.comp_convexOn_deriv_pos`,
  `IsStrongUniformExactCNOn.comp_convexOn_deriv_pos`, `IsUniformCNOn.comp_convexOn_deriv_ge`,
  `IsUniformExactCNOn.comp_convexOn_deriv_ge`.

## Source correspondence

- `main.tex`, Section 2 (lines 300–345): Propositions 2.3–2.7.

## Formalization Notes

- In Proposition 2.7, `main.tex` omits differentiability and strict derivative positivity bounds
  needed to prevent constant monotone convex `φ` (such as `φ ≡ 0`) from collapsing strong uniform
  CN (or uniform CN) functions to `0`.
-/

public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Convexity, Matrix Pullback, and Coordinate Reindexing Helpers -/
section Helpers
private lemma convexOn_comp_linear {γ₁ γ₂ : Type*}
    {L : EuclideanSpace ℝ γ₁ → EuclideanSpace ℝ γ₂}
    (hadd : ∀ z₁ z₂, L (z₁ + z₂) = L z₁ + L z₂) (hsmul : ∀ (a : ℝ) z, L (a • z) = a • L z)
    {S : Set (EuclideanSpace ℝ γ₁)} (hS : Convex ℝ S) {T : Set (EuclideanSpace ℝ γ₂)}
    (hT : ∀ z ∈ S, L z ∈ T) {g : EuclideanSpace ℝ γ₂ → ℝ} (hg : ConvexOn ℝ T g) :
    ConvexOn ℝ S (fun z ↦ g (L z)) :=
  ⟨hS, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    simpa only [hadd, hsmul] using hg.2 (hT z₁ hz₁) (hT z₂ hz₂) ha hb hab⟩
private lemma convexOn_linear_fn {γ : Type*} {S : Set (EuclideanSpace ℝ γ)} (hS : Convex ℝ S)
    {L : EuclideanSpace ℝ γ → ℝ} (hadd : ∀ z₁ z₂, L (z₁ + z₂) = L z₁ + L z₂)
    (hsmul : ∀ (a : ℝ) z, L (a • z) = a * L z) : ConvexOn ℝ S L :=
  ⟨hS, fun z₁ _ z₂ _ a b _ _ _ ↦ by simp only [hadd, hsmul, smul_eq_mul, le_refl]⟩
private lemma convexOn_sub_linear_fn {γ : Type*}
    {S : Set (EuclideanSpace ℝ γ)} {f L : EuclideanSpace ℝ γ → ℝ} (hf : ConvexOn ℝ S f)
    (hadd : ∀ z₁ z₂, L (z₁ + z₂) = L z₁ + L z₂) (hsmul : ∀ (a : ℝ) z, L (a • z) = a * L z) :
    ConvexOn ℝ S (fun z ↦ f z - L z) := by
  refine ⟨hf.1, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have h := hf.2 hz₁ hz₂ ha hb hab
  dsimp only; rw [hadd, hsmul, hsmul]; simp only [smul_eq_mul] at h ⊢; linarith
private lemma convexOn_sq_linear_fn {γ : Type*} {S : Set (EuclideanSpace ℝ γ)} (hS : Convex ℝ S)
    {L : EuclideanSpace ℝ γ → ℝ} (hadd : ∀ z₁ z₂, L (z₁ + z₂) = L z₁ + L z₂)
    (hsmul : ∀ (a : ℝ) z, L (a • z) = a * L z) : ConvexOn ℝ S (fun z ↦ L z ^ 2) := by
  refine ⟨hS, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [hadd, hsmul, hsmul, smul_eq_mul, smul_eq_mul]
  have hsq : 0 ≤ a * b * (L z₁ - L z₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a * L z₁ + b * L z₂) ^ 2 + a * b * (L z₁ - L z₂) ^ 2 =
      (a + b) * (a * L z₁ ^ 2 + b * L z₂ ^ 2) := by ring
  rw [hab, one_mul] at hid; linarith
private lemma convexOn_inv_Ioi : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : (0 : ℝ) < x := hx; have hy0 : (0 : ℝ) < y := hy
  have hz0 : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy0
    · linarith [mul_pos ha' hx0, mul_nonneg hb hy0.le]
  simp only [smul_eq_mul]; rw [inv_le_iff_one_le_mul₀ hz0]
  have hsq : 0 ≤ a * b * (x - y) ^ 2 / (x * y) :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hx0 hy0).le
  have hid : (a * x⁻¹ + b * y⁻¹) * (a * x + b * y) =
      (a + b) ^ 2 + a * b * (x - y) ^ 2 / (x * y) := by field_simp [hx0.ne', hy0.ne']; ring
  rw [hid, hab, one_pow]; linarith
private lemma convexOn_coord_sq_sub_coord {γ : Type*} {S : Set (EuclideanSpace ℝ γ)}
    (hS : Convex ℝ S) {c : ℝ} (hc : 0 ≤ c) (k₁ k₂ : γ) :
    ConvexOn ℝ S (fun w : EuclideanSpace ℝ γ ↦ c * w k₁ ^ 2 - w k₂) :=
  convexOn_sub_linear_fn ((convexOn_sq_linear_fn hS (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).smul hc)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private lemma convexOn_coord_pm_sub {γ : Type*} {S : Set (EuclideanSpace ℝ γ)}
    (hS : Convex ℝ S) (s : ℝ) (k₁ k₂ k₃ : γ) :
    ConvexOn ℝ S (fun w : EuclideanSpace ℝ γ ↦ w k₁ + s * w k₂ - w k₃) :=
  convexOn_linear_fn hS (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring)
private lemma differentiable_coord {γ : Type*} (k : γ) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ γ ↦ z k) :=
  fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
private lemma isWeakUniformConvexOn_of_convexOn_differentiable {γ : Type*} [Fintype γ]
    {S : Set (EuclideanSpace ℝ γ)} {g : EuclideanSpace ℝ γ → ℝ}
    (hc : ConvexOn ℝ S g) (hd : ∀ z ∈ S, DifferentiableAt ℝ g z) :
    IsWeakUniformConvexOn S g := by
  rw [isWeakUniformConvexOn_def]; refine ⟨fun _ ↦ 0, ?_⟩; rw [isWeakUniformConvexWithOn_def]
  refine ⟨hc.1, hd, fun _ _ ↦ Matrix.PosSemidef.zero, fun z hz d hzd ↦ ?_⟩
  have h := (strongConvexOn_zero.mpr hc).add_add_le_of_hasFDerivWithinAt
    hz hzd (hd z hz).hasFDerivAt.hasFDerivWithinAt
  rw [add_sub_cancel_left, ← inner_gradient_left] at h
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]; linarith
private noncomputable def pullbackMatrix {γ₁ γ₂ : Type*} [Fintype γ₂]
    (L : EuclideanSpace ℝ γ₁ →L[ℝ] EuclideanSpace ℝ γ₂) (M : Matrix γ₂ γ₂ ℝ) : Matrix γ₁ γ₁ ℝ := by
  classical
  exact Matrix.of fun a b ↦
    (L (EuclideanSpace.single a (1 : ℝ))).ofLp ⬝ᵥ (M *ᵥ (L (EuclideanSpace.single b (1 : ℝ))).ofLp)
private lemma dotProduct_pullbackMatrix_mulVec {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (L : EuclideanSpace ℝ γ₁ →L[ℝ] EuclideanSpace ℝ γ₂) (M : Matrix γ₂ γ₂ ℝ)
    (d : EuclideanSpace ℝ γ₁) :
    d.ofLp ⬝ᵥ (pullbackMatrix L M *ᵥ d.ofLp) = (L d).ofLp ⬝ᵥ (M *ᵥ (L d).ofLp) := by
  classical
  have hd : d.ofLp = ∑ a : γ₁, d a • (EuclideanSpace.single a (1 : ℝ)).ofLp := by
    ext i; simp [Pi.single_apply]
  have hLd : (L d).ofLp = ∑ a : γ₁, d a • (L (EuclideanSpace.single a (1 : ℝ))).ofLp := by
    have h1 : L d = ∑ a : γ₁, d a • L (EuclideanSpace.single a (1 : ℝ)) := by
      have hd' : d = ∑ a : γ₁, d a • EuclideanSpace.single a (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      conv_lhs => rw [hd', map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ map_smul L (d a) _
    ext k; simpa [WithLp.ofLp_sum] using congr_arg (fun w : EuclideanSpace ℝ γ₂ ↦ w.ofLp k) h1
  rw [hd, hLd, sum_dotProduct, Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dotProduct_sum, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [pullbackMatrix, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul]
private lemma posSemidef_pullbackMatrix {γ₁ γ₂ : Type*} [Finite γ₁] [Fintype γ₂]
    (L : EuclideanSpace ℝ γ₁ →L[ℝ] EuclideanSpace ℝ γ₂) {M : Matrix γ₂ γ₂ ℝ}
    (hM : M.PosSemidef) : (pullbackMatrix L M).PosSemidef := by
  let _ := Fintype.ofFinite γ₁
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, pullbackMatrix, Matrix.of_apply, star_trivial]
    have hsym : M.IsSymm := hM.isHermitian
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym.eq, dotProduct_comm]
  · have h := dotProduct_pullbackMatrix_mulVec L M (WithLp.toLp 2 v)
    simpa [h] using hM.dotProduct_mulVec_nonneg (L (WithLp.toLp 2 v)).ofLp
private lemma posSemidef_add_smul {γ : Type*} [Finite γ] {M₁ M₂ : Matrix γ γ ℝ}
    (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    (α₁ • M₁ + α₂ • M₂).PosSemidef := by
  let _ := Fintype.ofFinite γ
  have hsym₁ : M₁.IsSymm := h₁.isHermitian; have hsym₂ : M₂.IsSymm := h₂.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j; simp [Matrix.conjTranspose_apply, hsym₁.apply, hsym₂.apply]
  · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα₁ (h₁.dotProduct_mulVec_nonneg v))
      (mul_nonneg hα₂ (h₂.dotProduct_mulVec_nonneg v))
private lemma posDef_of_posSemidef_sum_pos {γ : Type*} [Fintype γ] {M₁ M₂ : Matrix γ γ ℝ}
    (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hstrict : ∀ v : γ → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M₁ *ᵥ v) ∨ 0 < v ⬝ᵥ (M₂ *ᵥ v)) :
    (α₁ • M₁ + α₂ • M₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_add_smul h₁ h₂ hα₁.le hα₂.le).isHermitian fun v hv ↦ ?_
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    star_trivial]
  have hnn₁ : 0 ≤ v ⬝ᵥ (M₁ *ᵥ v) := by simpa using h₁.dotProduct_mulVec_nonneg v
  have hnn₂ : 0 ≤ v ⬝ᵥ (M₂ *ᵥ v) := by simpa using h₂.dotProduct_mulVec_nonneg v
  rcases hstrict v hv with hs₁ | hs₂
  · linarith [mul_pos hα₁ hs₁, mul_nonneg hα₂.le hnn₂]
  · linarith [mul_nonneg hα₁.le hnn₁, mul_pos hα₂ hs₂]
/-- Coordinate reindexing `EuclideanSpace ℝ α → EuclideanSpace ℝ β` along `e : α ≃ β`. -/
private def reindexSpace {α β : Type*} (e : α ≃ β) (z : EuclideanSpace ℝ α) :
    EuclideanSpace ℝ β :=
  WithLp.toLp 2 (fun b ↦ z (e.symm b))
@[simp]
private lemma reindexSpace_apply {α β : Type*} (e : α ≃ β) (z : EuclideanSpace ℝ α) (b : β) :
    reindexSpace e z b = z (e.symm b) := rfl
private lemma reindexSpace_add {α β : Type*} (e : α ≃ β) (z₁ z₂ : EuclideanSpace ℝ α) :
    reindexSpace e (z₁ + z₂) = reindexSpace e z₁ + reindexSpace e z₂ := by ext b; simp
private lemma reindexSpace_smul {α β : Type*} (e : α ≃ β) (c : ℝ) (z : EuclideanSpace ℝ α) :
    reindexSpace e (c • z) = c • reindexSpace e z := by ext b; simp
private lemma reindexSpace_apply_symm {α β : Type*} (e : α ≃ β) (w : EuclideanSpace ℝ β) :
    reindexSpace e (reindexSpace e.symm w) = w := by ext b; simp
private lemma fstProj_reindexSpace_sumCongr {ι κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂)
    (z : EuclideanSpace ℝ (ι ⊕ κ₁)) :
    fstProj (reindexSpace (Equiv.sumCongr (Equiv.refl ι) e) z) = fstProj z := by ext i; simp
private lemma sndProj_reindexSpace_sumCongr {ι κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂)
    (z : EuclideanSpace ℝ (ι ⊕ κ₁)) :
    sndProj (reindexSpace (Equiv.sumCongr (Equiv.refl ι) e) z) = reindexSpace e (sndProj z) := by
  ext k; simp
private lemma reindexSpace_sumCongr_pairEmb {ι κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ₁) :
    reindexSpace (Equiv.sumCongr (Equiv.refl ι) e) (pairEmb x y) =
      pairEmb x (reindexSpace e y) := by ext s; cases s <;> simp
private lemma reindexSpace_eq_piLpCongrLeft {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (z : EuclideanSpace ℝ α) : reindexSpace e z = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e z := by
  ext b; simp [LinearIsometryEquiv.piLpCongrLeft_apply]
private lemma reindexed_jointSet_mem {ι κ₁ κ₂ : Type*} (eκ : κ₁ ≃ κ₂)
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ₂)}
    {z : EuclideanSpace ℝ (ι ⊕ κ₁)} (hz : z ∈ jointSet S₁ {y | reindexSpace eκ y ∈ S₂}) :
    reindexSpace (Equiv.sumCongr (Equiv.refl ι) eκ) z ∈ jointSet S₁ S₂ := by
  rw [mem_jointSet_iff] at hz ⊢
  rw [fstProj_reindexSpace_sumCongr, sndProj_reindexSpace_sumCongr]; exact ⟨hz.1, hz.2⟩
private lemma piLpCongrLeft_comp_grad {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂] (e : γ₁ ≃ γ₂)
    {S : Set (EuclideanSpace ℝ γ₁)} {T : Set (EuclideanSpace ℝ γ₂)}
    (hT : ∀ z ∈ S, reindexSpace e z ∈ T) {g : EuclideanSpace ℝ γ₂ → ℝ}
    (hdiff : ∀ z ∈ T, DifferentiableAt ℝ g z) :
    let Lc : EuclideanSpace ℝ γ₁ →L[ℝ] EuclideanSpace ℝ γ₂ :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toContinuousLinearEquiv
    (fun z ↦ g (reindexSpace e z)) = g ∘ Lc ∧ (∀ z ∈ S, Lc z ∈ T) ∧
      (∀ z ∈ S, DifferentiableAt ℝ (g ∘ Lc) z) ∧
      (∀ z ∈ S, ∀ d : EuclideanSpace ℝ γ₁, ⟪∇ (g ∘ Lc) z, d⟫_ℝ = ⟪∇ g (Lc z), Lc d⟫_ℝ) := by
  intro Lc
  have hLeq : (fun z ↦ g (reindexSpace e z)) = g ∘ Lc :=
    funext fun z ↦ congr_arg g (reindexSpace_eq_piLpCongrLeft e z)
  have hmem : ∀ z ∈ S, Lc z ∈ T := fun z hz ↦ by
    change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e z ∈ T
    rw [← reindexSpace_eq_piLpCongrLeft]; exact hT z hz
  refine ⟨hLeq, hmem, fun z hz ↦ (hdiff (Lc z) (hmem z hz)).comp z Lc.differentiableAt,
    fun z hz d ↦ ?_⟩
  have hdf : HasFDerivAt (g ∘ Lc) ((fderiv ℝ g (Lc z)).comp Lc) z :=
    (hdiff (Lc z) (hmem z hz)).hasFDerivAt.comp z Lc.hasFDerivAt
  rw [inner_gradient_left, inner_gradient_left, hdf.fderiv, ContinuousLinearMap.comp_apply]
private lemma reindexed_convex_types {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂] (e : γ₁ ≃ γ₂)
    {S : Set (EuclideanSpace ℝ γ₁)} (hS : Convex ℝ S)
    {T : Set (EuclideanSpace ℝ γ₂)} (hT : ∀ z ∈ S, reindexSpace e z ∈ T)
    {g : EuclideanSpace ℝ γ₂ → ℝ} :
    (IsWeakUniformConvexOn T g → IsWeakUniformConvexOn S (fun z ↦ g (reindexSpace e z))) ∧
    (IsStrongUniformConvexOn T g → IsStrongUniformConvexOn S (fun z ↦ g (reindexSpace e z))) ∧
    (IsUniformConvexOn T g → IsUniformConvexOn S (fun z ↦ g (reindexSpace e z))) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let Lc : EuclideanSpace ℝ γ₁ →L[ℝ] EuclideanSpace ℝ γ₂ := L.toContinuousLinearEquiv
  refine ⟨fun hw ↦ ?_, fun hs ↦ ?_, fun hu ↦ ?_⟩
  · rw [isWeakUniformConvexOn_def] at hw ⊢; rcases hw with ⟨B, hB⟩
    rw [isWeakUniformConvexWithOn_def] at hB; rcases hB with ⟨_, hdiff, hPSD, hbound⟩
    obtain ⟨hLeq, hmem, hd', hgrad⟩ := piLpCongrLeft_comp_grad e hT hdiff
    refine ⟨fun z ↦ pullbackMatrix Lc (B (Lc z)), ?_⟩; rw [isWeakUniformConvexWithOn_def, hLeq]
    refine ⟨hS, hd', fun z hz ↦ posSemidef_pullbackMatrix Lc (hPSD (Lc z) (hmem z hz)),
      fun z hz d hzd ↦ ?_⟩
    rw [hgrad z hz d, dotProduct_pullbackMatrix_mulVec]
    exact hbound (Lc z) (hmem z hz) (Lc d) (by rw [← map_add]; exact hmem (z + d) hzd)
  · rw [isStrongUniformConvexOn_def] at hs ⊢; rcases hs with ⟨B, hB⟩
    rw [isStrongUniformConvexWithOn_def] at hB; rcases hB with ⟨_, hdiff, hPD, hbound⟩
    obtain ⟨hLeq, hmem, hd', hgrad⟩ := piLpCongrLeft_comp_grad e hT hdiff
    refine ⟨fun z ↦ pullbackMatrix Lc (B (Lc z)), ?_⟩; rw [isStrongUniformConvexWithOn_def, hLeq]
    refine ⟨hS, hd', fun z hz ↦ ?_, fun z hz d hzd ↦ ?_⟩
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (posSemidef_pullbackMatrix Lc (hPD (Lc z) (hmem z hz)).posSemidef).isHermitian fun v hv ↦ ?_
      rw [star_trivial, dotProduct_pullbackMatrix_mulVec]
      refine (hPD (Lc z) (hmem z hz)).dotProduct_mulVec_pos fun h0 ↦ hv ?_
      have hvec : L (WithLp.toLp 2 v) = 0 := by ext i; exact congr_fun h0 i
      exact congr_arg WithLp.ofLp (L.injective (by simpa using hvec))
    · rw [hgrad z hz d, dotProduct_pullbackMatrix_mulVec]
      exact hbound (Lc z) (hmem z hz) (Lc d) (by rw [← map_add]; exact hmem (z + d) hzd)
  · rw [isUniformConvexOn_def] at hu ⊢; rcases hu with ⟨_, hdiff, ρ, hρ, hbound⟩
    obtain ⟨hLeq, hmem, hd', hgrad⟩ := piLpCongrLeft_comp_grad e hT hdiff
    rw [hLeq]; refine ⟨hS, hd', ρ, hρ, fun z hz d hzd ↦ ?_⟩
    rw [hgrad z hz d, (L.norm_map d).symm]
    exact hbound (Lc z) (hmem z hz) (Lc d) (by rw [← map_add]; exact hmem (z + d) hzd)
private lemma isCNFormOn_of_equiv {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    (eκ : κ₁ ≃ κ₂) (eCon : ιCon₁ ≃ ιCon₂)
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ₂)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f) :
    let eZ : (ι ⊕ κ₁) ≃ (ι ⊕ κ₂) := Equiv.sumCongr (Equiv.refl ι) eκ
    let S₂' : Set (EuclideanSpace ℝ κ₁) := {y | reindexSpace eκ y ∈ S₂}
    let P' : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty :=
      { obj := fun z ↦ P.obj (reindexSpace eZ z)
        eqCon := fun i z ↦ P.eqCon (eCon i) (reindexSpace eZ z)
        ineqCon := fun j ↦ j.elim }
    IsCNFormOn P' S₁ S₂' f := by
  intro eZ S₂' P'; rw [isCNFormOn_def] at hcn ⊢
  rcases hcn with ⟨hS₁, hS₂, _, hobj, heq, hatt⟩
  have hS₂' : Convex ℝ S₂' := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    change reindexSpace eκ (a • y₁ + b • y₂) ∈ S₂
    rw [reindexSpace_add, reindexSpace_smul, reindexSpace_smul]; exact hS₂ hy₁ hy₂ ha hb hab
  have hfeas : ∀ z, z ∈ cnFeasibleSet P' S₁ S₂' ↔ reindexSpace eZ z ∈ cnFeasibleSet P S₁ S₂ := by
    intro z; simp only [mem_cnFeasibleSet_iff, P']
    rw [fstProj_reindexSpace_sumCongr, sndProj_reindexSpace_sumCongr]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun j ↦ by simpa [P'] using h3 (eCon.symm j)⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i ↦ h3 (eCon i)⟩⟩
  refine ⟨hS₁, hS₂', ⟨eCon.symm (Classical.arbitrary ιCon₂)⟩,
    convexOn_comp_linear (reindexSpace_add eZ) (reindexSpace_smul eZ)
      (convex_jointSet hS₁ hS₂') (fun _ hz ↦ reindexed_jointSet_mem eκ hz) hobj,
    fun i ↦ convexOn_comp_linear (reindexSpace_add eZ) (reindexSpace_smul eZ)
      (convex_jointSet hS₁ hS₂') (fun _ hz ↦ reindexed_jointSet_mem eκ hz) (heq (eCon i)),
    fun x hx ↦ ?_⟩
  obtain ⟨y, hy_feas, hy_eq, hy_min⟩ := hatt x hx
  refine ⟨reindexSpace eκ.symm y, ?_, ?_, fun y' hy' ↦ ?_⟩
  · rw [hfeas, reindexSpace_sumCongr_pairEmb, reindexSpace_apply_symm]; exact hy_feas
  · dsimp only [P']; rw [reindexSpace_sumCongr_pairEmb, reindexSpace_apply_symm]; exact hy_eq
  · have hy'' : pairEmb x (reindexSpace eκ y') ∈ cnFeasibleSet P S₁ S₂ := by
      have h1 := (hfeas (pairEmb x y')).mp hy'; rwa [reindexSpace_sumCongr_pairEmb] at h1
    dsimp only [P']; rw [reindexSpace_sumCongr_pairEmb]; exact hy_min (reindexSpace eκ y') hy''
private lemma isExactCNFormOn_of_equiv {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    (eκ : κ₁ ≃ κ₂) (eCon : ιCon₁ ≃ ιCon₂)
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ₂)}
    {f : EuclideanSpace ℝ ι → ℝ} (hex : IsExactCNFormOn P S₁ S₂ f) :
    let eZ : (ι ⊕ κ₁) ≃ (ι ⊕ κ₂) := Equiv.sumCongr (Equiv.refl ι) eκ
    let S₂' : Set (EuclideanSpace ℝ κ₁) := {y | reindexSpace eκ y ∈ S₂}
    let P' : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty :=
      { obj := fun z ↦ P.obj (reindexSpace eZ z)
        eqCon := fun i z ↦ P.eqCon (eCon i) (reindexSpace eZ z)
        ineqCon := fun j ↦ j.elim }
    IsExactCNFormOn P' S₁ S₂' f := by
  intro eZ S₂' P'; rw [isExactCNFormOn_def] at hex ⊢
  refine ⟨isCNFormOn_of_equiv eκ eCon hex.1, fun z hz ↦ ?_⟩
  rw [mem_cnFeasibleSet_iff] at hz
  have hz' : reindexSpace eZ z ∈ cnFeasibleSet P S₁ S₂ := by
    rw [mem_cnFeasibleSet_iff, fstProj_reindexSpace_sumCongr, sndProj_reindexSpace_sumCongr]
    exact ⟨hz.1, hz.2.1, fun j ↦ by simpa [P'] using hz.2.2 (eCon.symm j)⟩
  dsimp only [P']; rw [← fstProj_reindexSpace_sumCongr eκ z]; exact hex.2 (reindexSpace eZ z) hz'
private lemma isCNOn_of_finiteForm {ι κ ιCon : Type*} [Finite κ] [Finite ιCon]
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f) : IsCNOn S₁ f := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite ιCon
  rw [isCNOn_def]
  exact ⟨Fintype.card κ, Fintype.card ιCon, _, _,
    isCNFormOn_of_equiv (Fintype.equivFin κ).symm (Fintype.equivFin ιCon).symm hcn⟩
private lemma isExactCNOn_of_finiteForm {ι κ ιCon : Type*} [Finite κ] [Finite ιCon]
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hex : IsExactCNFormOn P S₁ S₂ f) : IsExactCNOn S₁ f := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite ιCon
  rw [isExactCNOn_def]
  exact ⟨Fintype.card κ, Fintype.card ιCon, _, _,
    isExactCNFormOn_of_equiv (Fintype.equivFin κ).symm (Fintype.equivFin ιCon).symm hex⟩
private lemma transport_convex_on_finiteForm {ι κ ιCon : Type*}
    [Fintype ι] [Fintype κ] [Fintype ιCon]
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f) :
    let eκ := (Fintype.equivFin κ).symm
    let eCon := (Fintype.equivFin ιCon).symm
    let eZ : (ι ⊕ Fin (Fintype.card κ)) ≃ (ι ⊕ κ) := Equiv.sumCongr (Equiv.refl ι) eκ
    let S₂' : Set (EuclideanSpace ℝ (Fin (Fintype.card κ))) := {y | reindexSpace eκ y ∈ S₂}
    let P' : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin (Fintype.card κ)))
        (Fin (Fintype.card ιCon)) Empty :=
      { obj := fun z ↦ P.obj (reindexSpace eZ z)
        eqCon := fun i z ↦ P.eqCon (eCon i) (reindexSpace eZ z)
        ineqCon := fun j ↦ j.elim }
    (IsWeakUniformConvexOn (jointSet S₁ S₂) P.obj →
      IsWeakUniformConvexOn (jointSet S₁ S₂') P'.obj) ∧
    (IsStrongUniformConvexOn (jointSet S₁ S₂) P.obj →
      IsStrongUniformConvexOn (jointSet S₁ S₂') P'.obj) ∧
    (IsUniformConvexOn (jointSet S₁ S₂) P.obj →
      IsUniformConvexOn (jointSet S₁ S₂') P'.obj) := by
  have hcn' := isCNFormOn_of_equiv (Fintype.equivFin κ).symm (Fintype.equivFin ιCon).symm hcn
  rw [isCNFormOn_def] at hcn'
  exact reindexed_convex_types _ (convex_jointSet hcn'.1 hcn'.2.1)
    (fun _ hz ↦ reindexed_jointSet_mem _ hz)
private lemma mem_cnFeasibleSet_pairEmb {ι κ ιCon : Type*}
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    pairEmb x y ∈ cnFeasibleSet P S₁ S₂ ↔
      x ∈ S₁ ∧ y ∈ S₂ ∧ ∀ i, P.eqCon i (pairEmb x y) = 0 := by
  rw [mem_cnFeasibleSet_iff, fstProj_pairEmb, sndProj_pairEmb]
private lemma convex_domain_of_isExactCNOn {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsExactCNOn S₁ f) : Convex ℝ S₁ := by
  rw [isExactCNOn_def] at hf; rcases hf with ⟨_, _, _, _, hex⟩
  rw [isExactCNFormOn_def, isCNFormOn_def] at hex; exact hex.1.1
end Helpers
/-! ### 2. Negation of Exact CN Functions (Proposition 2.3) -/
section Negation
/-- **Proposition 2.3**: if `f` is an exact CN function on `S₁`, then `-f` is an exact CN
function on `S₁`. -/
theorem IsExactCNOn.neg {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsExactCNOn S₁ f) :
    IsExactCNOn S₁ (-f) := by
  rw [isExactCNOn_def] at hf; rcases hf with ⟨m, r, S₂, P, hex⟩
  rw [isExactCNFormOn_def, isCNFormOn_def] at hex
  rcases hex with ⟨⟨hS₁, hS₂, _, hobj, heq, hatt⟩, hexact⟩
  let projOld : EuclideanSpace ℝ (ι ⊕ (Fin m ⊕ Fin 1)) → EuclideanSpace ℝ (ι ⊕ Fin m) :=
    fun w ↦ pairEmb (fstProj w) (fstProj (sndProj w))
  have hp_add : ∀ w₁ w₂, projOld (w₁ + w₂) = projOld w₁ + projOld w₂ :=
    fun _ _ ↦ by dsimp only [projOld]; simp
  have hp_smul : ∀ (a : ℝ) w, projOld (a • w) = a • projOld w :=
    fun _ _ ↦ by dsimp only [projOld]; simp
  let S₂' : Set (EuclideanSpace ℝ (Fin m ⊕ Fin 1)) := jointSet S₂ univ
  have hS₂' : Convex ℝ S₂' := convex_jointSet hS₂ convex_univ
  have hjoint : ∀ w ∈ jointSet S₁ S₂', projOld w ∈ jointSet S₁ S₂ := by
    intro w hw; rw [mem_jointSet_iff] at hw ⊢
    dsimp only [projOld]; rw [fstProj_pairEmb, sndProj_pairEmb]
    exact ⟨hw.1, (mem_jointSet_iff.mp hw.2).1⟩
  let P' : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ (Fin m ⊕ Fin 1))) (Fin r ⊕ Fin 1) Empty :=
    { obj := fun w ↦ -w (Sum.inr (Sum.inr 0))
      eqCon := fun i w ↦ match i with
        | Sum.inl i₀ => P.eqCon i₀ (projOld w)
        | Sum.inr _ => P.obj (projOld w) - w (Sum.inr (Sum.inr 0))
      ineqCon := fun j ↦ j.elim }
  refine isExactCNOn_of_finiteForm (P := P') (S₂ := S₂') ?_
  rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨hS₁, hS₂', inferInstance,
    convexOn_linear_fn (convex_jointSet hS₁ hS₂')
      (fun _ _ ↦ by dsimp only [P']; simp [add_comm]) (fun _ _ ↦ by dsimp only [P']; simp),
    fun i ↦ ?_, fun x hx ↦ ?_⟩, fun w hw ↦ ?_⟩
  · rcases i with i₀ | _
    · exact convexOn_comp_linear hp_add hp_smul (convex_jointSet hS₁ hS₂') hjoint (heq i₀)
    · exact convexOn_sub_linear_fn
        (convexOn_comp_linear hp_add hp_smul (convex_jointSet hS₁ hS₂') hjoint hobj)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · obtain ⟨y, hy_feas, hy_eq, _⟩ := hatt x hx
    rw [mem_cnFeasibleSet_pairEmb] at hy_feas
    let yNew : EuclideanSpace ℝ (Fin m ⊕ Fin 1) := pairEmb y (WithLp.toLp 2 ![f x])
    have hp : projOld (pairEmb x yNew) = pairEmb x y := by
      ext s; rcases s with _ | (_ | _) <;> simp [projOld, yNew]
    refine ⟨yNew, ?_, ?_, fun y' hy' ↦ ?_⟩
    · rw [mem_cnFeasibleSet_pairEmb]
      refine ⟨hx, mem_jointSet_pairEmb.mpr ⟨hy_feas.2.1, mem_univ _⟩, fun i ↦ ?_⟩
      rcases i with i₀ | _
      · dsimp only [P']; rw [hp]; exact hy_feas.2.2 i₀
      · dsimp only [P']; rw [hp]; simp [yNew, hy_eq]
    · simp [P', yNew]
    · rw [mem_cnFeasibleSet_pairEmb] at hy'
      have hcon := hy'.2.2 (Sum.inr 0); dsimp only [P'] at hcon
      have hp' : projOld (pairEmb x y') = pairEmb x (fstProj y') := by
        ext s; rcases s with _ | (_ | _) <;> simp [projOld]
      rw [hp', pairEmb_apply_inr] at hcon
      have hy'_old : pairEmb x (fstProj y') ∈ cnFeasibleSet P S₁ S₂ := by
        rw [mem_cnFeasibleSet_pairEmb]; refine ⟨hx, (mem_jointSet_iff.mp hy'.2.1).1, fun i₀ ↦ ?_⟩
        have hc := hy'.2.2 (Sum.inl i₀); dsimp only [P'] at hc; rwa [hp'] at hc
      have hfx : f x = P.obj (pairEmb x (fstProj y')) := by simpa using hexact _ hy'_old
      simp only [Pi.neg_apply, P', pairEmb_apply_inr]; linarith
  · rw [mem_cnFeasibleSet_iff] at hw
    have hp_feas : projOld w ∈ cnFeasibleSet P S₁ S₂ := by
      rw [mem_cnFeasibleSet_pairEmb]
      exact ⟨hw.1, (mem_jointSet_iff.mp hw.2.1).1, fun i₀ ↦ hw.2.2 (Sum.inl i₀)⟩
    have hfx : f (fstProj w) = P.obj (projOld w) := by
      have h1 := hexact _ hp_feas
      have h2 : fstProj (projOld w) = fstProj w := by dsimp only [projOld]; rw [fstProj_pairEmb]
      rwa [h2] at h1
    have hcon := hw.2.2 (Sum.inr 0); dsimp only [P'] at hcon ⊢; simp only [Pi.neg_apply]; linarith
end Negation

/-! ### 3. Positive Conic and Real Linear Combinations (Proposition 2.4) -/

section LinearCombinations

private def posCombProgram {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*} (α₁ α₂ : ℝ)
    (P₁ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty)
    (P₂ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty) :
    NonlinearProgram (EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))) (ιCon₁ ⊕ ιCon₂) Empty where
  obj w := α₁ * P₁.obj (pairEmb (fstProj w) (fstProj (sndProj w))) +
    α₂ * P₂.obj (pairEmb (fstProj w) (sndProj (sndProj w)))
  eqCon
    | Sum.inl i, w => P₁.eqCon i (pairEmb (fstProj w) (fstProj (sndProj w)))
    | Sum.inr j, w => P₂.eqCon j (pairEmb (fstProj w) (sndProj (sndProj w)))
  ineqCon k := k.elim

private lemma posCombProgram_isCNFormOn {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {P₁ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty}
    {P₂ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)}
    {S₂₁ : Set (EuclideanSpace ℝ κ₁)} {S₂₂ : Set (EuclideanSpace ℝ κ₂)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ}
    (hcn₁ : IsCNFormOn P₁ S₁ S₂₁ f₁) (hcn₂ : IsCNFormOn P₂ S₁ S₂₂ f₂) :
    IsCNFormOn (posCombProgram α₁ α₂ P₁ P₂) S₁ (jointSet S₂₁ S₂₂)
      (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isCNFormOn_def] at hcn₁ hcn₂ ⊢
  rcases hcn₁ with ⟨hS₁, hS₂₁, _, hobj₁, heq₁, hatt₁⟩
  rcases hcn₂ with ⟨_, hS₂₂, _, hobj₂, heq₂, hatt₂⟩
  let proj₁ : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂)) → EuclideanSpace ℝ (ι ⊕ κ₁) :=
    fun w ↦ pairEmb (fstProj w) (fstProj (sndProj w))
  let proj₂ : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂)) → EuclideanSpace ℝ (ι ⊕ κ₂) :=
    fun w ↦ pairEmb (fstProj w) (sndProj (sndProj w))
  have hS₂' := convex_jointSet hS₂₁ hS₂₂
  have hj₁ : ∀ w ∈ jointSet S₁ (jointSet S₂₁ S₂₂), proj₁ w ∈ jointSet S₁ S₂₁ := by
    intro w hw; rw [mem_jointSet_iff] at hw ⊢
    dsimp only [proj₁]; rw [fstProj_pairEmb, sndProj_pairEmb]
    exact ⟨hw.1, (mem_jointSet_iff.mp hw.2).1⟩
  have hj₂ : ∀ w ∈ jointSet S₁ (jointSet S₂₁ S₂₂), proj₂ w ∈ jointSet S₁ S₂₂ := by
    intro w hw; rw [mem_jointSet_iff] at hw ⊢
    dsimp only [proj₂]; rw [fstProj_pairEmb, sndProj_pairEmb]
    exact ⟨hw.1, (mem_jointSet_iff.mp hw.2).2⟩
  refine ⟨hS₁, hS₂', ⟨Sum.inl (Classical.arbitrary ιCon₁)⟩,
    ((convexOn_comp_linear (fun _ _ ↦ by dsimp only [proj₁]; simp)
        (fun _ _ ↦ by dsimp only [proj₁]; simp) (convex_jointSet hS₁ hS₂') hj₁ hobj₁).smul
      hα₁.le).add
      ((convexOn_comp_linear (fun _ _ ↦ by dsimp only [proj₂]; simp)
        (fun _ _ ↦ by dsimp only [proj₂]; simp) (convex_jointSet hS₁ hS₂') hj₂ hobj₂).smul
      hα₂.le),
    fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rcases i with i₁ | i₂
    · exact convexOn_comp_linear (fun _ _ ↦ by dsimp only [proj₁]; simp)
        (fun _ _ ↦ by dsimp only [proj₁]; simp) (convex_jointSet hS₁ hS₂') hj₁ (heq₁ i₁)
    · exact convexOn_comp_linear (fun _ _ ↦ by dsimp only [proj₂]; simp)
        (fun _ _ ↦ by dsimp only [proj₂]; simp) (convex_jointSet hS₁ hS₂') hj₂ (heq₂ i₂)
  · obtain ⟨y₁, hy₁_feas, hy₁_eq, hy₁_min⟩ := hatt₁ x hx
    obtain ⟨y₂, hy₂_feas, hy₂_eq, hy₂_min⟩ := hatt₂ x hx
    rw [mem_cnFeasibleSet_pairEmb] at hy₁_feas hy₂_feas
    refine ⟨pairEmb y₁ y₂, ?_, ?_, fun y' hy' ↦ ?_⟩
    · rw [mem_cnFeasibleSet_pairEmb]
      refine ⟨hx, mem_jointSet_pairEmb.mpr ⟨hy₁_feas.2.1, hy₂_feas.2.1⟩, fun i ↦ ?_⟩
      rcases i with i₁ | i₂
      · simpa [posCombProgram] using hy₁_feas.2.2 i₁
      · simpa [posCombProgram] using hy₂_feas.2.2 i₂
    · simp [posCombProgram, hy₁_eq, hy₂_eq]
    · rw [mem_cnFeasibleSet_pairEmb] at hy'
      have hy'₁ : pairEmb x (fstProj y') ∈ cnFeasibleSet P₁ S₁ S₂₁ := by
        rw [mem_cnFeasibleSet_pairEmb]; exact ⟨hx, (mem_jointSet_iff.mp hy'.2.1).1,
          fun i₁ ↦ by simpa [posCombProgram] using hy'.2.2 (Sum.inl i₁)⟩
      have hy'₂ : pairEmb x (sndProj y') ∈ cnFeasibleSet P₂ S₁ S₂₂ := by
        rw [mem_cnFeasibleSet_pairEmb]; exact ⟨hx, (mem_jointSet_iff.mp hy'.2.1).2,
          fun i₂ ↦ by simpa [posCombProgram] using hy'.2.2 (Sum.inr i₂)⟩
      dsimp only [posCombProgram]; rw [fstProj_pairEmb, sndProj_pairEmb]
      nlinarith [hy₁_min (fstProj y') hy'₁, hy₂_min (sndProj y') hy'₂]

private lemma posCombProgram_isExactCNFormOn {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {P₁ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty}
    {P₂ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)}
    {S₂₁ : Set (EuclideanSpace ℝ κ₁)} {S₂₂ : Set (EuclideanSpace ℝ κ₂)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ}
    (hex₁ : IsExactCNFormOn P₁ S₁ S₂₁ f₁) (hex₂ : IsExactCNFormOn P₂ S₁ S₂₂ f₂) :
    IsExactCNFormOn (posCombProgram α₁ α₂ P₁ P₂) S₁ (jointSet S₂₁ S₂₂)
      (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isExactCNFormOn_def] at hex₁ hex₂ ⊢
  refine ⟨posCombProgram_isCNFormOn hα₁ hα₂ hex₁.1 hex₂.1, fun w hw ↦ ?_⟩
  rw [mem_cnFeasibleSet_iff] at hw
  have hw₁ : pairEmb (fstProj w) (fstProj (sndProj w)) ∈ cnFeasibleSet P₁ S₁ S₂₁ := by
    rw [mem_cnFeasibleSet_pairEmb]; exact ⟨hw.1, (mem_jointSet_iff.mp hw.2.1).1,
      fun i₁ ↦ by simpa [posCombProgram] using hw.2.2 (Sum.inl i₁)⟩
  have hw₂ : pairEmb (fstProj w) (sndProj (sndProj w)) ∈ cnFeasibleSet P₂ S₁ S₂₂ := by
    rw [mem_cnFeasibleSet_pairEmb]; exact ⟨hw.1, (mem_jointSet_iff.mp hw.2.1).2,
      fun i₂ ↦ by simpa [posCombProgram] using hw.2.2 (Sum.inr i₂)⟩
  have h1 := hex₁.2 _ hw₁; have h2 := hex₂.2 _ hw₂
  rw [fstProj_pairEmb] at h1 h2; dsimp only [posCombProgram]; rw [h1, h2]

private lemma norm_pairEmb_le_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖pairEmb x y‖ ≤ (2 : ℝ) * r := by
  have hr : 0 ≤ r := le_trans (norm_nonneg x) hx
  have hsq : ‖pairEmb x y‖ ^ 2 ≤ ((2 : ℝ) * r) ^ 2 := by
    rw [norm_sq_pairEmb]; nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [norm_nonneg (pairEmb x y)]

private noncomputable def combProj1CLM {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂] :
    EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂)) →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ₁) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ pairEmb (fstProj w) (fstProj (sndProj w))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (2 : ℝ) fun w ↦ norm_pairEmb_le_two (norm_fstProj_le w)
      ((norm_fstProj_le (sndProj w)).trans (norm_sndProj_le w))

private noncomputable def combProj2CLM {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂] :
    EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂)) →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ₂) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ pairEmb (fstProj w) (sndProj (sndProj w))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (2 : ℝ) fun w ↦ norm_pairEmb_le_two (norm_fstProj_le w)
      ((norm_sndProj_le (sndProj w)).trans (norm_sndProj_le w))

private lemma combProj1CLM_apply_inl {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (d : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))) (i : ι) :
    combProj1CLM d (Sum.inl i) = d (Sum.inl i) := by
  change pairEmb (fstProj d) (fstProj (sndProj d)) (Sum.inl i) = d (Sum.inl i); simp

private lemma combProj1CLM_apply_inr {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (d : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))) (j : κ₁) :
    combProj1CLM d (Sum.inr j) = d (Sum.inr (Sum.inl j)) := by
  change pairEmb (fstProj d) (fstProj (sndProj d)) (Sum.inr j) = d (Sum.inr (Sum.inl j)); simp

private lemma combProj2CLM_apply_inr {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (d : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))) (k : κ₂) :
    combProj2CLM d (Sum.inr k) = d (Sum.inr (Sum.inr k)) := by
  change pairEmb (fstProj d) (sndProj (sndProj d)) (Sum.inr k) = d (Sum.inr (Sum.inr k)); simp

private lemma combProj1CLM_mem {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂₁ : Set (EuclideanSpace ℝ κ₁)}
    {S₂₂ : Set (EuclideanSpace ℝ κ₂)} {w : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))}
    (hw : w ∈ jointSet S₁ (jointSet S₂₁ S₂₂)) : combProj1CLM w ∈ jointSet S₁ S₂₁ := by
  rw [mem_jointSet_iff] at hw ⊢
  change fstProj (pairEmb (fstProj w) (fstProj (sndProj w))) ∈ S₁ ∧
    sndProj (pairEmb (fstProj w) (fstProj (sndProj w))) ∈ S₂₁
  rw [fstProj_pairEmb, sndProj_pairEmb]; exact ⟨hw.1, (mem_jointSet_iff.mp hw.2).1⟩
private lemma combProj2CLM_mem {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂₁ : Set (EuclideanSpace ℝ κ₁)}
    {S₂₂ : Set (EuclideanSpace ℝ κ₂)} {w : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))}
    (hw : w ∈ jointSet S₁ (jointSet S₂₁ S₂₂)) : combProj2CLM w ∈ jointSet S₁ S₂₂ := by
  rw [mem_jointSet_iff] at hw ⊢
  change fstProj (pairEmb (fstProj w) (sndProj (sndProj w))) ∈ S₁ ∧
    sndProj (pairEmb (fstProj w) (sndProj (sndProj w))) ∈ S₂₂
  rw [fstProj_pairEmb, sndProj_pairEmb]; exact ⟨hw.1, (mem_jointSet_iff.mp hw.2).2⟩
private lemma posCombProgram_obj_grad {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    [Fintype ι] [Fintype κ₁] [Fintype κ₂] (α₁ α₂ : ℝ)
    (P₁ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty)
    (P₂ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty)
    {w : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))}
    (hd₁ : DifferentiableAt ℝ P₁.obj (combProj1CLM w))
    (hd₂ : DifferentiableAt ℝ P₂.obj (combProj2CLM w)) (d : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))) :
    DifferentiableAt ℝ (posCombProgram α₁ α₂ P₁ P₂).obj w ∧
      ⟪∇ (posCombProgram α₁ α₂ P₁ P₂).obj w, d⟫_ℝ =
        α₁ * ⟪∇ P₁.obj (combProj1CLM w), combProj1CLM d⟫_ℝ +
          α₂ * ⟪∇ P₂.obj (combProj2CLM w), combProj2CLM d⟫_ℝ := by
  have hdf₁ : HasFDerivAt (fun z ↦ α₁ * P₁.obj (combProj1CLM z))
      (α₁ • ((fderiv ℝ P₁.obj (combProj1CLM w)).comp combProj1CLM)) w :=
    (hd₁.hasFDerivAt.comp w combProj1CLM.hasFDerivAt).const_mul α₁
  have hdf₂ : HasFDerivAt (fun z ↦ α₂ * P₂.obj (combProj2CLM z))
      (α₂ • ((fderiv ℝ P₂.obj (combProj2CLM w)).comp combProj2CLM)) w :=
    (hd₂.hasFDerivAt.comp w combProj2CLM.hasFDerivAt).const_mul α₂
  have hdf : HasFDerivAt (posCombProgram α₁ α₂ P₁ P₂).obj
      (α₁ • ((fderiv ℝ P₁.obj (combProj1CLM w)).comp combProj1CLM) +
        α₂ • ((fderiv ℝ P₂.obj (combProj2CLM w)).comp combProj2CLM)) w := hdf₁.add hdf₂
  refine ⟨hdf.differentiableAt, ?_⟩
  rw [inner_gradient_left, inner_gradient_left, inner_gradient_left, hdf.fderiv]; simp [smul_eq_mul]
private lemma posCombProgram_obj_quad {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (α₁ α₂ : ℝ) (M₁ : Matrix (ι ⊕ κ₁) (ι ⊕ κ₁) ℝ) (M₂ : Matrix (ι ⊕ κ₂) (ι ⊕ κ₂) ℝ)
    (d : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂))) :
    d.ofLp ⬝ᵥ
      ((α₁ • pullbackMatrix combProj1CLM M₁ + α₂ • pullbackMatrix combProj2CLM M₂) *ᵥ d.ofLp) =
      α₁ * ((combProj1CLM d).ofLp ⬝ᵥ (M₁ *ᵥ (combProj1CLM d).ofLp)) +
        α₂ * ((combProj2CLM d).ofLp ⬝ᵥ (M₂ *ᵥ (combProj2CLM d).ofLp)) := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_pullbackMatrix_mulVec]
private lemma posCombProgram_obj_convex_types {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {P₁ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty}
    {P₂ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} (hS₁ : Convex ℝ S₁)
    {S₂₁ : Set (EuclideanSpace ℝ κ₁)} (hS₂₁ : Convex ℝ S₂₁)
    {S₂₂ : Set (EuclideanSpace ℝ κ₂)} (hS₂₂ : Convex ℝ S₂₂) :
    (IsWeakUniformConvexOn (jointSet S₁ S₂₁) P₁.obj →
      IsWeakUniformConvexOn (jointSet S₁ S₂₂) P₂.obj →
      IsWeakUniformConvexOn (jointSet S₁ (jointSet S₂₁ S₂₂))
        (posCombProgram α₁ α₂ P₁ P₂).obj) ∧
    (IsStrongUniformConvexOn (jointSet S₁ S₂₁) P₁.obj →
      IsStrongUniformConvexOn (jointSet S₁ S₂₂) P₂.obj →
      IsStrongUniformConvexOn (jointSet S₁ (jointSet S₂₁ S₂₂))
        (posCombProgram α₁ α₂ P₁ P₂).obj) ∧
    (IsUniformConvexOn (jointSet S₁ S₂₁) P₁.obj →
      IsUniformConvexOn (jointSet S₁ S₂₂) P₂.obj →
      IsUniformConvexOn (jointSet S₁ (jointSet S₂₁ S₂₂))
        (posCombProgram α₁ α₂ P₁ P₂).obj) := by
  have hdom := convex_jointSet hS₁ (convex_jointSet hS₂₁ hS₂₂)
  have hlin : ∀ (B₁ : EuclideanSpace ℝ (ι ⊕ κ₁) → Matrix (ι ⊕ κ₁) (ι ⊕ κ₁) ℝ)
      (B₂ : EuclideanSpace ℝ (ι ⊕ κ₂) → Matrix (ι ⊕ κ₂) (ι ⊕ κ₂) ℝ),
      (∀ z ∈ jointSet S₁ S₂₁, DifferentiableAt ℝ P₁.obj z) →
      (∀ z ∈ jointSet S₁ S₂₂, DifferentiableAt ℝ P₂.obj z) →
      (∀ z ∈ jointSet S₁ S₂₁, ∀ d, z + d ∈ jointSet S₁ S₂₁ →
        ⟪∇ P₁.obj z, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B₁ z *ᵥ d.ofLp)) ≤
          P₁.obj (z + d) - P₁.obj z) →
      (∀ z ∈ jointSet S₁ S₂₂, ∀ d, z + d ∈ jointSet S₁ S₂₂ →
        ⟪∇ P₂.obj z, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B₂ z *ᵥ d.ofLp)) ≤
          P₂.obj (z + d) - P₂.obj z) →
      ∀ w ∈ jointSet S₁ (jointSet S₂₁ S₂₂), ∀ d, w + d ∈ jointSet S₁ (jointSet S₂₁ S₂₂) →
        ⟪∇ (posCombProgram α₁ α₂ P₁ P₂).obj w, d⟫_ℝ + (1 / 2 : ℝ) *
          (d.ofLp ⬝ᵥ ((α₁ • pullbackMatrix combProj1CLM (B₁ (combProj1CLM w)) +
            α₂ • pullbackMatrix combProj2CLM (B₂ (combProj2CLM w))) *ᵥ d.ofLp)) ≤
          (posCombProgram α₁ α₂ P₁ P₂).obj (w + d) - (posCombProgram α₁ α₂ P₁ P₂).obj w := by
    intro B₁ B₂ hd₁ hd₂ hb₁' hb₂' w hw d hwd
    have hb₁ := hb₁' _ (combProj1CLM_mem hw) (combProj1CLM d)
      (by rw [← map_add]; exact combProj1CLM_mem hwd)
    have hb₂ := hb₂' _ (combProj2CLM_mem hw) (combProj2CLM d)
      (by rw [← map_add]; exact combProj2CLM_mem hwd)
    rw [← map_add] at hb₁ hb₂
    rw [(posCombProgram_obj_grad α₁ α₂ P₁ P₂ (hd₁ _ (combProj1CLM_mem hw))
      (hd₂ _ (combProj2CLM_mem hw)) d).2, posCombProgram_obj_quad]
    change _ ≤ (α₁ * P₁.obj (combProj1CLM (w + d)) + α₂ * P₂.obj (combProj2CLM (w + d))) -
      (α₁ * P₁.obj (combProj1CLM w) + α₂ * P₂.obj (combProj2CLM w)); nlinarith
  refine ⟨fun hw₁ hw₂ ↦ ?_, fun hs₁ hs₂ ↦ ?_, fun hu₁ hu₂ ↦ ?_⟩
  · rw [isWeakUniformConvexOn_def] at hw₁ hw₂ ⊢
    rcases hw₁ with ⟨B₁, hB₁⟩; rcases hw₂ with ⟨B₂, hB₂⟩
    rw [isWeakUniformConvexWithOn_def] at hB₁ hB₂
    rcases hB₁ with ⟨_, hd₁, hPSD₁, hb₁⟩; rcases hB₂ with ⟨_, hd₂, hPSD₂, hb₂⟩
    refine ⟨fun w ↦ α₁ • pullbackMatrix combProj1CLM (B₁ (combProj1CLM w)) +
      α₂ • pullbackMatrix combProj2CLM (B₂ (combProj2CLM w)), ?_⟩
    rw [isWeakUniformConvexWithOn_def]
    exact ⟨hdom, fun w hw ↦ (posCombProgram_obj_grad α₁ α₂ P₁ P₂ (hd₁ _ (combProj1CLM_mem hw))
      (hd₂ _ (combProj2CLM_mem hw)) 0).1,
      fun w hw ↦ posSemidef_add_smul (posSemidef_pullbackMatrix _ (hPSD₁ _ (combProj1CLM_mem hw)))
        (posSemidef_pullbackMatrix _ (hPSD₂ _ (combProj2CLM_mem hw))) hα₁.le hα₂.le,
      hlin B₁ B₂ hd₁ hd₂ hb₁ hb₂⟩
  · rw [isStrongUniformConvexOn_def] at hs₁ hs₂ ⊢
    rcases hs₁ with ⟨B₁, hB₁⟩; rcases hs₂ with ⟨B₂, hB₂⟩
    rw [isStrongUniformConvexWithOn_def] at hB₁ hB₂
    rcases hB₁ with ⟨_, hd₁, hPD₁, hb₁⟩; rcases hB₂ with ⟨_, hd₂, hPD₂, hb₂⟩
    refine ⟨fun w ↦ α₁ • pullbackMatrix combProj1CLM (B₁ (combProj1CLM w)) +
      α₂ • pullbackMatrix combProj2CLM (B₂ (combProj2CLM w)), ?_⟩
    rw [isStrongUniformConvexWithOn_def]
    refine ⟨hdom, fun w hw ↦ (posCombProgram_obj_grad α₁ α₂ P₁ P₂ (hd₁ _ (combProj1CLM_mem hw))
      (hd₂ _ (combProj2CLM_mem hw)) 0).1, fun w hw ↦ ?_, hlin B₁ B₂ hd₁ hd₂ hb₁ hb₂⟩
    refine posDef_of_posSemidef_sum_pos
      (posSemidef_pullbackMatrix _ (hPD₁ _ (combProj1CLM_mem hw)).posSemidef)
      (posSemidef_pullbackMatrix _ (hPD₂ _ (combProj2CLM_mem hw)).posSemidef) hα₁ hα₂ fun v hv ↦ ?_
    let d : EuclideanSpace ℝ (ι ⊕ (κ₁ ⊕ κ₂)) := WithLp.toLp 2 v
    have hd : d ≠ 0 := fun h ↦ hv (congr_arg WithLp.ofLp h)
    have hor : combProj1CLM d ≠ 0 ∨ combProj2CLM d ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hd; ext s; rcases s with i | (j | k)
      · rw [← combProj1CLM_apply_inl, hboth.1]; rfl
      · rw [← combProj1CLM_apply_inr, hboth.1]; rfl
      · rw [← combProj2CLM_apply_inr, hboth.2]; rfl
    rcases hor with h1 | h2
    · left; rw [dotProduct_pullbackMatrix_mulVec]
      exact (hPD₁ _ (combProj1CLM_mem hw)).dotProduct_mulVec_pos
        (fun h0 ↦ h1 (WithLp.ofLp_injective _ (by simpa using h0)))
    · right; rw [dotProduct_pullbackMatrix_mulVec]
      exact (hPD₂ _ (combProj2CLM_mem hw)).dotProduct_mulVec_pos
        (fun h0 ↦ h2 (WithLp.ofLp_injective _ (by simpa using h0)))
  · rw [isUniformConvexOn_def] at hu₁ hu₂ ⊢
    rcases hu₁ with ⟨_, hd₁, ρ₁, hρ₁, hb₁⟩; rcases hu₂ with ⟨_, hd₂, ρ₂, hρ₂, hb₂⟩
    let ρ : ℝ := min (α₁ * ρ₁) (α₂ * ρ₂)
    refine ⟨hdom, fun w hw ↦ (posCombProgram_obj_grad α₁ α₂ P₁ P₂ (hd₁ _ (combProj1CLM_mem hw))
      (hd₂ _ (combProj2CLM_mem hw)) 0).1, ρ, lt_min (mul_pos hα₁ hρ₁) (mul_pos hα₂ hρ₂),
      fun w hw d hwd ↦ ?_⟩
    have hnorm_sum : ‖d‖ ^ 2 ≤ ‖combProj1CLM d‖ ^ 2 + ‖combProj2CLM d‖ ^ 2 := by
      have hd_eq :
          ‖d‖ ^ 2 = ‖fstProj d‖ ^ 2 + ‖fstProj (sndProj d)‖ ^ 2 + ‖sndProj (sndProj d)‖ ^ 2 := by
        have h1 := norm_sq_pairEmb (fstProj d) (sndProj d)
        have h2 := norm_sq_pairEmb (fstProj (sndProj d)) (sndProj (sndProj d))
        rw [pairEmb_fstProj_sndProj] at h1 h2; linarith
      have hL1 : ‖combProj1CLM d‖ ^ 2 = ‖fstProj d‖ ^ 2 + ‖fstProj (sndProj d)‖ ^ 2 :=
        norm_sq_pairEmb _ _
      have hL2 : ‖combProj2CLM d‖ ^ 2 = ‖fstProj d‖ ^ 2 + ‖sndProj (sndProj d)‖ ^ 2 :=
        norm_sq_pairEmb _ _
      nlinarith [sq_nonneg ‖fstProj d‖]
    have hquad : (ρ / 2) * ‖d‖ ^ 2 ≤
        α₁ * ((ρ₁ / 2) * ‖combProj1CLM d‖ ^ 2) + α₂ * ((ρ₂ / 2) * ‖combProj2CLM d‖ ^ 2) := by
      have h1 : ρ ≤ α₁ * ρ₁ := min_le_left _ _; have h2 : ρ ≤ α₂ * ρ₂ := min_le_right _ _
      calc (ρ / 2) * ‖d‖ ^ 2 ≤ (ρ / 2) * (‖combProj1CLM d‖ ^ 2 + ‖combProj2CLM d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
        _ = (ρ / 2) * ‖combProj1CLM d‖ ^ 2 + (ρ / 2) * ‖combProj2CLM d‖ ^ 2 := by ring
        _ ≤ ((α₁ * ρ₁) / 2) * ‖combProj1CLM d‖ ^ 2 + ((α₂ * ρ₂) / 2) * ‖combProj2CLM d‖ ^ 2 := by
            nlinarith [sq_nonneg ‖combProj1CLM d‖, sq_nonneg ‖combProj2CLM d‖]
        _ = α₁ * ((ρ₁ / 2) * ‖combProj1CLM d‖ ^ 2) +
              α₂ * ((ρ₂ / 2) * ‖combProj2CLM d‖ ^ 2) := by ring
    have hbi₁ := hb₁ _ (combProj1CLM_mem hw) (combProj1CLM d)
      (by rw [← map_add]; exact combProj1CLM_mem hwd)
    have hbi₂ := hb₂ _ (combProj2CLM_mem hw) (combProj2CLM d)
      (by rw [← map_add]; exact combProj2CLM_mem hwd)
    rw [← map_add] at hbi₁ hbi₂
    rw [(posCombProgram_obj_grad α₁ α₂ P₁ P₂ (hd₁ _ (combProj1CLM_mem hw))
      (hd₂ _ (combProj2CLM_mem hw)) d).2]
    change _ ≤ (α₁ * P₁.obj (combProj1CLM (w + d)) + α₂ * P₂.obj (combProj2CLM (w + d))) -
      (α₁ * P₁.obj (combProj1CLM w) + α₂ * P₂.obj (combProj2CLM w)); nlinarith
private lemma posComb_finite_witness {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype ιCon₁] [Fintype ιCon₂]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {P₁ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty}
    {P₂ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)}
    {S₂₁ : Set (EuclideanSpace ℝ κ₁)} {S₂₂ : Set (EuclideanSpace ℝ κ₂)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ}
    (hcn₁ : IsCNFormOn P₁ S₁ S₂₁ f₁) (hcn₂ : IsCNFormOn P₂ S₁ S₂₂ f₂) :
    let eκ := (Fintype.equivFin (κ₁ ⊕ κ₂)).symm
    let eCon := (Fintype.equivFin (ιCon₁ ⊕ ιCon₂)).symm
    let eZ := Equiv.sumCongr (Equiv.refl ι) eκ
    let S₂' : Set (EuclideanSpace ℝ (Fin (Fintype.card (κ₁ ⊕ κ₂)))) :=
      {y | reindexSpace eκ y ∈ jointSet S₂₁ S₂₂}
    let P' : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin (Fintype.card (κ₁ ⊕ κ₂))))
        (Fin (Fintype.card (ιCon₁ ⊕ ιCon₂))) Empty :=
      { obj := fun z ↦ (posCombProgram α₁ α₂ P₁ P₂).obj (reindexSpace eZ z)
        eqCon := fun i z ↦ (posCombProgram α₁ α₂ P₁ P₂).eqCon (eCon i) (reindexSpace eZ z)
        ineqCon := fun j ↦ j.elim }
    IsCNFormOn P' S₁ S₂' (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) ∧
    (IsWeakUniformConvexOn (jointSet S₁ S₂₁) P₁.obj →
      IsWeakUniformConvexOn (jointSet S₁ S₂₂) P₂.obj →
      IsWeakUniformConvexOn (jointSet S₁ S₂') P'.obj) ∧
    (IsStrongUniformConvexOn (jointSet S₁ S₂₁) P₁.obj →
      IsStrongUniformConvexOn (jointSet S₁ S₂₂) P₂.obj →
      IsStrongUniformConvexOn (jointSet S₁ S₂') P'.obj) ∧
    (IsUniformConvexOn (jointSet S₁ S₂₁) P₁.obj →
      IsUniformConvexOn (jointSet S₁ S₂₂) P₂.obj →
      IsUniformConvexOn (jointSet S₁ S₂') P'.obj) := by
  have h1 := hcn₁; have h2 := hcn₂; rw [isCNFormOn_def] at h1 h2
  have hcn := posCombProgram_isCNFormOn hα₁ hα₂ hcn₁ hcn₂
  have ht := transport_convex_on_finiteForm hcn
  have hc := posCombProgram_obj_convex_types (P₁ := P₁) (P₂ := P₂) hα₁ hα₂ h1.1 h1.2.1 h2.2.1
  exact ⟨isCNFormOn_of_equiv _ _ hcn, fun hw₁ hw₂ ↦ ht.1 (hc.1 hw₁ hw₂),
    fun hs₁ hs₂ ↦ ht.2.1 (hc.2.1 hs₁ hs₂), fun hu₁ hu₂ ↦ ht.2.2 (hc.2.2 hu₁ hu₂)⟩
/-- **Proposition 2.4 (CN)**: positive conic combinations of CN functions are CN. -/
theorem IsCNOn.pos_comb {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsCNOn S₁ f₁) (hf₂ : IsCNOn S₁ f₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) : IsCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isCNOn_def] at hf₁ hf₂; rcases hf₁ with ⟨_, _, _, _, hcn₁⟩; rcases hf₂ with ⟨_, _, _, _, hcn₂⟩
  exact isCNOn_of_finiteForm (posCombProgram_isCNFormOn hα₁ hα₂ hcn₁ hcn₂)
/-- **Proposition 2.4 (weak uniform CN)**: positive conic combinations of weak uniform CN
functions are weak uniform CN. -/
theorem IsWeakUniformCNOn.pos_comb {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsWeakUniformCNOn S₁ f₁)
    (hf₂ : IsWeakUniformCNOn S₁ f₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsWeakUniformCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isWeakUniformCNOn_def] at hf₁ hf₂ ⊢
  rcases hf₁ with ⟨_, _, _, _, hw₁⟩; rcases hf₂ with ⟨_, _, _, _, hw₂⟩
  rw [isWeakUniformCNFormOn_def] at hw₁ hw₂
  have hw := posComb_finite_witness hα₁ hα₂ hw₁.1 hw₂.1
  exact ⟨_, _, _, _, by rw [isWeakUniformCNFormOn_def]; exact ⟨hw.1, hw.2.1 hw₁.2 hw₂.2⟩⟩
/-- **Proposition 2.4 (strong uniform CN)**: positive conic combinations of strong uniform CN
functions are strong uniform CN. -/
theorem IsStrongUniformCNOn.pos_comb {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsStrongUniformCNOn S₁ f₁)
    (hf₂ : IsStrongUniformCNOn S₁ f₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsStrongUniformCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isStrongUniformCNOn_def] at hf₁ hf₂ ⊢
  rcases hf₁ with ⟨_, _, _, _, hs₁⟩; rcases hf₂ with ⟨_, _, _, _, hs₂⟩
  rw [isStrongUniformCNFormOn_def] at hs₁ hs₂
  have hw := posComb_finite_witness hα₁ hα₂ hs₁.1 hs₂.1
  exact ⟨_, _, _, _, by rw [isStrongUniformCNFormOn_def]; exact ⟨hw.1, hw.2.2.1 hs₁.2 hs₂.2⟩⟩
/-- **Proposition 2.4 (uniform CN)**: positive conic combinations of uniform CN functions are
uniform CN. -/
theorem IsUniformCNOn.pos_comb {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsUniformCNOn S₁ f₁) (hf₂ : IsUniformCNOn S₁ f₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsUniformCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isUniformCNOn_def] at hf₁ hf₂ ⊢
  rcases hf₁ with ⟨_, _, _, _, hu₁⟩; rcases hf₂ with ⟨_, _, _, _, hu₂⟩
  rw [isUniformCNFormOn_def] at hu₁ hu₂
  have hw := posComb_finite_witness hα₁ hα₂ hu₁.1 hu₂.1
  exact ⟨_, _, _, _, by rw [isUniformCNFormOn_def]; exact ⟨hw.1, hw.2.2.2 hu₁.2 hu₂.2⟩⟩
/-- **Proposition 2.4 (exact CN, positive combination)**: positive conic combinations of exact CN
functions are exact CN. -/
theorem IsExactCNOn.pos_comb {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsExactCNOn S₁ f₁) (hf₂ : IsExactCNOn S₁ f₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsExactCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isExactCNOn_def] at hf₁ hf₂
  rcases hf₁ with ⟨_, _, _, _, hex₁⟩; rcases hf₂ with ⟨_, _, _, _, hex₂⟩
  exact isExactCNOn_of_finiteForm (posCombProgram_isExactCNFormOn hα₁ hα₂ hex₁ hex₂)
/-- **Proposition 2.4 (weak uniform exact CN)**: positive conic combinations of weak uniform exact
CN functions are weak uniform exact CN. -/
theorem IsWeakUniformExactCNOn.pos_comb {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsWeakUniformExactCNOn S₁ f₁)
    (hf₂ : IsWeakUniformExactCNOn S₁ f₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsWeakUniformExactCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isWeakUniformExactCNOn_def] at hf₁ hf₂ ⊢
  rcases hf₁ with ⟨_, _, _, _, hex₁, hw₁⟩; rcases hf₂ with ⟨_, _, _, _, hex₂, hw₂⟩
  have hw := posComb_finite_witness hα₁ hα₂
    (Eq.mp (isExactCNFormOn_def _ _ _ _) hex₁).1 (Eq.mp (isExactCNFormOn_def _ _ _ _) hex₂).1
  exact ⟨_, _, _, _,
    isExactCNFormOn_of_equiv _ _ (posCombProgram_isExactCNFormOn hα₁ hα₂ hex₁ hex₂), hw.2.1 hw₁ hw₂⟩
/-- **Proposition 2.4 (strong uniform exact CN)**: positive conic combinations of strong uniform
exact CN functions are strong uniform exact CN. -/
theorem IsStrongUniformExactCNOn.pos_comb {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsStrongUniformExactCNOn S₁ f₁)
    (hf₂ : IsStrongUniformExactCNOn S₁ f₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsStrongUniformExactCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isStrongUniformExactCNOn_def] at hf₁ hf₂ ⊢
  rcases hf₁ with ⟨_, _, _, _, hex₁, hs₁⟩; rcases hf₂ with ⟨_, _, _, _, hex₂, hs₂⟩
  have hw := posComb_finite_witness hα₁ hα₂
    (Eq.mp (isExactCNFormOn_def _ _ _ _) hex₁).1 (Eq.mp (isExactCNFormOn_def _ _ _ _) hex₂).1
  exact ⟨_, _, _, _,
    isExactCNFormOn_of_equiv _ _ (posCombProgram_isExactCNFormOn hα₁ hα₂ hex₁ hex₂),
    hw.2.2.1 hs₁ hs₂⟩
/-- **Proposition 2.4 (uniform exact CN)**: positive conic combinations of uniform exact CN
functions are uniform exact CN. -/
theorem IsUniformExactCNOn.pos_comb {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsUniformExactCNOn S₁ f₁)
    (hf₂ : IsUniformExactCNOn S₁ f₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsUniformExactCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  rw [isUniformExactCNOn_def] at hf₁ hf₂ ⊢
  rcases hf₁ with ⟨_, _, _, _, hex₁, hu₁⟩; rcases hf₂ with ⟨_, _, _, _, hex₂, hu₂⟩
  have hw := posComb_finite_witness hα₁ hα₂
    (Eq.mp (isExactCNFormOn_def _ _ _ _) hex₁).1 (Eq.mp (isExactCNFormOn_def _ _ _ _) hex₂).1
  exact ⟨_, _, _, _,
    isExactCNFormOn_of_equiv _ _ (posCombProgram_isExactCNFormOn hα₁ hα₂ hex₁ hex₂),
    hw.2.2.2 hu₁ hu₂⟩
private def smulProgram {E ιCon : Type*} (α : ℝ)
    (P : NonlinearProgram E ιCon Empty) : NonlinearProgram E ιCon Empty where
  obj z := α * P.obj z; eqCon := P.eqCon; ineqCon := P.ineqCon
/-- Positive scalar multiples of exact CN functions are exact CN. -/
theorem IsExactCNOn.smul_pos {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsExactCNOn S₁ f) {α : ℝ} (hα : 0 < α) :
    IsExactCNOn S₁ (fun x ↦ α * f x) := by
  rw [isExactCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hex⟩
  rw [isExactCNFormOn_def, isCNFormOn_def] at hex
  rcases hex with ⟨⟨hS₁, hS₂, hneCon, hobj, heq, hatt⟩, hexact⟩
  refine ⟨m, r, S₂, smulProgram α P, ?_⟩
  rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨hS₁, hS₂, hneCon, hobj.smul hα.le, heq, fun x hx ↦ ?_⟩, fun z hz ↦ ?_⟩
  · obtain ⟨y, hy_feas, hy_eq, hy_min⟩ := hatt x hx
    refine ⟨y, by simpa [mem_cnFeasibleSet_iff, smulProgram] using hy_feas,
      by simp [smulProgram, hy_eq], fun y' hy' ↦ mul_le_mul_of_nonneg_left
        (hy_min y' (by simpa [mem_cnFeasibleSet_iff, smulProgram] using hy')) hα.le⟩
  · dsimp only [smulProgram]; rw [hexact z (by simpa [mem_cnFeasibleSet_iff, smulProgram] using hz)]
/-- The zero function on any convex set `S₁` is exact CN. -/
theorem IsExactCNOn.zero {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)} (hS₁ : Convex ℝ S₁) :
    IsExactCNOn S₁ 0 := by
  rw [isExactCNOn_def]
  let P0 : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin 0)) (Fin 1) Empty :=
    { obj := fun _ ↦ 0, eqCon := fun _ _ ↦ 0, ineqCon := fun j ↦ j.elim }
  refine ⟨0, 1, univ, P0, ?_⟩
  rw [isExactCNFormOn_def, isCNFormOn_def]
  exact ⟨⟨hS₁, convex_univ, inferInstance, convexOn_const 0 (convex_jointSet hS₁ convex_univ),
    fun _ ↦ convexOn_const 0 (convex_jointSet hS₁ convex_univ),
    fun x hx ↦ ⟨0, by simp [mem_cnFeasibleSet_iff, P0, hx], rfl, fun _ _ ↦ le_refl 0⟩⟩,
    fun _ _ ↦ rfl⟩
/-- Real scalar multiples of exact CN functions are exact CN for every `α : ℝ`. -/
theorem IsExactCNOn.smul {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsExactCNOn S₁ f) (α : ℝ) :
    IsExactCNOn S₁ (fun x ↦ α * f x) := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [show (fun x ↦ α * f x) = (fun x ↦ (-α) * (-f) x) by ext x; simp]
    exact hf.neg.smul_pos (neg_pos.mpr hα)
  · simpa [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) = 0 from rfl] using
      IsExactCNOn.zero (convex_domain_of_isExactCNOn hf)
  · exact hf.smul_pos hα
/-- Sums of exact CN functions are exact CN. -/
theorem IsExactCNOn.add {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsExactCNOn S₁ f₁) (hf₂ : IsExactCNOn S₁ f₂) :
    IsExactCNOn S₁ (fun x ↦ f₁ x + f₂ x) := by simpa using hf₁.pos_comb hf₂ zero_lt_one zero_lt_one
/-- Differences of exact CN functions are exact CN. -/
theorem IsExactCNOn.sub {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsExactCNOn S₁ f₁) (hf₂ : IsExactCNOn S₁ f₂) :
    IsExactCNOn S₁ (fun x ↦ f₁ x - f₂ x) := by simpa [sub_eq_add_neg] using hf₁.add hf₂.neg
/-- **Proposition 2.4 (exact CN, arbitrary linear combination)**: for all `α₁, α₂ : ℝ`, if
`f₁, f₂` are exact CN on `S₁`, then `fun x ↦ α₁ * f₁ x + α₂ * f₂ x` is exact CN on `S₁`. -/
theorem IsExactCNOn.linear_comb {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsExactCNOn S₁ f₁) (hf₂ : IsExactCNOn S₁ f₂)
    (α₁ α₂ : ℝ) : IsExactCNOn S₁ (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) :=
  (hf₁.smul α₁).add (hf₂.smul α₂)
end LinearCombinations

/-! ### 4. Product of Exact CN Functions (Proposition 2.5) -/

section Product

private noncomputable def mulProgram {ι κ₁ κ₂ ιCon₁ ιCon₂ : Type*}
    (P₁ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₁)) ιCon₁ Empty)
    (P₂ : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ₂)) ιCon₂ Empty) :
    NonlinearProgram (EuclideanSpace ℝ (ι ⊕ ((κ₁ ⊕ κ₂) ⊕ Fin 5)))
      ((ιCon₁ ⊕ ιCon₂) ⊕ Fin 5) Empty where
  obj w := (1 / 4 : ℝ) * w (Sum.inr (Sum.inr 2)) ^ 2 - w (Sum.inr (Sum.inr 4))
  eqCon
    | Sum.inl (Sum.inl i), w => P₁.eqCon i (pairEmb (fstProj w) (fstProj (fstProj (sndProj w))))
    | Sum.inl (Sum.inr j), w => P₂.eqCon j (pairEmb (fstProj w) (sndProj (fstProj (sndProj w))))
    | Sum.inr 0, w =>
      P₁.obj (pairEmb (fstProj w) (fstProj (fstProj (sndProj w)))) - w (Sum.inr (Sum.inr 0))
    | Sum.inr 1, w =>
      P₂.obj (pairEmb (fstProj w) (sndProj (fstProj (sndProj w)))) - w (Sum.inr (Sum.inr 1))
    | Sum.inr 2, w => w (Sum.inr (Sum.inr 0)) + w (Sum.inr (Sum.inr 1)) - w (Sum.inr (Sum.inr 2))
    | Sum.inr 3, w => w (Sum.inr (Sum.inr 0)) - w (Sum.inr (Sum.inr 1)) - w (Sum.inr (Sum.inr 3))
    | Sum.inr 4, w => (1 / 4 : ℝ) * w (Sum.inr (Sum.inr 3)) ^ 2 - w (Sum.inr (Sum.inr 4))
  ineqCon k := k.elim

/-- **Proposition 2.5**: if `f₁` and `f₂` are exact CN functions on `S₁`, then their product
`fun x ↦ f₁ x * f₂ x` is a weak uniform exact CN function on `S₁`. -/
theorem IsExactCNOn.mul {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsExactCNOn S₁ f₁) (hf₂ : IsExactCNOn S₁ f₂) :
    IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x * f₂ x) := by
  rw [isExactCNOn_def] at hf₁ hf₂
  rcases hf₁ with ⟨m₁, r₁, S₂₁, P₁, hex₁⟩; rcases hf₂ with ⟨m₂, r₂, S₂₂, P₂, hex₂⟩
  rw [isExactCNFormOn_def, isCNFormOn_def] at hex₁ hex₂
  rcases hex₁ with ⟨⟨hS₁, hS₂₁, _, hobj₁, heq₁, hatt₁⟩, hexact₁⟩
  rcases hex₂ with ⟨⟨_, hS₂₂, _, hobj₂, heq₂, hatt₂⟩, hexact₂⟩
  let S₂' := jointSet (jointSet S₂₁ S₂₂) (univ : Set (EuclideanSpace ℝ (Fin 5)))
  have hdom : Convex ℝ (jointSet S₁ S₂') :=
    convex_jointSet hS₁ (convex_jointSet (convex_jointSet hS₂₁ hS₂₂) convex_univ)
  let proj₁ := fun w : EuclideanSpace ℝ (ι ⊕ ((Fin m₁ ⊕ Fin m₂) ⊕ Fin 5)) ↦
    pairEmb (fstProj w) (fstProj (fstProj (sndProj w)))
  let proj₂ := fun w : EuclideanSpace ℝ (ι ⊕ ((Fin m₁ ⊕ Fin m₂) ⊕ Fin 5)) ↦
    pairEmb (fstProj w) (sndProj (fstProj (sndProj w)))
  have hj₁ : ∀ w ∈ jointSet S₁ S₂', proj₁ w ∈ jointSet S₁ S₂₁ := by
    intro w hw; rw [mem_jointSet_iff] at hw ⊢
    dsimp only [proj₁]; rw [fstProj_pairEmb, sndProj_pairEmb]
    exact ⟨hw.1, (mem_jointSet_iff.mp (mem_jointSet_iff.mp hw.2).1).1⟩
  have hj₂ : ∀ w ∈ jointSet S₁ S₂', proj₂ w ∈ jointSet S₁ S₂₂ := by
    intro w hw; rw [mem_jointSet_iff] at hw ⊢
    dsimp only [proj₂]; rw [fstProj_pairEmb, sndProj_pairEmb]
    exact ⟨hw.1, (mem_jointSet_iff.mp (mem_jointSet_iff.mp hw.2).1).2⟩
  have hobj_conv : ConvexOn ℝ (jointSet S₁ S₂') (mulProgram P₁ P₂).obj :=
    convexOn_coord_sq_sub_coord hdom (by norm_num) (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inr 4))
  have hobj_diff : Differentiable ℝ (mulProgram P₁ P₂).obj :=
    (((differentiable_coord (Sum.inr (Sum.inr 2))).pow 2).const_mul (1 / 4 : ℝ)).sub
      (differentiable_coord (Sum.inr (Sum.inr 4)))
  have hcomp₁ : ∀ {g : EuclideanSpace ℝ (ι ⊕ Fin m₁) → ℝ},
      ConvexOn ℝ (jointSet S₁ S₂₁) g → ConvexOn ℝ (jointSet S₁ S₂') (fun w ↦ g (proj₁ w)) :=
    convexOn_comp_linear (fun _ _ ↦ by dsimp only [proj₁]; simp)
      (fun _ _ ↦ by dsimp only [proj₁]; simp) hdom hj₁
  have hcomp₂ : ∀ {g : EuclideanSpace ℝ (ι ⊕ Fin m₂) → ℝ},
      ConvexOn ℝ (jointSet S₁ S₂₂) g → ConvexOn ℝ (jointSet S₁ S₂') (fun w ↦ g (proj₂ w)) :=
    convexOn_comp_linear (fun _ _ ↦ by dsimp only [proj₂]; simp)
      (fun _ _ ↦ by dsimp only [proj₂]; simp) hdom hj₂
  have hexact_val : ∀ w ∈ cnFeasibleSet (mulProgram P₁ P₂) S₁ S₂',
      f₁ (fstProj w) * f₂ (fstProj w) = (mulProgram P₁ P₂).obj w := by
    intro w hw; rw [mem_cnFeasibleSet_iff] at hw
    have h2 := mem_jointSet_iff.mp (mem_jointSet_iff.mp hw.2.1).1
    have hw₁ : proj₁ w ∈ cnFeasibleSet P₁ S₁ S₂₁ := by
      rw [mem_cnFeasibleSet_pairEmb]; exact ⟨hw.1, h2.1, fun i ↦ hw.2.2 (Sum.inl (Sum.inl i))⟩
    have hw₂ : proj₂ w ∈ cnFeasibleSet P₂ S₁ S₂₂ := by
      rw [mem_cnFeasibleSet_pairEmb]; exact ⟨hw.1, h2.2, fun j ↦ hw.2.2 (Sum.inl (Sum.inr j))⟩
    have hf₁_eq : f₁ (fstProj w) = P₁.obj (proj₁ w) := by simpa [proj₁] using hexact₁ _ hw₁
    have hf₂_eq : f₂ (fstProj w) = P₂.obj (proj₂ w) := by simpa [proj₂] using hexact₂ _ hw₂
    have hc0 := hw.2.2 (Sum.inr 0); have hc1 := hw.2.2 (Sum.inr 1)
    have hc2 := hw.2.2 (Sum.inr 2); have hc3 := hw.2.2 (Sum.inr 3)
    have hc4 := hw.2.2 (Sum.inr 4); dsimp only [mulProgram] at hc0 hc1 hc2 hc3 hc4 ⊢
    have hz1 : w (Sum.inr (Sum.inr 0)) = P₁.obj (proj₁ w) := by linarith
    have hz2 : w (Sum.inr (Sum.inr 1)) = P₂.obj (proj₂ w) := by linarith
    have hw1 : w (Sum.inr (Sum.inr 2)) = P₁.obj (proj₁ w) + P₂.obj (proj₂ w) := by linarith
    have hw2 : w (Sum.inr (Sum.inr 3)) = P₁.obj (proj₁ w) - P₂.obj (proj₂ w) := by linarith
    have hz3 : w (Sum.inr (Sum.inr 4)) =
        (1 / 4 : ℝ) * (P₁.obj (proj₁ w) - P₂.obj (proj₂ w)) ^ 2 := by rw [← hw2]; linarith
    rw [hf₁_eq, hf₂_eq, hw1, hz3]; ring
  have hex_form : IsExactCNFormOn (mulProgram P₁ P₂) S₁ S₂' (fun x ↦ f₁ x * f₂ x) := by
    rw [isExactCNFormOn_def, isCNFormOn_def]
    refine ⟨⟨hS₁, convex_jointSet (convex_jointSet hS₂₁ hS₂₂) convex_univ, inferInstance,
      hobj_conv, fun i ↦ ?_, fun x hx ↦ ?_⟩, hexact_val⟩
    · rcases i with (i | j) | k
      · exact hcomp₁ (heq₁ i)
      · exact hcomp₂ (heq₂ j)
      · fin_cases k <;> dsimp only [mulProgram]
        · exact convexOn_sub_linear_fn (hcomp₁ hobj₁) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · exact convexOn_sub_linear_fn (hcomp₂ hobj₂) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · simpa using convexOn_coord_pm_sub hdom 1
            (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 2))
        · simpa [sub_eq_add_neg] using convexOn_coord_pm_sub hdom (-1)
            (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 3))
        · exact convexOn_coord_sq_sub_coord hdom (by norm_num)
            (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 4))
    · obtain ⟨y₁, hy₁_feas, hy₁_eq, _⟩ := hatt₁ x hx
      obtain ⟨y₂, hy₂_feas, hy₂_eq, _⟩ := hatt₂ x hx
      rw [mem_cnFeasibleSet_pairEmb] at hy₁_feas hy₂_feas
      let aux : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2
        ![f₁ x, f₂ x, f₁ x + f₂ x, f₁ x - f₂ x, (1 / 4 : ℝ) * (f₁ x - f₂ x) ^ 2]
      let yNew : EuclideanSpace ℝ ((Fin m₁ ⊕ Fin m₂) ⊕ Fin 5) := pairEmb (pairEmb y₁ y₂) aux
      refine ⟨yNew, ?_, ?_, fun y' hy' ↦ ?_⟩
      · rw [mem_cnFeasibleSet_pairEmb]
        refine ⟨hx, mem_jointSet_pairEmb.mpr
          ⟨mem_jointSet_pairEmb.mpr ⟨hy₁_feas.2.1, hy₂_feas.2.1⟩, mem_univ _⟩, fun i ↦ ?_⟩
        rcases i with (i | j) | k
        · simpa [mulProgram, yNew] using hy₁_feas.2.2 i
        · simpa [mulProgram, yNew] using hy₂_feas.2.2 j
        · fin_cases k <;> simp [mulProgram, yNew, aux, hy₁_eq, hy₂_eq]
      · simp only [mulProgram, yNew, aux, pairEmb_apply_inr, Matrix.cons_val]; ring
      · have hval := hexact_val (pairEmb x y') hy'
        rw [fstProj_pairEmb] at hval; exact le_of_eq hval
  rw [isWeakUniformExactCNOn_def]
  exact ⟨_, _, _, _, isExactCNFormOn_of_equiv _ _ hex_form,
    (transport_convex_on_finiteForm (Eq.mp (isExactCNFormOn_def _ _ _ _) hex_form).1).1
      (isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv fun z _ ↦ hobj_diff z)⟩

/-- **Proposition 2.5 (weak uniform exact CN)**: product of weak uniform exact CN functions. -/
theorem IsWeakUniformExactCNOn.mul {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsWeakUniformExactCNOn S₁ f₁)
    (hf₂ : IsWeakUniformExactCNOn S₁ f₂) : IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x * f₂ x) :=
  hf₁.isExactCNOn.mul hf₂.isExactCNOn

/-- **Proposition 2.5 (strong uniform exact CN)**: product of strong uniform exact CN functions. -/
theorem IsStrongUniformExactCNOn.mul {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsStrongUniformExactCNOn S₁ f₁)
    (hf₂ : IsStrongUniformExactCNOn S₁ f₂) : IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x * f₂ x) :=
  hf₁.isWeakUniformExactCNOn.mul hf₂.isWeakUniformExactCNOn

/-- **Proposition 2.5 (uniform exact CN)**: product of uniform exact CN functions. -/
theorem IsUniformExactCNOn.mul {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsUniformExactCNOn S₁ f₁)
    (hf₂ : IsUniformExactCNOn S₁ f₂) : IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x * f₂ x) :=
  hf₁.isStrongUniformExactCNOn.mul hf₂.isStrongUniformExactCNOn

end Product

/-! ### 5. Reciprocal and Quotient of Exact CN Functions (Proposition 2.6) -/
section Quotient
private noncomputable def invProgram {ι κ ιCon : Type*}
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty) :
    NonlinearProgram (EuclideanSpace ℝ (ι ⊕ (κ ⊕ Fin 7))) (ιCon ⊕ Fin 7) Empty where
  obj w := w (Sum.inr (Sum.inr 5)) - w (Sum.inr (Sum.inr 6))
  eqCon
    | Sum.inl i, w => P.eqCon i (pairEmb (fstProj w) (fstProj (sndProj w)))
    | Sum.inr 0, w => P.obj (pairEmb (fstProj w) (fstProj (sndProj w))) - w (Sum.inr (Sum.inr 0))
    | Sum.inr 1, w => w (Sum.inr (Sum.inr 0)) ^ 2 - w (Sum.inr (Sum.inr 1))
    | Sum.inr 2, w => (w (Sum.inr (Sum.inr 2)))⁻¹ - w (Sum.inr (Sum.inr 1))
    | Sum.inr 3, w => w (Sum.inr (Sum.inr 0)) + w (Sum.inr (Sum.inr 2)) - w (Sum.inr (Sum.inr 3))
    | Sum.inr 4, w => w (Sum.inr (Sum.inr 0)) - w (Sum.inr (Sum.inr 2)) - w (Sum.inr (Sum.inr 4))
    | Sum.inr 5, w => (1 / 4 : ℝ) * w (Sum.inr (Sum.inr 3)) ^ 2 - w (Sum.inr (Sum.inr 5))
    | Sum.inr 6, w => (1 / 4 : ℝ) * w (Sum.inr (Sum.inr 4)) ^ 2 - w (Sum.inr (Sum.inr 6))
  ineqCon j := j.elim
/-- **Proposition 2.6 (reciprocal)**: if `f` is exact CN on `S₁` and `f x ≠ 0` on `S₁`, then
`fun x ↦ (f x)⁻¹` is weak uniform exact CN on `S₁`. -/
theorem IsExactCNOn.inv {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsExactCNOn S₁ f) (hne : ∀ x ∈ S₁, f x ≠ 0) :
    IsWeakUniformExactCNOn S₁ (fun x ↦ (f x)⁻¹) := by
  rw [isExactCNOn_def] at hf; rcases hf with ⟨m, r, S₂, P, hex⟩
  rw [isExactCNFormOn_def, isCNFormOn_def] at hex
  rcases hex with ⟨⟨hS₁, hS₂, _, hobj, heq, hatt⟩, hexact⟩
  let Spos : Set (EuclideanSpace ℝ (Fin 7)) := {a | 0 < a 2}
  have hSpos : Convex ℝ Spos := fun a₁ ha₁ a₂ ha₂ t₁ t₂ ht₁ ht₂ ht12 ↦ by
    dsimp only [Spos, Set.mem_ofPred_eq] at ha₁ ha₂ ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
    · simp only [zero_add] at ht12; subst ht12; simpa using ha₂
    · linarith [mul_pos ht₁' ha₁, mul_nonneg ht₂ ha₂.le]
  let S₂' := jointSet S₂ Spos
  have hdom : Convex ℝ (jointSet S₁ S₂') := convex_jointSet hS₁ (convex_jointSet hS₂ hSpos)
  let projOld := fun w : EuclideanSpace ℝ (ι ⊕ (Fin m ⊕ Fin 7)) ↦
    pairEmb (fstProj w) (fstProj (sndProj w))
  have hjOld : ∀ w ∈ jointSet S₁ S₂', projOld w ∈ jointSet S₁ S₂ := by
    intro w hw; rw [mem_jointSet_iff] at hw ⊢
    dsimp only [projOld]; rw [fstProj_pairEmb, sndProj_pairEmb]
    exact ⟨hw.1, (mem_jointSet_iff.mp hw.2).1⟩
  have hcomp : ∀ {g : EuclideanSpace ℝ (ι ⊕ Fin m) → ℝ},
      ConvexOn ℝ (jointSet S₁ S₂) g → ConvexOn ℝ (jointSet S₁ S₂') (fun w ↦ g (projOld w)) :=
    convexOn_comp_linear (fun _ _ ↦ by dsimp only [projOld]; simp)
      (fun _ _ ↦ by dsimp only [projOld]; simp) hdom hjOld
  have hobj_conv : ConvexOn ℝ (jointSet S₁ S₂') (invProgram P).obj :=
    convexOn_linear_fn hdom
      (fun _ _ ↦ by dsimp only [invProgram]; simp only [PiLp.add_apply]; ring)
      (fun _ _ ↦ by dsimp only [invProgram]; simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  have hobj_diff : Differentiable ℝ (invProgram P).obj :=
    (differentiable_coord (Sum.inr (Sum.inr 5))).sub (differentiable_coord (Sum.inr (Sum.inr 6)))
  have hexact_val : ∀ w ∈ cnFeasibleSet (invProgram P) S₁ S₂',
      (f (fstProj w))⁻¹ = (invProgram P).obj w := by
    intro w hw; rw [mem_cnFeasibleSet_iff] at hw
    have hwOld : projOld w ∈ cnFeasibleSet P S₁ S₂ := by
      rw [mem_cnFeasibleSet_pairEmb]
      exact ⟨hw.1, (mem_jointSet_iff.mp hw.2.1).1, fun i ↦ hw.2.2 (Sum.inl i)⟩
    have hf_eq : f (fstProj w) = P.obj (projOld w) := by simpa [projOld] using hexact _ hwOld
    have hc0 := hw.2.2 (Sum.inr 0); have hc1 := hw.2.2 (Sum.inr 1); have hc2 := hw.2.2 (Sum.inr 2)
    have hc3 := hw.2.2 (Sum.inr 3); have hc4 := hw.2.2 (Sum.inr 4); have hc5 := hw.2.2 (Sum.inr 5)
    have hc6 := hw.2.2 (Sum.inr 6); dsimp only [invProgram] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 ⊢
    have hu : w (Sum.inr (Sum.inr 0)) = f (fstProj w) := by linarith
    have hv : w (Sum.inr (Sum.inr 1)) = f (fstProj w) ^ 2 := by rw [← hu]; linarith
    have hinv : (w (Sum.inr (Sum.inr 2)))⁻¹ = f (fstProj w) ^ 2 := by linarith
    have hs_eq : w (Sum.inr (Sum.inr 2)) = (f (fstProj w) ^ 2)⁻¹ := by rw [← hinv, inv_inv]
    have hf_ne : f (fstProj w) ≠ 0 := hne (fstProj w) hw.1
    rw [show w (Sum.inr (Sum.inr 5)) = (1 / 4 : ℝ) * w (Sum.inr (Sum.inr 3)) ^ 2 by linarith,
      show w (Sum.inr (Sum.inr 6)) = (1 / 4 : ℝ) * w (Sum.inr (Sum.inr 4)) ^ 2 by linarith,
      show w (Sum.inr (Sum.inr 3)) = w (Sum.inr (Sum.inr 0)) + w (Sum.inr (Sum.inr 2)) by linarith,
      show w (Sum.inr (Sum.inr 4)) = w (Sum.inr (Sum.inr 0)) - w (Sum.inr (Sum.inr 2)) by linarith,
      hu, hs_eq]; field_simp [hf_ne]; ring
  have hex_form : IsExactCNFormOn (invProgram P) S₁ S₂' (fun x ↦ (f x)⁻¹) := by
    rw [isExactCNFormOn_def, isCNFormOn_def]
    refine ⟨⟨hS₁, convex_jointSet hS₂ hSpos, inferInstance, hobj_conv, fun i ↦ ?_, fun x hx ↦ ?_⟩,
      hexact_val⟩
    · rcases i with i₀ | k
      · exact hcomp (heq i₀)
      · fin_cases k <;> dsimp only [invProgram]
        · exact convexOn_sub_linear_fn (hcomp hobj) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · simpa using convexOn_coord_sq_sub_coord hdom zero_le_one
            (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1))
        · refine convexOn_sub_linear_fn ⟨hdom, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          have hs₁ : 0 < w₁ (Sum.inr (Sum.inr 2)) := by
            have h := (mem_jointSet_iff.mp (mem_jointSet_iff.mp hw₁).2).2
            dsimp only [Spos, Set.mem_ofPred_eq] at h
            rw [sndProj_apply, sndProj_apply] at h; exact h
          have hs₂ : 0 < w₂ (Sum.inr (Sum.inr 2)) := by
            have h := (mem_jointSet_iff.mp (mem_jointSet_iff.mp hw₂).2).2
            dsimp only [Spos, Set.mem_ofPred_eq] at h
            rw [sndProj_apply, sndProj_apply] at h; exact h
          simpa [smul_eq_mul] using convexOn_inv_Ioi.2
            (show w₁ (Sum.inr (Sum.inr 2)) ∈ Ioi 0 from hs₁)
            (show w₂ (Sum.inr (Sum.inr 2)) ∈ Ioi 0 from hs₂) ha hb hab
        · simpa using convexOn_coord_pm_sub hdom 1
            (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inr 3))
        · simpa [sub_eq_add_neg] using convexOn_coord_pm_sub hdom (-1)
            (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inr 4))
        · exact convexOn_coord_sq_sub_coord hdom (by norm_num)
            (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 5))
        · exact convexOn_coord_sq_sub_coord hdom (by norm_num)
            (Sum.inr (Sum.inr 4)) (Sum.inr (Sum.inr 6))
    · obtain ⟨y, hy_feas, hy_eq, _⟩ := hatt x hx
      rw [mem_cnFeasibleSet_pairEmb] at hy_feas
      have hfx_ne : f x ≠ 0 := hne x hx
      let s₀ : ℝ := (f x ^ 2)⁻¹
      let aux : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![f x, f x ^ 2, s₀,
        f x + s₀, f x - s₀, (1 / 4 : ℝ) * (f x + s₀) ^ 2, (1 / 4 : ℝ) * (f x - s₀) ^ 2]
      refine ⟨pairEmb y aux, ?_, ?_, fun y' hy' ↦ ?_⟩
      · rw [mem_cnFeasibleSet_pairEmb]
        refine ⟨hx, mem_jointSet_pairEmb.mpr ⟨hy_feas.2.1,
          by change 0 < aux 2; simpa [aux, s₀] using inv_pos.mpr (sq_pos_of_ne_zero hfx_ne)⟩,
          fun i ↦ ?_⟩
        rcases i with i₀ | k
        · simpa [invProgram] using hy_feas.2.2 i₀
        · fin_cases k <;> simp [invProgram, aux, hy_eq, s₀]
      · simp only [invProgram, aux, pairEmb_apply_inr, Matrix.cons_val, s₀]
        field_simp [hfx_ne]; ring
      · have hval := hexact_val (pairEmb x y') hy'
        rw [fstProj_pairEmb] at hval; exact le_of_eq hval
  rw [isWeakUniformExactCNOn_def]
  exact ⟨_, _, _, _, isExactCNFormOn_of_equiv _ _ hex_form,
    (transport_convex_on_finiteForm (Eq.mp (isExactCNFormOn_def _ _ _ _) hex_form).1).1
      (isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv fun z _ ↦ hobj_diff z)⟩
/-- **Proposition 2.6**: quotient `f₁ / f₂` of exact CN functions with `∀ x ∈ S₁, f₂ x ≠ 0`. -/
theorem IsExactCNOn.div {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsExactCNOn S₁ f₁) (hf₂ : IsExactCNOn S₁ f₂)
    (hne : ∀ x ∈ S₁, f₂ x ≠ 0) : IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x / f₂ x) := by
  simpa only [div_eq_mul_inv] using hf₁.mul (hf₂.inv hne).isExactCNOn
/-- **Proposition 2.6 (weak uniform exact CN)**: quotient of weak uniform exact CN functions. -/
theorem IsWeakUniformExactCNOn.div {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsWeakUniformExactCNOn S₁ f₁)
    (hf₂ : IsWeakUniformExactCNOn S₁ f₂) (hne : ∀ x ∈ S₁, f₂ x ≠ 0) :
    IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x / f₂ x) := hf₁.isExactCNOn.div hf₂.isExactCNOn hne
/-- **Proposition 2.6 (strong uniform exact CN)**: quotient of strong uniform exact CN functions. -/
theorem IsStrongUniformExactCNOn.div {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsStrongUniformExactCNOn S₁ f₁)
    (hf₂ : IsStrongUniformExactCNOn S₁ f₂) (hne : ∀ x ∈ S₁, f₂ x ≠ 0) :
    IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x / f₂ x) := hf₁.isWeakUniformExactCNOn.div
  hf₂.isWeakUniformExactCNOn hne
/-- **Proposition 2.6 (uniform exact CN)**: quotient of uniform exact CN functions. -/
theorem IsUniformExactCNOn.div {ι : Type*} [Fintype ι] {S₁ : Set (EuclideanSpace ℝ ι)}
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁ : IsUniformExactCNOn S₁ f₁)
    (hf₂ : IsUniformExactCNOn S₁ f₂) (hne : ∀ x ∈ S₁, f₂ x ≠ 0) :
    IsWeakUniformExactCNOn S₁ (fun x ↦ f₁ x / f₂ x) := hf₁.isStrongUniformExactCNOn.div
  hf₂.isStrongUniformExactCNOn hne
end Quotient

/-! ### 6. Monotone Convex Outer Composition (Proposition 2.7) -/

section Composition

private def compProgram {E ιCon : Type*} (φ : ℝ → ℝ)
    (P : NonlinearProgram E ιCon Empty) : NonlinearProgram E ιCon Empty where
  obj z := φ (P.obj z); eqCon := P.eqCon; ineqCon := P.ineqCon

private lemma compProgram_isCNFormOn {ι κ ιCon : Type*}
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) :
    IsCNFormOn (compProgram φ P) S₁ S₂ (φ ∘ f) := by
  rw [isCNFormOn_def] at hcn ⊢
  rcases hcn with ⟨hS₁, hS₂, hneCon, hobj, heq, hatt⟩
  refine ⟨hS₁, hS₂, hneCon, ⟨hobj.1, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
    (hφ_mono (hobj.2 hz₁ hz₂ ha hb hab)).trans (hφ_conv.2 (mem_univ _) (mem_univ _) ha hb hab)⟩,
    heq, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_feas, hy_eq, hy_min⟩ := hatt x hx
  refine ⟨y, by simpa [mem_cnFeasibleSet_iff, compProgram] using hy_feas,
    by simp [compProgram, hy_eq], fun y' hy' ↦ ?_⟩
  exact hφ_mono (hy_min y' (by simpa [mem_cnFeasibleSet_iff, compProgram] using hy'))

private lemma compProgram_isExactCNFormOn {ι κ ιCon : Type*}
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hex : IsExactCNFormOn P S₁ S₂ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) :
    IsExactCNFormOn (compProgram φ P) S₁ S₂ (φ ∘ f) := by
  rw [isExactCNFormOn_def] at hex ⊢
  refine ⟨compProgram_isCNFormOn hex.1 hφ_conv hφ_mono, fun z hz ↦ ?_⟩
  simp only [Function.comp_apply, compProgram,
    hex.2 z (by simpa [mem_cnFeasibleSet_iff, compProgram] using hz)]

private def compEpiProgram {ι κ ιCon : Type*} (φ : ℝ → ℝ)
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty) :
    NonlinearProgram (EuclideanSpace ℝ (ι ⊕ (κ ⊕ Fin 1))) (ιCon ⊕ Fin 1) Empty where
  obj w := w (Sum.inr (Sum.inr 0))
  eqCon
    | Sum.inl i, w => P.eqCon i (pairEmb (fstProj w) (fstProj (sndProj w)))
    | Sum.inr _, w => φ (P.obj (pairEmb (fstProj w) (fstProj (sndProj w)))) -
        w (Sum.inr (Sum.inr 0))
  ineqCon j := j.elim

private lemma compEpiProgram_isCNFormOn {ι κ ιCon : Type*} [Fintype ι] [Fintype κ]
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) :
    IsCNFormOn (compEpiProgram φ P) S₁ (jointSet S₂ univ) (φ ∘ f) ∧
    IsWeakUniformConvexOn (jointSet S₁ (jointSet S₂ univ)) (compEpiProgram φ P).obj := by
  have hcn' := hcn; rw [isCNFormOn_def] at hcn'
  rcases hcn' with ⟨hS₁, hS₂, _, hobj, heq, hatt⟩
  let S₂' : Set (EuclideanSpace ℝ (κ ⊕ Fin 1)) := jointSet S₂ univ
  have hS₂' : Convex ℝ S₂' := convex_jointSet hS₂ convex_univ
  have hdom : Convex ℝ (jointSet S₁ S₂') := convex_jointSet hS₁ hS₂'
  let projOld : EuclideanSpace ℝ (ι ⊕ (κ ⊕ Fin 1)) → EuclideanSpace ℝ (ι ⊕ κ) :=
    fun w ↦ pairEmb (fstProj w) (fstProj (sndProj w))
  have hp_add : ∀ w₁ w₂, projOld (w₁ + w₂) = projOld w₁ + projOld w₂ :=
    fun _ _ ↦ by dsimp only [projOld]; simp
  have hp_smul : ∀ (a : ℝ) w, projOld (a • w) = a • projOld w :=
    fun _ _ ↦ by dsimp only [projOld]; simp
  have hj : ∀ w ∈ jointSet S₁ S₂', projOld w ∈ jointSet S₁ S₂ := fun w hw ↦ by
    rw [mem_jointSet_iff] at hw ⊢; dsimp only [projOld]
    rw [fstProj_pairEmb, sndProj_pairEmb]; exact ⟨hw.1, (mem_jointSet_iff.mp hw.2).1⟩
  have hobj_conv : ConvexOn ℝ (jointSet S₁ S₂') (compEpiProgram φ P).obj :=
    convexOn_linear_fn hdom (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hobj_weak : IsWeakUniformConvexOn (jointSet S₁ S₂') (compEpiProgram φ P).obj :=
    isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv
      fun w _ ↦ (differentiable_coord (Sum.inr (Sum.inr 0))) w
  refine ⟨?_, hobj_weak⟩
  rw [isCNFormOn_def]
  refine ⟨hS₁, hS₂', ⟨Sum.inr 0⟩, hobj_conv, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rcases i with i₀ | _
    · exact convexOn_comp_linear hp_add hp_smul hdom hj (heq i₀)
    · have hc : ConvexOn ℝ (jointSet S₁ S₂') (fun w ↦ φ (P.obj (projOld w))) :=
        ⟨hdom, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
          change φ (P.obj (projOld (a • w₁ + b • w₂))) ≤
            a * φ (P.obj (projOld w₁)) + b * φ (P.obj (projOld w₂))
          rw [hp_add, hp_smul, hp_smul]
          have h1 := hφ_mono (hobj.2 (hj w₁ hw₁) (hj w₂ hw₂) ha hb hab)
          have h2 := hφ_conv.2 (mem_univ (P.obj (projOld w₁))) (mem_univ (P.obj (projOld w₂)))
            ha hb hab
          simp only [smul_eq_mul] at h1 h2; exact h1.trans h2⟩
      exact convexOn_sub_linear_fn hc (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · obtain ⟨y, hy_feas, hy_eq, hy_min⟩ := hatt x hx
    rw [mem_cnFeasibleSet_pairEmb] at hy_feas
    let yNew : EuclideanSpace ℝ (κ ⊕ Fin 1) := pairEmb y (WithLp.toLp 2 ![φ (f x)])
    have hp : projOld (pairEmb x yNew) = pairEmb x y := by
      ext s; rcases s with i | j <;> simp [projOld, yNew]
    refine ⟨yNew, ?_, ?_, fun y' hy' ↦ ?_⟩
    · rw [mem_cnFeasibleSet_pairEmb]
      refine ⟨hx, mem_jointSet_pairEmb.mpr ⟨hy_feas.2.1, mem_univ _⟩, fun i ↦ ?_⟩
      rcases i with i₀ | _
      · change P.eqCon i₀ (projOld (pairEmb x yNew)) = 0; rw [hp]; exact hy_feas.2.2 i₀
      · change φ (P.obj (projOld (pairEmb x yNew))) -
          (pairEmb x yNew) (Sum.inr (Sum.inr 0)) = 0
        rw [hp]; simp [yNew, hy_eq]
    · simp [compEpiProgram, yNew]
    · rw [mem_cnFeasibleSet_pairEmb] at hy'
      have hp' : projOld (pairEmb x y') = pairEmb x (fstProj y') := by
        ext s; rcases s with i | j <;> simp [projOld]
      have hcon : φ (P.obj (projOld (pairEmb x y'))) - (pairEmb x y') (Sum.inr (Sum.inr 0)) = 0 :=
        hy'.2.2 (Sum.inr 0)
      rw [hp'] at hcon
      have hy'_old : pairEmb x (fstProj y') ∈ cnFeasibleSet P S₁ S₂ := by
        rw [mem_cnFeasibleSet_pairEmb]; refine ⟨hx, (mem_jointSet_iff.mp hy'.2.1).1, fun i₀ ↦ ?_⟩
        have hc : P.eqCon i₀ (projOld (pairEmb x y')) = 0 := hy'.2.2 (Sum.inl i₀)
        rwa [hp'] at hc
      have hle : φ (f x) ≤ φ (P.obj (pairEmb x (fstProj y'))) :=
        hφ_mono (hy_min (fstProj y') hy'_old)
      change (φ ∘ f) x ≤ (pairEmb x y') (Sum.inr (Sum.inr 0))
      dsimp only [Function.comp_apply]; linarith
private lemma scalar_convex_tangent_le {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ)
    (hφ_diff : Differentiable ℝ φ) (t s : ℝ) : deriv φ t * (s - t) ≤ φ s - φ t := by
  have h := (strongConvexOn_zero.mpr hφ_conv).add_add_le_of_hasFDerivWithinAt
    (mem_univ t) (mem_univ s) (hφ_diff t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  simp only [zero_div, zero_mul, add_zero, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul] at h; linarith
private lemma comp_isStrongUniformConvexOn {γ : Type*} [Fintype γ]
    {S : Set (EuclideanSpace ℝ γ)} {g : EuclideanSpace ℝ γ → ℝ} (hg : IsStrongUniformConvexOn S g)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_diff : Differentiable ℝ φ)
    (hφ_pos : ∀ t : ℝ, 0 < deriv φ t) : IsStrongUniformConvexOn S (φ ∘ g) := by
  rw [isStrongUniformConvexOn_def] at hg ⊢; rcases hg with ⟨B, hB⟩
  rw [isStrongUniformConvexWithOn_def] at hB; rcases hB with ⟨hS, hdiff, hPD, hbound⟩
  refine ⟨fun z ↦ deriv φ (g z) • B z, ?_⟩; rw [isStrongUniformConvexWithOn_def]
  refine ⟨hS, fun z hz ↦ (hφ_diff (g z)).comp z (hdiff z hz), fun z hz ↦ ?_,
    fun z hz d hzd ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
      have hij : B z j i = B z i j := by simpa using (hPD z hz).isHermitian.apply i j
      exact congr_arg (deriv φ (g z) * ·) hij
    · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
      exact mul_pos (hφ_pos (g z)) ((hPD z hz).dotProduct_mulVec_pos hv)
  · have htan := scalar_convex_tangent_le hφ_conv hφ_diff (g z) (g (z + d))
    have hb0 := hbound z hz d hzd; rw [inner_gradient_left (f := g) (x := z) (y := d)] at hb0
    have hb' := mul_le_mul_of_nonneg_left hb0 (hφ_pos (g z)).le
    let fg : EuclideanSpace ℝ γ → ℝ := φ ∘ g
    have hfg_grad : ⟪∇ fg z, d⟫_ℝ = (fderiv ℝ fg z) d := inner_gradient_left
    have hfderiv : fderiv ℝ fg z = deriv φ (g z) • fderiv ℝ g z :=
      ((hφ_diff (g z)).hasDerivAt.comp_hasFDerivAt z (hdiff z hz).hasFDerivAt).fderiv
    change ⟪∇ fg z, d⟫_ℝ + _ ≤ _
    rw [hfg_grad, hfderiv]; simp only [Function.comp_apply, smul_apply, smul_eq_mul,
      Matrix.smul_mulVec, dotProduct_smul]; nlinarith
private lemma comp_isUniformConvexOn {γ : Type*} [Fintype γ]
    {S : Set (EuclideanSpace ℝ γ)} {g : EuclideanSpace ℝ γ → ℝ} (hg : IsUniformConvexOn S g)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_diff : Differentiable ℝ φ)
    {c : ℝ} (hc : 0 < c) (hφ_ge : ∀ t : ℝ, c ≤ deriv φ t) : IsUniformConvexOn S (φ ∘ g) := by
  rw [isUniformConvexOn_def] at hg ⊢; rcases hg with ⟨hS, hdiff, ρ, hρ, hbound⟩
  refine ⟨hS, fun z hz ↦ (hφ_diff (g z)).comp z (hdiff z hz), c * ρ, mul_pos hc hρ,
    fun z hz d hzd ↦ ?_⟩
  have hge := hφ_ge (g z); have hdn : 0 ≤ deriv φ (g z) := le_trans hc.le hge
  have htan := scalar_convex_tangent_le hφ_conv hφ_diff (g z) (g (z + d))
  have hb0 := hbound z hz d hzd
  rw [inner_gradient_left (f := g) (x := z) (y := d)] at hb0
  have hb := mul_le_mul_of_nonneg_left hb0 hdn
  let fg : EuclideanSpace ℝ γ → ℝ := φ ∘ g
  have hfg_grad : ⟪∇ fg z, d⟫_ℝ = (fderiv ℝ fg z) d := inner_gradient_left
  have hfderiv : fderiv ℝ fg z = deriv φ (g z) • fderiv ℝ g z :=
    ((hφ_diff (g z)).hasDerivAt.comp_hasFDerivAt z (hdiff z hz).hasFDerivAt).fderiv
  change ⟪∇ fg z, d⟫_ℝ + _ ≤ _
  rw [hfg_grad, hfderiv]
  simp only [Function.comp_apply, smul_apply, smul_eq_mul]
  have hquad : ((c * ρ) / 2) * ‖d‖ ^ 2 ≤ deriv φ (g z) * ((ρ / 2) * ‖d‖ ^ 2) := by
    calc ((c * ρ) / 2) * ‖d‖ ^ 2 = c * ((ρ / 2) * ‖d‖ ^ 2) := by ring
      _ ≤ deriv φ (g z) * ((ρ / 2) * ‖d‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hge (mul_nonneg (by positivity) (sq_nonneg _))
  nlinarith
/-- **Proposition 2.7 (CN)**: `φ ∘ f` is CN when `φ` is monotone increasing and convex. -/
theorem IsCNOn.comp_convexOn_monotone {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsCNOn S₁ f) {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) : IsCNOn S₁ (φ ∘ f) := by
  rw [isCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hcn⟩
  exact ⟨m, r, S₂, compProgram φ P, compProgram_isCNFormOn hcn hφ_conv hφ_mono⟩
/-- **Proposition 2.7 (exact CN)**: `φ ∘ f` is exact CN when `φ` is monotone and convex. -/
theorem IsExactCNOn.comp_convexOn_monotone {ι : Type*} {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsExactCNOn S₁ f) {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) : IsExactCNOn S₁ (φ ∘ f) := by
  rw [isExactCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hex⟩
  exact ⟨m, r, S₂, compProgram φ P, compProgram_isExactCNFormOn hex hφ_conv hφ_mono⟩
/-- **Proposition 2.7 (weak uniform CN)**: `φ ∘ f` is weak uniform CN for every monotone
increasing convex `φ : ℝ → ℝ` (constructed via an auxiliary scalar epigraph variable `t`). -/
theorem IsWeakUniformCNOn.comp_convexOn_monotone {ι : Type*} [Fintype ι]
    {S₁ : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsWeakUniformCNOn S₁ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) :
    IsWeakUniformCNOn S₁ (φ ∘ f) := by
  rw [isWeakUniformCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hw⟩
  rw [isWeakUniformCNFormOn_def] at hw
  obtain ⟨hcn', hobj'⟩ := compEpiProgram_isCNFormOn hw.1 hφ_conv hφ_mono
  exact ⟨_, _, _, _, by
    rw [isWeakUniformCNFormOn_def]
    exact ⟨isCNFormOn_of_equiv _ _ hcn',
      (transport_convex_on_finiteForm hcn').1 hobj'⟩⟩
/-- **Proposition 2.7 (weak uniform exact CN)**: `φ ∘ f` is weak uniform exact CN for every
monotone increasing convex `φ : ℝ → ℝ`. -/
theorem IsWeakUniformExactCNOn.comp_convexOn_monotone {ι : Type*} [Fintype ι]
    {S₁ : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsWeakUniformExactCNOn S₁ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) :
    IsWeakUniformExactCNOn S₁ (φ ∘ f) := by
  rw [isWeakUniformExactCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hex, _⟩
  have hex' := hex; rw [isExactCNFormOn_def] at hex'
  obtain ⟨hcn', hobj'⟩ := compEpiProgram_isCNFormOn hex'.1 hφ_conv hφ_mono
  have hexEpi : IsExactCNFormOn (compEpiProgram φ P) S₁ (jointSet S₂ univ) (φ ∘ f) := by
    rw [isExactCNFormOn_def]; refine ⟨hcn', fun w hw ↦ ?_⟩
    rw [mem_cnFeasibleSet_iff] at hw
    have hwOld : pairEmb (fstProj w) (fstProj (sndProj w)) ∈ cnFeasibleSet P S₁ S₂ := by
      rw [mem_cnFeasibleSet_pairEmb]
      exact ⟨hw.1, (mem_jointSet_iff.mp hw.2.1).1, fun i ↦ hw.2.2 (Sum.inl i)⟩
    have hf_eq := hex'.2 _ hwOld; rw [fstProj_pairEmb] at hf_eq
    have hcon : φ (P.obj (pairEmb (fstProj w) (fstProj (sndProj w)))) - w (Sum.inr (Sum.inr 0)) =
        0 := hw.2.2 (Sum.inr 0)
    change (φ ∘ f) (fstProj w) = w (Sum.inr (Sum.inr 0))
    simp only [Function.comp_apply, hf_eq]; linarith
  exact ⟨_, _, _, _, isExactCNFormOn_of_equiv _ _ hexEpi,
    (transport_convex_on_finiteForm hcn').1 hobj'⟩
/-- **Proposition 2.7 (strong uniform CN)**: `φ ∘ f` is strong uniform CN when `0 < deriv φ t`. -/
theorem IsStrongUniformCNOn.comp_convexOn_deriv_pos {ι : Type*} [Fintype ι]
    {S₁ : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsStrongUniformCNOn S₁ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_diff : Differentiable ℝ φ)
    (hφ_pos : ∀ t : ℝ, 0 < deriv φ t) : IsStrongUniformCNOn S₁ (φ ∘ f) := by
  rw [isStrongUniformCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hs⟩
  rw [isStrongUniformCNFormOn_def] at hs
  have hm : Monotone φ := monotone_of_deriv_nonneg hφ_diff fun t ↦ (hφ_pos t).le
  exact ⟨m, r, S₂, compProgram φ P, by rw [isStrongUniformCNFormOn_def]; exact
    ⟨compProgram_isCNFormOn hs.1 hφ_conv hm,
      comp_isStrongUniformConvexOn hs.2 hφ_conv hφ_diff hφ_pos⟩⟩
/-- **Proposition 2.7 (strong uniform exact CN)**: `φ ∘ f` when `0 < deriv φ t`. -/
theorem IsStrongUniformExactCNOn.comp_convexOn_deriv_pos {ι : Type*} [Fintype ι]
    {S₁ : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsStrongUniformExactCNOn S₁ f) {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ)
    (hφ_diff : Differentiable ℝ φ) (hφ_pos : ∀ t : ℝ, 0 < deriv φ t) :
    IsStrongUniformExactCNOn S₁ (φ ∘ f) := by
  rw [isStrongUniformExactCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hex, hs⟩
  have hm : Monotone φ := monotone_of_deriv_nonneg hφ_diff fun t ↦ (hφ_pos t).le
  exact ⟨m, r, S₂, compProgram φ P, compProgram_isExactCNFormOn hex hφ_conv hm,
    comp_isStrongUniformConvexOn hs hφ_conv hφ_diff hφ_pos⟩
/-- **Proposition 2.7 (uniform CN)**: `φ ∘ f` is uniform CN when `∃ c > 0, ∀ t, c ≤ deriv φ t`. -/
theorem IsUniformCNOn.comp_convexOn_deriv_ge {ι : Type*} [Fintype ι]
    {S₁ : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsUniformCNOn S₁ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_diff : Differentiable ℝ φ)
    {c : ℝ} (hc : 0 < c) (hφ_ge : ∀ t : ℝ, c ≤ deriv φ t) : IsUniformCNOn S₁ (φ ∘ f) := by
  rw [isUniformCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hu⟩
  rw [isUniformCNFormOn_def] at hu
  have hm : Monotone φ := monotone_of_deriv_nonneg hφ_diff fun t ↦ le_trans hc.le (hφ_ge t)
  exact ⟨m, r, S₂, compProgram φ P, by rw [isUniformCNFormOn_def]; exact
    ⟨compProgram_isCNFormOn hu.1 hφ_conv hm, comp_isUniformConvexOn hu.2 hφ_conv hφ_diff hc hφ_ge⟩⟩
/-- **Proposition 2.7 (uniform exact CN)**: `φ ∘ f` when `∃ c > 0, ∀ t, c ≤ deriv φ t`. -/
theorem IsUniformExactCNOn.comp_convexOn_deriv_ge {ι : Type*} [Fintype ι]
    {S₁ : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsUniformExactCNOn S₁ f)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_diff : Differentiable ℝ φ)
    {c : ℝ} (hc : 0 < c) (hφ_ge : ∀ t : ℝ, c ≤ deriv φ t) : IsUniformExactCNOn S₁ (φ ∘ f) := by
  rw [isUniformExactCNOn_def] at hf ⊢; rcases hf with ⟨m, r, S₂, P, hex, hu⟩
  have hm : Monotone φ := monotone_of_deriv_nonneg hφ_diff fun t ↦ le_trans hc.le (hφ_ge t)
  exact ⟨m, r, S₂, compProgram φ P, compProgram_isExactCNFormOn hex hφ_conv hm,
    comp_isUniformConvexOn hu hφ_conv hφ_diff hc hφ_ge⟩
end Composition
end Papers.arxiv_2202_07316
