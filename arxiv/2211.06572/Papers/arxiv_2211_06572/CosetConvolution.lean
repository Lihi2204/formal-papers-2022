module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bat-Od Battseren, "Quasi-Hermitian pair and
   co-amenability", arXiv:2211.06572, https://arxiv.org/abs/2211.06572. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import PaperLib.Analysis.CStarModelTheory.FullGroupAlgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.lpHolder

import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Coset Convolution Algebras and Left Regular Representations

This module develops the discrete convolution Banach $*$-algebra $\ell^1(G:H) = \ell^1(G)/\ker$
associated to a discrete group $G$ and a subgroup $H \le G$, together with its faithful left
regular representations $\lambda^p_{G/H}$ on $\ell^p(G/H)$ for $1 \le p \le \infty$ and the
duality identity $\|\lambda^p_{G/H}(f^*)\| = \|\lambda^q_{G/H}(f)\|$ for Hölder conjugate
exponents $p, q$.

## Main definitions

* `Papers.arxiv_2211_06572.l1Star`: explicit isometric involution
  $f^*(g) = \overline{f(g^{-1})}$ on `DiscreteConvolution.MonoidLpOneAlgebra ℂ G`.
* `Papers.arxiv_2211_06572.LpCoset`, `Papers.arxiv_2211_06572.L2Coset`: the sequence spaces
  $\ell^p(G/H)$ and $\ell^2(G/H)$.
* `Papers.arxiv_2211_06572.lambdaLpHom`: the contractive algebra homomorphism
  $\lambda^p_{G/H} : \ell^1(G) \to \mathcal{B}(\ell^p(G/H))$.
* `Papers.arxiv_2211_06572.cosetKernelSubmodule`: the common closed two-sided $*$-ideal kernel
  $\ker(\lambda^p_{G/H})$.
* `Papers.arxiv_2211_06572.CosetL1Algebra`: the quotient unital Banach $*$-algebra
  $\ell^1(G:H) = \ell^1(G)/\ker$.
* `Papers.arxiv_2211_06572.lambdaLpQuot`, `Papers.arxiv_2211_06572.lambdaTwoQuotStar`:
  the induced faithful contractive representations of $\ell^1(G:H)$ on $\ell^p(G/H)$ and
  $*$-representation on $\ell^2(G/H)$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ComplexInnerProductSpace

namespace Papers.arxiv_2211_06572

open DiscreteConvolution

/-! ### Explicit `*`-involution on `ℓ¹(G)` and embedding of `ℂ[G]` -/

section L1Star

variable {G : Type*} [Group G]

/-- The explicit isometric involution $f^*(g) = \overline{f(g^{-1})}$ on
`MonoidLpOneAlgebra ℂ G`. -/
def l1Star (f : MonoidLpOneAlgebra ℂ G) : MonoidLpOneAlgebra ℂ G :=
  MonoidLpOneAlgebra.toConv
    ⟨fun g ↦ star (f.ofConv g⁻¹),
      show Memℓp (fun g ↦ star (f.ofConv g⁻¹)) 1 from by
        rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one, norm_star]
        exact (Equiv.inv G).summable_iff.mpr f.summable_norm_ofConv⟩

/-- Coordinate formula for `l1Star`. -/
@[simp] theorem ofConv_l1Star_apply (f : MonoidLpOneAlgebra ℂ G) (g : G) :
    (l1Star f).ofConv g = star (f.ofConv g⁻¹) := by rfl

/-- `l1Star` is an involution. -/
@[simp] theorem l1Star_l1Star (f : MonoidLpOneAlgebra ℂ G) : l1Star (l1Star f) = f := by
  ext g; simp

/-- `l1Star` preserves `0`. -/
@[simp] theorem l1Star_zero : l1Star (0 : MonoidLpOneAlgebra ℂ G) = 0 := by ext g; simp

/-- `l1Star` preserves `1`. -/
@[simp] theorem l1Star_one : l1Star (1 : MonoidLpOneAlgebra ℂ G) = 1 := by
  classical
  ext g
  simp only [ofConv_l1Star_apply, MonoidLpOneAlgebra.ofConv_one_apply]
  by_cases hg : g = 1
  · subst hg; simp
  · simp [Pi.single_eq_of_ne hg, Pi.single_eq_of_ne (show g⁻¹ ≠ 1 by simpa using hg)]

/-- `l1Star` is additive. -/
@[simp] theorem l1Star_add (f₁ f₂ : MonoidLpOneAlgebra ℂ G) :
    l1Star (f₁ + f₂) = l1Star f₁ + l1Star f₂ := by ext g; simp

/-- `l1Star` preserves negation. -/
@[simp] theorem l1Star_neg (f : MonoidLpOneAlgebra ℂ G) : l1Star (-f) = -l1Star f := by
  ext g; simp

/-- `l1Star` preserves subtraction. -/
@[simp] theorem l1Star_sub (f₁ f₂ : MonoidLpOneAlgebra ℂ G) :
    l1Star (f₁ - f₂) = l1Star f₁ - l1Star f₂ := by ext g; simp

/-- `l1Star` is conjugate-linear. -/
@[simp] theorem l1Star_smul (c : ℂ) (f : MonoidLpOneAlgebra ℂ G) :
    l1Star (c • f) = star c • l1Star f := by ext g; simp

/-- `l1Star` reverses convolution multiplication. -/
@[simp] theorem l1Star_mul (f₁ f₂ : MonoidLpOneAlgebra ℂ G) :
    l1Star (f₁ * f₂) = l1Star f₂ * l1Star f₁ := by
  ext g
  simp only [ofConv_l1Star_apply, MonoidLpOneAlgebra.ofConv_mul_apply]
  have hconj : star (∑' p : {p : G × G // p.1 * p.2 = g⁻¹}, f₁.ofConv p.1.1 * f₂.ofConv p.1.2) =
      ∑' p : {p : G × G // p.1 * p.2 = g⁻¹}, star (f₁.ofConv p.1.1 * f₂.ofConv p.1.2) :=
    RCLike.conjCLE.map_tsum
  let e : {p : G × G // p.1 * p.2 = g⁻¹} ≃ {p : G × G // p.1 * p.2 = g} :=
    { toFun := fun p ↦ ⟨(p.1.2⁻¹, p.1.1⁻¹), by rw [← mul_inv_rev, p.2, inv_inv]⟩
      invFun := fun p ↦ ⟨(p.1.2⁻¹, p.1.1⁻¹), by rw [← mul_inv_rev, p.2]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp }
  rw [hconj, ← e.tsum_eq]
  exact tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ by simp [e, star_mul]

/-- `l1Star` on point masses. -/
@[simp] theorem l1Star_single (g : G) (c : ℂ) :
    l1Star (MonoidLpOneAlgebra.single g c) = MonoidLpOneAlgebra.single g⁻¹ (star c) := by
  classical
  ext x
  simp only [ofConv_l1Star_apply, MonoidLpOneAlgebra.ofConv_single_apply]
  by_cases hx : x = g⁻¹
  · subst hx; simp
  · have hxi : x⁻¹ ≠ g := fun h ↦ hx (by rw [← h, inv_inv])
    simp [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hxi]

/-- `l1Star` is isometric for the $\ell^1$ norm. -/
@[simp] theorem norm_l1Star (f : MonoidLpOneAlgebra ℂ G) : ‖l1Star f‖ = ‖f‖ := by
  rw [← MonoidLpOneAlgebra.tsum_norm_ofConv, ← MonoidLpOneAlgebra.tsum_norm_ofConv]
  simp_rw [ofConv_l1Star_apply, norm_star]
  exact (Equiv.inv G).tsum_eq fun g ↦ ‖f.ofConv g‖

/-- The canonical complex algebra embedding $\mathbb{C}[G] \hookrightarrow \ell^1(G)$. -/
def groupAlgebraToL1 : CStarAlgebra.GroupAlgebra G →ₐ[ℂ] MonoidLpOneAlgebra ℂ G :=
  MonoidLpOneAlgebra.ofMonoidAlgebra

/-- Coordinate evaluation of `groupAlgebraToL1`. -/
@[simp] theorem ofConv_groupAlgebraToL1 (f : CStarAlgebra.GroupAlgebra G) (g : G) :
    (groupAlgebraToL1 f).ofConv g = f.coeff g :=
  MonoidLpOneAlgebra.ofConv_ofMonoidAlgebra f g

/-- `groupAlgebraToL1` sends monomials to point masses. -/
@[simp] theorem groupAlgebraToL1_single (g : G) (c : ℂ) :
    groupAlgebraToL1 (CStarAlgebra.GroupAlgebra.single g c) = MonoidLpOneAlgebra.single g c :=
  MonoidLpOneAlgebra.ofMonoidAlgebra_single g c

/-- `groupAlgebraToL1` intertwines the group-algebra involution with `l1Star`. -/
@[simp] theorem groupAlgebraToL1_star (f : CStarAlgebra.GroupAlgebra G) :
    groupAlgebraToL1 (star f) = l1Star (groupAlgebraToL1 f) := by
  ext g; simp [CStarAlgebra.GroupAlgebra.coeff_star]

/-- The $\ell^1$ norm of `groupAlgebraToL1 f` equals `f.l1Norm`. -/
@[simp] theorem norm_groupAlgebraToL1 (f : CStarAlgebra.GroupAlgebra G) :
    ‖groupAlgebraToL1 f‖ = f.l1Norm :=
  MonoidLpOneAlgebra.norm_ofMonoidAlgebra f

/-- `groupAlgebraToL1` is injective. -/
theorem groupAlgebraToL1_injective : Function.Injective (groupAlgebraToL1 (G := G)) :=
  MonoidLpOneAlgebra.ofMonoidAlgebra_injective

/-- The image of $\mathbb{C}[G]$ is dense in $\ell^1(G)$. -/
theorem denseRange_groupAlgebraToL1 : DenseRange (groupAlgebraToL1 (G := G)) :=
  MonoidLpOneAlgebra.denseRange_ofMonoidAlgebra

end L1Star

/-! ### Coset spaces `ℓ^p(G/H)` and left regular representation `λ^p_{G/H}` -/

section CosetLp

variable {G : Type*} [Group G]

variable (G) in
/-- The complex sequence space $\ell^p(G/H)$ on the left coset space $G/H$. -/
abbrev LpCoset (H : Subgroup G) (p : ℝ≥0∞) : Type _ :=
  lp (fun _ : G ⧸ H ↦ ℂ) p

variable (G) in
/-- The Hilbert space $\ell^2(G/H)$ on the left coset space $G/H$. -/
abbrev L2Coset (H : Subgroup G) : Type _ :=
  LpCoset G H 2

private lemma memℓp_comp_equiv {α β : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : α ≃ β)
    {u : β → ℂ} (hu : Memℓp u p) : Memℓp (fun a ↦ u (e a)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memℓp_infty_iff] at hu ⊢
    obtain ⟨C, hC⟩ := hu
    exact ⟨C, by rintro _ ⟨a, rfl⟩; exact hC ⟨e a, rfl⟩⟩
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hp
    rw [memℓp_gen_iff hp0] at hu ⊢
    exact e.summable_iff.mpr hu

/-- Left translation by `g : G` as a linear isometry equivalence on $\ell^p(G/H)$, acting by
$(L_g u)(q) = u(g^{-1} \cdot q)$. -/
def cosetLeftShift {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : G) :
    LpCoset G H p ≃ₗᵢ[ℂ] LpCoset G H p where
  toFun u := ⟨fun q ↦ u (g⁻¹ • q), memℓp_comp_equiv (MulAction.toPerm g⁻¹) (lp.memℓp u)⟩
  invFun u := ⟨fun q ↦ u (g • q), memℓp_comp_equiv (MulAction.toPerm g) (lp.memℓp u)⟩
  left_inv u := by ext q; simp
  right_inv u := by ext q; simp
  map_add' _ _ := by ext q; rfl
  map_smul' _ _ := by ext q; rfl
  norm_map' u := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp only [lp.norm_eq_ciSup]
      exact (MulAction.toPerm g⁻¹).iSup_congr fun _ ↦ rfl
    · have hp0 : 0 < p.toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hp
      simp only [lp.norm_eq_tsum_rpow hp0]
      exact congrArg (· ^ (1 / p.toReal))
        ((MulAction.toPerm g⁻¹).tsum_eq fun q ↦ ‖u q‖ ^ p.toReal)

/-- Pointwise evaluation of `cosetLeftShift`. -/
@[simp] theorem cosetLeftShift_apply {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : G) (u : LpCoset G H p) (q : G ⧸ H) :
    cosetLeftShift (H := H) (p := p) g u q = u (g⁻¹ • q) := by rfl

/-- Left translation by `1 : G` is the identity isometry. -/
@[simp] theorem cosetLeftShift_one {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    cosetLeftShift (G := G) (H := H) (p := p) 1 = LinearIsometryEquiv.refl ℂ (LpCoset G H p) := by
  ext u q; simp

/-- Left translation is multiplicative in `g : G`. -/
@[simp] theorem cosetLeftShift_mul {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g₁ g₂ : G) :
    cosetLeftShift (H := H) (p := p) (g₁ * g₂) =
      (cosetLeftShift (H := H) (p := p) g₂).trans (cosetLeftShift (H := H) (p := p) g₁) := by
  ext u q; simp [mul_smul]

/-- The inverse of left translation by `g` is left translation by `g⁻¹`. -/
@[simp] theorem cosetLeftShift_symm {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : G) :
    (cosetLeftShift (H := H) (p := p) g).symm = cosetLeftShift (H := H) (p := p) g⁻¹ := by
  ext u q
  change u (g • q) = u ((g⁻¹)⁻¹ • q)
  simp

private def cosetShiftOp {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : G) :
    LpCoset G H p →L[ℂ] LpCoset G H p :=
  (cosetLeftShift (H := H) (p := p) g).toLinearIsometry.toContinuousLinearMap

private lemma summable_norm_cosetShift_smul {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : MonoidLpOneAlgebra ℂ G) :
    Summable fun y : G ↦ ‖f.ofConv y • cosetShiftOp (H := H) (p := p) y‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (LinearIsometry.norm_toContinuousLinearMap_le _))
    f.summable_norm_ofConv

private lemma norm_tsum_cosetShift_le {H : Subgroup G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : MonoidLpOneAlgebra ℂ G) :
    ‖∑' y : G, f.ofConv y • cosetShiftOp (H := H) (p := p) y‖ ≤ ‖f‖ := by
  have hsn := summable_norm_cosetShift_smul (H := H) (p := p) f
  calc ‖∑' y : G, f.ofConv y • cosetShiftOp (H := H) (p := p) y‖
      ≤ ∑' y : G, ‖f.ofConv y • cosetShiftOp (H := H) (p := p) y‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' y : G, ‖f.ofConv y‖ :=
        hsn.tsum_le_tsum (fun y ↦ by
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (LinearIsometry.norm_toContinuousLinearMap_le _))
          f.summable_norm_ofConv
    _ = ‖f‖ := MonoidLpOneAlgebra.tsum_norm_ofConv f

private def lambdaLpCLM (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MonoidLpOneAlgebra ℂ G →L[ℂ] (LpCoset G H p →L[ℂ] LpCoset G H p) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' y : G, f.ofConv y • cosetShiftOp (H := H) (p := p) y
      map_add' := fun a b ↦ by
        simp only [MonoidLpOneAlgebra.ofConv_add_apply, add_smul]
        exact (summable_norm_cosetShift_smul a).of_norm.tsum_add
          (summable_norm_cosetShift_smul b).of_norm
      map_smul' := fun c a ↦ by
        simp only [MonoidLpOneAlgebra.ofConv_smul_apply, mul_smul, RingHom.id_apply]
        exact (summable_norm_cosetShift_smul a).of_norm.tsum_const_smul c }
    1
    fun f ↦ by
      change ‖∑' y : G, f.ofConv y • cosetShiftOp (H := H) (p := p) y‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_tsum_cosetShift_le (H := H) (p := p) f

private lemma lambdaLpCLM_single (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : G) (c : ℂ) :
    lambdaLpCLM H p (MonoidLpOneAlgebra.single g c) = c • cosetShiftOp (H := H) (p := p) g := by
  change (∑' y : G, (MonoidLpOneAlgebra.single g c).ofConv y •
    cosetShiftOp (H := H) (p := p) y) = _
  rw [tsum_eq_single g]
  · simp
  · intro y hy; simp [MonoidLpOneAlgebra.ofConv_single_of_ne c hy]

private lemma clm_eq_of_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ ψ : MonoidLpOneAlgebra ℂ G →L[ℂ] E}
    (h : ∀ g c, φ (MonoidLpOneAlgebra.single g c) = ψ (MonoidLpOneAlgebra.single g c)) :
    φ = ψ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h1 : HasSum (fun m ↦ φ (MonoidLpOneAlgebra.single m (f.ofConv m))) (φ f) :=
    (MonoidLpOneAlgebra.hasSum_single f).map φ.toAddMonoidHom φ.continuous
  have h2 : HasSum (fun m ↦ ψ (MonoidLpOneAlgebra.single m (f.ofConv m))) (ψ f) :=
    (MonoidLpOneAlgebra.hasSum_single f).map ψ.toAddMonoidHom ψ.continuous
  simp_rw [h] at h1
  exact h1.unique h2

private lemma lambdaLpCLM_mul (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₁ f₂ : MonoidLpOneAlgebra ℂ G) :
    lambdaLpCLM H p (f₁ * f₂) = lambdaLpCLM H p f₁ * lambdaLpCLM H p f₂ := by
  have hsingle : ∀ g₁ c₁ f₂,
      lambdaLpCLM H p (MonoidLpOneAlgebra.single g₁ c₁ * f₂) =
        lambdaLpCLM H p (MonoidLpOneAlgebra.single g₁ c₁) * lambdaLpCLM H p f₂ := fun g₁ c₁ ↦
    DFunLike.congr_fun <| clm_eq_of_single (φ := (lambdaLpCLM H p).comp
      (ContinuousLinearMap.mul ℂ (MonoidLpOneAlgebra ℂ G) (MonoidLpOneAlgebra.single g₁ c₁)))
      (ψ := (ContinuousLinearMap.mul ℂ (LpCoset G H p →L[ℂ] LpCoset G H p)
        (lambdaLpCLM H p (MonoidLpOneAlgebra.single g₁ c₁))).comp (lambdaLpCLM H p))
      fun g₂ c₂ ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          MonoidLpOneAlgebra.single_mul_single, lambdaLpCLM_single]
        ext u q
        simp [cosetShiftOp, mul_smul]
        ring
  exact DFunLike.congr_fun (clm_eq_of_single
    (φ := (lambdaLpCLM H p).comp ((ContinuousLinearMap.mul ℂ (MonoidLpOneAlgebra ℂ G)).flip f₂))
    (ψ := ((ContinuousLinearMap.mul ℂ (LpCoset G H p →L[ℂ] LpCoset G H p)).flip
      (lambdaLpCLM H p f₂)).comp (lambdaLpCLM H p))
    fun g₁ c₁ ↦ hsingle g₁ c₁ f₂) f₁

variable (G) in
/-- The left regular representation $\lambda^p_{G/H} : \ell^1(G) \to \mathcal{B}(\ell^p(G/H))$
for $1 \le p \le \infty$. -/
def lambdaLpHom (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MonoidLpOneAlgebra ℂ G →ₐ[ℂ] (LpCoset G H p →L[ℂ] LpCoset G H p) where
  toFun := lambdaLpCLM H p
  map_one' := by
    rw [MonoidLpOneAlgebra.one_def, lambdaLpCLM_single]; ext u q; simp [cosetShiftOp]
  map_mul' := lambdaLpCLM_mul H p
  map_zero' := map_zero (lambdaLpCLM H p)
  map_add' := map_add (lambdaLpCLM H p)
  commutes' c := by
    rw [MonoidLpOneAlgebra.algebraMap_eq_single, lambdaLpCLM_single]
    ext u q; simp [cosetShiftOp, Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `lambdaLpHom` on a point mass. -/
@[simp] theorem lambdaLpHom_single (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (c : ℂ) :
    lambdaLpHom G H p (MonoidLpOneAlgebra.single g c) =
      c • (cosetLeftShift (H := H) (p := p) g).toLinearIsometry.toContinuousLinearMap :=
  lambdaLpCLM_single H p g c

/-- `lambdaLpHom` is contractive. -/
theorem norm_lambdaLpHom_le (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : MonoidLpOneAlgebra ℂ G) :
    ‖lambdaLpHom G H p f‖ ≤ ‖f‖ :=
  norm_tsum_cosetShift_le f

/-- `lambdaLpHom` is continuous. -/
theorem continuous_lambdaLpHom (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (lambdaLpHom G H p) :=
  (lambdaLpCLM H p).continuous

/-- Pointwise convolution formula for `lambdaLpHom`. -/
theorem lambdaLpHom_apply_apply (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : MonoidLpOneAlgebra ℂ G) (u : LpCoset G H p) (q : G ⧸ H) :
    (lambdaLpHom G H p f u) q = ∑' y : G, f.ofConv y * u (y⁻¹ • q) := by
  let evalQ : LpCoset G H p →L[ℂ] ℂ :=
    LinearMap.mkContinuous ⟨⟨fun v ↦ v q, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun v ↦ by
      change ‖v q‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' v q
  let ev : (LpCoset G H p →L[ℂ] LpCoset G H p) →L[ℂ] ℂ :=
    evalQ.comp (ContinuousLinearMap.apply ℂ (LpCoset G H p) u)
  exact ((summable_norm_cosetShift_smul (H := H) (p := p) f).of_norm.hasSum.map
    ev.toAddMonoidHom ev.continuous).tsum_eq.symm

/-- Matrix entry formula for `lambdaLpHom` on a coset point mass. -/
theorem lambdaLpHom_apply_single (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [DecidableEq (G ⧸ H)] (f : MonoidLpOneAlgebra ℂ G) (x y : G) :
    (lambdaLpHom G H p f (lp.single p (y : G ⧸ H) 1)) (x : G ⧸ H) =
      ∑' h : H, f.ofConv (x * (h : G) * y⁻¹) := by
  rw [lambdaLpHom_apply_apply]
  let ι : H → G := fun h ↦ x * (h : G) * y⁻¹
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (mul_left_cancel (mul_right_cancel h))
  refine tsum_eq_tsum_of_ne_zero_bij (fun h ↦ ι h.1) (fun _ _ h ↦ Subtype.ext (hι h)) ?_ ?_
  · intro z hz
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz
    have hq : ((z⁻¹ * x : G) : G ⧸ H) = (y : G ⧸ H) := by
      by_contra hne; exact hz.2 (lp.single_apply_ne p (y : G ⧸ H) 1 hne)
    rw [QuotientGroup.eq] at hq
    refine ⟨⟨⟨x⁻¹ * z * y, by simpa [mul_assoc] using hq⟩, ?_⟩, ?_⟩
    · simp only [Function.mem_support, ne_eq]
      have : x * (x⁻¹ * z * y) * y⁻¹ = z := by group
      simpa [this] using hz.1
    · change x * (x⁻¹ * z * y) * y⁻¹ = z; group
  · intro h
    have hq : (ι h.1)⁻¹ • (x : G ⧸ H) = (y : G ⧸ H) := by
      change (((x * (h.1 : G) * y⁻¹)⁻¹ * x : G) : G ⧸ H) = (y : G ⧸ H)
      rw [QuotientGroup.eq]
      have : ((x * (h.1 : G) * y⁻¹)⁻¹ * x)⁻¹ * y = (h.1 : G) := by group
      rw [this]; exact h.1.2
    rw [hq, lp.single_apply_self, mul_one]

/-- The coset-summed function $\widetilde{f} \in \ell^1(G/H)$ with
$\widetilde{f}(xH) = \sum_{h \in H} f(xh)$. -/
def tildeCosetSum (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G) : LpCoset G H 1 := by
  classical exact lambdaLpHom G H 1 f (lp.single 1 ((1 : G) : G ⧸ H) 1)

/-- Explicit formula for `tildeCosetSum` on a coset `xH`. -/
theorem tildeCosetSum_apply_mk (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G) (x : G) :
    tildeCosetSum H f (x : G ⧸ H) = ∑' h : H, f.ofConv (x * (h : G)) := by
  classical
  change (lambdaLpHom G H 1 f (lp.single 1 ((1 : G) : G ⧸ H) 1)) (x : G ⧸ H) = _
  simpa using lambdaLpHom_apply_single H 1 f x 1

/-- Applying `lambdaLpHom G H 1 f` to the basepoint indicator yields `tildeCosetSum H f`. -/
theorem lambdaLpHom_one_single_one (H : Subgroup G) [DecidableEq (G ⧸ H)]
    (f : MonoidLpOneAlgebra ℂ G) :
    lambdaLpHom G H 1 f (lp.single 1 ((1 : G) : G ⧸ H) 1) = tildeCosetSum H f := by
  unfold tildeCosetSum; congr 1; ext q; simp [lp.single_apply, Pi.single_apply]

end CosetLp

/-! ### Common kernel `Ker = ker(λ^p_{G/H})` -/

section CosetKernel

variable {G : Type*} [Group G]

variable (G) in
/-- The common kernel submodule $\mathrm{Ker} = \{f \in \ell^1(G) : \forall x, y \in G,\,
\sum_{h \in H} f(xhy) = 0\}$. -/
def cosetKernelSubmodule (H : Subgroup G) : Submodule ℂ (MonoidLpOneAlgebra ℂ G) where
  carrier := {f | ∀ x y : G, ∑' h : H, f.ofConv (x * (h : G) * y) = 0}
  add_mem' {f₁ f₂} h₁ h₂ x y := by
    have hs : ∀ f : MonoidLpOneAlgebra ℂ G, Summable fun h : H ↦ f.ofConv (x * (h : G) * y) :=
      fun f ↦ (f.summable_norm_ofConv.comp_injective fun _ _ h ↦
        Subtype.ext (mul_left_cancel (mul_right_cancel h))).of_norm
    simp only [MonoidLpOneAlgebra.ofConv_add_apply]
    rw [(hs f₁).tsum_add (hs f₂), h₁ x y, h₂ x y, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} hf x y := by simp only [MonoidLpOneAlgebra.ofConv_smul_apply, tsum_mul_left,
    hf x y, mul_zero]

/-- Membership characterization of `cosetKernelSubmodule`. -/
theorem mem_cosetKernelSubmodule_iff (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G) :
    f ∈ cosetKernelSubmodule G H ↔ ∀ x y : G, ∑' h : H, f.ofConv (x * (h : G) * y) = 0 :=
  Iff.rfl

/-- For every $1 \le p \le \infty$, the kernel of $\lambda^p_{G/H}$ equals
`cosetKernelSubmodule G H`. -/
theorem lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule (H : Subgroup G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : MonoidLpOneAlgebra ℂ G) :
    lambdaLpHom G H p f = 0 ↔ f ∈ cosetKernelSubmodule G H := by
  constructor
  · intro hf x y
    classical
    have h1 := lambdaLpHom_apply_single H p f x y⁻¹
    rw [hf, inv_inv] at h1
    simpa using h1.symm
  · intro hf
    ext u q
    refine QuotientGroup.induction_on q fun x ↦ ?_
    simp only [zero_apply, lp.coeFn_zero, Pi.zero_apply]
    rw [lambdaLpHom_apply_apply]
    let e : (G ⧸ H) × H ≃ G :=
      { toFun := fun p ↦ x * (p.2 : G) * p.1.out⁻¹
        invFun := fun y ↦
          (y⁻¹ • (x : G ⧸ H),
            ⟨x⁻¹ * y * (y⁻¹ • (x : G ⧸ H)).out, by
              have hq : ((y⁻¹ * x : G) : G ⧸ H) = (((y⁻¹ • (x : G ⧸ H)).out : G) : G ⧸ H) := by
                rw [QuotientGroup.out_eq']; rfl
              rw [QuotientGroup.eq] at hq; simpa [mul_assoc] using hq⟩)
        left_inv := fun ⟨w, h⟩ ↦ by
          have hw : (x * (h : G) * w.out⁻¹)⁻¹ • (x : G ⧸ H) = w := by
            change (((x * (h : G) * w.out⁻¹)⁻¹ * x : G) : G ⧸ H) = w
            have h1 : (((x * (h : G) * w.out⁻¹)⁻¹ * x : G) : G ⧸ H) = (w.out : G ⧸ H) := by
              rw [QuotientGroup.eq]
              have : ((x * (h : G) * w.out⁻¹)⁻¹ * x)⁻¹ * w.out = (h : G) := by group
              rw [this]; exact h.2
            rw [h1, QuotientGroup.out_eq']
          ext
          · exact hw
          · simp only [hw]; group
        right_inv := fun y ↦ by dsimp; group }
    have hsum : Summable fun p : (G ⧸ H) × H ↦ f.ofConv (e p) * u p.1 := by
      refine .of_norm_bounded ((e.summable_iff.mpr f.summable_norm_ofConv).mul_right ‖u‖)
        fun p ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' u p.1) (norm_nonneg _)
    have heval : ∀ p : (G ⧸ H) × H, (e p)⁻¹ • (x : G ⧸ H) = p.1 := fun ⟨w, h⟩ ↦
      congrArg Prod.fst (e.left_inv (w, h))
    rw [← e.tsum_eq]
    simp_rw [heval]
    rw [hsum.tsum_prod' (fun w ↦ hsum.comp_injective (Prod.mk_right_injective w))]
    have hzero : ∀ w : G ⧸ H, (∑' h : H, f.ofConv (e (w, h)) * u w) = 0 := fun w ↦ by
      change (∑' h : H, f.ofConv (x * (h : G) * w.out⁻¹) * u w) = 0
      rw [tsum_mul_right, hf x w.out⁻¹, zero_mul]
    simp only [hzero, tsum_zero]

variable (G) in
/-- `cosetKernelSubmodule G H` is closed in `MonoidLpOneAlgebra ℂ G`. -/
theorem isClosed_cosetKernelSubmodule (H : Subgroup G) :
    IsClosed (cosetKernelSubmodule G H : Set (MonoidLpOneAlgebra ℂ G)) := by
  have hset : (cosetKernelSubmodule G H : Set (MonoidLpOneAlgebra ℂ G)) =
      (lambdaLpHom G H 2) ⁻¹' {0} := by
    ext f; simp [lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule]
  rw [hset]
  exact isClosed_singleton.preimage (continuous_lambdaLpHom H 2)

/-- `cosetKernelSubmodule G H` is a left ideal of `MonoidLpOneAlgebra ℂ G`. -/
theorem mul_mem_cosetKernelSubmodule_left (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G)
    {k : MonoidLpOneAlgebra ℂ G} (hk : k ∈ cosetKernelSubmodule G H) :
    f * k ∈ cosetKernelSubmodule G H := by
  rw [← lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H 2] at hk ⊢
  rw [map_mul, hk, mul_zero]

/-- `cosetKernelSubmodule G H` is a right ideal of `MonoidLpOneAlgebra ℂ G`. -/
theorem mul_mem_cosetKernelSubmodule_right (H : Subgroup G) {k : MonoidLpOneAlgebra ℂ G}
    (hk : k ∈ cosetKernelSubmodule G H) (f : MonoidLpOneAlgebra ℂ G) :
    k * f ∈ cosetKernelSubmodule G H := by
  rw [← lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H 2] at hk ⊢
  rw [map_mul, hk, zero_mul]

/-- `cosetKernelSubmodule G H` is invariant under `l1Star`. -/
theorem l1Star_mem_cosetKernelSubmodule (H : Subgroup G) {k : MonoidLpOneAlgebra ℂ G}
    (hk : k ∈ cosetKernelSubmodule G H) :
    l1Star k ∈ cosetKernelSubmodule G H := by
  intro x y
  simp_rw [ofConv_l1Star_apply]
  have hconj : (∑' h : H, star (k.ofConv (x * (h : G) * y)⁻¹)) =
      star (∑' h : H, k.ofConv (x * (h : G) * y)⁻¹) := RCLike.conjCLE.map_tsum.symm
  rw [hconj, ← (Equiv.inv H).tsum_eq]
  have harg : ∀ h : H, (x * ((Equiv.inv H h : H) : G) * y)⁻¹ = y⁻¹ * (h : G) * x⁻¹ :=
    fun h ↦ by simp [mul_assoc]
  simp_rw [harg]
  rw [hk y⁻¹ x⁻¹, star_zero]

end CosetKernel

/-! ### Duality pairing and `‖λ^p(f*)‖ = ‖λ^q(f)‖` -/

section Duality

variable {G : Type*} [Group G]

private lemma summable_mul_norm_le {H : Subgroup G} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : LpCoset G H p) (b : LpCoset G H q) :
    Summable (fun z : G ⧸ H ↦ ‖b z‖ * ‖a z‖) ∧
      (∑' z : G ⧸ H, ‖b z‖ * ‖a z‖) ≤ ‖b‖ * ‖a‖ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let B : (G ⧸ H) → ℂ →L[ℂ] ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.mul ℂ ℂ
  have hB : ∀ z : G ⧸ H, ‖B z‖ ≤ (1 : ℝ≥0) := fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  let w : lp (fun _ : G ⧸ H ↦ ℂ) 1 := lp.holderL (p := q) (q := p) 1 B hB b a
  have hwz : ∀ z, ‖w z‖ = ‖b z‖ * ‖a z‖ := fun z ↦ norm_mul (b z) (a z)
  have hsum : Summable fun z : G ⧸ H ↦ ‖b z‖ * ‖a z‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, hwz] using
      (memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp w)
  have hnorm : (∑' z : G ⧸ H, ‖b z‖ * ‖a z‖) = ‖w‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp)]; simp [hwz]
  refine ⟨hsum, hnorm.le.trans ?_⟩
  have hop := lp.norm_holderL_le (p := q) (q := p) 1 B hB
  calc ‖w‖ ≤ ‖lp.holderL (p := q) (q := p) 1 B hB‖ * ‖b‖ * ‖a‖ :=
        ContinuousLinearMap.le_opNorm₂ _ b a
    _ ≤ (1 : ℝ≥0) * ‖b‖ * ‖a‖ := by gcongr
    _ = ‖b‖ * ‖a‖ := by simp

/-- Duality pairing identity for `lambdaLpHom` and `l1Star` for Hölder conjugate exponents
$1 \le p, q \le \infty$. -/
theorem dualPairing_lambdaLpHom (H : Subgroup G) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (f : MonoidLpOneAlgebra ℂ G) (u : LpCoset G H p) (v : LpCoset G H q) :
    (∑' z : G ⧸ H, star (v z) * (lambdaLpHom G H p f u) z) =
      ∑' z : G ⧸ H, star ((lambdaLpHom G H q (l1Star f) v) z) * u z := by
  let F : G × (G ⧸ H) → ℂ := fun x ↦ f.ofConv x.1 * (star (v x.2) * u (x.1⁻¹ • x.2))
  have hF : Summable F := Summable.of_norm <|
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun y ↦ by
      simpa only [F, norm_mul, norm_star, cosetLeftShift_apply] using
        (summable_mul_norm_le (cosetLeftShift (H := H) (p := p) y u) v).1.mul_left ‖f.ofConv y‖,
      .of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun y ↦ by
        have h2 := (summable_mul_norm_le (cosetLeftShift (H := H) (p := p) y u) v).2
        rw [(cosetLeftShift (H := H) (p := p) y).norm_map u] at h2
        simpa only [F, norm_mul, norm_star, tsum_mul_left, cosetLeftShift_apply] using
          mul_le_mul_of_nonneg_left h2 (norm_nonneg (f.ofConv y)))
        (f.summable_norm_ofConv.mul_right (‖v‖ * ‖u‖))⟩
  let σ : G × (G ⧸ H) ≃ G × (G ⧸ H) :=
    ⟨fun x ↦ (x.1⁻¹, x.1⁻¹ • x.2), fun x ↦ (x.1⁻¹, x.1⁻¹ • x.2),
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hFswap : Summable fun x : (G ⧸ H) × G ↦ F (x.2, x.1) :=
    hF.comp_injective (Equiv.prodComm (G ⧸ H) G).injective
  have hFσswap : Summable fun x : (G ⧸ H) × G ↦ F (σ (x.2, x.1)) :=
    (hF.comp_injective σ.injective).comp_injective (Equiv.prodComm (G ⧸ H) G).injective
  have hLHS : (∑' z : G ⧸ H, star (v z) * (lambdaLpHom G H p f u) z) = ∑' x, F x := by
    rw [← (Equiv.prodComm (G ⧸ H) G).tsum_eq]
    change _ = ∑' x : (G ⧸ H) × G, F (x.2, x.1)
    rw [hFswap.tsum_prod' (fun z ↦ hFswap.comp_injective (Prod.mk_right_injective z))]
    refine tsum_congr fun z ↦ ?_
    rw [lambdaLpHom_apply_apply, ← tsum_mul_left]
    exact tsum_congr fun y ↦ by simp only [F]; ring
  have hRHS : (∑' z : G ⧸ H, star ((lambdaLpHom G H q (l1Star f) v) z) * u z) =
      ∑' x, F (σ x) := by
    rw [← (Equiv.prodComm (G ⧸ H) G).tsum_eq]
    change _ = ∑' x : (G ⧸ H) × G, F (σ (x.2, x.1))
    rw [hFσswap.tsum_prod' (fun z ↦ hFσswap.comp_injective (Prod.mk_right_injective z))]
    refine tsum_congr fun z ↦ ?_
    rw [lambdaLpHom_apply_apply]
    have hconj : star (∑' y : G, (l1Star f).ofConv y * v (y⁻¹ • z)) =
        ∑' y : G, star ((l1Star f).ofConv y * v (y⁻¹ • z)) := RCLike.conjCLE.map_tsum
    rw [hconj, ← tsum_mul_right]
    refine tsum_congr fun y ↦ ?_
    simp only [F, σ, Equiv.coe_fn_mk, inv_inv, smul_inv_smul, ofConv_l1Star_apply, star_mul,
      star_star]
    ring
  rw [hLHS, hRHS, σ.tsum_eq]

private lemma star_unitPhase_mul (z : ℂ) (hz : z ≠ 0) :
    star (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
    Complex.conj_mul']
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp [hn]

private lemma norm_le_of_dualPairing_le {H : Subgroup G} {r r' : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ r')] [hr : r.HolderConjugate r']
    (w : LpCoset G H r) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : LpCoset G H r', ‖∑' z : G ⧸ H, star (v z) * w z‖ ≤ C * ‖v‖) :
    ‖w‖ ≤ C := by
  classical
  rcases eq_or_ne r ∞ with rfl | hr_top
  · have hr' : r' = 1 := by simpa using hr.inv_add_inv_eq_one
    subst hr'
    refine lp.norm_le_of_forall_le hC fun z ↦ ?_
    have hv := h (lp.single 1 z (1 : ℂ))
    have hsn : ‖(lp.single 1 z (1 : ℂ) : LpCoset G H 1)‖ = 1 := by simp [lp.norm_single]
    rw [hsn, mul_one, tsum_eq_single z] at hv
    · simpa [lp.single_apply_self] using hv
    · intro x hx; rw [lp.single_apply_ne 1 z 1 hx, star_zero, zero_mul]
  · rcases eq_or_ne r 1 with rfl | hr_one
    · have hr' : r' = ∞ := by simpa using hr.inv_add_inv_eq_one
      subst hr'
      refine lp.norm_le_of_forall_sum_le (by simp) hC fun s ↦ ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]
      let vf : G ⧸ H → ℂ := fun z ↦
        if z ∈ s then (if w z = 0 then 0 else w z / (‖w z‖ : ℂ)) else 0
      have hvf_le : ∀ z, ‖vf z‖ ≤ 1 := fun z ↦ by
        simp only [vf]; split_ifs with hzs hwz
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hwz)]
        · simp
      let v : LpCoset G H ∞ := ⟨vf, memℓp_infty ⟨1, by rintro _ ⟨z, rfl⟩; exact hvf_le z⟩⟩
      have hpair : (∑' z : G ⧸ H, star (v z) * w z) = ((∑ z ∈ s, ‖w z‖ : ℝ) : ℂ) := by
        rw [tsum_eq_sum (s := s) (fun z hz ↦ by simp [v, vf, hz])]
        push_cast
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        simp only [v, vf, hz, ↓reduceIte]
        by_cases hwz : w z = 0
        · simp [hwz]
        · simpa [hwz] using star_unitPhase_mul (w z) hwz
      have hv := h v
      rw [hpair, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hv
      exact hv.trans (mul_le_of_le_one_right hC (lp.norm_le_of_forall_le zero_le_one hvf_le))
    · have ha1 : 1 < r.toReal := by
        simpa using ENNReal.toReal_strict_mono hr_top (lt_of_le_of_ne Fact.out hr_one.symm)
      have ha0 : 0 < r.toReal := zero_lt_one.trans ha1
      have hr'_top : r' ≠ ∞ := fun htop ↦ by
        rw [htop] at hr
        exact hr_one (by simpa using hr.inv_add_inv_eq_one)
      have hb0 : 0 < r'.toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hr'_top
      have hconj : r.toReal.HolderConjugate r'.toReal := hr.toReal ha1
      refine lp.norm_le_of_forall_sum_le ha0 hC fun s ↦ ?_
      set a : ℝ := r.toReal; set b : ℝ := r'.toReal; set S : ℝ := ∑ z ∈ s, ‖w z‖ ^ a
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · rw [← hS0]; exact Real.rpow_nonneg hC a
      · let vf : G ⧸ H → ℂ := fun z ↦
          if z ∈ s then
            (if w z = 0 then 0 else (w z / (‖w z‖ : ℂ)) * ((‖w z‖ ^ (a - 1) : ℝ) : ℂ))
          else 0
        have hvf_norm : ∀ z, ‖vf z‖ = if z ∈ s then ‖w z‖ ^ (a - 1) else 0 := fun z ↦ by
          simp only [vf]; split_ifs with hzs hwz
          · rw [hwz, norm_zero, Real.zero_rpow (sub_pos.mpr ha1).ne']
          · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hwz), one_mul,
              Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          · simp
        have hmem : Memℓp vf r' := (memℓp_gen_iff hb0).mpr <|
          summable_of_ne_finset_zero (s := s) fun z hz ↦ by
            rw [hvf_norm z, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
            exact Real.zero_rpow hb0.ne'
        let v : LpCoset G H r' := ⟨vf, hmem⟩
        have hab : (a - 1) * b = a := by
          have h1 : 1 - 1 / a = 1 / b := by
            simp only [one_div]; linarith [hconj.inv_add_inv_eq_one]
          have ha_ne : a ≠ 0 := ha0.ne'; have hb_ne : b ≠ 0 := hb0.ne'
          field_simp [ha_ne, hb_ne] at h1 ⊢; linarith
        have hv_norm : ‖v‖ = S ^ (1 / b) := by
          rw [lp.norm_eq_tsum_rpow hb0]
          congr 1
          rw [tsum_eq_sum (s := s) (fun z hz ↦ by
            change ‖vf z‖ ^ b = 0
            rw [hvf_norm z, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
            exact Real.zero_rpow hb0.ne')]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          change ‖vf z‖ ^ b = ‖w z‖ ^ a
          rw [hvf_norm z]; simp only [hz, ↓reduceIte, ← Real.rpow_mul (norm_nonneg _), hab]
        have hpair : (∑' z : G ⧸ H, star (v z) * w z) = (S : ℂ) := by
          rw [tsum_eq_sum (s := s) (fun z hz ↦ by simp [v, vf, hz])]
          simp only [S, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          simp only [v, vf, hz, ↓reduceIte]
          by_cases hwz : w z = 0
          · simp [hwz, Real.zero_rpow ha0.ne']
          · simp only [hwz, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
            calc ((‖w z‖ ^ (a - 1) : ℝ) : ℂ) * (starRingEnd ℂ) (w z / (‖w z‖ : ℂ)) * w z
                = ((‖w z‖ ^ (a - 1) : ℝ) : ℂ) * (star (w z / (‖w z‖ : ℂ)) * w z) := by
                  simp only [Complex.star_def]; ring
              _ = ((‖w z‖ ^ (a - 1) * ‖w z‖ : ℝ) : ℂ) := by
                  rw [star_unitPhase_mul (w z) hwz]; push_cast; rfl
              _ = ((‖w z‖ ^ a : ℝ) : ℂ) := by
                  rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hwz), sub_add_cancel]
        have hv := h v
        rw [hpair, hv_norm, Complex.norm_real, Real.norm_of_nonneg hS_nn] at hv
        have hSa : S ^ (1 / a) ≤ C := by
          have h1 : 1 - 1 / b = 1 / a := by
            simp only [one_div]; linarith [hconj.inv_add_inv_eq_one]
          rw [← h1, Real.rpow_sub hS_pos, Real.rpow_one]
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)).mpr hv
        calc S = (S ^ (1 / a)) ^ a := by
              rw [← Real.rpow_mul hS_nn, one_div_mul_cancel ha0.ne', Real.rpow_one]
          _ ≤ C ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hSa ha0.le

private lemma norm_lambdaLpHom_l1Star_le (H : Subgroup G) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (f : MonoidLpOneAlgebra ℂ G) :
    ‖lambdaLpHom G H p (l1Star f)‖ ≤ ‖lambdaLpHom G H q f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  refine norm_le_of_dualPairing_le (r := p) (r' := q) _ (by positivity) fun v ↦ ?_
  rw [dualPairing_lambdaLpHom H (l1Star f) u v, l1Star_l1Star]
  have hsum := summable_mul_norm_le u (lambdaLpHom G H q f v)
  calc ‖∑' z : G ⧸ H, star ((lambdaLpHom G H q f v) z) * u z‖
      ≤ ∑' z : G ⧸ H, ‖star ((lambdaLpHom G H q f v) z) * u z‖ :=
        norm_tsum_le_tsum_norm (by simpa only [norm_mul, norm_star] using hsum.1)
    _ = ∑' z : G ⧸ H, ‖(lambdaLpHom G H q f v) z‖ * ‖u z‖ := by simp only [norm_mul, norm_star]
    _ ≤ ‖lambdaLpHom G H q f v‖ * ‖u‖ := hsum.2
    _ ≤ (‖lambdaLpHom G H q f‖ * ‖v‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg u)
    _ = ‖lambdaLpHom G H q f‖ * ‖u‖ * ‖v‖ := by ring

/-- Duality norm identity $\|\lambda^p_{G/H}(f^*)\| = \|\lambda^q_{G/H}(f)\|$ for Hölder
conjugate exponents $1 \le p, q \le \infty$. -/
theorem norm_lambdaLpHom_l1Star (H : Subgroup G) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (f : MonoidLpOneAlgebra ℂ G) :
    ‖lambdaLpHom G H p (l1Star f)‖ = ‖lambdaLpHom G H q f‖ := by
  refine le_antisymm (norm_lambdaLpHom_l1Star_le H f) ?_
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  simpa only [l1Star_l1Star] using norm_lambdaLpHom_l1Star_le H (p := q) (q := p) (l1Star f)

end Duality

/-! ### Quotient Banach `*`-algebra `ℓ¹(G:H)` -/

section CosetL1Algebra

variable {G : Type*} [Group G]

variable (G) in
/-- The quotient Banach $*$-algebra $\ell^1(G:H) = \ell^1(G)/\mathrm{Ker}$ associated to a
group $G$ and subgroup $H \le G$. -/
@[ext]
structure CosetL1Algebra (H : Subgroup G) where
  /-- Construct an element of $\ell^1(G:H)$ from a quotient class modulo
  `cosetKernelSubmodule G H`. -/
  ofQuot ::
  /-- The underlying quotient class in `MonoidLpOneAlgebra ℂ G ⧸ cosetKernelSubmodule G H`. -/
  toQuot : MonoidLpOneAlgebra ℂ G ⧸ cosetKernelSubmodule G H

namespace CosetL1Algebra

variable {H : Subgroup G}

/-- Additive commutative group structure on `CosetL1Algebra G H`. -/
instance instAddCommGroup : AddCommGroup (CosetL1Algebra G H) :=
  (Equiv.mk toQuot ofQuot (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

/-- Complex vector space structure on `CosetL1Algebra G H`. -/
instance instModule : Module ℂ (CosetL1Algebra G H) :=
  (AddEquiv.mk (Equiv.mk toQuot ofQuot (fun _ ↦ rfl) (fun _ ↦ rfl))
    (fun _ _ ↦ rfl)).module ℂ

/-- Linear equivalence between `CosetL1Algebra G H` and the quotient module. -/
@[expose] def linearEquivQuot :
    CosetL1Algebra G H ≃ₗ[ℂ] (MonoidLpOneAlgebra ℂ G ⧸ cosetKernelSubmodule G H) where
  toFun := toQuot
  invFun := ofQuot
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Normed additive commutative group structure on `CosetL1Algebra G H`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (CosetL1Algebra G H) :=
  let _ : IsClosed (cosetKernelSubmodule G H : Set (MonoidLpOneAlgebra ℂ G)) :=
    isClosed_cosetKernelSubmodule G H
  NormedAddCommGroup.induced _ _ (linearEquivQuot (H := H)) (linearEquivQuot (H := H)).injective

/-- Normed complex vector space structure on `CosetL1Algebra G H`. -/
instance instNormedSpace : NormedSpace ℂ (CosetL1Algebra G H) :=
  let _ : IsClosed (cosetKernelSubmodule G H : Set (MonoidLpOneAlgebra ℂ G)) :=
    isClosed_cosetKernelSubmodule G H
  NormedSpace.induced ℂ _ _ (linearEquivQuot (H := H))

/-- Completeness of `CosetL1Algebra G H`. -/
instance instCompleteSpace : CompleteSpace (CosetL1Algebra G H) :=
  let _ : IsClosed (cosetKernelSubmodule G H : Set (MonoidLpOneAlgebra ℂ G)) :=
    isClosed_cosetKernelSubmodule G H
  let e : CosetL1Algebra G H ≃ₗᵢ[ℂ] (MonoidLpOneAlgebra ℂ G ⧸ cosetKernelSubmodule G H) :=
    { linearEquivQuot (H := H) with norm_map' := fun _ ↦ rfl }
  e.toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Ring structure on `CosetL1Algebra G H`. -/
instance instRing : Ring (CosetL1Algebra G H) :=
  { instAddCommGroup with
    one := ofQuot (Submodule.Quotient.mk 1)
    mul := fun a b ↦ ofQuot <| Quotient.liftOn₂' a.toQuot b.toQuot
      (fun f₁ f₂ ↦ Submodule.Quotient.mk (f₁ * f₂))
      fun f₁ f₂ f₁' f₂' h₁ h₂ ↦ by
        rw [Submodule.quotientRel_def] at h₁ h₂
        rw [Submodule.Quotient.eq]
        have hdiff : f₁ * f₂ - f₁' * f₂' = (f₁ - f₁') * f₂ + f₁' * (f₂ - f₂') := by noncomm_ring
        rw [hdiff]
        exact (cosetKernelSubmodule G H).add_mem
          (mul_mem_cosetKernelSubmodule_right H h₁ f₂)
          (mul_mem_cosetKernelSubmodule_left H f₁' h₂)
    mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
      Submodule.Quotient.induction_on _ b fun f₂ ↦ Submodule.Quotient.induction_on _ c fun f₃ ↦
        congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (mul_assoc f₁ f₂ f₃)
    one_mul := fun ⟨a⟩ ↦ Submodule.Quotient.induction_on _ a fun f ↦
      congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (one_mul f)
    mul_one := fun ⟨a⟩ ↦ Submodule.Quotient.induction_on _ a fun f ↦
      congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (mul_one f)
    left_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
      Submodule.Quotient.induction_on _ b fun f₂ ↦ Submodule.Quotient.induction_on _ c fun f₃ ↦
        congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (mul_add f₁ f₂ f₃)
    right_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
      Submodule.Quotient.induction_on _ b fun f₂ ↦ Submodule.Quotient.induction_on _ c fun f₃ ↦
        congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (add_mul f₁ f₂ f₃)
    zero_mul := fun ⟨a⟩ ↦ Submodule.Quotient.induction_on _ a fun f ↦
      congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (zero_mul f)
    mul_zero := fun ⟨a⟩ ↦ Submodule.Quotient.induction_on _ a fun f ↦
      congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (mul_zero f) }

/-- Complex algebra structure on `CosetL1Algebra G H`. -/
instance instAlgebra : Algebra ℂ (CosetL1Algebra G H) :=
  Algebra.ofModule
    (fun c ⟨a⟩ ⟨b⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
      Submodule.Quotient.induction_on _ b fun f₂ ↦
        congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (smul_mul_assoc c f₁ f₂))
    (fun c ⟨a⟩ ⟨b⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
      Submodule.Quotient.induction_on _ b fun f₂ ↦
        congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (mul_smul_comm c f₁ f₂))

/-- Normed ring structure on `CosetL1Algebra G H`. -/
instance instNormedRing : NormedRing (CosetL1Algebra G H) :=
  { instNormedAddCommGroup, instRing with
    dist_eq := dist_eq_norm_neg_add
    norm_mul_le := fun a b ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      have hden : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
      set δ : ℝ := min 1 (ε / (‖a‖ + ‖b‖ + 1))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
      obtain ⟨f, hf_eq, hf⟩ := Submodule.Quotient.norm_mk_lt a.toQuot hδ
      obtain ⟨g, hg_eq, hg⟩ := Submodule.Quotient.norm_mk_lt b.toQuot hδ
      have hfa : ofQuot (Submodule.Quotient.mk f) = a := by cases a; exact congrArg ofQuot hf_eq
      have hgb : ofQuot (Submodule.Quotient.mk g) = b := by cases b; exact congrArg ofQuot hg_eq
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ * (‖a‖ + ‖b‖ + 1) ≤ ε :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le).trans
          (by rw [div_mul_cancel₀ _ hden.ne'])
      calc ‖a * b‖
          = ‖(ofQuot (Submodule.Quotient.mk (f * g)) : CosetL1Algebra G H)‖ := by
            rw [← hfa, ← hgb]; rfl
        _ ≤ ‖f * g‖ := Submodule.Quotient.norm_mk_le (cosetKernelSubmodule G H) (f * g)
        _ ≤ ‖f‖ * ‖g‖ := norm_mul_le f g
        _ ≤ (‖a‖ + δ) * (‖b‖ + δ) := mul_le_mul hf.le hg.le (norm_nonneg g) (by positivity)
        _ ≤ ‖a‖ * ‖b‖ + δ * (‖a‖ + ‖b‖ + 1) := by
            nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ.le]
        _ ≤ ‖a‖ * ‖b‖ + ε := by linarith }

/-- Normed complex algebra structure on `CosetL1Algebra G H`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (CosetL1Algebra G H) :=
  { instNormedSpace, instAlgebra with }

/-- Quotient involution on `CosetL1Algebra G H` induced by `l1Star`. -/
instance instStar : Star (CosetL1Algebra G H) where
  star a := ofQuot <| Quotient.liftOn' a.toQuot
    (fun f ↦ Submodule.Quotient.mk (l1Star f))
    fun f₁ f₂ h ↦ by
      rw [Submodule.quotientRel_def] at h
      rw [Submodule.Quotient.eq, ← l1Star_sub]
      exact l1Star_mem_cosetKernelSubmodule H h

/-- Star-ring structure on `CosetL1Algebra G H`. -/
instance instStarRing : StarRing (CosetL1Algebra G H) where
  star_involutive := fun ⟨a⟩ ↦ Submodule.Quotient.induction_on _ a fun f ↦
    congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (l1Star_l1Star f)
  star_mul := fun ⟨a⟩ ⟨b⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
    Submodule.Quotient.induction_on _ b fun f₂ ↦
      congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (l1Star_mul f₁ f₂)
  star_add := fun ⟨a⟩ ⟨b⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
    Submodule.Quotient.induction_on _ b fun f₂ ↦
      congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (l1Star_add f₁ f₂)

/-- Conjugate-linearity of `star` on `CosetL1Algebra G H`. -/
instance instStarModule : StarModule ℂ (CosetL1Algebra G H) where
  star_smul := fun c ⟨a⟩ ↦ Submodule.Quotient.induction_on _ a fun f ↦
    congrArg (fun x ↦ ofQuot (Submodule.Quotient.mk x)) (l1Star_smul c f)

/-- The involution on `CosetL1Algebra G H` is isometric. -/
instance instNormedStarGroup : NormedStarGroup (CosetL1Algebra G H) where
  norm_star_le a := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨f, hf_eq, hf⟩ := Submodule.Quotient.norm_mk_lt a.toQuot hε
    have hfa : ofQuot (Submodule.Quotient.mk f) = a := by cases a; exact congrArg ofQuot hf_eq
    calc ‖star a‖
        = ‖(ofQuot (Submodule.Quotient.mk (l1Star f)) : CosetL1Algebra G H)‖ := by
          rw [← hfa]; rfl
      _ ≤ ‖l1Star f‖ := Submodule.Quotient.norm_mk_le (cosetKernelSubmodule G H) (l1Star f)
      _ = ‖f‖ := norm_l1Star f
      _ ≤ ‖a‖ + ε := hf.le

end CosetL1Algebra

variable (G) in
/-- The quotient algebra homomorphism $\ell^1(G) \twoheadrightarrow \ell^1(G:H)$. -/
def cosetMap (H : Subgroup G) : MonoidLpOneAlgebra ℂ G →ₐ[ℂ] CosetL1Algebra G H where
  toFun f := CosetL1Algebra.ofQuot (Submodule.Quotient.mk f)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl

/-- `cosetMap` intertwines `l1Star` with `star`. -/
@[simp] theorem cosetMap_l1Star (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G) :
    cosetMap G H (l1Star f) = star (cosetMap G H f) := by rfl

/-- `cosetMap` is contractive. -/
theorem norm_cosetMap_le (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G) :
    ‖cosetMap G H f‖ ≤ ‖f‖ :=
  Submodule.Quotient.norm_mk_le (cosetKernelSubmodule G H) f

/-- `cosetMap` is continuous. -/
theorem continuous_cosetMap (H : Subgroup G) : Continuous (cosetMap G H) :=
  (LinearMap.mkContinuous (cosetMap G H).toLinearMap 1 fun f ↦ by
    change ‖cosetMap G H f‖ ≤ 1 * ‖f‖; rw [one_mul]; exact norm_cosetMap_le H f).continuous

/-- `cosetMap` is surjective. -/
theorem cosetMap_surjective (H : Subgroup G) : Function.Surjective (cosetMap G H) :=
  fun ⟨a⟩ ↦ Submodule.Quotient.induction_on _ a fun f ↦ ⟨f, rfl⟩

/-- `cosetMap G H f = 0` iff `f` lies in `cosetKernelSubmodule G H`. -/
@[simp] theorem cosetMap_eq_zero_iff (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G) :
    cosetMap G H f = 0 ↔ f ∈ cosetKernelSubmodule G H :=
  ⟨fun h ↦ (Submodule.Quotient.mk_eq_zero (cosetKernelSubmodule G H)).mp
      (congrArg CosetL1Algebra.toQuot h),
    fun h ↦ CosetL1Algebra.ext
      ((Submodule.Quotient.mk_eq_zero (cosetKernelSubmodule G H)).mpr h)⟩

variable (G) in
/-- The canonical unital $*$-homomorphism $\mathbb{C}[G] \to \ell^1(G:H)$. -/
def groupAlgebraToCosetL1 (H : Subgroup G) :
    CStarAlgebra.GroupAlgebra G →⋆ₐ[ℂ] CosetL1Algebra G H where
  toAlgHom := (cosetMap G H).comp groupAlgebraToL1
  map_star' f := by simp

/-- Evaluation of `groupAlgebraToCosetL1`. -/
@[simp] theorem groupAlgebraToCosetL1_apply (H : Subgroup G) (f : CStarAlgebra.GroupAlgebra G) :
    groupAlgebraToCosetL1 G H f = cosetMap G H (groupAlgebraToL1 f) := by rfl

variable (G) in
/-- The dense $*$-subalgebra $[\mathbb{C}G] \subseteq \ell^1(G:H)$. -/
def cosetGroupAlgebra (H : Subgroup G) : StarSubalgebra ℂ (CosetL1Algebra G H) :=
  (groupAlgebraToCosetL1 G H).range

/-- The image $[\mathbb{C}G]$ is dense in $\ell^1(G:H)$. -/
theorem dense_cosetGroupAlgebra (H : Subgroup G) :
    Dense (cosetGroupAlgebra G H : Set (CosetL1Algebra G H)) := by
  have hrange : (cosetGroupAlgebra G H : Set (CosetL1Algebra G H)) =
      Set.range (cosetMap G H ∘ groupAlgebraToL1) := rfl
  rw [hrange]
  exact (cosetMap_surjective H).denseRange.comp denseRange_groupAlgebraToL1
    (continuous_cosetMap H)

variable (G) in
/-- The induced faithful contractive representation
$\widetilde{\lambda}^p_{G/H} : \ell^1(G:H) \to \mathcal{B}(\ell^p(G/H))$. -/
def lambdaLpQuot (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CosetL1Algebra G H →ₐ[ℂ] (LpCoset G H p →L[ℂ] LpCoset G H p) where
  toFun a := Quotient.liftOn' a.toQuot (lambdaLpHom G H p) fun f₁ f₂ h ↦ by
    rw [Submodule.quotientRel_def] at h
    have hsub : lambdaLpHom G H p (f₁ - f₂) = 0 :=
      (lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H p _).mpr h
    exact sub_eq_zero.mp (by rwa [map_sub] at hsub)
  map_one' := map_one (lambdaLpHom G H p)
  map_mul' := fun ⟨a⟩ ⟨b⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
    Submodule.Quotient.induction_on _ b fun f₂ ↦ map_mul (lambdaLpHom G H p) f₁ f₂
  map_zero' := map_zero (lambdaLpHom G H p)
  map_add' := fun ⟨a⟩ ⟨b⟩ ↦ Submodule.Quotient.induction_on _ a fun f₁ ↦
    Submodule.Quotient.induction_on _ b fun f₂ ↦ map_add (lambdaLpHom G H p) f₁ f₂
  commutes' c := by
    change lambdaLpHom G H p (c • (1 : MonoidLpOneAlgebra ℂ G)) = algebraMap ℂ _ c
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (lambdaLpHom G H p).commutes c

/-- `lambdaLpQuot` factors `lambdaLpHom` through `cosetMap`. -/
@[simp] theorem lambdaLpQuot_cosetMap (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : MonoidLpOneAlgebra ℂ G) :
    lambdaLpQuot G H p (cosetMap G H f) = lambdaLpHom G H p f := by rfl

/-- `lambdaLpQuot` is injective for every $1 \le p \le \infty$. -/
theorem lambdaLpQuot_injective (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (lambdaLpQuot G H p) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  rw [lambdaLpQuot_cosetMap, lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule] at ha
  exact (cosetMap_eq_zero_iff H f).mpr ha

/-- `lambdaLpQuot` is contractive. -/
theorem norm_lambdaLpQuot_le (H : Subgroup G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : CosetL1Algebra G H) :
    ‖lambdaLpQuot G H p a‖ ≤ ‖a‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, hf_eq, hf⟩ := Submodule.Quotient.norm_mk_lt a.toQuot hε
  have hfa : cosetMap G H f = a := by cases a; exact congrArg CosetL1Algebra.ofQuot hf_eq
  calc ‖lambdaLpQuot G H p a‖
      = ‖lambdaLpHom G H p f‖ := by rw [← hfa, lambdaLpQuot_cosetMap]
    _ ≤ ‖f‖ := norm_lambdaLpHom_le H p f
    _ ≤ ‖a‖ + ε := hf.le

/-- `CosetL1Algebra G H` has unit norm `‖1‖ = 1`. -/
instance CosetL1Algebra.instNormOneClass {H : Subgroup G} :
    NormOneClass (CosetL1Algebra G H) where
  norm_one := by
    refine le_antisymm ?_ ?_
    · calc ‖(1 : CosetL1Algebra G H)‖
          = ‖cosetMap G H 1‖ := rfl
        _ ≤ ‖(1 : MonoidLpOneAlgebra ℂ G)‖ := norm_cosetMap_le H 1
        _ = 1 := norm_one
    · classical
      let δ : L2Coset G H := lp.single 2 ((1 : G) : G ⧸ H) (1 : ℂ)
      have hδ : ‖δ‖ = 1 := by simp [δ, lp.norm_single]
      have h1 : 1 ≤ ‖lambdaLpQuot G H 2 1‖ := by
        calc (1 : ℝ) = ‖δ‖ := hδ.symm
          _ = ‖lambdaLpQuot G H 2 1 δ‖ := by simp
          _ ≤ ‖lambdaLpQuot G H 2 1‖ * ‖δ‖ := ContinuousLinearMap.le_opNorm _ δ
          _ = ‖lambdaLpQuot G H 2 1‖ := by rw [hδ, mul_one]
      exact h1.trans (norm_lambdaLpQuot_le H 2 1)

variable (G) in
/-- The faithful unital $*$-representation
$\widetilde{\lambda}_{G/H} : \ell^1(G:H) \to \mathcal{B}(\ell^2(G/H))$. -/
def lambdaTwoQuotStar (H : Subgroup G) :
    CosetL1Algebra G H →⋆ₐ[ℂ] (L2Coset G H →L[ℂ] L2Coset G H) where
  toAlgHom := lambdaLpQuot G H 2
  map_star' a := by
    obtain ⟨f, rfl⟩ := cosetMap_surjective H a
    change lambdaLpQuot G H 2 (star (cosetMap G H f)) = star (lambdaLpQuot G H 2 (cosetMap G H f))
    rw [← cosetMap_l1Star, lambdaLpQuot_cosetMap, lambdaLpQuot_cosetMap]
    change lambdaLpHom G H 2 (l1Star f) = (lambdaLpHom G H 2 f).adjoint
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    have hdual := dualPairing_lambdaLpHom H (p := 2) (q := 2) f v u
    simp only [lp.inner_eq_tsum, RCLike.inner_apply, ← Complex.star_def]
    convert hdual.symm using 2 <;> (ext z; ring)

/-- Evaluation of `lambdaTwoQuotStar` agrees with `lambdaLpQuot G H 2`. -/
@[simp] theorem lambdaTwoQuotStar_apply (H : Subgroup G) (a : CosetL1Algebra G H) :
    lambdaTwoQuotStar G H a = lambdaLpQuot G H 2 a := by rfl

/-- Duality norm identity on the quotient algebra:
$\|\widetilde{\lambda}^p_{G/H}(a^*)\| = \|\widetilde{\lambda}^q_{G/H}(a)\|$. -/
theorem norm_lambdaLpQuot_star (H : Subgroup G) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (a : CosetL1Algebra G H) :
    ‖lambdaLpQuot G H p (star a)‖ = ‖lambdaLpQuot G H q a‖ := by
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  rw [← cosetMap_l1Star, lambdaLpQuot_cosetMap, lambdaLpQuot_cosetMap]
  exact norm_lambdaLpHom_l1Star H f

end CosetL1Algebra

end Papers.arxiv_2211_06572
