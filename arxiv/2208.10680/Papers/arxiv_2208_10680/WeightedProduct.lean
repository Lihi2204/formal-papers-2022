module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.SmoothMonotone

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Extended Cocoercivity and Weighted Hilbert Product Spaces

Extended-real cocoercivity on real inner product spaces and $\gamma$-weighted Hilbert product
carriers for multi-term projective splitting methods under standard Lean axioms:

1. **Extended-real reciprocal and cocoercivity**: `invBeta`, `invBetaNNReal`, and
   `IsExtCocoercive` ($\beta \in [0, \infty]$), proving equivalence with finite cocoercivity for
   $\beta < \infty$, constancy for $\beta = \infty$, monotonicity, $\beta^{-1}$-Lipschitz
   continuity, and the three-point cocoercivity bound
   $\langle r - x, C(u) - C(r) \rangle \le \frac{1}{4\beta} \|x - u\|^2$.
2. **Weighted Hilbert product and block spaces**: `WeightedHilbertProd γ E F` equipped with the
   $\gamma$-weighted inner product $\langle p, q \rangle_\gamma = \gamma \langle p_1, q_1 \rangle +
   \langle p_2, q_2 \rangle$, isometric equivalence `weightedHilbertProdEquiv` with
   `WithLp 2 (E × F)`, coordinatewise boundedness and weak-convergence equivalences, and the block
   space carriers `PrimalSpace`, `ExtendedSpace`, and `BlockSpace`.

## Main declarations

* **Extended-real reciprocal and cocoercivity**:
  `invBeta`, `invBeta_def`, `invBeta_top`, `invBeta_coe`, `invBeta_ofReal`, `invBeta_nonneg`,
  `invBeta_pos`, `invBetaNNReal`, `coe_invBetaNNReal`, `IsExtCocoercive`, `isExtCocoercive_def`,
  `isExtCocoercive_iff`, `isExtCocoercive_coe_iff`, `isExtCocoercive_top_iff`,
  `IsExtCocoercive.isMonotoneOperator`, `IsExtCocoercive.lipschitzWith`,
  `IsExtCocoercive.inner_sub_le_quarter_invBeta`.
* **Weighted Hilbert product space and block carriers**:
  `WeightedHilbertProd`, `inner_weightedHilbertProd_apply`, `norm_weightedHilbertProd_sq`,
  `norm_weightedHilbertProd_eq`, `weightedHilbertProdEquiv`, `weightedHilbertProdEquiv_apply`,
  `weightedHilbertProdEquiv_symm_apply`, `WeightedHilbertProd.fstCLM`,
  `WeightedHilbertProd.sndCLM`, `isBounded_range_weightedHilbertProd_iff`,
  `tendsto_toWeakSpace_weightedHilbertProd_iff`, `PrimalSpace`, `ExtendedSpace`, `BlockSpace`,
  `tendsto_toWeakSpace_piLp_iff`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`):
* : `invBeta`, `invBetaNNReal`, `IsExtCocoercive`,
  `IsExtCocoercive.isMonotoneOperator`, `IsExtCocoercive.lipschitzWith`,
  `IsExtCocoercive.inner_sub_le_quarter_invBeta`.
* : `WeightedHilbertProd`, `weightedHilbertProdEquiv`,
  `isBounded_range_weightedHilbertProd_iff`, `tendsto_toWeakSpace_weightedHilbertProd_iff`,
  `PrimalSpace`, `ExtendedSpace`, `BlockSpace`, `tendsto_toWeakSpace_piLp_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Bornology Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Extended-Real Reciprocal and Extended Cocoercivity -/

section ExtCocoercivity

/-- Real reciprocal $\beta^{-1} \in \mathbb{R}$ of an extended nonnegative parameter
$\beta \in [0, \infty]$, evaluating to $0$ at $\beta = 0$ and at $\beta = \infty$. -/
noncomputable def invBeta (β : ℝ≥0∞) : ℝ :=
  (β⁻¹).toReal

/-- Definitional unfolding of `invBeta`. -/
theorem invBeta_def (β : ℝ≥0∞) : invBeta β = (β⁻¹).toReal :=
  rfl

/-- At $\beta = \infty$, the real reciprocal `invBeta ⊤` evaluates to $0$. -/
@[simp]
theorem invBeta_top : invBeta ⊤ = 0 := by
  simp [invBeta_def]

/-- For a nonzero finite parameter $b \in \mathbb{R}_{\ge 0}$, `invBeta b` equals
$(b : \mathbb{R})^{-1}$. -/
theorem invBeta_coe {b : ℝ≥0} (hb : b ≠ 0) : invBeta (b : ℝ≥0∞) = (b : ℝ)⁻¹ := by
  rw [invBeta_def, ← ENNReal.coe_inv hb, ENNReal.coe_toReal, NNReal.coe_inv]

/-- For a strictly positive real number $r > 0$, `invBeta (ENNReal.ofReal r)` equals $r^{-1}$. -/
theorem invBeta_ofReal {r : ℝ} (hr : 0 < r) : invBeta (ENNReal.ofReal r) = r⁻¹ := by
  have hne : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
  rw [ENNReal.ofReal, invBeta_coe hne, Real.coe_toNNReal r hr.le]

/-- The real reciprocal `invBeta β` is nonnegative for every $\beta \in [0, \infty]$. -/
theorem invBeta_nonneg (β : ℝ≥0∞) : 0 ≤ invBeta β :=
  ENNReal.toReal_nonneg

/-- For $0 < \beta < \infty$, the real reciprocal `invBeta β` is strictly positive. -/
theorem invBeta_pos {β : ℝ≥0∞} (h0 : 0 < β) (htop : β ≠ ⊤) : 0 < invBeta β := by
  rw [invBeta_def]
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0.ne')

/-- Nonnegative real reciprocal $\beta^{-1} \in \mathbb{R}_{\ge 0}$ of $\beta \in [0, \infty]$. -/
noncomputable def invBetaNNReal (β : ℝ≥0∞) : ℝ≥0 :=
  ⟨invBeta β, invBeta_nonneg β⟩

/-- Coercion of `invBetaNNReal β` to $\mathbb{R}$ recovers `invBeta β`. -/
@[simp]
theorem coe_invBetaNNReal (β : ℝ≥0∞) : (invBetaNNReal β : ℝ) = invBeta β :=
  rfl

/-- An operator $C : E \to E$ on a real inner product space is *extended $\beta$-cocoercive* for
$\beta \in [0, \infty]$ if $\beta \|C(x) - C(y)\|^2 \le \langle x - y, C(x) - C(y) \rangle$ in
$\overline{\mathbb{R}}$ for all $x, y \in E$. -/
def IsExtCocoercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ≥0∞) (C : E → E) : Prop :=
  ∀ x y : E, (β : EReal) * ((‖C x - C y‖ ^ 2 : ℝ) : EReal) ≤ (⟪x - y, C x - C y⟫_ℝ : EReal)

/-- Definitional equality for `IsExtCocoercive`. -/
theorem isExtCocoercive_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ≥0∞) (C : E → E) :
    IsExtCocoercive β C =
      (∀ x y : E, (β : EReal) * ((‖C x - C y‖ ^ 2 : ℝ) : EReal) ≤
        (⟪x - y, C x - C y⟫_ℝ : EReal)) :=
  rfl

/-- Unfolding characterization of `IsExtCocoercive`. -/
@[grind =]
theorem isExtCocoercive_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ≥0∞} {C : E → E} :
    IsExtCocoercive β C ↔
      ∀ x y : E, (β : EReal) * ((‖C x - C y‖ ^ 2 : ℝ) : EReal) ≤
        (⟪x - y, C x - C y⟫_ℝ : EReal) :=
  Iff.rfl

section ExtCocoerciveProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a finite parameter $b \in \mathbb{R}_{\ge 0}$, extended cocoercivity at
$(b : \mathbb{R}_{\ge 0\infty})$ coincides with real $(b : \mathbb{R})$-cocoercivity. -/
theorem isExtCocoercive_coe_iff {b : ℝ≥0} {C : E → E} :
    IsExtCocoercive (b : ℝ≥0∞) C ↔ IsCocoercive (b : ℝ) C := by
  simp only [isExtCocoercive_iff, isCocoercive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hb_coe : ((b : ℝ≥0∞) : EReal) = ((b : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
  rw [hb_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff, real_inner_comm]

/-- Extended $\infty$-cocoercivity holds if and only if $C$ is constant. -/
@[simp]
theorem isExtCocoercive_top_iff {C : E → E} :
    IsExtCocoercive ⊤ C ↔ ∀ x y : E, C x = C y := by
  simp only [isExtCocoercive_iff, EReal.coe_ennreal_top]
  refine forall₂_congr fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < ‖C x - C y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [EReal.top_mul_coe_of_pos hpos, top_le_iff] at h
    exact EReal.coe_ne_top _ h
  · rw [h, sub_self, norm_zero, zero_pow two_ne_zero, EReal.coe_zero, mul_zero,
      inner_zero_right, EReal.coe_zero]

/-- Every extended $\beta$-cocoercive operator with $\beta > 0$ is monotone. -/
theorem IsExtCocoercive.isMonotoneOperator {β : ℝ≥0∞} {C : E → E} (hβ : 0 < β)
    (hC : IsExtCocoercive β C) : IsMonotoneOperator C := by
  rw [isMonotoneOperator_iff]
  intro x y
  rcases eq_or_ne (C x) (C y) with heq | hne
  · rw [heq, sub_self, inner_zero_left]
  · have hpos : 0 < ‖C x - C y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hmul_pos : (0 : EReal) < (β : EReal) * ((‖C x - C y‖ ^ 2 : ℝ) : EReal) :=
      EReal.mul_pos (EReal.coe_ennreal_pos.mpr hβ) (EReal.coe_pos.mpr hpos)
    have h0 : (0 : EReal) ≤ (⟪x - y, C x - C y⟫_ℝ : EReal) := hmul_pos.le.trans (hC x y)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm] at h0
    exact h0

/-- Every extended $\beta$-cocoercive operator with $\beta > 0$ is $\beta^{-1}$-Lipschitz. -/
theorem IsExtCocoercive.lipschitzWith {β : ℝ≥0∞} {C : E → E} (hβ : 0 < β)
    (hC : IsExtCocoercive β C) : LipschitzWith (invBetaNNReal β) C := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [coe_invBetaNNReal, dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne β ⊤ with rfl | htop
  · have heq := (isExtCocoercive_top_iff.mp hC) x y
    simp [heq]
  · lift β to ℝ≥0 using htop
    have hb_pos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
    have hc : (β : ℝ) * ‖C x - C y‖ ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ :=
      (isExtCocoercive_coe_iff.mp hC) x y
    rw [invBeta_coe (by exact_mod_cast hβ.ne')]
    by_cases h0 : ‖C x - C y‖ = 0
    · rw [h0]
      positivity
    · have hnorm_pos : 0 < ‖C x - C y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hcs : ⟪C x - C y, x - y⟫_ℝ ≤ ‖C x - C y‖ * ‖x - y‖ := real_inner_le_norm _ _
      have hmul : (β : ℝ) * ‖C x - C y‖ ≤ ‖x - y‖ := by
        nlinarith [hc.trans hcs]
      exact (le_inv_mul_iff₀ hb_pos).mpr hmul

/-- Three-point cocoercivity bound: if $C$ is extended $\beta$-cocoercive with $\beta > 0$, then
$\langle r - x, C(u) - C(r) \rangle \le \frac{1}{4} \beta^{-1} \|x - u\|^2$ for all
$r, x, u \in E$. -/
theorem IsExtCocoercive.inner_sub_le_quarter_invBeta {β : ℝ≥0∞} {C : E → E} (hβ : 0 < β)
    (hC : IsExtCocoercive β C) (r x u : E) :
    ⟪r - x, C u - C r⟫_ℝ ≤ (4 : ℝ)⁻¹ * invBeta β * ‖x - u‖ ^ 2 := by
  rcases eq_or_ne β ⊤ with rfl | htop
  · have heq := (isExtCocoercive_top_iff.mp hC) u r
    simp [heq]
  · lift β to ℝ≥0 using htop
    have hb_pos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
    rw [invBeta_coe (by exact_mod_cast hβ.ne')]
    have hc : (β : ℝ) * ‖C u - C r‖ ^ 2 ≤ ⟪C u - C r, u - r⟫_ℝ :=
      (isExtCocoercive_coe_iff.mp hC) u r
    have hsplit : ⟪r - x, C u - C r⟫_ℝ = ⟪r - u, C u - C r⟫_ℝ + ⟪u - x, C u - C r⟫_ℝ := by
      rw [← inner_add_left]
      congr 1
      abel
    have h1 : ⟪r - u, C u - C r⟫_ℝ ≤ -((β : ℝ) * ‖C u - C r‖ ^ 2) := by
      have hneg : ⟪r - u, C u - C r⟫_ℝ = -⟪C u - C r, u - r⟫_ℝ := by
        rw [real_inner_comm, show r - u = -(u - r) by abel, inner_neg_right]
      linarith
    have h2 : ⟪u - x, C u - C r⟫_ℝ ≤ ‖x - u‖ * ‖C u - C r‖ := by
      calc ⟪u - x, C u - C r⟫_ℝ ≤ ‖u - x‖ * ‖C u - C r‖ := real_inner_le_norm _ _
        _ = ‖x - u‖ * ‖C u - C r‖ := by rw [norm_sub_rev]
    have hsq : 0 ≤ ((β : ℝ) * ‖C u - C r‖ - (2 : ℝ)⁻¹ * ‖x - u‖) ^ 2 := sq_nonneg _
    have hquad : -((β : ℝ) * ‖C u - C r‖ ^ 2) + ‖x - u‖ * ‖C u - C r‖ ≤
        (4 : ℝ)⁻¹ * (β : ℝ)⁻¹ * ‖x - u‖ ^ 2 := by
      have hident : (β : ℝ) * ((4 : ℝ)⁻¹ * (β : ℝ)⁻¹ * ‖x - u‖ ^ 2 -
          (-((β : ℝ) * ‖C u - C r‖ ^ 2) + ‖x - u‖ * ‖C u - C r‖)) =
          ((β : ℝ) * ‖C u - C r‖ - (2 : ℝ)⁻¹ * ‖x - u‖) ^ 2 := by
        have hb_ne : (β : ℝ) ≠ 0 := hb_pos.ne'
        field_simp [hb_ne]
        ring
      have hprod_nn : 0 ≤ (β : ℝ) * ((4 : ℝ)⁻¹ * (β : ℝ)⁻¹ * ‖x - u‖ ^ 2 -
          (-((β : ℝ) * ‖C u - C r‖ ^ 2) + ‖x - u‖ * ‖C u - C r‖)) := by
        rw [hident]
        exact hsq
      have hdiff_nn := nonneg_of_mul_nonneg_right hprod_nn hb_pos
      linarith
    linarith [hsplit, h1, h2, hquad]

end ExtCocoerciveProps

end ExtCocoercivity

/-! ### 2. Weighted Hilbert Product Space and Block Carriers -/

section WeightedHilbertProd

/-- Weighted product carrier $E \times F$ indexed by a scalar weight $\gamma \in \mathbb{R}$,
equipped when $\gamma > 0$ with the inner product
$\langle p, q \rangle_\gamma = \gamma \langle p_1, q_1 \rangle + \langle p_2, q_2 \rangle$. -/
@[ext]
structure WeightedHilbertProd (γ : ℝ) (E F : Type*) where
  /-- First coordinate in $E$. -/
  fst : E
  /-- Second coordinate in $F$. -/
  snd : F

section Algebraic

variable {γ : ℝ} {E F : Type*}

/-- Coordinatewise zero in `WeightedHilbertProd γ E F`. -/
instance [Zero E] [Zero F] : Zero (WeightedHilbertProd γ E F) :=
  ⟨⟨0, 0⟩⟩

@[simp]
theorem WeightedHilbertProd.fst_zero [Zero E] [Zero F] :
    (0 : WeightedHilbertProd γ E F).fst = 0 := rfl

@[simp]
theorem WeightedHilbertProd.snd_zero [Zero E] [Zero F] :
    (0 : WeightedHilbertProd γ E F).snd = 0 := rfl

/-- Coordinatewise addition in `WeightedHilbertProd γ E F`. -/
instance [Add E] [Add F] : Add (WeightedHilbertProd γ E F) :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

@[simp]
theorem WeightedHilbertProd.fst_add [Add E] [Add F] (p q : WeightedHilbertProd γ E F) :
    (p + q).fst = p.fst + q.fst := rfl

@[simp]
theorem WeightedHilbertProd.snd_add [Add E] [Add F] (p q : WeightedHilbertProd γ E F) :
    (p + q).snd = p.snd + q.snd := rfl

/-- Coordinatewise negation in `WeightedHilbertProd γ E F`. -/
instance [Neg E] [Neg F] : Neg (WeightedHilbertProd γ E F) :=
  ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

@[simp]
theorem WeightedHilbertProd.fst_neg [Neg E] [Neg F] (p : WeightedHilbertProd γ E F) :
    (-p).fst = -p.fst := rfl

@[simp]
theorem WeightedHilbertProd.snd_neg [Neg E] [Neg F] (p : WeightedHilbertProd γ E F) :
    (-p).snd = -p.snd := rfl

/-- Coordinatewise subtraction in `WeightedHilbertProd γ E F`. -/
instance [Sub E] [Sub F] : Sub (WeightedHilbertProd γ E F) :=
  ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

@[simp]
theorem WeightedHilbertProd.fst_sub [Sub E] [Sub F] (p q : WeightedHilbertProd γ E F) :
    (p - q).fst = p.fst - q.fst := rfl

@[simp]
theorem WeightedHilbertProd.snd_sub [Sub E] [Sub F] (p q : WeightedHilbertProd γ E F) :
    (p - q).snd = p.snd - q.snd := rfl

/-- Coordinatewise scalar multiplication by $M$ on `WeightedHilbertProd γ E F`. -/
instance {M : Type*} [SMul M E] [SMul M F] : SMul M (WeightedHilbertProd γ E F) :=
  ⟨fun c p ↦ ⟨c • p.fst, c • p.snd⟩⟩

@[simp]
theorem WeightedHilbertProd.fst_smul {M : Type*} [SMul M E] [SMul M F]
    (c : M) (p : WeightedHilbertProd γ E F) :
    (c • p).fst = c • p.fst := rfl

@[simp]
theorem WeightedHilbertProd.snd_smul {M : Type*} [SMul M E] [SMul M F]
    (c : M) (p : WeightedHilbertProd γ E F) :
    (c • p).snd = c • p.snd := rfl

/-- Additive commutative group structure on `WeightedHilbertProd γ E F`. -/
instance [AddCommGroup E] [AddCommGroup F] : AddCommGroup (WeightedHilbertProd γ E F) where
  add_assoc p q r := by ext <;> apply add_assoc
  zero_add p := by ext <;> apply zero_add
  add_zero p := by ext <;> apply add_zero
  nsmul := (· • ·)
  nsmul_zero p := by ext <;> apply zero_nsmul
  nsmul_succ n p := by ext <;> apply succ_nsmul
  zsmul := (· • ·)
  zsmul_zero' p := by ext <;> apply zero_zsmul
  zsmul_succ' n p := by ext <;> apply SubNegMonoid.zsmul_succ'
  zsmul_neg' n p := by ext <;> apply SubNegMonoid.zsmul_neg'
  sub_eq_add_neg p q := by ext <;> apply sub_eq_add_neg
  neg_add_cancel p := by ext <;> apply neg_add_cancel
  add_comm p q := by ext <;> apply add_comm

/-- Real vector space structure on `WeightedHilbertProd γ E F`. -/
instance [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :
    Module ℝ (WeightedHilbertProd γ E F) where
  one_smul p := by ext <;> apply one_smul
  mul_smul a b p := by ext <;> apply mul_smul
  smul_zero a := by ext <;> apply smul_zero
  smul_add a p q := by ext <;> apply smul_add
  add_smul a b p := by ext <;> apply add_smul
  zero_smul p := by ext <;> apply zero_smul

end Algebraic

section MetricAndInner

/-- Positive-definite $\gamma$-weighted inner product core on `WeightedHilbertProd γ E F` for
$\gamma > 0$. -/
noncomputable instance instInnerProductSpaceCoreWeightedHilbertProd (γ : ℝ) [hγ : Fact (0 < γ)]
    (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    InnerProductSpace.Core ℝ (WeightedHilbertProd γ E F) where
  inner p q := γ * ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ
  conj_inner_symm p q := by
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm q.fst p.fst, real_inner_comm q.snd p.snd]
  re_inner_nonneg p := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (mul_nonneg hγ.out.le real_inner_self_nonneg) real_inner_self_nonneg
  add_left p q r := by
    simp only [WeightedHilbertProd.fst_add, WeightedHilbertProd.snd_add, inner_add_left]
    ring
  smul_left p q c := by
    simp only [WeightedHilbertProd.fst_smul, WeightedHilbertProd.snd_smul, real_inner_smul_left,
      RCLike.conj_to_real]
    ring
  definite p hp := by
    have hγ_pos : 0 < γ := hγ.out
    have h1_nn : 0 ≤ γ * ⟪p.fst, p.fst⟫_ℝ := mul_nonneg hγ_pos.le real_inner_self_nonneg
    have h2_nn : 0 ≤ ⟪p.snd, p.snd⟫_ℝ := real_inner_self_nonneg
    have h1_zero : ⟪p.fst, p.fst⟫_ℝ = 0 := by
      have hm : γ * ⟪p.fst, p.fst⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left hγ_pos.ne'
    have h2_zero : ⟪p.snd, p.snd⟫_ℝ = 0 := by linarith
    ext
    · exact inner_self_eq_zero.mp h1_zero
    · exact inner_self_eq_zero.mp h2_zero

variable {γ : ℝ} [Fact (0 < γ)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Normed additive commutative group structure on `WeightedHilbertProd γ E F` induced by the
$\gamma$-weighted inner product for $\gamma > 0$. -/
noncomputable instance : NormedAddCommGroup (WeightedHilbertProd γ E F) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `WeightedHilbertProd γ E F` with
$\langle p, q \rangle_\gamma = \gamma \langle p_1, q_1 \rangle + \langle p_2, q_2 \rangle$. -/
noncomputable instance : InnerProductSpace ℝ (WeightedHilbertProd γ E F) :=
  InnerProductSpace.ofCore _

/-- Evaluation of the $\gamma$-weighted inner product on `WeightedHilbertProd γ E F`. -/
@[simp]
theorem inner_weightedHilbertProd_apply (p q : WeightedHilbertProd γ E F) :
    ⟪p, q⟫_ℝ = γ * ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ :=
  rfl

/-- Squared norm formula $\|p\|_\gamma^2 = \gamma \|p_1\|^2 + \|p_2\|^2$ on
`WeightedHilbertProd γ E F`. -/
theorem norm_weightedHilbertProd_sq (p : WeightedHilbertProd γ E F) :
    ‖p‖ ^ 2 = γ * ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedHilbertProd_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Norm formula $\|p\|_\gamma = \sqrt{\gamma \|p_1\|^2 + \|p_2\|^2}$ on
`WeightedHilbertProd γ E F`. -/
theorem norm_weightedHilbertProd_eq (p : WeightedHilbertProd γ E F) :
    ‖p‖ = √(γ * ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg p), norm_weightedHilbertProd_sq]

end MetricAndInner

section ExplicitMaps

variable (γ : ℝ) [Fact (0 < γ)] (E F : Type*)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Linear isometric equivalence between `WeightedHilbertProd γ E F` ($\gamma > 0$) and the
unweighted $L^2$-product `WithLp 2 (E × F)` via $(z, w) \mapsto (\sqrt{\gamma} z, w)$. -/
noncomputable def weightedHilbertProdEquiv :
    WeightedHilbertProd γ E F ≃ₗᵢ[ℝ] WithLp 2 (E × F) where
  toFun p := WithLp.toLp 2 (√γ • p.fst, p.snd)
  invFun u := ⟨(√γ)⁻¹ • u.ofLp.1, u.ofLp.2⟩
  map_add' p q := by
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    simp [smul_add]
  map_smul' c p := by
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    simp [smul_smul, mul_comm]
  left_inv p := by
    have hsq_ne : √γ ≠ 0 := (Real.sqrt_pos.mpr (Fact.out : 0 < γ)).ne'
    ext <;> simp [inv_smul_smul₀ hsq_ne]
  right_inv u := by
    have hsq_ne : √γ ≠ 0 := (Real.sqrt_pos.mpr (Fact.out : 0 < γ)).ne'
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    change (√γ • ((√γ)⁻¹ • u.ofLp.1), u.ofLp.2) = u.ofLp
    rw [smul_inv_smul₀ hsq_ne, Prod.mk.eta]
  norm_map' p := by
    have hγ_nn : 0 ≤ γ := (Fact.out : 0 < γ).le
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_weightedHilbertProd_sq]
    change ‖√γ • p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 = γ * ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hγ_nn]

/-- Continuous linear projection onto the first factor $E$ of `WeightedHilbertProd γ E F`. -/
noncomputable def WeightedHilbertProd.fstCLM :
    WeightedHilbertProd γ E F →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := WeightedHilbertProd.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (√γ)⁻¹
    fun p ↦ by
      have hγ_pos : 0 < γ := Fact.out
      have hsq_pos : 0 < √γ := Real.sqrt_pos.mpr hγ_pos
      have hle_sq : ‖p.fst‖ ^ 2 ≤ ((√γ)⁻¹ * ‖p‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hγ_pos.le, norm_weightedHilbertProd_sq]
        have hnn : 0 ≤ ‖p.snd‖ ^ 2 := sq_nonneg _
        have hmul : γ * ‖p.fst‖ ^ 2 ≤ γ * ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by linarith
        calc ‖p.fst‖ ^ 2 = γ⁻¹ * (γ * ‖p.fst‖ ^ 2) := by
              rw [inv_mul_cancel_left₀ hγ_pos.ne']
          _ ≤ γ⁻¹ * (γ * ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hγ_pos.le)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle_sq

/-- Continuous linear projection onto the second factor $F$ of `WeightedHilbertProd γ E F`. -/
noncomputable def WeightedHilbertProd.sndCLM :
    WeightedHilbertProd γ E F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := WeightedHilbertProd.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun p ↦ by
      rw [one_mul]
      have hγ_pos : 0 < γ := Fact.out
      have hle_sq : ‖p.snd‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [norm_weightedHilbertProd_sq]
        have hnn : 0 ≤ γ * ‖p.fst‖ ^ 2 := mul_nonneg hγ_pos.le (sq_nonneg _)
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq

private noncomputable def WeightedHilbertProd.inlCLM :
    E →L[ℝ] WeightedHilbertProd γ E F :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨z, 0⟩
      map_add' := fun z₁ z₂ ↦ by ext <;> simp
      map_smul' := fun c z ↦ by ext <;> simp }
    √γ
    fun z ↦ by
      have hγ_nn : 0 ≤ γ := (Fact.out : 0 < γ).le
      have hsq : ‖(⟨z, 0⟩ : WeightedHilbertProd γ E F)‖ ^ 2 = (√γ * ‖z‖) ^ 2 := by
        rw [norm_weightedHilbertProd_sq, mul_pow, Real.sq_sqrt hγ_nn]
        simp
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq.le

private noncomputable def WeightedHilbertProd.inrCLM :
    F →L[ℝ] WeightedHilbertProd γ E F :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨0, w⟩
      map_add' := fun w₁ w₂ ↦ by ext <;> simp
      map_smul' := fun c w ↦ by ext <;> simp }
    1
    fun w ↦ by
      rw [one_mul]
      have hsq : ‖(⟨0, w⟩ : WeightedHilbertProd γ E F)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [norm_weightedHilbertProd_sq]
        simp
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le

end ExplicitMaps

section ImplicitLemmas

variable {γ : ℝ} [Fact (0 < γ)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

@[simp]
theorem weightedHilbertProdEquiv_apply (p : WeightedHilbertProd γ E F) :
    weightedHilbertProdEquiv γ E F p = WithLp.toLp 2 (√γ • p.fst, p.snd) :=
  rfl

@[simp]
theorem weightedHilbertProdEquiv_symm_apply (u : WithLp 2 (E × F)) :
    (weightedHilbertProdEquiv γ E F).symm u = ⟨(√γ)⁻¹ • u.ofLp.1, u.ofLp.2⟩ :=
  rfl

/-- Completeness of `WeightedHilbertProd γ E F` when $E$ and $F$ are complete. -/
instance [CompleteSpace E] [CompleteSpace F] : CompleteSpace (WeightedHilbertProd γ E F) :=
  (weightedHilbertProdEquiv γ E F).toIsometryEquiv.completeSpace

@[simp]
theorem WeightedHilbertProd.fstCLM_apply (p : WeightedHilbertProd γ E F) :
    WeightedHilbertProd.fstCLM γ E F p = p.fst :=
  rfl

@[simp]
theorem WeightedHilbertProd.sndCLM_apply (p : WeightedHilbertProd γ E F) :
    WeightedHilbertProd.sndCLM γ E F p = p.snd :=
  rfl

private theorem WeightedHilbertProd.inlCLM_apply (z : E) :
    WeightedHilbertProd.inlCLM γ E F z = ⟨z, 0⟩ :=
  rfl

private theorem WeightedHilbertProd.inrCLM_apply (w : F) :
    WeightedHilbertProd.inrCLM γ E F w = ⟨0, w⟩ :=
  rfl

/-- Range boundedness in `WeightedHilbertProd γ E F` holds if and only if both coordinate sequences
have bounded range. -/
theorem isBounded_range_weightedHilbertProd_iff {α : Type*} {p : α → WeightedHilbertProd γ E F} :
    IsBounded (range p) ↔
      IsBounded (range fun k ↦ (p k).fst) ∧ IsBounded (range fun k ↦ (p k).snd) := by
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · have h1 := (WeightedHilbertProd.fstCLM γ E F).lipschitzWith.isBounded_image hp
      rwa [← range_comp, Function.comp_def] at h1
    · have h2 := (WeightedHilbertProd.sndCLM γ E F).lipschitzWith.isBounded_image hp
      rwa [← range_comp, Function.comp_def] at h2
  · rintro ⟨h1, h2⟩
    rw [isBounded_iff_forall_norm_le] at h1 h2 ⊢
    obtain ⟨C₁, hC₁⟩ := h1
    obtain ⟨C₂, hC₂⟩ := h2
    have hγ_pos : 0 < γ := Fact.out
    let M₁ : ℝ := max C₁ 0
    let M₂ : ℝ := max C₂ 0
    refine ⟨√γ * M₁ + M₂, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hn1 : ‖(p k).fst‖ ≤ M₁ := (hC₁ _ (mem_range_self k)).trans (le_max_left _ _)
    have hn2 : ‖(p k).snd‖ ≤ M₂ := (hC₂ _ (mem_range_self k)).trans (le_max_left _ _)
    have hM1_nn : 0 ≤ M₁ := le_max_right _ _
    have hM2_nn : 0 ≤ M₂ := le_max_right _ _
    have hsq_le : ‖p k‖ ^ 2 ≤ (√γ * M₁ + M₂) ^ 2 := by
      rw [norm_weightedHilbertProd_sq]
      have hsq1 : ‖(p k).fst‖ ^ 2 ≤ M₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (p k).fst]) hn1
      have hsq2 : ‖(p k).snd‖ ^ 2 ≤ M₂ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (p k).snd]) hn2
      have hγM : γ * M₁ ^ 2 = (√γ * M₁) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hγ_pos.le]
      have hcross : 0 ≤ 2 * (√γ * M₁) * M₂ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq1 hγ_pos.le]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- Weak convergence in `WeightedHilbertProd γ E F` holds if and only if both coordinate sequences
converge weakly in $E$ and $F$. -/
theorem tendsto_toWeakSpace_weightedHilbertProd_iff
    {p : ℕ → WeightedHilbertProd γ E F} {q : WeightedHilbertProd γ E F} :
    Tendsto (fun k ↦ toWeakSpace ℝ (WeightedHilbertProd γ E F) (p k))
        atTop (𝓝 (toWeakSpace ℝ (WeightedHilbertProd γ E F) q)) ↔
      Tendsto (fun k ↦ toWeakSpace ℝ E (p k).fst) atTop (𝓝 (toWeakSpace ℝ E q.fst)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ F (p k).snd) atTop (𝓝 (toWeakSpace ℝ F q.snd)) := by
  simp only [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h
    refine ⟨fun f ↦ ?_, fun g ↦ ?_⟩
    · simpa using h (f ∘L WeightedHilbertProd.fstCLM γ E F)
    · simpa using h (g ∘L WeightedHilbertProd.sndCLM γ E F)
  · rintro ⟨h1, h2⟩ φ
    have hdecomp : ∀ r : WeightedHilbertProd γ E F,
        φ r = (φ ∘L WeightedHilbertProd.inlCLM γ E F) r.fst +
          (φ ∘L WeightedHilbertProd.inrCLM γ E F) r.snd := fun r ↦ by
      have hr : r = WeightedHilbertProd.inlCLM γ E F r.fst +
          WeightedHilbertProd.inrCLM γ E F r.snd := by
        rw [WeightedHilbertProd.inlCLM_apply, WeightedHilbertProd.inrCLM_apply]
        ext <;> simp
      conv_lhs => rw [hr, map_add]
      rfl
    simp_rw [hdecomp]
    exact (h1 (φ ∘L WeightedHilbertProd.inlCLM γ E F)).add
      (h2 (φ ∘L WeightedHilbertProd.inrCLM γ E F))

end ImplicitLemmas

section BlockCarriers

universe u

/-- Dual-block $L^2$-product space $\mathcal{H}_1 \times \dots \times \mathcal{H}_{n-1}$ indexed by
`ι`. -/
abbrev PrimalSpace {ι : Type*} (H : ι → Type*) : Type _ :=
  PiLp 2 H

/-- Extended product space $\boldsymbol{\mathcal{H}} = \mathcal{H}_0 \times \prod_{i \in \iota}
\mathcal{H}_i$ endowed with the $\gamma$-weighted inner product. -/
abbrev ExtendedSpace {ι : Type*} (γ : ℝ) (H₀ : Type*) (H : ι → Type*) : Type _ :=
  WeightedHilbertProd γ H₀ (PrimalSpace H)

/-- Indexed family of block spaces over `Option ι`, sending `some i` to `H i` and `none` to the
distinguished last block $\mathcal{H}_n = \mathcal{H}_0$. -/
abbrev BlockSpace {ι : Type*} (H₀ : Type u) (H : ι → Type u) : Option ι → Type u :=
  fun b ↦ match b with
    | none => H₀
    | some i => H i

/-- Normed additive commutative group instance on `BlockSpace H₀ H b` for every
$b \in \mathrm{Option}\,\iota$. -/
instance instNormedAddCommGroupBlockSpace {ι : Type*}
    {H₀ : Type u} [NormedAddCommGroup H₀]
    {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] :
    ∀ b : Option ι, NormedAddCommGroup (BlockSpace H₀ H b)
  | none => inferInstanceAs (NormedAddCommGroup H₀)
  | some i => inferInstanceAs (NormedAddCommGroup (H i))

/-- Real inner product space instance on `BlockSpace H₀ H b` for every
$b \in \mathrm{Option}\,\iota$. -/
instance instInnerProductSpaceBlockSpace {ι : Type*}
    {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] :
    ∀ b : Option ι, InnerProductSpace ℝ (BlockSpace H₀ H b)
  | none => inferInstanceAs (InnerProductSpace ℝ H₀)
  | some i => inferInstanceAs (InnerProductSpace ℝ (H i))

/-- Completeness instance on `BlockSpace H₀ H b` when $H_0$ and every $H_i$ are complete. -/
instance instCompleteSpaceBlockSpace {ι : Type*}
    {H₀ : Type u} [NormedAddCommGroup H₀] [CompleteSpace H₀]
    {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, CompleteSpace (H i)] :
    ∀ b : Option ι, CompleteSpace (BlockSpace H₀ H b)
  | none => inferInstanceAs (CompleteSpace H₀)
  | some i => inferInstanceAs (CompleteSpace (H i))

/-- Weak convergence in `PiLp 2 H` over a finite index type `ι` is equivalent to coordinatewise
weak convergence in each factor `H i`. -/
theorem tendsto_toWeakSpace_piLp_iff {ι : Type*} [Finite ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {w : ℕ → PrimalSpace H} {w₀ : PrimalSpace H} :
    Tendsto (fun k ↦ toWeakSpace ℝ (PrimalSpace H) (w k))
        atTop (𝓝 (toWeakSpace ℝ (PrimalSpace H) w₀)) ↔
      ∀ i : ι, Tendsto (fun k ↦ toWeakSpace ℝ (H i) (w k i))
        atTop (𝓝 (toWeakSpace ℝ (H i) (w₀ i))) := by
  classical
  cases nonempty_fintype ι
  let singleCLM : ∀ i : ι, H i →L[ℝ] PrimalSpace H := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun a ↦ PiLp.single 2 i a
        map_add' := fun a b ↦ PiLp.single_add 2 i
        map_smul' := fun c a ↦ by
          ext j
          rcases eq_or_ne j i with rfl | hne
          · simp
          · simp [hne] }
      1
      fun a ↦ by
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
        change ∑ j : ι, ‖(PiLp.single 2 i a).ofLp j‖ ^ 2 ≤ ‖a‖ ^ 2
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
  simp only [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h i f
    simpa using h (f ∘L PiLp.proj (p := 2) (𝕜 := ℝ) (β := H) i)
  · intro h φ
    have hdecomp : ∀ u : PrimalSpace H,
        φ u = ∑ i : ι, (φ ∘L singleCLM i) (u i) := fun u ↦ by
      have hu : u = ∑ i : ι, singleCLM i (u i) := by
        ext j
        change u.ofLp j = (∑ i : ι, PiLp.single 2 i (u i)).ofLp j
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          exact PiLp.single_eq_of_ne' 2 hij (u i)
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      conv_lhs => rw [hu, map_sum]
      rfl
    simp_rw [hdecomp]
    have hcont : Continuous fun f : ι → ℝ ↦ ∑ i : ι, f i :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
    exact (hcont.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ h i (φ ∘L singleCLM i))

end BlockCarriers

end WeightedHilbertProd

end Papers.arxiv_2208_10680
