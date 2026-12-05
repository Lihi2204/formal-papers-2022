module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Franzoni's Fixed-Point-Free `C*`-Algebra Unit-Ball Automorphism

Formalizes Franzoni's example cited at the close of `arXiv:2210.16759v1` (`main.tex` lines
899–900): on the commutative `C*`-algebra `C(Metric.closedBall (0 : ℂ) 1, ℂ)` with the supremum
norm, the Möbius map `discAlgebraMoebius` is a biholomorphic automorphism of the open unit ball
with no fixed point anywhere in the closed unit ball.

## Main declarations
* `Papers.arxiv_2210_16759.discCoordMap`, `Papers.arxiv_2210_16759.discConjCoordMap`,
  `Papers.arxiv_2210_16759.discAlgebraMoebius`,
  `Papers.arxiv_2210_16759.isBiholomorphicOn_discAlgebraMoebius`,
  `Papers.arxiv_2210_16759.discAlgebraMoebius_no_fixedPoint_closedBall`

## Source correspondence
* Closing `C*`-algebra remark (`main.tex` lines 899–900): `discCoordMap`, `discConjCoordMap`,
  `discAlgebraMoebius`, `isBiholomorphicOn_discAlgebraMoebius`,
  `discAlgebraMoebius_no_fixedPoint_closedBall`.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2210_16759

/-! ### Franzoni's fixed-point-free `C*`-algebra unit-ball automorphism -/

section DiscAlgebraExample

/-- Coordinate inclusion `x ↦ x.1` on the closed unit disc as an element of the commutative
`C*`-algebra `C(Metric.closedBall (0 : ℂ) 1, ℂ)`. -/
def discCoordMap : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Definitional unfolding of `discCoordMap`. -/
lemma discCoordMap_def :
    discCoordMap = (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.closedBall (0 : ℂ) 1, ℂ)) :=
  by rfl

@[simp, grind =]
lemma discCoordMap_apply (x : Metric.closedBall (0 : ℂ) 1) :
    discCoordMap x = x.1 := by rfl

/-- Conjugate coordinate map `x ↦ star x.1` on the closed unit disc as an element of
`C(Metric.closedBall (0 : ℂ) 1, ℂ)`. -/
def discConjCoordMap : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun x ↦ star x.1, continuous_star.comp continuous_subtype_val⟩

/-- Definitional unfolding of `discConjCoordMap`. -/
lemma discConjCoordMap_def :
    discConjCoordMap =
      (⟨fun x ↦ star x.1, continuous_star.comp continuous_subtype_val⟩ :
        C(Metric.closedBall (0 : ℂ) 1, ℂ)) := by rfl

@[simp, grind =]
lemma discConjCoordMap_apply (x : Metric.closedBall (0 : ℂ) 1) :
    discConjCoordMap x = star x.1 := by rfl

/-- Franzoni's Möbius map `(f - (1 / 2) • z) * (1 - (1 / 2) • z̄ * f)⁻¹` on the commutative
`C*`-algebra `C(Metric.closedBall (0 : ℂ) 1, ℂ)` equipped with the supremum norm. -/
noncomputable def discAlgebraMoebius
    (f : C(Metric.closedBall (0 : ℂ) 1, ℂ)) : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
  (f - (1 / 2 : ℂ) • discCoordMap) * Ring.inverse (1 - (1 / 2 : ℂ) • discConjCoordMap * f)

/-- Definitional unfolding of `discAlgebraMoebius`. -/
lemma discAlgebraMoebius_def (f : C(Metric.closedBall (0 : ℂ) 1, ℂ)) :
    discAlgebraMoebius f =
      (f - (1 / 2 : ℂ) • discCoordMap) *
        Ring.inverse (1 - (1 / 2 : ℂ) • discConjCoordMap * f) := by rfl

private lemma one_sub_half_conj_mul_ne_zero
    {f : C(Metric.closedBall (0 : ℂ) 1, ℂ)}
    (hf : f ∈ Metric.closedBall (0 : C(Metric.closedBall (0 : ℂ) 1, ℂ)) 1)
    (x : Metric.closedBall (0 : ℂ) 1) :
    1 - (1 / 2 : ℂ) * star x.1 * f x ≠ 0 := by
  intro h0
  have hprod_eq : (1 / 2 : ℂ) * star x.1 * f x = 1 := (sub_eq_zero.mp h0).symm
  have hnorm_le : ‖(1 / 2 : ℂ) * star x.1 * f x‖ ≤ 1 / 2 := by
    have hx_le : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have hf_le : ‖f x‖ ≤ 1 := (f.norm_coe_le_norm x).trans (mem_closedBall_zero_iff.mp hf)
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_star]
    calc 1 / 2 * ‖x.1‖ * ‖f x‖ ≤ 1 / 2 * 1 * 1 := by gcongr
      _ = 1 / 2 := by norm_num
  rw [hprod_eq, norm_one] at hnorm_le; norm_num at hnorm_le

private lemma isUnit_denom_discAlgebraMoebius
    {f : C(Metric.closedBall (0 : ℂ) 1, ℂ)}
    (hf : f ∈ Metric.closedBall (0 : C(Metric.closedBall (0 : ℂ) 1, ℂ)) 1) :
    IsUnit (1 - (1 / 2 : ℂ) • discConjCoordMap * f) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro x; simpa [smul_eq_mul, mul_assoc] using one_sub_half_conj_mul_ne_zero hf x

/-- Pointwise evaluation formula for `discAlgebraMoebius` on the closed unit ball of
`C(Metric.closedBall (0 : ℂ) 1, ℂ)`. -/
@[simp, grind =]
theorem discAlgebraMoebius_apply
    {f : C(Metric.closedBall (0 : ℂ) 1, ℂ)}
    (hf : f ∈ Metric.closedBall (0 : C(Metric.closedBall (0 : ℂ) 1, ℂ)) 1)
    (x : Metric.closedBall (0 : ℂ) 1) :
    discAlgebraMoebius f x =
      (f x - (1 / 2 : ℂ) * x.1) / (1 - (1 / 2 : ℂ) * star x.1 * f x) := by
  have hev := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_denom_discAlgebraMoebius hf)) x
  simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
    ContinuousMap.smul_apply, discConjCoordMap_apply, smul_eq_mul] at hev
  have hinv : Ring.inverse (1 - (1 / 2 : ℂ) • discConjCoordMap * f) x =
      (1 - (1 / 2 : ℂ) * star x.1 * f x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hev)
  have hmul : discAlgebraMoebius f x =
      (f x - (1 / 2 : ℂ) * x.1) * Ring.inverse (1 - (1 / 2 : ℂ) • discConjCoordMap * f) x := rfl
  rw [hmul, hinv]
  change (f x - (1 / 2 : ℂ) * x.1) * (1 - (1 / 2 : ℂ) * star x.1 * f x)⁻¹ =
    (f x - (1 / 2 : ℂ) * x.1) / (1 - (1 / 2 : ℂ) * star x.1 * f x)
  rfl

/-- `discAlgebraMoebius` is a biholomorphic automorphism of the open unit ball of
`C(Metric.closedBall (0 : ℂ) 1, ℂ)`. -/
theorem isBiholomorphicOn_discAlgebraMoebius :
    Complex.IsBiholomorphicOn discAlgebraMoebius (Metric.ball 0 1) (Metric.ball 0 1) := by
  let A := C(Metric.closedBall (0 : ℂ) 1, ℂ)
  let G : A → A := fun g ↦
    (g + (1 / 2 : ℂ) • discCoordMap) * Ring.inverse (1 + (1 / 2 : ℂ) • discConjCoordMap * g)
  have hG_isUnit : ∀ {g : A}, g ∈ closedBall (0 : A) 1 →
      IsUnit (1 + (1 / 2 : ℂ) • discConjCoordMap * g) := fun {g} hg ↦ by
    have hneg : -g ∈ closedBall (0 : A) 1 := by
      rw [mem_closedBall_zero_iff] at hg ⊢; simpa using hg
    simpa [mul_neg, sub_neg_eq_add] using isUnit_denom_discAlgebraMoebius hneg
  have hconj_half : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    have h2 : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_natCast 2
    simpa only [one_div, h2] using map_inv₀ (starRingEnd ℂ) (2 : ℂ)
  have hG_apply : ∀ {g : A}, g ∈ closedBall (0 : A) 1 → ∀ x : closedBall (0 : ℂ) 1,
      G g x = (g x - (-(1 / 2 : ℂ) * x.1)) /
        (1 - starRingEnd ℂ (-(1 / 2 : ℂ) * x.1) * g x) := fun {g} hg x ↦ by
    have hev := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG_isUnit hg)) x
    have h1 : (1 + (1 / 2 : ℂ) * star x.1 * g x) *
        Ring.inverse (1 + (1 / 2 : ℂ) • discConjCoordMap * g) x = 1 := by
      simpa [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, discConjCoordMap_apply, smul_eq_mul, mul_assoc] using hev
    have hinv : Ring.inverse (1 + (1 / 2 : ℂ) • discConjCoordMap * g) x =
        (1 + (1 / 2 : ℂ) * star x.1 * g x)⁻¹ := eq_inv_of_mul_eq_one_right h1
    have hmul : G g x = (g x + (1 / 2 : ℂ) * x.1) *
        Ring.inverse (1 + (1 / 2 : ℂ) • discConjCoordMap * g) x := rfl
    rw [hmul, hinv]
    change (g x + (1 / 2 : ℂ) * x.1) * (1 + (1 / 2 : ℂ) * star x.1 * g x)⁻¹ =
      (g x - (-(1 / 2 : ℂ) * x.1)) / (1 - starRingEnd ℂ (-(1 / 2 : ℂ) * x.1) * g x)
    have hconj2 : starRingEnd ℂ (-(1 / 2 : ℂ) * x.1) = -(1 / 2 : ℂ) * star x.1 := by
      have hneg : (-(1 / 2 : ℂ) * x.1) = (-1 : ℂ) * ((1 / 2 : ℂ) * x.1) := by ring
      rw [hneg, map_mul, map_neg, map_one, map_mul, hconj_half, Complex.star_def]; ring
    have hrhs : (g x - (-(1 / 2 : ℂ) * x.1)) / (1 - starRingEnd ℂ (-(1 / 2 : ℂ) * x.1) * g x) =
        (g x - (-(1 / 2 : ℂ) * x.1)) * (1 - (-(1 / 2 : ℂ) * star x.1) * g x)⁻¹ := by
      rw [div_eq_mul_inv, hconj2]
    rw [hrhs]
    ring
  have ha_lt : ∀ x : closedBall (0 : ℂ) 1, ‖(1 / 2 : ℂ) * x.1‖ < 1 := fun x ↦ by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.mp x.2]
  have hF_diff : DifferentiableOn ℂ discAlgebraMoebius (ball 0 1) := fun f hf ↦ by
    have hu := isUnit_denom_discAlgebraMoebius (ball_subset_closedBall hf)
    have hd1 : DifferentiableAt ℂ (fun h : A ↦ h - (1 / 2 : ℂ) • discCoordMap) f :=
      differentiableAt_id.sub (differentiableAt_const ((1 / 2 : ℂ) • discCoordMap))
    have hd2 : DifferentiableAt ℂ (fun h : A ↦ 1 - (1 / 2 : ℂ) • discConjCoordMap * h) f :=
      (differentiableAt_const (1 : A)).sub
        ((differentiableAt_const ((1 / 2 : ℂ) • discConjCoordMap)).mul differentiableAt_id)
    exact (hd1.mul ((differentiableAt_inverse hu).comp f hd2)).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) := fun g hg ↦ by
    have hu := hG_isUnit (ball_subset_closedBall hg)
    have hd1 : DifferentiableAt ℂ (fun h : A ↦ h + (1 / 2 : ℂ) • discCoordMap) g :=
      differentiableAt_id.add (differentiableAt_const ((1 / 2 : ℂ) • discCoordMap))
    have hd2 : DifferentiableAt ℂ (fun h : A ↦ 1 + (1 / 2 : ℂ) • discConjCoordMap * h) g :=
      (differentiableAt_const (1 : A)).add
        ((differentiableAt_const ((1 / 2 : ℂ) • discConjCoordMap)).mul differentiableAt_id)
    exact (hd1.mul ((differentiableAt_inverse hu).comp g hd2)).differentiableWithinAt
  have hF_maps : MapsTo discAlgebraMoebius (ball 0 1) (ball 0 1) := fun f hf ↦ by
    rw [mem_ball_zero_iff] at hf ⊢
    rw [ContinuousMap.norm_lt_iff _ zero_lt_one]
    intro x
    rw [discAlgebraMoebius_apply (ball_subset_closedBall (mem_ball_zero_iff.mpr hf)) x]
    have hfx : f x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((f.norm_coe_le_norm x).trans_lt hf)
    have hmoeb := mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (ha_lt x) hfx)
    rw [map_mul, hconj_half] at hmoeb
    simpa [Complex.star_def] using hmoeb
  have hG_maps : MapsTo G (ball 0 1) (ball 0 1) := fun g hg ↦ by
    rw [mem_ball_zero_iff] at hg ⊢
    rw [ContinuousMap.norm_lt_iff _ zero_lt_one]
    intro x
    rw [hG_apply (ball_subset_closedBall (mem_ball_zero_iff.mpr hg)) x]
    have hgx : g x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((g.norm_coe_le_norm x).trans_lt hg)
    have hna : ‖-(1 / 2 : ℂ) * x.1‖ < 1 := by simpa only [neg_mul, norm_neg] using ha_lt x
    exact mem_ball_zero_iff.mp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna hgx)
  refine Complex.IsBiholomorphicOn.of_inv hF_diff hG_diff hF_maps hG_maps (fun f hf ↦ ?_)
    (fun g hg ↦ ?_)
  · ext x
    rw [hG_apply (ball_subset_closedBall (hF_maps hf)) x,
      discAlgebraMoebius_apply (ball_subset_closedBall hf) x]
    have hfx := mem_ball_zero_iff.mpr ((f.norm_coe_le_norm x).trans_lt (mem_ball_zero_iff.mp hf))
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (ha_lt x) hfx
    have hconj1 : starRingEnd ℂ ((1 / 2 : ℂ) * x.1) = (1 / 2 : ℂ) * star x.1 := by
      rw [map_mul, hconj_half, Complex.star_def]
    have hconj2 : starRingEnd ℂ (-(1 / 2 : ℂ) * x.1) = -(1 / 2 : ℂ) * star x.1 := by
      have hneg : (-(1 / 2 : ℂ) * x.1) = (-1 : ℂ) * ((1 / 2 : ℂ) * x.1) := by ring
      rw [hneg, map_mul, map_neg, map_one, hconj1]; ring
    have hna' : -(1 / 2 * x.1) = -(1 / 2 : ℂ) * x.1 := by ring
    rw [hconj2]; rw [hna'] at hinv; rw [hconj2, hconj1] at hinv
    exact hinv
  · ext x
    rw [discAlgebraMoebius_apply (ball_subset_closedBall (hG_maps hg)) x,
      hG_apply (ball_subset_closedBall hg) x]
    have hgx := mem_ball_zero_iff.mpr ((g.norm_coe_le_norm x).trans_lt (mem_ball_zero_iff.mp hg))
    have hna : ‖-(1 / 2 : ℂ) * x.1‖ < 1 := by simpa only [neg_mul, norm_neg] using ha_lt x
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna hgx
    have hna' : -(-(1 / 2 : ℂ) * x.1) = (1 / 2 : ℂ) * x.1 := by ring
    have hconj1 : starRingEnd ℂ ((1 / 2 : ℂ) * x.1) = (1 / 2 : ℂ) * star x.1 := by
      rw [map_mul, hconj_half, Complex.star_def]
    have hconj2 : starRingEnd ℂ (-(1 / 2 : ℂ) * x.1) = -(1 / 2 : ℂ) * star x.1 := by
      have hneg : (-(1 / 2 : ℂ) * x.1) = (-1 : ℂ) * ((1 / 2 : ℂ) * x.1) := by ring
      rw [hneg, map_mul, map_neg, map_one, hconj1]; ring
    rw [hna', hconj1] at hinv; exact hinv

/-- `discAlgebraMoebius` has no fixed point anywhere in the closed unit ball of
`C(Metric.closedBall (0 : ℂ) 1, ℂ)`. -/
theorem discAlgebraMoebius_no_fixedPoint_closedBall :
    ∀ f ∈ Metric.closedBall (0 : C(Metric.closedBall (0 : ℂ) 1, ℂ)) 1,
      discAlgebraMoebius f ≠ f := by
  intro f hf hfix
  have heq : ∀ x : closedBall (0 : ℂ) 1, star x.1 * (f x) ^ 2 = x.1 := fun x ↦ by
    have hx := DFunLike.congr_fun hfix x
    rw [discAlgebraMoebius_apply hf x] at hx
    have hmul := (div_eq_iff (one_sub_half_conj_mul_ne_zero hf x)).mp hx
    have h0 : 2 * (f x - (1 / 2 : ℂ) * x.1) -
        2 * (f x * (1 - (1 / 2 : ℂ) * star x.1 * f x)) = star x.1 * f x ^ 2 - x.1 := by ring
    have h2 := sub_eq_zero.mpr (congrArg ((2 : ℂ) * ·) hmul)
    exact sub_eq_zero.mp (h0.symm.trans h2)
  let x₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  have ht_le : ∀ n : ℕ, t n ≤ 1 := fun n ↦ by
    dsimp only [t]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have ht_tendsto : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let p₁ : ℕ → closedBall (0 : ℂ) 1 := fun n ↦
    ⟨(t n : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le]
      exact ht_le n⟩
  let p₂ : ℕ → closedBall (0 : ℂ) 1 := fun n ↦
    ⟨Complex.I * (t n : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (ht_pos n).le]
      exact ht_le n⟩
  have hp₁_sq : ∀ n : ℕ, (f (p₁ n)) ^ 2 = 1 := fun n ↦ by
    have h := heq (p₁ n)
    have htn : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
    change star (t n : ℂ) * (f (p₁ n)) ^ 2 = (t n : ℂ) at h
    rw [Complex.star_def, Complex.conj_ofReal] at h
    exact mul_left_cancel₀ htn (h.trans (mul_one _).symm)
  have hp₂_sq : ∀ n : ℕ, (f (p₂ n)) ^ 2 = -1 := fun n ↦ by
    have h := heq (p₂ n)
    have htn : Complex.I * (t n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ht_pos n).ne')
    change star (Complex.I * (t n : ℂ)) * (f (p₂ n)) ^ 2 = Complex.I * (t n : ℂ) at h
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_mul] at h
    have hneg : (Complex.I * (t n : ℂ)) * (-(f (p₂ n)) ^ 2) = (Complex.I * (t n : ℂ)) * 1 := by
      rw [mul_neg, mul_one]; exact h
    linear_combination -1 * mul_left_cancel₀ htn hneg
  have hp₁_lim : Tendsto p₁ atTop (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht_tendsto
  have hp₂_lim : Tendsto p₂ atTop (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    simpa [p₂, x₀] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_tendsto).const_mul Complex.I)
  have hsq_cont : Continuous (fun x : closedBall (0 : ℂ) 1 ↦ (f x) ^ 2) := f.continuous.pow 2
  have hf0_one := tendsto_nhds_unique (hsq_cont.continuousAt.tendsto.comp hp₁_lim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hp₁_sq n).symm))
  have hf0_neg_one := tendsto_nhds_unique (hsq_cont.continuousAt.tendsto.comp hp₂_lim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hp₂_sq n).symm))
  have h1 : (1 : ℂ) = -1 := hf0_one.symm.trans hf0_neg_one
  norm_num at h1

end DiscAlgebraExample

end Papers.arxiv_2210_16759
