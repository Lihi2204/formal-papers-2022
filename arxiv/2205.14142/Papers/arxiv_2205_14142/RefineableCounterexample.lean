module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_14142.Defs
import Papers.arxiv_2205_14142.Bregman
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexample to Literal Lemma 5.1 on a Non-Open, Non-Closed Convex Domain

This module constructs an explicit counterexample (`exists_admissible_refineable_convex`) showing
that Lemma 5.1 (`lem:refinable_inadmis`) of *Only Classical Parameterised States have Optimal
Measurements under Least Squares Loss* (`arXiv:2205.14142`) fails literally for a general
non-quadratic Bregman divergence on a non-open, non-closed convex parameter domain `Θ ⊆ ℝ²` when
the Bregman generator `g` does not extend as a Bregman generator to `closure Θ`.

Specifically, on the truncated open cone plus two boundary vertices
`coneTheta = {(x, t) ∈ ℝ² | |x| < t ≤ 1} ∪ {(-1, 1), (1, 1)}` with smooth strictly convex
generator `coneGen(x, t) = (1/2)(t + x²/t) + (1/10)(t² - x²)²`, the Bregman divergences
`B_{coneGen}((0, t), (±1, 1)) = (1/2) t + (1/10) t⁴` both tend to `0` as `t → 0⁺`. Consequently,
for the 3-level state family `coneRho` taking two non-orthogonal diagonal states at `(±1, 1)` on
the first two levels and `|2⟩⟨2|` elsewhere, the refineable rank-2/rank-1 projective Kraus
measurement `coneKraus` is in fact **optimal** (and hence **admissible**).

Compare with `refineable_inadmissible_of_closure` and `refineable_inadmissible_of_bregman_sep` in
`Admissibility`, which show that Lemma 5.1 holds on **arbitrary** convex `Θ ⊆ ℝ^N` whenever `g`
extends as a Bregman generator to `closure Θ` (or more generally whenever distinct parameters have
strictly positive two-point Bregman separation).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset Cslib.Quantum
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped ComplexOrder

/-- First boundary vertex `(-1, 1) ∈ ℝ²` of the truncated cone `coneTheta`. -/
@[expose] def coneU1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]

/-- Second boundary vertex `(1, 1) ∈ ℝ²` of the truncated cone `coneTheta`. -/
@[expose] def coneU2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Non-open, non-closed convex domain `{(x, t) ∈ ℝ² | |x| < t ≤ 1} ∪ {(-1, 1), (1, 1)}`. -/
@[expose] def coneTheta : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | (|z 0| < z 1 ∧ z 1 ≤ 1) ∨ z = coneU1 ∨ z = coneU2}

/-- Smooth strictly convex Bregman generator `g(x, t) = (1/2)(t + x²/t) + (1/10)(t² - x²)²` on
`coneTheta ⊆ {(x, t) | t > 0}`, whose Bregman divergences to `(±1, 1)` vanish simultaneously along
`(0, t)` as `t → 0⁺`. -/
@[expose] noncomputable def coneGen (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (z 1 + (z 0) ^ 2 / z 1) + (1 / 10) * ((z 1) ^ 2 - (z 0) ^ 2) ^ 2

/-- Gradient of `coneGen` on `{(x, t) | t ≠ 0}`. -/
@[expose] noncomputable def coneGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    z 0 / z 1 - (2 / 5) * z 0 * ((z 1) ^ 2 - (z 0) ^ 2),
    (1 / 2) * (1 - (z 0) ^ 2 / (z 1) ^ 2) + (2 / 5) * z 1 * ((z 1) ^ 2 - (z 0) ^ 2)]

/-- Qutrit (`Fin 3`) state family over `coneTheta`: two distinct mutually supported diagonal states
at `coneU1` and `coneU2` on the first two levels, and `|2⟩⟨2|` on the rest of `coneTheta`. -/
@[expose] noncomputable def coneRho (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℂ := by
  classical
  exact if z = coneU1 then Matrix.diagonal ![(2 / 3 : ℂ), (1 / 3 : ℂ), 0]
    else if z = coneU2 then Matrix.diagonal ![(1 / 3 : ℂ), (2 / 3 : ℂ), 0]
    else Matrix.diagonal ![0, 0, (1 : ℂ)]

/-- Refineable binary projective Kraus measurement on `Fin 3` separating `span{|0⟩, |1⟩}` from
`span{|2⟩}`. -/
@[expose] def coneKraus : KrausMeasurement (Fin 2) (Fin 3) where
  op := fun i => if i = 0 then Matrix.diagonal ![1, 1, 0] else Matrix.diagonal ![0, 0, 1]
  sum_conjTranspose_mul_self := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem coneU1_ne_coneU2 : coneU1 ≠ coneU2 := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simp [coneU1, coneU2] at h0
  norm_num at h0

private theorem inner_euclid2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private theorem coneTheta_bounds {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ coneTheta) :
    |z 0| ≤ z 1 ∧ 0 < z 1 ∧ z 1 ≤ 1 := by
  rcases hz with ⟨hlt, hle⟩ | rfl | rfl
  · exact ⟨hlt.le, lt_of_le_of_lt (abs_nonneg _) hlt, hle⟩
  · simp [coneU1]
  · simp [coneU2]

private theorem coneTheta_open_segment {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ coneTheta) (hq : q ∈ coneTheta) (hne : p ≠ q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    |(a • p + b • q) 0| < (a • p + b • q) 1 ∧ (a • p + b • q) 1 ≤ 1 := by
  obtain ⟨hp_abs, _, hp_le⟩ := coneTheta_bounds hp
  obtain ⟨hq_abs, _, hq_le⟩ := coneTheta_bounds hq
  have hr0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := rfl
  have hr1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hr0, hr1]
    rcases hp with ⟨hp_lt, _⟩ | rfl | rfl
    · calc |a * p 0 + b * q 0|
          ≤ |a * p 0| + |b * q 0| := abs_add_le _ _
        _ = a * |p 0| + b * |q 0| := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
        _ < a * p 1 + b * q 1 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp_lt ha)
              (mul_le_mul_of_nonneg_left hq_abs hb.le)
    · rcases hq with ⟨hq_lt, _⟩ | rfl | rfl
      · calc |a * coneU1 0 + b * q 0|
            ≤ |a * coneU1 0| + |b * q 0| := abs_add_le _ _
          _ = a * |coneU1 0| + b * |q 0| := by
              rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
          _ < a * coneU1 1 + b * q 1 :=
              add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp_abs ha.le)
                (mul_lt_mul_of_pos_left hq_lt hb)
      · exact absurd rfl hne
      · simp only [coneU1, coneU2, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_neg_one, mul_one]
        rw [abs_lt]
        constructor <;> linarith
    · rcases hq with ⟨hq_lt, _⟩ | rfl | rfl
      · calc |a * coneU2 0 + b * q 0|
            ≤ |a * coneU2 0| + |b * q 0| := abs_add_le _ _
          _ = a * |coneU2 0| + b * |q 0| := by
              rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
          _ < a * coneU2 1 + b * q 1 :=
              add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp_abs ha.le)
                (mul_lt_mul_of_pos_left hq_lt hb)
      · simp only [coneU1, coneU2, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_neg_one, mul_one]
        rw [abs_lt]
        constructor <;> linarith
      · exact absurd rfl hne
  · rw [hr1]
    calc a * p 1 + b * q 1 ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp_le ha.le)
            (mul_le_mul_of_nonneg_left hq_le hb.le)
      _ = 1 := by linarith

private theorem coneTheta_convex : Convex ℝ coneTheta := by
  intro p hp q hq a b ha hb hab
  by_cases hpq : p = q
  · subst hpq
    have hcomb : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
    rwa [hcomb]
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hq
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        simpa [hb0, ha1] using hp
      · exact Or.inl (coneTheta_open_segment hp hq hpq
          (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0)) hab)

private theorem coneGen_hasGradientAt {z : EuclideanSpace ℝ (Fin 2)} (hz1 : z 1 ≠ 0) :
    HasGradientAt coneGen (coneGrad z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 0) p0 z := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 1) p1 z := p1.hasFDerivAt
  have hinv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => (w 1)⁻¹)
      ((-(z 1 ^ 2)⁻¹) • p1) z :=
    (hasDerivAt_inv hz1).comp_hasFDerivAt z hp1
  have hdiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => (w 0) ^ 2 / w 1)
      ((z 0) ^ 2 • ((-(z 1 ^ 2)⁻¹) • p1) + (z 1)⁻¹ • ((2 • (z 0) ^ (2 - 1)) • p0)) z := by
    have hmul := (hp0.pow 2).mul hinv
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => div_eq_mul_inv _ _)
  have hraw :=
    ((hp1.add hdiv).const_mul (1 / 2 : ℝ)).add
      ((((hp1.pow 2).sub (hp0.pow 2)).pow 2).const_mul (1 / 10 : ℝ))
  refine hraw.congr_fderiv ?_
  ext h
  have hp0_h : p0 h = h 0 := rfl
  have hp1_h : p1 h = h 1 := rfl
  simp only [add_apply, sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    inner_euclid2, coneGrad, hp0_h, hp1_h, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Nat.reduceSub, pow_one, Pi.sub_apply]
  field_simp [hz1]
  ring

private theorem coneGrad_continuousOn : ContinuousOn coneGrad coneTheta := by
  have hc0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) => z 0) coneTheta :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
  have hc1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) => z 1) coneTheta :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn
  have hz1_ne : ∀ z ∈ coneTheta, z 1 ≠ 0 := fun z hz => (coneTheta_bounds hz).2.1.ne'
  have hg0 : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 2) =>
        z 0 / z 1 - (2 / 5) * z 0 * ((z 1) ^ 2 - (z 0) ^ 2)) coneTheta :=
    (hc0.div hc1 hz1_ne).sub
      ((continuousOn_const.mul hc0).mul ((hc1.pow 2).sub (hc0.pow 2)))
  have hg1 : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 2) =>
        (1 / 2) * (1 - (z 0) ^ 2 / (z 1) ^ 2) +
          (2 / 5) * z 1 * ((z 1) ^ 2 - (z 0) ^ 2)) coneTheta :=
    (continuousOn_const.mul
      (continuousOn_const.sub ((hc0.pow 2).div (hc1.pow 2)
        (fun z hz => pow_ne_zero 2 (hz1_ne z hz))))).add
      ((continuousOn_const.mul hc1).mul ((hc1.pow 2).sub (hc0.pow 2)))
  have hpi : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 2) =>
        (![z 0 / z 1 - (2 / 5) * z 0 * ((z 1) ^ 2 - (z 0) ^ 2),
          (1 / 2) * (1 - (z 0) ^ 2 / (z 1) ^ 2) +
            (2 / 5) * z 1 * ((z 1) ^ 2 - (z 0) ^ 2)] : Fin 2 → ℝ))
      coneTheta := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · simpa using hg0
    · simpa using hg1
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn hpi

/-- Strictly positive second directional derivative quadratic form of `coneGen` on the open
truncated cone `{|x| < t ≤ 1}`. -/
private theorem coneGen_hessian_pos {x t dx dt : ℝ}
    (hxt : |x| < t) (ht_le : t ≤ 1) (hd_ne : dx ≠ 0 ∨ dt ≠ 0) :
    0 < (1 / t - (2 / 5) * t ^ 2) * (dx - (x / t) * dt) ^ 2 +
      (6 / 5) * t ^ 2 * ((1 - (x / t) ^ 2) * dt - (x / t) * (dx - (x / t) * dt)) ^ 2 := by
  have ht_pos : 0 < t := lt_of_le_of_lt (abs_nonneg _) hxt
  let u : ℝ := x / t
  let w : ℝ := dx - u * dt
  have hu_abs : |u| < 1 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos ht_pos, div_lt_one ht_pos]
    exact hxt
  have h1u2_pos : 0 < 1 - u ^ 2 := by
    have hsq : u ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u, hu_abs]
    linarith
  have hc1_pos : 0 < 1 / t - (2 / 5) * t ^ 2 := by
    have h1t : 1 ≤ 1 / t := (one_le_div ht_pos).mpr ht_le
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    linarith
  have hc2_pos : 0 < (6 / 5 : ℝ) * t ^ 2 := by positivity
  have hterm1_nn : 0 ≤ (1 / t - (2 / 5) * t ^ 2) * w ^ 2 :=
    mul_nonneg hc1_pos.le (sq_nonneg w)
  have hterm2_nn : 0 ≤ (6 / 5) * t ^ 2 * ((1 - u ^ 2) * dt - u * w) ^ 2 :=
    mul_nonneg hc2_pos.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have ht1_z : (1 / t - (2 / 5) * t ^ 2) * w ^ 2 = 0 := by linarith
  have ht2_z : (6 / 5) * t ^ 2 * ((1 - u ^ 2) * dt - u * w) ^ 2 = 0 := by linarith
  have hw0 : w = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1_z).resolve_left hc1_pos.ne')
  have h2z : (1 - u ^ 2) * dt - u * w = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2_z).resolve_left hc2_pos.ne')
  rw [hw0, mul_zero, sub_zero] at h2z
  have hdt0 : dt = 0 := (mul_eq_zero.mp h2z).resolve_left h1u2_pos.ne'
  have hdx0 : dx = 0 := by dsimp only [w] at hw0; rw [hdt0, mul_zero, sub_zero] at hw0; exact hw0
  rcases hd_ne with h | h <;> exact h (by assumption)

private theorem coneGen_strictConvexOn : StrictConvexOn ℝ coneTheta coneGen := by
  refine ⟨coneTheta_convex, fun p hp q hq hne a b ha hb hab => ?_⟩
  let d : EuclideanSpace ℝ (Fin 2) := q - p
  have hd_ne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp hall.1).symm
    · exact (sub_eq_zero.mp hall.2).symm
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => p + s • d
  have hγ_eq : ∀ s : ℝ, γ s = (1 - s) • p + s • q := fun s => by
    dsimp only [γ, d]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hγ_t_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s) 1 := fun s hs => by
    rw [hγ_eq s]
    change 0 < (1 - s) * p 1 + s * q 1
    obtain ⟨_, hp1, _⟩ := coneTheta_bounds hp
    obtain ⟨_, hq1, _⟩ := coneTheta_bounds hq
    by_cases hs0 : s = 0
    · rw [hs0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hp1.le)
        (mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hq1)
  let φ : ℝ → ℝ := fun s => coneGen (γ s)
  let ψ : ℝ → ℝ := fun s => inner ℝ (coneGrad (γ s)) d
  let qForm : ℝ → ℝ := fun s =>
    (1 / (γ s) 1 - (2 / 5) * ((γ s) 1) ^ 2) * (d 0 - ((γ s) 0 / (γ s) 1) * d 1) ^ 2 +
      (6 / 5) * ((γ s) 1) ^ 2 *
        ((1 - ((γ s) 0 / (γ s) 1) ^ 2) * d 1 -
          ((γ s) 0 / (γ s) 1) * (d 0 - ((γ s) 0 / (γ s) 1) * d 1)) ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ s) s := fun s hs => by
    have hg := (coneGen_hasGradientAt (hγ_t_pos s hs).ne').hasFDerivAt
    have hγd : HasDerivAt γ d s := by
      have h1 : HasDerivAt (fun x : ℝ => p + x • d) (0 + (1 : ℝ) • d) s :=
        (hasDerivAt_const s p).add ((hasDerivAt_id s).smul_const d)
      simpa only [zero_add, one_smul] using h1
    have hcomp := hg.comp_hasDerivAt s hγd
    simpa only [φ, ψ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (qForm s) s := fun s hs => by
    have ht_ne : (γ s) 1 ≠ 0 := (hγ_t_pos s hs).ne'
    have hx : HasDerivAt (fun u : ℝ => (γ u) 0) (d 0) s := by
      have hfn : (fun u : ℝ => (γ u) 0) = fun u => p 0 + u * d 0 := by
        ext u; rfl
      rw [hfn]
      simpa using ((hasDerivAt_id s).mul_const (d 0)).const_add (p 0)
    have ht : HasDerivAt (fun u : ℝ => (γ u) 1) (d 1) s := by
      have hfn : (fun u : ℝ => (γ u) 1) = fun u => p 1 + u * d 1 := by
        ext u; rfl
      rw [hfn]
      simpa using ((hasDerivAt_id s).mul_const (d 1)).const_add (p 1)
    have hψ_eq : ψ = fun u =>
        ((γ u) 0 / (γ u) 1 - (2 / 5) * (γ u) 0 * (((γ u) 1) ^ 2 - ((γ u) 0) ^ 2)) * d 0 +
          ((1 / 2) * (1 - ((γ u) 0) ^ 2 / ((γ u) 1) ^ 2) +
            (2 / 5) * (γ u) 1 * (((γ u) 1) ^ 2 - ((γ u) 0) ^ 2)) * d 1 := by
      ext u
      simp only [ψ, inner_euclid2, coneGrad, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hψ_eq]
    have hraw :=
      ((((hx.div ht ht_ne).sub
        ((hx.const_mul (2 / 5 : ℝ)).mul ((ht.pow 2).sub (hx.pow 2)))).mul_const (d 0)).add
      (((((hasDerivAt_const s (1 : ℝ)).sub
        ((hx.pow 2).div (ht.pow 2) (pow_ne_zero 2 ht_ne))).const_mul (1 / 2 : ℝ)).add
        ((ht.const_mul (2 / 5 : ℝ)).mul ((ht.pow 2).sub (hx.pow 2)))).mul_const (d 1)))
    refine hraw.congr_deriv ?_
    simp only [qForm, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [ht_ne]
    ring
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
  have hb_lt1 : b < 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ ψ hb
    (hφ_cont.mono (Set.Icc_subset_Icc_right hb_lt1.le))
    (fun s hs => hφ_deriv s ⟨hs.1.le, hs.2.le.trans hb_lt1.le⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ ψ hb_lt1
    (hφ_cont.mono (Set.Icc_subset_Icc_left hb.le))
    (fun s hs => hφ_deriv s ⟨hb.le.trans hs.1.le, hs.2.le⟩)
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨c₃, hc₃, hslope₃⟩ := exists_hasDerivAt_eq_slope ψ qForm hc12
    (hψ_cont.mono (Set.Icc_subset_Icc hc₁.1.le hc₂.2.le))
    (fun s hs => hψ_deriv s ⟨hc₁.1.le.trans hs.1.le, hs.2.le.trans hc₂.2.le⟩)
  have hc₃_pos : 0 < c₃ := hc₁.1.trans hc₃.1
  have hc₃_lt1 : c₃ < 1 := hc₃.2.trans hc₂.2
  have hγc₃ := coneTheta_open_segment hp hq hne (sub_pos.mpr hc₃_lt1) hc₃_pos (by ring)
  rw [← hγ_eq c₃] at hγc₃
  have hq_pos : 0 < qForm c₃ := coneGen_hessian_pos hγc₃.1 hγc₃.2 hd_ne
  have hψ_lt : ψ c₁ < ψ c₂ := by
    have hpos : 0 < (ψ c₂ - ψ c₁) / (c₂ - c₁) := by rw [← hslope₃]; exact hq_pos
    have hdiff : 0 < ψ c₂ - ψ c₁ := (div_pos_iff_of_pos_right (sub_pos.mpr hc12)).mp hpos
    linarith
  rw [hslope₁, hslope₂, sub_zero] at hψ_lt
  have hmul := mul_lt_mul_of_pos_right hψ_lt (mul_pos hb (sub_pos.mpr hb_lt1))
  have hlhs : (φ b - φ 0) / b * (b * (1 - b)) = (1 - b) * (φ b - φ 0) := by
    field_simp [hb.ne']
  have hrhs : (φ 1 - φ b) / (1 - b) * (b * (1 - b)) = b * (φ 1 - φ b) := by
    field_simp [(sub_pos.mpr hb_lt1).ne']
  rw [hlhs, hrhs] at hmul
  have hφ0 : φ 0 = coneGen p := by simp [φ, γ]
  have hφ1 : φ 1 = coneGen q := by simp [φ, γ, d]
  have hφb : φ b = coneGen (a • p + b • q) := by
    dsimp only [φ]
    rw [hγ_eq b, ha_eq]
  rw [hφ0, hφ1, hφb] at hmul
  simp only [smul_eq_mul]
  rw [ha_eq] at hmul ⊢
  linarith

private theorem isBregmanGenerator_coneGen : IsBregmanGenerator coneTheta coneGen coneGrad :=
  ⟨coneTheta_convex, coneGen_strictConvexOn,
    fun _ hz => coneGen_hasGradientAt (coneTheta_bounds hz).2.1.ne', coneGrad_continuousOn⟩

private theorem coneRho_densityMatrix : ∀ θ ∈ coneTheta, IsDensityMatrix (coneRho θ) := by
  intro θ _
  classical
  simp only [coneRho]
  split_ifs
  · refine ⟨Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
    · fin_cases i <;> exact Complex.le_def.mpr (by norm_num)
    · simp only [Matrix.trace_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  · refine ⟨Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
    · fin_cases i <;> exact Complex.le_def.mpr (by norm_num)
    · simp only [Matrix.trace_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  · refine ⟨Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
    · fin_cases i <;> simp
    · simp only [Matrix.trace_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num

private theorem coneRho_u1 : coneRho coneU1 = Matrix.diagonal ![(2 / 3 : ℂ), (1 / 3 : ℂ), 0] := by
  classical simp [coneRho]

private theorem coneRho_u2 : coneRho coneU2 = Matrix.diagonal ![(1 / 3 : ℂ), (2 / 3 : ℂ), 0] := by
  classical simp [coneRho, coneU1_ne_coneU2.symm]

private theorem coneRho_other {θ : EuclideanSpace ℝ (Fin 2)} (h1 : θ ≠ coneU1) (h2 : θ ≠ coneU2) :
    coneRho θ = Matrix.diagonal ![0, 0, (1 : ℂ)] := by
  classical simp [coneRho, h1, h2]

private theorem coneKraus_prob_u1 :
    coneKraus.toPOVM.densityProb (coneRho coneU1) 0 = 1 ∧
      coneKraus.toPOVM.densityProb (coneRho coneU1) 1 = 0 := by
  rw [coneRho_u1]
  constructor
  · simp [POVM.densityProb, KrausMeasurement.toPOVM_effect, coneKraus,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]
    norm_num
  · simp [POVM.densityProb, KrausMeasurement.toPOVM_effect, coneKraus,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]

private theorem coneKraus_prob_u2 :
    coneKraus.toPOVM.densityProb (coneRho coneU2) 0 = 1 ∧
      coneKraus.toPOVM.densityProb (coneRho coneU2) 1 = 0 := by
  rw [coneRho_u2]
  constructor
  · simp [POVM.densityProb, KrausMeasurement.toPOVM_effect, coneKraus,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]
    norm_num
  · simp [POVM.densityProb, KrausMeasurement.toPOVM_effect, coneKraus,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]

private theorem coneKraus_prob_other {θ : EuclideanSpace ℝ (Fin 2)}
    (h1 : θ ≠ coneU1) (h2 : θ ≠ coneU2) :
    coneKraus.toPOVM.densityProb (coneRho θ) 0 = 0 ∧
      coneKraus.toPOVM.densityProb (coneRho θ) 1 = 1 := by
  rw [coneRho_other h1 h2]
  constructor <;>
    simp [POVM.densityProb, KrausMeasurement.toPOVM_effect, coneKraus,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]

private theorem bregmanDiv_coneGen_vertical (t : ℝ) :
    bregmanDiv coneGen coneGrad (WithLp.toLp 2 ![0, t]) coneU1 = (1 / 2) * t + (1 / 10) * t ^ 4 ∧
      bregmanDiv coneGen coneGrad (WithLp.toLp 2 ![0, t]) coneU2 =
        (1 / 2) * t + (1 / 10) * t ^ 4 := by
  constructor <;>
  · simp only [bregmanDiv, coneGen, coneGrad, coneU1, coneU2, inner_euclid2,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private theorem densityProb_coneU2_le_two_mul {n : ℕ} (F : POVM (Fin n) (Fin 3)) (b : Fin n) :
    F.densityProb (coneRho coneU2) b ≤ 2 * F.densityProb (coneRho coneU1) b := by
  have hpsd : Matrix.PosSemidef (Matrix.diagonal ![(1 : ℂ), 0, 0]) :=
    Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp
  have hnn : 0 ≤ F.densityProb (Matrix.diagonal ![(1 : ℂ), 0, 0]) b := F.densityProb_nonneg hpsd b
  have hlin : 2 * F.densityProb (coneRho coneU1) b - F.densityProb (coneRho coneU2) b =
      F.densityProb (Matrix.diagonal ![(1 : ℂ), 0, 0]) b := by
    rw [coneRho_u1, coneRho_u2]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [POVM.densityProb, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_ne_one, one_ne_zero, h02, h12, h20, h21,
      ↓reduceIte, mul_zero, zero_add, add_zero, Complex.add_re, Complex.mul_re,
      Complex.one_re, Complex.one_im]
    norm_num
    ring
  linarith

private theorem densityProb_coneU1_le_two_mul {n : ℕ} (F : POVM (Fin n) (Fin 3)) (b : Fin n) :
    F.densityProb (coneRho coneU1) b ≤ 2 * F.densityProb (coneRho coneU2) b := by
  have hpsd : Matrix.PosSemidef (Matrix.diagonal ![0, (1 : ℂ), 0]) :=
    Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp
  have hnn : 0 ≤ F.densityProb (Matrix.diagonal ![0, (1 : ℂ), 0]) b := F.densityProb_nonneg hpsd b
  have hlin : 2 * F.densityProb (coneRho coneU2) b - F.densityProb (coneRho coneU1) b =
      F.densityProb (Matrix.diagonal ![0, (1 : ℂ), 0]) b := by
    rw [coneRho_u1, coneRho_u2]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [POVM.densityProb, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_ne_one, one_ne_zero, h02, h12, h20, h21,
      ↓reduceIte, mul_zero, zero_add, add_zero, Complex.add_re, Complex.mul_re,
      Complex.one_re, Complex.one_im]
    norm_num
    ring
  linarith

/-- **Counterexample to literal Lemma 5.1 (`lem:refinable_inadmis`) on a non-open, non-closed
convex domain**: on the convex domain `coneTheta ⊆ ℝ²` with the smooth strictly convex Bregman
generator `coneGen` (whose gradient does not extend continuously to `closure coneTheta`), the
refineable qutrit projective Kraus measurement `coneKraus` is in fact **optimal** (hence
**admissible**). -/
theorem exists_admissible_refineable_convex :
    Convex ℝ coneTheta ∧
    IsBregmanGenerator coneTheta coneGen coneGrad ∧
    (∀ θ ∈ coneTheta, IsDensityMatrix (coneRho θ)) ∧
    coneU1 ∈ coneTheta ∧ coneU2 ∈ coneTheta ∧ coneRho coneU1 ≠ coneRho coneU2 ∧
    IsRefineable coneRho coneTheta coneKraus ∧
    IsOptimalMeasurement coneRho coneTheta (bregmanDiv coneGen coneGrad) coneKraus.toPOVM ∧
    IsAdmissibleMeasurement coneRho coneTheta (bregmanDiv coneGen coneGrad) coneKraus.toPOVM := by
  have hg := isBregmanGenerator_coneGen
  have hu1_mem : coneU1 ∈ coneTheta := Or.inr (Or.inl rfl)
  have hu2_mem : coneU2 ∈ coneTheta := Or.inr (Or.inr rfl)
  have hrho_ne : coneRho coneU1 ≠ coneRho coneU2 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [coneRho_u1, coneRho_u2] at h00
    simp at h00
    norm_num at h00
  have hpost1 : coneKraus.postState (coneRho coneU1) 0 = coneRho coneU1 := by
    ext a b
    rw [KrausMeasurement.postState_eq, coneKraus_prob_u1.1, coneRho_u1]
    simp only [coneKraus, ↓reduceIte, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.smul_apply, Matrix.diagonal_apply]
    fin_cases a <;> fin_cases b <;> norm_num
  have hpost2 : coneKraus.postState (coneRho coneU2) 0 = coneRho coneU2 := by
    ext a b
    rw [KrausMeasurement.postState_eq, coneKraus_prob_u2.1, coneRho_u2]
    simp only [coneKraus, ↓reduceIte, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.smul_apply, Matrix.diagonal_apply]
    fin_cases a <;> fin_cases b <;> norm_num
  have href : IsRefineable coneRho coneTheta coneKraus :=
    ⟨0, coneU1, coneU2, hu1_mem, hu2_mem, by rw [coneKraus_prob_u1.1]; norm_num,
      by rw [coneKraus_prob_u2.1]; norm_num, by rw [hpost1, hpost2]; exact hrho_ne⟩
  have hopt :
      IsOptimalMeasurement coneRho coneTheta (bregmanDiv coneGen coneGrad) coneKraus.toPOVM := by
    intro n F estF hF
    let σ₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 0, (1 : ℂ)]
    have hσ₀ : IsDensityMatrix σ₀ := by
      refine ⟨Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp, ?_⟩
      simp [σ₀, Fin.sum_univ_three]
    let q : Fin n → ℝ := fun b => F.densityProb σ₀ b
    have hq_nn : ∀ b, 0 ≤ q b := fun b => F.densityProb_nonneg hσ₀.posSemidef b
    have hq_sum : ∑ b, q b = 1 := by
      simp only [q, F.sum_densityProb, hσ₀.trace_eq_one, Complex.one_re]
    let y₁ : EuclideanSpace ℝ (Fin 2) := ∑ b, q b • estF b
    have hy₁_mem : y₁ ∈ coneTheta :=
      coneTheta_convex.sum_mem (fun b _ => hq_nn b) hq_sum (fun b _ => hF b)
    let r₁ : ℝ := quantumRisk coneRho (bregmanDiv coneGen coneGrad) F estF coneU1
    let r₂ : ℝ := quantumRisk coneRho (bregmanDiv coneGen coneGrad) F estF coneU2
    have hr₁_nn : 0 ≤ r₁ := by
      dsimp only [r₁]; rw [quantumRisk_eq_sum]
      exact Finset.sum_nonneg fun b _ => mul_nonneg
        (F.densityProb_nonneg (coneRho_densityMatrix coneU1 hu1_mem).posSemidef b)
        (bregmanDiv_nonneg hg (hF b) hu1_mem)
    have hr₂_nn : 0 ≤ r₂ := by
      dsimp only [r₂]; rw [quantumRisk_eq_sum]
      exact Finset.sum_nonneg fun b _ => mul_nonneg
        (F.densityProb_nonneg (coneRho_densityMatrix coneU2 hu2_mem).posSemidef b)
        (bregmanDiv_nonneg hg (hF b) hu2_mem)
    have hy₀_ex : ∃ y₀ ∈ coneTheta,
        bregmanDiv coneGen coneGrad y₀ coneU1 ≤ r₁ ∧
          bregmanDiv coneGen coneGrad y₀ coneU2 ≤ r₂ := by
      by_cases hr1 : r₁ = 0
      · refine ⟨coneU1, hu1_mem, by rw [bregmanDiv_self, hr1], ?_⟩
        have hae : ∀ b : Fin n, 0 < F.densityProb (coneRho coneU1) b → estF b = coneU1 := by
          intro b hpos
          have hsum0 : ∑ k : Fin n,
              F.densityProb (coneRho coneU1) k *
                bregmanDiv coneGen coneGrad (estF k) coneU1 = 0 := by
            simpa only [r₁, quantumRisk_eq_sum] using hr1
          have hterm0 : F.densityProb (coneRho coneU1) b *
              bregmanDiv coneGen coneGrad (estF b) coneU1 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg
              (F.densityProb_nonneg (coneRho_densityMatrix coneU1 hu1_mem).posSemidef k)
              (bregmanDiv_nonneg hg (hF k) hu1_mem)).mp hsum0 b (Finset.mem_univ b)
          have hB0 : bregmanDiv coneGen coneGrad (estF b) coneU1 = 0 :=
            (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
          exact (bregmanDiv_eq_zero_iff hg (hF b) hu1_mem).mp hB0
        have heq_r2 : r₂ = bregmanDiv coneGen coneGrad coneU1 coneU2 := by
          dsimp only [r₂]
          rw [quantumRisk_eq_sum]
          have hcongr : ∑ b : Fin n,
                F.densityProb (coneRho coneU2) b * bregmanDiv coneGen coneGrad (estF b) coneU2 =
              ∑ b : Fin n,
                F.densityProb (coneRho coneU2) b * bregmanDiv coneGen coneGrad coneU1 coneU2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hp2 : F.densityProb (coneRho coneU2) b = 0
            · simp [hp2]
            · have hp2_pos : 0 < F.densityProb (coneRho coneU2) b :=
                lt_of_le_of_ne
                  (F.densityProb_nonneg (coneRho_densityMatrix coneU2 hu2_mem).posSemidef b)
                  (Ne.symm hp2)
              have hp1_pos : 0 < F.densityProb (coneRho coneU1) b := by
                linarith [densityProb_coneU2_le_two_mul F b]
              rw [hae b hp1_pos]
          rw [hcongr, ← Finset.sum_mul, F.sum_densityProb,
            (coneRho_densityMatrix coneU2 hu2_mem).trace_eq_one, Complex.one_re, one_mul]
        linarith
      · by_cases hr2 : r₂ = 0
        · refine ⟨coneU2, hu2_mem, ?_, by rw [bregmanDiv_self, hr2]⟩
          have hae : ∀ b : Fin n, 0 < F.densityProb (coneRho coneU2) b → estF b = coneU2 := by
            intro b hpos
            have hsum0 : ∑ k : Fin n,
                F.densityProb (coneRho coneU2) k * bregmanDiv coneGen coneGrad (estF k) coneU2 =
                  0 := by
              simpa only [r₂, quantumRisk_eq_sum] using hr2
            have hterm0 : F.densityProb (coneRho coneU2) b *
                bregmanDiv coneGen coneGrad (estF b) coneU2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg
                (F.densityProb_nonneg (coneRho_densityMatrix coneU2 hu2_mem).posSemidef k)
                (bregmanDiv_nonneg hg (hF k) hu2_mem)).mp hsum0 b (Finset.mem_univ b)
            have hB0 : bregmanDiv coneGen coneGrad (estF b) coneU2 = 0 :=
              (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
            exact (bregmanDiv_eq_zero_iff hg (hF b) hu2_mem).mp hB0
          have heq_r1 : r₁ = bregmanDiv coneGen coneGrad coneU2 coneU1 := by
            dsimp only [r₁]
            rw [quantumRisk_eq_sum]
            have hcongr : ∑ b : Fin n,
                  F.densityProb (coneRho coneU1) b * bregmanDiv coneGen coneGrad (estF b) coneU1 =
                ∑ b : Fin n,
                  F.densityProb (coneRho coneU1) b * bregmanDiv coneGen coneGrad coneU2 coneU1 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hp1 : F.densityProb (coneRho coneU1) b = 0
              · simp [hp1]
              · have hp1_pos : 0 < F.densityProb (coneRho coneU1) b :=
                  lt_of_le_of_ne
                    (F.densityProb_nonneg (coneRho_densityMatrix coneU1 hu1_mem).posSemidef b)
                    (Ne.symm hp1)
                have hp2_pos : 0 < F.densityProb (coneRho coneU2) b := by
                  linarith [densityProb_coneU1_le_two_mul F b]
                rw [hae b hp2_pos]
            rw [hcongr, ← Finset.sum_mul, F.sum_densityProb,
              (coneRho_densityMatrix coneU1 hu1_mem).trace_eq_one, Complex.one_re, one_mul]
          linarith
        · have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr₁_nn (Ne.symm hr1)
          have hr2_pos : 0 < r₂ := lt_of_le_of_ne hr₂_nn (Ne.symm hr2)
          let t : ℝ := min 1 (min r₁ r₂)
          have ht_pos : 0 < t := lt_min zero_lt_one (lt_min hr1_pos hr2_pos)
          have ht_le1 : t ≤ 1 := min_le_left _ _
          have ht_r1 : t ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
          have ht_r2 : t ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
          have hmem : WithLp.toLp 2 ![0, t] ∈ coneTheta :=
            Or.inl ⟨by simpa using ht_pos, by simpa using ht_le1⟩
          have ht4_le : t ^ 4 ≤ t := by
            have h1 : t ^ 2 ≤ t := by nlinarith
            have h2 : t ^ 3 ≤ t := by nlinarith
            nlinarith
          have hbd := bregmanDiv_coneGen_vertical t
          refine ⟨WithLp.toLp 2 ![0, t], hmem, ?_, ?_⟩
          · rw [hbd.1]; linarith
          · rw [hbd.2]; linarith
    obtain ⟨y₀, hy₀_mem, hy₀_1, hy₀_2⟩ := hy₀_ex
    let estK : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => if i = 0 then y₀ else y₁
    refine ⟨estK, fun i => by fin_cases i <;> simpa [estK], fun θ hθ => ?_⟩
    by_cases h1 : θ = coneU1
    · subst h1
      rw [quantumRisk_eq_sum, Fin.sum_univ_two, coneKraus_prob_u1.1, coneKraus_prob_u1.2]
      simpa [estK] using hy₀_1
    · by_cases h2 : θ = coneU2
      · subst h2
        rw [quantumRisk_eq_sum, Fin.sum_univ_two, coneKraus_prob_u2.1, coneKraus_prob_u2.2]
        simpa [estK] using hy₀_2
      · have hprob := coneKraus_prob_other h1 h2
        rw [quantumRisk_eq_sum, Fin.sum_univ_two, hprob.1, hprob.2]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [estK, h10, ↓reduceIte, zero_mul, one_mul, zero_add]
        rw [quantumRisk_eq_sum, coneRho_other h1 h2]
        simpa only [y₁, q, σ₀, smul_eq_mul] using
          (bregmanDiv_strictConvexOn_left hg θ).convexOn.map_sum_le
            (fun b _ => hq_nn b) hq_sum (fun b _ => hF b)
  exact ⟨coneTheta_convex, hg, coneRho_densityMatrix, hu1_mem, hu2_mem, hrho_ne, href, hopt,
    fun n M hdom => hdom.2 (hopt n M)⟩

end Papers.arxiv_2205_14142
