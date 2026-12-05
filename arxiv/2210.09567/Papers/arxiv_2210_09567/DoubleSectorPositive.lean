module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.Domains

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2210_09567.DoubleSectorContour
import Papers.arxiv_2210_09567.DoubleSectorPieceBounds
import Papers.arxiv_2210_09567.FastCauchyKernel
import TauCeti.Analysis.Contour.StarConvex

/-!
# Near-Best Polynomial Approximation on Narrow Double-Sector Domains

For $K = \mathrm{doubleSectorSet}\,\alpha\,R$ with $0 < \alpha \le 1 - \alpha$ and $0 < R$, every
$f \in A(K)$ admits near-best polynomial approximants converging geometrically on compact subsets
of $\mathrm{int}(K)$ via quadratic pullback of fast Cauchy kernels from scaled 3-piece sectors.

## Main declarations

* `Papers.«arxiv-2210.09567».exists_nearBestPolySeq_doubleSector_le`
* `Papers.«arxiv-2210.09567».exists_nearBestPolySeq_rightSectorId_third`

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`), proved under standard Lean
axioms:
* Section 1, Theorem 2 (`\label{AngleDom}`, lines 100--102, case $\alpha \le 1 - \alpha$) and
  Section 4, lines 330--347: `exists_nearBestPolySeq_doubleSector_le`,
  `exists_nearBestPolySeq_rightSectorId_third`.

-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Interval Pointwise Real

private noncomputable def dsPieceKernelPoly (α R : ℝ) (cInv : ℂ) (g : ℂ → ℂ) (m : ℕ)
    (b : Bool) (j : ℕ) (t : ℝ) : ℂ[X] :=
  let η : ℝ := 1 / (4 * (m : ℝ))
  Polynomial.C (cInv * dsLiftedPieceDeriv α R η b j t * g (liftedSectorCurve α R η b t)) *
    fastCauchyKernelQuadSqPoly (2 * R ^ 2) m (dsPieceNormal α R η j t)
      (liftedSectorCurve α R η b t)

private lemma ds_piece_cauchy_sub_poly_eq {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) (cInv : ℂ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (doubleSectorSet α R)) (b : Bool) {j : ℕ} (hj : j < 3) {z : ℂ}
    (hoff : ∀ t ∈ uIcc (dsPieceA R (1 / (4 * (m : ℝ))) j) (dsPieceB α R (1 / (4 * (m : ℝ))) j),
      liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t ≠ z) :
    cInv * (∫ t in dsPieceA R (1 / (4 * (m : ℝ))) j..dsPieceB α R (1 / (4 * (m : ℝ))) j,
        dsLiftedPieceDeriv α R (1 / (4 * (m : ℝ))) b j t *
          (g (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t) /
            (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t - z))) -
      (polyIntervalIntegral (dsPieceA R (1 / (4 * (m : ℝ))) j)
        (dsPieceB α R (1 / (4 * (m : ℝ))) j) (16 * m - 1)
        (dsPieceKernelPoly α R cInv g m b j)).eval z =
    cInv * ∫ t in dsPieceA R (1 / (4 * (m : ℝ))) j..dsPieceB α R (1 / (4 * (m : ℝ))) j,
      dsLiftedPieceDeriv α R (1 / (4 * (m : ℝ))) b j t *
        g (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t) *
        (((fastKernelPoly (2 * R ^ 2) m).eval
          (dsPieceNormal α R (1 / (4 * (m : ℝ))) j t *
            (z ^ 2 - scaledSectorCurve α R (1 / (4 * (m : ℝ))) t))) ^ 2 /
          (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t - z)) := by
  obtain ⟨_, hα₁, _⟩ := dsAlphaBounds hα₀ hα_le
  set l : ℝ := 2 * R ^ 2
  have hl : 0 < l := by dsimp [l]; positivity
  set η : ℝ := 1 / (4 * (m : ℝ))
  obtain ⟨_, hη0, hη1, _⟩ := dsEtaBounds hm R
  have hsub := (dsPieceIntervalProps hα₀ hR hη1 hj).2
  have hdeg : ∀ t ∈ uIcc (dsPieceA R η j) (dsPieceB α R η j),
      (dsPieceKernelPoly α R cInv g m b j t).natDegree ≤ 16 * m - 1 := fun t _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_fastCauchyKernelQuadSqPoly_le hl hm _ _)
  have hγ_c : ContinuousOn (liftedSectorCurve α R η b) (uIcc (dsPieceA R η j) (dsPieceB α R η j)) :=
    (isPiecewiseC1On_liftedSectorCurve hα₀ hα_le hR hη0 hη1 b).continuousOn.mono hsub
  have hg_c : ContinuousOn (fun t ↦ g (liftedSectorCurve α R η b t))
      (uIcc (dsPieceA R η j) (dsPieceB α R η j)) :=
    hg.comp hγ_c fun t ht ↦ interior_subset (lobeInt_subset_interior hα₀ hα₁ hR b
      (liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b (hsub ht)))
  have hcont : ∀ w : ℂ, ContinuousOn (fun t ↦ (dsPieceKernelPoly α R cInv g m b j t).eval w)
      (uIcc (dsPieceA R η j) (dsPieceB α R η j)) := fun w ↦ by
    have hk_cont : ContinuousOn (fun t ↦
        (fastCauchyKernelQuadSqPoly l m (dsPieceNormal α R η j t)
          (liftedSectorCurve α R η b t)).eval w)
        (uIcc (dsPieceA R η j) (dsPieceB α R η j)) := by
      simp only [fastCauchyKernelQuadSqPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_pow]
      have hu : ContinuousOn (dsPieceNormal α R η j) (uIcc (dsPieceA R η j) (dsPieceB α R η j)) :=
        (continuous_dsPieceNormal α R η j).continuousOn
      exact (hu.neg.mul (continuousOn_const.add hγ_c)).mul
        (((1 - fastKernelSqPoly l m).divX).continuousOn.comp
          (hu.mul (continuousOn_const.sub (hγ_c.pow 2))) fun _ _ ↦ Set.mem_univ _)
    have hpref := ((continuousOn_const (c := cInv)).mul
      (continuousOn_dsLiftedPieceDeriv hα₀ hα_le hR hη0 hη1 b hj)).mul hg_c
    simp only [dsPieceKernelPoly, Polynomial.eval_mul, Polynomial.eval_C]
    exact (hpref.mul hk_cont).congr fun _ _ ↦ by simp only [Pi.mul_apply]; rfl
  rw [eval_polyIntervalIntegral hdeg
    (fun k _ ↦ intervalIntegrable_coeff_of_continuousOn hdeg hcont k) z,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun t ↦ cInv * (dsLiftedPieceDeriv α R η b j t *
      (g (liftedSectorCurve α R η b t) / (liftedSectorCurve α R η b t - z))))
      volume (dsPieceA R η j) (dsPieceB α R η j) :=
    (continuousOn_const.mul ((continuousOn_dsLiftedPieceDeriv hα₀ hα_le hR hη0 hη1 b hj).mul
      (hg_c.div (hγ_c.sub continuousOn_const) fun t ht h0 ↦
        hoff t ht (sub_eq_zero.mp h0)))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t ↦ (dsPieceKernelPoly α R cInv g m b j t).eval z)
      volume (dsPieceA R η j) (dsPieceB α R η j) := (hcont z).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hrem := inv_sub_eval_fastCauchyKernelQuadSqPoly_of_ne l m
    (dsPieceNormal α R η j t) (hoff t ht).symm
  rw [liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b (hsub ht)] at hrem
  simp only [dsPieceKernelPoly, Polynomial.eval_mul, Polynomial.eval_C]
  calc cInv * (dsLiftedPieceDeriv α R η b j t *
        (g (liftedSectorCurve α R η b t) / (liftedSectorCurve α R η b t - z))) -
        cInv * dsLiftedPieceDeriv α R η b j t * g (liftedSectorCurve α R η b t) *
          (fastCauchyKernelQuadSqPoly l m (dsPieceNormal α R η j t)
            (liftedSectorCurve α R η b t)).eval z
      = cInv * (dsLiftedPieceDeriv α R η b j t * g (liftedSectorCurve α R η b t) *
          ((liftedSectorCurve α R η b t - z)⁻¹ -
            (fastCauchyKernelQuadSqPoly l m (dsPieceNormal α R η j t)
              (liftedSectorCurve α R η b t)).eval z)) := by ring
    _ = _ := by rw [hrem]

private lemma ds_cauchy_zero_of_not_mem_lobeInt {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) {g : ℂ → ℂ} (hg : MemDiskAlgebraOn (doubleSectorSet α R) g)
    (b : Bool) {z : ℂ} (hz_not : z ∉ lobeInt α R b) :
    ∑ j ∈ Finset.range 3,
      ∫ t in dsPieceA R (1 / (4 * (m : ℝ))) j..dsPieceB α R (1 / (4 * (m : ℝ))) j,
        dsLiftedPieceDeriv α R (1 / (4 * (m : ℝ))) b j t *
          (g (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t) /
            (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t - z)) = 0 := by
  obtain ⟨_, hα₁, _⟩ := dsAlphaBounds hα₀ hα_le
  set η : ℝ := 1 / (4 * (m : ℝ))
  obtain ⟨_, hη0, hη1, _⟩ := dsEtaBounds hm R
  have h1η : 0 < 1 - η := by linarith
  have h0_u : (0 : ℝ) ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi) := by
    have hr_pos : 0 < (1 - η) * R ^ 2 := by positivity
    rw [uIcc_of_le (by linarith [hr_pos, mul_pos hα₀ Real.pi_pos])]
    exact ⟨by linarith, by linarith [hr_pos, mul_pos hα₀ Real.pi_pos]⟩
  have hstar := (convex_lobeInt α R b).starConvex
    (liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b h0_u)
  have hdiff : DifferentiableOn ℂ (fun ζ ↦ g ζ / (ζ - z)) (lobeInt α R b) :=
    (hg.differentiableOn.mono (lobeInt_subset_interior hα₀ hα₁ hR b)).div
      (differentiableOn_id.sub (differentiableOn_const z))
      fun ζ hζ hsub ↦ hz_not (sub_eq_zero.mp hsub ▸ hζ)
  have hpw := isPiecewiseC1On_liftedSectorCurve hα₀ hα_le hR hη0 hη1 b
  have hHc : ContinuousOn
      (fun t ↦ g (liftedSectorCurve α R η b t) / (liftedSectorCurve α R η b t - z))
      (uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi)) :=
    hdiff.continuousOn.comp hpw.continuousOn fun _ ht ↦
      liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b ht
  dsimp only [η]
  rw [← dsContourIntegralEqSumPieces (H := fun ζ ↦ g ζ / (ζ - z)) hα₀ hα_le hR hη0 hη1 b hHc]
  exact TauCeti.Contour.cauchyTheorem_starConvex hstar (isOpen_lobeInt α R b) hdiff hpw
    (fun _ ht ↦ liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b ht)
    (liftedSectorCurve_closed hα₀ hR hη1 b)

private lemma ds_cauchy_interior_eq {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    {m : ℕ} (hm : 1 ≤ m) {g : ℂ → ℂ} (hg : MemDiskAlgebraOn (doubleSectorSet α R) g) {z : ℂ}
    (hz_int : z ∈ interior (doubleSectorSet α R))
    (hz_in : z ^ 2 ∈ innerScaledSector α R (1 / (4 * (m : ℝ)))) :
    g z = (2 * (Real.pi : ℂ) * I)⁻¹ * ∑ b ∈ ({true, false} : Finset Bool),
      ∑ j ∈ Finset.range 3,
        ∫ t in dsPieceA R (1 / (4 * (m : ℝ))) j..dsPieceB α R (1 / (4 * (m : ℝ))) j,
          dsLiftedPieceDeriv α R (1 / (4 * (m : ℝ))) b j t *
            (g (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t) /
              (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t - z)) := by
  obtain ⟨_, hα₁, _⟩ := dsAlphaBounds hα₀ hα_le
  set η : ℝ := 1 / (4 * (m : ℝ))
  obtain ⟨_, hη0, hη1, _⟩ := dsEtaBounds hm R
  have h1η : 0 < 1 - η := by linarith
  have hcInv_ne : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hz_int' := hz_int
  rw [interior_doubleSectorSet_eq hα₀ hα₁ hR] at hz_int'
  have hz_re_ne : z.re ≠ 0 := fun h0 ↦ by
    have := hz_int'.2; rw [h0, abs_zero, zero_mul] at this; linarith [abs_nonneg z.im]
  have hcif : ∀ b : Bool, z ∈ lobeInt α R b →
      ∑ j ∈ Finset.range 3, ∫ t in dsPieceA R η j..dsPieceB α R η j,
        dsLiftedPieceDeriv α R η b j t *
          (g (liftedSectorCurve α R η b t) / (liftedSectorCurve α R η b t - z)) =
        2 * (Real.pi : ℂ) * I * g z := fun b hzl ↦ by
    have h0_u : (0 : ℝ) ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi) := by
      have hr_pos : 0 < (1 - η) * R ^ 2 := by positivity
      rw [uIcc_of_le (by linarith [hr_pos, mul_pos hα₀ Real.pi_pos])]
      exact ⟨by linarith, by linarith [hr_pos, mul_pos hα₀ Real.pi_pos]⟩
    have hstar := (convex_lobeInt α R b).starConvex
      (liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b h0_u)
    have hdiff_g : DifferentiableOn ℂ g (lobeInt α R b) :=
      hg.differentiableOn.mono (lobeInt_subset_interior hα₀ hα₁ hR b)
    have hoff : ∀ t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi),
        liftedSectorCurve α R η b t ≠ z := fun t ht hEq ↦
      innerScaledSector_disjoint_curve hα₀ hα_le hR hη1 t
        ((liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b ht) ▸ hEq ▸ hz_in)
    have hpw := isPiecewiseC1On_liftedSectorCurve hα₀ hα_le hR hη0 hη1 b
    have hHc : ContinuousOn (fun t ↦ g (liftedSectorCurve α R η b t) /
        (liftedSectorCurve α R η b t - z))
        (uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi)) :=
      (hdiff_g.continuousOn.comp hpw.continuousOn fun _ ht ↦
        liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b ht).div
        (hpw.continuousOn.sub continuousOn_const) fun t ht h0 ↦ hoff t ht (sub_eq_zero.mp h0)
    dsimp only [η]
    rw [← dsContourIntegralEqSumPieces (H := fun ζ ↦ g ζ / (ζ - z)) hα₀ hα_le hR hη0 hη1 b hHc,
      TauCeti.Contour.cauchyIntegralFormula_starConvex hstar (isOpen_lobeInt α R b) hdiff_g hpw
        (fun _ ht ↦ liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b ht)
        (liftedSectorCurve_closed hα₀ hR hη1 b) hoff,
      windingNumber_liftedSectorCurve_eq_one hα₀ hα_le hR hη0 hη1 b hzl hz_in, mul_one]
  rw [Finset.sum_pair (by decide : true ≠ false)]
  rcases lt_or_gt_of_ne hz_re_ne with hneg | hpos
  · have hz_f : z ∈ lobeInt α R false := mem_lobeInt_iff.mpr ⟨hz_int'.1, by simp [hneg], hz_int'.2⟩
    have hz_nt : z ∉ lobeInt α R true := fun h ↦ by
      have h' := (mem_lobeInt_iff.mp h).2.1; simp at h'; linarith
    rw [ds_cauchy_zero_of_not_mem_lobeInt hα₀ hα_le hR hm hg true hz_nt, zero_add, hcif false hz_f]
    field_simp [hcInv_ne]
  · have hz_t : z ∈ lobeInt α R true := mem_lobeInt_iff.mpr ⟨hz_int'.1, by simp [hpos], hz_int'.2⟩
    have hz_nf : z ∉ lobeInt α R false := fun h ↦ by
      have h' := (mem_lobeInt_iff.mp h).2.1; simp at h'; linarith
    rw [hcif true hz_t, ds_cauchy_zero_of_not_mem_lobeInt hα₀ hα_le hR hm hg false hz_nf, add_zero]
    field_simp [hcInv_ne]

/-- **Near-best polynomial approximation with geometric interior convergence** on
`doubleSectorSet α R` when $0 < \alpha \le 1 - \alpha$ and $0 < R$. -/
theorem exists_nearBestPolySeq_doubleSector_le {α R : ℝ}
    (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn (doubleSectorSet α R) f) :
    ∃ p : ℕ → ℂ[X], IsNearBestPolySeq (doubleSectorSet α R) f p ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior (doubleSectorSet α R) →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - (p n).eval z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  classical
  obtain ⟨hα_half, hα₁, hsin, _, _, _⟩ := dsAlphaBounds hα₀ hα_le
  set K : Set ℂ := doubleSectorSet α R
  have hK : IsCompact K := isCompact_doubleSectorSet hα₀ hα₁ R
  have hbest : ∀ n : ℕ, ∃ P : ℂ[X], P.natDegree ≤ n ∧
      Complex.supNormOn K (fun z ↦ f z - P.eval z) = Complex.polyBestError K n f :=
    exists_bestPolyApprox hK hf.continuousOn
  let pStar : ℕ → ℂ[X] := fun n ↦ (hbest n).choose
  have hpStar_deg : ∀ n, (pStar n).natDegree ≤ n := fun n ↦ (hbest n).choose_spec.1
  have hpStar_err : ∀ n, Complex.supNormOn K (fun z ↦ f z - (pStar n).eval z) =
      Complex.polyBestError K n f := fun n ↦ (hbest n).choose_spec.2
  let g : ℕ → ℂ → ℂ := fun n z ↦ f z - (pStar n).eval z
  have hg_mem : ∀ n, MemDiskAlgebraOn K (g n) := fun n ↦
    hf.sub (memDiskAlgebraOn_eval_polynomial K (pStar n))
  have hg_le : ∀ n, ∀ z ∈ K, ‖g n z‖ ≤ Complex.polyBestError K n f := fun n z hz ↦
    hpStar_err n ▸ Complex.norm_le_supNormOn hK (hg_mem n).continuousOn hz
  set l : ℝ := 2 * R ^ 2
  have hl : 0 < l := by dsimp [l]; positivity
  let cInv : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  let Q : ℕ → ℂ[X] := fun n ↦
    let m := n / 16
    let η : ℝ := 1 / (4 * (m : ℝ))
    ∑ j ∈ Finset.range 3,
      (polyIntervalIntegral (dsPieceA R η j) (dsPieceB α R η j) (16 * m - 1)
          (dsPieceKernelPoly α R cInv (g n) m true j) +
        polyIntervalIntegral (dsPieceA R η j) (dsPieceB α R η j) (16 * m - 1)
          (dsPieceKernelPoly α R cInv (g n) m false j))
  let p : ℕ → ℂ[X] := fun n ↦ if n < 16 then pStar n else pStar n + Q n
  have hQ_deg : ∀ n, 16 ≤ n → (Q n).natDegree ≤ n := fun n hn ↦ by
    dsimp only [Q]
    refine (Polynomial.natDegree_sum_le_of_forall_le (Finset.range 3) _ (n := 16 * (n / 16) - 1)
      fun j _ ↦ ?_).trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (natDegree_polyIntervalIntegral_le _ _ _ _) (natDegree_polyIntervalIntegral_le _ _ _ _))
  obtain ⟨C_pc, hC_pc_pos, hC_pc⟩ := dsFrontierPieceIntegralBound hα₀ hα_le hR
  refine ⟨p, ?_, ?_⟩
  · rw [isNearBestPolySeq_iff]
    refine ⟨fun n _ ↦ ?_,
      ⟨2 + 6 * ‖cInv‖ * C_pc, by linarith [mul_nonneg (norm_nonneg cInv) hC_pc_pos.le],
        fun n _ ↦ ?_⟩⟩
    · dsimp only [p]; split_ifs with h16
      · exact hpStar_deg n
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hpStar_deg n) (hQ_deg n (by omega)))
    · dsimp only [p]; split_ifs with h16
      · rw [hpStar_err n]
        exact le_mul_of_one_le_left (Complex.polyBestError_nonneg K n f)
          (by linarith [mul_nonneg (norm_nonneg cInv) hC_pc_pos.le])
      · have hn16 : 16 ≤ n := by omega
        set m : ℕ := n / 16
        have hm : 1 ≤ m := by omega
        set η : ℝ := 1 / (4 * (m : ℝ))
        obtain ⟨_, hη0, hη1, _⟩ := dsEtaBounds hm R
        have hrem_mem : MemDiskAlgebraOn K (fun z ↦ f z - (pStar n + Q n).eval z) :=
          hf.sub (memDiskAlgebraOn_eval_polynomial K _)
        rw [supNormOn_eq_frontier_of_memDiskAlgebraOn hK hrem_mem]
        have hE_nn : 0 ≤ Complex.polyBestError K n f := Complex.polyBestError_nonneg K n f
        refine Complex.supNormOn_le (fun z hz ↦ ?_) (mul_nonneg
          (by linarith [mul_nonneg (norm_nonneg cInv) hC_pc_pos.le]) hE_nn)
        have hsplit_ev : f z - (pStar n + Q n).eval z = g n z - (Q n).eval z := by
          simp [g]; ring
        rw [hsplit_ev]
        have hzK : z ∈ K := hK.isClosed.closure_eq ▸ hz.1
        have hQ_bound : ‖(Q n).eval z‖ ≤ 6 * ‖cInv‖ * C_pc * Complex.polyBestError K n f := by
          have hb_bound : ∀ b : Bool,
              ‖∑ j ∈ Finset.range 3,
                (polyIntervalIntegral (dsPieceA R η j) (dsPieceB α R η j)
                  (16 * m - 1) (dsPieceKernelPoly α R cInv (g n) m b j)).eval z‖ ≤
                3 * ‖cInv‖ * C_pc * Complex.polyBestError K n f := fun b ↦ by
            have hz_not : z ∉ lobeInt α R b := fun hzl ↦
              hz.2 (lobeInt_subset_interior hα₀ hα₁ hR b hzl)
            have hc0 : cInv * ∑ j ∈ Finset.range 3,
                ∫ t in dsPieceA R η j..dsPieceB α R η j,
                  dsLiftedPieceDeriv α R η b j t *
                    (g n (liftedSectorCurve α R η b t) /
                      (liftedSectorCurve α R η b t - z)) = 0 := by
              rw [ds_cauchy_zero_of_not_mem_lobeInt hα₀ hα_le hR hm (hg_mem n) b hz_not, mul_zero]
            have hsum_eq : -(∑ j ∈ Finset.range 3,
                  (polyIntervalIntegral (dsPieceA R η j) (dsPieceB α R η j)
                    (16 * m - 1) (dsPieceKernelPoly α R cInv (g n) m b j)).eval z) =
                cInv * ∑ j ∈ Finset.range 3,
                  ∫ t in dsPieceA R η j..dsPieceB α R η j,
                    dsLiftedPieceDeriv α R η b j t * g n (liftedSectorCurve α R η b t) *
                      (((fastKernelPoly l m).eval
                        (dsPieceNormal α R η j t *
                          (z ^ 2 - scaledSectorCurve α R η t))) ^ 2 /
                        (liftedSectorCurve α R η b t - z)) := by
              rw [← zero_sub, ← hc0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj3 : j < 3 := Finset.mem_range.mp hj
              have hsub_j := (dsPieceIntervalProps hα₀ hR hη1 hj3).2
              exact ds_piece_cauchy_sub_poly_eq hα₀ hα_le hR hm cInv (hg_mem n).continuousOn b hj3
                fun t ht hEq ↦ hz_not (hEq ▸
                  liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b (hsub_j ht))
            rw [← norm_neg, hsum_eq, norm_mul]
            have hsum3 : ‖∑ j ∈ Finset.range 3,
                ∫ t in dsPieceA R η j..dsPieceB α R η j,
                  dsLiftedPieceDeriv α R η b j t * g n (liftedSectorCurve α R η b t) *
                    (((fastKernelPoly l m).eval
                      (dsPieceNormal α R η j t *
                        (z ^ 2 - scaledSectorCurve α R η t))) ^ 2 /
                      (liftedSectorCurve α R η b t - z))‖ ≤
                3 * (C_pc * Complex.polyBestError K n f) := by
              refine (norm_sum_le _ _).trans ?_
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
              have hb0 := hC_pc m hm b 0 (by omega) (g n) (hg_mem n).continuousOn _
                hE_nn (hg_le n) z hz
              have hb1 := hC_pc m hm b 1 (by omega) (g n) (hg_mem n).continuousOn _
                hE_nn (hg_le n) z hz
              have hb2 := hC_pc m hm b 2 (by omega) (g n) (hg_mem n).continuousOn _
                hE_nn (hg_le n) z hz
              linarith only [hb0, hb1, hb2]
            exact (mul_le_mul_of_nonneg_left hsum3 (norm_nonneg _)).trans_eq (by ring)
          have hQ_eval : (Q n).eval z =
              (∑ j ∈ Finset.range 3,
                (polyIntervalIntegral (dsPieceA R η j) (dsPieceB α R η j)
                  (16 * m - 1) (dsPieceKernelPoly α R cInv (g n) m true j)).eval z) +
              (∑ j ∈ Finset.range 3,
                (polyIntervalIntegral (dsPieceA R η j) (dsPieceB α R η j)
                  (16 * m - 1) (dsPieceKernelPoly α R cInv (g n) m false j)).eval z) := by
            dsimp only [Q]; simp only [Polynomial.eval_finsetSum, Polynomial.eval_add]
            rw [Finset.sum_add_distrib]
          rw [hQ_eval]
          exact (norm_add_le _ _).trans (by linarith [hb_bound true, hb_bound false])
        calc ‖g n z - (Q n).eval z‖ ≤ ‖g n z‖ + ‖(Q n).eval z‖ := norm_sub_le _ _
          _ ≤ Complex.polyBestError K n f + 6 * ‖cInv‖ * C_pc * Complex.polyBestError K n f :=
              add_le_add (hg_le n z hzK) hQ_bound
          _ ≤ (2 + 6 * ‖cInv‖ * C_pc) * Complex.polyBestError K n f := by
              linarith [Complex.polyBestError_nonneg K n f]
  · intro E hE_comp hE_sub
    rcases E.eq_empty_or_nonempty with rfl | hE_ne
    · refine ⟨1, zero_lt_one, ?_⟩
      simp
    let Φ : ℂ → ℝ := fun z ↦
      max (Real.cos (α * Real.pi) * |(z ^ 2).im| - Real.sin (α * Real.pi) * (z ^ 2).re)
        (‖z ^ 2‖ - R ^ 2)
    have hΦ_cont : Continuous Φ :=
      ((continuous_const.mul
        (continuous_abs.comp (Complex.continuous_im.comp (continuous_pow 2)))).sub
        (continuous_const.mul (Complex.continuous_re.comp (continuous_pow 2)))).max
        ((continuous_norm.comp (continuous_pow 2)).sub continuous_const)
    obtain ⟨z₀, hz₀E, hz₀_max⟩ := hE_comp.exists_isMaxOn hE_ne hΦ_cont.continuousOn
    have hΦ_neg : Φ z₀ < 0 := by
      have hz₀_q := mem_quadSectorInt_iff.mp
        ((sq_mem_quadSectorInt_iff hα₀ hα_le hR z₀).mp (hE_sub hz₀E))
      exact max_lt (by linarith [hz₀_q.2]) (by linarith [hz₀_q.1])
    set δ_E : ℝ := min (-Φ z₀ / 2) (R ^ 2 * Real.sin (α * Real.pi) / 2)
    have hδ_E_pos : 0 < δ_E := lt_min (by linarith) (by positivity)
    set ε_E : ℝ := δ_E / l
    have hε_E0 : 0 < ε_E := div_pos hδ_E_pos hl
    have hε_E1 : ε_E < 1 := (div_lt_one hl).mpr ((min_le_right _ _).trans_lt
      (by dsimp [l]; nlinarith [sq_pos_of_pos hR, Real.sin_le_one (α * Real.pi)]))
    obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
      exists_norm_eval_fastKernelPoly_le_exp_of_re_le hl hε_E0 hε_E1
    set c₀ : ℝ := ε_E / 12
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    refine ⟨c₀ / 32, by positivity, ?_⟩
    set L_len : ℝ := R ^ 2 + 2 * α * Real.pi
    have hL_pos : 0 < L_len := by dsimp [L_len]; positivity
    let M_f : ℝ := Complex.supNormOn K f
    have hM_f_nn : 0 ≤ M_f := Complex.supNormOn_nonneg K f
    let C_tot : ℝ := 6 * ‖cInv‖ * L_len * (max 1 (R ^ 2) * (2 * R / δ_E) * (2 / R) *
      M_f * C_exp ^ 2 * (1 / c₀)) * Real.exp c₀
    refine ereal_limsup_mul_exp_eq_zero_of_eventually_le
      (Filter.Eventually.of_forall fun n ↦ Complex.supNormOn_nonneg E _)
      (c₀ := c₀ / 16) (C := C_tot) (by linarith) ?_
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt (R ^ 2 / (2 * δ_E))
    filter_upwards [Filter.eventually_ge_atTop (16 * (M_nat + 1))] with n hn
    have hn16 : 16 ≤ n := by omega
    set m : ℕ := n / 16
    have hm : 1 ≤ m := by omega
    have hm_gt : R ^ 2 / (2 * δ_E) < (m : ℝ) :=
      lt_of_lt_of_le hM_nat (by exact_mod_cast (show M_nat ≤ m by omega))
    set η : ℝ := 1 / (4 * (m : ℝ))
    obtain ⟨hm_pos, hη0, hη1, _⟩ := dsEtaBounds hm R
    have hηR_lt : η * R ^ 2 < δ_E / 2 := by
      dsimp [η]; rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ (by positivity : 0 < 2 * δ_E)).mp hm_gt
      linarith
    have hp_eq : p n = pStar n + Q n := by dsimp [p]; split_ifs with hlt <;> [omega; rfl]
    rw [Complex.supNormOn_congr (g := fun z ↦ g n z - (Q n).eval z) fun z _ ↦ by
      rw [hp_eq]; simp [g]; ring]
    refine Complex.supNormOn_le (fun z hzE ↦ ?_) (by dsimp [C_tot]; positivity)
    have hz_int : z ∈ interior K := hE_sub hzE
    have hΦ_z : Φ z ≤ -2 * δ_E := by
      have hm1 : Φ z ≤ Φ z₀ := (hz₀_max hzE).out
      have hm2 : δ_E ≤ -Φ z₀ / 2 := min_le_left _ _
      linarith
    have hz_in : z ^ 2 ∈ innerScaledSector α R η := by
      rw [mem_innerScaledSector_iff]
      refine ⟨?_, ?_⟩
      · have hz2_lt : ‖z ^ 2‖ ≤ R ^ 2 - 2 * δ_E := by
          have : ‖z ^ 2‖ - R ^ 2 ≤ Φ z := le_max_right _ _
          linarith
        have hnorm_sub : ‖z ^ 2 - (η : ℂ) * wCenter R‖ ≤ ‖z ^ 2‖ + η * (R ^ 2 / 2) :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hη0.le, wCenter_def, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)])
        linarith
      · have hcone_z : Real.cos (α * Real.pi) * |(z ^ 2).im| -
            Real.sin (α * Real.pi) * (z ^ 2).re ≤ -2 * δ_E := (le_max_left _ _).trans hΦ_z
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          wCenter_re, wCenter_im, mul_zero, sub_zero]
        have hηR_nn : 0 ≤ η * (R ^ 2 / 2) := by positivity
        have hsin_le : Real.sin (α * Real.pi) * (η * (R ^ 2 / 2)) ≤ η * R ^ 2 := by
          nlinarith only [Real.sin_le_one (α * Real.pi), hηR_nn]
        linarith
    have hcauchy_int := ds_cauchy_interior_eq hα₀ hα_le hR hm (hg_mem n) hz_int hz_in
    have hrem_eq : g n z - (Q n).eval z =
        ∑ b ∈ ({true, false} : Finset Bool), ∑ j ∈ Finset.range 3,
          cInv * ∫ t in dsPieceA R η j..dsPieceB α R η j,
            dsLiftedPieceDeriv α R η b j t * g n (liftedSectorCurve α R η b t) *
              (((fastKernelPoly l m).eval
                (dsPieceNormal α R η j t * (z ^ 2 - scaledSectorCurve α R η t))) ^ 2 /
                (liftedSectorCurve α R η b t - z)) := by
      have hQ_ev : (Q n).eval z = ∑ b ∈ ({true, false} : Finset Bool), ∑ j ∈ Finset.range 3,
          (polyIntervalIntegral (dsPieceA R η j) (dsPieceB α R η j)
            (16 * m - 1) (dsPieceKernelPoly α R cInv (g n) m b j)).eval z := by
        rw [Finset.sum_pair (by decide : true ≠ false)]; dsimp only [Q]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_add]
        exact Finset.sum_add_distrib
      rw [hcauchy_int, hQ_ev, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj3 : j < 3 := Finset.mem_range.mp hj
      have hsub_j := (dsPieceIntervalProps hα₀ hR hη1 hj3).2
      exact ds_piece_cauchy_sub_poly_eq hα₀ hα_le hR hm cInv (hg_mem n).continuousOn b hj3
        fun t ht hEq ↦ innerScaledSector_disjoint_curve hα₀ hα_le hR hη1 t
          ((liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b (hsub_j ht)) ▸ hEq ▸ hz_in)
    rw [hrem_eq]
    have hpc_bound : ∀ b : Bool, ∀ j < 3,
        ‖cInv * ∫ t in dsPieceA R η j..dsPieceB α R η j,
          dsLiftedPieceDeriv α R η b j t * g n (liftedSectorCurve α R η b t) *
            (((fastKernelPoly l m).eval
              (dsPieceNormal α R η j t * (z ^ 2 - scaledSectorCurve α R η t))) ^ 2 /
              (liftedSectorCurve α R η b t - z))‖ ≤
        ‖cInv‖ * L_len * (max 1 (R ^ 2) * (2 * R / δ_E) * (2 / R) *
          M_f * C_exp ^ 2 * (1 / c₀)) * Real.exp c₀ * Real.exp (-(c₀ / 16) * (n : ℝ)) := by
      intro b j hj3
      have hle_j := (dsPieceIntervalProps hα₀ hR hη1 hj3).1
      have hsub_j := (dsPieceIntervalProps hα₀ hR hη1 hj3).2
      have hlen_j : |dsPieceB α R η j - dsPieceA R η j| ≤ L_len :=
        dsPieceLength_le hα₀ hR hη0 hη1 hj3
      rw [norm_mul]
      let K_pt : ℝ := max 1 (R ^ 2) * (2 * R / δ_E) * (2 / R) *
        M_f * C_exp ^ 2 * (1 / c₀) * Real.exp (-c₀ * (m : ℝ))
      have hint_b : ‖∫ t in dsPieceA R η j..dsPieceB α R η j,
          dsLiftedPieceDeriv α R η b j t * g n (liftedSectorCurve α R η b t) *
            (((fastKernelPoly l m).eval
              (dsPieceNormal α R η j t * (z ^ 2 - scaledSectorCurve α R η t))) ^ 2 /
              (liftedSectorCurve α R η b t - z))‖ ≤
          K_pt * L_len := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht_ioc ↦ ?_).trans
          (mul_le_mul_of_nonneg_left hlen_j (by dsimp [K_pt]; positivity))
        have ht : t ∈ uIcc (dsPieceA R η j) (dsPieceB α R η j) :=
          (uIcc_of_le hle_j) ▸ (uIoc_of_le hle_j ▸ ht_ioc |> fun h ↦ ⟨h.1.le, h.2⟩)
        have ht_all := hsub_j ht
        set ω : ℂ := scaledSectorCurve α R η t
        set ζ : ℂ := liftedSectorCurve α R η b t
        have hω_pr := scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht_all
        have hζ_mem : ζ ∈ K := interior_subset (lobeInt_subset_interior hα₀ hα₁ hR b
          (liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b ht_all))
        set y : ℂ := dsPieceNormal α R η j t * (z ^ 2 - ω)
        have hy_re : y.re ≤ -δ_E := by
          have hb_re := dsPieceNormal_re_bound hα₀ hα_le hR hη0 hη1 hj3 ht z
          change y.re ≤ Φ z + η * R ^ 2 at hb_re
          linarith
        have hy_norm : ‖y‖ ≤ l := by
          dsimp [y, l]; rw [norm_mul, norm_dsPieceNormal, one_mul]
          have hz_int' := hz_int; rw [interior_doubleSectorSet_eq hα₀ hα₁ hR] at hz_int'
          have hz2_le : ‖z ^ 2‖ ≤ R ^ 2 := by
            rw [Complex.norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz_int'.1.le 2
          have hω_le : ‖ω‖ ≤ R ^ 2 := hω_pr.2.1.trans (by nlinarith [sq_pos_of_pos hR])
          exact (norm_sub_le _ _).trans (by linarith)
        have hy_sq : y ∈ shirokovSquare l := by
          rw [mem_shirokovSquare_iff]
          refine ⟨?_, by linarith, (Complex.abs_im_le_norm y).trans hy_norm⟩
          have := (abs_le.mp ((Complex.abs_re_le_norm y).trans hy_norm)).1
          linarith
        have hfk_exp : ‖(fastKernelPoly l m).eval y‖ ≤ C_exp * Real.exp (-c₀ * (m : ℝ)) :=
          hC_exp m hm y hy_sq (by dsimp [ε_E]; rw [neg_mul, div_mul_cancel₀ _ hl.ne']; exact hy_re)
        have hD_ge : δ_E ≤ ‖z ^ 2 - ω‖ := by
          have : δ_E ≤ |y.re| := by rw [abs_of_neg (by linarith)]; linarith
          exact this.trans ((Complex.abs_re_le_norm y).trans_eq
            (by dsimp [y]; rw [norm_mul, norm_dsPieceNormal, one_mul]))
        have hsub_ge : δ_E / (2 * R) ≤ ‖ζ - z‖ := by
          have hζ_sq : ζ ^ 2 = ω := liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b ht_all
          have hsum_le : ‖ζ + z‖ ≤ 2 * R := by
            have h1 := ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R ζ).mp hζ_mem).1
            have h2 := ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z).mp
              (interior_subset hz_int)).1
            exact (norm_add_le _ _).trans (by linarith)
          have hprod : δ_E ≤ ‖ζ - z‖ * (2 * R) := by
            refine hD_ge.trans ?_
            rw [← hζ_sq, show z ^ 2 - ζ ^ 2 = -(ζ - z) * (ζ + z) by ring, norm_mul, norm_neg]
            exact mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
          rwa [div_le_iff₀ (by positivity)]
        have hlpd_le := norm_dsLiftedPieceDeriv_le hα₀ hα_le hR hm b hj3 ht
        have hg_b : ‖g n ζ‖ ≤ M_f :=
          (hg_le n ζ hζ_mem).trans (Complex.polyBestError_le_supNormOn K n f)
        have hsqrt_exp : Real.sqrt (m : ℝ) * (C_exp * Real.exp (-c₀ * (m : ℝ))) ^ 2 ≤
            C_exp ^ 2 * (1 / c₀) * Real.exp (-c₀ * (m : ℝ)) := by
          have hsm : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
            nlinarith [Real.sq_sqrt hm_pos.le, Real.sqrt_nonneg (m : ℝ),
              (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)]
          have hm_exp : c₀ * (m : ℝ) ≤ Real.exp (c₀ * (m : ℝ)) :=
            (by linarith : c₀ * (m : ℝ) ≤ c₀ * (m : ℝ) + 1).trans (Real.add_one_le_exp _)
          have h1 : Real.sqrt (m : ℝ) ≤ (1 / c₀) * Real.exp (c₀ * (m : ℝ)) := by
            have := (le_div_iff₀' hc₀_pos).mpr hm_exp
            exact hsm.trans (this.trans_eq (by ring))
          calc Real.sqrt (m : ℝ) * (C_exp * Real.exp (-c₀ * (m : ℝ))) ^ 2
              ≤ ((1 / c₀) * Real.exp (c₀ * (m : ℝ))) *
                  (C_exp ^ 2 * (Real.exp (-c₀ * (m : ℝ)) * Real.exp (-c₀ * (m : ℝ)))) := by
                refine mul_le_mul h1 ?_ (by positivity) (by positivity)
                rw [mul_pow, sq (Real.exp _)]
            _ = C_exp ^ 2 * (1 / c₀) *
                  (Real.exp (c₀ * (m : ℝ)) * Real.exp (-c₀ * (m : ℝ))) *
                  Real.exp (-c₀ * (m : ℝ)) := by ring
            _ = C_exp ^ 2 * (1 / c₀) * Real.exp (-c₀ * (m : ℝ)) := by
                rw [← Real.exp_add, show c₀ * (m : ℝ) + -c₀ * (m : ℝ) = 0 by ring,
                  Real.exp_zero, mul_one]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_pow]
        have hinv_sub : (‖ζ - z‖)⁻¹ ≤ 2 * R / δ_E := by
          rw [inv_eq_one_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsub_ge) hδ_E_pos]
          have := (div_le_iff₀ (by positivity : 0 < 2 * R)).mp hsub_ge
          linarith
        calc ‖dsLiftedPieceDeriv α R η b j t‖ * ‖g n ζ‖ *
              (‖(fastKernelPoly l m).eval y‖ ^ 2 / ‖ζ - z‖)
            = ‖dsLiftedPieceDeriv α R η b j t‖ * (‖ζ - z‖)⁻¹ * ‖g n ζ‖ *
                ‖(fastKernelPoly l m).eval y‖ ^ 2 := by ring
          _ ≤ (max 1 (R ^ 2) * ((2 / R) * Real.sqrt (m : ℝ))) * (2 * R / δ_E) * M_f *
                (C_exp * Real.exp (-c₀ * (m : ℝ))) ^ 2 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hlpd_le hinv_sub (by positivity)
                (by positivity)) hg_b (norm_nonneg _) (by positivity))
                (pow_le_pow_left₀ (norm_nonneg _) hfk_exp 2) (by positivity) (by positivity)
          _ = max 1 (R ^ 2) * (2 * R / δ_E) * (2 / R) * M_f *
                (Real.sqrt (m : ℝ) * (C_exp * Real.exp (-c₀ * (m : ℝ))) ^ 2) := by ring
          _ ≤ K_pt := by
              dsimp only [K_pt]
              exact (mul_le_mul_of_nonneg_left hsqrt_exp (by positivity)).trans_eq (by ring)
      have hm_lb : (n : ℝ) / 16 - 1 ≤ (m : ℝ) := by
        have hnat : n ≤ 16 * m + 16 := by dsimp [m]; omega
        have hcast : (n : ℝ) ≤ 16 * (m : ℝ) + 16 := by exact_mod_cast hnat
        linarith
      have hexp_mn : Real.exp (-c₀ * (m : ℝ)) ≤ Real.exp c₀ * Real.exp (-(c₀ / 16) * (n : ℝ)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        nlinarith only [hm_lb, hc₀_pos]
      calc ‖cInv‖ * ‖∫ t in dsPieceA R η j..dsPieceB α R η j,
            dsLiftedPieceDeriv α R η b j t * g n (liftedSectorCurve α R η b t) *
              (((fastKernelPoly l m).eval
                (dsPieceNormal α R η j t * (z ^ 2 - scaledSectorCurve α R η t))) ^ 2 /
                (liftedSectorCurve α R η b t - z))‖
          ≤ ‖cInv‖ * (K_pt * L_len) := mul_le_mul_of_nonneg_left hint_b (norm_nonneg _)
        _ = ‖cInv‖ * L_len * (max 1 (R ^ 2) * (2 * R / δ_E) * (2 / R) *
              M_f * C_exp ^ 2 * (1 / c₀)) * Real.exp (-c₀ * (m : ℝ)) := by dsimp [K_pt]; ring
        _ ≤ ‖cInv‖ * L_len * (max 1 (R ^ 2) * (2 * R / δ_E) * (2 / R) *
              M_f * C_exp ^ 2 * (1 / c₀)) * (Real.exp c₀ * Real.exp (-(c₀ / 16) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_mn (by positivity)
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_pair (by decide : true ≠ false)]
    have hsum_b : ∀ b : Bool, ‖∑ j ∈ Finset.range 3, cInv * ∫ t in dsPieceA R η j..dsPieceB α R η j,
          dsLiftedPieceDeriv α R η b j t * g n (liftedSectorCurve α R η b t) *
            (((fastKernelPoly l m).eval
              (dsPieceNormal α R η j t * (z ^ 2 - scaledSectorCurve α R η t))) ^ 2 /
              (liftedSectorCurve α R η b t - z))‖ ≤
        3 * (‖cInv‖ * L_len * (max 1 (R ^ 2) * (2 * R / δ_E) * (2 / R) *
          M_f * C_exp ^ 2 * (1 / c₀)) * Real.exp c₀ * Real.exp (-(c₀ / 16) * (n : ℝ))) := fun b ↦ by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      linarith only [hpc_bound b 0 (by omega), hpc_bound b 1 (by omega), hpc_bound b 2 (by omega)]
    dsimp only [C_tot]; linarith only [hsum_b true, hsum_b false]

/-- Concrete non-vacuity witness on `doubleSectorSet (1 / 3) 1`: `rightSectorId` belongs to $A(K)$,
is not analytic at $0$, and admits a near-best polynomial sequence with compact-subset geometric
interior convergence. -/
theorem exists_nearBestPolySeq_rightSectorId_third :
    MemDiskAlgebraOn (doubleSectorSet (1 / 3) 1) rightSectorId ∧
      ¬ IsAnalyticAtOriginOn (doubleSectorSet (1 / 3) 1) rightSectorId ∧
      ∃ p : ℕ → ℂ[X], IsNearBestPolySeq (doubleSectorSet (1 / 3) 1) rightSectorId p ∧
        ∀ E : Set ℂ, IsCompact E → E ⊆ interior (doubleSectorSet (1 / 3) 1) →
          ∃ c > (0 : ℝ),
            limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ rightSectorId z - (p n).eval z) *
              Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  refine ⟨memDiskAlgebraOn_rightSectorId (by norm_num) (by norm_num) zero_lt_one,
    not_isAnalyticAtOriginOn_rightSectorId (by norm_num) (by norm_num) zero_lt_one,
    exists_nearBestPolySeq_doubleSector_le (by norm_num) (by norm_num) zero_lt_one
      (memDiskAlgebraOn_rightSectorId (by norm_num) (by norm_num) zero_lt_one)⟩

end Papers.arxiv_2210_09567
