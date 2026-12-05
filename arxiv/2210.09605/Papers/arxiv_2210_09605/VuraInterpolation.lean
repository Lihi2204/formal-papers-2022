module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09605.SystemModel
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# VURA RIS Column Grouping and Channel Interpolation Schemes

This module formalizes the vertical uniform rectangular array (VURA) RIS column grouping and
interpolation schemes from Section III-A of Chelsea L. Miller, Peter J. Smith, and Pawel A.
Dmochowski, *Optimal Phase Design for RIS Channel Estimation* (`arXiv:2210.09605v1`): $1$-pt
constant column grouping, $2$-pt complex linear interpolation, $3$-pt minimum-curvature rotated
parabolic interpolation sampled equidistantly by Euclidean arc length, and full $N_z$-pt
estimation with no interpolation. All declarations and proofs hold under standard Lean axioms.

## Main declarations

* `activeElementCount`: active RIS element count $N' = p N_y$ for $p$ active elements per VURA
  column ($p \in \{1, 2, 3, N_z\}$).
* `interp1Pt`, `interp1Pt_const_along_col`: one-point ($1$-pt) middle-element column grouping.
* `interp2Pt`, `interp2Pt_top`, `interp2Pt_bot`: two-point ($2$-pt) complex linear interpolation
  between top and bottom elements of each column.
* `rotatedParabolaVertexCurvature`, `minCurvatureAngle`,
  `rotatedParabolaVertexCurvature_minCurvatureAngle_le`, `interp3Pt`, `interp3Pt_top`,
  `interp3Pt_mid`, `interp3Pt_bot`, `interp3Pt_upper_arclen`, `interp3Pt_lower_arclen`:
  three-point ($3$-pt) minimum-curvature rotated quadratic interpolation sampled equidistantly in
  Euclidean arc length along each half-parabola.
* `interpNzPt`, `flattenVuraEst`: full $N_z$-pt (no interpolation) operator and Kronecker
  flattening from `Fin Ny × Fin Nz` to `Fin (Ny * Nz)`.

## Source correspondence

* Section III-A: `activeElementCount`, `interp1Pt`, `interp2Pt`,
  `rotatedParabolaVertexCurvature`, `minCurvatureAngle`, `interp3Pt`, `interpNzPt`,
  `flattenVuraEst`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-! ### Section III-A: VURA Column Grouping and Interpolation Methods -/

/-- Number of active RIS elements $N' = p N_y$ when $p$ active elements are estimated in each of
the $N_y$ columns of the VURA RIS. -/
def activeElementCount (Ny ptsPerCol : ℕ) : ℕ :=
  ptsPerCol * Ny

/-- Definitional unfolding of `activeElementCount`. -/
theorem activeElementCount_def (Ny ptsPerCol : ℕ) :
    activeElementCount Ny ptsPerCol = ptsPerCol * Ny := by rfl

theorem activeElementCount_one_pt (Ny : ℕ) :
    activeElementCount Ny 1 = Ny :=
  one_mul Ny

theorem activeElementCount_two_pt (Ny : ℕ) :
    activeElementCount Ny 2 = 2 * Ny := by rfl

theorem activeElementCount_three_pt (Ny : ℕ) :
    activeElementCount Ny 3 = 3 * Ny := by rfl

@[simp] theorem activeElementCount_full (Ny Nz : ℕ) :
    activeElementCount Ny Nz = Nz * Ny := by rfl

/-- One-point ($1$-pt) VURA column interpolation assigning the estimated middle-element coefficient
$\hat{h}^{\mathrm{RU}}_{\mathrm{mid}}(k)$ to every vertical index $l \in \mathrm{Fin}\,N_z$ in
column $k$. -/
def interp1Pt {Ny Nz : ℕ} (hMid : Fin Ny → ℂ) : Fin Ny × Fin Nz → ℂ :=
  fun p ↦ hMid p.1

@[simp] theorem interp1Pt_apply {Ny Nz : ℕ} (hMid : Fin Ny → ℂ) (k : Fin Ny) (l : Fin Nz) :
    interp1Pt hMid (k, l) = hMid k := by rfl

/-- Under $1$-pt interpolation, any two elements in the same VURA column share the same estimated
channel coefficient. -/
theorem interp1Pt_const_along_col {Ny Nz : ℕ} (hMid : Fin Ny → ℂ) (k : Fin Ny)
    (l1 l2 : Fin Nz) :
    interp1Pt hMid (k, l1) = interp1Pt hMid (k, l2) := by rfl

/-- Two-point ($2$-pt) VURA column interpolation linearly interpolating in $\mathbb{C}$ between the
top element ($l = 0$) and bottom element ($l = N_z - 1$) of each column
$k \in \mathrm{Fin}\,N_y$. -/
noncomputable def interp2Pt {Ny Nz : ℕ} (hTop hBot : Fin Ny → ℂ) : Fin Ny × Fin Nz → ℂ :=
  fun p ↦
    if Nz ≤ 1 then hTop p.1
    else
      let w : ℂ := ((p.2.1 : ℝ) / ((Nz - 1 : ℕ) : ℝ) : ℝ)
      (1 - w) * hTop p.1 + w * hBot p.1

/-- At the top element $l = 0$ of any column $k$, $2$-pt linear interpolation recovers `hTop k`. -/
@[simp] theorem interp2Pt_top {Ny Nz : ℕ} (hNz : 0 < Nz) (hTop hBot : Fin Ny → ℂ) (k : Fin Ny) :
    interp2Pt hTop hBot (k, ⟨0, hNz⟩) = hTop k := by
  unfold interp2Pt
  split_ifs <;> simp

/-- At the bottom element $l = N_z - 1$ of any column $k$ (for $N_z > 1$), $2$-pt linear
interpolation recovers `hBot k`. -/
@[simp] theorem interp2Pt_bot {Ny Nz : ℕ} (hNz : 1 < Nz) (hTop hBot : Fin Ny → ℂ) (k : Fin Ny) :
    interp2Pt hTop hBot (k, ⟨Nz - 1, Nat.sub_lt (Nat.zero_lt_of_lt hNz) Nat.one_pos⟩) =
      hBot k := by
  unfold interp2Pt
  have hnotle : ¬Nz ≤ 1 := Nat.not_le.mpr hNz
  have hsub : ((Nz - 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.sub_pos_of_lt hNz))
  simp [hnotle, div_self hsub]

private noncomputable def rotatedDiff (p q : ℂ) (omega : ℝ) : ℂ :=
  (p - q) * Complex.exp (-Complex.I * ↑omega)

private noncomputable def sepCubic (d1 d3 : ℂ) (omega : ℝ) : ℝ :=
  let x1 := (d1 * Complex.exp (-Complex.I * ↑omega)).re
  let x3 := (d3 * Complex.exp (-Complex.I * ↑omega)).re
  if x1 * x3 ≤ 0 then |x1 * x3 * (x1 - x3)| else 0

private lemma continuous_sepCubic (d1 d3 : ℂ) : Continuous (sepCubic d1 d3) := by
  have hrot : ∀ d : ℂ, Continuous fun ω : ℝ ↦ (d * Complex.exp (-Complex.I * ↑ω)).re := fun d ↦
    Complex.continuous_re.comp <| continuous_const.mul <|
      Complex.continuous_exp.comp <| continuous_const.mul Complex.continuous_ofReal
  have hx1 := hrot d1; have hx3 := hrot d3
  refine Continuous.if_le ((hx1.mul hx3).mul (hx1.sub hx3)).abs continuous_const
    (hx1.mul hx3) continuous_const fun ω h0 ↦ ?_
  rw [h0, zero_mul, abs_zero]

private lemma sepCubic_pos_of_sep {d1 d3 : ℂ} {θ : ℝ}
    (hsep : (d1 * Complex.exp (-Complex.I * ↑θ)).re *
      (d3 * Complex.exp (-Complex.I * ↑θ)).re < 0) : 0 < sepCubic d1 d3 θ := by
  have hx1 := left_ne_zero_of_mul (ne_of_lt hsep)
  have hx3 := right_ne_zero_of_mul (ne_of_lt hsep)
  have hdiff : (d1 * Complex.exp (-Complex.I * ↑θ)).re -
      (d3 * Complex.exp (-Complex.I * ↑θ)).re ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0] at hsep
    linarith [mul_self_nonneg (d3 * Complex.exp (-Complex.I * ↑θ)).re]
  dsimp [sepCubic]
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (le_of_lt hsep)).elim]
  exact abs_pos.mpr (mul_ne_zero (mul_ne_zero hx1 hx3) hdiff)

private lemma sep_of_sepCubic_pos {d1 d3 : ℂ} {θ : ℝ} (hpos : 0 < sepCubic d1 d3 θ) :
    (d1 * Complex.exp (-Complex.I * ↑θ)).re * (d3 * Complex.exp (-Complex.I * ↑θ)).re < 0 := by
  dsimp [sepCubic] at hpos
  split_ifs at hpos with hle
  · exact lt_of_le_of_ne hle (left_ne_zero_of_mul (abs_pos.mp hpos))
  · exact absurd hpos (lt_irrefl 0)

private lemma exists_sep_angle {d1 d3 : ℂ} (hd1 : d1 ≠ 0) (hd3 : d3 ≠ 0)
    (hnsame : ¬∃ c : ℝ, 0 ≤ c ∧ d3 = (c : ℂ) * d1) :
    ∃ omega ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (d1 * Complex.exp (-Complex.I * ↑omega)).re *
        (d3 * Complex.exp (-Complex.I * ↑omega)).re < 0 := by
  let u1 := d1 / (↑‖d1‖ : ℂ); let u3 := d3 / (↑‖d3‖ : ℂ); let v := u1 - u3
  have hn1 : (‖d1‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hd1
  have hn3 : (‖d3‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hd3
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have heq : u3 = u1 := (sub_eq_zero.mp h0).symm
    have h1 : d3 = u3 * (↑‖d3‖ : ℂ) :=
      (div_mul_cancel₀ d3 (Complex.ofReal_ne_zero.mpr hn3)).symm
    have h2 : d3 = u1 * (↑‖d3‖ : ℂ) := h1.trans (by rw [heq])
    have h3 : u1 * (↑‖d3‖ : ℂ) = ((‖d3‖ / ‖d1‖ : ℝ) : ℂ) * d1 := by
      dsimp [u1]; rw [Complex.ofReal_div]; ring
    exact hnsame ⟨‖d3‖ / ‖d1‖, by positivity, h2.trans h3⟩
  let omega := if 0 ≤ v.arg then v.arg else v.arg + 2 * Real.pi
  have homega : omega ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hmem := Complex.arg_mem_Ioc v
    dsimp [omega]; split_ifs with h
    · exact ⟨h, le_trans hmem.2 (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [hmem.1], by linarith⟩
  have hexp_omega : Complex.exp (-Complex.I * ↑omega) = (↑‖v‖ : ℂ)⁻¹ * star v := by
    have hneg : Complex.exp (-Complex.I * ↑omega) = star (Complex.exp (Complex.I * ↑omega)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    have hpos : Complex.exp (Complex.I * ↑omega) = Complex.exp (Complex.I * ↑v.arg) := by
      dsimp [omega]; split_ifs
      · rfl
      · push_cast; rw [mul_add, Complex.exp_add,
          show Complex.I * (2 * ↑Real.pi) = ((1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
            push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hvC : (↑‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
    have harg : Complex.exp (Complex.I * ↑v.arg) = v / (↑‖v‖ : ℂ) := by
      rw [eq_div_iff_mul_eq hvC, mul_comm, mul_comm Complex.I _]
      exact Complex.norm_mul_exp_arg_mul_I v
    rw [hneg, hpos, harg, star_div₀, Complex.star_def, Complex.conj_ofReal, div_eq_inv_mul]
  have hdot : ∀ z : ℂ, (z * Complex.exp (-Complex.I * ↑omega)).re =
      ‖v‖⁻¹ * (v.re * z.re + v.im * z.im) := fun z ↦ by
    rw [hexp_omega, show z * ((↑‖v‖ : ℂ)⁻¹ * star v) = (↑(‖v‖⁻¹) : ℂ) * (z * star v) by
      push_cast; ring, Complex.re_ofReal_mul]
    congr 1; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hsq_u : ∀ {d : ℂ}, d ≠ 0 → (d / (↑‖d‖ : ℂ)).re ^ 2 + (d / (↑‖d‖ : ℂ)).im ^ 2 = 1 :=
    fun {d} hd ↦ by
      have hn : ‖d / (↑‖d‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hd)]
      have hsq := Complex.normSq_eq_norm_sq (d / (↑‖d‖ : ℂ))
      rw [Complex.normSq_apply, hn, one_pow, ← sq, ← sq] at hsq
      exact hsq
  have hu1 := hsq_u hd1; have hu3 := hsq_u hd3
  have hnv : 0 < v.re ^ 2 + v.im ^ 2 := by
    have hsq := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply, ← sq, ← sq] at hsq
    rw [hsq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hdu1 : 0 < v.re * u1.re + v.im * u1.im := by
    have hid : 2 * (v.re * u1.re + v.im * u1.im) =
        v.re ^ 2 + v.im ^ 2 + (u1.re ^ 2 + u1.im ^ 2) - (u3.re ^ 2 + u3.im ^ 2) := by
      dsimp [v]; ring
    linarith
  have hdu3 : v.re * u3.re + v.im * u3.im < 0 := by
    have hid : 2 * (v.re * u3.re + v.im * u3.im) =
        (u1.re ^ 2 + u1.im ^ 2) - (u3.re ^ 2 + u3.im ^ 2) - (v.re ^ 2 + v.im ^ 2) := by
      dsimp [v]; ring
    linarith
  have hre1 : 0 < (d1 * Complex.exp (-Complex.I * ↑omega)).re := by
    rw [show d1 = (↑‖d1‖ : ℂ) * u1 from
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn1)).symm, mul_assoc, Complex.re_ofReal_mul,
      hdot u1]
    exact mul_pos (norm_pos_iff.mpr hd1) (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)) hdu1)
  have hre3 : (d3 * Complex.exp (-Complex.I * ↑omega)).re < 0 := by
    rw [show d3 = (↑‖d3‖ : ℂ) * u3 from
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn3)).symm, mul_assoc, Complex.re_ofReal_mul,
      hdot u3]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hd3)
      (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hv0)) hdu3)
  exact ⟨omega, homega, mul_neg_of_pos_of_neg hre1 hre3⟩

private noncomputable def parabolaCoeffA (q1 q3 : ℂ) : ℝ :=
  (q1.im * q3.re - q3.im * q1.re) / (q1.re * q3.re * (q1.re - q3.re))

private noncomputable def parabolaCoeffB (q1 q3 : ℂ) : ℝ :=
  (q3.im * q1.re ^ 2 - q1.im * q3.re ^ 2) / (q1.re * q3.re * (q1.re - q3.re))

private lemma parabolaCoeff_pass {q1 q3 : ℂ} (hsep : q1.re * q3.re < 0) :
    parabolaCoeffA q1 q3 * q1.re ^ 2 + parabolaCoeffB q1 q3 * q1.re = q1.im ∧
      parabolaCoeffA q1 q3 * q3.re ^ 2 + parabolaCoeffB q1 q3 * q3.re = q3.im := by
  have hq1 := left_ne_zero_of_mul (ne_of_lt hsep)
  have hq3 := right_ne_zero_of_mul (ne_of_lt hsep)
  have hdiff : q1.re - q3.re ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0] at hsep; linarith [sq_nonneg q3.re]
  dsimp [parabolaCoeffA, parabolaCoeffB]
  constructor <;> · field_simp [hq1, hq3, hdiff]; ring

private noncomputable def parabolaArcSpeed (xEnd a b s : ℝ) : ℝ :=
  |xEnd| * Real.sqrt (1 + (2 * a * (s * xEnd) + b) ^ 2)

private lemma continuous_parabolaArcSpeed (xEnd a b : ℝ) :
    Continuous (parabolaArcSpeed xEnd a b) :=
  continuous_const.mul <| Continuous.sqrt <| continuous_const.add <|
    ((continuous_const.mul (continuous_id.mul continuous_const)).add continuous_const).pow 2

private lemma parabolaArcSpeed_pos {xEnd : ℝ} (hx : xEnd ≠ 0) (a b s : ℝ) :
    0 < parabolaArcSpeed xEnd a b s :=
  mul_pos (abs_pos.mpr hx) (Real.sqrt_pos.mpr (by linarith [sq_nonneg (2 * a * (s * xEnd) + b)]))

private noncomputable def parabolaArcLen (xEnd a b s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, parabolaArcSpeed xEnd a b u

private lemma strictMonoOn_parabolaArcLen {xEnd : ℝ} (hx : xEnd ≠ 0) (a b : ℝ) :
    StrictMonoOn (parabolaArcLen xEnd a b) (Set.Icc 0 1) := by
  intro s1 _ s2 _ hlt
  dsimp [parabolaArcLen]
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    ((continuous_parabolaArcSpeed xEnd a b).intervalIntegrable 0 s2)
    ((continuous_parabolaArcSpeed xEnd a b).intervalIntegrable 0 s1)
  have hpos := intervalIntegral.integral_pos hlt
    (continuous_parabolaArcSpeed xEnd a b).continuousOn
    (fun u _ ↦ le_of_lt (parabolaArcSpeed_pos hx a b u))
    ⟨s1, Set.left_mem_Icc.mpr (le_of_lt hlt), parabolaArcSpeed_pos hx a b s1⟩
  linarith

private noncomputable def invArcLenFrac (xEnd a b t : ℝ) : ℝ :=
  @dite ℝ (∃ s ∈ Set.Icc (0 : ℝ) 1, parabolaArcLen xEnd a b s = t * parabolaArcLen xEnd a b 1)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ t)

private lemma invArcLenFrac_spec {xEnd : ℝ} (hx : xEnd ≠ 0) (a b : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    invArcLenFrac xEnd a b t ∈ Set.Icc (0 : ℝ) 1 ∧
      parabolaArcLen xEnd a b (invArcLenFrac xEnd a b t) = t * parabolaArcLen xEnd a b 1 := by
  have h0 : parabolaArcLen xEnd a b 0 = 0 := by simp [parabolaArcLen]
  have hL : 0 ≤ parabolaArcLen xEnd a b 1 := le_of_lt <| by
    rw [← h0]; exact strictMonoOn_parabolaArcLen hx a b
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hcont : Continuous (parabolaArcLen xEnd a b) := intervalIntegral.continuous_primitive
    (fun s t ↦ (continuous_parabolaArcSpeed xEnd a b).intervalIntegrable s t) 0
  have htarget : t * parabolaArcLen xEnd a b 1 ∈
      Set.Icc (parabolaArcLen xEnd a b 0) (parabolaArcLen xEnd a b 1) := by
    rw [h0]; exact ⟨mul_nonneg ht0 hL, mul_le_of_le_one_left hL ht1⟩
  have ⟨s, hs, hseq⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn htarget
  have hex : ∃ s ∈ Set.Icc (0 : ℝ) 1, parabolaArcLen xEnd a b s = t * parabolaArcLen xEnd a b 1 :=
    ⟨s, hs, hseq⟩
  dsimp [invArcLenFrac]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

private lemma invArcLenFrac_zero {xEnd : ℝ} (hx : xEnd ≠ 0) (a b : ℝ) :
    invArcLenFrac xEnd a b 0 = 0 := by
  have ⟨hs, hseq⟩ := invArcLenFrac_spec hx a b le_rfl zero_le_one
  have h0 : parabolaArcLen xEnd a b 0 = 0 := by simp [parabolaArcLen]
  exact (strictMonoOn_parabolaArcLen hx a b).injOn hs (Set.left_mem_Icc.mpr zero_le_one)
    (by rw [hseq, zero_mul, h0])

private lemma invArcLenFrac_one {xEnd : ℝ} (hx : xEnd ≠ 0) (a b : ℝ) :
    invArcLenFrac xEnd a b 1 = 1 := by
  have ⟨hs, hseq⟩ := invArcLenFrac_spec hx a b zero_le_one le_rfl
  exact (strictMonoOn_parabolaArcLen hx a b).injOn hs (Set.right_mem_Icc.mpr zero_le_one)
    (by rw [hseq, one_mul])

private lemma minCurvatureAngle_exists (pTop pMid pBot : ℂ) :
    ∃ omega ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsMaxOn (sepCubic (pTop - pMid) (pBot - pMid)) (Set.Icc (0 : ℝ) (2 * Real.pi)) omega :=
  isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr (by linarith [Real.pi_pos])⟩
    (continuous_sepCubic (pTop - pMid) (pBot - pMid)).continuousOn

/-- Maximum (vertex) Euclidean curvature $\kappa_{\max} = 2|a(\omega)|$ of the rotated quadratic
curve $\mathrm{Im}(z) = a\,\mathrm{Re}(z)^2 + b\,\mathrm{Re}(z)$ passing through the centered
rotated triples $(q_1(\omega), 0, q_3(\omega))$. -/
noncomputable def rotatedParabolaVertexCurvature (pTop pMid pBot : ℂ) (omega : ℝ) : ℝ :=
  let q1 := (pTop - pMid) * Complex.exp (-Complex.I * ↑omega)
  let q3 := (pBot - pMid) * Complex.exp (-Complex.I * ↑omega)
  2 * |(q1.im * q3.re - q3.im * q1.re) / (q1.re * q3.re * (q1.re - q3.re))|

/-- Definitional unfolding of `rotatedParabolaVertexCurvature`. -/
theorem rotatedParabolaVertexCurvature_def (pTop pMid pBot : ℂ) (omega : ℝ) :
    rotatedParabolaVertexCurvature pTop pMid pBot omega =
      2 * |((pTop - pMid) * Complex.exp (-Complex.I * ↑omega)).im *
          ((pBot - pMid) * Complex.exp (-Complex.I * ↑omega)).re -
          ((pBot - pMid) * Complex.exp (-Complex.I * ↑omega)).im *
          ((pTop - pMid) * Complex.exp (-Complex.I * ↑omega)).re| /
        |((pTop - pMid) * Complex.exp (-Complex.I * ↑omega)).re *
          ((pBot - pMid) * Complex.exp (-Complex.I * ↑omega)).re *
          (((pTop - pMid) * Complex.exp (-Complex.I * ↑omega)).re -
          ((pBot - pMid) * Complex.exp (-Complex.I * ↑omega)).re)| := by
  simp only [rotatedParabolaVertexCurvature, abs_div, mul_div_assoc']

/-- Rotation angle $\omega \in [0, 2\pi]$ maximizing the separating cubic denominator on
`[0, 2π]`, minimizing vertex curvature over all separating angles. -/
noncomputable def minCurvatureAngle (pTop pMid pBot : ℂ) : ℝ :=
  Classical.choose (minCurvatureAngle_exists pTop pMid pBot)

private lemma minCurvatureAngle_spec (pTop pMid pBot : ℂ) :
    minCurvatureAngle pTop pMid pBot ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      IsMaxOn (sepCubic (pTop - pMid) (pBot - pMid)) (Set.Icc (0 : ℝ) (2 * Real.pi))
        (minCurvatureAngle pTop pMid pBot) :=
  Classical.choose_spec (minCurvatureAngle_exists pTop pMid pBot)

/-- At `minCurvatureAngle`, the vertex curvature `rotatedParabolaVertexCurvature` achieves its
global minimum over all separating angles. -/
theorem rotatedParabolaVertexCurvature_minCurvatureAngle_le {pTop pMid pBot : ℂ}
    {omega' : ℝ}
    (hsep' : ((pTop - pMid) * Complex.exp (-Complex.I * ↑omega')).re *
      ((pBot - pMid) * Complex.exp (-Complex.I * ↑omega')).re < 0) :
    rotatedParabolaVertexCurvature pTop pMid pBot (minCurvatureAngle pTop pMid pBot) ≤
      rotatedParabolaVertexCurvature pTop pMid pBot omega' := by
  set d1 := pTop - pMid; set d3 := pBot - pMid
  set ω0 := minCurvatureAngle pTop pMid pBot
  have hdet_inv : ∀ θ : ℝ,
      (rotatedDiff pTop pMid θ).im * (rotatedDiff pBot pMid θ).re -
        (rotatedDiff pBot pMid θ).im * (rotatedDiff pTop pMid θ).re =
        (star d3 * d1).im := fun θ ↦ by
    set u := Complex.exp (-Complex.I * ↑θ)
    have hu : star u * u = 1 := star_mul_self_of_norm_eq_one <| by
      have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      change ‖Complex.exp (-Complex.I * ↑θ)‖ = 1
      rw [harg]; exact Complex.norm_exp_ofReal_mul_I (-θ)
    have him : ((star (d3 * u)) * (d1 * u)).im = (star d3 * d1).im := by
      calc ((star (d3 * u)) * (d1 * u)).im
        _ = (star d3 * d1 * (star u * u)).im := by rw [star_mul']; ring_nf
        _ = (star d3 * d1).im := by rw [hu, mul_one]
    have hexp : ((star (d3 * u)) * (d1 * u)).im =
        (d1 * u).im * (d3 * u).re - (d3 * u).im * (d1 * u).re := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    exact hexp.symm.trans him
  have hcurv_eq : ∀ θ : ℝ, (rotatedDiff pTop pMid θ).re * (rotatedDiff pBot pMid θ).re < 0 →
      rotatedParabolaVertexCurvature pTop pMid pBot θ =
        2 * |(star d3 * d1).im| / sepCubic d1 d3 θ := fun θ hθ ↦ by
    rw [rotatedParabolaVertexCurvature_def]
    have hdet' := hdet_inv θ; dsimp [rotatedDiff] at hdet' hθ; rw [hdet']
    have hsep_eq : sepCubic d1 d3 θ =
        |(d1 * Complex.exp (-Complex.I * ↑θ)).re * (d3 * Complex.exp (-Complex.I * ↑θ)).re *
          ((d1 * Complex.exp (-Complex.I * ↑θ)).re -
            (d3 * Complex.exp (-Complex.I * ↑θ)).re)| :=
      ite_eq_left_iff.mpr fun hnot ↦ (hnot (le_of_lt hθ)).elim
    rw [hsep_eq]; rfl
  let k : ℤ := ⌊omega' / (2 * Real.pi)⌋; let omega'' : ℝ := omega' - (k : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hmem'' : omega'' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le (omega' / (2 * Real.pi)))],
     by linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (omega' / (2 * Real.pi)))]⟩
  have hexp_per : Complex.exp (-Complex.I * ↑omega'') = Complex.exp (-Complex.I * ↑omega') := by
    rw [show -Complex.I * (omega'' : ℂ) =
      -Complex.I * (omega' : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) by
        dsimp [omega'']; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsep'' : (rotatedDiff pTop pMid omega'').re *
      (rotatedDiff pBot pMid omega'').re < 0 := by
    dsimp [rotatedDiff]; rw [hexp_per]; exact hsep'
  have hcubic'' : sepCubic d1 d3 omega'' = sepCubic d1 d3 omega' := by
    simp only [sepCubic, hexp_per]
  have hpos'' := sepCubic_pos_of_sep hsep''
  have hmax : sepCubic d1 d3 omega'' ≤ sepCubic d1 d3 ω0 :=
    (minCurvatureAngle_spec pTop pMid pBot).2 hmem''
  have hsep0 := sep_of_sepCubic_pos (lt_of_lt_of_le hpos'' hmax)
  rw [hcurv_eq ω0 hsep0, hcurv_eq omega' hsep', ← hcubic'']
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (abs_nonneg _)) hpos'' hmax

private noncomputable def interp3PtLinear {Ny Nz : ℕ} (hTop hMid hBot : Fin Ny → ℂ)
    (p : Fin Ny × Fin Nz) : ℂ :=
  let midIdx := Nz / 2
  let k := p.1
  if p.2.1 ≤ midIdx then
    let w : ℂ := ((p.2.1 : ℝ) / (midIdx : ℝ) : ℝ)
    (1 - w) * hTop k + w * hMid k
  else
    let w : ℂ := (((p.2.1 - midIdx : ℕ) : ℝ) / ((Nz - 1 - midIdx : ℕ) : ℝ) : ℝ)
    (1 - w) * hMid k + w * hBot k

/-- Three-point ($3$-pt) VURA column interpolation (Section III-A): centers the middle RIS element
$h_{\mathrm{mid}}(k)$ at the origin, rotates by `minCurvatureAngle`, fits the quadratic curve
through the top, middle, and bottom points, and samples `Nz` points equidistantly in Euclidean arc
length along the two parabolic halves (falling back to piecewise linear segments only on degenerate
same-ray or coincident inputs). -/
noncomputable def interp3Pt {Ny Nz : ℕ} (hTop hMid hBot : Fin Ny → ℂ) : Fin Ny × Fin Nz → ℂ :=
  fun p ↦
    if Nz ≤ 1 then hMid p.1
    else
      let k := p.1
      let ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
      let q1 := rotatedDiff (hTop k) (hMid k) ω
      let q3 := rotatedDiff (hBot k) (hMid k) ω
      if q1.re * q3.re < 0 then
        let a := parabolaCoeffA q1 q3; let b := parabolaCoeffB q1 q3; let midIdx := Nz / 2
        if p.2.1 ≤ midIdx then
          let s := invArcLenFrac q1.re a b (1 - (p.2.1 : ℝ) / (midIdx : ℝ))
          let x := s * q1.re
          hMid k + (↑x + Complex.I * ↑(a * x ^ 2 + b * x)) * Complex.exp (Complex.I * ↑ω)
        else
          let t := ((p.2.1 - midIdx : ℕ) : ℝ) / ((Nz - 1 - midIdx : ℕ) : ℝ)
          let s := invArcLenFrac q3.re a b t; let x := s * q3.re
          hMid k + (↑x + Complex.I * ↑(a * x ^ 2 + b * x)) * Complex.exp (Complex.I * ↑ω)
      else interp3PtLinear hTop hMid hBot p

private lemma interp3Pt_sep_of_noncollinear {pTop pMid pBot : ℂ}
    (hd1 : pTop - pMid ≠ 0) (hd3 : pBot - pMid ≠ 0)
    (hnsame : ¬∃ c : ℝ, 0 ≤ c ∧ pBot - pMid = (c : ℂ) * (pTop - pMid)) :
    (rotatedDiff pTop pMid (minCurvatureAngle pTop pMid pBot)).re *
      (rotatedDiff pBot pMid (minCurvatureAngle pTop pMid pBot)).re < 0 := by
  obtain ⟨ω1, hmem1, hsep1⟩ := exists_sep_angle hd1 hd3 hnsame
  exact sep_of_sepCubic_pos <|
    lt_of_lt_of_le (sepCubic_pos_of_sep hsep1) ((minCurvatureAngle_spec pTop pMid pBot).2 hmem1)

/-- At $l = 0$ with $N_z > 1$, $3$-pt parabolic interpolation recovers `hTop k`. -/
@[simp] theorem interp3Pt_top {Ny Nz : ℕ} (hNz : 1 < Nz) (hTop hMid hBot : Fin Ny → ℂ)
    (k : Fin Ny) : interp3Pt hTop hMid hBot (k, ⟨0, Nat.zero_lt_of_lt hNz⟩) = hTop k := by
  unfold interp3Pt
  simp only [Nat.not_le.mpr hNz, ↓reduceIte, Nat.zero_le]
  split_ifs with hsep
  · set ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
    set q1 := rotatedDiff (hTop k) (hMid k) ω
    simp only [Nat.cast_zero, zero_div, sub_zero,
      invArcLenFrac_one (left_ne_zero_of_mul (ne_of_lt hsep)), one_mul,
      (parabolaCoeff_pass hsep).1]
    rw [mul_comm Complex.I _, Complex.re_add_im]
    dsimp [q1, rotatedDiff]
    rw [mul_assoc, ← Complex.exp_add, show -Complex.I * ↑ω + Complex.I * ↑ω = 0 by ring,
      Complex.exp_zero, mul_one, add_sub_cancel]
  · simp [interp3PtLinear]

/-- At $l = N_z / 2$ with $N_z > 2$, $3$-pt parabolic interpolation recovers `hMid k`. -/
@[simp] theorem interp3Pt_mid {Ny Nz : ℕ} (hNz : 2 < Nz) (hTop hMid hBot : Fin Ny → ℂ)
    (k : Fin Ny) :
    interp3Pt hTop hMid hBot (k, ⟨Nz / 2, Nat.div_lt_self (by omega) (by norm_num)⟩) = hMid k := by
  have hnotle : ¬Nz ≤ 1 := Nat.not_le.mpr (by omega)
  have hmidR : ((Nz / 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.div_pos (by omega) (by norm_num)))
  unfold interp3Pt
  rw [ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim]
  dsimp only
  split_ifs with hsep hle
  · set ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
    set q1 := rotatedDiff (hTop k) (hMid k) ω
    rw [div_self hmidR, sub_self, invArcLenFrac_zero (left_ne_zero_of_mul (ne_of_lt hsep))]
    simp
  · exact (hle le_rfl).elim
  · dsimp [interp3PtLinear]
    rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, div_self hmidR]
    simp

/-- At $l = N_z - 1$ with $N_z > 2$, $3$-pt parabolic interpolation recovers `hBot k`. -/
@[simp] theorem interp3Pt_bot {Ny Nz : ℕ} (hNz : 2 < Nz) (hTop hMid hBot : Fin Ny → ℂ)
    (k : Fin Ny) :
    interp3Pt hTop hMid hBot (k, ⟨Nz - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) = hBot k := by
  have hnotle : ¬Nz ≤ 1 := Nat.not_le.mpr (by omega)
  have hnotle_mid : ¬Nz - 1 ≤ Nz / 2 := by omega
  have hdenR : ((Nz - 1 - Nz / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold interp3Pt
  rw [ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim]
  dsimp only
  by_cases hsep :
      (rotatedDiff (hTop k) (hMid k) (minCurvatureAngle (hTop k) (hMid k) (hBot k))).re *
        (rotatedDiff (hBot k) (hMid k) (minCurvatureAngle (hTop k) (hMid k) (hBot k))).re < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hsep).elim, ite_eq_right_iff.mpr fun h ↦ (hnotle_mid h).elim]
    set ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
    set q3 := rotatedDiff (hBot k) (hMid k) ω
    rw [div_self hdenR, invArcLenFrac_one (right_ne_zero_of_mul (ne_of_lt hsep)), one_mul,
      (parabolaCoeff_pass hsep).2, mul_comm Complex.I _, Complex.re_add_im]
    dsimp [q3, rotatedDiff]
    rw [mul_assoc, ← Complex.exp_add, show -Complex.I * ↑ω + Complex.I * ↑ω = 0 by ring,
      Complex.exp_zero, mul_one, add_sub_cancel]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hsep h).elim]
    dsimp [interp3PtLinear]
    rw [ite_eq_right_iff.mpr fun h ↦ (hnotle_mid h).elim, div_self hdenR]
    simp

/-- On the upper parabolic branch ($l \le N_z / 2$), `interp3Pt` samples at exact Euclidean
arc-length fraction $l / (N_z / 2)$ from `hTop k` toward `hMid k` along the minimum-curvature
parabola. -/
theorem interp3Pt_upper_arclen {Ny Nz : ℕ} (hNz : 2 < Nz) (hTop hMid hBot : Fin Ny → ℂ)
    (k : Fin Ny) (hd1 : hTop k - hMid k ≠ 0) (hd3 : hBot k - hMid k ≠ 0)
    (hnsame : ¬∃ c : ℝ, 0 ≤ c ∧ hBot k - hMid k = (c : ℂ) * (hTop k - hMid k))
    {l : Fin Nz} (hl : l.1 ≤ Nz / 2) :
    let ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
    let q1 := (hTop k - hMid k) * Complex.exp (-Complex.I * ↑ω)
    let q3 := (hBot k - hMid k) * Complex.exp (-Complex.I * ↑ω)
    let a := (q1.im * q3.re - q3.im * q1.re) / (q1.re * q3.re * (q1.re - q3.re))
    let b := (q3.im * q1.re ^ 2 - q1.im * q3.re ^ 2) / (q1.re * q3.re * (q1.re - q3.re))
    let q := (interp3Pt hTop hMid hBot (k, l) - hMid k) * Complex.exp (-Complex.I * ↑ω)
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      q = ((s * q1.re : ℝ) : ℂ) +
          Complex.I * ((a * (s * q1.re) ^ 2 + b * (s * q1.re) : ℝ) : ℂ) ∧
        (∫ u in s..1, |q1.re| * Real.sqrt (1 + (2 * a * (u * q1.re) + b) ^ 2)) =
          ((l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ)) *
            (∫ u in (0 : ℝ)..1, |q1.re| * Real.sqrt (1 + (2 * a * (u * q1.re) + b) ^ 2)) := by
  have hnotle : ¬Nz ≤ 1 := Nat.not_le.mpr (by omega)
  have hsep := interp3Pt_sep_of_noncollinear hd1 hd3 hnsame
  set ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
  set q1 := rotatedDiff (hTop k) (hMid k) ω; set q3 := rotatedDiff (hBot k) (hMid k) ω
  set a := parabolaCoeffA q1 q3; set b := parabolaCoeffB q1 q3
  have hq1 : q1.re ≠ 0 := left_ne_zero_of_mul (ne_of_lt hsep)
  have ht0 : 0 ≤ (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ) := by positivity
  have ht1 : (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (Nat.div_pos (by omega) (by norm_num)))).mpr (Nat.cast_le.mpr hl)
  have hspec := invArcLenFrac_spec (t := 1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ))
    hq1 a b (by linarith) (by linarith)
  refine ⟨invArcLenFrac q1.re a b (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ)), hspec.1, ?_, ?_⟩
  · have hinterp : interp3Pt hTop hMid hBot (k, l) = hMid k +
        (((invArcLenFrac q1.re a b (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ)) * q1.re : ℝ) : ℂ) +
          Complex.I * ((a * (invArcLenFrac q1.re a b (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ)) *
            q1.re) ^ 2 + b * (invArcLenFrac q1.re a b (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ)) *
            q1.re) : ℝ) : ℂ)) * Complex.exp (Complex.I * ↑ω) := by
      unfold interp3Pt
      rw [ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h hsep).elim, ite_eq_left_iff.mpr fun h ↦ (h hl).elim]
    change (interp3Pt hTop hMid hBot (k, l) - hMid k) * Complex.exp (-Complex.I * ↑ω) = _
    rw [hinterp, add_sub_cancel_left, mul_assoc, ← Complex.exp_add,
      show Complex.I * ↑ω + -Complex.I * ↑ω = 0 by ring, Complex.exp_zero, mul_one]
    rfl
  · have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
      ((continuous_parabolaArcSpeed q1.re a b).intervalIntegrable 0 1)
      ((continuous_parabolaArcSpeed q1.re a b).intervalIntegrable 0
        (invArcLenFrac q1.re a b (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ))))
    change ∫ u in invArcLenFrac q1.re a b (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ))..1,
        parabolaArcSpeed q1.re a b u =
      ((l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ)) * ∫ u in (0 : ℝ)..1, parabolaArcSpeed q1.re a b u
    have hlen : parabolaArcLen q1.re a b
        (invArcLenFrac q1.re a b (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ))) =
        (1 - (l.1 : ℝ) / ((Nz / 2 : ℕ) : ℝ)) * parabolaArcLen q1.re a b 1 := hspec.2
    dsimp [parabolaArcLen] at hlen
    linarith

/-- On the lower parabolic branch ($l > N_z / 2$), `interp3Pt` samples at exact Euclidean
arc-length fraction $(l - N_z / 2) / (N_z - 1 - N_z / 2)$ from `hMid k` toward `hBot k` along the
minimum-curvature parabola. -/
theorem interp3Pt_lower_arclen {Ny Nz : ℕ} (hNz : 2 < Nz) (hTop hMid hBot : Fin Ny → ℂ)
    (k : Fin Ny) (hd1 : hTop k - hMid k ≠ 0) (hd3 : hBot k - hMid k ≠ 0)
    (hnsame : ¬∃ c : ℝ, 0 ≤ c ∧ hBot k - hMid k = (c : ℂ) * (hTop k - hMid k))
    {l : Fin Nz} (hl : ¬l.1 ≤ Nz / 2) :
    let ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
    let q1 := (hTop k - hMid k) * Complex.exp (-Complex.I * ↑ω)
    let q3 := (hBot k - hMid k) * Complex.exp (-Complex.I * ↑ω)
    let a := (q1.im * q3.re - q3.im * q1.re) / (q1.re * q3.re * (q1.re - q3.re))
    let b := (q3.im * q1.re ^ 2 - q1.im * q3.re ^ 2) / (q1.re * q3.re * (q1.re - q3.re))
    let q := (interp3Pt hTop hMid hBot (k, l) - hMid k) * Complex.exp (-Complex.I * ↑ω)
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      q = ((s * q3.re : ℝ) : ℂ) +
          Complex.I * ((a * (s * q3.re) ^ 2 + b * (s * q3.re) : ℝ) : ℂ) ∧
        (∫ u in (0 : ℝ)..s, |q3.re| * Real.sqrt (1 + (2 * a * (u * q3.re) + b) ^ 2)) =
          (((l.1 - Nz / 2 : ℕ) : ℝ) / ((Nz - 1 - Nz / 2 : ℕ) : ℝ)) *
            (∫ u in (0 : ℝ)..1, |q3.re| * Real.sqrt (1 + (2 * a * (u * q3.re) + b) ^ 2)) := by
  have hnotle : ¬Nz ≤ 1 := Nat.not_le.mpr (by omega)
  have hsep := interp3Pt_sep_of_noncollinear hd1 hd3 hnsame
  set ω := minCurvatureAngle (hTop k) (hMid k) (hBot k)
  set q1 := rotatedDiff (hTop k) (hMid k) ω; set q3 := rotatedDiff (hBot k) (hMid k) ω
  set a := parabolaCoeffA q1 q3; set b := parabolaCoeffB q1 q3
  have hq3 : q3.re ≠ 0 := right_ne_zero_of_mul (ne_of_lt hsep)
  have ht0 : 0 ≤ ((l.1 - Nz / 2 : ℕ) : ℝ) / ((Nz - 1 - Nz / 2 : ℕ) : ℝ) := by positivity
  have ht1 : ((l.1 - Nz / 2 : ℕ) : ℝ) / ((Nz - 1 - Nz / 2 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
  have hspec := invArcLenFrac_spec hq3 a b ht0 ht1
  refine ⟨invArcLenFrac q3.re a b (((l.1 - Nz / 2 : ℕ) : ℝ) / ((Nz - 1 - Nz / 2 : ℕ) : ℝ)),
    hspec.1, ?_, ?_⟩
  · have hinterp : interp3Pt hTop hMid hBot (k, l) = hMid k +
        (((invArcLenFrac q3.re a b (((l.1 - Nz / 2 : ℕ) : ℝ) / ((Nz - 1 - Nz / 2 : ℕ) : ℝ)) *
            q3.re : ℝ) : ℂ) +
          Complex.I * ((a * (invArcLenFrac q3.re a b (((l.1 - Nz / 2 : ℕ) : ℝ) /
            ((Nz - 1 - Nz / 2 : ℕ) : ℝ)) * q3.re) ^ 2 + b * (invArcLenFrac q3.re a b
            (((l.1 - Nz / 2 : ℕ) : ℝ) / ((Nz - 1 - Nz / 2 : ℕ) : ℝ)) * q3.re) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ↑ω) := by
      unfold interp3Pt
      rw [ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h hsep).elim, ite_eq_right_iff.mpr fun h ↦ (hl h).elim]
    change (interp3Pt hTop hMid hBot (k, l) - hMid k) * Complex.exp (-Complex.I * ↑ω) = _
    rw [hinterp, add_sub_cancel_left, mul_assoc, ← Complex.exp_add,
      show Complex.I * ↑ω + -Complex.I * ↑ω = 0 by ring, Complex.exp_zero, mul_one]
    rfl
  · exact hspec.2

/-- Full $N_z$-pt VURA estimation operator requiring $N' = N_y N_z$ active elements and no
interpolation. -/
def interpNzPt {Ny Nz : ℕ} (hFull : Fin Ny × Fin Nz → ℂ) : Fin Ny × Fin Nz → ℂ :=
  hFull

@[simp] theorem interpNzPt_apply {Ny Nz : ℕ} (hFull : Fin Ny × Fin Nz → ℂ) (p : Fin Ny × Fin Nz) :
    interpNzPt hFull p = hFull p := by rfl

/-- Flatten a 2D VURA channel estimate indexed by `(Fin Ny × Fin Nz)` into an $N$-element vector
in `Fin (Ny * Nz) → ℂ` via the canonical Kronecker equivalence `finProdFinEquiv`. -/
def flattenVuraEst {Ny Nz : ℕ} (h : Fin Ny × Fin Nz → ℂ) : Fin (Ny * Nz) → ℂ :=
  fun i ↦ h (finProdFinEquiv.symm i)

@[simp] theorem flattenVuraEst_apply {Ny Nz : ℕ} (h : Fin Ny × Fin Nz → ℂ) (i : Fin (Ny * Nz)) :
    flattenVuraEst h i = h (finProdFinEquiv.symm i) := by rfl

end Papers.arxiv_2210_09605
