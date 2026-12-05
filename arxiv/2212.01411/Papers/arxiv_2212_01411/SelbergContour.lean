module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSquareApprox

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Vertical Contour Shifts Across Simple Poles

This module provides multi-pole vertical contour-shift lemmas with Gaussian vertical decay for
meromorphic functions and Riemann zeta products, used in the smoothed approximate functional
equation for `‖ζ(σ + it)‖²`.

## Main declarations

- `exists_holo_sub_simple_poles`, `riemannZeta_simple_pole_mul`, `div_id_simple_pole`:
  local simple-pole decompositions for meromorphic functions and `riemannZeta` products.
- `vertical_shift_simple_poles`: vertical contour shift with Gaussian decay across finitely many
  simple poles strictly inside a vertical strip.

## Source correspondence

- `Selberg_Multivariate_Rate_of_Convergence.tex`, Lemma 3: vertical contour-shift infrastructure.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

/-! ### Multi-pole vertical contour shift with Gaussian decay -/

private lemma riemannZeta₁_one : riemannZeta₁ 1 = 1 := by
  refine tendsto_nhds_unique (differentiable_riemannZeta₁.continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (riemannZeta_residue_one.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]

/-- Subtracting finitely many simple-pole principal parts from a function differentiable on
`U \ P` yields a holomorphic function on the open set `U`. -/
theorem exists_holo_sub_simple_poles {U : Set ℂ} (hU : IsOpen U) {P : Finset ℂ}
    {F res : ℂ → ℂ} (hF : DifferentiableOn ℂ F (U \ (P : Set ℂ)))
    (hloc : ∀ p ∈ P, p ∈ U → ∃ g : ℂ → ℂ, DifferentiableAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, F w = res p * (w - p)⁻¹ + g w) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R U ∧
      ∀ w ∈ U, w ∉ P → R w = F w - ∑ p ∈ P, res p * (w - p)⁻¹ := by
  classical
  let gC : ℂ → ℂ → ℂ := fun p ↦
    if h : p ∈ P ∧ p ∈ U then (hloc p h.1 h.2).choose else fun _ ↦ 0
  let R : ℂ → ℂ := fun w ↦
    if hw : w ∈ P ∧ w ∈ U then gC w w - ∑ q ∈ P.erase w, res q * (w - q)⁻¹
    else F w - ∑ q ∈ P, res q * (w - q)⁻¹
  refine ⟨R, fun w hwU ↦ ?_, fun w _ hwP ↦ by simp only [R, hwP, false_and, ↓reduceDIte]⟩
  by_cases hwP : w ∈ P
  · have hspec := (hloc w hwP hwU).choose_spec
    have hg_d : DifferentiableAt ℂ (gC w) w := by
      simpa only [gC, hwP, hwU, and_self, ↓reduceDIte] using hspec.1
    have hsum_d : DifferentiableAt ℂ (fun z : ℂ ↦ ∑ q ∈ P.erase w, res q * (z - q)⁻¹) w :=
      DifferentiableAt.fun_sum fun q hq ↦ (differentiableAt_const _).mul
        ((differentiableAt_id.sub_const q).inv (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm))
    refine ((hg_d.sub hsum_d).congr_of_eventuallyEq ?_).differentiableWithinAt
    have hV : IsOpen (U \ ((P.erase w : Finset ℂ) : Set ℂ)) :=
      hU.sdiff (P.erase w).finite_toSet.isClosed
    have hloc_w : ∀ᶠ z in 𝓝[≠] w, F z = res w * (z - w)⁻¹ + gC w z := by
      simpa only [gC, hwP, hwU, and_self, ↓reduceDIte] using hspec.2
    rw [eventually_nhdsWithin_iff] at hloc_w
    filter_upwards [hV.mem_nhds ⟨hwU, by simp⟩, hloc_w] with z hzV hzEq
    dsimp only [Pi.sub_apply]
    by_cases hzw : z = w
    · subst hzw; simp only [R, hwP, hwU, and_self, ↓reduceDIte]
    · have hznotP : z ∉ P := fun hzP ↦ hzV.2 (Finset.mem_erase.mpr ⟨hzw, hzP⟩)
      have hsplit := (Finset.add_sum_erase P (fun q ↦ res q * (z - q)⁻¹) hwP).symm
      simp only [R, hznotP, false_and, ↓reduceDIte, hsplit, hzEq hzw]; ring
  · have hV : IsOpen (U \ (P : Set ℂ)) := hU.sdiff P.finite_toSet.isClosed
    have hFd := (hF w ⟨hwU, hwP⟩).differentiableAt (hV.mem_nhds ⟨hwU, hwP⟩)
    have hsum_d : DifferentiableAt ℂ (fun z : ℂ ↦ ∑ q ∈ P, res q * (z - q)⁻¹) w :=
      DifferentiableAt.fun_sum fun q hq ↦ (differentiableAt_const _).mul
        ((differentiableAt_id.sub_const q).inv (sub_ne_zero.mpr fun h ↦ by subst h; exact hwP hq))
    refine ((hFd.sub hsum_d).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV.mem_nhds ⟨hwU, hwP⟩] with z hz
    have hznotP : z ∉ P := hz.2
    simp only [R, hznotP, false_and, ↓reduceDIte, Pi.sub_apply]

/-- Local simple-pole decomposition for `riemannZeta (a + b * w) * H w` at `a + b * p = 1`,
where `H` is holomorphic on an open neighborhood `U` of `p`. -/
theorem riemannZeta_simple_pole_mul {a b p : ℂ} (hb : b ≠ 0) (hp : a + b * p = 1)
    {U : Set ℂ} (hU : IsOpen U) (hpU : p ∈ U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, riemannZeta (a + b * w) * H w = (b⁻¹ * H p) * (w - p)⁻¹ + g w := by
  let g : ℂ → ℂ := fun w ↦ b⁻¹ * dslope H p w + dslope riemannZeta₁ 1 (a + b * w) * H w
  have hdH := ((Complex.differentiableOn_dslope (hU.mem_nhds hpU)).mpr hH).differentiableAt
    (hU.mem_nhds hpU)
  have hdZ : DifferentiableAt ℂ (dslope riemannZeta₁ 1) (a + b * p) := by
    rw [hp]; exact ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      differentiable_riemannZeta₁.differentiableOn).differentiableAt Filter.univ_mem
  refine ⟨g, ((differentiableAt_const b⁻¹).mul hdH).add ((hdZ.comp p ((differentiableAt_const a).add
    ((differentiableAt_const b).mul differentiableAt_id))).mul
      ((hH p hpU).differentiableAt (hU.mem_nhds hpU))), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hwp : w - p ≠ 0 := sub_ne_zero.mpr hw
  have hz1 : a + b * w - 1 = b * (w - p) := by rw [← hp]; ring
  have hne1 : a + b * w ≠ 1 := fun h ↦ (mul_ne_zero hb hwp) (by rw [← hz1, h, sub_self])
  have hζ : riemannZeta (a + b * w) = b⁻¹ * (w - p)⁻¹ + dslope riemannZeta₁ 1 (a + b * w) := by
    rw [riemannZeta_eq_inv_sub_mul hne1, dslope_of_ne _ hne1, slope_def_field,
      riemannZeta₁_one, hz1]; field_simp [hb, hwp]; ring
  have hHw : H w = H p + (w - p) * dslope H p w := by
    rw [dslope_of_ne _ hw, slope_def_field]; field_simp [hwp]; ring
  dsimp only [g]; rw [hζ, add_mul, hHw]; field_simp [hb, hwp]; ring

/-- Local simple-pole decomposition for `H w / w` at `w = 0`, where `H` is holomorphic on an
open neighborhood `U` of `0`. -/
theorem div_id_simple_pole {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w / w = H 0 * (w - 0)⁻¹ + g w := by
  refine ⟨dslope H 0, ((Complex.differentiableOn_dslope (hU.mem_nhds h0U)).mpr hH).differentiableAt
    (hU.mem_nhds h0U), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [dslope_of_ne _ hw, slope_def_field, sub_zero]; field_simp [hw]; ring

private lemma rectInt_finset_sum_inv_sub {P : Finset ℂ} {res : ℂ → ℂ} {a b c d : ℝ}
    (hP_re : ∀ p ∈ P, a < p.re ∧ p.re < b) (hP_im : ∀ p ∈ P, c < p.im ∧ p.im < d) :
    ContinuousOn (fun z : ℂ ↦ ∑ p ∈ P, res p * (z - p)⁻¹)
        (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) ∧
      rectInt (fun z : ℂ ↦ ∑ p ∈ P, res p * (z - p)⁻¹) a b c d =
        2 * (π : ℂ) * I * ∑ p ∈ P, res p := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨by simp [continuousOn_const], by simp [rectInt_def]⟩
  | @insert p s hp ih =>
    have hp_re := hP_re p (Finset.mem_insert_self p s)
    have hp_im := hP_im p (Finset.mem_insert_self p s)
    obtain ⟨hc_s, hr_s⟩ := ih (fun q hq ↦ hP_re q (Finset.mem_insert_of_mem hq))
      (fun q hq ↦ hP_im q (Finset.mem_insert_of_mem hq))
    have hc_p : ContinuousOn (fun z : ℂ ↦ res p * (z - p)⁻¹)
        (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) :=
      continuousOn_const.mul (continuousOn_rectEdges_inv_sub hp_re.1.ne' hp_re.2.ne
        hp_im.1.ne' hp_im.2.ne)
    rw [show (fun z : ℂ ↦ ∑ q ∈ insert p s, res q * (z - q)⁻¹) =
      fun z : ℂ ↦ res p * (z - p)⁻¹ + ∑ q ∈ s, res q * (z - q)⁻¹ from
        funext fun _ ↦ Finset.sum_insert hp]
    refine ⟨hc_p.add hc_s, ?_⟩
    rw [rectInt_add_continuous hc_p hc_s, rectInt_const_mul,
      rectInt_inv_sub hp_re.1 hp_re.2 hp_im.1 hp_im.2, hr_s, Finset.sum_insert hp]; ring

private lemma rpow_mul_exp_neg_sq_le {B U : ℝ} (hU : 1 ≤ U) :
    (1 + U) ^ B * Real.exp (-(U ^ 2)) ≤
      ((⌈B⌉₊.factorial : ℝ) * Real.exp 2) * Real.exp (-(U ^ 2 / 2)) := by
  set k : ℕ := ⌈B⌉₊
  have h1 : (1 + U) ^ B ≤ (1 + U) ^ k :=
    (Real.rpow_natCast (1 + U) k) ▸ Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + U) :=
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp (1 + U) (by linarith) k)).trans_eq (mul_comm _ _)
  calc (1 + U) ^ B * Real.exp (-(U ^ 2))
      ≤ (k.factorial : ℝ) * Real.exp (1 + U) * Real.exp (-(U ^ 2)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(U ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (U - 1)])) (by positivity)
    _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by rw [Real.exp_add, mul_assoc]

/-- **Vertical contour shift with Gaussian decay across finitely many simple poles**:
if `F` has simple poles in `P ⊂ {a < Re w < b}` with residues `res p`, extends holomorphically
to `{a - η < Re w < b + η}` after subtracting `∑ p ∈ P, res p / (w - p)`, and satisfies
`‖F(x + iy)‖ ≤ C (1 + |y|)^B exp(-y²)` for `a ≤ x ≤ b` and `|y| ≥ Y₀`, then `F` is integrable
on both boundary lines `Re w = a, b` and the difference of `(2π)⁻¹ ∫ F` equals `∑ p ∈ P, res p`. -/
theorem vertical_shift_simple_poles {F : ℂ → ℂ} {P : Finset ℂ} {res : ℂ → ℂ}
    {a b η C B Y₀ : ℝ} (hab : a < b) (hη : 0 < η) (hC : 0 ≤ C) (hB : 0 ≤ B) (hY₀ : 1 ≤ Y₀)
    (hP_re : ∀ p ∈ P, a < p.re ∧ p.re < b)
    (hR_holo : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {w : ℂ | a - η < w.re ∧ w.re < b + η} ∧
      ∀ w, a - η < w.re → w.re < b + η → w ∉ P → R w = F w - ∑ p ∈ P, res p * (w - p)⁻¹)
    (hbound : ∀ x y : ℝ, a ≤ x → x ≤ b → Y₀ ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ B * Real.exp (-(y ^ 2))) :
    Integrable (fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)) = ∑ p ∈ P, res p := by
  obtain ⟨R, hR_diff, hR_eq⟩ := hR_holo
  set U0 : Set ℂ := {w : ℂ | a - η < w.re ∧ w.re < b + η}
  set Y₁ : ℝ := max Y₀ (1 + ∑ p ∈ P, |p.im|)
  have hY₁_ge : Y₀ ≤ Y₁ := le_max_left _ _
  have hrect_U : ∀ U : ℝ, Y₁ ≤ U → rectInt F a b (-U) U = 2 * (π : ℂ) * I * ∑ p ∈ P, res p :=
      fun U hU ↦ by
    have hP_im : ∀ p ∈ P, -U < p.im ∧ p.im < U := fun p hp ↦ abs_lt.mp (lt_of_lt_of_le (by
      have := Finset.single_le_sum (fun q _ ↦ abs_nonneg q.im) hp
      linarith [le_max_right Y₀ (1 + ∑ q ∈ P, |q.im|)]) hU)
    have hsub : Set.Icc a b ×ℂ Set.Icc (-U) U ⊆ U0 := fun z hz ↦ by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, _⟩
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hoff : ∀ z ∈ Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U,
        a - η < z.re ∧ z.re < b + η ∧ z ∉ P := fun z hz ↦ by
      rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (by linarith : -U ≤ U)] at hz
      rcases hz with hz | hz
      · rcases Complex.mem_reProdIm.mp hz with ⟨hre, him⟩
        refine ⟨by linarith [hre.1], by linarith [hre.2], fun hzP ↦ ?_⟩
        have := hP_im z hzP; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at him
        rcases him with h1 | h1 <;> linarith
      · rcases Complex.mem_reProdIm.mp hz with ⟨hre, _⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
        refine ⟨by rcases hre with h | h <;> linarith, by rcases hre with h | h <;> linarith,
          fun hzP ↦ ?_⟩
        have := hP_re z hzP; rcases hre with h | h <;> linarith
    have heq : ∀ z ∈ Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U,
        F z = R z + ∑ p ∈ P, res p * (z - p)⁻¹ := fun z hz ↦ by
      rw [hR_eq _ (hoff z hz).1 (hoff z hz).2.1 (hoff z hz).2.2]; ring
    have hcongr : rectInt F a b (-U) U =
        rectInt (fun z ↦ R z + ∑ p ∈ P, res p * (z - p)⁻¹) a b (-U) U :=
      rectInt_congr
        (fun x hx ↦ heq _ (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩)))
        (fun x hx ↦ heq _ (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩)))
        (fun y hy ↦ heq _ (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩)))
        (fun y hy ↦ heq _ (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩)))
    obtain ⟨hc_sum, hrect_sum⟩ := rectInt_finset_sum_inv_sub (res := res) hP_re hP_im
    rw [hcongr, rectInt_add_continuous
      (hR_diff.continuousOn.mono fun z hz ↦ ⟨(hoff z hz).1, (hoff z hz).2.1⟩) hc_sum,
      rectInt_eq_zero_of_diff hab.le (by linarith) (hR_diff.mono hsub), zero_add, hrect_sum]
  have hF_vert : ∀ x : ℝ, (x = a ∨ x = b) →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hx ↦ by
    have hx_lo : a ≤ x := by rcases hx with rfl | rfl <;> linarith
    have hx_hi : x ≤ b := by rcases hx with rfl | rfl <;> linarith
    have hU0_open : IsOpen U0 := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := by
      have hRc : Continuous (fun v : ℝ ↦ R ((x : ℂ) + (v : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun y ↦ by
          have hmem : (x : ℂ) + (y : ℂ) * I ∈ U0 := by
            simp only [U0, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
            exact ⟨by linarith, by linarith⟩
          exact ContinuousAt.comp (g := R) (f := fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I)
            ((hR_diff _ hmem).differentiableAt (hU0_open.mem_nhds hmem)).continuousAt (by fun_prop)
      have hSc : Continuous (fun v : ℝ ↦ ∑ p ∈ P, res p * (((x : ℂ) + (v : ℂ) * I) - p)⁻¹) :=
        continuous_finsetSum _ fun p hp ↦ continuous_const.mul ((Continuous.sub (by fun_prop)
          continuous_const).inv₀ fun v h0 ↦ by
            have := congrArg Complex.re h0; simp at this
            have := hP_re p hp; rcases hx with rfl | rfl <;> linarith)
      refine (hRc.add hSc).congr fun v ↦ ?_
      have hnotP : (x : ℂ) + (v : ℂ) * I ∉ P := fun hmemP ↦ by
        have := hP_re _ hmemP; simp at this; rcases hx with rfl | rfl <;> linarith
      have hre : ((x : ℂ) + (v : ℂ) * I).re = x := by simp
      dsimp only [Pi.add_apply]
      rw [hR_eq _ (by rw [hre]; linarith) (by rw [hre]; linarith) hnotP]; ring
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -Y₀) (b := Y₀)).exists_bound_of_continuousOn hcont.continuousOn
    refine ((integrable_rpow_mul_exp_neg_sq B).const_mul (max C (Mc * Real.exp (Y₀ ^ 2)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : Y₀ ≤ |y|
    · exact (hbound x y hx_lo hx_hi hy).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-Y₀) Y₀ := abs_le.mp hy.le
      have hbd := hMc y hym
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖
          ≤ Mc * Real.exp (Y₀ ^ 2) * (1 * Real.exp (-(Y₀ ^ 2))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            exact hbd
        _ ≤ max C (Mc * Real.exp (Y₀ ^ 2)) * ((1 + |y|) ^ B * Real.exp (-(y ^ 2))) :=
            mul_le_mul (le_max_right _ _) (mul_le_mul
              (Real.one_le_rpow (by linarith [abs_nonneg y]) hB)
              (Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2]))
              (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
  have hint_b := hF_vert b (Or.inr rfl)
  have hint_a := hF_vert a (Or.inl rfl)
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((sgn * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set Ch : ℝ := (b - a) * C * ((⌈B⌉₊.factorial : ℝ) * Real.exp 2)
    have htail : Tendsto (fun U : ℝ ↦ Ch * Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))).const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop Y₀] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsU : |sgn * U| = U := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg (by linarith)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C * (1 + U) ^ B * Real.exp (-(U ^ 2))) fun x hx ↦ by
        rw [Set.uIoc_of_le hab.le] at hx
        have h := hbound x (sgn * U) hx.1.le hx.2 (by rw [hsU]; exact hU)
        have hsq : (sgn * U) ^ 2 = U ^ 2 := by rw [← sq_abs (sgn * U), hsU]
        simpa only [hsU, hsq] using h
    refine hbd.trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a),
      show C * (1 + U) ^ B * Real.exp (-(U ^ 2)) * (b - a) =
        (b - a) * C * ((1 + U) ^ B * Real.exp (-(U ^ 2))) by ring]
    exact (mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_sq_le (hY₀.trans hU))
      (mul_nonneg (by linarith) hC)).trans_eq (by dsimp only [Ch]; ring)
  have hlim : Tendsto (fun U : ℝ ↦ rectInt F a b (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz 1 (by norm_num)
    simpa only [rectInt_def, Complex.ofReal_neg, sub_zero, zero_add, id_eq] using
      ((hbot.sub htop).add ((intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot
        tendsto_id).const_mul I)).sub ((intervalIntegral_tendsto_integral hint_a
          tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ge_atTop Y₁] with _ hU; exact (hrect_U _ hU).symm)) hlim
  refine ⟨hint_b, hint_a, ?_⟩
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
  calc 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))
      = I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
          I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)) := by field_simp [hpi]
    _ = 2 * (π : ℂ) * I * ∑ p ∈ P, res p := hEq.symm


end RiemannZeta

end Papers.arxiv_2212_01411
