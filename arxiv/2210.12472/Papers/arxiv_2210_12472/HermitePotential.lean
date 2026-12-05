module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Optimal Antipodal
   Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering", arXiv:2210.12472,
   https://arxiv.org/abs/2210.12472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2210_12472.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Hermite Quadratic Lower Bounds and Polarization of the Regular Cross-Polytope

Formalization of Sections 5 and 6 of Sergiy Borodachov's paper
*Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
(`arXiv:2210.12472v1`), using only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.12472».hermite_quadratic_le_even`,
  `Papers.«arxiv-2210.12472».hermite_quadratic_le_dotPotential`:
  even Hermite quadratic lower bound on $(-1, 1)$ and its `EReal` extension to $[-1, 1]$.
* `Papers.«arxiv-2210.12472».pointPotential_stdCrossPolytope_dualCube`,
  `Papers.«arxiv-2210.12472».theorem_mstiff_min_at_dualCube`,
  `Papers.«arxiv-2210.12472».theorem_mstiff_polarization_eq`:
  Theorem `\ref{mstiff}`, locating the absolute minima of $p^g(\widetilde{\omega}_{2d}, \cdot)$
  at the vertices of the dual cube and evaluating $P^g(\widetilde{\omega}_{2d}, S^{d-1})$.
* `Papers.«arxiv-2210.12472».configPolarization_of_isRegularCrossPolytope`:
  orthogonal invariance of $P^g(\omega_{2d}, S^{d-1})$ for regular cross-polytopes.
* `Papers.«arxiv-2210.12472».monotoneOn_evenSym_of_deriv2_nonneg`,
  `Papers.«arxiv-2210.12472».strictMonoOn_evenSym_of_deriv2_pos`,
  `Papers.«arxiv-2210.12472».configPolarization_le_dualCube_val_of_isCentered`,
  `Papers.«arxiv-2210.12472».configPolarization_le_of_isCentered`,
  `Papers.«arxiv-2210.12472».abs_inner_eq_inv_sqrt_of_polarization_eq`:
  Section 6 monotonicity, centered-configuration polarization upper bound, and equality
  characterization helper.

## Source correspondence

* Section 5, Theorem `\ref{mstiff}` (`main.tex:295-321`):
  `hermite_quadratic_le_even`, `hermite_quadratic_le_dotPotential`,
  `pointPotential_stdCrossPolytope_dualCube`, `theorem_mstiff_min_at_dualCube`,
  `theorem_mstiff_polarization_eq`.
* Section 6, Proofs of Corollaries `\ref{polarization}` and `\ref{uniqueness}`
  (`main.tex:181-190, 332-351`):
  `configPolarization_of_isRegularCrossPolytope`, `monotoneOn_evenSym_of_deriv2_nonneg`,
  `strictMonoOn_evenSym_of_deriv2_pos`, `configPolarization_le_dualCube_val_of_isCentered`,
  `configPolarization_le_of_isCentered`, `abs_inner_eq_inv_sqrt_of_polarization_eq`.
-/

public section

namespace Papers.arxiv_2210_12472

open scoped InnerProductSpace
open Metric Set Filter Topology

section RealCalculusHelpers

private theorem neg_mem_Ioo_neg_one_one {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    -t ∈ Set.Ioo (-1 : ℝ) 1 := by
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem hasDerivAt_comp_neg {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioo (-1) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ f (-x)) (-deriv f (-t)) t := by
  have hnt : -t ∈ Set.Ioo (-1 : ℝ) 1 := neg_mem_Ioo_neg_one_one ht
  have hdf : HasDerivAt f (deriv f (-t)) (-t) :=
    ((hf (-t) hnt).differentiableAt (isOpen_Ioo.mem_nhds hnt)).hasDerivAt
  have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
  have hcomp : HasDerivAt (fun x ↦ f (-x)) (deriv f (-t) * (-1)) t := hdf.comp t hneg
  rwa [mul_neg_one] at hcomp

private theorem deriv_neg_of_even {h : ℝ → ℝ}
    (heven : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, h (-t) = h t)
    (hd1 : DifferentiableOn ℝ h (Set.Ioo (-1) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv h (-t) = -deriv h t := by
  have heq : (fun x ↦ h (-x)) =ᶠ[𝓝 t] h :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (-1) 1, isOpen_Ioo.mem_nhds ht, fun x hx ↦ heven x hx⟩
  have hd_neg : deriv (fun x ↦ h (-x)) t = -deriv h (-t) :=
    (hasDerivAt_comp_neg hd1 ht).deriv
  rw [heq.deriv_eq] at hd_neg
  linarith

private theorem hasDerivAt_evenSym {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ f x + f (-x)) (deriv f t - deriv f (-t)) t := by
  have hf1 : HasDerivAt f (deriv f t) t :=
    ((hd1 t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hf2 : HasDerivAt (fun x ↦ f (-x)) (-deriv f (-t)) t := hasDerivAt_comp_neg hd1 ht
  have hadd : HasDerivAt (fun x ↦ f x + f (-x)) (deriv f t + -deriv f (-t)) t := hf1.add hf2
  rwa [← sub_eq_add_neg] at hadd

private theorem differentiableOn_evenSym {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1)) :
    DifferentiableOn ℝ (fun x ↦ f x + f (-x)) (Set.Ioo (-1) 1) :=
  fun _ ht ↦ (hasDerivAt_evenSym hd1 ht).differentiableAt.differentiableWithinAt

private theorem deriv_evenSym {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun x ↦ f x + f (-x)) t = deriv f t - deriv f (-t) :=
  (hasDerivAt_evenSym hd1 ht).deriv

private theorem hasDerivAt_deriv_evenSym {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv f) (Set.Ioo (-1) 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (fun x ↦ f x + f (-x)))
      (deriv (deriv f) t + deriv (deriv f) (-t)) t := by
  have heq : deriv (fun x ↦ f x + f (-x)) =ᶠ[𝓝 t] fun x ↦ deriv f x - deriv f (-x) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (-1) 1, isOpen_Ioo.mem_nhds ht, fun x hx ↦ deriv_evenSym hd1 hx⟩
  have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((hd2 t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hdf2 : HasDerivAt (fun x ↦ deriv f (-x)) (-deriv (deriv f) (-t)) t :=
    hasDerivAt_comp_neg hd2 ht
  have hsub : HasDerivAt (fun x ↦ deriv f x - deriv f (-x))
      (deriv (deriv f) t - -deriv (deriv f) (-t)) t := hdf1.sub hdf2
  rw [sub_neg_eq_add] at hsub
  exact hsub.congr_of_eventuallyEq heq

private theorem differentiableOn_deriv_evenSym {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv f) (Set.Ioo (-1) 1)) :
    DifferentiableOn ℝ (deriv (fun x ↦ f x + f (-x))) (Set.Ioo (-1) 1) :=
  fun _ ht ↦ (hasDerivAt_deriv_evenSym hd1 hd2 ht).differentiableAt.differentiableWithinAt

private theorem deriv2_evenSym {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv f) (Set.Ioo (-1) 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (fun x ↦ f x + f (-x))) t = deriv (deriv f) t + deriv (deriv f) (-t) :=
  (hasDerivAt_deriv_evenSym hd1 hd2 ht).deriv

private theorem not_convexOn_of_lt_of_le {s : Set ℝ} {φ : ℝ → ℝ} (hconv : ConvexOn ℝ s φ)
    (x y z : ℝ) (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z)
    (h1 : φ x < φ y) (h2 : φ z ≤ φ y) : False := by
  have hxz : 0 < z - x := by linarith
  let w₁ : ℝ := (z - y) / (z - x)
  let w₂ : ℝ := (y - x) / (z - x)
  have hw₁ : 0 < w₁ := div_pos (by linarith) hxz
  have hw₂ : 0 < w₂ := div_pos (by linarith) hxz
  have hwsum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp
    ring
  have hcomb : w₁ • x + w₂ • z = y := by
    simp only [smul_eq_mul, w₁, w₂]
    field_simp
    ring
  have hineq := hconv.2 hx hz (le_of_lt hw₁) (le_of_lt hw₂) hwsum
  rw [hcomb] at hineq
  simp only [smul_eq_mul] at hineq
  have hstrict : w₁ * φ x + w₂ * φ z < φ y := by
    have hlt1 : w₁ * φ x < w₁ * φ y := mul_lt_mul_of_pos_left h1 hw₁
    have hle2 : w₂ * φ z ≤ w₂ * φ y := mul_le_mul_of_nonneg_left h2 (le_of_lt hw₂)
    calc
      w₁ * φ x + w₂ * φ z < w₁ * φ y + w₂ * φ y := by linarith
      _ = (w₁ + w₂) * φ y := by ring
      _ = φ y := by rw [hwsum, one_mul]
  linarith

/-- Hermite quadratic lower bound for an even function on $(-1, 1)$ with convex second
derivative (`main.tex:308-311`). -/
theorem hermite_quadratic_le_even {h : ℝ → ℝ}
    (heven : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, h (-t) = h t)
    (hd1 : DifferentiableOn ℝ h (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv h) (Set.Ioo (-1) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv h)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (deriv h c / (2 * c)) * t ^ 2 + (h c - (deriv h c / (2 * c)) * c ^ 2) ≤ h t := by
  let a : ℝ := deriv h c / (2 * c)
  let b : ℝ := h c - a * c ^ 2
  let v : ℝ → ℝ := fun t ↦ h t - (a * t ^ 2 + b)
  have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hnc_mem : -c ∈ Set.Ioo (-1 : ℝ) 1 := neg_mem_Ioo_neg_one_one hc_mem
  have hv_even : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, v (-t) = v t := by
    intro t ht
    dsimp [v]
    rw [heven t ht]
    ring
  have hv_c : v c = 0 := by dsimp [v, b]; ring
  have hv_nc : v (-c) = 0 := by rw [hv_even c hc_mem, hv_c]
  have hv_hasDeriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt v (deriv h t - 2 * a * t) t := by
    intro t ht
    have hdh : HasDerivAt h (deriv h t) t :=
      ((hd1 t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hdp : HasDerivAt (fun x ↦ a * x ^ 2 + b) (2 * a * t) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hp.const_mul a).add_const b
    exact hdh.sub hdp
  have hv_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, deriv v t = deriv h t - 2 * a * t :=
    fun t ht ↦ (hv_hasDeriv t ht).deriv
  have hv_diff : DifferentiableOn ℝ v (Set.Ioo (-1) 1) :=
    fun t ht ↦ (hv_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hv_deriv_c : deriv v c = 0 := by
    rw [hv_deriv c hc_mem]
    dsimp [a]
    have h2c : (2 * c : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hv_deriv_nc : deriv v (-c) = 0 := by
    rw [hv_deriv (-c) hnc_mem, deriv_neg_of_even heven hd1 hc_mem]
    dsimp [a]
    have h2c : (2 * c : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hv_hasDeriv2 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (deriv v) (deriv (deriv h) t - 2 * a) t := by
    intro t ht
    have heq : deriv v =ᶠ[𝓝 t] fun x ↦ deriv h x - 2 * a * x :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo (-1) 1, isOpen_Ioo.mem_nhds ht, fun x hx ↦ hv_deriv x hx⟩
    have hdh2 : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
      ((hd2 t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * a * x) (2 * a) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * a)
    exact (hdh2.sub hlin).congr_of_eventuallyEq heq
  have hv_deriv2 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, deriv (deriv v) t = deriv (deriv h) t - 2 * a :=
    fun t ht ↦ (hv_hasDeriv2 t ht).deriv
  have hv_diff2 : DifferentiableOn ℝ (deriv v) (Set.Ioo (-1) 1) :=
    fun t ht ↦ (hv_hasDeriv2 t ht).differentiableAt.differentiableWithinAt
  have hv_conv2 : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv v)) := by
    refine ⟨convex_Ioo (-1) 1, fun x hx y hy w₁ w₂ hw₁ hw₂ hsum ↦ ?_⟩
    have hcomb : w₁ • x + w₂ • y ∈ Set.Ioo (-1 : ℝ) 1 :=
      convex_Ioo (-1) 1 hx hy hw₁ hw₂ hsum
    rw [hv_deriv2 _ hcomb, hv_deriv2 x hx, hv_deriv2 y hy]
    have hineq := hconv.2 hx hy hw₁ hw₂ hsum
    simp only [smul_eq_mul] at hineq ⊢
    have hlin : w₁ * (deriv (deriv h) x - 2 * a) + w₂ * (deriv (deriv h) y - 2 * a) =
        w₁ * deriv (deriv h) x + w₂ * deriv (deriv h) y - 2 * a := by
      linear_combination -(2 * a) * hsum
    linarith
  have hmvt_v : ∀ x y : ℝ, -1 < x → x < y → y < 1 →
      ∃ s ∈ Set.Ioo x y, deriv v s = (v y - v x) / (y - x) := by
    intro x y hx hxy hy
    have hsub_icc : Set.Icc x y ⊆ Set.Ioo (-1) 1 :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hsub_ioo : Set.Ioo x y ⊆ Set.Ioo (-1) 1 := Set.Ioo_subset_Icc_self.trans hsub_icc
    exact exists_deriv_eq_slope v hxy
      (hv_diff.mono hsub_icc).continuousOn (hv_diff.mono hsub_ioo)
  have hmvt_dv : ∀ x y : ℝ, -1 < x → x < y → y < 1 →
      ∃ τ ∈ Set.Ioo x y, deriv (deriv v) τ = (deriv v y - deriv v x) / (y - x) := by
    intro x y hx hxy hy
    have hsub_icc : Set.Icc x y ⊆ Set.Ioo (-1) 1 :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hsub_ioo : Set.Ioo x y ⊆ Set.Ioo (-1) 1 := Set.Ioo_subset_Icc_self.trans hsub_icc
    exact exists_deriv_eq_slope (deriv v) hxy
      (hv_diff2.mono hsub_icc).continuousOn (hv_diff2.mono hsub_ioo)
  have hcase_left : ∀ t₀ : ℝ, -1 < t₀ → t₀ < -c → v t₀ < 0 → False := by
    intro t₀ ht₀_gt ht₀_lt hvt₀
    obtain ⟨s₁, hs₁, hds₁⟩ := hmvt_v t₀ (-c) ht₀_gt ht₀_lt (by linarith)
    have hds₁_pos : 0 < deriv v s₁ := by
      rw [hds₁, hv_nc]
      exact div_pos (by linarith) (by linarith)
    obtain ⟨τ₁, hτ₁, hdτ₁⟩ := hmvt_dv s₁ (-c) (by linarith [hs₁.1]) hs₁.2 (by linarith)
    have hdτ₁_neg : deriv (deriv v) τ₁ < 0 := by
      rw [hdτ₁, hv_deriv_nc]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith [hs₁.2])
    obtain ⟨s₂, hs₂, hds₂⟩ := hmvt_v (-c) c (by linarith) (by linarith) hc1
    have hds₂_zero : deriv v s₂ = 0 := by
      rw [hds₂, hv_c, hv_nc, sub_self, zero_div]
    obtain ⟨τ₂, hτ₂, hdτ₂⟩ := hmvt_dv (-c) s₂ (by linarith) hs₂.1 (by linarith [hs₂.2])
    have hdτ₂_zero : deriv (deriv v) τ₂ = 0 := by
      rw [hdτ₂, hds₂_zero, hv_deriv_nc, sub_self, zero_div]
    obtain ⟨τ₃, hτ₃, hdτ₃⟩ := hmvt_dv s₂ c (by linarith [hs₂.1]) hs₂.2 hc1
    have hdτ₃_zero : deriv (deriv v) τ₃ = 0 := by
      rw [hdτ₃, hv_deriv_c, hds₂_zero, sub_self, zero_div]
    exact not_convexOn_of_lt_of_le hv_conv2 τ₁ τ₂ τ₃
      ⟨by linarith [hs₁.1, hτ₁.1], by linarith [hτ₁.2]⟩
      ⟨by linarith [hs₂.1, hτ₃.1], by linarith [hτ₃.2]⟩
      (by linarith [hτ₁.2, hτ₂.1]) (by linarith [hτ₂.2, hτ₃.1])
      (by linarith) (by linarith)
  intro t₀ ht₀
  by_contra hlt
  push Not at hlt
  have hvt₀ : v t₀ < 0 := by dsimp [v]; linarith
  rcases lt_trichotomy t₀ (-c) with h1 | rfl | h2
  · exact hcase_left t₀ ht₀.1 h1 hvt₀
  · linarith [hv_nc]
  · rcases lt_trichotomy t₀ c with h3 | rfl | h4
    · obtain ⟨s₁, hs₁, hds₁⟩ := hmvt_v (-c) t₀ (by linarith) h2 (by linarith)
      have hds₁_neg : deriv v s₁ < 0 := by
        rw [hds₁, hv_nc]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      obtain ⟨s₂, hs₂, hds₂⟩ := hmvt_v t₀ c (by linarith) h3 hc1
      have hds₂_pos : 0 < deriv v s₂ := by
        rw [hds₂, hv_c]
        exact div_pos (by linarith) (by linarith)
      obtain ⟨τ₁, hτ₁, hdτ₁⟩ := hmvt_dv (-c) s₁ (by linarith) hs₁.1 (by linarith [hs₁.2])
      have hdτ₁_neg : deriv (deriv v) τ₁ < 0 := by
        rw [hdτ₁, hv_deriv_nc]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith [hs₁.1])
      obtain ⟨τ₂, hτ₂, hdτ₂⟩ :=
        hmvt_dv s₁ s₂ (by linarith [hs₁.1]) (by linarith [hs₁.2, hs₂.1]) (by linarith [hs₂.2])
      have hdτ₂_pos : 0 < deriv (deriv v) τ₂ := by
        rw [hdτ₂]
        exact div_pos (by linarith) (by linarith [hs₁.2, hs₂.1])
      obtain ⟨τ₃, hτ₃, hdτ₃⟩ := hmvt_dv s₂ c (by linarith [hs₂.1]) hs₂.2 hc1
      have hdτ₃_neg : deriv (deriv v) τ₃ < 0 := by
        rw [hdτ₃, hv_deriv_c]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith [hs₂.2])
      exact not_convexOn_of_lt_of_le hv_conv2 τ₁ τ₂ τ₃
        ⟨by linarith [hτ₁.1], by linarith [hτ₁.2, hs₁.2]⟩
        ⟨by linarith [hs₂.1, hτ₃.1], by linarith [hτ₃.2]⟩
        (by linarith [hτ₁.2, hτ₂.1]) (by linarith [hτ₂.2, hτ₃.1])
        (by linarith) (by linarith)
    · linarith [hv_c]
    · exact hcase_left (-t₀) (by linarith [ht₀.2]) (by linarith)
        (by rw [hv_even t₀ ht₀]; exact hvt₀)

private theorem ereal_continuousAt_toReal {x : EReal} (hx_top : x ≠ ⊤) (hx_bot : x ≠ ⊥) :
    ContinuousAt EReal.toReal x := by
  have hopen : IsOpen ({⊥, ⊤}ᶜ : Set EReal) :=
    isOpen_compl_iff.mpr (isClosed_singleton.union isClosed_singleton)
  have hmem : x ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
    simp [hx_bot, hx_top]
  exact EReal.continuousOn_toReal.continuousAt (hopen.mem_nhds hmem)

private theorem ereal_coe_toReal_of_isDotPotentialFun {g : ℝ → EReal}
    (hg : IsDotPotentialFun g) {t : ℝ} (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    ((g t).toReal : EReal) = g t := by
  have hfin := ((isDotPotentialFun_iff g).mp hg).1 t ht
  exact EReal.coe_toReal hfin.2 hfin.1

/-- Endpoint extension of the Hermite quadratic lower bound to $[-1, 1]$ in `EReal`
(`main.tex:309-311`). -/
theorem hermite_quadratic_le_dotPotential {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (g t).toReal))))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let h : ℝ → ℝ := fun t ↦ (g t).toReal + (g (-t)).toReal
    let a : ℝ := deriv h c / (2 * c)
    let b : ℝ := h c - a * c ^ 2
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, ((a * t ^ 2 + b : ℝ) : EReal) ≤ g t + g (-t) := by
  intro h a b
  have hg' := (isDotPotentialFun_iff g).mp hg
  have hh_even : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, h (-t) = h t := by
    intro t _
    dsimp [h]
    rw [neg_neg, add_comm]
  have hh_d1 : DifferentiableOn ℝ h (Set.Ioo (-1) 1) := differentiableOn_evenSym hd1
  have hh_d2 : DifferentiableOn ℝ (deriv h) (Set.Ioo (-1) 1) :=
    differentiableOn_deriv_evenSym hd1 hd2
  have hh_conv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv h)) := by
    refine ⟨convex_Ioo (-1) 1, fun x hx y hy w₁ w₂ hw₁ hw₂ hsum ↦ ?_⟩
    have hcomb : w₁ • x + w₂ • y ∈ Set.Ioo (-1 : ℝ) 1 :=
      convex_Ioo (-1) 1 hx hy hw₁ hw₂ hsum
    rw [deriv2_evenSym hd1 hd2 hcomb, deriv2_evenSym hd1 hd2 hx, deriv2_evenSym hd1 hd2 hy]
    have hpos := hconv.2 hx hy hw₁ hw₂ hsum
    have hneg := hconv.2 (neg_mem_Ioo_neg_one_one hx) (neg_mem_Ioo_neg_one_one hy) hw₁ hw₂ hsum
    have hneg_comb : -(w₁ • x + w₂ • y) = w₁ • (-x) + w₂ • (-y) := by
      simp only [smul_eq_mul]; ring
    rw [← hneg_comb] at hneg
    simp only [smul_eq_mul] at hpos hneg ⊢
    linarith
  have hioo : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, a * t ^ 2 + b ≤ h t :=
    hermite_quadratic_le_even hh_even hh_d1 hh_d2 hh_conv hc0 hc1
  have h_one : ((a * (1 : ℝ) ^ 2 + b : ℝ) : EReal) ≤ g 1 + g (-1) := by
    have hm1_mem : (-1 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hm1_bot : g (-1) ≠ ⊥ := (hg'.1 (-1) hm1_mem).1
    have hm1_top : g (-1) ≠ ⊤ := (hg'.1 (-1) hm1_mem).2
    by_cases h1top : g 1 = ⊤
    · rw [h1top, EReal.top_add_of_ne_bot hm1_bot]
      exact le_top
    · have h1bot : g 1 ≠ ⊥ := hg'.2.1
      have hlim_pos : Tendsto (fun s : ℝ ↦ (g s).toReal) (𝓝[<] 1) (𝓝 (g 1).toReal) :=
        (ereal_continuousAt_toReal h1top h1bot).tendsto.comp hg'.2.2.2
      have hneg_maps : Tendsto (fun s : ℝ ↦ -s) (𝓝[<] (1 : ℝ)) (𝓝[≥] (-1 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (continuous_neg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact Set.mem_Ici.mpr (by linarith [Set.mem_Iio.mp hs])
      have hcont_m1 : ContinuousWithinAt g (Set.Ici (-1 : ℝ)) (-1) := by
        have hcw := hg'.2.2.1 (-1) hm1_mem
        have hnhds : 𝓝[Set.Ico (-1 : ℝ) 1] (-1) = 𝓝[Set.Ici (-1 : ℝ)] (-1) := by
          refine nhdsWithin_eq_iff_eventuallyEqSet.mpr ?_
          filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with s hs
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs⟩⟩
        rwa [ContinuousWithinAt, hnhds] at hcw
      have hlim_neg : Tendsto (fun s : ℝ ↦ (g (-s)).toReal) (𝓝[<] 1) (𝓝 (g (-1)).toReal) :=
        (ereal_continuousAt_toReal hm1_top hm1_bot).tendsto.comp (hcont_m1.tendsto.comp hneg_maps)
      have hlim_rhs : Tendsto h (𝓝[<] 1) (𝓝 ((g 1).toReal + (g (-1)).toReal)) :=
        hlim_pos.add hlim_neg
      have hlim_lhs : Tendsto (fun s : ℝ ↦ a * s ^ 2 + b) (𝓝[<] 1) (𝓝 (a * 1 ^ 2 + b)) := by
        have hc : Continuous (fun s : ℝ ↦ a * s ^ 2 + b) := by fun_prop
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), a * s ^ 2 + b ≤ h s := by
        have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
          Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
        filter_upwards [hmem] with s hs
        exact hioo s ⟨by linarith [hs.1], hs.2⟩
      have hle_real : a * 1 ^ 2 + b ≤ (g 1).toReal + (g (-1)).toReal :=
        le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
      rw [← EReal.coe_toReal h1top h1bot, ← EReal.coe_toReal hm1_top hm1_bot, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr hle_real
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · simpa [add_comm] using h_one
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact h_one
    · have ht_ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt, ht_lt⟩
      have ht_ico : t ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_of_lt ht_gt, ht_lt⟩
      have hnt_ico : -t ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [← ereal_coe_toReal_of_isDotPotentialFun hg ht_ico,
        ← ereal_coe_toReal_of_isDotPotentialFun hg hnt_ico, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (hioo t ht_ioo)

end RealCalculusHelpers

section CrossPolytopePotential

private theorem nsmul_eq_natCast_mul_ereal (d : ℕ) (z : EReal) :
    d • z = (d : EReal) * z := by
  induction z using EReal.rec with
  | bot =>
      cases d with
      | zero => simp
      | succ n =>
          have hpos : (0 : EReal) < ((n + 1 : ℕ) : EReal) := by
            exact_mod_cast Nat.succ_pos n
          rw [EReal.mul_bot_of_pos hpos]
          clear hpos
          induction n with
          | zero => simp
          | succ k ih =>
              rw [succ_nsmul, ih]
              simp
  | coe r =>
      induction d with
      | zero => simp
      | succ n ih =>
          rw [succ_nsmul, ih, Nat.cast_succ]
          norm_cast
          push_cast
          ring
  | top =>
      cases d with
      | zero => simp
      | succ n =>
          have hpos : (0 : EReal) < ((n + 1 : ℕ) : EReal) := by
            exact_mod_cast Nat.succ_pos n
          rw [EReal.mul_top_of_pos hpos]
          clear hpos
          induction n with
          | zero => simp
          | succ k ih =>
              rw [succ_nsmul, ih]
              simp

private theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem pointPotential_stdCrossPolytope_eq_sum {d : ℕ} (g : ℝ → EReal)
    (x : UnitSphere d) :
    pointPotential g (stdCrossPolytope d) x =
      ∑ i : Fin d, (g ((x : Euc d) i) + g (-((x : Euc d) i))) := by
  rw [pointPotential_def]
  let e : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinl : (stdCrossPolytope d (e (Sum.inl i)) : Euc d) = EuclideanSpace.single i 1 := by
    simpa [e] using stdCrossPolytope_inl i
  have hinr : (stdCrossPolytope d (e (Sum.inr i)) : Euc d) = -EuclideanSpace.single i 1 := by
    simpa [e] using stdCrossPolytope_inr i
  rw [hinl, hinr, inner_neg_right, EuclideanSpace.inner_single_right]
  simp

/-- Value of $p^g(\widetilde{\omega}_{2d}, x^\ast)$ at any dual-cube vertex
(`main.tex:300-303, 317`). -/
theorem pointPotential_stdCrossPolytope_dualCube {d : ℕ} (g : ℝ → EReal)
    (xStar : UnitSphere d) (hxStar : ∀ i : Fin d, |(xStar : Euc d) i| = 1 / Real.sqrt d) :
    pointPotential g (stdCrossPolytope d) xStar =
      (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d))) := by
  rw [pointPotential_stdCrossPolytope_eq_sum]
  have hterm : ∀ i : Fin d,
      g ((xStar : Euc d) i) + g (-((xStar : Euc d) i)) =
        g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d)) := by
    intro i
    rcases eq_or_eq_neg_of_abs_eq (hxStar i) with hpos | hneg
    · rw [hpos]
    · rw [hneg, neg_neg, add_comm]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_natCast_mul_ereal]

private theorem inv_sqrt_lt_one_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    1 / Real.sqrt d < 1 := by
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hd_gt
  rw [div_lt_one (by linarith)]
  exact hsqrt_gt

private theorem inv_sqrt_pos_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    0 < 1 / Real.sqrt d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact one_div_pos.mpr (Real.sqrt_pos.mpr hd_pos)

/-- Theorem `\ref{mstiff}` (`main.tex:295-304`), minimality part: the potential of the standard
cross-polytope achieves its absolute minimum over $S^{d-1}$ at every vertex of the dual cube. -/
theorem theorem_mstiff_min_at_dualCube {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (g t).toReal))))
    (xStar : UnitSphere d) (hxStar : ∀ i : Fin d, |(xStar : Euc d) i| = 1 / Real.sqrt d)
    (x : UnitSphere d) :
    pointPotential g (stdCrossPolytope d) xStar ≤ pointPotential g (stdCrossPolytope d) x := by
  let c : ℝ := 1 / Real.sqrt d
  have hc0 : 0 < c := inv_sqrt_pos_of_one_le (by omega)
  have hc1 : c < 1 := inv_sqrt_lt_one_of_two_le hd
  let h : ℝ → ℝ := fun t ↦ (g t).toReal + (g (-t)).toReal
  let a : ℝ := deriv h c / (2 * c)
  let b : ℝ := h c - a * c ^ 2
  have hquad : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ((a * t ^ 2 + b : ℝ) : EReal) ≤ g t + g (-t) :=
    hermite_quadratic_le_dotPotential hg hd1 hd2 hconv hc0 hc1
  have hx_norm : ‖(x : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsum_sq : ∑ i : Fin d, ((x : Euc d) i) ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq (x : Euc d)
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [hx_norm, one_pow] at hsq
    exact hsq.symm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hc_sq : (d : ℝ) * c ^ 2 = 1 := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos)]
    field_simp
  have hsum_quad : ∑ i : Fin d, (a * ((x : Euc d) i) ^ 2 + b) = (d : ℝ) * h c := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    calc
      a + (d : ℝ) * b = (d : ℝ) * h c + a * (1 - (d : ℝ) * c ^ 2) := by
        dsimp [b]
        ring
      _ = (d : ℝ) * h c := by
        rw [hc_sq]
        ring
  have hc_ico : c ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hnc_ico : -c ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [pointPotential_stdCrossPolytope_dualCube g xStar hxStar,
    pointPotential_stdCrossPolytope_eq_sum]
  calc
    (d : EReal) * (g c + g (-c))
        = ((d : ℝ) : EReal) * (((g c).toReal : EReal) + ((g (-c)).toReal : EReal)) := by
          rw [ereal_coe_toReal_of_isDotPotentialFun hg hc_ico,
            ereal_coe_toReal_of_isDotPotentialFun hg hnc_ico]
          norm_cast
    _ = (((d : ℝ) * h c : ℝ) : EReal) := by
          rw [← EReal.coe_add, ← EReal.coe_mul]
    _ = ((∑ i : Fin d, (a * ((x : Euc d) i) ^ 2 + b) : ℝ) : EReal) := by
          rw [hsum_quad]
    _ = ∑ i : Fin d, ((a * ((x : Euc d) i) ^ 2 + b : ℝ) : EReal) :=
          ereal_coe_finset_sum Finset.univ _
    _ ≤ ∑ i : Fin d, (g ((x : Euc d) i) + g (-((x : Euc d) i))) := by
          refine Finset.sum_le_sum fun i _ ↦ hquad ((x : Euc d) i) ?_
          have hle : |(x : Euc d) i| ≤ 1 := by
            have := PiLp.norm_apply_le (x : Euc d) i
            rwa [Real.norm_eq_abs, hx_norm] at this
          exact abs_le.mp hle

private noncomputable def dualCubeWitness {d : ℕ} (hd : 1 ≤ d) : UnitSphere d :=
  ⟨WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    simp only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsqrt_pos),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos), mul_one_div_cancel (ne_of_gt hd_pos),
      Real.sqrt_one]⟩

/-- Theorem `\ref{mstiff}` (`main.tex:295-304`), polarization value of the standard
cross-polytope. -/
theorem theorem_mstiff_polarization_eq {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (g t).toReal)))) :
    configPolarization g (stdCrossPolytope d) =
      (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d))) := by
  let xStar : UnitSphere d := dualCubeWitness (by omega)
  have hxStar : ∀ i : Fin d, |(xStar : Euc d) i| = 1 / Real.sqrt d := fun i ↦ by
    simp [xStar, dualCubeWitness]
  rw [← pointPotential_stdCrossPolytope_dualCube g xStar hxStar, configPolarization_def]
  exact le_antisymm (iInf_le _ xStar)
    (le_iInf fun x ↦ theorem_mstiff_min_at_dualCube hd hg hd1 hd2 hconv xStar hxStar x)

private theorem stdCrossPolytope_injective (d : ℕ) :
    Function.Injective (fun k : Fin (2 * d) ↦ (stdCrossPolytope d k : Euc d)) := by
  let e : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have he_inl : ∀ i : Fin d,
      (stdCrossPolytope d (e (Sum.inl i)) : Euc d) = EuclideanSpace.single i 1 := fun i ↦ by
    simpa [e] using stdCrossPolytope_inl i
  have he_inr : ∀ i : Fin d,
      (stdCrossPolytope d (e (Sum.inr i)) : Euc d) = -EuclideanSpace.single i 1 := fun i ↦ by
    simpa [e] using stdCrossPolytope_inr i
  have hsingle_eq : ∀ i j : Fin d,
      EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single j (1 : ℝ) → i = j := by
    intro i j h
    by_contra hne
    have hi := congrArg (fun v : Euc d ↦ v i) h
    simp [EuclideanSpace.single, hne] at hi
  have hsingle_ne_neg : ∀ i j : Fin d,
      EuclideanSpace.single i (1 : ℝ) ≠ -EuclideanSpace.single j (1 : ℝ) := by
    intro i j h
    have hi := congrArg (fun v : Euc d ↦ v i) h
    by_cases hij : i = j
    · subst hij
      simp [EuclideanSpace.single] at hi
      norm_num at hi
    · simp [EuclideanSpace.single, hij] at hi
  have hcomp : Function.Injective (fun s : Fin d ⊕ Fin d ↦ (stdCrossPolytope d (e s) : Euc d)) := by
    intro s₁ s₂ hs
    dsimp only at hs
    cases s₁ with
    | inl i =>
        cases s₂ with
        | inl j =>
            rw [he_inl i, he_inl j] at hs
            exact congrArg Sum.inl (hsingle_eq i j hs)
        | inr j =>
            rw [he_inl i, he_inr j] at hs
            exact False.elim (hsingle_ne_neg i j hs)
    | inr i =>
        cases s₂ with
        | inl j =>
            rw [he_inr i, he_inl j] at hs
            exact False.elim (hsingle_ne_neg j i hs.symm)
        | inr j =>
            rw [he_inr i, he_inr j] at hs
            exact congrArg Sum.inr (hsingle_eq i j (neg_inj.mp hs))
  intro k₁ k₂ hk
  have hk' : (stdCrossPolytope d (e (e.symm k₁)) : Euc d) =
      (stdCrossPolytope d (e (e.symm k₂)) : Euc d) := by
    simpa using hk
  exact e.symm.injective (hcomp hk')

/-- Orthogonal invariance of polarization for any regular cross-polytope
(`main.tex:294, 344`). -/
theorem configPolarization_of_isRegularCrossPolytope {d : ℕ}
    (g : ℝ → EReal) {ω : Fin (2 * d) → UnitSphere d}
    (hω : IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d))) :
    configPolarization g ω = configPolarization g (stdCrossPolytope d) := by
  classical
  rcases (isRegularCrossPolytope_iff _).mp hω with ⟨b, hb⟩
  let T : Euc d ≃ₗᵢ[ℝ] Euc d := b.repr
  have hrange_std :
      (Set.range fun k : Fin (2 * d) ↦ (stdCrossPolytope d k : Euc d)) =
        Set.range (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) ∪
          Set.range (fun i : Fin d ↦ -EuclideanSpace.single i (1 : ℝ)) := by
    ext x
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨k, rfl⟩
      let e : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (by omega))
      cases hs : e.symm k with
      | inl j =>
          left
          refine ⟨j, ?_⟩
          have hk : k = e (Sum.inl j) := by rw [← hs, Equiv.apply_symm_apply]
          rw [hk]
          simpa [e] using (stdCrossPolytope_inl j).symm
      | inr j =>
          right
          refine ⟨j, ?_⟩
          have hk : k = e (Sum.inr j) := by rw [← hs, Equiv.apply_symm_apply]
          rw [hk]
          simpa [e] using (stdCrossPolytope_inr j).symm
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inl j)).cast (by omega),
          stdCrossPolytope_inl j⟩
      · exact ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inr j)).cast (by omega),
          stdCrossPolytope_inr j⟩
  have hrange_eq :
      (Set.range fun k : Fin (2 * d) ↦ T (ω k : Euc d)) =
        Set.range fun k : Fin (2 * d) ↦ (stdCrossPolytope d k : Euc d) := by
    rw [hrange_std]
    have h1 : (Set.range fun k : Fin (2 * d) ↦ T (ω k : Euc d)) =
        T '' (Set.range fun k : Fin (2 * d) ↦ (ω k : Euc d)) := by
      ext y
      simp
    rw [h1, hb, Set.image_union]
    congr 1
    · ext y
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [T]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, by simp [T]⟩
    · ext y
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [T]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨-(b i), ⟨i, rfl⟩, by simp [T]⟩
  have hex : ∀ k : Fin (2 * d),
      ∃ m : Fin (2 * d), (stdCrossPolytope d m : Euc d) = T (ω k : Euc d) := by
    intro k
    have hmem : T (ω k : Euc d) ∈ Set.range fun m : Fin (2 * d) ↦ (stdCrossPolytope d m : Euc d) :=
      hrange_eq ▸ ⟨k, rfl⟩
    exact hmem
  let σ : Fin (2 * d) → Fin (2 * d) := fun k ↦ Classical.choose (hex k)
  have hσ : ∀ k : Fin (2 * d), (stdCrossPolytope d (σ k) : Euc d) = T (ω k : Euc d) :=
    fun k ↦ Classical.choose_spec (hex k)
  have hσ_surj : Function.Surjective σ := by
    intro m
    have hmem : (stdCrossPolytope d m : Euc d) ∈ Set.range fun k : Fin (2 * d) ↦ T (ω k : Euc d) :=
      hrange_eq.symm ▸ ⟨m, rfl⟩
    rcases hmem with ⟨k, hk⟩
    exact ⟨k, stdCrossPolytope_injective d ((hσ k).trans hk)⟩
  let eIdx : Fin (2 * d) ≃ Fin (2 * d) :=
    Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr hσ_surj, hσ_surj⟩
  let eSph : UnitSphere d ≃ UnitSphere d :=
    { toFun := fun x ↦ ⟨T (x : Euc d), by
        rw [mem_sphere_zero_iff_norm, T.norm_map, mem_sphere_zero_iff_norm.mp x.2]⟩
      invFun := fun y ↦ ⟨T.symm (y : Euc d), by
        rw [mem_sphere_zero_iff_norm, T.symm.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩
      left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (T.apply_symm_apply _) }
  have hpt : ∀ x : UnitSphere d,
      pointPotential g ω x = pointPotential g (stdCrossPolytope d) (eSph x) := by
    intro x
    rw [pointPotential_def, pointPotential_def]
    calc
      ∑ k : Fin (2 * d), g ⟪(x : Euc d), (ω k : Euc d)⟫_ℝ
          = ∑ k : Fin (2 * d), g ⟪T (x : Euc d), T (ω k : Euc d)⟫_ℝ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [T.inner_map_map]
      _ = ∑ k : Fin (2 * d), g ⟪(eSph x : Euc d), (stdCrossPolytope d (eIdx k) : Euc d)⟫_ℝ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change g ⟪T (x : Euc d), T (ω k : Euc d)⟫_ℝ =
              g ⟪T (x : Euc d), (stdCrossPolytope d (σ k) : Euc d)⟫_ℝ
            rw [hσ k]
      _ = ∑ m : Fin (2 * d), g ⟪(eSph x : Euc d), (stdCrossPolytope d m : Euc d)⟫_ℝ :=
            Equiv.sum_comp eIdx
              (fun m : Fin (2 * d) ↦ g ⟪(eSph x : Euc d), (stdCrossPolytope d m : Euc d)⟫_ℝ)
  rw [configPolarization_def, configPolarization_def]
  simp_rw [hpt]
  exact eSph.surjective.iInf_comp (pointPotential g (stdCrossPolytope d))

end CrossPolytopePotential

section CenteredPolarization

/-- If $f'' \ge 0$ on $(-1, 1)$, then $t \mapsto f(t) + f(-t)$ is non-decreasing on $[0, 1)$
(`main.tex:337`). -/
theorem monotoneOn_evenSym_of_deriv2_nonneg {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv f) (Set.Ioo (-1) 1))
    (hnonneg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ deriv (deriv f) t) :
    MonotoneOn (fun t ↦ f t + f (-t)) (Set.Ico 0 1) := by
  have hdf_mono : MonotoneOn (deriv f) (Set.Ioo (-1) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1) hd2.continuousOn
      (by simpa [interior_Ioo] using hd2) ?_
    simpa [interior_Ioo] using hnonneg
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Ioo (-1) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hh_diff : DifferentiableOn ℝ (fun t ↦ f t + f (-t)) (Set.Ioo (-1) 1) :=
    differentiableOn_evenSym hd1
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (hh_diff.mono hsub).continuousOn
    (by rw [interior_Ico]; exact hh_diff.mono (Set.Ioo_subset_Ico_self.trans hsub)) ?_
  rw [interior_Ico]
  intro t ht
  have ht_ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [deriv_evenSym hd1 ht_ioo]
  have hle := hdf_mono (neg_mem_Ioo_neg_one_one ht_ioo) ht_ioo (by linarith [ht.1])
  linarith

/-- If $f'' > 0$ on $(-1, 1)$, then $t \mapsto f(t) + f(-t)$ is strictly increasing on $[0, 1)$
(`main.tex:349`). -/
theorem strictMonoOn_evenSym_of_deriv2_pos {f : ℝ → ℝ}
    (hd1 : DifferentiableOn ℝ f (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv f) (Set.Ioo (-1) 1))
    (hpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < deriv (deriv f) t) :
    StrictMonoOn (fun t ↦ f t + f (-t)) (Set.Ico 0 1) := by
  have hdf_mono : StrictMonoOn (deriv f) (Set.Ioo (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1) hd2.continuousOn ?_
    simpa [interior_Ioo] using hpos
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Ioo (-1) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hh_diff : DifferentiableOn ℝ (fun t ↦ f t + f (-t)) (Set.Ioo (-1) 1) :=
    differentiableOn_evenSym hd1
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (hh_diff.mono hsub).continuousOn ?_
  rw [interior_Ico]
  intro t ht
  have ht_ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [deriv_evenSym hd1 ht_ioo]
  have hlt := hdf_mono (neg_mem_Ioo_neg_one_one ht_ioo) ht_ioo (by linarith [ht.1])
  linarith

private theorem pointPotential_add_neg_eq_coe {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g) (ω : Fin (2 * d) → UnitSphere d) (xStar : UnitSphere d)
    (hxStar : ∀ i : Fin (2 * d), |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| ≤ 1 / Real.sqrt d) :
    let nxStar : UnitSphere d :=
      ⟨-(xStar : Euc d), by
        rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp xStar.2]⟩
    pointPotential g ω xStar + pointPotential g ω nxStar =
      ((∑ i : Fin (2 * d),
          ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
            (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal) : ℝ) : EReal) := by
  intro nxStar
  have hc1 : 1 / Real.sqrt d < 1 := inv_sqrt_lt_one_of_two_le hd
  rw [pointPotential_def, pointPotential_def, ← Finset.sum_add_distrib, ereal_coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_le : |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| < 1 := (hxStar i).trans_lt hc1
  have habs_ico : |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| ∈ Set.Ico (-1 : ℝ) 1 :=
    ⟨by linarith [abs_nonneg ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ], hi_le⟩
  have hnabs_ico : -|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| ∈ Set.Ico (-1 : ℝ) 1 :=
    ⟨by linarith, by linarith [abs_nonneg ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ]⟩
  rw [EReal.coe_add, ereal_coe_toReal_of_isDotPotentialFun hg habs_ico,
    ereal_coe_toReal_of_isDotPotentialFun hg hnabs_ico]
  change g ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ + g ⟪-(xStar : Euc d), (ω i : Euc d)⟫_ℝ = _
  rw [inner_neg_left]
  rcases le_total 0 ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, neg_neg, add_comm]

private theorem pointPotential_ne_top_of_abs_inner_le {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g) (ω : Fin (2 * d) → UnitSphere d) (x : UnitSphere d)
    (hx : ∀ i : Fin (2 * d), |⟪(x : Euc d), (ω i : Euc d)⟫_ℝ| ≤ 1 / Real.sqrt d) :
    pointPotential g ω x ≠ ⊤ ∧ pointPotential g ω x ≠ ⊥ := by
  have hc1 : 1 / Real.sqrt d < 1 := inv_sqrt_lt_one_of_two_le hd
  have hval : pointPotential g ω x =
      ((∑ i : Fin (2 * d), (g ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ).toReal : ℝ) : EReal) := by
    rw [pointPotential_def, ereal_coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ ∈ Set.Ico (-1 : ℝ) 1 := by
      have hlt : |⟪(x : Euc d), (ω i : Euc d)⟫_ℝ| < 1 := (hx i).trans_lt hc1
      exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩
    exact (ereal_coe_toReal_of_isDotPotentialFun hg hi).symm
  rw [hval]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Upper bound on the polarization of any centered $2d$-point configuration in terms of the
dual-cube potential value (`main.tex:332-344`). -/
theorem configPolarization_le_dualCube_val_of_isCentered {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hnonneg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ deriv (deriv (fun t ↦ (g t).toReal)) t)
    {ω : Fin (2 * d) → UnitSphere d} (hcent : IsCentered ω) :
    configPolarization g ω ≤ (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d))) := by
  rcases (isCentered_iff ω).mp hcent with ⟨xStar, hxStar⟩
  let nxStar : UnitSphere d :=
    ⟨-(xStar : Euc d), by
      rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp xStar.2]⟩
  have hnxStar : ∀ i : Fin (2 * d), |⟪(nxStar : Euc d), (ω i : Euc d)⟫_ℝ| ≤ 1 / Real.sqrt d := by
    intro i
    change |⟪-(xStar : Euc d), (ω i : Euc d)⟫_ℝ| ≤ 1 / Real.sqrt d
    rw [inner_neg_left, abs_neg]
    exact hxStar i
  have hfin_pos := pointPotential_ne_top_of_abs_inner_le hd hg ω xStar hxStar
  have hfin_neg := pointPotential_ne_top_of_abs_inner_le hd hg ω nxStar hnxStar
  have hle_pos : configPolarization g ω ≤ pointPotential g ω xStar := by
    rw [configPolarization_def]
    exact iInf_le _ xStar
  have hle_neg : configPolarization g ω ≤ pointPotential g ω nxStar := by
    rw [configPolarization_def]
    exact iInf_le _ nxStar
  by_cases hbot : configPolarization g ω = ⊥
  · rw [hbot]
    exact bot_le
  · have htop : configPolarization g ω ≠ ⊤ := by
      intro h
      rw [h] at hle_pos
      exact hfin_pos.1 (top_unique hle_pos)
    let c : ℝ := 1 / Real.sqrt d
    have hc0 : 0 < c := inv_sqrt_pos_of_one_le (by omega)
    have hc1 : c < 1 := inv_sqrt_lt_one_of_two_le hd
    have hc_ico : c ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
    have hnc_ico : -c ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmono : MonotoneOn (fun t ↦ (g t).toReal + (g (-t)).toReal) (Set.Ico 0 1) :=
      monotoneOn_evenSym_of_deriv2_nonneg hd1 hd2 hnonneg
    have hsum_eq := pointPotential_add_neg_eq_coe hd hg ω xStar hxStar
    have hsum_real :
        (pointPotential g ω xStar).toReal + (pointPotential g ω nxStar).toReal =
          ∑ i : Fin (2 * d),
            ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
              (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal) := by
      have hcoe : (((pointPotential g ω xStar).toReal + (pointPotential g ω nxStar).toReal : ℝ) :
          EReal) =
            ((∑ i : Fin (2 * d),
              ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
                (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal) : ℝ) : EReal) := by
        rw [EReal.coe_add, EReal.coe_toReal hfin_pos.1 hfin_pos.2,
          EReal.coe_toReal hfin_neg.1 hfin_neg.2]
        exact hsum_eq
      exact EReal.coe_eq_coe_iff.mp hcoe
    have hsum_le :
        ∑ i : Fin (2 * d),
            ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
              (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal) ≤
          (2 * d : ℝ) * ((g c).toReal + (g (-c)).toReal) := by
      calc
        ∑ i : Fin (2 * d),
              ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
                (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal)
            ≤ ∑ _i : Fin (2 * d), ((g c).toReal + (g (-c)).toReal) := by
              refine Finset.sum_le_sum fun i _ ↦ hmono ?_ ⟨le_of_lt hc0, hc1⟩ (hxStar i)
              exact ⟨abs_nonneg _, (hxStar i).trans_lt hc1⟩
        _ = (2 * d : ℝ) * ((g c).toReal + (g (-c)).toReal) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
    have hle1 : (configPolarization g ω).toReal ≤ (pointPotential g ω xStar).toReal :=
      EReal.toReal_le_toReal hle_pos hbot hfin_pos.1
    have hle2 : (configPolarization g ω).toReal ≤ (pointPotential g ω nxStar).toReal :=
      EReal.toReal_le_toReal hle_neg hbot hfin_neg.1
    have hbound : (configPolarization g ω).toReal ≤ (d : ℝ) * ((g c).toReal + (g (-c)).toReal) := by
      linarith
    rw [← EReal.coe_toReal htop hbot, ← ereal_coe_toReal_of_isDotPotentialFun hg hc_ico,
      ← ereal_coe_toReal_of_isDotPotentialFun hg hnc_ico, ← EReal.coe_add]
    have hnat : (d : EReal) = ((d : ℝ) : EReal) := by norm_cast
    rw [hnat, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hbound

/-- Centered-configuration polarization upper bound (`main.tex:187, 332-344`):
for every centered $2d$-point configuration $\omega$,
$P^g(\omega, S^{d-1}) \le P^g(\widetilde{\omega}_{2d}, S^{d-1})$. -/
theorem configPolarization_le_of_isCentered {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hnonneg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ deriv (deriv (fun t ↦ (g t).toReal)) t)
    (hconv : ConvexOn ℝ (Set.Ioo (-1) 1) (deriv (deriv (fun t ↦ (g t).toReal))))
    {ω : Fin (2 * d) → UnitSphere d} (hcent : IsCentered ω) :
    configPolarization g ω ≤ configPolarization g (stdCrossPolytope d) := by
  rw [theorem_mstiff_polarization_eq hd hg hd1 hd2 hconv]
  exact configPolarization_le_dualCube_val_of_isCentered hd hg hd1 hd2 hnonneg hcent

/-- Equality characterization helper for Corollary `\ref{uniqueness}` (`main.tex:348-350`):
when $g'' > 0$ on $(-1, 1)$ and a centering point $x^\ast$ witnesses polarization equality,
every inner product satisfies $|\langle x^\ast, \omega_i \rangle| = 1 / \sqrt{d}$. -/
theorem abs_inner_eq_inv_sqrt_of_polarization_eq {d : ℕ} (hd : 2 ≤ d) {g : ℝ → EReal}
    (hg : IsDotPotentialFun g)
    (hd1 : DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1) 1))
    (hd2 : DifferentiableOn ℝ (deriv (fun t ↦ (g t).toReal)) (Set.Ioo (-1) 1))
    (hpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < deriv (deriv (fun t ↦ (g t).toReal)) t)
    {ω : Fin (2 * d) → UnitSphere d} (xStar : UnitSphere d)
    (hxStar : ∀ i : Fin (2 * d), |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| ≤ 1 / Real.sqrt d)
    (heq : configPolarization g ω =
      (d : EReal) * (g (1 / Real.sqrt d) + g (-(1 / Real.sqrt d)))) :
    ∀ i : Fin (2 * d), |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| = 1 / Real.sqrt d := by
  let c : ℝ := 1 / Real.sqrt d
  have hc0 : 0 < c := inv_sqrt_pos_of_one_le (by omega)
  have hc1 : c < 1 := inv_sqrt_lt_one_of_two_le hd
  have hc_ico : c ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hnc_ico : -c ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let nxStar : UnitSphere d :=
    ⟨-(xStar : Euc d), by
      rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp xStar.2]⟩
  have hnxStar : ∀ i : Fin (2 * d), |⟪(nxStar : Euc d), (ω i : Euc d)⟫_ℝ| ≤ c := by
    intro i
    change |⟪-(xStar : Euc d), (ω i : Euc d)⟫_ℝ| ≤ c
    rw [inner_neg_left, abs_neg]
    exact hxStar i
  have hfin_pos := pointPotential_ne_top_of_abs_inner_le hd hg ω xStar hxStar
  have hfin_neg := pointPotential_ne_top_of_abs_inner_le hd hg ω nxStar hnxStar
  have hval_coe : configPolarization g ω = (((d : ℝ) * ((g c).toReal + (g (-c)).toReal) : ℝ) :
      EReal) := by
    calc
      configPolarization g ω = (d : EReal) * (g c + g (-c)) := heq
      _ = ((d : ℝ) : EReal) * (((g c).toReal : EReal) + ((g (-c)).toReal : EReal)) := by
            rw [ereal_coe_toReal_of_isDotPotentialFun hg hc_ico,
              ereal_coe_toReal_of_isDotPotentialFun hg hnc_ico]
            norm_cast
      _ = (((d : ℝ) * ((g c).toReal + (g (-c)).toReal) : ℝ) : EReal) := by
            rw [← EReal.coe_add, ← EReal.coe_mul]
  have hbot : configPolarization g ω ≠ ⊥ := by
    rw [hval_coe]
    exact EReal.coe_ne_bot _
  have hle_pos : configPolarization g ω ≤ pointPotential g ω xStar := by
    rw [configPolarization_def]
    exact iInf_le _ xStar
  have hle_neg : configPolarization g ω ≤ pointPotential g ω nxStar := by
    rw [configPolarization_def]
    exact iInf_le _ nxStar
  have hle1 : (d : ℝ) * ((g c).toReal + (g (-c)).toReal) ≤ (pointPotential g ω xStar).toReal := by
    have := EReal.toReal_le_toReal hle_pos hbot hfin_pos.1
    rwa [hval_coe, EReal.toReal_coe] at this
  have hle2 : (d : ℝ) * ((g c).toReal + (g (-c)).toReal) ≤ (pointPotential g ω nxStar).toReal := by
    have := EReal.toReal_le_toReal hle_neg hbot hfin_neg.1
    rwa [hval_coe, EReal.toReal_coe] at this
  have hsum_real :
      (pointPotential g ω xStar).toReal + (pointPotential g ω nxStar).toReal =
        ∑ i : Fin (2 * d),
          ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
            (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal) := by
    have hcoe : (((pointPotential g ω xStar).toReal + (pointPotential g ω nxStar).toReal : ℝ) :
        EReal) =
          ((∑ i : Fin (2 * d),
            ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
              (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal) : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_toReal hfin_pos.1 hfin_pos.2,
        EReal.coe_toReal hfin_neg.1 hfin_neg.2]
      exact pointPotential_add_neg_eq_coe hd hg ω xStar hxStar
    exact EReal.coe_eq_coe_iff.mp hcoe
  have hstrict : StrictMonoOn (fun t ↦ (g t).toReal + (g (-t)).toReal) (Set.Ico 0 1) :=
    strictMonoOn_evenSym_of_deriv2_pos hd1 hd2 hpos
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin (2 * d))),
      (g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
        (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal ≤
        (g c).toReal + (g (-c)).toReal := fun i _ ↦
    hstrict.monotoneOn ⟨abs_nonneg _, (hxStar i).trans_lt hc1⟩ ⟨le_of_lt hc0, hc1⟩ (hxStar i)
  have hsum_eq :
      ∑ i : Fin (2 * d),
          ((g |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|).toReal +
            (g (-|⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ|)).toReal) =
        ∑ _i : Fin (2 * d), ((g c).toReal + (g (-c)).toReal) := by
    apply le_antisymm
    · exact Finset.sum_le_sum hterm_le
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
  have hall_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
  intro i
  by_contra hne
  have hlt : |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| < c := lt_of_le_of_ne (hxStar i) hne
  have hval_lt := hstrict ⟨abs_nonneg _, hlt.trans hc1⟩ ⟨le_of_lt hc0, hc1⟩ hlt
  have hval_eq := hall_eq i (Finset.mem_univ i)
  linarith

end CenteredPolarization

end Papers.arxiv_2210_12472
