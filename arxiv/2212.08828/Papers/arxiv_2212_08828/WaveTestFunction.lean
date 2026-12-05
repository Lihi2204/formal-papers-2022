module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1), https://arxiv.org/abs/2212.08828,
   DOI: https://doi.org/10.1007/s40818-025-00228-w. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Radial Linear Wave Test Function (`arXiv:2212.08828v1`)

This module constructs the compactly supported $C^3$ radial linear wave test function
$\eta_1(\tau, \rho)$ on $[0, \infty) \times (0, \infty)$ used to test the radial extremal
hypersurface equation of `arXiv:2212.08828v1` against small initial data.

## Main declarations

- `psiBump`, `chiWave`: compactly supported $C^4$ bump $\psi$ on $[3/4, 7/8]$ and its $C^3$
  zero-mean derivative $\chi = \psi'$ with $\int_0^1 s^2 \chi(s)\,ds < 0$.
- `etaWave`, `etaWave_t`, `etaWave_r`, `etaWave_tt`, `etaWave_rr`: the unit-scale radial linear
  wave solution $\eta(\tau, \rho) = 2 \int_0^1 \chi(\tau + \rho + u^2) / \sqrt{2\rho + u^2}\,du$
  and its explicit first and second partial derivatives.
- `etaWave_pde`: exact linear radial wave equation
  $\rho \eta_{\tau\tau} - (\eta_\rho + \rho \eta_{\rho\rho}) = 0$ for $\tau \ge 0$, $\rho > 0$.
- `exists_etaWave_bound`: uniform $C^1$ bound on the support region
  $\tau \le \rho \lor (\tau \le 1/4 \land \rho \le 1/4)$.
- `tendsto_neg_mul_etaWave_r`, `exists_mul_etaWave_r_bound`: origin flux limit
  $-\rho \eta_\rho(\tau, \rho) \to \chi(\tau)$ as $\rho \to 0^+$ with uniform bound.
- `integral_rho_cube_mul_etaWave_t_pos`, `integral_rho_mul_etaWave_t_eq_zero`: exact initial-time
  pairings $\int_0^1 \rho^3 \eta_\tau(0, \rho)\,d\rho > 0$ and
  $\int_0^1 \rho \eta_\tau(0, \rho)\,d\rho = 0$.
-/

public section

namespace Papers.arxiv_2212_08828

open MeasureTheory Set Filter Topology

/-! ### Pointwise `HasDerivAt` combinators and compactly supported bump `psiBump` -/

private lemma hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x :=
  (hf.mul hg).congr_of_eventuallyEq (f₁ := fun t ↦ f t * g t)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t - g t) (f' - g') x :=
  (hf.sub hg).congr_of_eventuallyEq (f₁ := fun t ↦ f t - g t)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hgx : g x ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t) ((f' * g x - f x * g') / g x ^ 2) x :=
  (hf.div hg hgx).congr_of_eventuallyEq (f₁ := fun t ↦ f t / g t)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_fun_pow {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun t ↦ f t ^ n) (n * f x ^ (n - 1) * f') x :=
  (((hasDerivAt_pow n (f x)).comp x hf).congr_of_eventuallyEq
    (f₁ := fun t ↦ f t ^ n) (Filter.Eventually.of_forall fun _ ↦ rfl))

private noncomputable def bumpClamp (s : ℝ) : ℝ := max (3 / 4 : ℝ) (min (7 / 8) s)

private lemma continuous_bumpClamp : Continuous bumpClamp :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma bumpClamp_mem (s : ℝ) : bumpClamp s ∈ Icc (3 / 4 : ℝ) (7 / 8) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma bumpClamp_eq_self {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (7 / 8)) : bumpClamp s = s := by
  rw [bumpClamp, min_eq_right hs.2, max_eq_right hs.1]

private lemma bumpClamp_eq_left {s : ℝ} (hs : s ≤ 3 / 4) : bumpClamp s = 3 / 4 := by
  rw [bumpClamp, min_eq_right (hs.trans (by norm_num)), max_eq_left hs]

private lemma bumpClamp_eq_right {s : ℝ} (hs : 7 / 8 ≤ s) : bumpClamp s = 7 / 8 := by
  rw [bumpClamp, min_eq_left hs, max_eq_right (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)]

/-- Compactly supported $C^4$ bump function on `[3 / 4, 7 / 8]`. -/
noncomputable def psiBump (s : ℝ) : ℝ :=
  (max (3 / 4 : ℝ) (min (7 / 8) s) - 3 / 4) ^ 5 *
    (7 / 8 - max (3 / 4 : ℝ) (min (7 / 8) s)) ^ 5

lemma psiBump_def (s : ℝ) :
    psiBump s =
      (max (3 / 4 : ℝ) (min (7 / 8) s) - 3 / 4) ^ 5 *
        (7 / 8 - max (3 / 4 : ℝ) (min (7 / 8) s)) ^ 5 := by rfl

lemma psiBump_eq_of_mem {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (7 / 8)) :
    psiBump s = (s - 3 / 4) ^ 5 * (7 / 8 - s) ^ 5 := by
  rw [psiBump, show max (3 / 4 : ℝ) (min (7 / 8) s) = s from bumpClamp_eq_self hs]

lemma psiBump_eq_zero_of_not_mem {s : ℝ} (hs : s ∉ Icc (3 / 4 : ℝ) (7 / 8)) :
    psiBump s = 0 := by
  rw [psiBump]
  rcases lt_or_ge s (3 / 4) with h | h
  · rw [show max (3 / 4 : ℝ) (min (7 / 8) s) = 3 / 4 from bumpClamp_eq_left h.le]; norm_num
  · have hgt : 7 / 8 < s := lt_of_not_ge fun hle ↦ hs ⟨h, hle⟩
    rw [show max (3 / 4 : ℝ) (min (7 / 8) s) = 7 / 8 from bumpClamp_eq_right hgt.le]; norm_num

lemma psiBump_nonneg (s : ℝ) : 0 ≤ psiBump s := by
  have hm := bumpClamp_mem s
  rw [psiBump]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hm.1) _) (pow_nonneg (sub_nonneg.mpr hm.2) _)

lemma psiBump_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (3 / 4 : ℝ) (7 / 8)) : 0 < psiBump s := by
  rw [psiBump_eq_of_mem (Ioo_subset_Icc_self hs)]
  exact mul_pos (pow_pos (sub_pos.mpr hs.1) _) (pow_pos (sub_pos.mpr hs.2) _)

private noncomputable def psiPoly0 (s : ℝ) : ℝ := (s - 3 / 4) ^ 5 * (7 / 8 - s) ^ 5

private noncomputable def psiPoly1 (s : ℝ) : ℝ :=
  5 * (s - 3 / 4) ^ 4 * (7 / 8 - s) ^ 4 * (13 / 8 - 2 * s)

private noncomputable def psiPoly2 (s : ℝ) : ℝ :=
  5 * (s - 3 / 4) ^ 3 * (7 / 8 - s) ^ 3 *
    (4 * (13 / 8 - 2 * s) ^ 2 - 2 * (s - 3 / 4) * (7 / 8 - s))

private noncomputable def psiPoly3 (s : ℝ) : ℝ :=
  15 * (s - 3 / 4) ^ 2 * (7 / 8 - s) ^ 2 * (13 / 8 - 2 * s) *
    (4 * (13 / 8 - 2 * s) ^ 2 - 8 * (s - 3 / 4) * (7 / 8 - s))

private noncomputable def psiPoly4 (s : ℝ) : ℝ :=
  15 * (s - 3 / 4) * (7 / 8 - s) *
    (2 * (13 / 8 - 2 * s) ^ 2 *
        (4 * (13 / 8 - 2 * s) ^ 2 - 8 * (s - 3 / 4) * (7 / 8 - s)) +
      (s - 3 / 4) * (7 / 8 - s) *
        (-2 * (4 * (13 / 8 - 2 * s) ^ 2 - 8 * (s - 3 / 4) * (7 / 8 - s)) -
          24 * (13 / 8 - 2 * s) ^ 2))

private lemma hasDerivAt_sub_l (a : ℝ) (s : ℝ) : HasDerivAt (fun t : ℝ ↦ t - a) 1 s :=
  (hasDerivAt_id s).sub_const a

private lemma hasDerivAt_sub_r (b c : ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ b - c * t) (-c) s :=
  (hasDerivAt_fun_sub (hasDerivAt_const s b) ((hasDerivAt_id' s).const_mul c)).congr_deriv
    (by ring)

private lemma hasDerivAt_psiPoly0 (s : ℝ) : HasDerivAt psiPoly0 (psiPoly1 s) s := by
  have h1 := hasDerivAt_fun_pow (hasDerivAt_sub_l (3 / 4) s) 5
  have h2 := hasDerivAt_fun_pow (by simpa using hasDerivAt_sub_r (7 / 8) 1 s) 5
  exact (hasDerivAt_fun_mul h1 h2).congr_deriv (by dsimp only [psiPoly1]; ring)

private lemma hasDerivAt_psiPoly1 (s : ℝ) : HasDerivAt psiPoly1 (psiPoly2 s) s := by
  have ha := (hasDerivAt_fun_pow (hasDerivAt_sub_l (3 / 4) s) 4).const_mul 5
  have hb := hasDerivAt_fun_pow (by simpa using hasDerivAt_sub_r (7 / 8) 1 s) 4
  have hc := hasDerivAt_sub_r (13 / 8) 2 s
  exact (hasDerivAt_fun_mul (hasDerivAt_fun_mul ha hb) hc).congr_deriv
    (by dsimp only [psiPoly2]; ring)

private lemma hasDerivAt_psiPoly2 (s : ℝ) : HasDerivAt psiPoly2 (psiPoly3 s) s := by
  have ha := (hasDerivAt_fun_pow (hasDerivAt_sub_l (3 / 4) s) 3).const_mul 5
  have hb := hasDerivAt_fun_pow (by simpa using hasDerivAt_sub_r (7 / 8) 1 s) 3
  have hq1 := (hasDerivAt_fun_pow (hasDerivAt_sub_r (13 / 8) 2 s) 2).const_mul 4
  have hq2 := hasDerivAt_fun_mul ((hasDerivAt_sub_l (3 / 4) s).const_mul 2)
    (by simpa using hasDerivAt_sub_r (7 / 8) 1 s)
  exact (hasDerivAt_fun_mul (hasDerivAt_fun_mul ha hb)
    (hasDerivAt_fun_sub hq1 hq2)).congr_deriv (by dsimp only [psiPoly3]; ring)

private lemma hasDerivAt_psiPoly3 (s : ℝ) : HasDerivAt psiPoly3 (psiPoly4 s) s := by
  have ha := (hasDerivAt_fun_pow (hasDerivAt_sub_l (3 / 4) s) 2).const_mul 15
  have hb := hasDerivAt_fun_pow (by simpa using hasDerivAt_sub_r (7 / 8) 1 s) 2
  have hc := hasDerivAt_sub_r (13 / 8) 2 s
  have hq1 := (hasDerivAt_fun_pow (hasDerivAt_sub_r (13 / 8) 2 s) 2).const_mul 4
  have hq2 := hasDerivAt_fun_mul ((hasDerivAt_sub_l (3 / 4) s).const_mul 8)
    (by simpa using hasDerivAt_sub_r (7 / 8) 1 s)
  exact (hasDerivAt_fun_mul (hasDerivAt_fun_mul (hasDerivAt_fun_mul ha hb) hc)
    (hasDerivAt_fun_sub hq1 hq2)).congr_deriv (by dsimp only [psiPoly4]; ring)

private lemma hasDerivAt_bumpClamp {p p' : ℝ → ℝ}
    (hp : ∀ s, HasDerivAt p (p' s) s)
    (hp'_l : p' (3 / 4) = 0) (hp'_r : p' (7 / 8) = 0) (s : ℝ) :
    HasDerivAt (fun t ↦ p (bumpClamp t)) (p' (bumpClamp s)) s := by
  let f : ℝ → ℝ := fun t ↦ p (bumpClamp t)
  change HasDerivAt f (p' (bumpClamp s)) s
  rcases lt_trichotomy s (3 / 4) with hs | rfl | hs
  · have hev : f =ᶠ[𝓝 s] fun _ ↦ p (3 / 4) :=
      Filter.Eventually.mono (Iio_mem_nhds hs) fun t ht ↦ by simp [f, bumpClamp_eq_left ht.le]
    rw [bumpClamp_eq_left hs.le, hp'_l]
    exact (hasDerivAt_const s (p (3 / 4))).congr_of_eventuallyEq hev
  · rw [bumpClamp_eq_self ⟨le_rfl, by norm_num⟩, hp'_l]
    have hleft : HasDerivWithinAt f 0 (Iic (3 / 4)) (3 / 4) :=
      (hasDerivWithinAt_const (3 / 4) (Iic (3 / 4)) (p (3 / 4))).congr
        (fun t ht ↦ by simp [f, bumpClamp_eq_left ht]) (by simp [f, bumpClamp_eq_left le_rfl])
    have hright : HasDerivWithinAt f 0 (Icc (3 / 4) (7 / 8)) (3 / 4) := by
      have h0 := (hp (3 / 4)).hasDerivWithinAt (s := Icc (3 / 4 : ℝ) (7 / 8))
      rw [hp'_l] at h0
      exact h0.congr (fun t ht ↦ by simp [f, bumpClamp_eq_self ht])
        (by simp [f, bumpClamp_eq_left le_rfl])
    have hunion : Iic (3 / 4 : ℝ) ∪ Icc (3 / 4) (7 / 8) = Iic (7 / 8) := by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]
      exact ⟨fun h ↦ by rcases h with h | h <;> linarith,
        fun h ↦ (le_or_gt t (3 / 4)).elim Or.inl fun ht ↦ Or.inr ⟨ht.le, h⟩⟩
    have hu := hleft.union hright; rw [hunion] at hu
    exact hu.hasDerivAt (Iic_mem_nhds (by norm_num : (3 / 4 : ℝ) < 7 / 8))
  · rcases lt_trichotomy s (7 / 8) with hs2 | rfl | hs2
    · have hev : f =ᶠ[𝓝 s] p := Filter.Eventually.mono (Ioo_mem_nhds hs hs2) fun t ht ↦ by
        simp [f, bumpClamp_eq_self (Ioo_subset_Icc_self ht)]
      rw [bumpClamp_eq_self ⟨hs.le, hs2.le⟩]
      exact (hp s).congr_of_eventuallyEq hev
    · rw [bumpClamp_eq_self ⟨by norm_num, le_rfl⟩, hp'_r]
      have hright : HasDerivWithinAt f 0 (Ici (7 / 8)) (7 / 8) :=
        (hasDerivWithinAt_const (7 / 8) (Ici (7 / 8)) (p (7 / 8))).congr
          (fun t ht ↦ by simp [f, bumpClamp_eq_right ht]) (by simp [f, bumpClamp_eq_right le_rfl])
      have hleft : HasDerivWithinAt f 0 (Icc (3 / 4) (7 / 8)) (7 / 8) := by
        have h0 := (hp (7 / 8)).hasDerivWithinAt (s := Icc (3 / 4 : ℝ) (7 / 8))
        rw [hp'_r] at h0
        exact h0.congr (fun t ht ↦ by simp [f, bumpClamp_eq_self ht])
          (by simp [f, bumpClamp_eq_right le_rfl])
      have hunion : Icc (3 / 4 : ℝ) (7 / 8) ∪ Ici (7 / 8) = Ici (3 / 4) := by
        ext t; simp only [mem_union, mem_Icc, mem_Ici]
        exact ⟨fun h ↦ by rcases h with h | h <;> linarith,
          fun h ↦ (le_or_gt t (7 / 8)).elim (fun ht ↦ Or.inl ⟨h, ht⟩) fun ht ↦ Or.inr ht.le⟩
      have hu := hleft.union hright; rw [hunion] at hu
      exact hu.hasDerivAt (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 7 / 8))
    · have hev : f =ᶠ[𝓝 s] fun _ ↦ p (7 / 8) :=
        Filter.Eventually.mono (Ioi_mem_nhds hs2) fun t ht ↦ by simp [f, bumpClamp_eq_right ht.le]
      rw [bumpClamp_eq_right hs2.le, hp'_r]
      exact (hasDerivAt_const s (p (7 / 8))).congr_of_eventuallyEq hev

/-- Zero-mean $C^3$ wave profile $\chi(s) = \psi'(s)$ supported on $[3/4, 7/8]$. -/
noncomputable def chiWave (s : ℝ) : ℝ := deriv psiBump s

lemma chiWave_def (s : ℝ) : chiWave s = deriv psiBump s := by rfl

private lemma psiBump_eq_comp : psiBump = fun t ↦ psiPoly0 (bumpClamp t) := rfl

private lemma chiWave_eq_comp : chiWave = fun t ↦ psiPoly1 (bumpClamp t) := by
  ext s
  exact (hasDerivAt_bumpClamp hasDerivAt_psiPoly0 (by simp [psiPoly1]) (by simp [psiPoly1]) s).deriv

private lemma deriv_chiWave_eq_comp : deriv chiWave = fun t ↦ psiPoly2 (bumpClamp t) := by
  ext s; rw [chiWave_eq_comp]
  exact (hasDerivAt_bumpClamp hasDerivAt_psiPoly1 (by simp [psiPoly2]) (by simp [psiPoly2]) s).deriv

private lemma deriv_deriv_chiWave_eq_comp :
    deriv (deriv chiWave) = fun t ↦ psiPoly3 (bumpClamp t) := by
  ext s; rw [deriv_chiWave_eq_comp]
  exact (hasDerivAt_bumpClamp hasDerivAt_psiPoly2 (by simp [psiPoly3]) (by simp [psiPoly3]) s).deriv

private lemma deriv_deriv_deriv_chiWave_eq_comp :
    deriv (deriv (deriv chiWave)) = fun t ↦ psiPoly4 (bumpClamp t) := by
  ext s; rw [deriv_deriv_chiWave_eq_comp]
  exact (hasDerivAt_bumpClamp hasDerivAt_psiPoly3 (by simp [psiPoly4]) (by simp [psiPoly4]) s).deriv

lemma chiWave_eq_of_mem {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (7 / 8)) :
    chiWave s = 5 * (s - 3 / 4) ^ 4 * (7 / 8 - s) ^ 4 * (13 / 8 - 2 * s) := by
  rw [chiWave_eq_comp]; dsimp only; rw [bumpClamp_eq_self hs]; rfl

lemma chiWave_eq_zero_of_le {s : ℝ} (hs : s ≤ 3 / 4) : chiWave s = 0 := by
  rw [chiWave_eq_comp]; dsimp only; rw [bumpClamp_eq_left hs]; simp [psiPoly1]

lemma chiWave_eq_zero_of_ge {s : ℝ} (hs : 7 / 8 ≤ s) : chiWave s = 0 := by
  rw [chiWave_eq_comp]; dsimp only; rw [bumpClamp_eq_right hs]; simp [psiPoly1]

lemma deriv_chiWave_eq_zero_of_le {s : ℝ} (hs : s ≤ 3 / 4) : deriv chiWave s = 0 := by
  rw [deriv_chiWave_eq_comp]; dsimp only; rw [bumpClamp_eq_left hs]; simp [psiPoly2]

lemma deriv_chiWave_eq_zero_of_ge {s : ℝ} (hs : 7 / 8 ≤ s) : deriv chiWave s = 0 := by
  rw [deriv_chiWave_eq_comp]; dsimp only; rw [bumpClamp_eq_right hs]; simp [psiPoly2]

lemma deriv_deriv_chiWave_eq_zero_of_le {s : ℝ} (hs : s ≤ 3 / 4) :
    deriv (deriv chiWave) s = 0 := by
  rw [deriv_deriv_chiWave_eq_comp]; dsimp only; rw [bumpClamp_eq_left hs]; simp [psiPoly3]

lemma deriv_deriv_chiWave_eq_zero_of_ge {s : ℝ} (hs : 7 / 8 ≤ s) :
    deriv (deriv chiWave) s = 0 := by
  rw [deriv_deriv_chiWave_eq_comp]; dsimp only; rw [bumpClamp_eq_right hs]; simp [psiPoly3]

lemma hasDerivAt_psiBump (s : ℝ) : HasDerivAt psiBump (chiWave s) s := by
  rw [chiWave_eq_comp, psiBump_eq_comp]
  exact hasDerivAt_bumpClamp hasDerivAt_psiPoly0 (by simp [psiPoly1]) (by simp [psiPoly1]) s

lemma hasDerivAt_chiWave (s : ℝ) : HasDerivAt chiWave (deriv chiWave s) s := by
  rw [deriv_chiWave_eq_comp, chiWave_eq_comp]
  exact hasDerivAt_bumpClamp hasDerivAt_psiPoly1 (by simp [psiPoly2]) (by simp [psiPoly2]) s

lemma hasDerivAt_deriv_chiWave (s : ℝ) :
    HasDerivAt (deriv chiWave) (deriv (deriv chiWave) s) s := by
  rw [deriv_deriv_chiWave_eq_comp, deriv_chiWave_eq_comp]
  exact hasDerivAt_bumpClamp hasDerivAt_psiPoly2 (by simp [psiPoly3]) (by simp [psiPoly3]) s

lemma hasDerivAt_deriv_deriv_chiWave (s : ℝ) :
    HasDerivAt (deriv (deriv chiWave)) (deriv (deriv (deriv chiWave)) s) s := by
  rw [deriv_deriv_deriv_chiWave_eq_comp, deriv_deriv_chiWave_eq_comp]
  exact hasDerivAt_bumpClamp hasDerivAt_psiPoly3 (by simp [psiPoly4]) (by simp [psiPoly4]) s

lemma continuous_psiBump : Continuous psiBump := by
  rw [psiBump_eq_comp]
  exact (show Continuous fun s : ℝ ↦ (s - 3 / 4) ^ 5 * (7 / 8 - s) ^ 5 by fun_prop).comp
    continuous_bumpClamp

lemma continuous_chiWave : Continuous chiWave := by
  rw [chiWave_eq_comp]
  exact (show Continuous fun s : ℝ ↦
      5 * (s - 3 / 4) ^ 4 * (7 / 8 - s) ^ 4 * (13 / 8 - 2 * s) by fun_prop).comp
    continuous_bumpClamp

lemma continuous_deriv_chiWave : Continuous (deriv chiWave) := by
  rw [deriv_chiWave_eq_comp]
  exact (show Continuous fun s : ℝ ↦ 5 * (s - 3 / 4) ^ 3 * (7 / 8 - s) ^ 3 *
      (4 * (13 / 8 - 2 * s) ^ 2 - 2 * (s - 3 / 4) * (7 / 8 - s)) by fun_prop).comp
    continuous_bumpClamp

lemma continuous_deriv_deriv_chiWave : Continuous (deriv (deriv chiWave)) := by
  rw [deriv_deriv_chiWave_eq_comp]
  exact (show Continuous fun s : ℝ ↦ 15 * (s - 3 / 4) ^ 2 * (7 / 8 - s) ^ 2 * (13 / 8 - 2 * s) *
      (4 * (13 / 8 - 2 * s) ^ 2 - 8 * (s - 3 / 4) * (7 / 8 - s)) by fun_prop).comp
    continuous_bumpClamp

lemma continuous_deriv_deriv_deriv_chiWave : Continuous (deriv (deriv (deriv chiWave))) := by
  rw [deriv_deriv_deriv_chiWave_eq_comp]
  exact (show Continuous fun s : ℝ ↦ 15 * (s - 3 / 4) * (7 / 8 - s) *
    (2 * (13 / 8 - 2 * s) ^ 2 * (4 * (13 / 8 - 2 * s) ^ 2 - 8 * (s - 3 / 4) * (7 / 8 - s)) +
      (s - 3 / 4) * (7 / 8 - s) *
        (-2 * (4 * (13 / 8 - 2 * s) ^ 2 - 8 * (s - 3 / 4) * (7 / 8 - s)) -
          24 * (13 / 8 - 2 * s) ^ 2)) by fun_prop).comp continuous_bumpClamp

private lemma exists_bound_of_compact_support {f : ℝ → ℝ} (hf : Continuous f)
    (hle : ∀ s ≤ 3 / 4, f s = 0) (hge : ∀ s, 7 / 8 ≤ s → f s = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, |f s| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.abs.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (3 / 4 : ℝ) (7 / 8)
  · exact (hM (mem_image_of_mem _ hs)).trans (le_max_left _ _)
  · rcases lt_or_ge s (3 / 4) with h | h
    · rw [hle s h.le, abs_zero]; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
    · rw [hge s (lt_of_not_ge fun h2 ↦ hs ⟨h, h2⟩).le, abs_zero]
      exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le

private lemma exists_chiWave_bounds :
    (∃ C : ℝ, 0 < C ∧ ∀ s, |chiWave s| ≤ C) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ s, |deriv chiWave s| ≤ C) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ s, |deriv (deriv chiWave) s| ≤ C) :=
  ⟨exists_bound_of_compact_support continuous_chiWave
      (fun _ h ↦ chiWave_eq_zero_of_le h) (fun _ h ↦ chiWave_eq_zero_of_ge h),
    exists_bound_of_compact_support continuous_deriv_chiWave
      (fun _ h ↦ deriv_chiWave_eq_zero_of_le h) (fun _ h ↦ deriv_chiWave_eq_zero_of_ge h),
    exists_bound_of_compact_support continuous_deriv_deriv_chiWave
      (fun _ h ↦ deriv_deriv_chiWave_eq_zero_of_le h)
      (fun _ h ↦ deriv_deriv_chiWave_eq_zero_of_ge h)⟩

lemma integral_chiWave_eq_zero : ∫ s in (0 : ℝ)..1, chiWave s = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_psiBump s) (continuous_chiWave.intervalIntegrable 0 1)
  rw [h, psiBump_eq_zero_of_not_mem (by norm_num), psiBump_eq_zero_of_not_mem (by norm_num)]
  norm_num

lemma integral_sq_mul_chiWave_neg : ∫ s in (0 : ℝ)..1, s ^ 2 * chiWave s < 0 := by
  have hsq : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := fun s ↦ by
    simpa using hasDerivAt_fun_pow (hasDerivAt_id' s) 2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun s _ ↦ hsq s) (fun s _ ↦ hasDerivAt_psiBump s)
    ((continuous_const.mul continuous_id : Continuous (fun s : ℝ ↦ 2 * s)).intervalIntegrable 0 1)
    (continuous_chiWave.intervalIntegrable 0 1)
  have heq : ∫ s in (0 : ℝ)..1, s ^ 2 * chiWave s = -2 * ∫ s in (0 : ℝ)..1, s * psiBump s := by
    have hmul : (fun s : ℝ ↦ (2 * s) * psiBump s) = fun s ↦ 2 * (s * psiBump s) := by
      ext s; ring
    rw [psiBump_eq_zero_of_not_mem (by norm_num), psiBump_eq_zero_of_not_mem (by norm_num)] at hibp
    rw [hibp, hmul, intervalIntegral.integral_const_mul]; ring
  rw [heq]
  have hc : Continuous (fun s : ℝ ↦ s * psiBump s) := continuous_id.mul continuous_psiBump
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (3 / 4)) (hc.intervalIntegrable (3 / 4) 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (3 / 4) (7 / 8)) (hc.intervalIntegrable (7 / 8) 1)
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(3 / 4), s * psiBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦ mul_nonneg hs.1 (psiBump_nonneg s)
  have hnn2 : 0 ≤ ∫ s in (7 / 8 : ℝ)..1, s * psiBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
      mul_nonneg (le_trans (by norm_num) hs.1) (psiBump_nonneg s)
  have hpos : 0 < ∫ s in (3 / 4 : ℝ)..(7 / 8), s * psiBump s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable (3 / 4) (7 / 8))
      (fun s hs ↦ mul_pos (lt_trans (by norm_num) hs.1) (psiBump_pos_of_mem_Ioo hs)) (by norm_num)
  linarith

/-! ### Unit-scale radial wave solution `etaWave` and partial derivatives -/

/-- Unit-scale radial linear wave solution $\eta(\tau, \rho)$ on $\mathbb{R} \times (0, \infty)$. -/
noncomputable def etaWave (τ ρ : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)

/-- First $\tau$-derivative $\eta_\tau(\tau, \rho)$. -/
noncomputable def etaWave_t (τ ρ : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)

/-- First $\rho$-derivative $\eta_\rho(\tau, \rho)$. -/
noncomputable def etaWave_r (τ ρ : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1,
    (deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) -
      chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3)

/-- Second $\tau$-derivative $\eta_{\tau\tau}(\tau, \rho)$. -/
noncomputable def etaWave_tt (τ ρ : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, deriv (deriv chiWave) (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)

/-- Second $\rho$-derivative $\eta_{\rho\rho}(\tau, \rho)$. -/
noncomputable def etaWave_rr (τ ρ : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1,
    (deriv (deriv chiWave) (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) -
      2 * deriv chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3 +
      3 * chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 5)

lemma etaWave_def (τ ρ : ℝ) :
    etaWave τ ρ =
      2 * ∫ u in (0 : ℝ)..1, chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) := by rfl

lemma etaWave_t_def (τ ρ : ℝ) :
    etaWave_t τ ρ =
      2 * ∫ u in (0 : ℝ)..1, deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) := by rfl

lemma etaWave_r_def (τ ρ : ℝ) :
    etaWave_r τ ρ =
      2 * ∫ u in (0 : ℝ)..1,
        (deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) -
          chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3) := by rfl

lemma etaWave_tt_def (τ ρ : ℝ) :
    etaWave_tt τ ρ =
      2 * ∫ u in (0 : ℝ)..1,
        deriv (deriv chiWave) (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) := by rfl

lemma etaWave_rr_def (τ ρ : ℝ) :
    etaWave_rr τ ρ =
      2 * ∫ u in (0 : ℝ)..1,
        (deriv (deriv chiWave) (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) -
          2 * deriv chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3 +
          3 * chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 5) := by rfl

private lemma sqrt_two_mul_add_sq_pos {ρ u : ℝ} (hρ : 0 < ρ) :
    0 < Real.sqrt (2 * ρ + u ^ 2) := Real.sqrt_pos.mpr (by positivity)

private lemma sqrt_two_mul_add_sq_ne_zero {ρ u : ℝ} (hρ : 0 < ρ) :
    Real.sqrt (2 * ρ + u ^ 2) ≠ 0 := (sqrt_two_mul_add_sq_pos hρ).ne'

private lemma hasDerivAt_sqrt_pow {ρ u : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    HasDerivAt (fun y : ℝ ↦ (Real.sqrt (2 * y + u ^ 2)) ^ n)
      (n * (Real.sqrt (2 * ρ + u ^ 2)) ^ (n - 1) / Real.sqrt (2 * ρ + u ^ 2)) ρ := by
  have hpos : 0 < 2 * ρ + u ^ 2 := by positivity
  have hinner : HasDerivAt (fun y : ℝ ↦ 2 * y + u ^ 2) 2 ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul 2).add_const (u ^ 2)
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (2 * y + u ^ 2))
      (1 / Real.sqrt (2 * ρ + u ^ 2)) ρ := by
    convert (Real.hasDerivAt_sqrt hpos.ne').comp ρ hinner using 1
    · rfl
    · field_simp
  convert hasDerivAt_fun_pow hsqrt n using 1
  ring

private lemma hasDerivAt_intervalIntegral_of_bound {s : Set ℝ} {x₀ : ℝ}
    (hs : s ∈ 𝓝 x₀) {F F' : ℝ → ℝ → ℝ} {B : ℝ}
    (hF_cont : ∀ x ∈ s, Continuous (F x)) (hF'_cont : Continuous (F' x₀))
    (h_bound : ∀ x ∈ s, ∀ u ∈ Ioc (0 : ℝ) 1, ‖F' x u‖ ≤ B)
    (h_diff : ∀ x ∈ s, ∀ u ∈ Ioc (0 : ℝ) 1, HasDerivAt (F · u) (F' x u) x) :
    HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..1, F x u) (∫ u in (0 : ℝ)..1, F' x₀ u) x₀ := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hmeas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Filter.Eventually.mono hs fun x hx ↦ (hF_cont x hx).aestronglyMeasurable
  have hint : Integrable (F x₀) μ := (hF_cont x₀ (mem_of_mem_nhds hs)).integrableOn_Ioc
  have hμ_ae : ∀ᵐ u ∂μ, u ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint
    hF'_cont.aestronglyMeasurable (hμ_ae.mono fun u hu x hx ↦ h_bound x hx u hu)
    (integrable_const B) (hμ_ae.mono fun u hu x hx ↦ h_diff x hx u hu)).2
  have heq1 : (fun x ↦ ∫ u in (0 : ℝ)..1, F x u) = fun x ↦ ∫ u, F x u ∂μ := by
    ext x; exact intervalIntegral.integral_of_le zero_le_one
  rw [heq1, intervalIntegral.integral_of_le zero_le_one]
  exact hres

private lemma hasDerivAt_t_div_sqrt (g g' : ℝ → ℝ) (hg_cont : Continuous g)
    (hg'_cont : Continuous g') (hg_diff : ∀ s, HasDerivAt g (g' s) s)
    {C : ℝ} (hC_pos : 0 < C) (hC : ∀ s, |g' s| ≤ C) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ 2 * ∫ u in (0 : ℝ)..1, g (t + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2))
      (2 * ∫ u in (0 : ℝ)..1, g' (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)) τ := by
  have hS_lb : ∀ u, Real.sqrt (2 * ρ) ≤ Real.sqrt (2 * ρ + u ^ 2) := fun u ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg u))
  have hS_pos : 0 < Real.sqrt (2 * ρ) := Real.sqrt_pos.mpr (by positivity)
  have hS_cont : Continuous (fun u : ℝ ↦ Real.sqrt (2 * ρ + u ^ 2)) :=
    (continuous_const.add (continuous_id.pow 2)).sqrt
  have hS_ne : ∀ u, Real.sqrt (2 * ρ + u ^ 2) ≠ 0 := fun u ↦ sqrt_two_mul_add_sq_ne_zero hρ
  have harg : ∀ t : ℝ, Continuous (fun u : ℝ ↦ t + ρ + u ^ 2) := fun t ↦
    continuous_const.add (continuous_id.pow 2)
  have hkey := hasDerivAt_intervalIntegral_of_bound (univ_mem : univ ∈ 𝓝 τ)
    (F := fun t u ↦ g (t + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2))
    (F' := fun t u ↦ g' (t + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2))
    (B := C / Real.sqrt (2 * ρ))
    (fun t _ ↦ (hg_cont.comp (harg t)).div hS_cont hS_ne)
    ((hg'_cont.comp (harg τ)).div hS_cont hS_ne)
    (fun t _ u _ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_two_mul_add_sq_pos hρ)]
      exact div_le_div₀ hC_pos.le (hC _) hS_pos (hS_lb u))
    (fun t _ u _ ↦ by
      have harg : HasDerivAt (fun x ↦ x + ρ + u ^ 2) 1 t := by
        simpa using ((hasDerivAt_id' t).add_const ρ).add_const (u ^ 2)
      simpa using ((hg_diff (t + ρ + u ^ 2)).comp t harg).div_const (Real.sqrt (2 * ρ + u ^ 2)))
  exact hkey.const_mul 2

lemma hasDerivAt_etaWave_t (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ etaWave t ρ) (etaWave_t τ ρ) τ := by
  obtain ⟨_, ⟨C₂, hC₂_pos, hC₂⟩, _⟩ := exists_chiWave_bounds
  exact hasDerivAt_t_div_sqrt chiWave (deriv chiWave) continuous_chiWave continuous_deriv_chiWave
    hasDerivAt_chiWave hC₂_pos hC₂ τ hρ

lemma hasDerivAt_etaWave_tt (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ etaWave_t t ρ) (etaWave_tt τ ρ) τ := by
  obtain ⟨_, _, ⟨C₃, hC₃_pos, hC₃⟩⟩ := exists_chiWave_bounds
  exact hasDerivAt_t_div_sqrt (deriv chiWave) (deriv (deriv chiWave))
    continuous_deriv_chiWave continuous_deriv_deriv_chiWave hasDerivAt_deriv_chiWave
    hC₃_pos hC₃ τ hρ

private lemma hasDerivAt_r_div_sqrt_pow (g g' : ℝ → ℝ) (hg_cont : Continuous g)
    (hg'_cont : Continuous g') (hg_diff : ∀ s, HasDerivAt g (g' s) s)
    {C C' : ℝ} (hC_pos : 0 < C) (hC : ∀ s, |g s| ≤ C)
    (hC'_pos : 0 < C') (hC' : ∀ s, |g' s| ≤ C') (k : ℕ) (hk : 0 < k)
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt
      (fun y ↦ ∫ u in (0 : ℝ)..1, g (τ + y + u ^ 2) / (Real.sqrt (2 * y + u ^ 2)) ^ k)
      (∫ u in (0 : ℝ)..1,
        (g' (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ k -
          (k : ℝ) * g (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ (k + 2))) ρ := by
  let δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  have hs : Ioi δ ∈ 𝓝 ρ := Ioi_mem_nhds (half_lt_self hρ)
  have hS_lb : ∀ y ∈ Ioi δ, ∀ u, Real.sqrt (2 * δ) ≤ Real.sqrt (2 * y + u ^ 2) := fun y hy u ↦
    Real.sqrt_le_sqrt (by linarith [sq_nonneg u, hy.out])
  have hS_pos : 0 < Real.sqrt (2 * δ) := Real.sqrt_pos.mpr (by positivity)
  have hcont_denom : ∀ (y : ℝ) (m : ℕ),
      Continuous (fun u : ℝ ↦ (Real.sqrt (2 * y + u ^ 2)) ^ m) := fun y m ↦
    ((continuous_const.add (continuous_id.pow 2)).sqrt).pow m
  have hcont_arg : ∀ y : ℝ, Continuous (fun u : ℝ ↦ τ + y + u ^ 2) := fun y ↦
    continuous_const.add (continuous_id.pow 2)
  refine hasDerivAt_intervalIntegral_of_bound hs
    (F := fun y u ↦ g (τ + y + u ^ 2) / (Real.sqrt (2 * y + u ^ 2)) ^ k)
    (F' := fun y u ↦ g' (τ + y + u ^ 2) / (Real.sqrt (2 * y + u ^ 2)) ^ k -
      (k : ℝ) * g (τ + y + u ^ 2) / (Real.sqrt (2 * y + u ^ 2)) ^ (k + 2))
    (B := C' / (Real.sqrt (2 * δ)) ^ k + k * C / (Real.sqrt (2 * δ)) ^ (k + 2))
    (fun y hy ↦ (hg_cont.comp (hcont_arg y)).div (hcont_denom y k)
      (fun u ↦ pow_ne_zero k (sqrt_two_mul_add_sq_ne_zero (lt_trans hδ hy))))
    (((hg'_cont.comp (hcont_arg ρ)).div (hcont_denom ρ k)
      (fun u ↦ pow_ne_zero k (sqrt_two_mul_add_sq_ne_zero hρ))).sub
      ((continuous_const.mul (hg_cont.comp (hcont_arg ρ))).div (hcont_denom ρ (k + 2))
        (fun u ↦ pow_ne_zero (k + 2) (sqrt_two_mul_add_sq_ne_zero hρ))))
    (fun y hy u _ ↦ by
      have hSy : 0 < Real.sqrt (2 * y + u ^ 2) := sqrt_two_mul_add_sq_pos (lt_trans hδ hy)
      have h1 : |g' (τ + y + u ^ 2) / (Real.sqrt (2 * y + u ^ 2)) ^ k| ≤
          C' / (Real.sqrt (2 * δ)) ^ k := by
        rw [abs_div, abs_of_pos (pow_pos hSy k)]
        exact div_le_div₀ hC'_pos.le (hC' _) (pow_pos hS_pos k)
          (pow_le_pow_left₀ hS_pos.le (hS_lb y hy u) k)
      have h2 : |(k : ℝ) * g (τ + y + u ^ 2) / (Real.sqrt (2 * y + u ^ 2)) ^ (k + 2)| ≤
          k * C / (Real.sqrt (2 * δ)) ^ (k + 2) := by
        rw [abs_div, abs_of_pos (pow_pos hSy (k + 2)), abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hC _) (Nat.cast_nonneg k))
          (pow_pos hS_pos (k + 2)) (pow_le_pow_left₀ hS_pos.le (hS_lb y hy u) (k + 2))
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add h1 h2))
    (fun y hy u _ ↦ by
      have hy0 : 0 < y := lt_trans hδ hy
      have hSy := sqrt_two_mul_add_sq_ne_zero (u := u) hy0
      have harg : HasDerivAt (fun z ↦ τ + z + u ^ 2) 1 y := by
        simpa using ((hasDerivAt_const y τ).add (hasDerivAt_id' y)).add_const (u ^ 2)
      have hnum : HasDerivAt (fun z ↦ g (τ + z + u ^ 2)) (g' (τ + y + u ^ 2)) y :=
        (((hg_diff (τ + y + u ^ 2)).comp y harg).congr_of_eventuallyEq
          (f₁ := fun z ↦ g (τ + z + u ^ 2)) (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (mul_one _)
      have hdiv := hasDerivAt_fun_div hnum (hasDerivAt_sqrt_pow (u := u) hy0 k)
        (pow_ne_zero k hSy)
      refine hdiv.congr_deriv ?_
      have hS_sq : Real.sqrt (2 * y + u ^ 2) ^ 2 = 2 * y + u ^ 2 := Real.sq_sqrt (by positivity)
      have hk1 : (Real.sqrt (2 * y + u ^ 2)) ^ k =
          (Real.sqrt (2 * y + u ^ 2)) ^ (k - 1) * Real.sqrt (2 * y + u ^ 2) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hk2 : (Real.sqrt (2 * y + u ^ 2)) ^ (k + 2) =
          (Real.sqrt (2 * y + u ^ 2)) ^ k * (Real.sqrt (2 * y + u ^ 2)) ^ 2 := by ring
      rw [hk2, hk1]; field_simp [hSy])

lemma hasDerivAt_etaWave_r (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun y ↦ etaWave τ y) (etaWave_r τ ρ) ρ := by
  obtain ⟨⟨C₁, hC₁_pos, hC₁⟩, ⟨C₂, hC₂_pos, hC₂⟩, _⟩ := exists_chiWave_bounds
  have h := hasDerivAt_r_div_sqrt_pow chiWave (deriv chiWave) continuous_chiWave
    continuous_deriv_chiWave hasDerivAt_chiWave hC₁_pos hC₁ hC₂_pos hC₂ 1 Nat.one_pos τ hρ
  simpa only [etaWave, etaWave_r, pow_one, Nat.cast_one, one_mul] using h.const_mul 2

lemma hasDerivAt_etaWave_rr (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun y ↦ etaWave_r τ y) (etaWave_rr τ ρ) ρ := by
  obtain ⟨⟨C₁, hC₁_pos, hC₁⟩, ⟨C₂, hC₂_pos, hC₂⟩, ⟨C₃, hC₃_pos, hC₃⟩⟩ := exists_chiWave_bounds
  have h1 := hasDerivAt_r_div_sqrt_pow (deriv chiWave) (deriv (deriv chiWave))
    continuous_deriv_chiWave continuous_deriv_deriv_chiWave hasDerivAt_deriv_chiWave
    hC₂_pos hC₂ hC₃_pos hC₃ 1 Nat.one_pos τ hρ
  have h2 := hasDerivAt_r_div_sqrt_pow chiWave (deriv chiWave)
    continuous_chiWave continuous_deriv_chiWave hasDerivAt_chiWave
    hC₁_pos hC₁ hC₂_pos hC₂ 3 (by decide) τ hρ
  simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2
  have hS : ∀ u, Real.sqrt (2 * ρ + u ^ 2) ≠ 0 := fun u ↦ sqrt_two_mul_add_sq_ne_zero hρ
  have hia1 : IntervalIntegrable (fun u ↦ deriv (deriv chiWave) (τ + ρ + u ^ 2) /
      Real.sqrt (2 * ρ + u ^ 2) - deriv chiWave (τ + ρ + u ^ 2) /
      Real.sqrt (2 * ρ + u ^ 2) ^ (1 + 2)) volume 0 1 :=
    (((continuous_deriv_deriv_chiWave.comp (by fun_prop)).div (Continuous.sqrt (by fun_prop))
      hS).sub ((continuous_deriv_chiWave.comp (by fun_prop)).div
        ((Continuous.sqrt (by fun_prop)).pow 3)
        (fun u ↦ pow_ne_zero 3 (hS u)))).intervalIntegrable 0 1
  have hia2 : IntervalIntegrable (fun u ↦ deriv chiWave (τ + ρ + u ^ 2) /
      Real.sqrt (2 * ρ + u ^ 2) ^ 3 - 3 * chiWave (τ + ρ + u ^ 2) /
      Real.sqrt (2 * ρ + u ^ 2) ^ (3 + 2)) volume 0 1 :=
    (((continuous_deriv_chiWave.comp (by fun_prop)).div ((Continuous.sqrt (by fun_prop)).pow 3)
      (fun u ↦ pow_ne_zero 3 (hS u))).sub
      ((continuous_const.mul (continuous_chiWave.comp (by fun_prop))).div
        ((Continuous.sqrt (by fun_prop)).pow 5)
        (fun u ↦ pow_ne_zero 5 (hS u)))).intervalIntegrable 0 1
  have hsub := ((hasDerivAt_fun_sub h1 h2).const_mul 2).congr_of_eventuallyEq
    (f₁ := fun y ↦ etaWave_r τ y)
    (Filter.Eventually.mono (Ioi_mem_nhds hρ) fun y hy ↦ by
      have hy0 : 0 < y := hy
      have hSy : ∀ u, Real.sqrt (2 * y + u ^ 2) ≠ 0 := fun u ↦ sqrt_two_mul_add_sq_ne_zero hy0
      have hi1 : IntervalIntegrable
          (fun u ↦ deriv chiWave (τ + y + u ^ 2) / Real.sqrt (2 * y + u ^ 2)) volume 0 1 :=
        ((continuous_deriv_chiWave.comp (by fun_prop)).div
          (Continuous.sqrt (by fun_prop)) hSy).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun u ↦ chiWave (τ + y + u ^ 2) / Real.sqrt (2 * y + u ^ 2) ^ 3) volume 0 1 :=
        ((continuous_chiWave.comp (by fun_prop)).div ((Continuous.sqrt (by fun_prop)).pow 3)
          (fun u ↦ pow_ne_zero 3 (hSy u))).intervalIntegrable 0 1
      dsimp only; rw [etaWave_r_def, intervalIntegral.integral_sub hi1 hi2])
  convert hsub using 1
  rw [etaWave_rr_def]; congr 1; rw [← intervalIntegral.integral_sub hia1 hia2]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

lemma etaWave_eq_zero_of_ge {τ ρ : ℝ} (h : 7 / 8 ≤ τ + ρ) : etaWave τ ρ = 0 := by
  rw [etaWave, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_, mul_zero]
  rw [chiWave_eq_zero_of_ge (by linarith [sq_nonneg u]), zero_div]

lemma etaWave_t_eq_zero_of_ge {τ ρ : ℝ} (h : 7 / 8 ≤ τ + ρ) : etaWave_t τ ρ = 0 := by
  rw [etaWave_t, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_, mul_zero]
  rw [deriv_chiWave_eq_zero_of_ge (by linarith [sq_nonneg u]), zero_div]

lemma etaWave_r_eq_zero_of_ge {τ ρ : ℝ} (h : 7 / 8 ≤ τ + ρ) : etaWave_r τ ρ = 0 := by
  rw [etaWave_r, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_, mul_zero]
  rw [deriv_chiWave_eq_zero_of_ge (by linarith [sq_nonneg u]),
    chiWave_eq_zero_of_ge (by linarith [sq_nonneg u]), zero_div, zero_div, sub_zero]

/-- Exact 2D radial linear wave equation for `etaWave` on `[0, ∞) × (0, ∞)`. -/
theorem etaWave_pde {τ ρ : ℝ} (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    ρ * etaWave_tt τ ρ - (etaWave_r τ ρ + ρ * etaWave_rr τ ρ) = 0 := by
  let S : ℝ → ℝ := fun u ↦ Real.sqrt (2 * ρ + u ^ 2)
  let F : ℝ → ℝ := fun u ↦ u * chiWave (τ + ρ + u ^ 2) / (S u) ^ 3
  let F' : ℝ → ℝ := fun u ↦
    ((chiWave (τ + ρ + u ^ 2) + 2 * u ^ 2 * deriv chiWave (τ + ρ + u ^ 2)) * (S u) ^ 3 -
      u * chiWave (τ + ρ + u ^ 2) * (3 * u * S u)) / ((S u) ^ 3) ^ 2
  have hS_ne : ∀ u, S u ≠ 0 := fun u ↦ sqrt_two_mul_add_sq_ne_zero hρ
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
      simpa using hasDerivAt_fun_pow (hasDerivAt_id' u) 2
    have harg : HasDerivAt (fun v : ℝ ↦ τ + ρ + v ^ 2) (2 * u) u := by
      simpa using hsq.const_add (τ + ρ)
    have hchi : HasDerivAt (fun v : ℝ ↦ chiWave (τ + ρ + v ^ 2))
        (deriv chiWave (τ + ρ + u ^ 2) * (2 * u)) u :=
      (hasDerivAt_chiWave (τ + ρ + u ^ 2)).comp u harg
    have hnum : HasDerivAt (fun v : ℝ ↦ v * chiWave (τ + ρ + v ^ 2))
        (chiWave (τ + ρ + u ^ 2) + 2 * u ^ 2 * deriv chiWave (τ + ρ + u ^ 2)) u :=
      ((hasDerivAt_id' u).mul hchi).congr_deriv (by ring)
    have hargS : HasDerivAt (fun v : ℝ ↦ 2 * ρ + v ^ 2) (2 * u) u := by
      simpa using hsq.const_add (2 * ρ)
    have hposS : 2 * ρ + u ^ 2 ≠ 0 := by positivity
    have hS1 : HasDerivAt S (u / S u) u := by
      refine ((Real.hasDerivAt_sqrt hposS).comp u hargS).congr_deriv ?_
      dsimp only [S]; field_simp [hS_ne u]
    have hden : HasDerivAt (fun v : ℝ ↦ (S v) ^ 3) (3 * u * S u) u := by
      refine (hasDerivAt_fun_pow hS1 3).congr_deriv ?_
      norm_num; field_simp [hS_ne u]
    exact hasDerivAt_fun_div hnum hden (pow_ne_zero 3 (hS_ne u))
  have hF'_cont : Continuous F' :=
    (((continuous_chiWave.comp (by fun_prop)).add
      ((continuous_const.mul (continuous_id.pow 2)).mul
        (continuous_deriv_chiWave.comp (by fun_prop)))).mul
      ((Continuous.sqrt (by fun_prop)).pow 3)).sub
      ((continuous_id.mul (continuous_chiWave.comp (by fun_prop))).mul
        ((continuous_const.mul continuous_id).mul (Continuous.sqrt (by fun_prop)))) |>.div
      (((Continuous.sqrt (by fun_prop)).pow 3).pow 2)
      (fun u ↦ pow_ne_zero 2 (pow_ne_zero 3 (hS_ne u)))
  have h1_int : IntervalIntegrable
      (fun u ↦ deriv (deriv chiWave) (τ + ρ + u ^ 2) / S u) volume 0 1 :=
    ((continuous_deriv_deriv_chiWave.comp (by fun_prop)).div
      (Continuous.sqrt (by fun_prop)) hS_ne).intervalIntegrable 0 1
  have h2_int : IntervalIntegrable (fun u ↦ deriv chiWave (τ + ρ + u ^ 2) / S u -
      chiWave (τ + ρ + u ^ 2) / (S u) ^ 3) volume 0 1 :=
    (((continuous_deriv_chiWave.comp (by fun_prop)).div (Continuous.sqrt (by fun_prop)) hS_ne).sub
      ((continuous_chiWave.comp (by fun_prop)).div ((Continuous.sqrt (by fun_prop)).pow 3)
        (fun u ↦ pow_ne_zero 3 (hS_ne u)))).intervalIntegrable 0 1
  have h3_int : IntervalIntegrable (fun u ↦ deriv (deriv chiWave) (τ + ρ + u ^ 2) / S u -
      2 * deriv chiWave (τ + ρ + u ^ 2) / (S u) ^ 3 +
      3 * chiWave (τ + ρ + u ^ 2) / (S u) ^ 5) volume 0 1 :=
    ((((continuous_deriv_deriv_chiWave.comp (by fun_prop)).div
      (Continuous.sqrt (by fun_prop)) hS_ne).sub
      ((continuous_const.mul (continuous_deriv_chiWave.comp (by fun_prop))).div
        ((Continuous.sqrt (by fun_prop)).pow 3) (fun u ↦ pow_ne_zero 3 (hS_ne u)))).add
      ((continuous_const.mul (continuous_chiWave.comp (by fun_prop))).div
        ((Continuous.sqrt (by fun_prop)).pow 5)
        (fun u ↦ pow_ne_zero 5 (hS_ne u)))).intervalIntegrable 0 1
  have hcomb : ρ * etaWave_tt τ ρ - (etaWave_r τ ρ + ρ * etaWave_rr τ ρ) =
      ∫ u in (0 : ℝ)..1, (-F' u) := by
    rw [etaWave_tt, etaWave_r, etaWave_rr, ← mul_assoc ρ 2, mul_comm ρ 2,
      ← mul_assoc ρ 2, mul_comm ρ 2, ← intervalIntegral.integral_const_mul (2 * ρ),
      ← intervalIntegral.integral_const_mul 2, ← intervalIntegral.integral_const_mul (2 * ρ),
      ← intervalIntegral.integral_add (h2_int.const_mul 2) (h3_int.const_mul (2 * ρ)),
      ← intervalIntegral.integral_sub (h1_int.const_mul (2 * ρ))
        ((h2_int.const_mul 2).add (h3_int.const_mul (2 * ρ)))]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hS2 : (S u) ^ 2 = 2 * ρ + u ^ 2 := Real.sq_sqrt (by positivity)
    have hS4 : (S u) ^ 4 = (2 * ρ + u ^ 2) ^ 2 := by
      rw [show (S u) ^ 4 = ((S u) ^ 2) ^ 2 by ring, hS2]
    dsimp only [F']; field_simp [hS_ne u]; rw [hS4, hS2]; ring
  have hftc : ∫ u in (0 : ℝ)..1, (-F' u) = -(F 1 - F 0) := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        (hF'_cont.intervalIntegrable 0 1)]
  have hF1 : F 1 = 0 := by
    simp only [F, one_pow, one_mul]; rw [chiWave_eq_zero_of_ge (by linarith), zero_div]
  rw [hcomb, hftc, hF1, show F 0 = 0 by simp [F]]; norm_num

/-- Uniform $C^1$ bound on the region $\tau \le \rho \lor (\tau \le 1/4 \land \rho \le 1/4)$. -/
theorem exists_etaWave_bound :
    ∃ C₀ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      τ ≤ ρ ∨ (τ ≤ 1 / 4 ∧ ρ ≤ 1 / 4) →
        |etaWave τ ρ| ≤ C₀ ∧ |etaWave_t τ ρ| ≤ C₀ ∧ |etaWave_r τ ρ| ≤ C₀ := by
  obtain ⟨⟨C₁, hC₁_pos, hC₁⟩, ⟨C₂, hC₂_pos, hC₂⟩, _⟩ := exists_chiWave_bounds
  refine ⟨max 1 (4 * C₁ + 4 * C₂ + 16 * C₁),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun τ _ ρ hρ hreg ↦ ?_⟩
  have hC₀ : 4 * C₁ + 4 * C₂ + 16 * C₁ ≤ max 1 (4 * C₁ + 4 * C₂ + 16 * C₁) := le_max_right _ _
  have hsqrt_lb : ∀ u : ℝ, 3 / 4 ≤ τ + ρ + u ^ 2 → 1 / 2 ≤ Real.sqrt (2 * ρ + u ^ 2) := by
    intro u hu
    have h2 : (1 / 4 : ℝ) ≤ 2 * ρ + u ^ 2 := by rcases hreg with htr | ⟨ht, hr⟩ <;> linarith [hρ.1]
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * ρ + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hS_pos : ∀ u, 0 < Real.sqrt (2 * ρ + u ^ 2) := fun u ↦ sqrt_two_mul_add_sq_pos hρ.1
  have hbd_div : ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C → (∀ s, |g s| ≤ C) → (∀ s ≤ 3 / 4, g s = 0) →
      ∀ k : ℕ, k > 0 → ∀ u,
        |g (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ k| ≤ 2 ^ k * C := by
    intro g C hC hg hg0 k hk u
    by_cases hu : 3 / 4 ≤ τ + ρ + u ^ 2
    · rw [abs_div, abs_of_pos (pow_pos (hS_pos u) k)]
      calc |g (τ + ρ + u ^ 2)| / (Real.sqrt (2 * ρ + u ^ 2)) ^ k
          ≤ C / (1 / 2) ^ k :=
            div_le_div₀ hC (hg _) (pow_pos (by norm_num) k)
              (pow_le_pow_left₀ (by norm_num) (hsqrt_lb u hu) k)
        _ = 2 ^ k * C := by rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
    · rw [hg0 _ (le_of_not_ge hu), zero_div, abs_zero]; positivity
  have hint_const : ∀ (g : ℝ → ℝ) (B : ℝ), (∀ u, |g u| ≤ B) →
      |2 * ∫ u in (0 : ℝ)..1, g u| ≤ 2 * B := by
    intro g B hB
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := (0 : ℝ)) (b := 1)
      (C := B) (fun u _ ↦ by simpa [Real.norm_eq_abs] using hB u)
  have hb1 := hbd_div chiWave C₁ hC₁_pos.le hC₁ (fun _ h ↦ chiWave_eq_zero_of_le h) 1 Nat.one_pos
  have hb2 := hbd_div (deriv chiWave) C₂ hC₂_pos.le hC₂
    (fun _ h ↦ deriv_chiWave_eq_zero_of_le h) 1 Nat.one_pos
  have hb3 := hbd_div chiWave C₁ hC₁_pos.le hC₁
    (fun _ h ↦ chiWave_eq_zero_of_le h) 3 (by decide)
  simp only [pow_one] at hb1 hb2
  refine ⟨?_, ?_, ?_⟩
  · rw [etaWave]
    exact (hint_const _ (2 * C₁) hb1).trans (by linarith)
  · rw [etaWave_t]
    exact (hint_const _ (2 * C₂) hb2).trans (by linarith)
  · rw [etaWave_r]
    exact (hint_const _ (2 * C₂ + 2 ^ 3 * C₁)
      fun u ↦ (abs_sub _ _).trans (add_le_add (hb2 u) (hb3 u))).trans (by linarith)

/-! ### Continuity on `ℝ × (0, ∞)` and on `{0} × [0, 1]` -/

private lemma continuousOn_eta_helper (g : ℝ → ℝ → ℝ)
    (hg : ∀ δ > 0, Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      g (p.1.1 + p.1.2 + p.2 ^ 2) (Real.sqrt (2 * max p.1.2 δ + p.2 ^ 2)))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ 2 * ∫ u in (0 : ℝ)..1,
      g (p.1 + p.2 + u ^ 2) (Real.sqrt (2 * p.2 + u ^ 2))) ((univ : Set ℝ) ×ˢ Ioi 0) := by
  intro p₀ hp₀
  let δ := p₀.2 / 2
  have hcont : Continuous (fun p : ℝ × ℝ ↦ 2 * ∫ u in (0 : ℝ)..1,
      g (p.1 + p.2 + u ^ 2) (Real.sqrt (2 * max p.2 δ + u ^ 2))) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hg δ (half_pos hp₀.2)) 0 1)
  have hnhds : (univ : Set ℝ) ×ˢ Ioi δ ∈ 𝓝 p₀ :=
    (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, half_lt_self hp₀.2⟩
  have hev : (fun p : ℝ × ℝ ↦ 2 * ∫ u in (0 : ℝ)..1,
        g (p.1 + p.2 + u ^ 2) (Real.sqrt (2 * p.2 + u ^ 2))) =ᶠ[𝓝 p₀]
      (fun p : ℝ × ℝ ↦ 2 * ∫ u in (0 : ℝ)..1,
        g (p.1 + p.2 + u ^ 2) (Real.sqrt (2 * max p.2 δ + u ^ 2))) := by
    refine Filter.Eventually.mono hnhds fun p hp ↦ congr_arg (2 * ·)
      (intervalIntegral.integral_congr fun u _ ↦ by rw [max_eq_left (le_of_lt hp.2)])
  exact (hcont.continuousAt.congr hev.symm).continuousWithinAt

private lemma sqrt_max_ne_zero {δ : ℝ} (hδ : 0 < δ) (p : (ℝ × ℝ) × ℝ) :
    Real.sqrt (2 * max p.1.2 δ + p.2 ^ 2) ≠ 0 :=
  (Real.sqrt_pos.mpr (by linarith [le_max_right p.1.2 δ, sq_nonneg p.2])).ne'

lemma continuousOn_etaWave :
    ContinuousOn (Function.uncurry etaWave) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  continuousOn_eta_helper (fun x s ↦ chiWave x / s) fun _ hδ ↦
    (continuous_chiWave.comp (by fun_prop)).div (Continuous.sqrt (by fun_prop))
      (sqrt_max_ne_zero hδ)

lemma continuousOn_etaWave_t :
    ContinuousOn (Function.uncurry etaWave_t) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  continuousOn_eta_helper (fun x s ↦ deriv chiWave x / s) fun _ hδ ↦
    (continuous_deriv_chiWave.comp (by fun_prop)).div (Continuous.sqrt (by fun_prop))
      (sqrt_max_ne_zero hδ)

lemma continuousOn_etaWave_r :
    ContinuousOn (Function.uncurry etaWave_r) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  continuousOn_eta_helper (fun x s ↦ deriv chiWave x / s - chiWave x / s ^ 3) fun _ hδ ↦
    ((continuous_deriv_chiWave.comp (by fun_prop)).div (Continuous.sqrt (by fun_prop))
      (sqrt_max_ne_zero hδ)).sub
      ((continuous_chiWave.comp (by fun_prop)).div ((Continuous.sqrt (by fun_prop)).pow 3)
        (fun p ↦ pow_ne_zero 3 (sqrt_max_ne_zero hδ p)))

lemma continuousOn_etaWave_tt :
    ContinuousOn (Function.uncurry etaWave_tt) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  continuousOn_eta_helper (fun x s ↦ deriv (deriv chiWave) x / s) fun _ hδ ↦
    (continuous_deriv_deriv_chiWave.comp (by fun_prop)).div (Continuous.sqrt (by fun_prop))
      (sqrt_max_ne_zero hδ)

lemma continuousOn_etaWave_rr :
    ContinuousOn (Function.uncurry etaWave_rr) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  continuousOn_eta_helper
    (fun x s ↦ deriv (deriv chiWave) x / s - 2 * deriv chiWave x / s ^ 3 + 3 * chiWave x / s ^ 5)
    fun _ hδ ↦
    (((continuous_deriv_deriv_chiWave.comp (by fun_prop)).div (Continuous.sqrt (by fun_prop))
      (sqrt_max_ne_zero hδ)).sub
      ((continuous_const.mul (continuous_deriv_chiWave.comp (by fun_prop))).div
        ((Continuous.sqrt (by fun_prop)).pow 3)
        (fun p ↦ pow_ne_zero 3 (sqrt_max_ne_zero hδ p)))).add
      ((continuous_const.mul (continuous_chiWave.comp (by fun_prop))).div
        ((Continuous.sqrt (by fun_prop)).pow 5)
        (fun p ↦ pow_ne_zero 5 (sqrt_max_ne_zero hδ p)))

private lemma continuousOn_eta_zero_helper {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ s ≤ 3 / 4, g s = 0) :
    ContinuousOn (fun ρ ↦ 2 * ∫ u in (0 : ℝ)..1, g (ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2))
      (Icc 0 1) := by
  let h : ℝ → ℝ → ℝ := fun ρ u ↦ g (ρ + u ^ 2) / Real.sqrt (max (2 * ρ + u ^ 2) (1 / 2))
  have hh : Continuous (Function.uncurry h) :=
    (hg.comp (by fun_prop)).div
      (Continuous.sqrt ((by fun_prop : Continuous (fun p : ℝ × ℝ ↦ 2 * p.1 + p.2 ^ 2)).max
        continuous_const)) fun p ↦
          (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).ne'
  have hcont : Continuous (fun ρ ↦ 2 * ∫ u in (0 : ℝ)..1, h ρ u) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hh 0 1)
  refine hcont.continuousOn.congr fun ρ hρ ↦ congr_arg (2 * ·)
    (intervalIntegral.integral_congr fun u _ ↦ ?_)
  by_cases hu : 3 / 4 ≤ ρ + u ^ 2
  · simp only [h, max_eq_left (by linarith [hρ.1] : 1 / 2 ≤ 2 * ρ + u ^ 2)]
  · simp only [h, hg0 _ (le_of_not_ge hu), zero_div]

lemma continuousOn_etaWave_zero : ContinuousOn (fun ρ ↦ etaWave 0 ρ) (Icc 0 1) := by
  simpa [etaWave] using continuousOn_eta_zero_helper continuous_chiWave
    (fun _ h ↦ chiWave_eq_zero_of_le h)

lemma continuousOn_etaWave_t_zero : ContinuousOn (fun ρ ↦ etaWave_t 0 ρ) (Icc 0 1) := by
  simpa [etaWave_t] using continuousOn_eta_zero_helper continuous_deriv_chiWave
    (fun _ h ↦ deriv_chiWave_eq_zero_of_le h)

private lemma continuousOn_etaWave_line {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun τ ↦ etaWave τ δ) (Icc 0 1) :=
  continuousOn_etaWave.comp (f := fun τ : ℝ ↦ (τ, δ))
    (continuousOn_id.prodMk (continuousOn_const (c := δ))) fun _ _ ↦ ⟨trivial, hδ⟩

private lemma continuousOn_etaWave_r_line {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun τ ↦ etaWave_r τ δ) (Icc 0 1) :=
  continuousOn_etaWave_r.comp (f := fun τ : ℝ ↦ (τ, δ))
    (continuousOn_id.prodMk (continuousOn_const (c := δ))) fun _ _ ↦ ⟨trivial, hδ⟩

/-! ### Origin flux limit `-(ρ * etaWave_r τ ρ) → chiWave τ` -/

private lemma integral_inv_sqrt_two_mul_add_sq_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ u in (0 : ℝ)..1, (2 * ρ) / Real.sqrt (2 * ρ + u ^ 2) ≤
      Real.sqrt 2 * ρ - ρ * Real.log ρ := by
  let s := Real.sqrt ρ
  have hs0 : 0 < s := Real.sqrt_pos.mpr hρ
  have hs1 : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  have hf_cont : Continuous (fun u : ℝ ↦ (2 * ρ) / Real.sqrt (2 * ρ + u ^ 2)) :=
    continuous_const.div (Continuous.sqrt (by fun_prop))
      (fun u ↦ sqrt_two_mul_add_sq_ne_zero hρ)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable 0 s) (hf_cont.intervalIntegrable s 1)).symm
  have hleft : ∫ u in (0 : ℝ)..s, (2 * ρ) / Real.sqrt (2 * ρ + u ^ 2) ≤ Real.sqrt 2 * ρ := by
    calc ∫ u in (0 : ℝ)..s, (2 * ρ) / Real.sqrt (2 * ρ + u ^ 2)
        ≤ ∫ _ in (0 : ℝ)..s, Real.sqrt (2 * ρ) := by
          refine intervalIntegral.integral_mono_on hs0.le (hf_cont.intervalIntegrable 0 s)
            (continuous_const.intervalIntegrable 0 s) fun u _ ↦ ?_
          have hS : Real.sqrt (2 * ρ) ≤ Real.sqrt (2 * ρ + u ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg u))
          calc (2 * ρ) / Real.sqrt (2 * ρ + u ^ 2)
              ≤ (2 * ρ) / Real.sqrt (2 * ρ) :=
                div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hS
            _ = Real.sqrt (2 * ρ) := by
                rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', Real.mul_self_sqrt]
                positivity
      _ = Real.sqrt (2 * ρ) * s := by simp [s]; ring
      _ = Real.sqrt 2 * ρ := by
          rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt hρ.le]
  have hright : ∫ u in s..1, (2 * ρ) / Real.sqrt (2 * ρ + u ^ 2) ≤ -(ρ * Real.log ρ) := by
    have hinv_cont : ContinuousOn (fun u : ℝ ↦ (2 * ρ) * u⁻¹) (uIcc s 1) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun u hu ↦ ?_)
      rw [uIcc_of_le hs1.le] at hu; exact (lt_of_lt_of_le hs0 hu.1).ne'
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hs1.le
      (hf_cont.intervalIntegrable s 1) hinv_cont.intervalIntegrable fun u hu ↦ ?_
    · have hlog : ∫ u in s..1, (2 * ρ) * u⁻¹ = 2 * ρ * (-Real.log s) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs0 zero_lt_one,
          one_div, Real.log_inv]
      rw [hlog, Real.log_sqrt hρ.le] at h1; linarith
    · have hu0 : 0 < u := lt_of_lt_of_le hs0 hu.1
      have hS : u ≤ Real.sqrt (2 * ρ + u ^ 2) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu0.le).symm
          _ ≤ Real.sqrt (2 * ρ + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by positivity) hu0 hS
  linarith [hsplit, hleft, hright]

private lemma abs_integral_two_mul_rho_div_sqrt_le {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ s, |g s| ≤ C) {τ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    |∫ u in (0 : ℝ)..1, (2 * ρ) * g (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)| ≤
      C * (Real.sqrt 2 * ρ - ρ * Real.log ρ) := by
  have hS_ne : ∀ u, Real.sqrt (2 * ρ + u ^ 2) ≠ 0 := fun u ↦ sqrt_two_mul_add_sq_ne_zero hρ
  have hcont1 : Continuous
      (fun u : ℝ ↦ (2 * ρ) * g (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)) :=
    (continuous_const.mul (hg.comp (by fun_prop))).div (Continuous.sqrt (by fun_prop)) hS_ne
  have hcont2 : Continuous (fun u : ℝ ↦ C * ((2 * ρ) / Real.sqrt (2 * ρ + u ^ 2))) :=
    continuous_const.mul (continuous_const.div (Continuous.sqrt (by fun_prop)) hS_ne)
  calc |∫ u in (0 : ℝ)..1, (2 * ρ) * g (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)|
      ≤ ∫ u in (0 : ℝ)..1, |(2 * ρ) * g (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, C * ((2 * ρ) / Real.sqrt (2 * ρ + u ^ 2)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont1.abs.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1) fun u _ ↦ ?_
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ),
          abs_of_pos (sqrt_two_mul_add_sq_pos hρ)]
        calc (2 * ρ) * |g (τ + ρ + u ^ 2)| / Real.sqrt (2 * ρ + u ^ 2)
            ≤ (2 * ρ) * C / Real.sqrt (2 * ρ + u ^ 2) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hC _) (by positivity))
                (sqrt_two_mul_add_sq_pos hρ).le
          _ = C * ((2 * ρ) / Real.sqrt (2 * ρ + u ^ 2)) := by ring
    _ = C * ∫ u in (0 : ℝ)..1, (2 * ρ) / Real.sqrt (2 * ρ + u ^ 2) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ C * (Real.sqrt 2 * ρ - ρ * Real.log ρ) :=
        mul_le_mul_of_nonneg_left (integral_inv_sqrt_two_mul_add_sq_le hρ hρ1)
          (le_trans (abs_nonneg _) (hC 0))

private lemma tendsto_sqrt_two_mul_sub_mul_log :
    Tendsto (fun ρ : ℝ ↦ Real.sqrt 2 * ρ - ρ * Real.log ρ) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun ρ : ℝ ↦ Real.sqrt 2 * ρ - ρ * Real.log ρ) :=
    (continuous_const.mul continuous_id).sub Real.continuous_mul_log
  exact (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto :
    Tendsto (fun ρ : ℝ ↦ Real.sqrt 2 * ρ - ρ * Real.log ρ) (𝓝 0) (𝓝 0)).mono_left
    nhdsWithin_le_nhds

private lemma integral_Ioi_inv_cube_sqrt_one_add_sq :
    IntegrableOn (fun v : ℝ ↦ 1 / (Real.sqrt (1 + v ^ 2)) ^ 3) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), 1 / (Real.sqrt (1 + v ^ 2)) ^ 3 = 1 := by
  let G : ℝ → ℝ := fun v ↦ v / Real.sqrt (1 + v ^ 2)
  have hG_deriv : ∀ v : ℝ, HasDerivAt G (1 / (Real.sqrt (1 + v ^ 2)) ^ 3) v := fun v ↦ by
    have hpos : 0 < 1 + v ^ 2 := by positivity
    have hS_ne : Real.sqrt (1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have harg : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_fun_pow (hasDerivAt_id' v) 2).const_add 1
    have hS : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (v / Real.sqrt (1 + v ^ 2)) v := by
      refine ((Real.hasDerivAt_sqrt hpos.ne').comp v harg).congr_deriv ?_
      field_simp [hS_ne]
    refine (hasDerivAt_fun_div (hasDerivAt_id' v) hS hS_ne).congr_deriv ?_
    have hsq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hS_ne]; rw [hsq]; ring
  have hG_lim : Tendsto G atTop (𝓝 1) := by
    have hinv : Tendsto (fun v : ℝ ↦ v⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hlim : Tendsto (fun v : ℝ ↦ Real.sqrt (v⁻¹ ^ 2 + 1)) atTop (𝓝 1) :=
      (by simpa using (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto :
        Tendsto Real.sqrt (𝓝 1) (𝓝 1)).comp (by simpa using (hinv.pow 2).add_const 1)
    have h1 : Tendsto (fun v : ℝ ↦ 1 / Real.sqrt (v⁻¹ ^ 2 + 1)) atTop (𝓝 1) := by
      convert (hlim.inv₀ (by norm_num : (1 : ℝ) ≠ 0)) using 1 <;> simp [one_div]
    refine h1.congr' (Filter.Eventually.mono (Ioi_mem_atTop 0) fun v hv ↦ ?_)
    have hv0 : 0 < v := hv
    have hsq : Real.sqrt (1 + v ^ 2) = v * Real.sqrt (v⁻¹ ^ 2 + 1) := by
      calc Real.sqrt (1 + v ^ 2) = Real.sqrt (v ^ 2 * (v⁻¹ ^ 2 + 1)) := by
            congr 1; field_simp [hv0.ne']
        _ = Real.sqrt (v ^ 2) * Real.sqrt (v⁻¹ ^ 2 + 1) := Real.sqrt_mul (sq_nonneg v) _
        _ = v * Real.sqrt (v⁻¹ ^ 2 + 1) := by rw [Real.sqrt_sq hv0.le]
    dsimp only [G]; rw [hsq]; field_simp [hv0.ne']
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (fun v _ ↦ hG_deriv v) (fun v _ ↦ by positivity) hG_lim
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun v _ ↦ hG_deriv v) hint hG_lim
  rw [show G 0 = 0 by simp [G], sub_zero] at heq
  exact ⟨hint, heq⟩

private lemma etaWave_r_mul_eq {τ ρ : ℝ} (hρ : 0 < ρ) :
    -(ρ * etaWave_r τ ρ) =
      -(∫ u in (0 : ℝ)..1, (2 * ρ) * deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)) +
        ∫ v in (0 : ℝ)..(1 / Real.sqrt (2 * ρ)),
          chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3 := by
  have hS : ∀ u, Real.sqrt (2 * ρ + u ^ 2) ≠ 0 := fun u ↦ sqrt_two_mul_add_sq_ne_zero hρ
  have h1_int : IntervalIntegrable
      (fun u ↦ deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)) volume 0 1 :=
    ((continuous_deriv_chiWave.comp (by fun_prop)).div
      (Continuous.sqrt (by fun_prop)) hS).intervalIntegrable 0 1
  have h2_int : IntervalIntegrable
      (fun u ↦ chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3) volume 0 1 :=
    ((continuous_chiWave.comp (by fun_prop)).div ((Continuous.sqrt (by fun_prop)).pow 3)
      (fun u ↦ pow_ne_zero 3 (hS u))).intervalIntegrable 0 1
  rw [etaWave_r, intervalIntegral.integral_sub h1_int h2_int]
  let a := Real.sqrt (2 * ρ)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2 * ρ := Real.sq_sqrt (by positivity)
  have hsub : 2 * ρ * ∫ u in (0 : ℝ)..1,
      chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3 =
      ∫ v in (0 : ℝ)..(1 / a),
        chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3 := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / a)
      (f := fun u ↦ chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3) ha.ne'
    rw [mul_zero, mul_one_div_cancel ha.ne'] at hcomp
    have hcomp' : ∫ u in (0 : ℝ)..1,
        chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3 =
        a * ∫ v in (0 : ℝ)..(1 / a),
          chiWave (τ + ρ + (a * v) ^ 2) / (Real.sqrt (2 * ρ + (a * v) ^ 2)) ^ 3 := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [hcomp', ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hsq : Real.sqrt (2 * ρ + (a * v) ^ 2) = a * Real.sqrt (1 + v ^ 2) := by
      calc Real.sqrt (2 * ρ + (a * v) ^ 2) = Real.sqrt (a ^ 2 * (1 + v ^ 2)) := by
            congr 1; rw [mul_pow, ha2]; ring
        _ = Real.sqrt (a ^ 2) * Real.sqrt (1 + v ^ 2) := Real.sqrt_mul (sq_nonneg a) _
        _ = a * Real.sqrt (1 + v ^ 2) := by rw [Real.sqrt_sq ha.le]
    have h1v : Real.sqrt (1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsq, show (a * v) ^ 2 = 2 * ρ * v ^ 2 by rw [mul_pow, ha2], mul_pow, ← ha2]
    field_simp [ha.ne', h1v]
  have hfirst : (2 * ρ) *
      ∫ u in (0 : ℝ)..1, deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) =
      ∫ u in (0 : ℝ)..1, (2 * ρ) * deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  calc -(ρ * (2 * ((∫ u in (0 : ℝ)..1,
          deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)) -
        ∫ u in (0 : ℝ)..1, chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3)))
      = -((2 * ρ) * ∫ u in (0 : ℝ)..1,
          deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)) +
          (2 * ρ) * ∫ u in (0 : ℝ)..1,
            chiWave (τ + ρ + u ^ 2) / (Real.sqrt (2 * ρ + u ^ 2)) ^ 3 := by ring
    _ = _ := by rw [hfirst, hsub]

/-- Uniform bound on `|ρ * etaWave_r τ ρ|` for `τ ∈ [0, 1]` and `ρ ∈ (0, 1/4)`. -/
theorem exists_mul_etaWave_r_bound :
    ∃ M : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) (1 / 4), |ρ * etaWave_r τ ρ| ≤ M := by
  obtain ⟨⟨C₁, hC₁_pos, hC₁⟩, ⟨C₂, hC₂_pos, hC₂⟩, _⟩ := exists_chiWave_bounds
  have hlog_cont : ContinuousOn (fun ρ : ℝ ↦ Real.sqrt 2 * ρ - ρ * Real.log ρ) (Icc 0 (1 / 4)) :=
    ((continuous_const.mul continuous_id).sub Real.continuous_mul_log).continuousOn
  obtain ⟨Mlog, hMlog⟩ := isCompact_Icc.bddAbove_image hlog_cont
  let M_log := max Mlog 0
  refine ⟨C₂ * M_log + C₁, fun τ _ ρ hρ ↦ ?_⟩
  rw [← abs_neg, etaWave_r_mul_eq hρ.1]
  have h1 : |-(∫ u in (0 : ℝ)..1,
      (2 * ρ) * deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2))| ≤ C₂ * M_log := by
    rw [abs_neg]
    refine (abs_integral_two_mul_rho_div_sqrt_le continuous_deriv_chiWave hC₂ hρ.1
      (lt_trans hρ.2 (by norm_num))).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((hMlog (mem_image_of_mem _ ⟨hρ.1.le, hρ.2.le⟩)).trans (le_max_left _ _)) hC₂_pos.le
  have h2 : |∫ v in (0 : ℝ)..(1 / Real.sqrt (2 * ρ)),
      chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3| ≤ C₁ := by
    let b := 1 / Real.sqrt (2 * ρ)
    have hb : 0 ≤ b := by positivity
    have hcont1 : Continuous
        (fun v : ℝ ↦ chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3) :=
      (continuous_chiWave.comp (by fun_prop)).div ((Continuous.sqrt (by fun_prop)).pow 3)
        (fun v ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')
    have hcont2 : Continuous (fun v : ℝ ↦ C₁ * (1 / (Real.sqrt (1 + v ^ 2)) ^ 3)) :=
      continuous_const.mul (continuous_const.div ((Continuous.sqrt (by fun_prop)).pow 3)
        (fun v ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'))
    have hIoi := integral_Ioi_inv_cube_sqrt_one_add_sq
    have hle_Ioi : ∫ v in (0 : ℝ)..b, 1 / (Real.sqrt (1 + v ^ 2)) ^ 3 ≤
        ∫ v in Ioi (0 : ℝ), 1 / (Real.sqrt (1 + v ^ 2)) ^ 3 := by
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_mono_set hIoi.1 (Filter.Eventually.of_forall fun v ↦ by positivity)
        Ioc_subset_Ioi_self.eventuallySubset
    calc |∫ v in (0 : ℝ)..b,
          chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3|
        ≤ ∫ v in (0 : ℝ)..b, |chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3| :=
          intervalIntegral.abs_integral_le_integral_abs hb
      _ ≤ ∫ v in (0 : ℝ)..b, C₁ * (1 / (Real.sqrt (1 + v ^ 2)) ^ 3) := by
          refine intervalIntegral.integral_mono_on hb
            (hcont1.abs.intervalIntegrable 0 b) (hcont2.intervalIntegrable 0 b) fun v _ ↦ ?_
          rw [abs_div, abs_of_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)]
          simpa only [mul_one_div] using
            div_le_div_of_nonneg_right (hC₁ _) (pow_nonneg (Real.sqrt_nonneg _) 3)
      _ = C₁ * ∫ v in (0 : ℝ)..b, 1 / (Real.sqrt (1 + v ^ 2)) ^ 3 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (hle_Ioi.trans hIoi.2.le) hC₁_pos.le
      _ = C₁ := mul_one C₁
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Origin flux limit `-(ρ * etaWave_r τ ρ) → chiWave τ` as `ρ → 0⁺`. -/
theorem tendsto_neg_mul_etaWave_r (τ : ℝ) :
    Tendsto (fun ρ ↦ -(ρ * etaWave_r τ ρ)) (𝓝[>] 0) (𝓝 (chiWave τ)) := by
  obtain ⟨⟨C₁, hC₁_pos, hC₁⟩, ⟨C₂, hC₂_pos, hC₂⟩, _⟩ := exists_chiWave_bounds
  have h1 : Tendsto (fun ρ ↦
      -(∫ u in (0 : ℝ)..1, (2 * ρ) * deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ‖-(∫ u in (0 : ℝ)..1,
          (2 * ρ) * deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2))‖ ≤
        C₂ * (Real.sqrt 2 * ρ - ρ * Real.log ρ) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
      rw [Real.norm_eq_abs, abs_neg]
      exact abs_integral_two_mul_rho_div_sqrt_le continuous_deriv_chiWave hC₂ hρ.1 hρ.2
    have hlim0 : Tendsto (fun ρ : ℝ ↦ C₂ * (Real.sqrt 2 * ρ - ρ * Real.log ρ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sqrt_two_mul_sub_mul_log.const_mul C₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  have h2 : Tendsto (fun ρ ↦
      ∫ v in (0 : ℝ)..(1 / Real.sqrt (2 * ρ)),
        chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3)
      (𝓝[>] 0) (𝓝 (chiWave τ)) := by
    let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let F : ℝ → ℝ → ℝ := fun ρ v ↦
      indicator (Iic (1 / Real.sqrt (2 * ρ)))
        (fun w ↦ chiWave (τ + ρ + 2 * ρ * w ^ 2) / (Real.sqrt (1 + w ^ 2)) ^ 3) v
    let f : ℝ → ℝ := fun v ↦ chiWave τ / (Real.sqrt (1 + v ^ 2)) ^ 3
    let bound : ℝ → ℝ := fun v ↦ C₁ * (1 / (Real.sqrt (1 + v ^ 2)) ^ 3)
    have hIoi := integral_Ioi_inv_cube_sqrt_one_add_sq
    have hF_meas : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ρ) μ := by
      refine Filter.Eventually.of_forall fun ρ ↦ ?_
      have hc : Continuous
          (fun w : ℝ ↦ chiWave (τ + ρ + 2 * ρ * w ^ 2) / (Real.sqrt (1 + w ^ 2)) ^ 3) :=
        (continuous_chiWave.comp (by fun_prop)).div ((Continuous.sqrt (by fun_prop)).pow 3)
          (fun w ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')
      exact (hc.measurable.indicator measurableSet_Iic).aestronglyMeasurable
    have h_bound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂μ, ‖F ρ v‖ ≤ bound v := by
      refine Filter.Eventually.of_forall fun ρ ↦ Filter.Eventually.of_forall fun v ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hv : v ∈ Iic (1 / Real.sqrt (2 * ρ))
      · simp only [F, indicator_of_mem hv, bound, abs_div, mul_one_div]
        rw [abs_of_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)]
        exact div_le_div_of_nonneg_right (hC₁ _) (pow_nonneg (Real.sqrt_nonneg _) 3)
      · simp only [F, indicator_of_notMem hv, abs_zero, bound]; positivity
    have h_lim : ∀ᵐ v ∂μ, Tendsto (fun ρ ↦ F ρ v) (𝓝[>] 0) (𝓝 (f v)) := by
      refine Filter.Eventually.of_forall fun v ↦ ?_
      have hb_top : Tendsto (fun ρ : ℝ ↦ 1 / Real.sqrt (2 * ρ)) (𝓝[>] 0) atTop := by
        have hsqrt0 : Tendsto (fun ρ : ℝ ↦ Real.sqrt (2 * ρ)) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Continuous (fun ρ : ℝ ↦ Real.sqrt (2 * ρ)) := by fun_prop
            exact (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto :
              Tendsto (fun ρ : ℝ ↦ Real.sqrt (2 * ρ)) (𝓝 0) (𝓝 0)).mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ρ hρ
            exact Real.sqrt_pos.mpr (mul_pos (by norm_num) hρ)
        exact tendsto_inv_nhdsGT_zero.comp hsqrt0 |>.congr (fun ρ ↦ by simp [one_div])
      have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
          F ρ v = chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3 := by
        filter_upwards [hb_top (Ici_mem_atTop v)] with ρ hρ
        exact indicator_of_mem (show v ∈ Iic (1 / Real.sqrt (2 * ρ)) from hρ) _
      have hval : Tendsto
          (fun ρ ↦ chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3)
          (𝓝[>] 0) (𝓝 (f v)) := by
        have harg : Tendsto (fun ρ : ℝ ↦ τ + ρ + 2 * ρ * v ^ 2) (𝓝 0) (𝓝 τ) := by
          have hc : Continuous (fun ρ : ℝ ↦ τ + ρ + 2 * ρ * v ^ 2) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
        exact ((continuous_chiWave.continuousAt.tendsto.comp harg).div_const _).mono_left
          nhdsWithin_le_nhds
      exact hval.congr' (hev.mono fun _ h ↦ h.symm)
    have hdct := tendsto_integral_filter_of_dominated_convergence
      bound hF_meas h_bound (hIoi.1.const_mul C₁) h_lim
    have heq_f : ∫ v, f v ∂μ = chiWave τ := by
      have : ∫ v, f v ∂μ = chiWave τ * ∫ v in Ioi (0 : ℝ), 1 / (Real.sqrt (1 + v ^ 2)) ^ 3 := by
        simp only [f, ← MeasureTheory.integral_const_mul]; congr 1; ext v; ring
      rw [this, hIoi.2, mul_one]
    rw [heq_f] at hdct
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 1 / Real.sqrt (2 * ρ))]
    change ∫ v in Ioi (0 : ℝ), F ρ v =
      ∫ v in Ioc 0 (1 / Real.sqrt (2 * ρ)),
        chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have hsum : Tendsto (fun ρ ↦
      -(∫ u in (0 : ℝ)..1, (2 * ρ) * deriv chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2)) +
        ∫ v in (0 : ℝ)..(1 / Real.sqrt (2 * ρ)),
          chiWave (τ + ρ + 2 * ρ * v ^ 2) / (Real.sqrt (1 + v ^ 2)) ^ 3)
      (𝓝[>] 0) (𝓝 (0 + chiWave τ)) := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (etaWave_r_mul_eq hρ).symm

/-! ### Green's identity and exact linear pairings -/

private lemma etaWave_mul_tendsto_zero :
    (∃ M : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) (1 / 4), |ρ * etaWave τ ρ| ≤ M) ∧
      ∀ τ : ℝ, Tendsto (fun ρ ↦ ρ * etaWave τ ρ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨⟨C₁, hC₁_pos, hC₁⟩, _, _⟩ := exists_chiWave_bounds
  have hlog_cont : ContinuousOn (fun ρ : ℝ ↦ Real.sqrt 2 * ρ - ρ * Real.log ρ) (Icc 0 (1 / 4)) :=
    ((continuous_const.mul continuous_id).sub Real.continuous_mul_log).continuousOn
  obtain ⟨Mlog, hMlog⟩ := isCompact_Icc.bddAbove_image hlog_cont
  have hbound_of : ∀ (τ ρ : ℝ), 0 < ρ → ρ < 1 →
      |ρ * etaWave τ ρ| ≤ C₁ * (Real.sqrt 2 * ρ - ρ * Real.log ρ) := by
    intro τ ρ hρ hρ1
    have heq : ρ * etaWave τ ρ =
        ∫ u in (0 : ℝ)..1, (2 * ρ) * chiWave (τ + ρ + u ^ 2) / Real.sqrt (2 * ρ + u ^ 2) := by
      rw [etaWave, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [heq]
    exact abs_integral_two_mul_rho_div_sqrt_le continuous_chiWave hC₁ hρ hρ1
  refine ⟨⟨C₁ * max Mlog 0, fun τ _ ρ hρ ↦ ?_⟩, fun τ ↦ ?_⟩
  · refine (hbound_of τ ρ hρ.1 (lt_trans hρ.2 (by norm_num))).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((hMlog (mem_image_of_mem _ ⟨hρ.1.le, hρ.2.le⟩)).trans (le_max_left _ _)) hC₁_pos.le
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun ρ : ℝ ↦ C₁ * (Real.sqrt 2 * ρ - ρ * Real.log ρ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sqrt_two_mul_sub_mul_log.const_mul C₁
    have hbound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ‖ρ * etaWave τ ρ‖ ≤ C₁ * (Real.sqrt 2 * ρ - ρ * Real.log ρ) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
      rw [Real.norm_eq_abs]; exact hbound_of τ ρ hρ.1 hρ.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

private lemma green_identity_limit {p pt ptt pr prr : ℝ → ℝ → ℝ}
    (hp_cont : Continuous (Function.uncurry p)) (hpt_cont : Continuous (Function.uncurry pt))
    (hpr_cont : Continuous (Function.uncurry pr)) (hptt_cont : Continuous (Function.uncurry ptt))
    (hprr_cont : Continuous (Function.uncurry prr))
    (hpt : ∀ τ ρ, HasDerivAt (fun s ↦ p s ρ) (pt τ ρ) τ)
    (hptt : ∀ τ ρ, HasDerivAt (fun s ↦ pt s ρ) (ptt τ ρ) τ)
    (hpr : ∀ τ ρ, HasDerivAt (fun y ↦ p τ y) (pr τ ρ) ρ)
    (hprr : ∀ τ ρ, HasDerivAt (fun y ↦ pr τ y) (prr τ ρ) ρ)
    (hpde : ∀ τ ρ, ρ * ptt τ ρ - (pr τ ρ + ρ * prr τ ρ) = 0) :
    ∫ ρ in (0 : ℝ)..1, ρ * (p 0 ρ * etaWave_t 0 ρ - pt 0 ρ * etaWave 0 ρ) =
      -∫ τ in (0 : ℝ)..1, p τ 0 * chiWave τ := by
  let Ft : ℝ → ℝ → ℝ := fun τ ρ ↦ ρ * (p τ ρ * etaWave_t τ ρ - pt τ ρ * etaWave τ ρ)
  let Ft' : ℝ → ℝ → ℝ := fun τ ρ ↦ ρ * (p τ ρ * etaWave_tt τ ρ - ptt τ ρ * etaWave τ ρ)
  let Fr : ℝ → ℝ → ℝ := fun τ ρ ↦ ρ * (p τ ρ * etaWave_r τ ρ - pr τ ρ * etaWave τ ρ)
  let Fr' : ℝ → ℝ → ℝ := fun τ ρ ↦
    p τ ρ * (etaWave_r τ ρ + ρ * etaWave_rr τ ρ) - (pr τ ρ + ρ * prr τ ρ) * etaWave τ ρ
  have hFt'_eq_Fr' : ∀ τ ≥ 0, ∀ ρ > 0, Ft' τ ρ = Fr' τ ρ := fun τ hτ ρ hρ ↦ by
    dsimp only [Ft', Fr']; linear_combination p τ ρ * etaWave_pde hτ hρ - etaWave τ ρ * hpde τ ρ
  have hcont_t_on : ContinuousOn (Function.uncurry Ft') ((univ : Set ℝ) ×ˢ Ioi 0) :=
    continuousOn_snd.mul ((hp_cont.continuousOn.mul continuousOn_etaWave_tt).sub
      (hptt_cont.continuousOn.mul continuousOn_etaWave))
  have hcont_r_on : ContinuousOn (Function.uncurry Fr') ((univ : Set ℝ) ×ˢ Ioi 0) :=
    (hp_cont.continuousOn.mul
      (continuousOn_etaWave_r.add (continuousOn_snd.mul continuousOn_etaWave_rr))).sub
      ((hpr_cont.continuousOn.add (continuousOn_snd.mul hprr_cont.continuousOn)).mul
        continuousOn_etaWave)
  have hrect : ∀ δ ∈ Ioo (0 : ℝ) 1, ∫ ρ in δ..1, Ft 0 ρ = ∫ τ in (0 : ℝ)..1, Fr τ δ := by
    intro δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ ≤ 1 := hδ.2.le
    have hFt_int : ∀ ρ ∈ uIcc δ 1, ∫ τ in (0 : ℝ)..1, Ft' τ ρ = -Ft 0 ρ := by
      intro ρ hρ
      rw [uIcc_of_le hδ1] at hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hδ0 hρ.1
      have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ Ft s ρ) (Ft' τ ρ) τ := fun τ _ ↦ by
        convert (hasDerivAt_fun_sub (hasDerivAt_fun_mul (hpt τ ρ) (hasDerivAt_etaWave_tt τ hρ0))
          (hasDerivAt_fun_mul (hptt τ ρ) (hasDerivAt_etaWave_t τ hρ0))).const_mul ρ using 1
        dsimp only [Ft']; ring
      have hcont_line : ContinuousOn (fun τ ↦ Ft' τ ρ) (Icc 0 1) :=
        hcont_t_on.comp (f := fun τ : ℝ ↦ (τ, ρ))
          (continuousOn_id.prodMk (continuousOn_const (c := ρ))) (fun _ _ ↦ ⟨trivial, hρ0⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_line.intervalIntegrable_of_Icc zero_le_one)
      have h1_zero : Ft 1 ρ = 0 := by
        simp only [Ft, etaWave_eq_zero_of_ge (by linarith : 7 / 8 ≤ 1 + ρ),
          etaWave_t_eq_zero_of_ge (by linarith : 7 / 8 ≤ 1 + ρ), mul_zero, sub_self]
      rw [hftc, h1_zero, zero_sub]
    have hFr_int : ∀ τ ∈ uIcc (0 : ℝ) 1, ∫ ρ in δ..1, Fr' τ ρ = -Fr τ δ := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      have hd : ∀ ρ ∈ uIcc δ 1, HasDerivAt (fun y ↦ Fr τ y) (Fr' τ ρ) ρ := fun ρ hρ ↦ by
        rw [uIcc_of_le hδ1] at hρ
        have hρ0 : 0 < ρ := lt_of_lt_of_le hδ0 hρ.1
        have hinner : HasDerivAt (fun y ↦ p τ y * etaWave_r τ y - pr τ y * etaWave τ y)
            (p τ ρ * etaWave_rr τ ρ - prr τ ρ * etaWave τ ρ) ρ :=
          (hasDerivAt_fun_sub (hasDerivAt_fun_mul (hpr τ ρ) (hasDerivAt_etaWave_rr τ hρ0))
            (hasDerivAt_fun_mul (hprr τ ρ) (hasDerivAt_etaWave_r τ hρ0))).congr_deriv (by ring)
        refine ((hasDerivAt_id' ρ).mul hinner).congr_deriv ?_
        dsimp only [Fr']; ring
      have hcont_line : ContinuousOn (fun ρ ↦ Fr' τ ρ) (Icc δ 1) :=
        hcont_r_on.comp (f := fun ρ : ℝ ↦ (τ, ρ))
          ((continuousOn_const (c := τ)).prodMk continuousOn_id)
          (fun _ hρ ↦ ⟨trivial, lt_of_lt_of_le hδ0 hρ.1⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_line.intervalIntegrable_of_Icc hδ1)
      have h1_zero : Fr τ 1 = 0 := by
        simp only [Fr, etaWave_eq_zero_of_ge (by linarith [hτ.1] : 7 / 8 ≤ τ + 1),
          etaWave_r_eq_zero_of_ge (by linarith [hτ.1] : 7 / 8 ≤ τ + 1), mul_zero, sub_self]
      rw [hftc, h1_zero, zero_sub]
    have hprod_int : Integrable (Function.uncurry Ft')
        ((volume.restrict (uIoc 0 1)).prod (volume.restrict (uIoc δ 1))) := by
      have hsub : Icc (0 : ℝ) 1 ×ˢ Icc δ 1 ⊆ (univ : Set ℝ) ×ˢ Ioi 0 :=
        fun _ hx ↦ ⟨trivial, lt_of_lt_of_le hδ0 hx.2.1⟩
      have hint_cc : IntegrableOn (Function.uncurry Ft') (Icc (0 : ℝ) 1 ×ˢ Icc δ 1) :=
        (hcont_t_on.mono hsub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [Measure.prod_restrict]
      exact hint_cc.mono_set (Set.prod_mono
        (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
        (by rw [uIoc_of_le hδ1]; exact Ioc_subset_Icc_self))
    have hswap := intervalIntegral_integral_swap hprod_int
    simp_rw [uIoc_of_le hδ1, ← intervalIntegral.integral_of_le hδ1] at hswap
    have hLHS : ∫ ρ in δ..1, ∫ τ in (0 : ℝ)..1, Ft' τ ρ = -∫ ρ in δ..1, Ft 0 ρ := by
      rw [intervalIntegral.integral_congr fun ρ hρ ↦ hFt_int ρ hρ, intervalIntegral.integral_neg]
    have hRHS : ∫ τ in (0 : ℝ)..1, ∫ ρ in δ..1, Ft' τ ρ = -∫ τ in (0 : ℝ)..1, Fr τ δ := by
      have heq_in : ∀ τ ∈ uIcc (0 : ℝ) 1, ∫ ρ in δ..1, Ft' τ ρ = ∫ ρ in δ..1, Fr' τ ρ := by
        intro τ hτ; rw [uIcc_of_le zero_le_one] at hτ
        refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
        rw [uIcc_of_le hδ1] at hρ
        exact hFt'_eq_Fr' τ hτ.1 ρ (lt_of_lt_of_le hδ0 hρ.1)
      rw [intervalIntegral.integral_congr heq_in,
        intervalIntegral.integral_congr fun τ hτ ↦ hFr_int τ hτ, intervalIntegral.integral_neg]
    linarith [hswap, hLHS, hRHS]
  have hFt0_cont : ContinuousOn (Ft 0) (Icc 0 1) := continuousOn_id.mul
    (((hp_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      continuousOn_etaWave_t_zero).sub
      ((hpt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        continuousOn_etaWave_zero))
  have hLHS_lim : Tendsto (fun δ ↦ ∫ ρ in δ..1, Ft 0 ρ) (𝓝[>] 0)
      (𝓝 (∫ ρ in (0 : ℝ)..1, Ft 0 ρ)) := by
    let g : ℝ → ℝ := fun ρ ↦ Ft 0 (max 0 (min 1 ρ))
    have hg_cont : Continuous g := hFt0_cont.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id))
      fun ρ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hprim : Continuous (fun δ : ℝ ↦ (∫ ρ in (0 : ℝ)..1, g ρ) - ∫ ρ in (0 : ℝ)..δ, g ρ) :=
      continuous_const.sub (intervalIntegral.continuous_primitive
        (fun a b ↦ hg_cont.intervalIntegrable a b) 0)
    have hlim_g : Tendsto (fun δ : ℝ ↦ (∫ ρ in (0 : ℝ)..1, g ρ) - ∫ ρ in (0 : ℝ)..δ, g ρ)
        (𝓝[>] 0) (𝓝 (∫ ρ in (0 : ℝ)..1, Ft 0 ρ)) := by
      have h0 := (hprim.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hval : (∫ ρ in (0 : ℝ)..1, g ρ) - ∫ ρ in (0 : ℝ)..(0 : ℝ), g ρ =
          ∫ ρ in (0 : ℝ)..1, Ft 0 ρ := by
        simp only [intervalIntegral.integral_same, sub_zero]
        exact intervalIntegral.integral_congr fun ρ hρ ↦ by
          rw [uIcc_of_le zero_le_one] at hρ; simp [g, min_eq_right hρ.2, max_eq_right hρ.1]
      rwa [hval] at h0
    refine hlim_g.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
    have heq1 : ∫ ρ in δ..1, Ft 0 ρ = ∫ ρ in δ..1, g ρ :=
      intervalIntegral.integral_congr fun ρ hρ ↦ by
        rw [uIcc_of_le hδ.2.le] at hρ
        simp [g, min_eq_right hρ.2, max_eq_right (le_trans hδ.1.le hρ.1)]
    rw [heq1, ← intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 0 δ)]
  have hRHS_lim : Tendsto (fun δ ↦ ∫ τ in (0 : ℝ)..1, Fr τ δ) (𝓝[>] 0)
      (𝓝 (-∫ τ in (0 : ℝ)..1, p τ 0 * chiWave τ)) := by
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    obtain ⟨M_r, hM_r⟩ := exists_mul_etaWave_r_bound
    obtain ⟨M_0, hM_0⟩ := etaWave_mul_tendsto_zero.1
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 4)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨Mp, hMp⟩ := hcomp.bddAbove_image hp_cont.abs.continuousOn
    obtain ⟨Mpr, hMpr⟩ := hcomp.bddAbove_image hpr_cont.abs.continuousOn
    let B : ℝ := max Mp 0 * max M_r 0 + max Mpr 0 * max M_0 0
    have hF_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun τ ↦ Fr τ δ) μ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hp_l : ContinuousOn (fun τ ↦ p τ δ) (Icc 0 1) :=
        (hp_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hpr_l : ContinuousOn (fun τ ↦ pr τ δ) (Icc 0 1) :=
        (hpr_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hcont : ContinuousOn (fun τ ↦ Fr τ δ) (Icc 0 1) := continuousOn_const.mul
        ((hp_l.mul (continuousOn_etaWave_r_line hδ)).sub
          (hpr_l.mul (continuousOn_etaWave_line hδ)))
      exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have h_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂μ, ‖Fr τ δ‖ ≤ B := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ hδ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτc : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
      have hδc : δ ∈ Icc (0 : ℝ) (1 / 4) := ⟨hδ.1.le, hδ.2.le⟩
      have hFr_eq : Fr τ δ = p τ δ * (δ * etaWave_r τ δ) - pr τ δ * (δ * etaWave τ δ) := by
        dsimp only [Fr]; ring
      rw [Real.norm_eq_abs, hFr_eq]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul ((hMp (mem_image_of_mem _ (mk_mem_prod hτc hδc))).trans (le_max_left _ _))
          ((hM_r τ hτc δ hδ).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
      · rw [abs_mul]
        exact mul_le_mul ((hMpr (mem_image_of_mem _ (mk_mem_prod hτc hδc))).trans (le_max_left _ _))
          ((hM_0 τ hτc δ hδ).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    have h_lim : ∀ᵐ τ ∂μ, Tendsto (fun δ ↦ Fr τ δ) (𝓝[>] 0) (𝓝 (-(p τ 0 * chiWave τ))) := by
      filter_upwards with τ
      have hp_lim : Tendsto (fun δ ↦ p τ δ) (𝓝[>] 0) (𝓝 (p τ 0)) :=
        ((hp_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
          (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hpr_lim : Tendsto (fun δ ↦ pr τ δ) (𝓝[>] 0) (𝓝 (pr τ 0)) :=
        ((hpr_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
          (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hsub := ((hp_lim.mul (tendsto_neg_mul_etaWave_r τ)).neg).sub
        (hpr_lim.mul (etaWave_mul_tendsto_zero.2 τ))
      have heq_f : (fun δ ↦ -(p τ δ * -(δ * etaWave_r τ δ)) - pr τ δ * (δ * etaWave τ δ)) =
          fun δ ↦ Fr τ δ := by ext δ; dsimp only [Fr]; ring
      rw [heq_f] at hsub
      simpa using hsub
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) hF_meas h_bound (integrable_const B) h_lim
    have heq_lhs : (fun δ ↦ ∫ τ, Fr τ δ ∂μ) = fun δ ↦ ∫ τ in (0 : ℝ)..1, Fr τ δ := by
      ext δ; exact (intervalIntegral.integral_of_le zero_le_one).symm
    have heq_rhs : ∫ τ, -(p τ 0 * chiWave τ) ∂μ = -∫ τ in (0 : ℝ)..1, p τ 0 * chiWave τ := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg]
    rwa [heq_lhs, heq_rhs] at hdct
  exact tendsto_nhds_unique hLHS_lim
    (hRHS_lim.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
      fun δ hδ ↦ (hrect δ hδ).symm))

/-- Exact positive pairing $\int_0^1 \rho^3 \eta_\tau(0, \rho)\,d\rho > 0$. -/
theorem integral_rho_cube_mul_etaWave_t_pos :
    0 < ∫ ρ in (0 : ℝ)..1, ρ ^ 3 * etaWave_t 0 ρ := by
  have hsq : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := fun x ↦ by
    simpa using hasDerivAt_fun_pow (hasDerivAt_id' x) 2
  have hg := green_identity_limit
    (p := fun τ ρ ↦ 2 * τ ^ 2 + ρ ^ 2)
    (pt := fun τ _ ↦ 4 * τ) (ptt := fun _ _ ↦ 4)
    (pr := fun _ ρ ↦ 2 * ρ) (prr := fun _ _ ↦ 2)
    (by change Continuous (fun q : ℝ × ℝ ↦ 2 * q.1 ^ 2 + q.2 ^ 2); fun_prop)
    (by change Continuous (fun q : ℝ × ℝ ↦ 4 * q.1); fun_prop)
    (by change Continuous (fun q : ℝ × ℝ ↦ 2 * q.2); fun_prop)
    continuous_const continuous_const
    (fun τ ρ ↦ (((hsq τ).const_mul 2).add_const (ρ ^ 2)).congr_deriv (by ring))
    (fun τ _ ↦ by simpa using (hasDerivAt_id' τ).const_mul 4)
    (fun τ ρ ↦ (hsq ρ).const_add (2 * τ ^ 2))
    (fun _ ρ ↦ by simpa using (hasDerivAt_id' ρ).const_mul 2)
    (fun _ _ ↦ by ring)
  have heqL : (fun ρ : ℝ ↦ ρ * ((2 * (0 : ℝ) ^ 2 + ρ ^ 2) * etaWave_t 0 ρ -
      (4 * 0) * etaWave 0 ρ)) = fun ρ ↦ ρ ^ 3 * etaWave_t 0 ρ := by ext ρ; ring
  have heqR : (fun τ : ℝ ↦ (2 * τ ^ 2 + (0 : ℝ) ^ 2) * chiWave τ) =
      fun τ ↦ 2 * (τ ^ 2 * chiWave τ) := by ext τ; ring
  rw [heqL, heqR, intervalIntegral.integral_const_mul] at hg
  linarith [integral_sq_mul_chiWave_neg]

/-- Exact vanishing pairing $\int_0^1 \rho \eta_\tau(0, \rho)\,d\rho = 0$. -/
theorem integral_rho_mul_etaWave_t_eq_zero :
    ∫ ρ in (0 : ℝ)..1, ρ * etaWave_t 0 ρ = 0 := by
  have hg := green_identity_limit
    (p := fun _ _ ↦ (1 : ℝ)) (pt := fun _ _ ↦ 0) (ptt := fun _ _ ↦ 0)
    (pr := fun _ _ ↦ 0) (prr := fun _ _ ↦ 0)
    continuous_const continuous_const continuous_const continuous_const continuous_const
    (fun τ _ ↦ hasDerivAt_const τ 1) (fun τ _ ↦ hasDerivAt_const τ 0)
    (fun _ ρ ↦ hasDerivAt_const ρ 1) (fun _ ρ ↦ hasDerivAt_const ρ 0)
    (fun _ _ ↦ by ring)
  simpa [integral_chiWave_eq_zero] using hg

end Papers.arxiv_2212_08828
