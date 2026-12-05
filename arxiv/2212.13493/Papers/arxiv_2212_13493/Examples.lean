module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.MainResults

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 1 ($p$-Laplacian) and Example 2 Logarithmic Profile Construction

Formalization of general strict vector monotonicity, Example 1
(`\label{e2.1.1}`–`\label{e2.1.3}`, `main.tex:687-725`), and the logarithmic $\varphi$-Laplacian
profile construction for Example 2 (`\label{e2.2.2}`, `main.tex:743-758`).

## Main declarations

* `Papers.«arxiv-2212.13493».isPhiProfile_of_strictMonoOn`: derives strict vector monotonicity
  (1.4) from a strictly increasing bijection $\varphi : [0, \infty) \to [0, \infty)$.
* `Papers.«arxiv-2212.13493».pLaplacePhi`, `Papers.«arxiv-2212.13493».example_1`: $p$-Laplacian
  profile $\varphi(t) = t^{p-1}$ ($p > 1$) and Example 1 blow-up for $\lambda > p - 1$,
  $s \ge -p$ (`\label{e2.1.1}`–`\label{e2.1.3}`).
* `Papers.«arxiv-2212.13493».example2Phi`, `Papers.«arxiv-2212.13493».isPhiProfile_example2Phi`,
  `Papers.«arxiv-2212.13493».example2Phi_asymp_top`,
  `Papers.«arxiv-2212.13493».example2Phi_asymp_zero`: explicit logarithmic profile
  $\varphi(t) \sim t^{p-1}\log^\nu t$ ($t \to \infty$) and
  $\varphi(t) \sim t^{p-1}\log^{-\nu}(1/t)$ ($t \to +0$).

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Section 2, Example 1 (`main.tex:687-725`, `\label{e2.1.1}`–`\label{e2.1.3}`):
  `pLaplacePhi`, `example_1`.
* Section 2, Example 2 (`main.tex:739-760`, `\label{e2.2.2}`):
  `example2Phi`, `isPhiProfile_example2Phi`, `example2Phi_asymp_top`, `example2Phi_asymp_zero`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2212_13493

/-! ### 1. Strict vector monotonicity -/

section ProfileMono

variable {n : ℕ}

/-- Every strictly increasing bijection $\varphi : [0, \infty) \to [0, \infty)$ satisfies the
strict vector monotonicity inequality (1.4) on `EuclideanSpace ℝ (Fin n)`. -/
theorem isPhiProfile_of_strictMonoOn {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Ici 0)) (hbij : BijOn φ (Ici 0) (Ici 0)) :
    IsPhiProfile n φ := by
  refine ⟨hmono, hbij, fun ξ ζ hne ↦ ?_⟩
  have hφ0 : φ 0 = 0 := by
    obtain ⟨t, ht0, hteq⟩ := hbij.surjOn (mem_Ici.mpr le_rfl)
    rcases lt_or_eq_of_le (mem_Ici.mp ht0) with hpos | rfl
    · have hlt := hmono (mem_Ici.mpr le_rfl) ht0 hpos
      have h0_nn : 0 ≤ φ 0 := mem_Ici.mp (hbij.mapsTo (mem_Ici.mpr le_rfl))
      linarith
    · exact hteq
  have hφ_pos : ∀ {t : ℝ}, 0 < t → 0 < φ t := fun {t} ht ↦ by
    rw [← hφ0]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  by_cases hξ : ξ = 0
  · subst hξ
    rw [phiLaplaceVec_zero, zero_sub, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
      inner_phiLaplaceVec_self]
    exact mul_pos (hφ_pos (norm_pos_iff.mpr hne.symm)) (norm_pos_iff.mpr hne.symm)
  by_cases hζ : ζ = 0
  · subst hζ
    rw [phiLaplaceVec_zero, sub_zero, sub_zero, inner_phiLaplaceVec_self]
    exact mul_pos (hφ_pos (norm_pos_iff.mpr hξ)) (norm_pos_iff.mpr hξ)
  set a := ‖ξ‖
  set b := ‖ζ‖
  have ha : 0 < a := norm_pos_iff.mpr hξ
  have hb : 0 < b := norm_pos_iff.mpr hζ
  have hφa : 0 < φ a := hφ_pos ha
  have hφb : 0 < φ b := hφ_pos hb
  have hexpand : inner ℝ (phiLaplaceVec φ ξ - phiLaplaceVec φ ζ) (ξ - ζ) =
      φ a * a + φ b * b - (φ a / a + φ b / b) * inner ℝ ξ ζ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_phiLaplaceVec_self,
      inner_phiLaplaceVec_self, phiLaplaceVec_def, phiLaplaceVec_def,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm ζ ξ]
    dsimp only [a, b]
    ring
  rw [hexpand]
  have hc_pos : 0 < φ a / a + φ b / b := add_pos (div_pos hφa ha) (div_pos hφb hb)
  have hcs : inner ℝ ξ ζ ≤ a * b := real_inner_le_norm ξ ζ
  have halg : φ a * a + φ b * b - (φ a / a + φ b / b) * (a * b) = (φ a - φ b) * (a - b) := by
    field_simp [ha.ne', hb.ne']
    ring
  rcases lt_trichotomy a b with hab | hab | hba
  · have hφab : φ a < φ b := hmono (mem_Ici.mpr ha.le) (mem_Ici.mpr hb.le) hab
    have hprod : 0 < (φ a - φ b) * (a - b) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith
  · have hstrict_cs : inner ℝ ξ ζ < a * b := by
      by_contra! hle
      have heq_in : inner ℝ ξ ζ = a * b := le_antisymm hcs hle
      have hsq : ‖ξ - ζ‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, heq_in]
        change a ^ 2 - 2 * (a * b) + b ^ 2 = 0
        rw [hab]
        ring
      have hnorm0 : ‖ξ - ζ‖ = 0 := sq_eq_zero_iff.mp hsq
      exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
    nlinarith
  · have hφba : φ b < φ a := hmono (mem_Ici.mpr hb.le) (mem_Ici.mpr ha.le) hba
    have hprod : 0 < (φ a - φ b) * (a - b) := mul_pos (by linarith) (by linarith)
    nlinarith

end ProfileMono

/-! ### 2. Example 1: The $p$-Laplacian (`\label{e2.1.1}`–`\label{e2.1.3}`) -/

section Example1

/-- The $p$-Laplacian profile $\varphi_p(t) = t^{p-1}$ on $[0, \infty)$ ($0$ for $t < 0$). -/
noncomputable def pLaplacePhi (p : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ (p - 1) else 0

theorem pLaplacePhi_of_nonneg {p t : ℝ} (ht : 0 ≤ t) :
    pLaplacePhi p t = t ^ (p - 1) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem isPhiProfile_pLaplacePhi {n : ℕ} {p : ℝ} (hp : 1 < p) :
    IsPhiProfile n (pLaplacePhi p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine isPhiProfile_of_strictMonoOn ?_ ?_
  · intro x hx y hy hxy
    rw [pLaplacePhi_of_nonneg (mem_Ici.mp hx), pLaplacePhi_of_nonneg (mem_Ici.mp hy)]
    exact Real.rpow_lt_rpow (mem_Ici.mp hx) hxy hp1
  · refine ⟨fun x hx ↦ ?_, ?_, fun y hy ↦ ?_⟩
    · rw [mem_Ici, pLaplacePhi_of_nonneg (mem_Ici.mp hx)]
      exact Real.rpow_nonneg (mem_Ici.mp hx) _
    · intro x hx y hy hxy
      rw [pLaplacePhi_of_nonneg (mem_Ici.mp hx), pLaplacePhi_of_nonneg (mem_Ici.mp hy)] at hxy
      exact (Real.rpow_left_inj (mem_Ici.mp hx) (mem_Ici.mp hy) hp1.ne').mp hxy
    · refine ⟨y ^ (1 / (p - 1)), Real.rpow_nonneg (mem_Ici.mp hy) _, ?_⟩
      rw [pLaplacePhi_of_nonneg (Real.rpow_nonneg (mem_Ici.mp hy) _),
        ← Real.rpow_mul (mem_Ici.mp hy), one_div_mul_cancel hp1.ne', Real.rpow_one]

theorem phiInv_pLaplacePhi {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) :
    phiInv (pLaplacePhi p) t = t ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [phiInv_zero, Real.zero_rpow (one_div_ne_zero hp1.ne')]
  · have hprof : IsPhiProfile 1 (pLaplacePhi p) := isPhiProfile_pLaplacePhi hp
    refine hprof.bijOn_Ioi.injOn (phiInv_pos hprof hpos) (Real.rpow_pos_of_pos hpos _) ?_
    rw [phi_phiInv hprof hpos, pLaplacePhi_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hp1.ne', Real.rpow_one]

theorem etaTransform_pLaplacePhi {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) :
    etaTransform (pLaplacePhi p) t = t ^ (p / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [etaTransform_def, Subadditive.conjScaleTransform_def, zero_div,
      Real.zero_rpow (div_ne_zero hp0.ne' hp1.ne')]
  · rw [etaTransform_def, Subadditive.conjScaleTransform_def, one_div,
      phiInv_pLaplacePhi hp (inv_nonneg.mpr hpos.le), Real.inv_rpow hpos.le, div_inv_eq_mul]
    calc t * t ^ (1 / (p - 1))
        = t ^ (1 : ℝ) * t ^ (1 / (p - 1)) := by rw [Real.rpow_one]
      _ = t ^ (1 + 1 / (p - 1)) := (Real.rpow_add hpos _ _).symm
      _ = t ^ (p / (p - 1)) := by
          congr 1
          field_simp [hp1.ne']
          ring

theorem convexOn_etaTransform_pLaplacePhi {p : ℝ} (hp : 1 < p) :
    ConvexOn ℝ (Ici 0) (etaTransform (pLaplacePhi p)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ hp1]
    linarith
  exact (convexOn_rpow hexp).congr fun t ht ↦ (etaTransform_pLaplacePhi hp ht).symm

theorem etaInv_pLaplacePhi {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) :
    etaInv (pLaplacePhi p) t = t ^ ((p - 1) / p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [etaInv_def, Real.zero_rpow (div_ne_zero hp1.ne' hp0.ne')]
  · have hprof : IsPhiProfile 1 (pLaplacePhi p) := isPhiProfile_pLaplacePhi hp
    have hexp_one : (p - 1) / p * (p / (p - 1)) = 1 := by
      field_simp [hp1.ne', hp0.ne']
    have hη_eq : etaTransform (pLaplacePhi p) (t ^ ((p - 1) / p)) = t := by
      rw [etaTransform_pLaplacePhi hp (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hpos.le, hexp_one, Real.rpow_one]
    calc etaInv (pLaplacePhi p) t
        = etaInv (pLaplacePhi p) (etaTransform (pLaplacePhi p) (t ^ ((p - 1) / p))) := by
            rw [hη_eq]
      _ = t ^ ((p - 1) / p) := by
            rw [etaTransform_def, etaInv_def]
            exact Subadditive.conjScaleInv_conjScaleTransform
              (bijOn_phiInv hprof) (strictMonoOn_phiInv hprof) (Real.rpow_pos_of_pos hpos _)

/-- **Example 1** (`\label{e2.1.1}`–`\label{e2.1.3}`, `main.tex:687-725`): for $p > 1$,
$\lambda > p - 1$, $s \ge -p$, and any non-negative $c$ (note $c \in L_{\infty,\mathrm{loc}}$
from the source is not needed since `IsWeakPhiSuperSol` already ensures local integrability of
$c(x)|u|^\lambda$) satisfying $c(x) \ge c_1 |x|^s$ for $|x| > r_0 > 0$, every non-negative weak
solution of $\Delta_p u \ge c(x) |u|^\lambda$ in $\mathbb{R}^n$ vanishes identically a.e. -/
theorem example_1 {n : ℕ} [NeZero n] {p lam s r₀ c₁ : ℝ}
    (hp : 1 < p) (hlam : p - 1 < lam) (hs : -p ≤ s)
    (hr₀ : 0 < r₀) (hc₁ : 0 < c₁)
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x)
    (hc_lower : ∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ → c₁ * ‖x‖ ^ s ≤ c x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (pLaplacePhi p) (fun x t ↦ c x * |t| ^ lam) u gradU)
    (hu_nn : ∀ᵐ x ∂volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n))), 0 ≤ u x) :
    u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlam_pos : 0 < lam := hp1.trans hlam
  set c_scale : ℝ := c₁ * (if 0 ≤ s then (2 : ℝ) ^ (-s) else (2 : ℝ) ^ s)
  have hc_scale_pos : 0 < c_scale := by
    dsimp only [c_scale]
    split_ifs <;> positivity
  let f : ℝ → ℝ := fun r ↦ c_scale * r ^ s
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ lam else 0
  have hφ_asm : Subadditive.IsAlmostSemiMultiplicative (phiInv (pLaplacePhi p)) := by
    refine ⟨1, zero_lt_one, ⟨fun t ht ↦ @phiInv_pos 1 (pLaplacePhi p)
      (@isPhiProfile_pLaplacePhi 1 p hp) t ht, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
    rw [phiInv_pLaplacePhi hp (mul_pos ht₁ ht₂).le,
      phiInv_pLaplacePhi hp ht₁.le, phiInv_pLaplacePhi hp ht₂.le,
      Real.mul_rpow ht₁.le ht₂.le, one_mul]
  have hg_asm : Subadditive.IsAlmostSemiMultiplicative g := by
    refine ⟨1, zero_lt_one, ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact Real.rpow_pos_of_pos ht _
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos ht₁ ht₂) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h,
        Real.mul_rpow ht₁.le ht₂.le, one_mul]
  set r₀' := 2 * r₀
  have hr₀' : 0 < r₀' := by dsimp [r₀']; positivity
  have hsys : IsKonkovSystem n ⊤ (pLaplacePhi p) (fun x t ↦ c x * |t| ^ lam) r₀' 2 f g := by
    refine ⟨isUnboundedOpen_top, isPhiProfile_pLaplacePhi hp, hφ_asm, ?_, hr₀', ?_, one_lt_two,
      ?_, ?_, ?_, ?_, hg_asm, ?_, ?_⟩
    · intro x _ t _
      exact mul_nonneg (hc_nn x) (Real.rpow_nonneg (abs_nonneg t) _)
    · intro r hr
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      refine ⟨r • EuclideanSpace.single i0 1, Set.mem_univ _, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (hr₀'.le.trans hr)]
    · intro r hr t ht x hx
      rw [mem_omegaAnnulus_iff] at hx
      have hr_pos : 0 < r := hr₀'.trans_le hr
      have hx_gt : r₀ < ‖x‖ := by dsimp [r₀'] at hr; linarith [hx.2.2]
      have hx_pos : 0 < ‖x‖ := hr₀.trans hx_gt
      have hfr_le : f r ≤ c₁ * ‖x‖ ^ s := by
        dsimp only [f, c_scale]
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hc₁.le
          calc (2 : ℝ) ^ (-s) * r ^ s
              = (2⁻¹ : ℝ) ^ s * r ^ s := by
                rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
            _ = (r / 2) ^ s := by
                rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by positivity), mul_comm]
            _ ≤ ‖x‖ ^ s := Real.rpow_le_rpow (by positivity) hx.2.2.le hs0
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hc₁.le
          calc (2 : ℝ) ^ s * r ^ s
              = (2 * r) ^ s := (Real.mul_rpow zero_le_two hr_pos.le).symm
            _ ≤ ‖x‖ ^ s := Real.rpow_le_rpow_of_nonpos hx_pos hx.2.1.le hs0.le
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right (hfr_le.trans (hc_lower x hx_gt))
        (Real.rpow_nonneg ht.le _)
    · intro r hr
      exact mul_nonneg hc_scale_pos.le (Real.rpow_nonneg (hr₀'.le.trans hr) _)
    · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (hr₀'.trans hr).ne')).aestronglyMeasurable measurableSet_Ioi)
    · intro R hR
      refine ⟨max (c_scale * r₀' ^ s) (c_scale * R ^ s), ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hr_mem := mem_Icc.mp hr
      rcases le_or_gt 0 s with hs0 | hs0
      · exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hr₀'.trans_le hr_mem.1).le hr_mem.2 hs0)
          hc_scale_pos.le).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr₀' hr_mem.1 hs0.le)
          hc_scale_pos.le).trans (le_max_left _ _)
    · exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const
    · intro a b ha _
      refine ⟨a ^ lam, b ^ lam, Real.rpow_pos_of_pos ha _, fun t ht ↦ ?_⟩
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_le ht.1) h]
      exact ⟨Real.rpow_le_rpow ha.le ht.1 hlam_pos.le,
        Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 hlam_pos.le⟩
  have ht211 : IntegrableOn (targetIntegrand21 (pLaplacePhi p) g) (Ioi 1) volume := by
    have heq : EqOn (fun t : ℝ ↦ t ^ ((p - 1 - lam) / p - 1))
        (targetIntegrand21 (pLaplacePhi p) g) (Ioi 1) := by
      intro t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [targetIntegrand21_def]
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h,
        phiInv_pLaplacePhi hp (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
      have hdiv : t / t ^ (lam * (1 / (p - 1))) = t ^ (1 - lam * (1 / (p - 1))) := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_sub ht_pos]
      rw [hdiv, etaInv_pLaplacePhi hp (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le]
      have h2 : t ^ ((1 - lam * (1 / (p - 1))) * ((p - 1) / p)) / t =
          t ^ ((1 - lam * (1 / (p - 1))) * ((p - 1) / p) - 1) := by
        nth_rw 2 [← Real.rpow_one t]
        rw [← Real.rpow_sub ht_pos]
      rw [h2]
      congr 1
      field_simp [hp1.ne', hp0.ne']
    refine (integrableOn_Ioi_rpow_of_lt ?_ zero_lt_one).congr_fun heq measurableSet_Ioi
    have hneg : (p - 1 - lam) / p < 0 := div_neg_of_neg_of_pos (by linarith) hp0
    linarith
  have ht212 : ¬ IntegrableOn (thm21SourceIntegrand (pLaplacePhi p) f) (Ioi r₀') volume := by
    intro hint
    set R₁ := max r₀' 1
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right r₀' 1)
    have hint_R₁ : IntegrableOn (thm21SourceIntegrand (pLaplacePhi p) f) (Ioi R₁) volume :=
      hint.mono_set (Ioi_subset_Ioi (le_max_left r₀' 1))
    have hdom :
        IntegrableOn (fun r : ℝ ↦ c_scale ^ (1 / (p - 1)) * r ^ (-1 : ℝ)) (Ioi R₁) volume := by
      refine hint_R₁.mono' (((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (hR₁_pos.trans hr).ne')).aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_gt1 : 1 < r := (le_max_right r₀' 1).trans_lt hr
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
      have hfr_pos : 0 < f r := mul_pos hc_scale_pos (Real.rpow_pos_of_pos hr_pos _)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hc_scale_pos.le _)
          (Real.rpow_nonneg hr_pos.le _)),
        thm21SourceIntegrand_of_ne_zero (pLaplacePhi p) f hfr_pos.ne',
        phiInv_pLaplacePhi hp (div_nonneg zero_le_one hfr_pos.le),
        etaInv_pLaplacePhi hp (by positivity),
        etaTransform_pLaplacePhi hp (by positivity)]
      dsimp only [f]
      simp only [div_eq_mul_inv, one_mul]
      rw [mul_inv, ← Real.rpow_neg hr_pos.le,
        Real.mul_rpow (inv_nonneg.mpr hc_scale_pos.le) (Real.rpow_nonneg hr_pos.le _),
        ← Real.rpow_mul hr_pos.le,
        Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc_scale_pos.le) _)
          (Real.rpow_nonneg hr_pos.le _),
        ← Real.rpow_mul hr_pos.le,
        Real.mul_rpow hr_pos.le (inv_nonneg.mpr (by positivity))]
      have hpow_comb : r ^ (p * (p - 1)⁻¹) *
          ((c_scale⁻¹ ^ (p - 1)⁻¹) ^ ((p - 1) * p⁻¹) *
            r ^ (-s * (p - 1)⁻¹ * ((p - 1) * p⁻¹)))⁻¹ ^ (p * (p - 1)⁻¹) * r⁻¹ =
          c_scale ^ (p - 1)⁻¹ * r ^ ((s + 1) / (p - 1)) := by
        rw [Real.inv_rpow (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          mul_inv,
          Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity),
          ← Real.rpow_neg_one r]
        have hrexp : r ^ (p * (p - 1)⁻¹) *
            r ^ (-(-s * (p - 1)⁻¹ * ((p - 1) * p⁻¹) * (p * (p - 1)⁻¹))) * r ^ (-1 : ℝ) =
            r ^ ((s + 1) / (p - 1)) := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
          congr 1
          field_simp [hp1.ne', hp0.ne']
          ring
        have hexp_c : (p - 1)⁻¹ * (-((p - 1) * p⁻¹) * -(p * (p - 1)⁻¹)) = (p - 1)⁻¹ := by
          field_simp [hp1.ne', hp0.ne']
        rw [hexp_c]
        calc r ^ (p * (p - 1)⁻¹) *
              (c_scale ^ (p - 1)⁻¹ *
                r ^ (-(-s * (p - 1)⁻¹ * ((p - 1) * p⁻¹) * (p * (p - 1)⁻¹)))) * r ^ (-1 : ℝ)
            = c_scale ^ (p - 1)⁻¹ * (r ^ (p * (p - 1)⁻¹) *
                r ^ (-(-s * (p - 1)⁻¹ * ((p - 1) * p⁻¹) * (p * (p - 1)⁻¹))) * r ^ (-1 : ℝ)) := by
              ring
          _ = c_scale ^ (p - 1)⁻¹ * r ^ ((s + 1) / (p - 1)) := by rw [hrexp]
      rw [hpow_comb]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr_gt1.le ?_)
        (Real.rpow_nonneg hc_scale_pos.le _)
      rw [le_div_iff₀ hp1]
      linarith
    have hinv_int : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi R₁) volume := by
      have hconst := hdom.const_mul (c_scale ^ (1 / (p - 1)))⁻¹
      refine IntegrableOn.congr_fun hconst (fun r _ ↦ ?_) measurableSet_Ioi
      rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hc_scale_pos _).ne']
    exact not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl hinv_int
  exact theorem_2_1 hsys (convexOn_etaTransform_pLaplacePhi hp) ht211 ht212 hsol
    (vanishesOnBoundary_top hsol.1) hu_nn

end Example1

/-! ### 3. Example 2: Logarithmic $\varphi$-Laplacian Profile (`\label{e2.2.2}`) -/

section Example2Profile

/-- Explicit logarithmic $\varphi$-Laplacian profile for Example 2 (`main.tex:743-758`):
for $p > 1$ and $\nu \in \mathbb{R}$, with $E = \exp(1 + |\nu| / (p - 1))$,
$$\varphi(t) = \begin{cases}
t^{p-1} (\log(E + t))^\nu, & t \ge 1, \\
(\log(E + 1))^{2\nu} t^{p-1} (\log(E + 1/t))^{-\nu}, & 0 < t < 1, \\
0, & t \le 0.
\end{cases}$$ -/
@[expose] noncomputable def example2Phi (p ν t : ℝ) : ℝ :=
  let E := Real.exp (1 + |ν| / (p - 1))
  if 1 ≤ t then t ^ (p - 1) * (Real.log (E + t)) ^ ν
  else if 0 < t then (Real.log (E + 1)) ^ (2 * ν) * t ^ (p - 1) * (Real.log (E + t⁻¹)) ^ (-ν)
  else 0

theorem example2Phi_zero (p ν : ℝ) : example2Phi p ν 0 = 0 := by
  simp [example2Phi]

theorem example2Phi_def (p ν t : ℝ) :
    example2Phi p ν t =
      let E := Real.exp (1 + |ν| / (p - 1))
      if 1 ≤ t then t ^ (p - 1) * (Real.log (E + t)) ^ ν
      else if 0 < t then
        (Real.log (E + 1)) ^ (2 * ν) * t ^ (p - 1) * (Real.log (E + t⁻¹)) ^ (-ν)
      else 0 := rfl

theorem example2Phi_of_one_le {p ν t : ℝ} (ht : 1 ≤ t) :
    example2Phi p ν t =
      t ^ (p - 1) * (Real.log (Real.exp (1 + |ν| / (p - 1)) + t)) ^ ν := by
  dsimp only [example2Phi]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem example2Phi_of_pos_of_lt_one {p ν t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    example2Phi p ν t =
      (Real.log (Real.exp (1 + |ν| / (p - 1)) + 1)) ^ (2 * ν) * t ^ (p - 1) *
        (Real.log (Real.exp (1 + |ν| / (p - 1)) + t⁻¹)) ^ (-ν) := by
  dsimp only [example2Phi]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1),
    ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]

theorem example2Phi_pos {p : ℝ} (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < example2Phi p ν t := by
  dsimp only [example2Phi]
  set E := Real.exp (1 + |ν| / (p - 1))
  have hE_pos : 0 < E := Real.exp_pos _
  split_ifs with h1
  · exact mul_pos (Real.rpow_pos_of_pos ht _)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  · exact mul_pos (mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
      (Real.rpow_pos_of_pos ht _))
      (Real.rpow_pos_of_pos (Real.log_pos
        (by have := (one_lt_inv₀ ht).mpr (not_le.mp h1); linarith)) _)

theorem example2Phi_asymp_top (p ν : ℝ) :
    ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ example2Phi p ν t ∧
        example2Phi p ν t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν := by
  set E := Real.exp (1 + |ν| / (p - 1))
  set T₀ := max E 2
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two (le_max_right E 2)
  have hlog_ratio :
      ∀ t ≥ T₀, Real.log t ≤ Real.log (E + t) ∧ Real.log (E + t) ≤ 2 * Real.log t := by
    intro t ht
    have ht_gt1 : 1 < t := hT₀_gt1.trans_le ht
    refine ⟨Real.log_le_log (zero_lt_one.trans ht_gt1)
      (by linarith [Real.exp_pos (1 + |ν| / (p - 1))]), ?_⟩
    have hEt : E + t ≤ t ^ 2 := by
      have hE_le : E ≤ t := (le_max_left E 2).trans ht
      have h2_le : 2 ≤ t := (le_max_right E 2).trans ht
      nlinarith
    calc Real.log (E + t) ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) hEt
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  rcases le_or_gt 0 ν with hν | hν
  · refine ⟨1, (2 : ℝ) ^ ν, T₀, zero_lt_one, Real.rpow_pos_of_pos zero_lt_two _, hT₀_gt1,
      fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (hT₀_gt1.trans_le ht).le
    have hlog_pos : 0 < Real.log t := Real.log_pos (hT₀_gt1.trans_le ht)
    dsimp only [example2Phi]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht
    refine ⟨?_, ?_⟩
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_pos.le h1 hν)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)
    · have hmul : (2 : ℝ) ^ ν * t ^ (p - 1) * Real.log t ^ ν =
          t ^ (p - 1) * (2 * Real.log t) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hlog_pos.le.trans h1) h2 hν)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)
  · refine ⟨(2 : ℝ) ^ ν, 1, T₀, Real.rpow_pos_of_pos zero_lt_two _, zero_lt_one, hT₀_gt1,
      fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (hT₀_gt1.trans_le ht).le
    have hlog_pos : 0 < Real.log t := Real.log_pos (hT₀_gt1.trans_le ht)
    dsimp only [example2Phi]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht
    refine ⟨?_, ?_⟩
    · have hmul : (2 : ℝ) ^ ν * t ^ (p - 1) * Real.log t ^ ν =
          t ^ (p - 1) * (2 * Real.log t) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hlog_pos.trans_le h1) h2 hν.le)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlog_pos h1 hν.le)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)

theorem example2Phi_asymp_zero (p ν : ℝ) :
    ∃ a₁ a₂ δ₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ δ₀ →
        a₁ * t ^ (p - 1) * (Real.log t⁻¹) ^ (-ν) ≤ example2Phi p ν t ∧
          example2Phi p ν t ≤ a₂ * t ^ (p - 1) * (Real.log t⁻¹) ^ (-ν) := by
  set E := Real.exp (1 + |ν| / (p - 1))
  have hE_pos : 0 < E := Real.exp_pos _
  set T₀ := max E 2
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two (le_max_right E 2)
  set δ₀ := T₀⁻¹
  have hδ₀_pos : 0 < δ₀ := inv_pos.mpr (zero_lt_one.trans hT₀_gt1)
  have hδ₀_lt1 : δ₀ < 1 := inv_lt_one_of_one_lt₀ hT₀_gt1
  set C₀ := (Real.log (E + 1)) ^ (2 * ν)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hlog_ratio : ∀ t : ℝ, 0 < t → t ≤ δ₀ →
      Real.log t⁻¹ ≤ Real.log (E + t⁻¹) ∧ Real.log (E + t⁻¹) ≤ 2 * Real.log t⁻¹ := by
    intro t ht htδ
    have htinv_ge : T₀ ≤ t⁻¹ := (le_inv_comm₀ ht (zero_lt_one.trans hT₀_gt1)).mp htδ
    have htinv_gt1 : 1 < t⁻¹ := hT₀_gt1.trans_le htinv_ge
    refine ⟨Real.log_le_log (zero_lt_one.trans htinv_gt1)
      (by linarith [Real.exp_pos (1 + |ν| / (p - 1))]), ?_⟩
    have hEt : E + t⁻¹ ≤ t⁻¹ ^ 2 := by
      have hE_le : E ≤ t⁻¹ := (le_max_left E 2).trans htinv_ge
      have h2_le : 2 ≤ t⁻¹ := (le_max_right E 2).trans htinv_ge
      nlinarith
    calc Real.log (E + t⁻¹) ≤ Real.log (t⁻¹ ^ 2) := Real.log_le_log (by positivity) hEt
      _ = 2 * Real.log t⁻¹ := by rw [Real.log_pow]; norm_num
  rcases le_or_gt 0 (-ν) with hν | hν
  · refine ⟨C₀, C₀ * (2 : ℝ) ^ (-ν), δ₀, hC₀_pos,
      mul_pos hC₀_pos (Real.rpow_pos_of_pos zero_lt_two _), hδ₀_pos, hδ₀_lt1, fun t ht htδ ↦ ?_⟩
    have ht_lt1 : t < 1 := htδ.trans_lt hδ₀_lt1
    have hlog_pos : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht).mpr ht_lt1)
    dsimp only [example2Phi]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_lt1),
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht htδ
    refine ⟨?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_pos.le h1 hν)
        (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ht.le _))
    · have hmul : C₀ * (2 : ℝ) ^ (-ν) * t ^ (p - 1) * Real.log t⁻¹ ^ (-ν) =
          C₀ * t ^ (p - 1) * (2 * Real.log t⁻¹) ^ (-ν) := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hlog_pos.le.trans h1) h2 hν)
        (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ht.le _))
  · refine ⟨C₀ * (2 : ℝ) ^ (-ν), C₀, δ₀,
      mul_pos hC₀_pos (Real.rpow_pos_of_pos zero_lt_two _), hC₀_pos, hδ₀_pos, hδ₀_lt1,
      fun t ht htδ ↦ ?_⟩
    have ht_lt1 : t < 1 := htδ.trans_lt hδ₀_lt1
    have hlog_pos : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht).mpr ht_lt1)
    dsimp only [example2Phi]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_lt1),
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht htδ
    refine ⟨?_, ?_⟩
    · have hmul : C₀ * (2 : ℝ) ^ (-ν) * t ^ (p - 1) * Real.log t⁻¹ ^ (-ν) =
          C₀ * t ^ (p - 1) * (2 * Real.log t⁻¹) ^ (-ν) := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hlog_pos.trans_le h1) h2 hν.le)
        (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ht.le _))
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlog_pos h1 hν.le)
        (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ht.le _))

/-- Strictly increasing bijection property for `example2Phi p ν` (`p > 1`, `ν ∈ ℝ`). -/
theorem isPhiProfile_example2Phi {n : ℕ} {p : ℝ} (hp : 1 < p) (ν : ℝ) :
    IsPhiProfile n (example2Phi p ν) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set E := Real.exp (1 + |ν| / (p - 1))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  let fTop : ℝ → ℝ := fun t ↦ t ^ (p - 1) * (Real.log (E + t)) ^ ν
  let fTop' : ℝ → ℝ := fun t ↦ t ^ (p - 2) * (Real.log (E + t)) ^ (ν - 1) *
    ((p - 1) * Real.log (E + t) + ν * (t / (E + t)))
  have hfTop_deriv : ∀ t > 0, HasDerivAt fTop (fTop' t) t := by
    intro t ht
    have hEt : 0 < E + t := by linarith
    have hlog_pos : 0 < Real.log (E + t) := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 1 - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (Or.inl ht.ne')
    have h2 : HasDerivAt (fun s ↦ Real.log (E + s)) ((E + t)⁻¹ * 1) t := by
      simpa using ((hasDerivAt_id t).const_add E).log hEt.ne'
    have h3 : HasDerivAt (fun s ↦ (Real.log (E + s)) ^ ν)
        (ν * (Real.log (E + t)) ^ (ν - 1) * ((E + t)⁻¹ * 1)) t := by
      convert h2.rpow_const (Or.inl hlog_pos.ne') using 1
      ring
    convert h1.mul h3 using 1
    dsimp only [fTop']
    have hpow_split : t ^ (p - 1) = t ^ (p - 2) * t := by
      calc t ^ (p - 1) = t ^ ((p - 2) + 1) := by congr 1; ring
        _ = t ^ (p - 2) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
        _ = t ^ (p - 2) * t := by rw [Real.rpow_one]
    have hlog_split : Real.log (E + t) ^ ν = Real.log (E + t) ^ (ν - 1) * Real.log (E + t) := by
      calc Real.log (E + t) ^ ν
          = Real.log (E + t) ^ ((ν - 1) + 1) := by congr 1; ring
        _ = Real.log (E + t) ^ (ν - 1) * Real.log (E + t) ^ (1 : ℝ) :=
            Real.rpow_add hlog_pos _ _
        _ = Real.log (E + t) ^ (ν - 1) * Real.log (E + t) := by rw [Real.rpow_one]
    have hpow_eq : t ^ (p - 1 - 1) = t ^ (p - 2) := by congr 1; ring
    rw [hpow_split, hlog_split, hpow_eq]
    ring
  have hfTop_pos_deriv : ∀ t > 0, 0 < fTop' t := by
    intro t ht
    have hEt : 0 < E + t := by linarith
    have hlog_ge : 1 + |ν| / (p - 1) ≤ Real.log (E + t) := by
      rw [← Real.log_exp (1 + |ν| / (p - 1))]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hlog_pos : 0 < Real.log (E + t) := lt_of_lt_of_le (by positivity) hlog_ge
    have hfrac_le : |ν * (t / (E + t))| ≤ |ν| := by
      rw [abs_mul, abs_of_pos (div_pos ht hEt)]
      exact mul_le_of_le_one_right (abs_nonneg ν) ((div_le_one hEt).mpr (by linarith))
    have hbr_pos : 0 < (p - 1) * Real.log (E + t) + ν * (t / (E + t)) := by
      have h1 : p - 1 + |ν| ≤ (p - 1) * Real.log (E + t) := by
        calc p - 1 + |ν| = (p - 1) * (1 + |ν| / (p - 1)) := by field_simp [hp1.ne']
          _ ≤ (p - 1) * Real.log (E + t) := mul_le_mul_of_nonneg_left hlog_ge hp1.le
      linarith [neg_abs_le (ν * (t / (E + t)))]
    dsimp only [fTop']
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hlog_pos _)) hbr_pos
  have hfTop_strictMono : StrictMonoOn fTop (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hfTop_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hfTop_deriv t ht).deriv]; exact hfTop_pos_deriv t ht)
  let C₀ := (Real.log (E + 1)) ^ (2 * ν)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  let fBot : ℝ → ℝ := fun t ↦ C₀ * t ^ (p - 1) * (Real.log (E + t⁻¹)) ^ (-ν)
  let fBot' : ℝ → ℝ := fun t ↦ C₀ * t ^ (p - 2) * (Real.log (E + t⁻¹)) ^ (-ν - 1) *
    ((p - 1) * Real.log (E + t⁻¹) + ν * (t⁻¹ / (E + t⁻¹)))
  have hfBot_deriv : ∀ t > 0, HasDerivAt fBot (fBot' t) t := by
    intro t ht
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hEt : 0 < E + t⁻¹ := by linarith
    have hlog_pos : 0 < Real.log (E + t⁻¹) := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun s : ℝ ↦ C₀ * s ^ (p - 1)) (C₀ * ((p - 1) * t ^ (p - 1 - 1))) t := by
      simpa using ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul C₀
    have h2 : HasDerivAt (fun s ↦ Real.log (E + s⁻¹)) ((E + t⁻¹)⁻¹ * (-(t ^ 2)⁻¹)) t := by
      convert ((hasDerivAt_inv ht.ne').const_add E).log hEt.ne' using 1
      ring
    have h3 : HasDerivAt (fun s ↦ (Real.log (E + s⁻¹)) ^ (-ν))
        ((-ν) * (Real.log (E + t⁻¹)) ^ (-ν - 1) * ((E + t⁻¹)⁻¹ * (-(t ^ 2)⁻¹))) t := by
      convert h2.rpow_const (Or.inl hlog_pos.ne') using 1
      ring
    convert h1.mul h3 using 1
    dsimp only [fBot']
    have hpow_split : t ^ (p - 1) = t ^ (p - 2) * t := by
      calc t ^ (p - 1) = t ^ ((p - 2) + 1) := by congr 1; ring
        _ = t ^ (p - 2) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
        _ = t ^ (p - 2) * t := by rw [Real.rpow_one]
    have hlog_split : Real.log (E + t⁻¹) ^ (-ν) =
        Real.log (E + t⁻¹) ^ (-ν - 1) * Real.log (E + t⁻¹) := by
      calc Real.log (E + t⁻¹) ^ (-ν)
          = Real.log (E + t⁻¹) ^ ((-ν - 1) + 1) := by congr 1; ring
        _ = Real.log (E + t⁻¹) ^ (-ν - 1) * Real.log (E + t⁻¹) ^ (1 : ℝ) :=
            Real.rpow_add hlog_pos _ _
        _ = Real.log (E + t⁻¹) ^ (-ν - 1) * Real.log (E + t⁻¹) := by rw [Real.rpow_one]
    have hpow_eq : t ^ (p - 1 - 1) = t ^ (p - 2) := by congr 1; ring
    rw [hpow_split, hlog_split, hpow_eq]
    field_simp [ht.ne', hEt.ne']
  have hfBot_pos_deriv : ∀ t > 0, 0 < fBot' t := by
    intro t ht
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hEt : 0 < E + t⁻¹ := by linarith
    have hlog_ge : 1 + |ν| / (p - 1) ≤ Real.log (E + t⁻¹) := by
      rw [← Real.log_exp (1 + |ν| / (p - 1))]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hlog_pos : 0 < Real.log (E + t⁻¹) := lt_of_lt_of_le (by positivity) hlog_ge
    have hfrac_le : |ν * (t⁻¹ / (E + t⁻¹))| ≤ |ν| := by
      rw [abs_mul, abs_of_pos (div_pos htinv hEt)]
      exact mul_le_of_le_one_right (abs_nonneg ν) ((div_le_one hEt).mpr (by linarith))
    have hbr_pos : 0 < (p - 1) * Real.log (E + t⁻¹) + ν * (t⁻¹ / (E + t⁻¹)) := by
      have h1 : p - 1 + |ν| ≤ (p - 1) * Real.log (E + t⁻¹) := by
        calc p - 1 + |ν| = (p - 1) * (1 + |ν| / (p - 1)) := by field_simp [hp1.ne']
          _ ≤ (p - 1) * Real.log (E + t⁻¹) := mul_le_mul_of_nonneg_left hlog_ge hp1.le
      linarith [neg_abs_le (ν * (t⁻¹ / (E + t⁻¹)))]
    dsimp only [fBot']
    exact mul_pos (mul_pos (mul_pos hC₀_pos (Real.rpow_pos_of_pos ht _))
      (Real.rpow_pos_of_pos hlog_pos _)) hbr_pos
  have hfBot_strictMono : StrictMonoOn fBot (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hfBot_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hfBot_deriv t ht).deriv]; exact hfBot_pos_deriv t ht)
  have hfBot_one : fBot 1 = fTop 1 := by
    dsimp only [fBot, fTop, C₀]
    rw [inv_one, Real.one_rpow, mul_one, one_mul,
      ← Real.rpow_add (Real.log_pos (by linarith))]
    congr 1; ring
  have hmono_Ici : StrictMonoOn (example2Phi p ν) (Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · rw [example2Phi_zero]
      exact example2Phi_pos ν hxy
    · have hy_pos : 0 < y := hx_pos.trans hxy
      rcases le_or_gt 1 x with hx1 | hx1
      · have hy1 : 1 ≤ y := hx1.trans hxy.le
        dsimp only [example2Phi]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]
        exact hfTop_strictMono hx_pos hy_pos hxy
      · rcases le_or_gt 1 y with hy1 | hy1
        · dsimp only [example2Phi]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1),
            ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h,
            ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]
          calc fBot x < fBot 1 := hfBot_strictMono hx_pos zero_lt_one hx1
            _ = fTop 1 := hfBot_one
            _ ≤ fTop y := hfTop_strictMono.monotoneOn zero_lt_one hy_pos hy1
        · dsimp only [example2Phi]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1),
            ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy1),
            ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h]
          exact hfBot_strictMono hx_pos hy_pos hxy
  have hlog_pow_bound : ∀ (u : ℝ) (k m : ℕ), 1 ≤ u → 1 ≤ m →
      (Real.log u) ^ k ≤ (m : ℝ) ^ k * u ^ ((k : ℝ) / (m : ℝ)) := by
    intro u k m hu hm
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h1 : Real.log u ≤ (m : ℝ) * u ^ ((1 : ℝ) / (m : ℝ)) := by
      have hlog_pow : Real.log u = (m : ℝ) * Real.log (u ^ ((1 : ℝ) / (m : ℝ))) := by
        rw [Real.log_rpow hu_pos]
        field_simp [hm_pos.ne']
      rw [hlog_pow]
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (by linarith))
        hm_pos.le
    calc (Real.log u) ^ k ≤ ((m : ℝ) * u ^ ((1 : ℝ) / (m : ℝ))) ^ k :=
          pow_le_pow_left₀ (Real.log_nonneg hu) h1 k
      _ = (m : ℝ) ^ k * u ^ ((k : ℝ) / (m : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ ((1 : ℝ) / (m : ℝ))),
            ← Real.rpow_mul hu_pos.le]
          congr 2
          field_simp [hm_pos.ne']
  set k : ℕ := ⌈|ν|⌉₊
  set m : ℕ := ⌈2 * (k : ℝ) / (p - 1)⌉₊ + 1
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hkm_le : (k : ℝ) / (m : ℝ) ≤ (p - 1) / 2 := by
    rw [div_le_div_iff₀ hm_pos zero_lt_two]
    have hceil : 2 * (k : ℝ) / (p - 1) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (2 * (k : ℝ) / (p - 1))
      push_cast [m]
      linarith
    have h2 := (div_le_iff₀ hp1).mp hceil
    linarith
  have hcont_Ici : ContinuousOn (example2Phi p ν) (Ici 0) := by
    have htend0 : Tendsto (example2Phi p ν) (𝓝[>] 0) (𝓝 0) := by
      set K₀ := C₀ * (m : ℝ) ^ k * (E + 1) ^ ((p - 1) / 2)
      have hbound : Tendsto (fun t : ℝ ↦ K₀ * t ^ ((p - 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ t ^ ((p - 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
          have hcont := (Real.continuous_rpow_const (half_pos hp1).le).tendsto (0 : ℝ)
          rw [Real.zero_rpow (half_pos hp1).ne'] at hcont
          exact hcont.mono_left nhdsWithin_le_nhds
        simpa using h1.const_mul K₀
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
          fun t ht ↦ (example2Phi_pos ν ht.1).le)
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
      dsimp only [example2Phi]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.2),
        ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
      have hEt_gt1 : 1 ≤ E + t⁻¹ := by have := inv_pos.mpr ht.1; linarith
      have hlog_ge1 : 1 ≤ Real.log (E + t⁻¹) := by
        have h1 : 1 ≤ 1 + |ν| / (p - 1) := by
          have : 0 ≤ |ν| / (p - 1) := div_nonneg (abs_nonneg ν) hp1.le
          linarith
        exact h1.trans ((Real.log_exp _).symm.trans_le
          (Real.log_le_log (Real.exp_pos _) (by have := inv_pos.mpr ht.1; linarith)))
      have hexp_le : -ν ≤ (k : ℝ) := (neg_le_abs ν).trans (Nat.le_ceil |ν|)
      have hlog_rpow : Real.log (E + t⁻¹) ^ (-ν) ≤
          (m : ℝ) ^ k * (E + t⁻¹) ^ ((p - 1) / 2) := by
        calc Real.log (E + t⁻¹) ^ (-ν)
            ≤ Real.log (E + t⁻¹) ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlog_ge1 hexp_le
          _ = (Real.log (E + t⁻¹)) ^ k := Real.rpow_natCast _ k
          _ ≤ (m : ℝ) ^ k * (E + t⁻¹) ^ ((k : ℝ) / (m : ℝ)) :=
              hlog_pow_bound (E + t⁻¹) k m hEt_gt1 hm_ge1
          _ ≤ (m : ℝ) ^ k * (E + t⁻¹) ^ ((p - 1) / 2) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hEt_gt1 hkm_le) (by positivity)
      have hEt_le : E + t⁻¹ ≤ (E + 1) * t⁻¹ := by
        have htinv_gt1 : 1 ≤ t⁻¹ := ((one_lt_inv₀ ht.1).mpr ht.2).le
        nlinarith [Real.exp_pos (1 + |ν| / (p - 1))]
      have hEt_rpow : (E + t⁻¹) ^ ((p - 1) / 2) ≤
          (E + 1) ^ ((p - 1) / 2) * t ^ (-((p - 1) / 2)) := by
        calc (E + t⁻¹) ^ ((p - 1) / 2)
            ≤ ((E + 1) * t⁻¹) ^ ((p - 1) / 2) :=
              Real.rpow_le_rpow (by positivity) hEt_le (half_pos hp1).le
          _ = (E + 1) ^ ((p - 1) / 2) * (t⁻¹) ^ ((p - 1) / 2) :=
              Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.1.le)
          _ = (E + 1) ^ ((p - 1) / 2) * t ^ (-((p - 1) / 2)) := by
              rw [Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le]
      calc C₀ * t ^ (p - 1) * Real.log (E + t⁻¹) ^ (-ν)
          ≤ C₀ * t ^ (p - 1) *
              ((m : ℝ) ^ k * ((E + 1) ^ ((p - 1) / 2) * t ^ (-((p - 1) / 2)))) :=
            mul_le_mul_of_nonneg_left
              (hlog_rpow.trans (mul_le_mul_of_nonneg_left hEt_rpow (by positivity)))
              (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ht.1.le _))
        _ = K₀ * (t ^ (p - 1) * t ^ (-((p - 1) / 2))) := by dsimp only [K₀]; ring
        _ = K₀ * t ^ ((p - 1) / 2) := by
            rw [← Real.rpow_add ht.1]
            congr 2; ring
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · change Tendsto (example2Phi p ν) (𝓝[Ici 0] 0) (𝓝 (example2Phi p ν 0))
      have hnhds : 𝓝[Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 := by
        rw [← insert_Ioi, nhdsWithin_insert]
      rw [hnhds, tendsto_sup]
      refine ⟨tendsto_pure_nhds (example2Phi p ν) 0, ?_⟩
      rw [example2Phi_zero]
      exact htend0
    · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
      · have heq : example2Phi p ν =ᶠ[𝓝 x] fBot := by
          filter_upwards [Ioo_mem_nhds hx_pos hx1] with t ht
          dsimp only [example2Phi]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.2),
            ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
        exact ((hfBot_deriv x hx_pos).continuousAt.congr_of_eventuallyEq heq).continuousWithinAt
      · refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_iff_continuous_left'_right']
        have hval1 : example2Phi p ν 1 = fTop 1 := by
          dsimp only [example2Phi]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        refine ⟨?_, ?_⟩
        · dsimp only [ContinuousWithinAt]
          have heq_lt : example2Phi p ν =ᶠ[𝓝[<] (1 : ℝ)] fBot := by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
            dsimp only [example2Phi]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.2),
              ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
          have ht_lt : Tendsto fBot (𝓝[<] 1) (𝓝 (fBot 1)) :=
            (hfBot_deriv 1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [hval1, ← hfBot_one]
          exact ht_lt.congr' heq_lt.symm
        · dsimp only [ContinuousWithinAt]
          have heq_gt : example2Phi p ν =ᶠ[𝓝[>] (1 : ℝ)] fTop := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            dsimp only [example2Phi]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht) h]
          have ht_gt : Tendsto fTop (𝓝[>] 1) (𝓝 (fTop 1)) :=
            (hfTop_deriv 1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [hval1]
          exact ht_gt.congr' heq_gt.symm
      · have heq : example2Phi p ν =ᶠ[𝓝 x] fTop := by
          filter_upwards [Ioi_mem_nhds hx1] with t ht
          dsimp only [example2Phi]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
        exact ((hfTop_deriv x hx_pos).continuousAt.congr_of_eventuallyEq heq).continuousWithinAt
  have htend_top : Tendsto (example2Phi p ν) atTop atTop := by
    set K_top := ((m : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-((p - 1) / 2))
    have hge : ∀ᶠ t in atTop, K_top * t ^ ((p - 1) / 2) ≤ example2Phi p ν t := by
      filter_upwards [eventually_ge_atTop (max E 1)] with t ht
      have ht1 : 1 ≤ t := (le_max_right E 1).trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hEt_gt1 : 1 ≤ E + t := by linarith [Real.exp_pos (1 + |ν| / (p - 1))]
      have hlog_ge1 : 1 ≤ Real.log (E + t) := by
        have h1 : 1 ≤ 1 + |ν| / (p - 1) := by
          have : 0 ≤ |ν| / (p - 1) := div_nonneg (abs_nonneg ν) hp1.le
          linarith
        exact h1.trans ((Real.log_exp _).symm.trans_le
          (Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (1 + |ν| / (p - 1))])))
      have hlog_low : ((m : ℝ) ^ k)⁻¹ * (E + t) ^ (-((p - 1) / 2)) ≤ Real.log (E + t) ^ ν := by
        have h1 : Real.log (E + t) ^ (-ν) ≤ (m : ℝ) ^ k * (E + t) ^ ((p - 1) / 2) := by
          calc Real.log (E + t) ^ (-ν)
              ≤ Real.log (E + t) ^ (k : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hlog_ge1 ((neg_le_abs ν).trans (Nat.le_ceil |ν|))
            _ = (Real.log (E + t)) ^ k := Real.rpow_natCast _ k
            _ ≤ (m : ℝ) ^ k * (E + t) ^ ((k : ℝ) / (m : ℝ)) :=
                hlog_pow_bound (E + t) k m hEt_gt1 hm_ge1
            _ ≤ (m : ℝ) ^ k * (E + t) ^ ((p - 1) / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hEt_gt1 hkm_le) (by positivity)
        have h2 := inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog_ge1) _) h1
        rw [← Real.rpow_neg (zero_lt_one.trans_le hlog_ge1).le, neg_neg,
          mul_inv, ← Real.rpow_neg (zero_lt_one.trans_le hEt_gt1).le] at h2
        exact h2
      have hEt_le_2t : E + t ≤ 2 * t := by linarith [le_max_left E 1]
      dsimp only [example2Phi, K_top]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
      calc ((m : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-((p - 1) / 2)) * t ^ ((p - 1) / 2)
          = ((m : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-((p - 1) / 2)) *
              (t ^ (-((p - 1) / 2)) * t ^ (p - 1)) := by
            rw [← Real.rpow_add ht_pos]
            congr 2; ring
        _ = ((m : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (-((p - 1) / 2)) * t ^ (-((p - 1) / 2))) *
              t ^ (p - 1) := by ring
        _ = ((m : ℝ) ^ k)⁻¹ * (2 * t) ^ (-((p - 1) / 2)) * t ^ (p - 1) := by
            rw [Real.mul_rpow zero_le_two ht_pos.le]
        _ ≤ ((m : ℝ) ^ k)⁻¹ * (E + t) ^ (-((p - 1) / 2)) * t ^ (p - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hEt_le_2t
                (neg_nonpos.mpr (half_pos hp1).le)) (by positivity))
              (Real.rpow_nonneg ht_pos.le _)
        _ ≤ Real.log (E + t) ^ ν * t ^ (p - 1) :=
            mul_le_mul_of_nonneg_right hlog_low (Real.rpow_nonneg ht_pos.le _)
        _ = t ^ (p - 1) * Real.log (E + t) ^ ν := mul_comm _ _
    have hlow_tend : Tendsto (fun t : ℝ ↦ K_top * t ^ ((p - 1) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hp1)).const_mul_atTop (by dsimp [K_top]; positivity)
    exact tendsto_atTop_mono' atTop hge hlow_tend
  refine isPhiProfile_of_strictMonoOn hmono_Ici
    ⟨fun x hx ↦ mem_Ici.mpr ?_, hmono_Ici.injOn, fun y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
    · rw [example2Phi_zero]
    · exact (example2Phi_pos ν hpos).le
  · obtain ⟨R, hR_ge, hR_gt1⟩ :=
      ((tendsto_atTop.mp htend_top y).and (eventually_gt_atTop (1 : ℝ))).exists
    have hy_mem : y ∈ Icc (example2Phi p ν 0) (example2Phi p ν R) := by
      rw [example2Phi_zero]
      exact ⟨mem_Ici.mp hy, hR_ge⟩
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc (zero_le_one.trans hR_gt1.le)
        (hcont_Ici.mono Icc_subset_Ici_self) hy_mem
    exact ⟨t, mem_Ici.mpr ht_mem.1, ht_eq⟩

end Example2Profile

section NonVacuityTheorem21

/-- Joint non-vacuity witness for `theorem_2_1`: every standing and integral hypothesis of
Theorem 2.1 (`IsKonkovSystem`, convex $\eta$, `(t2.1.1)`, `(t2.1.2)`, `IsWeakPhiSuperSol`,
`VanishesOnBoundary`, and $u \ge 0$) is simultaneously inhabited on the proper exterior domain
$\Omega = \{x \in \mathbb{R}^2 : |x| > 1\}$ with the $3$-Laplacian $\varphi(t) = t^2$. -/
theorem theorem_2_1_nonvacuous :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (φ : ℝ → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (r₀ σ : ℝ) (f g : ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsKonkovSystem 2 Ω φ F r₀ σ f g ∧
      ConvexOn ℝ (Ici (0 : ℝ)) (etaTransform φ) ∧
      IntegrableOn (targetIntegrand21 φ g) (Ioi 1) volume ∧
      ¬ IntegrableOn (thm21SourceIntegrand φ f) (Ioi r₀) volume ∧
      IsWeakPhiSuperSol Ω φ F u gradU ∧
      VanishesOnBoundary Ω u ∧
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
  let φ : ℝ → ℝ := pLaplacePhi 3
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ ‖x‖ ^ (-1 : ℝ) * |t| ^ (3 : ℝ)
  let f : ℝ → ℝ := fun r ↦ (2 * r) ^ (-1 : ℝ)
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (3 : ℝ) else 0
  have hp : (1 : ℝ) < 3 := by norm_num
  have hprof : IsPhiProfile 2 φ := isPhiProfile_pLaplacePhi hp
  have hφ_asm : Subadditive.IsAlmostSemiMultiplicative (phiInv φ) := by
    refine ⟨1, zero_lt_one, ⟨fun t ht ↦ phiInv_pos hprof ht, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
    rw [phiInv_pLaplacePhi hp (mul_pos ht₁ ht₂).le,
      phiInv_pLaplacePhi hp ht₁.le, phiInv_pLaplacePhi hp ht₂.le,
      Real.mul_rpow ht₁.le ht₂.le, one_mul]
  have hg_asm : Subadditive.IsAlmostSemiMultiplicative g := by
    refine ⟨1, zero_lt_one, ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact Real.rpow_pos_of_pos ht _
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos ht₁ ht₂) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h,
        Real.mul_rpow ht₁.le ht₂.le, one_mul]
  have hΩ_unb : IsUnboundedOpen Ω := by
    refine ⟨⟨(2 : ℝ) • EuclideanSpace.single 0 1, ?_⟩, fun R ↦ ?_⟩
    · change 1 < ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1‖
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg zero_le_two]
      norm_num
    · refine ⟨(max R 1 + 1) • EuclideanSpace.single 0 1, ?_, ?_⟩
      · change 1 < ‖(max R 1 + 1) • EuclideanSpace.single (0 : Fin 2) 1‖
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity)]
        linarith [le_max_right R 1]
      · rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith [le_max_left R 1]
  have hsys : IsKonkovSystem 2 Ω φ F 2 2 f g := by
    refine ⟨hΩ_unb, hprof, hφ_asm, fun x _ t _ ↦ by positivity, zero_lt_two, fun r hr ↦ ?_,
      one_lt_two, fun r hr t ht x hx ↦ ?_, fun r hr ↦ by positivity, ?_, fun R _ ↦ ?_,
      hg_asm, ?_, fun a b ha _ ↦ ?_⟩
    · refine ⟨r • EuclideanSpace.single 0 1, ?_, ?_⟩
      · change 1 < ‖r • EuclideanSpace.single (0 : Fin 2) 1‖
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (zero_le_two.trans hr)]
        linarith
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (zero_le_two.trans hr)]
    · rw [mem_omegaAnnulus_iff] at hx
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans (by linarith [hx.2.2])
      have hfr_le : f r ≤ ‖x‖ ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hx.2.1.le (by norm_num)
      dsimp only [F, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right hfr_le (Real.rpow_nonneg ht.le _)
    · exact ((continuousOn_const.mul continuousOn_id).rpow_const fun r hr ↦
        Or.inl (mul_pos zero_lt_two (zero_lt_two.trans hr)).ne').aestronglyMeasurable
        measurableSet_Ioi
    · refine ⟨(2 * 2 : ℝ) ^ (-1 : ℝ), ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left (mem_Icc.mp hr).1 zero_le_two) (by norm_num)
    · exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const
    · refine ⟨a ^ (3 : ℝ), b ^ (3 : ℝ), Real.rpow_pos_of_pos ha _, fun t ht ↦ ?_⟩
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_le ht.1) h]
      exact ⟨Real.rpow_le_rpow ha.le ht.1 (by norm_num),
        Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 (by norm_num)⟩
  have ht211 : IntegrableOn (targetIntegrand21 φ g) (Ioi 1) volume := by
    have heq : EqOn (fun t : ℝ ↦ t ^ (-4 / 3 : ℝ)) (targetIntegrand21 φ g) (Ioi 1) := by
      intro t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [targetIntegrand21_def]
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h,
        phiInv_pLaplacePhi hp (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
      have hdiv : t / t ^ ((3 : ℝ) * (1 / (3 - 1))) = t ^ (-1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_sub ht_pos]
        congr 1; norm_num
      rw [hdiv, etaInv_pLaplacePhi hp (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
      nth_rw 3 [← Real.rpow_one t]
      rw [← Real.rpow_sub ht_pos]
      congr 1; norm_num
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).congr_fun heq measurableSet_Ioi
  have ht212 : ¬ IntegrableOn (thm21SourceIntegrand φ f) (Ioi 2) volume := by
    intro hint
    have heq : EqOn (fun r : ℝ ↦ (2 : ℝ) ^ (-1 / 2 : ℝ) * r ^ (0 : ℝ))
        (thm21SourceIntegrand φ f) (Ioi 2) := by
      intro r hr
      have hr_pos : 0 < r := zero_lt_two.trans hr
      have hfr_pos : 0 < f r := by dsimp [f]; positivity
      rw [thm21SourceIntegrand_of_ne_zero φ f hfr_pos.ne',
        phiInv_pLaplacePhi hp (div_nonneg zero_le_one hfr_pos.le),
        etaInv_pLaplacePhi hp (by positivity), etaTransform_pLaplacePhi hp (by positivity)]
      dsimp only [f]
      rw [one_div, Real.rpow_neg (by positivity), inv_inv,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        Real.mul_rpow zero_le_two hr_pos.le]
      have hexp : (1 : ℝ) * (1 / ((3 : ℝ) - 1) * (((3 : ℝ) - 1) / 3)) = 1 / 3 := by norm_num
      rw [hexp]
      have hr_div : r / ((2 : ℝ) ^ (1 / 3 : ℝ) * r ^ (1 / 3 : ℝ)) =
          (2 : ℝ) ^ (-1 / 3 : ℝ) * r ^ (2 / 3 : ℝ) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hr_pos.le]
        nth_rw 1 [← Real.rpow_one r]
        have hsum : r ^ (1 : ℝ) * r ^ (-(1 / 3 : ℝ)) = r ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hr_pos]; congr 1; norm_num
        calc r ^ (1 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * r ^ (-(1 / 3 : ℝ)))
            = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (r ^ (1 : ℝ) * r ^ (-(1 / 3 : ℝ))) := by ring
          _ = (2 : ℝ) ^ (-1 / 3 : ℝ) * r ^ (2 / 3 : ℝ) := by rw [hsum]; norm_num
      rw [hr_div, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hr_pos.le]
      have h3 : (-1 / 3 : ℝ) * (3 / (3 - 1)) = -1 / 2 := by norm_num
      have h4 : (2 / 3 : ℝ) * (3 / (3 - 1)) = 1 := by norm_num
      rw [h3, h4, Real.rpow_one, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ hr_pos.ne']
    have hint_mul : IntegrableOn
        (fun r : ℝ ↦ ((2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹ * ((2 : ℝ) ^ (-1 / 2 : ℝ) * r ^ (0 : ℝ)))
        (Ioi 2) volume :=
      (hint.congr_fun heq.symm measurableSet_Ioi).const_mul ((2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹
    have hint0 : IntegrableOn (fun r : ℝ ↦ r ^ (0 : ℝ)) (Ioi 2) volume :=
      hint_mul.congr_fun
        (fun r _ ↦ by
          dsimp only; rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos zero_lt_two _).ne'])
        measurableSet_Ioi
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (by norm_num) hint0
  have hzero_sol : IsWeakPhiSuperSol Ω φ F 0 0 := by
    refine ⟨fun r _ ↦ ⟨0,
      by rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _,
      by rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _⟩,
      fun r _ ↦ MemLp.zero, fun r _ ↦ ?_, fun r _ ↦ ?_, fun ψ _ _ ↦ ?_⟩
    · simp only [F, Pi.zero_apply, abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), mul_zero]
      exact MemLp.zero
    · simp only [φ, pLaplacePhi, Pi.zero_apply, norm_zero,
        Real.zero_rpow (by norm_num : (3 - 1 : ℝ) ≠ 0), mul_zero]
      exact MemLp.zero
    · simp [F]
  have hbdry : VanishesOnBoundary Ω 0 := fun γ _ _ ↦
    ⟨0, by
      rw [ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
      exact (Lp.coeFn_zero ℝ 1 _).trans (.of_forall fun _ ↦ by simp)⟩
  exact ⟨Ω, φ, F, 2, 2, f, g, 0, 0, hsys, convexOn_etaTransform_pLaplacePhi hp,
    ht211, ht212, hzero_sol, hbdry, .of_forall fun _ ↦ le_rfl⟩

end NonVacuityTheorem21

end Papers.arxiv_2212_13493
