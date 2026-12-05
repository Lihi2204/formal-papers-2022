module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Formal Composition and Perturbative System Definitions

Formal power series composition (`formalComposeCoeff`, `formalComposeLower`) and Definitions 1–3
of `arXiv:2201.04526v4` (`project.tex`, Section 1.0–1.1): singularly perturbed systems on
`X × S × Y`, formal perturbative solutions, and regular points.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section FormalComposition

/-- The `n`-th `ℏ`-coefficient of the formal composition
`F̂(x, ℏ, ∑_j f_j(x) ℏ^j) = ∑_{k ≥ 0} F_k(x, ∑_j f_j(x) ℏ^j) ℏ^k`, computed coordinate-free
via iterated derivatives at `h = 0`. -/
noncomputable def formalComposeCoeff {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f : ℕ → ℂ → (Fin N → ℂ)) (n : ℕ) (x : ℂ) :
    Fin N → ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n - k).factorial : ℂ)⁻¹ •
      iteratedDeriv (n - k)
        (fun h : ℂ ↦ F k (x, ∑ j ∈ Finset.range (n - k + 1), h ^ j • f j x)) 0

/-- Definitional unfolding of `formalComposeCoeff`. -/
theorem formalComposeCoeff_def {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f : ℕ → ℂ → (Fin N → ℂ)) (n : ℕ) (x : ℂ) :
    formalComposeCoeff F f n x =
      ∑ k ∈ Finset.range (n + 1),
        ((n - k).factorial : ℂ)⁻¹ •
          iteratedDeriv (n - k)
            (fun h : ℂ ↦ F k (x, ∑ j ∈ Finset.range (n - k + 1), h ^ j • f j x)) 0 := by
  rfl

@[simp, grind =]
theorem formalComposeCoeff_zero {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f : ℕ → ℂ → (Fin N → ℂ)) (x : ℂ) :
    formalComposeCoeff F f 0 x = F 0 (x, f 0 x) := by
  rw [formalComposeCoeff_def]
  simp

/-- `formalComposeCoeff F f n x` depends only on the coefficients `f j x` for `j ≤ n`. -/
theorem formalComposeCoeff_congr_upto {N : ℕ}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {f g : ℕ → ℂ → (Fin N → ℂ)} {n : ℕ} {x : ℂ}
    (hfg : ∀ j ≤ n, f j x = g j x) :
    formalComposeCoeff F f n x = formalComposeCoeff F g n x := by
  rw [formalComposeCoeff_def, formalComposeCoeff_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 2
  ext h i
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hfg j (by omega)]

/-- The lower-order part of `formalComposeCoeff F f (n + 1) x`, which depends only on
`f 0 x, ..., f n x` and equals `formalComposeCoeff F f (n + 1) x` when the `(n + 1)`-th
coefficient is set to `0`. -/
noncomputable def formalComposeLower {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f : ℕ → ℂ → (Fin N → ℂ)) (m : ℕ) (x : ℂ) :
    Fin N → ℂ :=
  ((m.factorial : ℂ)⁻¹ •
      iteratedDeriv m (fun h : ℂ ↦ F 0 (x, ∑ j ∈ Finset.range m, h ^ j • f j x)) 0) +
    ∑ k ∈ Finset.range m,
      ((m - (k + 1)).factorial : ℂ)⁻¹ •
        iteratedDeriv (m - (k + 1))
          (fun h : ℂ ↦ F (k + 1) (x, ∑ j ∈ Finset.range (m - (k + 1) + 1), h ^ j • f j x)) 0

/-- Definitional unfolding of `formalComposeLower`. -/
theorem formalComposeLower_def {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f : ℕ → ℂ → (Fin N → ℂ)) (m : ℕ) (x : ℂ) :
    formalComposeLower F f m x =
      ((m.factorial : ℂ)⁻¹ •
          iteratedDeriv m (fun h : ℂ ↦ F 0 (x, ∑ j ∈ Finset.range m, h ^ j • f j x)) 0) +
        ∑ k ∈ Finset.range m,
          ((m - (k + 1)).factorial : ℂ)⁻¹ •
            iteratedDeriv (m - (k + 1))
              (fun h : ℂ ↦ F (k + 1) (x, ∑ j ∈ Finset.range (m - (k + 1) + 1), h ^ j • f j x))
              0 := by
  rfl

/-- `formalComposeLower F f (n + 1) x` depends only on `f 0 x, ..., f n x`. -/
theorem formalComposeLower_congr_upto {N : ℕ}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {f g : ℕ → ℂ → (Fin N → ℂ)} {n : ℕ} {x : ℂ}
    (hfg : ∀ j ≤ n, f j x = g j x) :
    formalComposeLower F f (n + 1) x = formalComposeLower F g (n + 1) x := by
  rw [formalComposeLower_def, formalComposeLower_def]
  congr 1
  · congr 2
    ext h i
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hfg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 2
    ext h i
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ n + 1 - (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hfg j (by omega)]

/-- If `g : ℂ → E` is analytic at `0` and `g(h) = o(h^m)` as `h → 0`, then
`iteratedDeriv m g 0 = 0`. -/
private theorem iteratedDeriv_eq_zero_of_isLittleO_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {m : ℕ} (hg : AnalyticAt ℂ g 0)
    (ho : g =o[𝓝 0] fun h : ℂ ↦ h ^ m) :
    iteratedDeriv m g 0 = 0 := by
  have hord : ((m + 1 : ℕ) : ENat) ≤ analyticOrderAt g 0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp (hk ▸ hlt))
    obtain ⟨φ, hφ_an, hφ0, hfg⟩ := (hg.analyticOrderAt_eq_natCast).mp hk.symm
    have hnorm : 0 < ‖φ 0‖ := norm_pos_iff.mpr hφ0
    have hpos_ev : ∀ᶠ h in 𝓝 (0 : ℂ), ‖φ 0‖ / 2 ≤ ‖φ h‖ :=
      hφ_an.continuousAt.norm.eventually (Ici_mem_nhds (half_lt_self hnorm))
    have hsmall : ∀ᶠ h in 𝓝 (0 : ℂ), ‖h‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with h hh
      simpa [Metric.mem_closedBall, dist_zero_right] using hh
    have hbound := ho.bound (half_pos (half_pos hnorm))
    have hzero_nhds : {h : ℂ | h = 0} ∈ 𝓝 (0 : ℂ) := by
      filter_upwards [hfg, hpos_ev, hsmall, hbound] with h hEq hφh h1 hb
      by_contra hne
      have hg_eq : g h = h ^ k • φ h := by simpa using hEq
      have hpow_le : ‖h‖ ^ m ≤ ‖h‖ ^ k := pow_le_pow_of_le_one (norm_nonneg h) h1 hkm
      have hpow_pos : 0 < ‖h‖ ^ k := pow_pos (norm_pos_iff.mpr hne) k
      have h1' : (‖φ 0‖ / 2) * ‖h‖ ^ k ≤ ‖g h‖ := by
        rw [hg_eq, norm_smul, norm_pow, mul_comm (‖h‖ ^ k)]
        exact mul_le_mul_of_nonneg_right hφh (pow_nonneg (norm_nonneg h) k)
      have h2' : ‖g h‖ ≤ (‖φ 0‖ / 2 / 2) * ‖h‖ ^ k :=
        hb.trans (by rw [norm_pow]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity))
      nlinarith
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hzero_nhds
    have hval : ((δ / 2 : ℝ) : ℂ) = 0 := hball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith)
    have hval' : δ / 2 = 0 := by exact_mod_cast hval
    linarith
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mp hord m (Nat.lt_succ_self m)

/-- Coordinate-free perturbation lemma: for `G : ℂ^N → ℂ^N` analytic at `P 0` and `P : ℂ → ℂ^N`
analytic at `0`, adding `h^m • v` (`m ≥ 1`) shifts the `m`-th Taylor coefficient of `G ∘ P`
by `(fderiv ℂ G (P 0)) v`. -/
private theorem inv_factorial_iteratedDeriv_comp_add_pow {N : ℕ}
    {G : (Fin N → ℂ) → (Fin N → ℂ)} {P : ℂ → (Fin N → ℂ)}
    (hG_an : AnalyticAt ℂ G (P 0)) (hP : AnalyticAt ℂ P 0) (v : Fin N → ℂ) {m : ℕ} (hm : 0 < m) :
    ((m.factorial : ℂ)⁻¹ • iteratedDeriv m (fun h : ℂ ↦ G (P h + h ^ m • v)) 0) =
      fderiv ℂ G (P 0) v + ((m.factorial : ℂ)⁻¹ • iteratedDeriv m (fun h : ℂ ↦ G (P h)) 0) := by
  have hL_an : AnalyticAt ℂ (fun h : ℂ ↦ G (P h + h ^ m • v)) 0 :=
    hG_an.comp_of_eq (hP.add ((analyticAt_id.pow m).smul analyticAt_const))
      (by simp [zero_pow hm.ne'])
  have hR_an : AnalyticAt ℂ (fun h : ℂ ↦ G (P h)) 0 := hG_an.comp_of_eq hP rfl
  have hlin_an : AnalyticAt ℂ (fun h : ℂ ↦ h ^ m • fderiv ℂ G (P 0) v) 0 :=
    (analyticAt_id.pow m).smul analyticAt_const
  let g : ℂ → (Fin N → ℂ) :=
    fun h ↦ G (P h + h ^ m • v) - G (P h) - h ^ m • fderiv ℂ G (P 0) v
  have hg_an : AnalyticAt ℂ g 0 := (hL_an.sub hR_an).sub hlin_an
  have hPair_tendsto :
      Tendsto (fun h : ℂ ↦ (P h + h ^ m • v, P h)) (𝓝 0) (𝓝 (P 0, P 0)) := by
    have hpow : Tendsto (fun h : ℂ ↦ h ^ m • v) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun h : ℂ ↦ h ^ m • v) 0 :=
        ((continuous_pow m).smul continuous_const).continuousAt
      simpa [zero_pow hm.ne'] using hc.tendsto
    exact (by simpa using hP.continuousAt.tendsto.add hpow :
      Tendsto (fun h : ℂ ↦ P h + h ^ m • v) (𝓝 0) (𝓝 (P 0))).prodMk_nhds hP.continuousAt.tendsto
  have hgo : g =o[𝓝 0] fun h : ℂ ↦ h ^ m := by
    have ho_diff := hG_an.hasStrictFDerivAt.isLittleO.comp_tendsto hPair_tendsto
    have h1 : g =o[𝓝 0] fun h : ℂ ↦ h ^ m • v := by
      have hEq : g = fun h ↦ G (P h + h ^ m • v) - G (P h) - fderiv ℂ G (P 0) (h ^ m • v) := by
        ext h i
        simp [g, map_smul]
      rw [hEq]
      simpa [Function.comp_def, add_sub_cancel_left] using ho_diff
    exact h1.trans_isBigO (Asymptotics.IsBigO.of_bound ‖v‖ (Filter.Eventually.of_forall fun h ↦ by
      rw [norm_smul, mul_comm]))
  have hg_zero : iteratedDeriv m g 0 = 0 := iteratedDeriv_eq_zero_of_isLittleO_pow hg_an hgo
  have hcdL : ContDiffAt ℂ m (fun h : ℂ ↦ G (P h + h ^ m • v)) 0 := hL_an.contDiffAt.of_le le_top
  have hcdR : ContDiffAt ℂ m (fun h : ℂ ↦ G (P h)) 0 := hR_an.contDiffAt.of_le le_top
  have hcdLin : ContDiffAt ℂ m (fun h : ℂ ↦ h ^ m • fderiv ℂ G (P 0) v) 0 :=
    hlin_an.contDiffAt.of_le le_top
  have hlin_deriv :
      iteratedDeriv m (fun h : ℂ ↦ h ^ m • fderiv ℂ G (P 0) v) 0 =
        (m.factorial : ℂ) • fderiv ℂ G (P 0) v := by
    rw [iteratedDeriv_smul_const ((analyticAt_id.pow m).contDiffAt.of_le le_top),
      iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  have hsub_deriv :
      iteratedDeriv m g 0 =
        iteratedDeriv m (fun h : ℂ ↦ G (P h + h ^ m • v)) 0 -
          iteratedDeriv m (fun h : ℂ ↦ G (P h)) 0 -
          (m.factorial : ℂ) • fderiv ℂ G (P 0) v := by
    have h1 := iteratedDeriv_sub (hcdL.sub hcdR) hcdLin
    have h2 := iteratedDeriv_sub hcdL hcdR
    change iteratedDeriv m
      ((fun h : ℂ ↦ G (P h + h ^ m • v) - G (P h)) -
        fun h : ℂ ↦ h ^ m • fderiv ℂ G (P 0) v) 0 = _
    rw [h1, hlin_deriv]
    congr 1
  rw [hg_zero] at hsub_deriv
  have heq :
      iteratedDeriv m (fun h : ℂ ↦ G (P h + h ^ m • v)) 0 =
        (m.factorial : ℂ) • fderiv ℂ G (P 0) v + iteratedDeriv m (fun h : ℂ ↦ G (P h)) 0 := by
    rw [← sub_eq_zero.mp hsub_deriv.symm, sub_add_cancel]
  rw [heq, smul_add, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    one_smul]

/-- **Linearization splitting of `formalComposeCoeff`**: whenever `Y` is open, `F k` is
holomorphic on `X ×ˢ Y`, `x ∈ X`, and `f 0 x ∈ Y`, the `(n + 1)`-th composition coefficient
splits linearly in `f (n + 1) x` as
`formalComposeCoeff F f (n + 1) x = fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x) (f (n + 1) x) +
formalComposeLower F f (n + 1) x`. -/
theorem formalComposeCoeff_succ_eq_fderiv_add {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hY : IsOpen Y) {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y))
    (f : ℕ → ℂ → (Fin N → ℂ)) (n : ℕ) {x : ℂ} (hx : x ∈ X) (hf0 : f 0 x ∈ Y) :
    formalComposeCoeff F f (n + 1) x =
      fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x) (f (n + 1) x) +
        formalComposeLower F f (n + 1) x := by
  rw [formalComposeCoeff_def, formalComposeLower_def, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [add_comm _ (((n + 1).factorial : ℂ)⁻¹ • _), ← add_assoc]
  congr 1
  have hG : DifferentiableOn ℂ (fun y : Fin N → ℂ ↦ F 0 (x, y)) Y :=
    (hF 0).comp ((differentiableOn_const x).prodMk differentiableOn_id) fun _ hy ↦ ⟨hx, hy⟩
  let P : ℂ → (Fin N → ℂ) := fun h ↦ ∑ j ∈ Finset.range (n + 1), h ^ j • f j x
  have hP_an : AnalyticAt ℂ P 0 :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).smul analyticAt_const
  have hP0 : P 0 = f 0 x := by
    simp only [P, Finset.sum_range_succ', pow_zero, one_smul]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (Nat.succ_ne_zero j), zero_smul], zero_add]
  have hG_an : AnalyticAt ℂ (fun y : Fin N → ℂ ↦ F 0 (x, y)) (P 0) :=
    hG.analyticAt_of_finiteDimensional (hY.mem_nhds (hP0.symm ▸ hf0))
  have hsplit := inv_factorial_iteratedDeriv_comp_add_pow hG_an hP_an (f (n + 1) x) (Nat.succ_pos n)
  rw [hP0] at hsplit
  have heq :
      (fun h : ℂ ↦ F 0 (x, ∑ j ∈ Finset.range (n + 1 + 1), h ^ j • f j x)) =
        fun h : ℂ ↦ F 0 (x, P h + h ^ (n + 1) • f (n + 1) x) := by
    ext h i
    simp [P, Finset.sum_range_succ]
  rw [heq]
  exact hsplit

/-- Parametric holomorphy of `x ↦ iteratedDeriv m (fun h ↦ G (x, ∑_{j < d} h^j • f j x)) 0`
on an open set `X₀ ⊆ X` with `f 0 x ∈ Y` via Cauchy's integral formula on a small circle around
`0`. -/
private theorem differentiableOn_iteratedDeriv_poly_comp {N : ℕ} {X X₀ : Set ℂ}
    {Y : Set (Fin N → ℂ)} (hX : IsOpen X) (hX₀ : IsOpen X₀) (hY : IsOpen Y) (hsub : X₀ ⊆ X)
    {G : ℂ × (Fin N → ℂ) → (Fin N → ℂ)} (hG : DifferentiableOn ℂ G (X ×ˢ Y))
    {f : ℕ → ℂ → (Fin N → ℂ)} (m d : ℕ) (hd : 0 < d)
    (hf : ∀ j < d, DifferentiableOn ℂ (f j) X₀) (hf0 : ∀ x ∈ X₀, f 0 x ∈ Y) :
    DifferentiableOn ℂ
      (fun x : ℂ ↦ iteratedDeriv m (fun h : ℂ ↦ G (x, ∑ j ∈ Finset.range d, h ^ j • f j x)) 0)
      X₀ := by
  intro x₀ hx₀
  let P : ℂ × ℂ → (Fin N → ℂ) := fun p ↦ ∑ j ∈ Finset.range d, p.2 ^ j • f j p.1
  let Φ : ℂ × ℂ → (Fin N → ℂ) := fun p ↦ G (p.1, P p)
  have hP_an : ∀ p ∈ X₀ ×ˢ (Set.univ : Set ℂ), AnalyticAt ℂ P p := by
    rintro ⟨x, h⟩ ⟨hx, _⟩
    exact Finset.analyticAt_fun_sum _ fun j hj ↦
      (analyticAt_snd.pow j).smul
        (((hf j (Finset.mem_range.mp hj)).analyticAt (hX₀.mem_nhds hx)).comp_of_eq
          analyticAt_fst rfl)
  have hP0 : P (x₀, 0) = f 0 x₀ := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [P, Finset.sum_range_succ', pow_zero, one_smul]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (Nat.succ_ne_zero j), zero_smul], zero_add]
  have hP_cont : ContinuousAt P (x₀, 0) := (hP_an (x₀, 0) ⟨hx₀, trivial⟩).continuousAt
  have hnhds : P ⁻¹' Y ∈ 𝓝 (x₀, (0 : ℂ)) :=
    hP_cont.preimage_mem_nhds (hY.mem_nhds (hP0.symm ▸ hf0 x₀ hx₀))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hnhds
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hX₀.mem_nhds hx₀) hU₁)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
  let R : ℝ := r₂ / 2
  have hR_pos : 0 < R := half_pos hr₂
  have hΦ_an_box : ∀ x ∈ Metric.ball x₀ r₁, ∀ h ∈ Metric.closedBall (0 : ℂ) R,
      AnalyticAt ℂ Φ (x, h) := by
    intro x hx h hh
    have hx_X₀ : x ∈ X₀ := (hr₁_sub hx).1
    have hx_U₁ : x ∈ U₁ := (hr₁_sub hx).2
    have hh_U₂ : h ∈ U₂ := hr₂_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖h‖ ≤ r₂ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right, R] using hh
      linarith)
    have hP_mem : P (x, h) ∈ Y := hU_sub ⟨hx_U₁, hh_U₂⟩
    have hG_an : AnalyticAt ℂ G (x, P (x, h)) :=
      hG.analyticAt_of_finiteDimensional ((hX.prod hY).mem_nhds ⟨hsub hx_X₀, hP_mem⟩)
    exact hG_an.comp_of_eq (analyticAt_fst.prod (hP_an (x, h) ⟨hx_X₀, trivial⟩)) rfl
  have hInt_an :
      AnalyticAt ℂ
        (fun x : ℂ ↦ ∮ ζ in C((0 : ℂ), R), (1 / (ζ - 0) ^ (m + 1)) • Φ (x, ζ)) x₀ := by
    refine TauCeti.analyticAt_circleIntegral (V := ℂ) (E := Fin N → ℂ)
      (f := fun p : ℂ × ℂ ↦ (1 / (p.2 - 0) ^ (m + 1)) • Φ p) (c := 0) (R := R) fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = R := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at hζ
      exact hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm ▸ hR_pos.ne')
    have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, hζ_norm]
    exact (analyticAt_const.div ((analyticAt_snd.sub analyticAt_const).pow (m + 1))
      (pow_ne_zero (m + 1) (by simpa using hζ0))).smul
        (hΦ_an_box x₀ (Metric.mem_ball_self hr₁) ζ hζ_cb)
  let c₀ : ℂ := (m.factorial : ℂ) / (2 * Real.pi * Complex.I)
  have hscaled_an :
      AnalyticAt ℂ
        (fun x : ℂ ↦ c₀ • ∮ ζ in C((0 : ℂ), R), (1 / (ζ - 0) ^ (m + 1)) • Φ (x, ζ)) x₀ :=
    ((c₀ • ContinuousLinearMap.id ℂ (Fin N → ℂ)).analyticAt _).comp hInt_an
  have hev :
      (fun x : ℂ ↦ c₀ • ∮ ζ in C((0 : ℂ), R), (1 / (ζ - 0) ^ (m + 1)) • Φ (x, ζ))
        =ᶠ[𝓝 x₀]
        fun x : ℂ ↦ iteratedDeriv m (fun h : ℂ ↦ G (x, ∑ j ∈ Finset.range d, h ^ j • f j x)) 0 := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr₁] with x hx
    have hslice : DifferentiableOn ℂ (fun h : ℂ ↦ Φ (x, h)) (Metric.closedBall (0 : ℂ) R) := by
      intro h hh
      exact ((hΦ_an_box x hx h hh).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    rw [hslice.circleIntegral_one_div_sub_center_pow_smul hR_pos m, smul_smul]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hcancel : c₀ * (2 * Real.pi * Complex.I / (m.factorial : ℂ)) = 1 := by
      simp only [c₀]
      field_simp
    rw [hcancel, one_smul]
  exact (hscaled_an.congr hev).differentiableAt.differentiableWithinAt

/-- `formalComposeLower F f (n + 1)` is holomorphic on an open set `X₀ ⊆ X` whenever `Y` is open,
`F k` is holomorphic on `X ×ˢ Y`, `f 0, ..., f n` are holomorphic on `X₀`, and `f 0` maps `X₀`
into `Y`. -/
theorem differentiableOn_formalComposeLower {N : ℕ} {X X₀ : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hX₀ : IsOpen X₀) (hY : IsOpen Y) (hsub : X₀ ⊆ X)
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y))
    {f : ℕ → ℂ → (Fin N → ℂ)} {n : ℕ}
    (hf : ∀ j ≤ n, DifferentiableOn ℂ (f j) X₀) (hf0 : ∀ x ∈ X₀, f 0 x ∈ Y) :
    DifferentiableOn ℂ (formalComposeLower F f (n + 1)) X₀ := by
  have heq :
      formalComposeLower F f (n + 1) =
        fun x ↦
          (((n + 1).factorial : ℂ)⁻¹ •
              iteratedDeriv (n + 1)
                (fun h : ℂ ↦ F 0 (x, ∑ j ∈ Finset.range (n + 1), h ^ j • f j x)) 0) +
            ∑ k ∈ Finset.range (n + 1),
              ((n + 1 - (k + 1)).factorial : ℂ)⁻¹ •
                iteratedDeriv (n + 1 - (k + 1))
                  (fun h : ℂ ↦
                    F (k + 1) (x, ∑ j ∈ Finset.range (n + 1 - (k + 1) + 1), h ^ j • f j x)) 0 := by
    ext x i
    rw [formalComposeLower_def]
  rw [heq]
  refine DifferentiableOn.add ?_ ?_
  · exact (differentiableOn_iteratedDeriv_poly_comp hX hX₀ hY hsub (hF 0) (n + 1) (n + 1)
      (Nat.succ_pos n) (fun j hj ↦ hf j (Nat.lt_succ_iff.mp hj)) hf0).const_smul
        (((n + 1).factorial : ℂ)⁻¹)
  · refine DifferentiableOn.fun_sum fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (differentiableOn_iteratedDeriv_poly_comp hX hX₀ hY hsub (hF (k + 1))
      (n + 1 - (k + 1)) (n + 1 - (k + 1) + 1) (Nat.succ_pos _)
      (fun j hj ↦ hf j (by omega)) hf0).const_smul (((n + 1 - (k + 1)).factorial : ℂ)⁻¹)

/-- The partial Jacobian `x ↦ fderiv ℂ (fun y ↦ F₀ (x, y)) (f₀ x)` is holomorphic on `X₀` when
`F₀` is holomorphic on `X ×ˢ Y` and `f₀` is holomorphic on `X₀` taking values in `Y`. -/
theorem differentiableOn_partialJacobian {N : ℕ} {X X₀ : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hX₀ : IsOpen X₀) (hY : IsOpen Y) (hsub : X₀ ⊆ X)
    {F₀ : ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF₀ : DifferentiableOn ℂ F₀ (X ×ˢ Y))
    {f₀ : ℂ → (Fin N → ℂ)} (hf₀ : DifferentiableOn ℂ f₀ X₀) (hf₀_mem : ∀ x ∈ X₀, f₀ x ∈ Y) :
    DifferentiableOn ℂ (fun x ↦ fderiv ℂ (fun y ↦ F₀ (x, y)) (f₀ x)) X₀ := by
  have heq : ∀ x ∈ X₀,
      fderiv ℂ (fun y ↦ F₀ (x, y)) (f₀ x) =
        (fderiv ℂ F₀ (x, f₀ x)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ)) := by
    intro x hx
    have hdiff : DifferentiableAt ℂ F₀ (x, f₀ x) :=
      hF₀.differentiableAt ((hX.prod hY).mem_nhds ⟨hsub hx, hf₀_mem x hx⟩)
    have hcomp : HasFDerivAt (fun y : Fin N → ℂ ↦ F₀ (x, y))
        ((fderiv ℂ F₀ (x, f₀ x)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ))) (f₀ x) := by
      simpa using hdiff.hasFDerivAt.comp (f₀ x) (hasFDerivAt_prodMk_right x (f₀ x))
    exact hcomp.fderiv
  refine DifferentiableOn.congr (fun x hx ↦ ?_) heq
  have hF_an : AnalyticAt ℂ F₀ (x, f₀ x) :=
    hF₀.analyticAt_of_finiteDimensional ((hX.prod hY).mem_nhds ⟨hsub hx, hf₀_mem x hx⟩)
  have hf_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (z, f₀ z)) x :=
    differentiableAt_id.prodMk (hf₀.differentiableAt (hX₀.mem_nhds hx))
  let post : ((ℂ × (Fin N → ℂ)) →L[ℂ] (Fin N → ℂ)) →L[ℂ]
      ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) :=
    (ContinuousLinearMap.compL ℂ (Fin N → ℂ) (ℂ × (Fin N → ℂ)) (Fin N → ℂ)).flip
      (ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ))
  exact (post.differentiableAt.comp x
    (hF_an.fderiv.differentiableAt.comp x hf_diff)).differentiableWithinAt

end FormalComposition

section SystemsAndFormalSolutions

/-- Predicate expressing that `F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)` admits the formal power
series `∑_{k=0}^∞ F k (x, y) ℏ^k` as its asymptotic expansion as `ℏ → 0` in `S \ {0}`, locally
uniformly in `(x, y) ∈ X ×ˢ Y` (Definition 1, `project.tex:153-172`). -/
@[expose]
def HasLocallyUniformAsymptoticExpansion {N : ℕ} (X S : Set ℂ) (Y : Set (Fin N → ℂ))
    (F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) : Prop :=
  ∀ x₀ ∈ X, ∀ y₀ ∈ Y,
    ∃ W_x : Set ℂ, ∃ W_y : Set (Fin N → ℂ),
      IsOpen W_x ∧ IsOpen W_y ∧ W_x ⊆ X ∧ W_y ⊆ Y ∧ x₀ ∈ W_x ∧ y₀ ∈ W_y ∧
      ∀ n : ℕ, ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ W_x, ∀ y ∈ W_y, ∀ h ∈ S \ {0}, ‖h‖ < δ →
          ‖F_an (x, h, y) - ∑ k ∈ Finset.range n, h ^ k • F k (x, y)‖ ≤ C * ‖h‖ ^ n

/-- Characterization of `HasLocallyUniformAsymptoticExpansion`. -/
theorem hasLocallyUniformAsymptoticExpansion_iff {N : ℕ} {X S : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} :
    HasLocallyUniformAsymptoticExpansion X S Y F_an F ↔
      ∀ x₀ ∈ X, ∀ y₀ ∈ Y,
        ∃ W_x : Set ℂ, ∃ W_y : Set (Fin N → ℂ),
          IsOpen W_x ∧ IsOpen W_y ∧ W_x ⊆ X ∧ W_y ⊆ Y ∧ x₀ ∈ W_x ∧ y₀ ∈ W_y ∧
          ∀ n : ℕ, ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ),
            ∀ x ∈ W_x, ∀ y ∈ W_y, ∀ h ∈ S \ {0}, ‖h‖ < δ →
              ‖F_an (x, h, y) - ∑ k ∈ Finset.range n, h ^ k • F k (x, y)‖ ≤ C * ‖h‖ ^ n :=
  Iff.rfl

/-- Uniqueness of locally uniform asymptotic expansion coefficients along any set `S ⊆ ℂ`
accumulating at `0`: if `F_an` admits both `F` and `G` as locally uniform asymptotic expansions
on `X ×ˢ Y` along `S \ {0}`, then `F = G` on `X ×ˢ Y`. -/
theorem HasLocallyUniformAsymptoticExpansion.eqOn {N : ℕ} {X S : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hS : (0 : ℂ) ∈ closure (S \ {0}))
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {F G : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF : HasLocallyUniformAsymptoticExpansion X S Y F_an F)
    (hG : HasLocallyUniformAsymptoticExpansion X S Y F_an G) :
    ∀ n : ℕ, ∀ x ∈ X, ∀ y ∈ Y, F n (x, y) = G n (x, y) := by
  intro n x hx y hy
  obtain ⟨W_x1, W_y1, _, _, _, _, hx1, hy1, hbd1⟩ := hF x hx y hy
  obtain ⟨W_x2, W_y2, _, _, _, _, hx2, hy2, hbd2⟩ := hG x hx y hy
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨C₁, hC₁, δ₁, hδ₁, h1⟩ := hbd1 (n + 1)
    obtain ⟨C₂, hC₂, δ₂, hδ₂, h2⟩ := hbd2 (n + 1)
    have hnorm_zero : ‖G n (x, y) - F n (x, y)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      push Not at hpos
      have hC_pos : 0 < C₁ + C₂ := add_pos hC₁ hC₂
      let ε : ℝ := min (min δ₁ δ₂) (‖G n (x, y) - F n (x, y)‖ / (2 * (C₁ + C₂)))
      have hε_pos : 0 < ε := lt_min (lt_min hδ₁ hδ₂) (by positivity)
      obtain ⟨h, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp hS ε hε_pos
      have hh_norm : ‖h‖ < ε := by simpa [dist_zero_left] using hh_dist
      have hh1 : ‖h‖ < δ₁ := hh_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hh2 : ‖h‖ < δ₂ := hh_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hh3 : ‖h‖ < ‖G n (x, y) - F n (x, y)‖ / (2 * (C₁ + C₂)) :=
        hh_norm.trans_le (min_le_right _ _)
      have hprev :
          (∑ k ∈ Finset.range n, h ^ k • F k (x, y)) =
            ∑ k ∈ Finset.range n, h ^ k • G k (x, y) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      have hrew :
          h ^ n • (G n (x, y) - F n (x, y)) =
            (F_an (x, h, y) - ∑ k ∈ Finset.range (n + 1), h ^ k • F k (x, y)) -
              (F_an (x, h, y) - ∑ k ∈ Finset.range (n + 1), h ^ k • G k (x, y)) := by
        ext i
        simp only [Finset.sum_range_succ, hprev, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      have hbound : ‖h ^ n • (G n (x, y) - F n (x, y))‖ ≤ (C₁ + C₂) * ‖h‖ ^ (n + 1) := by
        rw [hrew]
        calc ‖(F_an (x, h, y) - ∑ k ∈ Finset.range (n + 1), h ^ k • F k (x, y)) -
                (F_an (x, h, y) - ∑ k ∈ Finset.range (n + 1), h ^ k • G k (x, y))‖
            ≤ ‖F_an (x, h, y) - ∑ k ∈ Finset.range (n + 1), h ^ k • F k (x, y)‖ +
                ‖F_an (x, h, y) - ∑ k ∈ Finset.range (n + 1), h ^ k • G k (x, y)‖ :=
              norm_sub_le _ _
          _ ≤ C₁ * ‖h‖ ^ (n + 1) + C₂ * ‖h‖ ^ (n + 1) :=
              add_le_add (h1 x hx1 y hy1 h hh_mem hh1) (h2 x hx2 y hy2 h hh_mem hh2)
          _ = (C₁ + C₂) * ‖h‖ ^ (n + 1) := by ring
      have hpow_pos : 0 < ‖h‖ ^ n := pow_pos (norm_pos_iff.mpr hh_mem.2) n
      rw [norm_smul, norm_pow, pow_succ] at hbound
      have hle : ‖G n (x, y) - F n (x, y)‖ ≤ (C₁ + C₂) * ‖h‖ :=
        le_of_mul_le_mul_left (hbound.trans_eq (by ring)) hpow_pos
      have hlt : (C₁ + C₂) * ‖h‖ < ‖G n (x, y) - F n (x, y)‖ / 2 := by
        have := mul_lt_mul_of_pos_left hh3 hC_pos
        have heq : (C₁ + C₂) * (‖G n (x, y) - F n (x, y)‖ / (2 * (C₁ + C₂))) =
            ‖G n (x, y) - F n (x, y)‖ / 2 := by
          field_simp [hC_pos.ne']
        exact heq ▸ this
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- Predicate for a singularly perturbed holomorphic differential system `ℏ ∂_x f = F(x, ℏ, f)`
on `X × S × Y` admitting a locally uniform asymptotic expansion `F_an ~ ∑_k F_k ℏ^k` with
holomorphic coefficients on `X ×ˢ Y` (Definition 1, ,
). -/
@[expose]
def IsSingularlyPerturbedSystem {N : ℕ} (X S : Set ℂ) (Y : Set (Fin N → ℂ))
    (F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) : Prop :=
  IsOpen X ∧ IsOpen Y ∧ IsOpen S ∧ (0 : ℂ) ∈ closure (S \ {0}) ∧
    DifferentiableOn ℂ F_an (X ×ˢ (S ×ˢ Y)) ∧
    (∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y)) ∧
    HasLocallyUniformAsymptoticExpansion X S Y F_an F

/-- Characterization of `IsSingularlyPerturbedSystem`. -/
theorem isSingularlyPerturbedSystem_iff {N : ℕ} {X S : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} :
    IsSingularlyPerturbedSystem X S Y F_an F ↔
      IsOpen X ∧ IsOpen Y ∧ IsOpen S ∧ (0 : ℂ) ∈ closure (S \ {0}) ∧
        DifferentiableOn ℂ F_an (X ×ˢ (S ×ˢ Y)) ∧
        (∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y)) ∧
        HasLocallyUniformAsymptoticExpansion X S Y F_an F :=
  Iff.rfl

/-- Predicate expressing that `f : ℕ → ℂ → (Fin N → ℂ)` is a formal perturbative solution
`∑_{n=0}^∞ f_n(x) ℏ^n` on an open domain `X₀` with leading-order term valued in open `Y` of
the singularly perturbed formal ODE `ℏ ∂_x f̂ = F̂(x, ℏ, f̂)` (Definition 2,
). -/
@[expose]
def IsFormalSolution {N : ℕ} (X₀ : Set ℂ) (Y : Set (Fin N → ℂ))
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f : ℕ → ℂ → (Fin N → ℂ)) : Prop :=
  IsOpen X₀ ∧ IsOpen Y ∧ (∀ n, DifferentiableOn ℂ (f n) X₀) ∧ (∀ x ∈ X₀, f 0 x ∈ Y) ∧
    ∀ x ∈ X₀, formalComposeCoeff F f 0 x = 0 ∧
      ∀ n : ℕ, deriv (f n) x = formalComposeCoeff F f (n + 1) x

/-- Characterization of `IsFormalSolution`. -/
theorem isFormalSolution_iff {N : ℕ} {X₀ : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {f : ℕ → ℂ → (Fin N → ℂ)} :
    IsFormalSolution X₀ Y F f ↔
      IsOpen X₀ ∧ IsOpen Y ∧ (∀ n, DifferentiableOn ℂ (f n) X₀) ∧ (∀ x ∈ X₀, f 0 x ∈ Y) ∧
        ∀ x ∈ X₀, formalComposeCoeff F f 0 x = 0 ∧
          ∀ n : ℕ, deriv (f n) x = formalComposeCoeff F f (n + 1) x :=
  Iff.rfl

/-- Restriction of a formal perturbative solution to a smaller open spatial domain `X₁ ⊆ X₀`. -/
theorem IsFormalSolution.mono {N : ℕ} {X₀ X₁ : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {f : ℕ → ℂ → (Fin N → ℂ)}
    (hf : IsFormalSolution X₀ Y F f) (hX₁ : IsOpen X₁) (hsub : X₁ ⊆ X₀) :
    IsFormalSolution X₁ Y F f :=
  ⟨hX₁, hf.2.1, fun n ↦ (hf.2.2.1 n).mono hsub, fun x hx ↦ hf.2.2.2.1 x (hsub hx),
    fun x hx ↦ hf.2.2.2.2 x (hsub hx)⟩

/-- Enlarging the open target domain `Y ⊆ Y'` preserves `IsFormalSolution`. -/
theorem IsFormalSolution.mono_Y {N : ℕ} {X₀ : Set ℂ} {Y Y' : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {f : ℕ → ℂ → (Fin N → ℂ)}
    (hf : IsFormalSolution X₀ Y F f) (hY' : IsOpen Y') (hsub : Y ⊆ Y') :
    IsFormalSolution X₀ Y' F f :=
  ⟨hf.1, hY', hf.2.2.1, fun x hx ↦ hsub (hf.2.2.2.1 x hx), hf.2.2.2.2⟩

/-- On any open set `X₀ ⊆ X` where the partial Jacobian `∂_y F_0(x, f_0(x))` is invertible,
all higher-order coefficients `f_n` of a formal solution are uniquely determined by `f_0`. -/
theorem IsFormalSolution.eqOn_of_eqOn_zero {N : ℕ} {X X₀ : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hsub : X₀ ⊆ X)
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y))
    {f g : ℕ → ℂ → (Fin N → ℂ)}
    (hf : IsFormalSolution X₀ Y F f) (hg : IsFormalSolution X₀ Y F g)
    (hinv : ∀ x ∈ X₀, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x)).IsInvertible)
    (h0 : Set.EqOn (f 0) (g 0) X₀) :
    ∀ n, Set.EqOn (f n) (g n) X₀ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      intro x hx
      have hderiv_eq : deriv (f n) x = deriv (g n) x := by
        have hev : f n =ᶠ[𝓝 x] g n :=
          Filter.eventually_of_mem (hf.1.mem_nhds hx) fun z hz ↦ ih n (Nat.lt_succ_self n) hz
        exact hev.deriv_eq
      have hfeq := (hf.2.2.2.2 x hx).2 n
      have hgeq := (hg.2.2.2.2 x hx).2 n
      rw [formalComposeCoeff_succ_eq_fderiv_add hf.2.1 hF f n (hsub hx) (hf.2.2.2.1 x hx)] at hfeq
      rw [formalComposeCoeff_succ_eq_fderiv_add hg.2.1 hF g n (hsub hx) (hg.2.2.2.1 x hx)] at hgeq
      have hlow : formalComposeLower F f (n + 1) x = formalComposeLower F g (n + 1) x :=
        formalComposeLower_congr_upto fun j hj ↦ ih j (Nat.lt_succ_of_le hj) hx
      rw [← h0 hx, ← hlow] at hgeq
      have hlin :
          fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x) (f (n + 1) x) =
            fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x) (g (n + 1) x) :=
        add_right_cancel (by rw [← hfeq, hderiv_eq, hgeq])
      exact (hinv x hx).bijective.1 hlin

/-- Predicate expressing that `(x₀, y₀) ∈ X ×ˢ Y` is a regular point of the system with formal
right-hand side `F` (Definition 3, ): `F 0 (x₀, y₀) = 0` and the partial
Jacobian `∂_y F_0(x₀, y₀)` is invertible. -/
@[expose]
def IsRegularPoint {N : ℕ} (X : Set ℂ) (Y : Set (Fin N → ℂ))
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (x₀ : ℂ) (y₀ : Fin N → ℂ) : Prop :=
  x₀ ∈ X ∧ y₀ ∈ Y ∧ F 0 (x₀, y₀) = 0 ∧ (fderiv ℂ (fun y ↦ F 0 (x₀, y)) y₀).IsInvertible

/-- Characterization of `IsRegularPoint`. -/
theorem isRegularPoint_iff {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {x₀ : ℂ} {y₀ : Fin N → ℂ} :
    IsRegularPoint X Y F x₀ y₀ ↔
      x₀ ∈ X ∧ y₀ ∈ Y ∧ F 0 (x₀, y₀) = 0 ∧ (fderiv ℂ (fun y ↦ F 0 (x₀, y)) y₀).IsInvertible :=
  Iff.rfl

end SystemsAndFormalSolutions

end Papers.arxiv_2201_04526
