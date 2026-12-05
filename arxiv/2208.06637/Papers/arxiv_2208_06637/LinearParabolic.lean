module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2208_06637.Eigenvalues

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Uniqueness for Linear Parabolic Graph Equations (`arxiv-2208.06637`)

Spectral Duhamel construction, regularity, and uniqueness for linear parabolic initial-boundary
value problems (Dirichlet and Neumann) on subgraph domains $\Omega$ and linear parabolic Cauchy
problems on finite connected weighted graphs $G = (V, E)$ (Section 3.1 of
`sx1f.tex`: Theorem `\label{N}`, Remark after `\label{N}`, Theorem
`\label{3.3}`, and closed-interval `[0, T]` solvers for Section 4.1 `\label{sxj1}`).
In the Neumann case, Kron reduction solves `\eqref{N1}` requiring only `g ∈ C⁰ ∩ L¹`.

## Main declarations

- `duhamelMode`, `duhamelModeDeriv`, `ibvEigenvalue`, `ibvEigenvec`, `ibvEffForcing`,
  `ibvInteriorSol`.
- `linearParabolicIBVSol`, `linearParabolicIBVSolDeriv`, `linearParabolicIBVSol_initial`,
  `linearParabolicIBVSol_boundary`, `linearParabolicIBVSol_pde`,
  `linearParabolicIBVSol_isParabolicC0_closure`, `linearParabolicIBVSol_isParabolicC1_Icc`,
  `linear_parabolic_ibv_unique`, `linear_parabolic_ibv_exists_unique`,
  `linear_parabolic_ibv_exists_unique_Ico`, `linear_parabolic_ibv_exists_unique_Icc`.
- `linearParabolicCauchySol`, `linearParabolicCauchySolDeriv`, `linearParabolicCauchySol_initial`,
  `linearParabolicCauchySol_pde`, `linearParabolicCauchySol_isParabolicC1_Icc`,
  `linear_parabolic_cauchy_unique`, `linear_parabolic_cauchy_exists_unique`,
  `linear_parabolic_cauchy_exists_unique_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph MeasureTheory
open scoped Topology

/-! ### Scalar Duhamel Modes and One-Dimensional ODE Helpers -/

section ScalarDuhamel

/-- Scalar Duhamel integral mode
$e^{-\alpha t}\bigl(a + \int_0^t e^{\alpha s} f(s)\,ds\bigr)$ solving
$y'(t) + \alpha y(t) = f(t)$ with $y(0) = a$. -/
noncomputable def duhamelMode (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-α * t) * (a + ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f s)

/-- Definitional unfolding of `duhamelMode`. -/
lemma duhamelMode_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : duhamelMode α a f t =
    Real.exp (-α * t) * (a + ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f s) := rfl

/-- Initial value of a scalar Duhamel mode at $t = 0$. -/
@[simp, grind =] lemma duhamelMode_zero (α a : ℝ) (f : ℝ → ℝ) : duhamelMode α a f 0 = a := by
  simp [duhamelMode_def]

/-- Algebraic time derivative $-\alpha y(t) + f(t)$ of `duhamelMode α a f`. -/
noncomputable def duhamelModeDeriv (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -α * duhamelMode α a f t + f t

/-- Definitional unfolding of `duhamelModeDeriv`. -/
lemma duhamelModeDeriv_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelModeDeriv α a f t = -α * duhamelMode α a f t + f t := rfl

/-- Algebraic ODE identity $y'(t) + \alpha y(t) = f(t)$ for `duhamelMode`. -/
lemma duhamelModeDeriv_add_mul (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelModeDeriv α a f t + α * duhamelMode α a f t = f t := by
  rw [duhamelModeDeriv_def]; ring

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [show (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_exp_mul {α T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    IntervalIntegrable (fun s ↦ Real.exp (α * s) * f s) volume 0 T :=
  hf.continuousOn_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma continuousOn_duhamelMode_Icc {α a T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) : ContinuousOn (duhamelMode α a f) (Set.Icc 0 T) := by
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f s) (Set.Icc 0 T) :=
    Set.uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_exp_mul (α := α) hf) Set.left_mem_uIcc
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_const.add hprim)

private lemma hasDerivAt_exp_linear (c t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t :=
  (show Real.exp (c * t) * (c * 1) = c * Real.exp (c * t) by ring) ▸
    ((hasDerivAt_id' t).const_mul c).exp

private lemma hasDerivWithinAt_duhamelMode_of_primitive {α a t : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hF : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (α * s) * f s)
      (Real.exp (α * t) * f t) I t) :
    HasDerivWithinAt (duhamelMode α a f) (duhamelModeDeriv α a f t) I t := by
  have hcancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hval : (-α * Real.exp (-α * t)) * (a + ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f s) +
      Real.exp (-α * t) * (Real.exp (α * t) * f t) = duhamelModeDeriv α a f t := by
    rw [duhamelModeDeriv_def, duhamelMode_def]
    calc _ = -α * (Real.exp (-α * t) * (a + ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f s)) +
            (Real.exp (-α * t) * Real.exp (α * t)) * f t := by ring
      _ = _ := by rw [hcancel, one_mul]
  exact hval ▸ (hasDerivAt_exp_linear (-α) t).hasDerivWithinAt.fun_mul (hF.const_add a)

private lemma primitive_hasDerivAt_Ioo {T t : ℝ} {F : ℝ → ℝ}
    (hFint : IntervalIntegrable F volume 0 T) (hFcont : ContinuousOn F (Set.Ioo 0 T))
    (ht : t ∈ Set.Ioo 0 T) : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, F s) (F t) t := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le (ht.1.trans ht.2).le]
    exact Set.Icc_subset_Icc_right ht.2.le
  exact intervalIntegral.integral_hasDerivAt_right (hFint.mono_set hsub)
    ((hFcont.stronglyMeasurableAtFilter isOpen_Ioo) t ht)
    (hFcont.continuousAt (isOpen_Ioo.mem_nhds ht))

private lemma hasDerivWithinAt_duhamelMode_Ioo {α a T t : ℝ} {f : ℝ → ℝ}
    (hfint : IntervalIntegrable f volume 0 T) (hfcont : ContinuousOn f (Set.Ioo 0 T))
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivWithinAt (duhamelMode α a f) (duhamelModeDeriv α a f t) (Set.Ioo 0 T) t :=
  hasDerivWithinAt_duhamelMode_of_primitive (primitive_hasDerivAt_Ioo
    (intervalIntegrable_exp_mul hfint) ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul hfcont) ht).hasDerivWithinAt

private lemma hasDerivWithinAt_duhamelMode_Ico {α a T t : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hfint : IntervalIntegrable f volume 0 T) (hfcont : ContinuousOn f (Set.Ico 0 T))
    (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (duhamelMode α a f) (duhamelModeDeriv α a f t) (Set.Ico 0 T) t := by
  have hFcont : ContinuousOn (fun s ↦ Real.exp (α * s) * f s) (Set.Ico 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hfcont
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · have hmem : Set.Ioo (0 : ℝ) T ∈ 𝓝[Set.Ioi 0] 0 := Ioo_mem_nhdsGT hT
    exact hasDerivWithinAt_duhamelMode_of_primitive
      ((intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
        ⟨Set.Ioo 0 T, hmem,
          (hFcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo⟩
        (((hFcont 0 ⟨le_rfl, hT⟩).mono Set.Ioo_subset_Ico_self).mono_of_mem_nhdsWithin hmem)).mono
        Set.Ico_subset_Ici_self)
  · exact hasDerivWithinAt_duhamelMode_of_primitive
      (primitive_hasDerivAt_Ioo (intervalIntegrable_exp_mul hfint)
        (hFcont.mono Set.Ioo_subset_Ico_self) ⟨hpos, ht.2⟩).hasDerivWithinAt

private lemma hasDerivWithinAt_duhamelMode_Icc {α a T t : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (duhamelMode α a f) (duhamelModeDeriv α a f t) (Set.Icc 0 T) t := by
  have hFcont : ContinuousOn (fun s ↦ Real.exp (α * s) * f s) (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hfcont
  have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
  exact hasDerivWithinAt_duhamelMode_of_primitive (intervalIntegral.integral_hasDerivWithinAt_right
    (((Set.uIcc_of_le hT.le ▸ hFcont).intervalIntegrable).mono_set hsub)
    (hFcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hFcont t ht))

private lemma ode_unique_zero {α T : ℝ} {J : Set ℝ} (hJ_lo : Set.Ico 0 T ⊆ J)
    (hJ_hi : J ⊆ Set.Icc 0 T) {w w' : ℝ → ℝ} (hwC0 : ContinuousOn w J) (hw0 : w 0 = 0)
    (hwD : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt w (w' t) (Set.Ioo 0 T) t)
    (hode : ∀ t ∈ Set.Ioo 0 T, w' t + α * w t = 0) : ∀ t ∈ J, w t = 0 := by
  intro t ht
  have htB : t ∈ Set.Icc 0 T := hJ_hi ht
  rcases eq_or_lt_of_le htB.1 with rfl | hpos
  · exact hw0
  · let q : ℝ → ℝ := fun s ↦ Real.exp (α * s) * w s
    have hqC0 : ContinuousOn q (Set.Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hwC0.mono fun s hs ↦
          (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ ht) fun h ↦ hJ_lo ⟨hs.1, h.trans_le htB.2⟩)
    have hqD : ∀ s ∈ Set.Ioo 0 t, HasDerivAt q 0 s := fun s hs ↦ by
      have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le htB.2⟩
      have h0 : α * Real.exp (α * s) * w s + Real.exp (α * s) * w' s = 0 := by
        calc _ = Real.exp (α * s) * (w' s + α * w s) := by ring
          _ = 0 := by rw [hode s hsT, mul_zero]
      exact h0 ▸ (hasDerivAt_exp_linear α s).fun_mul
        ((hwD s hsT).hasDerivAt (isOpen_Ioo.mem_nhds hsT))
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) hpos hqC0 hqD
    have hqt : q t = 0 := by
      simpa [q, hw0] using sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (by linarith))
    exact (mul_eq_zero.mp hqt).resolve_left (Real.exp_pos _).ne'

private lemma isParabolicL1_of_isParabolicC0_Icc {V : Type*} {S : Finset V} {T : ℝ} (hT : 0 ≤ T)
    {f : V → ℝ → ℝ} (hf : IsParabolicC0 S (Set.Icc 0 T) f) : IsParabolicL1 S 0 T f :=
  fun x hx ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
    ((Set.uIcc_of_le hT ▸ hf x hx).intervalIntegrable)

end ScalarDuhamel

/-! ### Finite-Sum Spectral Regularity and Operator Helpers -/

section SpectralHelpers

private lemma linear_map_sum {V ι : Type*} (s : Finset ι) (L : (V → ℝ) → ℝ)
    (h0 : L 0 = 0) (hadd : ∀ u v, L (u + v) = L u + L v) (f : ι → V → ℝ) :
    L (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [show (fun _ : V ↦ (0 : ℝ)) = 0 from rfl] using h0
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y from
      funext fun y ↦ Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]

private lemma continuousOn_graphIntegral {V : Type*} {S : Finset V} {I : Set ℝ} {μ : V → ℝ}
    {f : V → ℝ → ℝ} (hf : IsParabolicC0 S I f) (φ : V → ℝ) :
    ContinuousOn (fun t ↦ graphIntegral μ S fun x ↦ f x t * φ x) I :=
  continuousOn_sum S fun x hx ↦ continuousOn_const.mul ((hf x hx).mul continuousOn_const)

private lemma intervalIntegrable_graphIntegral {V : Type*} {S : Finset V} {T : ℝ} (hT : 0 ≤ T)
    {μ : V → ℝ} {f : V → ℝ → ℝ} (hf : IsParabolicL1 S 0 T f) (φ : V → ℝ) :
    IntervalIntegrable (fun t ↦ graphIntegral μ S fun x ↦ f x t * φ x) volume 0 T :=
  intervalIntegrable_sum S fun x hx ↦
    ((hf.intervalIntegrable hT hx).mul_const (φ x)).const_mul (μ x)

private lemma spectralDuhamel_isParabolicC1 {V ι : Type*} [Fintype ι] {S : Finset V}
    {I : Set ℝ} {T : ℝ} (hT : 0 ≤ T) (hI : I ⊆ Set.Icc 0 T) (α a : ι → ℝ) (f : ι → ℝ → ℝ)
    (φ : ι → V → ℝ) (hfint : ∀ j : ι, IntervalIntegrable (f j) volume 0 T)
    (hfcont : ∀ j : ι, ContinuousOn (f j) I)
    (hderiv : ∀ j : ι, ∀ t ∈ I,
      HasDerivWithinAt (duhamelMode (α j) (a j) (f j)) (duhamelModeDeriv (α j) (a j) (f j) t) I t) :
    IsParabolicC1 S I
      (fun x t ↦ ∑ j : ι, duhamelMode (α j) (a j) (f j) t * φ j x)
      (fun x t ↦ ∑ j : ι, duhamelModeDeriv (α j) (a j) (f j) t * φ j x) :=
  ⟨fun x _ t ht ↦ HasDerivWithinAt.fun_sum fun j _ ↦ (hderiv j t ht).mul_const (φ j x),
    fun _ _ ↦ continuousOn_sum Finset.univ fun j _ ↦
      ((continuousOn_const.mul ((continuousOn_duhamelMode_Icc hT (hfint j)).mono hI)).add
        (hfcont j)).mul continuousOn_const⟩

private lemma spectral_duhamel_pde_sum {V ι : Type*} [Fintype ι] (S : Finset V) (μ : V → ℝ)
    (ev : ι → ℝ) (ef : ι → V → ℝ) (c : ℝ) (u₀ : V → ℝ) (H : V → ℝ → ℝ) (x : V) (t : ℝ)
    (hexp : H x t = ∑ j : ι, graphIntegral μ S (fun w ↦ H w t * ef j w) * ef j x) :
    (∑ j : ι, duhamelModeDeriv (ev j + c) (graphIntegral μ S fun w ↦ u₀ w * ef j w)
        (fun s ↦ graphIntegral μ S fun w ↦ H w s * ef j w) t * ef j x) +
      (∑ j : ι, ev j * duhamelMode (ev j + c) (graphIntegral μ S fun w ↦ u₀ w * ef j w)
        (fun s ↦ graphIntegral μ S fun w ↦ H w s * ef j w) t * ef j x) +
      c * (∑ j : ι, duhamelMode (ev j + c) (graphIntegral μ S fun w ↦ u₀ w * ef j w)
        (fun s ↦ graphIntegral μ S fun w ↦ H w s * ef j w) t * ef j x) = H x t := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hexp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← duhamelModeDeriv_add_mul (ev j + c) (graphIntegral μ S fun w ↦ u₀ w * ef j w)
    (fun s ↦ graphIntegral μ S fun w ↦ H w s * ef j w) t]; ring

private lemma spectral_mode_zero_of_symm {V : Type*} {S : Finset V} {μ : V → ℝ}
    {L : (V → ℝ) → V → ℝ} {T : ℝ} {J : Set ℝ} (hJ_lo : Set.Ico 0 T ⊆ J) (hJ_hi : J ⊆ Set.Icc 0 T)
    (c ev : ℝ) (φ : V → ℝ) {w w' : V → ℝ → ℝ}
    (hwC1 : IsParabolicC1 S (Set.Ioo 0 T) w w') (hwC0 : IsParabolicC0 S J w)
    (hw0 : ∀ x ∈ S, w x 0 = 0)
    (hpde : ∀ x ∈ S, ∀ t ∈ Set.Ioo 0 T, w' x t - L (fun y ↦ w y t) x + c * w x t = 0)
    (hsym : ∀ t ∈ Set.Ioo 0 T,
      graphIntegral μ S (fun x ↦ φ x * L (fun y ↦ w y t) x) =
        graphIntegral μ S (fun x ↦ w x t * L φ x))
    (heig : ∀ x ∈ S, -L φ x = ev * φ x) : ∀ t ∈ J, graphIntegral μ S (fun x ↦ w x t * φ x) = 0 := by
  refine ode_unique_zero (α := ev + c) (w' := fun s ↦ graphIntegral μ S fun x ↦ w' x s * φ x)
    hJ_lo hJ_hi (continuousOn_graphIntegral hwC0 φ)
    (by rw [graphIntegral_def]; exact Finset.sum_eq_zero fun x hx ↦ by rw [hw0 x hx]; simp)
    (fun t ht ↦ HasDerivWithinAt.fun_sum fun x hx ↦ ((hwC1.1 x hx t ht).mul_const _).const_mul _)
    (fun t ht ↦ ?_)
  have hlap : graphIntegral μ S (fun x ↦ (-L (fun y ↦ w y t) x) * φ x) =
      ev * graphIntegral μ S (fun x ↦ w x t * φ x) := by
    calc _ = -graphIntegral μ S (fun x ↦ φ x * L (fun y ↦ w y t) x) := by
          rw [← graphIntegral_neg]; exact graphIntegral_congr fun _ _ ↦ by simp; ring
      _ = -graphIntegral μ S (fun x ↦ w x t * L φ x) := by rw [hsym t ht]
      _ = graphIntegral μ S (fun x ↦ ev * (w x t * φ x)) := by
          rw [← graphIntegral_neg]; exact graphIntegral_congr fun x hx ↦ by
            simp only [Pi.neg_apply]; rw [← mul_neg, heig x hx]; ring
      _ = _ := graphIntegral_smul S ev _
  calc _ = graphIntegral μ S (fun x ↦ w' x t * φ x) +
        graphIntegral μ S (fun x ↦ (-L (fun y ↦ w y t) x) * φ x) +
        c * graphIntegral μ S (fun x ↦ w x t * φ x) := by rw [hlap]; ring
    _ = graphIntegral μ S (fun x ↦ (w' x t - L (fun y ↦ w y t) x + c * w x t) * φ x) := by
        simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by
        rw [graphIntegral_def]; exact Finset.sum_eq_zero fun x hx ↦ by rw [hpde x hx t ht]; simp

end SpectralHelpers

/-! ### Section 3.1: Linear Parabolic Initial-Boundary Value Problem -/

section LinearParabolicIBV

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Subgraph Laplacian eigenvalue $\lambda_j$ (Dirichlet) or $K_j$ (Neumann) selected by `bc`. -/
noncomputable def ibvEigenvalue (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (j : Fin Ω.card) : ℝ :=
  match bc with
  | .dirichlet => dirichletEigenvalue G Ω ω μ j
  | .neumann => neumannEigenvalue G Ω ω μ j

/-- Subgraph Laplacian eigenfunction $\phi_j$ (Dirichlet) or $\Phi_j$ (Neumann) selected by `bc`. -/
noncomputable def ibvEigenvec (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (j : Fin Ω.card) (x : V) : ℝ :=
  match bc with
  | .dirichlet => dirichletEigenvec G Ω ω μ j x
  | .neumann => neumannEigenvec G Ω ω μ j x

/-- Effective interior forcing $H(x, t)$ incorporating boundary data `g` for boundary condition
`bc` (direct weight sum for Dirichlet, Kron-reduced flux term for Neumann). -/
noncomputable def ibvEffForcing (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (g Gtilde : V → ℝ → ℝ) (x : V) (t : ℝ) : ℝ :=
  match bc with
  | .dirichlet => Gtilde x t + ∑ z ∈ vertexBoundary G Ω, g z t * (ω z x / μ x)
  | .neumann =>
    Gtilde x t + (1 / μ x) * ∑ z ∈ vertexBoundary G Ω, ω z x * μ z * g z t / boundaryDeg Ω ω z

/-- Interior spectral-Duhamel expansion for the linear parabolic initial-boundary value problem. -/
noncomputable def ibvInteriorSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) (g Gtilde : V → ℝ → ℝ) (x : V) (t : ℝ) : ℝ :=
  ∑ j : Fin Ω.card,
    duhamelMode (ibvEigenvalue G Ω ω μ bc j + c)
      (graphIntegral μ Ω fun w ↦ u₀ w * ibvEigenvec G Ω ω μ bc j w)
      (fun s ↦ graphIntegral μ Ω fun w ↦
        ibvEffForcing G Ω ω μ bc g Gtilde w s * ibvEigenvec G Ω ω μ bc j w) t *
      ibvEigenvec G Ω ω μ bc j x

/-- Explicit spectral-Duhamel solution to the linear parabolic initial-boundary value problem
$u_t - \Delta_\Omega u + c u = \tilde{G}$ on $\Omega$, $\mathcal{B}[u] = g$ on $\partial\Omega$,
and $u(\cdot, 0) = u_0$ on $\Omega$, handling both Dirichlet and Neumann boundary conditions. -/
noncomputable def linearParabolicIBVSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) (g Gtilde : V → ℝ → ℝ)
    (x : V) (t : ℝ) : ℝ :=
  match bc with
  | .dirichlet => by
    classical
    exact if x ∈ Ω then ibvInteriorSol G Ω ω μ .dirichlet c u₀ g Gtilde x t
      else if x ∈ vertexBoundary G Ω then g x t else 0
  | .neumann =>
    neumannLift G Ω ω μ (fun y ↦ ibvInteriorSol G Ω ω μ .neumann c u₀ g Gtilde y t)
      (fun y ↦ g y t) x

/-- Time derivative of `linearParabolicIBVSol` on interior vertices $x \in \Omega$. -/
noncomputable def linearParabolicIBVSolDeriv (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) (g Gtilde : V → ℝ → ℝ)
    (x : V) (t : ℝ) : ℝ :=
  ∑ j : Fin Ω.card,
    duhamelModeDeriv (ibvEigenvalue G Ω ω μ bc j + c)
      (graphIntegral μ Ω fun w ↦ u₀ w * ibvEigenvec G Ω ω μ bc j w)
      (fun s ↦ graphIntegral μ Ω fun w ↦
        ibvEffForcing G Ω ω μ bc g Gtilde w s * ibvEigenvec G Ω ω μ bc j w) t *
      ibvEigenvec G Ω ω μ bc j x

private lemma ibvEigenvec_boundary (hG : IsWeightedGraph G ω μ) (bc : BoundaryCondition)
    (j : Fin Ω.card) {z : V} (hz : z ∈ vertexBoundary G Ω) :
    boundaryOp bc Ω ω μ (ibvEigenvec G Ω ω μ bc j) z = 0 := by
  cases bc
  · exact dirichletEigenvec_boundary_zero G Ω ω μ j hz
  · exact normalDeriv_neumannEigenvec hG j hz

private lemma laplacianOmega_ibvEigenvec (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) (j : Fin Ω.card) {x : V} (hx : x ∈ Ω) :
    -laplacianOmega G Ω ω μ (ibvEigenvec G Ω ω μ bc j) x =
      ibvEigenvalue G Ω ω μ bc j * ibvEigenvec G Ω ω μ bc j x := by
  cases bc
  · exact laplacianOmega_dirichletEigenvec hG j hx
  · exact laplacianOmega_neumannEigenvec hG hΩ j hx

private lemma ibv_spectral_expansion (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) (f : V → ℝ) {x : V} (hx : x ∈ Ω) :
    f x = ∑ j : Fin Ω.card, graphIntegral μ Ω (fun y ↦ f y * ibvEigenvec G Ω ω μ bc j y) *
      ibvEigenvec G Ω ω μ bc j x := by
  cases bc
  · exact dirichlet_spectral_expansion hG f hx
  · exact neumann_spectral_expansion hG hΩ f hx

private lemma linearParabolicIBVSol_eq_interior (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ)
    (g Gtilde : V → ℝ → ℝ) {x : V} (hx : x ∈ Ω) (t : ℝ) :
    linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde x t =
      ibvInteriorSol G Ω ω μ bc c u₀ g Gtilde x t := by
  classical cases bc
  · simp [linearParabolicIBVSol, hx]
  · simp only [linearParabolicIBVSol]; exact neumannLift_of_mem _ _ hx

private lemma linearParabolicIBVSol_dirichlet_boundary (c : ℝ) (u₀ : V → ℝ) (g Gtilde : V → ℝ → ℝ)
    {z : V} (hz : z ∈ vertexBoundary G Ω) (t : ℝ) :
    linearParabolicIBVSol G Ω ω μ .dirichlet c u₀ g Gtilde z t = g z t := by
  classical simp [linearParabolicIBVSol, ((mem_vertexBoundary_iff G Ω z).mp hz).1, hz]

/-- `linearParabolicIBVSol` satisfies the initial condition $u(x, 0) = u_0(x)$ on $\Omega$. -/
theorem linearParabolicIBVSol_initial (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) (g Gtilde : V → ℝ → ℝ) {x : V} (hx : x ∈ Ω) :
    linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde x 0 = u₀ x := by
  rw [linearParabolicIBVSol_eq_interior bc c u₀ g Gtilde hx]
  simpa [ibvInteriorSol] using (ibv_spectral_expansion hG hΩ bc u₀ hx).symm

/-- `linearParabolicIBVSol` satisfies the boundary condition $\mathcal{B}[u(\cdot, t)](z) = g(z, t)$
for all $z \in \partial\Omega$ and $t \in \mathbb{R}$. -/
theorem linearParabolicIBVSol_boundary (hG : IsWeightedGraph G ω μ) (bc : BoundaryCondition)
    (c : ℝ) (u₀ : V → ℝ) (g Gtilde : V → ℝ → ℝ) {z : V} (hz : z ∈ vertexBoundary G Ω) (t : ℝ) :
    boundaryOp bc Ω ω μ (fun y ↦ linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde y t) z = g z t := by
  cases bc
  · simp [linearParabolicIBVSol_dirichlet_boundary c u₀ g Gtilde hz t]
  · simp only [boundaryOp_neumann, linearParabolicIBVSol]; exact normalDeriv_neumannLift hG Ω _ _ hz

/-- `linearParabolicIBVSol` and `linearParabolicIBVSolDeriv` satisfy the linear parabolic equation
$u_t - \Delta_\Omega u + c u = \tilde{G}$ on $\Omega$ for every $t \in \mathbb{R}$. -/
theorem linearParabolicIBVSol_pde (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) (g Gtilde : V → ℝ → ℝ) {x : V} (hx : x ∈ Ω)
    (t : ℝ) : linearParabolicIBVSolDeriv G Ω ω μ bc c u₀ g Gtilde x t -
      laplacianOmega G Ω ω μ (fun y ↦ linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde y t) x +
      c * linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde x t = Gtilde x t := by
  classical
  let H := ibvEffForcing G Ω ω μ bc g Gtilde
  let v : V → ℝ := fun y ↦ ibvInteriorSol G Ω ω μ bc c u₀ g Gtilde y t
  have hlap_u : laplacianOmega G Ω ω μ
        (fun y ↦ linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde y t) x =
      laplacianOmega G Ω ω μ v x + (H x t - Gtilde x t) := by
    cases bc
    · have hv_bdry : ∀ z ∈ vertexBoundary G Ω, v z = 0 := fun z hz ↦
        Finset.sum_eq_zero fun j _ ↦ by
          rw [show ibvEigenvec G Ω ω μ .dirichlet j z = dirichletEigenvec G Ω ω μ j z from rfl,
            dirichletEigenvec_boundary_zero G Ω ω μ j hz, mul_zero]
      rw [laplacianOmega_def, laplacianOmega_def, subgraphClosure_def,
        Finset.sum_union (disjoint_vertexBoundary G Ω),
        Finset.sum_union (disjoint_vertexBoundary G Ω), add_assoc,
        show H x t - Gtilde x t = ∑ z ∈ vertexBoundary G Ω, g z t * (ω z x / μ x) by
          simp [H, ibvEffForcing]]
      congr 1
      · exact Finset.sum_congr rfl fun y hy ↦ by
          rw [linearParabolicIBVSol_eq_interior .dirichlet c u₀ g Gtilde hy,
            linearParabolicIBVSol_eq_interior .dirichlet c u₀ g Gtilde hx]
      · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [linearParabolicIBVSol_dirichlet_boundary c u₀ g Gtilde hz,
          linearParabolicIBVSol_eq_interior .dirichlet c u₀ g Gtilde hx, hv_bdry z hz]; ring
    · have hv_nd : ∀ z ∈ vertexBoundary G Ω, normalDeriv Ω ω μ v z = 0 := fun z hz ↦ by
        simp only [v, ibvInteriorSol]
        rw [linear_map_sum Finset.univ (fun u ↦ normalDeriv Ω ω μ u z) (normalDeriv_zero z)
          (fun u₁ u₂ ↦ normalDeriv_add u₁ u₂ z)]
        exact Finset.sum_eq_zero fun j _ ↦ by
          change normalDeriv Ω ω μ ((_ : ℝ) • neumannEigenvec G Ω ω μ j) z = 0
          rw [normalDeriv_smul, normalDeriv_neumannEigenvec hG j hz, mul_zero]
      have h0 := laplacianOmega_neumannLift hG Ω v 0 hx
      simp only [Pi.zero_apply, mul_zero, zero_div, Finset.sum_const_zero, add_zero] at h0
      rw [show H x t - Gtilde x t = (1 / μ x) * ∑ z ∈ vertexBoundary G Ω,
          ω z x * μ z * g z t / boundaryDeg Ω ω z by simp [H, ibvEffForcing],
        show (fun y ↦ linearParabolicIBVSol G Ω ω μ .neumann c u₀ g Gtilde y t) =
          neumannLift G Ω ω μ v (fun y ↦ g y t) from rfl,
        laplacianOmega_neumannLift hG Ω v (fun y ↦ g y t) hx, ← h0,
        laplacianOmega_congr (subset_subgraphClosure G Ω hx)
          (fun _ hy ↦ eq_neumannLift_of_normalDeriv_eq hG hv_nd hy)]; rfl
  have hlap_v : -laplacianOmega G Ω ω μ v x =
      ∑ j : Fin Ω.card, ibvEigenvalue G Ω ω μ bc j *
        duhamelMode (ibvEigenvalue G Ω ω μ bc j + c)
          (graphIntegral μ Ω fun w ↦ u₀ w * ibvEigenvec G Ω ω μ bc j w)
          (fun s ↦ graphIntegral μ Ω fun w ↦ H w s * ibvEigenvec G Ω ω μ bc j w) t *
        ibvEigenvec G Ω ω μ bc j x := by
    simp only [v, ibvInteriorSol]
    rw [linear_map_sum Finset.univ (fun u ↦ laplacianOmega G Ω ω μ u x) (laplacianOmega_zero x)
      (fun u₁ u₂ ↦ laplacianOmega_add u₁ u₂ x), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change -laplacianOmega G Ω ω μ ((_ : ℝ) • ibvEigenvec G Ω ω μ bc j) x = _
    rw [laplacianOmega_smul, ← mul_neg, laplacianOmega_ibvEigenvec hG hΩ bc j hx]; ring
  have hode : linearParabolicIBVSolDeriv G Ω ω μ bc c u₀ g Gtilde x t +
      (-laplacianOmega G Ω ω μ v x) + c * v x = H x t :=
    hlap_v ▸ spectral_duhamel_pde_sum Ω μ (ibvEigenvalue G Ω ω μ bc) (ibvEigenvec G Ω ω μ bc)
      c u₀ H x t (ibv_spectral_expansion hG hΩ bc (fun w ↦ H w t) hx)
  rw [linearParabolicIBVSol_eq_interior bc c u₀ g Gtilde hx, hlap_u]; linarith

private lemma ibvEffForcing_isParabolicC0 {I : Set ℝ} (bc : BoundaryCondition)
    {g Gtilde : V → ℝ → ℝ} (hg : IsParabolicC0 (vertexBoundary G Ω) I g)
    (hGtilde : IsParabolicC0 Ω I Gtilde) :
    IsParabolicC0 Ω I (ibvEffForcing G Ω ω μ bc g Gtilde) := by
  cases bc
  · exact fun x hx ↦ (hGtilde x hx).add (continuousOn_sum _ fun z hz ↦
      (hg z hz).mul continuousOn_const)
  · exact fun x hx ↦ (hGtilde x hx).add (continuousOn_const.mul (continuousOn_sum _
      fun z hz ↦ (continuousOn_const.mul (hg z hz)).div_const _))

private lemma ibvEffForcing_isParabolicL1 {T : ℝ} (hT : 0 ≤ T) (bc : BoundaryCondition)
    {g Gtilde : V → ℝ → ℝ} (hg : IsParabolicL1 (vertexBoundary G Ω) 0 T g)
    (hGtilde : IsParabolicL1 Ω 0 T Gtilde) :
    IsParabolicL1 Ω 0 T (ibvEffForcing G Ω ω μ bc g Gtilde) := fun x hx ↦ by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  cases bc
  · exact (hGtilde.intervalIntegrable hT hx).add
      (intervalIntegrable_sum _ fun z hz ↦ (hg.intervalIntegrable hT hz).mul_const _)
  · exact (hGtilde.intervalIntegrable hT hx).add ((intervalIntegrable_sum _ fun z hz ↦
      ((hg.intervalIntegrable hT hz).const_mul _).div_const _).const_mul _)

private lemma linearParabolicIBVSol_isParabolicC0_Icc {T : ℝ} (hT : 0 ≤ T) (bc : BoundaryCondition)
    (c : ℝ) (u₀ : V → ℝ) {g Gtilde : V → ℝ → ℝ}
    (hgL1 : IsParabolicL1 (vertexBoundary G Ω) 0 T g) (hGL1 : IsParabolicL1 Ω 0 T Gtilde) :
    IsParabolicC0 Ω (Set.Icc 0 T) (linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde) := fun x hx ↦ by
  rw [show linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde x =
    ibvInteriorSol G Ω ω μ bc c u₀ g Gtilde x from
    funext fun t ↦ linearParabolicIBVSol_eq_interior bc c u₀ g Gtilde hx t]
  exact continuousOn_sum Finset.univ fun _ _ ↦ (continuousOn_duhamelMode_Icc hT
    (intervalIntegrable_graphIntegral hT
      (ibvEffForcing_isParabolicL1 hT bc hgL1 hGL1) _)).mul continuousOn_const

/-- Closure space-time continuity of `linearParabolicIBVSol` on $\bar{\Omega} \times I$ when
$I \subseteq [0, T]$ and $g \in C^0(\partial\Omega \times I) \cap L^1$, $\tilde{G} \in L^1$. -/
theorem linearParabolicIBVSol_isParabolicC0_closure {T : ℝ} (hT : 0 ≤ T) {I : Set ℝ}
    (hI : I ⊆ Set.Icc 0 T) (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) {g Gtilde : V → ℝ → ℝ}
    (hgC0 : IsParabolicC0 (vertexBoundary G Ω) I g)
    (hgL1 : IsParabolicL1 (vertexBoundary G Ω) 0 T g) (hGL1 : IsParabolicL1 Ω 0 T Gtilde) :
    IsParabolicC0 (subgraphClosure G Ω) I (linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde) := by
  have hΩC0 := (linearParabolicIBVSol_isParabolicC0_Icc (ω := ω) (μ := μ) hT bc c u₀ hgL1 hGL1).mono
    Finset.Subset.rfl hI
  intro x hx
  rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hxB
  · exact hΩC0 x hxΩ
  · cases bc
    · rw [show linearParabolicIBVSol G Ω ω μ .dirichlet c u₀ g Gtilde x = g x from
        funext fun t ↦ linearParabolicIBVSol_dirichlet_boundary c u₀ g Gtilde hxB t]
      exact hgC0 x hxB
    · have hfn : linearParabolicIBVSol G Ω ω μ .neumann c u₀ g Gtilde x =
          fun t ↦ (∑ y ∈ Ω, ω x y * linearParabolicIBVSol G Ω ω μ .neumann c u₀ g Gtilde y t +
            μ x * g x t) / boundaryDeg Ω ω x := by
        ext t; rw [linearParabolicIBVSol, neumannLift_of_mem_boundary _ _ hxB]
        congr 2; exact Finset.sum_congr rfl fun y hy ↦ by
          rw [linearParabolicIBVSol_eq_interior .neumann c u₀ g Gtilde hy t]
      rw [hfn]
      exact ((continuousOn_sum Ω fun y hy ↦ continuousOn_const.mul (hΩC0 y hy)).add
        (continuousOn_const.mul (hgC0 x hxB))).div_const _

private lemma ibv_isParabolicC1_of_mode {T : ℝ} (hT : 0 ≤ T) {I : Set ℝ} (hI : I ⊆ Set.Icc 0 T)
    (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) {g Gtilde : V → ℝ → ℝ}
    (hgC0 : IsParabolicC0 (vertexBoundary G Ω) I g)
    (hgL1 : IsParabolicL1 (vertexBoundary G Ω) 0 T g)
    (hGC0 : IsParabolicC0 Ω I Gtilde) (hGL1 : IsParabolicL1 Ω 0 T Gtilde)
    (hstep : ∀ α a : ℝ, ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 T → ContinuousOn f I →
      ∀ t ∈ I, HasDerivWithinAt (duhamelMode α a f) (duhamelModeDeriv α a f t) I t) :
    IsParabolicC1 Ω I (linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde)
      (linearParabolicIBVSolDeriv G Ω ω μ bc c u₀ g Gtilde) := by
  have hH0 := ibvEffForcing_isParabolicC0 (ω := ω) (μ := μ) bc hgC0 hGC0
  have hH1 := ibvEffForcing_isParabolicL1 (ω := ω) (μ := μ) hT bc hgL1 hGL1
  have hC1 : IsParabolicC1 Ω I (ibvInteriorSol G Ω ω μ bc c u₀ g Gtilde)
      (linearParabolicIBVSolDeriv G Ω ω μ bc c u₀ g Gtilde) :=
    spectralDuhamel_isParabolicC1 hT hI _ _ _ _
      (fun _ ↦ intervalIntegrable_graphIntegral hT hH1 _)
      (fun _ ↦ continuousOn_graphIntegral hH0 _)
      (fun _ t ht ↦ hstep _ _ _ (intervalIntegrable_graphIntegral hT hH1 _)
        (continuousOn_graphIntegral hH0 _) t ht)
  refine ⟨fun x hx t ht ↦ ?_, hC1.2⟩
  rw [show linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde x =
    ibvInteriorSol G Ω ω μ bc c u₀ g Gtilde x from
    funext fun s ↦ linearParabolicIBVSol_eq_interior bc c u₀ g Gtilde hx s]
  exact hC1.1 x hx t ht

/-- Interior $C^1(\Omega \times [0, T])$ regularity of `linearParabolicIBVSol`. -/
theorem linearParabolicIBVSol_isParabolicC1_Icc {T : ℝ} (hT : 0 < T) (bc : BoundaryCondition)
    (c : ℝ) (u₀ : V → ℝ) {g Gtilde : V → ℝ → ℝ}
    (hgC0 : IsParabolicC0 (vertexBoundary G Ω) (Set.Icc 0 T) g)
    (hGC0 : IsParabolicC0 Ω (Set.Icc 0 T) Gtilde) :
    IsParabolicC1 Ω (Set.Icc 0 T) (linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde)
      (linearParabolicIBVSolDeriv G Ω ω μ bc c u₀ g Gtilde) :=
  ibv_isParabolicC1_of_mode hT.le Set.Subset.rfl bc c u₀ hgC0
    (isParabolicL1_of_isParabolicC0_Icc hT.le hgC0) hGC0
    (isParabolicL1_of_isParabolicC0_Icc hT.le hGC0)
    fun _ _ _ _ hfcont _ ht ↦ hasDerivWithinAt_duhamelMode_Icc hT hfcont ht

/-- Uniqueness for the linear parabolic initial-boundary value problem on
$\bar{\Omega} \times J$ for any time interval $J$ with $[0, T) \subseteq J \subseteq [0, T]$. -/
theorem linear_parabolic_ibv_unique (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} {J : Set ℝ} (hJ_lo : Set.Ico 0 T ⊆ J) (hJ_hi : J ⊆ Set.Icc 0 T)
    (bc : BoundaryCondition) (c : ℝ) {u₁ u₁' u₂ u₂' g Gtilde : V → ℝ → ℝ} {u₀ : V → ℝ}
    (hu₁C1 : IsParabolicC1 Ω (Set.Ioo 0 T) u₁ u₁') (hu₁C0 : IsParabolicC0 Ω J u₁)
    (hu₂C1 : IsParabolicC1 Ω (Set.Ioo 0 T) u₂ u₂') (hu₂C0 : IsParabolicC0 Ω J u₂)
    (hpde₁ : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
      u₁' x t - laplacianOmega G Ω ω μ (fun y ↦ u₁ y t) x + c * u₁ x t = Gtilde x t)
    (hpde₂ : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
      u₂' x t - laplacianOmega G Ω ω μ (fun y ↦ u₂ y t) x + c * u₂ x t = Gtilde x t)
    (hbc₁ : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ J,
      boundaryOp bc Ω ω μ (fun y ↦ u₁ y t) z = g z t)
    (hbc₂ : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ J,
      boundaryOp bc Ω ω μ (fun y ↦ u₂ y t) z = g z t)
    (hic₁ : ∀ x ∈ Ω, u₁ x 0 = u₀ x) (hic₂ : ∀ x ∈ Ω, u₂ x 0 = u₀ x) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ J, u₁ x t = u₂ x t := by
  let w : V → ℝ → ℝ := u₁ - u₂
  let w' : V → ℝ → ℝ := u₁' - u₂'
  have hw_bc : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ J,
      boundaryOp bc Ω ω μ (fun y ↦ w y t) z = 0 := fun z hz t ht ↦ by
    change boundaryOp bc Ω ω μ ((fun y ↦ u₁ y t) - (fun y ↦ u₂ y t)) z = 0
    rw [boundaryOp_sub, hbc₁ z hz t ht, hbc₂ z hz t ht, sub_self]
  have hw_ic : ∀ x ∈ Ω, w x 0 = 0 := fun x hx ↦ by
    change u₁ x 0 - u₂ x 0 = 0; rw [hic₁ x hx, hic₂ x hx, sub_self]
  have hw_pde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
      w' x t - laplacianOmega G Ω ω μ (fun y ↦ w y t) x + c * w x t = 0 := fun x hx t ht ↦ by
    change u₁' x t - u₂' x t - laplacianOmega G Ω ω μ ((fun y ↦ u₁ y t) - (fun y ↦ u₂ y t)) x +
      c * (u₁ x t - u₂ x t) = 0
    rw [laplacianOmega_sub]; linarith [hpde₁ x hx t ht, hpde₂ x hx t ht]
  have hw_int : ∀ x ∈ Ω, ∀ t ∈ J, w x t = 0 := fun x hx t ht ↦ by
    rw [ibv_spectral_expansion hG hΩ bc (fun y ↦ w y t) hx]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [spectral_mode_zero_of_symm (L := laplacianOmega G Ω ω μ) hJ_lo hJ_hi c
        (ibvEigenvalue G Ω ω μ bc j) (ibvEigenvec G Ω ω μ bc j)
        (hu₁C1.sub hu₂C1) (hu₁C0.sub hu₂C0) hw_ic hw_pde
        (fun s hs ↦ graphIntegral_mul_laplacianOmega_symm_of_boundary hG Ω bc
          (fun _ hz ↦ ibvEigenvec_boundary hG bc j hz)
          (fun z hz ↦ hw_bc z hz s (hJ_lo ⟨hs.1.le, hs.2⟩)))
        (fun _ hy ↦ laplacianOmega_ibvEigenvec hG hΩ bc j hy) t ht, zero_mul]
  intro x hx t ht
  refine sub_eq_zero.mp ?_
  rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hxB
  · exact hw_int x hxΩ t ht
  · cases bc
    · exact hw_bc x hxB t ht
    · change w x t = 0
      rw [eq_neumannLift_of_normalDeriv_eq hG (fun z hz ↦ hw_bc z hz t ht) hx,
        neumannLift_of_mem_boundary _ _ hxB]
      have hsum : ∑ y ∈ Ω, ω x y * w y t = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by rw [hw_int y hy t ht, mul_zero]
      simp [hsum]

private lemma ibv_exists_unique_pack (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} {I J : Set ℝ} {S₀ : Finset V} (hIoo : Set.Ioo 0 T ⊆ I) (hJ_lo : Set.Ico 0 T ⊆ J)
    (hJ_hi : J ⊆ Set.Icc 0 T) (hΩS₀ : Ω ⊆ S₀) (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ)
    {g Gtilde : V → ℝ → ℝ}
    (huC1 : IsParabolicC1 Ω I (linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde)
      (linearParabolicIBVSolDeriv G Ω ω μ bc c u₀ g Gtilde))
    (huC0 : IsParabolicC0 S₀ J (linearParabolicIBVSol G Ω ω μ bc c u₀ g Gtilde)) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicC1 Ω I u u' ∧ IsParabolicC0 S₀ J u ∧
      (∀ x ∈ Ω, ∀ t ∈ I,
        u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x + c * u x t = Gtilde x t) ∧
      (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ J, boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
      ∀ v v' : V → ℝ → ℝ, IsParabolicC1 Ω (Set.Ioo 0 T) v v' → IsParabolicC0 Ω J v →
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
          v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x + c * v x t = Gtilde x t) →
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ J, boundaryOp bc Ω ω μ (fun y ↦ v y t) z = g z t) →
        (∀ x ∈ Ω, v x 0 = u₀ x) →
        ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ J, v x t = u x t :=
  ⟨_, _, huC1, huC0,
    fun _ hx t _ ↦ linearParabolicIBVSol_pde hG hΩ bc c u₀ g Gtilde hx t,
    fun _ hz t _ ↦ linearParabolicIBVSol_boundary hG bc c u₀ g Gtilde hz t,
    fun _ hx ↦ linearParabolicIBVSol_initial hG hΩ bc c u₀ g Gtilde hx,
    fun _ _ hvC1 hvC0 hvpde hvbc hvic ↦
      linear_parabolic_ibv_unique hG hΩ hJ_lo hJ_hi bc c hvC1 hvC0
        (huC1.mono Finset.Subset.rfl hIoo) (huC0.mono hΩS₀ Set.Subset.rfl) hvpde
        (fun _ hx t _ ↦ linearParabolicIBVSol_pde hG hΩ bc c u₀ g Gtilde hx t) hvbc
        (fun _ hz t _ ↦ linearParabolicIBVSol_boundary hG bc c u₀ g Gtilde hz t) hvic
        (fun _ hx ↦ linearParabolicIBVSol_initial hG hΩ bc c u₀ g Gtilde hx)⟩

/-- Existence and uniqueness for the linear parabolic initial-boundary value problem on a
subgraph domain $\Omega$ under $g \in C^0 \cap L^1$ and $\tilde{G} \in C^0 \cap L^1$ on
`(0, T)`. -/
theorem linear_parabolic_ibv_exists_unique (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) (bc : BoundaryCondition) (c : ℝ) (u₀ : V → ℝ) {g Gtilde : V → ℝ → ℝ}
    (hgC0 : IsParabolicC0 (vertexBoundary G Ω) (Set.Ioo 0 T) g)
    (hgL1 : IsParabolicL1 (vertexBoundary G Ω) 0 T g)
    (hGC0 : IsParabolicC0 Ω (Set.Ioo 0 T) Gtilde) (hGL1 : IsParabolicL1 Ω 0 T Gtilde) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicC1 Ω (Set.Ioo 0 T) u u' ∧ IsParabolicC0 Ω (Set.Ico 0 T) u ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
        u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x + c * u x t = Gtilde x t) ∧
      (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ico 0 T,
        boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
      ∀ v v' : V → ℝ → ℝ,
        IsParabolicC1 Ω (Set.Ioo 0 T) v v' → IsParabolicC0 Ω (Set.Ico 0 T) v →
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
          v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x + c * v x t = Gtilde x t) →
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ico 0 T,
          boundaryOp bc Ω ω μ (fun y ↦ v y t) z = g z t) →
        (∀ x ∈ Ω, v x 0 = u₀ x) →
        ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Ico 0 T, v x t = u x t :=
  ibv_exists_unique_pack hG hΩ Set.Subset.rfl Set.Subset.rfl Set.Ico_subset_Icc_self
    Finset.Subset.rfl bc c u₀
    (ibv_isParabolicC1_of_mode hT.le Set.Ioo_subset_Icc_self bc c u₀ hgC0 hgL1 hGC0 hGL1
      fun _ _ _ hfint hfcont _ ht ↦ hasDerivWithinAt_duhamelMode_Ioo hfint hfcont ht)
    ((linearParabolicIBVSol_isParabolicC0_Icc hT.le bc c u₀ hgL1 hGL1).mono
      Finset.Subset.rfl Set.Ico_subset_Icc_self)

/-- Improved regularity up to $t = 0$ for the linear parabolic initial-boundary value problem:
when $g \in C^0(\partial\Omega \times [0, T)) \cap L^1$ and
$\tilde{G} \in C^0(\Omega \times [0, T)) \cap L^1$, the unique solution belongs to
$C^1(\Omega \times [0, T)) \cap C^0(\bar{\Omega} \times [0, T))$. -/
theorem linear_parabolic_ibv_exists_unique_Ico (hG : IsWeightedGraph G ω μ)
    (hΩ : IsSubgraphDomain G Ω) {T : ℝ} (hT : 0 < T) (bc : BoundaryCondition) (c : ℝ)
    (u₀ : V → ℝ) {g Gtilde : V → ℝ → ℝ}
    (hgC0 : IsParabolicC0 (vertexBoundary G Ω) (Set.Ico 0 T) g)
    (hgL1 : IsParabolicL1 (vertexBoundary G Ω) 0 T g)
    (hGC0 : IsParabolicC0 Ω (Set.Ico 0 T) Gtilde) (hGL1 : IsParabolicL1 Ω 0 T Gtilde) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicC1 Ω (Set.Ico 0 T) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Ico 0 T) u ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ico 0 T,
        u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x + c * u x t = Gtilde x t) ∧
      (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ico 0 T,
        boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
      ∀ v v' : V → ℝ → ℝ,
        IsParabolicC1 Ω (Set.Ioo 0 T) v v' → IsParabolicC0 Ω (Set.Ico 0 T) v →
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
          v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x + c * v x t = Gtilde x t) →
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ico 0 T,
          boundaryOp bc Ω ω μ (fun y ↦ v y t) z = g z t) →
        (∀ x ∈ Ω, v x 0 = u₀ x) →
        ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Ico 0 T, v x t = u x t :=
  ibv_exists_unique_pack hG hΩ Set.Ioo_subset_Ico_self Set.Subset.rfl Set.Ico_subset_Icc_self
    (subset_subgraphClosure G Ω) bc c u₀
    (ibv_isParabolicC1_of_mode hT.le Set.Ico_subset_Icc_self bc c u₀ hgC0 hgL1 hGC0 hGL1
      fun _ _ _ hfint hfcont _ ht ↦ hasDerivWithinAt_duhamelMode_Ico hT hfint hfcont ht)
    (linearParabolicIBVSol_isParabolicC0_closure hT.le Set.Ico_subset_Icc_self bc c u₀
      hgC0 hgL1 hGL1)

/-- Closed-interval `[0, T]` existence and uniqueness for the linear parabolic initial-boundary
value problem when $g \in C^0(\partial\Omega \times [0, T])$ and
$\tilde{G} \in C^0(\Omega \times [0, T])$. -/
theorem linear_parabolic_ibv_exists_unique_Icc (hG : IsWeightedGraph G ω μ)
    (hΩ : IsSubgraphDomain G Ω) {T : ℝ} (hT : 0 < T) (bc : BoundaryCondition) (c : ℝ)
    (u₀ : V → ℝ) {g Gtilde : V → ℝ → ℝ}
    (hgC0 : IsParabolicC0 (vertexBoundary G Ω) (Set.Icc 0 T) g)
    (hGC0 : IsParabolicC0 Ω (Set.Icc 0 T) Gtilde) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x + c * u x t = Gtilde x t) ∧
      (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Icc 0 T,
        boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
      ∀ v v' : V → ℝ → ℝ,
        IsParabolicC1 Ω (Set.Ioo 0 T) v v' → IsParabolicC0 Ω (Set.Icc 0 T) v →
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
          v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x + c * v x t = Gtilde x t) →
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Icc 0 T,
          boundaryOp bc Ω ω μ (fun y ↦ v y t) z = g z t) →
        (∀ x ∈ Ω, v x 0 = u₀ x) →
        ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, v x t = u x t :=
  ibv_exists_unique_pack hG hΩ Set.Ioo_subset_Icc_self Set.Ico_subset_Icc_self Set.Subset.rfl
    (subset_subgraphClosure G Ω) bc c u₀
    (linearParabolicIBVSol_isParabolicC1_Icc hT bc c u₀ hgC0 hGC0)
    (linearParabolicIBVSol_isParabolicC0_closure hT.le Set.Subset.rfl bc c u₀ hgC0
      (isParabolicL1_of_isParabolicC0_Icc hT.le hgC0)
      (isParabolicL1_of_isParabolicC0_Icc hT.le hGC0))

end LinearParabolicIBV

/-! ### Section 3.1: Linear Parabolic Cauchy Problem -/

section LinearParabolicCauchy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Explicit spectral-Duhamel solution to the linear parabolic Cauchy problem
$u_t - \Delta_V u + M u = h$ on $V$ with $u(\cdot, 0) = \psi$. -/
noncomputable def linearParabolicCauchySol (ω : V → V → ℝ) (μ : V → ℝ) (M : ℝ) (ψ : V → ℝ)
    (h : V → ℝ → ℝ) (x : V) (t : ℝ) : ℝ :=
  ∑ j : Fin (Fintype.card V),
    duhamelMode (wholeEigenvalue ω μ j + M)
      (graphIntegral μ Finset.univ fun w ↦ ψ w * wholeEigenvec ω μ j w)
      (fun s ↦ graphIntegral μ Finset.univ fun w ↦ h w s * wholeEigenvec ω μ j w) t *
      wholeEigenvec ω μ j x

/-- Time derivative of `linearParabolicCauchySol`. -/
noncomputable def linearParabolicCauchySolDeriv (ω : V → V → ℝ) (μ : V → ℝ) (M : ℝ) (ψ : V → ℝ)
    (h : V → ℝ → ℝ) (x : V) (t : ℝ) : ℝ :=
  ∑ j : Fin (Fintype.card V),
    duhamelModeDeriv (wholeEigenvalue ω μ j + M)
      (graphIntegral μ Finset.univ fun w ↦ ψ w * wholeEigenvec ω μ j w)
      (fun s ↦ graphIntegral μ Finset.univ fun w ↦ h w s * wholeEigenvec ω μ j w) t *
      wholeEigenvec ω μ j x

/-- `linearParabolicCauchySol` satisfies the initial condition $u(x, 0) = \psi(x)$ on $V$. -/
theorem linearParabolicCauchySol_initial (hG : IsWeightedGraph G ω μ) (M : ℝ) (ψ : V → ℝ)
    (h : V → ℝ → ℝ) (x : V) : linearParabolicCauchySol ω μ M ψ h x 0 = ψ x := by
  simpa [linearParabolicCauchySol] using (whole_spectral_expansion hG ψ x).symm

/-- `linearParabolicCauchySol` and `linearParabolicCauchySolDeriv` satisfy the linear parabolic
Cauchy equation $u_t - \Delta_V u + M u = h$ on $V$ for every $t \in \mathbb{R}$. -/
theorem linearParabolicCauchySol_pde (hG : IsWeightedGraph G ω μ) (M : ℝ) (ψ : V → ℝ)
    (h : V → ℝ → ℝ) (x : V) (t : ℝ) : linearParabolicCauchySolDeriv ω μ M ψ h x t -
      laplacianV ω μ (fun y ↦ linearParabolicCauchySol ω μ M ψ h y t) x +
      M * linearParabolicCauchySol ω μ M ψ h x t = h x t := by
  have hlap : -laplacianV ω μ (fun y ↦ linearParabolicCauchySol ω μ M ψ h y t) x =
      ∑ j : Fin (Fintype.card V), wholeEigenvalue ω μ j *
        duhamelMode (wholeEigenvalue ω μ j + M)
          (graphIntegral μ Finset.univ fun w ↦ ψ w * wholeEigenvec ω μ j w)
          (fun s ↦ graphIntegral μ Finset.univ fun w ↦ h w s * wholeEigenvec ω μ j w) t *
        wholeEigenvec ω μ j x := by
    simp only [linearParabolicCauchySol]
    rw [linear_map_sum Finset.univ (fun u ↦ laplacianV ω μ u x) (laplacianV_zero x)
      (fun u₁ u₂ ↦ laplacianV_add u₁ u₂ x), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change -laplacianV ω μ ((_ : ℝ) • wholeEigenvec ω μ j) x = _
    rw [laplacianV_smul, ← mul_neg, laplacianV_wholeEigenvec hG j x]; ring
  rw [sub_eq_add_neg, hlap]
  exact spectral_duhamel_pde_sum Finset.univ μ (wholeEigenvalue ω μ) (wholeEigenvec ω μ)
    M ψ h x t (whole_spectral_expansion hG (fun w ↦ h w t) x)

/-- Space-time $C^1(V \times [0, T])$ regularity of `linearParabolicCauchySol`. -/
theorem linearParabolicCauchySol_isParabolicC1_Icc {T : ℝ} (hT : 0 < T) (M : ℝ) (ψ : V → ℝ)
    {h : V → ℝ → ℝ} (hhC0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) h) :
    IsParabolicC1 Finset.univ (Set.Icc 0 T) (linearParabolicCauchySol ω μ M ψ h)
      (linearParabolicCauchySolDeriv ω μ M ψ h) :=
  spectralDuhamel_isParabolicC1 hT.le Set.Subset.rfl _ _ _ _
    (fun _ ↦ intervalIntegrable_graphIntegral hT.le (isParabolicL1_of_isParabolicC0_Icc hT.le hhC0)
      _)
    (fun _ ↦ continuousOn_graphIntegral hhC0 _)
    (fun _ _ ht ↦ hasDerivWithinAt_duhamelMode_Icc hT (continuousOn_graphIntegral hhC0 _) ht)

/-- Uniqueness for the linear parabolic Cauchy problem on $V \times J$ for any time interval $J$
with $[0, T) \subseteq J \subseteq [0, T]$. -/
theorem linear_parabolic_cauchy_unique (hG : IsWeightedGraph G ω μ) {T : ℝ} {J : Set ℝ}
    (hJ_lo : Set.Ico 0 T ⊆ J) (hJ_hi : J ⊆ Set.Icc 0 T) (M : ℝ) {u₁ u₁' u₂ u₂' h : V → ℝ → ℝ}
    {ψ : V → ℝ} (hu₁C1 : IsParabolicC1 Finset.univ (Set.Ioo 0 T) u₁ u₁')
    (hu₁C0 : IsParabolicC0 Finset.univ J u₁)
    (hu₂C1 : IsParabolicC1 Finset.univ (Set.Ioo 0 T) u₂ u₂')
    (hu₂C0 : IsParabolicC0 Finset.univ J u₂)
    (hpde₁ : ∀ x : V, ∀ t ∈ Set.Ioo 0 T,
      u₁' x t - laplacianV ω μ (fun y ↦ u₁ y t) x + M * u₁ x t = h x t)
    (hpde₂ : ∀ x : V, ∀ t ∈ Set.Ioo 0 T,
      u₂' x t - laplacianV ω μ (fun y ↦ u₂ y t) x + M * u₂ x t = h x t)
    (hic₁ : ∀ x : V, u₁ x 0 = ψ x) (hic₂ : ∀ x : V, u₂ x 0 = ψ x) :
    ∀ x : V, ∀ t ∈ J, u₁ x t = u₂ x t := by
  let w : V → ℝ → ℝ := u₁ - u₂
  let w' : V → ℝ → ℝ := u₁' - u₂'
  have hw_ic : ∀ x ∈ (Finset.univ : Finset V), w x 0 = 0 := fun x _ ↦ by
    change u₁ x 0 - u₂ x 0 = 0; rw [hic₁ x, hic₂ x, sub_self]
  have hw_pde : ∀ x ∈ (Finset.univ : Finset V), ∀ t ∈ Set.Ioo 0 T,
      w' x t - laplacianV ω μ (fun y ↦ w y t) x + M * w x t = 0 := fun x _ t ht ↦ by
    change u₁' x t - u₂' x t - laplacianV ω μ ((fun y ↦ u₁ y t) - (fun y ↦ u₂ y t)) x +
      M * (u₁ x t - u₂ x t) = 0
    rw [laplacianV_sub]; linarith [hpde₁ x t ht, hpde₂ x t ht]
  intro x t ht
  refine sub_eq_zero.mp ?_
  change w x t = 0
  rw [whole_spectral_expansion hG (fun y ↦ w y t) x]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [spectral_mode_zero_of_symm (L := laplacianV ω μ) hJ_lo hJ_hi M
      (wholeEigenvalue ω μ j) (wholeEigenvec ω μ j) (hu₁C1.sub hu₂C1) (hu₁C0.sub hu₂C0)
      hw_ic hw_pde (fun _ _ ↦ graphIntegral_mul_laplacianV_symm hG (wholeEigenvec ω μ j) _)
      (fun y _ ↦ laplacianV_wholeEigenvec hG j y) t ht, zero_mul]

private lemma cauchy_exists_unique_pack (hG : IsWeightedGraph G ω μ) {T : ℝ} {J : Set ℝ}
    (hJ_lo : Set.Ico 0 T ⊆ J) (hJ_hi : J ⊆ Set.Icc 0 T) (M : ℝ) (ψ : V → ℝ) {h : V → ℝ → ℝ}
    (huC1 : IsParabolicC1 Finset.univ J (linearParabolicCauchySol ω μ M ψ h)
      (linearParabolicCauchySolDeriv ω μ M ψ h)) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicC1 Finset.univ J u u' ∧
      (∀ x : V, ∀ t ∈ J, u' x t - laplacianV ω μ (fun y ↦ u y t) x + M * u x t = h x t) ∧
      (∀ x : V, u x 0 = ψ x) ∧
      ∀ v v' : V → ℝ → ℝ,
        IsParabolicC1 Finset.univ (Set.Ioo 0 T) v v' → IsParabolicC0 Finset.univ J v →
        (∀ x : V, ∀ t ∈ Set.Ioo 0 T,
          v' x t - laplacianV ω μ (fun y ↦ v y t) x + M * v x t = h x t) →
        (∀ x : V, v x 0 = ψ x) → ∀ x : V, ∀ t ∈ J, v x t = u x t :=
  ⟨_, _, huC1, fun x t _ ↦ linearParabolicCauchySol_pde hG M ψ h x t,
    fun x ↦ linearParabolicCauchySol_initial hG M ψ h x,
    fun _ _ hvC1 hvC0 hvpde hvic ↦ linear_parabolic_cauchy_unique hG hJ_lo hJ_hi M hvC1 hvC0
      (huC1.mono Finset.Subset.rfl (Set.Ioo_subset_Ico_self.trans hJ_lo)) huC1.isParabolicC0
      hvpde (fun x t _ ↦ linearParabolicCauchySol_pde hG M ψ h x t)
      hvic (fun x ↦ linearParabolicCauchySol_initial hG M ψ h x)⟩

/-- Existence and uniqueness for the linear parabolic Cauchy problem on $V \times [0, T)$
assuming $h \in C^0(V \times [0, T)) \cap L^1(V \times (0, T))$. -/
theorem linear_parabolic_cauchy_exists_unique (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T)
    (M : ℝ) (ψ : V → ℝ) {h : V → ℝ → ℝ} (hhC0 : IsParabolicC0 Finset.univ (Set.Ico 0 T) h)
    (hhL1 : IsParabolicL1 Finset.univ 0 T h) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicC1 Finset.univ (Set.Ico 0 T) u u' ∧
      (∀ x : V, ∀ t ∈ Set.Ico 0 T,
        u' x t - laplacianV ω μ (fun y ↦ u y t) x + M * u x t = h x t) ∧
      (∀ x : V, u x 0 = ψ x) ∧
      ∀ v v' : V → ℝ → ℝ,
        IsParabolicC1 Finset.univ (Set.Ioo 0 T) v v' → IsParabolicC0 Finset.univ (Set.Ico 0 T) v →
        (∀ x : V, ∀ t ∈ Set.Ioo 0 T,
          v' x t - laplacianV ω μ (fun y ↦ v y t) x + M * v x t = h x t) →
        (∀ x : V, v x 0 = ψ x) → ∀ x : V, ∀ t ∈ Set.Ico 0 T, v x t = u x t :=
  cauchy_exists_unique_pack hG Set.Subset.rfl Set.Ico_subset_Icc_self M ψ
    (spectralDuhamel_isParabolicC1 hT.le Set.Ico_subset_Icc_self _ _ _ _
      (fun _ ↦ intervalIntegrable_graphIntegral hT.le hhL1 _)
      (fun _ ↦ continuousOn_graphIntegral hhC0 _)
      (fun _ _ ht ↦ hasDerivWithinAt_duhamelMode_Ico hT
        (intervalIntegrable_graphIntegral hT.le hhL1 _) (continuousOn_graphIntegral hhC0 _) ht))

/-- Closed-interval `[0, T]` existence and uniqueness for the linear parabolic Cauchy problem
when $h \in C^0(V \times [0, T])$. -/
theorem linear_parabolic_cauchy_exists_unique_Icc (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T)
    (M : ℝ) (ψ : V → ℝ) {h : V → ℝ → ℝ} (hhC0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) h) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
      (∀ x : V, ∀ t ∈ Set.Icc 0 T,
        u' x t - laplacianV ω μ (fun y ↦ u y t) x + M * u x t = h x t) ∧
      (∀ x : V, u x 0 = ψ x) ∧
      ∀ v v' : V → ℝ → ℝ,
        IsParabolicC1 Finset.univ (Set.Ioo 0 T) v v' → IsParabolicC0 Finset.univ (Set.Icc 0 T) v →
        (∀ x : V, ∀ t ∈ Set.Ioo 0 T,
          v' x t - laplacianV ω μ (fun y ↦ v y t) x + M * v x t = h x t) →
        (∀ x : V, v x 0 = ψ x) → ∀ x : V, ∀ t ∈ Set.Icc 0 T, v x t = u x t :=
  cauchy_exists_unique_pack hG Set.Ico_subset_Icc_self Set.Subset.rfl M ψ
    (linearParabolicCauchySol_isParabolicC1_Icc hT M ψ hhC0)

end LinearParabolicCauchy

end Papers.arxiv_2208_06637
