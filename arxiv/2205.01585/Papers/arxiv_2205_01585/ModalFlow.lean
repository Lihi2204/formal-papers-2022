module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v1), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01585.Defs
public import Papers.arxiv_2205_01585.SurfaceBasis
public import Papers.arxiv_2205_01585.SurfaceFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Finite-Mode Potentials and Uniform ODE Surface-Flow Existence

Regularity, wedge-potential admissibility, even-mode spatial parity, and uniform small-amplitude
existence of the ODE free-surface flow map for finite linear combinations of Kirchhoff–Lamb
normal modes in Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls*
(`arXiv:2205.01585v1`).

## Main declarations

- `Papers.arxiv_2205_01585.modalPotential`: finite modal potential $\sum_{n \in S} b_n \Phi_n$.
- `Papers.arxiv_2205_01585.contDiff_modalPotential`: arbitrary-order smoothness.
- `Papers.arxiv_2205_01585.isWedgePotential_modalPotential`: harmonicity and Neumann wall
  admissibility.
- `Papers.arxiv_2205_01585.modalPotential_neg_x_of_even`: even $x$-parity for even-supported
  modes.
- `Papers.arxiv_2205_01585.exists_surfaceFlowMap_modalPotential_uniform`: uniform $\epsilon_0 > 0$
  flow-map existence over bounded finite-mode $\ell^1$ amplitude balls.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, Remark  (lines 481--494):
  uniform $\epsilon_0 > 0$ existence of the ODE free-surface flow map for finite-mode potentials
  of bounded $\ell^1$ amplitude (`exists_surfaceFlowMap_modalPotential_uniform`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped NNReal Real InnerProductSpace Topology

private lemma abs_coord1_le_norm (z : Plane) : |z 1| ≤ ‖z‖ := by
  have hsq : z 1 ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := norm_sq_point2 (z 0) (z 1)
    rw [point2_eta] at h; linarith [sq_nonneg (z 0)]
  have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg (norm_nonneg z)] at h

/-! ### Finite-Mode Potentials and Uniform Flow-Map Existence -/

/-- Finite linear combination $\sum_{n \in S} b_n \Phi_n$ of normalized Kirchhoff–Lamb normal
modes. -/
def modalPotential (b : ℕ → ℝ) (S : Finset ℕ) (B : ℝ) (r : Plane) : ℝ :=
  ∑ n ∈ S, b n * normalMode B n r

theorem modalPotential_def (b : ℕ → ℝ) (S : Finset ℕ) (B : ℝ) (r : Plane) :
    modalPotential b S B r = ∑ n ∈ S, b n * normalMode B n r := by rfl

/-- Arbitrary-order smoothness of any finite modal linear combination on the plane. -/
theorem contDiff_modalPotential {k : WithTop ℕ∞} (b : ℕ → ℝ) (S : Finset ℕ) (B : ℝ) :
    ContDiff ℝ k (modalPotential b S B) := by
  rw [show modalPotential b S B = fun r ↦ ∑ n ∈ S, b n * normalMode B n r from
    funext (modalPotential_def b S B)]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_normalMode B n)

/-- Every finite linear combination of normal modes is an admissible wedge potential. -/
theorem isWedgePotential_modalPotential (b : ℕ → ℝ) (S : Finset ℕ) (B : ℝ) :
    IsWedgePotential (modalPotential b S B) := by
  classical
  rw [show modalPotential b S B = fun r ↦ ∑ n ∈ S, b n * normalMode B n r from
    funext (modalPotential_def b S B)]
  induction S using Finset.induction_on with
  | empty => simpa using isWedgePotential_const 0
  | @insert n s hn ih =>
    simpa only [Finset.sum_insert hn] using
      isWedgePotential_add (isWedgePotential_const_mul (isWedgePotential_normalMode B n) (b n)) ih

/-- Spatial parity in $x$ of a finite modal potential whose odd-indexed coefficients vanish. -/
theorem modalPotential_neg_x_of_even {b : ℕ → ℝ} {S : Finset ℕ}
    (hb : ∀ n ∈ S, Odd n → b n = 0) (B x y : ℝ) :
    modalPotential b S B (point2 (-x) y) = modalPotential b S B (point2 x y) := by
  simp only [modalPotential_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rcases Nat.even_or_odd n with hev | hodd
  · rw [normalMode_neg_x_of_even B hev x y]
  · rw [hb n hn hodd, zero_mul, zero_mul]

private lemma contDiff_gradient_normalMode (B : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (gradient (normalMode B n)) := by
  rw [show gradient (normalMode B n) =
      fun r ↦ point2 (partialX (normalMode B n) r) (partialY (normalMode B n) r) from
    funext (gradient_eq_point2 (normalMode B n))]
  exact contDiff_point2 (contDiff_partialX (n := 1) (contDiff_normalMode B n))
    (contDiff_partialY (n := 1) (contDiff_normalMode B n))

private lemma gradient_modalPotential_apply (b : ℕ → ℝ) (S : Finset ℕ) (B : ℝ) (p : Plane) :
    gradient (modalPotential b S B) p = ∑ n ∈ S, b n • gradient (normalMode B n) p := by
  have hd : ∀ n ∈ S, DifferentiableAt ℝ (fun r ↦ b n * normalMode B n r) p := fun n _ ↦
    (contDiff_const.mul (contDiff_normalMode (k := 1) B n)).differentiable one_ne_zero p
  have hmp : modalPotential b S B = fun r ↦ ∑ n ∈ S, b n * normalMode B n r :=
    funext (modalPotential_def b S B)
  rw [hmp, gradient_eq_point2, partialX_finset_sum S _ hd, partialY_finset_sum S _ hd]
  clear hd hmp
  induction S using Finset.cons_induction with
  | empty => simp
  | @cons n s hns ih =>
    have hd_n := (contDiff_normalMode (k := 1) B n).differentiable one_ne_zero p
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ← ih, gradient_eq_point2,
      partialX_const_mul (b n) hd_n, partialY_const_mul (b n) hd_n, ← point2_smul, ← point2_add]

private lemma wall_ode_unique_Icc {V : Plane → ℝ} {K : ℝ≥0} {Kbox : Set Plane}
    (hLip : LipschitzOnWith K (gradient V) Kbox) {ε₀ : ℝ} {γ α : ℝ → Plane}
    (hγd : ∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt γ (gradient V (γ τ)) (Icc (-ε₀) ε₀) τ)
    (hαd : ∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt α (gradient V (α τ)) (Icc (-ε₀) ε₀) τ)
    (hγK : ∀ τ ∈ Icc (-ε₀) ε₀, γ τ ∈ Kbox) (hαK : ∀ τ ∈ Icc (-ε₀) ε₀, α τ ∈ Kbox)
    (h0 : γ 0 = α 0) : ∀ τ ∈ Icc (-ε₀) ε₀, γ τ = α τ := by
  have hIci : ∀ {u : ℝ → Plane},
      (∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt u (gradient V (u τ)) (Icc (-ε₀) ε₀) τ) →
      ∀ t ∈ Ico 0 ε₀, HasDerivWithinAt u (gradient V (u t)) (Ici t) t := fun hu t ht ↦
    ((hu t ⟨by linarith [ht.1, ht.2], ht.2.le⟩).mono
      (Icc_subset_Icc_left (by linarith [ht.1, ht.2]))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio ε₀, isOpen_Iio, ht.2, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)
  have hIic : ∀ {u : ℝ → Plane},
      (∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt u (gradient V (u τ)) (Icc (-ε₀) ε₀) τ) →
      ∀ t ∈ Ioc (-ε₀) 0, HasDerivWithinAt u (gradient V (u t)) (Iic t) t := fun hu t ht ↦
    ((hu t ⟨ht.1.le, by linarith [ht.1, ht.2]⟩).mono
      (Icc_subset_Icc_right (by linarith [ht.1, ht.2]))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioi (-ε₀), isOpen_Ioi, ht.1, fun _ hx ↦ ⟨hx.1.le, hx.2⟩⟩)
  have heqR : EqOn γ α (Icc 0 ε₀) := ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip)
    ((HasDerivWithinAt.continuousOn hγd).mono fun _ ht ↦ ⟨by linarith [ht.1, ht.2], ht.2⟩)
    (hIci hγd) (fun t ht ↦ hγK t ⟨by linarith [ht.1, ht.2], ht.2.le⟩)
    ((HasDerivWithinAt.continuousOn hαd).mono fun _ ht ↦ ⟨by linarith [ht.1, ht.2], ht.2⟩)
    (hIci hαd) (fun t ht ↦ hαK t ⟨by linarith [ht.1, ht.2], ht.2.le⟩) h0
  have heqL : EqOn γ α (Icc (-ε₀) 0) := ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hLip)
    ((HasDerivWithinAt.continuousOn hγd).mono fun _ ht ↦ ⟨ht.1, by linarith [ht.1, ht.2]⟩)
    (hIic hγd) (fun t ht ↦ hγK t ⟨ht.1.le, by linarith [ht.1, ht.2]⟩)
    ((HasDerivWithinAt.continuousOn hαd).mono fun _ ht ↦ ⟨ht.1, by linarith [ht.1, ht.2]⟩)
    (hIic hαd) (fun t ht ↦ hαK t ⟨ht.1.le, by linarith [ht.1, ht.2]⟩) h0
  intro τ hτ
  rcases le_total 0 τ with h | h
  · exact heqR ⟨h, hτ.2⟩
  · exact heqL ⟨hτ.1, h⟩

private lemma wall_exit_absurd {V : Plane → ℝ} (hV : IsWedgePotential V) (hV2 : ContDiff ℝ 2 V)
    {K : ℝ≥0} {Kbox : Set Plane} (hLip : LipschitzOnWith K (gradient V) Kbox)
    {T t₁ : ℝ} (ht₁_pos : 0 < t₁) (ht₁T : t₁ ≤ T) {γ : ℝ → Plane}
    (hγc : ContinuousOn γ (Icc 0 t₁)) (hγK : ∀ τ ∈ Icc 0 T, γ τ ∈ interior Kbox)
    (hγ_left : ∀ s ∈ Ioc 0 t₁, HasDerivWithinAt γ (gradient V (γ s)) (Iic s) s)
    (hbefore : ∀ t ∈ Ico 0 t₁, 0 < γ t 1 - |γ t 0|)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hy₁ : 0 < γ t₁ 1) (hx₁ : γ t₁ 0 = sgn * γ t₁ 1) :
    False := by
  have hpt₁ : point2 (sgn * γ t₁ 1) (γ t₁ 1) = γ t₁ := by
    conv_rhs => rw [← point2_eta (γ t₁), hx₁]
  let f₁ : ℝ → ℝ := fun y ↦ partialY V (point2 (sgn * y) y)
  have hf₁ : ContDiffAt ℝ 1 f₁ (γ t₁ 1) :=
    (contDiffAt_partialY (k := 1) hV2.contDiffAt).comp (γ t₁ 1)
      (contDiff_point2 (contDiff_const.mul contDiff_id) contDiff_id).contDiffAt
  obtain ⟨y, hy_init, δ, hδpos, hy_ode⟩ :=
    hf₁.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₁
  have hy_cont : ContinuousAt (fun t ↦ point2 (sgn * y t) (y t)) t₁ :=
    (continuous_point2 (continuous_const.mul continuous_id) continuous_id).continuousAt.comp
      (hy_ode t₁ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hy_ode t₁ ⟨by linarith, by linarith⟩).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (hy_init.symm ▸ hy₁))).and
      (hy_cont.eventually ((isOpen_interior (s := Kbox)).mem_nhds (by
        dsimp only; rw [hy_init, hpt₁]; exact hγK t₁ ⟨ht₁_pos.le, ht₁T⟩))))
  let δ' : ℝ := min (min (δ / 2) (δ₁ / 2)) (t₁ / 2)
  have hδ'pos : 0 < δ' := lt_min (lt_min (half_pos hδpos) (half_pos hδ₁)) (half_pos ht₁_pos)
  have hδ'δ : δ' ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'1 : δ' ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ't : δ' ≤ t₁ / 2 := min_le_right _ _
  let α : ℝ → Plane := fun t ↦ point2 (sgn * y t) (y t)
  have hα_sub : ∀ t ∈ Icc (t₁ - δ') t₁,
      t ∈ Ioo (t₁ - δ) (t₁ + δ) ∧ 0 < y t ∧ α t ∈ interior Kbox := fun t ht ↦ by
    have hd : dist t t₁ < δ₁ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1, ht.2, hδ'1, hδ₁]
    have hm := hball1 t (Metric.mem_ball.mpr hd)
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hm.1, hm.2⟩
  have hα_deriv : ∀ t ∈ Icc (t₁ - δ') t₁, HasDerivAt α (gradient V (α t)) t := fun t ht ↦ by
    obtain ⟨ht_Ioo, hy_pos, _⟩ := hα_sub t ht
    have hd := hasDerivAt_point2 ((hy_ode t ht_Ioo).const_mul sgn) (hy_ode t ht_Ioo)
    rw [gradient_eq_point2]
    rcases hsgn with rfl | rfl
    · simpa [α, f₁, hV.wallNeumann.partialX_eq_partialY hy_pos] using hd
    · simpa [α, f₁, hV.wallNeumann.partialX_neg_eq_neg_partialY hy_pos] using hd
  have heq_sub := ODE_solution_unique_of_mem_Icc_left (a := t₁ - δ') (b := t₁)
    (fun _ _ ↦ hLip) (hγc.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
    (fun s hs ↦ hγ_left s ⟨by linarith [hs.1], hs.2⟩)
    (fun s hs ↦ interior_subset (hγK s ⟨by linarith [hs.1], hs.2.trans ht₁T⟩))
    (HasDerivAt.continuousOn hα_deriv)
    (fun s hs ↦ (hα_deriv s (Ioc_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs ↦ interior_subset (hα_sub s (Ioc_subset_Icc_self hs)).2.2)
    (by simp [α, hy_init, hpt₁])
  have ht0_Icc : t₁ - δ' ∈ Icc (t₁ - δ') t₁ := ⟨le_rfl, by linarith⟩
  have hh0 : γ (t₁ - δ') 1 - |γ (t₁ - δ') 0| = 0 := by
    rw [heq_sub ht0_Icc]
    have hy_pos := (hα_sub (t₁ - δ') ht0_Icc).2.1
    rcases hsgn with rfl | rfl <;> simp [α, abs_of_pos hy_pos]
  linarith [hbefore (t₁ - δ') ⟨by linarith, by linarith⟩]

private lemma wedgeInterior_forward_invariant_Icc {V : Plane → ℝ} (hV : IsWedgePotential V)
    (hV2 : ContDiff ℝ 2 V) {K : ℝ≥0} {Kbox : Set Plane} (hLip : LipschitzOnWith K (gradient V) Kbox)
    (h0K : (0 : Plane) ∈ Kbox) {T : ℝ} {γ : ℝ → Plane} (hγ0 : γ 0 ∈ wedgeInterior)
    (hγK : ∀ τ ∈ Icc 0 T, γ τ ∈ interior Kbox)
    (hγd : ∀ τ ∈ Icc 0 T, HasDerivWithinAt γ (gradient V (γ τ)) (Icc 0 T) τ) :
    ∀ τ ∈ Icc 0 T, γ τ ∈ wedgeDomain := by
  intro τ hτ; by_contra hnot
  have hγc : ContinuousOn γ (Icc 0 τ) :=
    (HasDerivWithinAt.continuousOn hγd).mono (Icc_subset_Icc_right hτ.2)
  let h : ℝ → ℝ := fun t ↦ γ t 1 - |γ t 0|
  have hc_h : ContinuousOn h (Icc 0 τ) :=
    ((contDiff_coord1 (n := 1)).continuous.comp_continuousOn hγc).sub
      ((contDiff_coord0 (n := 1)).continuous.comp_continuousOn hγc).abs
  let Sex : Set ℝ := {t ∈ Icc 0 τ | h t ≤ 0}
  have hSex_closed : IsClosed Sex := hc_h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht1_mem : sInf Sex ∈ Sex :=
    hSex_closed.csInf_mem ⟨τ, ⟨⟨hτ.1, le_rfl⟩, le_of_not_ge (by simpa [h] using hnot)⟩⟩
      ⟨0, fun _ hx ↦ hx.1.1⟩
  set t₁ : ℝ := sInf Sex
  have ht1_Icc : t₁ ∈ Icc 0 τ := ht1_mem.1
  have hh0 : 0 < h 0 := sub_pos.mpr (mem_wedgeInterior_iff _ |>.mp hγ0)
  have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht1_Icc.1 fun h0eq ↦ by
    have : t₁ = 0 := h0eq.symm; rw [this] at ht1_mem; linarith [ht1_mem.2]
  have hbefore : ∀ t ∈ Ico 0 t₁, 0 < h t := fun t ht ↦ by
    by_contra hle
    exact not_lt_of_ge (csInf_le (s := Sex) ⟨0, fun _ hx ↦ hx.1.1⟩
      ⟨⟨ht.1, ht.2.le.trans ht1_Icc.2⟩, le_of_not_gt hle⟩) ht.2
  have hht1 : h t₁ = 0 := by
    refine le_antisymm ht1_mem.2 ?_
    have hnhds : Ico 0 t₁ ∈ 𝓝[<] t₁ :=
      mem_of_superset (Ioo_mem_nhdsLT ht1_pos) fun s hs ↦ ⟨hs.1.le, hs.2⟩
    exact ge_of_tendsto ((hc_h.continuousWithinAt ht1_Icc).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset hnhds fun s hs ↦
        ⟨hs.1, hs.2.le.trans ht1_Icc.2⟩))) (Filter.Eventually.mono hnhds fun s hs ↦
          (hbefore s hs).le)
  have hbd : γ t₁ ∈ wedgeBoundary := by rw [mem_wedgeBoundary_iff]; exact sub_eq_zero.mp hht1
  have hγ_left : ∀ s ∈ Ioc 0 t₁, HasDerivWithinAt γ (gradient V (γ s)) (Iic s) s := fun s hs ↦
    ((hγd s ⟨hs.1.le, hs.2.trans (ht1_Icc.2.trans hτ.2)⟩).mono
      (Icc_subset_Icc_right (hs.2.trans (ht1_Icc.2.trans hτ.2)))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hs.1, fun _ hx ↦ ⟨hx.1.le, hx.2⟩⟩)
  rw [wedgeBoundary_eq_zero_union_walls] at hbd
  rcases hbd with (hz | hR) | hL
  · have h0eq := ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hLip)
      (hγc.mono (Icc_subset_Icc_right ht1_Icc.2)) hγ_left
      (fun s hs ↦ interior_subset (hγK s ⟨hs.1.le, hs.2.trans (ht1_Icc.2.trans hτ.2)⟩))
      continuousOn_const (fun s _ ↦ by
        have h0 := (hasDerivAt_const s (0 : Plane)).hasDerivWithinAt (s := Iic s)
        simpa [hV.gradient_zero] using h0) (fun _ _ ↦ h0K) hz
    have h0z : γ 0 = 0 := h0eq ⟨le_rfl, ht1_pos.le⟩
    dsimp [h] at hh0; rw [h0z] at hh0; simp at hh0
  · obtain ⟨hy1, hx1⟩ := mem_rightWall_iff _ |>.mp hR
    exact wall_exit_absurd hV hV2 hLip ht1_pos (ht1_Icc.2.trans hτ.2)
      (hγc.mono (Icc_subset_Icc_right ht1_Icc.2)) hγK hγ_left hbefore (Or.inl rfl)
      hy1 (by simpa using hx1)
  · obtain ⟨hy1, hx1⟩ := mem_leftWall_iff _ |>.mp hL
    exact wall_exit_absurd hV hV2 hLip ht1_pos (ht1_Icc.2.trans hτ.2)
      (hγc.mono (Icc_subset_Icc_right ht1_Icc.2)) hγK hγ_left hbefore (Or.inr rfl)
      hy1 (by simpa using hx1)

private lemma exists_ode_on_symm_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {x₀ : E} {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 < ε₀)
    {L K : ℝ≥0} (hbd : ∀ x ∈ closedBall x₀ a, ‖v x‖ ≤ L)
    (hlip : LipschitzOnWith K v (closedBall x₀ a)) (hm : (L : ℝ) * ε₀ ≤ a) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧
      (∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt γ (v (γ τ)) (Icc (-ε₀) ε₀) τ) ∧
      ∀ τ ∈ Icc (-ε₀) ε₀, γ τ ∈ closedBall x₀ a := by
  let t0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  let t0 : Icc (-ε₀) ε₀ := ⟨0, t0_mem⟩
  let aNN : ℝ≥0 := ⟨a, ha.le⟩
  have hm_le : (L : ℝ) * max (ε₀ - (t0 : ℝ)) ((t0 : ℝ) - (-ε₀)) ≤
      (aNN : ℝ) - (0 : ℝ≥0) := by
    change (L : ℝ) * max (ε₀ - 0) (0 - (-ε₀)) ≤ a - 0
    simpa [sub_zero, zero_sub, neg_neg, max_self] using hm
  have hpl : IsPicardLindelof (fun _ ↦ v) t0 x₀ aNN 0 L K :=
    IsPicardLindelof.of_time_independent (t₀ := t0) hbd hlip hm_le
  have hx0 : x₀ ∈ closedBall x₀ ((0 : ℝ≥0) : ℝ) := by simp
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx0
  refine ⟨β.compProj, ?_, fun τ hτ ↦ ?_, fun _ _ ↦ β.compProj_mem_closedBall hpl.mul_max_le⟩
  · change β.compProj t0 = _; rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
  · refine (ODE.hasDerivWithinAt_picard_Icc t0_mem hpl.continuousOn_uncurry
      β.continuous_compProj.continuousOn (fun _ _ ↦ β.compProj_mem_closedBall hpl.mul_max_le)
      x₀ hτ).congr_of_mem (fun t' ht' ↦ ?_) hτ
    have h1 : (ODE.FunSpace.next hpl hx0 β).compProj t' = β.compProj t' :=
      congrArg (fun g : ODE.FunSpace t0 x₀ 0 L ↦ g.compProj t') hβ
    rw [← h1, ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Uniform small-amplitude flow-map existence: for any depth `B`, finite mode set `S`, and
amplitude radius `R ≥ 0`, there exists a uniform `ε₀ > 0` independent of `b` such that the ODE
surface flow map `IsSurfaceFlowMap (modalPotential b S B) B ε G` exists whenever
`∑ n ∈ S, |b n| ≤ R` and `|ε| ≤ ε₀`. -/
theorem exists_surfaceFlowMap_modalPotential_uniform (B : ℝ) (S : Finset ℕ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ ε₀ > 0, ∀ b : ℕ → ℝ, (∑ n ∈ S, |b n|) ≤ R →
      ∀ ε : ℝ, |ε| ≤ ε₀ → ∃ G : ℝ → Plane, IsSurfaceFlowMap (modalPotential b S B) B ε G := by
  rcases le_or_gt B 0 with hB0 | hBpos
  · refine ⟨1, zero_lt_one, fun b _ ε _ ↦ ⟨fun _ ↦ 0, ?_⟩⟩
    rw [isSurfaceFlowMap_def]; simp_rw [isSurfaceFlowFamily_def, isWedgeFlowCurve_def]
    rcases lt_or_eq_of_le hB0 with hBneg | rfl
    · exact ⟨fun _ _ ↦ 0, fun s hs ↦ absurd (hs.1.trans hs.2) (not_le_of_gt (by linarith)),
        fun _ _ ↦ rfl⟩
    · refine ⟨fun _ _ ↦ 0, fun s hs ↦ ?_, fun _ _ ↦ rfl⟩
      have hs0 : s = 0 := by linarith [hs.1, hs.2]
      subst hs0
      refine ⟨point2_zero_zero.symm, fun τ _ ↦ ?_, fun τ _ ↦ by simp⟩
      change HasDerivWithinAt (fun _ : ℝ ↦ (0 : Plane))
        (gradient (modalPotential b S 0) 0) (uIcc 0 ε) τ
      rw [(isWedgePotential_modalPotential b S 0).gradient_zero]
      exact (hasDerivAt_const τ (0 : Plane)).hasDerivWithinAt
  · let a : ℝ := min (B / 2) (1 / 2)
    have hapos : 0 < a := lt_min (half_pos hBpos) (by norm_num)
    let Kbox : Set Plane := closedBall (0 : Plane) (2 * B + 2)
    have hKbox_c : IsCompact Kbox := isCompact_closedBall 0 _
    have hKbox_cv : Convex ℝ Kbox := convex_closedBall 0 _
    have h0K : (0 : Plane) ∈ Kbox := mem_closedBall_self (by linarith)
    have hM_ex : ∀ n : ℕ, ∃ Mₙ ≥ 0, ∀ p ∈ Kbox, ‖gradient (normalMode B n) p‖ ≤ Mₙ := fun n ↦ by
      obtain ⟨Mₙ, hMₙ⟩ := hKbox_c.exists_bound_of_continuousOn
        (contDiff_gradient_normalMode B n).continuous.continuousOn
      exact ⟨max Mₙ 0, le_max_right _ _, fun p hp ↦ (hMₙ p hp).trans (le_max_left _ _)⟩
    have hL_ex : ∀ n : ℕ, ∃ Lₙ : ℝ≥0, LipschitzOnWith Lₙ (gradient (normalMode B n)) Kbox :=
      fun n ↦ (contDiff_gradient_normalMode B n).contDiffOn.exists_lipschitzOnWith one_ne_zero
        hKbox_cv hKbox_c
    classical
    choose M_fn hM_nn hM_bd using hM_ex
    choose L_fn hL_lip using hL_ex
    let M : ℝ := ∑ n ∈ S, M_fn n
    have hM_ge : 0 ≤ M := Finset.sum_nonneg fun n _ ↦ hM_nn n
    let Lsum : ℝ≥0 := ∑ n ∈ S, L_fn n
    let L_unif : ℝ≥0 := ⟨R * M, mul_nonneg hR hM_ge⟩
    let ε₀ : ℝ := a / ((L_unif : ℝ) + 1)
    have hε₀ : 0 < ε₀ := by positivity
    have hm_le : (L_unif : ℝ) * ε₀ ≤ a := by
      calc (L_unif : ℝ) * (a / ((L_unif : ℝ) + 1)) = ((L_unif : ℝ) / ((L_unif : ℝ) + 1)) * a := by
            ring
        _ ≤ 1 * a := by gcongr; rw [div_le_one (by positivity)]; linarith [L_unif.2]
        _ = a := one_mul a
    refine ⟨ε₀, hε₀, fun b hb ε hε ↦ ?_⟩
    let V : Plane → ℝ := modalPotential b S B
    have hV : IsWedgePotential V := isWedgePotential_modalPotential b S B
    have hV2 : ContDiff ℝ 2 V := contDiff_modalPotential b S B
    have hV_bd : ∀ p ∈ Kbox, ‖gradient V p‖ ≤ (L_unif : ℝ) := fun p hp ↦ by
      rw [gradient_modalPotential_apply]
      calc ‖∑ n ∈ S, b n • gradient (normalMode B n) p‖
          ≤ ∑ n ∈ S, ‖b n • gradient (normalMode B n) p‖ := norm_sum_le _ _
        _ = ∑ n ∈ S, |b n| * ‖gradient (normalMode B n) p‖ :=
            Finset.sum_congr rfl fun n _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ n ∈ S, |b n| * M := Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
            ((hM_bd n p hp).trans (Finset.single_le_sum (fun k _ ↦ hM_nn k) hn)) (abs_nonneg _)
        _ = (∑ n ∈ S, |b n|) * M := (Finset.sum_mul S _ M).symm
        _ ≤ R * M := mul_le_mul_of_nonneg_right hb hM_ge
    let K_V : ℝ≥0 := ⟨R, hR⟩ * Lsum
    have hV_lip : LipschitzOnWith K_V (gradient V) Kbox := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      rw [dist_eq_norm, gradient_modalPotential_apply, gradient_modalPotential_apply,
        ← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ S, (b n • gradient (normalMode B n) p - b n • gradient (normalMode B n) q)‖
          ≤ ∑ n ∈ S, ‖b n • (gradient (normalMode B n) p - gradient (normalMode B n) q)‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by rw [smul_sub])
        _ = ∑ n ∈ S, |b n| * dist (gradient (normalMode B n) p) (gradient (normalMode B n) q) :=
            Finset.sum_congr rfl fun n _ ↦ by rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
        _ ≤ ∑ n ∈ S, |b n| * ((Lsum : ℝ) * dist p q) := by
            refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h2 : ((L_fn n : ℝ≥0) : ℝ) ≤ (Lsum : ℝ) := by
              exact_mod_cast Finset.single_le_sum (f := L_fn) (fun _ _ ↦ zero_le) hn
            exact ((hL_lip n).dist_le_mul p hp q hq).trans
              (mul_le_mul_of_nonneg_right h2 dist_nonneg)
        _ = (∑ n ∈ S, |b n|) * (Lsum : ℝ) * dist p q := by rw [← Finset.sum_mul, mul_assoc]
        _ ≤ (K_V : ℝ) * dist p q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb Lsum.2) dist_nonneg
    have hball_Kbox : ∀ s ∈ Icc (-B) B, closedBall (point2 s B) a ⊆ interior Kbox :=
        fun s hs p hp ↦ by
      rw [interior_closedBall' (0 : Plane) _, mem_ball, dist_zero_right]
      have hp_norm : ‖p - point2 s B‖ ≤ a := by simpa [mem_closedBall, dist_eq_norm] using hp
      have hs_norm : ‖point2 s B‖ ≤ 2 * B := by
        have hsq : ‖point2 s B‖ ^ 2 ≤ (2 * B) ^ 2 := by
          rw [norm_sq_point2]
          have hs2 : s ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hBpos]; exact abs_le.mpr hs)
          nlinarith
        nlinarith [norm_nonneg (point2 s B)]
      calc ‖p‖ = ‖(p - point2 s B) + point2 s B‖ := by rw [sub_add_cancel]
        _ ≤ ‖p - point2 s B‖ + ‖point2 s B‖ := norm_add_le _ _
        _ ≤ a + 2 * B := add_le_add hp_norm hs_norm
        _ < 2 * B + 2 := by linarith [min_le_right (B / 2) (1 / 2)]
    have hex_2d : ∀ s ∈ Icc (-B) B, ∃ γ : ℝ → Plane, γ 0 = point2 s B ∧
        (∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt γ (gradient V (γ τ)) (Icc (-ε₀) ε₀) τ) ∧
        ∀ τ ∈ Icc (-ε₀) ε₀, γ τ ∈ closedBall (point2 s B) a := fun s hs ↦
      exists_ode_on_symm_Icc hapos hε₀
        (fun x hx ↦ hV_bd x (interior_subset (hball_Kbox s hs hx)))
        (hV_lip.mono ((hball_Kbox s hs).trans interior_subset)) hm_le
    have hwall_pt_K : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ y ∈ closedBall B a,
        point2 (sgn * y) y ∈ Kbox := fun sgn hsgn y hy ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hy_bd : |y - B| ≤ 1 / 2 :=
        (by simpa [mem_closedBall, Real.dist_eq] using hy : |y - B| ≤ a).trans (min_le_right _ _)
      have hy_abs : |y| ≤ B + 1 / 2 := by
        calc |y| = |(y - B) + B| := by ring_nf
          _ ≤ |y - B| + |B| := abs_add_le _ _
          _ ≤ B + 1 / 2 := by rw [abs_of_pos hBpos]; linarith
      have hsq : ‖point2 (sgn * y) y‖ ^ 2 ≤ (2 * B + 2) ^ 2 := by
        rw [norm_sq_point2]
        have hs1 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hy2 : y ^ 2 ≤ (B + 1 / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (by linarith : 0 < B + 1 / 2)]; exact hy_abs)
        nlinarith [show (sgn * y) ^ 2 = y ^ 2 by rw [mul_pow, hs1, one_mul]]
      nlinarith [norm_nonneg (point2 (sgn * y) y)]
    have hex_1d : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∃ y : ℝ → ℝ, y 0 = B ∧
        (∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt y (partialY V (point2 (sgn * y τ) (y τ)))
          (Icc (-ε₀) ε₀) τ) ∧
        ∀ τ ∈ Icc (-ε₀) ε₀, 0 < y τ ∧ point2 (sgn * y τ) (y τ) ∈ Kbox := fun sgn hsgn ↦ by
      let f1 : ℝ → ℝ := fun y ↦ partialY V (point2 (sgn * y) y)
      have hf1_bd : ∀ y ∈ closedBall B a, ‖f1 y‖ ≤ (L_unif : ℝ) := fun y hy ↦ by
        have h1 : |partialY V (point2 (sgn * y) y)| ≤ ‖gradient V (point2 (sgn * y) y)‖ := by
          simpa [gradient_one_apply] using abs_coord1_le_norm (gradient V (point2 (sgn * y) y))
        simpa [f1, Real.norm_eq_abs] using h1.trans (hV_bd _ (hwall_pt_K sgn hsgn y hy))
      have hf1_lip : LipschitzOnWith (2 * K_V) f1 (closedBall B a) := by
        refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
        have hpt_dist : dist (point2 (sgn * y₁) y₁) (point2 (sgn * y₂) y₂) ≤ 2 * dist y₁ y₂ := by
          rw [dist_eq_norm, dist_eq_norm, ← point2_sub, Real.norm_eq_abs]
          have hs1 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have hsq : ‖point2 (sgn * y₁ - sgn * y₂) (y₁ - y₂)‖ ^ 2 ≤ (2 * |y₁ - y₂|) ^ 2 := by
            rw [norm_sq_point2]
            have h1 : (sgn * y₁ - sgn * y₂) ^ 2 = (y₁ - y₂) ^ 2 := by
              rw [show sgn * y₁ - sgn * y₂ = sgn * (y₁ - y₂) by ring, mul_pow, hs1, one_mul]
            nlinarith [sq_abs (y₁ - y₂), h1]
          nlinarith [norm_nonneg (point2 (sgn * y₁ - sgn * y₂) (y₁ - y₂)), abs_nonneg (y₁ - y₂)]
        have hg_dist : |f1 y₁ - f1 y₂| ≤
            dist (gradient V (point2 (sgn * y₁) y₁)) (gradient V (point2 (sgn * y₂) y₂)) := by
          simpa [f1, gradient_one_apply, PiLp.sub_apply, dist_eq_norm] using
            abs_coord1_le_norm (gradient V (point2 (sgn * y₁) y₁) -
              gradient V (point2 (sgn * y₂) y₂))
        calc dist (f1 y₁) (f1 y₂) = |f1 y₁ - f1 y₂| := Real.dist_eq _ _
          _ ≤ dist (gradient V (point2 (sgn * y₁) y₁)) (gradient V (point2 (sgn * y₂) y₂)) :=
            hg_dist
          _ ≤ (K_V : ℝ) * dist (point2 (sgn * y₁) y₁) (point2 (sgn * y₂) y₂) :=
            hV_lip.dist_le_mul _ (hwall_pt_K sgn hsgn y₁ hy₁) _ (hwall_pt_K sgn hsgn y₂ hy₂)
          _ ≤ (K_V : ℝ) * (2 * dist y₁ y₂) := mul_le_mul_of_nonneg_left hpt_dist K_V.2
          _ = ((2 * K_V : ℝ≥0) : ℝ) * dist y₁ y₂ := by push_cast; ring
      obtain ⟨y, hy0, hyd, hy_ball⟩ := exists_ode_on_symm_Icc hapos hε₀ hf1_bd hf1_lip hm_le
      refine ⟨y, hy0, hyd, fun τ hτ ↦ ?_⟩
      have hmem := hy_ball τ hτ
      have h1 : |y τ - B| ≤ B / 2 :=
        (by simpa [mem_closedBall, Real.dist_eq] using hmem : |y τ - B| ≤ a).trans (min_le_left _ _)
      exact ⟨by linarith [(abs_le.mp h1).1], hwall_pt_K sgn hsgn _ hmem⟩
    obtain ⟨yR, hyR0, hyRd, hyR_mem⟩ := hex_1d 1 (Or.inl rfl)
    obtain ⟨yL, hyL0, hyLd, hyL_mem⟩ := hex_1d (-1) (Or.inr rfl)
    have hVneg : IsWedgePotential (fun q ↦ -V q) := by
      rw [show (fun q ↦ -V q) = modalPotential (-b) S B from by
        ext q; simp [V, modalPotential_def, Finset.sum_neg_distrib]]
      exact isWedgePotential_modalPotential (-b) S B
    have hgrad_neg : ∀ p, gradient (fun q ↦ -V q) p = -gradient V p := fun p ↦ by
      change gradient (-V) p = -gradient V p
      rw [gradient_eq_point2, gradient_eq_point2, ← point2_neg]
      simp [partialX_def, partialY_def, fderiv_neg]
    have hVneg_lip : LipschitzOnWith K_V (gradient (fun q ↦ -V q)) Kbox := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      rw [dist_eq_norm, hgrad_neg, hgrad_neg, show -gradient V p - -gradient V q =
        -(gradient V p - gradient V q) by abel, norm_neg]
      exact hV_lip.dist_le_mul p hp q hq
    choose γ hγ0 hγd hγ_ball using hex_2d
    have hγ_wedge : ∀ s (hs : s ∈ Icc (-B) B), ∀ τ ∈ Icc (-ε₀) ε₀, γ s hs τ ∈ wedgeDomain := by
      intro s hs τ hτ
      rcases eq_or_lt_of_le hs.2 with hs_eqB | hs_lt_B
      · subst s
        have hαR_d : ∀ t ∈ Icc (-ε₀) ε₀, HasDerivWithinAt (fun t ↦ point2 (yR t) (yR t))
            (gradient V (point2 (yR t) (yR t))) (Icc (-ε₀) ε₀) t := fun t ht ↦ by
          have hd := (hasDerivAt_point2 (hasDerivAt_id' (yR t))
            (hasDerivAt_id' (yR t))).scomp_hasDerivWithinAt t (hyRd t ht)
          simp only [Function.comp_def, one_mul] at hd
          rw [gradient_eq_point2, hV.wallNeumann.partialX_eq_partialY (hyR_mem t ht).1]
          simpa [← point2_smul] using hd
        have heq := wall_ode_unique_Icc hV_lip (hγd B hs) hαR_d
          (fun t ht ↦ interior_subset (hball_Kbox B hs (hγ_ball B hs t ht)))
          (fun t ht ↦ by simpa [one_mul] using (hyR_mem t ht).2)
          (by rw [hγ0 B hs, hyR0]) τ hτ
        rw [heq, mem_wedgeDomain_iff, point2_zero_apply, point2_one_apply,
          abs_of_pos (hyR_mem τ hτ).1]
      · rcases eq_or_lt_of_le hs.1 with hs_eq | hnegB_lt_s
        · have hs_eq' : s = -B := hs_eq.symm
          subst hs_eq'
          have hαL_d : ∀ t ∈ Icc (-ε₀) ε₀, HasDerivWithinAt (fun t ↦ point2 (-yL t) (yL t))
              (gradient V (point2 (-yL t) (yL t))) (Icc (-ε₀) ε₀) t := fun t ht ↦ by
            have hd := (hasDerivAt_point2 (hasDerivAt_neg (yL t))
              (hasDerivAt_id' (yL t))).scomp_hasDerivWithinAt t (hyLd t ht)
            simp only [Function.comp_def, neg_mul, one_mul] at hd
            rw [gradient_eq_point2, hV.wallNeumann.partialX_neg_eq_neg_partialY (hyL_mem t ht).1]
            convert hd using 1; ext i; fin_cases i <;> simp
          have heq := wall_ode_unique_Icc hV_lip (hγd (-B) hs) hαL_d
            (fun t ht ↦ interior_subset (hball_Kbox (-B) hs (hγ_ball (-B) hs t ht)))
            (fun t ht ↦ by simpa using (hyL_mem t ht).2) (by rw [hγ0 (-B) hs, hyL0]) τ hτ
          rw [heq, mem_wedgeDomain_iff, point2_zero_apply, point2_one_apply, abs_neg,
            abs_of_pos (hyL_mem τ hτ).1]
        · have hint0 : γ s hs 0 ∈ wedgeInterior := by
            rw [hγ0 s hs, mem_wedgeInterior_iff, point2_zero_apply, point2_one_apply, abs_lt]
            exact ⟨hnegB_lt_s, hs_lt_B⟩
          rcases le_total 0 τ with h0 | h0
          · exact wedgeInterior_forward_invariant_Icc hV hV2 hV_lip h0K (T := ε₀) hint0
              (fun t ht ↦ hball_Kbox s hs (hγ_ball s hs t ⟨by linarith [ht.1], ht.2⟩))
              (fun t ht ↦ (hγd s hs t ⟨by linarith [ht.1], ht.2⟩).mono
                (Icc_subset_Icc_left (by linarith))) τ ⟨h0, hτ.2⟩
          · have hmaps : MapsTo Neg.neg (Icc 0 ε₀) (Icc (-ε₀) ε₀) :=
              fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
            have hrev_d : ∀ t ∈ Icc 0 ε₀, HasDerivWithinAt (fun x ↦ γ s hs (-x))
                (gradient (fun q ↦ -V q) (γ s hs (-t))) (Icc 0 ε₀) t := fun t ht ↦ by
              rw [hgrad_neg]
              simpa [Function.comp_def] using
                (hγd s hs (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
            simpa using wedgeInterior_forward_invariant_Icc hVneg hV2.neg hVneg_lip h0K (T := ε₀)
              (by simpa using hint0)
              (fun t ht ↦ hball_Kbox s hs (hγ_ball s hs (-t) (hmaps ht)))
              hrev_d (-τ) ⟨by linarith, by linarith [hτ.1]⟩
    let r : ℝ → ℝ → Plane := fun τ s ↦ if hs : s ∈ Icc (-B) B then γ s hs τ else 0
    refine ⟨fun s ↦ r ε s, ?_⟩
    rw [isSurfaceFlowMap_def]; simp_rw [isSurfaceFlowFamily_def, isWedgeFlowCurve_def]
    refine ⟨r, fun s hs ↦ ?_, fun _ _ ↦ rfl⟩
    have hr_eq : ∀ τ, r τ s = γ s hs τ :=
      fun τ ↦ by dsimp only [r]; exact dite_eq_left hs
    have hsub_ε : uIcc 0 ε ⊆ Icc (-ε₀) ε₀ := by
      obtain ⟨h1, h2⟩ := abs_le.mp hε
      exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨h1, h2⟩
    simp_rw [hr_eq]
    exact ⟨hγ0 s hs, fun τ hτ ↦ (hγd s hs τ (hsub_ε hτ)).mono hsub_ε,
      fun τ hτ ↦ hγ_wedge s hs τ (hsub_ε hτ)⟩

end Papers.arxiv_2205_01585
