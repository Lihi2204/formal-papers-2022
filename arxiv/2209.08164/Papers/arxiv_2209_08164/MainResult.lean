module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08164.VariationalBVP

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Analogue of Peano's Theorem for Nonlocal Multipoint BVPs (`arXiv:2209.08164`, Theorem 3.1)

Complete formalization of Section 3 (, `main.tex:193-433`) of
`arXiv:2209.08164`, establishing existence on `(a, b)`, membership in the solution space of the
variational equation `(\ref{var})`, and exact multipoint-integral variational boundary conditions
for the parameter derivatives of `u(s; x_1, ..., x_k, y_{01}, ..., y_{m_k-1,k}, p, c, d)`:
- `mainresult_part_a_left` and `mainresult_part_a_last`: Theorem 3.1`(a)` (`main.tex:201-215`)
  for `Y_{rl}(x) = ∂u/∂y_{rl}(x)` (`1 ≤ l ≤ k - 1`) and `Y_{rk}(x) = ∂u/∂y_{rk}(x)`.
- `mainresult_part_b_left` and `mainresult_part_b_last`: Theorem 3.1`(b)` (`main.tex:217-229`)
  for `X_l(x) = ∂u/∂x_l(x)` (`1 ≤ l ≤ k - 1`) and `X_k(x) = ∂u/∂x_k(x)`.
- `mainresult_part_c`: Theorem 3.1`(c)` (`main.tex:231-235`) for `C(x) = ∂u/∂c(x)` (with the
  sharp `+p u(c)` boundary value; `main.tex:234` prints `-p u(c)` with a sign slip, documented in
  `README.md#formalization-notes` and `ErrataWitnesses.lean`).
- `mainresult_part_d`: Theorem 3.1`(d)` (`main.tex:237-241`) for `D(x) = ∂u/∂d(x)` (with the
  sharp `-p u(d)` boundary value; `main.tex:240` prints `+p u(d)` with a sign slip, documented in
  `README.md#formalization-notes` and `ErrataWitnesses.lean`).
- `mainresult_part_e`: Theorem 3.1`(e)` (`main.tex:243-247`) for `P(x) = ∂u/∂p(x)`.
- `mainresult_joint_witness`: non-degenerate joint instantiation of all hypotheses `(i)–(v)` on
  `u'' = 0` over `(0, 3)` with `u(1) = 0` and `u(2) + ∫_1^2 u(s) ds = 3`.

## Main declarations

- `Papers.arxiv_2209_08164.mainresult_part_a_left`
- `Papers.arxiv_2209_08164.mainresult_part_a_last`
- `Papers.arxiv_2209_08164.mainresult_part_b_left`
- `Papers.arxiv_2209_08164.mainresult_part_b_last`
- `Papers.arxiv_2209_08164.mainresult_part_c`
- `Papers.arxiv_2209_08164.mainresult_part_d`
- `Papers.arxiv_2209_08164.mainresult_part_e`
- `Papers.arxiv_2209_08164.mainresult_joint_witness`

## Source correspondence

- `main.tex` (`arXiv:2209.08164`):
  - Theorem 3.1 (, `main.tex:197-249`):
    - Part `(a)` (`main.tex:201-215`): `mainresult_part_a_left`, `mainresult_part_a_last`.
    - Part `(b)` (`main.tex:217-229`): `mainresult_part_b_left`, `mainresult_part_b_last`.
    - Part `(c)` (`main.tex:231-235`): `mainresult_part_c`.
    - Part `(d)` (`main.tex:237-241`): `mainresult_part_d`.
    - Part `(e)` (`main.tex:243-247`): `mainresult_part_e`.
-/

public section

open Filter Function intervalIntegral Matrix MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. Master Curve-Differentiation Lemma for `bvpSol` -/

section CurveVariational

private lemma isVariationalSol_congr_sol {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    {y₁ y₂ z : ℝ → ℝ} (hy : EqOn y₁ y₂ (Ioo a b))
    (hz : IsVariationalSol n f a b y₁ z) :
    IsVariationalSol n f a b y₂ z := by
  rw [isVariationalSol_iff] at hz ⊢
  refine ⟨hz.1, fun x hx ↦ ?_⟩
  have hev : y₁ =ᶠ[𝓝 x] y₂ := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hy
  have hjet : jetVec n y₁ x = jetVec n y₂ x := by
    ext i
    simp only [jetVec_apply]
    exact (hev.iteratedDeriv (i : ℕ)).eq_of_nhds
  rw [← hjet]
  exact hz.2 x hx

private lemma isVariationalSol_congr_var {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    {y z₁ z₂ : ℝ → ℝ} (hz_eq : EqOn z₁ z₂ (Ioo a b))
    (hz₁ : IsVariationalSol n f a b y z₁) :
    IsVariationalSol n f a b y z₂ := by
  rw [isVariationalSol_iff] at hz₁ ⊢
  refine ⟨hz₁.1.congr hz_eq.symm, fun x hx ↦ ?_⟩
  have hev : z₁ =ᶠ[𝓝 x] z₂ := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hz_eq
  have hdn : iteratedDeriv n z₂ x = iteratedDeriv n z₁ x := (hev.iteratedDeriv n).eq_of_nhds.symm
  rw [hdn, hz₁.2 x hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdi : iteratedDeriv (i : ℕ) z₂ x = iteratedDeriv (i : ℕ) z₁ x :=
    (hev.iteratedDeriv (i : ℕ)).eq_of_nhds.symm
  rw [hdi]

private lemma companionField_jetVec_sol {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y) {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin n) :
    companionField n f t (jetVec n y t) i = iteratedDeriv ((i : ℕ) + 1) y t := by
  simp only [companionField_apply]
  split_ifs with hlt
  · simp [jetVec_apply]
  · have hi_eq : (i : ℕ) + 1 = n := by have := i.isLt; omega
    rw [hi_eq, hy.2 t ht]

private lemma bvpSol_curve_variational {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 θ₀.2.2.2.2 y)
    {θ : ℝ → BVPParam k m} {dθ : BVPParam k m}
    (hθ0 : θ 0 = θ₀) (hθ_deriv : HasDerivAt θ dθ 0) :
    let γ₀ := jetVec n y x₀
    let u := bvpSol hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀
    let w : ℝ → ℝ := fun s ↦ deriv (fun h : ℝ ↦ u (θ h) s) 0
    (∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (θ h) s) (w s) 0) ∧
    IsVariationalSol n f a b y w ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
      iteratedDeriv ((i : ℕ) + 1) y (θ₀.1 j) * dθ.1 j +
        iteratedDeriv (i : ℕ) w (θ₀.1 j) = dθ.2.2.2.2 j i) ∧
    ∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv ((i : ℕ) + 1) y (θ₀.1 ⟨k - 1, by omega⟩) * dθ.1 ⟨k - 1, by omega⟩ +
        iteratedDeriv (i : ℕ) w (θ₀.1 ⟨k - 1, by omega⟩) +
        θ₀.2.2.2.1 * y θ₀.2.2.1 * dθ.2.2.1 -
        θ₀.2.2.2.1 * y θ₀.2.1 * dθ.2.1 +
        (∫ s in θ₀.2.1..θ₀.2.2.1, y s) * dθ.2.2.2.1 +
        ∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * w s =
      dθ.2.2.2.2 ⟨k - 1, by omega⟩ i := by
  intro γ₀ u w
  let γ := bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀
  let dγ : Fin n → ℝ := fderiv ℝ γ θ₀ dθ
  have hγ_cd := contDiffAt_bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀
  have hγ_deriv : HasDerivAt (fun h : ℝ ↦ γ (θ h)) dγ 0 := by
    have hd1 : HasFDerivAt γ (fderiv ℝ γ θ₀) (θ 0) := by
      rw [hθ0]
      exact (hγ_cd.differentiableAt one_ne_zero).hasFDerivAt
    simpa only [dγ, Function.comp_def] using hd1.comp_hasDerivAt 0 hθ_deriv
  let w₀ : ℝ → ℝ := ∑ r : Fin n, dγ r • alphaSol n f a b x₀ γ₀ r
  have hdγ_expand : dγ = ∑ r : Fin n, dγ r • Pi.single r 1 := by
    ext q; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hjet_curve : ∀ s ∈ Ioo a b,
      HasDerivAt (fun h : ℝ ↦ jetVec n (u (θ h)) s)
        (fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') s) γ₀ dγ) 0 := by
    intro s hs
    have hcd := contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hs γ₀
    have hd1 := (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hγ0 : γ (θ 0) = γ₀ := by
      rw [hθ0]
      exact bvpInitJet_self hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀
    rw [← hγ0] at hd1
    have hcomp := hd1.comp_hasDerivAt 0 hγ_deriv
    rw [hγ0] at hcomp
    simpa only [u, bvpSol_apply, Function.comp_def] using hcomp
  have hfd_w₀ : ∀ s ∈ Ioo a b, ∀ q : Fin n,
      (fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') s) γ₀ dγ) q =
        iteratedDeriv (q : ℕ) w₀ s := by
    intro s hs q
    have hcd_r : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ (q : ℕ) (dγ r • alphaSol n f a b x₀ γ₀ r) s := fun r _ ↦
      ((isOpen_Ioo.contDiffOn_iff.mp
        (peano_part_a hn hI hII hIII hx₀ γ₀ r).2.1.1) hs).of_le
        (Nat.cast_le.mpr q.isLt.le) |>.const_smul (dγ r)
    rw [iteratedDeriv_sum hcd_r]
    simp only [iteratedDeriv_const_smul_field, smul_eq_mul]
    conv_lhs => rw [hdγ_expand]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fderiv_jetVec_ivpSol_single hn hI hII hIII hx₀ hs γ₀ r q]
  have hw_hasDeriv : ∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (θ h) s) (w₀ s) 0 := by
    intro s hs
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      ⟨0, hn⟩).hasFDerivAt.comp_hasDerivAt 0 (hjet_curve s hs)
    have hval := hfd_w₀ s hs ⟨0, hn⟩
    rw [iteratedDeriv_zero] at hval
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, jetVec_apply,
      Fin.val_zero, iteratedDeriv_zero, hval] using hd
  have hw_eq_w₀ : EqOn w w₀ (Ioo a b) := fun s hs ↦ (hw_hasDeriv s hs).deriv
  have hw_deriv_all : ∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (θ h) s) (w s) 0 := by
    intro s hs
    rw [hw_eq_w₀ hs]
    exact hw_hasDeriv s hs
  have hy_eq_ivp : EqOn (ivpSol n f a b x₀ γ₀) y (Ioo a b) :=
    (eqOn_ivpSol_of_isNthOrderODESol hI hII hIII hx₀ hy).symm
  have hw₀_var : IsVariationalSol n f a b y w₀ :=
    isVariationalSol_congr_sol hy_eq_ivp
      (IsVariationalSol.sum Finset.univ fun r _ ↦
        ((peano_part_a hn hI hII hIII hx₀ γ₀ r).2.1).smul _)
  have hw_var : IsVariationalSol n f a b y w :=
    isVariationalSol_congr_var hw_eq_w₀.symm hw₀_var
  have hev_spec := (eventually_bvpSol_spec hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV hy hy_bc).2
  have hev_h : ∀ᶠ h : ℝ in 𝓝 0,
      SatisfiesBoundaryConds k hk m (θ h).1 (θ h).2.1 (θ h).2.2.1 (θ h).2.2.2.1
        (θ h).2.2.2.2 (u (θ h)) := by
    have hcont_θ : ContinuousAt θ 0 := hθ_deriv.continuousAt
    unfold ContinuousAt at hcont_θ
    rw [hθ0] at hcont_θ
    filter_upwards [hcont_θ.eventually hev_spec] with h hh
    exact hh.2
  have h_pt_deriv : ∀ j : Fin k, ∀ i : Fin (m j),
      HasDerivAt (fun h : ℝ ↦ iteratedDeriv (i : ℕ) (u (θ h)) ((θ h).1 j))
        (iteratedDeriv ((i : ℕ) + 1) y (θ₀.1 j) * dθ.1 j +
          iteratedDeriv (i : ℕ) w (θ₀.1 j)) 0 := by
    intro j i
    have hlt_n : (i : ℕ) < n := by
      have hle_sum : m j ≤ ∑ r : Fin k, m r :=
        Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hjoint := (contDiffAt_jetVec_ivpSol_joint hn hI hII hIII hx₀ (ht₀ j) γ₀).2
    have htj_deriv : HasDerivAt (fun h : ℝ ↦ (θ h).1 j) (dθ.1 j) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
        0 ((ContinuousLinearMap.fst ℝ (Fin k → ℝ)
          (ℝ × ℝ × ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hθ_deriv)
    have hpair_deriv : HasDerivAt (fun h : ℝ ↦ ((θ h).1 j, γ (θ h))) (dθ.1 j, dγ) 0 :=
      htj_deriv.prodMk hγ_deriv
    have hpair0 : ((θ 0).1 j, γ (θ 0)) = (θ₀.1 j, γ₀) := by
      rw [hθ0]
      simp [γ, bvpInitJet_self]
    rw [← hpair0] at hjoint
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      ⟨(i : ℕ), hlt_n⟩).hasFDerivAt.comp_hasDerivAt 0 (hjoint.comp_hasDerivAt 0 hpair_deriv)
    have hev_w : w =ᶠ[𝓝 (θ₀.1 j)] w₀ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (ht₀ j).1 (ht₀ j).2) hw_eq_w₀
    have hwi : iteratedDeriv (i : ℕ) w (θ₀.1 j) = iteratedDeriv (i : ℕ) w₀ (θ₀.1 j) :=
      (hev_w.iteratedDeriv (i : ℕ)).eq_of_nhds
    have hev_y0 : ivpSol n f a b x₀ γ₀ =ᶠ[𝓝 (θ₀.1 j)] y :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (ht₀ j).1 (ht₀ j).2) hy_eq_ivp
    have hjet0 : jetVec n (ivpSol n f a b x₀ γ₀) (θ₀.1 j) = jetVec n y (θ₀.1 j) := by
      ext r
      simp only [jetVec_apply]
      exact (hev_y0.iteratedDeriv (r : ℕ)).eq_of_nhds
    have hval_eq :
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ), hlt_n⟩)
          (((ContinuousLinearMap.toSpanSingleton ℝ
              (companionField n f (θ₀.1 j) (jetVec n (ivpSol n f a b x₀ γ₀) (θ₀.1 j)))).coprod
            (fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') (θ₀.1 j)) γ₀))
            (dθ.1 j, dγ))) =
        iteratedDeriv ((i : ℕ) + 1) y (θ₀.1 j) * dθ.1 j +
          iteratedDeriv (i : ℕ) w (θ₀.1 j) := by
      simp only [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coprod_apply, Pi.add_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul,
        hjet0, companionField_jetVec_sol hy (ht₀ j), hfd_w₀ (θ₀.1 j) (ht₀ j), hwi]
      ring
    rw [hval_eq] at hcomp
    simpa only [u, bvpSol_apply, Function.comp_def, ContinuousLinearMap.proj_apply, jetVec_apply]
      using hcomp
  refine ⟨hw_deriv_all, hw_var, fun j hlt i ↦ ?_, fun i ↦ ?_⟩
  · have h_ev_eq : (fun h : ℝ ↦ iteratedDeriv (i : ℕ) (u (θ h)) ((θ h).1 j)) =ᶠ[𝓝 0]
        fun h : ℝ ↦ (θ h).2.2.2.2 j i := by
      filter_upwards [hev_h] with h hh
      rw [satisfiesBoundaryConds_iff] at hh
      exact hh.1 j hlt i
    have hrhs_deriv : HasDerivAt (fun h : ℝ ↦ (θ h).2.2.2.2 j i) (dθ.2.2.2.2 j i) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m j) ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt 0
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun r : Fin k ↦ Fin (m r) → ℝ)
          j).hasFDerivAt.comp_hasDerivAt 0
          ((ContinuousLinearMap.snd ℝ ℝ (BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt
                0 ((ContinuousLinearMap.snd ℝ (Fin k → ℝ)
                  (ℝ × ℝ × ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hθ_deriv)))))
    exact ((h_pt_deriv j i).congr_of_eventuallyEq h_ev_eq.symm).unique hrhs_deriv
  · let j_last : Fin k := ⟨k - 1, by omega⟩
    have h_ev_eq : ((fun h : ℝ ↦ iteratedDeriv (i : ℕ) (u (θ h)) ((θ h).1 j_last)) +
        fun h : ℝ ↦ ∫ s in (θ h).2.1..(θ h).2.2.1, (θ h).2.2.2.1 * u (θ h) s) =ᶠ[𝓝 0]
        fun h : ℝ ↦ (θ h).2.2.2.2 j_last i := by
      filter_upwards [hev_h] with h hh
      rw [satisfiesBoundaryConds_iff] at hh
      exact hh.2 i
    have hsnd1 : HasDerivAt (fun h : ℝ ↦ (θ h).2) dθ.2 0 :=
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ)
        (ℝ × ℝ × ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hθ_deriv
    have hξ_deriv : HasDerivAt (fun h : ℝ ↦ (θ h).2.1) dθ.2.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hsnd1
    have hsnd2 : HasDerivAt (fun h : ℝ ↦ (θ h).2.2) dθ.2.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hsnd1
    have hΔ_deriv : HasDerivAt (fun h : ℝ ↦ (θ h).2.2.1) dθ.2.2.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hsnd2
    have hsnd3 : HasDerivAt (fun h : ℝ ↦ (θ h).2.2.2) dθ.2.2.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hsnd2
    have hρ_deriv : HasDerivAt (fun h : ℝ ↦ (θ h).2.2.2.1) dθ.2.2.2.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hsnd3
    have hybc_deriv : HasDerivAt (fun h : ℝ ↦ (θ h).2.2.2.2) dθ.2.2.2.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ (BoundaryVec k m)).hasFDerivAt.comp_hasDerivAt 0 hsnd3
    let P : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ ∫ s in x₀..p.1, ivpSol n f a b x₀ p.2 s
    have hprim_deriv : ∀ (ξ : ℝ → ℝ) (dξ ξ₀ : ℝ),
        ξ 0 = ξ₀ → ξ₀ ∈ Ioo a b → HasDerivAt ξ dξ 0 →
        HasDerivAt (fun h : ℝ ↦ P (ξ h, γ (θ h)))
          (y ξ₀ * dξ + ∫ s in x₀..ξ₀, w₀ s) 0 := by
      intro ξ dξ ξ₀ hξ_eq hξ_mem hξ_d
      have hfd := hasFDerivAt_ivpSol_primitive hn hI hII hIII hx₀ hξ_mem γ₀
      have hp0 : (ξ 0, γ (θ 0)) = (ξ₀, γ₀) := by
        rw [hξ_eq, hθ0]
        simp [γ, bvpInitJet_self]
      have hpair_ξ : HasDerivAt (fun h : ℝ ↦ (ξ h, γ (θ h))) (dξ, dγ) 0 :=
        hξ_d.prodMk hγ_deriv
      rw [← hp0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hpair_ξ
      have hint_w₀ : ∀ s₀ : Finset (Fin n),
          (∑ r ∈ s₀, (∫ s in x₀..ξ₀, alphaSol n f a b x₀ γ₀ r s) * dγ r) =
            ∫ s in x₀..ξ₀, ∑ r ∈ s₀, dγ r * alphaSol n f a b x₀ γ₀ r s := by
        intro s₀
        induction s₀ using Finset.induction_on with
        | empty => simp
        | @insert r s' hnm ih_s =>
          simp only [Finset.sum_insert hnm]
          have hi1 : IntervalIntegrable (fun s ↦ dγ r * alphaSol n f a b x₀ γ₀ r s)
              volume x₀ ξ₀ := by
            have hc1 := ((peano_part_a hn hI hII hIII hx₀ γ₀ r).2.1.1).continuousOn
            exact ((continuousOn_const.mul hc1).mono
              (ordConnected_Ioo.uIcc_subset hx₀ hξ_mem)).intervalIntegrable
          have hi2 : IntervalIntegrable
              (fun s ↦ ∑ r' ∈ s', dγ r' * alphaSol n f a b x₀ γ₀ r' s) volume x₀ ξ₀ := by
            have hsum_c : ∀ s₁ : Finset (Fin n), ContinuousOn
                (fun s ↦ ∑ r' ∈ s₁, dγ r' * alphaSol n f a b x₀ γ₀ r' s) (Ioo a b) := by
              intro s₁
              induction s₁ using Finset.induction_on with
              | empty => simp [continuousOn_const]
              | @insert r' s'' hnm' ih_c =>
                simp only [Finset.sum_insert hnm']
                exact (continuousOn_const.mul
                  ((peano_part_a hn hI hII hIII hx₀ γ₀ r').2.1.1).continuousOn).add ih_c
            exact ((hsum_c s').mono (ordConnected_Ioo.uIcc_subset hx₀ hξ_mem)).intervalIntegrable
          rw [intervalIntegral.integral_add hi1 hi2, ih_s, intervalIntegral.integral_const_mul,
            mul_comm (dγ r)]
      have hval_eq :
          (((ContinuousLinearMap.toSpanSingleton ℝ (ivpSol n f a b x₀ γ₀ ξ₀)).coprod
            (∑ r : Fin n, (∫ s in x₀..ξ₀, alphaSol n f a b x₀ γ₀ r s) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r)) (dξ, dγ)) =
          y ξ₀ * dξ + ∫ s in x₀..ξ₀, w₀ s := by
        simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
          sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
          smul_eq_mul, hy_eq_ivp hξ_mem, hint_w₀ Finset.univ, w₀, Finset.sum_apply]
        ring
      rwa [hval_eq] at hcomp
    have hP_Δ := hprim_deriv (fun h ↦ (θ h).2.2.1) dθ.2.2.1 θ₀.2.2.1
      (congrArg (fun q : BVPParam k m ↦ q.2.2.1) hθ0) hΔ₀ hΔ_deriv
    have hP_ξ := hprim_deriv (fun h ↦ (θ h).2.1) dθ.2.1 θ₀.2.1
      (congrArg (fun q : BVPParam k m ↦ q.2.1) hθ0) hξ₀ hξ_deriv
    have hP_diff := hP_Δ.sub hP_ξ
    have hρ0 : (θ 0).2.2.2.1 = θ₀.2.2.2.1 := congrArg (fun q : BVPParam k m ↦ q.2.2.2.1) hθ0
    have hP0 : P ((θ 0).2.2.1, γ (θ 0)) - P ((θ 0).2.1, γ (θ 0)) =
        ∫ s in θ₀.2.1..θ₀.2.2.1, y s := by
      have hp0_eq : ((θ 0).2.2.1, γ (θ 0)) = (θ₀.2.2.1, γ₀) ∧
          ((θ 0).2.1, γ (θ 0)) = (θ₀.2.1, γ₀) := by
        rw [hθ0]; simp [γ, bvpInitJet_self]
      rw [hp0_eq.1, hp0_eq.2]
      dsimp only [P]
      have hcont_ivp := (isNthOrderODESol_ivpSol hIII hx₀ γ₀).1.continuousOn
      have hi1 : IntervalIntegrable (ivpSol n f a b x₀ γ₀) volume θ₀.2.1 x₀ :=
        (hcont_ivp.mono (ordConnected_Ioo.uIcc_subset hξ₀ hx₀)).intervalIntegrable
      have hi2 : IntervalIntegrable (ivpSol n f a b x₀ γ₀) volume x₀ θ₀.2.2.1 :=
        (hcont_ivp.mono (ordConnected_Ioo.uIcc_subset hx₀ hΔ₀)).intervalIntegrable
      rw [intervalIntegral.integral_symm θ₀.2.1 x₀, sub_neg_eq_add, add_comm,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact intervalIntegral.integral_congr fun s hs ↦
        hy_eq_ivp (ordConnected_Ioo.uIcc_subset hξ₀ hΔ₀ hs)
    have hmul_deriv := hρ_deriv.mul hP_diff
    simp only [Pi.sub_apply] at hmul_deriv
    rw [hρ0, hP0] at hmul_deriv
    have hw_int_eq : (∫ s in x₀..θ₀.2.2.1, w₀ s) - (∫ s in x₀..θ₀.2.1, w₀ s) =
        ∫ s in θ₀.2.1..θ₀.2.2.1, w s := by
      have hcont_w₀ := hw₀_var.1.continuousOn
      have hi1 : IntervalIntegrable w₀ volume θ₀.2.1 x₀ :=
        (hcont_w₀.mono (ordConnected_Ioo.uIcc_subset hξ₀ hx₀)).intervalIntegrable
      have hi2 : IntervalIntegrable w₀ volume x₀ θ₀.2.2.1 :=
        (hcont_w₀.mono (ordConnected_Ioo.uIcc_subset hx₀ hΔ₀)).intervalIntegrable
      rw [intervalIntegral.integral_symm θ₀.2.1 x₀, sub_neg_eq_add, add_comm,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact intervalIntegral.integral_congr fun s hs ↦
        (hw_eq_w₀ (ordConnected_Ioo.uIcc_subset hξ₀ hΔ₀ hs)).symm
    have hderiv_simplify :
        dθ.2.2.2.1 * (∫ s in θ₀.2.1..θ₀.2.2.1, y s) +
          θ₀.2.2.2.1 * ((y θ₀.2.2.1 * dθ.2.2.1 + ∫ s in x₀..θ₀.2.2.1, w₀ s) -
            (y θ₀.2.1 * dθ.2.1 + ∫ s in x₀..θ₀.2.1, w₀ s)) =
        θ₀.2.2.2.1 * y θ₀.2.2.1 * dθ.2.2.1 -
          θ₀.2.2.2.1 * y θ₀.2.1 * dθ.2.1 +
          (∫ s in θ₀.2.1..θ₀.2.2.1, y s) * dθ.2.2.2.1 +
          ∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * w s := by
      have hlin : (y θ₀.2.2.1 * dθ.2.2.1 + ∫ s in x₀..θ₀.2.2.1, w₀ s) -
          (y θ₀.2.1 * dθ.2.1 + ∫ s in x₀..θ₀.2.1, w₀ s) =
          y θ₀.2.2.1 * dθ.2.2.1 - y θ₀.2.1 * dθ.2.1 + ∫ s in θ₀.2.1..θ₀.2.2.1, w s := by
        rw [← hw_int_eq]; ring
      rw [hlin, intervalIntegral.integral_const_mul]
      ring
    rw [hderiv_simplify] at hmul_deriv
    have hint_ev_eq : (fun h : ℝ ↦ (θ h).2.2.2.1 *
        (P ((θ h).2.2.1, γ (θ h)) - P ((θ h).2.1, γ (θ h)))) =ᶠ[𝓝 0]
        fun h : ℝ ↦ ∫ s in (θ h).2.1..(θ h).2.2.1, (θ h).2.2.2.1 * u (θ h) s := by
      have hcont_ξ : ContinuousAt (fun h : ℝ ↦ (θ h).2.1) 0 := hξ_deriv.continuousAt
      have hcont_Δ : ContinuousAt (fun h : ℝ ↦ (θ h).2.2.1) 0 := hΔ_deriv.continuousAt
      have hξ0' : (θ 0).2.1 = θ₀.2.1 := congrArg (fun q : BVPParam k m ↦ q.2.1) hθ0
      have hΔ0' : (θ 0).2.2.1 = θ₀.2.2.1 := congrArg (fun q : BVPParam k m ↦ q.2.2.1) hθ0
      unfold ContinuousAt at hcont_ξ hcont_Δ
      dsimp only at hcont_ξ hcont_Δ
      rw [hξ0'] at hcont_ξ
      rw [hΔ0'] at hcont_Δ
      filter_upwards [hcont_ξ.eventually (Ioo_mem_nhds hξ₀.1 hξ₀.2),
        hcont_Δ.eventually (Ioo_mem_nhds hΔ₀.1 hΔ₀.2)] with h hξh hΔh
      dsimp only [P, u]
      rw [bvpSol_apply]
      have hcont_h := (isNthOrderODESol_ivpSol hIII hx₀ (γ (θ h))).1.continuousOn
      have hi1 : IntervalIntegrable (ivpSol n f a b x₀ (γ (θ h))) volume (θ h).2.1 x₀ :=
        (hcont_h.mono (ordConnected_Ioo.uIcc_subset hξh hx₀)).intervalIntegrable
      have hi2 : IntervalIntegrable (ivpSol n f a b x₀ (γ (θ h))) volume x₀ (θ h).2.2.1 :=
        (hcont_h.mono (ordConnected_Ioo.uIcc_subset hx₀ hΔh)).intervalIntegrable
      rw [intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_symm (θ h).2.1 x₀]
      ring
    have hlhs_deriv := (h_pt_deriv j_last i).add (hmul_deriv.congr_of_eventuallyEq hint_ev_eq.symm)
    have hrhs_deriv : HasDerivAt (fun h : ℝ ↦ (θ h).2.2.2.2 j_last i) (dθ.2.2.2.2 j_last i) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m j_last) ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt 0
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun r : Fin k ↦ Fin (m r) → ℝ)
          j_last).hasFDerivAt.comp_hasDerivAt 0 hybc_deriv)
    have huniq := (hlhs_deriv.congr_of_eventuallyEq h_ev_eq.symm).unique hrhs_deriv
    convert huniq using 1
    ring

end CurveVariational

/-! ### 2. Main Result: Theorem 3.1 (, `main.tex:197-249`) -/

section MainTheorem

/-- **Theorem 3.1 Part `(a)` (`1 ≤ l ≤ k - 1`)** (`main.tex:201-208`): for each `l` with
`(l : ℕ) < k - 1` and `r : Fin (m l)`, `Y_{rl}(s) := ∂u/∂y_{rl}(s)` exists on `(a, b)`, solves
the variational equation `(\ref{var})` along `y`, and satisfies
`Y_{rl}^{(i)}(x_j) = 0` (`j < k - 1, j ≠ l`), `Y_{rl}^{(i)}(x_l) = 0` (`i ≠ r`),
`Y_{rl}^{(r)}(x_l) = 1`, and `Y_{rl}^{(i)}(x_k) + ∫_c^d p Y_{rl}(s) ds = 0`. -/
theorem mainresult_part_a_left {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    {y_bc : BoundaryVec k m} {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m x c d p y_bc y)
    (l : Fin k) (hl : (l : ℕ) < k - 1) (r : Fin (m l)) :
    let u := bvpSol hn hk m hm hI hII hIII hx₀ (θ₀ := (x, c, d, p, y_bc)) hx hc hd hV
      (jetVec n y x₀)
    let dy_bc : BoundaryVec k m := fun j i ↦
      if hj : j = l then (if (hj ▸ i) = r then 1 else 0) else 0
    let Y_rl : ℝ → ℝ := fun s ↦ deriv (fun h : ℝ ↦ u (x, c, d, p, y_bc + h • dy_bc) s) 0
    (∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (x, c, d, p, y_bc + h • dy_bc) s) (Y_rl s) 0) ∧
    IsVariationalSol n f a b y Y_rl ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → j ≠ l → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) Y_rl (x j) = 0) ∧
    (∀ i : Fin (m l), i ≠ r → iteratedDeriv (i : ℕ) Y_rl (x l) = 0) ∧
    iteratedDeriv (r : ℕ) Y_rl (x l) = 1 ∧
    ∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv (i : ℕ) Y_rl (x ⟨k - 1, by omega⟩) + ∫ s in c..d, p * Y_rl s = 0 := by
  intro u dy_bc Y_rl
  let θ : ℝ → BVPParam k m := fun h ↦ (x, c, d, p, y_bc + h • dy_bc)
  let dθ : BVPParam k m := (0, 0, 0, 0, dy_bc)
  let θ₀ : BVPParam k m := (x, c, d, p, y_bc)
  have hθ0 : θ 0 = θ₀ := by simp [θ, θ₀]
  have hθ_deriv : HasDerivAt θ dθ 0 := by
    have h4 : HasDerivAt (fun h : ℝ ↦ y_bc + h • dy_bc) dy_bc 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const dy_bc).const_add y_bc
    exact (hasDerivAt_const (0 : ℝ) x).prodMk
      ((hasDerivAt_const (0 : ℝ) c).prodMk
        ((hasDerivAt_const (0 : ℝ) d).prodMk
          ((hasDerivAt_const (0 : ℝ) p).prodMk h4)))
  obtain ⟨hd, hvar, hint, hlast⟩ :=
    bvpSol_curve_variational hn hk m hm hI hII hIII hx₀ hx hc hd hV hy hy_bc hθ0 hθ_deriv
  refine ⟨hd, hvar, fun j hlt hne i ↦ ?_, fun i hne ↦ ?_, ?_, fun i ↦ ?_⟩
  · have h1 := hint j hlt i
    simpa [θ₀, dθ, dy_bc, hne] using h1
  · have h1 := hint l hl i
    simpa [θ₀, dθ, dy_bc, hne] using h1
  · have h1 := hint l hl r
    simpa [θ₀, dθ, dy_bc] using h1
  · have h1 := hlast i
    have hne : (⟨k - 1, by omega⟩ : Fin k) ≠ l := fun h ↦ by
      have : k - 1 = (l : ℕ) := congrArg Fin.val h; omega
    simpa [θ₀, dθ, dy_bc, hne] using h1

/-- **Theorem 3.1 Part `(a)` (`l = k`)** (`main.tex:210-215`): for each `r : Fin (m ⟨k - 1, _⟩)`,
`Y_{rk}(s) := ∂u/∂y_{rk}(s)` exists on `(a, b)`, solves the variational equation `(\ref{var})`
along `y`, and satisfies `Y_{rk}^{(i)}(x_j) = 0` (`j < k - 1`),
`Y_{rk}^{(i)}(x_k) + ∫_c^d p Y_{rk}(s) ds = 0` (`i ≠ r`), and
`Y_{rk}^{(r)}(x_k) + ∫_c^d p Y_{rk}(s) ds = 1`. -/
theorem mainresult_part_a_last {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    {y_bc : BoundaryVec k m} {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m x c d p y_bc y)
    (r : Fin (m ⟨k - 1, by omega⟩)) :
    let j_last : Fin k := ⟨k - 1, by omega⟩
    let u := bvpSol hn hk m hm hI hII hIII hx₀ (θ₀ := (x, c, d, p, y_bc)) hx hc hd hV
      (jetVec n y x₀)
    let dy_bc : BoundaryVec k m := fun j i ↦
      if hj : j = j_last then (if (hj ▸ i) = r then 1 else 0) else 0
    let Y_rk : ℝ → ℝ := fun s ↦ deriv (fun h : ℝ ↦ u (x, c, d, p, y_bc + h • dy_bc) s) 0
    (∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (x, c, d, p, y_bc + h • dy_bc) s) (Y_rk s) 0) ∧
    IsVariationalSol n f a b y Y_rk ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) Y_rk (x j) = 0) ∧
    (∀ i : Fin (m j_last), i ≠ r →
      iteratedDeriv (i : ℕ) Y_rk (x j_last) + ∫ s in c..d, p * Y_rk s = 0) ∧
    iteratedDeriv (r : ℕ) Y_rk (x j_last) + ∫ s in c..d, p * Y_rk s = 1 := by
  intro j_last u dy_bc Y_rk
  let θ : ℝ → BVPParam k m := fun h ↦ (x, c, d, p, y_bc + h • dy_bc)
  let dθ : BVPParam k m := (0, 0, 0, 0, dy_bc)
  let θ₀ : BVPParam k m := (x, c, d, p, y_bc)
  have hθ0 : θ 0 = θ₀ := by simp [θ, θ₀]
  have hθ_deriv : HasDerivAt θ dθ 0 := by
    have h4 : HasDerivAt (fun h : ℝ ↦ y_bc + h • dy_bc) dy_bc 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const dy_bc).const_add y_bc
    exact (hasDerivAt_const (0 : ℝ) x).prodMk
      ((hasDerivAt_const (0 : ℝ) c).prodMk
        ((hasDerivAt_const (0 : ℝ) d).prodMk
          ((hasDerivAt_const (0 : ℝ) p).prodMk h4)))
  obtain ⟨hd, hvar, hint, hlast⟩ :=
    bvpSol_curve_variational hn hk m hm hI hII hIII hx₀ hx hc hd hV hy hy_bc hθ0 hθ_deriv
  refine ⟨hd, hvar, fun j hlt i ↦ ?_, fun i hne ↦ ?_, ?_⟩
  · have h1 := hint j hlt i
    have hne : j ≠ j_last := fun h ↦ by
      have : (j : ℕ) = k - 1 := congrArg Fin.val h; omega
    simpa [θ₀, dθ, dy_bc, hne] using h1
  · have h1 := hlast i
    simpa [θ₀, dθ, dy_bc, j_last, hne] using h1
  · have h1 := hlast r
    simpa [θ₀, dθ, dy_bc, j_last] using h1

/-- **Theorem 3.1 Part `(b)` (`1 ≤ l ≤ k - 1`)** (`main.tex:217-223`): for each `l` with
`(l : ℕ) < k - 1`, `X_l(s) := ∂u/∂x_l(s)` exists on `(a, b)`, solves the variational equation
`(\ref{var})` along `y`, and satisfies `X_l^{(i)}(x_j) = 0` (`j < k - 1, j ≠ l`),
`X_l^{(i)}(x_l) = -y^{(i+1)}(x_l)`, and `X_l^{(i)}(x_k) + ∫_c^d p X_l(s) ds = 0`. -/
theorem mainresult_part_b_left {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    {y_bc : BoundaryVec k m} {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m x c d p y_bc y)
    (l : Fin k) (hl : (l : ℕ) < k - 1) :
    let u := bvpSol hn hk m hm hI hII hIII hx₀ (θ₀ := (x, c, d, p, y_bc)) hx hc hd hV
      (jetVec n y x₀)
    let X_l : ℝ → ℝ := fun s ↦ deriv (fun h : ℝ ↦ u (x + h • Pi.single l 1, c, d, p, y_bc) s) 0
    (∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (x + h • Pi.single l 1, c, d, p, y_bc) s) (X_l s) 0) ∧
    IsVariationalSol n f a b y X_l ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → j ≠ l → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) X_l (x j) = 0) ∧
    (∀ i : Fin (m l),
      iteratedDeriv (i : ℕ) X_l (x l) = -iteratedDeriv ((i : ℕ) + 1) y (x l)) ∧
    ∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv (i : ℕ) X_l (x ⟨k - 1, by omega⟩) + ∫ s in c..d, p * X_l s = 0 := by
  intro u X_l
  let θ : ℝ → BVPParam k m := fun h ↦ (x + h • Pi.single l 1, c, d, p, y_bc)
  let dθ : BVPParam k m := (Pi.single l 1, 0, 0, 0, 0)
  let θ₀ : BVPParam k m := (x, c, d, p, y_bc)
  have hθ0 : θ 0 = θ₀ := by simp [θ, θ₀]
  have hθ_deriv : HasDerivAt θ dθ 0 := by
    have h0 : HasDerivAt (fun h : ℝ ↦ x + h • Pi.single l (1 : ℝ)) (Pi.single l 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single l (1 : ℝ))).const_add x
    exact h0.prodMk
      ((hasDerivAt_const (0 : ℝ) c).prodMk
        ((hasDerivAt_const (0 : ℝ) d).prodMk
          ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_const (0 : ℝ) y_bc))))
  obtain ⟨hd, hvar, hint, hlast⟩ :=
    bvpSol_curve_variational hn hk m hm hI hII hIII hx₀ hx hc hd hV hy hy_bc hθ0 hθ_deriv
  refine ⟨hd, hvar, fun j hlt hne i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hint j hlt i
    simpa [θ₀, dθ, Pi.single_apply, hne] using h1
  · have h1 := hint l hl i
    simp only [θ₀, dθ, Pi.single_apply, ↓reduceIte, mul_one, Pi.zero_apply] at h1
    linarith
  · have h1 := hlast i
    have hne : (⟨k - 1, by omega⟩ : Fin k) ≠ l := fun h ↦ by
      have : k - 1 = (l : ℕ) := congrArg Fin.val h; omega
    simpa [θ₀, dθ, Pi.single_apply, hne] using h1

/-- **Theorem 3.1 Part `(b)` (`l = k`)** (`main.tex:225-229`): `X_k(s) := ∂u/∂x_k(s)` exists on
`(a, b)`, solves the variational equation `(\ref{var})` along `y`, and satisfies
`X_k^{(i)}(x_j) = 0` (`j < k - 1`) and
`X_k^{(i)}(x_k) + ∫_c^d p X_k(s) ds = -y^{(i+1)}(x_k)`. -/
theorem mainresult_part_b_last {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    {y_bc : BoundaryVec k m} {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m x c d p y_bc y) :
    let j_last : Fin k := ⟨k - 1, by omega⟩
    let u := bvpSol hn hk m hm hI hII hIII hx₀ (θ₀ := (x, c, d, p, y_bc)) hx hc hd hV
      (jetVec n y x₀)
    let X_k : ℝ → ℝ := fun s ↦
      deriv (fun h : ℝ ↦ u (x + h • Pi.single j_last 1, c, d, p, y_bc) s) 0
    (∀ s ∈ Ioo a b,
      HasDerivAt (fun h : ℝ ↦ u (x + h • Pi.single j_last 1, c, d, p, y_bc) s) (X_k s) 0) ∧
    IsVariationalSol n f a b y X_k ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) X_k (x j) = 0) ∧
    ∀ i : Fin (m j_last),
      iteratedDeriv (i : ℕ) X_k (x j_last) + ∫ s in c..d, p * X_k s =
        -iteratedDeriv ((i : ℕ) + 1) y (x j_last) := by
  intro j_last u X_k
  let θ : ℝ → BVPParam k m := fun h ↦ (x + h • Pi.single j_last 1, c, d, p, y_bc)
  let dθ : BVPParam k m := (Pi.single j_last 1, 0, 0, 0, 0)
  let θ₀ : BVPParam k m := (x, c, d, p, y_bc)
  have hθ0 : θ 0 = θ₀ := by simp [θ, θ₀]
  have hθ_deriv : HasDerivAt θ dθ 0 := by
    have h0 : HasDerivAt (fun h : ℝ ↦ x + h • Pi.single j_last (1 : ℝ))
        (Pi.single j_last 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j_last (1 : ℝ))).const_add x
    exact h0.prodMk
      ((hasDerivAt_const (0 : ℝ) c).prodMk
        ((hasDerivAt_const (0 : ℝ) d).prodMk
          ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_const (0 : ℝ) y_bc))))
  obtain ⟨hd, hvar, hint, hlast⟩ :=
    bvpSol_curve_variational hn hk m hm hI hII hIII hx₀ hx hc hd hV hy hy_bc hθ0 hθ_deriv
  refine ⟨hd, hvar, fun j hlt i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hint j hlt i
    have hne : j ≠ j_last := fun h ↦ by
      have : (j : ℕ) = k - 1 := congrArg Fin.val h; omega
    simpa [θ₀, dθ, Pi.single_apply, hne] using h1
  · have h1 := hlast i
    simp only [θ₀, dθ, j_last, Pi.single_apply, ↓reduceIte, mul_one, mul_zero, sub_zero,
      add_zero, Pi.zero_apply] at h1
    linarith

/-- **Theorem 3.1 Part `(c)`** (`main.tex:231-235`): `C(s) := ∂u/∂c(s)` exists on `(a, b)`,
solves the variational equation `(\ref{var})` along `y`, and satisfies `C^{(i)}(x_j) = 0`
(`j < k - 1`) and `C^{(i)}(x_k) + ∫_c^d p C(s) ds = p y(c)` (correcting the `-p u(c)` sign
slip in `main.tex:234`; see `ErrataWitnesses.erratum4_integral_limit_sign_counterexample`). -/
theorem mainresult_part_c {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    {y_bc : BoundaryVec k m} {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m x c d p y_bc y) :
    let u := bvpSol hn hk m hm hI hII hIII hx₀ (θ₀ := (x, c, d, p, y_bc)) hx hc hd hV
      (jetVec n y x₀)
    let C : ℝ → ℝ := fun s ↦ deriv (fun h : ℝ ↦ u (x, c + h, d, p, y_bc) s) 0
    (∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (x, c + h, d, p, y_bc) s) (C s) 0) ∧
    IsVariationalSol n f a b y C ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) C (x j) = 0) ∧
    ∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv (i : ℕ) C (x ⟨k - 1, by omega⟩) + ∫ s in c..d, p * C s = p * y c := by
  intro u C
  let θ : ℝ → BVPParam k m := fun h ↦ (x, c + h, d, p, y_bc)
  let dθ : BVPParam k m := (0, 1, 0, 0, 0)
  let θ₀ : BVPParam k m := (x, c, d, p, y_bc)
  have hθ0 : θ 0 = θ₀ := by simp [θ, θ₀]
  have hθ_deriv : HasDerivAt θ dθ 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ c + h) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add c
    exact (hasDerivAt_const (0 : ℝ) x).prodMk
      (h1.prodMk ((hasDerivAt_const (0 : ℝ) d).prodMk
        ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_const (0 : ℝ) y_bc))))
  obtain ⟨hd, hvar, hint, hlast⟩ :=
    bvpSol_curve_variational hn hk m hm hI hII hIII hx₀ hx hc hd hV hy hy_bc hθ0 hθ_deriv
  refine ⟨hd, hvar, fun j hlt i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hint j hlt i
    simpa [θ₀, dθ] using h1
  · have h1 := hlast i
    simp only [θ₀, dθ, Pi.zero_apply, mul_zero, zero_add, mul_one, add_zero] at h1
    linarith

/-- **Theorem 3.1 Part `(d)`** (`main.tex:237-241`): `D(s) := ∂u/∂d(s)` exists on `(a, b)`,
solves the variational equation `(\ref{var})` along `y`, and satisfies `D^{(i)}(x_j) = 0`
(`j < k - 1`) and `D^{(i)}(x_k) + ∫_c^d p D(s) ds = -p y(d)` (correcting the `+p u(d)` sign
slip in `main.tex:240`; see `ErrataWitnesses.erratum4_integral_limit_sign_counterexample`). -/
theorem mainresult_part_d {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    {y_bc : BoundaryVec k m} {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m x c d p y_bc y) :
    let u := bvpSol hn hk m hm hI hII hIII hx₀ (θ₀ := (x, c, d, p, y_bc)) hx hc hd hV
      (jetVec n y x₀)
    let D : ℝ → ℝ := fun s ↦ deriv (fun h : ℝ ↦ u (x, c, d + h, p, y_bc) s) 0
    (∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (x, c, d + h, p, y_bc) s) (D s) 0) ∧
    IsVariationalSol n f a b y D ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) D (x j) = 0) ∧
    ∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv (i : ℕ) D (x ⟨k - 1, by omega⟩) + ∫ s in c..d, p * D s = -(p * y d) := by
  intro u D
  let θ : ℝ → BVPParam k m := fun h ↦ (x, c, d + h, p, y_bc)
  let dθ : BVPParam k m := (0, 0, 1, 0, 0)
  let θ₀ : BVPParam k m := (x, c, d, p, y_bc)
  have hθ0 : θ 0 = θ₀ := by simp [θ, θ₀]
  have hθ_deriv : HasDerivAt θ dθ 0 := by
    have h2 : HasDerivAt (fun h : ℝ ↦ d + h) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add d
    exact (hasDerivAt_const (0 : ℝ) x).prodMk
      ((hasDerivAt_const (0 : ℝ) c).prodMk
        (h2.prodMk ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_const (0 : ℝ) y_bc))))
  obtain ⟨hd, hvar, hint, hlast⟩ :=
    bvpSol_curve_variational hn hk m hm hI hII hIII hx₀ hx hc hd hV hy hy_bc hθ0 hθ_deriv
  refine ⟨hd, hvar, fun j hlt i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hint j hlt i
    simpa [θ₀, dθ] using h1
  · have h1 := hlast i
    simp only [θ₀, dθ, Pi.zero_apply, mul_zero, zero_add, mul_one, sub_zero, add_zero] at h1
    linarith

/-- **Theorem 3.1 Part `(e)`** (`main.tex:243-247`): `P(s) := ∂u/∂p(s)` exists on `(a, b)`,
solves the variational equation `(\ref{var})` along `y`, and satisfies `P^{(i)}(x_j) = 0`
(`j < k - 1`) and `P^{(i)}(x_k) + ∫_c^d p P(s) ds = -∫_c^d y(s) ds`. -/
theorem mainresult_part_e {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    {y_bc : BoundaryVec k m} {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m x c d p y_bc y) :
    let u := bvpSol hn hk m hm hI hII hIII hx₀ (θ₀ := (x, c, d, p, y_bc)) hx hc hd hV
      (jetVec n y x₀)
    let P : ℝ → ℝ := fun s ↦ deriv (fun h : ℝ ↦ u (x, c, d, p + h, y_bc) s) 0
    (∀ s ∈ Ioo a b, HasDerivAt (fun h : ℝ ↦ u (x, c, d, p + h, y_bc) s) (P s) 0) ∧
    IsVariationalSol n f a b y P ∧
    (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) P (x j) = 0) ∧
    ∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv (i : ℕ) P (x ⟨k - 1, by omega⟩) + ∫ s in c..d, p * P s =
        -∫ s in c..d, y s := by
  intro u P
  let θ : ℝ → BVPParam k m := fun h ↦ (x, c, d, p + h, y_bc)
  let dθ : BVPParam k m := (0, 0, 0, 1, 0)
  let θ₀ : BVPParam k m := (x, c, d, p, y_bc)
  have hθ0 : θ 0 = θ₀ := by simp [θ, θ₀]
  have hθ_deriv : HasDerivAt θ dθ 0 := by
    have h3 : HasDerivAt (fun h : ℝ ↦ p + h) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add p
    exact (hasDerivAt_const (0 : ℝ) x).prodMk
      ((hasDerivAt_const (0 : ℝ) c).prodMk
        ((hasDerivAt_const (0 : ℝ) d).prodMk
          (h3.prodMk (hasDerivAt_const (0 : ℝ) y_bc))))
  obtain ⟨hd, hvar, hint, hlast⟩ :=
    bvpSol_curve_variational hn hk m hm hI hII hIII hx₀ hx hc hd hV hy hy_bc hθ0 hθ_deriv
  refine ⟨hd, hvar, fun j hlt i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hint j hlt i
    simpa [θ₀, dθ] using h1
  · have h1 := hlast i
    simp only [θ₀, dθ, Pi.zero_apply, mul_zero, zero_add, sub_zero, mul_one] at h1
    linarith

end MainTheorem

/-! ### 3. Joint Non-Vacuity Witness for Theorem 3.1 -/

section NonVacuity

/-- **Joint non-vacuity witness** for Theorem 3.1: on `(a, b) = (0, 3)` with `n = 2`, `k = 2`,
`m = (1, 1)`, `u'' = 0`, `x = (1, 2)`, `c = 1`, `d = 2`, `p = 1`, and boundary values
`(y_{01}, y_{02}) = (0, 3)`, all hypotheses `(i)–(v)` hold simultaneously on the nontrivial BVP
solution `y(s) = 2(s - 1)`, and `mainresult_part_a_last` produces the variational sensitivity
`Y_{0,2}(s) = ∂u/∂y_{0,2}(s)` satisfying `Y_{0,2}'' = 0`, `Y_{0,2}(1) = 0`, and
`Y_{0,2}(2) + ∫_1^2 Y_{0,2}(s) ds = 1`. -/
theorem mainresult_joint_witness :
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let x : Fin 2 → ℝ := ![1, 2]
    let y_bc : BoundaryVec 2 m := fun j _ ↦ if (j : ℕ) = 0 then 0 else 3
    let y : ℝ → ℝ := fun s ↦ 2 * (s - 1)
    SatisfiesCondI 2 f 0 3 ∧
    SatisfiesCondII 2 f 0 3 ∧
    SatisfiesCondIII 2 f 0 3 ∧
    SatisfiesCondV 2 f 0 3 2 le_rfl m x 1 2 1 ∧
    IsNthOrderODESol 2 f 0 3 y ∧
    SatisfiesBoundaryConds 2 le_rfl m x 1 2 1 y_bc y := by
  intro m f x y_bc y
  have hI : SatisfiesCondI 2 f 0 3 := continuousOn_const
  have hII : SatisfiesCondII 2 f 0 3 :=
    ⟨fun _ _ _ ↦ 0, fun _ ↦ continuousOn_const, fun _ _ _ v ↦ hasDerivAt_const (v _) 0⟩
  have hIII : SatisfiesCondIII 2 f 0 3 := by
    intro t₀ _ γ
    let sol : ℝ → ℝ := fun s ↦ γ 0 + γ 1 * (s - t₀)
    have hd1 : deriv sol = fun _ ↦ γ 1 := by
      ext s
      have h := ((hasDerivAt_id' s).sub_const t₀ |>.const_mul (γ 1)).const_add (γ 0)
      simp [sol]
    refine ⟨sol, ?_, ?_⟩
    · rw [isNthOrderODESol_iff]
      refine ⟨contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)),
        fun s _ ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    · ext i
      fin_cases i
      · simp [jetVec_apply, sol]
      · simp [jetVec_apply, iteratedDeriv_one, hd1]
  have hV : SatisfiesCondV 2 f 0 3 2 le_rfl m x 1 2 1 := by
    intro _ w _ hw_var hw_bc
    rw [isVariationalSol_iff] at hw_var
    rw [satisfiesBoundaryConds_iff] at hw_bc
    have hpdf0 : ∀ (i : Fin 2) (s : ℝ) (v : Fin 2 → ℝ), partialDerivF 2 f i s v = 0 := by
      intro i s v
      simp [partialDerivF_def, f]
    have hw_ode : IsNthOrderODESol 2 f 0 3 w := by
      rw [isNthOrderODESol_iff]
      refine ⟨hw_var.1, fun s hs ↦ ?_⟩
      rw [hw_var.2 s hs]
      simp [f, hpdf0]
    let w_lin : ℝ → ℝ := fun s ↦ w 1 + deriv w 1 * (s - 1)
    have hd_lin : deriv w_lin = fun _ ↦ deriv w 1 := by
      ext s
      simp [w_lin]
    have hw_lin_ode : IsNthOrderODESol 2 f 0 3 w_lin := by
      rw [isNthOrderODESol_iff]
      refine ⟨contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)),
        fun s _ ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd_lin, deriv_const]
    have hjet_eq : jetVec 2 w_lin 1 = jetVec 2 w 1 := by
      ext i
      fin_cases i
      · simp [jetVec_apply, w_lin]
      · simp [jetVec_apply, iteratedDeriv_one, hd_lin]
    have hx1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 3 := by norm_num
    have hw_eq_lin : EqOn w w_lin (Ioo 0 3) := by
      intro s hs
      rw [eqOn_ivpSol_of_isNthOrderODESol hI hII hIII hx1 hw_ode hs,
        eqOn_ivpSol_of_isNthOrderODESol hI hII hIII hx1 hw_lin_ode hs, hjet_eq]
    have hw1 : w 1 = 0 := by
      have h0 := hw_bc.1 0 (by decide) 0
      simpa [x] using h0
    have hw2_int : w 2 + ∫ s in (1 : ℝ)..2, 1 * w s = 0 := by
      have h1 := hw_bc.2 0
      simpa [x] using h1
    have hw2 : w 2 = deriv w 1 := by
      have hmem2 : (2 : ℝ) ∈ Ioo (0 : ℝ) 3 := by norm_num
      rw [hw_eq_lin hmem2]
      simp only [w_lin, hw1]
      ring
    have hint_w : ∫ s in (1 : ℝ)..2, 1 * w s = deriv w 1 / 2 := by
      have hcongr : ∫ s in (1 : ℝ)..2, 1 * w s = ∫ s in (1 : ℝ)..2, deriv w 1 * (s - 1) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
        have hmem : s ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [one_mul, hw_eq_lin hmem]
        simp [w_lin, hw1]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ deriv w 1 * (s - 1) ^ 2 / 2)
        (f' := fun s ↦ deriv w 1 * (s - 1))
        (a := 1) (b := 2)
        (fun s _ ↦ by
          have hd_sq := ((hasDerivAt_id' s).sub_const (1 : ℝ)).pow 2
          convert (hd_sq.const_mul (deriv w 1)).div_const 2 using 1
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          ring)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 1 2)
      rw [hftc]
      ring
    have hdw1 : deriv w 1 = 0 := by linarith
    intro s hs
    rw [hw_eq_lin hs]
    simp [w_lin, hw1, hdw1]
  have hy_ode : IsNthOrderODESol 2 f 0 3 y := by
    rw [isNthOrderODESol_iff]
    have hdy : deriv y = fun _ ↦ 2 := by
      ext s
      simp [y]
    refine ⟨contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const), fun s _ ↦ ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdy, deriv_const]
  have hy_bc : SatisfiesBoundaryConds 2 le_rfl m x 1 2 1 y_bc y := by
    rw [satisfiesBoundaryConds_iff]
    refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · fin_cases i
        simp [x, y, y_bc]
      · exfalso; simp at hlt
    · fin_cases i
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ (s - 1) ^ 2)
        (f' := fun s ↦ 1 * y s)
        (a := 1) (b := 2)
        (fun s _ ↦ by
          have hd_sq := ((hasDerivAt_id' s).sub_const (1 : ℝ)).pow 2
          convert hd_sq using 1
          simp [y])
        ((continuous_const.mul (continuous_const.mul
          (continuous_id.sub continuous_const))).intervalIntegrable 1 2)
      rw [hftc]
      simp only [x, y, y_bc, iteratedDeriv_zero]
      norm_num
  exact ⟨hI, hII, hIII, hV, hy_ode, hy_bc⟩

end NonVacuity

end Papers.arxiv_2209_08164
