module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.UniformTrotter
public import Papers.arxiv_2209_07207.HartreeNonlinearity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global `L²` Well-Posedness and Segal Domain Persistence for Hartree Evolution Equations

Theorem 2.1 and Segal's nonlinear domain-persistence theorem
(`IsMildHartreeSolution.domain_persistence`) for self-adjoint Hartree Schrödinger equations on
`L²(ℝ³)` for `arXiv:2209.07207` (`v1`) under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology TauCeti.ProjValMeasure
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

/-! ### Section 1: Global ODE Existence and Interaction-Picture Duhamel Theory -/

private theorem linearPMap_congr_apply_C {f g : L2R3 →ₗ.[ℂ] L2R3} (h : f = g) {x : L2R3}
    (hx : x ∈ f.domain) (hy : x ∈ g.domain) : f ⟨x, hx⟩ = g ⟨x, hy⟩ := by
  subst h; rfl

private theorem linearPMap_congr_apply_R {f g : L2R3 →ₗ.[ℝ] L2R3} (h : f = g) {x : L2R3}
    (hx : x ∈ f.domain) (hy : x ∈ g.domain) : f ⟨x, hx⟩ = g ⟨x, hy⟩ := by
  subst h; rfl

private theorem continuous_group_uncurry (U : TauCeti.Semigroups.StronglyContinuousGroup L2R3) :
    Continuous fun p : ℝ × L2R3 ↦ U p.1 p.2 :=
  continuous_iff_continuousAt.mpr fun _ ↦
    U.tendsto_apply continuous_fst.continuousAt continuous_snd.continuousAt

/-- Unitary Schrödinger propagator `e^{-i t H} = pvmUnitaryGroup (H.realSpectralPVM hH) (-t)` of a
self-adjoint operator `H : L2R3 →ₗ.[ℂ] L2R3`. -/
@[expose] def schrodingerPropagator (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H) (t : ℝ) :
    L2R3 →L[ℝ] L2R3 :=
  pvmUnitaryGroup (H.realSpectralPVM hH) (-t)

theorem schrodingerPropagator_def (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H) (t : ℝ) :
    schrodingerPropagator H hH t = pvmUnitaryGroup (H.realSpectralPVM hH) (-t) := rfl
@[simp] theorem norm_schrodingerPropagator_apply (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H)
    (t : ℝ) (x : L2R3) : ‖schrodingerPropagator H hH t x‖ = ‖x‖ :=
  norm_pvmUnitaryGroup_apply (H.realSpectralPVM hH) (-t) x
theorem schrodingerPropagator_zero_apply (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H) (x : L2R3) :
    schrodingerPropagator H hH 0 x = x := by
  rw [schrodingerPropagator, neg_zero]
  exact (pvmUnitaryGroup (H.realSpectralPVM hH)).map_zero_apply x
theorem schrodingerPropagator_add_apply (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H)
    (s t : ℝ) (x : L2R3) : schrodingerPropagator H hH (s + t) x =
      schrodingerPropagator H hH s (schrodingerPropagator H hH t x) := by
  rw [schrodingerPropagator, neg_add]
  exact (pvmUnitaryGroup (H.realSpectralPVM hH)).map_add_apply (-s) (-t) x

theorem schrodingerPropagator_map_smul (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H)
    (t : ℝ) (c : ℂ) (x : L2R3) :
    schrodingerPropagator H hH t (c • x) = c • schrodingerPropagator H hH t x :=
  (isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)).map_smul (-t) c x

/-- Mild (Duhamel) `L²(ℝ³)` solution `u ∈ C(ℝ, L²(ℝ³))` to `i ∂_t u = H u + (w * |u|²) u` with
initial datum `u(0) = a`:
`u(t) = e^{-i t H} a - i ∫_0^t e^{-i (t - s) H} ((w * |u(s)|²) u(s)) ds` for all `t ∈ ℝ`. -/
@[expose] def IsMildHartreeSolution (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H)
    (w : R3 → ℝ) (a : L2R3) (u : ℝ → L2R3) : Prop :=
  Continuous u ∧ ∀ t : ℝ, u t = schrodingerPropagator H hH t a -
    Complex.I • ∫ s in (0 : ℝ)..t,
      schrodingerPropagator H hH (t - s) (hartreeNonlinearity w (u s))

theorem IsMildHartreeSolution.apply_zero {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} {a : L2R3} {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u) :
    u 0 = a := by
  rw [hu.2 0, schrodingerPropagator_zero_apply, intervalIntegral.integral_same, smul_zero, sub_zero]

private theorem exists_global_integral_eq {G : ℝ → L2R3 → L2R3}
    (hG_cont : Continuous (Function.uncurry G))
    {L : ℝ} (hL : 0 ≤ L) (hG_lip : ∀ t x y, ‖G t x - G t y‖ ≤ L * ‖x - y‖) (v₀ : L2R3) :
    ∃ v : ℝ → L2R3, Continuous v ∧ ∀ t : ℝ, v t = v₀ + ∫ s in (0 : ℝ)..t, G s (v s) := by
  have h_half : ∀ {F : ℝ → L2R3 → L2R3}, Continuous (Function.uncurry F) →
      (∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) →
      ∃ u : ℝ → L2R3, Continuous u ∧ ∀ t : ℝ, 0 ≤ t →
        u t = v₀ + ∫ s in (0 : ℝ)..t, F s (u s) := by
    intro F hF_cont hF_lip
    have hlocal : ∀ (T : ℝ) (hT : 0 < T),
        ∃ uT : C(Set.Icc (0 : ℝ) T, L2R3), ∀ t : Set.Icc (0 : ℝ) T,
          uT t = v₀ + ∫ s in (0 : ℝ)..(t : ℝ),
            F s (uT ⟨min (max s 0) T, le_min (le_max_right s 0) hT.le, min_le_right _ _⟩) := by
      intro T hT
      let cl (s : ℝ) : Set.Icc (0 : ℝ) T :=
        ⟨min (max s 0) T, le_min (le_max_right s 0) hT.le, min_le_right _ _⟩
      have hcl_cont : Continuous cl :=
        ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
      let Φ : C(Set.Icc (0 : ℝ) T, L2R3) → C(Set.Icc (0 : ℝ) T, L2R3) := fun v ↦
        ⟨fun t ↦ v₀ + ∫ s in (0 : ℝ)..(t : ℝ), F s (v (cl s)), by
          have hg : Continuous (fun s : ℝ ↦ F s (v (cl s))) :=
            hF_cont.comp (continuous_id.prodMk (v.continuous.comp hcl_cont))
          have hint : Continuous (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, F s (v (cl s))) :=
            intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
          exact continuous_const.add (hint.comp continuous_subtype_val)⟩
      have hiter_bd : ∀ (n : ℕ) (v₁ v₂ : C(Set.Icc (0 : ℝ) T, L2R3)) (t : Set.Icc (0 : ℝ) T),
          ‖(Φ^[n] v₁) t - (Φ^[n] v₂) t‖ ≤
            dist v₁ v₂ * ((L * (t : ℝ)) ^ n / (Nat.factorial n : ℝ)) := by
        intro n
        induction n with
        | zero =>
          intro v₁ v₂ t
          simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
            div_one, mul_one, ← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist t
        | succ n ih =>
          intro v₁ v₂ t
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change ‖(v₀ + ∫ s in (0 : ℝ)..(t : ℝ), F s ((Φ^[n] v₁) (cl s))) -
              (v₀ + ∫ s in (0 : ℝ)..(t : ℝ), F s ((Φ^[n] v₂) (cl s)))‖ ≤ _
          have hg1 : Continuous (fun s : ℝ ↦ F s ((Φ^[n] v₁) (cl s))) :=
            hF_cont.comp (continuous_id.prodMk ((Φ^[n] v₁).continuous.comp hcl_cont))
          have hg2 : Continuous (fun s : ℝ ↦ F s ((Φ^[n] v₂) (cl s))) :=
            hF_cont.comp (continuous_id.prodMk ((Φ^[n] v₂).continuous.comp hcl_cont))
          rw [add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_sub (hg1.intervalIntegrable 0 (t : ℝ))
              (hg2.intervalIntegrable 0 (t : ℝ))]
          have hmaj_int : IntervalIntegrable
              (fun s : ℝ ↦ (L * dist v₁ v₂ * L ^ n / (Nat.factorial n : ℝ)) * s ^ n)
              MeasureTheory.volume 0 (t : ℝ) :=
            ((continuous_id.pow n).const_mul _).intervalIntegrable 0 (t : ℝ)
          refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
            (Eventually.of_forall fun s hs ↦ ?_) hmaj_int).trans_eq ?_
          · have hcl_s : (cl s : ℝ) = s := by
              dsimp only [cl]; rw [max_eq_left hs.1.le, min_eq_left (hs.2.trans t.2.2)]
            calc ‖F s ((Φ^[n] v₁) (cl s)) - F s ((Φ^[n] v₂) (cl s))‖
                ≤ L * ‖(Φ^[n] v₁) (cl s) - (Φ^[n] v₂) (cl s)‖ := hF_lip s _ _
              _ ≤ L * (dist v₁ v₂ * ((L * (cl s : ℝ)) ^ n / (Nat.factorial n : ℝ))) :=
                  mul_le_mul_of_nonneg_left (ih v₁ v₂ (cl s)) hL
              _ = (L * dist v₁ v₂ * L ^ n / (Nat.factorial n : ℝ)) * s ^ n := by
                  rw [hcl_s, mul_pow]; ring
          · rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
              sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
            have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hfn, hn1]; ring
      have htend0 : Tendsto (fun n : ℕ ↦ (L * T) ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 0) :=
        (Real.summable_pow_div_factorial (L * T)).tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
      have hcontr : ContractingWith (1 / 2 : ℝ≥0) (Φ^[N]) := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
        push_cast
        refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
        rw [dist_eq_norm]
        have hlt_t : (L * (t : ℝ)) ^ N / (Nat.factorial N : ℝ) ≤ 1 / 2 := by
          calc (L * (t : ℝ)) ^ N / (Nat.factorial N : ℝ)
              ≤ (L * T) ^ N / (Nat.factorial N : ℝ) :=
                div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (mul_nonneg hL t.2.1)
                    (mul_le_mul_of_nonneg_left t.2.2 hL) N)
                  (Nat.cast_nonneg _)
            _ ≤ 1 / 2 := hN.le
        exact (hiter_bd N v₁ v₂ t).trans ((mul_le_mul_of_nonneg_left hlt_t dist_nonneg).trans_eq
          (mul_comm _ _))
      have : Nonempty C(Set.Icc (0 : ℝ) T, L2R3) := ⟨ContinuousMap.const _ 0⟩
      let uT := ContractingWith.fixedPoint (Φ^[N]) hcontr
      have hfpN : (Φ^[N]) uT = uT := ContractingWith.fixedPoint_isFixedPt hcontr
      have hfp1 : Φ uT = uT := by
        have hΦu : (Φ^[N]) (Φ uT) = Φ uT := by
          rw [(Function.Commute.iterate_self Φ N) uT, hfpN]
        exact ContractingWith.fixedPoint_unique hcontr hΦu
      exact ⟨uT, fun t ↦ (congrArg (fun f : C(Set.Icc (0 : ℝ) T, L2R3) ↦ f t) hfp1).symm⟩
    have huniq_Icc : ∀ {T : ℝ} (_hT : 0 ≤ T) {u₁ u₂ : ℝ → L2R3},
        ContinuousOn u₁ (Set.Icc 0 T) → ContinuousOn u₂ (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, u₁ t = v₀ + ∫ s in (0 : ℝ)..t, F s (u₁ s)) →
        (∀ t ∈ Set.Icc 0 T, u₂ t = v₀ + ∫ s in (0 : ℝ)..t, F s (u₂ s)) →
        ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t := by
      intro T hT u₁ u₂ hc₁ hc₂ heq₁ heq₂
      let e₁ (s : ℝ) : L2R3 := u₁ (min (max s 0) T)
      let e₂ (s : ℝ) : L2R3 := u₂ (min (max s 0) T)
      have he₁_cont : Continuous e₁ :=
        hc₁.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
          fun s ↦ ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩
      have he₂_cont : Continuous e₂ :=
        hc₂.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
          fun s ↦ ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩
      let g₁ (t : ℝ) : L2R3 := v₀ + ∫ s in (0 : ℝ)..t, F s (e₁ s)
      let g₂ (t : ℝ) : L2R3 := v₀ + ∫ s in (0 : ℝ)..t, F s (e₂ s)
      have hg₁_eq : ∀ t ∈ Set.Icc 0 T, g₁ t = u₁ t := fun t ht ↦ by
        dsimp only [g₁]; rw [heq₁ t ht]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hs
        dsimp only [e₁]; rw [max_eq_left hs.1, min_eq_left (hs.2.trans ht.2)]
      have hg₂_eq : ∀ t ∈ Set.Icc 0 T, g₂ t = u₂ t := fun t ht ↦ by
        dsimp only [g₂]; rw [heq₂ t ht]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hs
        dsimp only [e₂]; rw [max_eq_left hs.1, min_eq_left (hs.2.trans ht.2)]
      have hd₁ : ∀ t : ℝ, HasDerivAt g₁ (F t (e₁ t)) t := fun t ↦ by
        have hFc : Continuous (fun s : ℝ ↦ F s (e₁ s)) :=
          hF_cont.comp (continuous_id.prodMk he₁_cont)
        have hi := intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 t)
          (hFc.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hFc.continuousAt
        exact hi.const_add v₀
      have hd₂ : ∀ t : ℝ, HasDerivAt g₂ (F t (e₂ t)) t := fun t ↦ by
        have hFc : Continuous (fun s : ℝ ↦ F s (e₂ s)) :=
          hF_cont.comp (continuous_id.prodMk he₂_cont)
        have hi := intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 t)
          (hFc.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hFc.continuousAt
        exact hi.const_add v₀
      have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f := fun t ↦ g₁ t - g₂ t) (f' := fun t ↦ F t (e₁ t) - F t (e₂ t)) (K := L)
        (a := 0) (b := T)
        (((continuous_iff_continuousAt.mpr fun t ↦ (hd₁ t).continuousAt).sub
          (continuous_iff_continuousAt.mpr fun t ↦ (hd₂ t).continuousAt)).continuousOn)
        (fun t _ ↦ ((hd₁ t).sub (hd₂ t)).hasDerivWithinAt)
        (by simp [g₁, g₂])
        (fun t ht ↦ by
          have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
          have he₁t : e₁ t = g₁ t := by
            dsimp only [e₁]; rw [max_eq_left ht.1, min_eq_left ht.2.le, hg₁_eq t ht_Icc]
          have he₂t : e₂ t = g₂ t := by
            dsimp only [e₂]; rw [max_eq_left ht.1, min_eq_left ht.2.le, hg₂_eq t ht_Icc]
          rw [he₁t, he₂t]; exact hF_lip t (g₁ t) (g₂ t))
      intro t ht
      rw [← hg₁_eq t ht, ← hg₂_eq t ht]
      exact sub_eq_zero.mp (hzero t ht)
    let solT (T : ℝ) (hT : 0 < T) := Classical.choose (hlocal T hT)
    have hsolT (T : ℝ) (hT : 0 < T) := Classical.choose_spec (hlocal T hT)
    let u_aux (r : ℝ) (hr : 0 ≤ r) : L2R3 :=
      solT (r + 1) (by positivity) ⟨r, hr, by linarith⟩
    let u (t : ℝ) : L2R3 := u_aux (max t 0) (le_max_right t 0)
    have hu_agrees : ∀ (T : ℝ) (hT : 0 < T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T),
        u t = solT T hT ⟨t, ht0, htT⟩ := by
      intro T hT t ht0 htT
      set T₁ := max t 0 + 1
      have hT₁ : 0 < T₁ := by positivity
      let f₁ (s : ℝ) : L2R3 := solT T₁ hT₁ ⟨min (max s 0) T₁, le_min (le_max_right s 0) hT₁.le,
        min_le_right _ _⟩
      let f₂ (s : ℝ) : L2R3 := solT T hT ⟨min (max s 0) T, le_min (le_max_right s 0) hT.le,
        min_le_right _ _⟩
      have hf₁_c : Continuous f₁ :=
        (solT T₁ hT₁).continuous.comp
          (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)
      have hf₂_c : Continuous f₂ :=
        (solT T hT).continuous.comp
          (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)
      have heq := huniq_Icc ht0 hf₁_c.continuousOn hf₂_c.continuousOn
        (fun τ hτ ↦ by
          have hτ₁ : τ ≤ T₁ := hτ.2.trans (by dsimp [T₁]; rw [max_eq_left ht0]; linarith)
          have := hsolT T₁ hT₁ ⟨τ, hτ.1, hτ₁⟩
          simpa only [f₁, max_eq_left hτ.1, min_eq_left hτ₁] using this)
        (fun τ hτ ↦ by
          have hτ₂ : τ ≤ T := hτ.2.trans htT
          have := hsolT T hT ⟨τ, hτ.1, hτ₂⟩
          simpa only [f₂, max_eq_left hτ.1, min_eq_left hτ₂] using this)
        t ⟨ht0, le_rfl⟩
      dsimp only [u, u_aux, f₁, f₂] at heq ⊢
      have ht₁ : t ≤ T₁ := by dsimp [T₁]; rw [max_eq_left ht0]; linarith
      simpa only [max_eq_left ht0, min_eq_left ht₁, min_eq_left htT] using heq
    refine ⟨u, ?_, fun t ht0 ↦ ?_⟩
    · rw [continuous_iff_continuousAt]
      intro t₀
      set T := max t₀ 0 + 2
      have hT : 0 < T := by positivity
      let f₂ (s : ℝ) : L2R3 := solT T hT ⟨min (max s 0) T, le_min (le_max_right s 0) hT.le,
        min_le_right _ _⟩
      have hf₂_c : Continuous f₂ :=
        (solT T hT).continuous.comp
          (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)
      refine hf₂_c.continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds (by dsimp [T]; linarith [le_max_left t₀ 0] : t₀ < T)] with t ht
      by_cases ht0 : 0 ≤ t
      · rw [hu_agrees T hT t ht0 ht.le]
        dsimp only [f₂]; congr 1; ext; dsimp only; rw [max_eq_left ht0, min_eq_left ht.le]
      · push Not at ht0
        have hm0 : max t 0 = 0 := max_eq_right ht0.le
        have haux {r₁ r₂ : ℝ} (h : r₁ = r₂) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
            u_aux r₁ h₁ = u_aux r₂ h₂ := by subst h; rfl
        have hu_t : u t = u 0 :=
          haux (by rw [hm0, max_self]) (le_max_right t 0) (le_max_right 0 0)
        have hf_t : f₂ t = solT T hT ⟨0, le_rfl, hT.le⟩ := by
          dsimp only [f₂]; congr 1; ext; dsimp only; rw [hm0, min_eq_left hT.le]
        rw [hu_t, hf_t, hu_agrees T hT 0 le_rfl hT.le]
    · set T := t + 1
      have hT : 0 < T := by linarith
      rw [hu_agrees T hT t ht0 (by linarith), hsolT T hT ⟨t, ht0, by linarith⟩]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht0] at hs
      rw [hu_agrees T hT s hs.1 (hs.2.trans (by linarith))]
      congr 2; ext; dsimp only; rw [max_eq_left hs.1, min_eq_left (hs.2.trans (by linarith))]
  obtain ⟨u_pos, hup_c, hup_eq⟩ := h_half hG_cont hG_lip
  let G_rev (s : ℝ) (y : L2R3) : L2R3 := -G (-s) y
  have hGr_cont : Continuous (Function.uncurry G_rev) :=
    (hG_cont.comp ((continuous_fst.neg).prodMk continuous_snd)).neg
  have hGr_lip : ∀ t x y, ‖G_rev t x - G_rev t y‖ ≤ L * ‖x - y‖ := fun t x y ↦ by
    dsimp only [G_rev]; rw [neg_sub_neg, norm_sub_rev]; exact hG_lip (-t) x y
  obtain ⟨u_neg, hun_c, hun_eq⟩ := h_half hGr_cont hGr_lip
  let v (t : ℝ) : L2R3 := if 0 ≤ t then u_pos t else u_neg (-t)
  have hv_cont : Continuous v := by
    refine Continuous.if_le hup_c (hun_c.comp continuous_neg) continuous_const continuous_id
      fun t ht ↦ ?_
    subst ht; simp [hup_eq 0 le_rfl, hun_eq 0 le_rfl]
  refine ⟨v, hv_cont, fun t ↦ ?_⟩
  by_cases ht : 0 ≤ t
  · dsimp only [v]; simp only [ht, ↓reduceIte]; rw [hup_eq t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs; simp [hs.1]
  · push Not at ht
    have hnt : 0 ≤ -t := by linarith
    dsimp only [v]; simp only [ht.not_ge, ↓reduceIte]; rw [hun_eq (-t) hnt]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (fun s ↦ G s (v s)) (a := 0) (b := -t)
    simp only [neg_zero, neg_neg] at hcomp
    have hsym : (∫ x in (0 : ℝ)..t, G x (v x)) = -∫ x in t..0, G x (v x) :=
      intervalIntegral.integral_symm t 0
    change (∫ s in (0 : ℝ)..(-t), G_rev s (u_neg s)) = ∫ s in (0 : ℝ)..t, G s (v s)
    rw [hsym, ← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hnt] at hs
    dsimp only [G_rev, v]
    by_cases hs0 : s = 0
    · subst hs0; simp [hup_eq 0 le_rfl, hun_eq 0 le_rfl]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hns_neg : ¬ (0 ≤ -s) := by linarith
      simp [hns_neg]

private theorem interactionPicture_iff {H : L2R3 →ₗ.[ℂ] L2R3} (hH : IsSelfAdjoint H)
    {F : L2R3 → L2R3} (hF : Continuous F) {a : L2R3} {u : ℝ → L2R3} (hu : Continuous u) :
    let U := pvmUnitaryGroup (H.realSpectralPVM hH)
    (∀ t : ℝ, u t = U (-t) a - Complex.I • ∫ s in (0 : ℝ)..t, U (-(t - s)) (F (u s))) ↔
      ∀ t : ℝ, U t (u t) = a +
        ∫ s in (0 : ℝ)..t, (-Complex.I) • U s (F (U (-s) (U s (u s)))) := by
  dsimp only
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU : U.IsUnitary := isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  have hg_int (t : ℝ) : IntervalIntegrable (fun s : ℝ ↦ U (-(t - s)) (F (u s)))
      MeasureTheory.volume 0 t :=
    ((continuous_group_uncurry U).comp
      (((continuous_const.sub continuous_id).neg).prodMk (hF.comp hu))).intervalIntegrable 0 t
  have hh_int (t : ℝ) : IntervalIntegrable (fun s : ℝ ↦ (-Complex.I) • U s (F (u s)))
      MeasureTheory.volume 0 t :=
    ((((continuous_group_uncurry U).comp (continuous_id.prodMk (hF.comp hu))).const_smul
      (-Complex.I))).intervalIntegrable 0 t
  constructor
  · intro heq t
    have h1 : U t (u t) = U t (U (-t) a - Complex.I • ∫ s in (0 : ℝ)..t, U (-(t - s)) (F (u s))) :=
      congrArg (U t) (heq t)
    have hcomm : U t (∫ s in (0 : ℝ)..t, U (-(t - s)) (F (u s))) =
        ∫ s in (0 : ℝ)..t, U t (U (-(t - s)) (F (u s))) :=
      ((U t).intervalIntegral_comp_comm (hg_int t)).symm
    rw [map_sub, U.map_apply_map_neg_apply, hU.map_smul t Complex.I, hcomm] at h1
    rw [h1, sub_eq_add_neg, ← neg_smul, ← intervalIntegral.integral_smul]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← U.map_add_apply, show t + -(t - s) = s by ring, U.map_neg_apply_map_apply]
  · intro heq t
    have h1 : U (-t) (U t (u t)) =
        U (-t) (a + ∫ s in (0 : ℝ)..t, (-Complex.I) • U s (F (U (-s) (U s (u s))))) :=
      congrArg (U (-t)) (heq t)
    have hh_int' : IntervalIntegrable
        (fun s : ℝ ↦ (-Complex.I) • U s (F (U (-s) (U s (u s)))))
        MeasureTheory.volume 0 t :=
      (hh_int t).congr fun s _ ↦ by simp [U.map_neg_apply_map_apply]
    have hcomm : U (-t) (∫ s in (0 : ℝ)..t, (-Complex.I) • U s (F (U (-s) (U s (u s))))) =
        ∫ s in (0 : ℝ)..t, U (-t) ((-Complex.I) • U s (F (U (-s) (U s (u s))))) :=
      ((U (-t)).intervalIntegral_comp_comm hh_int').symm
    rw [U.map_neg_apply_map_apply, map_add, hcomm] at h1
    have h2 : (∫ s in (0 : ℝ)..t, U (-t) ((-Complex.I) • U s (F (U (-s) (U s (u s)))))) =
        (-Complex.I) • ∫ s in (0 : ℝ)..t, U (-(t - s)) (F (u s)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hU.map_smul (-t) (-Complex.I), ← U.map_add_apply, show -t + s = -(t - s) by ring,
        U.map_neg_apply_map_apply]
    rw [h2, neg_smul, ← sub_eq_add_neg] at h1
    exact h1

/-- Exact `L²`-norm conservation `‖u(t)‖ = ‖a‖` for all `t ∈ ℝ` of any mild Hartree solution. -/
theorem IsMildHartreeSolution.norm_eq {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} {a : L2R3} {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u) (t : ℝ) :
    ‖u t‖ = ‖a‖ := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  have hiv := (interactionPicture_iff hH (continuous_hartreeNonlinearity w) hu.1).mp hu.2
  let v (s : ℝ) : L2R3 := U s (u s)
  let g (s : ℝ) : L2R3 := (-Complex.I) • U s (hartreeNonlinearity w (u s))
  have hg_cont : Continuous g :=
    ((continuous_group_uncurry U).comp
      (continuous_id.prodMk ((continuous_hartreeNonlinearity w).comp hu.1))).const_smul (-Complex.I)
  have hv_eq (s : ℝ) : v s = a + ∫ τ in (0 : ℝ)..s, g τ :=
    (hiv s).trans (congrArg (a + ·) (intervalIntegral.integral_congr fun τ _ ↦ by
      change (-Complex.I) • U τ (hartreeNonlinearity w (U (-τ) (U τ (u τ)))) = g τ
      rw [U.map_neg_apply_map_apply]))
  have hv_deriv (s : ℝ) : HasDerivAt v (g s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s)) hg_cont.continuousAt
    have hd : HasDerivAt (fun τ : ℝ ↦ a + ∫ r in (0 : ℝ)..τ, g r) (g s) s := hi.const_add a
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hv_eq)
  have hsq_deriv (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ ‖v τ‖ ^ 2) 0 s := by
    have hinn := (hv_deriv s).inner ℂ (hv_deriv s)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinn
    have hfn : (fun τ : ℝ ↦ ‖v τ‖ ^ 2) = fun τ : ℝ ↦ (⟪v τ, v τ⟫_ℂ).re := funext fun τ ↦ by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [hfn]
    refine hre.congr_deriv ?_
    rw [Complex.reCLM_apply]
    have hip : ⟪v s, g s⟫_ℂ = (-Complex.I) * ⟪u s, hartreeNonlinearity w (u s)⟫_ℂ := by
      dsimp only [v, g]
      rw [inner_smul_right, hU.inner_map_map]
    have hgi : ⟪g s, v s⟫_ℂ = conj ⟪v s, g s⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hgi, Complex.add_re, Complex.conj_re, hip, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.neg_im, Complex.I_im, im_inner_hartreeNonlinearity_eq_zero]
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hsq_deriv s).differentiableAt)
    (fun s ↦ (hsq_deriv s).deriv) t 0
  have hv0 : v 0 = a := by dsimp [v]; rw [U.map_zero_apply, hu.apply_zero]
  have hvu : ‖v t‖ = ‖u t‖ := hU.norm_map t (u t)
  rw [hv0, hvu] at hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

/-- Quantitative Gronwall stability and uniqueness for mild Hartree solutions:
`‖u₁(t) - u₂(t)‖ ≤ ‖a₁ - a₂‖ exp(3 ‖w‖_{L^∞} max(‖a₁‖, ‖a₂‖)² |t|)` for all `t ∈ ℝ`. -/
theorem IsMildHartreeSolution.norm_sub_le {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) {a₁ a₂ : L2R3} {u₁ u₂ : ℝ → L2R3}
    (hu₁ : IsMildHartreeSolution H hH w a₁ u₁) (hu₂ : IsMildHartreeSolution H hH w a₂ u₂)
    (t : ℝ) :
    ‖u₁ t - u₂ t‖ ≤ ‖a₁ - a₂‖ * Real.exp
      (3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * max ‖a₁‖ ‖a₂‖ ^ 2 * |t|) := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  set R : ℝ := max ‖a₁‖ ‖a₂‖
  set K_r : ℝ := 3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * R ^ 2
  have hK_nn : 0 ≤ K_r := by positivity
  let K : ℝ≥0 := ⟨K_r, hK_nn⟩
  let vf (s : ℝ) (y : L2R3) : L2R3 := (-Complex.I) • U s (hartreeNonlinearity w (U (-s) y))
  have hvf_lip : ∀ s : ℝ, LipschitzOnWith K (vf s) (Metric.closedBall 0 R) := fun s ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [mem_closedBall_zero_iff] at hy₁ hy₂
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [vf]
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, ← (U s).map_sub, hU.norm_map]
    have hm : max ‖U (-s) y₁‖ ‖U (-s) y₂‖ ≤ R := by
      rw [hU.norm_map, hU.norm_map]; exact max_le hy₁ hy₂
    have hm' : max ‖U (-s) y₁‖ ‖U (-s) y₂‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg (U (-s) y₁))) hm 2
    have hd' : ‖U (-s) y₁ - U (-s) y₂‖ = ‖y₁ - y₂‖ := by rw [← (U (-s)).map_sub, hU.norm_map]
    calc ‖hartreeNonlinearity w (U (-s) y₁) - hartreeNonlinearity w (U (-s) y₂)‖
        ≤ 3 * (eLpNorm w ∞ MeasureTheory.volume).toReal *
            max ‖U (-s) y₁‖ ‖U (-s) y₂‖ ^ 2 * ‖U (-s) y₁ - U (-s) y₂‖ :=
          norm_hartreeNonlinearity_sub_le hw _ _
      _ ≤ K_r * ‖y₁ - y₂‖ := by
          rw [hd']; dsimp only [K_r]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm' (mul_nonneg (by norm_num) ENNReal.toReal_nonneg))
            (norm_nonneg (y₁ - y₂))
  let v₁ (s : ℝ) : L2R3 := U s (u₁ s)
  let v₂ (s : ℝ) : L2R3 := U s (u₂ s)
  have hv₁_eq := (interactionPicture_iff hH (continuous_hartreeNonlinearity w) hu₁.1).mp hu₁.2
  have hv₂_eq := (interactionPicture_iff hH (continuous_hartreeNonlinearity w) hu₂.1).mp hu₂.2
  have hv₁_cont : Continuous v₁ :=
    (continuous_group_uncurry U).comp (continuous_id.prodMk hu₁.1)
  have hv₂_cont : Continuous v₂ :=
    (continuous_group_uncurry U).comp (continuous_id.prodMk hu₂.1)
  have hv₁_d (s : ℝ) : HasDerivAt v₁ (vf s (v₁ s)) s := by
    have hg_c : Continuous (fun τ : ℝ ↦ vf τ (v₁ τ)) :=
      ((continuous_group_uncurry U).comp
        (continuous_id.prodMk ((continuous_hartreeNonlinearity w).comp
          ((continuous_group_uncurry U).comp
            (continuous_id.neg.prodMk hv₁_cont))))).const_smul (-Complex.I)
    have hi := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 s)
      (hg_c.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s)) hg_c.continuousAt
    have hd : HasDerivAt (fun τ : ℝ ↦ a₁ + ∫ r in (0 : ℝ)..τ, vf r (v₁ r)) (vf s (v₁ s)) s :=
      hi.const_add a₁
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hv₁_eq)
  have hv₂_d (s : ℝ) : HasDerivAt v₂ (vf s (v₂ s)) s := by
    have hg_c : Continuous (fun τ : ℝ ↦ vf τ (v₂ τ)) :=
      ((continuous_group_uncurry U).comp
        (continuous_id.prodMk ((continuous_hartreeNonlinearity w).comp
          ((continuous_group_uncurry U).comp
            (continuous_id.neg.prodMk hv₂_cont))))).const_smul (-Complex.I)
    have hi := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 s)
      (hg_c.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s)) hg_c.continuousAt
    have hd : HasDerivAt (fun τ : ℝ ↦ a₂ + ∫ r in (0 : ℝ)..τ, vf r (v₂ r)) (vf s (v₂ s)) s :=
      hi.const_add a₂
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hv₂_eq)
  have hv₁_mem (s : ℝ) : v₁ s ∈ Metric.closedBall (0 : L2R3) R := by
    rw [mem_closedBall_zero_iff]; dsimp [v₁]
    rw [hU.norm_map, hu₁.norm_eq s]; exact le_max_left _ _
  have hv₂_mem (s : ℝ) : v₂ s ∈ Metric.closedBall (0 : L2R3) R := by
    rw [mem_closedBall_zero_iff]; dsimp [v₂]
    rw [hU.norm_map, hu₂.norm_eq s]; exact le_max_right _ _
  have hnorm_eq : ‖u₁ t - u₂ t‖ = dist (v₁ t) (v₂ t) := by
    rw [dist_eq_norm]; dsimp only [v₁, v₂]; rw [← (U t).map_sub, hU.norm_map]
  rw [hnorm_eq]
  rcases le_or_gt 0 t with ht | ht
  · have hgr := dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ Metric.closedBall 0 R)
      (a := 0) (b := t) (δ := ‖a₁ - a₂‖)
      (fun s _ ↦ hvf_lip s)
      hv₁_cont.continuousOn (fun s _ ↦ (hv₁_d s).hasDerivWithinAt) (fun s _ ↦ hv₁_mem s)
      hv₂_cont.continuousOn (fun s _ ↦ (hv₂_d s).hasDerivWithinAt) (fun s _ ↦ hv₂_mem s)
      (by dsimp [v₁, v₂]; rw [U.map_zero_apply, U.map_zero_apply, hu₁.apply_zero, hu₂.apply_zero,
            dist_eq_norm])
      t ⟨ht, le_rfl⟩
    rw [abs_of_nonneg ht]
    have hK_eq : (K : ℝ) = K_r := rfl
    rw [sub_zero, hK_eq] at hgr; exact hgr
  · have hnt : 0 ≤ -t := by linarith
    let vf_rev (s : ℝ) (y : L2R3) : L2R3 := -vf (-s) y
    let v₁_rev (s : ℝ) : L2R3 := v₁ (-s)
    let v₂_rev (s : ℝ) : L2R3 := v₂ (-s)
    have hgr := dist_le_of_trajectories_ODE_of_mem (v := vf_rev) (f := v₁_rev) (g := v₂_rev)
      (s := fun _ ↦ Metric.closedBall 0 R) (a := 0) (b := -t) (δ := ‖a₁ - a₂‖) (K := K)
      (fun s _ ↦ LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
        dsimp only [vf_rev]; rw [dist_neg_neg]; exact (hvf_lip (-s)).dist_le_mul y₁ hy₁ y₂ hy₂)
      (hv₁_cont.comp continuous_neg).continuousOn
      (fun s _ ↦ (((hv₁_d (-s)).scomp s (hasDerivAt_neg s)).congr_deriv
        (neg_one_smul ℝ (vf (-s) (v₁ (-s))))).hasDerivWithinAt)
      (fun s _ ↦ hv₁_mem (-s))
      (hv₂_cont.comp continuous_neg).continuousOn
      (fun s _ ↦ (((hv₂_d (-s)).scomp s (hasDerivAt_neg s)).congr_deriv
        (neg_one_smul ℝ (vf (-s) (v₂ (-s))))).hasDerivWithinAt)
      (fun s _ ↦ hv₂_mem (-s))
      (by dsimp [v₁_rev, v₂_rev, v₁, v₂]
          rw [neg_zero, U.map_zero_apply, U.map_zero_apply, hu₁.apply_zero, hu₂.apply_zero,
            dist_eq_norm])
      (-t) ⟨hnt, le_rfl⟩
    rw [abs_of_neg ht]
    dsimp only [v₁_rev, v₂_rev] at hgr
    have hK_eq : (K : ℝ) = K_r := rfl
    rw [neg_neg, sub_zero, hK_eq] at hgr; exact hgr

/-- Global existence and uniqueness of mild `L²(ℝ³)` solutions to `i ∂_t u = H u + (w * |u|²) u`
for every self-adjoint operator `H`, `w ∈ L^∞(ℝ³, ℝ)`, and initial datum `a ∈ L²(ℝ³)`. -/
theorem existsUnique_mildHartreeSolution (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H)
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) :
    ∃! u : ℝ → L2R3, IsMildHartreeSolution H hH w a u := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  set R : ℝ := ‖a‖
  let cutoff (r : ℝ) : ℝ := min 1 (max 0 (R + 1 - r))
  have hcut_01 (r : ℝ) : 0 ≤ cutoff r ∧ cutoff r ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hcut_one {r : ℝ} (hr : r ≤ R) : cutoff r = 1 :=
    min_eq_left (le_trans (by linarith) (le_max_right 0 (R + 1 - r)))
  have hcut_zero {r : ℝ} (hr : R + 1 ≤ r) : cutoff r = 0 := by
    dsimp [cutoff]; rw [max_eq_left (by linarith)]; exact min_eq_right zero_le_one
  have hcut_lip (r₁ r₂ : ℝ) : |cutoff r₁ - cutoff r₂| ≤ |r₁ - r₂| := by
    have hmax_lip : LipschitzWith 1 (fun r : ℝ ↦ max (0 : ℝ) (R + 1 - id r)) := by
      simpa using (LipschitzWith.const 0).max ((LipschitzWith.const (R + 1)).sub LipschitzWith.id)
    have hmin_lip : LipschitzWith 1 cutoff := by
      simpa [cutoff] using (LipschitzWith.const 1).min hmax_lip
    simpa [Real.dist_eq] using hmin_lip.dist_le_mul r₁ r₂
  let F_R (u : L2R3) : L2R3 := (cutoff ‖u‖ : ℂ) • hartreeNonlinearity w u
  have hFR_cont : Continuous F_R :=
    (Complex.continuous_ofReal.comp
      (continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm)))).smul
      (continuous_hartreeNonlinearity w)
  set L_R : ℝ := Winf * (R + 1) ^ 3 + 3 * Winf * (R + 1) ^ 2
  have hLR_nn : 0 ≤ L_R := by positivity
  have hFR_lip (u₁ u₂ : L2R3) : ‖F_R u₁ - F_R u₂‖ ≤ L_R * ‖u₁ - u₂‖ := by
    have hcase : ∀ x y : L2R3, ‖x‖ ≤ ‖y‖ → ‖F_R x - F_R y‖ ≤ L_R * ‖x - y‖ := by
      intro x y hxy
      by_cases hx : R + 1 ≤ ‖x‖
      · have hy : R + 1 ≤ ‖y‖ := hx.trans hxy
        dsimp only [F_R]; rw [hcut_zero hx, hcut_zero hy, Complex.ofReal_zero, zero_smul,
          zero_smul, sub_self, norm_zero]
        exact mul_nonneg hLR_nn (norm_nonneg _)
      · push Not at hx
        by_cases hy : R + 1 ≤ ‖y‖
        · dsimp only [F_R]; rw [hcut_zero hy, Complex.ofReal_zero, zero_smul, sub_zero]
          have hc_eq : cutoff ‖x‖ = cutoff ‖x‖ - cutoff ‖y‖ := by rw [hcut_zero hy, sub_zero]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hc_eq]
          have hc_le : |cutoff ‖x‖ - cutoff ‖y‖| ≤ ‖x - y‖ :=
            (hcut_lip ‖x‖ ‖y‖).trans (abs_norm_sub_norm_le x y)
          have hFx : ‖hartreeNonlinearity w x‖ ≤ Winf * (R + 1) ^ 3 :=
            (norm_hartreeNonlinearity_le hw x).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx.le 3) hW_nn)
          calc |cutoff ‖x‖ - cutoff ‖y‖| * ‖hartreeNonlinearity w x‖
              ≤ ‖x - y‖ * (Winf * (R + 1) ^ 3) :=
                mul_le_mul hc_le hFx (norm_nonneg _) (norm_nonneg _)
            _ ≤ L_R * ‖x - y‖ := by
                rw [mul_comm]; dsimp only [L_R]; rw [add_mul]
                exact le_add_of_nonneg_right (by positivity)
        · push Not at hy
          have hsp : F_R x - F_R y =
              ((cutoff ‖x‖ - cutoff ‖y‖ : ℝ) : ℂ) • hartreeNonlinearity w x +
                (cutoff ‖y‖ : ℂ) • (hartreeNonlinearity w x - hartreeNonlinearity w y) := by
            dsimp only [F_R]; rw [Complex.ofReal_sub, sub_smul, smul_sub]; abel
          rw [hsp]
          have h1 : ‖((cutoff ‖x‖ - cutoff ‖y‖ : ℝ) : ℂ) • hartreeNonlinearity w x‖ ≤
              Winf * (R + 1) ^ 3 * ‖x - y‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            calc |cutoff ‖x‖ - cutoff ‖y‖| * ‖hartreeNonlinearity w x‖
                ≤ ‖x - y‖ * (Winf * (R + 1) ^ 3) :=
                  mul_le_mul ((hcut_lip ‖x‖ ‖y‖).trans (abs_norm_sub_norm_le x y))
                    ((norm_hartreeNonlinearity_le hw x).trans
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx.le 3) hW_nn))
                    (norm_nonneg _) (norm_nonneg _)
              _ = Winf * (R + 1) ^ 3 * ‖x - y‖ := mul_comm _ _
          have h2 : ‖(cutoff ‖y‖ : ℂ) • (hartreeNonlinearity w x - hartreeNonlinearity w y)‖ ≤
              3 * Winf * (R + 1) ^ 2 * ‖x - y‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hcut_01 ‖y‖).1]
            have hm : max ‖x‖ ‖y‖ ≤ R + 1 := max_le hx.le hy.le
            calc cutoff ‖y‖ * ‖hartreeNonlinearity w x - hartreeNonlinearity w y‖
                ≤ 1 * (3 * Winf * max ‖x‖ ‖y‖ ^ 2 * ‖x - y‖) :=
                  mul_le_mul (hcut_01 ‖y‖).2 (norm_hartreeNonlinearity_sub_le hw x y)
                    (norm_nonneg _) zero_le_one
              _ ≤ 3 * Winf * (R + 1) ^ 2 * ‖x - y‖ := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg x)) hm 2)
                      (by positivity))
                    (norm_nonneg _)
          calc _ ≤ _ + _ := norm_add_le _ _
            _ ≤ Winf * (R + 1) ^ 3 * ‖x - y‖ + 3 * Winf * (R + 1) ^ 2 * ‖x - y‖ := add_le_add h1 h2
            _ = L_R * ‖x - y‖ := by dsimp [L_R]; ring
    rcases le_total ‖u₁‖ ‖u₂‖ with h12 | h21
    · exact hcase u₁ u₂ h12
    · rw [norm_sub_rev u₁ u₂, norm_sub_rev (F_R u₁) (F_R u₂)]; exact hcase u₂ u₁ h21
  let G (t : ℝ) (y : L2R3) : L2R3 := (-Complex.I) • U t (F_R (U (-t) y))
  have hG_cont : Continuous (Function.uncurry G) :=
    ((continuous_group_uncurry U).comp
      (continuous_fst.prodMk (hFR_cont.comp
        ((continuous_group_uncurry U).comp (continuous_fst.neg.prodMk continuous_snd)))))
      |>.const_smul (-Complex.I)
  have hG_lip : ∀ t x y, ‖G t x - G t y‖ ≤ L_R * ‖x - y‖ := fun t x y ↦ by
    dsimp only [G]
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, ← (U t).map_sub, hU.norm_map]
    exact (hFR_lip _ _).trans_eq (by rw [← (U (-t)).map_sub, hU.norm_map])
  obtain ⟨v, hv_cont, hv_eq⟩ := exists_global_integral_eq hG_cont hLR_nn hG_lip a
  let u (t : ℝ) : L2R3 := U (-t) (v t)
  have hu_cont : Continuous u :=
    (continuous_group_uncurry U).comp (continuous_id.neg.prodMk hv_cont)
  have hv_norm (t : ℝ) : ‖v t‖ = R := by
    let g (s : ℝ) : L2R3 := G s (v s)
    have hg_c : Continuous g := hG_cont.comp (continuous_id.prodMk hv_cont)
    have hv_d (s : ℝ) : HasDerivAt v (g s) s := by
      have hi := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 s)
        (hg_c.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s)) hg_c.continuousAt
      have hd : HasDerivAt (fun τ : ℝ ↦ a + ∫ r in (0 : ℝ)..τ, g r) (g s) s := hi.const_add a
      exact hd.congr_of_eventuallyEq (Eventually.of_forall hv_eq)
    have hsq_d (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ ‖v τ‖ ^ 2) 0 s := by
      have hinn := (hv_d s).inner ℂ (hv_d s)
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinn
      have hfn : (fun τ : ℝ ↦ ‖v τ‖ ^ 2) = fun τ : ℝ ↦ (⟪v τ, v τ⟫_ℂ).re := funext fun τ ↦ by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
      rw [hfn]; refine hre.congr_deriv ?_
      rw [Complex.reCLM_apply]
      have hip : ⟪v s, g s⟫_ℂ =
          (-Complex.I) * ((cutoff ‖u s‖ : ℂ) * ⟪u s, hartreeNonlinearity w (u s)⟫_ℂ) := by
        have hvu_s : v s = U s (u s) := by dsimp [u]; rw [U.map_apply_map_neg_apply]
        dsimp only [g, G, F_R]
        rw [inner_smul_right, hvu_s, hU.inner_map_map, ← hvu_s, inner_smul_right]
      have hgi : ⟪g s, v s⟫_ℂ = conj ⟪v s, g s⟫_ℂ := (inner_conj_symm _ _).symm
      rw [hgi, Complex.add_re, Complex.conj_re, hip]
      simp [Complex.mul_re, Complex.mul_im, im_inner_hartreeNonlinearity_eq_zero]
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hsq_d s).differentiableAt) (fun s ↦ (hsq_d s).deriv) t 0
    have hv0 : v 0 = a := by rw [hv_eq 0, intervalIntegral.integral_same, add_zero]
    rw [hv0] at hconst
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst
  have hFR_u (s : ℝ) : F_R (u s) = hartreeNonlinearity w (u s) := by
    have hn : ‖u s‖ = R := by dsimp [u]; rw [hU.norm_map, hv_norm s]
    dsimp only [F_R]; rw [hn, hcut_one le_rfl]; simp
  have hu_mild : IsMildHartreeSolution H hH w a u := by
    refine ⟨hu_cont, (interactionPicture_iff hH (continuous_hartreeNonlinearity w) hu_cont).mpr
      fun t ↦ ?_⟩
    dsimp only [u]; rw [U.map_apply_map_neg_apply, hv_eq t]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [U.map_apply_map_neg_apply]; dsimp only [G]
    rw [show U (-s) (v s) = u s from rfl, hFR_u s]
  refine ⟨u, hu_mild, fun u' hu' ↦ funext fun t ↦ ?_⟩
  have hle := hu'.norm_sub_le hw hu_mild t
  rw [sub_self, norm_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Canonical unique global mild `L²(ℝ³)` Hartree solution `u : ℝ → L2R3`. -/
@[expose] def mildHartreeSolution (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H)
    (w : R3 → ℝ) (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) : ℝ → L2R3 :=
  Classical.choose (existsUnique_mildHartreeSolution H hH hw a)

theorem isMildHartreeSolution_mildHartreeSolution (H : L2R3 →ₗ.[ℂ] L2R3) (hH : IsSelfAdjoint H)
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) :
    IsMildHartreeSolution H hH w a (mildHartreeSolution H hH w hw a) :=
  (Classical.choose_spec (existsUnique_mildHartreeSolution H hH hw a)).1

theorem eq_mildHartreeSolution_of_isMildHartreeSolution {H : L2R3 →ₗ.[ℂ] L2R3}
    {hH : IsSelfAdjoint H} {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    {a : L2R3} {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u) :
    u = mildHartreeSolution H hH w hw a :=
  (Classical.choose_spec (existsUnique_mildHartreeSolution H hH hw a)).2 u hu

/-- Duhamel time-shift identity
`u(t₀ + h) = e^{-i h H} u(t₀) - i ∫_0^h e^{-i(h - s) H} F(u(t₀ + s))`. -/
theorem IsMildHartreeSolution.apply_add {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} {a : L2R3} {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u)
    (t₀ h : ℝ) :
    u (t₀ + h) = schrodingerPropagator H hH h (u t₀) -
      Complex.I • ∫ s in (0 : ℝ)..h,
        schrodingerPropagator H hH (h - s) (hartreeNonlinearity w (u (t₀ + s))) := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  have hiv := (interactionPicture_iff hH (continuous_hartreeNonlinearity w) hu.1).mp hu.2
  let g (τ : ℝ) : L2R3 := (-Complex.I) • U τ (hartreeNonlinearity w (u τ))
  have hg_c : Continuous g :=
    ((continuous_group_uncurry U).comp
      (continuous_id.prodMk ((continuous_hartreeNonlinearity w).comp hu.1))).const_smul (-Complex.I)
  have hv_eq (τ : ℝ) : U τ (u τ) = a + ∫ r in (0 : ℝ)..τ, g r :=
    (hiv τ).trans (congrArg (a + ·) (intervalIntegral.integral_congr fun r _ ↦ by
      change (-Complex.I) • U r (hartreeNonlinearity w (U (-r) (U r (u r)))) = g r
      rw [U.map_neg_apply_map_apply]))
  have hsplit : U (t₀ + h) (u (t₀ + h)) = U t₀ (u t₀) + ∫ r in t₀..(t₀ + h), g r := by
    rw [hv_eq (t₀ + h), hv_eq t₀, add_assoc]
    congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg_c.intervalIntegrable 0 t₀) (hg_c.intervalIntegrable t₀ (t₀ + h))).symm
  have hsh := intervalIntegral.integral_comp_add_left g t₀ (a := 0) (b := h)
  simp only [add_zero] at hsh
  rw [← hsh] at hsplit
  have happ : U (-(t₀ + h)) (U (t₀ + h) (u (t₀ + h))) =
      U (-(t₀ + h)) (U t₀ (u t₀) + ∫ x in (0 : ℝ)..h, g (t₀ + x)) :=
    congrArg (U (-(t₀ + h))) hsplit
  have hcomm : (U (-h + -t₀)) (∫ x in (0 : ℝ)..h, g (t₀ + x)) =
      ∫ x in (0 : ℝ)..h, (U (-h + -t₀)) (g (t₀ + x)) :=
    ((U (-h + -t₀)).intervalIntegral_comp_comm
      ((hg_c.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)).symm
  rw [U.map_neg_apply_map_apply, map_add,
    show -(t₀ + h) = -h + -t₀ by ring, U.map_add_apply, U.map_neg_apply_map_apply, hcomm] at happ
  rw [happ]
  have hrw : (∫ x in (0 : ℝ)..h, (U (-h + -t₀)) (g (t₀ + x))) =
      (-Complex.I) • ∫ s in (0 : ℝ)..h,
        schrodingerPropagator H hH (h - s) (hartreeNonlinearity w (u (t₀ + s))) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g, schrodingerPropagator]
    rw [hU.map_smul _ (-Complex.I), ← U.map_add_apply, show -h + -t₀ + (t₀ + s) = -(h - s) by ring]
    rfl
  rw [hrw, neg_smul, ← sub_eq_add_neg]; rfl

theorem IsMildHartreeSolution.apply_add_comm {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} {a : L2R3} {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u)
    (t h : ℝ) :
    u (t + h) = schrodingerPropagator H hH t (u h) -
      Complex.I • ∫ s in (0 : ℝ)..t,
        schrodingerPropagator H hH (t - s) (hartreeNonlinearity w (u (s + h))) := by
  simpa only [add_comm h] using hu.apply_add h t

/-- Weak/generator PDE identity: for every `ψ : H.domain` and `t : ℝ`,
`d/dt ⟪ψ, u(t)⟫_ℂ = -i (⟪H ψ, u(t)⟫_ℂ + ⟪ψ, (w * |u(t)|²) u(t)⟫_ℂ)`. -/
theorem IsMildHartreeSolution.hasDerivAt_inner_domain {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} {a : L2R3} {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u)
    (ψ : H.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪(ψ : L2R3), u s⟫_ℂ)
      ((-Complex.I) * (⟪H ψ, u t⟫_ℂ + ⟪(ψ : L2R3), hartreeNonlinearity w (u t)⟫_ℂ)) t := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  have hcgen := H.complexGenerator_pvmUnitaryGroup_realSpectralPVM hH
  have hψ_dom : (ψ : L2R3) ∈ U.domain := by
    rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hcgen, LinearPMap.smul_domain]
    exact ψ.2
  have hgen_ψ : U.generator ⟨(ψ : L2R3), by rw [U.generator_domain]; exact hψ_dom⟩ =
      Complex.I • H ψ := by
    have hmem : (ψ : L2R3) ∈ (U.complexGenerator hU).domain := by
      rw [hcgen, LinearPMap.smul_domain]; exact ψ.2
    rw [← U.complexGenerator_apply hU ⟨(ψ : L2R3), hmem⟩]
    exact (linearPMap_congr_apply_C hcgen hmem (by rw [LinearPMap.smul_domain]; exact ψ.2)).trans
      (LinearPMap.smul_apply Complex.I H ψ)
  have hd_ψ : HasDerivAt (fun s : ℝ ↦ U s (ψ : L2R3)) (Complex.I • U t (H ψ)) t := by
    have h1 := U.hasDerivAt ⟨(ψ : L2R3), hψ_dom⟩ t
    rwa [hgen_ψ, hU.map_smul t Complex.I] at h1
  let v (s : ℝ) : L2R3 := U s (u s)
  let g (s : ℝ) : L2R3 := (-Complex.I) • U s (hartreeNonlinearity w (u s))
  have hg_c : Continuous g :=
    ((continuous_group_uncurry U).comp
      (continuous_id.prodMk ((continuous_hartreeNonlinearity w).comp hu.1))).const_smul (-Complex.I)
  have hv_eq := (interactionPicture_iff hH (continuous_hartreeNonlinearity w) hu.1).mp hu.2
  have hd_v : HasDerivAt v (g t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 t)
      (hg_c.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hg_c.continuousAt
    have hd : HasDerivAt (fun τ : ℝ ↦ a + ∫ r in (0 : ℝ)..τ, g r) (g t) t := hi.const_add a
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      (hv_eq s).trans (congrArg (a + ·) (intervalIntegral.integral_congr fun r _ ↦ by
        change (-Complex.I) • U r (hartreeNonlinearity w (U (-r) (U r (u r)))) = g r
        rw [U.map_neg_apply_map_apply])))
  have hinn := hd_ψ.inner ℂ hd_v
  have hfn : (fun s : ℝ ↦ ⟪(ψ : L2R3), u s⟫_ℂ) = fun s : ℝ ↦ ⟪U s (ψ : L2R3), v s⟫_ℂ :=
    funext fun s ↦ (hU.inner_map_map s (ψ : L2R3) (u s)).symm
  rw [hfn]; convert hinn using 1
  dsimp only [v, g]
  rw [inner_smul_right, inner_smul_left, hU.inner_map_map, hU.inner_map_map, Complex.conj_I]
  ring

/-! ### Section 2: Theorem 2.1 — Global `L²` Well-Posedness -/

/-- **Theorem 2.1 for equation `\eqref{eq:LS-NLS-Delta}`**. -/
theorem thm_well_posedness_free {w : R3 → ℝ} (hw : IsAdmissibleHartreePotential w) (a : L2R3) :
    ∃! u : ℝ → L2R3, IsMildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian w a u ∧
      ∀ t : ℝ, ‖u t‖ = ‖a‖ := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_mildHartreeSolution freeNegLaplacian
    isSelfAdjoint_freeNegLaplacian ((isAdmissibleHartreePotential_iff w).mp hw).1 a
  exact ⟨u, ⟨hu, hu.norm_eq⟩, fun u' hu' ↦ huniq u' hu'.1⟩

/-- **Theorem 2.1 for equation `\eqref{eq:LS-NLS-Delta-alpha}`**. -/
theorem thm_well_posedness_pointInteraction (α : WithTop ℝ) {w : R3 → ℝ}
    (hw : IsAdmissibleHartreePotential w) (a : L2R3) :
    ∃! v : ℝ → L2R3,
      IsMildHartreeSolution (extPointInteractionOp α) (isSelfAdjoint_extPointInteractionOp α)
        w a v ∧ ∀ t : ℝ, ‖v t‖ = ‖a‖ := by
  obtain ⟨v, hv, huniq⟩ := existsUnique_mildHartreeSolution (extPointInteractionOp α)
    (isSelfAdjoint_extPointInteractionOp α) ((isAdmissibleHartreePotential_iff w).mp hw).1 a
  exact ⟨v, ⟨hv, hv.norm_eq⟩, fun v' hv' ↦ huniq v' hv'.1⟩

/-- **Theorem 2.1 for equation `\eqref{eq:LS-NLS-eps}`**. -/
theorem thm_well_posedness_scaled (η : ℝ → ℝ) (σ : ℝ) {V : R3 → ℝ} (hV : MemLpPlusLInfty V)
    {w : R3 → ℝ} (hw : IsAdmissibleHartreePotential w) {ε : ℝ} (hε : 0 < ε) (a : L2R3) :
    ∃! u : ℝ → L2R3,
      IsMildHartreeSolution (scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε)
        (isSelfAdjoint_scaledSchrodingerOp η σ hV.memRollnikPlusLInfty hε) w a u ∧
      ∀ t : ℝ, ‖u t‖ = ‖a‖ := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_mildHartreeSolution
    (scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε)
    (isSelfAdjoint_scaledSchrodingerOp η σ hV.memRollnikPlusLInfty hε)
    ((isAdmissibleHartreePotential_iff w).mp hw).1 a
  exact ⟨u, ⟨hu, hu.norm_eq⟩, fun u' hu' ↦ huniq u' hu'.1⟩

/-- **Combined Theorem 2.1** for `\eqref{eq:LS-NLS-Delta}`,
`\eqref{eq:LS-NLS-Delta-alpha}`, and `\eqref{eq:LS-NLS-eps}`. -/
theorem thm_well_posedness (α : WithTop ℝ) (η : ℝ → ℝ) (σ : ℝ) {V : R3 → ℝ}
    (hV : MemLpPlusLInfty V) {w : R3 → ℝ} (hw : IsAdmissibleHartreePotential w)
    {ε : ℝ} (hε : 0 < ε) (a : L2R3) :
    (∃! u : ℝ → L2R3,
      IsMildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian w a u ∧
      ∀ t : ℝ, ‖u t‖ = ‖a‖) ∧
    (∃! v : ℝ → L2R3,
      IsMildHartreeSolution (extPointInteractionOp α) (isSelfAdjoint_extPointInteractionOp α)
        w a v ∧ ∀ t : ℝ, ‖v t‖ = ‖a‖) ∧
    (∃! uε : ℝ → L2R3,
      IsMildHartreeSolution (scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε)
        (isSelfAdjoint_scaledSchrodingerOp η σ hV.memRollnikPlusLInfty hε) w a uε ∧
      ∀ t : ℝ, ‖uε t‖ = ‖a‖) :=
  ⟨thm_well_posedness_free hw a, thm_well_posedness_pointInteraction α hw a,
    thm_well_posedness_scaled η σ hV hw hε a⟩

/-! ### Section 3: Segal's Nonlinear Domain-Persistence Theorem (`C(ℝ, dom(H)) ∩ C¹(ℝ, L²(ℝ³))`) -/

private theorem integral_gronwall_nonneg {f : ℝ → ℝ} {C L T : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t)
    (hf_le : ∀ t ∈ Set.Icc 0 T, f t ≤ C + L * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Set.Icc 0 T, f t ≤ C * Real.exp (L * t) := by
  let fc (s : ℝ) : ℝ := f (min (max s 0) T)
  have hfc_cont : Continuous fc :=
    hf_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun s ↦ ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩
  let g (t : ℝ) : ℝ := C + L * ∫ s in (0 : ℝ)..t, fc s
  have hg_d (t : ℝ) : HasDerivAt g (L * fc t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hfc_cont.intervalIntegrable 0 t)
      (hfc_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hfc_cont.continuousAt
    exact (hi.const_mul L).const_add C
  have hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t := fun t ht ↦ by
    refine add_nonneg hC (mul_nonneg hL (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ?_))
    exact hf_nn _ ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩
  have hfg : ∀ t ∈ Set.Icc 0 T, f t ≤ g t := fun t ht ↦ by
    refine (hf_le t ht).trans (le_of_eq ?_)
    dsimp only [g]; congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    dsimp only [fc]; rw [max_eq_left hs.1, min_eq_left (hs.2.trans ht.2)]
  have hg_bd := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := g) (f' := fun t ↦ L * fc t) (δ := C) (K := L) (ε := 0) (a := 0) (b := T)
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_d t).continuousAt).continuousOn
    (fun t _ ↦ (hg_d t).hasDerivWithinAt)
    (by dsimp [g]; rw [intervalIntegral.integral_same, mul_zero, add_zero, abs_of_nonneg hC])
    (fun t ht ↦ by
      have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
      have hfc_t : fc t = f t := by dsimp [fc]; rw [max_eq_left ht.1, min_eq_left ht.2.le]
      rw [hfc_t, Real.norm_of_nonneg (mul_nonneg hL (hf_nn t ht_Icc)),
        Real.norm_of_nonneg (hg_nn t ht_Icc), add_zero]
      exact mul_le_mul_of_nonneg_left (hfg t ht_Icc) hL)
  intro t ht
  have h1 := (hfg t ht).trans ((le_abs_self (g t)).trans (Real.norm_eq_abs _ ▸ hg_bd t ht))
  simpa only [sub_zero, gronwallBound_ε0] using h1

private theorem tendsto_inv_smul_intervalIntegral_two_var {F : ℝ → ℝ → L2R3}
    (hF : Continuous (Function.uncurry F)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in (0 : ℝ)..h, F h s) (𝓝[≠] 0) (𝓝 (F 0 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := (0, 0)))
    (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with h hh_ne hh_ball
  rw [Set.mem_compl_singleton_iff] at hh_ne
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh_ball
  rw [dist_eq_norm]
  have hconst_int : h⁻¹ • (∫ _s in (0 : ℝ)..h, F 0 0) = F 0 0 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hh_ne, one_smul]
  conv_lhs => rw [← hconst_int]
  have hFh_c : Continuous (F h) := hF.comp (continuous_const.prodMk continuous_id)
  rw [← smul_sub, ← intervalIntegral.integral_sub (hFh_c.intervalIntegrable 0 h)
    intervalIntegrable_const, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpt : ∀ s ∈ Set.uIoc 0 h, ‖F h s - F 0 0‖ ≤ ε / 2 := fun s hs ↦ by
    have hs_abs : |s| ≤ |h| := by
      have hmem := Set.uIoc_subset_uIcc hs
      rcases le_total 0 h with hh0 | hh0
      · rw [Set.uIcc_of_le hh0] at hmem
        rw [abs_of_nonneg hmem.1, abs_of_nonneg hh0]; exact hmem.2
      · rw [Set.uIcc_of_ge hh0] at hmem
        rw [abs_of_nonpos hmem.2, abs_of_nonpos hh0]; linarith [hmem.1]
    have hd : dist (h, s) (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt hh_ball (hs_abs.trans_lt hh_ball)
    exact (dist_eq_norm (F h s) (F 0 0) ▸ hδ hd).le
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero] at hbd
  calc |h|⁻¹ * ‖∫ s in (0 : ℝ)..h, (F h s - F 0 0)‖
      ≤ |h|⁻¹ * (ε / 2 * |h|) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ε / 2 := by field_simp [abs_ne_zero.mpr hh_ne]
    _ < ε := half_lt_self hε

private theorem norm_mildHartreeSolution_add_sub_le {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) {a : L2R3} (ha : a ∈ H.domain)
    {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u) (t h : ℝ) :
    ‖u (t + h) - u t‖ ≤
      (‖H ⟨a, ha⟩‖ + (eLpNorm w ∞ MeasureTheory.volume).toReal * ‖a‖ ^ 3) * |h| *
        Real.exp (3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * ‖a‖ ^ 2 * |t|) := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  set L : ℝ := 3 * Winf * ‖a‖ ^ 2
  have hL_nn : 0 ≤ L := by positivity
  set M₀ : ℝ := ‖H ⟨a, ha⟩‖ + Winf * ‖a‖ ^ 3
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have huh_norm : ‖u h - a‖ ≤ M₀ * |h| := by
    rw [hu.2 h]
    have h1 : ‖schrodingerPropagator H hH h a - a‖ ≤ |h| * ‖H ⟨a, ha⟩‖ := by
      have h0 : pvmUnitaryGroup (H.realSpectralPVM hH) 0 a = a :=
        (pvmUnitaryGroup (H.realSpectralPVM hH)).map_zero_apply a
      have hb := H.norm_pvmUnitaryGroup_realSpectralPVM_sub_le hH ⟨a, ha⟩ (-h) 0
      rw [h0, sub_zero, abs_neg] at hb; exact hb
    set int_h := ∫ s in (0 : ℝ)..h, schrodingerPropagator H hH (h - s) (hartreeNonlinearity w (u s))
    have h2 : ‖Complex.I • int_h‖ ≤ (Winf * ‖a‖ ^ 3) * |h| := by
      rw [norm_smul, Complex.norm_I, one_mul]; dsimp only [int_h]
      simpa only [sub_zero] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
          (C := Winf * ‖a‖ ^ 3) fun s _ ↦ by
          rw [norm_schrodingerPropagator_apply]
          exact (norm_hartreeNonlinearity_le hw (u s)).trans_eq (by rw [hu.norm_eq s]))
    calc ‖(schrodingerPropagator H hH h a - Complex.I • int_h) - a‖
        = ‖(schrodingerPropagator H hH h a - a) - Complex.I • int_h‖ := by congr 1; abel
      _ ≤ ‖schrodingerPropagator H hH h a - a‖ + ‖Complex.I • int_h‖ := _root_.norm_sub_le _ _
      _ ≤ |h| * ‖H ⟨a, ha⟩‖ + (Winf * ‖a‖ ^ 3) * |h| := add_le_add h1 h2
      _ = M₀ * |h| := by dsimp [M₀]; ring
  have hF_lip_s (s : ℝ) :
      ‖hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)‖ ≤
        L * ‖u (s + h) - u s‖ := by
    refine (norm_hartreeNonlinearity_sub_le hw _ _).trans_eq ?_
    rw [hu.norm_eq (s + h), hu.norm_eq s, max_self]
  rcases le_or_gt 0 t with ht | ht
  · refine (integral_gronwall_nonneg (f := fun τ ↦ ‖u (τ + h) - u τ‖)
      ht (mul_nonneg hM₀_nn (abs_nonneg h)) hL_nn
      ((hu.1.comp (continuous_id.add continuous_const)).sub hu.1).norm.continuousOn
      (fun _ _ ↦ norm_nonneg _)
      (fun τ hτ ↦ ?_) t ⟨ht, le_rfl⟩).trans_eq (by rw [abs_of_nonneg ht])
    rw [hu.apply_add_comm τ h, hu.2 τ]
    have hc1 : Continuous (fun s : ℝ ↦
        schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u (s + h)))) :=
      (continuous_group_uncurry U).comp (((continuous_const.sub continuous_id).neg).prodMk
        ((continuous_hartreeNonlinearity w).comp (hu.1.comp (continuous_id.add continuous_const))))
    have hc2 : Continuous (fun s : ℝ ↦
        schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u s))) :=
      (continuous_group_uncurry U).comp (((continuous_const.sub continuous_id).neg).prodMk
        ((continuous_hartreeNonlinearity w).comp hu.1))
    have hdiff : (schrodingerPropagator H hH τ (u h) -
          Complex.I • ∫ s in (0 : ℝ)..τ,
            schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u (s + h)))) -
        (schrodingerPropagator H hH τ a -
          Complex.I • ∫ s in (0 : ℝ)..τ,
            schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u s))) =
        schrodingerPropagator H hH τ (u h - a) -
          Complex.I • ∫ s in (0 : ℝ)..τ,
            schrodingerPropagator H hH (τ - s)
              (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)) := by
      rw [sub_sub_sub_comm, ← map_sub (schrodingerPropagator H hH τ), ← smul_sub,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 τ) (hc2.intervalIntegrable 0 τ)]
      congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [← map_sub]
    rw [hdiff]
    have hint_le : ‖Complex.I • ∫ s in (0 : ℝ)..τ,
        schrodingerPropagator H hH (τ - s)
          (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s))‖ ≤
          L * ∫ s in (0 : ℝ)..τ, ‖u (s + h) - u s‖ := by
      rw [norm_smul, Complex.norm_I, one_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.norm_integral_le_of_norm_le hτ.1
        (Eventually.of_forall fun s _ ↦ by
          rw [norm_schrodingerPropagator_apply]; exact hF_lip_s s)
        ((((hu.1.comp (continuous_id.add continuous_const)).sub hu.1).norm.const_mul L)
          |>.intervalIntegrable 0 τ)
    calc _ ≤ ‖schrodingerPropagator H hH τ (u h - a)‖ + _ := _root_.norm_sub_le _ _
      _ ≤ M₀ * |h| + L * ∫ s in (0 : ℝ)..τ, ‖u (s + h) - u s‖ := by
          rw [norm_schrodingerPropagator_apply]; exact add_le_add huh_norm hint_le
  · have hnt : 0 ≤ -t := by linarith
    have hgr := integral_gronwall_nonneg (f := fun τ ↦ ‖u (-τ + h) - u (-τ)‖)
      hnt (mul_nonneg hM₀_nn (abs_nonneg h)) hL_nn
      ((hu.1.comp (continuous_id.neg.add continuous_const)).sub
        (hu.1.comp continuous_neg)).norm.continuousOn
      (fun _ _ ↦ norm_nonneg _)
      (fun τ hτ ↦ by
        rw [hu.apply_add_comm (-τ) h, hu.2 (-τ)]
        have hc1 : Continuous (fun s : ℝ ↦
            schrodingerPropagator H hH (-τ - s) (hartreeNonlinearity w (u (s + h)))) :=
          (continuous_group_uncurry U).comp (((continuous_const.sub continuous_id).neg).prodMk
            ((continuous_hartreeNonlinearity w).comp
              (hu.1.comp (continuous_id.add continuous_const))))
        have hc2 : Continuous (fun s : ℝ ↦
            schrodingerPropagator H hH (-τ - s) (hartreeNonlinearity w (u s))) :=
          (continuous_group_uncurry U).comp (((continuous_const.sub continuous_id).neg).prodMk
            ((continuous_hartreeNonlinearity w).comp hu.1))
        have hdiff : (schrodingerPropagator H hH (-τ) (u h) -
              Complex.I • ∫ s in (0 : ℝ)..(-τ),
                schrodingerPropagator H hH (-τ - s) (hartreeNonlinearity w (u (s + h)))) -
            (schrodingerPropagator H hH (-τ) a -
              Complex.I • ∫ s in (0 : ℝ)..(-τ),
                schrodingerPropagator H hH (-τ - s) (hartreeNonlinearity w (u s))) =
            schrodingerPropagator H hH (-τ) (u h - a) +
              Complex.I • ∫ r in (0 : ℝ)..τ,
                schrodingerPropagator H hH (-τ - -r)
                  (hartreeNonlinearity w (u (-r + h)) - hartreeNonlinearity w (u (-r))) := by
          rw [sub_sub_sub_comm, ← map_sub (schrodingerPropagator H hH (-τ)), ← smul_sub,
            ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (-τ))
              (hc2.intervalIntegrable 0 (-τ))]
          simp only [← map_sub]
          have hcn := intervalIntegral.integral_comp_neg
            (fun s ↦ schrodingerPropagator H hH (-τ - s)
              (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)))
            (a := 0) (b := τ)
          simp only [neg_zero] at hcn
          rw [intervalIntegral.integral_symm (-τ) 0, ← hcn, smul_neg, sub_neg_eq_add]
        rw [hdiff]
        have hint_le : ‖Complex.I • ∫ r in (0 : ℝ)..τ,
            schrodingerPropagator H hH (-τ - -r)
              (hartreeNonlinearity w (u (-r + h)) - hartreeNonlinearity w (u (-r)))‖ ≤
              L * ∫ r in (0 : ℝ)..τ, ‖u (-r + h) - u (-r)‖ := by
          rw [norm_smul, Complex.norm_I, one_mul, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.norm_integral_le_of_norm_le hτ.1
            (Eventually.of_forall fun r _ ↦ by
              rw [norm_schrodingerPropagator_apply]; exact hF_lip_s (-r))
            ((((hu.1.comp (continuous_id.neg.add continuous_const)).sub
              (hu.1.comp continuous_neg)).norm.const_mul L).intervalIntegrable 0 τ)
        calc _ ≤ ‖schrodingerPropagator H hH (-τ) (u h - a)‖ + _ := norm_add_le _ _
          _ ≤ M₀ * |h| + L * ∫ r in (0 : ℝ)..τ, ‖u (-r + h) - u (-r)‖ := by
              rw [norm_schrodingerPropagator_apply]; exact add_le_add huh_norm hint_le)
      (-t) ⟨hnt, le_rfl⟩
    simpa [neg_neg, abs_of_neg ht] using hgr

private theorem hasDerivAt_of_linearizedDuhamel {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) {a : L2R3} (ha : a ∈ H.domain)
    {u v : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u) (hv_cont : Continuous v) {w₀ : L2R3}
    (hv_duhamel : ∀ t : ℝ, v t = schrodingerPropagator H hH t w₀ -
      Complex.I • ∫ s in (0 : ℝ)..t,
        schrodingerPropagator H hH (t - s) (hartreeFDeriv w hw (u s) (v s)))
    (hq0_tend : Tendsto (fun h : ℝ ↦ h⁻¹ • (u h - a)) (𝓝[≠] 0) (𝓝 w₀)) (t₀ : ℝ) :
    HasDerivAt u (v t₀) t₀ := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  set L : ℝ := 3 * Winf * ‖a‖ ^ 2; have hL_nn : 0 ≤ L := by positivity
  set M₀ : ℝ := ‖H ⟨a, ha⟩‖ + Winf * ‖a‖ ^ 3; have hM₀_nn : 0 ≤ M₀ := by positivity
  have hu_lip_h := norm_mildHartreeSolution_add_sub_le hw ha hu
  set T : ℝ := |t₀| + 1; have hT_pos : 0 < T := by positivity
  set B_T : ℝ := M₀ * Real.exp (L * T); have hBT_nn : 0 ≤ B_T := by positivity
  set C_rem : ℝ := Winf * (3 * ‖a‖ + B_T) * B_T ^ 2
  let q (h t : ℝ) : L2R3 := h⁻¹ • (u (t + h) - u t)
  have hrem_bd : ∀ {h s : ℝ}, h ≠ 0 → |h| ≤ 1 → |s| ≤ T →
      ‖h⁻¹ • (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)) -
        hartreeFDeriv w hw (u s) (q h s)‖ ≤ C_rem * |h| := by
    intro h s hh_ne hh1 hsT
    set δu : L2R3 := u (s + h) - u s
    have hδu_le : ‖δu‖ ≤ B_T * |h| := by
      calc ‖δu‖ ≤ M₀ * |h| * Real.exp (L * |s|) := hu_lip_h s h
        _ ≤ M₀ * |h| * Real.exp (L * T) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT hL_nn))
            (mul_nonneg hM₀_nn (abs_nonneg h))
        _ = B_T * |h| := by dsimp [B_T]; ring
    have hδu_BT : ‖δu‖ ≤ B_T := hδu_le.trans (mul_le_of_le_one_right hBT_nn hh1)
    have heq_r : h⁻¹ • (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)) -
        hartreeFDeriv w hw (u s) (q h s) =
        h⁻¹ • (hartreeNonlinearity w (u s + δu) - hartreeNonlinearity w (u s) -
          hartreeFDeriv w hw (u s) δu) := by
      have hsm : hartreeFDeriv w hw (u s) (h⁻¹ • δu) = h⁻¹ • hartreeFDeriv w hw (u s) δu :=
        ((hartreeFDeriv w hw (u s)).restrictScalars ℝ).map_smul h⁻¹ δu
      dsimp only [q, δu]; rw [add_sub_cancel, hsm, ← smul_sub]
    rw [heq_r, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |h|⁻¹ * ‖hartreeNonlinearity w (u s + δu) - hartreeNonlinearity w (u s) -
          hartreeFDeriv w hw (u s) δu‖
        ≤ |h|⁻¹ * (Winf * (3 * ‖u s‖ + ‖δu‖) * ‖δu‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_hartreeNonlinearity_sub_hartreeFDeriv_le hw _ _)
            (by positivity)
      _ ≤ |h|⁻¹ * (Winf * (3 * ‖a‖ + B_T) * (B_T * |h|) ^ 2) := by
          rw [hu.norm_eq s]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hW_nn)
            (pow_le_pow_left₀ (norm_nonneg _) hδu_le 2) (sq_nonneg _) (by positivity)
      _ = C_rem * |h| := by dsimp only [C_rem]; field_simp [abs_ne_zero.mpr hh_ne]
  have hqv_bd : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ 1 →
      ‖q h t₀ - v t₀‖ ≤ (‖q h 0 - w₀‖ + C_rem * T * |h|) * Real.exp (L * T) := by
    intro h hh_ne hh1
    have hqh_c : Continuous (q h) :=
      (((hu.1.comp (continuous_id.add continuous_const)).sub hu.1).const_smul h⁻¹)
    have hint_eq (τ : ℝ) : q h τ - v τ = schrodingerPropagator H hH τ (q h 0 - w₀) -
        Complex.I • ∫ s in (0 : ℝ)..τ, schrodingerPropagator H hH (τ - s)
          ((h⁻¹ • (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)) -
            hartreeFDeriv w hw (u s) (q h s)) + hartreeFDeriv w hw (u s) (q h s - v s)) := by
      have hc1 : Continuous (fun s : ℝ ↦
          schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u (s + h)))) :=
        (continuous_group_uncurry U).comp (((continuous_const.sub continuous_id).neg).prodMk
          ((continuous_hartreeNonlinearity w).comp
            (hu.1.comp (continuous_id.add continuous_const))))
      have hc2 : Continuous (fun s : ℝ ↦
          schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u s))) :=
        (continuous_group_uncurry U).comp (((continuous_const.sub continuous_id).neg).prodMk
          ((continuous_hartreeNonlinearity w).comp hu.1))
      have hc3 : Continuous (fun s : ℝ ↦
          schrodingerPropagator H hH (τ - s) (hartreeFDeriv w hw (u s) (v s))) :=
        (continuous_group_uncurry U).comp (((continuous_const.sub continuous_id).neg).prodMk
          ((continuous_hartreeFDeriv_uncurry hw).comp (hu.1.prodMk hv_cont)))
      dsimp only [q]; rw [zero_add, hu.apply_zero, hu.apply_add_comm τ h, hu.2 τ, hv_duhamel τ]
      have h1 : h⁻¹ • ((schrodingerPropagator H hH τ (u h) -
            Complex.I • ∫ s in (0 : ℝ)..τ,
              schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u (s + h)))) -
          (schrodingerPropagator H hH τ a -
            Complex.I • ∫ s in (0 : ℝ)..τ,
              schrodingerPropagator H hH (τ - s) (hartreeNonlinearity w (u s)))) =
          schrodingerPropagator H hH τ (h⁻¹ • (u h - a)) -
            Complex.I • ∫ s in (0 : ℝ)..τ, schrodingerPropagator H hH (τ - s)
              (h⁻¹ • (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s))) := by
        rw [sub_sub_sub_comm, ← map_sub (schrodingerPropagator H hH τ), ← smul_sub, smul_sub,
          ← (schrodingerPropagator H hH τ).map_smul,
          ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 τ) (hc2.intervalIntegrable 0 τ),
          smul_comm h⁻¹ Complex.I, ← intervalIntegral.integral_smul]
        congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← map_sub, ← (schrodingerPropagator H hH (τ - s)).map_smul]
      rw [h1, sub_sub_sub_comm, ← map_sub (schrodingerPropagator H hH τ), ← smul_sub,
        ← intervalIntegral.integral_sub
          (((hc1.sub hc2).const_smul h⁻¹).intervalIntegrable 0 τ |>
            IntervalIntegrable.congr fun s _ ↦ by
              simp only [Pi.smul_apply, Pi.sub_apply, ← map_sub,
                ← (schrodingerPropagator H hH (τ - s)).map_smul])
          (hc3.intervalIntegrable 0 τ)]
      congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_sub]; congr 1; rw [(hartreeFDeriv w hw (u s)).map_sub]; abel
    set C₀ : ℝ := ‖q h 0 - w₀‖ + C_rem * T * |h|; have hC₀_nn : 0 ≤ C₀ := by positivity
    rcases le_or_gt 0 t₀ with ht₀ | ht₀
    · have htT : t₀ ≤ T := by dsimp [T]; linarith [le_abs_self t₀]
      refine (integral_gronwall_nonneg (f := fun τ ↦ ‖q h τ - v τ‖) hT_pos.le hC₀_nn hL_nn
        ((hqh_c.sub hv_cont).norm.continuousOn) (fun _ _ ↦ norm_nonneg _)
        (fun τ hτ ↦ ?_) t₀ ⟨ht₀, htT⟩).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hL_nn)) hC₀_nn)
      rw [hint_eq τ]
      have hint_le : ‖Complex.I • ∫ s in (0 : ℝ)..τ, schrodingerPropagator H hH (τ - s)
          ((h⁻¹ • (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)) -
            hartreeFDeriv w hw (u s) (q h s)) + hartreeFDeriv w hw (u s) (q h s - v s))‖ ≤
          C_rem * T * |h| + L * ∫ s in (0 : ℝ)..τ, ‖q h s - v s‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        have hc_qv : Continuous (fun s : ℝ ↦ L * ‖q h s - v s‖) :=
          ((hqh_c.sub hv_cont).norm).const_mul L
        let igd_pos (s : ℝ) : L2R3 := schrodingerPropagator H hH (τ - s)
          ((h⁻¹ • (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)) -
            hartreeFDeriv w hw (u s) (q h s)) + hartreeFDeriv w hw (u s) (q h s - v s))
        have hbd := intervalIntegral.norm_integral_le_of_norm_le (f := igd_pos)
          (μ := MeasureTheory.volume) hτ.1
          (Eventually.of_forall fun s hs ↦ by
            dsimp only [igd_pos]; rw [norm_schrodingerPropagator_apply]
            have hs_abs : |s| ≤ T := by rw [abs_of_nonneg hs.1.le]; exact hs.2.trans hτ.2
            exact (norm_add_le _ _).trans (add_le_add (hrem_bd hh_ne hh1 hs_abs)
              ((norm_hartreeFDeriv_apply_le hw (u s) (q h s - v s)).trans_eq
                (by rw [hu.norm_eq s]))))
          ((continuous_const.add hc_qv).intervalIntegrable 0 τ)
        dsimp only [Pi.add_apply] at hbd
        rw [intervalIntegral.integral_add intervalIntegrable_const (hc_qv.intervalIntegrable 0 τ),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          intervalIntegral.integral_const_mul] at hbd
        refine hbd.trans (add_le_add_left ?_ _)
        calc τ * (C_rem * |h|) ≤ T * (C_rem * |h|) :=
              mul_le_mul_of_nonneg_right hτ.2 (by positivity)
          _ = C_rem * T * |h| := by ring
      calc _ ≤ ‖schrodingerPropagator H hH τ (q h 0 - w₀)‖ + _ := _root_.norm_sub_le _ _
        _ ≤ C₀ + L * ∫ s in (0 : ℝ)..τ, ‖q h s - v s‖ := by
            rw [norm_schrodingerPropagator_apply]; dsimp [C₀]; linarith
    · have hnt₀ : 0 ≤ -t₀ := by linarith
      have hntT : -t₀ ≤ T := by dsimp [T]; linarith [neg_le_abs t₀]
      refine (integral_gronwall_nonneg (f := fun τ ↦ ‖q h (-τ) - v (-τ)‖) hT_pos.le hC₀_nn hL_nn
        (((hqh_c.sub hv_cont).comp continuous_neg).norm.continuousOn) (fun _ _ ↦ norm_nonneg _)
        (fun τ hτ ↦ ?_) (-t₀) ⟨hnt₀, hntT⟩).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hntT hL_nn)) hC₀_nn) |>.trans_eq'
        (by rw [neg_neg])
      rw [hint_eq (-τ)]
      let igd (s : ℝ) : L2R3 := schrodingerPropagator H hH (-τ - s)
        ((h⁻¹ • (hartreeNonlinearity w (u (s + h)) - hartreeNonlinearity w (u s)) -
          hartreeFDeriv w hw (u s) (q h s)) + hartreeFDeriv w hw (u s) (q h s - v s))
      have hcn := intervalIntegral.integral_comp_neg igd (a := 0) (b := τ)
      simp only [neg_zero] at hcn
      have hsymm : (∫ s in (0 : ℝ)..(-τ), igd s) = -∫ r in (0 : ℝ)..τ, igd (-r) := by
        rw [intervalIntegral.integral_symm (-τ) 0, ← hcn]
      change ‖schrodingerPropagator H hH (-τ) (q h 0 - w₀) -
        Complex.I • ∫ s in (0 : ℝ)..(-τ), igd s‖ ≤ _
      rw [hsymm, smul_neg, sub_neg_eq_add]
      have hint_le : ‖Complex.I • ∫ r in (0 : ℝ)..τ, igd (-r)‖ ≤
          C_rem * T * |h| + L * ∫ r in (0 : ℝ)..τ, ‖q h (-r) - v (-r)‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        have hc_qvn : Continuous (fun r : ℝ ↦ L * ‖q h (-r) - v (-r)‖) :=
          (((hqh_c.sub hv_cont).comp continuous_neg).norm).const_mul L
        have hbd := intervalIntegral.norm_integral_le_of_norm_le (f := fun r ↦ igd (-r))
          (μ := MeasureTheory.volume) hτ.1
          (Eventually.of_forall fun r hr ↦ by
            rw [norm_schrodingerPropagator_apply]
            have hr_abs : |-r| ≤ T := by
              rw [abs_neg, abs_of_nonneg hr.1.le]; exact hr.2.trans hτ.2
            exact (norm_add_le _ _).trans (add_le_add (hrem_bd hh_ne hh1 hr_abs)
              ((norm_hartreeFDeriv_apply_le hw (u (-r)) (q h (-r) - v (-r))).trans_eq
                (by rw [hu.norm_eq (-r)]))))
          ((continuous_const.add hc_qvn).intervalIntegrable 0 τ)
        dsimp only [Pi.add_apply] at hbd
        rw [intervalIntegral.integral_add intervalIntegrable_const (hc_qvn.intervalIntegrable 0 τ),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          intervalIntegral.integral_const_mul] at hbd
        refine hbd.trans (add_le_add_left ?_ _)
        calc τ * (C_rem * |h|) ≤ T * (C_rem * |h|) :=
              mul_le_mul_of_nonneg_right hτ.2 (by positivity)
          _ = C_rem * T * |h| := by ring
      calc _ ≤ ‖schrodingerPropagator H hH (-τ) (q h 0 - w₀)‖ + _ := norm_add_le _ _
        _ ≤ C₀ + L * ∫ r in (0 : ℝ)..τ, ‖q h (-r) - v (-r)‖ := by
            rw [norm_schrodingerPropagator_apply]; dsimp [C₀]; linarith
  rw [hasDerivAt_iff_tendsto_slope]
  have hsl_eq : slope u t₀ =ᶠ[𝓝[≠] t₀] fun s : ℝ ↦ q (s - t₀) t₀ := by
    filter_upwards [self_mem_nhdsWithin] with s _
    dsimp only [q]; rw [slope_def_module, add_sub_cancel]
  rw [tendsto_congr' hsl_eq]
  have hshift : Tendsto (fun s : ℝ ↦ s - t₀) (𝓝[≠] t₀) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun s : ℝ ↦ s - t₀) (𝓝 t₀) (𝓝 (t₀ - t₀)) :=
        (continuous_id.sub continuous_const).tendsto t₀
      rw [sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_ne_zero.mpr hs
  suffices h0 : Tendsto (fun h : ℝ ↦ q h t₀) (𝓝[≠] 0) (𝓝 (v t₀)) from h0.comp hshift
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj : Tendsto (fun h : ℝ ↦
      (‖h⁻¹ • (u h - a) - w₀‖ + C_rem * T * |h|) * Real.exp (L * T)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hq0_tend
    have h2 : Tendsto (fun h : ℝ ↦ C_rem * T * |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul (C_rem * T)).mono_left
        nhdsWithin_le_nhds
    simpa using (h1.add h2).mul_const (Real.exp (L * T))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with h hh_ne hh_b
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hh_b
  have hqh0 : q h 0 = h⁻¹ • (u h - a) := by simp [q, hu.apply_zero]
  simpa only [hqh0] using hqv_bd hh_ne hh_b

private theorem norm_integral_eq_le_exp {G : ℝ → L2R3 → L2R3} {z : ℝ → L2R3}
    (hz_cont : Continuous z) {w₀ : L2R3} (hz_eq : ∀ t : ℝ, z t = w₀ + ∫ s in (0 : ℝ)..t, G s (z s))
    {L : ℝ} (hL_nn : 0 ≤ L) (hG_norm : ∀ s y, ‖G s y‖ ≤ L * ‖y‖) (t : ℝ) :
    ‖z t‖ ≤ ‖w₀‖ * Real.exp (L * |t|) := by
  rcases le_or_gt 0 t with ht | ht
  · refine (integral_gronwall_nonneg ht (norm_nonneg w₀) hL_nn
      hz_cont.norm.continuousOn (fun _ _ ↦ norm_nonneg _)
      (fun τ hτ ↦ ?_) t ⟨ht, le_rfl⟩).trans_eq (by rw [abs_of_nonneg ht])
    rw [hz_eq τ]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hτ.1
      (Eventually.of_forall fun s _ ↦ hG_norm s (z s))
      ((hz_cont.norm.const_mul L).intervalIntegrable 0 τ)
    rw [intervalIntegral.integral_const_mul] at hbd
    exact (norm_add_le _ _).trans (add_le_add_right hbd _)
  · have hnt : 0 ≤ -t := by linarith
    have hgr := integral_gronwall_nonneg (f := fun τ ↦ ‖z (-τ)‖)
      hnt (norm_nonneg w₀) hL_nn
      (hz_cont.comp continuous_neg).norm.continuousOn (fun _ _ ↦ norm_nonneg _)
      (fun τ hτ ↦ by
        rw [hz_eq (-τ)]
        have hcn := intervalIntegral.integral_comp_neg (fun s ↦ G s (z s)) (a := 0) (b := τ)
        simp only [neg_zero] at hcn
        rw [intervalIntegral.integral_symm (-τ) 0, ← hcn, ← sub_eq_add_neg]
        calc ‖w₀ - ∫ x in (0 : ℝ)..τ, G (-x) (z (-x))‖
            ≤ ‖w₀‖ + ‖∫ x in (0 : ℝ)..τ, G (-x) (z (-x))‖ := _root_.norm_sub_le w₀ _
          _ ≤ ‖w₀‖ + ∫ x in (0 : ℝ)..τ, L * ‖z (-x)‖ :=
              add_le_add_right (intervalIntegral.norm_integral_le_of_norm_le
                (μ := MeasureTheory.volume) hτ.1
                (Eventually.of_forall fun r _ ↦ hG_norm (-r) (z (-r)))
                ((continuous_const.mul
                  (hz_cont.comp continuous_neg).norm).intervalIntegrable 0 τ)) ‖w₀‖
          _ = ‖w₀‖ + L * ∫ s in (0 : ℝ)..τ, ‖z (-s)‖ := by
              rw [intervalIntegral.integral_const_mul])
      (-t) ⟨hnt, le_rfl⟩
    simpa [neg_neg, abs_of_neg ht] using hgr

/-- **Segal's Nonlinear Domain-Persistence Theorem**: if `a ∈ H.domain` and `w ∈ L^∞(ℝ³, ℝ)`, the
mild Hartree solution `u` remains in `H.domain` at all times `t ∈ ℝ`, belongs to
`C¹(ℝ, L²(ℝ³))` with `t ↦ H ⟨u t, ...⟩` continuous on `ℝ`, satisfies the strong PDE
`HasDerivAt u (-Complex.I • (H ⟨u t, ...⟩ + hartreeNonlinearity w (u t))) t`, and obeys the
exponential bound
`‖H ⟨u t, ...⟩ + hartreeNonlinearity w (u t)‖ ≤ ‖H ⟨a, ha⟩ + F(a)‖ exp(3 ‖w‖_{L^∞} ‖a‖² |t|)`. -/
theorem IsMildHartreeSolution.domain_persistence {H : L2R3 →ₗ.[ℂ] L2R3} {hH : IsSelfAdjoint H}
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) {a : L2R3} (ha : a ∈ H.domain)
    {u : ℝ → L2R3} (hu : IsMildHartreeSolution H hH w a u) :
    ∃ hdom : ∀ t : ℝ, u t ∈ H.domain,
      Continuous (fun t : ℝ ↦ H ⟨u t, hdom t⟩) ∧
      (∀ t : ℝ, HasDerivAt u (-Complex.I • (H ⟨u t, hdom t⟩ + hartreeNonlinearity w (u t))) t) ∧
      (∀ t : ℝ, ‖H ⟨u t, hdom t⟩ + hartreeNonlinearity w (u t)‖ ≤
        ‖H ⟨a, ha⟩ + hartreeNonlinearity w a‖ *
          Real.exp (3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * ‖a‖ ^ 2 * |t|)) := by
  set U := pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  set S := U.reflect
  have hcgen := H.complexGenerator_pvmUnitaryGroup_realSpectralPVM hH
  have hdom_iff (x : L2R3) : x ∈ S.domain ↔ x ∈ H.domain := by
    rw [U.reflect_domain, ← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hcgen,
      LinearPMap.smul_domain]
  have hS_gen (x : H.domain) :
      S.generator ⟨(x : L2R3), by rw [S.generator_domain, hdom_iff]; exact x.2⟩ =
        (-Complex.I) • H x := by
    have hxU : (x : L2R3) ∈ U.domain := by
      have h := (hdom_iff _).mpr x.2; rwa [U.reflect_domain] at h
    have hxC : (x : L2R3) ∈ (U.complexGenerator hU).domain := by
      rw [hcgen, LinearPMap.smul_domain]; exact x.2
    have hneg_dom : (x : L2R3) ∈ (-U.generator).domain := by
      rw [LinearPMap.neg_domain, U.generator_domain]; exact hxU
    have h1 : U.reflect.generator ⟨(x : L2R3), by rw [S.generator_domain, hdom_iff]; exact x.2⟩ =
        (-U.generator) ⟨(x : L2R3), hneg_dom⟩ :=
      linearPMap_congr_apply_R U.reflect_generator _ hneg_dom
    have h2 : (U.complexGenerator hU) ⟨(x : L2R3), hxC⟩ =
        (Complex.I • H) ⟨(x : L2R3), by rw [LinearPMap.smul_domain]; exact x.2⟩ :=
      linearPMap_congr_apply_C hcgen hxC _
    dsimp only [S]
    rw [h1, LinearPMap.neg_apply, ← U.complexGenerator_apply hU ⟨(x : L2R3), hxC⟩, h2,
      LinearPMap.smul_apply, neg_smul]; rfl
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  set L : ℝ := 3 * Winf * ‖a‖ ^ 2; have hL_nn : 0 ≤ L := by positivity
  set w₀ : L2R3 := -Complex.I • (H ⟨a, ha⟩ + hartreeNonlinearity w a)
  let G_lin (s : ℝ) (y : L2R3) : L2R3 :=
    (-Complex.I) • U s (hartreeFDeriv w hw (u s) (U (-s) y))
  have hGl_cont : Continuous (Function.uncurry G_lin) :=
    ((continuous_group_uncurry U).comp
      (continuous_fst.prodMk ((continuous_hartreeFDeriv_uncurry hw).comp
        ((hu.1.comp continuous_fst).prodMk
          ((continuous_group_uncurry U).comp
            (continuous_fst.neg.prodMk continuous_snd)))))).const_smul (-Complex.I)
  have hGl_lip : ∀ s x y, ‖G_lin s x - G_lin s y‖ ≤ L * ‖x - y‖ := fun s x y ↦ by
    dsimp only [G_lin]
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, ← (U s).map_sub, hU.norm_map,
      ← (hartreeFDeriv w hw (u s)).map_sub, ← (U (-s)).map_sub]
    exact (norm_hartreeFDeriv_apply_le hw (u s) _).trans_eq
      (by rw [hu.norm_eq s, hU.norm_map])
  obtain ⟨z_ip, hz_cont, hz_eq⟩ := exists_global_integral_eq hGl_cont hL_nn hGl_lip w₀
  let v (t : ℝ) : L2R3 := U (-t) (z_ip t)
  have hv_cont : Continuous v :=
    (continuous_group_uncurry U).comp (continuous_id.neg.prodMk hz_cont)
  have hv_duhamel (t : ℝ) : v t = schrodingerPropagator H hH t w₀ -
      Complex.I • ∫ s in (0 : ℝ)..t,
        schrodingerPropagator H hH (t - s) (hartreeFDeriv w hw (u s) (v s)) := by
    have hc_gl : Continuous (fun s : ℝ ↦ G_lin s (z_ip s)) :=
      hGl_cont.comp (continuous_id.prodMk hz_cont)
    dsimp only [v]
    have hz_t : U (-t) (z_ip t) = U (-t) (w₀ + ∫ s in (0 : ℝ)..t, G_lin s (z_ip s)) :=
      congrArg (U (-t)) (hz_eq t)
    have hcomm : U (-t) (∫ s in (0 : ℝ)..t, G_lin s (z_ip s)) =
        ∫ s in (0 : ℝ)..t, U (-t) (G_lin s (z_ip s)) :=
      ((U (-t)).intervalIntegral_comp_comm (hc_gl.intervalIntegrable 0 t)).symm
    rw [hz_t, map_add, hcomm]
    have hrw : (∫ s in (0 : ℝ)..t, U (-t) (G_lin s (z_ip s))) =
        (-Complex.I) • ∫ s in (0 : ℝ)..t,
          schrodingerPropagator H hH (t - s) (hartreeFDeriv w hw (u s) (v s)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [G_lin, schrodingerPropagator, v]
      rw [hU.map_smul (-t) (-Complex.I), ← U.map_add_apply, show -t + s = -(t - s) by ring]
      rfl
    rw [hrw, neg_smul, ← sub_eq_add_neg]; rfl
  have hq0_tend : Tendsto (fun h : ℝ ↦ h⁻¹ • (u h - a)) (𝓝[≠] 0) (𝓝 w₀) := by
    have ha_d : HasDerivAt (fun h : ℝ ↦ S h a) ((-Complex.I) • H ⟨a, ha⟩) 0 := by
      have hd := S.hasDerivAt ⟨a, (hdom_iff a).mpr ha⟩ 0
      rwa [S.map_zero_apply, hS_gen ⟨a, ha⟩] at hd
    have hsl1 : Tendsto (fun h : ℝ ↦ h⁻¹ • (S h a - a)) (𝓝[≠] 0)
        (𝓝 ((-Complex.I) • H ⟨a, ha⟩)) := by
      have heq_sl : ∀ h : ℝ, slope (fun s : ℝ ↦ S s a) 0 h = h⁻¹ • (S h a - a) := fun h ↦ by
        rw [slope_def_module, sub_zero, S.map_zero_apply]
      exact (hasDerivAt_iff_tendsto_slope.mp ha_d).congr heq_sl
    let f0 (h s : ℝ) : L2R3 := schrodingerPropagator H hH (h - s) (hartreeNonlinearity w (u s))
    have hf0_c : Continuous (Function.uncurry f0) :=
      (continuous_group_uncurry U).comp
        (((continuous_fst.sub continuous_snd).neg).prodMk
          ((continuous_hartreeNonlinearity w).comp (hu.1.comp continuous_snd)))
    have hsl2 := tendsto_inv_smul_intervalIntegral_two_var hf0_c
    have hf00 : f0 0 0 = hartreeNonlinearity w a := by
      simp [f0, schrodingerPropagator_zero_apply, hu.apply_zero]
    rw [hf00] at hsl2
    have htot := hsl1.sub (hsl2.const_smul Complex.I)
    have hw0_eq : (-Complex.I) • H ⟨a, ha⟩ - Complex.I • hartreeNonlinearity w a = w₀ := by
      dsimp [w₀]; rw [smul_add, neg_smul, neg_smul, sub_eq_add_neg]
    rw [hw0_eq] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    have hSh : schrodingerPropagator H hH h = S h := (U.reflect_apply h).symm
    rw [hu.2 h, hSh]
    change h⁻¹ • (S h a - a) - Complex.I • (h⁻¹ • ∫ s in (0 : ℝ)..h, f0 h s) =
      h⁻¹ • ((S h a - Complex.I • ∫ s in (0 : ℝ)..h, f0 h s) - a)
    have hsub : (S h a - Complex.I • ∫ s in (0 : ℝ)..h, f0 h s) - a =
        (S h a - a) - Complex.I • ∫ s in (0 : ℝ)..h, f0 h s := by abel
    rw [hsub, smul_comm Complex.I h⁻¹, ← smul_sub]
  have hu_deriv : ∀ t₀ : ℝ, HasDerivAt u (v t₀) t₀ :=
    hasDerivAt_of_linearizedDuhamel hw ha hu hv_cont hv_duhamel hq0_tend
  have hS_lim (t : ℝ) : Tendsto (fun h : ℝ ↦ (1 / h) • (S h (u t) - u t)) (𝓝[>] 0)
      (𝓝 (v t + Complex.I • hartreeNonlinearity w (u t))) := by
    have hd1 : Tendsto (fun h : ℝ ↦ h⁻¹ • (u (t + h) - u t)) (𝓝[>] 0) (𝓝 (v t)) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp (hu_deriv t))
      have hsh : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 (t + 0)) :=
            (continuous_const.add continuous_id).tendsto 0
          rw [add_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          rw [Set.mem_compl_singleton_iff]; linarith
      refine (hsl.comp hsh).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      dsimp only [Function.comp_apply]; rw [slope_def_module, add_sub_cancel_left]
    let ft (h s : ℝ) : L2R3 :=
      schrodingerPropagator H hH (h - s) (hartreeNonlinearity w (u (t + s)))
    have hft_c : Continuous (Function.uncurry ft) :=
      (continuous_group_uncurry U).comp
        (((continuous_fst.sub continuous_snd).neg).prodMk
          ((continuous_hartreeNonlinearity w).comp
            (hu.1.comp (continuous_const.add continuous_snd))))
    have hd2 := (tendsto_inv_smul_intervalIntegral_two_var hft_c).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun _ hz ↦ ne_of_gt hz)
    have hft0 : ft 0 0 = hartreeNonlinearity w (u t) := by
      simp [ft, schrodingerPropagator_zero_apply]
    rw [hft0] at hd2
    refine (hd1.add (hd2.const_smul Complex.I)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    have hSh : schrodingerPropagator H hH h = S h := (U.reflect_apply h).symm
    rw [hu.apply_add t h, hSh]
    change (h⁻¹ • ((S h (u t) - Complex.I • ∫ s in (0 : ℝ)..h, ft h s) - u t)) +
        Complex.I • (h⁻¹ • ∫ s in (0 : ℝ)..h, ft h s) =
      (1 / h) • (S h (u t) - u t)
    have hsub : (S h (u t) - Complex.I • ∫ s in (0 : ℝ)..h, ft h s) - u t =
        (S h (u t) - u t) - Complex.I • ∫ s in (0 : ℝ)..h, ft h s := by abel
    rw [hsub, smul_sub, smul_comm h⁻¹ Complex.I, sub_add_cancel, one_div]
  have hdom : ∀ t : ℝ, u t ∈ H.domain := fun t ↦
    (hdom_iff (u t)).mp ((S.mem_domain_iff_tendsto (u t)).mpr ⟨_, hS_lim t⟩)
  have hHu_eq (t : ℝ) : H ⟨u t, hdom t⟩ = Complex.I • v t - hartreeNonlinearity w (u t) := by
    have hgen_eq := S.generator_eq_of_tendsto ((hdom_iff (u t)).mpr (hdom t)) (hS_lim t)
    rw [hS_gen ⟨u t, hdom t⟩] at hgen_eq
    have hi := congrArg (Complex.I • ·) hgen_eq
    simp only [neg_smul, smul_neg, smul_add, smul_smul, Complex.I_mul_I, neg_neg, one_smul] at hi
    rw [hi, ← sub_eq_add_neg]
  have hv_eq_H (t : ℝ) : v t = -Complex.I • (H ⟨u t, hdom t⟩ + hartreeNonlinearity w (u t)) := by
    rw [hHu_eq t, sub_add_cancel, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨hdom, ?_, fun t ↦ hv_eq_H t ▸ hu_deriv t, fun t ↦ ?_⟩
  · have hc : Continuous (fun t : ℝ ↦ Complex.I • v t - hartreeNonlinearity w (u t)) :=
      (hv_cont.const_smul Complex.I).sub ((continuous_hartreeNonlinearity w).comp hu.1)
    exact hc.congr fun t ↦ (hHu_eq t).symm
  · have hnorm_lhs : ‖H ⟨u t, hdom t⟩ + hartreeNonlinearity w (u t)‖ = ‖z_ip t‖ := by
      have h1 : ‖v t‖ = ‖H ⟨u t, hdom t⟩ + hartreeNonlinearity w (u t)‖ := by
        rw [hv_eq_H t, norm_smul, norm_neg, Complex.norm_I, one_mul]
      rw [← h1]; dsimp [v]; exact hU.norm_map (-t) (z_ip t)
    have hnorm_w0 : ‖w₀‖ = ‖H ⟨a, ha⟩ + hartreeNonlinearity w a‖ := by
      dsimp [w₀]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    rw [hnorm_lhs, ← hnorm_w0]
    exact norm_integral_eq_le_exp hz_cont hz_eq hL_nn (fun s y ↦ by
      have h0 : G_lin s 0 = 0 := by simp [G_lin]
      simpa [h0] using hGl_lip s y 0) t

end Papers.arxiv_2209_07207
