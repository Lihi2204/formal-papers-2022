module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Fečkan, Marko Kostić, Daniel
   Velinov, "$(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive
   equations on Banach space", arXiv:2203.05110, https://arxiv.org/abs/2203.05110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05110.LinearImpulsive

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Line Mild Solutions and Green's Function Representation

This module establishes the equivalence between fundamental-period and full half-line mild
solutions of the nonhomogeneous linear impulsive evolution equation and formalizes Lemmas 2.3–2.4
of Fečkan, Kostić, and Velinov on $(\omega, \rho)$-periodic impulsive evolution equations on a
complex Banach space $X$:
- Restriction and periodic extension of linear impulsive mild solutions
  (`isLinearImpulsiveMildSolOn_of_mildSol`, `isLinearImpulsiveMildSol_of_mildSolOn`).
- Lemma 2.3 (`greenKernel_omega_eq_rho_zero`, `mildSolution_linear_eq_green`,
  `existsUnique_omegaRhoPeriodic_linear`): Green's function $H(t, \tau)$ representation and
  existence/uniqueness of $(\omega, \rho)$-periodic mild solutions on $[0, \infty)$ to the
  nonhomogeneous linear impulsive problem.
- Lemma 2.4 (`greenKernel_eq_greenKernelComm`, `existsUnique_omegaRhoPeriodic_linear_comm`):
  simplified Green's kernel and full solution representation when $R_\omega^{-1}$ commutes with
  the semigroup $T(t)$ and the impulse operators $B_i$ pairwise commute.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal
open ContinuousLinearMap (comp_assoc id_comp comp_id comp_apply id_apply add_comp comp_add
  sub_comp comp_sub)

namespace Papers.arxiv_2203_05110

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ### 1. Equivalence of Fundamental-Period and Half-Line Linear Mild Solutions -/

/-- A full half-line mild solution of the nonhomogeneous linear impulsive equation restricts to a
fundamental-period mild solution on `[0, G.omega]`. -/
theorem isLinearImpulsiveMildSolOn_of_mildSol (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X) {f y : ℝ → X}
    (hy : IsLinearImpulsiveMildSol G S B d ρ f y) :
    IsLinearImpulsiveMildSolOn G S B d f y := by
  rw [isLinearImpulsiveMildSolOn_iff]
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htw : t ≤ G.omega := ht.2
  rw [hy t ht0,
    periodicImpulseProd_eq_impulseProd_of_le_omega G B t (fun i ↦ G.tau i < t) _ fun k ↦
      ⟨fun ⟨_, hlt⟩ ↦ by
        have hk := (periodicImpulseTime_lt_omega_iff G k).mp (hlt.trans_le htw)
        refine ⟨⟨k, hk⟩, rfl, ?_⟩
        rwa [periodicImpulseTime_of_lt G hk] at hlt,
       fun ⟨i, hi, hlt⟩ ↦ hi ▸ ⟨Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i),
        by rwa [periodicImpulseTime_of_lt G i.isLt]⟩⟩]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    refine congrArg (S.realOperator (t - τ)) (DFunLike.congr_fun ?_ (f τ))
    exact periodicImpulseProd_eq_impulseProd_of_le_omega G B t
      (fun i ↦ τ < G.tau i ∧ G.tau i < t) _ fun l ↦
        ⟨fun ⟨hτl, _, hlt⟩ ↦ by
          have hl := (periodicImpulseTime_lt_omega_iff G l).mp (hlt.trans_le htw)
          have hseq := periodicImpulseTime_of_lt G hl
          exact ⟨⟨l, hl⟩, rfl, by rwa [← hseq], by rwa [← hseq]⟩,
         fun ⟨i, hi, hτi, hit⟩ ↦ hi ▸
          ⟨by rwa [periodicImpulseTime_of_lt G i.isLt],
           Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i),
           by rwa [periodicImpulseTime_of_lt G i.isLt]⟩⟩
  · by_cases hm : 0 < G.numImpulses
    · refine Finset.sum_bij
        (fun k hk ↦ ⟨k, (periodicImpulseTime_lt_omega_iff G k).mp
          ((Finset.mem_filter.mp hk).2.2.trans_le htw)⟩)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hk_lt := (periodicImpulseTime_lt_omega_iff G k).mp
            ((Finset.mem_filter.mp hk).2.2.trans_le htw)
          have hlt := (Finset.mem_filter.mp hk).2.2
          rwa [periodicImpulseTime_of_lt G hk_lt] at hlt⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun i hi ↦ by
          have hlt_i : periodicImpulseTime G i.val < t := by
            rw [periodicImpulseTime_of_lt G i.isLt]; exact (Finset.mem_filter.mp hi).2
          exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (lt_periodicBoundIdx_of_hasPeriodicImpulse G ⟨hm, hlt_i⟩), ⟨hm, hlt_i⟩⟩, Fin.ext rfl⟩)
        (fun k hk ↦ ?_)
      have hk_lt := (periodicImpulseTime_lt_omega_iff G k).mp
        ((Finset.mem_filter.mp hk).2.2.trans_le htw)
      have hseq_k := periodicImpulseTime_of_lt G hk_lt
      rw [periodicImpulseJump_of_lt G d ρ hk_lt,
        periodicImpulseProd_eq_impulseProd_of_le_omega G B t
          (fun j ↦ G.tau ⟨k, hk_lt⟩ < G.tau j ∧ G.tau j < t) _ fun l ↦
          ⟨fun ⟨⟨_, hkl⟩, ⟨_, hlt⟩⟩ ↦ by
            have hl := (periodicImpulseTime_lt_omega_iff G l).mp (hlt.trans_le htw)
            have hseq_l := periodicImpulseTime_of_lt G hl
            exact ⟨⟨l, hl⟩, rfl, by rwa [← hseq_k, ← hseq_l], by rwa [← hseq_l]⟩,
           fun ⟨j, hj, hkj, hjt⟩ ↦ hj ▸ ⟨⟨hm, by rwa [hseq_k, periodicImpulseTime_of_lt G j.isLt]⟩,
             ⟨hm, by rwa [periodicImpulseTime_of_lt G j.isLt]⟩⟩⟩]
      simp only [hseq_k]
    · have hm0 : G.numImpulses = 0 := Nat.eq_zero_of_not_pos hm
      have h1 : (Finset.range (periodicBoundIdx G t)).filter
          (fun k ↦ hasPeriodicImpulse G k t) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hm h.1
      have h2 : (Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < t)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ Fin.elim0 (hm0 ▸ i)
      simp only [h1, h2, Finset.sum_empty]

private lemma isOmegaRhoPeriodic_add_nat_mul (G : ImpulsiveGrid) (ρ : X ≃L[ℂ] X) {f : ℝ → X}
    (hf_per : IsOmegaRhoPeriodic G.omega ρ f) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → f (t + (n : ℝ) * G.omega) = (ρ ^ n) (f t) := by
  intro n
  induction n with
  | zero => intro t _; simp; rfl
  | succ n ih =>
    intro t ht
    rw [show t + ((n + 1 : ℕ) : ℝ) * G.omega = (t + (n : ℝ) * G.omega) + G.omega by
        push_cast; ring,
      hf_per _ (add_nonneg ht (mul_nonneg (Nat.cast_nonneg n) G.omega_pos.le)),
      ih ht, pow_succ']
    rfl

private lemma aestronglyMeasurable_and_bound_on_period (G : ImpulsiveGrid) (ρ : X ≃L[ℂ] X)
    {f : ℝ → X} (hf_per : IsOmegaRhoPeriodic G.omega ρ f)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 G.omega)))
    (hf_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖f τ‖ ≤ K) (n : ℕ) :
    AEStronglyMeasurable f
      (volume.restrict (Icc ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega))) ∧
    ∃ Kₙ : ℝ, ∀ᵐ τ ∂volume.restrict (Icc ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega)),
      ‖f τ‖ ≤ Kₙ := by
  let c : ℝ := (n : ℝ) * G.omega
  have hpre : (fun τ : ℝ ↦ τ - c) ⁻¹' Icc 0 G.omega =
      Icc ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega) := by
    ext τ
    simp only [mem_preimage, mem_Icc, c]
    push_cast
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - c)
      (volume.restrict (Icc ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega)))
      (volume.restrict (Icc 0 G.omega)) := by
    rw [← hpre]
    exact (measurePreserving_sub_right volume c).restrict_preimage measurableSet_Icc
  have heq : ∀ τ ∈ Icc ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega),
      f τ = (ρ ^ n) (f (τ - c)) := fun τ hτ ↦ by
    have hnn : 0 ≤ τ - c := sub_nonneg.mpr hτ.1
    simpa only [c, sub_add_cancel] using isOmegaRhoPeriodic_add_nat_mul G ρ hf_per n hnn
  refine ⟨?_, ?_⟩
  · have hcomp : AEStronglyMeasurable (fun τ ↦ (ρ ^ n) (f (τ - c)))
        (volume.restrict (Icc ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega))) :=
      (ρ ^ n).continuous.comp_aestronglyMeasurable (hf_meas.comp_measurePreserving hmp)
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (heq τ hτ).symm
  · obtain ⟨K, hK⟩ := hf_bdd
    refine ⟨‖((ρ ^ n : X ≃L[ℂ] X) : X →L[ℂ] X)‖ * max K 0, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmp.quasiMeasurePreserving.ae hK] with
      τ hτ hτK
    rw [heq τ hτ]
    exact (ContinuousLinearMap.le_opNorm ((ρ ^ n : X ≃L[ℂ] X) : X →L[ℂ] X) (f (τ - c))).trans
      (mul_le_mul_of_nonneg_left (hτK.trans (le_max_left K 0))
        (ContinuousLinearMap.opNorm_nonneg _))

private lemma open_shifted_interval_lt_periodicImpulseTime_iff (G : ImpulsiveGrid)
    (hm : 0 < G.numImpulses) (n : ℕ) (j : Fin (G.numImpulses + 1)) {τ : ℝ}
    (hτ : τ ∈ Ioo (G.node j.castSucc + (n : ℝ) * G.omega) (G.node j.succ + (n : ℝ) * G.omega))
    (l : ℕ) :
    τ < periodicImpulseTime G l ↔
      n < l / G.numImpulses ∨ (l / G.numImpulses = n ∧ j.val ≤ l % G.numImpulses) := by
  rw [periodicImpulseTime_def]
  simp only [hm, ↓reduceDIte]
  set q := l / G.numImpulses
  set r : Fin G.numImpulses := ⟨l % G.numImpulses, Nat.mod_lt l hm⟩
  have hτ_shift : τ - (n : ℝ) * G.omega ∈ Ioo (G.node j.castSucc) (G.node j.succ) :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hτ_lo : (n : ℝ) * G.omega < τ := by linarith [(G.node_mem_Icc j.castSucc).1, hτ.1]
  have hτ_hi : τ < ((n + 1 : ℕ) : ℝ) * G.omega := by
    push_cast; linarith [(G.node_mem_Icc j.succ).2, hτ.2]
  rcases lt_trichotomy q n with hqn | rfl | hnq
  · have hq1 : ((q + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hqn
    have hlt_tau : G.tau r + (q : ℝ) * G.omega < τ := by
      have : G.tau r < G.omega := G.tau_lt_omega r
      push_cast at hq1
      nlinarith [G.omega_pos]
    exact ⟨fun h ↦ absurd h (not_lt_of_gt hlt_tau),
      fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega⟩
  · have hiff := open_interval_gt_tau_iff G j hτ_shift r
    constructor
    · intro hlt
      exact Or.inr ⟨rfl, hiff.mp (by linarith)⟩
    · rintro (h | ⟨_, hle⟩)
      · omega
      · linarith [hiff.mpr hle]
  · have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnq
    have hgt_tau : τ < G.tau r + (q : ℝ) * G.omega := by
      have : 0 < G.tau r := G.tau_pos r
      nlinarith [G.omega_pos]
    exact ⟨fun _ ↦ Or.inl hnq, fun _ ↦ hgt_tau⟩

private lemma intervalIntegrable_periodicIntegrand [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (ρ : X ≃L[ℂ] X) {f : ℝ → X} (hf_per : IsOmegaRhoPeriodic G.omega ρ f)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 G.omega)))
    (hf_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖f τ‖ ≤ K)
    {t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun τ ↦ S.realOperator (t - τ)
      (periodicImpulseProd G B (periodicBoundIdx G t)
        (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l t) (f τ))) volume a b := by
  let ψ : ℝ → X := fun τ ↦ S.realOperator (t - τ)
    (periodicImpulseProd G B (periodicBoundIdx G t)
      (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l t) (f τ))
  obtain ⟨CS, _, hCS⟩ := exists_norm_realOperator_le_of_le_natCast S ⌈max t 0⌉₊
  have hS_bdd : ∀ τ : ℝ, 0 ≤ τ → ‖S.realOperator (t - τ)‖ ≤ max CS 1 := fun τ hτ ↦ by
    rcases le_total τ t with hτt | htτ
    · exact (hCS (t - τ) (sub_nonneg.mpr hτt)
        ((sub_le_self t hτ).trans ((le_max_left t 0).trans (Nat.le_ceil _)))).trans
          (le_max_left CS 1)
    · rw [S.realOperator_of_nonpos (sub_nonpos.mpr htτ)]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_right CS 1)
  have hperiod : ∀ n : ℕ,
      IntervalIntegrable ψ volume ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega) := by
    intro n
    obtain ⟨hmeas_n, Kₙ, hKₙ⟩ :=
      aestronglyMeasurable_and_bound_on_period G ρ hf_per hf_meas hf_bdd n
    have hsub_int : ∀ j : Fin (G.numImpulses + 1),
        IntervalIntegrable ψ volume (G.node j.castSucc + (n : ℝ) * G.omega)
          (G.node j.succ + (n : ℝ) * G.omega) := by
      intro j
      set aj := G.node j.castSucc + (n : ℝ) * G.omega
      set bj := G.node j.succ + (n : ℝ) * G.omega
      have habj : aj ≤ bj := add_le_add
        (G.node_strictMono.monotone (Fin.castSucc_le_succ j)) le_rfl
      have hsub : Ioo aj bj ⊆ Icc ((n : ℝ) * G.omega) (((n + 1 : ℕ) : ℝ) * G.omega) :=
        fun τ hτ ↦ by
          refine ⟨by linarith [(G.node_mem_Icc j.castSucc).1, hτ.1], ?_⟩
          push_cast; linarith [(G.node_mem_Icc j.succ).2, hτ.2]
      have hconst_op : ∃ L : X →L[ℝ] X, ∀ τ ∈ Ioo aj bj,
          ψ τ = S.realOperator (t - τ) (L (f τ)) := by
        by_cases hm : 0 < G.numImpulses
        · refine ⟨periodicImpulseProd G B (periodicBoundIdx G t)
              (fun l ↦ (n < l / G.numImpulses ∨
                (l / G.numImpulses = n ∧ j.val ≤ l % G.numImpulses)) ∧
                hasPeriodicImpulse G l t),
            fun τ hτ ↦ ?_⟩
          dsimp only [ψ]
          congr 1
          exact DFunLike.congr_fun (periodicImpulseProd_congr G B _ fun l ↦
            and_congr_left fun _ ↦
              open_shifted_interval_lt_periodicImpulseTime_iff G hm n j hτ l) (f τ)
        · refine ⟨ContinuousLinearMap.id ℝ X, fun τ _ ↦ ?_⟩
          dsimp only [ψ]
          rw [periodicImpulseProd_eq_id_of_forall_not G B _ (fun l h ↦ hm h.2.1)]
      obtain ⟨L, hL⟩ := hconst_op
      have hmeas_sub : AEStronglyMeasurable f (volume.restrict (Ioo aj bj)) :=
        hmeas_n.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hmeas_eval : AEStronglyMeasurable (fun τ ↦ S.realOperator (t - τ) (L (f τ)))
          (volume.restrict (Ioo aj bj)) :=
        (continuous_realOperator_eval S).comp_aestronglyMeasurable
          ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
            (L.continuous.comp_aestronglyMeasurable hmeas_sub))
      have hmeas_ψ : AEStronglyMeasurable ψ (volume.restrict (Ioo aj bj)) := by
        refine hmeas_eval.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (hL τ hτ).symm
      have hioo : IntegrableOn ψ (Ioo aj bj) volume := by
        refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas_ψ
          (max CS 1 * (‖L‖ * max Kₙ 0)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset hsub hKₙ] with τ hτ hτK
        rw [hL τ hτ]
        have hτ0 : 0 ≤ τ := (mul_nonneg (Nat.cast_nonneg n) G.omega_pos.le).trans (hsub hτ).1
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hS_bdd τ hτ0)
            ((ContinuousLinearMap.le_opNorm L _).trans
              (mul_le_mul_of_nonneg_left (hτK.trans (le_max_left Kₙ 0)) (norm_nonneg L)))
            (norm_nonneg _) (zero_le_one.trans (le_max_right CS 1)))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le habj).mpr
        (hioo.congr_set_ae Ioo_ae_eq_Ioc.symm)
    have hprefix : ∀ (k : ℕ) (hk : k ≤ G.numImpulses + 1),
        IntervalIntegrable ψ volume ((n : ℝ) * G.omega)
          (G.node ⟨k, Nat.lt_succ_of_le hk⟩ + (n : ℝ) * G.omega) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (G.numImpulses + 2)) = 0 from rfl,
          G.node_zero, zero_add]
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans (hsub_int ⟨k, Nat.lt_of_succ_le hk⟩)
    have hlast := hprefix (G.numImpulses + 1) le_rfl
    rw [show (⟨G.numImpulses + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (G.numImpulses + 2)) =
        Fin.last _ from rfl,
      G.node_last, show G.omega + (n : ℝ) * G.omega = ((n + 1 : ℕ) : ℝ) * G.omega by
        push_cast; ring] at hlast
    exact hlast
  have hfull : ∀ N : ℕ, IntervalIntegrable ψ volume 0 ((N : ℝ) * G.omega) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => exact ih.trans (hperiod N)
  set N : ℕ := Nat.ceil (b / G.omega)
  have hbN : b ≤ (N : ℝ) * G.omega := (div_le_iff₀ G.omega_pos).mp (Nat.le_ceil _)
  exact (hfull N).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (mul_nonneg (Nat.cast_nonneg N) G.omega_pos.le)]
    exact fun τ hτ ↦ ⟨ha.trans hτ.1, hτ.2.trans hbN⟩)

private lemma mildSol_step_add_omega [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ) {f : ℝ → X}
    (hf_per : IsOmegaRhoPeriodic G.omega ρ f)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 G.omega)))
    (hf_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖f τ‖ ≤ K)
    {y : ℝ → X} (hy_per : IsOmegaRhoPeriodic G.omega ρ y)
    (hy_on : IsLinearImpulsiveMildSolOn G S B d f y) {t : ℝ} (ht : 0 ≤ t)
    (hyt : y t =
      S.realOperator t
        (periodicImpulseProd G B (periodicBoundIdx G t) (fun k ↦ hasPeriodicImpulse G k t) (y 0)) +
      (∫ τ in (0 : ℝ)..t,
        S.realOperator (t - τ)
          (periodicImpulseProd G B (periodicBoundIdx G t)
            (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l t) (f τ))) +
      ∑ k ∈ (Finset.range (periodicBoundIdx G t)).filter (fun k ↦ hasPeriodicImpulse G k t),
        S.realOperator (t - periodicImpulseTime G k)
          (periodicImpulseProd G B (periodicBoundIdx G t)
            (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧ hasPeriodicImpulse G l t)
            (periodicImpulseJump G d ρ k))) :
    y (t + G.omega) =
      S.realOperator (t + G.omega)
        (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
          (fun k ↦ hasPeriodicImpulse G k (t + G.omega)) (y 0)) +
      (∫ τ in (0 : ℝ)..(t + G.omega),
        S.realOperator (t + G.omega - τ)
          (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
            (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l (t + G.omega)) (f τ))) +
      ∑ k ∈ (Finset.range (periodicBoundIdx G (t + G.omega))).filter
          (fun k ↦ hasPeriodicImpulse G k (t + G.omega)),
        S.realOperator (t + G.omega - periodicImpulseTime G k)
          (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
            (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧
              hasPeriodicImpulse G l (t + G.omega))
            (periodicImpulseJump G d ρ k)) := by
  classical
  have hend : y G.omega = ρ (y 0) := by simpa [zero_add] using hy_per 0 le_rfl
  have hy_w := mildSolOn_omega_eq G S B d hy_on
  let rhoR : X →L[ℝ] X := ρ.toContinuousLinearMap.restrictScalars ℝ
  have h_int_0w := intervalIntegrable_periodicIntegrand G S B ρ hf_per hf_meas hf_bdd
    (t := t + G.omega) le_rfl G.omega_pos.le
  have h_int_wtw := intervalIntegrable_periodicIntegrand G S B ρ hf_per hf_meas hf_bdd
    (t := t + G.omega) (a := G.omega) (b := t + G.omega) G.omega_pos.le (by linarith)
  have h_int_t := intervalIntegrable_periodicIntegrand G S B ρ hf_per hf_meas hf_bdd
    (t := t) le_rfl ht
  have h_int_w : IntervalIntegrable (fun τ ↦ S.realOperator (G.omega - τ)
      (impulseProd G B (fun i ↦ τ < G.tau i) (f τ))) volume 0 G.omega := by
    refine (intervalIntegrable_periodicIntegrand G S B ρ hf_per hf_meas hf_bdd
      (t := G.omega) le_rfl G.omega_pos.le).congr_ae (ae_of_all _ fun τ ↦ ?_)
    refine congrArg (S.realOperator (G.omega - τ)) (DFunLike.congr_fun ?_ (f τ))
    exact periodicImpulseProd_eq_impulseProd_of_le_omega G B G.omega
      (fun i ↦ τ < G.tau i) _ fun l ↦
      ⟨fun ⟨hτl, _, hlw⟩ ↦ by
        have hl := (periodicImpulseTime_lt_omega_iff G l).mp hlw
        have hseq := periodicImpulseTime_of_lt G hl
        exact ⟨⟨l, hl⟩, rfl, by rwa [← hseq]⟩,
       fun ⟨i, hi, hτi⟩ ↦ hi ▸
        ⟨by rwa [periodicImpulseTime_of_lt G i.isLt],
         Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i),
         (periodicImpulseTime_lt_omega_iff G i.val).mpr i.isLt⟩⟩
  by_cases hm : 0 < G.numImpulses
  · have hmono := periodicImpulseTime_strictMono_of_pos G hm
    have hne_w := periodicImpulseTime_ne_omega_of_pos G hm
    let M : ℕ := periodicBoundIdx G t + G.numImpulses + 1
    let Pt : X →L[ℝ] X :=
      periodicImpulseProd G B (periodicBoundIdx G t) (fun j ↦ hasPeriodicImpulse G j t)
    have hM_tw : ∀ k, hasPeriodicImpulse G k (t + G.omega) → k < M := fun k hk ↦ by
      rcases lt_or_ge k G.numImpulses with hk_lt | hk_ge
      · dsimp only [M]; omega
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
        have h1 := hk.2; rw [Nat.add_comm, periodicImpulseTime_add_numImpulses G hm] at h1
        have := lt_periodicBoundIdx_of_hasPeriodicImpulse G (t := t) (k := j) ⟨hm, by linarith⟩
        dsimp only [M]; omega
    have hM_w : ∀ k, hasPeriodicImpulse G k G.omega → k < M := fun k hk ↦
      (lt_periodicBoundIdx_of_hasPeriodicImpulse G hk).trans_le (by
        dsimp only [M]; rw [periodicBoundIdx_def, periodicBoundIdx_def, div_self G.omega_pos.ne',
          Nat.ceil_one]
        nlinarith [Nat.zero_le (Nat.ceil (t / G.omega))])
    have hsplit_w : ∀ (Q₁ : ℕ → Prop) [DecidablePred Q₁], (∀ j, Q₁ (j + G.numImpulses)) →
        periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
          (fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l (t + G.omega)) =
        Pt.comp (periodicImpulseProd G B (periodicBoundIdx G G.omega)
          (fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l G.omega)) := by
      intro Q₁ _ hQ₁
      rw [periodicImpulseProd_eq_of_bound G B
            (fun l hl ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G hl.2)
            (fun l hl ↦ hM_tw l hl.2),
          ← periodicImpulseProd_comp_of_ordered G B M
            (Q := fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l (t + G.omega))
            (Q₁ := fun l ↦ Q₁ l ∧ hasPeriodicImpulse G l G.omega)
            (Q₂ := fun l ↦ Q₁ l ∧ (0 < G.numImpulses ∧ G.omega < periodicImpulseTime G l ∧
              periodicImpulseTime G l < t + G.omega))
            (fun l ↦ ⟨fun ⟨h1, _, h2⟩ ↦ (lt_or_gt_of_ne (hne_w l)).imp
                (fun hlw ↦ ⟨h1, hm, hlw⟩) (fun hwl ↦ ⟨h1, hm, hwl, h2⟩), by
              rintro (⟨h1, _, hlw⟩ | ⟨h1, _, hwl, h2⟩)
              · exact ⟨h1, hm, by linarith⟩
              · exact ⟨h1, hm, h2⟩⟩)
            (fun i j hi hj ↦ hmono.lt_iff_lt.mp (hi.2.2.trans hj.2.2.1))]
      exact congrArg₂ ContinuousLinearMap.comp
        ((periodicImpulseProd_shift_to_bound G B hm ht Q₁ (fun _ ↦ True)
          (fun j ↦ ⟨fun _ ↦ trivial, fun _ ↦ hQ₁ j⟩)).trans
          (periodicImpulseProd_congr G B _ fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩))
        (periodicImpulseProd_eq_of_bound G B (fun l hl ↦ hM_w l hl.2)
          (fun l hl ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G hl.2))
    have hprod0 : periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
        (fun k ↦ hasPeriodicImpulse G k (t + G.omega)) =
        Pt.comp (impulseProd G B (fun _ ↦ True)) := by
      rw [periodicImpulseProd_congr G B _ (Q₁ := fun l ↦ hasPeriodicImpulse G l (t + G.omega))
          (Q₂ := fun l ↦ True ∧ hasPeriodicImpulse G l (t + G.omega))
          (fun l ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩),
        hsplit_w (fun _ ↦ True) (fun _ ↦ trivial)]
      exact congrArg _ (periodicImpulseProd_eq_impulseProd_of_le_omega G B G.omega _ _ fun k ↦
        ⟨fun ⟨_, hk⟩ ↦ ⟨⟨k, (periodicImpulseTime_lt_omega_iff G k).mp hk.2⟩, rfl, trivial⟩,
          fun ⟨i, hi, _⟩ ↦ hi ▸
            ⟨trivial, hm, (periodicImpulseTime_lt_omega_iff G i.val).mpr i.isLt⟩⟩)
    have hS_tw_eq : (Finset.range (periodicBoundIdx G (t + G.omega))).filter
          (fun k ↦ hasPeriodicImpulse G k (t + G.omega)) =
        (Finset.range M).filter (fun k ↦ hasPeriodicImpulse G k (t + G.omega)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨_, hk⟩ ↦ ⟨hM_tw k hk, hk⟩,
        fun ⟨_, hk⟩ ↦ ⟨lt_periodicBoundIdx_of_hasPeriodicImpulse G hk, hk⟩⟩
    have hint_part1 : (∫ τ in (0 : ℝ)..G.omega,
          S.realOperator (t + G.omega - τ)
            (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l (t + G.omega))
              (f τ))) =
        S.realOperator t (Pt (∫ τ in (0 : ℝ)..G.omega,
          S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (f τ)))) := by
      have hcongr : EqOn (fun τ ↦ S.realOperator (t + G.omega - τ)
            (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l (t + G.omega)) (f τ)))
          (fun τ ↦ ((S.realOperator t).comp Pt)
            (S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (f τ))))
          (uIcc 0 G.omega) := by
        intro τ hτ
        rw [uIcc_of_le G.omega_pos.le] at hτ
        have hwt_nn : 0 ≤ G.omega - τ := sub_nonneg.mpr hτ.2
        dsimp only
        rw [hsplit_w (fun l ↦ τ < periodicImpulseTime G l) (fun j ↦ by
              rw [periodicImpulseTime_add_numImpulses G hm]
              linarith [periodicImpulseTime_pos G j, hτ.2]),
          periodicImpulseProd_eq_impulseProd_of_le_omega G B G.omega (fun i ↦ τ < G.tau i) _
            (fun l ↦ ⟨fun ⟨hτl, hlw⟩ ↦ by
                have hl := (periodicImpulseTime_lt_omega_iff G l).mp hlw.2
                have hseq := periodicImpulseTime_of_lt G hl
                exact ⟨⟨l, hl⟩, rfl, by rwa [← hseq]⟩,
              fun ⟨i, hi, hτi⟩ ↦ hi ▸
                ⟨by rwa [periodicImpulseTime_of_lt G i.isLt],
                  hm, (periodicImpulseTime_lt_omega_iff G i.val).mpr i.isLt⟩⟩),
          comp_apply, show t + G.omega - τ = t + (G.omega - τ) by ring,
          S.realOperator_add_apply t (G.omega - τ) ht hwt_nn]
        simp only [comp_apply]
        exact congrArg (S.realOperator t) (DFunLike.congr_fun
          (commute_periodicImpulseProd G B (periodicBoundIdx G t)
            (fun j ↦ hasPeriodicImpulse G j t) (hSB _ hwt_nn)) _)
      rw [intervalIntegral.integral_congr hcongr,
        ((S.realOperator t).comp Pt).intervalIntegral_comp_comm h_int_w]
      rfl
    have hint_part2 : (∫ τ in G.omega..(t + G.omega),
          S.realOperator (t + G.omega - τ)
            (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l (t + G.omega))
              (f τ))) =
        ρ (∫ u in (0 : ℝ)..t,
          S.realOperator (t - u)
            (periodicImpulseProd G B (periodicBoundIdx G t)
              (fun j ↦ u < periodicImpulseTime G j ∧ hasPeriodicImpulse G j t) (f u))) := by
      have hshift : (∫ τ in G.omega..(t + G.omega),
            S.realOperator (t + G.omega - τ)
              (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
                (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l (t + G.omega))
                (f τ))) =
          ∫ u in (0 : ℝ)..t,
            S.realOperator (t + G.omega - (u + G.omega))
              (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
                (fun l ↦ u + G.omega < periodicImpulseTime G l ∧
                  hasPeriodicImpulse G l (t + G.omega))
                (f (u + G.omega))) := by
        simpa only [zero_add] using (intervalIntegral.integral_comp_add_right
          (fun τ ↦ S.realOperator (t + G.omega - τ)
            (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l (t + G.omega)) (f τ)))
          G.omega (a := 0) (b := t)).symm
      rw [hshift]
      have hcongr : EqOn (fun u ↦ S.realOperator (t + G.omega - (u + G.omega))
            (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ u + G.omega < periodicImpulseTime G l ∧
                hasPeriodicImpulse G l (t + G.omega))
              (f (u + G.omega))))
          (fun u ↦ rhoR (S.realOperator (t - u)
            (periodicImpulseProd G B (periodicBoundIdx G t)
              (fun j ↦ u < periodicImpulseTime G j ∧ hasPeriodicImpulse G j t) (f u))))
          (uIcc 0 t) := by
        intro u hu
        rw [uIcc_of_le ht] at hu
        dsimp only
        rw [show t + G.omega - (u + G.omega) = t - u by ring, hf_per u hu.1,
          (periodicImpulseProd_eq_of_bound G B
            (fun l hl ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G hl.2)
            (fun l hl ↦ hM_tw l hl.2)).trans
            ((periodicImpulseProd_congr G B M fun l ↦
              ⟨fun ⟨hlu, _, hltw⟩ ↦ ⟨hlu, hm, by linarith [hu.1], hltw⟩,
               fun ⟨hlu, _, _, hltw⟩ ↦ ⟨hlu, hm, hltw⟩⟩).trans
            (periodicImpulseProd_shift_to_bound G B hm ht
              (Q₁ := fun l ↦ u + G.omega < periodicImpulseTime G l)
              (Q₁' := fun j ↦ u < periodicImpulseTime G j)
              fun j ↦ by
                rw [periodicImpulseTime_add_numImpulses G hm]
                exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩))]
        exact semigroup_periodicImpulseProd_rho_comm G S B ρ hSρ hBρ (periodicBoundIdx G t) _
          (sub_nonneg.mpr hu.2) (f u)
      rw [intervalIntegral.integral_congr hcongr, rhoR.intervalIntegral_comp_comm h_int_t]
      rfl
    have hsum_part1 :
        ∑ k ∈ ((Finset.range M).filter (fun k ↦ hasPeriodicImpulse G k (t + G.omega))).filter
            (fun k ↦ k < G.numImpulses),
          S.realOperator (t + G.omega - periodicImpulseTime G k)
            (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧
                hasPeriodicImpulse G l (t + G.omega))
              (periodicImpulseJump G d ρ k)) =
        S.realOperator t (Pt (∑ i : Fin G.numImpulses,
          S.realOperator (G.omega - G.tau i)
            (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_bij
        (fun k hk ↦ (⟨k, (Finset.mem_filter.mp hk).2⟩ : Fin G.numImpulses))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun r _ ↦ ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := r.isLt; dsimp only [M]; omega), ⟨hm, by
            rw [periodicImpulseTime_of_lt G r.isLt]; linarith [G.tau_lt_omega r]⟩⟩,
          r.isLt⟩, Fin.ext rfl⟩) (fun k hk ↦ ?_)
      have hk_lt := (Finset.mem_filter.mp hk).2
      have hseq_k := periodicImpulseTime_of_lt G hk_lt
      have hwt_nn : 0 ≤ G.omega - G.tau ⟨k, hk_lt⟩ := sub_nonneg.mpr (G.tau_lt_omega _).le
      rw [periodicImpulseJump_of_lt G d ρ hk_lt,
        hsplit_w (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l)) (fun j ↦ ⟨hm, by
          rw [periodicImpulseTime_add_numImpulses G hm]
          linarith [periodicImpulseTime_pos G j, hseq_k, G.tau_lt_omega ⟨k, hk_lt⟩]⟩),
        periodicImpulseProd_eq_impulseProd_of_le_omega G B G.omega
          (fun r' ↦ G.tau ⟨k, hk_lt⟩ < G.tau r') _ (fun l ↦ ⟨fun ⟨hkl, hlw⟩ ↦ by
              have hl_lt := (periodicImpulseTime_lt_omega_iff G l).mp hlw.2
              have h1 := hkl.2; rw [hseq_k, periodicImpulseTime_of_lt G hl_lt] at h1
              exact ⟨⟨l, hl_lt⟩, rfl, h1⟩,
            fun ⟨r', hr', hkr⟩ ↦ hr' ▸
              ⟨⟨hm, by rwa [hseq_k, periodicImpulseTime_of_lt G r'.isLt]⟩,
               ⟨hm, (periodicImpulseTime_lt_omega_iff G r'.val).mpr r'.isLt⟩⟩⟩),
        comp_apply,
        show t + G.omega - periodicImpulseTime G k = t + (G.omega - G.tau ⟨k, hk_lt⟩) by
          rw [hseq_k]; ring,
        S.realOperator_add_apply t _ ht hwt_nn]
      exact congrArg (S.realOperator t) (DFunLike.congr_fun
        (commute_periodicImpulseProd G B (periodicBoundIdx G t)
          (fun j ↦ hasPeriodicImpulse G j t) (hSB _ hwt_nn)) _)
    have hsum_part2 :
        ∑ k ∈ ((Finset.range M).filter (fun k ↦ hasPeriodicImpulse G k (t + G.omega))).filter
            (fun k ↦ ¬ k < G.numImpulses),
          S.realOperator (t + G.omega - periodicImpulseTime G k)
            (periodicImpulseProd G B (periodicBoundIdx G (t + G.omega))
              (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧
                hasPeriodicImpulse G l (t + G.omega))
              (periodicImpulseJump G d ρ k)) =
        ρ (∑ j ∈ (Finset.range (periodicBoundIdx G t)).filter (fun j ↦ hasPeriodicImpulse G j t),
          S.realOperator (t - periodicImpulseTime G j)
            (periodicImpulseProd G B (periodicBoundIdx G t)
              (fun l ↦ hasPeriodicImpulse G j (periodicImpulseTime G l) ∧
                hasPeriodicImpulse G l t)
              (periodicImpulseJump G d ρ j))) := by
      rw [map_sum]
      refine Finset.sum_bij
        (t := (Finset.range (periodicBoundIdx G t)).filter (fun j ↦ hasPeriodicImpulse G j t))
        (fun k _ ↦ k - G.numImpulses)
        (fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk.2)
          have h1 := (Finset.mem_filter.mp hk.1).2.2
          rw [Nat.add_comm, periodicImpulseTime_add_numImpulses G hm] at h1
          rw [Nat.add_sub_cancel_left]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (lt_periodicBoundIdx_of_hasPeriodicImpulse G ⟨hm, by linarith⟩), ⟨hm, by linarith⟩⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 := not_lt.mp (Finset.mem_filter.mp hk₁).2
          have h2 := not_lt.mp (Finset.mem_filter.mp hk₂).2; omega)
        (fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          exact ⟨j + G.numImpulses, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj.1; dsimp only [M]; omega),
              ⟨hm, by rw [periodicImpulseTime_add_numImpulses G hm]; linarith [hj.2.2]⟩⟩,
            by omega⟩, Nat.add_sub_cancel j _⟩)
        (fun k hk ↦ ?_)
      rw [Finset.mem_filter] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk.2)
      have h1 := (Finset.mem_filter.mp hk.1).2.2
      rw [Nat.add_comm, periodicImpulseTime_add_numImpulses G hm] at h1
      rw [Nat.add_sub_cancel_left, Nat.add_comm G.numImpulses j,
        show t + G.omega - periodicImpulseTime G (j + G.numImpulses) =
          t - periodicImpulseTime G j by rw [periodicImpulseTime_add_numImpulses G hm]; ring,
        show periodicImpulseJump G d ρ (j + G.numImpulses) =
          ρ (periodicImpulseJump G d ρ j) by
          rw [periodicImpulseJump_def, periodicImpulseJump_def]
          simp only [hm, ↓reduceDIte, Nat.add_div_right _ hm, Nat.add_mod_right, pow_succ']
          rfl,
        (periodicImpulseProd_eq_of_bound G B
          (fun l hl ↦ lt_periodicBoundIdx_of_hasPeriodicImpulse G hl.2)
          (fun l hl ↦ hM_tw l hl.2)).trans
          ((periodicImpulseProd_congr G B M fun l ↦
            ⟨fun ⟨ha, _, hb⟩ ↦ by
              have ha2 := ha.2
              rw [periodicImpulseTime_add_numImpulses G hm] at ha2
              exact ⟨ha, hm, by linarith [ha2, periodicImpulseTime_pos G j], hb⟩,
             fun ⟨ha, _, _, hb⟩ ↦ ⟨ha, ⟨hm, hb⟩⟩⟩).trans
          (periodicImpulseProd_shift_to_bound G B hm ht
            (Q₁ := fun l ↦ hasPeriodicImpulse G (j + G.numImpulses) (periodicImpulseTime G l))
            (Q₁' := fun l' ↦ hasPeriodicImpulse G j (periodicImpulseTime G l'))
            fun l' ↦ ⟨fun ⟨_, h1⟩ ↦ by
                rw [periodicImpulseTime_add_numImpulses G hm,
                  periodicImpulseTime_add_numImpulses G hm] at h1
                exact ⟨hm, by linarith⟩,
              fun ⟨_, h1⟩ ↦ ⟨hm, by
                rw [periodicImpulseTime_add_numImpulses G hm,
                  periodicImpulseTime_add_numImpulses G hm]; linarith⟩⟩))]
      exact semigroup_periodicImpulseProd_rho_comm G S B ρ hSρ hBρ
        (periodicBoundIdx G t) _ (s := t - periodicImpulseTime G j) (by linarith) _
    have hcomm_w := DFunLike.congr_fun (commute_periodicImpulseProd G B (periodicBoundIdx G t)
      (fun j ↦ hasPeriodicImpulse G j t) (hSB G.omega G.omega_pos.le))
      ((impulseProd G B (fun _ ↦ True)) (y 0))
    simp only [comp_apply] at hcomm_w
    rw [hy_per t ht, hyt, map_add ρ, map_add ρ,
      ← semigroup_periodicImpulseProd_rho_comm G S B ρ hSρ hBρ (periodicBoundIdx G t) _ ht (y 0),
      ← hend, hy_w, map_add Pt, map_add Pt, map_add (S.realOperator t), map_add (S.realOperator t),
      hprod0, comp_apply, S.realOperator_add_apply t G.omega ht G.omega_pos.le, hcomm_w,
      ← intervalIntegral.integral_add_adjacent_intervals h_int_0w h_int_wtw,
      hint_part1, hint_part2, hS_tw_eq,
      ← Finset.sum_filter_add_sum_filter_not
        ((Finset.range M).filter (fun k ↦ hasPeriodicImpulse G k (t + G.omega)))
        (fun k ↦ k < G.numImpulses),
      hsum_part1, hsum_part2]
    dsimp only [Pt]
    abel
  · have hm0 : G.numImpulses = 0 := Nat.eq_zero_of_not_pos hm
    have hno : ∀ s k, ¬ hasPeriodicImpulse G k s := fun _ _ h ↦ hm h.1
    have hno_and : ∀ s τ l, ¬ (τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l s) :=
      fun _ _ _ h ↦ hm h.2.1
    have hfilt : ∀ s, (Finset.range (periodicBoundIdx G s)).filter
        (fun k ↦ hasPeriodicImpulse G k s) = ∅ := fun s ↦
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ hno s k
    have hfin_empty : (Finset.univ : Finset (Fin G.numImpulses)) = ∅ := by
      ext i; exact Fin.elim0 (hm0 ▸ i)
    simp only [periodicImpulseProd_eq_id_of_forall_not G B _ (hno _),
      periodicImpulseProd_eq_id_of_forall_not G B _ (hno_and _ _),
      hfilt, Finset.sum_empty, add_zero, id_apply] at hyt h_int_t h_int_0w h_int_wtw ⊢
    simp only [impulseProd_eq_id_of_forall_not G B (fun i ↦ Fin.elim0 (hm0 ▸ i)),
      hfin_empty, Finset.sum_empty, add_zero, id_apply] at hy_w h_int_w
    have hint_part1 : (∫ τ in (0 : ℝ)..G.omega, S.realOperator (t + G.omega - τ) (f τ)) =
        S.realOperator t (∫ τ in (0 : ℝ)..G.omega, S.realOperator (G.omega - τ) (f τ)) := by
      have hcongr : EqOn (fun τ ↦ S.realOperator (t + G.omega - τ) (f τ))
          (fun τ ↦ S.realOperator t (S.realOperator (G.omega - τ) (f τ))) (uIcc 0 G.omega) := by
        intro τ hτ
        rw [uIcc_of_le G.omega_pos.le] at hτ
        dsimp only
        rw [show t + G.omega - τ = t + (G.omega - τ) by ring,
          S.realOperator_add_apply t (G.omega - τ) ht (sub_nonneg.mpr hτ.2)]
      rw [intervalIntegral.integral_congr hcongr,
        (S.realOperator t).intervalIntegral_comp_comm h_int_w]
    have hint_part2 : (∫ τ in G.omega..(t + G.omega), S.realOperator (t + G.omega - τ) (f τ)) =
        ρ (∫ u in (0 : ℝ)..t, S.realOperator (t - u) (f u)) := by
      have hshift : (∫ τ in G.omega..(t + G.omega), S.realOperator (t + G.omega - τ) (f τ)) =
          ∫ u in (0 : ℝ)..t, S.realOperator (t + G.omega - (u + G.omega)) (f (u + G.omega)) := by
        simpa only [zero_add] using (intervalIntegral.integral_comp_add_right
          (fun τ ↦ S.realOperator (t + G.omega - τ) (f τ)) G.omega (a := 0) (b := t)).symm
      rw [hshift]
      have hcongr : EqOn (fun u ↦ S.realOperator (t + G.omega - (u + G.omega)) (f (u + G.omega)))
          (fun u ↦ rhoR (S.realOperator (t - u) (f u))) (uIcc 0 t) := by
        intro u hu
        rw [uIcc_of_le ht] at hu
        dsimp only
        rw [show t + G.omega - (u + G.omega) = t - u by ring, hf_per u hu.1]
        exact (DFunLike.congr_fun (hSρ (t - u) (sub_nonneg.mpr hu.2)) (f u)).symm
      rw [intervalIntegral.integral_congr hcongr, rhoR.intervalIntegral_comp_comm h_int_t]
      rfl
    have hcomm0 : ρ (S.realOperator t (y 0)) = S.realOperator t (ρ (y 0)) :=
      DFunLike.congr_fun (hSρ t ht) (y 0)
    rw [hy_per t ht, hyt, map_add ρ, hcomm0, ← hend, hy_w, map_add (S.realOperator t),
      ← intervalIntegral.integral_add_adjacent_intervals h_int_0w h_int_wtw,
      hint_part1, hint_part2, S.realOperator_add_apply t G.omega ht G.omega_pos.le, add_assoc]

/-- Under `(A1)–(A3)`, an $(\omega, \rho)$-periodic function `y` satisfying the nonhomogeneous
linear impulsive mild equation on `[0, G.omega]` for an $(\omega, \rho)$-periodic measurable
essentially bounded forcing `f` satisfies the full half-line mild equation on `[0, ∞)`. -/
theorem isLinearImpulsiveMildSol_of_mildSolOn [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ) {f : ℝ → X}
    (hf_per : IsOmegaRhoPeriodic G.omega ρ f)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 G.omega)))
    (hf_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖f τ‖ ≤ K)
    {y : ℝ → X} (hy_per : IsOmegaRhoPeriodic G.omega ρ y)
    (hy_on : IsLinearImpulsiveMildSolOn G S B d f y) :
    IsLinearImpulsiveMildSol G S B d ρ f y := by
  have hind : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * G.omega) →
      y t =
        S.realOperator t
          (periodicImpulseProd G B (periodicBoundIdx G t) (fun k ↦ hasPeriodicImpulse G k t)
            (y 0)) +
        (∫ τ in (0 : ℝ)..t,
          S.realOperator (t - τ)
            (periodicImpulseProd G B (periodicBoundIdx G t)
              (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l t) (f τ))) +
        ∑ k ∈ (Finset.range (periodicBoundIdx G t)).filter (fun k ↦ hasPeriodicImpulse G k t),
          S.realOperator (t - periodicImpulseTime G k)
            (periodicImpulseProd G B (periodicBoundIdx G t)
              (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧
                hasPeriodicImpulse G l t)
              (periodicImpulseJump G d ρ k)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht_icc : t ∈ Icc 0 G.omega := by simpa using ht
      have htw : t ≤ G.omega := ht_icc.2
      rw [(isLinearImpulsiveMildSolOn_iff G S B d f y).mp hy_on t ht_icc,
        periodicImpulseProd_eq_impulseProd_of_le_omega G B t (fun i ↦ G.tau i < t) _ fun k ↦
          ⟨fun ⟨_, hlt⟩ ↦ by
            have hk := (periodicImpulseTime_lt_omega_iff G k).mp (hlt.trans_le htw)
            refine ⟨⟨k, hk⟩, rfl, ?_⟩
            rwa [periodicImpulseTime_of_lt G hk] at hlt,
           fun ⟨i, hi, hlt⟩ ↦ hi ▸ ⟨Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i),
            by rwa [periodicImpulseTime_of_lt G i.isLt]⟩⟩]
      congr 1
      · congr 1
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        refine congrArg (S.realOperator (t - τ)) (DFunLike.congr_fun ?_ (f τ))
        exact (periodicImpulseProd_eq_impulseProd_of_le_omega G B t
          (fun i ↦ τ < G.tau i ∧ G.tau i < t) _ fun l ↦
            ⟨fun ⟨hτl, _, hlt⟩ ↦ by
              have hl := (periodicImpulseTime_lt_omega_iff G l).mp (hlt.trans_le htw)
              have hseq := periodicImpulseTime_of_lt G hl
              exact ⟨⟨l, hl⟩, rfl, by rwa [← hseq], by rwa [← hseq]⟩,
             fun ⟨i, hi, hτi, hit⟩ ↦ hi ▸
              ⟨by rwa [periodicImpulseTime_of_lt G i.isLt],
               Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i),
               by rwa [periodicImpulseTime_of_lt G i.isLt]⟩⟩).symm
      · by_cases hm : 0 < G.numImpulses
        · refine (Finset.sum_bij
            (fun k hk ↦ ⟨k, (periodicImpulseTime_lt_omega_iff G k).mp
              ((Finset.mem_filter.mp hk).2.2.trans_le htw)⟩)
            (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hk_lt := (periodicImpulseTime_lt_omega_iff G k).mp
                ((Finset.mem_filter.mp hk).2.2.trans_le htw)
              have hlt := (Finset.mem_filter.mp hk).2.2
              rwa [periodicImpulseTime_of_lt G hk_lt] at hlt⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun i hi ↦ by
              have hlt_i : periodicImpulseTime G i.val < t := by
                rw [periodicImpulseTime_of_lt G i.isLt]; exact (Finset.mem_filter.mp hi).2
              exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                (lt_periodicBoundIdx_of_hasPeriodicImpulse G ⟨hm, hlt_i⟩), ⟨hm, hlt_i⟩⟩,
                Fin.ext rfl⟩)
            (fun k hk ↦ ?_)).symm
          have hk_lt := (periodicImpulseTime_lt_omega_iff G k).mp
            ((Finset.mem_filter.mp hk).2.2.trans_le htw)
          have hseq_k := periodicImpulseTime_of_lt G hk_lt
          rw [periodicImpulseJump_of_lt G d ρ hk_lt,
            periodicImpulseProd_eq_impulseProd_of_le_omega G B t
              (fun j ↦ G.tau ⟨k, hk_lt⟩ < G.tau j ∧ G.tau j < t) _ fun l ↦
              ⟨fun ⟨⟨_, hkl⟩, ⟨_, hlt⟩⟩ ↦ by
                have hl := (periodicImpulseTime_lt_omega_iff G l).mp (hlt.trans_le htw)
                have hseq_l := periodicImpulseTime_of_lt G hl
                exact ⟨⟨l, hl⟩, rfl, by rwa [← hseq_k, ← hseq_l], by rwa [← hseq_l]⟩,
               fun ⟨j, hj, hkj, hjt⟩ ↦ hj ▸
                 ⟨⟨hm, by rwa [hseq_k, periodicImpulseTime_of_lt G j.isLt]⟩,
                  ⟨hm, by rwa [periodicImpulseTime_of_lt G j.isLt]⟩⟩⟩]
          simp only [hseq_k]
        · have hm0 : G.numImpulses = 0 := Nat.eq_zero_of_not_pos hm
          have h1 : (Finset.range (periodicBoundIdx G t)).filter
              (fun k ↦ hasPeriodicImpulse G k t) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hm h.1
          have h2 : (Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < t)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i _ ↦ Fin.elim0 (hm0 ▸ i)
          simp only [h1, h2, Finset.sum_empty]
    | succ n ih =>
      intro t ht
      rcases le_or_gt t (((n + 1 : ℕ) : ℝ) * G.omega) with hle | hgt
      · exact ih t ⟨ht.1, hle⟩
      · have hs0 : 0 ≤ t - G.omega := by
          have : G.omega ≤ ((n + 1 : ℕ) : ℝ) * G.omega := by
            have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            nlinarith [G.omega_pos]
          linarith
        have hs_ub : t - G.omega ≤ ((n + 1 : ℕ) : ℝ) * G.omega := by
          have h2 := ht.2
          push_cast at h2 ⊢
          linarith
        have hstep := mildSol_step_add_omega G S B d ρ hSB hSρ hBρ hf_per hf_meas hf_bdd hy_per
          hy_on hs0 (ih (t - G.omega) ⟨hs0, hs_ub⟩)
        simpa only [sub_add_cancel] using hstep
  intro t ht
  set n : ℕ := Nat.floor (t / G.omega)
  have ht_ub : t ≤ ((n + 1 : ℕ) : ℝ) * G.omega := by
    have hlt := (div_lt_iff₀ G.omega_pos).mp (Nat.lt_floor_add_one (t / G.omega))
    push_cast
    exact hlt.le
  exact hind n t ⟨ht, ht_ub⟩

/-! ### 2. Lemma 2.3: Green's Function Representation -/

/-- Boundary periodicity identity for Green's kernel `H(ω, τ) = ρ ∘ H(0, τ)` for `τ ∈ [0, ω)`. -/
lemma greenKernel_omega_eq_rho_zero (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    {τ : ℝ} (hτ : τ ∈ Ico 0 G.omega) :
    greenKernel G S B Rinv G.omega τ =
      (ρ.toContinuousLinearMap.restrictScalars ℝ).comp (greenKernel G S B Rinv 0 τ) := by
  have hnot_lt0 : ¬ (τ < 0) := not_lt_of_ge hτ.1
  rw [greenKernel_def, greenKernel_def]
  simp only [hτ.2, hnot_lt0, ↓reduceIte, sub_self, S.realOperator_zero,
    impulseProd_eq_id_of_forall_not G B fun i ↦ not_lt_of_ge (G.tau_pos i).le,
    impulseProd_eq_id_of_forall_not G B fun i ↦ not_le_of_gt (G.tau_lt_omega i),
    impulseProd_congr G B (P := fun i ↦ G.tau i < G.omega) (Q := fun _ ↦ True)
      (fun i ↦ ⟨fun _ ↦ trivial, fun _ ↦ G.tau_lt_omega i⟩),
    impulseProd_congr G B (P := fun i ↦ τ < G.tau i ∧ G.tau i < G.omega)
      (Q := fun i ↦ τ < G.tau i) (fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩),
    id_comp, comp_id]
  have hmon : (S.realOperator G.omega).comp (impulseProd G B (fun _ ↦ True)) =
      ρ.toContinuousLinearMap.restrictScalars ℝ - monodromyOp G S B ρ := by
    rw [monodromyOp_def]; abel
  rw [show (S.realOperator G.omega).comp ((impulseProd G B (fun _ ↦ True)).comp Rinv) +
      ContinuousLinearMap.id ℝ X = (ρ.toContinuousLinearMap.restrictScalars ℝ).comp Rinv by
    rw [← comp_assoc, hmon, ContinuousLinearMap.sub_comp, hRinv_r, sub_add_cancel]]
  simp only [comp_assoc]

private lemma greenKernel_expansion_identity [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (Rinv : X →L[ℝ] X) (hSB : CommutesSemigroupImpulse G S B)
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 G.omega)) {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    S.realOperator t (impulseProd G B (fun i ↦ G.tau i < t) (Rinv ((∫ τ in (0 : ℝ)..G.omega,
          S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (f τ))) +
        ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
            (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))))) +
    (∫ τ in (0 : ℝ)..t,
      S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (f τ))) +
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t), S.realOperator (t - G.tau i)
        (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j < t) (d i)) =
    (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (f τ)) +
    ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i) := by
  let K_int : ℝ → X := fun τ ↦
    S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (f τ))
  let Lt : X →L[ℝ] X := (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp Rinv)
  have hK_int_integrable : IntervalIntegrable K_int volume 0 G.omega :=
    (intervalIntegrable_semigroup_impulseProd_f G S B hf (fun _ ↦ True)
      le_rfl G.omega_pos.le le_rfl le_rfl).congr_ae (ae_of_all _ fun τ ↦ by
        dsimp only [K_int]; rw [impulseProd_congr G B fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩])
  have hLt_integrable : IntervalIntegrable (fun τ ↦ Lt (K_int τ)) volume 0 G.omega :=
    ⟨Lt.integrable_comp hK_int_integrable.1, Lt.integrable_comp hK_int_integrable.2⟩
  have hLt_0t : IntervalIntegrable (fun τ ↦ Lt (K_int τ)) volume 0 t := hLt_integrable.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le G.omega_pos.le]; exact fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩)
  have hLt_tw : IntervalIntegrable (fun τ ↦ Lt (K_int τ)) volume t G.omega :=
    hLt_integrable.mono_set
      (by rw [uIcc_of_le ht.2, uIcc_of_le G.omega_pos.le]; exact fun τ hτ ↦ ⟨ht.1.trans hτ.1, hτ.2⟩)
  have h_kernel_lt : ∀ {τ : ℝ} (hτt : τ < t) (x : X),
      Lt (S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) x)) +
        S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) x) =
      greenKernel G S B Rinv t τ x := by
    intro τ hτt x; have hwt_nn : 0 ≤ G.omega - t := sub_nonneg.mpr ht.2
    have htr_nn : 0 ≤ t - τ := sub_nonneg.mpr hτt.le
    have hp_split : impulseProd G B (fun i ↦ τ < G.tau i) =
        (impulseProd G B (fun i ↦ t ≤ G.tau i)).comp
          (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)) := by
      rw [← impulseProd_congr G B (P := fun i ↦ τ < G.tau i ∧ G.tau i < G.omega)
            (Q := fun i ↦ τ < G.tau i) (fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩),
          ← impulseProd_congr G B (P := fun i ↦ t ≤ G.tau i ∧ G.tau i < G.omega)
            (Q := fun i ↦ t ≤ G.tau i) (fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩)]
      exact (impulseProd_split_at_tau G B hτt.le ht.2 (fun heq ↦ absurd heq hτt.ne)).symm
    have hcomm_tr := DFunLike.congr_fun
      (commute_impulseProd G B (fun i ↦ t ≤ G.tau i) (hSB (t - τ) htr_nn))
      ((impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)) x)
    simp only [comp_apply] at hcomm_tr
    rw [greenKernel_def]; simp only [hτt, ↓reduceIte, Lt, add_apply, comp_apply, id_apply]
    rw [show G.omega - τ = (G.omega - t) + (t - τ) by ring,
      S.realOperator_add_apply (G.omega - t) (t - τ) hwt_nn htr_nn, hp_split, comp_apply, hcomm_tr]
  have h_kernel_ge : ∀ {τ : ℝ} (htτ : ¬ (τ < t)) (x : X),
      Lt (S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) x)) =
      greenKernel G S B Rinv t τ x := fun htτ x ↦ by
    rw [greenKernel_def]; simp only [htτ, ↓reduceIte, Lt, comp_apply]
  have hae_0t : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t →
      Lt (K_int τ) + S.realOperator (t - τ)
        (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (f τ)) =
      greenKernel G S B Rinv t τ (f τ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with τ hne hτ
    rw [uIoc_of_le ht.1] at hτ; exact h_kernel_lt (lt_of_le_of_ne hτ.2 hne) (f τ)
  have hae_tw : ∀ᵐ τ ∂volume, τ ∈ uIoc t G.omega →
      Lt (K_int τ) = greenKernel G S B Rinv t τ (f τ) :=
    Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le ht.2] at hτ; exact h_kernel_ge (not_lt_of_gt hτ.1) (f τ)
  have h_f_0t := intervalIntegrable_semigroup_impulseProd_f G S B hf
    (fun i ↦ G.tau i < t) le_rfl ht.1 ht.2 ht.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals hLt_0t hLt_tw
  have hLt_int : Lt (∫ τ in (0 : ℝ)..G.omega, K_int τ) = ∫ τ in (0 : ℝ)..G.omega, Lt (K_int τ) :=
    (Lt.intervalIntegral_comp_comm hK_int_integrable).symm
  have hint_f : (∫ τ in (0 : ℝ)..t, Lt (K_int τ)) + (∫ τ in t..G.omega, Lt (K_int τ)) +
      (∫ τ in (0 : ℝ)..t,
        S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (f τ))) =
      ∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (f τ) := by
    rw [add_right_comm, ← intervalIntegral.integral_add hLt_0t h_f_0t,
      intervalIntegral.integral_congr_ae hae_0t, intervalIntegral.integral_congr_ae hae_tw,
      intervalIntegral.integral_add_adjacent_intervals
        ((hLt_0t.add h_f_0t).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_0t))
        (hLt_tw.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_tw))]
  have hsum_d :
      (∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t), Lt (S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)))) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (G.tau i < t)), Lt (S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)))) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t), S.realOperator (t - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j < t) (d i))) =
      ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i) := by
    rw [add_right_comm, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i hi ↦ h_kernel_lt (Finset.mem_filter.mp hi).2 (d i),
      Finset.sum_congr rfl fun i hi ↦ h_kernel_ge (Finset.mem_filter.mp hi).2 (d i),
      Finset.sum_filter_add_sum_filter_not]
  change Lt ((∫ τ in (0 : ℝ)..G.omega, K_int τ) + _) + _ + _ = _
  rw [map_add, hLt_int, map_sum, ← hadj,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ G.tau i < t), ← hint_f, ← hsum_d]
  abel

private lemma greenFormula_zero_eq [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (Rinv : X →L[ℝ] X) (hSB : CommutesSemigroupImpulse G S B)
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 G.omega)) :
    (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv 0 τ (f τ)) +
      ∑ i : Fin G.numImpulses, greenKernel G S B Rinv 0 (G.tau i) (d i) =
    Rinv ((∫ τ in (0 : ℝ)..G.omega,
        S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (f τ))) +
      ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))) := by
  have hfilt0 : (Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < 0)) = ∅ := by
    ext i; simp [not_lt_of_ge (G.tau_pos i).le]
  simpa only [impulseProd_eq_id_of_forall_not G B fun i ↦ not_lt_of_ge (G.tau_pos i).le,
    hfilt0, S.realOperator_zero, id_apply, intervalIntegral.integral_same, Finset.sum_empty,
    add_zero] using
      (greenKernel_expansion_identity G S B d Rinv hSB hf ⟨le_rfl, G.omega_pos.le⟩).symm

/-- **Lemma 2.3 (Green's kernel identity)**: Under `(A1)–(A4)`, a mild solution
`y` on `[0, ω]` of the nonhomogeneous linear impulsive problem satisfies `y(ω) = ρ(y(0))` if and
only if it is given by Green's formula
`y(t) = ∫_0^ω H(t, τ) f(τ) dτ + ∑_{i=1}^m H(t, τ_i) d_i` for all `t ∈ [0, ω]`. -/
theorem mildSolution_linear_eq_green [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hSB : CommutesSemigroupImpulse G S B)
    (hRinv_l : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ X)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 G.omega))
    {y : ℝ → X} (hy : IsLinearImpulsiveMildSolOn G S B d f y) :
    y G.omega = ρ (y 0) ↔ ∀ t ∈ Icc 0 G.omega,
        y t = (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (f τ)) +
          ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i) := by
  have hy_w_eq := mildSolOn_omega_eq G S B d hy; rw [isLinearImpulsiveMildSolOn_iff] at hy
  let K_rhs : X := (∫ τ in (0 : ℝ)..G.omega,
      S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (f τ))) +
    ∑ i : Fin G.numImpulses,
      S.realOperator (G.omega - G.tau i) (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))
  constructor
  · intro hend t ht
    have hmon : monodromyOp G S B ρ (y 0) = K_rhs := by
      rw [monodromyOp_def]; simp only [sub_apply, comp_apply]
      change ρ (y 0) - S.realOperator G.omega (impulseProd G B (fun _ ↦ True) (y 0)) = _
      rw [← hend, hy_w_eq, add_assoc, add_sub_cancel_left]
    have hy0_eq : y 0 = Rinv K_rhs := by rw [← hmon, ← comp_apply, hRinv_l, id_apply]
    rw [hy t ht, hy0_eq]; exact greenKernel_expansion_identity G S B d Rinv hSB hf ht
  · intro hgreen
    have hmon : monodromyOp G S B ρ (y 0) = K_rhs := by
      rw [(hgreen 0 ⟨le_rfl, G.omega_pos.le⟩).trans (greenFormula_zero_eq G S B d Rinv hSB hf)]
      exact DFunLike.congr_fun hRinv_r K_rhs
    rw [monodromyOp_def] at hmon; simp only [sub_apply, comp_apply] at hmon
    change ρ (y 0) - S.realOperator G.omega (impulseProd G B (fun _ ↦ True) (y 0)) = _ at hmon
    rw [sub_eq_iff_eq_add] at hmon; rw [hy_w_eq, add_assoc]
    change S.realOperator G.omega (impulseProd G B (fun _ ↦ True) (y 0)) + K_rhs = ρ (y 0)
    rw [hmon, add_comm]

/-- **Lemma 2.3 (existence and uniqueness)**: Under `(A1)–(A4)`, for any
$(\omega, \rho)$-periodic forcing `f` that is continuous on `[0, ω]`, there exists a unique
`y ∈ \Phi_{\omega, \rho}` satisfying the full half-line nonhomogeneous linear impulsive mild
equation on `[0, ∞)`, given on `[0, ω]` by Green's formula
`y(t) = ∫_0^ω H(t, τ) f(τ) dτ + ∑_{i=1}^m H(t, τ_i) d_i`. -/
theorem existsUnique_omegaRhoPeriodic_linear [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ)
    (hRinv_l : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ X)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 G.omega))
    (hf_per : IsOmegaRhoPeriodic G.omega ρ f) :
    ∃ y : ℝ → X, (y ∈ PhiOmegaRho G ρ ∧ IsLinearImpulsiveMildSol G S B d ρ f y ∧
        ∀ t ∈ Icc 0 G.omega, y t = (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (f τ)) +
            ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i)) ∧
      ∀ y' : ℝ → X, y' ∈ PhiOmegaRho G ρ → IsLinearImpulsiveMildSol G S B d ρ f y' →
        ∀ t : ℝ, 0 ≤ t → y' t = y t := by
  let y₀ : ℝ → X := fun t ↦ (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (f τ)) +
    ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i)
  have hy₀_mild : IsLinearImpulsiveMildSolOn G S B d f y₀ := by
    rw [isLinearImpulsiveMildSolOn_iff]; intro t ht
    dsimp only [y₀]; rw [greenFormula_zero_eq G S B d Rinv hSB hf]
    exact (greenKernel_expansion_identity G S B d Rinv hSB hf ht).symm
  obtain ⟨z₀, hz₀⟩ := piecewiseContOn_of_mildSolOn G S B d hf hy₀_mild
  have hz₀_end : z₀ G.omega = ρ (z₀ 0) := by
    rw [← hz₀ G.omega ⟨G.omega_pos.le, le_rfl⟩, ← hz₀ 0 ⟨le_rfl, G.omega_pos.le⟩,
      (mildSolution_linear_eq_green G S B d ρ Rinv hSB hRinv_l hRinv_r hf hy₀_mild).mpr
        fun _ _ ↦ rfl]
  let y : ℝ → X := periodicExtend G ρ z₀
  have hy_icc : ∀ t ∈ Icc 0 G.omega, y t = y₀ t := fun t ht ↦ by
    dsimp only [y]; rw [periodicExtend_of_mem_Icc G ρ z₀ ht, ← hz₀ t ht]
  have hy_phi : y ∈ PhiOmegaRho G ρ := periodicExtend_mem_phiOmegaRho G ρ z₀ hz₀_end
  have hy_on : IsLinearImpulsiveMildSolOn G S B d f y :=
    (isLinearImpulsiveMildSolOn_iff G S B d f y).mpr fun t ht ↦ by
      rw [hy_icc t ht, hy_icc 0 ⟨le_rfl, G.omega_pos.le⟩]
      exact (isLinearImpulsiveMildSolOn_iff G S B d f y₀).mp hy₀_mild t ht
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 G.omega)) :=
    hf.aestronglyMeasurable measurableSet_Icc
  have hf_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖f τ‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact ⟨K, ae_restrict_of_forall_mem measurableSet_Icc hK⟩
  have hy_sol : IsLinearImpulsiveMildSol G S B d ρ f y :=
    isLinearImpulsiveMildSol_of_mildSolOn G S B d ρ hSB hSρ hBρ hf_per hf_meas hf_bdd hy_phi.2
      hy_on
  refine ⟨y, ⟨hy_phi, hy_sol, hy_icc⟩, fun y' hy'_phi hy'_sol t ht ↦ ?_⟩
  have hy'_mild := isLinearImpulsiveMildSolOn_of_mildSol G S B d ρ hy'_sol
  have hy'_icc : ∀ s ∈ Icc 0 G.omega, y' s = y s := fun s hs ↦ by
    rw [(mildSolution_linear_eq_green G S B d ρ Rinv hSB hRinv_l hRinv_r hf hy'_mild).mp
      (by simpa [zero_add] using hy'_phi.2 0 le_rfl) s hs, hy_icc s hs]
  have hpow_eq : ∀ (n : ℕ) (s : ℝ), s ∈ Icc 0 G.omega →
      y' (s + (n : ℝ) * G.omega) = y (s + (n : ℝ) * G.omega) := by
    intro n; induction n with
    | zero => intro s hs; simpa using hy'_icc s hs
    | succ n ih =>
      intro s hs
      have hnn : 0 ≤ s + (n : ℝ) * G.omega :=
        add_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg n) G.omega_pos.le)
      rw [show s + ((n + 1 : ℕ) : ℝ) * G.omega = (s + (n : ℝ) * G.omega) + G.omega by
            push_cast; ring,
        hy'_phi.2 _ hnn, hy_phi.2 _ hnn, ih s hs]
  set n : ℕ := Nat.floor (t / G.omega)
  simpa [n] using hpow_eq n _
    ⟨sub_nonneg.mpr ((le_div_iff₀ G.omega_pos).mp (Nat.floor_le (div_nonneg ht G.omega_pos.le))),
      by have := (div_lt_iff₀ G.omega_pos).mp (Nat.lt_floor_add_one (t / G.omega)); linarith⟩

/-! ### 3. Lemma 2.4: Simplified Green's Kernel under Commutativity -/

private lemma inv_commute_of_commute {R Rinv C : X →L[ℝ] X}
    (hRC : R.comp C = C.comp R) (hRinv_l : Rinv.comp R = ContinuousLinearMap.id ℝ X)
    (hRinv_r : R.comp Rinv = ContinuousLinearMap.id ℝ X) : Rinv.comp C = C.comp Rinv := by
  calc Rinv.comp C = Rinv.comp (C.comp (R.comp Rinv)) := by rw [hRinv_r, comp_id]
    _ = ((Rinv.comp R).comp C).comp Rinv := by
        rw [← comp_assoc C R Rinv, ← hRC, ← comp_assoc, ← comp_assoc]
    _ = C.comp Rinv := by rw [hRinv_l, id_comp]

private lemma commute_impulseProd_impulseProd (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) (P Q : Fin G.numImpulses → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hBB : ∀ i j : Fin G.numImpulses, (B i).comp (B j) = (B j).comp (B i)) :
    (impulseProd G B P).comp (impulseProd G B Q) = (impulseProd G B Q).comp (impulseProd G B P) :=
  commute_impulseProd G B Q fun j ↦ (commute_impulseProd G B P fun i ↦ by
    ext x; exact DFunLike.congr_fun
      (congrArg (ContinuousLinearMap.restrictScalars ℝ) (hBB j i)) x).symm

/-- **Lemma 2.4** (lines 309–363): Under `(A1)–(A4)`, if `R_ω⁻¹` commutes with `T(t)` for all
`t ≥ 0` and the impulse operators `B_i` pairwise commute, then for all `t ∈ [0, ω]` and
`τ ∈ [0, ω)`, `greenKernel G S B Rinv t τ = greenKernelComm G S B ρ Rinv t τ`. -/
theorem greenKernel_eq_greenKernelComm (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ)
    (hRinv_l : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ X)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    (hRinvS : ∀ t : ℝ, 0 ≤ t → Rinv.comp (S.realOperator t) = (S.realOperator t).comp Rinv)
    (hBB : ∀ i j : Fin G.numImpulses, (B i).comp (B j) = (B j).comp (B i))
    {t τ : ℝ} (ht : t ∈ Icc 0 G.omega) (hτ : τ ∈ Ico 0 G.omega) :
    greenKernel G S B Rinv t τ = greenKernelComm G S B ρ Rinv t τ := by
  set rhoR : X →L[ℝ] X := ρ.toContinuousLinearMap.restrictScalars ℝ
  set U : X →L[ℝ] X := (S.realOperator G.omega).comp (impulseProd G B (fun _ ↦ True))
  have hrhoU : rhoR.comp U = U.comp rhoR := by
    dsimp only [U]; rw [← comp_assoc, hSρ G.omega G.omega_pos.le, comp_assoc,
      commute_impulseProd G B (fun _ ↦ True) hBρ, ← comp_assoc]
  have hmon_def : monodromyOp G S B ρ = rhoR - U := monodromyOp_def G S B ρ
  have hmon_B : ∀ i : Fin G.numImpulses,
      (monodromyOp G S B ρ).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (monodromyOp G S B ρ) := fun i ↦ by
    rw [hmon_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hBρ i]
    dsimp only [U]; rw [comp_assoc, (commute_impulseProd G B (fun _ ↦ True) fun j ↦ by
          ext x; exact DFunLike.congr_fun
            (congrArg (ContinuousLinearMap.restrictScalars ℝ) (hBB i j)) x).symm,
      ← comp_assoc, hSB G.omega G.omega_pos.le i, comp_assoc]
  have hRinv_prod : ∀ (P : Fin G.numImpulses → Prop) [DecidablePred P],
      Rinv.comp (impulseProd G B P) = (impulseProd G B P).comp Rinv := fun P _ ↦
    commute_impulseProd G B P fun i ↦ inv_commute_of_commute (hmon_B i) hRinv_l hRinv_r
  have hRinv_rho : Rinv.comp rhoR = rhoR.comp Rinv := inv_commute_of_commute
    (by rw [hmon_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hrhoU])
    hRinv_l hRinv_r
  rw [greenKernel_def, greenKernelComm_def]
  by_cases hτt : τ < t
  · simp only [hτt, ↓reduceIte]; have hwt_nn : 0 ≤ G.omega - t := sub_nonneg.mpr ht.2
    have hp_all : (impulseProd G B (fun i ↦ G.tau i < t)).comp
        (impulseProd G B (fun i ↦ t ≤ G.tau i)) = impulseProd G B (fun _ ↦ True) := by
      rw [commute_impulseProd_impulseProd G B _ _ hBB,
        ← impulseProd_congr G B (P := fun i ↦ 0 < G.tau i ∧ G.tau i < t)
          (Q := fun i ↦ G.tau i < t) (fun i ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨G.tau_pos i, h⟩⟩),
        ← impulseProd_congr G B (P := fun i ↦ t ≤ G.tau i ∧ G.tau i < G.omega)
          (Q := fun i ↦ t ≤ G.tau i) (fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩),
        ← impulseProd_congr G B (P := fun i ↦ 0 < G.tau i ∧ G.tau i < G.omega)
          (Q := fun _ ↦ True) (fun i ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨G.tau_pos i, G.tau_lt_omega i⟩⟩)]
      exact impulseProd_split_at_tau G B ht.1 ht.2 (fun _ i ↦ (G.tau_pos i).ne')
    have hterm : (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
        (Rinv.comp ((S.realOperator (G.omega - t)).comp
          (impulseProd G B (fun i ↦ t ≤ G.tau i))))) = Rinv.comp U := by
      calc _ = ((S.realOperator t).comp (impulseProd G B (fun i ↦ G.tau i < t))).comp
              ((Rinv.comp (S.realOperator (G.omega - t))).comp
                (impulseProd G B (fun i ↦ t ≤ G.tau i))) := by simp only [comp_assoc]
        _ = (impulseProd G B (fun i ↦ G.tau i < t)).comp
              (((S.realOperator t).comp (S.realOperator (G.omega - t))).comp
                (Rinv.comp (impulseProd G B (fun i ↦ t ≤ G.tau i)))) := by
            rw [commute_impulseProd G B _ (hSB t ht.1), hRinvS (G.omega - t) hwt_nn]
            simp only [comp_assoc]
        _ = ((impulseProd G B (fun i ↦ G.tau i < t)).comp (S.realOperator G.omega)).comp
              ((impulseProd G B (fun i ↦ t ≤ G.tau i)).comp Rinv) := by
            rw [← S.realOperator_add t (G.omega - t) ht.1 hwt_nn, add_sub_cancel, hRinv_prod]
            simp only [comp_assoc]
        _ = U.comp Rinv := by
            rw [(commute_impulseProd G B (fun i ↦ G.tau i < t) (hSB G.omega G.omega_pos.le)).symm,
              comp_assoc, ← comp_assoc (impulseProd G B _), hp_all]; rfl
        _ = Rinv.comp U := (inv_commute_of_commute (by
            rw [hmon_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hrhoU])
            hRinv_l hRinv_r).symm
    rw [show (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
        (Rinv.comp ((S.realOperator (G.omega - t)).comp
          (impulseProd G B (fun i ↦ t ≤ G.tau i))))) + ContinuousLinearMap.id ℝ X =
        rhoR.comp Rinv by
      rw [hterm, ← hRinv_l, ← ContinuousLinearMap.comp_add, hmon_def, add_sub_cancel, hRinv_rho],
      comp_assoc]
  · simp only [hτt, ↓reduceIte]; have hwτ_nn : 0 ≤ G.omega - τ := sub_nonneg.mpr hτ.2.le
    calc _ = (S.realOperator t).comp (((impulseProd G B (fun i ↦ G.tau i < t)).comp
              (S.realOperator (G.omega - τ))).comp
              (Rinv.comp (impulseProd G B (fun i ↦ τ < G.tau i)))) := by
            simp only [comp_assoc]; rw [← comp_assoc Rinv, hRinvS (G.omega - τ) hwτ_nn]
            simp only [comp_assoc]
      _ = ((S.realOperator t).comp (S.realOperator (G.omega - τ))).comp
            ((impulseProd G B (fun i ↦ G.tau i < t)).comp
              ((impulseProd G B (fun i ↦ τ < G.tau i)).comp Rinv)) := by
            rw [← commute_impulseProd G B _ (hSB (G.omega - τ) hwτ_nn), hRinv_prod]
            simp only [comp_assoc]
      _ = (S.realOperator (t + G.omega - τ)).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
              ((impulseProd G B (fun i ↦ τ < G.tau i)).comp Rinv)) := by
            rw [← S.realOperator_add t (G.omega - τ) ht.1 hwτ_nn,
              show t + (G.omega - τ) = t + G.omega - τ by ring]

/-- **Lemma 2.4 (full solution representation)** (lines 309–363): Under `(A1)–(A4)`, if
`R_ω⁻¹` commutes with `T(t)` for all `t ≥ 0` and the impulse operators `B_i` pairwise commute, then
for any $(\omega, \rho)$-periodic forcing `f` continuous on `[0, ω]`, there exists a unique
`y ∈ \Phi_{\omega, \rho}` satisfying the full half-line nonhomogeneous linear impulsive mild
equation on `[0, ∞)`, given on `[0, ω]` by the simplified Green's formula with `greenKernelComm`. -/
theorem existsUnique_omegaRhoPeriodic_linear_comm [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ)
    (hRinv_l : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ X)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    (hRinvS : ∀ t : ℝ, 0 ≤ t → Rinv.comp (S.realOperator t) = (S.realOperator t).comp Rinv)
    (hBB : ∀ i j : Fin G.numImpulses, (B i).comp (B j) = (B j).comp (B i))
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 G.omega))
    (hf_per : IsOmegaRhoPeriodic G.omega ρ f) :
    ∃ y : ℝ → X, (y ∈ PhiOmegaRho G ρ ∧ IsLinearImpulsiveMildSol G S B d ρ f y ∧
        ∀ t ∈ Icc 0 G.omega,
          y t = (∫ τ in (0 : ℝ)..G.omega, greenKernelComm G S B ρ Rinv t τ (f τ)) +
            ∑ i : Fin G.numImpulses, greenKernelComm G S B ρ Rinv t (G.tau i) (d i)) ∧
      ∀ y' : ℝ → X, y' ∈ PhiOmegaRho G ρ → IsLinearImpulsiveMildSol G S B d ρ f y' →
        ∀ t : ℝ, 0 ≤ t → y' t = y t := by
  obtain ⟨y, ⟨hy_phi, hy_sol, hy_green⟩, hy_uniq⟩ :=
    existsUnique_omegaRhoPeriodic_linear G S B d ρ Rinv hSB hSρ hBρ hRinv_l hRinv_r hf hf_per
  refine ⟨y, ⟨hy_phi, hy_sol, fun t ht ↦ ?_⟩, hy_uniq⟩
  rw [hy_green t ht]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton G.omega)] with τ hne hτ
    rw [uIoc_of_le G.omega_pos.le] at hτ
    exact DFunLike.congr_fun
      (greenKernel_eq_greenKernelComm G S B ρ Rinv hSB hSρ hBρ hRinv_l hRinv_r hRinvS hBB ht
        ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hne⟩)
      (f τ)
  · refine Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun
      (greenKernel_eq_greenKernelComm G S B ρ Rinv hSB hSρ hBρ hRinv_l hRinv_r hRinvS hBB ht
        ⟨(G.tau_pos i).le, G.tau_lt_omega i⟩)
      (d i)

end Papers.arxiv_2203_05110

end
