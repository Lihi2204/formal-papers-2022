module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_03701.JumpMeasure

public import PaperLib.Probability.MarkovProcess.RateEvolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Probability.Process.Progressive

/-!
# Poisson-Uniformized Jump Chains and Peano–Baker Transition Evolution

This module constructs ordered jump-simplex measures, piecewise-constant càdlàg jump paths, and
the uniformized Dyson/Peano–Baker series agreeing with `Matrix.markovEvolution` for time-varying
feedback Markov generators
(Section 2 of Yurii Averboukh, *Zero-sum continuous-time Markov games with one-side stopping*,
`arXiv:2208.03701`, `th39_markov_stopping_e.tex`).
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

public section

namespace Papers.arxiv_2208_03701

/-! ### 2. Uniformized Jump-History Probability Law for Feedback Strategies -/

section UniformizedPathLaw

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The ordered $n$-jump simplex $\{t_0 < \tau_0 < \cdots < \tau_{n-1} < T\}$ in $\mathbb{R}^n$. -/
@[expose] def jumpSimplex (t₀ T : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {τ | (∀ m : Fin n, t₀ < τ m ∧ τ m < T) ∧ StrictMono τ}

lemma jumpSimplex_def (t₀ T : ℝ) (n : ℕ) :
    jumpSimplex t₀ T n = {τ | (∀ m : Fin n, t₀ < τ m ∧ τ m < T) ∧ StrictMono τ} := rfl

lemma measurableSet_jumpSimplex (t₀ T : ℝ) (n : ℕ) :
    MeasurableSet (jumpSimplex t₀ T n) := by
  have heq : jumpSimplex t₀ T n =
      (⋂ m : Fin n, {τ | t₀ < τ m} ∩ {τ | τ m < T}) ∩
        ⋂ (m₁ : Fin n) (m₂ : Fin n) (_ : m₁ < m₂), {τ | τ m₁ < τ m₂} := by
    ext τ; simp only [jumpSimplex, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ h ↦ h2 h⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun {_ _} h ↦ h2 _ _ h⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun m ↦
    (isOpen_lt continuous_const (continuous_apply m)).measurableSet.inter
      (isOpen_lt (continuous_apply m) continuous_const).measurableSet).inter
    (MeasurableSet.iInter fun m₁ ↦ MeasurableSet.iInter fun m₂ ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_apply m₁) (continuous_apply m₂)).measurableSet)

private lemma volume_jumpSimplex {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) (jumpSimplex t₀ T n) =
      ENNReal.ofReal ((T - t₀) ^ n / (n.factorial : ℝ)) := by
  induction n generalizing t₀ with
  | zero =>
    have huniv : jumpSimplex t₀ T 0 = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) := by
      ext τ; simp [jumpSimplex, StrictMono]
    rw [huniv, MeasureTheory.volume_pi_pi]; simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he_symm (t : ℝ) (τ : Fin n → ℝ) : e.symm (t, τ) = Fin.cons t τ := by
      ext m; obtain rfl | ⟨k, rfl⟩ := m.eq_zero_or_eq_succ <;> simp [e]
    let S_set : Set (ℝ × (Fin n → ℝ)) :=
      {z | z.1 ∈ Set.Ioo t₀ T ∧ z.2 ∈ jumpSimplex z.1 T n}
    have hpre : e.symm ⁻¹' (jumpSimplex t₀ T (n + 1)) = S_set := by
      ext ⟨t, τ⟩; simp only [mem_preimage, jumpSimplex, S_set, mem_ofPred_eq, mem_Ioo]
      refine ⟨fun ⟨hb, hm⟩ ↦ ?_, fun ⟨⟨ht1, ht2⟩, htail_b, htail_m⟩ ↦ ?_⟩
      · rw [he_symm] at hb hm
        refine ⟨by simpa using hb 0, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
        · have h1 := hm (Fin.succ_pos k); have h2 := (hb k.succ).2
          simp only [Fin.cons_zero, Fin.cons_succ] at h1 h2; exact ⟨h1, h2⟩
        · simpa only [Fin.cons_succ] using hm (Fin.succ_lt_succ_iff.mpr hk)
      · rw [he_symm]
        refine ⟨fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩
        · obtain rfl | ⟨k, rfl⟩ := m.eq_zero_or_eq_succ
          · simpa using ⟨ht1, ht2⟩
          · simpa using ⟨ht1.trans (htail_b k).1, (htail_b k).2⟩
        · obtain rfl | ⟨k₁, rfl⟩ := m₁.eq_zero_or_eq_succ
          · obtain rfl | ⟨k₂, rfl⟩ := m₂.eq_zero_or_eq_succ
            · exact (lt_irrefl _ hm).elim
            · simpa using (htail_b k₂).1
          · obtain rfl | ⟨k₂, rfl⟩ := m₂.eq_zero_or_eq_succ
            · exact (not_lt_of_gt (Fin.succ_pos k₁) hm).elim
            · simpa using htail_m (Fin.succ_lt_succ_iff.mp hm)
    have hm_S : MeasurableSet S_set := by
      rw [← hpre]; exact e.symm.measurable (measurableSet_jumpSimplex t₀ T (n + 1))
    rw [← hmp.symm.measure_preimage (measurableSet_jumpSimplex t₀ T (n + 1)).nullMeasurableSet,
      hpre, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hm_S]
    have hsec (t : ℝ) : (volume : Measure (Fin n → ℝ)) (Prod.mk t ⁻¹' S_set) =
        (Set.Ioo t₀ T).indicator (fun r ↦ ENNReal.ofReal ((T - r) ^ n / (n.factorial : ℝ))) t := by
      by_cases ht : t ∈ Set.Ioo t₀ T
      · rw [Set.indicator_of_mem ht]
        have hsub : Prod.mk t ⁻¹' S_set = jumpSimplex t T n := by
          ext τ; simp only [S_set, mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
          exact fun _ ↦ ht
        rw [hsub, ih ht.2.le]
      · rw [Set.indicator_of_notMem ht]
        have hsub : Prod.mk t ⁻¹' S_set = ∅ := by
          ext τ; simp only [S_set, mem_preimage, mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]; exact fun h ↦ absurd h ht
        rw [hsub, measure_empty]
    simp_rw [hsec]; rw [lintegral_indicator measurableSet_Ioo]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo t₀ T)]
        fun r : ℝ ↦ (T - r) ^ n / (n.factorial : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hr.2.le) n) (Nat.cast_nonneg _)
    have hint_poly : IntegrableOn (fun r : ℝ ↦ (T - r) ^ n / (n.factorial : ℝ)) (Set.Ioo t₀ T) :=
      ((by fun_prop : Continuous fun r : ℝ ↦
        (T - r) ^ n / (n.factorial : ℝ)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_poly hnonneg,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀]
    congr 1
    have hantideriv : ∀ r ∈ Set.uIcc 0 (T - t₀),
        HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (r ^ n) r := fun r _ ↦ by
      refine ((hasDerivAt_pow (n + 1) r).div_const ((n : ℝ) + 1)).congr_deriv ?_
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ n) T, sub_self,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hantideriv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      zero_div, sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp

/-- Number of jump instants $\tau_m \le t$ among $n$ ordered jump times, in `Fin (n + 1)`. -/
@[expose] noncomputable def jumpCount {n : ℕ} (τ : Fin n → ℝ) (t : ℝ) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun m : Fin n ↦ τ m ≤ t).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩

lemma jumpCount_def {n : ℕ} (τ : Fin n → ℝ) (t : ℝ) :
    jumpCount τ t = ⟨(Finset.univ.filter fun m : Fin n ↦ τ m ≤ t).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ := rfl

lemma jumpCount_eq_zero_of_lt {n : ℕ} {τ : Fin n → ℝ} {t : ℝ}
    (h : ∀ m : Fin n, t < τ m) : jumpCount τ t = 0 := by
  ext
  simp only [jumpCount, Fin.val_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, forall_true_left]
  exact fun m ↦ not_le.mpr (h m)

lemma isCadlag_piecewiseConst {S : Type*} {t₀ T : ℝ} (i₀ : S) {n : ℕ}
    (τ : Fin n → ℝ) (x : Fin n → S) :
    @IsCadlag (Set.Icc t₀ T) S inferInstance inferInstance ⊥
      (fun t : Set.Icc t₀ T ↦ Fin.cons (α := fun _ ↦ S) i₀ x (jumpCount τ t.1)) := by
  let _ : TopologicalSpace S := ⊥
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · let Fgt : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ t.1 < τ m
    have hev : ∀ᶠ s in 𝓝[>] t, jumpCount τ s.1 = jumpCount τ t.1 := by
      by_cases hne : Fgt.Nonempty
      · let Tgt : Finset ℝ := Fgt.image τ
        have hTne : Tgt.Nonempty := hne.image τ
        obtain ⟨m₀, hm₀F, hm₀τ⟩ := Finset.mem_image.mp (Finset.min'_mem Tgt hTne)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨Tgt.min' hTne - t.1, sub_pos.mpr (hm₀τ ▸ (Finset.mem_filter.mp hm₀F).2),
          fun s hdist hts ↦ ?_⟩
        ext; simp only [jumpCount]; congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hms ↦ ?_, fun hmt ↦ hmt.trans (Subtype.coe_lt_coe.mpr hts).le⟩
        by_contra! htm
        have hmin := Finset.min'_le Tgt (τ m)
          (Finset.mem_image_of_mem τ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, htm⟩))
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hts))] at hdist
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine eventually_nhdsWithin_of_forall fun s hts ↦ ?_
        ext; simp only [jumpCount]; congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun _ ↦ ?_, fun hmt ↦ hmt.trans (Subtype.coe_lt_coe.mpr hts).le⟩
        by_contra! htm
        have hmF : m ∈ Fgt := Finset.mem_filter.mpr ⟨Finset.mem_univ m, htm⟩
        rw [hne] at hmF; exact Finset.notMem_empty m hmF
    exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by simp [hs])
  · let Flt : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ τ m < t.1
    let cL : Fin (n + 1) :=
      ⟨Flt.card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
    refine ⟨Fin.cons (α := fun _ ↦ S) i₀ x cL, ?_⟩
    have hev : ∀ᶠ s in 𝓝[<] t, jumpCount τ s.1 = cL := by
      by_cases hne : Flt.Nonempty
      · let Tlt : Finset ℝ := Flt.image τ
        have hTne : Tlt.Nonempty := hne.image τ
        obtain ⟨m₀, hm₀F, hm₀τ⟩ := Finset.mem_image.mp (Finset.max'_mem Tlt hTne)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨t.1 - Tlt.max' hTne, sub_pos.mpr (hm₀τ ▸ (Finset.mem_filter.mp hm₀F).2),
          fun s hdist hst ↦ ?_⟩
        ext; simp only [jumpCount, cL, Flt]; congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hms ↦ hms.trans_lt (Subtype.coe_lt_coe.mpr hst), fun hmt ↦ ?_⟩
        have hmax := Finset.le_max' Tlt (τ m)
          (Finset.mem_image_of_mem τ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmt⟩))
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hst))] at hdist
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine eventually_nhdsWithin_of_forall fun s hst ↦ ?_
        ext; simp only [jumpCount, cL, hne, Finset.card_empty, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
        intro m hms
        have hmF : m ∈ Flt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hms.trans_lt (Subtype.coe_lt_coe.mpr hst)⟩
        rw [hne] at hmF; exact Finset.notMem_empty m hmF
    exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by simp [hs])

/-- Piecewise-constant càdlàg path on $[t_0, T]$ starting at $i_0$ and jumping through $x$
at $\tau$. -/
@[expose] noncomputable def piecewiseConstPath {S : Type*} {t₀ T : ℝ} (i₀ : S) {n : ℕ}
    (τ : Fin n → ℝ) (x : Fin n → S) : CadlagPath S T t₀ where
  toFun t := Fin.cons (α := fun _ ↦ S) i₀ x (jumpCount τ t.1)
  cadlag := isCadlag_piecewiseConst i₀ τ x

lemma piecewiseConstPath_apply {S : Type*} {t₀ T : ℝ} (i₀ : S) {n : ℕ}
    (τ : Fin n → ℝ) (x : Fin n → S) (t : Set.Icc t₀ T) :
    piecewiseConstPath i₀ τ x t = Fin.cons (α := fun _ ↦ S) i₀ x (jumpCount τ t.1) := rfl

lemma measurable_piecewiseConstPath {S : Type*} [Fintype S]
    {t₀ T : ℝ} (i₀ : S) {n : ℕ} (x : Fin n → S) :
    Measurable (fun τ : Fin n → ℝ ↦ piecewiseConstPath (t₀ := t₀) (T := T) i₀ τ x) := by
  rw [show (CadlagPath.instMeasurableSpace : MeasurableSpace (CadlagPath S T t₀)) =
    ⨆ t : Set.Icc t₀ T, MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω t) ⊤ from
    borel_eq_cylindrical_top]
  refine measurable_iff_comap_le.mpr ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine (@measurable_iff_comap_le (Fin n → ℝ) S inferInstance ⊤
    (fun τ ↦ piecewiseConstPath i₀ τ x t)).mp ?_
  have hjc_val : Measurable (fun τ : Fin n → ℝ ↦ (jumpCount τ t.1).1) := by
    have heq : (fun τ : Fin n → ℝ ↦ (jumpCount τ t.1).1) =
        fun τ : Fin n → ℝ ↦ ∑ m : Fin n, if τ m ≤ t.1 then (1 : ℕ) else 0 := by
      ext τ; simp [jumpCount, Finset.sum_boole]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun m _ ↦
      measurable_const.ite (isClosed_le (continuous_apply m) continuous_const).measurableSet
        measurable_const
  intro A _
  let B : Set ℕ :=
    {k : ℕ | ∃ hk : k < n + 1, Fin.cons (α := fun _ ↦ S) i₀ x ⟨k, hk⟩ ∈ A}
  have hpre : (fun τ ↦ piecewiseConstPath i₀ τ x t) ⁻¹' A =
      (fun τ ↦ (jumpCount τ t.1).1) ⁻¹' B := by
    ext τ; simp only [B, mem_preimage, piecewiseConstPath_apply, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(jumpCount τ t.1).2, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hpre]
  exact hjc_val (((Set.finite_lt_nat (n + 1)).subset fun k (hk : k ∈ B) ↦ hk.1).measurableSet)

private lemma stochastic_le_one {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) (i j : S) : M i j ≤ 1 :=
  (Finset.single_le_sum (fun l _ ↦ hM.1 i l) (Finset.mem_univ j)).trans_eq (hM.2 i)

/-- Left-to-right ordered matrix product $M_0 M_1 \cdots M_{n-1}$ on `Matrix S S ℝ`. -/
def matProd {S : Type*} [Fintype S] [DecidableEq S] :
    ∀ {n : ℕ}, (Fin n → Matrix S S ℝ) → Matrix S S ℝ
  | 0, _ => 1
  | n + 1, M => matProd (fun m : Fin n ↦ M m.castSucc) * M (Fin.last n)

/-- Transition probability weight $\prod_{m < n} P(\tau_m)_{x_{m-1}, x_m}$ along a jump skeleton. -/
@[expose] def chainWeight {S : Type*} (P : ℝ → Matrix S S ℝ) (i₀ : S) {n : ℕ}
    (τ : Fin n → ℝ) (x : Fin n → S) : ℝ :=
  ∏ m : Fin n, P (τ m) (Fin.cons (α := fun _ ↦ S) i₀ x m.castSucc) (x m)

lemma chainWeight_def {S : Type*} (P : ℝ → Matrix S S ℝ) (i₀ : S) {n : ℕ}
    (τ : Fin n → ℝ) (x : Fin n → S) :
    chainWeight P i₀ τ x =
      ∏ m : Fin n, P (τ m) (Fin.cons (α := fun _ ↦ S) i₀ x m.castSucc) (x m) := rfl

lemma chainWeight_nonneg {S : Type*} [Fintype S] {P : ℝ → Matrix S S ℝ}
    (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t)) (i₀ : S) {n : ℕ}
    (τ : Fin n → ℝ) (x : Fin n → S) : 0 ≤ chainWeight P i₀ τ x :=
  Finset.prod_nonneg fun m _ ↦ (hP (τ m)).nonneg _ _

private def snocEquiv {α : Type*} {n : ℕ} : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.2 p.1
  invFun y := (y (Fin.last n), fun m : Fin n ↦ y m.castSucc)
  left_inv p := by ext <;> simp
  right_inv y := by ext m; refine Fin.lastCases ?_ ?_ m <;> simp

private lemma chainWeight_snoc {S : Type*} (P : ℝ → Matrix S S ℝ) (i₀ : S) {n : ℕ}
    (τ : Fin (n + 1) → ℝ) (j : S) (x' : Fin n → S) :
    chainWeight P i₀ τ (Fin.snoc (α := fun _ ↦ S) x' j) =
      chainWeight P i₀ (fun m : Fin n ↦ τ m.castSucc) x' *
        P (τ (Fin.last n)) (Fin.cons (α := fun _ ↦ S) i₀ x' (Fin.last n)) j := by
  have hcons (k : Fin (n + 1)) :
      Fin.cons (α := fun _ ↦ S) i₀ (Fin.snoc (α := fun _ ↦ S) x' j) k.castSucc =
        Fin.cons (α := fun _ ↦ S) i₀ x' k := by
    refine Fin.cases rfl (fun m ↦ ?_) k
    change Fin.cons (α := fun _ ↦ S) i₀ (Fin.snoc (α := fun _ ↦ S) x' j) m.castSucc.succ =
      Fin.cons (α := fun _ ↦ S) i₀ x' m.succ
    simp [Fin.snoc_castSucc]
  unfold chainWeight
  rw [Fin.prod_univ_castSucc
    (fun m : Fin (n + 1) ↦
      P (τ m) (Fin.cons (α := fun _ ↦ S) i₀ (Fin.snoc (α := fun _ ↦ S) x' j) m.castSucc)
        (Fin.snoc (α := fun _ ↦ S) x' j m))]
  simp [hcons, Fin.snoc_castSucc, Fin.snoc_last]

private lemma sum_chainWeight_eq_one {S : Type*} [Fintype S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (i₀ : S) {n : ℕ} (τ : Fin n → ℝ) :
    ∑ x : Fin n → S, chainWeight P i₀ τ x = 1 := by
  induction n with
  | zero => simp [chainWeight]
  | succ n ih =>
    rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
    have hsum_eq :
        ∑ j : S, ∑ x' : Fin n → S, chainWeight P i₀ τ (snocEquiv (j, x')) =
        ∑ j : S, ∑ x' : Fin n → S,
          chainWeight P i₀ (fun m : Fin n ↦ τ m.castSucc) x' *
            P (τ (Fin.last n)) (Fin.cons (α := fun _ ↦ S) i₀ x' (Fin.last n)) j :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x' _ ↦
        chainWeight_snoc P i₀ τ j x'
    rw [hsum_eq, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hP (τ (Fin.last n))).row_sum, mul_one]
    exact ih _

lemma matProd_apply_eq_sum_chainWeight {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℝ → Matrix S S ℝ) (i j : S) {n : ℕ} (τ : Fin n → ℝ) :
    matProd (fun m : Fin n ↦ P (τ m)) i j =
      ∑ x : Fin n → S,
        if Fin.cons (α := fun _ ↦ S) i x (Fin.last n) = j then chainWeight P i τ x else 0 := by
  induction n generalizing j with
  | zero => simp [matProd, chainWeight, Matrix.one_apply]
  | succ n ih =>
    simp only [matProd, Matrix.mul_apply]
    rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
    have hsum_eq :
        ∑ j' : S, ∑ x' : Fin n → S,
          (if Fin.cons (α := fun _ ↦ S) i (snocEquiv (j', x')) (Fin.last (n + 1)) = j then
            chainWeight P i τ (snocEquiv (j', x')) else 0) =
        ∑ j' : S, ∑ x' : Fin n → S,
          if j' = j then
            chainWeight P i (fun m : Fin n ↦ τ m.castSucc) x' *
              P (τ (Fin.last n)) (Fin.cons (α := fun _ ↦ S) i x' (Fin.last n)) j'
          else 0 := by
      refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      have hval : Fin.cons (α := fun _ ↦ S) i (snocEquiv (j', x')) (Fin.last (n + 1)) = j' := by
        rw [← Fin.succ_last, Fin.cons_succ]; simp [snocEquiv]
      rw [hval]; split_ifs
      · exact chainWeight_snoc P i τ j' x'
      · rfl
    rw [hsum_eq]
    conv_rhs => rw [Finset.sum_comm]; simp
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hite (k : S) :
        (if Fin.cons (α := fun _ ↦ S) i x' (Fin.last n) = k then
          chainWeight P i (fun m : Fin n ↦ τ m.castSucc) x' else 0) * P (τ (Fin.last n)) k j =
        if Fin.cons (α := fun _ ↦ S) i x' (Fin.last n) = k then
          chainWeight P i (fun m : Fin n ↦ τ m.castSucc) x' * P (τ (Fin.last n)) k j else 0 := by
      split_ifs <;> ring
    simp_rw [hite]; simp

private lemma sum_matProd_row_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    {n : ℕ} (τ : Fin n → ℝ) (i : S) :
    ∑ j : S, matProd (fun m : Fin n ↦ P (τ m)) i j = 1 := by
  simp only [matProd_apply_eq_sum_chainWeight]
  rw [Finset.sum_comm]; simp [sum_chainWeight_eq_one hP i τ]

/-- Sub-probability law on $D([t_0, T], S)$ of the uniformized chain conditioned on $n$ Poisson
jumps. -/
noncomputable def jumpCountMeasure {S : Type*} [Fintype S]
    (P : ℝ → Matrix S S ℝ) (Λ t₀ T : ℝ) (i₀ : S) (n : ℕ) :
    Measure (CadlagPath S T t₀) :=
  Measure.sum fun x : Fin n → S ↦
    ((volume.restrict (jumpSimplex t₀ T n)).withDensity
      (fun τ ↦ ENNReal.ofReal
        (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x))).map
      (fun τ ↦ piecewiseConstPath (t₀ := t₀) (T := T) i₀ τ x)

lemma jumpCountMeasure_apply {S : Type*} [Fintype S]
    (P : ℝ → Matrix S S ℝ) {Λ t₀ T : ℝ} (i₀ : S) (n : ℕ) {A : Set (CadlagPath S T t₀)}
    (hA : MeasurableSet A) :
    jumpCountMeasure P Λ t₀ T i₀ n A =
      ∑ x : Fin n → S,
        ∫⁻ τ in jumpSimplex t₀ T n ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' A,
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x) := by
  let _ : Nonempty S := ⟨i₀⟩
  dsimp only [jumpCountMeasure]
  rw [Measure.sum_apply _ hA, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.map_apply (measurable_piecewiseConstPath i₀ x) hA,
    withDensity_apply _ ((measurable_piecewiseConstPath i₀ x) hA),
    Measure.restrict_restrict ((measurable_piecewiseConstPath i₀ x) hA), Set.inter_comm]

/-- Sum of `lintegral`s over a `Finset` equals the `lintegral` of the sum. -/
lemma sum_lintegral_eq {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ = ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← lintegral_add_left (hf a (Finset.mem_insert_self a s))]
    congr 1; ext x; rw [Finset.sum_insert ha]

lemma jumpCountMeasure_univ {S : Type*} [Fintype S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ T : ℝ} (hΛ : 0 ≤ Λ) (ht₀ : t₀ ≤ T) (i₀ : S) (n : ℕ) :
    jumpCountMeasure P Λ t₀ T i₀ n Set.univ =
      ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * ((Λ * (T - t₀)) ^ n / (n.factorial : ℝ))) := by
  rw [jumpCountMeasure_apply P i₀ n MeasurableSet.univ]
  simp only [Set.preimage_univ, Set.inter_univ]
  rw [sum_lintegral_eq]
  · have hsum_fn : (fun τ : Fin n → ℝ ↦ ∑ x : Fin n → S,
        ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x)) =
        fun _ ↦ ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n) := by
      ext τ
      have hnn (x : Fin n → S) :
          0 ≤ Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ n)) (chainWeight_nonneg hP i₀ τ x)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), ← Finset.mul_sum,
        sum_chainWeight_eq_one hP i₀ τ, mul_one]
    rw [hsum_fn, lintegral_const, Measure.restrict_apply_univ, volume_jumpSimplex ht₀ n,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ n))]
    congr 1; rw [mul_pow]; ring
  · intro x _
    exact Measurable.ennreal_ofReal (measurable_const.mul
      (Finset.measurable_prod Finset.univ fun m _ ↦
        (hP_meas _ _).comp (measurable_pi_apply m)))

/-- Time-dependent Markov generator $A(t)_{i, j} = Q_{i, j}(t, u(t, i), v(t, i))$ clamped to
$[0, T]$. -/
@[expose] noncomputable def feedbackGenerator {S U V : Type*}
    (Q : ℝ → U → V → Matrix S S ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V)
    (t : ℝ) : Matrix S S ℝ :=
  fun i j ↦ Q (clampToHorizon 0 T hT t).1
    (u (clampToHorizon 0 T hT t) i) (v (clampToHorizon 0 T hT t) i) i j

lemma feedbackGenerator_def {S U V : Type*}
    (Q : ℝ → U → V → Matrix S S ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V)
    (t : ℝ) (i j : S) :
    feedbackGenerator Q hT u v t i j = Q (clampToHorizon 0 T hT t).1
      (u (clampToHorizon 0 T hT t) i) (v (clampToHorizon 0 T hT t) i) i j := rfl

/-- Dominating Poisson uniformization rate $\Lambda = |S| M_Q + 1 > 0$. -/
noncomputable def uniformizationRate {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) : ℝ :=
  (Fintype.card S : ℝ) * (exists_bound_Q hT hData).choose + 1

lemma uniformizationRate_pos {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    0 < uniformizationRate hT hData := by
  have hMQ0 := (exists_bound_Q hT hData).choose_spec.1
  unfold uniformizationRate; positivity

lemma measurable_feedbackGenerator {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {u : Set.Icc (0 : ℝ) T → S → U} (hu : IsFeedbackStrategy S U T u)
    {v : Set.Icc (0 : ℝ) T → S → V} (hv : IsFeedbackStrategy S V T v) :
    Measurable (feedbackGenerator Q hT u v) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hcont_sub : Continuous (fun q : Set.Icc 0 T × U × V ↦ Q q.1.1 q.2.1 q.2.2 i j) :=
    (hData.continuousOn_Q i j).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ ⟨q.1.2, trivial, trivial⟩
  have hcl : Measurable (clampToHorizon 0 T hT) := (continuous_clampToHorizon 0 T hT).measurable
  exact hcont_sub.measurable.comp (hcl.prodMk (((hu i).comp hcl).prodMk ((hv i).comp hcl)))

private lemma isMarkovGenerator_feedbackGenerator {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [TopologicalSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V) (t : ℝ) :
    (feedbackGenerator Q hT u v t).IsMarkovGenerator := by
  refine Matrix.isMarkovGenerator_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact (hData.isMarkovGenerator (clampToHorizon 0 T hT t).2
      (u (clampToHorizon 0 T hT t) i) (v (clampToHorizon 0 T hT t) i)).offDiag hij
  · exact (hData.isMarkovGenerator (clampToHorizon 0 T hT t).2
      (u (clampToHorizon 0 T hT t) i) (v (clampToHorizon 0 T hT t) i)).row_sum i

private lemma departureRate_feedbackGenerator_le {S U V : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V) (t : ℝ) (i : S) :
    (feedbackGenerator Q hT u v t).departureRate i ≤ uniformizationRate hT hData := by
  have hMQ := (exists_bound_Q hT hData).choose_spec.2
  have hMQ0 := (exists_bound_Q hT hData).choose_spec.1
  let M_Q := (exists_bound_Q hT hData).choose
  rw [Matrix.departureRate_def]
  have hle : ∑ j ∈ Finset.univ.erase i, feedbackGenerator Q hT u v t i j ≤
      ∑ _j ∈ Finset.univ.erase i, M_Q :=
    Finset.sum_le_sum fun j _ ↦
      (le_abs_self _).trans (hMQ (clampToHorizon 0 T hT t).1 (clampToHorizon 0 T hT t).2 _ _ i j)
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i))
  have hmul := mul_le_mul_of_nonneg_right hcard hMQ0
  unfold uniformizationRate; linarith

lemma isLocallyIntegrableGenerator_feedbackGenerator {S U V : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {u : Set.Icc (0 : ℝ) T → S → U} (hu : IsFeedbackStrategy S U T u)
    {v : Set.Icc (0 : ℝ) T → S → V} (hv : IsFeedbackStrategy S V T v) :
    Matrix.IsLocallyIntegrableGenerator (feedbackGenerator Q hT u v) := by
  refine Matrix.isLocallyIntegrableGenerator_of_bounded
    (measurable_feedbackGenerator hT hData hu hv)
    (fun t _ ↦ isMarkovGenerator_feedbackGenerator hT hData u v t)
    (C := (Fintype.card S : ℝ) * uniformizationRate hT hData) (fun t _ ↦ ?_)
  rw [Matrix.totalOffDiagRate_eq_sum_departureRate]
  refine (Finset.sum_le_sum fun i _ ↦ departureRate_feedbackGenerator_le hT hData u v t i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Uniformized stochastic transition kernel $P(t) = I + \Lambda^{-1} A(t)$ at rate $\Lambda$. -/
@[expose] noncomputable def uniformizedP {S U V : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    (Q : ℝ → U → V → Matrix S S ℝ) {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V) (t : ℝ) : Matrix S S ℝ :=
  Matrix.uniformizedChain (feedbackGenerator Q hT u v t) (uniformizationRate hT hData)

lemma uniformizedP_def {S U V : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    (Q : ℝ → U → V → Matrix S S ℝ) {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V) (t : ℝ) :
    uniformizedP Q hT hData u v t =
      Matrix.uniformizedChain (feedbackGenerator Q hT u v t) (uniformizationRate hT hData) := rfl

lemma isStochasticMatrix_uniformizedP {S U V : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V) (t : ℝ) :
    ProbabilityTheory.IsStochasticMatrix (uniformizedP Q hT hData u v t) :=
  Matrix.isStochasticMatrix_uniformizedChain
    (isMarkovGenerator_feedbackGenerator hT hData u v t)
    (uniformizationRate_pos hT hData)
    (departureRate_feedbackGenerator_le hT hData u v t)

lemma measurable_uniformizedP_entry {S U V : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {u : Set.Icc (0 : ℝ) T → S → U} (hu : IsFeedbackStrategy S U T u)
    {v : Set.Icc (0 : ℝ) T → S → V} (hv : IsFeedbackStrategy S V T v) (i j : S) :
    Measurable (fun t ↦ uniformizedP Q hT hData u v t i j) := by
  have hAij : Measurable (fun t ↦ feedbackGenerator Q hT u v t i j) :=
    (measurable_feedbackGenerator hT hData hu hv).eval_matrix
  have heq : (fun t ↦ uniformizedP Q hT hData u v t i j) =
      fun t ↦ (1 : Matrix S S ℝ) i j +
        (1 / uniformizationRate hT hData) * feedbackGenerator Q hT u v t i j := by
    ext t; simp [uniformizedP, Matrix.uniformizedChain_apply]
  rw [heq]; exact measurable_const.add (measurable_const.mul hAij)

private lemma measurable_matProd_entry {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    (n : ℕ) (i j : S) :
    Measurable (fun τ : Fin n → ℝ ↦ matProd (fun m : Fin n ↦ P (τ m)) i j) := by
  induction n generalizing j with
  | zero => simp [matProd]
  | succ n ih =>
    simp only [matProd, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((ih k).comp (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.castSucc)).mul
        ((hP_meas k j).comp (measurable_pi_apply (Fin.last n)))

lemma matProd_entry_nonneg_and_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    {n : ℕ} (τ : Fin n → ℝ) (i j : S) :
    0 ≤ matProd (fun m : Fin n ↦ P (τ m)) i j ∧ matProd (fun m : Fin n ↦ P (τ m)) i j ≤ 1 := by
  rw [matProd_apply_eq_sum_chainWeight]
  refine ⟨Finset.sum_nonneg fun x _ ↦ ?_, ?_⟩
  · split_ifs
    · exact chainWeight_nonneg hP i τ x
    · exact le_rfl
  · refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq (sum_chainWeight_eq_one hP i τ)
    split_ifs
    · exact le_rfl
    · exact chainWeight_nonneg hP i τ x

/-- $n$-fold simplex integral $\int_{\Delta_n(a, b)} P(\tau_0) \cdots P(\tau_{n-1})\,d\tau$. -/
@[expose] noncomputable def simplexMatrixTerm {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℝ → Matrix S S ℝ) (a b : ℝ) (n : ℕ) : Matrix S S ℝ :=
  fun i j ↦ ∫ τ in jumpSimplex a b n, matProd (fun m : Fin n ↦ P (τ m)) i j

lemma integrableOn_jumpSimplex_matProd {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (i j : S) :
    IntegrableOn (fun τ : Fin n → ℝ ↦ matProd (fun m : Fin n ↦ P (τ m)) i j)
      (jumpSimplex a b n) := by
  have hfin : volume (jumpSimplex a b n) < ∞ := by
    rw [volume_jumpSimplex hab n]; exact ENNReal.ofReal_lt_top
  refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const hfin.ne)
    (measurable_matProd_entry hP_meas n i j).aestronglyMeasurable ?_
  filter_upwards with τ
  have hb := matProd_entry_nonneg_and_le_one hP τ i j
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2

lemma simplexMatrixTerm_nonneg_and_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (i j : S) :
    0 ≤ simplexMatrixTerm P a b n i j ∧
      simplexMatrixTerm P a b n i j ≤ (b - a) ^ n / (n.factorial : ℝ) := by
  unfold simplexMatrixTerm
  have hfin : volume (jumpSimplex a b n) < ∞ := by
    rw [volume_jumpSimplex hab n]; exact ENNReal.ofReal_lt_top
  refine ⟨setIntegral_nonneg (measurableSet_jumpSimplex a b n) fun τ _ ↦
    (matProd_entry_nonneg_and_le_one hP τ i j).1, ?_⟩
  refine (setIntegral_mono_on (integrableOn_jumpSimplex_matProd hP hP_meas hab n i j)
    (integrableOn_const hfin.ne) (measurableSet_jumpSimplex a b n) fun τ _ ↦
    (matProd_entry_nonneg_and_le_one hP τ i j).2).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_jumpSimplex hab n,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (sub_nonneg.mpr hab) n) (Nat.cast_nonneg _))]

private lemma sum_simplexMatrixTerm_row_eq {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (i : S) :
    ∑ j : S, simplexMatrixTerm P a b n i j = (b - a) ^ n / (n.factorial : ℝ) := by
  simp only [simplexMatrixTerm]
  rw [← MeasureTheory.integral_finsetSum Finset.univ
    (fun j _ ↦ integrableOn_jumpSimplex_matProd hP hP_meas hab n i j)]
  simp_rw [sum_matProd_row_eq_one hP _ i]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_jumpSimplex hab n,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (sub_nonneg.mpr hab) n) (Nat.cast_nonneg _))]

/-- Poisson-uniformized Dyson series
$e^{-\Lambda(b - a)} \sum_{n=0}^\infty \Lambda^n \int_{\Delta_n(a, b)} P(\tau_0)\cdots
P(\tau_{n-1})\,d\tau$. -/
@[expose] noncomputable def uniformizedEvolution {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℝ → Matrix S S ℝ) (Λ a b : ℝ) : Matrix S S ℝ :=
  fun i j ↦ ∑' n : ℕ, Real.exp (-(Λ * (b - a))) * Λ ^ n * simplexMatrixTerm P a b n i j

lemma uniformizedEvolution_def {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℝ → Matrix S S ℝ) (Λ a b : ℝ) (i j : S) :
    uniformizedEvolution P Λ a b i j =
      ∑' n : ℕ, Real.exp (-(Λ * (b - a))) * Λ ^ n * simplexMatrixTerm P a b n i j := rfl

private lemma simplexMatrixTerm_succ_weighted {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (i j : S) (w : ℝ → ℝ) (hw_meas : Measurable w)
    {C : ℝ} (hw_bdd : ∀ u, |w u| ≤ C) :
    (∫ τ in jumpSimplex a b (n + 1),
      w (τ (Fin.last n)) * matProd (fun m : Fin (n + 1) ↦ P (τ m)) i j) =
      ∫ u in a..b, w u * ∑ k : S, simplexMatrixTerm P a u n i k * P u k j := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hw_bdd a)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have he_symm (u : ℝ) (τ' : Fin n → ℝ) : e.symm (u, τ') = Fin.snoc τ' u := by
    ext m; refine Fin.lastCases ?_ ?_ m <;> simp [e]
  let S_set : Set (ℝ × (Fin n → ℝ)) :=
    {z : ℝ × (Fin n → ℝ) | z.1 ∈ Set.Ioo a b ∧ z.2 ∈ jumpSimplex a z.1 n}
  have hpre : e.symm ⁻¹' (jumpSimplex a b (n + 1)) = S_set := by
    ext ⟨u, τ'⟩; simp only [mem_preimage, jumpSimplex, S_set, mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨hb, hm⟩ ↦ ?_, fun ⟨⟨hu1, hu2⟩, hinit_b, hinit_m⟩ ↦ ?_⟩
    · rw [he_symm] at hb hm
      refine ⟨by simpa using hb (Fin.last n), fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
      · have h1 := (hb k.castSucc).1; have h2 := hm (Fin.castSucc_lt_last k)
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1 h2; exact ⟨h1, h2⟩
      · simpa only [Fin.snoc_castSucc] using hm (Fin.castSucc_lt_castSucc_iff.mpr hk)
    · rw [he_symm]
      refine ⟨fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩
      · refine Fin.lastCases (by simpa using ⟨hu1, hu2⟩) (fun k ↦ ?_) m
        simpa using ⟨(hinit_b k).1, (hinit_b k).2.trans hu2⟩
      · refine Fin.lastCases (fun hm ↦ (not_lt_of_ge (Fin.le_last m₂) hm).elim) (fun k₁ ↦ ?_) m₁ hm
        refine Fin.lastCases ?_ (fun k₂ hm' ↦ ?_) m₂
        · simpa using (hinit_b k₁).2
        · simpa using hinit_m (Fin.castSucc_lt_castSucc_iff.mp hm')
  have hm_S : MeasurableSet S_set := by
    rw [← hpre]; exact e.symm.measurable (measurableSet_jumpSimplex a b (n + 1))
  have hfin_S : (volume : Measure (ℝ × (Fin n → ℝ))) S_set < ∞ := by
    rw [← hpre, hmp.symm.measure_preimage (measurableSet_jumpSimplex a b (n + 1)).nullMeasurableSet,
      volume_jumpSimplex hab (n + 1)]; exact ENNReal.ofReal_lt_top
  let F : ℝ × (Fin n → ℝ) → ℝ := fun z ↦
    S_set.indicator
      (fun z' ↦ w z'.1 * ∑ k : S, matProd (fun m : Fin n ↦ P (z'.2 m)) i k * P z'.1 k j) z
  have hmeas_G : Measurable (fun z' : ℝ × (Fin n → ℝ) ↦
      w z'.1 * ∑ k : S, matProd (fun m : Fin n ↦ P (z'.2 m)) i k * P z'.1 k j) :=
    (hw_meas.comp measurable_fst).mul (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matProd_entry hP_meas n i k).comp measurable_snd).mul
        ((hP_meas k j).comp measurable_fst))
  have hint_F : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Integrable.mono' (g := S_set.indicator (fun _ ↦ C))
      ((integrableOn_const hfin_S.ne).integrable_indicator hm_S)
      (hmeas_G.indicator hm_S).aestronglyMeasurable ?_
    filter_upwards with z
    by_cases hz : z ∈ S_set
    · simp only [F, Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
      have hnn : 0 ≤ ∑ k : S, matProd (fun m : Fin n ↦ P (z.2 m)) i k * P z.1 k j :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (matProd_entry_nonneg_and_le_one hP z.2 i k).1 ((hP z.1).nonneg k j)
      have hle1 : ∑ k : S, matProd (fun m : Fin n ↦ P (z.2 m)) i k * P z.1 k j ≤ 1 :=
        (Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left (stochastic_le_one (hP z.1) k j)
          (matProd_entry_nonneg_and_le_one hP z.2 i k).1).trans_eq (mul_one _)).trans_eq
          (sum_matProd_row_eq_one hP z.2 i)
      rw [abs_of_nonneg hnn]
      exact (mul_le_mul (hw_bdd z.1) hle1 hnn hC0).trans_eq (mul_one C)
    · simp [F, hz]
  rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding
    (fun τ ↦ w (τ (Fin.last n)) * matProd (fun m : Fin (n + 1) ↦ P (τ m)) i j)
    (jumpSimplex a b (n + 1)), hpre, ← integral_indicator hm_S]
  have hF_eq : (S_set.indicator fun z : ℝ × (Fin n → ℝ) ↦
      w (e.symm z (Fin.last n)) * matProd (fun m : Fin (n + 1) ↦ P (e.symm z m)) i j) = F := by
    ext ⟨u, τ'⟩; by_cases hw : (u, τ') ∈ S_set
    · simp [F, hw, matProd, Matrix.mul_apply, he_symm, Fin.snoc_castSucc, Fin.snoc_last]
    · simp [F, hw]
  rw [hF_eq, Measure.volume_eq_prod, MeasureTheory.integral_prod F hint_F]
  have hinner (u : ℝ) : ∫ τ' : Fin n → ℝ, F (u, τ') =
      (Set.Ioo a b).indicator
        (fun r ↦ w r * ∑ k : S, simplexMatrixTerm P a r n i k * P r k j) u := by
    by_cases hu : u ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hu]
      have hsec : (fun τ' : Fin n → ℝ ↦ F (u, τ')) = (jumpSimplex a u n).indicator
          (fun τ' ↦ w u * ∑ k : S, matProd (fun m : Fin n ↦ P (τ' m)) i k * P u k j) := by
        ext τ'; have hm : (u, τ') ∈ S_set ↔ τ' ∈ jumpSimplex a u n := ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
        by_cases hτ : τ' ∈ jumpSimplex a u n
        · have hw : (u, τ') ∈ S_set := hm.mpr hτ; simp [F, hw, hτ]
        · have hw : (u, τ') ∉ S_set := fun h ↦ hτ (hm.mp h); simp [F, hw, hτ]
      rw [hsec, integral_indicator (measurableSet_jumpSimplex a u n), integral_const_mul,
        MeasureTheory.integral_finsetSum _
          (fun k _ ↦ (integrableOn_jumpSimplex_matProd hP hP_meas hu.1.le n i k).mul_const _)]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_mul_const]; rfl
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun τ' : Fin n → ℝ ↦ F (u, τ')) = 0 := by
        ext τ'; have hw : (u, τ') ∉ S_set := fun h ↦ hu h.1; simp [F, hw]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]

private lemma simplexMatrixTerm_succ_right {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (i j : S) :
    simplexMatrixTerm P a b (n + 1) i j =
      ∫ u in a..b, ∑ k : S, simplexMatrixTerm P a u n i k * P u k j := by
  simpa [simplexMatrixTerm] using simplexMatrixTerm_succ_weighted hP hP_meas hab n i j
    (fun _ ↦ (1 : ℝ)) measurable_const (C := 1) (fun _ ↦ by norm_num)

private lemma continuousOn_simplexMatrixTerm {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {s T : ℝ} (hsT : s ≤ T) (n : ℕ) (i j : S) :
    ContinuousOn (fun t : ℝ ↦ simplexMatrixTerm P s t n i j) (Set.Icc s T) := by
  induction n generalizing i j with
  | zero =>
    have heq : (fun t : ℝ ↦ simplexMatrixTerm P s t 0 i j) =
        fun _ ↦ (1 : Matrix S S ℝ) i j := by
      ext t
      have huniv : jumpSimplex s t 0 = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) := by
        ext τ; simp [jumpSimplex, StrictMono]
      have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        simpa using MeasureTheory.volume_pi_pi (fun _ : Fin 0 ↦ (Set.univ : Set ℝ))
      simp [simplexMatrixTerm, huniv, matProd, Measure.real, hvol0]
    rw [heq]; exact continuousOn_const
  | succ n ih =>
    have hint_T : IntegrableOn
        (fun u : ℝ ↦ ∑ k : S, simplexMatrixTerm P s u n i k * P u k j) (Set.Icc s T) := by
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hb_int := integrableOn_const (C := (T - s) ^ n / (n.factorial : ℝ))
        (hs := (measure_Icc_lt_top (μ := volume) (a := s) (b := T)).ne)
      refine hb_int.mono'
        (((ih i k).aestronglyMeasurable measurableSet_Icc).mul
          (hP_meas k j).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hb := simplexMatrixTerm_nonneg_and_le hP hP_meas hu.1 n i k
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 ((hP u).nonneg k j))]
      have hle_k := (mul_le_mul_of_nonneg_left (stochastic_le_one (hP u) k j) hb.1).trans_eq
        (mul_one _)
      exact hle_k.trans (hb.2.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.1) (sub_le_sub_right hu.2 s) n)
        (Nat.cast_nonneg _)))
    have hprim : ContinuousOn
        (fun t : ℝ ↦ ∫ u in s..t, ∑ k : S, simplexMatrixTerm P s u n i k * P u k j)
        (Set.Icc s T) := by
      rw [← uIcc_of_le hsT] at hint_T ⊢
      exact intervalIntegral.continuousOn_primitive_interval hint_T
    exact hprim.congr fun t ht ↦ simplexMatrixTerm_succ_right hP hP_meas ht.1 n i j

private lemma integral_exp_sub_interval (Λ s a b : ℝ) :
    ∫ u in a..b, Λ * Real.exp (-(Λ * (u - s))) =
      Real.exp (-(Λ * (a - s))) - Real.exp (-(Λ * (b - s))) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-(Λ * (x - s)))) (Λ * Real.exp (-(Λ * (u - s)))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(Λ * (x - s))) (-(Λ * 1)) u :=
      (((hasDerivAt_id u).sub_const s).const_mul Λ).neg
    refine ((Real.hasDerivAt_exp (-(Λ * (u - s)))).comp u h1).neg.congr_deriv ?_; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring

lemma uniformizedTerm_nonneg_and_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ s r t : ℝ} (hΛ : 0 < Λ) (hsr : s ≤ r) (hrt : r ≤ t) (n : ℕ) (i j : S) :
    0 ≤ Real.exp (-(Λ * (r - s))) * Λ ^ n * simplexMatrixTerm P s r n i j ∧
      Real.exp (-(Λ * (r - s))) * Λ ^ n * simplexMatrixTerm P s r n i j ≤
        (Λ * (t - s)) ^ n / (n.factorial : ℝ) := by
  have hb := simplexMatrixTerm_nonneg_and_le hP hP_meas hsr n i j
  refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ.le n)) hb.1, ?_⟩
  have hexp1 : Real.exp (-(Λ * (r - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [mul_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp1 (pow_nonneg hΛ.le n))
    (hb.2.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hsr) (sub_le_sub_right hrt s) n) (Nat.cast_nonneg _)))
    hb.1 (mul_nonneg zero_le_one (pow_nonneg hΛ.le n))).trans_eq (by ring)

private lemma uniformizedStep_nonneg_and_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ s u t : ℝ} (hΛ : 0 < Λ) (hsu : s ≤ u) (hut : u ≤ t) (n : ℕ) (i j : S) :
    0 ≤ Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) *
          ∑ k : S, simplexMatrixTerm P s u n i k * P u k j ∧
      Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) *
          ∑ k : S, simplexMatrixTerm P s u n i k * P u k j ≤
        Λ * ((Λ * (t - s)) ^ n / (n.factorial : ℝ)) := by
  have hsum_nn : 0 ≤ ∑ k : S, simplexMatrixTerm P s u n i k * P u k j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (simplexMatrixTerm_nonneg_and_le hP hP_meas hsu n i k).1 ((hP u).nonneg k j)
  refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ.le (n + 1))) hsum_nn, ?_⟩
  have hexp1 : Real.exp (-(Λ * (u - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsum_le : ∑ k : S, simplexMatrixTerm P s u n i k * P u k j ≤
      (t - s) ^ n / (n.factorial : ℝ) :=
    ((Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left (stochastic_le_one (hP u) k j)
      (simplexMatrixTerm_nonneg_and_le hP hP_meas hsu n i k).1).trans_eq (mul_one _)).trans_eq
      (sum_simplexMatrixTerm_row_eq hP hP_meas hsu n i)).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hsu) (sub_le_sub_right hut s) n) (Nat.cast_nonneg _))
  rw [pow_succ', mul_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp1 (mul_nonneg hΛ.le (pow_nonneg hΛ.le n)))
    hsum_le hsum_nn (mul_nonneg zero_le_one (mul_nonneg hΛ.le (pow_nonneg hΛ.le n)))).trans_eq
    (by ring)

private lemma continuousOn_uniformizedEvolution {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ s T : ℝ} (hΛ : 0 < Λ) (hsT : s ≤ T) :
    ContinuousOn (uniformizedEvolution P Λ s) (Set.Icc s T) := by
  change ContinuousOn (fun b (i : S) (j : S) ↦ uniformizedEvolution P Λ s b i j) (Set.Icc s T)
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  refine (tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (Λ * (T - s)))
    fun n t ht ↦ ?_).continuousOn ((Filter.Eventually.of_forall fun N : ℕ ↦
      continuousOn_finsetSum (Finset.range N) fun n _ ↦
        ((Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦
          Real.exp (-(Λ * (x - s))) * Λ ^ n)).mul
          (continuousOn_simplexMatrixTerm hP hP_meas hsT n i j))).frequently)
  have hb := uniformizedTerm_nonneg_and_le hP hP_meas hΛ ht.1 ht.2 n i j
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2

private lemma uniformized_fubini_step {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ s t : ℝ} (hΛ : 0 < Λ) (hst : s ≤ t) (n : ℕ) (i j : S) :
    Real.exp (-(Λ * (t - s))) * Λ ^ (n + 1) * simplexMatrixTerm P s t (n + 1) i j =
      (∫ u in s..t, Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) *
        ∑ k : S, simplexMatrixTerm P s u n i k * P u k j) -
      ∫ u in s..t, Λ * (Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) *
        simplexMatrixTerm P s u (n + 1) i j) := by
  let E : Set (ℝ × (Fin (n + 1) → ℝ)) := {w | w.1 ∈ Set.Ioo s t ∧ w.2 ∈ jumpSimplex s w.1 (n + 1)}
  let G : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun w ↦ E.indicator
    (fun z ↦ Λ * Real.exp (-(Λ * (z.1 - s))) * Λ ^ (n + 1) * matProd (fun m ↦ P (z.2 m)) i j) w
  have hE_sub : E ⊆ Set.Ioo s t ×ˢ jumpSimplex s t (n + 1) := fun ⟨u, τ⟩ ⟨hu, hb, hm⟩ ↦
    ⟨hu, ⟨fun m ↦ ⟨(hb m).1, (hb m).2.trans hu.2⟩, hm⟩⟩
  have hE_meas : MeasurableSet E := by
    have heq : E = ({w : ℝ × (Fin (n + 1) → ℝ) | s < w.1} ∩ {w | w.1 < t}) ∩
        ((⋂ m : Fin (n + 1), {w | s < w.2 m} ∩ {w | w.2 m < w.1}) ∩
          ⋂ (m₁ : Fin (n + 1)) (m₂ : Fin (n + 1)) (_ : m₁ < m₂), {w | w.2 m₁ < w.2 m₂}) := by
      ext ⟨u, τ⟩; simp only [E, jumpSimplex, mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_iInter]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ h ↦ h3 h⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun {_ _} h ↦ h3 _ _ h⟩⟩
    rw [heq]
    exact ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isOpen_lt continuous_fst continuous_const).measurableSet).inter
      ((MeasurableSet.iInter fun m ↦
        (isOpen_lt continuous_const ((continuous_apply m).comp continuous_snd)).measurableSet.inter
          (isOpen_lt ((continuous_apply m).comp continuous_snd) continuous_fst).measurableSet).inter
        (MeasurableSet.iInter fun m₁ ↦ MeasurableSet.iInter fun m₂ ↦ MeasurableSet.iInter fun _ ↦
          (isOpen_lt ((continuous_apply m₁).comp continuous_snd)
            ((continuous_apply m₂).comp continuous_snd)).measurableSet))
  have hbox_fin : (volume.prod volume) (Set.Ioo s t ×ˢ jumpSimplex s t (n + 1)) < ∞ := by
    rw [Measure.prod_prod, Real.volume_Ioo, volume_jumpSimplex hst (n + 1)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmeas_raw : Measurable (fun z : ℝ × (Fin (n + 1) → ℝ) ↦
      Λ * Real.exp (-(Λ * (z.1 - s))) * Λ ^ (n + 1) * matProd (fun m ↦ P (z.2 m)) i j) :=
    ((by fun_prop : Continuous fun u : ℝ ↦
      Λ * Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1)).measurable.comp measurable_fst).mul
      ((measurable_matProd_entry hP_meas (n + 1) i j).comp measurable_snd)
  have hint_G : Integrable G (volume.prod volume) := by
    refine Integrable.mono'
      (g := (Set.Ioo s t ×ˢ jumpSimplex s t (n + 1)).indicator (fun _ ↦ Λ * Λ ^ (n + 1)))
      ((integrableOn_const hbox_fin.ne).integrable_indicator
        (measurableSet_Ioo.prod (measurableSet_jumpSimplex s t (n + 1))))
      (hmeas_raw.indicator hE_meas).aestronglyMeasurable ?_
    filter_upwards with ⟨u, τ⟩
    by_cases hw : (u, τ) ∈ E
    · have hw_box := hE_sub hw
      simp only [G, Set.indicator_of_mem hw, Set.indicator_of_mem hw_box, Real.norm_eq_abs, abs_mul]
      have hb := matProd_entry_nonneg_and_le_one hP τ i j
      rw [abs_of_pos hΛ, abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg hΛ.le (n + 1)),
        abs_of_nonneg hb.1]
      have hexp1 : Real.exp (-(Λ * (u - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hw.1.1])
      exact (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp1 hΛ.le) (pow_nonneg hΛ.le (n + 1)))
        hb.2 hb.1 (by positivity)).trans_eq (by ring)
    · simp only [G, Set.indicator_of_notMem hw, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have hlhs : ∫ u : ℝ, ∫ τ : Fin (n + 1) → ℝ, G (u, τ) =
      ∫ u in s..t, Λ * (Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) *
        simplexMatrixTerm P s u (n + 1) i j) := by
    have hsec_u (u : ℝ) : ∫ τ : Fin (n + 1) → ℝ, G (u, τ) =
        (Set.Ioo s t).indicator (fun r ↦ Λ * (Real.exp (-(Λ * (r - s))) * Λ ^ (n + 1) *
          simplexMatrixTerm P s r (n + 1) i j)) u := by
      by_cases hu : u ∈ Set.Ioo s t
      · rw [Set.indicator_of_mem hu]
        have hfn : (fun τ : Fin (n + 1) → ℝ ↦ G (u, τ)) = (jumpSimplex s u (n + 1)).indicator
            (fun τ ↦ Λ * Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) *
              matProd (fun m ↦ P (τ m)) i j) := by
          ext τ
          have hm : (u, τ) ∈ E ↔ τ ∈ jumpSimplex s u (n + 1) :=
            ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
          by_cases hτ : τ ∈ jumpSimplex s u (n + 1)
          · have hw : (u, τ) ∈ E := hm.mpr hτ; simp [G, hw, hτ]
          · have hw : (u, τ) ∉ E := fun h ↦ hτ (hm.mp h); simp [G, hw, hτ]
        rw [hfn, integral_indicator (measurableSet_jumpSimplex s u (n + 1)), integral_const_mul]
        simp only [simplexMatrixTerm, mul_assoc]
      · rw [Set.indicator_of_notMem hu]
        have hfn : (fun τ : Fin (n + 1) → ℝ ↦ G (u, τ)) = 0 := by
          ext τ; have hw : (u, τ) ∉ E := fun h ↦ hu h.1; simp [G, hw]
        simp [hfn]
    simp_rw [hsec_u]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hst]
  have hrhs : ∫ τ : Fin (n + 1) → ℝ, ∫ u : ℝ, G (u, τ) =
      (∫ u in s..t, Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) *
        ∑ k : S, simplexMatrixTerm P s u n i k * P u k j) -
      Real.exp (-(Λ * (t - s))) * Λ ^ (n + 1) * simplexMatrixTerm P s t (n + 1) i j := by
    have hsec_τ (τ : Fin (n + 1) → ℝ) : ∫ u : ℝ, G (u, τ) =
        (jumpSimplex s t (n + 1)).indicator (fun τ' ↦
          (Real.exp (-(Λ * (τ' (Fin.last n) - s))) - Real.exp (-(Λ * (t - s)))) *
            Λ ^ (n + 1) * matProd (fun m ↦ P (τ' m)) i j) τ := by
      by_cases hτ : τ ∈ jumpSimplex s t (n + 1)
      · rw [Set.indicator_of_mem hτ]
        have hlast_le : τ (Fin.last n) ≤ t := (hτ.1 (Fin.last n)).2.le
        have hfn : (fun u : ℝ ↦ G (u, τ)) = (Set.Ioo (τ (Fin.last n)) t).indicator
            (fun u ↦ (Λ * Real.exp (-(Λ * (u - s)))) *
              (Λ ^ (n + 1) * matProd (fun m ↦ P (τ m)) i j)) := by
          ext u; by_cases hu : u ∈ Set.Ioo (τ (Fin.last n)) t
          · have hw : (u, τ) ∈ E := ⟨⟨(hτ.1 (Fin.last n)).1.trans hu.1, hu.2⟩,
              fun m ↦ ⟨(hτ.1 m).1,
                Fin.lastCases hu.1 (fun k ↦ (hτ.2 (Fin.castSucc_lt_last k)).trans hu.1) m⟩, hτ.2⟩
            simp only [G, Set.indicator_of_mem hw, Set.indicator_of_mem hu]; ring
          · have hw : (u, τ) ∉ E := fun ⟨hu_st, hb_u, _⟩ ↦ hu ⟨(hb_u (Fin.last n)).2, hu_st.2⟩
            simp [G, hw, hu]
        rw [hfn, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hlast_le, intervalIntegral.integral_mul_const,
          integral_exp_sub_interval Λ s _ t]; ring
      · rw [Set.indicator_of_notMem hτ]
        have hfn : (fun u : ℝ ↦ G (u, τ)) = 0 := by
          ext u; have hw : (u, τ) ∉ E := fun h ↦ hτ (hE_sub h).2; simp [G, hw]
        simp [hfn]
    simp_rw [hsec_τ]
    rw [integral_indicator (measurableSet_jumpSimplex s t (n + 1))]
    let w : ℝ → ℝ := fun u ↦ Real.exp (-(Λ * max 0 (u - s))) * Λ ^ (n + 1)
    have hw_meas : Measurable w :=
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(Λ * max 0 (x - s)))).measurable).mul
        measurable_const
    have hw_bdd (u : ℝ) : |w u| ≤ Λ ^ (n + 1) := by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ.le (n + 1)))]
      have hexp1 : Real.exp (-(Λ * max 0 (u - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_left 0 (u - s)])
      exact (mul_le_mul_of_nonneg_right hexp1 (pow_nonneg hΛ.le (n + 1))).trans_eq (one_mul _)
    have hsub_eq : ∀ τ ∈ jumpSimplex s t (n + 1),
        (Real.exp (-(Λ * (τ (Fin.last n) - s))) - Real.exp (-(Λ * (t - s)))) *
          Λ ^ (n + 1) * matProd (fun m ↦ P (τ m)) i j =
        w (τ (Fin.last n)) * matProd (fun m ↦ P (τ m)) i j -
        (Real.exp (-(Λ * (t - s))) * Λ ^ (n + 1)) * matProd (fun m ↦ P (τ m)) i j := by
      intro τ hτ
      have hmax : max 0 (τ (Fin.last n) - s) = τ (Fin.last n) - s :=
        max_eq_right (sub_nonneg.mpr (hτ.1 (Fin.last n)).1.le)
      simp only [w, hmax]; ring
    rw [setIntegral_congr_fun (measurableSet_jumpSimplex s t (n + 1)) hsub_eq, integral_sub]
    · congr 1
      · rw [simplexMatrixTerm_succ_weighted hP hP_meas hst n i j w hw_meas
          (C := Λ ^ (n + 1)) hw_bdd]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hmax : max 0 (u - s) = u - s := max_eq_right (sub_nonneg.mpr (uIcc_of_le hst ▸ hu).1)
        simp only [w, hmax]
      · simp only [simplexMatrixTerm, integral_const_mul]
    · refine (integrableOn_jumpSimplex_matProd hP hP_meas hst (n + 1) i j).const_mul (Λ ^ (n + 1))
        |>.mono' ((hw_meas.comp (measurable_pi_apply (Fin.last n))).mul
          (measurable_matProd_entry hP_meas (n + 1) i j)).aestronglyMeasurable ?_
      filter_upwards with τ
      have hb := matProd_entry_nonneg_and_le_one hP τ i j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      exact mul_le_mul_of_nonneg_right (hw_bdd (τ (Fin.last n))) hb.1
    · exact (integrableOn_jumpSimplex_matProd hP hP_meas hst (n + 1) i j).const_mul _
  have hswap := MeasureTheory.integral_integral_swap (f := fun u τ ↦ G (u, τ)) hint_G
  rw [hlhs, hrhs] at hswap; linarith

/-- Continuous linear evaluation functional $M \mapsto M_{i, j}$ on `Matrix S S ℝ`. -/
def entryCLM {S : Type*} (i j : S) : Matrix S S ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply i j }

private lemma aestronglyMeasurable_matrix {S : Type*} [Fintype S] {f : ℝ → Matrix S S ℝ}
    {μ : Measure ℝ} (hf : Measurable f) : AEStronglyMeasurable f μ := by
  have : SecondCountableTopology (Matrix S S ℝ) :=
    inferInstanceAs (SecondCountableTopology (S → S → ℝ))
  have : OpensMeasurableSpace (Matrix S S ℝ) := inferInstanceAs (OpensMeasurableSpace (S → S → ℝ))
  exact hf.aestronglyMeasurable

private lemma intervalIntegrable_uniformized_mul_gen {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} (hA : Matrix.IsLocallyIntegrableGenerator A)
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ s t T : ℝ} (hΛ : 0 < Λ) (hst : s ≤ t) (htT : t ≤ T)
    (hPA : ∀ u ∈ Set.Icc s T, ∀ i j, A u i j = Λ * (P u i j - (1 : Matrix S S ℝ) i j)) :
    IntervalIntegrable (fun u : ℝ ↦ uniformizedEvolution P Λ s u * A u) volume s t := by
  have hsT : s ≤ T := hst.trans htT
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  have hU_aesm : AEStronglyMeasurable (uniformizedEvolution P Λ s)
      (volume.restrict (Set.Icc s t)) :=
    ((continuousOn_uniformizedEvolution hP hP_meas hΛ hsT).mono
      (Set.Icc_subset_Icc_right htT)).aestronglyMeasurable measurableSet_Icc
  let C : ℝ :=
    (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * (Real.exp (Λ * (T - s)) * (2 * Λ)))
  have hC_nn : 0 ≤ C := by positivity
  refine (integrableOn_const (C := C) measure_Icc_lt_top.ne).mono'
    (hU_aesm.mul (aestronglyMeasurable_matrix hA.1)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
  have huT : u ∈ Set.Icc s T := ⟨hu.1, hu.2.trans htT⟩
  rw [Matrix.linfty_opNorm_def]
  have hrow_sum (k : S) : ∑ l : S, ‖(uniformizedEvolution P Λ s u * A u) k l‖ ≤ C := by
    have hrow (l : S) : |(uniformizedEvolution P Λ s u * A u) k l| ≤
        (Fintype.card S : ℝ) * (Real.exp (Λ * (T - s)) * (2 * Λ)) := by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ m ∈ Finset.univ,
          |uniformizedEvolution P Λ s u k m * A u m l| ≤ Real.exp (Λ * (T - s)) * (2 * Λ) := by
        intro m _
        rw [abs_mul]
        have hU_km : |uniformizedEvolution P Λ s u k m| ≤ Real.exp (Λ * (T - s)) := by
          change |∑' n : ℕ, Real.exp (-(Λ * (u - s))) * Λ ^ n * simplexMatrixTerm P s u n k m| ≤ _
          have hs_km := Summable.of_nonneg_of_le
            (fun n ↦ (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu.1 huT.2 n k m).1)
            (fun n ↦ (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu.1 huT.2 n k m).2)
            (Real.summable_pow_div_factorial (Λ * (T - s)))
          rw [abs_of_nonneg (tsum_nonneg fun n ↦
            (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu.1 huT.2 n k m).1)]
          refine (Summable.tsum_le_tsum
            (fun n ↦ (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu.1 huT.2 n k m).2)
            hs_km (Real.summable_pow_div_factorial (Λ * (T - s)))).trans_eq ?_
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        have hA_ml : |A u m l| ≤ 2 * Λ := by
          rw [hPA u huT m l, abs_mul, abs_of_pos hΛ]
          have habs_sub : |P u m l - (1 : Matrix S S ℝ) m l| ≤ 2 :=
            (abs_sub _ _).trans (by
              have h1_le1 : |(1 : Matrix S S ℝ) m l| ≤ 1 := by
                simp only [Matrix.one_apply]; split_ifs <;> norm_num
              rw [abs_of_nonneg ((hP u).nonneg m l)]; linarith [stochastic_le_one (hP u) m l])
          exact (mul_le_mul_of_nonneg_left habs_sub hΛ.le).trans_eq (mul_comm Λ 2)
        exact mul_le_mul hU_km hA_ml (abs_nonneg _) (Real.exp_pos _).le
      exact (Finset.sum_le_sum hterm_le).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    exact (Finset.sum_le_sum fun l _ ↦ by simpa [Real.norm_eq_abs] using hrow l).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hsup : (Finset.univ.sup fun k : S ↦ ∑ l : S, ‖(uniformizedEvolution P Λ s u * A u) k l‖₊) ≤
      Real.toNNReal C :=
    Finset.sup_le fun k _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC_nn]; push_cast; exact hrow_sum k
  exact (show ((Finset.univ.sup fun k : S ↦
      ∑ l : S, ‖(uniformizedEvolution P Λ s u * A u) k l‖₊ : NNReal) : ℝ) ≤
      (Real.toNNReal C : ℝ) by exact_mod_cast hsup).trans (Real.coe_toNNReal _ hC_nn).le

lemma uniformizedEvolution_eq_markovEvolution {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} (hA : Matrix.IsLocallyIntegrableGenerator A)
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ s T : ℝ} (hΛ : 0 < Λ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hPA : ∀ t ∈ Set.Icc s T, ∀ i j, A t i j = Λ * (P t i j - (1 : Matrix S S ℝ) i j)) :
    EqOn (uniformizedEvolution P Λ s) (Matrix.markovEvolution A s) (Set.Icc s T) := by
  refine Matrix.eqOn_markovEvolution_of_eq_integral hA hs hsT
    (continuousOn_uniformizedEvolution hP hP_meas hΛ hsT) ?_
  intro t ht; ext i j
  have hst : s ≤ t := ht.1
  let term : ℕ → ℝ → ℝ := fun n r ↦
    Real.exp (-(Λ * (r - s))) * Λ ^ n * simplexMatrixTerm P s r n i j
  let step : ℕ → ℝ → ℝ := fun n u ↦
    Real.exp (-(Λ * (u - s))) * Λ ^ (n + 1) * ∑ k : S, simplexMatrixTerm P s u n i k * P u k j
  have hterm_int (n : ℕ) : IntervalIntegrable (term n) volume s t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_simplexMatrixTerm hP hP_meas hsT n i j).mono
        (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc hst
  have hstep_int (n : ℕ) : IntervalIntegrable (step n) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
    refine (integrableOn_const (C := Λ * ((Λ * (t - s)) ^ n / (n.factorial : ℝ)))
      measure_Icc_lt_top.ne).mono' ?_ ?_
    · refine AEStronglyMeasurable.mul
        ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Icc) ?_
      refine (Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ ?_).congr
        (Filter.Eventually.of_forall fun u ↦ Finset.sum_apply u Finset.univ _)
      exact (((continuousOn_simplexMatrixTerm hP hP_meas hsT n i k).mono
        (Set.Icc_subset_Icc_right ht.2)).aestronglyMeasurable measurableSet_Icc).mul
        (hP_meas k j).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hb := uniformizedStep_nonneg_and_le hP hP_meas hΛ hu.1 hu.2 n i j
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  have hbase : term 0 t - (1 : Matrix S S ℝ) i j = -∫ u in s..t, Λ * term 0 u := by
    have huniv : ∀ r : ℝ, jumpSimplex s r 0 = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) := fun _ ↦ by
      ext τ; simp [jumpSimplex, StrictMono]
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      simpa using MeasureTheory.volume_pi_pi (fun _ : Fin 0 ↦ (Set.univ : Set ℝ))
    have h0 (r : ℝ) : term 0 r = Real.exp (-(Λ * (r - s))) * (1 : Matrix S S ℝ) i j := by
      simp [term, simplexMatrixTerm, huniv, matProd, Measure.real, hvol0]
    simp_rw [h0, ← mul_assoc, intervalIntegral.integral_mul_const]
    rw [integral_exp_sub_interval Λ s s t, sub_self, mul_zero, neg_zero, Real.exp_zero]; ring
  have hsum_step_int (K : ℕ) :
      IntervalIntegrable (fun u ↦ ∑ n ∈ Finset.range K, step n u) volume s t := by
    have h1 := IntervalIntegrable.sum (Finset.range K) fun n _ ↦ hstep_int n
    exact ⟨h1.1.congr_fun (fun u _ ↦ Finset.sum_apply u (Finset.range K) step) measurableSet_Ioc,
      h1.2.congr_fun (fun u _ ↦ Finset.sum_apply u (Finset.range K) step) measurableSet_Ioc⟩
  have hsum_term_int (K : ℕ) :
      IntervalIntegrable (fun u ↦ ∑ n ∈ Finset.range K, term n u) volume s t := by
    have h1 := IntervalIntegrable.sum (Finset.range K) fun n _ ↦ hterm_int n
    exact ⟨h1.1.congr_fun (fun u _ ↦ Finset.sum_apply u (Finset.range K) term) measurableSet_Ioc,
      h1.2.congr_fun (fun u _ ↦ Finset.sum_apply u (Finset.range K) term) measurableSet_Ioc⟩
  have htele : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), term n t) - (1 : Matrix S S ℝ) i j =
        ∫ u in s..t,
          ((∑ n ∈ Finset.range N, step n u) - Λ * ∑ n ∈ Finset.range (N + 1), term n u) := by
    intro N; induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
        Finset.sum_empty, zero_sub, intervalIntegral.integral_neg]; exact hbase
    | succ N ih =>
      have hfun : (fun u : ℝ ↦ (∑ n ∈ Finset.range (N + 1), step n u) -
          Λ * ∑ n ∈ Finset.range (N + 1 + 1), term n u) =
          fun u : ℝ ↦
            ((∑ n ∈ Finset.range N, step n u) - Λ * ∑ n ∈ Finset.range (N + 1), term n u) +
              (step N u - Λ * term (N + 1) u) := by
        ext u; simp only [Finset.sum_range_succ]; ring
      rw [hfun, intervalIntegral.integral_add
        ((hsum_step_int N).sub ((hsum_term_int (N + 1)).const_mul Λ))
        ((hstep_int N).sub ((hterm_int (N + 1)).const_mul Λ)), ← ih,
        intervalIntegral.integral_sub (hstep_int N) ((hterm_int (N + 1)).const_mul Λ),
        ← uniformized_fubini_step hP hP_meas hΛ hst N i j, Finset.sum_range_succ _ (N + 1)]; ring
  have hsum_term : ∀ r ∈ Set.Icc s t, Summable (fun n : ℕ ↦ term n r) := fun r hr ↦
    Summable.of_nonneg_of_le
      (fun n ↦ (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hr.1 hr.2 n i j).1)
      (fun n ↦ (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hr.1 hr.2 n i j).2)
      (Real.summable_pow_div_factorial (Λ * (t - s)))
  have hsum_step : ∀ u ∈ Set.Icc s t, Summable (fun n : ℕ ↦ step n u) := fun u hu ↦
    Summable.of_nonneg_of_le
      (fun n ↦ (uniformizedStep_nonneg_and_le hP hP_meas hΛ hu.1 hu.2 n i j).1)
      (fun n ↦ (uniformizedStep_nonneg_and_le hP hP_meas hΛ hu.1 hu.2 n i j).2)
      ((Real.summable_pow_div_factorial (Λ * (t - s))).mul_left Λ)
  let limRHS : ℝ → ℝ := fun u ↦ (∑' n : ℕ, step n u) - Λ * ∑' n : ℕ, term n u
  have hlim_int : Tendsto
      (fun N : ℕ ↦
        ∫ u in s..t, (∑ n ∈ Finset.range N, step n u) - Λ * ∑ n ∈ Finset.range (N + 1), term n u)
      atTop (𝓝 (∫ u in s..t, limRHS u)) := by
    simp_rw [intervalIntegral.integral_of_le hst]
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ Λ * Real.exp (Λ * (t - s)) + Λ * Real.exp (Λ * (t - s)))
      (fun N ↦ (((hsum_step_int N).sub ((hsum_term_int (N + 1)).const_mul Λ)).1.1))
      (integrableOn_const measure_Ioc_lt_top.ne) (fun N ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : u ∈ Set.Icc s t := ⟨hu.1.le, hu.2⟩
      have hs_nn : 0 ≤ ∑ n ∈ Finset.range N, step n u := Finset.sum_nonneg fun n _ ↦
        (uniformizedStep_nonneg_and_le hP hP_meas hΛ hu'.1 hu'.2 n i j).1
      have ht_nn : 0 ≤ ∑ n ∈ Finset.range (N + 1), term n u := Finset.sum_nonneg fun n _ ↦
        (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu'.1 hu'.2 n i j).1
      have hs_le : ∑ n ∈ Finset.range N, step n u ≤ Λ * Real.exp (Λ * (t - s)) := by
        refine ((hsum_step u hu').sum_le_tsum (Finset.range N) (fun n _ ↦
          (uniformizedStep_nonneg_and_le hP hP_meas hΛ hu'.1 hu'.2 n i j).1)).trans ?_
        have htsum_le := Summable.tsum_le_tsum
          (fun n ↦ (uniformizedStep_nonneg_and_le hP hP_meas hΛ hu'.1 hu'.2 n i j).2)
          (hsum_step u hu') ((Real.summable_pow_div_factorial (Λ * (t - s))).mul_left Λ)
        simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, tsum_mul_left] using htsum_le
      have ht_le : ∑ n ∈ Finset.range (N + 1), term n u ≤ Real.exp (Λ * (t - s)) := by
        refine ((hsum_term u hu').sum_le_tsum (Finset.range (N + 1)) (fun n _ ↦
          (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu'.1 hu'.2 n i j).1)).trans ?_
        have htsum_le := Summable.tsum_le_tsum
          (fun n ↦ (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu'.1 hu'.2 n i j).2)
          (hsum_term u hu') (Real.summable_pow_div_factorial (Λ * (t - s)))
        conv_rhs => rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact htsum_le
      rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg hs_nn]; exact hs_le
      · rw [abs_mul, abs_of_pos hΛ, abs_of_nonneg ht_nn]
        exact mul_le_mul_of_nonneg_left ht_le hΛ.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : u ∈ Set.Icc s t := ⟨hu.1.le, hu.2⟩
      exact (hsum_step u hu').hasSum.tendsto_sum_nat.sub
        (((hsum_term u hu').hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul Λ)
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), term n t) - (1 : Matrix S S ℝ) i j)
      atTop (𝓝 (uniformizedEvolution P Λ s t i j - (1 : Matrix S S ℝ) i j)) :=
    ((hsum_term t ⟨hst, le_rfl⟩).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _
  have heq_lim :
      uniformizedEvolution P Λ s t i j - (1 : Matrix S S ℝ) i j = ∫ u in s..t, limRHS u :=
    tendsto_nhds_unique (hlim_lhs.congr htele) hlim_int
  have hlimRHS_eq : ∀ u ∈ Set.Icc s t, limRHS u = (uniformizedEvolution P Λ s u * A u) i j := by
    intro u hu
    have hstep_tsum : ∑' n : ℕ, step n u =
        Λ * ∑ k : S, uniformizedEvolution P Λ s u i k * P u k j := by
      have heq_s : (fun n : ℕ ↦ step n u) = fun n : ℕ ↦ Λ * ∑ k : S,
          (Real.exp (-(Λ * (u - s))) * Λ ^ n * simplexMatrixTerm P s u n i k) * P u k j := by
        ext n; simp only [step, pow_succ', Finset.mul_sum]; ring_nf
      rw [heq_s, tsum_mul_left, Summable.tsum_finsetSum]
      · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [tsum_mul_right]; rfl
      · intro k _
        refine Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu.1 hu.2 n i k).1
            ((hP u).nonneg k j))
          (fun n ↦ (mul_le_mul_of_nonneg_left (stochastic_le_one (hP u) k j)
            (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu.1 hu.2 n i k).1).trans
            ((mul_one _).trans_le (uniformizedTerm_nonneg_and_le hP hP_meas hΛ hu.1 hu.2 n i k).2))
          (Real.summable_pow_div_factorial (Λ * (t - s)))
    let U : Matrix S S ℝ := uniformizedEvolution P Λ s u
    have h1 : ∑ k : S, U i k * (1 : Matrix S S ℝ) k j = ∑' n : ℕ, term n u := by
      simp [Matrix.one_apply, U, uniformizedEvolution, term]
    calc
      limRHS u = Λ * ∑ k : S, U i k * P u k j - Λ * ∑ k : S, U i k * (1 : Matrix S S ℝ) k j := by
        simp only [limRHS, hstep_tsum, h1]; rfl
      _ = ∑ k : S, U i k * (Λ * (P u k j - (1 : Matrix S S ℝ) k j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (U * A u) i j := by simp only [Matrix.mul_apply, hPA u ⟨hu.1, hu.2.trans ht.2⟩]
  have hint_f := intervalIntegrable_uniformized_mul_gen hA hP hP_meas hΛ hst ht.2 hPA
  have hcomm := (ContinuousLinearMap.intervalIntegral_comp_comm (entryCLM i j) hint_f).symm
  change (∫ u in s..t, uniformizedEvolution P Λ s u * A u) i j =
    ∫ u in s..t, (uniformizedEvolution P Λ s u * A u) i j at hcomm
  have hint_eq : ∫ u in s..t, limRHS u = ∫ u in s..t, (uniformizedEvolution P Λ s u * A u) i j :=
    intervalIntegral.integral_congr fun u hu ↦ hlimRHS_eq u (by simpa [uIcc_of_le hst] using hu)
  simp only [Matrix.add_apply] at *
  change uniformizedEvolution P Λ s t i j =
    (1 : Matrix S S ℝ) i j + (∫ u in s..t, uniformizedEvolution P Λ s u * A u) i j
  linarith [heq_lim, hint_eq, hcomm]


end UniformizedPathLaw

end Papers.arxiv_2208_03701
