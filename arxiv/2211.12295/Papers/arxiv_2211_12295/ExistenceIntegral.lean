module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Topology.MetricSpace.Cauchy
public import Papers.arxiv_2211_12295.PicardEstimates
public import Papers.arxiv_2211_12295.LifespanBound

/-!
# Picard Iteration and Integral Solution Existence (`arXiv:2211.12295`, Theorem 2.1, `1 < p`)

This module constructs the Picard sequence `U_{j+1} = L'_{a,b}(|U_j + \varepsilon u_t^0|^p)`, proves
uniform Cauchy convergence on `ℝ × [0, T]` for all `p > 1` within the lower-bound lifespan, and
establishes the integral stage of **Theorem 2.1** (`thm:lower-bound` in `arXiv:2211.12295`).

## Main definitions and results

* `Papers.arxiv_2211_12295.picardSeq`
* `Papers.arxiv_2211_12295.picardSeq_continuousOn_and_supp`
* `Papers.arxiv_2211_12295.picardSeq_bound_and_contraction`
* `Papers.arxiv_2211_12295.exists_integralDerivSol_of_small_lifespan`
* `Papers.arxiv_2211_12295.exists_integralDerivSol_within_lifespan` (**Theorem 2.1**, integral)

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 2 (Theorem 2.1, `1 < p`) and Section 3
  (eqs. `(3.1)`–`(3.12)`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral

/-! ### Picard iteration and uniform convergence -/

section PicardIteration

/-- Picard iteration sequence `U_n` for the derivative integral equation
`U_{n+1} = L'_{a,b}(|U_n + \varepsilon u_t^0|^p)` with `U_0 = 0`. -/
def picardSeq (p a b eps : ℝ) (f g : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => 0
  | n + 1 => duhamelDtOp a b
      (fun y s ↦ |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p)

@[simp]
theorem picardSeq_zero (p a b eps : ℝ) (f g : ℝ → ℝ) :
    picardSeq p a b eps f g 0 = 0 := rfl

theorem picardSeq_succ (p a b eps : ℝ) (f g : ℝ → ℝ) (n : ℕ) :
    picardSeq p a b eps f g (n + 1) =
      duhamelDtOp a b
        (fun y s ↦ |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p) := rfl

private lemma continuousOn_freeWaveDt_strip {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) :
    ContinuousOn (Function.uncurry (freeWaveDt f g)) (Set.univ ×ˢ Set.Icc 0 T) := by
  have hf1 : Continuous (deriv f) := hf.continuous_deriv_one
  have hcont : Continuous (Function.uncurry (freeWaveDt f g)) := by
    change Continuous fun q : ℝ × ℝ ↦
      2⁻¹ * (deriv f (q.1 + q.2) - deriv f (q.1 - q.2) + g (q.1 + q.2) + g (q.1 - q.2))
    exact continuous_const.mul
      ((((hf1.comp (continuous_fst.add continuous_snd)).sub
        (hf1.comp (continuous_fst.sub continuous_snd))).add
        (hg.comp (continuous_fst.add continuous_snd))).add
        (hg.comp (continuous_fst.sub continuous_snd)))
  exact hcont.continuousOn

/-- Every Picard iterate `picardSeq p a b eps f g n` is continuous on `ℝ × [0, T]` and supported
in the forward cone `|x| ≤ t + R`. -/
theorem picardSeq_continuousOn_and_supp {p a b eps R T : ℝ} (hp : 1 < p) (hT : 0 ≤ T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∀ n : ℕ,
      ContinuousOn (Function.uncurry (picardSeq p a b eps f g n)) (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → picardSeq p a b eps f g n x t = 0) := by
  have hp0 : 0 < p := by linarith
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf hg
  intro n
  induction n with
  | zero =>
    exact ⟨continuousOn_const, fun _ _ _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨hUn_cont, hUn_supp⟩ := ih
    have hv_cont : ContinuousOn
        (Function.uncurry fun y s ↦ |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
        (hUn_cont.add (continuousOn_const.mul hfw_cont)) (fun _ _ ↦ Set.mem_univ _)
    refine ⟨continuousOn_duhamelDtOp hT hv_cont, fun x t ht hx ↦ ?_⟩
    rw [picardSeq_succ]
    refine duhamelDtOp_eq_zero_of_cone_support ht.1 hx fun y s hs hy ↦ ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hnot : ¬ (max 0 (s - R) ≤ |y| ∧ |y| ≤ s + R) := fun h ↦ by linarith [h.2]
    rw [hUn_supp y s hsT hy, freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot,
      mul_zero, add_zero, abs_zero, Real.zero_rpow hp0.ne']

/-- Uniform boundedness and geometric contraction of `picardSeq` in `weightedNorm` under the
smallness condition on `eps^(p(p - 1)) E_{a,b}(T)` and `eps^(p - 1) D_a(T)`. -/
theorem picardSeq_bound_and_contraction {p a b R Mf Mg : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) :
    ∃ M_small B₀ : ℝ, 0 < M_small ∧ 0 < B₀ ∧
      ∀ {eps T : ℝ}, 0 ≤ eps → 0 ≤ T →
        M_small * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 →
        M_small * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 1 f → Continuous g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          (∀ z : ℝ, |deriv f z| ≤ Mf) → (∀ z : ℝ, |g z| ≤ Mg) →
          (∀ n : ℕ,
            weightedNorm R a T (picardSeq p a b eps f g n) ≤ B₀ * eps ^ p) ∧
          (∀ n : ℕ,
            weightedNorm R a T (picardSeq p a b eps f g (n + 1) - picardSeq p a b eps f g n) ≤
              (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨C₁, hC₁, hlem1⟩ := weightedNorm_duhamelDtOp_rpow_le (a := a) (b := b) hp hR
  obtain ⟨C₂, hC₂, hlem2⟩ := weightedNorm_duhamelDtOp_freeWave_mixed_le (a := a) (b := b) hp hR
  obtain ⟨C₃, hC₃, hmul⟩ := weightedNorm_duhamelDtOp_rpow_mul_le (a := a) (b := b) hp hR
  let C : ℝ := max (max C₁ C₂) C₃
  have hC : 0 < C := lt_of_lt_of_le hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  let M0 : ℝ := Mf + Mg + 1
  have hM0 : 0 < M0 := by positivity
  let B₀ : ℝ := 2 ^ (p + 1) * C * M0 ^ p
  have hB₀ : 0 < B₀ := by positivity
  let K_lip : ℝ := p * 2 ^ (p - 1)
  have hK_lip : 0 < K_lip := by positivity
  let M_small : ℝ :=
    max (2 ^ (p + 1) * C * B₀ ^ (p - 1))
      (max (8 * K_lip * C * M0 ^ (p - 1)) (8 * K_lip * C * B₀ ^ (p - 1)))
  have hM_small : 0 < M_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M_small, B₀, hM_small, hB₀, fun {eps T} heps hT hsm1 hsm2 {f g}
    hf hg hf_supp hg_supp hMf_le hMg_le ↦ ?_⟩
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf hg
  have hfw_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → freeWaveDt f g x t = 0 := by
    intro x t ht hx
    exact freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp ht.1 (fun h ↦ by linarith [h.2])
  have hE_pos : 0 < lifespanWeightE p a b R T := lifespanWeightE_pos hp hR hT
  have hD_pos : 0 < lifespanWeightD a R T := lifespanWeightD_pos hR hT
  have hreg := fun n ↦ picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b)
    (eps := eps) hp hT hf hg hf_supp hg_supp n
  have hbound : ∀ n : ℕ,
      weightedNorm R a T (picardSeq p a b eps f g n) ≤ B₀ * eps ^ p := by
    intro n
    induction n with
    | zero =>
      rw [picardSeq_zero, weightedNorm_zero]
      positivity
    | succ n ih =>
      have hUn_nn : 0 ≤ weightedNorm R a T (picardSeq p a b eps f g n) :=
        weightedNorm_nonneg R a T _
      have hpt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
          |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p ≤
            2 ^ p * |picardSeq p a b eps f g n y s| ^ p +
              (2 ^ p * eps ^ p) * |freeWaveDt f g y s| ^ p := by
        intro y s _
        have h1 := abs_add_rpow_le hp0.le
          (picardSeq p a b eps f g n y s) (eps * freeWaveDt f g y s)
        rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at h1
        linarith
      have hlin : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
          duhamelDtOp a b (fun z q ↦ 2 ^ p * |picardSeq p a b eps f g n z q| ^ p +
            (2 ^ p * eps ^ p) * |freeWaveDt f g z q| ^ p) y s =
          (((2 : ℝ) ^ p) • duhamelDtOp a b (fun z q ↦ |picardSeq p a b eps f g n z q| ^ p) +
            (2 ^ p * eps ^ p) • duhamelDtOp a b (fun z q ↦ |freeWaveDt f g z q| ^ p)) y s := by
        intro y s hs
        have hsub : Set.uIcc (y - s) (y + s) ×ˢ Set.uIcc 0 s ⊆ Set.univ ×ˢ Set.Icc 0 T := by
          intro q hq
          exact ⟨Set.mem_univ _,
            ⟨(Set.mem_uIcc.mp hq.2).elim (fun h ↦ h.1) (fun h ↦ by linarith [hs.1]),
             (Set.mem_uIcc.mp hq.2).elim (fun h ↦ h.2.trans hs.2) (fun h ↦ by linarith [hs.1])⟩⟩
        have hc_a : ContinuousOn
            (Function.uncurry (((2 : ℝ) ^ p) • fun z q ↦ |picardSeq p a b eps f g n z q| ^ p))
            (Set.univ ×ˢ Set.Icc 0 T) :=
          continuousOn_const.mul ((continuous_abs.rpow_const
            (fun _ ↦ Or.inr hp0.le)).continuousOn.comp (hreg n).1 (fun _ _ ↦ Set.mem_univ _))
        have hc_b : ContinuousOn
            (Function.uncurry ((2 ^ p * eps ^ p) • fun z q ↦ |freeWaveDt f g z q| ^ p))
            (Set.univ ×ˢ Set.Icc 0 T) :=
          continuousOn_const.mul ((continuous_abs.rpow_const
            (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hfw_cont (fun _ _ ↦ Set.mem_univ _))
        change duhamelDtOp a b
            (((2 : ℝ) ^ p) • (fun z q ↦ |picardSeq p a b eps f g n z q| ^ p) +
              (2 ^ p * eps ^ p) • (fun z q ↦ |freeWaveDt f g z q| ^ p)) y s = _
        rw [duhamelDtOp_add (hc_a.mono hsub) (hc_b.mono hsub), duhamelDtOp_smul, duhamelDtOp_smul]
        rfl
      have hbdd_a := bddAbove_weightedNorm_set
        (U := duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p)) (a := a) hR hT
        (continuousOn_duhamelDtOp hT ((continuous_abs.rpow_const
          (fun _ ↦ Or.inr hp0.le)).continuousOn.comp (hreg n).1 (fun _ _ ↦ Set.mem_univ _)))
        (fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          rw [(hreg n).2 z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, Real.zero_rpow hp0.ne'])
      have hbdd_b := bddAbove_weightedNorm_set
        (U := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ p)) (a := a) hR hT
        (continuousOn_duhamelDtOp hT ((continuous_abs.rpow_const
          (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hfw_cont (fun _ _ ↦ Set.mem_univ _)))
        (fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          rw [hfw_supp z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, Real.zero_rpow hp0.ne'])
      have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
      have hepsp_nn : 0 ≤ eps ^ p := Real.rpow_nonneg heps p
      have h2eps_nn : 0 ≤ (2 : ℝ) ^ p * eps ^ p := mul_nonneg h2p_nn hepsp_nn
      have hbdd_a' : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T,
          r = |charNormWeight R a y s *
            (((2 : ℝ) ^ p) •
              duhamelDtOp a b (fun z q ↦ |picardSeq p a b eps f g n z q| ^ p)) y s| } := by
        obtain ⟨Ma, hMa⟩ := hbdd_a
        refine ⟨2 ^ p * max Ma 0, ?_⟩
        rintro r ⟨y, s, hs, rfl⟩
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h2p_nn,
          abs_of_pos (charNormWeight_pos hR a y hs.1)]
        calc
          charNormWeight R a y s * (2 ^ p * |duhamelDtOp a b _ y s|)
            = 2 ^ p * |charNormWeight R a y s * duhamelDtOp a b _ y s| := by
                rw [abs_mul, abs_of_pos (charNormWeight_pos hR a y hs.1)]; ring
          _ ≤ 2 ^ p * max Ma 0 := mul_le_mul_of_nonneg_left
                ((hMa ⟨y, s, hs, rfl⟩).trans (le_max_left _ _)) h2p_nn
      have hbdd_b' : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T,
          r = |charNormWeight R a y s *
            ((2 ^ p * eps ^ p) • duhamelDtOp a b (fun z q ↦ |freeWaveDt f g z q| ^ p)) y s| } := by
        obtain ⟨Mb, hMb⟩ := hbdd_b
        refine ⟨(2 ^ p * eps ^ p) * max Mb 0, ?_⟩
        rintro r ⟨y, s, hs, rfl⟩
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h2eps_nn,
          abs_of_pos (charNormWeight_pos hR a y hs.1)]
        calc
          charNormWeight R a y s * ((2 ^ p * eps ^ p) * |duhamelDtOp a b _ y s|)
            = (2 ^ p * eps ^ p) * |charNormWeight R a y s * duhamelDtOp a b _ y s| := by
                rw [abs_mul, abs_of_pos (charNormWeight_pos hR a y hs.1)]; ring
          _ ≤ (2 ^ p * eps ^ p) * max Mb 0 := mul_le_mul_of_nonneg_left
                ((hMb ⟨y, s, hs, rfl⟩).trans (le_max_left _ _)) h2eps_nn
      have hbdd_sum : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T,
          r = |charNormWeight R a y s *
            (((2 : ℝ) ^ p) • duhamelDtOp a b (fun z q ↦ |picardSeq p a b eps f g n z q| ^ p) +
              (2 ^ p * eps ^ p) • duhamelDtOp a b (fun z q ↦ |freeWaveDt f g z q| ^ p)) y s| } := by
        obtain ⟨Ma, hMa⟩ := hbdd_a'
        obtain ⟨Mb, hMb⟩ := hbdd_b'
        refine ⟨max Ma 0 + max Mb 0, ?_⟩
        rintro r ⟨y, s, hs, rfl⟩
        simp only [Pi.add_apply, mul_add]
        exact (abs_add_le _ _).trans (add_le_add
          ((hMa ⟨y, s, hs, rfl⟩).trans (le_max_left _ _))
          ((hMb ⟨y, s, hs, rfl⟩).trans (le_max_left _ _)))
      have hw_le :
          weightedNorm R a T (picardSeq p a b eps f g (n + 1)) ≤
            2 ^ p * weightedNorm R a T (duhamelDtOp a b
              (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p)) +
              (2 ^ p * eps ^ p) * weightedNorm R a T (duhamelDtOp a b
                (fun y s ↦ |freeWaveDt f g y s| ^ p)) := by
        refine weightedNorm_le
          (add_nonneg
            (mul_nonneg h2p_nn
              (weightedNorm_nonneg R a T
                (duhamelDtOp a b fun z q ↦ |picardSeq p a b eps f g n z q| ^ p)))
            (mul_nonneg h2eps_nn
              (weightedNorm_nonneg R a T
                (duhamelDtOp a b fun z q ↦ |freeWaveDt f g z q| ^ p))))
          fun x t ht ↦ ?_
        rw [picardSeq_succ]
        have hw_pos : 0 < charNormWeight R a x t := charNormWeight_pos hR a x ht.1
        have hdu_nn : 0 ≤ duhamelDtOp a b
            (fun y s ↦ |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p) x t :=
          duhamelDtOp_nonneg ht.1 fun _ _ _ _ ↦ by positivity
        rw [abs_mul, abs_of_pos hw_pos, abs_of_nonneg hdu_nn]
        have hdu_mono :
            duhamelDtOp a b
              (fun y s ↦ |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p) x t ≤
              duhamelDtOp a b (fun y s ↦ 2 ^ p * |picardSeq p a b eps f g n y s| ^ p +
                (2 ^ p * eps ^ p) * |freeWaveDt f g y s| ^ p) x t := by
          rw [duhamelDtOp_def, duhamelDtOp_def]
          have hc1 : ContinuousOn
              (fun q : ℝ × ℝ ↦ |picardSeq p a b eps f g n q.1 q.2 +
                eps * freeWaveDt f g q.1 q.2| ^ p * charKernel a b q.1 q.2)
              (Set.univ ×ˢ Set.Icc 0 T) :=
            ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
              ((hreg n).1.add (continuousOn_const.mul hfw_cont))
              (fun _ _ ↦ Set.mem_univ _)).mul
              (contDiff_charKernel a b (n := 0)).continuous.continuousOn
          have hc2 : ContinuousOn
              (fun q : ℝ × ℝ ↦ (2 ^ p * |picardSeq p a b eps f g n q.1 q.2| ^ p +
                (2 ^ p * eps ^ p) * |freeWaveDt f g q.1 q.2| ^ p) * charKernel a b q.1 q.2)
              (Set.univ ×ˢ Set.Icc 0 T) :=
            (((continuousOn_const.mul ((continuous_abs.rpow_const
              (fun _ ↦ Or.inr hp0.le)).continuousOn.comp (hreg n).1
              (fun _ _ ↦ Set.mem_univ _))).add
              (continuousOn_const.mul ((continuous_abs.rpow_const
                (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hfw_cont
                (fun _ _ ↦ Set.mem_univ _)))).mul
              (contDiff_charKernel a b (n := 0)).continuous.continuousOn)
          have hint1p : IntervalIntegrable
              (fun s ↦ |picardSeq p a b eps f g n (x + t - s) s +
                eps * freeWaveDt f g (x + t - s) s| ^ p *
                charKernel a b (x + t - s) s) volume 0 t :=
            (hc1.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
              fun _ (hs : _ ∈ Set.Icc 0 t) ↦
                ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩).intervalIntegrable_of_Icc ht.1
          have hint2p : IntervalIntegrable
              (fun s ↦ (2 ^ p * |picardSeq p a b eps f g n (x + t - s) s| ^ p +
                (2 ^ p * eps ^ p) * |freeWaveDt f g (x + t - s) s| ^ p) *
                charKernel a b (x + t - s) s) volume 0 t :=
            (hc2.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
              fun _ (hs : _ ∈ Set.Icc 0 t) ↦
                ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩).intervalIntegrable_of_Icc ht.1
          have hint1m : IntervalIntegrable
              (fun s ↦ |picardSeq p a b eps f g n (x - t + s) s +
                eps * freeWaveDt f g (x - t + s) s| ^ p *
                charKernel a b (x - t + s) s) volume 0 t :=
            (hc1.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
              fun _ (hs : _ ∈ Set.Icc 0 t) ↦
                ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩).intervalIntegrable_of_Icc ht.1
          have hint2m : IntervalIntegrable
              (fun s ↦ (2 ^ p * |picardSeq p a b eps f g n (x - t + s) s| ^ p +
                (2 ^ p * eps ^ p) * |freeWaveDt f g (x - t + s) s| ^ p) *
                charKernel a b (x - t + s) s) volume 0 t :=
            (hc2.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
              fun _ (hs : _ ∈ Set.Icc 0 t) ↦
                ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩).intervalIntegrable_of_Icc ht.1
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on ht.1 hint1p hint2p fun s hs ↦
                mul_le_mul_of_nonneg_right (hpt _ s ⟨hs.1, hs.2.trans ht.2⟩)
                  (charKernel_nonneg a b _ s))
              (by norm_num))
            (mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on ht.1 hint1m hint2m fun s hs ↦
                mul_le_mul_of_nonneg_right (hpt _ s ⟨hs.1, hs.2.trans ht.2⟩)
                  (charKernel_nonneg a b _ s))
              (by norm_num))
        calc
          charNormWeight R a x t * duhamelDtOp a b _ x t
            ≤ charNormWeight R a x t *
                ((((2 : ℝ) ^ p) • duhamelDtOp a b _ + (2 ^ p * eps ^ p) • duhamelDtOp a b _) x t) :=
              mul_le_mul_of_nonneg_left (hdu_mono.trans_eq (hlin x t ht)) hw_pos.le
          _ ≤ |charNormWeight R a x t *
                ((((2 : ℝ) ^ p) • duhamelDtOp a b _ +
                  (2 ^ p * eps ^ p) • duhamelDtOp a b _) x t)| :=
              le_abs_self _
          _ ≤ weightedNorm R a T
                (((2 : ℝ) ^ p) • duhamelDtOp a b _ + (2 ^ p * eps ^ p) • duhamelDtOp a b _) :=
              abs_mul_charNormWeight_le_weightedNorm hbdd_sum x ht
          _ ≤ weightedNorm R a T (((2 : ℝ) ^ p) • duhamelDtOp a b _) +
                weightedNorm R a T ((2 ^ p * eps ^ p) • duhamelDtOp a b _) :=
              weightedNorm_add_le hbdd_a' hbdd_b'
          _ = 2 ^ p * weightedNorm R a T (duhamelDtOp a b _) +
                (2 ^ p * eps ^ p) * weightedNorm R a T (duhamelDtOp a b _) := by
              rw [weightedNorm_smul, weightedNorm_smul,
                abs_of_nonneg h2p_nn, abs_of_nonneg h2eps_nn]
      have hterm1 :
          2 ^ p * weightedNorm R a T
              (duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p)) ≤
            2⁻¹ * (B₀ * eps ^ p) := by
        have h1 := hlem1 hT (hreg n).1 (hreg n).2
        have h2 : (weightedNorm R a T (picardSeq p a b eps f g n)) ^ p ≤ (B₀ * eps ^ p) ^ p :=
          Real.rpow_le_rpow hUn_nn ih hp0.le
        have hpow_split : (B₀ * eps ^ p) ^ p =
            B₀ ^ (p - 1) * B₀ * (eps ^ (p * (p - 1)) * eps ^ p) := by
          rw [Real.mul_rpow hB₀.le (Real.rpow_nonneg heps p), ← Real.rpow_mul heps]
          have hB_eq : B₀ ^ p = B₀ ^ (p - 1) * B₀ := by
            have : p = (p - 1) + 1 := by ring
            conv_lhs => rw [this, Real.rpow_add hB₀, Real.rpow_one]
          have he_eq : eps ^ (p * p) = eps ^ (p * (p - 1)) * eps ^ p := by
            rcases heps.eq_or_lt with rfl | heps_pos
            · simp [hp0.ne', (mul_pos hp0 hp1).ne']
            · rw [← Real.rpow_add heps_pos]
              congr 1; ring
          rw [hB_eq, he_eq]
        have hsm_use : 2 ^ (p + 1) * C * B₀ ^ (p - 1) * eps ^ (p * (p - 1)) *
            lifespanWeightE p a b R T ≤ 1 := by
          calc
            2 ^ (p + 1) * C * B₀ ^ (p - 1) * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T
              ≤ M_small * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps _))
                  hE_pos.le
            _ ≤ 1 := hsm1
        have hC_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
        calc
          2 ^ p * weightedNorm R a T
              (duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p))
            ≤ 2 ^ p * (C₁ * lifespanWeightE p a b R T *
                (weightedNorm R a T (picardSeq p a b eps f g n)) ^ p) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ 2 ^ p * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ p) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_right hC_le hE_pos.le) h2
                  (Real.rpow_nonneg (by positivity) _) (by positivity)) (by positivity)
          _ = 2⁻¹ * (2 ^ (p + 1) * C * B₀ ^ (p - 1) * eps ^ (p * (p - 1)) *
                lifespanWeightE p a b R T) * (B₀ * eps ^ p) := by
              rw [hpow_split]
              have h2p : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by
                rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
              rw [h2p]; ring
          _ ≤ 2⁻¹ * 1 * (B₀ * eps ^ p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm_use (by norm_num)) (by positivity)
          _ = 2⁻¹ * (B₀ * eps ^ p) := by ring
      have hterm2 :
          (2 ^ p * eps ^ p) * weightedNorm R a T
              (duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ p)) ≤
            2⁻¹ * (B₀ * eps ^ p) := by
        have h2' := hlem2 hT hMf hMg hf hg hf_supp hg_supp hMf_le hMg_le
          hfw_cont hfw_supp 0 (Nat.zero_le 1)
        simp only [Nat.cast_zero, sub_zero, Real.rpow_zero, pow_zero, mul_one] at h2'
        have hC_le : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
        have h2p : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
        have hM_le : (Mf + Mg) ^ p ≤ M0 ^ p :=
          Real.rpow_le_rpow (by positivity) (by dsimp [M0]; linarith) hp0.le
        calc
          (2 ^ p * eps ^ p) * weightedNorm R a T
              (duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ p))
            ≤ (2 ^ p * eps ^ p) * (C₂ * (Mf + Mg) ^ p) :=
              mul_le_mul_of_nonneg_left h2' (by positivity)
          _ ≤ (2 ^ p * eps ^ p) * (C * M0 ^ p) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hC_le hM_le (Real.rpow_nonneg (by positivity) _) hC.le) (by positivity)
          _ = 2⁻¹ * (B₀ * eps ^ p) := by
              dsimp [B₀]; rw [h2p]; ring
      linarith
  have hdiff : ∀ n : ℕ,
      weightedNorm R a T (picardSeq p a b eps f g (n + 1) - picardSeq p a b eps f g n) ≤
        (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p) := by
    intro n
    induction n with
    | zero =>
      have h0 : picardSeq p a b eps f g 1 - picardSeq p a b eps f g 0 =
          picardSeq p a b eps f g 1 := by
        rw [picardSeq_zero, sub_zero]
      rw [h0, pow_zero, one_mul]
      exact hbound 1
    | succ n ih =>
      set D_n : ℝ → ℝ → ℝ := picardSeq p a b eps f g (n + 1) - picardSeq p a b eps f g n
      have hDn_cont : ContinuousOn (Function.uncurry D_n) (Set.univ ×ˢ Set.Icc 0 T) :=
        (hreg (n + 1)).1.sub (hreg n).1
      have hDn_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → D_n x t = 0 := by
        intro x t ht hx
        simp only [D_n, Pi.sub_apply, (hreg (n + 1)).2 x t ht hx, (hreg n).2 x t ht hx, sub_self]
      have hpt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
          |(|picardSeq p a b eps f g (n + 1) y s + eps * freeWaveDt f g y s| ^ p) -
            (|picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p)| ≤
            (2 * K_lip * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |D_n y s|) +
              K_lip * (|picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) * |D_n y s|) +
              K_lip * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |D_n y s|) := by
        intro y s _
        have h1 := abs_add_rpow_sub_rpow_le hp
          (picardSeq p a b eps f g (n + 1) y s) (picardSeq p a b eps f g n y s)
          (eps * freeWaveDt f g y s)
        rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at h1
        dsimp [K_lip, D_n, Pi.sub_apply] at h1 ⊢
        linarith
      let T1 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |D_n y s|)
      let T2 : ℝ → ℝ → ℝ :=
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) * |D_n y s|)
      let T3 : ℝ → ℝ → ℝ :=
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) * |D_n y s|)
      have hT1_le : (2 * K_lip * eps ^ (p - 1)) * weightedNorm R a T T1 ≤
          4⁻¹ * weightedNorm R a T D_n := by
        have h1 := hlem2 hT hMf hMg hf hg hf_supp hg_supp hMf_le hMg_le
          hDn_cont hDn_supp 1 le_rfl
        simp only [Nat.cast_one, Real.rpow_one, pow_one] at h1
        have hC_le : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
        have hM_le : (Mf + Mg) ^ (p - 1) ≤ M0 ^ (p - 1) :=
          Real.rpow_le_rpow (by positivity) (by dsimp [M0]; linarith) hp1.le
        have hsm_use : 8 * K_lip * C * M0 ^ (p - 1) * eps ^ (p - 1) *
            lifespanWeightD a R T ≤ 1 := by
          calc
            8 * K_lip * C * M0 ^ (p - 1) * eps ^ (p - 1) * lifespanWeightD a R T
              ≤ M_small * eps ^ (p - 1) * lifespanWeightD a R T :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
                    (Real.rpow_nonneg heps _)) hD_pos.le
            _ ≤ 1 := hsm2
        calc
          (2 * K_lip * eps ^ (p - 1)) * weightedNorm R a T T1
            ≤ (2 * K_lip * eps ^ (p - 1)) *
                (C₂ * (Mf + Mg) ^ (p - 1) * (lifespanWeightD a R T * weightedNorm R a T D_n)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (2 * K_lip * eps ^ (p - 1)) *
                (C * M0 ^ (p - 1) * (lifespanWeightD a R T * weightedNorm R a T D_n)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul hC_le hM_le (Real.rpow_nonneg (by positivity) _) hC.le)
                  (mul_nonneg hD_pos.le (weightedNorm_nonneg _ _ _ _))) (by positivity)
          _ = 4⁻¹ * (8 * K_lip * C * M0 ^ (p - 1) * eps ^ (p - 1) * lifespanWeightD a R T) *
                weightedNorm R a T D_n := by ring
          _ ≤ 4⁻¹ * 1 * weightedNorm R a T D_n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm_use (by norm_num)) (weightedNorm_nonneg _ _ _ _)
          _ = 4⁻¹ * weightedNorm R a T D_n := by ring
      have hTk_le : ∀ k : ℕ,
          K_lip * weightedNorm R a T
              (duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g k y s| ^ (p - 1) * |D_n y s|)) ≤
            8⁻¹ * weightedNorm R a T D_n := by
        intro k
        have h1 := hmul hT (hreg k).1 (hreg k).2 hDn_cont hDn_supp
        have hC_le : C₃ ≤ C := le_max_right _ _
        have hUk_le : (weightedNorm R a T (picardSeq p a b eps f g k)) ^ (p - 1) ≤
            (B₀ * eps ^ p) ^ (p - 1) :=
          Real.rpow_le_rpow (weightedNorm_nonneg _ _ _ _) (hbound k) hp1.le
        have hpow_split : (B₀ * eps ^ p) ^ (p - 1) =
            B₀ ^ (p - 1) * eps ^ (p * (p - 1)) := by
          rw [Real.mul_rpow hB₀.le (Real.rpow_nonneg heps p), ← Real.rpow_mul heps]
        have hsm_use : 8 * K_lip * C * B₀ ^ (p - 1) * eps ^ (p * (p - 1)) *
            lifespanWeightE p a b R T ≤ 1 := by
          calc
            8 * K_lip * C * B₀ ^ (p - 1) * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T
              ≤ M_small * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                    (Real.rpow_nonneg heps _)) hE_pos.le
            _ ≤ 1 := hsm1
        calc
          K_lip * weightedNorm R a T
              (duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g k y s| ^ (p - 1) * |D_n y s|))
            ≤ K_lip * (C₃ * lifespanWeightE p a b R T *
                (weightedNorm R a T (picardSeq p a b eps f g k)) ^ (p - 1) *
                weightedNorm R a T D_n) :=
              mul_le_mul_of_nonneg_left h1 hK_lip.le
          _ ≤ K_lip * (C * lifespanWeightE p a b R T *
                (B₀ * eps ^ p) ^ (p - 1) * weightedNorm R a T D_n) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_right hC_le hE_pos.le) hUk_le
                    (Real.rpow_nonneg (weightedNorm_nonneg _ _ _ _) _) (by positivity))
                  (weightedNorm_nonneg _ _ _ _)) hK_lip.le
          _ = 8⁻¹ * (8 * K_lip * C * B₀ ^ (p - 1) * eps ^ (p * (p - 1)) *
                lifespanWeightE p a b R T) * weightedNorm R a T D_n := by
              rw [hpow_split]; ring
          _ ≤ 8⁻¹ * 1 * weightedNorm R a T D_n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm_use (by norm_num)) (weightedNorm_nonneg _ _ _ _)
          _ = 8⁻¹ * weightedNorm R a T D_n := by ring
      have hstep_norm :
          weightedNorm R a T (picardSeq p a b eps f g (n + 2) - picardSeq p a b eps f g (n + 1)) ≤
            2⁻¹ * weightedNorm R a T D_n := by
        have hT1_cont : ContinuousOn (Function.uncurry T1) (Set.univ ×ˢ Set.Icc 0 T) :=
          continuousOn_duhamelDtOp hT
            (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp hfw_cont
              (fun _ _ ↦ Set.mem_univ _)).mul
              (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))
        have hT1_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → T1 y s = 0 :=
          fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
            rw [hDn_supp z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, mul_zero]
        have hT2_cont : ContinuousOn (Function.uncurry T2) (Set.univ ×ˢ Set.Icc 0 T) :=
          continuousOn_duhamelDtOp hT
            (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp (hreg (n + 1)).1
              (fun _ _ ↦ Set.mem_univ _)).mul
              (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))
        have hT2_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → T2 y s = 0 :=
          fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
            rw [hDn_supp z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, mul_zero]
        have hT3_cont : ContinuousOn (Function.uncurry T3) (Set.univ ×ˢ Set.Icc 0 T) :=
          continuousOn_duhamelDtOp hT
            (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp (hreg n).1
              (fun _ _ ↦ Set.mem_univ _)).mul
              (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))
        have hT3_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → T3 y s = 0 :=
          fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
            rw [hDn_supp z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, mul_zero]
        have hbdd1 := bddAbove_weightedNorm_set (a := a) hR hT hT1_cont hT1_supp
        have hbdd2 := bddAbove_weightedNorm_set (a := a) hR hT hT2_cont hT2_supp
        have hbdd3 := bddAbove_weightedNorm_set (a := a) hR hT hT3_cont hT3_supp
        have hbdd1' : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T,
            r = |charNormWeight R a y s * (((2 * K_lip * eps ^ (p - 1)) • T1) y s)| } := by
          obtain ⟨M1, hM1⟩ := hbdd1
          refine ⟨(2 * K_lip * eps ^ (p - 1)) * max M1 0, ?_⟩
          rintro r ⟨y, s, hs, rfl⟩
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ 2 * K_lip * eps ^ (p - 1)),
            abs_of_pos (charNormWeight_pos hR a y hs.1)]
          calc
            charNormWeight R a y s * ((2 * K_lip * eps ^ (p - 1)) * |T1 y s|)
              = (2 * K_lip * eps ^ (p - 1)) * |charNormWeight R a y s * T1 y s| := by
                  rw [abs_mul, abs_of_pos (charNormWeight_pos hR a y hs.1)]; ring
            _ ≤ (2 * K_lip * eps ^ (p - 1)) * max M1 0 := mul_le_mul_of_nonneg_left
                  ((hM1 ⟨y, s, hs, rfl⟩).trans (le_max_left _ _)) (by positivity)
        have hbdd2' : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T,
            r = |charNormWeight R a y s * ((K_lip • T2) y s)| } := by
          obtain ⟨M2, hM2⟩ := hbdd2
          refine ⟨K_lip * max M2 0, ?_⟩
          rintro r ⟨y, s, hs, rfl⟩
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hK_lip,
            abs_of_pos (charNormWeight_pos hR a y hs.1)]
          calc
            charNormWeight R a y s * (K_lip * |T2 y s|)
              = K_lip * |charNormWeight R a y s * T2 y s| := by
                  rw [abs_mul, abs_of_pos (charNormWeight_pos hR a y hs.1)]; ring
            _ ≤ K_lip * max M2 0 := mul_le_mul_of_nonneg_left
                  ((hM2 ⟨y, s, hs, rfl⟩).trans (le_max_left _ _)) hK_lip.le
        have hbdd3' : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T,
            r = |charNormWeight R a y s * ((K_lip • T3) y s)| } := by
          obtain ⟨M3, hM3⟩ := hbdd3
          refine ⟨K_lip * max M3 0, ?_⟩
          rintro r ⟨y, s, hs, rfl⟩
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hK_lip,
            abs_of_pos (charNormWeight_pos hR a y hs.1)]
          calc
            charNormWeight R a y s * (K_lip * |T3 y s|)
              = K_lip * |charNormWeight R a y s * T3 y s| := by
                  rw [abs_mul, abs_of_pos (charNormWeight_pos hR a y hs.1)]; ring
            _ ≤ K_lip * max M3 0 := mul_le_mul_of_nonneg_left
                  ((hM3 ⟨y, s, hs, rfl⟩).trans (le_max_left _ _)) hK_lip.le
        have hbdd12 : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T,
            r = |charNormWeight R a y s *
              (((2 * K_lip * eps ^ (p - 1)) • T1 + K_lip • T2) y s)| } := by
          obtain ⟨M1, hM1⟩ := hbdd1'
          obtain ⟨M2, hM2⟩ := hbdd2'
          refine ⟨M1 + M2, ?_⟩
          rintro r ⟨y, s, hs, rfl⟩
          simp only [Pi.add_apply, mul_add]
          exact (abs_add_le _ _).trans (add_le_add (hM1 ⟨y, s, hs, rfl⟩) (hM2 ⟨y, s, hs, rfl⟩))
        have hmaj_norm :
            weightedNorm R a T
                ((2 * K_lip * eps ^ (p - 1)) • T1 + K_lip • T2 + K_lip • T3) ≤
              4⁻¹ * weightedNorm R a T D_n + 8⁻¹ * weightedNorm R a T D_n +
                8⁻¹ * weightedNorm R a T D_n := by
          calc
            weightedNorm R a T
                ((2 * K_lip * eps ^ (p - 1)) • T1 + K_lip • T2 + K_lip • T3)
              ≤ weightedNorm R a T ((2 * K_lip * eps ^ (p - 1)) • T1 + K_lip • T2) +
                  weightedNorm R a T (K_lip • T3) :=
                weightedNorm_add_le hbdd12 hbdd3'
            _ ≤ weightedNorm R a T ((2 * K_lip * eps ^ (p - 1)) • T1) +
                  weightedNorm R a T (K_lip • T2) +
                  weightedNorm R a T (K_lip • T3) :=
                add_le_add (weightedNorm_add_le hbdd1' hbdd2') le_rfl
            _ = (2 * K_lip * eps ^ (p - 1)) * weightedNorm R a T T1 +
                  K_lip * weightedNorm R a T T2 + K_lip * weightedNorm R a T T3 := by
                rw [weightedNorm_smul, weightedNorm_smul, weightedNorm_smul,
                  abs_of_nonneg (by positivity), abs_of_pos hK_lip]
            _ ≤ 4⁻¹ * weightedNorm R a T D_n + 8⁻¹ * weightedNorm R a T D_n +
                  8⁻¹ * weightedNorm R a T D_n :=
                add_le_add (add_le_add hT1_le (hTk_le (n + 1))) (hTk_le n)
        refine weightedNorm_le
          (mul_nonneg (by norm_num) (weightedNorm_nonneg R a T D_n)) fun x t ht ↦ ?_
        have hw_pos : 0 < charNormWeight R a x t := charNormWeight_pos hR a x ht.1
        rw [Pi.sub_apply, picardSeq_succ, picardSeq_succ, abs_mul, abs_of_pos hw_pos]
        have hc_step : ∀ k : ℕ, ContinuousOn (fun q : ℝ × ℝ ↦
            |picardSeq p a b eps f g k q.1 q.2 + eps * freeWaveDt f g q.1 q.2| ^ p *
              charKernel a b q.1 q.2) (Set.univ ×ˢ Set.Icc 0 T) := fun k ↦
          ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
            ((hreg k).1.add (continuousOn_const.mul hfw_cont))
            (fun _ _ ↦ Set.mem_univ _)).mul
            (contDiff_charKernel a b (n := 0)).continuous.continuousOn
        have hc_rhs : ContinuousOn (fun q : ℝ × ℝ ↦
            ((2 * K_lip * eps ^ (p - 1)) *
              (|freeWaveDt f g q.1 q.2| ^ (p - 1) * |D_n q.1 q.2|) +
              K_lip * (|picardSeq p a b eps f g (n + 1) q.1 q.2| ^ (p - 1) * |D_n q.1 q.2|) +
              K_lip * (|picardSeq p a b eps f g n q.1 q.2| ^ (p - 1) * |D_n q.1 q.2|)) *
              charKernel a b q.1 q.2) (Set.univ ×ˢ Set.Icc 0 T) :=
          ((((continuousOn_const.mul
            (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp hfw_cont
              (fun _ _ ↦ Set.mem_univ _)).mul
              (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))).add
            (continuousOn_const.mul
              (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp
                (hreg (n + 1)).1 (fun _ _ ↦ Set.mem_univ _)).mul
                (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _))))).add
            (continuousOn_const.mul
              (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp
                (hreg n).1 (fun _ _ ↦ Set.mem_univ _)).mul
                (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _))))).mul
            (contDiff_charKernel a b (n := 0)).continuous.continuousOn)
        have hray_diff : ∀ γ : ℝ → ℝ, ContinuousOn γ (Set.Icc 0 t) →
            |(∫ s in (0 : ℝ)..t,
                |picardSeq p a b eps f g (n + 1) (γ s) s + eps * freeWaveDt f g (γ s) s| ^ p *
                  charKernel a b (γ s) s) -
              ∫ s in (0 : ℝ)..t,
                |picardSeq p a b eps f g n (γ s) s + eps * freeWaveDt f g (γ s) s| ^ p *
                  charKernel a b (γ s) s| ≤
              ∫ s in (0 : ℝ)..t,
                ((2 * K_lip * eps ^ (p - 1)) *
                  (|freeWaveDt f g (γ s) s| ^ (p - 1) * |D_n (γ s) s|) +
                  K_lip * (|picardSeq p a b eps f g (n + 1) (γ s) s| ^ (p - 1) * |D_n (γ s) s|) +
                  K_lip * (|picardSeq p a b eps f g n (γ s) s| ^ (p - 1) * |D_n (γ s) s|)) *
                  charKernel a b (γ s) s := by
          intro γ hγ
          have hmaps : Set.MapsTo (fun s ↦ (γ s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
            fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
          have hi1 := ((hc_step (n + 1)).comp (hγ.prodMk continuousOn_id)
            hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
          have hi2 := ((hc_step n).comp (hγ.prodMk continuousOn_id)
            hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
          have hirhs := (hc_rhs.comp (hγ.prodMk continuousOn_id)
            hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
          simp only [Function.comp_def, id_eq] at hi1 hi2 hirhs
          rw [← intervalIntegral.integral_sub hi1 hi2]
          refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
          refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).abs hirhs fun s hs ↦ ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (charKernel_nonneg a b _ s)]
          exact mul_le_mul_of_nonneg_right (hpt _ s ⟨hs.1, hs.2.trans ht.2⟩)
            (charKernel_nonneg a b _ s)
        have hp_b := hray_diff (fun s ↦ x + t - s) (continuousOn_const.sub continuousOn_id)
        have hm_b := hray_diff (fun s ↦ x - t + s) (continuousOn_const.add continuousOn_id)
        have hlin_rhs :
            ((2 * K_lip * eps ^ (p - 1)) • T1 + K_lip • T2 + K_lip • T3) x t =
              duhamelDtOp a b (fun y s ↦
                (2 * K_lip * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |D_n y s|) +
                  K_lip * (|picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) * |D_n y s|) +
                  K_lip * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |D_n y s|)) x t := by
          have hc12 : ContinuousOn
              (Function.uncurry
                (((2 * K_lip * eps ^ (p - 1)) •
                    fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |D_n y s|) +
                  (K_lip • fun y s ↦ |picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) * |D_n y s|)))
              (Set.univ ×ˢ Set.Icc 0 T) :=
            (continuousOn_const.mul
              (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp hfw_cont
                (fun _ _ ↦ Set.mem_univ _)).mul
                (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))).add
              (continuousOn_const.mul
                (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp
                  (hreg (n + 1)).1 (fun _ _ ↦ Set.mem_univ _)).mul
                  (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _))))
          have hc1 : ContinuousOn
              (Function.uncurry ((2 * K_lip * eps ^ (p - 1)) •
                fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |D_n y s|))
              (Set.univ ×ˢ Set.Icc 0 T) :=
            continuousOn_const.mul
              (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp hfw_cont
                (fun _ _ ↦ Set.mem_univ _)).mul
                (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))
          have hc2 : ContinuousOn
              (Function.uncurry (K_lip •
                fun y s ↦ |picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) * |D_n y s|))
              (Set.univ ×ˢ Set.Icc 0 T) :=
            continuousOn_const.mul
              (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp
                (hreg (n + 1)).1 (fun _ _ ↦ Set.mem_univ _)).mul
                (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))
          have hc3 : ContinuousOn
              (Function.uncurry (K_lip •
                fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) * |D_n y s|))
              (Set.univ ×ˢ Set.Icc 0 T) :=
            continuousOn_const.mul
              (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp (hreg n).1
                (fun _ _ ↦ Set.mem_univ _)).mul
                (continuous_abs.continuousOn.comp hDn_cont (fun _ _ ↦ Set.mem_univ _)))
          have hsub : Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t ⊆ Set.univ ×ˢ Set.Icc 0 T := by
            intro q hq
            exact ⟨Set.mem_univ _,
              ⟨(Set.mem_uIcc.mp hq.2).elim (fun h ↦ h.1) (fun h ↦ by linarith [ht.1]),
               (Set.mem_uIcc.mp hq.2).elim (fun h ↦ h.2.trans ht.2) (fun h ↦ by linarith [ht.1])⟩⟩
          change (2 * K_lip * eps ^ (p - 1)) * T1 x t + K_lip * T2 x t + K_lip * T3 x t =
            duhamelDtOp a b
              (((2 * K_lip * eps ^ (p - 1)) •
                  fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |D_n y s|) +
                (K_lip • fun y s ↦ |picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) * |D_n y s|) +
                (K_lip • fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) * |D_n y s|)) x t
          rw [duhamelDtOp_add (hc12.mono hsub) (hc3.mono hsub),
              duhamelDtOp_add (hc1.mono hsub) (hc2.mono hsub),
              duhamelDtOp_smul, duhamelDtOp_smul, duhamelDtOp_smul]
        have hdiff_int :
            |duhamelDtOp a b (fun y s ↦
                |picardSeq p a b eps f g (n + 1) y s + eps * freeWaveDt f g y s| ^ p) x t -
              duhamelDtOp a b (fun y s ↦
                |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p) x t| ≤
              ((2 * K_lip * eps ^ (p - 1)) • T1 + K_lip • T2 + K_lip • T3) x t := by
          rw [hlin_rhs, duhamelDtOp_def, duhamelDtOp_def, duhamelDtOp_def]
          have hrearr (A B C D : ℝ) :
              (2⁻¹ * A + 2⁻¹ * B) - (2⁻¹ * C + 2⁻¹ * D) =
                2⁻¹ * (A - C) + 2⁻¹ * (B - D) := by ring
          rw [hrearr]
          have h1 := abs_add_le
            (2⁻¹ * ((∫ s in (0 : ℝ)..t,
                |picardSeq p a b eps f g (n + 1) (x + t - s) s +
                  eps * freeWaveDt f g (x + t - s) s| ^ p *
                charKernel a b (x + t - s) s) -
              ∫ s in (0 : ℝ)..t,
                |picardSeq p a b eps f g n (x + t - s) s +
                  eps * freeWaveDt f g (x + t - s) s| ^ p *
                charKernel a b (x + t - s) s))
            (2⁻¹ * ((∫ s in (0 : ℝ)..t,
                |picardSeq p a b eps f g (n + 1) (x - t + s) s +
                  eps * freeWaveDt f g (x - t + s) s| ^ p *
                charKernel a b (x - t + s) s) -
              ∫ s in (0 : ℝ)..t,
                |picardSeq p a b eps f g n (x - t + s) s +
                  eps * freeWaveDt f g (x - t + s) s| ^ p *
                charKernel a b (x - t + s) s))
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at h1
          exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hp_b (by norm_num))
            (mul_le_mul_of_nonneg_left hm_b (by norm_num)))
        have hsum_cont : ContinuousOn
            (Function.uncurry ((2 * K_lip * eps ^ (p - 1)) • T1 + K_lip • T2 + K_lip • T3))
            (Set.univ ×ˢ Set.Icc 0 T) :=
          ((hT1_cont.const_smul (2 * K_lip * eps ^ (p - 1))).add (hT2_cont.const_smul K_lip)).add
            (hT3_cont.const_smul K_lip)
        exact ((mul_le_mul_of_nonneg_left hdiff_int hw_pos.le).trans
          ((le_abs_self _).trans (abs_mul_charNormWeight_le_weightedNorm
            (bddAbove_weightedNorm_set (a := a) hR hT hsum_cont
              fun y s hs hy ↦ by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  hT1_supp y s hs hy, hT2_supp y s hs hy, hT3_supp y s hs hy, mul_zero, add_zero])
            x ht))).trans (hmaj_norm.trans_eq (by ring))
      calc
        weightedNorm R a T (picardSeq p a b eps f g (n + 2) - picardSeq p a b eps f g (n + 1))
          ≤ 2⁻¹ * weightedNorm R a T D_n := hstep_norm
        _ ≤ 2⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2⁻¹ : ℝ) ^ (n + 1) * (B₀ * eps ^ p) := by
            rw [pow_succ']; ring
  exact ⟨hbound, hdiff⟩

private lemma tendstoUniformlyOn_abs_add_rpow {p R T : ℝ} (hp : 1 < p)
    {Un : ℕ → ℝ → ℝ → ℝ} {U W : ℝ → ℝ → ℝ}
    (hUn_supp : ∀ n : ℕ, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → Un n x t = 0)
    (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0)
    (hW_cont : ContinuousOn (Function.uncurry W) (Set.univ ×ˢ Set.Icc 0 T))
    (hW_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → W x t = 0)
    (hunif : TendstoUniformlyOn (fun n (q : ℝ × ℝ) ↦ Un n q.1 q.2)
      (Function.uncurry U) atTop (Set.univ ×ˢ Set.Icc 0 T)) :
    TendstoUniformlyOn
      (fun n (q : ℝ × ℝ) ↦ |Un n q.1 q.2 + W q.1 q.2| ^ p)
      (Function.uncurry fun y s ↦ |U y s + W y s| ^ p)
      atTop (Set.univ ×ˢ Set.Icc 0 T) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hunif_shift : TendstoUniformlyOn
      (fun n (q : ℝ × ℝ) ↦ Un n q.1 q.2 + W q.1 q.2)
      (Function.uncurry fun y s ↦ U y s + W y s)
      atTop (Set.univ ×ˢ Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro d hd
    filter_upwards [hunif d hd] with n hn q hq
    simpa [Real.dist_eq, Function.uncurry] using hn q hq
  let K : Set (ℝ × ℝ) := Set.Icc (-(T + R)) (T + R) ×ˢ Set.Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Icc 0 T := Set.prod_mono (Set.subset_univ _) Subset.rfl
  obtain ⟨MU, hMU⟩ := hK_comp.exists_bound_of_continuousOn ((hU_cont.add hW_cont).mono hK_sub)
  let M_loc : ℝ := max MU 0 + 1
  have hM_loc : 0 < M_loc := by positivity
  have hC_rpow : 0 < p * (2 * M_loc ^ (p - 1)) := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hunif_shift ⊢
  intro d hd
  let d' : ℝ := min 1 (d / (2 * (p * (2 * M_loc ^ (p - 1)))))
  have hd' : 0 < d' := lt_min zero_lt_one (div_pos hd (by positivity))
  filter_upwards [hunif_shift d' hd'] with n hn q hq
  rw [Real.dist_eq]
  by_cases hcone : q.2 + R < |q.1|
  · simp only [Function.uncurry, hU_supp q.1 q.2 hq.2 hcone, hUn_supp n q.1 q.2 hq.2 hcone,
      hW_supp q.1 q.2 hq.2 hcone, add_zero, abs_zero, Real.zero_rpow hp0.ne', sub_zero]
    exact hd
  · push Not at hcone
    have hqK : q ∈ K := ⟨abs_le.mp (by linarith [hq.2.2]), hq.2⟩
    have hdiff_q := hn q hq
    rw [Real.dist_eq, abs_sub_comm] at hdiff_q
    have hMU_q : |U q.1 q.2 + W q.1 q.2| ≤ MU := by
      have h1 := hMU q hqK
      simp only [Pi.add_apply, Function.uncurry] at h1
      rwa [Real.norm_eq_abs] at h1
    have hU_le : |U q.1 q.2 + W q.1 q.2| ≤ M_loc :=
      hMU_q.trans ((le_max_left _ _).trans (by dsimp [M_loc]; linarith))
    have hUn_le : |Un n q.1 q.2 + W q.1 q.2| ≤ M_loc := by
      have htri : |Un n q.1 q.2 + W q.1 q.2| ≤
          |(Un n q.1 q.2 + W q.1 q.2) - (U q.1 q.2 + W q.1 q.2)| + |U q.1 q.2 + W q.1 q.2| := by
        have := abs_add_le ((Un n q.1 q.2 + W q.1 q.2) - (U q.1 q.2 + W q.1 q.2))
          (U q.1 q.2 + W q.1 q.2)
        have heq : (Un n q.1 q.2 + W q.1 q.2) - (U q.1 q.2 + W q.1 q.2) +
            (U q.1 q.2 + W q.1 q.2) = Un n q.1 q.2 + W q.1 q.2 := by ring
        rwa [heq] at this
      have h2 : |(Un n q.1 q.2 + W q.1 q.2) - (U q.1 q.2 + W q.1 q.2)| < 1 :=
        hdiff_q.trans_le (min_le_left _ _)
      dsimp [M_loc]
      linarith [le_max_left MU 0]
    have hmvt := abs_rpow_sub_rpow_le hp (U q.1 q.2 + W q.1 q.2) (Un n q.1 q.2 + W q.1 q.2)
    have hpow1 : |U q.1 q.2 + W q.1 q.2| ^ (p - 1) ≤ M_loc ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) hU_le hp1.le
    have hpow2 : |Un n q.1 q.2 + W q.1 q.2| ^ (p - 1) ≤ M_loc ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) hUn_le hp1.le
    rw [abs_sub_comm (U q.1 q.2 + W q.1 q.2) (Un n q.1 q.2 + W q.1 q.2)] at hmvt
    calc
      |(|U q.1 q.2 + W q.1 q.2| ^ p) - (|Un n q.1 q.2 + W q.1 q.2| ^ p)|
        ≤ p * (|U q.1 q.2 + W q.1 q.2| ^ (p - 1) + |Un n q.1 q.2 + W q.1 q.2| ^ (p - 1)) *
            |(Un n q.1 q.2 + W q.1 q.2) - (U q.1 q.2 + W q.1 q.2)| := hmvt
      _ ≤ (p * (2 * M_loc ^ (p - 1))) * d' :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hp0.le) hdiff_q.le
            (abs_nonneg _) hC_rpow.le
      _ ≤ (p * (2 * M_loc ^ (p - 1))) * (d / (2 * (p * (2 * M_loc ^ (p - 1))))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC_rpow.le
      _ = d / 2 := by field_simp [hC_rpow.ne']
      _ < d := half_lt_self hd

private lemma picardSeq_limit_isIntegralDerivSol {p a b eps R T M_bnd : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T) (hM_bnd : 0 ≤ M_bnd)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {Un : ℕ → ℝ → ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hUn_succ : ∀ n x t, Un (n + 1) x t =
      duhamelDtOp a b (fun y s ↦ |Un n y s + eps * freeWaveDt f g y s| ^ p) x t)
    (hUn_cont : ∀ n : ℕ, ContinuousOn (Function.uncurry (Un n)) (Set.univ ×ˢ Set.Icc 0 T))
    (hUn_supp : ∀ n : ℕ, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → Un n x t = 0)
    (hUn_bnd : ∀ n : ℕ, weightedNorm R a T (Un n) ≤ M_bnd)
    (hunif : TendstoUniformlyOn (fun n (q : ℝ × ℝ) ↦ Un n q.1 q.2)
      (Function.uncurry U) atTop (Set.univ ×ˢ Set.Icc 0 T))
    (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) :
    IsIntegralDerivSol p a b eps R T f g (fun x t ↦ eps * freeWaveDt f g x t + U x t) ∧
      weightedNorm R a T U ≤ M_bnd := by
  have hp0 : 0 < p := by linarith
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf hg
  have hW_cont : ContinuousOn (Function.uncurry fun y s ↦ eps * freeWaveDt f g y s)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_const.mul hfw_cont
  have hW_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → eps * freeWaveDt f g x t = 0 := by
    intro x t ht hx
    have hnot : ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R) := fun h ↦ by linarith [h.2]
    rw [freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp ht.1 hnot, mul_zero]
  have hunif_nonlin := tendstoUniformlyOn_abs_add_rpow hp
    hUn_supp hU_cont hU_supp hW_cont hW_supp hunif
  have hU_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      U x t = duhamelDtOp a b (fun y s ↦ |U y s + eps * freeWaveDt f g y s| ^ p) x t := by
    intro x t ht
    have hlim0 : Tendsto (fun n ↦ Un n x t) atTop (𝓝 (U x t)) :=
      hunif.tendsto_at (x := (x, t)) ⟨Set.mem_univ x, ht⟩
    have hlim_lhs : Tendsto (fun n ↦ Un (n + 1) x t) atTop (𝓝 (U x t)) :=
      hlim0.comp (tendsto_add_atTop_nat 1)
    have hconv := tendsto_duhamelDtOp_of_tendstoUniformlyOn (a := a) (b := b) (T := T)
      (vn := fun n y s ↦ |Un n y s + eps * freeWaveDt f g y s| ^ p)
      (v := fun y s ↦ |U y s + eps * freeWaveDt f g y s| ^ p)
      (fun n ↦ (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
        ((hUn_cont n).add (continuousOn_const.mul hfw_cont)) (fun _ _ ↦ Set.mem_univ _))
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
        (hU_cont.add (continuousOn_const.mul hfw_cont)) (fun _ _ ↦ Set.mem_univ _))
      hunif_nonlin x ht
    have hlim_rhs : Tendsto (fun n ↦ Un (n + 1) x t) atTop
        (𝓝 (duhamelDtOp a b (fun y s ↦ |U y s + eps * freeWaveDt f g y s| ^ p) x t)) := by
      simp_rw [hUn_succ]
      exact hconv
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hU_norm : weightedNorm R a T U ≤ M_bnd := by
    refine weightedNorm_le hM_bnd fun x t ht ↦ ?_
    have hlim : Tendsto (fun n ↦ |charNormWeight R a x t * Un n x t|)
        atTop (𝓝 |charNormWeight R a x t * U x t|) :=
      ((hunif.tendsto_at (x := (x, t)) ⟨Set.mem_univ x, ht⟩).const_mul
        (charNormWeight R a x t)).abs
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    exact (abs_mul_charNormWeight_le_weightedNorm
      (bddAbove_weightedNorm_set hR hT (hUn_cont n) (hUn_supp n)) x ht).trans (hUn_bnd n)
  let U_sol : ℝ → ℝ → ℝ := fun x t ↦ eps * freeWaveDt f g x t + U x t
  have hsol_cont : ContinuousOn (Function.uncurry U_sol) (Set.univ ×ˢ Set.Icc 0 T) :=
    hW_cont.add hU_cont
  have hsol_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U_sol x t = 0 := by
    intro x t ht hx
    simp only [U_sol, hW_supp x t ht hx, hU_supp x t ht hx, add_zero]
  have hsol_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      U_sol x t = eps * freeWaveDt f g x t + duhamelDtOp a b (fun y s ↦ |U_sol y s| ^ p) x t := by
    intro x t ht
    have hsum : (fun y s ↦ |U y s + eps * freeWaveDt f g y s| ^ p) =
        fun y s ↦ |U_sol y s| ^ p := by
      ext y s
      simp only [U_sol, add_comm]
    dsimp only [U_sol]
    rw [hU_eq x t ht, hsum]
  exact ⟨(isIntegralDerivSol_iff p a b eps R T f g U_sol).mpr ⟨hsol_cont, hsol_supp, hsol_eq⟩,
    hU_norm⟩

/-- Uniform limit of `picardSeq` on `ℝ × [0, T]` yields a solution of `IsIntegralDerivSol` for
any `p > 1` under the smallness condition. -/
theorem exists_integralDerivSol_of_small_lifespan {p a b R Mf Mg : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) :
    ∃ M_small B₀ : ℝ, 0 < M_small ∧ 0 < B₀ ∧
      ∀ {eps T : ℝ}, 0 ≤ eps → 0 ≤ T →
        M_small * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 →
        M_small * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 1 f → Continuous g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          (∀ z : ℝ, |deriv f z| ≤ Mf) → (∀ z : ℝ, |g z| ≤ Mg) →
          ∃ U : ℝ → ℝ → ℝ,
            IsIntegralDerivSol p a b eps R T f g (fun x t ↦ eps * freeWaveDt f g x t + U x t) ∧
              TendstoUniformlyOn
                (fun n (q : ℝ × ℝ) ↦ picardSeq p a b eps f g n q.1 q.2)
                (Function.uncurry U) atTop (Set.univ ×ˢ Set.Icc 0 T) ∧
              weightedNorm R a T U ≤ B₀ * eps ^ p := by
  obtain ⟨M_small, B₀, hM_small, hB₀, hpic⟩ :=
    picardSeq_bound_and_contraction (p := p) (a := a) (b := b) hp hR hMf hMg
  refine ⟨M_small, B₀, hM_small, hB₀, fun {eps T} heps hT hsm1 hsm2 {f g}
    hf hg hf_supp hg_supp hMf_le hMg_le ↦ ?_⟩
  obtain ⟨hbound, hdiff⟩ := hpic heps hT hsm1 hsm2 hf hg hf_supp hg_supp hMf_le hMg_le
  have hreg := fun n ↦ picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b)
    (eps := eps) hp hT hf hg hf_supp hg_supp n
  obtain ⟨cw, _, hcw, _, hw_bnds⟩ := charNormWeight_bounds_on_cone (R := R) (a := a) hR hT
  let M_step : ℝ := cw⁻¹ * (B₀ * eps ^ p)
  have hM_step : 0 ≤ M_step :=
    mul_nonneg (inv_nonneg.mpr hcw.le) (mul_nonneg hB₀.le (Real.rpow_nonneg heps p))
  have hpt_step : ∀ n : ℕ, ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      dist (picardSeq p a b eps f g n q.1 q.2) (picardSeq p a b eps f g (n + 1) q.1 q.2) ≤
        M_step * (2⁻¹ : ℝ) ^ n := by
    intro n ⟨x, t⟩ hq
    rw [Real.dist_eq, abs_sub_comm]
    by_cases hcone : t + R < |x|
    · rw [(hreg (n + 1)).2 x t hq.2 hcone, (hreg n).2 x t hq.2 hcone, sub_zero, abs_zero]
      positivity
    · push Not at hcone
      have hbdd := bddAbove_weightedNorm_set
        (U := picardSeq p a b eps f g (n + 1) - picardSeq p a b eps f g n) (a := a) hR hT
        ((hreg (n + 1)).1.sub (hreg n).1) fun y s hs hy ↦ by
          simp only [Pi.sub_apply, (hreg (n + 1)).2 y s hs hy, (hreg n).2 y s hs hy, sub_self]
      have hw_le : cw ≤ charNormWeight R a x t := (hw_bnds (x, t) ⟨hq.2, hcone⟩).1
      have h1 := abs_le_inv_charNormWeight_mul_weightedNorm hR hbdd x hq.2
      have hinv : (charNormWeight R a x t)⁻¹ ≤ cw⁻¹ := inv_anti₀ hcw hw_le
      calc
        |picardSeq p a b eps f g (n + 1) x t - picardSeq p a b eps f g n x t|
          ≤ (charNormWeight R a x t)⁻¹ *
              weightedNorm R a T (picardSeq p a b eps f g (n + 1) - picardSeq p a b eps f g n) := h1
        _ ≤ cw⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) :=
            mul_le_mul hinv (hdiff n) (weightedNorm_nonneg _ _ _ _) (inv_nonneg.mpr hcw.le)
        _ = M_step * (2⁻¹ : ℝ) ^ n := by dsimp [M_step]; ring
  have hgeom_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, (2⁻¹ : ℝ) ^ i ≤ 2 := by
    intro k
    have hid : ∑ i ∈ Finset.range k, (2⁻¹ : ℝ) ^ i = 2 - 2 * (2⁻¹ : ℝ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ']
        ring
    linarith [show (0 : ℝ) ≤ 2 * (2⁻¹ : ℝ) ^ k by positivity]
  have hdist_le : ∀ m n : ℕ, m ≤ n → ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      dist (picardSeq p a b eps f g m q.1 q.2) (picardSeq p a b eps f g n q.1 q.2) ≤
        2 * M_step * (2⁻¹ : ℝ) ^ m := by
    intro m n hmn q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    calc
      dist (picardSeq p a b eps f g m q.1 q.2) (picardSeq p a b eps f g (m + k) q.1 q.2)
        ≤ ∑ i ∈ Finset.range k,
            dist (picardSeq p a b eps f g (m + i) q.1 q.2)
              (picardSeq p a b eps f g (m + i + 1) q.1 q.2) :=
          dist_le_range_sum_dist (fun i ↦ picardSeq p a b eps f g (m + i) q.1 q.2) k
      _ ≤ ∑ i ∈ Finset.range k, M_step * (2⁻¹ : ℝ) ^ (m + i) :=
          Finset.sum_le_sum fun i _ ↦ hpt_step (m + i) q hq
      _ = (M_step * (2⁻¹ : ℝ) ^ m) * ∑ i ∈ Finset.range k, (2⁻¹ : ℝ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add]; ring
      _ ≤ (M_step * (2⁻¹ : ℝ) ^ m) * 2 :=
          mul_le_mul_of_nonneg_left (hgeom_le k) (by positivity)
      _ = 2 * M_step * (2⁻¹ : ℝ) ^ m := by ring
  have hcauchy : UniformCauchySeqOn
      (fun n (q : ℝ × ℝ) ↦ picardSeq p a b eps f g n q.1 q.2) atTop (Set.univ ×ˢ Set.Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro delta hdelta
    have htend : Tendsto (fun N : ℕ ↦ (2 * M_step + 1) * (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
        (by norm_num) (by norm_num)).const_mul (2 * M_step + 1)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) delta hdelta
    refine ⟨N, fun m hm n hn q hq ↦ ?_⟩
    have hN' : (2 * M_step + 1) * (2⁻¹ : ℝ) ^ N < delta := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    rcases le_total m n with hmn | hnm
    · have hpow : (2⁻¹ : ℝ) ^ m ≤ (2⁻¹ : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      calc
        dist (picardSeq p a b eps f g m q.1 q.2) (picardSeq p a b eps f g n q.1 q.2)
          ≤ 2 * M_step * (2⁻¹ : ℝ) ^ m := hdist_le m n hmn q hq
        _ ≤ (2 * M_step + 1) * (2⁻¹ : ℝ) ^ N := by
            nlinarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m by positivity]
        _ < delta := hN'
    · have hpow : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      rw [dist_comm]
      calc
        dist (picardSeq p a b eps f g n q.1 q.2) (picardSeq p a b eps f g m q.1 q.2)
          ≤ 2 * M_step * (2⁻¹ : ℝ) ^ n := hdist_le n m hnm q hq
        _ ≤ (2 * M_step + 1) * (2⁻¹ : ℝ) ^ N := by
            nlinarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity]
        _ < delta := hN'
  obtain ⟨U, hU_def⟩ : ∃ U : ℝ → ℝ → ℝ,
      ∀ x t, U x t = limUnder atTop (fun n ↦ picardSeq p a b eps f g n x t) := ⟨_, fun _ _ ↦ rfl⟩
  have hunif : TendstoUniformlyOn
      (fun n (q : ℝ × ℝ) ↦ picardSeq p a b eps f g n q.1 q.2)
      (Function.uncurry U) atTop (Set.univ ×ˢ Set.Icc 0 T) := by
    refine hcauchy.tendstoUniformlyOn_of_tendsto fun q hq ↦ ?_
    simpa [Function.uncurry, hU_def q.1 q.2] using (hcauchy.cauchySeq hq).tendsto_limUnder
  have hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) :=
    hunif.continuousOn (Filter.Frequently.of_forall fun n ↦ (hreg n).1)
  have hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0 := by
    intro x t ht hx
    have hconst : (fun n ↦ picardSeq p a b eps f g n x t) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ (hreg n).2 x t ht hx
    rw [hU_def x t, hconst]
    exact tendsto_const_nhds.limUnder_eq
  obtain ⟨hsol, hU_norm⟩ := picardSeq_limit_isIntegralDerivSol hp hR hT (by positivity)
    hf hg hf_supp hg_supp (fun n x t ↦ rfl) (fun n ↦ (hreg n).1) (fun n ↦ (hreg n).2)
    hbound hunif hU_cont hU_supp
  exact ⟨U, hsol, hunif, hU_norm⟩

/-- **Theorem 2.1** (`thm:lower-bound` in `arXiv:2211.12295`, integral-equation branch for all
`p > 1`): for compactly supported initial data `(f, g) ∈ C^1(ℝ) × C(ℝ)` with
`tsupport f, tsupport g ⊆ [-R, R]` (`1 ≤ R`), there exist `ε₁ > 0` and `c > 0` independent of `ε`
such that for every `0 < ε ≤ ε₁` and every `0 < T` with
`WithinLifespanLowerBound p a b eps c T`, there exists a continuous, cone-supported solution
`U ∈ C(ℝ × [0, T])` (`|x| ≤ t + R`) of the derivative integral equation. -/
theorem exists_integralDerivSol_within_lifespan {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∃ eps1 c : ℝ, 0 < eps1 ∧ 0 < c ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps1 → 0 < T →
        WithinLifespanLowerBound p a b eps c T →
        ∃ U : ℝ → ℝ → ℝ, IsIntegralDerivSol p a b eps R T f g U := by
  obtain ⟨Mf0, hMf0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuous_deriv_one.continuousOn
  obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  let Mf : ℝ := max Mf0 0
  let Mg : ℝ := max Mg0 0
  have hMf_le : ∀ z : ℝ, |deriv f z| ≤ Mf := by
    intro z
    by_cases hz : z ∈ Set.Icc (-R) R
    · have h1 := hMf0 z hz
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hnot : z ∉ tsupport (deriv f) := fun h ↦ hz (tsupport_deriv_subset.trans hf_supp h)
      have hd0 : deriv f z = 0 := Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
      rw [hd0, abs_zero]
      exact le_max_right _ _
  have hMg_le : ∀ z : ℝ, |g z| ≤ Mg := by
    intro z
    by_cases hz : z ∈ Set.Icc (-R) R
    · have h1 := hMg0 z hz
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hnot : z ∉ tsupport g := fun h ↦ hz (hg_supp h)
      have hg0 : g z = 0 := Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
      rw [hg0, abs_zero]
      exact le_max_right _ _
  obtain ⟨M_small, _, hM_small, _, hex⟩ :=
    exists_integralDerivSol_of_small_lifespan (p := p) (a := a) (b := b) hp hR
      (le_max_right Mf0 0) (le_max_right Mg0 0)
  obtain ⟨eps1, c, heps1, hc, hgrowth⟩ :=
    growth_products_le_one_of_withinLifespanLowerBound (p := p) (a := a) (b := b) hp hR hM_small
  refine ⟨eps1, c, heps1, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
  obtain ⟨hsm1, hsm2⟩ := hgrowth heps heps_le hT hwithin
  obtain ⟨U, hU, _, _⟩ := hex heps.le hT.le hsm1 hsm2 hf hg hf_supp hg_supp hMf_le hMg_le
  exact ⟨fun x t ↦ eps * freeWaveDt f g x t + U x t, hU⟩

end PicardIteration

end Papers.arxiv_2211_12295

end
