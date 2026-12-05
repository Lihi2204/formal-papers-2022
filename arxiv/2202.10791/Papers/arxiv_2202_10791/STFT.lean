module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.Schwartz

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Analysis.Fourier.Monomial

/-!
# Short-Time Fourier Transform on $\mathbb{Z}^n \times \mathbb{T}^n$

This module defines the discrete short-time Fourier transform (STFT) on sequences and tempered
distributions, establishes its discrete convolution representation (`main.tex:171-172`), and
proves Proposition 2.1 of `arXiv:2202.10791v2`: the orthogonality relation (`eq18`), Plancherel's
formula (`eq17`), and the inversion formula.

## Main declarations

* `Papers.arxiv_2202_10791.stftFun`, `Papers.arxiv_2202_10791.stftDual`: STFT on
  sequences and tempered distributions $\mathcal{S}'(\mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.discreteConv`, `Papers.arxiv_2202_10791.stftFun_eq_discreteConv`,
  `Papers.arxiv_2202_10791.stftFun_eq_discreteConv_tilde`: exact discrete convolution
  representations of the STFT (`main.tex:171-172`).
* `Papers.arxiv_2202_10791.stftL2`: bounded bilinear STFT into
  $L^2(\mathbb{Z}^n \times \mathbb{T}^n)$.
* `Papers.arxiv_2202_10791.prop2_1_orthogonality`,
  `Papers.arxiv_2202_10791.prop2_1_plancherel`,
  `Papers.arxiv_2202_10791.prop2_1_inversion`: Proposition 2.1 (`eq18`, `eq17`, inversion).

## Source correspondence

* `main.tex` (`arXiv:2202.10791v2`):
  * Section 2 (`main.tex:169-172`): STFT definition and discrete convolution representation.
  * Proposition 2.1 (`main.tex:174-214`, labels `eq18`, `eq17`): orthogonality, Plancherel,
    and inversion formula.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2202_10791

/-! ### 1. Definition of STFT and Continuity on Phase Space -/

/-- The short-time Fourier transform
$(V_g f)(m, w) = \sum_{k \in \mathbb{Z}^n} f(k) \overline{(M_w T_m g)(k)}$ on functions
$\mathbb{Z}^n \to \mathbb{C}$. -/
def stftFun {n : ℕ} (g f : Lat n → ℂ) (z : Lat n × Torus n) : ℂ :=
  ∑' k : Lat n, f k * conj (modFun z.2 (transFun z.1 g) k)

theorem stftFun_def {n : ℕ} (g f : Lat n → ℂ) (z : Lat n × Torus n) :
    stftFun g f z = ∑' k : Lat n, f k * conj (modFun z.2 (transFun z.1 g) k) := by
  rw [stftFun]

theorem stftFun_apply {n : ℕ} (g f : Lat n → ℂ) (m : Lat n) (w : Torus n) :
    stftFun g f (m, w) =
      ∑' k : Lat n, f k * conj (g (k - m)) * UnitAddTorus.mFourier (-k) w := by
  rw [stftFun_def]
  refine tsum_congr fun k ↦ ?_
  rw [modFun_apply, transFun_apply, map_mul, ← UnitAddTorus.mFourier_neg]
  ring

theorem stftFun_eq_fourierZn {n : ℕ} (g f : Lat n → ℂ) (m : Lat n) (w : Torus n) :
    stftFun g f (m, w) = fourierZn (fun k ↦ f k * conj (g (k - m))) w := by
  rw [stftFun_apply, fourierZn_apply]
  refine tsum_congr fun k ↦ ?_
  ring

theorem stftFun_ell2_eq_inner {n : ℕ} (g f : ell2 n) (m : Lat n) (w : Torus n) :
    stftFun (⇑g) (⇑f) (m, w) = ⟪modOp w (transOp m g), f⟫_ℂ := by
  rw [stftFun_def, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [RCLike.inner_apply, modOp_apply, transOp_apply, modFun_apply, transFun_apply]

theorem stftFun_summable_of_ell2 {n : ℕ} (g f : ell2 n) (m : Lat n) :
    Summable fun k : Lat n ↦ ‖f k * conj (g (k - m))‖ := by
  have hf2 : Summable fun k : Lat n ↦ ‖f k‖ ^ 2 := by
    simpa using (lp.memℓp f).summable (by norm_num)
  have hg2 : Summable fun k : Lat n ↦ ‖(transOp m (p := 2) g) k‖ ^ 2 := by
    simpa using (lp.memℓp (transOp m (p := 2) g)).summable (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ((hf2.add hg2).div_const 2)
  rw [norm_mul, Complex.norm_conj]
  have h2 := two_mul_le_add_sq ‖f k‖ ‖g (k - m)‖
  change ‖f k‖ * ‖g (k - m)‖ ≤ (‖f k‖ ^ 2 + ‖(transOp m (p := 2) g) k‖ ^ 2) / 2
  rw [transOp_apply]
  linarith

/-- The short-time Fourier transform $(V_g T)(m, w) = \langle T, M_w T_m g \rangle$ of a
tempered distribution $T \in \mathcal{S}'(\mathbb{Z}^n)$ with Schwartz window
$g \in \mathcal{S}(\mathbb{Z}^n)$. -/
def stftDual {n : ℕ} (g : SchwartzSeq n) (T : SchwartzDual n) (z : Lat n × Torus n) : ℂ :=
  T (SchwartzSeq.conjCLM n (SchwartzSeq.modCLM z.2 (SchwartzSeq.transCLM z.1 g)))

theorem stftDual_def {n : ℕ} (g : SchwartzSeq n) (T : SchwartzDual n) (z : Lat n × Torus n) :
    stftDual g T z =
      T (SchwartzSeq.conjCLM n (SchwartzSeq.modCLM z.2 (SchwartzSeq.transCLM z.1 g))) := by
  rw [stftDual]

theorem stftDual_ofEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : SchwartzSeq n) (f : ellP n p)
    (z : Lat n × Torus n) :
    stftDual g (SchwartzDual.ofEllP f) z = stftFun (⇑g) (⇑f) z := by
  rw [stftDual_def, SchwartzDual.ofEllP_apply, stftFun_def]
  refine tsum_congr fun k ↦ ?_
  simp only [SchwartzSeq.conjCLM_apply, SchwartzSeq.modCLM_apply, SchwartzSeq.transCLM_apply,
    modFun_apply, transFun_apply]

@[simp]
theorem stftDual_stdWindow {n : ℕ} (T : SchwartzDual n) (m : Lat n) (w : Torus n) :
    stftDual (stdWindow n) T (m, w) =
      UnitAddTorus.mFourier (-m) w * T (SchwartzSeq.single m 1) := by
  rw [stftDual_def]
  have hsingle :
      SchwartzSeq.conjCLM n (SchwartzSeq.modCLM w (SchwartzSeq.transCLM m (stdWindow n))) =
      UnitAddTorus.mFourier (-m) w • SchwartzSeq.single m 1 := by
    ext k
    simp only [SchwartzSeq.conjCLM_apply, SchwartzSeq.modCLM_apply, SchwartzSeq.transCLM_apply,
      stdWindow_apply, SchwartzSeq.smul_apply, SchwartzSeq.single_apply]
    by_cases hk : k = m
    · subst hk
      simp [UnitAddTorus.mFourier_neg]
    · have hsub : k - m ≠ 0 := sub_ne_zero.mpr hk
      simp [hk, hsub]
  rw [hsingle, map_smul, smul_eq_mul]

private lemma continuous_modCLM_apply {n : ℕ} (ψ : SchwartzSeq n) :
    Continuous (fun w : Torus n ↦ SchwartzSeq.modCLM w ψ) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, (withSeminorms_schwartzSeq n).tendsto_nhds]
  intro j ε hε
  obtain ⟨C, hC⟩ := ψ.decay (j + 1)
  have hC0 : 0 ≤ C := by
    have h0 : 0 ≤ (1 + l1NormReal (0 : Lat n)) ^ (j + 1) * ‖ψ 0‖ := by
      have hpos : 0 ≤ 1 + l1NormReal (0 : Lat n) := by linarith [l1NormReal_nonneg (0 : Lat n)]
      positivity
    exact h0.trans (hC 0)
  let R : ℕ := ⌊4 * C / ε⌋₊
  let s : Finset (Lat n) := (finite_l1Norm_le n R).toFinset
  have hfin : ∀ᶠ w in 𝓝 w₀, ∀ k ∈ s,
      (1 + l1NormReal k) ^ j * ‖UnitAddTorus.mFourier k w - UnitAddTorus.mFourier k w₀‖ *
        ‖ψ k‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    have hcont : Continuous fun w : Torus n ↦
        (1 + l1NormReal k) ^ j * ‖UnitAddTorus.mFourier k w - UnitAddTorus.mFourier k w₀‖ *
          ‖ψ k‖ := by
      have hmf := (UnitAddTorus.mFourier k).continuous
      fun_prop
    have hzero : (1 + l1NormReal k) ^ j *
        ‖UnitAddTorus.mFourier k w₀ - UnitAddTorus.mFourier k w₀‖ * ‖ψ k‖ = 0 := by
      simp
    have hlt : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), y < ε / 2 := gt_mem_nhds (by positivity)
    rw [← hzero] at hlt
    exact hcont.continuousAt.eventually hlt
  filter_upwards [hfin] with w hw
  rw [schwartzSeminormFamily_apply, schwartzSeminorm_apply]
  have hle : (⨆ k : Lat n, (1 + l1NormReal k) ^ j *
      ‖(SchwartzSeq.modCLM w ψ - SchwartzSeq.modCLM w₀ ψ) k‖) ≤
      max (ε / 2) (2 * C / (1 + (R + 1 : ℝ))) := by
    refine ciSup_le fun k ↦ ?_
    have hk_eq : (SchwartzSeq.modCLM w ψ - SchwartzSeq.modCLM w₀ ψ) k =
        (UnitAddTorus.mFourier k w - UnitAddTorus.mFourier k w₀) * ψ k := by
      rw [SchwartzSeq.sub_apply, SchwartzSeq.modCLM_apply, SchwartzSeq.modCLM_apply]
      ring
    rw [hk_eq, norm_mul, ← mul_assoc]
    by_cases hks : k ∈ s
    · exact le_trans (hw k hks).le (le_max_left _ _)
    · have hk_gt : R < l1Norm k := by
        by_contra hle_k
        rw [not_lt] at hle_k
        exact hks ((finite_l1Norm_le n R).mem_toFinset.mpr hle_k)
      have hk_real : (R + 1 : ℝ) ≤ l1NormReal k := by
        rw [l1NormReal_eq_natCast, ← Nat.cast_add_one]
        exact Nat.cast_le.mpr hk_gt
      have hpos : 0 < 1 + l1NormReal k := by linarith [l1NormReal_nonneg k]
      have hm_diff : ‖UnitAddTorus.mFourier k w - UnitAddTorus.mFourier k w₀‖ ≤ 2 := by
        calc ‖UnitAddTorus.mFourier k w - UnitAddTorus.mFourier k w₀‖
            ≤ ‖UnitAddTorus.mFourier k w‖ + ‖UnitAddTorus.mFourier k w₀‖ := norm_sub_le _ _
          _ = 2 := by simp [UnitAddTorus.norm_mFourier_apply]; norm_num
      have hbound : (1 + l1NormReal k) ^ j *
            ‖UnitAddTorus.mFourier k w - UnitAddTorus.mFourier k w₀‖ * ‖ψ k‖ ≤
          2 * C / (1 + (R + 1 : ℝ)) := by
        calc (1 + l1NormReal k) ^ j *
              ‖UnitAddTorus.mFourier k w - UnitAddTorus.mFourier k w₀‖ * ‖ψ k‖
            ≤ (1 + l1NormReal k) ^ j * 2 * ‖ψ k‖ := by
              have h1 := pow_nonneg hpos.le j
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_diff h1) (norm_nonneg _)
          _ = 2 * ((1 + l1NormReal k) ^ (j + 1) * ‖ψ k‖) / (1 + l1NormReal k) := by
              rw [pow_succ]; field_simp [hpos.ne']
          _ ≤ 2 * C / (1 + l1NormReal k) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC k) (by norm_num)) hpos.le
          _ ≤ 2 * C / (1 + (R + 1 : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      exact hbound.trans (le_max_right _ _)
  refine hle.trans_lt (max_lt (by linarith) ?_)
  have hlt : 4 * C / ε < (R + 1 : ℝ) := Nat.lt_floor_add_one (4 * C / ε)
  have h1 : 4 * C < (R + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
  have hden : 0 < 1 + (R + 1 : ℝ) := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

theorem stftDual_continuous {n : ℕ} (g : SchwartzSeq n) (T : SchwartzDual n) :
    Continuous (stftDual g T) := by
  rw [continuous_iff_continuousAt]
  intro ⟨m, w⟩
  have hm : {m} ∈ 𝓝 m := isOpen_discrete {m} |>.mem_nhds rfl
  have hslice : Continuous fun w' : Torus n ↦ stftDual g T (m, w') := by
    have heq : (fun w' : Torus n ↦ stftDual g T (m, w')) =
        fun w' ↦ T (SchwartzSeq.conjCLM n (SchwartzSeq.modCLM w' (SchwartzSeq.transCLM m g))) := by
      funext w'; exact stftDual_def g T (m, w')
    rw [heq]
    exact T.continuous.comp ((SchwartzSeq.conjCLM n).continuous.comp
      (continuous_modCLM_apply (SchwartzSeq.transCLM m g)))
  have hcont : ContinuousAt (fun z : Lat n × Torus n ↦ stftDual g T (m, z.2)) (m, w) :=
    (hslice.comp continuous_snd).continuousAt
  refine hcont.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds hm] with z hz
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
  rcases z with ⟨z1, z2⟩
  dsimp only at hz ⊢
  rw [hz]

theorem stftDual_aestronglyMeasurable {n : ℕ} (g : SchwartzSeq n) (T : SchwartzDual n) :
    AEStronglyMeasurable (stftDual g T) (phaseMeas n) :=
  (stftDual_continuous g T).aestronglyMeasurable

/-! ### 2. Discrete Convolution Identity (`main.tex:171-172`) -/

/-- Discrete convolution $(f * h)(m) = \sum_{k \in \mathbb{Z}^n} f(k) h(m - k)$
on $\mathbb{Z}^n$. -/
def discreteConv {n : ℕ} (f h : Lat n → ℂ) (m : Lat n) : ℂ :=
  ∑' k : Lat n, f k * h (m - k)

theorem discreteConv_def {n : ℕ} (f h : Lat n → ℂ) (m : Lat n) :
    discreteConv f h m = ∑' k : Lat n, f k * h (m - k) := by
  rw [discreteConv]

/-- Exact discrete convolution identity for the STFT (`main.tex:171-172`):
$V_g f(m, w) = e^{-2\pi i w \cdot m} (f * (M_w g)^*)(m)$ where
$(M_w g)^*(u) = \overline{M_w g(-u)} = (M_w \overline{\tilde{g}})(u)$ with $\tilde{g}(u) =
  g(-u)$. -/
theorem stftFun_eq_discreteConv {n : ℕ} (g f : Lat n → ℂ) (m : Lat n) (w : Torus n) :
    stftFun g f (m, w) =
      UnitAddTorus.mFourier (-m) w * discreteConv f (fun u ↦ conj (modFun w g (-u))) m := by
  rw [stftFun_apply, discreteConv_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [modFun_apply, map_mul, ← UnitAddTorus.mFourier_neg]
  have hm_eq : -(m - k) = k - m := by abel
  have hmf : UnitAddTorus.mFourier (-m) w * UnitAddTorus.mFourier (-(k - m)) w =
      UnitAddTorus.mFourier (-k) w := by
    rw [← UnitAddTorus.mFourier_add]
    congr 1
    abel_nf
  rw [hm_eq]
  calc f k * conj (g (k - m)) * UnitAddTorus.mFourier (-k) w
      = f k * conj (g (k - m)) *
          (UnitAddTorus.mFourier (-m) w * UnitAddTorus.mFourier (-(k - m)) w) := by
        rw [hmf]
    _ = UnitAddTorus.mFourier (-m) w *
          (f k * (UnitAddTorus.mFourier (-(k - m)) w * conj (g (k - m)))) := by ring

/-- Verbatim discrete convolution identity for the STFT (`main.tex:171-172`): with
$\tilde{g}(u) = g(-u)$, $V_g f(m, w) = e^{-2\pi i w \cdot m} (f * M_w \overline{\tilde{g}})(m)$. -/
theorem stftFun_eq_discreteConv_tilde {n : ℕ} (g f : Lat n → ℂ) (m : Lat n) (w : Torus n) :
    stftFun g f (m, w) =
      UnitAddTorus.mFourier (-m) w * discreteConv f (modFun w fun u ↦ conj (g (-u))) m := by
  rw [stftFun_eq_discreteConv]
  congr 1; rw [discreteConv_def, discreteConv_def]
  refine tsum_congr fun k ↦ ?_
  rw [modFun_apply, modFun_apply, map_mul, ← UnitAddTorus.mFourier_neg, neg_neg]

/-! ### 3. Proposition 2.1: Orthogonality, Plancherel, and Inversion -/

private lemma stftFun_memLp2_slice {n : ℕ} (g f : ell2 n) (m : Lat n) :
    (fun w : Torus n ↦ stftFun (⇑g) (⇑f) (m, w)) =ᵐ[volume]
      (fourierZnL2 n ⟨fun k ↦ f k * conj (g (k - m)), by
        have hsum := stftFun_summable_of_ell2 g f m
        have h1 : Memℓp (fun k ↦ f k * conj (g (k - m))) 1 := by
          rw [memℓp_gen_iff (by norm_num)]
          simpa using hsum
        exact h1.of_exponent_ge (by norm_num)⟩ : Torus n → ℂ) := by
  let Φ : ell2 n := ⟨fun k ↦ f k * conj (g (k - m)), by
    have hsum := stftFun_summable_of_ell2 g f m
    have h1 : Memℓp (fun k ↦ f k * conj (g (k - m))) 1 := by
      rw [memℓp_gen_iff (by norm_num)]
      simpa using hsum
    exact h1.of_exponent_ge (by norm_num)⟩
  have hΦ1 : Summable fun k : Lat n ↦ ‖Φ k‖ := stftFun_summable_of_ell2 g f m
  have hae := (fourierZnL2_eq_toLp_of_summable Φ hΦ1).symm
  filter_upwards [hae] with w hw
  rw [stftFun_eq_fourierZn]
  exact hw

private lemma stftFun_continuous {n : ℕ} (g f : ell2 n) :
    Continuous (stftFun (⇑g) (⇑f)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨m, w⟩
  have hm : {m} ∈ 𝓝 m := isOpen_discrete {m} |>.mem_nhds rfl
  have hslice : Continuous fun w' : Torus n ↦ stftFun (⇑g) (⇑f) (m, w') := by
    have heq : (fun w' : Torus n ↦ stftFun (⇑g) (⇑f) (m, w')) =
        fourierZn (fun k ↦ f k * conj (g (k - m))) := by
      funext w'; exact stftFun_eq_fourierZn (⇑g) (⇑f) m w'
    rw [heq]
    exact continuous_fourierZn (stftFun_summable_of_ell2 g f m)
  have hcont : ContinuousAt (fun z : Lat n × Torus n ↦ stftFun (⇑g) (⇑f) (m, z.2)) (m, w) :=
    (hslice.comp continuous_snd).continuousAt
  refine hcont.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds hm] with z hz
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
  rcases z with ⟨z1, z2⟩
  dsimp only at hz ⊢
  rw [hz]

theorem stftFun_memLp2 {n : ℕ} (g f : ell2 n) :
    MemLp (stftFun (⇑g) (⇑f)) 2 (phaseMeas n) := by
  have hmeas : AEStronglyMeasurable (stftFun (⇑g) (⇑f)) (phaseMeas n) :=
    (stftFun_continuous g f).aestronglyMeasurable
  rw [MemLp, eLpNorm_phaseMeas_eq hmeas (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
  have hslice : ∀ m : Lat n,
      (∫⁻ w : Torus n, ‖stftFun (⇑g) (⇑f) (m, w)‖ₑ ^ (2 : ℝ)) =
        ∑' k : Lat n, ‖f k‖ₑ ^ (2 : ℝ) * ‖g (k - m)‖ₑ ^ (2 : ℝ) := by
    intro m
    let Φ : ell2 n := ⟨fun k ↦ f k * conj (g (k - m)), by
      have h1 : Memℓp (fun k ↦ f k * conj (g (k - m))) 1 := by
        rw [memℓp_gen_iff (by norm_num)]
        simpa using stftFun_summable_of_ell2 g f m
      exact h1.of_exponent_ge (by norm_num)⟩
    have hae := stftFun_memLp2_slice g f m
    have hl : (∫⁻ w : Torus n, ‖stftFun (⇑g) (⇑f) (m, w)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ w : Torus n, ‖(fourierZnL2 n Φ : Torus n → ℂ) w‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with w hw
      rw [hw]
    have hlp : (∫⁻ w : Torus n, ‖(fourierZnL2 n Φ : Torus n → ℂ) w‖ₑ ^ (2 : ℝ)) =
        eLpNorm (⇑(fourierZnL2 n Φ)) 2 volume ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    have hnorm : eLpNorm (⇑(fourierZnL2 n Φ)) 2 volume = ENNReal.ofReal ‖Φ‖ := by
      rw [← norm_fourierZnL2 Φ, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp (fourierZnL2 n Φ)).eLpNorm_lt_top.ne]
    have hΦ_norm : (ENNReal.ofReal ‖Φ‖) ^ (2 : ℝ) =
        ∑' k : Lat n, ‖f k‖ₑ ^ (2 : ℝ) * ‖g (k - m)‖ₑ ^ (2 : ℝ) := by
      rw [← eLpNorm_count_eq_ofReal_norm Φ,
        eLpNorm_count_eq_tsum (⇑Φ) (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
      refine tsum_congr fun k ↦ ?_
      change ‖f k * conj (g (k - m))‖ₑ ^ (2 : ℝ) = _
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      simp [← ofReal_norm]
    rw [hl, hlp, hnorm, hΦ_norm]
  simp_rw [hslice]
  rw [tsum_comm]
  have hshift : (∑' k : Lat n, ∑' m : Lat n, ‖f k‖ₑ ^ (2 : ℝ) * ‖g (k - m)‖ₑ ^ (2 : ℝ)) =
      (∑' k : Lat n, ‖f k‖ₑ ^ (2 : ℝ)) * (∑' m : Lat n, ‖g m‖ₑ ^ (2 : ℝ)) := by
    have hinner : ∀ k : Lat n,
        (∑' m : Lat n, ‖f k‖ₑ ^ (2 : ℝ) * ‖g (k - m)‖ₑ ^ (2 : ℝ)) =
          ‖f k‖ₑ ^ (2 : ℝ) * ∑' m : Lat n, ‖g m‖ₑ ^ (2 : ℝ) := by
      intro k
      rw [ENNReal.tsum_mul_left]
      congr 1
      exact (Equiv.subLeft k).tsum_eq fun m ↦ ‖g m‖ₑ ^ (2 : ℝ)
    simp_rw [hinner, ENNReal.tsum_mul_right]
  rw [hshift]
  have hfin_f : (∑' k : Lat n, ‖f k‖ₑ ^ (2 : ℝ)) < ∞ := by
    have hsum : Summable fun k : Lat n ↦ ‖f k‖ ^ (2 : ℝ) := (lp.memℓp f).summable (by norm_num)
    have heq : (∑' k : Lat n, ‖f k‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∑' k : Lat n, ‖f k‖ ^ (2 : ℝ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      refine tsum_congr fun k ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have hfin_g : (∑' m : Lat n, ‖g m‖ₑ ^ (2 : ℝ)) < ∞ := by
    have hsum : Summable fun m : Lat n ↦ ‖g m‖ ^ (2 : ℝ) := (lp.memℓp g).summable (by norm_num)
    have heq : (∑' m : Lat n, ‖g m‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∑' m : Lat n, ‖g m‖ ^ (2 : ℝ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      refine tsum_congr fun m ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top hfin_f hfin_g

/-- The STFT $V_g f \in L^2(\mathbb{Z}^n \times \mathbb{T}^n)$ for
$g, f \in \ell^2(\mathbb{Z}^n)$. -/
def stftL2 {n : ℕ} (g f : ell2 n) : PhaseLp n 2 :=
  (stftFun_memLp2 g f).toLp (stftFun (⇑g) (⇑f))

theorem stftL2_ae {n : ℕ} (g f : ell2 n) :
    (stftL2 g f : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] stftFun (⇑g) (⇑f) :=
  (stftFun_memLp2 g f).coeFn_toLp

private lemma memLp_conj_stft {n : ℕ} (g f : ell2 n) :
    MemLp (fun z ↦ conj (stftFun (⇑g) (⇑f) z)) 2 (phaseMeas n) :=
  (stftFun_memLp2 g f).of_le_mul (c := 1)
    (continuous_star.comp (stftFun_continuous g f)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simp)

private lemma summable_mul_conj_of_ell2 {n : ℕ} (a b : ell2 n) :
    Summable fun k : Lat n ↦ ‖a k * conj (b k)‖ := by
  have ha2 : Summable fun k : Lat n ↦ ‖a k‖ ^ 2 := by
    simpa using (lp.memℓp a).summable (by norm_num)
  have hb2 : Summable fun k : Lat n ↦ ‖b k‖ ^ 2 := by
    simpa using (lp.memℓp b).summable (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ((ha2.add hb2).div_const 2)
  rw [norm_mul, Complex.norm_conj]
  linarith [two_mul_le_add_sq ‖a k‖ ‖b k‖]

/-- **Proposition 2.1 (1), Orthogonality relation** (`eq18`, `main.tex:176-179`):
$\langle V_{g_1} f_1, V_{g_2} f_2 \rangle_{L^2(\mathbb{Z}^n \times \mathbb{T}^n)} =
\langle f_1, f_2 \rangle_{\ell^2(\mathbb{Z}^n)} \langle g_2, g_1 \rangle_{\ell^2(\mathbb{Z}^n)}$. -/
theorem prop2_1_orthogonality {n : ℕ} (f₁ f₂ g₁ g₂ : ell2 n) :
    ⟪stftL2 g₂ f₂, stftL2 g₁ f₁⟫_ℂ = ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  have hint : Integrable (fun z ↦ stftFun (⇑g₁) (⇑f₁) z * conj (stftFun (⇑g₂) (⇑f₂) z))
      (phaseMeas n) :=
    MeasureTheory.MemLp.integrable_mul (stftFun_memLp2 g₁ f₁) (memLp_conj_stft g₂ f₂)
  have hL2 : ⟪stftL2 g₂ f₂, stftL2 g₁ f₁⟫_ℂ =
      ∫ z, stftFun (⇑g₁) (⇑f₁) z * conj (stftFun (⇑g₂) (⇑f₂) z) ∂phaseMeas n := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [stftL2_ae g₁ f₁, stftL2_ae g₂ f₂] with z hz₁ hz₂
    rw [RCLike.inner_apply, hz₁, hz₂, mul_comm]
  rw [hL2, integral_phaseMeas hint]
  have hslice : ∀ m : Lat n,
      (∫ w : Torus n, stftFun (⇑g₁) (⇑f₁) (m, w) * conj (stftFun (⇑g₂) (⇑f₂) (m, w))) =
        ∑' k : Lat n, (f₁ k * conj (f₂ k)) * (g₂ (k - m) * conj (g₁ (k - m))) := by
    intro m
    let Φ₁ : ell2 n := ⟨fun k ↦ f₁ k * conj (g₁ (k - m)), by
      have h1 : Memℓp (fun k ↦ f₁ k * conj (g₁ (k - m))) 1 := by
        rw [memℓp_gen_iff (by norm_num)]
        simpa using stftFun_summable_of_ell2 g₁ f₁ m
      exact h1.of_exponent_ge (by norm_num)⟩
    let Φ₂ : ell2 n := ⟨fun k ↦ f₂ k * conj (g₂ (k - m)), by
      have h1 : Memℓp (fun k ↦ f₂ k * conj (g₂ (k - m))) 1 := by
        rw [memℓp_gen_iff (by norm_num)]
        simpa using stftFun_summable_of_ell2 g₂ f₂ m
      exact h1.of_exponent_ge (by norm_num)⟩
    have h1 := stftFun_memLp2_slice g₁ f₁ m
    have h2 := stftFun_memLp2_slice g₂ f₂ m
    have heq : (∫ w : Torus n, stftFun (⇑g₁) (⇑f₁) (m, w) * conj (stftFun (⇑g₂) (⇑f₂) (m, w))) =
        ∫ w : Torus n, conj ((fourierZnL2 n Φ₂ : Torus n → ℂ) w) *
          (fourierZnL2 n Φ₁ : Torus n → ℂ) w := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with w hw₁ hw₂
      rw [hw₁, hw₂, mul_comm]
    rw [heq, integral_conj_fourierZnL2_mul, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [RCLike.inner_apply]
    dsimp only [Φ₁, Φ₂]
    simp only [map_mul, starRingEnd_self_apply]
    ring
  simp_rw [hslice]
  have hf_norm : Summable fun k : Lat n ↦ ‖f₁ k * conj (f₂ k)‖ :=
    summable_mul_conj_of_ell2 f₁ f₂
  have hg_norm : Summable fun u : Lat n ↦ ‖g₂ u * conj (g₁ u)‖ :=
    summable_mul_conj_of_ell2 g₂ g₁
  have hfg_prod : Summable fun q : Lat n × Lat n ↦
      (f₁ q.2 * conj (f₂ q.2)) * (g₂ q.1 * conj (g₁ q.1)) := by
    refine Summable.of_norm ?_
    have hnorm := Summable.mul_of_nonneg hg_norm hf_norm
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine hnorm.congr fun q ↦ ?_
    simp [mul_comm]
  let e : Lat n × Lat n ≃ Lat n × Lat n :=
    { toFun := fun ⟨m, k⟩ ↦ (k - m, k)
      invFun := fun ⟨u, k⟩ ↦ (k - u, k)
      left_inv := fun ⟨m, k⟩ ↦ by ext i <;> simp
      right_inv := fun ⟨u, k⟩ ↦ by ext i <;> simp }
  have hprod_sum : Summable fun p : Lat n × Lat n ↦
      (f₁ p.2 * conj (f₂ p.2)) * (g₂ (p.2 - p.1) * conj (g₁ (p.2 - p.1))) :=
    (e.summable_iff (f := fun q : Lat n × Lat n ↦
      (f₁ q.2 * conj (f₂ q.2)) * (g₂ q.1 * conj (g₁ q.1)))).mpr hfg_prod
  have htsum_eq : (∑' m : Lat n, ∑' k : Lat n,
        (f₁ k * conj (f₂ k)) * (g₂ (k - m) * conj (g₁ (k - m)))) =
      ∑' p : Lat n × Lat n, (f₁ p.2 * conj (f₂ p.2)) * (g₂ (p.2 - p.1) * conj (g₁ (p.2 - p.1))) :=
    (hprod_sum.tsum_prod).symm
  rw [htsum_eq]
  have he : (∑' p : Lat n × Lat n,
        (f₁ p.2 * conj (f₂ p.2)) * (g₂ (p.2 - p.1) * conj (g₁ (p.2 - p.1)))) =
      ∑' q : Lat n × Lat n, (f₁ q.2 * conj (f₂ q.2)) * (g₂ q.1 * conj (g₁ q.1)) :=
    e.tsum_eq fun q ↦ (f₁ q.2 * conj (f₂ q.2)) * (g₂ q.1 * conj (g₁ q.1))
  rw [he, hfg_prod.tsum_prod]
  have hfac : (∑' u : Lat n, ∑' k : Lat n, (f₁ k * conj (f₂ k)) * (g₂ u * conj (g₁ u))) =
      (∑' k : Lat n, f₁ k * conj (f₂ k)) * (∑' u : Lat n, g₂ u * conj (g₁ u)) := by
    simp_rw [tsum_mul_right, tsum_mul_left]
  rw [hfac, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1

theorem prop2_1_orthogonality_integral {n : ℕ} (f₁ f₂ g₁ g₂ : ell2 n) :
    (∑' m : Lat n, ∫ w : Torus n,
        stftFun (⇑g₁) (⇑f₁) (m, w) * conj (stftFun (⇑g₂) (⇑f₂) (m, w))) =
      ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  have hint : Integrable (fun z ↦ stftFun (⇑g₁) (⇑f₁) z * conj (stftFun (⇑g₂) (⇑f₂) z))
      (phaseMeas n) :=
    MeasureTheory.MemLp.integrable_mul (stftFun_memLp2 g₁ f₁) (memLp_conj_stft g₂ f₂)
  rw [← integral_phaseMeas hint]
  have hL2 : ⟪stftL2 g₂ f₂, stftL2 g₁ f₁⟫_ℂ =
      ∫ z, stftFun (⇑g₁) (⇑f₁) z * conj (stftFun (⇑g₂) (⇑f₂) z) ∂phaseMeas n := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [stftL2_ae g₁ f₁, stftL2_ae g₂ f₂] with z hz₁ hz₂
    rw [RCLike.inner_apply, hz₁, hz₂, mul_comm]
  rw [← hL2]
  exact prop2_1_orthogonality f₁ f₂ g₁ g₂

/-- **Proposition 2.1 (2), Plancherel's formula** (`eq17`, `main.tex:181-184`):
$\Vert V_g f \Vert_{L^2(\mathbb{Z}^n \times \mathbb{T}^n)} =
\Vert f \Vert_{\ell^2(\mathbb{Z}^n)} \Vert g \Vert_{\ell^2(\mathbb{Z}^n)}$. -/
theorem prop2_1_plancherel {n : ℕ} (g f : ell2 n) :
    ‖stftL2 g f‖ = ‖f‖ * ‖g‖ := by
  have h := prop2_1_orthogonality f f g g
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  have hsq : ‖stftL2 g f‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by linarith [mul_pow ‖f‖ ‖g‖ 2]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem prop2_1_plancherel_eLpNorm {n : ℕ} (g f : ell2 n) :
    eLpNorm (stftFun (⇑g) (⇑f)) 2 (phaseMeas n) = ENNReal.ofReal (‖f‖ * ‖g‖) := by
  rw [← prop2_1_plancherel g f, ← eLpNorm_congr_ae (stftL2_ae g f), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp (stftL2 g f)).eLpNorm_lt_top.ne]

/-- **Proposition 2.1 (3), Weak inversion formula** (`main.tex:205-212`):
for every $f, g, \gamma, h \in \ell^2(\mathbb{Z}^n)$ with $\langle \gamma, g \rangle \neq 0$,
reconstructing via $M_w T_m \gamma$ pairs identically with $h$. -/
theorem prop2_1_inversion_weak {n : ℕ} (g γ f h : ell2 n) (hinner : ⟪g, γ⟫_ℂ ≠ 0) :
    (⟪g, γ⟫_ℂ)⁻¹ * (∑' m : Lat n, ∫ w : Torus n,
        stftFun (⇑g) (⇑f) (m, w) * conj (stftFun (⇑γ) (⇑h) (m, w))) =
      ⟪h, f⟫_ℂ := by
  rw [prop2_1_orthogonality_integral f h g γ]
  field_simp [hinner]

private def ell2Single {n : ℕ} (k : Lat n) : ell2 n :=
  ⟨fun j ↦ if j = k then 1 else 0, by
    have h0 : Memℓp (fun j : Lat n ↦ if j = k then (1 : ℂ) else 0) 0 := by
      refine memℓp_zero ?_
      refine (Set.finite_singleton k).subset fun j hj ↦ ?_
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj ⊢
      by_contra hne
      simp [hne] at hj
    exact h0.of_exponent_ge (by norm_num)⟩

@[simp]
private lemma ell2Single_apply {n : ℕ} (k j : Lat n) :
    ell2Single k j = if j = k then 1 else 0 := by
  simp [ell2Single]

/-- **Proposition 2.1 (3), Inversion formula** (`main.tex:186-188`):
for $g, \gamma \in \ell^2(\mathbb{Z}^n)$ with $\langle g, \gamma \rangle \neq 0$ and
$f \in \ell^2(\mathbb{Z}^n)$,
$f(k) = \frac{1}{\langle \gamma, g \rangle_{\ell^2(\mathbb{Z}^n)}} \sum_{m \in \mathbb{Z}^n}
\int_{\mathbb{T}^n} V_g f(m, w) (M_w T_m \gamma)(k)\, dw$. -/
theorem prop2_1_inversion {n : ℕ} (g γ f : ell2 n) (hinner : ⟪g, γ⟫_ℂ ≠ 0) (k : Lat n) :
    (⟪g, γ⟫_ℂ)⁻¹ * (∑' m : Lat n, ∫ w : Torus n,
        stftFun (⇑g) (⇑f) (m, w) * modOp w (transOp m γ) k) =
      f k := by
  have hweak := prop2_1_inversion_weak g γ f (ell2Single k) hinner
  have hinner_k : ⟪ell2Single k, f⟫_ℂ = f k := by
    rw [lp.inner_eq_tsum]
    have hts : (∑' j : Lat n, ⟪ell2Single k j, f j⟫_ℂ) = ⟪ell2Single k k, f k⟫_ℂ := by
      refine tsum_eq_single k fun j hj ↦ ?_
      simp [hj]
    rw [hts]
    simp [RCLike.inner_apply]
  have hstft_k : ∀ (m : Lat n) (w : Torus n),
      conj (stftFun (⇑γ) (⇑(ell2Single k)) (m, w)) = modOp w (transOp m γ) k := by
    intro m w
    rw [stftFun_ell2_eq_inner γ (ell2Single k) m w, inner_conj_symm, lp.inner_eq_tsum]
    have hts : (∑' j : Lat n, ⟪ell2Single k j, modOp w (transOp m γ) j⟫_ℂ) =
        ⟪ell2Single k k, modOp w (transOp m γ) k⟫_ℂ := by
      refine tsum_eq_single k fun j hj ↦ ?_
      simp [hj]
    rw [hts]
    simp [RCLike.inner_apply]
  simpa only [hstft_k, hinner_k] using hweak

end Papers.arxiv_2202_10791

end
