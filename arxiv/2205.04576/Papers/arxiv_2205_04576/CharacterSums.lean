module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import Papers.arxiv_2205_04576.Defs

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import Papers.arxiv_2205_04576.CharacterSumsAux
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv

/-!
# Smooth Twisted von Mangoldt Sums and Quasi-GRH Equivalence (Section 5)

This module formalizes Section 5's main character-sum lemmas:
- Lemma 5.1: the equivalence between
  `DirichletCharacter.QuasiRiemannHypothesis` at $\beta_0 \in [1 / 2, 1)$ for a nonprincipal
  character $\chi$ modulo $q$ and smooth test-function bounds
  $\sum_{n \ge 1} \Lambda(n) \chi(n) B(n / X) \ll_{q, B, \varepsilon} X^{\beta_0 + \varepsilon}$,
  together with its `cutoffX B < X` variant;
- Lemma 5.2: the additive-twist expansion of
  $\sum_{n \ge 1} \Lambda(n) \mathbf{e}(-n m / q) B(n / X)$ with main term
  $\frac{\mu(q)}{\varphi(q)} \sum_{n \ge 1} \Lambda(n) B(n / X)$ under
  `DirichletCharacter.ModQuasiRiemannHypothesis q β₀`.

## Main declarations

- `Papers.arxiv_2205_04576.quasiRiemannHypothesis_iff_forall_testFunction_bound`:
  equivalence of `χ.QuasiRiemannHypothesis β₀` and smooth twisted von Mangoldt bounds for $X \ge 1$.
- `Papers.arxiv_2205_04576.quasiRiemannHypothesis_iff_forall_testFunction_bound_cutoffX`:
  convenience variant of Lemma 5.1 quantified over `cutoffX B < X`.
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_fourierChar_sub_moebius_le`:
  additive-twist von Mangoldt asymptotic modulo $q$ under `ModQuasiRiemannHypothesis q β₀`.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 5 (lines 741–877):
  - Lemma 5.1 (lines 757–788):
    `quasiRiemannHypothesis_iff_forall_testFunction_bound`,
    `quasiRiemannHypothesis_iff_forall_testFunction_bound_cutoffX`.
  - Lemma 5.2 (lines 790–820):
    `exists_norm_vonMangoldt_fourierChar_sub_moebius_le`.
  - Equations `(5.3)`–`(5.4)` and line 868 (lines 838–870):
    proved in `CharacterSumsAux` (`sum_conj_dirichletCharacter_coprime_eq_zero`,
    `primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar`).

## Formalization notes

- In the proof of Lemma 5.1 (line 784), the displayed real inequality
  $\sum_{X/2 < n \le X} \Lambda(n) \chi(n) B(n/X) \le \sum_{n \ge 1} \Lambda(n) \chi(n) B(n/X)$ is
  written as if $\chi(n)$ were real and nonnegative; here direction `(ii) → (i)` is proved directly
  for arbitrary complex nonprincipal characters via Mellin inversion and analytic continuation.
-/

public section

namespace Papers.arxiv_2205_04576

open AddChar Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Distributions LSeries.notation

/-! ### 1. Mellin Inversion and Direction `(ii) → (i)` of Lemma 5.1 -/

private lemma differentiableOn_mellin_testFunction
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    DifferentiableOn ℂ (mellin (B : ℝ → ℂ)) Set.univ := by
  intro s _
  obtain ⟨a, b, ha_pos, _, hsupp⟩ := exists_Icc_tsupport_subset B
  have hloc : LocallyIntegrableOn (B : ℝ → ℂ) (Set.Ioi 0) :=
    B.continuous.locallyIntegrable.locallyIntegrableOn _
  have htop : (B : ℝ → ℂ) =O[atTop] (· ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_gt_atTop b] with t ht
    have hnot : t ∉ tsupport (B : ℝ → ℂ) := fun hmem ↦ not_le.mpr ht (hsupp hmem).2
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hbot : (B : ℝ → ℂ) =O[𝓝[>] 0] (· ^ (-(s.re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT ha_pos] with t ht
    have hnot : t ∉ tsupport (B : ℝ → ℂ) := fun hmem ↦ not_le.mpr ht.2 (hsupp hmem).1
    simp [image_eq_zero_of_notMem_tsupport hnot]
  exact (mellin_differentiableAt_of_isBigO_rpow hloc htop (by linarith) hbot
    (by linarith)).differentiableWithinAt

private lemma mellin_bumpIoi_twist_ne_zero (ρ : ℂ) :
    mellin (testFunctionMulCpow bumpIoi (-(ρ.im : ℂ) * Complex.I) : ℝ → ℂ) ρ ≠ 0 := by
  let B_ρ := testFunctionMulCpow bumpIoi (-(ρ.im : ℂ) * Complex.I)
  have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 1) • (B_ρ t : ℂ))
      (fun t : ℝ ↦ (((bumpIoi t).re * t ^ (ρ.re - 1) : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    dsimp only [B_ρ]
    rw [smul_eq_mul, testFunctionMulCpow_apply, bumpIoi_eq_ofReal_re t,
      mul_comm ((bumpIoi t).re : ℂ), ← mul_assoc, ← Complex.cpow_add _ _ ht_ne]
    have hexp : ρ - 1 + -(ρ.im : ℂ) * Complex.I = ((ρ.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hexp, ← Complex.ofReal_cpow ht_pos.le, mul_comm, Complex.ofReal_mul]
    simp
  have hmellin : mellin (B_ρ : ℝ → ℂ) ρ =
      ((∫ t : ℝ in Set.Ioi 0, (bumpIoi t).re * t ^ (ρ.re - 1) : ℝ) : ℂ) := by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq]
    exact integral_ofReal
  rw [hmellin, ne_eq, Complex.ofReal_eq_zero]
  let f : ℝ → ℝ := fun t ↦ (bumpIoi t).re * t ^ (ρ.re - 1)
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    (Complex.continuous_re.comp bumpIoi.continuous).continuousOn.mul
      (continuousOn_of_forall_continuousAt fun t ht ↦
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht)))
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 2) (b := 4)) ?_
    intro t ht
    rw [Function.mem_support] at ht
    have hne : bumpIoi t ≠ 0 := fun h0 ↦ ht (by dsimp only [f]; rw [h0, zero_re, zero_mul])
    exact tsupport_bumpIoi_subset (subset_tsupport _ hne)
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have hsub_supp : Function.support f ⊆ Set.Icc 2 4 := fun t ht ↦ by
      have hne : bumpIoi t ≠ 0 := fun h0 ↦ ht (by dsimp only [f]; rw [h0, zero_re, zero_mul])
      exact tsupport_bumpIoi_subset (subset_tsupport _ hne)
    have hcont_all : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : 0 < t
      · exact hf_cont.continuousAt (isOpen_Ioi.mem_nhds ht)
      · have hzero : f =ᶠ[𝓝 t] 0 := by
          filter_upwards [isOpen_Iio.mem_nhds (by linarith : t < 1)] with x hx
          by_contra hfx
          have hx_mem := hsub_supp hfx
          linarith [hx_mem.1, Set.mem_Iio.mp hx]
        exact continuousAt_const.congr hzero.symm
    exact (hcont_all.integrable_of_hasCompactSupport hf_cs).integrableOn
  have hf_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), 0 ≤ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (bumpIoi_re_nonneg t) (Real.rpow_nonneg (le_of_lt ht) _)
  have hsub_Icc : Set.Icc (5 / 2 : ℝ) (7 / 2) ⊆ Set.Ioi 0 := fun t ht ↦ by
    simp only [Set.mem_Ioi]; linarith [ht.1]
  have hmono : ∫ t in Set.Icc (5 / 2 : ℝ) (7 / 2), f t ≤ ∫ t in Set.Ioi 0, f t :=
    setIntegral_mono_set hf_int hf_nn (Eventually.of_forall hsub_Icc)
  let m_min : ℝ := min ((5 / 2 : ℝ) ^ (ρ.re - 1)) ((7 / 2 : ℝ) ^ (ρ.re - 1))
  have hm_pos : 0 < m_min := lt_min (by positivity) (by positivity)
  have hlow_Icc : ∀ t ∈ Set.Icc (5 / 2 : ℝ) (7 / 2), m_min ≤ f t := by
    intro t ht
    dsimp only [f]
    rw [bumpIoi_re_eq_one_of_mem_Icc ht, one_mul]
    rcases le_or_gt 0 (ρ.re - 1) with hexp | hexp
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) ht.1 hexp)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 hexp.le)
  have hint_Icc : m_min ≤ ∫ t in Set.Icc (5 / 2 : ℝ) (7 / 2), f t := by
    have hconst : ∫ _t in Set.Icc (5 / 2 : ℝ) (7 / 2), m_min = m_min := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
      norm_num
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp)) (hf_int.mono_set hsub_Icc)
      measurableSet_Icc hlow_Icc
  linarith

private lemma integrableOn_Ioi_testFunction_div_cpow
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)}
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc 2 4) {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    IntegrableOn (fun X : ℝ ↦ B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)) (Set.Ioi (0 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let g : ℝ → ℂ := fun X ↦ B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)
  have hsupp_g : Function.support g ⊆ Set.Icc ((n : ℝ) / 4) ((n : ℝ) / 2) := by
    intro X hX
    rw [Function.mem_support] at hX
    have hBne : B ((n : ℝ) / X) ≠ 0 := fun h0 ↦ hX (by dsimp only [g]; rw [h0, zero_mul])
    have hmem := hsupp (subset_tsupport (B : ℝ → ℂ) hBne)
    have hX_pos : 0 < X := by
      by_contra hle
      push Not at hle
      have : (n : ℝ) / X ≤ 0 := div_nonpos_of_nonneg_of_nonpos hn_pos.le hle
      linarith [hmem.1]
    exact ⟨(div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        (by linarith [(div_le_iff₀ hX_pos).mp hmem.2]),
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        (by linarith [(le_div_iff₀ hX_pos).mp hmem.1])⟩
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro X
    by_cases hX : 0 < X
    · exact (B.continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hX.ne')).mul
        (Complex.continuousAt_ofReal_cpow_const X (-s - 1) (Or.inr hX.ne'))
    · have hzero : g =ᶠ[𝓝 X] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds (by linarith : X < (n : ℝ) / 4)] with y hy
        by_contra hgy
        have hy_mem := hsupp_g hgy
        linarith [hy_mem.1, Set.mem_Iio.mp hy]
      exact continuousAt_const.congr hzero.symm
  exact (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_g)).integrableOn

private lemma setIntegral_Ioi_testFunction_div_cpow_eq_mellin
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)}
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc 2 4) {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)) =
      (n : ℂ) ^ (-s) * mellin (B : ℝ → ℂ) s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let g : ℝ → ℂ := fun X ↦ B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)
  have hint_all : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_testFunction_div_cpow hsupp hn s
  have heq_quarter :
      (∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), g X) = ∫ X : ℝ in Set.Ioi (0 : ℝ), g X := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (1 / 4) ∪ Set.Ioi (1 / 4) :=
      (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 4)) (Set.Ioi (1 / 4)) :=
      Set.Ioc_disjoint_Ioi le_rfl
    have hzero_Ioc : ∫ X : ℝ in Set.Ioc (0 : ℝ) (1 / 4), g X = 0 := by
      have hae : ∀ᵐ X : ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) (1 / 4)), g X = 0 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with X hX
        have hgt4 : 4 < (n : ℝ) / X := (lt_div_iff₀ hX.1).mpr (by linarith [hX.2])
        have hnot : (n : ℝ) / X ∉ tsupport (B : ℝ → ℂ) := fun hmem ↦
          not_le.mpr hgt4 (hsupp hmem).2
        dsimp only [g]
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      exact integral_eq_zero_of_ae hae
    have hunion :
        (∫ X : ℝ in Set.Ioc (0 : ℝ) (1 / 4) ∪ Set.Ioi (1 / 4), g X) =
          (∫ X : ℝ in Set.Ioc (0 : ℝ) (1 / 4), g X) + ∫ X : ℝ in Set.Ioi (1 / 4), g X :=
      setIntegral_union hdisj measurableSet_Ioi
        (hint_all.mono_set (by rw [hsplit]; exact subset_union_left))
        (hint_all.mono_set (by rw [hsplit]; exact subset_union_right))
    rw [← hsplit, hzero_Ioc, zero_add] at hunion
    exact hunion.symm
  change (∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), g X) = _
  rw [heq_quarter]
  have hmellin_eq :
      (∫ X : ℝ in Set.Ioi (0 : ℝ), g X) =
        mellin (fun X : ℝ ↦ B ((n : ℝ) * X⁻¹)) (-s) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun X _ ↦ ?_
    dsimp only [g]
    rw [smul_eq_mul, mul_comm, div_eq_mul_inv]
  rw [hmellin_eq]
  have hcomp :
      mellin (fun X : ℝ ↦ B ((n : ℝ) * X⁻¹)) (-s) =
        mellin (fun u : ℝ ↦ B ((n : ℝ) * u)) s := by
    simpa only [neg_neg] using mellin_comp_inv (fun u : ℝ ↦ B ((n : ℝ) * u)) (-s)
  rw [hcomp, mellin_comp_mul_left (B : ℝ → ℂ) s hn_pos, smul_eq_mul, Complex.ofReal_natCast]

private lemma norm_setIntegral_Ioi_testFunction_div_cpow_le
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)}
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc 2 4) {M : ℝ}
    (hM : ∀ u : ℝ, ‖B u‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), ‖B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖ ≤
      M * (∫ t : ℝ in Set.Icc (2 : ℝ) 4, t ^ (s.re - 1)) * (n : ℝ) ^ (-s.re) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_nn : 0 ≤ M := (norm_nonneg (B 0)).trans (hM 0)
  have hbound :
      ∀ X ∈ Set.Ioi (1 / 4 : ℝ),
        ‖B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖ ≤
          M * ((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
            X ^ (-s.re - 1)) := by
    intro X hX
    have hX_pos : 0 < X := lt_trans (by norm_num) hX
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    simp only [sub_re, neg_re, one_re]
    by_cases hmem : (n : ℝ) / X ∈ Set.Icc (2 : ℝ) 4
    · rw [Set.indicator_of_mem hmem, one_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (Real.rpow_nonneg hX_pos.le _)
    · have hnot : (n : ℝ) / X ∉ tsupport (B : ℝ → ℂ) := fun hm ↦ hmem (hsupp hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero, zero_mul, Set.indicator_of_notMem hmem,
        zero_mul, mul_zero]
  have hint_ind :
      IntegrableOn
        (fun X : ℝ ↦ (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
          X ^ (-s.re - 1))
        (Set.Ioi (0 : ℝ)) := by
    have hsub :
        Set.Icc ((n : ℝ) / 4) ((n : ℝ) / 2) ⊆ Set.Ioi (0 : ℝ) := fun X hX ↦
      lt_of_lt_of_le (by positivity) hX.1
    have heq_ind :
        EqOn
          (fun X : ℝ ↦ (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
            X ^ (-s.re - 1))
          ((Set.Icc ((n : ℝ) / 4) ((n : ℝ) / 2)).indicator (fun X : ℝ ↦ X ^ (-s.re - 1)))
          (Set.Ioi (0 : ℝ)) := by
      intro X hX
      dsimp only
      have hX_pos : 0 < X := hX
      have hiff : (n : ℝ) / X ∈ Set.Icc (2 : ℝ) 4 ↔ X ∈ Set.Icc ((n : ℝ) / 4) ((n : ℝ) / 2) := by
        simp only [Set.mem_Icc, le_div_iff₀ hX_pos, div_le_iff₀ hX_pos,
          div_le_iff₀ (by norm_num : (0 : ℝ) < 4), le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      by_cases hm : X ∈ Set.Icc ((n : ℝ) / 4) ((n : ℝ) / 2)
      · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm, one_mul]
      · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm, zero_mul]
    rw [integrableOn_congr_fun heq_ind measurableSet_Ioi,
      integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet, Set.inter_eq_left.mpr hsub]
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_of_forall_continuousAt fun X hX ↦
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (hsub hX).ne')
  have hint_lhs :
      IntegrableOn (fun X : ℝ ↦ ‖B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖) (Set.Ioi (1 / 4 : ℝ)) :=
    ((integrableOn_Ioi_testFunction_div_cpow hsupp hn s).mono_set
      (Ioi_subset_Ioi (by norm_num))).norm
  have hint_rhs :
      IntegrableOn
        (fun X : ℝ ↦ M * ((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
          X ^ (-s.re - 1)))
        (Set.Ioi (1 / 4 : ℝ)) :=
    (hint_ind.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul M
  have h1 :
      ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), ‖B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖ ≤
        M * ∫ X : ℝ in Set.Ioi (0 : ℝ),
          (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) * X ^ (-s.re - 1) := by
    calc
      ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), ‖B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖
        ≤ ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ),
            M * ((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
              X ^ (-s.re - 1)) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hbound
      _ = M * ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ),
            (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
              X ^ (-s.re - 1) := integral_const_mul _ _
      _ ≤ M * ∫ X : ℝ in Set.Ioi (0 : ℝ),
            (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
              X ^ (-s.re - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          refine setIntegral_mono_set hint_ind ?_
            (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
          refine mul_nonneg ?_ (Real.rpow_nonneg hX.le _)
          by_cases hm : (n : ℝ) / X ∈ Set.Icc (2 : ℝ) 4
          · rw [Set.indicator_of_mem hm]; norm_num
          · rw [Set.indicator_of_notMem hm]
  have heval_ind :
      ∫ X : ℝ in Set.Ioi (0 : ℝ),
          (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) * X ^ (-s.re - 1) =
        (∫ t : ℝ in Set.Icc (2 : ℝ) 4, t ^ (s.re - 1)) * (n : ℝ) ^ (-s.re) := by
    have hcomplex :
        ((∫ X : ℝ in Set.Ioi (0 : ℝ),
            (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
              X ^ (-s.re - 1) : ℝ) : ℂ) =
          mellin
            (fun u : ℝ ↦ ((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) * u) : ℂ))
            (s.re : ℂ) := by
      have hm := mellin_comp_inv
        (fun u : ℝ ↦ ((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) * u) : ℂ))
        (-(s.re : ℂ))
      rw [neg_neg] at hm
      rw [← hm, mellin]
      calc
        ((∫ X : ℝ in Set.Ioi (0 : ℝ),
            (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
              X ^ (-s.re - 1) : ℝ) : ℂ)
          = ∫ X : ℝ in Set.Ioi (0 : ℝ),
              (((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((n : ℝ) / X) *
                X ^ (-s.re - 1) : ℝ) : ℂ) := integral_ofReal.symm
        _ = ∫ X : ℝ in Set.Ioi (0 : ℝ),
              (X : ℂ) ^ (-(s.re : ℂ) - 1) •
                (Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ ((1 : ℝ) : ℂ)) ((n : ℝ) * X⁻¹) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun X hX ↦ ?_
              rw [smul_eq_mul, mul_comm, div_eq_mul_inv, Complex.ofReal_mul]
              congr 1
              · rw [show (-(s.re : ℂ) - 1) = ((-s.re - 1 : ℝ) : ℂ) by push_cast; ring,
                  Complex.ofReal_cpow hX.le]
              · by_cases hmem : (n : ℝ) * X⁻¹ ∈ Set.Icc (2 : ℝ) 4 <;> simp [hmem]
    rw [mellin_comp_mul_left _ (s.re : ℂ) hn_pos, smul_eq_mul] at hcomplex
    have hm_ind :
        mellin (fun u : ℝ ↦ ((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) u : ℂ))
            (s.re : ℂ) =
          ((∫ t : ℝ in Set.Icc (2 : ℝ) 4, t ^ (s.re - 1) : ℝ) : ℂ) := by
      rw [mellin]
      have hsub : Set.Icc (2 : ℝ) 4 ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ by
        simp only [Set.mem_Ioi]; linarith [ht.1]
      calc
        ∫ t : ℝ in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ ((s.re : ℂ) - 1) •
              ((Set.Icc (2 : ℝ) 4).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℂ)
          = ∫ t : ℝ in Set.Ioi (0 : ℝ),
              (Set.Icc (2 : ℝ) 4).indicator (fun t : ℝ ↦ ((t ^ (s.re - 1) : ℝ) : ℂ)) t := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            by_cases hm : t ∈ Set.Icc (2 : ℝ) 4
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, smul_eq_mul, Complex.ofReal_one,
                mul_one, show ((s.re : ℂ) - 1) = ((s.re - 1 : ℝ) : ℂ) by push_cast; ring,
                Complex.ofReal_cpow ht.le]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, smul_zero]
        _ = ∫ t : ℝ in Set.Icc (2 : ℝ) 4, ((t ^ (s.re - 1) : ℝ) : ℂ) := by
            rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
        _ = ((∫ t : ℝ in Set.Icc (2 : ℝ) 4, t ^ (s.re - 1) : ℝ) : ℂ) := integral_ofReal
    rw [hm_ind] at hcomplex
    have hpow_n : ((n : ℝ) : ℂ) ^ (-(s.re : ℂ)) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    rw [hpow_n, mul_comm, ← Complex.ofReal_mul] at hcomplex
    exact Complex.ofReal_injective hcomplex
  calc
    ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), ‖B ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖
      ≤ M * ((∫ t : ℝ in Set.Icc (2 : ℝ) 4, t ^ (s.re - 1)) * (n : ℝ) ^ (-s.re)) := by
        rwa [← heval_ind]
    _ = M * (∫ t : ℝ in Set.Icc (2 : ℝ) 4, t ^ (s.re - 1)) * (n : ℝ) ^ (-s.re) := by ring

private lemma continuousOn_sum_vonMangoldt_chi_testFunction_Ioi
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)}
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc 2 4) :
    ContinuousOn
      (fun X : ℝ ↦ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X))
      (Set.Ioi (0 : ℝ)) := by
  intro X₀ hX₀
  let N : ℕ := ⌊4 * (X₀ + 1)⌋₊ + 2
  have hX₀_pos : 0 < X₀ := hX₀
  have hopen : Set.Ioo (X₀ / 2) (X₀ + 1) ∈ 𝓝 X₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hev :
      (fun X : ℝ ↦ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X))
        =ᶠ[𝓝 X₀]
      (fun X : ℝ ↦ ∑ n ∈ Finset.Ico 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) := by
    filter_upwards [hopen] with X hX
    have hX_pos : 0 < X := lt_trans (by positivity) hX.1
    have hN : 4 * X < (N : ℝ) := by
      dsimp only [N]
      push_cast
      linarith [Nat.lt_floor_add_one (4 * (X₀ + 1)), hX.2]
    exact tsum_mul_testFunction_eq_sum_Ico
      (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
      (by simp) (hsupp.trans fun _ hu ↦ hu.2) hX_pos hN
  have hcont_fin :
      ContinuousAt
        (fun X : ℝ ↦ ∑ n ∈ Finset.Ico 1 N,
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) X₀ := by
    have hsum_cont : ∀ s : Finset ℕ,
        ContinuousAt
          (fun X : ℝ ↦ ∑ n ∈ s,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) X₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using continuousAt_const
      | insert a s ha ih =>
        have hterm : ContinuousAt
            (fun X : ℝ ↦ (ArithmeticFunction.vonMangoldt a : ℂ) * χ a * B ((a : ℝ) / X)) X₀ :=
          continuousAt_const.mul
            (B.continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hX₀_pos.ne'))
        have heq_f :
            (fun X : ℝ ↦ ∑ n ∈ insert a s,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) =
              fun X : ℝ ↦ ((ArithmeticFunction.vonMangoldt a : ℂ) * χ a * B ((a : ℝ) / X)) +
                ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X) := by
          ext X
          exact Finset.sum_insert ha
        rw [heq_f]
        exact hterm.add ih
    exact hsum_cont (Finset.Ico 1 N)
  exact (hcont_fin.congr hev.symm).continuousWithinAt

private lemma exists_norm_sum_vonMangoldt_chi_testFunction_le_Icc
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {a b : ℝ} (ha : 0 < a) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ X ∈ Set.Icc a b,
      ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)‖ ≤ M₀ := by
  obtain ⟨_, bB, _, _, hsupp⟩ := exists_Icc_tsupport_subset B
  let b₁ : ℝ := max b 1
  have hB_bdd : ∃ MB : ℝ, 0 ≤ MB ∧ ∀ u : ℝ, ‖B u‖ ≤ MB := by
    obtain ⟨MB, hMB⟩ := B.continuous.bounded_above_of_compact_support B.hasCompactSupport
    exact ⟨max 0 MB, le_max_left _ _, fun u ↦ (hMB u).trans (le_max_right _ _)⟩
  obtain ⟨MB, hMB_nn, hMB⟩ := hB_bdd
  let N : ℕ := ⌊max 1 bB * b₁⌋₊ + 2
  refine ⟨∑ n ∈ Finset.Ico 1 N, ArithmeticFunction.vonMangoldt n * MB,
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hMB_nn,
    fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le ha hX.1
  have hX_le : X ≤ b₁ := hX.2.trans (le_max_left _ _)
  have hb_supp : tsupport (B : ℝ → ℂ) ⊆ Set.Iic (max 1 bB) :=
    hsupp.trans fun _ hu ↦ hu.2.trans (le_max_right _ _)
  have hN : max 1 bB * X < (N : ℝ) := by
    dsimp only [N]
    push_cast
    have hmul : max 1 bB * X ≤ max 1 bB * b₁ :=
      mul_le_mul_of_nonneg_left hX_le (le_trans zero_le_one (le_max_left _ _))
    linarith [Nat.lt_floor_add_one (max 1 bB * b₁)]
  rw [tsum_mul_testFunction_eq_sum_Ico
    (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) (by simp) hb_supp hX_pos hN]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    ArithmeticFunction.vonMangoldt n * ‖χ n‖ * ‖B ((n : ℝ) / X)‖
      ≤ ArithmeticFunction.vonMangoldt n * 1 * MB := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (χ.norm_le_one n)
          ArithmeticFunction.vonMangoldt_nonneg) (hMB _) (norm_nonneg _)
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg zero_le_one)
    _ = ArithmeticFunction.vonMangoldt n * MB := by ring

private lemma quasiRiemannHypothesis_of_forall_testFunction_bound
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β₀ : ℝ}
    (hbound : ∀ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
        ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)‖ ≤
          C * X ^ (β₀ + ε)) :
    χ.QuasiRiemannHypothesis β₀ := by
  rw [DirichletCharacter.quasiRiemannHypothesis_iff_of_ne_one hχ]
  intro ρ hρ_re hLρ
  let B_ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) :=
    testFunctionMulCpow bumpIoi (-(ρ.im : ℂ) * Complex.I)
  have hsupp_Bρ : tsupport (B_ρ : ℝ → ℂ) ⊆ Set.Icc 2 4 :=
    (tsupport_testFunctionMulCpow_subset bumpIoi _).trans tsupport_bumpIoi_subset
  have hBρ_mellin_ne : mellin (B_ρ : ℝ → ℂ) ρ ≠ 0 := mellin_bumpIoi_twist_ne_zero ρ
  let S : ℝ → ℂ := fun X ↦
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B_ρ ((n : ℝ) / X)
  let F : ℂ → ℂ := fun s ↦ ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), S X * (X : ℂ) ^ (-s - 1)
  have hS_cont : ContinuousOn S (Set.Ioi (0 : ℝ)) :=
    continuousOn_sum_vonMangoldt_chi_testFunction_Ioi χ hsupp_Bρ
  have hS_meas : AEStronglyMeasurable S (volume.restrict (Set.Ioi (1 / 4 : ℝ))) :=
    (hS_cont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    exists_norm_sum_vonMangoldt_chi_testFunction_le_Icc χ B_ρ (a := 1 / 4) (b := 1) (by norm_num)
  have hS_bd_all : ∀ {ε : ℝ}, 0 < ε →
      ∃ C' : ℝ, 0 < C' ∧ ∀ X ∈ Set.Ioi (1 / 4 : ℝ), ‖S X‖ ≤ C' * X ^ (β₀ + ε) := by
    intro ε hε
    obtain ⟨C, hC_pos, hC⟩ := hbound B_ρ hε
    let m_q : ℝ := min ((1 / 4 : ℝ) ^ (β₀ + ε)) 1
    have hm_q_pos : 0 < m_q := lt_min (by positivity) zero_lt_one
    refine ⟨max C (M₀ / m_q + 1), by positivity, fun X hX ↦ ?_⟩
    have hX_pos : 0 < X := lt_trans (by norm_num) hX
    have hXpow_nn : 0 ≤ X ^ (β₀ + ε) := Real.rpow_nonneg hX_pos.le _
    rcases lt_or_ge X 1 with hX1 | hX1
    · have hX_mem : X ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨le_of_lt hX, le_of_lt hX1⟩
      have hpow_ge : m_q ≤ X ^ (β₀ + ε) := by
        rcases le_or_gt 0 (β₀ + ε) with hexp | hexp
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) (le_of_lt hX) hexp)
        · have h1 : (1 : ℝ) ≤ X ^ (β₀ + ε) := by
            simpa only [Real.one_rpow] using
              Real.rpow_le_rpow_of_nonpos hX_pos (le_of_lt hX1) hexp.le
          exact (min_le_right _ _).trans h1
      calc
        ‖S X‖ ≤ M₀ := hM₀ X hX_mem
        _ = (M₀ / m_q) * m_q := by field_simp [hm_q_pos.ne']
        _ ≤ (M₀ / m_q + 1) * X ^ (β₀ + ε) :=
            mul_le_mul (by linarith) hpow_ge hm_q_pos.le (by positivity)
        _ ≤ max C (M₀ / m_q + 1) * X ^ (β₀ + ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hXpow_nn
    · exact (hC X hX1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpow_nn)
  -- Step 1: F is holomorphic on U = {s | β₀ < s.re}.
  let U : Set ℂ := {s : ℂ | β₀ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_gt β₀).isPreconnected
  have hF_diff : DifferentiableOn ℂ F U := by
    intro s₀ hs₀
    have hs₀_gt : β₀ < s₀.re := hs₀
    let r : ℝ := (s₀.re - β₀) / 4
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    obtain ⟨C', hC'_pos, hC'⟩ := hS_bd_all hr_pos
    let μ := volume.restrict (Set.Ioi (1 / 4 : ℝ))
    let Φ : ℂ → ℝ → ℂ := fun s X ↦ S X * (X : ℂ) ^ (-s - 1)
    let Φ' : ℂ → ℝ → ℂ := fun s X ↦ S X * (-(Real.log X : ℂ) * (X : ℂ) ^ (-s - 1))
    let K_q : ℝ := max 1 ((1 / 4 : ℝ) ^ (-(3 * r)))
    have hKq_ge1 : 1 ≤ K_q := le_max_left _ _
    have hKq_pos : 0 < K_q := lt_of_lt_of_le zero_lt_one hKq_ge1
    let bound : ℝ → ℝ := fun X ↦
      C' * K_q * (|Real.log (1 / 4 : ℝ)| + (1 / r) * X ^ r) * X ^ (-(1 + 2 * r))
    have hlog_le : ∀ X ∈ Set.Ioi (1 / 4 : ℝ),
        |Real.log X| ≤ |Real.log (1 / 4 : ℝ)| + (1 / r) * X ^ r := by
      intro X hX
      have hX_pos : 0 < X := lt_trans (by norm_num) hX
      rcases le_or_gt 1 X with h1X | hX1
      · rw [abs_of_nonneg (Real.log_nonneg h1X)]
        have h1 : Real.log (X ^ r) ≤ X ^ r := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos r)]
        rw [Real.log_rpow hX_pos] at h1
        have h2 : Real.log X ≤ (1 / r) * X ^ r := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hr_pos]
          linarith
        linarith [abs_nonneg (Real.log (1 / 4 : ℝ))]
      · rw [abs_of_nonpos (Real.log_nonpos hX_pos.le hX1.le)]
        have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log X :=
          Real.log_le_log (by norm_num) (le_of_lt hX)
        have h2 : -Real.log X ≤ |Real.log (1 / 4 : ℝ)| := by
          linarith [neg_le_abs (Real.log (1 / 4 : ℝ))]
        have h3 : 0 ≤ (1 / r) * X ^ r := by positivity
        linarith
    have hΦ_meas : ∀ s : ℂ, AEStronglyMeasurable (Φ s) μ := fun s ↦
      hS_meas.mul ((continuousOn_of_forall_continuousAt fun X hX ↦
        Complex.continuousAt_ofReal_cpow_const X (-s - 1)
          (Or.inr (lt_trans (by norm_num) hX).ne')).aestronglyMeasurable measurableSet_Ioi)
    have hΦ'_meas : AEStronglyMeasurable (Φ' s₀) μ := by
      refine hS_meas.mul
        ((ContinuousOn.neg ?_).mul ?_ |>.aestronglyMeasurable measurableSet_Ioi)
      · exact Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun X hX ↦ (lt_trans (by norm_num) hX).ne')
      · exact continuousOn_of_forall_continuousAt fun X hX ↦
          Complex.continuousAt_ofReal_cpow_const X (-s₀ - 1)
            (Or.inr (lt_trans (by norm_num) hX).ne')
    have hΦ_int : Integrable (Φ s₀) μ := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -(1 + 3 * r)) (c := 1 / 4) (by linarith)
        (by norm_num) |>.const_mul C').mono' (hΦ_meas s₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
      have hX_pos : 0 < X := lt_trans (by norm_num) hX
      dsimp only [Φ]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      simp only [sub_re, neg_re, one_re]
      calc
        ‖S X‖ * X ^ (-s₀.re - 1)
          ≤ (C' * X ^ (β₀ + r)) * X ^ (-s₀.re - 1) :=
            mul_le_mul_of_nonneg_right (hC' X hX) (Real.rpow_nonneg hX_pos.le _)
        _ = C' * (X ^ (β₀ + r) * X ^ (-s₀.re - 1)) := by ring
        _ = C' * X ^ (-(1 + 3 * r)) := by
            rw [← Real.rpow_add hX_pos]
            congr 2
            dsimp only [r]
            ring
    have hbound_int : Integrable bound μ := by
      have h1 : IntegrableOn
          (fun X : ℝ ↦ C' * K_q * |Real.log (1 / 4 : ℝ)| * X ^ (-(1 + 2 * r)))
          (Set.Ioi (1 / 4 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
      have h2 : IntegrableOn
          (fun X : ℝ ↦ C' * K_q * (1 / r) * X ^ (-(1 + r)))
          (Set.Ioi (1 / 4 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
      refine (h1.add h2).congr_fun (fun X hX ↦ ?_) measurableSet_Ioi
      have hX_pos : 0 < X := lt_trans (by norm_num) hX
      dsimp only [bound]
      have hexp : X ^ r * X ^ (-(1 + 2 * r)) = X ^ (-(1 + r)) := by
        rw [← Real.rpow_add hX_pos]
        congr 1
        ring
      calc
        C' * K_q * |Real.log (1 / 4 : ℝ)| * X ^ (-(1 + 2 * r)) +
            C' * K_q * (1 / r) * X ^ (-(1 + r))
          = C' * K_q * |Real.log (1 / 4 : ℝ)| * X ^ (-(1 + 2 * r)) +
              C' * K_q * (1 / r) * (X ^ r * X ^ (-(1 + 2 * r))) := by rw [hexp]
        _ = C' * K_q * (|Real.log (1 / 4 : ℝ)| + 1 / r * X ^ r) * X ^ (-(1 + 2 * r)) := by ring
    have hΦ'_bound : ∀ᵐ X ∂μ, ∀ s ∈ Metric.ball s₀ r, ‖Φ' s X‖ ≤ bound X := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX s hs
      have hX_pos : 0 < X := lt_trans (by norm_num) hX
      have hdist : |s.re - s₀.re| < r := by
        have hre := Complex.abs_re_le_norm (s - s₀)
        rw [Complex.sub_re] at hre
        have hnorm : ‖s - s₀‖ < r := by
          rw [← dist_eq_norm]
          exact Metric.mem_ball.mp hs
        exact hre.trans_lt hnorm
      have hs_lo : β₀ + 3 * r < s.re := by
        have := (abs_lt.mp hdist).1
        dsimp only [r] at this ⊢
        linarith
      have hs_hi : s.re < β₀ + 5 * r := by
        have := (abs_lt.mp hdist).2
        dsimp only [r] at this ⊢
        linarith
      have hpow_le : X ^ (β₀ + r + (-s.re - 1)) ≤ K_q * X ^ (-(1 + 2 * r)) := by
        have hdiff_eq :
            X ^ (β₀ + r + (-s.re - 1)) =
              X ^ (β₀ + 3 * r - s.re) * X ^ (-(1 + 2 * r)) := by
          rw [← Real.rpow_add hX_pos]
          congr 1
          ring
        rw [hdiff_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
        rcases le_or_gt 1 X with h1X | hX1
        · exact (Real.rpow_le_one_of_one_le_of_nonpos h1X (by linarith)).trans hKq_ge1
        · have hstep1 : X ^ (β₀ + 3 * r - s.re) ≤ X ^ (-(3 * r)) := by
            have he1 : -(3 * r) ≤ β₀ + 3 * r - s.re := by linarith
            exact Real.rpow_le_rpow_of_exponent_ge hX_pos hX1.le he1
          have hstep2 : X ^ (-(3 * r)) ≤ (1 / 4 : ℝ) ^ (-(3 * r)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt hX) (by linarith)
          exact (hstep1.trans hstep2).trans (le_max_right _ _)
      dsimp only [Φ', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      simp only [sub_re, neg_re, one_re]
      calc
        ‖S X‖ * (|Real.log X| * X ^ (-s.re - 1))
          ≤ (C' * X ^ (β₀ + r)) * (|Real.log X| * X ^ (-s.re - 1)) :=
            mul_le_mul_of_nonneg_right (hC' X hX) (by positivity)
        _ = C' * |Real.log X| * (X ^ (β₀ + r) * X ^ (-s.re - 1)) := by ring
        _ = C' * |Real.log X| * X ^ (β₀ + r + (-s.re - 1)) := by rw [← Real.rpow_add hX_pos]
        _ ≤ C' * (|Real.log (1 / 4 : ℝ)| + (1 / r) * X ^ r) *
              (K_q * X ^ (-(1 + 2 * r))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hlog_le X hX) hC'_pos.le)
              hpow_le (Real.rpow_nonneg hX_pos.le _) (by positivity)
        _ = C' * K_q * (|Real.log (1 / 4 : ℝ)| + 1 / r * X ^ r) * X ^ (-(1 + 2 * r)) := by ring
    have hΦ_diff : ∀ᵐ X ∂μ, ∀ s ∈ Metric.ball s₀ r, HasDerivAt (Φ · X) (Φ' s X) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX s _
      have hX_pos : 0 < X := lt_trans (by norm_num) hX
      have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      have hinner : HasDerivAt (fun z : ℂ ↦ -z - 1) (-1) s :=
        (hasDerivAt_id s).neg.sub_const 1
      have hcpow :
          HasDerivAt (fun z : ℂ ↦ (X : ℂ) ^ (-z - 1))
            ((X : ℂ) ^ (-s - 1) * Complex.log (X : ℂ) * (-1)) s :=
        hinner.const_cpow (Or.inl hX_ne)
      have hsimp :
          (X : ℂ) ^ (-s - 1) * Complex.log (X : ℂ) * (-1) =
            -(Real.log X : ℂ) * (X : ℂ) ^ (-s - 1) := by
        rw [← Complex.ofReal_log hX_pos.le]
        ring
      rw [hsimp] at hcpow
      exact hcpow.const_mul (S X)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ hr_pos)
      (Eventually.of_forall hΦ_meas) hΦ_int hΦ'_meas hΦ'_bound hbound_int hΦ_diff
    exact hderiv.2.differentiableAt.differentiableWithinAt
  -- Step 2: On Re(s) > 1, F(s) * L(s, χ) = -L'(s, χ) * mellin B_ρ s.
  have hF_eq_right : ∀ s : ℂ, 1 < s.re →
      F s * χ.LFunction s = -(deriv χ.LFunction s) * mellin (B_ρ : ℝ → ℂ) s := by
    intro s hs
    obtain ⟨MB, hMB⟩ := B_ρ.continuous.bounded_above_of_compact_support B_ρ.hasCompactSupport
    let M : ℝ := max 0 MB
    have hM : ∀ u : ℝ, ‖B_ρ u‖ ≤ M := fun u ↦ (hMB u).trans (le_max_right _ _)
    have hM_nn : 0 ≤ M := le_max_left _ _
    let f : ℕ → ℝ → ℂ := fun n X ↦
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B_ρ ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)
    let μ := volume.restrict (Set.Ioi (1 / 4 : ℝ))
    have hf_int : ∀ n : ℕ, Integrable (f n) μ := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · have h0 : f 0 = 0 := by ext X; simp [f]
        rw [h0]
        exact integrable_zero _ _ _
      · have hint_B : Integrable (fun X : ℝ ↦ B_ρ ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)) μ :=
          (integrableOn_Ioi_testFunction_div_cpow hsupp_Bρ (Nat.pos_of_ne_zero hn0) s).mono_set
            (Ioi_subset_Ioi (by norm_num))
        have heq : f n = fun X : ℝ ↦
            ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) *
              (B_ρ ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)) := by
          ext X; dsimp only [f]; ring
        rw [heq]
        exact hint_B.const_mul _
    have hf_sum : Summable fun n : ℕ ↦ ∫ X, ‖f n X‖ ∂μ := by
      let K_int : ℝ := M * ∫ t : ℝ in Set.Icc (2 : ℝ) 4, t ^ (s.re - 1)
      have hK_nn : 0 ≤ K_int := by
        refine mul_nonneg hM_nn (setIntegral_nonneg measurableSet_Icc fun t ht ↦ ?_)
        exact Real.rpow_nonneg (by linarith [ht.1]) _
      have hsum_L : Summable fun n : ℕ ↦
          K_int * ‖LSeries.term (↗ArithmeticFunction.vonMangoldt) s n‖ :=
        (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left K_int
      refine Summable.of_nonneg_of_le
        (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_L
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [f]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hrew : (fun X : ℝ ↦ ‖f n X‖) = fun X : ℝ ↦
            (ArithmeticFunction.vonMangoldt n * ‖χ n‖) *
              ‖B_ρ ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖ := by
          ext X
          dsimp only [f]
          rw [show (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B_ρ ((n : ℝ) / X) *
              (X : ℂ) ^ (-s - 1) =
              ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) *
                (B_ρ ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)) by ring,
            norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [hrew, integral_const_mul]
        have hterm_norm :
            ‖LSeries.term (↗ArithmeticFunction.vonMangoldt) s n‖ =
              ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
          rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Real.rpow_neg hn_pos.le, div_eq_mul_inv]
        rw [hterm_norm]
        have hstep := norm_setIntegral_Ioi_testFunction_div_cpow_le hsupp_Bρ hM hn1 s
        have hchi : ArithmeticFunction.vonMangoldt n * ‖χ n‖ ≤ ArithmeticFunction.vonMangoldt n :=
          mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)
        calc
          ArithmeticFunction.vonMangoldt n * ‖χ n‖ *
              ∫ X : ℝ in Set.Ioi (1 / 4 : ℝ), ‖B_ρ ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)‖
            ≤ ArithmeticFunction.vonMangoldt n *
                (K_int * (n : ℝ) ^ (-s.re)) :=
              mul_le_mul hchi hstep (integral_nonneg fun _ ↦ norm_nonneg _)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = K_int * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re)) := by ring
    have hF_tsum :
        F s = ∑' n : ℕ, ∫ X, f n X ∂μ := by
      have heq_int :
          F s = ∫ X, (∑' n : ℕ, f n X) ∂μ := by
        dsimp only [F, S, f]
        refine setIntegral_congr_fun measurableSet_Ioi fun X hX ↦ ?_
        have hX_pos : 0 < X := lt_trans (by norm_num) hX
        let N : ℕ := ⌊4 * X⌋₊ + 2
        have hN : 4 * X < (N : ℝ) := by
          dsimp only [N]; push_cast; linarith [Nat.lt_floor_add_one (4 * X)]
        have h1 :
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B_ρ ((n : ℝ) / X)) =
              ∑ n ∈ Finset.Ico 1 N,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B_ρ ((n : ℝ) / X) :=
          tsum_mul_testFunction_eq_sum_Ico
            (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
            (by simp) (hsupp_Bρ.trans fun _ hu ↦ hu.2) hX_pos hN
        have h2 :
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B_ρ ((n : ℝ) / X) *
                (X : ℂ) ^ (-s - 1)) =
              ∑ n ∈ Finset.Ico 1 N,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B_ρ ((n : ℝ) / X) *
                  (X : ℂ) ^ (-s - 1) := by
          refine tsum_eq_sum fun n hn ↦ ?_
          rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · have hN_le : N ≤ n := by
              by_contra hlt
              exact hn (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn0, Nat.lt_of_not_ge hlt⟩)
            have h4_lt : 4 < (n : ℝ) / X := (lt_div_iff₀ hX_pos).mpr
              (hN.trans_le (by exact_mod_cast hN_le))
            have hnot : (n : ℝ) / X ∉ tsupport (B_ρ : ℝ → ℂ) := fun hm ↦
              not_le.mpr h4_lt (hsupp_Bρ hm).2
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]
        rw [h1, h2, Finset.sum_mul]
      rw [heq_int]
      exact (integral_tsum_of_summable_integral_norm hf_int hf_sum).symm
    have hF_mellin :
        F s = LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s * mellin (B_ρ : ℝ → ℂ) s := by
      rw [hF_tsum, LSeries, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [f]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have heq_f : f n = fun X : ℝ ↦
            ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) *
              (B_ρ ((n : ℝ) / X) * (X : ℂ) ^ (-s - 1)) := by
          ext X; dsimp only [f]; ring
        rw [heq_f, integral_const_mul,
          setIntegral_Ioi_testFunction_div_cpow_eq_mellin hsupp_Bρ hn1 s,
          LSeries.term_of_ne_zero hn0, Pi.mul_apply, Complex.cpow_neg, div_eq_mul_inv]
        ring
    have hL_ne : χ.LFunction s ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs.le
    have hlogd := χ.logDeriv_LFunction_eq_neg_LSeries hs
    rw [logDeriv_apply] at hlogd
    have hLser : LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s =
        -(deriv χ.LFunction s / χ.LFunction s) := by
      rw [hlogd, neg_neg]
    rw [hF_mellin, hLser]
    field_simp [hL_ne]
  -- Step 3: Identity theorem on U = {s | β₀ < s.re}.
  let lhs : ℂ → ℂ := fun s ↦ F s * χ.LFunction s
  let rhs : ℂ → ℂ := fun s ↦ -(deriv χ.LFunction s) * mellin (B_ρ : ℝ → ℂ) s
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hL_anal : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hF_anal : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hM_anal : AnalyticOnNhd ℂ (mellin (B_ρ : ℝ → ℂ)) Set.univ :=
    (differentiableOn_mellin_testFunction B_ρ).analyticOnNhd isOpen_univ
  have hlhs_anal : AnalyticOnNhd ℂ lhs U :=
    hF_anal.mul (hL_anal.mono (subset_univ U))
  have hrhs_anal : AnalyticOnNhd ℂ rhs U :=
    (hL_anal.deriv.neg.mono (subset_univ U)).mul (hM_anal.mono (subset_univ U))
  let z₀ : ℂ := ((max β₀ 1 + 1 : ℝ) : ℂ)
  have hz₀_U : z₀ ∈ U := by
    change β₀ < z₀.re
    simp only [z₀, Complex.ofReal_re]
    linarith [le_max_left β₀ 1]
  have hz₀_gt1 : 1 < z₀.re := by
    simp only [z₀, Complex.ofReal_re]
    linarith [le_max_right β₀ 1]
  have hev_eq : lhs =ᶠ[𝓝 z₀] rhs := by
    have hopen1 : {s : ℂ | 1 < s.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_gt1
    filter_upwards [hopen1] with s hs
    exact hF_eq_right s hs
  have heqOn : EqOn lhs rhs U :=
    hlhs_anal.eqOn_of_preconnected_of_eventuallyEq hrhs_anal hU_preconn hz₀_U hev_eq
  -- Step 4: Compare analyticOrderAt at ρ ∈ U where χ.LFunction ρ = 0.
  have hρ_U : ρ ∈ U := hρ_re
  have hev_ρ : lhs =ᶠ[𝓝 ρ] rhs :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hρ_U) heqOn
  have hF_at_ρ : AnalyticAt ℂ F ρ := hF_anal ρ hρ_U
  have hL_at_ρ : AnalyticAt ℂ χ.LFunction ρ := hL_anal ρ (Set.mem_univ ρ)
  have hM_at_ρ : AnalyticAt ℂ (mellin (B_ρ : ℝ → ℂ)) ρ := hM_anal ρ (Set.mem_univ ρ)
  have hL_ord_ne_top : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
    intro htop
    have hzero_on : EqOn χ.LFunction (0 : ℂ → ℂ) Set.univ :=
      hL_anal.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
    have hz0_zero : χ.LFunction z₀ = 0 := hzero_on (Set.mem_univ z₀)
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hz₀_gt1.le hz0_zero
  have hL_ord_ne_zero : analyticOrderAt χ.LFunction ρ ≠ 0 :=
    hL_at_ρ.analyticOrderAt_ne_zero.mpr hLρ
  let k : ℕ := analyticOrderNatAt χ.LFunction ρ
  have hk_cast : analyticOrderAt χ.LFunction ρ = (k : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hL_ord_ne_top).symm
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, ENat.natCast_zero] at hk_cast
    exact hL_ord_ne_zero hk_cast
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hderiv_ord : analyticOrderAt (deriv χ.LFunction) ρ = (m : ℕ∞) := by
    refine analyticOrderAt_deriv_of_pos hL_at_ρ ?_
    rw [hk_cast, hm, Nat.cast_add, Nat.cast_one]
  have hM_ord : analyticOrderAt (mellin (B_ρ : ℝ → ℂ)) ρ = 0 :=
    hM_at_ρ.analyticOrderAt_eq_zero.mpr hBρ_mellin_ne
  have hord_eq : analyticOrderAt lhs ρ = analyticOrderAt rhs ρ := analyticOrderAt_congr hev_ρ
  have hlhs_ord : analyticOrderAt lhs ρ = analyticOrderAt F ρ + ((m + 1 : ℕ) : ℕ∞) := by
    change analyticOrderAt (F * χ.LFunction) ρ = _
    rw [analyticOrderAt_mul hF_at_ρ hL_at_ρ, hk_cast, hm]
  have hrhs_ord : analyticOrderAt rhs ρ = (m : ℕ∞) := by
    change analyticOrderAt (-(deriv χ.LFunction) * mellin (B_ρ : ℝ → ℂ)) ρ = _
    rw [analyticOrderAt_mul hL_at_ρ.deriv.neg hM_at_ρ, analyticOrderAt_neg, hderiv_ord, hM_ord,
      add_zero]
  rw [hlhs_ord, hrhs_ord] at hord_eq
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
    rw [← hord_eq]
    exact le_add_self
  have hnat : m + 1 ≤ m := ENat.natCast_le_natCast.mp hle
  omega

/-- For any nonprincipal Dirichlet character $\chi$ modulo $q$ and $\beta_0 \ge 1 / 2$,
`χ.QuasiRiemannHypothesis β₀` holds if and only if for every smooth compactly supported test
function $B \in C_c^\infty(\mathbb{R}^+)$ and every $\varepsilon > 0$,
$\|\sum_{n \ge 1} \Lambda(n) \chi(n) B(n / X)\| \le C X^{\beta_0 + \varepsilon}$ for all $X \ge 1$.
-/
theorem quasiRiemannHypothesis_iff_forall_testFunction_bound
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀) :
    χ.QuasiRiemannHypothesis β₀ ↔
      ∀ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ}, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
          ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)‖ ≤
            C * X ^ (β₀ + ε) :=
  ⟨fun hGRH B _ hε ↦ exists_testFunction_bound_of_quasiRiemannHypothesis hχ hβ₀_lo hGRH B hε,
    quasiRiemannHypothesis_of_forall_testFunction_bound hχ⟩

/-- For any nonprincipal Dirichlet character $\chi$ modulo $q$ and $\beta_0 \ge 1 / 2$,
`χ.QuasiRiemannHypothesis β₀` holds if and only if every smooth compactly supported test
function $B \in C_c^\infty(\mathbb{R}^+)$ and every $\varepsilon > 0$ satisfy the smooth twisted
von Mangoldt bound for all $X > X_B$. -/
theorem quasiRiemannHypothesis_iff_forall_testFunction_bound_cutoffX
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀) :
    χ.QuasiRiemannHypothesis β₀ ↔
      ∀ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ}, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
          ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)‖ ≤
            C * X ^ (β₀ + ε) := by
  rw [quasiRiemannHypothesis_iff_forall_testFunction_bound hχ hβ₀_lo]
  constructor
  · intro h B ε hε
    obtain ⟨C, hC_pos, hC⟩ := h B hε
    refine ⟨C, hC_pos, fun X hX ↦ hC X ?_⟩
    linarith [ten_le_cutoffX B]
  · intro h B ε hε
    obtain ⟨C, hC_pos, hC⟩ := h B hε
    obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
      exists_norm_sum_vonMangoldt_chi_testFunction_le_Icc χ B (a := 1) (b := cutoffX B) zero_lt_one
    refine ⟨max C (M₀ + 1), by positivity, fun X hX ↦ ?_⟩
    rcases le_or_gt X (cutoffX B) with hle | hgt
    · have h1_le : (1 : ℝ) ≤ X ^ (β₀ + ε) := Real.one_le_rpow hX (by linarith)
      calc
        ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)‖
          ≤ M₀ := hM₀ X ⟨hX, hle⟩
        _ ≤ M₀ + 1 := by linarith
        _ ≤ (M₀ + 1) * X ^ (β₀ + ε) := le_mul_of_one_le_right (by linarith) h1_le
        _ ≤ max C (M₀ + 1) * X ^ (β₀ + ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · exact (hC X hgt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ### 2. Additive-Twist Asymptotic Modulo $q$ (Lemma 5.2) -/

private lemma exists_norm_sum_vonMangoldt_not_coprime_le
    (q : ℕ) [NeZero q] (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {β₀ ε : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀) (hε : 0 < ε)
    (w : ℕ → ℂ) (hw : ∀ n : ℕ, ‖w n‖ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖∑' n : ℕ, if Nat.Coprime n q then 0 else
          (ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X)‖ ≤
        C * X ^ (β₀ + ε) := by
  classical
  obtain ⟨_, b, ha_pos, hab, hsupp⟩ := exists_Icc_tsupport_subset B
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hb_supp : tsupport (B : ℝ → ℂ) ⊆ Set.Iic b := hsupp.trans fun _ hu ↦ hu.2
  obtain ⟨MB, hMB⟩ := B.continuous.bounded_above_of_compact_support B.hasCompactSupport
  let M : ℝ := max 0 MB
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM : ∀ u : ℝ, ‖B u‖ ≤ M := fun u ↦ (hMB u).trans (le_max_right _ _)
  let b₁ : ℕ := ⌈b⌉₊ + 2
  have hb₁_pos : (0 : ℝ) < b₁ := by positivity
  have hb_lt_b1 : b < (b₁ : ℝ) := by
    dsimp only [b₁]
    push_cast
    linarith [Nat.le_ceil b]
  obtain ⟨C_log, hC_log_pos, hlog_bd⟩ := exists_log_pow_le_rpow hε (q * b₁) 2
  let P : Finset ℕ := q.primeFactors
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_out : ℝ :=
    ((P.card : ℝ) * (1 / Real.log 2 + 1) * M + 1) * C_log
  refine ⟨C_out, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let N : ℕ := ⌊b * X⌋₊ + 2
  have hN_gt : b * X < (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.lt_floor_add_one (b * X)]
  have htsum :
      (∑' n : ℕ, if Nat.Coprime n q then 0 else
          (ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X)) =
        ∑ n ∈ Finset.Ico 1 N,
          if Nat.Coprime n q then 0 else
            (ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X) := by
    have heq := tsum_mul_testFunction_eq_sum_Ico
      (fun n ↦ if Nat.Coprime n q then 0 else (ArithmeticFunction.vonMangoldt n : ℂ) * w n)
      (by simp) hb_supp hX_pos hN_gt
    simpa only [ite_mul, zero_mul] using heq
  rw [htsum]
  let S_bad : Finset ℕ := (Finset.Ico 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ IsPrimePow n)
  have hsum_filter :
      (∑ n ∈ Finset.Ico 1 N,
          if Nat.Coprime n q then 0 else
            (ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X)) =
        ∑ n ∈ S_bad, (ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · by_cases hpp : IsPrimePow n
      · simp [hcop, hpp]
      · have hΛ0 : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [hcop, hpp, hΛ0]
  rw [hsum_filter]
  -- Every n ∈ S_bad is p^k for some p ∈ q.primeFactors and 1 ≤ k ≤ ⌊log(N)/log 2⌋₊ + 1.
  let L_val : ℝ := Real.log ((q * b₁ : ℕ) * (X + 4))
  have hN_le_qb1X : (N : ℝ) ≤ (q * b₁ : ℕ) * (X + 4) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
    have hfl : (⌊b * X⌋₊ : ℝ) ≤ b * X := Nat.floor_le (by positivity)
    have hN_eq : (N : ℝ) = (⌊b * X⌋₊ : ℝ) + 2 := by dsimp only [N]; push_cast; rfl
    have hb1_ge2 : (2 : ℝ) ≤ b₁ := by dsimp only [b₁]; push_cast; linarith
    have hqb1_ge_b : b ≤ (q : ℝ) * (b₁ : ℝ) := by nlinarith
    have hbX_le : b * X ≤ (q : ℝ) * (b₁ : ℝ) * X :=
      mul_le_mul_of_nonneg_right hqb1_ge_b hX_pos.le
    have h2_le : (2 : ℝ) ≤ (q : ℝ) * (b₁ : ℝ) * 4 := by nlinarith
    rw [Nat.cast_mul]
    linarith
  have hL_nn : 0 ≤ L_val := by
    dsimp only [L_val]
    apply Real.log_nonneg
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
    have hb1_ge2 : (2 : ℝ) ≤ b₁ := by dsimp only [b₁]; push_cast; linarith
    have hqb1 : (2 : ℝ) ≤ (q : ℝ) * (b₁ : ℝ) := by nlinarith
    rw [Nat.cast_mul]
    nlinarith
  let K : ℕ := ⌊L_val / Real.log 2⌋₊ + 1
  have hS_sub : S_bad ⊆ (P ×ˢ Finset.Icc 1 K).image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hn_Ico, hncop, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp_prime, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp_dvd_q : p ∣ q := by
      by_contra hndvd
      have hcop_pq : Nat.Coprime p q := hp_prime.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop_pq.pow_left k)
    have hp_mem : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_q, NeZero.ne q⟩
    have hpk_le : (p ^ k : ℝ) ≤ (q * b₁ : ℕ) * (X + 4) := by
      have hlt : p ^ k < N := (Finset.mem_Ico.mp hn_Ico).2
      exact (by exact_mod_cast hlt.le : (p ^ k : ℝ) ≤ N).trans hN_le_qb1X
    have h2k_le : (2 : ℝ) ^ k ≤ (p ^ k : ℝ) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      exact pow_le_pow_left₀ (by norm_num) hp2 k
    have hk_le_L : (k : ℝ) ≤ L_val / Real.log 2 := by
      have hlog_pow : Real.log ((2 : ℝ) ^ k) ≤ L_val :=
        Real.log_le_log (by positivity) (h2k_le.trans hpk_le)
      rw [Real.log_pow] at hlog_pow
      exact (le_div_iff₀ hlog2_pos).mpr hlog_pow
    have hk_le_K : k ≤ K := by
      dsimp only [K]
      have hfl_lt : L_val / Real.log 2 < (⌊L_val / Real.log 2⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one (L_val / Real.log 2)
      have hk_lt : (k : ℝ) < (⌊L_val / Real.log 2⌋₊ : ℝ) + 1 := hk_le_L.trans_lt hfl_lt
      exact_mod_cast hk_lt.le
    exact Finset.mem_image.mpr
      ⟨(p, k), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hk_pos, hk_le_K⟩⟩, rfl⟩
  have hcard_S : (S_bad.card : ℝ) ≤ (P.card : ℝ) * (L_val / Real.log 2 + 1) := by
    have hcard_nat : S_bad.card ≤ P.card * K := by
      calc
        S_bad.card ≤ ((P ×ˢ Finset.Icc 1 K).image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2)).card :=
          Finset.card_le_card hS_sub
        _ ≤ (P ×ˢ Finset.Icc 1 K).card := Finset.card_image_le
        _ = P.card * (Finset.Icc 1 K).card := Finset.card_product _ _
        _ = P.card * K := by rw [Nat.card_Icc]; simp
    have hK_le : (K : ℝ) ≤ L_val / Real.log 2 + 1 := by
      dsimp only [K]
      push_cast
      linarith [Nat.floor_le (div_nonneg hL_nn hlog2_pos.le)]
    calc
      (S_bad.card : ℝ) ≤ (P.card : ℝ) * (K : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (P.card : ℝ) * (L_val / Real.log 2 + 1) :=
        mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg _)
  have hL_ge1 : (1 : ℝ) ≤ L_val := by
    dsimp only [L_val]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
    have hb1_ge2 : (2 : ℝ) ≤ b₁ := by dsimp only [b₁]; push_cast; linarith
    have hqb1 : (2 : ℝ) ≤ (q : ℝ) * (b₁ : ℝ) := by nlinarith
    have hexp_le : Real.exp 1 ≤ (q * b₁ : ℕ) * (X + 4) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [Nat.cast_mul]
      nlinarith
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp_le)
  have hterm_le : ∀ n ∈ S_bad,
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X)‖ ≤ L_val * M := by
    intro n hn
    obtain ⟨hn_Ico, _, _⟩ := Finset.mem_filter.mp hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ico.mp hn_Ico).1
    have hn_le_N : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ico.mp hn_Ico).2.le
    have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ L_val :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log hn_pos (hn_le_N.trans hN_le_qb1X))
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc
      ArithmeticFunction.vonMangoldt n * ‖w n‖ * ‖B ((n : ℝ) / X)‖
        ≤ L_val * 1 * M := by
          refine mul_le_mul (mul_le_mul hΛ_le (hw n) (norm_nonneg _) hL_nn) (hM _)
            (norm_nonneg _) (mul_nonneg hL_nn zero_le_one)
      _ = L_val * M := by ring
  have hL2_le : L_val ^ 2 ≤ C_log * X ^ ε := by
    dsimp only [L_val]
    exact hlog_bd X hX
  have h1_le_Xβ : (1 : ℝ) ≤ X ^ β₀ := Real.one_le_rpow hX (by linarith)
  calc
    ‖∑ n ∈ S_bad, (ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X)‖
      ≤ ∑ n ∈ S_bad, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * w n * B ((n : ℝ) / X)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ S_bad, L_val * M := Finset.sum_le_sum hterm_le
    _ = (S_bad.card : ℝ) * (L_val * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.card : ℝ) * (L_val / Real.log 2 + 1)) * (L_val * M) :=
        mul_le_mul_of_nonneg_right hcard_S (mul_nonneg hL_nn hM_nn)
    _ ≤ ((P.card : ℝ) * (L_val / Real.log 2 + L_val)) * (L_val * M) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
          (mul_nonneg hL_nn hM_nn)
    _ = ((P.card : ℝ) * (1 / Real.log 2 + 1) * M) * L_val ^ 2 := by ring
    _ ≤ ((P.card : ℝ) * (1 / Real.log 2 + 1) * M + 1) * (C_log * X ^ ε) :=
        mul_le_mul (by linarith) hL2_le (sq_nonneg L_val) (by positivity)
    _ = C_out * (1 * X ^ ε) := by dsimp only [C_out]; ring
    _ ≤ C_out * (X ^ β₀ * X ^ ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_Xβ (by positivity))
          (by positivity)
    _ = C_out * X ^ (β₀ + ε) := by rw [← Real.rpow_add hX_pos]

/-- For any modulus $q \ge 1$, integer $m$ coprime to $q$, $\beta_0 \ge 1 / 2$, and
`DirichletCharacter.ModQuasiRiemannHypothesis q β₀`, every smooth test function
$B \in C_c^\infty(\mathbb{R}^+)$ and $\varepsilon > 0$ satisfy
$$\sum_{n \ge 1} \Lambda(n) \mathbf{e}(-n m / q) B(n / X)
  = \frac{\mu(q)}{\varphi(q)} \sum_{n \ge 1} \Lambda(n) B(n / X)
    + O_{m/q, B, \varepsilon}(X^{\beta_0 + \varepsilon})$$
for all $X \ge 1$. -/
theorem exists_norm_vonMangoldt_fourierChar_sub_moebius_le
    {q m : ℕ} [NeZero q] (hcop : Nat.Coprime m q)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀)
    (hGRH : DirichletCharacter.ModQuasiRiemannHypothesis q β₀)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
        C * X ^ (β₀ + ε) := by
  classical
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (NeZero.pos q)
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  obtain ⟨_, b, ha_pos, hab, hsupp⟩ := exists_Icc_tsupport_subset B
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hb_supp : tsupport (B : ℝ → ℂ) ⊆ Set.Iic b := hsupp.trans fun _ hu ↦ hu.2
  -- Non-coprime tail bounds for both sums.
  obtain ⟨C_nc1, hC_nc1_pos, hnc1⟩ :=
    exists_norm_sum_vonMangoldt_not_coprime_le q B hβ₀_lo hε
      (fun n ↦ (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ))
      (fun n ↦ by simp)
  obtain ⟨C_nc2, hC_nc2_pos, hnc2⟩ :=
    exists_norm_sum_vonMangoldt_not_coprime_le q B hβ₀_lo hε (fun _ ↦ 1) (fun _ ↦ by simp)
  -- Nonprincipal character bounds via Lemma 5.1 forward direction.
  have hchar_bd : ∀ χ : DirichletCharacter ℂ q,
      ∃ C_χ : ℝ, 0 < C_χ ∧ ∀ X : ℝ, 1 ≤ X →
        χ ≠ 1 →
          ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)‖ ≤
            C_χ * X ^ (β₀ + ε) := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨1, zero_lt_one, fun _ _ hne ↦ (hne hχ).elim⟩
    · have hGRH_χ : χ.QuasiRiemannHypothesis β₀ :=
        (DirichletCharacter.modQuasiRiemannHypothesis_iff_forall_quasi q β₀).mp hGRH χ hχ
      obtain ⟨C_χ, hC_χ, hbd⟩ :=
        exists_testFunction_bound_of_quasiRiemannHypothesis hχ hβ₀_lo hGRH_χ B hε
      exact ⟨C_χ, hC_χ, fun X hX _ ↦ hbd X hX⟩
  choose C_χ hC_χ_pos hC_χ_bd using hchar_bd
  let g_coeff (χ : DirichletCharacter ℂ q) : ℂ :=
    ∑ a : ZMod q, if IsUnit a then ZMod.stdAddChar (-(a * (m : ZMod q))) * χ a⁻¹ else 0
  have hcoeff_one : g_coeff 1 = (ArithmeticFunction.moebius q : ℂ) := by
    dsimp only [g_coeff]
    have hm_unit : IsUnit (-(m : ZMod q)) :=
      IsUnit.neg ((ZMod.isUnit_iff_coprime m q).mpr hcop)
    calc
      (∑ a : ZMod q,
          if IsUnit a then
            ZMod.stdAddChar (-(a * (m : ZMod q))) * (1 : DirichletCharacter ℂ q) a⁻¹
          else 0)
        = ∑ a : ZMod q, if IsUnit a then ZMod.stdAddChar ((-(m : ZMod q)) * a) else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : IsUnit a
            · have ha_inv : IsUnit a⁻¹ := isUnit_iff_exists_inv.mpr ⟨a, ZMod.inv_mul_of_unit a ha⟩
              rw [ite_eq_left ha, ite_eq_left ha, MulChar.one_apply ha_inv, mul_one]
              congr 1; ring
            · rw [ite_eq_right ha, ite_eq_right ha]
      _ = ZMod.ramanujanSum q (-(m : ZMod q)) := (ZMod.ramanujanSum_eq_sum_ite_isUnit _).symm
      _ = (ArithmeticFunction.moebius q : ℂ) := ZMod.ramanujanSum_of_isUnit hm_unit
  -- Total constant.
  let C_chars : ℝ :=
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      (‖g_coeff χ‖ / (Nat.totient q : ℝ)) * C_χ χ
  have hC_chars_nn : 0 ≤ C_chars :=
    Finset.sum_nonneg fun χ _ ↦ mul_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      (hC_χ_pos χ).le
  let C_tot : ℝ := C_nc1 + (‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ)) * C_nc2 +
    C_chars + 1
  refine ⟨C_tot, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let N : ℕ := ⌊b * X⌋₊ + 2
  have hN_gt : b * X < (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.lt_floor_add_one (b * X)]
  -- Truncate all infinite sums to Finset.Ico 1 N.
  have hS1 :
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)) =
        ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X) :=
    tsum_mul_testFunction_eq_sum_Ico _ (by simp) hb_supp hX_pos hN_gt
  have hS2 :
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)) =
        ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X) :=
    tsum_mul_testFunction_eq_sum_Ico _ (by simp) hb_supp hX_pos hN_gt
  have hS1_nc :
      (∑' n : ℕ, if Nat.Coprime n q then 0 else
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)) =
        ∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then 0 else
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X) := by
    simpa only [ite_mul, zero_mul] using tsum_mul_testFunction_eq_sum_Ico
      (fun n ↦ if Nat.Coprime n q then 0 else (ArithmeticFunction.vonMangoldt n : ℂ) *
        (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ)) (by simp) hb_supp hX_pos hN_gt
  have hS2_nc :
      (∑' n : ℕ, if Nat.Coprime n q then 0 else
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : ℂ) * B ((n : ℝ) / X)) =
        ∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then 0 else
          (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X) := by
    simpa only [ite_mul, zero_mul, mul_one] using tsum_mul_testFunction_eq_sum_Ico
      (fun n ↦ if Nat.Coprime n q then 0 else (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : ℂ))
      (by simp) hb_supp hX_pos hN_gt
  have hS_chi : ∀ χ : DirichletCharacter ℂ q,
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) =
        ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X) :=
    fun χ ↦ tsum_mul_testFunction_eq_sum_Ico _ (by simp) hb_supp hX_pos hN_gt
  -- Character orthogonality identity on the coprime part.
  have hortho_cop :
      (∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)
        else 0) =
        (1 / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q, g_coeff χ *
            (∑ n ∈ Finset.Ico 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) := by
    have hpoint : ∀ n : ℕ,
        (if Nat.Coprime n q then
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) else 0) =
          (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, g_coeff χ * χ n := by
      intro n
      have hswap :
          ∑ χ : DirichletCharacter ℂ q, g_coeff χ * χ n =
            ∑ a : ZMod q, if IsUnit a then
              ZMod.stdAddChar (-(a * (m : ZMod q))) *
                (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q))
            else 0 := by
        dsimp only [g_coeff]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : IsUnit a
        · simp only [ite_eq_left ha, Finset.mul_sum, mul_assoc]
        · simp only [ite_eq_right ha, zero_mul, Finset.sum_const_zero]
      rw [hswap]
      have heval :
          (∑ a : ZMod q, if IsUnit a then
              ZMod.stdAddChar (-(a * (m : ZMod q))) *
                (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q))
            else 0) =
            if IsUnit (n : ZMod q) then
              ZMod.stdAddChar (-((n : ZMod q) * (m : ZMod q))) * (Nat.totient q : ℂ)
            else 0 := by
        have h1 :
            (∑ a : ZMod q, if IsUnit a then
                ZMod.stdAddChar (-(a * (m : ZMod q))) *
                  (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q))
              else 0) =
              ∑ a : ZMod q, if a = (n : ZMod q) then (if IsUnit a then
                ZMod.stdAddChar (-(a * (m : ZMod q))) * (Nat.totient q : ℂ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : IsUnit a
          · rw [ite_eq_left ha, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q)]
            by_cases han : a = (n : ZMod q)
            · rw [ite_eq_left han, ite_eq_left han, ite_eq_left ha]
            · rw [ite_eq_right han, ite_eq_right han, mul_zero]
          · by_cases han : a = (n : ZMod q)
            · rw [ite_eq_right ha, ite_eq_left han, ite_eq_right ha]
            · rw [ite_eq_right ha, ite_eq_right han]
        rw [h1, Finset.sum_ite_eq' Finset.univ (n : ZMod q)]; simp
      rw [heval]
      have hcop_iff : Nat.Coprime n q ↔ IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).symm
      by_cases hcn : Nat.Coprime n q
      · rw [ite_eq_left hcn, ite_eq_left (hcop_iff.mp hcn),
          fourierChar_neg_mul_div_eq_stdAddChar_neg_mul n m]
        field_simp [hphi_ne]
      · rw [ite_eq_right hcn, ite_eq_right (mt hcop_iff.mpr hcn), mul_zero]
    calc
      (∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)
        else 0)
        = ∑ n ∈ Finset.Ico 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              (if Nat.Coprime n q then
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) else 0) *
              B ((n : ℝ) / X) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hcn : Nat.Coprime n q <;> simp [hcn]
      _ = ∑ n ∈ Finset.Ico 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              ((1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, g_coeff χ * χ n) *
              B ((n : ℝ) / X) := Finset.sum_congr rfl fun n _ ↦ by rw [hpoint n]
      _ = (1 / (Nat.totient q : ℂ)) *
            ∑ n ∈ Finset.Ico 1 N, ∑ χ : DirichletCharacter ℂ q,
              g_coeff χ * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = (1 / (Nat.totient q : ℂ)) *
            ∑ χ : DirichletCharacter ℂ q, g_coeff χ *
              (∑ n ∈ Finset.Ico 1 N,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun χ _ ↦ (Finset.mul_sum _ _ _).symm
  -- Split off principal character χ = 1.
  have hsplit_one :
      ∑ χ : DirichletCharacter ℂ q, g_coeff χ *
          (∑ n ∈ Finset.Ico 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) =
        (ArithmeticFunction.moebius q : ℂ) *
            (∑ n ∈ Finset.Ico 1 N,
              if Nat.Coprime n q then
                (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)
              else 0) +
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            g_coeff χ *
              (∑ n ∈ Finset.Ico 1 N,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) := by
    have h1 :
        ∑ χ : DirichletCharacter ℂ q, g_coeff χ *
            (∑ n ∈ Finset.Ico 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) =
          g_coeff 1 *
              (∑ n ∈ Finset.Ico 1 N,
                (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n *
                  B ((n : ℝ) / X)) +
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              g_coeff χ *
                (∑ n ∈ Finset.Ico 1 N,
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))).symm
    rw [h1, hcoeff_one]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcop_iff : Nat.Coprime n q ↔ IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).symm
      by_cases hcn : Nat.Coprime n q
      · rw [ite_eq_left hcn, MulChar.one_apply (hcop_iff.mp hcn), mul_one]
      · rw [ite_eq_right hcn, MulChar.map_nonunit _ (mt hcop_iff.mpr hcn), mul_zero, zero_mul]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext χ
      simp [Finset.mem_erase]
  -- Assemble the algebraic decomposition of the difference.
  let T_nc1 : ℂ := ∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then 0 else
    (ArithmeticFunction.vonMangoldt n : ℂ) *
      (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)
  let T_nc2 : ℂ := ∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then 0 else
    (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)
  let T_chars : ℂ :=
    (1 / (Nat.totient q : ℂ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        g_coeff χ *
          (∑ n ∈ Finset.Ico 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X))
  have hdecomp :
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)) =
        T_nc1 - ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * T_nc2 + T_chars := by
    have hsplit1 :
        ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X) =
          (∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then
              (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)
            else 0) + T_nc1 := by
      dsimp only [T_nc1]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hcn : Nat.Coprime n q
      · rw [ite_eq_left hcn, ite_eq_left hcn, add_zero]
      · rw [ite_eq_right hcn, ite_eq_right hcn, zero_add]
    have hsplit2 :
        ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X) =
          (∑ n ∈ Finset.Ico 1 N, if Nat.Coprime n q then
              (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)
            else 0) + T_nc2 := by
      dsimp only [T_nc2]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hcn : Nat.Coprime n q
      · rw [ite_eq_left hcn, ite_eq_left hcn, add_zero]
      · rw [ite_eq_right hcn, ite_eq_right hcn, zero_add]
    rw [hS1, hS2, hsplit1, hsplit2, hortho_cop, hsplit_one]; dsimp only [T_chars]; ring
  rw [hdecomp]
  have hT1_le : ‖T_nc1‖ ≤ C_nc1 * X ^ (β₀ + ε) := by
    dsimp only [T_nc1]; rw [← hS1_nc]; exact hnc1 X hX
  have hT2_le :
      ‖((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * T_nc2‖ ≤
        (‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ)) * C_nc2 * X ^ (β₀ + ε) := by
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have h2 : ‖T_nc2‖ ≤ C_nc2 * X ^ (β₀ + ε) := by
      dsimp only [T_nc2]; rw [← hS2_nc]; exact hnc2 X hX
    calc
      ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * ‖T_nc2‖
        ≤ ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * (C_nc2 * X ^ (β₀ + ε)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * C_nc2 * X ^ (β₀ + ε) := by
          ring
  have hTchars_le : ‖T_chars‖ ≤ C_chars * X ^ (β₀ + ε) := by
    dsimp only [T_chars, C_chars]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc
      (1 / (Nat.totient q : ℝ)) *
          ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
              g_coeff χ *
                (∑ n ∈ Finset.Ico 1 N,
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X))‖
        ≤ (1 / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
              ‖g_coeff χ‖ * (C_χ χ * X ^ (β₀ + ε)) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ ↦ ?_)) (by positivity)
          rw [norm_mul, ← hS_chi χ]
          exact mul_le_mul_of_nonneg_left
            (hC_χ_bd χ X hX (Finset.mem_filter.mp hχ).2) (norm_nonneg _)
      _ = (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
              (‖g_coeff χ‖ / (Nat.totient q : ℝ)) * C_χ χ) * X ^ (β₀ + ε) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun χ _ ↦ by ring
  calc
    ‖T_nc1 - ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * T_nc2 + T_chars‖
      ≤ ‖T_nc1 - ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * T_nc2‖ +
          ‖T_chars‖ := norm_add_le _ _
    _ ≤ (‖T_nc1‖ + ‖((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * T_nc2‖) +
          ‖T_chars‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ (C_nc1 * X ^ (β₀ + ε) +
          (‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ)) * C_nc2 * X ^ (β₀ + ε)) +
          C_chars * X ^ (β₀ + ε) :=
        add_le_add (add_le_add hT1_le hT2_le) hTchars_le
    _ = (C_nc1 + (‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ)) * C_nc2 + C_chars) *
          X ^ (β₀ + ε) := by ring
    _ ≤ C_tot * X ^ (β₀ + ε) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (by positivity)

end Papers.arxiv_2205_04576
