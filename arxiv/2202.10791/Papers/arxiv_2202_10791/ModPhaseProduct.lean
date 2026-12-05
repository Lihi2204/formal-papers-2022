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

public import Papers.arxiv_2202_10791.ModPhase

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Phase-Space Function Representatives, $M^1$–$L^\infty$ Pairing, and STFT Products

This module connects the mode-based phase-space modulation spaces
$M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ with concrete phase-space functions and proves the
crucial $M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ product estimate (`main.tex:328-337, 580-590`)
for $V_{g_1} f \cdot \overline{V_{g_2} h}$ directly from Fourier modes without appealing to
the false inclusion $L^1 \subset M^1$.

## Main declarations

* `Papers.arxiv_2202_10791.ModPhase.toPhaseFun`,
  `Papers.arxiv_2202_10791.ModPhase.toPhaseLpOne`,
  `Papers.arxiv_2202_10791.ModPhase.toPhaseLpInf`: canonical continuous
  $L^1 \cap L^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$ representative of
  $\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$.
* `Papers.arxiv_2202_10791.PhaseLp.toModPhaseInf`: continuous inclusion
  $L^\infty(\mathbb{Z}^n \times \mathbb{T}^n) \hookrightarrow M^\infty(\mathbb{Z}^n \times
  \mathbb{T}^n)$ compatible with `ModPhase.pairing` and `ModPhase.mono`.
* `Papers.arxiv_2202_10791.stftProdModPhase`: construction of
  $V_{g_1} f \cdot \overline{V_{g_2} h} \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ for
  $g_1, g_2 \in M^1(\mathbb{Z}^n)$, $f \in M^{q_1}(\mathbb{Z}^n)$,
  $h \in M^{q_2}(\mathbb{Z}^n)$ ($1/q_1 + 1/q_2 = 1$), with bound
  $\|V_{g_1} f \cdot \overline{V_{g_2} h}\|_{M^1} \le
  \|g_1\|_{M^1} \|g_2\|_{M^1} \|f\|_{M^{q_1}} \|h\|_{M^{q_2}}$.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 4.1 (`main.tex:327-337`, label `eq46`): $M^1(\mathbb{Z}^n \times \mathbb{T}^n)$
    product bound for $V_{g_1} f \cdot \overline{V_{g_2} h}$.
  * Section 4.3 (`main.tex:580-590`, label `eq48`): $M^{p'}(\mathbb{Z}^n \times \mathbb{T}^n)$
    product bound via $M^1 \hookrightarrow M^{p'}$.

## Formalization Notes

None (avoids the unproved `L¹ ⊂ M¹` step at `main.tex:333, 503, 585` by constructing the
product directly in $M^1(\mathbb{Z}^n \times \mathbb{T}^n)$).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Function Representative of $M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ -/

/-- Canonical continuous phase-space function representing $\varsigma \in M^1(\mathbb{Z}^n
\times \mathbb{T}^n)$ via its Fourier series in $w \in \mathbb{T}^n$. -/
def ModPhase.toPhaseFun {n : ℕ} (ς : ModPhase n 1) (z : Lat n × Torus n) : ℂ :=
  ∑' r : Lat n, ModPhase.toEllP n 1 ς (z.1, r) * UnitAddTorus.mFourier (-r) z.2

theorem ModPhase.toPhaseFun_def {n : ℕ} (ς : ModPhase n 1) (z : Lat n × Torus n) :
    ModPhase.toPhaseFun ς z =
      ∑' r : Lat n, ModPhase.toEllP n 1 ς (z.1, r) * UnitAddTorus.mFourier (-r) z.2 := by
  rw [ModPhase.toPhaseFun]

theorem ModPhase.toPhaseFun_summable_slice {n : ℕ} (ς : ModPhase n 1) (m : Lat n) :
    Summable fun r : Lat n ↦ ‖ModPhase.toEllP n 1 ς (m, r)‖ := by
  have hsum : Summable fun q : Lat n × Lat n ↦ ‖ModPhase.toEllP n 1 ς q‖ := by
    simpa using (lp.memℓp (ModPhase.toEllP n 1 ς)).summable one_pos
  exact hsum.comp_injective fun r₁ r₂ hr ↦ (Prod.mk.inj hr).2

theorem ModPhase.toPhaseFun_summable_prod {n : ℕ} (ς : ModPhase n 1) :
    Summable fun q : Lat n × Lat n ↦ ‖ModPhase.toEllP n 1 ς q‖ := by
  simpa using (lp.memℓp (ModPhase.toEllP n 1 ς)).summable one_pos

private lemma toPhaseFun_summable_terms {n : ℕ} (ς : ModPhase n 1) (z : Lat n × Torus n) :
    Summable fun r : Lat n ↦ ModPhase.toEllP n 1 ς (z.1, r) * UnitAddTorus.mFourier (-r) z.2 :=
  Summable.of_norm ((ς.toPhaseFun_summable_slice z.1).congr fun r ↦ by
    rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one])

@[simp]
theorem ModPhase.toPhaseFun_zero {n : ℕ} (z : Lat n × Torus n) :
    ModPhase.toPhaseFun (0 : ModPhase n 1) z = 0 := by
  simp [ModPhase.toPhaseFun_def]

@[simp]
theorem ModPhase.toPhaseFun_add {n : ℕ} (ς₁ ς₂ : ModPhase n 1) (z : Lat n × Torus n) :
    ModPhase.toPhaseFun (ς₁ + ς₂) z =
      ModPhase.toPhaseFun ς₁ z + ModPhase.toPhaseFun ς₂ z := by
  rw [ModPhase.toPhaseFun_def, ModPhase.toPhaseFun_def, ModPhase.toPhaseFun_def,
    ← (toPhaseFun_summable_terms ς₁ z).tsum_add (toPhaseFun_summable_terms ς₂ z)]
  refine tsum_congr fun r ↦ ?_
  rw [ModPhase.toEllP_apply, ModPhase.toDual_add, add_apply,
    ← ModPhase.toEllP_apply, ← ModPhase.toEllP_apply, add_mul]

@[simp]
theorem ModPhase.toPhaseFun_sub {n : ℕ} (ς₁ ς₂ : ModPhase n 1) (z : Lat n × Torus n) :
    ModPhase.toPhaseFun (ς₁ - ς₂) z =
      ModPhase.toPhaseFun ς₁ z - ModPhase.toPhaseFun ς₂ z := by
  rw [ModPhase.toPhaseFun_def, ModPhase.toPhaseFun_def, ModPhase.toPhaseFun_def,
    ← (toPhaseFun_summable_terms ς₁ z).tsum_sub (toPhaseFun_summable_terms ς₂ z)]
  refine tsum_congr fun r ↦ ?_
  rw [ModPhase.toEllP_apply, ModPhase.toDual_sub, sub_apply,
    ← ModPhase.toEllP_apply, ← ModPhase.toEllP_apply, sub_mul]

@[simp]
theorem ModPhase.toPhaseFun_smul {n : ℕ} (c : ℂ) (ς : ModPhase n 1) (z : Lat n × Torus n) :
    ModPhase.toPhaseFun (c • ς) z = c * ModPhase.toPhaseFun ς z := by
  rw [ModPhase.toPhaseFun_def, ModPhase.toPhaseFun_def, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  rw [ModPhase.toEllP_apply, ModPhase.toDual_smul, smul_apply, smul_eq_mul,
    ← ModPhase.toEllP_apply]
  ring

theorem ModPhase.norm_toPhaseFun_le_slice {n : ℕ} (ς : ModPhase n 1) (m : Lat n) (w : Torus n) :
    ‖ModPhase.toPhaseFun ς (m, w)‖ ≤ ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖ := by
  rw [ModPhase.toPhaseFun_def]
  have hs : Summable fun r : Lat n ↦
      ‖ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w‖ :=
    (ς.toPhaseFun_summable_slice m).congr fun r ↦ by
      rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  calc ‖∑' r : Lat n, ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w‖
      ≤ ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w‖ :=
        norm_tsum_le_tsum_norm hs
    _ = ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖ := by
        refine tsum_congr fun r ↦ ?_
        rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]

theorem ModPhase.norm_toPhaseFun_le {n : ℕ} (ς : ModPhase n 1) (z : Lat n × Torus n) :
    ‖ModPhase.toPhaseFun ς z‖ ≤ ‖ς‖ := by
  have h1 : ‖ModPhase.toPhaseFun ς z‖ ≤ ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (z.1, r)‖ := by
    simpa using ς.norm_toPhaseFun_le_slice z.1 z.2
  have hts : (∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (z.1, r)‖) ≤
      ∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 ς q‖ := by
    have hsum_m : Summable fun m : Lat n ↦ ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖ :=
      ς.toPhaseFun_summable_prod.prod
    have hprod : (∑' m : Lat n, ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖) =
        ∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 ς q‖ :=
      ς.toPhaseFun_summable_prod.tsum_prod.symm
    rw [← hprod]
    exact hsum_m.le_tsum z.1 fun m _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  have hnorm : (∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 ς q‖) = ‖ς‖ := by
    rw [← (ModPhase.toEllP n 1).norm_map ς, lp.norm_eq_tsum_rpow (by norm_num)]
    simp
  exact h1.trans (hts.trans_eq hnorm)

theorem ModPhase.toPhaseFun_continuous {n : ℕ} (ς : ModPhase n 1) :
    Continuous (ModPhase.toPhaseFun ς) := by
  rw [continuous_iff_continuousAt]
  intro ⟨m, w⟩
  have hm : {m} ∈ 𝓝 m := (isOpen_discrete {m}).mem_nhds rfl
  have hslice : Continuous fun w' : Torus n ↦ ModPhase.toPhaseFun ς (m, w') := by
    have heq : (fun w' : Torus n ↦ ModPhase.toPhaseFun ς (m, w')) =
        fun w' ↦ ∑' r : Lat n, ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w' := by
      funext w'; exact ς.toPhaseFun_def (m, w')
    rw [heq]
    refine continuous_tsum (fun r ↦ by fun_prop) (ς.toPhaseFun_summable_slice m) fun r w' ↦ ?_
    rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  have hcont : ContinuousAt (fun z : Lat n × Torus n ↦ ModPhase.toPhaseFun ς (m, z.2)) (m, w) :=
    (hslice.comp continuous_snd).continuousAt
  refine hcont.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds hm] with z hz
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
  rcases z with ⟨z1, z2⟩
  dsimp only at hz ⊢
  rw [hz]

theorem ModPhase.toPhaseFun_aestronglyMeasurable {n : ℕ} (ς : ModPhase n 1) :
    AEStronglyMeasurable (ModPhase.toPhaseFun ς) (phaseMeas n) :=
  ς.toPhaseFun_continuous.aestronglyMeasurable

theorem ModPhase.eLpNorm_one_toPhaseFun_le {n : ℕ} (ς : ModPhase n 1) :
    eLpNorm (ModPhase.toPhaseFun ς) 1 (phaseMeas n) ≤ ENNReal.ofReal ‖ς‖ := by
  rw [eLpNorm_one_eq_lintegral_eNorm ς.toPhaseFun_aestronglyMeasurable,
    lintegral_phaseMeas ς.toPhaseFun_continuous.measurable.eNorm]
  have hslice : ∀ m : Lat n,
      (∫⁻ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w)‖ₑ) ≤
        ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖ₑ := fun m ↦ by
    calc (∫⁻ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w)‖ₑ)
        ≤ ∫⁻ _ : Torus n, ENNReal.ofReal (∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖) := by
          refine lintegral_mono fun w ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (ς.norm_toPhaseFun_le_slice m w)
      _ = ENNReal.ofReal (∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖) := by
          simp
      _ = ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖ₑ := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
            (ς.toPhaseFun_summable_slice m)]
          refine tsum_congr fun r ↦ ?_
          rw [ofReal_norm]
  have hprod : (∑' m : Lat n, ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖ₑ) =
      ∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 ς q‖ₑ :=
    (tsum_prod' (f := fun q : Lat n × Lat n ↦ ‖ModPhase.toEllP n 1 ς q‖ₑ)).symm
  have hnorm : (∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 ς q‖ₑ) = ENNReal.ofReal ‖ς‖ := by
    have h1 : (∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 ς q‖) = ‖ς‖ := by
      rw [← (ModPhase.toEllP n 1).norm_map ς, lp.norm_eq_tsum_rpow (by norm_num)]
      simp
    rw [← h1, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ς.toPhaseFun_summable_prod]
    exact tsum_congr fun q ↦ (ofReal_norm _).symm
  calc (∑' m : Lat n, ∫⁻ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w)‖ₑ)
      ≤ ∑' m : Lat n, ∑' r : Lat n, ‖ModPhase.toEllP n 1 ς (m, r)‖ₑ :=
        tsum_le_tsum hslice
    _ = ∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 ς q‖ₑ := hprod
    _ = ENNReal.ofReal ‖ς‖ := hnorm

theorem ModPhase.toPhaseFun_integrable {n : ℕ} (ς : ModPhase n 1) :
    Integrable (ModPhase.toPhaseFun ς) (phaseMeas n) := by
  rw [← MeasureTheory.memLp_one_iff_integrable]
  exact ς.eLpNorm_one_toPhaseFun_le.trans_lt ENNReal.ofReal_lt_top

theorem ModPhase.toPhaseFun_integrable_slice {n : ℕ} (ς : ModPhase n 1) (m : Lat n) :
    Integrable (fun w : Torus n ↦ ModPhase.toPhaseFun ς (m, w)) (volume : Measure (Torus n)) :=
  Integrable.of_bound
    (ς.toPhaseFun_continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ‖ς‖ (Eventually.of_forall fun w ↦ ς.norm_toPhaseFun_le (m, w))

theorem ModPhase.toPhaseFun_memLp_top {n : ℕ} (ς : ModPhase n 1) :
    MemLp (ModPhase.toPhaseFun ς) ∞ (phaseMeas n) := by
  rw [MemLp, eLpNorm_exponent_top ς.toPhaseFun_aestronglyMeasurable]
  have hle : eLpNormEssSup (ModPhase.toPhaseFun ς) (phaseMeas n) ≤ ENNReal.ofReal ‖ς‖ :=
    eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun z ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ς.norm_toPhaseFun_le z))
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Canonical $L^1(\mathbb{Z}^n \times \mathbb{T}^n)$ element for $\varsigma \in M^1$. -/
def ModPhase.toPhaseLpOne {n : ℕ} (ς : ModPhase n 1) : PhaseLp n 1 :=
  (MeasureTheory.memLp_one_iff_integrable.mpr ς.toPhaseFun_integrable).toLp
    (ModPhase.toPhaseFun ς)

theorem ModPhase.toPhaseLpOne_ae {n : ℕ} (ς : ModPhase n 1) :
    (ς.toPhaseLpOne : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] ModPhase.toPhaseFun ς :=
  (MeasureTheory.memLp_one_iff_integrable.mpr ς.toPhaseFun_integrable).coeFn_toLp

theorem ModPhase.norm_toPhaseLpOne_le {n : ℕ} (ς : ModPhase n 1) :
    ‖ς.toPhaseLpOne‖ ≤ ‖ς‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae ς.toPhaseLpOne_ae]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ς.eLpNorm_one_toPhaseFun_le).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg ς))

/-- Canonical $L^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$ element for $\varsigma \in M^1$. -/
def ModPhase.toPhaseLpInf {n : ℕ} (ς : ModPhase n 1) : PhaseLp n ∞ :=
  ς.toPhaseFun_memLp_top.toLp (ModPhase.toPhaseFun ς)

theorem ModPhase.toPhaseLpInf_ae {n : ℕ} (ς : ModPhase n 1) :
    (ς.toPhaseLpInf : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] ModPhase.toPhaseFun ς :=
  ς.toPhaseFun_memLp_top.coeFn_toLp

theorem ModPhase.norm_toPhaseLpInf_le {n : ℕ} (ς : ModPhase n 1) :
    ‖ς.toPhaseLpInf‖ ≤ ‖ς‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae ς.toPhaseLpInf_ae,
    eLpNorm_exponent_top ς.toPhaseFun_aestronglyMeasurable]
  have hle : eLpNormEssSup (ModPhase.toPhaseFun ς) (phaseMeas n) ≤ ENNReal.ofReal ‖ς‖ :=
    eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun z ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ς.norm_toPhaseFun_le z))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg ς))

theorem ModPhase.integral_toPhaseFun_mul_mFourier {n : ℕ} (ς : ModPhase n 1) (q : Lat n × Lat n) :
    (∫ w : Torus n, ModPhase.toPhaseFun ς (q.1, w) * UnitAddTorus.mFourier q.2 w) =
      ModPhase.toEllP n 1 ς q := by
  have hterm : ∀ w : Torus n, ModPhase.toPhaseFun ς (q.1, w) * UnitAddTorus.mFourier q.2 w =
      ∑' r : Lat n, ModPhase.toEllP n 1 ς (q.1, r) * UnitAddTorus.mFourier (q.2 - r) w := by
    intro w
    rw [ModPhase.toPhaseFun_def, ← tsum_mul_right]
    refine tsum_congr fun r ↦ ?_
    rw [show q.2 - r = -r + q.2 from by abel, UnitAddTorus.mFourier_add]
    ring
  have hint_tsum : (∫ w : Torus n, ∑' r : Lat n,
        ModPhase.toEllP n 1 ς (q.1, r) * UnitAddTorus.mFourier (q.2 - r) w) =
      ∑' r : Lat n, ∫ w : Torus n,
        ModPhase.toEllP n 1 ς (q.1, r) * UnitAddTorus.mFourier (q.2 - r) w := by
    refine integral_tsum (fun r ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    have hlt : (∑' r : Lat n, ENNReal.ofReal ‖ModPhase.toEllP n 1 ς (q.1, r)‖) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (ς.toPhaseFun_summable_slice q.1)]
      exact ENNReal.ofReal_lt_top
    refine ne_of_lt ((tsum_le_tsum fun r ↦ ?_).trans_lt hlt)
    refine le_of_eq ?_
    calc (∫⁻ w : Torus n,
            ‖ModPhase.toEllP n 1 ς (q.1, r) * UnitAddTorus.mFourier (q.2 - r) w‖ₑ)
        = ∫⁻ _ : Torus n, ENNReal.ofReal ‖ModPhase.toEllP n 1 ς (q.1, r)‖ := by
          refine lintegral_congr fun w ↦ ?_
          rw [← ofReal_norm, norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
      _ = ENNReal.ofReal ‖ModPhase.toEllP n 1 ς (q.1, r)‖ := by simp
  simp_rw [hterm]
  rw [hint_tsum]
  have hsingle : ∀ r : Lat n,
      (∫ w : Torus n, ModPhase.toEllP n 1 ς (q.1, r) * UnitAddTorus.mFourier (q.2 - r) w) =
        if r = q.2 then ModPhase.toEllP n 1 ς (q.1, r) else 0 := fun r ↦ by
    rw [integral_const_mul, integral_mFourier_eq_ite (q.2 - r)]
    by_cases hr : r = q.2
    · simp [hr]
    · have hne : q.2 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
      simp [hr, hne]
  simp_rw [hsingle, tsum_ite_eq]

/-! ### 2. $L^\infty(\mathbb{Z}^n \times \mathbb{T}^n) \hookrightarrow M^\infty$ and Pairing -/

private lemma ae_slice_phaseMeas {n : ℕ} {P : Lat n × Torus n → Prop}
    (h : ∀ᵐ z ∂phaseMeas n, P z) (m : Lat n) : ∀ᵐ w : Torus n, P (m, w) := by
  let S : Set (Lat n × Torus n) := toMeasurable (phaseMeas n) {z | ¬ P z}
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : phaseMeas n S = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  have hlin0 : ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂phaseMeas n = 0 := by
    rw [lintegral_indicator hS_meas, setLIntegral_one, hS0]
  rw [lintegral_phaseMeas (measurable_const.indicator hS_meas)] at hlin0
  have hm0 : ∫⁻ w : Torus n, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (m, w) = 0 :=
    (tsum_eq_zero_iff.mp hlin0) m
  have hslice_meas : MeasurableSet {w : Torus n | (m, w) ∈ S} :=
    hS_meas.preimage (measurable_const.prodMk measurable_id)
  have hvol0 : (volume : Measure (Torus n)) {w : Torus n | (m, w) ∈ S} = 0 := by
    rw [← setLIntegral_one, ← lintegral_indicator hslice_meas]
    convert hm0 using 1
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : (m, w) ∈ S <;> simp [Set.indicator, hw]
  have hsub : {w : Torus n | ¬ P (m, w)} ⊆ {w : Torus n | (m, w) ∈ S} := fun w hw ↦
    subset_toMeasurable (phaseMeas n) {z | ¬ P z} hw
  exact ae_iff.mpr (measure_mono_null hsub hvol0)

private lemma aeStronglyMeasurable_slice_phaseMeas {n : ℕ} {f : Lat n × Torus n → ℂ}
    (hf : AEStronglyMeasurable f (phaseMeas n)) (m : Lat n) :
    AEStronglyMeasurable (fun w : Torus n ↦ f (m, w)) (volume : Measure (Torus n)) := by
  let g : Lat n × Torus n → ℂ := hf.mk f
  have hg : Measurable fun w : Torus n ↦ g (m, w) :=
    hf.stronglyMeasurable_mk.measurable.comp (measurable_const.prodMk measurable_id)
  have hae : (fun w : Torus n ↦ f (m, w)) =ᵐ[volume] fun w : Torus n ↦ g (m, w) :=
    ae_slice_phaseMeas hf.ae_eq_mk m
  exact hg.aestronglyMeasurable.congr hae.symm

private lemma norm_le_phaseLp_top_ae_slice {n : ℕ} (F : PhaseLp n ∞) (m : Lat n) :
    ∀ᵐ w : Torus n, ‖(F : Lat n × Torus n → ℂ) (m, w)‖ ≤ ‖F‖ := by
  have hae : ∀ᵐ z ∂phaseMeas n, ‖(F : Lat n × Torus n → ℂ) z‖ ≤ ‖F‖ := by
    have h1 : ∀ᵐ z ∂phaseMeas n,
        ‖(F : Lat n × Torus n → ℂ) z‖ₑ ≤ eLpNormEssSup (⇑F) (phaseMeas n) :=
      ae_le_eLpNormEssSup
    have hnorm : eLpNormEssSup (⇑F) (phaseMeas n) = ENNReal.ofReal ‖F‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable F), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp F).eLpNorm_lt_top.ne]
    filter_upwards [h1] with z hz
    rw [hnorm, ← ofReal_norm] at hz
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg F)).mp hz
  exact ae_slice_phaseMeas hae m

/-- Embedding of $L^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$ into
$M^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$ via slicewise Fourier coefficients
$c(m, r) = \int_{\mathbb{T}^n} F(m, w) e^{2\pi i r \cdot w}\,dw$. -/
def PhaseLp.toModPhaseInf {n : ℕ} (F : PhaseLp n ∞) : ModPhase n ∞ :=
  (ModPhase.toEllP n ∞).symm
    ⟨fun q ↦ ∫ w : Torus n, (F : Lat n × Torus n → ℂ) (q.1, w) * UnitAddTorus.mFourier q.2 w,
      memℓp_infty ⟨‖F‖, by
        rintro _ ⟨q, rfl⟩
        have hae : ∀ᵐ w : Torus n,
            ‖(F : Lat n × Torus n → ℂ) (q.1, w) * UnitAddTorus.mFourier q.2 w‖ ≤ ‖F‖ := by
          filter_upwards [norm_le_phaseLp_top_ae_slice F q.1] with w hw
          simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using hw
        simpa using MeasureTheory.norm_integral_le_of_norm_le_const hae⟩⟩

theorem PhaseLp.toModPhaseInf_toEllP {n : ℕ} (F : PhaseLp n ∞) (q : Lat n × Lat n) :
    ModPhase.toEllP n ∞ (PhaseLp.toModPhaseInf F) q =
      ∫ w : Torus n, (F : Lat n × Torus n → ℂ) (q.1, w) * UnitAddTorus.mFourier q.2 w := by
  rw [PhaseLp.toModPhaseInf, ModPhase.toEllP_symm_apply]

theorem PhaseLp.norm_toModPhaseInf_le {n : ℕ} (F : PhaseLp n ∞) :
    ‖PhaseLp.toModPhaseInf F‖ ≤ ‖F‖ := by
  rw [← (ModPhase.toEllP n ∞).norm_map, lp.norm_eq_ciSup]
  refine ciSup_le fun q ↦ ?_
  rw [PhaseLp.toModPhaseInf_toEllP]
  have hae : ∀ᵐ w : Torus n,
      ‖(F : Lat n × Torus n → ℂ) (q.1, w) * UnitAddTorus.mFourier q.2 w‖ ≤ ‖F‖ := by
    filter_upwards [norm_le_phaseLp_top_ae_slice F q.1] with w hw
    simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using hw
  simpa using MeasureTheory.norm_integral_le_of_norm_le_const hae

@[simp]
theorem PhaseLp.toModPhaseInf_toPhaseLpInf {n : ℕ} (η : ModPhase n 1) :
    PhaseLp.toModPhaseInf η.toPhaseLpInf = ModPhase.mono le_top η := by
  apply (ModPhase.toEllP n ∞).injective
  ext q
  rw [PhaseLp.toModPhaseInf_toEllP, ModPhase.mono_toEllP]
  have hae := ae_slice_phaseMeas η.toPhaseLpInf_ae q.1
  calc (∫ w : Torus n, (η.toPhaseLpInf : Lat n × Torus n → ℂ) (q.1, w) *
          UnitAddTorus.mFourier q.2 w)
      = ∫ w : Torus n, ModPhase.toPhaseFun η (q.1, w) * UnitAddTorus.mFourier q.2 w := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with w hw
        rw [hw]
    _ = ModPhase.toEllP n 1 η q := η.integral_toPhaseFun_mul_mFourier q

theorem ModPhase.pairing_toModPhaseInf {n : ℕ} (ς : ModPhase n 1) (F : PhaseLp n ∞) :
    ModPhase.pairing ς (PhaseLp.toModPhaseInf F) =
      ∑' m : Lat n, ∫ w : Torus n,
        ModPhase.toPhaseFun ς (m, w) * conj ((F : Lat n × Torus n → ℂ) (m, w)) := by
  rw [ModPhase.pairing_def]
  have hsum_all : Summable fun q : Lat n × Lat n ↦
      ModPhase.toEllP n 1 ς q * conj (ModPhase.toEllP n ∞ (PhaseLp.toModPhaseInf F) q) := by
    refine ((ς.toPhaseFun_summable_prod.mul_right ‖F‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun q ↦ ?_).of_norm
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left
      ((lp.norm_apply_le_norm (by simp) _ q).trans
        ((ModPhase.toEllP n ∞).norm_map _ ▸ PhaseLp.norm_toModPhaseInf_le F))
      (norm_nonneg _)
  rw [hsum_all.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  have hslice_term : ∀ r : Lat n,
      ModPhase.toEllP n 1 ς (m, r) *
          conj (ModPhase.toEllP n ∞ (PhaseLp.toModPhaseInf F) (m, r)) =
        ∫ w : Torus n, (ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w) *
          conj ((F : Lat n × Torus n → ℂ) (m, w)) := fun r ↦ by
    rw [PhaseLp.toModPhaseInf_toEllP, ← integral_conj]
    have hfac : ∀ w : Torus n,
        ModPhase.toEllP n 1 ς (m, r) *
            conj ((F : Lat n × Torus n → ℂ) (m, w) * UnitAddTorus.mFourier r w) =
          (ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w) *
            conj ((F : Lat n × Torus n → ℂ) (m, w)) := fun w ↦ by
      rw [map_mul, conj_mFourier]; ring
    simp_rw [← integral_const_mul, hfac]
  simp_rw [hslice_term]
  have hint_tsum : (∑' r : Lat n, ∫ w : Torus n,
        (ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w) *
          conj ((F : Lat n × Torus n → ℂ) (m, w))) =
      ∫ w : Torus n, ∑' r : Lat n,
        (ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w) *
          conj ((F : Lat n × Torus n → ℂ) (m, w)) := by
    refine (integral_tsum (fun r ↦ ?_) ?_).symm
    · exact ((UnitAddTorus.mFourier (-r)).continuous.const_mul _).aestronglyMeasurable.mul
        ((continuous_star.comp_aestronglyMeasurable
          (aeStronglyMeasurable_slice_phaseMeas (Lp.aestronglyMeasurable F) m)))
    · have hlt : (∑' r : Lat n, ENNReal.ofReal (‖ModPhase.toEllP n 1 ς (m, r)‖ * ‖F‖)) < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((ς.toPhaseFun_summable_slice m).mul_right ‖F‖)]
        exact ENNReal.ofReal_lt_top
      refine ne_of_lt ((tsum_le_tsum fun r ↦ ?_).trans_lt hlt)
      calc (∫⁻ w : Torus n, ‖(ModPhase.toEllP n 1 ς (m, r) * UnitAddTorus.mFourier (-r) w) *
              conj ((F : Lat n × Torus n → ℂ) (m, w))‖ₑ)
          ≤ ∫⁻ _ : Torus n, ENNReal.ofReal (‖ModPhase.toEllP n 1 ς (m, r)‖ * ‖F‖) := by
            refine lintegral_mono_ae ?_
            filter_upwards [norm_le_phaseLp_top_ae_slice F m] with w hw
            rw [← ofReal_norm, norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one,
              Complex.norm_conj]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
        _ = ENNReal.ofReal (‖ModPhase.toEllP n 1 ς (m, r)‖ * ‖F‖) := by simp
  rw [hint_tsum]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [tsum_mul_right, ModPhase.toPhaseFun_def]

theorem ModPhase.pairing_toModPhaseInf_mono {n : ℕ} (F : PhaseLp n ∞) (η : ModPhase n 1) :
    ModPhase.pairing (PhaseLp.toModPhaseInf F) (ModPhase.mono (le_rfl : (1 : ℝ≥0∞) ≤ 1) η) =
      ∑' m : Lat n, ∫ w : Torus n,
        (F : Lat n × Torus n → ℂ) (m, w) * conj (ModPhase.toPhaseFun η (m, w)) := by
  have h1 := ModPhase.pairing_toModPhaseInf η F
  have hsym : ModPhase.pairing (PhaseLp.toModPhaseInf F) (ModPhase.mono le_rfl η) =
      conj (ModPhase.pairing η (PhaseLp.toModPhaseInf F)) := by
    rw [ModPhase.pairing_def, ModPhase.pairing_def, Complex.conj_tsum]
    refine tsum_congr fun q ↦ ?_
    have hq1 : (starRingEnd ℂ) (ModPhase.toEllP n 1 η q) =
        conj (ModPhase.toEllP n 1 (ModPhase.mono le_rfl η) q) := by
      rw [ModPhase.mono_toEllP]
    have hq2 : (starRingEnd ℂ) (conj (ModPhase.toEllP n ∞ (PhaseLp.toModPhaseInf F) q)) =
        ModPhase.toEllP n ∞ (PhaseLp.toModPhaseInf F) q :=
      starRingEnd_self_apply _
    rw [map_mul, hq1, hq2, mul_comm]
  rw [hsym, h1, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [map_mul, starRingEnd_self_apply, mul_comm]

theorem ModPhase.pairing_eq_tsum_integral {n : ℕ} (ς η : ModPhase n 1) :
    ModPhase.pairing ς (ModPhase.mono le_top η) =
      ∑' m : Lat n, ∫ w : Torus n,
        ModPhase.toPhaseFun ς (m, w) * conj (ModPhase.toPhaseFun η (m, w)) := by
  rw [← PhaseLp.toModPhaseInf_toPhaseLpInf η, ModPhase.pairing_toModPhaseInf]
  refine tsum_congr fun m ↦ integral_congr_ae ?_
  filter_upwards [ae_slice_phaseMeas η.toPhaseLpInf_ae m] with w hw
  rw [hw]

/-! ### 3. The $M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ Product Estimate (`eq46`, `eq48`) -/

private lemma lintegral_mul_le_eLpNorm_count {n : ℕ} {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [hpq : q₁.HolderConjugate q₂]
    {u v : Lat n → ℝ≥0∞} :
    ∫⁻ m : Lat n, u m * v m ∂Measure.count ≤
      eLpNorm u q₁ Measure.count * eLpNorm v q₂ Measure.count := by
  have hu_m : AEMeasurable u Measure.count := (measurable_of_countable u).aemeasurable
  have hv_m : AEMeasurable v Measure.count := (measurable_of_countable v).aemeasurable
  have hinv := ENNReal.HolderConjugate.inv_add_inv_eq_one q₁ q₂
  rcases eq_or_ne q₁ 1 with rfl | hq1_ne1
  · have hq2_inv : q₂⁻¹ = 0 := by
      rw [inv_one] at hinv
      by_contra h0
      exact (ENNReal.lt_add_right ENNReal.one_ne_top h0).ne' hinv
    have hq2 : q₂ = ∞ := ENNReal.inv_eq_zero.mp hq2_inv
    subst hq2
    rw [eLpNorm_one_eq_lintegral_eNorm hu_m.aestronglyMeasurable,
      eLpNorm_exponent_top hv_m.aestronglyMeasurable]
    have hsup : ∀ m : Lat n, v m ≤ eLpNormEssSup v Measure.count := fun m ↦
      (Measure.ae_count_iff.mp (ae_le_eLpNormEssSup (f := v) (μ := Measure.count))) m
    calc ∫⁻ m, u m * v m ∂Measure.count
        ≤ ∫⁻ m, u m * eLpNormEssSup v Measure.count ∂Measure.count :=
          lintegral_mono fun m ↦ by gcongr; exact hsup m
      _ = (∫⁻ m, ‖u m‖ₑ ∂Measure.count) * eLpNormEssSup v Measure.count := by
          rw [lintegral_mul_const _ (measurable_of_countable u)]; simp
  · rcases eq_or_ne q₁ ∞ with rfl | hq1_top
    · have hq2 : q₂ = 1 := by
        simp only [ENNReal.inv_top, zero_add] at hinv
        exact ENNReal.inv_eq_one.mp hinv
      subst hq2
      rw [eLpNorm_one_eq_lintegral_eNorm hv_m.aestronglyMeasurable,
        eLpNorm_exponent_top hu_m.aestronglyMeasurable]
      have hsup : ∀ m : Lat n, u m ≤ eLpNormEssSup u Measure.count := fun m ↦
        (Measure.ae_count_iff.mp (ae_le_eLpNormEssSup (f := u) (μ := Measure.count))) m
      calc ∫⁻ m, u m * v m ∂Measure.count
          ≤ ∫⁻ m, eLpNormEssSup u Measure.count * v m ∂Measure.count :=
            lintegral_mono fun m ↦ by gcongr; exact hsup m
        _ = eLpNormEssSup u Measure.count * ∫⁻ m, ‖v m‖ₑ ∂Measure.count := by
            rw [lintegral_const_mul _ (measurable_of_countable v)]; simp
    · have hq1_lt : 1 < q₁ := lt_of_le_of_ne Fact.out (Ne.symm hq1_ne1)
      have hq1_0 : q₁ ≠ 0 := (zero_lt_one.trans hq1_lt).ne'
      have hq2_top : q₂ ≠ ∞ := by
        intro h2
        rw [h2, ENNReal.inv_top, add_zero] at hinv
        exact hq1_ne1 (ENNReal.inv_eq_one.mp hinv)
      have hq2_0 : q₂ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      have hr1 : 1 < q₁.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq1_top).mpr hq1_lt
      have hsum_inv : q₁.toReal⁻¹ + q₂.toReal⁻¹ = 1 := by
        have h1 : q₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq1_0
        have h2 : q₂⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq2_0
        have heq := congrArg ENNReal.toReal hinv
        rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_inv, ENNReal.toReal_inv,
          ENNReal.toReal_one] at heq
      have hreal : q₁.toReal.HolderConjugate q₂.toReal :=
        Real.holderConjugate_iff.mpr ⟨hr1, hsum_inv⟩
      have hholder : ∫⁻ m : Lat n, u m * v m ∂Measure.count ≤
          (∫⁻ m : Lat n, u m ^ q₁.toReal ∂Measure.count) ^ (1 / q₁.toReal) *
            (∫⁻ m : Lat n, v m ^ q₂.toReal ∂Measure.count) ^ (1 / q₂.toReal) := by
        simpa [Pi.mul_apply] using
          ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hreal hu_m hv_m
      have he1 : eLpNorm u q₁ Measure.count =
          (∫⁻ m : Lat n, u m ^ q₁.toReal ∂Measure.count) ^ (1 / q₁.toReal) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq1_0 hq1_top hu_m.aestronglyMeasurable]
        simp
      have he2 : eLpNorm v q₂ Measure.count =
          (∫⁻ m : Lat n, v m ^ q₂.toReal ∂Measure.count) ^ (1 / q₂.toReal) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq2_0 hq2_top hv_m.aestronglyMeasurable]
        simp
      rwa [he1, he2]

private lemma eLpNorm_discrete_conv_le {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (g f : Lat n → ℂ) :
    eLpNorm (fun m : Lat n ↦ ∫⁻ k : Lat n, ‖g (k - m)‖ₑ * ‖f k‖ₑ ∂Measure.count) q
        Measure.count ≤
      eLpNorm g 1 Measure.count * eLpNorm f q Measure.count := by
  let K : Lat n → Lat n → ℝ≥0∞ := fun m k ↦ ‖g (k - m)‖ₑ
  have hg_m : AEStronglyMeasurable g Measure.count :=
    (measurable_of_countable g).aestronglyMeasurable
  have hf_m : AEStronglyMeasurable f Measure.count :=
    (measurable_of_countable f).aestronglyMeasurable
  have hg1 : ∀ (e : Lat n ≃ Lat n), (∑' k : Lat n, ‖g (e k)‖ₑ) = eLpNorm g 1 Measure.count :=
    fun e ↦ by
      rw [e.tsum_eq (fun r ↦ ‖g r‖ₑ), eLpNorm_one_eq_lintegral_eNorm hg_m, lintegral_count]
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := Measure.count) (ν := Measure.count)
    (k := K) (hk := (measurable_of_countable (Function.uncurry K)).aemeasurable)
    (g := fun k ↦ ‖f k‖ₑ) (hg := (measurable_of_countable _).aemeasurable) hq
    (hA := Eventually.of_forall fun m ↦ by
      rw [lintegral_count]
      let e : Lat n ≃ Lat n :=
        { toFun := fun k ↦ k - m
          invFun := fun r ↦ r + m
          left_inv := fun k ↦ by simp
          right_inv := fun r ↦ by simp }
      exact (hg1 e).le)
    (hB := Eventually.of_forall fun k ↦ by
      rw [lintegral_count]
      let e : Lat n ≃ Lat n :=
        { toFun := fun m ↦ k - m
          invFun := fun r ↦ k - r
          left_inv := fun m ↦ by simp
          right_inv := fun r ↦ by simp }
      exact (hg1 e).le)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  by_cases h0 : eLpNorm g 1 Measure.count = 0
  · have hg0 : ∀ r : Lat n, g r = 0 := fun r ↦
      Measure.ae_count_iff.mp ((eLpNorm_eq_zero_iff one_ne_zero).mp h0) r
    simp [hg0]
  · by_cases htop : eLpNorm g 1 Measure.count = ∞
    · by_cases hf0 : eLpNorm f q Measure.count = 0
      · have hf_eq : ∀ k : Lat n, f k = 0 := fun k ↦
          Measure.ae_count_iff.mp ((eLpNorm_eq_zero_iff hq0).mp hf0) k
        simp [hf_eq]
      · rw [htop, ENNReal.top_mul hf0]
        exact le_top
    · rw [← ENNReal.rpow_add _ _ h0 htop, sub_add_cancel, ENNReal.rpow_one] at hschur
      simpa [K, MeasureTheory.eLpNorm_eNorm f hf_m] using hschur

/-- Exact Fourier–lattice mode coefficients of the STFT product
$(m, w) \mapsto V_{g_1} f(m, w)\, \overline{V_{g_2} h(m, w)}$. -/
def stftProdCoeff {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂) (mr : Lat n × Lat n) : ℂ :=
  ∑' k : Lat n,
    ModSpace.toEllP n q₁ f k * conj (ModSpace.toEllP n 1 g₁ (k - mr.1)) *
      conj (ModSpace.toEllP n q₂ h (k - mr.2)) * ModSpace.toEllP n 1 g₂ (k - mr.2 - mr.1)

private lemma stftProdCoeff_memℓp_and_norm {n : ℕ} {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [q₁.HolderConjugate q₂]
    (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂) :
    Memℓp (stftProdCoeff g₁ g₂ f h) 1 ∧
      ∑' mr : Lat n × Lat n, ‖stftProdCoeff g₁ g₂ f h mr‖ ≤
        ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by
  let g₁' := ModSpace.toEllP n 1 g₁
  let g₂' := ModSpace.toEllP n 1 g₂
  let f' := ModSpace.toEllP n q₁ f
  let h' := ModSpace.toEllP n q₂ h
  let A : Lat n → ℝ≥0∞ := fun m ↦ ∫⁻ k : Lat n, ‖g₁' (k - m)‖ₑ * ‖f' k‖ₑ ∂Measure.count
  let B : Lat n → ℝ≥0∞ := fun m ↦ ∫⁻ j : Lat n, ‖g₂' (j - m)‖ₑ * ‖h' j‖ₑ ∂Measure.count
  have hA_le : eLpNorm A q₁ Measure.count ≤ ENNReal.ofReal (‖g₁‖ * ‖f‖) := by
    calc eLpNorm A q₁ Measure.count
        ≤ eLpNorm (⇑g₁') 1 Measure.count * eLpNorm (⇑f') q₁ Measure.count :=
          eLpNorm_discrete_conv_le Fact.out (⇑g₁') (⇑f')
      _ = ENNReal.ofReal ‖g₁‖ * ENNReal.ofReal ‖f‖ := by
          rw [eLpNorm_count_eq_ofReal_norm, eLpNorm_count_eq_ofReal_norm,
            (ModSpace.toEllP n 1).norm_map, (ModSpace.toEllP n q₁).norm_map]
      _ = ENNReal.ofReal (‖g₁‖ * ‖f‖) := (ENNReal.ofReal_mul (norm_nonneg g₁)).symm
  have hB_le : eLpNorm B q₂ Measure.count ≤ ENNReal.ofReal (‖g₂‖ * ‖h‖) := by
    calc eLpNorm B q₂ Measure.count
        ≤ eLpNorm (⇑g₂') 1 Measure.count * eLpNorm (⇑h') q₂ Measure.count :=
          eLpNorm_discrete_conv_le Fact.out (⇑g₂') (⇑h')
      _ = ENNReal.ofReal ‖g₂‖ * ENNReal.ofReal ‖h‖ := by
          rw [eLpNorm_count_eq_ofReal_norm, eLpNorm_count_eq_ofReal_norm,
            (ModSpace.toEllP n 1).norm_map, (ModSpace.toEllP n q₂).norm_map]
      _ = ENNReal.ofReal (‖g₂‖ * ‖h‖) := (ENNReal.ofReal_mul (norm_nonneg g₂)).symm
  have hen_le : ∑' mr : Lat n × Lat n, ‖stftProdCoeff g₁ g₂ f h mr‖ₑ ≤
      ENNReal.ofReal (‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖) := by
    have hpt : ∀ mr : Lat n × Lat n, ‖stftProdCoeff g₁ g₂ f h mr‖ₑ ≤
        ∑' k : Lat n, (‖f' k‖ₑ * ‖g₁' (k - mr.1)‖ₑ) *
          (‖h' (k - mr.2)‖ₑ * ‖g₂' (k - mr.2 - mr.1)‖ₑ) := fun mr ↦ by
      refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun k ↦ ?_)
      dsimp only
      rw [eNorm_mul, eNorm_mul, eNorm_mul]
      simp_rw [← ofReal_norm, Complex.norm_conj]
      exact le_of_eq (by ring)
    calc ∑' mr : Lat n × Lat n, ‖stftProdCoeff g₁ g₂ f h mr‖ₑ
        ≤ ∑' mr : Lat n × Lat n, ∑' k : Lat n,
            (‖f' k‖ₑ * ‖g₁' (k - mr.1)‖ₑ) * (‖h' (k - mr.2)‖ₑ * ‖g₂' (k - mr.2 - mr.1)‖ₑ) :=
          tsum_le_tsum hpt
      _ = ∑' m : Lat n, ∑' r : Lat n, ∑' k : Lat n,
            (‖f' k‖ₑ * ‖g₁' (k - m)‖ₑ) * (‖h' (k - r)‖ₑ * ‖g₂' (k - r - m)‖ₑ) :=
          tsum_prod'
      _ = ∑' m : Lat n, ∑' k : Lat n, ∑' r : Lat n,
            (‖f' k‖ₑ * ‖g₁' (k - m)‖ₑ) * (‖h' (k - r)‖ₑ * ‖g₂' (k - r - m)‖ₑ) := by
          refine tsum_congr fun m ↦ tsum_comm
      _ = ∑' m : Lat n, (∑' k : Lat n, ‖g₁' (k - m)‖ₑ * ‖f' k‖ₑ) *
            (∑' j : Lat n, ‖g₂' (j - m)‖ₑ * ‖h' j‖ₑ) := by
          refine tsum_congr fun m ↦ ?_
          have h1 : ∀ k : Lat n,
              (∑' r : Lat n, (‖f' k‖ₑ * ‖g₁' (k - m)‖ₑ) *
                (‖h' (k - r)‖ₑ * ‖g₂' (k - r - m)‖ₑ)) =
                (‖g₁' (k - m)‖ₑ * ‖f' k‖ₑ) * (∑' j : Lat n, ‖g₂' (j - m)‖ₑ * ‖h' j‖ₑ) := by
            intro k
            rw [ENNReal.tsum_mul_left, mul_comm ‖f' k‖ₑ ‖g₁' (k - m)‖ₑ]
            congr 1
            exact ((Equiv.subLeft k).tsum_eq fun j ↦ ‖h' j‖ₑ * ‖g₂' (j - m)‖ₑ).trans
              (tsum_congr fun j ↦ mul_comm _ _)
          simp_rw [h1, ENNReal.tsum_mul_right]
      _ = ∫⁻ m : Lat n, A m * B m ∂Measure.count := by
          rw [lintegral_count]
          refine tsum_congr fun m ↦ ?_
          simp only [A, B, lintegral_count]
      _ ≤ eLpNorm A q₁ Measure.count * eLpNorm B q₂ Measure.count :=
          lintegral_mul_le_eLpNorm_count
      _ ≤ ENNReal.ofReal (‖g₁‖ * ‖f‖) * ENNReal.ofReal (‖g₂‖ * ‖h‖) :=
          mul_le_mul' hA_le hB_le
      _ = ENNReal.ofReal (‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg g₁) (norm_nonneg f))]
          congr 1; ring
  have hmem : Memℓp (stftProdCoeff g₁ g₂ f h) 1 := by
    rw [← memLp_count_iff_memℓp _ le_rfl, MemLp,
      eLpNorm_count_eq_tsum _ one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one]
    exact hen_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have hsum_norm : Summable fun mr : Lat n × Lat n ↦ ‖stftProdCoeff g₁ g₂ f h mr‖ := by
    simpa using hmem.summable one_pos
  have heq : ENNReal.ofReal (∑' mr : Lat n × Lat n, ‖stftProdCoeff g₁ g₂ f h mr‖) =
      ∑' mr : Lat n × Lat n, ‖stftProdCoeff g₁ g₂ f h mr‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_norm]
    exact tsum_congr fun mr ↦ ofReal_norm _
  rw [← heq] at hen_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hen_le

/-- The STFT product $V_{g_1} f \cdot \overline{V_{g_2} h}$ as a genuine element of
$M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ whenever $g_1, g_2 \in M^1(\mathbb{Z}^n)$,
$f \in M^{q_1}(\mathbb{Z}^n)$, and $h \in M^{q_2}(\mathbb{Z}^n)$ ($1/q_1 + 1/q_2 = 1$). -/
def stftProdModPhase {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [q₁.HolderConjugate q₂]
    (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂) : ModPhase n 1 :=
  (ModPhase.toEllP n 1).symm ⟨stftProdCoeff g₁ g₂ f h, (stftProdCoeff_memℓp_and_norm g₁ g₂ f h).1⟩

theorem stftProdModPhase_toEllP {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂)
    (mr : Lat n × Lat n) :
    ModPhase.toEllP n 1 (stftProdModPhase g₁ g₂ f h) mr = stftProdCoeff g₁ g₂ f h mr := by
  rw [stftProdModPhase, ModPhase.toEllP_symm_apply]

theorem stftProdModPhase_norm_le {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂) :
    ‖stftProdModPhase g₁ g₂ f h‖ ≤ ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by
  rw [← (ModPhase.toEllP n 1).norm_map, lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  have heq : (∑' mr : Lat n × Lat n, ‖ModPhase.toEllP n 1 (stftProdModPhase g₁ g₂ f h) mr‖) =
      ∑' mr : Lat n × Lat n, ‖stftProdCoeff g₁ g₂ f h mr‖ :=
    tsum_congr fun mr ↦ by rw [stftProdModPhase_toEllP]
  rw [heq]
  exact (stftProdCoeff_memℓp_and_norm g₁ g₂ f h).2

@[simp]
theorem stftProdModPhase_toPhaseFun {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂)
    (z : Lat n × Torus n) :
    ModPhase.toPhaseFun (stftProdModPhase g₁ g₂ f h) z =
      stftFun (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n q₁ f)) z *
        conj (stftFun (⇑(ModSpace.toEllP n 1 g₂)) (⇑(ModSpace.toEllP n q₂ h)) z) := by
  rcases z with ⟨m, w⟩
  have hs1 : Summable fun k : Lat n ↦
      ‖ModSpace.toEllP n q₁ f k * conj (ModSpace.toEllP n 1 g₁ (k - m)) *
        UnitAddTorus.mFourier (-k) w‖ := by
    have hg1 : Summable fun k : Lat n ↦
        ‖ModSpace.toEllP n q₁ f‖ * ‖ModSpace.toEllP n 1 g₁ (k - m)‖ :=
      ((Equiv.subRight m).summable_iff (f := fun r ↦ ‖ModSpace.toEllP n 1 g₁ r‖)).mpr
        (by simpa using (lp.memℓp (ModSpace.toEllP n 1 g₁)).summable one_pos) |>.mul_left _
    refine hg1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, UnitAddTorus.norm_mFourier_apply, mul_one]
    exact mul_le_mul_of_nonneg_right
      (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (ModSpace.toEllP n q₁ f) k)
      (norm_nonneg _)
  have hs2 : Summable fun j : Lat n ↦
      ‖conj (ModSpace.toEllP n q₂ h j) * ModSpace.toEllP n 1 g₂ (j - m) *
        UnitAddTorus.mFourier j w‖ := by
    have hg2 : Summable fun j : Lat n ↦
        ‖ModSpace.toEllP n q₂ h‖ * ‖ModSpace.toEllP n 1 g₂ (j - m)‖ :=
      ((Equiv.subRight m).summable_iff (f := fun r ↦ ‖ModSpace.toEllP n 1 g₂ r‖)).mpr
        (by simpa using (lp.memℓp (ModSpace.toEllP n 1 g₂)).summable one_pos) |>.mul_left _
    refine hg2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, UnitAddTorus.norm_mFourier_apply, mul_one]
    exact mul_le_mul_of_nonneg_right
      (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (ModSpace.toEllP n q₂ h) j)
      (norm_nonneg _)
  have hstft1 : stftFun (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n q₁ f)) (m, w) =
      ∑' k : Lat n, ModSpace.toEllP n q₁ f k * conj (ModSpace.toEllP n 1 g₁ (k - m)) *
        UnitAddTorus.mFourier (-k) w :=
    stftFun_apply _ _ m w
  have hstft2 : conj (stftFun (⇑(ModSpace.toEllP n 1 g₂)) (⇑(ModSpace.toEllP n q₂ h)) (m, w)) =
      ∑' j : Lat n, conj (ModSpace.toEllP n q₂ h j) * ModSpace.toEllP n 1 g₂ (j - m) *
        UnitAddTorus.mFourier j w := by
    rw [stftFun_apply _ _ m w, Complex.conj_tsum]
    refine tsum_congr fun j ↦ ?_
    have hcj : (starRingEnd ℂ) (ModSpace.toEllP n q₂ h j) = conj (ModSpace.toEllP n q₂ h j) := rfl
    have hcj2 : (starRingEnd ℂ) (conj (ModSpace.toEllP n 1 g₂ (j - m))) =
        ModSpace.toEllP n 1 g₂ (j - m) :=
      starRingEnd_self_apply _
    rw [map_mul, map_mul, hcj, hcj2, conj_mFourier, neg_neg]
  rw [hstft1, hstft2, tsum_mul_tsum_of_summable_norm hs1 hs2]
  let e : Lat n × Lat n ≃ Lat n × Lat n :=
    { toFun := fun p ↦ (p.1 - p.2, p.1)
      invFun := fun q ↦ (q.2, q.2 - q.1)
      left_inv := fun ⟨k, j⟩ ↦ by simp
      right_inv := fun ⟨r, k⟩ ↦ by simp }
  have hpt_eq : ∀ p : Lat n × Lat n,
      (ModSpace.toEllP n q₁ f p.1 * conj (ModSpace.toEllP n 1 g₁ (p.1 - m)) *
          UnitAddTorus.mFourier (-p.1) w) *
        (conj (ModSpace.toEllP n q₂ h p.2) * ModSpace.toEllP n 1 g₂ (p.2 - m) *
          UnitAddTorus.mFourier p.2 w) =
        ModSpace.toEllP n q₁ f (e p).2 * conj (ModSpace.toEllP n 1 g₁ ((e p).2 - m)) *
          conj (ModSpace.toEllP n q₂ h ((e p).2 - (e p).1)) *
          ModSpace.toEllP n 1 g₂ ((e p).2 - (e p).1 - m) * UnitAddTorus.mFourier (-(e p).1) w := by
    rintro ⟨k, j⟩
    change (ModSpace.toEllP n q₁ f k * conj (ModSpace.toEllP n 1 g₁ (k - m)) *
          UnitAddTorus.mFourier (-k) w) *
        (conj (ModSpace.toEllP n q₂ h j) * ModSpace.toEllP n 1 g₂ (j - m) *
          UnitAddTorus.mFourier j w) =
      ModSpace.toEllP n q₁ f k * conj (ModSpace.toEllP n 1 g₁ (k - m)) *
        conj (ModSpace.toEllP n q₂ h (k - (k - j))) *
        ModSpace.toEllP n 1 g₂ (k - (k - j) - m) * UnitAddTorus.mFourier (-(k - j)) w
    have hsub : k - (k - j) = j := by abel
    have hfour : UnitAddTorus.mFourier (-k) w * UnitAddTorus.mFourier j w =
        UnitAddTorus.mFourier (-(k - j)) w := by
      rw [← UnitAddTorus.mFourier_add, show -k + j = -(k - j) from by abel]
    rw [hsub, ← hfour]
    ring
  have he : (∑' p : Lat n × Lat n,
        (ModSpace.toEllP n q₁ f p.1 * conj (ModSpace.toEllP n 1 g₁ (p.1 - m)) *
          UnitAddTorus.mFourier (-p.1) w) *
        (conj (ModSpace.toEllP n q₂ h p.2) * ModSpace.toEllP n 1 g₂ (p.2 - m) *
          UnitAddTorus.mFourier p.2 w)) =
      ∑' q : Lat n × Lat n,
        ModSpace.toEllP n q₁ f q.2 * conj (ModSpace.toEllP n 1 g₁ (q.2 - m)) *
          conj (ModSpace.toEllP n q₂ h (q.2 - q.1)) *
          ModSpace.toEllP n 1 g₂ (q.2 - q.1 - m) * UnitAddTorus.mFourier (-q.1) w := by
    calc _ = ∑' p : Lat n × Lat n,
          (ModSpace.toEllP n q₁ f (e p).2 * conj (ModSpace.toEllP n 1 g₁ ((e p).2 - m)) *
            conj (ModSpace.toEllP n q₂ h ((e p).2 - (e p).1)) *
            ModSpace.toEllP n 1 g₂ ((e p).2 - (e p).1 - m) *
            UnitAddTorus.mFourier (-(e p).1) w) :=
          tsum_congr hpt_eq
      _ = _ := e.tsum_eq fun q : Lat n × Lat n ↦
          ModSpace.toEllP n q₁ f q.2 * conj (ModSpace.toEllP n 1 g₁ (q.2 - m)) *
            conj (ModSpace.toEllP n q₂ h (q.2 - q.1)) *
            ModSpace.toEllP n 1 g₂ (q.2 - q.1 - m) * UnitAddTorus.mFourier (-q.1) w
  have hsum_rk : Summable fun q : Lat n × Lat n ↦
      ModSpace.toEllP n q₁ f q.2 * conj (ModSpace.toEllP n 1 g₁ (q.2 - m)) *
        conj (ModSpace.toEllP n q₂ h (q.2 - q.1)) *
        ModSpace.toEllP n 1 g₂ (q.2 - q.1 - m) * UnitAddTorus.mFourier (-q.1) w := by
    have hprod_norm : Summable fun p : Lat n × Lat n ↦
        ‖ModSpace.toEllP n q₁ f p.1 * conj (ModSpace.toEllP n 1 g₁ (p.1 - m)) *
            UnitAddTorus.mFourier (-p.1) w‖ *
          ‖conj (ModSpace.toEllP n q₂ h p.2) * ModSpace.toEllP n 1 g₂ (p.2 - m) *
            UnitAddTorus.mFourier p.2 w‖ :=
      Summable.mul_of_nonneg hs1 hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hpair_norm : Summable fun p : Lat n × Lat n ↦
        ‖(ModSpace.toEllP n q₁ f p.1 * conj (ModSpace.toEllP n 1 g₁ (p.1 - m)) *
            UnitAddTorus.mFourier (-p.1) w) *
          (conj (ModSpace.toEllP n q₂ h p.2) * ModSpace.toEllP n 1 g₂ (p.2 - m) *
            UnitAddTorus.mFourier p.2 w)‖ :=
      hprod_norm.congr fun p ↦ (norm_mul _ _).symm
    exact (e.summable_iff).mp (hpair_norm.of_norm.congr hpt_eq)
  rw [he, hsum_rk.tsum_prod, ModPhase.toPhaseFun_def]
  refine tsum_congr fun r ↦ ?_
  have hmr : stftProdCoeff g₁ g₂ f h (m, r) * UnitAddTorus.mFourier (-r) w =
      ∑' k : Lat n, ModSpace.toEllP n q₁ f k * conj (ModSpace.toEllP n 1 g₁ (k - m)) *
        conj (ModSpace.toEllP n q₂ h (k - r)) * ModSpace.toEllP n 1 g₂ (k - r - m) *
        UnitAddTorus.mFourier (-r) w := by
    rw [stftProdCoeff, tsum_mul_right]
  rw [← hmr, stftProdModPhase_toEllP]

theorem stftFun_conj_mul_integrable {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂) :
    Integrable (fun z : Lat n × Torus n ↦
      stftFun (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n q₁ f)) z *
        conj (stftFun (⇑(ModSpace.toEllP n 1 g₂)) (⇑(ModSpace.toEllP n q₂ h)) z))
      (phaseMeas n) := by
  simpa only [← stftProdModPhase_toPhaseFun g₁ g₂ f h] using
    (stftProdModPhase g₁ g₂ f h).toPhaseFun_integrable

theorem stftProdModPhase_swap_conj {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h : ModSpace n q₂)
    (z : Lat n × Torus n) :
    conj (ModPhase.toPhaseFun (stftProdModPhase g₂ g₁ h f) z) =
      stftFun (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n q₁ f)) z *
        conj (stftFun (⇑(ModSpace.toEllP n 1 g₂)) (⇑(ModSpace.toEllP n q₂ h)) z) := by
  have : q₂.HolderConjugate q₁ := ENNReal.HolderConjugate.symm
  rw [stftProdModPhase_toPhaseFun, map_mul, starRingEnd_self_apply, mul_comm]

end Papers.arxiv_2202_10791

end
