module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2206_02908.PolyCTForward
public import Papers.arxiv_2206_02908.SimplexProjection
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.BoundedVariation.Compactness

/-!
# Simplex-Constrained BV Regularizers and Global BV Compactness

This module formalizes in Lean with standard axioms the material-domain regularization functionals
and global bounded-variation compactness in Sections 2.2, 2.3, and 3.6 of Georgios Papanikos and
Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT reconstruction, sensor
denoising and material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.lpToL1`, `Papers.arxiv_2206_02908.matLpToL1`,
  `Papers.arxiv_2206_02908.boxAdmissibleToLp`: finite-measure
  $L^q(\Omega) \hookrightarrow L^1(\Omega)$ continuous linear embeddings and $L^\infty$-bounded
  lifting from $L^1(\Omega)$ to $L^p(\Omega)$ for bounded open domains $\Omega$.
* `Papers.arxiv_2206_02908.IsSimplexAdmissible`, `Papers.arxiv_2206_02908.pureMaterialLp`:
  pointwise a.e. probability-simplex admissibility on $\Omega$, pure-material basis distributions,
  convexity, and $L^1$-closedness.
* `Papers.arxiv_2206_02908.regR1`, `Papers.arxiv_2206_02908.regR2`,
  `Papers.arxiv_2206_02908.regAlphaBeta`: the total-variation simplex regularizer $R_1$, the
  concave purity-promoting quadratic regularizer
  $R_2(\boldsymbol{w}) = -\frac{1}{2} \int_\Omega |\boldsymbol{w} - \mathbf{1}/N_{\mathrm{mat}}|^2
  \,\mathrm{d}\mathcal{L}^n$, and the combined regularizer $R^{\alpha,\beta}$, including sharp
  global bounds, pure-material minimality of $R_2$, Fr\'echet concavity inequality, properness,
  convexity of $R_1$, and sequential $L^1$-lower semicontinuity.
* `Papers.arxiv_2206_02908.tendsto_Lq_of_tendsto_L1_of_ae_bounds`,
  `Papers.arxiv_2206_02908.tendsto_Lq_of_tendsto_L1_of_isBoxAdmissible`,
  `Papers.arxiv_2206_02908.exists_subseq_tendsto_L1_of_boxAdmissible_totalVariationOn_le`,
  `Papers.arxiv_2206_02908.exists_subseq_tendsto_Lq_of_boxAdmissible_totalVariationOn_le`:
  global $\mathrm{BV}(\Omega) \cap L^\infty(\Omega) \hookrightarrow L^q(\Omega)$
  ($1 \le q < \infty$) sequential compactness for $[0, 1]$-valued material fields on bounded
  open $\Omega$.

## Source correspondence

* Section 2.2 ("Regularization functional"):
  * Simplex admissibility and regularizers $R_1$, $R_2$, $R^{\alpha,\beta}$ (`IsSimplexAdmissible`,
    `pureMaterialLp`, `regR1`, `regR2`, `regAlphaBeta`, `regR2_bounds_of_isSimplexAdmissible`,
    `regR2_ge_paper_lower_bound`, `regR2_pureMaterialLp`, `regR2_pureMaterialLp_le`,
    `regR2_sub_le_inner_deriv`, `regR1_le_liminf_of_tendsto_L1`,
    `regAlphaBeta_ge_lower_bound`, `regAlphaBeta_lt_top_iff`,
    `regAlphaBeta_le_liminf_of_tendsto_L1`).
* Section 2.3 ("Well-posedness analysis") and Section 3.6 (Step 1 of convergence proof):
  * Global $[0, 1]$-valued $\mathrm{BV}(\Omega) \hookrightarrow L^q(\Omega)$ sequential compactness
    (`exists_subseq_tendsto_L1_of_boxAdmissible_totalVariationOn_le`,
    `exists_subseq_tendsto_Lq_of_boxAdmissible_totalVariationOn_le`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2206_02908

/-! ### 1. Finite-Measure $L^p$ Embeddings and Simplex-Admissible Fields -/

section EmbeddingsAndSimplex

/-- For a bounded open domain $\Omega \subset \mathbb{R}^n$, the restricted Lebesgue measure
`domainMeasure Ω` has finite total mass. -/
theorem volume_opens_lt_top {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
  hΩb.measure_lt_top

/-- Continuous linear embedding $L^q(\Omega) \hookrightarrow L^1(\Omega)$ on a bounded open
domain $\Omega$ for $1 \le q \le \infty$. -/
def lpToL1 {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [hq : Fact (1 ≤ q)] :
    Lp ℝ q (domainMeasure Ω) →L[ℝ] Lp ℝ 1 (domainMeasure Ω) :=
  have := isFiniteMeasure_domainMeasure hΩb
  let C : ℝ := ((domainMeasure Ω Set.univ) ^ (1 - 1 / q.toReal)).toReal
  LinearMap.mkContinuous
    { toFun u := ((Lp.memLp u).mono_exponent hq.out).toLp u
      map_add' u v := by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).mono_exponent hq.out),
          Lp.coeFn_add ((Lp.memLp u).mono_exponent hq.out |>.toLp u)
            ((Lp.memLp v).mono_exponent hq.out |>.toLp v),
          MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent hq.out),
          MemLp.coeFn_toLp ((Lp.memLp v).mono_exponent hq.out),
          Lp.coeFn_add u v] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' c u := by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • u)).mono_exponent hq.out),
          Lp.coeFn_smul c ((Lp.memLp u).mono_exponent hq.out |>.toLp u),
          MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent hq.out),
          Lp.coeFn_smul c u] with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    C fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        Lp.norm_toLp _ ((Lp.memLp u).mono_exponent hq.out), Lp.norm_def]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := domainMeasure Ω) (f := (u : EuclideanSpace ℝ (Fin n) → ℝ))
        hq.out (Lp.aestronglyMeasurable u)
      simp only [ENNReal.toReal_one, div_one] at hle
      have hfin : (domainMeasure Ω Set.univ) ^ (1 - 1 / q.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr <| by
          rcases eq_or_lt_of_le (le_top : q ≤ ⊤) with rfl | hqlt
          · simp
          · exact div_le_one_of_le₀
              (by simpa using ENNReal.toReal_mono hqlt.ne hq.out) ENNReal.toReal_nonneg)
          (measure_ne_top _ _)
      have hmul : eLpNorm (u : EuclideanSpace ℝ (Fin n) → ℝ) q (domainMeasure Ω) *
          (domainMeasure Ω Set.univ) ^ (1 - 1 / q.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hfin
      have hto := ENNReal.toReal_mono hmul hle
      rwa [ENNReal.toReal_mul, mul_comm] at hto

/-- Representative agreement: `(lpToL1 hΩb q u)` equals `u` a.e. on $\Omega$. -/
theorem coeFn_lpToL1 {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [hq : Fact (1 ≤ q)] (u : Lp ℝ q (domainMeasure Ω)) :
    (lpToL1 hΩb q u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] u := by
  have := isFiniteMeasure_domainMeasure hΩb
  exact MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent hq.out)

/-- Componentwise embedding $(L^q(\Omega))^{N_{\mathrm{mat}}} \to (L^1(\Omega))^{N_{\mathrm{mat}}}$
on a bounded open domain $\Omega$. -/
def matLpToL1 {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    MaterialDistributionLp Ω 1 Nmat :=
  fun i ↦ lpToL1 hΩb q (w i)

/-- Unfolded definition of `matLpToL1`. -/
theorem matLpToL1_def {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) :
    matLpToL1 hΩb q w i = lpToL1 hΩb q (w i) := by
  simp [matLpToL1]

/-- Representative agreement for `matLpToL1`: `(matLpToL1 hΩb q w i)` equals `w i` a.e. -/
theorem coeFn_matLpToL1 {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) :
    (matLpToL1 hΩb q w i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] w i := by
  rw [matLpToL1_def]; exact coeFn_lpToL1 hΩb q (w i)

/-- Continuity of `matLpToL1 hΩb q`. -/
theorem continuous_matLpToL1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (matLpToL1 hΩb q (Nmat := Nmat)) :=
  continuous_pi fun i ↦ (lpToL1 hΩb q).continuous.comp (continuous_apply i)

private lemma memLp_of_isBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsBoxAdmissible w) (i : Fin Nmat) :
    MemLp (w i : EuclideanSpace ℝ (Fin n) → ℝ) p (domainMeasure Ω) := by
  have := isFiniteMeasure_domainMeasure hΩb
  have hmem : ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z ∧ w i z ≤ 1 := (isBoxAdmissible_def w).mp hw i
  exact MemLp.of_bound (Lp.aestronglyMeasurable (w i)) 1
    (hmem.mono fun _ hz ↦ by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hz.1], hz.2⟩)

/-- Every box-admissible $L^1(\Omega)$ material field is essentially bounded and therefore
belongs to $(L^p(\Omega))^{N_{\mathrm{mat}}}$ for any exponent $p : \mathbb{R}_{\ge 0}^\infty$. -/
def boxAdmissibleToLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsBoxAdmissible w) :
    MaterialDistributionLp Ω p Nmat :=
  fun i ↦ (memLp_of_isBoxAdmissible hΩb p hw i).toLp (w i)

/-- Representative agreement for `boxAdmissibleToLp`. -/
theorem coeFn_boxAdmissibleToLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsBoxAdmissible w) (i : Fin Nmat) :
    (boxAdmissibleToLp hΩb p hw i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] w i :=
  MemLp.coeFn_toLp (memLp_of_isBoxAdmissible hΩb p hw i)

/-- Box admissibility is preserved by `boxAdmissibleToLp`. -/
theorem isBoxAdmissible_boxAdmissibleToLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsBoxAdmissible w) :
    IsBoxAdmissible (boxAdmissibleToLp hΩb p hw) := by
  rw [isBoxAdmissible_def]
  intro i
  filter_upwards [coeFn_boxAdmissibleToLp hΩb p hw i, (isBoxAdmissible_def w).mp hw i]
    with z hz hbd
  simpa [hz] using hbd

/-- Almost-everywhere probability-simplex constraint $\boldsymbol{w}(z) \in \Delta$ for
$\boldsymbol{w} \in (L^q(\Omega))^{N_{\mathrm{mat}}}$: $w_i \ge 0$ a.e. for every $i$ and
$\sum_i w_i = 1$ a.e. on $\Omega$. -/
def IsSimplexAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) : Prop :=
  (∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z) ∧
    (∀ᵐ z ∂domainMeasure Ω, ∑ i : Fin Nmat, w i z = 1)

/-- Unfolded definition of `IsSimplexAdmissible`. -/
theorem isSimplexAdmissible_def {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) :
    IsSimplexAdmissible w ↔
      (∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z) ∧
        (∀ᵐ z ∂domainMeasure Ω, ∑ i : Fin Nmat, w i z = 1) := Iff.rfl

/-- Simp characterization of `IsSimplexAdmissible`. -/
@[simp, grind =]
theorem isSimplexAdmissible_iff {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    {w : MaterialDistributionLp Ω q Nmat} :
    IsSimplexAdmissible w ↔
      (∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z) ∧
        (∀ᵐ z ∂domainMeasure Ω, ∑ i : Fin Nmat, w i z = 1) := Iff.rfl

/-- Every simplex-admissible material distribution satisfies $0 \le w_i \le 1$ a.e. on $\Omega$. -/
theorem IsSimplexAdmissible.isBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsSimplexAdmissible w) :
    IsBoxAdmissible w := by
  rw [isBoxAdmissible_def]
  intro i
  filter_upwards [eventually_all.mpr hw.1, hw.2] with z hnn hsum
  refine ⟨hnn i, ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)

/-- Every simplex-admissible material distribution is nonnegative a.e. on $\Omega$. -/
theorem IsSimplexAdmissible.isNonnegMaterial {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsSimplexAdmissible w) :
    IsNonnegMaterial w := by
  rw [isNonnegMaterial_def]
  exact hw.1

private lemma isSimplexAdmissible_iff_of_ae {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {p q : ℝ≥0∞}
    {u : MaterialDistributionLp Ω p Nmat} {v : MaterialDistributionLp Ω q Nmat}
    (hae : ∀ i : Fin Nmat, (u i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] v i) :
    IsSimplexAdmissible u ↔ IsSimplexAdmissible v := by
  have hall : ∀ᵐ z ∂domainMeasure Ω, ∀ i : Fin Nmat,
      (u i : EuclideanSpace ℝ (Fin n) → ℝ) z = v i z :=
    eventually_all.mpr hae
  constructor <;> rintro ⟨hnn, hsum⟩ <;> refine ⟨fun i ↦ ?_, ?_⟩
  · filter_upwards [hnn i, hae i] with z hz heq; rwa [← heq]
  · filter_upwards [hsum, hall] with z hs heq; simpa [heq] using hs
  · filter_upwards [hnn i, hae i] with z hz heq; rwa [heq]
  · filter_upwards [hsum, hall] with z hs heq; simpa [heq] using hs

/-- `matLpToL1` preserves `IsSimplexAdmissible`. -/
theorem isSimplexAdmissible_matLpToL1_iff {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    IsSimplexAdmissible (matLpToL1 hΩb q w) ↔ IsSimplexAdmissible w :=
  isSimplexAdmissible_iff_of_ae fun i ↦ coeFn_matLpToL1 hΩb q w i

/-- `boxAdmissibleToLp` preserves `IsSimplexAdmissible`. -/
theorem isSimplexAdmissible_boxAdmissibleToLp_iff {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsBoxAdmissible w) :
    IsSimplexAdmissible (boxAdmissibleToLp hΩb p hw) ↔ IsSimplexAdmissible w :=
  isSimplexAdmissible_iff_of_ae fun i ↦ coeFn_boxAdmissibleToLp hΩb p hw i

/-- Pointwise a.e. membership in `probSimplex Nmat` is equivalent to `IsSimplexAdmissible`. -/
theorem isSimplexAdmissible_iff_ae_mem_probSimplex {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) :
    IsSimplexAdmissible w ↔
      ∀ᵐ z ∂domainMeasure Ω, WithLp.toLp 2 (fun i : Fin Nmat ↦ w i z) ∈ probSimplex Nmat := by
  rw [isSimplexAdmissible_iff]
  constructor
  · rintro ⟨hnn, hsum⟩
    filter_upwards [eventually_all.mpr hnn, hsum] with z hz1 hz2
    rw [mem_probSimplex_iff]
    exact ⟨hz1, hz2⟩
  · intro hmem
    refine ⟨fun i ↦ hmem.mono fun z hz ↦ (mem_probSimplex_iff.mp hz).1 i,
      hmem.mono fun z hz ↦ (mem_probSimplex_iff.mp hz).2⟩

/-- Pure-material constant distribution `pureMaterialLp hΩb q j` with component `j` equal to
constant $1$ and all other components $0$ on bounded open $\Omega$. -/
def pureMaterialLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) (j : Fin Nmat) : MaterialDistributionLp Ω q Nmat :=
  have := isFiniteMeasure_domainMeasure hΩb
  fun i ↦ (memLp_const (if i = j then (1 : ℝ) else 0)).toLp _

/-- Almost-everywhere formula for `pureMaterialLp hΩb q j`. -/
theorem coeFn_pureMaterialLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) (j i : Fin Nmat) :
    (pureMaterialLp hΩb q j i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun _ ↦ if i = j then (1 : ℝ) else 0 :=
  have := isFiniteMeasure_domainMeasure hΩb
  MemLp.coeFn_toLp (memLp_const (if i = j then (1 : ℝ) else 0))

/-- Every pure-material field `pureMaterialLp hΩb q j` is simplex-admissible. -/
theorem isSimplexAdmissible_pureMaterial {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) (j : Fin Nmat) :
    IsSimplexAdmissible (pureMaterialLp hΩb q j) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · filter_upwards [coeFn_pureMaterialLp hΩb q j i] with z hz
    rw [hz]; split_ifs <;> norm_num
  · have hae : ∀ᵐ z ∂domainMeasure Ω, ∀ i : Fin Nmat,
        (pureMaterialLp hΩb q j i : EuclideanSpace ℝ (Fin n) → ℝ) z =
          if i = j then (1 : ℝ) else 0 :=
      eventually_all.mpr fun i ↦ coeFn_pureMaterialLp hΩb q j i
    filter_upwards [hae] with z hz
    simp [hz]

/-- Every pure-material field has vanishing total variation on $\Omega$. -/
theorem totalVariationOn_pureMaterialLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) (j i : Fin Nmat) :
    TauCeti.totalVariationOn volume Ω
        (pureMaterialLp hΩb q j i : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  rw [TauCeti.totalVariationOn_congr_ae (coeFn_pureMaterialLp hΩb q j i)]
  exact TauCeti.totalVariationOn_const _

/-- Every pure-material field belongs to $\mathrm{BV}(\Omega)$ in each component. -/
theorem memBV_pureMaterialLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (j i : Fin Nmat) :
    TauCeti.MemBV volume Ω
      (pureMaterialLp hΩb 1 j i : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [TauCeti.memBV_iff]
  refine ⟨L1.integrable_coeFn _, ?_⟩
  rw [totalVariationOn_pureMaterialLp hΩb 1 j i]
  exact ENNReal.zero_lt_top

/-- Convexity of the set of simplex-admissible material distributions in
$(L^q(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem convex_isSimplexAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (q : ℝ≥0∞) :
    Convex ℝ {w : MaterialDistributionLp Ω q Nmat | IsSimplexAdmissible w} := by
  intro u hu v hv a b ha hb hab
  rw [Set.mem_ofPred_eq, isSimplexAdmissible_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · filter_upwards [hu.1 i, hv.1 i, Lp.coeFn_add (a • u i) (b • v i),
      Lp.coeFn_smul a (u i), Lp.coeFn_smul b (v i)] with z hu_nn hv_nn hadd hsm1 hsm2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm1 hsm2 ⊢
    rw [hadd, hsm1, hsm2]
    exact add_nonneg (mul_nonneg ha hu_nn) (mul_nonneg hb hv_nn)
  · have hae : ∀ᵐ z ∂domainMeasure Ω, ∀ i : Fin Nmat,
        ((a • u + b • v) i : EuclideanSpace ℝ (Fin n) → ℝ) z = a * u i z + b * v i z := by
      rw [eventually_all]
      intro i
      filter_upwards [Lp.coeFn_add (a • u i) (b • v i), Lp.coeFn_smul a (u i),
        Lp.coeFn_smul b (v i)] with z hadd hsm1 hsm2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm1 hsm2 ⊢
      rw [hadd, hsm1, hsm2]
    filter_upwards [hae, hu.2, hv.2] with z hz hu_sum hv_sum
    simp_rw [hz, Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum, hv_sum, mul_one, hab]

private lemma exists_subseq_tendsto_ae_pi_L1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat} {w : MaterialDistributionLp Ω 1 Nmat}
    (htend : Tendsto wk atTop (𝓝 w)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω,
        Tendsto (fun m ↦ wk (φ m) i z) atTop (𝓝 (w i z)) := by
  have hpi : ∀ m : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : Fin Nmat, i.val < m → ∀ᵐ z ∂domainMeasure Ω,
        Tendsto (fun k ↦ wk (φ k) i z) atTop (𝓝 (w i z)) := by
    intro m
    induction m with
    | zero =>
      exact ⟨id, strictMono_id, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨φ, hφ_mono, hφ_ae⟩ := ih
      by_cases hm : m < Nmat
      · let i₀ : Fin Nmat := ⟨m, hm⟩
        have hcomp : Tendsto (fun k ↦ wk (φ k) i₀) atTop (𝓝 (w i₀)) :=
          ((tendsto_pi_nhds.mp htend) i₀).comp hφ_mono.tendsto_atTop
        obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
          (tendstoInMeasure_of_tendsto_Lp hcomp).exists_seq_tendsto_ae
        refine ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · filter_upwards [hφ_ae i hlt] with z hz
          exact hz.comp hψ_mono.tendsto_atTop
        · have hieq : i = i₀ := Fin.ext heq
          subst hieq
          exact hψ_ae
      · refine ⟨φ, hφ_mono, fun i hi ↦ ?_⟩
        have hlt : i.val < m := (Nat.lt_succ_iff.mp hi).lt_of_ne fun heq ↦
          hm (heq ▸ i.isLt)
        exact hφ_ae i hlt
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hpi Nmat
  exact ⟨φ, hφ_mono, fun i ↦ hφ_ae i i.isLt⟩

/-- Sequential $L^1(\Omega)$-closedness of `IsSimplexAdmissible`: if $w_k \to w$ in
$(L^1(\Omega))^{N_{\mathrm{mat}}}$ and each $w_k$ is simplex-admissible, then $w$ is
simplex-admissible. -/
theorem isSimplexAdmissible_of_tendsto_L1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat} {w : MaterialDistributionLp Ω 1 Nmat}
    (htend : Tendsto wk atTop (𝓝 w)) (hwk : ∀ k, IsSimplexAdmissible (wk k)) :
    IsSimplexAdmissible w := by
  obtain ⟨φ, _, hφ_ae⟩ := exists_subseq_tendsto_ae_pi_L1 htend
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hnn : ∀ᵐ z ∂domainMeasure Ω, ∀ m, 0 ≤ wk (φ m) i z :=
      ae_all_iff.mpr fun m ↦ (hwk (φ m)).1 i
    filter_upwards [hφ_ae i, hnn] with z hz_lim hz_nn
    exact ge_of_tendsto hz_lim (Eventually.of_forall hz_nn)
  · have hsum : ∀ᵐ z ∂domainMeasure Ω, ∀ m, ∑ i : Fin Nmat, wk (φ m) i z = 1 :=
      ae_all_iff.mpr fun m ↦ (hwk (φ m)).2
    filter_upwards [eventually_all.mpr hφ_ae, hsum] with z hz_lim hz_sum
    have hlim_sum : Tendsto (fun m ↦ ∑ i : Fin Nmat, wk (φ m) i z) atTop
        (𝓝 (∑ i : Fin Nmat, w i z)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ hz_lim i
    have hconst : Tendsto (fun m ↦ ∑ i : Fin Nmat, wk (φ m) i z) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr fun m ↦ (hz_sum m).symm
    exact tendsto_nhds_unique hlim_sum hconst

end EmbeddingsAndSimplex

/-! ### 2. Regularization Functionals $R_1$, $R_2$, and $R^{\alpha,\beta}$ -/

section Regularizers

/-- Total-variation plus simplex-indicator regularizer
$R_1(\boldsymbol{w}) = \sum_{i=1}^{N_{\mathrm{mat}}} \mathrm{TV}(w_i) + \int_\Omega
\iota_\Delta(\boldsymbol{w})\,\mathrm{d}\mathcal{L}^n$ on $(L^1(\Omega))^{N_{\mathrm{mat}}}$. -/
def regR1 {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (w : MaterialDistributionLp Ω 1 Nmat) : EReal := by
  classical
  exact if IsSimplexAdmissible w ∧ ∀ i : Fin Nmat, TauCeti.totalVariationOn volume Ω (w i) < ⊤
    then (((∑ i : Fin Nmat, (TauCeti.totalVariationOn volume Ω (w i)).toReal) : ℝ) : EReal)
    else ⊤

/-- Unfolded definition of `regR1`. -/
theorem regR1_def {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (w : MaterialDistributionLp Ω 1 Nmat) :
    regR1 w =
      @ite EReal
        (IsSimplexAdmissible w ∧ ∀ i : Fin Nmat, TauCeti.totalVariationOn volume Ω (w i) < ⊤)
        (Classical.propDecidable _)
        (((∑ i : Fin Nmat, (TauCeti.totalVariationOn volume Ω (w i)).toReal) : ℝ) : EReal)
        ⊤ := by
  rw [regR1]
  congr!

/-- `regR1` is always nonnegative (and in particular never takes the value `⊥`). -/
theorem regR1_nonneg {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (w : MaterialDistributionLp Ω 1 Nmat) : 0 ≤ regR1 w := by
  classical
  rw [regR1_def]
  split_ifs
  · exact EReal.coe_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  · exact le_top

/-- `regR1 w` never takes the value `⊥`. -/
theorem regR1_ne_bot {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (w : MaterialDistributionLp Ω 1 Nmat) : regR1 w ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (regR1_nonneg w)

/-- Finiteness characterization of `regR1`: `regR1 w < ⊤` iff `w` is simplex-admissible and each
component belongs to $\mathrm{BV}(\Omega)$. -/
theorem regR1_lt_top_iff {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (w : MaterialDistributionLp Ω 1 Nmat) :
    regR1 w < ⊤ ↔
      IsSimplexAdmissible w ∧ ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w i) := by
  classical
  rw [regR1_def]
  split_ifs with h
  · constructor
    · intro _
      exact ⟨h.1, fun i ↦ TauCeti.memBV_iff.mpr ⟨L1.integrable_coeFn (w i), h.2 i⟩⟩
    · intro _; exact EReal.coe_lt_top _
  · constructor
    · intro hlt; exact ((lt_irrefl (⊤ : EReal)) hlt).elim
    · intro hw; exact (h ⟨hw.1, fun i ↦ (hw.2 i).totalVariationOn_lt_top⟩).elim

/-- Formula for `regR1 w` in terms of `ENNReal.toEReal` whenever `IsSimplexAdmissible w`. -/
theorem regR1_eq_sum_totalVariationOn {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsSimplexAdmissible w) :
    regR1 w = ∑ i : Fin Nmat, (TauCeti.totalVariationOn volume Ω (w i)).toEReal := by
  classical
  rw [regR1_def]
  by_cases hfin : ∀ i : Fin Nmat, TauCeti.totalVariationOn volume Ω (w i) < ⊤
  · rw [ite_eq_left ⟨hw, hfin⟩]
    clear hw
    induction (Finset.univ : Finset (Fin Nmat)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]
      congr 1
      have hne : ((TauCeti.totalVariationOn volume Ω (w i) : ℝ≥0∞) : EReal) ≠ ⊤ :=
        EReal.coe_ennreal_eq_top_iff.not.mpr (hfin i).ne
      rw [← EReal.toReal_coe_ennreal, EReal.coe_toReal hne (EReal.coe_ennreal_ne_bot _)]
  · rw [ite_eq_right (fun h ↦ hfin h.2)]
    push Not at hfin
    obtain ⟨i₀, hi₀⟩ := hfin
    have htop_i₀ : (TauCeti.totalVariationOn volume Ω (w i₀)).toEReal = ⊤ := by
      rw [top_le_iff.mp hi₀, EReal.coe_ennreal_top]
    have hsplit :
        ∑ i ∈ (Finset.univ : Finset (Fin Nmat)),
            (TauCeti.totalVariationOn volume Ω (w i)).toEReal =
          (TauCeti.totalVariationOn volume Ω (w i₀)).toEReal +
            ∑ i ∈ (Finset.univ : Finset (Fin Nmat)).erase i₀,
              (TauCeti.totalVariationOn volume Ω (w i)).toEReal :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    rw [hsplit, htop_i₀, EReal.top_add_of_ne_bot]
    refine Finset.sum_induction _ (fun x : EReal ↦ x ≠ ⊥)
      (fun a b ha hb ↦ (EReal.add_eq_bot_iff.not.mpr (not_or.mpr ⟨ha, hb⟩)))
      (EReal.coe_ne_bot 0) (fun j _ ↦ EReal.coe_ennreal_ne_bot _)

/-- Exact formula `(regR1 w).toReal = ∑ i, (totalVariationOn volume Ω (w i)).toReal` whenever
`regR1 w ≠ ⊤`. -/
theorem toReal_regR1_eq {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {w : MaterialDistributionLp Ω 1 Nmat} (hw : regR1 w ≠ ⊤) :
    (regR1 w).toReal = ∑ i : Fin Nmat, (TauCeti.totalVariationOn volume Ω (w i)).toReal := by
  classical
  have hlt : regR1 w < ⊤ := hw.lt_top
  rw [regR1_lt_top_iff] at hlt
  rw [regR1_def, ite_eq_left ⟨hlt.1, fun i ↦ (hlt.2 i).totalVariationOn_lt_top⟩, EReal.toReal_coe]

/-- At any pure-material field `pureMaterialLp hΩb 1 j`, `regR1` vanishes. -/
theorem regR1_pureMaterialLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (j : Fin Nmat) :
    regR1 (pureMaterialLp hΩb 1 j) = 0 := by
  classical
  have hadm := isSimplexAdmissible_pureMaterial hΩb 1 j
  have htv : ∀ i, TauCeti.totalVariationOn volume Ω (pureMaterialLp hΩb 1 j i) < ⊤ := fun i ↦ by
    rw [totalVariationOn_pureMaterialLp hΩb 1 j i]; exact ENNReal.zero_lt_top
  rw [regR1_def, ite_eq_left ⟨hadm, htv⟩]
  simp [totalVariationOn_pureMaterialLp]

/-- `regR1` is proper whenever $N_{\mathrm{mat}} \ge 1$ and $\Omega$ is bounded. -/
theorem isProper_regR1 {n Nmat : ℕ} [NeZero Nmat]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    TauCeti.IsProper (regR1 (n := n) (Nmat := Nmat) (Ω := Ω)) := by
  rw [TauCeti.isProper_iff]
  exact ⟨regR1_ne_bot, pureMaterialLp hΩb 1 ⟨0, NeZero.pos Nmat⟩,
    by rw [regR1_pureMaterialLp]; exact EReal.coe_ne_top 0⟩

/-- Convexity of the real epigraph of `regR1`. -/
theorem convex_epigraph_regR1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} :
    Convex ℝ {p : MaterialDistributionLp Ω 1 Nmat × ℝ | regR1 p.1 ≤ p.2} := by
  rintro ⟨u, r₁⟩ hr₁ ⟨v, r₂⟩ hr₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hr₁ hr₂ ⊢
  have hu_lt : regR1 u < ⊤ := lt_of_le_of_lt hr₁ (EReal.coe_lt_top r₁)
  have hv_lt : regR1 v < ⊤ := lt_of_le_of_lt hr₂ (EReal.coe_lt_top r₂)
  obtain ⟨hu_adm, hu_bv⟩ := (regR1_lt_top_iff u).mp hu_lt
  obtain ⟨hv_adm, hv_bv⟩ := (regR1_lt_top_iff v).mp hv_lt
  have hcomb_adm : IsSimplexAdmissible (a • u + b • v) :=
    convex_isSimplexAdmissible 1 hu_adm hv_adm ha hb hab
  have htv_comb (i : Fin Nmat) :
      TauCeti.totalVariationOn volume Ω ((a • u + b • v) i) ≤
        ENNReal.ofReal a * TauCeti.totalVariationOn volume Ω (u i) +
          ENNReal.ofReal b * TauCeti.totalVariationOn volume Ω (v i) := by
    have hae : ((a • u + b • v) i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
        (a • (u i : EuclideanSpace ℝ (Fin n) → ℝ)) +
          (b • (v i : EuclideanSpace ℝ (Fin n) → ℝ)) := by
      filter_upwards [Lp.coeFn_add (a • u i) (b • v i), Lp.coeFn_smul a (u i),
        Lp.coeFn_smul b (v i)] with z h1 h2 h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    rw [TauCeti.totalVariationOn_congr_ae hae]
    have hadd := TauCeti.totalVariationOn_add_le
      (v := b • (v i : EuclideanSpace ℝ (Fin n) → ℝ))
      (IntegrableOn.locallyIntegrableOn
        ((L1.integrable_coeFn (u i)).smul a))
    refine hadd.trans (add_le_add ?_ ?_)
    · rw [TauCeti.totalVariationOn_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ha]
    · rw [TauCeti.totalVariationOn_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hb]
  have hcomb_fin : ∀ i : Fin Nmat,
      TauCeti.totalVariationOn volume Ω ((a • u + b • v) i) < ⊤ := fun i ↦
    (htv_comb i).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu_bv i).totalVariationOn_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hv_bv i).totalVariationOn_lt_top⟩)
  classical
  rw [regR1_def, ite_eq_left ⟨hcomb_adm, hcomb_fin⟩, EReal.coe_le_coe_iff]
  have hreal_tv (i : Fin Nmat) :
      (TauCeti.totalVariationOn volume Ω ((a • u + b • v) i)).toReal ≤
        a * (TauCeti.totalVariationOn volume Ω (u i)).toReal +
          b * (TauCeti.totalVariationOn volume Ω (v i)).toReal := by
    have hfin_rhs : ENNReal.ofReal a * TauCeti.totalVariationOn volume Ω (u i) +
        ENNReal.ofReal b * TauCeti.totalVariationOn volume Ω (v i) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_bv i).totalVariationOn_lt_top.ne,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hv_bv i).totalVariationOn_lt_top.ne⟩
    have h := ENNReal.toReal_mono hfin_rhs (htv_comb i)
    rwa [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_bv i).totalVariationOn_lt_top.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hv_bv i).totalVariationOn_lt_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb] at h
  have hu_r : (regR1 u).toReal ≤ r₁ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hu_lt.ne (regR1_ne_bot u)]; exact hr₁
  have hv_r : (regR1 v).toReal ≤ r₂ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hv_lt.ne (regR1_ne_bot v)]; exact hr₂
  rw [toReal_regR1_eq hu_lt.ne] at hu_r
  rw [toReal_regR1_eq hv_lt.ne] at hv_r
  calc ∑ i : Fin Nmat, (TauCeti.totalVariationOn volume Ω ((a • u + b • v) i)).toReal
      ≤ ∑ i : Fin Nmat, (a * (TauCeti.totalVariationOn volume Ω (u i)).toReal +
          b * (TauCeti.totalVariationOn volume Ω (v i)).toReal) :=
        Finset.sum_le_sum fun i _ ↦ hreal_tv i
    _ = a * (∑ i : Fin Nmat, (TauCeti.totalVariationOn volume Ω (u i)).toReal) +
          b * (∑ i : Fin Nmat, (TauCeti.totalVariationOn volume Ω (v i)).toReal) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * r₁ + b * r₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hu_r ha) (mul_le_mul_of_nonneg_left hv_r hb)

private lemma ennreal_toEReal_le_liminf {α : Type*} {f : Filter α} {a : ℝ≥0∞} {u : α → ℝ≥0∞}
    (h : a ≤ liminf u f) : (a : EReal) ≤ liminf (fun x ↦ (u x : EReal)) f := by
  rw [le_liminf_iff]
  intro c hc_lt
  by_cases hcn : c < 0
  · exact Eventually.of_forall fun x ↦ lt_of_lt_of_le hcn (EReal.coe_ennreal_nonneg _)
  · push Not at hcn
    lift c to ℝ≥0∞ using hcn
    rw [EReal.coe_ennreal_lt_coe_ennreal_iff] at hc_lt
    have hev := eventually_lt_of_lt_liminf (hc_lt.trans_le h)
    exact hev.mono fun x hx ↦ EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hx

private lemma sum_liminf_le_liminf_sum {ι α : Type*} {f : Filter α} (s : Finset ι)
    (u : ι → α → EReal) :
    ∑ i ∈ s, liminf (fun x ↦ u i x) f ≤ liminf (fun x ↦ ∑ i ∈ s, u i x) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases f.eq_or_neBot with rfl | _
    · simp
    · simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    calc liminf (fun x ↦ u i x) f + ∑ j ∈ s, liminf (fun x ↦ u j x) f
        ≤ liminf (fun x ↦ u i x) f + liminf (fun x ↦ ∑ j ∈ s, u j x) f :=
          add_le_add le_rfl ih
      _ ≤ liminf (fun x ↦ u i x + ∑ j ∈ s, u j x) f := EReal.le_liminf_add
      _ = liminf (fun x ↦ ∑ j ∈ insert i s, u j x) f := by
          simp_rw [Finset.sum_insert hi]

private lemma totalVariationOn_le_liminf_of_tendsto_L1 {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {uk : ℕ → Lp ℝ 1 (domainMeasure Ω)} {u : Lp ℝ 1 (domainMeasure Ω)}
    (htend : Tendsto uk atTop (𝓝 u)) :
    TauCeti.totalVariationOn volume Ω (u : EuclideanSpace ℝ (Fin n) → ℝ) ≤
      liminf (fun m ↦
        TauCeti.totalVariationOn volume Ω (uk m : EuclideanSpace ℝ (Fin n) → ℝ)) atTop := by
  refine TauCeti.totalVariationOn_le_liminf
    (Eventually.of_forall fun m ↦ IntegrableOn.locallyIntegrableOn (L1.integrable_coeFn (uk m)))
    (IntegrableOn.locallyIntegrableOn (L1.integrable_coeFn u)) fun K _ hKΩ ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.mp htend) (fun _ ↦ zero_le) fun m ↦ ?_
  change (∫⁻ x in K, ‖uk m x - u x‖ₑ) ≤ edist (uk m) u
  rw [L1.edist_def]
  simpa only [eDist_eq_eNorm_sub] using lintegral_mono_set hKΩ

/-- Sequential $L^1(\Omega)$-lower semicontinuity of `regR1`. -/
theorem regR1_le_liminf_of_tendsto_L1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat} {w : MaterialDistributionLp Ω 1 Nmat}
    (htend : Tendsto wk atTop (𝓝 w)) :
    regR1 w ≤ liminf (fun k ↦ regR1 (wk k)) atTop := by
  by_cases hlim_top : liminf (fun k ↦ regR1 (wk k)) atTop = ⊤
  · rw [hlim_top]; exact le_top
  rw [le_liminf_iff]
  intro c hc_lt
  by_contra hnot
  have hfreq_le : ∃ᶠ k in atTop, regR1 (wk k) ≤ c :=
    (Filter.not_eventually.mp hnot).mono fun _ hk ↦ le_of_not_gt hk
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact (not_top_lt hc_lt).elim
  obtain ⟨φ, hφ_mono, hφ_le⟩ := extraction_of_frequently_atTop hfreq_le
  have hφ_adm : ∀ m, IsSimplexAdmissible (wk (φ m)) := fun m ↦
    ((regR1_lt_top_iff _).mp ((hφ_le m).trans_lt hc_top.lt_top)).1
  have hw_adm : IsSimplexAdmissible w :=
    isSimplexAdmissible_of_tendsto_L1 (htend.comp hφ_mono.tendsto_atTop) hφ_adm
  have hsum_le : regR1 w ≤ c :=
    calc regR1 w
        = ∑ i : Fin Nmat,
            (TauCeti.totalVariationOn volume Ω (w i : EuclideanSpace ℝ (Fin n) → ℝ)).toEReal :=
          regR1_eq_sum_totalVariationOn hw_adm
      _ ≤ ∑ i : Fin Nmat, liminf (fun m ↦
            (TauCeti.totalVariationOn volume Ω (wk (φ m) i : EuclideanSpace ℝ (Fin n) → ℝ)).toEReal)
            atTop := Finset.sum_le_sum fun i _ ↦ ennreal_toEReal_le_liminf <|
              totalVariationOn_le_liminf_of_tendsto_L1
                (((tendsto_pi_nhds.mp htend) i).comp hφ_mono.tendsto_atTop)
      _ ≤ liminf (fun m ↦ ∑ i : Fin Nmat,
            (TauCeti.totalVariationOn volume Ω (wk (φ m) i : EuclideanSpace ℝ (Fin n) → ℝ)).toEReal)
            atTop := sum_liminf_le_liminf_sum Finset.univ _
      _ = liminf (fun m ↦ regR1 (wk (φ m))) atTop :=
          liminf_congr (Eventually.of_forall fun m ↦
            (regR1_eq_sum_totalVariationOn (hφ_adm m)).symm)
      _ ≤ c := liminf_le_of_le (by isBoundedDefault) (fun b hb ↦ by
          obtain ⟨m, hm⟩ := hb.exists; exact hm.trans (hφ_le m))
  exact (not_le_of_gt hc_lt) hsum_le

private lemma integrable_mul_of_memLp_one_of_isBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u v : MaterialDistributionLp Ω 1 Nmat} (hv : IsBoxAdmissible v) (i : Fin Nmat) :
    Integrable (fun z ↦ u i z * v i z) (domainMeasure Ω) := by
  have hae : ∀ᵐ z ∂domainMeasure Ω, ‖u i z * v i z‖ ≤ ‖u i z‖ := by
    filter_upwards [(isBoxAdmissible_def v).mp hv i] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hz.2
  exact (L1.integrable_coeFn (u i)).mono
    ((Lp.aestronglyMeasurable (u i)).mul (Lp.aestronglyMeasurable (v i))) hae

private lemma integrable_sum_finset_sr {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]
    exact hf.1.add (ih hf.2)

private lemma integral_sum_finset_sr {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]
    rw [integral_add hf.1 (integrable_sum_finset_sr s hf.2), ih hf.2]

private lemma sum_sub_inv_sq_eq {Nmat : ℕ} (hN : Nmat ≠ 0) {x : Fin Nmat → ℝ}
    (hsum : ∑ i : Fin Nmat, x i = 1) :
    ∑ i : Fin Nmat, (x i - (Nmat : ℝ)⁻¹) ^ 2 = (∑ i : Fin Nmat, (x i) ^ 2) - (Nmat : ℝ)⁻¹ := by
  have hN' : (Nmat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hexp : ∑ i : Fin Nmat, (x i - (Nmat : ℝ)⁻¹) ^ 2 =
      (∑ i : Fin Nmat, (x i) ^ 2) - 2 * (Nmat : ℝ)⁻¹ * (∑ i : Fin Nmat, x i) +
        ∑ _i : Fin Nmat, ((Nmat : ℝ)⁻¹) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1; congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']; ring

/-- Quadratic purity-promoting regularizer
$R_2(\boldsymbol{w}) = -\frac{1}{2} \int_\Omega |\boldsymbol{w}(z) -
\mathbf{1}/N_{\mathrm{mat}}|^2\,\mathrm{d}\mathcal{L}^n(z)$ on
$(L^1(\Omega))^{N_{\mathrm{mat}}}$. -/
def regR2 {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (w : MaterialDistributionLp Ω 1 Nmat) : ℝ :=
  -(1 / 2 : ℝ) * ∫ z, (∑ i : Fin Nmat, (w i z - (Nmat : ℝ)⁻¹) ^ 2) ∂domainMeasure Ω

/-- Unfolded definition of `regR2`. -/
theorem regR2_def {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (w : MaterialDistributionLp Ω 1 Nmat) :
    regR2 w =
      -(1 / 2 : ℝ) * ∫ z, (∑ i : Fin Nmat, (w i z - (Nmat : ℝ)⁻¹) ^ 2) ∂domainMeasure Ω := by
  rw [regR2]

/-- On bounded $\Omega$, for any box-admissible field $w$, the integrand
$z \mapsto \sum_{i=1}^{N_{\mathrm{mat}}} (w_i(z) - N_{\mathrm{mat}}^{-1})^2$ is integrable on
`domainMeasure Ω`. -/
theorem integrable_sum_sub_inv_sq_of_isBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsBoxAdmissible w) :
    Integrable (fun z ↦ ∑ i : Fin Nmat, (w i z - (Nmat : ℝ)⁻¹) ^ 2) (domainMeasure Ω) := by
  have := isFiniteMeasure_domainMeasure hΩb
  refine integrable_sum_finset_sr Finset.univ fun i _ ↦ ?_
  have hsq : Integrable (fun z ↦ (w i z) ^ 2) (domainMeasure Ω) := by
    simpa only [sq] using integrable_mul_of_memLp_one_of_isBoxAdmissible (u := w) hw i
  have hlin := (L1.integrable_coeFn (w i)).const_mul (2 * (Nmat : ℝ)⁻¹)
  refine ((hsq.sub hlin).add (integrable_const (((Nmat : ℝ)⁻¹) ^ 2))).congr
    (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Sharp global bounds for $R_2$ on simplex-admissible fields on bounded $\Omega$:
$-\frac{1}{2}(1 - N_{\mathrm{mat}}^{-1})\mathcal{L}^n(\Omega) \le R_2(\boldsymbol{w}) \le 0$. -/
theorem regR2_bounds_of_isSimplexAdmissible {n Nmat : ℕ} [NeZero Nmat]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsSimplexAdmissible w) :
    -(1 / 2 : ℝ) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ ≤ regR2 w ∧
      regR2 w ≤ 0 := by
  have := isFiniteMeasure_domainMeasure hΩb
  have hint := integrable_sum_sub_inv_sq_of_isBoxAdmissible hΩb hw.isBoxAdmissible
  have hae_hi : ∀ᵐ z ∂domainMeasure Ω,
      ∑ i : Fin Nmat, (w i z - (Nmat : ℝ)⁻¹) ^ 2 ≤ 1 - (Nmat : ℝ)⁻¹ := by
    filter_upwards [eventually_all.mpr hw.1, hw.2] with z hnn hsum
    rw [sum_sub_inv_sq_eq (NeZero.ne Nmat) hsum]
    have hle1 : ∑ i : Fin Nmat, (w i z) ^ 2 ≤ 1 := by
      calc ∑ i : Fin Nmat, (w i z) ^ 2
          ≤ ∑ i : Fin Nmat, w i z := Finset.sum_le_sum fun i _ ↦ by
            have hi1 : w i z ≤ 1 :=
              hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
            nlinarith [hnn i]
        _ = 1 := hsum
    linarith
  refine ⟨?_, ?_⟩
  · rw [regR2_def]
    have hint_le :
        ∫ z, (∑ i : Fin Nmat, (w i z - (Nmat : ℝ)⁻¹) ^ 2) ∂domainMeasure Ω ≤
          (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ :=
      (integral_mono_ae hint (integrable_const _) hae_hi).trans_eq <| by
        rw [integral_const, smul_eq_mul, mul_comm]
    nlinarith
  · rw [regR2_def]
    have hint_nn : 0 ≤ ∫ z, (∑ i : Fin Nmat, (w i z - (Nmat : ℝ)⁻¹) ^ 2) ∂domainMeasure Ω :=
      integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Coarse lower bound $-\mathcal{L}^n(\Omega) N_{\mathrm{mat}}(N_{\mathrm{mat}} - 1) \le
R_2(\boldsymbol{w})$ for any simplex-admissible field on bounded $\Omega$. -/
theorem regR2_ge_paper_lower_bound {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsSimplexAdmissible w) :
    -((domainMeasure Ω).real Set.univ * (Nmat : ℝ) * ((Nmat : ℝ) - 1)) ≤ regR2 w := by
  rcases Nat.eq_zero_or_pos Nmat with rfl | hN
  · simp [regR2_def]
  · have : NeZero Nmat := ⟨hN.ne'⟩
    have hsharp := (regR2_bounds_of_isSimplexAdmissible hΩb hw).1
    have hN1 : (1 : ℝ) ≤ (Nmat : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (Nmat : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hcoeff : (1 / 2 : ℝ) * (1 - (Nmat : ℝ)⁻¹) ≤ (Nmat : ℝ) * ((Nmat : ℝ) - 1) := by
      refine le_of_mul_le_mul_right ?_ hNpos
      have hlhs : (1 / 2 : ℝ) * (1 - (Nmat : ℝ)⁻¹) * (Nmat : ℝ) =
          (1 / 2 : ℝ) * ((Nmat : ℝ) - 1) := by field_simp [hNpos.ne']
      rw [hlhs]; nlinarith [sq_nonneg ((Nmat : ℝ) - 1)]
    have hmeas_nn : 0 ≤ (domainMeasure Ω).real Set.univ := ENNReal.toReal_nonneg
    have hscaled := mul_le_mul_of_nonneg_right hcoeff hmeas_nn
    linarith

/-- Exact value of $R_2$ at any pure-material field `pureMaterialLp hΩb 1 j`:
$R_2(\boldsymbol{e}_j) = -\frac{1}{2}(1 - N_{\mathrm{mat}}^{-1})\mathcal{L}^n(\Omega)$. -/
theorem regR2_pureMaterialLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (j : Fin Nmat) :
    regR2 (pureMaterialLp hΩb 1 j) =
      -(1 / 2 : ℝ) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ := by
  rw [regR2_def]
  have hae : (fun z ↦ ∑ i : Fin Nmat, ((pureMaterialLp hΩb 1 j i :
      EuclideanSpace ℝ (Fin n) → ℝ) z - (Nmat : ℝ)⁻¹) ^ 2) =ᵐ[domainMeasure Ω]
      fun _ ↦ 1 - (Nmat : ℝ)⁻¹ := by
    filter_upwards [eventually_all.mpr fun i ↦ coeFn_pureMaterialLp hΩb 1 j i] with z hz
    simp_rw [hz]; rw [sum_sub_inv_sq_eq (Fin.pos j).ne' (by simp)]; simp
  rw [integral_congr_ae hae, integral_const, smul_eq_mul]; ring

/-- Pure-material fields attain the global minimum of $R_2$ over all simplex-admissible fields. -/
theorem regR2_pureMaterialLp_le {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (j : Fin Nmat) {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsSimplexAdmissible w) :
    regR2 (pureMaterialLp hΩb 1 j) ≤ regR2 w := by
  have : NeZero Nmat := ⟨(Fin.pos j).ne'⟩
  rw [regR2_pureMaterialLp hΩb j]
  exact (regR2_bounds_of_isSimplexAdmissible hΩb hw).1

/-- **Concavity inequality for $R_2$**: for box-admissible
$u, v \in (L^1(\Omega))^{N_{\mathrm{mat}}}$ on bounded $\Omega$,
$R_2(v) - R_2(u) \le \int_\Omega \langle -(u - \mathbf{1}/N_{\mathrm{mat}}), v - u \rangle
\,\mathrm{d}\mathcal{L}^n$. -/
theorem regR2_sub_le_inner_deriv {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u v : MaterialDistributionLp Ω 1 Nmat} (hu : IsBoxAdmissible u) (hv : IsBoxAdmissible v) :
    regR2 v - regR2 u ≤
      ∑ i : Fin Nmat, ∫ z, (-(u i z - (Nmat : ℝ)⁻¹)) * (v i z - u i z) ∂domainMeasure Ω := by
  have hiu := integrable_sum_sub_inv_sq_of_isBoxAdmissible hΩb hu
  have hiv := integrable_sum_sub_inv_sq_of_isBoxAdmissible hΩb hv
  have hiterm (i : Fin Nmat) :
      Integrable (fun z ↦ (-(u i z - (Nmat : ℝ)⁻¹)) * (v i z - u i z)) (domainMeasure Ω) := by
    have h1 := (integrable_mul_of_memLp_one_of_isBoxAdmissible (u := u) hv i).neg
    have h2 := integrable_mul_of_memLp_one_of_isBoxAdmissible (u := u) hu i
    have h3 := (L1.integrable_coeFn (v i)).const_mul (Nmat : ℝ)⁻¹
    have h4 := (L1.integrable_coeFn (u i)).const_mul (Nmat : ℝ)⁻¹
    refine (((h1.add h2).add h3).sub h4).congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  rw [regR2_def, regR2_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hiv.const_mul _) (hiu.const_mul _),
    ← integral_sum_finset_sr Finset.univ fun i _ ↦ hiterm i]
  refine integral_mono_ae ((hiv.const_mul _).sub (hiu.const_mul _))
    (integrable_sum_finset_sr Finset.univ fun i _ ↦ hiterm i) (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin Nmat) _ ↦
    show -(1 / 2 : ℝ) * (v i z - (Nmat : ℝ)⁻¹) ^ 2 -
        (-(1 / 2 : ℝ) * (u i z - (Nmat : ℝ)⁻¹) ^ 2) ≤
      (-(u i z - (Nmat : ℝ)⁻¹)) * (v i z - u i z) by nlinarith [sq_nonneg (v i z - u i z)]
  rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum

/-- Continuity of `regR2` on the box-admissible subset $\{w \in (L^1(\Omega))^{N_{\mathrm{mat}}}
: w_i \in [0, 1] \text{ a.e.}\}$ with respect to the $(L^1(\Omega))^{N_{\mathrm{mat}}}$
norm topology. -/
theorem continuousOn_regR2_isBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn (regR2 (n := n) (Nmat := Nmat) (Ω := Ω))
      {w : MaterialDistributionLp Ω 1 Nmat | IsBoxAdmissible w} := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  let C : ℝ := (Nmat : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun v hv hdist ↦ ?_⟩
  have hiu := integrable_sum_sub_inv_sq_of_isBoxAdmissible hΩb hu
  have hiv := integrable_sum_sub_inv_sq_of_isBoxAdmissible hΩb hv
  have hc_nn : (0 : ℝ) ≤ (Nmat : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hc_le1 : (Nmat : ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos Nmat with rfl | hN
    · simp
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hpt : ∀ᵐ z ∂domainMeasure Ω,
      |(∑ i : Fin Nmat, (v i z - (Nmat : ℝ)⁻¹) ^ 2) -
          ∑ i : Fin Nmat, (u i z - (Nmat : ℝ)⁻¹) ^ 2| ≤
        ∑ i : Fin Nmat, 2 * |v i z - u i z| := by
    filter_upwards [eventually_all.mpr ((isBoxAdmissible_def u).mp hu),
      eventually_all.mpr ((isBoxAdmissible_def v).mp hv)] with z hzu hzv
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hid : (v i z - (Nmat : ℝ)⁻¹) ^ 2 - (u i z - (Nmat : ℝ)⁻¹) ^ 2 =
        (v i z - u i z) * ((v i z - (Nmat : ℝ)⁻¹) + (u i z - (Nmat : ℝ)⁻¹)) := by ring
    rw [hid, abs_mul]
    have hsum_bd : |(v i z - (Nmat : ℝ)⁻¹) + (u i z - (Nmat : ℝ)⁻¹)| ≤ 2 :=
      (abs_add_le _ _).trans <| by
        have hv1 : |v i z - (Nmat : ℝ)⁻¹| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hzv i).1], by linarith [(hzv i).2]⟩
        have hu1 : |u i z - (Nmat : ℝ)⁻¹| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hzu i).1], by linarith [(hzu i).2]⟩
        linarith
    nlinarith [abs_nonneg (v i z - u i z)]
  have hint_abs (i : Fin Nmat) :
      Integrable (fun z ↦ 2 * |v i z - u i z|) (domainMeasure Ω) :=
    ((L1.integrable_coeFn (v i - u i)).norm.const_mul 2).congr <|
      (Lp.coeFn_sub (v i) (u i)).mono fun z hz ↦ by simp only [Real.norm_eq_abs, hz, Pi.sub_apply]
  have hint_bd :
      |∫ z, ((∑ i : Fin Nmat, (v i z - (Nmat : ℝ)⁻¹) ^ 2) -
          ∑ i : Fin Nmat, (u i z - (Nmat : ℝ)⁻¹) ^ 2) ∂domainMeasure Ω| ≤
        (2 * (Nmat : ℝ)) * dist v u :=
    calc |∫ z, ((∑ i : Fin Nmat, (v i z - (Nmat : ℝ)⁻¹) ^ 2) -
            ∑ i : Fin Nmat, (u i z - (Nmat : ℝ)⁻¹) ^ 2) ∂domainMeasure Ω|
        ≤ ∫ z, |(∑ i : Fin Nmat, (v i z - (Nmat : ℝ)⁻¹) ^ 2) -
            ∑ i : Fin Nmat, (u i z - (Nmat : ℝ)⁻¹) ^ 2| ∂domainMeasure Ω :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, ∑ i : Fin Nmat, 2 * |v i z - u i z| ∂domainMeasure Ω :=
          integral_mono_ae (hiv.sub hiu).abs
            (integrable_sum_finset_sr Finset.univ fun i _ ↦ hint_abs i) hpt
      _ = ∑ i : Fin Nmat, 2 * ∫ z, |v i z - u i z| ∂domainMeasure Ω := by
          rw [integral_sum_finset_sr Finset.univ fun i _ ↦ hint_abs i]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul 2 _
      _ = ∑ i : Fin Nmat, 2 * dist (v i) (u i) := Finset.sum_congr rfl fun i _ ↦ by
          congr 1
          rw [dist_eq_norm, Lp.norm_def,
            eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
            ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (v i - u i))]
          exact integral_congr_ae <| (Lp.coeFn_sub (v i) (u i)).mono fun z hz ↦ by
            dsimp only
            rw [Real.norm_eq_abs, hz, Pi.sub_apply]
      _ ≤ ∑ _i : Fin Nmat, 2 * dist v u := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (dist_le_pi_dist v u i) zero_le_two
      _ = (2 * (Nmat : ℝ)) * dist v u := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [Real.dist_eq, regR2_def, regR2_def, ← mul_sub, ← integral_sub hiv hiu,
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : (Nmat : ℝ) * dist v u ≤ (Nmat : ℝ) * (ε / C) :=
    mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
  have h2 : 0 < ε / C := div_pos hε hC_pos
  have h3 : (Nmat : ℝ) * (ε / C) + ε / C = ε := by
    calc (Nmat : ℝ) * (ε / C) + ε / C = C * (ε / C) := by dsimp only [C]; ring
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  linarith

/-- Combined material-domain regularizer
$R^{\alpha,\beta}(\boldsymbol{w}) = \alpha R_1(\boldsymbol{w}) + \beta R_2(\boldsymbol{w})$
for parameters $\alpha, \beta \ge 0$ on $(L^1(\Omega))^{N_{\mathrm{mat}}}$. -/
def regAlphaBeta {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (α β : ℝ) (w : MaterialDistributionLp Ω 1 Nmat) : EReal :=
  ((α : ℝ) : EReal) * regR1 w + (((β * regR2 w : ℝ)) : EReal)

/-- Unfolded definition of `regAlphaBeta`. -/
theorem regAlphaBeta_def {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (α β : ℝ) (w : MaterialDistributionLp Ω 1 Nmat) :
    regAlphaBeta α β w = ((α : ℝ) : EReal) * regR1 w + (((β * regR2 w : ℝ)) : EReal) := by
  rw [regAlphaBeta]

/-- When $0 < \alpha$, $0 \le \beta$, and $N_{\mathrm{mat}} \ge 1$ on bounded $\Omega$,
`regAlphaBeta α β` is bounded below by
$-\frac{\beta}{2}(1 - N_{\mathrm{mat}}^{-1}) \mathcal{L}^n(\Omega)$. -/
theorem regAlphaBeta_ge_lower_bound {n Nmat : ℕ} [NeZero Nmat]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (w : MaterialDistributionLp Ω 1 Nmat) :
    ((-(β / 2) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ : ℝ) : EReal) ≤
      regAlphaBeta α β w := by
  rw [regAlphaBeta_def]
  by_cases hw : IsSimplexAdmissible w
  · have h1 : 0 ≤ ((α : ℝ) : EReal) * regR1 w :=
      EReal.mul_nonneg (EReal.coe_nonneg.mpr hα.le) (regR1_nonneg w)
    have h2 : -(β / 2) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ ≤ β * regR2 w := by
      have h := mul_le_mul_of_nonneg_left (regR2_bounds_of_isSimplexAdmissible hΩb hw).1 hβ
      linarith
    simpa only [zero_add] using add_le_add h1 (EReal.coe_le_coe_iff.mpr h2)
  · have htop : regR1 w = ⊤ := by
      by_contra hne; exact hw ((regR1_lt_top_iff w).mp (Ne.lt_top hne)).1
    rw [htop, EReal.coe_mul_top_of_pos hα, EReal.top_add_coe]
    exact le_top

/-- `regAlphaBeta α β` never takes the value `⊥`. -/
theorem regAlphaBeta_ne_bot {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (w : MaterialDistributionLp Ω 1 Nmat) :
    regAlphaBeta α β w ≠ ⊥ := by
  rw [regAlphaBeta_def]
  have h1 : ((α : ℝ) : EReal) * regR1 w ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
      (EReal.mul_nonneg (EReal.coe_nonneg.mpr hα) (regR1_nonneg w))
  exact EReal.add_eq_bot_iff.not.mpr (not_or.mpr ⟨h1, EReal.coe_ne_bot _⟩)

/-- Exact value of `regAlphaBeta α β` at every pure-material field `pureMaterialLp hΩb 1 j`. -/
theorem regAlphaBeta_pureMaterialLp {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (α β : ℝ) (j : Fin Nmat) :
    regAlphaBeta α β (pureMaterialLp hΩb 1 j) =
      ((β * (-(1 / 2 : ℝ) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ) : ℝ) :
        EReal) := by
  rw [regAlphaBeta_def, regR1_pureMaterialLp, regR2_pureMaterialLp]
  simp

/-- Properness of `regAlphaBeta α β` for $0 \le \alpha$, $\beta \in \mathbb{R}$, bounded $\Omega$,
and $N_{\mathrm{mat}} \ge 1$. -/
theorem isProper_regAlphaBeta {n Nmat : ℕ} [NeZero Nmat]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    TauCeti.IsProper (regAlphaBeta (n := n) (Nmat := Nmat) (Ω := Ω) α β) := by
  rw [TauCeti.isProper_iff]
  exact ⟨regAlphaBeta_ne_bot hα β, pureMaterialLp hΩb 1 ⟨0, NeZero.pos Nmat⟩,
    by rw [regAlphaBeta_pureMaterialLp]; exact EReal.coe_ne_top _⟩

/-- Finiteness characterization of `regAlphaBeta`: for $0 < \alpha$, `regAlphaBeta α β w < ⊤`
iff `w` is simplex-admissible and every component belongs to $\mathrm{BV}(\Omega)$. -/
theorem regAlphaBeta_lt_top_iff {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {α : ℝ} (hα : 0 < α) (β : ℝ) (w : MaterialDistributionLp Ω 1 Nmat) :
    regAlphaBeta α β w < ⊤ ↔
      IsSimplexAdmissible w ∧ ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w i) := by
  rw [← regR1_lt_top_iff w, regAlphaBeta_def]
  constructor
  · intro hlt
    by_contra hnot
    have htop : regR1 w = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    rw [htop, EReal.coe_mul_top_of_pos hα, EReal.top_add_coe] at hlt
    exact (lt_irrefl (⊤ : EReal)) hlt
  · intro hlt
    rw [← EReal.coe_toReal hlt.ne (regR1_ne_bot w), ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_lt_top _

/-- Sequential $L^1(\Omega)$-lower semicontinuity of `regAlphaBeta α β` for $0 < \alpha$ and
$\beta \in \mathbb{R}$ on bounded open $\Omega$. -/
theorem regAlphaBeta_le_liminf_of_tendsto_L1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {α β : ℝ} (hα : 0 < α)
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat} {w : MaterialDistributionLp Ω 1 Nmat}
    (htend : Tendsto wk atTop (𝓝 w)) :
    regAlphaBeta α β w ≤ liminf (fun k ↦ regAlphaBeta α β (wk k)) atTop := by
  by_cases hlim_top : liminf (fun k ↦ regAlphaBeta α β (wk k)) atTop = ⊤
  · rw [hlim_top]; exact le_top
  rw [le_liminf_iff]
  intro c hc_lt
  by_contra hnot
  have hfreq_le : ∃ᶠ k in atTop, regAlphaBeta α β (wk k) ≤ c :=
    (Filter.not_eventually.mp hnot).mono fun _ hk ↦ le_of_not_gt hk
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact (not_top_lt hc_lt).elim
  obtain ⟨φ, hφ_mono, hφ_le⟩ := extraction_of_frequently_atTop hfreq_le
  have hφ_adm (m : ℕ) : IsSimplexAdmissible (wk (φ m)) :=
    ((regAlphaBeta_lt_top_iff hα β _).mp ((hφ_le m).trans_lt hc_top.lt_top)).1
  have hw_adm : IsSimplexAdmissible w :=
    isSimplexAdmissible_of_tendsto_L1 (htend.comp hφ_mono.tendsto_atTop) hφ_adm
  have htend_r2_ereal :
      Tendsto (fun m ↦ ((β * regR2 (wk (φ m)) : ℝ) : EReal)) atTop
        (𝓝 ((β * regR2 w : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr <| tendsto_const_nhds.mul <|
      (continuousOn_regR2_isBoxAdmissible hΩb w hw_adm.isBoxAdmissible).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (htend.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall fun m ↦ (hφ_adm m).isBoxAdmissible))
  have hr1_lsc :
      ((α : ℝ) : EReal) * regR1 w ≤
        liminf (fun m ↦ ((α : ℝ) : EReal) * regR1 (wk (φ m))) atTop := by
    have hinv_l (x : EReal) : ((α⁻¹ : ℝ) : EReal) * (((α : ℝ) : EReal) * x) = x := by
      induction x with
      | bot => simp [EReal.coe_mul_bot_of_pos hα, EReal.coe_mul_bot_of_pos (inv_pos.mpr hα)]
      | top => simp [EReal.coe_mul_top_of_pos hα, EReal.coe_mul_top_of_pos (inv_pos.mpr hα)]
      | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    have hinv_r (y : EReal) : ((α : ℝ) : EReal) * (((α⁻¹ : ℝ) : EReal) * y) = y := by
      induction y with
      | bot => simp [EReal.coe_mul_bot_of_pos hα, EReal.coe_mul_bot_of_pos (inv_pos.mpr hα)]
      | top => simp [EReal.coe_mul_top_of_pos hα, EReal.coe_mul_top_of_pos (inv_pos.mpr hα)]
      | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    let iso : EReal ≃o EReal :=
      { toFun x := ((α : ℝ) : EReal) * x
        invFun y := ((α⁻¹ : ℝ) : EReal) * y
        left_inv := hinv_l
        right_inv := hinv_r
        map_rel_iff' {x y} := ⟨fun h ↦ by
            change ((α : ℝ) : EReal) * x ≤ ((α : ℝ) : EReal) * y at h
            simpa only [hinv_l] using
              mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hα).le),
          fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hα.le)⟩ }
    have hmul :
        liminf (fun m ↦ ((α : ℝ) : EReal) * regR1 (wk (φ m))) atTop =
          ((α : ℝ) : EReal) * liminf (fun m ↦ regR1 (wk (φ m))) atTop :=
      (iso.liminf_apply (f := atTop) (u := fun m ↦ regR1 (wk (φ m)))).symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_left
      (regR1_le_liminf_of_tendsto_L1 (htend.comp hφ_mono.tendsto_atTop))
      (EReal.coe_nonneg.mpr hα.le)
  have hle_c : regAlphaBeta α β w ≤ c :=
    calc regAlphaBeta α β w
        = ((α : ℝ) : EReal) * regR1 w + ((β * regR2 w : ℝ) : EReal) := regAlphaBeta_def α β w
      _ ≤ liminf (fun m ↦ ((α : ℝ) : EReal) * regR1 (wk (φ m))) atTop +
            liminf (fun m ↦ ((β * regR2 (wk (φ m)) : ℝ) : EReal)) atTop := by
          rw [htend_r2_ereal.liminf_eq]; exact add_le_add hr1_lsc le_rfl
      _ ≤ liminf (fun m ↦ regAlphaBeta α β (wk (φ m))) atTop := EReal.le_liminf_add
      _ ≤ c := liminf_le_of_le (by isBoundedDefault) (fun b hb ↦ by
          obtain ⟨m, hm⟩ := hb.exists; exact hm.trans (hφ_le m))
  exact (not_le_of_gt hc_lt) hle_c

end Regularizers

/-! ### 3. Global $\mathrm{BV}(\Omega) \cap L^\infty(\Omega) \hookrightarrow L^q(\Omega)$
Compactness -/

section GlobalBVCompactness

/-- Sequential $L^1(\Omega)$-closedness of `IsBoxAdmissible`: if $w_k \to w$ in
$(L^1(\Omega))^{N_{\mathrm{mat}}}$ and each $w_k$ is box-admissible, then $w$ is
box-admissible. -/
theorem isBoxAdmissible_of_tendsto_L1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat} {w : MaterialDistributionLp Ω 1 Nmat}
    (htend : Tendsto wk atTop (𝓝 w)) (hwk : ∀ k, IsBoxAdmissible (wk k)) :
    IsBoxAdmissible w := by
  obtain ⟨φ, _, hφ_ae⟩ := exists_subseq_tendsto_ae_pi_L1 htend
  rw [isBoxAdmissible_def]
  intro i
  have hbd : ∀ᵐ z ∂domainMeasure Ω, ∀ m, 0 ≤ wk (φ m) i z ∧ wk (φ m) i z ≤ 1 :=
    ae_all_iff.mpr fun m ↦ (isBoxAdmissible_def _).mp (hwk (φ m)) i
  filter_upwards [hφ_ae i, hbd] with z hz_lim hz_bd
  exact ⟨ge_of_tendsto hz_lim (Eventually.of_forall fun m ↦ (hz_bd m).1),
    le_of_tendsto hz_lim (Eventually.of_forall fun m ↦ (hz_bd m).2)⟩

private lemma exists_subseq_tendsto_L1_of_boxAdmissible_totalVariationOn_le_single {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {uk : ℕ → Lp ℝ 1 (domainMeasure Ω)}
    (hbd : ∀ k, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ uk k z ∧ uk k z ≤ 1)
    {M : ℝ≥0} (htv : ∀ k, TauCeti.totalVariationOn volume Ω (uk k) ≤ M) :
    ∃ u : Lp ℝ 1 (domainMeasure Ω), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ uk (φ j)) atTop (𝓝 u) := by
  have := isFiniteMeasure_domainMeasure hΩb
  let f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k z ↦ max 0 (min 1 (uk k z))
  have hf_ae (k : ℕ) : f k =ᵐ[domainMeasure Ω] uk k :=
    (hbd k).mono fun z hz ↦ by simp only [f, min_eq_right hz.2, max_eq_right hz.1]
  have hf_bd (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ f k z ∧ f k z ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) (domainMeasure Ω) :=
    (Lp.aestronglyMeasurable (uk k)).congr (hf_ae k).symm
  have hbdd : ∀ K, IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) ∧ U ≤ Ω ∧
        ∃ B : ℝ≥0, ∀ k, ∫⁻ z in U, ‖f k z‖ₑ ∂volume ≤ B ∧
          TauCeti.totalVariationOn volume U (f k) ≤ B := by
    intro K _ hKΩ
    refine ⟨Ω, hKΩ, le_rfl, max (domainMeasure Ω Set.univ).toNNReal M, fun k ↦ ⟨?_, ?_⟩⟩
    · calc ∫⁻ z in Ω, ‖f k z‖ₑ ∂volume
          ≤ ∫⁻ _ in Ω, (1 : ℝ≥0∞) ∂volume := by
            refine lintegral_mono fun z ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_bd k z).1]
            exact ENNReal.ofReal_le_one.mpr (hf_bd k z).2
        _ = ((domainMeasure Ω Set.univ).toNNReal : ℝ≥0∞) := by
            rw [setLIntegral_one, ← Measure.restrict_apply_univ,
              ENNReal.coe_toNNReal (measure_ne_top _ _)]
        _ ≤ _ := by exact_mod_cast le_max_left _ M
    · rw [TauCeti.totalVariationOn_congr_ae (hf_ae k)]
      exact (htv k).trans (by exact_mod_cast le_max_right _ M)
  obtain ⟨v, hv_loc, φ, hφ_mono, hlim_loc⟩ :=
    TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le hf_meas hbdd
  have hK_bd (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
      (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
      ∀ᵐ z ∂volume.restrict K, 0 ≤ v z ∧ v z ≤ 1 := by
    have hmeas_diff (j : ℕ) : AEStronglyMeasurable (fun z ↦ f (φ j) z - v z)
        (volume.restrict K) :=
      ((hf_meas (φ j)).mono_measure (Measure.restrict_mono hKΩ le_rfl)).sub
        (hv_loc.integrableOn_compact_subset hKΩ hK).aestronglyMeasurable
    have hlim_L1 : Tendsto (fun j ↦ eLpNorm (f (φ j) - v) 1 (volume.restrict K)) atTop (𝓝 0) :=
      (hlim_loc K hK hKΩ).congr fun j ↦ (eLpNorm_one_eq_lintegral_eNorm (hmeas_diff j)).symm
    obtain ⟨ψ, -, hψ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim_L1).exists_seq_tendsto_ae
    filter_upwards [hψ_ae] with z hz
    exact ⟨ge_of_tendsto hz (Eventually.of_forall fun m ↦ (hf_bd (φ (ψ m)) z).1),
      le_of_tendsto hz (Eventually.of_forall fun m ↦ (hf_bd (φ (ψ m)) z).2)⟩
  choose K hKΩ hKc hKvol using fun m : ℕ ↦
    Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt (volume_opens_lt_top hΩb).ne
      (show (1 / ((m : ℝ≥0∞) + 1)) ≠ 0 by simp)
  have htail (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ m : ℕ, volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m) ≤ ε := by
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine ⟨m, (hKvol m).le.trans ?_⟩
    rw [one_div]
    exact (ENNReal.inv_le_inv.mpr (by simp)).trans hm.le
  have hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ ⋃ m : ℕ, K m) = 0 := by
    rw [← le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := htail ε hε
    rw [zero_add]
    exact (measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion K m))).trans hm
  have hres_eq : domainMeasure Ω = volume.restrict (⋃ m : ℕ, K m) :=
    Measure.restrict_congr_set <| ae_eq_set.mpr
      ⟨hnull, by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset hKΩ), measure_empty]⟩
  have hv_ae_bd : ∀ᵐ z ∂domainMeasure Ω, 0 ≤ v z ∧ v z ≤ 1 := by
    rw [hres_eq, ae_restrict_iUnion_iff]
    exact fun m ↦ hK_bd (K m) (hKc m) (hKΩ m)
  have hv_mem1 : MemLp v 1 (domainMeasure Ω) :=
    MemLp.of_bound hv_loc.aestronglyMeasurable 1 <| hv_ae_bd.mono fun _ hz ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hz.1], hz.2⟩
  refine ⟨hv_mem1.toLp v, φ, hφ_mono, ?_⟩
  rw [tendsto_iff_edist_tendsto_0, ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hhalf_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨m, htail_le⟩ := htail (ε / 2) hhalf_pos
  obtain ⟨J, hJ⟩ := (ENNReal.tendsto_atTop_zero.mp (hlim_loc (K m) (hKc m) (hKΩ m)))
    (ε / 2) hhalf_pos
  refine ⟨J, fun j hj ↦ ?_⟩
  have hed : edist (uk (φ j)) (hv_mem1.toLp v) =
      ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖f (φ j) z - v z‖ₑ ∂volume := by
    rw [L1.edist_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae (φ j), MemLp.coeFn_toLp hv_mem1] with z hfz huz
    rw [eDist_eq_eNorm_sub, hfz, huz]
  have hbd_tail :
      ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m, ‖f (φ j) z - v z‖ₑ ∂volume ≤
        volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m) := by
    have hv_sdiff : ∀ᵐ z ∂volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m),
        0 ≤ v z ∧ v z ≤ 1 :=
      ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl) hv_ae_bd
    calc ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m, ‖f (φ j) z - v z‖ₑ ∂volume
        ≤ ∫⁻ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m, (1 : ℝ≥0∞) ∂volume :=
          lintegral_mono_ae <| hv_sdiff.mono fun z hz ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_one.mpr <| abs_le.mpr
              ⟨by linarith [(hf_bd (φ j) z).1, hz.2], by linarith [(hf_bd (φ j) z).2, hz.1]⟩
      _ = volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m) := by rw [setLIntegral_one]
  calc edist (uk (φ j)) (hv_mem1.toLp v)
      = ∫⁻ z in K m ∪ ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m),
          ‖f (φ j) z - v z‖ₑ ∂volume := by rw [hed, Set.union_sdiff_cancel (hKΩ m)]
    _ ≤ (∫⁻ z in K m, ‖f (φ j) z - v z‖ₑ ∂volume) +
          (∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))) \ K m,
            ‖f (φ j) z - v z‖ₑ ∂volume) := lintegral_union_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hJ j hj) (hbd_tail.trans htail_le)
    _ = ε := ENNReal.add_halves ε

/-- Scalar $L^1 \cap L^\infty \to L^q$ convergence upgrade: if a sequence $u_k$ and limit $u$ in
$L^q(\mu)$ ($1 \le q < \infty$) satisfy a uniform almost-everywhere bound
$|u_k(z) - u(z)| \le C$ and $\int |u_k - u|\,\mathrm{d}\mu \to 0$, then $u_k \to u$ in
$L^q(\mu)$. -/
theorem tendsto_Lq_of_tendsto_L1_of_ae_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {uk : ℕ → Lp ℝ q μ} {u : Lp ℝ q μ} {C : ℝ}
    (hbd : ∀ k, ∀ᵐ z ∂μ, |uk k z - u z| ≤ C)
    (hL1 : Tendsto (fun k ↦ ∫⁻ z, ‖uk k z - u z‖ₑ ∂μ) atTop (𝓝 0)) :
    Tendsto uk atTop (𝓝 u) := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq.out).ne'
  have hqr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq.out
  have hqr_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hqr1
  have hsub_nn : 0 ≤ q.toReal - 1 := sub_nonneg.mpr hqr1
  have hconst_ne_top : (ENNReal.ofReal C) ^ (q.toReal - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hsub_nn ENNReal.ofReal_ne_top
  rw [tendsto_iff_edist_tendsto_0]
  have hmul_tend :
      Tendsto (fun k ↦ (ENNReal.ofReal C) ^ (q.toReal - 1) *
        ∫⁻ z, ‖uk k z - u z‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hL1 (Or.inr hconst_ne_top)
  have hrhs_tend :
      Tendsto (fun k ↦ ((ENNReal.ofReal C) ^ (q.toReal - 1) *
        ∫⁻ z, ‖uk k z - u z‖ₑ ∂μ) ^ (1 / q.toReal)) atTop (𝓝 0) := by
    have hpow := ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0).comp hmul_tend
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqr_pos)] using hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
    (fun _ ↦ zero_le) fun k ↦ ?_
  have haes := (Lp.aestronglyMeasurable (uk k)).sub (Lp.aestronglyMeasurable u)
  rw [Lp.edist_def, eLpNorm_eq_eLpNorm' hq0 hq_top haes, eLpNorm'_eq_lintegral_eNorm]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hqr_pos.le)
  calc ∫⁻ z, ‖((uk k : α → ℝ) - (u : α → ℝ)) z‖ₑ ^ q.toReal ∂μ
      ≤ ∫⁻ z, (ENNReal.ofReal C) ^ (q.toReal - 1) * ‖uk k z - u z‖ₑ ∂μ := by
        refine lintegral_mono_ae ((hbd k).mono fun z hz ↦ ?_)
        simp only [Pi.sub_apply]
        have hsplit : q.toReal = (q.toReal - 1) + 1 := by ring
        conv_lhs => rw [hsplit]
        rw [ENNReal.rpow_add_of_nonneg _ _ hsub_nn zero_le_one, ENNReal.rpow_one]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hz
    _ = (ENNReal.ofReal C) ^ (q.toReal - 1) * ∫⁻ z, ‖uk k z - u z‖ₑ ∂μ :=
        lintegral_const_mul' _ _ hconst_ne_top

/-- Convergence upgrade for box-admissible material distributions: $L^1(\Omega)$-convergence of
box-admissible fields implies $L^q(\Omega)$-convergence of their `boxAdmissibleToLp` lifts for
every finite exponent $1 \le q < \infty$. -/
theorem tendsto_Lq_of_tendsto_L1_of_isBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat} {w : MaterialDistributionLp Ω 1 Nmat}
    (hwk : ∀ k, IsBoxAdmissible (wk k)) (hw : IsBoxAdmissible w)
    (htend : Tendsto wk atTop (𝓝 w)) :
    Tendsto (fun k ↦ boxAdmissibleToLp hΩb q (hwk k)) atTop
      (𝓝 (boxAdmissibleToLp hΩb q hw)) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_Lq_of_tendsto_L1_of_ae_bounds hq_top (C := 1) (fun k ↦ ?_) ?_
  · filter_upwards [coeFn_boxAdmissibleToLp hΩb q (hwk k) i, coeFn_boxAdmissibleToLp hΩb q hw i,
      (isBoxAdmissible_def _).mp (hwk k) i, (isBoxAdmissible_def _).mp hw i]
      with z hk_eq hw_eq hkbd hwbd
    rw [hk_eq, hw_eq, abs_le]
    exact ⟨by linarith [hkbd.1, hwbd.2], by linarith [hkbd.2, hwbd.1]⟩
  · refine (tendsto_iff_edist_tendsto_0.mp ((tendsto_pi_nhds.mp htend) i)).congr fun k ↦ ?_
    rw [L1.edist_def]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_boxAdmissibleToLp hΩb q (hwk k) i,
      coeFn_boxAdmissibleToLp hΩb q hw i] with z hk_eq hw_eq
    rw [eDist_eq_eNorm_sub, hk_eq, hw_eq]

/-- Global multi-component $\mathrm{BV}(\Omega) \cap L^\infty(\Omega) \hookrightarrow L^1(\Omega)$
sequential compactness on bounded open $\Omega$: every sequence of box-admissible material fields
with uniformly bounded componentwise total variation admits a subsequence converging strongly in
$(L^1(\Omega))^{N_{\mathrm{mat}}}$ to a box-admissible limit satisfying the same total-variation
bound. -/
theorem exists_subseq_tendsto_L1_of_boxAdmissible_totalVariationOn_le {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat}
    (hwk : ∀ k, IsBoxAdmissible (wk k))
    {M : ℝ≥0} (htv : ∀ k (i : Fin Nmat), TauCeti.totalVariationOn volume Ω (wk k i) ≤ M) :
    ∃ w : MaterialDistributionLp Ω 1 Nmat, ∃ φ : ℕ → ℕ,
      IsBoxAdmissible w ∧
      (∀ i : Fin Nmat, TauCeti.totalVariationOn volume Ω (w i) ≤ M) ∧
      StrictMono φ ∧
      Tendsto (fun j ↦ wk (φ j)) atTop (𝓝 w) := by
  have hpi : ∀ m : ℕ, ∃ (u : MaterialDistributionLp Ω 1 Nmat) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ i : Fin Nmat, i.val < m →
        Tendsto (fun j ↦ wk (φ j) i) atTop (𝓝 (u i)) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ ↦ 0, id, strictMono_id, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨u, φ, hφ_mono, hφ_lim⟩ := ih
      by_cases hm : m < Nmat
      · let i₀ : Fin Nmat := ⟨m, hm⟩
        obtain ⟨u₀, ψ, hψ_mono, hψ_lim⟩ :=
          exists_subseq_tendsto_L1_of_boxAdmissible_totalVariationOn_le_single hΩb
            (uk := fun j ↦ wk (φ j) i₀)
            (fun j ↦ (isBoxAdmissible_def _).mp (hwk (φ j)) i₀) (fun j ↦ htv (φ j) i₀)
        classical
        refine ⟨Function.update u i₀ u₀, φ ∘ ψ, hφ_mono.comp hψ_mono, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · rw [Function.update_of_ne (fun h ↦ hlt.ne (congrArg Fin.val h))]
          exact (hφ_lim i hlt).comp hψ_mono.tendsto_atTop
        · have hieq : i = i₀ := Fin.ext heq; subst hieq
          rw [Function.update_self]; exact hψ_lim
      · refine ⟨u, φ, hφ_mono, fun i hi ↦ hφ_lim i ?_⟩
        exact (Nat.lt_succ_iff.mp hi).lt_of_ne fun heq ↦ hm (heq ▸ i.isLt)
  obtain ⟨w, φ, hφ_mono, hφ_lim⟩ := hpi Nmat
  have htend : Tendsto (fun j ↦ wk (φ j)) atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun i ↦ hφ_lim i i.isLt
  refine ⟨w, φ, isBoxAdmissible_of_tendsto_L1 htend fun j ↦ hwk (φ j), fun i ↦ ?_,
    hφ_mono, htend⟩
  exact (totalVariationOn_le_liminf_of_tendsto_L1 ((tendsto_pi_nhds.mp htend) i)).trans <|
    liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨j, hj⟩ := hb.exists; exact hj.trans (htv (φ j) i)

/-- Global multi-component $\mathrm{BV}(\Omega) \cap L^\infty(\Omega) \hookrightarrow L^q(\Omega)$
($1 \le q < \infty$) sequential compactness on bounded open $\Omega$: a single extracted
subsequence converges strongly in $(L^1(\Omega))^{N_{\mathrm{mat}}}$ and simultaneously in
$(L^q(\Omega))^{N_{\mathrm{mat}}}$ for every finite exponent $1 \le q < \infty$, with limit in
$(\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem exists_subseq_tendsto_Lq_of_boxAdmissible_totalVariationOn_le {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {wk : ℕ → MaterialDistributionLp Ω 1 Nmat}
    (hwk : ∀ k, IsBoxAdmissible (wk k))
    {M : ℝ≥0} (htv : ∀ k (i : Fin Nmat), TauCeti.totalVariationOn volume Ω (wk k i) ≤ M) :
    ∃ (w : MaterialDistributionLp Ω 1 Nmat) (hw : IsBoxAdmissible w) (φ : ℕ → ℕ),
      (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w i)) ∧
      (∀ i : Fin Nmat, TauCeti.totalVariationOn volume Ω (w i) ≤ M) ∧
      StrictMono φ ∧
      Tendsto (fun j ↦ wk (φ j)) atTop (𝓝 w) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ⊤ →
        Tendsto (fun j ↦ boxAdmissibleToLp hΩb q (hwk (φ j))) atTop
          (𝓝 (boxAdmissibleToLp hΩb q hw)) := by
  obtain ⟨w, φ, hw, htv_w, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_L1_of_boxAdmissible_totalVariationOn_le hΩb hwk htv
  refine ⟨w, hw, φ,
    fun i ↦ TauCeti.memBV_iff.mpr
      ⟨L1.integrable_coeFn (w i), (htv_w i).trans_lt ENNReal.coe_lt_top⟩,
    htv_w, hφ_mono, hφ_lim,
    fun q _ hq_top ↦ tendsto_Lq_of_tendsto_L1_of_isBoxAdmissible hΩb q hq_top
      (fun j ↦ hwk (φ j)) hw hφ_lim⟩

end GlobalBVCompactness

end Papers.arxiv_2206_02908
