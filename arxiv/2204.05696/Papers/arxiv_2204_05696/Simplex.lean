module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05696.SimplexPDF

import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Chebyshev Weight, Orthogonal Polynomials, and Reproducing Kernels on $\mathbb{T}^d$

Formalizes Section 4.5 (second part) of Buhmann and Xu, *Positive definite functions on a regular
domain* (`arXiv:2204.05696v3`, `main.tex`), under
standard Lean axioms, publicly re-exporting Section 4.5(a)--(b) simplex geometry and
$\Phi(\mathbb{T}^d)$ / $\mathrm{S}\Phi(\mathbb{T}^d)$ characterizations from
`Papers.«arxiv-2204.05696».SimplexPDF`, and formalizing the Chebyshev weight $W_0$, the Dirichlet
Lebesgue `withDensity` correspondence between the uniform sphere surface measure and
$(2 / \omega_d) W_0(x)\,\mathrm{d}x$ on $\mathbb{T}^d$, the orthogonal polynomial space
$\mathcal{V}_n(\mathbb{T}^d)$, and the $2^d$-average reproducing kernel addition formula (both for
`unitSimplexChebyshevMeasure` and in weighted Lebesgue `IsWeightedReproducingKernelOn` form).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `unitSimplexChebyshevWeight`, `measurable_unitSimplexChebyshevWeight`,
  `unitSimplexChebyshevWeight_nonneg`, `unitSimplexChebyshevWeight_pos_of_mem_open`,
  `unitSimplexChebyshevMeasure`, `map_coe_unitSimplexChebyshevMeasure`,
  `comap_volume_withDensity_unitSimplexChebyshevWeight`.
* `unitSimplexPolySubmodule`, `unitSimplexOrthoPolySubmodule`, `orthantReflect`,
  `unitSimplex_coordFlip_notMem`, `unitSimplex_sphereReflection_inner`,
  `unitSimplex_paperSqTypo_counterexample`.
* `unitSimplexReprodKernel`, `unitSimplexReprodKernel_comp_sphereTo`,
  `unitSimplexReprodKernel_slice_mem_poly`, `isReproducingKernelOn_unitSimplexReprodKernel`,
  `isWeightedReproducingKernelOn_unitSimplexReprodKernel`, `posSemidef_unitSimplexReprodKernel`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.5: `unitSimplexChebyshevWeight`,
  `unitSimplexChebyshevMeasure`, `map_coe_unitSimplexChebyshevMeasure`,
  `unitSimplexOrthoPolySubmodule`, `unitSimplexReprodKernel`,
  `isReproducingKernelOn_unitSimplexReprodKernel`,
  `isWeightedReproducingKernelOn_unitSimplexReprodKernel` (see `README.md` for formalization notes
  on the simplex addition formula).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.5(c): Chebyshev weight $W_0$, $\mathcal{V}_n(\mathbb{T}^d)$, addition formula -/

section SimplexReproducingKernel

/-- Chebyshev weight function $W_0(x) = 1 / \sqrt{x_0 \cdots x_{d-1} (1 - |x|)}$ on
`unitSimplex d`. -/
def unitSimplexChebyshevWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / Real.sqrt ((∏ i : Fin d, x i) * (1 - ∑ i : Fin d, x i))

theorem unitSimplexChebyshevWeight_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitSimplexChebyshevWeight d x =
      1 / Real.sqrt ((∏ i : Fin d, x i) * (1 - ∑ i : Fin d, x i)) := by rfl

@[simp, grind =]
theorem unitSimplexChebyshevWeight_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitSimplexChebyshevWeight d x =
      1 / Real.sqrt ((∏ i : Fin d, x i) * (1 - ∑ i : Fin d, x i)) := by rfl

/-- `unitSimplexChebyshevWeight d` is Borel-measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_unitSimplexChebyshevWeight (d : ℕ) :
    Measurable (unitSimplexChebyshevWeight d) := by
  have hcoord (i : Fin d) : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  refine measurable_const.div (Real.continuous_sqrt.measurable.comp ?_)
  exact (Finset.measurable_prod Finset.univ fun i _ ↦ hcoord i).mul
    (measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hcoord i))

/-- `unitSimplexChebyshevWeight d` is everywhere nonnegative. -/
theorem unitSimplexChebyshevWeight_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ unitSimplexChebyshevWeight d x :=
  div_nonneg zero_le_one (Real.sqrt_nonneg _)

/-- `unitSimplexChebyshevWeight` is strictly positive on `openUnitSimplex d`. -/
theorem unitSimplexChebyshevWeight_pos_of_mem_open {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openUnitSimplex d) : 0 < unitSimplexChebyshevWeight d x := by
  rw [unitSimplexChebyshevWeight_def]
  exact div_pos one_pos (Real.sqrt_pos.mpr
    (mul_pos (Finset.prod_pos fun i _ ↦ hx.1 i) (sub_pos.mpr hx.2)))

/-- Normalized Chebyshev probability measure on `unitSimplex d`, obtained as the pushforward of the
uniform sphere measure on $\mathbb{S}^d$ under $\xi \mapsto (\xi_0^2, \dots, \xi_{d-1}^2)$. -/
def unitSimplexChebyshevMeasure (d : ℕ) : Measure (unitSimplex d) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).map
    (sphereToUnitSimplex d)

/-- Unfolding formula for `unitSimplexChebyshevMeasure`. -/
theorem unitSimplexChebyshevMeasure_def (d : ℕ) :
    unitSimplexChebyshevMeasure d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).map
        (sphereToUnitSimplex d) := by rfl

/-- `unitSimplexChebyshevMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureUnitSimplexChebyshevMeasure (d : ℕ) :
    IsProbabilityMeasure (unitSimplexChebyshevMeasure d) := by
  rw [unitSimplexChebyshevMeasure_def]; infer_instance

private def finDropLastEquiv (d : ℕ) : Fin d ≃ {j : Fin (d + 1) // j ≠ Fin.last d} where
  toFun i := ⟨Fin.castSucc i, (Fin.castSucc_lt_last i).ne⟩
  invFun j := j.1.castPred j.2
  left_inv _ := Fin.castPred_castSucc
  right_inv j := Subtype.ext (Fin.castSucc_castPred j.1 j.2)

private lemma gamma_dirichlet_half_const (d : ℕ) :
    Real.Gamma (∑ _ : Fin (d + 1), (1 / 2 : ℝ)) / ∏ _ : Fin (d + 1), Real.Gamma (1 / 2) =
      2 / TauCeti.roundSphereVolume d := by
  have hsum : (∑ _ : Fin (d + 1), (1 / 2 : ℝ)) = ((d : ℝ) + 1) / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]; ring
  have hprod : (∏ _ : Fin (d + 1), Real.Gamma (1 / 2)) = Real.pi ^ (((d : ℝ) + 1) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.Gamma_one_half_eq,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; push_cast; ring
  have hgam_pos : 0 < Real.Gamma (((d : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hpi_pos : 0 < Real.pi ^ (((d : ℝ) + 1) / 2) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  rw [hsum, hprod, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  field_simp

private lemma rpow_neg_half_eq_inv_sqrt {t : ℝ} (ht : 0 < t) :
    t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]

private lemma unitSimplexChebyshevWeight_eq_zero_of_mem_diff_open {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitSimplex d) (hopen : x ∉ openUnitSimplex d) :
    unitSimplexChebyshevWeight d x = 0 := by
  rw [unitSimplexChebyshevWeight_def]
  have hrad_zero : (∏ i : Fin d, x i) * (1 - ∑ i : Fin d, x i) = 0 := by
    by_cases hpos : ∀ i : Fin d, 0 < x i
    · have hge : ¬ ∑ i : Fin d, x i < 1 := fun hlt ↦ hopen ⟨hpos, hlt⟩
      have heq1 : ∑ i : Fin d, x i = 1 := le_antisymm hx.2 (not_lt.mp hge)
      rw [heq1, sub_self, mul_zero]
    · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
      have hx0 : x i₀ = 0 := le_antisymm hi₀ (hx.1 i₀)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hx0, zero_mul]
  rw [hrad_zero, Real.sqrt_zero, div_zero]

/-- Under the simplex-to-orthant map, the uniform sphere surface measure pushes forward to
Lebesgue measure on $\mathbb{T}^d$ weighted by $(2 / \omega_d) W_0(x)$. -/
theorem map_coe_unitSimplexChebyshevMeasure (d : ℕ) :
    (unitSimplexChebyshevMeasure d).map Subtype.val =
      (volume.restrict (unitSimplex d)).withDensity (fun x ↦
        ENNReal.ofReal ((2 / TauCeti.roundSphereVolume d) * unitSimplexChebyshevWeight d x)) := by
  let E1 := EuclideanSpace ℝ (Fin (d + 1))
  let sqVec : sphere (0 : E1) 1 → E1 := fun u ↦ WithLp.toLp 2 fun j : Fin (d + 1) ↦ (u.val j) ^ 2
  let proj : E1 → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ WithLp.toLp 2 fun i : Fin d ↦ p (Fin.castSucc i)
  have hsq_meas : Measurable sqVec :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) j).comp
        continuous_subtype_val).pow 2)).measurable
  have hproj_meas : Measurable proj :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.castSucc i))).measurable
  have hcomp : (Subtype.val : unitSimplex d → EuclideanSpace ℝ (Fin d)) ∘ sphereToUnitSimplex d =
      proj ∘ sqVec := by
    ext u i; simp [sqVec, proj, coe_sphereToUnitSimplex_apply]
  let a : Fin (d + 1) → ℝ := fun _ ↦ 1 / 2
  have ha : ∀ j : Fin (d + 1), 0 < a j := fun _ ↦ by norm_num [a]
  let ePi : ({j : Fin (d + 1) // j ≠ Fin.last d} → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin (d + 1) // j ≠ Fin.last d} ↦ ℝ)
      (finDropLastEquiv d)).symm
  let eChart : ({j : Fin (d + 1) // j ≠ Fin.last d} → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    ePi.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  have heChart_apply (z : {j : Fin (d + 1) // j ≠ Fin.last d} → ℝ) (i : Fin d) :
      eChart z i = z (finDropLastEquiv d i) := rfl
  have heChart_symm_apply (x : EuclideanSpace ℝ (Fin d))
      (j : {j : Fin (d + 1) // j ≠ Fin.last d}) :
      eChart.symm x j = x ((finDropLastEquiv d).symm j) := by
    have h1 := heChart_apply (eChart.symm x) ((finDropLastEquiv d).symm j)
    rwa [eChart.apply_symm_apply, (finDropLastEquiv d).apply_symm_apply] at h1
  have hchart_comp : proj ∘ TauCeti.Probability.dirichletChart (Fin.last d) = ⇑eChart := by
    ext z i; dsimp only [Function.comp_apply, proj]
    rw [heChart_apply, show (WithLp.toLp 2 fun k : Fin d ↦
        TauCeti.Probability.dirichletChart (Fin.last d) z (Fin.castSucc k)) i =
      TauCeti.Probability.dirichletChart (Fin.last d) z (Fin.castSucc i) from rfl,
      TauCeti.Probability.dirichletChart_apply_of_ne (Fin.last d) z (Fin.castSucc_lt_last i).ne]
    rfl
  have hmp : MeasurePreserving eChart volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp
      ((MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : {j : Fin (d + 1) // j ≠ Fin.last d} ↦ ℝ) (finDropLastEquiv d)).symm)
  rw [unitSimplexChebyshevMeasure_def,
    Measure.map_map measurable_subtype_coe (continuous_sphereToUnitSimplex d).measurable, hcomp,
    ← Measure.map_map hproj_meas hsq_meas, TauCeti.Probability.map_sq_uniformSphereMeasure,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha (Fin.last d),
    Measure.map_map hproj_meas TauCeti.Probability.measurable_dirichletChart, hchart_comp,
    MeasurableEquiv.map_withDensity, hmp.map_eq,
    ← withDensity_indicator (measurableSet_unitSimplex d)]
  congr 1; funext x
  have hmem_iff : eChart.symm x ∈ TauCeti.Probability.dirichletChartRegion (Fin.last d) ↔
      x ∈ openUnitSimplex d := by
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff, mem_openUnitSimplex]
    simp_rw [heChart_symm_apply]
    refine and_congr ?_ ?_
    · exact ⟨fun h i ↦ by simpa using h (finDropLastEquiv d i), fun h j ↦ h _⟩
    · rw [(finDropLastEquiv d).symm.sum_comp (fun i : Fin d ↦ x i)]
  by_cases hopen : x ∈ openUnitSimplex d
  · have hz : eChart.symm x ∈ TauCeti.Probability.dirichletChartRegion (Fin.last d) :=
      hmem_iff.mpr hopen
    rw [Set.indicator_of_mem (openUnitSimplex_subset_unitSimplex d hopen),
      TauCeti.Probability.dirichletChartPDF_of_mem a hz]
    congr 1
    simp only [a, heChart_symm_apply]
    rw [gamma_dirichlet_half_const d,
      (finDropLastEquiv d).symm.prod_comp (fun i : Fin d ↦ (x i) ^ ((1 / 2 : ℝ) - 1)),
      (finDropLastEquiv d).symm.sum_comp (fun i : Fin d ↦ x i)]
    have hprod_sqrt : (∏ i : Fin d, (x i) ^ ((1 / 2 : ℝ) - 1)) =
        (Real.sqrt (∏ i : Fin d, x i))⁻¹ := by
      calc (∏ i : Fin d, (x i) ^ ((1 / 2 : ℝ) - 1))
          = ∏ i : Fin d, (Real.sqrt (x i))⁻¹ :=
            Finset.prod_congr rfl fun i _ ↦ rpow_neg_half_eq_inv_sqrt (hopen.1 i)
        _ = (∏ i : Fin d, Real.sqrt (x i))⁻¹ := Finset.prod_inv_distrib _
        _ = (Real.sqrt (∏ i : Fin d, x i))⁻¹ := by
            rw [Real.sqrt_prod Finset.univ fun i _ ↦ (hopen.1 i).le]
    rw [hprod_sqrt, rpow_neg_half_eq_inv_sqrt (sub_pos.mpr hopen.2),
      unitSimplexChebyshevWeight_def,
      Real.sqrt_mul (Finset.prod_nonneg fun i _ ↦ (hopen.1 i).le)]
    ring
  · have hnotz : eChart.symm x ∉ TauCeti.Probability.dirichletChartRegion (Fin.last d) :=
      fun hz ↦ hopen (hmem_iff.mp hz)
    rw [TauCeti.Probability.dirichletChartPDF_of_notMem a hnotz]
    by_cases hcl : x ∈ unitSimplex d
    · rw [Set.indicator_of_mem hcl,
        unitSimplexChebyshevWeight_eq_zero_of_mem_diff_open hcl hopen, mul_zero,
        ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hcl]

/-- On the subtype `unitSimplex d`, weighting the pullback Lebesgue measure
`volume.comap Subtype.val` by `(2 / ω_d) W_0` recovers `unitSimplexChebyshevMeasure d`. -/
theorem comap_volume_withDensity_unitSimplexChebyshevWeight (d : ℕ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap
        (Subtype.val : unitSimplex d → _)).withDensity
        (fun x ↦ ENNReal.ofReal
          ((2 / TauCeti.roundSphereVolume d) * unitSimplexChebyshevWeight d x)) =
      unitSimplexChebyshevMeasure d := by
  have hemb : MeasurableEmbedding (Subtype.val : unitSimplex d → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_unitSimplex d)
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((2 / TauCeti.roundSphereVolume d) * unitSimplexChebyshevWeight d y)
  apply hemb.map_injective
  change ((((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val).withDensity
      (g ∘ Subtype.val)).map Subtype.val) = (unitSimplexChebyshevMeasure d).map Subtype.val
  rw [MeasurableEmbedding.map_withDensity_comp hemb g, hemb.map_comap, Subtype.range_coe,
    map_coe_unitSimplexChebyshevMeasure d]

/-- Submodule of real multivariate polynomials of total degree at most `n` restricted to
`unitSimplex d`. -/
def unitSimplexPolySubmodule (d n : ℕ) : Submodule ℝ (unitSimplex d → ℝ) where
  carrier := {Q | ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n ∧
    ∀ x : unitSimplex d, Q x = MvPolynomial.eval (fun i : Fin d ↦ x.1 i) P}
  zero_mem' := ⟨0, by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro Q₁ Q₂ ⟨P₁, h1, hQ1⟩ ⟨P₂, h2, hQ2⟩
    refine ⟨P₁ + P₂, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2), fun x ↦ ?_⟩
    change Q₁ x + Q₂ x = _; rw [hQ1 x, hQ2 x, map_add]
  smul_mem' := by
    rintro c Q ⟨P, hP, hPQ⟩
    refine ⟨c • P, (MvPolynomial.totalDegree_smul_le _ _).trans hP, fun x ↦ ?_⟩
    change c * Q x = _; rw [hPQ x]; simp

theorem unitSimplexPolySubmodule_def (d n : ℕ) (Q : unitSimplex d → ℝ) :
    Q ∈ unitSimplexPolySubmodule d n ↔ ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n ∧
      ∀ x : unitSimplex d, Q x = MvPolynomial.eval (fun i : Fin d ↦ x.1 i) P := by rfl

@[simp, grind =]
theorem mem_unitSimplexPolySubmodule_iff {d n : ℕ} {Q : unitSimplex d → ℝ} :
    Q ∈ unitSimplexPolySubmodule d n ↔ ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n ∧
      ∀ x : unitSimplex d, Q x = MvPolynomial.eval (fun i : Fin d ↦ x.1 i) P := by rfl

private lemma continuous_of_mem_unitSimplexPolySubmodule {d n : ℕ} {Q : unitSimplex d → ℝ}
    (hQ : Q ∈ unitSimplexPolySubmodule d n) : Continuous Q := by
  obtain ⟨P, _, hPQ⟩ := mem_unitSimplexPolySubmodule_iff.mp hQ; rw [funext hPQ]
  exact (continuous_mvPolynomial_eval_pi P).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      continuous_subtype_val)

/-- Space $\mathcal{V}_n(\mathbb{T}^d)$ of Chebyshev orthogonal polynomials of degree `n` on
`unitSimplex d`. -/
def unitSimplexOrthoPolySubmodule (d n : ℕ) : Submodule ℝ (unitSimplex d → ℝ) where
  carrier := {Q | Q ∈ unitSimplexPolySubmodule d n ∧
    ∀ m < n, ∀ R ∈ unitSimplexPolySubmodule d m,
      ∫ y, Q y * R y ∂unitSimplexChebyshevMeasure d = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ _ ↦ by simp⟩
  add_mem' {Q₁ Q₂} h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, fun m hm R hR ↦ by
    have hi (f : unitSimplex d → ℝ) (hf : Continuous f) :
        Integrable (fun y ↦ f y * R y) (unitSimplexChebyshevMeasure d) :=
      (hf.mul (continuous_of_mem_unitSimplexPolySubmodule hR)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ y, (Q₁ y + Q₂ y) * R y ∂unitSimplexChebyshevMeasure d = 0
    simp_rw [add_mul]
    rw [integral_add (hi Q₁ (continuous_of_mem_unitSimplexPolySubmodule h₁.1))
        (hi Q₂ (continuous_of_mem_unitSimplexPolySubmodule h₂.1)),
      h₁.2 m hm R hR, h₂.2 m hm R hR, add_zero]⟩
  smul_mem' c {Q} hQ := ⟨Submodule.smul_mem _ c hQ.1, fun m hm R hR ↦ by
    change ∫ y, (c * Q y) * R y ∂unitSimplexChebyshevMeasure d = 0
    simp_rw [mul_assoc]; rw [integral_const_mul, hQ.2 m hm R hR, mul_zero]⟩

theorem unitSimplexOrthoPolySubmodule_def (d n : ℕ) (Q : unitSimplex d → ℝ) :
    Q ∈ unitSimplexOrthoPolySubmodule d n ↔ Q ∈ unitSimplexPolySubmodule d n ∧
      ∀ m < n, ∀ R ∈ unitSimplexPolySubmodule d m,
        ∫ y, Q y * R y ∂unitSimplexChebyshevMeasure d = 0 := by rfl

@[simp, grind =]
theorem mem_unitSimplexOrthoPolySubmodule_iff {d n : ℕ} {Q : unitSimplex d → ℝ} :
    Q ∈ unitSimplexOrthoPolySubmodule d n ↔ Q ∈ unitSimplexPolySubmodule d n ∧
      ∀ m < n, ∀ R ∈ unitSimplexPolySubmodule d m,
        ∫ y, Q y * R y ∂unitSimplexChebyshevMeasure d = 0 := by rfl

/-- Coordinate-hyperplane sign reflection in $\mathbb{R}^{d+1}$ indexed by
`δ : Fin (d + 1) → Bool`. -/
def orthantReflect (d : ℕ) (δ : Fin (d + 1) → Bool) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun v := WithLp.toLp 2 fun j : Fin (d + 1) ↦ (if δ j then (-1 : ℝ) else 1) * v j
  invFun v := WithLp.toLp 2 fun j : Fin (d + 1) ↦ (if δ j then (-1 : ℝ) else 1) * v j
  left_inv v := by
    ext j; change (if δ j then (-1 : ℝ) else 1) * ((if δ j then (-1 : ℝ) else 1) * v j) = v j
    by_cases h : δ j <;> simp [h]
  right_inv v := by
    ext j; change (if δ j then (-1 : ℝ) else 1) * ((if δ j then (-1 : ℝ) else 1) * v j) = v j
    by_cases h : δ j <;> simp [h]
  map_add' u v := by
    ext j; change (if δ j then (-1 : ℝ) else 1) * (u j + v j) =
      (if δ j then (-1 : ℝ) else 1) * u j + (if δ j then (-1 : ℝ) else 1) * v j; ring
  map_smul' c v := by
    ext j; change (if δ j then (-1 : ℝ) else 1) * (c * v j) =
      c * ((if δ j then (-1 : ℝ) else 1) * v j); ring
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change |(if δ j then (-1 : ℝ) else 1) * v j| ^ 2 = |v j| ^ 2
    by_cases h : δ j <;> simp [h]

theorem orthantReflect_def (d : ℕ) (δ : Fin (d + 1) → Bool) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    orthantReflect d δ v =
      WithLp.toLp 2 fun j : Fin (d + 1) ↦ (if δ j then (-1 : ℝ) else 1) * v j := by rfl

@[simp, grind =]
theorem orthantReflect_apply (d : ℕ) (δ : Fin (d + 1) → Bool) (v : EuclideanSpace ℝ (Fin (d + 1)))
    (j : Fin (d + 1)) :
    orthantReflect d δ v j = (if δ j then (-1 : ℝ) else 1) * v j := by rfl

/-- Coordinate reflection leaves `unitSimplex 2`: for `y = EuclideanSpace.single 0 (1 / 2) ∈
unitSimplex 2`, flipping the first coordinate produces `-y.1 ∉ unitSimplex 2`. -/
theorem unitSimplex_coordFlip_notMem :
    let y : unitSimplex 2 := ⟨EuclideanSpace.single 0 (1 / 2),
      fun i ↦ by simp only [PiLp.single_apply]; split_ifs <;> norm_num, by simp; norm_num⟩
    (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -(y.1 i) else y.1 i) = -y.1 ∧
      -y.1 ∉ unitSimplex 2 := by
  intro y; refine ⟨by ext i; fin_cases i <;> simp [y], fun hmem ↦ ?_⟩
  have h0 := hmem.1 0; simp only [y, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at h0
  norm_num at h0

/-- On the sphere lift $T(y) \in \mathbb{S}^d$, coordinate-hyperplane reflection `orthantReflect`
reproduces the signed simplex inner product. -/
theorem unitSimplex_sphereReflection_inner (d : ℕ) (x y : unitSimplex d) (ε : Fin d → Bool) :
    ⟪((unitSimplexEquivSphereQuadrant d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
        orthantReflect d (Fin.snoc ε false)
          ((unitSimplexEquivSphereQuadrant d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      (∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) * (Real.sqrt (x.1 i) * Real.sqrt (y.1 i))) +
        Real.sqrt (1 - ∑ i : Fin d, x.1 i) * Real.sqrt (1 - ∑ i : Fin d, y.1 i) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [orthantReflect_apply, Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
    one_mul, coe_unitSimplexEquivSphereQuadrant_apply_castSucc,
    coe_unitSimplexEquivSphereQuadrant_apply_last, RCLike.inner_apply, conj_trivial]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring) (mul_comm _ _)

/-- **Counterexample to the literal `\sqrt{1 - |y|^2}` typo**: at `d = 2, n = 1`, replacing
`\sqrt{1 - |y|}` by `\sqrt{1 - |y|^2}` breaks symmetry (`25 / 8 ≠ 5 / 4`) and kernel reproduction
on `unitSimplexOrthoPolySubmodule 2 1`. -/
theorem unitSimplex_paperSqTypo_counterexample :
    let K_typo : unitSimplex 2 → unitSimplex 2 → ℝ := fun x y ↦
      (1 / 4 : ℝ) * ∑ ε : Fin 2 → Bool,
        (scaledGegenbauerPoly ℝ (1 / 2) 2).eval
          ((∑ i : Fin 2, (if ε i then (-1 : ℝ) else 1) *
              (Real.sqrt (x.1 i) * Real.sqrt (y.1 i))) +
            Real.sqrt (1 - ∑ i : Fin 2, x.1 i) *
              Real.sqrt (1 - (∑ i : Fin 2, y.1 i) ^ 2))
    let x₀ : unitSimplex 2 := ⟨0, fun _ ↦ le_rfl, by simp⟩
    let y₀ : unitSimplex 2 := ⟨EuclideanSpace.single 0 (1 / 2),
      fun i ↦ by simp only [PiLp.single_apply]; split_ifs <;> norm_num, by simp; norm_num⟩
    K_typo x₀ y₀ = 25 / 8 ∧ K_typo y₀ x₀ = 5 / 4 ∧ K_typo x₀ y₀ ≠ K_typo y₀ x₀ ∧
      ¬ IsReproducingKernelOn (unitSimplexOrthoPolySubmodule 2 1)
        (unitSimplexChebyshevMeasure 2) K_typo := by
  intro K_typo x₀ y₀
  have hZ2 (t : ℝ) : (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) 2).eval t =
      (15 / 2 : ℝ) * t ^ 2 - 5 / 2 := by
    rw [eval_scaledGegenbauerPoly, Polynomial.gegenbauerPoly_half_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.cast_ofNat]; ring
  have hx0 (i : Fin 2) : x₀.1 i = 0 := rfl
  have hsum_y0 : ∑ i : Fin 2, y₀.1 i = 1 / 2 := by simp [y₀]
  have hK1 : K_typo x₀ y₀ = 25 / 8 := by
    dsimp only [K_typo]; simp only [hx0, hsum_y0, Real.sqrt_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, sub_zero, Real.sqrt_one, one_mul, zero_add, hZ2]
    rw [Real.sq_sqrt (by norm_num)]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]; norm_num
  have hK2 : K_typo y₀ x₀ = 5 / 4 := by
    dsimp only [K_typo]; simp only [hx0, hsum_y0, Real.sqrt_zero, mul_zero, Finset.sum_const_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, mul_one,
      zero_add, hZ2]
    rw [Real.sq_sqrt (by norm_num)]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]; norm_num
  have hne : K_typo x₀ y₀ ≠ K_typo y₀ x₀ := by rw [hK1, hK2]; norm_num
  exact ⟨hK1, hK2, hne, fun hK ↦ hne (hK.symm x₀ y₀)⟩

/-- Repaired $2^d$-average reproducing kernel $\mathsf{P}_n(W_0; x, y)$ of
$\mathcal{V}_n(\mathbb{T}^d)$. -/
def unitSimplexReprodKernel (d n : ℕ) (x y : unitSimplex d) : ℝ :=
  (1 / (2 : ℝ) ^ d) * ∑ ε : Fin d → Bool,
    (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
      ((∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) * (Real.sqrt (x.1 i) * Real.sqrt (y.1 i))) +
        Real.sqrt (1 - ∑ i : Fin d, x.1 i) * Real.sqrt (1 - ∑ i : Fin d, y.1 i))

/-- Unfolding formula for `unitSimplexReprodKernel`. -/
theorem unitSimplexReprodKernel_def (d n : ℕ) (x y : unitSimplex d) :
    unitSimplexReprodKernel d n x y =
      (1 / (2 : ℝ) ^ d) * ∑ ε : Fin d → Bool,
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          ((∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) *
              (Real.sqrt (x.1 i) * Real.sqrt (y.1 i))) +
            Real.sqrt (1 - ∑ i : Fin d, x.1 i) * Real.sqrt (1 - ∑ i : Fin d, y.1 i)) := by rfl

@[simp, grind =]
theorem unitSimplexReprodKernel_apply (d n : ℕ) (x y : unitSimplex d) :
    unitSimplexReprodKernel d n x y =
      (1 / (2 : ℝ) ^ d) * ∑ ε : Fin d → Bool,
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          ((∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) *
              (Real.sqrt (x.1 i) * Real.sqrt (y.1 i))) +
            Real.sqrt (1 - ∑ i : Fin d, x.1 i) * Real.sqrt (1 - ∑ i : Fin d, y.1 i)) := by rfl

/-- Symmetry of `unitSimplexReprodKernel`. -/
theorem unitSimplexReprodKernel_symm (d n : ℕ) (x y : unitSimplex d) :
    unitSimplexReprodKernel d n x y = unitSimplexReprodKernel d n y x := by
  rw [unitSimplexReprodKernel_def, unitSimplexReprodKernel_def]
  congr 1; refine Finset.sum_congr rfl fun ε _ ↦
    congrArg (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval ?_
  rw [mul_comm (Real.sqrt (1 - ∑ i : Fin d, x.1 i))]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (Real.sqrt (x.1 i))]

private lemma bool_xor_sign_mul (a : Bool) (u : ℝ) :
    (if xor a (decide (u < 0)) then (-1 : ℝ) else 1) * u = (if a then (-1 : ℝ) else 1) * |u| := by
  rcases lt_or_ge u 0 with h | h
  · rw [decide_eq_true h, abs_of_neg h]; cases a <;> simp
  · rw [decide_eq_false (not_lt.mpr h), abs_of_nonneg h]; cases a <;> simp

private lemma scaledGegenbauerPoly_even_eval_neg (lam : ℝ) (n : ℕ) (t : ℝ) :
    (scaledGegenbauerPoly ℝ lam (2 * n)).eval (-t) =
      (scaledGegenbauerPoly ℝ lam (2 * n)).eval t := by
  rw [scaledGegenbauerPoly_eval_neg, (even_two_mul n).neg_one_pow, one_mul]

/-- Exact $2^d$ vs. $2^{d+1}$ reflection-average identity lifting `unitSimplexReprodKernel` to
$\mathbb{S}^d$. -/
theorem unitSimplexReprodKernel_comp_sphereTo (d n : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    unitSimplexReprodKernel d n (sphereToUnitSimplex d ξ) (sphereToUnitSimplex d η) =
      (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool,
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
            orthantReflect d δ (η : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let sgn : Fin (d + 1) → Bool := fun j ↦ decide ((ξ : E) j * (η : E) j < 0)
  let shiftEquiv : (Fin (d + 1) → Bool) ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun δ j ↦ xor (δ j) (sgn j), invFun := fun δ j ↦ xor (δ j) (sgn j)
      left_inv := fun δ ↦ funext fun j ↦ by dsimp; cases δ j <;> cases sgn j <;> rfl
      right_inv := fun δ ↦ funext fun j ↦ by dsimp; cases δ j <;> cases sgn j <;> rfl }
  have hshift : ∑ δ : Fin (d + 1) → Bool,
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          ⟪(ξ : E), orthantReflect d δ (η : E)⟫ =
      ∑ δ : Fin (d + 1) → Bool,
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          (∑ j : Fin (d + 1), (if δ j then (-1 : ℝ) else 1) * |(ξ : E) j * (η : E) j|) := by
    refine Fintype.sum_equiv shiftEquiv _ _ fun δ ↦
      congrArg (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [shiftEquiv, Equiv.coe_fn_mk]
    rw [orthantReflect_apply, RCLike.inner_apply, conj_trivial]
    rw [show (if δ j then (-1 : ℝ) else 1) * (η : E) j * (ξ : E) j =
        (if δ j then (-1 : ℝ) else 1) * ((ξ : E) j * (η : E) j) by ring]
    have hinv : xor (xor (δ j) (sgn j)) (sgn j) = δ j := by cases δ j <;> cases sgn j <;> rfl
    rw [← bool_xor_sign_mul (xor (δ j) (sgn j)) ((ξ : E) j * (η : E) j), hinv]
  let snocEquiv : (Fin d → Bool) × Bool ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool) p.1 p.2
      invFun := fun δ ↦ (fun i ↦ δ (Fin.castSucc i), δ (Fin.last d))
      left_inv := fun p ↦ Prod.ext (funext fun i ↦ by dsimp only; exact Fin.snoc_castSucc _ _ _)
        (by dsimp only; exact Fin.snoc_last _ _)
      right_inv := fun δ ↦ funext (Fin.lastCases (Fin.snoc_last _ _) (Fin.snoc_castSucc _ _)) }
  have hsplit : ∑ δ : Fin (d + 1) → Bool,
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          (∑ j : Fin (d + 1), (if δ j then (-1 : ℝ) else 1) * |(ξ : E) j * (η : E) j|) =
      2 * ∑ ε : Fin d → Bool,
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          ((∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) *
              |(ξ : E) (Fin.castSucc i) * (η : E) (Fin.castSucc i)|) +
            |(ξ : E) (Fin.last d) * (η : E) (Fin.last d)|) := by
    rw [← Equiv.sum_comp snocEquiv (fun δ ↦ (scaledGegenbauerPoly ℝ
        (((d : ℝ) - 1) / 2) (2 * n)).eval
        (∑ j : Fin (d + 1), (if δ j then (-1 : ℝ) else 1) * |(ξ : E) j * (η : E) j|)),
      Fintype.sum_prod_type]
    have hev_eq (b : Bool) (ε : Fin d → Bool) :
        ∑ j : Fin (d + 1), (if snocEquiv (ε, b) j then (-1 : ℝ) else 1) * |(ξ : E) j * (η : E) j| =
          (∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) *
              |(ξ : E) (Fin.castSucc i) * (η : E) (Fin.castSucc i)|) +
            (if b then (-1 : ℝ) else 1) * |(ξ : E) (Fin.last d) * (η : E) (Fin.last d)| := by
      rw [Fin.sum_univ_castSucc]; dsimp only [snocEquiv, Equiv.coe_fn_mk]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hev_eq]; rw [Finset.sum_comm, Fintype.sum_bool]
    let negEquiv : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun ε i ↦ !(ε i), invFun := fun ε i ↦ !(ε i)
        left_inv := fun ε ↦ funext fun i ↦ Bool.not_not (ε i)
        right_inv := fun ε ↦ funext fun i ↦ Bool.not_not (ε i) }
    have hneg_sum :
        (∑ ε : Fin d → Bool, (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          ((∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) *
              |(ξ : E) (Fin.castSucc i) * (η : E) (Fin.castSucc i)|) +
            (-1 : ℝ) * |(ξ : E) (Fin.last d) * (η : E) (Fin.last d)|)) =
        ∑ ε : Fin d → Bool, (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval
          ((∑ i : Fin d, (if ε i then (-1 : ℝ) else 1) *
              |(ξ : E) (Fin.castSucc i) * (η : E) (Fin.castSucc i)|) +
            |(ξ : E) (Fin.last d) * (η : E) (Fin.last d)|) := by
      refine Fintype.sum_equiv negEquiv _ _ fun ε ↦ ?_
      rw [← scaledGegenbauerPoly_even_eval_neg]; congr 1
      have hflip (i : Fin d) :
          (if !(ε i) then (-1 : ℝ) else 1) = -(if ε i then (-1 : ℝ) else 1) := by
        cases ε i <;> norm_num
      simp only [negEquiv, Equiv.coe_fn_mk, hflip, neg_mul, Finset.sum_neg_distrib]; ring
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; rw [hneg_sum, ← two_mul]
  have hsqrt_i (i : Fin d) :
      Real.sqrt ((sphereToUnitSimplex d ξ).1 i) * Real.sqrt ((sphereToUnitSimplex d η).1 i) =
        |(ξ : E) (Fin.castSucc i) * (η : E) (Fin.castSucc i)| := by
    rw [coe_sphereToUnitSimplex_apply, coe_sphereToUnitSimplex_apply, Real.sqrt_sq_eq_abs,
      Real.sqrt_sq_eq_abs, abs_mul]
  have hsqrt_last :
      Real.sqrt (1 - ∑ i : Fin d, (sphereToUnitSimplex d ξ).1 i) *
          Real.sqrt (1 - ∑ i : Fin d, (sphereToUnitSimplex d η).1 i) =
        |(ξ : E) (Fin.last d) * (η : E) (Fin.last d)| := by
    simp_rw [coe_sphereToUnitSimplex_apply, one_sub_sum_sq_sphere, Real.sqrt_sq_eq_abs, abs_mul]
  rw [hshift, hsplit, unitSimplexReprodKernel_def]
  simp_rw [hsqrt_i, hsqrt_last]; rw [pow_succ]; ring

private lemma exists_poly_orthantReflect_avg (d k : ℕ) (p : MvPolynomial (Fin (d + 1)) ℝ)
    (hp : p.totalDegree ≤ k) :
    ∃ R : MvPolynomial (Fin d) ℝ, R.totalDegree ≤ k / 2 ∧
      ∀ (v : Fin (d + 1) → ℝ) (x : Fin d → ℝ),
        (∀ i : Fin d, v (Fin.castSucc i) ^ 2 = x i) →
        v (Fin.last d) ^ 2 = 1 - ∑ i : Fin d, x i →
        (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool,
          MvPolynomial.eval (fun j : Fin (d + 1) ↦ (if δ j then (-1 : ℝ) else 1) * v j) p =
          MvPolynomial.eval x R := by
  classical
  let S : MvPolynomial (Fin d) ℝ := 1 - ∑ i : Fin d, MvPolynomial.X i
  have hS_deg : S.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
    ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
      (MvPolynomial.totalDegree_X (R := ℝ) i).le)))
  let R : MvPolynomial (Fin d) ℝ := ∑ s ∈ p.support,
    if ∀ j : Fin (d + 1), Even (s j) then
      MvPolynomial.C (p.coeff s) *
        (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (s (Fin.castSucc i) / 2)) *
        S ^ (s (Fin.last d) / 2)
    else 0
  refine ⟨R, (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_),
    fun v x hxi hlast ↦ ?_⟩
  · by_cases hev : ∀ j : Fin (d + 1), Even (s j)
    · rw [ite_eq_left hev]
      have hs_le : (∑ j : Fin (d + 1), s j) ≤ k := by
        have h1 : s.sum (fun _ e ↦ e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1; exact h1.trans hp
      have h2mul : 2 * ((∑ i : Fin d, s (Fin.castSucc i) / 2) + s (Fin.last d) / 2) =
          ∑ j : Fin (d + 1), s j := by
        rw [mul_add, Finset.mul_sum, Fin.sum_univ_castSucc]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦
          Nat.two_mul_div_two_of_even (hev (Fin.castSucc i)))
          (Nat.two_mul_div_two_of_even (hev (Fin.last d)))
      have hprod_deg : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^
          (s (Fin.castSucc i) / 2)).totalDegree ≤ ∑ i : Fin d, s (Fin.castSucc i) / 2 :=
        (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]))
      have hpow_deg : (S ^ (s (Fin.last d) / 2)).totalDegree ≤ s (Fin.last d) / 2 :=
        (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hS_deg).trans (by omega))
      have hmul1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (p.coeff s))
        (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (s (Fin.castSucc i) / 2))
      have hmul2 := MvPolynomial.totalDegree_mul
        (MvPolynomial.C (p.coeff s) *
          ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (s (Fin.castSucc i) / 2))
        (S ^ (s (Fin.last d) / 2))
      rw [MvPolynomial.totalDegree_C, zero_add] at hmul1; omega
    · rw [ite_eq_right hev, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · have hR_ev : MvPolynomial.eval x R = ∑ s ∈ p.support,
        if ∀ j : Fin (d + 1), Even (s j) then
          p.coeff s * (∏ i : Fin d, x i ^ (s (Fin.castSucc i) / 2)) *
            (1 - ∑ i : Fin d, x i) ^ (s (Fin.last d) / 2)
        else 0 := by
      simp only [R, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp [S]
    rw [hR_ev]; simp_rw [MvPolynomial.eval_eq']; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hterm_eq (δ : Fin (d + 1) → Bool) :
        p.coeff s * ∏ j : Fin (d + 1), ((if δ j then (-1 : ℝ) else 1) * v j) ^ s j =
          (p.coeff s * ∏ j : Fin (d + 1), v j ^ s j) *
            ∏ j : Fin (d + 1), (if δ j then (-1 : ℝ) else 1) ^ s j := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]; ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    have hprod_sum :
        (∑ δ : Fin (d + 1) → Bool, ∏ j : Fin (d + 1), (if δ j then (-1 : ℝ) else 1) ^ s j) =
          ∏ j : Fin (d + 1), ((1 : ℝ) ^ s j + (-1 : ℝ) ^ s j) := by
      rw [← Fintype.prod_sum fun j (b : Bool) ↦ (if b then (-1 : ℝ) else 1) ^ s j]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool]; simp [add_comm]
    have havg_prod : (1 / (2 : ℝ) ^ (d + 1)) * ((p.coeff s * ∏ j : Fin (d + 1), v j ^ s j) *
          ∑ δ : Fin (d + 1) → Bool, ∏ j : Fin (d + 1), (if δ j then (-1 : ℝ) else 1) ^ s j) =
        (p.coeff s * ∏ j : Fin (d + 1), v j ^ s j) *
          ∏ j : Fin (d + 1), (((1 : ℝ) ^ s j + (-1 : ℝ) ^ s j) / 2) := by
      rw [hprod_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [havg_prod]
    by_cases hev : ∀ j : Fin (d + 1), Even (s j)
    · have h1 : ∏ j : Fin (d + 1), (((1 : ℝ) ^ s j + (-1 : ℝ) ^ s j) / 2) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rw [one_pow, (hev j).neg_one_pow]; norm_num
      have hv_prod : ∏ j : Fin (d + 1), v j ^ s j =
          (∏ i : Fin d, x i ^ (s (Fin.castSucc i) / 2)) *
            (1 - ∑ i : Fin d, x i) ^ (s (Fin.last d) / 2) := by
        rw [Fin.prod_univ_castSucc]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by
            rw [← hxi i, ← pow_mul, Nat.two_mul_div_two_of_even (hev (Fin.castSucc i))])
          (by rw [← hlast, ← pow_mul, Nat.two_mul_div_two_of_even (hev (Fin.last d))])
      rw [ite_eq_left hev, h1, mul_one, hv_prod, mul_assoc]
    · push Not at hev; obtain ⟨j₀, hj₀⟩ := hev
      have h0 : ∏ j : Fin (d + 1), (((1 : ℝ) ^ s j + (-1 : ℝ) ^ s j) / 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by
          rw [one_pow, hj₀.neg_one_pow]; norm_num)
      rw [ite_eq_right (not_forall.mpr ⟨j₀, Nat.not_even_iff_odd.mpr hj₀⟩), h0, mul_zero]

/-- For every fixed `y : unitSimplex d`, the slice `x ↦ unitSimplexReprodKernel d n x y` is a
polynomial of total degree at most `n`. -/
theorem unitSimplexReprodKernel_slice_mem_poly (d n : ℕ) (y : unitSimplex d) :
    (fun x ↦ unitSimplexReprodKernel d n x y) ∈ unitSimplexPolySubmodule d n := by
  let poly := scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)
  let ξy := (unitSimplexEquivSphereQuadrant d y).1
  let L : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ j : Fin (d + 1), MvPolynomial.C ((ξy : EuclideanSpace ℝ (Fin (d + 1))) j) * MvPolynomial.X j
  have hL_deg : L.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
  let pMv : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ k ∈ poly.support, MvPolynomial.C (poly.coeff k) * L ^ k
  have hpMv_deg : pMv.totalDegree ≤ 2 * n :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ by
      have hk_le : k ≤ 2 * n := (Polynomial.le_natDegree_of_mem_supp k hk).trans
        (natDegree_scaledGegenbauerPoly_le _ _ (2 * n))
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (poly.coeff k)) (L ^ k)
      rw [MvPolynomial.totalDegree_C, zero_add] at h1
      have h2 : (L ^ k).totalDegree ≤ k :=
        (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k hL_deg).trans (by omega))
      omega)
  obtain ⟨R, hR_deg, hR_ev⟩ := exists_poly_orthantReflect_avg d (2 * n) pMv hpMv_deg
  refine mem_unitSimplexPolySubmodule_iff.mpr ⟨R, hR_deg.trans (by omega), fun x ↦ ?_⟩
  let ξx := (unitSimplexEquivSphereQuadrant d x).1
  have hx_eq : sphereToUnitSimplex d ξx = x :=
    (unitSimplexEquivSphereQuadrant_symm_apply d _).symm.trans
      ((unitSimplexEquivSphereQuadrant d).symm_apply_apply x)
  have hy_eq : sphereToUnitSimplex d ξy = y :=
    (unitSimplexEquivSphereQuadrant_symm_apply d _).symm.trans
      ((unitSimplexEquivSphereQuadrant d).symm_apply_apply y)
  have hcomp := unitSimplexReprodKernel_comp_sphereTo d n ξx ξy
  rw [hx_eq, hy_eq] at hcomp
  have hxi (i : Fin d) : ((ξx : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) ^ 2 = x.1 i := by
    rw [coe_unitSimplexEquivSphereQuadrant_apply_castSucc, Real.sq_sqrt (x.2.1 i)]
  have hlast :
      ((ξx : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) ^ 2 = 1 - ∑ i : Fin d, x.1 i := by
    rw [coe_unitSimplexEquivSphereQuadrant_apply_last, Real.sq_sqrt (sub_nonneg.mpr x.2.2)]
  have hev_pMv (δ : Fin (d + 1) → Bool) :
      MvPolynomial.eval (fun j : Fin (d + 1) ↦
        (if δ j then (-1 : ℝ) else 1) * (ξx : EuclideanSpace ℝ (Fin (d + 1))) j) pMv =
      poly.eval ⟪(ξx : EuclideanSpace ℝ (Fin (d + 1))),
        orthantReflect d δ (ξy : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    have hL_ev : MvPolynomial.eval (fun j : Fin (d + 1) ↦
          (if δ j then (-1 : ℝ) else 1) * (ξx : EuclideanSpace ℝ (Fin (d + 1))) j) L =
        ⟪(ξx : EuclideanSpace ℝ (Fin (d + 1))),
          orthantReflect d δ (ξy : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
      simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, PiLp.inner_apply,
        orthantReflect_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [pMv, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hL_ev]
  rw [hcomp, ← hR_ev (fun j ↦ (ξx : EuclideanSpace ℝ (Fin (d + 1))) j) (fun i ↦ x.1 i) hxi hlast]
  congr 1; exact Finset.sum_congr rfl fun δ _ ↦ (hev_pMv δ).symm

private lemma lift_poly_to_sphere {d m : ℕ} {R : unitSimplex d → ℝ}
    (hR : R ∈ unitSimplexPolySubmodule d m) :
    ∃ P' : MvPolynomial (Fin (d + 1)) ℝ, P'.totalDegree ≤ 2 * m ∧
      ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        MvPolynomial.sphereEval P' η = R (sphereToUnitSimplex d η) := by
  obtain ⟨P, hP_deg, hPR⟩ := mem_unitSimplexPolySubmodule_iff.mp hR
  let P' : MvPolynomial (Fin (d + 1)) ℝ := ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) *
    ∏ i : Fin d, (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) ℝ) ^ (2 * s i)
  refine ⟨P', (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_),
    fun η ↦ ?_⟩
  · have hs_le : (∑ i : Fin d, s i) ≤ m := by
      have h1 : s.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1; exact h1.trans hP_deg
    have hprod_deg : (∏ i : Fin d, (MvPolynomial.X (Fin.castSucc i) :
        MvPolynomial (Fin (d + 1)) ℝ) ^ (2 * s i)).totalDegree ≤ ∑ i : Fin d, 2 * s i :=
      (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
        (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]))
    have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff s))
      (∏ i : Fin d, (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) ℝ) ^ (2 * s i))
    rw [MvPolynomial.totalDegree_C, zero_add] at hmul; rw [← Finset.mul_sum] at hprod_deg; omega
  · rw [hPR (sphereToUnitSimplex d η), MvPolynomial.sphereEval_apply]
    conv_rhs => rw [MvPolynomial.eval_eq']
    simp only [P', map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      coe_sphereToUnitSimplex_apply]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
      rw [pow_mul])

private lemma measurePreserving_orthantReflect (d : ℕ) (δ : Fin (d + 1) → Bool) :
    MeasurePreserving ((orthantReflect d δ).unitSphereEquiv)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      MeasurableEmbedding ((orthantReflect d δ).unitSphereEquiv) := by
  refine ⟨⟨(orthantReflect d δ).isometry_unitSphereEquiv.continuous.measurable, ?_⟩,
    (orthantReflect d δ).isometry_unitSphereEquiv.continuous.measurableEmbedding
      (orthantReflect d δ).unitSphereEquiv.injective⟩
  have hsub : ⇑(orthantReflect d δ).unitSphereEquiv = Subtype.map (orthantReflect d δ) fun x hx ↦
      ((orthantReflect d δ).map_mem_unitSphere_iff x).mpr hx :=
    funext fun η ↦ Subtype.ext ((orthantReflect d δ).coe_unitSphereEquiv_apply η)
  rw [hsub]; exact (orthantReflect d δ).map_uniformSphereMeasure

private lemma sphereToUnitSimplex_orthantReflect (d : ℕ) (δ : Fin (d + 1) → Bool)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereToUnitSimplex d ((orthantReflect d δ).unitSphereEquiv η) = sphereToUnitSimplex d η := by
  ext i; rw [coe_sphereToUnitSimplex_apply, coe_sphereToUnitSimplex_apply]
  rw [congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.castSucc i))
      ((orthantReflect d δ).coe_unitSphereEquiv_apply η), orthantReflect_apply]
  by_cases h : δ (Fin.castSucc i) <;> simp [h]

private lemma unitSimplexReprodKernel_comp_sphereTo_eq_zonal {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    unitSimplexReprodKernel d n (sphereToUnitSimplex d η) (sphereToUnitSimplex d ξ) =
      (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool,
        (MvPolynomial.zonalHarmonic (2 * n) ((orthantReflect d δ).unitSphereEquiv ξ) :
          C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) η := by
  rw [unitSimplexReprodKernel_comp_sphereTo]
  refine congrArg (1 / (2 : ℝ) ^ (d + 1) * ·) (Finset.sum_congr rfl fun δ _ ↦ ?_)
  rw [zonalHarmonic_eq_eval_scaledGegenbauerPoly hd (2 * n) _ η,
    ← (orthantReflect d δ).coe_unitSphereEquiv_apply ξ,
    real_inner_comm (η : EuclideanSpace ℝ (Fin (d + 1)))
      ((orthantReflect d δ).unitSphereEquiv ξ : EuclideanSpace ℝ (Fin (d + 1)))]

private lemma integral_sum_continuousMap_mul {d m : ℕ}
    (Yfam : ℕ → C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ))
    (Z : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    ∫ η, Z η * (∑ k ∈ Finset.range m, Yfam k) η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      ∑ k ∈ Finset.range m, ∫ η, Z η * Yfam k η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hfun : (fun η ↦ Z η * (∑ k ∈ Finset.range m, Yfam k) η) =
      fun η ↦ ∑ k ∈ Finset.range m, Z η * Yfam k η := by
    ext η; simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
  rw [hfun]
  exact integral_finsetSum (Finset.range m) fun k _ ↦
    (Z.continuous.mul (Yfam k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma integral_zonalHarmonic_mul_sphereEval_eq_zero {d k m : ℕ} (hk : k < m)
    {P' : MvPolynomial (Fin (d + 1)) ℝ} (hP'_deg : P'.totalDegree ≤ k)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (MvPolynomial.zonalHarmonic m ξ :
        C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) η * MvPolynomial.sphereEval P' η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
    (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
  rw [hYfam_sum, integral_sum_continuousMap_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (MvPolynomial.zonalHarmonic m ξ).2 with
    ⟨pz, hpz, hpz_eq⟩
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hYfam_mem j hj_le) with
    ⟨pj, hpj, hpj_eq⟩
  rw [← hpz_eq, ← hpj_eq]
  exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpz hpj (by omega)

private lemma sphereEval_comp_sphereToUnitSimplex_mem_harmonic {d n : ℕ} {Q : unitSimplex d → ℝ}
    (hQ : Q ∈ unitSimplexOrthoPolySubmodule d n) :
    ∃ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) (2 * n),
      ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Y η = Q (sphereToUnitSimplex d η) := by
  let E := EuclideanSpace ℝ (Fin (d + 1)); let S := sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  have : μS.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureUniformSphereMeasure
  obtain ⟨hQ_poly, hQ_ortho⟩ := mem_unitSimplexOrthoPolySubmodule_iff.mp hQ
  obtain ⟨P', hP'_deg, hP'_eval⟩ := lift_poly_to_sphere hQ_poly
  obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
    (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
  have hortho_lt (m : ℕ) (hm : m < 2 * n) (H : C(S, ℝ))
      (hH : H ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
      ∫ η : S, H η * MvPolynomial.sphereEval P' η ∂μS = 0 := by
    obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hH
    obtain ⟨Rpoly, hR_deg, hR_ev⟩ := exists_poly_orthantReflect_avg d m p
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le
    have hflip_int (δ : Fin (d + 1) → Bool) :
        ∫ η : S, MvPolynomial.sphereEval p η * MvPolynomial.sphereEval P' η ∂μS =
          ∫ η : S, MvPolynomial.sphereEval p ((orthantReflect d δ).unitSphereEquiv η) *
            MvPolynomial.sphereEval P' η ∂μS := by
      obtain ⟨hmp, hemb⟩ := measurePreserving_orthantReflect d δ
      conv_lhs => rw [← hmp.integral_comp hemb]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hP'_eval, sphereToUnitSimplex_orthantReflect, ← hP'_eval]
    have hi (δ : Fin (d + 1) → Bool) : Integrable (fun η : S ↦ MvPolynomial.sphereEval p
        ((orthantReflect d δ).unitSphereEquiv η) * MvPolynomial.sphereEval P' η) μS :=
      (((MvPolynomial.sphereEval p).continuous.comp
        (orthantReflect d δ).isometry_unitSphereEquiv.continuous).mul
        (MvPolynomial.sphereEval P').continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have havg_sum : ∫ η : S, MvPolynomial.sphereEval p η * MvPolynomial.sphereEval P' η ∂μS =
        (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool, ∫ η : S, MvPolynomial.sphereEval p
          ((orthantReflect d δ).unitSphereEquiv η) * MvPolynomial.sphereEval P' η ∂μS := by
      simp_rw [← hflip_int, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
    have hR_eq (η : S) :
        (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool,
            MvPolynomial.sphereEval p ((orthantReflect d δ).unitSphereEquiv η) =
          MvPolynomial.eval (fun i : Fin d ↦ (sphereToUnitSimplex d η).1 i) Rpoly := by
      rw [← hR_ev (fun j ↦ (η : E) j) (fun i ↦ (sphereToUnitSimplex d η).1 i)
        (fun i ↦ (coe_sphereToUnitSimplex_apply d η i).symm)
        (by simp_rw [coe_sphereToUnitSimplex_apply]; exact (one_sub_sum_sq_sphere η).symm)]
      congr 1; refine Finset.sum_congr rfl fun δ _ ↦ ?_; rw [MvPolynomial.sphereEval_apply]
      refine congrArg (fun v ↦ MvPolynomial.eval v p) (funext fun j ↦ ?_)
      rw [congrArg (fun v : E ↦ v j) ((orthantReflect d δ).coe_unitSphereEquiv_apply η),
        orthantReflect_apply]
    let R : unitSimplex d → ℝ := fun y ↦ MvPolynomial.eval (fun i : Fin d ↦ y.1 i) Rpoly
    have hR_mem : R ∈ unitSimplexPolySubmodule d (m / 2) :=
      mem_unitSimplexPolySubmodule_iff.mpr ⟨Rpoly, hR_deg, fun _ ↦ rfl⟩
    have hR_cont : Continuous (fun y ↦ Q y * R y) :=
      (continuous_of_mem_unitSimplexPolySubmodule hQ_poly).mul
        (continuous_of_mem_unitSimplexPolySubmodule hR_mem)
    rw [havg_sum, ← integral_finsetSum Finset.univ fun δ _ ↦ hi δ, ← integral_const_mul]
    have hswap : ∫ η : S, (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool,
          MvPolynomial.sphereEval p ((orthantReflect d δ).unitSphereEquiv η) *
            MvPolynomial.sphereEval P' η ∂μS =
        ∫ η : S, (fun y ↦ Q y * R y) (sphereToUnitSimplex d η) ∂μS :=
      integral_congr_ae (ae_of_all _ fun η ↦ by
        dsimp only; rw [← Finset.sum_mul, ← mul_assoc, hR_eq η, hP'_eval η, mul_comm])
    rw [hswap, ← integral_map (continuous_sphereToUnitSimplex d).measurable.aemeasurable
        hR_cont.aestronglyMeasurable, ← unitSimplexChebyshevMeasure_def]
    exact hQ_ortho (m / 2) (by omega) R hR_mem
  have hY_zero : ∀ k ∈ Finset.range (2 * n + 1), k ≠ 2 * n → Yfam k = 0 := fun k hk hkn ↦ by
    have hk_le : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h0 := hortho_lt k (lt_of_le_of_ne hk_le hkn) (Yfam k) (hYfam_mem k hk_le)
    rw [hYfam_sum, integral_sum_continuousMap_mul, Finset.sum_eq_single k (fun j hj hjk ↦ ?_)
      (fun hnot ↦ False.elim (hnot hk))] at h0
    · have hlp0 : ContinuousMap.toLp 2 μS ℝ (Yfam k) = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply k ⟨Yfam k, hYfam_mem k hk_le⟩,
          ← Submodule.coe_inner, MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral]; exact h0
      exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μS (hlp0.trans (map_zero _).symm)
    · rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (hYfam_mem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) with ⟨pj, hpj, hpj_eq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hYfam_mem k hk_le) with
        ⟨pk, hpk, hpk_eq⟩
      rw [← hpj_eq, ← hpk_eq]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpk hpj hjk.symm
  refine ⟨Yfam (2 * n), hYfam_mem (2 * n) le_rfl, fun η ↦ ?_⟩
  rw [← hP'_eval η, hYfam_sum, ContinuousMap.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single (2 * n) (fun k hk hkn ↦ by rw [hY_zero k hk hkn, ContinuousMap.zero_apply])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (2 * n)))))]

/-- **Repaired $2^d$-average reproducing kernel addition formula on $\mathbb{T}^d$ (`2 ≤ d`)**. -/
theorem isReproducingKernelOn_unitSimplexReprodKernel {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsReproducingKernelOn (unitSimplexOrthoPolySubmodule d n)
      (unitSimplexChebyshevMeasure d) (unitSimplexReprodKernel d n) := by
  let E := EuclideanSpace ℝ (Fin (d + 1)); let S := sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  rw [isReproducingKernelOn_def]
  refine ⟨unitSimplexReprodKernel_symm d n, fun y ↦ ?_, fun Q hQ x ↦ ?_, fun Q hQ x ↦ ?_⟩
  · refine mem_unitSimplexOrthoPolySubmodule_iff.mpr
      ⟨unitSimplexReprodKernel_slice_mem_poly d n y, fun m hm R hR ↦ ?_⟩
    obtain ⟨P', hP'_deg, hP'_eval⟩ := lift_poly_to_sphere hR
    have hcont : Continuous (fun z ↦ unitSimplexReprodKernel d n z y * R z) :=
      (continuous_of_mem_unitSimplexPolySubmodule
        (unitSimplexReprodKernel_slice_mem_poly d n y)).mul
        (continuous_of_mem_unitSimplexPolySubmodule hR)
    let ξy := (unitSimplexEquivSphereQuadrant d y).1
    have hy_eq : sphereToUnitSimplex d ξy = y :=
      (unitSimplexEquivSphereQuadrant_symm_apply d _).symm.trans
        ((unitSimplexEquivSphereQuadrant d).symm_apply_apply y)
    have hrew : (fun η : S ↦ unitSimplexReprodKernel d n (sphereToUnitSimplex d η) y *
          R (sphereToUnitSimplex d η)) =
        fun η : S ↦ (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool,
          (MvPolynomial.zonalHarmonic (2 * n) ((orthantReflect d δ).unitSphereEquiv ξy) :
            C(S, ℝ)) η * MvPolynomial.sphereEval P' η := by
      ext η; rw [← hy_eq, unitSimplexReprodKernel_comp_sphereTo_eq_zonal hd n ξy η, ← hP'_eval η,
        mul_assoc, Finset.sum_mul]
    have hi (δ : Fin (d + 1) → Bool) : Integrable (fun η : S ↦ (MvPolynomial.zonalHarmonic (2 * n)
        ((orthantReflect d δ).unitSphereEquiv ξy) : C(S, ℝ)) η * MvPolynomial.sphereEval P' η) μS :=
      ((MvPolynomial.zonalHarmonic (2 * n) _).1.continuous.mul
        (MvPolynomial.sphereEval P').continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [unitSimplexChebyshevMeasure_def, integral_map (continuous_sphereToUnitSimplex
      d).measurable.aemeasurable hcont.aestronglyMeasurable, hrew, integral_const_mul,
      integral_finsetSum Finset.univ fun δ _ ↦ hi δ]
    have h0 (δ : Fin (d + 1) → Bool) : ∫ η : S, (MvPolynomial.zonalHarmonic (2 * n)
        ((orthantReflect d δ).unitSphereEquiv ξy) : C(S, ℝ)) η * MvPolynomial.sphereEval P' η ∂μS =
        0 :=
      integral_zonalHarmonic_mul_sphereEval_eq_zero (by omega : 2 * m < 2 * n) hP'_deg
        ((orthantReflect d δ).unitSphereEquiv ξy)
    rw [Finset.sum_eq_zero fun δ _ ↦ h0 δ, mul_zero]
  · have hK_cont : Continuous (fun y ↦ unitSimplexReprodKernel d n x y) := by
      simpa only [unitSimplexReprodKernel_symm d n x] using
        continuous_of_mem_unitSimplexPolySubmodule (unitSimplexReprodKernel_slice_mem_poly d n x)
    exact (hK_cont.mul (continuous_of_mem_unitSimplexPolySubmodule
      ((mem_unitSimplexOrthoPolySubmodule_iff.mp hQ).1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · obtain ⟨Y, hY, hYQ⟩ := sphereEval_comp_sphereToUnitSimplex_mem_harmonic hQ
    have hc : Continuous (fun y ↦ unitSimplexReprodKernel d n x y) := by
      simpa only [unitSimplexReprodKernel_symm d n x] using
        continuous_of_mem_unitSimplexPolySubmodule (unitSimplexReprodKernel_slice_mem_poly d n x)
    have hK_cont : Continuous (fun y ↦ unitSimplexReprodKernel d n x y * Q y) :=
      hc.mul (continuous_of_mem_unitSimplexPolySubmodule
        ((mem_unitSimplexOrthoPolySubmodule_iff.mp hQ).1))
    let ξx := (unitSimplexEquivSphereQuadrant d x).1
    have hx_eq : sphereToUnitSimplex d ξx = x :=
      (unitSimplexEquivSphereQuadrant_symm_apply d _).symm.trans
        ((unitSimplexEquivSphereQuadrant d).symm_apply_apply x)
    have hrew : (fun η : S ↦ unitSimplexReprodKernel d n x (sphereToUnitSimplex d η) *
          Q (sphereToUnitSimplex d η)) =
        fun η : S ↦ (1 / (2 : ℝ) ^ (d + 1)) * ∑ δ : Fin (d + 1) → Bool,
          (MvPolynomial.zonalHarmonic (2 * n) ((orthantReflect d δ).unitSphereEquiv ξx) :
            C(S, ℝ)) η * Y η := by
      ext η; rw [unitSimplexReprodKernel_symm, ← hx_eq,
        unitSimplexReprodKernel_comp_sphereTo_eq_zonal hd n ξx η, ← hYQ η, mul_assoc,
        Finset.sum_mul]
    have hi (δ : Fin (d + 1) → Bool) : Integrable (fun η : S ↦ (MvPolynomial.zonalHarmonic (2 * n)
        ((orthantReflect d δ).unitSphereEquiv ξx) : C(S, ℝ)) η * Y η) μS :=
      ((MvPolynomial.zonalHarmonic (2 * n) _).1.continuous.mul
        Y.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hterm (δ : Fin (d + 1) → Bool) : ∫ η : S, (MvPolynomial.zonalHarmonic (2 * n)
        ((orthantReflect d δ).unitSphereEquiv ξx) : C(S, ℝ)) η * Y η ∂μS = Q x := by
      rw [MvPolynomial.integral_zonalHarmonic_mul (2 * n) _ ⟨Y, hY⟩, hYQ,
        sphereToUnitSimplex_orthantReflect, hx_eq]
    rw [unitSimplexChebyshevMeasure_def, integral_map (continuous_sphereToUnitSimplex
      d).measurable.aemeasurable hK_cont.aestronglyMeasurable, hrew, integral_const_mul,
      integral_finsetSum Finset.univ fun δ _ ↦ hi δ]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp

/-- Weighted reproducing-kernel formulation of the simplex addition formula with respect to the
restricted Lebesgue measure on $\mathbb{T}^d$ and Chebyshev weight $(2 / \omega_d) W_0$. -/
theorem isWeightedReproducingKernelOn_unitSimplexReprodKernel {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsWeightedReproducingKernelOn (unitSimplexOrthoPolySubmodule d n)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : unitSimplex d → _))
      (fun x ↦ (2 / TauCeti.roundSphereVolume d) * unitSimplexChebyshevWeight d x)
      (unitSimplexReprodKernel d n) := by
  have hw_meas : Measurable (fun x : unitSimplex d ↦
      (2 / TauCeti.roundSphereVolume d) * unitSimplexChebyshevWeight d x) :=
    measurable_const.mul ((measurable_unitSimplexChebyshevWeight d).comp measurable_subtype_coe)
  have hw_nonneg (x : unitSimplex d) :
      0 ≤ (2 / TauCeti.roundSphereVolume d) * unitSimplexChebyshevWeight d x :=
    mul_nonneg (div_nonneg (by norm_num) (TauCeti.roundSphereVolume_pos d).le)
      (unitSimplexChebyshevWeight_nonneg d x)
  rw [isWeightedReproducingKernelOn_iff_withDensity hw_meas hw_nonneg,
    comap_volume_withDensity_unitSimplexChebyshevWeight d]
  exact isReproducingKernelOn_unitSimplexReprodKernel hd n

/-- The reproducing kernel `unitSimplexReprodKernel d n` is positive semidefinite for `2 ≤ d`. -/
theorem posSemidef_unitSimplexReprodKernel {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Matrix.PosSemidef (unitSimplexReprodKernel d n) :=
  (isReproducingKernelOn_unitSimplexReprodKernel hd n).posSemidef

end SimplexReproducingKernel

end Papers.arxiv_2204_05696

end
