module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M P, P Paramanathan, "Bivariate
   fractal interpolation functions on triangular domain for numerical integration and
   approximation", arXiv:2210.06435 (v1), https://arxiv.org/abs/2210.06435. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Modulus
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2210_06435.Interpolation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double Integration Formula, Scaling Factor Selection, and Error Analysis

This module formalizes Sections 3, 5, and 6 of Aparna M P and P Paramanathan,
`arXiv:2210.06435v1`:
- Section 3 (`bfif_double_integral_eq`, `sum_abs_det_baseLinearMatrix_eq_one`,
  `abs_double_integral_factor_lt_one`, `bfif_double_integral_formula`): the linear self-similarity
  equation $M = B + AM$, the area-partition identity $\sum_n |\det(L_n)| = 1$, the unconditional
  denominator bound $|A| < 1$, and the unconditional closed-form double integral formula
  $M = \frac{B}{1 - A}$ (Equation (8)) for the bivariate fractal interpolation function $f^*$ over
  the triangular domain $D$, repaired with $|\det(L_n)|$ in the change-of-variables Jacobian so
  reversed-orientation subtriangles are handled accurately.
- Section 5 (`leastSquares_alpha7_minimizes`, `abs_leastSquares_alpha7_le`,
  `subTriangleLeastSquaresObj`, `subTriangleLeastSquaresAlpha7`,
  `subTriangle_leastSquares_alpha7_minimizes`, `subTriangle_abs_leastSquares_alpha7_le`,
  `centroid_scaling_relation`, `bfif_centroid_scaling_relation`): the least-squares vertical
  scaling factor formula $\alpha_{n7}^*$ (Equation (13)), its Cauchy–Schwarz upper bound
  (Equation (14)), its direct specialization to `TriangulationIFSData` subdivision points, and the
  centroid formula (Equation (15)) evaluated directly on $f^*$, covering Equations (13)–(15).
- Section 6 (`ContinuousMap.modulusOfContinuity`, `bfif_sup_error_le`, `bfif_sup_error_bary_le`,
  `bfif_sup_error_det_le`, `subTriangle_leastSquares_alpha7_modulus_le`, `bfif_tendsto_uniform`,
  `double_integral_tendsto`, `double_integral_tendsto_of_leastSquares`): modulus of continuity
  $w_f(\delta)$ from `PaperLib.Probability.FunctionalLimit.Modulus`, uniform approximation
  error bounds (Lemma 6.1, including both the unconditional barycentric bound $k' = 1$ and the
  repaired determinantal bound dividing by $\min_n |\Delta_n|$; see `README.md`,
  *Formalization Notes*), the least-squares modulus bound $|\alpha_{n7}^*| \le w_f(\delta) k_h'$,
  and convergence of the interpolants and double integrals as $\delta \to 0^+$ (Theorem 6.1,
  with explicit scaling-decay bound `halpha_le` in `double_integral_tendsto` and least-squares
  specialization `double_integral_tendsto_of_leastSquares`).

## Main declarations

- `Papers.arxiv_2210_06435.TriangulationIFSData.bfif_double_integral_eq`: Section 3 linear
  self-similarity equation $M = B + AM$ and conditional formula $M = B / (1 - A)$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.sum_abs_det_baseLinearMatrix_eq_one`:
  Area-partition identity $\sum_n |\det(L_n)| = 1$ under measure-zero overlaps.
- `Papers.arxiv_2210_06435.TriangulationIFSData.abs_double_integral_factor_lt_one`:
  Unconditional bound $|A| = |\sum_n \alpha_{n7} |\det(L_n)|| < 1$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.bfif_double_integral_formula`: Unconditional
  Section 3 double integral formula $M = B / (1 - A)$ (Equation (8)).
- `Papers.arxiv_2210_06435.leastSquaresObj`: Least-squares objective $E(\alpha)$.
- `Papers.arxiv_2210_06435.leastSquaresAlpha7`: Explicit least-squares factor $\alpha_{n7}^*$
  (Equation (13)).
- `Papers.arxiv_2210_06435.leastSquares_alpha7_minimizes`: Global optimality of
  $\alpha_{n7}^*$.
- `Papers.arxiv_2210_06435.abs_leastSquares_alpha7_le`: Cauchy–Schwarz upper bound
  (Equation (14)).
- `Papers.arxiv_2210_06435.TriangulationIFSData.subTriangleLeastSquaresObj`: Subtriangle
  least-squares objective $E(\alpha)$ on subdivision points in $D_n$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.subTriangleLeastSquaresAlpha7`: Subtriangle
  least-squares factor $\alpha_{n7}^*$ (Equation (13)).
- `Papers.arxiv_2210_06435.TriangulationIFSData.subTriangle_leastSquares_alpha7_minimizes`:
  Unconstrained and $[-0.9, 0.9]$-constrained optimality of `subTriangleLeastSquaresAlpha7`.
- `Papers.arxiv_2210_06435.TriangulationIFSData.subTriangle_abs_leastSquares_alpha7_le`:
  Cauchy–Schwarz upper bound (Equation (14)) on `subTriangleLeastSquaresAlpha7`.
- `Papers.arxiv_2210_06435.TriangulationIFSData.centroid_scaling_relation`: Centroid formula
  (Equation (15)).
- `Papers.arxiv_2210_06435.TriangulationIFSData.bfif_centroid_scaling_relation`: Unconditional
  centroid scaling identity and ratio formula (Equation (15)) for the fixed-point BFIF $f^*$.
- `ContinuousMap.modulusOfContinuity`: Canonical modulus of continuity $w_f(\delta)$ on $D$ from
  `PaperLib.Probability.FunctionalLimit.Modulus`.
- `Papers.arxiv_2210_06435.TriangulationIFSData.bfif_sup_error_le`: Lemma 6.1 sup-norm error
  bound $\|f - g\|_\infty \le w_f(\delta) k' + \frac{H_b \alpha_\infty}{1 - \alpha_\infty}$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.bfif_sup_error_bary_le`: Unconditional Lemma 6.1
  barycentric error bound ($k' = 1$).
- `Papers.arxiv_2210_06435.TriangulationIFSData.bfif_sup_error_det_le`: Unconditional repaired
  Lemma 6.1 determinantal error bound ($k' = 12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}| /
  \min_n |\Delta_n|$).
- `Papers.arxiv_2210_06435.TriangulationIFSData.subTriangle_leastSquares_alpha7_modulus_le`:
  Modulus-of-continuity bounds on $|\alpha_{n7}^*|$ with constants $\sqrt{S} k' / k_h$ and
  $S k' / k_h$.
- `Papers.arxiv_2210_06435.bfif_tendsto_uniform`: Uniform convergence of $g_m = f_m^*$ to $f$ as
  $\delta_m \to 0^+$.
- `Papers.arxiv_2210_06435.double_integral_tendsto`: Theorem 6.1 convergence of double
  integrals as mesh size $\delta \to 0^+$.
- `Papers.arxiv_2210_06435.double_integral_tendsto_of_leastSquares`: Theorem 6.1 specialization
  to least-squares scaling factors with $k_h' = S k' / k_h$.

## Source correspondence

- `main.tex`, Section 3 (Equation (8)), Section 5
  (Equations (13)–(15)), and Section 6 (Equation (16), Lemma 6.1, and Theorem 6.1).

## Formalization notes

- Section 3 (`main.tex`, lines 348 & 359): the Lebesgue change-of-variables formula writes
  $\det(L_n)$ without absolute value bars, which flips sign on reversed-orientation subtriangles;
  `bfif_double_integral_eq` uses $|\det(L_n)|$.
- Lemma 6.1 (`main.tex`, Equation (16), lines 471 & 479): in the determinantal bound for
  $|f(x, y) - h_n(x, y)|$, the denominator $|\Delta_n|$ was omitted from
  $k' = 12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}|$. Both the unconditional barycentric bound
  ($k' = 1$, `bfif_sup_error_bary_le`) and the repaired determinantal bound
  ($k' = 12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}| / \min_n |\Delta_n|$, `bfif_sup_error_det_le`)
  are formalized here.
- Theorem 6.1 (`main.tex`, lines 499–531): the literal statement leaves $\overline{\alpha_{n7}}$
  unconstrained, whereas convergence uses $|\alpha_{n7}| \le w_f(\delta_m) k_h'$ (`main.tex`,
  lines 518–525). `double_integral_tendsto` makes `halpha_le` explicit (refuted without it in
  `erratum4_theorem6_1_unconstrained_alpha7_counterexample`), and
  `double_integral_tendsto_of_leastSquares` specializes to Section 5's
  `subTriangleLeastSquaresAlpha7` compatible with `ValidTriangulation` (witnessed by
  `leastSquares_double_integral_tendsto_witness`).
- See `README.md` (*Formalization Notes*).
-/

namespace Papers.arxiv_2210_06435

open MeasureTheory

public section

namespace TriangulationIFSData

/-- Extension of the fixed-point BFIF $f^*$ by zero outside $D$. -/
noncomputable def bfifExt (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (p : Point2) : ℝ := by
  classical
  exact if hp : p ∈ D.base.domain then (D.rbFixedPoint hvalid).toContinuousMap ⟨p, hp⟩ else 0

theorem bfifExt_eq_of_mem (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    {p : Point2} (hp : p ∈ D.base.domain) :
    D.bfifExt hvalid p = (D.rbFixedPoint hvalid).toContinuousMap ⟨p, hp⟩ := by
  classical
  change (if h : p ∈ D.base.domain then
    (D.rbFixedPoint hvalid).toContinuousMap ⟨p, h⟩ else 0) = _
  split_ifs
  rfl

theorem continuousOn_bfifExt (D : TriangulationIFSData) (hvalid : D.ValidTriangulation) :
    ContinuousOn (D.bfifExt hvalid) D.base.domain := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (D.rbFixedPoint hvalid).toContinuousMap.continuous using 1
  ext p
  exact D.bfifExt_eq_of_mem hvalid p.2

theorem bfifExt_eq_verticalMap_of_mem_subDomain (D : TriangulationIFSData)
    (hvalid : D.ValidTriangulation) (n : D.ι) {p : Point2} (hp : p ∈ D.subDomain n) :
    D.bfifExt hvalid p =
      D.planarPart n (D.baseAffineInv n p) +
        D.alpha7 n * D.bfifExt hvalid (D.baseAffineInv n p) := by
  have hpD : p ∈ D.base.domain := D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩
  have hinvD : D.baseAffineInv n p ∈ D.base.domain := D.baseAffineInv_mapsTo_baseDomain n hp
  rw [D.bfifExt_eq_of_mem hvalid hpD, D.bfifExt_eq_of_mem hvalid hinvD,
    D.rbFixedPoint_spec hvalid n hp, verticalMap_def]

/-- Change of variables for Lebesgue integrals on $\mathbb{R}^2$ under the invertible affine map
$L_n : \mathbb{R}^2 \toᵃ[\mathbb{R}] \mathbb{R}^2$:
$$\int_{p \in D_n} \phi(p)\,d\mu(p) = |\det(L_n)| \int_{u \in D} \phi(L_n(u))\,d\mu(u).$$ -/
theorem setIntegral_subDomain_comp_baseAffineMap (D : TriangulationIFSData) (n : D.ι)
    (φ : Point2 → ℝ) :
    ∫ p in D.subDomain n, φ p =
      |(D.baseLinearMatrix n).det| * ∫ u in D.base.domain, φ (D.baseAffineMap n u) := by
  let e : (Fin 2 → ℝ) ≃ᵐ Point2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  let linPi : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![D.alpha1 n * v 0 + D.alpha2 n * v 1,
        D.alpha3 n * v 0 + D.alpha4 n * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  let cPi : Fin 2 → ℝ := ![D.beta1 n, D.beta2 n]
  have hdet_eq : LinearMap.det linPi = (D.baseLinearMatrix n).det := by
    have hlin_eq : linPi = Matrix.toLin' (D.baseLinearMatrix n) := by
      ext v i
      fin_cases i <;> fin_cases v <;> simp [linPi, baseLinearMatrix_def, Matrix.toLin'_apply]
    rw [hlin_eq, LinearMap.det_toLin']
  have hdet_ne : LinearMap.det linPi ≠ 0 := hdet_eq ▸ D.det_baseLinearMatrix_ne_zero n
  have hconj : ∀ v : Fin 2 → ℝ, D.baseAffineMap n (e v) = e (linPi v + cPi) := by
    intro v
    apply point2_ext
    · rw [D.xCoord_baseAffineMap]
      simp [e, linPi, cPi, xCoord_def, yCoord_def]
    · rw [D.yCoord_baseAffineMap]
      simp [e, linPi, cPi, xCoord_def, yCoord_def]
  have hmap_lin : Measure.map linPi volume =
      ENNReal.ofReal |(LinearMap.det linPi)⁻¹| • volume :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne
  have hmap_aff : Measure.map (fun v => linPi v + cPi) volume =
      ENNReal.ofReal |(LinearMap.det linPi)⁻¹| • volume := by
    have hadd : (fun v => linPi v + cPi) = (fun w => w + cPi) ∘ linPi := rfl
    rw [hadd,
      ← Measure.map_map (by fun_prop : Measurable (fun w : Fin 2 → ℝ => w + cPi))
        linPi.continuous_of_finiteDimensional.measurable,
      hmap_lin, Measure.map_smul (ENNReal.ofReal |(LinearMap.det linPi)⁻¹|),
      map_add_right_eq_self]
    fun_prop
  have hmap_L : Measure.map (D.baseAffineMap n) volume =
      ENNReal.ofReal |(D.baseLinearMatrix n).det|⁻¹ • volume := by
    calc Measure.map (D.baseAffineMap n) volume
        = Measure.map (D.baseAffineMap n) (Measure.map e volume) := by rw [he_mp.map_eq]
      _ = Measure.map (D.baseAffineMap n ∘ e) volume :=
          Measure.map_map (D.baseAffineMap n).continuous_of_finiteDimensional.measurable
            he_mp.measurable
      _ = Measure.map (e ∘ fun v => linPi v + cPi) volume := by
          congr 1; funext v; exact hconj v
      _ = Measure.map e (Measure.map (fun v => linPi v + cPi) volume) :=
          (Measure.map_map he_mp.measurable
            (linPi.continuous_of_finiteDimensional.add continuous_const).measurable).symm
      _ = Measure.map e (ENNReal.ofReal |(LinearMap.det linPi)⁻¹| • volume) := by
          rw [hmap_aff]
      _ = ENNReal.ofReal |(D.baseLinearMatrix n).det|⁻¹ • volume := by
          rw [Measure.map_smul (ENNReal.ofReal |(LinearMap.det linPi)⁻¹|), he_mp.map_eq,
            hdet_eq, abs_inv]
          exact he_mp.aemeasurable
  have himg : (D.baseAffineMap n) '' D.base.domain = D.subDomain n := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact D.baseAffineMap_mapsTo_subDomain n hu
    · intro hp
      exact ⟨D.baseAffineInv n p, D.baseAffineInv_mapsTo_baseDomain n hp,
        D.baseAffineMap_apply_baseAffineInv n p⟩
  have hemb : MeasurableEmbedding (D.baseAffineMap n) :=
    { injective := Function.LeftInverse.injective (D.baseAffineInv_apply_baseAffineMap n)
      measurable := (D.baseAffineMap n).continuous_of_finiteDimensional.measurable
      measurableSet_image' := fun s hs => by
        have himg_pre : (D.baseAffineMap n) '' s = (D.baseAffineInv n) ⁻¹' s := by
          ext p
          exact ⟨fun ⟨u, hu, hup⟩ => hup ▸ (by simpa using hu),
            fun hp => ⟨D.baseAffineInv n p, hp, D.baseAffineMap_apply_baseAffineInv n p⟩⟩
        rw [himg_pre]
        exact (D.baseAffineInv n).continuous_of_finiteDimensional.measurable hs }
  have hvol : (volume : Measure Point2) =
      ENNReal.ofReal |(D.baseLinearMatrix n).det| • Measure.map (D.baseAffineMap n) volume := by
    rw [hmap_L, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr (D.det_baseLinearMatrix_ne_zero n)),
      ENNReal.ofReal_one, one_smul]
  calc ∫ p in D.subDomain n, φ p
      = ∫ p in (D.baseAffineMap n) '' D.base.domain, φ p := by rw [himg]
    _ = ∫ p in (D.baseAffineMap n) '' D.base.domain, φ p
          ∂(ENNReal.ofReal |(D.baseLinearMatrix n).det| •
            Measure.map (D.baseAffineMap n) volume) := by
        conv_lhs => rw [hvol]
    _ = |(D.baseLinearMatrix n).det| *
          ∫ p in (D.baseAffineMap n) '' D.base.domain, φ p
            ∂(Measure.map (D.baseAffineMap n) volume) := by
        rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
          smul_eq_mul]
    _ = |(D.baseLinearMatrix n).det| * ∫ u in D.base.domain, φ (D.baseAffineMap n u) := by
        rw [hemb.setIntegral_map, Set.preimage_image_eq _ hemb.injective]

/-- Section 3 (Equation (8)): If the subtriangles $D_n$ have pairwise measure-zero intersections,
the double integral $M = \int_D f^*(x, y)\,d\mu(x, y)$ satisfies $M = B + A M$, and hence
$M = \frac{B}{1 - A}$ whenever $A \neq 1$. -/
theorem bfif_double_integral_eq (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (hdisj : ∀ n m : D.ι, n ≠ m → volume (D.subDomain n ∩ D.subDomain m) = 0) :
    let M : ℝ := ∫ p in D.base.domain, D.bfifExt hvalid p
    let A : ℝ := ∑ n : D.ι, D.alpha7 n * |(D.baseLinearMatrix n).det|
    let B : ℝ := ∑ n : D.ι, |(D.baseLinearMatrix n).det| *
      ∫ u in D.base.domain, D.planarPart n u
    M = B + A * M ∧ (A ≠ 1 → M = B / (1 - A)) := by
  classical
  let M : ℝ := ∫ p in D.base.domain, D.bfifExt hvalid p
  let A : ℝ := ∑ n : D.ι, D.alpha7 n * |(D.baseLinearMatrix n).det|
  let B : ℝ := ∑ n : D.ι, |(D.baseLinearMatrix n).det| *
    ∫ u in D.base.domain, D.planarPart n u
  have hint_base : IntegrableOn (D.bfifExt hvalid) D.base.domain :=
    (D.continuousOn_bfifExt hvalid).integrableOn_compact D.isCompact_baseDomain
  have hint_sub : ∀ n : D.ι, IntegrableOn (D.bfifExt hvalid) (D.subDomain n) := fun n =>
    hint_base.mono_set (fun p hp => D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩)
  have hcov_fin : (⋃ n ∈ (Finset.univ : Finset D.ι), D.subDomain n) = D.base.domain := by
    rw [D.cover_domain]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    rfl
  have hfin_union : ∀ (s : Finset D.ι),
      (∫ p in ⋃ n ∈ s, D.subDomain n, D.bfifExt hvalid p) =
        ∑ n ∈ s, ∫ p in D.subDomain n, D.bfifExt hvalid p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
      refine setIntegral_union₀ ?_
        (Finset.measurableSet_biUnion s fun n _ =>
          (D.isCompact_subDomain n).measurableSet).nullMeasurableSet
        (hint_sub a) (integrableOn_finset_iUnion.mpr fun n _ => hint_sub n)
      change volume (D.subDomain a ∩ ⋃ n ∈ s, D.subDomain n) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff (Finset.countable_toSet s)).mpr fun n hn =>
        hdisj a n (ne_of_mem_of_not_mem hn ha).symm
  have hsum_parts : M = ∑ n : D.ι, ∫ p in D.subDomain n, D.bfifExt hvalid p := by
    dsimp only [M]
    rw [← hcov_fin]
    exact hfin_union Finset.univ
  have hterm : ∀ n : D.ι,
      (∫ p in D.subDomain n, D.bfifExt hvalid p) =
        |(D.baseLinearMatrix n).det| * (∫ u in D.base.domain, D.planarPart n u) +
          (D.alpha7 n * |(D.baseLinearMatrix n).det|) * M := by
    intro n
    have hcongr : (∫ p in D.subDomain n, D.bfifExt hvalid p) =
        ∫ p in D.subDomain n,
          (D.planarPart n (D.baseAffineInv n p) +
            D.alpha7 n * D.bfifExt hvalid (D.baseAffineInv n p)) :=
      setIntegral_congr_fun (D.isCompact_subDomain n).measurableSet fun p hp =>
        D.bfifExt_eq_verticalMap_of_mem_subDomain hvalid n hp
    rw [hcongr, D.setIntegral_subDomain_comp_baseAffineMap n]
    have hsimp : (∫ u in D.base.domain,
          (D.planarPart n (D.baseAffineInv n (D.baseAffineMap n u)) +
            D.alpha7 n * D.bfifExt hvalid (D.baseAffineInv n (D.baseAffineMap n u)))) =
        ∫ u in D.base.domain, (D.planarPart n u + D.alpha7 n * D.bfifExt hvalid u) := by
      congr 1; ext u; simp
    rw [hsimp, integral_add
      ((D.planarPart n).continuous_of_finiteDimensional.continuousOn.integrableOn_compact
        D.isCompact_baseDomain)
      (hint_base.const_mul (D.alpha7 n)), integral_const_mul]
    dsimp only [M]
    ring
  have hMBAM : M = B + A * M := by
    calc M = ∑ n : D.ι, ∫ p in D.subDomain n, D.bfifExt hvalid p := hsum_parts
      _ = ∑ n : D.ι, (|(D.baseLinearMatrix n).det| * (∫ u in D.base.domain, D.planarPart n u) +
            (D.alpha7 n * |(D.baseLinearMatrix n).det|) * M) :=
          Finset.sum_congr rfl fun n _ => hterm n
      _ = B + A * M := by
          dsimp only [B, A]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine ⟨hMBAM, fun hA => ?_⟩
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA.symm
  rw [eq_div_iff h1A]
  linarith

/-- Section 3: If the subtriangles $D_n$ cover $D$ with pairwise measure-zero intersections, the
absolute Jacobian determinants $|\det(L_n)|$ partition the area of $D$ and sum to $1$. -/
theorem sum_abs_det_baseLinearMatrix_eq_one (D : TriangulationIFSData)
    (hdisj : ∀ n m : D.ι, n ≠ m → volume (D.subDomain n ∩ D.subDomain m) = 0) :
    ∑ n : D.ι, |(D.baseLinearMatrix n).det| = 1 := by
  classical
  have hcov_fin : (⋃ n ∈ (Finset.univ : Finset D.ι), D.subDomain n) = D.base.domain := by
    rw [D.cover_domain]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    rfl
  have hint_sub : ∀ n : D.ι, IntegrableOn (fun _ : Point2 => (1 : ℝ)) (D.subDomain n) := fun n =>
    continuousOn_const.integrableOn_compact (D.isCompact_subDomain n)
  have hfin_union : ∀ (s : Finset D.ι),
      (∫ _ in ⋃ n ∈ s, D.subDomain n, (1 : ℝ)) =
        ∑ n ∈ s, ∫ _ in D.subDomain n, (1 : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
      refine setIntegral_union₀ ?_
        (Finset.measurableSet_biUnion s fun n _ =>
          (D.isCompact_subDomain n).measurableSet).nullMeasurableSet
        (hint_sub a) (integrableOn_finset_iUnion.mpr fun n _ => hint_sub n)
      change volume (D.subDomain a ∩ ⋃ n ∈ s, D.subDomain n) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff (Finset.countable_toSet s)).mpr fun n hn =>
        hdisj a n (ne_of_mem_of_not_mem hn ha).symm
  have hvol_sum : (∫ _ in D.base.domain, (1 : ℝ)) =
      (∑ n : D.ι, |(D.baseLinearMatrix n).det|) * ∫ _ in D.base.domain, (1 : ℝ) := by
    calc (∫ _ in D.base.domain, (1 : ℝ))
        = ∫ _ in ⋃ n ∈ (Finset.univ : Finset D.ι), D.subDomain n, (1 : ℝ) := by rw [hcov_fin]
      _ = ∑ n : D.ι, ∫ _ in D.subDomain n, (1 : ℝ) := hfin_union Finset.univ
      _ = ∑ n : D.ι, |(D.baseLinearMatrix n).det| * ∫ _ in D.base.domain, (1 : ℝ) :=
          Finset.sum_congr rfl fun n _ =>
            D.setIntegral_subDomain_comp_baseAffineMap n (fun _ => (1 : ℝ))
      _ = (∑ n : D.ι, |(D.baseLinearMatrix n).det|) * ∫ _ in D.base.domain, (1 : ℝ) := by
          rw [← Finset.sum_mul]
  let U : Set Point2 := ⋂ j : Fin 3, (D.base.affineBasis.coord j) ⁻¹' Set.Ioi 0
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j =>
      isOpen_Ioi.preimage (D.base.affineBasis.coord j).continuous_of_finiteDimensional
  have hc_mem : D.base.centroid ∈ U := by
    rw [Set.mem_iInter]
    intro j
    change (0 : ℝ) < D.base.affineBasis.coord j D.base.centroid
    rw [← baryCoord_eq_simplex_coord]
    have hcomb : D.base.centroid =
        ((1 : ℝ) / 3) • D.base.vertex 0 + ((2 : ℝ) / 3) •
          (((1 : ℝ) / 2) • D.base.vertex 1 + ((1 : ℝ) / 2) • D.base.vertex 2) := by
      rw [Triangle2.centroid_def, Triangle2.vertex_zero, Triangle2.vertex_one, Triangle2.vertex_two]
      module
    rw [hcomb, baryCoord_combo D.base j (by norm_num), baryCoord_combo D.base j (by norm_num),
      baryCoord_apply_vertex, baryCoord_apply_vertex, baryCoord_apply_vertex]
    fin_cases j <;> norm_num
  have hU_sub : U ⊆ D.base.domain := by
    intro p hp
    have hw : ∀ j : Fin 3, 0 < baryCoord D.base j p := by
      intro j
      rw [baryCoord_eq_simplex_coord]
      exact Set.mem_iInter.mp hp j
    have h0 : 0 < baryCoord D.base 0 p := hw 0
    have h1 : 0 < baryCoord D.base 1 p := hw 1
    have h2 : 0 < baryCoord D.base 2 p := hw 2
    have h12 : 0 < baryCoord D.base 1 p + baryCoord D.base 2 p := add_pos h1 h2
    have hsum : baryCoord D.base 0 p + baryCoord D.base 1 p + baryCoord D.base 2 p = 1 :=
      baryCoord_sum_one D.base p
    let q : Point2 :=
      (baryCoord D.base 1 p / (baryCoord D.base 1 p + baryCoord D.base 2 p)) • D.base.v₂ +
      (baryCoord D.base 2 p / (baryCoord D.base 1 p + baryCoord D.base 2 p)) • D.base.v₃
    have hq_mem : q ∈ D.base.domain := by
      refine (convex_convexHull ℝ _) (D.base.vertex_mem_domain 1) (D.base.vertex_mem_domain 2)
        (div_nonneg h1.le h12.le) (div_nonneg h2.le h12.le) ?_
      rw [← add_div, div_self h12.ne']
    have hp_eq : baryCoord D.base 0 p • D.base.v₁ +
        (baryCoord D.base 1 p + baryCoord D.base 2 p) • q = p := by
      dsimp only [q]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12.ne', mul_div_cancel₀ _ h12.ne',
        ← add_assoc]
      exact baryCoord_reconstruct D.base p
    rw [← hp_eq]
    exact (convex_convexHull ℝ _) (D.base.vertex_mem_domain 0) hq_mem h0.le h12.le
      (by linarith)
  have hvol_pos : 0 < volume D.base.domain :=
    lt_of_lt_of_le (hU_open.measure_pos volume ⟨D.base.centroid, hc_mem⟩) (measure_mono hU_sub)
  have hint_pos : 0 < ∫ _ in D.base.domain, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos hvol_pos.ne' D.isCompact_baseDomain.measure_lt_top.ne
  nlinarith

/-- Section 3: Under measure-zero overlaps, the self-similarity multiplier
$A = \sum_n \alpha_{n7} |\det(L_n)|$ satisfies $|A| < 1$, so $1 - A \neq 0$ unconditionally. -/
theorem abs_double_integral_factor_lt_one (D : TriangulationIFSData)
    (hdisj : ∀ n m : D.ι, n ≠ m → volume (D.subDomain n ∩ D.subDomain m) = 0) :
    |(∑ n : D.ι, D.alpha7 n * |(D.baseLinearMatrix n).det|)| < 1 := by
  have hcomm : (∑ n : D.ι, D.alpha7 n * |(D.baseLinearMatrix n).det|) =
      ∑ n : D.ι, |(D.baseLinearMatrix n).det| * D.alpha7 n :=
    Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [hcomm]
  exact Dynamics.abs_sum_mul_lt_one_of_abs_lt_one (fun n => abs_nonneg _)
    (D.sum_abs_det_baseLinearMatrix_eq_one hdisj) D.abs_alpha7_lt_one

/-- Section 3 (Equation (8)): Unconditional closed-form double integral formula
$M = \frac{B}{1 - A}$ for the bivariate fractal interpolation function $f^*$ over $D$. -/
theorem bfif_double_integral_formula (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (hdisj : ∀ n m : D.ι, n ≠ m → volume (D.subDomain n ∩ D.subDomain m) = 0) :
    let M : ℝ := ∫ p in D.base.domain, D.bfifExt hvalid p
    let A : ℝ := ∑ n : D.ι, D.alpha7 n * |(D.baseLinearMatrix n).det|
    let B : ℝ := ∑ n : D.ι, |(D.baseLinearMatrix n).det| *
      ∫ u in D.base.domain, D.planarPart n u
    M = B / (1 - A) := by
  have hA : |(∑ n : D.ι, D.alpha7 n * |(D.baseLinearMatrix n).det|)| < 1 :=
    D.abs_double_integral_factor_lt_one hdisj
  exact (D.bfif_double_integral_eq hvalid hdisj).2 (ne_of_lt (abs_lt.mp hA).2)

end TriangulationIFSData

/-- Section 5 (Equation (13)): Least-squares objective function
$$E(\alpha) = \sum_{l=0}^{S-1} (z_{nl} - h_n(x_{nl}, y_{nl}) - \alpha u_{nl})^2.$$ -/
@[expose] def leastSquaresObj {S : ℕ} (z h u : Fin S → ℝ) (α : ℝ) : ℝ :=
  ∑ l : Fin S, (z l - h l - α * u l) ^ 2

theorem leastSquaresObj_def {S : ℕ} (z h u : Fin S → ℝ) (α : ℝ) :
    leastSquaresObj z h u α = ∑ l : Fin S, (z l - h l - α * u l) ^ 2 := rfl

/-- Section 5 (Equation (13)): Explicit least-squares vertical scaling factor
$$\alpha_{n7}^* = \frac{\sum_{l=0}^{S-1} (z_{nl} - h_n(x_{nl}, y_{nl})) u_{nl}}
{\sum_{l=0}^{S-1} u_{nl}^2}.$$ -/
@[expose] noncomputable def leastSquaresAlpha7 {S : ℕ} (z h u : Fin S → ℝ) : ℝ :=
  (∑ l : Fin S, (z l - h l) * u l) / (∑ l : Fin S, (u l) ^ 2)

theorem leastSquaresAlpha7_def {S : ℕ} (z h u : Fin S → ℝ) :
    leastSquaresAlpha7 z h u =
      (∑ l : Fin S, (z l - h l) * u l) / (∑ l : Fin S, (u l) ^ 2) := rfl

/-- Optimality of `leastSquaresAlpha7` for `leastSquaresObj`: for every $\alpha \in \mathbb{R}$,
$E(\alpha) - E(\alpha_{n7}^*) = (\alpha - \alpha_{n7}^*)^2 \sum_{l=0}^{S-1} u_{nl}^2 \ge 0$. -/
theorem leastSquares_alpha7_minimizes {S : ℕ} (z h u : Fin S → ℝ)
    (hu : 0 < ∑ l : Fin S, (u l) ^ 2) (α : ℝ) :
    leastSquaresObj z h u (leastSquaresAlpha7 z h u) ≤ leastSquaresObj z h u α := by
  let α₀ := leastSquaresAlpha7 z h u
  have hdiff_id : leastSquaresObj z h u α - leastSquaresObj z h u α₀ =
      (α - α₀) ^ 2 * (∑ l : Fin S, (u l) ^ 2) -
        2 * (α - α₀) *
          ((∑ l : Fin S, (z l - h l) * u l) - α₀ * (∑ l : Fin S, (u l) ^ 2)) := by
    dsimp only [leastSquaresObj]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have horth : (∑ l : Fin S, (z l - h l) * u l) - α₀ * (∑ l : Fin S, (u l) ^ 2) = 0 := by
    dsimp only [α₀, leastSquaresAlpha7]
    rw [div_mul_cancel₀ _ hu.ne', sub_self]
  rw [horth, mul_zero, sub_zero] at hdiff_id
  have hnonneg : 0 ≤ (α - α₀) ^ 2 * (∑ l : Fin S, (u l) ^ 2) :=
    mul_nonneg (sq_nonneg _) hu.le
  linarith

/-- Section 5 (Equation (14)): Cauchy–Schwarz upper bound
$$|\alpha_{n7}^*| \le \frac{\left(\sum_{l=0}^{S-1} |z_{nl} - h_n(x_{nl}, y_{nl})|^2\right)^{1/2}}
{k_h}, \qquad k_h = \left(\sum_{l=0}^{S-1} |u_{nl}|^2\right)^{1/2}.$$ -/
theorem abs_leastSquares_alpha7_le {S : ℕ} (z h u : Fin S → ℝ)
    (hu : 0 < ∑ l : Fin S, (u l) ^ 2) :
    let kh : ℝ := Real.sqrt (∑ l : Fin S, (u l) ^ 2)
    |leastSquaresAlpha7 z h u| ≤ Real.sqrt (∑ l : Fin S, (z l - h l) ^ 2) / kh := by
  let kh : ℝ := Real.sqrt (∑ l : Fin S, (u l) ^ 2)
  have hkh_pos : 0 < kh := Real.sqrt_pos.mpr hu
  have hcs : (∑ l : Fin S, (z l - h l) * u l) ^ 2 ≤
      (∑ l : Fin S, (z l - h l) ^ 2) * (∑ l : Fin S, (u l) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => z l - h l) u
  have habs : |∑ l : Fin S, (z l - h l) * u l| ≤
      Real.sqrt (∑ l : Fin S, (z l - h l) ^ 2) * kh := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul
      (Finset.sum_nonneg fun l _ => sq_nonneg (z l - h l))]
    exact Real.sqrt_le_sqrt hcs
  dsimp only [leastSquaresAlpha7]
  rw [abs_div, abs_of_pos hu, div_le_div_iff₀ hu hkh_pos]
  have hkh_sq : kh * kh = ∑ l : Fin S, (u l) ^ 2 := Real.mul_self_sqrt hu.le
  calc |∑ l : Fin S, (z l - h l) * u l| * kh
      ≤ (Real.sqrt (∑ l : Fin S, (z l - h l) ^ 2) * kh) * kh :=
        mul_le_mul_of_nonneg_right habs hkh_pos.le
    _ = Real.sqrt (∑ l : Fin S, (z l - h l) ^ 2) * (kh * kh) := by ring
    _ = Real.sqrt (∑ l : Fin S, (z l - h l) ^ 2) * (∑ l : Fin S, (u l) ^ 2) := by rw [hkh_sq]

namespace TriangulationIFSData

theorem baseAffineMap_centroid (D : TriangulationIFSData) (n : D.ι) :
    D.baseAffineMap n D.base.centroid = (D.subTriangle n).centroid := by
  apply point2_ext
  · rw [D.xCoord_baseAffineMap]
    simp only [Triangle2.centroid_def, subTriangle_def, xCoord_def, yCoord_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 := congrArg xCoord (D.baseAffineMap_apply_vertex n 0)
    have h1 := congrArg xCoord (D.baseAffineMap_apply_vertex n 1)
    have h2 := congrArg xCoord (D.baseAffineMap_apply_vertex n 2)
    rw [D.xCoord_baseAffineMap] at h0 h1 h2
    simp only [Triangle2.vertex_def, xCoord_def, yCoord_def] at h0 h1 h2
    linarith
  · rw [D.yCoord_baseAffineMap]
    simp only [Triangle2.centroid_def, subTriangle_def, xCoord_def, yCoord_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 := congrArg yCoord (D.baseAffineMap_apply_vertex n 0)
    have h1 := congrArg yCoord (D.baseAffineMap_apply_vertex n 1)
    have h2 := congrArg yCoord (D.baseAffineMap_apply_vertex n 2)
    rw [D.yCoord_baseAffineMap] at h0 h1 h2
    simp only [Triangle2.vertex_def, xCoord_def, yCoord_def] at h0 h1 h2
    linarith

theorem baseAffineInv_centroid (D : TriangulationIFSData) (n : D.ι) :
    D.baseAffineInv n (D.subTriangle n).centroid = D.base.centroid := by
  rw [← D.baseAffineMap_centroid n, D.baseAffineInv_apply_baseAffineMap]

theorem subPlane_centroid (D : TriangulationIFSData) (n : D.ι) :
    D.subPlane n (D.subTriangle n).centroid = (D.zSub n 0 + D.zSub n 1 + D.zSub n 2) / 3 := by
  have h0 : D.subPlane n (D.subTriangle n).v₁ = D.zSub n 0 := by
    rw [subTriangle_def]
    exact D.subPlane_apply_vertex n 0
  have h1 : D.subPlane n (D.subTriangle n).v₂ = D.zSub n 1 := by
    rw [subTriangle_def]
    exact D.subPlane_apply_vertex n 1
  have h2 : D.subPlane n (D.subTriangle n).v₃ = D.zSub n 2 := by
    rw [subTriangle_def]
    exact D.subPlane_apply_vertex n 2
  have hsub_lin : ∀ u v : Point2,
      D.subPlane n u - D.subPlane n v = (D.subPlane n).linear (u - v) := by
    intro u v
    have h := (D.subPlane n).map_vadd v (u - v)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
    linarith
  have hdiff : (D.subTriangle n).centroid - (D.subTriangle n).v₃ =
      ((1 : ℝ) / 3) • ((D.subTriangle n).v₁ - (D.subTriangle n).v₃) +
        ((1 : ℝ) / 3) • ((D.subTriangle n).v₂ - (D.subTriangle n).v₃) := by
    rw [Triangle2.centroid_def]
    module
  have hlin := hsub_lin (D.subTriangle n).centroid (D.subTriangle n).v₃
  rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← hsub_lin, ← hsub_lin] at hlin
  linarith

theorem basePlane_centroid (D : TriangulationIFSData) :
    D.basePlane D.base.centroid = (D.zBase 0 + D.zBase 1 + D.zBase 2) / 3 := by
  have h0 : D.basePlane D.base.v₁ = D.zBase 0 := D.basePlane_apply_vertex 0
  have h1 : D.basePlane D.base.v₂ = D.zBase 1 := D.basePlane_apply_vertex 1
  have h2 : D.basePlane D.base.v₃ = D.zBase 2 := D.basePlane_apply_vertex 2
  have hsub_lin : ∀ u v : Point2, D.basePlane u - D.basePlane v = D.basePlane.linear (u - v) := by
    intro u v
    have h := D.basePlane.map_vadd v (u - v)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
    linarith
  have hdiff : D.base.centroid - D.base.v₃ =
      ((1 : ℝ) / 3) • (D.base.v₁ - D.base.v₃) +
        ((1 : ℝ) / 3) • (D.base.v₂ - D.base.v₃) := by
    rw [Triangle2.centroid_def]
    module
  have hlin := hsub_lin D.base.centroid D.base.v₃
  rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← hsub_lin, ← hsub_lin] at hlin
  linarith

/-- Section 5 (Equation (15)): Centroid scaling factor formula
$$\alpha_{n7} = \frac{Z_G - \frac{1}{3}(z_{n1} + z_{n2} + z_{n3})}
{Z_H - \frac{1}{3}(z_1 + z_2 + z_3)},$$
where $Z_G = f(c_n)$ and $Z_H = f(c_0)$ are the function values at the centroids of $D_n$ and
$D$, agreeing both with the 1-point least-squares estimator at $c_n$ and with Theorem 4.1
evaluated at $c_n$. -/
theorem centroid_scaling_relation (D : TriangulationIFSData) (n : D.ι) (f : Point2 → ℝ) :
    let ZG := f (D.subTriangle n).centroid
    let ZH := f D.base.centroid
    let u₀ := (D.subPlane n - D.basePlane) (D.baseAffineInv n (D.subTriangle n).centroid)
    (u₀ ≠ 0 →
      leastSquaresAlpha7 (fun _ : Fin 1 => ZG)
        (fun _ : Fin 1 => D.subPlane n (D.subTriangle n).centroid)
        (fun _ : Fin 1 => u₀) =
        (ZG - (D.zSub n 0 + D.zSub n 1 + D.zSub n 2) / 3) / u₀) ∧
    (ZG = D.subPlane n (D.subTriangle n).centroid +
        D.alpha7 n * (ZH - D.basePlane D.base.centroid) →
      ZH - (D.zBase 0 + D.zBase 1 + D.zBase 2) / 3 ≠ 0 →
      D.alpha7 n =
        (ZG - (D.zSub n 0 + D.zSub n 1 + D.zSub n 2) / 3) /
          (ZH - (D.zBase 0 + D.zBase 1 + D.zBase 2) / 3)) := by
  dsimp only
  refine ⟨fun hu₀ => ?_, fun hrel hden => ?_⟩
  · dsimp only [leastSquaresAlpha7]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq]
    rw [mul_div_mul_right _ _ hu₀, D.subPlane_centroid n]
  · rw [D.subPlane_centroid n, D.basePlane_centroid] at hrel
    rw [eq_div_iff hden]
    linarith

/-- Section 5 (Equation (13)): Subtriangle least-squares objective
$$E(\alpha) = \sum_{l=0}^{S-1} \big(z_{nl} - h_n(p_l) -
\alpha (h_n - b)(L_n^{-1}(p_l))\big)^2$$
evaluated at subdivision points $p_l \in D_n$ with sample values $z_{nl}$. -/
noncomputable def subTriangleLeastSquaresObj (D : TriangulationIFSData) (n : D.ι)
    {S : ℕ} (pts : Fin S → Point2) (zVals : Fin S → ℝ) (α : ℝ) : ℝ :=
  leastSquaresObj zVals (fun l => D.subPlane n (pts l))
    (fun l => (D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) α

theorem subTriangleLeastSquaresObj_def (D : TriangulationIFSData) (n : D.ι)
    {S : ℕ} (pts : Fin S → Point2) (zVals : Fin S → ℝ) (α : ℝ) :
    D.subTriangleLeastSquaresObj n pts zVals α =
      ∑ l : Fin S,
        (zVals l - D.subPlane n (pts l) -
          α * (D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2 :=
  (by unfold subTriangleLeastSquaresObj; rfl : D.subTriangleLeastSquaresObj n pts zVals α = _)

/-- Section 5 (Equation (13)): Subtriangle least-squares vertical scaling factor
$$\alpha_{n7}^* = \frac{\sum_{l=0}^{S-1} (z_{nl} - h_n(p_l)) u_{nl}}{\sum_{l=0}^{S-1} u_{nl}^2},
\qquad u_{nl} = (h_n - b)(L_n^{-1}(p_l)).$$ -/
noncomputable def subTriangleLeastSquaresAlpha7 (D : TriangulationIFSData) (n : D.ι)
    {S : ℕ} (pts : Fin S → Point2) (zVals : Fin S → ℝ) : ℝ :=
  leastSquaresAlpha7 zVals (fun l => D.subPlane n (pts l))
    (fun l => (D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l)))

theorem subTriangleLeastSquaresAlpha7_def (D : TriangulationIFSData) (n : D.ι)
    {S : ℕ} (pts : Fin S → Point2) (zVals : Fin S → ℝ) :
    D.subTriangleLeastSquaresAlpha7 n pts zVals =
      (∑ l : Fin S,
        (zVals l - D.subPlane n (pts l)) *
          (D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) /
      (∑ l : Fin S,
        ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2) :=
  (by unfold subTriangleLeastSquaresAlpha7; rfl :
    D.subTriangleLeastSquaresAlpha7 n pts zVals = _)

/-- Section 5 (Equation (13)): `subTriangleLeastSquaresAlpha7` minimizes
`subTriangleLeastSquaresObj` over all $\alpha \in \mathbb{R}$, and hence is a feasible minimizer
on $[-0.9, 0.9]$ whenever it lies in $[-0.9, 0.9]$. -/
theorem subTriangle_leastSquares_alpha7_minimizes (D : TriangulationIFSData) (n : D.ι)
    {S : ℕ} (pts : Fin S → Point2) (zVals : Fin S → ℝ)
    (hu : 0 < ∑ l : Fin S,
      ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2) :
    (∀ α : ℝ,
      D.subTriangleLeastSquaresObj n pts zVals (D.subTriangleLeastSquaresAlpha7 n pts zVals) ≤
        D.subTriangleLeastSquaresObj n pts zVals α) ∧
    (D.subTriangleLeastSquaresAlpha7 n pts zVals ∈ Set.Icc (-9 / 10 : ℝ) (9 / 10) →
      ∃ α₀ ∈ Set.Icc (-9 / 10 : ℝ) (9 / 10),
        α₀ = D.subTriangleLeastSquaresAlpha7 n pts zVals ∧
        ∀ α ∈ Set.Icc (-9 / 10 : ℝ) (9 / 10),
          D.subTriangleLeastSquaresObj n pts zVals α₀ ≤
            D.subTriangleLeastSquaresObj n pts zVals α) := by
  have hmin : ∀ α : ℝ,
      D.subTriangleLeastSquaresObj n pts zVals (D.subTriangleLeastSquaresAlpha7 n pts zVals) ≤
        D.subTriangleLeastSquaresObj n pts zVals α := fun α =>
    leastSquares_alpha7_minimizes zVals (fun l => D.subPlane n (pts l))
      (fun l => (D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) hu α
  exact ⟨hmin, fun hmem => ⟨D.subTriangleLeastSquaresAlpha7 n pts zVals, hmem, rfl,
    fun α _ => hmin α⟩⟩

/-- Section 5 (Equation (14)): Cauchy–Schwarz upper bound on `subTriangleLeastSquaresAlpha7`. -/
theorem subTriangle_abs_leastSquares_alpha7_le (D : TriangulationIFSData) (n : D.ι)
    {S : ℕ} (pts : Fin S → Point2) (zVals : Fin S → ℝ)
    (hu : 0 < ∑ l : Fin S,
      ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2) :
    let kh : ℝ := Real.sqrt
      (∑ l : Fin S, ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2)
    |D.subTriangleLeastSquaresAlpha7 n pts zVals| ≤
      Real.sqrt (∑ l : Fin S, (zVals l - D.subPlane n (pts l)) ^ 2) / kh :=
  abs_leastSquares_alpha7_le zVals (fun l => D.subPlane n (pts l))
    (fun l => (D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) hu

/-- Section 5 (Equation (15)): Direct evaluation of the fixed-point BFIF $f^*$ at the centroids
$c_n$ of $D_n$ and $c_0$ of $D$ yields the unconditional identity
$f^*(c_n) - \frac{1}{3}(z_{n1}+z_{n2}+z_{n3}) =
  \alpha_{n7}(f^*(c_0) - \frac{1}{3}(z_1+z_2+z_3))$,
and hence Equation (15) whenever the denominator is nonzero. -/
theorem bfif_centroid_scaling_relation (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (n : D.ι) :
    let fStar := D.bfifExt hvalid
    let cn := (D.subTriangle n).centroid
    let c0 := D.base.centroid
    (fStar cn - (D.zSub n 0 + D.zSub n 1 + D.zSub n 2) / 3 =
      D.alpha7 n * (fStar c0 - (D.zBase 0 + D.zBase 1 + D.zBase 2) / 3)) ∧
    (fStar c0 ≠ (D.zBase 0 + D.zBase 1 + D.zBase 2) / 3 →
      D.alpha7 n =
        (fStar cn - (D.zSub n 0 + D.zSub n 1 + D.zSub n 2) / 3) /
          (fStar c0 - (D.zBase 0 + D.zBase 1 + D.zBase 2) / 3)) := by
  dsimp only
  have hcn_sub : (D.subTriangle n).centroid ∈ D.subDomain n :=
    (D.subTriangle_domain_eq n) ▸ (D.subTriangle n).centroid_mem_domain
  have hcn_dom : (D.subTriangle n).centroid ∈ D.base.domain :=
    D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hcn_sub⟩
  have hc0_dom : D.base.centroid ∈ D.base.domain := D.base.centroid_mem_domain
  have hrel := D.bfif_subPlane_relation hvalid n hcn_sub
  rw [← D.bfifExt_eq_of_mem hvalid hcn_dom, D.subPlane_centroid n] at hrel
  have hinv : (D.rbFixedPoint hvalid).toContinuousMap
      ⟨D.baseAffineInv n (D.subTriangle n).centroid,
        D.baseAffineInv_mapsTo_baseDomain n hcn_sub⟩ =
      D.bfifExt hvalid D.base.centroid := by
    rw [D.bfifExt_eq_of_mem hvalid hc0_dom]
    congr 1
    exact Subtype.ext (D.baseAffineInv_centroid n)
  rw [hinv, D.baseAffineInv_centroid n, D.basePlane_centroid] at hrel
  have hid : D.bfifExt hvalid (D.subTriangle n).centroid -
      (D.zSub n 0 + D.zSub n 1 + D.zSub n 2) / 3 =
      D.alpha7 n *
        (D.bfifExt hvalid D.base.centroid - (D.zBase 0 + D.zBase 1 + D.zBase 2) / 3) := by
    linarith
  refine ⟨hid, fun hne => ?_⟩
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linarith

theorem abs_subPlane_le (D : TriangulationIFSData) (n : D.ι) {p : Point2} (hp : p ∈ D.subDomain n) :
    |D.subPlane n p| ≤ Finset.univ.sup' Finset.univ_nonempty
      fun q : D.ι × Fin 3 => |D.zSub q.1 q.2| := by
  classical
  let Zmax := Finset.univ.sup' Finset.univ_nonempty fun q : D.ι × Fin 3 => |D.zSub q.1 q.2|
  have hsubT : p ∈ (D.subTriangle n).domain := (D.subTriangle_domain_eq n).symm ▸ hp
  have hb0 := baryCoord_nonneg_of_mem_domain (D.subTriangle n) hsubT 0
  have hb1 := baryCoord_nonneg_of_mem_domain (D.subTriangle n) hsubT 1
  have hb2 := baryCoord_nonneg_of_mem_domain (D.subTriangle n) hsubT 2
  have hsum := baryCoord_sum_one (D.subTriangle n) p
  have hz : ∀ j : Fin 3, |D.zSub n j| ≤ Zmax := fun j =>
    Finset.le_sup' (fun q : D.ι × Fin 3 => |D.zSub q.1 q.2|) (Finset.mem_univ (n, j))
  rw [D.subPlane_eq_bary_sum n p]
  calc |baryCoord (D.subTriangle n) 0 p * D.zSub n 0 +
          baryCoord (D.subTriangle n) 1 p * D.zSub n 1 +
          baryCoord (D.subTriangle n) 2 p * D.zSub n 2|
      ≤ |baryCoord (D.subTriangle n) 0 p * D.zSub n 0| +
        |baryCoord (D.subTriangle n) 1 p * D.zSub n 1| +
        |baryCoord (D.subTriangle n) 2 p * D.zSub n 2| :=
        le_trans (abs_add_le _ _) (by gcongr; exact abs_add_le _ _)
    _ = baryCoord (D.subTriangle n) 0 p * |D.zSub n 0| +
        baryCoord (D.subTriangle n) 1 p * |D.zSub n 1| +
        baryCoord (D.subTriangle n) 2 p * |D.zSub n 2| := by
        simp [abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1, abs_of_nonneg hb2]
    _ ≤ baryCoord (D.subTriangle n) 0 p * Zmax +
        baryCoord (D.subTriangle n) 1 p * Zmax +
        baryCoord (D.subTriangle n) 2 p * Zmax := by
        gcongr
        · exact hz 0
        · exact hz 1
        · exact hz 2
    _ = Zmax := by linear_combination Zmax * hsum

theorem abs_basePlane_le (D : TriangulationIFSData) {p : Point2} (hp : p ∈ D.base.domain) :
    |D.basePlane p| ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 => |D.zBase j| := by
  let Zmax := Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 => |D.zBase j|
  have hb0 := baryCoord_nonneg_of_mem_domain D.base hp 0
  have hb1 := baryCoord_nonneg_of_mem_domain D.base hp 1
  have hb2 := baryCoord_nonneg_of_mem_domain D.base hp 2
  have hsum := baryCoord_sum_one D.base p
  have hz : ∀ j : Fin 3, |D.zBase j| ≤ Zmax := fun j =>
    Finset.le_sup' (fun k : Fin 3 => |D.zBase k|) (Finset.mem_univ j)
  rw [D.basePlane_eq_bary_sum p]
  calc |baryCoord D.base 0 p * D.zBase 0 +
          baryCoord D.base 1 p * D.zBase 1 +
          baryCoord D.base 2 p * D.zBase 2|
      ≤ |baryCoord D.base 0 p * D.zBase 0| +
        |baryCoord D.base 1 p * D.zBase 1| +
        |baryCoord D.base 2 p * D.zBase 2| :=
        le_trans (abs_add_le _ _) (by gcongr; exact abs_add_le _ _)
    _ = baryCoord D.base 0 p * |D.zBase 0| +
        baryCoord D.base 1 p * |D.zBase 1| +
        baryCoord D.base 2 p * |D.zBase 2| := by
        simp [abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1, abs_of_nonneg hb2]
    _ ≤ baryCoord D.base 0 p * Zmax +
        baryCoord D.base 1 p * Zmax +
        baryCoord D.base 2 p * Zmax := by
        gcongr
        · exact hz 0
        · exact hz 1
        · exact hz 2
    _ = Zmax := by linear_combination Zmax * hsum

/-- Unconditional barycentric plane approximation error bound ($k' = 1$):
$$|f(p) - h_n(p)| \le w_f(\delta) \qquad (p \in D_n).$$ -/
theorem subPlane_approx_error_bary_le (D : TriangulationIFSData) (f : C(D.base.domain, ℝ))
    (hf_data : ∀ (n : D.ι) (j : Fin 3),
      f ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ = D.zSub n j)
    {δ : ℝ} (hmesh : ∀ (n : D.ι) (p q : D.subDomain n), dist p.1 q.1 ≤ δ)
    (n : D.ι) {p : Point2} (hp : p ∈ D.subDomain n) :
    |f ⟨p, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩ - D.subPlane n p| ≤
      f.modulusOfContinuity δ := by
  have hpD : p ∈ D.base.domain := D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩
  have hsubT : p ∈ (D.subTriangle n).domain := (D.subTriangle_domain_eq n).symm ▸ hp
  have hb0 := baryCoord_nonneg_of_mem_domain (D.subTriangle n) hsubT 0
  have hb1 := baryCoord_nonneg_of_mem_domain (D.subTriangle n) hsubT 1
  have hb2 := baryCoord_nonneg_of_mem_domain (D.subTriangle n) hsubT 2
  have hsum := baryCoord_sum_one (D.subTriangle n) p
  rw [D.subPlane_eq_bary_sum n p, ← hf_data n 0, ← hf_data n 1, ← hf_data n 2]
  have hdecomp : f ⟨p, hpD⟩ -
      (baryCoord (D.subTriangle n) 0 p * f ⟨D.subVerts n 0, D.subVerts_mem_domain n 0⟩ +
        baryCoord (D.subTriangle n) 1 p * f ⟨D.subVerts n 1, D.subVerts_mem_domain n 1⟩ +
        baryCoord (D.subTriangle n) 2 p * f ⟨D.subVerts n 2, D.subVerts_mem_domain n 2⟩) =
      baryCoord (D.subTriangle n) 0 p *
          (f ⟨p, hpD⟩ - f ⟨D.subVerts n 0, D.subVerts_mem_domain n 0⟩) +
        baryCoord (D.subTriangle n) 1 p *
          (f ⟨p, hpD⟩ - f ⟨D.subVerts n 1, D.subVerts_mem_domain n 1⟩) +
        baryCoord (D.subTriangle n) 2 p *
          (f ⟨p, hpD⟩ - f ⟨D.subVerts n 2, D.subVerts_mem_domain n 2⟩) := by
    calc f ⟨p, hpD⟩ - _
        = (baryCoord (D.subTriangle n) 0 p + baryCoord (D.subTriangle n) 1 p +
            baryCoord (D.subTriangle n) 2 p) * f ⟨p, hpD⟩ - _ := by rw [hsum, one_mul]
      _ = _ := by ring
  rw [hdecomp]
  have hδ : 0 ≤ δ := le_trans dist_nonneg (hmesh n ⟨p, hp⟩ ⟨p, hp⟩)
  have hw : ∀ j : Fin 3,
      |f ⟨p, hpD⟩ - f ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩| ≤
        f.modulusOfContinuity δ := by
    intro j
    have hvmem : D.subVerts n j ∈ D.subDomain n := subset_convexHull ℝ _ ⟨j, rfl⟩
    have hpq : dist (⟨p, hpD⟩ : D.base.domain)
        ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ ≤ δ :=
      hmesh n ⟨p, hp⟩ ⟨D.subVerts n j, hvmem⟩
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_le_modulusOfContinuity hδ hpq
  calc |baryCoord (D.subTriangle n) 0 p *
            (f ⟨p, hpD⟩ - f ⟨D.subVerts n 0, D.subVerts_mem_domain n 0⟩) +
          baryCoord (D.subTriangle n) 1 p *
            (f ⟨p, hpD⟩ - f ⟨D.subVerts n 1, D.subVerts_mem_domain n 1⟩) +
          baryCoord (D.subTriangle n) 2 p *
            (f ⟨p, hpD⟩ - f ⟨D.subVerts n 2, D.subVerts_mem_domain n 2⟩)|
      ≤ |baryCoord (D.subTriangle n) 0 p *
            (f ⟨p, hpD⟩ - f ⟨D.subVerts n 0, D.subVerts_mem_domain n 0⟩)| +
        |baryCoord (D.subTriangle n) 1 p *
            (f ⟨p, hpD⟩ - f ⟨D.subVerts n 1, D.subVerts_mem_domain n 1⟩)| +
        |baryCoord (D.subTriangle n) 2 p *
            (f ⟨p, hpD⟩ - f ⟨D.subVerts n 2, D.subVerts_mem_domain n 2⟩)| :=
        le_trans (abs_add_le _ _) (by gcongr; exact abs_add_le _ _)
    _ = baryCoord (D.subTriangle n) 0 p *
          |f ⟨p, hpD⟩ - f ⟨D.subVerts n 0, D.subVerts_mem_domain n 0⟩| +
        baryCoord (D.subTriangle n) 1 p *
          |f ⟨p, hpD⟩ - f ⟨D.subVerts n 1, D.subVerts_mem_domain n 1⟩| +
        baryCoord (D.subTriangle n) 2 p *
          |f ⟨p, hpD⟩ - f ⟨D.subVerts n 2, D.subVerts_mem_domain n 2⟩| := by
        simp [abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1, abs_of_nonneg hb2]
    _ ≤ baryCoord (D.subTriangle n) 0 p * f.modulusOfContinuity δ +
        baryCoord (D.subTriangle n) 1 p * f.modulusOfContinuity δ +
        baryCoord (D.subTriangle n) 2 p * f.modulusOfContinuity δ := by
        gcongr
        · exact hw 0
        · exact hw 1
        · exact hw 2
    _ = (baryCoord (D.subTriangle n) 0 p + baryCoord (D.subTriangle n) 1 p +
          baryCoord (D.subTriangle n) 2 p) * f.modulusOfContinuity δ := by ring
    _ = f.modulusOfContinuity δ := by rw [hsum, one_mul]

/-- Repaired determinantal plane approximation error bound (Section 6, Equation (16),
lines 471 & 479, restoring the omitted denominator $\min_n |\Delta_n|$; see `README.md`):
$$|f(p) - h_n(p)| \le w_f(\delta) \cdot
\frac{12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}|}{\min_n |\Delta_n|}.$$ -/
theorem subPlane_approx_error_det_le (D : TriangulationIFSData) (f : C(D.base.domain, ℝ))
    (hf_data : ∀ (n : D.ι) (j : Fin 3),
      f ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ = D.zSub n j)
    {δ : ℝ} (hmesh : ∀ (n : D.ι) (p q : D.subDomain n), dist p.1 q.1 ≤ δ)
    (n : D.ι) {p : Point2} (hp : p ∈ D.subDomain n) :
    let Mx := Finset.univ.sup' Finset.univ_nonempty
      fun q : D.ι × Fin 3 => |xCoord (D.subVerts q.1 q.2)|
    let My := Finset.univ.sup' Finset.univ_nonempty
      fun q : D.ι × Fin 3 => |yCoord (D.subVerts q.1 q.2)|
    let Δmin := Finset.univ.inf' Finset.univ_nonempty
      fun m : D.ι => |twiceSignedArea (D.subVerts m 0) (D.subVerts m 1) (D.subVerts m 2)|
    |f ⟨p, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩ - D.subPlane n p| ≤
      f.modulusOfContinuity δ * (12 * Mx * My / Δmin) := by
  classical
  let Mx := Finset.univ.sup' Finset.univ_nonempty
    fun q : D.ι × Fin 3 => |xCoord (D.subVerts q.1 q.2)|
  let My := Finset.univ.sup' Finset.univ_nonempty
    fun q : D.ι × Fin 3 => |yCoord (D.subVerts q.1 q.2)|
  let Δmin := Finset.univ.inf' Finset.univ_nonempty
    fun m : D.ι => |twiceSignedArea (D.subVerts m 0) (D.subVerts m 1) (D.subVerts m 2)|
  have hpD : p ∈ D.base.domain := D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩
  have hΔ_pos : 0 < Δmin := by
    rw [Finset.lt_inf'_iff]
    exact fun m _ => abs_pos.mpr (D.subVerts_nondeg m)
  have hΔ_le : Δmin ≤
      |twiceSignedArea (D.subVerts n 0) (D.subVerts n 1) (D.subVerts n 2)| :=
    Finset.inf'_le _ (Finset.mem_univ n)
  have hx_bound : ∀ (m : D.ι) (j : Fin 3), |xCoord (D.subVerts m j)| ≤ Mx := fun m j =>
    Finset.le_sup' (fun q : D.ι × Fin 3 => |xCoord (D.subVerts q.1 q.2)|)
      (Finset.mem_univ (m, j))
  have hy_bound : ∀ (m : D.ι) (j : Fin 3), |yCoord (D.subVerts m j)| ≤ My := fun m j =>
    Finset.le_sup' (fun q : D.ι × Fin 3 => |yCoord (D.subVerts q.1 q.2)|)
      (Finset.mem_univ (m, j))
  have hMx_nonneg : 0 ≤ Mx := le_trans (abs_nonneg _) (hx_bound n 0)
  have hMy_nonneg : 0 ≤ My := le_trans (abs_nonneg _) (hy_bound n 0)
  have hw_nonneg : 0 ≤ f.modulusOfContinuity δ := f.modulusOfContinuity_nonneg δ
  have h1_le : (1 : ℝ) ≤ 12 * Mx * My / Δmin := by
    rw [le_div_iff₀ hΔ_pos, one_mul]
    have hΔ_exp : |twiceSignedArea (D.subVerts n 0) (D.subVerts n 1) (D.subVerts n 2)| ≤
        12 * Mx * My := by
      dsimp [twiceSignedArea_def]
      have h_a : |xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)| ≤ 2 * Mx := by
        calc |xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)|
            ≤ |xCoord (D.subVerts n 0)| + |xCoord (D.subVerts n 1)| := abs_sub _ _
          _ ≤ Mx + Mx := add_le_add (hx_bound n 0) (hx_bound n 1)
          _ = 2 * Mx := by ring
      have h_b : |yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)| ≤ 2 * My := by
        calc |yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)|
            ≤ |yCoord (D.subVerts n 0)| + |yCoord (D.subVerts n 2)| := abs_sub _ _
          _ ≤ My + My := add_le_add (hy_bound n 0) (hy_bound n 2)
          _ = 2 * My := by ring
      have h_c : |xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)| ≤ 2 * Mx := by
        calc |xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)|
            ≤ |xCoord (D.subVerts n 0)| + |xCoord (D.subVerts n 2)| := abs_sub _ _
          _ ≤ Mx + Mx := add_le_add (hx_bound n 0) (hx_bound n 2)
          _ = 2 * Mx := by ring
      have h_d : |yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1)| ≤ 2 * My := by
        calc |yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1)|
            ≤ |yCoord (D.subVerts n 0)| + |yCoord (D.subVerts n 1)| := abs_sub _ _
          _ ≤ My + My := add_le_add (hy_bound n 0) (hy_bound n 1)
          _ = 2 * My := by ring
      calc |(xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)) *
              (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)) -
            (xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)) *
              (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1))|
          ≤ |(xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)) *
              (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2))| +
            |(xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)) *
              (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1))| := abs_sub _ _
        _ = |xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)| *
              |yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)| +
            |xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)| *
              |yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1)| := by simp [abs_mul]
        _ ≤ (2 * Mx) * (2 * My) + (2 * Mx) * (2 * My) := by gcongr
        _ = 8 * Mx * My := by ring
        _ ≤ 12 * Mx * My := by
            have : 0 ≤ Mx * My := mul_nonneg hMx_nonneg hMy_nonneg
            linarith
    exact hΔ_le.trans hΔ_exp
  calc |f ⟨p, hpD⟩ - D.subPlane n p|
      ≤ f.modulusOfContinuity δ :=
        D.subPlane_approx_error_bary_le f hf_data hmesh n hp
    _ = f.modulusOfContinuity δ * 1 := (mul_one _).symm
    _ ≤ f.modulusOfContinuity δ * (12 * Mx * My / Δmin) :=
        mul_le_mul_of_nonneg_left h1_le hw_nonneg

/-- Lemma 6.1: If $f \in C(D, \mathbb{R})$ provides the interpolation data and $g = f^*$ is the
corresponding bivariate fractal interpolation function, then
$$\|f - g\|_\infty \le w_f(\delta) k' + \frac{H_b |\alpha_{n7}|_\infty}{1 - |\alpha_{n7}|_\infty}$$
for any plane-approximation constant $k'$ (in particular $k' = 1$ or the repaired determinantal
constant $k' = 12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}| / \min_n |\Delta_n|$). -/
theorem bfif_sup_error_le (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : C(D.base.domain, ℝ)) {δ k' : ℝ}
    (hplane_err : ∀ (n : D.ι) {p : Point2} (hp : p ∈ D.subDomain n),
      |f ⟨p, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩ - D.subPlane n p| ≤
        f.modulusOfContinuity δ * k') :
    let g := (D.rbFixedPoint hvalid).toContinuousMap
    let α_inf := Finset.univ.sup' Finset.univ_nonempty fun n : D.ι => |D.alpha7 n|
    let Hb := sSup {r : ℝ | ∃ (n : D.ι) (p : D.base.domain),
      p.1 ∈ D.subDomain n ∧ r = |D.subPlane n p.1 - D.basePlane p.1|}
    dist f g ≤ f.modulusOfContinuity δ * k' + Hb * α_inf / (1 - α_inf) := by
  classical
  let g := (D.rbFixedPoint hvalid).toContinuousMap
  let α_inf := Finset.univ.sup' Finset.univ_nonempty fun n : D.ι => |D.alpha7 n|
  let SHb : Set ℝ := {r : ℝ | ∃ (n : D.ι) (p : D.base.domain),
    p.1 ∈ D.subDomain n ∧ r = |D.subPlane n p.1 - D.basePlane p.1|}
  let SMgh : Set ℝ := {r : ℝ | ∃ (n : D.ι) (p : D.base.domain),
    p.1 ∈ D.subDomain n ∧ r = |g p - D.subPlane n p.1|}
  let Hb := sSup SHb
  let Mgh := sSup SMgh
  have hα_lt : α_inf < 1 := by
    rw [Finset.sup'_lt_iff]
    exact fun n _ => D.abs_alpha7_lt_one n
  have hα_nonneg : 0 ≤ α_inf := by
    obtain ⟨n₀⟩ := D.nonempty
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun n => |D.alpha7 n|) (Finset.mem_univ n₀))
  have h1α_pos : 0 < 1 - α_inf := sub_pos.mpr hα_lt
  obtain ⟨n₀⟩ := D.nonempty
  let p₀ : D.base.domain := ⟨D.subVerts n₀ 0, D.subVerts_mem_domain n₀ 0⟩
  have hp₀_mem : p₀.1 ∈ D.subDomain n₀ := subset_convexHull ℝ _ ⟨0, rfl⟩
  have hSHb_ne : SHb.Nonempty := ⟨_, n₀, p₀, hp₀_mem, rfl⟩
  have hSMgh_ne : SMgh.Nonempty := ⟨_, n₀, p₀, hp₀_mem, rfl⟩
  let ZsubMax := Finset.univ.sup' Finset.univ_nonempty fun q : D.ι × Fin 3 => |D.zSub q.1 q.2|
  let ZbaseMax := Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 => |D.zBase j|
  have hSHb_bdd : BddAbove SHb := by
    refine ⟨ZsubMax + ZbaseMax, ?_⟩
    rintro r ⟨n, p, hp, rfl⟩
    calc |D.subPlane n p.1 - D.basePlane p.1|
        ≤ |D.subPlane n p.1| + |D.basePlane p.1| := abs_sub _ _
      _ ≤ ZsubMax + ZbaseMax := add_le_add (D.abs_subPlane_le n hp) (D.abs_basePlane_le p.2)
  have hSMgh_bdd : BddAbove SMgh := by
    refine ⟨‖g‖ + ZsubMax, ?_⟩
    rintro r ⟨n, p, hp, rfl⟩
    calc |g p - D.subPlane n p.1|
        ≤ |g p| + |D.subPlane n p.1| := abs_sub _ _
      _ = ‖g p‖ + |D.subPlane n p.1| := by simp [Real.norm_eq_abs]
      _ ≤ ‖g‖ + ZsubMax := add_le_add (ContinuousMap.norm_coe_le_norm g p) (D.abs_subPlane_le n hp)
  have hgh_step : ∀ (n : D.ι) (p : D.base.domain), p.1 ∈ D.subDomain n →
      |g p - D.subPlane n p.1| ≤ α_inf * (Mgh + Hb) := by
    intro n p hp
    have hrel := D.bfif_subPlane_relation hvalid n hp
    let u : D.base.domain := ⟨D.baseAffineInv n p.1, D.baseAffineInv_mapsTo_baseDomain n hp⟩
    have hu_cov : u.1 ∈ ⋃ m, D.subDomain m := D.cover_domain ▸ u.2
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu_cov
    have hsub : g p - D.subPlane n p.1 =
        D.alpha7 n * ((g u - D.subPlane m u.1) + (D.subPlane m u.1 - D.basePlane u.1)) := by
      calc g p - D.subPlane n p.1
          = (D.subPlane n p.1 + D.alpha7 n * (g u - D.basePlane u.1)) - D.subPlane n p.1 := by
              rw [hrel]
        _ = _ := by ring
    rw [hsub, abs_mul]
    have h1 : |D.alpha7 n| ≤ α_inf :=
      Finset.le_sup' (fun k => |D.alpha7 k|) (Finset.mem_univ n)
    have h2 : |(g u - D.subPlane m u.1) + (D.subPlane m u.1 - D.basePlane u.1)| ≤ Mgh + Hb := by
      calc |(g u - D.subPlane m u.1) + (D.subPlane m u.1 - D.basePlane u.1)|
          ≤ |g u - D.subPlane m u.1| + |D.subPlane m u.1 - D.basePlane u.1| := abs_add_le _ _
        _ ≤ Mgh + Hb := add_le_add
            (le_csSup hSMgh_bdd ⟨m, u, hm, rfl⟩)
            (le_csSup hSHb_bdd ⟨m, u, hm, rfl⟩)
    exact mul_le_mul h1 h2 (abs_nonneg _) hα_nonneg
  have hMgh_le : Mgh ≤ α_inf * (Mgh + Hb) := by
    refine csSup_le hSMgh_ne ?_
    rintro r ⟨n, p, hp, rfl⟩
    exact hgh_step n p hp
  have hMgh_bound : Mgh ≤ Hb * α_inf / (1 - α_inf) := by
    rw [le_div_iff₀ h1α_pos]
    nlinarith
  have hHb_nonneg : 0 ≤ Hb := le_trans (abs_nonneg _) (le_csSup hSHb_bdd ⟨n₀, p₀, hp₀_mem, rfl⟩)
  have hwk_nonneg : 0 ≤ f.modulusOfContinuity δ * k' :=
    le_trans (abs_nonneg _) (hplane_err n₀ hp₀_mem)
  have hterm2_nonneg : 0 ≤ Hb * α_inf / (1 - α_inf) :=
    div_nonneg (mul_nonneg hHb_nonneg hα_nonneg) h1α_pos.le
  refine (ContinuousMap.dist_le (add_nonneg hwk_nonneg hterm2_nonneg)).mpr fun p => ?_
  have hp : p.1 ∈ ⋃ n, D.subDomain n := D.cover_domain ▸ p.2
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
  rw [Real.dist_eq]
  have h1 := hplane_err n hn
  have h2 : |D.subPlane n p.1 - g p| ≤ Hb * α_inf / (1 - α_inf) := by
    rw [abs_sub_comm]
    exact (le_csSup hSMgh_bdd ⟨n, p, hn, rfl⟩).trans hMgh_bound
  calc |f p - g p|
      = |(f p - D.subPlane n p.1) + (D.subPlane n p.1 - g p)| := by ring_nf
    _ ≤ |f p - D.subPlane n p.1| + |D.subPlane n p.1 - g p| := abs_add_le _ _
    _ ≤ f.modulusOfContinuity δ * k' + Hb * α_inf / (1 - α_inf) := add_le_add h1 h2

/-- Unconditional barycentric Lemma 6.1 bound ($k' = 1$): if $f \in C(D, \mathbb{R})$
interpolates the subtriangle vertex data $z_{nj}$ on a mesh of diameter $\le \delta$, then
$$\|f - g\|_\infty \le w_f(\delta) \cdot 1 +
  \frac{H_b |\alpha_{n7}|_\infty}{1 - |\alpha_{n7}|_\infty}.$$ -/
theorem bfif_sup_error_bary_le (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : C(D.base.domain, ℝ)) {δ : ℝ}
    (hf_data : ∀ (n : D.ι) (j : Fin 3),
      f ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ = D.zSub n j)
    (hmesh : ∀ (n : D.ι) (p q : D.subDomain n), dist p.1 q.1 ≤ δ) :
    let g := (D.rbFixedPoint hvalid).toContinuousMap
    let α_inf := Finset.univ.sup' Finset.univ_nonempty fun n : D.ι => |D.alpha7 n|
    let Hb := sSup {r : ℝ | ∃ (n : D.ι) (p : D.base.domain),
      p.1 ∈ D.subDomain n ∧ r = |D.subPlane n p.1 - D.basePlane p.1|}
    dist f g ≤ f.modulusOfContinuity δ * 1 + Hb * α_inf / (1 - α_inf) :=
  D.bfif_sup_error_le hvalid f fun n _ hp => by
    rw [mul_one]
    exact D.subPlane_approx_error_bary_le f hf_data hmesh n hp

/-- Unconditional repaired determinantal Lemma 6.1 bound: if $f \in C(D, \mathbb{R})$ interpolates
the subtriangle vertex data $z_{nj}$ on a mesh of diameter $\le \delta$, then
$$\|f - g\|_\infty \le w_f(\delta) \cdot
\frac{12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}|}{\min_n |\Delta_n|} +
\frac{H_b |\alpha_{n7}|_\infty}{1 - |\alpha_{n7}|_\infty}.$$ -/
theorem bfif_sup_error_det_le (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : C(D.base.domain, ℝ)) {δ : ℝ}
    (hf_data : ∀ (n : D.ι) (j : Fin 3),
      f ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ = D.zSub n j)
    (hmesh : ∀ (n : D.ι) (p q : D.subDomain n), dist p.1 q.1 ≤ δ) :
    let g := (D.rbFixedPoint hvalid).toContinuousMap
    let α_inf := Finset.univ.sup' Finset.univ_nonempty fun n : D.ι => |D.alpha7 n|
    let Hb := sSup {r : ℝ | ∃ (n : D.ι) (p : D.base.domain),
      p.1 ∈ D.subDomain n ∧ r = |D.subPlane n p.1 - D.basePlane p.1|}
    let Mx := Finset.univ.sup' Finset.univ_nonempty
      fun q : D.ι × Fin 3 => |xCoord (D.subVerts q.1 q.2)|
    let My := Finset.univ.sup' Finset.univ_nonempty
      fun q : D.ι × Fin 3 => |yCoord (D.subVerts q.1 q.2)|
    let Δmin := Finset.univ.inf' Finset.univ_nonempty
      fun m : D.ι => |twiceSignedArea (D.subVerts m 0) (D.subVerts m 1) (D.subVerts m 2)|
    dist f g ≤ f.modulusOfContinuity δ * (12 * Mx * My / Δmin) + Hb * α_inf / (1 - α_inf) :=
  D.bfif_sup_error_le hvalid f fun n _ hp =>
    D.subPlane_approx_error_det_le f hf_data hmesh n hp

/-- Section 6 (Theorem 6.1 scaling estimate): For $S \ge 1$ subdivision points $p_l \in D_n$ with
$z_{nl} = f(p_l)$ and $|f(p) - h_n(p)| \le w_f(\delta) k'$ on $D_n$, the least-squares scaling
factor $\alpha_{n7}^*$ satisfies both the sharp bound
$|\alpha_{n7}^*| \le w_f(\delta) (\sqrt{S}\, k' / k_h)$ and the coarser bound
$|\alpha_{n7}^*| \le w_f(\delta) (S k' / k_h)$. -/
theorem subTriangle_leastSquares_alpha7_modulus_le (D : TriangulationIFSData) (n : D.ι)
    (f : C(D.base.domain, ℝ)) {S : ℕ} (hS : 1 ≤ S)
    (pts : Fin S → Point2) (hpts : ∀ l : Fin S, pts l ∈ D.subDomain n)
    (zVals : Fin S → ℝ)
    (hz : ∀ l : Fin S,
      zVals l = f ⟨pts l, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hpts l⟩⟩)
    {δ k' : ℝ}
    (hplane_err : ∀ {p : Point2} (hp : p ∈ D.subDomain n),
      |f ⟨p, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩ - D.subPlane n p| ≤
        f.modulusOfContinuity δ * k')
    (hu : 0 < ∑ l : Fin S,
      ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2) :
    let kh : ℝ := Real.sqrt
      (∑ l : Fin S, ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2)
    |D.subTriangleLeastSquaresAlpha7 n pts zVals| ≤
      f.modulusOfContinuity δ * (Real.sqrt (S : ℝ) * k' / kh) ∧
    |D.subTriangleLeastSquaresAlpha7 n pts zVals| ≤
      f.modulusOfContinuity δ * ((S : ℝ) * k' / kh) := by
  let kh : ℝ := Real.sqrt
    (∑ l : Fin S, ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2)
  have hkh_pos : 0 < kh := Real.sqrt_pos.mpr hu
  have hM_nonneg : 0 ≤ f.modulusOfContinuity δ * k' := by
    let l₀ : Fin S := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hS⟩
    exact le_trans (abs_nonneg _) (hplane_err (hpts l₀))
  have hsum_sq : ∑ l : Fin S, (zVals l - D.subPlane n (pts l)) ^ 2 ≤
      (S : ℝ) * (f.modulusOfContinuity δ * k') ^ 2 := by
    calc ∑ l : Fin S, (zVals l - D.subPlane n (pts l)) ^ 2
        ≤ ∑ _l : Fin S, (f.modulusOfContinuity δ * k') ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [hz l]
          have hle := hplane_err (hpts l)
          rw [← sq_abs (f ⟨pts l, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hpts l⟩⟩ -
            D.subPlane n (pts l))]
          exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _),
            abs_of_nonneg hM_nonneg]; exact hle)
      _ = (S : ℝ) * (f.modulusOfContinuity δ * k') ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt_le : Real.sqrt (∑ l : Fin S, (zVals l - D.subPlane n (pts l)) ^ 2) ≤
      Real.sqrt (S : ℝ) * (f.modulusOfContinuity δ * k') := by
    calc Real.sqrt (∑ l : Fin S, (zVals l - D.subPlane n (pts l)) ^ 2)
        ≤ Real.sqrt ((S : ℝ) * (f.modulusOfContinuity δ * k') ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt (S : ℝ) * Real.sqrt ((f.modulusOfContinuity δ * k') ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg S) _
      _ = Real.sqrt (S : ℝ) * (f.modulusOfContinuity δ * k') := by
          rw [Real.sqrt_sq hM_nonneg]
  have hsharp : |D.subTriangleLeastSquaresAlpha7 n pts zVals| ≤
      f.modulusOfContinuity δ * (Real.sqrt (S : ℝ) * k' / kh) := by
    calc |D.subTriangleLeastSquaresAlpha7 n pts zVals|
        ≤ Real.sqrt (∑ l : Fin S, (zVals l - D.subPlane n (pts l)) ^ 2) / kh :=
          D.subTriangle_abs_leastSquares_alpha7_le n pts zVals hu
      _ ≤ (Real.sqrt (S : ℝ) * (f.modulusOfContinuity δ * k')) / kh :=
          div_le_div_of_nonneg_right hsqrt_le hkh_pos.le
      _ = f.modulusOfContinuity δ * (Real.sqrt (S : ℝ) * k' / kh) := by ring
  have hS_ge : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hsqrt_le_S : Real.sqrt (S : ℝ) ≤ (S : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hcoarse : |D.subTriangleLeastSquaresAlpha7 n pts zVals| ≤
      f.modulusOfContinuity δ * ((S : ℝ) * k' / kh) := by
    calc |D.subTriangleLeastSquaresAlpha7 n pts zVals|
        ≤ f.modulusOfContinuity δ * (Real.sqrt (S : ℝ) * k' / kh) := hsharp
      _ = Real.sqrt (S : ℝ) * ((f.modulusOfContinuity δ * k') / kh) := by ring
      _ ≤ (S : ℝ) * ((f.modulusOfContinuity δ * k') / kh) :=
          mul_le_mul_of_nonneg_right hsqrt_le_S (div_nonneg hM_nonneg hkh_pos.le)
      _ = f.modulusOfContinuity δ * ((S : ℝ) * k' / kh) := by ring
  exact ⟨hsharp, hcoarse⟩

end TriangulationIFSData

/-- Uniform convergence of bivariate fractal interpolation approximations $g_m = f_m^*$ to
$f \in C(T, \mathbb{R})$ as the mesh diameter $\delta_m \to 0^+$ (Theorem 6.1, line 527). -/
theorem bfif_tendsto_uniform (T : Triangle2) (f : C(T.domain, ℝ))
    (D : ℕ → TriangulationIFSData) (hbase : ∀ m, (D m).base = T)
    (hvalid : ∀ m, (D m).ValidTriangulation)
    (hf_data : ∀ (m : ℕ) (n : (D m).ι) (j : Fin 3),
      f ⟨(D m).subVerts n j, (hbase m) ▸ (D m).subVerts_mem_domain n j⟩ = (D m).zSub n j)
    (δ : ℕ → ℝ) (hδ_pos : ∀ m, 0 < δ m)
    (hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hmesh : ∀ (m : ℕ) (n : (D m).ι) (p q : (D m).subDomain n), dist p.1 q.1 ≤ δ m)
    {kh' : ℝ} (hkh' : 0 ≤ kh')
    (halpha_le : ∀ (m : ℕ) (n : (D m).ι),
      |(D m).alpha7 n| ≤ f.modulusOfContinuity (δ m) * kh') :
    let gOnT : ℕ → C(T.domain, ℝ) := fun m =>
      { toFun := fun p => ((D m).rbFixedPoint (hvalid m)).toContinuousMap
          ⟨p.1, (hbase m).symm ▸ p.2⟩
        continuous_toFun :=
          ((D m).rbFixedPoint (hvalid m)).toContinuousMap.continuous.comp
            (continuous_subtype_val.subtype_mk _) }
    Filter.Tendsto (fun m => dist f (gOnT m)) Filter.atTop (nhds 0) := by
  classical
  let gOnT : ℕ → C(T.domain, ℝ) := fun m =>
    { toFun := fun p => ((D m).rbFixedPoint (hvalid m)).toContinuousMap
        ⟨p.1, (hbase m).symm ▸ p.2⟩
      continuous_toFun :=
        ((D m).rbFixedPoint (hvalid m)).toContinuousMap.continuous.comp
          (continuous_subtype_val.subtype_mk _) }
  have hw_tendsto : Filter.Tendsto (fun m => f.modulusOfContinuity (δ m))
      Filter.atTop (nhds 0) :=
    f.tendsto_modulusOfContinuity_nhdsWithin_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
        (Filter.Eventually.of_forall hδ_pos))
  let CHb : ℝ := f.modulusOfContinuity 1 + 2 * ‖f‖
  have hCHb_nonneg : 0 ≤ CHb :=
    add_nonneg (f.modulusOfContinuity_nonneg 1) (mul_nonneg (by norm_num) (norm_nonneg f))
  have hev_small : ∀ᶠ m in Filter.atTop, f.modulusOfContinuity (δ m) * kh' < 1 / 2 := by
    have hmul : Filter.Tendsto (fun m => f.modulusOfContinuity (δ m) * kh')
        Filter.atTop (nhds (0 * kh')) := hw_tendsto.mul_const kh'
    rw [zero_mul] at hmul
    exact hmul.eventually (gt_mem_nhds (by norm_num))
  have hev_δ : ∀ᶠ m in Filter.atTop, δ m ≤ 1 :=
    hδ_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hbound_ev : ∀ᶠ m in Filter.atTop,
      dist f (gOnT m) ≤ f.modulusOfContinuity (δ m) * (1 + 2 * CHb * kh') := by
    filter_upwards [hev_small, hev_δ] with m hm_small hm_δ
    let fm : C((D m).base.domain, ℝ) :=
      { toFun := fun p => f ⟨p.1, (hbase m) ▸ p.2⟩
        continuous_toFun := f.continuous.comp (continuous_subtype_val.subtype_mk _) }
    have hw_eq : fm.modulusOfContinuity (δ m) = f.modulusOfContinuity (δ m) := by
      rw [ContinuousMap.modulusOfContinuity_def, ContinuousMap.modulusOfContinuity_def]
      congr 1
      ext r
      constructor
      · rintro ⟨⟨p, q⟩, hpq, rfl⟩
        exact ⟨(⟨p.1, (hbase m) ▸ p.2⟩, ⟨q.1, (hbase m) ▸ q.2⟩), hpq, rfl⟩
      · rintro ⟨⟨p, q⟩, hpq, rfl⟩
        exact ⟨(⟨p.1, (hbase m).symm ▸ p.2⟩, ⟨q.1, (hbase m).symm ▸ q.2⟩), hpq, rfl⟩
    have hlem := (D m).bfif_sup_error_bary_le (hvalid m) fm (fun k j => hf_data m k j) (hmesh m)
    dsimp only at hlem
    rw [hw_eq] at hlem
    have hdist_eq : dist f (gOnT m) =
        dist fm ((D m).rbFixedPoint (hvalid m)).toContinuousMap := by
      refine le_antisymm ?_ ?_
      · refine (ContinuousMap.dist_le dist_nonneg).mpr fun p => ?_
        let p' : (D m).base.domain := ⟨p.1, (hbase m).symm ▸ p.2⟩
        change dist (fm p') (((D m).rbFixedPoint (hvalid m)).toContinuousMap p') ≤
          dist fm ((D m).rbFixedPoint (hvalid m)).toContinuousMap
        exact ContinuousMap.dist_apply_le_dist p'
      · refine (ContinuousMap.dist_le dist_nonneg).mpr fun p => ?_
        let p' : T.domain := ⟨p.1, (hbase m) ▸ p.2⟩
        change dist (f p') (gOnT m p') ≤ dist f (gOnT m)
        exact ContinuousMap.dist_apply_le_dist p'
    let α_inf := Finset.univ.sup' Finset.univ_nonempty fun n : (D m).ι => |(D m).alpha7 n|
    let Hb := sSup {r : ℝ | ∃ (n : (D m).ι) (p : (D m).base.domain),
      p.1 ∈ (D m).subDomain n ∧ r = |(D m).subPlane n p.1 - (D m).basePlane p.1|}
    have hα_bound : α_inf ≤ f.modulusOfContinuity (δ m) * kh' := by
      rw [Finset.sup'_le_iff]
      exact fun n _ => halpha_le m n
    have hα_nonneg : 0 ≤ α_inf := by
      obtain ⟨n₀⟩ := (D m).nonempty
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun n => |(D m).alpha7 n|) (Finset.mem_univ n₀))
    have h1α_ge : (1 : ℝ) / 2 ≤ 1 - α_inf := by linarith
    have h1α_pos : 0 < 1 - α_inf := by linarith
    have hHb_elem : ∀ (n : (D m).ι) (p : (D m).base.domain),
        p.1 ∈ (D m).subDomain n → |(D m).subPlane n p.1 - (D m).basePlane p.1| ≤ CHb := by
      intro n p hp
      have hfp_sub : |fm p - (D m).subPlane n p.1| ≤ f.modulusOfContinuity 1 := by
        have h := (D m).subPlane_approx_error_bary_le fm (fun k j => hf_data m k j) (hmesh m) n hp
        rw [hw_eq] at h
        exact h.trans (f.modulusOfContinuity_mono hm_δ)
      have hb_le_norm : |(D m).basePlane p.1| ≤ ‖f‖ := by
        have hb1 := (D m).abs_basePlane_le p.2
        have hz_le : Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin 3 => |(D m).zBase j|) ≤ ‖f‖ := by
          rw [Finset.sup'_le_iff]
          intro j _
          obtain ⟨k, r, hkr⟩ := (D m).exists_subVerts_eq_base_vertex j
          rw [← (D m).zSub_base_consistent k r j hkr, ← hf_data m k r]
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm f
              ⟨(D m).subVerts k r, (hbase m) ▸ (D m).subVerts_mem_domain k r⟩
        exact hb1.trans hz_le
      have hfm_le : |fm p| ≤ ‖f‖ := by
        simpa [fm, Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm f ⟨p.1, (hbase m) ▸ p.2⟩
      calc |(D m).subPlane n p.1 - (D m).basePlane p.1|
          = |((D m).subPlane n p.1 - fm p) + (fm p - (D m).basePlane p.1)| := by ring_nf
        _ ≤ |(D m).subPlane n p.1 - fm p| + |fm p - (D m).basePlane p.1| := abs_add_le _ _
        _ ≤ |(D m).subPlane n p.1 - fm p| + (|fm p| + |(D m).basePlane p.1|) := by
            gcongr; exact abs_sub _ _
        _ ≤ f.modulusOfContinuity 1 + (‖f‖ + ‖f‖) := by
            rw [abs_sub_comm]; linarith
        _ = CHb := by dsimp only [CHb]; ring
    have hHb_le : Hb ≤ CHb := by
      refine csSup_le ?_ ?_
      · obtain ⟨n₀⟩ := (D m).nonempty
        let p₀ : (D m).base.domain := ⟨(D m).subVerts n₀ 0, (D m).subVerts_mem_domain n₀ 0⟩
        exact ⟨_, n₀, p₀, subset_convexHull ℝ _ ⟨0, rfl⟩, rfl⟩
      · rintro r ⟨n, p, hp, rfl⟩
        exact hHb_elem n p hp
    have hHb_nonneg : 0 ≤ Hb := by
      obtain ⟨n₀⟩ := (D m).nonempty
      let p₀ : (D m).base.domain := ⟨(D m).subVerts n₀ 0, (D m).subVerts_mem_domain n₀ 0⟩
      refine le_trans (abs_nonneg _)
        (le_csSup ⟨CHb, by rintro r ⟨n, p, hp, rfl⟩; exact hHb_elem n p hp⟩
          ⟨n₀, p₀, subset_convexHull ℝ _ ⟨0, rfl⟩, rfl⟩)
    have hfrac : Hb * α_inf / (1 - α_inf) ≤
        CHb * (f.modulusOfContinuity (δ m) * kh') / (1 / 2) := by
      have hnum : Hb * α_inf ≤ CHb * (f.modulusOfContinuity (δ m) * kh') :=
        mul_le_mul hHb_le hα_bound hα_nonneg hCHb_nonneg
      exact div_le_div₀ (mul_nonneg hCHb_nonneg
          (mul_nonneg (f.modulusOfContinuity_nonneg (δ m)) hkh'))
        hnum (by norm_num) h1α_ge
    rw [hdist_eq]
    calc dist fm ((D m).rbFixedPoint (hvalid m)).toContinuousMap
        ≤ f.modulusOfContinuity (δ m) * 1 + Hb * α_inf / (1 - α_inf) := hlem
      _ ≤ f.modulusOfContinuity (δ m) * 1 +
            CHb * (f.modulusOfContinuity (δ m) * kh') / (1 / 2) := by linarith
      _ = f.modulusOfContinuity (δ m) * (1 + 2 * CHb * kh') := by ring
  have hupper_tendsto : Filter.Tendsto
      (fun m => f.modulusOfContinuity (δ m) * (1 + 2 * CHb * kh')) Filter.atTop (nhds 0) := by
    have h := hw_tendsto.mul_const (1 + 2 * CHb * kh')
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Filter.Eventually.of_forall fun _ => dist_nonneg) hbound_ev

/-- Theorem 6.1: If $f \in C(D, \mathbb{R})$ provides the interpolation data and $g_m = f_m^*$
are the corresponding bivariate fractal interpolation functions with scale bounds
$|\alpha_{n7}| \le w_f(\delta_m) k_h'$, then the double integral $\iint_D g_m$ converges to
$\iint_D f$ as $\delta_m \to 0^+$. -/
theorem double_integral_tendsto (T : Triangle2) (f : C(T.domain, ℝ))
    (D : ℕ → TriangulationIFSData) (hbase : ∀ m, (D m).base = T)
    (hvalid : ∀ m, (D m).ValidTriangulation)
    (hf_data : ∀ (m : ℕ) (n : (D m).ι) (j : Fin 3),
      f ⟨(D m).subVerts n j, (hbase m) ▸ (D m).subVerts_mem_domain n j⟩ = (D m).zSub n j)
    (δ : ℕ → ℝ) (hδ_pos : ∀ m, 0 < δ m)
    (hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hmesh : ∀ (m : ℕ) (n : (D m).ι) (p q : (D m).subDomain n), dist p.1 q.1 ≤ δ m)
    {kh' : ℝ} (hkh' : 0 ≤ kh')
    (halpha_le : ∀ (m : ℕ) (n : (D m).ι),
      |(D m).alpha7 n| ≤ f.modulusOfContinuity (δ m) * kh') :
    let fExt : Point2 → ℝ := fun p => by
      classical
      exact if hp : p ∈ T.domain then f ⟨p, hp⟩ else 0
    Filter.Tendsto
      (fun m => ∫ p in T.domain, (D m).bfifExt (hvalid m) p)
      Filter.atTop
      (nhds (∫ p in T.domain, fExt p)) := by
  classical
  let fExt : Point2 → ℝ := fun p => if hp : p ∈ T.domain then f ⟨p, hp⟩ else 0
  have hcompT : IsCompact T.domain :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hint_f : IntegrableOn fExt T.domain := by
    refine ContinuousOn.integrableOn_compact hcompT ?_
    rw [continuousOn_iff_continuous_domRestrict]
    convert f.continuous using 1
    ext p
    dsimp [fExt]
    split_ifs with h
    · rfl
    · exact (h p.2).elim
  let gOnT : ℕ → C(T.domain, ℝ) := fun m =>
    { toFun := fun p => ((D m).rbFixedPoint (hvalid m)).toContinuousMap
        ⟨p.1, (hbase m).symm ▸ p.2⟩
      continuous_toFun :=
        ((D m).rbFixedPoint (hvalid m)).toContinuousMap.continuous.comp
          (continuous_subtype_val.subtype_mk _) }
  have hunif := bfif_tendsto_uniform T f D hbase hvalid hf_data δ hδ_pos hδ_tendsto hmesh
    hkh' halpha_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ m,
      ‖(∫ p in T.domain, (D m).bfifExt (hvalid m) p) - (∫ p in T.domain, fExt p)‖ ≤
        dist f (gOnT m) * (volume T.domain).toReal := by
    intro m
    have hint_g : IntegrableOn ((D m).bfifExt (hvalid m)) T.domain := by
      rw [← hbase m]
      exact ((D m).continuousOn_bfifExt (hvalid m)).integrableOn_compact
        (D m).isCompact_baseDomain
    rw [← integral_sub hint_g hint_f]
    refine norm_setIntegral_le_of_norm_le_const hcompT.measure_lt_top fun p hp => ?_
    have hp_m : p ∈ (D m).base.domain := (hbase m).symm ▸ hp
    rw [(D m).bfifExt_eq_of_mem (hvalid m) hp_m]
    have hfExt_eq : fExt p = f ⟨p, hp⟩ := by
      dsimp [fExt]
      split_ifs
      rfl
    rw [hfExt_eq, Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    change dist (f ⟨p, hp⟩) (gOnT m ⟨p, hp⟩) ≤ dist f (gOnT m)
    exact ContinuousMap.dist_apply_le_dist (⟨p, hp⟩ : T.domain)
  have hmul_tendsto : Filter.Tendsto
      (fun m => dist f (gOnT m) * (volume T.domain).toReal) Filter.atTop (nhds 0) := by
    have h := hunif.mul_const (volume T.domain).toReal
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tendsto
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall hbound)

/-- Theorem 6.1 (least-squares specialization): When the vertical scaling factors $\alpha_{n7}$
are selected by the least-squares formula `subTriangleLeastSquaresAlpha7` at $S \ge 1$ subdivision
points per subtriangle with plane approximation constant $k' \ge 0$ and uniform denominator lower
bound $k_h > 0$, setting $k_h' = S k' / k_h$ yields convergence of the double integrals
$\iint_D g_m \to \iint_D f$ as $\delta_m \to 0^+$. -/
theorem double_integral_tendsto_of_leastSquares (T : Triangle2) (f : C(T.domain, ℝ))
    (D : ℕ → TriangulationIFSData) (hbase : ∀ m, (D m).base = T)
    (hvalid : ∀ m, (D m).ValidTriangulation)
    (hf_data : ∀ (m : ℕ) (n : (D m).ι) (j : Fin 3),
      f ⟨(D m).subVerts n j, (hbase m) ▸ (D m).subVerts_mem_domain n j⟩ = (D m).zSub n j)
    (δ : ℕ → ℝ) (hδ_pos : ∀ m, 0 < δ m)
    (hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hmesh : ∀ (m : ℕ) (n : (D m).ι) (p q : (D m).subDomain n), dist p.1 q.1 ≤ δ m)
    {S : ℕ} (hS : 1 ≤ S)
    (pts : ∀ m : ℕ, (D m).ι → Fin S → Point2)
    (hpts : ∀ (m : ℕ) (n : (D m).ι) (l : Fin S), pts m n l ∈ (D m).subDomain n)
    (zVals : ∀ m : ℕ, (D m).ι → Fin S → ℝ)
    (hz : ∀ (m : ℕ) (n : (D m).ι) (l : Fin S),
      zVals m n l =
        f ⟨pts m n l, (hbase m) ▸ (D m).cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hpts m n l⟩⟩)
    {k' kh : ℝ} (hk' : 0 ≤ k') (hkh : 0 < kh)
    (hplane_err : ∀ (m : ℕ) (n : (D m).ι) {p : Point2} (hp : p ∈ (D m).subDomain n),
      |f ⟨p, (hbase m) ▸ (D m).cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩ -
          (D m).subPlane n p| ≤ f.modulusOfContinuity (δ m) * k')
    (hkh_le : ∀ (m : ℕ) (n : (D m).ι),
      kh ≤ Real.sqrt (∑ l : Fin S,
        (((D m).subPlane n - (D m).basePlane) ((D m).baseAffineInv n (pts m n l))) ^ 2))
    (halpha_eq : ∀ (m : ℕ) (n : (D m).ι),
      (D m).alpha7 n = (D m).subTriangleLeastSquaresAlpha7 n (pts m n) (zVals m n)) :
    let fExt : Point2 → ℝ := fun p => by
      classical
      exact if hp : p ∈ T.domain then f ⟨p, hp⟩ else 0
    Filter.Tendsto
      (fun m => ∫ p in T.domain, (D m).bfifExt (hvalid m) p)
      Filter.atTop
      (nhds (∫ p in T.domain, fExt p)) := by
  have hkh' : 0 ≤ (S : ℝ) * k' / kh := by positivity
  refine double_integral_tendsto T f D hbase hvalid hf_data δ hδ_pos hδ_tendsto hmesh hkh' ?_
  intro m n
  let fm : C((D m).base.domain, ℝ) :=
    { toFun := fun p => f ⟨p.1, (hbase m) ▸ p.2⟩
      continuous_toFun := f.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have hw_eq : fm.modulusOfContinuity (δ m) = f.modulusOfContinuity (δ m) := by
    rw [ContinuousMap.modulusOfContinuity_def, ContinuousMap.modulusOfContinuity_def]
    congr 1
    ext r
    constructor
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      exact ⟨(⟨p.1, (hbase m) ▸ p.2⟩, ⟨q.1, (hbase m) ▸ q.2⟩), hpq, rfl⟩
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      exact ⟨(⟨p.1, (hbase m).symm ▸ p.2⟩, ⟨q.1, (hbase m).symm ▸ q.2⟩), hpq, rfl⟩
  let sumSq := ∑ l : Fin S,
    (((D m).subPlane n - (D m).basePlane) ((D m).baseAffineInv n (pts m n l))) ^ 2
  have hkh_mn_ge : kh ≤ Real.sqrt sumSq := hkh_le m n
  have hkh_mn_pos : 0 < Real.sqrt sumSq := lt_of_lt_of_le hkh hkh_mn_ge
  have hu : 0 < sumSq := Real.sqrt_pos.mp hkh_mn_pos
  have hmod := ((D m).subTriangle_leastSquares_alpha7_modulus_le n fm hS (pts m n) (hpts m n)
    (zVals m n) (fun l => hz m n l)
    (fun {p} hp => by rw [hw_eq]; exact hplane_err m n hp) hu).2
  rw [hw_eq] at hmod
  rw [halpha_eq m n]
  calc |(D m).subTriangleLeastSquaresAlpha7 n (pts m n) (zVals m n)|
      ≤ f.modulusOfContinuity (δ m) * ((S : ℝ) * k' / Real.sqrt sumSq) := hmod
    _ ≤ f.modulusOfContinuity (δ m) * ((S : ℝ) * k' / kh) := by
        refine mul_le_mul_of_nonneg_left ?_ (f.modulusOfContinuity_nonneg (δ m))
        exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg S) hk') hkh hkh_mn_ge

end

end Papers.arxiv_2210_06435
