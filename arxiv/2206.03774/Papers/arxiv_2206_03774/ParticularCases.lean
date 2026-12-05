module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03774.MetricIsometry

/-!
# Particular Cases: Classical Compositional Data and $\mathbf{a} = (1, \dots, 1, 2)$

This module formalizes Section 3 of Birtea and Gavra (`arXiv:2206.03774`, lines 350–447),
instantiating the parametric quotient Lie group construction for two explicit parameter vectors:

1. **Case $\mathbf{a} = (1, \dots, 1)$ (Section 3.1, lines 352–413)**:
   - Scale invariance and compositional equivalence in terms of proportions
     (`mem_subgroupH_constOne_iff`, `mem_subgroupH_constOne_iff_proportions`).
   - Explicit implicit time $t_{\mathbf{1}}(x) = -\ln \|x\|_1$, closure map
     $\mathcal{C}_{\mathbf{1}}(x) = x / \|x\|_1$, perturbation $\oplus_{\mathcal{C}_{\mathbf{1}}}
     = \text{simplexPerturb}$, and power operation $\odot_{\mathcal{C}_{\mathbf{1}}}$.
   - Uniform neutral element $e_{\mathbf{1}}$, unit weight sum, Jacobian
     $D_{\mathbf{x}}\mathcal{C}_{\mathbf{1}}(\mathbf{1})$ (matrix entry at `Pi.single j 1` and
     restriction to `ZeroSumTangent ι`).
   - Logarithm $\mathrm{Log}_{\mathcal{C}_{\mathbf{1}}}$ in terms of
     `Convexity.centeredLogRatio` and the $L^1$ norm, Aitchison squared distance, and exponential
     $\mathrm{Exp}_{\mathcal{C}_{\mathbf{1}}}(\xi) = \mathrm{softmax}(|\iota| \cdot \xi)$.
2. **Case $\mathbf{a} = (1, \dots, 1, 2)$ on `Fin (N + 1)` (Section 3.2, lines 416–447)**:
   - Explicit quadratic root $y_+ > 0$ solving $x_{N+1} y^2 + S_N y = 1$, giving
     $t_{\mathbf{a}}(x) = \ln y_+$ and explicit coordinates for $\mathcal{C}_{\mathbf{a}}(x)$.
   - Neutral element $e_{\mathbf{a}}$ with $r = (-N + \sqrt{N^2 + 4})/2$ and $e_{N+1} = r^2$,
     plus weight sum $r \sqrt{N^2 + 4}$.
   - Logarithm $\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}$ using the weighted $L^1$ norm
     `weightedL1Norm` and repaired squared distance `simplexDist_weight112_sq`.

## Formalization Notes

In `BG_QuotientMetrics.tex` lines 443–446, the printed distance formula for
$\mathbf{a} = (1, \dots, 1, 2)$ omits the exponent `2` on the left-hand side
$d_{\mathcal{C}_{\mathbf{a}}}(\boldsymbol{\lambda}, \boldsymbol{\mu})$ and inside both summands
on the right-hand side. Theorem `simplexDist_weight112_sq` proves the repaired squared formula
obtained directly from Theorem 2(iii) (`simplexDist_sq_eq`).
-/

public section

open Set Finset

namespace Papers.arxiv_2206_03774

/-! ### 1. Weighted $L^1$ Norm and Simplex Logarithm Sign Helper -/

section WeightedL1Norm

/-- Weighted $L^1$ norm $\|v\|_w = \sum_i w_i |v_i|$ on `ι → ℝ`. -/
def weightedL1Norm {ι : Type*} [Fintype ι] (w v : ι → ℝ) : ℝ :=
  ∑ i, w i * |v i|

/-- Definitional expansion of `weightedL1Norm`. -/
lemma weightedL1Norm_def {ι : Type*} [Fintype ι] (w v : ι → ℝ) :
    weightedL1Norm w v = ∑ i, w i * |v i| := by
  rw [weightedL1Norm]

/-- On `PiLp 1 (fun _ : ι ↦ ℝ)`, the `L^1` norm of `WithLp.toLp 1 v` equals `∑ i, |v i|`. -/
theorem norm_toLp_one_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 1 v‖ = ∑ i, |v i| := by
  rw [PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Real.norm_eq_abs (v i)

private lemma abs_log_openSimplex {ι : Type*} [Fintype ι] (π : OpenSimplexCarrier ι) (i : ι) :
    |Real.log (π.1 i)| = -Real.log (π.1 i) :=
  abs_of_nonpos (Real.log_nonpos ((Convexity.mem_openSimplex_iff.mp π.2).1 i).le
    (Convexity.apply_le_one_of_mem_openSimplex π.2 i))

end WeightedL1Norm

/-! ### 2. Case $\mathbf{a} = (1, \dots, 1)$: Classical Compositional Data Analysis -/

section CaseConstOne

/-- The constant unit parameter vector $\mathbf{1} = (1, \dots, 1) \in \mathbb{R}^\iota$. -/
def constOne (ι : Type*) : ι → ℝ :=
  fun _ ↦ 1

/-- Definitional expansion of `constOne`. -/
lemma constOne_def (ι : Type*) : constOne ι = fun _ ↦ 1 := by
  funext _; rw [constOne]

/-- Coordinate evaluation of `constOne`. -/
@[simp]
lemma constOne_apply {ι : Type*} (i : ι) : constOne ι i = 1 := by
  rw [constOne_def]

/-- Every coordinate of `constOne ι` is strictly positive, so `HasSameSign (constOne ι)` holds. -/
theorem hasSameSign_constOne (ι : Type*) : HasSameSign (constOne ι) :=
  Or.inl fun i ↦ by rw [constOne_apply]; exact zero_lt_one

/-- For the unit weight vector `constOne ι`, `weightedL1Norm (constOne ι) v` reduces to the
standard $L^1$ norm `∑ i, |v i|`. -/
theorem weightedL1Norm_constOne {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    weightedL1Norm (constOne ι) v = ∑ i, |v i| := by
  rw [weightedL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [constOne_apply, one_mul]

/-- Characterization of $H_{\mathbf{1}}$ (`BG_QuotientMetrics.tex`, lines 354–356):
$x \in H_{\mathbf{1}}$ iff all coordinates of $x$ equal a single positive scalar $\alpha > 0$. -/
theorem mem_subgroupH_constOne_iff {ι : Type*} (x : PositiveOrthant ι) :
    x ∈ subgroupH (constOne ι) ↔ ∃ α : ℝ, 0 < α ∧ x.1 = fun _ ↦ α := by
  rw [mem_subgroupH_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Real.exp t, Real.exp_pos t, funext fun i ↦ ?_⟩
    rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, constOne_apply, mul_one]
  · rintro ⟨α, hα, hx⟩
    refine ⟨Real.log α, ?_⟩
    ext i
    rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, constOne_apply, mul_one, Real.exp_log hα, hx]

/-- Scale invariance characterization (`BG_QuotientMetrics.tex`, line 357):
$v / w \in H_{\mathbf{1}}$ iff $v = \alpha w$ for some $\alpha > 0$. -/
theorem div_mem_subgroupH_constOne_iff_smul {ι : Type*} (v w : PositiveOrthant ι) :
    v / w ∈ subgroupH (constOne ι) ↔ ∃ α : ℝ, 0 < α ∧ v.1 = α • w.1 := by
  rw [mem_subgroupH_constOne_iff]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    rw [PositiveOrthant.div_val] at hi
    rw [Pi.smul_apply, smul_eq_mul, ← hi, div_mul_cancel₀ _ (w.2 i).ne']
  · intro h
    ext i
    have hi := congr_fun h i
    rw [Pi.smul_apply, smul_eq_mul] at hi
    rw [PositiveOrthant.div_val, hi, mul_div_cancel_right₀ _ (w.2 i).ne']

/-- Equivalence between positive proportionality $v = \alpha w$ and equality of all pairwise
coordinate ratios $v_i / v_j = w_i / w_j$ (`BG_QuotientMetrics.tex`, line 357). -/
theorem exists_pos_smul_iff_proportions {ι : Type*} (v w : PositiveOrthant ι) :
    (∃ α : ℝ, 0 < α ∧ v.1 = α • w.1) ↔ ∀ i j : ι, v.1 i / v.1 j = w.1 i / w.1 j := by
  constructor
  · rintro ⟨α, hα, hv⟩ i j
    have hi := congr_fun hv i
    have hj := congr_fun hv j
    rw [Pi.smul_apply, smul_eq_mul] at hi hj
    rw [hi, hj, mul_div_mul_left _ _ hα.ne']
  · intro hprop
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨j₀⟩⟩
    · exact ⟨1, zero_lt_one, funext fun i ↦ isEmptyElim i⟩
    · refine ⟨v.1 j₀ / w.1 j₀, div_pos (v.2 j₀) (w.2 j₀), funext fun i ↦ ?_⟩
      have hij := hprop i j₀
      rw [Pi.smul_apply, smul_eq_mul]
      have hvj : v.1 j₀ ≠ 0 := (v.2 j₀).ne'
      have hwj : w.1 j₀ ≠ 0 := (w.2 j₀).ne'
      field_simp [hvj, hwj]
      field_simp [hvj, hwj] at hij
      linarith

/-- Proportions characterization of $H_{\mathbf{1}}$-equivalence (`BG_QuotientMetrics.tex`,
line 357): $v / w \in H_{\mathbf{1}}$ iff $v_i / v_j = w_i / w_j$ for all $i, j$. -/
theorem mem_subgroupH_constOne_iff_proportions {ι : Type*} (v w : PositiveOrthant ι) :
    v / w ∈ subgroupH (constOne ι) ↔ ∀ i j : ι, v.1 i / v.1 j = w.1 i / w.1 j :=
  (div_mem_subgroupH_constOne_iff_smul v w).trans (exists_pos_smul_iff_proportions v w)

section FiniteConstOne

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma sum_pos_of_positiveOrthant (x : PositiveOrthant ι) : 0 < ∑ i, x.1 i :=
  Finset.sum_pos (fun i _ ↦ x.2 i) Finset.univ_nonempty

omit [Nonempty ι] in
private lemma sum_abs_eq_sum_of_positiveOrthant (x : PositiveOrthant ι) :
    ∑ i, |x.1 i| = ∑ i, x.1 i :=
  Finset.sum_congr rfl fun i _ ↦ abs_of_pos (x.2 i)

/-- Implicit time parameter $t_{\mathbf{1}}(x) = -\ln(\sum_i x_i)$ for $\mathbf{a} = \mathbf{1}$
(`BG_QuotientMetrics.tex`, line 359). -/
theorem implicitTime_constOne (x : PositiveOrthant ι) :
    implicitTime (hasSameSign_constOne ι) x = -Real.log (∑ i, x.1 i) := by
  symm
  refine implicitTime_eq_of_mem_openSimplex (hasSameSign_constOne ι) ?_
  rw [Convexity.mem_openSimplex_iff]
  refine ⟨fun i ↦ (rayCurve x (constOne ι) (-Real.log (∑ j, x.1 j))).2 i, ?_⟩
  have hs : 0 < ∑ j, x.1 j := sum_pos_of_positiveOrthant x
  have hterm (i : ι) :
      (rayCurve x (constOne ι) (-Real.log (∑ j, x.1 j))).1 i = x.1 i / ∑ j, x.1 j := by
    rw [rayCurve_val, constOne_apply, mul_one, Real.exp_neg, Real.exp_log hs, div_eq_mul_inv]
  simp only [hterm, ← Finset.sum_div, div_self hs.ne']

/-- $L^1$-norm form $t_{\mathbf{1}}(x) = -\ln\left(\sum_i |x_i|\right)$
(`BG_QuotientMetrics.tex`, lines 359–360). -/
theorem implicitTime_constOne_l1 (x : PositiveOrthant ι) :
    implicitTime (hasSameSign_constOne ι) x = -Real.log (∑ i, |x.1 i|) := by
  rw [implicitTime_constOne, sum_abs_eq_sum_of_positiveOrthant]

/-- `PiLp 1` norm form $t_{\mathbf{1}}(x) = -\ln \|x\|_1$
(`BG_QuotientMetrics.tex`, lines 359–360). -/
theorem implicitTime_constOne_norm (x : PositiveOrthant ι) :
    implicitTime (hasSameSign_constOne ι) x = -Real.log ‖WithLp.toLp 1 x.1‖ := by
  rw [norm_toLp_one_eq, implicitTime_constOne_l1]

/-- Closure operation $\mathcal{C}_{\mathbf{1}}(x) = x / \sum_j x_j$
(`BG_QuotientMetrics.tex`, line 360). -/
theorem closureMap_constOne_val (x : PositiveOrthant ι) (i : ι) :
    (closureMap (hasSameSign_constOne ι) x).1 i = x.1 i / ∑ j, x.1 j := by
  have hs : 0 < ∑ j, x.1 j := sum_pos_of_positiveOrthant x
  rw [closureMap_val, implicitTime_constOne, constOne_apply, mul_one, Real.exp_neg,
    Real.exp_log hs, div_eq_mul_inv]

/-- $L^1$-norm closure formula $\mathcal{C}_{\mathbf{1}}(x) = x / \|x\|_1$
(`BG_QuotientMetrics.tex`, line 360). -/
theorem closureMap_constOne_val_l1 (x : PositiveOrthant ι) (i : ι) :
    (closureMap (hasSameSign_constOne ι) x).1 i = x.1 i / ∑ j, |x.1 j| := by
  rw [closureMap_constOne_val, sum_abs_eq_sum_of_positiveOrthant]

/-- For $\mathbf{a} = \mathbf{1}$, the quotient group operation
$\oplus_{\mathcal{C}_{\mathbf{1}}}$ coincides with Aitchison's perturbation `simplexPerturb`
(`BG_QuotientMetrics.tex`, line 366). -/
theorem simplexMul_constOne_eq_simplexPerturb (π₁ π₂ : OpenSimplexCarrier ι) :
    simplexMul (hasSameSign_constOne ι) π₁ π₂ = simplexPerturb π₁ π₂ := by
  ext i
  change (closureMap (hasSameSign_constOne ι)
      (π₁.toPositiveOrthant * π₂.toPositiveOrthant)).1 i = _
  rw [closureMap_constOne_val, simplexPerturb_val]
  rfl

/-- Group multiplication in `SimplexQuotient (hasSameSign_constOne ι)` is `simplexPerturb`. -/
theorem simplexQuotient_mul_constOne (π₁ π₂ : SimplexQuotient (hasSameSign_constOne ι)) :
    (π₁ * π₂).toSimplex = simplexPerturb π₁.toSimplex π₂.toSimplex := by
  rw [SimplexQuotient.mul_toSimplex, simplexMul_constOne_eq_simplexPerturb]

/-- Power operation $c \odot_{\mathcal{C}_{\mathbf{1}}} \boldsymbol{\lambda}$ on the simplex
(`BG_QuotientMetrics.tex`, line 405). -/
theorem simplexSmul_constOne_val (c : ℝ) (π : SimplexQuotient (hasSameSign_constOne ι)) (i : ι) :
    (simplexSmul (hasSameSign_constOne ι) c π).toSimplex.1 i =
      (π.toSimplex.1 i) ^ c / ∑ j, (π.toSimplex.1 j) ^ c := by
  rw [simplexSmul_toSimplex_eq_closureMap_rpow, closureMap_constOne_val]

/-- Neutral element $e_{\mathbf{1}} = (1/|\iota|, \dots, 1/|\iota|)$
(`BG_QuotientMetrics.tex`, line 369). -/
theorem neutralElem_constOne_val (i : ι) :
    (neutralElem (hasSameSign_constOne ι)).1 i = (Fintype.card ι : ℝ)⁻¹ := by
  rw [neutralElem_def, closureMap_constOne_val]
  simp only [PositiveOrthant.one_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_div]

/-- Weight sum $\sum_k a_k (e_{\mathbf{1}})_k = 1$ for $\mathbf{a} = \mathbf{1}$. -/
theorem weightSum_constOne : weightSum (hasSameSign_constOne ι) = 1 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ∑ k, constOne ι k * (neutralElem (hasSameSign_constOne ι)).1 k = 1
  simp only [constOne_apply, neutralElem_constOne_val, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- Differential $D_{\mathbf{x}}\mathcal{C}_{\mathbf{1}}(\mathbf{1}) v$
(`BG_QuotientMetrics.tex`, lines 371–373). -/
theorem closureDerivAtOne_constOne_apply (v : ι → ℝ) (i : ι) :
    (closureDerivAtOne (hasSameSign_constOne ι) v).1 i =
      (Fintype.card ι : ℝ)⁻¹ * v i - ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ j, v j := by
  rw [closureDerivAtOne_apply, constOne_apply, weightSum_constOne, div_one, one_mul]
  simp only [neutralElem_constOne_val]
  have hsum : ∑ j, (Fintype.card ι : ℝ)⁻¹ * v j = (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j := by
    rw [Finset.mul_sum]
  rw [hsum]
  ring

/-- Matrix entries $(D_{\mathbf{x}}\mathcal{C}_{\mathbf{1}})_{i,j}(\mathbf{1}) =
\delta_{i,j} \frac{1}{|\iota|} - \frac{1}{|\iota|^2}$ (`BG_QuotientMetrics.tex`, line 372). -/
theorem closureDerivAtOne_constOne_single [DecidableEq ι] (i j : ι) :
    (closureDerivAtOne (hasSameSign_constOne ι) (Pi.single j 1)).1 i =
      (if i = j then (Fintype.card ι : ℝ)⁻¹ else 0) - ((Fintype.card ι : ℝ) ^ 2)⁻¹ := by
  rw [closureDerivAtOne_constOne_apply]
  have hsum : ∑ k : ι, (Pi.single j (1 : ℝ) : ι → ℝ) k = 1 := by
    simp [Pi.single_apply]
  rw [hsum, mul_one, Pi.single_apply]
  split_ifs <;> ring

/-- On $T_{e_{\mathbf{1}}}\Delta_\iota^0 = \{\xi \mid \sum_i \xi_i = 0\}$,
$D\mathcal{C}_{\mathbf{1}}(\mathbf{1}) \xi = |\iota|^{-1} \xi$
(`BG_QuotientMetrics.tex`, line 387). -/
theorem closureDerivAtOne_constOne_zeroSum (ξ : ZeroSumTangent ι) :
    closureDerivAtOne (hasSameSign_constOne ι) ξ.1 = (Fintype.card ι : ℝ)⁻¹ • ξ := by
  ext i
  rw [closureDerivAtOne_constOne_apply, Convexity.mem_zeroSumHyperplane.mp ξ.2, mul_zero,
    sub_zero, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]

/-- Explicit coordinate formula for
$\mathrm{Log}_{\mathcal{C}_{\mathbf{1}}}(\boldsymbol{\lambda})$
(`BG_QuotientMetrics.tex`, line 378). -/
theorem simplexLog_constOne_apply (π : SimplexQuotient (hasSameSign_constOne ι)) (i : ι) :
    (simplexLog (hasSameSign_constOne ι) π).1 i =
      (Fintype.card ι : ℝ)⁻¹ * Real.log (π.toSimplex.1 i) -
        ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ j, Real.log (π.toSimplex.1 j) := by
  rw [simplexLog_def, closureDerivAtOne_constOne_apply]
  simp only [orthantLog_apply, OpenSimplexCarrier.toPositiveOrthant_val]

/-- Comparison with the centered log-ratio transformation (`BG_QuotientMetrics.tex`,
lines 378–381): $\mathrm{Log}_{\mathcal{C}_{\mathbf{1}}}(\boldsymbol{\lambda}) =
|\iota|^{-1} \cdot \mathrm{clr}(\boldsymbol{\lambda})$. -/
theorem simplexLog_constOne_eq_centeredLogRatio
    (π : SimplexQuotient (hasSameSign_constOne ι)) :
    (simplexLog (hasSameSign_constOne ι) π).1 =
      (Fintype.card ι : ℝ)⁻¹ • Convexity.centeredLogRatio π.toSimplex.1 := by
  ext i
  rw [simplexLog_constOne_apply, Pi.smul_apply, smul_eq_mul, Convexity.centeredLogRatio_apply]
  ring

/-- $L^1$-norm form of $\mathrm{Log}_{\mathcal{C}_{\mathbf{1}}}(\boldsymbol{\lambda})$
(`BG_QuotientMetrics.tex`, line 379), using $|\ln \lambda_j| = -\ln \lambda_j$ from
$0 < \lambda_j \le 1$. -/
theorem simplexLog_constOne_l1_norm (π : SimplexQuotient (hasSameSign_constOne ι)) (i : ι) :
    (simplexLog (hasSameSign_constOne ι) π).1 i =
      (Fintype.card ι : ℝ)⁻¹ * Real.log (π.toSimplex.1 i) +
        ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ j, |Real.log (π.toSimplex.1 j)| := by
  rw [simplexLog_constOne_apply]
  have hsum : ∑ j, |Real.log (π.toSimplex.1 j)| = -∑ j, Real.log (π.toSimplex.1 j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ abs_log_openSimplex π.toSimplex j
  rw [hsum]
  ring

/-- Aitchison squared distance (`BG_QuotientMetrics.tex`, line 383):
$d_{\mathcal{C}_{\mathbf{1}}}(\boldsymbol{\lambda}, \boldsymbol{\mu})^2 =
|\iota|^{-2} \sum_i (\ln(\lambda_i/\mu_i) - |\iota|^{-1}\sum_j \ln(\lambda_j/\mu_j))^2$. -/
theorem simplexDist_constOne_sq (π₁ π₂ : SimplexQuotient (hasSameSign_constOne ι)) :
    simplexDist (hasSameSign_constOne ι) π₁ π₂ ^ 2 =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ i, (Real.log (π₁.toSimplex.1 i / π₂.toSimplex.1 i) -
          (Fintype.card ι : ℝ)⁻¹ *
            ∑ j, Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j)) ^ 2 := by
  rw [simplexDist_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [neutralElem_constOne_val, constOne_apply, weightSum_constOne, div_one, one_mul]
  have hsum :
      ∑ j, (Fintype.card ι : ℝ)⁻¹ * Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ j, Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j) := by
    rw [Finset.mul_sum]
  rw [hsum, inv_pow]

/-- Aitchison squared distance expressed via `Convexity.centeredLogRatio`. -/
theorem simplexDist_constOne_sq_eq_clr (π₁ π₂ : SimplexQuotient (hasSameSign_constOne ι)) :
    simplexDist (hasSameSign_constOne ι) π₁ π₂ ^ 2 =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ i, (Convexity.centeredLogRatio π₁.toSimplex.1 i -
          Convexity.centeredLogRatio π₂.toSimplex.1 i) ^ 2 := by
  rw [simplexDist_constOne_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlog (k : ι) : Real.log (π₁.toSimplex.1 k / π₂.toSimplex.1 k) =
      Real.log (π₁.toSimplex.1 k) - Real.log (π₂.toSimplex.1 k) :=
    Real.log_div ((Convexity.mem_openSimplex_iff.mp π₁.toSimplex.2).1 k).ne'
      ((Convexity.mem_openSimplex_iff.mp π₂.toSimplex.2).1 k).ne'
  simp only [hlog, Finset.sum_sub_distrib, Convexity.centeredLogRatio_apply]
  ring_nf

/-- Explicit exponential map $\mathrm{Exp}_{\mathcal{C}_{\mathbf{1}}}(\xi) =
\mathrm{softmax}(|\iota| \cdot \xi)$ (`BG_QuotientMetrics.tex`, lines 390–393). -/
theorem simplexExp_constOne_val (ξ : ZeroSumTangent ι) :
    (simplexExp (hasSameSign_constOne ι) ξ).toSimplex.1 =
      Finset.univ.softmax ((Fintype.card ι : ℝ) • ξ.1) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hderiv :
      closureDerivAtOne (hasSameSign_constOne ι) ((Fintype.card ι : ℝ) • ξ.1) = ξ := by
    rw [map_smul, closureDerivAtOne_constOne_zeroSum, smul_inv_smul₀ hc]
  have hexp := simplexExp_eq_closure_of_deriv (hasSameSign_constOne ι) hderiv
  ext i
  have hi := congrArg (fun π : SimplexQuotient (hasSameSign_constOne ι) ↦ π.toSimplex.1 i) hexp
  rw [hi]
  change (closureMap (hasSameSign_constOne ι) (orthantExp ((Fintype.card ι : ℝ) • ξ.1))).1 i = _
  rw [closureMap_constOne_val, Finset.softmax_apply]
  simp only [orthantExp_val]

end FiniteConstOne

end CaseConstOne

/-! ### 3. Case $\mathbf{a} = (1, \dots, 1, 2)$ on `Fin (N + 1)` -/

section CaseWeight112

/-- Parameter vector $\mathbf{a} = (1, \dots, 1, 2) \in \mathbb{R}^{N+1}$
(`BG_QuotientMetrics.tex`, line 418). -/
def weight112 (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ if i.1 < N then 1 else 2

/-- Definitional expansion of `weight112`. -/
lemma weight112_def (N : ℕ) :
    weight112 N = fun i : Fin (N + 1) ↦ if i.1 < N then 1 else 2 := by
  funext i; rw [weight112]

/-- On the first $N$ indices `i.castSucc`, `weight112 N` equals `1`. -/
@[simp]
lemma weight112_castSucc (N : ℕ) (i : Fin N) : weight112 N i.castSucc = 1 := by
  rw [weight112_def]
  simp [i.isLt]

/-- At the last index `Fin.last N`, `weight112 N` equals `2`. -/
@[simp]
lemma weight112_last (N : ℕ) : weight112 N (Fin.last N) = 2 := by
  rw [weight112_def]
  simp

/-- Every coordinate of `weight112 N` is strictly positive. -/
theorem hasSameSign_weight112 (N : ℕ) : HasSameSign (weight112 N) := by
  refine Or.inl fun i ↦ ?_
  rw [weight112_def]
  dsimp only
  split_ifs <;> norm_num

/-- Positive root $y_+(x) = \frac{-S_N + \sqrt{S_N^2 + 4 x_{N+1}}}{2 x_{N+1}}$ of
$x_{N+1} y^2 + S_N y = 1$, where $S_N = \sum_{i=1}^N x_i$
(`BG_QuotientMetrics.tex`, lines 427–432). -/
noncomputable def yPlus (N : ℕ) (x : PositiveOrthant (Fin (N + 1))) : ℝ :=
  let S := ∑ i : Fin N, x.1 i.castSucc
  let xL := x.1 (Fin.last N)
  (-S + √(S ^ 2 + 4 * xL)) / (2 * xL)

/-- Definitional expansion of `yPlus`. -/
lemma yPlus_def (N : ℕ) (x : PositiveOrthant (Fin (N + 1))) :
    yPlus N x =
      (-(∑ i : Fin N, x.1 i.castSucc) +
        √((∑ i : Fin N, x.1 i.castSucc) ^ 2 + 4 * x.1 (Fin.last N))) /
        (2 * x.1 (Fin.last N)) := by
  rw [yPlus]

/-- Positivity of $y_+(x)$ (`BG_QuotientMetrics.tex`, line 432). -/
theorem yPlus_pos (N : ℕ) (x : PositiveOrthant (Fin (N + 1))) : 0 < yPlus N x := by
  rw [yPlus_def]
  set S := ∑ i : Fin N, x.1 i.castSucc
  set xL := x.1 (Fin.last N)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (x.2 i.castSucc).le
  have hxL : 0 < xL := x.2 (Fin.last N)
  have hsqrt : S < √(S ^ 2 + 4 * xL) := by
    calc S = √(S ^ 2) := (Real.sqrt_sq hS).symm
      _ < √(S ^ 2 + 4 * xL) := Real.sqrt_lt_sqrt (sq_nonneg S) (by linarith)
  exact div_pos (by linarith) (by linarith)

/-- Quadratic equation $x_{N+1} y_+(x)^2 + S_N y_+(x) = 1$
(`BG_QuotientMetrics.tex`, lines 428–432). -/
theorem yPlus_quadratic (N : ℕ) (x : PositiveOrthant (Fin (N + 1))) :
    x.1 (Fin.last N) * (yPlus N x) ^ 2 + (∑ i : Fin N, x.1 i.castSucc) * yPlus N x = 1 := by
  rw [yPlus_def]
  set S := ∑ i : Fin N, x.1 i.castSucc
  set xL := x.1 (Fin.last N)
  have hxL : 0 < xL := x.2 (Fin.last N)
  have hrad : 0 ≤ S ^ 2 + 4 * xL := by positivity
  have hsq : √(S ^ 2 + 4 * xL) ^ 2 = S ^ 2 + 4 * xL := Real.sq_sqrt hrad
  field_simp [hxL.ne']
  calc (-S + √(S ^ 2 + xL * 4)) * (-S + √(S ^ 2 + xL * 4) + S * 2)
    _ = √(S ^ 2 + 4 * xL) ^ 2 - S ^ 2 := by ring
    _ = S ^ 2 + 4 * xL - S ^ 2 := by rw [hsq]
    _ = xL * 2 ^ 2 := by ring

/-- Implicit time parameter $t_{\mathbf{a}}(x) = \ln(y_+(x))$ for
$\mathbf{a} = (1, \dots, 1, 2)$ (`BG_QuotientMetrics.tex`, line 433). -/
theorem implicitTime_weight112 (N : ℕ) (x : PositiveOrthant (Fin (N + 1))) :
    implicitTime (hasSameSign_weight112 N) x = Real.log (yPlus N x) := by
  symm
  refine implicitTime_eq_of_mem_openSimplex (hasSameSign_weight112 N) ?_
  rw [Convexity.mem_openSimplex_iff]
  refine ⟨fun i ↦ (rayCurve x (weight112 N) (Real.log (yPlus N x))).2 i, ?_⟩
  rw [Fin.sum_univ_castSucc]
  have hy : 0 < yPlus N x := yPlus_pos N x
  have hcast (i : Fin N) :
      (rayCurve x (weight112 N) (Real.log (yPlus N x))).1 i.castSucc =
        x.1 i.castSucc * yPlus N x := by
    rw [rayCurve_val, weight112_castSucc, mul_one, Real.exp_log hy]
  have hlast :
      (rayCurve x (weight112 N) (Real.log (yPlus N x))).1 (Fin.last N) =
        x.1 (Fin.last N) * (yPlus N x) ^ 2 := by
    rw [rayCurve_val, weight112_last, mul_comm _ (2 : ℝ),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hy]
  simp only [hcast, hlast, ← Finset.sum_mul]
  rw [add_comm]
  exact yPlus_quadratic N x

/-- First-$N$ coordinates of $\mathcal{C}_{\mathbf{a}}(x)$ for $\mathbf{a} = (1, \dots, 1, 2)$
(`BG_QuotientMetrics.tex`, line 434). -/
theorem closureMap_weight112_castSucc (N : ℕ) (x : PositiveOrthant (Fin (N + 1))) (i : Fin N) :
    (closureMap (hasSameSign_weight112 N) x).1 i.castSucc = x.1 i.castSucc * yPlus N x := by
  rw [closureMap_val, implicitTime_weight112, weight112_castSucc, mul_one,
    Real.exp_log (yPlus_pos N x)]

/-- Last coordinate of $\mathcal{C}_{\mathbf{a}}(x)$ for $\mathbf{a} = (1, \dots, 1, 2)$
(`BG_QuotientMetrics.tex`, line 434). -/
theorem closureMap_weight112_last (N : ℕ) (x : PositiveOrthant (Fin (N + 1))) :
    (closureMap (hasSameSign_weight112 N) x).1 (Fin.last N) =
      x.1 (Fin.last N) * (yPlus N x) ^ 2 := by
  rw [closureMap_val, implicitTime_weight112, weight112_last, mul_comm _ (2 : ℝ),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
    Real.exp_log (yPlus_pos N x)]

/-- Common first-$N$ coordinate $r_{112}(N) = \frac{-N + \sqrt{N^2 + 4}}{2}$ of the neutral
element $e_{\mathbf{a}}$ for $\mathbf{a} = (1, \dots, 1, 2)$
(`BG_QuotientMetrics.tex`, line 435). -/
noncomputable def r112 (N : ℕ) : ℝ :=
  (-(N : ℝ) + √((N : ℝ) ^ 2 + 4)) / 2

/-- Definitional expansion of `r112`. -/
lemma r112_def (N : ℕ) : r112 N = (-(N : ℝ) + √((N : ℝ) ^ 2 + 4)) / 2 := by
  rw [r112]

/-- At $x = \mathbf{1}$, `yPlus N 1` equals `r112 N`. -/
theorem yPlus_one_eq_r112 (N : ℕ) : yPlus N 1 = r112 N := by
  rw [yPlus_def, r112_def]
  simp only [PositiveOrthant.one_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- Positivity of $r_{112}(N)$. -/
theorem r112_pos (N : ℕ) : 0 < r112 N := by
  rw [← yPlus_one_eq_r112]
  exact yPlus_pos N 1

/-- Quadratic identity $N r_{112}(N) + r_{112}(N)^2 = 1$. -/
theorem r112_quadratic (N : ℕ) : (N : ℝ) * r112 N + (r112 N) ^ 2 = 1 := by
  have h := yPlus_quadratic N 1
  simp only [PositiveOrthant.one_val, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, yPlus_one_eq_r112] at h
  linarith

/-- First-$N$ coordinates of the neutral element $e_{\mathbf{a}}$ for
$\mathbf{a} = (1, \dots, 1, 2)$ (`BG_QuotientMetrics.tex`, line 435). -/
theorem neutralElem_weight112_castSucc (N : ℕ) (i : Fin N) :
    (neutralElem (hasSameSign_weight112 N)).1 i.castSucc = r112 N := by
  rw [neutralElem_def, closureMap_weight112_castSucc, PositiveOrthant.one_val, one_mul,
    yPlus_one_eq_r112]

/-- Last coordinate $(e_{\mathbf{a}})_{N+1} = r_{112}(N)^2$ of the neutral element
(`BG_QuotientMetrics.tex`, line 435). -/
theorem neutralElem_weight112_last (N : ℕ) :
    (neutralElem (hasSameSign_weight112 N)).1 (Fin.last N) = (r112 N) ^ 2 := by
  rw [neutralElem_def, closureMap_weight112_last, PositiveOrthant.one_val, one_mul,
    yPlus_one_eq_r112]

/-- Weight sum $\sum_{k=1}^{N+1} a_k (e_{\mathbf{a}})_k = r_{112}(N) \sqrt{N^2 + 4}$
for $\mathbf{a} = (1, \dots, 1, 2)$. -/
theorem weightSum_weight112 (N : ℕ) :
    weightSum (hasSameSign_weight112 N) = r112 N * √((N : ℝ) ^ 2 + 4) := by
  change ∑ k, weight112 N k * (neutralElem (hasSameSign_weight112 N)).1 k = _
  rw [Fin.sum_univ_castSucc]
  simp only [weight112_castSucc, neutralElem_weight112_castSucc, one_mul, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, weight112_last, neutralElem_weight112_last]
  have hr2 : (N : ℝ) + 2 * r112 N = √((N : ℝ) ^ 2 + 4) := by
    rw [r112_def]
    ring
  calc (N : ℝ) * r112 N + 2 * r112 N ^ 2
    _ = r112 N * ((N : ℝ) + 2 * r112 N) := by ring
    _ = r112 N * √((N : ℝ) ^ 2 + 4) := by rw [hr2]

/-- On `OpenSimplexCarrier (Fin (N + 1))`, the $e_{\mathbf{a}}$-weighted $L^1$ norm of
$\mathrm{Log}(\boldsymbol{\lambda})$ equals $-\sum_j (e_{\mathbf{a}})_j \ln \lambda_j$. -/
theorem weightedL1Norm_neutralElem_weight112 (N : ℕ)
    (π : SimplexQuotient (hasSameSign_weight112 N)) :
    weightedL1Norm (neutralElem (hasSameSign_weight112 N)).1
        (orthantLog π.toSimplex.toPositiveOrthant) =
      -∑ j, (neutralElem (hasSameSign_weight112 N)).1 j * Real.log (π.toSimplex.1 j) := by
  rw [weightedL1Norm_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orthantLog_apply, OpenSimplexCarrier.toPositiveOrthant_val,
    abs_log_openSimplex π.toSimplex j, mul_neg]

/-- First-$N$ coordinates of $\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}(\boldsymbol{\lambda})$ for
$\mathbf{a} = (1, \dots, 1, 2)$ (`BG_QuotientMetrics.tex`, line 437). -/
theorem simplexLog_weight112_castSucc (N : ℕ)
    (π : SimplexQuotient (hasSameSign_weight112 N)) (i : Fin N) :
    (simplexLog (hasSameSign_weight112 N) π).1 i.castSucc =
      r112 N * Real.log (π.toSimplex.1 i.castSucc) +
        (√((N : ℝ) ^ 2 + 4))⁻¹ *
          weightedL1Norm (neutralElem (hasSameSign_weight112 N)).1
            (orthantLog π.toSimplex.toPositiveOrthant) := by
  have hr : r112 N ≠ 0 := (r112_pos N).ne'
  rw [simplexLog_apply, neutralElem_weight112_castSucc, weight112_castSucc, weightSum_weight112,
    weightedL1Norm_neutralElem_weight112]
  have hfac : r112 N * (1 / (r112 N * √((N : ℝ) ^ 2 + 4))) = (√((N : ℝ) ^ 2 + 4))⁻¹ := by
    field_simp [hr]
  calc r112 N * (Real.log (π.toSimplex.1 i.castSucc) -
        1 / (r112 N * √((N : ℝ) ^ 2 + 4)) *
          ∑ j, (neutralElem (hasSameSign_weight112 N)).1 j * Real.log (π.toSimplex.1 j))
    _ = r112 N * Real.log (π.toSimplex.1 i.castSucc) -
          (r112 N * (1 / (r112 N * √((N : ℝ) ^ 2 + 4)))) *
            ∑ j, (neutralElem (hasSameSign_weight112 N)).1 j * Real.log (π.toSimplex.1 j) := by
        ring
    _ = r112 N * Real.log (π.toSimplex.1 i.castSucc) +
          (√((N : ℝ) ^ 2 + 4))⁻¹ *
            -∑ j, (neutralElem (hasSameSign_weight112 N)).1 j * Real.log (π.toSimplex.1 j) := by
        rw [hfac]; ring

/-- Last coordinate of $\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}(\boldsymbol{\lambda})$ for
$\mathbf{a} = (1, \dots, 1, 2)$ (`BG_QuotientMetrics.tex`, line 438). -/
theorem simplexLog_weight112_last (N : ℕ) (π : SimplexQuotient (hasSameSign_weight112 N)) :
    (simplexLog (hasSameSign_weight112 N) π).1 (Fin.last N) =
      r112 N * (r112 N * Real.log (π.toSimplex.1 (Fin.last N)) +
        (2 / √((N : ℝ) ^ 2 + 4)) *
          weightedL1Norm (neutralElem (hasSameSign_weight112 N)).1
            (orthantLog π.toSimplex.toPositiveOrthant)) := by
  have hr : r112 N ≠ 0 := (r112_pos N).ne'
  rw [simplexLog_apply, neutralElem_weight112_last, weight112_last, weightSum_weight112,
    weightedL1Norm_neutralElem_weight112]
  have hfac : r112 N ^ 2 * (2 / (r112 N * √((N : ℝ) ^ 2 + 4))) =
      r112 N * (2 / √((N : ℝ) ^ 2 + 4)) := by
    field_simp [hr]
  calc r112 N ^ 2 * (Real.log (π.toSimplex.1 (Fin.last N)) -
        2 / (r112 N * √((N : ℝ) ^ 2 + 4)) *
          ∑ j, (neutralElem (hasSameSign_weight112 N)).1 j * Real.log (π.toSimplex.1 j))
    _ = r112 N ^ 2 * Real.log (π.toSimplex.1 (Fin.last N)) -
          (r112 N ^ 2 * (2 / (r112 N * √((N : ℝ) ^ 2 + 4)))) *
            ∑ j, (neutralElem (hasSameSign_weight112 N)).1 j * Real.log (π.toSimplex.1 j) := by
        ring
    _ = r112 N * (r112 N * Real.log (π.toSimplex.1 (Fin.last N)) +
          (2 / √((N : ℝ) ^ 2 + 4)) *
            -∑ j, (neutralElem (hasSameSign_weight112 N)).1 j * Real.log (π.toSimplex.1 j)) := by
        rw [hfac]; ring

/-- Repaired squared Euclidean distance on $(\Delta_N^0, \oplus_{\mathcal{C}_{\mathbf{a}}})$
for $\mathbf{a} = (1, \dots, 1, 2)$ (`BG_QuotientMetrics.tex`, lines 443–447, restoring the
missing exponent `2` on the left-hand side and inside both summands on the right-hand side). -/
theorem simplexDist_weight112_sq (N : ℕ)
    (π₁ π₂ : SimplexQuotient (hasSameSign_weight112 N)) :
    let M :=
      (∑ j : Fin N, Real.log (π₁.toSimplex.1 j.castSucc / π₂.toSimplex.1 j.castSucc)) +
        r112 N * Real.log (π₁.toSimplex.1 (Fin.last N) / π₂.toSimplex.1 (Fin.last N))
    simplexDist (hasSameSign_weight112 N) π₁ π₂ ^ 2 =
      (∑ i : Fin N, (r112 N) ^ 2 *
        (Real.log (π₁.toSimplex.1 i.castSucc / π₂.toSimplex.1 i.castSucc) -
          M / √((N : ℝ) ^ 2 + 4)) ^ 2) +
      (r112 N) ^ 4 *
        (Real.log (π₁.toSimplex.1 (Fin.last N) / π₂.toSimplex.1 (Fin.last N)) -
          2 * M / √((N : ℝ) ^ 2 + 4)) ^ 2 := by
  intro M
  have hr : r112 N ≠ 0 := (r112_pos N).ne'
  have hsq : √((N : ℝ) ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsum :
      ∑ j : Fin (N + 1), (neutralElem (hasSameSign_weight112 N)).1 j *
          Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j) =
        r112 N * M := by
    rw [Fin.sum_univ_castSucc]
    simp only [neutralElem_weight112_castSucc, neutralElem_weight112_last, ← Finset.mul_sum]
    change r112 N *
          (∑ j : Fin N, Real.log (π₁.toSimplex.1 j.castSucc / π₂.toSimplex.1 j.castSucc)) +
        r112 N ^ 2 * Real.log (π₁.toSimplex.1 (Fin.last N) / π₂.toSimplex.1 (Fin.last N)) =
      r112 N * M
    dsimp only [M]
    ring
  rw [simplexDist_sq_eq, Fin.sum_univ_castSucc, hsum, weightSum_weight112]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neutralElem_weight112_castSucc, weight112_castSucc]
    have hterm : 1 / (r112 N * √((N : ℝ) ^ 2 + 4)) * (r112 N * M) = M / √((N : ℝ) ^ 2 + 4) := by
      field_simp [hr, hsq]
    rw [hterm]
  · rw [neutralElem_weight112_last, weight112_last]
    have hterm :
        2 / (r112 N * √((N : ℝ) ^ 2 + 4)) * (r112 N * M) = 2 * M / √((N : ℝ) ^ 2 + 4) := by
      field_simp [hr, hsq]
    rw [hterm]
    ring

end CaseWeight112

end Papers.arxiv_2206_03774
