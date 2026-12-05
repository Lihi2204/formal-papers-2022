module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06294.ContinuumDefs
public import Papers.arxiv_2211_06294.FloquetBloch

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Continuum Limit, Drift Operator, and 1D Modulated Wave PDE Equivalence

Formalizes Sections 4.1--4.2 (lines 526--583) of Nassar, Norris, and Huang
(`arXiv:2211.06294v1`) under standard Lean axioms:

1. **Continuum limit & drift operator (Section 4.1, lines 529--561)**: `discreteDiffMatrix`,
   `HasDerivAt` convergence of forward/backward differences and second-order divergence
   differences to `(k u')'`, the `O(τ)` expansion `reducedMonodromy_isLittleO_zero`, and the
   first-order eigenvalue problems  (`reducedMonodromy_firstOrder_eigen_iff`)
   and  (`reducedMonodromy_firstOrder_eigen_static_iff`).
2. **Spatial ODEs & 1D modulated wave PDE (Section 4.2, lines 562--583, )**: exact
   equivalence between `IsWavePDESol` under `progWaveAnsatz` and `IsSpatialModSol`.

## Main declarations

* `Papers.arxiv_2211_06294.discreteDiffMatrix`,
  `Papers.arxiv_2211_06294.phaseShift_eq_one_add_smul_blockDiff_transpose`,
  `Papers.arxiv_2211_06294.tendsto_forwardDiff_lattice`,
  `Papers.arxiv_2211_06294.tendsto_discreteDiv_hasDerivAt`,
  `Papers.arxiv_2211_06294.tendsto_discreteDiv_lattice`,
  `Papers.arxiv_2211_06294.hasDerivAt_reducedMonodromy_zero`,
  `Papers.arxiv_2211_06294.hasDerivAt_reducedMonodromy_map_zero`,
  `Papers.arxiv_2211_06294.reducedMonodromy_isLittleO_zero`,
  `Papers.arxiv_2211_06294.reducedMonodromy_eq_eigen_iff`,
  `Papers.arxiv_2211_06294.firstOrder_eigenvalue_mulVec_sub`,
  `Papers.arxiv_2211_06294.firstOrder_eigenvalue_expansion_iff`,
  `Papers.arxiv_2211_06294.firstOrder_operator_eigenvalue_isLittleO_iff`,
  `Papers.arxiv_2211_06294.tendsto_firstOrder_eigenvalue_expansion`,
  `Papers.arxiv_2211_06294.firstOrder_eigenvalue_expansion_witness`,
  `Papers.arxiv_2211_06294.reducedMonodromy_firstOrder_eigen_iff`,
  `Papers.arxiv_2211_06294.reducedMonodromy_phaseShift_residual_eq`,
  `Papers.arxiv_2211_06294.reducedMonodromy_firstOrder_eigen_static_iff`,
  `Papers.arxiv_2211_06294.reducedMonodromy_firstOrder_eigen_witness`.
* `Papers.arxiv_2211_06294.IsSpatialModSol`, `Papers.arxiv_2211_06294.progWaveAnsatz`,
  `Papers.arxiv_2211_06294.IsWavePDESol`,
  `Papers.arxiv_2211_06294.isWavePDESol_progWaveAnsatz_iff`.

## Source correspondence

`main.tex` (`arXiv:2211.06294v1`), Sections 4.1--4.2 (lines
526--583): , , .

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Complex Filter
open scoped Matrix Matrix.Norms.Operator Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

noncomputable section

/-! ### Section 4.1: Continuum Limit, Discrete Drift Operator, and O(τ) Expansion -/

section ContinuumLimit

private theorem matrix_map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Discretized space differential operator `Δ = (Sᵀ - I) / a` of size `N × N`. -/
def discreteDiffMatrix (N : ℕ) [NeZero N] (a : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  a⁻¹ • ((shiftMatrix N)ᵀ - 1)

theorem discreteDiffMatrix_def (N : ℕ) [NeZero N] (a : ℝ) :
    discreteDiffMatrix N a = a⁻¹ • ((shiftMatrix N)ᵀ - 1) := by rfl

@[simp, grind =] theorem discreteDiffMatrix_apply (N : ℕ) [NeZero N] (a : ℝ) (i j : Fin N) :
    discreteDiffMatrix N a i j = (a⁻¹ • ((shiftMatrix N)ᵀ - 1)) i j := by rfl

/-- Identification `discreteDiffMatrix N a = a⁻¹ • compatMatrix N`. -/
theorem discreteDiffMatrix_eq_inv_smul_compatMatrix (N : ℕ) [NeZero N] (a : ℝ) :
    discreteDiffMatrix N a = a⁻¹ • compatMatrix N := by
  rw [discreteDiffMatrix_def, compatMatrix_eq_shiftMatrix_transpose_sub_one]

/-- Forward-difference action `(Δ *ᵥ u) i = (u (i + 1) - u i) / a`. -/
theorem discreteDiffMatrix_mulVec_apply {N : ℕ} [NeZero N] (a : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    (discreteDiffMatrix N a *ᵥ u) i = (u (i + 1) - u i) / a := by
  rw [discreteDiffMatrix_eq_inv_smul_compatMatrix, Matrix.smul_mulVec, Pi.smul_apply,
    compatMatrix_mulVec_apply, smul_eq_mul, inv_mul_eq_div]

/-- Adjoint backward-difference action `(Δᵀ *ᵥ p) i = (p (i - 1) - p i) / a`. -/
theorem discreteDiffMatrix_transpose_mulVec_apply {N : ℕ} [NeZero N] (a : ℝ) (p : Fin N → ℝ)
    (i : Fin N) : ((discreteDiffMatrix N a)ᵀ *ᵥ p) i = (p (i - 1) - p i) / a := by
  rw [discreteDiffMatrix_eq_inv_smul_compatMatrix, Matrix.transpose_smul, Matrix.smul_mulVec,
    Pi.smul_apply, compatMatrix_transpose_mulVec_apply, smul_eq_mul, inv_mul_eq_div]

/-- Expansion `S = I + a Δᵀ` whenever `a ≠ 0`. -/
theorem shiftMatrix_eq_one_add_smul_discreteDiffMatrix_transpose (N : ℕ) [NeZero N] {a : ℝ}
    (ha : a ≠ 0) : shiftMatrix N = 1 + a • (discreteDiffMatrix N a)ᵀ := by
  rw [discreteDiffMatrix_def, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_transpose, Matrix.transpose_one, smul_smul, mul_inv_cancel₀ ha, one_smul,
    add_sub_cancel]

/-- Block expansion `𝐒 = I + a diag(Δᵀ, Δᵀ)` whenever `a ≠ 0`. -/
theorem phaseShift_eq_one_add_smul_blockDiff_transpose (N : ℕ) [NeZero N] {a : ℝ} (ha : a ≠ 0) :
    phaseShift N =
      1 + a • Matrix.fromBlocks (discreteDiffMatrix N a)ᵀ 0 0 (discreteDiffMatrix N a)ᵀ := by
  rw [phaseShift_def, shiftMatrix_eq_one_add_smul_discreteDiffMatrix_transpose N ha]
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]

private theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).im) f'.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

private theorem tendsto_complex_of_re_im {ι : Type*} {l : Filter ι} {f : ι → ℂ} {z : ℂ}
    (hre : Tendsto (fun i ↦ (f i).re) l (𝓝 z.re))
    (him : Tendsto (fun i ↦ (f i).im) l (𝓝 z.im)) : Tendsto f l (𝓝 z) := by
  simpa only [Complex.re_add_im] using hre.ofReal.add (him.ofReal.mul_const Complex.I)

private theorem tendsto_secondDiff_of_re_im {ι : Type*} {l : Filter ι} {u : ℝ → ℂ}
    {a y : ι → ℝ} {z : ℂ}
    (hre : Tendsto (fun i ↦ ((u (y i + a i)).re - 2 * (u (y i)).re +
      (u (y i - a i)).re) / a i ^ 2) l (𝓝 z.re))
    (him : Tendsto (fun i ↦ ((u (y i + a i)).im - 2 * (u (y i)).im +
      (u (y i - a i)).im) / a i ^ 2) l (𝓝 z.im)) :
    Tendsto (fun i ↦ (u (y i + a i) - 2 * u (y i) + u (y i - a i)) / (a i : ℂ) ^ 2)
      l (𝓝 z) := by
  refine tendsto_complex_of_re_im (hre.congr fun i ↦ ?_) (him.congr fun i ↦ ?_)
  · rw [show ((a i : ℂ) ^ 2) = ((a i ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    simp [Complex.mul_re]
  · rw [show ((a i : ℂ) ^ 2) = ((a i ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    simp [Complex.mul_im]

/-- Forward finite-difference limit `(u (x + a) - u x) / a → u'` as `a → 0` (`a ≠ 0`). -/
theorem tendsto_forwardDiff_hasDerivAt {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (hu : HasDerivAt u u' x) :
    Tendsto (fun a : ℝ ↦ (u (x + a) - u x) / (a : ℂ)) (𝓝[≠] 0) (𝓝 u') := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 hu).congr' (Eventually.of_forall fun a ↦ ?_)
  dsimp only; rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- Backward finite-difference limit `(u x - u (x - a)) / a → u'` as `a → 0` (`a ≠ 0`). -/
theorem tendsto_backwardDiff_hasDerivAt {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (hu : HasDerivAt u u' x) :
    Tendsto (fun a : ℝ ↦ (u x - u (x - a)) / (a : ℂ)) (𝓝[≠] 0) (𝓝 u') := by
  have hneg : Tendsto (fun a : ℝ ↦ -a) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa only [neg_zero] using
          (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hx ↦ neg_ne_zero.2 hx⟩
  refine ((tendsto_forwardDiff_hasDerivAt hu).comp hneg).congr fun a ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← sub_eq_add_neg, Complex.ofReal_neg, div_neg, ← neg_div, neg_sub]

private theorem exists_slope_eq_deriv_real {f f' : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (y a : ℝ) (ha : a ≠ 0) :
    ∃ ξ : ℝ, |ξ - y| ≤ |a| ∧ (f (y + a) - f y) / a = f' ξ := by
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : y + a < y)
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
    exact ⟨ξ, abs_le.2 ⟨by linarith [abs_of_neg h, hξ.1, hξ.2],
      by linarith [abs_of_neg h, hξ.1, hξ.2]⟩, by rw [hs, show y - (y + a) = -a by ring]; ring⟩
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : y < y + a)
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
    exact ⟨ξ, abs_le.2 ⟨by linarith [abs_of_pos h, hξ.1, hξ.2],
      by linarith [abs_of_pos h, hξ.1, hξ.2]⟩, by rw [hs, add_sub_cancel_left]⟩

private theorem exists_secondDiff_avg_slope_real {f f' : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (y a : ℝ) (ha : a ≠ 0) :
    ∃ c ∈ Set.Ioo 0 |a|,
      (f (y + a) - 2 * f y + f (y - a)) / a ^ 2 = (f' (y + c) - f' (y - c)) / (2 * c) := by
  let b := |a|; have hb : 0 < b := abs_pos.2 ha
  have hsymm : (f (y + a) - 2 * f y + f (y - a)) / a ^ 2 =
      (f (y + b) - 2 * f y + f (y - b)) / b ^ 2 := by
    rcases le_or_gt 0 a with h | h
    · simp [b, abs_of_nonneg h]
    · simp [b, abs_of_neg h]; ring_nf
  let φ : ℝ → ℝ := fun t ↦ f (y + t) - 2 * f y + f (y - t)
  let φ' : ℝ → ℝ := fun t ↦ f' (y + t) - f' (y - t)
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h2 : HasDerivAt (fun s ↦ f (y - s)) (-f' (y - t)) t := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
        (hf (y - t)).comp t ((hasDerivAt_const t y).fun_sub (hasDerivAt_id t))
    exact ((((hf (y + t)).comp_const_add y t).sub
      (hasDerivAt_const t (2 * f y))).add h2).congr_deriv (by ring)
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦
    (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hb
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ t)
    (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ hg t)
  have hφ0 : φ 0 = 0 := by simp [φ]; ring
  rw [hφ0, sub_zero, zero_pow (by norm_num), sub_zero] at hratio
  refine ⟨c, hc, ?_⟩; rw [hsymm]
  change φ b / b ^ 2 = φ' c / (2 * c); field_simp [hb.ne', hc.1.ne']; linarith

private theorem tendsto_lattice_between_real {f' : ℝ → ℝ} {x : ℝ} (hf' : ContinuousAt f' x)
    {ι : Type*} {l : Filter ι} {a y g : ι → ℝ} (ha : Tendsto a l (𝓝[≠] 0))
    (hy : Tendsto y l (𝓝 x)) (hbet : ∀ᶠ i in l, ∃ ξ : ℝ, |ξ - y i| ≤ |a i| ∧ g i = f' ξ) :
    Tendsto g l (𝓝 (f' x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hf' ε hε
  have ha_lt : ∀ᶠ i in l, |a i| < δ / 2 := by
    filter_upwards [(Metric.tendsto_nhds.1 (ha.mono_right nhdsWithin_le_nhds)) (δ / 2)
      (by positivity)] with i hi; simpa [Real.dist_eq] using hi
  have hy_lt : ∀ᶠ i in l, |y i - x| < δ / 2 := by
    filter_upwards [(Metric.tendsto_nhds.1 hy) (δ / 2) (by positivity)] with i hi
    simpa [Real.dist_eq] using hi
  filter_upwards [hbet, ha_lt, hy_lt] with i ⟨ξ, hξ, hg⟩ hai hyi
  rw [hg]; apply hball; rw [Real.dist_eq]
  have hle : |ξ - x| ≤ |ξ - y i| + |y i - x| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (ξ - y i) (y i - x)
  linarith

private theorem tendsto_slope_lattice_real {f f' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ContinuousAt f' x)
    {ι : Type*} {l : Filter ι} {a y : ι → ℝ} (ha : Tendsto a l (𝓝[≠] 0))
    (hy : Tendsto y l (𝓝 x)) : Tendsto (fun i ↦ (f (y i + a i) - f (y i)) / a i) l (𝓝 (f' x)) :=
  tendsto_lattice_between_real hf' ha hy <|
    (ha.eventually eventually_mem_nhdsWithin).mono fun i hai ↦
      exists_slope_eq_deriv_real hf (y i) (a i) hai

private theorem tendsto_secondDiff_lattice_real {u u' u'' : ℝ → ℝ} {x : ℝ}
    (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : ∀ y, HasDerivAt u' (u'' y) y)
    (hu'' : ContinuousAt u'' x) {ι : Type*} {l : Filter ι} {a y : ι → ℝ}
    (ha : Tendsto a l (𝓝[≠] 0)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i ↦ (u (y i + a i) - 2 * u (y i) + u (y i - a i)) / a i ^ 2) l (𝓝 (u'' x)) := by
  refine tendsto_lattice_between_real hu'' ha hy
    ((ha.eventually eventually_mem_nhdsWithin).mono fun i hai ↦ ?_)
  obtain ⟨c, hc, havg⟩ := exists_secondDiff_avg_slope_real hu (y i) (a i) hai
  obtain ⟨η, hη, hs⟩ := exists_hasDerivAt_eq_slope u' u'' (by linarith [hc.1] : y i - c < y i + c)
    (fun z _ ↦ (hu' z).continuousAt.continuousWithinAt) (fun z _ ↦ hu' z)
  exact ⟨η, abs_le.2 ⟨by linarith [hη.1, hc.2], by linarith [hη.2, hc.2]⟩,
    by rw [havg, hs, show y i + c - (y i - c) = 2 * c by ring]⟩

/-- Lattice forward-difference limit `(u ((n + 1) a) - u (n a)) / a → u' x` when `n * a → x` and
`a → 0` (`a ≠ 0`). -/
theorem tendsto_forwardDiff_lattice {ι : Type*} {l : Filter ι} {u u' : ℝ → ℂ} {x : ℝ}
    (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : ContinuousAt u' x)
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[≠] 0)) {n : ι → ℤ}
    (hna : Tendsto (fun i ↦ (n i : ℝ) * a i) l (𝓝 x)) :
    Tendsto (fun i ↦
      (u (((n i + 1 : ℤ) : ℝ) * a i) - u ((n i : ℝ) * a i)) / (a i : ℂ)) l (𝓝 (u' x)) := by
  have hstep : ∀ i, ((n i + 1 : ℤ) : ℝ) * a i = (n i : ℝ) * a i + a i := fun i ↦ by
    push_cast; ring
  have hre := tendsto_slope_lattice_real (fun z ↦ hasDerivAt_re (hu z))
    (Complex.continuous_re.continuousAt.comp hu') ha hna
  have him := tendsto_slope_lattice_real (fun z ↦ hasDerivAt_im (hu z))
    (Complex.continuous_im.continuousAt.comp hu') ha hna
  exact tendsto_complex_of_re_im
    (hre.congr fun i ↦ by rw [Complex.div_ofReal_re, Complex.sub_re, hstep i])
    (him.congr fun i ↦ by rw [Complex.div_ofReal_im, Complex.sub_im, hstep i])

private theorem tendsto_secondDiff_hasDerivAt_real {u u' : ℝ → ℝ} {u'' x : ℝ}
    (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    Tendsto (fun a : ℝ ↦ (u (x + a) - 2 * u x + u (x - a)) / a ^ 2) (𝓝[≠] 0) (𝓝 u'') := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (hasDerivAt_iff_tendsto_slope_zero.1 hu') ε hε
  refine ⟨δ, hδ, fun {a} ha_ne ha_lt ↦ ?_⟩
  obtain ⟨c, hc, havg⟩ := exists_secondDiff_avg_slope_real hu x a ha_ne
  have hlt : c < δ := hc.2.trans (by simpa [Real.dist_eq] using ha_lt)
  have hpos : |c⁻¹ * (u' (x + c) - u' x) - u''| < ε := by
    simpa [Real.dist_eq, smul_eq_mul] using
      hball hc.1.ne' (by simpa [Real.dist_eq, abs_of_pos hc.1] using hlt)
  have hneg : |(-c)⁻¹ * (u' (x + -c) - u' x) - u''| < ε := by
    simpa [Real.dist_eq, smul_eq_mul] using
      hball (neg_ne_zero.2 hc.1.ne') (by simpa [Real.dist_eq, abs_neg, abs_of_pos hc.1] using hlt)
  have hrew : (u (x + a) - 2 * u x + u (x - a)) / a ^ 2 - u'' =
      ((c⁻¹ * (u' (x + c) - u' x) - u'') + ((-c)⁻¹ * (u' (x + -c) - u' x) - u'')) / 2 := by
    rw [havg]; rw [← sub_eq_add_neg]; field_simp [hc.1.ne']; ring
  rw [Real.dist_eq, hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le (c⁻¹ * (u' (x + c) - u' x) - u'') ((-c)⁻¹ * (u' (x + -c) - u' x) - u'')
  linarith

/-- Symmetric second difference limit `(u (x + a) - 2 u x + u (x - a)) / a ^ 2 → u'' x` as
`a → 0` (`a ≠ 0`). -/
theorem tendsto_secondDiff_hasDerivAt {u u' : ℝ → ℂ} {u'' : ℂ} {x : ℝ}
    (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    Tendsto (fun a : ℝ ↦ (u (x + a) - 2 * u x + u (x - a)) / (a : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 u'') :=
  tendsto_secondDiff_of_re_im
    (tendsto_secondDiff_hasDerivAt_real (fun y ↦ hasDerivAt_re (hu y)) (hasDerivAt_re hu'))
    (tendsto_secondDiff_hasDerivAt_real (fun y ↦ hasDerivAt_im (hu y)) (hasDerivAt_im hu'))

/-- Divergence finite-difference limit at `x`:
`(k (x + a) (u (x + a) - u x) - k x (u x - u (x - a))) / a ^ 2 → (k u')' x` via `HasDerivAt`. -/
theorem tendsto_discreteDiv_hasDerivAt {k : ℝ → ℝ} {k' x : ℝ} {u u' : ℝ → ℂ} {u'' : ℂ}
    (hk : HasDerivAt k k' x) (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    HasDerivAt (fun y ↦ (k y : ℂ) * u' y) ((k' : ℂ) * u' x + (k x : ℂ) * u'') x ∧
    Tendsto (fun a : ℝ ↦
      ((k (x + a) : ℂ) * (u (x + a) - u x) - (k x : ℂ) * (u x - u (x - a))) / (a : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 ((k' : ℂ) * u' x + (k x : ℂ) * u'')) := by
  refine ⟨hk.ofReal_comp.mul hu',
    (((tendsto_forwardDiff_hasDerivAt hk.ofReal_comp).mul
      (tendsto_forwardDiff_hasDerivAt (hu x))).add
        (tendsto_const_nhds.mul (tendsto_secondDiff_hasDerivAt hu hu'))).congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with a (ha : a ≠ 0)
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha; field_simp [hac]; ring

/-- Shifted divergence finite-difference limit (corresponding to `-stiffMatrix` on the lattice):
`(k x (u (x + a) - u x) - k (x - a) (u x - u (x - a))) / a ^ 2 → (k u')' x`. -/
theorem tendsto_discreteDiv_backward_hasDerivAt {k : ℝ → ℝ} {k' x : ℝ} {u u' : ℝ → ℂ} {u'' : ℂ}
    (hk : HasDerivAt k k' x) (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    Tendsto (fun a : ℝ ↦
      ((k x : ℂ) * (u (x + a) - u x) - (k (x - a) : ℂ) * (u x - u (x - a))) / (a : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 ((k' : ℂ) * u' x + (k x : ℂ) * u'')) := by
  refine (((tendsto_backwardDiff_hasDerivAt hk.ofReal_comp).mul
    (tendsto_backwardDiff_hasDerivAt (hu x))).add
      (tendsto_const_nhds.mul (tendsto_secondDiff_hasDerivAt hu hu'))).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with a (ha : a ≠ 0)
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha; field_simp [hac]; ring

/-- Lattice divergence limit `(k ((n + 1) a) (u ((n + 1) a) - u (n a)) - k (n a) (u (n a) -
u ((n - 1) a))) / a ^ 2 → (k u')' x` when `n * a → x` and `a → 0` (`a ≠ 0`). -/
theorem tendsto_discreteDiv_lattice {ι : Type*} {l : Filter ι} {k k' : ℝ → ℝ}
    {u u' u'' : ℝ → ℂ} {x : ℝ} (hk : ∀ y, HasDerivAt k (k' y) y) (hk' : ContinuousAt k' x)
    (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : ∀ y, HasDerivAt u' (u'' y) y)
    (hu'' : ContinuousAt u'' x) {a : ι → ℝ} (ha : Tendsto a l (𝓝[≠] 0)) {n : ι → ℤ}
    (hna : Tendsto (fun i ↦ (n i : ℝ) * a i) l (𝓝 x)) :
    Tendsto (fun i ↦
      ((k (((n i + 1 : ℤ) : ℝ) * a i) : ℂ) *
          (u (((n i + 1 : ℤ) : ℝ) * a i) - u ((n i : ℝ) * a i)) -
        (k ((n i : ℝ) * a i) : ℂ) *
          (u ((n i : ℝ) * a i) - u (((n i - 1 : ℤ) : ℝ) * a i))) / (a i : ℂ) ^ 2)
      l (𝓝 ((k' x : ℂ) * u' x + (k x : ℂ) * u'' x)) := by
  let y : ι → ℝ := fun i ↦ (n i : ℝ) * a i
  have hp : ∀ i, ((n i + 1 : ℤ) : ℝ) * a i = y i + a i := fun i ↦ by
    dsimp only [y]; push_cast; ring
  have hm : ∀ i, ((n i - 1 : ℤ) : ℝ) * a i = y i - a i := fun i ↦ by
    dsimp only [y]; push_cast; ring
  have hk_slope : Tendsto (fun i ↦ ((k (y i + a i) - k (y i) : ℝ) : ℂ) / (a i : ℂ)) l
      (𝓝 (k' x : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_slope_lattice_real hk hk' ha hna)).congr fun i ↦ by
        simp only [y, Function.comp_apply, Complex.ofReal_div]
  have hu_slope : Tendsto (fun i ↦ (u (y i + a i) - u (y i)) / (a i : ℂ)) l (𝓝 (u' x)) :=
    (tendsto_forwardDiff_lattice hu (hu' x).continuousAt ha hna).congr fun i ↦ by rw [hp i]
  have hk_lim : Tendsto (fun i ↦ (k (y i) : ℂ)) l (𝓝 (k x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((hk x).continuousAt.tendsto.comp hna)
  have hu_sec := tendsto_secondDiff_of_re_im (u := u) (a := a) (y := y)
    (tendsto_secondDiff_lattice_real (fun z ↦ hasDerivAt_re (hu z))
      (fun z ↦ hasDerivAt_re (hu' z)) (Complex.continuous_re.continuousAt.comp hu'') ha hna)
    (tendsto_secondDiff_lattice_real (fun z ↦ hasDerivAt_im (hu z))
      (fun z ↦ hasDerivAt_im (hu' z)) (Complex.continuous_im.continuousAt.comp hu'') ha hna)
  refine ((hk_slope.mul hu_slope).add (hk_lim.mul hu_sec)).congr' ?_
  filter_upwards [ha.eventually eventually_mem_nhdsWithin] with i (hai : a i ≠ 0)
  have hac : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hai
  rw [hp i, hm i]; dsimp only [y]; rw [Complex.ofReal_sub]; field_simp [hac]; ring

/-- First-order `τ`-derivative of `reducedMonodromy m k` at `τ = 0`. -/
theorem hasDerivAt_reducedMonodromy_zero {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) :
    HasDerivAt (fun τ ↦ reducedMonodromy m k τ) (chainMatrix (m 0) (k 0)) 0 := by
  have h := hasDerivAt_chainFund hm hk hm0 0
  rw [chainFund_zero, Matrix.mul_one] at h; simpa only [reducedMonodromy_def] using h

/-- Difference-quotient convergence `(𝐦(τ) - I) / τ → A(0)` as `τ → 0` (`τ ≠ 0`). -/
theorem tendsto_reducedMonodromy_sub_one_div {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ • (reducedMonodromy m k τ - 1)) (𝓝[≠] 0)
      (𝓝 (chainMatrix (m 0) (k 0))) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_reducedMonodromy_zero hm hk hm0)).congr' (Eventually.of_forall fun τ ↦ ?_)
  dsimp only; simp only [zero_add, reducedMonodromy_def, chainFund_zero]

/-- Equivalence between `(𝐒ᵀ 𝐦)_ℂ φ = μ φ` and `𝐦_ℂ φ = μ 𝐒_ℂ φ`. -/
theorem reducedMonodromy_eq_eigen_iff {N : ℕ} [NeZero N] (m k : ℝ → Fin N → ℝ) (τ : ℝ)
    (φ : Fin N ⊕ Fin N → ℂ) (μ : ℂ) :
    (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ = μ • φ ↔
      (reducedMonodromy m k τ).map Complex.ofReal *ᵥ φ =
        μ • ((phaseShift N).map Complex.ofReal *ᵥ φ) := by
  have h1 : (phaseShift N).map Complex.ofReal * (phaseShift N)ᵀ.map Complex.ofReal = 1 := by
    rw [← matrix_map_ofReal_mul, phaseShift_mul_transpose]
    exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  have h2 : (phaseShift N)ᵀ.map Complex.ofReal * (phaseShift N).map Complex.ofReal = 1 := by
    rw [← matrix_map_ofReal_mul, phaseShift_transpose_mul]
    exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  constructor <;> intro h
  · have hm := congrArg ((phaseShift N).map Complex.ofReal *ᵥ ·) h
    rwa [shiftedReducedMonodromy_def, matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_smul] at hm
  · have hm := congrArg ((phaseShift N)ᵀ.map Complex.ofReal *ᵥ ·) h
    rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec,
      ← matrix_map_ofReal_mul, ← shiftedReducedMonodromy_def] at hm

/-- Exact `O(τ^2)` algebraic remainder identity for `(I + τ A) φ - (1 - i τ Ω) (I + c τ D) φ`. -/
theorem firstOrder_eigenvalue_mulVec_sub {α : Type*} [Fintype α] [DecidableEq α]
    (A D : Matrix α α ℂ) (φ : α → ℂ) (τ c : ℝ) (Ω : ℂ) :
    (1 + (τ : ℂ) • A) *ᵥ φ - (1 - Complex.I * (τ : ℂ) * Ω) • ((1 + (c * τ : ℂ) • D) *ᵥ φ) =
      (τ : ℂ) • (A *ᵥ φ - ((-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ))) +
        (τ : ℂ) ^ 2 • ((Complex.I * (c : ℂ) * Ω) • (D *ᵥ φ)) := by
  ext i; simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- First-order eigenvalue expansion (, lines 546--552). -/
theorem firstOrder_eigenvalue_expansion_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A D : Matrix α α ℂ) (φ : α → ℂ) {τ : ℝ} (hτ : τ ≠ 0) (c : ℝ) (Ω : ℂ) :
    (1 + (τ : ℂ) • A) *ᵥ φ = (1 - Complex.I * (τ : ℂ) * Ω) • ((1 + (c * τ : ℂ) • D) *ᵥ φ) ↔
      A *ᵥ φ = (-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ) +
        (τ : ℂ) • ((-Complex.I * (c : ℂ) * Ω) • (D *ᵥ φ)) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  have hid := firstOrder_eigenvalue_mulVec_sub A D φ τ c Ω
  constructor <;> intro h
  · have h0 : (τ : ℂ) • (A *ᵥ φ - ((-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ))) +
        (τ : ℂ) ^ 2 • ((Complex.I * (c : ℂ) * Ω) • (D *ᵥ φ)) = 0 := by rw [← hid, h, sub_self]
    ext i; have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination mul_left_cancel₀ hτc (by linear_combination hi :
      (τ : ℂ) * ((A *ᵥ φ) i - ((-Complex.I * Ω) * φ i + (c : ℂ) * (D *ᵥ φ) i) +
        (τ : ℂ) * ((Complex.I * (c : ℂ) * Ω) * (D *ᵥ φ) i)) = (τ : ℂ) * 0)
  · apply sub_eq_zero.1; rw [hid, h]; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

private noncomputable def ofRealMatrixCLM (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α β ℝ →L[ℝ] Matrix α β ℂ where
  toFun A := A.map Complex.ofReal
  map_add' A B := by ext i j; simp
  map_smul' r A := by ext i j; simp [Complex.real_smul]
  cont := continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private noncomputable def mulVecCLM {α : Type*} [Fintype α] (φ : α → ℂ) :
    Matrix α α ℂ →L[ℝ] (α → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ φ
      map_add' := fun M N ↦ Matrix.add_mulVec M N φ
      map_smul' := fun r M ↦ by ext i; simp [Matrix.smul_mulVec, Pi.smul_apply, Complex.real_smul] }
    ‖φ‖ fun M ↦ by
      rw [mul_comm]
      exact Matrix.linfty_opNorm_mulVec M φ

/-- Complexified `τ`-derivative of `reducedMonodromy m k` at `τ = 0`. -/
theorem hasDerivAt_reducedMonodromy_map_zero {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ (reducedMonodromy m k τ).map Complex.ofReal)
      ((chainMatrix (m 0) (k 0)).map Complex.ofReal) 0 :=
  (ofRealMatrixCLM (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_reducedMonodromy_zero hm hk hm0)

/-- First-order `o(τ)` Taylor expansion `(𝐦(τ))_ℂ = I + τ A(0) + o(τ)` as `τ → 0`. -/
theorem reducedMonodromy_isLittleO_zero {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) :
    (fun τ : ℝ ↦ (reducedMonodromy m k τ).map Complex.ofReal -
      (1 + (τ : ℂ) • (chainMatrix (m 0) (k 0)).map Complex.ofReal)) =o[𝓝 0] (id : ℝ → ℝ) := by
  have h := hasDerivAt_iff_isLittleO.1 (hasDerivAt_reducedMonodromy_map_zero hm hk hm0)
  have h0 : (reducedMonodromy m k 0).map Complex.ofReal = 1 := by
    rw [reducedMonodromy_def, chainFund_zero]
    exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  refine h.congr (fun τ ↦ ?_) (fun τ ↦ ?_)
  · simp only [h0, sub_zero]; abel
  · simp [id_eq]

/-- General `HasDerivAt` first-order perturbation equivalence for `(M τ) φ - λ(τ) (S τ) φ = o(τ)`
as `τ → 0`: holds iff `A φ = -i Ω φ + c D φ`. -/
theorem firstOrder_operator_eigenvalue_isLittleO_iff {α : Type*} [Fintype α] [DecidableEq α]
    {M S : ℝ → Matrix α α ℂ} {lam : ℝ → ℂ} {A D : Matrix α α ℂ} (φ : α → ℂ) (c : ℝ) (Ω : ℂ)
    (hM0 : M 0 = 1) (hM : HasDerivAt M A 0) (hlam0 : lam 0 = 1)
    (hlam : HasDerivAt lam (-Complex.I * Ω) 0) (hS0 : S 0 = 1)
    (hS : HasDerivAt S ((c : ℂ) • D) 0) :
    (fun τ : ℝ ↦ M τ *ᵥ φ - lam τ • (S τ *ᵥ φ)) =o[𝓝 0] (id : ℝ → ℝ) ↔
      A *ᵥ φ = (-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ) := by
  let f : ℝ → (α → ℂ) := fun τ ↦ M τ *ᵥ φ - lam τ • (S τ *ᵥ φ)
  have hf0 : f 0 = 0 := by simp [f, hM0, hlam0, hS0]
  have hMv : HasDerivAt (fun τ ↦ M τ *ᵥ φ) (A *ᵥ φ) 0 :=
    (mulVecCLM φ).hasFDerivAt.comp_hasDerivAt 0 hM
  have hSv : HasDerivAt (fun τ ↦ S τ *ᵥ φ) (((c : ℂ) • D) *ᵥ φ) 0 :=
    (mulVecCLM φ).hasFDerivAt.comp_hasDerivAt 0 hS
  have hlamSv : HasDerivAt (fun τ ↦ lam τ • (S τ *ᵥ φ))
      ((-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ)) 0 := by
    have hcomp : ∀ i : α, HasDerivAt
        (fun τ ↦ (lam τ * (S τ *ᵥ φ) i) • Pi.single i (1 : ℂ))
        ((((-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ)) i) • Pi.single i (1 : ℂ)) 0 := fun i ↦ by
      have hSi : HasDerivAt (fun τ ↦ (S τ *ᵥ φ) i) ((((c : ℂ) • D) *ᵥ φ) i) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt 0
          hSv
      have hmul : HasDerivAt (fun τ ↦ lam τ * (S τ *ᵥ φ) i)
          (((-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ)) i) 0 :=
        (hlam.mul hSi).congr_deriv (by
          simp [hlam0, hS0, Matrix.one_mulVec, Matrix.smul_mulVec, add_comm])
      exact hmul.smul_const (Pi.single i (1 : ℂ) : α → ℂ)
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset α)) fun i _ ↦ hcomp i
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    · ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hf : HasDerivAt f (A *ᵥ φ - ((-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ))) 0 :=
    hMv.sub hlamSv
  constructor
  · intro ho
    have hf_zero : HasDerivAt f 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      refine ho.congr (fun τ ↦ ?_) (fun τ ↦ ?_)
      · simp [hf0, f]
      · simp [id_eq]
    exact sub_eq_zero.1 (hf.unique hf_zero)
  · intro heq
    have hf' : HasDerivAt f 0 0 := by rwa [sub_eq_zero.2 heq] at hf
    refine (hasDerivAt_iff_isLittleO.1 hf').congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · simp [hf0, f]
    · simp [id_eq]

/-- Non-modulated (`c = 0`) algebraic expansion (, line 556). -/
private theorem firstOrder_eigenvalue_expansion_static {α : Type*} [Fintype α] [DecidableEq α]
    (A D : Matrix α α ℂ) (φ : α → ℂ) {τ : ℝ} (hτ : τ ≠ 0) (Ω : ℂ) :
    (1 + (τ : ℂ) • A) *ᵥ φ = (1 - Complex.I * (τ : ℂ) * Ω) • ((1 + (0 * τ : ℂ) • D) *ᵥ φ) ↔
      A *ᵥ φ = (-Complex.I * Ω) • φ := by
  simpa using firstOrder_eigenvalue_expansion_iff A D φ hτ 0 Ω

/-- Continuum `τ → 0` equivalence for the first-order linearized eigenvalue residual (`o(τ)`
condition vs ), non-vacuous across nontrivial `c ≠ 0, Ω ≠ 0, D φ ≠ 0`. -/
theorem tendsto_firstOrder_eigenvalue_expansion {α : Type*} [Fintype α] [DecidableEq α]
    (A D : Matrix α α ℂ) (φ : α → ℂ) (c : ℝ) (Ω : ℂ) :
    (fun τ : ℝ ↦ (1 + (τ : ℂ) • A) *ᵥ φ -
      (1 - Complex.I * (τ : ℂ) * Ω) • ((1 + (c * τ : ℂ) • D) *ᵥ φ)) =o[𝓝 0] (id : ℝ → ℝ) ↔
      A *ᵥ φ = (-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ) := by
  have hlin (M₀ : Matrix α α ℂ) : HasDerivAt (fun τ : ℝ ↦ (1 : Matrix α α ℂ) + (τ : ℂ) • M₀)
      M₀ 0 := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    exact ((hasDerivAt_const (0 : ℝ) (1 : Matrix α α ℂ)).fun_add
      (hτ.smul_const M₀)).congr_deriv (by simp)
  have hlam : HasDerivAt (fun τ : ℝ ↦ 1 - Complex.I * (τ : ℂ) * Ω) (-Complex.I * Ω) 0 := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).fun_sub
      ((hτ.const_mul Complex.I).mul_const Ω)).congr_deriv (by ring)
  have hS : HasDerivAt (fun τ : ℝ ↦ (1 : Matrix α α ℂ) + (c * τ : ℂ) • D)
      ((c : ℂ) • D) 0 := by
    have hcτ : HasDerivAt (fun τ : ℝ ↦ (c * τ : ℝ)) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have hcτc : HasDerivAt (fun τ : ℝ ↦ ((c : ℂ) * (τ : ℂ))) (c : ℂ) 0 := by
      simpa only [Complex.ofReal_mul] using hcτ.ofReal_comp
    exact ((hasDerivAt_const (0 : ℝ) (1 : Matrix α α ℂ)).fun_add
      (hcτc.smul_const D)).congr_deriv (by simp)
  exact firstOrder_operator_eigenvalue_isLittleO_iff φ c Ω (by simp) (hlin A) (by simp) hlam
    (by simp) hS

/-- Nontrivial witness (`c ≠ 0 ∧ Ω ≠ 0 ∧ D *ᵥ φ ≠ 0`) for
`tendsto_firstOrder_eigenvalue_expansion`. -/
theorem firstOrder_eigenvalue_expansion_witness :
    ∃ (A D : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → ℂ) (c : ℝ) (Ω : ℂ),
      c ≠ 0 ∧ Ω ≠ 0 ∧ D *ᵥ φ ≠ 0 ∧
      ((fun τ : ℝ ↦ (1 + (τ : ℂ) • A) *ᵥ φ -
        (1 - Complex.I * (τ : ℂ) * Ω) • ((1 + (c * τ : ℂ) • D) *ᵥ φ)) =o[𝓝 0] (id : ℝ → ℝ) ∧
        A *ᵥ φ = (-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![-1, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℂ := ![![2 * Complex.I, 0], ![0, 2 * Complex.I]]
  let φ : Fin 2 → ℂ := ![1, Complex.I]
  refine ⟨A, D, φ, 1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    simp [D, φ, Matrix.mulVec, dotProduct] at this
  · have heq : A *ᵥ φ = (-Complex.I * 1) • φ + ((1 : ℝ) : ℂ) • (D *ᵥ φ) := by
      ext i; fin_cases i
      · simp [A, D, φ, Matrix.mulVec, dotProduct]; ring
      · simp [A, D, φ, Matrix.mulVec, dotProduct]
        ring_nf; simp [Complex.I_sq]; norm_num
    exact ⟨(tendsto_firstOrder_eigenvalue_expansion A D φ 1 1).2 heq, heq⟩

/-- **First-order reduced-monodromy eigenvalue expansion (, lines 546--552)**:
directly links `reducedMonodromy m k τ` as `τ → 0` (via `hasDerivAt_reducedMonodromy_map_zero`)
to the drift eigenvalue problem `A(0) φ = -i Ω φ + c D φ` with
`D = diag((discreteDiffMatrix N a)ᵀ)`. -/
theorem reducedMonodromy_firstOrder_eigen_iff {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0)
    (φ : Fin N ⊕ Fin N → ℂ) (a : ℝ) (c : ℝ) (Ω : ℂ) :
    let A := (chainMatrix (m 0) (k 0)).map Complex.ofReal
    let D := Matrix.fromBlocks ((discreteDiffMatrix N a).map Complex.ofReal)ᵀ 0 0
      ((discreteDiffMatrix N a).map Complex.ofReal)ᵀ
    (fun τ : ℝ ↦ (reducedMonodromy m k τ).map Complex.ofReal *ᵥ φ -
      (1 - Complex.I * (τ : ℂ) * Ω) • ((1 + (c * τ : ℂ) • D) *ᵥ φ)) =o[𝓝 0] (id : ℝ → ℝ) ↔
      A *ᵥ φ = (-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ) := by
  intro A D
  have hM0 : (reducedMonodromy m k 0).map Complex.ofReal = 1 := by
    rw [reducedMonodromy_def, chainFund_zero]
    exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  have hlam : HasDerivAt (fun τ : ℝ ↦ 1 - Complex.I * (τ : ℂ) * Ω) (-Complex.I * Ω) 0 := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).fun_sub
      ((hτ.const_mul Complex.I).mul_const Ω)).congr_deriv (by ring)
  have hS : HasDerivAt (fun τ : ℝ ↦ (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) +
      (c * τ : ℂ) • D) ((c : ℂ) • D) 0 := by
    have hcτ : HasDerivAt (fun τ : ℝ ↦ (c * τ : ℝ)) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have hcτc : HasDerivAt (fun τ : ℝ ↦ ((c : ℂ) * (τ : ℂ))) (c : ℂ) 0 := by
      simpa only [Complex.ofReal_mul] using hcτ.ofReal_comp
    exact ((hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)).fun_add
      (hcτc.smul_const D)).congr_deriv (by simp)
  exact firstOrder_operator_eigenvalue_isLittleO_iff φ c Ω hM0
    (hasDerivAt_reducedMonodromy_map_zero hm hk hm0) (by simp) hlam (by simp) hS

/-- Exact finite-`(a, τ)` residual identity linking `reducedMonodromy m k τ` and `phaseShift N`
(`c = a / τ`), exhibiting the `reducedMonodromy_isLittleO_zero` remainder, the
drift residual, and the `O(τ^2)` cross term. -/
theorem reducedMonodromy_phaseShift_residual_eq {N : ℕ} [NeZero N] (m k : ℝ → Fin N → ℝ)
    (φ : Fin N ⊕ Fin N → ℂ) {a τ : ℝ} (ha : a ≠ 0) (hτ : τ ≠ 0) (Ω : ℂ) :
    let A := (chainMatrix (m 0) (k 0)).map Complex.ofReal
    let D := Matrix.fromBlocks ((discreteDiffMatrix N a).map Complex.ofReal)ᵀ 0 0
      ((discreteDiffMatrix N a).map Complex.ofReal)ᵀ
    let c : ℝ := a / τ
    (reducedMonodromy m k τ).map Complex.ofReal *ᵥ φ -
        (1 - Complex.I * (τ : ℂ) * Ω) • ((phaseShift N).map Complex.ofReal *ᵥ φ) =
      ((reducedMonodromy m k τ).map Complex.ofReal - (1 + (τ : ℂ) • A)) *ᵥ φ +
        ((τ : ℂ) • (A *ᵥ φ - ((-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ))) +
          (τ : ℂ) ^ 2 • ((Complex.I * (c : ℂ) * Ω) • (D *ᵥ φ))) := by
  intro A D c
  have hS : (phaseShift N).map Complex.ofReal = 1 + (c * τ : ℂ) • D := by
    have hct : (c * τ : ℂ) = (a : ℂ) := by
      dsimp only [c]; push_cast; exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hτ)
    rw [hct, phaseShift_eq_one_add_smul_blockDiff_transpose N ha]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [D, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, apply_ite Complex.ofReal]
  rw [hS, ← firstOrder_eigenvalue_mulVec_sub A D φ τ c Ω, Matrix.sub_mulVec]
  abel

/-- Non-modulated (`c = 0`) first-order reduced-monodromy eigenvalue problem (,
line 556), directly equating the `o(τ)` residual of `reducedMonodromy m k τ` with
`A(0) φ = -i Ω φ`. -/
theorem reducedMonodromy_firstOrder_eigen_static_iff {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0)
    (φ : Fin N ⊕ Fin N → ℂ) (Ω : ℂ) :
    let A := (chainMatrix (m 0) (k 0)).map Complex.ofReal
    (fun τ : ℝ ↦ (reducedMonodromy m k τ).map Complex.ofReal *ᵥ φ -
      (1 - Complex.I * (τ : ℂ) * Ω) • φ) =o[𝓝 0] (id : ℝ → ℝ) ↔
      A *ᵥ φ = (-Complex.I * Ω) • φ := by
  intro A
  simpa using reducedMonodromy_firstOrder_eigen_iff hm hk hm0 φ 1 0 Ω

/-- Non-vacuity witness on a genuine `N = 2` positive chain for
`reducedMonodromy_firstOrder_eigen_iff` with `c ≠ 0 ∧ Ω ≠ 0 ∧ D *ᵥ φ ≠ 0`. -/
theorem reducedMonodromy_firstOrder_eigen_witness :
    ∃ (c : ℝ) (Ω : ℂ) (φ : Fin 2 ⊕ Fin 2 → ℂ),
      let m : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
      let k : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
      let A := (chainMatrix (m 0) (k 0)).map Complex.ofReal
      let D := Matrix.fromBlocks ((discreteDiffMatrix 2 1).map Complex.ofReal)ᵀ 0 0
        ((discreteDiffMatrix 2 1).map Complex.ofReal)ᵀ
      c ≠ 0 ∧ Ω ≠ 0 ∧ D *ᵥ φ ≠ 0 ∧
      ((fun τ : ℝ ↦ (reducedMonodromy m k τ).map Complex.ofReal *ᵥ φ -
        (1 - Complex.I * (τ : ℂ) * Ω) • ((1 + (c * τ : ℂ) • D) *ᵥ φ)) =o[𝓝 0] (id : ℝ → ℝ) ∧
        A *ᵥ φ = (-Complex.I * Ω) • φ + (c : ℂ) • (D *ᵥ φ)) := by
  let m : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
  let k : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
  let A := (chainMatrix (m 0) (k 0)).map Complex.ofReal
  let B : Matrix (Fin 2) (Fin 2) ℝ := (discreteDiffMatrix 2 1)ᵀ
  let D := Matrix.fromBlocks (B.map Complex.ofReal) 0 0 (B.map Complex.ofReal)
  let u₀ : Fin 2 → ℝ := ![1, -1]
  let u : Fin 2 → ℂ := fun i ↦ (u₀ i : ℂ)
  let Ω : ℂ := -2 + 2 * Complex.I
  let φ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim u ((2 * Complex.I) • u)
  have hofReal_mulVec : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      M.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) = fun i ↦ ((M *ᵥ v) i : ℂ) := by
    intro M v; ext i; simp [Matrix.mulVec, dotProduct]
  have hBu : B *ᵥ u₀ = (-2 : ℝ) • u₀ := by
    ext i; dsimp only [B]; rw [discreteDiffMatrix_transpose_mulVec_apply]
    fin_cases i <;> simp [u₀] <;> norm_num
  have hKu : stiffMatrix (k 0) *ᵥ u₀ = (4 : ℝ) • u₀ := by
    ext i; rw [stiffMatrix_mulVec_apply]
    fin_cases i <;> simp [k, u₀] <;> norm_num
  have hBuC : B.map Complex.ofReal *ᵥ u = (-2 : ℂ) • u := by
    rw [hofReal_mulVec, hBu]; ext i; simp [u]
  have hKuC : (stiffMatrix (k 0)).map Complex.ofReal *ᵥ u = (4 : ℂ) • u := by
    rw [hofReal_mulVec, hKu]; ext i; simp [u]
  have helim1 : ∀ (a b : Fin 2 → ℂ), Sum.elim a b ∘ Sum.inl = a := fun _ _ ↦ rfl
  have helim2 : ∀ (a b : Fin 2 → ℂ), Sum.elim a b ∘ Sum.inr = b := fun _ _ ↦ rfl
  have hM1 : (massMatrix (m 0))⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [massMatrix_inv_eq_diagonal (fun _ ↦ one_ne_zero)]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hD_mul : D *ᵥ φ = Sum.elim ((-2 : ℂ) • u) ((2 * Complex.I) • ((-2 : ℂ) • u)) := by
    dsimp only [D, φ]
    rw [Matrix.fromBlocks_mulVec, helim1, helim2]
    simp only [Matrix.mulVec_smul, Matrix.zero_mulVec, smul_zero, add_zero, zero_add, hBuC]
  have hA_mul : A *ᵥ φ = Sum.elim ((2 * Complex.I) • u) (-((4 : ℂ) • u)) := by
    have hA_blocks : A = Matrix.fromBlocks 0 1 (-((stiffMatrix (k 0)).map Complex.ofReal)) 0 := by
      dsimp only [A]
      rw [chainMatrix_eq_fromBlocks, hM1, Matrix.fromBlocks_map]
      simp [Matrix.map_zero, Matrix.map_one, Matrix.map_neg]
    dsimp only [φ]
    rw [hA_blocks, Matrix.fromBlocks_mulVec, helim1, helim2]
    simp only [Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, add_zero, zero_add, hKuC]
  have hΩ : Ω ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [Ω] at this
  have hD : D *ᵥ φ ≠ 0 := by
    intro h0
    have hL := congrFun h0 (Sum.inl 0)
    rw [hD_mul] at hL
    simp [u, u₀] at hL
  have heq : A *ᵥ φ = (-Complex.I * Ω) • φ + ((1 : ℝ) : ℂ) • (D *ᵥ φ) := by
    rw [hA_mul, hD_mul]
    ext x
    rcases x with i | i <;> simp [φ, Ω] <;> ring_nf <;> simp [Complex.I_sq]
  have hD_eq : Matrix.fromBlocks ((discreteDiffMatrix 2 1).map Complex.ofReal)ᵀ 0 0
      ((discreteDiffMatrix 2 1).map Complex.ofReal)ᵀ = D := by
    dsimp only [D, B]; rw [Matrix.transpose_map]
  refine ⟨1, Ω, φ, one_ne_zero, hΩ, hD, ?_, ?_⟩
  · rw [hD_eq]
    exact (reducedMonodromy_firstOrder_eigen_iff continuous_const continuous_const
      (fun _ _ ↦ one_ne_zero) φ 1 1 Ω).2 heq
  · rw [hD_eq]; exact heq

end ContinuumLimit

/-! ### Section 4.2: Spatial ODEs and 1D Modulated Wave PDE Equivalence -/

section SpatialAndWavePDE

/-- Spatial ODE system of the progressively modulated continuum (`lines 574--578`):
`p / ρ = -i Ω u - c u'` and `(k u')' = -i Ω p - c p'`. -/
def IsSpatialModSol (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (u p : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ p x ∧
    p x / (ρ x : ℂ) = -Complex.I * Ω * u x - (c : ℂ) * deriv u x ∧
    HasDerivAt (fun y ↦ (k y : ℂ) * deriv u y) (-Complex.I * Ω * p x - (c : ℂ) * deriv p x) x

theorem isSpatialModSol_def (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (u p : ℝ → ℂ) :
    IsSpatialModSol k ρ c Ω u p = ∀ x : ℝ, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ p x ∧
      p x / (ρ x : ℂ) = -Complex.I * Ω * u x - (c : ℂ) * deriv u x ∧
      HasDerivAt (fun y ↦ (k y : ℂ) * deriv u y)
        (-Complex.I * Ω * p x - (c : ℂ) * deriv p x) x := by rfl

@[simp, grind =] theorem isSpatialModSol_iff (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (u p : ℝ → ℂ) :
    IsSpatialModSol k ρ c Ω u p ↔ ∀ x : ℝ, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ p x ∧
      p x / (ρ x : ℂ) = -Complex.I * Ω * u x - (c : ℂ) * deriv u x ∧
      HasDerivAt (fun y ↦ (k y : ℂ) * deriv u y)
        (-Complex.I * Ω * p x - (c : ℂ) * deriv p x) x := by rfl

/-- Progressive traveling-wave ansatz (, `lines 580--583`):
`f(x, t) = f₀(x - c t) exp(-i Ω t)`. -/
def progWaveAnsatz (c : ℝ) (Ω : ℂ) (f : ℝ → ℂ) (x t : ℝ) : ℂ :=
  f (x - c * t) * Complex.exp (-Complex.I * Ω * t)

theorem progWaveAnsatz_def (c : ℝ) (Ω : ℂ) (f : ℝ → ℂ) :
    progWaveAnsatz c Ω f = fun x t ↦ f (x - c * t) * Complex.exp (-Complex.I * Ω * t) := by rfl

@[simp, grind =] theorem progWaveAnsatz_apply (c : ℝ) (Ω : ℂ) (f : ℝ → ℂ) (x t : ℝ) :
    progWaveAnsatz c Ω f x t = f (x - c * t) * Complex.exp (-Complex.I * Ω * t) := by rfl

/-- Time-dependent 1D progressively modulated wave PDE (`lines 574--583`). -/
def IsWavePDESol (k ρ : ℝ → ℝ) (c : ℝ) (U P : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ U y t) x ∧ DifferentiableAt ℝ (fun y ↦ P y t) x ∧
    HasDerivAt (fun s ↦ U x s) (P x t / (ρ (x - c * t) : ℂ)) t ∧
    DifferentiableAt ℝ (fun s ↦ P x s) t ∧
    HasDerivAt (fun y ↦ (k (y - c * t) : ℂ) * deriv (fun z ↦ U z t) y)
      (deriv (fun s ↦ P x s) t) x

theorem isWavePDESol_def (k ρ : ℝ → ℝ) (c : ℝ) (U P : ℝ → ℝ → ℂ) :
    IsWavePDESol k ρ c U P = ∀ x t : ℝ,
      DifferentiableAt ℝ (fun y ↦ U y t) x ∧ DifferentiableAt ℝ (fun y ↦ P y t) x ∧
      HasDerivAt (fun s ↦ U x s) (P x t / (ρ (x - c * t) : ℂ)) t ∧
      DifferentiableAt ℝ (fun s ↦ P x s) t ∧
      HasDerivAt (fun y ↦ (k (y - c * t) : ℂ) * deriv (fun z ↦ U z t) y)
        (deriv (fun s ↦ P x s) t) x := by rfl

@[simp, grind =] theorem isWavePDESol_iff (k ρ : ℝ → ℝ) (c : ℝ) (U P : ℝ → ℝ → ℂ) :
    IsWavePDESol k ρ c U P ↔ ∀ x t : ℝ,
      DifferentiableAt ℝ (fun y ↦ U y t) x ∧ DifferentiableAt ℝ (fun y ↦ P y t) x ∧
      HasDerivAt (fun s ↦ U x s) (P x t / (ρ (x - c * t) : ℂ)) t ∧
      DifferentiableAt ℝ (fun s ↦ P x s) t ∧
      HasDerivAt (fun y ↦ (k (y - c * t) : ℂ) * deriv (fun z ↦ U z t) y)
        (deriv (fun s ↦ P x s) t) x := by rfl

private theorem hasDerivAt_progWaveAnsatz_t {c : ℝ} {Ω : ℂ} {f : ℝ → ℂ} {x t : ℝ}
    (hf : DifferentiableAt ℝ f (x - c * t)) :
    HasDerivAt (fun s ↦ progWaveAnsatz c Ω f x s)
      ((-(c : ℂ) * deriv f (x - c * t) - Complex.I * Ω * f (x - c * t)) *
        Complex.exp (-Complex.I * Ω * (t : ℂ))) t := by
  have hcomp : HasDerivAt (fun s ↦ f (x - c * s)) (-(c : ℂ) * deriv f (x - c * t)) t := by
    simpa only [Function.comp_def, id_eq, zero_sub, Complex.real_smul, Complex.ofReal_neg,
      mul_one, neg_mul] using
      (hf.hasDerivAt.scomp t ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)))
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * Ω * (s : ℂ)))
      ((-Complex.I * Ω) * Complex.exp (-Complex.I * Ω * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * Ω * (s : ℂ)) (-Complex.I * Ω) t := by
      simpa only [Complex.ofReal_one, mul_one, id_eq] using
        (hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * Ω)
    simpa only [mul_comm] using hlin.cexp
  simpa only [progWaveAnsatz_def] using (hcomp.fun_mul hexp).congr_deriv (by ring)

private theorem differentiableAt_comp_sub_mul_iff {f : ℝ → ℂ} {C : ℂ} (hC : C ≠ 0) (y d : ℝ) :
    DifferentiableAt ℝ (fun z ↦ f (z - d) * C) y ↔ DifferentiableAt ℝ f (y - d) := by
  constructor <;> intro h
  · have h1 := (h.hasDerivAt.scomp_of_eq (y - d) ((hasDerivAt_id (y - d)).fun_add
      (hasDerivAt_const (y - d) d)) (by simp [id_eq])).mul_const C⁻¹
    exact (by simpa only [Function.comp_def, id_eq, add_sub_cancel_right, add_zero, one_smul,
      mul_assoc, mul_inv_cancel₀ hC, mul_one] using h1 :
        HasDerivAt f (deriv (fun z ↦ f (z - d) * C) y * C⁻¹) (y - d)).differentiableAt
  · exact (by simpa only [Function.comp_def, id_eq, sub_zero, one_smul] using
      (h.hasDerivAt.scomp y
        ((hasDerivAt_id y).fun_sub (hasDerivAt_const y d))).mul_const C :
        HasDerivAt (fun z ↦ f (z - d) * C) (deriv f (y - d) * C) y).differentiableAt

/-- **Exact PDE-to-spatial-ODE equivalence (, `lines 572--583`)**:
`(U, P)` formed by `progWaveAnsatz c Ω` solves `IsWavePDESol` iff `(u, p)` solves
`IsSpatialModSol`. -/
theorem isWavePDESol_progWaveAnsatz_iff (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (u p : ℝ → ℂ) :
    IsWavePDESol k ρ c (progWaveAnsatz c Ω u) (progWaveAnsatz c Ω p) ↔
      IsSpatialModSol k ρ c Ω u p := by
  constructor
  · intro hpde y; have h0 := hpde y 0
    have hE0 : Complex.exp (-Complex.I * Ω * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hu_diff : DifferentiableAt ℝ u y := by
      simpa only [progWaveAnsatz_apply, mul_zero, sub_zero, hE0, mul_one] using h0.1
    have hp_diff : DifferentiableAt ℝ p y := by
      simpa only [progWaveAnsatz_apply, mul_zero, sub_zero, hE0, mul_one] using h0.2.1
    have hud := hasDerivAt_progWaveAnsatz_t (c := c) (Ω := Ω) (f := u) (x := y) (t := 0)
      (by simpa only [mul_zero, sub_zero] using hu_diff)
    have hvel : p y / (ρ y : ℂ) = -Complex.I * Ω * u y - (c : ℂ) * deriv u y := by
      have heq := hud.unique (by simpa only [progWaveAnsatz_apply, mul_zero, sub_zero, hE0,
        mul_one] using h0.2.2.1)
      simp only [mul_zero, sub_zero, hE0, mul_one] at heq; linear_combination -heq
    have hpd := hasDerivAt_progWaveAnsatz_t (c := c) (Ω := Ω) (f := p) (x := y) (t := 0)
      (by simpa only [mul_zero, sub_zero] using hp_diff)
    have hderiv_U0 : (fun z ↦ (k (z - c * (0 : ℝ)) : ℂ) *
        deriv (fun w ↦ progWaveAnsatz c Ω u w 0) z) = fun z ↦ (k z : ℂ) * deriv u z := by
      ext z; simp [progWaveAnsatz_apply, mul_zero, sub_zero]
    have hk_div : HasDerivAt (fun z ↦ (k z : ℂ) * deriv u z)
        (-Complex.I * Ω * p y - (c : ℂ) * deriv p y) y := by
      have h5 := h0.2.2.2.2; rw [hderiv_U0, hpd.deriv] at h5
      simp only [mul_zero, sub_zero, hE0, mul_one] at h5; exact h5.congr_deriv (by ring)
    exact ⟨hu_diff, hp_diff, hvel, hk_div⟩
  · intro hsp x t
    have hEne := Complex.exp_ne_zero (-Complex.I * Ω * (t : ℂ))
    have hu_x := (differentiableAt_comp_sub_mul_iff hEne x (c * t)).2 (hsp (x - c * t)).1
    have hp_x := (differentiableAt_comp_sub_mul_iff hEne x (c * t)).2 (hsp (x - c * t)).2.1
    have hdt_u : HasDerivAt (fun s ↦ progWaveAnsatz c Ω u x s)
        (progWaveAnsatz c Ω p x t / (ρ (x - c * t) : ℂ)) t := by
      refine (hasDerivAt_progWaveAnsatz_t (c := c) (Ω := Ω) (f := u) (x := x) (t := t)
        (hsp (x - c * t)).1).congr_deriv ?_
      rw [progWaveAnsatz_apply, mul_div_right_comm, (hsp (x - c * t)).2.2.1]; ring
    have hdt_p := hasDerivAt_progWaveAnsatz_t (c := c) (Ω := Ω) (f := p) (x := x) (t := t)
      (hsp (x - c * t)).2.1
    have hderiv_U : (fun y ↦ (k (y - c * t) : ℂ) * deriv (fun z ↦ progWaveAnsatz c Ω u z t) y) =
        fun y ↦ ((k (y - c * t) : ℂ) * deriv u (y - c * t)) *
          Complex.exp (-Complex.I * Ω * (t : ℂ)) := funext fun y ↦ by
      have hcomp : HasDerivAt (fun z ↦ progWaveAnsatz c Ω u z t)
          (deriv u (y - c * t) * Complex.exp (-Complex.I * Ω * (t : ℂ))) y := by
        simpa only [progWaveAnsatz_def, Function.comp_def, id_eq, sub_zero, one_smul] using
          ((hsp (y - c * t)).1.hasDerivAt.scomp y
            ((hasDerivAt_id y).fun_sub (hasDerivAt_const y (c * t)))).mul_const
            (Complex.exp (-Complex.I * Ω * (t : ℂ)))
      rw [hcomp.deriv]; ring
    have hdiv_x : HasDerivAt (fun y ↦ (k (y - c * t) : ℂ) *
        deriv (fun z ↦ progWaveAnsatz c Ω u z t) y) (deriv (fun s ↦ progWaveAnsatz c Ω p x s) t)
        x := by
      rw [hderiv_U, hdt_p.deriv]
      simpa only [Function.comp_def, id_eq, sub_zero, one_smul] using
        (((hsp (x - c * t)).2.2.2.scomp x
          ((hasDerivAt_id x).fun_sub (hasDerivAt_const x (c * t)))).mul_const
          (Complex.exp (-Complex.I * Ω * (t : ℂ)))).congr_deriv
            (by simp only [sub_zero, one_smul]; ring)
    exact ⟨hu_x, hp_x, hdt_u, hdt_p.differentiableAt, hdiv_x⟩

end SpatialAndWavePDE

end

end Papers.arxiv_2211_06294
