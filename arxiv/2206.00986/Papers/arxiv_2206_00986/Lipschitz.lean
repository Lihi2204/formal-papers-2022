module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2206_00986.BanachAlgebra
public import Papers.arxiv_2206_00986.ConstantOnLines
public import Papers.arxiv_2206_00986.ConvexJoin
public import Papers.arxiv_2206_00986.Differentiable
public import Papers.arxiv_2206_00986.Subalgebras
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lipschitz Functions, Variation Constant Bounds, and Ashton's Dyadic Sawtooth

Lipschitz functions on planar sets (`arXiv:2206.00986v1`, Section 3.2):
the variation-constant inequalities (`Vsigma-bounds`) for $C_\sigma = \mathrm{var}(\zeta, \sigma)$
and sharpness of both bounds (on $\mathbb{R}$ and on $\{0, 1, i, 1 + i\}$), the commutative
Banach $\mathbb{C}$-algebra structure on $\mathrm{Lip}(\sigma)$ (`PlanarLip σ`), the bounded
algebra embedding $\mathrm{Lip}(\sigma) \hookrightarrow BV(\sigma)$ and its convergence
criterion for $AC(\sigma)$, the slice-variation limit lemma (`ac-var-lim`) on $[0, 1]^2$, and
Ashton's dyadic sawtooth function in $\mathrm{Lip}([0, 1]^2) \setminus AC([0, 1]^2)$ with a
Euclidean Lipschitz-ratio counterexample showing $L(f) > 1$.

## Main declarations

* `max_diam_re_im_le_diam`, `diam_le_variation_coordId`, `variation_coordId_le_add`,
  `variation_coordRe_le_diam_re`, `variation_coordIm_le_diam_im`, `variation_coordId_bounds`,
  `variationConstant_bounds`:
  variation-constant inequality chain (`Vsigma-bounds`) in `ℝ` and `ℝ≥0∞`.
* `variation_coordId_eq_diam_of_im_eq_zero`, `squareFourSet`, `variation_coordId_squareFourSet`:
  sharpness of both bounds of `Vsigma-bounds`.
* `PlanarLip.instCommRing`, `PlanarLip.instNormedCommRing`, `PlanarLip.instNormedAlgebraComplex`,
  `PlanarLip.instNormOneClass`, `PlanarLip.instCompleteSpace`, `PlanarLip.toPlanarBVAlgHom`,
  `PlanarLip.toPlanarBVCLM`, `PlanarLip.norm_toPlanarBVCLM_le`,
  `PlanarLip.toPlanarBV_mem_planarAC_of_tendsto`:
  Banach $\mathbb{C}$-algebra structure on `PlanarLip σ`, bounded embedding into `PlanarBV σ`,
  and the `Lip`-convergence criterion for `planarAC σ`.
* `horizSlice`, `horizSlice_subset`, `tendsto_variation_horizSlice_of_mem_planarAC`,
  `tendsto_variation_horizSlice_subtype_of_mem_planarAC`:
  the horizontal-slice variation limit lemma (`ac-var-lim`) on $[0, 1]^2$.
* `sawtoothWave`, `dyadicSawtooth`, `memPlanarLip_dyadicSawtooth`, `dyadicSawtoothLip`,
  `dyadicSawtoothBV`, `dyadicSawtooth_lip_ratio_gt_one`, `one_lt_lipConst_dyadicSawtoothLip`,
  `variation_dyadicSawtooth_slice_pow`, `variation_dyadicSawtooth_slice_zero`,
  `dyadicSawtoothBV_not_mem_planarAC`:
  Ashton's dyadic sawtooth function in $\mathrm{Lip}([0, 1]^2) \setminus AC([0, 1]^2)$ and the
  counterexample to the Euclidean claim $L(f) = 1$.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`, Section 3.2):
  * `Vsigma-bounds` and sharpness: `variation_coordId_bounds`, `variationConstant_bounds`,
    `variation_coordId_eq_diam_of_im_eq_zero`, `variation_coordId_squareFourSet`.
  * Banach algebra $\mathrm{Lip}(\sigma)$, `Lip-fns`, and convergence criterion:
    `PlanarLip.instCompleteSpace`, `PlanarLip.toPlanarBVCLM`,
    `PlanarLip.toPlanarBV_mem_planarAC_of_tendsto`.
  * `ac-var-lim`: `tendsto_variation_horizSlice_of_mem_planarAC`.
  * Ashton's dyadic sawtooth example: `dyadicSawtooth`, `dyadicSawtoothBV_not_mem_planarAC`.

## Formalization Notes

* Section 3.2, Ashton's dyadic sawtooth example (`arXiv:2206.00986v1`): the source states that the
  dyadic sawtooth function $f$ on $[0, 1]^2$ has Euclidean Lipschitz constant $L(f) = 1$. In fact
  $f$ is $1$-Lipschitz in each coordinate separately (so $L(f) \le \sqrt{2}$), whereas at
  $z_1 = \frac{1}{2} + i$ and $z_2 = \frac{3}{8} + \frac{7}{8} i$ one has
  $|f(z_1) - f(z_2)| / |z_1 - z_2| = \frac{3}{2\sqrt{2}} > 1$ (`dyadicSawtooth_lip_ratio_gt_one`,
  `one_lt_lipConst_dyadicSawtoothLip`). The conclusion $f \in \mathrm{Lip}([0, 1]^2) \setminus
  AC([0, 1]^2)$ remains valid.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

private lemma coe_nnnorm_eq_ofReal_norm (w : ℂ) : (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖w‖ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)]; rfl

/-! ### Variation-constant bounds (`Vsigma-bounds`) and sharpness -/

private lemma eVariationOn_ofReal_le_ofReal_diam {s : Set ℝ} (hs : Bornology.IsBounded s) :
    eVariationOn (Complex.ofReal : ℝ → ℂ) s ≤ ENNReal.ofReal (Metric.diam s) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hsum : (∑ i ∈ Finset.range n, edist ((u (i + 1) : ℝ) : ℂ) ((u i : ℝ) : ℂ)) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hu (Nat.le_succ i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))]
  rw [hsum, Finset.sum_range_sub u]
  refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
  rw [← Real.dist_eq]; exact Metric.dist_le_diam_of_mem hs (hus n) (hus 0)

/-- The diameters of the real and imaginary projections of a bounded planar set `σ` are bounded
above by `Metric.diam σ`. -/
theorem max_diam_re_im_le_diam {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    max (Metric.diam (Complex.re '' σ)) (Metric.diam (Complex.im '' σ)) ≤ Metric.diam σ :=
  max_le
    (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun _ ⟨z, hz, hzr⟩ _ ⟨w, hw, hwr⟩ ↦ by
      rw [← hzr, ← hwr, Real.dist_eq, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        (dist_eq_norm z w ▸ Metric.dist_le_diam_of_mem hσ hz hw))
    (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun _ ⟨z, hz, hzr⟩ _ ⟨w, hw, hwr⟩ ↦ by
      rw [← hzr, ← hwr, Real.dist_eq, ← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans
        (dist_eq_norm z w ▸ Metric.dist_le_diam_of_mem hσ hz hw))

/-- The diameter of a bounded planar set `σ` is bounded above by `var(ζ, σ)`. -/
theorem diam_le_variation_coordId {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    Metric.diam σ ≤ (coordId σ hσ).variation := by
  refine Metric.diam_le_of_forall_dist_le (coordId σ hσ).variation_nonneg fun x hx y hy ↦ ?_
  let S : List σ := [⟨x, hx⟩, ⟨y, hy⟩]
  have hcvar : cvar (coordId σ hσ) S = dist x y := by
    simp [cvar_def, S, ← dist_eq_norm, dist_comm]
  have hle := (coordId σ hσ).cvar_div_vf_le_variation (List.cons_ne_nil ⟨x, hx⟩ [⟨y, hy⟩])
  rwa [hcvar, show vf (S.map Subtype.val) = 1 from vf_pair x y, Nat.cast_one, div_one] at hle

/-- Subadditivity bound `var(ζ, σ) ≤ var(p_x, σ) + var(p_y, σ)`. -/
theorem variation_coordId_le_add {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    (coordId σ hσ).variation ≤ (coordRe σ hσ).variation + (coordIm σ hσ).variation := by
  have hadd := PlanarBV.variation_add_le (coordRe σ hσ) (Complex.I • coordIm σ hσ)
  rwa [PlanarBV.variation_smul, Complex.norm_I, one_mul] at hadd

/-- Real-coordinate variation bound `var(p_x, σ) ≤ diam(re '' σ)`. -/
theorem variation_coordRe_le_diam_re {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    (coordRe σ hσ).variation ≤ Metric.diam (Complex.re '' σ) := by
  let u : PlanarBV (realProjSet σ) := coordRe (realProjSet σ) (isBounded_realProjSet hσ)
  have heq : coordRe σ hσ = PlanarBV.extRealAxis σ u := by
    ext z; change ((z : ℂ).re : ℂ) = u ⟨((z : ℂ).re : ℂ), ⟨(z : ℂ).re, ⟨z.1, z.2, rfl⟩, rfl⟩⟩
    rw [coordRe_apply, Complex.ofReal_re]
  have hre_bdd : Bornology.IsBounded (Complex.re '' σ) := by
    obtain ⟨R, hR⟩ := hσ.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun _ ⟨z, hz, hzr⟩ ↦ ?_
    rw [← hzr, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp (hR hz))
  have hle₂ : u.variation ≤ Metric.diam (Complex.re '' σ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff Metric.diam_nonneg, u.ofReal_variation]
    change ePlanarVar (σ := Complex.ofReal '' (Complex.re '' σ)) (fun z ↦ ((z.1.re : ℝ) : ℂ)) ≤ _
    rw [ePlanarVar_ofReal_image_re_eq_eVariationOn]
    exact eVariationOn_ofReal_le_ofReal_diam hre_bdd
  exact (heq ▸ PlanarBV.variation_extRealAxis_le σ u).trans hle₂

/-- Imaginary-coordinate variation bound `var(p_y, σ) ≤ diam(im '' σ)`. -/
theorem variation_coordIm_le_diam_im {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    (coordIm σ hσ).variation ≤ Metric.diam (Complex.im '' σ) := by
  let ϕ : ℂ ≃ᵃ[ℝ] ℂ := complexAffineEquiv (α := -Complex.I) (by simp) 0
  have hϕ_bdd : Bornology.IsBounded (ϕ '' σ) := isBounded_image_affineEquiv ϕ hσ
  have hϕ_re : ∀ z : ℂ, (ϕ z).re = z.im := fun z ↦ by simp [ϕ, complexAffineEquiv_apply]
  have h_eq : PlanarBV.affineCongr ϕ σ (coordIm σ hσ) = coordRe (ϕ '' σ) hϕ_bdd := by
    ext w; rw [PlanarBV.affineCongr_apply, coordIm_apply, coordRe_apply]
    have h1 := hϕ_re (ϕ.symm w.1); rw [ϕ.apply_symm_apply] at h1; rw [h1]
  have him_eq : Complex.re '' (ϕ '' σ) = Complex.im '' σ := by
    ext r; simp only [Set.mem_image, exists_exists_and_eq_and, hϕ_re]
  rw [← PlanarBV.variation_affineCongr ϕ σ (coordIm σ hσ), h_eq, ← him_eq]
  exact variation_coordRe_le_diam_re hϕ_bdd

/-- Full chain of variation-constant inequalities in `ℝ`. -/
theorem variation_coordId_bounds {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    max (Metric.diam (Complex.re '' σ)) (Metric.diam (Complex.im '' σ)) ≤ Metric.diam σ ∧
      Metric.diam σ ≤ (coordId σ hσ).variation ∧
      (coordId σ hσ).variation ≤ (coordRe σ hσ).variation + (coordIm σ hσ).variation ∧
      (coordRe σ hσ).variation + (coordIm σ hσ).variation ≤
        Metric.diam (Complex.re '' σ) + Metric.diam (Complex.im '' σ) :=
  ⟨max_diam_re_im_le_diam hσ, diam_le_variation_coordId hσ, variation_coordId_le_add hσ,
    add_le_add (variation_coordRe_le_diam_re hσ) (variation_coordIm_le_diam_im hσ)⟩

/-- Extended `ℝ≥0∞` form of . -/
theorem variationConstant_bounds {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    ENNReal.ofReal (max (Metric.diam (Complex.re '' σ)) (Metric.diam (Complex.im '' σ))) ≤
        ENNReal.ofReal (Metric.diam σ) ∧
      ENNReal.ofReal (Metric.diam σ) ≤ variationConstant σ ∧
      variationConstant σ ≤
        ENNReal.ofReal (Metric.diam (Complex.re '' σ) + Metric.diam (Complex.im '' σ)) := by
  have hb := variation_coordId_bounds hσ
  rw [variationConstant_eq_ofReal_variation σ hσ]
  exact ⟨ENNReal.ofReal_le_ofReal hb.1, ENNReal.ofReal_le_ofReal hb.2.1,
    ENNReal.ofReal_le_ofReal (hb.2.2.1.trans hb.2.2.2)⟩

/-- Lower-bound sharpness of  on subsets of the real axis. -/
theorem variation_coordId_eq_diam_of_im_eq_zero {σ : Set ℂ} (hσ : Bornology.IsBounded σ)
    (hσR : ∀ z ∈ σ, z.im = 0) :
    Metric.diam (Complex.im '' σ) = 0 ∧
      (coordId σ hσ).variation = Metric.diam σ ∧
      Metric.diam σ = Metric.diam (Complex.re '' σ) := by
  have him_zero : Metric.diam (Complex.im '' σ) = 0 :=
    le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun _ ⟨z, hz, hzr⟩ _ ⟨w, hw, hwr⟩ ↦ by
      rw [← hzr, ← hwr, hσR z hz, hσR w hw, dist_self]) Metric.diam_nonneg
  have hb := variation_coordId_bounds hσ
  have hre_le : Metric.diam (Complex.re '' σ) ≤ Metric.diam σ := (le_max_left _ _).trans hb.1
  have hvar_le : (coordId σ hσ).variation ≤ Metric.diam (Complex.re '' σ) := by
    linarith [hb.2.2.1, hb.2.2.2, him_zero]
  exact ⟨him_zero, le_antisymm (hvar_le.trans hre_le) hb.2.1,
    le_antisymm (hb.2.1.trans hvar_le) hre_le⟩

/-- The four-point unit square vertex set `{0, 1, i, 1 + i}`. -/
def squareFourSet : Set ℂ := {0, 1, Complex.I, 1 + Complex.I}
theorem squareFourSet_def : squareFourSet = {0, 1, Complex.I, 1 + Complex.I} := by rfl
theorem isCompact_squareFourSet : IsCompact squareFourSet :=
  (show squareFourSet.Finite by simp [squareFourSet]).isCompact
theorem isBounded_squareFourSet : Bornology.IsBounded squareFourSet :=
  isCompact_squareFourSet.isBounded

theorem diam_re_squareFourSet : Metric.diam (Complex.re '' squareFourSet) = 1 := by
  have hbdd : Bornology.IsBounded (Complex.re '' squareFourSet) :=
    ((show squareFourSet.Finite by simp [squareFourSet]).image Complex.re).isBounded
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one
    fun _ ⟨z, hz, hzr⟩ _ ⟨w, hw, hwr⟩ ↦ by
      subst hzr hwr; rcases hz with rfl | rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl | rfl <;> simp [Real.dist_eq]) ?_
  simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd (x := (0 : ℝ)) (y := (1 : ℝ))
    ⟨0, by simp [squareFourSet], Complex.zero_re⟩ ⟨1, by simp [squareFourSet], Complex.one_re⟩

theorem diam_im_squareFourSet : Metric.diam (Complex.im '' squareFourSet) = 1 := by
  have hbdd : Bornology.IsBounded (Complex.im '' squareFourSet) :=
    ((show squareFourSet.Finite by simp [squareFourSet]).image Complex.im).isBounded
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one
    fun _ ⟨z, hz, hzr⟩ _ ⟨w, hw, hwr⟩ ↦ by
      subst hzr hwr; rcases hz with rfl | rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl | rfl <;> simp [Real.dist_eq]) ?_
  simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd (x := (0 : ℝ)) (y := (1 : ℝ))
    ⟨0, by simp [squareFourSet], Complex.zero_im⟩
    ⟨Complex.I, by simp [squareFourSet], Complex.I_im⟩

private def squareVertex (k : ℕ) : squareFourSet :=
  match k % 4 with
  | 0 => ⟨0, by simp [squareFourSet]⟩
  | 1 => ⟨1, by simp [squareFourSet]⟩
  | 2 => ⟨1 + Complex.I, by simp [squareFourSet]⟩
  | _ => ⟨Complex.I, by simp [squareFourSet]⟩

private lemma squareVertex_step_norm (k : ℕ) :
    ‖(squareVertex (k + 1) : ℂ) - (squareVertex k : ℂ)‖ = 1 := by
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
    simp [squareVertex, h, show (k + 1) % 4 = (k % 4 + 1) % 4 by omega]

private lemma not_three_hits_of_sum_eq {a b c d : ℝ} (hsum : a + c = b + d)
    (h1 : a * b < 0 ∨ (a ≠ 0 ∧ b = 0)) (h2 : b * c < 0 ∨ (b ≠ 0 ∧ c = 0))
    (h3 : c * d < 0 ∨ (c ≠ 0 ∧ d = 0)) : False := by
  have hb0 : b ≠ 0 := fun hb ↦ by subst hb; simp at h2
  have hc0 : c ≠ 0 := fun hc ↦ by subst hc; simp at h3
  have hab : a * b < 0 := h1.resolve_right fun h ↦ hb0 h.2
  have hbc : b * c < 0 := h2.resolve_right fun h ↦ hc0 h.2
  rcases lt_or_gt_of_ne hb0 with hb | hb
  · have : 0 < a := by nlinarith
    have : 0 < c := by nlinarith
    rcases h3 with _ | ⟨_, _⟩ <;> nlinarith
  · have : a < 0 := by nlinarith
    have : c < 0 := by nlinarith
    rcases h3 with _ | ⟨_, _⟩ <;> nlinarith

private lemma squareCycle_hits_le_two (s0 s1 s2 s3 : ℝ) (hsum : s0 + s2 = s1 + s3) :
    ((if s0 * s1 < 0 ∨ (s0 ≠ 0 ∧ s1 = 0) then 1 else 0) +
      (if s1 * s2 < 0 ∨ (s1 ≠ 0 ∧ s2 = 0) then 1 else 0) +
      (if s2 * s3 < 0 ∨ (s2 ≠ 0 ∧ s3 = 0) then 1 else 0) +
      (if s3 * s0 < 0 ∨ (s3 ≠ 0 ∧ s0 = 0) then 1 else 0) : ℕ) ≤ 2 := by
  by_cases h01 : s0 * s1 < 0 ∨ (s0 ≠ 0 ∧ s1 = 0) <;>
    by_cases h12 : s1 * s2 < 0 ∨ (s1 ≠ 0 ∧ s2 = 0) <;>
    by_cases h23 : s2 * s3 < 0 ∨ (s2 ≠ 0 ∧ s3 = 0) <;>
    by_cases h30 : s3 * s0 < 0 ∨ (s3 ≠ 0 ∧ s0 = 0) <;>
    simp only [h01, h12, h23, h30, ↓reduceIte]
  all_goals first
    | omega
    | exact False.elim (not_three_hits_of_sum_eq hsum h01 h12 h23)
    | exact False.elim (not_three_hits_of_sum_eq (by linarith) h30 h01 h12)
    | exact False.elim (not_three_hits_of_sum_eq (by linarith) h23 h30 h01)
    | exact False.elim (not_three_hits_of_sum_eq (by linarith) h12 h23 h30)

private lemma vf_squareCycle_le (N : ℕ) (hN : 1 ≤ N) :
    vf ((List.ofFn fun k : Fin (4 * N + 1) ↦ squareVertex k.val).map Subtype.val) ≤
      2 * N + 1 := by
  classical
  set L : List squareFourSet := List.ofFn fun k : Fin (4 * N + 1) ↦ squareVertex k.val
  set S : List ℂ := L.map Subtype.val
  have hSlen : S.length = 4 * N + 1 := by simp [S, L]
  obtain ⟨ℓ, hℓeq⟩ := exists_vfLine_eq_vf S
  rw [← hℓeq, vfLine_eq_card_filter (by omega : 2 ≤ S.length)]
  obtain ⟨u, _, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  let s : ℂ → ℝ := fun z ↦ inner ℝ u z - c
  have hSget : ∀ (k : ℕ) (hk : k < S.length), S[k]'hk = (squareVertex k : ℂ) := fun k hk ↦ by
    have hkL : k < L.length := by simpa [S] using hk
    exact (List.getElem_map _).trans (congrArg Subtype.val (List.getElem_ofFn (h := hkL)))
  have hsum : s (squareVertex 0 : ℂ) + s (squareVertex 2 : ℂ) =
      s (squareVertex 1 : ℂ) + s (squareVertex 3 : ℂ) := by
    change (inner ℝ u 0 - c) + (inner ℝ u (1 + Complex.I) - c) =
      (inner ℝ u 1 - c) + (inner ℝ u Complex.I - c)
    rw [inner_zero_right, inner_add_right]; ring
  let P : ℕ → Prop := fun j ↦
    s (squareVertex j : ℂ) * s (squareVertex (j + 1) : ℂ) < 0 ∨
      (s (squareVertex j : ℂ) ≠ 0 ∧ s (squareVertex (j + 1) : ℂ) = 0)
  have hcross_le : ∀ j : Fin (S.length - 1),
      (if IsCrossingSegment S ℓ j.val then 1 else 0) ≤
        (if P j.val then 1 else 0) + (if j.val = 0 then 1 else 0) := fun j ↦ by
    by_cases hcr : IsCrossingSegment S ℓ j.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcr h]
      obtain ⟨hj, hdisj⟩ := (isCrossingSegment_iff S ℓ j.val).mp hcr
      rw [hSget j.val (by omega), hSget (j.val + 1) hj, hopp, hmem, hmem] at hdisj
      rcases hdisj with hsopp | ⟨hj0, _⟩ | ⟨hne, heq⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hsopp : P j.val) h]; omega
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]; omega
      · rw [ite_eq_left_iff.mpr fun h ↦
          absurd (Or.inr ⟨sub_ne_zero.mpr hne, sub_eq_zero.mpr heq⟩ : P j.val) h]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcr]; omega
  rw [Finset.card_filter]
  have hstep1 : (∑ j : Fin (S.length - 1), if IsCrossingSegment S ℓ j.val then 1 else 0) ≤
      (∑ j : Fin (S.length - 1), if P j.val then 1 else 0) +
        (∑ j : Fin (S.length - 1), if j.val = 0 then 1 else 0) :=
    (Finset.sum_le_sum fun j _ ↦ hcross_le j).trans_eq (Finset.sum_add_distrib)
  have hzero_sum : (∑ j : Fin (S.length - 1), if j.val = 0 then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter, Finset.card_le_one]
    intro a ha b hb; simp only [Finset.mem_filter] at ha hb; exact Fin.ext (ha.2.trans hb.2.symm)
  have hP_mod : ∀ j, P j ↔ P (j % 4) := fun j ↦ by
    simp only [P, show squareVertex j = squareVertex (j % 4) by simp [squareVertex],
      show squareVertex (j + 1) = squareVertex (j % 4 + 1) by simp [squareVertex, Nat.add_mod]]
  have hblock4 : ∀ k : ℕ, (∑ x ∈ Finset.range 4, if P (4 * k + x) then 1 else 0) ≤ 2 := fun k ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hP3 : P 3 ↔ s (squareVertex 3 : ℂ) * s (squareVertex 0 : ℂ) < 0 ∨
        (s (squareVertex 3 : ℂ) ≠ 0 ∧ s (squareVertex 0 : ℂ) = 0) := by
      simp only [P, show squareVertex 4 = squareVertex 0 by simp [squareVertex]]
    have h4mod : ∀ r < 4, (if P (4 * k + r) then 1 else 0) = if P r then 1 else 0 := fun r hr ↦ by
      simp only [hP_mod (4 * k + r), show (4 * k + r) % 4 = r by omega]
    rw [h4mod 0 (by omega), h4mod 1 (by omega), h4mod 2 (by omega), h4mod 3 (by omega)]
    simpa only [P, hP3] using squareCycle_hits_le_two (s (squareVertex 0 : ℂ))
      (s (squareVertex 1 : ℂ)) (s (squareVertex 2 : ℂ)) (s (squareVertex 3 : ℂ)) hsum
  have hrange_le : ∀ m : ℕ,
      (∑ j ∈ Finset.range (4 * m), if P j then 1 else 0) ≤ 2 * m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 4 * (k + 1) = 4 * k + 4 by ring, Finset.sum_range_add]
      have := hblock4 k; omega
  have hP_sum : (∑ j : Fin (S.length - 1), if P j.val then 1 else 0) ≤ 2 * N := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if P j then 1 else 0),
      show S.length - 1 = 4 * N by omega]
    exact hrange_le N
  omega

/-- Upper-bound sharpness of  on `squareFourSet = {0, 1, i, 1 + i}`. -/
theorem variation_coordId_squareFourSet :
    (coordId squareFourSet isBounded_squareFourSet).variation = 2 ∧
      (coordId squareFourSet isBounded_squareFourSet).variation =
        Metric.diam (Complex.re '' squareFourSet) +
          Metric.diam (Complex.im '' squareFourSet) := by
  have hle : (coordId squareFourSet isBounded_squareFourSet).variation ≤ 2 := by
    have hb := variation_coordId_bounds isBounded_squareFourSet
    linarith [hb.2.2.1, hb.2.2.2, diam_re_squareFourSet, diam_im_squareFourSet]
  have hge : 2 ≤ (coordId squareFourSet isBounded_squareFourSet).variation := by
    by_contra hlt; push Not at hlt
    set v := (coordId squareFourSet isBounded_squareFourSet).variation
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 - v)); let N' := max N 1
    let S : List squareFourSet := List.ofFn fun k : Fin (4 * N' + 1) ↦ squareVertex k.val
    have hS : S ≠ [] := fun h ↦ by have := congrArg List.length h; simp [S] at this
    have hcvar : cvar (coordId squareFourSet isBounded_squareFourSet) S = 4 * (N' : ℝ) := by
      rw [cvar_def]
      simp_rw [coordId_apply, S, List.getElem_ofFn, squareVertex_step_norm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, show
          (List.ofFn fun k : Fin (4 * N' + 1) ↦ squareVertex k.val).length - 1 = 4 * N' by simp]
      push_cast; ring
    have hvf_le : (vf (S.map Subtype.val) : ℝ) ≤ 2 * (N' : ℝ) + 1 := by
      exact_mod_cast vf_squareCycle_le N' (le_max_right N 1)
    have hvf_pos : (0 : ℝ) < vf (S.map Subtype.val) := by
      exact_mod_cast vf_pos_of_ne_nil (fun h ↦ hS (List.map_eq_nil_iff.mp h))
    have hbound := (coordId squareFourSet isBounded_squareFourSet).cvar_div_vf_le_variation hS
    rw [hcvar, div_le_iff₀ hvf_pos] at hbound
    have h4N : 4 * (N' : ℝ) ≤ v * (2 * (N' : ℝ) + 1) :=
      hbound.trans (mul_le_mul_of_nonneg_left hvf_le (PlanarBV.variation_nonneg _))
    have hN'_gt : 1 / (2 - v) < (N' : ℝ) := hN.trans_le (by exact_mod_cast le_max_left N 1)
    have h1 : 1 < (2 - v) * (N' : ℝ) := by rwa [div_lt_iff₀ (sub_pos.mpr hlt), mul_comm] at hN'_gt
    nlinarith
  have heq : (coordId squareFourSet isBounded_squareFourSet).variation = 2 := le_antisymm hle hge
  exact ⟨heq, by rw [heq, diam_re_squareFourSet, diam_im_squareFourSet]; norm_num⟩

/-! ### Banach `ℂ`-algebra structure on `PlanarLip σ` and `Lip`-convergence criterion -/

theorem ePlanarLipConst_const {σ : Set ℂ} (c : ℂ) :
    ePlanarLipConst (fun _ : σ ↦ c) = 0 :=
  le_antisymm (ePlanarLipConst_le_iff.mpr fun _ _ ↦ by simp) bot_le
theorem ePlanarLipConst_zero {σ : Set ℂ} :
    ePlanarLipConst (0 : σ → ℂ) = 0 := ePlanarLipConst_const 0
theorem ePlanarLipConst_neg {σ : Set ℂ} (f : σ → ℂ) :
    ePlanarLipConst (-f) = ePlanarLipConst f := by
  simp only [ePlanarLipConst_def, Pi.neg_apply, edist_neg_neg]

theorem ePlanarLipConst_add_le {σ : Set ℂ} (f g : σ → ℂ) :
    ePlanarLipConst (f + g) ≤ ePlanarLipConst f + ePlanarLipConst g :=
  ePlanarLipConst_le_iff.mpr fun z w ↦
    (edist_add_add_le _ _ _ _).trans ((add_le_add (edist_le_ePlanarLipConst_mul f z w)
      (edist_le_ePlanarLipConst_mul g z w)).trans_eq (add_mul _ _ _).symm)

theorem ePlanarLipConst_smul {σ : Set ℂ} (α : ℂ) (f : σ → ℂ) :
    ePlanarLipConst (α • f) = (‖α‖₊ : ℝ≥0∞) * ePlanarLipConst f := by
  have hle : ∀ (β : ℂ) (g : σ → ℂ),
      ePlanarLipConst (β • g) ≤ (‖β‖₊ : ℝ≥0∞) * ePlanarLipConst g := fun β g ↦
    ePlanarLipConst_le_iff.mpr fun z w ↦ by
      have hed : edist ((β • g) z) ((β • g) w) = (‖β‖₊ : ℝ≥0∞) * edist (g z) (g w) := by
        rw [Pi.smul_apply, Pi.smul_apply, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
          smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
          ← coe_nnnorm_eq_ofReal_norm β]
      rw [hed, mul_assoc]; exact mul_le_mul_right (edist_le_ePlanarLipConst_mul g z w) _
  rcases eq_or_ne α 0 with rfl | hα
  · rw [zero_smul, nnNorm_zero, ENNReal.coe_zero, zero_mul, ePlanarLipConst_zero]
  · refine le_antisymm (hle α f) ?_
    have h1 := hle α⁻¹ (α • f); rw [inv_smul_smul₀ hα] at h1
    calc (‖α‖₊ : ℝ≥0∞) * ePlanarLipConst f
        ≤ (‖α‖₊ : ℝ≥0∞) * ((‖α⁻¹‖₊ : ℝ≥0∞) * ePlanarLipConst (α • f)) := mul_le_mul_right h1 _
      _ = ePlanarLipConst (α • f) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, ← nnNorm_mul, mul_inv_cancel₀ hα,
            nnNorm_one, ENNReal.coe_one, one_mul]

theorem ePlanarLipConst_mul_le {σ : Set ℂ} (f g : σ → ℂ)
    (hf : eSupNorm f < ⊤) (hg : eSupNorm g < ⊤) :
    ePlanarLipConst (f * g) ≤
      eSupNorm f * ePlanarLipConst g + eSupNorm g * ePlanarLipConst f := by
  let Cf := (eSupNorm f).toReal; let Cg := (eSupNorm g).toReal
  have hfz : ∀ z, ‖f z‖ ≤ Cf := fun z ↦ by
    simpa using ENNReal.toReal_mono hf.ne (coe_nnnorm_le_eSupNorm f z)
  have hgz : ∀ z, ‖g z‖ ≤ Cg := fun z ↦ by
    simpa using ENNReal.toReal_mono hg.ne (coe_nnnorm_le_eSupNorm g z)
  refine ePlanarLipConst_le_iff.mpr fun z w ↦ ?_
  have hnorm : dist ((f * g) z) ((f * g) w) ≤ Cf * dist (g z) (g w) + Cg * dist (f z) (f w) := by
    rw [Pi.mul_apply, Pi.mul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show f z * g z - f w * g w = f z * (g z - g w) + (f z - f w) * g w by ring]
    refine ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_
    rw [mul_comm ‖f z - f w‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (hfz z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hgz w) (norm_nonneg _))
  calc edist ((f * g) z) ((f * g) w)
      ≤ ENNReal.ofReal (Cf * dist (g z) (g w) + Cg * dist (f z) (f w)) :=
        edist_dist ((f * g) z) ((f * g) w) ▸ ENNReal.ofReal_le_ofReal hnorm
    _ = eSupNorm f * edist (g z) (g w) + eSupNorm g * edist (f z) (f w) := by
        rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)
          (mul_nonneg ENNReal.toReal_nonneg dist_nonneg),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← edist_dist, ← edist_dist, ENNReal.ofReal_toReal hf.ne, ENNReal.ofReal_toReal hg.ne]
    _ ≤ (eSupNorm f * ePlanarLipConst g + eSupNorm g * ePlanarLipConst f) * edist z w := by
        rw [add_mul, mul_assoc, mul_assoc]
        exact add_le_add (mul_le_mul_right (edist_le_ePlanarLipConst_mul g z w) _)
          (mul_le_mul_right (edist_le_ePlanarLipConst_mul f z w) _)

namespace PlanarLip

variable {σ : Set ℂ}

/-- Constant function in `PlanarLip σ`. -/
@[expose] def const (c : ℂ) : PlanarLip σ where
  toFun _ := c
  memPlanarLip' := ⟨(eSupNorm_le_iff.mpr fun _ ↦ le_rfl).trans_lt ENNReal.coe_lt_top,
    by rw [ePlanarLipConst_const]; exact ENNReal.zero_lt_top⟩

@[simp, grind =] theorem const_apply (c : ℂ) (z : σ) : const c z = c := by rfl
@[simp, grind =] theorem lipConst_const (c : ℂ) : (const (σ := σ) c).lipConst = 0 := by
  rw [lipConst_def]; change (ePlanarLipConst (fun _ : σ ↦ c)).toReal = 0
  rw [ePlanarLipConst_const, ENNReal.toReal_zero]

instance instAdd : Add (PlanarLip σ) where
  add f g := ⟨⇑f + ⇑g,
    ⟨(eSupNorm_add_le f g).trans_lt (ENNReal.add_lt_top.mpr ⟨f.memPlanarLip.1, g.memPlanarLip.1⟩),
      (ePlanarLipConst_add_le f g).trans_lt
        (ENNReal.add_lt_top.mpr ⟨f.memPlanarLip.2, g.memPlanarLip.2⟩)⟩⟩
instance instNeg : Neg (PlanarLip σ) where
  neg f := ⟨-⇑f, ⟨eSupNorm_neg ⇑f ▸ f.memPlanarLip.1, ePlanarLipConst_neg ⇑f ▸ f.memPlanarLip.2⟩⟩
instance instSub : Sub (PlanarLip σ) := ⟨fun f g ↦ f + -g⟩
instance instMul : Mul (PlanarLip σ) where
  mul f g := ⟨⇑f * ⇑g,
    ⟨(eSupNorm_mul_le f g).trans_lt (ENNReal.mul_lt_top f.memPlanarLip.1 g.memPlanarLip.1),
      (ePlanarLipConst_mul_le f g f.memPlanarLip.1 g.memPlanarLip.1).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top f.memPlanarLip.1 g.memPlanarLip.2,
          ENNReal.mul_lt_top g.memPlanarLip.1 f.memPlanarLip.2⟩)⟩⟩
instance instSMulComplex : SMul ℂ (PlanarLip σ) where
  smul α f := ⟨α • ⇑f,
    ⟨by rw [eSupNorm_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top f.memPlanarLip.1,
      by rw [ePlanarLipConst_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top f.memPlanarLip.2⟩⟩
instance instSMulReal : SMul ℝ (PlanarLip σ) := ⟨fun r f ↦ (r : ℂ) • f⟩
instance instSMulNat : SMul ℕ (PlanarLip σ) := ⟨fun n f ↦ (n : ℂ) • f⟩
instance instSMulInt : SMul ℤ (PlanarLip σ) := ⟨fun n f ↦ (n : ℂ) • f⟩
instance instNatCast : NatCast (PlanarLip σ) := ⟨fun n ↦ const n⟩
instance instIntCast : IntCast (PlanarLip σ) := ⟨fun n ↦ const n⟩
instance instPow : Pow (PlanarLip σ) ℕ := ⟨fun f n ↦ npowRec n f⟩

@[simp, grind =] theorem zero_apply (z : σ) : (0 : PlanarLip σ) z = 0 := by rfl
@[simp, grind =] theorem one_apply (z : σ) : (1 : PlanarLip σ) z = 1 := by rfl
@[simp, grind =] theorem add_apply (f g : PlanarLip σ) (z : σ) : (f + g) z = f z + g z := by rfl
@[simp, grind =] theorem neg_apply (f : PlanarLip σ) (z : σ) : (-f) z = -f z := by rfl
@[simp, grind =] theorem sub_apply (f g : PlanarLip σ) (z : σ) : (f - g) z = f z - g z := by rfl
@[simp, grind =] theorem mul_apply (f g : PlanarLip σ) (z : σ) : (f * g) z = f z * g z := by rfl
@[simp, grind =] theorem smul_apply (α : ℂ) (f : PlanarLip σ) (z : σ) :
    (α • f) z = α * f z := by rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : PlanarLip σ) (z : σ) :
    (r • f) z = (r : ℂ) * f z := by rfl
theorem nsmul_apply (n : ℕ) (f : PlanarLip σ) (z : σ) :
    (n • f) z = (n : ℂ) * f z := by rfl
theorem zsmul_apply (n : ℤ) (f : PlanarLip σ) (z : σ) :
    (n • f) z = (n : ℂ) * f z := by rfl
@[simp, grind =] theorem natCast_apply (n : ℕ) (z : σ) : (n : PlanarLip σ) z = n := by rfl
@[simp, grind =] theorem intCast_apply (n : ℤ) (z : σ) : (n : PlanarLip σ) z = n := by rfl
@[simp, grind =] theorem pow_apply (f : PlanarLip σ) (n : ℕ) (z : σ) : (f ^ n) z = f z ^ n := by
  induction n with
  | zero => change (1 : PlanarLip σ) z = f z ^ 0; simp
  | succ k ih => change (f ^ k * f) z = f z ^ (k + 1); rw [mul_apply, ih, pow_succ]

/-- Commutative ring structure on `PlanarLip σ`. -/
instance instCommRing : CommRing (PlanarLip σ) :=
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ funext fun _ ↦ by rw [nsmul_apply, Pi.smul_apply, nsmul_eq_mul])
    (fun _ _ ↦ funext fun _ ↦ by rw [zsmul_apply, Pi.smul_apply, zsmul_eq_mul])
    (fun f n ↦ funext (pow_apply f n)) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] theorem supNorm_zero : (0 : PlanarLip σ).supNorm = 0 := by
  rw [supNorm_def]; change (eSupNorm (0 : σ → ℂ)).toReal = 0
  rw [eSupNorm_zero, ENNReal.toReal_zero]
@[simp, grind =] theorem lipConst_zero : (0 : PlanarLip σ).lipConst = 0 := by
  rw [lipConst_def]; change (ePlanarLipConst (0 : σ → ℂ)).toReal = 0
  rw [ePlanarLipConst_zero, ENNReal.toReal_zero]
@[simp, grind =] theorem supNorm_neg (f : PlanarLip σ) : (-f).supNorm = f.supNorm := by
  rw [supNorm_def, supNorm_def]; change (eSupNorm (-⇑f)).toReal = _; rw [eSupNorm_neg]
@[simp, grind =] theorem lipConst_neg (f : PlanarLip σ) : (-f).lipConst = f.lipConst := by
  rw [lipConst_def, lipConst_def]; change (ePlanarLipConst (-⇑f)).toReal = _
  rw [ePlanarLipConst_neg]
@[simp, grind =] theorem supNorm_smul (α : ℂ) (f : PlanarLip σ) :
    (α • f).supNorm = ‖α‖ * f.supNorm := by
  rw [supNorm_def, supNorm_def]; change (eSupNorm (α • ⇑f)).toReal = _
  rw [eSupNorm_smul, ENNReal.toReal_mul]; simp
@[simp, grind =] theorem lipConst_smul (α : ℂ) (f : PlanarLip σ) :
    (α • f).lipConst = ‖α‖ * f.lipConst := by
  rw [lipConst_def, lipConst_def]; change (ePlanarLipConst (α • ⇑f)).toReal = _
  rw [ePlanarLipConst_smul, ENNReal.toReal_mul]; simp

theorem supNorm_add_le (f g : PlanarLip σ) : (f + g).supNorm ≤ f.supNorm + g.supNorm := by
  rw [supNorm_def, supNorm_def, supNorm_def]
  change (eSupNorm (⇑f + ⇑g)).toReal ≤ (eSupNorm ⇑f).toReal + (eSupNorm ⇑g).toReal
  rw [← ENNReal.toReal_add f.eSupNorm_ne_top g.eSupNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.eSupNorm_ne_top, g.eSupNorm_ne_top⟩)
    (eSupNorm_add_le (f : σ → ℂ) g)

theorem lipConst_add_le (f g : PlanarLip σ) : (f + g).lipConst ≤ f.lipConst + g.lipConst := by
  rw [lipConst_def, lipConst_def, lipConst_def]
  change (ePlanarLipConst (⇑f + ⇑g)).toReal ≤
    (ePlanarLipConst ⇑f).toReal + (ePlanarLipConst ⇑g).toReal
  rw [← ENNReal.toReal_add f.ePlanarLipConst_ne_top g.ePlanarLipConst_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨f.ePlanarLipConst_ne_top, g.ePlanarLipConst_ne_top⟩)
    (ePlanarLipConst_add_le (f : σ → ℂ) g)

theorem supNorm_mul_le (f g : PlanarLip σ) : (f * g).supNorm ≤ f.supNorm * g.supNorm := by
  rw [supNorm_def, supNorm_def, supNorm_def]
  change (eSupNorm (⇑f * ⇑g)).toReal ≤ (eSupNorm ⇑f).toReal * (eSupNorm ⇑g).toReal
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top f.eSupNorm_ne_top g.eSupNorm_ne_top)
    (eSupNorm_mul_le (f : σ → ℂ) g)

theorem lipConst_mul_le (f g : PlanarLip σ) :
    (f * g).lipConst ≤ f.supNorm * g.lipConst + g.supNorm * f.lipConst := by
  have h1 := ENNReal.mul_ne_top f.eSupNorm_ne_top g.ePlanarLipConst_ne_top
  have h2 := ENNReal.mul_ne_top g.eSupNorm_ne_top f.ePlanarLipConst_ne_top
  rw [lipConst_def, supNorm_def, lipConst_def, supNorm_def, lipConst_def]
  change (ePlanarLipConst (⇑f * ⇑g)).toReal ≤
    (eSupNorm ⇑f).toReal * (ePlanarLipConst ⇑g).toReal +
      (eSupNorm ⇑g).toReal * (ePlanarLipConst ⇑f).toReal
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (ePlanarLipConst_mul_le f g f.memPlanarLip.1 g.memPlanarLip.1)

theorem norm_mul_le (f g : PlanarLip σ) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [norm_def, norm_def, norm_def]
  nlinarith [supNorm_mul_le f g, lipConst_mul_le f g, f.lipConst_nonneg, g.lipConst_nonneg]

theorem ofReal_supNorm (f : PlanarLip σ) : ENNReal.ofReal f.supNorm = eSupNorm (f : σ → ℂ) :=
  ENNReal.ofReal_toReal f.eSupNorm_ne_top
theorem ofReal_lipConst (f : PlanarLip σ) :
    ENNReal.ofReal f.lipConst = ePlanarLipConst (f : σ → ℂ) :=
  ENNReal.ofReal_toReal f.ePlanarLipConst_ne_top
theorem norm_apply_le_norm (f : PlanarLip σ) (z : σ) : ‖f z‖ ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.norm_apply_le_supNorm z, f.lipConst_nonneg]

/-- Normed commutative ring structure on `PlanarLip σ`. -/
instance instNormedCommRing : NormedCommRing (PlanarLip σ) where
  __ := instCommRing
  dist f g := ‖f - g‖
  dist_self f := by rw [sub_self, norm_def, supNorm_zero, lipConst_zero, add_zero]
  dist_comm f g := by rw [← neg_sub g f, norm_def, norm_def, supNorm_neg, lipConst_neg]
  dist_triangle f g h := by
    rw [show f - h = (f - g) + (g - h) by abel, norm_def, norm_def, norm_def]
    linarith [supNorm_add_le (f - g) (g - h), lipConst_add_le (f - g) (g - h)]
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    rw [show -f + g = -(f - g) by abel, norm_def, norm_def, supNorm_neg, lipConst_neg]
  edist_dist f g := rfl
  eq_of_dist_eq_zero {f g} h := by
    rw [norm_def] at h
    have hsup : (f - g).supNorm = 0 := by
      linarith [(f - g).supNorm_nonneg, (f - g).lipConst_nonneg]
    ext z; have hz := (f - g).norm_apply_le_supNorm z
    rw [hsup, sub_apply, norm_le_zero_iff, sub_eq_zero] at hz; exact hz
  norm_mul_le f g := norm_mul_le f g
  mul_comm := instCommRing.mul_comm

/-- Real and complex module, algebra, and normed-algebra structures on `PlanarLip σ`. -/
instance instModuleReal : Module ℝ (PlanarLip σ) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun r f ↦ funext fun z ↦ by
      change (r • f) z = r • f z; rw [real_smul_apply, Complex.real_smul])
instance instModuleComplex : Module ℂ (PlanarLip σ) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)
instance instAlgebraComplex : Algebra ℂ (PlanarLip σ) where
  algebraMap :=
    { toFun := const, map_one' := rfl, map_mul' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ ext fun _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := ext fun _ ↦ rfl
instance instAlgebraReal : Algebra ℝ (PlanarLip σ) where
  algebraMap := RingHom.comp
    { toFun := const, map_one' := rfl, map_mul' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ ext fun _ ↦ rfl }
    (algebraMap ℝ ℂ)
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := ext fun _ ↦ rfl
theorem algebraMap_eq_const (α : ℂ) : algebraMap ℂ (PlanarLip σ) α = const α := by rfl
theorem algebraMap_real_eq_const (r : ℝ) :
    algebraMap ℝ (PlanarLip σ) r = const (r : ℂ) := by rfl
instance instIsScalarTower : IsScalarTower ℝ ℂ (PlanarLip σ) where
  smul_assoc r α f := ext fun z ↦ by change ((r : ℂ) * α) * f z = (r : ℂ) * (α * f z); ring
instance instNormedAlgebraComplex : NormedAlgebra ℂ (PlanarLip σ) where
  norm_smul_le α f := by
    change (α • f).supNorm + (α • f).lipConst ≤ ‖α‖ * (f.supNorm + f.lipConst)
    rw [supNorm_smul, lipConst_smul, mul_add]
instance instNormedAlgebraReal : NormedAlgebra ℝ (PlanarLip σ) where
  norm_smul_le r f := by
    change ‖r • f‖ ≤ ‖r‖ * ‖f‖
    rw [show r • f = (r : ℂ) • f from rfl, norm_smul, Complex.norm_real]
instance instNormOneClass [Nonempty σ] : NormOneClass (PlanarLip σ) where
  norm_one := by
    rw [norm_def, supNorm_def, lipConst_def]
    change (eSupNorm (fun _ : σ ↦ (1 : ℂ))).toReal +
      (ePlanarLipConst (fun _ : σ ↦ (1 : ℂ))).toReal = 1
    rw [eSupNorm_const, ePlanarLipConst_const, ENNReal.toReal_zero, add_zero]; simp

private lemma eSupNorm_and_ePlanarLipConst_sub_le_of_cauchy_tail {u : ℕ → PlanarLip σ}
    {f : σ → ℂ} (hf_pt : ∀ z : σ, Tendsto (fun j ↦ u j z) atTop (𝓝 (f z)))
    {k N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (htail : ∀ j ≥ N, ‖u j - u k‖ ≤ ε) :
    eSupNorm (f - ⇑(u k)) ≤ ENNReal.ofReal ε ∧
      ePlanarLipConst (f - ⇑(u k)) ≤ ENNReal.ofReal ε := by
  refine ⟨eSupNorm_le_iff.mpr fun z ↦ ?_, ePlanarLipConst_le_iff.mpr fun z w ↦ ?_⟩
  · have hbound : ‖f z - u k z‖ ≤ ε :=
      le_of_tendsto ((hf_pt z).sub_const (u k z)).norm (eventually_atTop.mpr ⟨N, fun j hj ↦
        ((u j - u k).norm_apply_le_norm z).trans (htail j hj)⟩)
    rw [Pi.sub_apply, coe_nnnorm_eq_ofReal_norm]; exact ENNReal.ofReal_le_ofReal hbound
  · have hbound : ‖(f z - u k z) - (f w - u k w)‖ ≤ ε * ‖(z : ℂ) - w‖ :=
      le_of_tendsto (((hf_pt z).sub_const (u k z)).sub ((hf_pt w).sub_const (u k w))).norm
        (eventually_atTop.mpr ⟨N, fun j hj ↦
          ((u j - u k).norm_sub_apply_le_lipConst_mul z w).trans
            (mul_le_mul_of_nonneg_right (by
              have h1 := htail j hj; rw [norm_def] at h1; linarith [(u j - u k).supNorm_nonneg])
              (norm_nonneg _))⟩)
    have hed : edist z w = ENNReal.ofReal ‖(z : ℂ) - w‖ := by
      change edist (z : ℂ) (w : ℂ) = _; rw [edist_dist, dist_eq_norm]
    rw [edist_dist, dist_eq_norm, Pi.sub_apply, Pi.sub_apply, hed, ← ENNReal.ofReal_mul hε]
    exact ENNReal.ofReal_le_ofReal hbound

/-- `PlanarLip σ` is complete, hence a commutative Banach `ℂ`-algebra. -/
instance instCompleteSpace : CompleteSpace (PlanarLip σ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : σ, CauchySeq (fun k ↦ u k z) := fun z ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun j hj k hk ↦ by
      rw [dist_eq_norm]
      exact ((u j - u k).norm_apply_le_norm z).trans_lt
        (dist_eq_norm (u j) (u k) ▸ hN j hj k hk)⟩
  choose f hf_pt using fun z : σ ↦ cauchySeq_tendsto_of_complete (hpt z)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  obtain ⟨hsup₁, hlip₁⟩ := eSupNorm_and_ePlanarLipConst_sub_le_of_cauchy_tail hf_pt zero_le_one
    fun j hj ↦ (dist_eq_norm (u j) (u N₀) ▸ (hN₀ j hj N₀ le_rfl).le)
  let F : PlanarLip σ := ⟨f - ⇑(u N₀), memPlanarLip_iff.mpr
    ⟨hsup₁.trans_lt ENNReal.ofReal_lt_top, hlip₁.trans_lt ENNReal.ofReal_lt_top⟩⟩ + u N₀
  have hF_coe : (F : σ → ℂ) = f := funext fun z ↦ sub_add_cancel (f z) (u N₀ z)
  refine ⟨F, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hsup, hlip⟩ := eSupNorm_and_ePlanarLipConst_sub_le_of_cauchy_tail hf_pt (by positivity)
    fun j hj ↦ (dist_eq_norm (u j) (u k) ▸ (hN j hj k hk).le)
  have hsub : (⇑(F - u k) : σ → ℂ) = f - ⇑(u k) := by
    ext z; change F z - u k z = f z - u k z; rw [← hF_coe]
  have hs : (F - u k).supNorm ≤ ε / 3 := by
    rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity), (F - u k).ofReal_supNorm, hsub]
  have hl : (F - u k).lipConst ≤ ε / 3 := by
    rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity), (F - u k).ofReal_lipConst, hsub]
  rw [dist_comm, dist_eq_norm, norm_def]; linarith

/-- Canonical `ℂ`-algebra homomorphism `Lip(σ) →ₐ[ℂ] BV(σ)` for a bounded planar set `σ`. -/
def toPlanarBVAlgHom (hσ : Bornology.IsBounded σ) : PlanarLip σ →ₐ[ℂ] PlanarBV σ where
  toFun f := f.toPlanarBV hσ
  map_one' := PlanarBV.ext fun _ ↦ rfl
  map_mul' _ _ := PlanarBV.ext fun _ ↦ rfl
  map_zero' := PlanarBV.ext fun _ ↦ rfl
  map_add' _ _ := PlanarBV.ext fun _ ↦ rfl
  commutes' _ := PlanarBV.ext fun _ ↦ rfl

@[simp, grind =] theorem toPlanarBVAlgHom_apply (hσ : Bornology.IsBounded σ) (f : PlanarLip σ) :
    toPlanarBVAlgHom hσ f = f.toPlanarBV hσ := by rfl

/-- Bounded `ℂ`-linear embedding `Lip(σ) →L[ℂ] BV(σ)`. -/
def toPlanarBVCLM (hσ : Bornology.IsBounded σ) : PlanarLip σ →L[ℂ] PlanarBV σ :=
  (toPlanarBVAlgHom hσ).toLinearMap.mkContinuous (max 1 (coordId σ hσ).variation)
    (norm_toPlanarBV_le hσ)

@[simp, grind =] theorem toPlanarBVCLM_apply (hσ : Bornology.IsBounded σ) (f : PlanarLip σ) :
    toPlanarBVCLM hσ f = f.toPlanarBV hσ := by rfl

theorem norm_toPlanarBVCLM_le (hσ : Bornology.IsBounded σ) :
    ‖toPlanarBVCLM hσ‖ ≤ max 1 (coordId σ hσ).variation :=
  LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _

/-- `Lip`-convergence criterion for membership in `AC(σ)`. -/
theorem toPlanarBV_mem_planarAC_of_tendsto {hσ : Bornology.IsBounded σ}
    {u : ℕ → PlanarLip σ} {f : PlanarLip σ} (hu : Tendsto u atTop (𝓝 f))
    (hmem : ∀ k, (u k).toPlanarBV hσ ∈ planarAC σ hσ) :
    f.toPlanarBV hσ ∈ planarAC σ hσ :=
  (isClosed_planarAC σ hσ).mem_of_tendsto
    (((toPlanarBVCLM hσ).continuous.tendsto f).comp hu) (Eventually.of_forall hmem)

end PlanarLip

/-! ### Horizontal-slice variation limit lemma (`ac-var-lim`) -/

/-- Horizontal slice `σ_t = [0, 1] × {t} ⊆ ℂ` at height `t : ℝ`. -/
def horizSlice (t : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im = t}
theorem horizSlice_def (t : ℝ) :
    horizSlice t = {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im = t} := by rfl
@[simp, grind =] theorem mem_horizSlice_iff {t : ℝ} {z : ℂ} :
    z ∈ horizSlice t ↔ z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im = t := Iff.rfl
theorem horizSlice_subset {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    horizSlice t ⊆ unitSquare := fun _ hz ↦ mem_unitSquare_iff.mpr ⟨hz.1, hz.2 ▸ ht⟩

private lemma horizSlice_eq_affine_image (t : ℝ) :
    horizSlice t = (complexAffineEquiv (α := 1) one_ne_zero ((t : ℂ) * Complex.I)) ''
      (Complex.ofReal '' Set.Icc (0 : ℝ) 1) := by
  ext z
  simp only [mem_horizSlice_iff, Set.mem_image, complexAffineEquiv_apply, one_mul,
    exists_exists_and_eq_and]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨z.re, hre, by apply Complex.ext <;> simp [him]⟩,
    fun ⟨_, hx, h⟩ ↦ by subst h; simp [hx]⟩

private lemma variation_cast_eq {σ₁ σ₂ : Set ℂ} (h : σ₁ = σ₂) (g : PlanarBV σ₂) :
    (h ▸ g : PlanarBV σ₁).variation = g.variation := by subst h; rfl

private lemma ofReal_variation_horizSlice_eq_eVariationOn (t : ℝ)
    (g : PlanarBV (horizSlice t)) (G : ℝ → ℂ)
    (hG : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      G x = g ⟨(x : ℂ) + (t : ℂ) * Complex.I, by simp [hx]⟩) :
    ENNReal.ofReal g.variation = eVariationOn G (Set.Icc (0 : ℝ) 1) := by
  let ϕ := complexAffineEquiv (α := 1) one_ne_zero ((t : ℂ) * Complex.I)
  let s₀ : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have himg : ϕ '' s₀ = horizSlice t := (horizSlice_eq_affine_image t).symm
  let g' : PlanarBV (ϕ '' s₀) := himg ▸ g
  let h : PlanarBV s₀ := (PlanarBV.affineCongr ϕ s₀).symm g'
  have hvar_eq : h.variation = g.variation := by
    have h1 := PlanarBV.variation_affineCongr ϕ s₀ h
    simp only [h, AlgEquiv.apply_symm_apply] at h1; exact h1.symm.trans (variation_cast_eq himg g)
  have hfun : (h : s₀ → ℂ) = fun w : Complex.ofReal '' Set.Icc (0 : ℝ) 1 ↦ G w.1.re := by
    ext w; obtain ⟨x, hx, hxw⟩ := w.2
    rw [show w.1.re = x by rw [← hxw, Complex.ofReal_re], hG x hx,
      PlanarBV.affineCongr_symm_apply ϕ s₀ g' w]
    have hcast : ∀ (σ₁ σ₂ : Set ℂ) (heq : σ₁ = σ₂) (F : PlanarBV σ₂) (a : σ₁) (b : σ₂),
        (a : ℂ) = (b : ℂ) → (heq ▸ F : PlanarBV σ₁) a = F b := by
      rintro σ₁ _ rfl F a b hab; exact congrArg F (Subtype.ext hab)
    exact hcast (ϕ '' s₀) (horizSlice t) himg g ⟨ϕ w.1, ⟨w.1, w.2, rfl⟩⟩
      ⟨(x : ℂ) + (t : ℂ) * Complex.I, by simp [hx]⟩ (by simp [ϕ, complexAffineEquiv_apply, ← hxw])
  rw [← hvar_eq, h.ofReal_variation, hfun, ePlanarVar_ofReal_image_re_eq_eVariationOn]

private def evalComplexPoly (P : MvPolynomial (Fin 2) ℂ) (x y : ℝ) : ℂ :=
  MvPolynomial.eval ![(x : ℂ), (y : ℂ)] P

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x := by
  simpa [Complex.real_smul] using (hasDerivAt_id x).smul_const (1 : ℂ)

private lemma exists_poly_derivs (P : MvPolynomial (Fin 2) ℂ) :
    ∃ Fx Fy Fxy : ℝ → ℝ → ℂ,
      Continuous (fun w : ℝ × ℝ ↦ evalComplexPoly P w.1 w.2) ∧
      Continuous (fun w : ℝ × ℝ ↦ Fx w.1 w.2) ∧
      Continuous (fun w : ℝ × ℝ ↦ Fy w.1 w.2) ∧
      Continuous (fun w : ℝ × ℝ ↦ Fxy w.1 w.2) ∧
      (∀ x y : ℝ, HasDerivAt (fun s : ℝ ↦ evalComplexPoly P s y) (Fx x y) x) ∧
      (∀ x y : ℝ, HasDerivAt (fun s : ℝ ↦ evalComplexPoly P x s) (Fy x y) y) ∧
      (∀ x y : ℝ, HasDerivAt (fun s : ℝ ↦ Fx x s) (Fxy x y) y) := by
  have hcx : Continuous (fun w : ℝ × ℝ ↦ (w.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hcy : Continuous (fun w : ℝ × ℝ ↦ (w.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [evalComplexPoly, MvPolynomial.eval_C]
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, continuous_const, continuous_const,
      continuous_const, continuous_const, fun x _ ↦ hasDerivAt_const x a,
      fun _ y ↦ hasDerivAt_const y a, fun _ y ↦ hasDerivAt_const y 0⟩
  | add P Q hP hQ =>
    obtain ⟨FxP, FyP, FxyP, hcP, hcFxP, hcFyP, hcFxyP, hdxP, hdyP, hdxyP⟩ := hP
    obtain ⟨FxQ, FyQ, FxyQ, hcQ, hcFxQ, hcFyQ, hcFxyQ, hdxQ, hdyQ, hdxyQ⟩ := hQ
    simp only [evalComplexPoly, MvPolynomial.eval_add]
    exact ⟨fun x y ↦ FxP x y + FxQ x y, fun x y ↦ FyP x y + FyQ x y,
      fun x y ↦ FxyP x y + FxyQ x y, hcP.add hcQ, hcFxP.add hcFxQ, hcFyP.add hcFyQ,
      hcFxyP.add hcFxyQ, fun x y ↦ (hdxP x y).add (hdxQ x y),
      fun x y ↦ (hdyP x y).add (hdyQ x y), fun x y ↦ (hdxyP x y).add (hdxyQ x y)⟩
  | mul_X P i hP =>
    obtain ⟨Fx, Fy, Fxy, hcP, hcFx, hcFy, hcFxy, hdx, hdy, hdxy⟩ := hP
    fin_cases i
    · have hm : ∀ x y, evalComplexPoly (P * MvPolynomial.X (0 : Fin 2)) x y =
          evalComplexPoly P x y * (x : ℂ) := fun _ _ ↦ by simp [evalComplexPoly]
      refine ⟨fun x y ↦ Fx x y * (x : ℂ) + evalComplexPoly P x y * 1,
        fun x y ↦ Fy x y * (x : ℂ), fun x y ↦ Fxy x y * (x : ℂ) + Fy x y * 1,
        (hcP.mul hcx).congr fun w ↦ (hm w.1 w.2).symm,
        (hcFx.mul hcx).add (hcP.mul continuous_const), hcFy.mul hcx,
        (hcFxy.mul hcx).add (hcFy.mul continuous_const),
        fun x y ↦ ((hdx x y).mul (hasDerivAt_ofReal x)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ hm s y),
        fun x y ↦ ((hdy x y).mul_const (x : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ hm x s),
        fun x y ↦ ((hdxy x y).mul_const (x : ℂ)).add ((hdy x y).mul_const 1)⟩
    · have hm : ∀ x y, evalComplexPoly (P * MvPolynomial.X (1 : Fin 2)) x y =
          evalComplexPoly P x y * (y : ℂ) := fun _ _ ↦ by simp [evalComplexPoly]
      refine ⟨fun x y ↦ Fx x y * (y : ℂ),
        fun x y ↦ Fy x y * (y : ℂ) + evalComplexPoly P x y * 1,
        fun x y ↦ Fxy x y * (y : ℂ) + Fx x y * 1,
        (hcP.mul hcy).congr fun w ↦ (hm w.1 w.2).symm, hcFx.mul hcy,
        (hcFy.mul hcy).add (hcP.mul continuous_const),
        (hcFxy.mul hcy).add (hcFx.mul continuous_const),
        fun x y ↦ ((hdx x y).mul_const (y : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ hm s y),
        fun x y ↦ ((hdy x y).mul (hasDerivAt_ofReal y)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ hm x s),
        fun x y ↦ (hdxy x y).mul (hasDerivAt_ofReal y)⟩

private lemma eVariationOn_Icc_le_of_lip {g : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖g x - g y‖ ≤ L * |x - y|) :
    eVariationOn g (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal L := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * (u (i + 1) - u i)) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [edist_dist, dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal (by
            simpa [abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))] using
              hlip (u (i + 1)) (hus (i + 1)) (u i) (hus i))
    _ = ENNReal.ofReal (L * (u n - u 0)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg hL (sub_nonneg.mpr (hu (Nat.le_succ i))),
          ← Finset.mul_sum, Finset.sum_range_sub u]
    _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal (by nlinarith [(hus n).2, (hus 0).1])

private lemma norm_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℂ} {a b C : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hC : ∀ x ∈ Set.Icc a b, ‖f' x‖ ≤ C)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    ‖f u - f v‖ ≤ C * |u - v| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc a b)
    (fun x hx ↦ (hd x hx).differentiableAt)
    (fun x hx ↦ (hd x hx).deriv ▸ hC x hx) (convex_Icc a b) hv hu

private lemma abs_variation_slice_diff_le_of_deriv {p : PlanarBV unitSquare}
    (F Fx Fxy : ℝ → ℝ → ℂ)
    (hF : ∀ z : unitSquare, p z = F (z : ℂ).re (z : ℂ).im)
    (hdx : ∀ x y : ℝ, HasDerivAt (fun s : ℝ ↦ F s y) (Fx x y) x)
    (hdy : ∀ x y : ℝ, HasDerivAt (fun s : ℝ ↦ Fx x s) (Fxy x y) y)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖Fxy x y‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(p.restrict (horizSlice_subset ht)).variation -
      (p.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation| ≤ M * t := by
  let q : ℝ → ℂ := fun x ↦ F x t - F x 0
  have hq_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖Fx x t - Fx x 0‖ ≤ M * t := fun x hx ↦ by
    simpa [sub_zero, abs_of_nonneg ht.1] using norm_sub_le_of_hasDerivAt_bound
      (f := fun y ↦ Fx x y) (f' := fun y ↦ Fxy x y) (C := M) (fun y _ ↦ hdy x y)
      (fun y hy ↦ hM x hx y ⟨hy.1, hy.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩
  have hvar_q : eVariationOn q (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (M * t) :=
    eVariationOn_Icc_le_of_lip (mul_nonneg hM0 ht.1) fun x₁ hx₁ x₂ hx₂ ↦
      norm_sub_le_of_hasDerivAt_bound (fun x _ ↦ (hdx x t).sub (hdx x 0)) hq_bd hx₁ hx₂
  have hslice_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
      ENNReal.ofReal (p.restrict (horizSlice_subset hs)).variation =
        ePlanarVar (σ := Complex.ofReal '' Set.Icc (0 : ℝ) 1) (fun z ↦ F z.1.re s) :=
    fun s hs ↦ by
      rw [ofReal_variation_horizSlice_eq_eVariationOn s (p.restrict (horizSlice_subset hs))
        (fun x ↦ F x s) (fun x _ ↦ by
          change F x s = p ⟨(x : ℂ) + (s : ℂ) * Complex.I, _⟩; rw [hF]; simp),
        ← ePlanarVar_ofReal_image_re_eq_eVariationOn]
  let fₜ : ↥(Complex.ofReal '' Set.Icc (0 : ℝ) 1) → ℂ := fun z ↦ F z.1.re t
  let f₀ : ↥(Complex.ofReal '' Set.Icc (0 : ℝ) 1) → ℂ := fun z ↦ F z.1.re 0
  have hsub_var : ePlanarVar (fₜ - f₀) ≤ ENNReal.ofReal (M * t) := by
    rw [show fₜ - f₀ = fun z ↦ q z.1.re from rfl, ePlanarVar_ofReal_image_re_eq_eVariationOn]
    exact hvar_q
  have h1 : ePlanarVar fₜ - ePlanarVar f₀ ≤ ENNReal.ofReal (M * t) :=
    (ePlanarVar_tsub_le_sub fₜ f₀).trans hsub_var
  have h2 : ePlanarVar f₀ - ePlanarVar fₜ ≤ ENNReal.ofReal (M * t) :=
    (ePlanarVar_tsub_le_sub f₀ fₜ).trans (by
      rw [show f₀ - fₜ = -(fₜ - f₀) from funext fun z ↦ by simp [Pi.sub_apply], ePlanarVar_neg]
      exact hsub_var)
  have hconv : ∀ a b : ℝ, 0 ≤ b →
      ENNReal.ofReal a - ENNReal.ofReal b ≤ ENNReal.ofReal (M * t) → a - b ≤ M * t :=
    fun a b hb h ↦ by
      rwa [← ENNReal.ofReal_sub _ hb, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 ht.1)] at h
  rw [← hslice_eq t ht, ← hslice_eq 0 ⟨le_rfl, zero_le_one⟩] at h1 h2
  exact abs_le.mpr ⟨by linarith [hconv _ _ (PlanarBV.variation_nonneg _) h2],
    hconv _ _ (PlanarBV.variation_nonneg _) h1⟩

private lemma abs_variation_poly_horizSlice_sub_le {p : PlanarBV unitSquare}
    (hp : p ∈ polySubalgebra unitSquare isCompact_unitSquare.isBounded) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      |(p.restrict (horizSlice_subset ht)).variation -
        (p.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation| ≤ M * t := by
  obtain ⟨P, hP⟩ := mem_polySubalgebra_iff.mp hp
  obtain ⟨Fx, _, Fxy, _, _, _, hcFxy, hdx, _, hdxy⟩ := exists_poly_derivs P
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨w₀, _, hw₀⟩ := hK.exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ hcFxy.norm.continuousOn
  exact ⟨‖Fxy w₀.1 w₀.2‖, norm_nonneg _, fun t ht ↦
    abs_variation_slice_diff_le_of_deriv (evalComplexPoly P) Fx Fxy (fun z ↦ hP z)
      hdx hdxy (norm_nonneg _) (fun x hx y hy ↦ hw₀ (show (x, y) ∈ _ from ⟨hx, hy⟩)) ht⟩

/-- Horizontal-slice variation limit lemma: for every
`f ∈ AC([0, 1]²)`, `var(f, [0, 1] × {t}) → var(f, [0, 1] × {0})` as `t → 0⁺`. -/
theorem tendsto_variation_horizSlice_of_mem_planarAC
    {f : PlanarBV unitSquare} (hf : f ∈ planarAC unitSquare isCompact_unitSquare.isBounded) :
    Tendsto
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        (f.restrict (horizSlice_subset ht)).variation else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (f.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨p, hp, hfp⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  obtain ⟨M, hM0, hMp⟩ := abs_variation_poly_horizSlice_sub_le hp
  filter_upwards [Ioo_mem_nhdsGT
    (lt_min zero_lt_one (by positivity : 0 < ε / (3 * (M + 1))))] with t ht
  have hti : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
  rw [show (if h : t ∈ Set.Icc (0 : ℝ) 1 then
      (f.restrict (horizSlice_subset h)).variation else 0) =
      (f.restrict (horizSlice_subset hti)).variation by split_ifs; rfl, Real.dist_eq]
  have hres : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
      |(f.restrict (horizSlice_subset hs)).variation -
        (p.restrict (horizSlice_subset hs)).variation| < ε / 3 := fun s hs ↦ by
    have hle : (f.restrict (horizSlice_subset hs) - p.restrict (horizSlice_subset hs)).variation ≤
        ‖f - p‖ := by
      rw [← map_sub]
      exact (PlanarBV.variation_restrict_le (horizSlice_subset hs) (f - p)).trans
        (by rw [PlanarBV.norm_def]; linarith [(f - p).supNorm_nonneg])
    exact ((PlanarBV.abs_variation_sub_variation_le _ _).trans hle).trans_lt
      (by rwa [← dist_eq_norm])
  have hMt : M * t < ε / 3 := by
    have := (lt_div_iff₀ (by positivity : 0 < 3 * (M + 1))).mp (ht.2.trans_le (min_le_right _ _))
    nlinarith [ht.1]
  have h1 := hres t hti; have h2 := hMp t hti; have h3 := hres 0 ⟨le_rfl, zero_le_one⟩
  have htri1 := abs_sub_le (f.restrict (horizSlice_subset hti)).variation
    (p.restrict (horizSlice_subset hti)).variation
    (f.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation
  have htri2 := abs_sub_le (p.restrict (horizSlice_subset hti)).variation
    (p.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation
    (f.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation
  rw [abs_sub_comm] at h3; linarith

/-- Subtype-indexed form of  on `Set.Icc (0 : ℝ) 1`. -/
theorem tendsto_variation_horizSlice_subtype_of_mem_planarAC
    {f : PlanarBV unitSquare} (hf : f ∈ planarAC unitSquare isCompact_unitSquare.isBounded) :
    Tendsto
      (fun t : Set.Icc (0 : ℝ) 1 ↦ (f.restrict (horizSlice_subset t.2)).variation)
      (𝓝[>] (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1))
      (𝓝 (f.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation) := by
  have hcoe : Tendsto (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)
      (𝓝[>] (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.continuousWithinAt, eventually_nhdsWithin_of_forall fun _ ht ↦ ht⟩
  exact ((tendsto_variation_horizSlice_of_mem_planarAC hf).comp hcoe).congr'
    (Eventually.of_forall fun t ↦ by dsimp; split_ifs with h; exacts [rfl, absurd t.2 h])

/-! ### Ashton's dyadic sawtooth function in `Lip([0, 1]²) \ AC([0, 1]²)` -/

/-- The `1`-periodic sawtooth wave `ψ(x) = |x - round x|`. -/
def sawtoothWave (x : ℝ) : ℝ := |x - (round x : ℝ)|
theorem sawtoothWave_def (x : ℝ) : sawtoothWave x = |x - (round x : ℝ)| := by rfl
theorem sawtoothWave_nonneg (x : ℝ) : 0 ≤ sawtoothWave x := abs_nonneg _
theorem sawtoothWave_le_half (x : ℝ) : sawtoothWave x ≤ 1 / 2 := abs_sub_round x

theorem sawtoothWave_le_abs_sub_int (x : ℝ) (k : ℤ) : sawtoothWave x ≤ |x - (k : ℝ)| := by
  rw [sawtoothWave_def]; by_cases hk : k = round x
  · subst hk; exact le_rfl
  · have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      simpa [Int.cast_abs, Int.cast_sub] using
        (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk) : (1 : ℝ) ≤ _)
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      calc |(k : ℝ) - (round x : ℝ)| = |(x - (round x : ℝ)) - (x - (k : ℝ))| := by ring_nf
        _ ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := abs_sub _ _
    linarith [abs_sub_round x]

theorem sawtoothWave_add_one (x : ℝ) : sawtoothWave (x + 1) = sawtoothWave x := by
  rw [sawtoothWave_def, sawtoothWave_def, round_add_one]; push_cast; ring_nf

theorem sawtoothWave_eq_abs_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    sawtoothWave x = |x| := by
  refine le_antisymm (by simpa using sawtoothWave_le_abs_sub_int x 0) ?_
  rw [sawtoothWave_def]; by_cases h0 : round x = 0
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      simpa [Int.cast_abs] using (by exact_mod_cast Int.one_le_abs h0 : (1 : ℝ) ≤ _)
    have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have htri : |(round x : ℝ)| ≤ |x| + |x - (round x : ℝ)| := by
      calc |(round x : ℝ)| = |x - (x - (round x : ℝ))| := by ring_nf
        _ ≤ |x| + |x - (round x : ℝ)| := abs_sub _ _
    linarith

theorem sawtoothWave_int (k : ℤ) : sawtoothWave (k : ℝ) = 0 :=
  le_antisymm (by simpa using sawtoothWave_le_abs_sub_int (k : ℝ) k) (sawtoothWave_nonneg _)

theorem sawtoothWave_int_add_half (k : ℤ) : sawtoothWave ((k : ℝ) + 1 / 2) = 1 / 2 := by
  refine le_antisymm (sawtoothWave_le_half _) ?_
  rw [sawtoothWave_def]; set m : ℤ := k - round ((k : ℝ) + 1 / 2)
  rw [show (k : ℝ) + 1 / 2 - (round ((k : ℝ) + 1 / 2) : ℝ) = (m : ℝ) + 1 / 2 by
    simp only [m, Int.cast_sub]; ring]
  rcases le_or_gt (0 : ℤ) m with hm0 | hm0
  · have h0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [abs_of_nonpos (by linarith)]; linarith

theorem abs_sawtoothWave_sub_le (a b : ℝ) : |sawtoothWave a - sawtoothWave b| ≤ |a - b| := by
  have hdir : ∀ u v : ℝ, sawtoothWave u - sawtoothWave v ≤ |u - v| := fun u v ↦ by
    have hu := sawtoothWave_le_abs_sub_int u (round v)
    have htri : |u - (round v : ℝ)| ≤ |u - v| + |v - (round v : ℝ)| := by
      calc |u - (round v : ℝ)| = |(u - v) + (v - (round v : ℝ))| := by ring_nf
        _ ≤ |u - v| + |v - (round v : ℝ)| := abs_add_le _ _
    rw [sawtoothWave_def v]; linarith
  exact abs_le.mpr ⟨by have := hdir b a; rw [abs_sub_comm] at this; linarith, hdir a b⟩

private def dyadicSliceFun (n : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ n * sawtoothWave ((2 : ℝ) ^ n * x)

private lemma dyadicSliceFun_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dyadicSliceFun n x :=
  mul_nonneg (by positivity) (sawtoothWave_nonneg _)

private lemma dyadicSliceFun_le (n : ℕ) (x : ℝ) : dyadicSliceFun n x ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [dyadicSliceFun, pow_succ]
  exact mul_le_mul_of_nonneg_left (sawtoothWave_le_half _) (by positivity)

private lemma abs_dyadicSliceFun_sub_le (n : ℕ) (a b : ℝ) :
    |dyadicSliceFun n a - dyadicSliceFun n b| ≤ |a - b| := by
  rw [dyadicSliceFun, dyadicSliceFun, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
  calc (1 / 2 : ℝ) ^ n * |sawtoothWave ((2 : ℝ) ^ n * a) - sawtoothWave ((2 : ℝ) ^ n * b)|
      ≤ (1 / 2 : ℝ) ^ n * |(2 : ℝ) ^ n * a - (2 : ℝ) ^ n * b| :=
        mul_le_mul_of_nonneg_left (abs_sawtoothWave_sub_le _ _) (by positivity)
    _ = ((1 / 2 : ℝ) * 2) ^ n * |a - b| := by
        rw [mul_pow, ← mul_sub, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n), mul_assoc]
    _ = |a - b| := by norm_num

private def dyadicIndex (y : ℝ) : ℕ := Nat.floor (-(Real.log y / Real.log 2))

private lemma dyadicIndex_spec {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (1 / 2 : ℝ) ^ (dyadicIndex y + 1) < y ∧ y ≤ (1 / 2 : ℝ) ^ dyadicIndex y := by
  set n := dyadicIndex y; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnn : 0 ≤ -(Real.log y / Real.log 2) :=
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hy0.le hy1) hlog2.le)
  have hle : (n : ℝ) * Real.log 2 ≤ -Real.log y := by
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le hnn) hlog2.le
    rwa [neg_mul, div_mul_cancel₀ _ hlog2.ne'] at h
  have hlt : -Real.log y < ((n : ℝ) + 1) * Real.log 2 := by
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (-(Real.log y / Real.log 2))) hlog2
    rwa [neg_mul, div_mul_cancel₀ _ hlog2.ne'] at h
  have hexp : ∀ k : ℕ, Real.exp (-((k : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      one_div, inv_pow]
  refine ⟨?_, ?_⟩
  · have h1 := Real.exp_lt_exp.mpr (show -(((n + 1 : ℕ) : ℝ) * Real.log 2) < Real.log y by
      push_cast; linarith)
    rwa [Real.exp_log hy0, hexp (n + 1)] at h1
  · have h1 := Real.exp_le_exp.mpr (show Real.log y ≤ -((n : ℝ) * Real.log 2) by linarith)
    rwa [Real.exp_log hy0, hexp n] at h1

private lemma dyadicIndex_eq_of_mem {n : ℕ} {y : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (n + 1) < y) (hhi : y ≤ (1 / 2 : ℝ) ^ n) : dyadicIndex y = n := by
  obtain ⟨h1, h2⟩ := dyadicIndex_spec (lt_trans (by positivity) hlo)
    (hhi.trans (pow_le_one₀ (by norm_num) (by norm_num)))
  set m := dyadicIndex y; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega); linarith
  · have : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega); linarith

private def dyadicInterp (n : ℕ) (x y : ℝ) : ℝ :=
  (1 - ((2 : ℝ) ^ (n + 1) * y - 1)) * dyadicSliceFun (n + 1) x +
    ((2 : ℝ) ^ (n + 1) * y - 1) * dyadicSliceFun n x

private def dyadicSawtoothReal (x y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else dyadicInterp (dyadicIndex y) x y

private lemma dyadicSawtoothReal_of_pow_half (n : ℕ) (x : ℝ) :
    dyadicSawtoothReal x ((1 / 2 : ℝ) ^ n) = dyadicSliceFun n x := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hlo : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by rw [pow_succ]; linarith
  have ht : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n - 1 = 1 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  rw [dyadicSawtoothReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos),
    dyadicIndex_eq_of_mem hlo le_rfl, dyadicInterp, ht]; ring

private lemma dyadicSawtoothReal_eq_interp {n : ℕ} {x y : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (n + 1) ≤ y) (hhi : y ≤ (1 / 2 : ℝ) ^ n) :
    dyadicSawtoothReal x y = dyadicInterp n x y := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · have ht : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) - 1 = 0 := by rw [← mul_pow]; norm_num
    rw [dyadicSawtoothReal_of_pow_half (n + 1) x, dyadicInterp, ht]; ring
  · rw [dyadicSawtoothReal,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (lt_trans (by positivity) hlt)),
      dyadicIndex_eq_of_mem hlt hhi]

private lemma interp_param_mem_Icc {n : ℕ} {y : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (n + 1) ≤ y) (hhi : y ≤ (1 / 2 : ℝ) ^ n) :
    0 ≤ (2 : ℝ) ^ (n + 1) * y - 1 ∧ (2 : ℝ) ^ (n + 1) * y - 1 ≤ 1 := by
  have h1 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n = 2 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  have ha := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
  have hb := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
  exact ⟨by linarith, by linarith⟩

private lemma dyadicSawtoothReal_bounds {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ dyadicSawtoothReal x y ∧ dyadicSawtoothReal x y ≤ y := by
  rcases eq_or_lt_of_le hy0 with rfl | hpos
  · simp [dyadicSawtoothReal]
  · obtain ⟨hlo, hhi⟩ := dyadicIndex_spec hpos hy1
    obtain ⟨ht0, ht1⟩ := interp_param_mem_Icc hlo.le hhi
    rw [dyadicSawtoothReal_eq_interp hlo.le hhi, dyadicInterp]
    have hgn1 : dyadicSliceFun (dyadicIndex y + 1) x ≤ (1 / 2 : ℝ) ^ (dyadicIndex y + 1) :=
      (dyadicSliceFun_le _ x).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
    exact ⟨add_nonneg (mul_nonneg (by linarith) (dyadicSliceFun_nonneg _ _))
      (mul_nonneg ht0 (dyadicSliceFun_nonneg _ _)),
      by nlinarith [dyadicSliceFun_le (dyadicIndex y) x]⟩

private lemma abs_dyadicSawtoothReal_x_sub_le (x₁ x₂ : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |dyadicSawtoothReal x₁ y - dyadicSawtoothReal x₂ y| ≤ |x₁ - x₂| := by
  rcases eq_or_lt_of_le hy0 with rfl | hpos
  · simp [dyadicSawtoothReal]
  · obtain ⟨hlo, hhi⟩ := dyadicIndex_spec hpos hy1
    obtain ⟨ht0, ht1⟩ := interp_param_mem_Icc hlo.le hhi
    rw [dyadicSawtoothReal_eq_interp hlo.le hhi, dyadicSawtoothReal_eq_interp hlo.le hhi]
    simp only [dyadicInterp]; set n := dyadicIndex y; set t := (2 : ℝ) ^ (n + 1) * y - 1
    calc |(1 - t) * dyadicSliceFun (n + 1) x₁ + t * dyadicSliceFun n x₁ -
            ((1 - t) * dyadicSliceFun (n + 1) x₂ + t * dyadicSliceFun n x₂)|
        = |(1 - t) * (dyadicSliceFun (n + 1) x₁ - dyadicSliceFun (n + 1) x₂) +
            t * (dyadicSliceFun n x₁ - dyadicSliceFun n x₂)| := by ring_nf
      _ ≤ (1 - t) * |dyadicSliceFun (n + 1) x₁ - dyadicSliceFun (n + 1) x₂| +
            t * |dyadicSliceFun n x₁ - dyadicSliceFun n x₂| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * |x₁ - x₂| + t * |x₁ - x₂| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_dyadicSliceFun_sub_le _ _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (abs_dyadicSliceFun_sub_le _ _ _) ht0)
      _ = |x₁ - x₂| := by ring

private lemma abs_dyadicInterp_y_sub_le (n : ℕ) (x y₁ y₂ : ℝ) :
    |dyadicInterp n x y₂ - dyadicInterp n x y₁| ≤ |y₂ - y₁| := by
  rw [show dyadicInterp n x y₂ - dyadicInterp n x y₁ =
      ((2 : ℝ) ^ (n + 1) * (dyadicSliceFun n x - dyadicSliceFun (n + 1) x)) * (y₂ - y₁) by
    simp only [dyadicInterp]; ring, abs_mul]
  have hgn11 : dyadicSliceFun (n + 1) x ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    (dyadicSliceFun_le (n + 1) x).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
  have habs : |dyadicSliceFun n x - dyadicSliceFun (n + 1) x| ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    abs_le.mpr ⟨by linarith [dyadicSliceFun_nonneg n x],
      by linarith [dyadicSliceFun_le n x, dyadicSliceFun_nonneg (n + 1) x]⟩
  have hslope : |(2 : ℝ) ^ (n + 1) * (dyadicSliceFun n x - dyadicSliceFun (n + 1) x)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))]
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
  nlinarith [abs_nonneg (y₂ - y₁)]

private lemma abs_dyadicSawtoothReal_y_sub_pow_le (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    {k : ℕ} (hk : dyadicIndex y ≤ k) :
    |dyadicSawtoothReal x y - dyadicSawtoothReal x ((1 / 2 : ℝ) ^ (k + 1))| ≤
      y - (1 / 2 : ℝ) ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨hlo, hhi⟩ := dyadicIndex_spec hy0 hy1
    rw [dyadicSawtoothReal_eq_interp hlo.le hhi, dyadicSawtoothReal_eq_interp le_rfl
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))]
    exact (abs_dyadicInterp_y_sub_le _ _ _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr hlo.le))
  | succ k _ ih =>
    have hle : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    have hstep : |dyadicSawtoothReal x ((1 / 2 : ℝ) ^ (k + 1)) -
        dyadicSawtoothReal x ((1 / 2 : ℝ) ^ (k + 2))| ≤
        (1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ (k + 2) := by
      rw [dyadicSawtoothReal_eq_interp (n := k + 1) hle le_rfl,
        dyadicSawtoothReal_eq_interp (n := k + 1) le_rfl hle]
      exact (abs_dyadicInterp_y_sub_le _ _ _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr hle))
    have htri := abs_add_le
      (dyadicSawtoothReal x y - dyadicSawtoothReal x ((1 / 2 : ℝ) ^ (k + 1)))
      (dyadicSawtoothReal x ((1 / 2 : ℝ) ^ (k + 1)) -
        dyadicSawtoothReal x ((1 / 2 : ℝ) ^ (k + 2)))
    rw [sub_add_sub_cancel] at htri; linarith

private lemma abs_dyadicSawtoothReal_y_sub_le (x : ℝ) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |dyadicSawtoothReal x y₁ - dyadicSawtoothReal x y₂| ≤ |y₁ - y₂| := by
  suffices hord : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      |dyadicSawtoothReal x b - dyadicSawtoothReal x a| ≤ b - a by
    rcases le_total y₁ y₂ with hle | hle
    · rw [abs_sub_comm, abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hord y₁ y₂ hy₁ hy₂ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord y₂ y₁ hy₂ hy₁ hle
  intro a b ha hb hab
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · have h0 : dyadicSawtoothReal x 0 = 0 := by simp [dyadicSawtoothReal]
    have hbd := dyadicSawtoothReal_bounds (x := x) hb.1 hb.2
    rw [h0, sub_zero, sub_zero, abs_of_nonneg hbd.1]; exact hbd.2
  · have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    obtain ⟨ha_lo, ha_hi⟩ := dyadicIndex_spec ha0 ha.2
    obtain ⟨hb_lo, hb_hi⟩ := dyadicIndex_spec hb0 hb.2
    set n₁ := dyadicIndex a; set n₂ := dyadicIndex b
    have hn_le : n₂ ≤ n₁ := by
      by_contra hlt; push Not at hlt
      have : (1 / 2 : ℝ) ^ n₂ ≤ (1 / 2 : ℝ) ^ (n₁ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega); linarith
    rcases eq_or_lt_of_le hn_le with heq | hlt
    · rw [dyadicSawtoothReal_eq_interp (heq ▸ hb_lo.le) (heq ▸ hb_hi),
        dyadicSawtoothReal_eq_interp ha_lo.le ha_hi]
      exact (abs_dyadicInterp_y_sub_le n₁ x a b).trans_eq (abs_of_nonneg (sub_nonneg.mpr hab))
    · have h1 := abs_dyadicSawtoothReal_y_sub_pow_le x hb0 hb.2 (show n₂ ≤ n₁ - 1 by omega)
      rw [show n₁ - 1 + 1 = n₁ by omega] at h1
      have h2 : |dyadicSawtoothReal x ((1 / 2 : ℝ) ^ n₁) - dyadicSawtoothReal x a| ≤
          (1 / 2 : ℝ) ^ n₁ - a := by
        rw [dyadicSawtoothReal_eq_interp (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_succ _)) le_rfl, dyadicSawtoothReal_eq_interp ha_lo.le ha_hi]
        exact (abs_dyadicInterp_y_sub_le n₁ x a _).trans_eq (abs_of_nonneg (sub_nonneg.mpr ha_hi))
      have htri := abs_add_le (dyadicSawtoothReal x b - dyadicSawtoothReal x ((1 / 2 : ℝ) ^ n₁))
        (dyadicSawtoothReal x ((1 / 2 : ℝ) ^ n₁) - dyadicSawtoothReal x a)
      rw [sub_add_sub_cancel] at htri; linarith

/-- Ashton's dyadic sawtooth function `f : [0, 1]² → ℂ`. -/
def dyadicSawtooth (z : unitSquare) : ℂ :=
  if (z : ℂ).im ≤ 0 then 0
  else
    let n : ℕ := Nat.floor (-(Real.log (z : ℂ).im / Real.log 2))
    let t : ℝ := (2 : ℝ) ^ (n + 1) * (z : ℂ).im - 1
    (((1 - t) * ((1 / 2 : ℝ) ^ (n + 1) * sawtoothWave ((2 : ℝ) ^ (n + 1) * (z : ℂ).re)) +
      t * ((1 / 2 : ℝ) ^ n * sawtoothWave ((2 : ℝ) ^ n * (z : ℂ).re)) : ℝ) : ℂ)

theorem dyadicSawtooth_def :
    dyadicSawtooth = fun z : unitSquare ↦
      if (z : ℂ).im ≤ 0 then (0 : ℂ)
      else
        let n : ℕ := Nat.floor (-(Real.log (z : ℂ).im / Real.log 2))
        let t : ℝ := (2 : ℝ) ^ (n + 1) * (z : ℂ).im - 1
        (((1 - t) * ((1 / 2 : ℝ) ^ (n + 1) * sawtoothWave ((2 : ℝ) ^ (n + 1) * (z : ℂ).re)) +
          t * ((1 / 2 : ℝ) ^ n * sawtoothWave ((2 : ℝ) ^ n * (z : ℂ).re)) : ℝ) : ℂ) := by rfl

private lemma dyadicSawtooth_eq_real (z : unitSquare) :
    dyadicSawtooth z = Complex.ofReal (dyadicSawtoothReal (z : ℂ).re (z : ℂ).im) := by
  rw [dyadicSawtooth, dyadicSawtoothReal]; split_ifs
  exacts [Complex.ofReal_zero.symm, rfl]

private lemma ofReal_add_I_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
private lemma ofReal_add_I_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

theorem dyadicSawtooth_apply_zero (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dyadicSawtooth ⟨(x : ℂ), mem_unitSquare_iff.mpr ⟨by simpa using hx, by simp⟩⟩ = 0 := by
  rw [dyadicSawtooth_eq_real]; simp [dyadicSawtoothReal]

theorem dyadicSawtooth_apply_pow_half (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dyadicSawtooth ⟨(x : ℂ) + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I,
      mem_unitSquare_iff.mpr ⟨by rw [ofReal_add_I_re]; exact hx,
        by rw [ofReal_add_I_im]
           exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩⟩ =
      Complex.ofReal ((1 / 2 : ℝ) ^ n * sawtoothWave ((2 : ℝ) ^ n * x)) := by
  rw [dyadicSawtooth_eq_real]
  exact congrArg Complex.ofReal ((congrArg₂ dyadicSawtoothReal
    (ofReal_add_I_re x _) (ofReal_add_I_im x _)).trans (dyadicSawtoothReal_of_pow_half n x))

/-- Ashton's dyadic sawtooth function is `√2`-Lipschitz in the Euclidean metric on `[0, 1]²`. -/
theorem norm_dyadicSawtooth_sub_le (z w : unitSquare) :
    ‖dyadicSawtooth z - dyadicSawtooth w‖ ≤ Real.sqrt 2 * ‖(z : ℂ) - w‖ := by
  rw [dyadicSawtooth_eq_real, dyadicSawtooth_eq_real, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hz := mem_unitSquare_iff.mp z.2; have hw := mem_unitSquare_iff.mp w.2
  have htri : |dyadicSawtoothReal (z : ℂ).re (z : ℂ).im -
      dyadicSawtoothReal (w : ℂ).re (w : ℂ).im| ≤
      |(z : ℂ).re - (w : ℂ).re| + |(z : ℂ).im - (w : ℂ).im| := by
    have h1 := abs_add_le
      (dyadicSawtoothReal (z : ℂ).re (z : ℂ).im - dyadicSawtoothReal (w : ℂ).re (z : ℂ).im)
      (dyadicSawtoothReal (w : ℂ).re (z : ℂ).im - dyadicSawtoothReal (w : ℂ).re (w : ℂ).im)
    rw [sub_add_sub_cancel] at h1
    exact h1.trans (add_le_add (abs_dyadicSawtoothReal_x_sub_le _ _ hz.2.1 hz.2.2)
      (abs_dyadicSawtoothReal_y_sub_le _ hz.2 hw.2))
  have hns : ‖(z : ℂ) - w‖ ^ 2 =
      ((z : ℂ).re - (w : ℂ).re) ^ 2 + ((z : ℂ).im - (w : ℂ).im) ^ 2 := by
    have h := Complex.normSq_eq_norm_sq ((z : ℂ) - w)
    rw [Complex.normSq_apply] at h; simp only [Complex.sub_re, Complex.sub_im] at h; nlinarith
  have hnonneg : 0 ≤ Real.sqrt 2 * ‖(z : ℂ) - w‖ := by positivity
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs ((z : ℂ).re - (w : ℂ).re),
    sq_abs ((z : ℂ).im - (w : ℂ).im),
    sq_nonneg (|(z : ℂ).re - (w : ℂ).re| - |(z : ℂ).im - (w : ℂ).im|),
    sq_nonneg ((|(z : ℂ).re - (w : ℂ).re| + |(z : ℂ).im - (w : ℂ).im|) -
      Real.sqrt 2 * ‖(z : ℂ) - w‖)]

theorem memPlanarLip_dyadicSawtooth : MemPlanarLip dyadicSawtooth := by
  rw [memPlanarLip_iff]
  have hsup : eSupNorm dyadicSawtooth ≤ ENNReal.ofReal 1 := eSupNorm_le_iff.mpr fun z ↦ by
    have hz := mem_unitSquare_iff.mp z.2
    have hbd := dyadicSawtoothReal_bounds (x := (z : ℂ).re) hz.2.1 hz.2.2
    rw [coe_nnnorm_eq_ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [dyadicSawtooth_eq_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbd.1]
    exact hbd.2.trans hz.2.2
  have hlip : ePlanarLipConst dyadicSawtooth ≤ ENNReal.ofReal (Real.sqrt 2) :=
    ePlanarLipConst_le_iff.mpr fun z w ↦ by
      have hed : edist z w = ENNReal.ofReal ‖(z : ℂ) - w‖ := by
        change edist (z : ℂ) (w : ℂ) = _; rw [edist_dist, dist_eq_norm]
      rw [edist_dist, dist_eq_norm, hed, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
      exact ENNReal.ofReal_le_ofReal (norm_dyadicSawtooth_sub_le z w)
  exact ⟨hsup.trans_lt ENNReal.ofReal_lt_top, hlip.trans_lt ENNReal.ofReal_lt_top⟩

/-- Ashton's dyadic sawtooth function as an element of `PlanarLip unitSquare`. -/
def dyadicSawtoothLip : PlanarLip unitSquare := ⟨dyadicSawtooth, memPlanarLip_dyadicSawtooth⟩
@[simp, grind =] theorem dyadicSawtoothLip_apply (z : unitSquare) :
    dyadicSawtoothLip z = dyadicSawtooth z := by rfl

/-- Ashton's dyadic sawtooth function as an element of `PlanarBV unitSquare`. -/
def dyadicSawtoothBV : PlanarBV unitSquare :=
  dyadicSawtoothLip.toPlanarBV isCompact_unitSquare.isBounded
@[simp, grind =] theorem dyadicSawtoothBV_apply (z : unitSquare) :
    dyadicSawtoothBV z = dyadicSawtooth z := by rfl

/-- Counterexample refuting the paper's Euclidean Lipschitz-constant claim `L(f) = 1`: at
`z₁ = 1/2 + i` and `z₂ = 3/8 + (7/8)i`, the Euclidean ratio is `3 / (2 √2) > 1`. -/
theorem dyadicSawtooth_lip_ratio_gt_one :
    ∃ z₁ z₂ : unitSquare, z₁ ≠ z₂ ∧
      1 < ‖dyadicSawtooth z₁ - dyadicSawtooth z₂‖ / ‖(z₁ : ℂ) - z₂‖ := by
  let z₁ : unitSquare :=
    ⟨(1 / 2 : ℂ) + Complex.I, mem_unitSquare_iff.mpr ⟨by simp; norm_num, by simp⟩⟩
  let z₂ : unitSquare := ⟨(3 / 8 : ℂ) + (7 / 8 : ℂ) * Complex.I,
    mem_unitSquare_iff.mpr ⟨by simp; norm_num, by simp; norm_num⟩⟩
  have hv₁ : dyadicSawtooth z₁ = (1 / 2 : ℂ) := by
    rw [dyadicSawtooth_eq_real, show (z₁ : ℂ).re = 1 / 2 by simp [z₁],
      show (z₁ : ℂ).im = (1 / 2 : ℝ) ^ 0 by simp [z₁], dyadicSawtoothReal_of_pow_half 0 (1 / 2),
      dyadicSliceFun, pow_zero, one_mul, pow_zero, one_mul,
      sawtoothWave_eq_abs_of_mem_Icc (by norm_num)]
    norm_num
  have hv₂ : dyadicSawtooth z₂ = (5 / 16 : ℂ) := by
    rw [dyadicSawtooth_eq_real, show (z₂ : ℂ).re = 3 / 8 by simp [z₂],
      show (z₂ : ℂ).im = 7 / 8 by simp [z₂],
      dyadicSawtoothReal_eq_interp (n := 0) (by norm_num) (by norm_num), dyadicInterp,
      dyadicSliceFun, dyadicSliceFun, show sawtoothWave ((2 : ℝ) ^ 0 * (3 / 8)) = 3 / 8 by
        rw [pow_zero, one_mul, sawtoothWave_eq_abs_of_mem_Icc (by norm_num)]; norm_num,
      show sawtoothWave ((2 : ℝ) ^ 1 * (3 / 8)) = 1 / 4 by
        rw [show (2 : ℝ) ^ 1 * (3 / 8) = (-1 / 4 : ℝ) + 1 by norm_num, sawtoothWave_add_one,
          sawtoothWave_eq_abs_of_mem_Icc (by norm_num)]; norm_num]
    norm_num
  have hdz : (z₁ : ℂ) - z₂ = (1 / 8 : ℂ) + (1 / 8 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z₁, z₂] <;> norm_num
  have hnz : ‖(z₁ : ℂ) - z₂‖ = Real.sqrt 2 / 8 := by
    have hsq : ‖(1 / 8 : ℂ) + (1 / 8 : ℂ) * Complex.I‖ ^ 2 = (Real.sqrt 2 / 8) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hdz]
    nlinarith [sq_nonneg (‖(1 / 8 : ℂ) + (1 / 8 : ℂ) * Complex.I‖ - Real.sqrt 2 / 8),
      norm_nonneg ((1 / 8 : ℂ) + (1 / 8 : ℂ) * Complex.I), Real.sqrt_nonneg 2]
  have hnf : ‖dyadicSawtooth z₁ - dyadicSawtooth z₂‖ = 3 / 16 := by
    rw [hv₁, hv₂, show ((1 / 2 : ℂ) - (5 / 16 : ℂ)) = ((3 / 16 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine ⟨z₁, z₂, fun h ↦ by
    have hre := congrArg (fun z : unitSquare ↦ (z : ℂ).re) h
    simp [z₁, z₂] at hre; norm_num at hre, ?_⟩
  rw [hnf, hnz, lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Consequently, the Euclidean Lipschitz constant of `dyadicSawtoothLip` satisfies `1 < L(f)`. -/
theorem one_lt_lipConst_dyadicSawtoothLip : 1 < dyadicSawtoothLip.lipConst := by
  obtain ⟨z₁, z₂, hne, hgt⟩ := dyadicSawtooth_lip_ratio_gt_one
  have hpos : 0 < ‖(z₁ : ℂ) - z₂‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h))
  have h1 := dyadicSawtoothLip.norm_sub_apply_le_lipConst_mul z₁ z₂
  rw [dyadicSawtoothLip_apply, dyadicSawtoothLip_apply] at h1
  exact hgt.trans_le ((div_le_iff₀ hpos).mpr h1)

/-- Each dyadic height `(1/2)^n` lies in `[0, 1]`. -/
theorem pow_half_mem_Icc (n : ℕ) : (1 / 2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- On each dyadic horizontal slice `σ_{2^{-n}}`, Ashton's dyadic sawtooth function has planar
variation equal to `1`. -/
theorem variation_dyadicSawtooth_slice_pow (n : ℕ) :
    (dyadicSawtoothBV.restrict (horizSlice_subset (pow_half_mem_Icc n))).variation = 1 := by
  have hvar_eq :
      ENNReal.ofReal
        (dyadicSawtoothBV.restrict (horizSlice_subset (pow_half_mem_Icc n))).variation =
      eVariationOn (fun x : ℝ ↦ (dyadicSliceFun n x : ℂ)) (Set.Icc (0 : ℝ) 1) :=
    ofReal_variation_horizSlice_eq_eVariationOn ((1 / 2 : ℝ) ^ n) _ _ fun x hx ↦
      (dyadicSawtooth_apply_pow_half n x hx).symm
  have hle : eVariationOn (fun x : ℝ ↦ (dyadicSliceFun n x : ℂ)) (Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal 1 := eVariationOn_Icc_le_of_lip zero_le_one fun x _ y _ ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact abs_dyadicSliceFun_sub_le n x y
  have hge : ENNReal.ofReal 1 ≤
      eVariationOn (fun x : ℝ ↦ (dyadicSliceFun n x : ℂ)) (Set.Icc (0 : ℝ) 1) := by
    let N : ℕ := 2 ^ (n + 1); let u : ℕ → ℝ := fun k ↦ ((min k N : ℕ) : ℝ) / (N : ℝ)
    have hNpos : (0 : ℝ) < N := by positivity
    have hu_mono : Monotone u := fun _ _ hij ↦
      div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right N hij) hNpos.le
    have hu_mem : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
        (div_le_one hNpos).mpr (by exact_mod_cast min_le_right k N)⟩
    have hval : ∀ m : ℕ, sawtoothWave ((m : ℝ) / 2) = if Even m then 0 else 1 / 2 := fun m ↦ by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨r, rfl⟩ h,
          show (((r + r : ℕ) : ℝ) / 2) = ((r : ℤ) : ℝ) by push_cast; ring, sawtoothWave_int]
      · rw [ite_eq_right_iff.mpr fun ⟨s, hs⟩ ↦ by omega,
          show (((2 * r + 1 : ℕ) : ℝ) / 2) = ((r : ℤ) : ℝ) + 1 / 2 by push_cast; ring,
          sawtoothWave_int_add_half]
    have hstep : ∀ k < N,
        edist ((dyadicSliceFun n (u (k + 1)) : ℝ) : ℂ) ((dyadicSliceFun n (u k) : ℝ) : ℂ) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun k hk ↦ by
      have huk : u k = (k : ℝ) / N := by dsimp [u]; rw [Nat.min_eq_left hk.le]
      have huk1 : u (k + 1) = ((k + 1 : ℕ) : ℝ) / N := by
        dsimp [u]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      have hmul : ∀ m : ℕ, (2 : ℝ) ^ n * ((m : ℝ) / N) = (m : ℝ) / 2 := fun m ↦ by
        rw [show (N : ℝ) = (2 : ℝ) ^ n * 2 by dsimp [N]; push_cast; rw [pow_succ]]; field_simp
      rw [edist_dist, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        huk, huk1, dyadicSliceFun, dyadicSliceFun, hmul (k + 1), hmul k, hval (k + 1), hval k]
      congr 1; by_cases hev : Even k <;> simp [hev, Nat.even_add_one, pow_succ]
    have hsum : (∑ i ∈ Finset.range N,
        edist ((dyadicSliceFun n (u (i + 1)) : ℝ) : ℂ) ((dyadicSliceFun n (u i) : ℝ) : ℂ)) =
        ENNReal.ofReal 1 := by
      rw [Finset.sum_congr rfl fun i hi ↦ hstep i (Finset.mem_range.mp hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; simp only [N, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    exact hsum.symm.trans_le
      (eVariationOn.sum_le (f := fun x : ℝ ↦ (dyadicSliceFun n x : ℂ)) hu_mono hu_mem)
  exact (ENNReal.ofReal_eq_ofReal_iff (PlanarBV.variation_nonneg _) zero_le_one).mp
    (hvar_eq.trans (le_antisymm hle hge))

/-- On the bottom slice `σ_0 = [0, 1] × {0}`, Ashton's dyadic sawtooth function has variation
`0`. -/
theorem variation_dyadicSawtooth_slice_zero :
    (dyadicSawtoothBV.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩)).variation = 0 := by
  have hzero : dyadicSawtoothBV.restrict (horizSlice_subset ⟨le_rfl, zero_le_one⟩) = 0 := by
    ext z; change dyadicSawtooth ⟨z.1, horizSlice_subset ⟨le_rfl, zero_le_one⟩ z.2⟩ = 0
    rw [dyadicSawtooth_eq_real,
      show (⟨z.1, horizSlice_subset ⟨le_rfl, zero_le_one⟩ z.2⟩ : unitSquare).1.im = 0 from z.2.2]
    simp [dyadicSawtoothReal]
  rw [hzero, PlanarBV.variation_zero]

/-- Ashton's dyadic sawtooth function belongs to `Lip([0, 1]²) ⊆ BV([0, 1]²)` but not to
`AC([0, 1]²)`. -/
theorem dyadicSawtoothBV_not_mem_planarAC :
    dyadicSawtoothBV ∉ planarAC unitSquare isCompact_unitSquare.isBounded := by
  intro hmem
  have hlim := tendsto_variation_horizSlice_of_mem_planarAC hmem
  rw [variation_dyadicSawtooth_slice_zero] at hlim
  have hseq : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n ↦ pow_pos (by norm_num) n⟩
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    (hlim.comp hseq).congr' (Eventually.of_forall fun n ↦ by
      change (if h : (1 / 2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 then
        (dyadicSawtoothBV.restrict (horizSlice_subset h)).variation else 0) = 1
      split_ifs with h
      exacts [variation_dyadicSawtooth_slice_pow n, absurd (pow_half_mem_Icc n) h])
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

end

end Papers.arxiv_2206_00986
