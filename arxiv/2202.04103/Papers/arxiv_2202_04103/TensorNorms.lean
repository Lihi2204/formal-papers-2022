module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.RelativeEntropyCoupling
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tensor Norms, Marginal Contraction, Main $L^2$-$L^1$ Lemma, and Topological Closure

Formalizes the finite-dimensional $p$-norms on $\mathbb{R}^k$ via Mathlib's `PiLp`, the
$\ell_1$-to-$\ell_2$ norm comparison, $\ell_1$ marginal contraction, the main $L^2$-$L^1$ tensor
decoupling lemma, and the metric-space closure identity used in `arXiv:2202.04103v1`.

## Main declarations

- `Papers.arxiv_2202_04103.pNorm`: $p$-norm on finite vectors via `PiLp`.
- `Papers.arxiv_2202_04103.pmfL2Dist`: $\ell_2$ distance between finite `PMF`s.
- `Papers.arxiv_2202_04103.mixPMF`, `Papers.arxiv_2202_04103.mixProdPMF`: mixtures of a
  measurable family of finite `PMF`s and of its twofold product.
- `Papers.arxiv_2202_04103.l1Norm_le_sqrt_mul_l2Norm`: $\ell_1 \le \sqrt{k}\,\ell_2$ bound.
- `Papers.arxiv_2202_04103.pmfL1Dist_map_fst_le`: marginal contraction of $\ell_1$ distance.
- `Papers.arxiv_2202_04103.integral_pmfL2Dist_sq_le_three_mul_pmfL1Dist`: main $L^2$-$L^1$
  decoupling inequality.
- `Papers.arxiv_2202_04103.closure_image_closure_eq`: $\overline{\phi(X)} =
  \overline{\phi(\overline{X})}$ for continuous $\phi : M \to \mathbb{R}$.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- : `pNorm`, `pNorm_def`, `pNorm_eq_sum`, `pNorm_one_eq_sum`,
  `pNorm_two_eq_sqrt_sum`.
- : `l1Norm_le_sqrt_mul_l2Norm`.
- : `sum_abs_sum_sub_le`, `pmfL1Dist_map_fst_le`.
- : `integral_pmfL2Dist_sq_le_three_mul_pmfL1Dist`.
- : `closure_image_closure_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory Set

namespace Papers.arxiv_2202_04103

section Norms

/-- The $\ell_p$ norm on `ι → ℝ` for finite `ι`, defined via Mathlib's `PiLp`. -/
def pNorm {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → ℝ) : ℝ :=
  ‖WithLp.toLp (ENNReal.ofReal p) x‖

/-- Definitional unfolding of `pNorm`. -/
theorem pNorm_def {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → ℝ) :
    pNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by rfl

/-- Explicit sum-of-powers formula for `pNorm` when `1 ≤ p`. -/
theorem pNorm_eq_sum {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p)
    (x : ι → ℝ) : pNorm p x = (∑ i : ι, |x i| ^ p) ^ (1 / p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have hp0 : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  rw [pNorm_def, PiLp.norm_eq_sum hp0, ENNReal.toReal_ofReal (by linarith)]
  simp only [Real.norm_eq_abs]

/-- Specialization of `pNorm` at `p = 1`. -/
@[simp, grind =] theorem pNorm_one_eq_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    pNorm 1 x = ∑ i : ι, |x i| := by
  rw [pNorm_eq_sum le_rfl]; simp

/-- Specialization of `pNorm` at `p = 2`. -/
@[simp, grind =] theorem pNorm_two_eq_sqrt_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    pNorm 2 x = √(∑ i : ι, x i ^ 2) := by
  rw [pNorm_eq_sum (by norm_num), Real.sqrt_eq_rpow, one_div]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- Squared $\ell_2$ norm identity `pNorm 2 x ^ 2 = ∑ i, x i ^ 2`. -/
theorem pNorm_two_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    pNorm 2 x ^ 2 = ∑ i : ι, x i ^ 2 := by
  rw [pNorm_two_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))]

/-- Nonnegativity of `pNorm` for `1 ≤ p`. -/
theorem pNorm_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (x : ι → ℝ) :
    0 ≤ pNorm p x := by
  rw [pNorm_eq_sum hp]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

/-- **Lemma `lem:onetwonorms`**: for any finite vector `x : ι → ℝ`,
$\|x\|_1 \le \sqrt{|\iota|}\,\|x\|_2$. -/
theorem l1Norm_le_sqrt_mul_l2Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    pNorm 1 x ≤ √(Fintype.card ι : ℝ) * pNorm 2 x := by
  rw [pNorm_one_eq_sum, pNorm_two_eq_sqrt_sum, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  simpa [sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |x i|))

/-- Specialization of `l1Norm_le_sqrt_mul_l2Norm` to `Fin k → ℝ`. -/
theorem l1Norm_le_sqrt_mul_l2Norm_fin (k : ℕ) (x : Fin k → ℝ) :
    pNorm 1 x ≤ √(k : ℝ) * pNorm 2 x := by
  simpa using l1Norm_le_sqrt_mul_l2Norm x

/-- $\ell_2$ distance between finite probability mass functions `p, q : PMF ι`. -/
def pmfL2Dist {ι : Type*} [Fintype ι] (p q : PMF ι) : ℝ :=
  pNorm 2 (fun i ↦ (p i).toReal - (q i).toReal)

/-- Definitional unfolding of `pmfL2Dist`. -/
theorem pmfL2Dist_def {ι : Type*} [Fintype ι] (p q : PMF ι) :
    pmfL2Dist p q = pNorm 2 (fun i ↦ (p i).toReal - (q i).toReal) := by rfl

/-- Squared $\ell_2$ distance formula for `PMF`s. -/
@[simp, grind =] theorem pmfL2Dist_sq {ι : Type*} [Fintype ι] (p q : PMF ι) :
    pmfL2Dist p q ^ 2 = ∑ i : ι, ((p i).toReal - (q i).toReal) ^ 2 := by
  rw [pmfL2Dist_def, pNorm_two_sq]

/-- Bridging identity between `InformationTheory.pmfL1Dist` and `pNorm 1`. -/
theorem pmfL1Dist_eq_pNorm_one {ι : Type*} [Fintype ι] (p q : PMF ι) :
    InformationTheory.pmfL1Dist p q = pNorm 1 (fun i ↦ (p i).toReal - (q i).toReal) := by
  rw [InformationTheory.pmfL1Dist_def, pNorm_one_eq_sum]

end Norms

section MarginalContraction

/-- **Lemma `lem:onenorm marg`** (vector form): marginalizing out the second coordinate does not
increase the $\ell_1$ norm of a difference of real matrices. -/
theorem sum_abs_sum_sub_le {α β : Type*} [Fintype α] [Fintype β] (p q : α → β → ℝ) :
    ∑ a : α, |∑ b : β, p a b - ∑ b : β, q a b| ≤ ∑ a : α, ∑ b : β, |p a b - q a b| := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **Lemma `lem:onenorm marg`** (`PMF` form): marginalizing out the second coordinate contracts
`pmfL1Dist`. -/
theorem pmfL1Dist_map_fst_le {α β : Type*} [Fintype α] [Fintype β] (p q : PMF (α × β)) :
    InformationTheory.pmfL1Dist (p.map Prod.fst) (q.map Prod.fst) ≤
      InformationTheory.pmfL1Dist p q := by
  classical
  rw [InformationTheory.pmfL1Dist_def, InformationTheory.pmfL1Dist_def, Fintype.sum_prod_type]
  have hmap (r : PMF (α × β)) (a : α) :
      ((r.map Prod.fst) a).toReal = ∑ b : β, (r (a, b)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hsum : ∑ x : α, ∑ y : β, (if a = x then r (x, y) else 0) = ∑ y : β, r (a, y) := by
      have h_inner : ∀ x : α,
          ∑ y : β, (if a = x then r (x, y) else 0) = if a = x then ∑ y : β, r (x, y) else 0 := by
        intro x; split_ifs <;> simp
      simp [h_inner]
    dsimp only
    rw [hsum, ENNReal.toReal_sum fun b _ ↦ r.apply_ne_top _]
  simp_rw [hmap]
  exact sum_abs_sum_sub_le (fun a b ↦ (p (a, b)).toReal) (fun a b ↦ (q (a, b)).toReal)

end MarginalContraction

section MainLemma

private lemma lintegral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] (Λ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂Λ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    rw [lintegral_add_left hf_a, ih hf_s]

private lemma integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] (Λ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) Λ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] (Λ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) Λ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂Λ = ∑ i ∈ s, ∫ ω, f i ω ∂Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hf_a : Integrable (f a) Λ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) Λ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    rw [integral_add hf_a (integrable_finset_sum_local Λ s hf_s), ih hf_s]

private lemma mixPMF_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] (Λ : Measure Ω)
    [IsProbabilityMeasure Λ] {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) :
    ∑ a : α, ∫⁻ ω, q ω a ∂Λ = 1 := by
  rw [← lintegral_finset_sum_local Λ Finset.univ (fun a _ ↦ hq a)]
  have hsum : (fun ω ↦ ∑ a : α, q ω a) = fun _ ↦ (1 : ℝ≥0∞) := by
    ext ω; exact (tsum_fintype (q ω)).symm.trans (q ω).tsum_coe
  rw [hsum, lintegral_one, measure_univ]

private lemma mixProdPMF_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] (Λ : Measure Ω)
    [IsProbabilityMeasure Λ] {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) :
    ∑ x : α × α, ∫⁻ ω, q ω x.1 * q ω x.2 ∂Λ = 1 := by
  have hm : ∀ x : α × α, Measurable (fun ω ↦ q ω x.1 * q ω x.2) :=
    fun x ↦ (hq x.1).mul (hq x.2)
  rw [← lintegral_finset_sum_local Λ Finset.univ (fun x _ ↦ hm x)]
  have hsum : (fun ω ↦ ∑ x : α × α, q ω x.1 * q ω x.2) = fun _ ↦ (1 : ℝ≥0∞) := by
    ext ω
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : ∑ a : α, q ω a = 1 := (tsum_fintype (q ω)).symm.trans (q ω).tsum_coe
    simp_rw [h1, mul_one, h1]
  rw [hsum, lintegral_one, measure_univ]

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Measure Ω) [IsProbabilityMeasure Λ]

/-- Mixture of a measurable family of finite `PMF`s `q : Ω → PMF α` under probability measure
`Λ`. -/
def mixPMF {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) : PMF α :=
  PMF.ofFintype (fun a ↦ ∫⁻ ω, q ω a ∂Λ) (mixPMF_sum_eq_one Λ hq)

/-- Pointwise evaluation of `mixPMF`. -/
@[simp, grind =] theorem mixPMF_apply {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) (a : α) :
    mixPMF Λ hq a = ∫⁻ ω, q ω a ∂Λ := by rfl

/-- Definitional unfolding of `mixPMF`. -/
theorem mixPMF_def {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) :
    mixPMF Λ hq = PMF.ofFintype (fun a ↦ ∫⁻ ω, q ω a ∂Λ)
      (by simpa [mixPMF_apply, tsum_fintype] using (mixPMF Λ hq).tsum_coe) := by
  ext a; rfl

/-- Mixture of the twofold products `ω ↦ (q ω).prod (q ω)` under probability measure `Λ`. -/
def mixProdPMF {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) : PMF (α × α) :=
  PMF.ofFintype (fun x ↦ ∫⁻ ω, q ω x.1 * q ω x.2 ∂Λ) (mixProdPMF_sum_eq_one Λ hq)

/-- Pointwise evaluation of `mixProdPMF`. -/
@[simp, grind =] theorem mixProdPMF_apply {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) (x : α × α) :
    mixProdPMF Λ hq x = ∫⁻ ω, q ω x.1 * q ω x.2 ∂Λ := by rfl

/-- Definitional unfolding of `mixProdPMF`. -/
theorem mixProdPMF_def {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) :
    mixProdPMF Λ hq = PMF.ofFintype (fun x ↦ ∫⁻ ω, q ω x.1 * q ω x.2 ∂Λ)
      (by simpa [mixProdPMF_apply, tsum_fintype] using (mixProdPMF Λ hq).tsum_coe) := by
  ext x; rfl

/-- The first marginal of `mixProdPMF` is `mixPMF`. -/
@[simp] theorem map_fst_mixProdPMF {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) :
    (mixProdPMF Λ hq).map Prod.fst = mixPMF Λ hq := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hsum : ∑ x : α, ∑ y : α, (if a = x then mixProdPMF Λ hq (x, y) else 0) =
      ∑ y : α, mixProdPMF Λ hq (a, y) := by
    simp
  dsimp only
  rw [hsum]
  simp_rw [mixProdPMF_apply, mixPMF_apply]
  have hlint : ∑ b : α, ∫⁻ ω, q ω a * q ω b ∂Λ = ∫⁻ ω, ∑ b : α, q ω a * q ω b ∂Λ :=
    (lintegral_finset_sum_local Λ Finset.univ (f := fun b ω ↦ q ω a * q ω b)
      (fun b _ ↦ (hq a).mul (hq b))).symm
  rw [hlint]
  refine lintegral_congr fun ω ↦ ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ b : α, q ω b = 1 := (tsum_fintype (q ω)).symm.trans (q ω).tsum_coe
  rw [h1, mul_one]

private lemma toReal_mixPMF_apply {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) (a : α) :
    (mixPMF Λ hq a).toReal = ∫ ω, (q ω a).toReal ∂Λ := by
  rw [mixPMF_apply]
  have hfm : AEStronglyMeasurable (fun ω ↦ (q ω a).toReal) Λ :=
    ((hq a).ennreal_toReal).aestronglyMeasurable
  have h1 : (∫⁻ ω, q ω a ∂Λ) = ∫⁻ ω, ENNReal.ofReal (q ω a).toReal ∂Λ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top (q ω) a)]
  rw [h1]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all Λ fun _ ↦ ENNReal.toReal_nonneg) hfm).symm

private lemma toReal_mixProdPMF_apply {α : Type*} [Fintype α] {q : Ω → PMF α}
    (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) (x : α × α) :
    (mixProdPMF Λ hq x).toReal = ∫ ω, (q ω x.1).toReal * (q ω x.2).toReal ∂Λ := by
  rw [mixProdPMF_apply]
  have hfm : AEStronglyMeasurable (fun ω ↦ (q ω x.1).toReal * (q ω x.2).toReal) Λ :=
    (((hq x.1).ennreal_toReal).mul ((hq x.2).ennreal_toReal)).aestronglyMeasurable
  have h1 : (∫⁻ ω, q ω x.1 * q ω x.2 ∂Λ) =
      ∫⁻ ω, ENNReal.ofReal ((q ω x.1).toReal * (q ω x.2).toReal) ∂Λ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal]
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [h1]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all Λ fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hfm).symm

/-- **Main lemma (`lem:average twonorm`)**: for any probability measure `Λ`, target `p : PMF α`,
and measurable family `q : Ω → PMF α`,
$$\int d\lambda\,\Lambda(\lambda)\,\|p - q(\cdot|\lambda)\|_2^2
\le 3\,\Bigl\|p \otimes p
  - \int d\lambda\,\Lambda(\lambda)\,q(\cdot|\lambda)\otimes q(\cdot|\lambda)\Bigr\|_1.$$
-/
theorem integral_pmfL2Dist_sq_le_three_mul_pmfL1Dist {α : Type*} [Fintype α]
    (p : PMF α) {q : Ω → PMF α} (hq : ∀ a : α, Measurable (fun ω ↦ q ω a)) :
    ∫ ω, pmfL2Dist p (q ω) ^ 2 ∂Λ ≤
      3 * InformationTheory.pmfL1Dist (p.prod p) (mixProdPMF Λ hq) := by
  have hint_a : ∀ a : α, Integrable (fun ω ↦ ((p a).toReal - (q ω a).toReal) ^ 2) Λ := by
    intro a
    have hfm : AEStronglyMeasurable (fun ω ↦ ((p a).toReal - (q ω a).toReal) ^ 2) Λ :=
      ((measurable_const.sub (hq a).ennreal_toReal).pow_const 2).aestronglyMeasurable
    refine Integrable.of_bound hfm 1 (ae_of_all Λ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
    have hp1 : (p a).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one a)
    have hq0 : 0 ≤ (q ω a).toReal := ENNReal.toReal_nonneg
    have hq1 : (q ω a).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (q ω).coe_le_one a)
    have habs : |(p a).toReal - (q ω a).toReal| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs ((p a).toReal - (q ω a).toReal),
      abs_nonneg ((p a).toReal - (q ω a).toReal)]
  have hint_q : ∀ a : α, Integrable (fun ω ↦ (q ω a).toReal) Λ := by
    intro a
    refine Integrable.of_bound ((hq a).ennreal_toReal.aestronglyMeasurable) 1
      (ae_of_all Λ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (q ω).coe_le_one a)
  have hint_qq : ∀ a : α, Integrable (fun ω ↦ (q ω a).toReal * (q ω a).toReal) Λ := by
    intro a
    have hfm : AEStronglyMeasurable (fun ω ↦ (q ω a).toReal * (q ω a).toReal) Λ :=
      ((hq a).ennreal_toReal.mul (hq a).ennreal_toReal).aestronglyMeasurable
    refine Integrable.of_bound hfm 1 (ae_of_all Λ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hq0 : 0 ≤ (q ω a).toReal := ENNReal.toReal_nonneg
    have hq1 : (q ω a).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (q ω).coe_le_one a)
    nlinarith
  simp_rw [pmfL2Dist_sq]
  rw [integral_finset_sum_local Λ Finset.univ (fun a _ ↦ hint_a a)]
  have hexpand : ∀ a : α,
      ∫ ω, ((p a).toReal - (q ω a).toReal) ^ 2 ∂Λ =
        2 * (p a).toReal * ((p a).toReal - (mixPMF Λ hq a).toReal) -
          ((p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal) := by
    intro a
    have hrewrite : (fun ω ↦ ((p a).toReal - (q ω a).toReal) ^ 2) =
        fun ω ↦ 2 * (p a).toReal * ((p a).toReal - (q ω a).toReal) -
          ((p a).toReal ^ 2 - (q ω a).toReal * (q ω a).toReal) := by
      ext ω; ring
    have hi1 : Integrable (fun ω ↦ 2 * (p a).toReal * ((p a).toReal - (q ω a).toReal)) Λ :=
      ((integrable_const _).sub (hint_q a)).const_mul _
    have hi2 : Integrable (fun ω ↦ (p a).toReal ^ 2 - (q ω a).toReal * (q ω a).toReal) Λ :=
      (integrable_const _).sub (hint_qq a)
    rw [hrewrite, integral_sub hi1 hi2, integral_const_mul,
      integral_sub (integrable_const _) (hint_q a),
      integral_sub (integrable_const _) (hint_qq a),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      toReal_mixPMF_apply, toReal_mixProdPMF_apply]
  simp_rw [hexpand]
  have h_le_abs : ∑ a : α, (2 * (p a).toReal * ((p a).toReal - (mixPMF Λ hq a).toReal) -
        ((p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal)) ≤
      2 * ∑ a : α, |(p a).toReal - (mixPMF Λ hq a).toReal| +
        ∑ a : α, |(p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal| := by
    calc ∑ a : α, (2 * (p a).toReal * ((p a).toReal - (mixPMF Λ hq a).toReal) -
          ((p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal))
        ≤ ∑ a : α, (2 * |(p a).toReal - (mixPMF Λ hq a).toReal| +
            |(p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal|) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
          have hp1 : (p a).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one a)
          have h1 : 2 * (p a).toReal * ((p a).toReal - (mixPMF Λ hq a).toReal) ≤
              2 * |(p a).toReal - (mixPMF Λ hq a).toReal| := by
            calc 2 * (p a).toReal * ((p a).toReal - (mixPMF Λ hq a).toReal)
                ≤ 2 * (p a).toReal * |(p a).toReal - (mixPMF Λ hq a).toReal| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
              _ ≤ 2 * 1 * |(p a).toReal - (mixPMF Λ hq a).toReal| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ = 2 * |(p a).toReal - (mixPMF Λ hq a).toReal| := by ring
          have h2 : -((p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal) ≤
              |(p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal| := neg_le_abs _
          linarith
      _ = 2 * ∑ a : α, |(p a).toReal - (mixPMF Λ hq a).toReal| +
            ∑ a : α, |(p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hm1 : ∑ a : α, |(p a).toReal - (mixPMF Λ hq a).toReal| ≤
      InformationTheory.pmfL1Dist (p.prod p) (mixProdPMF Λ hq) := by
    have h := pmfL1Dist_map_fst_le (p.prod p) (mixProdPMF Λ hq)
    rw [InformationTheory.map_fst_prod, map_fst_mixProdPMF, InformationTheory.pmfL1Dist_def] at h
    exact h
  have hm2 : ∑ a : α, |(p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal| ≤
      InformationTheory.pmfL1Dist (p.prod p) (mixProdPMF Λ hq) := by
    rw [InformationTheory.pmfL1Dist_def, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hdiag : |(p a).toReal ^ 2 - (mixProdPMF Λ hq (a, a)).toReal| =
        |(p.prod p (a, a)).toReal - (mixProdPMF Λ hq (a, a)).toReal| := by
      rw [PMF.prod_apply, ENNReal.toReal_mul, sq]
    rw [hdiag]
    exact Finset.single_le_sum
      (f := fun b ↦ |(p.prod p (a, b)).toReal - (mixProdPMF Λ hq (a, b)).toReal|)
      (fun b _ ↦ abs_nonneg _) (Finset.mem_univ a)
  linarith

end MainLemma

section Topology

/-- **Lemma `lem:basic topology`**: for any subset `X` of a metric space `M` and continuous
`φ : M → ℝ`, $\overline{\varphi(X)} = \overline{\varphi(\overline{X})}$. -/
theorem closure_image_closure_eq {M : Type*} [MetricSpace M] (X : Set M) {φ : M → ℝ}
    (hφ : Continuous φ) : closure (φ '' X) = closure (φ '' closure X) := by
  refine subset_antisymm (closure_mono (Set.image_mono subset_closure)) ?_
  calc closure (φ '' closure X)
      ⊆ closure (closure (φ '' X)) := closure_mono (image_closure_subset_closure_image hφ)
    _ = closure (φ '' X) := closure_closure

end Topology

end Papers.arxiv_2202_04103
