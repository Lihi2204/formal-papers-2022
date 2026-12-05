module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Min-Max Polarization
   for Certain Classes of Sharp Configurations on the Sphere", arXiv:2203.13756,
   https://arxiv.org/abs/2203.13756, DOI: https://doi.org/10.1007/s00365-023-09661-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13756.Defs

import PaperLib.NumericalAnalysis.SphericalDesign.HermiteInterpolation
import PaperLib.NumericalAnalysis.SphericalDesign.UniversalOptimality
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2203_13756.CompletelyMonotonePotentials

/-!
# Cohn–Kumar Universal Optimality and Min-Max Polarization for Sharp Configurations

Formalizes Section 5 (Theorem 5.1 ), Problem 1.2, and
Section 2 (Theorem 2.5 , Corollaries 2.6  and 2.7 ),
together with their Section 5 proofs from Borodachov (2023):

1. **Cohn–Kumar Universal Optimality (Theorem 5.1, )**:
   For $d \ge 1$, every $m$-sharp configuration $\mathcal{C} \subset S^d$ minimizes pairwise
   completely monotone chordal energy over all equal-cardinality subsets $\mathcal{C}' \subset
   S^d$, with equality for strictly completely monotone potentials if and only if $\mathcal{C}'$
   is $m$-sharp with the same pairwise inner products and distances.
2. **Min-Max Polarization Optimality (Theorem 2.5,  & Problem )**:
   For $d \ge 1$, every strongly $m$-sharp or antipodal $m$-sharp configuration
   $\overline{\omega}_N \subset S^d$ minimizes the maximum sphere potential
   $Q_f(\omega_N; S^d)$ over all $N$-point multiset configurations $\omega_N \subset S^d$
   whenever $f : [0, 4] \to \mathbb{R}$ is continuous on $[0, 4]$ and completely monotone on
   $(0, 4]$ up to an additive constant, achieving $\mathcal{Q}_f(S^d, N)$. Under strict complete
   monotonicity up to an additive constant, equality implies that $\omega_N$ is $m$-sharp with
   the same pairwise inner products and chordal distances.
3. **Riesz ($-2 < s < 0$) and Gaussian ($\sigma > 0$) Corollaries (Corollaries 2.6–2.7)**:
   Max-min Riesz polarization optimality ( / ), min-max Gaussian
   polarization optimality ( / ), their equality rigidity theorems, and
   non-vacuity instantiations on `equilateralTriangleConfig` and `crossPolytopeSphereConfig`.

## Main declarations

* `Papers.arxiv_2203_13756.cohn_kumar_finset_universal_optimality`,
  `Papers.arxiv_2203_13756.cohn_kumar_finset_eq_iff`
* `Papers.arxiv_2203_13756.maxSpherePotential_le_of_sharp_or_antipodal`,
  `Papers.arxiv_2203_13756.maxSpherePotential_eq_minMaxSpherePotential_of_sharp_or_antipodal`,
  `Papers.arxiv_2203_13756.eq_sharp_of_maxSpherePotential_eq_of_sharp_or_antipodal`
* `Papers.arxiv_2203_13756.minSpherePotential_rpow_le_of_sharp_or_antipodal`,
  `Papers.arxiv_2203_13756.eq_sharp_of_minSpherePotential_rpow_eq_of_sharp_or_antipodal`
* `Papers.arxiv_2203_13756.maxSpherePotential_exp_le_of_sharp_or_antipodal`,
  `Papers.arxiv_2203_13756.eq_sharp_of_maxSpherePotential_exp_eq_of_sharp_or_antipodal`

## Source correspondence

* `main.tex` (`arXiv:2203.13756v1`):
  * Section 5, Theorem 5.1: `cohn_kumar_finset_universal_optimality`,
    `cohn_kumar_finset_eq_iff`, `Quadrature.cohn_kumar_sharp_universal_optimality`,
    `Quadrature.cohn_kumar_sharp_eq_iff`.
  * Section 1, Problem 1.2:
    `maxSpherePotential_eq_minMaxSpherePotential_of_sharp_or_antipodal`.
  * Section 2 & Section 5, Theorem 2.5:
    `maxSpherePotential_le_of_sharp_or_antipodal`,
    `eq_sharp_of_maxSpherePotential_eq_of_sharp_or_antipodal`.
  * Section 2, Corollary 2.6:
    `minSpherePotential_rpow_le_of_sharp_or_antipodal`,
    `eq_sharp_of_minSpherePotential_rpow_eq_of_sharp_or_antipodal`.
  * Section 2, Corollary 2.7:
    `maxSpherePotential_exp_le_of_sharp_or_antipodal`,
    `eq_sharp_of_maxSpherePotential_exp_eq_of_sharp_or_antipodal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter Metric Quadrature Set TauCeti
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2203_13756

/-! ### 1. Section 5 Theorem 5.1: Cohn–Kumar Subset Formulation -/

/-- Set of pairwise Euclidean chordal distances $\{\|\mathbf{x}_i - \mathbf{x}_j\| :
\mathbf{x}_i \ne \mathbf{x}_j\}$ of a configuration $\omega : \mathrm{Fin}\,N \to S^d$. -/
def pairChordalDistances {d N : ℕ} (ω : Fin N → UnitSphere d) : Finset ℝ :=
  (pairInnerProducts ω).image fun t : ℝ ↦ Real.sqrt (2 - 2 * t)

/-- Definitional unfolding of `pairChordalDistances`. -/
theorem pairChordalDistances_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    pairChordalDistances ω = (pairInnerProducts ω).image fun t : ℝ ↦ Real.sqrt (2 - 2 * t) := by
  rfl

/-- Two configurations on $S^d$ realize the same pairwise chordal distances if and only if they
realize the same pairwise inner products. -/
theorem pairChordalDistances_eq_iff_pairInnerProducts_eq {d N₁ N₂ : ℕ}
    (ω₁ : Fin N₁ → UnitSphere d) (ω₂ : Fin N₂ → UnitSphere d) :
    pairChordalDistances ω₁ = pairChordalDistances ω₂ ↔
      pairInnerProducts ω₁ = pairInnerProducts ω₂ := by
  constructor
  · intro heq
    have hinj : Set.InjOn (fun t : ℝ ↦ Real.sqrt (2 - 2 * t)) (Set.Ico (-1 : ℝ) 1) := by
      intro a ha b hb hab
      have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hab
      rw [Real.sq_sqrt (by linarith [ha.2]), Real.sq_sqrt (by linarith [hb.2])] at hsq
      linarith
    ext t
    constructor <;> intro ht
    · have hmem : Real.sqrt (2 - 2 * t) ∈ pairChordalDistances ω₂ := by
        rw [← heq]
        exact Finset.mem_image_of_mem _ ht
      rw [pairChordalDistances_def, Finset.mem_image] at hmem
      obtain ⟨s, hs, hst⟩ := hmem
      have heq_st := hinj (mem_Ico_of_mem_pairInnerProducts hs)
        (mem_Ico_of_mem_pairInnerProducts ht) hst
      rwa [← heq_st]
    · have hmem : Real.sqrt (2 - 2 * t) ∈ pairChordalDistances ω₁ := by
        rw [heq]
        exact Finset.mem_image_of_mem _ ht
      rw [pairChordalDistances_def, Finset.mem_image] at hmem
      obtain ⟨s, hs, hst⟩ := hmem
      have heq_st := hinj (mem_Ico_of_mem_pairInnerProducts hs)
        (mem_Ico_of_mem_pairInnerProducts ht) hst
      rwa [← heq_st]
  · intro heq
    rw [pairChordalDistances_def, pairChordalDistances_def, heq]

/-- **Cohn–Kumar Universal Optimality for Finite Subsets**:
if $\mathcal{C} \subset S^d$ ($d \ge 1$) is parametrized by an $m$-sharp configuration and
$\mathcal{C}' \subset S^d$ has $|\mathcal{C}'| = |\mathcal{C}|$, then for every completely monotone
potential $f$ on $(0, 4]$, the pairwise chordal energy of $\mathcal{C}$ is at most that of
$\mathcal{C}'$. -/
theorem cohn_kumar_finset_universal_optimality {d m : ℕ} (hd : 1 ≤ d)
    {C C' : Finset (UnitSphere d)} (hcard : C'.card = C.card)
    {x : Fin C.card → UnitSphere d} (hx : IsSharpConfiguration d m x)
    (hx_range : Finset.univ.image x = C)
    {f : ℝ → ℝ} (hf : CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    ∑ xy ∈ C.offDiag,
        f (‖(xy.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (xy.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) ≤
      ∑ xy ∈ C'.offDiag,
        f (‖(xy.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (xy.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
  let eC' : Fin C'.card ≃ C' := (Fintype.equivFinOfCardEq (Fintype.card_coe C')).symm
  let y : Fin C.card → UnitSphere d := fun i ↦ (eC' (Fin.cast hcard.symm i)).1
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    have h1 := eC'.injective (Subtype.ext hij)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hC_eq : ∑ xy ∈ C.offDiag,
      f (‖(xy.1 : EuclideanSpace ℝ (Fin (d + 1))) -
        (xy.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) = pairChordalEnergy f x := by
    rw [pairChordalEnergy_apply]
    refine (Finset.sum_nbij (fun ij : Fin C.card × Fin C.card ↦ (x ij.1, x ij.2)) ?_ ?_ ?_ ?_).symm
    · intro ij hij
      have h1 : x ij.1 ∈ C :=
        (Finset.ext_iff.mp hx_range (x ij.1)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h2 : x ij.2 ∈ C :=
        (Finset.ext_iff.mp hx_range (x ij.2)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact Finset.mem_offDiag.mpr ⟨h1, h2, hx.injective.ne (Finset.mem_offDiag.mp hij).2.2⟩
    · intro a _ b _ hab
      exact Prod.ext (hx.injective (Prod.ext_iff.mp hab).1)
        (hx.injective (Prod.ext_iff.mp hab).2)
    · intro p hp
      obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
      rw [← hx_range, Finset.mem_image] at hp1 hp2
      obtain ⟨i, _, hi⟩ := hp1
      obtain ⟨j, _, hj⟩ := hp2
      refine ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hne (hi ▸ hj ▸ congrArg x h)⟩),
        Prod.ext hi hj⟩
    · intro _ _; rfl
  have hC'_eq : ∑ xy ∈ C'.offDiag,
      f (‖(xy.1 : EuclideanSpace ℝ (Fin (d + 1))) -
        (xy.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) = pairChordalEnergy f y := by
    rw [pairChordalEnergy_apply]
    refine (Finset.sum_nbij (fun ij : Fin C.card × Fin C.card ↦ (y ij.1, y ij.2)) ?_ ?_ ?_ ?_).symm
    · intro ij hij
      exact Finset.mem_offDiag.mpr ⟨(eC' _).2, (eC' _).2,
        hy_inj.ne (Finset.mem_offDiag.mp hij).2.2⟩
    · intro a _ b _ hab
      exact Prod.ext (hy_inj (Prod.ext_iff.mp hab).1) (hy_inj (Prod.ext_iff.mp hab).2)
    · intro p hp
      obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
      let i : Fin C.card := Fin.cast hcard (eC'.symm ⟨p.1, hp1⟩)
      let j : Fin C.card := Fin.cast hcard (eC'.symm ⟨p.2, hp2⟩)
      have hij : i ≠ j := fun h ↦ hne (by
        have h' : eC'.symm ⟨p.1, hp1⟩ = eC'.symm ⟨p.2, hp2⟩ :=
          Fin.ext (by simpa [i, j] using congrArg Fin.val h)
        exact congrArg Subtype.val (eC'.symm.injective h'))
      refine ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩), ?_⟩
      ext <;> simp [y, i, j]
    · intro _ _; rfl
  rw [hC_eq, hC'_eq]
  exact cohn_kumar_sharp_universal_optimality hd hx hy_inj hf

private lemma pairInnerProducts_comp_equiv {d N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (z : Fin N₂ → UnitSphere d) :
    pairInnerProducts (fun i ↦ z (e i)) = pairInnerProducts z := by
  ext t
  simp only [mem_pairInnerProducts_iff]
  constructor
  · rintro ⟨i, j, hij, hne, rfl⟩
    exact ⟨e i, e j, e.injective.ne hij, hne, rfl⟩
  · rintro ⟨i, j, hij, hne, rfl⟩
    refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, ?_, ?_⟩ <;> simp [hne]

private lemma pairChordalEnergy_comp_equiv {d N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) (f : ℝ → ℝ)
    (z : Fin N₂ → UnitSphere d) :
    pairChordalEnergy f (fun i ↦ z (e i)) = pairChordalEnergy f z := by
  rw [pairChordalEnergy_apply, pairChordalEnergy_apply]
  refine Finset.sum_nbij (fun ij : Fin N₁ × Fin N₁ ↦ (e ij.1, e ij.2)) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hij ⊢
    exact e.injective.ne hij
  · intro a _ b _ hab
    exact Prod.ext (e.injective (Prod.ext_iff.mp hab).1)
      (e.injective (Prod.ext_iff.mp hab).2)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    refine ⟨(e.symm p.1, e.symm p.2), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact e.symm.injective.ne hp
    · ext <;> simp
  · intro _ _; rfl

private lemma isSharpConfiguration_comp_equiv_iff {d m N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (z : Fin N₂ → UnitSphere d) :
    IsSharpConfiguration d m (fun i ↦ z (e i)) ↔ IsSharpConfiguration d m z := by
  rw [isSharpConfiguration_iff, isSharpConfiguration_iff, pairInnerProducts_comp_equiv]
  have hinj_iff : Function.Injective (fun i ↦ z (e i)) ↔ Function.Injective z :=
    ⟨fun h a b hab ↦ e.symm.injective (h (by simp [hab])),
      fun h a b hab ↦ e.injective (h hab)⟩
  have hcard : N₁ = N₂ := by simpa using Fintype.card_congr e
  have hdes_iff : IsSphericalDesign d (2 * m - 1) (fun i ↦ z (e i)) ↔
      IsSphericalDesign d (2 * m - 1) z := by
    rw [isSphericalDesign_iff, isSphericalDesign_iff]
    simp_rw [Fintype.sum_equiv e (fun i ↦ MvPolynomial.sphereEval _ (z (e i)))
      (fun j ↦ MvPolynomial.sphereEval _ (z j)) (fun _ ↦ rfl)]
    rw [hcard]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hinj_iff.mp h1, hdes_iff.mp h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨hinj_iff.mpr h1, hdes_iff.mpr h2, h3⟩⟩

/-- **Cohn–Kumar Equality Rigidity for Finite Subsets**: under strict complete monotonicity on
$(0, 4]$, equality of chordal energies holds if and only if every parametrization of $\mathcal{C}'$
is $m$-sharp with the same pairwise inner products and distances as $\mathcal{C}$. -/
theorem cohn_kumar_finset_eq_iff {d m : ℕ} (hd : 1 ≤ d)
    {C C' : Finset (UnitSphere d)} (hcard : C'.card = C.card)
    {x : Fin C.card → UnitSphere d} {y : Fin C'.card → UnitSphere d}
    (hx : IsSharpConfiguration d m x) (hy : Function.Injective y)
    (hx_range : Finset.univ.image x = C) (hy_range : Finset.univ.image y = C')
    {f : ℝ → ℝ} (hf_strict : IsStrictCompletelyMonotoneOnIocFour f) :
    ∑ xy ∈ C'.offDiag,
        f (‖(xy.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (xy.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) =
      ∑ xy ∈ C.offDiag,
        f (‖(xy.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (xy.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) ↔
      IsSharpConfiguration d m y ∧ pairInnerProducts y = pairInnerProducts x ∧
        pairChordalDistances y = pairChordalDistances x := by
  have heq_sum : ∀ {N : ℕ} {z : Fin N → UnitSphere d} {S : Finset (UnitSphere d)},
      Function.Injective z → Finset.univ.image z = S →
      ∑ xy ∈ S.offDiag,
          f (‖(xy.1 : EuclideanSpace ℝ (Fin (d + 1))) -
            (xy.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) =
        pairChordalEnergy f z := by
    intro N z S hz_inj hz_range
    rw [pairChordalEnergy_apply]
    refine (Finset.sum_nbij (fun ij : Fin N × Fin N ↦ (z ij.1, z ij.2)) ?_ ?_ ?_ ?_).symm
    · intro ij hij
      have h1 : z ij.1 ∈ S :=
        (Finset.ext_iff.mp hz_range (z ij.1)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h2 : z ij.2 ∈ S :=
        (Finset.ext_iff.mp hz_range (z ij.2)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact Finset.mem_offDiag.mpr ⟨h1, h2, hz_inj.ne (Finset.mem_offDiag.mp hij).2.2⟩
    · intro a _ b _ hab
      exact Prod.ext (hz_inj (Prod.ext_iff.mp hab).1) (hz_inj (Prod.ext_iff.mp hab).2)
    · intro p hp
      obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
      rw [← hz_range, Finset.mem_image] at hp1 hp2
      obtain ⟨i, _, hi⟩ := hp1
      obtain ⟨j, _, hj⟩ := hp2
      exact ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hne (hi ▸ hj ▸ congrArg z h)⟩),
        Prod.ext hi hj⟩
    · intro _ _; rfl
  let e : Fin C.card ≃ Fin C'.card := finCongr hcard.symm
  let y' : Fin C.card → UnitSphere d := fun i ↦ y (e i)
  have hy'_inj : Function.Injective y' := fun i j hij ↦ e.injective (hy hij)
  rw [heq_sum hy hy_range, heq_sum hx.injective hx_range,
    ← pairChordalEnergy_comp_equiv e f y,
    cohn_kumar_sharp_eq_iff hd hx hy'_inj hf_strict.completelyMonotoneOn
      (fun k r hr ↦ hf_strict.iteratedDeriv_pos k hr),
    isSharpConfiguration_comp_equiv_iff e y, pairInnerProducts_comp_equiv e y]
  constructor
  · rintro ⟨hy_sharp, hpair⟩
    exact ⟨hy_sharp, hpair,
      (pairChordalDistances_eq_iff_pairInnerProducts_eq y x).mpr hpair⟩
  · rintro ⟨hy_sharp, hpair, _⟩
    exact ⟨hy_sharp, hpair⟩

/-! ### 2. Section 2 Theorem 2.5: Min-Max Polarization -/

private lemma antitoneOn_Icc_of_completelyMonotoneOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf_cm : ∃ c : ℝ, CompletelyMonotoneOn (fun t ↦ f t + c) (Set.Ioc 0 4)) :
    AntitoneOn f (Set.Icc 0 4) := by
  obtain ⟨c, hcm⟩ := hf_cm
  let fc : ℝ → ℝ := fun t ↦ f t + c
  have hfc_cont : ContinuousOn fc (Set.Icc 0 4) := hf_cont.add continuousOn_const
  have hfc_anti_ioc : AntitoneOn fc (Set.Ioc 0 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 4) hcm.contDiffOn.continuousOn ?_ ?_
    · rw [interior_Ioc]
      exact (contDiffOn_Ioo_of_completelyMonotoneOn_Ioc hcm).differentiableOn (by simp)
    · rw [interior_Ioc]
      intro t ht
      have hsign := neg_one_pow_mul_iteratedDeriv_nonneg_of_completelyMonotoneOn_Ioc hcm 1 ht
      rw [pow_one, iteratedDeriv_one] at hsign
      linarith
  have hfc_anti : AntitoneOn fc (Set.Icc 0 4) := by
    intro a ha b hb hab
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; exact le_rfl
      · have hb_pos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
        have hlim : Filter.Tendsto fc (𝓝[>] (0 : ℝ)) (𝓝 (fc 0)) := by
          rw [← nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0 : ℝ) < 4)]
          exact (hfc_cont 0 (left_mem_Icc.mpr (by norm_num))).mono_left
            (nhdsWithin_mono 0 Ioc_subset_Icc_self)
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), fc b ≤ fc t :=
          Filter.eventually_of_mem (Ioc_mem_nhdsGT hb_pos) fun t ht ↦
            hfc_anti_ioc ⟨ht.1, ht.2.trans hb.2⟩ ⟨hb_pos, hb.2⟩ ht.2
        exact ge_of_tendsto hlim hev
    · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      exact hfc_anti_ioc ⟨ha_pos, ha.2⟩ ⟨lt_of_lt_of_le ha_pos hab, hb.2⟩ hab
  intro a ha b hb hab
  have hle := hfc_anti ha hb hab
  dsimp [fc] at hle
  linarith

private lemma maxSpherePotential_eq_apply_zero_of_one {d : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf_cm : ∃ c : ℝ, CompletelyMonotoneOn (fun t ↦ f t + c) (Set.Ioc 0 4))
    (ω : Fin 1 → UnitSphere d) :
    maxSpherePotential f ω = f 0 := by
  have hanti := antitoneOn_Icc_of_completelyMonotoneOn hf_cont hf_cm
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := left_mem_Icc.mpr (by norm_num)
  have hmax : IsMaxOn (spherePotential f ω) Set.univ (ω 0) := by
    intro x _
    change spherePotential f ω x ≤ spherePotential f ω (ω 0)
    simp only [spherePotential_def, Fin.sum_univ_one, sub_self, norm_zero, zero_pow two_ne_zero]
    exact hanti h0_mem (norm_sub_sq_mem_Icc x (ω 0)) (sq_nonneg _)
  have heq := (isMaxOn_spherePotential_iff_eq_maxSpherePotential hf_cont ω (ω 0)).mp hmax
  simpa [spherePotential_def, Fin.sum_univ_one] using heq.symm

private lemma card_pairInnerProducts_zero_imp_N_eq_one {d N : ℕ} {x : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d 0 x) : N = 1 := by
  have hN1 : 1 ≤ N := hx.one_le_card
  by_contra hne
  have hN2 : 2 ≤ N := by omega
  have hmem : ⟪(x ⟨0, by omega⟩).1, (x ⟨1, by omega⟩).1⟫ ∈ pairInnerProducts x :=
    mem_pairInnerProducts_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      by intro h; simp [Fin.ext_iff] at h,
      hx.injective.ne (by intro h; simp [Fin.ext_iff] at h), rfl⟩
  have hcard := hx.card_pairInnerProducts
  rw [Finset.card_eq_zero.mp hcard] at hmem
  exact Finset.notMem_empty _ hmem

/-- **Min-Max Polarization Optimality**:
for $d \ge 1$, any $f : [0, 4] \to \mathbb{R}$ continuous on $[0, 4]$ and completely monotone on
$(0, 4]$ up to an additive constant, and any strongly $m$-sharp or antipodal $m$-sharp
configuration $\overline{\omega}_N \subset S^d$, one has
$Q_f(\overline{\omega}_N; S^d) \le Q_f(\omega_N; S^d)$ for every $N$-point multiset
configuration $\omega_N \subset S^d$. -/
theorem maxSpherePotential_le_of_sharp_or_antipodal {d m N : ℕ} (hd : 1 ≤ d)
    {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf_cm : ∃ c : ℝ, CompletelyMonotoneOn (fun t ↦ f t + c) (Set.Ioc 0 4))
    (ω : Fin N → UnitSphere d) :
    maxSpherePotential f ω_bar ≤ maxSpherePotential f ω := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsharp : IsSharpConfiguration d 0 ω_bar := by
      rcases hω_bar with hstrong | ⟨_, hs⟩
      · exact hstrong.isSharpConfiguration
      · exact hs
    have hN1 : N = 1 := card_pairInnerProducts_zero_imp_N_eq_one hsharp
    subst hN1
    rw [maxSpherePotential_eq_apply_zero_of_one hf_cont hf_cm ω_bar,
      maxSpherePotential_eq_apply_zero_of_one hf_cont hf_cm ω]
  · obtain ⟨c, hcm⟩ := hf_cm
    let fc : ℝ → ℝ := fun t ↦ f t + c
    have hfc_cont : ContinuousOn fc (Set.Icc 0 4) := hf_cont.add continuousOn_const
    have hsharp : IsSharpConfiguration d m ω_bar := by
      rcases hω_bar with hstrong | ⟨_, hs⟩
      · exact hstrong.isSharpConfiguration
      · exact hs
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hsharp.one_le_card
    have h_bar_eq := mul_maxSpherePotential_eq_pairChordalEnergy_add_of_sharp_or_antipodal
      hd hm hω_bar hfc_cont ⟨0, by simpa [fc] using hcm⟩
    have h_univ : pairChordalEnergy fc ω_bar ≤ pairChordalEnergy fc ω :=
      pairChordalEnergy_le_of_forall_injective hd hfc_cont
        (fun ω' hinj' ↦ cohn_kumar_sharp_universal_optimality hd hsharp hinj' hcm) ω
    have h_ω_le := pairChordalEnergy_add_le_mul_maxSpherePotential hfc_cont ω
    have hle_fc : maxSpherePotential fc ω_bar ≤ maxSpherePotential fc ω := by nlinarith
    have hadd_bar : maxSpherePotential fc ω_bar = maxSpherePotential f ω_bar + (N : ℝ) * c :=
      maxSpherePotential_add_const hf_cont c ω_bar
    have hadd_ω : maxSpherePotential fc ω = maxSpherePotential f ω + (N : ℝ) * c :=
      maxSpherePotential_add_const hf_cont c ω
    linarith

/-- **Attainment of the Min-Max Polarization Constant**: any strongly $m$-sharp or antipodal
$m$-sharp configuration $\overline{\omega}_N \subset S^d$ achieves the min-max polarization
constant $\mathcal{Q}_f(S^d, N)$ for every potential $f$ continuous on $[0, 4]$ and completely
monotone on $(0, 4]$ up to an additive constant. -/
theorem maxSpherePotential_eq_minMaxSpherePotential_of_sharp_or_antipodal {d m N : ℕ}
    (hd : 1 ≤ d) {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf_cm : ∃ c : ℝ, CompletelyMonotoneOn (fun t ↦ f t + c) (Set.Ioc 0 4)) :
    maxSpherePotential f ω_bar = minMaxSpherePotential d N f := by
  have : Nonempty (UnitSphere d) := ⟨antipodalPairConfig d 0⟩
  rw [minMaxSpherePotential_def]
  refine le_antisymm ?_ (csInf_le ⟨maxSpherePotential f ω_bar, ?_⟩ (Set.mem_range_self ω_bar))
  · exact le_csInf (Set.range_nonempty _) fun _ ⟨ω, hω⟩ ↦
      hω ▸ maxSpherePotential_le_of_sharp_or_antipodal hd hω_bar hf_cont hf_cm ω
  · rintro _ ⟨ω, rfl⟩
    exact maxSpherePotential_le_of_sharp_or_antipodal hd hω_bar hf_cont hf_cm ω

/-- **Equality Rigidity for Min-Max Polarization**: if $f$ is continuous on $[0, 4]$ and strictly
completely monotone on $(0, 4]$ up to an additive constant, and $\overline{\omega}_N \subset S^d$
is strongly $m$-sharp or antipodal $m$-sharp, then equality
$Q_f(\omega_N; S^d) = Q_f(\overline{\omega}_N; S^d)$ implies that $\omega_N$ is $m$-sharp and
realizes the same pairwise inner products and chordal distances as $\overline{\omega}_N$. -/
theorem eq_sharp_of_maxSpherePotential_eq_of_sharp_or_antipodal {d m N : ℕ} (hd : 1 ≤ d)
    {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf_strict : ∃ c : ℝ, IsStrictCompletelyMonotoneOnIocFour (fun t ↦ f t + c))
    {ω : Fin N → UnitSphere d}
    (heq : maxSpherePotential f ω = maxSpherePotential f ω_bar) :
    IsSharpConfiguration d m ω ∧ pairInnerProducts ω = pairInnerProducts ω_bar ∧
      pairChordalDistances ω = pairChordalDistances ω_bar := by
  have hsharp : IsSharpConfiguration d m ω_bar := by
    rcases hω_bar with hstrong | ⟨_, hs⟩
    · exact hstrong.isSharpConfiguration
    · exact hs
  obtain ⟨c, hstrict⟩ := hf_strict
  let fc : ℝ → ℝ := fun t ↦ f t + c
  have hfc_cont : ContinuousOn fc (Set.Icc 0 4) := hf_cont.add continuousOn_const
  have hcm : CompletelyMonotoneOn fc (Set.Ioc 0 4) := hstrict.completelyMonotoneOn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hN1 : N = 1 := card_pairInnerProducts_zero_imp_N_eq_one hsharp
    subst hN1
    have hpair_bar : pairInnerProducts ω_bar = ∅ :=
      Finset.card_eq_zero.mp hsharp.card_pairInnerProducts
    have hpair_ω : pairInnerProducts ω = ∅ := by
      ext t
      simp only [mem_pairInnerProducts_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
    have hsharp_ω : IsSharpConfiguration d 0 ω := (isSharpConfiguration_iff _ _ _).mpr
      ⟨fun i j _ ↦ Subsingleton.elim i j, isSphericalDesign_zero d le_rfl ω,
        by rw [hpair_ω, Finset.card_empty]⟩
    have hpair_eq := hpair_ω.trans hpair_bar.symm
    exact ⟨hsharp_ω, hpair_eq,
      (pairChordalDistances_eq_iff_pairInnerProducts_eq ω ω_bar).mpr hpair_eq⟩
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hsharp.one_le_card
    have heq_fc : maxSpherePotential fc ω = maxSpherePotential fc ω_bar := by
      rw [maxSpherePotential_add_const hf_cont, maxSpherePotential_add_const hf_cont, heq]
    have h_bar_eq := mul_maxSpherePotential_eq_pairChordalEnergy_add_of_sharp_or_antipodal
      hd hm hω_bar hfc_cont ⟨0, by simpa [fc] using hcm⟩
    have h_ω_le := pairChordalEnergy_add_le_mul_maxSpherePotential hfc_cont ω
    have h_univ : pairChordalEnergy fc ω_bar ≤ pairChordalEnergy fc ω :=
      pairChordalEnergy_le_of_forall_injective hd hfc_cont
        (fun ω' hinj' ↦ cohn_kumar_sharp_universal_optimality hd hsharp hinj' hcm) ω
    have hE_eq : pairChordalEnergy fc ω = pairChordalEnergy fc ω_bar := by
      rw [heq_fc] at h_ω_le
      linarith
    by_cases hinj : Function.Injective ω
    · obtain ⟨hsharp_ω, hpair_eq⟩ :=
        (cohn_kumar_sharp_eq_iff hd hsharp hinj hcm
          (fun k r hr ↦ hstrict.iteratedDeriv_pos k hr)).mp hE_eq
      exact ⟨hsharp_ω, hpair_eq,
        (pairChordalDistances_eq_iff_pairInnerProducts_eq ω ω_bar).mpr hpair_eq⟩
    · exfalso
      have hdup : ∃ i₀ j₀ : Fin N, i₀ ≠ j₀ ∧ ω i₀ = ω j₀ := by
        by_contra! hall
        exact hinj fun i j hij ↦ by_contra fun hne ↦ hall i j hne hij
      obtain ⟨i₀, j₀, hij₀, hω_eq⟩ := hdup
      let S := pairInnerProducts ω_bar
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hsharp.card_pairInnerProducts]; omega)
      have hS_sub : (S : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1 := fun _ ht ↦
        mem_Ico_of_mem_pairInnerProducts (Finset.mem_coe.mp ht)
      let g : ℝ → ℝ := fun u ↦ fc (2 - 2 * u)
      let dv : ℝ → ℝ := derivWithin g (Set.Ico (-1) 1)
      obtain ⟨p, hp_deg_S, hp_val, hp_deriv⟩ := exists_hermiteInterp_finset hS_ne g dv
      have hp_deg : p.natDegree ≤ 2 * m - 1 := by
        simpa [S, hsharp.card_pairInnerProducts] using hp_deg_S
      have hp_le_all : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
          p.eval ⟪(ω ij.1).1, (ω ij.2).1⟫ ≤ fc (2 - 2 * ⟪(ω ij.1).1, (ω ij.2).1⟫) := by
        intro ij _
        by_cases hneq : ω ij.1 = ω ij.2
        · have h1 : ⟪(ω ij.1).1, (ω ij.2).1⟫ = 1 :=
            (inner_unitSphere_eq_one_iff (ω ij.1) (ω ij.2)).mpr hneq
          rw [h1, show (2 - 2 * (1 : ℝ)) = 0 by norm_num]
          exact (hermiteInterp_eval_one_lt_of_strict hS_ne hS_sub hfc_cont hcm
            (fun k r hr ↦ hstrict.iteratedDeriv_pos k hr) hp_deg_S hp_val hp_deriv).le
        · have hu : ⟪(ω ij.1).1, (ω ij.2).1⟫ ∈ Set.Ico (-1 : ℝ) 1 := by
            have hle := inner_unitSphere_mem_Icc (ω ij.1) (ω ij.2)
            refine ⟨hle.1, lt_of_le_of_ne hle.2 ?_⟩
            intro h1
            exact hneq ((inner_unitSphere_eq_one_iff (ω ij.1) (ω ij.2)).mp h1)
          exact hermiteInterp_le_of_completelyMonotoneOn hS_ne hS_sub hcm
            hp_deg_S hp_val hp_deriv hu
      have hlt_0 :
          p.eval ⟪(ω i₀).1, (ω j₀).1⟫ < fc (2 - 2 * ⟪(ω i₀).1, (ω j₀).1⟫) := by
        have h1 : ⟪(ω i₀).1, (ω j₀).1⟫ = 1 :=
          (inner_unitSphere_eq_one_iff (ω i₀) (ω j₀)).mpr hω_eq
        rw [h1, show (2 - 2 * (1 : ℝ)) = 0 by norm_num]
        exact hermiteInterp_eval_one_lt_of_strict hS_ne hS_sub hfc_cont hcm
          (fun k r hr ↦ hstrict.iteratedDeriv_pos k hr) hp_deg_S hp_val hp_deriv
      have hsum_strict : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
          p.eval ⟪(ω ij.1).1, (ω ij.2).1⟫) < pairChordalEnergy fc ω := by
        rw [pairChordalEnergy_eq_sum_inner]
        exact Finset.sum_lt_sum hp_le_all ⟨(i₀, j₀),
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij₀⟩, hlt_0⟩
      have hbar_p_eq : pairChordalEnergy fc ω_bar =
          ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            p.eval ⟪(ω_bar ij.1).1, (ω_bar ij.2).1⟫ := by
        rw [pairChordalEnergy_eq_sum_inner]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hne := (Finset.mem_offDiag.mp hij).2.2
        have hmem : ⟪(ω_bar ij.1).1, (ω_bar ij.2).1⟫ ∈ S :=
          mem_pairInnerProducts_iff.mpr ⟨ij.1, ij.2, hne, hsharp.injective.ne hne, rfl⟩
        exact (hp_val _ hmem).symm
      have hpoly_le := cohn_kumar_sharp_hermite_energy_le hd hm hsharp hcm hp_deg hp_val
        hp_deriv ω
      linarith

/-! ### 3. Section 2 Corollaries 2.6 and 2.7 -/

private lemma maxSpherePotential_neg_eq_neg_minSpherePotential {d N : ℕ} (h : ℝ → ℝ)
    (ω : Fin N → UnitSphere d) :
    maxSpherePotential (fun t ↦ -(h t)) ω = -minSpherePotential h ω := by
  rw [maxSpherePotential_def, minSpherePotential_def, Real.sInf_def, neg_neg]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_neg]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    simp [spherePotential_def]
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simp only [spherePotential_def] at hx ⊢
    rw [Finset.sum_neg_distrib, hx, neg_neg]

private lemma spherePotential_rpow_half_eq {d N : ℕ} (s : ℝ) (ω : Fin N → UnitSphere d)
    (x : UnitSphere d) :
    spherePotential (fun t ↦ t ^ (s / 2)) ω x =
      ∑ i : Fin N,
        ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ s := by
  simp only [spherePotential_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero]

/-- **Max-Min Riesz Polarization Optimality**: for $d \ge 1$, $0 < s < 2$, and any strongly
$m$-sharp or antipodal $m$-sharp configuration $\overline{\omega}_N \subset S^d$, one has
$\min_{\mathbf{x} \in S^d} \sum_{i=1}^N \|\mathbf{x} - \mathbf{y}_i\|^s \le
\min_{\mathbf{x} \in S^d} \sum_{i=1}^N \|\mathbf{x} - \mathbf{x}_i\|^s$
for every $N$-point configuration $\omega_N = \{\mathbf{y}_1, \dots, \mathbf{y}_N\} \subset S^d$.
-/
theorem minSpherePotential_rpow_le_of_sharp_or_antipodal {d m N : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    (ω : Fin N → UnitSphere d) :
    minSpherePotential (fun t ↦ t ^ (s / 2)) ω ≤
      minSpherePotential (fun t ↦ t ^ (s / 2)) ω_bar := by
  have hle := maxSpherePotential_le_of_sharp_or_antipodal hd hω_bar
    (continuousOn_neg_rpow_half hs0)
    ⟨4 ^ (s / 2),
      (isStrictCompletelyMonotoneOnIocFour_shifted_neg_rpow_half hs0 hs2).completelyMonotoneOn⟩
    ω
  rw [maxSpherePotential_neg_eq_neg_minSpherePotential,
    maxSpherePotential_neg_eq_neg_minSpherePotential] at hle
  linarith

/-- **Direct Euclidean Norm Form of Max-Min Riesz Polarization**: matches
$\inf_{\mathbf{x} \in S^d} \sum_{i=1}^N \|\mathbf{x} - \omega_i\|^s \le
\inf_{\mathbf{x} \in S^d} \sum_{i=1}^N \|\mathbf{x} - \overline{\omega}_i\|^s$. -/
theorem sInf_sum_norm_rpow_le_of_sharp_or_antipodal {d m N : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    (ω : Fin N → UnitSphere d) :
    sInf (Set.range fun x : UnitSphere d ↦
        ∑ i : Fin N, ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ s) ≤
      sInf (Set.range fun x : UnitSphere d ↦
        ∑ i : Fin N, ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
          (ω_bar i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ s) := by
  have h1 : (fun x : UnitSphere d ↦
      ∑ i : Fin N, ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ s) =
      spherePotential (fun t ↦ t ^ (s / 2)) ω :=
    funext fun x ↦ (spherePotential_rpow_half_eq s ω x).symm
  have h2 : (fun x : UnitSphere d ↦
      ∑ i : Fin N, ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
        (ω_bar i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ s) =
      spherePotential (fun t ↦ t ^ (s / 2)) ω_bar :=
    funext fun x ↦ (spherePotential_rpow_half_eq s ω_bar x).symm
  rw [h1, h2, ← minSpherePotential_def, ← minSpherePotential_def]
  exact minSpherePotential_rpow_le_of_sharp_or_antipodal hd hs0 hs2 hω_bar ω

/-- **Equality Rigidity for Max-Min Riesz Polarization**: for $d \ge 1$ and $0 < s < 2$, equality
of minimal Riesz potentials implies that $\omega$ is $m$-sharp with the same pairwise inner
products and chordal distances as $\overline{\omega}_N$. -/
theorem eq_sharp_of_minSpherePotential_rpow_eq_of_sharp_or_antipodal {d m N : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    {ω : Fin N → UnitSphere d}
    (heq : minSpherePotential (fun t ↦ t ^ (s / 2)) ω =
      minSpherePotential (fun t ↦ t ^ (s / 2)) ω_bar) :
    IsSharpConfiguration d m ω ∧ pairInnerProducts ω = pairInnerProducts ω_bar ∧
      pairChordalDistances ω = pairChordalDistances ω_bar := by
  have heq_neg : maxSpherePotential (fun t ↦ -(t ^ (s / 2))) ω =
      maxSpherePotential (fun t ↦ -(t ^ (s / 2))) ω_bar := by
    rw [maxSpherePotential_neg_eq_neg_minSpherePotential,
      maxSpherePotential_neg_eq_neg_minSpherePotential, heq]
  exact eq_sharp_of_maxSpherePotential_eq_of_sharp_or_antipodal hd hω_bar
    (continuousOn_neg_rpow_half hs0)
    ⟨4 ^ (s / 2), isStrictCompletelyMonotoneOnIocFour_shifted_neg_rpow_half hs0 hs2⟩
    heq_neg

/-- **Min-Max Gaussian Polarization Optimality**: for $d \ge 1$, $\sigma > 0$, and any strongly
$m$-sharp or antipodal $m$-sharp configuration $\overline{\omega}_N \subset S^d$, one has
$\max_{\mathbf{x} \in S^d} \sum_{i=1}^N e^{-\sigma \|\mathbf{x} - \mathbf{x}_i\|^2} \le
\max_{\mathbf{x} \in S^d} \sum_{i=1}^N e^{-\sigma \|\mathbf{x} - \mathbf{y}_i\|^2}$
for every $N$-point configuration $\omega_N = \{\mathbf{y}_1, \dots, \mathbf{y}_N\} \subset S^d$.
-/
theorem maxSpherePotential_exp_le_of_sharp_or_antipodal {d m N : ℕ} (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    (ω : Fin N → UnitSphere d) :
    maxSpherePotential (fun t ↦ Real.exp (-σ * t)) ω_bar ≤
      maxSpherePotential (fun t ↦ Real.exp (-σ * t)) ω :=
  maxSpherePotential_le_of_sharp_or_antipodal hd hω_bar
    (continuousOn_exp_neg_mul σ)
    ⟨0, by simpa using (isStrictCompletelyMonotoneOnIocFour_exp_neg_mul hσ).completelyMonotoneOn⟩
    ω

/-- **Equality Rigidity for Min-Max Gaussian Polarization**: for $d \ge 1$ and $\sigma > 0$,
equality of maximal Gaussian potentials implies that $\omega$ is $m$-sharp with the same pairwise
inner products and chordal distances as $\overline{\omega}_N$. -/
theorem eq_sharp_of_maxSpherePotential_exp_eq_of_sharp_or_antipodal {d m N : ℕ} (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {ω_bar : Fin N → UnitSphere d}
    (hω_bar : IsStronglySharpConfig m ω_bar ∨
      (IsAntipodalConfig ω_bar ∧ IsSharpConfiguration d m ω_bar))
    {ω : Fin N → UnitSphere d}
    (heq : maxSpherePotential (fun t ↦ Real.exp (-σ * t)) ω =
      maxSpherePotential (fun t ↦ Real.exp (-σ * t)) ω_bar) :
    IsSharpConfiguration d m ω ∧ pairInnerProducts ω = pairInnerProducts ω_bar ∧
      pairChordalDistances ω = pairChordalDistances ω_bar :=
  eq_sharp_of_maxSpherePotential_eq_of_sharp_or_antipodal hd hω_bar
    (continuousOn_exp_neg_mul σ)
    ⟨0, by simpa using isStrictCompletelyMonotoneOnIocFour_exp_neg_mul hσ⟩
    heq

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Joint non-vacuity check on `equilateralTriangleConfig` (strongly $1$-sharp on $S^1$) for
max-min Riesz polarization ($s = 1$). -/
theorem equilateralTriangleConfig_minSpherePotential_norm_ge (ω : Fin 3 → UnitSphere 1) :
    minSpherePotential (fun t ↦ t ^ ((1 : ℝ) / 2)) ω ≤
      minSpherePotential (fun t ↦ t ^ ((1 : ℝ) / 2)) equilateralTriangleConfig :=
  minSpherePotential_rpow_le_of_sharp_or_antipodal le_rfl zero_lt_one one_lt_two
    (Or.inl isStronglySharpConfig_one_equilateralTriangleConfig) ω

/-- Joint non-vacuity check on `crossPolytopeSphereConfig d` (antipodal $2$-sharp on $S^d$ for
$d \ge 1$) for min-max Gaussian polarization ($\sigma = 1$). -/
theorem crossPolytopeSphereConfig_maxSpherePotential_exp_le {d : ℕ} (hd : 1 ≤ d)
    (ω : Fin (2 * (d + 1)) → UnitSphere d) :
    maxSpherePotential (fun t ↦ Real.exp (-(1 : ℝ) * t)) (crossPolytopeSphereConfig d) ≤
      maxSpherePotential (fun t ↦ Real.exp (-(1 : ℝ) * t)) ω :=
  maxSpherePotential_exp_le_of_sharp_or_antipodal hd zero_lt_one
    (Or.inr ⟨isAntipodalConfig_crossPolytopeSphereConfig d,
      isSharpConfiguration_two_crossPolytopeSphereConfig hd⟩)
    ω

end Papers.arxiv_2203_13756

end

