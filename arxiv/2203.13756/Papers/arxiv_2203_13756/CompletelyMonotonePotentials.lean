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

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Papers.arxiv_2203_13756.SharpMaxima

/-!
# Completely Monotone Potentials, Injective Density, and Riesz/Gaussian Kernels

Develops the potential-energy identities, derivative convexity/concavity properties of completely
monotone kernels on $(0, 4]$, density of injective configurations on $S^d$ ($d \ge 1$), and strict
complete monotonicity of shifted Riesz and Gaussian kernels under standard Lean axioms:

1. **Regularity and convexity/concavity of completely monotone kernels**:
   Smoothness on $(0, 4)$, alternating derivative signs $(-1)^r f^{(r)}(t) \ge 0$, convexity of
   even-order derivatives $f^{(2k)}$, and concavity of odd-order derivatives $f^{(2k+1)}$ on
   $(0, 4)$ for any $f$ satisfying `CompletelyMonotoneOn f (Set.Ioc 0 4)`.
2. **Global maximum attainment and potential–energy identities**:
   Shift-by-constant invariance of `spherePotential` and `maxSpherePotential`, global maximum
   attainment at configuration nodes for strongly sharp or antipodal sharp configurations under
   shifted completely monotone potentials, and double-sum identities relating `maxSpherePotential`
   and `pairChordalEnergy`.
3. **Density of injective configurations on $S^d$ ($d \ge 1$)**:
   Arbitrary multiset configurations on $S^d$ ($d \ge 1$) can be approximated in norm
   by injective configurations via great-circle perturbations, extending universal lower bounds on
   `pairChordalEnergy` from injective configurations to all configurations.
4. **Shifted Riesz ($0 < s < 2$) and Gaussian ($\sigma > 0$) kernels**:
   Continuity on $[0, 4]$ and `IsStrictCompletelyMonotoneOnIocFour` for
   $t \mapsto -t^{s/2} + 4^{s/2}$ ($0 < s < 2$) and $t \mapsto e^{-\sigma t}$ ($\sigma > 0$).

## Main declarations

* `Papers.arxiv_2203_13756.contDiffOn_Ioo_of_completelyMonotoneOn_Ioc`,
  `Papers.arxiv_2203_13756.convexOn_even_iteratedDeriv_of_completelyMonotoneOn_Ioc`,
  `Papers.arxiv_2203_13756.concaveOn_odd_iteratedDeriv_of_completelyMonotoneOn_Ioc`
* `Papers.arxiv_2203_13756.spherePotential_apply_eq_maxSpherePotential_of_sharp_or_antipodal`,
  `Papers.arxiv_2203_13756.sum_spherePotential_self_eq_pairChordalEnergy_add`,
  `Papers.arxiv_2203_13756.pairChordalEnergy_add_le_mul_maxSpherePotential`,
  `Papers.arxiv_2203_13756.mul_maxSpherePotential_eq_pairChordalEnergy_add_of_sharp_or_antipodal`
* `Papers.arxiv_2203_13756.exists_injective_approx_unitSphere`,
  `Papers.arxiv_2203_13756.pairChordalEnergy_le_of_forall_injective`
* `Papers.arxiv_2203_13756.isStrictCompletelyMonotoneOnIocFour_shifted_neg_rpow_half`,
  `Papers.arxiv_2203_13756.isStrictCompletelyMonotoneOnIocFour_exp_neg_mul`

## Source correspondence

* `main.tex` (`arXiv:2203.13756v1`):
  * Section 5, proof of Theorem 2.5, smoothness and derivative convexity
    and concavity of completely monotone kernels:
    `contDiffOn_Ioo_of_completelyMonotoneOn_Ioc`,
    `differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc`,
    `neg_one_pow_mul_iteratedDeriv_nonneg_of_completelyMonotoneOn_Ioc`,
    `convexOn_even_iteratedDeriv_of_completelyMonotoneOn_Ioc`,
    `concaveOn_odd_iteratedDeriv_of_completelyMonotoneOn_Ioc`.
  * Section 5, proof of Theorem 2.5, Equation  and double-sum
    identities: `spherePotential_add_const`, `maxSpherePotential_add_const`,
    `spherePotential_apply_eq_maxSpherePotential_of_sharp_or_antipodal`,
    `sum_spherePotential_self_eq_pairChordalEnergy_add`,
    `pairChordalEnergy_add_le_mul_maxSpherePotential`,
    `mul_maxSpherePotential_eq_pairChordalEnergy_add_of_sharp_or_antipodal`.
  * Section 5, proof of Theorem 2.5, approximation of multiset
    configurations by injective configurations:
    `exists_injective_approx_unitSphere`, `pairChordalEnergy_le_of_forall_injective`.
  * Section 2, Corollaries 2.6 and 2.7, Riesz and Gaussian kernels:
    `continuousOn_neg_rpow_half`, `isStrictCompletelyMonotoneOnIocFour_shifted_neg_rpow_half`,
    `continuousOn_exp_neg_mul`, `isStrictCompletelyMonotoneOnIocFour_exp_neg_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter Metric Quadrature Set TauCeti
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2203_13756

/-! ### 1. Derivative Regularity, Convexity, and Concavity of Completely Monotone Kernels -/

/-- Any function completely monotone on $(0, 4]$ is smooth ($C^\infty$) on $(0, 4)$. -/
theorem contDiffOn_Ioo_of_completelyMonotoneOn_Ioc {f : ℝ → ℝ}
    (hf : CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo 0 4) :=
  hf.contDiffOn.mono Set.Ioo_subset_Ioc_self

/-- Every iterated derivative $f^{(r)}$ of a function completely monotone on $(0, 4]$ is
differentiable on $(0, 4)$. -/
theorem differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc {f : ℝ → ℝ}
    (hf : CompletelyMonotoneOn f (Set.Ioc 0 4)) (r : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv r f) (Set.Ioo 0 4) := by
  have hcd := contDiffOn_Ioo_of_completelyMonotoneOn_Ioc hf
  intro t ht
  have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) f t := hcd.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hdiff_within : DifferentiableWithinAt ℝ (iteratedDerivWithin r f (Set.Ioo 0 4))
      (Set.Ioo 0 4) t :=
    (hcd.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r))
      isOpen_Ioo.uniqueDiffOn) t ht
  refine hdiff_within.congr (fun u hu ↦ ?_) ?_
  · exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      ((hcd.contDiffAt (isOpen_Ioo.mem_nhds hu)).of_le (by simp)) hu).symm
  · exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hcd_at.of_le (by simp)) ht).symm

/-- Alternating-sign nonnegativity $(-1)^r f^{(r)}(t) \ge 0$ on $(0, 4)$ for any function
completely monotone on $(0, 4]$. -/
theorem neg_one_pow_mul_iteratedDeriv_nonneg_of_completelyMonotoneOn_Ioc {f : ℝ → ℝ}
    (hf : CompletelyMonotoneOn f (Set.Ioc 0 4)) (r : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 4) :
    0 ≤ (-1) ^ r * iteratedDeriv r f t := by
  have ht_ioc : t ∈ Set.Ioc (0 : ℝ) 4 := Set.Ioo_subset_Ioc_self ht
  have hnhds : Set.Ioc (0 : ℝ) 4 ∈ 𝓝 t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Ioc_self
  have hcd_at : ContDiffAt ℝ r f t := (hf.contDiffOn.contDiffAt hnhds).of_le (by simp)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 4) hcd_at ht_ioc]
  exact hf.neg_one_pow_mul_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioc 0 4) r ht_ioc

/-- Even-order iterated derivatives $f^{(2k)}$ of a function completely monotone on $(0, 4]$ are
convex on $(0, 4)$. -/
theorem convexOn_even_iteratedDeriv_of_completelyMonotoneOn_Ioc {f : ℝ → ℝ}
    (hf : CompletelyMonotoneOn f (Set.Ioc 0 4)) (k : ℕ) :
    ConvexOn ℝ (Set.Ioo 0 4) (iteratedDeriv (2 * k) f) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioo 0 4)
    (differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc hf (2 * k)) ?_ ?_
  · rw [← iteratedDeriv_succ]
    exact differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc hf (2 * k + 1)
  · intro t ht
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
      ← iteratedDeriv_succ]
    have hsign := neg_one_pow_mul_iteratedDeriv_nonneg_of_completelyMonotoneOn_Ioc
      hf (2 * k + 2) ht
    have hpow : (-1 : ℝ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    rw [hpow, one_mul] at hsign
    rwa [show 2 * k + 1 + 1 = 2 * k + 2 by ring]

/-- Odd-order iterated derivatives $f^{(2k+1)}$ of a function completely monotone on $(0, 4]$ are
concave on $(0, 4)$. -/
theorem concaveOn_odd_iteratedDeriv_of_completelyMonotoneOn_Ioc {f : ℝ → ℝ}
    (hf : CompletelyMonotoneOn f (Set.Ioc 0 4)) (k : ℕ) :
    ConcaveOn ℝ (Set.Ioo 0 4) (iteratedDeriv (2 * k + 1) f) := by
  refine neg_convexOn_iff.mp (convexOn_of_deriv2_nonneg' (convex_Ioo 0 4)
    (differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc hf (2 * k + 1)).neg ?_ ?_)
  · have hderiv : deriv (-iteratedDeriv (2 * k + 1) f) = -iteratedDeriv (2 * k + 2) f := by
      ext u
      exact (deriv.neg (f := iteratedDeriv (2 * k + 1) f) (x := u)).trans
        (congrArg Neg.neg (congrFun (iteratedDeriv_succ (n := 2 * k + 1) (f := f)) u).symm)
    rw [hderiv]
    exact (differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc hf (2 * k + 2)).neg
  · intro t ht
    have hderiv1 : deriv (-iteratedDeriv (2 * k + 1) f) = -iteratedDeriv (2 * k + 2) f := by
      ext u
      exact (deriv.neg (f := iteratedDeriv (2 * k + 1) f) (x := u)).trans
        (congrArg Neg.neg (congrFun (iteratedDeriv_succ (n := 2 * k + 1) (f := f)) u).symm)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
      hderiv1]
    rw [deriv.neg (f := iteratedDeriv (2 * k + 2) f) (x := t), ← iteratedDeriv_succ]
    have hsign := neg_one_pow_mul_iteratedDeriv_nonneg_of_completelyMonotoneOn_Ioc
      hf (2 * k + 3) ht
    have hpow : (-1 : ℝ) ^ (2 * k + 3) = -1 := Odd.neg_one_pow ⟨k + 1, by ring⟩
    rw [hpow, neg_one_mul] at hsign
    exact hsign

/-! ### 2. Global Maximum Attainment and Potential–Energy Identities -/

/-- Adding an additive constant $c$ to the kernel $f$ shifts `spherePotential` by $Nc$. -/
theorem spherePotential_add_const {d N : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    spherePotential (fun t ↦ f t + c) ω x = spherePotential f ω x + (N : ℝ) * c := by
  rw [spherePotential_def, spherePotential_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Adding an additive constant $c$ to a kernel continuous on $[0, 4]$ shifts `maxSpherePotential`
by $Nc$. -/
theorem maxSpherePotential_add_const {d N : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 4)) (c : ℝ) (ω : Fin N → UnitSphere d) :
    maxSpherePotential (fun t ↦ f t + c) ω = maxSpherePotential f ω + (N : ℝ) * c := by
  have : Nonempty (UnitSphere d) := ⟨antipodalPairConfig d 0⟩
  have hfc_cont : ContinuousOn (fun t ↦ f t + c) (Set.Icc 0 4) :=
    hf_cont.add continuousOn_const
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_spherePotential hf_cont ω).continuousOn
  obtain ⟨x₁, _, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_spherePotential hfc_cont ω).continuousOn
  have heq₀ : spherePotential f ω x₀ = maxSpherePotential f ω :=
    (isMaxOn_spherePotential_iff_eq_maxSpherePotential hf_cont ω x₀).mp hx₀
  have heq₁ : spherePotential (fun t ↦ f t + c) ω x₁ =
      maxSpherePotential (fun t ↦ f t + c) ω :=
    (isMaxOn_spherePotential_iff_eq_maxSpherePotential hfc_cont ω x₁).mp hx₁
  refine le_antisymm ?_ ?_
  · rw [← heq₁, spherePotential_add_const]
    linarith [spherePotential_le_maxSpherePotential hf_cont ω x₁]
  · rw [← heq₀, ← spherePotential_add_const]
    exact spherePotential_le_maxSpherePotential hfc_cont ω x₀

/-- For any strongly $m$-sharp or antipodal $m$-sharp configuration $\omega$ on $S^d$ ($d, m \ge 1$)
and any kernel $f$ continuous on $[0, 4]$ that becomes completely monotone on $(0, 4]$ after adding
a constant, `spherePotential f ω` attains `maxSpherePotential f ω` at every node $\omega_\ell$. -/
theorem spherePotential_apply_eq_maxSpherePotential_of_sharp_or_antipodal {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d}
    (hω : IsStronglySharpConfig m ω ∨ (IsAntipodalConfig ω ∧ IsSharpConfiguration d m ω))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf_cm : ∃ c : ℝ, CompletelyMonotoneOn (fun t ↦ f t + c) (Set.Ioc 0 4))
    (l : Fin N) :
    spherePotential f ω (ω l) = maxSpherePotential f ω := by
  obtain ⟨c, hcm⟩ := hf_cm
  let fc : ℝ → ℝ := fun t ↦ f t + c
  have hfc_cont : ContinuousOn fc (Set.Icc 0 4) := hf_cont.add continuousOn_const
  have hmax : IsMaxOn (spherePotential fc ω) Set.univ (ω l) := by
    rcases hω with hstrong | ⟨hant, hsharp⟩
    · have hodd : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      have hconc : ConcaveOn ℝ (Set.Ioo 0 4) (iteratedDeriv (2 * m - 1) fc) := by
        rw [hodd]
        exact concaveOn_odd_iteratedDeriv_of_completelyMonotoneOn_Ioc hcm (m - 1)
      exact isMaxOn_spherePotential_of_isStronglySharpConfig hd hm hstrong hfc_cont
        (fun r _ ↦ differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc hcm r) hconc l
    · have heven : 2 * m - 2 = 2 * (m - 1) := by omega
      have hconv : ConvexOn ℝ (Set.Ioo 0 4) (iteratedDeriv (2 * m - 2) fc) := by
        rw [heven]
        exact convexOn_even_iteratedDeriv_of_completelyMonotoneOn_Ioc hcm (m - 1)
      exact isMaxOn_spherePotential_of_isAntipodal_isSharpConfig hd hm hant hsharp hfc_cont
        (fun r _ ↦ differentiableOn_iteratedDeriv_of_completelyMonotoneOn_Ioc hcm r) hconv l
  have heq : spherePotential fc ω (ω l) = maxSpherePotential fc ω :=
    (isMaxOn_spherePotential_iff_eq_maxSpherePotential hfc_cont ω (ω l)).mp hmax
  rw [spherePotential_add_const, maxSpherePotential_add_const hf_cont] at heq
  linarith

/-- Summing `spherePotential f ω` over all nodes of $\omega$ decomposes into the off-diagonal
`pairChordalEnergy f ω` plus the diagonal contribution $N f(0)$. -/
theorem sum_spherePotential_self_eq_pairChordalEnergy_add {d N : ℕ} (f : ℝ → ℝ)
    (ω : Fin N → UnitSphere d) :
    ∑ j : Fin N, spherePotential f ω (ω j) = pairChordalEnergy f ω + (N : ℝ) * f 0 := by
  simp_rw [spherePotential_def]
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag (Finset.univ : Finset (Fin N)),
    Finset.sum_union (Finset.disjoint_diag_offDiag _), ← pairChordalEnergy_apply, add_comm]
  congr 1
  have hdiag : ∀ ij ∈ (Finset.univ : Finset (Fin N)).diag,
      f (‖(ω ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
        (ω ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) = f 0 := fun ij hij ↦ by
    rw [(Finset.mem_diag.mp hij).2, sub_self, norm_zero, sq, mul_zero]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.diag_card, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- For any point configuration $\omega$ on $S^d$ and any kernel $f$ continuous on $[0, 4]$, the
sum of `pairChordalEnergy f ω` and $N f(0)$ is at most $N \cdot Q_f(\omega; S^d)$. -/
theorem pairChordalEnergy_add_le_mul_maxSpherePotential {d N : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 4)) (ω : Fin N → UnitSphere d) :
    pairChordalEnergy f ω + (N : ℝ) * f 0 ≤ (N : ℝ) * maxSpherePotential f ω := by
  rw [← sum_spherePotential_self_eq_pairChordalEnergy_add]
  calc
    ∑ j : Fin N, spherePotential f ω (ω j) ≤ ∑ _j : Fin N, maxSpherePotential f ω :=
      Finset.sum_le_sum fun j _ ↦ spherePotential_le_maxSpherePotential hf_cont ω (ω j)
    _ = (N : ℝ) * maxSpherePotential f ω := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For any strongly $m$-sharp or antipodal $m$-sharp configuration $\omega$ on $S^d$ ($d, m \ge 1$)
and any kernel $f$ continuous on $[0, 4]$ that becomes completely monotone on $(0, 4]$ after adding
a constant, $N \cdot Q_f(\omega; S^d)$ equals `pairChordalEnergy f ω` plus $N f(0)$. -/
theorem mul_maxSpherePotential_eq_pairChordalEnergy_add_of_sharp_or_antipodal {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d}
    (hω : IsStronglySharpConfig m ω ∨ (IsAntipodalConfig ω ∧ IsSharpConfiguration d m ω))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf_cm : ∃ c : ℝ, CompletelyMonotoneOn (fun t ↦ f t + c) (Set.Ioc 0 4)) :
    (N : ℝ) * maxSpherePotential f ω = pairChordalEnergy f ω + (N : ℝ) * f 0 := by
  rw [← sum_spherePotential_self_eq_pairChordalEnergy_add]
  have hsum : ∑ j : Fin N, spherePotential f ω (ω j) = ∑ _j : Fin N, maxSpherePotential f ω :=
    Finset.sum_congr rfl fun j _ ↦
      spherePotential_apply_eq_maxSpherePotential_of_sharp_or_antipodal hd hm hω hf_cont hf_cm j
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 3. Density of Injective Configurations on $S^d$ ($d \ge 1$) -/

private lemma exists_unit_orthogonal {d : ℕ} (hd : 1 ≤ d) (u : UnitSphere d) :
    ∃ v : EuclideanSpace ℝ (Fin (d + 1)),
      ‖v‖ = 1 ∧ ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), v⟫ = 0 := by
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    norm_num at hval
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₁ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁_orth : ⟪e₀, e₁⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right, hne01]
  have hu_e₀ : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), e₀⟫ =
      (u : EuclideanSpace ℝ (Fin (d + 1))) i₀ := by
    simp [e₀, EuclideanSpace.inner_single_right]
  have hu_e₁ : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), e₁⟫ =
      (u : EuclideanSpace ℝ (Fin (d + 1))) i₁ := by
    simp [e₁, EuclideanSpace.inner_single_right]
  let a := (u : EuclideanSpace ℝ (Fin (d + 1))) i₀
  let b := (u : EuclideanSpace ℝ (Fin (d + 1))) i₁
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith
    exact ⟨e₀, he₀_norm, by rw [hu_e₀]; exact ha⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    let v : EuclideanSpace ℝ (Fin (d + 1)) := (-b / r) • e₀ + (a / r) • e₁
    refine ⟨v, ?_, ?_⟩
    · have hv_sq : ‖v‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, he₀_norm, he₁_norm, inner_smul_left,
          inner_smul_right, he₀₁_orth]
        simp only [Real.norm_eq_abs, mul_one, mul_zero, RCLike.conj_to_real]
        rw [sq_abs, sq_abs]
        have hr_ne : r ^ 2 ≠ 0 := by positivity
        field_simp [hr_pos.ne']
        linarith
      nlinarith [norm_nonneg v]
    · simp only [v, inner_add_right, inner_smul_right, hu_e₀, hu_e₁]
      change (-b / r) * a + (a / r) * b = 0
      ring

private def greatCircleArc {d : ℕ} (u : UnitSphere d)
    (v : EuclideanSpace ℝ (Fin (d + 1))) (hv_norm : ‖v‖ = 1)
    (huv : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), v⟫ = 0) (θ : ℝ) : UnitSphere d :=
  ⟨Real.cos θ • (u : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin θ • v, by
    rw [mem_sphere_zero_iff_norm]
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq : ‖Real.cos θ • (u : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin θ • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu_norm, hv_norm, inner_smul_left,
        inner_smul_right, huv]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, RCLike.conj_to_real]
      rw [sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg
      (Real.cos θ • (u : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin θ • v)]⟩

private lemma injOn_greatCircleArc_Ioo {d : ℕ} (u : UnitSphere d)
    (v : EuclideanSpace ℝ (Fin (d + 1))) (hv_norm : ‖v‖ = 1)
    (huv : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), v⟫ = 0) :
    Set.InjOn (greatCircleArc u v hv_norm huv) (Set.Ioo 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hγ
  have hinner : ∀ θ : ℝ,
      ⟪(greatCircleArc u v hv_norm huv θ : EuclideanSpace ℝ (Fin (d + 1))), v⟫ = Real.sin θ := by
    intro θ
    change ⟪Real.cos θ • (u : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin θ • v, v⟫ = Real.sin θ
    rw [inner_add_left, inner_smul_left, inner_smul_left, huv, real_inner_self_eq_norm_sq,
      hv_norm]
    simp
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    rw [← hinner θ₁, ← hinner θ₂, hγ]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmem₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  have hmem₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  exact Real.strictMonoOn_sin.injOn hmem₁ hmem₂ hsin

/-- Every $N$-point configuration on $S^d$ ($d \ge 1$) can be approximated within $\varepsilon > 0$
in Euclidean norm by an injective $N$-point configuration on $S^d$. -/
theorem exists_injective_approx_unitSphere {d N : ℕ} (hd : 1 ≤ d)
    (ω : Fin N → UnitSphere d) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω' : Fin N → UnitSphere d, Function.Injective ω' ∧
      ∀ i : Fin N,
        ‖(ω' i : EuclideanSpace ℝ (Fin (d + 1))) -
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ < ε := by
  induction N with
  | zero =>
    exact ⟨ω, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y, hy_inj, hy_dist⟩ := ih (ω ∘ Fin.castSucc)
    let u : UnitSphere d := ω (Fin.last n)
    obtain ⟨v, hv_norm, huv⟩ := exists_unit_orthogonal hd u
    let γ := greatCircleArc u v hv_norm huv
    have hγ_cont : Continuous fun θ : ℝ ↦ (γ θ : EuclideanSpace ℝ (Fin (d + 1))) := by
      change Continuous fun θ : ℝ ↦
        Real.cos θ • (u : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin θ • v
      exact (Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)
    have hγ0 : (γ 0 : EuclideanSpace ℝ (Fin (d + 1))) = (u : EuclideanSpace ℝ (Fin (d + 1))) := by
      change Real.cos 0 • (u : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin 0 • v = _
      simp
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
    let δ : ℝ := min 1 δ₁
    have hδ_pos : 0 < δ := lt_min zero_lt_one hδ₁_pos
    have hinf_Ioo : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
    have hinj_δ : Set.InjOn γ (Set.Ioo (0 : ℝ) δ) :=
      (injOn_greatCircleArc_Ioo u v hv_norm huv).mono
        (Set.Ioo_subset_Ioo_right (min_le_left 1 δ₁))
    have hinf_img : (γ '' Set.Ioo (0 : ℝ) δ).Infinite := hinf_Ioo.image hinj_δ
    obtain ⟨z, hz_img, hz_not_range⟩ := hinf_img.exists_notMem_finite (Set.finite_range y)
    obtain ⟨θ, hθ, rfl⟩ := hz_img
    have hθ_close :
        ‖(γ θ : EuclideanSpace ℝ (Fin (d + 1))) - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ < ε := by
      have hd_θ : dist θ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
        exact lt_of_lt_of_le hθ.2 (min_le_right 1 δ₁)
      have := hδ₁ hd_θ
      rwa [hγ0, dist_eq_norm] at this
    refine ⟨Fin.snoc y (γ θ), ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact False.elim (hz_not_range ⟨j, hij.symm⟩)
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim (hz_not_range ⟨i, hij⟩)
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hy_inj hij)
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simpa [Fin.snoc_last, u] using hθ_close
      | cast j =>
        simpa [Fin.snoc_castSucc] using hy_dist j

private lemma continuous_pairChordalEnergy {d N : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 4)) :
    Continuous (fun ω : Fin N → UnitSphere d ↦ pairChordalEnergy f ω) := by
  have hfn : (fun ω : Fin N → UnitSphere d ↦ pairChordalEnergy f ω) =
      fun ω ↦ ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
        f (‖(ω ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (ω ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
    ext ω
    exact pairChordalEnergy_apply f ω
  rw [hfn]
  have hterm : ∀ ij : Fin N × Fin N, Continuous fun ω : Fin N → UnitSphere d ↦
      f (‖(ω ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
        (ω ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := fun ij ↦ by
    have hsq : Continuous fun ω : Fin N → UnitSphere d ↦
        ‖(ω ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (ω ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 :=
      (((continuous_subtype_val.comp (continuous_apply ij.1)).sub
        (continuous_subtype_val.comp (continuous_apply ij.2))).norm).pow 2
    exact hf_cont.comp_continuous hsq fun ω ↦ norm_sub_sq_mem_Icc (ω ij.1) (ω ij.2)
  have hind : ∀ s : Finset (Fin N × Fin N), Continuous fun ω : Fin N → UnitSphere d ↦
      ∑ ij ∈ s, f (‖(ω ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
        (ω ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert ij s hij ih =>
      have hsum : (fun ω : Fin N → UnitSphere d ↦
          ∑ kl ∈ insert ij s, f (‖(ω kl.1 : EuclideanSpace ℝ (Fin (d + 1))) -
            (ω kl.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)) =
          fun ω ↦ f (‖(ω ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
            (ω ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) +
            ∑ kl ∈ s, f (‖(ω kl.1 : EuclideanSpace ℝ (Fin (d + 1))) -
              (ω kl.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
        ext ω; exact Finset.sum_insert hij
      rw [hsum]
      exact (hterm ij).add ih
  exact hind _

/-- Any lower bound on `pairChordalEnergy f` that holds for all injective $N$-point configurations
on $S^d$ ($d \ge 1$) extends by continuity to arbitrary $N$-point configurations whenever $f$ is
continuous on $[0, 4]$. -/
theorem pairChordalEnergy_le_of_forall_injective {d N : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 4)) {B : ℝ}
    (hB : ∀ ω' : Fin N → UnitSphere d, Function.Injective ω' → B ≤ pairChordalEnergy f ω')
    (ω : Fin N → UnitSphere d) :
    B ≤ pairChordalEnergy f ω := by
  by_contra! hlt
  let η : ℝ := B - pairChordalEnergy f ω
  have hη : 0 < η := sub_pos.mpr hlt
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp (continuous_pairChordalEnergy hf_cont).continuousAt η hη
  obtain ⟨ω', hinj, hdist⟩ := exists_injective_approx_unitSphere hd ω hδ
  have hd_pi : dist ω' ω < δ := (dist_pi_lt_iff hδ).mpr fun i ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hdist i
  have hnear : dist (pairChordalEnergy f ω') (pairChordalEnergy f ω) < η := hclose hd_pi
  rw [Real.dist_eq] at hnear
  linarith [hB ω' hinj, (abs_lt.mp hnear).2]

/-! ### 4. Shifted Riesz ($0 < s < 2$) and Gaussian ($\sigma > 0$) Potentials -/

/-- Continuity of the negative Riesz chordal kernel $t \mapsto -t^{s/2}$ on $[0, 4]$ for $s > 0$. -/
theorem continuousOn_neg_rpow_half {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t : ℝ ↦ -(t ^ (s / 2))) (Set.Icc 0 4) := by
  have hcont : Continuous fun t : ℝ ↦ t ^ (s / 2) :=
    continuous_iff_continuousAt.mpr fun x ↦
      continuousAt_id.rpow_const (Or.inr (by linarith))
  exact hcont.neg.continuousOn

private def rieszDerivCoeff (α : ℝ) : ℕ → ℝ
  | 0 => -α
  | m + 1 => rieszDerivCoeff α m * (α - ((m : ℝ) + 1))

private lemma neg_one_pow_mul_rieszDerivCoeff_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ m : ℕ, 0 < (-1) ^ (m + 1) * rieszDerivCoeff α m
  | 0 => by
    simp [rieszDerivCoeff, hα0]
  | m + 1 => by
    have ih := neg_one_pow_mul_rieszDerivCoeff_pos hα0 hα1 m
    have hfactor : 0 < (m : ℝ) + 1 - α := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hid : (-1 : ℝ) ^ (m + 2) * rieszDerivCoeff α (m + 1) =
        ((-1 : ℝ) ^ (m + 1) * rieszDerivCoeff α m) * ((m : ℝ) + 1 - α) := by
      simp only [rieszDerivCoeff, pow_succ]
      ring
    rw [hid]
    exact mul_pos ih hfactor

private lemma iteratedDeriv_succ_shifted_neg_rpow (α : ℝ) :
    ∀ (m : ℕ) {t : ℝ}, 0 < t →
      iteratedDeriv (m + 1) (fun u : ℝ ↦ -(u ^ α) + 4 ^ α) t =
        rieszDerivCoeff α m * t ^ (α - ((m : ℝ) + 1))
  | 0, t, ht => by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ α) + 4 ^ α)
        (-(α * t ^ (α - 1))) t :=
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).neg).add_const (4 ^ α)
    rw [hd.deriv]
    simp [rieszDerivCoeff]
  | m + 1, t, ht => by
    have hev : iteratedDeriv (m + 1) (fun u : ℝ ↦ -(u ^ α) + 4 ^ α) =ᶠ[𝓝 t]
        fun u : ℝ ↦ rieszDerivCoeff α m * u ^ (α - ((m : ℝ) + 1)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact iteratedDeriv_succ_shifted_neg_rpow α m hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : HasDerivAt (fun u : ℝ ↦ rieszDerivCoeff α m * u ^ (α - ((m : ℝ) + 1)))
        (rieszDerivCoeff α m *
          ((α - ((m : ℝ) + 1)) * t ^ (α - ((m : ℝ) + 1) - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := α - ((m : ℝ) + 1)) (Or.inl ht.ne')).const_mul
        (rieszDerivCoeff α m)
    rw [hd.deriv]
    simp only [rieszDerivCoeff, Nat.cast_add, Nat.cast_one]
    have hexp : α - ((m : ℝ) + 1) - 1 = α - ((m : ℝ) + 1 + 1) := by ring
    rw [hexp]
    ring

/-- For $0 < s < 2$, the shifted negative Riesz kernel $t \mapsto -t^{s/2} + 4^{s/2}$ is strictly
completely monotone on $(0, 4]$. -/
theorem isStrictCompletelyMonotoneOnIocFour_shifted_neg_rpow_half {s : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) :
    IsStrictCompletelyMonotoneOnIocFour (fun t : ℝ ↦ -(t ^ (s / 2)) + 4 ^ (s / 2)) := by
  let α : ℝ := s / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  let g : ℝ → ℝ := fun t ↦ -(t ^ α) + 4 ^ α
  have hcd_at : ∀ {t : ℝ}, 0 < t → ContDiffAt ℝ (⊤ : ℕ∞) g t := fun {t} ht ↦
    ((Real.contDiffAt_rpow_const_of_ne ht.ne').neg).add contDiffAt_const
  have hcd_ioc : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioc 0 4) := fun t ht ↦
    (hcd_at ht.1).contDiffWithinAt
  have hpos_succ : ∀ (m : ℕ) {t : ℝ}, 0 < t → 0 < (-1) ^ (m + 1) * iteratedDeriv (m + 1) g t := by
    intro m t ht
    rw [iteratedDeriv_succ_shifted_neg_rpow α m ht, ← mul_assoc]
    exact mul_pos (neg_one_pow_mul_rieszDerivCoeff_pos hα0 hα1 m) (Real.rpow_pos_of_pos ht _)
  rw [isStrictCompletelyMonotoneOnIocFour_iff]
  refine ⟨?_, ?_⟩
  · rw [CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioc 0 4)]
    refine ⟨hcd_ioc, fun k t ht ↦ ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 4)
      ((hcd_at ht.1).of_le (by simp)) ht]
    rcases k with _ | m
    · simp only [pow_zero, iteratedDeriv_zero, one_mul, g]
      have hle : t ^ α ≤ (4 : ℝ) ^ α := Real.rpow_le_rpow ht.1.le ht.2 hα0.le
      linarith
    · exact (hpos_succ m ht.1).le
  · intro k t ht
    rcases k with _ | m
    · simp only [pow_zero, iteratedDeriv_zero, one_mul]
      have hlt : t ^ α < (4 : ℝ) ^ α := Real.rpow_lt_rpow ht.1.le ht.2 hα0
      linarith
    · exact hpos_succ m ht.1

/-- Continuity of the Gaussian chordal kernel $t \mapsto e^{-\sigma t}$ on $[0, 4]$ for any
$\sigma \in \mathbb{R}$. -/
theorem continuousOn_exp_neg_mul (σ : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Icc 0 4) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma iteratedDeriv_exp_neg_mul (σ : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun u : ℝ ↦ Real.exp (-σ * u)) t = (-σ) ^ k * Real.exp (-σ * t)
  | 0, t => by simp
  | k + 1, t => by
    have hfn : iteratedDeriv k (fun u : ℝ ↦ Real.exp (-σ * u)) =
        fun u : ℝ ↦ (-σ) ^ k * Real.exp (-σ * u) :=
      funext (iteratedDeriv_exp_neg_mul σ k)
    rw [iteratedDeriv_succ, hfn]
    have hd : HasDerivAt (fun u : ℝ ↦ (-σ) ^ k * Real.exp (-σ * u))
        ((-σ) ^ k * (Real.exp (-σ * t) * (-σ))) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -σ * u) (-σ) t := by
        simpa using (hasDerivAt_id t).const_mul (-σ)
      exact (hlin.exp).const_mul ((-σ) ^ k)
    rw [hd.deriv, pow_succ]
    ring

/-- For $\sigma > 0$, the Gaussian chordal kernel $t \mapsto e^{-\sigma t}$ is strictly completely
monotone on $(0, 4]$. -/
theorem isStrictCompletelyMonotoneOnIocFour_exp_neg_mul {σ : ℝ} (hσ : 0 < σ) :
    IsStrictCompletelyMonotoneOnIocFour (fun t : ℝ ↦ Real.exp (-σ * t)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-σ * t)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) g :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hpos : ∀ (k : ℕ) (t : ℝ), 0 < (-1) ^ k * iteratedDeriv k g t := by
    intro k t
    rw [iteratedDeriv_exp_neg_mul σ k t, ← mul_assoc, ← mul_pow]
    have hmul : (-1 : ℝ) * (-σ) = σ := by ring
    rw [hmul]
    exact mul_pos (pow_pos hσ k) (Real.exp_pos _)
  rw [isStrictCompletelyMonotoneOnIocFour_iff]
  exact ⟨CompletelyMonotoneOn.of_contDiff hcd (fun k t _ ↦ (hpos k t).le),
    fun k t _ ↦ hpos k t⟩

end Papers.arxiv_2203_13756

end
