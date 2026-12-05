module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucio Guerra, "Note about holomorphic maps
   on a compact Riemann surface", arXiv:2201.09289, https://arxiv.org/abs/2201.09289. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09289.MainTheorem
public import TauCeti.Topology.ComplexProjectiveSpace.Charts

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Analysis.Complex.RiemannSurface.Differential.FiniteDimensional
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import TauCeti.Analysis.Normed.Module.Ball.Action

/-!
# Fermat Quartic Witness and Section 1.3 Divisor-Fibre Counterexample

Constructs the smooth projective Fermat quartic
`X = {[X₀ : X₁ : X₂] ∈ ℂℙ² | X₀⁴ + X₁⁴ + X₂⁴ = 0}` as a compact, connected, Hausdorff
Riemann surface with three explicit holomorphic `1`-forms `fermatForm₀`, `fermatForm₁`,
`fermatForm₂ ∈ holomorphicOneForms X` (in affine `(x, y) = (X₀ / X₂, X₁ / X₂)`: `dx / y³`,
`x dx / y³`, `y dx / y³`), establishing `2 ≤ Module.finrank ℂ (holomorphicOneForms X)`.

Instantiates `SurjectiveRiemannMap`, `MarkedMap₁`, and `MarkedMap₂` on `FermatQuartic`, and
refutes the strict-equality remark in Section 1.3 of `arXiv:2201.09289` (`main.tex` line 123):
for `θ = fermatForm₂ - e^{iπ/4} • fermatForm₀`, `div(θ) = 4[p₀]`, so the degree-`2` divisor fibre
has cardinality `1 < 6 = C(4, 2) = C(deg div(θ), 2)`.

## Main declarations

* `FermatQuartic`, `fermatForm₀`, `fermatForm₁`, `fermatForm₂`,
  `two_le_finrank_holomorphicOneForms_fermatQuartic`, `surfaceGenus_fermatQuartic`
* `witnessSurjectiveMap`, `witnessMarkedMap₁`, `witnessMarkedMap₂`,
  `witnessMarkedMap₂_vanishingOrder`, `witnessMarkedMap₂_degree`, `witnessMarkedMap₂_theorem_main`
* `fermatErratumForm`, `fermatErratumForm_divisor`, `erratum_divisorFibre_card_eq_one`,
  `erratum_divisorFibre_card_lt_choose`

## Source correspondence

* Intended-domain genus-`3` witness for `main.tex`
  (`arXiv:2201.09289`), Theorem 1.1, and counterexample to the Section 1.3 equality remark.

## Formalization notes

* Section 1.3 (`main.tex`, line 123) states that the fibre of `(θ, D) ↦ (θ, deg D)` over `(θ, d)`
  has cardinality `(2g - 2).choose d`. On `FermatQuartic` (`g = 3`) with `θ = fermatErratumForm`
  (`div(θ) = 4[p₀]`) and `d = 2`, the fibre has cardinality `1 < 6 = (2g - 2).choose 2`.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold

namespace Papers.arxiv_2201_09289

open TauCeti TauCeti.AlgebraicGeometry TauCeti.ComplexProjectiveSpace TauCeti.RiemannSurface

/-! ### 1. The Fermat quartic in `ℂℙ²` -/

section FermatQuarticDef

/-- The homogeneous quartic equation `X₀⁴ + X₁⁴ + X₂⁴ = 0` on `ℂℙ²`. -/
@[expose] def isOnFermatQuartic : ComplexProjectiveSpace 2 → Prop :=
  ComplexProjectiveSpace.lift 2 (fun v ↦ v.1 0 ^ 4 + v.1 1 ^ 4 + v.1 2 ^ 4 = 0) fun c v ↦ by
    have hc : (c : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_zero_of_mem_unit_sphere c)
    simp only [Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_add, ← mul_add]
    exact propext ⟨fun h ↦ (mul_eq_zero.1 h).resolve_left hc, fun h ↦ by rw [h, mul_zero]⟩

private theorem isClosed_fermatQuarticSet :
    IsClosed { p : ComplexProjectiveSpace 2 | isOnFermatQuartic p } := by
  apply (isOpenQuotientMap_mk 2).isQuotientMap.isClosed_preimage.mp
  have hcoord (i : Fin 3) :
      Continuous (fun v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 ↦ v.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) i).comp continuous_subtype_val
  convert isClosed_eq ((((hcoord 0).pow 4).add ((hcoord 1).pow 4)).add ((hcoord 2).pow 4))
    (continuous_const (y := (0 : ℂ))) using 1
  ext v; simp [isOnFermatQuartic]

/-- The smooth projective Fermat quartic `{[X₀ : X₁ : X₂] ∈ ℂℙ² | X₀⁴ + X₁⁴ + X₂⁴ = 0}`. -/
@[expose] def FermatQuartic : Type :=
  { p : ComplexProjectiveSpace 2 // isOnFermatQuartic p }

/-- Subspace topology on `FermatQuartic` inherited from `ℂℙ²`. -/
instance instTopologicalSpaceFermatQuartic : TopologicalSpace FermatQuartic :=
  inferInstanceAs (TopologicalSpace { p : ComplexProjectiveSpace 2 // isOnFermatQuartic p })

/-- Hausdorff separation on `FermatQuartic` inherited from `ℂℙ²`. -/
instance instT2SpaceFermatQuartic : T2Space FermatQuartic :=
  inferInstanceAs (T2Space { p : ComplexProjectiveSpace 2 // isOnFermatQuartic p })

/-- Compactness of `FermatQuartic` as a closed subspace of `ℂℙ²`. -/
instance instCompactSpaceFermatQuartic : CompactSpace FermatQuartic :=
  isCompact_iff_compactSpace.mp isClosed_fermatQuarticSet.isCompact

private theorem isOnFermatQuartic_iff_of_mem_affineOpen {p : ComplexProjectiveSpace 2}
    {k : Fin 3} (hk : p ∈ affineOpen k) :
    isOnFermatQuartic p ↔ ratio k 0 p ^ 4 + ratio k 1 p ^ 4 + ratio k 2 p ^ 4 = 0 := by
  obtain ⟨v, rfl⟩ := mk_surjective 2 p
  have hvk4 : v.1 k ^ 4 ≠ 0 := pow_ne_zero 4 (by simpa using hk)
  simp only [isOnFermatQuartic, ComplexProjectiveSpace.lift_mk, ratio_mk, div_pow]
  rw [← add_div, ← add_div, div_eq_zero_iff]; exact ⟨Or.inl, fun h ↦ h.resolve_right hvk4⟩

private theorem perm_ratio_pow_four_eq {p : ComplexProjectiveSpace 2}
    (σ : Equiv.Perm (Fin 3)) (hk : p ∈ affineOpen (σ 2)) :
    isOnFermatQuartic p ↔ ratio (σ 2) (σ 0) p ^ 4 + ratio (σ 2) (σ 1) p ^ 4 + 1 = 0 := by
  rw [isOnFermatQuartic_iff_of_mem_affineOpen hk]
  have hsum := Equiv.sum_comp σ (fun m : Fin 3 ↦ ratio (σ 2) m p ^ 4)
  simp only [Fin.sum_univ_three, ratio_self_eq_one (σ 2) hk, one_pow] at hsum; rw [← hsum]

/-- On `affineOpen k`, the homogeneous ratio `X_j / X_k` is nonzero iff `p ∈ affineOpen j`. -/
theorem fermatRatio_ne_zero_iff {p : ComplexProjectiveSpace 2} {k j : Fin 3}
    (hk : p ∈ affineOpen k) : ratio k j p ≠ 0 ↔ p ∈ affineOpen j := by
  obtain ⟨v, rfl⟩ := mk_surjective 2 p
  have hvk : v.1 k ≠ 0 := by simpa using hk
  simp [hvk]

private theorem ratio_div_ratio {p : ComplexProjectiveSpace 2} {k l j : Fin 3}
    (hk : p ∈ affineOpen k) : ratio k j p / ratio k l p = ratio l j p := by
  obtain ⟨v, rfl⟩ := mk_surjective 2 p
  simp only [ratio_mk]; exact div_div_div_cancel_right₀ (by simpa using hk) _ _

/-- Every point of `FermatQuartic` has at least two nonzero homogeneous coordinates. -/
theorem exists_valid_perm (p : FermatQuartic) :
    ∃ σ : Equiv.Perm (Fin 3), p.1 ∈ affineOpen (σ 1) ∧ p.1 ∈ affineOpen (σ 2) := by
  obtain ⟨v, hv⟩ := mk_surjective 2 p.1
  have hsum : v.1 0 ^ 4 + v.1 1 ^ 4 + v.1 2 ^ 4 = 0 := by
    have hp := p.2; rw [← hv] at hp; simpa [isOnFermatQuartic] using hp
  have hvne : v.1 ≠ 0 := fun h0 ↦ by have := mem_sphere_zero_iff_norm.1 v.2; simp [h0] at this
  have hmem (i : Fin 3) : p.1 ∈ affineOpen i ↔ v.1 i ≠ 0 := by rw [← hv]; simp
  by_cases h0 : v.1 0 = 0
  · by_cases h1 : v.1 1 = 0
    · have h2 : v.1 2 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by simpa [h0, h1] using hsum)
      exact absurd (by ext i; fin_cases i <;> assumption) hvne
    · have h2 : v.1 2 ≠ 0 := fun h2 ↦
        h1 (eq_zero_of_pow_eq_zero (n := 4) (by simpa [h0, h2] using hsum))
      exact ⟨1, (hmem 1).2 h1, (hmem 2).2 h2⟩
  · by_cases h1 : v.1 1 = 0
    · have h2 : v.1 2 ≠ 0 := fun h2 ↦
        h0 (eq_zero_of_pow_eq_zero (n := 4) (by simpa [h1, h2] using hsum))
      have hsw : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      exact ⟨Equiv.swap 0 1, by simpa using (hmem 0).2 h0, by simpa [hsw] using (hmem 2).2 h2⟩
    · have hsw : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
      exact ⟨Equiv.swap 0 2, by simpa [hsw] using (hmem 1).2 h1, by simpa using (hmem 0).2 h0⟩

private def permVec (σ : Equiv.Perm (Fin 3)) (u v : ℂ) : Fin 3 → ℂ :=
  fun m ↦ match σ.symm m with | 0 => u | 1 => v | 2 => 1

private theorem permVec_apply_zero (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    permVec σ u v (σ 0) = u := by simp [permVec]

private theorem permVec_apply_one (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    permVec σ u v (σ 1) = v := by simp [permVec]

private theorem permVec_apply_two (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    permVec σ u v (σ 2) = 1 := by simp [permVec]

private theorem permVec_one (u v : ℂ) :
    permVec 1 u v 0 = u ∧ permVec 1 u v 1 = v ∧ permVec 1 u v 2 = 1 :=
  ⟨by simpa using permVec_apply_zero 1 u v, by simpa using permVec_apply_one 1 u v,
    by simpa using permVec_apply_two 1 u v⟩

private theorem permVec_swap02 (u v : ℂ) :
    permVec (Equiv.swap 0 2) u v 0 = 1 ∧ permVec (Equiv.swap 0 2) u v 1 = v ∧
      permVec (Equiv.swap 0 2) u v 2 = u :=
  ⟨by simpa using permVec_apply_two (Equiv.swap 0 2) u v,
    by simpa [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide] using
      permVec_apply_one (Equiv.swap 0 2) u v,
    by simpa using permVec_apply_zero (Equiv.swap 0 2) u v⟩

private noncomputable def permPoint (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    ComplexProjectiveSpace 2 :=
  affineParam (σ 2) (fun j : Fin 2 ↦ permVec σ u v ((σ 2).succAbove j))

private theorem continuous_permPoint (σ : Equiv.Perm (Fin 3)) :
    Continuous (fun x : ℂ × ℂ ↦ permPoint σ x.1 x.2) := by
  refine (continuous_affineParam (σ 2)).comp (continuous_pi fun j ↦ ?_)
  dsimp [permVec]
  match σ.symm ((σ 2).succAbove j) with
  | 0 => exact continuous_fst | 1 => exact continuous_snd | 2 => exact continuous_const

private theorem ratio_permPoint (σ : Equiv.Perm (Fin 3)) (l j : Fin 3) (u v : ℂ) :
    ratio l j (permPoint σ u v) = permVec σ u v j / permVec σ u v l := by
  have hins (m : Fin 3) : Fin.insertNth (α := fun _ ↦ ℂ) (σ 2) 1
      (fun i : Fin 2 ↦ permVec σ u v ((σ 2).succAbove i)) m = permVec σ u v m := by
    induction m using (σ 2).succAboveCases with
    | x => simp [permVec_apply_two] | p i => simp
  simp only [permPoint, ratio_affineParam, hins]

private theorem permPoint_mem_affineOpen_two (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    permPoint σ u v ∈ affineOpen (σ 2) := by
  simp [mem_affineOpen_iff, ratio_permPoint, permVec_apply_two]

private theorem isOnFermatQuartic_permPoint (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    isOnFermatQuartic (permPoint σ u v) ↔ u ^ 4 + v ^ 4 + 1 = 0 := by
  rw [perm_ratio_pow_four_eq σ (permPoint_mem_affineOpen_two σ u v), ratio_permPoint,
    ratio_permPoint, permVec_apply_zero, permVec_apply_one, permVec_apply_two, div_one, div_one]

private theorem permPoint_ratio (σ : Equiv.Perm (Fin 3)) {p : ComplexProjectiveSpace 2}
    (hk : p ∈ affineOpen (σ 2)) :
    permPoint σ (ratio (σ 2) (σ 0) p) (ratio (σ 2) (σ 1) p) = p := by
  unfold permPoint
  have hfun : (fun j : Fin 2 ↦ permVec σ (ratio (σ 2) (σ 0) p) (ratio (σ 2) (σ 1) p)
      ((σ 2).succAbove j)) = (fun j : Fin 2 ↦ ratio (σ 2) ((σ 2).succAbove j) p) := by
    funext j; dsimp only [permVec]; generalize hm : σ.symm ((σ 2).succAbove j) = m
    have hσm : σ m = (σ 2).succAbove j := by rw [← hm, Equiv.apply_symm_apply]
    fin_cases m <;> [exact congrArg (ratio (σ 2) · p) hσm; exact congrArg (ratio (σ 2) · p) hσm;
      exact absurd hσm.symm (Fin.succAbove_ne (σ 2) j)]
  rw [hfun]; exact affineParam_ratio (σ 2) hk

/-- The primitive eighth root of unity `ζ₀ = e^{iπ/4}`, satisfying `ζ₀⁴ = -1`. -/
@[expose] noncomputable def fermatRoot : ℂ := Complex.exp (Complex.I * Real.pi / 4)

/-- `ζ₀⁴ = -1`. -/
theorem fermatRoot_pow_four : fermatRoot ^ 4 = -1 := by
  rw [fermatRoot, ← Complex.exp_nat_mul,
    show (4 : ℕ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

/-- `ζ₀ ≠ 0`. -/
theorem fermatRoot_ne_zero : fermatRoot ≠ 0 := Complex.exp_ne_zero _

/-- The basepoint `[0 : ζ₀ : 1]` on `FermatQuartic`. -/
noncomputable def fermatBasePoint : FermatQuartic :=
  ⟨permPoint 1 0 fermatRoot, (isOnFermatQuartic_permPoint 1 0 fermatRoot).2 <| by
    simp [fermatRoot_pow_four]⟩

/-- The point at infinity `[1 : ζ₀ : 0]` on `FermatQuartic`. -/
noncomputable def fermatInftyPoint : FermatQuartic :=
  ⟨permPoint (Equiv.swap 0 2) 0 fermatRoot,
    (isOnFermatQuartic_permPoint (Equiv.swap 0 2) 0 fermatRoot).2 <| by
      simp [fermatRoot_pow_four]⟩

private theorem fermatBasePoint_ne_fermatInftyPoint : fermatBasePoint ≠ fermatInftyPoint := by
  intro h
  have hmem : fermatInftyPoint.1 ∈ affineOpen 2 :=
    h ▸ permPoint_mem_affineOpen_two 1 0 fermatRoot
  have hne : ratio 0 2 fermatInftyPoint.1 ≠ 0 :=
    (fermatRatio_ne_zero_iff (by simpa [fermatInftyPoint] using
      permPoint_mem_affineOpen_two (Equiv.swap 0 2) 0 fermatRoot)).2 hmem
  exact hne (by simp [fermatInftyPoint, ratio_permPoint, permVec_swap02])

end FermatQuarticDef

/-! ### 2. Holomorphic atlas and complex manifold structure -/

section ManifoldStructure

private noncomputable def branchRatio (v₀ u : ℂ) : ℂ := -(1 + u ^ 4) / v₀ ^ 4
private noncomputable def branchFactor (v₀ u : ℂ) : ℂ :=
  Complex.exp (Complex.log (branchRatio v₀ u) / 4)
private noncomputable def branchVal (v₀ u : ℂ) : ℂ := v₀ * branchFactor v₀ u

private theorem mem_slitPlane_of_norm_sub_one_lt_one {z : ℂ} (hz : ‖z - 1‖ < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre : (1 - z).re ≤ ‖z - 1‖ := (Complex.re_le_norm (1 - z)).trans_eq (norm_sub_rev 1 z)
  simp only [Complex.sub_re, Complex.one_re] at hre; linarith

private theorem branchVal_pow_four {v₀ u : ℂ} (hv₀ : v₀ ≠ 0)
    (hz : ‖branchRatio v₀ u - 1‖ < 1) : u ^ 4 + branchVal v₀ u ^ 4 + 1 = 0 := by
  have hne := Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one hz)
  have hbf : branchFactor v₀ u ^ 4 = branchRatio v₀ u := by
    rw [branchFactor, ← Complex.exp_nat_mul, show (4 : ℕ) * (Complex.log (branchRatio v₀ u) / 4) =
      Complex.log (branchRatio v₀ u) by push_cast; ring, Complex.exp_log hne]
  rw [branchVal, mul_pow, hbf, branchRatio, mul_div_cancel₀ _ (pow_ne_zero 4 hv₀)]; ring

private theorem branchVal_ne_zero {v₀ : ℂ} (hv₀ : v₀ ≠ 0) (u : ℂ) : branchVal v₀ u ≠ 0 :=
  mul_ne_zero hv₀ (Complex.exp_ne_zero _)

private theorem pow_four_inj_of_norm_sub_one_lt_half {z₁ z₂ : ℂ}
    (h1 : ‖z₁ - 1‖ < 1 / 2) (h2 : ‖z₂ - 1‖ < 1 / 2) (heq : z₁ ^ 4 = z₂ ^ 4) : z₁ = z₂ := by
  have hfac : (z₁ - z₂) * (z₁ + z₂) * (z₁ - Complex.I * z₂) * (z₁ + Complex.I * z₂) = 0 := by
    have := Complex.I_sq; linear_combination heq - (z₁ ^ 2 - z₂ ^ 2) * z₂ ^ 2 * this
  have hne (s : ℂ) (hs : s = -1 ∨ s = Complex.I ∨ s = -Complex.I) : z₁ - s * z₂ ≠ 0 := fun h ↦ by
    have hns : ‖s‖ = 1 := by rcases hs with rfl | rfl | rfl <;> simp
    have hnorm : ‖(1 - s : ℂ)‖ < 1 := by
      rw [show (1 - s : ℂ) = (1 - z₁) + s * (z₂ - 1) by linear_combination h]
      calc ‖(1 - z₁) + s * (z₂ - 1)‖ ≤ ‖1 - z₁‖ + ‖s * (z₂ - 1)‖ := norm_add_le _ _
        _ = ‖z₁ - 1‖ + ‖z₂ - 1‖ := by rw [norm_sub_rev 1 z₁, norm_mul, hns, one_mul]
        _ < 1 := by linarith
    have hsq : 2 ≤ ‖(1 - s : ℂ)‖ ^ 2 := by
      rcases hs with rfl | rfl | rfl <;> rw [Complex.sq_norm, Complex.normSq_apply] <;> norm_num
    nlinarith [norm_nonneg (1 - s : ℂ)]
  rcases mul_eq_zero.1 hfac with h123 | h4
  · rcases mul_eq_zero.1 h123 with h12 | h3
    · rcases mul_eq_zero.1 h12 with h1' | h2'
      · exact sub_eq_zero.1 h1'
      · exact absurd (by linear_combination h2') (hne (-1) (Or.inl rfl))
    · exact absurd h3 (hne Complex.I (Or.inr (Or.inl rfl)))
  · exact absurd (by linear_combination h4) (hne (-Complex.I) (Or.inr (Or.inr rfl)))

private theorem differentiableAt_branchFactor {v₀ u : ℂ} (hz : ‖branchRatio v₀ u - 1‖ < 1) :
    DifferentiableAt ℂ (branchFactor v₀) u :=
  (((Complex.differentiableAt_log (mem_slitPlane_of_norm_sub_one_lt_one hz)).comp u
    (((differentiableAt_const _).add (differentiableAt_id.pow 4)).neg.div_const _)).div_const
    4).cexp

private theorem differentiableAt_branchVal {v₀ u : ℂ} (hz : ‖branchRatio v₀ u - 1‖ < 1) :
    DifferentiableAt ℂ (branchVal v₀) u := (differentiableAt_branchFactor hz).const_mul v₀

private theorem differentiableAt_permVec (σ : Equiv.Perm (Fin 3)) {v₀ u : ℂ}
    (hz : ‖branchRatio v₀ u - 1‖ < 1) (m : Fin 3) :
    DifferentiableAt ℂ (fun t ↦ permVec σ t (branchVal v₀ t) m) u := by
  dsimp only [permVec]
  match σ.symm m with
  | 0 => exact differentiableAt_id
  | 1 => exact differentiableAt_branchVal hz
  | 2 => exact differentiableAt_const 1

private theorem hasDerivAt_branchVal {v₀ u : ℂ} (hv₀ : v₀ ≠ 0)
    (hz : ‖branchRatio v₀ u - 1‖ < 1) :
    HasDerivAt (branchVal v₀) (-(u ^ 3) / branchVal v₀ u ^ 3) u := by
  have hdiff := differentiableAt_branchVal hz
  have hopen : IsOpen { t : ℂ | ‖branchRatio v₀ t - 1‖ < 1 } :=
    isOpen_lt (by unfold branchRatio; fun_prop) continuous_const
  have hev : (fun t ↦ branchVal v₀ t ^ 4) =ᶠ[𝓝 u] (fun t ↦ -(1 + t ^ 4)) := by
    filter_upwards [hopen.mem_nhds hz] with t ht; linear_combination branchVal_pow_four hv₀ ht
  have hlhs : HasDerivAt (fun t ↦ branchVal v₀ t ^ 4)
      (4 * branchVal v₀ u ^ 3 * deriv (branchVal v₀) u) u := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hdiff.hasDerivAt.fun_pow 4)
  have hrhs : HasDerivAt (fun t ↦ -(1 + t ^ 4)) (-(4 * u ^ 3)) u := by
    simpa using ((hasDerivAt_const u (1 : ℂ)).fun_add (hasDerivAt_pow 4 u)).fun_neg
  have huniq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  have hval : deriv (branchVal v₀) u = -(u ^ 3) / branchVal v₀ u ^ 3 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
      (pow_ne_zero 3 (branchVal_ne_zero hv₀ u)))
      (by rw [huniq]; field_simp [branchVal_ne_zero hv₀ u])
  rw [← hval]; exact hdiff.hasDerivAt

private def fermatChartTarget (v₀ : ℂ) : Set ℂ :=
  { u : ℂ | ‖branchRatio v₀ u - 1‖ < 1 ∧ ‖branchFactor v₀ u - 1‖ < 1 / 2 }

private theorem isOpen_fermatChartTarget (v₀ : ℂ) : IsOpen (fermatChartTarget v₀) :=
  ContinuousOn.isOpen_inter_preimage
    (f := branchFactor v₀) (s := { u : ℂ | ‖branchRatio v₀ u - 1‖ < 1 })
    (fun _ hu ↦ (differentiableAt_branchFactor hu).continuousAt.continuousWithinAt)
    (isOpen_lt (by unfold branchRatio; fun_prop) continuous_const)
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

private def fermatChartSource (σ : Equiv.Perm (Fin 3)) (v₀ : ℂ) : Set FermatQuartic :=
  { p : FermatQuartic | p.1 ∈ affineOpen (σ 2) ∧
    ratio (σ 2) (σ 0) p.1 ∈ fermatChartTarget v₀ ∧ ‖ratio (σ 2) (σ 1) p.1 / v₀ - 1‖ < 1 / 2 }

private theorem isOpen_fermatChartSource (σ : Equiv.Perm (Fin 3)) (v₀ : ℂ) :
    IsOpen (fermatChartSource σ v₀) := by
  have hA : IsOpen { p : FermatQuartic | p.1 ∈ affineOpen (σ 2) } :=
    (isOpen_affineOpen (σ 2)).preimage continuous_subtype_val
  have hc (k : Fin 3) : ContinuousOn (fun p : FermatQuartic ↦ ratio (σ 2) k p.1)
      { p : FermatQuartic | p.1 ∈ affineOpen (σ 2) } :=
    (continuousOn_ratio (σ 2) k).comp continuous_subtype_val.continuousOn (fun _ hp ↦ hp)
  convert ((hc (σ 0)).isOpen_inter_preimage hA (isOpen_fermatChartTarget v₀)).inter
    ((((hc (σ 1)).div_const v₀).sub (continuousOn_const (c := (1 : ℂ)))).norm.isOpen_inter_preimage
      hA (isOpen_Iio (a := (1 / 2 : ℝ)))) using 1
  ext p; simp [fermatChartSource, and_left_comm, and_assoc]

private noncomputable def fermatChartInv (σ : Equiv.Perm (Fin 3)) (v₀ u : ℂ) : FermatQuartic :=
  if h : u ^ 4 + branchVal v₀ u ^ 4 + 1 = 0 then
    ⟨permPoint σ u (branchVal v₀ u), (isOnFermatQuartic_permPoint σ u _).2 h⟩
  else fermatBasePoint

private theorem fermatChartInv_val {σ : Equiv.Perm (Fin 3)} {v₀ u : ℂ} (hv₀ : v₀ ≠ 0)
    (hu : ‖branchRatio v₀ u - 1‖ < 1) :
    (fermatChartInv σ v₀ u).1 = permPoint σ u (branchVal v₀ u) := by
  simp [fermatChartInv, branchVal_pow_four hv₀ hu]

/-- Local holomorphic chart on `FermatQuartic` with coordinate `X_{σ 0} / X_{σ 2}` near a point
with `X_{σ 1} / X_{σ 2} ≈ v₀ ≠ 0`. -/
noncomputable def fermatChart (σ : Equiv.Perm (Fin 3)) (v₀ : ℂ) (hv₀ : v₀ ≠ 0) :
    OpenPartialHomeomorph FermatQuartic ℂ where
  toFun p := ratio (σ 2) (σ 0) p.1
  invFun := fermatChartInv σ v₀
  source := fermatChartSource σ v₀
  target := fermatChartTarget v₀
  map_source' _ hp := hp.2.1
  map_target' u hu := by
    have hval := fermatChartInv_val (σ := σ) hv₀ hu.1
    refine ⟨hval.symm ▸ permPoint_mem_affineOpen_two σ u _, ?_, ?_⟩
    · rw [hval, ratio_permPoint, permVec_apply_zero, permVec_apply_two, div_one]; exact hu
    · rw [hval, ratio_permPoint, permVec_apply_one, permVec_apply_two, div_one, branchVal,
        mul_div_cancel_left₀ _ hv₀]; exact hu.2
  left_inv' p hp := by
    obtain ⟨hk, hu, hv⟩ := hp
    apply Subtype.ext; rw [fermatChartInv_val (σ := σ) hv₀ hu.1]
    have hbeq := branchVal_pow_four hv₀ hu.1
    have hpow : (ratio (σ 2) (σ 1) p.1 / v₀) ^ 4 =
        branchFactor v₀ (ratio (σ 2) (σ 0) p.1) ^ 4 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 4 hv₀)]
      rw [branchVal, mul_pow] at hbeq
      linear_combination (perm_ratio_pow_four_eq σ hk).1 p.2 - hbeq
    have hveq : branchVal v₀ (ratio (σ 2) (σ 0) p.1) = ratio (σ 2) (σ 1) p.1 := by
      rw [branchVal, ← pow_four_inj_of_norm_sub_one_lt_half hv hu.2 hpow, mul_div_cancel₀ _ hv₀]
    rw [hveq]; exact permPoint_ratio σ hk
  right_inv' u hu := by
    rw [fermatChartInv_val (σ := σ) hv₀ hu.1, ratio_permPoint, permVec_apply_zero,
      permVec_apply_two, div_one]
  open_source := isOpen_fermatChartSource σ v₀
  open_target := isOpen_fermatChartTarget v₀
  continuousOn_toFun :=
    (continuousOn_ratio (σ 2) (σ 0)).comp continuous_subtype_val.continuousOn (fun _ hp ↦ hp.1)
  continuousOn_invFun := by
    have hbv : ContinuousOn (branchVal v₀) (fermatChartTarget v₀) := fun u hu ↦
      (differentiableAt_branchVal hu.1).continuousAt.continuousWithinAt
    have hc' : ContinuousOn (fun u : ℂ ↦ (fermatChartInv σ v₀ u).1) (fermatChartTarget v₀) :=
      ((continuous_permPoint σ).comp_continuousOn (continuousOn_id.prodMk hbv)).congr
        fun u hu ↦ fermatChartInv_val hv₀ hu.1
    exact continuousOn_iff_continuous_domRestrict.2
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hc') _)

/-- Any point `p` with `p ∈ affineOpen (σ 1) ∩ affineOpen (σ 2)` lies in its centered chart. -/
theorem mem_fermatChart_source_self (σ : Equiv.Perm (Fin 3)) (p : FermatQuartic)
    (h1 : p.1 ∈ affineOpen (σ 1)) (h2 : p.1 ∈ affineOpen (σ 2)) :
    p ∈ (fermatChart σ (ratio (σ 2) (σ 1) p.1) ((fermatRatio_ne_zero_iff h2).2 h1)).source := by
  have hv₀ : ratio (σ 2) (σ 1) p.1 ≠ 0 := (fermatRatio_ne_zero_iff h2).2 h1
  have hrat : branchRatio (ratio (σ 2) (σ 1) p.1) (ratio (σ 2) (σ 0) p.1) = 1 := by
    rw [branchRatio, div_eq_one_iff_eq (pow_ne_zero 4 hv₀)]
    linear_combination -((perm_ratio_pow_four_eq σ h2).1 p.2)
  exact ⟨h2, ⟨by simp [hrat], by simp [branchFactor, hrat]⟩, by simp [div_self hv₀]⟩

/-- `FermatQuartic` is a charted space modelled on `ℂ`. -/
noncomputable instance instChartedSpaceFermatQuartic : ChartedSpace ℂ FermatQuartic where
  atlas := { e | ∃ (σ : Equiv.Perm (Fin 3)) (v₀ : ℂ) (hv₀ : v₀ ≠ 0), e = fermatChart σ v₀ hv₀ }
  chartAt p :=
    let σ := Classical.choose (exists_valid_perm p)
    let hσ := Classical.choose_spec (exists_valid_perm p)
    fermatChart σ (ratio (σ 2) (σ 1) p.1) ((fermatRatio_ne_zero_iff hσ.2).2 hσ.1)
  mem_chart_source p := mem_fermatChart_source_self _ p
    (Classical.choose_spec (exists_valid_perm p)).1 (Classical.choose_spec (exists_valid_perm p)).2
  chart_mem_atlas _ := ⟨_, _, _, rfl⟩

private theorem differentiableOn_fermatChart_trans (σ₁ σ₂ : Equiv.Perm (Fin 3))
    {v₁ v₂ : ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    DifferentiableOn ℂ ((fermatChart σ₁ v₁ hv₁).symm.trans (fermatChart σ₂ v₂ hv₂))
      ((fermatChart σ₁ v₁ hv₁).symm.trans (fermatChart σ₂ v₂ hv₂)).source := fun u hu ↦ by
  have hopen := ((fermatChart σ₁ v₁ hv₁).symm.trans (fermatChart σ₂ v₂ hv₂)).open_source
  have hev : (fun t ↦ (fermatChart σ₂ v₂ hv₂) ((fermatChart σ₁ v₁ hv₁).symm t)) =ᶠ[𝓝 u]
      (fun t ↦ permVec σ₁ t (branchVal v₁ t) (σ₂ 0) / permVec σ₁ t (branchVal v₁ t) (σ₂ 2)) := by
    filter_upwards [hopen.mem_nhds hu] with t ht
    change ratio (σ₂ 2) (σ₂ 0) (fermatChartInv σ₁ v₁ t).1 = _
    rw [fermatChartInv_val hv₁ ht.1.1, ratio_permPoint]
  have hden : permVec σ₁ u (branchVal v₁ u) (σ₂ 2) ≠ 0 := by
    have hmem : permPoint σ₁ u (branchVal v₁ u) ∈ affineOpen (σ₂ 2) := by
      rw [← fermatChartInv_val hv₁ hu.1.1]; exact hu.2.1
    simpa [mem_affineOpen_iff, ratio_permPoint] using hmem
  exact (((differentiableAt_permVec σ₁ hu.1.1 (σ₂ 0)).div
    (differentiableAt_permVec σ₁ hu.1.1 (σ₂ 2)) hden).congr_of_eventuallyEq
    hev).differentiableWithinAt

/-- `FermatQuartic` is a `1`-dimensional complex manifold (`IsManifold 𝓘(ℂ) 1`). -/
instance instIsManifoldFermatQuartic : IsManifold 𝓘(ℂ) 1 FermatQuartic := by
  have : HasGroupoid FermatQuartic (contDiffGroupoid 1 𝓘(ℂ)) := ⟨fun {e₁ e₂} he₁ he₂ ↦ by
    rcases he₁ with ⟨σ₁, v₁, hv₁, rfl⟩; rcases he₂ with ⟨σ₂, v₂, hv₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, inter_univ, comp_id, id_comp]
    exact ⟨(differentiableOn_fermatChart_trans σ₁ σ₂ hv₁ hv₂).contDiffOn
        ((fermatChart σ₁ v₁ hv₁).symm.trans (fermatChart σ₂ v₂ hv₂)).open_source,
      (differentiableOn_fermatChart_trans σ₂ σ₁ hv₂ hv₁).contDiffOn
        ((fermatChart σ₂ v₂ hv₂).symm.trans (fermatChart σ₁ v₁ hv₁)).open_source⟩⟩
  exact ⟨⟩

private theorem fermatChart_mem_maximalAtlas (σ : Equiv.Perm (Fin 3)) (v₀ : ℂ) (hv₀ : v₀ ≠ 0) :
    fermatChart σ v₀ hv₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 FermatQuartic :=
  IsManifold.subset_maximalAtlas (show fermatChart σ v₀ hv₀ ∈ atlas ℂ FermatQuartic from
    ⟨σ, v₀, hv₀, rfl⟩)

end ManifoldStructure

/-! ### 3. Path-connectedness of `FermatQuartic` -/

section Connected

private noncomputable def fermatPt (σ : Equiv.Perm (Fin 3)) (u v : ℂ)
    (h : u ^ 4 + v ^ 4 + 1 = 0) : FermatQuartic :=
  ⟨permPoint σ u v, (isOnFermatQuartic_permPoint σ u v).2 h⟩

private lemma joined_slit_lift (σ : Equiv.Perm (Fin 3)) (u : ℝ → ℂ) (v₀ : ℂ)
    (hu : ContinuousOn u (Icc 0 1))
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 + u t ^ 4 ∈ Complex.slitPlane)
    (u₀ u₁ v₁ : ℂ) (hu0 : u 0 = u₀) (hu1 : u 1 = u₁) (h0 : u₀ ^ 4 + v₀ ^ 4 + 1 = 0)
    (hv1 : v₁ = v₀ * Complex.exp ((Complex.log (1 + u₁ ^ 4) - Complex.log (1 + u₀ ^ 4)) / 4)) :
    ∃ h1 : u₁ ^ 4 + v₁ ^ 4 + 1 = 0, Joined (fermatPt σ u₀ v₀ h0) (fermatPt σ u₁ v₁ h1) := by
  let f : ℝ → ℂ := fun t ↦ 1 + u t ^ 4
  let v : ℝ → ℂ := fun t ↦ v₀ * Complex.exp ((Complex.log (f t) - Complex.log (f 0)) / 4)
  have hf_cont : ContinuousOn f (Icc 0 1) := continuousOn_const.add (hu.pow 4)
  have hv_cont : ContinuousOn v (Icc 0 1) := by
    have hlog : ContinuousOn (fun t ↦ Complex.log (f t)) (Icc 0 1) := fun t ht ↦
      ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := f)
        (Complex.differentiableAt_log (hslit t ht)).continuousAt (hf_cont t ht)
    exact continuousOn_const.mul (((hlog.sub continuousOn_const).div_const 4).cexp)
  have hf0_ne : f 0 ≠ 0 := Complex.slitPlane_ne_zero (hslit 0 ⟨le_rfl, zero_le_one⟩)
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, u t ^ 4 + v t ^ 4 + 1 = 0 := fun t ht ↦ by
    have hft_ne : f t ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have hv4 : v t ^ 4 = v₀ ^ 4 * (f t / f 0) := by
      dsimp only [v]
      rw [mul_pow, ← Complex.exp_nat_mul,
        show (4 : ℕ) * ((Complex.log (f t) - Complex.log (f 0)) / 4) =
          Complex.log (f t) - Complex.log (f 0) by push_cast; ring,
        Complex.exp_sub, Complex.exp_log hft_ne, Complex.exp_log hf0_ne]
    have hf0_eq : f 0 = -(v₀ ^ 4) := by dsimp only [f]; rw [hu0]; linear_combination h0
    have hv0_ne : v₀ ≠ 0 := fun h ↦ hf0_ne (by simp [hf0_eq, h])
    rw [hv4, hf0_eq, show v₀ ^ 4 * (f t / -(v₀ ^ 4)) = -f t by field_simp [hv0_ne]]
    dsimp only [f]; ring
  let γ : ℝ → FermatQuartic := fun t ↦
    if h : u t ^ 4 + v t ^ 4 + 1 = 0 then fermatPt σ (u t) (v t) h else fermatBasePoint
  have hγ_val : ContinuousOn (fun t ↦ (γ t).1) (Icc 0 1) :=
    ((continuous_permPoint σ).comp_continuousOn (hu.prodMk hv_cont)).congr fun t ht ↦ by
      simp [γ, heq t ht, fermatPt]
  have hγ : ContinuousOn γ (Icc 0 1) := continuousOn_iff_continuous_domRestrict.2
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hγ_val) _)
  have hj : Joined (γ 0) (γ 1) :=
    ⟨⟨⟨fun t ↦ γ t, hγ.comp_continuous continuous_subtype_val fun t ↦ ⟨t.2.1, t.2.2⟩⟩, rfl, rfl⟩⟩
  have hv0' : v 0 = v₀ := by simp [v]
  have hv1' : v 1 = v₁ := by simp [v, f, hu0, hu1, hv1]
  have h1 : u₁ ^ 4 + v₁ ^ 4 + 1 = 0 := by rw [← hu1, ← hv1']; exact heq 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨h1, ?_⟩
  have hg0 : γ 0 = fermatPt σ u₀ v₀ h0 := Subtype.ext <| by
    dsimp only [γ]; rw [dite_eq_left (heq 0 ⟨le_rfl, zero_le_one⟩)]; simp [fermatPt, hu0, hv0']
  have hg1 : γ 1 = fermatPt σ u₁ v₁ h1 := Subtype.ext <| by
    dsimp only [γ]; rw [dite_eq_left (heq 1 ⟨zero_le_one, le_rfl⟩)]; simp [fermatPt, hu1, hv1']
  rwa [← hg0, ← hg1]

private lemma permPoint_one_eq_swap02 {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    permPoint 1 a b = permPoint (Equiv.swap 0 2) a⁻¹ (a⁻¹ * b) := by
  have hm0 : permPoint 1 a b ∈ affineOpen 0 := (fermatRatio_ne_zero_iff
    (permPoint_mem_affineOpen_two 1 a b)).1 (by simp [ratio_permPoint, permVec_one, ha])
  have hr := permPoint_ratio (Equiv.swap 0 2) (p := permPoint 1 a b) (by simpa using hm0)
  have hsw1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  rw [← hr]; simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, hsw1, ratio_permPoint,
    permVec_one]; congr 1 <;> [exact (inv_eq_one_div a).symm; field_simp [ha]]

private lemma joined_zero_to_infty {c ζ : ℂ} (hc : c ^ 4 = 1) (hζ : (0 : ℂ) ^ 4 + ζ ^ 4 + 1 = 0) :
    ∃ h', Joined (fermatPt 1 0 ζ hζ) (fermatPt (Equiv.swap 0 2) 0 (c⁻¹ * ζ) h') := by
  have hcne : c ≠ 0 := fun h ↦ by simp [h] at hc
  let r : ℂ := Complex.exp (Complex.log 2 / 4)
  have hslit (w : ℂ) (hw : w ^ 4 = 1) (s : ℝ) : 1 + ((s : ℂ) * w) ^ 4 ∈ Complex.slitPlane := by
    rw [mul_pow, hw, mul_one, ← Complex.ofReal_pow, Complex.mem_slitPlane_iff]; left
    rw [Complex.add_re, Complex.one_re, Complex.ofReal_re]; positivity
  obtain ⟨h1, hj1⟩ := joined_slit_lift 1 (fun t : ℝ ↦ (t : ℂ) * c) ζ (by fun_prop)
    (fun t _ ↦ hslit c hc t) 0 c (ζ * r) (by simp) (by simp) hζ (by
      rw [hc, zero_pow (by decide : 4 ≠ 0), add_zero, Complex.log_one, sub_zero,
        one_add_one_eq_two])
  have hmid_eq : permPoint 1 c (ζ * r) = permPoint (Equiv.swap 0 2) c⁻¹ (c⁻¹ * (ζ * r)) :=
    permPoint_one_eq_swap02 hcne (ζ * r)
  have h1' : (c⁻¹) ^ 4 + (c⁻¹ * (ζ * r)) ^ 4 + 1 = 0 :=
    (isOnFermatQuartic_permPoint (Equiv.swap 0 2) _ _).1 (hmid_eq ▸ (fermatPt 1 c (ζ * r) h1).2)
  have hcinv4 : (c⁻¹) ^ 4 = 1 := by rw [inv_pow, hc, inv_one]
  obtain ⟨h2, hj2⟩ := joined_slit_lift (Equiv.swap 0 2) (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * c⁻¹)
    (c⁻¹ * (ζ * r)) (by fun_prop) (fun t _ ↦ hslit c⁻¹ hcinv4 (1 - t)) c⁻¹ 0 (c⁻¹ * ζ)
    (by simp) (by simp) h1' (by
      rw [hcinv4, zero_pow (by decide : 4 ≠ 0), add_zero, Complex.log_one, one_add_one_eq_two,
        zero_sub, neg_div, mul_assoc, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one])
  exact ⟨h2, hj1.trans ((show fermatPt 1 c (ζ * r) h1 =
    fermatPt (Equiv.swap 0 2) c⁻¹ (c⁻¹ * (ζ * r)) h1' from Subtype.ext hmid_eq) ▸ hj2)⟩

private lemma joined_zero_and_infty {ζ : ℂ} (hζ : (0 : ℂ) ^ 4 + ζ ^ 4 + 1 = 0) :
    Joined (fermatPt 1 0 ζ hζ) fermatBasePoint ∧
      Joined (fermatPt (Equiv.swap 0 2) 0 ζ hζ) fermatBasePoint := by
  have hζ4 : ζ ^ 4 = -1 := by
    rw [zero_pow (by decide : 4 ≠ 0), zero_add] at hζ; linear_combination hζ
  have hζne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ4
  have hc4 : (ζ / fermatRoot) ^ 4 = 1 := by
    rw [div_pow, hζ4, fermatRoot_pow_four, div_self (by norm_num)]
  obtain ⟨_, hj_z⟩ := joined_zero_to_infty hc4 hζ
  have hbase_eq : (0 : ℂ) ^ 4 + fermatRoot ^ 4 + 1 = 0 := by simp [fermatRoot_pow_four]
  obtain ⟨_, hj_b⟩ := joined_zero_to_infty (c := 1) (by norm_num) hbase_eq
  obtain ⟨_, hj_i⟩ := joined_zero_to_infty (c := 1) (by norm_num) hζ
  have h_z_inf : Joined (fermatPt 1 0 ζ hζ) fermatInftyPoint := by
    convert hj_z using 1; apply Subtype.ext; dsimp [fermatPt, fermatInftyPoint]
    rw [show (ζ / fermatRoot)⁻¹ * ζ = fermatRoot by field_simp [hζne, fermatRoot_ne_zero]]
  have h_b_inf : Joined fermatBasePoint fermatInftyPoint := by
    convert hj_b using 1
    · exact Subtype.ext rfl
    · apply Subtype.ext; simp [fermatPt, fermatInftyPoint]
  have h_z_b : Joined (fermatPt 1 0 ζ hζ) fermatBasePoint := h_z_inf.trans h_b_inf.symm
  have h_z_i : Joined (fermatPt 1 0 ζ hζ) (fermatPt (Equiv.swap 0 2) 0 ζ hζ) := by
    convert hj_i using 1; apply Subtype.ext; simp [fermatPt]
  exact ⟨h_z_b, h_z_i.symm.trans h_z_b⟩

private lemma joined_ray {σ : Equiv.Perm (Fin 3)} {u v : ℂ} (huv : u ^ 4 + v ^ 4 + 1 = 0)
    (hgood : ¬ ((u ^ 4).im = 0 ∧ (u ^ 4).re ≤ -1)) :
    ∃ v₁ h1, Joined (fermatPt σ u v huv) (fermatPt σ 0 v₁ h1) := by
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 + (((1 - t : ℝ) : ℂ) * u) ^ 4 ∈ Complex.slitPlane :=
    fun t ht ↦ by
      rw [Complex.mem_slitPlane_iff]
      by_cases ht1 : t = 1
      · left; simp [ht1]
      · have hpos : 0 < (1 - t) ^ 4 := pow_pos (sub_pos.2 (lt_of_le_of_ne ht.2 ht1)) 4
        have hle1 : (1 - t) ^ 4 ≤ 1 := pow_le_one₀ (sub_nonneg.2 ht.2) (by linarith [ht.1])
        by_cases him : (u ^ 4).im = 0
        · left
          have hgt : -1 < (u ^ 4).re := not_le.1 fun hle ↦ hgood ⟨him, hle⟩
          rw [Complex.add_re, Complex.one_re, mul_pow, ← Complex.ofReal_pow, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
        · right
          rw [Complex.add_im, Complex.one_im, zero_add, mul_pow, ← Complex.ofReal_pow,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_ne_zero hpos.ne' him
  obtain ⟨h1, hj⟩ := joined_slit_lift σ (fun t ↦ ((1 - t : ℝ) : ℂ) * u) v (by fun_prop) hslit
    u 0 _ (by simp) (by simp) huv rfl
  exact ⟨_, h1, hj⟩

private lemma permPoint_swap01 (u v : ℂ) : permPoint (Equiv.swap 0 1) u v = permPoint 1 v u := by
  have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hm2 : permPoint (Equiv.swap 0 1) u v ∈ affineOpen 2 := by
    simpa [h2] using permPoint_mem_affineOpen_two (Equiv.swap 0 1) u v
  rw [← permPoint_ratio 1 hm2]; simp [ratio_permPoint, permVec, h2]

private lemma joined_y_zero {ζ : ℂ} (hζ : (0 : ℂ) ^ 4 + ζ ^ 4 + 1 = 0) :
    Joined (fermatPt (Equiv.swap 0 1) 0 ζ hζ) fermatBasePoint := by
  let r : ℂ := Complex.exp (Complex.log 2 / 4)
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 + (t : ℂ) ^ 4 ∈ Complex.slitPlane := fun t _ ↦ by
    rw [Complex.mem_slitPlane_iff]; left
    rw [Complex.add_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  obtain ⟨h1, hj1⟩ := joined_slit_lift (Equiv.swap 0 1) (fun t : ℝ ↦ (t : ℂ)) ζ (by fun_prop)
    hslit 0 1 (ζ * r) (by simp) (by simp) hζ (by
      rw [one_pow, zero_pow (by decide : 4 ≠ 0), add_zero, Complex.log_one, sub_zero,
        one_add_one_eq_two])
  have hzr4 : (ζ * r) ^ 4 = -2 := by
    have : ζ ^ 4 = -1 := by rw [zero_pow (by decide : 4 ≠ 0), zero_add] at hζ; linear_combination hζ
    rw [mul_pow, this, show r ^ 4 = 2 by
      rw [← Complex.exp_nat_mul, show (4 : ℕ) * (Complex.log 2 / 4) = Complex.log 2 by
        push_cast; ring, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]]; ring
  have hzrne : ζ * r ≠ 0 := fun h ↦ by simp [h] at hzr4
  have hmid : permPoint (Equiv.swap 0 1) 1 (ζ * r) =
      permPoint (Equiv.swap 0 2) (ζ * r)⁻¹ (ζ * r)⁻¹ := by
    rw [permPoint_swap01, permPoint_one_eq_swap02 hzrne 1, mul_one]
  have h1' : ((ζ * r)⁻¹) ^ 4 + ((ζ * r)⁻¹) ^ 4 + 1 = 0 := by rw [inv_pow, hzr4]; norm_num
  have hgood : ¬ ((((ζ * r)⁻¹) ^ 4).im = 0 ∧ (((ζ * r)⁻¹) ^ 4).re ≤ -1) := fun h ↦ by
    have hre : (((ζ * r)⁻¹) ^ 4).re = -(1 / 2 : ℝ) := by rw [inv_pow, hzr4]; norm_num
    linarith [h.2]
  obtain ⟨v₁, hv1, hj2⟩ := joined_ray (σ := Equiv.swap 0 2) h1' hgood
  exact (hj1.trans ((show fermatPt (Equiv.swap 0 1) 1 (ζ * r) h1 =
    fermatPt (Equiv.swap 0 2) (ζ * r)⁻¹ (ζ * r)⁻¹ h1' from Subtype.ext hmid) ▸ hj2)).trans
    (joined_zero_and_infty hv1).2

/-- `FermatQuartic` is path-connected. -/
instance instPathConnectedSpaceFermatQuartic : PathConnectedSpace FermatQuartic := by
  refine pathConnectedSpace_iff_univ.2 ⟨fermatBasePoint, mem_univ _, fun p _ ↦ joinedIn_univ.2 ?_⟩
  apply Joined.symm
  by_cases h2 : p.1 ∈ affineOpen 2
  · have hfeq : ratio 2 0 p.1 ^ 4 + ratio 2 1 p.1 ^ 4 + 1 = 0 := (perm_ratio_pow_four_eq 1 h2).1 p.2
    rw [show p = fermatPt 1 (ratio 2 0 p.1) (ratio 2 1 p.1) hfeq from
      Subtype.ext (permPoint_ratio 1 h2).symm]
    by_cases hbad : (ratio 2 0 p.1 ^ 4).im = 0 ∧ (ratio 2 0 p.1 ^ 4).re ≤ -1
    · have hsw : ratio 2 1 p.1 ^ 4 + ratio 2 0 p.1 ^ 4 + 1 = 0 := by linear_combination hfeq
      have hgood : ¬ ((ratio 2 1 p.1 ^ 4).im = 0 ∧ (ratio 2 1 p.1 ^ 4).re ≤ -1) := fun h ↦ by
        have hre : (ratio 2 1 p.1 ^ 4).re = -1 - (ratio 2 0 p.1 ^ 4).re := by
          have : ratio 2 1 p.1 ^ 4 = -1 - ratio 2 0 p.1 ^ 4 := by linear_combination hfeq
          rw [this, Complex.sub_re, Complex.neg_re, Complex.one_re]
        linarith [hbad.2, h.2]
      obtain ⟨u₁, hu1, hj⟩ := joined_ray (σ := Equiv.swap 0 1) hsw hgood
      exact ((show fermatPt 1 (ratio 2 0 p.1) (ratio 2 1 p.1) hfeq =
        fermatPt (Equiv.swap 0 1) (ratio 2 1 p.1) (ratio 2 0 p.1) hsw from
        Subtype.ext (permPoint_swap01 _ _).symm) ▸ hj).trans (joined_y_zero hu1)
    · obtain ⟨v₁, hv1, hj⟩ := joined_ray (σ := 1) hfeq hbad
      exact hj.trans (joined_zero_and_infty hv1).1
  · obtain ⟨σ, hσ1, hσ2⟩ := exists_valid_perm p
    have h0 : p.1 ∈ affineOpen 0 := by
      by_contra h0
      have h11 : σ 1 = 1 := by generalize σ 1 = a at hσ1; fin_cases a <;> simp_all
      have h22 : σ 2 = 1 := by generalize σ 2 = b at hσ2; fin_cases b <;> simp_all
      exact (by decide : (1 : Fin 3) ≠ 2) (σ.injective (h11.trans h22.symm))
    have hrat0 : ratio 0 2 p.1 = 0 := by
      by_contra hne; exact h2 ((fermatRatio_ne_zero_iff h0).1 hne)
    have hsw1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hsw : (0 : ℂ) ^ 4 + ratio 0 1 p.1 ^ 4 + 1 = 0 := by
      have hfeq := (perm_ratio_pow_four_eq (Equiv.swap 0 2) (by simpa using h0)).1 p.2
      simpa [hsw1, hrat0] using hfeq
    rw [show p = fermatPt (Equiv.swap 0 2) 0 (ratio 0 1 p.1) hsw from Subtype.ext (by
      have hr := permPoint_ratio (Equiv.swap 0 2) (p := p.1) (by simpa using h0)
      simpa [fermatPt, hsw1, hrat0] using hr.symm)]
    exact (joined_zero_and_infty hsw).2

/-- `FermatQuartic` is connected. -/
instance instConnectedSpaceFermatQuartic : ConnectedSpace FermatQuartic := inferInstance

end Connected

/-! ### 4. Explicit holomorphic `1`-forms and `2 ≤ dim_ℂ H^{1,0}(FermatQuartic)` -/

section HolomorphicForms

private noncomputable def fermatFormAt (m : Fin 3) (σ : Equiv.Perm (Fin 3)) (p : FermatQuartic) :
    TangentSpace 𝓘(ℂ) p →L[ℂ] ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    (ratio (σ 2) m p.1 / ratio (σ 2) (σ 1) p.1 ^ 3) •
    mvfderiv 𝓘(ℂ) (fun q : FermatQuartic ↦ ratio (σ 2) (σ 0) q.1) p

private theorem branchVal_at_self {σ : Equiv.Perm (Fin 3)} {p : FermatQuartic}
    (h1 : p.1 ∈ affineOpen (σ 1)) (h2 : p.1 ∈ affineOpen (σ 2)) :
    branchVal (ratio (σ 2) (σ 1) p.1) (ratio (σ 2) (σ 0) p.1) = ratio (σ 2) (σ 1) p.1 := by
  have hv₀ := (fermatRatio_ne_zero_iff h2).2 h1
  have hrat : branchRatio (ratio (σ 2) (σ 1) p.1) (ratio (σ 2) (σ 0) p.1) = 1 := by
    rw [branchRatio, div_eq_one_iff_eq (pow_ne_zero 4 hv₀)]
    linear_combination -((perm_ratio_pow_four_eq σ h2).1 p.2)
  simp [branchVal, branchFactor, hrat]

private theorem mvfderiv_ratio_eq_smul {σ σ' : Equiv.Perm (Fin 3)} {p : FermatQuartic}
    {g : ℂ → ℂ} {c : ℂ} (h1 : p.1 ∈ affineOpen (σ 1)) (h2 : p.1 ∈ affineOpen (σ 2))
    (h1' : p.1 ∈ affineOpen (σ' 1)) (h2' : p.1 ∈ affineOpen (σ' 2))
    (hg : HasDerivAt g c (ratio (σ 2) (σ 0) p.1))
    (hcongr : ∀ t, ‖branchRatio (ratio (σ 2) (σ 1) p.1) t - 1‖ < 1 →
      ratio (σ' 2) (σ' 0) (permPoint σ t (branchVal (ratio (σ 2) (σ 1) p.1) t)) = g t) :
    mvfderiv 𝓘(ℂ) (fun q : FermatQuartic ↦ ratio (σ' 2) (σ' 0) q.1) p =
      c • mvfderiv 𝓘(ℂ) (fun q : FermatQuartic ↦ ratio (σ 2) (σ 0) q.1) p := by
  have hv₀ := (fermatRatio_ne_zero_iff h2).2 h1
  set e := fermatChart σ (ratio (σ 2) (σ 1) p.1) hv₀
  set e' := fermatChart σ' (ratio (σ' 2) (σ' 1) p.1) ((fermatRatio_ne_zero_iff h2').2 h1')
  have hp : p ∈ e.source := mem_fermatChart_source_self σ p h1 h2
  have hp' : p ∈ e'.source := mem_fermatChart_source_self σ' p h1' h2'
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 FermatQuartic := fermatChart_mem_maximalAtlas _ _ _
  have hmvf := OneForm.mvfderiv_eq_deriv_smul (f := (e' : FermatQuartic → ℂ)) he hp
  have hev : (e' ∘ e.symm) =ᶠ[𝓝 (e p)] g := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with t ht
    change ratio (σ' 2) (σ' 0) (fermatChartInv σ (ratio (σ 2) (σ 1) p.1) t).1 = g t
    rw [fermatChartInv_val hv₀ ht.1]; exact hcongr t ht.1
  have hd : deriv (e' ∘ e.symm) (e p) = c := (hg.congr_of_eventuallyEq hev).deriv
  rw [hd] at hmvf; exact hmvf

private theorem fermatFormAt_swap_one_two (m : Fin 3) (σ : Equiv.Perm (Fin 3)) (p : FermatQuartic)
    (h1 : p.1 ∈ affineOpen (σ 1)) (h2 : p.1 ∈ affineOpen (σ 2)) :
    fermatFormAt m (σ * Equiv.swap 1 2) p = fermatFormAt m σ p := by
  set σ' := σ * Equiv.swap 1 2; set v₀ := ratio (σ 2) (σ 1) p.1; set u₀ := ratio (σ 2) (σ 0) p.1
  have hv₀ : v₀ ≠ 0 := (fermatRatio_ne_zero_iff h2).2 h1
  have hbv0 : branchVal v₀ u₀ = v₀ := branchVal_at_self h1 h2
  have hdv : HasDerivAt (branchVal v₀) (-(u₀ ^ 3) / v₀ ^ 3) u₀ := by
    have := hasDerivAt_branchVal hv₀ (mem_fermatChart_source_self σ p h1 h2).2.1.1
    rwa [hbv0] at this
  have hdq : HasDerivAt (fun t ↦ t / branchVal v₀ t) (-(1 : ℂ) / v₀ ^ 5) u₀ := by
    have h := (hasDerivAt_id' u₀).div hdv (by rw [hbv0]; exact hv₀)
    have hval : (1 * branchVal v₀ u₀ - u₀ * (-(u₀ ^ 3) / v₀ ^ 3)) / branchVal v₀ u₀ ^ 2 =
        -(1 : ℂ) / v₀ ^ 5 := by
      rw [hbv0]; field_simp [hv₀]; linear_combination (perm_ratio_pow_four_eq σ h2).1 p.2
    rwa [hval] at h
  have hmvf' := mvfderiv_ratio_eq_smul (σ' := σ') h1 h2 (by simpa [σ'] using h2)
    (by simpa [σ'] using h1) hdq fun t _ ↦ by
      simp [σ', show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, ratio_permPoint,
        permVec_apply_zero, permVec_apply_one, v₀]
  have hsign : ((Equiv.Perm.sign σ' : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    simp [σ', Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  have hr_m : ratio (σ' 2) m p.1 = ratio (σ 2) m p.1 / v₀ := by
    simpa [σ', v₀] using (ratio_div_ratio (l := σ 1) h2).symm
  have hr_1 : ratio (σ' 2) (σ' 1) p.1 = 1 / v₀ := by
    have h := (ratio_div_ratio (l := σ 1) (j := σ 2) h2).symm
    rw [ratio_self_eq_one (σ 2) h2] at h; simpa [σ', v₀] using h
  rw [fermatFormAt, fermatFormAt, hmvf', hsign, hr_m, hr_1, smul_smul, smul_smul, smul_smul]
  congr 1; change _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (ratio (σ 2) m p.1 / v₀ ^ 3)
  field_simp [hv₀]

private theorem fermatFormAt_swap_zero_one (m : Fin 3) (σ : Equiv.Perm (Fin 3)) (p : FermatQuartic)
    (h0 : p.1 ∈ affineOpen (σ 0)) (h1 : p.1 ∈ affineOpen (σ 1)) (h2 : p.1 ∈ affineOpen (σ 2)) :
    fermatFormAt m (σ * Equiv.swap 0 1) p = fermatFormAt m σ p := by
  set σ' := σ * Equiv.swap 0 1; set u₀ := ratio (σ 2) (σ 0) p.1; set v₀ := ratio (σ 2) (σ 1) p.1
  have hu₀ : u₀ ≠ 0 := (fermatRatio_ne_zero_iff h2).2 h0
  have hv₀ : v₀ ≠ 0 := (fermatRatio_ne_zero_iff h2).2 h1
  have hσ2 : σ' 2 = σ 2 := by
    simp [σ', Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1)]
  have hdv : HasDerivAt (branchVal v₀) (-(u₀ ^ 3) / v₀ ^ 3) u₀ := by
    have := hasDerivAt_branchVal hv₀ (mem_fermatChart_source_self σ p h1 h2).2.1.1
    rwa [branchVal_at_self h1 h2] at this
  have hmvf' := mvfderiv_ratio_eq_smul (σ' := σ') h1 h2 (by simpa [σ'] using h0) (hσ2.symm ▸ h2) hdv
    fun t _ ↦ by
      rw [hσ2, show σ' 0 = σ 1 by simp [σ'], ratio_permPoint, permVec_apply_one,
        permVec_apply_two, div_one]
  have hsign : ((Equiv.Perm.sign σ' : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    simp [σ', Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  rw [fermatFormAt, fermatFormAt, hmvf', hsign, hσ2, show σ' 1 = σ 0 by simp [σ'],
    smul_smul, smul_smul, smul_smul]
  congr 1
  change -((Equiv.Perm.sign σ : ℤ) : ℂ) * (ratio (σ 2) m p.1 / u₀ ^ 3) * (-(u₀ ^ 3) / v₀ ^ 3) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (ratio (σ 2) m p.1 / v₀ ^ 3)
  field_simp [hu₀, hv₀]

private theorem perm3_gen (τ : Equiv.Perm (Fin 3)) :
    τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 ∨
      τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      τ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by revert τ; decide

private theorem perm3_fix0 (τ : Equiv.Perm (Fin 3)) (h : τ 0 = 0) :
    τ = 1 ∨ τ = Equiv.swap 1 2 := by revert τ h; decide

private theorem fermatFormAt_eq (m : Fin 3) (σ₁ σ₂ : Equiv.Perm (Fin 3)) (p : FermatQuartic)
    (h1₁ : p.1 ∈ affineOpen (σ₁ 1)) (h2₁ : p.1 ∈ affineOpen (σ₁ 2))
    (h1₂ : p.1 ∈ affineOpen (σ₂ 1)) (h2₂ : p.1 ∈ affineOpen (σ₂ 2)) :
    fermatFormAt m σ₁ p = fermatFormAt m σ₂ p := by
  have hσ₁ : σ₁ = σ₂ * (σ₂⁻¹ * σ₁) := by simp
  by_cases h0₂ : p.1 ∈ affineOpen (σ₂ 0)
  · have hall (k : Fin 3) : p.1 ∈ affineOpen k := by
      have h := Equiv.apply_symm_apply σ₂ k
      generalize σ₂.symm k = j at h; fin_cases j <;> rw [← h] <;> assumption
    have hs01 (σ) := fermatFormAt_swap_zero_one m σ p (hall _) (hall _) (hall _)
    have hs12 (σ) := fermatFormAt_swap_one_two m σ p (hall _) (hall _)
    rw [hσ₁]
    rcases perm3_gen (σ₂⁻¹ * σ₁) with h | h | h | h | h | h <;> rw [h] <;>
      simp only [mul_one, ← mul_assoc, hs01, hs12]
  · have hτ0 : (σ₂⁻¹ * σ₁) 0 = 0 := by
      by_contra hne
      have h0₁ : p.1 ∈ affineOpen (σ₁ 0) := by
        rw [show σ₁ 0 = σ₂ ((σ₂⁻¹ * σ₁) 0) by simp]
        generalize (σ₂⁻¹ * σ₁) 0 = j at hne ⊢
        fin_cases j <;> [exact absurd rfl hne; exact h1₂; exact h2₂]
      generalize hj : σ₁.symm (σ₂ 0) = j
      have heq : σ₁ j = σ₂ 0 := by rw [← hj, Equiv.apply_symm_apply]
      fin_cases j <;> exact h0₂ (heq ▸ ‹_›)
    rw [hσ₁]
    rcases perm3_fix0 (σ₂⁻¹ * σ₁) hτ0 with h | h <;> rw [h]
    · simp
    · exact fermatFormAt_swap_one_two m σ₂ p h1₂ h2₂

/-- Basis of three holomorphic `1`-forms on `FermatQuartic`, corresponding in
`(x, y) = (X₀/X₂, X₁/X₂)` to `(X_m / X₂) · dx / y³`. -/
noncomputable def fermatForm (m : Fin 3) : OneForm FermatQuartic :=
  fun p ↦ fermatFormAt m (Classical.choose (exists_valid_perm p)) p

private theorem coeff_fermatForm (m : Fin 3) (σ : Equiv.Perm (Fin 3)) {v₀ u : ℂ} (hv₀ : v₀ ≠ 0)
    (hu : u ∈ (fermatChart σ v₀ hv₀).target) :
    (fermatForm m).coeff (fermatChart σ v₀ hv₀) u =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (permVec σ u (branchVal v₀ u) m / branchVal v₀ u ^ 3) := by
  set e := fermatChart σ v₀ hv₀; set p := e.symm u
  have hp : p ∈ e.source := e.map_target hu
  have hval : p.1 = permPoint σ u (branchVal v₀ u) := fermatChartInv_val hv₀ hu.1
  have h1 : p.1 ∈ affineOpen (σ 1) := by
    rw [← fermatRatio_ne_zero_iff hp.1, hval, ratio_permPoint, permVec_apply_one,
      permVec_apply_two, div_one]; exact branchVal_ne_zero hv₀ u
  rw [← e.right_inv hu, OneForm.coeff_eq_iff _ (fermatChart_mem_maximalAtlas σ v₀ hv₀) hp,
    e.right_inv hu, fermatForm, fermatFormAt_eq m _ σ p
      (Classical.choose_spec (exists_valid_perm p)).1
      (Classical.choose_spec (exists_valid_perm p)).2 h1 hp.1,
    fermatFormAt, smul_smul, hval, ratio_permPoint, ratio_permPoint, permVec_apply_one,
    permVec_apply_two, div_one, div_one]; rfl

/-- The holomorphic `1`-form `dx / y³` (`m = 2`) on `FermatQuartic`. -/
@[expose] noncomputable def fermatForm₀ : OneForm FermatQuartic := fermatForm 2

/-- The holomorphic `1`-form `x dx / y³` (`m = 0`) on `FermatQuartic`. -/
@[expose] noncomputable def fermatForm₁ : OneForm FermatQuartic := fermatForm 0

/-- The holomorphic `1`-form `y dx / y³` (`m = 1`) on `FermatQuartic`. -/
@[expose] noncomputable def fermatForm₂ : OneForm FermatQuartic := fermatForm 1

/-- Each `fermatForm m` (`m : Fin 3`) is everywhere holomorphic on `FermatQuartic`. -/
theorem fermatForm_mem_holomorphicOneForms (m : Fin 3) :
    fermatForm m ∈ holomorphicOneForms FermatQuartic := by
  rw [mem_holomorphicOneForms]; intro p
  obtain ⟨σ, h1, h2⟩ := exists_valid_perm p
  have hv₀ : ratio (σ 2) (σ 1) p.1 ≠ 0 := (fermatRatio_ne_zero_iff h2).2 h1
  set e := fermatChart σ (ratio (σ 2) (σ 1) p.1) hv₀
  have hp : p ∈ e.source := mem_fermatChart_source_self σ p h1 h2
  rw [OneForm.holomorphicAt_iff_of_mem_maximalAtlas (fermatChart_mem_maximalAtlas σ _ hv₀) hp]
  have hdiff : DifferentiableOn ℂ ((fermatForm m).coeff e) e.target := fun u hu ↦ by
    have hev : (fermatForm m).coeff e =ᶠ[𝓝 u] fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (permVec σ t (branchVal (ratio (σ 2) (σ 1) p.1) t) m /
          branchVal (ratio (σ 2) (σ 1) p.1) t ^ 3) := by
      filter_upwards [e.open_target.mem_nhds hu] with t ht; exact coeff_fermatForm m σ hv₀ ht
    exact ((((differentiableAt_permVec σ hu.1 m).div ((differentiableAt_branchVal hu.1).pow 3)
      (pow_ne_zero 3 (branchVal_ne_zero hv₀ u))).const_mul _).congr_of_eventuallyEq
      hev).differentiableWithinAt
  exact hdiff.analyticAt (e.open_target.mem_nhds (e.map_source hp))

/-- `fermatForm₀` is a global holomorphic `1`-form on `FermatQuartic`. -/
theorem fermatForm₀_mem_holomorphicOneForms :
    fermatForm₀ ∈ holomorphicOneForms FermatQuartic := fermatForm_mem_holomorphicOneForms 2

/-- `fermatForm₁` is a global holomorphic `1`-form on `FermatQuartic`. -/
theorem fermatForm₁_mem_holomorphicOneForms :
    fermatForm₁ ∈ holomorphicOneForms FermatQuartic := fermatForm_mem_holomorphicOneForms 0

/-- `fermatForm₂` is a global holomorphic `1`-form on `FermatQuartic`. -/
theorem fermatForm₂_mem_holomorphicOneForms :
    fermatForm₂ ∈ holomorphicOneForms FermatQuartic := fermatForm_mem_holomorphicOneForms 1

private theorem branchVal_fermatRoot_zero : branchVal fermatRoot 0 = fermatRoot := by
  have hrat : branchRatio fermatRoot 0 = 1 := by simp [branchRatio, fermatRoot_pow_four]
  simp [branchVal, branchFactor, hrat]

private theorem zero_mem_fermatChartTarget_fermatRoot :
    (0 : ℂ) ∈ fermatChartTarget fermatRoot := by
  have hrat : branchRatio fermatRoot 0 = 1 := by simp [branchRatio, fermatRoot_pow_four]
  exact ⟨by simp [hrat], by simp [branchFactor, hrat]⟩

/-- The geometric genus bound `2 ≤ dim_ℂ H^{1,0}(FermatQuartic)`. -/
theorem two_le_finrank_holomorphicOneForms_fermatQuartic :
    2 ≤ Module.finrank ℂ (holomorphicOneForms FermatQuartic) := by
  let v : Fin 2 → holomorphicOneForms FermatQuartic :=
    ![⟨fermatForm₀, fermatForm₀_mem_holomorphicOneForms⟩,
      ⟨fermatForm₁, fermatForm₁_mem_holomorphicOneForms⟩]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hform : g 0 • fermatForm₀ + g 1 • fermatForm₁ = 0 := by
      simpa [v, Fin.sum_univ_two] using congrArg Subtype.val hg
    have hbase := congrArg (fun ω : OneForm FermatQuartic ↦
      ω.coeff (fermatChart 1 fermatRoot fermatRoot_ne_zero) 0) hform
    simp only [OneForm.coeff_add, OneForm.coeff_const_smul, OneForm.coeff_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fermatForm₀, fermatForm₁,
      coeff_fermatForm _ 1 fermatRoot_ne_zero zero_mem_fermatChartTarget_fermatRoot,
      branchVal_fermatRoot_zero, map_one, Units.val_one, Int.cast_one, one_mul,
      permVec_one, zero_div, mul_zero, add_zero] at hbase
    have hg0 : g 0 = 0 := (mul_eq_zero.1 hbase).resolve_right
      (div_ne_zero one_ne_zero (pow_ne_zero 3 fermatRoot_ne_zero))
    have hinf := congrArg (fun ω : OneForm FermatQuartic ↦
      ω.coeff (fermatChart (Equiv.swap 0 2) fermatRoot fermatRoot_ne_zero) 0) hform
    simp only [OneForm.coeff_add, OneForm.coeff_const_smul, OneForm.coeff_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fermatForm₀, fermatForm₁, hg0, zero_mul, zero_add,
      coeff_fermatForm 0 (Equiv.swap 0 2) fermatRoot_ne_zero zero_mem_fermatChartTarget_fermatRoot,
      branchVal_fermatRoot_zero, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      permVec_swap02] at hinf
    have hg1 : g 1 = 0 := (mul_eq_zero.1 hinf).resolve_right
      (neg_ne_zero.2 (div_ne_zero one_ne_zero (pow_ne_zero 3 fermatRoot_ne_zero)))
    intro i; fin_cases i <;> assumption
  simpa using hli.fintype_card_le_finrank

end HolomorphicForms

/-! ### 5. Joint intended-domain witnesses for `SurjectiveRiemannMap`, `MarkedMap₁`, `MarkedMap₂` -/

section Witnesses

private theorem permPt_mem_fermatChart_source (σ : Equiv.Perm (Fin 3)) (p : FermatQuartic)
    (hp : p.1 = permPoint σ 0 fermatRoot) :
    p ∈ (fermatChart σ fermatRoot fermatRoot_ne_zero).source ∧
      fermatChart σ fermatRoot fermatRoot_ne_zero p = 0 := by
  have h2 : p.1 ∈ affineOpen (σ 2) := hp.symm ▸ permPoint_mem_affineOpen_two σ 0 fermatRoot
  have hr0 : ratio (σ 2) (σ 0) p.1 = 0 := by
    rw [hp, ratio_permPoint, permVec_apply_zero, permVec_apply_two, div_one]
  have hr1 : ratio (σ 2) (σ 1) p.1 = fermatRoot := by
    rw [hp, ratio_permPoint, permVec_apply_one, permVec_apply_two, div_one]
  exact ⟨⟨h2, hr0.symm ▸ zero_mem_fermatChartTarget_fermatRoot, by
    rw [hr1, div_self fermatRoot_ne_zero]; norm_num⟩, hr0⟩

/-- The identity map on `FermatQuartic` bundled as a `FiniteHolomorphicMap`. -/
noncomputable def fermatIdMap : FiniteHolomorphicMap FermatQuartic FermatQuartic :=
  FiniteHolomorphicMap.ofMDifferentiable mdifferentiable_id
    ⟨fermatBasePoint, fermatInftyPoint, fermatBasePoint_ne_fermatInftyPoint⟩

/-- The identity map on `FermatQuartic` has degree `1`. -/
theorem degree_fermatIdMap : degree fermatIdMap = 1 := by
  rw [degree_eq_fiber_sum fermatIdMap fermatBasePoint]
  have hfin : (fermatIdMap.finite_fiber fermatBasePoint).toFinset = {fermatBasePoint} := by
    ext x; simp [fermatIdMap]
  rw [hfin, Finset.sum_singleton, fermatIdMap, FiniteHolomorphicMap.coe_ofMDifferentiable]
  exact localMultiplicity_id fermatBasePoint

/-- `fermatForm₀` vanishes to order `1` at `fermatInftyPoint = [1 : ζ₀ : 0]`. -/
theorem order_fermatForm₀_fermatInftyPoint :
    fermatForm₀.order fermatInftyPoint = (1 : ℤ) := by
  set e := fermatChart (Equiv.swap 0 2) fermatRoot fermatRoot_ne_zero
  obtain ⟨hp, he0⟩ := permPt_mem_fermatChart_source (Equiv.swap 0 2) fermatInftyPoint rfl
  rw [OneForm.order_eq_of_mem_maximalAtlas (fermatChart_mem_maximalAtlas _ _ _) hp, he0]
  have hmem0 : (0 : ℂ) ∈ e.target := zero_mem_fermatChartTarget_fermatRoot
  let g : ℂ → ℂ := fun u ↦ -(1 : ℂ) / branchVal fermatRoot u ^ 3
  have hev : fermatForm₀.coeff e =ᶠ[𝓝[≠] (0 : ℂ)] g * id := by
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds hmem0)] with u hu
    rw [fermatForm₀, coeff_fermatForm 2 (Equiv.swap 0 2) fermatRoot_ne_zero hu,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2), (permVec_swap02 _ _).2.2]
    simp only [Pi.mul_apply, id_eq, g, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring
  have hdiff : DifferentiableOn ℂ g e.target := fun u hu ↦
    ((differentiableAt_const _).div ((differentiableAt_branchVal hu.1).pow 3)
      (pow_ne_zero 3 (branchVal_ne_zero fermatRoot_ne_zero u))).differentiableWithinAt
  rw [_root_.meromorphicOrderAt_congr hev, _root_.meromorphicOrderAt_mul_of_ne_zero
    (hdiff.analyticAt (e.open_target.mem_nhds hmem0))
    (div_ne_zero (by norm_num) (pow_ne_zero 3 (branchVal_ne_zero fermatRoot_ne_zero 0)))]
  exact _root_.meromorphicOrderAt_id

/-- `fermatForm₀` is nonzero. -/
theorem fermatForm₀_ne_zero : fermatForm₀ ≠ 0 := fun h ↦ by
  have ho := order_fermatForm₀_fermatInftyPoint
  rw [h, OneForm.order_zero] at ho; exact WithTop.top_ne_coe ho

/-- Concrete `SurjectiveRiemannMap` witness: the identity map on `FermatQuartic`. -/
@[expose] noncomputable def witnessSurjectiveMap : SurjectiveRiemannMap FermatQuartic where
  Y := FermatQuartic
  two_le_genus := two_le_finrank_holomorphicOneForms_fermatQuartic
  map := fermatIdMap

/-- Concrete `MarkedMap₁` witness: `(id, fermatForm₀)` on `FermatQuartic`. -/
@[expose] noncomputable def witnessMarkedMap₁ : MarkedMap₁ FermatQuartic where
  toSurjectiveRiemannMap := witnessSurjectiveMap
  form := fermatForm₀
  holomorphic := fermatForm₀_mem_holomorphicOneForms
  ne_zero := fermatForm₀_ne_zero

/-- Concrete `MarkedMap₂` witness: `(id, fermatForm₀, [1 : ζ₀ : 0])` on `FermatQuartic`. -/
@[expose] noncomputable def witnessMarkedMap₂ : MarkedMap₂ FermatQuartic where
  toMarkedMap₁ := witnessMarkedMap₁
  point := fermatInftyPoint
  mem_support := by
    change fermatInftyPoint ∈ fermatForm₀.divisor.support
    rw [WeilDivisor.mem_support_iff, OneForm.coeff_divisor
      (OneForm.meromorphicAt_of_mem_holomorphicOneForms fermatForm₀_mem_holomorphicOneForms),
      order_fermatForm₀_fermatInftyPoint]; simp

/-- The marked witness `witnessMarkedMap₂` has vanishing order `1`. -/
theorem witnessMarkedMap₂_vanishingOrder : witnessMarkedMap₂.vanishingOrder = 1 := by
  change (WeilDivisor.coeff fermatForm₀.divisor fermatInftyPoint).toNat = 1
  rw [OneForm.coeff_divisor (OneForm.meromorphicAt_of_mem_holomorphicOneForms
    fermatForm₀_mem_holomorphicOneForms), order_fermatForm₀_fermatInftyPoint]; rfl

/-- The marked witness `witnessMarkedMap₂` has map degree `1`. -/
theorem witnessMarkedMap₂_degree : degree witnessMarkedMap₂.map = 1 := degree_fermatIdMap

end Witnesses

/-! ### 6. Concrete counterexample to the Section 1.3 strict-equality remark (`main.tex:123`) -/

section ErratumCounterexample

/-- The holomorphic `1`-form `θ = fermatForm₂ - ζ₀ • fermatForm₀ = (y - ζ₀ z) dx / y³`,
whose divisor is `4[p₀]` at `p₀ = [0 : ζ₀ : 1]`. -/
@[expose] noncomputable def fermatErratumForm : OneForm FermatQuartic :=
  fermatForm₂ - fermatRoot • fermatForm₀

/-- `fermatErratumForm` is a global holomorphic `1`-form on `FermatQuartic`. -/
theorem fermatErratumForm_mem_holomorphicOneForms :
    fermatErratumForm ∈ holomorphicOneForms FermatQuartic :=
  Submodule.sub_mem _ fermatForm₂_mem_holomorphicOneForms
    (Submodule.smul_mem _ _ fermatForm₀_mem_holomorphicOneForms)

private theorem coeff_fermatErratumForm (σ : Equiv.Perm (Fin 3)) {v₀ u : ℂ} (hv₀ : v₀ ≠ 0)
    (hu : u ∈ (fermatChart σ v₀ hv₀).target) :
    fermatErratumForm.coeff (fermatChart σ v₀ hv₀) u =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((permVec σ u (branchVal v₀ u) 1 - fermatRoot * permVec σ u (branchVal v₀ u) 2) /
          branchVal v₀ u ^ 3) := by
  simp only [fermatErratumForm, OneForm.coeff_sub, OneForm.coeff_const_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, fermatForm₂, fermatForm₀,
    coeff_fermatForm 1 σ hv₀ hu, coeff_fermatForm 2 σ hv₀ hu]
  ring

private theorem fermatErratumForm_order_ne {p : FermatQuartic} (hp : p ≠ fermatBasePoint) :
    fermatErratumForm.order p = 0 := by
  obtain ⟨σ, h1, h2⟩ := exists_valid_perm p
  have hv₀ : ratio (σ 2) (σ 1) p.1 ≠ 0 := (fermatRatio_ne_zero_iff h2).2 h1
  set e := fermatChart σ (ratio (σ 2) (σ 1) p.1) hv₀
  have hps : p ∈ e.source := mem_fermatChart_source_self σ p h1 h2
  have han := (OneForm.holomorphicAt_iff_of_mem_maximalAtlas
    (fermatChart_mem_maximalAtlas σ _ hv₀) hps).1
    (mem_holomorphicOneForms.1 fermatErratumForm_mem_holomorphicOneForms p)
  have hpv (m : Fin 3) :
      permVec σ (e p) (branchVal (ratio (σ 2) (σ 1) p.1) (e p)) m = ratio (σ 2) m p.1 := by
    have := congrArg (fun q : FermatQuartic ↦ ratio (σ 2) m q.1) (e.left_inv hps)
    rwa [show (e.symm (e p)).1 = permPoint σ (e p) (branchVal (ratio (σ 2) (σ 1) p.1) (e p)) from
      fermatChartInv_val hv₀ (e.map_source hps).1, ratio_permPoint, permVec_apply_two, div_one]
      at this
  have hnz : ratio (σ 2) 1 p.1 - fermatRoot * ratio (σ 2) 2 p.1 ≠ 0 := fun hsub ↦ by
    have h12 : ratio (σ 2) 1 p.1 = fermatRoot * ratio (σ 2) 2 p.1 := sub_eq_zero.1 hsub
    have hfeq := (isOnFermatQuartic_iff_of_mem_affineOpen h2).1 p.2
    have h0 : ratio (σ 2) 0 p.1 = 0 := eq_zero_of_pow_eq_zero (n := 4)
      (by rw [h12, mul_pow, fermatRoot_pow_four] at hfeq; linear_combination hfeq)
    have h2ne : ratio (σ 2) 2 p.1 ≠ 0 := fun h2z ↦ by
      have h1z : ratio (σ 2) 1 p.1 = 0 := by rw [h12, h2z, mul_zero]
      have hself := ratio_self_eq_one (σ 2) h2
      generalize σ 2 = k at h0 h1z h2z hself
      fin_cases k <;> exact one_ne_zero (hself.symm.trans ‹_›)
    apply hp; apply Subtype.ext; rw [← permPoint_ratio 1 ((fermatRatio_ne_zero_iff h2).1 h2ne)]
    simp [fermatBasePoint,
      show ratio 2 0 p.1 = 0 by rw [← ratio_div_ratio (l := 2) h2, h0, zero_div],
      show ratio 2 1 p.1 = fermatRoot by
        rw [← ratio_div_ratio (l := 2) h2, h12, mul_div_cancel_right₀ _ h2ne]]
  have hbv : branchVal (ratio (σ 2) (σ 1) p.1) (e p) = ratio (σ 2) (σ 1) p.1 :=
    branchVal_at_self h1 h2
  have hcoeff_ne : fermatErratumForm.coeff e (e p) ≠ 0 := by
    rw [coeff_fermatErratumForm σ hv₀ (e.map_source hps), hpv 1, hpv 2, hbv]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
      (div_ne_zero hnz (pow_ne_zero 3 hv₀))
  rw [OneForm.order_eq_of_mem_maximalAtlas (fermatChart_mem_maximalAtlas σ _ hv₀) hps,
    han.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.2 (Or.inr hcoeff_ne)]; rfl

private theorem fermatErratumForm_order_basePoint :
    fermatErratumForm.order fermatBasePoint = (4 : ℤ) := by
  set e := fermatChart 1 fermatRoot fermatRoot_ne_zero
  obtain ⟨hp, he0⟩ := permPt_mem_fermatChart_source 1 fermatBasePoint rfl
  rw [OneForm.order_eq_of_mem_maximalAtlas (fermatChart_mem_maximalAtlas 1 _ _) hp, he0]
  have hmem0 : (0 : ℂ) ∈ e.target := zero_mem_fermatChartTarget_fermatRoot
  let q : ℂ → ℂ := fun u ↦ branchVal fermatRoot u ^ 3 + fermatRoot * branchVal fermatRoot u ^ 2 +
      fermatRoot ^ 2 * branchVal fermatRoot u + fermatRoot ^ 3
  let h : ℂ → ℂ := fun u ↦ -(1 : ℂ) / (branchVal fermatRoot u ^ 3 * q u)
  have hq0_ne : q 0 ≠ 0 := by
    rw [show q 0 = 4 * fermatRoot ^ 3 by simp only [q, branchVal_fermatRoot_zero]; ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 fermatRoot_ne_zero)
  have hq_diff : DifferentiableOn ℂ q e.target := fun u hu ↦
    have hdb := differentiableAt_branchVal hu.1
    ((((hdb.pow 3).add ((hdb.pow 2).const_mul _)).add (hdb.const_mul _)).add
      (differentiableAt_const _)).differentiableWithinAt
  have hU_open : IsOpen (e.target ∩ q ⁻¹' {0}ᶜ) :=
    hq_diff.continuousOn.isOpen_inter_preimage e.open_target isOpen_compl_singleton
  have hev : fermatErratumForm.coeff e =ᶠ[𝓝[≠] (0 : ℂ)] h * (id ^ 4) := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds ⟨hmem0, hq0_ne⟩)] with u hu
    rw [coeff_fermatErratumForm 1 fermatRoot_ne_zero hu.1]
    have hfac : (branchVal fermatRoot u - fermatRoot) * q u = -(u ^ 4) := by
      have h1 : (branchVal fermatRoot u - fermatRoot) * q u =
          branchVal fermatRoot u ^ 4 - fermatRoot ^ 4 := by simp only [q]; ring
      rw [h1, fermatRoot_pow_four]; linear_combination branchVal_pow_four fermatRoot_ne_zero hu.1.1
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, permVec_one, map_one, Units.val_one,
      Int.cast_one, one_mul, mul_one, h]
    have hqne : q u ≠ 0 := hu.2
    field_simp [branchVal_ne_zero fermatRoot_ne_zero u, hqne]; linear_combination hfac
  have hdiff : DifferentiableOn ℂ h (e.target ∩ q ⁻¹' {0}ᶜ) := fun u hu ↦
    ((differentiableAt_const _).div (((differentiableAt_branchVal hu.1.1).pow 3).mul
      (hq_diff.differentiableAt (e.open_target.mem_nhds hu.1)))
      (mul_ne_zero (pow_ne_zero 3 (branchVal_ne_zero fermatRoot_ne_zero u))
        hu.2)).differentiableWithinAt
  rw [_root_.meromorphicOrderAt_congr hev, _root_.meromorphicOrderAt_mul_of_ne_zero
    (hdiff.analyticAt (hU_open.mem_nhds ⟨hmem0, hq0_ne⟩))
    (div_ne_zero (by norm_num) (mul_ne_zero
      (pow_ne_zero 3 (branchVal_ne_zero fermatRoot_ne_zero 0)) hq0_ne))]
  simpa [_root_.meromorphicOrderAt_id] using
    _root_.meromorphicOrderAt_pow (f := (id : ℂ → ℂ)) (x := (0 : ℂ)) (n := 4)
      analyticAt_id.meromorphicAt

/-- `fermatErratumForm` is nonzero. -/
theorem fermatErratumForm_ne_zero : fermatErratumForm ≠ 0 := fun h ↦ by
  have ho := fermatErratumForm_order_basePoint
  rw [h, OneForm.order_zero] at ho; exact WithTop.top_ne_coe ho

/-- The divisor of `fermatErratumForm` is `4[p₀]` where `p₀ = [0 : ζ₀ : 1]`. -/
theorem fermatErratumForm_divisor :
    fermatErratumForm.divisor = (4 : ℤ) • WeilDivisor.ofPoint fermatBasePoint := by
  apply WeilDivisor.ext; intro p
  rw [OneForm.coeff_divisor (OneForm.meromorphicAt_of_mem_holomorphicOneForms
    fermatErratumForm_mem_holomorphicOneForms), WeilDivisor.coeff_zsmul]
  by_cases hp : p = fermatBasePoint
  · subst hp; rw [fermatErratumForm_order_basePoint, WeilDivisor.coeff_ofPoint_self, mul_one]; rfl
  · rw [fermatErratumForm_order_ne hp, WeilDivisor.coeff_ofPoint_of_ne hp, mul_zero]; rfl

/-- The divisor of `fermatErratumForm` has degree `4`. -/
theorem fermatErratumForm_divisor_degree :
    WeilDivisor.degree fermatErratumForm.divisor = 4 := by
  rw [fermatErratumForm_divisor, map_zsmul, WeilDivisor.degree_ofPoint]; rfl

/-- The divisor fibre `{D | 0 < D ≤ div(fermatErratumForm) ∧ deg D = 2}` contains a unique
element, namely `2[p₀]`. -/
theorem erratum_divisorFibre_card_eq_one :
    Nat.card { D : WeilDivisor FermatQuartic //
      0 < D ∧ D ≤ fermatErratumForm.divisor ∧ WeilDivisor.degree D = 2 } = 1 := by
  classical
  have hcz (a : ℤ) (p : FermatQuartic) :
      WeilDivisor.coeff (a • WeilDivisor.ofPoint fermatBasePoint) p =
        if p = fermatBasePoint then a else 0 := by
    rw [WeilDivisor.coeff_zsmul]; split_ifs with hp
    · subst hp; simp [WeilDivisor.coeff_ofPoint_self]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hp]
  have hdef_mem : 0 < (2 : ℤ) • WeilDivisor.ofPoint fermatBasePoint ∧
      (2 : ℤ) • WeilDivisor.ofPoint fermatBasePoint ≤ fermatErratumForm.divisor ∧
      WeilDivisor.degree ((2 : ℤ) • WeilDivisor.ofPoint fermatBasePoint) = 2 :=
    ⟨lt_of_le_of_ne ((WeilDivisor.nonneg_iff _).2 fun p ↦ by rw [hcz]; split_ifs <;> norm_num)
      fun h0 ↦ by
        have := congrArg (fun D ↦ WeilDivisor.coeff D fermatBasePoint) h0; simp [hcz] at this,
      by rw [fermatErratumForm_divisor, Finsupp.le_def]; intro p
         change WeilDivisor.coeff _ p ≤ WeilDivisor.coeff _ p
         rw [hcz, hcz]; split_ifs <;> norm_num,
      by rw [map_zsmul, WeilDivisor.degree_ofPoint]; rfl⟩
  let _ : Unique { D : WeilDivisor FermatQuartic //
      0 < D ∧ D ≤ fermatErratumForm.divisor ∧ WeilDivisor.degree D = 2 } :=
    { default := ⟨(2 : ℤ) • WeilDivisor.ofPoint fermatBasePoint, hdef_mem⟩
      uniq := fun ⟨D, hpos, hle, hdeg⟩ ↦ by
        have hDeq : D = WeilDivisor.coeff D fermatBasePoint •
            WeilDivisor.ofPoint fermatBasePoint := by
          apply WeilDivisor.ext; intro p; rw [hcz]; split_ifs with hp
          · rw [hp]
          · have hge := WeilDivisor.coeff_nonneg hpos.le p
            have hle_p : WeilDivisor.coeff D p ≤ WeilDivisor.coeff fermatErratumForm.divisor p :=
              Finsupp.le_def.1 hle p
            rw [fermatErratumForm_divisor, hcz] at hle_p; simp [hp] at hle_p; omega
        have hcoeff : WeilDivisor.coeff D fermatBasePoint = 2 := by
          have h := congrArg WeilDivisor.degree hDeq
          rw [hdeg, map_zsmul, WeilDivisor.degree_ofPoint, smul_eq_mul, mul_one] at h; exact h.symm
        exact Subtype.ext (hDeq.trans (by rw [hcoeff])) }
  exact Nat.card_unique

/-- The topological genus of `FermatQuartic` is `3`. -/
theorem surfaceGenus_fermatQuartic : TauCeti.surfaceGenus FermatQuartic = 3 := by
  have hcan : IsCanonicalDivisor fermatErratumForm.divisor :=
    isCanonicalDivisor_divisor
      (OneForm.meromorphicAt_of_mem_holomorphicOneForms fermatErratumForm_mem_holomorphicOneForms)
      (fun p htop ↦ fermatErratumForm_ne_zero
        ((OneForm.order_eq_top_iff_eq_zero
          (mem_holomorphicOneForms.1 fermatErratumForm_mem_holomorphicOneForms) p).1 htop))
  have hdeg := degree_canonicalDivisor_eq_two_mul_surfaceGenus_sub_two
    two_le_finrank_holomorphicOneForms_fermatQuartic hcan
  rw [fermatErratumForm_divisor_degree] at hdeg
  omega

/-- Non-vacuous intended-domain instantiation of `theorem_main` on the genus-`3` Fermat quartic
with `(id, fermatForm₀, [1 : ζ₀ : 0])`. -/
theorem witnessMarkedMap₂_theorem_main :
    (Finite (EquivFibre₁ witnessMarkedMap₂.toMarkedMap₁) ∧
      Nat.card (EquivFibre₁ witnessMarkedMap₂.toMarkedMap₁) ≤ 4) ∧
      (Finite (EquivFibre₂ witnessMarkedMap₂) ∧
        Nat.card (EquivFibre₂ witnessMarkedMap₂) ≤ 1) := by
  have h := theorem_main witnessMarkedMap₂
  rw [surfaceGenus_fermatQuartic, witnessMarkedMap₂_degree, witnessMarkedMap₂_vanishingOrder] at h
  simpa using h

/-- Concrete counterexample on `FermatQuartic` (of genus `g = 3`, so `2g - 2 = 4`) to strict
equality for the divisor-fibre cardinality: for `θ = fermatErratumForm` and `d = 2`, the divisor
fibre is finite and has cardinality `1 < 6 = C(4, 2) = C(2g - 2, 2)`. -/
theorem erratum_divisorFibre_card_lt_choose :
    Finite { D : WeilDivisor FermatQuartic //
      0 < D ∧ D ≤ fermatErratumForm.divisor ∧ WeilDivisor.degree D = 2 } ∧
      Nat.card { D : WeilDivisor FermatQuartic //
        0 < D ∧ D ≤ fermatErratumForm.divisor ∧ WeilDivisor.degree D = 2 } <
        (2 * TauCeti.surfaceGenus FermatQuartic - 2).choose 2 := by
  refine ⟨(Nat.card_pos_iff.1 (by rw [erratum_divisorFibre_card_eq_one]; norm_num)).2, ?_⟩
  rw [erratum_divisorFibre_card_eq_one, surfaceGenus_fermatQuartic]; decide

end ErratumCounterexample

end Papers.arxiv_2201_09289

end
