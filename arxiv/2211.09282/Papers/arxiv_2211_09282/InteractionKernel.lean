module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2211_09282.Defs
public import Papers.arxiv_2211_09282.Lattice
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Positive Two-Body Interaction Kernels, Hubbard, and Coulomb Potentials

Symmetric bounded positive two-body interaction kernels, finite-site Hermitian spectral problem
and eigenfunction expansion, equivalence to `Matrix.PosDef`, uniform spectral-floor criterion,
repulsive Hubbard positivity, and 3D Coulomb / Yukawa potentials on the semi-infinite zigzag
graphene cylinder for Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged graphene*,
*J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`), proved under standard Lean axioms.

## Main declarations

* `IsPositiveInteractionKernel`, `isPositiveInteractionKernel_iff_posDef`,
  `IsPositiveInteractionKernel.of_uniform_floor`: positive kernels on $\ell^1$, `Matrix.PosDef`
  equivalence, and uniform finite-dimensional spectral-floor criterion.
* `isHermitian_of_symm`, `kernelEigenvalue`, `kernelEigenfunction`,
  `kernelEigenfunction_orthonormal`, `sum_kernelEigenfunction_mul`,
  `sum_mul_kernelEigenfunction`, `kernel_eq_sum_kernelEigenvalue_mul`,
  `isPositiveInteractionKernel_iff_forall_kernelEigenvalue_pos`: finite-site spectral problem,
  orthonormality, completeness, eigenfunction expansion, and eigenvalue positivity.
* `hubbardKernel`, `isPositiveInteractionKernel_hubbard`, `isPositiveInteractionKernel_hubbard_iff`:
  repulsive Hubbard potential and exact positivity characterization.
* `coulombKernel`, `screenedCoulombKernel`, `not_isPositiveInteractionKernel_coulomb_of_le`,
  `isPositiveInteractionKernel_coulomb_cylinderAPos`,
  `isPositiveInteractionKernel_screenedCoulomb_cylinderAPos_zero_mu`: Coulomb and Yukawa kernels,
  $2 \times 2$ necessity $U_0 > \kappa / \sqrt{3}$, and positivity on `ZigzagCylinderA L` for
  $U_0 > 2\kappa \ge 0$.

## Source correspondence

* ,  (lines 90–100): `IsPositiveInteractionKernel`, `kernelEigenvalue`,
  `kernelEigenfunction`, `sum_mul_kernelEigenfunction`, `kernel_eq_sum_kernelEigenvalue_mul`,
  `isPositiveInteractionKernel_iff_forall_kernelEigenvalue_pos`.
* Hubbard and Coulomb potentials (lines 104–110): `hubbardKernel`, `coulombKernel`,
  `not_isPositiveInteractionKernel_coulomb_of_le`,
  `isPositiveInteractionKernel_coulomb_cylinderAPos`.

## Formalization Notes

* `arXiv:2211.09282v1`, `edge_zigzag.tex` Section I (lines 107–110): the unscreened 3D Coulomb
  potential $\mathcal{V}_{\mathrm{Coulomb}}$ is asserted to be a positive interaction kernel
  assuming only $U_0 > 0$. On `ZigzagCylinderA L` ($L \ge 2$), nearest-neighbour $A$-sites are
  separated by $\sqrt{3}$, so positivity fails whenever $U_0 \le \kappa / \sqrt{3}$ — including
  $0 < U_0 \le \kappa / \sqrt{3}$ (`not_isPositiveInteractionKernel_coulomb_of_le`); positivity
  holds under $0 \le \kappa$ and $2\kappa < U_0$
  (`isPositiveInteractionKernel_coulomb_cylinderAPos`,
  `isPositiveInteractionKernel_screenedCoulomb_cylinderAPos_zero_mu`).
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### Positive Interaction Kernels and Hubbard Positivity -/

section PositiveKernel

/-- A symmetric bounded two-body interaction kernel `V : α → α → ℝ` is positive if its quadratic
form `(g, V g) = ∑' x y, (star (g x) * V x y * g y).re` is strictly positive on every nonzero
`g ∈ ℓ¹(α)`. -/
class IsPositiveInteractionKernel {α : Type*} (V : α → α → ℝ) : Prop where
  /-- Symmetry of the two-body interaction kernel: `V x y = V y x`. -/
  symm : ∀ x y, V x y = V y x
  /-- Uniform pointwise boundedness of the interaction kernel. -/
  bdd : ∃ B : ℝ, ∀ x y, |V x y| ≤ B
  /-- Nonnegativity of the quadratic form on `ℓ¹(α)`. -/
  quad_nonneg : ∀ g : α → ℂ, Summable (fun x ↦ ‖g x‖) →
    0 ≤ ∑' x, ∑' y, (star (g x) * (V x y : ℂ) * g y).re
  /-- Strict definiteness of the quadratic form on `ℓ¹(α)`. -/
  eq_zero_of_quad_eq_zero : ∀ g : α → ℂ, Summable (fun x ↦ ‖g x‖) →
    ∑' x, ∑' y, (star (g x) * (V x y : ℂ) * g y).re = 0 → ∀ x, g x = 0

/-- For a uniformly bounded kernel `V` and `g ∈ ℓ¹(α)`, the inner `y`-series in `(g, V g)` is
absolutely summable for every `x`. -/
lemma summable_kernel_inner {α : Type*} {V : α → α → ℝ} (hB : ∃ B : ℝ, ∀ x y, |V x y| ≤ B)
    {g : α → ℂ} (hg : Summable (fun x ↦ ‖g x‖)) (x : α) :
    Summable (fun y ↦ (star (g x) * (V x y : ℂ) * g y).re) := by
  obtain ⟨B, hVB⟩ := hB
  refine Summable.of_norm_bounded (g := fun y ↦ (‖g x‖ * max B 0) * ‖g y‖)
    (hg.mul_left _) fun y ↦ ?_
  calc ‖(star (g x) * (V x y : ℂ) * g y).re‖
      ≤ ‖star (g x) * (V x y : ℂ) * g y‖ := Complex.abs_re_le_norm _
    _ = ‖g x‖ * |V x y| * ‖g y‖ := by
        simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (‖g x‖ * max B 0) * ‖g y‖ := by gcongr; exact (hVB x y).trans (le_max_left B 0)

/-- For a uniformly bounded kernel `V` and `g ∈ ℓ¹(α)`, the outer `x`-series of `(g, V g)` is
absolutely summable. -/
lemma summable_kernel_outer {α : Type*} {V : α → α → ℝ} (hB : ∃ B : ℝ, ∀ x y, |V x y| ≤ B)
    {g : α → ℂ} (hg : Summable (fun x ↦ ‖g x‖)) :
    Summable (fun x ↦ ∑' y, (star (g x) * (V x y : ℂ) * g y).re) := by
  obtain ⟨B, hVB⟩ := hB
  refine Summable.of_norm_bounded
      (g := fun x ↦ (max B 0 * (∑' y, ‖g y‖)) * ‖g x‖) (hg.mul_left _) fun x ↦ ?_
  have hle (y : α) : ‖(star (g x) * (V x y : ℂ) * g y).re‖ ≤ (‖g x‖ * max B 0) * ‖g y‖ :=
    calc ‖(star (g x) * (V x y : ℂ) * g y).re‖
        ≤ ‖star (g x) * (V x y : ℂ) * g y‖ := Complex.abs_re_le_norm _
      _ = ‖g x‖ * |V x y| * ‖g y‖ := by
          simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (‖g x‖ * max B 0) * ‖g y‖ := by gcongr; exact (hVB x y).trans (le_max_left B 0)
  have hs := Summable.of_nonneg_of_le (fun y ↦ norm_nonneg _) hle (hg.mul_left _)
  calc ‖∑' y, (star (g x) * (V x y : ℂ) * g y).re‖
      ≤ ∑' y, ‖(star (g x) * (V x y : ℂ) * g y).re‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' y, (‖g x‖ * max B 0) * ‖g y‖ := Summable.tsum_le_tsum hle hs (hg.mul_left _)
    _ = (max B 0 * ∑' y, ‖g y‖) * ‖g x‖ := by rw [tsum_mul_left]; ring

/-- Strict positivity of the quadratic form `(g, V g) > 0` for every nonzero `g ∈ ℓ¹(α)`. -/
lemma IsPositiveInteractionKernel.quad_pos {α : Type*} {V : α → α → ℝ}
    (hV : IsPositiveInteractionKernel V) {g : α → ℂ} (hg : Summable (fun x ↦ ‖g x‖))
    (hne : ∃ x, g x ≠ 0) :
    0 < ∑' x, ∑' y, (star (g x) * (V x y : ℂ) * g y).re := by
  refine lt_of_le_of_ne (hV.quad_nonneg g hg) fun heq ↦ ?_
  obtain ⟨x, hx⟩ := hne
  exact hx (hV.eq_zero_of_quad_eq_zero g hg heq.symm x)

/-- On a finite site set `α`, `IsPositiveInteractionKernel V` is equivalent to `Matrix.PosDef V`. -/
theorem isPositiveInteractionKernel_iff_posDef {α : Type*} [Finite α] {V : α → α → ℝ} :
    IsPositiveInteractionKernel V ↔ Matrix.PosDef V := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  constructor
  · intro hV
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨funext fun i ↦ funext fun j ↦ ?_, ?_⟩
    · change star (V j i) = V i j; rw [star_trivial]; exact hV.symm j i
    · intro x hx
      have hsum : Summable (fun i : α ↦ ‖(x i : ℂ)‖) := (hasSum_fintype _).summable
      have hne : ∃ i : α, (x i : ℂ) ≠ 0 := by
        by_contra h; push Not at h
        exact hx (funext fun i ↦ Complex.ofReal_eq_zero.mp (h i))
      have hpos := hV.quad_pos hsum hne
      have hreal : (∑ i, ∑ j, (star (x i : ℂ) * (V i j : ℂ) * (x j : ℂ)).re) =
          star x ⬝ᵥ (V *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      simpa only [tsum_fintype, hreal] using hpos
  · intro hP
    have hsymm (x y : α) : V x y = V y x := by
      have h := congrFun (congrFun hP.1 y) x
      change star (V x y) = V y x at h
      rwa [star_trivial] at h
    have hbdd : ∃ B : ℝ, ∀ x y, |V x y| ≤ B := by
      by_cases hne : Nonempty α
      · exact ⟨Finset.univ.sup' Finset.univ_nonempty fun p : α × α ↦ |V p.1 p.2|,
          fun x y ↦ Finset.le_sup' (fun p : α × α ↦ |V p.1 p.2|) (Finset.mem_univ (x, y))⟩
      · exact ⟨0, fun x _ ↦ False.elim (hne ⟨x⟩)⟩
    have hre (g : α → ℂ) :
        ∑ x, ∑ y, (star (g x) * (V x y : ℂ) * g y).re =
        (star (fun i ↦ (g i).re) ⬝ᵥ (V *ᵥ fun i ↦ (g i).re)) +
        (star (fun i ↦ (g i).im) ⬝ᵥ (V *ᵥ fun i ↦ (g i).im)) := by
      have hterm (x y : α) : (star (g x) * (V x y : ℂ) * g y).re =
          (g x).re * (V x y * (g y).re) + (g x).im * (V x y * (g y).im) := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    refine ⟨hsymm, hbdd, fun g _ ↦ ?_, fun g _ hzero x ↦ ?_⟩
    · simp only [tsum_fintype, hre]
      exact add_nonneg (hP.posSemidef.dotProduct_mulVec_nonneg _)
        (hP.posSemidef.dotProduct_mulVec_nonneg _)
    · simp only [tsum_fintype, hre] at hzero
      have hr0 : star (fun i ↦ (g i).re) ⬝ᵥ (V *ᵥ fun i ↦ (g i).re) = 0 :=
        le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right
          (hP.posSemidef.dotProduct_mulVec_nonneg _)) hzero)
          (hP.posSemidef.dotProduct_mulVec_nonneg _)
      have hi0 : star (fun i ↦ (g i).im) ⬝ᵥ (V *ᵥ fun i ↦ (g i).im) = 0 :=
        le_antisymm (le_of_le_of_eq (le_add_of_nonneg_left
          (hP.posSemidef.dotProduct_mulVec_nonneg _)) hzero)
          (hP.posSemidef.dotProduct_mulVec_nonneg _)
      have hre_z : (fun i ↦ (g i).re) = 0 := by
        by_contra hne; exact (hP.dotProduct_mulVec_pos hne).ne' hr0
      have him_z : (fun i ↦ (g i).im) = 0 := by
        by_contra hne; exact (hP.dotProduct_mulVec_pos hne).ne' hi0
      exact Complex.ext (congrFun hre_z x) (congrFun him_z x)

/-- **Uniform spectral-floor criterion**: a symmetric bounded kernel `V : α → α → ℝ` satisfying a
uniform finite-dimensional lower bound
`c * ∑ x ∈ s, ‖f x‖ ^ 2 ≤ ∑ x ∈ s, ∑ y ∈ s, (star (f x) * (V x y : ℂ) * f y).re` with `c > 0`
is a positive interaction kernel. -/
theorem IsPositiveInteractionKernel.of_uniform_floor {α : Type*} {V : α → α → ℝ}
    (hsymm : ∀ x y, V x y = V y x) (hbdd : ∃ B : ℝ, ∀ x y, |V x y| ≤ B)
    (hfloor : ∃ c > 0, ∀ (s : Finset α) (f : α → ℂ),
      c * ∑ x ∈ s, ‖f x‖ ^ 2 ≤ ∑ x ∈ s, ∑ y ∈ s, (star (f x) * (V x y : ℂ) * f y).re) :
    IsPositiveInteractionKernel V := by
  classical
  obtain ⟨B, hVB⟩ := hbdd
  obtain ⟨c, hc, hfl⟩ := hfloor
  have hquad_ge (g : α → ℂ) (hg : Summable (fun x ↦ ‖g x‖)) (s : Finset α) :
      c * ∑ x ∈ s, ‖g x‖ ^ 2 ≤ ∑' x, ∑' y, (star (g x) * (V x y : ℂ) * g y).re := by
    have hnorm_le (x y : α) :
        ‖(star (g x) * (V x y : ℂ) * g y).re‖ ≤ max B 0 * (‖g x‖ * ‖g y‖) :=
      calc ‖(star (g x) * (V x y : ℂ) * g y).re‖
          ≤ ‖star (g x) * (V x y : ℂ) * g y‖ := Complex.abs_re_le_norm _
        _ = ‖g x‖ * |V x y| * ‖g y‖ := by
            simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖g x‖ * max B 0 * ‖g y‖ := by gcongr; exact (hVB x y).trans (le_max_left B 0)
        _ = max B 0 * (‖g x‖ * ‖g y‖) := by ring
    have hg2 : Summable (fun p : α × α ↦ ‖g p.1‖ * ‖g p.2‖) :=
      hg.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hprod : Summable (fun p : α × α ↦ (star (g p.1) * (V p.1 p.2 : ℂ) * g p.2).re) :=
      Summable.of_norm_bounded (hg2.mul_left (max B 0)) fun p ↦ hnorm_le p.1 p.2
    have hnet : Filter.Tendsto (fun t : Finset α ↦ t ×ˢ t) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      refine fun u ↦ ⟨u.image Prod.fst ∪ u.image Prod.snd, fun t ht p hp ↦ Finset.mem_product.mpr
        ⟨ht (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
          ht (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩⟩
    have htend : Filter.Tendsto (fun t : Finset α ↦
        ∑ x ∈ t, ∑ y ∈ t, (star (g x) * (V x y : ℂ) * g y).re) Filter.atTop
        (nhds (∑' p : α × α, (star (g p.1) * (V p.1 p.2 : ℂ) * g p.2).re)) := by
      simpa only [Function.comp_def, Finset.sum_product] using hprod.hasSum.comp hnet
    have hle_ev : ∀ᶠ t : Finset α in Filter.atTop,
        c * ∑ x ∈ s, ‖g x‖ ^ 2 ≤ ∑ x ∈ t, ∑ y ∈ t, (star (g x) * (V x y : ℂ) * g y).re := by
      rw [Filter.eventually_atTop]
      exact ⟨s, fun t hst ↦ (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ ↦ sq_nonneg _)) hc.le).trans
        (hfl t g)⟩
    rw [← hprod.tsum_prod]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hle_ev
  refine ⟨hsymm, ⟨B, hVB⟩, fun g hg ↦ by simpa using hquad_ge g hg ∅, fun g hg hzero x ↦ ?_⟩
  have h1 := hquad_ge g hg {x}
  rw [hzero, Finset.sum_singleton] at h1
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

/-- Repulsive on-site Hubbard two-body interaction kernel `V(x, y) = U₀ δ_{xy}`. -/
noncomputable def hubbardKernel {α : Type*} (U₀ : ℝ) (x y : α) : ℝ :=
  by classical exact if x = y then U₀ else 0

theorem hubbardKernel_def {α : Type*} (U₀ : ℝ) (x y : α) :
    hubbardKernel U₀ x y = by classical exact if x = y then U₀ else 0 := (rfl)

@[simp]
theorem hubbardKernel_self {α : Type*} (U₀ : ℝ) (x : α) : hubbardKernel U₀ x x = U₀ := by
  classical simp [hubbardKernel]

@[simp]
theorem hubbardKernel_of_ne {α : Type*} (U₀ : ℝ) {x y : α} (h : x ≠ y) :
    hubbardKernel U₀ x y = 0 := by classical simp [hubbardKernel, h]

/-- The on-site Hubbard kernel with `U₀ > 0` is a positive interaction kernel. -/
theorem isPositiveInteractionKernel_hubbard {α : Type*} {U₀ : ℝ} (hU : 0 < U₀) :
    IsPositiveInteractionKernel (hubbardKernel (α := α) U₀) := by
  classical
  refine IsPositiveInteractionKernel.of_uniform_floor
    (fun x y ↦ by by_cases h : x = y <;> simp [hubbardKernel, h, eq_comm])
    ⟨U₀, fun x y ↦ by
      by_cases h : x = y <;> simp [hubbardKernel, h, abs_of_pos hU, hU.le]⟩
    ⟨U₀, hU, fun s f ↦ ?_⟩
  have hsum : ∑ x ∈ s, ∑ y ∈ s, (star (f x) * (hubbardKernel U₀ x y : ℂ) * f y).re =
      U₀ * ∑ x ∈ s, ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_eq_single x]
    · rw [hubbardKernel_self, Complex.star_def, mul_assoc, mul_comm (U₀ : ℂ), ← mul_assoc,
        mul_comm (starRingEnd ℂ (f x)) (f x), Complex.mul_conj, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
    · intro y _ hyx; simp [hubbardKernel_of_ne U₀ hyx.symm]
    · intro hnx; exact absurd hx hnx
  exact le_of_eq hsum.symm

/-- On any nonempty site set `α`, the Hubbard kernel `hubbardKernel U₀` is a positive interaction
kernel if and only if `0 < U₀`. -/
theorem isPositiveInteractionKernel_hubbard_iff {α : Type*} [Nonempty α] {U₀ : ℝ} :
    IsPositiveInteractionKernel (hubbardKernel (α := α) U₀) ↔ 0 < U₀ := by
  refine ⟨fun hV ↦ ?_, isPositiveInteractionKernel_hubbard⟩
  obtain ⟨x₀⟩ := ‹Nonempty α›
  classical
  let g : α → ℂ := fun x ↦ if x = x₀ then 1 else 0
  have hg : Summable (fun x ↦ ‖g x‖) := by
    refine summable_of_ne_finset_zero (s := {x₀}) fun x hx ↦ ?_
    have hne : x ≠ x₀ := by simpa using hx
    simp [g, hne]
  have hpos := hV.quad_pos hg ⟨x₀, by simp [g]⟩
  have hcalc : ∑' x, ∑' y, (star (g x) * (hubbardKernel U₀ x y : ℂ) * g y).re = U₀ := by
    have hinner (x : α) : ∑' y, (star (g x) * (hubbardKernel U₀ x y : ℂ) * g y).re =
        if x = x₀ then U₀ else 0 := by
      by_cases hx : x = x₀
      · subst hx
        rw [tsum_eq_single x (fun y hy ↦ by simp [g, hubbardKernel_of_ne U₀ hy.symm])]
        simp [g]
      · simp [g, hx]
    simp_rw [hinner]
    rw [tsum_eq_single x₀ (fun x hx ↦ by simp [hx])]
    simp
  rwa [hcalc] at hpos

end PositiveKernel

/-! ### Finite-Site Spectral Problem and Eigenfunction Decomposition -/

section SpectralDecomposition

/-- Every symmetric real two-body interaction kernel `V : α → α → ℝ` is Hermitian as a matrix. -/
theorem isHermitian_of_symm {α : Type*} {V : α → α → ℝ} (h : ∀ x y, V x y = V y x) :
    Matrix.IsHermitian V := by
  ext x y; change star (V y x) = V x y; rw [star_trivial]; exact h y x

/-- Spectral eigenvalue $v$ of a finite-site symmetric interaction kernel `V`, indexed by `α`. -/
noncomputable def kernelEigenvalue {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ}
    (hV : Matrix.IsHermitian V) (v : α) : ℝ := hV.eigenvalues v

theorem kernelEigenvalue_def {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ}
    (hV : Matrix.IsHermitian V) (v : α) : kernelEigenvalue hV v = hV.eigenvalues v := by rfl

/-- Real orthonormal eigenfunction $\varphi_v : \alpha \to \mathbb{R}$ of a finite-site symmetric
interaction kernel `V`. -/
noncomputable def kernelEigenfunction {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ}
    (hV : Matrix.IsHermitian V) (v : α) : α → ℝ := fun x ↦ hV.eigenvectorBasis v x

theorem kernelEigenfunction_apply {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ}
    (hV : Matrix.IsHermitian V) (v x : α) :
    kernelEigenfunction hV v x = hV.eigenvectorBasis v x := by rfl

/-- Orthonormality $\sum_x \varphi_u(x) \varphi_v(x) = \delta_{uv}$ of the eigenfunctions of a
finite-site symmetric kernel `V`. -/
theorem kernelEigenfunction_orthonormal {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ}
    (hV : Matrix.IsHermitian V) :
    ∀ u v : α, (∑ x : α, kernelEigenfunction hV u x * kernelEigenfunction hV v x) =
      if u = v then 1 else 0 := by
  intro u v
  have horth := orthonormal_iff_ite.mp hV.eigenvectorBasis.orthonormal u v
  rw [PiLp.inner_apply] at horth
  simpa [kernelEigenfunction_apply, mul_comm] using horth

/-- Completeness $\sum_v \varphi_v(x) \varphi_v(y) = \delta_{xy}$ of the eigenfunctions of a
finite-site symmetric kernel `V`. -/
theorem sum_kernelEigenfunction_mul {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ}
    (hV : Matrix.IsHermitian V) (x y : α) :
    (∑ v : α, kernelEigenfunction hV v x * kernelEigenfunction hV v y) =
      if x = y then 1 else 0 := by
  have hU := congrFun (congrFun (Unitary.coe_mul_star_self hV.eigenvectorUnitary) x) y
  have happ (i j : α) : (hV.eigenvectorUnitary : Matrix α α ℝ) i j =
      kernelEigenfunction hV j i := hV.eigenvectorUnitary_apply i j
  simpa [Matrix.mul_apply, Matrix.one_apply, happ] using hU

/-- Spectral eigenvalue equation $\sum_y \mathcal{V}(x, y) \varphi_v(y) = v \varphi_v(x)$ for a
finite-site symmetric kernel `V`. -/
theorem sum_mul_kernelEigenfunction {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ}
    (hV : Matrix.IsHermitian V) (v x : α) :
    ∑ y : α, V x y * kernelEigenfunction hV v y =
      kernelEigenvalue hV v * kernelEigenfunction hV v x := by
  have heig := congrFun (hV.mulVec_eigenvectorBasis v) x
  simpa [Matrix.mulVec, dotProduct, kernelEigenfunction_apply, kernelEigenvalue_def] using heig

/-- Eigenfunction expansion $\mathcal{V}(x, y) = \sum_v v \varphi_v(x) \varphi_v(y)$ of a
finite-site symmetric kernel `V`. -/
theorem kernel_eq_sum_kernelEigenvalue_mul {α : Type*} [Fintype α] [DecidableEq α]
    {V : α → α → ℝ} (hV : Matrix.IsHermitian V) (x y : α) :
    V x y = ∑ v : α,
      kernelEigenvalue hV v * kernelEigenfunction hV v x * kernelEigenfunction hV v y := by
  calc V x y = ∑ z : α, V x z * (if z = y then 1 else 0) := by simp
    _ = ∑ z : α, V x z * ∑ v : α, kernelEigenfunction hV v z * kernelEigenfunction hV v y := by
        simp_rw [sum_kernelEigenfunction_mul]
    _ = ∑ v : α, (∑ z : α, V x z * kernelEigenfunction hV v z) * kernelEigenfunction hV v y := by
        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    _ = ∑ v : α, kernelEigenvalue hV v * kernelEigenfunction hV v x *
          kernelEigenfunction hV v y := by simp_rw [sum_mul_kernelEigenfunction]

/-- On a finite site set `α`, a symmetric interaction kernel `V` is a positive interaction kernel
if and only if every spectral eigenvalue `kernelEigenvalue hV v` is strictly positive. -/
theorem isPositiveInteractionKernel_iff_forall_kernelEigenvalue_pos
    {α : Type*} [Fintype α] [DecidableEq α] {V : α → α → ℝ} (hV : Matrix.IsHermitian V) :
    IsPositiveInteractionKernel V ↔ ∀ v : α, 0 < kernelEigenvalue hV v :=
  isPositiveInteractionKernel_iff_posDef.trans hV.posDef_iff_eigenvalues_pos

end SpectralDecomposition

/-! ### Coulomb and Yukawa-Screened Coulomb Interaction Kernels -/

/-- Coulomb interaction potential with on-site regularization $U_0$ and coupling $\kappa$. -/
noncomputable def coulombKernel {α : Type*} (U₀ κ : ℝ)
    (pos : α → EuclideanSpace ℝ (Fin 2)) (x y : α) : ℝ := by
  classical exact if pos x = pos y then U₀ else κ / ‖pos x - pos y‖

/-- Yukawa-screened Coulomb interaction potential with screening mass $\mu$. -/
noncomputable def screenedCoulombKernel {α : Type*} (U₀ κ μ : ℝ)
    (pos : α → EuclideanSpace ℝ (Fin 2)) (x y : α) : ℝ := by
  classical
  exact if pos x = pos y then U₀ else κ * Real.exp (-μ * ‖pos x - pos y‖) / ‖pos x - pos y‖

@[simp, grind =] lemma coulombKernel_self {α : Type*} (U₀ κ : ℝ)
    (pos : α → EuclideanSpace ℝ (Fin 2)) (x : α) : coulombKernel U₀ κ pos x x = U₀ := by
  simp [coulombKernel]
lemma coulombKernel_of_pos_eq {α : Type*} (U₀ κ : ℝ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} {x y : α} (h : pos x = pos y) :
    coulombKernel U₀ κ pos x y = U₀ := by simp [coulombKernel, h]
lemma coulombKernel_of_pos_ne {α : Type*} (U₀ κ : ℝ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} {x y : α} (h : pos x ≠ pos y) :
    coulombKernel U₀ κ pos x y = κ / ‖pos x - pos y‖ := by simp [coulombKernel, h]
lemma coulombKernel_of_ne {α : Type*} (U₀ κ : ℝ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} (hpos : Function.Injective pos) {x y : α} (h : x ≠ y) :
    coulombKernel U₀ κ pos x y = κ / ‖pos x - pos y‖ :=
  coulombKernel_of_pos_ne U₀ κ (fun heq ↦ h (hpos heq))

/-- Symmetry of `coulombKernel`. -/
theorem coulombKernel_symm {α : Type*} (U₀ κ : ℝ)
    (pos : α → EuclideanSpace ℝ (Fin 2)) (x y : α) :
    coulombKernel U₀ κ pos x y = coulombKernel U₀ κ pos y x := by
  by_cases h : pos x = pos y
  · rw [coulombKernel_of_pos_eq U₀ κ h, coulombKernel_of_pos_eq U₀ κ h.symm]
  · rw [coulombKernel_of_pos_ne U₀ κ h, coulombKernel_of_pos_ne U₀ κ (Ne.symm h), norm_sub_rev]

/-- Uniform pointwise bound on `coulombKernel` under minimum distinct-site separation $d > 0$. -/
theorem abs_coulombKernel_le {α : Type*} (U₀ κ : ℝ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ x y, pos x ≠ pos y → d ≤ ‖pos x - pos y‖) (x y : α) :
    |coulombKernel U₀ κ pos x y| ≤ max |U₀| (|κ| / d) := by
  by_cases h : pos x = pos y
  · rw [coulombKernel_of_pos_eq U₀ κ h]; exact le_max_left _ _
  · rw [coulombKernel_of_pos_ne U₀ κ h, abs_div, abs_norm]
    exact le_trans (div_le_div_of_nonneg_left (abs_nonneg κ) hd (hsep x y h)) (le_max_right _ _)

/-- Uniform pointwise bound on `coulombKernel` over `ZigzagCylinderA L` ($L \neq 0$). -/
theorem abs_coulombKernel_cylinderAPos_le {L : ℕ} [NeZero L] (U₀ κ : ℝ) (x y : ZigzagCylinderA L) :
    |coulombKernel U₀ κ cylinderAPos x y| ≤ max |U₀| (|κ| / Real.sqrt 3) :=
  abs_coulombKernel_le U₀ κ (Real.sqrt_pos.2 (by norm_num))
    (fun _ _ hne ↦ sqrt_three_le_norm_cylinderAPos_sub (fun h ↦ hne (congrArg cylinderAPos h))) x y

@[simp, grind =] lemma screenedCoulombKernel_self {α : Type*} (U₀ κ μ : ℝ)
    (pos : α → EuclideanSpace ℝ (Fin 2)) (x : α) :
    screenedCoulombKernel U₀ κ μ pos x x = U₀ := by simp [screenedCoulombKernel]
lemma screenedCoulombKernel_of_pos_eq {α : Type*} (U₀ κ μ : ℝ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} {x y : α} (h : pos x = pos y) :
    screenedCoulombKernel U₀ κ μ pos x y = U₀ := by simp [screenedCoulombKernel, h]
lemma screenedCoulombKernel_of_pos_ne {α : Type*} (U₀ κ μ : ℝ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} {x y : α} (h : pos x ≠ pos y) :
    screenedCoulombKernel U₀ κ μ pos x y =
      κ * Real.exp (-μ * ‖pos x - pos y‖) / ‖pos x - pos y‖ := by simp [screenedCoulombKernel, h]
lemma screenedCoulombKernel_of_ne {α : Type*} (U₀ κ μ : ℝ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} (hpos : Function.Injective pos) {x y : α} (h : x ≠ y) :
    screenedCoulombKernel U₀ κ μ pos x y =
      κ * Real.exp (-μ * ‖pos x - pos y‖) / ‖pos x - pos y‖ :=
  screenedCoulombKernel_of_pos_ne U₀ κ μ (fun heq ↦ h (hpos heq))
@[simp] lemma screenedCoulombKernel_zero_mu {α : Type*} (U₀ κ : ℝ)
    (pos : α → EuclideanSpace ℝ (Fin 2)) (x y : α) :
    screenedCoulombKernel U₀ κ 0 pos x y = coulombKernel U₀ κ pos x y := by
  by_cases h : pos x = pos y
  · rw [screenedCoulombKernel_of_pos_eq _ _ _ h, coulombKernel_of_pos_eq _ _ h]
  · rw [screenedCoulombKernel_of_pos_ne _ _ _ h, coulombKernel_of_pos_ne _ _ h]; simp

/-- Symmetry of `screenedCoulombKernel`. -/
theorem screenedCoulombKernel_symm {α : Type*} (U₀ κ μ : ℝ)
    (pos : α → EuclideanSpace ℝ (Fin 2)) (x y : α) :
    screenedCoulombKernel U₀ κ μ pos x y = screenedCoulombKernel U₀ κ μ pos y x := by
  by_cases h : pos x = pos y
  · rw [screenedCoulombKernel_of_pos_eq U₀ κ μ h, screenedCoulombKernel_of_pos_eq U₀ κ μ h.symm]
  · rw [screenedCoulombKernel_of_pos_ne U₀ κ μ h,
      screenedCoulombKernel_of_pos_ne U₀ κ μ (Ne.symm h), norm_sub_rev]

/-- Uniform pointwise bound on `screenedCoulombKernel` ($\mu \ge 0$) under separation $d > 0$. -/
theorem abs_screenedCoulombKernel_le {α : Type*} (U₀ κ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    {pos : α → EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ x y, pos x ≠ pos y → d ≤ ‖pos x - pos y‖) (x y : α) :
    |screenedCoulombKernel U₀ κ μ pos x y| ≤ max |U₀| (|κ| * Real.exp (-μ * d) / d) := by
  by_cases h : pos x = pos y
  · rw [screenedCoulombKernel_of_pos_eq U₀ κ μ h]; exact le_max_left _ _
  · rw [screenedCoulombKernel_of_pos_ne U₀ κ μ h, abs_div, abs_mul, abs_norm,
      abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ (le_max_right _ _)
    have hnum : |κ| * Real.exp (-μ * ‖pos x - pos y‖) ≤ |κ| * Real.exp (-μ * d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hsep x y h])) (abs_nonneg κ)
    exact le_trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg κ) (Real.exp_pos _).le) hd (hsep x y h))
      (div_le_div_of_nonneg_right hnum hd.le)

/-- Uniform pointwise bound on `screenedCoulombKernel` ($\mu \ge 0$) over `ZigzagCylinderA L`. -/
theorem abs_screenedCoulombKernel_cylinderAPos_le {L : ℕ} [NeZero L] (U₀ κ : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (x y : ZigzagCylinderA L) :
    |screenedCoulombKernel U₀ κ μ cylinderAPos x y| ≤
      max |U₀| (|κ| * Real.exp (-μ * Real.sqrt 3) / Real.sqrt 3) :=
  abs_screenedCoulombKernel_le U₀ κ hμ (Real.sqrt_pos.2 (by norm_num))
    (fun _ _ hne ↦ sqrt_three_le_norm_cylinderAPos_sub (fun h ↦ hne (congrArg cylinderAPos h))) x y

/-! ### Necessity and Unscreened 3D Coulomb Positivity on `ZigzagCylinderA L` -/

/-- **Two-site nearest-$A$-neighbour necessity**: on `ZigzagCylinderA L` with $L \ge 2$, if
$U_0 \le \kappa / \sqrt{3}$, the Coulomb potential is not a positive interaction kernel because
the dipole test function $g = \delta_{(0, 0)} - \delta_{(1, 0)}$ yields quadratic form
$2(U_0 - \kappa / \sqrt{3}) \le 0$. -/
theorem not_isPositiveInteractionKernel_coulomb_of_le {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {U₀ κ : ℝ} (hU : U₀ ≤ κ / Real.sqrt 3) :
    ¬ IsPositiveInteractionKernel (coulombKernel U₀ κ (cylinderAPos (L := L))) := by
  intro hV
  have hval1 : (1 : ZMod L).val = 1 := (ZMod.val_one_eq_one_mod L).trans (Nat.mod_eq_of_lt hL)
  let p₀ : ZigzagCylinderA L := (0, 0); let p₁ : ZigzagCylinderA L := (1, 0)
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have hv := congrArg (fun p : ZigzagCylinderA L ↦ p.1.val) h; simp [p₀, p₁, hval1] at hv
  have hdist : ‖cylinderAPos p₀ - cylinderAPos p₁‖ = Real.sqrt 3 := by
    have hsub : cylinderAPos p₁ - cylinderAPos p₀ = sublatticeVec 0 := by
      rw [cylinderAPos_def, cylinderAPos_def]; simp [p₀, p₁, hval1, siteA_sub_siteA, siteB_def]
    rw [norm_sub_rev, hsub, norm_sublatticeVec]
  let s : Finset (ZigzagCylinderA L) := {p₀, p₁}
  let g : ZigzagCylinderA L → ℂ := fun p ↦ if p = p₀ then 1 else if p = p₁ then -1 else 0
  have hg_out : ∀ p ∉ s, g p = 0 := fun p hp ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hp; simp [g, hp.1, hp.2]
  have hg : Summable (fun p ↦ ‖g p‖) :=
    summable_of_ne_finset_zero (s := s) fun p hp ↦ by simp [hg_out p hp]
  have hpos := hV.quad_pos hg ⟨p₀, by simp [g]⟩
  have hinner (x : ZigzagCylinderA L) :
      (∑' y, (star (g x) * (coulombKernel U₀ κ cylinderAPos x y : ℂ) * g y).re) =
        ∑ y ∈ s, (star (g x) * (coulombKernel U₀ κ cylinderAPos x y : ℂ) * g y).re :=
    tsum_eq_sum fun y hy ↦ by simp [hg_out y hy]
  have hquad : (∑' x, ∑' y, (star (g x) * (coulombKernel U₀ κ cylinderAPos x y : ℂ) * g y).re) =
      2 * (U₀ - κ / Real.sqrt 3) := by
    simp_rw [hinner]
    rw [tsum_eq_sum (s := s) fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hg_out x hx]]
    dsimp only [s]; rw [Finset.sum_pair hp01, Finset.sum_pair hp01, Finset.sum_pair hp01]
    simp only [g, ite_true, ite_eq_right_iff.mpr fun h : p₁ = p₀ ↦ (hp01 h.symm).elim]
    rw [coulombKernel_self, coulombKernel_self,
      coulombKernel_of_ne U₀ κ (cylinderAPos_injective L) hp01,
      coulombKernel_of_ne U₀ κ (cylinderAPos_injective L) hp01.symm,
      norm_sub_rev (cylinderAPos p₁) (cylinderAPos p₀), hdist]
    simp; ring
  linarith

private noncomputable def coulombShortRange (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-‖u - v‖ ^ 2 * t ^ 2)

private noncomputable def coulombLongRange (r : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(r ^ 2) * t ^ 2)

private lemma inv_eq_coulombShortRange_add_longRange {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : u ≠ v) : 1 / ‖u - v‖ = coulombShortRange u v + coulombLongRange ‖u - v‖ := by
  set r := ‖u - v‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hg_int := integrable_exp_neg_mul_sq (by positivity : 0 < r ^ 2)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ zero_lt_one.trans h2,
      fun ht ↦ le_or_gt t 1 |>.imp (fun hle ↦ ⟨ht, hle⟩) id⟩
  rw [coulombShortRange, coulombLongRange, ← mul_add,
    ← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn
      hg_int.integrableOn, hunion, integral_gaussian_Ioi (r ^ 2), Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_sq hr.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi, hr.ne']

private lemma re_star_mul_ofReal_mul (z w : ℂ) (r : ℝ) :
    (star z * (r : ℂ) * w).re = r * (star z * w).re := by
  rw [show star z * (r : ℂ) * w = (r : ℂ) * (star z * w) by ring, Complex.re_ofReal_mul]

private lemma re_star_mul_self_eq_norm_sq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma gaussian_kernel_quad_nonneg {α : Type*} (pos : α → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (s : Finset α) (f : α → ℂ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s,
      (star (f x) * (Real.exp (-‖pos x - pos y‖ ^ 2 * t ^ 2) : ℂ) * f y).re := by
  let φ (u ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
    Complex.exp (((2 * t * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let G (x y : α) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
    star (f x) * Complex.exp (-(1 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
      ((2 * t : ℂ) * Complex.I) * (⟪pos y - pos x, ξ⟫_ℝ : ℂ)) * f y
  have hpoint (x y : α) (ξ : EuclideanSpace ℝ (Fin 2)) :
      G x y ξ = (Real.exp (-‖ξ‖ ^ 2) : ℂ) * (star (φ (pos x) ξ * f x) * (φ (pos y) ξ * f y)) := by
    have hconj : star (φ (pos x) ξ) =
        Complex.exp (-(((2 * t * ⟪pos x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
      dsimp only [φ]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
    have hexp : Complex.exp ((-‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-(((2 * t * ⟪pos x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((2 * t * ⟪pos y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(1 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          ((2 * t : ℂ) * Complex.I) * (⟪pos y - pos x, ξ⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [inner_sub_left]; push_cast; ring
    dsimp only [G]; rw [star_mul, hconj, Complex.ofReal_exp, ← hexp]; dsimp only [φ]; ring
  have hb : 0 < (1 : ℂ).re := by norm_num
  have hint_pair (x y : α) : MeasureTheory.Integrable (G x y) :=
    ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb
      ((2 * t : ℂ) * Complex.I) (pos y - pos x)).const_mul (star (f x))).mul_const (f y)
  have heval_pair (x y : α) :
      Real.pi * (star (f x) * (Real.exp (-‖pos x - pos y‖ ^ 2 * t ^ 2) : ℂ) * f y).re =
        (∫ ξ, G x y ξ).re := by
    dsimp only [G]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb
        ((2 * t : ℂ) * Complex.I) (pos y - pos x)]
    have harg : ((2 * t : ℂ) * Complex.I) ^ 2 * (‖pos y - pos x‖ : ℂ) ^ 2 / (4 * 1) =
        ((-‖pos x - pos y‖ ^ 2 * t ^ 2 : ℝ) : ℂ) := by
      rw [norm_sub_rev (pos y) (pos x)]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [(by norm_num : (Fintype.card (Fin 2) / 2 : ℂ) = 1), div_one, Complex.cpow_one, harg,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, re_star_mul_ofReal_mul, re_star_mul_ofReal_mul]
    ring
  have hint_outer : ∀ x ∈ s, MeasureTheory.Integrable (fun ξ ↦ ∑ y ∈ s, G x y ξ) :=
    fun x _ ↦ MeasureTheory.integrable_finsetSum s fun y _ ↦ hint_pair x y
  have htot_int : MeasureTheory.Integrable (fun ξ ↦ ∑ x ∈ s, ∑ y ∈ s, G x y ξ) :=
    MeasureTheory.integrable_finsetSum s hint_outer
  have hsum_pi : Real.pi * (∑ x ∈ s, ∑ y ∈ s,
      (star (f x) * (Real.exp (-‖pos x - pos y‖ ^ 2 * t ^ 2) : ℂ) * f y).re) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.exp (-‖ξ‖ ^ 2) * ‖∑ x ∈ s, φ (pos x) ξ * f x‖ ^ 2 := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, heval_pair]
    have hre_sum : (∑ x ∈ s, ∑ y ∈ s, (∫ ξ, G x y ξ).re) =
        (∫ ξ, ∑ x ∈ s, ∑ y ∈ s, G x y ξ).re := by
      rw [MeasureTheory.integral_finsetSum s hint_outer, Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [MeasureTheory.integral_finsetSum s fun y _ ↦ hint_pair x y, Complex.re_sum]
    have hre_int : (∫ ξ, ∑ x ∈ s, ∑ y ∈ s, G x y ξ).re =
        ∫ ξ, (∑ x ∈ s, ∑ y ∈ s, G x y ξ).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm htot_int).symm
    rw [hre_sum, hre_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp_rw [hpoint, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum, Complex.re_ofReal_mul,
      re_star_mul_self_eq_norm_sq]
  exact nonneg_of_mul_nonneg_right
    (hsum_pi ▸ MeasureTheory.integral_nonneg fun _ ↦ by positivity) Real.pi_pos

private lemma coulombShortRange_quad_nonneg {α : Type*} (pos : α → EuclideanSpace ℝ (Fin 2))
    (s : Finset α) (f : α → ℂ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s,
      (star (f x) * (coulombShortRange (pos x) (pos y) : ℂ) * f y).re := by
  let H (x y : α) (t : ℝ) : ℝ :=
    (star (f x) * (Real.exp (-‖pos x - pos y‖ ^ 2 * t ^ 2) : ℂ) * f y).re
  have hint (x y : α) : MeasureTheory.IntegrableOn (H x y) (Set.Ioc (0 : ℝ) 1) := by
    dsimp only [H]; simp_rw [re_star_mul_ofReal_mul]
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hterm (x y : α) : (star (f x) * (coulombShortRange (pos x) (pos y) : ℂ) * f y).re =
      (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioc (0 : ℝ) 1, H x y t := by
    rw [re_star_mul_ofReal_mul, coulombShortRange, mul_assoc, ← MeasureTheory.integral_mul_const]
    simp_rw [H, re_star_mul_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum]; refine mul_nonneg (by positivity) ?_
  have houter : ∀ x ∈ s,
      MeasureTheory.IntegrableOn (fun t ↦ ∑ y ∈ s, H x y t) (Set.Ioc (0 : ℝ) 1) :=
    fun x _ ↦ MeasureTheory.integrable_finsetSum s fun y _ ↦ hint x y
  rw [Finset.sum_congr rfl fun x (_ : x ∈ s) ↦
      (MeasureTheory.integral_finsetSum s fun y _ ↦ hint x y).symm,
    ← MeasureTheory.integral_finsetSum s houter]
  exact MeasureTheory.integral_nonneg fun t ↦ gaussian_kernel_quad_nonneg pos t s f

private lemma coulombLongRange_le_of_sqrt_three_le {r : ℝ} (hr : Real.sqrt 3 ≤ r) :
    coulombLongRange r ≤ Real.exp (-(r ^ 2)) / (3 * Real.sqrt Real.pi) := by
  have hr2 : 3 ≤ r ^ 2 := by
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg 3) hr 2
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr
  let g (t : ℝ) : ℝ := -Real.exp (-(r ^ 2) * t ^ 2) / (2 * r ^ 2)
  let g' (t : ℝ) : ℝ := t * Real.exp (-(r ^ 2) * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(r ^ 2) * s ^ 2) (-(r ^ 2) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-(r ^ 2))
    have hd2 := (hd1.exp.neg).div_const (2 * r ^ 2)
    rwa [show -(Real.exp (-(r ^ 2) * t ^ 2) * (-(r ^ 2) * (2 * t))) / (2 * r ^ 2) = g' t by
      dsimp only [g']; field_simp [hr_pos.ne']] at hd2
  have hg'_nn : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ g' t :=
    fun t ht ↦ mul_nonneg (zero_le_one.trans ht.out.le) (Real.exp_pos _).le
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have ht1 := Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(r ^ 2) < 0)
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [g] using ((Real.tendsto_exp_atBot.comp ht1).neg).div_const (2 * r ^ 2)
  have hg'_int := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nn htend
  have hg'_val : ∫ t in Set.Ioi (1 : ℝ), g' t = Real.exp (-(r ^ 2)) / (2 * r ^ 2) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nn htend]; simp [g]; ring
  have hf_int := (integrable_exp_neg_mul_sq (by linarith : 0 < r ^ 2)).integrableOn
    (s := Set.Ioi (1 : ℝ))
  have hint_le : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(r ^ 2) * t ^ 2) ≤
      Real.exp (-(r ^ 2)) / (2 * r ^ 2) :=
    hg'_val ▸ MeasureTheory.setIntegral_mono_on hf_int hg'_int measurableSet_Ioi fun t ht ↦ by
      dsimp only [g']; nlinarith [ht.out, Real.exp_pos (-(r ^ 2) * t ^ 2)]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc coulombLongRange r
      ≤ (2 / Real.sqrt Real.pi) * (Real.exp (-(r ^ 2)) / (2 * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.exp (-(r ^ 2)) / (Real.sqrt Real.pi * r ^ 2) := by field_simp [hpi_pos.ne', hr_pos.ne']
    _ ≤ Real.exp (-(r ^ 2)) / (3 * Real.sqrt Real.pi) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith)

private lemma three_halves_abs_le_norm_siteA_sub_sq (m₁ n₁ m₂ n₂ : ℤ) :
    (3 / 2 : ℝ) * (|((m₁ - m₂ : ℤ) : ℝ)| + |((n₁ - n₂ : ℤ) : ℝ)|) ≤
      ‖siteA m₁ n₁ - siteA m₂ n₂‖ ^ 2 := by
  set du : ℤ := m₁ - m₂; set dv : ℤ := n₁ - n₂
  have habs_sq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
    by_cases hz : z = 0
    · simp [hz]
    · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      nlinarith [sq_abs (z : ℝ)]
  have hnorm : ‖siteA m₁ n₁ - siteA m₂ n₂‖ ^ 2 =
      3 * ((du : ℝ) ^ 2 - (du : ℝ) * (dv : ℝ) + (dv : ℝ) ^ 2) := by
    rw [siteA_sub_siteA, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, siteB_zero_apply,
      siteB_one_apply]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [hnorm]; nlinarith [sq_nonneg ((du : ℝ) - (dv : ℝ)), habs_sq du, habs_sq dv]

private lemma sum_Icc_exp_neg_three_halves_abs_lt_two (N : ℕ) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-(3 / 2) * |(z : ℝ)|) < 2 := by
  let q : ℝ := Real.exp (-(3 / 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hexp32 : 3 < Real.exp (3 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hq_lt : q < 1 / 3 := by
    have hmul : q * Real.exp (3 / 2) = 1 := by dsimp only [q]; rw [← Real.exp_add]; norm_num
    nlinarith
  have hpow (k : ℕ) : Real.exp (-(3 / 2) * |(k : ℝ)|) = q ^ k := by
    rw [abs_of_nonneg (Nat.cast_nonneg k), show -(3 / 2 : ℝ) * (k : ℝ) = (k : ℝ) * (-(3 / 2))
      by ring, Real.exp_nat_mul]
  have hsum_eq : ∀ M : ℕ, ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-(3 / 2) * |(z : ℝ)|) =
      1 + 2 * ∑ k ∈ Finset.range M, q ^ (k + 1) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-((M + 1 : ℕ) : ℤ))
            (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ,
        Int.cast_neg, abs_neg, Int.cast_natCast, hpow]; ring
  rw [hsum_eq N]
  have h1q : 0 < 1 - q := by linarith
  have hgeom : ∑ k ∈ Finset.range N, q ^ (k + 1) ≤ q / (1 - q) := by
    rw [show ∑ k ∈ Finset.range N, q ^ (k + 1) = q * ∑ k ∈ Finset.range N, q ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _,
      geom_sum_eq (by linarith : q ≠ 1),
      show q * ((q ^ N - 1) / (q - 1)) = q * (1 - q ^ N) / (1 - q) by
        field_simp [h1q.ne', (by linarith : q - 1 ≠ 0)]; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq_pos.le N]) h1q.le
  have hfrac : 1 + 2 * (q / (1 - q)) < 2 := by
    rw [← sub_pos, show 2 - (1 + 2 * (q / (1 - q))) = (1 - 3 * q) / (1 - q) by
      field_simp [h1q.ne']; ring]
    exact div_pos (by linarith) h1q
  linarith

private lemma sum_erase_coulombLongRange_cylinderAPos_le {L : ℕ} [NeZero L]
    (s : Finset (ZigzagCylinderA L)) (x : ZigzagCylinderA L) :
    ∑ y ∈ s.erase x, coulombLongRange ‖cylinderAPos x - cylinderAPos y‖ ≤ 2 / 3 := by
  let δ : ZigzagCylinderA L → ℤ × ℤ :=
    fun y ↦ ((y.1.val : ℤ) - (x.1.val : ℤ), (y.2 : ℤ) - (x.2 : ℤ))
  have hδ_inj : Function.Injective δ := fun y₁ y₂ h ↦ by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only [δ] at h1 h2
    exact Prod.ext (ZMod.val_injective L (Int.ofNat.inj (by omega : (y₁.1.val : ℤ) = y₂.1.val)))
      (Int.ofNat.inj (by omega : (y₁.2 : ℤ) = y₂.2))
  let w (p : ℤ × ℤ) : ℝ := Real.exp (-(3 / 2) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
  let T : Finset (ℤ × ℤ) := (s.erase x).image δ
  have h0_not_mem : ((0 : ℤ), (0 : ℤ)) ∉ T := by
    rw [Finset.mem_image]; rintro ⟨y, hy, hδy⟩
    exact (Finset.ne_of_mem_erase hy) (hδ_inj (by simpa [δ] using hδy))
  let N : ℕ := T.sup fun p ↦ p.1.natAbs + p.2.natAbs
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub : insert ((0 : ℤ), (0 : ℤ)) T ⊆ box := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · simp [box]
    · have := Finset.le_sup (f := fun q : ℤ × ℤ ↦ q.1.natAbs + q.2.natAbs) hpT
      simp only [box, Finset.mem_product, Finset.mem_Icc]; omega
  have hw_box : ∑ p ∈ box, w p < 4 := by
    have hprod : ∑ p ∈ box, w p =
        (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-(3 / 2) * |(z : ℝ)|)) ^ 2 := by
      dsimp only [box, w]; rw [Finset.sum_product, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.exp_add]; ring_nf
    rw [hprod]; nlinarith [sum_Icc_exp_neg_three_halves_abs_lt_two N,
      Finset.sum_nonneg fun z (_ : z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↦
        (Real.exp_pos (-(3 / 2) * |(z : ℝ)|)).le]
  have hw_T : ∑ p ∈ T, w p < 3 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun _ _ _ ↦ by
      dsimp only [w]; positivity
    rw [Finset.sum_insert h0_not_mem] at hle; have hw0 : w (0, 0) = 1 := by simp [w]
    linarith
  have hterm_le : ∀ y ∈ s.erase x,
      coulombLongRange ‖cylinderAPos x - cylinderAPos y‖ ≤ w (δ y) / (3 * Real.sqrt Real.pi) :=
    fun y hy ↦ by
      refine (coulombLongRange_le_of_sqrt_three_le
        (sqrt_three_le_norm_cylinderAPos_sub (Finset.ne_of_mem_erase hy).symm)).trans
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [norm_sub_rev, cylinderAPos_def, cylinderAPos_def]
      have := three_halves_abs_le_norm_siteA_sub_sq y.1.val y.2 x.1.val x.2
      dsimp only [δ]; linarith
  have hsqrt_pi : (3 / 2 : ℝ) < Real.sqrt Real.pi := by
    nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt Real.pi_pos.le, Real.pi_gt_three]
  calc ∑ y ∈ s.erase x, coulombLongRange ‖cylinderAPos x - cylinderAPos y‖
      ≤ ∑ y ∈ s.erase x, w (δ y) / (3 * Real.sqrt Real.pi) := Finset.sum_le_sum hterm_le
    _ = (∑ p ∈ T, w p) / (3 * Real.sqrt Real.pi) := by
        rw [← Finset.sum_div, Finset.sum_image fun _ _ _ _ h ↦ hδ_inj h]
    _ ≤ 3 / (3 * Real.sqrt Real.pi) := div_le_div_of_nonneg_right hw_T.le (by positivity)
    _ ≤ 3 / (3 * (3 / 2)) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ = 2 / 3 := by norm_num

/-- **Unscreened 3D Coulomb positivity on the semi-infinite zigzag cylinder**: for $L \neq 0$,
$\kappa \ge 0$, and on-site regularization $U_0 > 2\kappa$, `coulombKernel U₀ κ cylinderAPos` is
a strictly positive two-body interaction kernel on `ZigzagCylinderA L`. -/
theorem isPositiveInteractionKernel_coulomb_cylinderAPos {L : ℕ} [NeZero L] {U₀ κ : ℝ}
    (hκ : 0 ≤ κ) (hU : 2 * κ < U₀) :
    IsPositiveInteractionKernel (coulombKernel U₀ κ (cylinderAPos (L := L))) := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · have hhub : coulombKernel U₀ 0 (cylinderAPos (L := L)) = hubbardKernel U₀ := by
      ext x y; by_cases hxy : x = y
      · subst hxy; simp
      · rw [coulombKernel_of_ne U₀ 0 (cylinderAPos_injective L) hxy, zero_div,
          hubbardKernel_of_ne U₀ hxy]
    rw [hhub]; exact isPositiveInteractionKernel_hubbard (by linarith)
  · refine IsPositiveInteractionKernel.of_uniform_floor
      (coulombKernel_symm U₀ κ cylinderAPos)
      ⟨max |U₀| (|κ| / Real.sqrt 3), abs_coulombKernel_cylinderAPos_le U₀ κ⟩
      ⟨U₀ - 2 * κ, by linarith, fun s f ↦ ?_⟩
    let d0 : ℝ := U₀ - κ * (2 / Real.sqrt Real.pi)
    let tailK (x y : ZigzagCylinderA L) : ℝ :=
      if x = y then 0 else coulombLongRange ‖cylinderAPos x - cylinderAPos y‖
    have htail_nonneg (x y : ZigzagCylinderA L) : 0 ≤ tailK x y := by
      dsimp only [tailK]; split_ifs; exacts [le_rfl,
        mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    have htail_symm (x y : ZigzagCylinderA L) : tailK x y = tailK y x := by
      dsimp only [tailK]; by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, Ne.symm hxy, norm_sub_rev]
    have hdecomp (x y : ZigzagCylinderA L) : coulombKernel U₀ κ cylinderAPos x y =
        (if x = y then d0 else 0) + κ * coulombShortRange (cylinderAPos x) (cylinderAPos y) +
          κ * tailK x y := by
      by_cases hxy : x = y
      · subst hxy; simp [d0, tailK, coulombShortRange]
      · have hp : cylinderAPos x ≠ cylinderAPos y := (cylinderAPos_injective L).ne hxy
        rw [coulombKernel_of_pos_ne U₀ κ hp, div_eq_mul_one_div,
          inv_eq_coulombShortRange_add_longRange hp]; simp [hxy, tailK]; ring
    have hre_split (x y : ZigzagCylinderA L) :
        (star (f x) * (coulombKernel U₀ κ cylinderAPos x y : ℂ) * f y).re =
          (if x = y then d0 * ‖f x‖ ^ 2 else 0) +
            κ * (star (f x) * (coulombShortRange (cylinderAPos x) (cylinderAPos y) : ℂ) * f y).re +
            κ * (tailK x y * (star (f x) * f y).re) := by
      rw [re_star_mul_ofReal_mul, hdecomp, add_mul, add_mul,
        re_star_mul_ofReal_mul (f x) (f y) (coulombShortRange _ _)]
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true, tailK, re_star_mul_self_eq_norm_sq]; ring
      · simp [hxy, mul_assoc]
    have hdiag_sum :
        (∑ x ∈ s, ∑ y ∈ s, (if x = y then d0 * ‖f x‖ ^ 2 else 0)) = d0 * ∑ x ∈ s, ‖f x‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    have hshort_nonneg := mul_nonneg hκ_pos.le (coulombShortRange_quad_nonneg cylinderAPos s f)
    have htail_lower : -((2 / 3 : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2) ≤
        ∑ x ∈ s, ∑ y ∈ s, tailK x y * (star (f x) * f y).re := by
      have hpair (x y : ZigzagCylinderA L) :
          -(tailK x y * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2)) ≤ tailK x y * (star (f x) * f y).re := by
        have h1 : |(star (f x) * f y).re| ≤ ‖f x‖ * ‖f y‖ := by
          simpa [norm_mul, norm_star] using Complex.abs_re_le_norm (star (f x) * f y)
        have hre_abs : -((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2) ≤ (star (f x) * f y).re := by
          nlinarith [neg_le_of_abs_le h1, sq_nonneg (‖f x‖ - ‖f y‖)]
        linarith [mul_le_mul_of_nonneg_left hre_abs (htail_nonneg x y)]
      have hsym_sum : (∑ x ∈ s, ∑ y ∈ s, tailK x y * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2)) =
          ∑ x ∈ s, (∑ y ∈ s, tailK x y) * ‖f x‖ ^ 2 := by
        have hswap : (∑ x ∈ s, ∑ y ∈ s, tailK x y * (‖f y‖ ^ 2 / 2)) =
            ∑ x ∈ s, ∑ y ∈ s, tailK x y * (‖f x‖ ^ 2 / 2) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun y _ ↦ by rw [htail_symm y x]
        simp_rw [add_div, mul_add, Finset.sum_add_distrib, hswap, ← Finset.sum_mul]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrow_le :
          (∑ x ∈ s, (∑ y ∈ s, tailK x y) * ‖f x‖ ^ 2) ≤ (2 / 3 : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← Finset.sum_erase_add _ _ hx, show tailK x x = 0 by simp [tailK], add_zero]
        exact (Finset.sum_le_sum fun y hy ↦ le_of_eq
          (ite_eq_right (Finset.ne_of_mem_erase hy).symm)).trans
          (sum_erase_coulombLongRange_cylinderAPos_le s x)
      have hsum_pair : -(∑ x ∈ s, ∑ y ∈ s, tailK x y * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2)) ≤
          ∑ x ∈ s, ∑ y ∈ s, tailK x y * (star (f x) * f y).re := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun _ _ ↦ by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun _ _ ↦ hpair _ _
      linarith
    have htotal_eq :
        (∑ x ∈ s, ∑ y ∈ s, (star (f x) * (coulombKernel U₀ κ cylinderAPos x y : ℂ) * f y).re) =
          d0 * (∑ x ∈ s, ‖f x‖ ^ 2) + κ * (∑ x ∈ s, ∑ y ∈ s,
            (star (f x) * (coulombShortRange (cylinderAPos x) (cylinderAPos y) : ℂ) * f y).re) +
            κ * (∑ x ∈ s, ∑ y ∈ s, tailK x y * (star (f x) * f y).re) := by
      simp_rw [hre_split, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hdiag_sum]
    have hsqrt_pi : (3 / 2 : ℝ) < Real.sqrt Real.pi := by
      nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt Real.pi_pos.le, Real.pi_gt_three]
    have h2pi_le : 2 / Real.sqrt Real.pi ≤ 4 / 3 := by
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hsqrt_pi.le]
    have hd0_ge : U₀ - 2 * κ ≤ d0 - κ * (2 / 3) := by dsimp only [d0]; nlinarith
    have hnorm_sum_nn : 0 ≤ ∑ x ∈ s, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htail_mul := mul_le_mul_of_nonneg_left htail_lower hκ_pos.le
    rw [htotal_eq]; nlinarith [mul_le_mul_of_nonneg_right hd0_ge hnorm_sum_nn]

/-- Zero-screening ($\mu = 0$) Yukawa positivity on `ZigzagCylinderA L` for
$U_0 > 2\kappa \ge 0$. -/
theorem isPositiveInteractionKernel_screenedCoulomb_cylinderAPos_zero_mu
    {L : ℕ} [NeZero L] {U₀ κ : ℝ} (hκ : 0 ≤ κ) (hU : 2 * κ < U₀) :
    IsPositiveInteractionKernel (screenedCoulombKernel U₀ κ 0 (cylinderAPos (L := L))) := by
  have heq : screenedCoulombKernel U₀ κ 0 (cylinderAPos (L := L)) =
      coulombKernel U₀ κ (cylinderAPos (L := L)) := by
    ext x y; exact screenedCoulombKernel_zero_mu U₀ κ cylinderAPos x y
  rw [heq]; exact isPositiveInteractionKernel_coulomb_cylinderAPos hκ hU

end Papers.arxiv_2211_09282
