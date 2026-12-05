module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13241.Diffraction
public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Reciprocal Lattice Periodicity, Supercell Extinction, and Direct Evaluation

Formalization (under standard Lean axioms) of crystallographic reciprocal lattices and
biorthogonal reciprocal bases, periodic boundary invariance and its phase converse,
finite-supercell destructive interference and thermodynamic-limit off-lattice diffraction
extinction, and single-species structure-factor intensity factorization in
`namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B. Cooper, Hui Wang,
Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon Correlation
Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Section 3.1).

## Main declarations

- **Reciprocal lattices & periodic invariance**: `reciprocalLattice`, `reciprocalLattice_def`,
  `mem_reciprocalLattice_iff`, `reciprocalBasis`, `reciprocalBasis_def`,
  `reciprocalBasis_apply`, `inner_reciprocalBasis_apply`, `reciprocalLattice_span_basis`,
  `mem_reciprocalLattice_span_basis_iff`, `cubicLattice`, `cubicLattice_def`,
  `mem_cubicLattice_iff`, `mem_reciprocalLattice_cubicLattice_iff`,
  `exp_neg_I_mul_inner_add_of_mem_reciprocalLattice`,
  `atomicStructureAmplitude_add_of_mem_reciprocalLattice`,
  `electronStructureAmplitude_add_of_mem_reciprocalLattice`,
  `pureStructureFactor_add_of_mem_reciprocalLattice`,
  `scatteringIntensity_add_of_mem_reciprocalLattice`,
  `structureFactor_add_of_mem_reciprocalLattice`, `mem_reciprocalLattice_of_phase_invariant`,
  `mem_reciprocalLattice_iff_phase_invariant`.
- **Supercell diffraction & single-species intensity**: `supercellLatticeFactor`,
  `supercellLatticeFactor_def`, `supercellLatticeFactor_zero_count`,
  `supercellLatticeFactor_zero_wavevector`, `norm_supercellLatticeFactor_le_one`,
  `supercellScatteringIntensity`, `supercellScatteringIntensity_def`,
  `supercellScatteringIntensity_nonneg`, `supercellScatteringIntensity_eq_mul`,
  `supercellLatticeFactor_eq_one_of_mem_reciprocalLattice`,
  `supercellScatteringIntensity_eq_of_mem_reciprocalLattice`,
  `supercellLatticeFactor_eq_zero_of_smul_mem`,
  `supercellScatteringIntensity_eq_zero_of_smul_mem`,
  `tendsto_supercellLatticeFactor_of_not_mem`,
  `tendsto_supercellScatteringIntensity_of_not_mem`,
  `scatteringIntensity_eq_mul_pureStructureFactor`.

## Source correspondence

- `XPCS_paper.tex`:
  - Section 3.1, lines 462--514 (, ,
     on lines 480--483 via
    `scatteringIntensity_eq_mul_pureStructureFactor`, reciprocal lattice & cubic $2\pi/L$
    wavevectors on lines 485--491, and Algorithm 1 on lines 497--505).

## Formalization notes

None.
-/

public section

open Filter
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_13241

/-! ### 1. Reciprocal Lattice, Periodic Boundary Conditions, and Supercell Extinction -/

/-- Crystallographic reciprocal lattice $2\pi L^\vee$ of a Bravais `ℤ`-submodule `L`. -/
noncomputable def reciprocalLattice (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  (2 * Real.pi) • ZLattice.dual L

theorem reciprocalLattice_def (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) :
    reciprocalLattice L = (2 * Real.pi) • ZLattice.dual L := by
  unfold reciprocalLattice; rfl

@[simp, grind =]
theorem mem_reciprocalLattice_iff {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ reciprocalLattice L ↔ ∀ R ∈ L, ∃ m : ℤ, inner ℝ q R = 2 * Real.pi * (m : ℝ) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [reciprocalLattice_def, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, hw, rfl⟩ R hR
    obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hw R hR
    exact ⟨m, by rw [inner_smul_left, RCLike.conj_to_real, hm]⟩
  · intro h
    refine ⟨(2 * Real.pi)⁻¹ • q, ZLattice.mem_dual.mpr fun R hR ↦ ?_, smul_inv_smul₀ h2pi q⟩
    obtain ⟨m, hm⟩ := h R hR
    exact ⟨m, by rw [inner_smul_left, RCLike.conj_to_real, hm, inv_mul_cancel_left₀ h2pi]⟩

/-- Crystallographic reciprocal basis $\bm{b}_\mu$ scaled by $2\pi$ so that
$\bm{b}_\mu \cdot \bm{a}_\nu = 2\pi\,\delta_{\mu\nu}$. -/
noncomputable def reciprocalBasis (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin 3)))
    TauCeti.nondegenerate_inner a).unitsSMul
    (fun _ ↦ Units.mk0 (2 * Real.pi) (mul_ne_zero two_ne_zero Real.pi_ne_zero))

theorem reciprocalBasis_def (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    reciprocalBasis a = (LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin 3)))
      TauCeti.nondegenerate_inner a).unitsSMul
      (fun _ ↦ Units.mk0 (2 * Real.pi) (mul_ne_zero two_ne_zero Real.pi_ne_zero)) := by
  unfold reciprocalBasis; rfl

@[simp, grind =]
theorem reciprocalBasis_apply (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (μ : Fin 3) :
    reciprocalBasis a μ = (2 * Real.pi) • LinearMap.BilinForm.dualBasis
      (innerₗ (EuclideanSpace ℝ (Fin 3))) TauCeti.nondegenerate_inner a μ := by
  rw [reciprocalBasis_def, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]

/-- Biorthogonality relation $\bm{b}_\mu \cdot \bm{a}_\nu = 2\pi\,\delta_{\mu\nu}$. -/
theorem inner_reciprocalBasis_apply (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (μ ν : Fin 3) :
    inner ℝ (reciprocalBasis a μ) (a ν) = if μ = ν then 2 * Real.pi else 0 := by
  rw [reciprocalBasis_apply, inner_smul_left, RCLike.conj_to_real]
  have hdual : inner ℝ (LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin 3)))
      TauCeti.nondegenerate_inner a μ) (a ν) = if ν = μ then 1 else 0 := by
    simpa [innerₗ_apply_apply] using
      LinearMap.BilinForm.apply_dualBasis_left TauCeti.nondegenerate_inner a μ ν
  rw [hdual]; by_cases h : μ = ν <;> simp [h, Ne.symm]

/-- The reciprocal lattice of `Submodule.span ℤ (Set.range a)` is the `ℤ`-span of
`reciprocalBasis a`. -/
theorem reciprocalLattice_span_basis (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    reciprocalLattice (Submodule.span ℤ (Set.range a)) =
      Submodule.span ℤ (Set.range (reciprocalBasis a)) := by
  rw [reciprocalLattice_def, ZLattice.dual_span_basis, Submodule.pointwise_smul_def,
    Submodule.map_span]
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_range, DistribSMul.toLinearMap_apply, exists_exists_eq_and,
    reciprocalBasis_apply]

/-- `q ∈ reciprocalLattice (Submodule.span ℤ (Set.range a))` iff its inner product with each
repeat vector `a μ` is an integer multiple of $2\pi$. -/
theorem mem_reciprocalLattice_span_basis_iff
    {a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ reciprocalLattice (Submodule.span ℤ (Set.range a)) ↔
      ∀ μ : Fin 3, ∃ m : ℤ, inner ℝ q (a μ) = 2 * Real.pi * (m : ℝ) := by
  rw [mem_reciprocalLattice_iff]
  refine ⟨fun h μ ↦ h (a μ) (Submodule.subset_span ⟨μ, rfl⟩), fun h R hR ↦ ?_⟩
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hR
  · rintro _ ⟨μ, rfl⟩; exact h μ
  · rintro x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩
    exact ⟨mx + my, by rw [inner_add_right, hmx, hmy]; push_cast; ring⟩
  · rintro k x _ ⟨mx, hmx⟩
    exact ⟨k * mx, by rw [← Int.cast_smul_eq_zsmul ℝ k x, inner_smul_right, hmx]; push_cast; ring⟩

/-- Simple cubic Bravais lattice $L_{\mathrm{box}}\mathbb{Z}^3 \subseteq \mathbb{R}^3$. -/
noncomputable def cubicLattice (L_box : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  L_box • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 3) ℝ))

theorem cubicLattice_def (L_box : ℝ) :
    cubicLattice L_box =
      L_box • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 3) ℝ)) := by
  unfold cubicLattice; rfl

private lemma sum_zsmul_basisFun_apply (n : Fin 3 → ℤ) (μ : Fin 3) :
    (∑ ν : Fin 3, n ν • EuclideanSpace.basisFun (Fin 3) ℝ ν) μ = (n μ : ℝ) := by
  rw [Fin.sum_univ_three]; fin_cases μ <;> simp [EuclideanSpace.basisFun_apply, zsmul_eq_mul]

@[simp, grind =]
theorem mem_cubicLattice_iff {L_box : ℝ} {R : EuclideanSpace ℝ (Fin 3)} :
    R ∈ cubicLattice L_box ↔ ∀ μ : Fin 3, ∃ n : ℤ, R μ = (n : ℝ) * L_box := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [cubicLattice_def, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨v, hv, rfl⟩ μ
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
    exact ⟨n μ, by simp only [PiLp.smul_apply, smul_eq_mul, sum_zsmul_basisFun_apply, mul_comm]⟩
  · intro h
    choose n hn using h
    refine ⟨∑ ν : Fin 3, n ν • b ν, (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨n, rfl⟩, ?_⟩
    ext μ; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (∑ ν : Fin 3, n ν • b ν) μ = (n μ : ℝ) from sum_zsmul_basisFun_apply n μ,
      hn μ, mul_comm]

/-- Reciprocal lattice of a cubic box (`L_box > 0`): `q ∈ reciprocalLattice (cubicLattice L_box)`
iff each Cartesian component is an integer multiple of $2\pi / L_{\mathrm{box}}$. -/
theorem mem_reciprocalLattice_cubicLattice_iff {L_box : ℝ} (hL : 0 < L_box)
    {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ reciprocalLattice (cubicLattice L_box) ↔
      ∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box) := by
  have hL_ne : L_box ≠ 0 := hL.ne'
  rw [mem_reciprocalLattice_iff]; constructor
  · intro h μ
    let eμ : EuclideanSpace ℝ (Fin 3) := L_box • EuclideanSpace.basisFun (Fin 3) ℝ μ
    have heμ : eμ ∈ cubicLattice L_box := mem_cubicLattice_iff.mpr fun ν ↦ by
      by_cases hν : ν = μ
      · subst hν; exact ⟨1, by simp [eμ, EuclideanSpace.basisFun_apply]⟩
      · exact ⟨0, by simp [eμ, EuclideanSpace.basisFun_apply, hν]⟩
    obtain ⟨m, hm⟩ := h eμ heμ
    have hinner : inner ℝ q eμ = q μ * L_box := by
      simp [eμ, PiLp.inner_apply, EuclideanSpace.basisFun_apply, mul_comm]
    rw [hinner] at hm
    refine ⟨m, ?_⟩
    calc q μ = (q μ * L_box) / L_box := by rw [mul_div_cancel_right₀ _ hL_ne]
      _ = (2 * Real.pi * (m : ℝ)) / L_box := by rw [hm]
      _ = (m : ℝ) * (2 * Real.pi / L_box) := by ring
  · intro h R hR
    rw [mem_cubicLattice_iff] at hR; choose m hm using h; choose n hn using hR
    refine ⟨∑ μ : Fin 3, m μ * n μ, ?_⟩
    rw [PiLp.inner_apply]
    calc (∑ μ : Fin 3, inner ℝ (q μ) (R μ))
        = ∑ μ : Fin 3, ((n μ : ℝ) * L_box) * ((m μ : ℝ) * (2 * Real.pi / L_box)) :=
          Finset.sum_congr rfl fun μ _ ↦ by rw [RCLike.inner_apply, conj_trivial, hn μ, hm μ]
      _ = ∑ μ : Fin 3, 2 * Real.pi * ((m μ : ℝ) * (n μ : ℝ)) :=
          Finset.sum_congr rfl fun μ _ ↦ by field_simp [hL_ne]
      _ = 2 * Real.pi * ((∑ μ : Fin 3, m μ * n μ : ℤ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl

/-- Single-atom periodic-image phase invariance on `reciprocalLattice L`. -/
theorem exp_neg_I_mul_inner_add_of_mem_reciprocalLattice
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q R : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ reciprocalLattice L) (hR : R ∈ L) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    Complex.exp (-Complex.I * ↑(inner ℝ q (r₀ + R))) =
      Complex.exp (-Complex.I * ↑(inner ℝ q r₀)) := by
  obtain ⟨m, hm⟩ := mem_reciprocalLattice_iff.mp hq R hR
  have harg : -Complex.I * ↑(inner ℝ q (r₀ + R)) =
      -Complex.I * ↑(inner ℝ q r₀) + ((-m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [inner_add_right, hm]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodic-image invariance of `atomicStructureAmplitude` on `reciprocalLattice L`. -/
theorem atomicStructureAmplitude_add_of_mem_reciprocalLattice {N : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    {R : Fin N → EuclideanSpace ℝ (Fin 3)} (hq : q ∈ reciprocalLattice L)
    (hR : ∀ i : Fin N, R i ∈ L) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    atomicStructureAmplitude (fun i ↦ r i + R i) q = atomicStructureAmplitude r q := by
  rw [atomicStructureAmplitude_def, atomicStructureAmplitude_def]
  exact Finset.sum_congr rfl fun i _ ↦
    exp_neg_I_mul_inner_add_of_mem_reciprocalLattice hq (hR i) (r i)

/-- Periodic-image invariance of `electronStructureAmplitude` on `reciprocalLattice L`. -/
theorem electronStructureAmplitude_add_of_mem_reciprocalLattice {N : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    {R : Fin N → EuclideanSpace ℝ (Fin 3)} (hq : q ∈ reciprocalLattice L)
    (hR : ∀ i : Fin N, R i ∈ L)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    electronStructureAmplitude f (fun i ↦ r i + R i) q = electronStructureAmplitude f r q := by
  rw [electronStructureAmplitude_def, electronStructureAmplitude_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [exp_neg_I_mul_inner_add_of_mem_reciprocalLattice hq (hR i) (r i)]

/-- Periodic-image invariance of `pureStructureFactor` on `reciprocalLattice L`. -/
theorem pureStructureFactor_add_of_mem_reciprocalLattice {N : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    {R : Fin N → EuclideanSpace ℝ (Fin 3)} (hq : q ∈ reciprocalLattice L)
    (hR : ∀ i : Fin N, R i ∈ L) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pureStructureFactor (fun i ↦ r i + R i) q = pureStructureFactor r q := by
  rw [pureStructureFactor_def, pureStructureFactor_def,
    atomicStructureAmplitude_add_of_mem_reciprocalLattice hq hR]

/-- Periodic-image invariance of `scatteringIntensity` on `reciprocalLattice L`. -/
theorem scatteringIntensity_add_of_mem_reciprocalLattice {N : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    {R : Fin N → EuclideanSpace ℝ (Fin 3)} (hq : q ∈ reciprocalLattice L)
    (hR : ∀ i : Fin N, R i ∈ L)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    scatteringIntensity f (fun i ↦ r i + R i) q = scatteringIntensity f r q := by
  rw [scatteringIntensity_eq_norm_sq, scatteringIntensity_eq_norm_sq,
    electronStructureAmplitude_add_of_mem_reciprocalLattice hq hR]

/-- Periodic-image invariance of `structureFactor` on `reciprocalLattice L`. -/
theorem structureFactor_add_of_mem_reciprocalLattice {N : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    {R : Fin N → EuclideanSpace ℝ (Fin 3)} (hq : q ∈ reciprocalLattice L)
    (hR : ∀ i : Fin N, R i ∈ L)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    structureFactor f (fun i ↦ r i + R i) q = structureFactor f r q := by
  rw [structureFactor_def, structureFactor_def,
    scatteringIntensity_add_of_mem_reciprocalLattice hq hR]

private lemma exists_int_eq_two_pi_mul_of_exp_neg_I_eq_one {θ : ℝ}
    (h : Complex.exp (-Complex.I * ↑θ) = 1) : ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.neg_im,
    Complex.I_im, Complex.ofReal_re, neg_mul, one_mul, zero_add, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, add_zero] at him
  exact ⟨-n, by push_cast; linarith⟩

/-- Sharp converse to periodic-image phase invariance: if shifting `r₀` by every `R ∈ L` leaves
$\exp(-\mathrm{i}\,\bm{q}\cdot\bm{r}_0)$ invariant, then `q ∈ reciprocalLattice L`. -/
theorem mem_reciprocalLattice_of_phase_invariant
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q r₀ : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ R ∈ L,
      Complex.exp (-Complex.I * ↑(inner ℝ q (r₀ + R))) =
        Complex.exp (-Complex.I * ↑(inner ℝ q r₀))) :
    q ∈ reciprocalLattice L := by
  rw [mem_reciprocalLattice_iff]; intro R hR
  have hmul :
      Complex.exp (-Complex.I * ↑(inner ℝ q r₀)) * Complex.exp (-Complex.I * ↑(inner ℝ q R)) =
        Complex.exp (-Complex.I * ↑(inner ℝ q r₀)) * 1 := by
    rw [mul_one, ← Complex.exp_add, ← h R hR, inner_add_right, Complex.ofReal_add, mul_add]
  exact exists_int_eq_two_pi_mul_of_exp_neg_I_eq_one (mul_left_cancel₀ (Complex.exp_ne_zero _) hmul)

/-- Exact equivalence between `q ∈ reciprocalLattice L` and periodic phase invariance under `L`. -/
theorem mem_reciprocalLattice_iff_phase_invariant
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    (r₀ : EuclideanSpace ℝ (Fin 3)) :
    q ∈ reciprocalLattice L ↔
      ∀ R ∈ L,
        Complex.exp (-Complex.I * ↑(inner ℝ q (r₀ + R))) =
          Complex.exp (-Complex.I * ↑(inner ℝ q r₀)) :=
  ⟨fun hq _ hR ↦ exp_neg_I_mul_inner_add_of_mem_reciprocalLattice hq hR r₀,
    mem_reciprocalLattice_of_phase_invariant⟩

/-- Normalized supercell lattice interference factor $G_M(\bm{q})$ for an $M \times M \times M$
periodic replication of a simulation cell with basis `a`. -/
noncomputable def supercellLatticeFactor
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((M : ℂ) ^ 3)⁻¹ *
    ∑ n : Fin 3 → Fin M,
      Complex.exp (-Complex.I * ↑(inner ℝ q (∑ μ : Fin 3, ((n μ : ℕ) : ℝ) • a μ)))

theorem supercellLatticeFactor_def
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    supercellLatticeFactor a M q =
      ((M : ℂ) ^ 3)⁻¹ * ∑ n : Fin 3 → Fin M,
        Complex.exp (-Complex.I * ↑(inner ℝ q (∑ μ : Fin 3, ((n μ : ℕ) : ℝ) • a μ))) := by
  unfold supercellLatticeFactor; rfl

@[simp]
theorem supercellLatticeFactor_zero_count
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (q : EuclideanSpace ℝ (Fin 3)) :
    supercellLatticeFactor a 0 q = 0 := by simp [supercellLatticeFactor_def]

@[simp]
theorem supercellLatticeFactor_zero_wavevector
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {M : ℕ} (hM : 0 < M) :
    supercellLatticeFactor a M 0 = 1 := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [supercellLatticeFactor_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 3 hM_ne)

private noncomputable def supercellAxisFactor (θ : ℝ) (M : ℕ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ k : Fin M, Complex.exp (-Complex.I * ↑θ) ^ (k : ℕ)

private lemma supercellLatticeFactor_eq_prod
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    supercellLatticeFactor a M q = ∏ μ : Fin 3, supercellAxisFactor (inner ℝ q (a μ)) M := by
  rw [supercellLatticeFactor_def]; have hsum :
      (∑ n : Fin 3 → Fin M,
          Complex.exp (-Complex.I * ↑(inner ℝ q (∑ μ : Fin 3, ((n μ : ℕ) : ℝ) • a μ)))) =
        ∑ n : Fin 3 → Fin M,
          ∏ μ : Fin 3, Complex.exp (-Complex.I * ↑(inner ℝ q (a μ))) ^ (n μ : ℕ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    rw [inner_smul_right, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsum, ← Fintype.prod_sum (fun μ (k : Fin M) ↦
    Complex.exp (-Complex.I * ↑(inner ℝ q (a μ))) ^ (k : ℕ))]
  simp only [supercellAxisFactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (-Complex.I * ↑θ)‖ = 1 := by
  rw [show -Complex.I * ↑θ = ↑(-θ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_supercellAxisFactor_le_one (θ : ℝ) (M : ℕ) :
    ‖supercellAxisFactor θ M‖ ≤ 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [supercellAxisFactor]
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [supercellAxisFactor, norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ k : Fin M, Complex.exp (-Complex.I * ↑θ) ^ (k : ℕ)‖
        ≤ (M : ℝ)⁻¹ * ∑ k : Fin M, ‖Complex.exp (-Complex.I * ↑θ) ^ (k : ℕ)‖ := by
          gcongr; exact norm_sum_le _ _
      _ = (M : ℝ)⁻¹ * (M : ℝ) := by
          congr 1; trans ∑ _k : Fin M, (1 : ℝ)
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_pow, norm_exp_neg_I_mul_ofReal, one_pow]
          · simp
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'

/-- The modulus of `supercellLatticeFactor a M q` never exceeds `1`. -/
theorem norm_supercellLatticeFactor_le_one
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    ‖supercellLatticeFactor a M q‖ ≤ 1 := by
  rw [supercellLatticeFactor_eq_prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    (fun μ _ ↦ norm_supercellAxisFactor_le_one (inner ℝ q (a μ)) M)

/-- Normalized diffracted X-ray intensity per simulation cell for an $M \times M \times M$
periodically replicated supercell with repeat vectors `a`. -/
noncomputable def supercellScatteringIntensity {N : ℕ}
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((M : ℝ) ^ 6)⁻¹ * ‖∑ n : Fin 3 → Fin M,
    electronStructureAmplitude f (fun i ↦ r i + ∑ μ : Fin 3, ((n μ : ℕ) : ℝ) • a μ) q‖ ^ 2

theorem supercellScatteringIntensity_def {N : ℕ}
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    supercellScatteringIntensity a M f r q =
      ((M : ℝ) ^ 6)⁻¹ * ‖∑ n : Fin 3 → Fin M,
        electronStructureAmplitude f
          (fun i ↦ r i + ∑ μ : Fin 3, ((n μ : ℕ) : ℝ) • a μ) q‖ ^ 2 := by
  unfold supercellScatteringIntensity; rfl

/-- The normalized supercell scattering intensity is everywhere nonnegative. -/
theorem supercellScatteringIntensity_nonneg {N : ℕ}
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ supercellScatteringIntensity a M f r q := by
  rw [supercellScatteringIntensity_def]; positivity

/-- Exact Bragg-lattice factorization of the supercell scattering intensity:
$I_M(\bm{q}) = \lvert G_M(\bm{q}) \rvert^2 \, I(\bm{q})$. -/
theorem supercellScatteringIntensity_eq_mul {N : ℕ}
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    supercellScatteringIntensity a M f r q =
      ‖supercellLatticeFactor a M q‖ ^ 2 * scatteringIntensity f r q := by
  have hsum :
      (∑ n : Fin 3 → Fin M,
          electronStructureAmplitude f
            (fun i ↦ r i + ∑ μ : Fin 3, ((n μ : ℕ) : ℝ) • a μ) q) =
        electronStructureAmplitude f r q *
          ∑ n : Fin 3 → Fin M,
            Complex.exp (-Complex.I * ↑(inner ℝ q (∑ μ : Fin 3, ((n μ : ℕ) : ℝ) • a μ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [electronStructureAmplitude_def, electronStructureAmplitude_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_assoc, ← Complex.exp_add, inner_add_right, Complex.ofReal_add, mul_add]
  rw [supercellScatteringIntensity_def, hsum, supercellLatticeFactor_def,
    scatteringIntensity_eq_norm_sq, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    mul_pow, mul_pow]
  ring

/-- On the reciprocal lattice of `a`, `supercellLatticeFactor a M q = 1` for every `M > 0`. -/
theorem supercellLatticeFactor_eq_one_of_mem_reciprocalLattice
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {M : ℕ} (hM : 0 < M)
    {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ reciprocalLattice (Submodule.span ℤ (Set.range a))) :
    supercellLatticeFactor a M q = 1 := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [supercellLatticeFactor_eq_prod]; refine Finset.prod_eq_one fun μ _ ↦ ?_
  obtain ⟨m, hm⟩ := mem_reciprocalLattice_span_basis_iff.mp hq μ
  have hexp : Complex.exp (-Complex.I * ↑(inner ℝ q (a μ))) = 1 := by
    rw [show -Complex.I * ↑(inner ℝ q (a μ)) = ((-m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
      rw [hm]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [supercellAxisFactor, hexp]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hM_ne

/-- On the reciprocal lattice of `a`, replicating the cell $M \times M \times M$ times (`M > 0`)
preserves `scatteringIntensity` identically. -/
theorem supercellScatteringIntensity_eq_of_mem_reciprocalLattice {N : ℕ}
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {M : ℕ} (hM : 0 < M)
    {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ reciprocalLattice (Submodule.span ℤ (Set.range a)))
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    supercellScatteringIntensity a M f r q = scatteringIntensity f r q := by
  rw [supercellScatteringIntensity_eq_mul,
    supercellLatticeFactor_eq_one_of_mem_reciprocalLattice a hM hq, norm_one, one_pow, one_mul]

/-- Exact finite-supercell destructive interference: if `M • q` lies in the reciprocal lattice
of `a` and `q` does not, then `supercellLatticeFactor a M q = 0`. -/
theorem supercellLatticeFactor_eq_zero_of_smul_mem
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    {q : EuclideanSpace ℝ (Fin 3)}
    (hqM : (M : ℝ) • q ∈ reciprocalLattice (Submodule.span ℤ (Set.range a)))
    (hq : q ∉ reciprocalLattice (Submodule.span ℤ (Set.range a))) :
    supercellLatticeFactor a M q = 0 := by
  rw [mem_reciprocalLattice_span_basis_iff] at hq hqM; push Not at hq
  obtain ⟨μ₀, hμ₀⟩ := hq; obtain ⟨k, hk⟩ := hqM μ₀
  rw [supercellLatticeFactor_eq_prod]; refine Finset.prod_eq_zero (Finset.mem_univ μ₀) ?_
  let z : ℂ := Complex.exp (-Complex.I * ↑(inner ℝ q (a μ₀)))
  have hz_ne : z ≠ 1 := fun hz1 ↦ by
    obtain ⟨m, hm⟩ := exists_int_eq_two_pi_mul_of_exp_neg_I_eq_one hz1; exact hμ₀ m hm
  have hzM : z ^ M = 1 := by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; rw [inner_smul_left, RCLike.conj_to_real] at hk
    have harg : (M : ℂ) * (-Complex.I * ↑(inner ℝ q (a μ₀))) =
        ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      calc (M : ℂ) * (-Complex.I * ↑(inner ℝ q (a μ₀)))
          = -Complex.I * ↑((M : ℝ) * inner ℝ q (a μ₀)) := by push_cast; ring
        _ = -Complex.I * ↑(2 * Real.pi * (k : ℝ)) := by rw [hk]
        _ = ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hsum_zero : ∑ j : Fin M, z ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j)]
    have hgeom : (∑ j ∈ Finset.range M, z ^ j) * (z - 1) = 0 := by
      rw [geom_sum_mul, hzM, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)
  rw [supercellAxisFactor, show (∑ j : Fin M, Complex.exp (-Complex.I * ↑(inner ℝ q (a μ₀))) ^
      (j : ℕ)) = ∑ j : Fin M, z ^ (j : ℕ) from rfl, hsum_zero, mul_zero]

/-- Exact finite-supercell off-lattice intensity extinction: if `M • q` lies in the reciprocal
lattice of `a` and `q` does not, then `supercellScatteringIntensity a M f r q = 0`. -/
theorem supercellScatteringIntensity_eq_zero_of_smul_mem {N : ℕ}
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (M : ℕ)
    {q : EuclideanSpace ℝ (Fin 3)}
    (hqM : (M : ℝ) • q ∈ reciprocalLattice (Submodule.span ℤ (Set.range a)))
    (hq : q ∉ reciprocalLattice (Submodule.span ℤ (Set.range a)))
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    supercellScatteringIntensity a M f r q = 0 := by
  rw [supercellScatteringIntensity_eq_mul,
    supercellLatticeFactor_eq_zero_of_smul_mem a M hqM hq, norm_zero, zero_pow two_ne_zero,
    zero_mul]

/-- Thermodynamic-limit destructive interference of `supercellLatticeFactor`: if `q` does not lie
on the reciprocal lattice of `a`, then `supercellLatticeFactor a M q → 0` as `M → ∞`. -/
theorem tendsto_supercellLatticeFactor_of_not_mem
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ reciprocalLattice (Submodule.span ℤ (Set.range a))) :
    Tendsto (fun M : ℕ ↦ supercellLatticeFactor a M q) atTop (nhds 0) := by
  rw [mem_reciprocalLattice_span_basis_iff] at hq; push Not at hq
  obtain ⟨μ₀, hμ₀⟩ := hq
  let z : ℂ := Complex.exp (-Complex.I * ↑(inner ℝ q (a μ₀)))
  have hz_ne : z ≠ 1 := fun hz1 ↦ by
    obtain ⟨m, hm⟩ := exists_int_eq_two_pi_mul_of_exp_neg_I_eq_one hz1; exact hμ₀ m hm
  have hz_sub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  have hbound : ∀ M : ℕ, ‖supercellLatticeFactor a M q‖ ≤ (2 / ‖z - 1‖) * ((M : ℝ)⁻¹) := by
    intro M; rcases eq_or_ne M 0 with rfl | _
    · simp
    · have haxis : ‖supercellAxisFactor (inner ℝ q (a μ₀)) M‖ ≤ (2 / ‖z - 1‖) * (M : ℝ)⁻¹ := by
        have hgeom_norm : ‖∑ j : Fin M, z ^ (j : ℕ)‖ * ‖z - 1‖ ≤ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j), ← norm_mul, geom_sum_mul]
          calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by
              rw [norm_pow, norm_one]; dsimp only [z]
              rw [norm_exp_neg_I_mul_ofReal, one_pow]; norm_num
        rw [supercellAxisFactor, norm_mul, norm_inv, Complex.norm_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hz_sub_pos).mpr hgeom_norm)
          (inv_nonneg.mpr (Nat.cast_nonneg M))
      rw [supercellLatticeFactor_eq_prod, norm_prod]
      calc (∏ μ : Fin 3, ‖supercellAxisFactor (inner ℝ q (a μ)) M‖)
          = ‖supercellAxisFactor (inner ℝ q (a μ₀)) M‖ *
              ∏ μ ∈ Finset.univ.erase μ₀, ‖supercellAxisFactor (inner ℝ q (a μ)) M‖ := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ₀)]
        _ ≤ ‖supercellAxisFactor (inner ℝ q (a μ₀)) M‖ * 1 := by
            gcongr; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
              (fun μ _ ↦ norm_supercellAxisFactor_le_one (inner ℝ q (a μ)) M)
        _ ≤ (2 / ‖z - 1‖) * (M : ℝ)⁻¹ := by rw [mul_one]; exact haxis
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa [mul_zero] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / ‖z - 1‖)

/-- Thermodynamic-limit periodic boundary extinction: for every wavevector `q` not lying on the
reciprocal lattice of `a`, `supercellScatteringIntensity a M f r q → 0` as `M → ∞`. -/
theorem tendsto_supercellScatteringIntensity_of_not_mem {N : ℕ}
    (a : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ reciprocalLattice (Submodule.span ℤ (Set.range a)))
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun M : ℕ ↦ supercellScatteringIntensity a M f r q) atTop (nhds 0) := by
  have heq : (fun M : ℕ ↦ supercellScatteringIntensity a M f r q) =
      fun M : ℕ ↦ ‖supercellLatticeFactor a M q‖ ^ 2 * scatteringIntensity f r q :=
    funext fun M ↦ supercellScatteringIntensity_eq_mul a M f r q
  rw [heq]
  have hnorm : Tendsto (fun M : ℕ ↦ ‖supercellLatticeFactor a M q‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_supercellLatticeFactor_of_not_mem a hq)
  simpa using (hnorm.pow 2).mul_const (scatteringIntensity f r q)

/-- Single-species reduction of `scatteringIntensity`: for `N > 0` atoms sharing form factor `f₀`
at `q`, $I(\bm{q}) = N f_0^2 \tilde{S}(\bm{q})$. -/
theorem scatteringIntensity_eq_mul_pureStructureFactor {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} {f₀ : ℝ}
    (hN : 0 < N) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ i : Fin N, f i q = f₀) :
    scatteringIntensity f r q = (N : ℝ) * f₀ ^ 2 * pureStructureFactor r q := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [scatteringIntensity_eq_norm_sq, electronStructureAmplitude_const r hf,
    pureStructureFactor_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hN_ne]

end Papers.arxiv_2204_13241
