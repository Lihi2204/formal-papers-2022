module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2211_02522.MainDuality
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Linear Programming in Complex Space

This module formalizes Section 4 of `arXiv:2211.02522v1` under standard Lean axioms, applying conic
linear duality to finite-dimensional complex spaces `Fin m → ℂ` and `Fin n → ℂ` as well as
examining the infinite-dimensional sequence space $\ell^2(\mathbb{C})$.

## Main declarations

- `Papers.arxiv_2211_02522.complexRePairing`, `Papers.arxiv_2211_02522.complexMulVecLM`,
  `Papers.arxiv_2211_02522.complexRePairing_mulVec_eq_conjTranspose`: real-part Hermitian
  bilinear pairing on `Fin m → ℂ` and conjugate-transpose adjointness.
- `Papers.arxiv_2211_02522.wedgeGeneratorLM`, `Papers.arxiv_2211_02522.wedgeCone`,
  `Papers.arxiv_2211_02522.coe_wedgeCone_eq_image_nonneg`,
  `Papers.arxiv_2211_02522.isClosed_linearMap_image_wedgeCone`,
  `Papers.arxiv_2211_02522.sectorCone`, `Papers.arxiv_2211_02522.posDualCone_sectorCone_eq`:
  polyhedral complex argument cones, closedness of linear images, and exact dual cone formula
  $S_\alpha^* = S_{(\pi/2)e - \alpha}$.
- `Papers.arxiv_2211_02522.complex_lp_strong_duality`,
  `Papers.arxiv_2211_02522.exists_complex_lp_witness`: Levinson's complex linear programming
  strong duality theorem and a concrete non-real complex witness on $\mathbb{C}^2$.
- `Papers.arxiv_2211_02522.posArgSectorCone`, `Papers.arxiv_2211_02522.negArgSectorCone`,
  `Papers.arxiv_2211_02522.mem_interior_posArgSectorCone_iff`,
  `Papers.arxiv_2211_02522.mem_interior_negArgSectorCone_iff`,
  `Papers.arxiv_2211_02522.mem_frontier_posArgSectorCone_iff`,
  `Papers.arxiv_2211_02522.mem_frontier_negArgSectorCone_iff`,
  `Papers.arxiv_2211_02522.complex_oneSided_F1`,
  `Papers.arxiv_2211_02522.complex_oneSided_F2_F3`,
  `Papers.arxiv_2211_02522.complex_oneSided_strong_duality`,
  `Papers.arxiv_2211_02522.complex_primalOptimalSet_subset_frontier`,
  `Papers.arxiv_2211_02522.complex_dualOptimalSet_subset_frontier`,
  `Papers.arxiv_2211_02522.complexGameCone`: one-sided complex argument cones, exact
  coordinatewise interior and boundary characterizations, strong duality, and complex matrix-game
  cones.
- `Papers.arxiv_2211_02522.interior_lp2_sectorCone_eq_empty`: emptiness of the
  $\ell^2(\mathbb{C})$-norm interior of infinite-dimensional coordinatewise sector cones.

## Source correspondence

- Section 4 pairing, sector cones, and dual cone formula (`arXiv:2211.02522v1`, `main.tex` lines
  374–417): `complexRePairing`, `complexMulVecLM`, `complexRePairing_mulVec_eq_conjTranspose`,
  `wedgeCone`, `sectorCone`, `posDualCone_sectorCone_eq`.
- `Theorem 4.1` (Levinson 1966; `arXiv:2211.02522v1`, `main.tex` lines 418–421):
  `complex_lp_strong_duality`, `exists_complex_lp_witness`.
- One-sided sector cone example, boundary characterizations, complex matrix-game cones, and
  $\ell^2(\mathbb{C})$ discussion (`arXiv:2211.02522v1`, `main.tex` lines 424–448):
  `posArgSectorCone`, `negArgSectorCone`, `mem_interior_posArgSectorCone_iff`,
  `mem_interior_negArgSectorCone_iff`, `mem_frontier_posArgSectorCone_iff`,
  `mem_frontier_negArgSectorCone_iff`, `complex_oneSided_F1`, `complex_oneSided_F2_F3`,
  `complex_oneSided_strong_duality`, `complex_primalOptimalSet_subset_frontier`,
  `complex_dualOptimalSet_subset_frontier`, `complexGameCone`, `interior_lp2_sectorCone_eq_empty`.

## Formalization Notes

- In the infinite-dimensional $\ell^2(\mathbb{C})$ example (`main.tex` lines 440–447), the paper
  states that `(F1)` holds by definition for $S = \{z \in \ell^2(\mathbb{C}) : |\arg z_i| \le
  \alpha_i\}$ with $\alpha_i \in (0, \pi / 2)$. In the $\ell^2(\mathbb{C})$ norm topology, every
  ball around $z \in \ell^2(\mathbb{C})$ contains a coordinate perturbation with negative real
  entry at a large index, so $\mathrm{int}(S) = \emptyset$ (`interior_lp2_sectorCone_eq_empty`).
- In the finite-dimensional one-sided sector discussion (`main.tex` lines 430–431), membership in
  $\mathrm{int}(S)$ for $S = \{z \in \mathbb{C}^m : 0 \le \arg z \le \alpha\}$ requires
  $0 < \arg z_j < \alpha_j$ in *every* coordinate $j$ (`mem_interior_posArgSectorCone_iff`), and
  dually $z \in \partial S$ means $z \in S$ with *at least one* coordinate satisfying
  $\arg z_j = 0$ or $\arg z_j = \alpha_j$ (`mem_frontier_posArgSectorCone_iff`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Complex Matrix Real Set
open scoped Matrix Real

namespace Papers.arxiv_2211_02522

section ComplexPairing

/-- Real-valued symmetric bilinear pairing `Re ⟨z, w⟩ = ∑ i, Re (star (z i) * w i)` on
`Fin m → ℂ`. -/
def complexRePairing (m : ℕ) : LinearMap.BilinForm ℝ (Fin m → ℂ) where
  toFun z :=
    { toFun := fun w ↦ ∑ i : Fin m, (star (z i) * w i).re
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          RingHom.id_apply]
        refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
        ring }
  map_add' z₁ z₂ := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, star_add, add_mul, Complex.add_re,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' r z := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, RingHom.id_apply]
    refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
    ring

@[simp]
lemma complexRePairing_apply (m : ℕ) (z w : Fin m → ℂ) :
    complexRePairing m z w = ∑ i : Fin m, (star (z i) * w i).re := rfl

lemma complexRePairing_apply_eq_re_im (m : ℕ) (z w : Fin m → ℂ) :
    complexRePairing m z w = ∑ i : Fin m, ((z i).re * (w i).re + (z i).im * (w i).im) := by
  rw [complexRePairing_apply]
  refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add]

/-- Symmetry of `complexRePairing`. -/
theorem complexRePairing_isSymm (m : ℕ) : (complexRePairing m).IsSymm :=
  ⟨fun z w ↦ by
    simp only [complexRePairing_apply_eq_re_im]
    exact Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ by ring⟩

/-- Positive-definiteness of `complexRePairing`. -/
theorem complexRePairing_pos_of_ne_zero (m : ℕ) {z : Fin m → ℂ} (hz : z ≠ 0) :
    0 < complexRePairing m z z := by
  rw [complexRePairing_apply_eq_re_im]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (z i).re * (z i).re + (z i).im * (z i).im :=
    fun i _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, z i₀ ≠ 0 := Function.ne_iff.mp hz
  have hpos : 0 < (z i₀).re * (z i₀).re + (z i₀).im * (z i₀).im := by
    by_contra hle
    push Not at hle
    have hre : (z i₀).re = 0 := by nlinarith [sq_nonneg (z i₀).re, sq_nonneg (z i₀).im]
    have him : (z i₀).im = 0 := by nlinarith [sq_nonneg (z i₀).re, sq_nonneg (z i₀).im]
    exact hi₀ (Complex.ext hre him)
  exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- Real linear map `z ↦ A *ᵥ z` induced by a complex matrix `A : Matrix (Fin n) (Fin m) ℂ`. -/
def complexMulVecLM {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    (Fin m → ℂ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun z := A *ᵥ z
  map_add' := Matrix.mulVec_add A
  map_smul' r z := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ ?_
    ring

@[simp]
lemma complexMulVecLM_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (z : Fin m → ℂ) :
    complexMulVecLM A z = A *ᵥ z := rfl

/-- Adjoint identity `Re ⟨A *ᵥ z, w⟩ = Re ⟨z, Aᴴ *ᵥ w⟩` for `complexRePairing`. -/
theorem complexRePairing_mulVec_eq_conjTranspose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    complexRePairing n (complexMulVecLM A z) w =
      complexRePairing m z (complexMulVecLM Aᴴ w) := by
  simp only [complexRePairing_apply, complexMulVecLM_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦
    Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
  ring_nf

end ComplexPairing

section ComplexWedgeCones

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hz
  have habs : |z.im / ‖z‖| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
    nlinarith [sq_abs z.im, sq_nonneg ‖z‖, sq_nonneg z.im]
  rw [abs_lt] at habs
  have hlo : -(π / 2) < z.arg := by
    rw [Complex.arg_of_re_nonneg hz.le, ← Real.arcsin_neg_one]
    exact Real.strictMonoOn_arcsin ⟨le_rfl, by norm_num⟩ ⟨habs.1.le, habs.2.le⟩ habs.1
  have hhi : z.arg < π / 2 := by
    rw [Complex.arg_of_re_nonneg hz.le, ← Real.arcsin_one]
    exact Real.strictMonoOn_arcsin ⟨habs.1.le, habs.2.le⟩ ⟨by norm_num, le_rfl⟩ habs.2
  rw [← Real.arctan_tan hlo hhi, Complex.tan_arg]

private lemma complex_mem_Icc_arg_iff_exists_rays {a b : ℝ} (ha : -(π / 2) < a)
    (hab : a < b) (hb : b < π / 2) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (z : ℂ) :
    (a ≤ z.arg ∧ z.arg ≤ b) ↔
      ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ 0 ≤ r₂ ∧
        z = (r₁ : ℂ) * (↑(Real.cos a) + ↑(Real.sin a) * I) +
            (r₂ : ℂ) * (↑(Real.cos b) + ↑(Real.sin b) * I) := by
  have hcos_a : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨ha, hab.trans hb⟩
  have hcos_b : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨ha.trans hab, hb⟩
  have hsin_ba : 0 < Real.sin (b - a) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith)
  constructor
  · rintro ⟨haz, hzb⟩
    by_cases hz : z = 0
    · subst hz; exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
    · have hz_a : -(π / 2) < z.arg := ha.trans_le haz
      have hz_b : z.arg < π / 2 := hzb.trans_lt hb
      have hcos_z : 0 < Real.cos z.arg := Real.cos_pos_of_mem_Ioo ⟨hz_a, hz_b⟩
      have hz_re : 0 < z.re := by
        rw [← Complex.norm_mul_cos_arg z]
        exact mul_pos (norm_pos_iff.mpr hz) hcos_z
      have htan_a : Real.tan a ≤ z.im / z.re := by
        rw [← Complex.tan_arg z]
        exact strictMonoOn_tan.monotoneOn ⟨ha, hab.trans hb⟩ ⟨hz_a, hz_b⟩ haz
      have htan_b : z.im / z.re ≤ Real.tan b := by
        rw [← Complex.tan_arg z]
        exact strictMonoOn_tan.monotoneOn ⟨hz_a, hz_b⟩ ⟨ha.trans hab, hb⟩ hzb
      rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_a hz_re] at htan_a
      rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hz_re hcos_b] at htan_b
      have htan_a' : z.re * Real.sin a ≤ z.im * Real.cos a := by linarith
      have htan_b' : z.im * Real.cos b ≤ z.re * Real.sin b := by linarith
      set r₁ : ℝ := (z.re * Real.sin b - z.im * Real.cos b) / Real.sin (b - a)
      set r₂ : ℝ := (z.im * Real.cos a - z.re * Real.sin a) / Real.sin (b - a)
      refine ⟨r₁, r₂, div_nonneg (sub_nonneg.mpr htan_b') hsin_ba.le,
        div_nonneg (sub_nonneg.mpr htan_a') hsin_ba.le, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_mul]
        dsimp [r₁, r₂]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsin_ba.ne',
          Real.sin_sub]
        ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, mul_zero]
        dsimp [r₁, r₂]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsin_ba.ne',
          Real.sin_sub]
        ring
  · rintro ⟨r₁, r₂, hr₁, hr₂, rfl⟩
    by_cases hzero : r₁ = 0 ∧ r₂ = 0
    · rcases hzero with ⟨rfl, rfl⟩
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.arg_zero]
      exact ⟨ha0, hb0⟩
    · have hre_eq : ((r₁ : ℂ) * (↑(Real.cos a) + ↑(Real.sin a) * I) +
          (r₂ : ℂ) * (↑(Real.cos b) + ↑(Real.sin b) * I)).re =
          r₁ * Real.cos a + r₂ * Real.cos b := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_mul]
      have him_eq : ((r₁ : ℂ) * (↑(Real.cos a) + ↑(Real.sin a) * I) +
          (r₂ : ℂ) * (↑(Real.cos b) + ↑(Real.sin b) * I)).im =
          r₁ * Real.sin a + r₂ * Real.sin b := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, mul_zero]
      have hre_pos : 0 < ((r₁ : ℂ) * (↑(Real.cos a) + ↑(Real.sin a) * I) +
          (r₂ : ℂ) * (↑(Real.cos b) + ↑(Real.sin b) * I)).re := by
        rw [hre_eq]
        rcases lt_or_eq_of_le hr₁ with h1 | rfl
        · linarith [mul_pos h1 hcos_a, mul_nonneg hr₂ hcos_b.le]
        · rcases lt_or_eq_of_le hr₂ with h2 | rfl
          · linarith [mul_pos h2 hcos_b]
          · exact False.elim (hzero ⟨rfl, rfl⟩)
      rw [arg_eq_arctan_of_re_pos hre_pos]
      have h1 : Real.tan a ≤
          (r₁ * Real.sin a + r₂ * Real.sin b) / (r₁ * Real.cos a + r₂ * Real.cos b) := by
        rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_a (hre_eq ▸ hre_pos)]
        have hdiff : (r₁ * Real.sin a + r₂ * Real.sin b) * Real.cos a -
            Real.sin a * (r₁ * Real.cos a + r₂ * Real.cos b) = r₂ * Real.sin (b - a) := by
          rw [Real.sin_sub]; ring
        linarith [mul_nonneg hr₂ hsin_ba.le]
      have h2 : (r₁ * Real.sin a + r₂ * Real.sin b) / (r₁ * Real.cos a + r₂ * Real.cos b) ≤
          Real.tan b := by
        rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ (hre_eq ▸ hre_pos) hcos_b]
        have hdiff : Real.sin b * (r₁ * Real.cos a + r₂ * Real.cos b) -
            (r₁ * Real.sin a + r₂ * Real.sin b) * Real.cos b = r₁ * Real.sin (b - a) := by
          rw [Real.sin_sub]; ring
        linarith [mul_nonneg hr₁ hsin_ba.le]
      rw [hre_eq, him_eq]
      have ha_le : a ≤ Real.arctan
          ((r₁ * Real.sin a + r₂ * Real.sin b) / (r₁ * Real.cos a + r₂ * Real.cos b)) := by
        have h := Real.arctan_le_arctan_iff.mpr h1
        rwa [Real.arctan_tan ha (hab.trans hb)] at h
      have hle_b : Real.arctan
          ((r₁ * Real.sin a + r₂ * Real.sin b) / (r₁ * Real.cos a + r₂ * Real.cos b)) ≤ b := by
        have h := Real.arctan_le_arctan_iff.mpr h2
        rwa [Real.arctan_tan (ha.trans hab) hb] at h
      exact ⟨ha_le, hle_b⟩

/-- Generator map `G_{lo, hi} : (Fin m × Fin 2 → ℝ) →ₗ[ℝ] (Fin m → ℂ)` mapping the nonnegative
orthant onto the coordinatewise closed wedge cone `{z | ∀ i, lo i ≤ arg (z i) ≤ hi i}`. -/
noncomputable def wedgeGeneratorLM {m : ℕ} (lo hi : Fin m → ℝ) :
    (Fin m × Fin 2 → ℝ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun u i :=
    ((u (i, 0) : ℂ) * (↑(Real.cos (lo i)) + ↑(Real.sin (lo i)) * I) +
     (u (i, 1) : ℂ) * (↑(Real.cos (hi i)) + ↑(Real.sin (hi i)) * I))
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' r u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul, RingHom.id_apply]
    ring

@[simp]
lemma wedgeGeneratorLM_apply {m : ℕ} (lo hi : Fin m → ℝ) (u : Fin m × Fin 2 → ℝ) (i : Fin m) :
    wedgeGeneratorLM lo hi u i =
      (u (i, 0) : ℂ) * (↑(Real.cos (lo i)) + ↑(Real.sin (lo i)) * I) +
      (u (i, 1) : ℂ) * (↑(Real.cos (hi i)) + ↑(Real.sin (hi i)) * I) := rfl

/-- Coordinatewise closed complex argument wedge cone
`{z : Fin m → ℂ | ∀ i, lo i ≤ Complex.arg (z i) ∧ Complex.arg (z i) ≤ hi i}`,
defined as a `PointedCone ℝ (Fin m → ℂ)` whenever `-π / 2 < lo i < hi i < π / 2` and
`lo i ≤ 0 ≤ hi i`. -/
def wedgeCone {m : ℕ} (lo hi : Fin m → ℝ)
    (hlo : ∀ i, -(π / 2) < lo i) (hhi : ∀ i, hi i < π / 2)
    (h0_lo : ∀ i, lo i ≤ 0) (h0_hi : ∀ i, 0 ≤ hi i) :
    PointedCone ℝ (Fin m → ℂ) where
  carrier := {z : Fin m → ℂ | ∀ i, lo i ≤ (z i).arg ∧ (z i).arg ≤ hi i}
  zero_mem' i := by simp [h0_lo i, h0_hi i]
  add_mem' {x y} hx hy i := by
    change lo i ≤ (x i + y i).arg ∧ (x i + y i).arg ≤ hi i
    rcases lt_or_eq_of_le ((h0_lo i).trans (h0_hi i)) with hlt | heq
    · obtain ⟨r₁, r₂, hr₁, hr₂, hx_eq⟩ :=
        (complex_mem_Icc_arg_iff_exists_rays (hlo i) hlt (hhi i) (h0_lo i) (h0_hi i) (x i)).mp
          (hx i)
      obtain ⟨s₁, s₂, hs₁, hs₂, hy_eq⟩ :=
        (complex_mem_Icc_arg_iff_exists_rays (hlo i) hlt (hhi i) (h0_lo i) (h0_hi i) (y i)).mp
          (hy i)
      refine (complex_mem_Icc_arg_iff_exists_rays (hlo i) hlt (hhi i) (h0_lo i) (h0_hi i)
        (x i + y i)).mpr ⟨r₁ + s₁, r₂ + s₂, add_nonneg hr₁ hs₁, add_nonneg hr₂ hs₂, ?_⟩
      rw [hx_eq, hy_eq]
      simp only [Complex.ofReal_add]
      ring
    · have h0 : lo i = 0 := le_antisymm (h0_lo i) (heq ▸ h0_hi i)
      have hhi0 : hi i = 0 := heq.symm.trans h0
      have hx0 : (x i).arg = 0 := le_antisymm (hhi0 ▸ (hx i).2) (h0 ▸ (hx i).1)
      have hy0 : (y i).arg = 0 := le_antisymm (hhi0 ▸ (hy i).2) (h0 ▸ (hy i).1)
      have hx_re : 0 ≤ (x i).re := by
        rw [← Complex.norm_mul_cos_arg (x i), hx0, Real.cos_zero, mul_one]
        exact norm_nonneg _
      have hx_im : (x i).im = 0 := by
        rw [← Complex.norm_mul_sin_arg (x i), hx0, Real.sin_zero, mul_zero]
      have hy_re : 0 ≤ (y i).re := by
        rw [← Complex.norm_mul_cos_arg (y i), hy0, Real.cos_zero, mul_one]
        exact norm_nonneg _
      have hy_im : (y i).im = 0 := by
        rw [← Complex.norm_mul_sin_arg (y i), hy0, Real.sin_zero, mul_zero]
      have hadd_arg : (x i + y i).arg = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨by simp [hx_re, hy_re, add_nonneg], by simp [hx_im, hy_im]⟩
      rw [hadd_arg, h0, hhi0]
      exact ⟨le_rfl, le_rfl⟩
  smul_mem' c {x} hx i := by
    change lo i ≤ ((c.1 : ℂ) * x i).arg ∧ ((c.1 : ℂ) * x i).arg ≤ hi i
    rcases c.2.eq_or_lt with hc0 | hc_pos
    · simp [← hc0, h0_lo i, h0_hi i]
    · rw [Complex.arg_real_mul _ hc_pos]
      exact hx i

lemma wedgeCone_def {m : ℕ} (lo hi : Fin m → ℝ)
    (hlo : ∀ i, -(π / 2) < lo i) (hhi : ∀ i, hi i < π / 2)
    (h0_lo : ∀ i, lo i ≤ 0) (h0_hi : ∀ i, 0 ≤ hi i) :
    (wedgeCone lo hi hlo hhi h0_lo h0_hi : Set (Fin m → ℂ)) =
      {z : Fin m → ℂ | ∀ i, lo i ≤ (z i).arg ∧ (z i).arg ≤ hi i} := rfl

@[simp, grind =]
lemma mem_wedgeCone_iff {m : ℕ} {lo hi : Fin m → ℝ}
    {hlo : ∀ i, -(π / 2) < lo i} {hhi : ∀ i, hi i < π / 2}
    {h0_lo : ∀ i, lo i ≤ 0} {h0_hi : ∀ i, 0 ≤ hi i} {z : Fin m → ℂ} :
    z ∈ wedgeCone lo hi hlo hhi h0_lo h0_hi ↔
      ∀ i, lo i ≤ (z i).arg ∧ (z i).arg ≤ hi i := .rfl

/-- Exact two-ray polyhedral image characterization of `wedgeCone` when `lo i < hi i`. -/
theorem coe_wedgeCone_eq_image_nonneg {m : ℕ} {lo hi : Fin m → ℝ}
    (hlo : ∀ i, -(π / 2) < lo i) (hlt : ∀ i, lo i < hi i) (hhi : ∀ i, hi i < π / 2)
    (h0_lo : ∀ i, lo i ≤ 0) (h0_hi : ∀ i, 0 ≤ hi i) :
    (wedgeCone lo hi hlo hhi h0_lo h0_hi : Set (Fin m → ℂ)) =
      wedgeGeneratorLM lo hi '' {u : Fin m × Fin 2 → ℝ | ∀ p, 0 ≤ u p} := by
  ext z
  simp only [SetLike.mem_coe, mem_wedgeCone_iff, mem_image, mem_ofPred_eq]
  constructor
  · intro hz
    have hex : ∀ i, ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ 0 ≤ r₂ ∧
        z i = (r₁ : ℂ) * (↑(Real.cos (lo i)) + ↑(Real.sin (lo i)) * I) +
              (r₂ : ℂ) * (↑(Real.cos (hi i)) + ↑(Real.sin (hi i)) * I) :=
      fun i ↦ (complex_mem_Icc_arg_iff_exists_rays
        (hlo i) (hlt i) (hhi i) (h0_lo i) (h0_hi i) (z i)).mp (hz i)
    choose r₁ r₂ hr₁ hr₂ hz_eq using hex
    refine ⟨fun p ↦ if p.2 = 0 then r₁ p.1 else r₂ p.1, fun p ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact hr₁ p.1
      · exact hr₂ p.1
    · simp only [wedgeGeneratorLM_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      exact (hz_eq i).symm
  · rintro ⟨u, hu, rfl⟩ i
    exact (complex_mem_Icc_arg_iff_exists_rays
      (hlo i) (hlt i) (hhi i) (h0_lo i) (h0_hi i) _).mpr
      ⟨u (i, 0), u (i, 1), hu (i, 0), hu (i, 1), rfl⟩

/-- Any linear image of `wedgeCone` in a finite-dimensional real normed space is closed. -/
theorem isClosed_linearMap_image_wedgeCone {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {lo hi : Fin m → ℝ} (hlo : ∀ i, -(π / 2) < lo i) (hlt : ∀ i, lo i < hi i)
    (hhi : ∀ i, hi i < π / 2) (h0_lo : ∀ i, lo i ≤ 0) (h0_hi : ∀ i, 0 ≤ hi i)
    (L : (Fin m → ℂ) →ₗ[ℝ] E) :
    IsClosed (L '' (wedgeCone lo hi hlo hhi h0_lo h0_hi : Set (Fin m → ℂ))) := by
  rw [coe_wedgeCone_eq_image_nonneg hlo hlt hhi h0_lo h0_hi, ← Set.image_comp]
  exact LinearMap.isClosed_image_nonneg (L.comp (wedgeGeneratorLM lo hi))

/-- Symmetric complex sector cone `S_α = {z : Fin m → ℂ | ∀ i, |arg (z i)| ≤ α i}` for
`α : Fin m → ℝ` with `0 < α i < π / 2`. -/
def sectorCone {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < π / 2) :
    PointedCone ℝ (Fin m → ℂ) :=
  wedgeCone (-α) α (fun i ↦ neg_lt_neg (hα_lt i)) hα_lt
    (fun i ↦ neg_nonpos.mpr (hα_pos i).le) (fun i ↦ (hα_pos i).le)

lemma sectorCone_def {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < π / 2) :
    sectorCone α hα_pos hα_lt =
      wedgeCone (-α) α (fun i ↦ neg_lt_neg (hα_lt i)) hα_lt
        (fun i ↦ neg_nonpos.mpr (hα_pos i).le) (fun i ↦ (hα_pos i).le) := rfl

@[simp, grind =]
lemma mem_sectorCone_iff {m : ℕ} {α : Fin m → ℝ}
    {hα_pos : ∀ i, 0 < α i} {hα_lt : ∀ i, α i < π / 2} {z : Fin m → ℂ} :
    z ∈ sectorCone α hα_pos hα_lt ↔ ∀ i, |(z i).arg| ≤ α i := by
  simp [sectorCone, abs_le]

/-- Exact positive dual cone of `sectorCone α` under `complexRePairing m`:
`posDualCone (complexRePairing m) (sectorCone α) = sectorCone (fun i ↦ π / 2 - α i)`. -/
theorem posDualCone_sectorCone_eq {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < π / 2) :
    posDualCone (complexRePairing m) (sectorCone α hα_pos hα_lt : Set (Fin m → ℂ)) =
      sectorCone (fun i ↦ π / 2 - α i) (fun i ↦ sub_pos.mpr (hα_lt i))
        (fun i ↦ sub_lt_self (π / 2) (hα_pos i)) := by
  ext w
  simp only [SetLike.mem_coe, mem_posDualCone_iff, mem_sectorCone_iff]
  have himg := coe_wedgeCone_eq_image_nonneg (fun i ↦ neg_lt_neg (hα_lt i))
    (fun i ↦ show -α i < α i by linarith [hα_pos i]) hα_lt
    (fun i ↦ neg_nonpos.mpr (hα_pos i).le) (fun i ↦ (hα_pos i).le)
  have heq : (∀ z, (∀ i, |(z i).arg| ≤ α i) → 0 ≤ complexRePairing m w z) ↔
      ∀ i, |(w i).arg| ≤ π / 2 - α i := by
    have hmem : ∀ z, (∀ i, |(z i).arg| ≤ α i) ↔
        z ∈ wedgeGeneratorLM (fun i ↦ -α i) α '' {u | ∀ p, 0 ≤ u p} := fun z ↦ by
      rw [← himg]
      simp [abs_le]
    have hforall : (∀ z, (∀ i, |(z i).arg| ≤ α i) → 0 ≤ complexRePairing m w z) ↔
        ∀ u, (∀ p, 0 ≤ u p) →
          0 ≤ complexRePairing m w (wedgeGeneratorLM (fun i ↦ -α i) α u) := by
      simp_rw [hmem]
      exact Set.forall_mem_image
    rw [hforall]
    constructor
    · intro hw i
      have hneg : 0 ≤ (star (w i) * (↑(Real.cos (-α i)) + ↑(Real.sin (-α i)) * I)).re := by
        have h := hw (Pi.single (i, (0 : Fin 2)) 1) (fun p ↦ by
          by_cases hp : p = (i, 0) <;> simp [hp])
        have hsum : complexRePairing m w
            (wedgeGeneratorLM (fun i ↦ -α i) α (Pi.single (i, (0 : Fin 2)) 1)) =
            (star (w i) * (↑(Real.cos (-α i)) + ↑(Real.sin (-α i)) * I)).re := by
          rw [complexRePairing_apply]
          refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
          · simp [wedgeGeneratorLM_apply, Prod.mk.injEq, hj]
          · simp [wedgeGeneratorLM_apply]
        rwa [hsum] at h
      have hpos : 0 ≤ (star (w i) * (↑(Real.cos (α i)) + ↑(Real.sin (α i)) * I)).re := by
        have h := hw (Pi.single (i, (1 : Fin 2)) 1) (fun p ↦ by
          by_cases hp : p = (i, 1) <;> simp [hp])
        have hsum : complexRePairing m w
            (wedgeGeneratorLM (fun i ↦ -α i) α (Pi.single (i, (1 : Fin 2)) 1)) =
            (star (w i) * (↑(Real.cos (α i)) + ↑(Real.sin (α i)) * I)).re := by
          rw [complexRePairing_apply]
          refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
          · simp [wedgeGeneratorLM_apply, Prod.mk.injEq, hj]
          · simp [wedgeGeneratorLM_apply]
        rwa [hsum] at h
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one,
        add_zero, neg_zero, Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add] at hneg hpos
      have hcos_pos : 0 < Real.cos (α i) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos i, Real.pi_pos], hα_lt i⟩
      have hsin_pos : 0 < Real.sin (α i) :=
        Real.sin_pos_of_pos_of_lt_pi (hα_pos i) (by linarith [hα_lt i, Real.pi_pos])
      have hre_nonneg : 0 ≤ (w i).re := by nlinarith
      by_cases hwi : w i = 0
      · simp [hwi]; linarith [hα_lt i]
      · have hre_pos : 0 < (w i).re := by
          by_contra hle
          have hre0 : (w i).re = 0 := le_antisymm (not_lt.mp hle) hre_nonneg
          rw [hre0, zero_mul, zero_add, zero_add] at hneg hpos
          have him0 : (w i).im = 0 := by nlinarith
          exact hwi (Complex.ext hre0 him0)
        rw [arg_eq_arctan_of_re_pos hre_pos, abs_le]
        have hlo_d : -(π / 2) < -(π / 2 - α i) := by linarith [hα_pos i]
        have hhi_d : π / 2 - α i < π / 2 := by linarith [hα_pos i]
        have htan_neg : Real.tan (-(π / 2 - α i)) = -(Real.cos (α i) / Real.sin (α i)) := by
          rw [Real.tan_neg, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
        have htan_pos : Real.tan (π / 2 - α i) = Real.cos (α i) / Real.sin (α i) := by
          rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
        have hlo_le : -(π / 2 - α i) ≤ Real.arctan ((w i).im / (w i).re) := by
          have h := Real.arctan_le_arctan_iff.mpr
            (show Real.tan (-(π / 2 - α i)) ≤ (w i).im / (w i).re by
              rw [htan_neg, ← neg_div, div_le_div_iff₀ hsin_pos hre_pos]
              linarith)
          rwa [Real.arctan_tan hlo_d (by linarith [hα_lt i])] at h
        have hhi_le : Real.arctan ((w i).im / (w i).re) ≤ π / 2 - α i := by
          have h := Real.arctan_le_arctan_iff.mpr
            (show (w i).im / (w i).re ≤ Real.tan (π / 2 - α i) by
              rw [htan_pos, div_le_div_iff₀ hre_pos hsin_pos]
              linarith)
          rwa [Real.arctan_tan (by linarith [hα_lt i]) hhi_d] at h
        exact ⟨hlo_le, hhi_le⟩
    · intro hw u hu
      rw [complexRePairing_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hwi := abs_le.mp (hw i)
      have hlo_d : -(π / 2) < -(π / 2 - α i) := by linarith [hα_pos i]
      have hlt_d : -(π / 2 - α i) < π / 2 - α i := by linarith [hα_lt i]
      have hhi_d : π / 2 - α i < π / 2 := by linarith [hα_pos i]
      obtain ⟨s₁, s₂, hs₁, hs₂, hw_eq⟩ :=
        (complex_mem_Icc_arg_iff_exists_rays hlo_d hlt_d hhi_d
          (neg_nonpos.mpr (sub_pos.mpr (hα_lt i)).le) (sub_pos.mpr (hα_lt i)).le (w i)).mp hwi
      simp only [wedgeGeneratorLM_apply]
      rw [hw_eq]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_mul, sub_self,
        Complex.add_im, Complex.mul_im, Complex.neg_im, Real.cos_neg, Real.sin_neg, neg_zero]
      have hsin_nn : 0 ≤ Real.sin (α i) :=
        (Real.sin_pos_of_pos_of_lt_pi (hα_pos i) (by linarith [hα_lt i, Real.pi_pos])).le
      have hcos_nn : 0 ≤ Real.cos (α i) :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos i, Real.pi_pos], hα_lt i⟩).le
      have h1 : 0 ≤ Real.cos (-(π / 2 - α i)) * Real.cos (α i) +
          Real.sin (-(π / 2 - α i)) * (-Real.sin (α i)) := by
        rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
        nlinarith [mul_nonneg hsin_nn hcos_nn]
      have h2 : 0 ≤ Real.cos (-(π / 2 - α i)) * Real.cos (α i) +
          Real.sin (-(π / 2 - α i)) * Real.sin (α i) := by
        rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
        nlinarith [mul_nonneg hsin_nn hcos_nn]
      have h3 : 0 ≤ Real.cos (π / 2 - α i) * Real.cos (α i) +
          Real.sin (π / 2 - α i) * (-Real.sin (α i)) := by
        rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
        nlinarith [mul_nonneg hsin_nn hcos_nn]
      have h4 : 0 ≤ Real.cos (π / 2 - α i) * Real.cos (α i) +
          Real.sin (π / 2 - α i) * Real.sin (α i) := by
        rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
        nlinarith [mul_nonneg hsin_nn hcos_nn]
      have hu0 := hu (i, 0)
      have hu1 := hu (i, 1)
      nlinarith [mul_nonneg hs₁ hu0, mul_nonneg hs₁ hu1, mul_nonneg hs₂ hu0, mul_nonneg hs₂ hu1]
  simpa using heq

end ComplexWedgeCones

section ComplexStrongDuality

/-- Strong duality for finite-dimensional complex linear programming over `sectorCone α` and
`sectorCone β` (`0 < α_i, β_j < π / 2`): if both the primal and dual conic linear programs admit
feasible solutions, then both admit optimal solutions `z_hat` and `w_hat` and `primalVal = dualVal`.
-/
theorem complex_lp_strong_duality {m n : ℕ}
    (α : Fin m → ℝ) (hα_pos : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < π / 2)
    (β : Fin n → ℝ) (hβ_pos : ∀ j, 0 < β j) (hβ_lt : ∀ j, β j < π / 2)
    (A : Matrix (Fin n) (Fin m) ℂ) (b : Fin n → ℂ) (c : Fin m → ℂ)
    (hP : (primalFeasible (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
      (complexRePairing n) (complexMulVecLM A) b).Nonempty)
    (hD : (dualFeasible (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
      (complexRePairing m) (complexMulVecLM Aᴴ) c).Nonempty) :
    primalVal (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM A) b c =
      dualVal (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM Aᴴ) b c ∧
      ∃ z_hat ∈ primalOptimalSet (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM A) b c,
      ∃ w_hat ∈ dualOptimalSet (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM Aᴴ) b c,
        complexRePairing m c z_hat = complexRePairing n w_hat b := by
  let S := sectorCone α hα_pos hα_lt
  let T := sectorCone β hβ_pos hβ_lt
  let G := wedgeGeneratorLM (-α) α
  let H := wedgeGeneratorLM (-β) β
  have hS_img : (S : Set (Fin m → ℂ)) = G '' {u | ∀ p, 0 ≤ u p} :=
    coe_wedgeCone_eq_image_nonneg (fun i ↦ neg_lt_neg (hα_lt i))
      (fun i ↦ by linarith [hα_pos i]) hα_lt
      (fun i ↦ neg_nonpos.mpr (hα_pos i).le) (fun i ↦ (hα_pos i).le)
  have hT_img : (T : Set (Fin n → ℂ)) = H '' {v | ∀ q, 0 ≤ v q} :=
    coe_wedgeCone_eq_image_nonneg (fun j ↦ neg_lt_neg (hβ_lt j))
      (fun j ↦ by linarith [hβ_pos j]) hβ_lt
      (fun j ↦ neg_nonpos.mpr (hβ_pos j).le) (fun j ↦ (hβ_pos j).le)
  let M : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ := Matrix.of fun q p ↦
    complexRePairing n (H (Pi.single q 1)) (complexMulVecLM A (G (Pi.single p 1)))
  let btilde : Fin n × Fin 2 → ℝ := fun q ↦ complexRePairing n (H (Pi.single q 1)) b
  let ctilde : Fin m × Fin 2 → ℝ := fun p ↦ complexRePairing m (G (Pi.single p 1)) c
  have hM_mulVec : ∀ u q, (M *ᵥ u) q = complexRePairing n (H (Pi.single q 1))
      (complexMulVecLM A (G u)) := fun u q ↦ by
    have hu_eq : ∑ p, u p • Pi.single p (1 : ℝ) = u := by
      simpa [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin m × Fin 2)).sum_repr u
    calc (M *ᵥ u) q = ∑ p, M q p * u p := rfl
      _ = ∑ p, u p * complexRePairing n (H (Pi.single q 1))
            (complexMulVecLM A (G (Pi.single p 1))) :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      _ = complexRePairing n (H (Pi.single q 1))
            (complexMulVecLM A (G (∑ p, u p • Pi.single p (1 : ℝ)))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = complexRePairing n (H (Pi.single q 1)) (complexMulVecLM A (G u)) := by rw [hu_eq]
  have hMT_mulVec : ∀ v p, (Mᵀ *ᵥ v) p = complexRePairing m (G (Pi.single p 1))
      (complexMulVecLM Aᴴ (H v)) := fun v p ↦ by
    have hv_eq : ∑ q, v q • Pi.single q (1 : ℝ) = v := by
      simpa [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin n × Fin 2)).sum_repr v
    calc (Mᵀ *ᵥ v) p = ∑ q, M q p * v q := rfl
      _ = ∑ q, v q * complexRePairing m (G (Pi.single p 1))
            (complexMulVecLM Aᴴ (H (Pi.single q 1))) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [M, Matrix.of_apply]
          rw [mul_comm, (complexRePairing_isSymm n).eq, complexRePairing_mulVec_eq_conjTranspose,
            (complexRePairing_isSymm m).eq]
      _ = complexRePairing m (G (Pi.single p 1))
            (complexMulVecLM Aᴴ (H (∑ q, v q • Pi.single q (1 : ℝ)))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = complexRePairing m (G (Pi.single p 1)) (complexMulVecLM Aᴴ (H v)) := by rw [hv_eq]
  have hobj_P : ∀ u, ctilde ⬝ᵥ u = complexRePairing m c (G u) := fun u ↦ by
    have hu_eq : ∑ p, u p • Pi.single p (1 : ℝ) = u := by
      simpa [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin m × Fin 2)).sum_repr u
    calc ctilde ⬝ᵥ u = ∑ p, u p * complexRePairing m c (G (Pi.single p 1)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [mul_comm, (complexRePairing_isSymm m).eq]
      _ = complexRePairing m c (G (∑ p, u p • Pi.single p (1 : ℝ))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = complexRePairing m c (G u) := by rw [hu_eq]
  have hobj_D : ∀ v, btilde ⬝ᵥ v = complexRePairing n (H v) b := fun v ↦ by
    have hv_eq : ∑ q, v q • Pi.single q (1 : ℝ) = v := by
      simpa [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin n × Fin 2)).sum_repr v
    calc btilde ⬝ᵥ v = ∑ q, v q * complexRePairing n (H (Pi.single q 1)) b :=
          Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      _ = complexRePairing n (H (∑ q, v q • Pi.single q (1 : ℝ))) b := by
          simp_rw [(complexRePairing_isSymm n).eq _ b, map_sum, map_smul, smul_eq_mul]
      _ = complexRePairing n (H v) b := by rw [hv_eq]
  have hP_iff : ∀ u, LinearProgramming.IsIneqPrimalFeasible M btilde u ↔
      (∀ p, 0 ≤ u p) ∧ G u ∈ primalFeasible S T (complexRePairing n) (complexMulVecLM A) b := by
    intro u
    rw [LinearProgramming.isIneqPrimalFeasible_iff, mem_primalFeasible_iff,
      and_comm (b := ∀ j, 0 ≤ u j)]
    refine and_congr_right fun hu_nonneg ↦ ?_
    have hGuS : G u ∈ S := by
      rw [← SetLike.mem_coe, hS_img]
      exact ⟨u, hu_nonneg, rfl⟩
    rw [iff_true_intro hGuS, true_and, mem_posDualCone_iff, hT_img, Set.forall_mem_image]
    constructor
    · intro hMu v hv
      have hv_eq : ∑ q, v q • Pi.single q (1 : ℝ) = v := by
        simpa [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin n × Fin 2)).sum_repr v
      have hsum : complexRePairing n (complexMulVecLM A (G u) - b) (H v) =
          ∑ q, v q * ((M *ᵥ u) q - btilde q) := by
        conv_lhs => rw [← hv_eq]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [LinearMap.BilinForm.sub_left, (complexRePairing_isSymm n).eq _ (H (Pi.single q 1)),
          (complexRePairing_isSymm n).eq b, hM_mulVec]
      rw [hsum]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hv q) (sub_nonneg.mpr (hMu q))
    · intro hdual q
      have hq := @hdual (Pi.single q (1 : ℝ)) (fun q' ↦ by by_cases h : q' = q <;> simp [h])
      rw [LinearMap.BilinForm.sub_left, (complexRePairing_isSymm n).eq _ (H (Pi.single q 1)),
        (complexRePairing_isSymm n).eq b] at hq
      rw [hM_mulVec]
      exact sub_nonneg.mp hq
  have hD_iff : ∀ v, LinearProgramming.IsIneqDualFeasible M ctilde v ↔
      (∀ q, 0 ≤ v q) ∧ H v ∈ dualFeasible S T (complexRePairing m) (complexMulVecLM Aᴴ) c := by
    intro v
    rw [LinearProgramming.isIneqDualFeasible_iff, mem_dualFeasible_iff,
      and_comm (b := ∀ i, 0 ≤ v i)]
    refine and_congr_right fun hv_nonneg ↦ ?_
    have hHvT : H v ∈ T := by
      rw [← SetLike.mem_coe, hT_img]
      exact ⟨v, hv_nonneg, rfl⟩
    rw [iff_true_intro hHvT, true_and, mem_posDualCone_iff, hS_img, Set.forall_mem_image]
    constructor
    · intro hMv u hu
      have hu_eq : ∑ p, u p • Pi.single p (1 : ℝ) = u := by
        simpa [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin m × Fin 2)).sum_repr u
      have hsum : complexRePairing m (-complexMulVecLM Aᴴ (H v) + c) (G u) =
          ∑ p, u p * (ctilde p - (Mᵀ *ᵥ v) p) := by
        conv_lhs => rw [← hu_eq]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.neg_left,
          (complexRePairing_isSymm m).eq _ (G (Pi.single p 1)),
          (complexRePairing_isSymm m).eq c, hMT_mulVec]
        ring
      rw [hsum]
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hu p) (sub_nonneg.mpr (hMv p))
    · intro hdual p
      have hp := @hdual (Pi.single p (1 : ℝ)) (fun p' ↦ by by_cases h : p' = p <;> simp [h])
      rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.neg_left,
        (complexRePairing_isSymm m).eq _ (G (Pi.single p 1)),
        (complexRePairing_isSymm m).eq c] at hp
      rw [hMT_mulVec]
      simp only [neg_add_eq_sub] at hp
      exact sub_nonneg.mp hp
  obtain ⟨z₀, hz₀⟩ := hP
  have hz₀_img : z₀ ∈ G '' {u | ∀ p, 0 ≤ u p} := hS_img ▸ hz₀.1
  obtain ⟨u₀, hu₀, rfl⟩ := hz₀_img
  obtain ⟨w₀, hw₀⟩ := hD
  have hw₀_img : w₀ ∈ H '' {v | ∀ q, 0 ≤ v q} := hT_img ▸ hw₀.1
  obtain ⟨v₀, hv₀, rfl⟩ := hw₀_img
  obtain ⟨u_hat, v_hat, hu_opt, hv_opt, hval_eq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      ⟨u₀, (hP_iff u₀).mpr ⟨hu₀, hz₀⟩⟩ ⟨v₀, (hD_iff v₀).mpr ⟨hv₀, hw₀⟩⟩
  have hu_feas := (hP_iff u_hat).mp hu_opt.1
  have hv_feas := (hD_iff v_hat).mp hv_opt.1
  have hz_opt : G u_hat ∈ primalOptimalSet S T (complexRePairing m) (complexRePairing n)
      (complexMulVecLM A) b c := by
    refine ⟨hu_feas.2, fun z' hz' ↦ ?_⟩
    have hz'S : z' ∈ (S : Set (Fin m → ℂ)) := hz'.1
    rw [hS_img] at hz'S
    rcases hz'S with ⟨u', hu', rfl⟩
    rw [← hobj_P u_hat, ← hobj_P u']
    exact hu_opt.2 u' ((hP_iff u').mpr ⟨hu', hz'⟩)
  have hw_opt : H v_hat ∈ dualOptimalSet S T (complexRePairing m) (complexRePairing n)
      (complexMulVecLM Aᴴ) b c := by
    refine ⟨hv_feas.2, fun w' hw' ↦ ?_⟩
    have hw'T : w' ∈ (T : Set (Fin n → ℂ)) := hw'.1
    rw [hT_img] at hw'T
    rcases hw'T with ⟨v', hv', rfl⟩
    rw [← hobj_D v_hat, ← hobj_D v']
    exact hv_opt.2 v' ((hD_iff v').mpr ⟨hv', hw'⟩)
  have hobj_eq : complexRePairing m c (G u_hat) = complexRePairing n (H v_hat) b := by
    rw [← hobj_P u_hat, ← hobj_D v_hat, hval_eq]
  refine ⟨?_, G u_hat, hz_opt, H v_hat, hw_opt, hobj_eq⟩
  rw [primalVal_eq_of_mem_primalOptimalSet (complexRePairing_isSymm m)
      (complexRePairing_isSymm n) hz_opt,
    dualVal_eq_of_mem_dualOptimalSet (complexRePairing_isSymm m)
      (complexRePairing_isSymm n) hw_opt, hobj_eq]

/-- Concrete non-real complex witness on `Fin 2 → ℂ` satisfying all hypotheses of
`complex_lp_strong_duality` (`α = β = π / 4`, `A = 1`, `b = c = 1 + (1 / 2) * I`). -/
theorem exists_complex_lp_witness :
    ∃ (α β : Fin 2 → ℝ) (hα_pos : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < π / 2)
      (hβ_pos : ∀ j, 0 < β j) (hβ_lt : ∀ j, β j < π / 2)
      (A : Matrix (Fin 2) (Fin 2) ℂ) (b c : Fin 2 → ℂ),
      A ≠ 0 ∧ (b 0).im ≠ 0 ∧ (c 0).im ≠ 0 ∧
      (primalFeasible (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
        (complexRePairing 2) (complexMulVecLM A) b).Nonempty ∧
      (dualFeasible (sectorCone α hα_pos hα_lt) (sectorCone β hβ_pos hβ_lt)
        (complexRePairing 2) (complexMulVecLM Aᴴ) c).Nonempty := by
  let α : Fin 2 → ℝ := fun _ ↦ π / 4
  have hα_pos : ∀ i : Fin 2, 0 < α i := fun _ ↦ by dsimp [α]; positivity
  have hα_lt : ∀ i : Fin 2, α i < π / 2 := fun _ ↦ by dsimp [α]; linarith [Real.pi_pos]
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let b : Fin 2 → ℂ := fun _ ↦ 1 + (1 / 2 : ℂ) * I
  have hb_re : ∀ i : Fin 2, (b i).re = 1 := fun _ ↦ by norm_num [b]
  have hb_im : ∀ i : Fin 2, (b i).im = 1 / 2 := fun _ ↦ by norm_num [b]
  have hb_mem : b ∈ sectorCone α hα_pos hα_lt := by
    rw [mem_sectorCone_iff]
    intro i
    have hre_pos : 0 < (b i).re := by rw [hb_re i]; norm_num
    rw [arg_eq_arctan_of_re_pos hre_pos, hb_re i, hb_im i, div_one, abs_le]
    have htan : Real.arctan 1 = π / 4 := by
      rw [← Real.tan_pi_div_four]
      exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlo : -(π / 4) ≤ Real.arctan (-1) := by rw [Real.arctan_neg, htan]
    exact ⟨hlo.trans (Real.arctan_le_arctan_iff.mpr (by norm_num)),
      (Real.arctan_le_arctan_iff.mpr (by norm_num)).trans htan.le⟩
  have hAne : A ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp [A] at h1
  refine ⟨α, α, hα_pos, hα_lt, hα_pos, hα_lt, A, b, b, hAne, by rw [hb_im 0]; norm_num,
    by rw [hb_im 0]; norm_num, ⟨b, hb_mem, ?_⟩, ⟨b, hb_mem, ?_⟩⟩
  · simp [A]
  · simp [A]

end ComplexStrongDuality

section ComplexOneSidedApplications

/-- One-sided nonnegative complex argument cone
`S = {z : Fin m → ℂ | ∀ j, 0 ≤ arg (z j) ∧ arg (z j) ≤ α j}` (`0 < α_j < π / 2`). -/
def posArgSectorCone {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2) :
    PointedCone ℝ (Fin m → ℂ) :=
  wedgeCone 0 α (fun _ ↦ neg_lt_zero.mpr Real.pi_div_two_pos) hα_lt
    (fun _ ↦ le_rfl) (fun j ↦ (hα_pos j).le)

lemma posArgSectorCone_def {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2) :
    posArgSectorCone α hα_pos hα_lt =
      wedgeCone 0 α (fun _ ↦ neg_lt_zero.mpr Real.pi_div_two_pos) hα_lt
        (fun _ ↦ le_rfl) (fun j ↦ (hα_pos j).le) := rfl

@[simp, grind =]
lemma mem_posArgSectorCone_iff {m : ℕ} {α : Fin m → ℝ}
    {hα_pos : ∀ j, 0 < α j} {hα_lt : ∀ j, α j < π / 2} {z : Fin m → ℂ} :
    z ∈ posArgSectorCone α hα_pos hα_lt ↔ ∀ j, 0 ≤ (z j).arg ∧ (z j).arg ≤ α j := .rfl

/-- One-sided nonpositive complex argument cone
`T = {w : Fin n → ℂ | ∀ i, -β i ≤ arg (w i) ∧ arg (w i) ≤ 0}` (`0 < β_i < π / 2`). -/
def negArgSectorCone {n : ℕ} (β : Fin n → ℝ)
    (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2) :
    PointedCone ℝ (Fin n → ℂ) :=
  wedgeCone (-β) 0 (fun i ↦ neg_lt_neg (hβ_lt i)) (fun _ ↦ Real.pi_div_two_pos)
    (fun i ↦ neg_nonpos.mpr (hβ_pos i).le) (fun _ ↦ le_rfl)

lemma negArgSectorCone_def {n : ℕ} (β : Fin n → ℝ)
    (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2) :
    negArgSectorCone β hβ_pos hβ_lt =
      wedgeCone (-β) 0 (fun i ↦ neg_lt_neg (hβ_lt i)) (fun _ ↦ Real.pi_div_two_pos)
        (fun i ↦ neg_nonpos.mpr (hβ_pos i).le) (fun _ ↦ le_rfl) := rfl

@[simp, grind =]
lemma mem_negArgSectorCone_iff {n : ℕ} {β : Fin n → ℝ}
    {hβ_pos : ∀ i, 0 < β i} {hβ_lt : ∀ i, β i < π / 2} {w : Fin n → ℂ} :
    w ∈ negArgSectorCone β hβ_pos hβ_lt ↔ ∀ i, -β i ≤ (w i).arg ∧ (w i).arg ≤ 0 := .rfl

private lemma isClosed_posArgSectorCone {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2) :
    IsClosed (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ)) := by
  have h := isClosed_linearMap_image_wedgeCone (lo := (0 : Fin m → ℝ)) (hi := α)
    (fun _ ↦ neg_lt_zero.mpr Real.pi_div_two_pos) hα_pos hα_lt
    (fun _ ↦ le_rfl) (fun j ↦ (hα_pos j).le) (LinearMap.id (R := ℝ))
  have himg : ((LinearMap.id (R := ℝ)) ''
      (wedgeCone 0 α (fun _ ↦ neg_lt_zero.mpr Real.pi_div_two_pos) hα_lt
        (fun _ ↦ le_rfl) (fun j ↦ (hα_pos j).le) : Set (Fin m → ℂ))) =
      (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ)) := Set.image_id _
  rwa [himg] at h

private lemma isClosed_negArgSectorCone {n : ℕ} (β : Fin n → ℝ)
    (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2) :
    IsClosed (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ)) := by
  have h := isClosed_linearMap_image_wedgeCone (lo := -β) (hi := (0 : Fin n → ℝ))
    (fun i ↦ neg_lt_neg (hβ_lt i)) (fun i ↦ neg_lt_zero.mpr (hβ_pos i))
    (fun _ ↦ Real.pi_div_two_pos) (fun i ↦ neg_nonpos.mpr (hβ_pos i).le)
    (fun _ ↦ le_rfl) (LinearMap.id (R := ℝ))
  have himg : ((LinearMap.id (R := ℝ)) ''
      (wedgeCone (-β) 0 (fun i ↦ neg_lt_neg (hβ_lt i)) (fun _ ↦ Real.pi_div_two_pos)
        (fun i ↦ neg_nonpos.mpr (hβ_pos i).le) (fun _ ↦ le_rfl) : Set (Fin n → ℂ))) =
      (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ)) := Set.image_id _
  rwa [himg] at h

/-- Exact coordinatewise characterization of the topological interior of `posArgSectorCone`:
`z ∈ interior (posArgSectorCone α)` if and only if `0 < arg (z j) < α j` for every coordinate `j`.
-/
theorem mem_interior_posArgSectorCone_iff {m : ℕ} {α : Fin m → ℝ}
    {hα_pos : ∀ j, 0 < α j} {hα_lt : ∀ j, α j < π / 2} {z : Fin m → ℂ} :
    z ∈ interior (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ)) ↔
      ∀ j, 0 < (z j).arg ∧ (z j).arg < α j := by
  constructor
  · intro hz j
    have hzS : 0 ≤ (z j).arg ∧ (z j).arg ≤ α j := (interior_subset hz) j
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hpos : 0 < (z j).arg := by
      rcases hzS.1.eq_or_lt with h0 | hgt
      · exfalso
        have him0 : (z j).im = 0 := by
          rw [← Complex.norm_mul_sin_arg (z j), ← h0, Real.sin_zero, mul_zero]
        let z₁ : Fin m → ℂ := Function.update z j (z j - (δ : ℂ) * I)
        have hdist : dist z₁ z < ε := by
          rw [dist_eq_norm]
          refine (pi_norm_le_iff_of_nonneg hδ.le).mpr (fun k ↦ ?_) |>.trans_lt (half_lt_self hε)
          by_cases hkj : k = j
          · subst hkj
            simp [z₁, Complex.norm_real, abs_of_pos hδ]
          · simp [z₁, hkj, hδ.le]
        have hz₁_arg : 0 ≤ (z₁ j).arg := ((interior_subset (hball hdist)) j).1
        have hsin_nn : 0 ≤ Real.sin (z₁ j).arg :=
          Real.sin_nonneg_of_nonneg_of_le_pi hz₁_arg (Complex.arg_le_pi _)
        have him_nn : 0 ≤ (z₁ j).im := by
          rw [← Complex.norm_mul_sin_arg (z₁ j)]
          exact mul_nonneg (norm_nonneg _) hsin_nn
        have him_eq : (z₁ j).im = -δ := by simp [z₁, him0]
        linarith
      · exact hgt
    refine ⟨hpos, ?_⟩
    rcases hzS.2.lt_or_eq with hlt | hα_eq
    · exact hlt
    · exfalso
      have hzj_ne : z j ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hcos_pos : 0 < Real.cos (z j).arg :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hpos], hzS.2.trans_lt (hα_lt j)⟩
      have hre_pos : 0 < (z j).re := by
        rw [← Complex.norm_mul_cos_arg (z j)]
        exact mul_pos (norm_pos_iff.mpr hzj_ne) hcos_pos
      let z₂ : Fin m → ℂ := Function.update z j (z j + (δ : ℂ) * I)
      have hdist : dist z₂ z < ε := by
        rw [dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg hδ.le).mpr (fun k ↦ ?_) |>.trans_lt (half_lt_self hε)
        by_cases hkj : k = j
        · subst hkj
          simp [z₂, Complex.norm_real, abs_of_pos hδ]
        · simp [z₂, hkj, hδ.le]
      have hz₂_arg : (z₂ j).arg ≤ α j := ((interior_subset (hball hdist)) j).2
      have hz₂_re : (z₂ j).re = (z j).re := by simp [z₂]
      have hz₂_im : (z₂ j).im = (z j).im + δ := by simp [z₂]
      have hlt_arg : (z j).arg < (z₂ j).arg := by
        rw [arg_eq_arctan_of_re_pos hre_pos, arg_eq_arctan_of_re_pos (hz₂_re ▸ hre_pos),
          hz₂_re, hz₂_im]
        exact not_le.mp fun hle ↦ not_lt_of_ge (Real.arctan_le_arctan_iff.mp hle)
          (div_lt_div_of_pos_right (by linarith) hre_pos)
      linarith
  · intro hz
    let U : Set (Fin m → ℂ) :=
      ⋂ j : Fin m, {w : Fin m → ℂ |
        0 < (w j).re ∧ 0 < (w j).im ∧ (w j).im < (w j).re * Real.tan (α j)}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))).inter
        ((isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply j))).inter
          (isOpen_lt (Complex.continuous_im.comp (continuous_apply j))
            ((Complex.continuous_re.comp (continuous_apply j)).mul continuous_const)))
    have hU_sub : U ⊆ (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ)) := by
      intro w hw j
      obtain ⟨hre, him, htan⟩ := Set.mem_iInter.mp hw j
      rw [arg_eq_arctan_of_re_pos hre]
      refine ⟨Real.arctan_nonneg.mpr (div_nonneg him.le hre.le), ?_⟩
      have h := Real.arctan_le_arctan_iff.mpr
        (show (w j).im / (w j).re ≤ Real.tan (α j) from
          (div_le_iff₀ hre).mpr (by linarith [htan]))
      rwa [Real.arctan_tan (by linarith [hα_pos j, Real.pi_pos]) (hα_lt j)] at h
    refine interior_maximal hU_sub hU_open (Set.mem_iInter.mpr fun j ↦ ?_)
    have hzj_ne : z j ≠ 0 := fun h0 ↦ by have := (hz j).1; simp [h0] at this
    have hnorm_pos : 0 < ‖z j‖ := norm_pos_iff.mpr hzj_ne
    have hcos_pos : 0 < Real.cos (z j).arg :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (hz j).1], (hz j).2.trans (hα_lt j)⟩
    have hsin_pos : 0 < Real.sin (z j).arg :=
      Real.sin_pos_of_pos_of_lt_pi (hz j).1
        ((hz j).2.trans ((hα_lt j).trans (half_lt_self Real.pi_pos)))
    have hre_pos : 0 < (z j).re := by
      rw [← Complex.norm_mul_cos_arg (z j)]; exact mul_pos hnorm_pos hcos_pos
    have him_pos : 0 < (z j).im := by
      rw [← Complex.norm_mul_sin_arg (z j)]; exact mul_pos hnorm_pos hsin_pos
    have htan_lt : Real.tan (z j).arg < Real.tan (α j) :=
      strictMonoOn_tan ⟨by linarith [Real.pi_pos, (hz j).1], (hz j).2.trans (hα_lt j)⟩
        ⟨by linarith [Real.pi_pos, hα_pos j], hα_lt j⟩ (hz j).2
    rw [Complex.tan_arg, div_lt_iff₀ hre_pos] at htan_lt
    exact ⟨hre_pos, him_pos, by linarith⟩

/-- Exact coordinatewise characterization of the topological boundary of `posArgSectorCone`:
`z ∈ frontier (posArgSectorCone α)` if and only if `z ∈ posArgSectorCone α` and at least one
coordinate `j` satisfies `arg (z j) = 0` or `arg (z j) = α j`. -/
theorem mem_frontier_posArgSectorCone_iff {m : ℕ} {α : Fin m → ℝ}
    {hα_pos : ∀ j, 0 < α j} {hα_lt : ∀ j, α j < π / 2} {z : Fin m → ℂ} :
    z ∈ frontier (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ)) ↔
      z ∈ posArgSectorCone α hα_pos hα_lt ∧ ∃ j, (z j).arg = 0 ∨ (z j).arg = α j := by
  rw [(isClosed_posArgSectorCone α hα_pos hα_lt).frontier_eq, Set.mem_sdiff,
    SetLike.mem_coe, mem_interior_posArgSectorCone_iff]
  refine and_congr_right fun hz ↦ ?_
  push Not
  refine exists_congr fun j ↦ ?_
  have hzj := hz j
  constructor
  · intro h
    by_cases h0 : (z j).arg = 0
    · exact Or.inl h0
    · exact Or.inr (le_antisymm hzj.2 (h (lt_of_le_of_ne hzj.1 (Ne.symm h0))))
  · rintro (h0 | hαj) hgt
    · linarith
    · linarith

/-- Exact coordinatewise characterization of the topological interior of `negArgSectorCone`:
`w ∈ interior (negArgSectorCone β)` if and only if `-β i < arg (w i) < 0` for every coordinate `i`.
-/
theorem mem_interior_negArgSectorCone_iff {n : ℕ} {β : Fin n → ℝ}
    {hβ_pos : ∀ i, 0 < β i} {hβ_lt : ∀ i, β i < π / 2} {w : Fin n → ℂ} :
    w ∈ interior (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ)) ↔
      ∀ i, -β i < (w i).arg ∧ (w i).arg < 0 := by
  constructor
  · intro hw i
    have hwT : -β i ≤ (w i).arg ∧ (w i).arg ≤ 0 := (interior_subset hw) i
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hneg : (w i).arg < 0 := by
      rcases hwT.2.lt_or_eq with hlt | h0
      · exact hlt
      · exfalso
        have him0 : (w i).im = 0 := by
          rw [← Complex.norm_mul_sin_arg (w i), h0, Real.sin_zero, mul_zero]
        let w₁ : Fin n → ℂ := Function.update w i (w i + (δ : ℂ) * I)
        have hdist : dist w₁ w < ε := by
          rw [dist_eq_norm]
          refine (pi_norm_le_iff_of_nonneg hδ.le).mpr (fun k ↦ ?_) |>.trans_lt (half_lt_self hε)
          by_cases hki : k = i
          · subst hki
            simp [w₁, Complex.norm_real, abs_of_pos hδ]
          · simp [w₁, hki, hδ.le]
        have hw₁_lo : -β i ≤ (w₁ i).arg := ((interior_subset (hball hdist)) i).1
        have hw₁_hi : (w₁ i).arg ≤ 0 := ((interior_subset (hball hdist)) i).2
        have hsin_nn : 0 ≤ Real.sin (-(w₁ i).arg) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hw₁_hi)
            (by linarith [hw₁_lo, hβ_lt i, Real.pi_pos])
        have him_np : (w₁ i).im ≤ 0 := by
          rw [← Complex.norm_mul_sin_arg (w₁ i)]
          have hsin_np : Real.sin (w₁ i).arg ≤ 0 := by
            have := Real.sin_neg (w₁ i).arg; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin_np
        have him_eq : (w₁ i).im = δ := by simp [w₁, him0]
        linarith
    refine ⟨?_, hneg⟩
    rcases hwT.1.eq_or_lt with hβ_eq | hgt
    · exfalso
      have hwi_ne : w i ≠ 0 := fun h0 ↦ by simp [h0] at hneg
      have hcos_pos : 0 < Real.cos (w i).arg :=
        Real.cos_pos_of_mem_Ioo ⟨(neg_lt_neg (hβ_lt i)).trans_le hwT.1,
          hneg.trans Real.pi_div_two_pos⟩
      have hre_pos : 0 < (w i).re := by
        rw [← Complex.norm_mul_cos_arg (w i)]
        exact mul_pos (norm_pos_iff.mpr hwi_ne) hcos_pos
      let w₂ : Fin n → ℂ := Function.update w i (w i - (δ : ℂ) * I)
      have hdist : dist w₂ w < ε := by
        rw [dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg hδ.le).mpr (fun k ↦ ?_) |>.trans_lt (half_lt_self hε)
        by_cases hki : k = i
        · subst hki
          simp [w₂, Complex.norm_real, abs_of_pos hδ]
        · simp [w₂, hki, hδ.le]
      have hw₂_arg : -β i ≤ (w₂ i).arg := ((interior_subset (hball hdist)) i).1
      have hw₂_re : (w₂ i).re = (w i).re := by simp [w₂]
      have hw₂_im : (w₂ i).im = (w i).im - δ := by simp [w₂]
      have hlt_arg : (w₂ i).arg < (w i).arg := by
        rw [arg_eq_arctan_of_re_pos (hw₂_re ▸ hre_pos), arg_eq_arctan_of_re_pos hre_pos,
          hw₂_re, hw₂_im]
        exact not_le.mp fun hle ↦ not_lt_of_ge (Real.arctan_le_arctan_iff.mp hle)
          (div_lt_div_of_pos_right (by linarith) hre_pos)
      linarith
    · exact hgt
  · intro hw
    let V : Set (Fin n → ℂ) :=
      ⋂ i : Fin n, {u : Fin n → ℂ |
        0 < (u i).re ∧ -((u i).re * Real.tan (β i)) < (u i).im ∧ (u i).im < 0}
    have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))).inter
        ((isOpen_lt ((Complex.continuous_re.comp (continuous_apply i)).mul continuous_const |>.neg)
          (Complex.continuous_im.comp (continuous_apply i))).inter
          (isOpen_lt (Complex.continuous_im.comp (continuous_apply i)) continuous_const))
    have hV_sub : V ⊆ (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ)) := by
      intro u hu i
      obtain ⟨hre, htan, him⟩ := Set.mem_iInter.mp hu i
      change -β i ≤ (u i).arg ∧ (u i).arg ≤ 0
      rw [arg_eq_arctan_of_re_pos hre]
      refine ⟨?_, Real.arctan_le_zero.mpr (div_nonpos_of_nonpos_of_nonneg him.le hre.le)⟩
      have h := Real.arctan_le_arctan_iff.mpr
        (show Real.tan (-β i) ≤ (u i).im / (u i).re by
          rw [Real.tan_neg, le_div_iff₀ hre]; linarith)
      rwa [Real.arctan_tan (neg_lt_neg (hβ_lt i)) (by linarith [hβ_pos i, Real.pi_pos])] at h
    refine interior_maximal hV_sub hV_open (Set.mem_iInter.mpr fun i ↦ ?_)
    have hwi_ne : w i ≠ 0 := fun h0 ↦ by have := (hw i).2; simp [h0] at this
    have hnorm_pos : 0 < ‖w i‖ := norm_pos_iff.mpr hwi_ne
    have hcos_pos : 0 < Real.cos (w i).arg :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_neg (hβ_lt i)).trans (hw i).1,
        (hw i).2.trans Real.pi_div_two_pos⟩
    have hsin_pos : 0 < Real.sin (-(w i).arg) :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (hw i).2)
        (by linarith [(hw i).1, hβ_lt i, Real.pi_pos])
    have hre_pos : 0 < (w i).re := by
      rw [← Complex.norm_mul_cos_arg (w i)]; exact mul_pos hnorm_pos hcos_pos
    have him_neg : (w i).im < 0 := by
      rw [← Complex.norm_mul_sin_arg (w i)]
      have hsin_neg : Real.sin (w i).arg < 0 := by
        have := Real.sin_neg (w i).arg; linarith
      exact mul_neg_of_pos_of_neg hnorm_pos hsin_neg
    have htan_gt : Real.tan (-β i) < Real.tan (w i).arg :=
      strictMonoOn_tan ⟨neg_lt_neg (hβ_lt i), by linarith [hβ_pos i, Real.pi_pos]⟩
        ⟨(neg_lt_neg (hβ_lt i)).trans (hw i).1, (hw i).2.trans Real.pi_div_two_pos⟩ (hw i).1
    rw [Real.tan_neg, Complex.tan_arg, lt_div_iff₀ hre_pos] at htan_gt
    exact ⟨hre_pos, by linarith, him_neg⟩

/-- Exact coordinatewise characterization of the topological boundary of `negArgSectorCone`:
`w ∈ frontier (negArgSectorCone β)` if and only if `w ∈ negArgSectorCone β` and at least one
coordinate `i` satisfies `arg (w i) = -β i` or `arg (w i) = 0`. -/
theorem mem_frontier_negArgSectorCone_iff {n : ℕ} {β : Fin n → ℝ}
    {hβ_pos : ∀ i, 0 < β i} {hβ_lt : ∀ i, β i < π / 2} {w : Fin n → ℂ} :
    w ∈ frontier (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ)) ↔
      w ∈ negArgSectorCone β hβ_pos hβ_lt ∧ ∃ i, (w i).arg = -β i ∨ (w i).arg = 0 := by
  rw [(isClosed_negArgSectorCone β hβ_pos hβ_lt).frontier_eq, Set.mem_sdiff,
    SetLike.mem_coe, mem_interior_negArgSectorCone_iff]
  refine and_congr_right fun hw ↦ ?_
  push Not
  refine exists_congr fun i ↦ ?_
  have hwi := hw i
  constructor
  · intro h
    by_cases hβi : (w i).arg = -β i
    · exact Or.inl hβi
    · exact Or.inr (le_antisymm hwi.2 (h (lt_of_le_of_ne hwi.1 (Ne.symm hβi))))
  · rintro (hβi | h0) hgt
    · linarith
    · linarith

/-- Both `posArgSectorCone α` and `negArgSectorCone β` (`0 < α_j, β_i < π / 2`) have nonempty
topological interior. -/
theorem complex_oneSided_F1 {m n : ℕ}
    (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2)
    (β : Fin n → ℝ) (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2) :
    IsSolidConePair (posArgSectorCone α hα_pos hα_lt) (negArgSectorCone β hβ_pos hβ_lt) := by
  refine ⟨⟨fun j ↦ 1 + (Real.tan (α j / 2) : ℂ) * I, mem_interior_posArgSectorCone_iff.mpr ?_⟩,
    ⟨fun i ↦ 1 - (Real.tan (β i / 2) : ℂ) * I, mem_interior_negArgSectorCone_iff.mpr ?_⟩⟩
  · intro j
    have hre : (1 + (Real.tan (α j / 2) : ℂ) * I).re = 1 := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
    have him : (1 + (Real.tan (α j / 2) : ℂ) * I).im = Real.tan (α j / 2) := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
    rw [arg_eq_arctan_of_re_pos (by rw [hre]; norm_num), hre, him, div_one,
      Real.arctan_tan (by linarith [hα_pos j, Real.pi_pos]) (by linarith [hα_lt j, hα_pos j])]
    exact ⟨half_pos (hα_pos j), half_lt_self (hα_pos j)⟩
  · intro i
    have hre : (1 - (Real.tan (β i / 2) : ℂ) * I).re = 1 := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
    have him : (1 - (Real.tan (β i / 2) : ℂ) * I).im = -Real.tan (β i / 2) := by
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_sub]
    rw [arg_eq_arctan_of_re_pos (by rw [hre]; norm_num), hre, him, div_one, ← Real.tan_neg,
      Real.arctan_tan (by linarith [hβ_lt i, hβ_pos i]) (by linarith [hβ_pos i, Real.pi_pos])]
    exact ⟨neg_lt_neg (half_lt_self (hβ_pos i)), neg_lt_zero.mpr (half_pos (hβ_pos i))⟩

/-- Every nonempty closed set `C` in a finite-dimensional real inner product space attains its
minimum squared distance to any point `b`. -/
private lemma exists_min_norm_sq_sub_of_isClosed {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsClosed C) (hne : C.Nonempty) (b : E) :
    ∃ z₀ ∈ (fun x ↦ x - b) '' C, ∀ z ∈ (fun x ↦ x - b) '' C,
      @inner ℝ E _ z₀ z₀ ≤ @inner ℝ E _ z z := by
  obtain ⟨y₁, hy₁C⟩ := hne
  let R : ℝ := ‖y₁ - b‖
  let K : Set E := Metric.closedBall b R ∩ C
  have hK_cpct : IsCompact K := (isCompact_closedBall b R).inter_right hC
  have hy₁K : y₁ ∈ K := ⟨by simp [R, dist_eq_norm], hy₁C⟩
  have hcont : ContinuousOn (fun y : E ↦ ‖y - b‖ ^ 2) K :=
    (continuous_norm.comp (continuous_id.sub continuous_const) |>.pow 2).continuousOn
  obtain ⟨y₀, hy₀K, hy₀_min⟩ := hK_cpct.exists_isMinOn ⟨y₁, hy₁K⟩ hcont
  refine ⟨y₀ - b, ⟨y₀, hy₀K.2, rfl⟩, ?_⟩
  rintro _ ⟨y, hyC, rfl⟩
  simp only [real_inner_self_eq_norm_sq]
  by_cases hyR : ‖y - b‖ ≤ R
  · exact hy₀_min ⟨by simpa [dist_eq_norm] using hyR, hyC⟩
  · push Not at hyR
    have hy₀R : ‖y₀ - b‖ ≤ R := by simpa [dist_eq_norm] using hy₀K.1
    exact (pow_le_pow_left₀ (norm_nonneg _) hy₀R 2).trans
      (pow_le_pow_left₀ (norm_nonneg _) hyR.le 2)

/-- Positive-definiteness and minimum attainment of `complexRePairing` on the shifted cone images of
`posArgSectorCone α` and `negArgSectorCone β` for any complex matrix `A` and vectors `b, c`. -/
theorem complex_oneSided_F2_F3 {m n : ℕ}
    (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2)
    (β : Fin n → ℝ) (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2)
    (A : Matrix (Fin n) (Fin m) ℂ) (b : Fin n → ℂ) (c : Fin m → ℂ) :
    IsBilinPosDefOn (complexRePairing n)
        (coneImageShift (complexMulVecLM A) (posArgSectorCone α hα_pos hα_lt : Set _) b) ∧
      IsBilinPosDefOn (complexRePairing m)
        (coneImageShift (complexMulVecLM Aᴴ) (negArgSectorCone β hβ_pos hβ_lt : Set _) c) ∧
      AttainsMinBilinOn (complexRePairing n)
        (coneImageShift (complexMulVecLM A) (posArgSectorCone α hα_pos hα_lt : Set _) b) ∧
      AttainsMinBilinOn (complexRePairing m)
        (coneImageShift (complexMulVecLM Aᴴ) (negArgSectorCone β hβ_pos hβ_lt : Set _) c) := by
  refine ⟨fun z _ hz ↦ complexRePairing_pos_of_ne_zero n hz,
    fun w _ hw ↦ complexRePairing_pos_of_ne_zero m hw, ?_, ?_⟩
  · have hclosed : IsClosed (complexMulVecLM A ''
        (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ))) :=
      isClosed_linearMap_image_wedgeCone (fun _ ↦ neg_lt_zero.mpr Real.pi_div_two_pos)
        hα_pos hα_lt (fun _ ↦ le_rfl) (fun j ↦ (hα_pos j).le) (complexMulVecLM A)
    let e : (Fin n → ℂ) ≃L[ℝ] WithLp 2 (Fin n → ℂ) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toContinuousLinearEquiv
    have he_closed : IsClosed (e '' (complexMulVecLM A ''
        (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ)))) :=
      e.toHomeomorph.isClosed_image.mpr hclosed
    obtain ⟨z₀, ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩, hz₀⟩ :=
      exists_min_norm_sq_sub_of_isClosed he_closed
        ⟨e 0, ⟨0, ⟨0, (posArgSectorCone α hα_pos hα_lt).zero_mem, by simp⟩, rfl⟩⟩ (e b)
    obtain ⟨x₀, hx₀, rfl⟩ := hy₀
    refine ⟨complexMulVecLM A x₀ - b, ⟨x₀, hx₀, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle := hz₀ (e (complexMulVecLM A x) - e b)
      ⟨e (complexMulVecLM A x), ⟨complexMulVecLM A x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    have hnorm : ∀ u : Fin n → ℂ, @inner ℝ (WithLp 2 (Fin n → ℂ)) _ (e u) (e u) =
        complexRePairing n u u := fun u ↦ by
      rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, complexRePairing_apply_eq_re_im]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
      have heui : (e u).ofLp i = u i := rfl
      rw [heui, ← sq, Complex.sq_norm, Complex.normSq_apply]
      ring
    simpa only [← map_sub, hnorm] using hle
  · have hclosed : IsClosed (complexMulVecLM Aᴴ ''
        (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ))) :=
      isClosed_linearMap_image_wedgeCone (fun i ↦ neg_lt_neg (hβ_lt i))
        (fun i ↦ neg_lt_zero.mpr (hβ_pos i)) (fun _ ↦ Real.pi_div_two_pos)
        (fun i ↦ neg_nonpos.mpr (hβ_pos i).le) (fun _ ↦ le_rfl) (complexMulVecLM Aᴴ)
    let e : (Fin m → ℂ) ≃L[ℝ] WithLp 2 (Fin m → ℂ) :=
      (WithLp.linearEquiv 2 ℝ (Fin m → ℂ)).symm.toContinuousLinearEquiv
    have he_closed : IsClosed (e '' (complexMulVecLM Aᴴ ''
        (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ)))) :=
      e.toHomeomorph.isClosed_image.mpr hclosed
    obtain ⟨w₀, ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩, hw₀⟩ :=
      exists_min_norm_sq_sub_of_isClosed he_closed
        ⟨e 0, ⟨0, ⟨0, (negArgSectorCone β hβ_pos hβ_lt).zero_mem, by simp⟩, rfl⟩⟩ (e c)
    obtain ⟨x₀, hx₀, rfl⟩ := hy₀
    refine ⟨complexMulVecLM Aᴴ x₀ - c, ⟨x₀, hx₀, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle := hw₀ (e (complexMulVecLM Aᴴ x) - e c)
      ⟨e (complexMulVecLM Aᴴ x), ⟨complexMulVecLM Aᴴ x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    have hnorm : ∀ u : Fin m → ℂ, @inner ℝ (WithLp 2 (Fin m → ℂ)) _ (e u) (e u) =
        complexRePairing m u u := fun u ↦ by
      rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, complexRePairing_apply_eq_re_im]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ ?_
      have heuj : (e u).ofLp j = u j := rfl
      rw [heuj, ← sq, Complex.sq_norm, Complex.normSq_apply]
      ring
    simpa only [← map_sub, hnorm] using hle

/-- Strong duality and linear system solvability from interior optimal solutions for the one-sided
complex argument cones `posArgSectorCone α` and `negArgSectorCone β`. -/
theorem complex_oneSided_strong_duality {m n : ℕ}
    (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2)
    (β : Fin n → ℝ) (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2)
    (A : Matrix (Fin n) (Fin m) ℂ) (b : Fin n → ℂ) (c : Fin m → ℂ)
    (hP : (primalOptimalSet (posArgSectorCone α hα_pos hα_lt) (negArgSectorCone β hβ_pos hβ_lt)
      (complexRePairing m) (complexRePairing n) (complexMulVecLM A) b c ∩
      interior (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ))).Nonempty)
    (hD : (dualOptimalSet (posArgSectorCone α hα_pos hα_lt) (negArgSectorCone β hβ_pos hβ_lt)
      (complexRePairing m) (complexRePairing n) (complexMulVecLM Aᴴ) b c ∩
      interior (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ))).Nonempty) :
    primalVal (posArgSectorCone α hα_pos hα_lt) (negArgSectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM A) b c =
      dualVal (posArgSectorCone α hα_pos hα_lt) (negArgSectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM Aᴴ) b c ∧
      ∃ z_hat ∈ primalOptimalSet (posArgSectorCone α hα_pos hα_lt)
        (negArgSectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM A) b c,
      ∃ w_hat ∈ dualOptimalSet (posArgSectorCone α hα_pos hα_lt)
        (negArgSectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM Aᴴ) b c,
        A *ᵥ z_hat = b ∧ Aᴴ *ᵥ w_hat = c := by
  obtain ⟨hF2Y, hF2X, hF3Y, hF3X⟩ := complex_oneSided_F2_F3 α hα_pos hα_lt β hβ_pos hβ_lt A b c
  exact strong_duality_of_interior_optimal (complexRePairing_isSymm m) (complexRePairing_isSymm n)
    (complexRePairing_mulVec_eq_conjTranspose A) hF2Y hF2X hF3Y hF3X hP hD

/-- Boundary characterization for one-sided complex linear programs: if `Aᴴ *ᵥ y = c` has no
solution in `negArgSectorCone β`, then every primal optimal solution lies on the topological
boundary `frontier (posArgSectorCone α)`. -/
theorem complex_primalOptimalSet_subset_frontier {m n : ℕ}
    (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2)
    (β : Fin n → ℝ) (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2)
    (A : Matrix (Fin n) (Fin m) ℂ) (b : Fin n → ℂ) (c : Fin m → ℂ)
    (hno : ¬ ∃ y ∈ negArgSectorCone β hβ_pos hβ_lt, Aᴴ *ᵥ y = c) :
    primalOptimalSet (posArgSectorCone α hα_pos hα_lt) (negArgSectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM A) b c ⊆
      frontier (posArgSectorCone α hα_pos hα_lt : Set (Fin m → ℂ)) := by
  obtain ⟨_, hF2X, _, hF3X⟩ := complex_oneSided_F2_F3 α hα_pos hα_lt β hβ_pos hβ_lt A b c
  exact primalOptimalSet_subset_frontier_of_not_exists_eq
    (complexRePairing_isSymm m) (complexRePairing_isSymm n)
    (complexRePairing_mulVec_eq_conjTranspose A) hF2X hF3X hno

/-- Dual boundary characterization for one-sided complex linear programs: if `A *ᵥ z = b` has no
solution in `posArgSectorCone α`, then every dual optimal solution lies on the topological boundary
`frontier (negArgSectorCone β)`. -/
theorem complex_dualOptimalSet_subset_frontier {m n : ℕ}
    (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < π / 2)
    (β : Fin n → ℝ) (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < π / 2)
    (A : Matrix (Fin n) (Fin m) ℂ) (b : Fin n → ℂ) (c : Fin m → ℂ)
    (hno : ¬ ∃ z ∈ posArgSectorCone α hα_pos hα_lt, A *ᵥ z = b) :
    dualOptimalSet (posArgSectorCone α hα_pos hα_lt) (negArgSectorCone β hβ_pos hβ_lt)
        (complexRePairing m) (complexRePairing n) (complexMulVecLM Aᴴ) b c ⊆
      frontier (negArgSectorCone β hβ_pos hβ_lt : Set (Fin n → ℂ)) := by
  obtain ⟨hF2Y, _, hF3Y, _⟩ := complex_oneSided_F2_F3 α hα_pos hα_lt β hβ_pos hβ_lt A b c
  exact dualOptimalSet_subset_frontier_of_not_exists_eq
    (complexRePairing_isSymm m) (complexRePairing_isSymm n)
    (complexRePairing_mulVec_eq_conjTranspose A) hF2Y hF3Y hno

/-- Complex matrix-game cone `{z : Fin m → ℂ | (∀ i, |arg (z i)| ≤ α i) ∧ ∑ i, (z i).im = 0}` for
`0 < α i < π / 2`. -/
def complexGameCone {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < π / 2) :
    PointedCone ℝ (Fin m → ℂ) where
  carrier := {z : Fin m → ℂ |
    z ∈ sectorCone α hα_pos hα_lt ∧ ∑ i : Fin m, (z i).im = 0}
  zero_mem' := ⟨(sectorCone α hα_pos hα_lt).zero_mem, by simp⟩
  add_mem' {x y} hx hy := ⟨(sectorCone α hα_pos hα_lt).add_mem hx.1 hy.1, by
    simp [Finset.sum_add_distrib, hx.2, hy.2]⟩
  smul_mem' c {x} hx := ⟨(sectorCone α hα_pos hα_lt).smul_mem c.2 hx.1, by
    change ∑ i : Fin m, ((c.1 : ℂ) * x i).im = 0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← Finset.mul_sum, hx.2, mul_zero]⟩

lemma complexGameCone_def {m : ℕ} (α : Fin m → ℝ)
    (hα_pos : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < π / 2) :
    (complexGameCone α hα_pos hα_lt : Set (Fin m → ℂ)) =
      {z : Fin m → ℂ | z ∈ sectorCone α hα_pos hα_lt ∧ ∑ i : Fin m, (z i).im = 0} := rfl

@[simp, grind =]
lemma mem_complexGameCone_iff {m : ℕ} {α : Fin m → ℝ}
    {hα_pos : ∀ i, 0 < α i} {hα_lt : ∀ i, α i < π / 2} {z : Fin m → ℂ} :
    z ∈ complexGameCone α hα_pos hα_lt ↔
      (∀ i, |(z i).arg| ≤ α i) ∧ ∑ i : Fin m, (z i).im = 0 := by
  simp [complexGameCone]

section ComplexLp2Note

open scoped ENNReal Topology

/-- In `lp (fun _ : ℕ ↦ ℂ) 2`, the coordinatewise closed argument sector cone
`{z | ∀ i, |arg (z i)| ≤ α i}` has empty `ℓ²`-norm interior whenever `∀ i, α i < π`. -/
theorem interior_lp2_sectorCone_eq_empty (α : ℕ → ℝ) (hα : ∀ i, α i < π) :
    interior {z : lp (fun _ : ℕ ↦ ℂ) 2 | ∀ i, |(z i).arg| ≤ α i} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hs : Summable (fun i : ℕ ↦ ‖z i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp z).summable (by norm_num)
  have htend : Filter.Tendsto (fun i : ℕ ↦ ‖z i‖ ^ 2) Filter.atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((ε / 4) ^ 2) (by positivity)
  have hN_lt : ‖z N‖ < ε / 4 := by
    have h1 : ‖z N‖ ^ 2 < (ε / 4) ^ 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖z N‖)] using hN N le_rfl
    nlinarith [norm_nonneg (z N), hε]
  let w : lp (fun _ : ℕ ↦ ℂ) 2 :=
    z + lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (((-(ε / 2) : ℝ) : ℂ) - z N)
  have hw_dist : dist w z < ε := by
    rw [dist_eq_norm]
    have hsub : w - z = lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (((-(ε / 2) : ℝ) : ℂ) - z N) :=
      add_sub_cancel_left z _
    rw [hsub, lp.norm_single (by norm_num)]
    have htri : ‖((-(ε / 2) : ℝ) : ℂ) - z N‖ ≤ ‖((-(ε / 2) : ℝ) : ℂ)‖ + ‖z N‖ :=
      norm_sub_le _ _
    have hre : ‖((-(ε / 2) : ℝ) : ℂ)‖ = ε / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hw_mem : ∀ i, |(w i).arg| ≤ α i := interior_subset (hball hw_dist)
  have hwN : w N = ((-(ε / 2) : ℝ) : ℂ) := by
    change z N + (lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (((-(ε / 2) : ℝ) : ℂ) - z N)) N = _
    simp [lp.single_apply]
  have harg : (w N).arg = π := by
    rw [hwN]
    exact Complex.arg_ofReal_of_neg (by linarith)
  have hle := hw_mem N
  rw [harg, abs_of_pos Real.pi_pos] at hle
  linarith [hα N]

end ComplexLp2Note

end ComplexOneSidedApplications

end Papers.arxiv_2211_02522
