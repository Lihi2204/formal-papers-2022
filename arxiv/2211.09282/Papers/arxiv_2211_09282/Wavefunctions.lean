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

public import Papers.arxiv_2211_09282.ReciprocalLattice

/-!
# Tight-Binding Dispersion, Bulk and Edge Wavefunctions, and Completeness

Positive-, negative-, and zero-frequency tight-binding wavefunctions on the semi-infinite
honeycomb half-plane and the $L$-periodic zigzag cylinder, continuum/discrete zero-energy edge
wavefunctions, $\ell^1$/$\ell^2$ summability and $\ell^2$ orthonormality on `ZigzagCylinderA L`,
and discrete cylinder edge-projector symmetry and reality for Gordon W. Semenoff,
*Boundary Ferromagnetism in Zigzag Edged Graphene*, *J. Math. Phys.* 64, 072301 (2023)
(`arXiv:2211.09282v1`).

Lebesgue completeness relations (–, Appendix B ,
) are formalized in `Papers.arxiv_2211_09282.Completeness`, whereas continuum
quadratic contractions (–, Erratum 4a) are formalized in
`Papers.arxiv_2211_09282.Contractions`.

## Main declarations

* `bulkFreq`: tight-binding bulk dispersion $\omega(k) = \frac{t}{\hbar} \|S(k)\|$.
* `bulkWaveB`, `bulkWavePosB`, `bulkWaveNegB`:
  $B$-sublattice bulk wavefunctions satisfying the Dirichlet boundary condition at $n = 0$.
* `bulkWavePosA`, `bulkWaveNegA`,
  `bulkWaveAPaperTypo`: repaired $A$-sublattice bulk wavefunctions satisfying the
  tight-binding difference equations together with the literal transposed-$S(k)$ formula.
* `edgeWaveB`, `edgeWaveA`: continuum half-plane zero-energy edge
  wavefunctions and transverse geometric normalization.
* `cylinderEdgeWave`: normalized discrete zero-energy edge wavefunctions on
  `ZigzagCylinderA L`, with $\ell^1$/$\ell^2$ summability, product formula, and exact $\ell^2$
  orthonormality `tsum_cylinderEdgeWave_mul_star`.
* `edgeK2Zone`, `edgeProjectorA`,
  `cylinderEdgeProjector`: edge $k_2$-integration zone and continuum / discrete
  edge-band projectors, with symmetry and vanishing imaginary part.

## Source correspondence

* Dirichlet boundary condition  (line 157): `bulkWaveB_zero_right`,
  `bulkWavePosB_zero_right`, `bulkWaveNegB_zero_right`.
* Tight-binding difference equations ,  and bulk bands
  – (lines 180–211): `bulkFreq`, `bulkWaveB`, `bulkWavePosB`,
  `bulkWaveNegB`, `bulkWavePosA`, `bulkWaveNegA`, `sum_bulkWavePosB_neighbours_eq`,
  `sum_bulkWaveNegB_neighbours_eq`, `sum_bulkWavePosA_neighbours_eq`,
  `sum_bulkWaveNegA_neighbours_eq`.
* Continuum zero-energy edge band , – (lines 219–241):
  `edgeWaveB`, `edgeWaveA`, `sum_edgeWaveA_neighbours_eq_zero`, `summable_norm_sq_edgeWaveA`,
  `tsum_norm_sq_edgeWaveA`, `abs_two_mul_cos_lt_one_iff_of_mem_Ico`.
* Discrete cylinder edge band  and product expansion
  (lines 265–276, 565–575): `summable_cylinder_zero_energy_ansatz_iff`, `cylinderEdgeWave`,
  `sum_cylinderEdgeWave_neighbours_eq_zero`, `star_cylinderEdgeWave_mul`,
  `tsum_cylinderEdgeWave_mul_star`, `cylinderEdgeProjector_symm`, `cylinderEdgeProjector_im`.

## Formalization Notes

* **Erratum 1 (, , lines 198, 205 vs. Appendix B line 814)**:
  Equations `(\ref{1/2+})` and `(\ref{1/2-})` place $S^*(k)/|S(k)|$ on $e^{i k_1 A_1}$ and
  $S(k)/|S(k)|$ on $e^{-i k_1 A_1}$, transposed relative to Appendix B line 814 (which places
  $S(k)/|S(k)|$ on $e^{i k_1 A_1}$ and $S^*(k)/|S(k)|$ on $e^{-i k_1 A_1}$). At
  $k = (\pi / 3, 0) \in \Omega^+$ and $A(0, 0)$, the literal main-text expression
  `bulkWaveAPaperTypo` fails the tight-binding difference equation
  (`sum_bulkWaveB_pi_div_three_ne_bulkWaveAPaperTypo`,
  `exists_mem_brillouinHalfZone_sum_bulkWaveB_ne_bulkWaveAPaperTypo`), whereas the Appendix B
  phase assignment `bulkWavePosA` / `bulkWaveNegA` satisfies it identically for all $k$ with
  $S(k) \neq 0$ (`sum_bulkWavePosB_neighbours_eq`, `sum_bulkWavePosA_neighbours_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace Real
open MeasureTheory

/-! ### 1. Bulk dispersion, bulk wavefunctions, tight-binding equations, and Erratum 1 -/

/-- Positive-frequency tight-binding dispersion $\omega(k) = \frac{t}{\hbar} \|S(k)\|$. -/
noncomputable def bulkFreq (t ħ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  t / ħ * ‖structureFactor k‖

lemma bulkFreq_def (t ħ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    bulkFreq t ħ k = t / ħ * ‖structureFactor k‖ := by rfl

@[simp, grind =] lemma bulkFreq_diracK1 (t ħ : ℝ) (i : Fin 3) : bulkFreq t ħ (diracK1 i) = 0 := by
  rw [bulkFreq_def, structureFactor_diracK1, norm_zero, mul_zero]

@[simp, grind =] lemma bulkFreq_diracK2 (t ħ : ℝ) (i : Fin 3) : bulkFreq t ħ (diracK2 i) = 0 := by
  rw [bulkFreq_def, structureFactor_diracK2, norm_zero, mul_zero]

@[simp, grind =] lemma bulkFreq_add_dualVec (t ħ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    bulkFreq t ħ (k + dualVec i) = bulkFreq t ħ k := by
  rw [bulkFreq_def, bulkFreq_def, norm_structureFactor_add_dualVec]

@[simp] lemma bulkFreq_neg_k (t ħ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    bulkFreq t ħ (-k) = bulkFreq t ħ k := by
  rw [bulkFreq_def, bulkFreq_def, structureFactor_neg, norm_star]

/-- For nonnegative hopping $t \ge 0$ and $\hbar \ge 0$, the bulk dispersion is nonnegative. -/
theorem bulkFreq_nonneg {t ħ : ℝ} (ht : 0 ≤ t) (hħ : 0 ≤ ħ) (k : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ bulkFreq t ħ k := by
  rw [bulkFreq_def]; exact mul_nonneg (div_nonneg ht hħ) (norm_nonneg _)

/-- Common $B$-sublattice bulk wavefunction
$\phi^{(\pm)}(k; B(m, n)) = \frac{2}{\sqrt{2\Omega}} e^{i k_2 B_2} \sin(k_1 B_1)$. -/
noncomputable def bulkWaveB (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) : ℂ :=
  2 / Real.sqrt (2 * brillouinVolume) *
    Complex.exp (Complex.I * (k 1 * siteB m n 1)) * Real.sin (k 0 * siteB m n 0)

lemma bulkWaveB_def (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWaveB k m n =
      2 / Real.sqrt (2 * brillouinVolume) *
        Complex.exp (Complex.I * (k 1 * siteB m n 1)) * Real.sin (k 0 * siteB m n 0) := by rfl

/-- Dirichlet boundary condition at the zigzag boundary $n = 0$ ($B_1 = 0$). -/
@[simp, grind =] theorem bulkWaveB_zero_right (k : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    bulkWaveB k m 0 = 0 := by
  rw [bulkWaveB_def, siteB_zero_apply]; simp

@[simp] lemma bulkWaveB_of_k0_eq_zero {k : EuclideanSpace ℝ (Fin 2)} (hk : k 0 = 0) (m n : ℤ) :
    bulkWaveB k m n = 0 := by
  rw [bulkWaveB_def, hk]; simp

/-- Positive-frequency $B$-sublattice bulk wavefunction $\phi^{(+)}(k; B(m, n))$. -/
noncomputable def bulkWavePosB (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) : ℂ :=
  bulkWaveB k m n

lemma bulkWavePosB_def (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWavePosB k m n = bulkWaveB k m n := by rfl

@[simp, grind =] lemma bulkWavePosB_eq_bulkWaveB (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWavePosB k m n = bulkWaveB k m n := by rfl

/-- Dirichlet boundary condition for `bulkWavePosB` at $n = 0$. -/
theorem bulkWavePosB_zero_right (k : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    bulkWavePosB k m 0 = 0 := bulkWaveB_zero_right k m

/-- Negative-frequency $B$-sublattice bulk wavefunction $\phi^{(-)}(k; B(m, n))$. -/
noncomputable def bulkWaveNegB (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) : ℂ :=
  bulkWaveB k m n

lemma bulkWaveNegB_def (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWaveNegB k m n = bulkWaveB k m n := by rfl

@[simp, grind =] lemma bulkWaveNegB_eq_bulkWaveB (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWaveNegB k m n = bulkWaveB k m n := by rfl

/-- Particle-hole symmetry on the $B$ sublattice: $\phi^{(-)}(k; B) = \phi^{(+)}(k; B)$. -/
theorem bulkWaveNegB_eq_bulkWavePosB (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWaveNegB k m n = bulkWavePosB k m n := by rfl

/-- Dirichlet boundary condition for `bulkWaveNegB` at $n = 0$. -/
theorem bulkWaveNegB_zero_right (k : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    bulkWaveNegB k m 0 = 0 := bulkWaveB_zero_right k m

/-- Literal main-text $A$-sublattice expression with transposed $S^*(k) / \|S(k)\|$ and
$S(k) / \|S(k)\|$ factors (Erratum 1). -/
noncomputable def bulkWaveAPaperTypo (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (k 1 * siteA m n 1)) / (Real.sqrt (2 * brillouinVolume) * Complex.I) *
    (Complex.exp (Complex.I * (k 0 * siteA m n 0)) *
        (star (structureFactor k) / ‖structureFactor k‖) -
      Complex.exp (-Complex.I * (k 0 * siteA m n 0)) *
        (structureFactor k / ‖structureFactor k‖))

lemma bulkWaveAPaperTypo_def (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWaveAPaperTypo k m n =
      Complex.exp (Complex.I * (k 1 * siteA m n 1)) /
          (Real.sqrt (2 * brillouinVolume) * Complex.I) *
        (Complex.exp (Complex.I * (k 0 * siteA m n 0)) *
            (star (structureFactor k) / ‖structureFactor k‖) -
          Complex.exp (-Complex.I * (k 0 * siteA m n 0)) *
            (structureFactor k / ‖structureFactor k‖)) := by rfl

@[simp] lemma bulkWaveAPaperTypo_of_structureFactor_eq_zero {k : EuclideanSpace ℝ (Fin 2)}
    (hk : structureFactor k = 0) (m n : ℤ) : bulkWaveAPaperTypo k m n = 0 := by
  rw [bulkWaveAPaperTypo_def, hk]; simp

/-- Repaired positive-frequency $A$-sublattice bulk wavefunction $\phi^{(+)}(k; A(m, n))$
matching the Appendix B phase convention. -/
noncomputable def bulkWavePosA (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (k 1 * siteA m n 1)) / (Real.sqrt (2 * brillouinVolume) * Complex.I) *
    (Complex.exp (Complex.I * (k 0 * siteA m n 0)) *
        (structureFactor k / ‖structureFactor k‖) -
      Complex.exp (-Complex.I * (k 0 * siteA m n 0)) *
        (star (structureFactor k) / ‖structureFactor k‖))

lemma bulkWavePosA_def (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWavePosA k m n =
      Complex.exp (Complex.I * (k 1 * siteA m n 1)) /
          (Real.sqrt (2 * brillouinVolume) * Complex.I) *
        (Complex.exp (Complex.I * (k 0 * siteA m n 0)) *
            (structureFactor k / ‖structureFactor k‖) -
          Complex.exp (-Complex.I * (k 0 * siteA m n 0)) *
            (star (structureFactor k) / ‖structureFactor k‖)) := by rfl

@[simp] lemma bulkWavePosA_of_structureFactor_eq_zero {k : EuclideanSpace ℝ (Fin 2)}
    (hk : structureFactor k = 0) (m n : ℤ) : bulkWavePosA k m n = 0 := by
  rw [bulkWavePosA_def, hk]; simp

/-- Repaired negative-frequency $A$-sublattice bulk wavefunction
$\phi^{(-)}(k; A(m, n)) = -\phi^{(+)}(k; A(m, n))$. -/
noncomputable def bulkWaveNegA (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) : ℂ :=
  -bulkWavePosA k m n

lemma bulkWaveNegA_def (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWaveNegA k m n = -bulkWavePosA k m n := by rfl

/-- Particle-hole sign flip on the $A$ sublattice: $\phi^{(-)}(k; A) = -\phi^{(+)}(k; A)$. -/
@[simp, grind =] theorem bulkWaveNegA_eq_neg_bulkWavePosA (k : EuclideanSpace ℝ (Fin 2))
    (m n : ℤ) : bulkWaveNegA k m n = -bulkWavePosA k m n := by rfl

private lemma real_inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma exp_I_inner_eq (k v : EuclideanSpace ℝ (Fin 2)) :
    Complex.exp (Complex.I * (⟪k, v⟫_ℝ : ℂ)) =
      Complex.exp (Complex.I * ((k 1 : ℂ) * (v 1 : ℂ))) *
        Complex.exp (Complex.I * ((k 0 : ℂ) * (v 0 : ℂ))) := by
  rw [real_inner_eq_coord, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    ← Complex.exp_add]
  congr 1; ring

private lemma bulkWaveB_eq_plane_wave_diff (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWaveB k m n =
      (1 / ((Real.sqrt (2 * brillouinVolume) : ℂ) * Complex.I)) *
        (Complex.exp (Complex.I * (⟪k, siteB m n⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪vec2 (-k 0) (k 1), siteB m n⟫_ℝ : ℂ))) := by
  rw [bulkWaveB_def, exp_I_inner_eq, exp_I_inner_eq, vec2_zero_apply, vec2_one_apply,
    Complex.ofReal_sin, Complex.sin]
  have hsqrt : (Real.sqrt (2 * brillouinVolume) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith [brillouinVolume_pos]))
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have he1 : Complex.exp (-((k 0 * siteB m n 0 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (((-k 0 : ℝ) : ℂ) * (siteB m n 0 : ℂ))) := by
    congr 1; push_cast; ring
  have he2 : Complex.exp (((k 0 * siteB m n 0 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((k 0 : ℂ) * (siteB m n 0 : ℂ))) := by
    congr 1; push_cast; ring
  rw [he1, he2]
  field_simp [hsqrt, hI]
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

private lemma bulkWavePosA_eq_plane_wave_diff (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    bulkWavePosA k m n =
      (1 / ((Real.sqrt (2 * brillouinVolume) : ℂ) * Complex.I)) *
        (Complex.exp (Complex.I * (⟪k, siteA m n⟫_ℝ : ℂ)) *
            (structureFactor k / ‖structureFactor k‖) -
          Complex.exp (Complex.I * (⟪vec2 (-k 0) (k 1), siteA m n⟫_ℝ : ℂ)) *
            (star (structureFactor k) / ‖structureFactor k‖)) := by
  rw [bulkWavePosA_def, exp_I_inner_eq, exp_I_inner_eq, vec2_zero_apply, vec2_one_apply,
    Complex.ofReal_neg]
  have h1 : Complex.exp (Complex.I * (-(k 0 : ℂ) * (siteA m n 0 : ℂ))) =
      Complex.exp (-Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ))) := by congr 1; ring
  rw [h1]; ring

/-- Tight-binding difference equation at $A(m, n)$ for the positive-frequency bulk band:
summing `bulkWavePosB` over the three nearest-neighbour $B$-sites yields
$\|S(k)\| \cdot \mathrm{bulkWavePosA}\ k\ m\ n$ whenever $S(k) \neq 0$. -/
theorem sum_bulkWavePosB_neighbours_eq {k : EuclideanSpace ℝ (Fin 2)}
    (hk : structureFactor k ≠ 0) (m n : ℤ) :
    bulkWavePosB k m n + bulkWavePosB k (m + 1) (n + 1) + bulkWavePosB k m (n + 1) =
      (‖structureFactor k‖ : ℂ) * bulkWavePosA k m n := by
  have hnorm : (‖structureFactor k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hk)
  simp only [bulkWavePosB_eq_bulkWaveB, bulkWaveB_eq_plane_wave_diff,
    bulkWavePosA_eq_plane_wave_diff]
  rw [← siteA_add_deltaVec_zero m n, ← siteA_add_deltaVec_one m n, ← siteA_add_deltaVec_two m n]
  have hsum_pos : ∀ q : EuclideanSpace ℝ (Fin 2),
      ∑ i : Fin 3, Complex.exp (Complex.I * (⟪q, siteA m n + deltaVec i⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪q, siteA m n⟫_ℝ : ℂ)) * structureFactor q := fun q ↦ by
    rw [structureFactor_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 := hsum_pos k
  have h2 := hsum_pos (vec2 (-k 0) (k 1))
  rw [Fin.sum_univ_three] at h1 h2
  rw [structureFactor_reflect_x] at h2
  set c : ℂ := 1 / ((Real.sqrt (2 * brillouinVolume) : ℂ) * Complex.I)
  calc
    c * (Complex.exp (Complex.I * ↑⟪k, siteA m n + deltaVec 0⟫_ℝ) -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n + deltaVec 0⟫_ℝ)) +
        c * (Complex.exp (Complex.I * ↑⟪k, siteA m n + deltaVec 1⟫_ℝ) -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n + deltaVec 1⟫_ℝ)) +
        c * (Complex.exp (Complex.I * ↑⟪k, siteA m n + deltaVec 2⟫_ℝ) -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n + deltaVec 2⟫_ℝ))
      = c * ((Complex.exp (Complex.I * ↑⟪k, siteA m n + deltaVec 0⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪k, siteA m n + deltaVec 1⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪k, siteA m n + deltaVec 2⟫_ℝ)) -
          (Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n + deltaVec 0⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n + deltaVec 1⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n + deltaVec 2⟫_ℝ))) := by ring
    _ = c * (Complex.exp (Complex.I * ↑⟪k, siteA m n⟫_ℝ) * structureFactor k -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n⟫_ℝ) *
            star (structureFactor k)) := by rw [h1, h2]
    _ = (‖structureFactor k‖ : ℂ) * (c *
          (Complex.exp (Complex.I * ↑⟪k, siteA m n⟫_ℝ) *
              (structureFactor k / ‖structureFactor k‖) -
            Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteA m n⟫_ℝ) *
              (star (structureFactor k) / ‖structureFactor k‖))) := by
        field_simp [hnorm]

/-- Tight-binding difference equation at $A(m, n)$ for the negative-frequency bulk band. -/
theorem sum_bulkWaveNegB_neighbours_eq {k : EuclideanSpace ℝ (Fin 2)}
    (hk : structureFactor k ≠ 0) (m n : ℤ) :
    bulkWaveNegB k m n + bulkWaveNegB k (m + 1) (n + 1) + bulkWaveNegB k m (n + 1) =
      -(‖structureFactor k‖ : ℂ) * bulkWaveNegA k m n := by
  simp only [bulkWaveNegB_eq_bulkWavePosB, bulkWaveNegA_eq_neg_bulkWavePosA, mul_neg, neg_mul,
    neg_neg]
  exact sum_bulkWavePosB_neighbours_eq hk m n

/-- Tight-binding difference equation at $B(m, n)$ for the positive-frequency bulk band:
summing `bulkWavePosA` over the three nearest-neighbour $A$-sites yields
$\|S(k)\| \cdot \mathrm{bulkWavePosB}\ k\ m\ n$ whenever $S(k) \neq 0$. -/
theorem sum_bulkWavePosA_neighbours_eq {k : EuclideanSpace ℝ (Fin 2)}
    (hk : structureFactor k ≠ 0) (m n : ℤ) :
    bulkWavePosA k m n + bulkWavePosA k (m - 1) (n - 1) + bulkWavePosA k m (n - 1) =
      (‖structureFactor k‖ : ℂ) * bulkWavePosB k m n := by
  have hnorm : (‖structureFactor k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hk)
  simp only [bulkWavePosB_eq_bulkWaveB, bulkWaveB_eq_plane_wave_diff,
    bulkWavePosA_eq_plane_wave_diff]
  rw [← siteB_sub_deltaVec_zero m n, ← siteB_sub_deltaVec_one m n, ← siteB_sub_deltaVec_two m n]
  have hsum_neg : ∀ q : EuclideanSpace ℝ (Fin 2),
      ∑ i : Fin 3, Complex.exp (Complex.I * (⟪q, siteB m n - deltaVec i⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪q, siteB m n⟫_ℝ : ℂ)) * star (structureFactor q) := fun q ↦ by
    rw [← structureFactor_neg, structureFactor_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, inner_neg_left, Complex.ofReal_sub, Complex.ofReal_neg, mul_sub, mul_neg,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
  have h1 := hsum_neg k
  have h2 := hsum_neg (vec2 (-k 0) (k 1))
  rw [Fin.sum_univ_three] at h1 h2
  rw [structureFactor_reflect_x, star_star] at h2
  have hmul : (starRingEnd ℂ) (structureFactor k) * structureFactor k =
      (‖structureFactor k‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  set c : ℂ := 1 / ((Real.sqrt (2 * brillouinVolume) : ℂ) * Complex.I)
  set u : ℂ := structureFactor k / ‖structureFactor k‖
  set v : ℂ := star (structureFactor k) / ‖structureFactor k‖
  have hu : (starRingEnd ℂ) (structureFactor k) * u = ‖structureFactor k‖ := by
    dsimp [u]; rw [← mul_div_assoc, hmul, sq, mul_div_cancel_right₀ _ hnorm]
  have hv : structureFactor k * v = ‖structureFactor k‖ := by
    dsimp [v]; rw [← mul_div_assoc, mul_comm (structureFactor k), ← RCLike.star_def,
      show star (structureFactor k) * structureFactor k = (‖structureFactor k‖ : ℂ) ^ 2 from hmul,
      sq, mul_div_cancel_right₀ _ hnorm]
  have hst : star (structureFactor k) = (starRingEnd ℂ) (structureFactor k) := rfl
  calc
    c * (Complex.exp (Complex.I * ↑⟪k, siteB m n - deltaVec 0⟫_ℝ) * u -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n - deltaVec 0⟫_ℝ) * v) +
        c * (Complex.exp (Complex.I * ↑⟪k, siteB m n - deltaVec 1⟫_ℝ) * u -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n - deltaVec 1⟫_ℝ) * v) +
        c * (Complex.exp (Complex.I * ↑⟪k, siteB m n - deltaVec 2⟫_ℝ) * u -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n - deltaVec 2⟫_ℝ) * v)
      = c * ((Complex.exp (Complex.I * ↑⟪k, siteB m n - deltaVec 0⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪k, siteB m n - deltaVec 1⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪k, siteB m n - deltaVec 2⟫_ℝ)) * u -
          (Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n - deltaVec 0⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n - deltaVec 1⟫_ℝ) +
            Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n - deltaVec 2⟫_ℝ)) * v) := by
        ring
    _ = c * (Complex.exp (Complex.I * ↑⟪k, siteB m n⟫_ℝ) *
            ((starRingEnd ℂ) (structureFactor k) * u) -
          Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n⟫_ℝ) *
            (structureFactor k * v)) := by rw [h1, h2, hst]; ring
    _ = (‖structureFactor k‖ : ℂ) * (c *
          (Complex.exp (Complex.I * ↑⟪k, siteB m n⟫_ℝ) -
            Complex.exp (Complex.I * ↑⟪vec2 (-k 0) (k 1), siteB m n⟫_ℝ))) := by
        rw [hu, hv]; ring

/-- Tight-binding difference equation at $B(m, n)$ for the negative-frequency bulk band. -/
theorem sum_bulkWaveNegA_neighbours_eq {k : EuclideanSpace ℝ (Fin 2)}
    (hk : structureFactor k ≠ 0) (m n : ℤ) :
    bulkWaveNegA k m n + bulkWaveNegA k (m - 1) (n - 1) + bulkWaveNegA k m (n - 1) =
      -(‖structureFactor k‖ : ℂ) * bulkWaveNegB k m n := by
  simp only [bulkWaveNegA_eq_neg_bulkWavePosA, bulkWaveNegB_eq_bulkWavePosB]
  linear_combination -sum_bulkWavePosA_neighbours_eq hk m n

/-- Every $k \in \Omega^+$ with $k_1 > 0$ satisfies the positive-frequency tight-binding
difference equations at all lattice sites $(m, n)$. -/
theorem sum_bulkWavePosB_neighbours_of_mem_brillouinHalfZone {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ∈ brillouinHalfZone) (hk0 : 0 < k 0) (m n : ℤ) :
    bulkWavePosB k m n + bulkWavePosB k (m + 1) (n + 1) + bulkWavePosB k m (n + 1) =
      (‖structureFactor k‖ : ℂ) * bulkWavePosA k m n :=
  sum_bulkWavePosB_neighbours_eq
    (structureFactor_ne_zero_of_mem_Ioo hk0 (mem_brillouinHalfZone.1 hk).1.2) m n

/-- **Erratum 1 (concrete disproof)**: At $k = (\pi / 3, 0) \in \Omega^+$ and $(m, n) = (0, 0)$,
the literal main-text wavefunction `bulkWaveAPaperTypo` fails the tight-binding difference
equation at $A(0, 0)$. -/
theorem sum_bulkWaveB_pi_div_three_ne_bulkWaveAPaperTypo :
    let k := vec2 (Real.pi / 3) 0
    bulkWaveB k 0 0 + bulkWaveB k 1 1 + bulkWaveB k 0 1 ≠
      (‖structureFactor k‖ : ℂ) * bulkWaveAPaperTypo k 0 0 := by
  intro k heq
  have hk0 : 0 < k 0 := by dsimp [k]; rw [vec2_zero_apply]; positivity
  have hk1 : k 0 < 2 * Real.pi / 3 := by dsimp [k]; rw [vec2_zero_apply]; linarith [Real.pi_pos]
  have hS : structureFactor k ≠ 0 := structureFactor_ne_zero_of_mem_Ioo hk0 hk1
  have hnorm : (‖structureFactor k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hS)
  have htrue := sum_bulkWavePosB_neighbours_eq hS 0 0
  simp only [bulkWavePosB_eq_bulkWaveB, zero_add] at htrue
  have hpeq : bulkWavePosA k 0 0 = bulkWaveAPaperTypo k 0 0 :=
    mul_left_cancel₀ hnorm (htrue.symm.trans heq)
  rw [bulkWavePosA_def, bulkWaveAPaperTypo_def] at hpeq
  have hden : (Real.sqrt (2 * brillouinVolume) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero
      (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith [brillouinVolume_pos])))
      Complex.I_ne_zero
  have hexp1 : Complex.exp (Complex.I * ((k 1 : ℂ) * (siteA 0 0 1 : ℂ))) = 1 := by
    dsimp [k]; rw [vec2_one_apply]; simp
  rw [hexp1] at hpeq
  have hinner := mul_left_cancel₀ (div_ne_zero one_ne_zero hden) hpeq
  have hdiff : (Complex.exp (Complex.I * ((k 0 : ℂ) * (siteA 0 0 0 : ℂ))) +
      Complex.exp (-Complex.I * ((k 0 : ℂ) * (siteA 0 0 0 : ℂ)))) *
      ((structureFactor k - star (structureFactor k)) / ‖structureFactor k‖) = 0 := by
    linear_combination hinner
  rw [mul_eq_zero, div_eq_zero_iff] at hdiff
  rcases hdiff with hcos0 | (hS_real | hnorm0)
  · have hsite : siteA 0 0 0 = 1 := by rw [siteA_zero_apply]; simp
    have hk0_val : k 0 = Real.pi / 3 := by dsimp [k]; rw [vec2_zero_apply]
    rw [hsite, hk0_val, Complex.ofReal_one, mul_one] at hcos0
    have hre := congrArg Complex.re hcos0
    rw [show Complex.I * ((Real.pi / 3 : ℝ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show -Complex.I * ((Real.pi / 3 : ℝ) : ℂ) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_pi_div_three, Complex.zero_re] at hre
    linarith
  · have him : (structureFactor k).im = 0 := by
      have h := congrArg Complex.im (sub_eq_zero.1 hS_real)
      rw [RCLike.star_def, Complex.conj_im] at h; linarith
    rw [structureFactor_eq_real_cos] at him
    dsimp [k] at him
    rw [vec2_zero_apply, vec2_one_apply, mul_zero, Real.cos_zero, mul_one,
      show -Complex.I * ((Real.pi / 3 : ℝ) : ℂ) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * (((Real.pi / 3 : ℝ) : ℂ) / 2) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
        push_cast; ring] at him
    have him' : (Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I)).im +
        (Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) * (2 : ℝ)).im = 0 := by
      simpa using him
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Real.sin_neg, Real.sin_pi_div_three, Real.sin_pi_div_six] at him'
    have hlt : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  · exact hnorm hnorm0

/-- **Erratum 1 (existential disproof)**: There exist $k \in \Omega^+$ with $k_1 > 0$ (hence
$S(k) \neq 0$) and $(m, n) \in \mathbb{Z}^2$ where `bulkWaveAPaperTypo` violates the
tight-binding difference equation. -/
theorem exists_mem_brillouinHalfZone_sum_bulkWaveB_ne_bulkWaveAPaperTypo :
    ∃ k ∈ brillouinHalfZone, 0 < k 0 ∧ structureFactor k ≠ 0 ∧
      ∃ m n : ℤ,
        bulkWaveB k m n + bulkWaveB k (m + 1) (n + 1) + bulkWaveB k m (n + 1) ≠
          (‖structureFactor k‖ : ℂ) * bulkWaveAPaperTypo k m n := by
  refine ⟨vec2 (Real.pi / 3) 0, ?_, ?_, ?_, 0, 0, ?_⟩
  · rw [mem_brillouinHalfZone, vec2_zero_apply, vec2_one_apply]
    refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨?_, by positivity⟩⟩
    exact div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity)
  · rw [vec2_zero_apply]; positivity
  · exact structureFactor_ne_zero_of_mem_Ioo
      (by rw [vec2_zero_apply]; positivity) (by rw [vec2_zero_apply]; linarith [Real.pi_pos])
  · simpa using sum_bulkWaveB_pi_div_three_ne_bulkWaveAPaperTypo

/-! ### 2. Continuum half-plane and discrete cylinder zero-energy edge wavefunctions -/

/-- Continuum zero-energy edge wavefunction on the $B$ sublattice: $\phi^{(0)}(k_2; B) = 0$. -/
def edgeWaveB (_k₂ : ℝ) (_m _n : ℤ) : ℂ := 0

lemma edgeWaveB_def (k₂ : ℝ) (m n : ℤ) : edgeWaveB k₂ m n = 0 := by rfl

@[simp, grind =] lemma edgeWaveB_apply (k₂ : ℝ) (m n : ℤ) : edgeWaveB k₂ m n = 0 := by rfl

/-- Continuum half-plane zero-energy edge wavefunction $\phi^{(0)}(k_2; A(m, n))$
($n \in \mathbb{N}$), supported on the normalizable domain $|2 \cos(\sqrt{3} k_2 / 2)| < 1$. -/
noncomputable def edgeWaveA (k₂ : ℝ) (m : ℤ) (n : ℕ) : ℂ :=
  if |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1 then
    ((Real.sqrt (1 - 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) /
        Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
      ((-2 * Real.cos (Real.sqrt 3 * k₂ / 2) : ℝ) : ℂ) ^ n *
      Complex.exp (Complex.I * ((k₂ * siteA m (n : ℤ) 1 : ℝ) : ℂ))
  else 0

lemma edgeWaveA_def (k₂ : ℝ) (m : ℤ) (n : ℕ) :
    edgeWaveA k₂ m n =
      if |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1 then
        ((Real.sqrt (1 - 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) /
            Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
          ((-2 * Real.cos (Real.sqrt 3 * k₂ / 2) : ℝ) : ℂ) ^ n *
          Complex.exp (Complex.I * ((k₂ * siteA m (n : ℤ) 1 : ℝ) : ℂ))
      else 0 := by rfl

lemma edgeWaveA_of_lt {k₂ : ℝ} (h : |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1) (m : ℤ) (n : ℕ) :
    edgeWaveA k₂ m n =
      ((Real.sqrt (1 - 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) /
          Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
        ((-2 * Real.cos (Real.sqrt 3 * k₂ / 2) : ℝ) : ℂ) ^ n *
        Complex.exp (Complex.I * ((k₂ * siteA m (n : ℤ) 1 : ℝ) : ℂ)) := by
  rw [edgeWaveA_def, ite_eq_left_iff.2 (fun hneg ↦ absurd h hneg)]

lemma edgeWaveA_of_not_lt {k₂ : ℝ} (h : ¬(|2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1))
    (m : ℤ) (n : ℕ) : edgeWaveA k₂ m n = 0 := by
  rw [edgeWaveA_def, ite_eq_right_iff.2 (fun hpos ↦ absurd hpos h)]

@[simp] lemma edgeWaveA_zero (m : ℤ) (n : ℕ) : edgeWaveA 0 m n = 0 := by
  apply edgeWaveA_of_not_lt; norm_num

/-- Zero-energy tight-binding difference equation for `edgeWaveA` at every active half-plane
$B$-site $B(m, n + 1)$ ($n \in \mathbb{N}$, i.e., $B_1 > 0$). -/
theorem sum_edgeWaveA_neighbours_eq_zero (k₂ : ℝ) (m : ℤ) (n : ℕ) :
    edgeWaveA k₂ m (n + 1) + edgeWaveA k₂ (m - 1) n + edgeWaveA k₂ m n = 0 := by
  by_cases h : |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1
  · simp only [edgeWaveA_of_lt h]
    set c : ℝ := Real.sqrt 3 * k₂ / 2
    set φ : ℝ := k₂ * (Real.sqrt 3 * (m : ℝ) - Real.sqrt 3 / 2 * (n : ℝ)) - c
    have hp1 : k₂ * siteA m ((n + 1 : ℕ) : ℤ) 1 = φ := by
      rw [siteA_one_apply]; dsimp [φ, c]; push_cast; ring
    have hp2 : k₂ * siteA (m - 1) (n : ℤ) 1 = φ - c := by
      rw [siteA_one_apply]; dsimp [φ, c]; push_cast; ring
    have hp3 : k₂ * siteA m (n : ℤ) 1 = φ + c := by
      rw [siteA_one_apply]; dsimp [φ, c]; push_cast; ring
    rw [hp1, hp2, hp3,
      show Complex.I * ((φ - c : ℝ) : ℂ) =
          Complex.I * (φ : ℂ) + -(Complex.I * (c : ℂ)) by push_cast; ring,
      show Complex.I * ((φ + c : ℝ) : ℂ) =
          Complex.I * (φ : ℂ) + (Complex.I * (c : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add]
    have hcos : Complex.exp (-(Complex.I * (c : ℂ))) + Complex.exp (Complex.I * (c : ℂ)) =
        ((2 * Real.cos c : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos,
        show (c : ℂ) * Complex.I = Complex.I * (c : ℂ) by ring,
        show -(c : ℂ) * Complex.I = -(Complex.I * (c : ℂ)) by ring, add_comm]
    have hpow : ((-2 * Real.cos c : ℝ) : ℂ) ^ (n + 1) =
        ((-2 * Real.cos c : ℝ) : ℂ) ^ n * ((-2 * Real.cos c : ℝ) : ℂ) := pow_succ _ _
    have hneg2 : ((-2 * Real.cos c : ℝ) : ℂ) = -((2 * Real.cos c : ℝ) : ℂ) := by push_cast; ring
    rw [hpow]
    have hadd : ((-2 * Real.cos c : ℝ) : ℂ) +
        (Complex.exp (-(Complex.I * (c : ℂ))) + Complex.exp (Complex.I * (c : ℂ))) = 0 := by
      rw [hcos, hneg2, neg_add_cancel]
    linear_combination
      ((Real.sqrt (1 - 4 * Real.cos c ^ 2) / Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
        ((-2 * Real.cos c : ℝ) : ℂ) ^ n * Complex.exp (Complex.I * (φ : ℂ)) * hadd
  · simp [edgeWaveA_of_not_lt h]

lemma norm_sq_edgeWaveA_of_lt {k₂ : ℝ} (h : |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1)
    (m : ℤ) (n : ℕ) :
    ‖edgeWaveA k₂ m n‖ ^ 2 =
      Real.sqrt 3 / (2 * Real.pi) *
        (1 - 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) *
        ((4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) ^ n) := by
  rw [edgeWaveA_of_lt h, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    show Complex.I * ((k₂ * siteA m (n : ℤ) 1 : ℝ) : ℂ) =
      ((k₂ * siteA m (n : ℤ) 1 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  set c := Real.cos (Real.sqrt 3 * k₂ / 2)
  have hc_sq : 4 * c ^ 2 < 1 := by
    have h1 := (sq_lt_one_iff_abs_lt_one _).2 h
    nlinarith
  have h1m : 0 ≤ 1 - 4 * c ^ 2 := by linarith
  have h2pi : 0 < 2 * Real.pi / Real.sqrt 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    mul_pow, div_pow, Real.sq_sqrt h1m, Real.sq_sqrt h2pi.le, ← pow_mul, mul_comm n 2, pow_mul,
    sq_abs]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hpi, hsqrt]; ring

/-- Transverse summability of `‖edgeWaveA k₂ m n‖ ^ 2` across $n \in \mathbb{N}$ on the edge
momentum domain $|2 \cos(\sqrt{3} k_2 / 2)| < 1$. -/
theorem summable_norm_sq_edgeWaveA {k₂ : ℝ} (h : |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1)
    (m : ℤ) : Summable (fun n : ℕ ↦ ‖edgeWaveA k₂ m n‖ ^ 2) := by
  simp_rw [norm_sq_edgeWaveA_of_lt h m]
  have hq : 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2 < 1 := by
    have h1 := (sq_lt_one_iff_abs_lt_one _).2 h; nlinarith
  exact (summable_geometric_of_lt_one (by positivity) hq).mul_left _

/-- Exact transverse column sum $\sum_{n=0}^\infty \|\phi^{(0)}(k_2; A(m, n))\|^2 =
\frac{\sqrt{3}}{2\pi}$ matching the dual period $2\pi / \sqrt{3}$ when
$|2 \cos(\sqrt{3} k_2 / 2)| < 1$. -/
theorem tsum_norm_sq_edgeWaveA {k₂ : ℝ} (h : |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1)
    (m : ℤ) : ∑' n : ℕ, ‖edgeWaveA k₂ m n‖ ^ 2 = Real.sqrt 3 / (2 * Real.pi) := by
  simp_rw [norm_sq_edgeWaveA_of_lt h m]
  set q : ℝ := 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2
  have hq : q < 1 := by
    have h1 := (sq_lt_one_iff_abs_lt_one _).2 h; dsimp [q]; nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by dsimp [q]; positivity) hq]
  have hne : 1 - q ≠ 0 := by linarith
  field_simp [hne, Real.pi_ne_zero]

/-- On the linear-independence strip $0 \le \frac{\sqrt{3}}{2} k_2 < \pi$, the edge normalizability
condition $|2 \cos(\frac{\sqrt{3} k_2}{2})| < 1$ holds iff
$\frac{\pi}{3} < \frac{\sqrt{3} k_2}{2} < \frac{2\pi}{3}$. -/
theorem abs_two_mul_cos_lt_one_iff_of_mem_Ico {k₂ : ℝ}
    (h0 : 0 ≤ Real.sqrt 3 / 2 * k₂) (hpi : Real.sqrt 3 / 2 * k₂ < Real.pi) :
    |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1 ↔
      Real.pi / 3 < Real.sqrt 3 * k₂ / 2 ∧ Real.sqrt 3 * k₂ / 2 < 2 * Real.pi / 3 := by
  set θ : ℝ := Real.sqrt 3 * k₂ / 2
  have hθ_eq : θ = Real.sqrt 3 / 2 * k₂ := by dsimp [θ]; ring
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨hθ_eq ▸ h0, (hθ_eq ▸ hpi).le⟩
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  rw [abs_lt, show (-1 < 2 * Real.cos θ ∧ 2 * Real.cos θ < 1) ↔
      (Real.cos (2 * Real.pi / 3) < Real.cos θ ∧ Real.cos θ < Real.cos (Real.pi / 3)) from by
    rw [hcos_2pi3, Real.cos_pi_div_three]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩,
    Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_mem,
    Real.strictAntiOn_cos.lt_iff_gt hθ_mem ⟨by positivity, by linarith [Real.pi_pos]⟩,
    and_comm]

/-- Normalizability characterization of the unnormalized zero-energy edge ansatz on
`ZigzagCylinderA L` ($L \neq 0$): it is $\ell^2$-summable iff $|2 \cos(\pi \ell / L)| < 1$. -/
theorem summable_cylinder_zero_energy_ansatz_iff {L : ℕ} [NeZero L] (ℓ : Fin L) :
    Summable (fun p : ZigzagCylinderA L ↦
      ‖((-2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 *
        Complex.exp (Complex.I * ((bulkK2 L ℓ * cylinderAPos p 1 : ℝ) : ℂ))‖ ^ 2) ↔
      |2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ))| < 1 := by
  set r : ℝ := |2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ))|
  have hnorm : ∀ p : ZigzagCylinderA L,
      ‖((-2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 *
        Complex.exp (Complex.I * ((bulkK2 L ℓ * cylinderAPos p 1 : ℝ) : ℂ))‖ ^ 2 =
        (r ^ 2) ^ p.2 := fun p ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show |-2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ))| = r by
        dsimp [r]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      show Complex.I * ((bulkK2 L ℓ * cylinderAPos p 1 : ℝ) : ℂ) =
        ((bulkK2 L ℓ * cylinderAPos p 1 : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← pow_mul, mul_comm p.2 2, pow_mul]
  simp_rw [hnorm]
  refine ⟨fun hs ↦ ?_, fun hr ↦ ?_⟩
  · have hinj : Function.Injective (fun n : ℕ ↦ ((0 : ZMod L), n) : ℕ → ZigzagCylinderA L) :=
      fun _ _ h ↦ congrArg Prod.snd h
    have hs_nat : Summable (fun n : ℕ ↦ (r ^ 2) ^ n) := hs.comp_injective hinj
    have hr2 : r ^ 2 < 1 := by
      simpa [abs_of_nonneg (sq_nonneg r)] using summable_geometric_iff_norm_lt_one.1 hs_nat
    nlinarith [abs_nonneg (2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)))]
  · have hr2 : r ^ 2 < 1 := by nlinarith [abs_nonneg (2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)))]
    change Summable (fun p : ZMod L × ℕ ↦ (r ^ 2) ^ p.2)
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ summable_geometric_of_lt_one (sq_nonneg r) hr2, ?_⟩
    simpa [tsum_geometric_of_lt_one (sq_nonneg r) hr2] using (hasSum_fintype _).summable

/-- Endpoint failure of $\ell^2$ normalizability on `ZigzagCylinderA L` when $3 \ell = L$ or
$3 \ell = 2 L$. -/
theorem not_summable_cylinder_ansatz_of_three_mul_eq {L : ℕ} [NeZero L] {ℓ : Fin L}
    (h : 3 * (ℓ : ℕ) = L ∨ 3 * (ℓ : ℕ) = 2 * L) :
    ¬Summable (fun p : ZigzagCylinderA L ↦
      ‖((-2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 *
        Complex.exp (Complex.I * ((bulkK2 L ℓ * cylinderAPos p 1 : ℝ) : ℂ))‖ ^ 2) := by
  rw [summable_cylinder_zero_energy_ansatz_iff]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rcases h with h1 | h2
  · have hθ : Real.pi * (ℓ : ℝ) / (L : ℝ) = Real.pi / 3 := by
      have hc : 3 * (ℓ : ℝ) = (L : ℝ) := by exact_mod_cast h1
      field_simp [hL]; linarith
    rw [hθ, Real.cos_pi_div_three]; norm_num
  · have hθ : Real.pi * (ℓ : ℝ) / (L : ℝ) = 2 * Real.pi / 3 := by
      have hc : 3 * (ℓ : ℝ) = 2 * (L : ℝ) := by exact_mod_cast h2
      field_simp [hL]; linarith
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    rw [hθ, hcos]; norm_num

/-- At the even-$L$ midpoint $2 \ell = L$, $\cos(\pi \ell / L) = 0$ so the geometric ansatz
vanishes on all interior columns $n + 1$ while remaining nonzero on the boundary $n = 0$
(excluded from `edgeModeFinset L` by $2 \ell \neq L$). -/
theorem cylinder_ansatz_midpoint {L : ℕ} [NeZero L] {ℓ : Fin L} (h : 2 * (ℓ : ℕ) = L)
    (m : ZMod L) (n : ℕ) :
    ((-2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ (n + 1) *
        Complex.exp (Complex.I * ((bulkK2 L ℓ * cylinderAPos (m, n + 1) 1 : ℝ) : ℂ)) = 0 ∧
      ((ℓ : ℕ) : ℤ) ∉ edgeModeFinset L := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hθ : Real.pi * (ℓ : ℝ) / (L : ℝ) = Real.pi / 2 := by
    have hc : 2 * (ℓ : ℝ) = (L : ℝ) := by exact_mod_cast h
    field_simp [hL]; linarith
  refine ⟨by rw [hθ, Real.cos_pi_div_two]; simp, ?_⟩
  rw [mem_edgeModeFinset]; omega

/-- Normalized discrete zero-energy edge-state wavefunction on `ZigzagCylinderA L`
for an allowed mode $\ell \in \mathrm{EdgeMode}\ L$. -/
noncomputable def cylinderEdgeWave {L : ℕ} (ℓ : EdgeMode L)
    (p : ZigzagCylinderA L) : ℂ :=
  ((Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) /
      Real.sqrt (L : ℝ) : ℝ) : ℂ) *
    ((-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 *
    Complex.exp (Complex.I *
      ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
        Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))

lemma cylinderEdgeWave_def {L : ℕ} (ℓ : EdgeMode L) (p : ZigzagCylinderA L) :
    cylinderEdgeWave ℓ p =
      ((Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) /
          Real.sqrt (L : ℝ) : ℝ) : ℂ) *
        ((-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 *
        Complex.exp (Complex.I *
          ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
            Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ) : ℝ) : ℂ)) := by rfl

/-- Representation of the `cylinderEdgeWave` phase in terms of the Euclidean $y$-coordinate
`cylinderAPos p 1`. -/
theorem cylinderEdgeWave_eq_exp_cylinderAPos {L : ℕ} [NeZero L] (ℓ : EdgeMode L)
    (p : ZigzagCylinderA L) :
    cylinderEdgeWave ℓ p =
      ((Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) /
          Real.sqrt (L : ℝ) : ℝ) : ℂ) *
        ((-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 *
        Complex.exp (Complex.I *
          ((2 * Real.pi * (ℓ.1 : ℝ) / (Real.sqrt 3 * (L : ℝ)) * cylinderAPos p 1 : ℝ) : ℂ)) := by
  rw [cylinderEdgeWave_def, cylinderAPos_one_apply]
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  congr 3; field_simp [hsqrt, hL]

private lemma edgeMode_bounds {L : ℕ} (ℓ : EdgeMode L) :
    0 < L ∧ 0 ≤ ℓ.1 ∧ ℓ.1 < (L : ℤ) := by
  have h := mem_edgeModeFinset.1 ℓ.2; omega

private lemma edgeMode_abs_two_cos_lt_one {L : ℕ} (ℓ : EdgeMode L) :
    |2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))| < 1 := by
  obtain ⟨hL, h0, hlt⟩ := edgeMode_bounds ℓ
  exact ((mem_edgeModeFinset_iff_cos hL h0 hlt).1 ℓ.2).1

private lemma edgeMode_one_sub_four_cos_sq_pos {L : ℕ} (ℓ : EdgeMode L) :
    0 < 1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 := by
  have h := (sq_lt_one_iff_abs_lt_one _).2 (edgeMode_abs_two_cos_lt_one ℓ)
  nlinarith

@[simp, grind =] lemma norm_cylinderEdgeWave {L : ℕ} (ℓ : EdgeMode L)
    (p : ZigzagCylinderA L) :
    ‖cylinderEdgeWave ℓ p‖ =
      Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) / Real.sqrt (L : ℝ) *
        |2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))| ^ p.2 := by
  rw [cylinderEdgeWave_def, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real]
  set φ : ℝ := 2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
    Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ)
  rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    show |-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))| =
      |2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))| by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]

private lemma exp_two_pi_intCast_zmod_val {L : ℕ} [NeZero L] (k z : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (L : ℝ) *
        (((z : ZMod L).val : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (L : ℝ) * (z : ℝ) : ℝ) : ℂ)) := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hval : (((z : ZMod L).val : ℤ) : ℝ) =
      (z : ℝ) - (L : ℝ) * ((z / (L : ℤ) : ℤ) : ℝ) := by
    have hdiv := Int.emod_add_mul_ediv z (L : ℤ)
    have hcast : ((z : ZMod L).val : ℤ) = z % (L : ℤ) := ZMod.val_intCast z
    have hint : ((z : ZMod L).val : ℤ) = z - (L : ℤ) * (z / (L : ℤ)) := by omega
    exact_mod_cast hint
  have hv2 : ((z : ZMod L).val : ℝ) = (((z : ZMod L).val : ℤ) : ℝ) := by push_cast; rfl
  rw [hv2, hval,
    show 2 * Real.pi * (k : ℝ) / (L : ℝ) * ((z : ℝ) - (L : ℝ) * ((z / (L : ℤ) : ℤ) : ℝ)) =
      2 * Real.pi * (k : ℝ) / (L : ℝ) * (z : ℝ) +
        ((-(k * (z / (L : ℤ))) : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; field_simp [hL_ne]; ring]
  push_cast
  rw [mul_add, Complex.exp_add]
  have hexp : Complex.exp (Complex.I * ((-(k * ((z / (L : ℤ) : ℤ) : ℂ))) * (2 * ↑Real.pi))) =
      1 := by
    have h := Complex.exp_int_mul_two_pi_mul_I (-(k * (z / (L : ℤ))))
    push_cast at h
    convert h using 2
    ring
  rw [hexp, mul_one]

/-- Zero-energy tight-binding difference equation on the $L$-periodic cylinder for
`cylinderEdgeWave` at every $B$-site $(m, n) \in \mathrm{ZigzagCylinderB}\ L$ (column $n + 1$). -/
theorem sum_cylinderEdgeWave_neighbours_eq_zero {L : ℕ} [NeZero L] (ℓ : EdgeMode L)
    (m : ZMod L) (n : ℕ) :
    cylinderEdgeWave ℓ (m, n + 1) + cylinderEdgeWave ℓ (m - 1, n) + cylinderEdgeWave ℓ (m, n) =
      0 := by
  rw [cylinderEdgeWave_def ℓ (m, n + 1), cylinderEdgeWave_def ℓ (m - 1, n),
    cylinderEdgeWave_def ℓ (m, n)]
  dsimp only
  set θ : ℝ := Real.pi * (ℓ.1 : ℝ) / (L : ℝ)
  set C : ℂ := ((Real.sqrt (1 - 4 * Real.cos θ ^ 2) / Real.sqrt (L : ℝ) : ℝ) : ℂ)
  have hm1_cast : (((m.val : ℤ) - 1 : ℤ) : ZMod L) = m - 1 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
  have hexp_m1 : Complex.exp (Complex.I *
      ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * ((m - 1).val : ℝ) - θ * (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
        ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * ((m.val : ℝ) - 1) - θ * (n : ℝ) : ℝ) : ℂ)) := by
    rw [← hm1_cast,
      show ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) *
          (((((m.val : ℤ) - 1 : ℤ) : ZMod L).val : ℝ)) - θ * (n : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) *
          (((((m.val : ℤ) - 1 : ℤ) : ZMod L).val : ℝ)) : ℝ) : ℂ) - (θ * (n : ℝ) : ℂ) by
          push_cast; ring,
      mul_sub, Complex.exp_sub, exp_two_pi_intCast_zmod_val ℓ.1 ((m.val : ℤ) - 1),
      ← Complex.exp_sub]
    congr 1; push_cast; ring
  rw [hexp_m1]
  set φ₀ : ℝ := 2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (m.val : ℝ) - θ * ((n : ℝ) + 1)
  have hp1 : 2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (m.val : ℝ) - θ * ((n + 1 : ℕ) : ℝ) = φ₀ := by
    dsimp [φ₀]; push_cast; rfl
  have hp2 : 2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * ((m.val : ℝ) - 1) - θ * (n : ℝ) = φ₀ - θ := by
    dsimp [φ₀, θ]; ring
  have hp3 : 2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (m.val : ℝ) - θ * (n : ℝ) = φ₀ + θ := by
    dsimp [φ₀, θ]; ring
  rw [hp1, hp2, hp3,
    show Complex.I * ((φ₀ - θ : ℝ) : ℂ) =
      Complex.I * (φ₀ : ℂ) + -(Complex.I * (θ : ℂ)) by push_cast; ring,
    show Complex.I * ((φ₀ + θ : ℝ) : ℂ) =
      Complex.I * (φ₀ : ℂ) + (Complex.I * (θ : ℂ)) by push_cast; ring,
    Complex.exp_add, Complex.exp_add]
  have hcos : Complex.exp (-(Complex.I * (θ : ℂ))) + Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos,
      show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring,
      show -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) by ring, add_comm]
  have hpow : ((-2 * Real.cos θ : ℝ) : ℂ) ^ (n + 1) =
      ((-2 * Real.cos θ : ℝ) : ℂ) ^ n * ((-2 * Real.cos θ : ℝ) : ℂ) := pow_succ _ _
  have hneg2 : ((-2 * Real.cos θ : ℝ) : ℂ) = -((2 * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
  have hadd : ((-2 * Real.cos θ : ℝ) : ℂ) +
      (Complex.exp (-(Complex.I * (θ : ℂ))) + Complex.exp (Complex.I * (θ : ℂ))) = 0 := by
    rw [hcos, hneg2, neg_add_cancel]
  rw [hpow]
  linear_combination C * ((-2 * Real.cos θ : ℝ) : ℂ) ^ n * Complex.exp (Complex.I * (φ₀ : ℂ)) * hadd

/-- Pointwise bilinear product expansion of $\phi_\ell^{(0)*}(m, n)\, \phi_{\ell'}^{(0)}(m, n)$
on `ZigzagCylinderA L`, separating longitudinal Fourier harmonics in $m$ from transverse powers
in $n$. -/
theorem star_cylinderEdgeWave_mul {L : ℕ} (ℓ ℓ' : EdgeMode L) (m : ZMod L) (n : ℕ) :
    star (cylinderEdgeWave ℓ (m, n)) * cylinderEdgeWave ℓ' (m, n) =
      ((Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) *
          (1 - 4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) ^ 2)) / (L : ℝ) : ℝ) : ℂ) *
        ((4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) *
          Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ n *
        Complex.exp (Complex.I *
          ((2 * Real.pi * ((ℓ'.1 - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (m.val : ℝ) -
            Real.pi * ((ℓ'.1 - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (n : ℝ) : ℝ) : ℂ)) := by
  rw [cylinderEdgeWave_def ℓ (m, n), cylinderEdgeWave_def ℓ' (m, n)]
  dsimp only
  have hpos1 := (edgeMode_one_sub_four_cos_sq_pos ℓ).le
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hnorm_prod :
      (Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) / Real.sqrt (L : ℝ)) *
        (Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) ^ 2) / Real.sqrt (L : ℝ)) =
      Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) *
          (1 - 4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) ^ 2)) / (L : ℝ) := by
    rw [div_mul_div_comm, ← Real.sqrt_mul hpos1, Real.mul_self_sqrt hL_nn]
  simp only [RCLike.star_def, map_mul, map_pow, Complex.conj_ofReal]
  set φ₁ : ℝ := 2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (m.val : ℝ) -
    Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (n : ℝ)
  set φ₂ : ℝ := 2 * Real.pi * (ℓ'.1 : ℝ) / (L : ℝ) * (m.val : ℝ) -
    Real.pi * (ℓ'.1 : ℝ) / (L : ℝ) * (n : ℝ)
  have hexp_conj : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ₁ : ℂ))) =
      Complex.exp (-(Complex.I * (φ₁ : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1; simp
  set a₁ : ℝ := Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) / Real.sqrt (L : ℝ)
  set a₂ : ℝ :=
    Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) ^ 2) / Real.sqrt (L : ℝ)
  set b₁ : ℝ := -2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))
  set b₂ : ℝ := -2 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ))
  have hmul :
      ((a₁ : ℂ) * (b₁ : ℂ) ^ n * Complex.exp (-(Complex.I * (φ₁ : ℂ)))) *
        ((a₂ : ℂ) * (b₂ : ℂ) ^ n * Complex.exp (Complex.I * (φ₂ : ℂ))) =
      ((a₁ * a₂ : ℝ) : ℂ) * ((b₁ * b₂ : ℝ) : ℂ) ^ n *
        (Complex.exp (-(Complex.I * (φ₁ : ℂ))) * Complex.exp (Complex.I * (φ₂ : ℂ))) := by
    rw [Complex.ofReal_mul a₁ a₂, Complex.ofReal_mul b₁ b₂, mul_pow]
    ring
  rw [hexp_conj, hmul]
  dsimp only [a₁, a₂, b₁, b₂]
  rw [hnorm_prod, ← Complex.exp_add]
  have hb_eq : (-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))) *
      (-2 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ))) =
      4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) *
        Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) := by ring
  have hφ_eq : -(Complex.I * (φ₁ : ℂ)) + Complex.I * (φ₂ : ℂ) =
      Complex.I * ((2 * Real.pi * ((ℓ'.1 - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (m.val : ℝ) -
        Real.pi * ((ℓ'.1 - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (n : ℝ) : ℝ) : ℂ) := by
    dsimp [φ₁, φ₂]; push_cast; ring
  rw [hb_eq, hφ_eq]

/-- Exponential $\ell^1$ summability of `cylinderEdgeWave ℓ` over `ZigzagCylinderA L`. -/
theorem summable_norm_cylinderEdgeWave {L : ℕ} [NeZero L] (ℓ : EdgeMode L) :
    Summable (fun p : ZigzagCylinderA L ↦ ‖cylinderEdgeWave ℓ p‖) := by
  simp_rw [norm_cylinderEdgeWave]
  have hr := edgeMode_abs_two_cos_lt_one ℓ
  set r := |2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))|
  set c := Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) / Real.sqrt (L : ℝ)
  have hc : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change Summable (fun p : ZMod L × ℕ ↦ c * r ^ p.2)
  rw [summable_prod_of_nonneg (fun _ ↦ mul_nonneg hc (pow_nonneg (abs_nonneg _) _))]
  refine ⟨fun _ ↦ (summable_geometric_of_lt_one (abs_nonneg _) hr).mul_left c, ?_⟩
  simpa [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg _) hr] using
    (hasSum_fintype _).summable

/-- Exponential $\ell^2$ summability of `cylinderEdgeWave ℓ` over `ZigzagCylinderA L`. -/
theorem summable_norm_sq_cylinderEdgeWave {L : ℕ} [NeZero L] (ℓ : EdgeMode L) :
    Summable (fun p : ZigzagCylinderA L ↦ ‖cylinderEdgeWave ℓ p‖ ^ 2) := by
  have hr := edgeMode_abs_two_cos_lt_one ℓ
  set r := |2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))|
  have hr2 : r ^ 2 < 1 := by nlinarith [abs_nonneg (2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)))]
  set c := (Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) /
    Real.sqrt (L : ℝ)) ^ 2
  have heq : ∀ p : ZigzagCylinderA L, ‖cylinderEdgeWave ℓ p‖ ^ 2 = c * (r ^ 2) ^ p.2 := fun p ↦ by
    rw [norm_cylinderEdgeWave, mul_pow, ← pow_mul, mul_comm p.2 2, pow_mul]
  simp_rw [heq]
  change Summable (fun p : ZMod L × ℕ ↦ c * (r ^ 2) ^ p.2)
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  refine ⟨fun _ ↦ (summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left c, ?_⟩
  simpa [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2] using
    (hasSum_fintype _).summable

/-- Absolute $\ell^1$ summability of pairwise products `star (cylinderEdgeWave ℓ p) *
cylinderEdgeWave ℓ' p` over `ZigzagCylinderA L`. -/
theorem summable_norm_star_cylinderEdgeWave_mul {L : ℕ} [NeZero L] (ℓ ℓ' : EdgeMode L) :
    Summable (fun p : ZigzagCylinderA L ↦
      ‖star (cylinderEdgeWave ℓ p) * cylinderEdgeWave ℓ' p‖) := by
  have hle : ∀ p : ZigzagCylinderA L,
      ‖star (cylinderEdgeWave ℓ p) * cylinderEdgeWave ℓ' p‖ ≤
        ‖cylinderEdgeWave ℓ p‖ ^ 2 + ‖cylinderEdgeWave ℓ' p‖ ^ 2 := fun p ↦ by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖cylinderEdgeWave ℓ p‖ - ‖cylinderEdgeWave ℓ' p‖)]
  exact ((summable_norm_sq_cylinderEdgeWave ℓ).add
    (summable_norm_sq_cylinderEdgeWave ℓ')).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle

lemma summable_cylinderEdgeWave_mul_star {L : ℕ} [NeZero L] (ℓ ℓ' : EdgeMode L) :
    Summable (fun p : ZigzagCylinderA L ↦ cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' p)) :=
  Summable.of_norm <| by
    simpa only [norm_mul, norm_star, mul_comm] using summable_norm_star_cylinderEdgeWave_mul ℓ' ℓ

private lemma sum_zmod_exp_two_pi_I {L : ℕ} [NeZero L] {d : ℤ}
    (hd_gt : -(L : ℤ) < d) (hd_lt : d < (L : ℤ)) :
    ∑ m : ZMod L,
        Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ)) =
      if d = 0 then (L : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [ZMod.card]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hd0)]
    set ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ))
    have hpow : ∀ m : ZMod L,
        Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ)) =
          ω ^ m.val := fun m ↦ by
      dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hsum_fin : ∑ m : ZMod L, ω ^ m.val = ∑ j ∈ Finset.range L, ω ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (ZMod.finEquiv L).symm.toEquiv _ _ fun m ↦ ?_
      have hm : (((ZMod.finEquiv L).symm.toEquiv m).val : ℕ) = m.val := by
        cases L with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ n => rfl
      rw [hm]
    rw [hsum_fin]
    have hω_ne : ω ≠ 1 := by
      intro h1
      dsimp [ω] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
      have hn_re : 2 * Real.pi * (d : ℝ) / (L : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have hmul : Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ) =
            Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          rw [hn]; push_cast; ring
        exact Complex.ofReal_injective (mul_left_cancel₀ hI_ne hmul)
      have hd_eq : (d : ℝ) = (n : ℝ) * (L : ℝ) := by
        have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hL_pos.ne'] at hn_re; nlinarith [Real.pi_pos]
      have hd_int : d = n * (L : ℤ) := by exact_mod_cast hd_eq
      have hL_int : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hd_int
        exact hd0 hd_int
      rcases lt_or_gt_of_ne hn0 with hn_neg | hn_pos
      · have hle : n * (L : ℤ) ≤ -(L : ℤ) := by nlinarith
        omega
      · have hge : (L : ℤ) ≤ n * (L : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hω_ne]
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hωL : ω ^ L = 1 := by
      dsimp [ω]; rw [← Complex.exp_nat_mul]
      have hexp_arg : (L : ℂ) * (Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
          (d : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp [hL_ne]
      rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hωL, sub_self, zero_div]

/-- Exact $\ell^2$ orthonormality of the discrete cylinder edge wavefunctions on
`ZigzagCylinderA L`. -/
theorem tsum_cylinderEdgeWave_mul_star {L : ℕ} [NeZero L] (ℓ ℓ' : EdgeMode L) :
    ∑' p : ZigzagCylinderA L, cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' p) =
      if ℓ = ℓ' then 1 else 0 := by
  have hs : Summable (fun p : ZigzagCylinderA L ↦
      cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' p)) :=
    summable_cylinderEdgeWave_mul_star ℓ ℓ'
  let f : ZMod L × ℕ → ℂ := fun p ↦ cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' p)
  have hsf : Summable f := hs
  have hprod : (∑' p : ZigzagCylinderA L, cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' p)) =
      ∑' (n : ℕ) (m : ZMod L), cylinderEdgeWave ℓ (m, n) * star (cylinderEdgeWave ℓ' (m, n)) := by
    calc
      (∑' p : ZigzagCylinderA L, cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ' p))
        = ∑' p : ℕ × ZMod L, f p.swap := (Equiv.prodComm ℕ (ZMod L)).tsum_eq f |>.symm
      _ = ∑' (n : ℕ) (m : ZMod L), f (m, n) := hsf.prod_symm.tsum_prod
  rw [hprod]
  have hinner : ∀ n : ℕ,
      (∑' m : ZMod L, cylinderEdgeWave ℓ (m, n) * star (cylinderEdgeWave ℓ' (m, n))) =
        if ℓ = ℓ' then
          ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) *
            ((4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) ^ n
        else 0 := fun n ↦ by
    rw [tsum_fintype]
    have hcomm : ∀ m : ZMod L,
        cylinderEdgeWave ℓ (m, n) * star (cylinderEdgeWave ℓ' (m, n)) =
          star (cylinderEdgeWave ℓ' (m, n)) * cylinderEdgeWave ℓ (m, n) := fun _ ↦ mul_comm _ _
    simp_rw [hcomm, star_cylinderEdgeWave_mul]
    set A : ℂ := ((Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) ^ 2) *
        (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2)) / (L : ℝ) : ℝ) : ℂ) *
      ((4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) *
        Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ n
    set φn : ℂ := Complex.exp (Complex.I *
      ((-Real.pi * ((ℓ.1 - ℓ'.1 : ℤ) : ℝ) / (L : ℝ) * (n : ℝ) : ℝ) : ℂ))
    have hsplit : ∀ m : ZMod L,
        ((Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) ^ 2) *
            (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2)) / (L : ℝ) : ℝ) : ℂ) *
          ((4 * Real.cos (Real.pi * (ℓ'.1 : ℝ) / (L : ℝ)) *
            Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ n *
          Complex.exp (Complex.I *
            ((2 * Real.pi * ((ℓ.1 - ℓ'.1 : ℤ) : ℝ) / (L : ℝ) * (m.val : ℝ) -
              Real.pi * ((ℓ.1 - ℓ'.1 : ℤ) : ℝ) / (L : ℝ) * (n : ℝ) : ℝ) : ℂ)) =
          (A * φn) * Complex.exp (Complex.I *
            ((2 * Real.pi * ((ℓ.1 - ℓ'.1 : ℤ) : ℝ) / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ)) := fun m ↦ by
      change A * _ = (A * φn) * _
      dsimp [φn]
      rw [mul_assoc A, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl (fun m _ ↦ hsplit m), ← Finset.mul_sum]
    obtain ⟨hL_pos, hℓ0, hℓL⟩ := edgeMode_bounds ℓ
    obtain ⟨_, hℓ'0, hℓ'L⟩ := edgeMode_bounds ℓ'
    rw [sum_zmod_exp_two_pi_I (by omega) (by omega)]
    by_cases heq : ℓ = ℓ'
    · subst heq
      have hpos := (edgeMode_one_sub_four_cos_sq_pos ℓ).le
      have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      have hφn1 : φn = 1 := by
        dsimp [φn]
        have hz : -Real.pi * ((ℓ.1 - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (n : ℝ) = 0 := by simp
        rw [hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
        ite_eq_left_iff.2 (fun h ↦ absurd (sub_self _) h), hφn1, mul_one]
      dsimp [A]
      have hsq : Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) *
          (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2)) =
          1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 := Real.sqrt_mul_self hpos
      have hcos2 : 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) *
          Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) =
          4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 := by ring
      rw [hsq, hcos2]
      have hc : (((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) / (L : ℝ) : ℝ) : ℂ) *
          ((4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) ^ n * (L : ℂ) =
          ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) *
            ((4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) ^ n := by
        push_cast; field_simp [hL_ne]
      exact hc
    · have hd_ne : ℓ.1 - ℓ'.1 ≠ 0 := fun h ↦ heq (Subtype.ext (sub_eq_zero.1 h))
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h heq),
        ite_eq_right_iff.2 (fun h ↦ absurd h hd_ne), mul_zero]
  have hinner' : (∑' (n : ℕ),
      (∑' m : ZMod L, cylinderEdgeWave ℓ (m, n) * star (cylinderEdgeWave ℓ' (m, n)))) =
      ∑' (n : ℕ), (if ℓ = ℓ' then
        ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) *
          ((4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) ^ n
      else 0) := tsum_congr hinner
  rw [hinner']
  by_cases heq : ℓ = ℓ'
  · subst heq
    rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
    set q : ℝ := 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2
    have hq_lt : q < 1 := by linarith [edgeMode_one_sub_four_cos_sq_pos ℓ]
    have hq_nn : 0 ≤ q := by dsimp [q]; positivity
    have hcast : ∀ n : ℕ,
        ((1 - q : ℝ) : ℂ) * ((q : ℝ) : ℂ) ^ n = (((1 - q) * q ^ n : ℝ) : ℂ) := fun n ↦ by
      push_cast; rfl
    have htsum_eq : (∑' n : ℕ, if ℓ = ℓ then ((1 - q : ℝ) : ℂ) * ((q : ℝ) : ℂ) ^ n else 0) =
        ∑' n : ℕ, (((1 - q) * q ^ n : ℝ) : ℂ) := by
      refine tsum_congr fun n ↦ ?_
      rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), hcast]
    rw [htsum_eq, ← Complex.ofReal_tsum, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt,
      mul_inv_cancel₀ (by linarith : 1 - q ≠ 0), Complex.ofReal_one]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h heq)]
    have hfn : ∀ n : ℕ,
        (if ℓ = ℓ' then ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) *
          ((4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) ^ n else 0) = 0 :=
      fun n ↦ ite_eq_right_iff.2 (fun h ↦ absurd h heq)
    simp_rw [hfn, tsum_zero]

/-- Each discrete cylinder edge wavefunction `cylinderEdgeWave ℓ` has unit $\ell^2$ norm. -/
theorem tsum_norm_sq_cylinderEdgeWave {L : ℕ} [NeZero L] (ℓ : EdgeMode L) :
    ∑' p : ZigzagCylinderA L, ‖cylinderEdgeWave ℓ p‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (tsum_cylinderEdgeWave_mul_star ℓ ℓ)
  rw [ite_eq_left_iff.2 (fun hne ↦ absurd rfl hne), Complex.one_re,
    Complex.re_tsum (summable_cylinderEdgeWave_mul_star ℓ ℓ)] at h
  rw [← h]
  refine tsum_congr fun p ↦ ?_
  have hc :
      (cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ p)).re = ‖cylinderEdgeWave ℓ p‖ ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact hc.symm

/-! ### 3. Edge momentum zone and continuum / discrete edge-band projectors -/

/-- Edge-mode $k_2$-integration interval
$\bigl(-\frac{2\pi}{3\sqrt{3}}, \frac{4\pi}{3\sqrt{3}}\bigr]$ matching the $k_2$-projection of
`brillouinZone` and `brillouinHalfZone`. -/
noncomputable def edgeK2Zone : Set ℝ :=
  Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3))

lemma edgeK2Zone_def :
    edgeK2Zone =
      Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) := by rfl

lemma measurableSet_edgeK2Zone : MeasurableSet edgeK2Zone := by
  rw [edgeK2Zone_def]; exact measurableSet_Ioc

@[simp, grind =] lemma mem_edgeK2Zone {k₂ : ℝ} :
    k₂ ∈ edgeK2Zone ↔
      k₂ ∈ Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) := Iff.rfl

lemma edgeK2Zone_le :
    -2 * Real.pi / (3 * Real.sqrt 3) ≤ 4 * Real.pi / (3 * Real.sqrt 3) :=
  div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)

/-- Continuum zero-energy edge-state projector
$P_{\mathrm{edge}}(A(m, n), A(m', n')) = \int dk_2\, \phi^{(0)}(k_2; A(m, n))\,
\phi^{(0)*}(k_2; A(m', n'))$. -/
noncomputable def edgeProjectorA (m : ℤ) (n : ℕ) (m' : ℤ) (n' : ℕ) : ℂ :=
  ∫ k₂ in edgeK2Zone, edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n')

lemma edgeProjectorA_def (m : ℤ) (n : ℕ) (m' : ℤ) (n' : ℕ) :
    edgeProjectorA m n m' n' =
      ∫ k₂ in edgeK2Zone, edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n') := by rfl

/-- Discrete $L$-periodic cylinder zero-energy edge-state projector
$P_{\mathrm{edge}}^{(L)}(p, q) = \sum_{\ell \in \mathrm{EdgeMode}\ L} \phi_\ell^{(0)}(p)\,
\phi_\ell^{(0)*}(q)$. -/
noncomputable def cylinderEdgeProjector {L : ℕ}
    (p q : ZigzagCylinderA L) : ℂ :=
  ∑ ℓ : EdgeMode L, cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ q)

lemma cylinderEdgeProjector_def {L : ℕ} (p q : ZigzagCylinderA L) :
    cylinderEdgeProjector p q =
      ∑ ℓ : EdgeMode L, cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ q) := by rfl

private noncomputable def edgeModeReflect {L : ℕ} (ℓ : EdgeMode L) : EdgeMode L :=
  ⟨(L : ℤ) - ℓ.1, sub_mem_edgeModeFinset_iff.2 ℓ.2⟩

private lemma edgeModeReflect_involutive {L : ℕ} :
    Function.Involutive (edgeModeReflect (L := L)) := fun ℓ ↦ by
  apply Subtype.ext; dsimp [edgeModeReflect]; ring

private lemma cylinderEdgeWave_edgeModeReflect {L : ℕ} [NeZero L] (ℓ : EdgeMode L)
    (p : ZigzagCylinderA L) :
    cylinderEdgeWave (edgeModeReflect ℓ) p = star (cylinderEdgeWave ℓ p) := by
  rw [cylinderEdgeWave_def, cylinderEdgeWave_def]
  dsimp only [edgeModeReflect]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hθ : Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ) =
      Real.pi - Real.pi * (ℓ.1 : ℝ) / (L : ℝ) := by
    push_cast; field_simp [hL_ne]
  have hcos : Real.cos (Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ)) =
      -Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) := by
    rw [hθ, Real.cos_pi_sub]
  have hamp : Real.sqrt (1 - 4 * Real.cos (Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ)) ^ 2) =
      Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) := by
    rw [hcos, neg_sq]
  have hpow :
      ((-2 * Real.cos (Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 =
        ((-1 : ℂ) ^ p.2) * ((-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2 := by
    rw [hcos, show -2 * -Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) =
        (-1 : ℝ) * (-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ))) by ring]
    push_cast; rw [mul_pow]
  have hphase :
      Complex.exp (Complex.I *
        ((2 * Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
          Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (p.2 : ℝ) : ℝ) : ℂ)) =
        ((-1 : ℂ) ^ p.2) * Complex.exp (-(Complex.I *
          ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
            Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))) := by
    have harg :
        2 * Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
          Real.pi * (((L : ℤ) - ℓ.1 : ℤ) : ℝ) / (L : ℝ) * (p.2 : ℝ) =
        ((p.1.val : ℝ) * (2 * Real.pi) - Real.pi * (p.2 : ℝ)) +
          -(2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
            Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ)) := by
      push_cast; field_simp [hL_ne]; ring
    rw [harg]
    push_cast
    rw [mul_add, mul_sub, Complex.exp_add, Complex.exp_sub]
    have h1 : Complex.exp (Complex.I * ((p.1.val : ℂ) * (2 * ↑Real.pi))) = 1 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        Complex.exp_nat_mul_two_pi_mul_I p.1.val
    have h2 : Complex.exp (Complex.I * ((Real.pi : ℂ) * (p.2 : ℂ))) = (-1 : ℂ) ^ p.2 := by
      rw [show Complex.I * ((Real.pi : ℂ) * (p.2 : ℂ)) = (p.2 : ℂ) * (↑Real.pi * Complex.I) by
        ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hinv : ((-1 : ℂ) ^ p.2)⁻¹ = (-1 : ℂ) ^ p.2 := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [h1, h2, one_div, hinv, mul_neg]
  simp only [RCLike.star_def, map_mul, map_pow, Complex.conj_ofReal]
  have hexp_conj : (starRingEnd ℂ) (Complex.exp (Complex.I *
      ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
        Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I *
        ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.1.val : ℝ) -
          Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1
    simp [map_div₀, map_sub, map_mul, map_ofNat]
  rw [hamp, hpow, hphase, hexp_conj]
  set r₁ : ℂ := ((Real.sqrt (1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) ^ 2) /
      Real.sqrt (L : ℝ) : ℝ) : ℂ)
  set r₂ : ℂ := ((-2 * Real.cos (Real.pi * (ℓ.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ p.2
  set e₁ : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (ℓ.1 : ℝ) / (L : ℝ) *
      (p.1.val : ℝ) - Real.pi * (ℓ.1 : ℝ) / (L : ℝ) * (p.2 : ℝ) : ℝ) : ℂ)))
  have hsq1 : ((-1 : ℂ) ^ p.2) * ((-1 : ℂ) ^ p.2) = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * -1 = 1 by ring, one_pow]
  calc
    r₁ * ((-1 : ℂ) ^ p.2 * r₂) * ((-1 : ℂ) ^ p.2 * e₁)
      = r₁ * r₂ * e₁ * (((-1 : ℂ) ^ p.2) * ((-1 : ℂ) ^ p.2)) := by ring
    _ = r₁ * r₂ * e₁ := by rw [hsq1, mul_one]

/-- Symmetry $P_{\mathrm{edge}}^{(L)}(p, q) = P_{\mathrm{edge}}^{(L)}(q, p)$ via the reflection
involution $\ell \mapsto L - \ell$. -/
theorem cylinderEdgeProjector_symm {L : ℕ} [NeZero L] (p q : ZigzagCylinderA L) :
    cylinderEdgeProjector p q = cylinderEdgeProjector q p := by
  rw [cylinderEdgeProjector_def, cylinderEdgeProjector_def]
  have hbij : Function.Bijective (edgeModeReflect (L := L)) :=
    edgeModeReflect_involutive.bijective
  calc
    ∑ ℓ : EdgeMode L, cylinderEdgeWave ℓ p * star (cylinderEdgeWave ℓ q)
      = ∑ ℓ : EdgeMode L,
          cylinderEdgeWave (edgeModeReflect ℓ) p * star (cylinderEdgeWave (edgeModeReflect ℓ) q) :=
        (Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl)).symm
    _ = ∑ ℓ : EdgeMode L, cylinderEdgeWave ℓ q * star (cylinderEdgeWave ℓ p) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [cylinderEdgeWave_edgeModeReflect, cylinderEdgeWave_edgeModeReflect, star_star, mul_comm]

/-- Reality of the discrete cylinder edge-band projector:
$(P_{\mathrm{edge}}^{(L)}(p, q)).\mathrm{im} = 0$. -/
@[simp] theorem cylinderEdgeProjector_im {L : ℕ} [NeZero L] (p q : ZigzagCylinderA L) :
    (cylinderEdgeProjector p q).im = 0 := by
  have hconj : star (cylinderEdgeProjector p q) = cylinderEdgeProjector p q := by
    calc
      star (cylinderEdgeProjector p q)
        = cylinderEdgeProjector q p := by
          rw [cylinderEdgeProjector_def, cylinderEdgeProjector_def, RCLike.star_def, map_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [map_mul, ← RCLike.star_def, star_star, mul_comm]
      _ = cylinderEdgeProjector p q := cylinderEdgeProjector_symm q p
  have him := congrArg Complex.im hconj
  rw [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- Symmetry (Hermiticity) of the continuum edge-band projector `edgeProjectorA`. -/
theorem star_edgeProjectorA (m : ℤ) (n : ℕ) (m' : ℤ) (n' : ℕ) :
    star (edgeProjectorA m n m' n') = edgeProjectorA m' n' m n := by
  rw [edgeProjectorA_def, edgeProjectorA_def, RCLike.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_edgeK2Zone fun k₂ _ ↦ ?_
  rw [map_mul, ← RCLike.star_def, star_star, mul_comm]

/-- Reality of the diagonal continuum edge occupation density `edgeProjectorA m n m n`. -/
@[simp] theorem edgeProjectorA_self_im (m : ℤ) (n : ℕ) :
    (edgeProjectorA m n m n).im = 0 := by
  have h := congrArg Complex.im (star_edgeProjectorA m n m n)
  rw [RCLike.star_def, Complex.conj_im] at h
  linarith

end Papers.arxiv_2211_09282
