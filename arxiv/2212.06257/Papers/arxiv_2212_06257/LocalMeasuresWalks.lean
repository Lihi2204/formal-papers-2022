module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v1), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06257.Defs
public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient

/-!
# Local Network Measures, Matrix Powers, and Walks

Formalization of local complex-network measures (normalized node strength, phase coherence bounds,
weighted nearest-neighbor degree, weighted local clustering coefficient, and triad examples) and
walk expansions of matrix powers (including the Hermitian $e^{\pm \mathrm{i}\pi/3}$ triad,
Aharonov–Bohm reciprocal phases, and anyon exchange phases) from Böttcher and Porter,
*Complex networks with complex weights* (`arXiv:2212.06257v1`).

## Main declarations

- `normNodeStrength_unit_polar`, `normSq_normNodeStrength_unit_polar`,
  `normSq_normNodeStrength_le_sq`, `normSq_normNodeStrength_le_one`,
  `normSq_normNodeStrength_eq_one_of_const_phase`, `normNodeStrength_roots_of_unity_eq_zero`,
  `normSq_normNodeStrength_eq_sq_of_const_phase`, `normSq_normNodeStrength_bounds`,
  `erratum_sec3_const_phase_counterexample`, `erratum_sec3_balanced_phase_counterexample`:
  normalized node strength, sharp non-strict phase coherence bounds, and counterexamples to the
  unconditional strict inequalities in Section III (line 365).
- `weightedNearestNeighborDegree_re_im`, `weightedNearestNeighborDegree_const_weight`: real and
  imaginary decomposition and constant-weight reduction of weighted nearest-neighbor degree.
- `nodeDegree_adjMatrix_eq_degree`, `localClusteringCoeff_adjMatrix_eq_vertexClusteringCoeff`,
  `localClusteringCoeff_adjMatrix_nonneg`, `localClusteringCoeff_adjMatrix_le_one`,
  `maxEdgeWeightNorm_nonneg`, `norm_le_maxEdgeWeightNorm`, `maxEdgeWeightNorm_const_pos_adj`:
  canonical `SimpleGraph.vertexClusteringCoeff` bridge and edge-weight norm maximum bounds.
- `triadAdj`, `fig3aTriadWeight`, `fig3bTriadWeight`, `complexLocalClusteringCoeff_pos_real_weight`,
  `complexLocalClusteringCoeff_pos_real_weight_max`,
  `complexLocalClusteringCoeff_adjMatrix_pos_real_weight`,
  `complexLocalClusteringCoeff_adjMatrix_pos_real_weight_max`,
  `complexLocalClusteringCoeff_im_eq_zero_of_isHermitian`, `fig3a_directed_triad_clustering`,
  `fig3b_bidirectional_triad_clustering`, `erratum_fig3a_principal_branch_counterexample`,
  `erratum_fig3b_principal_branch_counterexample`: weighted local clustering, triad evaluations,
  and principal cube-root branch-cut counterexamples for Eq. (20) and Fig. 3.
- `matrix_pow_succ_apply_eq_walkWeightSum`, `exp_pi_div_three_mul_conj`,
  `exp_pi_div_three_add_conj`, `fig1bTriadAdj`, `fig1bTriadWeight`, `fig1b_triad_matrix_sq`,
  `erratum_clustering_hermitian_im_counterexample`, `aharonovBohm_reciprocal_walk_phase`,
  `anyonExchangePhase`, `anyon_exchange_phase_bounds`: walk expansion of matrix powers, $3 \times 3$
  Hermitian triad square (Eq. (22)), imaginary clustering branch-cut counterexample on the Fig. 1(b)
  triad, and directional phases (Eq. (21)).

## Source correspondence

- `cplx-weights.tex`, Section III (,
  lines 329–406, Eqs. (14)–(20)), Section IV (, lines 410–451,
  Eqs. (21)–(22)), `fig1-LB-072323.png` panel (b), and `fig3-LB-072323.png`.

## Formalization Notes

- Section III (`cplx-weights.tex`, line 365): unlike line 363 for `r_{ij} = 1`, line 365 writes the
  strict inequalities `0 < |s̄_i|^2 < r^2` and `0 < |s̄_i|^2 < r_max^2` without repeating the
  constant-phase (`= r^2`) and balanced-phase (`= 0`) boundary exclusions. See
  `normSq_normNodeStrength_eq_sq_of_const_phase`, `normSq_normNodeStrength_bounds`,
  `erratum_sec3_const_phase_counterexample`, and `erratum_sec3_balanced_phase_counterexample`.
- Section III (`cplx-weights.tex`, Eq. (20), Fig. 3, and line 405): under the principal complex
  cube root `z^(1/3)`, the Fig. 3(a) identity `c_0^w = exp(i φ)` holds for `-π/3 < φ ≤ π/3`
  (failing at `φ = 2π/3`), the Fig. 3(b) identity `c_0^w = cos(φ)` holds for `-π/3 < φ < π/3`
  (failing at `φ = π/2`), and the line-405 claim that opposing cycle phases always give
  `Im(c_i^w) = 0` fails when a closed triad product hits the branch cut `(-∞, 0)`, as on the
  Fig. 1(b) triad with phases `±π/3` where `Im(c_0^w) = √3 / 2 ≠ 0`. See
  `fig3a_directed_triad_clustering`, `fig3b_bidirectional_triad_clustering`,
  `complexLocalClusteringCoeff_im_eq_zero_of_isHermitian`,
  `erratum_fig3a_principal_branch_counterexample`, `erratum_fig3b_principal_branch_counterexample`,
  and `erratum_clustering_hermitian_im_counterexample`.
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators ComplexConjugate Matrix

public section

section NormalizedNodeStrength

variable {V : Type*}

private lemma entry_eq_adj_mul_exp_of_unit_polar
    {A : Matrix V V ℝ} {W : Matrix V V ℂ} {r φ : V → V → ℝ}
    (hSupp : IsSupportedOnAdj A W) (hPolar : IsPolarWeight W r φ)
    (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1) (hUnit : ∀ u v : V, A u v = 1 → r u v = 1)
    (i j : V) :
    W i j = (A i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ)) := by
  rw [isSupportedOnAdj_def] at hSupp
  rw [isPolarWeight_def] at hPolar
  rcases hBin i j with h0 | h1
  · simp [hSupp i j h0, h0]
  · rw [hPolar i j, hUnit i j h1, h1]

/-- Normalized node strength for unit-amplitude polar edge weights (`r_{ij} = 1` on edges):
`s̄_i = k_i⁻¹ ∑_j A_{ij} exp(i φ_{ij})`. -/
theorem normNodeStrength_unit_polar [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (r φ : V → V → ℝ) (i : V)
    (hSupp : IsSupportedOnAdj A W) (hPolar : IsPolarWeight W r φ)
    (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1) (hUnit : ∀ u v : V, A u v = 1 → r u v = 1) :
    normNodeStrength A W i =
      (1 / ((nodeDegree A i : ℝ) : ℂ)) *
        ∑ j : V, (A i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ)) := by
  rw [normNodeStrength_def, nodeStrength_def, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    entry_eq_adj_mul_exp_of_unit_polar hSupp hPolar hBin hUnit i j

/-- Squared modulus of normalized node strength for unit-amplitude polar edge weights:
`|s̄_i|^2 = k_i^{-2} ∑_{j,l} A_{ij} A_{il} cos(φ_{ij} - φ_{il})`. -/
theorem normSq_normNodeStrength_unit_polar [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (r φ : V → V → ℝ) (i : V)
    (hSupp : IsSupportedOnAdj A W) (hPolar : IsPolarWeight W r φ)
    (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1) (hUnit : ∀ u v : V, A u v = 1 → r u v = 1) :
    Complex.normSq (normNodeStrength A W i) =
      (1 / (nodeDegree A i) ^ 2) *
        ∑ j : V, ∑ l : V, A i j * A i l * Real.cos (φ i j - φ i l) := by
  rw [normNodeStrength_unit_polar A W r φ i hSupp hPolar hBin hUnit,
    Complex.normSq_mul, Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofReal, ← sq]
  congr 1
  set S : ℂ := ∑ j : V, (A i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ))
  have hS : Complex.normSq S = (S * star S).re := by
    simp [Complex.normSq_apply, Complex.mul_re]
  rw [hS]
  have hProd : S * star S =
      ∑ j : V, ∑ l : V,
        ((A i j * A i l : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ i j - φ i l : ℝ) : ℂ)) := by
    simp only [S, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hExp : Complex.exp (Complex.I * (φ i j : ℂ)) * Complex.exp (-Complex.I * (φ i l : ℂ)) =
        Complex.exp (Complex.I * ((φ i j - φ i l : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (A i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ)) *
          (Complex.exp (-Complex.I * (φ i l : ℂ)) * (A i l : ℂ))
        = ((A i j : ℂ) * (A i l : ℂ)) *
            (Complex.exp (Complex.I * (φ i j : ℂ)) * Complex.exp (-Complex.I * (φ i l : ℂ))) := by
          ring
      _ = ((A i j * A i l : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ i j - φ i l : ℝ) : ℂ)) := by
          rw [hExp]; push_cast; ring
  rw [hProd, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- General upper bound `|s̄_i|^2 ≤ r_max^2` when `0 < k_i` and incident edge weights satisfy
`‖W_{ij}‖ ≤ r_max` (with `0 ≤ r_max`). -/
theorem normSq_normNodeStrength_le_sq [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V) (rMax : ℝ)
    (hrMax : 0 ≤ rMax) (hDeg : 0 < nodeDegree A i)
    (hBin : ∀ j : V, A i j = 0 ∨ A i j = 1) (hSupp : IsSupportedOnAdj A W)
    (hBound : ∀ j : V, A i j = 1 → ‖W i j‖ ≤ rMax) :
    Complex.normSq (normNodeStrength A W i) ≤ rMax ^ 2 := by
  rw [isSupportedOnAdj_def] at hSupp
  have hTerm : ∀ j : V, ‖W i j‖ ≤ rMax * A i j := by
    intro j
    rcases hBin j with h0 | h1
    · rw [hSupp i j h0, norm_zero]
      exact mul_nonneg hrMax (by simp [h0])
    · rw [h1, mul_one]; exact hBound j h1
  have hStrNorm : ‖nodeStrength W i‖ ≤ rMax * nodeDegree A i := by
    rw [nodeStrength_def, nodeDegree_def]
    calc
      ‖∑ j : V, W i j‖ ≤ ∑ j : V, ‖W i j‖ := norm_sum_le _ _
      _ ≤ ∑ j : V, rMax * A i j := Finset.sum_le_sum fun j _ ↦ hTerm j
      _ = rMax * ∑ j : V, A i j := (Finset.mul_sum _ _ _).symm
  have hNorm : ‖normNodeStrength A W i‖ ≤ rMax := by
    rw [normNodeStrength_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hDeg.le]
    exact (div_le_iff₀ hDeg).mpr hStrNorm
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2

/-- Unit-disk upper bound `|s̄_i|^2 ≤ 1` when `0 < k_i` and incident edge weights satisfy
`‖W_{ij}‖ ≤ 1`. -/
theorem normSq_normNodeStrength_le_one [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V)
    (hDeg : 0 < nodeDegree A i) (hBin : ∀ j : V, A i j = 0 ∨ A i j = 1)
    (hSupp : IsSupportedOnAdj A W) (hBound : ∀ j : V, A i j = 1 → ‖W i j‖ ≤ 1) :
    Complex.normSq (normNodeStrength A W i) ≤ 1 := by
  simpa using normSq_normNodeStrength_le_sq A W i 1 zero_le_one hDeg hBin hSupp hBound

/-- Phase coherence maximum: when `0 < k_i`, `r_{ij} = 1` on edges, and all incident edges share a
common phase `φ₀`, `|s̄_i|^2 = 1`. -/
theorem normSq_normNodeStrength_eq_one_of_const_phase [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (r φ : V → V → ℝ) (i : V) (φ₀ : ℝ)
    (hSupp : IsSupportedOnAdj A W) (hPolar : IsPolarWeight W r φ)
    (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1) (hUnit : ∀ u v : V, A u v = 1 → r u v = 1)
    (hDeg : 0 < nodeDegree A i) (hPhase : ∀ j : V, A i j = 1 → φ i j = φ₀) :
    Complex.normSq (normNodeStrength A W i) = 1 := by
  rw [normNodeStrength_unit_polar A W r φ i hSupp hPolar hBin hUnit]
  have hSum :
      ∑ j : V, (A i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ)) =
        ((nodeDegree A i : ℝ) : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
    have hEach : ∀ j : V,
        (A i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ)) =
          (A i j : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
      intro j
      rcases hBin i j with h0 | h1
      · simp [h0]
      · rw [hPhase j h1]
    simp_rw [hEach]
    rw [← Finset.sum_mul, nodeDegree_def]
    push_cast
    rfl
  have hkNe : ((nodeDegree A i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDeg.ne'
  rw [hSum, one_div, inv_mul_cancel_left₀ hkNe, Complex.normSq_eq_norm_sq,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Balanced phases `φ_j = 2π j / k` (`2 ≤ k`) sum to zero on the unit circle, attaining the
minimum normalized strength `0`. -/
theorem normNodeStrength_roots_of_unity_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    ∑ j : Fin k, Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / (k : ℝ))) = 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi / (k : ℝ)))
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hk)
  have hkNe : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPow : ∀ j : Fin k,
      Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / (k : ℝ))) = ζ ^ (j : ℕ) := by
    intro j; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hPow]
  have hZetaPow : ζ ^ k = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have hArg : (k : ℂ) * (Complex.I * (2 * Real.pi / (k : ℂ))) = 2 * Real.pi * Complex.I := by
      field_simp [hkNe]
    rw [hArg, Complex.exp_two_pi_mul_I]
  have hZetaNe : ζ ≠ 1 := by
    intro hEq
    dsimp [ζ] at hEq
    rw [Complex.exp_eq_one_iff] at hEq
    rcases hEq with ⟨n, hn⟩
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hRealC : ((1 / (k : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h2pi
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc
        Complex.I * (2 * Real.pi * ((1 / (k : ℝ) : ℝ) : ℂ))
          = Complex.I * (2 * Real.pi / (k : ℝ)) := by push_cast; ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = Complex.I * (2 * Real.pi * ((n : ℝ) : ℂ)) := by push_cast; ring
    have hReal : 1 / (k : ℝ) = (n : ℝ) := Complex.ofReal_injective hRealC
    have hkGtOne : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hk)
    have hnLt : n < 1 :=
      Int.cast_lt.mp (by rw [← hReal]; simpa using (div_lt_one hkPos).mpr hkGtOne)
    have hnGt : (0 : ℤ) < n :=
      Int.cast_lt.mp (by rw [← hReal]; simpa using div_pos zero_lt_one hkPos)
    omega
  have hGeom : (∑ j : Fin k, ζ ^ (j : ℕ)) * (ζ - 1) = ζ ^ k - 1 := by
    rw [Fin.sum_univ_eq_sum_range]; exact geom_sum_mul ζ k
  rw [hZetaPow, sub_self] at hGeom
  exact (mul_eq_zero.mp hGeom).resolve_right (sub_ne_zero.mpr hZetaNe)

/-- General constant-amplitude, constant-phase equality: when `0 < k_i`, incident edge weights
satisfy `W_{ij} = r₀ e^{i φ₀}` on all edges, `|s̄_i|^2 = r₀^2`, attaining the upper bound `r₀^2` and
showing that the strict inequality `< r^2` in Section III (line 365) requires excluding
constant-phase weights. -/
theorem normSq_normNodeStrength_eq_sq_of_const_phase [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (r φ : V → V → ℝ) (i : V) (r₀ φ₀ : ℝ)
    (hSupp : IsSupportedOnAdj A W) (hPolar : IsPolarWeight W r φ)
    (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1) (hAmp : ∀ j : V, A i j = 1 → r i j = r₀)
    (hDeg : 0 < nodeDegree A i) (hPhase : ∀ j : V, A i j = 1 → φ i j = φ₀) :
    Complex.normSq (normNodeStrength A W i) = r₀ ^ 2 := by
  rw [isSupportedOnAdj_def] at hSupp
  rw [isPolarWeight_def] at hPolar
  have hStr : nodeStrength W i =
      ((nodeDegree A i : ℝ) : ℂ) * ((r₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) := by
    rw [nodeStrength_def, nodeDegree_def]
    have hEach : ∀ j : V,
        W i j = (A i j : ℂ) * ((r₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) := by
      intro j
      rcases hBin i j with h0 | h1
      · simp [hSupp i j h0, h0]
      · rw [hPolar i j, hAmp j h1, hPhase j h1, h1]; simp
    simp_rw [hEach, ← Finset.sum_mul]; push_cast; rfl
  have hkNe : ((nodeDegree A i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDeg.ne'
  rw [normNodeStrength_def, hStr, mul_div_cancel_left₀ _ hkNe, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I]
  nlinarith [sq_nonneg r₀]

/-- Sharp non-strict bounds `0 ≤ |s̄_i|^2 ≤ r_max^2` when `0 < k_i` and `‖W_{ij}‖ ≤ r_max`
(`0 ≤ r_max`), repairing the unconditional strict inequalities stated in Section III (line 365). -/
theorem normSq_normNodeStrength_bounds [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V) (rMax : ℝ)
    (hrMax : 0 ≤ rMax) (hDeg : 0 < nodeDegree A i)
    (hBin : ∀ j : V, A i j = 0 ∨ A i j = 1) (hSupp : IsSupportedOnAdj A W)
    (hBound : ∀ j : V, A i j = 1 → ‖W i j‖ ≤ rMax) :
    0 ≤ Complex.normSq (normNodeStrength A W i) ∧
      Complex.normSq (normNodeStrength A W i) ≤ rMax ^ 2 :=
  ⟨Complex.normSq_nonneg _, normSq_normNodeStrength_le_sq A W i rMax hrMax hDeg hBin hSupp hBound⟩

/-- Counterexample to the strict upper inequality `|s̄_i|^2 < r^2` in Section III (line 365):
on a 3-node triad with uniform edge weight `2` (`r = 2`, constant phase `0`), node `0` has
degree `2 > 0` and `|s̄_0|^2 = 4 = r^2`. -/
theorem erratum_sec3_const_phase_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i ≠ j then 1 else 0
    let W : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ if i ≠ j then (2 : ℂ) else 0
    0 < nodeDegree A 0 ∧
      (∀ i j : Fin 3, A i j = 1 → ‖W i j‖ = 2) ∧
      Complex.normSq (normNodeStrength A W 0) = (2 : ℝ) ^ 2 ∧
      ¬ Complex.normSq (normNodeStrength A W 0) < (2 : ℝ) ^ 2 := by
  intro A W
  have hDeg : nodeDegree A 0 = 2 := by
    rw [nodeDegree_def, Fin.sum_univ_three]; simp [A]; norm_num
  have hMag : ∀ i j : Fin 3, A i j = 1 → ‖W i j‖ = 2 := by
    intro i j hij
    by_cases hne : i ≠ j
    · simp [W, hne]
    · simp [A, hne] at hij
  have hVal : Complex.normSq (normNodeStrength A W 0) = (2 : ℝ) ^ 2 := by
    rw [normNodeStrength_def, nodeStrength_def, hDeg, Fin.sum_univ_three]
    simp [W]; norm_num
  refine ⟨by rw [hDeg]; norm_num, hMag, hVal, ?_⟩
  rw [hVal]; exact lt_irrefl _

/-- Counterexample to the strict lower inequality `0 < |s̄_i|^2` in Section III (line 365):
on a 3-node triad with opposite-phase edge weights `W_{01} = 2` and `W_{02} = -2` (constant
amplitude `r = 2`), node `0` has degree `2 > 0` and `|s̄_0|^2 = 0`. -/
theorem erratum_sec3_balanced_phase_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i ≠ j then 1 else 0
    let W : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦
      match i.1, j.1 with
      | 0, 1 => 2
      | 0, 2 => -2
      | 1, 0 => 2
      | 2, 0 => -2
      | 1, 2 => 2
      | 2, 1 => 2
      | _, _ => 0
    0 < nodeDegree A 0 ∧
      (∀ i j : Fin 3, A i j = 1 → ‖W i j‖ = 2) ∧
      Complex.normSq (normNodeStrength A W 0) = 0 ∧
      ¬ 0 < Complex.normSq (normNodeStrength A W 0) := by
  intro A W
  have hDeg : nodeDegree A 0 = 2 := by
    rw [nodeDegree_def, Fin.sum_univ_three]; simp [A]; norm_num
  have hMag : ∀ i j : Fin 3, A i j = 1 → ‖W i j‖ = 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A, W] at hij ⊢
  have hVal : Complex.normSq (normNodeStrength A W 0) = 0 := by
    rw [normNodeStrength_def, nodeStrength_def, hDeg, Fin.sum_univ_three]
    simp [W]
  refine ⟨by rw [hDeg]; norm_num, hMag, hVal, ?_⟩
  rw [hVal]; exact lt_irrefl _

end NormalizedNodeStrength

section WeightedNearestNeighborDegree

variable {V : Type*}

/-- Real and imaginary parts of the complex weighted nearest-neighbor degree `k_{nn,i}^w`. -/
theorem weightedNearestNeighborDegree_re_im [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V) :
    weightedNearestNeighborDegree A W i =
        ((weightedNearestNeighborDegree A W i).re : ℂ) +
          Complex.I * ((weightedNearestNeighborDegree A W i).im : ℂ) ∧
      (weightedNearestNeighborDegree A W i).re =
        ((nodeStrength W i).re * ∑ j : V, (W i j).re * nodeDegree A j +
          (nodeStrength W i).im * ∑ j : V, (W i j).im * nodeDegree A j) /
          Complex.normSq (nodeStrength W i) ∧
      (weightedNearestNeighborDegree A W i).im =
        ((nodeStrength W i).re * ∑ j : V, (W i j).im * nodeDegree A j -
          (nodeStrength W i).im * ∑ j : V, (W i j).re * nodeDegree A j) /
          Complex.normSq (nodeStrength W i) := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      weightedNearestNeighborDegree A W i
        = ((weightedNearestNeighborDegree A W i).re : ℂ) +
            ((weightedNearestNeighborDegree A W i).im : ℂ) * Complex.I :=
          (Complex.re_add_im _).symm
      _ = ((weightedNearestNeighborDegree A W i).re : ℂ) +
            Complex.I * ((weightedNearestNeighborDegree A W i).im : ℂ) := by ring
  · rw [weightedNearestNeighborDegree_def, Complex.inv_def, mul_right_comm,
      Complex.re_mul_ofReal, div_eq_mul_inv, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.re_sum, Complex.im_sum]
    simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  · rw [weightedNearestNeighborDegree_def, Complex.inv_def, mul_right_comm,
      Complex.im_mul_ofReal, div_eq_mul_inv, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_sum, Complex.im_sum]
    simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

/-- For uniform nonzero complex edge weights `W = c • A`, the complex weighted nearest-neighbor
degree reduces to the unweighted average neighbor degree `k_i⁻¹ ∑_j A_{ij} k_j`. -/
theorem weightedNearestNeighborDegree_const_weight [Fintype V]
    (A : Matrix V V ℝ) (c : ℂ) (hc : c ≠ 0) (i : V) :
    weightedNearestNeighborDegree A (c • A.map Complex.ofReal) i =
      (((nodeDegree A i : ℝ)⁻¹ * ∑ j : V, A i j * nodeDegree A j : ℝ) : ℂ) := by
  rw [weightedNearestNeighborDegree_def]
  have hStr : nodeStrength (c • A.map Complex.ofReal) i = c * ((nodeDegree A i : ℝ) : ℂ) := by
    rw [nodeStrength_def, nodeDegree_def]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [← Finset.mul_sum]; push_cast; rfl
  have hNum :
      ∑ j : V, (c • A.map Complex.ofReal) i j * ((nodeDegree A j : ℝ) : ℂ) =
        c * (((∑ j : V, A i j * nodeDegree A j : ℝ)) : ℂ) := by
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum]; push_cast; rfl
  rw [hStr, hNum, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel_left₀ hc]
  push_cast; rfl

end WeightedNearestNeighborDegree

section WeightedClusteringAndTriads

variable {V : Type*}

private lemma principalCubeRoot_one : principalCubeRoot 1 = 1 := by
  rw [principalCubeRoot_of_ne_zero one_ne_zero, Complex.one_cpow]

private lemma principalCubeRoot_star_of_arg_ne_pi {z : ℂ} (hz : z.arg ≠ Real.pi) :
    principalCubeRoot (star z) = star (principalCubeRoot z) := by
  by_cases h0 : z = 0
  · simp [h0, principalCubeRoot_zero]
  · have hs0 : star z ≠ 0 := star_ne_zero.mpr h0
    rw [principalCubeRoot_of_ne_zero hs0, principalCubeRoot_of_ne_zero h0,
      Complex.cpow_def_of_ne_zero hs0, Complex.cpow_def_of_ne_zero h0,
      Complex.star_def, Complex.log_conj z hz, ← Complex.exp_conj, map_mul]
    congr 2
    rw [map_div₀, map_one, map_ofNat]

private lemma principalCubeRoot_exp_cube {θ : ℝ}
    (hLow : -Real.pi / 3 < θ) (hHigh : θ ≤ Real.pi / 3) :
    principalCubeRoot
        (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  have hExp :
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((3 * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hExp]
  have hNe : Complex.exp (Complex.I * ((3 * θ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hIm1 : -Real.pi < (Complex.I * ((3 * θ : ℝ) : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hIm2 : (Complex.I * ((3 * θ : ℝ) : ℂ)).im ≤ Real.pi := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  rw [principalCubeRoot_of_ne_zero hNe, Complex.cpow_def_of_ne_zero hNe, Complex.log_exp hIm1 hIm2]
  congr 1; push_cast; ring

/-- For a finite simple graph `G`, `nodeDegree (G.adjMatrix ℝ) i` equals `(G.degree i : ℝ)`. -/
theorem nodeDegree_adjMatrix_eq_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    nodeDegree (G.adjMatrix ℝ) i = (G.degree i : ℝ) := by
  rw [nodeDegree_def]
  simp_rw [SimpleGraph.adjMatrix_apply]
  have hnb : G.neighborFinset i = Finset.univ.filter (G.Adj i) := by
    ext j; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_filter]
  push_cast; rfl

private lemma sum_adjMatrix_triad_eq_triangleCountAt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∑ j : V, ∑ k : V, G.adjMatrix ℝ i j * G.adjMatrix ℝ j k * G.adjMatrix ℝ k i =
      (G.triangleCountAt i : ℝ) := by
  rw [G.triangleCountAt_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hij' : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  have hik' : G.Adj i k ↔ G.Adj k i := G.adj_comm i k
  have hkj' : G.Adj k j ↔ G.Adj j k := G.adj_comm k j
  simp only [SimpleGraph.adjMatrix_apply, hij', hik', hkj']
  by_cases hij : G.Adj i j <;> by_cases hjk : G.Adj j k <;> by_cases hki : G.Adj k i <;>
    simp [hij, hjk, hki]

/-- On a finite simple graph `G`, `localClusteringCoeff (G.adjMatrix ℝ) i` agrees with the
canonical `G.vertexClusteringCoeff i` (Eq. (19)). -/
theorem localClusteringCoeff_adjMatrix_eq_vertexClusteringCoeff [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    localClusteringCoeff (G.adjMatrix ℝ) i = G.vertexClusteringCoeff i := by
  rw [localClusteringCoeff_def, nodeDegree_adjMatrix_eq_degree,
    sum_adjMatrix_triad_eq_triangleCountAt]
  split_ifs with hDeg
  · have hlt : G.degree i < 2 := by exact_mod_cast hDeg
    exact (G.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega)).symm
  · have hge : 1 ≤ G.degree i := by
      have : ¬ G.degree i < 2 := fun h ↦ hDeg (by exact_mod_cast h)
      omega
    rw [G.vertexClusteringCoeff_def, Nat.cast_mul, Nat.cast_sub hge, Nat.cast_one,
      one_div_mul_eq_div]

/-- Nonnegativity of `localClusteringCoeff (G.adjMatrix ℝ) i` via `SimpleGraph`. -/
theorem localClusteringCoeff_adjMatrix_nonneg [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    0 ≤ localClusteringCoeff (G.adjMatrix ℝ) i := by
  rw [localClusteringCoeff_adjMatrix_eq_vertexClusteringCoeff]
  exact G.vertexClusteringCoeff_nonneg i

/-- Unit upper bound `localClusteringCoeff (G.adjMatrix ℝ) i ≤ 1` via `SimpleGraph`. -/
theorem localClusteringCoeff_adjMatrix_le_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    localClusteringCoeff (G.adjMatrix ℝ) i ≤ 1 := by
  rw [localClusteringCoeff_adjMatrix_eq_vertexClusteringCoeff]
  exact G.vertexClusteringCoeff_le_one i

/-- Nonnegativity of `maxEdgeWeightNorm W`. -/
theorem maxEdgeWeightNorm_nonneg [Fintype V] (W : Matrix V V ℂ) :
    0 ≤ maxEdgeWeightNorm W := by
  rw [maxEdgeWeightNorm_def]
  exact NNReal.coe_nonneg _

/-- Every entry norm `‖W u v‖` is bounded above by `maxEdgeWeightNorm W`. -/
theorem norm_le_maxEdgeWeightNorm [Fintype V] (W : Matrix V V ℂ) (u v : V) :
    ‖W u v‖ ≤ maxEdgeWeightNorm W := by
  rw [maxEdgeWeightNorm_def]
  exact_mod_cast Finset.le_sup (f := fun p : V × V ↦ ‖W p.1 p.2‖₊) (Finset.mem_univ (u, v))

/-- When `W = r • A` (`r > 0`) on a binary adjacency matrix `A` with at least one edge,
`maxEdgeWeightNorm W = r`. -/
theorem maxEdgeWeightNorm_const_pos_adj [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (r : ℝ)
    (hr : 0 < r) (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hW : ∀ u v : V, W u v = (r : ℂ) * (A u v : ℂ))
    (hEdge : ∃ u v : V, A u v = 1) :
    maxEdgeWeightNorm W = r := by
  let rNN : NNReal := ⟨r, hr.le⟩
  have hLe : ∀ p : V × V, ‖W p.1 p.2‖₊ ≤ rNN := fun p ↦ by
    change (‖W p.1 p.2‖ : ℝ) ≤ r
    rw [hW p.1 p.2]
    rcases hBin p.1 p.2 with h0 | h1
    · simp [h0, hr.le]
    · simp [h1, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rcases hEdge with ⟨u₀, v₀, huv⟩
  have hEqEdge : ‖W u₀ v₀‖ = r := by
    rw [hW u₀ v₀, huv, Complex.ofReal_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine le_antisymm ?_ ?_
  · rw [maxEdgeWeightNorm_def]
    exact_mod_cast (Finset.sup_le fun p _ ↦ hLe p)
  · simpa [hEqEdge] using norm_le_maxEdgeWeightNorm W u₀ v₀

/-- For uniformly weighted positive real networks `W_{ij} = r A_{ij}` (`r > 0`) with `w_max = r`,
the complex weighted local clustering coefficient coincides with the unweighted `c_i`. -/
theorem complexLocalClusteringCoeff_pos_real_weight [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (r : ℝ) (i : V)
    (hr : 0 < r) (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hW : ∀ u v : V, W u v = (r : ℂ) * (A u v : ℂ)) :
    complexLocalClusteringCoeff A W r i = (localClusteringCoeff A i : ℂ) := by
  rw [complexLocalClusteringCoeff_def, localClusteringCoeff_def]
  split_ifs with hDeg
  · simp
  · have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hNorm : ∀ u v : V, W u v / (r : ℂ) = (A u v : ℂ) := fun u v ↦ by
      rw [hW u v, mul_div_cancel_left₀ _ hrNe]
    have hRoot : ∀ j k : V,
        principalCubeRoot ((W i j / (r : ℂ)) * (W j k / (r : ℂ)) * (W k i / (r : ℂ))) =
          ((A i j * A j k * A k i : ℝ) : ℂ) := by
      intro j k
      rw [hNorm i j, hNorm j k, hNorm k i]
      rcases hBin i j with h1 | h1 <;> rcases hBin j k with h2 | h2 <;>
        rcases hBin k i with h3 | h3 <;>
        simp [h1, h2, h3, principalCubeRoot_zero, principalCubeRoot_one]
    simp_rw [hRoot]; push_cast; rfl

/-- For uniformly weighted positive real networks `W_{ij} = r A_{ij}` (`r > 0`) normalized by
`maxEdgeWeightNorm W`, `complexLocalClusteringCoeff` coincides with `localClusteringCoeff A i`
(including when `A = 0`, where `nodeDegree A i = 0 < 2`). -/
theorem complexLocalClusteringCoeff_pos_real_weight_max [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (r : ℝ) (i : V)
    (hr : 0 < r) (hBin : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hW : ∀ u v : V, W u v = (r : ℂ) * (A u v : ℂ)) :
    complexLocalClusteringCoeff A W (maxEdgeWeightNorm W) i =
      (localClusteringCoeff A i : ℂ) := by
  by_cases hEdge : ∃ u v : V, A u v = 1
  · rw [maxEdgeWeightNorm_const_pos_adj A W r hr hBin hW hEdge]
    exact complexLocalClusteringCoeff_pos_real_weight A W r i hr hBin hW
  · have hA0 : ∀ u v : V, A u v = 0 := fun u v ↦
      (hBin u v).resolve_right fun h1 ↦ hEdge ⟨u, v, h1⟩
    have hDeg0 : nodeDegree A i = 0 := by
      rw [nodeDegree_def]
      exact Finset.sum_eq_zero fun j _ ↦ hA0 i j
    rw [complexLocalClusteringCoeff_def, localClusteringCoeff_def, hDeg0]
    simp

/-- On a finite simple graph `G` with uniformly weighted positive real edge weights
`W_{uv} = r * (G.adjMatrix ℝ u v)` (`r > 0`), `complexLocalClusteringCoeff` agrees with
`G.vertexClusteringCoeff i`. -/
theorem complexLocalClusteringCoeff_adjMatrix_pos_real_weight [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℂ) (r : ℝ) (i : V)
    (hr : 0 < r) (hW : ∀ u v : V, W u v = (r : ℂ) * (G.adjMatrix ℝ u v : ℂ)) :
    complexLocalClusteringCoeff (G.adjMatrix ℝ) W r i =
      (G.vertexClusteringCoeff i : ℂ) := by
  have hBin : ∀ u v : V, G.adjMatrix ℝ u v = 0 ∨ G.adjMatrix ℝ u v = 1 := fun u v ↦ by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [complexLocalClusteringCoeff_pos_real_weight (G.adjMatrix ℝ) W r i hr hBin hW,
    localClusteringCoeff_adjMatrix_eq_vertexClusteringCoeff]

/-- On a finite simple graph `G` with uniformly weighted positive real edge weights
`W_{uv} = r * (G.adjMatrix ℝ u v)` (`r > 0`) normalized by `maxEdgeWeightNorm W`,
`complexLocalClusteringCoeff` agrees with `G.vertexClusteringCoeff i`. -/
theorem complexLocalClusteringCoeff_adjMatrix_pos_real_weight_max [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℂ) (r : ℝ) (i : V)
    (hr : 0 < r) (hW : ∀ u v : V, W u v = (r : ℂ) * (G.adjMatrix ℝ u v : ℂ)) :
    complexLocalClusteringCoeff (G.adjMatrix ℝ) W (maxEdgeWeightNorm W) i =
      (G.vertexClusteringCoeff i : ℂ) := by
  have hBin : ∀ u v : V, G.adjMatrix ℝ u v = 0 ∨ G.adjMatrix ℝ u v = 1 := fun u v ↦ by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [complexLocalClusteringCoeff_pos_real_weight_max (G.adjMatrix ℝ) W r i hr hBin hW,
    localClusteringCoeff_adjMatrix_eq_vertexClusteringCoeff]

/-- For a Hermitian weight matrix `W` with equal-magnitude edge weights (`|W_{uv}| = w_max > 0` on
edges) whose closed-triad normalized products avoid the negative-real branch cut, opposite cycles
`(j, k)` and `(k, j)` contribute conjugate cube roots, so `Im(c_i^w) = 0`. -/
theorem complexLocalClusteringCoeff_im_eq_zero_of_isHermitian [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (wMax : ℝ) (i : V)
    (hHerm : W.IsHermitian) (hwMax : 0 < wMax)
    (hMag : ∀ u v : V,
      W u v = 0 ∨ ∃ θ : ℝ, W u v = (wMax : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    (hBranch : ∀ j k : V,
      ((W i j / (wMax : ℂ)) * (W j k / (wMax : ℂ)) * (W k i / (wMax : ℂ))).arg ≠ Real.pi) :
    (complexLocalClusteringCoeff A W wMax i).im = 0 := by
  rw [complexLocalClusteringCoeff_def]
  split_ifs with hDeg
  · simp
  · have hwNe : (wMax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwMax.ne'
    set p : V → V → ℂ := fun j k ↦
      (W i j / (wMax : ℂ)) * (W j k / (wMax : ℂ)) * (W k i / (wMax : ℂ))
    have hHermEntry : ∀ u v : V, W u v = star (W v u) := fun u v ↦ by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm u) v).symm
    have hEdgeConj : ∀ u v : V, W v u / (wMax : ℂ) = star (W u v / (wMax : ℂ)) := by
      intro u v
      rcases hMag u v with h0 | ⟨θ, hθ⟩
      · simp [hHermEntry v u, h0]
      · rw [hHermEntry v u, hθ]
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, mul_div_cancel_left₀ _ hwNe]
        field_simp [hwNe]
    have hConj : ∀ j k : V, p k j = star (p j k) := fun j k ↦ by
      dsimp [p]
      conv_lhs => rw [hEdgeConj k i, hEdgeConj j k, hEdgeConj i j]
      simp only [map_mul, Complex.star_def]; ring
    let S : ℂ := ∑ j : V, ∑ k : V, principalCubeRoot (p j k)
    have hSStar : star S = S := by
      calc
        star S = ∑ j : V, ∑ k : V, star (principalCubeRoot (p j k)) := by simp [S, star_sum]
        _ = ∑ j : V, ∑ k : V, principalCubeRoot (star (p j k)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            (principalCubeRoot_star_of_arg_ne_pi (hBranch j k)).symm
        _ = ∑ j : V, ∑ k : V, principalCubeRoot (p k j) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hConj j k]
        _ = S := Finset.sum_comm
    have hSIm : S.im = 0 := by
      have hImEq : -S.im = S.im := by
        simpa [Complex.star_def] using congrArg Complex.im hSStar
      linarith
    have hCoeff :
        (1 / (((nodeDegree A i : ℝ) : ℂ) * (((nodeDegree A i : ℝ) : ℂ) - 1))) =
          (((1 / (nodeDegree A i * (nodeDegree A i - 1)) : ℝ)) : ℂ) := by push_cast; rfl
    change (((1 / (((nodeDegree A i : ℝ) : ℂ) * (((nodeDegree A i : ℝ) : ℂ) - 1))) * S).im = 0)
    rw [hCoeff, Complex.im_ofReal_mul, hSIm, mul_zero]

/-- Underlying binary triad adjacency matrix on `Fin 3` (`A_{ij} = 1` for `i ≠ j`, `0` on the
diagonal). -/
def triadAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i ≠ j then 1 else 0

theorem triadAdj_def : triadAdj = fun i j : Fin 3 ↦ if i ≠ j then 1 else 0 := by
  unfold triadAdj; rfl

@[simp]
theorem triadAdj_apply (i j : Fin 3) : triadAdj i j = if i ≠ j then 1 else 0 := by
  unfold triadAdj; rfl

/-- Triad weight matrix with uniform complex edge weight `exp(i φ)` on all off-diagonal edges
(Fig. 3(a)). -/
noncomputable def fig3aTriadWeight (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j ↦ if i ≠ j then Complex.exp (Complex.I * (φ : ℂ)) else 0

theorem fig3aTriadWeight_def (φ : ℝ) :
    fig3aTriadWeight φ =
      fun i j : Fin 3 ↦ if i ≠ j then Complex.exp (Complex.I * (φ : ℂ)) else 0 := by
  unfold fig3aTriadWeight; rfl

@[simp]
theorem fig3aTriadWeight_apply (φ : ℝ) (i j : Fin 3) :
    fig3aTriadWeight φ i j = if i ≠ j then Complex.exp (Complex.I * (φ : ℂ)) else 0 := by
  unfold fig3aTriadWeight; rfl

/-- Triad weight matrix with `exp(i φ)` along the cycle `0 → 1 → 2 → 0` and `exp(-i φ)` along the
reverse cycle `0 → 2 → 1 → 0` (Fig. 3(b)). -/
noncomputable def fig3bTriadWeight (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j ↦
    match i.1, j.1 with
    | 0, 1 | 1, 2 | 2, 0 => Complex.exp (Complex.I * (φ : ℂ))
    | 1, 0 | 2, 1 | 0, 2 => Complex.exp (-Complex.I * (φ : ℂ))
    | _, _ => 0

theorem fig3bTriadWeight_def (φ : ℝ) :
    fig3bTriadWeight φ = fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 1 | 1, 2 | 2, 0 => Complex.exp (Complex.I * (φ : ℂ))
      | 1, 0 | 2, 1 | 0, 2 => Complex.exp (-Complex.I * (φ : ℂ))
      | _, _ => 0 := by
  unfold fig3bTriadWeight; rfl

@[simp]
theorem fig3bTriadWeight_apply (φ : ℝ) (i j : Fin 3) :
    fig3bTriadWeight φ i j =
      match i.1, j.1 with
      | 0, 1 | 1, 2 | 2, 0 => Complex.exp (Complex.I * (φ : ℂ))
      | 1, 0 | 2, 1 | 0, 2 => Complex.exp (-Complex.I * (φ : ℂ))
      | _, _ => 0 := by
  unfold fig3bTriadWeight; rfl

private lemma nodeDegree_triadAdj_zero : nodeDegree triadAdj 0 = 2 := by
  rw [nodeDegree_def, Fin.sum_univ_three]; simp [triadAdj_apply]; norm_num

/-- Fig. 3(a): for the closed triad on `Fin 3` with edge weights `exp(i φ)` and
`-π/3 < φ ≤ π/3`, the weighted local clustering coefficient of node `0` is `c_0^w = exp(i φ)`. -/
theorem fig3a_directed_triad_clustering (φ : ℝ)
    (hLow : -Real.pi / 3 < φ) (hHigh : φ ≤ Real.pi / 3) :
    complexLocalClusteringCoeff triadAdj (fig3aTriadWeight φ) 1 0 =
      Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [complexLocalClusteringCoeff_def, nodeDegree_triadAdj_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2)]
  simp only [Fin.sum_univ_three, fig3aTriadWeight_apply, Complex.ofReal_one, div_one, ne_eq,
    Fin.reduceEq, not_false_eq_true, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul,
    principalCubeRoot_zero, add_zero, zero_add]
  rw [principalCubeRoot_exp_cube hLow hHigh]
  norm_num; ring

/-- Fig. 3(b): for the closed bidirectional triad on `Fin 3` with opposing cycle weights
`exp(± i φ)` and `-π/3 < φ < π/3`, the weighted local clustering coefficient of node `0` is
`c_0^w = cos(φ)`. -/
theorem fig3b_bidirectional_triad_clustering (φ : ℝ)
    (hLow : -Real.pi / 3 < φ) (hHigh : φ < Real.pi / 3) :
    complexLocalClusteringCoeff triadAdj (fig3bTriadWeight φ) 1 0 = (Real.cos φ : ℂ) := by
  rw [complexLocalClusteringCoeff_def, nodeDegree_triadAdj_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2)]
  simp only [Fin.sum_univ_three, fig3bTriadWeight_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Complex.ofReal_one, div_one, mul_zero, zero_mul, principalCubeRoot_zero, add_zero, zero_add]
  have hNegArg : -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) := by push_cast; ring
  have hNeg := principalCubeRoot_exp_cube (θ := -φ) (by linarith) (by linarith)
  rw [← hNegArg] at hNeg
  rw [principalCubeRoot_exp_cube hLow hHigh.le, hNeg]
  have hOfReal : ((Real.cos φ : ℝ) : ℂ) = Complex.cos (φ : ℂ) := Complex.ofReal_cos φ
  rw [hOfReal, Complex.cos]; ring_nf; norm_num; ring

/-- Principal-branch counterexample to the unrestricted Fig. 3(a) evaluation `c_0^w = exp(i φ)`:
at `φ = 2π / 3`, `(exp(i 2π / 3))^3 = 1`, whose principal cube root is `1 ≠ exp(i 2π / 3)`. -/
theorem erratum_fig3a_principal_branch_counterexample :
    complexLocalClusteringCoeff triadAdj (fig3aTriadWeight (2 * Real.pi / 3)) 1 0 = 1 ∧
      1 ≠ Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
  have hCube :
      Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hArg : Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hArg, Complex.exp_two_pi_mul_I]
  have hEval :
      complexLocalClusteringCoeff triadAdj (fig3aTriadWeight (2 * Real.pi / 3)) 1 0 = 1 := by
    rw [complexLocalClusteringCoeff_def, nodeDegree_triadAdj_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2)]
    simp only [Fin.sum_univ_three, fig3aTriadWeight_apply, Complex.ofReal_one, div_one, ne_eq,
      Fin.reduceEq, not_false_eq_true, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul,
      principalCubeRoot_zero, add_zero, zero_add]
    rw [hCube, principalCubeRoot_one]
    norm_num
  refine ⟨hEval, fun hEq ↦ ?_⟩
  have hRe := congrArg Complex.re hEq
  have hCos : (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))).re = -1 / 2 := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hPi : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hPi, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rw [Complex.one_re, hCos] at hRe
  norm_num at hRe

/-- Principal-branch counterexample to the unrestricted Fig. 3(b) evaluation `c_0^w = cos(φ)`:
at `φ = π / 2`, the cycle products `exp(i 3π/2) = exp(-i π/2)` and `exp(-i 3π/2) = exp(i π/2)`
have principal cube roots `exp(-i π/6)` and `exp(i π/6)`, yielding `c_0^w = √3 / 2 ≠ 0`. -/
theorem erratum_fig3b_principal_branch_counterexample :
    complexLocalClusteringCoeff triadAdj (fig3bTriadWeight (Real.pi / 2)) 1 0 =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) ∧
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ (Real.cos (Real.pi / 2) : ℂ) := by
  have hWrapPos :
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ)) := by
    simp only [← Complex.exp_add]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    push_cast; ring
  have hWrapNeg :
      Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) := by
    simp only [← Complex.exp_add]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    push_cast; ring
  have hRootPos :
      principalCubeRoot
        (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ)) := by
    rw [hWrapPos]
    exact principalCubeRoot_exp_cube (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hRootNeg :
      principalCubeRoot
        (Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) := by
    rw [hWrapNeg]
    exact principalCubeRoot_exp_cube (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hEval :
      complexLocalClusteringCoeff triadAdj (fig3bTriadWeight (Real.pi / 2)) 1 0 =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [complexLocalClusteringCoeff_def, nodeDegree_triadAdj_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2)]
    simp only [Fin.sum_univ_three, fig3bTriadWeight_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Complex.ofReal_one, div_one, mul_zero, zero_mul, principalCubeRoot_zero, add_zero, zero_add]
    rw [hRootPos, hRootNeg]
    have hCos6 : (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ))) =
        2 * (Real.cos (Real.pi / 6) : ℂ) := by
      have hOfReal : ((Real.cos (Real.pi / 6) : ℝ) : ℂ) =
          Complex.cos ((Real.pi / 6 : ℝ) : ℂ) := Complex.ofReal_cos _
      rw [hOfReal, Complex.cos]
      have hArg1 : Complex.I * ((Real.pi / 6 : ℝ) : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
        ring
      have hArg2 : Complex.I * ((-Real.pi / 6 : ℝ) : ℂ) =
          -((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hArg1, hArg2]
      field_simp
    rw [add_comm (Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ))), hCos6,
      Real.cos_pi_div_six]
    push_cast; ring
  refine ⟨hEval, ?_⟩
  rw [Real.cos_pi_div_two, Complex.ofReal_zero]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

end WeightedClusteringAndTriads

section MatrixPowersAndWalks

variable {V : Type*}

/-- Each entry `(W^(m + 1))_{ij}` of a matrix power equals the sum of edge-weight products over all
walks of length `m + 1` from `i` to `j`. -/
theorem matrix_pow_succ_apply_eq_walkWeightSum [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R]
    (W : Matrix V V R) (m : ℕ) (i j : V) :
    (W ^ (m + 1)) i j = walkWeightSum W m i j := by
  induction m generalizing i j with
  | zero =>
    rw [zero_add, pow_one, walkWeightSum_def]; simp
  | succ n ih =>
    have hMul : (W ^ (n + 1 + 1)) i j = ∑ k : V, W i k * (W ^ (n + 1)) k j := by
      rw [pow_succ', Matrix.mul_apply]
    rw [hMul]; simp_rw [ih]
    rw [walkWeightSum_def, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [walkWeightSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Fin.consEquiv_apply,
      Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ d =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      have hFirst : (Fin.cons k q : Fin (d + 2) → V) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = k := rfl
      have hLast :
          (Fin.cons k q : Fin (d + 2) → V) ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
            q ⟨d, Nat.lt_succ_self d⟩ := rfl
      have hProd :
          (∏ r : Fin (d + 1),
            W ((Fin.cons k q : Fin (d + 2) → V) ⟨r.1, by omega⟩)
              ((Fin.cons k q : Fin (d + 2) → V) ⟨r.1 + 1, by omega⟩)) =
          W k (q ⟨0, Nat.zero_lt_succ d⟩) *
            ∏ r : Fin d, W (q ⟨r.1, by omega⟩) (q ⟨r.1 + 1, by omega⟩) := by
        exact Fin.prod_univ_succ
          (fun r : Fin (d + 1) ↦
            W ((Fin.cons k q : Fin (d + 2) → V) ⟨r.1, by omega⟩)
              ((Fin.cons k q : Fin (d + 2) → V) ⟨r.1 + 1, by omega⟩))
      rw [hFirst, hLast]
      change W i k * ((W k (q ⟨0, Nat.zero_lt_succ d⟩) *
            ∏ r : Fin d, W (q ⟨r.1, by omega⟩) (q ⟨r.1 + 1, by omega⟩)) *
          W (q ⟨d, Nat.lt_succ_self d⟩) j) =
        (W i k * ∏ r : Fin (d + 1),
            W ((Fin.cons k q : Fin (d + 2) → V) ⟨r.1, by omega⟩)
              ((Fin.cons k q : Fin (d + 2) → V) ⟨r.1 + 1, by omega⟩)) *
          W (q ⟨d, Nat.lt_succ_self d⟩) j
      rw [hProd]; ring

/-- Multiplicative identity `exp(i π / 3) * exp(-i π / 3) = 1`. -/
theorem exp_pi_div_three_mul_conj :
    Complex.exp (Complex.I * (Real.pi / 3)) * Complex.exp (-Complex.I * (Real.pi / 3)) = 1 := by
  rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero

/-- Additive identity `exp(i π / 3) + exp(-i π / 3) = 1`. -/
theorem exp_pi_div_three_add_conj :
    Complex.exp (Complex.I * (Real.pi / 3)) + Complex.exp (-Complex.I * (Real.pi / 3)) = 1 := by
  have h1 : Complex.exp (Complex.I * (Real.pi / 3)) =
      Complex.cos ((Real.pi / 3 : ℝ) : ℂ) + Complex.sin ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    have hArg : Complex.I * (Real.pi / 3) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hArg, Complex.exp_mul_I]
  have h2 : Complex.exp (-Complex.I * (Real.pi / 3)) =
      Complex.cos ((Real.pi / 3 : ℝ) : ℂ) - Complex.sin ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    have hArg : -Complex.I * (Real.pi / 3) = (-((Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hArg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [h1, h2]
  have hCos : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; rfl
  rw [hCos]; ring

/-- Binary adjacency matrix `A` of the $3 \times 3$ triad in Fig. 1(b). -/
def fig1bTriadAdj : Matrix (Fin 3) (Fin 3) ℝ := triadAdj

theorem fig1bTriadAdj_def : fig1bTriadAdj = triadAdj := by
  unfold fig1bTriadAdj; rfl

@[simp]
theorem fig1bTriadAdj_apply (i j : Fin 3) :
    fig1bTriadAdj i j = if i ≠ j then 1 else 0 := by
  unfold fig1bTriadAdj; exact triadAdj_apply i j

/-- Hermitian weight matrix `W` with `exp(± i π / 3)` edge weights from Fig. 1(b). -/
noncomputable def fig1bTriadWeight : Matrix (Fin 3) (Fin 3) ℂ :=
  fig3bTriadWeight (Real.pi / 3)

theorem fig1bTriadWeight_def : fig1bTriadWeight = fig3bTriadWeight (Real.pi / 3) := by
  unfold fig1bTriadWeight; rfl

@[simp]
theorem fig1bTriadWeight_apply (i j : Fin 3) :
    fig1bTriadWeight i j =
      match i.1, j.1 with
      | 0, 1 | 1, 2 | 2, 0 => Complex.exp (Complex.I * (Real.pi / 3))
      | 1, 0 | 2, 1 | 0, 2 => Complex.exp (-Complex.I * (Real.pi / 3))
      | _, _ => 0 := by
  rw [fig1bTriadWeight_def, fig3bTriadWeight_apply]; push_cast; rfl

/-- Exact entries of `fig1bTriadWeight ^ 2` and `fig1bTriadAdj ^ 2` from Eq. (22) and Fig. 1(b),
showing identical diagonal entries `2`. -/
theorem fig1b_triad_matrix_sq :
    (fig1bTriadWeight ^ 2) 0 0 = 2 ∧
    (fig1bTriadWeight ^ 2) 0 1 = Complex.exp (-Complex.I * (2 * Real.pi / 3)) ∧
    (fig1bTriadWeight ^ 2) 0 2 = Complex.exp (Complex.I * (2 * Real.pi / 3)) ∧
    (fig1bTriadWeight ^ 2) 1 0 = Complex.exp (Complex.I * (2 * Real.pi / 3)) ∧
    (fig1bTriadWeight ^ 2) 1 1 = 2 ∧
    (fig1bTriadWeight ^ 2) 1 2 = Complex.exp (-Complex.I * (2 * Real.pi / 3)) ∧
    (fig1bTriadWeight ^ 2) 2 0 = Complex.exp (-Complex.I * (2 * Real.pi / 3)) ∧
    (fig1bTriadWeight ^ 2) 2 1 = Complex.exp (Complex.I * (2 * Real.pi / 3)) ∧
    (fig1bTriadWeight ^ 2) 2 2 = 2 ∧
    (∀ i j : Fin 3, (fig1bTriadAdj ^ 2) i j = if i = j then 2 else 1) ∧
    (∀ i : Fin 3, (fig1bTriadWeight ^ 2) i i = ((fig1bTriadAdj ^ 2) i i : ℂ)) := by
  have hMul :
      Complex.exp (Complex.I * (Real.pi / 3)) * Complex.exp (-Complex.I * (Real.pi / 3)) = 1 :=
    exp_pi_div_three_mul_conj
  have hMul' :
      Complex.exp (-Complex.I * (Real.pi / 3)) * Complex.exp (Complex.I * (Real.pi / 3)) = 1 := by
    rw [mul_comm]; exact hMul
  have hSqPos :
      Complex.exp (Complex.I * (Real.pi / 3)) * Complex.exp (Complex.I * (Real.pi / 3)) =
        Complex.exp (Complex.I * (2 * Real.pi / 3)) := by rw [← Complex.exp_add]; congr 1; ring
  have hSqNeg :
      Complex.exp (-Complex.I * (Real.pi / 3)) * Complex.exp (-Complex.I * (Real.pi / 3)) =
        Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by rw [← Complex.exp_add]; congr 1; ring
  have hW00 : (fig1bTriadWeight ^ 2) 0 0 = 2 := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hMul, hMul']; norm_num
  have hW01 : (fig1bTriadWeight ^ 2) 0 1 = Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hSqNeg]; ring
  have hW02 : (fig1bTriadWeight ^ 2) 0 2 = Complex.exp (Complex.I * (2 * Real.pi / 3)) := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hSqPos]; ring
  have hW10 : (fig1bTriadWeight ^ 2) 1 0 = Complex.exp (Complex.I * (2 * Real.pi / 3)) := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hSqPos]; ring
  have hW11 : (fig1bTriadWeight ^ 2) 1 1 = 2 := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hMul, hMul']; norm_num
  have hW12 : (fig1bTriadWeight ^ 2) 1 2 = Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hSqNeg]; ring
  have hW20 : (fig1bTriadWeight ^ 2) 2 0 = Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hSqNeg]; ring
  have hW21 : (fig1bTriadWeight ^ 2) 2 1 = Complex.exp (Complex.I * (2 * Real.pi / 3)) := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hSqPos]; ring
  have hW22 : (fig1bTriadWeight ^ 2) 2 2 = 2 := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadWeight_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hMul, hMul']; norm_num
  have hAdjSq : ∀ i j : Fin 3, (fig1bTriadAdj ^ 2) i j = if i = j then 2 else 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three, fig1bTriadAdj_apply] <;> norm_num
  refine ⟨hW00, hW01, hW02, hW10, hW11, hW12, hW20, hW21, hW22, hAdjSq,
    fun i ↦ by fin_cases i <;> simp [hW00, hW11, hW22, hAdjSq]⟩

/-- Principal-branch counterexample to the Section III (line 405) claim that equal-magnitude
weights with opposite-sign cycle phases yield `Im(c_i^w) = 0`: on the Fig. 1(b) Hermitian triad
with opposing phases `(π/3, -π/3)`, both cycle products `(exp(±i π/3))^3 = -1` land on the branch
cut `(-∞, 0)` where `(-1)^(1/3) = exp(i π/3)`, giving `Im(c_0^w) = √3 / 2 ≠ 0`. -/
theorem erratum_clustering_hermitian_im_counterexample :
    fig1bTriadWeight.IsHermitian ∧
      maxEdgeWeightNorm fig1bTriadWeight = 1 ∧
      (∀ u v : Fin 3, u ≠ v → ‖fig1bTriadWeight u v‖ = 1) ∧
      (fig1bTriadWeight 0 1 = Complex.exp (Complex.I * (Real.pi / 3)) ∧
        fig1bTriadWeight 1 2 = Complex.exp (Complex.I * (Real.pi / 3)) ∧
        fig1bTriadWeight 2 0 = Complex.exp (Complex.I * (Real.pi / 3))) ∧
      (fig1bTriadWeight 0 2 = Complex.exp (-Complex.I * (Real.pi / 3)) ∧
        fig1bTriadWeight 2 1 = Complex.exp (-Complex.I * (Real.pi / 3)) ∧
        fig1bTriadWeight 1 0 = Complex.exp (-Complex.I * (Real.pi / 3))) ∧
      (complexLocalClusteringCoeff triadAdj fig1bTriadWeight 1 0).im = Real.sqrt 3 / 2 ∧
      Real.sqrt 3 / 2 ≠ 0 := by
  have hHerm : fig1bTriadWeight.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, fig1bTriadWeight_def, fig3bTriadWeight_apply,
        ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat]
  have hNormPos : ‖Complex.exp (Complex.I * (Real.pi / 3))‖ = 1 := by
    have h : Complex.I * (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hNormNeg : ‖Complex.exp (-Complex.I * (Real.pi / 3))‖ = 1 := by
    have h : -Complex.I * (Real.pi / 3 : ℂ) = ((-Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hNorm : ∀ u v : Fin 3, u ≠ v → ‖fig1bTriadWeight u v‖ = 1 := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact absurd rfl huv
      | (rw [fig1bTriadWeight_apply]
         first | exact hNormPos | exact hNormNeg)
  have hMax : maxEdgeWeightNorm fig1bTriadWeight = 1 := by
    have hLe : ∀ p : Fin 3 × Fin 3, ‖fig1bTriadWeight p.1 p.2‖₊ ≤ 1 := by
      rintro ⟨u, v⟩
      change (‖fig1bTriadWeight u v‖ : ℝ) ≤ 1
      by_cases hp : u = v
      · subst hp; fin_cases u <;> simp [fig1bTriadWeight_apply]
      · rw [hNorm u v hp]
    refine le_antisymm ?_ ?_
    · rw [maxEdgeWeightNorm_def]
      exact_mod_cast (Finset.sup_le fun p _ ↦ hLe p)
    · rw [← hNorm 0 1 (by decide)]
      exact norm_le_maxEdgeWeightNorm fig1bTriadWeight 0 1
  have hCubePos :
      Complex.exp (Complex.I * (Real.pi / 3)) * Complex.exp (Complex.I * (Real.pi / 3)) *
        Complex.exp (Complex.I * (Real.pi / 3)) = -1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hArg : Complex.I * (Real.pi / 3 : ℂ) + Complex.I * (Real.pi / 3 : ℂ) +
        Complex.I * (Real.pi / 3 : ℂ) = Real.pi * Complex.I := by ring
    rw [hArg, Complex.exp_pi_mul_I]
  have hCubeNeg :
      Complex.exp (-Complex.I * (Real.pi / 3)) * Complex.exp (-Complex.I * (Real.pi / 3)) *
        Complex.exp (-Complex.I * (Real.pi / 3)) = -1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hArg : -Complex.I * (Real.pi / 3 : ℂ) + -Complex.I * (Real.pi / 3 : ℂ) +
        -Complex.I * (Real.pi / 3 : ℂ) = -(Real.pi * Complex.I) := by ring
    rw [hArg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hRootNegOne : principalCubeRoot (-1) = Complex.exp (Complex.I * (Real.pi / 3)) := by
    rw [principalCubeRoot_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.log_neg_one]
    congr 1; ring
  have hVal :
      complexLocalClusteringCoeff triadAdj fig1bTriadWeight 1 0 =
        Complex.exp (Complex.I * (Real.pi / 3)) := by
    rw [complexLocalClusteringCoeff_def, nodeDegree_triadAdj_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2)]
    simp only [Fin.sum_univ_three, fig1bTriadWeight_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Complex.ofReal_one, div_one, mul_zero, zero_mul, principalCubeRoot_zero, add_zero, zero_add]
    rw [hCubePos, hCubeNeg, hRootNegOne]
    norm_num; ring
  have hIm : (complexLocalClusteringCoeff triadAdj fig1bTriadWeight 1 0).im = Real.sqrt 3 / 2 := by
    have hArg : Complex.I * (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hVal, hArg, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  refine ⟨hHerm, hMax, hNorm, ?_, ?_, hIm, by positivity⟩ <;>
    simp [fig1bTriadWeight_apply]

/-- Aharonov–Bohm reciprocal walk (Section IV, Eq. (21)): traversing `i → j → i` with symmetric
amplitudes `r_{ij} = r_{ji}` and antisymmetric phases `φ_{ij} = -φ_{ji}` cancels the phase and
leaves weight `r_{ij}^2`. -/
theorem aharonovBohm_reciprocal_walk_phase
    (W : Matrix V V ℂ) (r φ : V → V → ℝ)
    (hPolar : IsPolarWeight W r φ) (hSymAmp : ∀ u v : V, r u v = r v u)
    (hAntiPhase : ∀ u v : V, φ u v = -φ v u) (i j : V) :
    W i j * W j i = ((r i j ^ 2 : ℝ) : ℂ) := by
  rw [isPolarWeight_def] at hPolar
  rw [hPolar i j, hPolar j i, hSymAmp j i, hAntiPhase j i]
  have hExp : Complex.exp (Complex.I * (φ i j : ℂ)) *
      Complex.exp (Complex.I * ((-φ i j : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  calc
    (r i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ)) *
        ((r i j : ℂ) * Complex.exp (Complex.I * ((-φ i j : ℝ) : ℂ)))
      = ((r i j : ℂ) * (r i j : ℂ)) *
          (Complex.exp (Complex.I * (φ i j : ℂ)) *
            Complex.exp (Complex.I * ((-φ i j : ℝ) : ℂ))) := by ring
    _ = ((r i j ^ 2 : ℝ) : ℂ) := by rw [hExp, mul_one]; push_cast; ring

/-- Fractional anyon exchange phase `φ(m) = π / (2m + 1)`. -/
noncomputable def anyonExchangePhase (m : ℕ) : ℝ :=
  Real.pi / (2 * (m : ℝ) + 1)

theorem anyonExchangePhase_def (m : ℕ) :
    anyonExchangePhase m = Real.pi / (2 * (m : ℝ) + 1) := by
  unfold anyonExchangePhase; rfl

/-- For `1 ≤ m`, the fractional anyon exchange phase `φ(m) = π / (2m + 1)` lies strictly between
the bosonic phase `0` and fermionic phase `π`, with `2 φ(1) = 2π / 3`. -/
theorem anyon_exchange_phase_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 < anyonExchangePhase m ∧
      anyonExchangePhase m < Real.pi ∧
      2 * anyonExchangePhase 1 = 2 * Real.pi / 3 := by
  rw [anyonExchangePhase_def, anyonExchangePhase_def]
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hDenPos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  refine ⟨div_pos Real.pi_pos hDenPos, (div_lt_iff₀ hDenPos).mpr ?_, ?_⟩
  · nlinarith [Real.pi_pos]
  · norm_num; ring

end MatrixPowersAndWalks

end

end Papers.arxiv_2212_06257
