module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08351.Basic
public import Papers.arxiv_2202_08351.LinIndStationarity
public import Papers.arxiv_2202_08351.PerturbationStationarity

/-!
# Candidate Optimal Flat Tori, Laminated Dual Structure, and Stationarity

Spectral characterization, exact volume-normalized eigenvalues, exact multiplicities, eigenspace
lattice vectors, lower bounds on optimal volume-normalized eigenvalues, numerical table
verification, laminated dual basis factorization, first-order stationarity, non-uniqueness of
stationarity weights in dimensions four through eight, and uniqueness of the minimum-$\ell^2$
stationarity weight vector for the candidate flat tori $T^\circ_{k,d}$ ($k \ge 1$, $1 \le d \le 8$).

## Main declarations

- **Spectral evaluation and bounds**: `Papers.arxiv_2202_08351.dualGram_candBasis`,
  `latticeFreq_candBasis`, `laplaceEigenvalue_candBasis`, `volumeNormEigenvalue_candBasis_eq_det`,
  `volumeNormEigenvalue_candBasis`, `candBasis_eigenvalue_lower_bound`,
  `optVolumeNormEigenvalue_ge_candScaleConst`.
- **Multiplicities, eigenspaces, and tabulated values**: `multiplicity_candBasis_k12`,
  `multiplicity_candBasis_k3`, `eigenvectors_candBasis_k12`, `eigenvectors_candBasis_k3`,
  `strictlyShorter_candBasis`, `volumeNormEigenvalue_candBasis_lamValsTable_approx`.
- **Laminated dual basis**: `exists_laminated_dualBasis`.
- **First-order stationarity and non-uniqueness**:
  `candGram_sum_perturbationMatrix_eq_zero_k12`, `candGram_sum_perturbationMatrix_eq_zero_k3`,
  `candGram_isStationaryPoint_k12`, `candGram_isStationaryPoint_k3`,
  `candGram_three_worked_stationarity`, `candGram_stationarity_nonunique_k12`,
  `candGram_stationarity_nonunique_k3`, `candGram_stationarity_nonunique`.
- **Minimum-$\ell^2$ uniqueness and non-vacuity**: `unique_min_l2_stationarity`,
  `nonvacuity_candTorus_3_3`, `nonvacuity_candTorus_1_8`.

## Source correspondence

- `main.tex`:
  all declarations above, proved under standard Lean axioms.

## Formalization Notes

- **Multiplicity regime split (, rows 6--7)**: the paper splits eigenvalue
  multiplicities into $k = 1$ vs.\ $k \ge 2$, whereas $\kappa(2) = \kappa(1) = 2$ gives
  $G^\circ_{2,d} = G^\circ_{1,d}$ and therefore the same multiplicity for $k \in \{1, 2\}$, with
  the smaller multiplicity holding for $k \ge 3$. `multiplicity_candBasis_k12` and
  `multiplicity_candBasis_k3` establish the sharp split $k \in \{1, 2\}$ vs.\ $k \ge 3$.
-/

public section

open Matrix UnitAddTorus
open scoped Real

namespace Papers.arxiv_2202_08351

section SpectrumAndEigenvalues

/-- The dual Gram matrix of `candBasis k d` equals `candGram k d`. -/
theorem dualGram_candBasis {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    dualGram (candBasis k d) = candGram k d := by
  rw [dualGram_def, candBasis_inv_mul_inv_transpose hk hd1 hd8]

/-- Evaluation of the lattice frequency on `candBasis k d` in terms of the integer Gram form. -/
theorem latticeFreq_candBasis {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    latticeFreq (candBasis k d) w =
      4 * Real.pi ^ 2 * ((w ⬝ᵥ (candGramInt k d *ᵥ w) : ℤ) : ℝ) := by
  rw [latticeFreq_def, norm_sq_toLp_candBasis_inv_transpose_mulVec hk hd1 hd8 w]

private lemma latticeFreq_candBasis_lt_iff {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    latticeFreq (candBasis k d) w < 8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 ↔
      w ⬝ᵥ (candGramInt k d *ᵥ w) < 2 * (kappa k : ℤ) ^ 2 := by
  rw [latticeFreq_candBasis hk hd1 hd8 w]
  have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [show 8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 =
        4 * Real.pi ^ 2 * ((2 * (kappa k : ℤ) ^ 2 : ℤ) : ℝ) by push_cast; ring,
    mul_lt_mul_iff_right₀ h4pi]
  exact Int.cast_lt

private lemma latticeFreq_candBasis_eq_iff {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    latticeFreq (candBasis k d) w = 8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 ↔
      w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2 := by
  rw [latticeFreq_candBasis hk hd1 hd8 w]
  have h4pi : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  rw [show 8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 =
        4 * Real.pi ^ 2 * ((2 * (kappa k : ℤ) ^ 2 : ℤ) : ℝ) by push_cast; ring,
    mul_right_inj' h4pi]
  exact Int.cast_inj

private lemma latticeFreq_candBasis_gt_iff {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 < latticeFreq (candBasis k d) w ↔
      2 * (kappa k : ℤ) ^ 2 < w ⬝ᵥ (candGramInt k d *ᵥ w) := by
  rw [latticeFreq_candBasis hk hd1 hd8 w]
  have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [show 8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 =
        4 * Real.pi ^ 2 * ((2 * (kappa k : ℤ) ^ 2 : ℤ) : ℝ) by push_cast; ring,
    mul_lt_mul_iff_right₀ h4pi]
  exact Int.cast_lt

/-- Half-multiplicity `candHalfMultK12 d` is strictly positive for $1 \le d \le 8$. -/
theorem candHalfMultK12_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < candHalfMultK12 d := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Half-multiplicity `candHalfMultK3 d` is strictly positive for $1 \le d \le 8$. -/
theorem candHalfMultK3_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < candHalfMultK3 d := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact $k$-th Laplacian eigenvalue of the candidate torus $T^\circ_{k,d}$:
$\lambda_k(T^\circ_{k,d}) = 8 \pi^2 \kappa(k)^2$. -/
theorem laplaceEigenvalue_candBasis {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
      (LatticeFlatTorus (candBasis_det_ne_zero hk hd1 hd8)) k =
      8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by
  set μ : ℝ := 8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2
  have hfin_le : {w : Fin d → ℤ | latticeFreq (candBasis k d) w ≤ μ}.Finite :=
    finite_latticeFreq_le (candBasis_det_ne_zero hk hd1 hd8) μ
  have hfin_lt : {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) < 2 * (kappa k : ℤ) ^ 2}.Finite :=
    hfin_le.subset fun w hw ↦ ((latticeFreq_candBasis_lt_iff hk hd1 hd8 w).mpr hw).le
  have hfin_eq : {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2}.Finite :=
    hfin_le.subset fun w hw ↦ ((latticeFreq_candBasis_eq_iff hk hd1 hd8 w).mpr hw).le
  set S_lt : Finset (Fin d → ℤ) := hfin_lt.toFinset
  set S_eq : Finset (Fin d → ℤ) := hfin_eq.toFinset
  have hdisj : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have h1' : w ⬝ᵥ (candGramInt k d *ᵥ w) < 2 * (kappa k : ℤ) ^ 2 :=
      (Set.Finite.mem_toFinset hfin_lt).mp h1
    have h2' : w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2 :=
      (Set.Finite.mem_toFinset hfin_eq).mp h2
    omega
  have hlt : ∀ w ∈ S_lt, latticeFreq (candBasis k d) w < μ := fun w hw ↦
    (latticeFreq_candBasis_lt_iff hk hd1 hd8 w).mpr ((Set.Finite.mem_toFinset hfin_lt).mp hw)
  have heq : ∀ w ∈ S_eq, latticeFreq (candBasis k d) w = μ := fun w hw ↦
    (latticeFreq_candBasis_eq_iff hk hd1 hd8 w).mpr ((Set.Finite.mem_toFinset hfin_eq).mp hw)
  have hgt : ∀ w, w ∉ S_lt → w ∉ S_eq → μ < latticeFreq (candBasis k d) w := by
    intro w h1 h2
    have h1' : ¬ (w ⬝ᵥ (candGramInt k d *ᵥ w) < 2 * (kappa k : ℤ) ^ 2) :=
      fun h ↦ h1 ((Set.Finite.mem_toFinset hfin_lt).mpr h)
    have h2' : w ⬝ᵥ (candGramInt k d *ᵥ w) ≠ 2 * (kappa k : ℤ) ^ 2 :=
      fun h ↦ h2 ((Set.Finite.mem_toFinset hfin_eq).mpr h)
    exact (latticeFreq_candBasis_gt_iff hk hd1 hd8 w).mpr (by omega)
  have hcard_lt : S_lt.card = kappa k - 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_lt, ncard_candGramInt_lt_two_K hk hd1 hd8]
  have hcard_eq_ge : 2 ≤ S_eq.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_eq]
    by_cases hk2 : k ≤ 2
    · rw [ncard_candGramInt_eq_two_K_k12 hk hk2 hd1 hd8]
      have := candHalfMultK12_pos hd1 hd8; omega
    · rw [ncard_candGramInt_eq_two_K_k3 (by omega) hd1 hd8]
      have := candHalfMultK3_pos hd1 hd8; omega
  have hkap_def : kappa k = 2 * ((k + 1) / 2) := kappa_def k
  have hk_lo : S_lt.card ≤ k := by omega
  have hk_hi : k < S_lt.card + S_eq.card := by omega
  exact laplaceEigenvalue_latticeTorus_eq_of_sublevel_partition hd1
    (candBasis_det_ne_zero hk hd1 hd8) hdisj hlt heq hgt hk_lo hk_hi

/-- Determinant form of the volume-normalized eigenvalue of `candBasis k d`:
$\Lambda_{k,d}(B^\circ_{k,d}) = 8 \pi^2 \kappa(k)^2 (\det G^\circ_{k,d})^{-1/d}$. -/
theorem volumeNormEigenvalue_candBasis_eq_det {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    volumeNormEigenvalue k (candBasis k d) =
      8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 * (candGram k d).det ^ (-(1 : ℝ) / d) := by
  have hdet_ne : (candBasis k d).det ≠ 0 := candBasis_det_ne_zero hk hd1 hd8
  have hdet_G : (candGram k d).det = |(candBasis k d).det| ^ (-2 : ℝ) := by
    have h1 := congrArg Matrix.det (candBasis_inv_mul_inv_transpose hk hd1 hd8)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at h1
    have hsq : ((candBasis k d).det)⁻¹ * ((candBasis k d).det)⁻¹ =
        (|(candBasis k d).det| ^ (2 : ℕ))⁻¹ := by
      rw [sq_abs]; ring
    rw [← h1, hsq, ← Real.rpow_natCast |(candBasis k d).det| 2,
      ← Real.rpow_neg (abs_nonneg _), Nat.cast_ofNat]
  have hrpow : (candGram k d).det ^ (-(1 : ℝ) / d) = |(candBasis k d).det| ^ ((2 : ℝ) / d) := by
    rw [hdet_G, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hdet_ne,
    laplaceEigenvalue_candBasis hk hd1 hd8, hrpow]

/-- Closed-form expression for the $k$-th volume-normalized eigenvalue of $T^\circ_{k,d}$:
$\Lambda_{k,d}(B^\circ_{k,d}) = h_d \pi^2 (\kappa(k)^4 / (\kappa(k)^2 - c_d))^{1/d}$. -/
theorem volumeNormEigenvalue_candBasis {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    volumeNormEigenvalue k (candBasis k d) =
      candScaleConst d * Real.pi ^ 2 *
        ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst d)) ^ (1 / (d : ℝ)) := by
  rw [volumeNormEigenvalue_candBasis_eq_det hk hd1 hd8, candLamFormula_eq hk hd1 hd8]

private lemma candShiftConst_bounds {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 ≤ candShiftConst d ∧ candShiftConst d ≤ 3 := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [candShiftConst_one, candShiftConst_two, candShiftConst_three, candShiftConst_four,
      candShiftConst_five, candShiftConst_six, candShiftConst_seven, candShiftConst_eight] <;>
    norm_num

private lemma candScaleConst_pos' {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < candScaleConst d := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [candScaleConst_one]; positivity
  · rw [candScaleConst_two]; positivity
  · rw [candScaleConst_three]; positivity
  · rw [candScaleConst_four]; positivity
  · rw [candScaleConst_five]; positivity
  · rw [candScaleConst_six]; positivity
  · rw [candScaleConst_seven]; positivity
  · rw [candScaleConst_eight]; positivity

/-- Asymptotic-scale lower bound for the candidate torus $T^\circ_{k,d}$:
$h_d \pi^2 \kappa(k)^{2/d} \le \Lambda_{k,d}(B^\circ_{k,d})$. -/
theorem candBasis_eigenvalue_lower_bound {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    candScaleConst d * Real.pi ^ 2 * (kappa k : ℝ) ^ ((2 : ℝ) / d) ≤
      volumeNormEigenvalue k (candBasis k d) := by
  rw [volumeNormEigenvalue_candBasis hk hd1 hd8]
  have hK_ge4 : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hkap_pos : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
  obtain ⟨hc_nn, hc_le⟩ := candShiftConst_bounds hd1 hd8
  have hsub_pos : 0 < (kappa k : ℝ) ^ 2 - candShiftConst d := by linarith
  have hfrac : (kappa k : ℝ) ^ 2 ≤ (kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst d) := by
    rw [le_div_iff₀ hsub_pos]
    nlinarith
  have hrpow : (kappa k : ℝ) ^ ((2 : ℝ) / d) ≤
      ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst d)) ^ (1 / (d : ℝ)) := by
    have hpow2 : (kappa k : ℝ) ^ ((2 : ℝ) / d) = ((kappa k : ℝ) ^ 2) ^ (1 / (d : ℝ)) := by
      rw [← Real.rpow_natCast (kappa k : ℝ) 2, ← Real.rpow_mul hkap_pos.le]
      congr 1; push_cast; ring
    rw [hpow2]
    exact Real.rpow_le_rpow (by positivity) hfrac (by positivity)
  have hpref : 0 ≤ candScaleConst d * Real.pi ^ 2 := by
    have := candScaleConst_pos' hd1 hd8; positivity
  exact mul_le_mul_of_nonneg_left hrpow hpref

/-- Lower bound on the optimal volume-normalized eigenvalue $\Lambda^\star_{k,d}$ obtained by
evaluating at $B^\circ_{k,d}$: $h_d \pi^2 \kappa(k)^{2/d} \le \Lambda^\star_{k,d}$. -/
theorem optVolumeNormEigenvalue_ge_candScaleConst {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) :
    candScaleConst d * Real.pi ^ 2 * (kappa k : ℝ) ^ ((2 : ℝ) / d) ≤
      optVolumeNormEigenvalue k d :=
  (candBasis_eigenvalue_lower_bound hk hd1 hd8).trans
    (volumeNormEigenvalue_le_opt k hd1 (candBasis_det_ne_zero hk hd1 hd8))

/-- Exact multiplicity of the $k$-th Laplacian eigenvalue of $T^\circ_{k,d}$ for $k \in \{1, 2\}$
and $1 \le d \le 8$. -/
theorem multiplicity_candBasis_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) :
    {n : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
        (LatticeFlatTorus (candBasis_det_ne_zero hk1 hd1 hd8)) n =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
        (LatticeFlatTorus (candBasis_det_ne_zero hk1 hd1 hd8)) k}.ncard =
      2 * candHalfMultK12 d := by
  rw [laplaceEigenvalue_candBasis hk1 hd1 hd8,
    ncard_laplaceEigenvalue_eq_latticeFreq_eq hd1 (candBasis_det_ne_zero hk1 hd1 hd8)]
  have hset : {w : Fin d → ℤ | latticeFreq (candBasis k d) w =
      8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2} =
      {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2} := by
    ext w; exact latticeFreq_candBasis_eq_iff hk1 hd1 hd8 w
  rw [hset, ncard_candGramInt_eq_two_K_k12 hk1 hk2 hd1 hd8]

/-- Exact multiplicity of the $k$-th Laplacian eigenvalue of $T^\circ_{k,d}$ for $k \ge 3$ and
$1 \le d \le 8$. -/
theorem multiplicity_candBasis_k3 {k d : ℕ} (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    {n : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
        (LatticeFlatTorus (candBasis_det_ne_zero (k := k) (by omega) hd1 hd8)) n =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
        (LatticeFlatTorus (candBasis_det_ne_zero (k := k) (by omega) hd1 hd8)) k}.ncard =
      2 * candHalfMultK3 d := by
  rw [laplaceEigenvalue_candBasis (by omega) hd1 hd8,
    ncard_laplaceEigenvalue_eq_latticeFreq_eq hd1 (candBasis_det_ne_zero (by omega) hd1 hd8)]
  have hset : {w : Fin d → ℤ | latticeFreq (candBasis k d) w =
      8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2} =
      {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2} := by
    ext w; exact latticeFreq_candBasis_eq_iff (by omega) hd1 hd8 w
  rw [hset, ncard_candGramInt_eq_two_K_k3 hk hd1 hd8]

/-- Exact characterization of the integer lattice vectors achieving the $k$-th Laplacian
eigenvalue of $T^\circ_{k,d}$ for $k \in \{1, 2\}$ and $1 \le d \le 8$. -/
theorem eigenvectors_candBasis_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) (w : Fin d → ℤ) :
    latticeFreq (candBasis k d) w =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
          (LatticeFlatTorus (candBasis_det_ne_zero hk1 hd1 hd8)) k ↔
      ∃ i : Fin (candHalfMultK12 d),
        w = lattVecsK12Dim d hd1 hd8 i ∨ w = -lattVecsK12Dim d hd1 hd8 i := by
  rw [laplaceEigenvalue_candBasis hk1 hd1 hd8, latticeFreq_candBasis_eq_iff hk1 hd1 hd8 w,
    candGramInt_eq_two_K_iff_k12 hk1 hk2 hd1 hd8 w]

/-- Exact characterization of the integer lattice vectors achieving the $k$-th Laplacian
eigenvalue of $T^\circ_{k,d}$ for $k \ge 3$ and $1 \le d \le 8$. -/
theorem eigenvectors_candBasis_k3 {k d : ℕ} (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    latticeFreq (candBasis k d) w =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
          (LatticeFlatTorus (candBasis_det_ne_zero (k := k) (by omega) hd1 hd8)) k ↔
      ∃ i : Fin (candHalfMultK3 d),
        w = lattVecsK3Dim k d hd1 hd8 i ∨ w = -lattVecsK3Dim k d hd1 hd8 i := by
  rw [laplaceEigenvalue_candBasis (by omega) hd1 hd8,
    latticeFreq_candBasis_eq_iff (by omega) hd1 hd8 w,
    candGramInt_eq_two_K_iff_k3 hk hd1 hd8 w]

/-- Exact characterization of the nonzero integer lattice vectors with frequency strictly below
the $k$-th Laplacian eigenvalue of $T^\circ_{k,d}$: they are precisely the signed multiples of the
last standard basis vector with magnitude $1 \le j < \lceil k / 2 \rceil$. -/
theorem strictlyShorter_candBasis {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    (latticeFreq (candBasis k d) w <
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
          (LatticeFlatTorus (candBasis_det_ne_zero hk hd1 hd8)) k ∧ w ≠ 0) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j < (k + 1) / 2 ∧
        (w = (fun r : Fin d ↦ if r.1 = d - 1 then (j : ℤ) else 0) ∨
          w = (fun r : Fin d ↦ if r.1 = d - 1 then -(j : ℤ) else 0)) := by
  rw [laplaceEigenvalue_candBasis hk hd1 hd8, latticeFreq_candBasis_lt_iff hk hd1 hd8 w,
    candGramInt_lt_two_K_iff hk hd1 hd8 w]
  have hkhalf : kappa k / 2 = (k + 1) / 2 := by rw [kappa_def]; omega
  rw [hkhalf]
  constructor
  · rintro ⟨⟨hz, habs⟩, hne⟩
    have hlast_ne : w ⟨d - 1, by omega⟩ ≠ 0 := by
      intro h0
      apply hne; ext r
      by_cases hr : r.1 + 1 < d
      · exact hz r hr
      · have hr' : r = ⟨d - 1, by omega⟩ := by
          ext; dsimp; have := r.2; omega
        simpa [hr'] using h0
    refine ⟨(w ⟨d - 1, by omega⟩).natAbs, Int.natAbs_pos.mpr hlast_ne, ?_, ?_⟩
    · have : ((w ⟨d - 1, by omega⟩).natAbs : ℤ) < ((k + 1) / 2 : ℕ) := by
        rwa [Int.natCast_natAbs]
      exact_mod_cast this
    · rcases Int.natAbs_eq (w ⟨d - 1, by omega⟩) with hpos | hneg
      · left; ext r
        split_ifs with hr
        · have hr' : r = ⟨d - 1, by omega⟩ := Fin.ext hr
          rw [hr', hpos]; simp
        · exact hz r (by have := r.2; omega)
      · right; ext r
        split_ifs with hr
        · have hr' : r = ⟨d - 1, by omega⟩ := Fin.ext hr
          rw [hr', hneg]; simp
        · exact hz r (by have := r.2; omega)
  · rintro ⟨j, hj1, hjlt, rfl | rfl⟩
    · refine ⟨⟨fun r hr ↦ by simp [show r.1 ≠ d - 1 by omega], ?_⟩, ?_⟩
      · simp only [↓reduceIte, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) j)]
        exact_mod_cast hjlt
      · intro h0
        have := congrFun h0 ⟨d - 1, by omega⟩
        simp only [↓reduceIte, Pi.zero_apply] at this
        omega
    · refine ⟨⟨fun r hr ↦ by simp [show r.1 ≠ d - 1 by omega], ?_⟩, ?_⟩
      · simp only [↓reduceIte, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) j)]
        exact_mod_cast hjlt
      · intro h0
        have := congrFun h0 ⟨d - 1, by omega⟩
        simp only [↓reduceIte, Pi.zero_apply] at this
        omega

/-- Every tabulated entry of `lamValsTable` matches the volume-normalized eigenvalue
$\Lambda_{k,d}(B^\circ_{k,d})$ for $k \in \{2r + 1, 2r + 2\}$ and $d = c + 1$ to within $0.001$. -/
theorem volumeNormEigenvalue_candBasis_lamValsTable_approx (r : Fin 10) (c : Fin 8)
    {k : ℕ} (hk : k = 2 * r.1 + 1 ∨ k = 2 * r.1 + 2) :
    |volumeNormEigenvalue k (candBasis k (c.1 + 1)) - (lamValsTable r c : ℝ)| < 0.001 := by
  have hk1 : 1 ≤ k := by omega
  have hd1 : 1 ≤ c.1 + 1 := by omega
  have hd8 : c.1 + 1 ≤ 8 := by omega
  have hkap : kappa k = kappa (2 * r.1 + 1) := by
    rcases hk with rfl | rfl
    · rfl
    · rw [kappa_two_mul_add_one, show 2 * r.1 + 2 = 2 * (r.1 + 1) by omega, kappa_two_mul]
  have hG : candGram k (c.1 + 1) = candGram (2 * r.1 + 1) (c.1 + 1) := by
    ext i j; simp [calG_apply, hkap]
  rw [volumeNormEigenvalue_candBasis_eq_det hk1 hd1 hd8, hkap, hG]
  exact (lamValsTable_approx r c).trans (by norm_num)

end SpectrumAndEigenvalues

section LaminatedStructure

private lemma exists_laminated_dualBasis_succ {k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      B.det ≠ 0 ∧ dualGram B = candGram k (m + 1) ∧
      (∀ j : Fin m, B⁻¹ᵀ 0 j.succ = 0) ∧
      (∀ i j : Fin m, B⁻¹ᵀ i.succ j.succ = (candBasis k m)⁻¹ᵀ i j) := by
  have hm8 : m ≤ 8 := by omega
  have hm1_8 : m + 1 ≤ 8 := by omega
  set G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := candGram k (m + 1)
  set Gp : Matrix (Fin m) (Fin m) ℝ := candGram k m
  have hG_sub : ∀ i j : Fin m, G i.succ j.succ = Gp i j := fun i j ↦ by
    simp only [G, Gp, candGram_apply hm1_8, candGram_apply hm8]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  have hG_symm : G.IsSymm := isSymm_candGram k (m + 1)
  set g : ℝ := G 0 0
  set u : Fin m → ℝ := fun j ↦ G j.succ 0
  have hG_top : ∀ j : Fin m, G 0 j.succ = u j := fun j ↦ by
    have := congrFun (congrFun hG_symm.eq j.succ) 0
    simpa [u] using this
  set L : Matrix (Fin m) (Fin m) ℝ := (candBasis k m)⁻¹ᵀ
  have hL_det : L.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (candBasis_det_ne_zero hk hm1 hm8)
  have hLt_det : Lᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hLtL : Lᵀ * L = Gp := by
    simpa [L, Gp, Matrix.transpose_transpose] using candBasis_inv_mul_inv_transpose hk hm1 hm8
  set v : Fin m → ℝ := Lᵀ⁻¹ *ᵥ u
  have hLtv : Lᵀ *ᵥ v = u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Lᵀ (isUnit_iff_ne_zero.mpr hLt_det),
      one_mulVec]
  set y : Fin m → ℝ := -(L⁻¹ *ᵥ v)
  have hLy : L *ᵥ y = -v := by
    dsimp only [y]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hL_det), one_mulVec]
  have hGpy : Gp *ᵥ y = -u := by
    rw [← hLtL, ← Matrix.mulVec_mulVec, hLy, Matrix.mulVec_neg, hLtv]
  have huy : u ⬝ᵥ y = -(v ⬝ᵥ v) := by
    calc u ⬝ᵥ y = y ⬝ᵥ (Lᵀ *ᵥ v) := by rw [← hLtv, dotProduct_comm]
      _ = (y ᵥ* Lᵀ) ⬝ᵥ v := Matrix.dotProduct_mulVec y Lᵀ v
      _ = (L *ᵥ y) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
      _ = -(v ⬝ᵥ v) := by rw [hLy, neg_dotProduct]
  have hschur_pos : 0 < g - v ⬝ᵥ v := by
    set x : Fin (m + 1) → ℝ := Fin.cons 1 y
    have hx_ne : x ≠ 0 := by
      intro hx0
      have := congrFun hx0 0
      simp [x] at this
    have hpos := (candGram_posDef hk (Nat.succ_pos m) hm1_8).dotProduct_mulVec_pos hx_ne
    have hGx0 : (G *ᵥ x) 0 = g - v ⬝ᵥ v := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ,
        mul_one]
      have hsum : ∑ i : Fin m, G 0 i.succ * y i = u ⬝ᵥ y := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hG_top i]
      rw [hsum, huy]
      change g - v ⬝ᵥ v = g - v ⬝ᵥ v
      rfl
    have hGxs : ∀ i : Fin m, (G *ᵥ x) i.succ = 0 := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ,
        mul_one]
      have hsum : ∑ j : Fin m, G i.succ j.succ * y j = (Gp *ᵥ y) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hG_sub i j]
      rw [hsum, hGpy, Pi.neg_apply]; dsimp [u]; ring
    have hquad : star x ⬝ᵥ (G *ᵥ x) = g - v ⬝ᵥ v := by
      simp only [star_trivial, dotProduct, Fin.sum_univ_succ, hGx0, hGxs, mul_zero,
        Finset.sum_const_zero, add_zero, x, Fin.cons_zero, one_mul]
    rw [hquad] at hpos
    exact hpos
  set s : ℝ := Real.sqrt (g - v ⬝ᵥ v)
  have hs_sq : s ^ 2 = g - v ⬝ᵥ v := Real.sq_sqrt hschur_pos.le
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.cases
      (Fin.cases s (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (v i') (fun j' ↦ L i' j') j) i
  have hM00 : M 0 0 = s := rfl
  have hM0s : ∀ j : Fin m, M 0 j.succ = 0 := fun _ ↦ rfl
  have hMs0 : ∀ i : Fin m, M i.succ 0 = v i := fun _ ↦ rfl
  have hMss : ∀ i j : Fin m, M i.succ j.succ = L i j := fun _ _ ↦ rfl
  have hMtM : Mᵀ * M = G := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hM00, hMs0]
      change s * s + v ⬝ᵥ v = g
      nlinarith [hs_sq]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hM00, hM0s, hMs0,
        hMss, mul_zero, zero_add]
      have h1 : ∑ r : Fin m, v r * L r j' = (Lᵀ *ᵥ v) j' := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [h1, hLtv, hG_top j']
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hM00, hM0s, hMs0,
        hMss, zero_mul, zero_add]
      have h1 : ∑ r : Fin m, L r i' * v r = (Lᵀ *ᵥ v) i' := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [h1, hLtv]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hM0s, hMss,
        mul_zero, zero_add]
      have h1 : ∑ r : Fin m, L r i' * L r j' = (Lᵀ * L) i' j' := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [h1, hLtL, hG_sub i' j']
  have hM_det : M.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hMtM
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hdet
    exact (det_candGram_pos hk (by omega : 1 ≤ m + 1) hm1_8).ne hdet
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M⁻¹ᵀ
  have hB_det : B.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM_det
  have hB_inv : B⁻¹ = Mᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [B]
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det),
      Matrix.transpose_one]
  have hB_invT : B⁻¹ᵀ = M := by rw [hB_inv, Matrix.transpose_transpose]
  refine ⟨B, hB_det, ?_, fun j ↦ ?_, fun i j ↦ ?_⟩
  · rw [dualGram_def, hB_inv, Matrix.transpose_transpose, hMtM]
  · rw [hB_invT, hM0s]
  · rw [hB_invT, hMss]

/-- Laminated dual basis factorization: for every $k \ge 1$ and $2 \le d \le 8$, there exists an
invertible basis $B$ with dual Gram matrix $G^\circ_{k,d}$ whose dual basis $B^{-\top}$ has zeros
in its upper-right row and embeds $(B^\circ_{k,d-1})^{-\top}$ in its lower-right $(d-1)\times(d-1)$
block. -/
theorem exists_laminated_dualBasis {k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ,
      B.det ≠ 0 ∧ dualGram B = candGram k d ∧
      (∀ j : Fin (d - 1), B⁻¹ᵀ ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩ = 0) ∧
      (∀ i j : Fin (d - 1),
        B⁻¹ᵀ ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = (candBasis k (d - 1))⁻¹ᵀ i j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨B, hdet, hgram, hzero, hblock⟩ :=
    exists_laminated_dualBasis_succ hk (by omega : 1 ≤ m) (by omega : m ≤ 7)
  exact ⟨B, hdet, hgram, fun j ↦ hzero j, fun i j ↦ hblock i j⟩

end LaminatedStructure

section StationarityAndNonUniqueness

private lemma sum_perturbationMatrix_eq_zero_of_mul_candGram {k d m' : ℕ}
    (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (c : Fin m' → ℝ) (vs : Fin m' → (Fin d → ℤ))
    (hmul : (∑ j : Fin m', c j •
        Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ))) * candGram k d =
      ((2 * (kappa k : ℝ) ^ 2 / (d : ℝ)) * ∑ j : Fin m', c j) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ∑ j : Fin m', c j • perturbationMatrix (candGram k d)
      (volumeNormEigenvalue k (candBasis k d)) (vs j) = 0 := by
  have hdet_ne : (candGram k d).det ≠ 0 := (det_candGram_pos hk hd1 hd8).ne'
  have houter : ∑ j : Fin m', c j •
      Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ)) =
      ((2 * (kappa k : ℝ) ^ 2 / (d : ℝ)) * ∑ j : Fin m', c j) • (candGram k d)⁻¹ := by
    have h := congrArg (· * (candGram k d)⁻¹) hmul
    simp only [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (candGram k d) (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at h
    exact h
  set α : ℝ := 4 * Real.pi ^ 2 * (candGram k d).det ^ (-(1 : ℝ) / d)
  have hΛ : volumeNormEigenvalue k (candBasis k d) = α * (2 * (kappa k : ℝ) ^ 2) := by
    rw [volumeNormEigenvalue_candBasis_eq_det hk hd1 hd8]; dsimp [α]; ring
  calc ∑ j : Fin m', c j • perturbationMatrix (candGram k d)
          (volumeNormEigenvalue k (candBasis k d)) (vs j)
      = ∑ j : Fin m', (-(c j * (volumeNormEigenvalue k (candBasis k d) / (d : ℝ))) •
            (candGram k d)⁻¹ +
          (c j * α) • Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [perturbationMatrix_def, smul_add, smul_smul, smul_smul]; simp [α]
    _ = -((volumeNormEigenvalue k (candBasis k d) / (d : ℝ)) * ∑ j : Fin m', c j) •
          (candGram k d)⁻¹ +
        α • ∑ j : Fin m', c j •
          Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.smul_sum]
        congr 1
        · congr 1
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul, mul_comm]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_comm]
    _ = 0 := by
        rw [houter, smul_smul, hΛ, ← add_smul]
        convert zero_smul ℝ (candGram k d)⁻¹
        ring

/-- Weighted sum of perturbation matrices vanishes at $G^\circ_{k,d}$ for $k \in \{1, 2\}$ and
$2 \le d \le 8$. -/
theorem candGram_sum_perturbationMatrix_eq_zero_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    ∑ j : Fin (candHalfMultK12 d),
      candStatCoeffK12 d (by omega) hd8 j •
        perturbationMatrix (candGram k d) (volumeNormEigenvalue k (candBasis k d))
          (lattVecsK12Dim d (by omega) hd8 j) = 0 :=
  sum_perturbationMatrix_eq_zero_of_mul_candGram hk1 (by omega) hd8 _ _
    (candStat_sum_outerProducts_mul_candGram_k12 hk1 hk2 hd2 hd8)

/-- Weighted sum of perturbation matrices vanishes at $G^\circ_{k,d}$ for $k \ge 3$ and
$2 \le d \le 8$. -/
theorem candGram_sum_perturbationMatrix_eq_zero_k3 {k d : ℕ} (hk : 3 ≤ k)
    (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    ∑ j : Fin (candHalfMultK3 d),
      candStatCoeffK3 k d (by omega) hd8 j •
        perturbationMatrix (candGram k d) (volumeNormEigenvalue k (candBasis k d))
          (lattVecsK3Dim k d (by omega) hd8 j) = 0 :=
  sum_perturbationMatrix_eq_zero_of_mul_candGram (by omega) (by omega) hd8 _ _
    (candStat_sum_outerProducts_mul_candGram_k3 hk hd2 hd8)

/-- First-order stationarity of the candidate flat torus $T^\circ_{k,d}$ for $k \in \{1, 2\}$ and
$2 \le d \le 8$. -/
theorem candGram_isStationaryPoint_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    IsStationaryPoint (candGram k d) (volumeNormEigenvalue k (candBasis k d))
      (lattVecsK12Dim d (by omega) hd8) := by
  rw [isStationaryPoint_iff_exists_nonneg_comb (candGram_posDef hk1 (by omega) hd8)]
  refine ⟨candStatCoeffK12 d (by omega) hd8,
    fun j ↦ (candStatCoeffK12_pos (by omega) hd8 j).le,
    ⟨⟨0, candHalfMultK12_pos (by omega) hd8⟩,
      (candStatCoeffK12_pos (by omega) hd8 _).ne'⟩,
    candGram_sum_perturbationMatrix_eq_zero_k12 hk1 hk2 hd2 hd8⟩

/-- First-order stationarity of the candidate flat torus $T^\circ_{k,d}$ for $k \ge 3$ and
$2 \le d \le 8$. -/
theorem candGram_isStationaryPoint_k3 {k d : ℕ} (hk : 3 ≤ k)
    (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    IsStationaryPoint (candGram k d) (volumeNormEigenvalue k (candBasis k d))
      (lattVecsK3Dim k d (by omega) hd8) := by
  rw [isStationaryPoint_iff_exists_nonneg_comb (candGram_posDef (by omega) (by omega) hd8)]
  refine ⟨candStatCoeffK3 k d (by omega) hd8,
    fun j ↦ (candStatCoeffK3_pos hk hd2 hd8 j).le,
    ⟨⟨0, candHalfMultK3_pos (by omega) hd8⟩,
      (candStatCoeffK3_pos hk hd2 hd8 _).ne'⟩,
    candGram_sum_perturbationMatrix_eq_zero_k3 hk hd2 hd8⟩

/-- Explicit worked verification of the stationarity identity in dimension three using the closed
forms for $(G^\circ_{k,3})^{-1}$, $\sum_j c^\circ_j$, and $\sum_j c^\circ_j v_j v_j^\top$. -/
theorem candGram_three_worked_stationarity {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : Fin (candHalfMultK3 3),
      candStatCoeffK3 k 3 (by omega) (by omega) j •
        perturbationMatrix (candGram k 3) (volumeNormEigenvalue k (candBasis k 3))
          (lattVecsK3Dim k 3 (by omega) (by omega) j) = 0 := by
  have hK4 : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hkap_ne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
  have hden : 3 * (kappa k : ℝ) ^ 2 - 4 ≠ 0 := by linarith
  set α : ℝ := 4 * Real.pi ^ 2 * (candGram k 3).det ^ (-(1 : ℝ) / 3)
  have hΛ : volumeNormEigenvalue k (candBasis k 3) = 2 * α * (kappa k : ℝ) ^ 2 := by
    rw [volumeNormEigenvalue_candBasis_eq_det hk (by omega) (by omega)]; dsimp [α]; ring
  have hdecomp :
      ∑ j : Fin (candHalfMultK3 3),
        candStatCoeffK3 k 3 (by omega) (by omega) j •
          perturbationMatrix (candGram k 3) (volumeNormEigenvalue k (candBasis k 3))
            (lattVecsK3Dim k 3 (by omega) (by omega) j) =
      -((volumeNormEigenvalue k (candBasis k 3) / 3) *
          ∑ j : Fin (candHalfMultK3 3), candStatCoeffK3 k 3 (by omega) (by omega) j) •
          (candGram k 3)⁻¹ +
      α • ∑ j : Fin (candHalfMultK3 3),
          candStatCoeffK3 k 3 (by omega) (by omega) j •
            Matrix.vecMulVec (fun i ↦ (lattVecsK3Dim k 3 (by omega) (by omega) j i : ℝ))
              (fun i ↦ (lattVecsK3Dim k 3 (by omega) (by omega) j i : ℝ)) := by
    calc ∑ j : Fin (candHalfMultK3 3),
          candStatCoeffK3 k 3 (by omega) (by omega) j •
            perturbationMatrix (candGram k 3) (volumeNormEigenvalue k (candBasis k 3))
              (lattVecsK3Dim k 3 (by omega) (by omega) j)
        = ∑ j : Fin (candHalfMultK3 3),
            (-(candStatCoeffK3 k 3 (by omega) (by omega) j *
                (volumeNormEigenvalue k (candBasis k 3) / 3)) • (candGram k 3)⁻¹ +
              (candStatCoeffK3 k 3 (by omega) (by omega) j * α) •
                Matrix.vecMulVec (fun i ↦ (lattVecsK3Dim k 3 (by omega) (by omega) j i : ℝ))
                  (fun i ↦ (lattVecsK3Dim k 3 (by omega) (by omega) j i : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [perturbationMatrix_def, smul_add, smul_smul, smul_smul]
          simp [α]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.smul_sum]
          congr 1
          · congr 1
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul, mul_comm]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, mul_comm]
  rw [hdecomp, candGram_three_inv hk, sum_candStatCoeffK3_three hk,
    sum_candStatCoeffK3_outerProducts_three hk, hΛ, smul_smul]
  have hcoef :
      -((2 * α * (kappa k : ℝ) ^ 2 / 3) *
          (3 * (3 * (kappa k : ℝ) ^ 2 - 4) / (kappa k : ℝ) ^ 2)) *
        (1 / (8 * (3 * (kappa k : ℝ) ^ 2 - 4))) = -(α / 4) := by
    have h1 : 3 * (3 * (kappa k : ℝ) ^ 2 - 4) / (kappa k : ℝ) ^ 2 *
        (1 / (8 * (3 * (kappa k : ℝ) ^ 2 - 4))) = 3 / (8 * (kappa k : ℝ) ^ 2) := by
      field_simp [hkap_ne, hden]
    calc -((2 * α * (kappa k : ℝ) ^ 2 / 3) *
            (3 * (3 * (kappa k : ℝ) ^ 2 - 4) / (kappa k : ℝ) ^ 2)) *
          (1 / (8 * (3 * (kappa k : ℝ) ^ 2 - 4)))
        = -(2 * α * (kappa k : ℝ) ^ 2 / 3) *
            (3 * (3 * (kappa k : ℝ) ^ 2 - 4) / (kappa k : ℝ) ^ 2 *
              (1 / (8 * (3 * (kappa k : ℝ) ^ 2 - 4)))) := by ring
      _ = -(2 * α * (kappa k : ℝ) ^ 2 / 3) * (3 / (8 * (kappa k : ℝ) ^ 2)) := by rw [h1]
      _ = -(α / 4) := by field_simp [hkap_ne]; ring
  rw [hcoef]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
  fin_cases r <;> fin_cases c <;> simp <;> field_simp <;> ring

private lemma finrank_symmMatSubmodule_le {d : ℕ} (hd4 : 4 ≤ d) (hd8 : d ≤ 8) :
    Module.finrank ℝ (symmMatSubmodule d) ≤ d * (d + 1) / 2 := by
  let U := {p : Fin d × Fin d // p.1 ≤ p.2}
  let φ : symmMatSubmodule d →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun A p ↦ A.1 p.1.1 p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ : Function.Injective φ := by
    intro A B hAB
    ext i j
    rcases le_total i j with hij | hji
    · exact congrFun hAB ⟨(i, j), hij⟩
    · have hA : A.1 i j = A.1 j i := by
        have := congrFun (congrFun ((mem_symmMatSubmodule_iff.mp A.2).eq) j) i
        simpa using this
      have hB : B.1 i j = B.1 j i := by
        have := congrFun (congrFun ((mem_symmMatSubmodule_iff.mp B.2).eq) j) i
        simpa using this
      rw [hA, hB]
      exact congrFun hAB ⟨(j, i), hji⟩
  have hcard : Fintype.card U = d * (d + 1) / 2 := by
    rcases (by omega : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  calc Module.finrank ℝ (symmMatSubmodule d)
      ≤ Module.finrank ℝ (U → ℝ) := LinearMap.finrank_le_finrank_of_injective hφ
    _ = Fintype.card U := Module.finrank_pi ℝ
    _ = d * (d + 1) / 2 := hcard

private lemma exists_distinct_pos_stationarity_of_gt {d m' : ℕ} (hd4 : 4 ≤ d) (hd8 : d ≤ 8)
    {G₀ : Matrix (Fin d) (Fin d) ℝ} (hG₀ : G₀.PosDef) {Λ : ℝ}
    {vs : Fin m' → (Fin d → ℤ)} (hval : ∀ j, gramModeVal G₀ (vs j) = Λ)
    (hgt : d * (d + 1) / 2 < m')
    (c₀ : Fin m' → ℝ) (hc₀_pos : ∀ j, 0 < c₀ j)
    (hc₀_sum : ∑ j : Fin m', c₀ j • perturbationMatrix G₀ Λ (vs j) = 0) :
    ∃ c₁ c₂ : Fin m' → ℝ, c₁ ≠ c₂ ∧ c₁ ⟨0, by omega⟩ = c₂ ⟨0, by omega⟩ ∧
      (∀ j, 0 < c₁ j) ∧ (∀ j, 0 < c₂ j) ∧
      (∑ j : Fin m', c₁ j • perturbationMatrix G₀ Λ (vs j) = 0) ∧
      (∑ j : Fin m', c₂ j • perturbationMatrix G₀ Λ (vs j) = 0) := by
  let S₀ : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    symmMatSubmodule d ⊓ LinearMap.ker (frobInnerCLM G₀).toLinearMap
  have hS₀_lt : S₀ < symmMatSubmodule d := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have hG_symm : G₀ ∈ symmMatSubmodule d := mem_symmMatSubmodule_iff.mpr hG₀.isHermitian
    have hG_ker : G₀ ∈ LinearMap.ker (frobInnerCLM G₀).toLinearMap := (heq ▸ hG_symm).2
    have h0 : frobInner G₀ G₀ = 0 := by simpa [frobInnerCLM_apply] using hG_ker
    have hG0 : G₀ = 0 := (frobInner_self_eq_zero G₀).mp h0
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hdet0 : G₀.det = 0 := by rw [hG0, Matrix.det_zero]
    exact hG₀.det_pos.ne' hdet0
  have hfin_S₀ : Module.finrank ℝ S₀ < d * (d + 1) / 2 :=
    (Submodule.finrank_lt_finrank_of_lt hS₀_lt).trans_le (finrank_symmMatSubmodule_le hd4 hd8)
  have hM_mem : ∀ j : Fin m', perturbationMatrix G₀ Λ (vs j) ∈ S₀ := fun j ↦ by
    refine ⟨mem_symmMatSubmodule_iff.mpr (isSymm_perturbationMatrix hG₀.isHermitian Λ (vs j)), ?_⟩
    change frobInnerCLM G₀ (perturbationMatrix G₀ Λ (vs j)) = 0
    rw [frobInnerCLM_apply, frobInner_symm]
    simpa [one_smul] using frobInner_perturbationMatrix_self (by omega) hG₀ (hval j) 1
  let T : (Fin (m' - 1) → ℝ) →ₗ[ℝ] S₀ :=
    { toFun := fun u ↦ ⟨∑ j : Fin (m' - 1),
          u j • perturbationMatrix G₀ Λ (vs ⟨j.1 + 1, by omega⟩),
        Submodule.sum_mem S₀ fun j _ ↦ Submodule.smul_mem S₀ (u j) (hM_mem _)⟩
      map_add' := fun u₁ u₂ ↦ by
        ext r c
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        ext r c
        simp [Finset.smul_sum, smul_smul] }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨u, hu_ne, hu_zero⟩ : ∃ u : Fin (m' - 1) → ℝ, u ≠ 0 ∧ T u = 0 := by
    by_contra! hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu0
    exact hall u hu0 hu
  let w : Fin m' → ℝ := fun j ↦ if h : j.1 = 0 then 0 else u ⟨j.1 - 1, by omega⟩
  have hw0 : w ⟨0, by omega⟩ = 0 := by simp [w]
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hu_ne; ext j
    have h := congrFun hw ⟨j.1 + 1, by omega⟩
    simpa [w] using h
  have hw_sum : ∑ j : Fin m', w j • perturbationMatrix G₀ Λ (vs j) = 0 := by
    have hTu : ∑ j : Fin (m' - 1), u j • perturbationMatrix G₀ Λ (vs ⟨j.1 + 1, by omega⟩) = 0 :=
      congrArg Subtype.val hu_zero
    have heq_m : m' = (m' - 1) + 1 := by omega
    rw [← (finCongr heq_m).symm.sum_comp, Fin.sum_univ_succ]
    have hterm0 : w ((finCongr heq_m).symm 0) = 0 := by
      simp [w, finCongr_symm, finCongr_apply]
    rw [hterm0, zero_smul, zero_add]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hTu
    have hcast : (finCongr heq_m).symm j.succ = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hcast]
    simp [w]
  have hm'_ne : (Finset.univ : Finset (Fin m')).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set cmin : ℝ := Finset.univ.inf' hm'_ne c₀
  have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff hm'_ne).mpr fun j _ ↦ hc₀_pos j
  set wmax : ℝ := 1 + ∑ j : Fin m', |w j|
  have hwmax_pos : 0 < wmax := by
    have : 0 ≤ ∑ j : Fin m', |w j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  set ε : ℝ := cmin / (2 * wmax)
  have hε_pos : 0 < ε := by positivity
  refine ⟨c₀, fun j ↦ c₀ j + ε * w j, ?_, ?_, hc₀_pos, ?_, hc₀_sum, ?_⟩
  · intro heq
    apply hw_ne; ext j
    have h := congrFun heq j
    have h0 : ε * w j = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hε_pos.ne'
  · simp [hw0]
  · intro j
    have hcj : cmin ≤ c₀ j := Finset.inf'_le c₀ (Finset.mem_univ j)
    have hwj : |w j| < wmax := by
      have hle : |w j| ≤ ∑ i : Fin m', |w i| :=
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (w i)) (Finset.mem_univ j)
      linarith
    have hmul : ε * |w j| < cmin / 2 := by
      calc ε * |w j| < ε * wmax := mul_lt_mul_of_pos_left hwj hε_pos
        _ = cmin / 2 := by dsimp [ε]; field_simp [hwmax_pos.ne']
    have hge : -(ε * |w j|) ≤ ε * w j := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le (w j)) hε_pos.le
    linarith
  · simp only [add_smul, Finset.sum_add_distrib, hc₀_sum, zero_add, mul_smul, ← Finset.smul_sum,
      hw_sum, smul_zero]

private lemma gramModeVal_candBasis_eq_of_eigenvector {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) {w : Fin d → ℤ}
    (hw : latticeFreq (candBasis k d) w =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
        (LatticeFlatTorus (candBasis_det_ne_zero hk hd1 hd8)) k) :
    gramModeVal (candGram k d) w = volumeNormEigenvalue k (candBasis k d) := by
  rw [← dualGram_candBasis hk hd1 hd8, gramModeVal_dualGram (candBasis_det_ne_zero hk hd1 hd8),
    hw, volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k (candBasis_det_ne_zero hk hd1 hd8),
    mul_comm]

/-- Non-uniqueness of strictly positive stationarity coefficient vectors in dimensions
$4 \le d \le 8$ for $k \in \{1, 2\}$. -/
theorem candGram_stationarity_nonunique_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hd4 : 4 ≤ d) (hd8 : d ≤ 8) :
    ∃ c₁ c₂ : Fin (candHalfMultK12 d) → ℝ,
      c₁ ≠ c₂ ∧
      c₁ ⟨0, candHalfMultK12_pos (by omega) hd8⟩ = c₂ ⟨0, candHalfMultK12_pos (by omega) hd8⟩ ∧
      (∀ j, 0 < c₁ j) ∧ (∀ j, 0 < c₂ j) ∧
      (∑ j, c₁ j • perturbationMatrix (candGram k d) (volumeNormEigenvalue k (candBasis k d))
        (lattVecsK12Dim d (by omega) hd8 j) = 0) ∧
      (∑ j, c₂ j • perturbationMatrix (candGram k d) (volumeNormEigenvalue k (candBasis k d))
        (lattVecsK12Dim d (by omega) hd8 j) = 0) := by
  have hgt : d * (d + 1) / 2 < candHalfMultK12 d := by
    rcases (by omega : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  have hval : ∀ j : Fin (candHalfMultK12 d),
      gramModeVal (candGram k d) (lattVecsK12Dim d (by omega) hd8 j) =
        volumeNormEigenvalue k (candBasis k d) := fun j ↦
    gramModeVal_candBasis_eq_of_eigenvector hk1 (by omega) hd8
      ((eigenvectors_candBasis_k12 hk1 hk2 (by omega) hd8 _).mpr ⟨j, Or.inl rfl⟩)
  exact exists_distinct_pos_stationarity_of_gt hd4 hd8 (candGram_posDef hk1 (by omega) hd8) hval
    hgt (candStatCoeffK12 d (by omega) hd8) (candStatCoeffK12_pos (by omega) hd8)
    (candGram_sum_perturbationMatrix_eq_zero_k12 hk1 hk2 (by omega) hd8)

/-- Non-uniqueness of strictly positive stationarity coefficient vectors in dimensions
$4 \le d \le 8$ for $k \ge 3$. -/
theorem candGram_stationarity_nonunique_k3 {k d : ℕ} (hk : 3 ≤ k)
    (hd4 : 4 ≤ d) (hd8 : d ≤ 8) :
    ∃ c₁ c₂ : Fin (candHalfMultK3 d) → ℝ,
      c₁ ≠ c₂ ∧
      c₁ ⟨0, candHalfMultK3_pos (by omega) hd8⟩ = c₂ ⟨0, candHalfMultK3_pos (by omega) hd8⟩ ∧
      (∀ j, 0 < c₁ j) ∧ (∀ j, 0 < c₂ j) ∧
      (∑ j, c₁ j • perturbationMatrix (candGram k d) (volumeNormEigenvalue k (candBasis k d))
        (lattVecsK3Dim k d (by omega) hd8 j) = 0) ∧
      (∑ j, c₂ j • perturbationMatrix (candGram k d) (volumeNormEigenvalue k (candBasis k d))
        (lattVecsK3Dim k d (by omega) hd8 j) = 0) := by
  have hgt : d * (d + 1) / 2 < candHalfMultK3 d := by
    rcases (by omega : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  have hval : ∀ j : Fin (candHalfMultK3 d),
      gramModeVal (candGram k d) (lattVecsK3Dim k d (by omega) hd8 j) =
        volumeNormEigenvalue k (candBasis k d) := fun j ↦
    gramModeVal_candBasis_eq_of_eigenvector (by omega) (by omega) hd8
      ((eigenvectors_candBasis_k3 hk (by omega) hd8 _).mpr ⟨j, Or.inl rfl⟩)
  exact exists_distinct_pos_stationarity_of_gt hd4 hd8 (candGram_posDef (by omega) (by omega) hd8)
    hval hgt (candStatCoeffK3 k d (by omega) hd8) (candStatCoeffK3_pos hk (by omega) hd8)
    (candGram_sum_perturbationMatrix_eq_zero_k3 hk (by omega) hd8)

/-- Unified non-uniqueness of strictly positive stationarity coefficient vectors for all $k \ge 1$
and $4 \le d \le 8$: relative to an exact antipode-free half-enumeration of the $k$-th eigenspace
lattice vectors, there exist two distinct strictly positive coefficient vectors with equal first
coordinate solving the stationarity linear system. -/
theorem candGram_stationarity_nonunique {k d : ℕ} (hk : 1 ≤ k) (hd4 : 4 ≤ d) (hd8 : d ≤ 8) :
    ∃ (m' : ℕ) (vs : Fin m' → (Fin d → ℤ)) (hm' : 0 < m'),
      (∀ w : Fin d → ℤ, latticeFreq (candBasis k d) w =
          TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
            (LatticeFlatTorus (candBasis_det_ne_zero hk (by omega) hd8)) k ↔
        ∃ j : Fin m', w = vs j ∨ w = -vs j) ∧
      Function.Injective vs ∧ (∀ i j, vs i ≠ -vs j) ∧
      ∃ c₁ c₂ : Fin m' → ℝ, c₁ ≠ c₂ ∧ c₁ ⟨0, hm'⟩ = c₂ ⟨0, hm'⟩ ∧
        (∀ j, 0 < c₁ j) ∧ (∀ j, 0 < c₂ j) ∧
        (∑ j, c₁ j • perturbationMatrix (candGram k d)
          (volumeNormEigenvalue k (candBasis k d)) (vs j) = 0) ∧
        (∑ j, c₂ j • perturbationMatrix (candGram k d)
          (volumeNormEigenvalue k (candBasis k d)) (vs j) = 0) := by
  by_cases hk2 : k ≤ 2
  · exact ⟨candHalfMultK12 d, lattVecsK12Dim d (by omega) hd8,
      candHalfMultK12_pos (by omega) hd8,
      fun w ↦ eigenvectors_candBasis_k12 hk hk2 (by omega) hd8 w,
      lattVecsK12Dim_injective (by omega) hd8,
      lattVecsK12Dim_ne_neg (by omega) hd8,
      candGram_stationarity_nonunique_k12 hk hk2 hd4 hd8⟩
  · exact ⟨candHalfMultK3 d, lattVecsK3Dim k d (by omega) hd8,
      candHalfMultK3_pos (by omega) hd8,
      fun w ↦ eigenvectors_candBasis_k3 (by omega) (by omega) hd8 w,
      lattVecsK3Dim_injective hk (by omega) hd8,
      lattVecsK3Dim_ne_neg hk (by omega) hd8,
      candGram_stationarity_nonunique_k3 (by omega) hd4 hd8⟩

end StationarityAndNonUniqueness

section MinL2UniquenessAndNonVacuity

/-- Uniqueness of the minimum-$\ell^2$ solution to the normalized nonnegative stationarity
quadratic program: any two minimizers of $\sum_j c_j^2$ subject to $c \ge 0$,
$\sum_j c_j M_j = 0$, and $c_{j_0} = 1$ coincide. -/
theorem unique_min_l2_stationarity {d m' : ℕ} (M : Fin m' → Matrix (Fin d) (Fin d) ℝ)
    (j₀ : Fin m') {c₁ c₂ : Fin m' → ℝ}
    (hc₁_nn : ∀ j, 0 ≤ c₁ j) (hc₁_sum : ∑ j, c₁ j • M j = 0) (hc₁_one : c₁ j₀ = 1)
    (hc₂_nn : ∀ j, 0 ≤ c₂ j) (hc₂_sum : ∑ j, c₂ j • M j = 0) (hc₂_one : c₂ j₀ = 1)
    (hmin₁ : ∀ c : Fin m' → ℝ, (∀ j, 0 ≤ c j) → ∑ j, c j • M j = 0 → c j₀ = 1 →
      ∑ j, (c₁ j) ^ 2 ≤ ∑ j, (c j) ^ 2)
    (hmin₂ : ∀ c : Fin m' → ℝ, (∀ j, 0 ≤ c j) → ∑ j, c j • M j = 0 → c j₀ = 1 →
      ∑ j, (c₂ j) ^ 2 ≤ ∑ j, (c j) ^ 2) :
    c₁ = c₂ := by
  let cm : Fin m' → ℝ := fun j ↦ (c₁ j + c₂ j) / 2
  have hcm_nn : ∀ j, 0 ≤ cm j := fun j ↦ by dsimp [cm]; linarith [hc₁_nn j, hc₂_nn j]
  have hcm_one : cm j₀ = 1 := by dsimp [cm]; linarith [hc₁_one, hc₂_one]
  have hcm_sum : ∑ j, cm j • M j = 0 := by
    have h : ∑ j, cm j • M j = (1 / 2 : ℝ) • (∑ j, c₁ j • M j + ∑ j, c₂ j • M j) := by
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, smul_smul]; congr 1; dsimp [cm]; ring
    rw [h, hc₁_sum, hc₂_sum, add_zero, smul_zero]
  have hle₁ : ∑ j, (c₁ j) ^ 2 ≤ ∑ j, (cm j) ^ 2 := hmin₁ cm hcm_nn hcm_sum hcm_one
  have hle₂ : ∑ j, (c₂ j) ^ 2 ≤ ∑ j, (cm j) ^ 2 := hmin₂ cm hcm_nn hcm_sum hcm_one
  have hpara : ∑ j : Fin m', ((c₁ j - c₂ j) / 2) ^ 2 =
      (∑ j, (c₁ j) ^ 2 + ∑ j, (c₂ j) ^ 2) / 2 - ∑ j, (cm j) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [cm]; ring
  have hsum_le : ∑ j : Fin m', ((c₁ j - c₂ j) / 2) ^ 2 ≤ 0 := by linarith
  have hsum_nn : 0 ≤ ∑ j : Fin m', ((c₁ j - c₂ j) / 2) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hsum_eq : ∑ j : Fin m', ((c₁ j - c₂ j) / 2) ^ 2 = 0 := le_antisymm hsum_le hsum_nn
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum_eq
  ext j
  have hj : ((c₁ j - c₂ j) / 2) ^ 2 = 0 := hall_zero j (Finset.mem_univ j)
  have hj' : (c₁ j - c₂ j) / 2 = 0 := sq_eq_zero_iff.mp hj
  linarith

/-- Intended-domain joint non-vacuity witness on the three-dimensional candidate torus
$T^\circ_{3,3}$: invertibility, positive definiteness, exact volume-normalized eigenvalue,
multiplicity $12$, spanning of symmetric $3 \times 3$ matrices by outer products, and first-order
stationarity. -/
theorem nonvacuity_candTorus_3_3 :
    (candBasis 3 3).det ≠ 0 ∧
    (candGram 3 3).PosDef ∧
    volumeNormEigenvalue 3 (candBasis 3 3) =
      candScaleConst 3 * Real.pi ^ 2 *
        ((kappa 3 : ℝ) ^ 4 / ((kappa 3 : ℝ) ^ 2 - candShiftConst 3)) ^ (1 / (3 : ℝ)) ∧
    {n : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel 3)
        (LatticeFlatTorus (candBasis_det_ne_zero (by decide : 1 ≤ 3)
          (by decide : 1 ≤ 3) (by decide : 3 ≤ 8))) n =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel 3)
        (LatticeFlatTorus (candBasis_det_ne_zero (by decide : 1 ≤ 3)
          (by decide : 1 ≤ 3) (by decide : 3 ≤ 8))) 3}.ncard = 12 ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm →
      A ∈ Submodule.span ℝ (Set.range fun j : Fin (candHalfMultK3 3) ↦
        Matrix.vecMulVec (fun i ↦ (lattVecsK3Dim 3 3 (by decide) (by decide) j i : ℝ))
          (fun i ↦ (lattVecsK3Dim 3 3 (by decide) (by decide) j i : ℝ)))) ∧
    IsStationaryPoint (candGram 3 3) (volumeNormEigenvalue 3 (candBasis 3 3))
      (lattVecsK3Dim 3 3 (by decide) (by decide)) :=
  ⟨candBasis_det_ne_zero (by decide) (by decide) (by decide),
    candGram_posDef (by decide) (by decide) (by decide),
    volumeNormEigenvalue_candBasis (by decide) (by decide) (by decide),
    by simpa [candHalfMultK3_def] using
      multiplicity_candBasis_k3 (k := 3) (d := 3) (by decide) (by decide) (by decide),
    fun _ hA ↦ outerProducts_span_symm_k3 (by decide) (by decide) (by decide) hA,
    candGram_isStationaryPoint_k3 (by decide) (by decide) (by decide)⟩

/-- Intended-domain joint non-vacuity witness on the eight-dimensional $E_8$ candidate torus
$T^\circ_{1,8}$: invertibility, positive definiteness, exact volume-normalized eigenvalue
$8 \pi^2$, multiplicity $240$, spanning of symmetric $8 \times 8$ matrices by outer products, and
first-order stationarity. -/
theorem nonvacuity_candTorus_1_8 :
    (candBasis 1 8).det ≠ 0 ∧
    (candGram 1 8).PosDef ∧
    volumeNormEigenvalue 1 (candBasis 1 8) = 8 * Real.pi ^ 2 ∧
    {n : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel 8)
        (LatticeFlatTorus (candBasis_det_ne_zero (by decide : 1 ≤ 1)
          (by decide : 1 ≤ 8) (by decide : 8 ≤ 8))) n =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel 8)
        (LatticeFlatTorus (candBasis_det_ne_zero (by decide : 1 ≤ 1)
          (by decide : 1 ≤ 8) (by decide : 8 ≤ 8))) 1}.ncard = 240 ∧
    (∀ A : Matrix (Fin 8) (Fin 8) ℝ, A.IsSymm →
      A ∈ Submodule.span ℝ (Set.range fun j : Fin (candHalfMultK12 8) ↦
        Matrix.vecMulVec (fun i ↦ (lattVecsK12Dim 8 (by decide) (by decide) j i : ℝ))
          (fun i ↦ (lattVecsK12Dim 8 (by decide) (by decide) j i : ℝ)))) ∧
    IsStationaryPoint (candGram 1 8) (volumeNormEigenvalue 1 (candBasis 1 8))
      (lattVecsK12Dim 8 (by decide) (by decide)) :=
  ⟨candBasis_det_ne_zero (by decide) (by decide) (by decide),
    candGram_posDef (by decide) (by decide) (by decide),
    by rw [volumeNormEigenvalue_candBasis_eq_det (by decide) (by decide) (by decide),
      Nat.cast_ofNat, candLamFormula_k1_d8],
    by simpa [candHalfMultK12_def] using
      multiplicity_candBasis_k12 (k := 1) (d := 8) (by decide) (by decide) (by decide) (by decide),
    fun _ hA ↦ outerProducts_span_symm_k12 (by decide) (by decide) hA,
    candGram_isStationaryPoint_k12 (by decide) (by decide) (by decide) (by decide)⟩

/-- Unconditional non-degenerate ($d = 2$, $k = 1$, $A_2$ hexagonal torus $T^\circ_{1,2}$)
joint-hypothesis witness for `IsStrictLocalMax` and all standing hypotheses of
`span_outerProducts_of_isStrictLocalMax` (`t:linInd`) and `IsStrictLocalMax.isStationaryPoint`. -/
theorem nonvacuity_isStrictLocalMax_1_2 :
    (candGram 1 2).PosDef ∧
    0 < volumeNormEigenvalue 1 (candBasis 1 2) ∧
    (∀ j : Fin (candHalfMultK12 2),
      gramModeVal (candGram 1 2) (lattVecsK12Dim 2 (by decide) (by decide) j) =
        volumeNormEigenvalue 1 (candBasis 1 2)) ∧
    IsStrictLocalMax (candGram 1 2) (volumeNormEigenvalue 1 (candBasis 1 2))
      (lattVecsK12Dim 2 (by decide) (by decide)) := by
  let G₀ := candGram 1 2
  let Λ := volumeNormEigenvalue 1 (candBasis 1 2)
  let vs := lattVecsK12Dim 2 (by decide) (by decide)
  have hG₀_pos : G₀.PosDef := candGram_posDef (by decide) (by decide) (by decide)
  have hΛ_pos : 0 < Λ := volumeNormEigenvalue_pos (by decide) (by decide)
    (candBasis_det_ne_zero (by decide) (by decide) (by decide))
  have hG₀_eq : candGram 1 2 = Matrix.of ![![8, -4], ![-4, 8]] := by
    ext r c
    rw [candGram_apply (by decide : 2 ≤ 8), calG_apply, calGInt_apply]
    fin_cases r <;> fin_cases c <;> norm_num [kappa_one]
  have hv0Z : vs ⟨0, by decide⟩ = ![0, 1] := by decide
  have hv1Z : vs ⟨1, by decide⟩ = ![1, 0] := by decide
  have hv2Z : vs ⟨2, by decide⟩ = ![1, 1] := by decide
  have hv0 : (fun i : Fin 2 ↦ (vs ⟨0, by decide⟩ i : ℝ)) = ![0, 1] := by
    ext i; rw [hv0Z]; fin_cases i <;> norm_num
  have hv1 : (fun i : Fin 2 ↦ (vs ⟨1, by decide⟩ i : ℝ)) = ![1, 0] := by
    ext i; rw [hv1Z]; fin_cases i <;> norm_num
  have hv2 : (fun i : Fin 2 ↦ (vs ⟨2, by decide⟩ i : ℝ)) = ![1, 1] := by
    ext i; rw [hv2Z]; fin_cases i <;> norm_num
  have hval : ∀ j : Fin (candHalfMultK12 2), gramModeVal G₀ (vs j) = Λ := fun j ↦ by
    dsimp only [G₀, Λ]
    rw [gramModeVal_def, volumeNormEigenvalue_candBasis_eq_det (by decide) (by decide) (by decide)]
    have hq : ((fun i : Fin 2 ↦ (vs j i : ℝ)) ⬝ᵥ (candGram 1 2 *ᵥ fun i ↦ (vs j i : ℝ))) = 8 := by
      rcases j with ⟨n, hn⟩
      have hn3 : n = 0 ∨ n = 1 ∨ n = 2 := by change n < 3 at hn; omega
      rcases hn3 with rfl | rfl | rfl
      · rw [hv0, hG₀_eq]; norm_num [dotProduct, mulVec, Fin.sum_univ_two]
      · rw [hv1, hG₀_eq]; norm_num [dotProduct, mulVec, Fin.sum_univ_two]
      · rw [hv2, hG₀_eq]; norm_num [dotProduct, mulVec, Fin.sum_univ_two]
    rw [hq, kappa_one]; norm_num; ring
  refine ⟨hG₀_pos, hΛ_pos, hval, ?_⟩
  rw [isStrictLocalMax_iff]
  intro δG hδG_sym hδG_ne hδG_orth
  by_contra hnone
  push Not at hnone
  have hsumM : ∑ j : Fin (candHalfMultK12 2), perturbationMatrix G₀ Λ (vs j) = 0 := by
    simpa [candStatCoeffK12_apply] using
      candGram_sum_perturbationMatrix_eq_zero_k12 (k := 1) (d := 2)
        (by decide) (by decide) (by decide) (by decide)
  have hsum_zero : ∑ j : Fin (candHalfMultK12 2),
      frobInner (perturbationMatrix G₀ Λ (vs j)) δG = 0 := by
    rw [← frobInner_sum_left, hsumM, frobInner_zero_left]
  have hall_zero : ∀ j : Fin (candHalfMultK12 2),
      frobInner (perturbationMatrix G₀ Λ (vs j)) δG = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnone i)).mp hsum_zero j (Finset.mem_univ j)
  have hα_pos : 0 < 4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / 2) := by
    have hdet_pos : 0 < G₀.det := hG₀_pos.det_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hquad_eq : ∀ j : Fin (candHalfMultK12 2),
      ((fun i ↦ (vs j i : ℝ)) ⬝ᵥ (δG *ᵥ fun i ↦ (vs j i : ℝ))) =
        (Λ / 2 * frobInner G₀⁻¹ δG) / (4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / 2)) := fun j ↦ by
    have hj := hall_zero j
    rw [perturbationMatrix_def, frobInner_add_left, frobInner_smul_left, frobInner_smul_left,
      frobInner_vecMulVec_eq] at hj
    have hmul : (4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / 2)) *
        ((fun i ↦ (vs j i : ℝ)) ⬝ᵥ (δG *ᵥ fun i ↦ (vs j i : ℝ))) =
        Λ / 2 * frobInner G₀⁻¹ δG := by
      push_cast at hj; linarith
    exact (eq_div_iff hα_pos.ne').mpr (by linarith)
  have h01 := (hquad_eq ⟨0, by decide⟩).trans (hquad_eq ⟨1, by decide⟩).symm
  have h02 := (hquad_eq ⟨0, by decide⟩).trans (hquad_eq ⟨2, by decide⟩).symm
  rw [hv0, hv1] at h01
  rw [hv0, hv2] at h02
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at h01 h02
  have hsym : δG 1 0 = δG 0 1 := by
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun hδG_sym 0) 1
  simp only [hG₀_eq, frobInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hδG_orth
  have hzero : δG = 0 := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp <;> linarith
  exact hδG_ne hzero

end MinL2UniquenessAndNonVacuity

end Papers.arxiv_2202_08351
