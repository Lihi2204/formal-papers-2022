module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00582.CombinatorialMGF
public import Papers.arxiv_2201_00582.TwoStateLargeDeviations

/-!
# Counterexample Witnesses for Compiled Statement Discrepancies

This module constructs explicit finite-state counterexamples on genuine Markov-chain trajectories
and probability matrices demonstrating typographical and edge-case discrepancies in
`arXiv:2201.00582v2` (`Main_Combinatorial.tex`) alongside their repaired identities.

## Main declarations

* `Papers.arxiv_2201_00582.errata_iid_tilting_sign_discrepancy`: counterexample on a 2-state
  symmetric chain showing that the printed `-` sign in `eq:FinProofMarkov5`
  (`Main_Combinatorial.tex:194,196`) inverts the i.i.d. rate functional sign (`-H[ν]` vs `+H[ν]`).
* `Papers.arxiv_2201_00582.errata_kirchhoff_path_sign_discrepancy`: counterexample on a 2-state
  single-step path `0 → 1` showing that the printed `+1` offsets in
  `Main_Combinatorial.tex:260` fail whereas the prose conservation laws at line 257 hold.
* `Papers.arxiv_2201_00582.errata_theta_missing_factorial_discrepancy`: counterexamples showing
  that the omitted factorial in `Main_Combinatorial.tex:299,303,310`
  (`∏_{i ≠ 1} (k_i^{in} - 1)! · k_1^{in}` vs `∏_{i ≠ 1} (k_i^{in} - 1)! · k_1^{in}!`), the
  claimed equality `Ω(M̃_T) = det(L₁) = Ω₁(M_T)` at lines 303 and 306, and the unguarded
  `∑ k, t_{k1}` / `(0 - 1)!` in `eq:ThetaFin` and `eq:permutationperformed`
  (`Main_Combinatorial.tex:322,327`) disagree with exact walk enumeration and in-arborescence
  counts.
* `Papers.arxiv_2201_00582.errata_saddle_marginal_index_discrepancy`: counterexample on an
  asymmetric 2-state stochastic matrix showing that `eq:saddle` (`Main_Combinatorial.tex:388`)
  prints `∑_k ν*_{jk}` instead of `∑_k ν*_{ik}`.
* `Papers.arxiv_2201_00582.errata_eigenvalue_sign_discrepancy`: counterexample showing that the
  prose at `Main_Combinatorial.tex:402` prints `e^ε` instead of the true dominant eigenvalue
  `e^{-ε} = Matrix.perronRoot (tiltedMatrix P s)`.
* `Papers.arxiv_2201_00582.errata_twoState_spectral_scale_discrepancy`: counterexample at
  `n = 0`, `p = q = 1/4`, `s = 0` showing that `eq:2stateMomentSpectral`
  (`Main_Combinatorial.tex:485–486`) omits the `+` separator between the two bracketed blocks and
  the factor `√((p - q)² + 4 p q e^s)` multiplying `(2 - p - q + √(...))^n`.
* `Papers.arxiv_2201_00582.errata_twoState_action_entropy_weight_discrepancy`: counterexample
  at uniform pair distribution `ν_{ij} = 1/4` showing that `eq:action2states`
  (`Main_Combinatorial.tex:606`) omits the linear weights `ν_{11}`, `2 ν_{12}`, `ν_{22}` as well
  as the `-2 ν_{12} log ν_{12}` term.
* `Papers.arxiv_2201_00582.errata_twoState_max_neg_discrepancy`: counterexample at `p = 1/10`,
  `q = 9/10` showing that the prose claim at `Main_Combinatorial.tex:623` (maximizer of `ν*_{22}`
  occurs at `s < 0` whenever `p < q`) requires the sharp condition `(q - p) * (1 - p) < 2 * p^2`
  proved in `twoStateMinimizer22_exists_max_neg_iff` (satisfied in Fig. 4 at `p = 1/2, q = 9/10`).

## Source correspondence

* `arXiv:2201.00582v2` (`Main_Combinatorial.tex`): `eq:FinProofMarkov5` (lines 194, 196),
  `eq:ThetaFin` (line 322), `eq:permutationperformed` (line 327), `eq:saddle` (line 388),
  `eq:2stateMomentSpectral` (lines 485–486), `eq:action2states` (line 606), and displays/prose at
  lines 260, 299, 303, 306, 310, 402, and 623.
-/

namespace Papers.arxiv_2201_00582

open Finset Matrix ProbabilityTheory Real

public section

/-- Counterexample for exponential-tilting Radon–Nikodym sign: for the uniform 2-state chain
`P_{ij} = 1/2`, i.i.d. reference `ζ_j = 1/2`, and balanced pair measure
`ν = !![3/8, 1/8; 1/8, 3/8]`, subtracting `ln(ν_{ij}/(μ_i ζ_j))` gives `-H[ν] < 0 < H[ν]`,
whereas adding `+ln(ν_{ij}/(μ_i ζ_j))` equals `H[ν]`. -/
theorem errata_iid_tilting_sign_discrepancy :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let ζ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ν : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 8 : ℝ), 1 / 8; 1 / 8, 3 / 8]
    let printedRHS : ℝ := ∑ i : Fin 2, ∑ j : Fin 2,
      ν i j * (Real.log (ζ j / P i j) - Real.log (ν i j / ((∑ k : Fin 2, ν i k) * ζ j)))
    let repairedRHS : ℝ := ∑ i : Fin 2, ∑ j : Fin 2,
      ν i j * (Real.log (ζ j / P i j) + Real.log (ν i j / ((∑ k : Fin 2, ν i k) * ζ j)))
    IsStochasticMatrix P ∧
    (∑ j : Fin 2, ζ j = 1) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, ν i j = 1) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, ν i j = ∑ j : Fin 2, ν j i) ∧
    0 < rateFunctional P ν ∧
    repairedRHS = rateFunctional P ν ∧
    printedRHS = -rateFunctional P ν ∧
    printedRHS ≠ rateFunctional P ν := by
  intro P ζ ν printedRHS repairedRHS
  have hP_pos : ∀ i j : Fin 2, 0 < P i j := fun _ _ ↦ by simp [P]
  have hζ_pos : ∀ j : Fin 2, 0 < ζ j := fun _ ↦ by simp [ζ]
  have hν_pos : ∀ i j : Fin 2, 0 < ν i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ν]
  have hrep : repairedRHS = rateFunctional P ν := by
    have h := rateFunctional_eq_tilted_add_iid P ζ ν hν_pos hP_pos hζ_pos
    rw [iidRateFunctional_def] at h
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrate_val : rateFunctional P ν = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    rw [rateFunctional_def]
    simp only [Fin.sum_univ_two, P, ν, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hrow : (3 / 8 : ℝ) + 1 / 8 = 1 / 2 := by norm_num
    have hrow' : (1 / 8 : ℝ) + 3 / 8 = 1 / 2 := by norm_num
    rw [hrow, hrow']
    have h1 : (3 / 8 : ℝ) / (1 / 2 * (1 / 2)) = 3 / 2 := by norm_num
    have h2 : (1 / 8 : ℝ) / (1 / 2 * (1 / 2)) = 1 / 2 := by norm_num
    rw [h1, h2, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hrate_pos : 0 < rateFunctional P ν := by
    rw [hrate_val]
    have hlog : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hprint : printedRHS = -rateFunctional P ν := by
    dsimp only [printedRHS]
    have hζP : ∀ i j : Fin 2, Real.log (ζ j / P i j) = 0 := fun i j ↦ by
      simp [ζ, P]
    have hrow_eq : ∀ i j : Fin 2, ((∑ k : Fin 2, ν i k) * ζ j) = (∑ k : Fin 2, ν i k) * P i j :=
      fun _ _ ↦ rfl
    rw [rateFunctional_def]
    simp only [hζP, zero_sub, mul_neg, Finset.sum_neg_distrib, hrow_eq]
  refine ⟨?_, ?_, ?_, ?_, hrate_pos, hrep, hprint, ?_⟩
  · refine ⟨fun _ _ ↦ by simp [P], fun i ↦ ?_⟩
    fin_cases i <;> simp [P]
  · simp [ζ]
  · simp [ν, Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> simp [ν, Fin.sum_univ_two]
  · rw [hprint]; linarith

/-- Counterexample for path endpoint Kirchhoff conservation: on the 2-state single-step trajectory
`X = (0, 1)` starting at `0` and ending at `1 ≠ 0`, `T = jumpCount X` satisfies
`∑_j T_{0j} = 1 + ∑_j T_{j0}` and `1 + ∑_j T_{1j} = ∑_j T_{j1}`, whereas the swapped offsets
`∑_j T_{0j} + 1 = ∑_j T_{j0}` and `∑_j T_{1j} = ∑_j T_{j1} + 1` fail. -/
theorem errata_kirchhoff_path_sign_discrepancy :
    let X : Fin 2 → Fin 2 := ![0, 1]
    let T := jumpCount X
    (∑ j : Fin 2, T 0 j = 1 + ∑ j : Fin 2, T j 0) ∧
    (1 + ∑ j : Fin 2, T 1 j = ∑ j : Fin 2, T j 1) ∧
    ¬ (∑ j : Fin 2, T 0 j + 1 = ∑ j : Fin 2, T j 0) ∧
    ¬ (∑ j : Fin 2, T 1 j = ∑ j : Fin 2, T j 1 + 1) := by
  intro X T
  have h00 : T 0 0 = 0 := by decide
  have h01 : T 0 1 = 1 := by decide
  have h10 : T 1 0 = 0 := by decide
  have h11 : T 1 1 = 0 := by decide
  simp [Fin.sum_univ_two, h00, h01, h10, h11]

private theorem det_submatrix_inLaplacian_fin2 (M : Matrix (Fin 2) (Fin 2) ℕ) :
    (((countMultigraph M).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det = (M 0 1 : ℤ) := by
  let heqv : {v : Fin 2 // v ≠ 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨1, one_ne_zero⟩
      left_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> [exact absurd rfl hv; rfl]
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_submatrix_equiv_self heqv.symm, Matrix.det_unique]
  simp only [Matrix.submatrix_apply]
  dsimp [heqv]
  rw [countMultigraph_inLaplacianMatrix_apply]
  simp only [↓reduceIte, Fin.sum_univ_two]
  ring

private theorem errata_theta_cycle_aux (T : Matrix (Fin 2) (Fin 2) ℕ)
    (h00 : T 0 0 = 2) (h01 : T 0 1 = 1) (h10 : T 1 0 = 1) (h11 : T 1 1 = 0) :
    let printed : ℕ :=
      (((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)
        (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det.natAbs *
        (∏ i ∈ Finset.univ.erase (0 : Fin 2), Nat.factorial (∑ j : Fin 2, T j i - 1)) *
        (∑ j : Fin 2, T j 0)
    (∑ i : Fin 2, ∑ j : Fin 2, T i j = 4) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, T i j = ∑ j : Fin 2, T j i) ∧
    cycleWalkCount 0 4 T = 3 ∧
    cycleWalkCount 0 4 T * (∏ i : Fin 2, ∏ j : Fin 2, Nat.factorial (T i j)) = 6 ∧
    printed = 3 ∧
    printed ≠ cycleWalkCount 0 4 T * (∏ i : Fin 2, ∏ j : Fin 2, Nat.factorial (T i j)) := by
  intro printed
  have hsumT : ∑ i : Fin 2, ∑ j : Fin 2, T i j = 4 := by
    simp [Fin.sum_univ_two, h00, h01, h10, h11]
  have hbalT : ∀ i : Fin 2, ∑ j : Fin 2, T i j = ∑ j : Fin 2, T j i := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_two, h00, h01, h10, h11]
  have hposT : ∀ u : Fin 2, 0 < ∑ j : Fin 2, T u j := by
    intro u; fin_cases u <;> simp [Fin.sum_univ_two, h00, h01, h10, h11]
  have hmulT := cycleWalkCount_mul_prod_factorial_eq_det (0 : Fin 2) 4 T hsumT hbalT hposT
  rw [det_submatrix_inLaplacian_fin2 T] at hmulT
  norm_cast at hmulT
  have h_erase : Finset.univ.erase (0 : Fin 2) = {1} := by
    ext i; fin_cases i <;> simp
  have hprod_in :
      (∏ i ∈ Finset.univ.erase (0 : Fin 2), Nat.factorial (∑ j : Fin 2, T j i - 1)) = 1 := by
    rw [h_erase, Finset.prod_singleton]
    simp [Fin.sum_univ_two, h01, h11]
  have hprod_f : (∏ i : Fin 2, ∏ j : Fin 2, Nat.factorial (T i j)) = 2 := by
    simp [Fin.prod_univ_two, h00, h01, h10, h11, Nat.factorial_succ]
  have hin0 : ∑ j : Fin 2, T j 0 = 3 := by
    simp [Fin.sum_univ_two, h00, h10]
  rw [h01, hprod_in, hprod_f, hin0, show Nat.factorial 3 = 6 by simp [Nat.factorial_succ]] at hmulT
  have hcyc : cycleWalkCount 0 4 T = 3 := by omega
  have hdet_nat : (((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det.natAbs = 1 := by
    rw [det_submatrix_inLaplacian_fin2 T, h01]; rfl
  have hprint : printed = 3 := by
    dsimp only [printed]
    rw [hdet_nat, hprod_in, hin0, one_mul, one_mul]
  refine ⟨hsumT, hbalT, hcyc, by rw [hcyc, hprod_f], hprint, ?_⟩
  rw [hprint, hcyc, hprod_f]; norm_num

private theorem errata_theta_path_aux (T' : Matrix (Fin 2) (Fin 2) ℕ)
    (h00 : T' 0 0 = 0) (h01 : T' 0 1 = 1) (h10 : T' 1 0 = 0) (h11 : T' 1 1 = 0) :
    (∑ j : Fin 2, T' 0 j = 1 + ∑ j : Fin 2, T' j 0) ∧
    (1 + ∑ j : Fin 2, T' 1 j = ∑ j : Fin 2, T' j 1) ∧
    (pathWalkCount 0 1 1 T' : ℝ) = combTheta 0 T' ∧
    combTheta 0 T' = 1 ∧
    (∑ k : Fin 2, T' k 0) = 0 ∧
    (((countMultigraph T').inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det.natAbs = 1 ∧
    (closingMultigraph T' 1 0).IsInArborescence 0 {none} ∧
    ¬ ∃ S, (countMultigraph T').IsInArborescence 0 S := by
  have hsumT' : ∑ i : Fin 2, ∑ j : Fin 2, T' i j = 1 := by
    simp [Fin.sum_univ_two, h00, h01, h10, h11]
  have hbv0' : ∑ j : Fin 2, T' 0 j = 1 + ∑ j : Fin 2, T' j 0 := by
    simp [Fin.sum_univ_two, h00, h01, h10]
  have hbF' : 1 + ∑ j : Fin 2, T' 1 j = ∑ j : Fin 2, T' j 1 := by
    simp [Fin.sum_univ_two, h01, h10, h11]
  have hbi' : ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → ∑ j : Fin 2, T' i j = ∑ j : Fin 2, T' j i := by
    intro i hi0 hi1; fin_cases i <;> [exact absurd rfl hi0; exact absurd rfl hi1]
  have hpath_eq := pathWalkCount_eq_combTheta (0 : Fin 2) 1 1 T' hsumT' one_ne_zero hbv0' hbF' hbi'
  have hincT' : ∀ u : Fin 2, 0 < ∑ j : Fin 2, T' u j + ∑ j : Fin 2, T' j u := by
    intro u; fin_cases u <;> simp [Fin.sum_univ_two, h01]
  have hmulT' := pathWalkCount_mul_prod_factorial_eq_det (0 : Fin 2) 1 1 T'
    hsumT' one_ne_zero hbv0' hbF' hbi' hincT'
  have hdet1 : (((countMultigraph T').inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det.natAbs = 1 := by
    rw [det_submatrix_inLaplacian_fin2 T', h01]; rfl
  rw [det_submatrix_inLaplacian_fin2 T'] at hmulT'
  norm_cast at hmulT'
  have h_erase : Finset.univ.erase (0 : Fin 2) = {1} := by
    ext i; fin_cases i <;> simp
  have hin0' : ∑ j : Fin 2, T' j 0 = 0 := by simp [Fin.sum_univ_two, h00, h10]
  have hprod_in' :
      (∏ i ∈ Finset.univ.erase (0 : Fin 2), Nat.factorial (∑ j : Fin 2, T' j i - 1)) = 1 := by
    rw [h_erase, Finset.prod_singleton]
    simp [Fin.sum_univ_two, h01, h11]
  have hprod_f' : (∏ i : Fin 2, ∏ j : Fin 2, Nat.factorial (T' i j)) = 1 := by
    simp [Fin.prod_univ_two, h00, h01, h10, h11]
  rw [h01, hin0', hprod_in', hprod_f', Nat.factorial_zero] at hmulT'
  have hp1 : pathWalkCount 0 1 1 T' = 1 := by omega
  have hcomb1 : combTheta 0 T' = 1 := by rw [← hpath_eq, hp1]; norm_num
  have harb : (closingMultigraph T' 1 0).IsInArborescence 0 {none} := by
    rw [DirectedMultigraph.isInArborescence_iff_card_and_reaches]
    refine ⟨by simp, fun v ↦ ?_⟩
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨none, Finset.mem_singleton_self none, rfl, rfl⟩
  have hnoarb : ¬ ∃ S, (countMultigraph T').IsInArborescence 0 S := by
    rintro ⟨S, hS⟩
    rw [DirectedMultigraph.isInArborescence_def] at hS
    obtain ⟨⟨⟨i, j⟩, m⟩, ⟨_, hi⟩, _⟩ := hS.2.1 1 one_ne_zero
    change i = 1 at hi
    have hpos : 0 < T' i j := Nat.zero_lt_of_lt m.isLt
    subst hi; fin_cases j <;> simp [h10, h11] at hpos
  exact ⟨hbv0', hbF', hpath_eq, hcomb1, hin0', hdet1, harb, hnoarb⟩

/-- Counterexample for missing initial-vertex factorial, unguarded `(0 - 1)!`, and the path
arborescence root claim `Ω(M̃_T) = det(L₁) = Ω₁(M_T)`:
1. For the balanced 2-state jump matrix `T = !![2, 1; 1, 0]` (`n = 4` steps from `0`), omitting
   the factorial on `∑_j T_{j0}` gives `det(L₀) · (∏_{i ≠ 0} (∑_j T_{ji} - 1)!) · (∑_j T_{j0}) = 3`,
   whereas `cycleWalkCount 0 4 T * ∏_{i,j} T_{ij}! = 6`.
2. For the single-step path `T' = !![0, 1; 0, 0]` (`n = 1` from `0` to `1`), `∑_k T'_{k0} = 0`
   and `countMultigraph T'` has zero `0`-rooted in-arborescences (`Ω₀(M_{T'}) = 0`), whereas
   `detL₀ T' = 1`, `closingMultigraph T' 1 0` has the `0`-rooted in-arborescence `{none}`, and
   `pathWalkCount 0 1 1 T' = 1 = combTheta 0 T'`. -/
theorem errata_theta_missing_factorial_discrepancy :
    let T : Matrix (Fin 2) (Fin 2) ℕ := !![2, 1; 1, 0]
    let T' : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 0, 0]
    let detL₀ (M : Matrix (Fin 2) (Fin 2) ℕ) : ℕ :=
      (((countMultigraph M).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)
        (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det.natAbs
    let printedFactor : ℕ :=
      detL₀ T *
        (∏ i ∈ Finset.univ.erase (0 : Fin 2), Nat.factorial (∑ j : Fin 2, T j i - 1)) *
        (∑ j : Fin 2, T j 0)
    (∑ i : Fin 2, ∑ j : Fin 2, T i j = 4) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, T i j = ∑ j : Fin 2, T j i) ∧
    cycleWalkCount 0 4 T = 3 ∧
    cycleWalkCount 0 4 T * (∏ i : Fin 2, ∏ j : Fin 2, Nat.factorial (T i j)) = 6 ∧
    printedFactor = 3 ∧
    printedFactor ≠
      cycleWalkCount 0 4 T * (∏ i : Fin 2, ∏ j : Fin 2, Nat.factorial (T i j)) ∧
    (∑ j : Fin 2, T' 0 j = 1 + ∑ j : Fin 2, T' j 0) ∧
    (1 + ∑ j : Fin 2, T' 1 j = ∑ j : Fin 2, T' j 1) ∧
    (pathWalkCount 0 1 1 T' : ℝ) = combTheta 0 T' ∧
    combTheta 0 T' = 1 ∧
    (∑ k : Fin 2, T' k 0) = 0 ∧
    detL₀ T' = 1 ∧
    (closingMultigraph T' 1 0).IsInArborescence 0 {none} ∧
    ¬ ∃ S, (countMultigraph T').IsInArborescence 0 S := by
  intro T T' detL₀ printedFactor
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    errata_theta_cycle_aux T rfl rfl rfl rfl
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ :=
    errata_theta_path_aux T' rfl rfl rfl rfl
  exact ⟨h1, h2, h3, h4, h5, h6, p1, p2, p3, p4, p5, p6, p7, p8⟩

/-- Counterexample showing that the Euler–Lagrange saddle-point equation requires row sum
`∑_k ν_{ik}` rather than `∑_k ν_{jk}`: for `P = !![1/3, 2/3; 1/2, 1/2]` at `s = 0`,
`ν = !![1/7, 2/7; 2/7, 2/7]`, `ε = 0`, `η = 0` satisfy `IsSaddlePoint P s ν ε η`, whereas
using `∑_k ν_{jk}` at `(i, j) = (0, 1)` gives `8/21 ≠ 2/7 = ν_{01}`. -/
theorem errata_saddle_marginal_index_discrepancy :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 3 : ℝ), 2 / 3; 1 / 2, 1 / 2]
    let s : Matrix (Fin 2) (Fin 2) ℝ := 0
    let ν : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 7 : ℝ), 2 / 7; 2 / 7, 2 / 7]
    let printedRHS : ℝ :=
      tiltedMatrix P s 0 1 * (Real.exp (-0) / (Real.exp (-0) * Real.exp (-0))) * ∑ k : Fin 2, ν 1 k
    IsStochasticMatrix P ∧
    IsSaddlePoint P s ν 0 0 ∧
    printedRHS = 8 / 21 ∧
    ν 0 1 = 2 / 7 ∧
    printedRHS ≠ ν 0 1 := by
  intro P s ν printedRHS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · (fin_cases i <;> fin_cases j <;> simp [P]); norm_num
    · fin_cases i <;> simp [P, Fin.sum_univ_two] <;> norm_num
  · rw [isSaddlePoint_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ν, Fin.sum_univ_two]; norm_num
    · intro i; fin_cases i <;> simp [ν, Fin.sum_univ_two]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [ν]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [P, s, ν, tiltedMatrix_apply, Fin.sum_univ_two] <;> norm_num
  · simp [printedRHS, P, s, ν, tiltedMatrix_apply, Fin.sum_univ_two]; norm_num
  · simp [ν]
  · simp [printedRHS, P, s, ν, tiltedMatrix_apply, Fin.sum_univ_two]; norm_num

/-- Counterexample showing that for `IsSaddlePoint P s ν ε η` the dominant eigenvalue of
`tiltedMatrix P s` is `e^{-ε}` rather than `e^ε`: for `P = !![1/2, 1/2; 1/2, 1/2]`,
`s = !![log 2, log 2; log 2, log 2]`, `ν = !![1/4, 1/4; 1/4, 1/4]`, `ε = -log 2`, `η = 0`, we
have `perronRoot (tiltedMatrix P s) = e^{-ε} = 2 ≠ 1/2 = e^ε`. -/
theorem errata_eigenvalue_sign_discrepancy :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ Real.log 2
    let ν : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
    let ε : ℝ := -Real.log 2
    IsStochasticMatrix P ∧
    IsSaddlePoint P s ν ε 0 ∧
    (tiltedMatrix P s).perronRoot = 2 ∧
    Real.exp (-ε) = 2 ∧
    Real.exp ε = 1 / 2 ∧
    Real.exp ε ≠ (tiltedMatrix P s).perronRoot := by
  intro P s ν ε
  have hM : ∀ i j : Fin 2, tiltedMatrix P s i j = 1 := fun i j ↦ by
    simp [tiltedMatrix_apply, P, s, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hirr : (tiltedMatrix P s).IsIrreducible :=
    ((⟨fun i j ↦ by rw [hM]; norm_num,
      ⟨1, one_pos, fun i j ↦ by rw [pow_one, hM]; norm_num⟩⟩ :
      (tiltedMatrix P s).IsPrimitive)).isIrreducible
  have hsp : IsSaddlePoint P s ν ε 0 := by
    rw [isSaddlePoint_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ν]; norm_num
    · intro i; fin_cases i <;> simp [ν]
    · intro i j; simp [ν]
    · intro i j
      rw [hM]
      simp [ν, ε, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hroot : (tiltedMatrix P s).perronRoot = 2 := by
    rw [← saddlePoint_exp_neg_eps_eq_perronRoot hirr hsp]
    simp [ε, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨⟨fun _ _ ↦ by simp [P], fun i ↦ by fin_cases i <;> simp [P]⟩,
    hsp, hroot,
    by simp [ε, Real.exp_log (by norm_num : (0 : ℝ) < 2)],
    by simp [ε, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)], ?_⟩
  have hexp : Real.exp ε = 1 / 2 := by
    simp [ε, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hroot, hexp]
  norm_num

/-- Counterexample for the two-state finite-time spectral moment generating function: at `n = 0`,
`p = q = 1/4`, `s = 0`, the true value is `1`, whereas omitting the factor `√Δ` multiplying
`(2 - p - q + √Δ)^n` yields `3 / 2 ≠ 1` (and restoring `√Δ` with `+` recovers `1`). -/
theorem errata_twoState_spectral_scale_discrepancy :
    let p : ℝ := 1 / 4
    let q : ℝ := 1 / 4
    let s : ℝ := 0
    let Δ : ℝ := (p - q) ^ 2 + 4 * p * q * Real.exp s
    let printed := (1 / (2 ^ (0 + 1) * Real.sqrt Δ)) *
      (((1 - 2 * Real.exp s) * p - q) *
          ((2 - p - q - Real.sqrt Δ) ^ 0 - (2 - p - q + Real.sqrt Δ) ^ 0) +
        (Real.sqrt Δ * (2 - p - q - Real.sqrt Δ) ^ 0 + (2 - p - q + Real.sqrt Δ) ^ 0))
    let repaired := (1 / (2 ^ (0 + 1) * Real.sqrt Δ)) *
      (((1 - 2 * Real.exp s) * p - q) *
          ((2 - p - q - Real.sqrt Δ) ^ 0 - (2 - p - q + Real.sqrt Δ) ^ 0) +
        Real.sqrt Δ * ((2 - p - q - Real.sqrt Δ) ^ 0 + (2 - p - q + Real.sqrt Δ) ^ 0))
    printed = 3 / 2 ∧ printed ≠ 1 ∧ repaired = 1 := by
  intro p q s Δ printed repaired
  have hΔ : Δ = (1 / 2 : ℝ) ^ 2 := by
    dsimp [Δ, p, q, s]
    norm_num
  have hsqrt : Real.sqrt Δ = 1 / 2 := by
    rw [hΔ, Real.sqrt_sq (by norm_num)]
  dsimp [printed, repaired]
  rw [hsqrt]
  norm_num

/-- Counterexample for the two-state action link entropy: at uniform pair measure `ν_{ij} = 1/4`,
the exact link contribution `-ν_{11} log ν_{11} - 2 ν_{12} log ν_{12} - ν_{22} log ν_{22}`
equals `2 log 2`, whereas `-log ν_{11} - log ν_{22}` evaluates to `4 log 2`. -/
theorem errata_twoState_action_entropy_weight_discrepancy :
    let ν : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
    let printedLinkPart : ℝ := - Real.log (ν 0 0) - Real.log (ν 1 1)
    let exactLinkPart : ℝ :=
      - ν 0 0 * Real.log (ν 0 0) - 2 * ν 0 1 * Real.log (ν 0 1) - ν 1 1 * Real.log (ν 1 1)
    printedLinkPart ≠ exactLinkPart ∧
    exactLinkPart = 2 * Real.log 2 ∧
    printedLinkPart = 4 * Real.log 2 := by
  intro ν printedLinkPart exactLinkPart
  have hν : ∀ i j : Fin 2, ν i j = (4 : ℝ)⁻¹ := fun _ _ ↦ by
    simp [ν]
  have hlog : Real.log ((4 : ℝ)⁻¹) = - (2 * Real.log 2) := by
    rw [Real.log_inv]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    ring
  have hexact : exactLinkPart = 2 * Real.log 2 := by
    dsimp [exactLinkPart]
    rw [hν 0 0, hν 0 1, hν 1 1, hlog]
    ring
  have hprinted : printedLinkPart = 4 * Real.log 2 := by
    dsimp [printedLinkPart]
    rw [hν 0 0, hν 1 1, hlog]
    ring
  refine ⟨?_, hexact, hprinted⟩
  rw [hexact, hprinted]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Counterexample showing that `p < q` alone does not force `ν*_{22}(p, q, s)` to attain its
global maximum at `s < 0`: for `p = 1/10, q = 9/10`, `ν*_{22}(s) ≤ 1/100` for all `s ≤ 0`, while
`ν*_{22}(log(19/12)) = 1/77 > 1/100`. -/
theorem errata_twoState_max_neg_discrepancy :
    let p : ℝ := 1 / 10
    let q : ℝ := 9 / 10
    let s₁ : ℝ := Real.log (19 / 12)
    p < q ∧ 0 < s₁ ∧
    twoStateMinimizer22 p q 0 = 1 / 100 ∧
    twoStateMinimizer22 p q s₁ = 1 / 77 ∧
    (∀ s : ℝ, s ≤ 0 → twoStateMinimizer22 p q s ≤ 1 / 100) ∧
    ¬ ∃ s₀ : ℝ, s₀ < 0 ∧ ∀ s : ℝ, twoStateMinimizer22 p q s ≤ twoStateMinimizer22 p q s₀ := by
  intro p q s₁
  have hs1_pos : 0 < s₁ := Real.log_pos (by norm_num)
  have hΔ0 : twoStateDiscriminant p q 0 = 1 ^ 2 := by
    rw [twoStateDiscriminant_def]; norm_num [p, q]
  have hlam0 : twoStateLambdaPlus p q 0 = 1 := by
    rw [twoStateLambdaPlus_def, hΔ0, Real.sqrt_sq (by norm_num)]; norm_num [p, q]
  have hmin0 : twoStateMinimizer22 p q 0 = 1 / 100 := by
    rw [twoStateMinimizer22_def]; dsimp only; rw [hlam0]; norm_num [p, q]
  have hΔ1 : twoStateDiscriminant p q s₁ = (11 / 10 : ℝ) ^ 2 := by
    rw [twoStateDiscriminant_def, Real.exp_log (by norm_num)]; norm_num [p, q]
  have hlam1 : twoStateLambdaPlus p q s₁ = 21 / 20 := by
    rw [twoStateLambdaPlus_def, hΔ1, Real.sqrt_sq (by norm_num)]; norm_num [p, q]
  have hmin1 : twoStateMinimizer22 p q s₁ = 1 / 77 := by
    rw [twoStateMinimizer22_def]; dsimp only; rw [hlam1]; norm_num [p, q]
  have hle : ∀ s : ℝ, s ≤ 0 → twoStateMinimizer22 p q s ≤ 1 / 100 := by
    intro s hs
    have hdisc_le : twoStateDiscriminant p q s ≤ 1 := by
      rw [twoStateDiscriminant_def]
      have hexp : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs
      dsimp only [p, q] at *
      nlinarith
    have hsqrt_le : Real.sqrt (twoStateDiscriminant p q s) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hlam_le : twoStateLambdaPlus p q s ≤ 1 := by
      rw [twoStateLambdaPlus_def]; norm_num [p, q]; linarith
    have hlam_gt : 9 / 10 < twoStateLambdaPlus p q s := by
      have hsq : |(p - q)| < Real.sqrt (twoStateDiscriminant p q s) := by
        have h1 : (p - q) ^ 2 < twoStateDiscriminant p q s := by
          rw [twoStateDiscriminant_def]
          have hpos : 0 < 4 * p * q * Real.exp s := by dsimp [p, q]; positivity
          linarith
        rw [← sq_abs] at h1
        exact Real.lt_sqrt_of_sq_lt h1
      rw [abs_lt] at hsq
      rw [twoStateLambdaPlus_def]; norm_num [p, q] at hsq ⊢; linarith
    set x := twoStateLambdaPlus p q s
    have hp1 : (1 - p)⁻¹ = 10 / 9 := by norm_num [p]
    have hq1 : (1 - q)⁻¹ = 10 := by norm_num [q]
    have hden_pos : 0 < 10 * x + 2 * ((10 / 9) * x - 1) * (10 * x - 1) + (10 / 9) * x - 2 := by
      have ha : 0 < 10 * x - 1 := by linarith
      have hb : 0 < (10 / 9) * x - 1 := by linarith
      have heq : 10 * x + 2 * ((10 / 9) * x - 1) * (10 * x - 1) + (10 / 9) * x - 2 =
          (10 * x - 1) + 2 * (((10 / 9) * x - 1) * (10 * x - 1)) + ((10 / 9) * x - 1) := by ring
      rw [heq]; positivity
    rw [twoStateMinimizer22_def]; dsimp only
    change ((1 - p)⁻¹ * x - 1) / ((1 - q)⁻¹ * x + 2 * ((1 - p)⁻¹ * x - 1) * ((1 - q)⁻¹ * x - 1) +
        (1 - p)⁻¹ * x - 2) ≤ 1 / 100
    rw [hp1, hq1, div_le_div_iff₀ hden_pos (by norm_num)]
    have hpoly : 0 ≤ (2 * x - 9) * (x - 1) := mul_nonneg_of_nonpos_of_nonpos
      (by linarith) (by linarith)
    linarith
  refine ⟨by norm_num [p, q], hs1_pos, hmin0, hmin1, hle, ?_⟩
  rintro ⟨s₀, hs₀, hmax⟩
  have h1 := hmax s₁
  have h2 := hle s₀ hs₀.le
  rw [hmin1] at h1
  linarith

end

end Papers.arxiv_2201_00582
