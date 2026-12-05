module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico G. Leumer, "On symmetric Tetranacci
   polynomials in mathematics and physics", arXiv:2208.10527, https://arxiv.org/abs/2208.10527,
   DOI: https://doi.org/10.1088/1751-8121/acfbcd. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10527.DegeneracyAndParity
public import Papers.arxiv_2208_10527.TetranacciArrow
public import Papers.arxiv_2208_10527.KitaevMajorana
public import Papers.arxiv_2208_10527.QuantumTransport

/-!
# Verified Source Discrepancy Counterexamples and Joint Non-Vacuity Witnesses

Provides compiling genuine-carrier counterexamples for every verified mathematical discrepancy in
the source preprint, together with concrete non-degenerate joint witnesses across all sections.

## Main declarations

- `erratum_recurrence_and_nondeg_zero_counterexample`: refutes both the misprinted LHS `ξ_{j+1}`
  and the claim that `T_{-2}(N + 1)` and `T_{-2}(N + 2)` are both nonzero for simple eigenvalues.
- `erratum_spin_sq_and_kitaev_pairing_counterexample`: refutes `S_j^2` for `S_j^z` and proves
  non-Hermiticity of the literal un-conjugated pairing Hamiltonian.
- `erratum_transport_appendixC_counterexample`: separates the three Appendix C transport typos
  from their repaired forms.
- `joint_witness_crossing_N4`, `joint_witness_outside_arrow_N4`,
  `joint_witness_kitaev_and_transport_N4`: concrete `N = 4` non-degenerate joint witnesses.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`): Section 4.1 eq. (47)
  (`L730`), Section 4.3 eq. (58) (`L857–862`), Section 5.1 eqs. (60)–(61) (`L936, 946`), and
  Appendix C eqs. (C.10c)–(C.11) (`L1228, 1242, 1249`).

## Formalization Notes

See `README.md#formalization-notes` for full prose documentation of all four verified entries.
-/

public section

namespace Papers.arxiv_2208_10527

open scoped Matrix

/-! ### Counterexamples to Verified Source Discrepancies -/

section ErrataCounterexamples

private lemma basicTetranacci_zero_zero_vals :
    basicTetranacci (0 : ℝ) 0 (-2) 2 = -1 ∧
      basicTetranacci (0 : ℝ) 0 (-2) 3 = 0 ∧
      basicTetranacci (0 : ℝ) 0 (-2) 4 = 0 ∧
      basicTetranacci (0 : ℝ) 0 (-2) 5 = 0 ∧
      basicTetranacci (0 : ℝ) 0 (-2) 6 = 1 := by
  have h2 : basicTetranacci (0 : ℝ) 0 (-2) 2 = -1 := by
    simp [basicTetranacci_def, symTetranacci_two]
  have h3 : basicTetranacci (0 : ℝ) 0 (-2) 3 = 0 := by
    rw [basicTetranacci_neg_two_three]; norm_num
  have h4 : basicTetranacci (0 : ℝ) 0 (-2) 4 = 0 := by
    have hr := basicTetranacci_add_two (0 : ℝ) 0 (-2) 2
    rw [show (2 : ℤ) + 2 = 4 from rfl, show (2 : ℤ) - 2 = 0 from rfl,
      show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl] at hr
    rw [hr]; simp
  have h5 : basicTetranacci (0 : ℝ) 0 (-2) 5 = 0 := by
    have hr := basicTetranacci_add_two (0 : ℝ) 0 (-2) 3
    rw [show (3 : ℤ) + 2 = 5 from rfl, show (3 : ℤ) - 2 = 1 from rfl,
      show (3 : ℤ) + 1 = 4 from rfl, show (3 : ℤ) - 1 = 2 from rfl] at hr
    rw [hr]; simp
  have h6 : basicTetranacci (0 : ℝ) 0 (-2) 6 = 1 := by
    have hr := basicTetranacci_add_two (0 : ℝ) 0 (-2) 4
    rw [show (4 : ℤ) + 2 = 6 from rfl, show (4 : ℤ) - 2 = 2 from rfl,
      show (4 : ℤ) + 1 = 5 from rfl, show (4 : ℤ) - 1 = 3 from rfl] at hr
    rw [hr, h2]; norm_num
  exact ⟨h2, h3, h4, h5, h6⟩

/-- Counterexample to the misprinted recurrence LHS `ξ_{j+1}` and to the claim that both
`T_{-2}(N + 1)` and `T_{-2}(N + 2)` are nonzero for every non-degenerate eigenvalue: at `N = 3`,
`μ = t₁ = E = 0`, `t₂ = 1`, the vector `ψ = ![0, 1, 0]` spans the 1-dimensional `0`-eigenspace
of `nnnChainMatrix 3 0 0 1`, its Tetranacci extension `ξ` obeys `ξ(j + 2) = -ξ(j - 2)` while
violating `ξ(1 + 1) = 0 * ξ 1 - ξ (-1) + 0 * (ξ 2 + ξ 0)`, and `T_{-2}(4) = T_{-2}(5) = 0` while
`T_{-2}(6) = 1 ≠ 0`. -/
theorem erratum_recurrence_and_nondeg_zero_counterexample :
    let ψ : Fin 3 → ℝ := ![0, 1, 0]
    let ξ : ℤ → ℝ := chainEigenSeq 3 0 0 1 0 ψ
    nnnChainMatrix 3 0 0 1 *ᵥ ψ = (0 : ℝ) • ψ ∧
      ψ ≠ 0 ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix 3 0 0 1)) 0) = 1 ∧
      (∀ j : ℤ, ξ (j + 2) = 0 * ξ j - ξ (j - 2) + 0 * (ξ (j + 1) + ξ (j - 1))) ∧
      ξ (1 + 1) ≠ 0 * ξ 1 - ξ (1 - 2) + 0 * (ξ (1 + 1) + ξ (1 - 1)) ∧
      basicTetranacci (0 : ℝ) 0 (-2) ((3 : ℤ) + 1) = 0 ∧
      basicTetranacci (0 : ℝ) 0 (-2) ((3 : ℤ) + 2) = 0 ∧
      basicTetranacci (0 : ℝ) 0 (-2) ((3 : ℤ) + 3) = 1 := by
  intro ψ ξ
  have hH : nnnChainMatrix 3 0 0 1 = !![(0 : ℝ), 0, -1; 0, 0, 0; -1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nnnChainMatrix_apply]
  have heig : nnnChainMatrix 3 0 0 1 *ᵥ ψ = (0 : ℝ) • ψ := by
    rw [hH]; ext i; fin_cases i <;> simp [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hψ0 : ψ ≠ 0 := fun h ↦ by
    have := congrFun h 1; simp [ψ] at this
  have hker : Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix 3 0 0 1)) 0 =
      Submodule.span ℝ ({ψ} : Set (Fin 3 → ℝ)) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hH, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hv0 : v 2 = 0 := by
        have := congrFun hv 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
        linarith
      have hv2 : v 0 = 0 := by
        have := congrFun hv 2
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
        linarith
      refine ⟨v 1, ?_⟩
      ext i; fin_cases i <;> simp [ψ, hv0, hv2]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hfin : Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix 3 0 0 1)) 0) =
      1 := by
    rw [hker, finrank_span_singleton hψ0]
  have hrec : ∀ j : ℤ, ξ (j + 2) = 0 * ξ j - ξ (j - 2) + 0 * (ξ (j + 1) + ξ (j - 1)) := by
    intro j
    have h := (isSymTetranacci_iff _ _ _).mp (chainEigenSeq_isSymTetranacci 3 (0 : ℝ) 0 1 0 ψ) j
    simpa [ξ] using h
  have hξ2 : ξ 2 = 1 := by
    dsimp [ξ]
    rw [chainEigenSeq_two_of_two_le (by decide : 2 ≤ 3)]
    simp [ψ]
  have hξm1 : ξ (-1) = 0 := chainEigenSeq_neg_one 3 (0 : ℝ) 0 1 0 ψ
  have hviol : ξ (1 + 1) ≠ 0 * ξ 1 - ξ (1 - 2) + 0 * (ξ (1 + 1) + ξ (1 - 1)) := by
    rw [show (1 : ℤ) + 1 = 2 from rfl, show (1 : ℤ) - 2 = -1 from rfl, hξ2, hξm1]
    norm_num
  obtain ⟨_, _, h4, h5, h6⟩ := basicTetranacci_zero_zero_vals
  exact ⟨heig, hψ0, hfin, hrec, hviol, h4, h5, h6⟩

/-- Counterexample to the spin-squared typo (`S_j^2` in place of `S_j^z`) and to the un-conjugated
Kitaev pairing term: the spin-1/2 Casimir `S_j^x² + S_j^y² + S_j^z²` equals the scalar `(3/4) • 1`
(distinct from `S_j^z`), while the un-conjugated pairing Hamiltonian at `N = 2, Δ = 1` is neither
self-adjoint nor equal to the Hermitian Kitaev-Majorana Hamiltonian. -/
theorem erratum_spin_sq_and_kitaev_pairing_counterexample :
    (∀ (N : ℕ) (j : Fin N),
      spinX N j * spinX N j + spinY N j * spinY N j + spinZ N j * spinZ N j =
        (3 / 4 : ℂ) • (1 : KitaevAlg N)) ∧
      spinZ 1 ⟨0, by decide⟩ ≠ (3 / 4 : ℂ) • (1 : KitaevAlg 1) ∧
      algStar 2 (kitaevHamiltonianSource 2 0 0 1) ≠ kitaevHamiltonianSource 2 0 0 1 ∧
      kitaevHamiltonianSource 2 0 0 1 ≠ kitaevHamiltonian 2 0 0 1 := by
  have hcas : ∀ (N : ℕ) (j : Fin N),
      spinX N j * spinX N j + spinY N j * spinY N j + spinZ N j * spinZ N j =
        (3 / 4 : ℂ) • (1 : KitaevAlg N) := fun N j ↦ by
    rw [spinX_sq, spinY_sq, spinZ_sq, ← add_smul, ← add_smul]
    norm_num
  have hsz_ne : spinZ 1 ⟨0, by decide⟩ ≠ (3 / 4 : ℂ) • (1 : KitaevAlg 1) := by
    intro h
    have hsq := congrArg (fun x : KitaevAlg 1 ↦ x * x) h
    rw [spinZ_sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at hsq
    simp only [mul_one, smul_smul] at hsq
    have hdiff : ((1 / 4 - (3 / 4) * (3 / 4) : ℂ)) • (1 : KitaevAlg 1) = 0 := by
      rw [sub_smul, hsq, sub_self]
    have hcoeff : (1 / 4 - (3 / 4) * (3 / 4) : ℂ) ≠ 0 := by norm_num
    have h10 : (1 : KitaevAlg 1) = 0 := by
      have hmul := congrArg ((1 / 4 - (3 / 4) * (3 / 4) : ℂ)⁻¹ • ·) hdiff
      rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul, smul_zero] at hmul
      exact hmul
    have : Nontrivial (CliffordAlgebra (TauCeti.realCliffordForm 0 (2 * 1))) :=
      Module.nontrivial_of_finrank_pos
        (by rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm]; positivity)
    have : Nontrivial (KitaevAlg 1) := (CliffordAlgebra.ofBaseChangeAux_injective _).nontrivial
    exact one_ne_zero h10
  have hsrc_ne : kitaevHamiltonianSource 2 0 0 1 ≠ kitaevHamiltonian 2 0 0 1 := fun h ↦
    algStar_kitaevHamiltonianSource_ne (by rw [h, algStar_kitaevHamiltonian])
  exact ⟨hcas, hsz_ne, algStar_kitaevHamiltonianSource_ne, hsrc_ne⟩

/-- Counterexamples to the three Appendix C transport discrepancies: `-t₂ T_{-2}(N + 2)` differs
from `-t₂ T_1(N + 2)`, the 2×2 determinant `a d - b c` differs from `a b - c d`, and the
transmission entry `G^r_{1,N}` differs from the diagonal corner entry `G^r_{N,N}`. -/
theorem erratum_transport_appendixC_counterexample :
    IsUnit (transportResolvent 2 0 0 1 0 0 0 0 1) ∧
      transportDet 2 (-1) 0 0 0 0 0 1 = -1 ∧
      transportCoeffA 2 (-1) 0 * transportCoeffB 2 (-1) 0 0 0 1 -
        transportCoeffC 2 (-1) 0 0 0 1 * transportCoeffD 2 (-1) 0 0 0 0 0 1 = 0 ∧
      retardedGreens 2 0 0 1 0 0 0 0 1 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
        retardedGreens 2 0 0 1 0 0 0 0 1 ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
      transportCoeffC 1 1 0 0 0 1 ≠ -(1 : ℂ) * basicTetranacci (1 : ℂ) 0 1 3 := by
  obtain ⟨hu, hdet, habcd, h01, h11, hc⟩ := appendixC_repairs_separation_witness
  exact ⟨hu, hdet, habcd, by rw [h01, h11]; norm_num, hc⟩

end ErrataCounterexamples

/-! ### Joint Non-Vacuity Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Concrete `N = 4` non-degenerate witness (`μ = 1`, `t₁ = -√3`, `t₂ = 1`, `E = 1`)
simultaneously satisfying the two-fold degeneracy crossing theorem, strict real root condition,
spectral membership, and membership in the Tetranacci arrow. -/
theorem joint_witness_crossing_N4 :
    let t₁ : ℝ := -Real.sqrt 3
    let μ : ℝ := 1
    let t₂ : ℝ := 1
    let E : ℝ := 1
    (3, 1) ∈ crossingPairs 4 ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (nnnChainMatrix 4 μ t₁ t₂)) E) = 2 ∧
      E ∈ spectrum ℝ (nnnChainMatrix 4 μ t₁ t₂) ∧
      InTetranacciArrow (-t₁ / t₂) (-(E + μ) / t₂) := by
  intro t₁ μ t₂ E
  have hp : (3, 1) ∈ crossingPairs 4 := by
    rw [mem_crossingPairs]; omega
  have hcos3 : 2 * Real.cos (((3 : ℕ) : ℝ) * Real.pi / ((4 + 2 : ℕ) : ℝ)) = 0 := by
    rw [show ((3 : ℕ) : ℝ) * Real.pi / ((4 + 2 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two, mul_zero]
  have hcos1 : 2 * Real.cos (((1 : ℕ) : ℝ) * Real.pi / ((4 + 2 : ℕ) : ℝ)) = Real.sqrt 3 := by
    rw [show ((1 : ℕ) : ℝ) * Real.pi / ((4 + 2 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring,
      Real.cos_pi_div_six]; ring
  have hdeg :
      Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (nnnChainMatrix 4 μ t₁ t₂)) E) = 2 := by
    have h := nnnChainMatrix_finrank_eq_two_of_crossingPair (N := 4) (by decide) (1 : ℝ)
      (one_ne_zero : (1 : ℝ) ≠ 0) hp
    dsimp only at h
    rw [hcos3, hcos1] at h
    have h1 : (-1 : ℝ) * (0 + Real.sqrt 3) = t₁ := by dsimp [t₁]; ring
    have h2 : (-1 : ℝ) + 1 * (2 + 0 * Real.sqrt 3) = E := by dsimp [E]; ring
    rw [h1, h2] at h
    exact h
  have hspec : E ∈ spectrum ℝ (nnnChainMatrix 4 μ t₁ t₂) := by
    rw [nnnChainMatrix_mem_spectrum_iff_boundaryDet_eq_zero (by decide) (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h3 := (nnnChain_eigenspace_finrank_eq_two_iff (by decide : 1 ≤ 4) μ t₁
      (one_ne_zero : (1 : ℝ) ≠ 0) E).mp (by rwa [← nnnChainMatrix_def])
    rw [boundaryDet_eq, h3.1, h3.2.1]; ring
  have harrow : InTetranacciArrow (-t₁ / t₂) (-(E + μ) / t₂) := by
    rw [inTetranacciArrow_iff_exists_real_wavevectors]
    refine ⟨Real.pi / 2, Real.pi / 6, ?_, ?_⟩
    · rw [Real.cos_pi_div_two, Real.cos_pi_div_six]; dsimp [t₁, t₂]; ring
    · rw [Real.cos_pi_div_two, Real.cos_pi_div_six]; dsimp [E, μ, t₂]; ring
  exact ⟨hp, hdeg, hspec, harrow⟩

/-- Concrete `N = 4` non-degenerate witness (`μ = 1`, `t₁ = 5`, `t₂ = 1`, so `|t₁| > 4 |t₂|`)
showing that `nnnChainMatrix 4 1 5 1` has a genuine real eigenvalue lying outside the Tetranacci
arrow with one real wavevector and one strictly complex wavevector. -/
theorem joint_witness_outside_arrow_N4 :
    ∃ E : ℝ, E ∈ spectrum ℝ (nnnChainMatrix 4 1 5 1) ∧
      ¬ InTetranacciArrow (-(5 : ℝ) / 1) (-(E + 1) / 1) ∧
      ∃ S₁ S₂ : ℝ, S₁ + S₂ = -(5 : ℝ) / 1 ∧ S₁ * S₂ = -(-(E + 1) / 1 + 2) ∧
        |S₁| < 2 ∧ (∃ k₁ : ℝ, 2 * Real.cos k₁ = S₁) ∧
        2 < |S₂| ∧ ∀ k₂ : ℂ, 2 * Complex.cos k₂ = (S₂ : ℂ) → k₂.im ≠ 0 := by
  have hH : (nnnChainMatrix 4 1 5 1).IsHermitian := nnnChainMatrix_isHermitian 4 1 5 1
  let E : ℝ := hH.eigenvalues ⟨0, by decide⟩
  have hE : E ∈ spectrum ℝ (nnnChainMatrix 4 1 5 1) :=
    hH.eigenvalues_mem_spectrum_real ⟨0, by decide⟩
  have hlarge : 4 * |(1 : ℝ)| < |(5 : ℝ)| := by norm_num
  exact ⟨E, hE,
    nnnChainMatrix_spectrum_outside_arrow_of_large_t1 one_ne_zero hlarge hE⟩

/-- Concrete `N = 4` non-degenerate witness for the Kitaev-Majorana and open quantum-transport
correspondences with nonzero couplings (`μ = 1`, `t = 2`, `Δ = 1`, `γ_L = γ_R = 1`). -/
theorem joint_witness_kitaev_and_transport_N4 :
    xyHamiltonian 4 1 6 2 = kitaevHamiltonian 4 1 2 1 ∧
      kitaevSublatticeSq 4 1 2 1 =
        (boundaryPerturbedToeplitz 4 ((2 : ℝ) ^ 2 - 1 ^ 2) (2 * 2 * 1)
          (1 ^ 2 + 2 * 2 ^ 2 + 2 * 1 ^ 2) ((1 + 2) ^ 2) ((1 - 2) ^ 2)).map
          Complex.ofReal ∧
      IsUnit (transportResolvent 4 1 2 1 0 1 0 1 ((1 : ℂ) + Complex.I)) ∧
      0 ≤ transmissionProb 4 1 2 1 0 1 0 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := xyHamiltonian_eq_kitaevHamiltonian 4 1 6 2
    norm_num at h
    exact h
  · rw [kitaevSublatticeSq_eq_map_boundaryPerturbedToeplitz, kitaevSublatticeRealSq_def]
  · exact isUnit_transportResolvent_of_im_pos 4 1 2 1 0 1 0 1 (by simp)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
  · exact transmissionProb_nonneg 4 1 2 1 0 1 0 1 1 (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2208_10527
