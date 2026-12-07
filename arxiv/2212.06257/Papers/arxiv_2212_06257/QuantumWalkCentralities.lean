module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v2), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06257.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum Random-Walk Centralities and the Three-Node Complex-Weighted Network

Formalization of quantum random-walk betweenness, mean first-passage time, closeness centrality,
and the 3-node complex-weighted star network from Section VII (,
Eq. (29), Fig. 5) and Appendix E (, Eqs. (E1)–(E4)) of
Böttcher and Porter, *Complex networks with complex weights* (`arXiv:2212.06257v2`).

## Main declarations

- `threeNodeStarWeight`, `threeNodeStarWeight_isHermitian`,
  `quantumWalkHamiltonian_threeNodeStar_isHermitian`: Hermitian complex weight matrix and
  CTQW Hamiltonian of the 3-node star network (Eq. (29)).
- `quantumOccupationProb_threeNodeStar`: exact CTQW infinite-time occupation centrality
  `(1/2, 1/4, 1/4)` for every phase `φ : ℝ`.
- `qwBetweenness_eq_real_im_sum`, `im_sum_qwBetweenness_eq_zero`, `qwBetweenness_eq_complex_sum`,
  `inner_sum_qwBetweenness_eq`, `sum_qwBetweenness`, `qwMeanFirstPassageTime_eq`: spectral
  real-imaginary and complex Appendix E decompositions, vanishing imaginary part, inner node-sum
  rule, global sum rule `((N - 1) s)⁻¹`, and simplified mean first-passage time identity
  (Eqs. (E2)–(E4)).
- `qwMeanFirstPassageTime_threeNodeStar_zero`, `qwMeanFirstPassageTime_threeNodeStar_one`,
  `qwMeanFirstPassageTime_threeNodeStar_two`, `qwCloseness_threeNodeStar_ranking`,
  `qwCloseness_threeNodeStar_normalized_at_tenth`: exact quantum random-walk closeness values,
  ranking preservation (`node 0 > node 1 = node 2`), and `(1, 17/19, 17/19)` normalization at
  `s = 1 / 10`.
- `qwBetweenness_threeNodeStar_zero`, `qwBetweenness_threeNodeStar_one`,
  `qwBetweenness_threeNodeStar_two`, `qwBetweenness_threeNodeStar_ranking`,
  `qwBetweenness_threeNodeStar_normalized_at_tenth`: exact closed-form regularized quantum
  random-walk betweenness values, ranking preservation for `s > 0` with `s * sin φ < 1`, and
  `0.65 < τ_1 / τ_0 < 0.651` at `φ = π / 3, s = 1 / 10`.
- `tendsto_sum_qwBetweenness_nhdsWithin_zero`, `tendsto_qwMeanFirstPassageTime_nhdsWithin_zero`,
  `tendsto_qwBetweenness_threeNodeStar_zero_nhdsWithin_zero`,
  `tendsto_qwBetweenness_threeNodeStar_one_nhdsWithin_zero`,
  `tendsto_qwBetweenness_threeNodeStar_two_nhdsWithin_zero`,
  `tendsto_qwBetweenness_threeNodeStar_ratio_nhdsWithin_zero`,
  `tendsto_qwCloseness_threeNodeStar_ratio_nhdsWithin_zero`: `s → 0⁺` divergence of unregularized
  Appendix E Eq. (E2) betweenness and Eq. (E4) mean first-passage time, plus normalized 3-node star
  ratio limits `(5 / 8, 1)` contrasting with `s = 1 / 10`.

## Source correspondence

- `cplx-weights.tex`, Section VII (,
  Eq. (29), Fig. 5, lines 600–619) and Appendix E (,
  Eqs. (E1)–(E4), lines 805–848).

## Formalization Notes

- Appendix E (`cplx-weights.tex`, lines 824–835, Eq. (E2)): Eq. (E2) writes `τ_j` as an
  unregularized `lim_{s → 0}` while line 835 notes that finite `s = 10⁻¹` is used numerically to
  avoid zero denominators on `λ_m^(ℓ) = λ_n^(ℓ)`. Because the diagonal terms contribute
  `∑_j τ_j(s) = ((N - 1) s)⁻¹`, both `∑_j τ_j(s)` and `h_ℓ(s)` diverge to `+∞` as `s → 0⁺`,
  and on the 3-node star network `τ₁(s) / τ₀(s) → 5 / 8 = 0.625` (rather than `≈ 0.6502` at
  `s = 1 / 10`) while `c_qw(1) / c_qw(0) → 1` (rather than `17 / 19 ≈ 0.9`). See
  `tendsto_sum_qwBetweenness_nhdsWithin_zero`, `tendsto_qwMeanFirstPassageTime_nhdsWithin_zero`,
  `tendsto_qwBetweenness_threeNodeStar_ratio_nhdsWithin_zero`, and
  `tendsto_qwCloseness_threeNodeStar_ratio_nhdsWithin_zero`.
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators ComplexConjugate Matrix

public section

section ThreeNodeStarNetwork

/-- Hermitian complex weight matrix `W` of the 3-node star network (Eq. (29)). -/
noncomputable def threeNodeStarWeight (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 1 => Complex.exp (Complex.I * (φ : ℂ))
    | 0, 2 => Complex.exp (Complex.I * (φ : ℂ))
    | 1, 0 => Complex.exp (-Complex.I * (φ : ℂ))
    | 2, 0 => Complex.exp (-Complex.I * (φ : ℂ))
    | _, _ => 0

theorem threeNodeStarWeight_def (φ : ℝ) :
    threeNodeStarWeight φ =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 1 => Complex.exp (Complex.I * (φ : ℂ))
        | 0, 2 => Complex.exp (Complex.I * (φ : ℂ))
        | 1, 0 => Complex.exp (-Complex.I * (φ : ℂ))
        | 2, 0 => Complex.exp (-Complex.I * (φ : ℂ))
        | _, _ => 0 := by
  unfold threeNodeStarWeight; rfl

@[simp]
theorem threeNodeStarWeight_apply (φ : ℝ) (i j : Fin 3) :
    threeNodeStarWeight φ i j =
      match i.1, j.1 with
      | 0, 1 => Complex.exp (Complex.I * (φ : ℂ))
      | 0, 2 => Complex.exp (Complex.I * (φ : ℂ))
      | 1, 0 => Complex.exp (-Complex.I * (φ : ℂ))
      | 2, 0 => Complex.exp (-Complex.I * (φ : ℂ))
      | _, _ => 0 := by
  unfold threeNodeStarWeight; rfl

/-- `threeNodeStarWeight φ` is Hermitian for every phase `φ : ℝ`. -/
theorem threeNodeStarWeight_isHermitian (φ : ℝ) :
    (threeNodeStarWeight φ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, ← Complex.exp_conj, Complex.conj_ofReal]

/-- The CTQW Hamiltonian `H_q = -threeNodeStarWeight φ` is Hermitian for every `φ : ℝ`. -/
theorem quantumWalkHamiltonian_threeNodeStar_isHermitian (φ : ℝ) :
    (quantumWalkHamiltonian (threeNodeStarWeight φ)).IsHermitian := by
  rw [quantumWalkHamiltonian_def]
  exact (threeNodeStarWeight_isHermitian φ).neg

private lemma parseval_eigbasis {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (ψ₀ : V → ℂ) :
    ∑ m : V, Complex.normSq (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) =
      ∑ k : V, Complex.normSq (ψ₀ k) := by
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 ψ₀
  have hp : ‖hH.eigenvectorBasis.repr v‖ ^ 2 = ‖v‖ ^ 2 :=
    congrArg (fun x : ℝ ↦ x ^ 2) (hH.eigenvectorBasis.repr.norm_map v)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hp
  have hrepr : ∀ m : V,
      ‖hH.eigenvectorBasis.repr v m‖ ^ 2 =
        Complex.normSq (∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) := fun m ↦ by
    rw [hH.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Complex.normSq_eq_norm_sq]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp_rw [hrepr] at hp
  rw [hp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.normSq_eq_norm_sq]

private lemma exp_pos_mul_neg (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have hz : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
  rw [hz, Complex.exp_zero]

private lemma threeNodeStar_eigvec_structure {φ : ℝ} {μ : ℝ} {v : Fin 3 → ℂ}
    (heig : quantumWalkHamiltonian (threeNodeStarWeight φ) *ᵥ v = (μ : ℂ) • v)
    (hnorm : ∑ k : Fin 3, Complex.normSq (v k) = 1) :
    (μ = 0 ∧ v 0 = 0 ∧ v 1 + v 2 = 0) ∨
      (μ ^ 2 = 2 ∧
        v 1 = -Complex.exp (-Complex.I * (φ : ℂ)) * v 0 / (μ : ℂ) ∧
        v 2 = -Complex.exp (-Complex.I * (φ : ℂ)) * v 0 / (μ : ℂ) ∧
        Complex.normSq (v 0) = 1 / 2 ∧
        Complex.normSq (v 1) = 1 / 4 ∧
        Complex.normSq (v 2) = 1 / 4) := by
  have hr0 := congrFun heig 0
  have hr1 := congrFun heig 1
  have hr2 := congrFun heig 2
  simp only [quantumWalkHamiltonian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.neg_apply, threeNodeStarWeight_apply, Pi.smul_apply, smul_eq_mul, neg_zero, zero_mul,
    zero_add, add_zero] at hr0 hr1 hr2
  by_cases hμ : μ = 0
  · subst hμ
    simp only [Complex.ofReal_zero, zero_mul] at hr0 hr1 hr2
    have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hr1 :
        Complex.exp (-Complex.I * (φ : ℂ)) * v 0 = 0)).resolve_left (Complex.exp_ne_zero _)
    have hv12 : v 1 + v 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hr0 :
        Complex.exp (Complex.I * (φ : ℂ)) * (v 1 + v 2) = 0)).resolve_left
        (Complex.exp_ne_zero _)
    exact Or.inl ⟨rfl, hv0, hv12⟩
  · right
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    have hv1 : v 1 = -Complex.exp (-Complex.I * (φ : ℂ)) * v 0 / (μ : ℂ) := by
      rw [eq_div_iff hμC, mul_comm]; linear_combination hr1.symm
    have hv2 : v 2 = -Complex.exp (-Complex.I * (φ : ℂ)) * v 0 / (μ : ℂ) := by
      rw [eq_div_iff hμC, mul_comm]; linear_combination hr2.symm
    have hv0_ne : v 0 ≠ 0 := by
      intro hv0; rw [hv0, mul_zero, zero_div] at hv1 hv2
      simp [Fin.sum_univ_three, hv0, hv1, hv2] at hnorm
    have hμsq : μ ^ 2 = 2 := by
      have hmul : (μ : ℂ) * (v 1 + v 2) = -2 * Complex.exp (-Complex.I * (φ : ℂ)) * v 0 := by
        linear_combination hr1.symm + hr2.symm
      have h0mul : -Complex.exp (Complex.I * (φ : ℂ)) * ((μ : ℂ) * (v 1 + v 2)) =
          (μ : ℂ) ^ 2 * v 0 := by
        linear_combination (μ : ℂ) * hr0
      rw [hmul] at h0mul
      have h0' : 2 * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
          v 0 = (μ : ℂ) ^ 2 * v 0 := by linear_combination h0mul
      rw [exp_pos_mul_neg, mul_one] at h0'
      have h0'' : ((2 : ℂ) - (μ : ℂ) ^ 2) * v 0 = 0 := by linear_combination h0'
      have h0''' : (2 : ℂ) - (μ : ℂ) ^ 2 = 0 := (mul_eq_zero.mp h0'').resolve_right hv0_ne
      have hR : (2 : ℝ) - μ ^ 2 = 0 := by exact_mod_cast h0'''
      linarith
    have hnorm_exp : Complex.normSq (Complex.exp (-Complex.I * (φ : ℂ))) = 1 := by
      have harg : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hns1 : Complex.normSq (v 1) = Complex.normSq (v 0) / 2 := by
      rw [hv1, Complex.normSq_div, neg_mul, Complex.normSq_neg, Complex.normSq_mul, hnorm_exp,
        one_mul, Complex.normSq_ofReal, ← sq, hμsq]
    have hns2 : Complex.normSq (v 2) = Complex.normSq (v 0) / 2 := by
      rw [hv2, neg_mul, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_mul, hnorm_exp,
        one_mul, Complex.normSq_ofReal, ← sq, hμsq]
    simp only [Fin.sum_univ_three] at hnorm
    have hns0 : Complex.normSq (v 0) = 1 / 2 := by linarith
    refine ⟨hμsq, hv1, hv2, hns0, ?_, ?_⟩ <;> linarith

private lemma threeNodeStar_eigbasis_normSq (φ : ℝ) (m : Fin 3) :
    ∑ k : Fin 3,
      Complex.normSq (((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp
        k) = 1 := by
  have hn := (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis.orthonormal.1 m
  have hn2 :
      ‖(quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m‖ ^ 2 = 1 := by
    rw [hn, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hn2
  simpa [Complex.normSq_eq_norm_sq] using hn2

private lemma threeNodeStar_eigbasis_structure (φ : ℝ) (m : Fin 3) :
    ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m = 0 ∧
      ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 0 = 0 ∧
      ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 1 +
        ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 2 = 0) ∨
      ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m ^ 2 = 2 ∧
        ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 1 =
          -Complex.exp (-Complex.I * (φ : ℂ)) *
            ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 0 /
            ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m : ℂ) ∧
        ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 2 =
          -Complex.exp (-Complex.I * (φ : ℂ)) *
            ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 0 /
            ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m : ℂ) ∧
        Complex.normSq
          (((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 0) =
          1 / 2 ∧
        Complex.normSq
          (((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 1) =
          1 / 4 ∧
        Complex.normSq
          (((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvectorBasis m).ofLp 2) =
          1 / 4) := by
  refine threeNodeStar_eigvec_structure ?_ (threeNodeStar_eigbasis_normSq φ m)
  ext k
  simpa [Complex.real_smul] using
    congrFun ((quantumWalkHamiltonian_threeNodeStar_isHermitian φ).mulVec_eigenvectorBasis m) k

private lemma threeNodeStar_eigenvalues_injective (φ : ℝ) :
    Function.Injective (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues := by
  let hH := quantumWalkHamiltonian_threeNodeStar_isHermitian φ
  intro m n hmn
  by_contra hne
  have horth : inner ℂ (hH.eigenvectorBasis m) (hH.eigenvectorBasis n) = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hne
  rw [PiLp.inner_apply, Fin.sum_univ_three] at horth
  simp only [RCLike.inner_apply, starRingEnd_apply] at horth
  rcases threeNodeStar_eigbasis_structure φ m with
      ⟨hm0, hvm0, hvm12⟩ | ⟨hm2, hvm1, hvm2, hnsm0, _, _⟩
  · rcases threeNodeStar_eigbasis_structure φ n with
        ⟨_, hvn0, hvn12⟩ | ⟨hn2, _, _, _, _, _⟩
    · have hvm2' : (hH.eigenvectorBasis m).ofLp 2 = -(hH.eigenvectorBasis m).ofLp 1 := by
        linear_combination hvm12
      have hvn2' : (hH.eigenvectorBasis n).ofLp 2 = -(hH.eigenvectorBasis n).ofLp 1 := by
        linear_combination hvn12
      rw [hvm0, hvn0, hvm2', hvn2'] at horth
      simp only [star_zero, mul_zero, zero_add, star_neg, neg_mul, mul_neg, neg_neg] at horth
      have hprod :
          (hH.eigenvectorBasis n).ofLp 1 * star ((hH.eigenvectorBasis m).ofLp 1) = 0 := by
        linear_combination (1 / 2 : ℂ) * horth
      rcases mul_eq_zero.mp hprod with hn1 | hm1
      · have hnorm := threeNodeStar_eigbasis_normSq φ n
        have hn2 : (hH.eigenvectorBasis n).ofLp 2 = 0 := by rw [hvn2', hn1, neg_zero]
        simp [Fin.sum_univ_three, hvn0, hn1, hn2] at hnorm
      · have hnorm := threeNodeStar_eigbasis_normSq φ m
        have hm1' : (hH.eigenvectorBasis m).ofLp 1 = 0 := star_eq_zero.mp hm1
        have hm2 : (hH.eigenvectorBasis m).ofLp 2 = 0 := by rw [hvm2', hm1', neg_zero]
        simp [Fin.sum_univ_three, hvm0, hm1', hm2] at hnorm
    · rw [← hmn, hm0] at hn2; norm_num at hn2
  · rcases threeNodeStar_eigbasis_structure φ n with
        ⟨hn0, _, _⟩ | ⟨_, hvn1, hvn2, hnsn0, _, _⟩
    · rw [hn0] at hmn; rw [hmn] at hm2; norm_num at hm2
    · rw [hvm1, hvm2, hvn1, hvn2, ← hmn] at horth
      have hμne : hH.eigenvalues m ≠ 0 := by intro hz; rw [hz] at hm2; norm_num at hm2
      have hμC : (hH.eigenvalues m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμne
      have hexp_star :
          star (Complex.exp (-Complex.I * (φ : ℂ))) = Complex.exp (Complex.I * (φ : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
      have hexp_prod :
          Complex.exp (-Complex.I * (φ : ℂ)) * star (Complex.exp (-Complex.I * (φ : ℂ))) = 1 := by
        rw [hexp_star, mul_comm, exp_pos_mul_neg]
      have hstarμ : star (hH.eigenvalues m : ℂ) = (hH.eigenvalues m : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsq : (hH.eigenvalues m : ℂ) ^ 2 = 2 := by exact_mod_cast hm2
      have horth' :
          (2 : ℂ) * ((hH.eigenvectorBasis n).ofLp 0 * star ((hH.eigenvectorBasis m).ofLp 0)) =
            0 := by
        calc
          (2 : ℂ) * ((hH.eigenvectorBasis n).ofLp 0 * star ((hH.eigenvectorBasis m).ofLp 0))
            = ((hH.eigenvectorBasis n).ofLp 0 * star ((hH.eigenvectorBasis m).ofLp 0)) *
                (1 + 2 * (Complex.exp (-Complex.I * (φ : ℂ)) *
                  star (Complex.exp (-Complex.I * (φ : ℂ)))) /
                  ((hH.eigenvalues m : ℂ) ^ 2)) := by
              rw [hexp_prod, hsq]; ring
          _ = (hH.eigenvectorBasis n).ofLp 0 * star ((hH.eigenvectorBasis m).ofLp 0) +
                -Complex.exp (-Complex.I * (φ : ℂ)) * (hH.eigenvectorBasis n).ofLp 0 /
                  (hH.eigenvalues m : ℂ) *
                  star (-Complex.exp (-Complex.I * (φ : ℂ)) * (hH.eigenvectorBasis m).ofLp 0 /
                    (hH.eigenvalues m : ℂ)) +
                -Complex.exp (-Complex.I * (φ : ℂ)) * (hH.eigenvectorBasis n).ofLp 0 /
                  (hH.eigenvalues m : ℂ) *
                  star (-Complex.exp (-Complex.I * (φ : ℂ)) * (hH.eigenvectorBasis m).ofLp 0 /
                    (hH.eigenvalues m : ℂ)) := by
              simp only [star_div₀, star_mul', star_neg, hstarμ]
              field_simp [hμC]
              ring
          _ = 0 := horth
      rcases mul_eq_zero.mp horth' with h2 | hprod
      · norm_num at h2
      · rcases mul_eq_zero.mp hprod with hn0 | hm0
        · rw [hn0, Complex.normSq_zero] at hnsn0; norm_num at hnsn0
        · rw [star_eq_zero.mp hm0, Complex.normSq_zero] at hnsm0; norm_num at hnsm0

/-- Exact CTQW infinite-time occupation centrality `π = (1/2, 1/4, 1/4)` for the 3-node star
network with uniform initial state `|ψ(0)⟩ = (1, 1, 1)^T / √3` and any phase `φ : ℝ`
(Section VII, Eq. (29)). -/
theorem quantumOccupationProb_threeNodeStar (φ : ℝ) (j : Fin 3) :
    quantumOccupationProb (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
      (fun _ : Fin 3 ↦ ((Real.sqrt 3)⁻¹ : ℝ)) j =
      match j.1 with
      | 0 => 1 / 2
      | _ => 1 / 4 := by
  let hH := quantumWalkHamiltonian_threeNodeStar_isHermitian φ
  let ψ₀ : Fin 3 → ℂ := fun _ ↦ ((Real.sqrt 3)⁻¹ : ℝ)
  rw [quantumOccupationProb_def]
  have hinj := threeNodeStar_eigenvalues_injective φ
  have hdiag :
      (∑ m : Fin 3, ∑ n : Fin 3,
        if hH.eigenvalues m = hH.eigenvalues n then
          ((∑ k : Fin 3, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
            star (∑ k : Fin 3, star ((hH.eigenvectorBasis n).ofLp k) * ψ₀ k) *
            (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis n).ofLp j)).re
        else 0) =
      ∑ m : Fin 3,
        Complex.normSq (∑ k : Fin 3, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
          Complex.normSq ((hH.eigenvectorBasis m).ofLp j) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      set c := ∑ k : Fin 3, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k
      have h1 : c * star c = (Complex.normSq c : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have h2 : (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis m).ofLp j) =
          (Complex.normSq ((hH.eigenvectorBasis m).ofLp j) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hprod : c * star c * (hH.eigenvectorBasis m).ofLp j *
          star ((hH.eigenvectorBasis m).ofLp j) =
          ((Complex.normSq c * Complex.normSq ((hH.eigenvectorBasis m).ofLp j) : ℝ) : ℂ) := by
        calc
          c * star c * (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis m).ofLp j)
            = (c * star c) *
                ((hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis m).ofLp j)) := by
              ring
          _ = (Complex.normSq c : ℂ) *
                (Complex.normSq ((hH.eigenvectorBasis m).ofLp j) : ℂ) := by rw [h1, h2]
          _ = _ := by push_cast; rfl
      rw [hprod, Complex.ofReal_re]
    · intro n _ hnm
      rw [ite_eq_right_iff]; exact fun heq ↦ absurd (hinj heq).symm hnm
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hdiag]
  let target : ℝ := match j.1 with | 0 => 1 / 2 | _ => 1 / 4
  have hterm :
      ∀ m : Fin 3,
        Complex.normSq (∑ k : Fin 3, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
          Complex.normSq ((hH.eigenvectorBasis m).ofLp j) =
        Complex.normSq (∑ k : Fin 3, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) * target := by
    intro m
    rcases threeNodeStar_eigbasis_structure φ m with
        ⟨_, hvm0, hvm12⟩ | ⟨_, _, _, hns0, hns1, hns2⟩
    · have hover : (∑ k : Fin 3, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) = 0 := by
        simp only [ψ₀, Fin.sum_univ_three, hvm0, star_zero, zero_mul, zero_add]
        have h12 :
            star ((hH.eigenvectorBasis m).ofLp 1) + star ((hH.eigenvectorBasis m).ofLp 2) = 0 := by
          rw [← star_add, hvm12, star_zero]
        calc
          star ((hH.eigenvectorBasis m).ofLp 1) * ((Real.sqrt 3)⁻¹ : ℝ) +
              star ((hH.eigenvectorBasis m).ofLp 2) * ((Real.sqrt 3)⁻¹ : ℝ)
            = (star ((hH.eigenvectorBasis m).ofLp 1) +
                star ((hH.eigenvectorBasis m).ofLp 2)) * ((Real.sqrt 3)⁻¹ : ℝ) := by ring
          _ = 0 := by rw [h12, zero_mul]
      rw [hover, Complex.normSq_zero, zero_mul, zero_mul]
    · congr 1
      fin_cases j <;> simp [target, hns0, hns1, hns2]
  simp_rw [hterm, ← Finset.sum_mul]
  have hparseval :
      (∑ m : Fin 3,
        Complex.normSq (∑ k : Fin 3, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k)) = 1 := by
    rw [parseval_eigbasis hH ψ₀, Fin.sum_univ_three]
    simp only [ψ₀, Complex.normSq_ofReal, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hparseval, one_mul]

end ThreeNodeStarNetwork

section QuantumRandomWalkCentralities

variable {V : Type*}

private lemma re_div_add_I_mul (z : ℂ) (s δ : ℝ) :
    (z / ((s : ℂ) + Complex.I * (δ : ℂ))).re =
      (s * z.re + δ * z.im) / (s ^ 2 + δ ^ 2) := by
  by_cases hs : s = 0 ∧ δ = 0
  · simp [hs.1, hs.2]
  · have hne : ((s : ℂ) + Complex.I * (δ : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add, Complex.zero_re, Complex.zero_im] at hre him
      exact hs ⟨hre, him⟩
    rw [Complex.div_re]
    have hns : Complex.normSq ((s : ℂ) + Complex.I * (δ : ℂ)) = s ^ 2 + δ ^ 2 := by
      rw [Complex.normSq_apply]; simp [sq]
    rw [hns]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul]
    ring

/-- Real-plus-imaginary spectral decomposition of regularized quantum random-walk betweenness
`τ_j(s)` (Appendix E, Eq. (E2)). -/
theorem qwBetweenness_eq_real_im_sum [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (j : V) :
    qwBetweenness H hHerm s j =
      let N : ℝ := Fintype.card V
      let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
      (1 / (N * (N - 1))) *
        ∑ l : V, ∑ m : V, ∑ n : V,
          let e := (hHerm l).eigenvectorBasis
          let lam := (hHerm l).eigenvalues
          let z :=
            (∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
              star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
              (e m).ofLp j * star ((e n).ofLp j)
          (s * z.re + (lam m - lam n) * z.im) / (s ^ 2 + (lam m - lam n) ^ 2) := by
  rw [qwBetweenness_def]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiff :
      (((hHerm l).eigenvalues m : ℂ) - ((hHerm l).eigenvalues n : ℂ)) =
        (((hHerm l).eigenvalues m - (hHerm l).eigenvalues n : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hdiff, re_div_add_I_mul]

private lemma im_div_add_I_mul (z : ℂ) (s δ : ℝ) :
    (z / ((s : ℂ) + Complex.I * (δ : ℂ))).im =
      (s * z.im - δ * z.re) / (s ^ 2 + δ ^ 2) := by
  by_cases hs : s = 0 ∧ δ = 0
  · simp [hs.1, hs.2]
  · rw [Complex.div_im]
    have hns : Complex.normSq ((s : ℂ) + Complex.I * (δ : ℂ)) = s ^ 2 + δ ^ 2 := by
      rw [Complex.normSq_apply]; simp [sq]
    rw [hns]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul]
    ring

/-- Vanishing of the imaginary part of the complex spectral double sum in Appendix E, Eq. (E2)
by antisymmetry under swapping eigenmode indices `(m, n) ↦ (n, m)`. -/
theorem im_sum_qwBetweenness_eq_zero [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (j l : V) :
    let N : ℝ := Fintype.card V
    let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
    let e := (hHerm l).eigenvectorBasis
    let lam := (hHerm l).eigenvalues
    (∑ m : V, ∑ n : V,
      (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ))))).im = 0 := by
  dsimp only
  let e := (hHerm l).eigenvectorBasis
  let lam := (hHerm l).eigenvalues
  let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℝ)
  let z : V → V → ℂ := fun m n ↦
    (∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
      star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
      (e m).ofLp j * star ((e n).ofLp j)
  have hconj : ∀ m n : V, z n m = star (z m n) := fun m n ↦ by
    simp only [z, star_mul', star_star]; ring
  rw [Complex.im_sum]
  have him :
      (∑ m : V, (∑ n : V,
        z m n / ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).im) =
      ∑ m : V, ∑ n : V,
        (s * (z m n).im - (lam m - lam n) * (z m n).re) / (s ^ 2 + (lam m - lam n) ^ 2) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hdiff : ((lam m : ℂ) - (lam n : ℂ)) = ((lam m - lam n : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiff, im_div_add_I_mul]
  rw [him]
  have hswap :
      (∑ m : V, ∑ n : V,
        (s * (z m n).im - (lam m - lam n) * (z m n).re) / (s ^ 2 + (lam m - lam n) ^ 2)) =
      -(∑ m : V, ∑ n : V,
        (s * (z m n).im - (lam m - lam n) * (z m n).re) / (s ^ 2 + (lam m - lam n) ^ 2)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hconj m n, Complex.star_def, Complex.conj_re, Complex.conj_im]
    have hsq : (lam n - lam m) ^ 2 = (lam m - lam n) ^ 2 := by ring
    rw [hsq]; ring
  linarith

/-- Equivalence between `qwBetweenness` and the unprojected complex spectral sum of
Appendix E, Eq. (E2), whose imaginary part vanishes identically. -/
theorem qwBetweenness_eq_complex_sum [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (j : V) :
    let N : ℝ := Fintype.card V
    let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
    (qwBetweenness H hHerm s j : ℂ) =
      (1 / ((N * (N - 1) : ℝ) : ℂ)) *
        ∑ l : V, ∑ m : V, ∑ n : V,
          let e := (hHerm l).eigenvectorBasis
          let lam := (hHerm l).eigenvalues
          ((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
            star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
            (e m).ofLp j * star ((e n).ofLp j)) /
            ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ))) := by
  rw [qwBetweenness_def]
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have him := im_sum_qwBetweenness_eq_zero H hHerm s j l
  dsimp only at him
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.re_sum]
  · rw [Complex.ofReal_im, him]

/-- Inner node sum of the absorbing-Hamiltonian resolvent expression in Appendix E,
Eqs. (E2)–(E4): `∑_j (τ_ℓ)_j = s⁻¹` for every `s ≠ 0` and nonempty `V`. -/
theorem inner_sum_qwBetweenness_eq [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (hs : s ≠ 0) (hcard : 1 ≤ Fintype.card V) (l : V) :
    let N : ℝ := Fintype.card V
    let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
    (∑ j : V, ∑ m : V, ∑ n : V,
      let e := (hHerm l).eigenvectorBasis
      let lam := (hHerm l).eigenvalues
      (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) = s⁻¹ := by
  dsimp only
  let N : ℝ := Fintype.card V
  let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
  let e := (hHerm l).eigenvectorBasis
  let lam := (hHerm l).eigenvalues
  have hNpos : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hswap1 :
      (∑ j : V, ∑ m : V, ∑ n : V,
        (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
          star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
          (e m).ofLp j * star ((e n).ofLp j)) /
          ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) =
      ∑ m : V, ∑ n : V,
        (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
          star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
          (∑ j : V, (e m).ofLp j * star ((e n).ofLp j))) /
          ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.re_sum, ← Finset.sum_div, Finset.mul_sum]
    exact congrArg Complex.re (congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ by ring))
  rw [hswap1]
  have horth_sum :
      ∀ m n : V, (∑ j : V, (e m).ofLp j * star ((e n).ofLp j)) = if m = n then 1 else 0 := by
    intro m n
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hn2 : ‖e m‖ ^ 2 = 1 := by rw [e.orthonormal.1 m, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn2
      apply Complex.ext
      · simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
        exact hn2
      · simp [Complex.mul_conj]
    · simp only [hmn, ↓reduceIte]
      have ho : inner ℂ (e n) (e m) = 0 := e.orthonormal.2 (Ne.symm hmn)
      rw [PiLp.inner_apply] at ho
      simpa [RCLike.inner_apply] using ho
  have hdiag :
      (∑ m : V, ∑ n : V,
        (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
          star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
          (∑ j : V, (e m).ofLp j * star ((e n).ofLp j))) /
          ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) =
      (∑ m : V, Complex.normSq (∑ k : V, star ((e m).ofLp k) * ψ₀ k)) * s⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp only [horth_sum m m, ↓reduceIte, mul_one, sub_self, mul_zero, add_zero]
      have hprod :
          (∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
            star (∑ k : V, star ((e m).ofLp k) * ψ₀ k) =
            (Complex.normSq (∑ k : V, star ((e m).ofLp k) * ψ₀ k) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hprod]
      have hdiv :
          ((Complex.normSq (∑ k : V, star ((e m).ofLp k) * ψ₀ k) : ℂ) / (s : ℂ)).re =
            Complex.normSq (∑ k : V, star ((e m).ofLp k) * ψ₀ k) / s := by
        simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
        field_simp [hs]
        ring
      rw [hdiv, div_eq_mul_inv]
    · intro n _ hnm
      have h0 : (∑ j : V, (e m).ofLp j * star ((e n).ofLp j)) = 0 := by
        rw [horth_sum m n]; simp [Ne.symm hnm]
      rw [h0]; simp
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hdiag, parseval_eigbasis (hHerm l) ψ₀]
  have hnorm_psi : ∑ k : V, Complex.normSq (ψ₀ k) = 1 := by
    have hsq : ∀ k : V, Complex.normSq (ψ₀ k) = N⁻¹ := fun _ ↦ by
      simp [ψ₀, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hNpos.le]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hNpos.ne'
  rw [hnorm_psi, one_mul]

/-- Exact sum rule `∑_j τ_j(s) = ((N - 1) s)⁻¹` for regularized quantum random-walk
betweenness centrality (Appendix E, Eq. (E2)). -/
theorem sum_qwBetweenness [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (hs : s ≠ 0) (hcard : 2 ≤ Fintype.card V) :
    ∑ j : V, qwBetweenness H hHerm s j = 1 / (((Fintype.card V : ℝ) - 1) * s) := by
  have hNne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [qwBetweenness_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      ∀ l : V,
        (∑ j : V, ∑ m : V, ∑ n : V,
          let e := (hHerm l).eigenvectorBasis
          let lam := (hHerm l).eigenvalues
          let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℝ)
          (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
            star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
            (e m).ofLp j * star ((e n).ofLp j)) /
            ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) = s⁻¹ :=
    fun l ↦ inner_sum_qwBetweenness_eq H hHerm s hs (by omega) l
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hNne, hs]

/-- Simplified closed form `h_ℓ(s) = ((N - 1) s)⁻¹ + N⁻¹ π_ℓ⁻¹` of the quantum random-walk
mean first-passage time (Appendix E, Eq. (E4)). -/
theorem qwMeanFirstPassageTime_eq [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hH : H.IsHermitian)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (hs : s ≠ 0) (hcard : 2 ≤ Fintype.card V) (l : V) :
    qwMeanFirstPassageTime H hH hHerm s l =
      1 / (((Fintype.card V : ℝ) - 1) * s) +
        (1 / (Fintype.card V : ℝ)) *
          (quantumOccupationProb hH
            (fun _ : V ↦ ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℝ)) l)⁻¹ := by
  have hN1 : (Fintype.card V : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 1))
  rw [qwMeanFirstPassageTime_def]
  dsimp only
  rw [inner_sum_qwBetweenness_eq H hHerm s hs (by omega) l]
  field_simp [hN1, hs]

/-- Exact quantum random-walk mean first-passage time `h_0(s) = (2 s)⁻¹ + 2 / 3` of hub node `0`
in the 3-node star network (Section VII, Eq. (29)). -/
theorem qwMeanFirstPassageTime_threeNodeStar_zero (φ s : ℝ) (hs : s ≠ 0) :
    qwMeanFirstPassageTime
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 0 =
      1 / (2 * s) + 2 / 3 := by
  rw [qwMeanFirstPassageTime_eq _ _ _ s hs (by decide)]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcard, quantumOccupationProb_threeNodeStar]
  norm_num

/-- Exact quantum random-walk mean first-passage time `h_1(s) = (2 s)⁻¹ + 4 / 3` of leaf node `1`
in the 3-node star network (Section VII, Eq. (29)). -/
theorem qwMeanFirstPassageTime_threeNodeStar_one (φ s : ℝ) (hs : s ≠ 0) :
    qwMeanFirstPassageTime
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 =
      1 / (2 * s) + 4 / 3 := by
  rw [qwMeanFirstPassageTime_eq _ _ _ s hs (by decide)]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcard, quantumOccupationProb_threeNodeStar]
  norm_num

/-- Exact quantum random-walk mean first-passage time `h_2(s) = (2 s)⁻¹ + 4 / 3` of leaf node `2`
in the 3-node star network (Section VII, Eq. (29)). -/
theorem qwMeanFirstPassageTime_threeNodeStar_two (φ s : ℝ) (hs : s ≠ 0) :
    qwMeanFirstPassageTime
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 2 =
      1 / (2 * s) + 4 / 3 := by
  rw [qwMeanFirstPassageTime_eq _ _ _ s hs (by decide)]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcard, quantumOccupationProb_threeNodeStar]
  norm_num

/-- Quantum random-walk closeness centrality preserves the geodesic node ranking
`c_qw(1) = c_qw(2) < c_qw(0)` on the 3-node star network for every `s > 0` and every `φ : ℝ`
(Section VII, Eq. (29)). -/
theorem qwCloseness_threeNodeStar_ranking (φ s : ℝ) (hs : 0 < s) :
    qwCloseness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 =
      qwCloseness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 2 ∧
    qwCloseness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 <
      qwCloseness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 0 := by
  rw [qwCloseness_def, qwCloseness_def, qwCloseness_def,
    qwMeanFirstPassageTime_threeNodeStar_zero φ s hs.ne',
    qwMeanFirstPassageTime_threeNodeStar_one φ s hs.ne',
    qwMeanFirstPassageTime_threeNodeStar_two φ s hs.ne']
  exact ⟨rfl, inv_strictAnti₀ (by positivity) (by linarith)⟩

/-- At `s = 1 / 10`, normalized quantum random-walk closeness centralities of the 3-node star
network equal `(1, 17/19, 17/19)` (Section VII, `1, 0.9, 0.9` to two significant digits). -/
theorem qwCloseness_threeNodeStar_normalized_at_tenth (φ : ℝ) :
    let c := qwCloseness
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) (1 / 10)
    c 0 / c 0 = 1 ∧ c 1 / c 0 = 17 / 19 ∧ c 2 / c 0 = 17 / 19 := by
  dsimp only
  rw [qwCloseness_def, qwCloseness_def, qwCloseness_def,
    qwMeanFirstPassageTime_threeNodeStar_zero φ (1 / 10) (by norm_num),
    qwMeanFirstPassageTime_threeNodeStar_one φ (1 / 10) (by norm_num),
    qwMeanFirstPassageTime_threeNodeStar_two φ (1 / 10) (by norm_num)]
  norm_num

/-- Absorbing on hub `0` and Hermitianizing from the lower triangle yields the zero matrix. -/
theorem hermitianizedAbsorbingHam_threeNodeStar_zero (φ : ℝ) :
    hermitianizedAbsorbingHam (quantumWalkHamiltonian (threeNodeStarWeight φ)) 0 = 0 := by
  ext i j
  rw [hermitianizedAbsorbingHam_def]
  fin_cases i <;> fin_cases j <;>
    simp [absorbingQuantumHam_apply, quantumWalkHamiltonian_apply, threeNodeStarWeight_apply,
      Fin.lt_def]

/-- Absorbing on leaf `1` leaves the lower triangle unchanged, so Hermitianization recovers `H`. -/
theorem hermitianizedAbsorbingHam_threeNodeStar_one (φ : ℝ) :
    hermitianizedAbsorbingHam (quantumWalkHamiltonian (threeNodeStarWeight φ)) 1 =
      quantumWalkHamiltonian (threeNodeStarWeight φ) := by
  ext i j
  rw [hermitianizedAbsorbingHam_def]
  fin_cases i <;> fin_cases j <;>
    simp [absorbingQuantumHam_apply, quantumWalkHamiltonian_apply, threeNodeStarWeight_apply,
      Fin.lt_def, ← Complex.exp_conj, Complex.conj_ofReal]

/-- Absorbing on leaf `2` leaves the lower triangle unchanged, so Hermitianization recovers `H`. -/
theorem hermitianizedAbsorbingHam_threeNodeStar_two (φ : ℝ) :
    hermitianizedAbsorbingHam (quantumWalkHamiltonian (threeNodeStarWeight φ)) 2 =
      quantumWalkHamiltonian (threeNodeStarWeight φ) := by
  ext i j
  rw [hermitianizedAbsorbingHam_def]
  fin_cases i <;> fin_cases j <;>
    simp [absorbingQuantumHam_apply, quantumWalkHamiltonian_apply, threeNodeStarWeight_apply,
      Fin.lt_def, ← Complex.exp_conj, Complex.conj_ofReal]

private lemma qw_inner_sum_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ₀ : V → ℂ) (s : ℝ) (j : V) :
    (∑ m : V, ∑ n : V,
      let e := hA.eigenvectorBasis; let lam := hA.eigenvalues
      (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) =
    (∑ m : V, ∑ n : V,
      let e := hB.eigenvectorBasis; let lam := hB.eigenvalues
      (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) := by
  subst hAB; rfl

/-- For the zero absorbing Hamiltonian at hub `l = 0`, the double eigenmode sum equals `(3 s)⁻¹`
at every node `j : Fin 3`. -/
theorem qwBetweenness_threeNodeStar_l0_sum
    (h0 : (0 : Matrix (Fin 3) (Fin 3) ℂ).IsHermitian)
    {s : ℝ} (hs : s ≠ 0) (j : Fin 3) :
    let ψ₀ : Fin 3 → ℂ := fun _ ↦ ((Real.sqrt 3)⁻¹ : ℝ)
    (∑ m : Fin 3, ∑ n : Fin 3,
      let e := h0.eigenvectorBasis
      let lam := h0.eigenvalues
      (((∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : Fin 3, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) = 1 / (3 * s) := by
  intro ψ₀
  let e := h0.eigenvectorBasis
  have hlam : ∀ m : Fin 3, h0.eigenvalues m = 0 := fun m ↦ by rw [h0.eigenvalues_eq m]; simp
  dsimp only
  simp_rw [hlam, sub_self, mul_zero, add_zero]
  let a : Fin 3 → ℂ := fun m ↦ (∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) * (e m).ofLp j
  have hfact :
      (∑ m : Fin 3, ∑ n : Fin 3,
        (((∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) *
          star (∑ k : Fin 3, star ((e n).ofLp k) * ψ₀ k) *
          (e m).ofLp j * star ((e n).ofLp j)) / (s : ℂ)).re) =
      (((∑ m : Fin 3, a m) * star (∑ n : Fin 3, a n)) / (s : ℂ)).re := by
    have hsum2 : ∀ m : Fin 3,
        (∑ n : Fin 3,
          ((∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) *
            star (∑ k : Fin 3, star ((e n).ofLp k) * ψ₀ k) *
            (e m).ofLp j * star ((e n).ofLp j)) / (s : ℂ)) =
        (a m * star (∑ n : Fin 3, a n)) / (s : ℂ) := fun m ↦ by
      rw [← Finset.sum_div, star_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [a, star_mul']; ring
    simp_rw [← Complex.re_sum, hsum2, ← Finset.sum_div, ← Finset.sum_mul]
  have hcomp : ∑ m : Fin 3, a m = ψ₀ j := by
    let x : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ψ₀
    have hrep := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp j) (e.sum_repr x)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hrep
    have hterm : ∀ m : Fin 3, e.repr x m * (e m).ofLp j = a m := fun m ↦ by
      rw [e.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [a]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hrep' : (∑ m : Fin 3, e.repr x m * (e m).ofLp j) = ψ₀ j := by
      simpa using hrep
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m] at hrep'
    exact hrep'
  rw [hfact, hcomp]
  have hsq : ψ₀ j * star (ψ₀ j) = ((1 / 3 : ℝ) : ℂ) := by
    dsimp [ψ₀]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hsq]
  have hre : ((((1 / 3 : ℝ) : ℂ) / (s : ℂ))).re = (1 / 3 : ℝ) / s := by
    simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
    field_simp [hs]
    ring
  rw [hre]; field_simp [hs]

private lemma star_mode_w_zero {φ : ℝ} {m : Fin 3}
    (hm : (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m ^ 2 = 2) :
    let hH := quantumWalkHamiltonian_threeNodeStar_isHermitian φ
    let e := hH.eigenvectorBasis
    let lam := hH.eigenvalues
    let ψ₀ : Fin 3 → ℂ := fun _ ↦ ((Real.sqrt 3)⁻¹ : ℝ)
    (∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) * (e m).ofLp 0 =
      ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
        (1 - (lam m : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
  intro hH e lam ψ₀
  rcases threeNodeStar_eigbasis_structure φ m with
      ⟨hm0, _, _⟩ | ⟨_, hv1, hv2, hns0, _, _⟩
  · exfalso
    have h0 : (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m ^ 2 = 2 := hm
    rw [hm0] at h0; norm_num at h0
  · have hμne : (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m ≠ 0 := by
      intro h; rw [h] at hm; norm_num at hm
    have hμC : (lam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμne
    have hsqC : (lam m : ℂ) ^ 2 = 2 := by exact_mod_cast hm
    have hv0sq : (e m).ofLp 0 * star ((e m).ofLp 0) = (1 / 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, hns0]; norm_num
    have hexp_star : star (Complex.exp (-Complex.I * (φ : ℂ))) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    have hlam_star : star (lam m : ℂ) = (lam m : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hv1' : star ((e m).ofLp 1) =
        -Complex.exp (Complex.I * (φ : ℂ)) * star ((e m).ofLp 0) / (lam m : ℂ) := by
      dsimp only [e, lam]; rw [hv1, star_div₀, star_mul', star_neg, hexp_star, hlam_star]
    have hv2' : star ((e m).ofLp 2) =
        -Complex.exp (Complex.I * (φ : ℂ)) * star ((e m).ofLp 0) / (lam m : ℂ) := by
      dsimp only [e, lam]; rw [hv2, star_div₀, star_mul', star_neg, hexp_star, hlam_star]
    rw [Fin.sum_univ_three, hv1', hv2']
    dsimp only [ψ₀]
    simp only [Complex.ofReal_inv]
    calc
      (star ((e m).ofLp 0) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) +
        -Complex.exp (Complex.I * ↑φ) * star ((e m).ofLp 0) / ↑(lam m) *
          ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) +
        -Complex.exp (Complex.I * ↑φ) * star ((e m).ofLp 0) / ↑(lam m) *
          ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) * (e m).ofLp 0
        = ((e m).ofLp 0 * star ((e m).ofLp 0)) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
            (1 - 2 * Complex.exp (Complex.I * ↑φ) / ↑(lam m)) := by
          field_simp [hμC]; ring
      _ = (1 / 2 : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
            (1 - (lam m : ℂ) * Complex.exp (Complex.I * ↑φ)) := by
          rw [hv0sq]
          have h2 : (2 : ℂ) / (lam m : ℂ) = (lam m : ℂ) := by
            field_simp [hμC]; exact hsqC.symm
          rw [mul_div_right_comm, h2]
      _ = ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
            (1 - (lam m : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by push_cast; ring

private lemma star_mode_w_leaf {φ : ℝ} {m : Fin 3}
    (hm : (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m ^ 2 = 2)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) :
    let hH := quantumWalkHamiltonian_threeNodeStar_isHermitian φ
    let e := hH.eigenvectorBasis
    let lam := hH.eigenvalues
    let ψ₀ : Fin 3 → ℂ := fun _ ↦ ((Real.sqrt 3)⁻¹ : ℝ)
    (∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) * (e m).ofLp j =
      ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
        (1 - ((lam m : ℂ) / 2) * Complex.exp (-Complex.I * (φ : ℂ))) := by
  intro hH e lam ψ₀
  rcases threeNodeStar_eigbasis_structure φ m with
      ⟨hm0, _, _⟩ | ⟨_, hv1, hv2, _, _, _⟩
  · exfalso
    have h0 : (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m ^ 2 = 2 := hm
    rw [hm0] at h0; norm_num at h0
  · have hμne : (quantumWalkHamiltonian_threeNodeStar_isHermitian φ).eigenvalues m ≠ 0 := by
      intro h; rw [h] at hm; norm_num at hm
    have hμC : (lam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμne
    have hsqC : (lam m : ℂ) ^ 2 = 2 := by exact_mod_cast hm
    have hv0j : (e m).ofLp j =
        -Complex.exp (-Complex.I * (φ : ℂ)) * (e m).ofLp 0 / (lam m : ℂ) := by
      rcases hj with rfl | rfl
      · simpa [e, lam] using hv1
      · simpa [e, lam] using hv2
    have hrel :
        (∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) * (e m).ofLp j =
          ((∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) * (e m).ofLp 0) *
            (-Complex.exp (-Complex.I * (φ : ℂ)) / (lam m : ℂ)) := by rw [hv0j]; ring
    rw [hrel, star_mode_w_zero hm, mul_assoc]
    congr 1
    have hinv : (1 : ℂ) / (lam m : ℂ) = (lam m : ℂ) / 2 := by
      field_simp [hμC]; exact hsqC.symm
    calc
      (1 - (lam m : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (-Complex.exp (-Complex.I * (φ : ℂ)) / (lam m : ℂ))
        = (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) -
            (1 / (lam m : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) := by
          field_simp [hμC]; ring
      _ = 1 - ((lam m : ℂ) / 2) * Complex.exp (-Complex.I * (φ : ℂ)) := by
          rw [exp_pos_mul_neg, hinv]

private lemma star_spectrum_image (φ : ℝ) :
    let hH := quantumWalkHamiltonian_threeNodeStar_isHermitian φ
    ∃ m0 mPos mNeg : Fin 3,
      hH.eigenvalues m0 = 0 ∧ hH.eigenvalues mPos = Real.sqrt 2 ∧
      hH.eigenvalues mNeg = -Real.sqrt 2 ∧
      m0 ≠ mPos ∧ m0 ≠ mNeg ∧ mPos ≠ mNeg := by
  intro hH
  let lam := hH.eigenvalues
  have hinj := threeNodeStar_eigenvalues_injective φ
  have hsub : Finset.univ.image lam ⊆ {0, Real.sqrt 2, -Real.sqrt 2} := by
    intro μ hμ; rw [Finset.mem_image] at hμ; rcases hμ with ⟨m, _, rfl⟩
    rcases threeNodeStar_eigbasis_structure φ m with ⟨hm0, _, _⟩ | ⟨hm2, _, _, _, _, _⟩
    · have hm0' : lam m = 0 := hm0
      simp [hm0']
    · have hsq : lam m = Real.sqrt 2 ∨ lam m = -Real.sqrt 2 :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hm2, Real.sq_sqrt (by norm_num)])
      rcases hsq with h | h <;> simp [h]
  have himg : Finset.univ.image lam = {0, Real.sqrt 2, -Real.sqrt 2} :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))
  have hm0 : (0 : ℝ) ∈ Finset.univ.image lam := by rw [himg]; simp
  have hmP : Real.sqrt 2 ∈ Finset.univ.image lam := by rw [himg]; simp
  have hmN : -Real.sqrt 2 ∈ Finset.univ.image lam := by rw [himg]; simp
  rw [Finset.mem_image] at hm0 hmP hmN
  rcases hm0 with ⟨m0, _, h0⟩; rcases hmP with ⟨mPos, _, hP⟩; rcases hmN with ⟨mNeg, _, hN⟩
  have hrpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨m0, mPos, mNeg, h0, hP, hN,
    fun h ↦ by rw [h, hP] at h0; exact hrpos.ne' h0,
    fun h ↦ by rw [h, hN] at h0; linarith,
    fun h ↦ by rw [h, hN] at hP; linarith⟩

private lemma exp_sub_neg_exp_I (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ)) =
      2 * Real.sin φ * Complex.I := by
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) = Complex.exp ((φ : ℂ) * Complex.I) := by ring_nf
  have h2 : Complex.exp (-Complex.I * (φ : ℂ)) = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring_nf
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma star_four_term_eval {s : ℝ} (hs : s ≠ 0) {a b : ℂ}
    {lamP lamN : ℝ} (hP : lamP = Real.sqrt 2) (hN : lamN = -Real.sqrt 2)
    {d0 cRe cIm : ℝ} (hdiag : a * star a + b * star b = (d0 : ℂ))
    (hcross : a * star b = (cRe : ℂ) + (cIm : ℂ) * Complex.I) :
    ((a * star a) / ((s : ℂ) + Complex.I * ((lamP : ℂ) - (lamP : ℂ)))).re +
      ((b * star b) / ((s : ℂ) + Complex.I * ((lamN : ℂ) - (lamN : ℂ)))).re +
      (((a * star b) / ((s : ℂ) + Complex.I * ((lamP : ℂ) - (lamN : ℂ)))).re +
       ((b * star a) / ((s : ℂ) + Complex.I * ((lamN : ℂ) - (lamP : ℂ)))).re) =
      d0 / s + 2 * (s * cRe + 2 * Real.sqrt 2 * cIm) / (s ^ 2 + 8) := by
  have hd :
      ((a * star a) / ((s : ℂ) + Complex.I * ((lamP : ℂ) - (lamP : ℂ)))).re +
        ((b * star b) / ((s : ℂ) + Complex.I * ((lamN : ℂ) - (lamN : ℂ)))).re = d0 / s := by
    simp only [sub_self, mul_zero, add_zero]
    rw [← Complex.add_re, ← add_div, hdiag]
    norm_cast
  have hdiff1 : (lamP : ℂ) - (lamN : ℂ) = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
    rw [hP, hN]; push_cast; ring
  have hdiff2 : (lamN : ℂ) - (lamP : ℂ) = ((-(2 * Real.sqrt 2) : ℝ) : ℂ) := by
    rw [hP, hN]; push_cast; ring
  have hconj : b * star a = star (a * star b) := by
    rw [star_mul', star_star, mul_comm]
  have hre_conj : (b * star a).re = cRe := by
    rw [hconj, hcross, Complex.star_def, Complex.conj_re]
    simp
  have him_conj : (b * star a).im = -cIm := by
    rw [hconj, hcross, Complex.star_def, Complex.conj_im]
    simp
  have hre_cross : (a * star b).re = cRe := by rw [hcross]; simp
  have him_cross : (a * star b).im = cIm := by rw [hcross]; simp
  have hc :
      ((a * star b) / ((s : ℂ) + Complex.I * ((lamP : ℂ) - (lamN : ℂ)))).re +
        ((b * star a) / ((s : ℂ) + Complex.I * ((lamN : ℂ) - (lamP : ℂ)))).re =
      2 * (s * cRe + 2 * Real.sqrt 2 * cIm) / (s ^ 2 + 8) := by
    rw [hdiff1, hdiff2, re_div_add_I_mul, re_div_add_I_mul, hre_cross, him_cross,
      hre_conj, him_conj]
    have hsq8 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqn8 : (-(2 * Real.sqrt 2)) ^ 2 = 8 := by nlinarith [hsq8]
    rw [hsq8, hsqn8]
    have hden : s ^ 2 + 8 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [hd, hc]

/-- Closed-form double eigenmode sum for `H_q = -threeNodeStarWeight φ` (used for absorbing
leaves `l = 1` and `l = 2`) at every node `j : Fin 3`. -/
theorem qwBetweenness_threeNodeStar_H_sum (φ : ℝ) {s : ℝ} (hs : s ≠ 0) (j : Fin 3) :
    let hH := quantumWalkHamiltonian_threeNodeStar_isHermitian φ
    let ψ₀ : Fin 3 → ℂ := fun _ ↦ ((Real.sqrt 3)⁻¹ : ℝ)
    (∑ m : Fin 3, ∑ n : Fin 3,
      let e := hH.eigenvectorBasis
      let lam := hH.eigenvalues
      (((∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : Fin 3, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) =
      if j = 0 then (2 * s ^ 2 - 8 * s * Real.sin φ + 24) / (6 * s * (s ^ 2 + 8))
      else (s ^ 2 + 2 * s * Real.sin φ + 6) / (3 * s * (s ^ 2 + 8)) := by
  intro hH ψ₀
  let e := hH.eigenvectorBasis; let lam := hH.eigenvalues
  rcases star_spectrum_image φ with ⟨m0, mPos, mNeg, hm0, hmP, hmN, h0P, h0N, hPN⟩
  let c : Fin 3 → ℂ := fun m ↦ ∑ k : Fin 3, star ((e m).ofLp k) * ψ₀ k
  have hc0 : c m0 = 0 := by
    rcases threeNodeStar_eigbasis_structure φ m0 with ⟨_, hv0, hv12⟩ | ⟨hsq, _, _, _, _, _⟩
    · dsimp only [c, ψ₀, e]
      rw [Fin.sum_univ_three, hv0]
      simp only [star_zero, zero_mul, zero_add]
      have h12 : star ((e m0).ofLp 1) + star ((e m0).ofLp 2) = 0 := by
        rw [← star_add, hv12, star_zero]
      dsimp only [e] at h12
      calc
        star ((hH.eigenvectorBasis m0).ofLp 1) * ↑(Real.sqrt 3)⁻¹ +
            star ((hH.eigenvectorBasis m0).ofLp 2) * ↑(Real.sqrt 3)⁻¹
          = (star ((hH.eigenvectorBasis m0).ofLp 1) +
              star ((hH.eigenvectorBasis m0).ofLp 2)) * ↑(Real.sqrt 3)⁻¹ := by ring
        _ = 0 := by rw [h12, zero_mul]
    · rw [hm0] at hsq; norm_num at hsq
  have hm0_not : m0 ∉ ({mPos, mNeg} : Finset (Fin 3)) := by simp [h0P, h0N]
  have hmPos_not : mPos ∉ ({mNeg} : Finset (Fin 3)) := by simp [hPN]
  have huniv : (Finset.univ : Finset (Fin 3)) = {m0, mPos, mNeg} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ ({m0, mPos, mNeg} : Finset (Fin 3))) (by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hm0_not,
        Finset.card_insert_of_notMem hmPos_not, Finset.card_singleton])).symm
  let w : Fin 3 → ℂ := fun m ↦ c m * (e m).ofLp j
  let term : Fin 3 → Fin 3 → ℝ := fun m n ↦
    ((w m * star (w n)) / ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re
  have hrewrite :
      (∑ m : Fin 3, ∑ n : Fin 3,
        ((c m * star (c n) * (e m).ofLp j * star ((e n).ofLp j)) /
          ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) =
      term mPos mPos + term mNeg mNeg + (term mPos mNeg + term mNeg mPos) := by
    have hteq : ∀ m n : Fin 3,
        ((c m * star (c n) * (e m).ofLp j * star ((e n).ofLp j)) /
          ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re = term m n := fun m n ↦ by
      simp only [term, w, star_mul']; ring_nf
    simp_rw [hteq, huniv]
    have hm0l : ∀ n : Fin 3, term m0 n = 0 := fun n ↦ by simp [term, w, hc0]
    have hm0r : ∀ m : Fin 3, term m m0 = 0 := fun m ↦ by simp [term, w, hc0]
    rw [Finset.sum_insert hm0_not, Finset.sum_insert hmPos_not, Finset.sum_singleton]
    simp_rw [Finset.sum_insert hm0_not, Finset.sum_insert hmPos_not, Finset.sum_singleton,
      hm0l, hm0r]
    ring
  dsimp only
  rw [hrewrite]
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hr2
  have hexp_star_pos : star (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hexp_star_neg : star (Complex.exp (-Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hκsq : (((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ)) ^ 2 = (1 / 12 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h12star : star ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) = ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsr2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hs2 : star (2 : ℂ) = (2 : ℂ) := Complex.conj_ofNat 2
  have hmP2 : lam mPos ^ 2 = 2 := by simp [lam, hmP, hr2]
  have hmN2 : lam mNeg ^ 2 = 2 := by simp [lam, hmN, hr2]
  have hden0 : s ^ 2 + 8 ≠ 0 := by positivity
  by_cases hj0 : j = 0
  · subst hj0; simp only [↓reduceIte]
    have hwP : w mPos = ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
        (1 - (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
      dsimp only [w, c, e, lam, ψ₀]
      have h := star_mode_w_zero hmP2
      dsimp only at h
      rw [hmP] at h
      exact h
    have hwN : w mNeg = ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
        (1 + (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
      dsimp only [w, c, e, lam, ψ₀]
      have h := star_mode_w_zero hmN2
      dsimp only at h
      rw [hmN] at h
      simpa [sub_eq_add_neg, neg_mul] using h
    have hdiag : w mPos * star (w mPos) + w mNeg * star (w mNeg) = ((1 / 2 : ℝ) : ℂ) := by
      rw [hwP, hwN]
      simp only [star_mul', h12star, star_sub, star_add, star_one, hexp_star_pos, hsr2]
      calc
        _ = (((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ)) ^ 2 * (2 + 2 * ((Real.sqrt 2 : ℂ) ^ 2 *
              (Complex.exp (Complex.I * ↑φ) * Complex.exp (-Complex.I * ↑φ)))) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) := by rw [hκsq, hsq2, exp_pos_mul_neg]; norm_num
    have hcross : w mPos * star (w mNeg) =
        ((-1 / 12 : ℝ) : ℂ) + ((-(Real.sqrt 2 * Real.sin φ / 6) : ℝ) : ℂ) * Complex.I := by
      rw [hwP, hwN]
      simp only [star_mul', h12star, star_add, star_one, hexp_star_pos, hsr2]
      calc
        _ = (((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ)) ^ 2 * (1 - (Real.sqrt 2 : ℂ) ^ 2 *
              (Complex.exp (Complex.I * ↑φ) * Complex.exp (-Complex.I * ↑φ)) -
              (Real.sqrt 2 : ℂ) * (Complex.exp (Complex.I * ↑φ) -
                Complex.exp (-Complex.I * ↑φ))) := by ring
        _ = _ := by rw [hκsq, hsq2, exp_pos_mul_neg, exp_sub_neg_exp_I]; push_cast; ring
    rw [star_four_term_eval hs hmP hmN hdiag hcross]
    have h2 : 2 * Real.sqrt 2 * -(Real.sqrt 2 * Real.sin φ / 6) = -Real.sin φ * (2 / 3) := by
      calc
        2 * Real.sqrt 2 * -(Real.sqrt 2 * Real.sin φ / 6)
          = -((Real.sqrt 2 * Real.sqrt 2) * Real.sin φ / 3) := by ring
        _ = -Real.sin φ * (2 / 3) := by rw [hmul2]; ring
    rw [h2]; field_simp [hs, hden0]; ring
  · have hj12 : j = 1 ∨ j = 2 := by
      fin_cases j
      · exact absurd rfl hj0
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp only [hj0, ↓reduceIte]
    have hwP : w mPos = ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
        (1 - ((Real.sqrt 2 : ℂ) / 2) * Complex.exp (-Complex.I * (φ : ℂ))) := by
      dsimp only [w, c, e, lam, ψ₀]
      have h := star_mode_w_leaf hmP2 hj12
      dsimp only at h
      rw [hmP] at h
      exact h
    have hwN : w mNeg = ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ) *
        (1 + ((Real.sqrt 2 : ℂ) / 2) * Complex.exp (-Complex.I * (φ : ℂ))) := by
      dsimp only [w, c, e, lam, ψ₀]
      have h := star_mode_w_leaf hmN2 hj12
      dsimp only at h
      rw [hmN] at h
      simpa [neg_div, neg_mul, sub_neg_eq_add] using h
    have hdiag : w mPos * star (w mPos) + w mNeg * star (w mNeg) = ((1 / 4 : ℝ) : ℂ) := by
      rw [hwP, hwN]
      simp only [star_mul', h12star, star_sub, star_add, star_one, star_div₀, hexp_star_neg,
        hsr2, hs2]
      calc
        _ = (((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ)) ^ 2 * (2 + (Real.sqrt 2 : ℂ) ^ 2 / 2 *
              (Complex.exp (Complex.I * ↑φ) * Complex.exp (-Complex.I * ↑φ))) := by ring
        _ = ((1 / 4 : ℝ) : ℂ) := by rw [hκsq, hsq2, exp_pos_mul_neg]; norm_num
    have hcross : w mPos * star (w mNeg) =
        ((1 / 24 : ℝ) : ℂ) + ((Real.sqrt 2 * Real.sin φ / 12 : ℝ) : ℂ) * Complex.I := by
      rw [hwP, hwN]
      simp only [star_mul', h12star, star_add, star_one, star_div₀, hexp_star_neg, hsr2, hs2]
      calc
        _ = (((2 * Real.sqrt 3 : ℝ)⁻¹ : ℂ)) ^ 2 * (1 - (Real.sqrt 2 : ℂ) ^ 2 / 4 *
              (Complex.exp (Complex.I * ↑φ) * Complex.exp (-Complex.I * ↑φ)) +
              (Real.sqrt 2 : ℂ) / 2 * (Complex.exp (Complex.I * ↑φ) -
                Complex.exp (-Complex.I * ↑φ))) := by ring
        _ = _ := by rw [hκsq, hsq2, exp_pos_mul_neg, exp_sub_neg_exp_I]; push_cast; ring
    rw [star_four_term_eval hs hmP hmN hdiag hcross]
    have h2 : 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sin φ / 12) = Real.sin φ / 3 := by
      calc
        2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sin φ / 12)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sin φ / 6 := by ring
        _ = Real.sin φ / 3 := by rw [hmul2]; ring
    rw [h2]; field_simp [hs, hden0]; ring

private lemma qwBetweenness_threeNodeStar_eval (φ s : ℝ) (hs : s ≠ 0) (j : Fin 3) :
    qwBetweenness
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s j =
      if j = 0 then (3 * s ^ 2 - 8 * s * Real.sin φ + 32) / (18 * s * (s ^ 2 + 8))
      else (3 * s ^ 2 + 4 * s * Real.sin φ + 20) / (18 * s * (s ^ 2 + 8)) := by
  rw [qwBetweenness_def]
  dsimp only
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcard, Fin.sum_univ_three]
  have hs0 : (∑ m : Fin 3, ∑ n : Fin 3, _) = 1 / (3 * s) :=
    (qw_inner_sum_congr (hermitianizedAbsorbingHam_threeNodeStar_zero φ)
      (hermitianizedAbsorbingHam_isHermitian _ 0)
      (Matrix.isHermitian_zero : (0 : Matrix (Fin 3) (Fin 3) ℂ).IsHermitian) _ s j).trans
      (qwBetweenness_threeNodeStar_l0_sum
        (Matrix.isHermitian_zero : (0 : Matrix (Fin 3) (Fin 3) ℂ).IsHermitian) hs j)
  have hs1 : (∑ m : Fin 3, ∑ n : Fin 3, _) =
      if j = 0 then (2 * s ^ 2 - 8 * s * Real.sin φ + 24) / (6 * s * (s ^ 2 + 8))
      else (s ^ 2 + 2 * s * Real.sin φ + 6) / (3 * s * (s ^ 2 + 8)) :=
    (qw_inner_sum_congr (hermitianizedAbsorbingHam_threeNodeStar_one φ)
      (hermitianizedAbsorbingHam_isHermitian _ 1)
      (quantumWalkHamiltonian_threeNodeStar_isHermitian φ) _ s j).trans
      (qwBetweenness_threeNodeStar_H_sum φ hs j)
  have hs2 : (∑ m : Fin 3, ∑ n : Fin 3, _) =
      if j = 0 then (2 * s ^ 2 - 8 * s * Real.sin φ + 24) / (6 * s * (s ^ 2 + 8))
      else (s ^ 2 + 2 * s * Real.sin φ + 6) / (3 * s * (s ^ 2 + 8)) :=
    (qw_inner_sum_congr (hermitianizedAbsorbingHam_threeNodeStar_two φ)
      (hermitianizedAbsorbingHam_isHermitian _ 2)
      (quantumWalkHamiltonian_threeNodeStar_isHermitian φ) _ s j).trans
      (qwBetweenness_threeNodeStar_H_sum φ hs j)
  rw [hs0, hs1, hs2]
  have hden0 : s ^ 2 + 8 ≠ 0 := by positivity
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]; field_simp [hs, hden0]; ring
  · simp only [hj, ↓reduceIte]; field_simp [hs, hden0]; ring

/-- Exact closed-form regularized quantum random-walk betweenness `τ_0(s)` of hub node `0`
in the 3-node star network for every `φ : ℝ` and `s ≠ 0` (Section VII, Eq. (29)). -/
theorem qwBetweenness_threeNodeStar_zero (φ s : ℝ) (hs : s ≠ 0) :
    qwBetweenness
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 0 =
      (3 * s ^ 2 - 8 * s * Real.sin φ + 32) / (18 * s * (s ^ 2 + 8)) := by
  simpa using qwBetweenness_threeNodeStar_eval φ s hs 0

/-- Exact closed-form regularized quantum random-walk betweenness `τ_1(s)` of leaf node `1`
in the 3-node star network for every `φ : ℝ` and `s ≠ 0` (Section VII, Eq. (29)). -/
theorem qwBetweenness_threeNodeStar_one (φ s : ℝ) (hs : s ≠ 0) :
    qwBetweenness
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 =
      (3 * s ^ 2 + 4 * s * Real.sin φ + 20) / (18 * s * (s ^ 2 + 8)) := by
  simpa using qwBetweenness_threeNodeStar_eval φ s hs 1

/-- Exact closed-form regularized quantum random-walk betweenness `τ_2(s)` of leaf node `2`
in the 3-node star network for every `φ : ℝ` and `s ≠ 0` (Section VII, Eq. (29)). -/
theorem qwBetweenness_threeNodeStar_two (φ s : ℝ) (hs : s ≠ 0) :
    qwBetweenness
      (quantumWalkHamiltonian (threeNodeStarWeight φ))
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 2 =
      (3 * s ^ 2 + 4 * s * Real.sin φ + 20) / (18 * s * (s ^ 2 + 8)) := by
  simpa using qwBetweenness_threeNodeStar_eval φ s hs 2

/-- Quantum random-walk betweenness preserves the geodesic node ranking `τ₁ = τ₂ < τ₀` on the
3-node star network whenever `s > 0` and `s * sin φ < 1` (Section VII, Eq. (29)). -/
theorem qwBetweenness_threeNodeStar_ranking (φ s : ℝ) (hs : 0 < s) (hφ : s * Real.sin φ < 1) :
    qwBetweenness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 =
      qwBetweenness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 2 ∧
    qwBetweenness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 <
      qwBetweenness
        (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 0 := by
  rw [qwBetweenness_threeNodeStar_zero φ s hs.ne',
    qwBetweenness_threeNodeStar_one φ s hs.ne',
    qwBetweenness_threeNodeStar_two φ s hs.ne']
  refine ⟨rfl, ?_⟩
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  linarith

/-- At `φ = π / 3` and `s = 1 / 10`, normalized quantum random-walk betweenness centralities of
the 3-node star network satisfy `τ 0 / τ 0 = 1`, `τ 1 = τ 2`, and
`65 / 100 < τ 1 / τ 0 < 651 / 1000` (Section VII, line 612: `1, 0.65, 0.65`). -/
theorem qwBetweenness_threeNodeStar_normalized_at_tenth :
    let τ := qwBetweenness
      (quantumWalkHamiltonian (threeNodeStarWeight (Real.pi / 3)))
      (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) (1 / 10)
    τ 0 / τ 0 = 1 ∧ τ 1 = τ 2 ∧ 65 / 100 < τ 1 / τ 0 ∧ τ 1 / τ 0 < 651 / 1000 := by
  dsimp only
  rw [qwBetweenness_threeNodeStar_zero (Real.pi / 3) (1 / 10) (by norm_num),
    qwBetweenness_threeNodeStar_one (Real.pi / 3) (1 / 10) (by norm_num),
    qwBetweenness_threeNodeStar_two (Real.pi / 3) (1 / 10) (by norm_num),
    Real.sin_pi_div_three]
  have hsqrt3 : (1732 / 1000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hpos : 0 < 3203 - 40 * Real.sqrt 3 := by linarith [hsqrt3.2]
  have hden0 :
      (3 * ((1 / 10 : ℝ)) ^ 2 - 8 * (1 / 10) * (Real.sqrt 3 / 2) + 32) /
        (18 * (1 / 10) * (((1 / 10 : ℝ)) ^ 2 + 8)) ≠ 0 :=
    (div_pos (by linarith [hsqrt3.2]) (by norm_num)).ne'
  have hsimp :
      ((3 * ((1 / 10 : ℝ)) ^ 2 + 4 * (1 / 10) * (Real.sqrt 3 / 2) + 20) /
        (18 * (1 / 10) * (((1 / 10 : ℝ)) ^ 2 + 8))) /
      ((3 * ((1 / 10 : ℝ)) ^ 2 - 8 * (1 / 10) * (Real.sqrt 3 / 2) + 32) /
        (18 * (1 / 10) * (((1 / 10 : ℝ)) ^ 2 + 8))) =
      (2003 + 20 * Real.sqrt 3) / (3203 - 40 * Real.sqrt 3) := by
    rw [div_div_div_cancel_right₀
      (by norm_num : (18 * (1 / 10 : ℝ) * ((1 / 10) ^ 2 + 8)) ≠ 0)]
    rw [div_eq_div_iff (by linarith [hsqrt3.2]) (by linarith [hsqrt3.2])]
    ring
  refine ⟨div_self hden0, rfl, ?_, ?_⟩
  · rw [hsimp, lt_div_iff₀ hpos]; linarith [hsqrt3.1]
  · rw [hsimp, div_lt_iff₀ hpos]; linarith [hsqrt3.2]

/-- As `s → 0⁺`, the total unregularized quantum random-walk betweenness `∑ j, τ_j(s)` in
Appendix E Eq. (E2) diverges to `+∞` whenever `2 ≤ N`. -/
theorem tendsto_sum_qwBetweenness_nhdsWithin_zero [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (hcard : 2 ≤ Fintype.card V) :
    Filter.Tendsto (fun s ↦ ∑ j : V, qwBetweenness H hHerm s j)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hN1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  refine (Filter.Tendsto.const_mul_atTop (inv_pos.mpr (sub_pos.mpr hN1))
    tendsto_inv_nhdsGT_zero).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only; rw [sum_qwBetweenness H hHerm s hs.ne' hcard, one_div, mul_inv]

/-- As `s → 0⁺`, the unregularized quantum random-walk mean first-passage time `h_ℓ(s)` in
Appendix E Eq. (E4) diverges to `+∞` whenever `2 ≤ N`. -/
theorem tendsto_qwMeanFirstPassageTime_nhdsWithin_zero [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ) (hH : H.IsHermitian)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (hcard : 2 ≤ Fintype.card V) (l : V) :
    Filter.Tendsto (fun s ↦ qwMeanFirstPassageTime H hH hHerm s l)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hN1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  set c : ℝ := (1 / (Fintype.card V : ℝ)) *
    (quantumOccupationProb hH (fun _ : V ↦ ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℝ)) l)⁻¹
  have hLim := (Filter.Tendsto.const_mul_atTop (inv_pos.mpr (sub_pos.mpr hN1))
    tendsto_inv_nhdsGT_zero).atTop_add (tendsto_const_nhds (x := c))
  refine hLim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only; rw [qwMeanFirstPassageTime_eq H hH hHerm s hs.ne' hcard l, one_div, mul_inv]

private lemma tendsto_star_rational_nhdsWithin_zero (a b c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun s : ℝ ↦ (a * s ^ 2 + b * s + c) / (18 * s * (s ^ 2 + 8)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hLim0 : Filter.Tendsto (fun s : ℝ ↦ (a * s ^ 2 + b * s + c) / (18 * (s ^ 2 + 8)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c / 144)) := by
    simpa [show (18 : ℝ) * 8 = 144 by norm_num] using
      (show ContinuousAt (fun s : ℝ ↦ (a * s ^ 2 + b * s + c) / (18 * (s ^ 2 + 8))) 0 by
        fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  refine (Filter.Tendsto.atTop_mul_pos (by positivity : 0 < c / 144)
    tendsto_inv_nhdsGT_zero hLim0).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only; field_simp [hs.ne']

/-- As `s → 0⁺`, the unregularized hub betweenness `τ_0(s)` on the 3-node star diverges to `+∞`. -/
theorem tendsto_qwBetweenness_threeNodeStar_zero_nhdsWithin_zero (φ : ℝ) :
    Filter.Tendsto
      (fun s ↦ qwBetweenness (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 0)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine (tendsto_star_rational_nhdsWithin_zero 3 (-8 * Real.sin φ) 32 (by norm_num)).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only; rw [qwBetweenness_threeNodeStar_zero φ s hs.ne']; ring

/-- As `s → 0⁺`, the unregularized leaf betweenness `τ_1(s)` on the 3-node star diverges. -/
theorem tendsto_qwBetweenness_threeNodeStar_one_nhdsWithin_zero (φ : ℝ) :
    Filter.Tendsto
      (fun s ↦ qwBetweenness (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine (tendsto_star_rational_nhdsWithin_zero 3 (4 * Real.sin φ) 20 (by norm_num)).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only; rw [qwBetweenness_threeNodeStar_one φ s hs.ne']; ring

/-- As `s → 0⁺`, the unregularized leaf betweenness `τ_2(s)` on the 3-node star diverges. -/
theorem tendsto_qwBetweenness_threeNodeStar_two_nhdsWithin_zero (φ : ℝ) :
    Filter.Tendsto
      (fun s ↦ qwBetweenness (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine (tendsto_star_rational_nhdsWithin_zero 3 (4 * Real.sin φ) 20 (by norm_num)).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only; rw [qwBetweenness_threeNodeStar_two φ s hs.ne']; ring

/-- As `s → 0⁺`, the normalized 3-node star betweenness ratio `τ_1(s) / τ_0(s)` converges to
`5 / 8 = 0.625` (contrasting with `≈ 0.6502` at `s = 1 / 10, φ = π / 3`). -/
theorem tendsto_qwBetweenness_threeNodeStar_ratio_nhdsWithin_zero (φ : ℝ) :
    Filter.Tendsto
      (fun s ↦ qwBetweenness (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 /
        qwBetweenness (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 / 8 : ℝ)) := by
  let f : ℝ → ℝ := fun s ↦
    (3 * s ^ 2 + 4 * s * Real.sin φ + 20) / (3 * s ^ 2 - 8 * s * Real.sin φ + 32)
  have hLim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 / 8 : ℝ)) := by
    simpa [f, show (20 : ℝ) / 32 = 5 / 8 by norm_num] using
      (show ContinuousAt f 0 by dsimp [f]; fun_prop (disch := norm_num)).tendsto.mono_left
        nhdsWithin_le_nhds
  refine hLim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only [f]
  rw [qwBetweenness_threeNodeStar_one φ s hs.ne', qwBetweenness_threeNodeStar_zero φ s hs.ne',
    div_div_div_cancel_right₀ (by positivity : 18 * s * (s ^ 2 + 8) ≠ 0)]

/-- As `s → 0⁺`, the normalized 3-node star closeness ratio `c_qw(1) / c_qw(0)` collapses to `1`
(whereas finite regularization `s = 1 / 10` preserves `17 / 19 ≈ 0.9`). -/
theorem tendsto_qwCloseness_threeNodeStar_ratio_nhdsWithin_zero (φ : ℝ) :
    Filter.Tendsto
      (fun s ↦ qwCloseness (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 1 /
        qwCloseness (quantumWalkHamiltonian (threeNodeStarWeight φ))
        (quantumWalkHamiltonian_threeNodeStar_isHermitian φ)
        (fun l ↦ hermitianizedAbsorbingHam_isHermitian _ l) s 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
  have hLim : Filter.Tendsto (fun s : ℝ ↦ (3 + 4 * s) / (3 + 8 * s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    simpa using (show ContinuousAt (fun s : ℝ ↦ (3 + 4 * s) / (3 + 8 * s)) 0 by
      fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  refine hLim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only
  rw [qwCloseness_def, qwCloseness_def, qwMeanFirstPassageTime_threeNodeStar_one φ s hs.ne',
    qwMeanFirstPassageTime_threeNodeStar_zero φ s hs.ne']
  have h1 : (1 / (2 * s) + 4 / 3 : ℝ) ≠ 0 := by positivity
  have h2 : (1 / (2 * s) + 2 / 3 : ℝ) ≠ 0 := by positivity
  field_simp [hs.ne', h1, h2]; ring

end QuantumRandomWalkCentralities

end

end Papers.arxiv_2212_06257
