module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhan Yu, Xuanqiang Zhao, Benchi Zhao, Xin
   Wang, "Optimal quantum dataset for learning a unitary transformation", arXiv:2203.00546,
   https://arxiv.org/abs/2203.00546, DOI: https://doi.org/10.1103/PhysRevApplied.19.034017.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00546.QuantumRisk
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Field.GeomSum

/-!
# Optimal two-state mixed datasets and unitary oracles

This module formalizes Section II.D, the deterministic Appendix proofs (Lemma S4 and Proposition 3),
and the oracle unitarity statements of Section III.B of Yu, Zhao, Zhao, and Wang
(`arXiv:2203.00546`):

* `lemma_one_mixed_state_insufficient` (Appendix Lemma S4, `main.tex:867-884`, cited at
  `main.tex:466`): for any `n`-qubit mixed state `ρ` (`n ≥ 1`), the worst-case quantum risk under
  perfect training is `1 - 1 / (2^n + 1)`; in particular, no single mixed state is sufficient.
* `HasNondegenerateEigenvalues`, `EigenvectorsNonorthogonal`: basis-independent spectral predicates
  matching Proposition 3 (`main.tex:511-513`, `886-899`).
* `prop_two_mixed_states_to_identity` (Proposition 3, `main.tex:511-513`, `886-899`): if a unitary
  `W` satisfies `W ρ W† = ρ` and `W σ W† = σ` for two full-rank mixed states with nondegenerate
  eigenvalues and mutually nonorthogonal eigenvectors, then `W = e^{i θ} I` (and for `W = U† V`,
  `R_U(V) = 0`).
* `exists_sufficient_two_mixed_states`: explicit deterministic DFT construction of two full-rank
  density matrices satisfying all hypotheses of Proposition 3 for every `n : ℕ` (proving both
  joint non-vacuity and `t_min = 2` together with Lemma S4).
* `prop_two_mixed_states_literal_eq_false`: formalization-note witness that literal `W = I` fails
  for `W = -I` (whereas `W = e^{i θ} I` holds, as proved in the Appendix at `main.tex:898`).
* `binaryOracle_mem_unitaryGroup`, `phaseOracle_mem_unitaryGroup`,
  `groverDiffusion_mem_unitaryGroup`: unitarity of the binary oracle `U_f`, phase oracle `U_p`,
  and Grover diffusion operator `D = 2 |Ψ⟩⟨Ψ| - I` from Section III.B (`main.tex:635-646`).
-/

public section

noncomputable section

open Matrix Cslib.Quantum
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2203_00546

section SpectralPredicates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Hermitian matrix `ρ` has nondegenerate (simple) eigenvalues: the eigenvalue map
`hρ.eigenvalues : ι → ℝ` is injective. -/
def HasNondegenerateEigenvalues (ρ : Matrix ι ι ℂ) : Prop :=
  ∃ hρ : ρ.IsHermitian, Function.Injective hρ.eigenvalues

/-- Every nonzero eigenvector of `ρ` is nonorthogonal to every nonzero eigenvector of `σ`. -/
def EigenvectorsNonorthogonal (ρ σ : Matrix ι ι ℂ) : Prop :=
  ∀ u v : EuclideanSpace ℂ ι, u ≠ 0 → v ≠ 0 →
    (∃ a : ℂ, ρ.toEuclideanLin u = a • u) →
    (∃ b : ℂ, σ.toEuclideanLin v = b • v) →
    inner ℂ u v ≠ 0

/-- Characterization of `HasNondegenerateEigenvalues`. -/
theorem hasNondegenerateEigenvalues_iff (ρ : Matrix ι ι ℂ) :
    HasNondegenerateEigenvalues ρ ↔ ∃ hρ : ρ.IsHermitian, Function.Injective hρ.eigenvalues := by
  rw [HasNondegenerateEigenvalues]

/-- Characterization of `EigenvectorsNonorthogonal`. -/
theorem eigenvectorsNonorthogonal_iff (ρ σ : Matrix ι ι ℂ) :
    EigenvectorsNonorthogonal ρ σ ↔
      ∀ u v : EuclideanSpace ℂ ι, u ≠ 0 → v ≠ 0 →
        (∃ a : ℂ, ρ.toEuclideanLin u = a • u) →
        (∃ b : ℂ, σ.toEuclideanLin v = b • v) →
        inner ℂ u v ≠ 0 := by
  rw [EigenvectorsNonorthogonal]

/-- Every basis vector `hρ.eigenvectorBasis j` is an eigenvector of `ρ.toEuclideanLin`. -/
theorem isHermitian_toEuclideanLin_eigenvectorBasis {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (j : ι) :
    ρ.toEuclideanLin (hρ.eigenvectorBasis j) = (hρ.eigenvalues j : ℂ) • hρ.eigenvectorBasis j := by
  ext k
  rw [toEuclideanLin_ofLp]
  have hm := congrFun (hρ.mulVec_eigenvectorBasis j) k
  simpa [PiLp.smul_apply, Complex.real_smul] using hm

/-- Every nonzero eigenvector of a Hermitian matrix with nondegenerate eigenvalues is a nonzero
scalar multiple of some `hρ.eigenvectorBasis j`. -/
theorem eq_smul_eigenvectorBasis_of_injective {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (hinj : Function.Injective hρ.eigenvalues) {u : EuclideanSpace ℂ ι} (hu : u ≠ 0)
    {a : ℂ} (heig : ρ.toEuclideanLin u = a • u) :
    ∃ (j : ι) (c : ℂ), c ≠ 0 ∧ u = c • hρ.eigenvectorBasis j := by
  set b := hρ.eigenvectorBasis
  have hexpand : u = ∑ k : ι, b.repr u k • b k := (b.sum_repr u).symm
  have hcoeff : ∀ k : ι, b.repr u k * (hρ.eigenvalues k : ℂ) = b.repr u k * a := by
    intro k
    have hinner1 : inner ℂ (b k) (ρ.toEuclideanLin u) = a * b.repr u k := by
      rw [heig, inner_smul_right, b.repr_apply_apply]
    have hinner2 : inner ℂ (b k) (ρ.toEuclideanLin u) = (hρ.eigenvalues k : ℂ) * b.repr u k := by
      calc inner ℂ (b k) (ρ.toEuclideanLin u)
          = inner ℂ (b k) (∑ m : ι, b.repr u m • ρ.toEuclideanLin (b m)) := by
              conv_lhs => rw [hexpand]
              simp only [map_sum, map_smul]
        _ = ∑ m : ι, b.repr u m * inner ℂ (b k) (ρ.toEuclideanLin (b m)) := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun m _ ↦ inner_smul_right _ _ _
        _ = ∑ m : ι, b.repr u m * ((hρ.eigenvalues m : ℂ) * inner ℂ (b k) (b m)) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [isHermitian_toEuclideanLin_eigenvectorBasis hρ m, inner_smul_right]
        _ = b.repr u k * (hρ.eigenvalues k : ℂ) := by
              rw [Finset.sum_eq_single k]
              · have hk1 : inner ℂ (b k) (b k) = 1 := by
                  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
                rw [hk1, mul_one]
              · intro m _ hmk
                have hk0 : inner ℂ (b k) (b m) = 0 := b.orthonormal.2 (Ne.symm hmk)
                simp [hk0]
              · intro h; exact absurd (Finset.mem_univ k) h
        _ = (hρ.eigenvalues k : ℂ) * b.repr u k := mul_comm _ _
    have h := hinner2.symm.trans hinner1
    linear_combination h
  have hex_j : ∃ j : ι, b.repr u j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    rw [hexpand]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
  obtain ⟨j, hj⟩ := hex_j
  have ha : a = (hρ.eigenvalues j : ℂ) := by
    have h := hcoeff j
    have h0 : b.repr u j * ((hρ.eigenvalues j : ℂ) - a) = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hj)).symm
  refine ⟨j, b.repr u j, hj, ?_⟩
  conv_lhs => rw [hexpand]
  rw [Finset.sum_eq_single j]
  · intro k _ hkj
    have hk := hcoeff k
    rw [ha] at hk
    have h0 : b.repr u k * ((hρ.eigenvalues k : ℂ) - (hρ.eigenvalues j : ℂ)) = 0 := by
      linear_combination hk
    have hne : (hρ.eigenvalues k : ℂ) - (hρ.eigenvalues j : ℂ) ≠ 0 := by
      intro hsub
      have heq : hρ.eigenvalues k = hρ.eigenvalues j :=
        Complex.ofReal_injective (sub_eq_zero.mp hsub)
      exact hkj (hinj heq)
    simp [(mul_eq_zero.mp h0).resolve_right hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Basis characterization of `EigenvectorsNonorthogonal` when `ρ` and `σ` have nondegenerate
eigenvalues: it holds iff `⟨x_j, y_k⟩ ≠ 0` for every pair of eigenbasis vectors. -/
theorem eigenvectorsNonorthogonal_iff_basis {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hinjρ : Function.Injective hρ.eigenvalues)
    (hσ : σ.IsHermitian) (hinjσ : Function.Injective hσ.eigenvalues) :
    EigenvectorsNonorthogonal ρ σ ↔
      ∀ j k : ι, inner ℂ (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k) ≠ 0 := by
  rw [eigenvectorsNonorthogonal_iff]
  constructor
  · intro h j k
    exact h (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k)
      (hρ.eigenvectorBasis.orthonormal.ne_zero j)
      (hσ.eigenvectorBasis.orthonormal.ne_zero k)
      ⟨hρ.eigenvalues j, isHermitian_toEuclideanLin_eigenvectorBasis hρ j⟩
      ⟨hσ.eigenvalues k, isHermitian_toEuclideanLin_eigenvectorBasis hσ k⟩
  · intro h u v hu hv ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨j, c, hc, rfl⟩ := eq_smul_eigenvectorBasis_of_injective hρ hinjρ hu ha
    obtain ⟨k, d, hd, rfl⟩ := eq_smul_eigenvectorBasis_of_injective hσ hinjσ hv hb
    rw [inner_smul_left, inner_smul_right]
    exact mul_ne_zero (star_ne_zero.mpr hc) (mul_ne_zero hd (h j k))

/-- If a unitary `W` commutes with a Hermitian matrix `ρ` having nondegenerate eigenvalues, then
every eigenvector `hρ.eigenvectorBasis j` of `ρ` is also an eigenvector of `W`. -/
theorem unitary_eigenvector_of_comm_simple_spectrum {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hinj : Function.Injective hρ.eigenvalues)
    (W : unitaryGroup ι ℂ) (hfix : conjUnitary W ρ = ρ) (j : ι) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ applyUnitary W (hρ.eigenvectorBasis j) = c • hρ.eigenvectorBasis j := by
  have hcomm : (W : Matrix ι ι ℂ) * ρ = ρ * (W : Matrix ι ι ℂ) :=
    (conjUnitary_eq_self_iff_comm W ρ).mp hfix
  set v := hρ.eigenvectorBasis j
  have hWv_eig : ρ.toEuclideanLin (applyUnitary W v) =
      (hρ.eigenvalues j : ℂ) • applyUnitary W v := by
    have hmul : (ρ * (W : Matrix ι ι ℂ)).toEuclideanLin v =
        ((W : Matrix ι ι ℂ) * ρ).toEuclideanLin v := by rw [hcomm]
    have hcomp : ∀ A B : Matrix ι ι ℂ, (A * B).toEuclideanLin v =
        A.toEuclideanLin (B.toEuclideanLin v) := fun A B ↦ by
      ext k
      simp [mulVec_mulVec]
    rw [hcomp, hcomp, isHermitian_toEuclideanLin_eigenvectorBasis hρ j, map_smul,
      ← applyUnitary_eq_toEuclideanLin] at hmul
    exact hmul
  have hv_norm : ‖v‖ = 1 := hρ.eigenvectorBasis.orthonormal.1 j
  have hWv_norm : ‖applyUnitary W v‖ = 1 := by rw [norm_applyUnitary, hv_norm]
  have hWv_ne : applyUnitary W v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hWv_norm
    norm_num at hWv_norm
  obtain ⟨k, c, hc_ne, hEq⟩ :=
    eq_smul_eigenvectorBasis_of_injective hρ hinj hWv_ne hWv_eig
  have hkj : k = j := by
    have h1 := hWv_eig
    rw [hEq, map_smul, isHermitian_toEuclideanLin_eigenvectorBasis hρ k, smul_smul, smul_smul] at h1
    have hcoeff : c * (hρ.eigenvalues k : ℂ) = (hρ.eigenvalues j : ℂ) * c :=
      smul_left_injective ℂ (hρ.eigenvectorBasis.orthonormal.ne_zero k) h1
    have h0 : c * ((hρ.eigenvalues k : ℂ) - (hρ.eigenvalues j : ℂ)) = 0 := by
      linear_combination hcoeff
    exact hinj (Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc_ne)))
  subst hkj
  have hc_norm : ‖c‖ = 1 := by
    have h := congrArg norm hEq
    rw [hWv_norm, norm_smul, hv_norm, mul_one] at h
    exact h.symm
  exact ⟨c, hc_norm, hEq⟩

end SpectralPredicates

section OptimalMixedResults

/-- **Appendix Lemma S4** (`lemma:one mixed state is not sufficient`, `main.tex:867-884`, cited at
`main.tex:466`): when learning an `n`-qubit unitary (`n ≥ 1`) with a single mixed state `ρ`, the
quantum risk is bounded by `1 - 1 / (2^n + 1)` and this worst-case risk is attained. -/
theorem lemma_one_mixed_state_insufficient {n : ℕ} (hn : 0 < n)
    (U : unitaryGroup (QubitBasis n) ℂ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (hρ : IsDensityMatrix ρ) :
    (∀ V : unitaryGroup (QubitBasis n) ℂ,
      conjUnitary U ρ = conjUnitary V ρ → quantumRisk U V ≤ 1 - 1 / ((2 : ℝ) ^ n + 1)) ∧
    (∃ V : unitaryGroup (QubitBasis n) ℂ,
      conjUnitary U ρ = conjUnitary V ρ ∧ quantumRisk U V = 1 - 1 / ((2 : ℝ) ^ n + 1)) := by
  constructor
  · intro V _
    simpa [card_qubitBasis] using quantumRisk_le_worst_case U V
  · have hHerm : ρ.IsHermitian := hρ.posSemidef.isHermitian
    let E : unitaryGroup (QubitBasis n) ℂ := hHerm.eigenvectorUnitary
    let Dmat : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
      diagonal fun j ↦ if j ⟨0, hn⟩ then (-1 : ℂ) else 1
    have hD_mem : Dmat ∈ unitaryGroup (QubitBasis n) ℂ := by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor <;>
      · ext j
        by_cases hj : j ⟨0, hn⟩ <;> simp [hj]
    let D : unitaryGroup (QubitBasis n) ℂ := ⟨Dmat, hD_mem⟩
    let W : unitaryGroup (QubitBasis n) ℂ := E * D * E⁻¹
    let V : unitaryGroup (QubitBasis n) ℂ := U * W
    refine ⟨V, ?_, ?_⟩
    · -- `W` and `ρ` are both diagonalized by `E`, hence they commute.
      have hW_fix : conjUnitary W ρ = ρ := by
        rw [conjUnitary_eq_self_iff_comm]
        have hspec : ρ = (E : Matrix _ _ ℂ) * diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) *
            (E : Matrix _ _ ℂ)ᴴ := by
          simpa [E, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
            using hHerm.spectral_theorem
        have hEE : E.1ᴴ * E.1 = 1 :=
          (Matrix.star_eq_conjTranspose E.1) ▸ mem_unitaryGroup_iff'.mp E.2
        have hW_coe : (W : Matrix _ _ ℂ) = E.1 * Dmat * E.1ᴴ := by
          simp [W, D, Matrix.star_eq_conjTranspose]
        rw [hW_coe, hspec]
        simp only [Matrix.mul_assoc]
        have hL : E.1ᴴ * (E.1 *
            (diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * E.1ᴴ)) =
            diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * E.1ᴴ := by
          rw [← Matrix.mul_assoc E.1ᴴ, hEE, Matrix.one_mul]
        have hR : E.1ᴴ * (E.1 * (Dmat * E.1ᴴ)) = Dmat * E.1ᴴ := by
          rw [← Matrix.mul_assoc E.1ᴴ, hEE, Matrix.one_mul]
        rw [hL, hR]
        have hcommD : Dmat * diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) =
            diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * Dmat := by
          simp only [Dmat, diagonal_mul_diagonal]
          congr 1
          ext j
          exact mul_comm _ _
        calc E.1 * (Dmat * (diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * E.1ᴴ))
            = E.1 * ((Dmat * diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)) * E.1ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = E.1 * ((diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * Dmat) * E.1ᴴ) := by
                rw [hcommD]
          _ = E.1 * (diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * (Dmat * E.1ᴴ)) := by
                simp only [Matrix.mul_assoc]
      exact (conjUnitary_eq_iff_inv_mul U V ρ).mpr (by simpa [V] using hW_fix)
    · rw [quantumRisk_qubits_eq]
      have hUV : U⁻¹ * V = W := by simp [V]
      rw [hUV]
      have htrW : (W : Matrix (QubitBasis n) (QubitBasis n) ℂ).trace = 0 := by
        have hEE : E.1ᴴ * E.1 = 1 :=
          (Matrix.star_eq_conjTranspose E.1) ▸ mem_unitaryGroup_iff'.mp E.2
        have hconj : (W : Matrix (QubitBasis n) (QubitBasis n) ℂ).trace = Dmat.trace := by
          change (E.1 * Dmat * E.1ᴴ).trace = Dmat.trace
          rw [trace_mul_cycle, hEE, Matrix.one_mul]
        rw [hconj, trace_diagonal]
        let boolNotEquiv : Bool ≃ Bool :=
          { toFun := (!·)
            invFun := (!·)
            left_inv := Bool.not_not
            right_inv := Bool.not_not }
        let flip : QubitBasis n ≃ QubitBasis n :=
          Equiv.piCongrRight fun k ↦
            if k = ⟨0, hn⟩ then boolNotEquiv else Equiv.refl Bool
        have hneg : ∀ j : QubitBasis n,
            (if flip j ⟨0, hn⟩ then (-1 : ℂ) else 1) =
              -(if j ⟨0, hn⟩ then (-1 : ℂ) else 1) := fun j ↦ by
          have hf : flip j ⟨0, hn⟩ = !j ⟨0, hn⟩ := by simp [flip, boolNotEquiv]
          rw [hf]
          cases j ⟨0, hn⟩ <;> simp
        have hsum_eq :
            ∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) =
            -(∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1)) := by
          calc ∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1)
              = ∑ j : QubitBasis n, (if flip j ⟨0, hn⟩ then (-1 : ℂ) else 1) :=
                  (Equiv.sum_comp flip _).symm
            _ = ∑ j : QubitBasis n, -(if j ⟨0, hn⟩ then (-1 : ℂ) else 1) :=
                  Finset.sum_congr rfl fun j _ ↦ hneg j
            _ = -(∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1)) := by
                  rw [Finset.sum_neg_distrib]
        have h2 : (2 : ℂ) * ∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) = 0 := by
          linear_combination hsum_eq
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [htrW, norm_zero, zero_pow two_ne_zero, add_zero]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h2n1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
      field_simp [h2n, h2n1]

/-- No dataset of size `1` consisting of a single mixed state is sufficient for learning an
`n`-qubit unitary (`n ≥ 1`). -/
theorem one_mixed_state_not_sufficient {n : ℕ} (hn : 0 < n)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (hρ : IsDensityMatrix ρ) :
    ¬ IsSufficientDataset (fun _ : Fin 1 ↦ ρ) := by
  intro hsuff
  obtain ⟨V, hfix, hrisk⟩ := (lemma_one_mixed_state_insufficient hn 1 ρ hρ).2
  have hpt : PerfectTraining (1 : unitaryGroup (QubitBasis n) ℂ) V (fun _ : Fin 1 ↦ ρ) :=
    (perfectTraining_iff 1 V _).mpr fun _ ↦ hfix
  have h0 := (isSufficientDataset_iff _).mp hsuff 1 V hpt
  rw [h0] at hrisk
  have hpos : (0 : ℝ) < 1 - 1 / ((2 : ℝ) ^ n + 1) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hden : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by linarith
    have hlt : 1 / ((2 : ℝ) ^ n + 1) < 1 := by
      rw [div_lt_one hden]
      linarith
    linarith
  linarith

/-- **Proposition 3 (general finite dimension)** (`prop:two mixed state to identity`,
`main.tex:511-513`, `886-899`): if a unitary `W` fixes two matrices `ρ` and `σ` that have
nondegenerate eigenvalues and mutually nonorthogonal eigenvectors (in particular, any two
full-rank mixed states with these spectral properties), then `W = e^{i θ} I` for some `θ : ℝ`. -/
theorem prop_two_mixed_states_to_identity_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (W : unitaryGroup ι ℂ) (ρ σ : Matrix ι ι ℂ)
    (hρ_nondeg : HasNondegenerateEigenvalues ρ)
    (hσ_nondeg : HasNondegenerateEigenvalues σ)
    (hnonorth : EigenvectorsNonorthogonal ρ σ)
    (hWρ : conjUnitary W ρ = ρ) (hWσ : conjUnitary W σ = σ) :
    EqUpToPhase (1 : unitaryGroup ι ℂ) W := by
  obtain ⟨hρ, hinjρ⟩ := (hasNondegenerateEigenvalues_iff ρ).mp hρ_nondeg
  obtain ⟨hσ, hinjσ⟩ := (hasNondegenerateEigenvalues_iff σ).mp hσ_nondeg
  have hbasis_nonorth :=
    (eigenvectorsNonorthogonal_iff_basis hρ hinjρ hσ hinjσ).mp hnonorth
  -- Step 1: `W` is diagonal in both the eigenbasis of `ρ` and the eigenbasis of `σ`.
  have hW_x := fun j ↦ unitary_eigenvector_of_comm_simple_spectrum hρ hinjρ W hWρ j
  have hW_y := fun k ↦ unitary_eigenvector_of_comm_simple_spectrum hσ hinjσ W hWσ k
  -- Step 2: Mutual nonorthogonality forces all eigenvalues of `W` to agree with a single phase `c`.
  let k₀ : ι := Classical.arbitrary ι
  obtain ⟨c, hc_norm, hc_eq⟩ := hW_y k₀
  have hall : ∀ j : ι, applyUnitary W (hρ.eigenvectorBasis j) = c • hρ.eigenvectorBasis j := by
    intro j
    obtain ⟨α, hα_norm, hα_eq⟩ := hW_x j
    have hinner :
        inner ℂ (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k₀) =
          (star α * c) * inner ℂ (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k₀) := by
      calc inner ℂ (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k₀)
          = inner ℂ (applyUnitary W (hρ.eigenvectorBasis j))
              (applyUnitary W (hσ.eigenvectorBasis k₀)) := (inner_applyUnitary W _ _).symm
        _ = inner ℂ (α • hρ.eigenvectorBasis j) (c • hσ.eigenvectorBasis k₀) := by
              rw [hα_eq, hc_eq]
        _ = (star α * c) * inner ℂ (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k₀) := by
              rw [inner_smul_left, inner_smul_right]
              change star α * (c * inner ℂ (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k₀)) = _
              ring
    have hmul1 : star α * c = 1 := by
      have h0 : (1 - star α * c) * inner ℂ (hρ.eigenvectorBasis j) (hσ.eigenvectorBasis k₀) = 0 :=
        by linear_combination hinner
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hbasis_nonorth j k₀))).symm
    have hαα : α * star α = 1 := by
      change α * starRingEnd ℂ α = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]
      norm_num
    have hα_c : α = c := by
      calc α = α * 1 := (mul_one α).symm
        _ = α * (star α * c) := by rw [hmul1]
        _ = (α * star α) * c := (mul_assoc _ _ _).symm
        _ = c := by rw [hαα, one_mul]
    rw [hα_eq, hα_c]
  -- Step 3: Since `W` acts as `c • id` on an orthonormal basis, `W = c • 1 = e^{i θ} • 1`.
  have hW_vec : ∀ v : EuclideanSpace ℂ ι, applyUnitary W v = c • v := by
    intro v
    conv_lhs => rw [← hρ.eigenvectorBasis.sum_repr' v]
    conv_rhs => rw [← hρ.eigenvectorBasis.sum_repr' v]
    simp only [applyUnitary_eq_toEuclideanLin, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← applyUnitary_eq_toEuclideanLin, hall j, smul_comm]
  have hW_mat : (W : Matrix ι ι ℂ) = c • (1 : Matrix ι ι ℂ) := by
    apply Matrix.toEuclideanLin.injective
    ext v i
    have hv := hW_vec v
    rw [applyUnitary_eq_toEuclideanLin] at hv
    rw [hv, toEuclideanLin_ofLp]
    simp [Matrix.smul_mulVec, one_mulVec]
  obtain ⟨θ, hθ⟩ := exists_exp_mul_I_of_norm_eq_one hc_norm
  exact (eqUpToPhase_iff 1 W).mpr ⟨θ, by simpa [hθ] using hW_mat⟩

/-- **Proposition 3 (`n`-qubit statement)** (`prop:two mixed state to identity`,
`main.tex:511-513`, `886-899`): any `n`-qubit unitary `W` fixing two matrices `ρ` and `σ` with
nondegenerate eigenvalues and mutually nonorthogonal eigenvectors (in particular, full-rank mixed
states) satisfies `W = e^{i θ} I`. In particular, `{ρ, σ}` is a sufficient 2-state training
dataset (`R_U(V) = 0`). -/
theorem prop_two_mixed_states_to_identity {n : ℕ}
    (W : unitaryGroup (QubitBasis n) ℂ)
    (ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (hρ_nondeg : HasNondegenerateEigenvalues ρ)
    (hσ_nondeg : HasNondegenerateEigenvalues σ)
    (hnonorth : EigenvectorsNonorthogonal ρ σ)
    (hWρ : conjUnitary W ρ = ρ) (hWσ : conjUnitary W σ = σ) :
    EqUpToPhase (1 : unitaryGroup (QubitBasis n) ℂ) W :=
  prop_two_mixed_states_to_identity_general W ρ σ hρ_nondeg hσ_nondeg hnonorth hWρ hWσ

/-- Two matrices satisfying the spectral hypotheses of Proposition 3 (in particular, two full-rank
mixed states with nondegenerate eigenvalues and mutually nonorthogonal eigenvectors) form a
sufficient training dataset of size `2`. -/
theorem isSufficientDataset_two_mixed_states {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ σ : Matrix ι ι ℂ)
    (hρ_nondeg : HasNondegenerateEigenvalues ρ)
    (hσ_nondeg : HasNondegenerateEigenvalues σ)
    (hnonorth : EigenvectorsNonorthogonal ρ σ) :
    IsSufficientDataset ![ρ, σ] := by
  rw [isSufficientDataset_iff_distinguishesUnitaries, distinguishesUnitaries_iff]
  intro W hW
  exact prop_two_mixed_states_to_identity_general W ρ σ hρ_nondeg hσ_nondeg hnonorth (hW 0) (hW 1)

/-- Explicit DFT unitary matrix `F_{a, b} = N^{-1/2} exp(2 π i e(a) e(b) / N)` on any finite
nonempty index type `ι`. -/
private def dftMatrix (ι : Type*) [Fintype ι] : Matrix ι ι ℂ :=
  let N : ℕ := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  Matrix.of fun a b ↦
    (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * ((e a).1 * (e b).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The DFT matrix is unitary for every nonempty finite index type `ι`. -/
private lemma dftMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    dftMatrix ι ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff']
  set N : ℕ := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let e : ι ≃ Fin N := Fintype.equivFin ι
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ m : ι,
      (star (dftMatrix ι)) j m * dftMatrix ι m k =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (((2 * Real.pi * ((e k).1 - (e j).1 : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.I)) ^ (e m).1 := by
    intro m
    change starRingEnd ℂ (dftMatrix ι m j) * dftMatrix ι m k = _
    simp only [dftMatrix, of_apply, map_mul, Complex.conj_ofReal]
    have hconj_exp :
        starRingEnd ℂ (Complex.exp (((2 * Real.pi * ((e m).1 * (e j).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.I)) =
        Complex.exp (-(((2 * Real.pi * ((e m).1 * (e j).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.I)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hconj_exp]
    have hsqrt : (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hNr_pos.le]
    have hexp :
        Complex.exp (-(((2 * Real.pi * ((e m).1 * (e j).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.I)) *
        Complex.exp (((2 * Real.pi * ((e m).1 * (e k).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.I) =
        (Complex.exp (((2 * Real.pi * ((e k).1 - (e j).1 : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.I)) ^ (e m).1 := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(((2 * Real.pi * ((e m).1 * (e j).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.I)) *
          ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((e m).1 * (e k).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
              Complex.I))
        = ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(((2 * Real.pi * ((e m).1 * (e j).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
              Complex.I)) *
              Complex.exp (((2 * Real.pi * ((e m).1 * (e k).1 : ℕ) / (N : ℝ) : ℝ) : ℂ) *
                Complex.I)) := by ring
      _ = _ := by rw [hsqrt, hexp]
  simp_rw [hterm, ← Finset.mul_sum]
  set ω : ℂ := Complex.exp (((2 * Real.pi * ((e k).1 - (e j).1 : ℝ) / (N : ℝ) : ℝ) : ℂ) *
    Complex.I)
  have hsum_fin : ∑ m : ι, ω ^ (e m).1 = ∑ r ∈ Finset.range N, ω ^ r := by
    calc ∑ m : ι, ω ^ (e m).1
        = ∑ r : Fin N, ω ^ r.1 := Equiv.sum_comp e (fun r : Fin N ↦ ω ^ r.1)
      _ = ∑ r ∈ Finset.range N, ω ^ r := Fin.sum_univ_eq_sum_range (fun r ↦ ω ^ r) N
  rw [hsum_fin]
  by_cases hjk : j = k
  · subst hjk
    have hω1 : ω = 1 := by simp [ω]
    simp only [hω1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ↓reduceIte, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne')
  · simp only [hjk, ↓reduceIte]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨z, hz⟩ := h1
      have hre : (2 * Real.pi * ((e k).1 - (e j).1 : ℝ) / (N : ℝ)) = z * (2 * Real.pi) := by
        have him := congrArg Complex.im hz
        simpa [mul_comm] using him
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hdiv : ((e k).1 - (e j).1 : ℝ) / (N : ℝ) = (z : ℝ) := by
        have h' : (2 * Real.pi) * (((e k).1 - (e j).1 : ℝ) / (N : ℝ)) =
            (2 * Real.pi) * (z : ℝ) := by
          calc (2 * Real.pi) * (((e k).1 - (e j).1 : ℝ) / (N : ℝ))
              = 2 * Real.pi * ((e k).1 - (e j).1 : ℝ) / (N : ℝ) := by ring
            _ = (z : ℝ) * (2 * Real.pi) := hre
            _ = (2 * Real.pi) * (z : ℝ) := by ring
        exact mul_left_cancel₀ hpi h'
      have hdiff_int : ((e k).1 : ℤ) - ((e j).1 : ℤ) = z * (N : ℤ) := by
        have hmul : ((e k).1 : ℝ) - ((e j).1 : ℝ) = (z : ℝ) * (N : ℝ) := by
          field_simp [hNr_pos.ne'] at hdiv
          linarith
        exact_mod_cast hmul
      have hne_val : (e k).1 ≠ (e j).1 := fun hv ↦ hjk (e.injective (Fin.ext hv)).symm
      have hlt_k : ((e k).1 : ℤ) < (N : ℤ) := by exact_mod_cast (e k).2
      have hlt_j : ((e j).1 : ℤ) < (N : ℤ) := by exact_mod_cast (e j).2
      have hz0 : z = 0 := by
        by_contra hz
        rcases lt_or_gt_of_ne hz with hlt | hgt <;> nlinarith
      rw [hz0, zero_mul] at hdiff_int
      omega
    have hωN : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨((e k).1 : ℤ) - ((e j).1 : ℤ), ?_⟩
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      push_cast
      field_simp [hNc]
    rw [geom_sum_eq hω_ne, hωN, sub_self, zero_div, mul_zero]

/-- Explicit non-vacuity and optimality (`t_min ≤ 2`) witness: for every nonempty finite index type
`ι` (in particular every `n`-qubit space `QubitBasis n`), there exist two full-rank density
matrices `ρ` and `σ` satisfying all hypotheses of Proposition 3, hence forming a sufficient
training dataset of size `2`. -/
theorem exists_sufficient_two_mixed_states {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ ρ σ : Matrix ι ι ℂ,
      IsDensityMatrix ρ ∧ ρ.PosDef ∧ HasNondegenerateEigenvalues ρ ∧
      IsDensityMatrix σ ∧ σ.PosDef ∧ HasNondegenerateEigenvalues σ ∧
      EigenvectorsNonorthogonal ρ σ ∧ IsSufficientDataset ![ρ, σ] := by
  set N : ℕ := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  let e : ι ≃ Fin N := Fintype.equivFin ι
  set S : ℝ := ∑ m : Fin N, ((m.1 : ℝ) + 1)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun m _ ↦ by positivity) Finset.univ_nonempty
  let w : ι → ℝ := fun i ↦ (((e i).1 : ℝ) + 1) / S
  have hw_pos : ∀ i : ι, 0 < w i := fun i ↦ div_pos (by positivity) hS_pos
  have hw_inj : Function.Injective w := by
    intro a b h
    have h1 : ((e a).1 : ℝ) + 1 = ((e b).1 : ℝ) + 1 := by
      have hmul := congrArg (· * S) h
      simpa [w, div_mul_cancel₀ _ hS_pos.ne'] using hmul
    have h2 : (e a).1 = (e b).1 := by
      exact_mod_cast (show ((e a).1 : ℝ) = ((e b).1 : ℝ) by linarith)
    exact e.injective (Fin.ext h2)
  have hw_sum : ∑ i : ι, w i = 1 := by
    calc ∑ i : ι, w i
        = (∑ i : ι, (((e i).1 : ℝ) + 1)) / S := (Finset.sum_div _ _ _).symm
      _ = S / S := by
          congr 1
          exact Equiv.sum_comp e (fun m : Fin N ↦ ((m.1 : ℝ) + 1))
      _ = 1 := div_self hS_pos.ne'
  let ρ : Matrix ι ι ℂ := diagonal fun i ↦ (w i : ℂ)
  let F : unitaryGroup ι ℂ := ⟨dftMatrix ι, dftMatrix_mem_unitaryGroup⟩
  let σ : Matrix ι ι ℂ := conjUnitary F ρ
  have hρ_posDef : ρ.PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    rw [Complex.zero_lt_real]
    exact hw_pos i
  have hρ_dm : IsDensityMatrix ρ := by
    refine ⟨hρ_posDef.posSemidef, ?_⟩
    rw [trace_diagonal]
    simpa [← Complex.ofReal_sum] using congrArg Complex.ofReal hw_sum
  have hσ_posDef : σ.PosDef := by
    change (conjUnitary F ρ).PosDef
    rw [conjUnitary_eq]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hρ_posDef.isHermitian.eq, Matrix.mul_assoc]
    · intro x hx
      have hFF : F.1 * F.1ᴴ = 1 :=
        (Matrix.star_eq_conjTranspose F.1) ▸ mem_unitaryGroup_iff.mp F.2
      have hFx_ne : F.1ᴴ *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        calc x = (1 : Matrix ι ι ℂ) *ᵥ x := (one_mulVec x).symm
          _ = (F.1 * F.1ᴴ) *ᵥ x := by rw [hFF]
          _ = F.1 *ᵥ (F.1ᴴ *ᵥ x) := (mulVec_mulVec x F.1 F.1ᴴ).symm
          _ = 0 := by rw [h0, mulVec_zero]
      have hquad : star x ⬝ᵥ (F.1 * ρ * F.1ᴴ) *ᵥ x =
          star (F.1ᴴ *ᵥ x) ⬝ᵥ ρ *ᵥ (F.1ᴴ *ᵥ x) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
        congr 1
        ext j
        simp [vecMul, mulVec, dotProduct, conjTranspose_apply, star_sum, mul_comm]
      rw [hquad]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hρ_posDef).2 hFx_ne
  have hσ_dm : IsDensityMatrix σ := by
    change IsDensityMatrix (conjUnitary F ρ)
    rw [conjUnitary_eq]
    exact hρ_dm.conj_unitary F.2
  -- Show both `ρ` and `σ` have injective eigenvalues and nonorthogonal eigenvectors.
  have hρ_herm : ρ.IsHermitian := hρ_posDef.isHermitian
  have hσ_herm : σ.IsHermitian := hσ_posDef.isHermitian
  have hρ_eig_char : ∀ u : EuclideanSpace ℂ ι, u ≠ 0 → (∃ a : ℂ, ρ.toEuclideanLin u = a • u) →
      ∃ (j : ι) (c : ℂ), c ≠ 0 ∧ u = c • EuclideanSpace.single j 1 := by
    intro u hu ⟨a, ha⟩
    have hex_j : ∃ j : ι, u.ofLp j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu
      ext j
      exact hall j
    obtain ⟨j, hj⟩ := hex_j
    have hcoord : ∀ k : ι, (w k : ℂ) * u.ofLp k = a * u.ofLp k := by
      intro k
      have hk := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp k) ha
      rw [toEuclideanLin_ofLp] at hk
      simpa [ρ, mulVec_diagonal] using hk
    have ha_eq : a = (w j : ℂ) := by
      have h0 : ((w j : ℂ) - a) * u.ofLp j = 0 := by linear_combination hcoord j
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hj)).symm
    refine ⟨j, u.ofLp j, hj, ?_⟩
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [EuclideanSpace.single]
    · have hk := hcoord k
      rw [ha_eq] at hk
      have h0 : ((w k : ℂ) - (w j : ℂ)) * u.ofLp k = 0 := by linear_combination hk
      have hne : (w k : ℂ) - (w j : ℂ) ≠ 0 := fun hs ↦
        hkj (hw_inj (Complex.ofReal_injective (sub_eq_zero.mp hs)))
      simp [EuclideanSpace.single, hkj, (mul_eq_zero.mp h0).resolve_left hne]
  have hσ_eig_char : ∀ v : EuclideanSpace ℂ ι, v ≠ 0 → (∃ b : ℂ, σ.toEuclideanLin v = b • v) →
      ∃ (k : ι) (d : ℂ), d ≠ 0 ∧ v = d • applyUnitary F (EuclideanSpace.single k 1) := by
    intro v hv ⟨b, hb⟩
    set u := applyUnitary F⁻¹ v
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hv
      have := congrArg (applyUnitary F) h0
      rw [← applyUnitary_mul, mul_inv_cancel, applyUnitary_one, applyUnitary_eq_toEuclideanLin,
        map_zero] at this
      exact this
    have hu_eig : ρ.toEuclideanLin u = b • u := by
      have hcomp : σ.toEuclideanLin v = applyUnitary F (ρ.toEuclideanLin u) := by
        ext i
        have hFinv_coe : ((F⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = F.1ᴴ :=
          Matrix.star_eq_conjTranspose F.1
        simp only [σ, conjUnitary_eq, applyUnitary_ofLp, toEuclideanLin_ofLp, u, mulVec_mulVec,
          Matrix.mul_assoc, hFinv_coe]
      rw [hcomp] at hb
      have h1 := congrArg (applyUnitary F⁻¹) hb
      rw [← applyUnitary_mul, inv_mul_cancel, applyUnitary_one] at h1
      rw [applyUnitary_eq_toEuclideanLin, map_smul, ← applyUnitary_eq_toEuclideanLin] at h1
      exact h1
    obtain ⟨k, d, hd, hu_eq⟩ := hρ_eig_char u hu_ne ⟨b, hu_eig⟩
    refine ⟨k, d, hd, ?_⟩
    have h1 := congrArg (applyUnitary F) hu_eq
    simp only [u] at h1
    rw [← applyUnitary_mul, mul_inv_cancel, applyUnitary_one] at h1
    rw [applyUnitary_eq_toEuclideanLin, map_smul, ← applyUnitary_eq_toEuclideanLin] at h1
    exact h1
  have hρ_nondeg : HasNondegenerateEigenvalues ρ := by
    refine (hasNondegenerateEigenvalues_iff ρ).mpr ⟨hρ_herm, ?_⟩
    intro a b hab
    obtain ⟨ja, ca, hca, ha_eq⟩ := hρ_eig_char (hρ_herm.eigenvectorBasis a)
      (hρ_herm.eigenvectorBasis.orthonormal.ne_zero a)
      ⟨hρ_herm.eigenvalues a, isHermitian_toEuclideanLin_eigenvectorBasis hρ_herm a⟩
    obtain ⟨jb, cb, hcb, hb_eq⟩ := hρ_eig_char (hρ_herm.eigenvectorBasis b)
      (hρ_herm.eigenvectorBasis.orthonormal.ne_zero b)
      ⟨hρ_herm.eigenvalues b, isHermitian_toEuclideanLin_eigenvectorBasis hρ_herm b⟩
    have hwa : (hρ_herm.eigenvalues a : ℂ) = (w ja : ℂ) := by
      have h1 := isHermitian_toEuclideanLin_eigenvectorBasis hρ_herm a
      rw [ha_eq, map_smul] at h1
      have h2 := congrArg (fun u : EuclideanSpace ℂ ι ↦ u.ofLp ja) h1
      simp only [PiLp.smul_apply, smul_eq_mul] at h2
      rw [toEuclideanLin_ofLp] at h2
      have h2' : ca * (w ja : ℂ) = (hρ_herm.eigenvalues a : ℂ) * ca := by
        simpa [ρ, mulVec_diagonal, EuclideanSpace.single] using h2
      have h0 : ca * ((w ja : ℂ) - (hρ_herm.eigenvalues a : ℂ)) = 0 := by linear_combination h2'
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hca)).symm
    have hwb : (hρ_herm.eigenvalues b : ℂ) = (w jb : ℂ) := by
      have h1 := isHermitian_toEuclideanLin_eigenvectorBasis hρ_herm b
      rw [hb_eq, map_smul] at h1
      have h2 := congrArg (fun u : EuclideanSpace ℂ ι ↦ u.ofLp jb) h1
      simp only [PiLp.smul_apply, smul_eq_mul] at h2
      rw [toEuclideanLin_ofLp] at h2
      have h2' : cb * (w jb : ℂ) = (hρ_herm.eigenvalues b : ℂ) * cb := by
        simpa [ρ, mulVec_diagonal, EuclideanSpace.single] using h2
      have h0 : cb * ((w jb : ℂ) - (hρ_herm.eigenvalues b : ℂ)) = 0 := by linear_combination h2'
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hcb)).symm
    have hjj : ja = jb := hw_inj (Complex.ofReal_injective (by rw [← hwa, ← hwb, hab]))
    by_contra hne_ab
    have horth : inner ℂ (hρ_herm.eigenvectorBasis a) (hρ_herm.eigenvectorBasis b) = 0 :=
      hρ_herm.eigenvectorBasis.orthonormal.2 hne_ab
    rw [ha_eq, hb_eq, hjj, inner_smul_left, inner_smul_right] at horth
    have h1 : inner ℂ (EuclideanSpace.single jb (1 : ℂ))
        (EuclideanSpace.single jb (1 : ℂ)) = 1 := by
      simp [EuclideanSpace.single]
    rw [h1, mul_one] at horth
    exact mul_ne_zero (star_ne_zero.mpr hca) hcb horth
  have hσ_nondeg : HasNondegenerateEigenvalues σ := by
    refine (hasNondegenerateEigenvalues_iff σ).mpr ⟨hσ_herm, ?_⟩
    intro a b hab
    obtain ⟨ka, ca, hca, ha_eq⟩ := hσ_eig_char (hσ_herm.eigenvectorBasis a)
      (hσ_herm.eigenvectorBasis.orthonormal.ne_zero a)
      ⟨hσ_herm.eigenvalues a, isHermitian_toEuclideanLin_eigenvectorBasis hσ_herm a⟩
    obtain ⟨kb, cb, hcb, hb_eq⟩ := hσ_eig_char (hσ_herm.eigenvectorBasis b)
      (hσ_herm.eigenvectorBasis.orthonormal.ne_zero b)
      ⟨hσ_herm.eigenvalues b, isHermitian_toEuclideanLin_eigenvectorBasis hσ_herm b⟩
    have hact : ∀ m : ι, σ.toEuclideanLin (applyUnitary F (EuclideanSpace.single m 1)) =
        (w m : ℂ) • applyUnitary F (EuclideanSpace.single m 1) := by
      intro m
      ext i
      have hFF : F.1ᴴ * F.1 = 1 :=
        (Matrix.star_eq_conjTranspose F.1) ▸ mem_unitaryGroup_iff'.mp F.2
      have hρs : ρ *ᵥ (EuclideanSpace.single m (1 : ℂ)).ofLp =
          (w m : ℂ) • (EuclideanSpace.single m (1 : ℂ)).ofLp := by
        ext r
        simp only [ρ, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single]
        by_cases hrm : r = m <;> simp [hrm]
      simp only [σ, conjUnitary_eq, toEuclideanLin_ofLp, applyUnitary_ofLp, PiLp.smul_apply,
        smul_eq_mul]
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hFF, Matrix.mul_one, ← mulVec_mulVec,
        hρs, mulVec_smul]
      rfl
    have hsingle_ne : ∀ m : ι, applyUnitary F (EuclideanSpace.single m (1 : ℂ)) ≠ 0 := by
      intro m h0
      have h1 := congrArg (fun u ↦ inner ℂ u u) h0
      rw [inner_applyUnitary, inner_zero_right] at h1
      simp [EuclideanSpace.single] at h1
    have hwa : (hσ_herm.eigenvalues a : ℂ) = (w ka : ℂ) := by
      have h1 := isHermitian_toEuclideanLin_eigenvectorBasis hσ_herm a
      rw [ha_eq, map_smul, hact ka, smul_smul, smul_smul] at h1
      have hcoeff : ca * (w ka : ℂ) = (hσ_herm.eigenvalues a : ℂ) * ca :=
        smul_left_injective ℂ (hsingle_ne ka) h1
      have h0 : ca * ((w ka : ℂ) - (hσ_herm.eigenvalues a : ℂ)) = 0 := by linear_combination hcoeff
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hca)).symm
    have hwb : (hσ_herm.eigenvalues b : ℂ) = (w kb : ℂ) := by
      have h1 := isHermitian_toEuclideanLin_eigenvectorBasis hσ_herm b
      rw [hb_eq, map_smul, hact kb, smul_smul, smul_smul] at h1
      have hcoeff : cb * (w kb : ℂ) = (hσ_herm.eigenvalues b : ℂ) * cb :=
        smul_left_injective ℂ (hsingle_ne kb) h1
      have h0 : cb * ((w kb : ℂ) - (hσ_herm.eigenvalues b : ℂ)) = 0 := by linear_combination hcoeff
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hcb)).symm
    have hkk : ka = kb := hw_inj (Complex.ofReal_injective (by rw [← hwa, ← hwb, hab]))
    by_contra hne_ab
    have horth : inner ℂ (hσ_herm.eigenvectorBasis a) (hσ_herm.eigenvectorBasis b) = 0 :=
      hσ_herm.eigenvectorBasis.orthonormal.2 hne_ab
    rw [ha_eq, hb_eq, hkk, inner_smul_left, inner_smul_right, inner_applyUnitary] at horth
    have h1 : inner ℂ (EuclideanSpace.single kb (1 : ℂ))
        (EuclideanSpace.single kb (1 : ℂ)) = 1 := by
      simp [EuclideanSpace.single]
    rw [h1, mul_one] at horth
    exact mul_ne_zero (star_ne_zero.mpr hca) hcb horth
  have hnonorth : EigenvectorsNonorthogonal ρ σ := by
    rw [eigenvectorsNonorthogonal_iff]
    intro u v hu hv heu hev
    obtain ⟨j, c, hc, rfl⟩ := hρ_eig_char u hu heu
    obtain ⟨k, d, hd, rfl⟩ := hσ_eig_char v hv hev
    rw [inner_smul_left, inner_smul_right]
    have hFjk : inner ℂ (EuclideanSpace.single j (1 : ℂ))
        (applyUnitary F (EuclideanSpace.single k (1 : ℂ))) = dftMatrix ι j k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, applyUnitary_ofLp, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp only [F, mulVec, dotProduct, Pi.star_apply, EuclideanSpace.single]
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [hmk]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro m _ hmj; simp [EuclideanSpace.single, hmj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hFjk]
    have hF_ne : dftMatrix ι j k ≠ 0 := by
      simp only [dftMatrix, of_apply]
      refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr
        (Nat.cast_pos.mpr hN_pos)))
    exact mul_ne_zero (star_ne_zero.mpr hc) (mul_ne_zero hd hF_ne)
  exact ⟨ρ, σ, hρ_dm, hρ_posDef, hρ_nondeg, hσ_dm, hσ_posDef, hσ_nondeg, hnonorth,
    isSufficientDataset_two_mixed_states ρ σ hρ_nondeg hσ_nondeg hnonorth⟩

/-- Formalization note witness (`main.tex:512`): literal matrix equality `W = I` in Proposition 3
fails for `W = -I`, which fixes every pair `(ρ, σ)` while `-I ≠ I`. -/
theorem prop_two_mixed_states_literal_eq_false (n : ℕ)
    (ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    ∃ W : unitaryGroup (QubitBasis n) ℂ,
      conjUnitary W ρ = ρ ∧ conjUnitary W σ = σ ∧
      (W : Matrix (QubitBasis n) (QubitBasis n) ℂ) ≠ 1 := by
  have hneg_mem : (-(1 : Matrix (QubitBasis n) (QubitBasis n) ℂ)) ∈
      unitaryGroup (QubitBasis n) ℂ := by
    rw [mem_unitaryGroup_iff]
    simp
  let W : unitaryGroup (QubitBasis n) ℂ := ⟨-1, hneg_mem⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · simp [conjUnitary_eq, W]
  · simp [conjUnitary_eq, W]
  · intro heq
    have h := congrFun (congrFun heq (fun _ ↦ false)) (fun _ ↦ false)
    simp only [W, Matrix.neg_apply, one_apply_eq] at h
    norm_num at h

/-- Explicit joint counterexample witness to literal equality `W = I` in Proposition 3
(`main.tex:512`), exhibiting concrete `n`-qubit full-rank mixed states `ρ`, `σ` satisfying all
standing and local spectral hypotheses together with a unitary `W ≠ I` fixing both. -/
theorem exists_prop_two_mixed_states_literal_eq_counterexample (n : ℕ) :
    ∃ (ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (W : unitaryGroup (QubitBasis n) ℂ),
      IsDensityMatrix ρ ∧ ρ.PosDef ∧ HasNondegenerateEigenvalues ρ ∧
      IsDensityMatrix σ ∧ σ.PosDef ∧ HasNondegenerateEigenvalues σ ∧
      EigenvectorsNonorthogonal ρ σ ∧
      conjUnitary W ρ = ρ ∧ conjUnitary W σ = σ ∧
      (W : Matrix (QubitBasis n) (QubitBasis n) ℂ) ≠ 1 := by
  obtain ⟨ρ, σ, hρ_dm, hρ_pd, hρ_nd, hσ_dm, hσ_pd, hσ_nd, hno, _⟩ :=
    exists_sufficient_two_mixed_states (ι := QubitBasis n)
  obtain ⟨W, hWρ, hWσ, hWne⟩ := prop_two_mixed_states_literal_eq_false n ρ σ
  exact ⟨ρ, σ, W, hρ_dm, hρ_pd, hρ_nd, hσ_dm, hσ_pd, hσ_nd, hno, hWρ, hWσ, hWne⟩

end OptimalMixedResults

section SectionIIIOracles

/-- Binary quantum oracle `U_f (|x⟩ ⊗ |y⟩) = |x⟩ ⊗ |y ⊕ f(x)⟩` for a Boolean function
`f : QubitBasis n → Bool` (Section III.B, Eq. (11), `main.tex:637`). -/
def binaryOracle {n : ℕ} (f : QubitBasis n → Bool) :
    Matrix (QubitBasis n × Bool) (QubitBasis n × Bool) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = xor q.2 (f q.1) then 1 else 0

/-- The binary quantum oracle `U_f` is unitary (`main.tex:639`). -/
theorem binaryOracle_mem_unitaryGroup {n : ℕ} (f : QubitBasis n → Bool) :
    binaryOracle f ∈ unitaryGroup (QubitBasis n × Bool) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ r : QubitBasis n × Bool,
      (star (binaryOracle f)) p r * binaryOracle f r q =
        if r = (p.1, xor p.2 (f p.1)) ∧ p = q then 1 else 0 := by
    intro r
    change starRingEnd ℂ (binaryOracle f r p) * binaryOracle f r q = _
    simp only [binaryOracle, of_apply]
    by_cases h1 : r.1 = p.1 ∧ r.2 = xor p.2 (f p.1)
    · by_cases h2 : r.1 = q.1 ∧ r.2 = xor q.2 (f q.1)
      · have hpq1 : p.1 = q.1 := h1.1.symm.trans h2.1
        have hpq2 : p.2 = q.2 := by
          have hx : xor p.2 (f p.1) = xor q.2 (f p.1) := by
            rw [← hpq1] at h2; exact h1.2.symm.trans h2.2
          cases hp : p.2 <;> cases hq : q.2 <;> cases hf : f p.1 <;> simp_all
        have hpq : p = q := Prod.ext hpq1 hpq2
        have hr : r = (p.1, xor p.2 (f p.1)) := Prod.ext h1.1 h1.2
        simp [hpq, hr]
      · have hnot : ¬(r = (p.1, xor p.2 (f p.1)) ∧ p = q) := by
          rintro ⟨_, rfl⟩
          exact h2 h1
        simp only [h2, hnot, ↓reduceIte, mul_zero]
    · have hnot : ¬(r = (p.1, xor p.2 (f p.1)) ∧ p = q) := by
        rintro ⟨rfl, _⟩
        exact h1 ⟨rfl, rfl⟩
      simp [h1, hnot]
  simp_rw [hterm]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq]

/-- Phase quantum oracle `U_p |x⟩ = (-1)^{f(x)} |x⟩` (Section III.B, Eq. (12), `main.tex:641`). -/
def phaseOracle {n : ℕ} (f : QubitBasis n → Bool) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  diagonal fun x ↦ if f x then (-1 : ℂ) else 1

/-- The phase quantum oracle `U_p` is unitary (`main.tex:641`). -/
theorem phaseOracle_mem_unitaryGroup {n : ℕ} (f : QubitBasis n → Bool) :
    phaseOracle f ∈ unitaryGroup (QubitBasis n) ℂ := by
  rw [phaseOracle, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;>
  · ext x
    by_cases hfx : f x <;> simp [hfx]

/-- Grover diffusion operator `D = 2 |+⟩⟨+|^{\otimes n} - I` (Section III.B, `main.tex:646`). -/
def groverDiffusion (n : ℕ) : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (2 : ℂ) • (Matrix.of fun _ _ ↦ ((2 : ℂ)⁻¹) ^ n) - 1

/-- The Grover diffusion operator `D` is unitary (`main.tex:646`). -/
theorem groverDiffusion_mem_unitaryGroup (n : ℕ) :
    groverDiffusion n ∈ unitaryGroup (QubitBasis n) ℂ := by
  let P : Matrix (QubitBasis n) (QubitBasis n) ℂ := Matrix.of fun _ _ ↦ ((2 : ℂ)⁻¹) ^ n
  have hP_herm : Pᴴ = P := by
    ext x y
    simp [P, conjTranspose_apply]
  have hP_sq : P * P = P := by
    ext x y
    simp only [Matrix.mul_apply, P, of_apply, Finset.sum_const, Finset.card_univ, card_qubitBasis,
      nsmul_eq_mul]
    have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
    push_cast
    rw [inv_pow]
    field_simp [h2]
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hD_herm : (groverDiffusion n)ᴴ = groverDiffusion n := by
    change ((2 : ℂ) • P - 1)ᴴ = (2 : ℂ) • P - 1
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hP_herm]
    norm_num
  rw [hD_herm]
  change ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1
  rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP_sq, smul_smul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end SectionIIIOracles

end Papers.arxiv_2203_00546
