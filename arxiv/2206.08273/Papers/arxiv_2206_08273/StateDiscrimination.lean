module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_08273.SampleConcentration

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Quantum State Discrimination for Parameterized Quantum Circuit Encoding

Formalization under standard Lean axioms of POVM quantum state discrimination (`arXiv:2206.08273v1`,
Sec. 3.2, Eqs. (12)–(13), Prop. 5), with a counterexample refuting the post-sampling optimal POVM
bound when `M ≪ 2 ^ n`, and repaired bounds for fixed POVMs and population-average states.

## Main declarations

- POVMs: `IsPOVM`, `isPOVM_def`, `isPOVM_iff`, `IsPOVM.posSemidef`, `IsPOVM.sum_eq_one`,
  `IsPOVM.isHermitian`, `IsPOVM.one_sub_posSemidef`, `IsPOVM.eigenvalues_mem_Icc`,
  `IsPOVM.abs_eigenvalues_le_one`, `isPOVM_pi_single`, `norm_apply_le_one_of_posSemidef_one_sub`,
  `povmSuccessProb`, `povmSuccessProb_def`, `optimalPovmSuccessProb`,
  `optimalPovmSuccessProb_def`, `povmSuccessProb_mem_Icc`, `optimalPovmSuccessProb_ge`,
  `optimalPovmSuccessProb_le_one`.
- Rank & polynomial POVMs: `evolveState_pureState`, `u3EtgEncodedState_eq_pureState`,
  `card_nonzero_eigenvalues_empiricalAverageState_le`, `one_sub_pow_mul_le_inv`,
  `isPOVM_one_sub_pow`, `re_trace_one_sub_pow_le`, `observableExpectation_pow_one_sub_le`,
  `observableExpectation_one_sub_pow_ge`.
- Proposition 5 counterexample & repairs: `expected_optimalPovmSuccessProb_le`,
  `fixedPOVM_discrimination_concentration_sharp`, `fixedPOVM_discrimination_concentration`,
  `prop_quantum_state_discrimination_counterexample_of_unitary`,
  `prop_quantum_state_discrimination_counterexample`.

## Formalization notes

- **Proposition 5 (`arXiv_v1.tex`)**: Maximizes the POVM *after* sampling `M` states per class.
  For `M ≪ 2 ^ n` (`n = 14`, `D = 25`, `K = 2`, `M = 1000`, `σ₀ = 1`, `ε = 1 / 4`),
  `E₀ = 1 - (1 - ρ̄₀) ^ k` refutes this post-sampling bound
  (`prop_quantum_state_discrimination_counterexample`). Repaired via population-average optimal
  POVM (`expected_optimalPovmSuccessProb_le`) and fixed-POVM concentration
  (`fixedPOVM_discrimination_concentration_sharp`, `fixedPOVM_discrimination_concentration`).
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

/-! ### POVMs and Optimal Discrimination Success Probability -/

section POVM

/-- A finite positive operator-valued measure (POVM) on `ι` indexed by `K`. -/
def IsPOVM {K ι : Type*} [Fintype K] [DecidableEq ι]
    (E : K → Matrix ι ι ℂ) : Prop := (∀ k : K, (E k).PosSemidef) ∧ ∑ k : K, E k = 1

/-- Definitional equality for `IsPOVM`. -/
theorem isPOVM_def {K ι : Type*} [Fintype K] [DecidableEq ι]
    (E : K → Matrix ι ι ℂ) : IsPOVM E = ((∀ k, (E k).PosSemidef) ∧ ∑ k, E k = 1) := by rfl

/-- Characterization of `IsPOVM`. -/
theorem isPOVM_iff {K ι : Type*} [Fintype K] [DecidableEq ι]
    {E : K → Matrix ι ι ℂ} : IsPOVM E ↔ (∀ k, (E k).PosSemidef) ∧ ∑ k, E k = 1 := by rfl

/-- Each element of a POVM is positive semidefinite. -/
theorem IsPOVM.posSemidef {K ι : Type*} [Fintype K] [DecidableEq ι]
    {E : K → Matrix ι ι ℂ} (hE : IsPOVM E) (k : K) : (E k).PosSemidef := hE.1 k

/-- The elements of a POVM sum to the identity matrix. -/
theorem IsPOVM.sum_eq_one {K ι : Type*} [Fintype K] [DecidableEq ι]
    {E : K → Matrix ι ι ℂ} (hE : IsPOVM E) : ∑ k : K, E k = 1 := hE.2

/-- Each element of a POVM is Hermitian. -/
theorem IsPOVM.isHermitian {K ι : Type*} [Fintype K] [DecidableEq ι]
    {E : K → Matrix ι ι ℂ} (hE : IsPOVM E) (k : K) : (E k).IsHermitian :=
  (hE.posSemidef k).isHermitian

/-- For any POVM `E` and index `k`, `1 - E k` is positive semidefinite. -/
theorem IsPOVM.one_sub_posSemidef {K ι : Type*} [Fintype K] [DecidableEq ι]
    {E : K → Matrix ι ι ℂ} (hE : IsPOVM E) (k : K) : (1 - E k).PosSemidef := by
  classical
  have hsub : 1 - E k = ∑ j ∈ Finset.univ.erase k, E j := by
    have hsum := hE.sum_eq_one
    rw [← Finset.add_sum_erase Finset.univ E (Finset.mem_univ k)] at hsum
    exact (eq_sub_of_add_eq' hsum).symm
  rw [hsub]; exact Finset.sum_induction E (fun A ↦ A.PosSemidef) (fun _ _ hA hB ↦ hA.add hB)
    Matrix.PosSemidef.zero fun j _ ↦ hE.posSemidef j

/-- Every eigenvalue of every POVM element lies in `[0, 1]`. -/
theorem IsPOVM.eigenvalues_mem_Icc {K ι : Type*} [Fintype K] [Fintype ι] [DecidableEq ι]
    {E : K → Matrix ι ι ℂ} (hE : IsPOVM E) (k : K) (i : ι) :
    (hE.isHermitian k).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(hE.posSemidef k).eigenvalues_nonneg i,
    (isHermitian_posSemidef_sub_iff_eigenvalues_le (hE.isHermitian k) 1).mp
      (by simpa only [one_smul] using hE.one_sub_posSemidef k) i⟩

/-- Every eigenvalue of every POVM element has absolute value at most `1`. -/
theorem IsPOVM.abs_eigenvalues_le_one {K ι : Type*} [Fintype K] [Fintype ι] [DecidableEq ι]
    {E : K → Matrix ι ι ℂ} (hE : IsPOVM E) (k : K) (i : ι) :
    |(hE.isHermitian k).eigenvalues i| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hE.eigenvalues_mem_Icc k i).1], (hE.eigenvalues_mem_Icc k i).2⟩

/-- The trivial POVM assigning `1` to `k₀` and `0` to all other outcomes. -/
theorem isPOVM_pi_single {K ι : Type*} [Fintype K] [DecidableEq K] [DecidableEq ι]
    (k₀ : K) : IsPOVM (fun k ↦ if k = k₀ then (1 : Matrix ι ι ℂ) else 0) := by
  refine isPOVM_iff.mpr ⟨fun k ↦ ?_, by simp⟩
  split_ifs <;> [exact Matrix.PosSemidef.one; exact Matrix.PosSemidef.zero]

/-- Every entry of `M` satisfying `0 ≤ M ≤ 1` in the Loewner order has norm at most `1`. -/
theorem norm_apply_le_one_of_posSemidef_one_sub {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) (i j : ι) :
    ‖M i j‖ ≤ 1 := by
  have hdiag (k : ι) : 0 ≤ (M k k).re ∧ (M k k).im = 0 ∧ (M k k).re ≤ 1 := by
    have hk := RCLike.nonneg_iff.mp (hM.diag_nonneg (i := k))
    have hk1 := (RCLike.nonneg_iff.mp (hM1.diag_nonneg (i := k))).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
      RCLike.re_eq_complex_re, sub_nonneg] at hk1
    exact ⟨hk.1, hk.2, hk1⟩
  have hdet := (RCLike.nonneg_iff.mp (hM.submatrix ![i, j]).det_nonneg).1
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
  have hji : M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq j) i).symm
  have hprod : (M i i * M j j).re = (M i i).re * (M j j).re := by
    simp [Complex.mul_re, (hdiag i).2.1, (hdiag j).2.1]
  have hsq : (M i j * M j i).re = ‖M i j‖ ^ 2 := by
    rw [hji, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [RCLike.re_eq_complex_re, Complex.sub_re, hprod, hsq, sub_nonneg] at hdet
  have hsq1 : ‖M i j‖ ^ 2 ≤ 1 := hdet.trans
    ((mul_le_mul (hdiag i).2.2 (hdiag j).2.2 (hdiag j).1 zero_le_one).trans_eq (one_mul 1))
  nlinarith [norm_nonneg (M i j)]

/-- Average discrimination success probability `(1 / |K|) * ∑ k, Re Tr(E k * ρ k)`. -/
noncomputable def povmSuccessProb {K ι : Type*} [Fintype K] [Fintype ι]
    (E ρ : K → Matrix ι ι ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k : K, observableExpectation (E k) (ρ k)

/-- Definitional expansion of `povmSuccessProb`. -/
theorem povmSuccessProb_def {K ι : Type*} [Fintype K] [Fintype ι] (E ρ : K → Matrix ι ι ℂ) :
    povmSuccessProb E ρ = (Fintype.card K : ℝ)⁻¹ * ∑ k : K, observableExpectation (E k) (ρ k) :=
  by rfl

/-- Optimal POVM discrimination success probability `sup_E p_succ(E, ρ)` over all POVMs `E`. -/
noncomputable def optimalPovmSuccessProb {K ι : Type*} [Fintype K] [Fintype ι] [DecidableEq ι]
    (ρ : K → Matrix ι ι ℂ) : ℝ :=
  sSup { p : ℝ | ∃ E : K → Matrix ι ι ℂ, IsPOVM E ∧ p = povmSuccessProb E ρ }

/-- Definitional expansion of `optimalPovmSuccessProb`. -/
theorem optimalPovmSuccessProb_def {K ι : Type*} [Fintype K] [Fintype ι] [DecidableEq ι]
    (ρ : K → Matrix ι ι ℂ) : optimalPovmSuccessProb ρ =
      sSup { p : ℝ | ∃ E : K → Matrix ι ι ℂ, IsPOVM E ∧ p = povmSuccessProb E ρ } := by rfl

/-- The discrimination success probability of any POVM on density matrices lies in `[0, 1]`. -/
theorem povmSuccessProb_mem_Icc {K ι : Type*} [Fintype K] [Nonempty K] [Fintype ι] [DecidableEq ι]
    {E ρ : K → Matrix ι ι ℂ} (hE : IsPOVM E) (hρ : ∀ k : K, (ρ k).IsDensityMatrix) :
    povmSuccessProb E ρ ∈ Set.Icc (0 : ℝ) 1 := by
  have hterm (k : K) := observableExpectation_mem_Icc_of_posSemidef
    (hE.posSemidef k) (hE.one_sub_posSemidef k) (hρ k)
  have hKpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  rw [povmSuccessProb_def]
  refine ⟨mul_nonneg (inv_nonneg.mpr hKpos.le) (Finset.sum_nonneg fun k _ ↦ (hterm k).1), ?_⟩
  rw [inv_mul_le_one₀ hKpos]; exact (Finset.sum_le_sum fun k _ ↦ (hterm k).2).trans_eq (by simp)

/-- Any POVM achieves success probability at most `optimalPovmSuccessProb`. -/
theorem optimalPovmSuccessProb_ge {K ι : Type*} [Fintype K] [Fintype ι] [DecidableEq ι]
    {E ρ : K → Matrix ι ι ℂ} (hE : IsPOVM E) :
    povmSuccessProb E ρ ≤ optimalPovmSuccessProb ρ := by
  rw [optimalPovmSuccessProb_def]
  refine le_csSup ⟨(Fintype.card K : ℝ)⁻¹ * ∑ k : K, ∑ i : ι, ∑ j : ι, ‖ρ k j i‖, ?_⟩
    ⟨E, hE, rfl⟩
  rintro p ⟨E', hE', rfl⟩
  rw [povmSuccessProb_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rw [observableExpectation_def, Matrix.trace, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ (Complex.re_le_norm _).trans ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).trans_le <|
    mul_le_of_le_one_left (norm_nonneg _)
      (norm_apply_le_one_of_posSemidef_one_sub (hE'.posSemidef k) (hE'.one_sub_posSemidef k) i j)

/-- The optimal POVM discrimination success probability on density matrices is at most `1`. -/
theorem optimalPovmSuccessProb_le_one {K ι : Type*} [Fintype K] [Fintype ι] [DecidableEq ι]
    {ρ : K → Matrix ι ι ℂ} (hρ : ∀ k : K, (ρ k).IsDensityMatrix) :
    optimalPovmSuccessProb ρ ≤ 1 := by
  rw [optimalPovmSuccessProb_def]; refine Real.sSup_le ?_ zero_le_one
  rintro p ⟨E, hE, rfl⟩
  cases isEmpty_or_nonempty K with
  | inl _ => simp [povmSuccessProb_def]
  | inr _ => exact (povmSuccessProb_mem_Icc hE hρ).2

end POVM

/-! ### Rank Bound and Polynomial POVMs -/

section RankAndPolyPOVM

/-- Unitary evolution of a pure state `pureState ψ` equals `pureState (U *ᵥ ψ)`. -/
theorem evolveState_pureState {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    evolveState U (pureState ψ) = pureState (U *ᵥ ψ) := by
  ext r c
  simp only [evolveState_apply, pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The encoded state `u3EtgEncodedState x Etg` is `pureState` of the circuit ket. -/
theorem u3EtgEncodedState_eq_pureState {n D : ℕ} (x : Fin n → Fin D → Fin 3 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    u3EtgEncodedState x Etg = pureState (u3EtgUnitary n D x Etg *ᵥ zeroKet n) := by
  rw [u3EtgEncodedState_def, zeroState_def, evolveState_pureState]

/-- The number of nonzero eigenvalues of an empirical average of `M` pure states is at most `M`.
-/
theorem card_nonzero_eigenvalues_empiricalAverageState_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (ψ : Fin M → ι → ℂ)
    (hA : (empiricalAverageState (fun m ↦ pureState (ψ m))).IsHermitian)
    [DecidablePred fun i : ι ↦ hA.eigenvalues i ≠ 0] :
    (Finset.univ.filter fun i : ι ↦ hA.eigenvalues i ≠ 0).card ≤ M := by
  let A := empiricalAverageState (fun m ↦ pureState (ψ m))
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ hA.eigenvalues i ≠ 0
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 :=
    star_eq_conjTranspose U ▸ Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let u : S → (ι → ℂ) := fun i j ↦ U j i.1
  have hu_dot (i₁ i₂ : S) : star (u i₁) ⬝ᵥ u i₂ = if i₁ = i₂ then 1 else 0 := by
    have he := congrFun (congrFun hUU i₁.1) i₂.1
    rw [Matrix.mul_apply, Matrix.one_apply] at he
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans <|
      he.trans (if_congr Subtype.ext_iff.symm rfl rfl)
  have hu_lin : LinearIndependent ℂ u := by
    rw [linearIndependent_iff']; intro s g hg i₀ _
    have h0 : star (u i₀) ⬝ᵥ (∑ i ∈ s, g i • u i) = 0 := by rw [hg, dotProduct_zero]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, hu_dot, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq] at h0
    split_ifs at h0; exact h0
  have hu_eig (i : S) : A *ᵥ u i = (hA.eigenvalues i.1 : ℂ) • u i := by
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
    dsimp only [A]; conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hUu : Uᴴ *ᵥ u i = Pi.single i.1 (1 : ℂ) := by
      ext k; have h1 : (Uᴴ *ᵥ u i) k = (Uᴴ * U) k i.1 := by
        simp [u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [h1, hUU, Matrix.one_apply, Pi.single_apply]
    rw [hUu, diagonal_mulVec_single]; ext j
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, u]
    dsimp only [U]; ring
  let V : Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range ψ)
  have hu_mem (i : S) : u i ∈ V := by
    have hlam : (hA.eigenvalues i.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp i.2).2
    have hAu : A *ᵥ u i ∈ V := by
      have hAeq : A = ((M : ℝ)⁻¹ : ℂ) • ∑ m : Fin M, pureState (ψ m) := by
        rw [show A = empiricalAverageState (fun m ↦ pureState (ψ m)) from rfl,
          empiricalAverageState_def, Fintype.card_fin]
      rw [hAeq, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.smul_sum]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      have hterm : (((M : ℝ)⁻¹ : ℂ) • (pureState (ψ m) *ᵥ u i)) =
          (((M : ℝ)⁻¹ : ℂ) * (star (ψ m) ⬝ᵥ u i)) • ψ m := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, pureState_apply,
          Pi.star_apply, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (Finset.sum_mul _ _ _).symm
      rw [hterm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [show u i = (hA.eigenvalues i.1 : ℂ)⁻¹ • (A *ᵥ u i) by
      rw [hu_eig, smul_smul, inv_mul_cancel₀ hlam, one_smul]]
    exact Submodule.smul_mem _ _ hAu
  have hfin : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range ψ)
  have hrange : (Set.range ψ : Set (ι → ℂ)) = ↑(Finset.univ.image ψ) := by simp
  have huV : LinearIndependent ℂ (fun i : S ↦ (⟨u i, hu_mem i⟩ : V)) :=
    hu_lin.of_comp V.subtype
  have hcard : S.card ≤ M := by
    refine (Fintype.card_coe S ▸ huV.fintype_card_le_finrank).trans ?_
    calc Module.finrank ℂ V
        = Module.finrank ℂ (Submodule.span ℂ (↑(Finset.univ.image ψ) : Set (ι → ℂ))) := by
            rw [← hrange]
      _ ≤ (Finset.univ.image ψ).card := (finrank_span_le_card (R := ℂ) _).trans_eq (by simp)
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = M := Fintype.card_fin M
  exact hcard

/-- For `lam ∈ [0, 1]` and `k > 0`, `(1 - lam) ^ k * lam ≤ k⁻¹`. -/
theorem one_sub_pow_mul_le_inv {lam : ℝ} {k : ℕ} (hk : 0 < k) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (1 - lam) ^ k * lam ≤ (k : ℝ)⁻¹ := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbern : (k : ℝ) * lam ≤ (1 + lam) ^ k := by
    linarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ lam) k]
  have hprod : (1 - lam) ^ k * ((k : ℝ) * lam) ≤ 1 := calc
    (1 - lam) ^ k * ((k : ℝ) * lam) ≤ (1 - lam) ^ k * (1 + lam) ^ k :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg (sub_nonneg.mpr h1) k)
    _ = (1 - lam ^ 2) ^ k := by rw [← mul_pow]; congr 1; ring
    _ ≤ 1 ^ k := pow_le_pow_left₀ (by nlinarith) (by nlinarith) k
    _ = 1 := one_pow k
  rw [← one_div, le_div_iff₀ hkpos]; linarith

private lemma unitary_conj_diagonal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (hVV : Vᴴ * V = 1) (hVV' : V * Vᴴ = 1) (d : ι → ℂ) :
    ∀ k : ℕ, (V * diagonal d * Vᴴ) ^ k = V * diagonal (fun i ↦ d i ^ k) * Vᴴ
  | 0 => by simpa [pow_zero] using hVV'.symm
  | k + 1 => by
    rw [pow_succ, unitary_conj_diagonal_pow V hVV hVV' d k]
    calc (V * diagonal (fun i ↦ d i ^ k) * Vᴴ) * (V * diagonal d * Vᴴ)
        = V * (diagonal (fun i ↦ d i ^ k) * (Vᴴ * V) * diagonal d) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i ↦ d i ^ (k + 1)) * Vᴴ := by
          rw [hVV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp [pow_succ]

private lemma densityMatrix_eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsDensityMatrix) (i : ι) :
    hA.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hA.posSemidef.eigenvalues_nonneg i, ?_⟩
  have hsum : ∑ j : ι, hA.isHermitian.eigenvalues j = 1 := by
    have hre := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    rw [hA.trace, Complex.one_re, Complex.re_sum] at hre; simpa using hre.symm
  exact (Finset.single_le_sum (fun j _ ↦ hA.posSemidef.eigenvalues_nonneg j)
    (Finset.mem_univ i)).trans_eq hsum

private lemma one_sub_pow_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsDensityMatrix) (k : ℕ) :
    let V := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    let lam := hA.isHermitian.eigenvalues
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ A = V * diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ ∧
    (1 - A) ^ k = V * diagonal (fun i ↦ (((1 - lam i) ^ k : ℝ) : ℂ)) * Vᴴ ∧
    (1 - (1 - A) ^ k) = V * diagonal (fun i ↦ ((1 - (1 - lam i) ^ k : ℝ) : ℂ)) * Vᴴ := by
  intro V lam
  have hVV : Vᴴ * V = 1 :=
    star_eq_conjTranspose V ▸ Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hVV' : V * Vᴴ = 1 :=
    star_eq_conjTranspose V ▸ Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hAspec : A = V * diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ := by
    simpa [V, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.isHermitian.spectral_theorem
  have h1V : (1 : Matrix ι ι ℂ) = V * diagonal (fun _ ↦ (1 : ℂ)) * Vᴴ := by
    rw [diagonal_one, Matrix.mul_one, hVV']
  have h1m : 1 - A = V * diagonal (fun i ↦ ((1 - lam i : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [h1V, hAspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]; congr 2; ext i; simp [Complex.ofReal_sub]
  have hpow : (1 - A) ^ k = V * diagonal (fun i ↦ (((1 - lam i) ^ k : ℝ) : ℂ)) * Vᴴ := by
    rw [h1m, unitary_conj_diagonal_pow V hVV hVV' _ k]; congr 2; ext i; simp [Complex.ofReal_pow]
  have hcomp : 1 - (1 - A) ^ k =
      V * diagonal (fun i ↦ ((1 - (1 - lam i) ^ k : ℝ) : ℂ)) * Vᴴ := by
    nth_rw 1 [h1V]; rw [hpow, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    congr 2; ext i; simp [Complex.ofReal_sub]
  exact ⟨hVV, hVV', hAspec, hpow, hcomp⟩

/-- For any density matrix `A` and `k : ℕ`, `![1 - (1 - A) ^ k, (1 - A) ^ k]` is a 2-outcome
POVM. -/
theorem isPOVM_one_sub_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsDensityMatrix) (k : ℕ) :
    IsPOVM ![1 - (1 - A) ^ k, (1 - A) ^ k] := by
  rcases one_sub_pow_spectral hA k with ⟨_, _, _, hpow, hcomp⟩
  have hlam (i : ι) : 0 ≤ (1 - hA.isHermitian.eigenvalues i) ^ k ∧
      (1 - hA.isHermitian.eigenvalues i) ^ k ≤ 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr (densityMatrix_eigenvalues_mem_Icc hA i).2) k,
      pow_le_one₀ (sub_nonneg.mpr (densityMatrix_eigenvalues_mem_Icc hA i).2)
        (sub_le_self 1 (densityMatrix_eigenvalues_mem_Icc hA i).1)⟩
  refine isPOVM_iff.mpr ⟨fun j ↦ ?_, by simp [Fin.sum_univ_two]⟩
  fin_cases j
  · simp only [hcomp]; refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    rw [posSemidef_diagonal_iff]; exact fun i ↦ Complex.zero_le_real.mpr (sub_nonneg.mpr (hlam i).2)
  · simp only [hpow]; refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    rw [posSemidef_diagonal_iff]; exact fun i ↦ Complex.zero_le_real.mpr (hlam i).1

private lemma sum_eigenvalue_filter_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) [DecidablePred fun i : ι ↦ hA.eigenvalues i ≠ 0]
    (f : ℝ → ℝ) (hf0 : f 0 = 0) {c : ℝ} (hc : ∀ i : ι, f (hA.eigenvalues i) ≤ c) :
    ∑ i : ι, f (hA.eigenvalues i) ≤
      ((Finset.univ.filter fun i : ι ↦ hA.eigenvalues i ≠ 0).card : ℝ) * c := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ hA.eigenvalues i ≠ 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ hA.eigenvalues i ≠ 0),
      f (hA.eigenvalues i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hi0 : hA.eigenvalues i = 0 := by simpa using (Finset.mem_filter.mp hi).2
    rw [hi0, hf0]
  rw [hzero, add_zero]; exact (Finset.sum_le_sum fun i _ ↦ hc i).trans_eq (by simp)

/-- The real trace of `1 - (1 - A) ^ k` is bounded above by the number of nonzero eigenvalues of
`A`. -/
theorem re_trace_one_sub_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsDensityMatrix)
    [DecidablePred fun i : ι ↦ hA.isHermitian.eigenvalues i ≠ 0] (k : ℕ) :
    ((1 - (1 - A) ^ k).trace).re ≤
      ((Finset.univ.filter fun i : ι ↦ hA.isHermitian.eigenvalues i ≠ 0).card : ℝ) := by
  rcases one_sub_pow_spectral hA k with ⟨hVV, _, _, _, hcomp⟩
  have htr : ((1 - (1 - A) ^ k).trace).re =
      ∑ i : ι, (1 - (1 - hA.isHermitian.eigenvalues i) ^ k) := by
    rw [hcomp, Matrix.trace_mul_cycle, hVV, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [htr]
  refine (sum_eigenvalue_filter_le hA.isHermitian (fun x ↦ 1 - (1 - x) ^ k) (by simp) fun i ↦ ?_)
    |>.trans_eq (mul_one _)
  linarith [pow_nonneg (sub_nonneg.mpr (densityMatrix_eigenvalues_mem_Icc hA i).2) k]

/-- For `k > 0`, `Tr((1 - A) ^ k * A).re ≤ rank(A) / k`. -/
theorem observableExpectation_pow_one_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsDensityMatrix)
    [DecidablePred fun i : ι ↦ hA.isHermitian.eigenvalues i ≠ 0] {k : ℕ} (hk : 0 < k) :
    observableExpectation ((1 - A) ^ k) A ≤
      ((Finset.univ.filter fun i : ι ↦ hA.isHermitian.eigenvalues i ≠ 0).card : ℝ) / k := by
  rcases one_sub_pow_spectral hA k with ⟨hVV, _, hAspec, hpow, _⟩
  let V := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let D1 : Matrix ι ι ℂ := diagonal fun i ↦ (((1 - hA.isHermitian.eigenvalues i) ^ k : ℝ) : ℂ)
  let DA : Matrix ι ι ℂ := diagonal fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)
  have hmul : ((1 - A) ^ k * A).trace = ∑ i : ι,
      (((1 - hA.isHermitian.eigenvalues i) ^ k * hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    calc ((1 - A) ^ k * A).trace
        = ((V * D1 * Vᴴ) * A).trace := congrArg (fun M ↦ (M * A).trace) hpow
      _ = ((V * D1 * Vᴴ) * (V * DA * Vᴴ)).trace :=
          congrArg (fun M ↦ ((V * D1 * Vᴴ) * M).trace) hAspec
      _ = (V * (D1 * (Vᴴ * V) * DA) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (D1 * DA).trace := by
          rw [hVV, Matrix.mul_one, Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
      _ = _ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [observableExpectation_def, hmul, Complex.re_sum]
  simp_rw [Complex.ofReal_re, div_eq_mul_inv]
  exact sum_eigenvalue_filter_le hA.isHermitian (fun x ↦ (1 - x) ^ k * x) (by simp) fun i ↦
    one_sub_pow_mul_le_inv hk (densityMatrix_eigenvalues_mem_Icc hA i).1
      (densityMatrix_eigenvalues_mem_Icc hA i).2

/-- Complement bound: `1 - rank(A) / k ≤ observableExpectation (1 - (1 - A) ^ k) A` for `k > 0`.
-/
theorem observableExpectation_one_sub_pow_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsDensityMatrix)
    [DecidablePred fun i : ι ↦ hA.isHermitian.eigenvalues i ≠ 0] {k : ℕ} (hk : 0 < k) :
    1 - ((Finset.univ.filter fun i : ι ↦ hA.isHermitian.eigenvalues i ≠ 0).card : ℝ) / k ≤
      observableExpectation (1 - (1 - A) ^ k) A := by
  have h1 := observableExpectation_pow_one_sub_le hA hk
  have hsum : observableExpectation (1 - (1 - A) ^ k) A +
      observableExpectation ((1 - A) ^ k) A = 1 := by
    simp [observableExpectation_def, Matrix.sub_mul, Matrix.trace_sub, hA.trace]
  linarith

end RankAndPolyPOVM

/-! ### Repaired Proposition 5 Bounds and Counterexample -/

section StateDiscriminationBounds

private lemma continuous_u3EtgEncodedState {n D : ℕ}
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Continuous (fun x : Fin n → Fin D → Fin 3 → ℝ ↦ u3EtgEncodedState x Etg) :=
  continuous_matrix fun r c ↦ continuous_u3EtgEncodedState_entry Etg r c

private lemma continuous_empiricalAverage_u3 (α : Type*) [TopologicalSpace α] {n D M : ℕ}
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ)
    (coord : Fin M → Fin n → Fin D → Fin 3 → α → ℝ)
    (hcoord : ∀ m j d c, Continuous (coord m j d c)) :
    Continuous (fun a : α ↦ empiricalAverageState (fun m : Fin M ↦
      u3EtgEncodedState (fun j d c ↦ coord m j d c a) Etg)) := by
  simp_rw [empiricalAverageState_def]
  refine (continuous_const_smul _).comp (continuous_finsetSum Finset.univ fun m _ ↦ ?_)
  exact (continuous_u3EtgEncodedState Etg).comp (continuous_pi fun j ↦ continuous_pi fun d ↦
    continuous_pi fun c ↦ hcoord m j d c)

private lemma povmSuccessProb_expected_le {n D K : ℕ} (hK : 0 < K)
    (μ σ : Fin K → Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ k j d c, σ₀ ≤ σ k j d c)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ))
    {E : Fin K → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hE : IsPOVM E) :
    povmSuccessProb E (fun k ↦ expectedU3EtgState n D (μ k) (σ k) Etg) ≤ (K : ℝ)⁻¹ + ε / 2 := by
  have hB0 : 0 ≤ ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (Real.exp_nonneg _)
  have hdiff (k : Fin K) : |observableExpectation (E k)
      (expectedU3EtgState n D (μ k) (σ k) Etg - maxMixedState n)| ≤ ε / 2 := by
    rw [observableExpectation_def]
    exact abs_re_trace_sub_maxMixedState_le_half_eps (hE.isHermitian k)
      (hE.abs_eigenvalues_le_one k) (isDensityMatrix_expectedU3EtgState (μ k) (σ k) hEtg) hB0
      hε.1.le (exp_neg_depth_mul_sq_le_of_depth_ge hσ₀ hε hD)
      (petzRenyiD2_expectedU3EtgState_le (μ k) (σ k) hEtg hσ₀.le (hσ k))
  have hsum_mm : ∑ k : Fin K, observableExpectation (E k) (maxMixedState n) = 1 := by
    simp_rw [observableExpectation_def, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
      hE.sum_eq_one, Matrix.one_mul, maxMixedState_trace, Complex.one_re]
  have hsplit : povmSuccessProb E (fun k ↦ expectedU3EtgState n D (μ k) (σ k) Etg) =
      (K : ℝ)⁻¹ + (K : ℝ)⁻¹ * ∑ k : Fin K, observableExpectation (E k)
        (expectedU3EtgState n D (μ k) (σ k) Etg - maxMixedState n) := by
    rw [povmSuccessProb_def, Fintype.card_fin]
    have hterm (k : Fin K) : observableExpectation (E k) (expectedU3EtgState n D (μ k) (σ k) Etg) =
        observableExpectation (E k) (maxMixedState n) + observableExpectation (E k)
          (expectedU3EtgState n D (μ k) (σ k) Etg - maxMixedState n) := by
      simp [observableExpectation_def, Matrix.mul_sub, Matrix.trace_sub]
    simp_rw [hterm, Finset.sum_add_distrib, hsum_mm, mul_add, mul_one]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have herr : (K : ℝ)⁻¹ * ∑ k : Fin K, observableExpectation (E k)
      (expectedU3EtgState n D (μ k) (σ k) Etg - maxMixedState n) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans (hdiff k))
      (inv_nonneg.mpr hKpos.le)).trans_eq (by simp [hKpos.ne'])
  linarith

/-- Population-average repaired Proposition 5: for the expected $U3$-Etg encoded states
`expectedU3EtgState n D (μ k) (σ k) Etg`, optimal POVM success probability is `≤ 1 / K + ε / 2`.
-/
theorem expected_optimalPovmSuccessProb_le {n D K : ℕ} (hK : 0 < K)
    (μ σ : Fin K → Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ k j d c, σ₀ ≤ σ k j d c)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    optimalPovmSuccessProb (fun k ↦ expectedU3EtgState n D (μ k) (σ k) Etg) ≤
      (K : ℝ)⁻¹ + ε / 2 := by
  rw [optimalPovmSuccessProb_def]
  refine Real.sSup_le ?_ (add_nonneg (by positivity) (div_nonneg hε.1.le zero_le_two))
  rintro p ⟨E, hE, rfl⟩; exact povmSuccessProb_expected_le hK μ σ hEtg hσ₀ hσ hε hD hE

/-- Fixed-POVM empirical concentration (sharp form): for any fixed POVM `E`, with probability at
least `1 - exp (-K * M * ε ^ 2 / 2)`, empirical success probability is at most `1 / K + ε`. -/
theorem fixedPOVM_discrimination_concentration_sharp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {X : Fin K × Fin M × Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin K → Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ k m j d c, HasLaw (X (k, m, j, d, c))
      (gaussianReal (μ k j d c) ⟨(σ k j d c) ^ 2, sq_nonneg (σ k j d c)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ k j d c, σ₀ ≤ σ k j d c)
    {E : Fin K → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hE : IsPOVM E)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    1 - Real.exp (-(K : ℝ) * (M : ℝ) * ε ^ 2 / 2) ≤
      P.real {ω | povmSuccessProb E (fun k ↦ empiricalAverageState (fun m ↦
        u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg)) ≤ (K : ℝ)⁻¹ + ε} := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let e : Fin K × Fin M ≃ Fin (K * M) := finProdFinEquiv
  let obsCLM (k : Fin K) : Matrix (QubitIndex n) (QubitIndex n) ℂ →L[ℝ] ℝ :=
    { toFun := fun A ↦ observableExpectation (E k) A,
      map_add' := fun _ _ ↦ by simp [observableExpectation_def, Matrix.mul_add, Matrix.trace_add],
      map_smul' := fun _ _ ↦ by simp [observableExpectation_def, Matrix.trace_smul],
      cont := by
        simp_rw [observableExpectation_def]
        exact Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace }
  let g (idx : Fin (K * M)) (u : Fin n × Fin D × Fin 3 → ℝ) : ℝ :=
    observableExpectation (E (e.symm idx).1) (u3EtgEncodedState (fun j d c ↦ u (j, d, c)) Etg)
  have hg_cont (idx : Fin (K * M)) : Continuous (g idx) :=
    (obsCLM (e.symm idx).1).continuous.comp ((continuous_u3EtgEncodedState Etg).comp
      (continuous_pi fun j ↦ continuous_pi fun d ↦ continuous_pi fun c ↦ continuous_apply _))
  let fX : Fin (K * M) × (Fin n × Fin D × Fin 3) → Fin K × Fin M × Fin n × Fin D × Fin 3 :=
    fun p ↦ ((e.symm p.1).1, (e.symm p.1).2, p.2.1, p.2.2.1, p.2.2.2)
  have hfX_inj : Function.Injective fX := fun ⟨i₁, j₁, d₁, c₁⟩ ⟨i₂, j₂, d₂, c₂⟩ h ↦ by
    simp only [fX, Prod.mk.injEq] at h; cases e.symm.injective (Prod.ext h.1 h.2.1); simp_all
  let X' : Fin (K * M) × (Fin n × Fin D × Fin 3) → Ω → ℝ := fun p ↦ X (fX p)
  have hX'_indep : iIndepFun X' P := hX_indep.precomp hfX_inj
  have hmX' : ∀ p, AEMeasurable (X' p) P := fun p ↦ (hX_law _ _ _ _ _).aemeasurable
  let Y : Fin (K * M) → Ω → ℝ := fun idx ω ↦ g idx (fun p ↦ X' (idx, p) ω)
  have hY_indep : iIndepFun Y P :=
    iIndepFun_comp_blocks hX'_indep hmX' fun idx ↦ (hg_cont idx).measurable
  have hHoeff := hoeffding_empiricalMean_sub_integral_le (Nat.mul_pos hK hM) hY_indep
    (fun idx ↦ (hg_cont idx).aemeasurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun p ↦ hmX' (idx, p)))
    (fun idx ↦ Filter.Eventually.of_forall fun ω ↦ observableExpectation_mem_Icc_of_posSemidef
      (hE.posSemidef _) (hE.one_sub_posSemidef _) (isDensityMatrix_u3EtgEncodedState _ hEtg))
    (div_nonneg hε.1.le zero_le_two)
  rw [show -2 * ((K * M : ℕ) : ℝ) * (ε / 2) ^ 2 / (1 - (0 : ℝ)) ^ 2 =
      -(K : ℝ) * (M : ℝ) * ε ^ 2 / 2 by push_cast; ring] at hHoeff
  have hY_mean (idx : Fin (K * M)) : P[Y idx] = observableExpectation (E (e.symm idx).1)
      (expectedU3EtgState n D (μ (e.symm idx).1) (σ (e.symm idx).1) Etg) := by
    let k := (e.symm idx).1; let m := (e.symm idx).2
    let fkm : Fin n × Fin D × Fin 3 → Fin K × Fin M × Fin n × Fin D × Fin 3 :=
      fun p ↦ (k, m, p.1, p.2.1, p.2.2)
    have hfkm : Function.Injective fkm := fun _ _ h ↦ by simpa [fkm] using h
    have hint := integrable_u3EtgEncodedState
      (fun p ↦ (hX_law k m p.1 p.2.1 p.2.2).aemeasurable) hEtg
    have hmean := integral_u3EtgEncodedState_eq (hX_indep.precomp hfkm)
      (fun j d c ↦ hX_law k m j d c) hEtg
    change ∫ ω, obsCLM k (u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg) ∂P =
      obsCLM k (expectedU3EtgState n D (μ k) (σ k) Etg)
    rw [(obsCLM k).integral_comp_comm hint, hmean]
  have hPop := povmSuccessProb_expected_le hK μ σ hEtg hσ₀ hσ hε hD hE
  refine hHoeff.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hEmp : ((K * M : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (K * M), Y idx ω =
      povmSuccessProb E (fun k ↦ empiricalAverageState (fun m ↦
        u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg)) := by
    rw [povmSuccessProb_def, Fintype.card_fin]
    simp_rw [observableExpectation_empiricalAverageState, Fintype.card_fin, ← Finset.mul_sum,
      ← mul_assoc]
    rw [mul_comm (K : ℝ)⁻¹ (M : ℝ)⁻¹, ← mul_inv, ← Nat.cast_mul, mul_comm M K]
    dsimp only [Y, g, X', fX]
    rw [Equiv.sum_comp e.symm (fun p : Fin K × Fin M ↦ observableExpectation (E p.1)
      (u3EtgEncodedState (fun j d c ↦ X (p.1, p.2, j, d, c) ω) Etg)), Fintype.sum_prod_type]
  have hExp : ((K * M : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (K * M), P[Y idx] =
      povmSuccessProb E (fun k ↦ expectedU3EtgState n D (μ k) (σ k) Etg) := by
    rw [povmSuccessProb_def, Fintype.card_fin]; simp_rw [hY_mean]
    rw [Equiv.sum_comp e.symm (fun p : Fin K × Fin M ↦
        observableExpectation (E p.1) (expectedU3EtgState n D (μ p.1) (σ p.1) Etg)),
      Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Nat.cast_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; field_simp [hM0]
  rw [Finset.sum_sub_distrib, mul_sub, hEmp, hExp] at hω; linarith

/-- Fixed-POVM empirical concentration (paper-rate corollary): for any fixed POVM `E`, with
probability at least `1 - 2 * exp (-M * ε ^ 2 / 8)`, empirical success probability is `≤ 1 / K + ε`.
-/
theorem fixedPOVM_discrimination_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {X : Fin K × Fin M × Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin K → Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ k m j d c, HasLaw (X (k, m, j, d, c))
      (gaussianReal (μ k j d c) ⟨(σ k j d c) ^ 2, sq_nonneg (σ k j d c)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ k j d c, σ₀ ≤ σ k j d c)
    {E : Fin K → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hE : IsPOVM E)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤
      P.real {ω | povmSuccessProb E (fun k ↦ empiricalAverageState (fun m ↦
        u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg)) ≤ (K : ℝ)⁻¹ + ε} := by
  have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpow : -(K : ℝ) * (M : ℝ) * ε ^ 2 / 2 ≤ -(M : ℝ) * ε ^ 2 / 8 := by
    have hm : 0 ≤ (M : ℝ) * ε ^ 2 := by positivity
    nlinarith
  have hexp_le : Real.exp (-(K : ℝ) * (M : ℝ) * ε ^ 2 / 2) ≤
      2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) :=
    (Real.exp_le_exp.mpr hpow).trans (le_mul_of_one_le_left (Real.exp_nonneg _) one_le_two)
  linarith [fixedPOVM_discrimination_concentration_sharp hK hM hX_indep hX_law hEtg hσ₀ hσ hE hε hD]

private lemma observableExpectation_eq_sum {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    observableExpectation A B =
      ∑ r : ι, ∑ c : ι, ((A r c).re * (B c r).re - (A r c).im * (B c r).im) := by
  simp [observableExpectation_def, Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]

private lemma integrable_obs_entry_term {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Ω → Matrix ι ι ℂ} (hAm : AEMeasurable A P) (hBm : AEMeasurable B P)
    (hAb : ∀ ω r c, ‖A ω r c‖ ≤ 1) (hBb : ∀ ω c r, ‖B ω c r‖ ≤ 1) (r c : ι) :
    Integrable (fun ω ↦ (A ω r c).re * (B ω c r).re - (A ω r c).im * (B ω c r).im) P := by
  have hA := (Matrix.measurable_apply (i := r) (j := c)).comp_aemeasurable hAm
  have hB := (Matrix.measurable_apply (i := c) (j := r)).comp_aemeasurable hBm
  refine Integrable.of_bound
    ((((Complex.continuous_re.measurable.comp_aemeasurable hA).mul
        (Complex.continuous_re.measurable.comp_aemeasurable hB)).sub
      ((Complex.continuous_im.measurable.comp_aemeasurable hA).mul
        (Complex.continuous_im.measurable.comp_aemeasurable hB))).aestronglyMeasurable)
    2 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 := (Complex.abs_re_le_norm _).trans (hAb ω r c)
  have h2 := (Complex.abs_im_le_norm _).trans (hAb ω r c)
  have h3 := (Complex.abs_re_le_norm _).trans (hBb ω c r)
  have h4 := (Complex.abs_im_le_norm _).trans (hBb ω c r)
  rw [Real.norm_eq_abs]
  calc |(A ω r c).re * (B ω c r).re - (A ω r c).im * (B ω c r).im|
      ≤ |(A ω r c).re| * |(B ω c r).re| + |(A ω r c).im| * |(B ω c r).im| :=
        (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ 1 * 1 + 1 * 1 := by gcongr
    _ = 2 := by norm_num

private lemma integrable_observableExpectation_of_bound {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Ω → Matrix ι ι ℂ} (hAm : AEMeasurable A P) (hBm : AEMeasurable B P)
    (hAb : ∀ ω r c, ‖A ω r c‖ ≤ 1) (hBb : ∀ ω c r, ‖B ω c r‖ ≤ 1) :
    Integrable (fun ω ↦ observableExpectation (A ω) (B ω)) P := by
  simp_rw [observableExpectation_eq_sum]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun c _ ↦ integrable_obs_entry_term hAm hBm hAb hBb r c

private def matrixEntryCLM' {ι : Type*} (c r : ι) : Matrix ι ι ℂ →L[ℝ] ℂ where
  toFun M := M c r; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem c r

private lemma integral_indep_proj_mul {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Matrix ι ι ℂ}
    (hIndep : IndepFun A B P) (hAm : AEMeasurable A P)
    {p : Matrix ι ι ℂ → ℝ} {q : Matrix ι ι ℂ →L[ℝ] ℝ}
    (hp : Measurable p) (hpb : ∀ ω, |p (A ω)| ≤ 1) (hBint : Integrable B P) :
    Integrable (fun ω ↦ p (A ω) * q (B ω)) P ∧
      Integrable (fun ω ↦ p (A ω) * q (∫ ω', B ω' ∂P)) P ∧
      ∫ ω, p (A ω) * q (B ω) ∂P = ∫ ω, p (A ω) * q (∫ ω', B ω' ∂P) ∂P := by
  have hpA : Integrable (fun ω ↦ p (A ω)) P :=
    Integrable.of_bound (hp.comp_aemeasurable hAm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa using hpb ω)
  have hqB : Integrable (fun ω ↦ q (B ω)) P := q.integrable_comp hBint
  have hind := hIndep.comp hp q.continuous.measurable
  have hmul := hind.integral_mul_eq_mul_integral hpA.aestronglyMeasurable hqB.aestronglyMeasurable
  simp only [Pi.mul_apply, Function.comp_apply] at hmul
  exact ⟨hind.integrable_mul hpA hqB, hpA.mul_const _,
    by rw [hmul, integral_mul_const, q.integral_comp_comm hBint]⟩

private lemma integral_observableExpectation_of_indepFun {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Matrix ι ι ℂ} (hIndep : IndepFun A B P)
    (hAm : AEMeasurable A P) (hBm : AEMeasurable B P)
    (hAb : ∀ ω r c, ‖A ω r c‖ ≤ 1) (hBb : ∀ ω c r, ‖B ω c r‖ ≤ 1) (hBint : Integrable B P) :
    ∫ ω, observableExpectation (A ω) (B ω) ∂P =
      ∫ ω, observableExpectation (A ω) (∫ ω', B ω' ∂P) ∂P := by
  let Bbar : Matrix ι ι ℂ := ∫ ω', B ω' ∂P
  have hB_e := integrable_matrix_iff.mp hBint
  have hBbar_b (_ : Ω) (c r : ι) : ‖Bbar c r‖ ≤ 1 := by
    rw [show Bbar c r = ∫ ω, B ω c r ∂P from matrix_integral_apply hB_e c r]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono (hB_e c r).norm (integrable_const 1) fun ω' ↦ hBb ω' c r).trans_eq (by simp)
  have hintL (r c : ι) := integrable_obs_entry_term hAm hBm hAb hBb r c
  have hintR (r c : ι) := integrable_obs_entry_term hAm aemeasurable_const hAb hBbar_b r c
  simp_rw [observableExpectation_eq_sum]
  rw [integral_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦ hintL r c,
    integral_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦ hintR r c]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun c _ ↦ hintL r c,
    integral_finsetSum Finset.univ fun c _ ↦ hintR r c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let qre : Matrix ι ι ℂ →L[ℝ] ℝ := Complex.reCLM.comp (matrixEntryCLM' c r)
  let qim : Matrix ι ι ℂ →L[ℝ] ℝ := Complex.imCLM.comp (matrixEntryCLM' c r)
  have hre := integral_indep_proj_mul hIndep hAm (p := fun M ↦ (M r c).re) (q := qre)
    (Complex.continuous_re.measurable.comp (Matrix.measurable_apply (i := r) (j := c)))
    (fun ω ↦ (Complex.abs_re_le_norm _).trans (hAb ω r c)) hBint
  have him := integral_indep_proj_mul hIndep hAm (p := fun M ↦ (M r c).im) (q := qim)
    (Complex.continuous_im.measurable.comp (Matrix.measurable_apply (i := r) (j := c)))
    (fun ω ↦ (Complex.abs_im_le_norm _).trans (hAb ω r c)) hBint
  change ∫ ω, ((A ω r c).re * qre (B ω) - (A ω r c).im * qim (B ω)) ∂P =
    ∫ ω, ((A ω r c).re * qre Bbar - (A ω r c).im * qim Bbar) ∂P
  rw [integral_sub hre.1 him.1, integral_sub hre.2.1 him.2.1, hre.2.2, him.2.2]

private lemma card_nonzero_eigenvalues_eq_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    [DecidablePred fun i ↦ hA.eigenvalues i ≠ 0]
    [DecidablePred fun i ↦ hB.eigenvalues i ≠ 0] :
    (Finset.univ.filter fun i ↦ hA.eigenvalues i ≠ 0).card =
      (Finset.univ.filter fun i ↦ hB.eigenvalues i ≠ 0).card := by subst h; convert rfl

private lemma pi_eval_indep_and_law {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (Measure.pi ν) ∧
    iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) (Measure.pi ν) ∧
    (∀ i, HasLaw (fun ω : ι → ℝ ↦ ω i) (ν i) (Measure.pi ν)) :=
  ⟨inferInstance, iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id),
    fun i ↦ (measurePreserving_eval ν i).hasLaw⟩

/-- General counterexample to unrestricted post-sampling Proposition 5 (`arXiv_v1.tex`) for any
unitary entangling layers `Etg`: for `n = 14`, `D = 25`, `K = 2`, `M = 1000`, `σ₀ = 1`, `ε = 1 / 4`,
all standing assumptions hold while
`P.real {optimalPovmSuccessProb ≤ 1 / K + ε} < 1 - 2 * exp (-M * ε ^ 2 / 8)`. -/
theorem prop_quantum_state_discrimination_counterexample_of_unitary
    (Etg : Fin (25 - 1) → Matrix (QubitIndex 14) (QubitIndex 14) ℂ)
    (hEtg : ∀ i : Fin (25 - 1), (Etg i)ᴴ * Etg i = 1) :
    let n : ℕ := 14; let D : ℕ := 25; let K : ℕ := 2; let M : ℕ := 1000
    let σ₀ : ℝ := 1; let ε : ℝ := 1 / 4
    let Ω := Fin K × Fin M × Fin n × Fin D × Fin 3 → ℝ
    let P : Measure Ω := Measure.pi fun _ : Fin K × Fin M × Fin n × Fin D × Fin 3 ↦
      gaussianReal (0 : ℝ) ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
    (ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < σ₀ ∧
      (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) ∧
    iIndepFun (fun p (ω : Ω) ↦ ω p) P ∧
    (∀ k' m j d c, HasLaw (fun ω : Ω ↦ ω (k', m, j, d, c))
      (gaussianReal (0 : ℝ) ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) ∧
    (∀ i : Fin (D - 1), (Etg i)ᴴ * Etg i = 1) ∧
    P.real {ω : Ω | optimalPovmSuccessProb (fun k' : Fin K ↦
      empiricalAverageState (fun m : Fin M ↦
        u3EtgEncodedState (fun j d c ↦ ω (k', m, j, d, c)) Etg)) ≤ (K : ℝ)⁻¹ + ε} <
      1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
  classical
  intro n D K M σ₀ ε Ω P
  let ν : Fin K × Fin M × Fin n × Fin D × Fin 3 → Measure ℝ :=
    fun _ ↦ gaussianReal (0 : ℝ) ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hpi := @pi_eval_indep_and_law _ _ ν
    (fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
  have : IsProbabilityMeasure P := hpi.1
  have hX_indep : iIndepFun (fun p (ω : Ω) ↦ ω p) P := hpi.2.1
  have hX_law : ∀ k' m j d c, HasLaw (fun ω : Ω ↦ ω (k', m, j, d, c))
      (gaussianReal (0 : ℝ) ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P := fun k' m j d c ↦ hpi.2.2 (k', m, j, d, c)
  have hDepth : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hlog4 : Real.log (1 / ε) = 2 * Real.log 2 := by
      rw [show (1 / ε : ℝ) = 2 ^ 2 by norm_num [ε], Real.log_pow]; norm_num
    rw [hlog4]; norm_num [n, D, σ₀]; linarith
  refine ⟨⟨⟨by norm_num [ε], by norm_num [ε]⟩, by norm_num [σ₀], hDepth⟩,
    hX_indep, hX_law, hEtg, ?_⟩
  let kPow : ℕ := 100000
  let ρ (k' : Fin K) (ω : Ω) : Matrix (QubitIndex n) (QubitIndex n) ℂ :=
    empiricalAverageState (fun m : Fin M ↦
      u3EtgEncodedState (fun j d c ↦ ω (k', m, j, d, c)) Etg)
  let E₀ (ω : Ω) : Matrix (QubitIndex n) (QubitIndex n) ℂ := 1 - (1 - ρ 0 ω) ^ kPow
  let E₁ (ω : Ω) : Matrix (QubitIndex n) (QubitIndex n) ℂ := (1 - ρ 0 ω) ^ kPow
  have hρ_dm (k' : Fin K) (ω : Ω) : (ρ k' ω).IsDensityMatrix :=
    isDensityMatrix_empiricalAverageState fun _ ↦ isDensityMatrix_u3EtgEncodedState _ hEtg
  have hE_povm (ω : Ω) : IsPOVM ![E₀ ω, E₁ ω] := isPOVM_one_sub_pow (hρ_dm 0 ω) kPow
  have hrank (ω : Ω) : (Finset.univ.filter fun i : QubitIndex n ↦
      (hρ_dm 0 ω).isHermitian.eigenvalues i ≠ 0).card ≤ M := by
    let ψ (m : Fin M) := u3EtgUnitary n D (fun j d c ↦ ω (0, m, j, d, c)) Etg *ᵥ zeroKet n
    have hρ₀_eq : ρ 0 ω = empiricalAverageState (fun m : Fin M ↦ pureState (ψ m)) := by
      simp_rw [ρ, u3EtgEncodedState_eq_pureState, ψ]
    have hA : (empiricalAverageState (fun m : Fin M ↦ pureState (ψ m))).IsHermitian := by
      rw [← hρ₀_eq]; exact (hρ_dm 0 ω).isHermitian
    rw [card_nonzero_eigenvalues_eq_of_eq hρ₀_eq (hρ_dm 0 ω).isHermitian hA]
    exact card_nonzero_eigenvalues_empiricalAverageState_le ψ hA
  have hE₀_tr (ω : Ω) : ((E₀ ω).trace).re ≤ 1000 :=
    (re_trace_one_sub_pow_le (hρ_dm 0 ω) kPow).trans (by
      exact_mod_cast (hrank ω).trans (by norm_num [M]))
  have hE₀_ρ₀ (ω : Ω) : 99 / 100 ≤ observableExpectation (E₀ ω) (ρ 0 ω) := by
    have h1 := observableExpectation_one_sub_pow_ge (hρ_dm 0 ω) (by norm_num [kPow] : 0 < kPow)
    have hcard : ((Finset.univ.filter fun i : QubitIndex n ↦
        (hρ_dm 0 ω).isHermitian.eigenvalues i ≠ 0).card : ℝ) ≤ 1000 := by
      exact_mod_cast (hrank ω).trans (by norm_num [M])
    have hk : (kPow : ℝ) = 100000 := by norm_num [kPow]
    linarith
  let ρbar₁ := expectedU3EtgState n D (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 1) Etg
  have hE₀_ρbar₁ (ω : Ω) : observableExpectation (E₀ ω) ρbar₁ ≤ 1000 / 16384 + 1 / 8 := by
    have hBias := abs_re_trace_sub_maxMixedState_le_half_eps ((hE_povm ω).isHermitian 0)
      ((hE_povm ω).abs_eigenvalues_le_one 0) (isDensityMatrix_expectedU3EtgState _ _ hEtg)
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (Real.exp_nonneg _))
      (by norm_num [ε]) (exp_neg_depth_mul_sq_le_of_depth_ge (by norm_num [σ₀])
        ⟨by norm_num [ε], by norm_num [ε]⟩ hDepth)
      (petzRenyiD2_expectedU3EtgState_le (n := n) (D := D) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 1) hEtg
        (by norm_num [σ₀]) (fun _ _ _ ↦ le_rfl))
    have hmm : observableExpectation (E₀ ω) (maxMixedState n) ≤ 1000 / 16384 := by
      rw [observableExpectation_def, maxMixedState_def, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
        show ((2 : ℝ) ^ n)⁻¹ = (16384 : ℝ)⁻¹ by norm_num [n]]; linarith [hE₀_tr ω]
    have hsub : observableExpectation (E₀ ω) ρbar₁ -
        observableExpectation (E₀ ω) (maxMixedState n) ≤ ε / 2 := by
      rw [show observableExpectation (E₀ ω) ρbar₁ -
          observableExpectation (E₀ ω) (maxMixedState n) =
          ((E₀ ω * (ρbar₁ - maxMixedState n)).trace).re by
        simp [observableExpectation_def, Matrix.mul_sub, Matrix.trace_sub]]
      exact (le_abs_self _).trans hBias
    have hε2 : ε / 2 = 1 / 8 := by norm_num [ε]
    linarith
  have hρ_cont (k' : Fin K) : Continuous (ρ k') :=
    continuous_empiricalAverage_u3 Ω Etg (fun m j d c ω ↦ ω (k', m, j, d, c))
      fun _ _ _ _ ↦ continuous_apply _
  have hE₀_cont : Continuous E₀ :=
    continuous_const.sub ((continuous_const.sub (hρ_cont 0)).pow kPow)
  have hE₁_cont : Continuous E₁ := (continuous_const.sub (hρ_cont 0)).pow kPow
  have hmX : ∀ p, AEMeasurable (fun ω : Ω ↦ ω p) P := fun p ↦ (measurable_pi_apply p).aemeasurable
  have hρ₁_mean : ∫ ω, ρ 1 ω ∂P = ρbar₁ := by
    refine integral_empiricalAverageState_eq (by norm_num [M] : 0 < M)
      (fun m ↦ integrable_u3EtgEncodedState (fun p ↦ hmX (1, m, p.1, p.2.1, p.2.2)) hEtg)
      fun m ↦ ?_
    let f1m : Fin n × Fin D × Fin 3 → Fin K × Fin M × Fin n × Fin D × Fin 3 :=
      fun p ↦ (1, m, p.1, p.2.1, p.2.2)
    exact integral_u3EtgEncodedState_eq
      (hX_indep.precomp (fun _ _ h ↦ by simpa [f1m] using h : Function.Injective f1m))
      (fun j d c ↦ hX_law 1 m j d c) hEtg
  let G₁ (u : Fin M × Fin n × Fin D × Fin 3 → ℝ) : Matrix (QubitIndex n) (QubitIndex n) ℂ :=
    empiricalAverageState (fun m ↦ u3EtgEncodedState (fun j d c ↦ u (m, j, d, c)) Etg)
  have hG₁_cont : Continuous G₁ :=
    continuous_empiricalAverage_u3 (Fin M × Fin n × Fin D × Fin 3 → ℝ) Etg
      (fun m j d c u ↦ u (m, j, d, c)) fun _ _ _ _ ↦ continuous_apply _
  have hIndep_mat : IndepFun E₀ (ρ 1) P :=
    indepFun_comp_of_disjoint hX_indep hmX
      (e₁ := fun q : Fin M × Fin n × Fin D × Fin 3 ↦ ((0 : Fin K), q.1, q.2.1, q.2.2.1, q.2.2.2))
      (e₂ := fun q : Fin M × Fin n × Fin D × Fin 3 ↦ ((1 : Fin K), q.1, q.2.1, q.2.2.1, q.2.2.2))
      (fun _ _ h ↦ by simp at h)
      (continuous_const.sub ((continuous_const.sub hG₁_cont).pow kPow)).measurable
      hG₁_cont.measurable
  have hE₀_b (ω : Ω) (r c : QubitIndex n) : ‖E₀ ω r c‖ ≤ 1 :=
    norm_apply_le_one_of_posSemidef_one_sub ((hE_povm ω).posSemidef 0)
      ((hE_povm ω).one_sub_posSemidef 0) r c
  have hρ₁_b (ω : Ω) (c r : QubitIndex n) : ‖ρ 1 ω c r‖ ≤ 1 :=
    norm_apply_le_one_of_isDensityMatrix (hρ_dm 1 ω) c r
  have hExp_obs : ∫ ω, observableExpectation (E₀ ω) (ρ 1 ω) ∂P ≤ 1000 / 16384 + 1 / 8 := by
    rw [integral_observableExpectation_of_indepFun hIndep_mat hE₀_cont.aemeasurable
      (hρ_cont 1).aemeasurable hE₀_b hρ₁_b
      (integrable_matrix_of_isDensityMatrix (hρ_cont 1).aemeasurable (hρ_dm 1)), hρ₁_mean]
    have hint_rhs : Integrable (fun ω ↦ observableExpectation (E₀ ω) ρbar₁) P :=
      integrable_observableExpectation_of_bound hE₀_cont.aemeasurable
        aemeasurable_const hE₀_b fun _ c r ↦
          norm_apply_le_one_of_isDensityMatrix (isDensityMatrix_expectedU3EtgState _ _ hEtg) c r
    exact (integral_mono hint_rhs (integrable_const _) hE₀_ρbar₁).trans_eq (by simp)
  let f : Ω → ℝ := fun ω ↦ 1 - povmSuccessProb ![E₀ ω, E₁ ω] ![ρ 0 ω, ρ 1 ω]
  have hf_mem (ω : Ω) : f ω ∈ Set.Icc (0 : ℝ) 1 := by
    have hp := povmSuccessProb_mem_Icc (ρ := ![ρ 0 ω, ρ 1 ω]) (hE_povm ω)
      (Fin.forall_fin_two.mpr ⟨hρ_dm 0 ω, hρ_dm 1 ω⟩)
    exact ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩
  have hf_cont : Continuous f := by
    simp_rw [f, povmSuccessProb_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, observableExpectation_def]
    exact continuous_const.sub (continuous_const.mul ((Complex.continuous_re.comp
      ((hE₀_cont.matrix_mul (hρ_cont 0)).matrix_trace)).add
      (Complex.continuous_re.comp ((hE₁_cont.matrix_mul (hρ_cont 1)).matrix_trace))))
  have hf_int : Integrable f P := Integrable.of_bound hf_cont.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem ω).1]; exact (hf_mem ω).2)
  have hf_le (ω : Ω) : f ω ≤ 1 / 200 + (1 / 2) * observableExpectation (E₀ ω) (ρ 1 ω) := by
    have hsum1 : observableExpectation (E₁ ω) (ρ 1 ω) =
        1 - observableExpectation (E₀ ω) (ρ 1 ω) := by
      simp [E₁, E₀, observableExpectation_def, Matrix.sub_mul, Matrix.trace_sub,
        (hρ_dm 1 ω).trace]
    have hp : povmSuccessProb ![E₀ ω, E₁ ω] ![ρ 0 ω, ρ 1 ω] =
        (1 / 2 : ℝ) * (observableExpectation (E₀ ω) (ρ 0 ω) +
          (1 - observableExpectation (E₀ ω) (ρ 1 ω))) := by
      simp only [povmSuccessProb_def, Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hsum1]; norm_num [K]
    dsimp only [f]; rw [hp]; linarith [hE₀_ρ₀ ω]
  have hobs_1_int : Integrable (fun ω ↦ observableExpectation (E₀ ω) (ρ 1 ω)) P :=
    integrable_observableExpectation_of_bound hE₀_cont.aemeasurable
      (hρ_cont 1).aemeasurable hE₀_b hρ₁_b
  have hInt_f : ∫ ω, f ω ∂P < 1 / 10 := by
    have hmono := integral_mono hf_int
      ((integrable_const (1 / 200 : ℝ)).add (hobs_1_int.const_mul (1 / 2))) hf_le
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) (hobs_1_int.const_mul _), integral_const,
      integral_const_mul, probReal_univ, one_smul] at hmono; linarith
  have hsub : {ω : Ω | optimalPovmSuccessProb (fun k' : Fin K ↦ ρ k' ω) ≤ (K : ℝ)⁻¹ + ε} ⊆
      {ω : Ω | (1 / 4 : ℝ) ≤ f ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hge := optimalPovmSuccessProb_ge (ρ := fun k' : Fin K ↦ ρ k' ω) (hE_povm ω)
    have hρeq : (fun k' : Fin K ↦ ρ k' ω) = ![ρ 0 ω, ρ 1 ω] := by ext k'; fin_cases k' <;> rfl
    have : (K : ℝ)⁻¹ + ε = 3 / 4 := by norm_num [K, ε]
    dsimp only [f]; rw [← hρeq]; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ (hf_mem ω).1) hf_int (1 / 4 : ℝ)
  have hPreal_lt : P.real {ω : Ω | optimalPovmSuccessProb (fun k' : Fin K ↦ ρ k' ω) ≤
      (K : ℝ)⁻¹ + ε} < 2 / 5 := by
    change (1 / 4 : ℝ) * P.real {ω : Ω | (1 / 4 : ℝ) ≤ f ω} ≤ ∫ ω, f ω ∂P at hmarkov
    exact (measureReal_mono hsub).trans_lt (by linarith)
  have hexp_bound : 2 / 5 < 1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    have hexp_pos : 141 / 16 ≤ Real.exp (125 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (125 / 16 : ℝ)]
    have hexp_neg : Real.exp (-(125 / 16 : ℝ)) ≤ 16 / 141 := by
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hexp_pos).trans_eq (by norm_num)
    rw [show -(M : ℝ) * ε ^ 2 / 8 = -(125 / 16 : ℝ) by norm_num [M, ε]]; linarith
  exact hPreal_lt.trans hexp_bound

/-- Concrete counterexample to the unrestricted post-sampling Proposition 2 (`arXiv_v1.tex`):
for `n = 14`, `D = 25`, `K = 2`, `M = 1000`, `σ₀ = 1`, `ε = 1 / 4`, and CNOT entangling gates
`embedTwoQubit 0 1 _ cnotGate`, all standing assumptions hold while
`P.real {optimalPovmSuccessProb ≤ 1 / K + ε} < 1 - 2 * exp (-M * ε ^ 2 / 8)`. -/
theorem prop_quantum_state_discrimination_counterexample :
    let n : ℕ := 14; let D : ℕ := 25; let K : ℕ := 2; let M : ℕ := 1000
    let σ₀ : ℝ := 1; let ε : ℝ := 1 / 4
    let Ω := Fin K × Fin M × Fin n × Fin D × Fin 3 → ℝ
    let P : Measure Ω := Measure.pi fun _ : Fin K × Fin M × Fin n × Fin D × Fin 3 ↦
      gaussianReal (0 : ℝ) ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
    let Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ :=
      fun _ ↦ embedTwoQubit 0 1 (by decide) cnotGate
    (ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < σ₀ ∧
      (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) ∧
    iIndepFun (fun p (ω : Ω) ↦ ω p) P ∧
    (∀ k' m j d c, HasLaw (fun ω : Ω ↦ ω (k', m, j, d, c))
      (gaussianReal (0 : ℝ) ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) ∧
    (∀ i : Fin (D - 1), (Etg i)ᴴ * Etg i = 1) ∧
    P.real {ω : Ω | optimalPovmSuccessProb (fun k' : Fin K ↦
      empiricalAverageState (fun m : Fin M ↦
        u3EtgEncodedState (fun j d c ↦ ω (k', m, j, d, c)) Etg)) ≤ (K : ℝ)⁻¹ + ε} <
      1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) :=
  prop_quantum_state_discrimination_counterexample_of_unitary
    (fun _ ↦ embedTwoQubit 0 1 (by decide) cnotGate)
    fun _ ↦ conjTranspose_mul_embedTwoQubit 0 1 (by decide) conjTranspose_mul_cnotGate

end StateDiscriminationBounds

end Papers.arxiv_2206_08273
