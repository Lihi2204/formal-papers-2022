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
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Efficient training dataset of `n + 1` tensor-product mixed states

This module formalizes Section II.C and the corresponding Appendix proofs of Yu, Zhao, Zhao, and
Wang (`arXiv:2203.00546`):

* `rhoPlus n` (`Eq. (7)`): `ρ₀ = |+⟩⟨+|^{\otimes n}`.
* `rhoMixed n j` (`Eq. (8)`): `ρ_j = τ^{\otimes j} ⊗ |0⟩⟨0| ⊗ τ^{\otimes (n - 1 - j)}` for
  `j : Fin n`, where `τ = (1 / 2) I₂` is the single-qubit maximally mixed state.
* `linearDataset n`: the `(n + 1)`-state tensor-product dataset `𝒟₁ = {ρ₀, ρ₁, …, ρ_n}`.
* `lemma_linear_mixed_diagonal` (Appendix Lemma S2, `main.tex:803-829`): a unitary `W` fixing
  `ρ_j` for all `j : Fin n` is diagonal in the computational basis.
* `lemma_plus_state_makes_identity` (Appendix Lemma S3, `main.tex:834-860`): a diagonal unitary
  `Λ` fixing `ρ₀` satisfies `Λ = e^{-i θ} I`.
* `prop_linear_size_training_dataset` (Proposition 2, `main.tex:454-460`, `862-865`): perfect
  training on `𝒟₁` implies `V = e^{-i θ} U` (and `R_U(V) = 0`), establishing sufficiency of `𝒟₁`.
* `prop_linear_size_literal_eq_false`: formalization-note witness that literal matrix equality
  `U = V` fails for `V = -U` (whereas equality holds up to global phase, as proved in the
  paper's Appendix at `main.tex:864`).
-/

public section

noncomputable section

open Matrix Cslib.Quantum
open scoped ComplexOrder

namespace Papers.arxiv_2203_00546

/-- Single-qubit computational-basis projector `|0⟩⟨0|`. -/
def ket0Proj : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ if !a && !b then 1 else 0

/-- Single-qubit plus-state projector `|+⟩⟨+| = (1 / 2) [[1, 1], [1, 1]]`. -/
def ketPlusProj : Matrix Bool Bool ℂ :=
  Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹

/-- Single-qubit maximally mixed state `τ = (1 / 2) I₂`. -/
def maxMixed : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ if a = b then (2 : ℂ)⁻¹ else 0

/-- The `n`-qubit tensor-product plus state `ρ₀ = (|+⟩⟨+|)^{\otimes n}` (Eq. (7),
`main.tex:439`). -/
def rhoPlus (n : ℕ) : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.of fun x y ↦ ∏ k : Fin n, ketPlusProj (x k) (y k)

/-- The `j`-th `n`-qubit decoupled mixed state `ρ_j = τ^{\otimes j} ⊗ |0⟩⟨0| ⊗ τ^{\otimes (n-1-j)}`
for `j : Fin n` (Eq. (8), `main.tex:443`). -/
def rhoMixed (n : ℕ) (j : Fin n) : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.of fun x y ↦
    ∏ k : Fin n, if k = j then ket0Proj (x k) (y k) else maxMixed (x k) (y k)

/-- The `(n + 1)`-state tensor-product training dataset `𝒟₁ = {ρ₀, ρ₁, …, ρ_n}` (`main.tex:445`). -/
def linearDataset (n : ℕ) : Fin (n + 1) → Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Fin.cases (rhoPlus n) (rhoMixed n)

/-- Entry formula for `ρ₀`: every matrix entry equals `2⁻ⁿ`. -/
theorem rhoPlus_apply (n : ℕ) (x y : QubitBasis n) :
    rhoPlus n x y = ((2 : ℂ)⁻¹) ^ n := by
  simp [rhoPlus, ketPlusProj]

/-- Entry formula for `ρ_j`: diagonal matrix with `2^{-(n-1)}` on computational basis states whose
`j`-th bit is `false` (`|0⟩`) and `0` elsewhere. -/
theorem rhoMixed_apply (n : ℕ) (j : Fin n) (x y : QubitBasis n) :
    rhoMixed n j x y =
      if x = y ∧ x j = false then ((2 : ℂ)⁻¹) ^ (n - 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hxj : x j = false
    · simp only [rhoMixed, of_apply, hxj, and_self, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : ket0Proj (x j) (x j) = 1 := by simp [ket0Proj, hxj]
      have hrest :
          ∏ k ∈ Finset.univ.erase j,
            (if k = j then ket0Proj (x k) (x k) else maxMixed (x k) (x k)) =
          ((2 : ℂ)⁻¹) ^ (n - 1) := by
        have h1 :
            ∏ k ∈ Finset.univ.erase j,
              (if k = j then ket0Proj (x k) (x k) else maxMixed (x k) (x k)) =
            ∏ _k ∈ Finset.univ.erase j, (2 : ℂ)⁻¹ := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [hkj, maxMixed]
        rw [h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      simp [hj, hrest]
    · have hxj' : x j = true := by cases h : x j <;> simp_all
      rw [show (if x = x ∧ x j = false then ((2 : ℂ)⁻¹) ^ (n - 1) else 0) = 0 by simp [hxj']]
      simp only [rhoMixed, of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [ket0Proj, hxj']
  · simp only [rhoMixed, of_apply, hxy, false_and, ↓reduceIte]
    have hex : ∃ k : Fin n, x k ≠ y k := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_cases hkj : k = j
    · subst hkj
      cases hx : x k <;> cases hy : y k <;> simp_all [ket0Proj]
    · simp [hkj, maxMixed, hk]

/-- `ρ₀ = |+⟩⟨+|^{\otimes n}` is a genuine density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_rhoPlus (n : ℕ) : IsDensityMatrix (rhoPlus n) := by
  let ψ : EuclideanSpace ℂ (QubitBasis n) :=
    WithLp.toLp 2 (fun _ ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ))
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      simp only [ψ, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, card_qubitBasis,
        nsmul_eq_mul]
      push_cast
      field_simp [hpos.ne']
    nlinarith [norm_nonneg ψ]
  have hEq : rhoPlus n = pureState ψ := by
    ext x y
    rw [rhoPlus_apply, pureState_apply]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    change ((2 : ℂ)⁻¹) ^ n =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        starRingEnd ℂ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    push_cast
    rw [inv_pow]
  rw [hEq]
  exact isDensityMatrix_pureState hnorm

/-- Each `ρ_j` (`j : Fin n`) is a genuine density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_rhoMixed (n : ℕ) (j : Fin n) : IsDensityMatrix (rhoMixed n j) := by
  have hdiag : rhoMixed n j =
      diagonal fun x : QubitBasis n ↦ if x j = false then ((2 : ℂ)⁻¹) ^ (n - 1) else 0 := by
    ext x y
    rw [rhoMixed_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  rw [hdiag]
  constructor
  · rw [posSemidef_diagonal_iff]
    intro x
    by_cases hxj : x j = false
    · simp only [hxj, ↓reduceIte]
      have hre : (((2 : ℂ)⁻¹) ^ (n - 1)) = ((((2 : ℝ)⁻¹) ^ (n - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hre, Complex.zero_le_real]
      positivity
    · simp [hxj]
  · rw [trace_diagonal]
    have hcard : (Finset.univ.filter (fun x : QubitBasis n ↦ x j = false)).card = 2 ^ (n - 1) := by
      let e : {x : QubitBasis n // x j = false} ≃ ({k : Fin n // k ≠ j} → Bool) :=
        { toFun := fun x k ↦ x.1 k.1
          invFun := fun f ↦
            ⟨fun k ↦ if h : k = j then false else f ⟨k, h⟩, by simp⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            ext k
            by_cases h : k = j
            · subst h; simp [hx]
            · simp [h]
          right_inv := fun f ↦ by
            ext ⟨k, hk⟩
            simp [hk] }
      have h1 : (Finset.univ.filter (fun x : QubitBasis n ↦ x j = false)).card =
          Fintype.card {x : QubitBasis n // x j = false} := (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
      have hsub : Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hsub]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    have h2 : ((2 : ℂ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    rw [inv_pow]
    exact mul_inv_cancel₀ h2

/-- Every state in the linear dataset `𝒟₁` is a valid density matrix. -/
theorem isDensityMatrix_linearDataset (n : ℕ) (i : Fin (n + 1)) :
    IsDensityMatrix (linearDataset n i) := by
  refine Fin.cases ?_ ?_ i
  · simpa [linearDataset] using isDensityMatrix_rhoPlus n
  · intro j
    simpa [linearDataset] using isDensityMatrix_rhoMixed n j

/-- **Appendix Lemma S2** (`lemma:linear_mixed_diagonal`, `main.tex:803-829`): a unitary operator
`W` satisfies `W ρ_j W† = ρ_j` for all `j : Fin n` only if `W` is diagonal in the computational
basis. -/
theorem lemma_linear_mixed_diagonal {n : ℕ} (W : unitaryGroup (QubitBasis n) ℂ)
    (hW : ∀ j : Fin n, conjUnitary W (rhoMixed n j) = rhoMixed n j) :
    Matrix.IsDiag (W : Matrix (QubitBasis n) (QubitBasis n) ℂ) := by
  intro x y hxy
  have hdiff : ∃ j : Fin n, x j ≠ y j := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨j, hj⟩ := hdiff
  have hcomm : (W : Matrix (QubitBasis n) (QubitBasis n) ℂ) * rhoMixed n j =
      rhoMixed n j * (W : Matrix (QubitBasis n) (QubitBasis n) ℂ) :=
    (conjUnitary_eq_self_iff_comm W (rhoMixed n j)).mp (hW j)
  have hentry := congrFun (congrFun hcomm x) y
  have hdiag : rhoMixed n j =
      diagonal fun z : QubitBasis n ↦ if z j = false then ((2 : ℂ)⁻¹) ^ (n - 1) else 0 := by
    ext a b
    rw [rhoMixed_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  have hpow_ne : ((2 : ℂ)⁻¹) ^ (n - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero two_ne_zero)
  cases hx : x j <;> cases hy : y j
  · exact absurd (hx.trans hy.symm) hj
  · simp only [hx, hy, ↓reduceIte, Bool.true_eq_false, mul_zero] at hentry
    exact (mul_eq_zero.mp hentry.symm).resolve_left hpow_ne
  · simp only [hx, hy, ↓reduceIte, Bool.true_eq_false, zero_mul] at hentry
    exact (mul_eq_zero.mp hentry).resolve_right hpow_ne
  · exact absurd (hx.trans hy.symm) hj

/-- **Appendix Lemma S3** (`lemma:plus_state_makes_identity`, `main.tex:834-860`): if a diagonal
unitary `Λ` satisfies `Λ ρ₀ Λ† = ρ₀`, then `Λ = e^{-i θ} I` for some `θ : ℝ`. -/
theorem lemma_plus_state_makes_identity {n : ℕ} (Λ : unitaryGroup (QubitBasis n) ℂ)
    (hdiag : Matrix.IsDiag (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ))
    (hfix : conjUnitary Λ (rhoPlus n) = rhoPlus n) :
    ∃ θ : ℝ, (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) =
      Complex.exp (-θ * Complex.I) • 1 := by
  have hcomm : (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) * rhoPlus n =
      rhoPlus n * (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :=
    (conjUnitary_eq_self_iff_comm Λ (rhoPlus n)).mp hfix
  have hdiag_eq : (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) =
      diagonal (fun x ↦ (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) x x) :=
    hdiag.diagonal_diag.symm
  have hconst : ∀ x y : QubitBasis n,
      (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) x x =
        (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) y y := by
    intro x y
    have hentry := congrFun (congrFun hcomm x) y
    rw [hdiag_eq, Matrix.diagonal_mul, Matrix.mul_diagonal, rhoPlus_apply] at hentry
    have hpow_ne : ((2 : ℂ)⁻¹) ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero two_ne_zero)
    have hmul : ((Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) x x -
        (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) y y) * ((2 : ℂ)⁻¹) ^ n = 0 := by
      linear_combination hentry
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpow_ne)
  let x₀ : QubitBasis n := fun _ ↦ false
  set c : ℂ := (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) x₀ x₀
  have hΛ_eq : (Λ : Matrix (QubitBasis n) (QubitBasis n) ℂ) = c • 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [c, hconst x x₀]
    · simp [hxy, hdiag hxy]
  have hc_norm : ‖c‖ = 1 := by
    have hmul := congrFun (congrFun (mem_unitaryGroup_iff'.mp Λ.2) x₀) x₀
    rw [Matrix.star_eq_conjTranspose, hΛ_eq] at hmul
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.mul_smul, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hmul
    have hsq : ‖c‖ ^ 2 = 1 := by
      have h1 : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hre := congrArg Complex.re (h1.symm.trans (by simpa [mul_comm] using hmul))
      simpa [← Complex.ofReal_pow] using hre
    nlinarith [norm_nonneg c]
  obtain ⟨α, hα⟩ := exists_exp_mul_I_of_norm_eq_one hc_norm
  refine ⟨-α, ?_⟩
  simpa [hα] using hΛ_eq

/-- **Proposition 2** (`lemma:linear size of training dataset`, `main.tex:454-460`, `862-865`):
for an `n`-qubit unitary `U` and QML model `V`, perfect training on the `(n + 1)`-state dataset
`𝒟₁ = {ρ₀, ρ₁, …, ρ_n}` implies `U† V = e^{-i θ} I` (equivalently `V = e^{-i θ} U` and
`R_U(V) = 0`). -/
theorem prop_linear_size_training_dataset {n : ℕ}
    (U V : unitaryGroup (QubitBasis n) ℂ)
    (hpt : PerfectTraining U V (linearDataset n)) :
    (∃ θ : ℝ, (V : Matrix (QubitBasis n) (QubitBasis n) ℂ) =
      Complex.exp (-θ * Complex.I) • (U : Matrix (QubitBasis n) (QubitBasis n) ℂ)) ∧
    quantumRisk U V = 0 := by
  set W : unitaryGroup (QubitBasis n) ℂ := U⁻¹ * V
  have hpt' := (perfectTraining_iff U V (linearDataset n)).mp hpt
  have hW_mixed : ∀ j : Fin n, conjUnitary W (rhoMixed n j) = rhoMixed n j := fun j ↦ by
    have hj := hpt' j.succ
    simpa [linearDataset, W] using (conjUnitary_eq_iff_inv_mul U V _).mp hj
  have hW_plus : conjUnitary W (rhoPlus n) = rhoPlus n := by
    have h0 := hpt' 0
    simpa [linearDataset, W] using (conjUnitary_eq_iff_inv_mul U V _).mp h0
  have hdiag := lemma_linear_mixed_diagonal W hW_mixed
  obtain ⟨θ, hθ⟩ := lemma_plus_state_makes_identity W hdiag hW_plus
  have hV_eq : (V : Matrix (QubitBasis n) (QubitBasis n) ℂ) =
      Complex.exp (-θ * Complex.I) • (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) := by
    have hmul := congrArg ((U : Matrix (QubitBasis n) (QubitBasis n) ℂ) * ·) hθ
    have hUU : (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) *
        (U : Matrix (QubitBasis n) (QubitBasis n) ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.2
    simpa [W, Submonoid.coe_mul, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, hUU,
      Matrix.mul_smul] using hmul
  refine ⟨⟨θ, hV_eq⟩, (quantumRisk_eq_zero_iff_eqUpToPhase U V).mpr ?_⟩
  exact (eqUpToPhase_iff U V).mpr ⟨-θ, by simpa using hV_eq⟩

/-- Sufficiency of the `(n + 1)`-state dataset `𝒟₁` for learning any `n`-qubit unitary. -/
theorem isSufficientDataset_linearDataset (n : ℕ) :
    IsSufficientDataset (linearDataset n) :=
  (isSufficientDataset_iff _).mpr fun U V hpt ↦
    (prop_linear_size_training_dataset U V hpt).2

/-- Formalization note witness (`main.tex:459`): literal matrix equality `U = V` in Proposition 2
fails for `V = -U`, which achieves perfect training on `𝒟₁` (with `R_U(V) = 0`) while `V ≠ U`. -/
theorem prop_linear_size_literal_eq_false (n : ℕ) (U : unitaryGroup (QubitBasis n) ℂ) :
    ∃ V : unitaryGroup (QubitBasis n) ℂ,
      PerfectTraining U V (linearDataset n) ∧
      (V : Matrix (QubitBasis n) (QubitBasis n) ℂ) ≠ U := by
  have hneg_mem : (-(U : Matrix (QubitBasis n) (QubitBasis n) ℂ)) ∈
      unitaryGroup (QubitBasis n) ℂ := by
    rw [mem_unitaryGroup_iff]
    simp [mem_unitaryGroup_iff.mp U.2]
  let V : unitaryGroup (QubitBasis n) ℂ :=
    ⟨-(U : Matrix (QubitBasis n) (QubitBasis n) ℂ), hneg_mem⟩
  refine ⟨V, (perfectTraining_iff U V _).mpr fun i ↦ ?_, ?_⟩
  · simp [conjUnitary_eq, V]
  · intro heq
    have h0 : (2 : ℂ) • (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) = 0 := by
      have : (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) +
          (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) = 0 := by
        simpa [V, add_eq_zero_iff_eq_neg] using heq.symm
      simpa [two_smul] using this
    have hU0 : (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) = 0 :=
      (smul_eq_zero.mp h0).resolve_left two_ne_zero
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff.mp U.2) (fun _ ↦ false)) (fun _ ↦ false)
    rw [hU0] at h1
    simp at h1

end Papers.arxiv_2203_00546
