module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01046.ApplicationsLinear
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# $k$-Contraction and Equilibrium Analysis for Hopfield Neural Networks

This module formalizes Section 5.3 ($k$-contraction in $n$-dimensional Hopfield neural networks)
and the Hopfield equilibrium stability analysis in Section 5.4 of Dalin, Ofir, Bar Shalom,
Ovseevich, Bullo, and Margaliot, *Verifying $k$-Contraction without Computing $k$-Compounds*
(`arXiv:2209.01046`), proved under standard Lean axioms.

## Main results

* **Hopfield network and Jacobian (`eq:hopf`, `eq:jaco_hop`)**:
  `hopfieldField`, `hopfieldJacobian`, and `hasFDerivAt_hopfieldField`.
* **Compound-free sufficient condition (`prop:hopf`, `eq:scdom_hop`)**:
  * `prop_hopf`: proves the exact compiled statement of `prop:hopf` for every `1 ≤ k < n` with
    zero additional hypotheses by averaging the `i`-th inequality over `i ∉ α`.
  * `prop_hopf_shiftedLogNorm_repair`, `prop_hopf_top_repair`: sharp repairs giving
    `τ_{∞,k}(J(x)) ≤ -η` (replacing `-m_i |w_{ii}|` by `-M_i |w_{ii}|`) and covering `k = n`.
  * `counterexample_prop_hopf_k_eq_n`, `counterexample_prop_hopf_proof_step`,
    `counterexample_suff_kcon_hop_k_eq_n`: counterexamples refuting the literal `k = n` case of
    `prop:hopf` and `eq:suff_kcon_hop`, as well as the intermediate `τ_{∞,k}` bound in the paper's
    proof (`root.tex:2111`).
* **Binary Hopfield network (`eq:4Dhopf`, `eq:suff_kcon_hop`)**:
  `example_binary_hopfield_k_contracting` and `example_binary_hopfield_n_sub_one`.
* **3D Hopfield network (`eq:hop3`, `eq:jeq`, Section 5.4)**:
  `hop3Field`, `hop3Jacobian`, `hasFDerivAt_hop3Field`, `hop3_is_two_contracting`,
  `hop3_equilibria`, `hop3_det_jacobian`, `hop3_det_e1_pos`, `hop3_e1_unstable`,
  `hop3_e2_locally_asymptotically_stable`, `hop3_e3_locally_asymptotically_stable`, and
  `hop3_trajectories_bounded`.
-/

public section

namespace Papers.arxiv_2209_01046

open Filter Metric Set Topology
open scoped ENNReal Matrix NNReal

/-! ### Hopfield network vector field and Jacobian (`eq:hopf`, `eq:jaco_hop`) -/

section HopfieldDefs

/-- Vector field of the `n`-dimensional Hopfield neural network (`eq:hopf`, `root.tex:2007`):
`(hopfieldField r u W φ x) i = -(x i / r i) + ∑ j, W i j * φ j (x j) + u i`. -/
noncomputable def hopfieldField {n : ℕ} (r u : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -(x i / r i) + ∑ j : Fin n, W i j * φ j (x j) + u i

/-- Definitional equation for `hopfieldField`. -/
theorem hopfieldField_def {n : ℕ} (r u : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    hopfieldField r u W φ x =
      fun i ↦ -(x i / r i) + ∑ j : Fin n, W i j * φ j (x j) + u i := by rfl

/-- Coordinate evaluation of `hopfieldField`. -/
@[simp]
theorem hopfieldField_apply {n : ℕ} (r u : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    hopfieldField r u W φ x i = -(x i / r i) + ∑ j : Fin n, W i j * φ j (x j) + u i := by rfl

/-- Jacobian matrix of the Hopfield neural network (`eq:jaco_hop`, `root.tex:2040`):
`J(x) = -diag(r₁⁻¹, …, rₙ⁻¹) + W * diag(φ₁'(x₁), …, φₙ'(xₙ))`. -/
noncomputable def hopfieldJacobian {n : ℕ} (r : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (φ' : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -Matrix.diagonal (fun i ↦ (r i)⁻¹) + W * Matrix.diagonal (fun i ↦ φ' i (x i))

/-- Definitional equation for `hopfieldJacobian`. -/
theorem hopfieldJacobian_def {n : ℕ} (r : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (φ' : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    hopfieldJacobian r W φ' x =
      -Matrix.diagonal (fun i ↦ (r i)⁻¹) + W * Matrix.diagonal (fun i ↦ φ' i (x i)) := by rfl

/-- Entrywise formula for `hopfieldJacobian`. -/
@[simp]
theorem hopfieldJacobian_apply {n : ℕ} (r : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (φ' : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    hopfieldJacobian r W φ' x i j = -(if i = j then (r i)⁻¹ else 0) + W i j * φ' j (x j) := by
  by_cases h : i = j <;> simp [hopfieldJacobian_def, Matrix.mul_diagonal, h]

/-- Fréchet derivative of `hopfieldField`: if each activation `φ i` has derivative `φ' i (x i)`
at `x i`, then `hopfieldField r u W φ` has Fréchet derivative
`(hopfieldJacobian r W φ' x).mulVecLin` at `x`. -/
theorem hasFDerivAt_hopfieldField {n : ℕ} (r u : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (φ φ' : Fin n → ℝ → ℝ) (x : Fin n → ℝ)
    (hφ : ∀ i : Fin n, HasDerivAt (φ i) (φ' i (x i)) (x i)) :
    HasFDerivAt (hopfieldField r u W φ)
      (LinearMap.toContinuousLinearMap (hopfieldJacobian r W φ' x).mulVecLin) x := by
  let L : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
    -(((r i)⁻¹ : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) +
      ∑ j : Fin n,
        (W i j * φ' j (x j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hpi : LinearMap.toContinuousLinearMap (hopfieldJacobian r W φ' x).mulVecLin =
      ContinuousLinearMap.pi L := by
    ext v i
    simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      hopfieldJacobian_apply, smul_eq_mul, add_apply, neg_apply, smul_apply, sum_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [add_mul], Finset.sum_add_distrib]
    have hdiag : (∑ j : Fin n, -(if i = j then (r i)⁻¹ else 0) * v j) = -((r i)⁻¹ * v i) := by
      simp [Finset.sum_ite_eq]
    rw [hdiag]
  rw [hpi, hasFDerivAt_pi]
  intro i
  have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ -(y i / r i))
      (-(((r i)⁻¹ : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) x := by
    have hp : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    simpa [div_eq_inv_mul, smul_eq_mul] using (hp.const_mul (r i)⁻¹).fun_neg
  have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ j : Fin n, W i j * φ j (y j))
      (∑ j : Fin n,
        (W i j * φ' j (x j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hj := (hφ j).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt
    simpa [smul_smul, mul_assoc] using hj.const_mul (W i j)
  exact (h1.add h2).add_const (u i)

end HopfieldDefs

/-! ### Proposition `prop:hopf` (`eq:scdom_hop`), sharp repairs, and counterexamples -/

section PropHopf

private lemma isUnit_det_diagonal_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsUnit (Matrix.diagonal d).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'

private lemma diagonal_inv_eq_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (hd i).ne'
  rw [hfun, Matrix.diagonal_one]

private lemma scaledLpLogNorm_congr_exp {m : Type*} [Fintype m] [DecidableEq m]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ = p₂)
    (H A : Matrix m m ℝ) :
    scaledLpLogNorm p₁ H A = scaledLpLogNorm p₂ H A := by
  subst hp
  rfl

/-- **Proposition `prop:hopf` (`eq:scdom_hop`, `root.tex:2052-2072`) for `1 ≤ k < n`**:
if `0 ≤ m_i ≤ |φ'_i(z)| ≤ M_i` for all `z ∈ ℝ` and `i ∈ Fin n`, `d_i > 0`, and
`-(n - k - 1)(-r_i⁻¹ - m_i |w_{ii}|)` plus
`∑_{j ≠ i} (-r_j⁻¹ + M_j |w_{jj}| + (n - k)(d_j / d_i) M_i |w_{ji}|)`
is at most `-η < 0` for every `i`, then `μ_{∞, D^{(k)}}(J(x)^{[k]}) ≤ -η` for all `x ∈ ℝⁿ` and the
Hopfield network is infinitesimally `k`-contracting with rate `η` with respect to `|·|_{∞, D}`.

Proved directly via Muldowney's formula `lpLogNorm_top_addCompound` by averaging the `i`-th
condition over the `n - k ≥ 1` indices `i ∉ α`. -/
theorem prop_hopf {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (r d m M : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (φ' : Fin n → ℝ → ℝ)
    (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 ≤ m i)
    (hφ : ∀ i z, m i ≤ |φ' i z| ∧ |φ' i z| ≤ M i)
    {η : ℝ} (hη : 0 < η)
    (hdom : ∀ i : Fin n,
      -(((n - k : ℕ) : ℝ) - 1) * (-(r i)⁻¹ - m i * |W i i|) +
        ∑ j ∈ Finset.univ.erase i,
          (-(r j)⁻¹ + M j * |W j j| +
            ((n - k : ℕ) : ℝ) * (d j / d i) * M i * |W j i|) ≤ -η) :
    let D := Matrix.diagonal d
    (∀ x : Fin n → ℝ,
      scaledLpLogNorm ∞ (multCompound k D) (addCompound k (hopfieldJacobian r W φ' x)) ≤ -η) ∧
    IsInfinitesimalKContracting k (scaledLpLogNorm ∞ (multCompound k D))
      (fun _ x ↦ hopfieldJacobian r W φ' x) Set.univ η := by
  intro D
  have _ := hk
  have hD : IsUnit D.det := isUnit_det_diagonal_of_pos hd
  have hDinv : D⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := diagonal_inv_eq_of_pos hd
  have hM : ∀ i : Fin n, 0 ≤ M i := fun i ↦ (hm i).trans ((hφ i 0).1.trans (hφ i 0).2)
  have hN_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_nn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) - 1 := by
    have hge : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
    linarith
  have hbound : ∀ x : Fin n → ℝ,
      scaledLpLogNorm ∞ (multCompound k D) (addCompound k (hopfieldJacobian r W φ' x)) ≤ -η := by
    intro x
    let J := hopfieldJacobian r W φ' x
    let B := D * J * D⁻¹
    rw [scaledLpLogNorm_multCompound_addCompound ∞ k hD J, lpLogNorm_top_addCompound (le_of_lt hkn)]
    refine Finset.sup'_le _ _ fun idx _ ↦ ?_
    let α : Fin k ↪o Fin n := lexEmbEquiv k n idx
    let S : Finset (Fin n) := Finset.image α Finset.univ
    let C : Finset (Fin n) := Finset.univ \ S
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ α.injective, Finset.card_univ, Fintype.card_fin]
    have hC_card : C.card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
    have hB_entry : ∀ j i : Fin n, B j i = (d j / d i) * J j i := fun j i ↦ by
      simp only [B, D, hDinv, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
      ring
    have hB_diag : ∀ j : Fin n, B j j ≤ -(r j)⁻¹ + M j * |W j j| := fun j ↦ by
      rw [hB_entry j j, div_self (hd j).ne', one_mul]
      simp only [J, hopfieldJacobian_apply, ↓reduceIte]
      have h1 : W j j * φ' j (x j) ≤ |W j j| * |φ' j (x j)| := by
        simpa [abs_mul] using le_abs_self (W j j * φ' j (x j))
      have h2 : |W j j| * |φ' j (x j)| ≤ |W j j| * M j :=
        mul_le_mul_of_nonneg_left (hφ j (x j)).2 (abs_nonneg _)
      linarith
    have hB_off : ∀ j i : Fin n, j ≠ i → |B j i| ≤ (d j / d i) * M i * |W j i| := fun j i hji ↦ by
      rw [hB_entry j i, abs_mul, abs_of_pos (div_pos (hd j) (hd i))]
      simp only [J, hopfieldJacobian_apply, hji, ↓reduceIte, neg_zero, zero_add, abs_mul]
      have h1 : |W j i| * |φ' i (x i)| ≤ |W j i| * M i :=
        mul_le_mul_of_nonneg_left (hφ i (x i)).2 (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos (hd j) (hd i)).le
      linarith
    have hlhs_le :
        (∑ t : Fin k, (B (α t) (α t) + ∑ i ∈ C, |B (α t) i|)) ≤
          (∑ j ∈ S, (-(r j)⁻¹ + M j * |W j j|)) +
            ∑ j ∈ S, ∑ i ∈ C, (d j / d i) * M i * |W j i| := by
      have hrew : (∑ t : Fin k, (B (α t) (α t) + ∑ i ∈ C, |B (α t) i|)) =
          (∑ j ∈ S, B j j) + ∑ j ∈ S, ∑ i ∈ C, |B j i| := by
        rw [Finset.sum_add_distrib, Finset.sum_image (fun a _ b _ h ↦ α.injective h),
          Finset.sum_image (fun a _ b _ h ↦ α.injective h)]
      rw [hrew]
      refine add_le_add (Finset.sum_le_sum fun j _ ↦ hB_diag j) ?_
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ hB_off j i ?_
      intro hji
      exact (Finset.mem_sdiff.mp hi).2 (hji ▸ hj)
    let fDiag : Fin n → ℝ := fun j ↦ -(r j)⁻¹ + M j * |W j j|
    let gDiag : Fin n → ℝ := fun i ↦ -(((n - k : ℕ) : ℝ) - 1) * (-(r i)⁻¹ - m i * |W i i|)
    let offTerm : Fin n → Fin n → ℝ :=
      fun i j ↦ ((n - k : ℕ) : ℝ) * (d j / d i) * M i * |W j i|
    have hsum_dom :
        (∑ i ∈ C, gDiag i) +
          (∑ i ∈ C, ∑ j ∈ Finset.univ.erase i, fDiag j) +
          (∑ i ∈ C, ∑ j ∈ Finset.univ.erase i, offTerm i j) ≤
          ((n - k : ℕ) : ℝ) * (-η) := by
      have hle : ∑ i ∈ C, (gDiag i + ∑ j ∈ Finset.univ.erase i, (fDiag j + offTerm i j)) ≤
          ∑ _i ∈ C, (-η) := Finset.sum_le_sum fun i _ ↦ hdom i
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hC_card] at hle
      linarith
    have herase_split : ∀ i ∈ C, Finset.univ.erase i = S ∪ C.erase i := fun i hi ↦ by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, C,
        Finset.mem_sdiff, true_and]
      by_cases hjS : j ∈ S
      · constructor
        · intro _; exact Or.inl hjS
        · intro _ hji; exact (Finset.mem_sdiff.mp hi).2 (hji ▸ hjS)
      · simp [hjS]
    have hdisj : ∀ i ∈ C, Disjoint S (C.erase i) := fun i _ ↦ by
      rw [Finset.disjoint_left]
      intro j hjS hjC
      exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hjC)).2 hjS
    have hfDiag_split :
        (∑ i ∈ C, ∑ j ∈ Finset.univ.erase i, fDiag j) =
          ((n - k : ℕ) : ℝ) * (∑ j ∈ S, fDiag j) +
            ∑ i ∈ C, (((n - k : ℕ) : ℝ) - 1) * fDiag i := by
      have h1 : (∑ i ∈ C, ∑ j ∈ Finset.univ.erase i, fDiag j) =
          (∑ i ∈ C, ∑ j ∈ S, fDiag j) + ∑ i ∈ C, ∑ j ∈ C.erase i, fDiag j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [herase_split i hi, Finset.sum_union (hdisj i hi)]
      have h2 : (∑ i ∈ C, ∑ j ∈ S, fDiag j) = ((n - k : ℕ) : ℝ) * (∑ j ∈ S, fDiag j) := by
        rw [Finset.sum_const, nsmul_eq_mul, hC_card]
      have h3 : (∑ i ∈ C, ∑ j ∈ C.erase i, fDiag j) =
          ∑ i ∈ C, (((n - k : ℕ) : ℝ) - 1) * fDiag i := by
        have ha : (∑ i ∈ C, ∑ j ∈ C.erase i, fDiag j) =
            ∑ i ∈ C, ((∑ j ∈ C, fDiag j) - fDiag i) :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_erase_eq_sub hi
        rw [ha, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hC_card, ← Finset.mul_sum]
        ring
      rw [h1, h2, h3]
    have hC_diag_nn :
        0 ≤ (∑ i ∈ C, gDiag i) + ∑ i ∈ C, (((n - k : ℕ) : ℝ) - 1) * fDiag i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hsimp : gDiag i + (((n - k : ℕ) : ℝ) - 1) * fDiag i =
          (((n - k : ℕ) : ℝ) - 1) * ((m i + M i) * |W i i|) := by
        dsimp [gDiag, fDiag]
        ring
      rw [hsimp]
      exact mul_nonneg hN1_nn (mul_nonneg (add_nonneg (hm i) (hM i)) (abs_nonneg _))
    have hoff_ge :
        ((n - k : ℕ) : ℝ) * (∑ j ∈ S, ∑ i ∈ C, (d j / d i) * M i * |W j i|) ≤
          ∑ i ∈ C, ∑ j ∈ Finset.univ.erase i, offTerm i j := by
      have hsub : ∀ i ∈ C, S ⊆ Finset.univ.erase i := fun i hi ↦ by
        rw [herase_split i hi]
        exact Finset.subset_union_left
      have h1 : (∑ i ∈ C, ∑ j ∈ S, offTerm i j) ≤
          ∑ i ∈ C, ∑ j ∈ Finset.univ.erase i, offTerm i j := by
        refine Finset.sum_le_sum fun i hi ↦
          Finset.sum_le_sum_of_subset_of_nonneg (hsub i hi) fun j _ _ ↦ ?_
        dsimp [offTerm]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (div_pos (hd j) (hd i)).le) (hM i)) (abs_nonneg _)
      have h2 : ((n - k : ℕ) : ℝ) * (∑ j ∈ S, ∑ i ∈ C, (d j / d i) * M i * |W j i|) =
          ∑ i ∈ C, ∑ j ∈ S, offTerm i j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [offTerm]
        ring
      linarith
    have hN_mul :
        ((n - k : ℕ) : ℝ) *
          ((∑ j ∈ S, fDiag j) + ∑ j ∈ S, ∑ i ∈ C, (d j / d i) * M i * |W j i|) ≤
          ((n - k : ℕ) : ℝ) * (-η) := by
      rw [hfDiag_split] at hsum_dom
      linarith
    have havg :
        (∑ j ∈ S, fDiag j) + ∑ j ∈ S, ∑ i ∈ C, (d j / d i) * M i * |W j i| ≤ -η :=
      le_of_mul_le_mul_left hN_mul hN_pos
    exact hlhs_le.trans havg
  exact ⟨hbound, isInfinitesimalKContracting_iff.mpr ⟨hη, fun _ _ x _ ↦ hbound x⟩⟩

/-- **Sharp `τ_{∞,k}` repair of `prop:hopf` for `1 ≤ k < n`**: replacing `-m_i |w_{ii}|` with
`-M_i |w_{ii}|` in `eq:scdom_hop` yields the stronger compound-free bound `τ_{∞,k}(J(x)) ≤ -η`
directly via `coro_trace_dominance` (fixing the proof step at `root.tex:2111`). -/
theorem prop_hopf_shiftedLogNorm_repair {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (r d M : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (φ' : Fin n → ℝ → ℝ)
    (hd : ∀ i, 0 < d i)
    (hφ : ∀ i z, |φ' i z| ≤ M i)
    {η : ℝ} (hη : 0 < η)
    (hdom : ∀ i : Fin n,
      -(((n - k : ℕ) : ℝ) - 1) * (-(r i)⁻¹ - M i * |W i i|) +
        ∑ j ∈ Finset.univ.erase i,
          (-(r j)⁻¹ + M j * |W j j| +
            ((n - k : ℕ) : ℝ) * (d j / d i) * M i * |W j i|) ≤ -η) :
    let D := Matrix.diagonal d
    (∀ x : Fin n → ℝ, shiftedLogNorm ∞ k D (hopfieldJacobian r W φ' x) ≤ -η) ∧
    (∀ x : Fin n → ℝ,
      scaledLpLogNorm ∞ (multCompound k D) (addCompound k (hopfieldJacobian r W φ' x)) ≤ -η) ∧
    IsInfinitesimalKContracting k (scaledLpLogNorm ∞ (multCompound k D))
      (fun _ x ↦ hopfieldJacobian r W φ' x) Set.univ η := by
  intro D
  have hD : IsUnit D.det := isUnit_det_diagonal_of_pos hd
  have hN1_nn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) - 1 := by
    have hge : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
    linarith
  have hτ : ∀ x : Fin n → ℝ, shiftedLogNorm ∞ k D (hopfieldJacobian r W φ' x) ≤ -η := fun x ↦ by
    refine (coro_trace_dominance hk (le_of_lt hkn) (hopfieldJacobian r W φ' x) d hd hη ?_).1
    intro i
    have hdiag_low : -(r i)⁻¹ - M i * |W i i| ≤ hopfieldJacobian r W φ' x i i := by
      simp only [hopfieldJacobian_apply, ↓reduceIte]
      have h1 : -(M i * |W i i|) ≤ W i i * φ' i (x i) := by
        have habs : |W i i * φ' i (x i)| ≤ M i * |W i i| := by
          rw [abs_mul, mul_comm (M i)]
          exact mul_le_mul_of_nonneg_left (hφ i (x i)) (abs_nonneg _)
        linarith [(abs_le.mp habs).1]
      linarith
    have hfirst : -(((n - k : ℕ) : ℝ) - 1) * hopfieldJacobian r W φ' x i i ≤
        -(((n - k : ℕ) : ℝ) - 1) * (-(r i)⁻¹ - M i * |W i i|) := by
      nlinarith
    have hsum :
        ∑ j ∈ Finset.univ.erase i,
          (hopfieldJacobian r W φ' x j j +
            ((n - k : ℕ) : ℝ) * (d j / d i) * |hopfieldJacobian r W φ' x j i|) ≤
        ∑ j ∈ Finset.univ.erase i,
          (-(r j)⁻¹ + M j * |W j j| +
            ((n - k : ℕ) : ℝ) * (d j / d i) * M i * |W j i|) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_diag : hopfieldJacobian r W φ' x j j ≤ -(r j)⁻¹ + M j * |W j j| := by
        simp only [hopfieldJacobian_apply, ↓reduceIte]
        have habs : W j j * φ' j (x j) ≤ |W j j| * |φ' j (x j)| := by
          simpa [abs_mul] using le_abs_self (W j j * φ' j (x j))
        have hM := mul_le_mul_of_nonneg_left (hφ j (x j)) (abs_nonneg (W j j))
        linarith
      have hj_off : |hopfieldJacobian r W φ' x j i| ≤ M i * |W j i| := by
        simp only [hopfieldJacobian_apply, hji, ↓reduceIte, neg_zero, zero_add, abs_mul]
        have hM := mul_le_mul_of_nonneg_left (hφ i (x i)) (abs_nonneg (W j i))
        linarith
      have hcoeff : 0 ≤ ((n - k : ℕ) : ℝ) * (d j / d i) :=
        mul_nonneg (Nat.cast_nonneg _) (div_pos (hd j) (hd i)).le
      have hoff_mul := mul_le_mul_of_nonneg_left hj_off hcoeff
      linarith
    linarith [hdom i]
  exact ⟨hτ,
    fun x ↦ (thm_k_cont_no_add (Or.inr (Or.inr rfl)) (le_of_lt hkn) hD _).trans (hτ x),
    isInfinitesimalKContracting_of_shiftedLogNorm_le (Or.inr (Or.inr rfl)) (le_of_lt hkn) hD hη
      fun _ _ x _ ↦ hτ x⟩

/-- **Sharp `k = n` repair of `prop:hopf`**: at top order `k = n` (`1 ≤ n`), replacing the
erroneous `-m_i |w_{ii}|` term with `+M_i |w_{ii}|` yields the trace condition
`∑ j, (-r_j⁻¹ + M_j |w_{jj}|) ≤ -η < 0`, which implies `τ_{∞,n}(J(x)) = tr(J(x)) ≤ -η` and
infinitesimal `n`-contraction. -/
theorem prop_hopf_top_repair {n : ℕ} (hn : 1 ≤ n)
    (r d M : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (φ' : Fin n → ℝ → ℝ)
    (hd : ∀ i, 0 < d i)
    (hφ : ∀ i z, |φ' i z| ≤ M i)
    {η : ℝ} (hη : 0 < η)
    (htr : ∑ j : Fin n, (-(r j)⁻¹ + M j * |W j j|) ≤ -η) :
    let D := Matrix.diagonal d
    (∀ x : Fin n → ℝ, shiftedLogNorm ∞ n D (hopfieldJacobian r W φ' x) ≤ -η) ∧
    (∀ x : Fin n → ℝ,
      scaledLpLogNorm ∞ (multCompound n D) (addCompound n (hopfieldJacobian r W φ' x)) ≤ -η) ∧
    IsInfinitesimalKContracting n (scaledLpLogNorm ∞ (multCompound n D))
      (fun _ x ↦ hopfieldJacobian r W φ' x) Set.univ η := by
  intro D
  have hD : IsUnit D.det := isUnit_det_diagonal_of_pos hd
  have htrace : ∀ x : Fin n → ℝ, (hopfieldJacobian r W φ' x).trace ≤ -η := fun x ↦ by
    refine le_trans ?_ htr
    rw [Matrix.trace]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.diag_apply, hopfieldJacobian_apply, ↓reduceIte]
    have habs : W j j * φ' j (x j) ≤ |W j j| * |φ' j (x j)| := by
      simpa [abs_mul] using le_abs_self (W j j * φ' j (x j))
    have hM := mul_le_mul_of_nonneg_left (hφ j (x j)) (abs_nonneg (W j j))
    linarith
  have hτ : ∀ x : Fin n → ℝ, shiftedLogNorm ∞ n D (hopfieldJacobian r W φ' x) ≤ -η := fun x ↦
    (coro_trace_dominance_top hn (hopfieldJacobian r W φ' x) d hd hη (htrace x)).1
  exact ⟨hτ,
    fun x ↦ (thm_k_cont_no_add (Or.inr (Or.inr rfl)) le_rfl hD _).trans (hτ x),
    isInfinitesimalKContracting_of_shiftedLogNorm_le (Or.inr (Or.inr rfl)) le_rfl hD hη
      fun _ _ x _ ↦ hτ x⟩

/-- **Counterexample to the literal `k = n` case of Proposition `prop:hopf`
(`root.tex:2064-2070`)**: for `n = 2, k = 2`, `r = (1, 1)`, `d = (1, 1)`, `W = diag(3/2, 3/2)`,
`φ_i(z) = z`, `m = (0, 0)`, `M = (1, 1)`, `η = 1 / 2 > 0`, every hypothesis of `prop:hopf` holds
(including `eq:scdom_hop` for every `i : Fin 2`), yet `μ_{∞, D^{(2)}}(J(x)^{[2]}) = 1 > -1/2`. -/
theorem counterexample_prop_hopf_k_eq_n :
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let d : Fin 2 → ℝ := fun _ ↦ 1
    let m : Fin 2 → ℝ := fun _ ↦ 0
    let M : Fin 2 → ℝ := fun _ ↦ 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 / 2 : ℝ), 3 / 2]
    let φ : Fin 2 → ℝ → ℝ := fun _ z ↦ z
    let φ' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let η : ℝ := 1 / 2
    (∀ i, 0 < r i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 ≤ m i) ∧
      (∀ i z, HasDerivAt (φ i) (φ' i z) z) ∧
      (∀ i z, m i ≤ |φ' i z| ∧ |φ' i z| ≤ M i) ∧
      0 < η ∧
      (∀ i : Fin 2,
        -(((2 - 2 : ℕ) : ℝ) - 1) * (-(r i)⁻¹ - m i * |W i i|) +
          ∑ j ∈ Finset.univ.erase i,
            (-(r j)⁻¹ + M j * |W j j| +
              ((2 - 2 : ℕ) : ℝ) * (d j / d i) * M i * |W j i|) ≤ -η) ∧
      (∀ x : Fin 2 → ℝ,
        scaledLpLogNorm ∞ (multCompound 2 (Matrix.diagonal d))
          (addCompound 2 (hopfieldJacobian r W φ' x)) = 1) ∧
      ¬ IsInfinitesimalKContracting 2 (scaledLpLogNorm ∞ (multCompound 2 (Matrix.diagonal d)))
          (fun _ x ↦ hopfieldJacobian r W φ' x) Set.univ η := by
  intro r d m M W φ φ' η
  have hD : IsUnit (Matrix.diagonal d).det := isUnit_det_diagonal_of_pos fun _ ↦ zero_lt_one
  have hval : ∀ x : Fin 2 → ℝ,
      scaledLpLogNorm ∞ (multCompound 2 (Matrix.diagonal d))
        (addCompound 2 (hopfieldJacobian r W φ' x)) = 1 := fun x ↦ by
    rw [scaledLpLogNorm_multCompound_addCompound_self ∞ hD]
    simp [Matrix.trace, Fin.sum_univ_two, hopfieldJacobian_apply, r, W, φ']
    norm_num
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl,
    fun _ z ↦ hasDerivAt_id z, fun _ _ ↦ by norm_num [m, M, φ'], by norm_num [η],
    fun i ↦ ?_, hval, fun hcont ↦ ?_⟩
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
    fin_cases i <;> simp [r, d, m, M, W, η] <;> norm_num
  · have h0 := (isInfinitesimalKContracting_iff.mp hcont).2 0 le_rfl 0 (Set.mem_univ 0)
    rw [hval 0] at h0
    norm_num [η] at h0

/-- **Counterexample to the proof step `τ_{∞,k}(J(x)) ≤ RHS(eq:scdom_hop)` (`root.tex:2111`)**:
for `n = 3, k = 1`, `r = d = M = (1, 1, 1)`, `m = (0, 0, 0)`, `W = diag(-1, 0, 0)`, `φ_i(z) = z`,
index `i = 0` achieves `max_i c_i(x) = 2`, giving `τ_{∞,1}(J(x)) = 0`, whereas the right-hand side
of `root.tex:2111` at `i = 0` evaluates to `-1 < 0`. -/
theorem counterexample_prop_hopf_proof_step :
    let r : Fin 3 → ℝ := fun _ ↦ 1
    let d : Fin 3 → ℝ := fun _ ↦ 1
    let m : Fin 3 → ℝ := fun _ ↦ 0
    let M : Fin 3 → ℝ := fun _ ↦ 1
    let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 0, 0]
    let φ : Fin 3 → ℝ → ℝ := fun _ z ↦ z
    let φ' : Fin 3 → ℝ → ℝ := fun _ _ ↦ 1
    (∀ i, 0 < r i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 ≤ m i) ∧
      (∀ i z, HasDerivAt (φ i) (φ' i z) z) ∧
      (∀ i z, m i ≤ |φ' i z| ∧ |φ' i z| ≤ M i) ∧
      (∀ x : Fin 3 → ℝ,
        shiftedLogNorm ∞ 1 (Matrix.diagonal d) (hopfieldJacobian r W φ' x) = 0) ∧
      (-(((3 - 1 : ℕ) : ℝ) - 1) * (-(r 0)⁻¹ - m 0 * |W 0 0|) +
        ∑ j ∈ Finset.univ.erase (0 : Fin 3),
          (-(r j)⁻¹ + M j * |W j j| +
            ((3 - 1 : ℕ) : ℝ) * (d j / d 0) * M 0 * |W j 0|) = -1) := by
  intro r d m M W φ φ'
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl,
    fun _ z ↦ hasDerivAt_id z, fun _ _ ↦ by norm_num [m, M, φ'], fun x ↦ ?_, ?_⟩
  · let v : Fin 3 → ℝ := ![-2, -1, -1]
    have hJ : hopfieldJacobian r W φ' x = Matrix.diagonal v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hopfieldJacobian_apply, r, W, φ', v]
      norm_num
    have hd1 : Matrix.diagonal d = 1 := Matrix.diagonal_one
    rw [hJ, hd1]
    have : Fact (1 ≤ conjExp ∞) := ⟨one_le_conjExp Fact.out⟩
    rw [shiftedLogNorm_def, scaledLpLogNorm_congr_exp conjExp_top, scaledLpLogNorm_one,
      Matrix.trace_diagonal, Matrix.lpLogNorm_neg_diagonal]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ -v i) = 2 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i <;> norm_num [v]
      · exact (by norm_num [v] : (2 : ℝ) ≤ -v 0).trans
          (Finset.le_sup' (f := fun i : Fin 3 ↦ -v i) (Finset.mem_univ (0 : Fin 3)))
    rw [hsup, Fin.sum_univ_three]
    norm_num [v]
  · have her : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [her, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp [r, d, m, M, W]
    norm_num

/-- **Counterexample to `eq:suff_kcon_hop` (`root.tex:2139`) at `k = n`**: for `n = 2, k = 2`,
`r = 3 / 2`, all-ones binary weight matrix `W`, and `φ_i = tanh`, the inequality
`r < k / ((n - 1) * (n - k + 1)) = 2` holds, yet `μ_∞(J(0)^{[2]}) = tr(J(0)) = 2 / 3 > 0`, so
the network is not infinitesimally `2`-contracting for any `η > 0`. -/
theorem counterexample_suff_kcon_hop_k_eq_n :
    let r : ℝ := 3 / 2
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let φ : Fin 2 → ℝ → ℝ := fun _ ↦ Real.tanh
    let φ' : Fin 2 → ℝ → ℝ := fun _ z ↦ 1 / Real.cosh z ^ 2
    0 < r ∧ (∀ i j, |W i j| = 1) ∧ (∀ i z, HasDerivAt (φ i) (φ' i z) z) ∧
      r < (2 : ℝ) / (((2 - 1 : ℕ) : ℝ) * ((2 - 2 + 1 : ℕ) : ℝ)) ∧
      Matrix.lpLogNorm ∞ (addCompound 2 (hopfieldJacobian (fun _ ↦ r) W φ' 0)) = 2 / 3 ∧
      ∀ η : ℝ, ¬ IsInfinitesimalKContracting 2 (Matrix.lpLogNorm ∞)
        (fun _ x ↦ hopfieldJacobian (fun _ ↦ r) W φ' x) Set.univ η := by
  intro r W φ φ'
  have h1 : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  have hval :
      Matrix.lpLogNorm ∞ (addCompound 2 (hopfieldJacobian (fun _ ↦ r) W φ' 0)) = 2 / 3 := by
    have h :=
      scaledLpLogNorm_multCompound_addCompound_self ∞ h1 (hopfieldJacobian (fun _ ↦ r) W φ' 0)
    rw [multCompound_one, scaledLpLogNorm_one] at h
    rw [h]
    simp [Matrix.trace, hopfieldJacobian_apply, r, W, φ']
    norm_num
  refine ⟨by norm_num [r], fun _ _ ↦ by norm_num [W], fun _ z ↦ Real.hasDerivAt_tanh z,
    by norm_num [r], hval, fun η hcont ↦ ?_⟩
  have hcont' := isInfinitesimalKContracting_iff.mp hcont
  have h0 := hcont'.2 0 le_rfl 0 (Set.mem_univ 0)
  rw [hval] at h0
  linarith [hcont'.1]

end PropHopf

/-! ### Binary Hopfield neural network example (`eq:4Dhopf`, `eq:suff_kcon_hop`) -/

section BinaryHopfield

/-- **Binary Hopfield example (`eq:4Dhopf`, `eq:suff_kcon_hop`, `root.tex:2121-2144`)**:
for `n ≥ 2`, `1 ≤ k < n`, a binary weight matrix `|W i j| = 1`, `r > 0`, and `φ_i = tanh`,
if `r < k / ((n - 1) * (n - k + 1))`, then the network is infinitesimally `k`-contracting with
respect to `μ_∞` with explicit rate `η = k * r⁻¹ - (n - 1) * (n - k + 1) > 0`. -/
theorem example_binary_hopfield_k_contracting {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hkn : k < n)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j : Fin n, |W i j| = 1)
    {r : ℝ} (hr : 0 < r)
    (hcond : r < (k : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ))) :
    let φ' : Fin n → ℝ → ℝ := fun _ z ↦ 1 / Real.cosh z ^ 2
    let η : ℝ := (k : ℝ) * r⁻¹ - ((n - 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)
    0 < η ∧
      (∀ x : Fin n → ℝ,
        Matrix.lpLogNorm ∞ (addCompound k (hopfieldJacobian (fun _ ↦ r) W φ' x)) ≤ -η) ∧
      IsInfinitesimalKContracting k (Matrix.lpLogNorm ∞)
        (fun _ x ↦ hopfieldJacobian (fun _ ↦ r) W φ' x) Set.univ η := by
  intro φ' η
  have hdenom_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos h1 h2
  have hη : 0 < η := by
    have hmul : r * (((n - 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) < (k : ℝ) :=
      (lt_div_iff₀ hdenom_pos).mp hcond
    have hinv := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hr)
    have hleft : r * (((n - 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) * r⁻¹ =
        ((n - 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
      field_simp [hr.ne']
    rw [hleft] at hinv
    dsimp [η]
    linarith
  have hφ : ∀ i : Fin n, ∀ z : ℝ, (0 : ℝ) ≤ |φ' i z| ∧ |φ' i z| ≤ 1 := fun _ z ↦ by
    dsimp [φ']
    rw [← Real.one_sub_tanh_sq z]
    have hsq_nn : 0 ≤ Real.tanh z ^ 2 := sq_nonneg _
    have hsq_lt : Real.tanh z ^ 2 < 1 := Real.tanh_sq_lt_one z
    rw [abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hdom : ∀ i : Fin n,
      -(((n - k : ℕ) : ℝ) - 1) * (-r⁻¹ - 0 * |W i i|) +
        ∑ j ∈ Finset.univ.erase i,
          (-r⁻¹ + 1 * |W j j| +
            ((n - k : ℕ) : ℝ) * ((1 : ℝ) / 1) * 1 * |W j i|) ≤ -η := fun i ↦ by
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsum : (∑ j ∈ Finset.univ.erase i,
        (-r⁻¹ + 1 * |W j j| + ((n - k : ℕ) : ℝ) * ((1 : ℝ) / 1) * 1 * |W j i|)) =
        ((n - 1 : ℕ) : ℝ) * (-r⁻¹ + ((n - k + 1 : ℕ) : ℝ)) := by
      have hcongr : ∀ j ∈ Finset.univ.erase i,
          -r⁻¹ + 1 * |W j j| + ((n - k : ℕ) : ℝ) * ((1 : ℝ) / 1) * 1 * |W j i| =
            -r⁻¹ + ((n - k + 1 : ℕ) : ℝ) := fun j _ ↦ by
        rw [hW j j, hW j i]
        push_cast
        ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hsum]
    have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hc2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkn)
    have hdiff : -(((n - k : ℕ) : ℝ) - 1) * (-r⁻¹ - 0 * |W i i|) +
        ((n - 1 : ℕ) : ℝ) * (-r⁻¹ + ((n - k + 1 : ℕ) : ℝ)) = -η := by
      dsimp [η]
      rw [hc2]
      have hc1' : ((n - 1 : ℕ) : ℝ) * (-r⁻¹) + ((n : ℝ) - (k : ℝ) - 1) * r⁻¹ = -(k : ℝ) * r⁻¹ := by
        rw [hc1]
        ring
      linarith [show -(((n : ℝ) - (k : ℝ)) - 1) * (-r⁻¹ - 0 * |W i i|) +
          ((n - 1 : ℕ) : ℝ) * (-r⁻¹ + ((n - k + 1 : ℕ) : ℝ)) =
          ((n - 1 : ℕ) : ℝ) * (-r⁻¹) + ((n : ℝ) - (k : ℝ) - 1) * r⁻¹ +
            ((n - 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) by ring]
    linarith
  have hmain := prop_hopf hk hkn (fun _ ↦ r) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) W φ'
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hφ hη hdom
  have hdiag1 : Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  refine ⟨hη, ?_, ?_⟩
  · intro x
    simpa only [hdiag1, multCompound_one, scaledLpLogNorm_one] using hmain.1 x
  · rw [isInfinitesimalKContracting_iff]
    exact ⟨hη, fun _ _ x _ ↦ by
      simpa only [hdiag1, multCompound_one, scaledLpLogNorm_one] using hmain.1 x⟩

/-- Specialization of `example_binary_hopfield_k_contracting` to `k = n - 1` (`n ≥ 2`,
`root.tex:2146-2147`): the sufficient condition for `(n - 1)`-contraction reduces to `r < 1 / 2`. -/
theorem example_binary_hopfield_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j : Fin n, |W i j| = 1)
    {r : ℝ} (hr : 0 < r) (hr_lt : r < 1 / 2) :
    let φ' : Fin n → ℝ → ℝ := fun _ z ↦ 1 / Real.cosh z ^ 2
    let η : ℝ := ((n - 1 : ℕ) : ℝ) * (r⁻¹ - 2)
    0 < η ∧
      (∀ x : Fin n → ℝ,
        Matrix.lpLogNorm ∞ (addCompound (n - 1) (hopfieldJacobian (fun _ ↦ r) W φ' x)) ≤ -η) ∧
      IsInfinitesimalKContracting (n - 1) (Matrix.lpLogNorm ∞)
        (fun _ x ↦ hopfieldJacobian (fun _ ↦ r) W φ' x) Set.univ η := by
  intro φ' η
  have hsub : n - (n - 1) + 1 = 2 := by omega
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcond : r < ((n - 1 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - (n - 1) + 1 : ℕ) : ℝ)) := by
    rw [hsub]
    have hfrac : ((n - 1 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 1 / 2 := by
      push_cast
      field_simp [hne]
    rwa [hfrac]
  have hres := example_binary_hopfield_k_contracting (k := n - 1) (by omega) hn (by omega)
    W hW hr hcond
  have hη_eq : ((n - 1 : ℕ) : ℝ) * r⁻¹ - ((n - 1 : ℕ) : ℝ) * ((n - (n - 1) + 1 : ℕ) : ℝ) = η := by
    rw [hsub]
    dsimp [η]
    ring
  simpa only [hη_eq] using hres

end BinaryHopfield

/-! ### 3D Hopfield neural network (`eq:hop3`, `eq:jeq`, Section 5.4) -/

section Hopfield3D

/-- Vector field of the 3D Hopfield neural network (`eq:hop3`, `root.tex:2149-2153`):
`ẋ_i = -x_i / 0.49 + ∑_{j=1}^3 tanh(x_j)` (`i = 1, 2, 3`). -/
noncomputable def hop3Field (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  hopfieldField (fun _ ↦ (49 / 100 : ℝ)) (fun _ ↦ 0) (Matrix.of fun _ _ ↦ 1)
    (fun _ ↦ Real.tanh) x

/-- Definitional equation for `hop3Field`. -/
theorem hop3Field_def (x : Fin 3 → ℝ) :
    hop3Field x = hopfieldField (fun _ ↦ (49 / 100 : ℝ)) (fun _ ↦ 0)
      (Matrix.of fun _ _ ↦ 1) (fun _ ↦ Real.tanh) x := by rfl

/-- Coordinate evaluation of `hop3Field`. -/
@[simp]
theorem hop3Field_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    hop3Field x i = -(x i / (49 / 100 : ℝ)) + ∑ j : Fin 3, Real.tanh (x j) := by
  simp [hop3Field_def, hopfieldField_apply]

/-- Jacobian matrix of `hop3Field` (`root.tex:2327-2332`):
`J(x) = -diag(1/0.49, 1/0.49, 1/0.49) + [1 - tanh²(x_j)]_{i,j}`. -/
noncomputable def hop3Jacobian (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  hopfieldJacobian (fun _ ↦ (49 / 100 : ℝ)) (Matrix.of fun _ _ ↦ 1)
    (fun _ z ↦ 1 - Real.tanh z ^ 2) x

/-- Definitional equation for `hop3Jacobian`. -/
theorem hop3Jacobian_def (x : Fin 3 → ℝ) :
    hop3Jacobian x = hopfieldJacobian (fun _ ↦ (49 / 100 : ℝ)) (Matrix.of fun _ _ ↦ 1)
      (fun _ z ↦ 1 - Real.tanh z ^ 2) x := by rfl

/-- Entrywise formula for `hop3Jacobian`. -/
@[simp]
theorem hop3Jacobian_apply (x : Fin 3 → ℝ) (i j : Fin 3) :
    hop3Jacobian x i j =
      -(if i = j then (100 / 49 : ℝ) else 0) + (1 - Real.tanh (x j) ^ 2) := by
  simp [hop3Jacobian_def, hopfieldJacobian_apply]

/-- Fréchet derivative of `hop3Field` at any `x : Fin 3 → ℝ`. -/
theorem hasFDerivAt_hop3Field (x : Fin 3 → ℝ) :
    HasFDerivAt hop3Field (LinearMap.toContinuousLinearMap (hop3Jacobian x).mulVecLin) x := by
  refine hasFDerivAt_hopfieldField (fun _ ↦ (49 / 100 : ℝ)) (fun _ ↦ 0)
    (Matrix.of fun _ _ ↦ 1) (fun _ ↦ Real.tanh) (fun _ z ↦ 1 - Real.tanh z ^ 2) x fun i ↦ ?_
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh (x i)

/-- **2-contraction of the 3D Hopfield network (`root.tex:2164-2166`, `root.tex:2321`)**:
for every `x : Fin 3 → ℝ`, `τ_{∞,2}(J(x)) ≤ -4 / 49 < 0` and `μ_∞(J(x)^{[2]}) ≤ -4 / 49`, so
`hop3Field` is infinitesimally `2`-contracting with rate `4 / 49` with respect to `μ_∞`. -/
theorem hop3_is_two_contracting :
    (∀ x : Fin 3 → ℝ, shiftedLogNorm ∞ 2 1 (hop3Jacobian x) ≤ -(4 / 49 : ℝ)) ∧
    (∀ x : Fin 3 → ℝ, Matrix.lpLogNorm ∞ (addCompound 2 (hop3Jacobian x)) ≤ -(4 / 49 : ℝ)) ∧
    IsInfinitesimalKContracting 2 (Matrix.lpLogNorm ∞) (fun _ x ↦ hop3Jacobian x) Set.univ
      (4 / 49 : ℝ) := by
  have hφ : ∀ (_ : Fin 3) (z : ℝ), |1 - Real.tanh z ^ 2| ≤ 1 := fun _ z ↦ by
    have h1 : 0 ≤ Real.tanh z ^ 2 := sq_nonneg _
    have h2 : Real.tanh z ^ 2 < 1 := Real.tanh_sq_lt_one z
    rw [abs_of_nonneg (by linarith)]
    linarith
  let W1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  have hdom : ∀ i : Fin 3,
      -(((3 - 2 : ℕ) : ℝ) - 1) * (-((49 / 100 : ℝ))⁻¹ - 1 * |W1 i i|) +
        ∑ j ∈ Finset.univ.erase i,
          (-((49 / 100 : ℝ))⁻¹ + 1 * |W1 j j| +
            ((3 - 2 : ℕ) : ℝ) * ((1 : ℝ) / 1) * 1 * |W1 j i|) ≤ -(4 / 49 : ℝ) := fun i ↦ by
    have hcard : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp only [W1, Matrix.of_apply, abs_one, mul_one, div_one, Finset.sum_const, nsmul_eq_mul,
      hcard]
    norm_num
  have hres := prop_hopf_shiftedLogNorm_repair (k := 2) (n := 3) (by omega) (by omega)
    (fun _ ↦ (49 / 100 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) W1
    (fun _ z ↦ 1 - Real.tanh z ^ 2) (fun _ ↦ zero_lt_one)
    hφ (by norm_num : (0 : ℝ) < 4 / 49) hdom
  have hdiag1 : Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · simpa only [hdiag1, hop3Jacobian_def, W1] using hres.1 x
  · simpa only [hdiag1, multCompound_one, scaledLpLogNorm_one, hop3Jacobian_def, W1] using
      hres.2.1 x
  · rw [isInfinitesimalKContracting_iff]
    exact ⟨by norm_num, fun _ _ x _ ↦ by
      simpa only [hdiag1, multCompound_one, scaledLpLogNorm_one, hop3Jacobian_def, W1] using
        hres.2.1 x⟩

private lemma tanh_eq_exp_two (z : ℝ) :
    Real.tanh z = (Real.exp (2 * z) - 1) / (Real.exp (2 * z) + 1) := by
  rw [Real.tanh_eq]
  have hpos : 0 < Real.exp z := Real.exp_pos z
  have h2 : Real.exp z * Real.exp z = Real.exp (2 * z) := by
    rw [← Real.exp_add, two_mul]
  have hinv : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden1 : Real.exp z + Real.exp (-z) ≠ 0 := by positivity
  have hden2 : Real.exp (2 * z) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  have hmul : (Real.exp z - Real.exp (-z)) * (Real.exp (2 * z) + 1) * Real.exp z =
      (Real.exp (2 * z) - 1) * (Real.exp z + Real.exp (-z)) * Real.exp z := by
    have hL : (Real.exp z - Real.exp (-z)) * Real.exp z = Real.exp (2 * z) - 1 := by
      rw [sub_mul, h2, hinv]
    have hR : (Real.exp z + Real.exp (-z)) * Real.exp z = Real.exp (2 * z) + 1 := by
      rw [add_mul, h2, hinv]
    calc (Real.exp z - Real.exp (-z)) * (Real.exp (2 * z) + 1) * Real.exp z
        = ((Real.exp z - Real.exp (-z)) * Real.exp z) * (Real.exp (2 * z) + 1) := by ring
      _ = (Real.exp (2 * z) - 1) * (Real.exp (2 * z) + 1) := by rw [hL]
      _ = (Real.exp (2 * z) - 1) * ((Real.exp z + Real.exp (-z)) * Real.exp z) := by rw [hR]
      _ = (Real.exp (2 * z) - 1) * (Real.exp z + Real.exp (-z)) * Real.exp z := by ring
  exact mul_right_cancel₀ hpos.ne' hmul

private lemma hop3_scalar_pos_at_low :
    0 < 3 * Real.tanh (124 / 100 : ℝ) - (124 / 100 : ℝ) / (49 / 100 : ℝ) := by
  have hlow1 : (1858 / 1000 : ℝ) < Real.exp (31 / 50 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (31 / 50 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hpow : (1858 / 1000 : ℝ) ^ 4 < Real.exp (2 * (124 / 100 : ℝ)) := by
    have heq : Real.exp (2 * (124 / 100 : ℝ)) = (Real.exp (31 / 50 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [heq]
    exact pow_lt_pow_left₀ hlow1 (by norm_num) (by norm_num)
  have hexp_gt : (271 / 23 : ℝ) < Real.exp (2 * (124 / 100 : ℝ)) := by
    have hnum : (271 / 23 : ℝ) < (1858 / 1000 : ℝ) ^ 4 := by norm_num
    exact hnum.trans hpow
  rw [tanh_eq_exp_two]
  have hden : 0 < Real.exp (2 * (124 / 100 : ℝ)) + 1 := by positivity
  rw [show 3 * ((Real.exp (2 * (124 / 100 : ℝ)) - 1) / (Real.exp (2 * (124 / 100 : ℝ)) + 1)) -
      (124 / 100 : ℝ) / (49 / 100 : ℝ) =
      ((23 / 49 : ℝ) * Real.exp (2 * (124 / 100 : ℝ)) - 271 / 49) /
        (Real.exp (2 * (124 / 100 : ℝ)) + 1) by
    field_simp [hden.ne']
    ring]
  exact div_pos (by linarith) hden

private lemma hop3_scalar_neg_at_high :
    3 * Real.tanh (125 / 100 : ℝ) - (125 / 100 : ℝ) / (49 / 100 : ℝ) < 0 := by
  have hup1 : Real.exp (5 / 8 : ℝ) < (187 / 100 : ℝ) := by
    have hbd := Real.exp_bound' (x := (5 / 8 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hbd
    norm_num at hbd
    linarith
  have hpow : Real.exp (2 * (125 / 100 : ℝ)) < (187 / 100 : ℝ) ^ 4 := by
    have heq : Real.exp (2 * (125 / 100 : ℝ)) = (Real.exp (5 / 8 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [heq]
    exact pow_lt_pow_left₀ hup1 (Real.exp_pos _).le (by norm_num)
  have hexp_lt : Real.exp (2 * (125 / 100 : ℝ)) < (136 / 11 : ℝ) := by
    have hnum : (187 / 100 : ℝ) ^ 4 < (136 / 11 : ℝ) := by norm_num
    exact hpow.trans hnum
  rw [tanh_eq_exp_two]
  have hden : 0 < Real.exp (2 * (125 / 100 : ℝ)) + 1 := by positivity
  rw [show 3 * ((Real.exp (2 * (125 / 100 : ℝ)) - 1) / (Real.exp (2 * (125 / 100 : ℝ)) + 1)) -
      (125 / 100 : ℝ) / (49 / 100 : ℝ) =
      ((22 / 49 : ℝ) * Real.exp (2 * (125 / 100 : ℝ)) - 272 / 49) /
        (Real.exp (2 * (125 / 100 : ℝ)) + 1) by
    field_simp [hden.ne']
    ring]
  exact div_neg_of_neg_of_pos (by linarith) hden

private lemma hop3_scalar_unique_pos_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hga : a / (49 / 100 : ℝ) = 3 * Real.tanh a) (hgb : b / (49 / 100 : ℝ) = 3 * Real.tanh b) :
    a = b := by
  let g : ℝ → ℝ := fun c ↦ 3 * Real.tanh c - c / (49 / 100 : ℝ)
  have hg_deriv : ∀ c : ℝ, HasDerivAt g (3 * (1 - Real.tanh c ^ 2) - 100 / 49) c := fun c ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 * Real.tanh t) (3 * (1 - Real.tanh c ^ 2)) c := by
      rw [Real.one_sub_tanh_sq]
      exact (Real.hasDerivAt_tanh c).const_mul 3
    have h2 : HasDerivAt (fun t : ℝ ↦ t / (49 / 100 : ℝ)) (100 / 49 : ℝ) c := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id c).div_const (49 / 100 : ℝ)
    exact h1.sub h2
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun c ↦ (hg_deriv c).continuousAt
  have hg0 : g 0 = 0 := by simp [g]
  have hlt_absurd : ∀ {u v : ℝ}, 0 < u → u < v → g u = 0 → g v = 0 → False := by
    intro u v hu huv hgu hgv
    obtain ⟨ξ₁, hξ₁, hξ₁0⟩ := exists_hasDerivAt_eq_zero hu hg_cont.continuousOn
      (hg0.trans hgu.symm) fun t _ ↦ hg_deriv t
    obtain ⟨ξ₂, hξ₂, hξ₂0⟩ := exists_hasDerivAt_eq_zero huv hg_cont.continuousOn
      (hgu.trans hgv.symm) fun t _ ↦ hg_deriv t
    have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
    have ht_lt : Real.tanh ξ₁ < Real.tanh ξ₂ := Real.tanh_strictMono hξ_lt
    have ht_nn : 0 ≤ Real.tanh ξ₁ := Real.tanh_nonneg hξ₁.1.le
    have hsq_lt : Real.tanh ξ₁ ^ 2 < Real.tanh ξ₂ ^ 2 := by nlinarith
    linarith
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact False.elim (hlt_absurd ha hab (by dsimp [g]; linarith) (by dsimp [g]; linarith))
  · rfl
  · exact False.elim (hlt_absurd hb hba (by dsimp [g]; linarith) (by dsimp [g]; linarith))

/-- **Complete equilibrium classification of the 3D Hopfield network (`eq:jeq`,
`root.tex:2154-2162`)**: `hop3Field` has exactly three equilibria `e¹ = 0`, `e² = (c⋆, c⋆, c⋆)`,
and `e³ = -e²`, where `c⋆ ∈ (1.24, 1.25)` (`≈ 1.2447`) is the unique positive solution of
`c / 0.49 = 3 tanh(c)`. -/
theorem hop3_equilibria :
    hop3Field 0 = 0 ∧
      ∃ c : ℝ,
        c ∈ Set.Ioo (124 / 100 : ℝ) (125 / 100 : ℝ) ∧
        c / (49 / 100 : ℝ) = 3 * Real.tanh c ∧
        (∀ c' : ℝ, 0 < c' → c' / (49 / 100 : ℝ) = 3 * Real.tanh c' → c' = c) ∧
        let e₂ : Fin 3 → ℝ := fun _ ↦ c
        let e₃ : Fin 3 → ℝ := -e₂
        hop3Field e₂ = 0 ∧ hop3Field e₃ = 0 ∧
          e₂ ≠ 0 ∧ e₃ ≠ 0 ∧ e₂ ≠ e₃ ∧
          ∀ x : Fin 3 → ℝ, hop3Field x = 0 ↔ x = 0 ∨ x = e₂ ∨ x = e₃ := by
  let g : ℝ → ℝ := fun c ↦ 3 * Real.tanh c - c / (49 / 100 : ℝ)
  have hg_cont : Continuous g := by
    have h1 : Continuous Real.tanh := continuous_iff_continuousAt.mpr fun t ↦
      (Real.hasDerivAt_tanh t).continuousAt
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (g (125 / 100 : ℝ)) (g (124 / 100 : ℝ)) :=
    ⟨hop3_scalar_neg_at_high.le, hop3_scalar_pos_at_low.le⟩
  obtain ⟨c, hcIcc, hgc⟩ := intermediate_value_Icc' (by norm_num : (124 / 100 : ℝ) ≤ 125 / 100)
    hg_cont.continuousOn hmem
  have hc_lo : (124 / 100 : ℝ) < c := by
    refine lt_of_le_of_ne hcIcc.1 fun heq ↦ ?_
    have hpos := hop3_scalar_pos_at_low
    rw [heq] at hpos
    exact hpos.ne' hgc
  have hc_hi : c < (125 / 100 : ℝ) := by
    refine lt_of_le_of_ne hcIcc.2 fun heq ↦ ?_
    have hneg := hop3_scalar_neg_at_high
    rw [← heq] at hneg
    exact hneg.ne hgc
  have hc_pos : 0 < c := by linarith
  have hceq : c / (49 / 100 : ℝ) = 3 * Real.tanh c := by dsimp [g] at hgc; linarith
  let e₂ : Fin 3 → ℝ := fun _ ↦ c
  let e₃ : Fin 3 → ℝ := -e₂
  have h0 : hop3Field 0 = 0 := by
    ext i
    simp [hop3Field_apply]
  have he2 : hop3Field e₂ = 0 := by
    ext i
    simp only [hop3Field_apply, e₂, Fin.sum_univ_three, Pi.zero_apply]
    linarith
  have he3 : hop3Field e₃ = 0 := by
    ext i
    simp only [hop3Field_apply, e₃, e₂, Pi.neg_apply, Real.tanh_neg, Fin.sum_univ_three,
      Pi.zero_apply]
    linarith
  have hne2 : e₂ ≠ 0 := fun h ↦ hc_pos.ne' (congrFun h 0)
  have hne3 : e₃ ≠ 0 := fun h ↦ hc_pos.ne' (by simpa [e₃, e₂] using congrFun h 0)
  have hne23 : e₂ ≠ e₃ := fun h ↦ hc_pos.ne' (by linarith [show c = -c from congrFun h 0])
  refine ⟨h0, c, ⟨hc_lo, hc_hi⟩, hceq,
    fun c' hc' hce' ↦ hop3_scalar_unique_pos_root hc' hc_pos hce' hceq,
    he2, he3, hne2, hne3, hne23, fun x ↦ ?_⟩
  constructor
  · intro hx
    have hcoord : ∀ i : Fin 3, x i / (49 / 100 : ℝ) = ∑ j : Fin 3, Real.tanh (x j) := fun i ↦ by
      have hi := congrFun hx i
      simp only [hop3Field_apply, Pi.zero_apply] at hi
      linarith
    have hconst : ∀ i : Fin 3, x i = x 0 := fun i ↦ by
      have h1 := hcoord i
      have h2 := hcoord 0
      linarith
    have hxeq : x 0 / (49 / 100 : ℝ) = 3 * Real.tanh (x 0) := by
      have h2 := hcoord 0
      rw [Fin.sum_univ_three, hconst 1, hconst 2] at h2
      linarith
    rcases lt_trichotomy (x 0) 0 with hneg | hzero | hpos
    · have hneg_eq : (-x 0) / (49 / 100 : ℝ) = 3 * Real.tanh (-x 0) := by
        rw [Real.tanh_neg]
        linarith
      have heq_c := hop3_scalar_unique_pos_root (neg_pos.mpr hneg) hc_pos hneg_eq hceq
      right; right
      ext i
      rw [hconst i]
      change x 0 = -c
      linarith
    · left
      ext i
      rw [hconst i, hzero]
      rfl
    · have heq_c := hop3_scalar_unique_pos_root hpos hc_pos hxeq hceq
      right; left
      ext i
      rw [hconst i, heq_c]
  · rintro (rfl | rfl | rfl)
    · exact h0
    · exact he2
    · exact he3

/-- **Jacobian determinant formula for the 3D Hopfield network (`root.tex:2335-2336`)**:
`det(J(x)) = (-100 / 49)² * (-100 / 49 + 3 - ∑_{i=1}^3 tanh²(x_i))`. -/
theorem hop3_det_jacobian (x : Fin 3 → ℝ) :
    (hop3Jacobian x).det =
      (-(100 / 49 : ℝ)) ^ 2 *
        (-(100 / 49 : ℝ) + 3 - ∑ i : Fin 3, Real.tanh (x i) ^ 2) := by
  rw [Matrix.det_fin_three, Fin.sum_univ_three]
  simp only [hop3Jacobian_apply, ↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

/-- Positivity of the Jacobian determinant at the origin `e¹ = 0` (`root.tex:2337`). -/
theorem hop3_det_e1_pos : 0 < (hop3Jacobian 0).det := by
  rw [hop3_det_jacobian]
  simp only [Pi.zero_apply, Real.tanh_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
    sub_zero]
  norm_num

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [Real.tanh_zero]
  · have hcont : Continuous Real.tanh :=
      continuous_iff_continuousAt.mpr fun t ↦ (Real.hasDerivAt_tanh t).continuousAt
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2)
      hpos hcont.continuousOn fun t _ ↦ by
        rw [Real.one_sub_tanh_sq]
        exact Real.hasDerivAt_tanh t
    rw [Real.tanh_zero, sub_zero, sub_zero] at hslope
    have hle : Real.tanh u / u ≤ 1 := by
      rw [← hslope]
      linarith [sq_nonneg (Real.tanh ξ)]
    exact (div_le_one hpos).mp hle

/-- **Instability of `e¹ = 0` (`root.tex:2337-2340`)**: `det(J(0)) > 0`, `J(0)` is not Hurwitz
stable, and `0` is neither Lyapunov stable nor locally asymptotically stable for `hop3Field`. -/
theorem hop3_e1_unstable :
    0 < (hop3Jacobian 0).det ∧
      ¬ (hop3Jacobian 0).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable hop3Field 0 ∧
      ¬ ODE.IsLocallyAsymptoticallyStable hop3Field 0 := by
  have hdet_pos : 0 < (hop3Jacobian 0).det := hop3_det_e1_pos
  have hnotH : ¬ (hop3Jacobian 0).IsHurwitzStable := fun hH ↦ by
    have hneg := ((isHurwitzStable_iff_addCompound_two_and_det (hop3Jacobian 0)).mp hH).2
    norm_num at hneg
    linarith
  have hnotLyap : ¬ ODE.IsLyapunovStable hop3Field 0 := by
    intro hstab
    let g : ℝ → ℝ := fun u ↦ -(u / (49 / 100 : ℝ)) + 3 * Real.tanh u
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (-(100 / 49 : ℝ) + 3 * (1 - Real.tanh u ^ 2)) u := by
      intro u
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t / (49 / 100 : ℝ))) (-(100 / 49 : ℝ)) u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id u).div_const (49 / 100 : ℝ)).fun_neg
      have h2 : HasDerivAt (fun t : ℝ ↦ 3 * Real.tanh t) (3 * (1 - Real.tanh u ^ 2)) u := by
        rw [Real.one_sub_tanh_sq]
        exact (Real.hasDerivAt_tanh u).const_mul 3
      exact h1.add h2
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun u ↦ (hg_deriv u).continuousAt
    have hg_lip : LocallyLipschitzOn Set.univ g := by
      have hlip : LipschitzWith 3 g := by
        refine lipschitzWith_of_nnNorm_deriv_le
          (fun u ↦ (hg_deriv u).differentiableAt) fun u ↦ ?_
        rw [(hg_deriv u).deriv]
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat, abs_le]
        have h1 : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
        have h2 : Real.tanh u ^ 2 < 1 := Real.tanh_sq_lt_one u
        constructor <;> linarith
      exact fun z _ ↦ ⟨3, Set.univ, Filter.univ_mem, hlip.lipschitzOnWith⟩
    have hg_low : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → (1 / 5 : ℝ) * u ≤ g u := fun u hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hpos
      · simp [g, Real.tanh_zero]
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
          (fun t ↦ -(100 / 49 : ℝ) + 3 * (1 - Real.tanh t ^ 2)) hpos hg_cont.continuousOn
          fun t _ ↦ hg_deriv t
        have hg0 : g 0 = 0 := by simp [g, Real.tanh_zero]
        rw [hg0, sub_zero, sub_zero] at hslope
        have hξ_le : Real.tanh ξ ≤ 1 / 2 :=
          (tanh_le_self_of_nonneg hξ.1.le).trans (hξ.2.le.trans hu1)
        have hξ_nn : 0 ≤ Real.tanh ξ := Real.tanh_nonneg hξ.1.le
        have hge : (1 / 5 : ℝ) ≤ g u / u := by
          rw [← hslope]
          nlinarith
        exact (le_div_iff₀ hpos).mp hge
    obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 (1 / 2) (by norm_num)
    let u₀ : ℝ := min (δ / 2) (1 / 4)
    have hu₀_pos : 0 < u₀ := lt_min (half_pos hδ) (by norm_num)
    have hu₀_lt_δ : u₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hu₀_le_half : u₀ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
    have hdiag_sol : ∀ (T : ℝ) (u : ℝ → ℝ),
        ODE.IsLocalForwardODESol g Set.univ u₀ T u →
        ODE.IsLocalForwardODESol hop3Field Set.univ (fun _ ↦ u₀) T (fun t _ ↦ u t) := by
      intro T u hu
      refine ⟨hu.nonneg, by ext i; exact hu.apply_zero, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
      let diagCLM : ℝ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun _ : Fin 3 ↦
        ContinuousLinearMap.id ℝ ℝ
      have hderiv := diagCLM.hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
      have hfeq : diagCLM (g (u t)) = hop3Field (fun _ ↦ u t) := by
        ext i
        simp [diagCLM, hop3Field_apply, g]
      have hcomp : (fun s : ℝ ↦ diagCLM (u s)) = fun s _ ↦ u s := by
        funext s i
        rfl
      simpa only [Function.comp_def, hfeq, hcomp] using hderiv
    have htrap : ∀ T ≥ (0 : ℝ), ∀ u : ℝ → ℝ,
        ODE.IsLocalForwardODESol g Set.univ u₀ T u →
        ∀ t ∈ Set.Icc 0 T, u t ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
      intro T hT u hu t ht
      have hx := hdiag_sol T u hu
      have h0_norm : ‖(fun _ : Fin 3 ↦ u 0) - 0‖ < δ := by
        rw [sub_zero, hu.apply_zero, pi_norm_const, Real.norm_eq_abs, abs_of_pos hu₀_pos]
        exact hu₀_lt_δ
      have hlt := hδ_stab T hT (fun s _ ↦ u s) (by rwa [hu.apply_zero]) h0_norm t ht
      rw [sub_zero, pi_norm_const, Real.norm_eq_abs] at hlt
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact hlt.le
    obtain ⟨u, hu_sol, hu_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap
      isOpen_univ hg_lip (isCompact_closedBall (0 : ℝ) (1 / 2)) (Set.subset_univ _)
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu₀_pos]
          exact hu₀_le_half)
      htrap
    have hu_abs : ∀ t ≥ (0 : ℝ), |u t| ≤ 1 / 2 := fun t ht ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hu_ball t ht
    have hu_pos : ∀ t ≥ (0 : ℝ), 0 < u t := by
      have hbar := (ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
        (V := fun t ↦ -u t) (V' := fun t ↦ -g (u t)) (a := 0) (B := 0)
        hu_sol.continuousOn.neg
        (fun s hs ↦ (hu_sol.hasDerivWithinAt_Ici hs).neg)
        (by rw [hu_sol.apply_zero]; linarith)
        (fun s hs hVs ↦ by
          have hus_nn : 0 ≤ u s := by linarith
          have hus_le : u s ≤ 1 / 2 := (le_abs_self _).trans (hu_abs s hs)
          linarith [hg_low (u s) hus_nn hus_le])).1
      intro t ht
      linarith [hbar t ht]
    let T : ℝ := 5 / u₀
    have hT : 0 ≤ T := by positivity
    have hT_bound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun t ↦ -u t) (V' := fun t ↦ -g (u t)) (a := 0) (lam := -(1 / 5 : ℝ))
      hu_sol.continuousOn.neg
      (fun s hs ↦ (hu_sol.hasDerivWithinAt_Ici hs).neg)
      (fun s hs ↦ by
        have hus_nn : 0 ≤ u s := (hu_pos s hs).le
        have hus_le : u s ≤ 1 / 2 := (le_abs_self _).trans (hu_abs s hs)
        linarith [hg_low (u s) hus_nn hus_le])
      hT
    rw [hu_sol.apply_zero, sub_zero, neg_neg] at hT_bound
    have hexp_ge : 1 + (1 / 5 : ℝ) * T ≤ Real.exp ((1 / 5 : ℝ) * T) := by
      linarith [Real.add_one_le_exp ((1 / 5 : ℝ) * T)]
    have h15T : (1 / 5 : ℝ) * T = 1 / u₀ := by
      dsimp [T]
      field_simp [hu₀_pos.ne']
    have huT_ge : u₀ + 1 ≤ u T := by
      have hmul : u₀ * (1 + (1 / 5 : ℝ) * T) ≤ u₀ * Real.exp ((1 / 5 : ℝ) * T) :=
        mul_le_mul_of_nonneg_left hexp_ge hu₀_pos.le
      rw [h15T] at hmul hT_bound
      have hcalc : u₀ * (1 + 1 / u₀) = u₀ + 1 := by
        field_simp [hu₀_pos.ne']
      linarith
    have huT_le : u T ≤ 1 / 2 := (le_abs_self _).trans (hu_abs T hT)
    linarith
  exact ⟨hdet_pos, hnotH, hnotLyap, fun hlas ↦ hnotLyap hlas.isLyapunovStable⟩

/-- **Local asymptotic stability of the positive equilibrium `e²` (`root.tex:2338-2339`)**:
for the unique positive equilibrium coordinate `c > 0` satisfying `c / 0.49 = 3 tanh(c)`,
`det(J(e²)) < 0`, `J(e²)` is Hurwitz stable, and `e²` is locally asymptotically stable for
`hop3Field` via `coro_local_asymptotic_stability`. -/
theorem hop3_e2_locally_asymptotically_stable {c : ℝ} (hc : 0 < c)
    (heq : c / (49 / 100 : ℝ) = 3 * Real.tanh c) :
    let e₂ : Fin 3 → ℝ := fun _ ↦ c
    (hop3Jacobian e₂).det < 0 ∧
      (hop3Jacobian e₂).IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable hop3Field e₂ := by
  intro e₂
  obtain ⟨_, cstar, hcstarIoo, hcstareq, hcstaruniq, _⟩ := hop3_equilibria
  have hc_eq : c = cstar := hcstaruniq c hc heq
  have hc_gt : (124 / 100 : ℝ) < c := hc_eq ▸ hcstarIoo.1
  have htanh_gt : (4 / 5 : ℝ) < Real.tanh c := by linarith
  have hdet_neg : (hop3Jacobian e₂).det < 0 := by
    rw [hop3_det_jacobian, Fin.sum_univ_three]
    dsimp [e₂]
    have hsq : (16 / 25 : ℝ) < Real.tanh c ^ 2 := by nlinarith
    have hfac :
        -(100 / 49 : ℝ) + 3 - (Real.tanh c ^ 2 + Real.tanh c ^ 2 + Real.tanh c ^ 2) < 0 := by
      linarith
    exact mul_neg_of_pos_of_neg (by norm_num) hfac
  have he2_eq : hop3Field e₂ = 0 := by
    ext i
    simp only [hop3Field_apply, e₂, Fin.sum_univ_three, Pi.zero_apply]
    linarith
  have hτ : shiftedLogNorm ∞ 2 1 (hop3Jacobian e₂) < 0 :=
    (hop3_is_two_contracting.1 e₂).trans_lt (by norm_num)
  have hdet_sign : 0 < (-1 : ℝ) ^ 3 * (hop3Jacobian e₂).det := by
    norm_num
    linarith
  have hstab := coro_local_asymptotic_stability (n := 3) (by omega) he2_eq
    (hasFDerivAt_hop3Field e₂) (p := ∞) (Or.inr (Or.inr rfl)) (T := 1) (by simp) hτ hdet_sign
  exact ⟨hdet_neg, hstab.1, hstab.2⟩

/-- **Local asymptotic stability of the negative equilibrium `e³ = -e²` (`root.tex:2161`,
`root.tex:2338-2339`)**: by oddness of `tanh`, `J(e³) = J(e²)`, so `det(J(e³)) < 0`, `J(e³)` is
Hurwitz stable, and `e³` is locally asymptotically stable for `hop3Field`. -/
theorem hop3_e3_locally_asymptotically_stable {c : ℝ} (hc : 0 < c)
    (heq : c / (49 / 100 : ℝ) = 3 * Real.tanh c) :
    let e₃ : Fin 3 → ℝ := -(fun _ : Fin 3 ↦ c)
    (hop3Jacobian e₃).det < 0 ∧
      (hop3Jacobian e₃).IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable hop3Field e₃ := by
  intro e₃
  let e₂ : Fin 3 → ℝ := fun _ ↦ c
  have hjac : hop3Jacobian e₃ = hop3Jacobian e₂ := by
    ext i j
    simp [hop3Jacobian_apply, e₃, e₂, Real.tanh_neg]
  have he3_eq : hop3Field e₃ = 0 := by
    ext i
    simp only [hop3Field_apply, e₃, Pi.neg_apply, Real.tanh_neg, Fin.sum_univ_three, Pi.zero_apply]
    linarith
  have h2 := hop3_e2_locally_asymptotically_stable hc heq
  have hdet_neg : (hop3Jacobian e₃).det < 0 := hjac ▸ h2.1
  have hτ : shiftedLogNorm ∞ 2 1 (hop3Jacobian e₃) < 0 :=
    (hop3_is_two_contracting.1 e₃).trans_lt (by norm_num)
  have hdet_sign : 0 < (-1 : ℝ) ^ 3 * (hop3Jacobian e₃).det := by
    norm_num
    linarith
  have hstab := coro_local_asymptotic_stability (n := 3) (by omega) he3_eq
    (hasFDerivAt_hop3Field e₃) (p := ∞) (Or.inr (Or.inr rfl)) (T := 1) (by simp) hτ hdet_sign
  exact ⟨hdet_neg, hstab.1, hstab.2⟩

/-- **Global boundedness of all trajectories of `hop3Field` (`root.tex:2167`)**: every global
forward ODE solution `x` of `hop3Field` satisfies
`|x t i| ≤ max |x 0 i| (3 * 49 / 100)` for all `t ≥ 0` and `i : Fin 3`. -/
theorem hop3_trajectories_bounded {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol hop3Field Set.univ (x 0) x) :
    ∀ t ≥ (0 : ℝ), ∀ i : Fin 3, |x t i| ≤ max |x 0 i| (3 * (49 / 100 : ℝ)) := by
  intro t ht i
  have hcont : ContinuousOn (fun s : ℝ ↦ x s i) (Set.Ici 0) :=
    (continuous_apply i).comp_continuousOn hx.continuousOn
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ x r i) (hop3Field (x s) i) (Set.Ici s) s := fun s hs ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
      s (hx.hasDerivWithinAt_Ici hs)
  have hsum_abs : ∀ y : Fin 3 → ℝ, |∑ j : Fin 3, Real.tanh (y j)| ≤ 3 := fun y ↦ by
    calc |∑ j : Fin 3, Real.tanh (y j)|
        ≤ ∑ j : Fin 3, |Real.tanh (y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_le]
          exact ⟨by linarith [Real.tanh_lt_one (-y j), Real.tanh_neg (y j)],
            (Real.tanh_lt_one (y j)).le⟩
      _ = 3 := by norm_num
  have hμ : (0 : ℝ) < 100 / 49 := by norm_num
  have hexp_le : Real.exp (-(100 / 49 : ℝ) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hexp_nn : 0 ≤ Real.exp (-(100 / 49 : ℝ) * t) := (Real.exp_pos _).le
  have hup := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (V := fun s ↦ x s i)
    (V' := fun s ↦ hop3Field (x s) i) (c := 3) hμ hcont hderiv
    (fun s _ ↦ by
      simp only [hop3Field_apply]
      have hb := (abs_le.mp (hsum_abs (x s))).2
      linarith)
    ht
  have hlow := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (V := fun s ↦ -x s i)
    (V' := fun s ↦ -hop3Field (x s) i) (c := 3) hμ hcont.neg (fun s hs ↦ (hderiv s hs).neg)
    (fun s _ ↦ by
      simp only [hop3Field_apply]
      have hb := (abs_le.mp (hsum_abs (x s))).1
      linarith)
    ht
  have hratio : (3 : ℝ) / (100 / 49 : ℝ) = 3 * (49 / 100 : ℝ) := by norm_num
  rw [hratio] at hup hlow
  set M := max |x 0 i| (3 * (49 / 100 : ℝ))
  have hM1 : x 0 i ≤ M := (le_abs_self _).trans (le_max_left _ _)
  have hM2 : -x 0 i ≤ M := (neg_le_abs _).trans (le_max_left _ _)
  have hM3 : 3 * (49 / 100 : ℝ) ≤ M := le_max_right _ _
  rw [abs_le]
  constructor <;> nlinarith

end Hopfield3D

end Papers.arxiv_2209_01046
