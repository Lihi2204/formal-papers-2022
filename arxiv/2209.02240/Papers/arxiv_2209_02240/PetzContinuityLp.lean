module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.SchattenLp

import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Schatten-`p` and `ℓ₂` Petz Continuity Estimates (Theorem 3.11 & Remark 3.11)

Formalizes the PSD partial-trace Schatten-`p` inequality and the Schatten-`p` / Hilbert–Schmidt
continuity estimates for the tripartite Petz recovery map from Section 3 of Li Gao and Nengkun Yu,
*Sample optimal tomography of quantum Markov chains* (`arXiv:2209.02240`):

* **PSD Partial-Trace Schatten-`p` Bound** (`schattenNorm_le_card_rpow_mul_partialTraceLeft` and
  `schattenNorm_le_card_rpow_mul_partialTraceRight`):
  `‖M_{AR}‖_p ≤ d_A^{1 - 1/p} ‖Tr_A M_{AR}‖_p` for every positive semidefinite matrix `M_{AR}` and
  all `1 ≤ p ≤ ∞` (proved via Gram block decomposition and sign-unitary pinching), resolving the
  reversed-direction prose typo in `main.tex` L887.
* **Remark 3.11** (`main.tex` L940–948) and **Theorem 3.11** (`Petz-2`, `main.tex` L845–938):
  Continuity of the tripartite Petz recovery map in Schatten-`p` norm (for all `1 ≤ p ≤ ∞`) and in
  Hilbert–Schmidt (`ℓ₂`) norm (`p = 2`), holding unconditionally even for singular `ρ_B, σ_B`.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder ENNReal Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_02240

/-- For a positive semidefinite matrix `M` and any orthonormal eigenbasis `(e_i)_{i : ι}` of
`Matrix.toEuclideanLin M` with nonnegative eigenvalues `μ : ι → ℝ`, the `p`-th power of the
Schatten `p`-norm (`1 ≤ p < ∞`) equals `∑ i, (μ i)^p`. -/
private theorem schattenNorm_rpow_eq_sum_of_eigenbasis {n ι : Type*} [Fintype n] [Fintype ι]
    [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (he : ∀ i, Matrix.toEuclideanLin M (e i) = (μ i : ℂ) • e i)
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (htop : p ≠ ∞) :
    schattenNorm p M ^ p.toReal = ∑ i : ι, μ i ^ p.toReal := by
  classical
  have hp_pos : 0 < p.toReal := by
    have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1.out
    linarith
  let N := Fintype.card ι
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ n) = N := by
    simpa [N] using (Module.finrank_eq_card_basis e.toBasis)
  let π0 : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let perm := Tuple.sort (fun k : Fin N => OrderDual.toDual (μ (π0 k)))
  let π : Fin N ≃ ι := perm.trans π0
  have hanti : Antitone (fun k : Fin N => μ (π k)) := fun a b hab =>
    Tuple.monotone_sort (fun k : Fin N => OrderDual.toDual (μ (π0 k))) hab
  let e' : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ n) := e.reindex π.symm
  have hsv : ∀ k : Fin N, (Matrix.toEuclideanLin M).singularValues k = μ (π k) := by
    intro k
    have hanti2 : Antitone (fun j : Fin N => μ (π j) ^ 2) := fun a b hab =>
      pow_le_pow_left₀ (hμ _) (hanti hab) 2
    have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (Matrix.toEuclideanLin M) e' hanti2 (fun j => by
        have h1 : Matrix.toEuclideanLin M (e' j) = (μ (π j) : ℂ) • e' j := by
          simpa [e', OrthonormalBasis.reindex_apply] using he (π j)
        rw [LinearMap.comp_apply, adjoint_toEuclideanLin, hM.eq, h1, map_smul, h1, smul_smul]
        congr 1
        rw [sq]
        push_cast
        rfl) k
    nlinarith [LinearMap.singularValues_nonneg (Matrix.toEuclideanLin M) k, hμ (π k)]
  rw [schattenNorm_eq_piLp_of_le p M hfin.le, PiLp.norm_eq_sum hp_pos]
  simp only [Real.norm_eq_abs]
  have hsum_nn : 0 ≤ ∑ k : Fin N, |(Matrix.toEuclideanLin M).singularValues k| ^ p.toReal :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  calc ∑ k : Fin N, |(Matrix.toEuclideanLin M).singularValues k| ^ p.toReal
      = ∑ k : Fin N, μ (π k) ^ p.toReal :=
        Finset.sum_congr rfl fun k _ => by rw [hsv k, abs_of_nonneg (hμ (π k))]
    _ = ∑ i : ι, μ i ^ p.toReal := π.sum_comp fun i => μ i ^ p.toReal

section PartialTraceSchatten

variable {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype R]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq R]

/-- Block-diagonal matrix `⨁_{a ∈ A} X a` on `A × R`. -/
private noncomputable def blockDiagMatrix (X : A → Matrix R R ℂ) : Matrix (A × R) (A × R) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then X p.1 p.2 q.2 else 0

/-- For `1 ≤ p < ∞` and PSD blocks `X : A → Matrix R R ℂ`,
`∑ a, ‖X a‖_p^p = ‖blockDiagMatrix X‖_p^p`. -/
private theorem sum_schattenNorm_rpow_eq_blockDiag (X : A → Matrix R R ℂ)
    (hX : ∀ a, (X a).PosSemidef) (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (htop : p ≠ ∞) :
    ∑ a : A, schattenNorm p (X a) ^ p.toReal = schattenNorm p (blockDiagMatrix X) ^ p.toReal := by
  have hDh : (blockDiagMatrix X).IsHermitian := by
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    simp only [conjTranspose_apply, blockDiagMatrix, of_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simpa [conjTranspose_apply] using congrFun (congrFun (hX a₁).isHermitian.eq r₁) r₂
    · have ha' : a₂ ≠ a₁ := Ne.symm ha
      simp [ha, ha']
  let embed : A → EuclideanSpace ℂ R →ₗᵢ[ℂ] EuclideanSpace ℂ (A × R) := fun a =>
    { toFun := fun v => WithLp.toLp 2 fun p => if p.1 = a then v p.2 else 0
      map_add' := fun v w => by ext ⟨a', r'⟩; by_cases h : a' = a <;> simp [h]
      map_smul' := fun c v => by ext ⟨a', r'⟩; by_cases h : a' = a <;> simp [h]
      norm_map' := fun v => by
        change ‖WithLp.toLp 2 fun p : A × R => if p.1 = a then v p.2 else 0‖ = ‖v‖
        have hsq : ‖(WithLp.toLp 2 fun p : A × R => if p.1 = a then v p.2 else 0)‖ ^ 2 =
            ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; exact Finset.sum_eq_zero fun r' _ => by simp [ha']
          · simp
        nlinarith [norm_nonneg v,
          norm_nonneg (WithLp.toLp 2 fun p : A × R => if p.1 = a then v p.2 else 0)] }
  let e_raw : A × R → EuclideanSpace ℂ (A × R) := fun ar =>
    embed ar.1 ((hX ar.1).isHermitian.eigenvectorBasis ar.2)
  have he_ortho : Orthonormal ℂ e_raw := by
    rw [orthonormal_iff_ite]
    intro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [e_raw, Prod.mk.injEq, true_and]
      rw [(embed a₁).inner_map_map]
      exact orthonormal_iff_ite.mp (hX a₁).isHermitian.eigenvectorBasis.orthonormal r₁ r₂
    · have hne : (a₁, r₁) ≠ (a₂, r₂) := fun h => ha (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte, e_raw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun r' _ => ?_
      simp only [embed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      by_cases h1 : a' = a₁
      · subst h1; simp [ha]
      · simp [h1]
  let eD : OrthonormalBasis (A × R) ℂ (EuclideanSpace ℂ (A × R)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot he_ortho (by
      rw [Submodule.eq_bot_iff]
      intro v hv
      ext ⟨a, r⟩
      have horth : ∀ r' : R, ⟪(hX a).isHermitian.eigenvectorBasis r',
          WithLp.toLp 2 (fun r'' => v (a, r''))⟫_ℂ = 0 := by
        intro r'
        have h0 : ⟪e_raw (a, r'), v⟫_ℂ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range_self (a, r'))) hv
        have heq : ⟪e_raw (a, r'), v⟫_ℂ =
            ⟪(hX a).isHermitian.eigenvectorBasis r', WithLp.toLp 2 (fun r'' => v (a, r''))⟫_ℂ := by
          simp only [e_raw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · simp [embed]
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun r'' _ => by
              simp [embed, ha']
          · simp
        rw [← heq]
        exact h0
      have hvec : WithLp.toLp 2 (fun r'' => v (a, r'')) = 0 :=
        (hX a).isHermitian.eigenvectorBasis.repr.injective (by
          ext r'
          simpa [OrthonormalBasis.repr_apply_apply] using horth r')
      exact congrFun (congrArg WithLp.ofLp hvec) r)
  have heD_apply : ∀ ar : A × R, eD ar = e_raw ar := fun ar => by
    simp [eD]
  have heD_eig : ∀ ar : A × R, Matrix.toEuclideanLin (blockDiagMatrix X) (eD ar) =
      (((hX ar.1).isHermitian.eigenvalues ar.2 : ℝ) : ℂ) • eD ar := by
    intro ⟨a, r⟩
    rw [heD_apply]
    ext ⟨a', r'⟩
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, blockDiagMatrix, of_apply, e_raw, embed, LinearIsometry.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · by_cases ha : a' = a
      · subst ha
        simp only [↓reduceIte]
        have hv := congrFun ((hX a').isHermitian.mulVec_eigenvectorBasis r) r'
        simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hv
      · simp [ha]
    · intro a'' _ ha''
      exact Finset.sum_eq_zero fun r'' _ => by simp [ha'']
    · simp
  have hRHS := schattenNorm_rpow_eq_sum_of_eigenbasis hDh eD
    (fun ar => (hX ar.1).eigenvalues_nonneg ar.2) heD_eig p htop
  rw [hRHS, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine schattenNorm_rpow_eq_sum_of_eigenbasis (hX a).isHermitian
    (hX a).isHermitian.eigenvectorBasis (fun r => (hX a).eigenvalues_nonneg r) (fun r => by
      ext r'
      have hv := congrFun ((hX a).isHermitian.mulVec_eigenvectorBasis r) r'
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hv) p htop

/-- Sign-unitary pinching bound: for any matrix `W : Matrix (A × R) (A × R) ℂ`, its block diagonal
`blockDiagMatrix (fun a => W_{a,a})` has Schatten `p`-norm at most `‖W‖_p`. -/
private theorem schattenNorm_blockDiag_le (W : Matrix (A × R) (A × R) ℂ)
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] :
    schattenNorm p (blockDiagMatrix fun a => Matrix.of fun r₁ r₂ => W (a, r₁) (a, r₂)) ≤
      schattenNorm p W := by
  let U : (A → Bool) → Matrix (A × R) (A × R) ℂ := fun s =>
    Matrix.diagonal fun ar => if s ar.1 then (1 : ℂ) else -1
  have hU : ∀ s : A → Bool, U s ∈ unitaryGroup (A × R) ℂ := fun s => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    simp only [U, Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : (a₁, r₁) = (a₂, r₂)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (a₁, r₁)]
      · simp only [↓reduceIte]
        cases s a₁ <;> norm_num
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : (a₁, r₁) = q
      · subst h1; simp [Ne.symm h]
      · simp [h1]
  have hcard_pos : (0 : ℝ) < (Fintype.card (A → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  have havg : blockDiagMatrix (fun a => Matrix.of fun r₁ r₂ => W (a, r₁) (a, r₂)) =
      (((Fintype.card (A → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ s : A → Bool, U s * W * (U s)ᴴ := by
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    simp only [blockDiagMatrix, of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hentry : ∀ s : A → Bool,
        (U s * W * (U s)ᴴ) (a₁, r₁) (a₂, r₂) =
          (if s a₁ then (1 : ℂ) else -1) * (if s a₂ then (1 : ℂ) else -1) *
            W (a₁, r₁) (a₂, r₂) := by
      intro s
      simp only [U, Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (a₂, r₂)]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (a₁, r₁)]
        · simp only [↓reduceIte]
          cases s a₁ <;> cases s a₂ <;> simp
        · intro q _ hq; simp [Ne.symm hq]
        · simp
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    simp_rw [hentry, ← Finset.sum_mul]
    by_cases ha : a₁ = a₂
    · subst ha
      have h1 : ∀ s : A → Bool,
          (if s a₁ then (1 : ℂ) else -1) * (if s a₁ then (1 : ℂ) else -1) = 1 := fun s => by
        cases s a₁ <;> norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      simp only [↓reduceIte, ← mul_assoc]
      have hcancel : (((Fintype.card (A → Bool) : ℝ)⁻¹ : ℝ) : ℂ) *
          (Fintype.card (A → Bool) : ℂ) = 1 := by
        norm_cast
        exact inv_mul_cancel₀ hcard_pos.ne'
      rw [hcancel, one_mul]
    · simp only [ha, ↓reduceIte]
      have hsum0 : ∑ s : A → Bool,
          (if s a₁ then (1 : ℂ) else -1) * (if s a₂ then (1 : ℂ) else -1) = 0 := by
        let flip : (A → Bool) ≃ (A → Bool) :=
          { toFun := fun s => Function.update s a₁ (!s a₁)
            invFun := fun s => Function.update s a₁ (!s a₁)
            left_inv := fun s => by
              funext a; by_cases h : a = a₁ <;> simp [h]
            right_inv := fun s => by
              funext a; by_cases h : a = a₁ <;> simp [h] }
        have hneg : ∀ s : A → Bool,
            (if flip s a₁ then (1 : ℂ) else -1) * (if flip s a₂ then (1 : ℂ) else -1) =
              -((if s a₁ then (1 : ℂ) else -1) * (if s a₂ then (1 : ℂ) else -1)) := by
          intro s
          have h1 : flip s a₁ = !s a₁ := by simp [flip]
          have h2 : flip s a₂ = s a₂ := by simp [flip, Ne.symm ha]
          rw [h1, h2]
          cases s a₁ <;> cases s a₂ <;> norm_num
        have heq := flip.sum_comp fun s =>
          (if s a₁ then (1 : ℂ) else -1) * (if s a₂ then (1 : ℂ) else -1)
        simp_rw [hneg, Finset.sum_neg_distrib] at heq
        have h2 : (2 : ℂ) * ∑ s : A → Bool,
            (if s a₁ then (1 : ℂ) else -1) * (if s a₂ then (1 : ℂ) else -1) = 0 := by
          linear_combination -heq
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hsum0, zero_mul, mul_zero]
  rw [havg, schattenNorm_smul]
  have hnorm_c : ‖(((Fintype.card (A → Bool) : ℝ)⁻¹ : ℝ) : ℂ)‖ =
      (Fintype.card (A → Bool) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  rw [hnorm_c]
  calc (Fintype.card (A → Bool) : ℝ)⁻¹ * schattenNorm p (∑ s : A → Bool, U s * W * (U s)ᴴ)
      ≤ (Fintype.card (A → Bool) : ℝ)⁻¹ * ∑ s : A → Bool, schattenNorm p (U s * W * (U s)ᴴ) := by
        gcongr
        exact schattenNorm_sum_le p _ _
    _ = (Fintype.card (A → Bool) : ℝ)⁻¹ * ∑ _s : A → Bool, schattenNorm p W := by
        congr 1
        exact Finset.sum_congr rfl fun s _ => schattenNorm_conj_unitary p (hU s) W
    _ = schattenNorm p W := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- **PSD partial-trace Schatten-`p` inequality (left trace)** (`1 ≤ p ≤ ∞`):
For every positive semidefinite matrix `M` on `A × R`,
`‖M‖_p ≤ d_A^{1/p'} ‖Tr_A M‖_p`, where `1/p' = 1 - 1/p` (`1` for `p = ∞`). -/
theorem schattenNorm_le_card_rpow_mul_partialTraceLeft (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    {M : Matrix (A × R) (A × R) ℂ} (hM : M.PosSemidef) :
    schattenNorm p M ≤
      (Fintype.card A : ℝ) ^ (if p = ∞ then (1 : ℝ) else 1 - 1 / p.toReal) *
        schattenNorm p (partialTraceLeft M) := by
  let B : Matrix (A × R) (A × R) ℂ := CFC.sqrt M
  have hBh : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hBB : B * B = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let Bslice : A → Matrix (A × R) R ℂ := fun a => Matrix.of fun x r => B x (a, r)
  let X : A → Matrix R R ℂ := fun a => Matrix.of fun r₁ r₂ => M (a, r₁) (a, r₂)
  have hX_eq : ∀ a : A, X a = (Bslice a)ᴴ * Bslice a := fun a => by
    ext r₁ r₂
    have hpt := congrFun (congrFun hBB (a, r₁)) (a, r₂)
    have hBsym : ∀ x y, star (B x y) = B y x := fun x y => by
      simpa [conjTranspose_apply] using congrFun (congrFun hBh y) x
    simpa only [X, Bslice, of_apply, Matrix.mul_apply, conjTranspose_apply, hBsym] using hpt.symm
  have hX_psd : ∀ a : A, (X a).PosSemidef := fun a => by
    rw [hX_eq a]
    exact posSemidef_conjTranspose_mul_self _
  have hM_sum : M = ∑ a : A, Bslice a * (Bslice a)ᴴ := by
    rw [← hBB]
    ext x y
    have hBsym : ∀ u v, star (B u v) = B v u := fun u v => by
      simpa [conjTranspose_apply] using congrFun (congrFun hBh v) u
    simp only [Matrix.mul_apply, Matrix.sum_apply, Bslice, of_apply, conjTranspose_apply,
      Fintype.sum_prod_type, hBsym]
  have hstep1 : schattenNorm p M ≤ ∑ a : A, schattenNorm p (X a) := by
    calc schattenNorm p M
        = schattenNorm p (∑ a : A, Bslice a * (Bslice a)ᴴ) := by rw [← hM_sum]
      _ ≤ ∑ a : A, schattenNorm p (Bslice a * (Bslice a)ᴴ) := schattenNorm_sum_le p _ _
      _ = ∑ a : A, schattenNorm p ((Bslice a)ᴴ * Bslice a) :=
          Finset.sum_congr rfl fun a _ =>
            schattenNorm_mul_conjTranspose_eq_conjTranspose_mul p (Bslice a)
      _ = ∑ a : A, schattenNorm p (X a) :=
          Finset.sum_congr rfl fun a _ => by rw [← hX_eq a]
  let Rcol : Matrix R (A × R) ℂ := Matrix.of fun r ar => CFC.sqrt (X ar.1) r ar.2
  have hRR : Rcol * Rcolᴴ = partialTraceLeft M := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Rcol, of_apply, Fintype.sum_prod_type,
      partialTraceLeft_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hXs : (CFC.sqrt (X a))ᴴ = CFC.sqrt (X a) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X a))).isHermitian.eq
    have hXsym : ∀ u v, star (CFC.sqrt (X a) u v) = CFC.sqrt (X a) v u := fun u v => by
      simpa [conjTranspose_apply] using congrFun (congrFun hXs v) u
    have hpt := congrFun (congrFun (CFC.sqrt_mul_sqrt_self (X a) (hX_psd a).nonneg) r₁) r₂
    simpa only [Matrix.mul_apply, hXsym, X, of_apply] using hpt
  have hRdiag : blockDiagMatrix (fun a => Matrix.of fun r₁ r₂ =>
      (Rcolᴴ * Rcol) (a, r₁) (a, r₂)) = blockDiagMatrix X := by
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    simp only [blockDiagMatrix, of_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte]
      have hXs : (CFC.sqrt (X a₁))ᴴ = CFC.sqrt (X a₁) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X a₁))).isHermitian.eq
      have hXsym : ∀ u v, star (CFC.sqrt (X a₁) u v) = CFC.sqrt (X a₁) v u := fun u v => by
        simpa [conjTranspose_apply] using congrFun (congrFun hXs v) u
      have hpt := congrFun (congrFun (CFC.sqrt_mul_sqrt_self (X a₁) (hX_psd a₁).nonneg) r₁) r₂
      simpa only [Matrix.mul_apply, conjTranspose_apply, Rcol, of_apply, hXsym] using hpt
    · simp [ha]
  have hD_le : schattenNorm p (blockDiagMatrix X) ≤ schattenNorm p (partialTraceLeft M) := by
    calc schattenNorm p (blockDiagMatrix X)
        = schattenNorm p (blockDiagMatrix fun a => Matrix.of fun r₁ r₂ =>
            (Rcolᴴ * Rcol) (a, r₁) (a, r₂)) := by rw [← hRdiag]
      _ ≤ schattenNorm p (Rcolᴴ * Rcol) := schattenNorm_blockDiag_le (Rcolᴴ * Rcol) p
      _ = schattenNorm p (Rcol * Rcolᴴ) :=
          (schattenNorm_mul_conjTranspose_eq_conjTranspose_mul p Rcol).symm
      _ = schattenNorm p (partialTraceLeft M) := by rw [hRR]
  by_cases htop : p = ∞
  · subst htop
    simp only [↓reduceIte, Real.rpow_one]
    have hXa_le : ∀ a : A, schattenNorm ∞ (X a) ≤ schattenNorm ∞ (blockDiagMatrix X) := by
      intro a
      let E : Matrix (A × R) R ℂ := Matrix.of fun ar r' => if ar = (a, r') then 1 else 0
      have hEiso : Eᴴ * E = 1 := by
        ext r₁ r₂
        simp only [Matrix.mul_apply, conjTranspose_apply, E, of_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single r₁]
          · by_cases h : r₁ = r₂ <;> simp [h]
          · intro r' _ hr'; simp [hr']
          · simp
        · intro a' _ ha'; exact Finset.sum_eq_zero fun r' _ => by simp [ha']
        · simp
      have hEconj : Eᴴ * blockDiagMatrix X * E = X a := by
        ext r₁ r₂
        simp only [Matrix.mul_apply, conjTranspose_apply, E, blockDiagMatrix, of_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single r₂]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single r₁]
              · simp
              · intro r' _ hr'; simp [hr']
              · simp
            · intro a' _ ha'; exact Finset.sum_eq_zero fun r' _ => by simp [ha']
            · simp
          · intro r' _ hr'; simp [hr']
          · simp
        · intro a' _ ha'; exact Finset.sum_eq_zero fun r' _ => by simp [ha']
        · simp
      rw [← hEconj]
      have hEh_le : ∀ y : EuclideanSpace ℂ (A × R),
          ‖Matrix.toEuclideanLin Eᴴ y‖ ≤ 1 * ‖y‖ := by
        intro y
        rw [one_mul]
        have hsq : ‖Matrix.toEuclideanLin Eᴴ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          have h1 : ∀ r : R, ‖Matrix.toEuclideanLin Eᴴ y r‖ ^ 2 = ‖y (a, r)‖ ^ 2 := fun r => by
            congr 1
            have hv : Matrix.toEuclideanLin Eᴴ y r = y (a, r) := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                conjTranspose_apply, E, of_apply, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single r]
                · simp
                · intro r' _ hr'; simp [hr']
                · simp
              · intro a' _ ha'; exact Finset.sum_eq_zero fun r' _ => by simp [ha']
              · simp
            rw [hv]
          simp_rw [h1]
          exact Finset.single_le_sum (f := fun a' => ∑ r : R, ‖y (a', r)‖ ^ 2)
            (fun a' _ => Finset.sum_nonneg fun r _ => sq_nonneg _) (Finset.mem_univ a)
        nlinarith [norm_nonneg y, norm_nonneg (Matrix.toEuclideanLin Eᴴ y)]
      calc schattenNorm ∞ (Eᴴ * blockDiagMatrix X * E)
          ≤ 1 * schattenNorm ∞ (Eᴴ * blockDiagMatrix X) :=
            schattenNorm_mul_le_right ∞ (Eᴴ * blockDiagMatrix X) E zero_le_one fun x => by
              rw [one_mul, norm_toEuclideanLin_isometry hEiso]
        _ = schattenNorm ∞ (Eᴴ * blockDiagMatrix X) := one_mul _
        _ ≤ 1 * schattenNorm ∞ (blockDiagMatrix X) :=
            schattenNorm_mul_le_left ∞ Eᴴ (blockDiagMatrix X) hEh_le
        _ = schattenNorm ∞ (blockDiagMatrix X) := one_mul _
    calc schattenNorm ∞ M
        ≤ ∑ a : A, schattenNorm ∞ (X a) := hstep1
      _ ≤ ∑ _a : A, schattenNorm ∞ (blockDiagMatrix X) :=
          Finset.sum_le_sum fun a _ => hXa_le a
      _ = (Fintype.card A : ℝ) * schattenNorm ∞ (blockDiagMatrix X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card A : ℝ) * schattenNorm ∞ (partialTraceLeft M) := by gcongr
  · simp only [htop, ↓reduceIte]
    have hp_ge1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1.out
    have hp_pos : 0 < p.toReal := by linarith
    have hsum_eq := sum_schattenNorm_rpow_eq_blockDiag X hX_psd p htop
    rcases eq_or_lt_of_le hp_ge1 with hp_eq1 | hp_gt1
    · have hexp0 : 1 - 1 / p.toReal = 0 := by rw [← hp_eq1]; norm_num
      rw [hexp0, Real.rpow_zero, one_mul]
      have h1 : ∑ a : A, schattenNorm p (X a) = schattenNorm p (blockDiagMatrix X) := by
        simpa [← hp_eq1, Real.rpow_one] using hsum_eq
      linarith
    · let q : ℝ := p.toReal / (p.toReal - 1)
      have hpq : p.toReal.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
        simp only [q]
        have hne : p.toReal - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hne]
        ring⟩
      have h1q : 1 / q = 1 - 1 / p.toReal := by
        simp only [q]
        have hne : p.toReal - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hne]
      have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
        (f := fun a : A => schattenNorm p (X a)) (g := fun _ : A => (1 : ℝ))
        hpq (fun a _ => schattenNorm_nonneg p (X a)) (fun _ _ => zero_le_one)
      simp only [mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hhold
      rw [hsum_eq, ← Real.rpow_mul (schattenNorm_nonneg p _), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one, h1q] at hhold
      calc schattenNorm p M
          ≤ ∑ a : A, schattenNorm p (X a) := hstep1
        _ ≤ schattenNorm p (blockDiagMatrix X) * (Fintype.card A : ℝ) ^ (1 - 1 / p.toReal) := hhold
        _ = (Fintype.card A : ℝ) ^ (1 - 1 / p.toReal) * schattenNorm p (blockDiagMatrix X) :=
            mul_comm _ _
        _ ≤ (Fintype.card A : ℝ) ^ (1 - 1 / p.toReal) * schattenNorm p (partialTraceLeft M) := by
            gcongr

/-- **PSD partial-trace Schatten-`p` inequality (right trace)** (`1 ≤ p ≤ ∞`):
For every positive semidefinite matrix `M` on `R × C`,
`‖M‖_p ≤ d_C^{1/p'} ‖Tr_C M‖_p`, where `1/p' = 1 - 1/p` (`1` for `p = ∞`). -/
theorem schattenNorm_le_card_rpow_mul_partialTraceRight (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    {M : Matrix (R × C) (R × C) ℂ} (hM : M.PosSemidef) :
    schattenNorm p M ≤
      (Fintype.card C : ℝ) ^ (if p = ∞ then (1 : ℝ) else 1 - 1 / p.toReal) *
        schattenNorm p (partialTraceRight M) := by
  let e := Equiv.prodComm C R
  let M' : Matrix (C × R) (C × R) ℂ := Matrix.reindex e.symm e.symm M
  have hM' : M'.PosSemidef := hM.submatrix _
  let U : Matrix (C × R) (R × C) ℂ := Matrix.of fun p q => if e p = q then 1 else 0
  have hUiso : Uᴴ * U = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm q₁)]
    · by_cases h : q₁ = q₂ <;> simp [h]
    · intro x _ hx
      have : e x ≠ q₁ := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · simp
  have hUhiso : Uᴴᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    ext p₁ p₂
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e p₁)]
    · by_cases h : p₁ = p₂
      · subst h; simp
      · have hne : e p₂ ≠ e p₁ := fun h' => h (e.injective h').symm
        simp [h, hne]
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  have hM'_eq : M' = U * M * Uᴴ := by
    ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    simp only [M', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      conjTranspose_apply, U, of_apply]
    rw [Finset.sum_eq_single (r₂, c₂)]
    · simp only [e, Equiv.prodComm_apply, Prod.swap_prod_mk, ↓reduceIte]
      rw [Finset.sum_eq_single (r₁, c₁)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · intro q _ hq
      simp only [e, Equiv.prodComm_apply, Prod.swap_prod_mk]
      simp [Ne.symm hq]
    · simp
  have hnorm_eq : schattenNorm p M = schattenNorm p M' := by
    have hle1 : schattenNorm p M' ≤ schattenNorm p M := by
      rw [hM'_eq]
      calc schattenNorm p (U * M * Uᴴ)
          ≤ 1 * schattenNorm p (U * M) :=
            schattenNorm_mul_le_right p (U * M) Uᴴ zero_le_one fun x => by
              rw [one_mul, norm_toEuclideanLin_isometry hUhiso]
        _ = schattenNorm p (U * M) := one_mul _
        _ ≤ 1 * schattenNorm p M :=
            schattenNorm_mul_le_left p U M fun y => by
              rw [one_mul, norm_toEuclideanLin_isometry hUiso]
        _ = schattenNorm p M := one_mul _
    have hback : Uᴴ * M' * U = M := by
      rw [hM'_eq]
      calc Uᴴ * (U * M * Uᴴ) * U
          = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hUiso, Matrix.one_mul, Matrix.mul_one]
    have hle2 : schattenNorm p M ≤ schattenNorm p M' := by
      rw [← hback]
      calc schattenNorm p (Uᴴ * M' * U)
          ≤ 1 * schattenNorm p (Uᴴ * M') :=
            schattenNorm_mul_le_right p (Uᴴ * M') U zero_le_one fun x => by
              rw [one_mul, norm_toEuclideanLin_isometry hUiso]
        _ = schattenNorm p (Uᴴ * M') := one_mul _
        _ ≤ 1 * schattenNorm p M' :=
            schattenNorm_mul_le_left p Uᴴ M' fun y => by
              rw [one_mul, norm_toEuclideanLin_isometry hUhiso]
        _ = schattenNorm p M' := one_mul _
    exact le_antisymm hle2 hle1
  have hpt_eq : partialTraceLeft M' = partialTraceRight M := by
    ext r₁ r₂
    simp [M', partialTraceLeft_apply, partialTraceRight_apply, e]
  rw [hnorm_eq, ← hpt_eq]
  exact schattenNorm_le_card_rpow_mul_partialTraceLeft p hM'

omit [DecidableEq A] [DecidableEq R] in
/-- **PSD partial-trace Hilbert–Schmidt inequality** (`p = 2` specialization used in Theorem 3.11):
`‖M_{AR}‖₂ ≤ √d_A ‖Tr_A M_{AR}‖₂` for every positive semidefinite matrix `M_{AR}`. -/
theorem hilbertSchmidtNorm_le_sqrt_card_mul_partialTraceLeft
    {M : Matrix (A × R) (A × R) ℂ} (hM : M.PosSemidef) :
    hilbertSchmidtNorm M ≤
      Real.sqrt (Fintype.card A) * hilbertSchmidtNorm (partialTraceLeft M) := by
  classical
  have h := schattenNorm_le_card_rpow_mul_partialTraceLeft 2 hM
  rw [schattenNorm_two_eq_hilbertSchmidtNorm, schattenNorm_two_eq_hilbertSchmidtNorm] at h
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  simp only [h2ne, ↓reduceIte, ENNReal.toReal_ofNat] at h
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow] at h
  exact h

local instance instFactOneLeTwoMulLp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] : Fact (1 ≤ 2 * p) :=
  ⟨one_le_two_mul_of_one_le hp.out⟩

local instance instFactOneLeFourLp : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **Remark 3.11** (`main.tex` L940–948): Continuity of the tripartite Petz recovery map in
arbitrary Schatten `p`-norm (`1 ≤ p ≤ ∞`). Letting `α(p) = 1 / (2 p') = (1 - 1/p) / 2` (`1/2` for
`p = ∞`), for density matrices `ρ_{AB}, σ_{AB}, ρ_{BC}, σ_{BC}, ρ_B, σ_B` with
`ρ_B = Tr_A(ρ_{AB})` and `σ_B = Tr_C(σ_{BC})`:
`‖petzTripartiteState ρ_{AB} ρ_{BC} ρ_B - petzTripartiteState σ_{AB} σ_{BC} σ_B‖_p ≤
  2 d_A^{α(p)} ‖σ_{BC}^{1/2} - ρ_{BC}^{1/2}‖_{2p} +
  2 d_A^{α(p)} d_C^{α(p)} ‖σ_B^{1/2} - ρ_B^{1/2}‖_{2p} +
  2 d_C^{α(p)} ‖σ_{AB}^{1/2} - ρ_{AB}^{1/2}‖_{2p}`.
Holds unconditionally for all density matrices (including singular `ρ_B, σ_B`). -/
theorem remark_3_11_petz_schatten_p (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    {ρAB σAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ}
    (hρAB : IsDensityMatrix ρAB) (hσAB : IsDensityMatrix σAB)
    (hρBC : IsDensityMatrix ρBC) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) (hσB_eq : σB = partialTraceRight σBC) :
    let α : ℝ := (if p = ∞ then (1 : ℝ) else 1 - 1 / p.toReal) / 2
    schattenNorm p (petzTripartiteState ρAB ρBC ρB - petzTripartiteState σAB σBC σB) ≤
      2 * (Fintype.card A : ℝ) ^ α * schattenNorm (2 * p) (CFC.sqrt σBC - CFC.sqrt ρBC) +
        2 * (Fintype.card A : ℝ) ^ α * (Fintype.card C : ℝ) ^ α *
          schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB) +
        2 * (Fintype.card C : ℝ) ^ α * schattenNorm (2 * p) (CFC.sqrt σAB - CFC.sqrt ρAB) := by
  have hρB : IsDensityMatrix ρB := hρB_eq ▸ hρAB.partialTraceLeft
  have hσB : IsDensityMatrix σB := hσB_eq ▸ hσBC.partialTraceRight
  let β : ℝ := if p = ∞ then (1 : ℝ) else 1 - 1 / p.toReal
  let α : ℝ := β / 2
  have hα_sq : ∀ x : ℝ, 0 ≤ x → (x ^ α) ^ 2 = x ^ β := fun x hx => by
    rw [← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx]
    congr 1
    simp only [α]
    ring
  set X := petzTripartiteFactor ρAB ρBC ρB
  set Y := petzTripartiteFactor σAB σBC σB
  have h21 : (2 : ℝ≥0∞) * 1 = 2 := mul_one 2
  have hX_le1 : schattenNorm (2 * p) X ≤ 1 := by
    have hsq : schattenNorm (2 * p) X ^ 2 ≤ 1 := by
      rw [schattenNorm_sq_eq_mul_conjTranspose p X]
      calc schattenNorm p (X * Xᴴ)
          ≤ schattenNorm 1 (X * Xᴴ) := schattenNorm_le_schattenNorm_one p (X * Xᴴ)
        _ = schattenNorm 2 X ^ 2 := by
            have h := (schattenNorm_sq_eq_mul_conjTranspose 1 X).symm
            simpa only [h21] using h
        _ = hilbertSchmidtNorm X ^ 2 := by rw [schattenNorm_two_eq_hilbertSchmidtNorm]
        _ ≤ 1 := by
            have := hilbertSchmidtNorm_petzTripartiteFactor_le_one_left hρAB hρBC hρB_eq
            nlinarith [hilbertSchmidtNorm_nonneg X]
    nlinarith [schattenNorm_nonneg (2 * p) X]
  have hY_le1 : schattenNorm (2 * p) Y ≤ 1 := by
    have hsq : schattenNorm (2 * p) Y ^ 2 ≤ 1 := by
      rw [schattenNorm_sq_eq_mul_conjTranspose p Y]
      calc schattenNorm p (Y * Yᴴ)
          ≤ schattenNorm 1 (Y * Yᴴ) := schattenNorm_le_schattenNorm_one p (Y * Yᴴ)
        _ = schattenNorm 2 Y ^ 2 := by
            have h := (schattenNorm_sq_eq_mul_conjTranspose 1 Y).symm
            simpa only [h21] using h
        _ = hilbertSchmidtNorm Y ^ 2 := by rw [schattenNorm_two_eq_hilbertSchmidtNorm]
        _ ≤ 1 := by
            have := hilbertSchmidtNorm_petzTripartiteFactor_le_one_right hσAB hσBC hσB_eq
            nlinarith [hilbertSchmidtNorm_nonneg Y]
    nlinarith [schattenNorm_nonneg (2 * p) Y]
  have h4to2 := schattenNorm_mul_conjTranspose_sub_le p hX_le1 hY_le1
  rw [petzTripartiteFactor_mul_conjTranspose hρAB.posSemidef,
    petzTripartiteFactor_mul_conjTranspose hσAB.posSemidef] at h4to2
  set T₁ := liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
    liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB)
  set T₂ := liftBC (A := A) (CFC.sqrt σBC) *
    liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
    liftAB (C := C) (CFC.sqrt ρAB)
  set T₃ := liftBC (A := A) (CFC.sqrt σBC) *
    liftB (A := A) (C := C) (matrixInvSqrt σB) *
    liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB)
  have hsplit : X - Y = T₁ + T₂ + T₃ := by
    rw [show X = petzTripartiteFactor ρAB ρBC ρB from rfl,
      show Y = petzTripartiteFactor σAB σBC σB from rfl,
      petzTripartiteFactor_eq, petzTripartiteFactor_eq]
    simp only [T₁, T₂, T₃, liftBC_sub, liftB_sub, liftAB_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hABs : (CFC.sqrt ρAB)ᴴ = CFC.sqrt ρAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρAB)).isHermitian.eq
  have hσABs : (CFC.sqrt σAB)ᴴ = CFC.sqrt σAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σAB)).isHermitian.eq
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have hσBCs : (CFC.sqrt σBC)ᴴ = CFC.sqrt σBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σBC)).isHermitian.eq
  have hρBi : (matrixInvSqrt ρB)ᴴ = matrixInvSqrt ρB := (isHermitian_matrixInvSqrt ρB).eq
  have hσBi : (matrixInvSqrt σB)ᴴ = matrixInvSqrt σB := (isHermitian_matrixInvSqrt σB).eq
  have hptL_conj : ∀ Z : Matrix B B ℂ,
      partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ Z) * ρAB * ((1 : Matrix A A ℂ) ⊗ₖ Z)) =
        Z * ρB * Z := by
    intro Z
    conv_rhs => rw [hρB_eq]
    ext b₁ b₂
    simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    calc ∑ a : A, ∑ a₁ : A, ∑ b' : B,
            (∑ a₂ : A, ∑ b'' : B,
              (if a = a₂ then 1 else 0) * Z b₁ b'' * ρAB (a₂, b'') (a₁, b')) *
            ((if a₁ = a then 1 else 0) * Z b' b₂)
        = ∑ a : A, ∑ b' : B,
            (∑ b'' : B, Z b₁ b'' * ρAB (a, b'') (a, b')) * Z b' b₂ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [ite_true, one_mul]
            refine Finset.sum_congr rfl fun b' _ => ?_
            congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro a₂ _ ha₂; exact Finset.sum_eq_zero fun b'' _ => by simp [Ne.symm ha₂]
            · simp
          · intro a₁ _ ha₁; exact Finset.sum_eq_zero fun b' _ => by simp [ha₁]
          · simp
      _ = ∑ b' : B, (∑ b'' : B, Z b₁ b'' * ∑ a : A, ρAB (a, b'') (a, b')) * Z b' b₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b'' _ => (Finset.mul_sum ..).symm
  -- Bound Term 1
  have hT1 : schattenNorm (2 * p) T₁ ≤
      (Fintype.card A : ℝ) ^ α * schattenNorm (2 * p) (CFC.sqrt σBC - CFC.sqrt ρBC) := by
    have hsq : schattenNorm (2 * p) T₁ ^ 2 ≤
        ((Fintype.card A : ℝ) ^ α * schattenNorm (2 * p) (CFC.sqrt σBC - CFC.sqrt ρBC)) ^ 2 := by
      rw [schattenNorm_sq_eq_mul_conjTranspose p T₁, mul_pow, hα_sq _ (Nat.cast_nonneg _)]
      have hT1psd : (T₁ * T₁ᴴ).PosSemidef := by
        simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self T₁ᴴ
      have hpt1 : partialTraceLeft (T₁ * T₁ᴴ) =
          ((CFC.sqrt ρBC - CFC.sqrt σBC) * (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ))) *
            ((CFC.sqrt ρBC - CFC.sqrt σBC) * (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)))ᴴ := by
        let D := CFC.sqrt ρBC - CFC.sqrt σBC
        have hDh : Dᴴ = D := by rw [conjTranspose_sub, hBCs, hσBCs]
        have hT1_mul : T₁ * T₁ᴴ = liftBC (A := A) D *
            (liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * ρAB *
              ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB))) * liftBC (A := A) D := by
          have hT1_def : T₁ = liftBC (A := A) D *
              liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB) := rfl
          rw [hT1_def]
          simp only [conjTranspose_mul, liftAB_conjTranspose, liftB_conjTranspose,
            liftBC_conjTranspose, hABs, hρBi, hDh]
          have hinner : liftAB (C := C) (CFC.sqrt ρAB) * liftAB (C := C) (CFC.sqrt ρAB) =
              liftAB (C := C) ρAB := by
            rw [← liftAB_mul, CFC.sqrt_mul_sqrt_self ρAB hρAB.posSemidef.nonneg]
          have hmid : liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) ρAB *
              liftB (A := A) (C := C) (matrixInvSqrt ρB) =
              liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * ρAB *
                ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)) := by
            rw [liftB_eq_liftAB (C := C), ← liftAB_mul, ← liftAB_mul]
          calc liftBC (A := A) D * liftB (A := A) (C := C) (matrixInvSqrt ρB) *
                  liftAB (C := C) (CFC.sqrt ρAB) *
                  (liftAB (C := C) (CFC.sqrt ρAB) *
                    (liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftBC (A := A) D))
              = liftBC (A := A) D * (liftB (A := A) (C := C) (matrixInvSqrt ρB) *
                  (liftAB (C := C) (CFC.sqrt ρAB) * liftAB (C := C) (CFC.sqrt ρAB)) *
                    liftB (A := A) (C := C) (matrixInvSqrt ρB)) * liftBC (A := A) D := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hinner, hmid]
        change partialTraceA (T₁ * T₁ᴴ) = _
        rw [hT1_mul, partialTraceA_mul_liftBC, partialTraceA_liftBC_mul, partialTraceA_liftAB,
          hptL_conj, matrixInvSqrt_mul_self_mul_matrixInvSqrt hρB.posSemidef]
        have hPh : (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ))ᴴ =
            supportProj ρB ⊗ₖ (1 : Matrix C C ℂ) := by
          rw [conjTranspose_kronecker, conjTranspose_one,
            (posSemidef_supportProj ρB).isHermitian.eq]
        have hPid : (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) *
            (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) = supportProj ρB ⊗ₖ (1 : Matrix C C ℂ) := by
          rw [← mul_kronecker_mul, supportProj_mul_supportProj hρB.posSemidef.isHermitian,
            Matrix.mul_one]
        rw [conjTranspose_mul, hPh, hDh]
        calc D * (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) * D
            = D * ((supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) *
                (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ))) * D := by rw [hPid]
          _ = D * (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) *
                ((supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) * D) := by simp only [Matrix.mul_assoc]
      have hproj_le : schattenNorm (2 * p) ((CFC.sqrt ρBC - CFC.sqrt σBC) *
          (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ))) ≤
          schattenNorm (2 * p) (CFC.sqrt σBC - CFC.sqrt ρBC) := by
        have hPh : (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ))ᴴ =
            supportProj ρB ⊗ₖ (1 : Matrix C C ℂ) := by
          rw [conjTranspose_kronecker, conjTranspose_one,
            (posSemidef_supportProj ρB).isHermitian.eq]
        have hPid : (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) *
            (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) = supportProj ρB ⊗ₖ (1 : Matrix C C ℂ) := by
          rw [← mul_kronecker_mul, supportProj_mul_supportProj hρB.posSemidef.isHermitian,
            Matrix.mul_one]
        calc schattenNorm (2 * p) ((CFC.sqrt ρBC - CFC.sqrt σBC) *
                (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)))
            ≤ 1 * schattenNorm (2 * p) (CFC.sqrt ρBC - CFC.sqrt σBC) :=
              schattenNorm_mul_le_right (2 * p) _ _ zero_le_one
                (norm_toEuclideanLin_proj_le hPh hPid)
          _ = schattenNorm (2 * p) (CFC.sqrt σBC - CFC.sqrt ρBC) := by
              rw [one_mul, show CFC.sqrt ρBC - CFC.sqrt σBC = -(CFC.sqrt σBC - CFC.sqrt ρBC) by
                abel, schattenNorm_neg]
      calc schattenNorm p (T₁ * T₁ᴴ)
          ≤ (Fintype.card A : ℝ) ^ β * schattenNorm p (partialTraceLeft (T₁ * T₁ᴴ)) :=
            schattenNorm_le_card_rpow_mul_partialTraceLeft p hT1psd
        _ = (Fintype.card A : ℝ) ^ β *
              schattenNorm (2 * p) ((CFC.sqrt ρBC - CFC.sqrt σBC) *
                (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ))) ^ 2 := by
            rw [hpt1, ← schattenNorm_sq_eq_mul_conjTranspose p]
        _ ≤ (Fintype.card A : ℝ) ^ β *
              schattenNorm (2 * p) (CFC.sqrt σBC - CFC.sqrt ρBC) ^ 2 := by
            have hnn1 := schattenNorm_nonneg (2 * p) ((CFC.sqrt ρBC - CFC.sqrt σBC) *
              (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)))
            gcongr
    have hnnR : 0 ≤ (Fintype.card A : ℝ) ^ α *
        schattenNorm (2 * p) (CFC.sqrt σBC - CFC.sqrt ρBC) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg _ _)
    nlinarith [schattenNorm_nonneg (2 * p) T₁, hnnR]
  -- Bound Term 3
  have hT3 : schattenNorm (2 * p) T₃ ≤
      (Fintype.card C : ℝ) ^ α * schattenNorm (2 * p) (CFC.sqrt σAB - CFC.sqrt ρAB) := by
    have hsq : schattenNorm (2 * p) T₃ ^ 2 ≤
        ((Fintype.card C : ℝ) ^ α * schattenNorm (2 * p) (CFC.sqrt σAB - CFC.sqrt ρAB)) ^ 2 := by
      rw [schattenNorm_sq_eq_conjTranspose_mul p T₃, mul_pow, hα_sq _ (Nat.cast_nonneg _)]
      let e := (Equiv.prodAssoc A B C).symm
      set A3 : Matrix (A × B × C) (A × B × C) ℂ := T₃ᴴ * T₃
      let M3 : Matrix ((A × B) × C) ((A × B) × C) ℂ := Matrix.reindex e e A3
      have hM3_psd : M3.PosSemidef := (posSemidef_conjTranspose_mul_self T₃).submatrix _
      have hM3_norm : schattenNorm p A3 = schattenNorm p M3 := by
        let U : Matrix ((A × B) × C) (A × B × C) ℂ :=
          Matrix.of fun x y => if e.symm x = y then 1 else 0
        have hUiso : Uᴴ * U = 1 := by
          ext y₁ y₂
          simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (e y₁)]
          · by_cases h : y₁ = y₂ <;> simp [h]
          · intro x _ hx
            have : e.symm x ≠ y₁ := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
            simp [this]
          · simp
        have hUhiso : Uᴴᴴ * Uᴴ = 1 := by
          rw [conjTranspose_conjTranspose]
          ext x₁ x₂
          simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (e.symm x₁)]
          · by_cases h : x₁ = x₂
            · subst h; simp
            · have hne : e.symm x₂ ≠ e.symm x₁ := fun h' => h (e.symm.injective h').symm
              simp [h, hne]
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        have hM3_eq : M3 = U * A3 * Uᴴ := by
          ext x₁ x₂
          simp only [M3, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
            conjTranspose_apply, U, of_apply]
          rw [Finset.sum_eq_single (e.symm x₂)]
          · simp only [↓reduceIte, star_one, mul_one]
            rw [Finset.sum_eq_single (e.symm x₁)]
            · simp
            · intro y _ hy; simp [Ne.symm hy]
            · simp
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        have hle1 : schattenNorm p M3 ≤ schattenNorm p A3 := by
          rw [hM3_eq]
          calc schattenNorm p (U * A3 * Uᴴ)
              ≤ 1 * schattenNorm p (U * A3) :=
                schattenNorm_mul_le_right p _ Uᴴ zero_le_one fun x => by
                  rw [one_mul, norm_toEuclideanLin_isometry hUhiso]
            _ = schattenNorm p (U * A3) := one_mul _
            _ ≤ 1 * schattenNorm p A3 :=
                schattenNorm_mul_le_left p U _ fun y => by
                  rw [one_mul, norm_toEuclideanLin_isometry hUiso]
            _ = schattenNorm p A3 := one_mul _
        have hback : Uᴴ * M3 * U = A3 := by
          rw [hM3_eq]
          calc Uᴴ * (U * A3 * Uᴴ) * U
              = (Uᴴ * U) * A3 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = A3 := by rw [hUiso, Matrix.one_mul, Matrix.mul_one]
        have hle2 : schattenNorm p A3 ≤ schattenNorm p M3 := by
          rw [← hback]
          calc schattenNorm p (Uᴴ * M3 * U)
              ≤ 1 * schattenNorm p (Uᴴ * M3) :=
                schattenNorm_mul_le_right p _ U zero_le_one fun x => by
                  rw [one_mul, norm_toEuclideanLin_isometry hUiso]
            _ = schattenNorm p (Uᴴ * M3) := one_mul _
            _ ≤ 1 * schattenNorm p M3 :=
                schattenNorm_mul_le_left p Uᴴ M3 fun y => by
                  rw [one_mul, norm_toEuclideanLin_isometry hUhiso]
            _ = schattenNorm p M3 := one_mul _
        exact le_antisymm hle2 hle1
      have hpt3 : partialTraceRight M3 =
          (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) * (CFC.sqrt ρAB - CFC.sqrt σAB))ᴴ *
            (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) * (CFC.sqrt ρAB - CFC.sqrt σAB)) := by
        let D := CFC.sqrt ρAB - CFC.sqrt σAB
        have hDh : Dᴴ = D := by rw [conjTranspose_sub, hABs, hσABs]
        have hT3_mul : T₃ᴴ * T₃ = liftAB (C := C) D *
            liftBC (A := A) ((matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ)) * σBC *
              (matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ))) * liftAB (C := C) D := by
          have hT3_def : T₃ = liftBC (A := A) (CFC.sqrt σBC) *
              liftB (A := A) (C := C) (matrixInvSqrt σB) * liftAB (C := C) D := rfl
          rw [hT3_def]
          simp only [conjTranspose_mul, liftAB_conjTranspose, liftB_conjTranspose,
            liftBC_conjTranspose, hσBCs, hσBi, hDh]
          have hinner : liftBC (A := A) (CFC.sqrt σBC) * liftBC (A := A) (CFC.sqrt σBC) =
              liftBC (A := A) σBC := by
            rw [← liftBC_mul, CFC.sqrt_mul_sqrt_self σBC hσBC.posSemidef.nonneg]
          have hmid : liftB (A := A) (C := C) (matrixInvSqrt σB) * liftBC (A := A) σBC *
              liftB (A := A) (C := C) (matrixInvSqrt σB) =
              liftBC (A := A) ((matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ)) * σBC *
                (matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ))) := by
            rw [liftB_eq_liftBC (A := A), ← liftBC_mul, ← liftBC_mul]
          calc liftAB (C := C) D * (liftB (A := A) (C := C) (matrixInvSqrt σB) *
                  liftBC (A := A) (CFC.sqrt σBC)) *
                  (liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt σB) *
                    liftAB (C := C) D)
              = liftAB (C := C) D * (liftB (A := A) (C := C) (matrixInvSqrt σB) *
                  (liftBC (A := A) (CFC.sqrt σBC) * liftBC (A := A) (CFC.sqrt σBC)) *
                    liftB (A := A) (C := C) (matrixInvSqrt σB)) * liftAB (C := C) D := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hinner, hmid]
        change partialTraceC (T₃ᴴ * T₃) = _
        rw [hT3_mul, partialTraceC_mul_liftAB, partialTraceC_liftAB_mul, partialTraceC_liftBC,
          partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul, ← hσB_eq,
          matrixInvSqrt_mul_self_mul_matrixInvSqrt hσB.posSemidef]
        have hPh : ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB)ᴴ =
            (1 : Matrix A A ℂ) ⊗ₖ supportProj σB := by
          rw [conjTranspose_kronecker, conjTranspose_one,
            (posSemidef_supportProj σB).isHermitian.eq]
        have hPid : ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
            ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) = (1 : Matrix A A ℂ) ⊗ₖ supportProj σB := by
          rw [← mul_kronecker_mul, Matrix.mul_one,
            supportProj_mul_supportProj hσB.posSemidef.isHermitian]
        rw [conjTranspose_mul, hPh, hDh]
        calc D * ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) * D
            = D * (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
                ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB)) * D := by rw [hPid]
          _ = D * ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
                (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) * D) := by simp only [Matrix.mul_assoc]
      have hproj_le : schattenNorm (2 * p) (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
          (CFC.sqrt ρAB - CFC.sqrt σAB)) ≤
          schattenNorm (2 * p) (CFC.sqrt σAB - CFC.sqrt ρAB) := by
        have hPh : ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB)ᴴ =
            (1 : Matrix A A ℂ) ⊗ₖ supportProj σB := by
          rw [conjTranspose_kronecker, conjTranspose_one,
            (posSemidef_supportProj σB).isHermitian.eq]
        have hPid : ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
            ((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) = (1 : Matrix A A ℂ) ⊗ₖ supportProj σB := by
          rw [← mul_kronecker_mul, Matrix.mul_one,
            supportProj_mul_supportProj hσB.posSemidef.isHermitian]
        calc schattenNorm (2 * p) (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
                (CFC.sqrt ρAB - CFC.sqrt σAB))
            ≤ 1 * schattenNorm (2 * p) (CFC.sqrt ρAB - CFC.sqrt σAB) :=
              schattenNorm_mul_le_left (2 * p) _ _ (norm_toEuclideanLin_proj_le hPh hPid)
          _ = schattenNorm (2 * p) (CFC.sqrt σAB - CFC.sqrt ρAB) := by
              rw [one_mul, show CFC.sqrt ρAB - CFC.sqrt σAB = -(CFC.sqrt σAB - CFC.sqrt ρAB) by
                abel, schattenNorm_neg]
      calc schattenNorm p A3
          = schattenNorm p M3 := hM3_norm
        _ ≤ (Fintype.card C : ℝ) ^ β * schattenNorm p (partialTraceRight M3) :=
            schattenNorm_le_card_rpow_mul_partialTraceRight p hM3_psd
        _ = (Fintype.card C : ℝ) ^ β *
              schattenNorm (2 * p) (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
                (CFC.sqrt ρAB - CFC.sqrt σAB)) ^ 2 := by
            rw [hpt3, ← schattenNorm_sq_eq_conjTranspose_mul p]
        _ ≤ (Fintype.card C : ℝ) ^ β *
              schattenNorm (2 * p) (CFC.sqrt σAB - CFC.sqrt ρAB) ^ 2 := by
            have hnn3 := schattenNorm_nonneg (2 * p) (((1 : Matrix A A ℂ) ⊗ₖ supportProj σB) *
              (CFC.sqrt ρAB - CFC.sqrt σAB))
            gcongr
    have hnnR : 0 ≤ (Fintype.card C : ℝ) ^ α *
        schattenNorm (2 * p) (CFC.sqrt σAB - CFC.sqrt ρAB) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg _ _)
    nlinarith [schattenNorm_nonneg (2 * p) T₃, hnnR]
  -- Bound Term 2
  have hT2 : schattenNorm (2 * p) T₂ ≤
      (Fintype.card A : ℝ) ^ α * (Fintype.card C : ℝ) ^ α *
        schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB) := by
    have hsq : schattenNorm (2 * p) T₂ ^ 2 ≤
        ((Fintype.card A : ℝ) ^ α * (Fintype.card C : ℝ) ^ α *
          schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB)) ^ 2 := by
      rw [schattenNorm_sq_eq_mul_conjTranspose p T₂, mul_pow, mul_pow,
        hα_sq _ (Nat.cast_nonneg _), hα_sq _ (Nat.cast_nonneg _)]
      let K : Matrix B B ℂ := matrixInvSqrt ρB - matrixInvSqrt σB
      have hKh : Kᴴ = K := by rw [conjTranspose_sub, hρBi, hσBi]
      have hT2psd : (T₂ * T₂ᴴ).PosSemidef := by
        simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self T₂ᴴ
      let Z : Matrix (B × C) (B × C) ℂ :=
        CFC.sqrt σBC * ((K * CFC.sqrt ρB) ⊗ₖ (1 : Matrix C C ℂ))
      have hpt2A : partialTraceLeft (T₂ * T₂ᴴ) = Z * Zᴴ := by
        have hT2_mul : T₂ * T₂ᴴ = liftBC (A := A) (CFC.sqrt σBC) *
            liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ K) * ρAB * ((1 : Matrix A A ℂ) ⊗ₖ K)) *
            liftBC (A := A) (CFC.sqrt σBC) := by
          have hT2_def : T₂ = liftBC (A := A) (CFC.sqrt σBC) *
              liftB (A := A) (C := C) K * liftAB (C := C) (CFC.sqrt ρAB) := rfl
          rw [hT2_def]
          simp only [conjTranspose_mul, liftAB_conjTranspose, liftB_conjTranspose,
            liftBC_conjTranspose, hABs, hσBCs, hKh]
          have hinner : liftAB (C := C) (CFC.sqrt ρAB) * liftAB (C := C) (CFC.sqrt ρAB) =
              liftAB (C := C) ρAB := by
            rw [← liftAB_mul, CFC.sqrt_mul_sqrt_self ρAB hρAB.posSemidef.nonneg]
          have hmid : liftB (A := A) (C := C) K * liftAB (C := C) ρAB *
              liftB (A := A) (C := C) K =
              liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ K) * ρAB * ((1 : Matrix A A ℂ) ⊗ₖ K)) := by
            rw [liftB_eq_liftAB (C := C), ← liftAB_mul, ← liftAB_mul]
          calc liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) K *
                  liftAB (C := C) (CFC.sqrt ρAB) *
                  (liftAB (C := C) (CFC.sqrt ρAB) *
                    (liftB (A := A) (C := C) K * liftBC (A := A) (CFC.sqrt σBC)))
              = liftBC (A := A) (CFC.sqrt σBC) * (liftB (A := A) (C := C) K *
                  (liftAB (C := C) (CFC.sqrt ρAB) * liftAB (C := C) (CFC.sqrt ρAB)) *
                    liftB (A := A) (C := C) K) * liftBC (A := A) (CFC.sqrt σBC) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hinner, hmid]
        change partialTraceA (T₂ * T₂ᴴ) = _
        rw [hT2_mul, partialTraceA_mul_liftBC, partialTraceA_liftBC_mul, partialTraceA_liftAB,
          hptL_conj]
        have hρBs : (CFC.sqrt ρB)ᴴ = CFC.sqrt ρB :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρB)).isHermitian.eq
        simp only [Z, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hσBCs,
          hρBs, hKh, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((K * CFC.sqrt ρB) ⊗ₖ (1 : Matrix C C ℂ)), ← mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_assoc K (CFC.sqrt ρB),
          ← Matrix.mul_assoc (CFC.sqrt ρB) (CFC.sqrt ρB),
          CFC.sqrt_mul_sqrt_self ρB hρB.posSemidef.nonneg, ← Matrix.mul_assoc K ρB K]
      have hZ_psd : (Zᴴ * Z).PosSemidef := posSemidef_conjTranspose_mul_self Z
      have hpt2C : partialTraceRight (Zᴴ * Z) =
          (CFC.sqrt ρB * K * CFC.sqrt σB) * (CFC.sqrt ρB * K * CFC.sqrt σB)ᴴ := by
        have hρBs : (CFC.sqrt ρB)ᴴ = CFC.sqrt ρB :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρB)).isHermitian.eq
        have hσBs : (CFC.sqrt σB)ᴴ = CFC.sqrt σB :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σB)).isHermitian.eq
        have hZZ : Zᴴ * Z = ((CFC.sqrt ρB * K) ⊗ₖ (1 : Matrix C C ℂ)) * σBC *
            ((K * CFC.sqrt ρB) ⊗ₖ (1 : Matrix C C ℂ)) := by
          simp only [Z, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hσBCs,
            hρBs, hKh, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (CFC.sqrt σBC) (CFC.sqrt σBC),
            CFC.sqrt_mul_sqrt_self σBC hσBC.posSemidef.nonneg, ← Matrix.mul_assoc]
        rw [hZZ, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul,
          ← hσB_eq, conjTranspose_mul, conjTranspose_mul, hρBs, hσBs, hKh]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt σB) (CFC.sqrt σB),
          CFC.sqrt_mul_sqrt_self σB hσB.posSemidef.nonneg]
      have hmid_eq : CFC.sqrt ρB * K * CFC.sqrt σB =
          supportProj ρB * (CFC.sqrt σB - CFC.sqrt ρB) * supportProj σB := by
        have hσsP : CFC.sqrt σB * supportProj σB = CFC.sqrt σB := by
          have h := congrArg Matrix.conjTranspose (supportProj_mul_sqrt_eq hσB.posSemidef)
          rw [conjTranspose_mul, (posSemidef_supportProj σB).isHermitian.eq,
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σB)).isHermitian.eq] at h
          exact h
        simp only [K, Matrix.mul_sub, Matrix.sub_mul]
        rw [sqrt_mul_matrixInvSqrt hρB.posSemidef, Matrix.mul_assoc (CFC.sqrt ρB),
          matrixInvSqrt_mul_sqrt hσB.posSemidef, Matrix.mul_assoc (supportProj ρB), hσsP,
          supportProj_mul_sqrt_eq hρB.posSemidef]
      have hmid_le : schattenNorm (2 * p) (CFC.sqrt ρB * K * CFC.sqrt σB) ≤
          schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB) := by
        rw [hmid_eq]
        calc schattenNorm (2 * p) (supportProj ρB * (CFC.sqrt σB - CFC.sqrt ρB) * supportProj σB)
            ≤ 1 * schattenNorm (2 * p) (supportProj ρB * (CFC.sqrt σB - CFC.sqrt ρB)) :=
              schattenNorm_mul_le_right (2 * p) _ _ zero_le_one
                (norm_toEuclideanLin_proj_le (posSemidef_supportProj σB).isHermitian.eq
                  (supportProj_mul_supportProj hσB.posSemidef.isHermitian))
          _ = schattenNorm (2 * p) (supportProj ρB * (CFC.sqrt σB - CFC.sqrt ρB)) := one_mul _
          _ ≤ 1 * schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB) :=
              schattenNorm_mul_le_left (2 * p) _ _
                (norm_toEuclideanLin_proj_le (posSemidef_supportProj ρB).isHermitian.eq
                  (supportProj_mul_supportProj hρB.posSemidef.isHermitian))
          _ = schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB) := one_mul _
      calc schattenNorm p (T₂ * T₂ᴴ)
          ≤ (Fintype.card A : ℝ) ^ β * schattenNorm p (partialTraceLeft (T₂ * T₂ᴴ)) :=
            schattenNorm_le_card_rpow_mul_partialTraceLeft p hT2psd
        _ = (Fintype.card A : ℝ) ^ β * schattenNorm p (Zᴴ * Z) := by
            rw [hpt2A, schattenNorm_mul_conjTranspose_eq_conjTranspose_mul p Z]
        _ ≤ (Fintype.card A : ℝ) ^ β *
              ((Fintype.card C : ℝ) ^ β * schattenNorm p (partialTraceRight (Zᴴ * Z))) := by
            gcongr
            exact schattenNorm_le_card_rpow_mul_partialTraceRight p hZ_psd
        _ = (Fintype.card A : ℝ) ^ β * (Fintype.card C : ℝ) ^ β *
              schattenNorm (2 * p) (CFC.sqrt ρB * K * CFC.sqrt σB) ^ 2 := by
            rw [hpt2C, ← schattenNorm_sq_eq_mul_conjTranspose p]
            ring
        _ ≤ (Fintype.card A : ℝ) ^ β * (Fintype.card C : ℝ) ^ β *
              schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB) ^ 2 := by
            have hnn2 := schattenNorm_nonneg (2 * p) (CFC.sqrt ρB * K * CFC.sqrt σB)
            gcongr
    have hnnR : 0 ≤ (Fintype.card A : ℝ) ^ α * (Fintype.card C : ℝ) ^ α *
        schattenNorm (2 * p) (CFC.sqrt σB - CFC.sqrt ρB) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (schattenNorm_nonneg _ _)
    nlinarith [schattenNorm_nonneg (2 * p) T₂, hnnR]
  have htri : schattenNorm (2 * p) (X - Y) ≤
      schattenNorm (2 * p) T₁ + schattenNorm (2 * p) T₂ + schattenNorm (2 * p) T₃ := by
    rw [hsplit]
    linarith [schattenNorm_add_le (2 * p) (T₁ + T₂) T₃, schattenNorm_add_le (2 * p) T₁ T₂]
  linarith

/-- **Theorem 3.11** (`Petz-2`, `main.tex` L845–938): Continuity of the tripartite Petz recovery
map in Hilbert–Schmidt (`ℓ₂`) distance. For density matrices
`ρ_{AB}, σ_{AB}, ρ_{BC}, σ_{BC}, ρ_B, σ_B` with `ρ_B = Tr_A(ρ_{AB})` and `σ_B = Tr_C(σ_{BC})`:
`‖petzTripartiteState ρ_{AB} ρ_{BC} ρ_B - petzTripartiteState σ_{AB} σ_{BC} σ_B‖₂ ≤
  2 d_A^{1/4} ‖σ_{BC}^{1/2} - ρ_{BC}^{1/2}‖₄ +
  2 d_A^{1/4} d_C^{1/4} ‖σ_B^{1/2} - ρ_B^{1/2}‖₄ +
  2 d_C^{1/4} ‖σ_{AB}^{1/2} - ρ_{AB}^{1/2}‖₄`.
Holds unconditionally for all density matrices (even when `ρ_B, σ_B` are singular). -/
theorem theorem_3_11_petz_l2
    {ρAB σAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ}
    (hρAB : IsDensityMatrix ρAB) (hσAB : IsDensityMatrix σAB)
    (hρBC : IsDensityMatrix ρBC) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (petzTripartiteState ρAB ρBC ρB - petzTripartiteState σAB σBC σB) ≤
      2 * (Fintype.card A : ℝ) ^ (1 / 4 : ℝ) * schattenNorm 4 (CFC.sqrt σBC - CFC.sqrt ρBC) +
        2 * (Fintype.card A : ℝ) ^ (1 / 4 : ℝ) * (Fintype.card C : ℝ) ^ (1 / 4 : ℝ) *
          schattenNorm 4 (CFC.sqrt σB - CFC.sqrt ρB) +
        2 * (Fintype.card C : ℝ) ^ (1 / 4 : ℝ) * schattenNorm 4 (CFC.sqrt σAB - CFC.sqrt ρAB) := by
  have h := remark_3_11_petz_schatten_p 2 hρAB hσAB hρBC hσBC hρB_eq hσB_eq
  rw [schattenNorm_two_eq_hilbertSchmidtNorm] at h
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h22 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
  have hα : ((if (2 : ℝ≥0∞) = ∞ then (1 : ℝ) else 1 - 1 / (2 : ℝ≥0∞).toReal) / 2) =
      (1 / 4 : ℝ) := by
    simp only [h2ne, ↓reduceIte, ENNReal.toReal_ofNat]
    norm_num
  simpa only [hα, h22] using h

end PartialTraceSchatten

end Papers.arxiv_2209_02240
