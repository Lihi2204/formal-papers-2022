module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Papers.arxiv_2202_02184.QuantumEntropy
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Uniform continuity bounds for quantum entropies (Lemmas 1 and 2)

This module proves the Fannes–Audenaert continuity bound (`lemma_fannes`, Lemma 1) and the
Alicki–Fannes–Winter continuity bound (`lemma_alicki_fannes`, Lemma 2) of Mamindlapally and
Winter (`arXiv:2202.02184`, Section 3) unconditionally under standard Lean axioms.

## Main results

* `lemma_fannes`: `|S(ρ) - S(σ)| ≤ ε log₂ |A| + H₂(ε)` whenever `½ ‖ρ - σ‖₁ ≤ ε ≤ 1`.
* `lemma_alicki_fannes`: `|S(A | B)_ρ - S(A | B)_σ| ≤ 2 ε log₂ |A| + g(ε)` whenever
  `½ ‖ρ - σ‖₁ ≤ ε`.
* `abs_coherentInfo_sub_eq_abs_condEntropy_sub`:
  `|I(A ⟩ B)_ρ - I(A ⟩ B)_σ| = |S(A | B)_ρ - S(A | B)_σ|`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum
open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Spectral Jordan decomposition and Weyl/Lidskii trace-norm bound -/

section JordanSplit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_jordan_density_split {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hT : 0 < traceDistance ρ σ) :
    ∃ δp δm : Matrix ι ι ℂ,
      IsDensityMatrix δp ∧ IsDensityMatrix δm ∧
      ρ - σ = traceDistance ρ σ • (δp - δm) := by
  have hH : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let ev : ι → ℝ := hH.eigenvalues
  have hUmem : U ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hspec : ρ - σ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := hH.spectral_theorem
  have htr0 : ∑ i : ι, ev i = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self] at ht
    change (0 : ℂ) = ∑ i, (ev i : ℂ) at ht
    exact_mod_cast ht.symm
  have htn : ∑ i : ι, |ev i| = 2 * traceDistance ρ σ := by
    rw [traceDistance, ← hH.traceNorm_eq_sum_abs_eigenvalues]
    ring
  have hpos_sum : ∑ i : ι, max (ev i) 0 = traceDistance ρ σ := by
    have hpt (i : ι) : 2 * max (ev i) 0 = ev i + |ev i| := by
      rcases le_total 0 (ev i) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have hsum : 2 * ∑ i : ι, max (ev i) 0 = ∑ i : ι, ev i + ∑ i : ι, |ev i| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => hpt i
    linarith
  have hneg_sum : ∑ i : ι, max (-ev i) 0 = traceDistance ρ σ := by
    have hpt (i : ι) : 2 * max (-ev i) 0 = -ev i + |ev i| := by
      rcases le_total 0 (ev i) with h | h
      · rw [max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
      · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    have hsum : 2 * ∑ i : ι, max (-ev i) 0 = -(∑ i : ι, ev i) + ∑ i : ι, |ev i| := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => hpt i
    linarith
  set T := traceDistance ρ σ
  let Dp : Matrix ι ι ℂ := Matrix.diagonal fun i => ((max (ev i) 0 / T : ℝ) : ℂ)
  let Dm : Matrix ι ι ℂ := Matrix.diagonal fun i => ((max (-ev i) 0 / T : ℝ) : ℂ)
  have hDp_dens : IsDensityMatrix Dp := by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
      exact Complex.nonneg_iff.mpr ⟨div_nonneg (le_max_right _ _) hT.le, rfl⟩
    · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Finset.sum_div, hpos_sum,
        div_self hT.ne', Complex.ofReal_one]
  have hDm_dens : IsDensityMatrix Dm := by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
      exact Complex.nonneg_iff.mpr ⟨div_nonneg (le_max_right _ _) hT.le, rfl⟩
    · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Finset.sum_div, hneg_sum,
        div_self hT.ne', Complex.ofReal_one]
  refine ⟨U * Dp * Uᴴ, U * Dm * Uᴴ, hDp_dens.conj_unitary hUmem, hDm_dens.conj_unitary hUmem, ?_⟩
  have hDdiff : T • (Dp - Dm) = Matrix.diagonal fun i => (ev i : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dp, Dm, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      have : T * (max (ev i) 0 / T - max (-ev i) 0 / T) = max (ev i) 0 - max (-ev i) 0 := by
        field_simp [hT.ne']
      rw [this]
      rcases le_total 0 (ev i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · simp [Dp, Dm, hij]
  calc
    ρ - σ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := hspec
    _ = U * (T • (Dp - Dm)) * Uᴴ := by rw [hDdiff]
    _ = T • (U * Dp * Uᴴ - U * Dm * Uᴴ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

private theorem half_sum_abs_eigenvalues_le_traceDistance {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ∃ (p q : Fin (Fintype.card ι) → ℝ),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
      (∀ k, 0 ≤ q k) ∧ (∑ k, q k = 1) ∧
      Cslib.Quantum.vonNeumannEntropy ρ = (∑ k, Real.negMulLog (p k)) / Real.log 2 ∧
      Cslib.Quantum.vonNeumannEntropy σ = (∑ k, Real.negMulLog (q k)) / Real.log 2 ∧
      (1 / 2 : ℝ) * ∑ k, |p k - q k| ≤ traceDistance ρ σ := by
  let n := Fintype.card ι
  let E := EuclideanSpace ℂ ι
  have hn : Module.finrank ℂ E = n := finrank_euclideanSpace
  let Tρ : E →ₗ[ℂ] E := Matrix.toEuclideanLin ρ
  let Tσ : E →ₗ[ℂ] E := Matrix.toEuclideanLin σ
  have hTρ : Tρ.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hρ.posSemidef.isHermitian
  have hTσ : Tσ.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hσ.posSemidef.isHermitian
  let p : Fin n → ℝ := hTρ.eigenvalues hn
  let q : Fin n → ℝ := hTσ.eigenvalues hn
  have hinner_eq (A : Matrix ι ι ℂ) (x : E) :
      inner ℂ x (Matrix.toEuclideanLin A x) = star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hnonneg_p (k : Fin n) : 0 ≤ p k := by
    have hv := hTρ.apply_eigenvectorBasis hn k
    let v := hTρ.eigenvectorBasis hn k
    have hnorm : ‖v‖ = 1 := (hTρ.eigenvectorBasis hn).orthonormal.1 k
    have hq0 : 0 ≤ (star v.ofLp ⬝ᵥ (ρ *ᵥ v.ofLp)).re :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg v.ofLp)).1
    have hinner : star v.ofLp ⬝ᵥ (ρ *ᵥ v.ofLp) = (p k : ℂ) := by
      rw [← hinner_eq ρ v]
      change inner ℂ v (Tρ v) = _
      rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp [p]
    rw [hinner, Complex.ofReal_re] at hq0
    exact hq0
  have hnonneg_q (k : Fin n) : 0 ≤ q k := by
    have hv := hTσ.apply_eigenvectorBasis hn k
    let v := hTσ.eigenvectorBasis hn k
    have hnorm : ‖v‖ = 1 := (hTσ.eigenvectorBasis hn).orthonormal.1 k
    have hq0 : 0 ≤ (star v.ofLp ⬝ᵥ (σ *ᵥ v.ofLp)).re :=
      (Complex.nonneg_iff.mp (hσ.posSemidef.dotProduct_mulVec_nonneg v.ofLp)).1
    have hinner : star v.ofLp ⬝ᵥ (σ *ᵥ v.ofLp) = (q k : ℂ) := by
      rw [← hinner_eq σ v]
      change inner ℂ v (Tσ v) = _
      rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp [q]
    rw [hinner, Complex.ofReal_re] at hq0
    exact hq0
  have hdiag_eq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
      let TA : E →ₗ[ℂ] E := Matrix.toEuclideanLin A
      let hTA : TA.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
      Cslib.Quantum.vonNeumannEntropy A =
        (∑ k, Real.negMulLog (hTA.eigenvalues hn k)) / Real.log 2 ∧
        ∑ k, hTA.eigenvalues hn k = A.trace.re := by
    intro TA hTA
    let b := hTA.eigenvectorBasis hn
    let V : Matrix ι (Fin n) ℂ := Matrix.of fun i k => (b k).ofLp i
    have hV : Vᴴ * V = 1 := by
      ext k l
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hkl : inner ℂ (b k) (b l) = if k = l then 1 else 0 :=
        orthonormal_iff_ite.mp b.orthonormal k l
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hkl
      simpa only [V, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct, Pi.star_apply]
        using hkl
    have hA_eq : A = V * Matrix.diagonal (fun k => (hTA.eigenvalues hn k : ℂ)) * Vᴴ := by
      have hVV : V * Vᴴ = 1 := by
        let e := Fintype.equivFin ι
        let V' : Matrix (Fin n) (Fin n) ℂ := Matrix.submatrix V e.symm id
        have hV' : V'ᴴ * V' = 1 := by
          ext k l
          have := congrFun (congrFun hV k) l
          simpa [V', Matrix.mul_apply, Matrix.conjTranspose_apply, ← e.symm.sum_comp] using this
        have hV'2 : V' * V'ᴴ = 1 := mul_eq_one_comm.mp hV'
        ext i j
        have := congrFun (congrFun hV'2 (e i)) (e j)
        simpa [V', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      suffices hAV : A * V = V * Matrix.diagonal (fun k => (hTA.eigenvalues hn k : ℂ)) by
        calc
          A = A * (V * Vᴴ) := by rw [hVV, Matrix.mul_one]
          _ = (A * V) * Vᴴ := by rw [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun k => (hTA.eigenvalues hn k : ℂ)) * Vᴴ := by rw [hAV]
      ext i k
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have hbk : (A *ᵥ (b k).ofLp) i = ((hTA.eigenvalues hn k : ℂ) * (b k).ofLp i) :=
        congrFun (congrArg WithLp.ofLp (hTA.apply_eigenvectorBasis hn k)) i
      simpa [V, Matrix.mulVec, dotProduct, mul_comm] using hbk
    have hD_herm : (Matrix.diagonal fun k => (hTA.eigenvalues hn k : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp)
    constructor
    · conv_lhs => rw [hA_eq]
      rw [vonNeumannEntropy_conj_isometry hV hD_herm, vonNeumannEntropy_diagonal]
    · have htr : A.trace = (Matrix.diagonal fun k => (hTA.eigenvalues hn k : ℂ)).trace := by
        conv_lhs => rw [hA_eq]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
      rw [htr, Matrix.trace_diagonal, Complex.re_sum]
      simp
  obtain ⟨hSρ, htrρ⟩ := hdiag_eq ρ hρ.posSemidef.isHermitian
  obtain ⟨hSσ, htrσ⟩ := hdiag_eq σ hσ.posSemidef.isHermitian
  rw [hρ.trace_eq_one, Complex.one_re] at htrρ
  rw [hσ.trace_eq_one, Complex.one_re] at htrσ
  refine ⟨p, q, hnonneg_p, htrρ, hnonneg_q, htrσ, hSρ, hSσ, ?_⟩
  rcases eq_or_lt_of_le (traceDistance_nonneg ρ σ) with hT0 | hTpos
  · have hEq : ρ = σ := (traceDistance_eq_zero_iff ρ σ).mp hT0.symm
    subst hEq
    simp [p, q, Tρ, Tσ]
  · obtain ⟨δp, δm, hδp, hδm, hsplit⟩ := exists_jordan_density_split hρ hσ hTpos
    set T := traceDistance ρ σ
    let M : Matrix ι ι ℂ := ρ + T • δm
    have hM_eq : M = σ + T • δp := by
      ext i j
      have hij := congrFun (congrFun hsplit i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul] at hij
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      linear_combination hij
    have hM_psd : M.PosSemidef := hρ.posSemidef.add (hδm.posSemidef.smul hTpos.le)
    let TM : E →ₗ[ℂ] E := Matrix.toEuclideanLin M
    have hTM : TM.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM_psd.isHermitian
    have hρ_le_M : ∀ x : E, (inner ℂ (Tρ x) x).re ≤ (inner ℂ (TM x) x).re := fun x => by
      have hdiff : TM x - Tρ x = Matrix.toEuclideanLin (T • δm) x := by
        simp [TM, Tρ, M, map_add]
      have h0 : 0 ≤ (inner ℂ (Matrix.toEuclideanLin (T • δm) x) x).re := by
        have h2 : (inner ℂ (Matrix.toEuclideanLin (T • δm) x) x).re =
            (inner ℂ x (Matrix.toEuclideanLin (T • δm) x)).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        rw [h2, hinner_eq]
        exact (Complex.nonneg_iff.mp
          ((hδm.posSemidef.smul hTpos.le).dotProduct_mulVec_nonneg x.ofLp)).1
      rw [← hdiff, inner_sub_left, Complex.sub_re] at h0
      linarith
    have hσ_le_M : ∀ x : E, (inner ℂ (Tσ x) x).re ≤ (inner ℂ (TM x) x).re := fun x => by
      have hdiff : TM x - Tσ x = Matrix.toEuclideanLin (T • δp) x := by
        simp [TM, Tσ, hM_eq, map_add]
      have h0 : 0 ≤ (inner ℂ (Matrix.toEuclideanLin (T • δp) x) x).re := by
        have h2 : (inner ℂ (Matrix.toEuclideanLin (T • δp) x) x).re =
            (inner ℂ x (Matrix.toEuclideanLin (T • δp) x)).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        rw [h2, hinner_eq]
        exact (Complex.nonneg_iff.mp
          ((hδp.posSemidef.smul hTpos.le).dotProduct_mulVec_nonneg x.ofLp)).1
      rw [← hdiff, inner_sub_left, Complex.sub_re] at h0
      linarith
    have hmax_le (k : Fin n) : max (p k) (q k) ≤ hTM.eigenvalues hn k :=
      max_le (hTρ.eigenvalue_mono hTM hn hρ_le_M k) (hTσ.eigenvalue_mono hTM hn hσ_le_M k)
    have htrM : ∑ k, hTM.eigenvalues hn k = 1 + T := by
      obtain ⟨_, htrM'⟩ := hdiag_eq M hM_psd.isHermitian
      rw [htrM']
      have htrM_val : M.trace = (1 : ℂ) + (T : ℂ) := by
        rw [show M = ρ + (T : ℂ) • δm from rfl, Matrix.trace_add, Matrix.trace_smul,
          hρ.trace_eq_one, hδm.trace_eq_one, smul_eq_mul, mul_one]
      rw [htrM_val, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    have hsum_max : ∑ k, max (p k) (q k) ≤ 1 + T :=
      (Finset.sum_le_sum fun k _ => hmax_le k).trans_eq htrM
    have hmax_id : ∑ k, max (p k) (q k) = 1 + (1 / 2 : ℝ) * ∑ k, |p k - q k| := by
      have hpt (k : Fin n) : max (p k) (q k) = (p k + q k) / 2 + |p k - q k| / 2 := by
        rcases le_total (p k) (q k) with h | h
        · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      have htrρ' : ∑ k, p k = 1 := htrρ
      have htrσ' : ∑ k, q k = 1 := htrσ
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, htrρ', htrσ']
      ring
    linarith

end JordanSplit

/-! ### Lemmas 1 and 2: Fannes–Audenaert and Alicki–Fannes–Winter inequalities -/

section ContinuityBounds

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma negMulLog_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha_pos (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb_pos (by linarith)
  simp only [Real.negMulLog]
  nlinarith

private theorem classical_fannes {n : ℕ} (p q : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) :
    let t := (1 / 2 : ℝ) * ∑ k, |p k - q k|
    (∑ k, Real.negMulLog (p k)) / Real.log 2 - (∑ k, Real.negMulLog (q k)) / Real.log 2 ≤
      t * Real.logb 2 n + binaryEntropy t := by
  intro t
  have ht_nonneg : 0 ≤ t := mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_nonneg (r : Fin n → ℝ) (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∑ k, r k = 1) :
      0 ≤ (∑ k, Real.negMulLog (r k)) / Real.log 2 := by
    refine div_nonneg (Finset.sum_nonneg fun k _ => Real.negMulLog_nonneg (hr0 k) ?_) hlog2.le
    exact (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_univ k)).trans_eq hr1
  have hH_le_log (r : Fin n → ℝ) (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∑ k, r k = 1) :
      (∑ k, Real.negMulLog (r k)) / Real.log 2 ≤ Real.logb 2 n := by
    have hD : IsDensityMatrix (Matrix.diagonal fun k : Fin n => (r k : ℂ)) := by
      refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun k =>
        Complex.nonneg_iff.mpr ⟨hr0 k, rfl⟩, ?_⟩
      rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hr1, Complex.ofReal_one]
    have hle := vonNeumannEntropy_le_logb_card hD
    simpa [vonNeumannEntropy_diagonal, Fintype.card_fin] using hle
  have ht_le_one : t ≤ 1 := by
    have h1 : ∑ k, |p k - q k| ≤ ∑ k, (p k + q k) :=
      Finset.sum_le_sum fun k _ => by
        calc
          |p k - q k| ≤ |p k| + |q k| := abs_sub _ _
          _ = p k + q k := by rw [abs_of_nonneg (hp0 k), abs_of_nonneg (hq0 k)]
    rw [Finset.sum_add_distrib, hp1, hq1] at h1
    change (1 / 2 : ℝ) * ∑ k, |p k - q k| ≤ 1
    linarith
  rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
  · have hpq : p = q := by
      funext k
      have hsum0 : ∑ j : Fin n, |p j - q j| = 0 := by
        have ht0' : (1 / 2 : ℝ) * ∑ j : Fin n, |p j - q j| = 0 := ht0.symm
        linarith
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (p j - q j))).mp
        hsum0 k (Finset.mem_univ k)
      exact sub_eq_zero.mp (abs_eq_zero.mp hk)
    subst hpq
    simp [t]
  rcases eq_or_lt_of_le ht_le_one with ht1 | ht_lt1
  · rw [ht1, one_mul, binaryEntropy_one, add_zero]
    linarith [hH_le_log p hp0 hp1, hH_nonneg q hq0 hq1]
  have hmin_sum : ∑ k, min (p k) (q k) = 1 - t := by
    have hpt (k : Fin n) : 2 * min (p k) (q k) = p k + q k - |p k - q k| := by
      rcases le_total (p k) (q k) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hsum : 2 * ∑ k, min (p k) (q k) = (∑ k, p k) + (∑ k, q k) - ∑ k, |p k - q k| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun k _ => hpt k
    have htdef : 2 * t = ∑ k, |p k - q k| := by dsimp only [t]; ring
    linarith
  have hu_sum : ∑ k, max (p k - q k) 0 = t := by
    have hpt (k : Fin n) : 2 * max (p k - q k) 0 = (p k - q k) + |p k - q k| := by
      rcases le_total 0 (p k - q k) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have hsum : 2 * ∑ k, max (p k - q k) 0 = (∑ k, p k - ∑ k, q k) + ∑ k, |p k - q k| := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun k _ => hpt k
    have htdef : 2 * t = ∑ k, |p k - q k| := by dsimp only [t]; ring
    linarith
  have hv_sum : ∑ k, max (q k - p k) 0 = t := by
    have hpt (k : Fin n) : 2 * max (q k - p k) 0 = (q k - p k) + |p k - q k| := by
      rcases le_total 0 (q k - p k) with h | h
      · rw [max_eq_left h, abs_of_nonpos (by linarith : p k - q k ≤ 0)]; ring
      · rw [max_eq_right h, abs_of_nonneg (by linarith : 0 ≤ p k - q k)]; ring
    have hsum : 2 * ∑ k, max (q k - p k) 0 = (∑ k, q k - ∑ k, p k) + ∑ k, |p k - q k| := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun k _ => hpt k
    have htdef : 2 * t = ∑ k, |p k - q k| := by dsimp only [t]; ring
    linarith
  let r : Fin n → ℝ := fun k => min (p k) (q k) / (1 - t)
  let u : Fin n → ℝ := fun k => max (p k - q k) 0 / t
  let v : Fin n → ℝ := fun k => max (q k - p k) 0 / t
  have h1mt : 0 < 1 - t := by linarith
  have hr0 (k : Fin n) : 0 ≤ r k := div_nonneg (le_min (hp0 k) (hq0 k)) h1mt.le
  have hr1 : ∑ k, r k = 1 := by rw [← Finset.sum_div, hmin_sum, div_self h1mt.ne']
  have hu0 (k : Fin n) : 0 ≤ u k := div_nonneg (le_max_right _ _) ht_pos.le
  have hu1 : ∑ k, u k = 1 := by rw [← Finset.sum_div, hu_sum, div_self ht_pos.ne']
  have hv0 (k : Fin n) : 0 ≤ v k := div_nonneg (le_max_right _ _) ht_pos.le
  have hv1 : ∑ k, v k = 1 := by rw [← Finset.sum_div, hv_sum, div_self ht_pos.ne']
  have hp_eq (k : Fin n) : p k = (1 - t) * r k + t * u k := by
    dsimp only [r, u]
    rw [mul_div_cancel₀ _ h1mt.ne', mul_div_cancel₀ _ ht_pos.ne']
    rcases le_total (p k) (q k) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  have hq_eq (k : Fin n) : q k = (1 - t) * r k + t * v k := by
    dsimp only [r, v]
    rw [mul_div_cancel₀ _ h1mt.ne', mul_div_cancel₀ _ ht_pos.ne']
    rcases le_total (p k) (q k) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  have hq_low :
      (1 - t) * ∑ k, Real.negMulLog (r k) + t * ∑ k, Real.negMulLog (v k) ≤
        ∑ k, Real.negMulLog (q k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hq_eq k]
    exact Real.concaveOn_negMulLog.2 (hr0 k) (hv0 k) h1mt.le ht_pos.le (by ring)
  have hp_high :
      ∑ k, Real.negMulLog (p k) ≤
        (1 - t) * ∑ k, Real.negMulLog (r k) + t * ∑ k, Real.negMulLog (u k) +
          Real.binEntropy t := by
    have hpt (k : Fin n) :
        Real.negMulLog (p k) ≤
          Real.negMulLog ((1 - t) * r k) + Real.negMulLog (t * u k) := by
      rw [hp_eq k]
      exact negMulLog_add_le_aux (mul_nonneg h1mt.le (hr0 k)) (mul_nonneg ht_pos.le (hu0 k))
    have h1 : ∑ k : Fin n, Real.negMulLog (p k) ≤
        ∑ k : Fin n, (Real.negMulLog ((1 - t) * r k) + Real.negMulLog (t * u k)) :=
      Finset.sum_le_sum fun k _ => hpt k
    rw [Finset.sum_add_distrib] at h1
    have hA : ∑ k, Real.negMulLog ((1 - t) * r k) =
        Real.negMulLog (1 - t) + (1 - t) * ∑ k, Real.negMulLog (r k) := by
      simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hr1, one_mul]
    have hB : ∑ k, Real.negMulLog (t * u k) =
        Real.negMulLog t + t * ∑ k, Real.negMulLog (u k) := by
      simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hu1, one_mul]
    rw [hA, hB] at h1
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    linarith
  have hsub := div_le_div_of_nonneg_right (by linarith :
    ∑ k, Real.negMulLog (p k) - ∑ k, Real.negMulLog (q k) ≤
      t * (∑ k, Real.negMulLog (u k) - ∑ k, Real.negMulLog (v k)) + Real.binEntropy t) hlog2.le
  have hHu := hH_le_log u hu0 hu1
  have hHv := hH_nonneg v hv0 hv1
  have hdiff :
      (∑ k, Real.negMulLog (p k)) / Real.log 2 - (∑ k, Real.negMulLog (q k)) / Real.log 2 ≤
        t * ((∑ k, Real.negMulLog (u k)) / Real.log 2 -
          (∑ k, Real.negMulLog (v k)) / Real.log 2) + binaryEntropy t := by
    rw [binaryEntropy_eq_div]
    have := hsub
    rw [sub_div, add_div, mul_sub, sub_div, mul_div_assoc, mul_div_assoc] at this
    linarith
  nlinarith

/-- **Lemma 1 (Fannes–Audenaert inequality)** (`main.tex:401-409`).
For any two density matrices `ρ` and `σ` on a finite-dimensional system `A` with
`½ ‖ρ - σ‖₁ ≤ ε ≤ 1`,
`|S(ρ) - S(σ)| ≤ ε log₂ |A| + H₂(ε)`. -/
theorem lemma_fannes {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) (hε1 : ε ≤ 1) :
    |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| ≤
      ε * Real.logb 2 (Fintype.card ι) + binaryEntropy ε := by
  have : Nonempty ι := isDensityMatrix_nonempty hρ
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hSρ, hSσ, ht_le⟩ :=
    half_sum_abs_eigenvalues_le_traceDistance hρ hσ
  set t := (1 / 2 : ℝ) * ∑ k, |p k - q k|
  have ht0 : 0 ≤ t := mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have ht_eps : t ≤ ε := ht_le.trans hε
  have hε0 : 0 ≤ ε := ht0.trans ht_eps
  have hbound_t : |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| ≤
      t * Real.logb 2 (Fintype.card ι) + binaryEntropy t := by
    rw [abs_le, hSρ, hSσ]
    constructor
    · have h := classical_fannes q p hq0 hq1 hp0 hp1
      have hsymm : (1 / 2 : ℝ) * ∑ k, |q k - p k| = t := by
        congr 1; exact sum_congr rfl fun k _ => abs_sub_comm (q k) (p k)
      dsimp only at h
      rw [hsymm] at h
      linarith
    · have h := classical_fannes p q hp0 hp1 hq0 hq1
      dsimp only at h
      change (∑ k, Real.negMulLog (p k)) / Real.log 2 -
          (∑ k, Real.negMulLog (q k)) / Real.log 2 ≤
        t * Real.logb 2 (Fintype.card ι) + binaryEntropy t
      exact h
  have hbound_log : |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| ≤
      Real.logb 2 (Fintype.card ι) := by
    rw [abs_le]
    have h1 := vonNeumannEntropy_nonneg hρ
    have h2 := vonNeumannEntropy_le_logb_card hρ
    have h3 := vonNeumannEntropy_nonneg hσ
    have h4 := vonNeumannEntropy_le_logb_card hσ
    constructor <;> linarith
  let d : ℝ := Fintype.card ι
  let f : ℝ → ℝ := fun x => x * Real.logb 2 d + binaryEntropy x
  have hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f := by
    have hlin : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => x * Real.logb 2 d) := by
      refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ => ?_⟩
      simp only [smul_eq_mul]; linarith
    exact hlin.add concaveOn_binaryEntropy
  rcases le_or_gt ε (d / (d + 1)) with hsmall | hlarge
  · have hderiv_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) (d / (d + 1)), 0 ≤ deriv f x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hdpos : 0 < d := Nat.cast_pos.mpr hcard
      have hx1 : x < 1 := hx.2.trans (by rw [div_lt_one (by linarith)]; linarith)
      have h1mx : 0 < 1 - x := by linarith
      have hd_bin : HasDerivAt binaryEntropy (Real.logb 2 ((1 - x) / x)) x := by
        have h1 : HasDerivAt Real.negMulLog (-Real.log x - 1) x :=
          Real.hasDerivAt_negMulLog hx0.ne'
        have h2 : HasDerivAt (fun t : ℝ => Real.negMulLog (1 - t)) (Real.log (1 - x) + 1) x := by
          have hc : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
          refine (HasDerivAt.comp x (Real.hasDerivAt_negMulLog h1mx.ne') hc).congr_deriv ?_
          ring
        have hsum : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x := by
          have heq : Real.binEntropy = fun t => Real.negMulLog t + Real.negMulLog (1 - t) :=
            Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub'
          rw [heq]
          exact (h1.add h2).congr_deriv (by ring)
        have hfun : (fun t => Real.binEntropy t / Real.log 2) = binaryEntropy :=
          funext fun t => (binaryEntropy_eq_div t).symm
        have hdiv := (hsum.div_const (Real.log 2)).congr_deriv (show
            (Real.log (1 - x) - Real.log x) / Real.log 2 = Real.logb 2 ((1 - x) / x) by
          rw [Real.logb, Real.log_div h1mx.ne' hx0.ne'])
        rwa [hfun] at hdiv
      have hd_f : HasDerivAt f (Real.logb 2 d + Real.logb 2 ((1 - x) / x)) x :=
        ((hasDerivAt_id x).mul_const (Real.logb 2 d)).add hd_bin |>.congr_deriv (by ring)
      rw [hd_f.deriv, ← Real.logb_mul hdpos.ne' (div_pos h1mx hx0).ne']
      refine Real.logb_nonneg (by norm_num) ?_
      have hx_lt : x * (d + 1) < d := (lt_div_iff₀ (by linarith : 0 < d + 1)).mp hx.2
      rw [mul_div_assoc', one_le_div hx0]
      linarith
    have hf_cont : ContinuousOn f (Set.Icc 0 (d / (d + 1))) :=
      ((continuous_id.mul continuous_const).add continuous_binaryEntropy).continuousOn
    have hf_mono : MonotoneOn f (Set.Icc 0 (d / (d + 1))) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf_cont
        (fun x hx => by
          rw [interior_Icc] at hx
          have hx0 : 0 < x := hx.1
          have hdpos : 0 < d := Nat.cast_pos.mpr hcard
          have hx1 : x < 1 := hx.2.trans (by rw [div_lt_one (by linarith)]; linarith)
          have h1mx : 0 < 1 - x := by linarith
          have hd1 : DifferentiableAt ℝ Real.negMulLog x :=
            (Real.hasDerivAt_negMulLog hx0.ne').differentiableAt
          have hd2 : DifferentiableAt ℝ (fun t => Real.negMulLog (1 - t)) x :=
            (Real.hasDerivAt_negMulLog h1mx.ne').differentiableAt.comp x
              ((differentiableAt_const 1).sub differentiableAt_id)
          have hdb : DifferentiableAt ℝ binaryEntropy x := by
            have heq : binaryEntropy = fun t =>
                (Real.negMulLog t + Real.negMulLog (1 - t)) / Real.log 2 := by
              funext t
              rw [binaryEntropy_eq_div, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
            rw [heq]
            exact (hd1.add hd2).div_const _
          exact ((differentiableAt_id.mul_const _).add hdb).differentiableWithinAt)
        (fun x hx => hderiv_nonneg x (by rwa [interior_Icc] at hx))
    exact hbound_t.trans (hf_mono ⟨ht0, ht_eps.trans hsmall⟩ ⟨hε0, hsmall⟩ ht_eps)
  · have hdpos : 0 < d := Nat.cast_pos.mpr hcard
    have hfrac_mem : d / (d + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    have hf_frac : Real.logb 2 d ≤ f (d / (d + 1)) := by
      have h1sub : 1 - d / (d + 1) = 1 / (d + 1) := by
        field_simp [show d + 1 ≠ 0 by linarith]; ring
      have hd1 : 0 < d + 1 := by linarith
      have hval : f (d / (d + 1)) = Real.logb 2 (d + 1) := by
        simp only [f, binaryEntropy_eq, h1sub]
        rw [Real.logb_div hdpos.ne' hd1.ne', Real.logb_div one_ne_zero hd1.ne', Real.logb_one]
        field_simp [hd1.ne']
        ring
      rw [hval]
      exact Real.logb_le_logb_of_le (by norm_num) hdpos (by linarith)
    have hf_one : f 1 = Real.logb 2 d := by simp [f]
    have hdenom : 0 < 1 - d / (d + 1) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    let a := (1 - ε) / (1 - d / (d + 1))
    let b := (ε - d / (d + 1)) / (1 - d / (d + 1))
    have ha : 0 ≤ a := div_nonneg (by linarith) hdenom.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hdenom.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hdenom.ne']; ring
    have hcomb : a * (d / (d + 1)) + b * 1 = ε := by
      dsimp only [a, b]; field_simp [hdenom.ne']; ring
    have hconc := hf_conc.2 hfrac_mem ⟨zero_le_one, le_rfl⟩ ha hb hab
    simp only [smul_eq_mul, hcomb, hf_one] at hconc
    have hle : Real.logb 2 d ≤ f ε := by
      calc
        Real.logb 2 d = a * Real.logb 2 d + b * Real.logb 2 d := by rw [← add_mul, hab, one_mul]
        _ ≤ a * f (d / (d + 1)) + b * Real.logb 2 d := by nlinarith
        _ ≤ f ε := hconc
    exact hbound_log.trans hle

/-- **Lemma 2 (Alicki–Fannes–Winter inequality)** (`main.tex:411-423`).
For any two density matrices `ρ` and `σ` on a composite system `AB` with `½ ‖ρ - σ‖₁ ≤ ε`,
`|S(A | B)_ρ - S(A | B)_σ| ≤ 2 ε log₂ |A| + g(ε)`.
(Generalizes the paper's `ε ≤ 1` bound to all `ε ≥ ½ ‖ρ - σ‖₁`.) -/
theorem lemma_alicki_fannes {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) :
    |condEntropy ρ - condEntropy σ| ≤
      2 * ε * Real.logb 2 (Fintype.card ι) + afwFunc ε := by
  have hne : Nonempty (ι × κ) := isDensityMatrix_nonempty hρ
  have : Nonempty ι := ⟨hne.some.1⟩
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hlog_nonneg : 0 ≤ Real.logb 2 (Fintype.card ι) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hcard)
  have honeside : ∀ (τ₁ τ₂ : Matrix (ι × κ) (ι × κ) ℂ),
      IsDensityMatrix τ₁ → IsDensityMatrix τ₂ →
      condEntropy τ₂ - condEntropy τ₁ ≤
        2 * traceDistance τ₁ τ₂ * Real.logb 2 (Fintype.card ι) +
          afwFunc (traceDistance τ₁ τ₂) := by
    intro τ₁ τ₂ hτ₁ hτ₂
    set T := traceDistance τ₁ τ₂
    rcases eq_or_lt_of_le (traceDistance_nonneg τ₁ τ₂) with hT0 | hTpos
    · have heq : τ₁ = τ₂ := (traceDistance_eq_zero_iff τ₁ τ₂).mp hT0.symm
      subst heq; simp [T]
    · obtain ⟨δp, δm, hδp, hδm, hsplit⟩ := exists_jordan_density_split hτ₁ hτ₂ hTpos
      have h1T : 0 < 1 + T := by linarith
      let w : Bool → ℝ := fun b => bif b then T / (1 + T) else 1 / (1 + T)
      have hw0 (b : Bool) : 0 ≤ w b := by
        cases b
        · exact div_nonneg zero_le_one h1T.le
        · exact div_nonneg hTpos.le h1T.le
      have hw1 : ∑ b : Bool, w b = 1 := by
        simp only [Fintype.sum_bool, w, Bool.cond_true, Bool.cond_false]
        field_simp [h1T.ne']
        ring
      have hH_w : (∑ b : Bool, Real.negMulLog (w b)) / Real.log 2 =
          binaryEntropy (T / (1 + T)) := by
        rw [binaryEntropy_eq_div, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Fintype.sum_bool, w, Bool.cond_true, Bool.cond_false]
        have h1sub : 1 - T / (1 + T) = 1 / (1 + T) := by field_simp [h1T.ne']; ring
        rw [h1sub]
      let f₁ : Bool → Matrix (ι × κ) (ι × κ) ℂ := fun b => bif b then δm else τ₁
      let f₂ : Bool → Matrix (ι × κ) (ι × κ) ℂ := fun b => bif b then δp else τ₂
      have hf₁ (b : Bool) : IsDensityMatrix (f₁ b) := by cases b <;> assumption
      have hf₂ (b : Bool) : IsDensityMatrix (f₂ b) := by cases b <;> assumption
      have hω_eq : ∑ b : Bool, w b • f₁ b = ∑ b : Bool, w b • f₂ b := by
        simp only [Fintype.sum_bool, w, f₁, f₂, Bool.cond_true, Bool.cond_false]
        have hsub : (1 / (1 + T)) • (τ₁ - τ₂) = (T / (1 + T)) • (δp - δm) := by
          rw [hsplit, smul_smul]; congr 1; ring
        rw [smul_sub, smul_sub] at hsub
        calc
          (T / (1 + T)) • δm + (1 / (1 + T)) • τ₁
              = (T / (1 + T)) • δm +
                ((1 / (1 + T)) • τ₂ + ((1 / (1 + T)) • τ₁ - (1 / (1 + T)) • τ₂)) := by abel
          _ = (T / (1 + T)) • δm +
                ((1 / (1 + T)) • τ₂ + ((T / (1 + T)) • δp - (T / (1 + T)) • δm)) := by rw [hsub]
          _ = (T / (1 + T)) • δp + (1 / (1 + T)) • τ₂ := by abel
      have hlow := condEntropy_concave_sum hw0 hw1 hf₂
      have hhigh := condEntropy_sum_smul_le hw0 hw1 hf₁
      rw [← hω_eq] at hlow
      have hcomb := hlow.trans hhigh
      rw [hH_w] at hcomb
      simp only [Fintype.sum_bool, w, f₁, f₂, Bool.cond_true, Bool.cond_false] at hcomb
      have hmul := mul_le_mul_of_nonneg_left hcomb h1T.le
      have hcancel1 : (1 + T) * (T / (1 + T) * condEntropy δp +
          1 / (1 + T) * condEntropy τ₂) = T * condEntropy δp + condEntropy τ₂ := by
        field_simp [h1T.ne']
      have hcancel2 : (1 + T) * (T / (1 + T) * condEntropy δm +
          1 / (1 + T) * condEntropy τ₁ + binaryEntropy (T / (1 + T))) =
          T * condEntropy δm + condEntropy τ₁ + (1 + T) * binaryEntropy (T / (1 + T)) := by
        field_simp [h1T.ne']
      rw [hcancel1, hcancel2, ← afwFunc_eq_binaryEntropy hTpos.le] at hmul
      have hδm_hi := condEntropy_le_logb_card hδm
      have hδp_lo := neg_logb_card_le_condEntropy hδp
      nlinarith
  have hT_nonneg : 0 ≤ traceDistance ρ σ := traceDistance_nonneg ρ σ
  have hmono_g : afwFunc (traceDistance ρ σ) ≤ afwFunc ε := afwFunc_mono hT_nonneg hε
  rw [abs_le]
  constructor
  · have h := honeside ρ σ hρ hσ
    nlinarith
  · have h := honeside σ ρ hσ hρ
    rw [traceDistance_comm] at h
    nlinarith

theorem abs_coherentInfo_sub_eq_abs_condEntropy_sub (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) :
    |coherentInfo ρ - coherentInfo σ| = |condEntropy ρ - condEntropy σ| := by
  rw [coherentInfo_eq_neg_condEntropy, coherentInfo_eq_neg_condEntropy]
  have : -condEntropy ρ - -condEntropy σ = -(condEntropy ρ - condEntropy σ) := by ring
  rw [this, abs_neg]

end ContinuityBounds

end Papers.arxiv_2202_02184
