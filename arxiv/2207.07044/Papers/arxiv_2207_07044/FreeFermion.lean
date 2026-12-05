module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07044.Defs
public import Papers.arxiv_2207_07044.MajoranaAndPfaffian

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Bravyi's Quadratic Free-Fermion Characterization (Appendix A Core)

Proves the complete two-way characterization of $n$-qubit free fermion states unconditionally under
standard Lean axioms:

1. **Real skew-symmetric $2m \times 2m$ block-diagonalization (`exists_orth_skewBlockDiag2`)**:
   every real skew-symmetric matrix $M$ ($M^T = -M$) is orthogonally congruent to a direct sum of
   $2 \times 2$ skew-symmetric blocks.
2. **Majorana covariance matrix & Bravyi quadratic operator $\Lambda$**:
   exact squared-norm identity $\|\Lambda(|\phi\rangle \otimes |\phi\rangle)\|^2 = 2n - \|M\|_F^2$
   (`sum_norm_sq_bravyiQuadraticApply`).
3. **Bravyi's quadratic characterization**
   (`isFreeFermionState_iff_definiteParity_and_bravyiQuadratic`):
   a unit vector $|\phi\rangle$ obeys fermionic Wick's theorem (`IsFreeFermionState`) if and only
   if it has definite fermion parity and $\Lambda(|\phi\rangle \otimes |\phi\rangle) = 0$.
-/

public section

namespace Papers.arxiv_2207_07044

open scoped BigOperators Matrix

/-! ### 1. Real Skew-Symmetric Block Diagonalization -/

section SkewBlockDiag

private theorem sum_shift_two {m : ℕ} {f : Fin (2 * (m + 1)) → ℝ}
    (hf : ∀ c : Fin (2 * (m + 1)), ¬ 2 ≤ c.val → f c = 0) :
    ∑ c : Fin (2 * (m + 1)), f c = ∑ d : Fin (2 * m), f ⟨d.val + 2, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (2 * (m + 1)) ↦ 2 ≤ c.val)]
  rw [Finset.sum_eq_zero (fun c hc ↦ hf c (Finset.mem_filter.mp hc).2), add_zero]
  refine Finset.sum_bij (fun c hc ↦ ⟨c.val - 2, by have := (Finset.mem_filter.mp hc).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
      have h1 := (Finset.mem_filter.mp hc₁).2; have h2 := (Finset.mem_filter.mp hc₂).2
      have := congrArg Fin.val hEq; ext; simp at this; omega)
    (fun d _ ↦ ⟨⟨d.val + 2, by omega⟩, by simp, by ext; simp⟩)
    (fun c hc ↦ by
      have h2 := (Finset.mem_filter.mp hc).2
      congr 1; ext; simp; omega)

/-- Real skew-symmetric $2m \times 2m$ block-diagonalization: every real matrix $M$ with $M^T = -M$
is orthogonally congruent to `skewBlockDiag2` for some $\mu : \mathrm{Fin}\, m \to \mathbb{R}$. -/
private theorem exists_orth_skewBlockDiag2 {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hskew : Mᵀ = -M) :
    ∃ (O : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (μ : Fin m → ℝ),
      O * Oᵀ = 1 ∧
      (O.map Complex.ofReal) * (M.map Complex.ofReal) * (O.map Complex.ofReal)ᵀ =
        skewBlockDiag2 (fun r ↦ (μ r : ℂ)) := by
  induction m with
  | zero =>
    refine ⟨1, Fin.elim0, by simp, ?_⟩
    ext a b; exact Fin.elim0 a
  | succ m ih =>
    by_cases hM0 : M = 0
    · refine ⟨1, fun _ ↦ 0, by simp, ?_⟩
      ext a b
      simp [hM0, skewBlockDiag2_apply]
    · let S : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ := Mᵀ * M
      have hS : S.IsHermitian := by
        unfold Matrix.IsHermitian
        simp [S, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hS_pos : ∃ i : Fin (2 * (m + 1)), 0 < hS.eigenvalues i := by
        by_contra hall
        push Not at hall
        apply hM0
        ext a b
        let eb : EuclideanSpace ℝ (Fin (2 * (m + 1))) := EuclideanSpace.single b 1
        have hnonpos : inner ℝ eb (S.toEuclideanLin eb) ≤ 0 := by
          let bS := hS.eigenvectorBasis
          have hexp : eb = ∑ i, inner ℝ (bS i) eb • bS i := (bS.sum_repr' eb).symm
          have hSev : ∀ i, S.toEuclideanLin (bS i) = hS.eigenvalues i • bS i := fun i ↦ by
            ext x; simpa [bS] using congrFun (hS.mulVec_eigenvectorBasis i) x
          have hlin : S.toEuclideanLin eb =
              ∑ i, (hS.eigenvalues i * inner ℝ (bS i) eb) • bS i := by
            conv_lhs => rw [hexp]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, hSev i, smul_smul, mul_comm (inner ℝ (bS i) eb)]
          rw [hlin, inner_sum]
          refine Finset.sum_nonpos fun i _ ↦ ?_
          rw [real_inner_smul_right]
          have hsq : 0 ≤ inner ℝ (bS i) eb * inner ℝ eb (bS i) := by
            rw [real_inner_comm eb (bS i)]; exact mul_self_nonneg _
          nlinarith [hall i, hsq]
        have hnorm_sq : inner ℝ eb (S.toEuclideanLin eb) = ‖M.toEuclideanLin eb‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, S]
          change ((Mᵀ * M) *ᵥ eb.ofLp) ⬝ᵥ eb.ofLp = (M *ᵥ eb.ofLp) ⬝ᵥ (M *ᵥ eb.ofLp)
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        have hMeb0 : M.toEuclideanLin eb = 0 := by
          have hsq0 : ‖M.toEuclideanLin eb‖ ^ 2 = 0 :=
            le_antisymm (hnorm_sq ▸ hnonpos) (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hentry := congrFun (congrArg WithLp.ofLp hMeb0) a
        simpa [eb, Matrix.mulVec_single] using hentry
      obtain ⟨i₀, hi₀⟩ := hS_pos
      let u₀ : EuclideanSpace ℝ (Fin (2 * (m + 1))) := hS.eigenvectorBasis i₀
      have hu₀_norm : ‖u₀‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i₀
      have hSu₀ : S.toEuclideanLin u₀ = hS.eigenvalues i₀ • u₀ := by
        ext x; simpa [u₀] using congrFun (hS.mulVec_eigenvectorBasis i₀) x
      let lam : ℝ := Real.sqrt (hS.eigenvalues i₀)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hi₀
      have hlam_sq : lam ^ 2 = hS.eigenvalues i₀ := Real.sq_sqrt hi₀.le
      let u₁ : EuclideanSpace ℝ (Fin (2 * (m + 1))) := lam⁻¹ • M.toEuclideanLin u₀
      have hMu₀ : M.toEuclideanLin u₀ = lam • u₁ := by
        dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
      have hMu₁ : M.toEuclideanLin u₁ = (-lam) • u₀ := by
        dsimp [u₁]
        rw [map_smul]
        have hM2 : M.toEuclideanLin (M.toEuclideanLin u₀) = -(hS.eigenvalues i₀ • u₀) := by
          have hMM : M * M = -S := by
            dsimp [S]; rw [hskew, Matrix.neg_mul, neg_neg]
          have h1 : M.toEuclideanLin (M.toEuclideanLin u₀) = (M * M).toEuclideanLin u₀ := by
            ext x; simp [Matrix.mulVec_mulVec]
          rw [h1, hMM]
          ext x
          have hS' := congrFun (congrArg WithLp.ofLp hSu₀) x
          simpa using congrArg Neg.neg hS'
        rw [hM2, smul_neg, smul_smul, ← hlam_sq, sq]
        have h1 : lam⁻¹ * (lam * lam) = lam := by field_simp [hlam_pos.ne']
        rw [h1, neg_smul]
      have hu₁_norm : ‖u₁‖ = 1 := by
        have hsq : ‖u₁‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          dsimp [u₁]
          rw [real_inner_smul_left, real_inner_smul_right]
          have hinner : inner ℝ (M.toEuclideanLin u₀) (M.toEuclideanLin u₀) =
              hS.eigenvalues i₀ := by
            have h1 : inner ℝ (M.toEuclideanLin u₀) (M.toEuclideanLin u₀) =
                inner ℝ u₀ (S.toEuclideanLin u₀) := by
              simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, S]
              change (M *ᵥ u₀.ofLp) ⬝ᵥ (M *ᵥ u₀.ofLp) = ((Mᵀ * M) *ᵥ u₀.ofLp) ⬝ᵥ u₀.ofLp
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
            rw [h1, hSu₀, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
              mul_one]
          rw [hinner, ← hlam_sq]
          field_simp [hlam_pos.ne']
        nlinarith [norm_nonneg u₁]
      have hu01_orth : inner ℝ u₀ u₁ = 0 := by
        dsimp [u₁]
        rw [real_inner_smul_right]
        have hskew_inner : inner ℝ u₀ (M.toEuclideanLin u₀) = 0 := by
          have h1 : inner ℝ u₀ (M.toEuclideanLin u₀) = -inner ℝ u₀ (M.toEuclideanLin u₀) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            change (M *ᵥ u₀.ofLp) ⬝ᵥ u₀.ofLp = -((M *ᵥ u₀.ofLp) ⬝ᵥ u₀.ofLp)
            conv_lhs =>
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew,
                Matrix.neg_mulVec, neg_dotProduct]
          linarith
        rw [hskew_inner, mul_zero]
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := Submodule.span ℝ {u₀, u₁}
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := Uᗮ
      have horth01 : Orthonormal ℝ ![u₀, u₁] := by
        rw [orthonormal_iff_ite]
        intro a b; fin_cases a <;> fin_cases b
        · simp [hu₀_norm]
        · simp [hu01_orth]
        · simp [real_inner_comm, hu01_orth]
        · simp [hu₁_norm]
      have hU_dim : Module.finrank ℝ U = 2 := by
        have hrange : Set.range ![u₀, u₁] = {u₀, u₁} := by
          ext x
          simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
        have hfr := finrank_span_eq_card horth01.linearIndependent
        rw [hrange, Fintype.card_fin] at hfr
        exact hfr
      have hW_dim : Module.finrank ℝ W = 2 * m := by
        have hsum : Module.finrank ℝ U + Module.finrank ℝ W =
            Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (m + 1)))) :=
          Submodule.finrank_add_finrank_orthogonal U
        have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (m + 1)))) = 2 * (m + 1) := by
          simp
        rw [hU_dim, htot] at hsum
        omega
      let bW : OrthonormalBasis (Fin (2 * m)) ℝ W :=
        (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
      let v : Fin (2 * (m + 1)) → EuclideanSpace ℝ (Fin (2 * (m + 1))) := fun idx ↦
        if h0 : idx.val = 0 then u₀
        else if h1 : idx.val = 1 then u₁
        else (bW ⟨idx.val - 2, by omega⟩ : EuclideanSpace ℝ (Fin (2 * (m + 1))))
      have hv_orth : ∀ a b : Fin (2 * (m + 1)), inner ℝ (v a) (v b) = if a = b then 1 else 0 := by
        intro a b
        have hW_u0 : ∀ k : Fin (2 * m), inner ℝ u₀ (bW k : EuclideanSpace ℝ _) = 0 := fun k ↦
          (bW k).2 u₀ (Submodule.subset_span (by simp))
        have hW_u1 : ∀ k : Fin (2 * m), inner ℝ u₁ (bW k : EuclideanSpace ℝ _) = 0 := fun k ↦
          (bW k).2 u₁ (Submodule.subset_span (by simp))
        dsimp [v]
        by_cases ha0 : a.val = 0
        · by_cases hb0 : b.val = 0
          · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
            simp only [hb0, hab, ↓reduceDIte, ↓reduceIte, real_inner_self_eq_norm_sq, hu₀_norm,
              one_pow]
          · have hab : a ≠ b := fun h ↦ hb0 (h ▸ ha0)
            by_cases hb1 : b.val = 1
            · simp only [ha0, hb1, hab, one_ne_zero, ↓reduceDIte, ↓reduceIte, hu01_orth]
            · simp only [ha0, hb0, hb1, hab, ↓reduceDIte, ↓reduceIte, hW_u0]
        · by_cases ha1 : a.val = 1
          · by_cases hb0 : b.val = 0
            · have hab : a ≠ b := fun h ↦ ha0 (h ▸ hb0)
              simp only [ha1, hb0, hab, one_ne_zero, ↓reduceDIte, ↓reduceIte]
              rw [real_inner_comm, hu01_orth]
            · by_cases hb1 : b.val = 1
              · have hab : a = b := Fin.ext (ha1.trans hb1.symm)
                simp only [hb1, hab, one_ne_zero, ↓reduceDIte, ↓reduceIte,
                  real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
              · have hab : a ≠ b := fun h ↦ hb1 (h ▸ ha1)
                simp only [ha1, hb0, hb1, hab, one_ne_zero, ↓reduceDIte, ↓reduceIte, hW_u1]
          · by_cases hb0 : b.val = 0
            · have hab : a ≠ b := fun h ↦ ha0 (h ▸ hb0)
              simp only [ha0, ha1, hb0, hab, ↓reduceDIte, ↓reduceIte]
              rw [real_inner_comm, hW_u0]
            · by_cases hb1 : b.val = 1
              · have hab : a ≠ b := fun h ↦ ha1 (h ▸ hb1)
                simp only [ha0, ha1, hb1, hab, one_ne_zero, ↓reduceDIte, ↓reduceIte]
                rw [real_inner_comm, hW_u1]
              · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
                have hbi := bW.orthonormal
                rw [orthonormal_iff_ite] at hbi
                change inner ℝ (bW ⟨a.val - 2, by omega⟩) (bW ⟨b.val - 2, by omega⟩) = _
                rw [hbi]
                by_cases hab : a = b
                · subst hab; simp
                · have hne : (⟨a.val - 2, by omega⟩ : Fin (2 * m)) ≠ ⟨b.val - 2, by omega⟩ := by
                    intro h; apply hab; ext; have := congrArg Fin.val h; simp at this; omega
                  simp [hab, hne]
      let Q : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ := Matrix.of fun i j ↦ (v i).ofLp j
      have hQQ : Q * Qᵀ = 1 := by
        ext a b
        have h1 : (Q * Qᵀ) a b = inner ℝ (v a) (v b) := by
          simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [h1, hv_orth, Matrix.one_apply]
      let M₁ := Q * M * Qᵀ
      have hM₁_entry : ∀ a b : Fin (2 * (m + 1)),
          M₁ a b = inner ℝ (v a) (M.toEuclideanLin (v b)) := by
        intro a b
        have hto : ∀ k, (M.toEuclideanLin (v b)).ofLp k = (M *ᵥ (v b).ofLp) k := fun _ ↦ rfl
        simp only [M₁, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hto, Matrix.mulVec,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      have hM₁_skew : M₁ᵀ = -M₁ := by
        dsimp [M₁]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hskew,
          Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      let M' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
        Matrix.of fun a b ↦ M₁ ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩
      have hM'_skew : M'ᵀ = -M' := by
        ext a b
        have h := congrFun (congrFun hM₁_skew ⟨a.val + 2, by omega⟩) ⟨b.val + 2, by omega⟩
        simpa [M', Matrix.transpose_apply] using h
      obtain ⟨O', μ', hO'O', hO'M'⟩ := ih hM'_skew
      let L : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
        Matrix.of fun a b ↦
          if a.val < 2 ∧ b.val < 2 then (if a = b then 1 else 0)
          else if ha : 2 ≤ a.val then
            if hb : 2 ≤ b.val then O' ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ else 0
          else 0
      have hLL : L * Lᵀ = 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply, Matrix.one_apply]
        by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
        · rw [Finset.sum_eq_single a]
          · simp only [ha, hb, and_self, ↓reduceIte, one_mul]
            by_cases hab : a = b <;> simp [hab, eq_comm]
          · intro c _ hca
            by_cases hc : c.val < 2
            · simp [ha, hc, hca.symm]
            · have ha' : ¬ 2 ≤ a.val := by omega
              simp [ha, hc, ha']
          · intro ha'; exact (ha' (Finset.mem_univ a)).elim
        · have hab : a ≠ b := fun h ↦ by subst h; exact hb ha
          simp only [hab, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          by_cases hc : c.val < 2
          · have h2b : 2 ≤ b.val := by omega
            have h2c : ¬ 2 ≤ c.val := by omega
            simp [hb, h2b, h2c]
          · have ha' : ¬ 2 ≤ a.val := by omega
            simp [ha, hc, ha']
        · have hab : a ≠ b := fun h ↦ by subst h; exact ha hb
          simp only [hab, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          by_cases hc : c.val < 2
          · have h2a : 2 ≤ a.val := by omega
            have h2c : ¬ 2 ≤ c.val := by omega
            simp [ha, h2a, h2c]
          · have hb' : ¬ 2 ≤ b.val := by omega
            simp [hb, hc, hb']
        · have h2a : 2 ≤ a.val := by omega
          have h2b : 2 ≤ b.val := by omega
          have hsplit : ∑ c : Fin (2 * (m + 1)),
              (if a.val < 2 ∧ c.val < 2 then if a = c then 1 else 0
                else if ha' : 2 ≤ a.val then
                  if hc' : 2 ≤ c.val then O' ⟨a.val - 2, by omega⟩ ⟨c.val - 2, by omega⟩ else 0
                else 0) *
              (if b.val < 2 ∧ c.val < 2 then if b = c then 1 else 0
                else if hb' : 2 ≤ b.val then
                  if hc' : 2 ≤ c.val then O' ⟨b.val - 2, by omega⟩ ⟨c.val - 2, by omega⟩ else 0
                else 0) =
              ∑ c : Fin (2 * m), O' ⟨a.val - 2, by omega⟩ c * O' ⟨b.val - 2, by omega⟩ c := by
            rw [sum_shift_two (fun c hnc ↦ by simp [ha, h2a, hnc])]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            have hd2 : 2 ≤ (⟨d.val + 2, by omega⟩ : Fin (2 * (m + 1))).val := by simp
            simp [ha, hb, h2a, h2b, hd2]
          rw [hsplit]
          have hO' := congrFun (congrFun hO'O' ⟨a.val - 2, by omega⟩) ⟨b.val - 2, by omega⟩
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hO'
          rw [hO']
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (⟨a.val - 2, by omega⟩ : Fin (2 * m)) ≠ ⟨b.val - 2, by omega⟩ := by
              intro h; apply hab; ext; have := congrArg Fin.val h; simp at this; omega
            simp [hab, hne]
      refine ⟨L * Q, Fin.cons (-lam) μ', ?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, Matrix.one_mul, hLL]
      · have hmap : ∀ X Y : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ,
            (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y ↦ by
          ext i j; simp [Matrix.mul_apply]
        have hmapT : ∀ X : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ,
            (X.map Complex.ofReal)ᵀ = Xᵀ.map Complex.ofReal := fun X ↦ by
          ext i j; simp
        rw [hmapT, ← hmap, ← hmap, Matrix.transpose_mul,
          show (L * Q) * M * (Qᵀ * Lᵀ) = L * M₁ * Lᵀ by dsimp [M₁]; noncomm_ring]
        ext a b
        have hM1_01 : M₁ 0 ⟨1, by omega⟩ = -lam := by
          rw [hM₁_entry]
          have hv0 : v 0 = u₀ := by simp [v]
          have hv1 : v ⟨1, by omega⟩ = u₁ := by simp only [v, one_ne_zero, ↓reduceDIte]
          rw [hv0, hv1, hMu₁, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm]
          ring
        have hM1_10 : M₁ ⟨1, by omega⟩ 0 = lam := by
          have h := congrFun (congrFun hM₁_skew ⟨1, by omega⟩) 0
          simp only [Matrix.transpose_apply, Matrix.neg_apply, hM1_01] at h
          linarith
        have hM1_00 : M₁ 0 0 = 0 := by
          have h := congrFun (congrFun hM₁_skew 0) 0
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
        have hM1_11 : M₁ ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := by
          have h := congrFun (congrFun hM₁_skew ⟨1, by omega⟩) ⟨1, by omega⟩
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
        have hM1_block0 : ∀ (p q : Fin (2 * (m + 1))), p.val < 2 → 2 ≤ q.val → M₁ p q = 0 := by
          intro p q hp hq
          rw [hM₁_entry]
          have hM1_sym : inner ℝ (v p) (M.toEuclideanLin (v q)) =
              -inner ℝ (M.toEuclideanLin (v p)) (v q) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            change (M *ᵥ (v q).ofLp) ⬝ᵥ (v p).ofLp = -((v q).ofLp ⬝ᵥ (M *ᵥ (v p).ofLp))
            conv_lhs =>
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew,
                Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
          rw [hM1_sym]
          have hvq_mem : v q ∈ W := by
            have hq0 : q.val ≠ 0 := by omega
            have hq1 : q.val ≠ 1 := by omega
            simp only [v, hq0, hq1, ↓reduceDIte]
            exact (bW ⟨q.val - 2, by omega⟩).2
          have hMp_mem : M.toEuclideanLin (v p) ∈ U := by
            have hp01 : p.val = 0 ∨ p.val = 1 := by omega
            rcases hp01 with hp0 | hp1
            · have hvp : v p = u₀ := by simp only [v, hp0, ↓reduceDIte]
              rw [hvp, hMu₀]
              exact U.smul_mem lam (Submodule.subset_span (by simp))
            · have hvp : v p = u₁ := by simp only [v, hp1, one_ne_zero, ↓reduceDIte]
              rw [hvp, hMu₁]
              exact U.smul_mem (-lam) (Submodule.subset_span (by simp))
          have h0 := hvq_mem (M.toEuclideanLin (v p)) hMp_mem
          rw [h0, neg_zero]
        have hM1_block0' : ∀ (p q : Fin (2 * (m + 1))), 2 ≤ p.val → q.val < 2 → M₁ p q = 0 := by
          intro p q hp hq
          have h := congrFun (congrFun hM₁_skew p) q
          simp only [Matrix.transpose_apply, Matrix.neg_apply, hM1_block0 q p hq hp] at h
          linarith
        have hLM_lt2 : ∀ (p : Fin (2 * (m + 1))), p.val < 2 →
            ∀ q : Fin (2 * (m + 1)), (L * M₁) p q = M₁ p q := by
          intro p hp q
          rw [Matrix.mul_apply, Finset.sum_eq_single p]
          · simp only [L, Matrix.of_apply, hp, and_self, ↓reduceIte, one_mul]
          · intro c _ hcp
            by_cases hc : c.val < 2
            · simp only [L, Matrix.of_apply, hp, hc, and_self, Ne.symm hcp, ↓reduceIte, zero_mul]
            · have hp2 : ¬ 2 ≤ p.val := by omega
              simp only [L, Matrix.of_apply, hp, hc, and_false, hp2, ↓reduceIte, ↓reduceDIte,
                zero_mul]
          · intro hp'; exact (hp' (Finset.mem_univ p)).elim
        have hLML_entry : (L * M₁ * Lᵀ) a b =
            if a.val < 2 ∧ b.val < 2 then M₁ a b
            else if ha : 2 ≤ a.val then
              if hb : 2 ≤ b.val then
                (O' * M' * O'ᵀ) ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩
              else 0
            else 0 := by
          by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
          · simp only [ha, hb, and_self, ↓reduceIte]
            rw [Matrix.mul_apply, Finset.sum_eq_single b]
            · rw [hLM_lt2 a ha b]
              simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, and_self, ↓reduceIte,
                mul_one]
            · intro c _ hcb
              by_cases hc : c.val < 2
              · simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, hc, and_self,
                  Ne.symm hcb, ↓reduceIte, mul_zero]
              · have hb2 : ¬ 2 ≤ b.val := by omega
                simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, hc, and_false, hb2,
                  ↓reduceIte, ↓reduceDIte, mul_zero]
            · intro hb'; exact (hb' (Finset.mem_univ b)).elim
          · have h2b : 2 ≤ b.val := by omega
            have hnot : ¬ (a.val < 2 ∧ b.val < 2) := by omega
            have hna2 : ¬ 2 ≤ a.val := by omega
            simp only [hnot, hna2, ↓reduceIte, ↓reduceDIte]
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            rw [hLM_lt2 a ha c]
            by_cases hc : c.val < 2
            · have hnc2 : ¬ 2 ≤ c.val := by omega
              simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, false_and, h2b, hnc2,
                ↓reduceIte, ↓reduceDIte, mul_zero]
            · rw [hM1_block0 a c ha (by omega), zero_mul]
          · have h2a : 2 ≤ a.val := by omega
            have hnot : ¬ (a.val < 2 ∧ b.val < 2) := by omega
            have hnb2 : ¬ 2 ≤ b.val := by omega
            simp only [hnot, h2a, hnb2, ↓reduceIte, ↓reduceDIte]
            rw [Matrix.mul_apply, Finset.sum_eq_single b]
            · have hLM0 : (L * M₁) a b = 0 := by
                rw [Matrix.mul_apply]
                refine Finset.sum_eq_zero fun c _ ↦ ?_
                by_cases hc : c.val < 2
                · have hnc2 : ¬ 2 ≤ c.val := by omega
                  simp only [L, Matrix.of_apply, ha, false_and, h2a, hnc2, ↓reduceIte, ↓reduceDIte,
                    zero_mul]
                · rw [hM1_block0' c b (by omega) hb, mul_zero]
              rw [hLM0, zero_mul]
            · intro c _ hcb
              by_cases hc : c.val < 2
              · simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, hc, and_self,
                  Ne.symm hcb, ↓reduceIte, mul_zero]
              · simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, hc, and_false, hnb2,
                  ↓reduceIte, ↓reduceDIte, mul_zero]
            · intro hb'; exact (hb' (Finset.mem_univ b)).elim
          · have h2a : 2 ≤ a.val := by omega
            have h2b : 2 ≤ b.val := by omega
            have hnot : ¬ (a.val < 2 ∧ b.val < 2) := by omega
            simp only [hnot, h2a, h2b, ↓reduceIte, ↓reduceDIte]
            have hLM_ge2 : ∀ d : Fin (2 * m),
                (L * M₁) a ⟨d.val + 2, by omega⟩ = (O' * M') ⟨a.val - 2, by omega⟩ d := by
              intro d
              rw [Matrix.mul_apply,
                sum_shift_two (fun c hnc ↦ by
                  simp only [L, Matrix.of_apply, ha, false_and, h2a, hnc, ↓reduceIte, ↓reduceDIte,
                    zero_mul]),
                Matrix.mul_apply]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              have he2 : 2 ≤ (⟨e.val + 2, by omega⟩ : Fin (2 * (m + 1))).val := by simp
              simp only [L, Matrix.of_apply, ha, h2a, he2, false_and, ↓reduceIte, ↓reduceDIte, M']
              congr 2
            rw [Matrix.mul_apply,
              sum_shift_two (fun c hnc ↦ by
                simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, false_and, h2b, hnc,
                  ↓reduceIte, ↓reduceDIte, mul_zero]),
              Matrix.mul_apply]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [hLM_ge2 e]
            have he2 : 2 ≤ (⟨e.val + 2, by omega⟩ : Fin (2 * (m + 1))).val := by simp
            simp only [Matrix.transpose_apply, L, Matrix.of_apply, hb, false_and, h2b, he2,
              ↓reduceIte, ↓reduceDIte]
            congr 2
        simp only [Matrix.map_apply, hLML_entry]
        by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
        · simp only [ha, hb, and_self, ↓reduceIte]
          have ha' : a = 0 ∨ a = ⟨1, by omega⟩ := by
            rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          have hb' : b = 0 ∨ b = ⟨1, by omega⟩ := by
            rcases (show b.val = 0 ∨ b.val = 1 by omega) with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          have h0fin : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
          have h1mod : 1 % (2 * (m + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
          rcases ha' with ha0 | ha1 <;> rcases hb' with hb0 | hb1
          · rw [ha0, hb0, hM1_00]; simp [skewBlockDiag2_apply]
          · rw [ha0, hb1, hM1_01]; simp [skewBlockDiag2_apply, h1mod, h0fin]
          · rw [ha1, hb0, hM1_10]; simp [skewBlockDiag2_apply, h1mod, h0fin]
          · rw [ha1, hb1, hM1_11]; simp [skewBlockDiag2_apply]
        · have hne : a.val / 2 ≠ b.val / 2 := by omega
          have hna2 : ¬ 2 ≤ a.val := by omega
          simp [ha, hb, hna2, skewBlockDiag2_apply, hne]
        · have hne : a.val / 2 ≠ b.val / 2 := by omega
          have h2a : 2 ≤ a.val := by omega
          have hnb2 : ¬ 2 ≤ b.val := by omega
          simp [ha, hb, h2a, hnb2, skewBlockDiag2_apply, hne]
        · have h2a : 2 ≤ a.val := by omega
          have h2b : 2 ≤ b.val := by omega
          simp only [ha, hb, and_self, ↓reduceIte, h2a, h2b, ↓reduceDIte]
          have hmap' :
              (((O' * M' * O'ᵀ) ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ : ℝ) : ℂ) =
              ((O'.map Complex.ofReal) * (M'.map Complex.ofReal) * (O'.map Complex.ofReal)ᵀ)
                ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ := by
            simp [Matrix.mul_apply]
          rw [hmap', hO'M']
          simp only [skewBlockDiag2_apply]
          have hdiv : (a.val - 2) / 2 = (b.val - 2) / 2 ↔ a.val / 2 = b.val / 2 := by omega
          have hma : (a.val - 2) % 2 = a.val % 2 := by omega
          have hmb : (b.val - 2) % 2 = b.val % 2 := by omega
          have hcons : (Fin.cons (α := fun _ ↦ ℝ) (-lam) μ' ⟨a.val / 2, by omega⟩) =
              μ' ⟨(a.val - 2) / 2, by omega⟩ := by
            have ha_succ : (⟨a.val / 2, by omega⟩ : Fin (m + 1)) =
                (⟨(a.val - 2) / 2, by omega⟩ : Fin m).succ := by ext; simp; omega
            rw [ha_succ, Fin.cons_succ]
          simp only [hdiv, hma, hmb, hcons]

/-- Frobenius-norm identity under orthogonal block-diagonalization:
$\|M\|_F^2 = 2 \sum_{r=0}^{n-1} \mu_r^2$. -/
private theorem frob_sq_eq_two_mul_sum_sq {n : ℕ}
    {M O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} {μ : Fin n → ℝ}
    (hOO : O * Oᵀ = 1)
    (hOMO : (O.map Complex.ofReal) * (M.map Complex.ofReal) * (O.map Complex.ofReal)ᵀ =
      skewBlockDiag2 (fun r ↦ (μ r : ℂ))) :
    ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (M a b) ^ 2 = ∑ r : Fin n, 2 * (μ r) ^ 2 := by
  have hOTO : Oᵀ * O = 1 := mul_eq_one_comm.mp hOO
  have htr1 : Matrix.trace (Mᵀ * M) = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (M a b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  have htr2 : Matrix.trace ((O * M * Oᵀ)ᵀ * (O * M * Oᵀ)) = Matrix.trace (Mᵀ * M) := by
    calc Matrix.trace ((O * M * Oᵀ)ᵀ * (O * M * Oᵀ))
        = Matrix.trace ((O * Mᵀ * Oᵀ) * (O * M * Oᵀ)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.trace (O * (Mᵀ * ((Oᵀ * O) * M)) * Oᵀ) := by congr 1; noncomm_ring
      _ = Matrix.trace (O * (Mᵀ * M) * Oᵀ) := by rw [hOTO, Matrix.one_mul]
      _ = Matrix.trace ((Oᵀ * O) * (Mᵀ * M)) := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = Matrix.trace (Mᵀ * M) := by rw [hOTO, Matrix.one_mul]
  have htr3 : Matrix.trace ((O * M * Oᵀ)ᵀ * (O * M * Oᵀ)) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((O * M * Oᵀ) a b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  rw [← htr1, ← htr2, htr3]
  have hentry_sq : ∀ a b : Fin (2 * n),
      ((O * M * Oᵀ) a b) ^ 2 =
        if a.val / 2 = b.val / 2 ∧ a.val % 2 ≠ b.val % 2 then
          (μ ⟨a.val / 2, by omega⟩) ^ 2 else 0 := by
    intro a b
    have hc := congrFun (congrFun hOMO a) b
    have hmap : (((O * M * Oᵀ) a b : ℝ) : ℂ) =
        ((O.map Complex.ofReal) * (M.map Complex.ofReal) * (O.map Complex.ofReal)ᵀ) a b := by
      simp [Matrix.mul_apply]
    rw [← hmap] at hc
    simp only [skewBlockDiag2_apply] at hc
    by_cases hd : a.val / 2 = b.val / 2
    · simp only [hd, true_and, ↓reduceIte] at hc ⊢
      by_cases hm : a.val % 2 = b.val % 2
      · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte]
        have hn1 : ¬ (a.val % 2 = 0 ∧ b.val % 2 = 1) := by omega
        have hn2 : ¬ (a.val % 2 = 1 ∧ b.val % 2 = 0) := by omega
        simp only [hn1, hn2, ↓reduceIte] at hc
        rw [Complex.ofReal_injective (hc.trans Complex.ofReal_zero.symm), zero_pow (by decide)]
      · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte]
        have hcases : (a.val % 2 = 0 ∧ b.val % 2 = 1) ∨ (a.val % 2 = 1 ∧ b.val % 2 = 0) := by
          omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2, and_self, ↓reduceIte] at hc
          rw [Complex.ofReal_injective hc]
        · simp only [h1, h2, and_self, ↓reduceIte] at hc
          rw [Complex.ofReal_injective (hc.trans (Complex.ofReal_neg _).symm), neg_sq]
    · simp only [hd, false_and, ↓reduceIte] at hc ⊢
      rw [Complex.ofReal_injective (hc.trans Complex.ofReal_zero.symm), zero_pow (by decide)]
  simp_rw [hentry_sq]
  have hrow : ∀ a : Fin (2 * n),
      ∑ b : Fin (2 * n),
        (if a.val / 2 = b.val / 2 ∧ a.val % 2 ≠ b.val % 2 then
          (μ ⟨a.val / 2, by omega⟩) ^ 2 else 0) = (μ ⟨a.val / 2, by omega⟩) ^ 2 := by
    intro a
    let partner : Fin (2 * n) :=
      ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by split_ifs <;> omega⟩
    rw [Finset.sum_eq_single partner]
    · have hp : a.val / 2 = partner.val / 2 ∧ a.val % 2 ≠ partner.val % 2 := by
        dsimp [partner]; split_ifs <;> omega
      simp [hp]
    · intro b _ hbp
      have hnot : ¬ (a.val / 2 = b.val / 2 ∧ a.val % 2 ≠ b.val % 2) := by
        rintro ⟨hd, hm⟩; apply hbp; ext; dsimp [partner]; split_ifs <;> omega
      simp [hnot]
    · intro hp; exact (hp (Finset.mem_univ partner)).elim
  simp_rw [hrow]
  let e2 : Fin n × Bool ≃ Fin (2 * n) :=
    { toFun := fun ⟨r, b⟩ ↦ ⟨2 * r.val + if b then 1 else 0, by cases b <;> dsimp <;> omega⟩
      invFun := fun a ↦ (⟨a.val / 2, by omega⟩, decide (a.val % 2 = 1))
      left_inv := fun ⟨r, b⟩ ↦ by cases b <;> ext <;> simp; omega
      right_inv := fun a ↦ by ext; by_cases h : a.val % 2 = 1 <;> simp [h] <;> omega }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Fintype.sum_bool, e2, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  have h1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin n) = r := by ext; simp; omega
  have h0 : (⟨(2 * r.val + 0) / 2, by omega⟩ : Fin n) = r := by ext; simp
  simp only [h1, h0]
  ring

end SkewBlockDiag

/-! ### 2. Majorana Covariance Matrix and Bravyi's Quadratic Operator $\Lambda$ -/

section BravyiCharacterization

private theorem inner_toEuclideanLin_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (A.toEuclideanLin u) v = inner ℂ u (Aᴴ.toEuclideanLin v) := by
  have hto : ∀ (M : Matrix ι ι ℂ) w x, (M.toEuclideanLin w).ofLp x = (M *ᵥ w.ofLp) x :=
    fun _ _ _ ↦ rfl
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, hto,
    Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private theorem toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  ext x; simp [Matrix.mulVec_mulVec]

/-- Real skew-symmetric Majorana covariance matrix
$M_{ab} = -i \langle\phi|\gamma_a\gamma_b|\phi\rangle$ (for $a \ne b$, and $0$ on the diagonal). -/
noncomputable def majoranaCovMatrix {n : ℕ} (φ : Cslib.Quantum.Qubits n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a b ↦
    if a = b then 0
    else (inner ℂ φ ((majoranaOp a * majoranaOp b).toEuclideanLin φ)).im

theorem majoranaCovMatrix_skew {n : ℕ} (φ : Cslib.Quantum.Qubits n) :
    (majoranaCovMatrix φ)ᵀ = -majoranaCovMatrix φ := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, majoranaCovMatrix, Matrix.of_apply]
  by_cases hab : b = a
  · subst hab; simp
  · have hba : a ≠ b := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    rw [majoranaOp_anticomm hab, map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_im]

theorem inner_majoranaOp_mul_eq {n : ℕ} {φ : Cslib.Quantum.Qubits n} (hnorm : ‖φ‖ = 1)
    (a b : Fin (2 * n)) :
    inner ℂ φ ((majoranaOp a * majoranaOp b).toEuclideanLin φ) =
      (if a = b then 1 else 0) + Complex.I * (majoranaCovMatrix φ a b : ℂ) := by
  by_cases hab : a = b
  · subst hab
    simp only [majoranaOp_mul_self, ↓reduceIte, majoranaCovMatrix, Matrix.of_apply,
      Complex.ofReal_zero, mul_zero, add_zero]
    have h1 : (1 : Matrix (BitString n) (BitString n) ℂ).toEuclideanLin φ = φ := by
      ext x; simp
    rw [h1, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  · simp only [hab, ↓reduceIte, zero_add, majoranaCovMatrix, Matrix.of_apply]
    let z := inner ℂ φ ((majoranaOp a * majoranaOp b).toEuclideanLin φ)
    have hconj : starRingEnd ℂ z = -z := by
      dsimp [z]
      rw [inner_conj_symm, inner_toEuclideanLin_left, Matrix.conjTranspose_mul,
        majoranaOp_isHermitian a, majoranaOp_isHermitian b, majoranaOp_anticomm (Ne.symm hab),
        map_neg, LinearMap.neg_apply, inner_neg_right]
    have hre : z.re = 0 := by
      have h := congrArg Complex.re hconj
      simp at h; linarith
    apply Complex.ext
    · exact hre.trans (by simp)
    · simp

theorem majoranaTwoPointMatrix_id {n : ℕ} {φ : Cslib.Quantum.Qubits n} (hnorm : ‖φ‖ = 1) :
    majoranaTwoPointMatrix φ (RelEmbedding.refl (· ≤ ·)) =
      Complex.I • (majoranaCovMatrix φ).map Complex.ofReal := by
  ext a b
  simp only [majoranaTwoPointMatrix_apply, RelEmbedding.refl_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp [majoranaCovMatrix]
  · simp only [hab, ↓reduceIte]
    rw [inner_majoranaOp_mul_eq hnorm a b]
    simp [hab]

/-- Linear combination of Majorana operators $\Gamma(v) = \sum_{a=1}^{2n} v_a \gamma_a$ for
$v \in \mathbb{R}^{2n}$. -/
noncomputable def majoranaLin {n : ℕ} (v : Fin (2 * n) → ℝ) :
    Matrix (BitString n) (BitString n) ℂ :=
  ∑ a : Fin (2 * n), (v a : ℂ) • majoranaOp a

private theorem majoranaLin_isHermitian {n : ℕ} (v : Fin (2 * n) → ℝ) :
    (majoranaLin v).IsHermitian := by
  unfold Matrix.IsHermitian majoranaLin
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.conjTranspose_smul, majoranaOp_isHermitian a]
  simp

private theorem majoranaLin_anticomm {n : ℕ} (v w : Fin (2 * n) → ℝ) :
    majoranaLin v * majoranaLin w + majoranaLin w * majoranaLin v =
      ((2 * dotProduct v w : ℝ) : ℂ) • (1 : Matrix (BitString n) (BitString n) ℂ) := by
  unfold majoranaLin
  rw [Matrix.sum_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  rw [← Finset.sum_add_distrib]
  calc ∑ a : Fin (2 * n),
          (∑ b : Fin (2 * n), ((v a : ℂ) • majoranaOp a) * ((w b : ℂ) • majoranaOp b) +
            ∑ b : Fin (2 * n), ((w a : ℂ) • majoranaOp a) * ((v b : ℂ) • majoranaOp b))
      = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((v a : ℂ) * (w b : ℂ)) •
          (majoranaOp a * majoranaOp b + majoranaOp b * majoranaOp a) := by
        rw [Finset.sum_add_distrib]
        conv_lhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          smul_smul, mul_comm (w b : ℂ) (v a : ℂ), smul_add]
    _ = ∑ a : Fin (2 * n),
          ((2 * (v a * w a) : ℝ) : ℂ) • (1 : Matrix (BitString n) (BitString n) ℂ) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · rw [majoranaOp_mul_self, ← two_smul ℂ (1 : Matrix _ _ ℂ), smul_smul]
          push_cast; congr 1; ring
        · intro b _ hba
          rw [majoranaOp_anticomm hba.symm, neg_add_cancel, smul_zero]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
    _ = ((2 * dotProduct v w : ℝ) : ℂ) • (1 : Matrix (BitString n) (BitString n) ℂ) := by
        rw [← Finset.sum_smul]
        congr 1
        simp [dotProduct, Finset.mul_sum]

private theorem majoranaLin_mul_self {n : ℕ} (v : Fin (2 * n) → ℝ) :
    majoranaLin v * majoranaLin v =
      ((dotProduct v v : ℝ) : ℂ) • (1 : Matrix (BitString n) (BitString n) ℂ) := by
  have h := majoranaLin_anticomm v v
  have h2 : (2 : ℂ) • (majoranaLin v * majoranaLin v) =
      (2 : ℂ) • (((dotProduct v v : ℝ) : ℂ) • (1 : Matrix (BitString n) (BitString n) ℂ)) := by
    rw [two_smul, h, smul_smul]; push_cast; rfl
  exact smul_right_injective _ two_ne_zero h2

private theorem inner_majoranaLin_mul {n : ℕ} {φ : Cslib.Quantum.Qubits n} (hnorm : ‖φ‖ = 1)
    (v w : Fin (2 * n) → ℝ) :
    inner ℂ φ ((majoranaLin v * majoranaLin w).toEuclideanLin φ) =
      ((dotProduct v w : ℝ) : ℂ) +
        Complex.I * ((dotProduct v (majoranaCovMatrix φ *ᵥ w) : ℝ) : ℂ) := by
  unfold majoranaLin
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [map_sum, LinearMap.sum_apply, inner_sum]
  have hterm : ∀ a : Fin (2 * n),
      inner ℂ φ ((∑ b : Fin (2 * n), ((v a : ℂ) * (w b : ℂ)) •
          (majoranaOp a * majoranaOp b)).toEuclideanLin φ) =
      ((v a * w a : ℝ) : ℂ) +
        Complex.I *
          ∑ b : Fin (2 * n), ((v a : ℂ) * ((majoranaCovMatrix φ a b : ℂ) * (w b : ℂ))) := by
    intro a
    rw [map_sum, LinearMap.sum_apply, inner_sum]
    simp_rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_majoranaOp_mul_eq hnorm]
    rw [Finset.sum_congr rfl fun b _ ↦ by rw [mul_add]]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · simp [dotProduct]
  · congr 1
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Bravyi's quadratic free-fermion test vector
$(\Lambda (|\phi\rangle \otimes |\phi\rangle))_{x, y} =
\sum_{a=1}^{2n} \langle x | \gamma_a | \phi \rangle \langle y | \gamma_a | \phi \rangle$. -/
noncomputable def bravyiQuadraticApply {n : ℕ} (φ : Cslib.Quantum.Qubits n)
    (x y : BitString n) : ℂ :=
  ∑ a : Fin (2 * n),
    ((majoranaOp a).toEuclideanLin φ).ofLp x * ((majoranaOp a).toEuclideanLin φ).ofLp y

theorem bravyiQuadraticApply_eq {n : ℕ} (φ : Cslib.Quantum.Qubits n) (x y : BitString n) :
    bravyiQuadraticApply φ x y =
      ∑ a : Fin (2 * n),
        ((majoranaOp a).toEuclideanLin φ).ofLp x * ((majoranaOp a).toEuclideanLin φ).ofLp y := by
  simp [bravyiQuadraticApply]

/-- Exact squared-norm identity: for any unit vector $|\phi\rangle$,
$\|\Lambda(|\phi\rangle \otimes |\phi\rangle)\|^2 = 2n - \|M(\phi)\|_F^2$. -/
theorem sum_norm_sq_bravyiQuadraticApply {n : ℕ} {φ : Cslib.Quantum.Qubits n} (hnorm : ‖φ‖ = 1) :
    ∑ x : BitString n, ∑ y : BitString n, ‖bravyiQuadraticApply φ x y‖ ^ 2 =
      (2 * n : ℝ) - ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (majoranaCovMatrix φ a b) ^ 2 := by
  have hcomplex :
      ((∑ x : BitString n, ∑ y : BitString n, ‖bravyiQuadraticApply φ x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (inner ℂ φ ((majoranaOp a * majoranaOp b).toEuclideanLin φ)) ^ 2 := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, hnorm_sq, bravyiQuadraticApply_eq, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    calc ∑ x : BitString n, ∑ y : BitString n, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            starRingEnd ℂ (((majoranaOp a).toEuclideanLin φ).ofLp x) *
              starRingEnd ℂ (((majoranaOp a).toEuclideanLin φ).ofLp y) *
              (((majoranaOp b).toEuclideanLin φ).ofLp x *
                ((majoranaOp b).toEuclideanLin φ).ofLp y)
        = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            (∑ x : BitString n,
              starRingEnd ℂ (((majoranaOp a).toEuclideanLin φ).ofLp x) *
                ((majoranaOp b).toEuclideanLin φ).ofLp x) *
            (∑ y : BitString n,
              starRingEnd ℂ (((majoranaOp a).toEuclideanLin φ).ofLp y) *
                ((majoranaOp b).toEuclideanLin φ).ofLp y) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            (inner ℂ φ ((majoranaOp a * majoranaOp b).toEuclideanLin φ)) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sq]
          have hinner : ∑ x : BitString n,
              starRingEnd ℂ (((majoranaOp a).toEuclideanLin φ).ofLp x) *
                ((majoranaOp b).toEuclideanLin φ).ofLp x =
              inner ℂ φ ((majoranaOp a * majoranaOp b).toEuclideanLin φ) := by
            have h1 : inner ℂ ((majoranaOp a).toEuclideanLin φ) ((majoranaOp b).toEuclideanLin φ) =
                ∑ x : BitString n, starRingEnd ℂ (((majoranaOp a).toEuclideanLin φ).ofLp x) *
                  ((majoranaOp b).toEuclideanLin φ).ofLp x := by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
            rw [← h1, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
              majoranaOp_isHermitian a]
          rw [hinner]
  have hrhs : ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      (inner ℂ φ ((majoranaOp a * majoranaOp b).toEuclideanLin φ)) ^ 2 =
      (((2 * n : ℝ) -
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (majoranaCovMatrix φ a b) ^ 2 : ℝ) : ℂ) := by
    simp_rw [inner_majoranaOp_mul_eq hnorm]
    have hsplit : ∀ a b : Fin (2 * n),
        ((if a = b then (1 : ℂ) else 0) + Complex.I * (majoranaCovMatrix φ a b : ℂ)) ^ 2 =
        (if a = b then (1 : ℂ) else 0) - ((majoranaCovMatrix φ a b : ℂ) ^ 2) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp [majoranaCovMatrix]
      · simp [hab, mul_pow, Complex.I_sq]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    push_cast
    congr 1
    simp [Finset.sum_ite_eq, Fintype.card_fin]
  exact Complex.ofReal_injective (hcomplex.trans hrhs)

private theorem abs_dotProduct_majoranaCovMatrix_le_one {n : ℕ} {φ : Cslib.Quantum.Qubits n}
    (hnorm : ‖φ‖ = 1) {v w : Fin (2 * n) → ℝ} (hv : dotProduct v v = 1) (hw : dotProduct w w = 1)
    (hvw : dotProduct v w = 0) :
    |dotProduct v (majoranaCovMatrix φ *ᵥ w)| ≤ 1 := by
  have h1 := inner_majoranaLin_mul hnorm v w
  rw [hvw, Complex.ofReal_zero, zero_add] at h1
  have hadj : inner ℂ φ ((majoranaLin v * majoranaLin w).toEuclideanLin φ) =
      inner ℂ ((majoranaLin v).toEuclideanLin φ) ((majoranaLin w).toEuclideanLin φ) := by
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, majoranaLin_isHermitian v]
  have hnorm_lin : ∀ u : Fin (2 * n) → ℝ, dotProduct u u = 1 →
      ‖(majoranaLin u).toEuclideanLin φ‖ = 1 := by
    intro u hu
    have hsq : ‖(majoranaLin u).toEuclideanLin φ‖ ^ 2 = 1 := by
      have hinner : ((‖(majoranaLin u).toEuclideanLin φ‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have hself : ((‖(majoranaLin u).toEuclideanLin φ‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ ((majoranaLin u).toEuclideanLin φ) ((majoranaLin u).toEuclideanLin φ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
        rw [hself, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
          majoranaLin_isHermitian u, majoranaLin_mul_self u, hu]
        simp only [Complex.ofReal_one, one_smul]
        have h1 : (1 : Matrix (BitString n) (BitString n) ℂ).toEuclideanLin φ = φ := by
          ext x; simp
        rw [h1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]; simp
      exact_mod_cast hinner
    nlinarith [norm_nonneg ((majoranaLin u).toEuclideanLin φ)]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ((majoranaLin v).toEuclideanLin φ)
    ((majoranaLin w).toEuclideanLin φ)
  rw [← hadj, h1, hnorm_lin v hv, hnorm_lin w hw, mul_one, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at hcs
  exact hcs

private theorem abs_block_eigenvalue_le_one {n : ℕ} {φ : Cslib.Quantum.Qubits n} (hnorm : ‖φ‖ = 1)
    {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} {μ : Fin n → ℝ}
    (hOO : O * Oᵀ = 1)
    (hOMO : (O.map Complex.ofReal) * ((majoranaCovMatrix φ).map Complex.ofReal) *
      (O.map Complex.ofReal)ᵀ = skewBlockDiag2 (fun r ↦ (μ r : ℂ)))
    (r : Fin n) : |μ r| ≤ 1 := by
  have hv : dotProduct (O ⟨2 * r.val, by omega⟩) (O ⟨2 * r.val, by omega⟩) = 1 := by
    have h := congrFun (congrFun hOO ⟨2 * r.val, by omega⟩) ⟨2 * r.val, by omega⟩
    simpa [Matrix.mul_apply, dotProduct] using h
  have hw : dotProduct (O ⟨2 * r.val + 1, by omega⟩) (O ⟨2 * r.val + 1, by omega⟩) = 1 := by
    have h := congrFun (congrFun hOO ⟨2 * r.val + 1, by omega⟩) ⟨2 * r.val + 1, by omega⟩
    simpa [Matrix.mul_apply, dotProduct] using h
  have hvw : dotProduct (O ⟨2 * r.val, by omega⟩) (O ⟨2 * r.val + 1, by omega⟩) = 0 := by
    have h := congrFun (congrFun hOO ⟨2 * r.val, by omega⟩) ⟨2 * r.val + 1, by omega⟩
    have hne : (⟨2 * r.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    simpa [Matrix.mul_apply, dotProduct, hne] using h
  have hentry : ((dotProduct (O ⟨2 * r.val, by omega⟩)
        (majoranaCovMatrix φ *ᵥ O ⟨2 * r.val + 1, by omega⟩) : ℝ) : ℂ) = (μ r : ℂ) := by
    have h := congrFun (congrFun hOMO ⟨2 * r.val, by omega⟩) ⟨2 * r.val + 1, by omega⟩
    have hrhs : skewBlockDiag2 (fun s ↦ (μ s : ℂ)) ⟨2 * r.val, by omega⟩
        ⟨2 * r.val + 1, by omega⟩ = (μ r : ℂ) := by
      have hd1 : (2 * r.val) / 2 = r.val := by omega
      have hd2 : (2 * r.val + 1) / 2 = r.val := by omega
      have hm1 : (2 * r.val) % 2 = 0 := by omega
      have hm2 : (2 * r.val + 1) % 2 = 1 := by omega
      simp [skewBlockDiag2_apply, hd1, hd2, hm1, hm2]
    rw [hrhs] at h; rw [← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← Complex.ofReal_injective hentry]
  exact abs_dotProduct_majoranaCovMatrix_le_one hnorm hv hw hvw

/-- **Bravyi's quadratic characterization of free fermion states**:
an $n$-qubit unit vector $|\phi\rangle$ is a free fermion state if and only if it has definite
fermion parity and satisfies $\Lambda(|\phi\rangle \otimes |\phi\rangle) = 0$. -/
theorem isFreeFermionState_iff_definiteParity_and_bravyiQuadratic {n : ℕ}
    {φ : Cslib.Quantum.Qubits n} (hnorm : ‖φ‖ = 1) :
    IsFreeFermionState φ ↔
      HasDefiniteParity φ ∧ ∀ x y : BitString n, bravyiQuadraticApply φ x y = 0 := by
  rw [isFreeFermionState_iff]
  constructor
  · rintro ⟨_, hodd, heven⟩
    have hpar : HasDefiniteParity φ := by
      let φ_even : Cslib.Quantum.Qubits n :=
        WithLp.toLp 2 fun x ↦ if hammingWeight x % 2 = 0 then φ.ofLp x else 0
      let φ_odd : Cslib.Quantum.Qubits n :=
        WithLp.toLp 2 fun x ↦ if hammingWeight x % 2 = 1 then φ.ofLp x else 0
      let A : Matrix (BitString n) (BitString n) ℂ :=
        Matrix.of fun x y ↦ φ_odd.ofLp x * starRingEnd ℂ (φ_even.ofLp y)
      have hPAP : parityOp n * A * parityOp n = -A := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.neg_apply, A, Matrix.of_apply, φ_odd, φ_even]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single x]
          · rw [parityOp_apply, parityOp_apply]
            simp only [↓reduceIte]
            by_cases hx : hammingWeight x % 2 = 1 <;> by_cases hy : hammingWeight y % 2 = 0
            · rw [(Nat.odd_iff.mpr hx).neg_one_pow, (Nat.even_iff.mpr hy).neg_one_pow]
              simp [hx, hy]
            · simp [hx, hy]
            · simp [hx, hy]
            · simp [hx, hy]
          · intro z _ hzx
            rw [parityOp_apply, ite_eq_right_iff.mpr fun h ↦ (hzx h.symm).elim, zero_mul]
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        · intro z _ hzy
          rw [parityOp_apply, ite_eq_right_iff.mpr fun h ↦ (hzy h).elim, mul_zero]
        · intro hy; exact (hy (Finset.mem_univ y)).elim
      have htr_even : ∀ S : Finset (Fin (2 * n)), Even S.card →
          Matrix.trace ((majoranaSubset S)ᴴ * A) = 0 := by
        intro S hSev
        have htr : Matrix.trace ((majoranaSubset S)ᴴ * A) =
            -Matrix.trace ((majoranaSubset S)ᴴ * A) := by
          have hPcomm : parityOp n * (majoranaSubset S)ᴴ = (majoranaSubset S)ᴴ * parityOp n := by
            rw [majoranaSubset_eq, majoranaProd_conjTranspose, parityOp_mul_majoranaProd]
            simp [hSev.neg_one_pow]
          calc Matrix.trace ((majoranaSubset S)ᴴ * A)
              = Matrix.trace ((parityOp n * parityOp n) * ((majoranaSubset S)ᴴ * A)) := by
                rw [parityOp_mul_self, Matrix.one_mul]
            _ = Matrix.trace (parityOp n * (((majoranaSubset S)ᴴ * A) * parityOp n)) := by
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
            _ = Matrix.trace ((majoranaSubset S)ᴴ * (parityOp n * A * parityOp n)) := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPcomm, Matrix.mul_assoc,
                  Matrix.mul_assoc, Matrix.mul_assoc]
            _ = -Matrix.trace ((majoranaSubset S)ᴴ * A) := by
                rw [hPAP, Matrix.mul_neg, Matrix.trace_neg]
        have h2 : (2 : ℂ) * Matrix.trace ((majoranaSubset S)ᴴ * A) = 0 := by
          calc (2 : ℂ) * _ = _ + _ := by ring
            _ = _ + -_ := by conv_lhs => arg 2; rw [htr]
            _ = 0 := add_neg_cancel _
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have hA_exp : inner ℂ φ (A.toEuclideanLin φ) = 0 := by
        rw [matrix_eq_sum_majoranaSubset A, map_smul, LinearMap.smul_apply, inner_smul_right,
          map_sum, LinearMap.sum_apply, inner_sum]
        have hsum0 : ∑ S : Finset (Fin (2 * n)),
            inner ℂ φ ((Matrix.trace ((majoranaSubset S)ᴴ * A) •
              majoranaSubset S).toEuclideanLin φ) = 0 := by
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, inner_smul_right]
          rcases Nat.even_or_odd S.card with hSev | ⟨k, hk⟩
          · rw [htr_even S hSev, zero_mul]
          · let emb : Fin (2 * k + 1) ↪o Fin (2 * n) := S.orderEmbOfFin hk
            have hlist : List.ofFn emb = S.sort (· ≤ ·) := by
              apply List.ext_getElem
              · simp [hk]
              · intro i h1 h2
                simp only [List.getElem_ofFn, emb]
                exact Finset.orderEmbOfFin_apply S hk ⟨i, by simp at h1; omega⟩
            have h0 := hodd k emb
            rw [hlist] at h0
            rw [majoranaSubset_eq, h0, mul_zero]
        rw [hsum0, mul_zero]
      have hA_val : inner ℂ φ (A.toEuclideanLin φ) =
          ((‖φ_odd‖ ^ 2 * ‖φ_even‖ ^ 2 : ℝ) : ℂ) := by
        have hodd_sq : ((‖φ_odd‖ ^ 2 : ℝ) : ℂ) =
            ∑ x : BitString n, starRingEnd ℂ (φ.ofLp x) * φ_odd.ofLp x := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [φ_odd]
          split_ifs
          · rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
          · simp
        have heven_sq : ((‖φ_even‖ ^ 2 : ℝ) : ℂ) =
            ∑ y : BitString n, starRingEnd ℂ (φ_even.ofLp y) * φ.ofLp y := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp [φ_even]
          split_ifs
          · rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
          · simp
        have hto : ∀ x, (A.toEuclideanLin φ).ofLp x = (A *ᵥ φ.ofLp) x := fun _ ↦ rfl
        rw [Complex.ofReal_mul, hodd_sq, heven_sq, Finset.sum_mul]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, hto,
          Matrix.mulVec, A, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, RCLike.star_def]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hA_val] at hA_exp
      have hprod0 : ‖φ_odd‖ ^ 2 * ‖φ_even‖ ^ 2 = 0 := Complex.ofReal_injective hA_exp
      rw [hasDefiniteParity_iff]
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · left; intro x hx
        have h0 : φ_odd = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
        have := congrFun (congrArg WithLp.ofLp h0) x
        simpa [φ_odd, hx] using this
      · right; intro x hx
        have h0 : φ_even = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
        have := congrFun (congrArg WithLp.ofLp h0) x
        simpa [φ_even, hx] using this
    refine ⟨hpar, ?_⟩
    obtain ⟨O, μ, hOO, hOMO⟩ := exists_orth_skewBlockDiag2 (majoranaCovMatrix_skew φ)
    have hdetO : |O.det| = 1 := by
      have h1 : O.det ^ 2 = 1 := by
        calc O.det ^ 2 = O.det * O.det := sq _
          _ = O.det * Oᵀ.det := by rw [Matrix.det_transpose]
          _ = (O * Oᵀ).det := (Matrix.det_mul O Oᵀ).symm
          _ = 1 := by rw [hOO, Matrix.det_one]
      have h2 := congrArg abs h1
      rw [abs_pow, abs_one] at h2
      nlinarith [abs_nonneg O.det]
    have hμ_le : ∀ r : Fin n, |μ r| ≤ 1 := abs_block_eigenvalue_le_one hnorm hOO hOMO
    have hpf_norm : ‖pfaffian (Complex.I • (majoranaCovMatrix φ).map Complex.ofReal)‖ = 1 := by
      rw [← majoranaTwoPointMatrix_id hnorm, ← heven n (RelEmbedding.refl (· ≤ ·))]
      have hlist : List.ofFn (RelEmbedding.refl (· ≤ ·) : Fin (2 * n) ↪o Fin (2 * n)) =
          List.finRange (2 * n) := by
        apply List.ext_getElem <;> simp
      rw [hlist, majoranaProd_finRange, map_smul, LinearMap.smul_apply, inner_smul_right]
      rcases hasDefiniteParity_iff_parityOp_eigen.mp hpar with hp | hm
      · rw [hp, inner_self_eq_norm_sq_to_K, hnorm]; simp
      · rw [hm, inner_neg_right, inner_self_eq_norm_sq_to_K, hnorm]; simp
    have hprod_abs : ∏ r : Fin n, |μ r| = 1 := by
      have hcong := pfaffian_congruence (O.map Complex.ofReal)
        (Complex.I • (majoranaCovMatrix φ).map Complex.ofReal)
      have hLHS_eq :
          (O.map Complex.ofReal) * (Complex.I • (majoranaCovMatrix φ).map Complex.ofReal) *
            (O.map Complex.ofReal)ᵀ = skewBlockDiag2 (fun r ↦ Complex.I * (μ r : ℂ)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hOMO]
        ext a b
        simp only [Matrix.smul_apply, skewBlockDiag2_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [hLHS_eq, pfaffian_skewBlockDiag2] at hcong
      have hnorm_eq := congrArg norm hcong
      simp only [norm_prod, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        hpf_norm, mul_one] at hnorm_eq
      have hdet_map : (O.map Complex.ofReal).det = (O.det : ℂ) :=
        (Complex.ofRealHom.map_det O).symm
      rw [hdet_map, Complex.norm_real, Real.norm_eq_abs, hdetO] at hnorm_eq
      exact hnorm_eq
    have hμ_sq : ∀ r : Fin n, (μ r) ^ 2 = 1 := by
      intro r
      have hge : 1 ≤ |μ r| := by
        have hle : ∏ s ∈ Finset.univ.erase r, |μ s| ≤ 1 := by
          have hgen : ∀ S : Finset (Fin n), ∏ s ∈ S, |μ s| ≤ 1 := fun S ↦
            Finset.induction_on S (by simp) fun a S ha ih ↦ by
              rw [Finset.prod_insert ha]
              have hnn : 0 ≤ ∏ s ∈ S, |μ s| := Finset.prod_nonneg fun s _ ↦ abs_nonneg _
              nlinarith [hμ_le a, abs_nonneg (μ a)]
          exact hgen _
        have hprod' : |μ r| * ∏ s ∈ Finset.univ.erase r, |μ s| = 1 := by
          rw [Finset.mul_prod_erase Finset.univ (fun s ↦ |μ s|) (Finset.mem_univ r), hprod_abs]
        have hnn : 0 ≤ ∏ s ∈ Finset.univ.erase r, |μ s| :=
          Finset.prod_nonneg fun s _ ↦ abs_nonneg _
        nlinarith [abs_nonneg (μ r)]
      rw [← sq_abs, le_antisymm (hμ_le r) hge, one_pow]
    have hfrob :
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (majoranaCovMatrix φ a b) ^ 2 = (2 * n : ℝ) := by
      rw [frob_sq_eq_two_mul_sum_sq hOO hOMO]
      simp [hμ_sq, Fintype.card_fin]
      ring
    have hsum0 := sum_norm_sq_bravyiQuadraticApply hnorm
    rw [hfrob, sub_self] at hsum0
    intro x y
    have hnn : ∀ u v : BitString n, 0 ≤ ‖bravyiQuadraticApply φ u v‖ ^ 2 := fun _ _ ↦ sq_nonneg _
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ hnn u v).mp hsum0 x (Finset.mem_univ x)
    have hy := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnn x v).mp hx y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
  · rintro ⟨hpar, hquad⟩
    refine ⟨hnorm, ?_, ?_⟩
    · intro k p
      have hP_anti : parityOp n * majoranaProd (List.ofFn p) =
          -(majoranaProd (List.ofFn p) * parityOp n) := by
        rw [parityOp_mul_majoranaProd, List.length_ofFn,
          (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_pow, neg_one_smul]
      have hadjP : ∀ v : Cslib.Quantum.Qubits n,
          inner ℂ ((parityOp n).toEuclideanLin φ) v =
            inner ℂ φ ((parityOp n).toEuclideanLin v) := fun v ↦ by
        rw [inner_toEuclideanLin_left, parityOp_isHermitian n]
      have hinner_neg : inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) =
          -inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) := by
        have hP_step :
            inner ℂ ((parityOp n).toEuclideanLin φ)
              ((majoranaProd (List.ofFn p)).toEuclideanLin ((parityOp n).toEuclideanLin φ)) =
            -inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) := by
          calc _ = inner ℂ φ
                  ((parityOp n * majoranaProd (List.ofFn p) * parityOp n).toEuclideanLin φ) := by
                rw [hadjP]; congr 1; ext x; simp [Matrix.mulVec_mulVec]
            _ = inner ℂ φ ((-(majoranaProd (List.ofFn p))).toEuclideanLin φ) := by
                rw [hP_anti, Matrix.neg_mul, Matrix.mul_assoc, parityOp_mul_self, Matrix.mul_one]
            _ = -inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) := by
                rw [map_neg, LinearMap.neg_apply, inner_neg_right]
        rcases hasDefiniteParity_iff_parityOp_eigen.mp hpar with hp | hm
        · rw [← hP_step, hp]
        · rw [← hP_step, ← neg_neg ((parityOp n).toEuclideanLin φ)]
          simp only [hm, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      have h2 : (2 : ℂ) * inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) = 0 := by
        calc (2 : ℂ) * _ = _ + _ := by ring
          _ = _ + -_ := by conv_lhs => arg 2; rw [hinner_neg]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · let M := majoranaCovMatrix φ
      have hfrob : ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (M a b) ^ 2 = (2 * n : ℝ) := by
        have h := sum_norm_sq_bravyiQuadraticApply hnorm
        simp only [hquad, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at h
        linarith
      obtain ⟨O, μ, hOO, hOMO⟩ := exists_orth_skewBlockDiag2 (majoranaCovMatrix_skew φ)
      have hμ_le : ∀ r : Fin n, |μ r| ≤ 1 := abs_block_eigenvalue_le_one hnorm hOO hOMO
      have hM_sq : M * M = -1 := by
        have hOTO : Oᵀ * O = 1 := mul_eq_one_comm.mp hOO
        have hsum_μ : ∑ r : Fin n, 2 * (μ r) ^ 2 = (2 * n : ℝ) := by
          rw [← frob_sq_eq_two_mul_sum_sq hOO hOMO, hfrob]
        have hμ_sq : ∀ r : Fin n, (μ r) ^ 2 = 1 := by
          intro r
          have hle : ∀ s : Fin n, (μ s) ^ 2 ≤ 1 := fun s ↦ by
            rw [← sq_abs]; nlinarith [hμ_le s, abs_nonneg (μ s)]
          by_contra hne
          have hlt : (μ r) ^ 2 < 1 := lt_of_le_of_ne (hle r) hne
          have hstrict : ∑ s : Fin n, 2 * (μ s) ^ 2 < ∑ _s : Fin n, (2 : ℝ) :=
            Finset.sum_lt_sum (fun s _ ↦ by linarith [hle s]) ⟨r, Finset.mem_univ r, by linarith⟩
          simp [Finset.sum_const, Fintype.card_fin] at hstrict
          linarith
        have hB2 : (O * M * Oᵀ) * (O * M * Oᵀ) = -1 := by
          have hBc : ((O * M * Oᵀ) * (O * M * Oᵀ)).map Complex.ofReal =
              (-1 : Matrix _ _ ℝ).map Complex.ofReal := by
            have hmap : ∀ X Y : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
                (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
              fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
            have hmapT : (O.map Complex.ofReal)ᵀ = Oᵀ.map Complex.ofReal := by ext i j; simp
            rw [hmap, hmap, hmap, ← hmapT, hOMO]
            ext a b
            simp only [Matrix.mul_apply, skewBlockDiag2_apply, Matrix.map_apply,
              Matrix.neg_apply, Matrix.one_apply]
            let partner : Fin (2 * n) :=
              ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by split_ifs <;> omega⟩
            rw [Finset.sum_eq_single partner]
            · by_cases hab : a = b
              · subst hab
                simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
                have hcases : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
                rcases hcases with ha0 | ha1
                · have hp_div : partner.val / 2 = a.val / 2 := by
                    dsimp [partner]; simp [ha0]; omega
                  have hp_mod : partner.val % 2 = 1 := by dsimp [partner]; simp [ha0]; omega
                  simp only [hp_div, ha0, hp_mod, and_self, ↓reduceIte,
                    one_ne_zero, false_and, mul_neg, ← sq]
                  exact_mod_cast (congrArg Neg.neg (hμ_sq ⟨a.val / 2, by omega⟩))
                · have hp_div : partner.val / 2 = a.val / 2 := by
                    dsimp [partner]; simp [ha1]; omega
                  have hp_mod : partner.val % 2 = 0 := by dsimp [partner]; simp [ha1]; omega
                  simp only [hp_div, ha1, hp_mod, and_self, ↓reduceIte,
                    one_ne_zero, false_and, neg_mul, ← sq]
                  exact_mod_cast (congrArg Neg.neg (hμ_sq ⟨a.val / 2, by omega⟩))
              · simp only [hab, ↓reduceIte, Complex.ofReal_zero, neg_zero]
                have hnot : partner.val / 2 ≠ b.val / 2 ∨ partner.val % 2 = b.val % 2 := by
                  by_contra h; push Not at h
                  apply hab; ext; dsimp [partner] at h; split_ifs at h <;> omega
                rcases hnot with hd | hm
                · simp [hd]
                · have hn1 : ¬ (partner.val % 2 = 0 ∧ b.val % 2 = 1) := by omega
                  have hn2 : ¬ (partner.val % 2 = 1 ∧ b.val % 2 = 0) := by omega
                  simp [hn1, hn2]
            · intro c _ hcp
              have hnot : a.val / 2 ≠ c.val / 2 ∨ a.val % 2 = c.val % 2 := by
                by_contra h; push Not at h
                apply hcp; ext; dsimp [partner]; split_ifs <;> omega
              rcases hnot with hd | hm
              · simp [hd]
              · have hn1 : ¬ (a.val % 2 = 0 ∧ c.val % 2 = 1) := by omega
                have hn2 : ¬ (a.val % 2 = 1 ∧ c.val % 2 = 0) := by omega
                simp [hn1, hn2]
            · intro hp; exact (hp (Finset.mem_univ partner)).elim
          ext a b
          exact Complex.ofReal_injective (congrFun (congrFun hBc a) b)
        calc M * M = (Oᵀ * O) * M * (Oᵀ * O) * M * (Oᵀ * O) := by simp [hOTO]
          _ = Oᵀ * ((O * M * Oᵀ) * (O * M * Oᵀ)) * O := by noncomm_ring
          _ = Oᵀ * (-1) * O := by rw [hB2]
          _ = -1 := by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hOTO]
      let ann : (Fin (2 * n) → ℝ) → Matrix (BitString n) (BitString n) ℂ := fun v ↦
        ((2 : ℂ)⁻¹) • (majoranaLin v - Complex.I • majoranaLin (M *ᵥ v))
      have hann_kill : ∀ v : Fin (2 * n) → ℝ, (ann v).toEuclideanLin φ = 0 := by
        intro v
        have hnorm_sq : ((‖(ann v).toEuclideanLin φ‖ ^ 2 : ℝ) : ℂ) = 0 := by
          have hself : ((‖(ann v).toEuclideanLin φ‖ ^ 2 : ℝ) : ℂ) =
              inner ℂ ((ann v).toEuclideanLin φ) ((ann v).toEuclideanLin φ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
          rw [hself, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply]
          have hdag : (ann v)ᴴ =
              ((2 : ℂ)⁻¹) • (majoranaLin v + Complex.I • majoranaLin (M *ᵥ v)) := by
            dsimp [ann]
            rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
              majoranaLin_isHermitian v, majoranaLin_isHermitian (M *ᵥ v)]
            simp [sub_eq_add_neg]
          have hMv_dot : dotProduct (M *ᵥ v) (M *ᵥ v) = dotProduct v v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, majoranaCovMatrix_skew φ,
              Matrix.neg_mulVec, Matrix.mulVec_mulVec, hM_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
              neg_neg]
          have hv_Mv : dotProduct v (M *ᵥ v) = 0 := by
            have h1 : dotProduct v (M *ᵥ v) = -dotProduct v (M *ᵥ v) := by
              conv_lhs =>
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, majoranaCovMatrix_skew φ,
                  Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
            linarith
          have hanti : majoranaLin (M *ᵥ v) * majoranaLin v =
              -(majoranaLin v * majoranaLin (M *ᵥ v)) := by
            have h := majoranaLin_anticomm v (M *ᵥ v)
            rw [hv_Mv, mul_zero, Complex.ofReal_zero, zero_smul] at h
            exact eq_neg_of_add_eq_zero_right h
          have hprod : (ann v)ᴴ * ann v =
              ((2 : ℂ)⁻¹) • (((dotProduct v v : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) -
                Complex.I • (majoranaLin v * majoranaLin (M *ᵥ v))) := by
            rw [hdag]; dsimp [ann]
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub,
              Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
              majoranaLin_mul_self v, majoranaLin_mul_self (M *ᵥ v), hMv_dot, hanti, smul_neg,
              sub_eq_add_neg]
            ext x y
            simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
              smul_eq_mul, Complex.real_smul]
            ring
          rw [hprod, map_smul, LinearMap.smul_apply, inner_smul_right, map_sub, LinearMap.sub_apply,
            inner_sub_right, map_smul, LinearMap.smul_apply, inner_smul_right,
            map_smul, LinearMap.smul_apply, inner_smul_right]
          have h1 : inner ℂ φ ((1 : Matrix _ _ ℂ).toEuclideanLin φ) = 1 := by
            have h1' : (1 : Matrix (BitString n) (BitString n) ℂ).toEuclideanLin φ = φ := by
              ext x; simp
            rw [h1', inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]; simp
          have h2 : inner ℂ φ ((majoranaLin v * majoranaLin (M *ᵥ v)).toEuclideanLin φ) =
              -Complex.I * ((dotProduct v v : ℝ) : ℂ) := by
            rw [inner_majoranaLin_mul hnorm v (M *ᵥ v), hv_Mv, Complex.ofReal_zero, zero_add]
            have hMM : dotProduct v (M *ᵥ (M *ᵥ v)) = -dotProduct v v := by
              rw [Matrix.mulVec_mulVec, hM_sq, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
            rw [hMM, Complex.ofReal_neg]; ring
          rw [h1, h2]
          ring_nf
          rw [Complex.I_sq]
          ring
        have hsq0 : ‖(ann v).toEuclideanLin φ‖ ^ 2 = 0 := Complex.ofReal_injective hnorm_sq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hann_dag_left : ∀ (v : Fin (2 * n) → ℝ) (B : Matrix (BitString n) (BitString n) ℂ),
          inner ℂ φ (((ann v)ᴴ * B).toEuclideanLin φ) = 0 := by
        intro v B
        rw [toEuclideanLin_mul_apply, ← inner_toEuclideanLin_left, hann_kill v, inner_zero_left]
      have hann_add_dag : ∀ v : Fin (2 * n) → ℝ, ann v + (ann v)ᴴ = majoranaLin v := by
        intro v
        have hdag : (ann v)ᴴ =
            ((2 : ℂ)⁻¹) • (majoranaLin v + Complex.I • majoranaLin (M *ᵥ v)) := by
          dsimp [ann]
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            majoranaLin_isHermitian v, majoranaLin_isHermitian (M *ᵥ v)]
          simp [sub_eq_add_neg]
        rw [hdag]; dsimp [ann]
        ext x y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hann_anticomm : ∀ v w : Fin (2 * n) → ℝ,
          ann v * majoranaLin w + majoranaLin w * ann v =
            inner ℂ φ ((majoranaLin v * majoranaLin w).toEuclideanLin φ) •
              (1 : Matrix (BitString n) (BitString n) ℂ) := by
        intro v w
        dsimp [ann]
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul]
        have hrew :
            (majoranaLin v * majoranaLin w -
              Complex.I • (majoranaLin (M *ᵥ v) * majoranaLin w)) +
            (majoranaLin w * majoranaLin v -
              Complex.I • (majoranaLin w * majoranaLin (M *ᵥ v))) =
            (majoranaLin v * majoranaLin w + majoranaLin w * majoranaLin v) -
              Complex.I • (majoranaLin (M *ᵥ v) * majoranaLin w +
                majoranaLin w * majoranaLin (M *ᵥ v)) := by
          ext x y
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hrew, majoranaLin_anticomm v w, majoranaLin_anticomm (M *ᵥ v) w,
          inner_majoranaLin_mul hnorm v w]
        have hMvw : dotProduct (M *ᵥ v) w = -dotProduct v (M *ᵥ w) := by
          have h1 : dotProduct (M *ᵥ v) w = dotProduct w (M *ᵥ v) := dotProduct_comm _ _
          have h2 : dotProduct w (M *ᵥ v) = -(dotProduct v (M *ᵥ w)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, majoranaCovMatrix_skew φ,
              Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
          exact h1.trans h2
        rw [hMvw]
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_neg, Complex.ofReal_ofNat]
        ring
      have hlin_single : ∀ a : Fin (2 * n), majoranaOp a = majoranaLin (Pi.single a 1) := by
        intro a
        unfold majoranaLin
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have hcomm_mat : ∀ (L : ℕ) (v : Fin (2 * n) → ℝ) (r : Fin (L + 1) → Fin (2 * n)),
          ann v * majoranaProd (List.ofFn r) =
            (∑ j : Fin (L + 1),
              ((-1 : ℂ) ^ j.val *
                inner ℂ φ ((majoranaLin v * majoranaOp (r j)).toEuclideanLin φ)) •
                majoranaProd (List.ofFn (r ∘ j.succAbove))) +
            (-1 : ℂ) ^ (L + 1) • (majoranaProd (List.ofFn r) * ann v) := by
        intro L v
        induction L with
        | zero =>
          intro r
          have hofFn : List.ofFn r = [r 0] := by rw [List.ofFn_succ, List.ofFn_zero]
          have hnil : List.ofFn (r ∘ (0 : Fin 1).succAbove) = [] := by simp
          rw [hofFn, majoranaProd_cons, majoranaProd_nil, Matrix.mul_one, Fin.sum_univ_one,
            Fin.val_zero, pow_zero, one_mul, hnil, majoranaProd_nil, pow_one]
          have hstep : ann v * majoranaOp (r 0) =
              inner ℂ φ ((majoranaLin v * majoranaOp (r 0)).toEuclideanLin φ) •
                (1 : Matrix _ _ ℂ) - majoranaOp (r 0) * ann v := by
            rw [hlin_single (r 0)]
            exact eq_sub_of_add_eq (hann_anticomm v (Pi.single (r 0) 1))
          rw [hstep, neg_one_smul, sub_eq_add_neg]
        | succ L ihL =>
          intro r
          have hofFn : List.ofFn r = r 0 :: List.ofFn (r ∘ Fin.succ) := by
            rw [List.ofFn_succ]; rfl
          rw [hofFn, majoranaProd_cons, ← Matrix.mul_assoc]
          have hstep : ann v * majoranaOp (r 0) =
              inner ℂ φ ((majoranaLin v * majoranaOp (r 0)).toEuclideanLin φ) •
                (1 : Matrix _ _ ℂ) - majoranaOp (r 0) * ann v := by
            rw [hlin_single (r 0)]
            exact eq_sub_of_add_eq (hann_anticomm v (Pi.single (r 0) 1))
          rw [hstep, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
            ihL (r ∘ Fin.succ), Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
            ← Matrix.mul_assoc]
          conv_rhs => rw [Fin.sum_univ_succ]
          have h0_eq : (r ∘ (0 : Fin (L + 2)).succAbove) = r ∘ Fin.succ := by
            funext k; simp
          have hsucc_eq : ∀ j : Fin (L + 1),
              majoranaOp (r 0) * majoranaProd (List.ofFn ((r ∘ Fin.succ) ∘ j.succAbove)) =
                majoranaProd (List.ofFn (r ∘ j.succ.succAbove)) := by
            intro j
            have hlist : r 0 :: List.ofFn ((r ∘ Fin.succ) ∘ j.succAbove) =
                List.ofFn (r ∘ j.succ.succAbove) := by
              rw [List.ofFn_succ]
              congr 1
              congr 1
              funext k
              simp [Function.comp_apply, Fin.succ_succAbove_succ]
            rw [← majoranaProd_cons, hlist]
          simp_rw [Matrix.mul_smul, hsucc_eq]
          rw [h0_eq, Fin.val_zero, pow_zero, one_mul]
          ext x y
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Fin.val_succ, pow_succ', Function.comp_apply]
          rw [sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib]
          have hsum_neg : ∑ j : Fin (L + 1),
              -((-1 : ℂ) ^ j.val *
                  inner ℂ φ ((majoranaLin v * majoranaOp (r j.succ)).toEuclideanLin φ) *
                majoranaProd (List.ofFn (r ∘ j.succ.succAbove)) x y) =
              ∑ j : Fin (L + 1),
                (-1 : ℂ) * (-1 : ℂ) ^ j.val *
                  inner ℂ φ ((majoranaLin v * majoranaOp (r j.succ)).toEuclideanLin φ) *
                majoranaProd (List.ofFn (r ∘ j.succ.succAbove)) x y := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_neg]
          ring
      have hwick_inj : ∀ (m : ℕ) (p : Fin (2 * m) → Fin (2 * n)), Function.Injective p →
          inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) =
            pfaffian (majoranaTwoPointMatrix φ p) := by
        intro m
        induction m with
        | zero =>
          intro p _
          have hnil : List.ofFn p = [] := by simp
          rw [hnil, majoranaProd_nil, pfaffian_zero]
          have h1 : (1 : Matrix (BitString n) (BitString n) ℂ).toEuclideanLin φ = φ := by
            ext x; simp
          rw [h1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]; simp
        | succ m ih =>
          intro p hp
          have hskew_p : (majoranaTwoPointMatrix φ p)ᵀ = -majoranaTwoPointMatrix φ p := by
            ext i j
            simp only [Matrix.transpose_apply, Matrix.neg_apply, majoranaTwoPointMatrix_apply]
            by_cases hij : j = i
            · subst hij; simp
            · have hji : i ≠ j := Ne.symm hij
              simp only [hij, hji, ↓reduceIte]
              rw [majoranaOp_anticomm (hp.ne hij), map_neg, LinearMap.neg_apply, inner_neg_right]
          rw [pfaffian_laplace hskew_p]
          have hofFn : List.ofFn p = p 0 :: List.ofFn (p ∘ Fin.succ) := by
            rw [List.ofFn_succ]; rfl
          let v : Fin (2 * n) → ℝ := Pi.single (p 0) 1
          have hv_eq : majoranaOp (p 0) = majoranaLin v := hlin_single (p 0)
          rw [hofFn, majoranaProd_cons, hv_eq, ← hann_add_dag v, Matrix.add_mul, map_add,
            LinearMap.add_apply, inner_add_right, hann_dag_left v, add_zero]
          rw [hcomm_mat (2 * m) v (p ∘ Fin.succ), map_add, LinearMap.add_apply, inner_add_right]
          have htrail0 :
              inner ℂ φ (((-1 : ℂ) ^ (2 * m + 1) •
                (majoranaProd (List.ofFn (p ∘ Fin.succ)) * ann v)).toEuclideanLin φ) = 0 := by
            rw [map_smul, LinearMap.smul_apply, inner_smul_right]
            have hmul0 :
                (majoranaProd (List.ofFn (p ∘ Fin.succ)) * ann v).toEuclideanLin φ = 0 := by
              rw [toEuclideanLin_mul_apply, hann_kill v, map_zero]
            rw [hmul0, inner_zero_right, mul_zero]
          rw [htrail0, add_zero, map_sum, LinearMap.sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, inner_smul_right]
          have hcomp_eq : (p ∘ Fin.succ) ∘ j.succAbove = p ∘ skipZeroAndSucc j := by
            funext k; simp [skipZeroAndSucc_apply]
          rw [hcomp_eq, ← hv_eq]
          have hinj_sub : Function.Injective (p ∘ skipZeroAndSucc j) :=
            hp.comp (skipZeroAndSucc j).injective
          rw [ih (p ∘ skipZeroAndSucc j) hinj_sub]
          have hmat_sub : majoranaTwoPointMatrix φ (p ∘ skipZeroAndSucc j) =
              (majoranaTwoPointMatrix φ p).submatrix (skipZeroAndSucc j) (skipZeroAndSucc j) := by
            ext a b
            simp only [majoranaTwoPointMatrix_apply, Matrix.submatrix_apply, Function.comp_apply]
            by_cases hab : a = b
            · subst hab; simp
            · have hne : skipZeroAndSucc j a ≠ skipZeroAndSucc j b :=
                (skipZeroAndSucc j).injective.ne hab
              simp [hab, hne]
          have h0j : majoranaTwoPointMatrix φ p 0 j.succ =
              inner ℂ φ ((majoranaOp (p 0) * majoranaOp (p j.succ)).toEuclideanLin φ) := by
            rw [majoranaTwoPointMatrix_apply]
            have hne : (0 : Fin (2 * (m + 1))) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [hne]
          rw [hmat_sub, h0j]
          rfl
      exact fun m p ↦ hwick_inj m p p.injective

end BravyiCharacterization

end Papers.arxiv_2207_07044
