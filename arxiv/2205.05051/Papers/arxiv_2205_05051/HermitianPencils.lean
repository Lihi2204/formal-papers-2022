module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Koval, Patryk Pagacz, "Matrix pencils
   with the numerical range equal to the whole complex plane", arXiv:2205.05051 (v1),
   https://arxiv.org/abs/2205.05051, DOI: https://doi.org/10.1016/j.laa.2022.10.021. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05051.HermitianBlockDiag

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Linear Matrix Pencils with Hermitian Coefficients

Formalizes the five-case classification and basis-free numerical-range theorems from Section 3 of
Koval and Pagacz, *Matrix pencils with the numerical range equal to the whole complex plane*
(`arXiv:2205.05051v1`), proved under standard Lean axioms: the repaired five-case characterization
of $W(A\lambda - B)$ for Hermitian $A, B \in M_{N \times N}(\mathbb{C})$ without a common nonzero
isotropic vector, the counterexample disproving the spurious $k > 0 \lor$ disjunct in Case (e),
the basis-free shape classification showing $W(A\lambda - B) \subsetneq \mathbb{R}$, its
contrapositive $\mathbb{R} \subseteq W(A\lambda + B) \implies \text{common isotropic vector}$, and
an explicit $4 \times 4$ non-commuting indefinite non-vacuity witness.

## Main declarations (`Papers.arxiv_2205_05051.*`)

- `improvedLiRodman_case_a`, `improvedLiRodman_case_b`, `improvedLiRodman_case_c`,
  `improvedLiRodman_case_d`, `improvedLiRodman_case_e`: the five mutually exclusive regimes
  characterizing $W((I_n \oplus (-I_m) \oplus 0_k)\lambda - (B_1 \oplus B_2 \oplus B_3))$ when
  $0 < n$, $m \le n$, and there is no common nonzero isotropic vector.
- `erratum_improvedLiRodman_case_e_k_pos_counterexample`: constructive $(n, m, k) = (2, 1, 1)$
  counterexample disproving the spurious $k > 0 \lor \alpha_1 + \alpha_2 > 0$ branch condition in
  Case (e) of the source theorem.
- `improvedLiRodman`: unified five-case unique-regime classification theorem for block-diagonal
  Hermitian linear pencils with $A \neq 0$ and $m \le n$.
- `hermitian_pencilNumericalRange_classification`: basis-free classification showing that
  $W(A\lambda - B)$ is a nonempty proper subset of $\mathbb{R}$ equal to a closed segment, a
  closed ray, or a punctured line whenever Hermitian $A \neq 0$ and $B$ share no common nonzero
  isotropic vector.
- `not_range_ofReal_subset_pencilNumericalRange_of_isHermitian`,
  `hasCommonIsotropicVec_of_range_ofReal_subset_via_classification`: basis-free consequence and
  contrapositive characterizing $\mathbb{R} \subseteq W(A\lambda + B)$ for Hermitian $A, B$.
- `hermitian_indefinite_nonvacuity_fin_four`: explicit non-commuting $4 \times 4$ indefinite
  Hermitian witness inhabiting all hypotheses of the classification.

## Source correspondence (`numericalRange.tex`, `arXiv:2205.05051v1`)

- Section 3, Theorem 3.2 (`\label{improvedLiRodman}`, lines 297--343):
  `improvedLiRodman_case_a`, `improvedLiRodman_case_b`, `improvedLiRodman_case_c`,
  `improvedLiRodman_case_d`, `improvedLiRodman_case_e`,
  `erratum_improvedLiRodman_case_e_k_pos_counterexample`, `improvedLiRodman`.
- Section 3, Corollary 3.3 (`\label{CorForBebiano}`, lines 345--350):
  `hermitian_pencilNumericalRange_classification`,
  `not_range_ofReal_subset_pencilNumericalRange_of_isHermitian`,
  `hasCommonIsotropicVec_of_range_ofReal_subset_via_classification`,
  `hermitian_indefinite_nonvacuity_fin_four`.

## Formalization Notes

One genuine erratum occurs in `\label{improvedLiRodman}` (`numericalRange.tex:304, 315`):

- **Spurious $k > 0 \lor$ in Case (e) (`numericalRange.tex:304, 315`)**: Line 304 tests
  $k > 0 \lor \alpha_1 + \alpha_2 > 0$ (arising from assuming $c_1 > 0$ after normalizing
  $n \ge m$, whereas flipping $(A, B) \mapsto (-A, -B)$ can leave $B_3$ negative definite). For
  $(n, m, k) = (2, 1, 1)$, $a = (1, 1)$, $b = (-3)$, and $c = (-1)$, all hypotheses hold with
  $k = 1 > 0$, yet $-\alpha_2 = 3 \not< 1 = \alpha_1$ and
  $W(A\lambda - B) = \mathbb{R} \setminus (1, 3) \neq \mathbb{R} \setminus (3, 1)$
  (`erratum_improvedLiRodman_case_e_k_pos_counterexample`); testing only $0 < \alpha_1 + \alpha_2$
  repairs Case (e) for all $k \ge 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_05051

open scoped InnerProductSpace Polynomial Matrix ComplexOrder MatrixOrder

/-! ### Five-Case Classification and Erratum Counterexample -/

section ImprovedLiRodman

/-- **Case (a) of the Hermitian pencil classification**: if `0 < n` and
`A = Matrix.signBlockDiag n m k` is positive definite, then `m = 0 ∧ k = 0`, `A = 1`,
`W(A z - B) = W(B)`, `W(A z - B)` is a singleton iff `B` is scalar, `W(A z - B)` is a positive
closed segment iff `B.PosDef`, and `W(A z - B)` is a nonnegative closed segment iff
`B.PosSemidef`. -/
theorem improvedLiRodman_case_a {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hn : 0 < n) (hA : (Matrix.signBlockDiag n m k).PosDef) :
    let A := Matrix.signBlockDiag n m k; let B := hermitianBlockDiag a b c
    let W := pencilNumericalRange A (-B)
    (m = 0 ∧ k = 0) ∧ A = 1 ∧ W = B.numericalRange ∧
      ((∃ z : ℂ, W = {z}) ↔ ∃ c₀ : ℂ, B = c₀ • 1) ∧
      ((∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ W = Complex.ofReal '' Set.Icc α β) ↔ B.PosDef) ∧
      ((∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ W = Complex.ofReal '' Set.Icc α β) ↔ B.PosSemidef) := by
  dsimp only; obtain ⟨hm, hk⟩ := posDef_signBlockDiag_iff.mp hA
  have hne : Nonempty (Fin n ⊕ Fin m ⊕ Fin k) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hA1 : Matrix.signBlockDiag n m k = 1 := by
    subst hm hk; ext (i | j0 | l0) j <;> [skip; exact j0.elim0; exact l0.elim0]
    by_cases hij : (Sum.inl i : Fin n ⊕ Fin 0 ⊕ Fin 0) = j <;> [subst hij; skip] <;> simp [*]
  have hW : pencilNumericalRange (Matrix.signBlockDiag n m k) (-hermitianBlockDiag a b c) =
      (hermitianBlockDiag a b c).numericalRange := by rw [hA1, pencilNumericalRange_one_neg]
  let d := Sum.elim a (Sum.elim b c)
  have hB_eq : hermitianBlockDiag a b c = Matrix.diagonal (Complex.ofReal ∘ d) :=
    hermitianBlockDiag_def a b c
  refine ⟨⟨hm, hk⟩, hA1, hW, ?_, ?_, ?_⟩
  · rw [hW]; refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, sub_eq_zero.mp
        (Matrix.forall_inner_toEuclideanLin_eq_zero_iff.mp fun x ↦ ?_)⟩, fun ⟨c₀, hc₀⟩ ↦ ⟨c₀, ?_⟩⟩
    · by_cases hx : x = 0
      · simp [hx]
      · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : EuclideanSpace ℂ (Fin n ⊕ Fin m ⊕ Fin k) := (‖x‖ : ℂ)⁻¹ • x
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
            inv_mul_cancel₀ hnorm.ne']
        have huu : ⟪u, u⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
        have hBu : ⟪u, (hermitianBlockDiag a b c).toEuclideanLin u⟫_ℂ = z := by
          have hmem : ⟪u, (hermitianBlockDiag a b c).toEuclideanLin u⟫_ℂ ∈
              (hermitianBlockDiag a b c).numericalRange :=
            Matrix.mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩
          rwa [hz, Set.mem_singleton_iff] at hmem
        have hdiff_u : ⟪u, (hermitianBlockDiag a b c - z • 1).toEuclideanLin u⟫_ℂ = 0 := by
          have hlin : (hermitianBlockDiag a b c - z • 1).toEuclideanLin u =
              (hermitianBlockDiag a b c).toEuclideanLin u - z • u := by simp [Matrix.toEuclideanLin]
          rw [hlin, inner_sub_right, inner_smul_right, hBu, huu, mul_one, sub_self]
        conv_lhs => rw [(smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnorm.ne') x).symm]
        rw [map_smul, inner_smul_left, inner_smul_right, hdiff_u, mul_zero, mul_zero]
    · rw [hc₀]
      have hcov := Matrix.numericalRange_smul_add_smul_one (0 : ℂ) c₀
        (1 : Matrix (Fin n ⊕ Fin m ⊕ Fin k) (Fin n ⊕ Fin m ⊕ Fin k) ℂ)
      rw [zero_smul, zero_add] at hcov; rw [hcov]
      obtain ⟨w₀, hw₀⟩ := (Matrix.numericalRange_nonempty_iff
        (A := (1 : Matrix (Fin n ⊕ Fin m ⊕ Fin k) (Fin n ⊕ Fin m ⊕ Fin k) ℂ))).mpr hne
      ext w; simp only [Set.mem_image, zero_mul, zero_add, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hw⟩ ↦ hw.symm, fun hw ↦ ⟨w₀, hw₀, hw.symm⟩⟩
  · rw [hW, hB_eq, posDef_diagonal_ofReal_iff]
    refine ⟨fun ⟨α, β, hα, hαβ, hEq⟩ idx ↦ ?_, fun hpos ↦ ⟨Finset.univ.inf' Finset.univ_nonempty d,
        Finset.univ.sup' Finset.univ_nonempty d,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun idx _ ↦ hpos idx,
        (Finset.inf'_le d (Finset.mem_univ (Sum.inl ⟨0, hn⟩))).trans
          (Finset.le_sup' d (Finset.mem_univ (Sum.inl ⟨0, hn⟩))),
        numericalRange_diagonal_ofReal d⟩⟩
    obtain ⟨rfl, -⟩ := (numericalRange_diagonal_ofReal_eq_image_Icc_iff d hαβ).mp hEq
    exact hα.trans_le (Finset.inf'_le d (Finset.mem_univ idx))
  · rw [hW, hB_eq, posSemidef_diagonal_ofReal_iff]
    refine ⟨fun ⟨α, β, hα, hαβ, hEq⟩ idx ↦ ?_, fun hnn ↦ ⟨Finset.univ.inf' Finset.univ_nonempty d,
        Finset.univ.sup' Finset.univ_nonempty d,
        (Finset.le_inf'_iff Finset.univ_nonempty d).mpr fun idx _ ↦ hnn idx,
        (Finset.inf'_le d (Finset.mem_univ (Sum.inl ⟨0, hn⟩))).trans
          (Finset.le_sup' d (Finset.mem_univ (Sum.inl ⟨0, hn⟩))),
        numericalRange_diagonal_ofReal d⟩⟩
    obtain ⟨rfl, -⟩ := (numericalRange_diagonal_ofReal_eq_image_Icc_iff d hαβ).mp hEq
    exact hα.trans (Finset.inf'_le d (Finset.mem_univ idx))

private lemma case_b_posDef_range {n k : ℕ} [Nonempty (Fin n)] {a : Fin n → ℝ} {b : Fin 0 → ℝ}
    {c : Fin k → ℝ} (hk : 0 < k) (hc_pos : ∀ l, 0 < c l) :
    pencilNumericalRange (Matrix.signBlockDiag n 0 k) (-hermitianBlockDiag a b c) =
      Complex.ofReal '' Set.Ici (Finset.univ.inf' Finset.univ_nonempty a) := by
  set α := Finset.univ.inf' Finset.univ_nonempty a; let l₀ : Fin k := ⟨0, hk⟩
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  have hmem_iff (z : ℂ) :
      z ∈ pencilNumericalRange (Matrix.signBlockDiag n 0 k) (-hermitianBlockDiag a b c) ↔
        ∃ v : EuclideanSpace ℂ (Fin n ⊕ Fin 0 ⊕ Fin k), v ≠ 0 ∧
          z * ((∑ i, ‖v (Sum.inl i)‖ ^ 2 : ℝ) : ℂ) = ((∑ i, a i * ‖v (Sum.inl i)‖ ^ 2 +
            ∑ l, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 : ℝ) : ℂ) := by
    rw [mem_pencilNumericalRange_iff]; refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      inner_add_right, inner_smul_right, inner_neg_right, inner_signBlockDiag,
      inner_hermitianBlockDiag, ← sub_eq_add_neg, sub_eq_zero]; simp
  refine Set.Subset.antisymm ?_ ?_
  · rintro z hz; obtain ⟨v, hv_ne, hv_eq⟩ := (hmem_iff z).mp hz
    set P : ℝ := ∑ i, ‖v (Sum.inl i)‖ ^ 2; set R : ℝ := ∑ l, ‖v (Sum.inr (Sum.inr l))‖ ^ 2
    have hPR : 0 < P + R := by
      have hv_sq := EuclideanSpace.norm_sq_eq v
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hv_sq
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hv_sq
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)]
    have hP_pos : 0 < P := by
      by_contra hle
      have hP0 : P = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      obtain ⟨l₁, hl₁⟩ : ∃ l₁ : Fin k, 0 < ‖v (Sum.inr (Sum.inr l₁))‖ ^ 2 := by
        by_contra hall; push Not at hall
        have : R ≤ 0 := Finset.sum_nonpos fun l _ ↦ hall l; linarith
      have hP_each : ∀ i, ‖v (Sum.inl i)‖ ^ 2 = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hP0 i (Finset.mem_univ i)
      have hcR_pos : 0 < ∑ l, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 :=
        Finset.sum_pos' (fun l _ ↦ mul_nonneg (hc_pos l).le (sq_nonneg _))
          ⟨l₁, Finset.mem_univ l₁, mul_pos (hc_pos l₁) hl₁⟩
      rw [hP0, Complex.ofReal_zero, mul_zero] at hv_eq
      have h0 := Complex.ofReal_eq_zero.mp hv_eq.symm
      simp only [hP_each, mul_zero, Finset.sum_const_zero, zero_add] at h0; linarith
    have hzim : z.im = 0 := (mul_eq_zero.mp (by
      have him := congrArg Complex.im hv_eq
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
      exact him)).resolve_right hP_pos.ne'
    have hzre := congrArg Complex.re hv_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hzre
    refine ⟨z.re, ?_, Complex.ext rfl hzim.symm⟩; change α ≤ z.re
    have hlb : α * P ≤ ∑ i, a i * ‖v (Sum.inl i)‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le a (Finset.mem_univ i)) (sq_nonneg _)
    have hcR_nn : 0 ≤ ∑ l, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hc_pos l).le (sq_nonneg _)
    exact le_of_mul_le_mul_right (by linarith) hP_pos
  · rintro _ ⟨r, hr, rfl⟩; rw [hmem_iff]; let t : ℝ := (r - α) / c l₀
    obtain ⟨v, hv_ne, hvi, _, hvl⟩ := exists_vec_of_nonneg_weights
      (p := fun i ↦ if i = i_min then 1 else 0) (q := 0) (r := fun l ↦ if l = l₀ then t else 0)
      (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ le_rfl)
      (fun _ ↦ by split_ifs <;> [exact div_nonneg (sub_nonneg.mpr hr) (hc_pos l₀).le; norm_num])
      (by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply,
        Finset.sum_const_zero, add_zero]; linarith [div_nonneg (sub_nonneg.mpr hr) (hc_pos l₀).le])
    refine ⟨v, hv_ne, ?_⟩; simp only [hvi, hvl]
    have hap : (∑ i, a i * if i = i_min then 1 else 0) = α := by simp [← hi_min, α]
    have hcr : (∑ l, c l * if l = l₀ then t else 0) = c l₀ * t := by simp
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hap, hcr]
    have hne : c l₀ ≠ 0 := (hc_pos l₀).ne'; norm_cast; dsimp only [t]; field_simp [hne]; ring

/-- **Case (b) of the Hermitian pencil classification**: if `0 < n`,
`A = Matrix.signBlockDiag n m k` is singular positive semidefinite, and `A, B` share no common
nonzero isotropic vector, then `m = 0 ∧ 0 < k`, `B₃` is positive or negative definite, and for
`W(B₁) = [α, β]` (`α ≤ β`), `W(A z - B) = [α, ∞)` when `B₃.PosDef` and `W(A z - B) = (-∞, β]`
when `(-B₃).PosDef`. -/
theorem improvedLiRodman_case_b {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hn : 0 < n) (hA_psd : (Matrix.signBlockDiag n m k).PosSemidef)
    (hA_sing : ¬ IsUnit (Matrix.signBlockDiag n m k))
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c]) :
    let A := Matrix.signBlockDiag n m k; let B₁ := Matrix.diagonal (Complex.ofReal ∘ a)
    let B₃ := Matrix.diagonal (Complex.ofReal ∘ c); let B := hermitianBlockDiag a b c
    let W := pencilNumericalRange A (-B)
    (m = 0 ∧ 0 < k) ∧ (B₃.PosDef ∨ (-B₃).PosDef) ∧
      (∃ α β : ℝ, α ≤ β ∧ B₁.numericalRange = Complex.ofReal '' Set.Icc α β) ∧
      ∀ α β : ℝ, α ≤ β → B₁.numericalRange = Complex.ofReal '' Set.Icc α β →
        (B₃.PosDef → W = Complex.ofReal '' Set.Ici α) ∧
          ((-B₃).PosDef → W = Complex.ofReal '' Set.Iic β) := by
  dsimp only; have hm0 : m = 0 := posSemidef_signBlockDiag_iff.mp hA_psd
  have hk : 0 < k := Nat.pos_of_ne_zero (mt isUnit_signBlockDiag_iff.mpr hA_sing)
  have hnn : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hB₃_def : (Matrix.diagonal (Complex.ofReal ∘ c)).PosDef ∨
      (-Matrix.diagonal (Complex.ofReal ∘ c)).PosDef := by
    rw [posDef_diagonal_ofReal_iff, neg_diagonal_ofReal, posDef_diagonal_ofReal_iff]
    exact (forall_c_pos_or_forall_c_neg hiso).imp id fun h l ↦ neg_pos.mpr (h l)
  refine ⟨⟨hm0, hk⟩, hB₃_def,
    ⟨Finset.univ.inf' Finset.univ_nonempty a, Finset.univ.sup' Finset.univ_nonempty a,
      (Finset.inf'_le a (Finset.mem_univ ⟨0, hn⟩)).trans
        (Finset.le_sup' a (Finset.mem_univ ⟨0, hn⟩)), numericalRange_diagonal_ofReal a⟩,
    fun α β hαβ hB₁ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (numericalRange_diagonal_ofReal_eq_image_Icc_iff a hαβ).mp hB₁; subst hm0
  refine ⟨fun hpd ↦ case_b_posDef_range hk ((posDef_diagonal_ofReal_iff c).mp hpd), fun hnd ↦ ?_⟩
  have hneg := case_b_posDef_range (a := -a) (b := -b) (c := -c) hk
    ((posDef_diagonal_ofReal_iff _).mp (neg_diagonal_ofReal c ▸ hnd))
  have hinf_a : Finset.univ.inf' Finset.univ_nonempty (-a) =
      -Finset.univ.sup' Finset.univ_nonempty a := inf_neg_eq_neg_sup a
  rw [hermitianBlockDiag_neg, neg_neg, hinf_a] at hneg
  ext z; rw [mem_pencilNumericalRange_neg_right_iff, hneg]
  exact ⟨fun ⟨r, hr, hzr⟩ ↦ ⟨-r, by change -r ≤ _; change _ ≤ r at hr; linarith,
      by rw [Complex.ofReal_neg, hzr, neg_neg]⟩,
    fun ⟨r, hr, hzr⟩ ↦ ⟨-r, by change _ ≤ -r; change r ≤ _ at hr; linarith,
      by rw [Complex.ofReal_neg, hzr]⟩⟩

private lemma exists_mem_numericalRange_mul_re_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    ∃ z ∈ M.numericalRange, (⟪x, M.toEuclideanLin x⟫_ℂ).re = ‖x‖ ^ 2 * z.re := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx; let u : EuclideanSpace ℂ ι := (‖x‖ : ℂ)⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
      inv_mul_cancel₀ hnorm.ne']
  refine ⟨⟪u, M.toEuclideanLin u⟫_ℂ, Matrix.mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩, ?_⟩
  conv_lhs => rw [(smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnorm.ne') x).symm]
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← sq, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]

private lemma inv_mem_Icc_iff_not_mem_Ioo {α β r : ℝ} (hα : α < 0) (hβ : 0 < β) :
    (r ≠ 0 ∧ r⁻¹ ∈ Set.Icc (1 / α) (1 / β)) ↔ r ∈ Set.univ \ Set.Ioo α β := by
  simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_univ, Set.mem_Ioo, true_and, not_and, not_lt]
  refine ⟨fun ⟨hr0, h1, h2⟩ hαr ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_gt_of_ne hr0 with hrn | hrp
    · have hm := mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr hα.le)
      rw [show (-α) * (1 / α) = -1 by field_simp [hα.ne],
        show (-α) * r⁻¹ = -(α * r⁻¹) by ring] at hm
      have hmr := mul_le_mul_of_nonneg_right (show α * r⁻¹ ≤ 1 by linarith) (neg_pos.mpr hrn).le
      rw [show α * r⁻¹ * -r = -α by field_simp [hrn.ne], one_mul] at hmr; linarith
    · have hm := mul_le_mul_of_nonneg_left h2 hβ.le
      rw [show β * (1 / β) = 1 by field_simp [hβ.ne']] at hm
      have hmr := mul_le_mul_of_nonneg_right hm hrp.le
      rw [mul_assoc, inv_mul_cancel₀ hrp.ne', mul_one, one_mul] at hmr; linarith
  · by_cases hrα : r ≤ α
    · have hrn : r < 0 := hrα.trans_lt hα
      refine ⟨hrn.ne, ?_, (inv_lt_zero.mpr hrn).le.trans (one_div_pos.mpr hβ).le⟩
      have hm := mul_le_mul_of_nonneg_right hrα (neg_nonneg.mpr (inv_lt_zero.mpr hrn).le)
      rw [show r * (-r⁻¹) = -1 by field_simp [hrn.ne]] at hm
      have hml := mul_le_mul_of_nonneg_left (show α * r⁻¹ ≤ 1 by linarith)
        (neg_nonneg.mpr (one_div_neg.mpr hα).le)
      rw [← mul_assoc, show -(1 / α) * α = -1 by field_simp [hα.ne]] at hml; linarith
    · have hrβ : β ≤ r := h (not_le.mp hrα); have hrp : 0 < r := hβ.trans_le hrβ
      refine ⟨hrp.ne', (one_div_neg.mpr hα).le.trans (inv_pos.mpr hrp).le, ?_⟩
      have hm := mul_le_mul_of_nonneg_right hrβ (inv_pos.mpr hrp).le
      rw [mul_inv_cancel₀ hrp.ne'] at hm
      have hml := mul_le_mul_of_nonneg_left hm (one_div_pos.mpr hβ).le
      rw [← mul_assoc, one_div_mul_cancel hβ.ne'] at hml; linarith

private lemma indefinite_posDef_sqrt_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : IsIndefinite A) (hB : B.PosDef) :
    (0 : ℂ) ∉ pencilNumericalRange A (-B) ∧ ∃ α β : ℝ, α < 0 ∧ 0 < β ∧
      (((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).numericalRange =
        Complex.ofReal '' Set.Icc (1 / α) (1 / β)) ∧
      pencilNumericalRange A (-B) = Complex.ofReal '' (Set.univ \ Set.Ioo α β) := by
  obtain ⟨hA_herm, ⟨x_pos, hx_pos⟩, _⟩ := isIndefinite_iff_exists_pos_neg.mp hA
  have hne : Nonempty ι := by
    by_contra h; have := not_nonempty_iff.mp h; rw [Subsingleton.elim x_pos 0] at hx_pos
    simp at hx_pos
  have h0_not_mem : (0 : ℂ) ∉ pencilNumericalRange A (-B) := by
    rw [mem_pencilNumericalRange_iff]; rintro ⟨x, hx, h0⟩
    simp only [zero_smul, zero_add, map_neg, LinearMap.neg_apply, inner_neg_right,
      neg_eq_zero] at h0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2
      (x := x.ofLp) (fun h ↦ hx (WithLp.ofLp_injective 2 h))
    have hdot : star x.ofLp ⬝ᵥ B *ᵥ x.ofLp = ⟪x, B.toEuclideanLin x⟫_ℂ := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
        dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hdot, h0] at hpos; exact lt_irrefl 0 hpos
  let S : Matrix ι ι ℂ := CFC.sqrt B
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hS_unit : IsUnit S := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_inv_unit : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS_unit
  have hS_inv_herm : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
  let M : Matrix ι ι ℂ := S⁻¹ * A * S⁻¹
  have hM_herm : M.IsHermitian := by
    simpa only [M, hS_inv_herm.eq] using Matrix.isHermitian_conjTranspose_mul_mul S⁻¹ hA_herm
  have hSMS : Sᴴ * M * S = A := by
    calc Sᴴ * M * S = (S * S⁻¹) * A * (S⁻¹ * S) := by
          rw [hS_herm.eq]; simp only [M, Matrix.mul_assoc]
      _ = A := by rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det,
                     Matrix.one_mul, Matrix.mul_one]
  have hM_indef : IsIndefinite M := by
    refine isIndefinite_iff.mpr ⟨hM_herm,
      fun hpsd ↦ (isIndefinite_iff.mp hA).2.1 (hSMS ▸ hpsd.conjTranspose_mul_mul_same S),
      fun hpsd ↦ (isIndefinite_iff.mp hA).2.2 ?_⟩
    have hneg : Sᴴ * (-M) * S = -A := by rw [Matrix.mul_neg, Matrix.neg_mul, hSMS]
    exact hneg ▸ hpsd.conjTranspose_mul_mul_same S
  let U : Matrix ι ι ℂ := (hM_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_diag : Uᴴ * M * U = Matrix.diagonal (Complex.ofReal ∘ hM_herm.eigenvalues) := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      RCLike.ofReal_eq_complex_ofReal] using hM_herm.conjStarAlgAut_star_eigenvectorUnitary
  set γ := Finset.univ.inf' Finset.univ_nonempty hM_herm.eigenvalues
  set δ := Finset.univ.sup' Finset.univ_nonempty hM_herm.eigenvalues
  have hM_range : M.numericalRange = Complex.ofReal '' Set.Icc γ δ := by
    rw [← Matrix.numericalRange_conjTranspose_mul_mul_unitary (SetLike.coe_mem _) M, hU_diag,
      numericalRange_diagonal_ofReal]
  obtain ⟨_, ⟨u_pos, hu_pos⟩, ⟨v_neg, hv_neg⟩⟩ := isIndefinite_iff_exists_pos_neg.mp hM_indef
  have hδ_pos : 0 < δ := by
    have hu_ne : u_pos ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
    obtain ⟨z, hz, hre⟩ := exists_mem_numericalRange_mul_re_of_ne_zero M hu_ne
    rw [hM_range] at hz; obtain ⟨t, ht, rfl⟩ := hz; rw [Complex.ofReal_re] at hre
    exact (show 0 < t by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hu_ne)]).trans_le ht.2
  have hγ_neg : γ < 0 := by
    have hv_ne : v_neg ≠ 0 := fun h0 ↦ by simp [h0] at hv_neg
    obtain ⟨z, hz, hre⟩ := exists_mem_numericalRange_mul_re_of_ne_zero M hv_ne
    rw [hM_range] at hz; obtain ⟨t, ht, rfl⟩ := hz; rw [Complex.ofReal_re] at hre
    exact ht.1.trans_lt (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)])
  let α := 1 / γ; let β := 1 / δ
  have hα_neg : α < 0 := one_div_neg.mpr hγ_neg; have hβ_pos : 0 < β := one_div_pos.mpr hδ_pos
  have hSBS : (S⁻¹)ᴴ * (-B) * S⁻¹ = -1 := by
    rw [hS_inv_herm.eq, Matrix.mul_neg, Matrix.neg_mul,
      ← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    calc -(S⁻¹ * (S * S) * S⁻¹) = -((S⁻¹ * S) * (S * S⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = -1 := by rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_nonsing_inv S hS_det,
                       Matrix.mul_one]
  have hW_conj : pencilNumericalRange A (-B) = pencilNumericalRange M (-1) := by
    rw [← pencilNumericalRange_conjTranspose_mul_mul hS_inv_unit, hSBS, hS_inv_herm.eq]
  refine ⟨h0_not_mem, α, β, hα_neg, hβ_pos, by rwa [one_div_one_div, one_div_one_div], ?_⟩
  rw [hW_conj]; ext z; rw [mem_pencilNumericalRange_iff_unit]
  have huu (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
      ⟪u, (-1 : Matrix ι ι ℂ).toEuclideanLin u⟫_ℂ = -1 := by
    rw [map_neg, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.neg_apply,
      LinearMap.id_apply, inner_neg_right, inner_self_eq_norm_sq_to_K, hu,
      RCLike.ofReal_one, one_pow]
  have hM_mem : (∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧
      z * ⟪u, M.toEuclideanLin u⟫_ℂ + ⟪u, (-1 : Matrix ι ι ℂ).toEuclideanLin u⟫_ℂ = 0) ↔
      z ≠ 0 ∧ z⁻¹ ∈ M.numericalRange := by
    rw [Matrix.mem_numericalRange_iff]; refine ⟨fun ⟨u, hu, hzu⟩ ↦ ?_, fun ⟨hz, u, hu, hzu⟩ ↦
      ⟨u, hu, by rw [huu u hu, hzu, mul_inv_cancel₀ hz, add_neg_cancel]⟩⟩
    rw [huu u hu] at hzu
    have hprod : z * ⟪u, M.toEuclideanLin u⟫_ℂ = 1 := by linear_combination hzu
    have hz : z ≠ 0 := left_ne_zero_of_mul_eq_one hprod; refine ⟨hz, u, hu, ?_⟩
    calc ⟪u, M.toEuclideanLin u⟫_ℂ = z⁻¹ * (z * ⟪u, M.toEuclideanLin u⟫_ℂ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
      _ = z⁻¹ := by rw [hprod, mul_one]
  rw [hM_mem, hM_range, ← one_div_one_div γ, ← one_div_one_div δ]
  refine ⟨fun ⟨hz, t, ht, htz⟩ ↦ ?_, fun ⟨r, hr, hzr⟩ ↦ ?_⟩
  · have hzr : z = ((t⁻¹ : ℝ) : ℂ) := by rw [← inv_inv z, ← htz, Complex.ofReal_inv]
    have htr : t⁻¹ ≠ 0 ∧ (t⁻¹)⁻¹ ∈ Set.Icc (1 / α) (1 / β) := by
      refine ⟨inv_ne_zero fun ht0 ↦ ?_, by rwa [inv_inv]⟩
      rw [ht0, Complex.ofReal_zero] at htz; exact inv_ne_zero hz htz.symm
    exact ⟨t⁻¹, (inv_mem_Icc_iff_not_mem_Ioo hα_neg hβ_pos).mp htr, hzr.symm⟩
  · subst hzr; obtain ⟨hr0, hinv⟩ := (inv_mem_Icc_iff_not_mem_Ioo hα_neg hβ_pos).mpr hr
    exact ⟨Complex.ofReal_ne_zero.mpr hr0, r⁻¹, hinv, Complex.ofReal_inv r⟩

private lemma isIndefinite_neg_iff {ι : Type*} {A : Matrix ι ι ℂ} :
    IsIndefinite (-A) ↔ IsIndefinite A := by
  rw [isIndefinite_iff, isIndefinite_iff, neg_neg]
  exact ⟨fun ⟨hH, h1, h2⟩ ↦ ⟨neg_neg A ▸ hH.neg, h2, h1⟩, fun ⟨hH, h1, h2⟩ ↦ ⟨hH.neg, h2, h1⟩⟩

/-- **Case (c) of the Hermitian pencil classification**: if `A = Matrix.signBlockDiag n m k` is
indefinite and `B = hermitianBlockDiag a b c` is positive or negative definite, then
`0 ∉ W(A z - B)` and `W(A z - B) = ℝ \ (α, β)` with `α < 0 < β` determined by `[1 / α, 1 / β]` as
the numerical range of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹` (when `B.PosDef`) or
`(CFC.sqrt (-B))⁻¹ * (-A) * (CFC.sqrt (-B))⁻¹` (when `(-B).PosDef`). -/
theorem improvedLiRodman_case_c {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hA : IsIndefinite (Matrix.signBlockDiag n m k))
    (hB : (hermitianBlockDiag a b c).PosDef ∨ (-hermitianBlockDiag a b c).PosDef) :
    let A := Matrix.signBlockDiag n m k; let B := hermitianBlockDiag a b c
    let W := pencilNumericalRange A (-B)
    (0 : ℂ) ∉ W ∧
      (B.PosDef → ∃ α β : ℝ, α < 0 ∧ 0 < β ∧
        ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).numericalRange =
          Complex.ofReal '' Set.Icc (1 / α) (1 / β) ∧
        W = Complex.ofReal '' (Set.univ \ Set.Ioo α β)) ∧
      ((-B).PosDef → ∃ α β : ℝ, α < 0 ∧ 0 < β ∧
        ((CFC.sqrt (-B))⁻¹ * (-A) * (CFC.sqrt (-B))⁻¹).numericalRange =
          Complex.ofReal '' Set.Icc (1 / α) (1 / β) ∧
        W = Complex.ofReal '' (Set.univ \ Set.Ioo α β)) := by
  dsimp only
  have h0 : (0 : ℂ) ∉ pencilNumericalRange (Matrix.signBlockDiag n m k)
      (-hermitianBlockDiag a b c) := hB.elim (fun h ↦ (indefinite_posDef_sqrt_range hA h).1)
    fun h ↦ by
      rw [← pencilNumericalRange_neg_neg]
      exact (indefinite_posDef_sqrt_range (isIndefinite_neg_iff.mpr hA) h).1
  refine ⟨h0, fun hBp ↦ (indefinite_posDef_sqrt_range hA hBp).2, fun hBn ↦ ?_⟩
  obtain ⟨α, β, hα, hβ, hR, hW⟩ :=
    (indefinite_posDef_sqrt_range (isIndefinite_neg_iff.mpr hA) hBn).2
  rw [pencilNumericalRange_neg_neg] at hW; exact ⟨α, β, hα, hβ, hR, hW⟩

/-- **Case (d) of the Hermitian pencil classification**: if `A = Matrix.signBlockDiag n m k` is
indefinite, `B = hermitianBlockDiag a b c` is singular semidefinite, and `A, B` share no common
nonzero isotropic vector, then `0 ∈ W(A z - B)`, `W(A z - B)` satisfies both reciprocal pencil
formulas, and `W(A z - B) = (-∞, α] ∪ [β, ∞)` for some `α < β`. -/
theorem improvedLiRodman_case_d {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hA : IsIndefinite (Matrix.signBlockDiag n m k))
    (hB_semi : IsSemidefinite (hermitianBlockDiag a b c))
    (hB_sing : ¬ IsUnit (hermitianBlockDiag a b c))
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c]) :
    let A := Matrix.signBlockDiag n m k; let B := hermitianBlockDiag a b c
    let W := pencilNumericalRange A (-B)
    IsSemidefinite B ∧ ¬ IsUnit B ∧ (0 : ℂ) ∈ W ∧
      W = {z⁻¹ | z ∈ {z ∈ pencilNumericalRange B (-A) | z ≠ 0}} ∪ {0} ∧
      W = {z⁻¹ | z ∈ {z ∈ pencilNumericalRange (-B) (-(-A)) | z ≠ 0}} ∪ {0} ∧
      ∃ α β : ℝ, α < β ∧ W = Complex.ofReal '' (Set.Iic α ∪ Set.Ici β) := by
  dsimp only; obtain ⟨hn, hm⟩ := isIndefinite_signBlockDiag_iff.mp hA
  have hnn : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hnm : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let A := Matrix.signBlockDiag n m k; let B := hermitianBlockDiag a b c
  have h0_mem : (0 : ℂ) ∈ pencilNumericalRange A (-B) := by
    have hnot_all := mt (isUnit_diagonal_ofReal_iff (Sum.elim a (Sum.elim b c))).mpr
      (hermitianBlockDiag_def a b c ▸ hB_sing)
    push Not at hnot_all; obtain ⟨idx, hidx⟩ := hnot_all
    refine mem_pencilNumericalRange_iff.mpr ⟨EuclideanSpace.single idx 1, by simp, ?_⟩
    change ⟪EuclideanSpace.single idx 1,
      (0 • A + -hermitianBlockDiag a b c).toEuclideanLin (EuclideanSpace.single idx 1)⟫_ℂ = 0
    rw [zero_smul, zero_add, map_neg, LinearMap.neg_apply, inner_neg_right, neg_eq_zero,
      hermitianBlockDiag_def, inner_diagonal_ofReal,
      Finset.sum_eq_single idx (fun j _ hj ↦ by simp [hj]) (by simp), hidx, zero_mul,
      Complex.ofReal_zero]
  have hrecip_elem (z : ℂ) (hz : z ≠ 0) :
      z ∈ pencilNumericalRange A (-B) ↔ z⁻¹ ∈ pencilNumericalRange B (-A) := by
    rw [mem_pencilNumericalRange_iff, mem_pencilNumericalRange_iff]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, inner_add_right, inner_smul_right, inner_neg_right]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc z⁻¹ * ⟪x, B.toEuclideanLin x⟫_ℂ + -⟪x, A.toEuclideanLin x⟫_ℂ =
          -z⁻¹ * (z * ⟪x, A.toEuclideanLin x⟫_ℂ + -⟪x, B.toEuclideanLin x⟫_ℂ) := by
            field_simp [hz]; ring
        _ = 0 := by rw [h, mul_zero]
    · calc z * ⟪x, A.toEuclideanLin x⟫_ℂ + -⟪x, B.toEuclideanLin x⟫_ℂ =
          -z * (z⁻¹ * ⟪x, B.toEuclideanLin x⟫_ℂ + -⟪x, A.toEuclideanLin x⟫_ℂ) := by
            field_simp [hz]; ring
        _ = 0 := by rw [h, mul_zero]
  have hrecip₁ : pencilNumericalRange A (-B) =
      {z⁻¹ | z ∈ {z ∈ pencilNumericalRange B (-A) | z ≠ 0}} ∪ {0} := by
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    by_cases hz : z = 0
    · subst hz; simp [h0_mem]
    · simp only [hz, or_false]
      exact ⟨fun h ↦ ⟨z⁻¹, ⟨(hrecip_elem z hz).mp h, inv_ne_zero hz⟩, inv_inv z⟩,
        fun ⟨w, ⟨hw, hw_ne⟩, hzw⟩ ↦
          hzw ▸ (hrecip_elem w⁻¹ (inv_ne_zero hw_ne)).mpr (by rwa [inv_inv])⟩
  have hrecip₂ : pencilNumericalRange A (-B) =
      {z⁻¹ | z ∈ {z ∈ pencilNumericalRange (-B) (-(-A)) | z ≠ 0}} ∪ {0} := by
    rwa [pencilNumericalRange_neg_neg]
  obtain ⟨hαβ, hW_eq⟩ := pencilNumericalRange_signBlockDiag_of_pos_pos hiso
  have huniv_diff (α β : ℝ) : Set.univ \ Set.Ioo α β = Set.Iic α ∪ Set.Ici β := by
    ext r; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_Ioo, true_and, Set.mem_union,
      Set.mem_Iic, Set.mem_Ici, not_and_or, not_lt]
  exact ⟨hB_semi, hB_sing, h0_mem, hrecip₁, hrecip₂, _, _, hαβ, by rwa [huniv_diff] at hW_eq⟩

/-- **Case (e) of the Hermitian pencil classification (repaired)**: if
`A = Matrix.signBlockDiag n m k` and `B = hermitianBlockDiag a b c` are both indefinite without a
common nonzero isotropic vector, then for `W(B₁) = [α₁, β₁]` (`α₁ ≤ β₁`) and `W(B₂) = [α₂, β₂]`
(`α₂ ≤ β₂`), setting `(α, β) = (-α₂, α₁)` if `0 < α₁ + α₂` and `(α, β) = (β₁, -β₂)` otherwise
yields `α < β` and `W(A z - B) = ℝ \ (α, β)`. -/
theorem improvedLiRodman_case_e {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hA : IsIndefinite (Matrix.signBlockDiag n m k))
    (hB : IsIndefinite (hermitianBlockDiag a b c))
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c]) :
    let A := Matrix.signBlockDiag n m k; let B₁ := Matrix.diagonal (Complex.ofReal ∘ a)
    let B₂ := Matrix.diagonal (Complex.ofReal ∘ b); let B := hermitianBlockDiag a b c
    let W := pencilNumericalRange A (-B)
    IsIndefinite B ∧
      (∃ α₁ β₁ α₂ β₂ : ℝ, α₁ ≤ β₁ ∧ B₁.numericalRange = Complex.ofReal '' Set.Icc α₁ β₁ ∧
        α₂ ≤ β₂ ∧ B₂.numericalRange = Complex.ofReal '' Set.Icc α₂ β₂) ∧
      ∀ α₁ β₁ α₂ β₂ : ℝ, α₁ ≤ β₁ → B₁.numericalRange = Complex.ofReal '' Set.Icc α₁ β₁ →
        α₂ ≤ β₂ → B₂.numericalRange = Complex.ofReal '' Set.Icc α₂ β₂ →
        let α := if 0 < α₁ + α₂ then -α₂ else β₁; let β := if 0 < α₁ + α₂ then α₁ else -β₂
        α < β ∧ W = Complex.ofReal '' (Set.univ \ Set.Ioo α β) := by
  dsimp only; obtain ⟨hn, hm⟩ := isIndefinite_signBlockDiag_iff.mp hA
  have hnn : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hnm : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨hB, ⟨Finset.univ.inf' Finset.univ_nonempty a, Finset.univ.sup' Finset.univ_nonempty a,
      Finset.univ.inf' Finset.univ_nonempty b, Finset.univ.sup' Finset.univ_nonempty b,
      (Finset.inf'_le a (Finset.mem_univ ⟨0, hn⟩)).trans
        (Finset.le_sup' a (Finset.mem_univ ⟨0, hn⟩)), numericalRange_diagonal_ofReal a,
      (Finset.inf'_le b (Finset.mem_univ ⟨0, hm⟩)).trans
        (Finset.le_sup' b (Finset.mem_univ ⟨0, hm⟩)), numericalRange_diagonal_ofReal b⟩,
    fun α₁ β₁ α₂ β₂ h₁ hB₁ h₂ hB₂ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (numericalRange_diagonal_ofReal_eq_image_Icc_iff a h₁).mp hB₁
  obtain ⟨rfl, rfl⟩ := (numericalRange_diagonal_ofReal_eq_image_Icc_iff b h₂).mp hB₂
  exact pencilNumericalRange_signBlockDiag_of_pos_pos hiso

private lemma diag_Icc_singleton_of_const {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) (v : ℝ) (hd : ∀ i, d i = v) :
    (Matrix.diagonal (Complex.ofReal ∘ d)).numericalRange = Complex.ofReal '' Set.Icc v v := by
  rw [numericalRange_diagonal_ofReal_eq_image_Icc_iff d le_rfl]
  exact ⟨(inf_eq_of_const d v hd).1.symm, (inf_eq_of_const d v hd).2.symm⟩

/-- **Erratum counterexample (spurious `0 < k ∨` in Case (e))**: on `(n, m, k) = (2, 1, 1)` with
`a = ![1, 1]`, `b = ![-3]`, and `c = ![-1]`, all hypotheses (`0 < 2`, `1 ≤ 2`, no common nonzero
isotropic vector, `A` and `B` both indefinite) hold with `W(B₁) = [1, 1]` and `W(B₂) = [-3, -3]`,
and `0 < 1 ∨ 0 < 1 + (-3)` holds, yet `¬ (-(-3) < 1)`,
`W(A z - B) = ℝ \ (1, 3)`, and `W(A z - B) ≠ ℝ \ (-(-3), 1)`. -/
theorem erratum_improvedLiRodman_case_e_k_pos_counterexample :
    let a : Fin 2 → ℝ := ![1, 1]; let b : Fin 1 → ℝ := ![-3]; let c : Fin 1 → ℝ := ![-1]
    0 < (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
      ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag 2 1 1, hermitianBlockDiag a b c] ∧
      IsIndefinite (Matrix.signBlockDiag 2 1 1) ∧ IsIndefinite (hermitianBlockDiag a b c) ∧
      (Matrix.diagonal (Complex.ofReal ∘ a)).numericalRange = Complex.ofReal '' Set.Icc 1 1 ∧
      (Matrix.diagonal (Complex.ofReal ∘ b)).numericalRange = Complex.ofReal '' Set.Icc (-3) (-3) ∧
      (0 < (1 : ℕ) ∨ 0 < (1 : ℝ) + (-3)) ∧ ¬ (-(-3 : ℝ) < 1) ∧
      pencilNumericalRange (Matrix.signBlockDiag 2 1 1) (-hermitianBlockDiag a b c) =
        Complex.ofReal '' (Set.univ \ Set.Ioo 1 3) ∧
      pencilNumericalRange (Matrix.signBlockDiag 2 1 1) (-hermitianBlockDiag a b c) ≠
        Complex.ofReal '' (Set.univ \ Set.Ioo (-(-3 : ℝ)) 1) := by
  dsimp only; let a : Fin 2 → ℝ := ![1, 1]; let b : Fin 1 → ℝ := ![-3]; let c : Fin 1 → ℝ := ![-1]
  have hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag 2 1 1, hermitianBlockDiag a b c] := by
    rw [hasCommonIsotropicVec_pair_iff]; rintro ⟨v, hv, hA, hB⟩
    rw [inner_signBlockDiag, Complex.ofReal_eq_zero, sub_eq_zero] at hA
    rw [inner_hermitianBlockDiag, Complex.ofReal_eq_zero] at hB
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, a, b, c, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hA hB
    have hv_sq := EuclideanSpace.norm_sq_eq v
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hv_sq
    simp only [Fin.sum_univ_two, Fin.sum_univ_one] at hv_sq
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hv), sq_nonneg ‖v (Sum.inl 0)‖,
      sq_nonneg ‖v (Sum.inl 1)‖, sq_nonneg ‖v (Sum.inr (Sum.inl 0))‖,
      sq_nonneg ‖v (Sum.inr (Sum.inr 0))‖]
  have hA_indef : IsIndefinite (Matrix.signBlockDiag 2 1 1) :=
    isIndefinite_signBlockDiag_iff.mpr ⟨by decide, by decide⟩
  have hB_indef : IsIndefinite (hermitianBlockDiag a b c) := by
    rw [isIndefinite_iff, and_iff_right (isHermitian_hermitianBlockDiag a b c),
      hermitianBlockDiag_def, posSemidef_diagonal_ofReal_iff, neg_diagonal_ofReal,
      posSemidef_diagonal_ofReal_iff]
    exact ⟨fun h ↦ by have h1 := h (Sum.inr (Sum.inl 0)); dsimp [b] at h1; linarith,
      fun h ↦ by have h1 := h (Sum.inl 0); dsimp [a] at h1; linarith⟩
  have hB₁_range := diag_Icc_singleton_of_const a 1 fun i ↦ by fin_cases i <;> simp [a]
  have hB₂_range := diag_Icc_singleton_of_const b (-3) fun i ↦ by fin_cases i; simp [b]
  have hcase_e := (improvedLiRodman_case_e hA_indef hB_indef hiso).2.2
    1 1 (-3) (-3) le_rfl hB₁_range le_rfl hB₂_range
  have hnot_pos : ¬ (0 : ℝ) < 1 + (-3) := by norm_num
  simp only [hnot_pos, ↓reduceIte, neg_neg] at hcase_e
  have hne_wrong :
      pencilNumericalRange (Matrix.signBlockDiag 2 1 1) (-hermitianBlockDiag a b c) ≠
        Complex.ofReal '' (Set.univ \ Set.Ioo (-(-3 : ℝ)) 1) := by
    intro hEq
    have h2_mem : (2 : ℂ) ∈ Complex.ofReal '' (Set.univ \ Set.Ioo (-(-3 : ℝ)) 1) :=
      ⟨2, ⟨trivial, fun h ↦ by linarith [h.1, h.2]⟩, rfl⟩
    rw [← hEq, hcase_e.2] at h2_mem
    obtain ⟨r, hr, hr2⟩ := h2_mem; obtain rfl : r = 2 := Complex.ofReal_injective hr2
    exact hr.2 ⟨by norm_num, by norm_num⟩
  exact ⟨by decide, by decide, hiso, hA_indef, hB_indef, hB₁_range, hB₂_range,
    Or.inl (by decide), by norm_num, hcase_e.2, hne_wrong⟩

private lemma improvedLiRodman_unique_regime {n m k : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ) :
    let A := Matrix.signBlockDiag n m k; let B := hermitianBlockDiag a b c
    ∃! idx : Fin 5,
      ![A.PosDef, A.PosSemidef ∧ ¬ IsUnit A, IsIndefinite A ∧ (B.PosDef ∨ (-B).PosDef),
        IsIndefinite A ∧ IsSemidefinite B ∧ ¬ IsUnit B, IsIndefinite A ∧ IsIndefinite B] idx := by
  dsimp only; let A := Matrix.signBlockDiag n m k; let B := hermitianBlockDiag a b c
  have hB_semi_unit : (B.PosDef ∨ (-B).PosDef) ↔ IsSemidefinite B ∧ IsUnit B := by
    simp only [B, hermitianBlockDiag_def]
    rw [isSemidefinite_iff, posDef_diagonal_ofReal_iff, posSemidef_diagonal_ofReal_iff,
      neg_diagonal_ofReal, posDef_diagonal_ofReal_iff, posSemidef_diagonal_ofReal_iff,
      isUnit_diagonal_ofReal_iff]
    refine ⟨fun h ↦ h.elim (fun hp ↦ ⟨Or.inl fun i ↦ (hp i).le, fun i ↦ (hp i).ne'⟩)
        (fun hn' ↦ ⟨Or.inr fun i ↦ (hn' i).le, fun i ↦ by linarith [hn' i]⟩),
      fun ⟨hsemi, hunit⟩ ↦ hsemi.elim
        (fun hp ↦ Or.inl fun i ↦ lt_of_le_of_ne (hp i) (hunit i).symm)
        (fun hn' ↦ Or.inr fun i ↦ lt_of_le_of_ne (hn' i) fun h0 ↦ hunit i (by linarith))⟩
  have hB_indef : IsIndefinite B ↔ ¬ IsSemidefinite B := by
    rw [isIndefinite_iff, isSemidefinite_iff, not_or,
      and_iff_right (isHermitian_hermitianBlockDiag a b c)]
  have hA_pd : A.PosDef → A.PosSemidef ∧ IsUnit A := fun h ↦
    ⟨posSemidef_signBlockDiag_iff.mpr (posDef_signBlockDiag_iff.mp h).1,
      isUnit_signBlockDiag_iff.mpr (posDef_signBlockDiag_iff.mp h).2⟩
  have hA_indef : IsIndefinite A ↔ ¬ A.PosSemidef := by
    rw [isIndefinite_signBlockDiag_iff, posSemidef_signBlockDiag_iff, and_iff_right hn,
      Nat.pos_iff_ne_zero]
  by_cases hA_psd : A.PosSemidef
  · by_cases hA_u : IsUnit A
    · refine ⟨0, posDef_signBlockDiag_iff.mpr ⟨posSemidef_signBlockDiag_iff.mp hA_psd,
          isUnit_signBlockDiag_iff.mp hA_u⟩, fun idx hidx ↦ ?_⟩
      match idx with
      | 0 => rfl | 1 => exact (hidx.2 hA_u).elim
      | 2 | 3 | 4 => exact ((hA_indef.mp hidx.1) hA_psd).elim
    · refine ⟨1, ⟨hA_psd, hA_u⟩, fun idx hidx ↦ ?_⟩
      match idx with
      | 0 => exact (hA_u (hA_pd hidx).2).elim | 1 => rfl
      | 2 | 3 | 4 => exact ((hA_indef.mp hidx.1) hA_psd).elim
  · have hA_ind : IsIndefinite A := hA_indef.mpr hA_psd
    by_cases hB_semi : IsSemidefinite B
    · by_cases hB_u : IsUnit B
      · refine ⟨2, ⟨hA_ind, hB_semi_unit.mpr ⟨hB_semi, hB_u⟩⟩, fun idx hidx ↦ ?_⟩
        match idx with
        | 0 => exact (hA_psd (hA_pd hidx).1).elim | 1 => exact (hA_psd hidx.1).elim | 2 => rfl
        | 3 => exact (hidx.2.2 hB_u).elim | 4 => exact ((hB_indef.mp hidx.2) hB_semi).elim
      · refine ⟨3, ⟨hA_ind, hB_semi, hB_u⟩, fun idx hidx ↦ ?_⟩
        match idx with
        | 0 => exact (hA_psd (hA_pd hidx).1).elim | 1 => exact (hA_psd hidx.1).elim | 3 => rfl
        | 2 => exact (hB_u (hB_semi_unit.mp hidx.2).2).elim
        | 4 => exact ((hB_indef.mp hidx.2) hB_semi).elim
    · refine ⟨4, ⟨hA_ind, hB_indef.mpr hB_semi⟩, fun idx hidx ↦ ?_⟩
      match idx with
      | 0 => exact (hA_psd (hA_pd hidx).1).elim | 1 => exact (hA_psd hidx.1).elim | 4 => rfl
      | 2 => exact (hB_semi (hB_semi_unit.mp hidx.2).1).elim | 3 => exact (hB_semi hidx.2.1).elim

/-- **Complete five-case classification of Hermitian block-diagonal pencils (repaired)**:
for a nonzero leading sign-block matrix `A = Matrix.signBlockDiag n m k ≠ 0` with `m ≤ n` and
`B = hermitianBlockDiag a b c` sharing no common nonzero isotropic vector, **exactly one** of the
five regimes `(a)`–`(e)` holds, with all corresponding characterizations of `W(A z - B)`. -/
theorem improvedLiRodman {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hA : Matrix.signBlockDiag n m k ≠ 0) (hnm : m ≤ n)
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c]) :
    let A := Matrix.signBlockDiag n m k; let B₁ := Matrix.diagonal (Complex.ofReal ∘ a)
    let B₂ := Matrix.diagonal (Complex.ofReal ∘ b); let B₃ := Matrix.diagonal (Complex.ofReal ∘ c)
    let B := hermitianBlockDiag a b c; let W := pencilNumericalRange A (-B)
    (∃! idx : Fin 5,
      ![A.PosDef, A.PosSemidef ∧ ¬ IsUnit A, IsIndefinite A ∧ (B.PosDef ∨ (-B).PosDef),
        IsIndefinite A ∧ IsSemidefinite B ∧ ¬ IsUnit B, IsIndefinite A ∧ IsIndefinite B] idx) ∧
    ∃! idx : Fin 5,
      ![A.PosDef ∧ (m = 0 ∧ k = 0) ∧ A = 1 ∧ W = B.numericalRange ∧
          ((∃ z : ℂ, W = {z}) ↔ ∃ c₀ : ℂ, B = c₀ • 1) ∧
          ((∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ W = Complex.ofReal '' Set.Icc α β) ↔ B.PosDef) ∧
          ((∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ W = Complex.ofReal '' Set.Icc α β) ↔ B.PosSemidef),
        (A.PosSemidef ∧ ¬ IsUnit A) ∧ (m = 0 ∧ 0 < k) ∧ (B₃.PosDef ∨ (-B₃).PosDef) ∧
          (∃ α β : ℝ, α ≤ β ∧ B₁.numericalRange = Complex.ofReal '' Set.Icc α β) ∧
          ∀ α β : ℝ, α ≤ β → B₁.numericalRange = Complex.ofReal '' Set.Icc α β →
            (B₃.PosDef → W = Complex.ofReal '' Set.Ici α) ∧
              ((-B₃).PosDef → W = Complex.ofReal '' Set.Iic β),
        (IsIndefinite A ∧ (B.PosDef ∨ (-B).PosDef)) ∧ (0 : ℂ) ∉ W ∧
          (B.PosDef → ∃ α β : ℝ, α < 0 ∧ 0 < β ∧
            ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).numericalRange =
              Complex.ofReal '' Set.Icc (1 / α) (1 / β) ∧
            W = Complex.ofReal '' (Set.univ \ Set.Ioo α β)) ∧
          ((-B).PosDef → ∃ α β : ℝ, α < 0 ∧ 0 < β ∧
            ((CFC.sqrt (-B))⁻¹ * (-A) * (CFC.sqrt (-B))⁻¹).numericalRange =
              Complex.ofReal '' Set.Icc (1 / α) (1 / β) ∧
            W = Complex.ofReal '' (Set.univ \ Set.Ioo α β)),
        (IsIndefinite A ∧ IsSemidefinite B ∧ ¬ IsUnit B) ∧ (0 : ℂ) ∈ W ∧
          W = {z⁻¹ | z ∈ {z ∈ pencilNumericalRange B (-A) | z ≠ 0}} ∪ {0} ∧
          W = {z⁻¹ | z ∈ {z ∈ pencilNumericalRange (-B) (-(-A)) | z ≠ 0}} ∪ {0} ∧
          ∃ α β : ℝ, α < β ∧ W = Complex.ofReal '' (Set.Iic α ∪ Set.Ici β),
        (IsIndefinite A ∧ IsIndefinite B) ∧
          (∃ α₁ β₁ α₂ β₂ : ℝ, α₁ ≤ β₁ ∧ B₁.numericalRange = Complex.ofReal '' Set.Icc α₁ β₁ ∧
            α₂ ≤ β₂ ∧ B₂.numericalRange = Complex.ofReal '' Set.Icc α₂ β₂) ∧
          ∀ α₁ β₁ α₂ β₂ : ℝ, α₁ ≤ β₁ → B₁.numericalRange = Complex.ofReal '' Set.Icc α₁ β₁ →
            α₂ ≤ β₂ → B₂.numericalRange = Complex.ofReal '' Set.Icc α₂ β₂ →
            let α := if 0 < α₁ + α₂ then -α₂ else β₁; let β := if 0 < α₁ + α₂ then α₁ else -β₂
            α < β ∧ W = Complex.ofReal '' (Set.univ \ Set.Ioo α β)] idx := by
  dsimp only; have hn : 0 < n := (signBlockDiag_ne_zero_iff_of_le hnm).mp hA
  have hex_cond := improvedLiRodman_unique_regime hn a b c
  refine ⟨hex_cond, ?_⟩; obtain ⟨idx₀, hidx₀, huniq⟩ := hex_cond
  refine ⟨idx₀, ?_, fun idx hidx ↦ huniq idx (by fin_cases idx <;> exact hidx.1)⟩
  match idx₀, hidx₀ with
  | 0, h => exact ⟨h, improvedLiRodman_case_a hn h⟩
  | 1, h => exact ⟨h, improvedLiRodman_case_b hn h.1 h.2 hiso⟩
  | 2, h => exact ⟨h, improvedLiRodman_case_c h.1 h.2⟩
  | 3, h =>
    obtain ⟨_, _, h0, r1, r2, hx⟩ := improvedLiRodman_case_d h.1 h.2.1 h.2.2 hiso
    exact ⟨h, h0, r1, r2, hx⟩
  | 4, h => obtain ⟨_, hx, hall⟩ := improvedLiRodman_case_e h.1 h.2 hiso; exact ⟨h, hx, hall⟩

end ImprovedLiRodman

/-! ### General Basis-Free Hermitian Pencil Classification and Non-Vacuity Witness -/

section GeneralClassification

/-- **Basis-free classification of Hermitian linear pencils**: for any nonzero Hermitian
`A : Matrix ι ι ℂ` and Hermitian `B : Matrix ι ι ℂ` without a common nonzero isotropic vector,
`pencilNumericalRange A (-B)` is a nonempty proper subset of `Set.range Complex.ofReal` equal to
a closed segment `[α, β]`, a closed ray `[α, ∞)` or `(-∞, β]`, or a punctured line `ℝ \ (α, β)`
(`α < β`). -/
theorem hermitian_pencilNumericalRange_classification
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA_ne : A ≠ 0)
    (hiso : ¬ HasCommonIsotropicVec ![A, B]) : let W := pencilNumericalRange A (-B)
    W.Nonempty ∧ W ⊆ Set.range Complex.ofReal ∧ W ≠ Set.range Complex.ofReal ∧
      ((∃ α β : ℝ, α ≤ β ∧ W = Complex.ofReal '' Set.Icc α β) ∨
        (∃ α : ℝ, W = Complex.ofReal '' Set.Ici α) ∨
        (∃ β : ℝ, W = Complex.ofReal '' Set.Iic β) ∨
        (∃ α β : ℝ, α < β ∧ W = Complex.ofReal '' (Set.univ \ Set.Ioo α β))) := by
  dsimp only
  obtain ⟨s, n, m, k, e, X, a, b, c, -, hnm, hA_pos, -, -, -, hiso', hW_eq⟩ :=
    exists_sign_congruence_signBlockDiag_and_hermitianBlockDiag hA hB hiso
  have hn : 0 < n := hA_pos.mp hA_ne; obtain ⟨-, idx, hidx, -⟩ :=
    improvedLiRodman ((signBlockDiag_ne_zero_iff_of_le hnm).mpr hn) hnm hiso'
  have hshape : (∃ α β : ℝ, α ≤ β ∧ pencilNumericalRange A (-B) = Complex.ofReal '' Set.Icc α β) ∨
      (∃ α : ℝ, pencilNumericalRange A (-B) = Complex.ofReal '' Set.Ici α) ∨
      (∃ β : ℝ, pencilNumericalRange A (-B) = Complex.ofReal '' Set.Iic β) ∨
      (∃ α β : ℝ, α < β ∧
        pencilNumericalRange A (-B) = Complex.ofReal '' (Set.univ \ Set.Ioo α β)) := by
    rw [hW_eq]; fin_cases idx
    · have hne_sum : Nonempty (Fin n ⊕ Fin m ⊕ Fin k) := ⟨Sum.inl ⟨0, hn⟩⟩
      let d := Sum.elim a (Sum.elim b c); refine Or.inl ⟨Finset.univ.inf' Finset.univ_nonempty d,
        Finset.univ.sup' Finset.univ_nonempty d,
        (Finset.inf'_le d (Finset.mem_univ (Sum.inl ⟨0, hn⟩))).trans
          (Finset.le_sup' d (Finset.mem_univ (Sum.inl ⟨0, hn⟩))), ?_⟩
      rw [hidx.2.2.2.1, hermitianBlockDiag_def, numericalRange_diagonal_ofReal]
    · obtain ⟨_, _, hB₃, ⟨α, β, hαβ, hB₁⟩, hall⟩ := hidx
      exact hB₃.elim (fun hp ↦ Or.inr (Or.inl ⟨α, (hall α β hαβ hB₁).1 hp⟩))
        fun hn' ↦ Or.inr (Or.inr (Or.inl ⟨β, (hall α β hαβ hB₁).2 hn'⟩))
    · obtain ⟨⟨_, hB_def⟩, _, hp, hn'⟩ := hidx; rcases hB_def with hBp | hBn
      · obtain ⟨α, β, hα, hβ, -, hW⟩ := hp hBp
        exact Or.inr (Or.inr (Or.inr ⟨α, β, hα.trans hβ, hW⟩))
      · obtain ⟨α, β, hα, hβ, -, hW⟩ := hn' hBn
        exact Or.inr (Or.inr (Or.inr ⟨α, β, hα.trans hβ, hW⟩))
    · obtain ⟨_, _, -, -, α, β, hαβ, hW⟩ := hidx
      have huniv : Set.Iic α ∪ Set.Ici β = Set.univ \ Set.Ioo α β := by
        ext r; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_Ioo, true_and, Set.mem_union,
          Set.mem_Iic, Set.mem_Ici, not_and_or, not_lt]
      exact Or.inr (Or.inr (Or.inr ⟨α, β, hαβ, by rwa [huniv] at hW⟩))
    · obtain ⟨_, ⟨α₁, β₁, α₂, β₂, h₁, hB₁, h₂, hB₂⟩, hall⟩ := hidx
      obtain ⟨hlt, hW⟩ := hall α₁ β₁ α₂ β₂ h₁ hB₁ h₂ hB₂
      exact Or.inr (Or.inr (Or.inr ⟨_, _, hlt, hW⟩))
  refine ⟨?_, ?_, ?_, hshape⟩
  · rcases hshape with ⟨α, β, hαβ, hW⟩ | ⟨α, hW⟩ | ⟨β, hW⟩ | ⟨α, β, _, hW⟩ <;> rw [hW]
    · exact ⟨(α : ℂ), α, ⟨le_rfl, hαβ⟩, rfl⟩
    · exact ⟨(α : ℂ), α, le_rfl, rfl⟩
    · exact ⟨(β : ℂ), β, le_rfl, rfl⟩
    · exact ⟨(α : ℂ), α, ⟨trivial, fun h ↦ lt_irrefl α h.1⟩, rfl⟩
  · rcases hshape with ⟨α, β, _, hW⟩ | ⟨α, hW⟩ | ⟨β, hW⟩ | ⟨α, β, _, hW⟩ <;>
      · rw [hW]; exact Set.image_subset_range _ _
  · intro hEq; rcases hshape with ⟨α, β, _, hW⟩ | ⟨α, hW⟩ | ⟨β, hW⟩ | ⟨α, β, hαβ, hW⟩
    · obtain ⟨r, hr, hrr⟩ := show ((β + 1 : ℝ) : ℂ) ∈ Complex.ofReal '' Set.Icc α β by
        rw [← hW, hEq]; exact ⟨β + 1, rfl⟩
      linarith [Complex.ofReal_injective hrr, hr.2]
    · obtain ⟨r, hr, hrr⟩ := show ((α - 1 : ℝ) : ℂ) ∈ Complex.ofReal '' Set.Ici α by
        rw [← hW, hEq]; exact ⟨α - 1, rfl⟩
      linarith [Complex.ofReal_injective hrr, Set.mem_Ici.mp hr]
    · obtain ⟨r, hr, hrr⟩ := show ((β + 1 : ℝ) : ℂ) ∈ Complex.ofReal '' Set.Iic β by
        rw [← hW, hEq]; exact ⟨β + 1, rfl⟩
      linarith [Complex.ofReal_injective hrr, Set.mem_Iic.mp hr]
    · obtain ⟨r, hr, hrr⟩ := show (((α + β) / 2 : ℝ) : ℂ) ∈
          Complex.ofReal '' (Set.univ \ Set.Ioo α β) by rw [← hW, hEq]; exact ⟨(α + β) / 2, rfl⟩
      have heq := Complex.ofReal_injective hrr; exact hr.2 ⟨by linarith, by linarith⟩

/-- For any Hermitian matrices `A, B : Matrix ι ι ℂ` without a common nonzero isotropic vector,
`pencilNumericalRange A B` does not contain `Set.range Complex.ofReal`. -/
theorem not_range_ofReal_subset_pencilNumericalRange_of_isHermitian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hiso : ¬ HasCommonIsotropicVec ![A, B]) :
    ¬ (Set.range Complex.ofReal ⊆ pencilNumericalRange A B) := by
  by_cases hA0 : A = 0
  · subst hA0; intro hsub
    obtain ⟨v, hv, hv0⟩ := mem_pencilNumericalRange_iff.mp (hsub ⟨0, Complex.ofReal_zero⟩)
    simp only [smul_zero, zero_add] at hv0
    exact hiso (hasCommonIsotropicVec_pair_iff.mpr ⟨v, hv, by simp, hv0⟩)
  · intro hsub; obtain ⟨-, hsub_le, hne, -⟩ := hermitian_pencilNumericalRange_classification
      hA hB.neg hA0 (not_hasCommonIsotropicVec_neg_right hiso)
    rw [neg_neg] at hsub_le hne; exact hne (Set.Subset.antisymm hsub_le hsub)

/-- Contrapositive form deduced from the Hermitian pencil classification: if
`A, B : Matrix ι ι ℂ` are Hermitian and `Set.range Complex.ofReal ⊆ pencilNumericalRange A B`,
then `A` and `B` have a common nonzero isotropic vector. -/
theorem hasCommonIsotropicVec_of_range_ofReal_subset_via_classification
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsub : Set.range Complex.ofReal ⊆ pencilNumericalRange A B) :
    HasCommonIsotropicVec ![A, B] := by
  by_contra hiso; exact not_range_ofReal_subset_pencilNumericalRange_of_isHermitian hA hB hiso hsub

/-- **Intended-domain `Fin 4` non-vacuity witness**: there exist non-commuting indefinite
Hermitian `4 × 4` matrices `A, B : Matrix (Fin 4) (Fin 4) ℂ` (`A * B ≠ B * A`) sharing no common
nonzero isotropic vector such that `pencilNumericalRange A (-B)` is a nonempty proper subset of
`Set.range Complex.ofReal`. -/
theorem hermitian_indefinite_nonvacuity_fin_four :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A ∧ IsIndefinite A ∧ IsIndefinite B ∧
      ¬ HasCommonIsotropicVec ![A, B] ∧ (pencilNumericalRange A (-B)).Nonempty ∧
      pencilNumericalRange A (-B) ⊂ Set.range Complex.ofReal := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![4, 1, 0, 0], ![1, -1, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, -1]]
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![-1, Complex.I, 0, 0], ![-Complex.I, 4, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 4]]
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] at h00; norm_num at h00
  have hA_ne : A ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [A] at h00
  have hnot_psd {M : Matrix (Fin 4) (Fin 4) ℂ} (i : Fin 4) (hi : (M i i).re < 0) :
      ¬ M.PosSemidef := fun hM ↦ by
    have hnn := (posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mp hM).2
      (EuclideanSpace.single i 1)
    have hval : ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℂ (Fin 4)),
        M.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℂ = M i i := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Matrix.mulVec_single]
    rw [hval] at hnn; linarith
  have hiso : ¬ HasCommonIsotropicVec ![A, B] := by
    rw [hasCommonIsotropicVec_pair_iff]; rintro ⟨v, hv, hvA, hvB⟩
    have hsum : ⟪v, (A + B).toEuclideanLin v⟫_ℂ = 0 := by
      rw [map_add, LinearMap.add_apply, inner_add_right, hvA, hvB, add_zero]
    have hre := congrArg Complex.re hsum; have hexp : (⟪v, (A + B).toEuclideanLin v⟫_ℂ).re =
        2 * ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2) +
          ((v 0).re + (v 1).re - (v 1).im) ^ 2 + ((v 0).im + (v 1).re + (v 1).im) ^ 2 -
          ((v 1).re ^ 2 + (v 1).im ^ 2) +
          3 * ((v 2).re ^ 2 + (v 2).im ^ 2 + (v 3).re ^ 2 + (v 3).im ^ 2) := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, RCLike.inner_apply, A, B, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re,
        Complex.zero_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hexp, Complex.zero_re] at hre
    have hv_sq := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_four] at hv_sq
    have hnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [hnorm_sq] at hv_sq; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv),
      sq_nonneg ((v 0).re + (v 1).re - (v 1).im), sq_nonneg ((v 0).im + (v 1).re + (v 1).im),
      sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 2).re, sq_nonneg (v 2).im,
      sq_nonneg (v 3).re, sq_nonneg (v 3).im]
  obtain ⟨hne_W, hsub_W, hneq_W, -⟩ :=
    hermitian_pencilNumericalRange_classification hA hB hA_ne hiso
  exact ⟨A, B, hnc, isIndefinite_iff.mpr ⟨hA, hnot_psd 1 (by simp [A]), hnot_psd 0 (by simp [A])⟩,
    isIndefinite_iff.mpr ⟨hB, hnot_psd 0 (by simp [B]), hnot_psd 1 (by simp [B])⟩,
    hiso, hne_W, lt_of_le_of_ne hsub_W hneq_W⟩

end GeneralClassification

end Papers.arxiv_2205_05051
