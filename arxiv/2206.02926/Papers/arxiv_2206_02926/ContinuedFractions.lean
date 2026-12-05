module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graeme W. Milton, Mihai Putinar, "A theory
   of composites perspective on matrix valued Stieltjes functions", arXiv:2206.02926,
   https://arxiv.org/abs/2206.02926, DOI: https://doi.org/10.1016/j.exmath.2022.12.005. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02926.StieltjesCharacterization

/-!
# Naimark Compressed-Resolvent Realization & Scalar Continued Fractions (Section 4)

Formalizes the second half of Section 4 of Milton and Putinar (`arXiv:2206.02926`,
`RationalFunction11.tex`, lines 848–900):

* `exists_naimark_compressed_resolvent`: Naimark compressed-resolvent realization
  `f(z) = z [A + Kᴴ (S + z I)⁻¹ K]` (`lines 848–851`).
* `evalJFraction` & `scalar_classG_continued_fraction`: **Theorem 4.4 (`\ref{CD}`)**
  (`lines 856–871`) — finite J-fraction expansion
  `f(z) = a₀ z + b₀ - 1 / (a₁ z + b₁ - ⋯ - 1 / (a_m z + b_m))` with `a₀, b₀ ≥ 0` and
  `a_j, b_j > 0` (`j ≥ 1`) for every scalar function `f ∈ 𝒢`.
* `evalSFraction` & `stieltjes_s_fraction_pos_of_pos_params`: Stieltjes S-fraction expansion
  `F(z) = 1 / (c₁ z + 1 / (c₂ + 1 / (c₃ z + ⋯)))` (`\eqref{free}`, `lines 879–899`) with free
  positive parameters `c_j > 0`, establishing positivity on `(0, ∞)` and the unconstrained
  three-step decomposition `f(z) = a₀ z + b₀ - F(z)`.

## Main declarations

* `Papers.«arxiv-2206.02926».exists_naimark_compressed_resolvent`: Naimark compressed-resolvent
  realization for `ClassGRep`.
* `Papers.«arxiv-2206.02926».evalJFraction`: finite scalar J-fraction evaluation.
* `Papers.«arxiv-2206.02926».scalar_classG_continued_fraction`: **Theorem 4.4 (`\ref{CD}`)**.
* `Papers.«arxiv-2206.02926».evalSFraction`: finite scalar Stieltjes S-fraction evaluation.
* `Papers.«arxiv-2206.02926».stieltjes_s_fraction_pos_of_pos_params`: positivity of S-fractions
  with free positive parameters `\eqref{free}`.

## Source correspondence

* `RationalFunction11.tex`, Section 4 (Naimark compressed-resolvent realization, Theorem 4.4 /
  `\label{CD}`, and S-fraction `\eqref{free}`, lines 848–900).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_02926

open scoped ComplexOrder Matrix NNReal

section NaimarkDilation

variable {n : Type*} [Fintype n]

/-- **Naimark Compressed-Resolvent Realization (`RationalFunction11.tex`, lines 848–851)**:
Every `rep : ClassGRep n d` admits a finite-dimensional dilation space `ℋ`, a positive
semidefinite self-adjoint operator `S : Matrix ℋ ℋ ℂ` (`S.PosSemidef`), and a coupling operator
`K : Matrix ℋ n ℂ` such that for every `z ≠ 0` outside `rep.poleSet`, `S + z • 1` is invertible
and `f(z) = z [A + Kᴴ (S + z I)⁻¹ K]`. -/
theorem exists_naimark_compressed_resolvent {d : ℕ} (rep : ClassGRep n d) :
    ∃ (ℋ : Type) (_ : Fintype ℋ) (_ : DecidableEq ℋ)
      (S : Matrix ℋ ℋ ℂ) (K : Matrix ℋ n ℂ),
      S.PosSemidef ∧
      ∀ z : ℂ, z ≠ 0 → z ∉ rep.poleSet →
        IsUnit (S + z • (1 : Matrix ℋ ℋ ℂ)) ∧
        rep.eval z = z • (rep.A + Kᴴ * (S + z • (1 : Matrix ℋ ℋ ℂ))⁻¹ * K) := by
  classical
  let srep := rep.toRationalStieltjesRep
  obtain ⟨r₀, _, W₀, _, _, hW₀_fac, _⟩ := posSemidef_factor srep.A₀_posSemidef
  choose rP _ WP _ _ hWP_fac _ using fun j => posSemidef_factor (srep.A_pole_posSemidef j)
  let ℋ := Fin r₀ ⊕ Σ j : Fin d, Fin (rP j)
  let Λ : ℋ → ℝ
    | Sum.inl _ => 0
    | Sum.inr ⟨j, _⟩ => srep.lam j
  have hΛ_nonneg : ∀ h : ℋ, 0 ≤ Λ h := by
    intro h
    cases h with
    | inl _ => exact le_rfl
    | inr p => exact (srep.lam_pos p.1).le
  let S : Matrix ℋ ℋ ℂ := Matrix.diagonal (fun h => (Λ h : ℂ))
  let K : Matrix ℋ n ℂ
    | Sum.inl k, i => star (W₀ i k)
    | Sum.inr ⟨j, k⟩, i => star ((WP j) i k)
  have hS_pos : S.PosSemidef := by
    refine posSemidef_of_isHermitian_of_forall_dotProduct
      (Matrix.isHermitian_diagonal_iff.mpr fun h => Complex.conj_ofReal (Λ h)) fun x => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp only [S, dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply]
      refine Finset.sum_nonneg fun h _ => ?_
      have hnsq : (star (x h) * (↑(Λ h) * x h)).re = Λ h * Complex.normSq (x h) := by
        simp [Complex.normSq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hnsq]
      exact mul_nonneg (hΛ_nonneg h) (Complex.normSq_nonneg _)
    · symm
      simp only [S, dotProduct, Matrix.mulVec_diagonal, Complex.im_sum, Pi.star_apply]
      refine Finset.sum_eq_zero fun h _ => ?_
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  refine ⟨ℋ, inferInstance, inferInstance, S, K, hS_pos, fun z hz0 hzpole => ?_⟩
  have hΛz_ne : ∀ h : ℋ, (Λ h : ℂ) + z ≠ 0 := by
    intro h
    cases h with
    | inl _ => simpa [Λ] using hz0
    | inr p =>
      intro h0
      dsimp only [Λ, srep] at h0
      rw [ClassGRep.toRationalStieltjesRep_lam] at h0
      apply hzpole
      exact ⟨p.1, by linear_combination -h0⟩
  let Sinv : Matrix ℋ ℋ ℂ := Matrix.diagonal (fun h => ((Λ h : ℂ) + z)⁻¹)
  have hS_mul : (S + z • (1 : Matrix ℋ ℋ ℂ)) * Sinv = 1 := by
    ext h₁ h₂
    simp only [S, Sinv, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h12 : h₁ = h₂
    · subst h12
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single h₁]
      · simp only [↓reduceIte, mul_one]
        exact mul_inv_cancel₀ (hΛz_ne h₁)
      · intro b _ hb; simp [hb]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb1 : h₁ = b
      · subst hb1; simp [h12]
      · simp [hb1]
  have hS_mul' : Sinv * (S + z • (1 : Matrix ℋ ℋ ℂ)) = 1 := by
    ext h₁ h₂
    simp only [S, Sinv, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h12 : h₁ = h₂
    · subst h12
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single h₁]
      · simp only [↓reduceIte, mul_one]
        exact inv_mul_cancel₀ (hΛz_ne h₁)
      · intro b _ hb; simp [Ne.symm hb]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb2 : b = h₂
      · subst hb2; simp [h12]
      · simp [hb2]
  have hS_unit : IsUnit (S + z • (1 : Matrix ℋ ℋ ℂ)) := ⟨⟨_, Sinv, hS_mul, hS_mul'⟩, rfl⟩
  have hS_inv_eq : (S + z • (1 : Matrix ℋ ℋ ℂ))⁻¹ = Sinv :=
    Matrix.inv_eq_left_inv hS_mul'
  have hK_eq : Kᴴ * Sinv * K = srep.eval z - srep.A := by
    ext i₁ i₂
    have hdiag : (Kᴴ * Sinv * K) i₁ i₂ =
        ∑ h : ℋ, ((Λ h : ℂ) + z)⁻¹ * (star (K h i₁) * K h i₂) := by
      simp only [Matrix.mul_apply, Sinv, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single h]
      · simp only [↓reduceIte]; ring
      · intro b _ hb; simp [hb]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    rw [hdiag, Fintype.sum_sum_type, Fintype.sum_sigma]
    have h0_part : ∑ k : Fin r₀, ((Λ (Sum.inl k) : ℂ) + z)⁻¹ *
        (star (K (Sum.inl k) i₁) * K (Sum.inl k) i₂) = (z⁻¹ • srep.A₀) i₁ i₂ := by
      rw [hW₀_fac]
      simp only [Λ, K, Complex.ofReal_zero, zero_add, star_star, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
    have hp_part : ∑ j : Fin d, ∑ k : Fin (rP j),
        ((Λ (Sum.inr ⟨j, k⟩) : ℂ) + z)⁻¹ *
          (star (K (Sum.inr ⟨j, k⟩) i₁) * K (Sum.inr ⟨j, k⟩) i₂) =
        (∑ j : Fin d, (z + (srep.lam j : ℂ))⁻¹ • srep.A_pole j) i₁ i₂ := by
      simp only [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hWP_fac j]
      simp only [Λ, K, star_star, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_comm (srep.lam j : ℂ) z]
    rw [h0_part, hp_part, RationalStieltjesRep.eval_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
    ring
  refine ⟨hS_unit, ?_⟩
  rw [hS_inv_eq, hK_eq]
  change rep.eval z = z • (srep.A + (srep.eval z - srep.A))
  rw [add_sub_cancel]
  have hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0 := fun j h0 =>
    hzpole ⟨j, (eq_neg_of_add_eq_zero_left h0).symm⟩
  exact (rep.smul_toRationalStieltjesRep_eval hz0 hpole).symm

end NaimarkDilation

section ScalarContinuedFraction

/-- Finite scalar J-fraction evaluation (`Theorem 4.4`, `\ref{CD}`, lines 857–858):
`evalJFraction [(a₀, b₀), …, (a_d, b_d)] z = a₀ z + b₀ - 1/(a₁ z + b₁ - ⋯ - 1/(a_d z + b_d))`. -/
noncomputable def evalJFraction : List (ℝ × ℝ) → ℂ → ℂ
  | [], _ => 0
  | [(a₀, b₀)], z => (a₀ : ℂ) * z + (b₀ : ℂ)
  | (a₀, b₀) :: p :: rest, z =>
      (a₀ : ℂ) * z + (b₀ : ℂ) - (evalJFraction (p :: rest) z)⁻¹

/-- Finite scalar Stieltjes S-fraction evaluation (`\eqref{free}`, lines 880–881):
`1 / (c₁ z + 1 / (c₂ + 1 / (c₃ z + ⋯)))`. -/
noncomputable def evalSFraction : List ℝ → ℂ → ℂ
  | [], _ => 0
  | [c₁], z => ((c₁ : ℂ) * z)⁻¹
  | c₁ :: c₂ :: rest, z => ((c₁ : ℂ) * z + ((c₂ : ℂ) + evalSFraction rest z)⁻¹)⁻¹

/-- **Stieltjes S-Fraction Positivity (`\eqref{free}`, lines 879–884)**:
For any finite selection of positive parameters `c_j > 0` and any real `t > 0`, the S-fraction
`F(t)` is real and strictly positive (`(F(t)).re > 0` and `(F(t)).im = 0`). -/
theorem stieltjes_s_fraction_pos_of_pos_params :
    ∀ (c : List ℝ), (∀ x ∈ c, 0 < x) → c ≠ [] →
      ∀ t : ℝ, 0 < t →
        0 < (evalSFraction c (t : ℂ)).re ∧ (evalSFraction c (t : ℂ)).im = 0
  | [], _, hne, _, _ => (hne rfl).elim
  | [c₁], hc, _, t, ht => by
    have hc₁ : 0 < c₁ := hc c₁ (by simp)
    have hprod : 0 < c₁ * t := mul_pos hc₁ ht
    have hcast : ((c₁ : ℂ) * (t : ℂ))⁻¹ = (((c₁ * t)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_inv]
    simp only [evalSFraction, hcast, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨inv_pos.mpr hprod, trivial⟩
  | c₁ :: c₂ :: rest, hc, _, t, ht => by
    have hc₁ : 0 < c₁ := hc c₁ (by simp)
    have hc₂ : 0 < c₂ := hc c₂ (by simp)
    have htail_nonneg : 0 ≤ (evalSFraction rest (t : ℂ)).re ∧
        (evalSFraction rest (t : ℂ)).im = 0 := by
      by_cases hrest : rest = []
      · subst hrest; simp [evalSFraction]
      · have ih := stieltjes_s_fraction_pos_of_pos_params rest
          (fun x hx => hc x (by simp [hx])) hrest t ht
        exact ⟨ih.1.le, ih.2⟩
    have htail_real : evalSFraction rest (t : ℂ) =
        ((evalSFraction rest (t : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [htail_nonneg.2]
    let d₂ : ℝ := c₂ + (evalSFraction rest (t : ℂ)).re
    have hd₂ : 0 < d₂ := by linarith [htail_nonneg.1]
    let denom : ℝ := c₁ * t + d₂⁻¹
    have hdenom : 0 < denom := add_pos (mul_pos hc₁ ht) (inv_pos.mpr hd₂)
    have hinv_pos : 0 < denom⁻¹ := inv_pos.mpr hdenom
    have heq : evalSFraction (c₁ :: c₂ :: rest) (t : ℂ) = ((denom⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [evalSFraction, htail_real]
      simp only [denom, d₂, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul]
    rw [heq]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hinv_pos, trivial⟩

/-- Unconstrained three-step decomposition (`RationalFunction11.tex`, lines 893–898):
for `a₀ ≥ 0`, free positive S-fraction parameters `c₁, …, c_m > 0`, and `b₀ ≥ F(t)`, the scalar
function `f(z) = a₀ z + b₀ - F(z)` is real and nonnegative on `(0, ∞)`. -/
theorem three_step_s_fraction_nonneg_of_pos {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀)
    {c : List ℝ} (hc : ∀ x ∈ c, 0 < x) (hcne : c ≠ [])
    {t : ℝ} (ht : 0 < t) (hb₀ : (evalSFraction c (t : ℂ)).re ≤ b₀) :
    0 ≤ ((a₀ : ℂ) * (t : ℂ) + (b₀ : ℂ) - evalSFraction c (t : ℂ)).re ∧
      ((a₀ : ℂ) * (t : ℂ) + (b₀ : ℂ) - evalSFraction c (t : ℂ)).im = 0 := by
  obtain ⟨_, hFim⟩ := stieltjes_s_fraction_pos_of_pos_params c hc hcne t ht
  simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
    hFim, sub_zero, add_zero]
  refine ⟨?_, by ring⟩
  nlinarith [mul_nonneg ha₀ ht.le]

/-- Helper for scalar `1 × 1` positive-semidefinite matrices: the `(0, 0)` entry is real and
nonnegative, and strictly positive whenever the rank is `1`. -/
private lemma scalar_posSemidef_entry {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.PosSemidef) :
    0 ≤ (M 0 0).re ∧ (M 0 0).im = 0 := by
  have hherm := Matrix.IsHermitian.apply hM.isHermitian 0 0
  have him : (M 0 0).im = 0 := by
    have him' := congrArg Complex.im hherm
    simp at him'
    linarith
  have hre : 0 ≤ (M 0 0).re := by
    have hq := (Complex.nonneg_iff.mp (posSemidef_dotProduct_mulVec_nonneg hM 1)).1
    simpa [dotProduct, Matrix.mulVec] using hq
  exact ⟨hre, him⟩

private lemma scalar_posSemidef_entry_pos_of_rank_one {M : Matrix (Fin 1) (Fin 1) ℂ}
    (hM : M.PosSemidef) (hrank : M.rank = 1) :
    0 < (M 0 0).re := by
  obtain ⟨hre, him⟩ := scalar_posSemidef_entry hM
  refine lt_of_le_of_ne hre ?_
  intro h0
  have hM0 : M = 0 := by
    ext i j; fin_cases i; fin_cases j
    apply Complex.ext <;> simp [← h0, him]
  rw [hM0, Matrix.rank_zero] at hrank
  omega

/-- Denominator-cleared numerator polynomial for a scalar `rep : ClassGRep (Fin 1) m`:
`numPoly(z) = (A₀₀ z + B₀₀) ∏_k (z + λ_k) - ∑_k (C_k)₀₀ ∏_{i ≠ k} (z + λ_i)`. -/
private noncomputable def scalarClearedNumPoly {m : ℕ} (rep : ClassGRep (Fin 1) m) : Polynomial ℂ :=
  (Polynomial.C (rep.A 0 0) * Polynomial.X + Polynomial.C (rep.B 0 0)) *
    (∏ k : Fin m, (Polynomial.X + Polynomial.C (rep.lam k : ℂ))) -
  ∑ k : Fin m, Polynomial.C (rep.C k 0 0) *
    (∏ i ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (rep.lam i : ℂ)))

private lemma scalarClearedNumPoly_eval {m : ℕ} (rep : ClassGRep (Fin 1) m) {z : ℂ}
    (hz : z ∉ rep.poleSet) :
    (scalarClearedNumPoly rep).eval z =
      rep.eval z 0 0 * ∏ k : Fin m, (z + (rep.lam k : ℂ)) := by
  have hzk : ∀ k : Fin m, z + (rep.lam k : ℂ) ≠ 0 := fun k hk =>
    hz ⟨k, (eq_neg_of_add_eq_zero_left hk).symm⟩
  simp only [scalarClearedNumPoly, ClassGRep.eval_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_prod, smul_eq_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ (fun a b : ℂ => a - b) (by ring) ?_
  simp only [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr (M := ℂ) rfl fun k _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  have hprod : ∏ i : Fin m, (z + (rep.lam i : ℂ)) =
      (z + (rep.lam k : ℂ)) * ∏ i ∈ Finset.univ.erase k, (z + (rep.lam i : ℂ)) :=
    (Finset.mul_prod_erase Finset.univ (fun i => z + (rep.lam i : ℂ)) (Finset.mem_univ k)).symm
  rw [hprod]
  field_simp [hzk k]

private lemma scalarClearedNumPoly_ne_zero {m : ℕ} (rep : ClassGRep (Fin 1) m)
    (hA_pos : 0 < (rep.A 0 0).re) :
    scalarClearedNumPoly rep ≠ 0 := by
  intro h0
  have hev0 : (scalarClearedNumPoly rep).eval 1 = 0 := by simp [h0]
  have h1pole : (1 : ℂ) ∉ rep.poleSet := by
    simpa using rep.not_mem_poleSet_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  rw [scalarClearedNumPoly_eval rep h1pole] at hev0
  rcases mul_eq_zero.mp hev0 with hrep1 | hprod1
  · have hge : (rep.A 0 0).re ≤ (rep.eval 1 0 0).re := by
      have hf0 : 0 ≤ (rep.eval 0 0 0).re := by
        rw [ClassGRep.eval_zero]
        exact (scalar_posSemidef_entry rep.at_zero_posSemidef).1
      have hsum_diff :
          ∑ k : Fin m, (((rep.lam k : ℂ)⁻¹) * rep.C k 0 0).re -
            ∑ k : Fin m, (((1 + (rep.lam k : ℂ))⁻¹) * rep.C k 0 0).re =
            ∑ k : Fin m, (((rep.lam k : ℂ)⁻¹ - (1 + (rep.lam k : ℂ))⁻¹) * rep.C k 0 0).re := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.sub_re, ← sub_mul]
      have hdecomp : (rep.eval 1 0 0).re =
          (rep.A 0 0).re + (rep.eval 0 0 0).re +
            ∑ k : Fin m, (((rep.lam k : ℂ)⁻¹ - (1 + (rep.lam k : ℂ))⁻¹) * rep.C k 0 0).re := by
        rw [ClassGRep.eval_zero, ClassGRep.eval_def]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sum_apply, smul_eq_mul, one_mul, Complex.add_re, Complex.sub_re, Complex.re_sum]
        rw [← hsum_diff]
        ring
      have hsum_nn : 0 ≤ ∑ k : Fin m,
          (((rep.lam k : ℂ)⁻¹ - (1 + (rep.lam k : ℂ))⁻¹) * rep.C k 0 0).re := by
        refine Finset.sum_nonneg fun k _ => ?_
        obtain ⟨hck, _⟩ := scalar_posSemidef_entry (rep.C_posSemidef k)
        have hl : rep.lam k ≠ 0 := (rep.lam_pos k).ne'
        have hl1 : 1 + rep.lam k ≠ 0 := by linarith [rep.lam_pos k]
        have h1pos : 0 < 1 / (rep.lam k * (1 + rep.lam k)) :=
          div_pos one_pos (mul_pos (rep.lam_pos k) (by linarith [rep.lam_pos k]))
        have hsc : ((rep.lam k : ℂ)⁻¹ - (1 + (rep.lam k : ℂ))⁻¹) * rep.C k 0 0 =
            (((1 / (rep.lam k * (1 + rep.lam k))) : ℝ) : ℂ) * rep.C k 0 0 := by
          congr 1
          rw [← Complex.ofReal_one, ← Complex.ofReal_inv, ← Complex.ofReal_add,
            ← Complex.ofReal_inv, ← Complex.ofReal_sub]
          congr 1
          field_simp [hl, hl1]
          ring
        rw [hsc, Complex.re_ofReal_mul]
        exact mul_nonneg h1pos.le hck
      linarith
    rw [hrep1] at hge
    simp at hge
    linarith
  · obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp hprod1
    have hre := congrArg Complex.re hk0
    simp at hre
    linarith [rep.lam_pos k]

/-- **Theorem 4.4 (`\ref{CD}`, `RationalFunction11.tex`, lines 856–871)**:
Every scalar function `f ∈ 𝒢` (`rep : ClassGRep (Fin 1) d`) admits a finite J-fraction expansion
`f(z) = a₀ z + b₀ - 1 / (a₁ z + b₁ - ⋯ - 1 / (a_m z + b_m))` with `a₀ = Re(A₀₀) ≥ 0`,
`b₀ = Re(B₀₀) ≥ 0`, and `a_j, b_j > 0` for all `1 ≤ j ≤ m`, valid outside a finite set of
complex points. -/
theorem scalar_classG_continued_fraction :
    ∀ (k d : ℕ) (rep : ClassGRep (Fin 1) d), rep.partialMcMillanDegree ≤ k →
      ∃ (tail : List (ℝ × ℝ)) (bad : Finset ℂ),
        (∀ p ∈ tail, 0 < p.1 ∧ 0 < p.2) ∧
        ∀ z : ℂ, z ∉ bad →
          rep.eval z 0 0 = evalJFraction (((rep.A 0 0).re, (rep.B 0 0).re) :: tail) z := by
  intro k
  induction k with
  | zero =>
    intro d rep hk
    have hdeg0 : rep.partialMcMillanDegree = 0 := Nat.eq_zero_of_le_zero hk
    have haff := (rep.eval_eq_affine_of_partialMcMillanDegree_eq_zero hdeg0).2
    obtain ⟨_, ha0_im⟩ := scalar_posSemidef_entry rep.A_posSemidef
    obtain ⟨_, hb0_im⟩ := scalar_posSemidef_entry rep.B_posSemidef
    have hA_eq : rep.A 0 0 = ((rep.A 0 0).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [ha0_im]
    have hB_eq : rep.B 0 0 = ((rep.B 0 0).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hb0_im]
    refine ⟨[], ∅, by simp, fun z _ => ?_⟩
    rw [haff z, evalJFraction]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [hA_eq, hB_eq]
    ring
  | succ k ih =>
    intro d rep hk
    by_cases hdeg0 : rep.partialMcMillanDegree = 0
    · exact ih d rep (by omega)
    · have hpos : 0 < rep.partialMcMillanDegree := Nat.pos_of_ne_zero hdeg0
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        subst hd_eq
        simp [ClassGRep.partialMcMillanDegree_def] at hpos
      -- Subtract `a₀ z + b₀` (`a₀ = A₀₀ ≥ 0`, `b₀ = B₀₀ ≥ 0`) and apply Lemma 3.3 directly to
      -- `R(z) = f(z) - a₀ z - b₀ = -∑_{j=1}^d C_j / (z + λ_j)`.
      obtain ⟨σ, m₁, Q_V, rep₁, hσ, hQ_orth, _, hArank, hdeg_le, hEval⟩ :=
        exists_negPartialInverse_rep rep.lam rep.C rep.lam_pos rep.C_posSemidef
      have hσ_le1 : σ ≤ 1 := by
        rw [hσ]
        simpa using Matrix.rank_le_card_width (∑ j, rep.C j)
      have hσ_pos : 0 < σ := by
        obtain ⟨_, _, _, _, _, hσ_pos', _, _, _, _, _⟩ :=
          partialMcMillanDegree_negPartialInverse_lt rep.lam rep.C rep.lam_pos
            rep.C_posSemidef hpos
        linarith
      have hσ1 : σ = 1 := by omega
      subst hσ1
      have hdeg_le' : rep₁.partialMcMillanDegree + 1 ≤ rep.partialMcMillanDegree := hdeg_le
      have hdeg₁_le_k : rep₁.partialMcMillanDegree ≤ k := by omega
      have hQ_unit : Q_V * Q_Vᴴ = 1 := by
        ext i j; fin_cases i; fin_cases j
        have h1 := congrFun (congrFun hQ_orth 0) 0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 ⊢
        rw [mul_comm] at h1
        exact h1
      have hA₁_pos : 0 < (rep₁.A 0 0).re :=
        scalar_posSemidef_entry_pos_of_rank_one rep₁.A_posSemidef hArank
      have hB₁_pos : 0 < (rep₁.B 0 0).re := by
        -- `rep₁.eval 0` agrees with `-partialInverse Q_V (purePoleEval rep.lam rep.C) 0`,
        -- which has positive `(0, 0)` entry, and `rep₁.B 0 0 ≥ rep₁.eval 0 0 0`.
        have h0_not_pole : (0 : ℂ) ∉ rep.poleSet := rep.not_mem_poleSet_of_nonneg le_rfl
        have h0_not_pole₁ : (0 : ℂ) ∉ rep₁.poleSet := rep₁.not_mem_poleSet_of_nonneg le_rfl
        have h0_lam : ∀ j : Fin d, (0 : ℂ) + (rep.lam j : ℂ) ≠ 0 := fun j hj =>
          h0_not_pole ⟨j, (eq_neg_of_add_eq_zero_left hj).symm⟩
        obtain ⟨_, h0_eq⟩ := hEval 0 h0_lam h0_not_pole₁
        have hsum_pos : 0 < ((∑ j, rep.C j) 0 0).re := by
          obtain ⟨hs_re, hs_im⟩ := scalar_posSemidef_entry
            (Matrix.posSemidef_sum _ fun j _ => rep.C_posSemidef j)
          refine lt_of_le_of_ne hs_re ?_
          intro hs0
          have hsum0 : ∑ j, rep.C j = 0 := by
            ext i j; fin_cases i; fin_cases j
            exact Complex.ext (hs0.symm.trans Complex.zero_re.symm)
              (hs_im.trans Complex.zero_im.symm)
          have hrank1 : (∑ j, rep.C j).rank = 1 := hσ.symm
          rw [hsum0, Matrix.rank_zero] at hrank1
          omega
        have hpp0_pos : 0 < (-purePoleEval rep.lam rep.C 0 0 0).re ∧
            (-purePoleEval rep.lam rep.C 0 0 0).im = 0 := by
          simp only [purePoleEval_def, zero_add, Matrix.neg_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, neg_neg]
          constructor
          · have hex : ∃ j : Fin d, 0 < (((rep.lam j : ℂ)⁻¹) * rep.C j 0 0).re := by
              by_contra hall
              push Not at hall
              have hle0 : (∑ j : Fin d, rep.C j 0 0).re ≤ 0 := by
                rw [Complex.re_sum]
                refine Finset.sum_nonpos fun j _ => ?_
                have hj := hall j
                rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at hj
                exact nonpos_of_mul_nonpos_right hj (inv_pos.mpr (rep.lam_pos j))
              rw [Matrix.sum_apply] at hsum_pos
              linarith
            obtain ⟨j₀, hj₀⟩ := hex
            rw [Complex.re_sum]
            refine Finset.sum_pos' (f := fun j : Fin d => (((rep.lam j : ℂ)⁻¹) * rep.C j 0 0).re)
              (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
            obtain ⟨hcj, _⟩ := scalar_posSemidef_entry (rep.C_posSemidef j)
            rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
            exact mul_nonneg (inv_nonneg.mpr (rep.lam_pos j).le) hcj
          · rw [Complex.im_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            obtain ⟨_, hcim⟩ := scalar_posSemidef_entry (rep.C_posSemidef j)
            rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, hcim, mul_zero]
        have hpi0 : (rep₁.eval 0 0 0).re = (-purePoleEval rep.lam rep.C 0 0 0).re⁻¹ := by
          have h1 : Q_Vᴴ * purePoleEval rep.lam rep.C 0 * Q_V =
              purePoleEval rep.lam rep.C 0 := by
            ext i j; fin_cases i; fin_cases j
            have hQ1 := congrFun (congrFun hQ_unit 0) 0
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
              Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hQ1 ⊢
            calc star (Q_V 0 0) * purePoleEval rep.lam rep.C 0 0 0 * Q_V 0 0
                = (Q_V 0 0 * star (Q_V 0 0)) * purePoleEval rep.lam rep.C 0 0 0 := by ring
              _ = purePoleEval rep.lam rep.C 0 0 0 := by rw [hQ1, one_mul]
          have hmat : (-partialInverse Q_V (purePoleEval rep.lam rep.C) 0) 0 0 =
              (-purePoleEval rep.lam rep.C 0 0 0)⁻¹ := by
            simp only [partialInverse_def]
            rw [h1]
            have hQ1 := congrFun (congrFun hQ_unit 0) 0
            simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.one_apply, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton] at hQ1 ⊢
            have hinv1 : (purePoleEval rep.lam rep.C 0)⁻¹ 0 0 =
                (purePoleEval rep.lam rep.C 0 0 0)⁻¹ := by
              have hne : purePoleEval rep.lam rep.C 0 0 0 ≠ 0 := by
                intro hz
                rw [hz, neg_zero, Complex.zero_re] at hpp0_pos
                exact lt_irrefl 0 hpp0_pos.1
              have hmul1 : (purePoleEval rep.lam rep.C 0 *
                  (purePoleEval rep.lam rep.C 0)⁻¹) 0 0 = 1 := by
                rw [Matrix.mul_nonsing_inv _
                  (by rw [Matrix.det_fin_one]; exact Ne.isUnit hne), Matrix.one_apply_eq]
              rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton] at hmul1
              exact eq_inv_of_mul_eq_one_right hmul1
            calc -(Q_V 0 0 * (purePoleEval rep.lam rep.C 0)⁻¹ 0 0 * star (Q_V 0 0))
                = (Q_V 0 0 * star (Q_V 0 0)) * (-(purePoleEval rep.lam rep.C 0)⁻¹ 0 0) := by ring
              _ = -(purePoleEval rep.lam rep.C 0)⁻¹ 0 0 := by rw [hQ1, one_mul]
              _ = (-purePoleEval rep.lam rep.C 0 0 0)⁻¹ := by rw [hinv1, neg_inv]
          rw [← h0_eq, hmat]
          have hreal : -purePoleEval rep.lam rep.C 0 0 0 =
              ((-purePoleEval rep.lam rep.C 0 0 0).re : ℂ) := by
            apply Complex.ext
            · simp
            · simp [hpp0_pos.2]
          rw [hreal, ← Complex.ofReal_inv]
          simp
        have hB_ge : (rep₁.eval 0 0 0).re ≤ (rep₁.B 0 0).re := by
          rw [ClassGRep.eval_zero]
          simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
            Complex.sub_re, Complex.re_sum, smul_eq_mul]
          have hsum_nn : 0 ≤ ∑ k : Fin m₁, (((rep₁.lam k : ℂ)⁻¹) * rep₁.C k 0 0).re := by
            refine Finset.sum_nonneg fun k _ => ?_
            obtain ⟨hck, _⟩ := scalar_posSemidef_entry (rep₁.C_posSemidef k)
            rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
            exact mul_nonneg (inv_nonneg.mpr (rep₁.lam_pos k).le) hck
          linarith
        linarith [inv_pos.mpr hpp0_pos.1]
      obtain ⟨tail₁, bad₁, htail₁, heval₁⟩ := ih m₁ rep₁ hdeg₁_le_k
      obtain ⟨_, ha₀_im⟩ := scalar_posSemidef_entry rep.A_posSemidef
      obtain ⟨_, hb₀_im⟩ := scalar_posSemidef_entry rep.B_posSemidef
      let bad : Finset ℂ :=
        bad₁ ∪
          (Finset.univ.image fun j : Fin d => -(rep.lam j : ℂ)) ∪
          (Finset.univ.image fun k : Fin m₁ => -(rep₁.lam k : ℂ)) ∪
          (scalarClearedNumPoly rep₁).roots.toFinset
      refine ⟨((rep₁.A 0 0).re, (rep₁.B 0 0).re) :: tail₁, bad, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨hA₁_pos, hB₁_pos⟩
        · exact htail₁ p hp
      · intro z hz
        simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, not_or, not_exists] at hz
        obtain ⟨⟨⟨hz_bad₁, hz_pole⟩, hz_pole₁⟩, hz_root⟩ := hz
        have hz_not_pole : z ∉ rep.poleSet := by rintro ⟨j, hj⟩; exact hz_pole j hj
        have hz_not_pole₁ : z ∉ rep₁.poleSet := by rintro ⟨k, hk⟩; exact hz_pole₁ k hk
        have hz_lam : ∀ j : Fin d, z + (rep.lam j : ℂ) ≠ 0 := fun j hj =>
          hz_not_pole ⟨j, (eq_neg_of_add_eq_zero_left hj).symm⟩
        have hnum_ne : (scalarClearedNumPoly rep₁).eval z ≠ 0 := by
          intro hev0
          exact hz_root ⟨scalarClearedNumPoly_ne_zero rep₁ hA₁_pos, hev0⟩
        have hrep₁_ne : rep₁.eval z 0 0 ≠ 0 := by
          intro hz0
          rw [scalarClearedNumPoly_eval rep₁ hz_not_pole₁, hz0, zero_mul] at hnum_ne
          exact hnum_ne rfl
        have hcf₁_eq : evalJFraction (((rep₁.A 0 0).re, (rep₁.B 0 0).re) :: tail₁) z =
            rep₁.eval z 0 0 := (heval₁ z hz_bad₁).symm
        have hcf_cons :
            evalJFraction (((rep.A 0 0).re, (rep.B 0 0).re) ::
              ((rep₁.A 0 0).re, (rep₁.B 0 0).re) :: tail₁) z =
            ((rep.A 0 0).re : ℂ) * z + ((rep.B 0 0).re : ℂ) -
              (evalJFraction (((rep₁.A 0 0).re, (rep₁.B 0 0).re) :: tail₁) z)⁻¹ := rfl
        rw [hcf_cons, hcf₁_eq]
        obtain ⟨_, hEval_z⟩ := hEval z hz_lam hz_not_pole₁
        have hpi_z : rep₁.eval z 0 0 = -(purePoleEval rep.lam rep.C z 0 0)⁻¹ := by
          have h1 : Q_Vᴴ * purePoleEval rep.lam rep.C z * Q_V =
              purePoleEval rep.lam rep.C z := by
            ext i j; fin_cases i; fin_cases j
            have hQ1 := congrFun (congrFun hQ_unit 0) 0
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
              Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hQ1 ⊢
            calc star (Q_V 0 0) * purePoleEval rep.lam rep.C z 0 0 * Q_V 0 0
                = (Q_V 0 0 * star (Q_V 0 0)) * purePoleEval rep.lam rep.C z 0 0 := by ring
              _ = purePoleEval rep.lam rep.C z 0 0 := by rw [hQ1, one_mul]
          have hmat : (-partialInverse Q_V (purePoleEval rep.lam rep.C) z) 0 0 =
              -(purePoleEval rep.lam rep.C z 0 0)⁻¹ := by
            simp only [partialInverse_def]
            rw [h1]
            have hQ1 := congrFun (congrFun hQ_unit 0) 0
            simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.one_apply, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton] at hQ1 ⊢
            have hinv1 : (purePoleEval rep.lam rep.C z)⁻¹ 0 0 =
                (purePoleEval rep.lam rep.C z 0 0)⁻¹ := by
              have hne : purePoleEval rep.lam rep.C z 0 0 ≠ 0 := by
                intro hz0
                have hinv0 : (purePoleEval rep.lam rep.C z)⁻¹ = 0 := by
                  have hmat0 : purePoleEval rep.lam rep.C z = 0 := by
                    ext a b; fin_cases a; fin_cases b; exact hz0
                  rw [hmat0, Matrix.inv_zero]
                have hzero : (-partialInverse Q_V (purePoleEval rep.lam rep.C) z) 0 0 = 0 := by
                  simp [partialInverse_def, h1, hinv0]
                rw [hEval_z] at hzero
                exact hrep₁_ne hzero
              have hmul1 : (purePoleEval rep.lam rep.C z *
                  (purePoleEval rep.lam rep.C z)⁻¹) 0 0 = 1 := by
                rw [Matrix.mul_nonsing_inv _
                  (by rw [Matrix.det_fin_one]; exact Ne.isUnit hne), Matrix.one_apply_eq]
              rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton] at hmul1
              exact eq_inv_of_mul_eq_one_right hmul1
            calc -(Q_V 0 0 * (purePoleEval rep.lam rep.C z)⁻¹ 0 0 * star (Q_V 0 0))
                = (Q_V 0 0 * star (Q_V 0 0)) * (-(purePoleEval rep.lam rep.C z)⁻¹ 0 0) := by ring
              _ = -(purePoleEval rep.lam rep.C z)⁻¹ 0 0 := by rw [hQ1, one_mul]
              _ = -(purePoleEval rep.lam rep.C z 0 0)⁻¹ := by rw [hinv1]
          rw [← hEval_z, hmat]
        have hpp_eq : (rep₁.eval z 0 0)⁻¹ = -purePoleEval rep.lam rep.C z 0 0 := by
          rw [hpi_z, inv_neg, inv_inv]
        have hA_eq : rep.A 0 0 = ((rep.A 0 0).re : ℂ) := by
          apply Complex.ext
          · simp
          · simp [ha₀_im]
        have hB_eq : rep.B 0 0 = ((rep.B 0 0).re : ℂ) := by
          apply Complex.ext
          · simp
          · simp [hb₀_im]
        rw [hpp_eq]
        simp only [ClassGRep.eval_def, purePoleEval_def, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        conv_lhs => rw [hA_eq, hB_eq]
        ring

/-- **Theorem 4.4 (`\ref{CD}`, `RationalFunction11.tex`, lines 856–871, non-inductive form)**:
Every scalar function `f ∈ 𝒢` (`rep : ClassGRep (Fin 1) d`) admits a finite J-fraction expansion
`f(z) = a₀ z + b₀ - 1 / (a₁ z + b₁ - ⋯ - 1 / (a_m z + b_m))` with `a₀, b₀ ≥ 0` and
`a_j, b_j > 0` for all `j ≥ 1`, valid outside a finite exceptional set `bad : Finset ℂ`. -/
theorem scalar_classG_jFraction {d : ℕ} (rep : ClassGRep (Fin 1) d) :
    ∃ (a₀ b₀ : ℝ) (tail : List (ℝ × ℝ)) (bad : Finset ℂ),
      0 ≤ a₀ ∧ 0 ≤ b₀ ∧ (∀ p ∈ tail, 0 < p.1 ∧ 0 < p.2) ∧
      ∀ z : ℂ, z ∉ bad → rep.eval z 0 0 = evalJFraction ((a₀, b₀) :: tail) z := by
  obtain ⟨tail, bad, hpos, heval⟩ :=
    scalar_classG_continued_fraction rep.partialMcMillanDegree d rep le_rfl
  exact ⟨(rep.A 0 0).re, (rep.B 0 0).re, tail, bad,
    (scalar_posSemidef_entry rep.A_posSemidef).1,
    (scalar_posSemidef_entry rep.B_posSemidef).1, hpos, heval⟩

end ScalarContinuedFraction

section SFractionContraction

/-- Pair-indexed finite scalar Stieltjes S-fraction evaluation (`\eqref{free}`, lines 879–884):
`evalPairsSFraction [(a₀, b₀), …, (a_{m-1}, b_{m-1})] z =`
`1 / (a₀ z + 1 / (b₀ + 1 / (a₁ z + ⋯)))`. -/
noncomputable def evalPairsSFraction : List (ℝ × ℝ) → ℂ → ℂ
  | [], _ => 0
  | (a, b) :: rest, z => ((a : ℂ) * z + ((b : ℂ) + evalPairsSFraction rest z)⁻¹)⁻¹

@[simp]
theorem evalPairsSFraction_nil (z : ℂ) : evalPairsSFraction [] z = 0 :=
  rfl

@[simp]
theorem evalPairsSFraction_cons (a b : ℝ) (rest : List (ℝ × ℝ)) (z : ℂ) :
    evalPairsSFraction ((a, b) :: rest) z =
      ((a : ℂ) * z + ((b : ℂ) + evalPairsSFraction rest z)⁻¹)⁻¹ :=
  rfl

/-- Equivalence between pair-indexed `evalPairsSFraction` and flat `evalSFraction` on
`[a₀, b₀, a₁, b₁, …]` (`\eqref{free}`, lines 879–884). -/
theorem evalPairsSFraction_eq_evalSFraction :
    ∀ (pairs : List (ℝ × ℝ)) (z : ℂ),
      evalPairsSFraction pairs z = evalSFraction (pairs.flatMap fun p => [p.1, p.2]) z
  | [], _ => rfl
  | (a, b) :: rest, z => by
    simp only [evalPairsSFraction_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      evalSFraction, evalPairsSFraction_eq_evalSFraction rest z]

/-- Evaluation at `z = 0` of a pair-indexed Stieltjes S-fraction with positive parameters:
`F(0) = ∑_{j} b_j` (`\eqref{free}`, lines 879–884). -/
theorem evalPairsSFraction_zero :
    ∀ (pairs : List (ℝ × ℝ)), (∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2) →
      evalPairsSFraction pairs 0 = (((pairs.map Prod.snd).sum : ℝ) : ℂ)
  | [], _ => by simp
  | (a, b) :: rest, hpairs => by
    have hb : 0 < b := (hpairs (a, b) (by simp)).2
    have hrest : ∀ p ∈ rest, 0 < p.1 ∧ 0 < p.2 := fun p hp => hpairs p (by simp [hp])
    have ih := evalPairsSFraction_zero rest hrest
    have hsum_nn : 0 ≤ (rest.map Prod.snd).sum :=
      List.sum_nonneg (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact (hrest p hp).2.le)
    have hpos : 0 < b + (rest.map Prod.snd).sum := by linarith
    simp only [evalPairsSFraction_cons, mul_zero, zero_add, ih, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, inv_inv, List.map_cons, List.sum_cons]

private lemma scalar_dividedDiff_eq_ofReal {w z : ℂ} (hz : z.im ≠ 0) :
    (w - star w) / (z - star z) = ((w.im / z.im : ℝ) : ℂ) := by
  have hw : w - star w = 2 * Complex.I * (w.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  have hz' : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hw, hz', Complex.ofReal_div]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  have hzim : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  field_simp [hI, hzim]

private lemma evalPairsSFraction_im_div_nonpos :
    ∀ (pairs : List (ℝ × ℝ)), (∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2) →
      ∀ {z : ℂ}, z.im ≠ 0 →
        (evalPairsSFraction pairs z).im / z.im ≤ 0 ∧
          (pairs ≠ [] → (evalPairsSFraction pairs z).im / z.im < 0)
  | [], _, _, _ => ⟨by simp, fun h => (h rfl).elim⟩
  | (a, b) :: rest, hpairs, z, hz => by
    obtain ⟨ha, hb⟩ := hpairs (a, b) (by simp)
    have hrest : ∀ p ∈ rest, 0 < p.1 ∧ 0 < p.2 := fun p hp => hpairs p (by simp [hp])
    obtain ⟨ih_le, ih_lt⟩ := evalPairsSFraction_im_div_nonpos rest hrest hz
    set T : ℂ := evalPairsSFraction rest z
    set u : ℂ := (b : ℂ) + T
    have hu_im : u.im = T.im := by simp [u]
    have hu_ne : u ≠ 0 := by
      by_cases hrest_nil : rest = []
      · subst hrest_nil
        simp [u, T, Complex.ofReal_ne_zero.mpr hb.ne']
      · have hlt := ih_lt hrest_nil
        intro hu0
        have him0 : T.im = 0 := by
          have := congrArg Complex.im hu0
          simpa [u] using this
        rw [him0, zero_div] at hlt
        exact lt_irrefl 0 hlt
    have hu_nsq : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu_ne
    have huinv_div : 0 ≤ u⁻¹.im / z.im := by
      rw [Complex.inv_im, hu_im]
      have heq : -T.im / Complex.normSq u / z.im = -(T.im / z.im) / Complex.normSq u := by ring
      rw [heq]
      exact div_nonneg (neg_nonneg.mpr ih_le) hu_nsq.le
    set v : ℂ := (a : ℂ) * z + u⁻¹
    have hv_div : a ≤ v.im / z.im := by
      have hvim : v.im = a * z.im + u⁻¹.im := by simp [v]
      rw [hvim, add_div, mul_div_cancel_right₀ a hz]
      linarith
    have hv_div_pos : 0 < v.im / z.im := lt_of_lt_of_le ha hv_div
    have hv_ne : v ≠ 0 := by
      intro hv0
      have him0 : v.im = 0 := by
        have := congrArg Complex.im hv0
        simpa using this
      rw [him0, zero_div] at hv_div_pos
      exact lt_irrefl 0 hv_div_pos
    have hv_nsq : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv_ne
    have hF_div_neg : (evalPairsSFraction ((a, b) :: rest) z).im / z.im < 0 := by
      change v⁻¹.im / z.im < 0
      rw [Complex.inv_im]
      have heq : -v.im / Complex.normSq v / z.im = -(v.im / z.im) / Complex.normSq v := by ring
      rw [heq]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hv_div_pos) hv_nsq
    exact ⟨hF_div_neg.le, fun _ => hF_div_neg⟩

private lemma evalPairsSFraction_add_pos_ne_zero (pairs : List (ℝ × ℝ))
    (hpairs : ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2) {b : ℝ} (hb : 0 < b)
    {z : ℂ} (hz : z.im ≠ 0) :
    (b : ℂ) + evalPairsSFraction pairs z ≠ 0 := by
  cases pairs with
  | nil =>
    simp [Complex.ofReal_ne_zero.mpr hb.ne']
  | cons p rest =>
    have hlt := (evalPairsSFraction_im_div_nonpos (p :: rest) hpairs hz).2 (by simp)
    intro h0
    have him0 : (evalPairsSFraction (p :: rest) z).im = 0 := by
      have := congrArg Complex.im h0
      simpa using this
    rw [him0, zero_div] at hlt
    exact lt_irrefl 0 hlt

private lemma evalPairsSFraction_denom_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (rest : List (ℝ × ℝ)) (hrest : ∀ p ∈ rest, 0 < p.1 ∧ 0 < p.2)
    {z : ℂ} (hz : z.im ≠ 0) :
    (a : ℂ) * z + ((b : ℂ) + evalPairsSFraction rest z)⁻¹ ≠ 0 := by
  have hlt :=
    (evalPairsSFraction_im_div_nonpos ((a, b) :: rest)
      (by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨ha, hb⟩
        · exact hrest p hp) hz).2 (by simp)
  intro h0
  have him0 : (evalPairsSFraction ((a, b) :: rest) z).im = 0 := by
    simp [evalPairsSFraction_cons, h0]
  rw [him0, zero_div] at hlt
  exact lt_irrefl 0 hlt

/-- Divided difference `(F(z) - conj F(z)) / (z - conj z)` of a positive-parameter S-fraction
is real and nonpositive for `z.im ≠ 0` (`RationalFunction11.tex`, lines 893–898). -/
theorem evalPairsSFraction_dividedDiff_nonpos (pairs : List (ℝ × ℝ))
    (hpairs : ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2) {z : ℂ} (hz : z.im ≠ 0) :
    ((evalPairsSFraction pairs z - star (evalPairsSFraction pairs z)) / (z - star z)).im = 0 ∧
      ((evalPairsSFraction pairs z - star (evalPairsSFraction pairs z)) / (z - star z)).re ≤ 0 := by
  rw [scalar_dividedDiff_eq_ofReal hz]
  exact ⟨Complex.ofReal_im _, (evalPairsSFraction_im_div_nonpos pairs hpairs hz).1⟩

/-- Contracted tail J-fraction for the Stieltjes even-part contraction
(`RationalFunction11.tex`, lines 886–890). -/
noncomputable def evalContractedTail : ℝ → List (ℝ × ℝ) → ℂ → ℂ
  | _, [], _ => 0
  | b_prev, (a, b) :: rest, z =>
      let d₂ := (b_prev * a)⁻¹
      let d₃ := (a * b)⁻¹
      (d₂ : ℂ) / (z + ((d₂ + d₃ : ℝ) : ℂ) - (d₃ : ℂ) * evalContractedTail b rest z)

/-- Even-part contracted J-fraction (`RationalFunction11.tex`, lines 886–890):
`d₀ / (z + d₁ - d₁ d₂ / (z + d₂ + d₃ - ⋯))` with `d₀ = a₀⁻¹`, `d₁ = (a₀ b₀)⁻¹`,
`d₂ = (b₀ a₁)⁻¹`, `d₃ = (a₁ b₁)⁻¹`, …. -/
noncomputable def evalContractedJFraction : List (ℝ × ℝ) → ℂ → ℂ
  | [], _ => 0
  | (a₀, b₀) :: rest, z =>
      ((a₀⁻¹ : ℝ) : ℂ) /
        (z + (((a₀ * b₀)⁻¹ : ℝ) : ℂ) - (((a₀ * b₀)⁻¹ : ℝ) : ℂ) * evalContractedTail b₀ rest z)

private lemma sfraction_step_eq_div {a b : ℝ} {T z : ℂ}
    (hu : (b : ℂ) + T ≠ 0) (hv : (a : ℂ) * z + ((b : ℂ) + T)⁻¹ ≠ 0) :
    ((a : ℂ) * z * ((b : ℂ) + T) + 1 ≠ 0) ∧
      ((a : ℂ) * z + ((b : ℂ) + T)⁻¹)⁻¹ = ((b : ℂ) + T) / ((a : ℂ) * z * ((b : ℂ) + T) + 1) := by
  have hpoly : (a : ℂ) * z * ((b : ℂ) + T) + 1 ≠ 0 := by
    intro h0
    apply hv
    have hmul : ((a : ℂ) * z + ((b : ℂ) + T)⁻¹) * ((b : ℂ) + T) = 0 := by
      calc ((a : ℂ) * z + ((b : ℂ) + T)⁻¹) * ((b : ℂ) + T)
          = (a : ℂ) * z * ((b : ℂ) + T) + (((b : ℂ) + T)⁻¹ * ((b : ℂ) + T)) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hu, h0]
    exact (mul_eq_zero.mp hmul).resolve_right hu
  refine ⟨hpoly, ?_⟩
  field_simp [hu, hpoly]

private lemma evalContractedTail_eq :
    ∀ (b_prev : ℝ), 0 < b_prev →
      ∀ (pairs : List (ℝ × ℝ)), (∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2) →
        ∀ {z : ℂ}, z.im ≠ 0 →
          evalContractedTail b_prev pairs z =
            evalPairsSFraction pairs z / ((b_prev : ℂ) + evalPairsSFraction pairs z)
  | _, _, [], _, _, _ => by simp [evalContractedTail]
  | b_prev, hb_prev, (a, b) :: rest, hpairs, z, hz => by
    obtain ⟨ha, hb⟩ := hpairs (a, b) (by simp)
    have hrest : ∀ p ∈ rest, 0 < p.1 ∧ 0 < p.2 := fun p hp => hpairs p (by simp [hp])
    have ih := evalContractedTail_eq b hb rest hrest hz
    have hu : (b : ℂ) + evalPairsSFraction rest z ≠ 0 :=
      evalPairsSFraction_add_pos_ne_zero rest hrest hb hz
    have hv : (a : ℂ) * z + ((b : ℂ) + evalPairsSFraction rest z)⁻¹ ≠ 0 :=
      evalPairsSFraction_denom_ne_zero ha hb rest hrest hz
    obtain ⟨hpoly, hF_eq⟩ := sfraction_step_eq_div hu hv
    have hF_ne : evalPairsSFraction ((a, b) :: rest) z ≠ 0 := by
      rw [evalPairsSFraction_cons, hF_eq]
      exact div_ne_zero hu hpoly
    have hbF : (b_prev : ℂ) + evalPairsSFraction ((a, b) :: rest) z ≠ 0 :=
      evalPairsSFraction_add_pos_ne_zero ((a, b) :: rest) hpairs hb_prev hz
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hbprevC : (b_prev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_prev.ne'
    have hden_id :
        z + ((((b_prev * a)⁻¹ + (a * b)⁻¹ : ℝ) : ℂ)) -
            (((a * b)⁻¹ : ℝ) : ℂ) *
              (evalPairsSFraction rest z / ((b : ℂ) + evalPairsSFraction rest z)) =
          ((b_prev : ℂ) + evalPairsSFraction ((a, b) :: rest) z) /
            ((b_prev : ℂ) * (a : ℂ) * evalPairsSFraction ((a, b) :: rest) z) := by
      rw [evalPairsSFraction_cons, hF_eq]
      simp only [Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_mul]
      set T : ℂ := evalPairsSFraction rest z
      set P : ℂ := (a : ℂ) * z * ((b : ℂ) + T) + 1
      have hd1 : (b_prev : ℂ) * (a : ℂ) ≠ 0 := mul_ne_zero hbprevC haC
      have hd2 : (a : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero haC hbC
      have hd3 : (b_prev : ℂ) * (a : ℂ) * (((b : ℂ) + T) / P) ≠ 0 :=
        mul_ne_zero hd1 (div_ne_zero hu hpoly)
      rw [eq_div_iff hd3]
      refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hbC) (mul_ne_zero hu hpoly)) ?_
      have hc1 : ((b_prev : ℂ) * (a : ℂ))⁻¹ * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) +
        T) * P)) =
          (b : ℂ) * ((b : ℂ) + T) * P := by
        calc ((b_prev : ℂ) * (a : ℂ))⁻¹ * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P))
            = (((b_prev : ℂ) * (a : ℂ))⁻¹ * ((b_prev : ℂ) * (a : ℂ))) * ((b : ℂ) * ((b : ℂ) +
              T) * P) := by ring
          _ = (b : ℂ) * ((b : ℂ) + T) * P := by rw [inv_mul_cancel₀ hd1, one_mul]
      have hc2 : ((a : ℂ) * (b : ℂ))⁻¹ * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) +
        T) * P)) =
          (b_prev : ℂ) * ((b : ℂ) + T) * P := by
        calc ((a : ℂ) * (b : ℂ))⁻¹ * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P))
            = (((a : ℂ) * (b : ℂ))⁻¹ * ((a : ℂ) * (b : ℂ))) * ((b_prev : ℂ) * ((b : ℂ) +
              T) * P) := by ring
          _ = (b_prev : ℂ) * ((b : ℂ) + T) * P := by rw [inv_mul_cancel₀ hd2, one_mul]
      have hc3 : (((a : ℂ) * (b : ℂ))⁻¹ * (T / ((b : ℂ) + T))) *
          (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P)) =
          (b_prev : ℂ) * T * P := by
        calc (((a : ℂ) * (b : ℂ))⁻¹ * (T / ((b : ℂ) + T))) *
              (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P))
            = (((a : ℂ) * (b : ℂ))⁻¹ * ((a : ℂ) * (b : ℂ))) *
                (T / ((b : ℂ) + T) * ((b : ℂ) + T)) * ((b_prev : ℂ) * P) := by ring
          _ = (b_prev : ℂ) * T * P := by
                rw [inv_mul_cancel₀ hd2, div_mul_cancel₀ _ hu, one_mul]
                ring
      have hc5 : (((b : ℂ) + T) / P) * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P)) =
          (b_prev : ℂ) * (a : ℂ) * (b : ℂ) * ((b : ℂ) + T) ^ 2 := by
        calc (((b : ℂ) + T) / P) * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P))
            = (b_prev : ℂ) * (a : ℂ) * (b : ℂ) * ((b : ℂ) + T) * (((b : ℂ) + T) / P * P) := by ring
          _ = (b_prev : ℂ) * (a : ℂ) * (b : ℂ) * ((b : ℂ) + T) ^ 2 := by
                rw [div_mul_cancel₀ _ hpoly]
                ring
      calc (z + (((b_prev : ℂ) * (a : ℂ))⁻¹ + ((a : ℂ) * (b : ℂ))⁻¹) -
              ((a : ℂ) * (b : ℂ))⁻¹ * (T / ((b : ℂ) + T))) *
            ((b_prev : ℂ) * (a : ℂ) * (((b : ℂ) + T) / P)) *
            (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P))
          = (z * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P)) +
              (((b_prev : ℂ) * (a : ℂ))⁻¹ * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) +
                T) * P))) +
              (((a : ℂ) * (b : ℂ))⁻¹ * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P))) -
              ((((a : ℂ) * (b : ℂ))⁻¹ * (T / ((b : ℂ) + T))) *
                (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P)))) *
              ((b_prev : ℂ) * (a : ℂ) * (((b : ℂ) + T) / P)) := by ring
        _ = (z * (b_prev : ℂ) * (a : ℂ) * (b : ℂ) * ((b : ℂ) + T) * P +
              (b : ℂ) * ((b : ℂ) + T) * P + (b_prev : ℂ) * ((b : ℂ) + T) * P -
              (b_prev : ℂ) * T * P) *
              ((b_prev : ℂ) * (a : ℂ) * (((b : ℂ) + T) / P)) := by
              rw [hc1, hc2, hc3]; ring
        _ = (b : ℂ) * P * ((b_prev : ℂ) * P + ((b : ℂ) + T)) *
              ((b_prev : ℂ) * (a : ℂ) * (((b : ℂ) + T) / P)) := by
              simp only [P]; ring
        _ = (b_prev : ℂ) * (a : ℂ) * (b : ℂ) * ((b_prev : ℂ) * P + ((b : ℂ) + T)) *
              (((b : ℂ) + T) / P * P) := by ring
        _ = (b_prev : ℂ) * (a : ℂ) * (b : ℂ) * ((b : ℂ) + T) *
              ((b_prev : ℂ) * P + ((b : ℂ) + T)) := by
              rw [div_mul_cancel₀ _ hpoly]; ring
        _ = (b_prev : ℂ) * (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P)) +
              (((b : ℂ) + T) / P) *
                (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P)) := by
              rw [hc5]; ring
        _ = ((b_prev : ℂ) + ((b : ℂ) + T) / P) *
              (((b_prev : ℂ) * (a : ℂ) * (b : ℂ)) * (((b : ℂ) + T) * P)) := by ring
    simp only [evalContractedTail, ih]
    rw [hden_id]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp [haC, hbprevC, hF_ne, hbF]

/-- **Stieltjes Even-Part Contraction (`RationalFunction11.tex`, lines 886–890)**:
for any positive parameter pairs `a_j, b_j > 0` and any `z : ℂ` with `z.im ≠ 0`, the pair-indexed
S-fraction equals the contracted J-fraction `evalContractedJFraction pairs z`. -/
theorem evalPairsSFraction_eq_evalContractedJFraction (pairs : List (ℝ × ℝ))
    (hpairs : ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2) {z : ℂ} (hz : z.im ≠ 0) :
    evalPairsSFraction pairs z = evalContractedJFraction pairs z := by
  cases pairs with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨a₀, b₀⟩
    obtain ⟨ha₀, hb₀⟩ := hpairs (a₀, b₀) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 ∧ 0 < q.2 := fun q hq => hpairs q (by simp [hq])
    have htail := evalContractedTail_eq b₀ hb₀ rest hrest hz
    have hu : (b₀ : ℂ) + evalPairsSFraction rest z ≠ 0 :=
      evalPairsSFraction_add_pos_ne_zero rest hrest hb₀ hz
    have hv : (a₀ : ℂ) * z + ((b₀ : ℂ) + evalPairsSFraction rest z)⁻¹ ≠ 0 :=
      evalPairsSFraction_denom_ne_zero ha₀ hb₀ rest hrest hz
    obtain ⟨hpoly, hF_eq⟩ := sfraction_step_eq_div hu hv
    have ha₀C : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
    have hb₀C : (b₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₀.ne'
    have hd1 : (a₀ : ℂ) * (b₀ : ℂ) ≠ 0 := mul_ne_zero ha₀C hb₀C
    have hden_ne :
        z + (((a₀ * b₀)⁻¹ : ℝ) : ℂ) -
            (((a₀ * b₀)⁻¹ : ℝ) : ℂ) *
              (evalPairsSFraction rest z / ((b₀ : ℂ) + evalPairsSFraction rest z)) ≠ 0 := by
      intro h0
      have hmul : (z + (((a₀ * b₀)⁻¹ : ℝ) : ℂ) -
          (((a₀ * b₀)⁻¹ : ℝ) : ℂ) *
            (evalPairsSFraction rest z / ((b₀ : ℂ) + evalPairsSFraction rest z))) *
          ((a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + evalPairsSFraction rest z)) = 0 := by
        rw [h0, zero_mul]
      have hsimp : (z + (((a₀ * b₀)⁻¹ : ℝ) : ℂ) -
          (((a₀ * b₀)⁻¹ : ℝ) : ℂ) *
            (evalPairsSFraction rest z / ((b₀ : ℂ) + evalPairsSFraction rest z))) *
          ((a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + evalPairsSFraction rest z)) =
          (b₀ : ℂ) * ((a₀ : ℂ) * z * ((b₀ : ℂ) + evalPairsSFraction rest z) + 1) := by
        simp only [Complex.ofReal_inv, Complex.ofReal_mul]
        field_simp [hd1, hu]
        ring
      rw [hsimp] at hmul
      exact mul_ne_zero hb₀C hpoly hmul
    simp only [evalPairsSFraction_cons, evalContractedJFraction, htail]
    rw [hF_eq, eq_div_iff hden_ne]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul]
    set T : ℂ := evalPairsSFraction rest z
    set P : ℂ := (a₀ : ℂ) * z * ((b₀ : ℂ) + T) + 1
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha₀C hb₀C) (mul_ne_zero hu hpoly)) ?_
    have hc1 : ((b₀ : ℂ) + T) / P *
        ((z + ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ - ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * (T / ((b₀ : ℂ) + T))) *
          ((a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + T))) =
        (b₀ : ℂ) * ((b₀ : ℂ) + T) := by
      have hmid : (z + ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ - ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * (T / ((b₀ : ℂ) + T))) *
          ((a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + T)) = (b₀ : ℂ) * P := by
        calc (z + ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ - ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * (T / ((b₀ : ℂ) + T))) *
              ((a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + T))
            = z * (a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + T) +
                (((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * ((a₀ : ℂ) * (b₀ : ℂ))) * ((b₀ : ℂ) + T) -
                (((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * ((a₀ : ℂ) * (b₀ : ℂ))) *
                  (T / ((b₀ : ℂ) + T) * ((b₀ : ℂ) + T)) := by ring
          _ = z * (a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + T) + ((b₀ : ℂ) + T) - T := by
                rw [inv_mul_cancel₀ hd1, div_mul_cancel₀ _ hu, one_mul, one_mul]
          _ = (b₀ : ℂ) * P := by simp only [P]; ring
      calc ((b₀ : ℂ) + T) / P *
            ((z + ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ - ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * (T / ((b₀ : ℂ) + T))) *
              ((a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + T)))
          = ((b₀ : ℂ) + T) / P * ((b₀ : ℂ) * P) := by rw [hmid]
        _ = (b₀ : ℂ) * (((b₀ : ℂ) + T) / P * P) := by ring
        _ = (b₀ : ℂ) * ((b₀ : ℂ) + T) := by rw [div_mul_cancel₀ _ hpoly]
    have hc2 : (a₀ : ℂ)⁻¹ * (((a₀ : ℂ) * (b₀ : ℂ)) * (((b₀ : ℂ) + T) * P)) =
        (b₀ : ℂ) * ((b₀ : ℂ) + T) * P := by
      calc (a₀ : ℂ)⁻¹ * (((a₀ : ℂ) * (b₀ : ℂ)) * (((b₀ : ℂ) + T) * P))
          = ((a₀ : ℂ)⁻¹ * (a₀ : ℂ)) * ((b₀ : ℂ) * ((b₀ : ℂ) + T) * P) := by ring
        _ = (b₀ : ℂ) * ((b₀ : ℂ) + T) * P := by rw [inv_mul_cancel₀ ha₀C, one_mul]
    calc ((b₀ : ℂ) + T) / P *
          (z + ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ - ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * (T / ((b₀ : ℂ) + T))) *
          (((a₀ : ℂ) * (b₀ : ℂ)) * (((b₀ : ℂ) + T) * P))
        = ((b₀ : ℂ) + T) / P *
            ((z + ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ - ((a₀ : ℂ) * (b₀ : ℂ))⁻¹ * (T / ((b₀ : ℂ) + T))) *
              ((a₀ : ℂ) * (b₀ : ℂ) * ((b₀ : ℂ) + T))) * P := by ring
      _ = (b₀ : ℂ) * ((b₀ : ℂ) + T) * P := by rw [hc1]
      _ = (a₀ : ℂ)⁻¹ * (((a₀ : ℂ) * (b₀ : ℂ)) * (((b₀ : ℂ) + T) * P)) := hc2.symm

end SFractionContraction

end Papers.arxiv_2206_02926
