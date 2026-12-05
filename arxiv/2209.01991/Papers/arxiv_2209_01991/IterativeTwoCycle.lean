module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Michael Engel, Sergei Sergeev,
   "Bounding the row sum arithmetic mean by Perron roots of row-permuted matrices",
   arXiv:2209.01991 (v1), https://arxiv.org/abs/2209.01991, DOI:
   https://doi.org/10.1016/j.laa.2023.05.014. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01991.IterativeSteps

/-!
# Non-Terminating 2-Cycle Witness for Repaired Minimization

Concrete `4 × 4` fully indecomposable counterexample refuting termination of the repaired
ascending-alignment Perron-root minimization algorithm (Algorithm 2) when zero
entries are allowed in Section 4 of `main.tex` (`arXiv:2209.01991v1`,
lines 1022–1053 and 1109).

## Main declarations

* `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_min_twoCycle_fin_four`: `4 × 4` fully
  indecomposable matrix on which repaired ascending-alignment minimization enters a non-terminating
  `2`-cycle `C₁ → C₂ → C₁ → ⋯` with `P ≠ 1` at every step.
* `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_nonterminating_isMinExecTrace_fin_four`:
  `4 × 4` fully indecomposable witness admitting a valid `IsMinExecTrace` initialized with antitone
  Euclidean row norms that never terminates (`Pseq t ≠ 1` for all `t : ℕ`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.01991v1`), Section 4,
Algorithm 2 (`\label{a:min}`, lines 1022–1043) and the termination claim at lines 1052–1053 and
1109:
* `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_min_twoCycle_fin_four`,
* `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_nonterminating_isMinExecTrace_fin_four`.

## Formalization Notes

Documents Erratum 2c in `main.tex` (Section 4, lines 1027,
1052–1053, 1109): with zero entries allowed, even repairing Steps 6–8 of Algorithm 2 to sort
`P *ᵥ x` in ascending (`Monotone`) order fails to guarantee termination for fully indecomposable
inputs, entering an infinite `2`-cycle `C₁ → C₂ → C₁ → ⋯` with `Pseq t ≠ 1` for every `t : ℕ`.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Private permutation and row-norm sorting helpers -/

section Helpers

private theorem antitone_fin_of_le_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, f i.succ ≤ f i.castSucc) : Antitone f := by
  have hm : Monotone (fun k ↦ -f k) := Fin.monotone_iff_le_succ.mpr fun i ↦ neg_le_neg (h i)
  simpa using hm.neg

private theorem strictAnti_fin_of_lt_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, f i.succ < f i.castSucc) : StrictAnti f := by
  have hm : StrictMono (fun k ↦ -f k) := Fin.strictMono_iff_lt_succ.mpr fun i ↦ neg_lt_neg (h i)
  simpa using hm.neg

private theorem permMatrix_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (σ.permMatrix ℝ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private theorem mul_permMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (M * σ.permMatrix ℝ) i j = M i (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (by simp [← h])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

private theorem permMatrix_mul_row {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (σ.permMatrix ℝ * M) i = M (σ i) :=
  funext fun j ↦ permMatrix_mul_apply σ M i j

private theorem perm_eq_one_of_strictMono {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ : StrictMono τ) : τ = 1 := by
  have hle_of_strictMono {π : Equiv.Perm (Fin n)} (hπ : StrictMono π) (i : Fin n) :
      i ≤ π i :=
    WellFoundedLT.induction (motive := fun k ↦ k ≤ π k) i fun j ih ↦ by
      by_contra hlt
      rw [not_le] at hlt
      exact (hπ hlt).not_ge (ih (π j) hlt)
  have hτ_inv : StrictMono (τ⁻¹ : Equiv.Perm (Fin n)) := fun a b hab ↦ by
    by_contra hge
    rw [not_lt] at hge
    exact hab.not_ge (by simpa using hτ.monotone hge)
  exact Equiv.ext fun i ↦ (le_antisymm (hle_of_strictMono hτ i)
    (by simpa using hle_of_strictMono hτ_inv (τ i))).symm

private theorem perm_eq_of_strictMono_comp_of_monotone_comp {n : ℕ} {f : Fin n → ℝ}
    {σ₀ σ : Equiv.Perm (Fin n)} (h₀ : StrictMono (f ∘ σ₀)) (h : Monotone (f ∘ σ)) :
    σ = σ₀ := by
  have hτ : StrictMono (σ₀⁻¹ * σ) := fun i j hij ↦ by
    by_contra hge
    rw [not_lt] at hge
    have h1 : f (σ j) ≤ f (σ i) := by
      simpa [Function.comp_apply] using h₀.monotone hge
    have h2 : f (σ i) ≤ f (σ j) := h hij.le
    have heq : (f ∘ σ₀) (σ₀⁻¹ (σ i)) = (f ∘ σ₀) (σ₀⁻¹ (σ j)) := by
      simp [Function.comp_apply, le_antisymm h2 h1]
    exact hij.ne (σ.injective (σ₀⁻¹.injective (h₀.injective heq)))
  exact (inv_mul_eq_one.mp (perm_eq_one_of_strictMono hτ)).symm

private theorem perm_eq_of_strictAnti_comp_of_antitone_comp {n : ℕ} {f : Fin n → ℝ}
    {σ₀ σ : Equiv.Perm (Fin n)} (h₀ : StrictAnti (f ∘ σ₀)) (h : Antitone (f ∘ σ)) :
    σ = σ₀ :=
  perm_eq_of_strictMono_comp_of_monotone_comp (f := fun i ↦ -f i)
    (fun _ _ hij ↦ neg_lt_neg (h₀ hij)) (fun _ _ hij ↦ neg_le_neg (h hij))

private theorem isPermutationMatrix_and_monotone_mulVec_iff {n : ℕ} {x : Fin n → ℝ}
    {σ₀ : Equiv.Perm (Fin n)} (h₀ : StrictMono (x ∘ σ₀)) (P : Matrix (Fin n) (Fin n) ℝ) :
    (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ↔ P = σ₀.permMatrix ℝ := by
  constructor
  · rintro ⟨hP, hmono⟩
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
    rw [permMatrix_mulVec] at hmono
    rw [perm_eq_of_strictMono_comp_of_monotone_comp h₀ hmono]
  · rintro rfl
    refine ⟨(isPermutationMatrix_def _).mpr ⟨σ₀, rfl⟩, ?_⟩
    rw [permMatrix_mulVec]
    exact h₀.monotone

private theorem toLp_norm_lt_iff_sum_sq_lt {n : ℕ} {u w : Fin n → ℝ} :
    ‖WithLp.toLp 2 u‖ < ‖WithLp.toLp 2 w‖ ↔ ∑ j, (u j) ^ 2 < ∑ j, (w j) ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u),
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 w)]

private theorem isPermutationMatrix_and_antitone_rowNorm_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {σ₀ : Equiv.Perm (Fin n)}
    (h₀ : StrictAnti fun i ↦ ∑ j, (M (σ₀ i) j) ^ 2) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Q.IsPermutationMatrix ∧ Antitone fun i ↦ ‖WithLp.toLp 2 ((Q * M) i)‖) ↔
      Q = σ₀.permMatrix ℝ := by
  have h₀' : StrictAnti ((fun i ↦ ‖WithLp.toLp 2 (M i)‖) ∘ σ₀) :=
    fun a b hab ↦ toLp_norm_lt_iff_sum_sq_lt.mpr (h₀ hab)
  constructor
  · rintro ⟨hQ, hanti⟩
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
    have hcomp : Antitone ((fun i ↦ ‖WithLp.toLp 2 (M i)‖) ∘ σ) := by
      simpa [Function.comp_def, permMatrix_mul_row] using hanti
    rw [perm_eq_of_strictAnti_comp_of_antitone_comp h₀' hcomp]
  · rintro rfl
    refine ⟨(isPermutationMatrix_def _).mpr ⟨σ₀, rfl⟩, ?_⟩
    simpa [Function.comp_def, permMatrix_mul_row] using h₀'.antitone

private theorem rowSortDesc_eq_of_mem_of_antitone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ rowPermutedSet A) (hanti : ∀ i, Antitone (B i)) :
    rowSortDesc A = B := by
  rw [← rowSortDesc_eq_of_mem_rowPermutedSet hB]
  ext i j
  have hrev_mono : Monotone (B i ∘ ⇑Fin.revPerm) := (hanti i).comp Fin.rev_anti
  have hcomp : B i ∘ ⇑Fin.revPerm = B i ∘ ⇑(Tuple.sort (B i)) :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr hrev_mono
  have hj := congrFun hcomp (Fin.rev j)
  simpa [Function.comp_apply, Fin.rev_rev, rowSortDesc_apply] using hj.symm

end Helpers

/-! ### 2. `4 × 4` non-terminating 2-cycle witness (Erratum 2c) -/

section TwoCycle

private theorem isFullyIndecomposable_twoCycle_witness :
    IsFullyIndecomposable
      (Matrix.of ![![(0 : ℝ), 20, 10, 1], ![10, 0, 5, 5], ![0, 0, 10, 1], ![1, 1, 0, 0]] :
        Matrix (Fin 4) (Fin 4) ℝ) := by
  classical
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![(0 : ℝ), 20, 10, 1], ![10, 0, 5, 5], ![0, 0, 10, 1], ![1, 1, 0, 0]]
  let B : Fin 4 → Fin 4 → Bool :=
    ![![false, true, true, true], ![true, false, true, true],
      ![false, false, true, true], ![true, true, false, false]]
  have hBA : ∀ i j : Fin 4, B i j = true ↔ 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hAnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hexpB : ∀ S : Finset (Fin 4), S.Nonempty → S.card < 4 →
      S.card < (Finset.univ.filter fun j ↦ ∃ i ∈ S, B i j = true).card := by
    decide
  rw [isFullyIndecomposable_iff]
  intro P Q hP hQ
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
  obtain ⟨τ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
  let M : Matrix (Fin 4) (Fin 4) ℝ := σ.permMatrix ℝ * A * τ.permMatrix ℝ
  have hM_eq : ∀ i j, M i j = A (σ i) (τ⁻¹ j) := fun i j ↦ by
    change (σ.permMatrix ℝ * A * τ.permMatrix ℝ) i j = A (σ i) (τ⁻¹ j)
    rw [mul_permMatrix_apply, permMatrix_mul_apply]
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ hM_eq i j ▸ hAnn _ _
  have hexpM : ∀ U : Finset (Fin 4), U.Nonempty → U.card < 4 →
      U.card < (Finset.univ.filter fun j ↦ ∃ i ∈ U, 0 < M i j).card := by
    intro U hU_ne hU_lt
    let S : Finset (Fin 4) := U.map σ.toEmbedding
    have hS_card : S.card = U.card := Finset.card_map _
    have hS_ne : S.Nonempty := hU_ne.map
    let NA : Finset (Fin 4) := Finset.univ.filter fun k ↦ ∃ s ∈ S, B s k = true
    let NM : Finset (Fin 4) := Finset.univ.filter fun j ↦ ∃ i ∈ U, 0 < M i j
    have hmap : NA.map τ.toEmbedding = NM := by
      ext j
      simp only [NA, NM, S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨k, ⟨_, ⟨i, hiU, rfl⟩, hBk⟩, rfl⟩
        exact ⟨i, hiU, by rw [hM_eq]; simpa using (hBA (σ i) k).mp hBk⟩
      · rintro ⟨i, hiU, hij⟩
        exact ⟨τ⁻¹ j, ⟨σ i, ⟨i, hiU, rfl⟩, (hBA (σ i) (τ⁻¹ j)).mpr (hM_eq i j ▸ hij)⟩,
          by simp⟩
    calc U.card = S.card := hS_card.symm
      _ < NA.card := hexpB S hS_ne (hS_card ▸ hU_lt)
      _ = (NA.map τ.toEmbedding).card := (Finset.card_map _).symm
      _ = NM.card := congrArg Finset.card hmap
  refine (isIrreducible_iff_forall_hasAccess hM_nn).mpr fun i₀ ↦ ?_
  have h1_lt : 1 < (Finset.univ.filter fun j ↦ ∃ i ∈ ({i₀} : Finset (Fin 4)), 0 < M i j).card := by
    simpa using hexpM {i₀} (Finset.singleton_nonempty i₀) (by simp)
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one h1_lt)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    exists_eq_left] at hj₁
  let R : Finset (Fin 4) := Finset.univ.filter fun j ↦ HasAccess M i₀ j
  have hR_ne : R.Nonempty :=
    ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hasAccess_of_pos hj₁⟩⟩
  have hR_closed : (Finset.univ.filter fun j ↦ ∃ i ∈ R, 0 < M i j) ⊆ R := by
    intro j hj
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨i, hi_acc, hij_pos⟩ := hj
    exact hi_acc.trans hM_nn (hasAccess_of_pos hij_pos)
  have hR_card_ge : 4 ≤ R.card := by
    by_contra! hlt
    exact (hexpM R hR_ne hlt).not_ge (Finset.card_le_card hR_closed)
  have hR_univ : R = Finset.univ :=
    Finset.eq_univ_of_card R (le_antisymm (Finset.card_le_univ R) hR_card_ge)
  intro j
  have hjR : j ∈ R := hR_univ ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hjR).2

private def twoCycleC0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(20 : ℝ), 10, 1, 0], ![10, 5, 5, 0], ![10, 1, 0, 0], ![1, 1, 0, 0]]

private def twoCycleC1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 : ℝ), 1, 0, 0], ![10, 1, 0, 0], ![10, 5, 5, 0], ![20, 10, 1, 0]]

private def twoCycleC2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(10 : ℝ), 1, 0, 0], ![1, 1, 0, 0], ![20, 10, 1, 0], ![10, 5, 5, 0]]

private def twoCyclePerm : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private theorem twoCycleC0_eigenvector_order {x₀ : Fin 4 → ℝ}
    (hx₀ : IsPerronEigenvector twoCycleC0 x₀) :
    x₀ 3 < x₀ 2 ∧ x₀ 2 < x₀ 1 ∧ x₀ 1 < x₀ 0 ∧ ¬ Monotone x₀ ∧
      ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
        (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x₀)) ↔ P = Fin.revPerm.permMatrix ℝ := by
  have hC₀_nn : ∀ i j, 0 ≤ twoCycleC0 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoCycleC0]
  have hρC₀ : (25 : ℝ) ≤ perronRoot twoCycleC0 := by
    let v₀ : Fin 4 → ℝ := ![2, 1, 0, 0]
    have hv₀_nn : 0 ≤ v₀ := by intro i; fin_cases i <;> norm_num [v₀]
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v₀] at h0
    refine le_perronRoot_of_smul_le_mulVec hC₀_nn hv₀_nn hv₀_ne ?_
    intro i; fin_cases i <;> norm_num [twoCycleC0, v₀, mulVec, dotProduct, Fin.sum_univ_four]
  have hn0 : 0 ≤ x₀ 0 := hx₀.nonneg 0
  have hn1 : 0 ≤ x₀ 1 := hx₀.nonneg 1
  have hn2 : 0 ≤ x₀ 2 := hx₀.nonneg 2
  have hn3 : 0 ≤ x₀ 3 := hx₀.nonneg 3
  have h0 : 20 * x₀ 0 + 10 * x₀ 1 + x₀ 2 = perronRoot twoCycleC0 * x₀ 0 := by
    simpa [twoCycleC0, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₀.mulVec_eq 0
  have h1 : 10 * x₀ 0 + 5 * x₀ 1 + 5 * x₀ 2 = perronRoot twoCycleC0 * x₀ 1 := by
    simpa [twoCycleC0, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₀.mulVec_eq 1
  have h2 : 10 * x₀ 0 + x₀ 1 = perronRoot twoCycleC0 * x₀ 2 := by
    simpa [twoCycleC0, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₀.mulVec_eq 2
  have h3 : x₀ 0 + x₀ 1 = perronRoot twoCycleC0 * x₀ 3 := by
    simpa [twoCycleC0, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₀.mulVec_eq 3
  have hx₀0_pos : 0 < x₀ 0 := by
    refine hn0.lt_of_ne' fun (hz0 : x₀ 0 = 0) ↦ hx₀.ne_zero ?_
    have hz1 : x₀ 1 = 0 := by nlinarith
    have hz2 : x₀ 2 = 0 := by nlinarith
    have hz3 : x₀ 3 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3]
  have hlt32 : x₀ 3 < x₀ 2 := by nlinarith
  have hlt21 : x₀ 2 < x₀ 1 := by nlinarith
  have hlt10 : x₀ 1 < x₀ 0 := by nlinarith
  have hnot_mono : ¬ Monotone x₀ := fun hm ↦ (hm (by decide : (0 : Fin 4) ≤ 1)).not_gt hlt10
  have hstrict : StrictMono (x₀ ∘ Fin.revPerm) := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    fin_cases k
    · simpa [Function.comp_apply] using hlt32
    · simpa [Function.comp_apply] using hlt21
    · simpa [Function.comp_apply] using hlt10
  exact ⟨hlt32, hlt21, hlt10, hnot_mono, isPermutationMatrix_and_monotone_mulVec_iff hstrict⟩

private theorem twoCycleC1_perronRoot_and_eigenvector :
    perronRoot twoCycleC1 = 5 ∧
    IsPerronEigenvector twoCycleC1 ![0, 0, 5, 1] ∧
    ∀ x₁ : Fin 4 → ℝ, IsPerronEigenvector twoCycleC1 x₁ →
      (∃ c : ℝ, 0 < c ∧ x₁ = c • ![0, 0, 5, 1]) ∧
        ¬ Monotone x₁ ∧ Monotone (twoCyclePerm.permMatrix ℝ *ᵥ x₁) := by
  have hC₁_nn : ∀ i j, 0 ≤ twoCycleC1 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoCycleC1]
  let u₁ : Fin 4 → ℝ := ![0, 0, 5, 1]
  have hu₁_nn : 0 ≤ u₁ := by intro i; fin_cases i <;> norm_num [u₁]
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; norm_num [u₁] at h2
  have hC₁u₁ : twoCycleC1 *ᵥ u₁ = (5 : ℝ) • u₁ := by
    ext i; fin_cases i <;> norm_num [twoCycleC1, u₁, mulVec, dotProduct, Fin.sum_univ_four]
  have hρC₁ : perronRoot twoCycleC1 = 5 := by
    refine le_antisymm ?_ (le_perronRoot_of_smul_le_mulVec hC₁_nn hu₁_nn hu₁_ne hC₁u₁.symm.le)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / 60
    have hε : 0 < ε := by positivity
    let v : Fin 4 → ℝ := ![ε, 4 * ε, 5, 1]
    have hv_pos : ∀ i, 0 < v i := by intro i; fin_cases i <;> (dsimp [v]; positivity)
    have hv_ne : v ≠ 0 := fun h ↦ (hv_pos 0).ne' (congrFun h 0)
    have hC₁v : twoCycleC1 *ᵥ v ≤ (5 + δ) • v := by
      intro i
      fin_cases i <;>
        (dsimp only; norm_num [twoCycleC1, v, ε, mulVec, dotProduct, Fin.sum_univ_four]; nlinarith)
    exact perronRoot_le_of_mulVec_le_smul hC₁_nn hv_pos hv_ne hC₁v
  refine ⟨hρC₁, isPerronEigenvector_iff.mpr ⟨hu₁_nn, hu₁_ne, by rw [hρC₁]; exact hC₁u₁⟩,
    fun x₁ hx₁ ↦ ?_⟩
  have hmul := hx₁.mulVec_eq
  rw [hρC₁] at hmul
  have h0 : x₁ 0 + x₁ 1 = 5 * x₁ 0 := by
    simpa [twoCycleC1, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmul 0
  have h1 : 10 * x₁ 0 + x₁ 1 = 5 * x₁ 1 := by
    simpa [twoCycleC1, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmul 1
  have h3 : 20 * x₁ 0 + 10 * x₁ 1 + x₁ 2 = 5 * x₁ 3 := by
    simpa [twoCycleC1, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmul 3
  have hz0 : x₁ 0 = 0 := by linarith
  have hz1 : x₁ 1 = 0 := by linarith
  have hz2 : x₁ 2 = 5 * x₁ 3 := by linarith
  let c : ℝ := x₁ 3
  have hscale : x₁ = c • u₁ := by ext i; fin_cases i <;> simp [c, u₁, hz0, hz1, hz2, mul_comm]
  have hc_pos : 0 < c :=
    (hx₁.nonneg 3).lt_of_ne' fun (hcz : c = 0) ↦ hx₁.ne_zero (by rw [hscale, hcz, zero_smul])
  have hnot_mono : ¬ Monotone x₁ := fun hm ↦ by
    have hle : x₁ 2 ≤ x₁ 3 := hm (by decide : (2 : Fin 4) ≤ 3)
    have hc_eq : x₁ 3 = c := rfl
    linarith
  have hmono_P₁ : Monotone (twoCyclePerm.permMatrix ℝ *ᵥ x₁) := by
    rw [permMatrix_mulVec, hscale]
    refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    fin_cases k <;> simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, twoCyclePerm,
      Equiv.Perm.coe_mul, Equiv.swap_apply_def, u₁] <;> norm_num <;> linarith
  exact ⟨⟨c, hc_pos, hscale⟩, hnot_mono, hmono_P₁⟩

private theorem twoCycleC2_eigenvector_order {x₂ : Fin 4 → ℝ}
    (hx₂ : IsPerronEigenvector twoCycleC2 x₂) :
    x₂ 1 < x₂ 0 ∧ x₂ 0 < x₂ 3 ∧ x₂ 3 < x₂ 2 ∧ ¬ Monotone x₂ ∧
      ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
        (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x₂)) ↔ P = twoCyclePerm.permMatrix ℝ := by
  have hC₂_nn : ∀ i j, 0 ≤ twoCycleC2 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoCycleC2]
  have hρC₂ : (10 : ℝ) ≤ perronRoot twoCycleC2 := by
    let w : Fin 4 → ℝ := ![1, 0, 2, 1]
    have hw_nn : 0 ≤ w := by intro i; fin_cases i <;> norm_num [w]
    have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [w] at h0
    refine le_perronRoot_of_smul_le_mulVec hC₂_nn hw_nn hw_ne ?_
    intro i; fin_cases i <;> norm_num [twoCycleC2, w, mulVec, dotProduct, Fin.sum_univ_four]
  have hn0 : 0 ≤ x₂ 0 := hx₂.nonneg 0
  have hn1 : 0 ≤ x₂ 1 := hx₂.nonneg 1
  have hn2 : 0 ≤ x₂ 2 := hx₂.nonneg 2
  have hn3 : 0 ≤ x₂ 3 := hx₂.nonneg 3
  have h0 : 10 * x₂ 0 + x₂ 1 = perronRoot twoCycleC2 * x₂ 0 := by
    simpa [twoCycleC2, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₂.mulVec_eq 0
  have h1 : x₂ 0 + x₂ 1 = perronRoot twoCycleC2 * x₂ 1 := by
    simpa [twoCycleC2, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₂.mulVec_eq 1
  have h2 : 20 * x₂ 0 + 10 * x₂ 1 + x₂ 2 = perronRoot twoCycleC2 * x₂ 2 := by
    simpa [twoCycleC2, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₂.mulVec_eq 2
  have h3 : 10 * x₂ 0 + 5 * x₂ 1 + 5 * x₂ 2 = perronRoot twoCycleC2 * x₂ 3 := by
    simpa [twoCycleC2, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx₂.mulVec_eq 3
  have hx₂1_pos : 0 < x₂ 1 := by
    refine hn1.lt_of_ne' fun (hz1 : x₂ 1 = 0) ↦ hx₂.ne_zero ?_
    have hz0 : x₂ 0 = 0 := by nlinarith
    have hz2 : x₂ 2 = 0 := by nlinarith
    have hz3 : x₂ 3 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3]
  have hx₂2_pos : 0 < x₂ 2 := by nlinarith
  have hlt10 : x₂ 1 < x₂ 0 := by nlinarith
  have hlt03 : x₂ 0 < x₂ 3 := by nlinarith
  have hlt32 : x₂ 3 < x₂ 2 := by nlinarith
  have hnot_mono : ¬ Monotone x₂ := fun hm ↦ (hm (by decide : (0 : Fin 4) ≤ 1)).not_gt hlt10
  have hstrict : StrictMono (x₂ ∘ twoCyclePerm) := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    fin_cases k
    · simpa [Function.comp_apply, twoCyclePerm, Equiv.swap_apply_def] using hlt10
    · simpa [Function.comp_apply, twoCyclePerm, Equiv.swap_apply_def] using hlt03
    · simpa [Function.comp_apply, twoCyclePerm, Equiv.swap_apply_def] using hlt32
  exact ⟨hlt10, hlt03, hlt32, hnot_mono, isPermutationMatrix_and_monotone_mulVec_iff hstrict⟩

private theorem twoCycleSystem_spec :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(0 : ℝ), 20, 10, 1], ![10, 0, 5, 5], ![0, 0, 10, 1], ![1, 1, 0, 0]]
    let P₀ : Matrix (Fin 4) (Fin 4) ℝ := Fin.revPerm.permMatrix ℝ
    let P₁ : Matrix (Fin 4) (Fin 4) ℝ := twoCyclePerm.permMatrix ℝ
    IsFullyIndecomposable A ∧
    rowSortDesc A = twoCycleC0 ∧
    (∀ Q : Matrix (Fin 4) (Fin 4) ℝ,
      (Q.IsPermutationMatrix ∧ Antitone fun i ↦ ‖WithLp.toLp 2 ((Q * twoCycleC0) i)‖) ↔ Q = 1) ∧
    P₀.IsPermutationMatrix ∧
    P₀ ≠ 1 ∧
    (∀ x₀ : Fin 4 → ℝ, IsPerronEigenvector twoCycleC0 x₀ →
      x₀ 3 < x₀ 2 ∧ x₀ 2 < x₀ 1 ∧ x₀ 1 < x₀ 0 ∧ ¬ Monotone x₀ ∧
        ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
          (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x₀)) ↔ P = P₀) ∧
    P₀ * twoCycleC0 = twoCycleC1 ∧
    P₁.IsPermutationMatrix ∧
    P₁ ≠ 1 ∧
    P₁ * twoCycleC1 = twoCycleC2 ∧
    P₁ * twoCycleC2 = twoCycleC1 ∧
    P₁ * P₁ = 1 ∧
    perronRoot twoCycleC1 = 5 ∧
    IsPerronEigenvector twoCycleC1 ![0, 0, 5, 1] ∧
    (∀ x₁ : Fin 4 → ℝ, IsPerronEigenvector twoCycleC1 x₁ →
      (∃ c : ℝ, 0 < c ∧ x₁ = c • ![0, 0, 5, 1]) ∧ ¬ Monotone x₁ ∧ Monotone (P₁ *ᵥ x₁)) ∧
    (∀ x₂ : Fin 4 → ℝ, IsPerronEigenvector twoCycleC2 x₂ →
      x₂ 1 < x₂ 0 ∧ x₂ 0 < x₂ 3 ∧ x₂ 3 < x₂ 2 ∧ ¬ Monotone x₂ ∧
        ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
          (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x₂)) ↔ P = P₁) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![(0 : ℝ), 20, 10, 1], ![10, 0, 5, 5], ![0, 0, 10, 1], ![1, 1, 0, 0]]
  let P₀ : Matrix (Fin 4) (Fin 4) ℝ := Fin.revPerm.permMatrix ℝ
  let P₁ : Matrix (Fin 4) (Fin 4) ℝ := twoCyclePerm.permMatrix ℝ
  have hsort : rowSortDesc A = twoCycleC0 := by
    refine rowSortDesc_eq_of_mem_of_antitone ?_ fun i ↦ antitone_fin_of_le_succ fun k ↦ ?_
    · rw [mem_rowPermutedSet_iff]
      intro i
      fin_cases i
      · exact ⟨Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1,
          fun j ↦ by fin_cases j <;> norm_num [A, twoCycleC0, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 1 3,
          fun j ↦ by fin_cases j <;> norm_num [A, twoCycleC0, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3,
          fun j ↦ by fin_cases j <;> norm_num [A, twoCycleC0, Equiv.swap_apply_def]⟩
      · exact ⟨1, fun j ↦ by fin_cases j <;> norm_num [A, twoCycleC0]⟩
    · fin_cases i <;> fin_cases k <;> norm_num [twoCycleC0]
  have hQ₀ : ∀ Q : Matrix (Fin 4) (Fin 4) ℝ,
      (Q.IsPermutationMatrix ∧ Antitone fun i ↦ ‖WithLp.toLp 2 ((Q * twoCycleC0) i)‖) ↔ Q = 1 := by
    intro Q
    rw [← permMatrix_one]
    refine isPermutationMatrix_and_antitone_rowNorm_iff (σ₀ := 1) ?_ Q
    refine strictAnti_fin_of_lt_succ fun k ↦ ?_
    fin_cases k <;> norm_num [twoCycleC0, Fin.sum_univ_four]
  have hP₀_perm : P₀.IsPermutationMatrix := (isPermutationMatrix_def P₀).mpr ⟨Fin.revPerm, rfl⟩
  have hP₀_ne : P₀ ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [P₀, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h00
  have hP₀C₀ : P₀ * twoCycleC0 = twoCycleC1 := by
    ext i j
    change ((Fin.revPerm : Equiv.Perm (Fin 4)).permMatrix ℝ * twoCycleC0) i j = twoCycleC1 i j
    rw [permMatrix_mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [twoCycleC0, twoCycleC1]
  have hP₁_perm : P₁.IsPermutationMatrix := (isPermutationMatrix_def P₁).mpr ⟨twoCyclePerm, rfl⟩
  have hP₁_ne : P₁ ≠ 1 := fun h ↦ by
    have h0 := congrFun (congrArg (fun M ↦ M *ᵥ ![(0 : ℝ), 1, 2, 3]) h) 0
    change (twoCyclePerm.permMatrix ℝ *ᵥ ![(0 : ℝ), 1, 2, 3]) 0 =
      (1 *ᵥ ![(0 : ℝ), 1, 2, 3]) 0 at h0
    rw [permMatrix_mulVec, one_mulVec] at h0
    norm_num [Function.comp_apply, twoCyclePerm, Equiv.swap_apply_def] at h0
  have hP₁C₁ : P₁ * twoCycleC1 = twoCycleC2 := by
    ext i j
    change (twoCyclePerm.permMatrix ℝ * twoCycleC1) i j = twoCycleC2 i j
    rw [permMatrix_mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [twoCycleC1, twoCycleC2, twoCyclePerm, Equiv.swap_apply_def]
  have hP₁C₂ : P₁ * twoCycleC2 = twoCycleC1 := by
    ext i j
    change (twoCyclePerm.permMatrix ℝ * twoCycleC2) i j = twoCycleC1 i j
    rw [permMatrix_mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [twoCycleC1, twoCycleC2, twoCyclePerm, Equiv.swap_apply_def]
  have hP₁_sq : P₁ * P₁ = 1 := by
    ext i j
    change (twoCyclePerm.permMatrix ℝ * twoCyclePerm.permMatrix ℝ) i j =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    rw [permMatrix_mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [twoCyclePerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.swap_apply_def]
  obtain ⟨hρC₁, hu₁_perron, heig₁⟩ := twoCycleC1_perronRoot_and_eigenvector
  exact ⟨isFullyIndecomposable_twoCycle_witness, hsort, hQ₀, hP₀_perm, hP₀_ne,
    fun _ hx₀ ↦ twoCycleC0_eigenvector_order hx₀, hP₀C₀, hP₁_perm, hP₁_ne, hP₁C₁, hP₁C₂,
    hP₁_sq, hρC₁, hu₁_perron, heig₁, fun _ hx₂ ↦ twoCycleC2_eigenvector_order hx₂⟩

/-- Concrete `4 × 4` fully indecomposable counterexample showing that even after repairing the
minimization loop to sort `P *ᵥ x` in ascending (`Monotone`) order, full indecomposability of `A`
with zero entries allowed does not imply termination: from `C₀ = rowSortDesc A` and the unique
initial row-norm permutation `Q₀ = 1`, step `0` uniquely produces `C₁ = P₀ * C₀`, after which the
iteration enters an infinite `2`-cycle `C₁ → C₂ = P₁ * C₁ → P₁ * C₂ = C₁ → ⋯` with `P₁ ≠ 1`. -/
theorem exists_isFullyIndecomposable_min_twoCycle_fin_four :
    ∃ (A C₀ C₁ C₂ P₀ P₁ : Matrix (Fin 4) (Fin 4) ℝ),
      IsFullyIndecomposable A ∧
      rowSortDesc A = C₀ ∧
      (∀ Q : Matrix (Fin 4) (Fin 4) ℝ,
        (Q.IsPermutationMatrix ∧ Antitone fun i ↦ ‖WithLp.toLp 2 ((Q * C₀) i)‖) ↔ Q = 1) ∧
      P₀.IsPermutationMatrix ∧
      P₀ ≠ 1 ∧
      (∀ x₀ : Fin 4 → ℝ, IsPerronEigenvector C₀ x₀ →
        x₀ 3 < x₀ 2 ∧ x₀ 2 < x₀ 1 ∧ x₀ 1 < x₀ 0 ∧ ¬ Monotone x₀ ∧
          ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
            (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x₀)) ↔ P = P₀) ∧
      P₀ * C₀ = C₁ ∧
      P₁.IsPermutationMatrix ∧
      P₁ ≠ 1 ∧
      P₁ * C₁ = C₂ ∧
      P₁ * C₂ = C₁ ∧
      perronRoot C₁ = 5 ∧
      IsPerronEigenvector C₁ ![0, 0, 5, 1] ∧
      (∀ x₁ : Fin 4 → ℝ, IsPerronEigenvector C₁ x₁ →
        (∃ c : ℝ, 0 < c ∧ x₁ = c • ![0, 0, 5, 1]) ∧ ¬ Monotone x₁ ∧ Monotone (P₁ *ᵥ x₁)) ∧
      (∀ x₂ : Fin 4 → ℝ, IsPerronEigenvector C₂ x₂ →
        x₂ 1 < x₂ 0 ∧ x₂ 0 < x₂ 3 ∧ x₂ 3 < x₂ 2 ∧ ¬ Monotone x₂ ∧
          ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
            (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x₂)) ↔ P = P₁) := by
  obtain ⟨hAfi, hsort, hQ₀, hP₀_perm, hP₀_ne, heig₀, hP₀C₀,
    hP₁_perm, hP₁_ne, hP₁C₁, hP₁C₂, _, hρC₁, hu₁_perron, heig₁, heig₂⟩ := twoCycleSystem_spec
  exact ⟨_, twoCycleC0, twoCycleC1, twoCycleC2, _, _, hAfi, hsort, hQ₀, hP₀_perm, hP₀_ne, heig₀,
    hP₀C₀, hP₁_perm, hP₁_ne, hP₁C₁, hP₁C₂, hρC₁, hu₁_perron, heig₁, heig₂⟩

/-- Concrete `4 × 4` fully indecomposable witness admitting a valid `IsMinExecTrace`
initialized with antitone Euclidean row norms that never terminates (`Pseq t ≠ 1` for all
`t : ℕ`). -/
theorem exists_isFullyIndecomposable_nonterminating_isMinExecTrace_fin_four :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (Qseq Pseq : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      IsFullyIndecomposable A ∧
      IsMinExecTrace A Qseq Pseq ∧
      Antitone (rowEuclideanNorm (Qseq 0 * rowSortDesc A)) ∧
      ∀ t : ℕ, Pseq t ≠ 1 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![(0 : ℝ), 20, 10, 1], ![10, 0, 5, 5], ![0, 0, 10, 1], ![1, 1, 0, 0]]
  let P₀ : Matrix (Fin 4) (Fin 4) ℝ := Fin.revPerm.permMatrix ℝ
  let P₁ : Matrix (Fin 4) (Fin 4) ℝ := twoCyclePerm.permMatrix ℝ
  obtain ⟨hAfi, hsort, hQ₀, hP₀_perm, hP₀_ne, heig₀, hP₀C₀,
    hP₁_perm, hP₁_ne, hP₁C₁, hP₁C₂, hP₁_sq, _, hu₁_perron, heig₁, heig₂⟩ := twoCycleSystem_spec
  let Qseq : ℕ → Matrix (Fin 4) (Fin 4) ℝ
    | 0 => 1
    | t + 1 => if Even t then P₀ else P₁ * P₀
  let Pseq : ℕ → Matrix (Fin 4) (Fin 4) ℝ
    | 0 => P₀
    | _ + 1 => P₁
  have hQ0_anti : Antitone (rowEuclideanNorm (Qseq 0 * rowSortDesc A)) := by
    have h1 := ((hQ₀ 1).mpr rfl).2
    intro i j hij
    rw [rowEuclideanNorm_apply, rowEuclideanNorm_apply]
    change ‖WithLp.toLp 2 (((1 : Matrix (Fin 4) (Fin 4) ℝ) * rowSortDesc A) j)‖ ≤
      ‖WithLp.toLp 2 (((1 : Matrix (Fin 4) (Fin 4) ℝ) * rowSortDesc A) i)‖
    rw [hsort]
    exact h1 hij
  have hstep : ∀ t : ℕ, IsMinIterStep (rowSortDesc A) (Qseq t) (Pseq t) (Qseq (t + 1)) := by
    intro t
    rw [hsort, isMinIterStep_iff]
    cases t with
    | zero =>
      have hC₀_nn : ∀ i j, 0 ≤ ((1 : Matrix (Fin 4) (Fin 4) ℝ) * twoCycleC0) i j := by
        rw [Matrix.one_mul]
        intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoCycleC0]
      obtain ⟨x₀, hx₀⟩ := exists_isPerronEigenvector_of_nonneg hC₀_nn
      have hx₀' : IsPerronEigenvector twoCycleC0 x₀ := by rwa [Matrix.one_mul] at hx₀
      obtain ⟨_, _, _, hnot_mono, hP₀_iff⟩ := heig₀ x₀ hx₀'
      exact ⟨x₀, hx₀, Or.inl ⟨hnot_mono, hP₀_perm, ((hP₀_iff P₀).mpr rfl).2⟩,
        by simp [Qseq, Pseq]⟩
    | succ k =>
      by_cases hk : Even k
      · have hnot_even : ¬ Even (k + 1) := by simp [hk, parity_simps]
        have hQ_eq : Qseq (k + 1) = P₀ := by simp [Qseq, hk]
        have hQ_next : Qseq (k + 2) = P₁ * P₀ := by simp [Qseq, hnot_even]
        have hQC : Qseq (k + 1) * twoCycleC0 = twoCycleC1 := by rw [hQ_eq, hP₀C₀]
        obtain ⟨_, hnot_mono, hmono_P₁⟩ := heig₁ ![0, 0, 5, 1] hu₁_perron
        exact ⟨![0, 0, 5, 1], by rwa [hQC], Or.inl ⟨hnot_mono, hP₁_perm, hmono_P₁⟩,
          by simp [Pseq, hQ_eq, hQ_next]⟩
      · have heven : Even (k + 1) := by simp [hk, parity_simps]
        have hQ_eq : Qseq (k + 1) = P₁ * P₀ := by simp [Qseq, hk]
        have hQ_next : Qseq (k + 2) = P₀ := by simp [Qseq, heven]
        have hQC : Qseq (k + 1) * twoCycleC0 = twoCycleC2 := by
          rw [hQ_eq, Matrix.mul_assoc, hP₀C₀, hP₁C₁]
        have hC₂_nn : ∀ i j, 0 ≤ twoCycleC2 i j := by
          intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoCycleC2]
        obtain ⟨x₂, hx₂⟩ := exists_isPerronEigenvector_of_nonneg hC₂_nn
        obtain ⟨_, _, _, hnot_mono, hP₁_iff⟩ := heig₂ x₂ hx₂
        refine ⟨x₂, by rwa [hQC], Or.inl ⟨hnot_mono, hP₁_perm, ((hP₁_iff P₁).mpr rfl).2⟩, ?_⟩
        dsimp only [Pseq]
        rw [hQ_eq, hQ_next, ← Matrix.mul_assoc, hP₁_sq, Matrix.one_mul]
  refine ⟨A, Qseq, Pseq, hAfi, isMinExecTrace_iff.mpr ⟨isPermutationMatrix_one, hstep⟩,
    hQ0_anti, fun t ↦ ?_⟩
  cases t with
  | zero => exact hP₀_ne
  | succ _ => exact hP₁_ne

end TwoCycle

end Papers.arxiv_2209_01991
