module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.PrefixChebyshevBound

/-!
# Finite-Fiber Lower Bound for Good Lattice Words (`arXiv:2210.08543`)

Lean 4 formalization of the finite-fiber permutation bound showing that for empirical counts near
an order-compatible probability vector `Λ`, the subset `goodWordsOfCount k₀ N c` of `k₀`-offset
lattice prefixes occupies a positive fraction `α₀ > 0` of `wordsOfCount N c`. Supports Step 2 of
Theorem 2 in A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`, `main.tex`, Section 2, lines 181–184,
before `\end{document}`), under standard Lean axioms.

## Main declarations
- `exists_good_words_lower_bound`: uniform lower bound `α₀ * (wordsOfCount N c).card ≤
  (goodWordsOfCount k₀ N c).card` for large `N` and counts `c` within `δ * N` of `N * Λ`.

## Formalization notes
Uses the non-strict `offsetLatticeSequences` / `IsOffsetLatticePrefix` repair documented in
`LatticeSequences.lean` (`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

/-! ### Suffix permutation good fraction and uniform lower bound -/

private theorem suffix_perm_good_fraction {P : Type*} [PartialOrder P] [Fintype P] [DecidableLT P]
    {Λ : P → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_bound : ∀ q : P × P, q.2 < q.1 → 4 * δ ≤ Λ q.1 - Λ q.2)
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {J₁ L N : ℕ} (hJ₁_ge2 : 2 ≤ J₁)
    (hJ₁_card : 2 * ((Finset.univ.filter fun q : P × P ↦ q.2 < q.1).card : ℝ) * (16 / δ ^ 2) ≤
      ((J₁ - 1 : ℕ) : ℝ))
    (hquad_ge : ∀ j : ℕ, J₁ ≤ j →
      2 * (j : ℝ) + ((Finset.univ.sup k₀ : ℕ) : ℝ) ≤ (δ / 2) * (j : ℝ) ^ 2)
    {w_star : Fin L → P} (hw_pref : IsOffsetLatticePrefix k₀ w_star)
    (hw_margin : ∀ ⦃a b : P⦄, b < a → wordCount w_star b + (J₁ ^ 2 + 1) ≤ wordCount w_star a)
    (hLN1 : L + 1 ≤ N) (hL_le_δN : (L : ℝ) ≤ δ * (N : ℝ))
    {c : P → ℕ} (hc_close : ∀ p : P, |(c p : ℝ) - N * Λ p| ≤ δ * N)
    {w_ref : Fin N → P} (hw_ref_cnt : ∀ p : P, wordCount w_ref p = c p)
    (ι₀ : Fin L ↪ Fin N) (hι₀ : ∀ i : Fin L, w_ref (ι₀ i) = w_star i) :
    ∃ (extPerm : Equiv.Perm (Fin (N - L)) → Equiv.Perm (Fin N))
      (S_suf : Finset (Equiv.Perm (Fin (N - L)))),
      Function.Injective extPerm ∧ ((1 / 2 : ℝ) * ((N - L).factorial : ℝ) ≤ (S_suf.card : ℝ)) ∧
      (∀ τ, ∀ i : Fin L, extPerm τ (Fin.castLE (by omega) i) = ι₀ i) ∧
      ∀ τ ∈ S_suf, IsOffsetLatticePrefix k₀ (w_ref ∘ ⇑(extPerm τ)) := by
  classical
  have hLN : L ≤ N := by omega
  let N' : ℕ := N - L
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (show 1 ≤ N' by dsimp [N']; omega)
  let Pairs : Finset (P × P) := Finset.univ.filter fun q : P × P ↦ q.2 < q.1
  let remEquiv : Fin N' ≃ { k : Fin N // k ∉ Set.range ι₀ } := Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (· ∈ Set.range ι₀), Fintype.card_fin,
      Fintype.card_congr (Equiv.ofInjective _ ι₀.injective).symm, Fintype.card_fin]
  let extPerm : Equiv.Perm (Fin N') → Equiv.Perm (Fin N) := fun τ ↦
    Equiv.ofBijective
      (fun j : Fin N ↦ if hj : (j : ℕ) < L then ι₀ ⟨j, hj⟩
        else (remEquiv (τ ⟨(j : ℕ) - L, by dsimp [N']; omega⟩)).1)
      (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ by
        by_cases h1 : (j₁ : ℕ) < L <;> by_cases h2 : (j₂ : ℕ) < L
        · rw [dite_eq_left h1, dite_eq_left h2] at h
          exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) (ι₀.injective h))
        · rw [dite_eq_left h1, dite_eq_right h2] at h; exact absurd ⟨⟨j₁, h1⟩, h⟩ (remEquiv _).2
        · rw [dite_eq_right h1, dite_eq_left h2] at h
          exact absurd ⟨⟨j₂, h2⟩, h.symm⟩ (remEquiv _).2
        · rw [dite_eq_right h1, dite_eq_right h2] at h
          have hv : (j₁ : ℕ) - L = (j₂ : ℕ) - L :=
            congrArg Fin.val (τ.injective (remEquiv.injective (Subtype.ext h)))
          exact Fin.ext (by omega))
  let J_grid : Finset ℕ := (Finset.range (N' + 1)).filter fun j ↦ J₁ ≤ j ∧ j ^ 2 ≤ N'
  let vOf : (P × P) → Fin N' → ℝ := fun q r ↦
    (if w_ref (remEquiv r).1 = q.1 then (1 : ℝ) else 0) -
      (if w_ref (remEquiv r).1 = q.2 then (1 : ℝ) else 0)
  let μOf : (P × P) → ℝ := fun q ↦ (∑ r : Fin N', vOf q r) / (N' : ℝ)
  let yOf : (P × P) → Fin N' → ℝ := fun q r ↦ vOf q r - μOf q
  let Bad : (P × P) → ℕ → Finset (Equiv.Perm (Fin N')) := fun q j ↦
    Finset.univ.filter fun τ ↦ (δ / 2) * (j : ℝ) ^ 2 <
      |∑ s ∈ Finset.univ.filter (fun s : Fin N' ↦ (s : ℕ) < j ^ 2), yOf q (τ s)|
  let S_suf : Finset (Equiv.Perm (Fin N')) :=
    Finset.univ.filter fun τ ↦ ∀ q ∈ Pairs, ∀ j ∈ J_grid, τ ∉ Bad q j
  have hBad_bound : ∀ q ∈ Pairs, ∀ j ∈ J_grid,
      ((Bad q j).card : ℝ) ≤ (16 / (δ ^ 2 * (j : ℝ) ^ 2)) * (N'.factorial : ℝ) := by
    intro q _ j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have := (Finset.mem_filter.mp hj).2.1; exact_mod_cast (show 1 ≤ j by omega)
    have hzero_y : ∑ r : Fin N', yOf q r = 0 := by
      simp only [yOf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, μOf]
      rw [mul_div_cancel₀ _ hN'_pos.ne', sub_self]
    have hbound_y : ∀ r : Fin N', |yOf q r| ≤ 2 := fun r ↦ by
      have hv : ∀ s : Fin N', |vOf q s| ≤ 1 := fun s ↦ by dsimp [vOf]; split_ifs <;> norm_num
      have hμ : |μOf q| ≤ 1 := by
        dsimp [μOf]; rw [abs_div, abs_of_pos hN'_pos, div_le_one hN'_pos]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun s _ ↦ hv s).trans (by simp))
      exact (abs_sub _ _).trans (by linarith [hv r])
    have h2mom := perm_partialSum_sq_le (yOf q) hzero_y hbound_y (Finset.mem_filter.mp hj).2.2
    have hmarkov : ((Bad q j).card : ℝ) * ((δ / 2) * (j : ℝ) ^ 2) ^ 2 ≤
        4 * ((j ^ 2 : ℕ) : ℝ) * (N'.factorial : ℝ) := by
      have hle : ∑ τ ∈ Bad q j, ((δ / 2) * (j : ℝ) ^ 2) ^ 2 ≤ ∑ τ : Equiv.Perm (Fin N'),
          (∑ s ∈ Finset.univ.filter (fun s : Fin N' ↦ (s : ℕ) < j ^ 2), yOf q (τ s)) ^ 2 :=
        (Finset.sum_le_sum fun τ hτ ↦ by
          have hlt := (Finset.mem_filter.mp hτ).2
          have h0 : 0 ≤ (δ / 2) * (j : ℝ) ^ 2 := by positivity
          nlinarith [sq_abs (∑ s ∈ Finset.univ.filter (fun s : Fin N' ↦ (s : ℕ) < j ^ 2),
            yOf q (τ s))]).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _)
      simpa only [Finset.sum_const, nsmul_eq_mul] using hle.trans h2mom
    calc ((Bad q j).card : ℝ)
        ≤ (4 * ((j ^ 2 : ℕ) : ℝ) * (N'.factorial : ℝ)) / (((δ / 2) * (j : ℝ) ^ 2) ^ 2) :=
          (le_div_iff₀ (by positivity)).mpr hmarkov
      _ = (16 / (δ ^ 2 * (j : ℝ) ^ 2)) * (N'.factorial : ℝ) := by push_cast; field_simp; ring
  have hS_suf_card : (1 / 2 : ℝ) * (N'.factorial : ℝ) ≤ (S_suf.card : ℝ) := by
    have hunion_sub : (Finset.univ \ S_suf : Finset (Equiv.Perm (Fin N'))) ⊆
        Pairs.biUnion fun q ↦ J_grid.biUnion fun j ↦ Bad q j := fun τ hτ ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S_suf, Finset.mem_filter,
        not_forall] at hτ
      obtain ⟨q, hq, j, hj, hbad⟩ := hτ
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨j, hj, not_not.mp hbad⟩⟩
    have hJ_sum : ∑ j ∈ J_grid, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((J₁ - 1 : ℕ) : ℝ) := by
      have hico_eq : Finset.Ico J₁ (N' + 1) = (Finset.Ico (J₁ - 1) N').image (· + 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩,
          by rintro ⟨k, ⟨_, _⟩, rfl⟩; omega⟩
      calc ∑ j ∈ J_grid, (1 : ℝ) / (j : ℝ) ^ 2
          ≤ ∑ j ∈ Finset.Ico J₁ (N' + 1), (1 : ℝ) / (j : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Ico.mpr
              ⟨(Finset.mem_filter.mp hj).2.1, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
              fun _ _ _ ↦ by positivity
        _ = ∑ k ∈ Finset.Ico (J₁ - 1) N', (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
            rw [hico_eq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        _ ≤ ∑ k ∈ Finset.Ico (J₁ - 1) N', (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
              have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
                1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by field_simp; push_cast; ring]
              refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk_pos hk1_pos) ?_
              push_cast; nlinarith
        _ ≤ 1 / ((J₁ - 1 : ℕ) : ℝ) := by
            rcases le_or_gt (J₁ - 1) N' with hle | _
            · rw [show ∑ k ∈ Finset.Ico (J₁ - 1) N', (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
                  - ∑ k ∈ Finset.Ico (J₁ - 1) N', (1 / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ)) by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
                Finset.sum_Ico_sub (fun k ↦ 1 / (k : ℝ)) hle]
              linarith [show (0 : ℝ) ≤ 1 / (N' : ℝ) by positivity]
            · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; positivity
    have hbad_tot : ((Finset.univ \ S_suf : Finset (Equiv.Perm (Fin N'))).card : ℝ) ≤
        (1 / 2 : ℝ) * (N'.factorial : ℝ) := by
      have h1 : ((Finset.univ \ S_suf : Finset (Equiv.Perm (Fin N'))).card : ℝ) ≤
          ∑ q ∈ Pairs, ∑ j ∈ J_grid, ((Bad q j).card : ℝ) := by
        exact_mod_cast ((Finset.card_le_card hunion_sub).trans Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      have hJ_bound : (Pairs.card : ℝ) * (16 / δ ^ 2) * (1 / ((J₁ - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        have hJ_pos : (0 : ℝ) < ((J₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J₁ - 1 by omega)
        rw [mul_one_div, div_le_iff₀ hJ_pos]; linarith [hJ₁_card]
      calc ((Finset.univ \ S_suf : Finset (Equiv.Perm (Fin N'))).card : ℝ)
          ≤ ∑ q ∈ Pairs, ∑ j ∈ J_grid, (16 / (δ ^ 2 * (j : ℝ) ^ 2)) * (N'.factorial : ℝ) :=
            h1.trans (Finset.sum_le_sum fun q hq ↦
              Finset.sum_le_sum fun j hj ↦ hBad_bound q hq j hj)
        _ = ((Pairs.card : ℝ) * (16 / δ ^ 2) * ∑ j ∈ J_grid, (1 : ℝ) / (j : ℝ) ^ 2) *
              (N'.factorial : ℝ) := by
            simp_rw [show ∀ j : ℕ, (16 / (δ ^ 2 * (j : ℝ) ^ 2)) * (N'.factorial : ℝ) =
              ((16 / δ ^ 2) * (N'.factorial : ℝ)) * ((1 : ℝ) / (j : ℝ) ^ 2) from fun _ ↦ by ring,
              ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((Pairs.card : ℝ) * (16 / δ ^ 2) * (1 / ((J₁ - 1 : ℕ) : ℝ))) *
              (N'.factorial : ℝ) := by gcongr
        _ ≤ (1 / 2 : ℝ) * (N'.factorial : ℝ) := by gcongr
    have hcompl : (S_suf.card : ℝ) +
        ((Finset.univ \ S_suf : Finset (Equiv.Perm (Fin N'))).card : ℝ) = (N'.factorial : ℝ) := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_suf)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
      exact_mod_cast (by omega : S_suf.card + (Finset.univ \ S_suf).card = N'.factorial)
    linarith
  have hrem_cnt : ∀ p : P,
      (Finset.univ.filter fun r : Fin N' ↦ w_ref (remEquiv r).1 = p).card + wordCount w_star p =
        c p := fun p ↦ by
    have hsplit := Finset.card_filter_add_card_filter_not (fun k : Fin N ↦ k ∈ Set.range ι₀)
      (s := Finset.univ.filter fun k : Fin N ↦ w_ref k = p)
    have hc1 : ((Finset.univ.filter fun k : Fin N ↦ w_ref k = p).filter
        fun k ↦ k ∈ Set.range ι₀).card = wordCount w_star p := by
      rw [wordCount_def, count_prefixMultiset]
      refine Finset.card_bij (fun k hk ↦ (Finset.mem_filter.mp hk).2.choose)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hι₀ _, (Finset.mem_filter.mp hk).2.choose_spec]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩)
        (fun _ h1 _ h2 h ↦ by
          rw [← (Finset.mem_filter.mp h1).2.choose_spec,
            ← (Finset.mem_filter.mp h2).2.choose_spec, h])
        (fun i hi ↦ ⟨ι₀ i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hι₀ i]; exact (Finset.mem_filter.mp hi).2⟩, ⟨i, rfl⟩⟩,
          ι₀.injective (show ι₀ i ∈ Set.range ι₀ from ⟨i, rfl⟩).choose_spec⟩)
    have hc2 : ((Finset.univ.filter fun k : Fin N ↦ w_ref k = p).filter
        fun k ↦ k ∉ Set.range ι₀).card =
        (Finset.univ.filter fun r : Fin N' ↦ w_ref (remEquiv r).1 = p).card :=
      (Finset.card_bij (fun r _ ↦ (remEquiv r).1)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hr).2⟩, (remEquiv r).2⟩)
        (fun _ _ _ _ h ↦ remEquiv.injective (Subtype.ext h))
        (fun k hk ↦ ⟨remEquiv.symm ⟨k, (Finset.mem_filter.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩, by simp⟩)).symm
    have htot : (Finset.univ.filter fun k : Fin N ↦ w_ref k = p).card = c p := by
      simpa [wordCount_def, count_prefixMultiset] using hw_ref_cnt p
    omega
  have hext_tail : ∀ (τ : Equiv.Perm (Fin N')) (q : Fin N'),
      extPerm τ (tailIndex hLN q) = (remEquiv (τ q)).1 := fun τ q ↦ by
    have hnot : ¬ ((tailIndex hLN q : ℕ) < L) := by simp
    have hsub : (⟨(tailIndex hLN q : ℕ) - L, by dsimp [N']; omega⟩ : Fin N') = q :=
      Fin.ext (by simp)
    simp only [extPerm, Equiv.ofBijective_apply, dite_eq_right hnot, hsub]
  have hext_inj : Function.Injective extPerm := fun τ₁ τ₂ h ↦ by
    ext q; have hq := congrArg (fun σ : Equiv.Perm (Fin N) ↦ σ (tailIndex hLN q)) h
    rw [hext_tail, hext_tail] at hq
    exact congrArg Fin.val (remEquiv.injective (Subtype.ext hq))
  refine ⟨extPerm, S_suf, hext_inj, hS_suf_card, fun τ i ↦ by simp [extPerm, i.isLt], ?_⟩
  intro τ hτ; rw [isOffsetLatticePrefix_iff]; intro a b hba k hk
  have hrest_lt : ∀ m (hm : m ≤ L) (p : P),
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m ∧ (w_ref ∘ ⇑(extPerm τ)) i = p).card =
        (Finset.univ.filter fun i : Fin L ↦ (i : ℕ) < m ∧ w_star i = p).card := fun m hm p ↦
    Finset.card_bij (fun i hi ↦ ⟨(i : ℕ), lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hm⟩)
      (fun i hi ↦ by
        have h2 := (Finset.mem_filter.mp hi).2; have hiL : (i : ℕ) < L := lt_of_lt_of_le h2.1 hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, by
          simpa [extPerm, hiL, hι₀ ⟨(i : ℕ), hiL⟩] using h2.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin L → ℕ) h))
      (fun j hj ↦ ⟨⟨(j : ℕ), lt_of_lt_of_le j.isLt hLN⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1, by
          simpa [extPerm, j.isLt, hι₀ j] using (Finset.mem_filter.mp hj).2.2⟩, Fin.eta _ _⟩)
  rcases le_or_gt k L with hkL | hkL
  · rw [hrest_lt k hkL b, hrest_lt k hkL a]
    exact (isOffsetLatticePrefix_iff k₀ w_star).mp hw_pref hba k hkL
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkL.le
    have hmN' : m ≤ N' := by dsimp [N']; omega
    let sufCnt : ℕ → P → ℕ := fun m' p ↦
      (Finset.univ.filter fun q : Fin N' ↦ (q : ℕ) < m' ∧ w_ref (remEquiv (τ q)).1 = p).card
    have hsplit_k : ∀ p : P,
        (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < L + m ∧ (w_ref ∘ ⇑(extPerm τ)) i = p).card =
          wordCount w_star p + sufCnt m p := fun p ↦ by
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < L ∧ (w_ref ∘ ⇑(extPerm τ)) i = p)
          (Finset.univ.filter fun i : Fin N ↦
            L ≤ (i : ℕ) ∧ (i : ℕ) < L + m ∧ (w_ref ∘ ⇑(extPerm τ)) i = p) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      have hpart : (Finset.univ.filter fun i : Fin N ↦
            (i : ℕ) < L + m ∧ (w_ref ∘ ⇑(extPerm τ)) i = p) =
          (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < L ∧ (w_ref ∘ ⇑(extPerm τ)) i = p) ∪
            (Finset.univ.filter fun i : Fin N ↦
              L ≤ (i : ℕ) ∧ (i : ℕ) < L + m ∧ (w_ref ∘ ⇑(extPerm τ)) i = p) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun ⟨hlt, hp⟩ ↦ (lt_or_ge (i : ℕ) L).elim (fun h ↦ Or.inl ⟨h, hp⟩)
          (fun h ↦ Or.inr ⟨h, hlt, hp⟩), by rintro (⟨h, hp⟩ | ⟨_, h, hp⟩) <;> exact ⟨by omega, hp⟩⟩
      rw [hpart, Finset.card_union_of_disjoint hdisj, hrest_lt L le_rfl p]
      congr 1
      · rw [wordCount_def, count_prefixMultiset]; congr 1; ext i; simp
      · exact (Finset.card_bij (fun q _ ↦ tailIndex hLN q)
          (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
            by have := (Finset.mem_filter.mp hq).2.1; simp; omega,
            by simpa [hext_tail] using (Finset.mem_filter.mp hq).2.2⟩)
          (fun _ _ _ _ h ↦ tailIndex_injective hLN h)
          (fun i hi ↦ by
            have h2 := (Finset.mem_filter.mp hi).2
            let q : Fin N' := ⟨(i : ℕ) - L, by dsimp [N']; omega⟩
            have hq_eq : tailIndex hLN q = i := Fin.ext (by simp [q]; omega)
            refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q]; omega, ?_⟩, hq_eq⟩
            have hp := h2.2.2; rw [← hq_eq] at hp; simpa [hext_tail] using hp)).symm
    rw [hsplit_k b, hsplit_k a]
    have hw_ab := hw_margin hba; have hkb_le := hk₀ hba
    rcases le_or_gt m (J₁ ^ 2) with hmM | hmM
    · have hsuf_b : sufCnt m b ≤ J₁ ^ 2 :=
        ((Finset.card_le_card fun q hq ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩).trans
          (card_fin_lt N' m hmN').le).trans hmM
      omega
    · let j : ℕ := Nat.sqrt m
      have hj2_le_m : j ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
      have hm_lt_succ : m < (j + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
      have hj_ge_J₁ : J₁ ≤ j := Nat.le_sqrt.mpr (by rw [← sq]; omega)
      have hgood_j := (Finset.mem_filter.mp hτ).2 (a, b)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩) j (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by nlinarith [hj2_le_m]), hj_ge_J₁, hj2_le_m.trans hmN'⟩)
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hgood_j
      have hsum_y_eq : ∑ s ∈ Finset.univ.filter (fun s : Fin N' ↦ (s : ℕ) < j ^ 2),
            yOf (a, b) (τ s) =
          (sufCnt (j ^ 2) a : ℝ) - (sufCnt (j ^ 2) b : ℝ) - μOf (a, b) * (j : ℝ) ^ 2 := by
        simp only [yOf, vOf, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
          card_fin_lt N' (j ^ 2) (hj2_le_m.trans hmN'), nsmul_eq_mul, Nat.cast_pow,
          Finset.filter_filter, sufCnt]; ring
      have hμ_ge : δ ≤ μOf (a, b) := by
        have ha_rem := hrem_cnt a; have hb_rem := hrem_cnt b
        have htot_v : ∑ r : Fin N', vOf (a, b) r =
            ((c a - wordCount w_star a : ℕ) : ℝ) - ((c b - wordCount w_star b : ℕ) : ℝ) := by
          simp only [vOf, Finset.sum_sub_distrib, Finset.sum_boole]
          congr 1 <;> exact_mod_cast (by omega)
        have hw_a_le : wordCount w_star a ≤ L :=
          (Finset.single_le_sum (f := wordCount w_star) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ a)).trans (sum_wordCount w_star).le
        have hnum_ge : δ * (N' : ℝ) ≤ ∑ r : Fin N', vOf (a, b) r := by
          have hsub_a : ((c a - wordCount w_star a : ℕ) : ℝ) =
              (c a : ℝ) - (wordCount w_star a : ℝ) := Nat.cast_sub (by omega)
          have hsub_b : ((c b - wordCount w_star b : ℕ) : ℝ) =
              (c b : ℝ) - (wordCount w_star b : ℝ) := Nat.cast_sub (by omega)
          rw [htot_v, hsub_a, hsub_b]
          have hw_a' : (wordCount w_star a : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hw_a_le
          have hN'_eq : (N' : ℝ) = (N : ℝ) - (L : ℝ) := Nat.cast_sub hLN
          have h4δN : 4 * δ * (N : ℝ) ≤ (N : ℝ) * (Λ a - Λ b) := by
            nlinarith [hδ_bound (a, b) hba, Nat.cast_nonneg (α := ℝ) N]
          have hδN' : δ * (N' : ℝ) = δ * (N : ℝ) - δ * (L : ℝ) := by rw [hN'_eq]; ring
          linarith [(abs_le.mp (hc_close a)).1, (abs_le.mp (hc_close b)).2,
            Nat.cast_nonneg (α := ℝ) (wordCount w_star b),
            mul_nonneg hδ_pos.le (Nat.cast_nonneg (α := ℝ) L)]
        exact (le_div_iff₀ hN'_pos).mpr hnum_ge
      have hdiff_j2 : (δ / 2) * (j : ℝ) ^ 2 ≤ (sufCnt (j ^ 2) a : ℝ) - (sufCnt (j ^ 2) b : ℝ) := by
        rw [hsum_y_eq] at hgood_j
        linarith [(abs_le.mp hgood_j).1, mul_le_mul_of_nonneg_right hμ_ge (sq_nonneg (j : ℝ))]
      have hsuf_a_mono : sufCnt (j ^ 2) a ≤ sufCnt m a :=
        Finset.card_le_card fun q hq ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hq).2.1; omega,
            (Finset.mem_filter.mp hq).2.2⟩
      have hsuf_b_step : sufCnt m b ≤ sufCnt (j ^ 2) b + 2 * j := by
        have hsub : (Finset.univ.filter fun q : Fin N' ↦
              (q : ℕ) < m ∧ w_ref (remEquiv (τ q)).1 = b) ⊆
            (Finset.univ.filter fun q : Fin N' ↦ (q : ℕ) < j ^ 2 ∧ w_ref (remEquiv (τ q)).1 = b) ∪
              (Finset.univ.filter fun q : Fin N' ↦ j ^ 2 ≤ (q : ℕ) ∧ (q : ℕ) < m) := fun q hq ↦ by
          have hq' := (Finset.mem_filter.mp hq).2
          rcases lt_or_ge (q : ℕ) (j ^ 2) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hq'.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hq'.1⟩)
        have htail_le : (Finset.univ.filter fun q : Fin N' ↦ j ^ 2 ≤ (q : ℕ) ∧ (q : ℕ) < m).card ≤
            2 * j := by
          have hle := Finset.card_le_card_of_injOn (fun q : Fin N' ↦ (q : ℕ))
            (s := Finset.univ.filter fun q : Fin N' ↦ j ^ 2 ≤ (q : ℕ) ∧ (q : ℕ) < m)
            (t := Finset.Ico (j ^ 2) m)
            (fun q hq ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hq).2) (fun _ _ _ _ h ↦ Fin.ext h)
          rw [Nat.card_Ico] at hle
          have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
          omega
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left htail_le _))
      have hsuf_ab : sufCnt m b + k₀ b ≤ sufCnt m a + k₀ a := by
        have hkb_sup : (k₀ b : ℝ) ≤ ((Finset.univ.sup k₀ : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Finset.le_sup (f := k₀) (Finset.mem_univ b))
        have h1 : (sufCnt (j ^ 2) a : ℝ) ≤ (sufCnt m a : ℝ) := Nat.cast_le.mpr hsuf_a_mono
        have h2 : (sufCnt m b : ℝ) ≤ (sufCnt (j ^ 2) b : ℝ) + 2 * (j : ℝ) := by
          exact_mod_cast hsuf_b_step
        exact_mod_cast (by linarith [hquad_ge j hj_ge_J₁, Nat.cast_nonneg (α := ℝ) (k₀ a)] :
          (sufCnt m b : ℝ) + (k₀ b : ℝ) ≤ (sufCnt m a : ℝ) + (k₀ a : ℝ))
      omega

/-- Uniform finite-fiber lower bound: for `N ≥ N₀` and empirical count vector `c` within `δ * N`
of `N * Λ`, `goodWordsOfCount k₀ N c` occupies at least fraction `α₀ > 0` of `wordsOfCount N c`. -/
theorem exists_good_words_lower_bound {P : Type*} [PartialOrder P] [Fintype P]
    {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ) {k₀ : P → ℕ}
    (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) (hPairs : ∃ a b : P, b < a) :
    ∃ (δ : ℝ) (N₀ : ℕ) (α₀ : ℝ), 0 < δ ∧ 0 < α₀ ∧
      (∀ q : P × P, q.2 < q.1 → 4 * δ ≤ Λ q.1 - Λ q.2) ∧
      ∀ N ≥ N₀, ∀ c : P → ℕ, (∑ p : P, c p = N) →
        (∀ p : P, |(c p : ℝ) - N * Λ p| ≤ δ * N) →
        α₀ * ((wordsOfCount N c).card : ℝ) ≤ ((goodWordsOfCount k₀ N c).card : ℝ) := by
  classical
  let Pairs : Finset (P × P) := Finset.univ.filter fun q : P × P ↦ q.2 < q.1
  have hPairs_ne : Pairs.Nonempty := by
    obtain ⟨a, b, hba⟩ := hPairs; exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩
  let PosP : Finset P := Finset.univ.filter fun p : P ↦ 0 < Λ p
  have hPosP_ne : PosP.Nonempty := by
    obtain ⟨p, hp⟩ := hΛ.exists_pos; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  let δ : ℝ := min ((Pairs.inf' hPairs_ne fun q ↦ Λ q.1 - Λ q.2) / 4)
    ((PosP.inf' hPosP_ne Λ) / 4)
  have hδ_pos : 0 < δ := lt_min
    (div_pos ((Finset.lt_inf'_iff hPairs_ne).mpr fun _ hq ↦
      sub_pos.mpr ((agreesWithOrder_iff Λ).mp hord (Finset.mem_filter.mp hq).2)) (by norm_num))
    (div_pos ((Finset.lt_inf'_iff hPosP_ne).mpr fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      (by norm_num))
  have hδ_bound : ∀ q : P × P, q.2 < q.1 → 4 * δ ≤ Λ q.1 - Λ q.2 := fun q hq ↦ by
    have hmem : q ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
    have hle := Finset.inf'_le (f := fun r : P × P ↦ Λ r.1 - Λ r.2) hmem
    linarith [min_le_left ((Pairs.inf' hPairs_ne fun r ↦ Λ r.1 - Λ r.2) / 4)
      ((PosP.inf' hPosP_ne Λ) / 4)]
  have hδ_pos_bound : ∀ p : P, 0 < Λ p → 4 * δ ≤ Λ p := fun p hp ↦ by
    have hmem : p ∈ PosP := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    have hle := Finset.inf'_le (f := Λ) hmem
    linarith [min_le_right ((Pairs.inf' hPairs_ne fun r ↦ Λ r.1 - Λ r.2) / 4)
      ((PosP.inf' hPosP_ne Λ) / 4)]
  let J₁ : ℕ := Nat.ceil (2 * (Pairs.card : ℝ) * (16 / δ ^ 2)) +
    Nat.ceil ((4 + 2 * ((Finset.univ.sup k₀ : ℕ) : ℝ)) / δ) + 3
  have hJ₁_ge2 : 2 ≤ J₁ := by dsimp [J₁]; omega
  have hJ₁_card : 2 * (Pairs.card : ℝ) * (16 / δ ^ 2) ≤ ((J₁ - 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [J₁]; omega))
  have hquad_ge : ∀ j : ℕ, J₁ ≤ j →
      2 * (j : ℝ) + ((Finset.univ.sup k₀ : ℕ) : ℝ) ≤ (δ / 2) * (j : ℝ) ^ 2 := fun j hj ↦ by
    have hj_lin : (4 + 2 * ((Finset.univ.sup k₀ : ℕ) : ℝ)) / δ ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [J₁] at hj; omega))
    have hmul : 4 + 2 * ((Finset.univ.sup k₀ : ℕ) : ℝ) ≤ δ * (j : ℝ) :=
      (div_le_iff₀' hδ_pos).mp hj_lin
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith
  obtain ⟨L, w_star, hw_pos, hw_pref, hw_margin⟩ := exists_safe_prefix_word hΛ hord hk₀ (J₁ ^ 2)
  let N₀ : ℕ := L + Nat.ceil ((3 * (L : ℝ) + 4) / δ) + 2
  let α₀ : ℝ := (1 / 2 : ℝ) * (2 * δ) ^ L
  refine ⟨δ, N₀, α₀, hδ_pos, by positivity, hδ_bound, fun N hN c hsum hc_close ↦ ?_⟩
  have hLN : L ≤ N := by dsimp [N₀] at hN; omega
  have hL_le_δN : (L : ℝ) ≤ δ * (N : ℝ) := by
    have hceil : (3 * (L : ℝ) + 4) / δ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N₀] at hN; omega))
    linarith [(div_le_iff₀' hδ_pos).mp hceil]
  obtain ⟨w_ref, hw_ref⟩ := nonempty_wordsOfCount N c hsum
  have hw_ref_cnt : ∀ p : P, wordCount w_ref p = c p := mem_wordsOfCount.mp hw_ref
  have hfib_tot := card_perm_word_fiber_and_total N c hw_ref
  let GoodPerm : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun σ ↦ IsOffsetLatticePrefix k₀ (w_ref ∘ ⇑σ)
  have hgood_perm_card :
      GoodPerm.card = (goodWordsOfCount k₀ N c).card * ∏ p : P, (c p).factorial := by
    have hmaps : ∀ σ ∈ GoodPerm, w_ref ∘ ⇑σ ∈ goodWordsOfCount k₀ N c := fun σ hσ ↦ by
      have h1 := (Finset.mem_filter.mp hσ).2
      rw [mem_goodWordsOfCount]
      exact ⟨fun p ↦ by simpa [wordCount_def] using hw_ref_cnt p, h1⟩
    have hfib_good : ∀ w ∈ goodWordsOfCount k₀ N c,
        (GoodPerm.filter fun σ : Equiv.Perm (Fin N) ↦ w_ref ∘ ⇑σ = w).card =
          ∏ p : P, (c p).factorial := fun w hw ↦ by
      rw [← hfib_tot.1 w (mem_wordsOfCount.mpr (mem_goodWordsOfCount.mp hw).1)]
      refine congrArg Finset.card ?_
      ext σ; simp only [GoodPerm, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2 ▸ (mem_goodWordsOfCount.mp hw).2, h2⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib_good,
      Finset.sum_const, smul_eq_mul]
  let GoodInj : Finset (Fin L ↪ Fin N) :=
    Finset.univ.filter fun ι ↦ ∀ i : Fin L, w_ref (ι i) = w_star i
  have hGoodInj_lb : (2 * δ * (N : ℝ)) ^ L ≤ (GoodInj.card : ℝ) :=
    card_goodInj_lower_bound hδ_pos hδ_pos_bound hL_le_δN hw_pos hc_close hw_ref_cnt
  have hfiber_good : ∀ ι₀ ∈ GoodInj,
      ∃ (extPerm : Equiv.Perm (Fin (N - L)) → Equiv.Perm (Fin N))
        (S_suf : Finset (Equiv.Perm (Fin (N - L)))),
        Function.Injective extPerm ∧ ((1 / 2 : ℝ) * ((N - L).factorial : ℝ) ≤ (S_suf.card : ℝ)) ∧
        (∀ τ, ∀ i : Fin L, extPerm τ (Fin.castLE hLN i) = ι₀ i) ∧
        ∀ τ ∈ S_suf, extPerm τ ∈ GoodPerm := fun ι₀ hι₀ ↦ by
    obtain ⟨extPerm, S_suf, hinj, hcard, hpref, hgood⟩ := suffix_perm_good_fraction hδ_pos hδ_bound
      hk₀ hJ₁_ge2 hJ₁_card hquad_ge hw_pref hw_margin (by dsimp [N₀] at hN; omega) hL_le_δN
      hc_close hw_ref_cnt ι₀ (Finset.mem_filter.mp hι₀).2
    exact ⟨extPerm, S_suf, hinj, hcard, hpref, fun τ hτ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood τ hτ⟩⟩
  let sliceOf : (Fin L ↪ Fin N) → Finset (Equiv.Perm (Fin N)) := fun ι₀ ↦
    if h : ι₀ ∈ GoodInj then
      (hfiber_good ι₀ h).choose_spec.choose.image (hfiber_good ι₀ h).choose
    else ∅
  have hslice_disj : (GoodInj : Set (Fin L ↪ Fin N)).PairwiseDisjoint sliceOf := by
    intro ι₀ hι₀ ι₁ hι₁ hne
    have h0 := Finset.mem_coe.mp hι₀; have h1 := Finset.mem_coe.mp hι₁
    refine Finset.disjoint_left.mpr fun σ hσ₀ hσ₁ ↦ ?_
    dsimp only [sliceOf] at hσ₀ hσ₁
    rw [dite_eq_left h0, Finset.mem_image] at hσ₀; rw [dite_eq_left h1, Finset.mem_image] at hσ₁
    obtain ⟨τ₀, _, rfl⟩ := hσ₀; obtain ⟨τ₁, _, h_eq⟩ := hσ₁
    apply hne; ext i : 1
    rw [← (hfiber_good ι₀ h0).choose_spec.choose_spec.2.2.1 τ₀ i, ← h_eq,
      (hfiber_good ι₁ h1).choose_spec.choose_spec.2.2.1 τ₁ i]
  have hcard_union : (GoodInj.card : ℝ) * ((1 / 2 : ℝ) * ((N - L).factorial : ℝ)) ≤
      (GoodPerm.card : ℝ) := by
    have hsub : GoodInj.biUnion sliceOf ⊆ GoodPerm := fun σ hσ ↦ by
      obtain ⟨ι₀, hι₀, hσ₀⟩ := Finset.mem_biUnion.mp hσ
      dsimp only [sliceOf] at hσ₀; rw [dite_eq_left hι₀, Finset.mem_image] at hσ₀
      obtain ⟨τ, hτ, rfl⟩ := hσ₀
      exact (hfiber_good ι₀ hι₀).choose_spec.choose_spec.2.2.2 τ hτ
    have h1 : ∑ ι₀ ∈ GoodInj, ((1 / 2 : ℝ) * ((N - L).factorial : ℝ)) ≤
        ∑ ι₀ ∈ GoodInj, ((sliceOf ι₀).card : ℝ) := Finset.sum_le_sum fun ι₀ hι₀ ↦ by
      dsimp only [sliceOf]
      rw [dite_eq_left hι₀,
        Finset.card_image_of_injective _ (hfiber_good ι₀ hι₀).choose_spec.choose_spec.1]
      exact (hfiber_good ι₀ hι₀).choose_spec.choose_spec.2.1
    have h2 : ((GoodInj.biUnion sliceOf).card : ℝ) = ∑ ι₀ ∈ GoodInj, ((sliceOf ι₀).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion hslice_disj
    have h3 : ((GoodInj.biUnion sliceOf).card : ℝ) ≤ (GoodPerm.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hfall_le : (N.factorial : ℝ) ≤ (N : ℝ) ^ L * ((N - L).factorial : ℝ) := by
    rw [← prod_sub_mul_factorial hLN]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hprod_real : ∀ r ≤ L,
        (∏ j ∈ Finset.range r, ((N : ℝ) - (j : ℝ))) ≤ (N : ℝ) ^ r := by
      intro r hr; induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul (ih (Nat.le_of_succ_le hr)) (sub_le_self _ (Nat.cast_nonneg r))
          (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (by positivity)
    exact hprod_real L le_rfl
  have hGoodPerm_lb : α₀ * (N.factorial : ℝ) ≤ (GoodPerm.card : ℝ) := by
    calc α₀ * (N.factorial : ℝ)
        ≤ α₀ * ((N : ℝ) ^ L * ((N - L).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfall_le (by positivity)
      _ = (2 * δ * (N : ℝ)) ^ L * ((1 / 2 : ℝ) * ((N - L).factorial : ℝ)) := by
          dsimp [α₀]; rw [mul_pow]; ring
      _ ≤ (GoodInj.card : ℝ) * ((1 / 2 : ℝ) * ((N - L).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hGoodInj_lb (by positivity)
      _ ≤ (GoodPerm.card : ℝ) := hcard_union
  have hprod_pos : (0 : ℝ) < ((∏ p : P, (c p).factorial : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p _ ↦ Nat.factorial_pos (c p)
  have htot_eq : ((wordsOfCount N c).card : ℝ) * ((∏ p : P, (c p).factorial : ℕ) : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast hfib_tot.2
  have hgood_eq : (GoodPerm.card : ℝ) =
      ((goodWordsOfCount k₀ N c).card : ℝ) * ((∏ p : P, (c p).factorial : ℕ) : ℝ) := by
    exact_mod_cast hgood_perm_card
  exact le_of_mul_le_mul_right (by
    calc (α₀ * ((wordsOfCount N c).card : ℝ)) * ((∏ p : P, (c p).factorial : ℕ) : ℝ)
        = α₀ * (N.factorial : ℝ) := by rw [mul_assoc, htot_eq]
      _ ≤ (GoodPerm.card : ℝ) := hGoodPerm_lb
      _ = ((goodWordsOfCount k₀ N c).card : ℝ) * ((∏ p : P, (c p).factorial : ℕ) : ℝ) := hgood_eq)
    hprod_pos

end Papers.arxiv_2210_08543
