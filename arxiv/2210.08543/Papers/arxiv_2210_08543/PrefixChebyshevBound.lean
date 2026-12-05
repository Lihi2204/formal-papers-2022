module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.HypergeometricExchangeability

/-!
# Prefix Chebyshev Bound and Good Lattice Words (`arXiv:2210.08543`)

Lean 4 formalization of the without-replacement second-moment inequality on permutation partial
sums, safe prefix words, good lattice-prefix fibers `goodWordsOfCount`, and the injective
embedding lower bound `card_goodInj_lower_bound` supporting Step 2 of Theorem 2 in A. M. Vershik,
*One-dimensional central measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, Section 2, lines 181–184, before `\end{document}`),
under standard Lean axioms.

## Main declarations
- `card_fin_lt`, `perm_partialSum_sq_le`
- `exists_safe_prefix_word`, `goodWordsOfCount`, `mem_goodWordsOfCount`,
  `card_goodInj_lower_bound`

## Formalization notes
Uses the non-strict `offsetLatticeSequences` / `IsOffsetLatticePrefix` repair documented in
`LatticeSequences.lean` (`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

/-! ### Without-replacement Chebyshev bound and safe prefix embedding counts -/

/-- Number of indices in `Fin n` strictly less than `m ≤ n`. -/
theorem card_fin_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun q : Fin n ↦ (q : ℕ) < m).card = m :=
  (Finset.card_bij (fun (q : Fin n) _ ↦ (q : ℕ))
    (fun _ hq ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hq).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩).trans
    (Finset.card_range m)

private theorem card_perm_fixFinset {n : ℕ} (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun τ ↦ ∀ s ∈ S, τ s = s).card =
      (n - S.card).factorial := by
  let e : { τ : Equiv.Perm (Fin n) // ∀ s ∈ S, τ s = s } ≃ Equiv.Perm { x : Fin n // x ∉ S } :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        { toFun := fun x ↦ ⟨τ x.1, fun hx ↦ x.2 (τ.injective (hτ (τ x.1) hx).symm ▸ hx)⟩
          invFun := fun x ↦ ⟨τ.symm x.1, fun hx ↦ x.2 <| by
            have h0 := hτ _ hx; rw [← h0, τ.apply_symm_apply] at hx; exact hx⟩
          left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (τ.apply_symm_apply x.1) }
      invFun := fun σ ↦
        ⟨Equiv.ofBijective (fun x ↦ if hx : x ∈ S then x else (σ ⟨x, hx⟩).1)
            (Finite.injective_iff_bijective.mp fun x₁ x₂ h ↦ by
              by_cases h1 : x₁ ∈ S <;> by_cases h2 : x₂ ∈ S
              · simpa [h1, h2] using h
              · rw [dite_eq_left h1, dite_eq_right h2] at h; exact absurd (h ▸ h1) (σ ⟨x₂, h2⟩).2
              · rw [dite_eq_right h1, dite_eq_left h2] at h
                exact absurd (h.symm ▸ h2) (σ ⟨x₁, h1⟩).2
              · rw [dite_eq_right h1, dite_eq_right h2] at h
                exact congrArg Subtype.val (σ.injective (Subtype.ext h))),
          fun s hs ↦ by simp [hs]⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ S <;> simp [hx, hτ x]
      right_inv := fun _ ↦ by ext ⟨x, hx⟩; simp [hx] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm,
    Fintype.card_subtype_compl (· ∈ S), Fintype.card_fin, Fintype.card_coe]

/-- Without-replacement second-moment bound over `Equiv.Perm (Fin n)` for bounded zero-sum
weights `y : Fin n → ℝ`. -/
theorem perm_partialSum_sq_le {n : ℕ} (y : Fin n → ℝ) (hzero : ∑ r : Fin n, y r = 0)
    (hbound : ∀ r : Fin n, |y r| ≤ 2) {m : ℕ} (hm : m ≤ n) :
    ∑ τ : Equiv.Perm (Fin n),
        (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (q : ℕ) < m), y (τ q)) ^ 2 ≤
      4 * (m : ℝ) * (n.factorial : ℝ) := by
  let I : Finset (Fin n) := Finset.univ.filter fun q : Fin n ↦ (q : ℕ) < m
  have hI_card : I.card = m := card_fin_lt n m hm
  have hsum_y2 : ∑ r : Fin n, y r ^ 2 ≤ 4 * (n : ℝ) :=
    (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun r _ ↦ by
      have : y r ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hbound r); linarith).trans
      (by simp [mul_comm])
  have hsq_split : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
      (∑ q ∈ s, f q) ^ 2 = (∑ q ∈ s, f q ^ 2) + ∑ q₁ ∈ s, ∑ q₂ ∈ s.erase q₁, f q₁ * f q₂ :=
    fun s f ↦ by
      rw [sq (∑ q ∈ s, f q), Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q₁ hq₁ ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun q₂ ↦ f q₁ * f q₂) hq₁, sq]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hn1 : 1 ≤ n := lt_of_lt_of_le hm_pos hm
    change ∑ τ : Equiv.Perm (Fin n), (∑ q ∈ I, y (τ q)) ^ 2 ≤ 4 * (m : ℝ) * (n.factorial : ℝ)
    simp_rw [fun τ : Equiv.Perm (Fin n) ↦ hsq_split I (fun q ↦ y (τ q))]
    rw [Finset.sum_add_distrib]
    have hdiag : ∑ τ : Equiv.Perm (Fin n), ∑ q ∈ I, y (τ q) ^ 2 ≤
        4 * (m : ℝ) * (n.factorial : ℝ) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun _ ↦ 4 * (n.factorial : ℝ)) fun q _ ↦ ?_).trans
        (by simp [hI_card]; ring_nf; rfl)
      have hfib : ∑ τ : Equiv.Perm (Fin n), y (τ q) ^ 2 =
          ((n - 1).factorial : ℝ) * ∑ r : Fin n, y r ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : Equiv.Perm (Fin n) ↦ τ q)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2],
          Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ τ q = r).card =
            (n - 1).factorial := by
          rw [← Finset.card_singleton q, ← card_perm_fixFinset {q}]
          exact Finset.card_bij (fun τ _ ↦ Equiv.swap q r * τ)
            (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp [(Finset.mem_filter.mp hτ).2]⟩)
            (fun _ _ _ _ h ↦ mul_left_cancel h)
            (fun τ hτ ↦ ⟨Equiv.swap q r * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Equiv.Perm.coe_mul, Function.comp_apply,
                (Finset.mem_filter.mp hτ).2 q (Finset.mem_singleton_self q),
                Equiv.swap_apply_left]⟩, Equiv.swap_mul_self_mul q r τ⟩)
        rw [hcard]
      have hfac : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega : n ≠ 0)
      nlinarith [mul_le_mul_of_nonneg_left hsum_y2 (Nat.cast_nonneg (n - 1).factorial)]
    have hoff : ∑ τ : Equiv.Perm (Fin n),
        ∑ q₁ ∈ I, ∑ q₂ ∈ I.erase q₁, y (τ q₁) * y (τ q₂) ≤ 0 := by
      rcases lt_or_ge n 2 with hn2 | _
      · obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp (hI_card.trans (by omega : m = 1)); simp [hq₀]
      · rw [Finset.sum_comm]; refine Finset.sum_nonpos fun q₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_nonpos fun q₂ hq₂ ↦ ?_
        have hne : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₂).1.symm
        let S : Finset (Fin n × Fin n) := Finset.univ.offDiag
        have hpair : ∑ τ : Equiv.Perm (Fin n), y (τ q₁) * y (τ q₂) =
            ((n - 2).factorial : ℝ) * ∑ r ∈ S, y r.1 * y r.2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
            (g := fun τ : Equiv.Perm (Fin n) ↦ (τ q₁, τ q₂))
            (fun τ _ ↦ Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
              fun h ↦ hne (τ.injective h)⟩), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ⟨r₁, r₂⟩ hr ↦ ?_
          have hr12 : r₁ ≠ r₂ := (Finset.mem_offDiag.mp hr).2.2
          rw [Finset.sum_congr rfl fun τ hτ ↦ by
              have h := Prod.mk.inj (Finset.mem_filter.mp hτ).2; rw [h.1, h.2],
            Finset.sum_const, nsmul_eq_mul]
          let τ₀ : Equiv.Perm (Fin n) := Equiv.swap ((Equiv.swap q₁ r₁) q₂) r₂ * Equiv.swap q₁ r₁
          have hτ₀_1 : τ₀ q₁ = r₁ := by
            simp only [τ₀, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (by
              have := congrArg (Equiv.swap q₁ r₁) h; simpa using this)) hr12
          have hτ₀_2 : τ₀ q₂ = r₂ := by simp [τ₀]
          have hcard :
              (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ (τ q₁, τ q₂) = (r₁, r₂)).card =
                (n - 2).factorial := by
            rw [← Finset.card_pair hne, ← card_perm_fixFinset {q₁, q₂}]
            exact Finset.card_bij (fun τ _ ↦ τ₀⁻¹ * τ)
              (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs ↦ by
                have h := Prod.mk.inj (Finset.mem_filter.mp hτ).2
                rcases Finset.mem_insert.mp hs with rfl | hs2
                · simp [Equiv.Perm.inv_def, Equiv.symm_apply_eq, h.1, hτ₀_1]
                · rw [Finset.mem_singleton.mp hs2]
                  simp [Equiv.Perm.inv_def, Equiv.symm_apply_eq, h.2, hτ₀_2]⟩)
              (fun _ _ _ _ h ↦ mul_left_cancel h)
              (fun τ hτ ↦ ⟨τ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h := (Finset.mem_filter.mp hτ).2
                have h1 := h q₁ (Finset.mem_insert_self _ _)
                have h2 := h q₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, hτ₀_1, hτ₀_2]⟩,
                inv_mul_cancel_left τ₀ τ⟩)
          rw [hcard]
        have hsum_off : ∑ r ∈ S, y r.1 * y r.2 =
            ∑ r₁ : Fin n, ∑ r₂ ∈ Finset.univ.erase r₁, y r₁ * y r₂ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
            fun _ _ ↦ Finset.mem_univ _]
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_bij (fun r _ ↦ r.2)
            (fun ⟨a, b⟩ hr ↦ Finset.mem_erase.mpr ⟨fun h ↦
              (Finset.mem_offDiag.mp (Finset.mem_filter.mp hr).1).2.2
                ((Finset.mem_filter.mp hr).2.trans h.symm), Finset.mem_univ _⟩)
            (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 hb ↦ Prod.ext
              ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hb)
            (fun r₂ hr₂ ↦ ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_erase.mp hr₂).1.symm⟩, rfl⟩, rfl⟩)
            (fun ⟨_, _⟩ hr ↦ by rw [(Finset.mem_filter.mp hr).2])
        rw [hpair, hsum_off]; refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
        have hsq := hsq_split Finset.univ y; rw [hzero] at hsq
        nlinarith [Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ sq_nonneg (y r)]
    linarith

/-- Existence of a safe `k₀`-offset lattice prefix word whose symbols all carry positive mass
under `Λ` and satisfy the margin `wordCount w b + (M + 1) ≤ wordCount w a` whenever `b < a`. -/
theorem exists_safe_prefix_word {P : Type*} [PartialOrder P] [Fintype P]
    {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ)
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) (M : ℕ) :
    ∃ (L : ℕ) (w : Fin L → P), (∀ i : Fin L, 0 < Λ (w i)) ∧ IsOffsetLatticePrefix k₀ w ∧
      ∀ ⦃a b : P⦄, b < a → wordCount w b + (M + 1) ≤ wordCount w a := by
  classical
  obtain ⟨L, w, hw_pos, hw_pref, hw_margin⟩ := exists_offsetLatticePrefix_margin hΛ hord hk₀ M
  exact ⟨L, w, hw_pos, hw_pref, fun _ _ hba ↦ by simpa only [wordCount_def] using hw_margin hba⟩

/-- Finset of `k₀`-offset lattice prefix words of length `N` having symbol counts `c`. -/
def goodWordsOfCount {P : Type*} [PartialOrder P] [Fintype P] (k₀ : P → ℕ) (N : ℕ)
    (c : P → ℕ) : Finset (Fin N → P) :=
  let _ := Classical.decPred (@IsOffsetLatticePrefix P _ k₀ N)
  (wordsOfCount N c).filter (IsOffsetLatticePrefix k₀)

/-- Definitional unfolding of `goodWordsOfCount` using an explicit decidability instance. -/
theorem goodWordsOfCount_def {P : Type*} [PartialOrder P] [Fintype P] (k₀ : P → ℕ) (N : ℕ)
    (c : P → ℕ) [DecidablePred (@IsOffsetLatticePrefix P _ k₀ N)] :
    goodWordsOfCount k₀ N c = (wordsOfCount N c).filter (IsOffsetLatticePrefix k₀) := by
  simp only [goodWordsOfCount]
  congr!

/-- Membership characterization for `goodWordsOfCount`. -/
@[simp, grind =]
theorem mem_goodWordsOfCount {P : Type*} [PartialOrder P] [Fintype P] {k₀ : P → ℕ}
    {N : ℕ} {c : P → ℕ} {w : Fin N → P} :
    w ∈ goodWordsOfCount k₀ N c ↔
      (∀ p : P, wordCount w p = c p) ∧ IsOffsetLatticePrefix k₀ w := by
  classical
  rw [goodWordsOfCount_def, Finset.mem_filter, mem_wordsOfCount]

/-- Lower bound on the number of embeddings `Fin L ↪ Fin N` pulling `w_ref` back to `w_star`. -/
theorem card_goodInj_lower_bound {P : Type*} [DecidableEq P]
    {Λ : P → ℝ} {δ : ℝ} (_hδ_pos : 0 < δ) (hδ_pos_bound : ∀ p : P, 0 < Λ p → 4 * δ ≤ Λ p)
    {L N : ℕ} (hL_le_δN : (L : ℝ) ≤ δ * (N : ℝ))
    {w_star : Fin L → P} (hw_pos : ∀ i : Fin L, 0 < Λ (w_star i))
    {c : P → ℕ} (hc_close : ∀ p : P, |(c p : ℝ) - N * Λ p| ≤ δ * N)
    {w_ref : Fin N → P} (hw_ref_cnt : ∀ p : P, wordCount w_ref p = c p) :
    (2 * δ * (N : ℝ)) ^ L ≤
      ((Finset.univ.filter fun ι : Fin L ↪ Fin N ↦
        ∀ i : Fin L, w_ref (ι i) = w_star i).card : ℝ) := by
  classical
  have hind : ∀ r (hr : r ≤ L), (2 * δ * (N : ℝ)) ^ r ≤
      ((Finset.univ.filter fun ι : Fin r ↪ Fin N ↦
          ∀ i : Fin r, w_ref (ι i) = w_star (Fin.castLE hr i)).card : ℝ) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      have hrL : r < L := Nat.lt_of_succ_le hr
      let S_prev := Finset.univ.filter fun ι : Fin r ↪ Fin N ↦
        ∀ i : Fin r, w_ref (ι i) = w_star (Fin.castLE hrL.le i)
      let S_next := Finset.univ.filter fun ι : Fin (r + 1) ↪ Fin N ↦
        ∀ i : Fin (r + 1), w_ref (ι i) = w_star (Fin.castLE hr i)
      let restr : (Fin (r + 1) ↪ Fin N) → (Fin r ↪ Fin N) := fun ι ↦
        ⟨fun i ↦ ι i.castSucc, fun _ _ h ↦ Fin.castSucc_injective _ (ι.injective h)⟩
      have hfib_r : ∀ ι₀ ∈ S_prev,
          2 * δ * (N : ℝ) ≤ ((S_next.filter fun ι ↦ restr ι = ι₀).card : ℝ) := fun ι₀ hι₀ ↦ by
        let p₀ : P := w_star ⟨r, hrL⟩
        let Cand : Finset (Fin N) :=
          Finset.univ.filter fun k : Fin N ↦ w_ref k = p₀ ∧ k ∉ Set.range ι₀
        have hcand_card : (S_next.filter fun ι ↦ restr ι = ι₀).card = Cand.card :=
          Finset.card_bij (fun ι _ ↦ ι (Fin.last r))
            (fun ι hι ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hι).1).2 (Fin.last r), fun ⟨i, hi⟩ ↦
              Fin.castSucc_ne_last i (ι.injective
                ((congrFun (congrArg DFunLike.coe (Finset.mem_filter.mp hι).2) i).trans hi))⟩)
            (fun ι₁ h1 ι₂ h2 h ↦ by
              ext j : 1; obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
              · exact (congrFun (congrArg DFunLike.coe (Finset.mem_filter.mp h1).2) i).trans
                  (congrFun (congrArg DFunLike.coe (Finset.mem_filter.mp h2).2) i).symm
              · exact h)
            (fun k hk ↦ by
              have hk' := (Finset.mem_filter.mp hk).2
              let snocFun : Fin (r + 1) → Fin N := fun j ↦
                if hj : (j : ℕ) < r then ι₀ ⟨j, hj⟩ else k
              have hsc : ∀ i : Fin r, snocFun i.castSucc = ι₀ i := fun i ↦ by simp [snocFun, i.isLt]
              have hsl : snocFun (Fin.last r) = k := by simp [snocFun]
              refine ⟨⟨snocFun, fun j₁ j₂ h ↦ by
                  obtain ⟨i₁, rfl⟩ | rfl := j₁.eq_castSucc_or_eq_last <;>
                    obtain ⟨i₂, rfl⟩ | rfl := j₂.eq_castSucc_or_eq_last
                  · rw [hsc, hsc] at h; exact congrArg Fin.castSucc (ι₀.injective h)
                  · rw [hsc, hsl] at h; exact absurd ⟨i₁, h⟩ hk'.2
                  · rw [hsl, hsc] at h; exact absurd ⟨i₂, h.symm⟩ hk'.2
                  · rfl⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
                  obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
                  · change w_ref (snocFun i.castSucc) = _; rw [hsc]
                    exact (Finset.mem_filter.mp hι₀).2 i
                  · change w_ref (snocFun (Fin.last r)) = _; rw [hsl]; exact hk'.1⟩,
                  by ext i : 1; exact hsc i⟩, hsl⟩)
        have hcard_ge : c p₀ - r ≤ Cand.card := by
          have h1 : (Finset.univ.filter (fun k : Fin N ↦ w_ref k = p₀) \
              Finset.univ.image ι₀).card ≤ Cand.card :=
            Finset.card_le_card fun k hk ↦ by
              rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image] at hk
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1.2,
                fun ⟨i, hi⟩ ↦ hk.2 ⟨i, Finset.mem_univ _, hi⟩⟩
          have h2 := Finset.le_card_sdiff (Finset.univ.image ι₀)
            (Finset.univ.filter fun k : Fin N ↦ w_ref k = p₀)
          have h0 := hw_ref_cnt p₀; rw [wordCount_def, count_prefixMultiset] at h0
          rw [Finset.card_image_of_injective _ ι₀.injective, Finset.card_univ,
            Fintype.card_fin, h0] at h2
          omega
        have hNΛ : 4 * δ * (N : ℝ) ≤ (N : ℝ) * Λ p₀ := by
          nlinarith [hδ_pos_bound p₀ (hw_pos ⟨r, hrL⟩), Nat.cast_nonneg (α := ℝ) N]
        have hr_L : (r : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hrL.le
        have hr_le : (r : ℝ) ≤ (c p₀ : ℝ) := by linarith [(abs_le.mp (hc_close p₀)).1]
        rw [hcand_card]
        calc 2 * δ * (N : ℝ) ≤ (c p₀ : ℝ) - (r : ℝ) := by linarith [(abs_le.mp (hc_close p₀)).1]
          _ = ((c p₀ - r : ℕ) : ℝ) := (Nat.cast_sub (by exact_mod_cast hr_le)).symm
          _ ≤ (Cand.card : ℝ) := Nat.cast_le.mpr hcard_ge
      have htot_cast : (S_prev.card : ℝ) * (2 * δ * (N : ℝ)) ≤ (S_next.card : ℝ) := by
        have hsum_ge := Finset.sum_le_sum hfib_r
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum_ge
        have htot_r : (S_next.card : ℝ) =
            ∑ ι₀ ∈ S_prev, ((S_next.filter fun ι ↦ restr ι = ι₀).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := restr) (s := S_next) (t := S_prev)
            fun ι hι ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_filter.mp hι).2 i.castSucc⟩
        linarith
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (ih hrL.le) (by positivity)).trans htot_cast
  simpa using hind L le_rfl

end Papers.arxiv_2210_08543
