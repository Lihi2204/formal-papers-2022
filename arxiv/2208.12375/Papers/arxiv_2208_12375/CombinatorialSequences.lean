module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.RookPolynomial
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Papers.arxiv_2208_12375.BasisChange

/-!
# Combinatorial Sequences as Change-of-Basis Matrices

This module identifies the change-of-basis matrix `basisChangeMatrix R a e` from
`Papers/arxiv_2208_12375/BasisChange.lean` with classical combinatorial sequences for suitable
specializations of `a` and `e`, following Section 1 (Introduction items 1--5 and Remark 1) of
Galvin and Zhang (`main.tex`).

## Main declarations

- **Classical combinatorial matrices (`main.tex:99-102`)**:
  - `Papers.arxiv_2208_12375.basisChangeMatrix_choose`: binomial coefficients $\binom{m}{k}$.
  - `Papers.arxiv_2208_12375.basisChangeMatrix_stirlingSecond`: Stirling numbers of the second
    kind `Nat.stirlingSecond m k`.
  - `Papers.arxiv_2208_12375.basisChangeMatrix_stirlingFirst`: unsigned Stirling numbers of the
    first kind `Nat.stirlingFirst m k`.
  - `Papers.arxiv_2208_12375.basisChangeMatrix_lahNumber`: unsigned Lah numbers
    `Nat.lahNumber m k`.
- **Ferrers boards and rook numbers (`main.tex:103`)**:
  - `Papers.arxiv_2208_12375.ferrersBoard`, `Papers.arxiv_2208_12375.ferrersBoard_def`,
    `Papers.arxiv_2208_12375.mem_ferrersBoard`, `Papers.arxiv_2208_12375.ferrersBoard_zero`,
    `Papers.arxiv_2208_12375.ferrersBoard_subset_succ`: 0-indexed Ferrers board of column
    heights `b`.
  - `Papers.arxiv_2208_12375.rookNumber_ferrersBoard_eq_zero_of_cols_lt`,
    `Papers.arxiv_2208_12375.rookNumber_ferrersBoard_eq_zero_of_lt`,
    `Papers.arxiv_2208_12375.rookNumber_ferrersBoard_succ_succ`,
    `Papers.arxiv_2208_12375.rookNumber_ferrersBoard_self`,
    `Papers.arxiv_2208_12375.exists_eq_of_monotone_lt`:
    rook numbers `Combinatorics.rookNumber` (from
    `PaperLib.Combinatorics.Chessboard.RookPolynomial`), pigeonhole vanishing, column-addition
    recurrence, and discrete intermediate value theorem.
  - `Papers.arxiv_2208_12375.basisChangeMatrix_ferrersRook_col_zero`,
    `Papers.arxiv_2208_12375.basisChangeMatrix_ferrersRook_of_le`,
    `Papers.arxiv_2208_12375.basisChangeMatrix_ferrersRook`:
    rook-number formula for `a i = i` and `e i = i - b i` when `b` is monotone.
- **Central factorial numbers (`main.tex:244`)**:
  - `Papers.arxiv_2208_12375.centralFactorialSecond_add_two`: recurrence
    $T(m + 2, k + 2) = T(m, k) + \bigl(\tfrac{k + 2}{2}\bigr)^2 T(m, k + 2)$.
  - `Papers.arxiv_2208_12375.centralFactorialSecond_two_mul`,
    `Papers.arxiv_2208_12375.algebraMap_centralFactorialSecond_two_mul`:
    even-indexed central factorial numbers $T(2m, 2k)$ as `basisChangeMatrix` entries for
    $a_i = i^2$ and $e_i = 0$ over $\mathbb{Q}$ and any commutative $\mathbb{Q}$-algebra.
- **Sanity checks and guard sharpness**:
  - `Papers.arxiv_2208_12375.basisChangeMatrix_intro_examples`,
    `Papers.arxiv_2208_12375.basisChangeMatrix_ferrersRook_examples`,
    `Papers.arxiv_2208_12375.basisChangeMatrix_ferrersRook_guard_witness`,
    `Papers.arxiv_2208_12375.centralFactorialSecond_basisChange_witness`.

## Source correspondence

Source file: `main.tex`, Section 1:

- Intro Item 1 (`main.tex:99`): `basisChangeMatrix_choose`.
- Intro Item 2 (`main.tex:100`): `basisChangeMatrix_stirlingSecond`.
- Intro Item 3 (`main.tex:101`): `basisChangeMatrix_stirlingFirst`.
- Intro Item 4 (`main.tex:102`): `basisChangeMatrix_lahNumber`.
- Intro Item 5 (`main.tex:103`): `ferrersBoard`, `Combinatorics.rookNumber`,
  `rookNumber_ferrersBoard_eq_zero_of_lt`, `rookNumber_ferrersBoard_succ_succ`,
  `basisChangeMatrix_ferrersRook_of_le`, `basisChangeMatrix_ferrersRook`.
- Remark 1 central factorial numbers (`main.tex:244`): `centralFactorialSecond_add_two`,
  `centralFactorialSecond_two_mul`, `algebraMap_centralFactorialSecond_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset Combinatorics PaperLib.Combinatorics

/-! ### Helper: matching change-of-basis matrices via the triangular recurrence -/

private lemma basisChangeMatrix_eq_of_rec {R : Type*} [CommRing R] {n : ℕ}
    (a e : Fin n → R) (f : ℕ → ℕ → R)
    (h00 : f 0 0 = 1)
    (h0s : ∀ k, f 0 (k + 1) = 0)
    (hlt : ∀ i j, i < j → f i j = 0)
    (hs0 : ∀ m : Fin n, f (m.1 + 1) 0 = (a ⟨0, m.pos⟩ - e m) * f m.1 0)
    (hss : ∀ m k : Fin n, ∃ c : R,
      (∀ hk : k.1 + 1 < n, c = a ⟨k.1 + 1, hk⟩ - e m) ∧
        f (m.1 + 1) (k.1 + 1) = f m.1 k.1 + c * f m.1 (k.1 + 1))
    (m k : Fin (n + 1)) :
    basisChangeMatrix R a e m k = f m.1 k.1 := by
  induction m using Fin.induction generalizing k with
  | zero =>
    cases k using Fin.cases with
    | zero => simp [h00]
    | succ k =>
      simpa [h0s] using basisChangeMatrix_zero_of_pos a e (Fin.succ_pos k)
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      rw [basisChangeMatrix_succ_zero, Fin.val_succ, Fin.val_zero, hs0 m, ih 0,
        Fin.val_castSucc, Fin.val_zero]
    | succ k =>
      rw [basisChangeMatrix_succ_succ]
      obtain ⟨c, hc, hf⟩ := hss m k
      rw [Fin.val_succ, Fin.val_succ, hf, ih k.castSucc, ih k.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs with hk
      · rw [hc hk]
      · have hmk : m.1 < k.1 + 1 := by omega
        rw [hlt m.1 (k.1 + 1) hmk, mul_zero, mul_zero]

/-! ### Introduction items 1--4: Binomial, Stirling, and Lah matrices -/

section IntroClassical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Introduction item 1**: taking `a_i = 0` and `e_i = -1` produces the matrix of binomial
coefficients $\binom{m}{k}$. -/
theorem basisChangeMatrix_choose (m k : Fin (n + 1)) :
    basisChangeMatrix R (fun _ ↦ 0) (fun _ ↦ -1) m k = (m.1.choose k.1 : R) := by
  refine basisChangeMatrix_eq_of_rec _ _ (fun i j ↦ (i.choose j : R))
    (by simp) (fun _ ↦ by simp)
    (fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij])
    (fun _ ↦ by simp) (fun m k ↦ ⟨1, fun _ ↦ by ring, by
      rw [Nat.choose_succ_succ m.1 k.1, Nat.cast_add, one_mul]⟩) m k

/-- **Introduction item 2**: taking `a_i = i` and `e_i = 0` (0-indexed) produces the matrix of
Stirling numbers of the second kind `Nat.stirlingSecond m k`. -/
theorem basisChangeMatrix_stirlingSecond (m k : Fin (n + 1)) :
    basisChangeMatrix R (fun i ↦ (i.1 : R)) (fun _ ↦ 0) m k =
      (Nat.stirlingSecond m.1 k.1 : R) := by
  refine basisChangeMatrix_eq_of_rec _ _ (fun i j ↦ (Nat.stirlingSecond i j : R))
    (by simp) (fun _ ↦ by simp)
    (fun _ _ hij ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt hij])
    (fun _ ↦ by simp) (fun m k ↦ ⟨(k.1 + 1 : R), fun _ ↦ by simp, by
      rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring⟩) m k

/-- **Introduction item 3**: taking `a_i = 0` and `e_i = -i` (0-indexed) produces the matrix of
unsigned Stirling numbers of the first kind `Nat.stirlingFirst m k`. -/
theorem basisChangeMatrix_stirlingFirst (m k : Fin (n + 1)) :
    basisChangeMatrix R (fun _ ↦ 0) (fun i ↦ -(i.1 : R)) m k =
      (Nat.stirlingFirst m.1 k.1 : R) := by
  refine basisChangeMatrix_eq_of_rec _ _ (fun i j ↦ (Nat.stirlingFirst i j : R))
    (by simp) (fun _ ↦ by simp)
    (fun _ _ hij ↦ by simp [Nat.stirlingFirst_eq_zero_of_lt hij])
    (fun m ↦ by
      rw [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_sub, neg_neg]
      cases hm : m.1 with
      | zero => simp
      | succ m' => simp [Nat.stirlingFirst_succ_zero])
    (fun m k ↦ ⟨(m.1 : R), fun _ ↦ by simp, by
      rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
      ring⟩) m k

/-- **Introduction item 4**: taking `a_i = i` and `e_i = -i` (0-indexed) produces the matrix of
unsigned Lah numbers `Nat.lahNumber m k`. -/
theorem basisChangeMatrix_lahNumber (m k : Fin (n + 1)) :
    basisChangeMatrix R (fun i ↦ (i.1 : R)) (fun i ↦ -(i.1 : R)) m k =
      (Nat.lahNumber m.1 k.1 : R) := by
  refine basisChangeMatrix_eq_of_rec _ _ (fun i j ↦ (Nat.lahNumber i j : R))
    (by simp) (fun _ ↦ by simp)
    (fun _ _ hij ↦ by simp [Nat.lahNumber_eq_zero_of_lt hij])
    (fun m ↦ by
      rw [Nat.lahNumber_succ_zero, Nat.cast_zero, zero_sub, neg_neg]
      cases hm : m.1 with
      | zero => simp
      | succ m' => simp [Nat.lahNumber_succ_zero])
    (fun m k ↦ ⟨(m.1 + k.1 + 1 : R), fun _ ↦ by simp; ring, by
      rw [Nat.lahNumber_succ_succ, Nat.cast_add, Nat.cast_mul]
      push_cast
      ring⟩) m k

end IntroClassical


/-! ### Ferrers boards, rook numbers, and discrete IVT -/

/-- The 0-indexed Ferrers board with `m` columns `0, ..., m - 1` and column heights `b 0, ...,
b (m - 1)`, consisting of cells `(r, j)` with `j < m` and `r < b j`. -/
def ferrersBoard (b : ℕ → ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).biUnion fun j ↦ Finset.range (b j) ×ˢ {j}

/-- Unfolding identity for `ferrersBoard`. -/
theorem ferrersBoard_def (b : ℕ → ℕ) (m : ℕ) :
    ferrersBoard b m = (Finset.range m).biUnion fun j ↦ Finset.range (b j) ×ˢ {j} :=
  rfl

/-- Membership characterization for `ferrersBoard`. -/
@[simp, grind =]
theorem mem_ferrersBoard {b : ℕ → ℕ} {m : ℕ} {c : ℕ × ℕ} :
    c ∈ ferrersBoard b m ↔ c.2 < m ∧ c.1 < b c.2 := by
  rw [ferrersBoard_def, Finset.mem_biUnion]
  simp only [Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
  exact ⟨fun ⟨_, hj, h1, heq⟩ ↦ heq ▸ ⟨hj, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨c.2, h2, h1, rfl⟩⟩

/-- The Ferrers board with `0` columns is empty. -/
@[simp]
theorem ferrersBoard_zero (b : ℕ → ℕ) : ferrersBoard b 0 = ∅ := by
  ext c; simp

/-- Adding a column increases a Ferrers board under subset inclusion. -/
theorem ferrersBoard_subset_succ (b : ℕ → ℕ) (m : ℕ) :
    ferrersBoard b m ⊆ ferrersBoard b (m + 1) := by
  intro c hc
  rw [mem_ferrersBoard] at hc ⊢
  exact ⟨Nat.lt_succ_of_lt hc.1, hc.2⟩

/-- Column pigeonhole vanishing: a Ferrers board with `m` columns admits no non-attacking
placement of `r > m` rooks. -/
theorem rookNumber_ferrersBoard_eq_zero_of_cols_lt (b : ℕ → ℕ) {m r : ℕ} (hmr : m < r) :
    rookNumber (ferrersBoard b m) r = 0 := by
  rw [Combinatorics.rookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ρ hρ hcard
  have hna := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hρ)
  have hinj : Set.InjOn Prod.snd ρ := fun c₁ hc₁ c₂ hc₂ heq ↦
    by_contra fun hne ↦ (hna.2 c₁ hc₁ c₂ hc₂ hne).2 heq
  have himg_card : (ρ.image Prod.snd).card = ρ.card := Finset.card_image_of_injOn hinj
  have himg_sub : ρ.image Prod.snd ⊆ Finset.range m := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (mem_ferrersBoard.mp (hna.1 hc)).1
  have hle := (Finset.card_le_card himg_sub).trans_eq (Finset.card_range m)
  omega

/-- Row pigeonhole vanishing: for monotone column heights `b`, if `b m < r` then
`ferrersBoard b m` admits no non-attacking placement of `r` rooks. -/
theorem rookNumber_ferrersBoard_eq_zero_of_lt {b : ℕ → ℕ} (hb : Monotone b) {m r : ℕ}
    (hbr : b m < r) :
    rookNumber (ferrersBoard b m) r = 0 := by
  rw [Combinatorics.rookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ρ hρ hcard
  have hna := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hρ)
  have hinj : Set.InjOn Prod.fst ρ := fun c₁ hc₁ c₂ hc₂ heq ↦
    by_contra fun hne ↦ (hna.2 c₁ hc₁ c₂ hc₂ hne).1 heq
  have himg_card : (ρ.image Prod.fst).card = ρ.card := Finset.card_image_of_injOn hinj
  have himg_sub : ρ.image Prod.fst ⊆ Finset.range (b m) := by
    intro i hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    have hcell := mem_ferrersBoard.mp (hna.1 hc)
    exact Finset.mem_range.mpr (lt_of_lt_of_le hcell.2 (hb hcell.1.le))
  have hle := (Finset.card_le_card himg_sub).trans_eq (Finset.card_range (b m))
  omega

/-- Column-addition recurrence for rook numbers of Ferrers boards with monotone column heights
`b`: $R_{r + 1}(B_{m + 1}) = R_{r + 1}(B_m) + (b_m - r) R_r(B_m)$. -/
theorem rookNumber_ferrersBoard_succ_succ {b : ℕ → ℕ} (hb : Monotone b) (m r : ℕ) :
    rookNumber (ferrersBoard b (m + 1)) (r + 1) =
      rookNumber (ferrersBoard b m) (r + 1) + (b m - r) * rookNumber (ferrersBoard b m) r := by
  classical
  let B₁ := ferrersBoard b (m + 1)
  let B₀ := ferrersBoard b m
  let S := (rookPlacements B₁).filter fun ρ ↦ ρ.card = r + 1
  let T := (rookPlacements B₀).filter fun τ ↦ τ.card = r
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun ρ ↦ ∃ c ∈ ρ, c.2 = m)
  rw [add_comm] at hsplit
  have hS0 : (S.filter fun ρ ↦ ¬ ∃ c ∈ ρ, c.2 = m) =
      (rookPlacements B₀).filter fun ρ ↦ ρ.card = r + 1 := by
    ext ρ
    simp only [S, Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff,
      not_exists, not_and]
    constructor
    · rintro ⟨⟨⟨hsub, hna⟩, hcard⟩, hno⟩
      have hsub0 : ρ ⊆ B₀ := by
        intro c hc
        have hc1 := mem_ferrersBoard.mp (hsub hc)
        exact mem_ferrersBoard.mpr ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hc1.1) (hno c hc), hc1.2⟩
      exact ⟨⟨hsub0, hna⟩, hcard⟩
    · rintro ⟨⟨hsub0, hna⟩, hcard⟩
      have hsub1 : ρ ⊆ B₁ := hsub0.trans (ferrersBoard_subset_succ b m)
      exact ⟨⟨⟨hsub1, hna⟩, hcard⟩, fun c hc ↦ (mem_ferrersBoard.mp (hsub0 hc)).1.ne⟩
  let block : Finset (ℕ × ℕ) → Finset (Finset (ℕ × ℕ)) := fun τ ↦
    (Finset.range (b m) \ τ.image Prod.fst).image fun i ↦ insert (i, m) τ
  have hS1 : (S.filter fun ρ ↦ ∃ c ∈ ρ, c.2 = m) = T.biUnion block := by
    ext ρ
    simp only [S, T, block, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_range, mem_rookPlacements, isNonAttackingRookPlacement_iff]
    constructor
    · rintro ⟨⟨⟨hsub, hna⟩, hcard⟩, ⟨c, hc, hcm⟩⟩
      let i := c.1
      have hc_eq : c = (i, m) := Prod.ext rfl hcm
      rw [hc_eq] at hc
      have hi_lt : i < b m := (mem_ferrersBoard.mp (hsub hc)).2
      let τ := ρ.erase (i, m)
      have hτ_sub : τ ⊆ B₀ := by
        intro d hd
        have hd_ne : d ≠ (i, m) := (Finset.mem_erase.mp hd).1
        have hd_ρ : d ∈ ρ := (Finset.mem_erase.mp hd).2
        have hd1 := mem_ferrersBoard.mp (hsub hd_ρ)
        have hdm : d.2 ≠ m := (hna (i, m) hc d hd_ρ hd_ne.symm).2.symm
        exact mem_ferrersBoard.mpr ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hd1.1) hdm, hd1.2⟩
      have hτ_card : τ.card = r := by
        have h := Finset.card_erase_add_one hc
        change τ.card + 1 = ρ.card at h
        omega
      have hτ_na : ∀ c₁ ∈ τ, ∀ c₂ ∈ τ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 :=
        fun c₁ hc₁ c₂ hc₂ hne ↦
          hna c₁ (Finset.mem_of_mem_erase hc₁) c₂ (Finset.mem_of_mem_erase hc₂) hne
      have hi_not : ¬ ∃ d ∈ τ, d.1 = i := by
        rintro ⟨d, hd, heq⟩
        have hd_ne : d ≠ (i, m) := (Finset.mem_erase.mp hd).1
        have hd_ρ : d ∈ ρ := (Finset.mem_erase.mp hd).2
        exact (hna (i, m) hc d hd_ρ hd_ne.symm).1 heq.symm
      exact ⟨τ, ⟨⟨hτ_sub, hτ_na⟩, hτ_card⟩, i, ⟨hi_lt, hi_not⟩, Finset.insert_erase hc⟩
    · rintro ⟨τ, ⟨⟨hτ_sub, hτ_na⟩, hτ_card⟩, i, ⟨hi_lt, hi_not⟩, rfl⟩
      have him_not : (i, m) ∉ τ := fun hmem ↦ (mem_ferrersBoard.mp (hτ_sub hmem)).1.ne rfl
      have hsub1 : insert (i, m) τ ⊆ B₁ := by
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hdτ
        · exact mem_ferrersBoard.mpr ⟨Nat.lt_succ_self m, hi_lt⟩
        · exact ferrersBoard_subset_succ b m (hτ_sub hdτ)
      have hcard1 : (insert (i, m) τ).card = r + 1 := by
        rw [Finset.card_insert_of_notMem him_not, hτ_card]
      have hna1 : ∀ c₁ ∈ insert (i, m) τ, ∀ c₂ ∈ insert (i, m) τ,
          c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 := by
        intro c₁ hc₁ c₂ hc₂ hne
        rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | h2
        · exact absurd rfl hne
        · have hc₂_m : c₂.2 < m := (mem_ferrersBoard.mp (hτ_sub h2)).1
          exact ⟨fun heq ↦ hi_not ⟨c₂, h2, heq.symm⟩, hc₂_m.ne'⟩
        · have hc₁_m : c₁.2 < m := (mem_ferrersBoard.mp (hτ_sub h1)).1
          exact ⟨fun heq ↦ hi_not ⟨c₁, h1, heq⟩, hc₁_m.ne⟩
        · exact hτ_na c₁ h1 c₂ h2 hne
      exact ⟨⟨⟨hsub1, hna1⟩, hcard1⟩, ⟨(i, m), Finset.mem_insert_self _ _, rfl⟩⟩
  have hinj_pair : ∀ τ₁ ∈ T, ∀ τ₂ ∈ T, ∀ i₁ i₂,
      insert (i₁, m) τ₁ = insert (i₂, m) τ₂ → i₁ = i₂ ∧ τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ i₁ i₂ heq
    have hsub₁ : τ₁ ⊆ B₀ :=
      (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp (Finset.mem_filter.mp hτ₁).1)).1
    have hsub₂ : τ₂ ⊆ B₀ :=
      (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp (Finset.mem_filter.mp hτ₂).1)).1
    have hmem₁ : (i₁, m) ∈ insert (i₂, m) τ₂ := heq ▸ Finset.mem_insert_self _ _
    have hnot₂ : (i₁, m) ∉ τ₂ := fun hm ↦ (mem_ferrersBoard.mp (hsub₂ hm)).1.ne rfl
    have heq_cell : (i₁, m) = (i₂, m) := (Finset.mem_insert.mp hmem₁).resolve_right hnot₂
    have hi : i₁ = i₂ := (Prod.mk.inj heq_cell).1
    subst hi
    have hnot₁ : (i₁, m) ∉ τ₁ := fun hm ↦ (mem_ferrersBoard.mp (hsub₁ hm)).1.ne rfl
    have heq_er : (insert (i₁, m) τ₁).erase (i₁, m) = (insert (i₁, m) τ₂).erase (i₁, m) :=
      congrArg (fun s ↦ s.erase (i₁, m)) heq
    rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at heq_er
    exact ⟨rfl, heq_er⟩
  have hdisj : (T : Set (Finset (ℕ × ℕ))).PairwiseDisjoint block := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    simp only [block, Finset.mem_image] at h1 h2
    obtain ⟨i₁, _, rfl⟩ := h1
    obtain ⟨i₂, _, heq⟩ := h2
    exact hne (hinj_pair τ₁ hτ₁ τ₂ hτ₂ i₁ i₂ heq.symm).2
  have hblock_card : ∀ τ ∈ T, (block τ).card = b m - r := by
    intro τ hτ
    have hmem := Finset.mem_filter.mp hτ
    have hna := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hmem.1)
    have hcard_img : (τ.image Prod.fst).card = r := by
      rw [Finset.card_image_of_injOn, hmem.2]
      intro c₁ hc₁ c₂ hc₂ heq
      exact by_contra fun hne ↦ (hna.2 c₁ hc₁ c₂ hc₂ hne).1 heq
    have hsub_img : τ.image Prod.fst ⊆ Finset.range (b m) := by
      intro i hi
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
      have hc0 := mem_ferrersBoard.mp (hna.1 hc)
      exact Finset.mem_range.mpr (lt_of_lt_of_le hc0.2 (hb hc0.1.le))
    have hinj_i :
        Set.InjOn (fun i ↦ insert (i, m) τ) ((Finset.range (b m) \ τ.image Prod.fst : Finset ℕ) :
          Set ℕ) :=
      fun i₁ _ i₂ _ heq ↦ (hinj_pair τ hτ τ hτ i₁ i₂ heq).1
    dsimp only [block]
    rw [Finset.card_image_of_injOn hinj_i, Finset.card_sdiff_of_subset hsub_img,
      Finset.card_range, hcard_img]
  rw [Combinatorics.rookNumber_def, ← hsplit, hS0, hS1, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl hblock_card, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- Main-diagonal product formula for monotone Ferrers boards:
$R_m(B_m) = \prod_{i = 0}^{m - 1} (b_i - i)$ (with truncated `ℕ` subtraction). -/
theorem rookNumber_ferrersBoard_self {b : ℕ → ℕ} (hb : Monotone b) (m : ℕ) :
    rookNumber (ferrersBoard b m) m = ∏ i ∈ Finset.range m, (b i - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rookNumber_ferrersBoard_succ_succ hb m m,
      rookNumber_ferrersBoard_eq_zero_of_cols_lt b (Nat.lt_succ_self m), zero_add, ih,
      Finset.prod_range_succ, mul_comm]

/-- Discrete intermediate value theorem for monotone functions `b : ℕ → ℕ`: if `b i < i` for some
`i < m`, then `b j = j` for some `j < m`. -/
theorem exists_eq_of_monotone_lt {b : ℕ → ℕ} (hb : Monotone b) {m : ℕ}
    (h : ∃ i < m, b i < i) : ∃ i < m, b i = i := by
  classical
  let S : Finset ℕ := (Finset.range m).filter fun i ↦ b i < i
  have hS : S.Nonempty := by
    obtain ⟨i, him, hbi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hbi⟩⟩
  let k := S.min' hS
  have hk_mem := Finset.mem_filter.mp (S.min'_mem hS)
  have hk_lt_m : k < m := Finset.mem_range.mp hk_mem.1
  have hk_bi : b k < k := hk_mem.2
  cases hk_eq : k with
  | zero =>
    rw [hk_eq] at hk_bi
    exact absurd hk_bi (Nat.not_lt_zero _)
  | succ i =>
    have hi_lt_k : i < k := by omega
    have hi_lt_m : i < m := hi_lt_k.trans hk_lt_m
    have hi_not_mem : i ∉ S := fun hmem ↦ Nat.not_le_of_gt hi_lt_k (Finset.min'_le S i hmem)
    have hi_ge : i ≤ b i := by
      simp only [S, Finset.mem_filter, Finset.mem_range, hi_lt_m, true_and, not_lt] at hi_not_mem
      exact hi_not_mem
    have hi_le : b i ≤ i := by
      have hmono : b i ≤ b (i + 1) := hb (Nat.le_succ i)
      rw [hk_eq] at hk_bi
      omega
    exact ⟨i, hi_lt_m, le_antisymm hi_le hi_ge⟩


/-! ### Introduction item 5: Ferrers board rook numbers as `basisChangeMatrix` entries -/

section IntroFerrers

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Column-`0` evaluation of the Ferrers specialization `a_i = i`, `e_i = i - b_i`, proved directly
from the column-`0` product formula using `exists_eq_of_monotone_lt`. -/
theorem basisChangeMatrix_ferrersRook_col_zero {b : ℕ → ℕ} (hb : Monotone b) (m : Fin (n + 1)) :
    basisChangeMatrix R (fun i ↦ (i.1 : R)) (fun i ↦ (i.1 : R) - (b i.1 : R)) m 0 =
      (rookNumber (ferrersBoard b m.1) m.1 : R) := by
  rw [rookNumber_ferrersBoard_self hb m.1]
  rcases Nat.eq_zero_or_pos m.1 with hm | hm_pos
  · have hm0 : m = 0 := Fin.ext hm
    subst hm0
    simp
  · rw [basisChangeMatrix_col_zero_of_pos _ _ hm_pos]
    have hprod_eq :
        ∏ i : Fin m.1,
            ((⟨0, lt_of_lt_of_le hm_pos (Nat.le_of_lt_succ m.2)⟩ : Fin n).1 -
              ((i.1 : R) - (b i.1 : R))) =
          ∏ i ∈ Finset.range m.1, ((b i : R) - (i : R)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i ↦ ((b i : R) - (i : R))) m.1]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    rw [hprod_eq]
    by_cases hlt : ∃ i < m.1, b i < i
    · obtain ⟨i₀, hi₀_m, hi₀_eq⟩ := exists_eq_of_monotone_lt hb hlt
      have hLHS : ∏ i ∈ Finset.range m.1, ((b i : R) - (i : R)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hi₀_m) (by simp [hi₀_eq])
      have hRHS : ((∏ i ∈ Finset.range m.1, (b i - i) : ℕ) : R) = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi₀_m) (by simp [hi₀_eq]), Nat.cast_zero]
      exact hLHS.trans hRHS.symm
    · push Not at hlt
      push_cast
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (hlt i (Finset.mem_range.mp hi))]

/-- **Introduction item 5** (`k ≤ m` form): for monotone `b : ℕ → ℕ`, taking `a_i = i` and
`e_i = i - b_i` (0-indexed) yields the Ferrers board rook number `rookNumber (ferrersBoard b m)
(m - k)`. -/
theorem basisChangeMatrix_ferrersRook_of_le {b : ℕ → ℕ} (hb : Monotone b) {m k : Fin (n + 1)}
    (hkm : k ≤ m) :
    basisChangeMatrix R (fun i ↦ (i.1 : R)) (fun i ↦ (i.1 : R) - (b i.1 : R)) m k =
      (rookNumber (ferrersBoard b m.1) (m.1 - k.1) : R) := by
  let f : ℕ → ℕ → R := fun i j ↦
    if j ≤ i then (rookNumber (ferrersBoard b i) (i - j) : R) else 0
  have hmain : ∀ m' k' : Fin (n + 1),
      basisChangeMatrix R (fun i ↦ (i.1 : R)) (fun i ↦ (i.1 : R) - (b i.1 : R)) m' k' =
        f m'.1 k'.1 := by
    refine basisChangeMatrix_eq_of_rec _ _ f
      (by simp [f]) (fun k ↦ by simp [f]) (fun i j hij ↦ by simp [f, not_le.mpr hij]) ?_ ?_
    · intro m'
      simp only [f, Nat.zero_le, ↓reduceIte, tsub_zero, Nat.cast_zero, zero_sub, neg_sub]
      rw [rookNumber_ferrersBoard_self hb (m'.1 + 1),
        rookNumber_ferrersBoard_self hb m'.1, Finset.prod_range_succ, mul_comm,
        Nat.cast_mul]
      by_cases hbm : m'.1 ≤ b m'.1
      · rw [Nat.cast_sub hbm]
      · have hzero : ∏ i ∈ Finset.range m'.1, (b i - i) = 0 := by
          rw [← rookNumber_ferrersBoard_self hb m'.1]
          exact rookNumber_ferrersBoard_eq_zero_of_lt hb (by omega)
        simp [hzero]
    · intro m' k'
      rcases lt_trichotomy m'.1 k'.1 with hlt | heq | hgt
      · refine ⟨((k'.1 + 1 : ℕ) : R) - ((m'.1 : R) - (b m'.1 : R)), fun hk ↦ by simp, ?_⟩
        simp [f, show ¬ k'.1 + 1 ≤ m'.1 + 1 by omega, show ¬ k'.1 ≤ m'.1 by omega,
          show ¬ k'.1 + 1 ≤ m'.1 by omega]
      · refine ⟨((k'.1 + 1 : ℕ) : R) - ((m'.1 : R) - (b m'.1 : R)), fun hk ↦ by simp, ?_⟩
        simp [f, heq, show ¬ k'.1 + 1 ≤ k'.1 by omega]
      · let r : ℕ := m'.1 - (k'.1 + 1)
        refine ⟨(b m'.1 : R) - (r : R), fun hk ↦ ?_, ?_⟩
        · have hr_cast : ((m'.1 - (k'.1 + 1) : ℕ) : R) = (m'.1 : R) - ((k'.1 : R) + 1) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          simp only [r, hr_cast]
          push_cast
          ring
        · have hm_sub : m'.1 - k'.1 = r + 1 := by omega
          have hm1_sub : (m'.1 + 1) - (k'.1 + 1) = r + 1 := by omega
          simp only [f, show k'.1 + 1 ≤ m'.1 + 1 by omega, show k'.1 ≤ m'.1 by omega,
            show k'.1 + 1 ≤ m'.1 by omega, ↓reduceIte, hm1_sub, hm_sub,
            rookNumber_ferrersBoard_succ_succ hb m'.1 r, Nat.cast_add, Nat.cast_mul]
          congr 1
          by_cases hbr : r ≤ b m'.1
          · rw [Nat.cast_sub hbr]
          · have hzero : rookNumber (ferrersBoard b m'.1) r = 0 :=
              rookNumber_ferrersBoard_eq_zero_of_lt hb (by omega)
            rw [show m'.1 - (k'.1 + 1) = r from rfl, hzero]
            simp
  rw [hmain m k]
  simp [f, Fin.le_def.mp hkm]

/-- **Introduction item 5** (total `Fin (n + 1)` form): for monotone `b : ℕ → ℕ`, the `(m, k)`
entry of `basisChangeMatrix R (fun i ↦ i) (fun i ↦ i - b i)` equals `rookNumber (ferrersBoard b m)
(m - k)` when `k ≤ m` and `0` above the diagonal (`m < k`). -/
theorem basisChangeMatrix_ferrersRook {b : ℕ → ℕ} (hb : Monotone b) (m k : Fin (n + 1)) :
    basisChangeMatrix R (fun i ↦ (i.1 : R)) (fun i ↦ (i.1 : R) - (b i.1 : R)) m k =
      if k ≤ m then
        (rookNumber (ferrersBoard b m.1) (m.1 - k.1) : R)
      else 0 := by
  split_ifs with hkm
  · exact basisChangeMatrix_ferrersRook_of_le hb hkm
  · exact basisChangeMatrix_eq_zero_of_lt _ _ (lt_of_not_ge hkm)

end IntroFerrers


/-! ### Remark 1: Central factorial numbers of the second kind -/

/-- Recurrence $T(m + 2, k + 2) = T(m, k) + \bigl(\tfrac{k + 2}{2}\bigr)^2 T(m, k + 2)$ for the
central factorial numbers of the second kind, proved directly from `centralFactorialSecond_def`. -/
theorem centralFactorialSecond_add_two (m k : ℕ) :
    centralFactorialSecond (m + 2) (k + 2) =
      centralFactorialSecond m k + (((k + 2 : ℚ) / 2) ^ 2) * centralFactorialSecond m (k + 2) := by
  let r : ℕ := k + 2
  have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsplit_term : ∀ j : ℕ,
      (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) - (r : ℚ) / 2) ^ (m + 2) =
        (((r : ℚ) / 2) ^ 2) *
          ((-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) - (r : ℚ) / 2) ^ m) +
        (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) * ((j : ℚ) - (r : ℚ))) *
          ((j : ℚ) - (r : ℚ) / 2) ^ m := by
    intro j
    have hsq : ((j : ℚ) - (r : ℚ) / 2) ^ 2 = ((r : ℚ) / 2) ^ 2 + (j : ℚ) * ((j : ℚ) - (r : ℚ)) := by
      ring
    rw [pow_add, hsq]
    ring
  have hcomb : ∀ j ≤ k,
      (j + 1) * (k + 1 - j) * r.choose (j + 1) = r * (k + 1) * k.choose j := by
    intro j hj
    have hfac1 : r.choose (j + 1) * (j + 1).factorial * (r - (j + 1)).factorial = r.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hfac2 : k.choose j * j.factorial * (k - j).factorial = k.factorial :=
      Nat.choose_mul_factorial_mul_factorial hj
    have hsub1 : r - (j + 1) = (k - j) + 1 := by simp only [r]; omega
    have hr_fac : r.factorial = r * (k + 1) * k.factorial := by
      simp only [r]
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      ring
    have hprod_pos : 0 < j.factorial * (k - j).factorial :=
      Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (k - j))
    apply Nat.eq_of_mul_eq_mul_right hprod_pos
    calc
      (j + 1) * (k + 1 - j) * r.choose (j + 1) * (j.factorial * (k - j).factorial)
          = r.choose (j + 1) * ((j + 1) * j.factorial) * ((k - j + 1) * (k - j).factorial) := by
        rw [show k + 1 - j = k - j + 1 by omega]
        ring
      _ = r.choose (j + 1) * (j + 1).factorial * (r - (j + 1)).factorial := by
        rw [← Nat.factorial_succ j, ← Nat.factorial_succ (k - j), hsub1]
      _ = r * (k + 1) * k.factorial := hfac1.trans hr_fac
      _ = r * (k + 1) * (k.choose j * j.factorial * (k - j).factorial) := by rw [hfac2]
      _ = r * (k + 1) * k.choose j * (j.factorial * (k - j).factorial) := by ring
  have hsum_mid :
      (r.factorial : ℚ)⁻¹ *
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) * ((j : ℚ) - (r : ℚ))) *
              ((j : ℚ) - (r : ℚ) / 2) ^ m =
        centralFactorialSecond m k := by
    rw [Finset.sum_range_succ, show ((r : ℚ) - (r : ℚ)) = 0 from sub_self _, mul_zero,
      mul_zero, zero_mul, add_zero, show r = k + 2 from rfl, Finset.sum_range_succ',
      Nat.cast_zero, zero_mul, mul_zero, zero_mul, add_zero]
    rw [centralFactorialSecond_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : ℚ) ^ (k + 2 - (j + 1)) = -((-1 : ℚ) ^ (k - j)) := by
      rw [show k + 2 - (j + 1) = (k - j) + 1 by omega, pow_succ]
      ring
    have hbase : ((j + 1 : ℕ) : ℚ) - ((k + 2 : ℕ) : ℚ) / 2 = (j : ℚ) - (k : ℚ) / 2 := by
      push_cast
      ring
    have hdiff : ((j + 1 : ℕ) : ℚ) - (r : ℚ) = -((k + 1 - j : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega : j ≤ k + 1)]
      simp only [r]
      push_cast
      ring
    have hcombQ : ((j + 1 : ℕ) : ℚ) * ((k + 1 - j : ℕ) : ℚ) * (r.choose (j + 1) : ℚ) =
        (r : ℚ) * ((k + 1 : ℕ) : ℚ) * (k.choose j : ℚ) := by
      exact_mod_cast hcomb j hjk
    have hr_facQ : (r.factorial : ℚ) = (r : ℚ) * ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      have hrN : r.factorial = r * (k + 1) * k.factorial := by
        simp only [r]
        rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
        ring
      exact_mod_cast hrN
    have hshift :
        (-1 : ℚ) ^ (r - (j + 1)) * (r.choose (j + 1) : ℚ) *
            (((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - (r : ℚ))) =
          (r : ℚ) * ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k - j) * (k.choose j : ℚ)) := by
      calc
        (-1 : ℚ) ^ (r - (j + 1)) * (r.choose (j + 1) : ℚ) *
            (((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - (r : ℚ)))
            = (-1 : ℚ) ^ (k + 2 - (j + 1)) * (r.choose (j + 1) : ℚ) *
                (((j + 1 : ℕ) : ℚ) * (-((k + 1 - j : ℕ) : ℚ))) := by
              rw [hdiff]
        _ = (-1 : ℚ) ^ (k - j) *
              (((j + 1 : ℕ) : ℚ) * ((k + 1 - j : ℕ) : ℚ) * (r.choose (j + 1) : ℚ)) := by
              rw [hsign]
              ring
        _ = (-1 : ℚ) ^ (k - j) * ((r : ℚ) * ((k + 1 : ℕ) : ℚ) * (k.choose j : ℚ)) := by
              rw [hcombQ]
        _ = (r : ℚ) * ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k - j) * (k.choose j : ℚ)) := by ring
    have hr_pos : (r : ℚ) ≠ 0 := by simp only [r]; positivity
    have hk1_pos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    calc
      _ = (r.factorial : ℚ)⁻¹ *
            ((-1 : ℚ) ^ (r - (j + 1)) * (r.choose (j + 1) : ℚ) *
                (((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - (r : ℚ))) *
              ((j : ℚ) - (k : ℚ) / 2) ^ m) := by
            rw [hbase]
      _ = ((r : ℚ) * ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ))⁻¹ *
              ((r : ℚ) * ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k - j) * (k.choose j : ℚ)) *
                ((j : ℚ) - (k : ℚ) / 2) ^ m) := by
            rw [hr_facQ, hshift]
      _ = (k.factorial : ℚ)⁻¹ *
            ((-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * ((j : ℚ) - (k : ℚ) / 2) ^ m) := by
            field_simp [hr_pos, hk1_pos, hk_ne]
  rw [show ((k + 2 : ℚ) / 2) = (r : ℚ) / 2 by simp only [r]; push_cast; ring]
  change centralFactorialSecond (m + 2) r =
    centralFactorialSecond m k + (((r : ℚ) / 2) ^ 2) * centralFactorialSecond m r
  rw [centralFactorialSecond_def (m + 2) r]
  simp_rw [hsplit_term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc,
    mul_comm (r.factorial : ℚ)⁻¹ _, mul_assoc (((r : ℚ) / 2) ^ 2) (r.factorial : ℚ)⁻¹,
    ← centralFactorialSecond_def m r, hsum_mid, add_comm]

/-- **Remark 1 (central factorial numbers over any commutative $\mathbb{Q}$-algebra)**:
taking `a_i = i ^ 2` and `e_i = 0` (0-indexed) produces `algebraMap ℚ R (T(2m, 2k))`. -/
theorem algebraMap_centralFactorialSecond_two_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (m k : Fin (n + 1)) :
    algebraMap ℚ R (centralFactorialSecond (2 * m.1) (2 * k.1)) =
      basisChangeMatrix R (fun i ↦ ((i.1 : R) ^ 2)) (fun _ ↦ 0) m k := by
  symm
  refine basisChangeMatrix_eq_of_rec _ _
    (fun i j ↦ algebraMap ℚ R (centralFactorialSecond (2 * i) (2 * j)))
    (by simp)
    (fun k ↦ by
      rw [mul_zero, centralFactorialSecond_eq_zero_of_lt (by omega : 0 < 2 * (k + 1)), map_zero])
    (fun i j hij ↦ by
      rw [centralFactorialSecond_eq_zero_of_lt (by omega : 2 * i < 2 * j), map_zero])
    (fun m ↦ by
      rw [show 2 * (m.1 + 1) = (2 * m.1 + 1) + 1 by omega, centralFactorialSecond_zero_right,
        ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero _)), map_zero]
      simp)
    (fun m k ↦ ⟨((k.1 + 1 : R) ^ 2), fun _ ↦ by simp, by
      rw [show 2 * (m.1 + 1) = 2 * m.1 + 2 by ring,
        show 2 * (k.1 + 1) = 2 * k.1 + 2 by ring, centralFactorialSecond_add_two, map_add,
        map_mul]
      congr 1
      have hhalf : algebraMap ℚ R ((((2 * k.1 : ℕ) + 2 : ℚ) / 2) ^ 2) = (k.1 + 1 : R) ^ 2 := by
        have hq : (((2 * k.1 : ℕ) + 2 : ℚ) / 2) = ((k.1 + 1 : ℕ) : ℚ) := by
          push_cast
          ring
        rw [hq, map_pow, map_natCast, Nat.cast_add, Nat.cast_one]
      have hcast : ((↑(2 * k.1) + 2 : ℚ) / 2) ^ 2 = (((2 * k.1 : ℕ) + 2 : ℚ) / 2) ^ 2 := by
        push_cast
        rfl
      rw [hcast, hhalf]⟩) m k

/-- **Remark 1 (central factorial numbers over $\mathbb{Q}$)**: taking `a_i = i ^ 2` and `e_i = 0`
(0-indexed) produces the even-indexed central factorial numbers of the second kind
$T(2m, 2k) = M_{\mathbf{e} \to \mathbf{a}}(m, k)$. -/
theorem centralFactorialSecond_two_mul {n : ℕ} (m k : Fin (n + 1)) :
    centralFactorialSecond (2 * m.1) (2 * k.1) =
      basisChangeMatrix ℚ (fun i ↦ ((i.1 : ℚ) ^ 2)) (fun _ ↦ 0) m k := by
  simpa using algebraMap_centralFactorialSecond_two_mul (R := ℚ) m k

/-! ### Concrete sanity checks and guard sharpness witnesses -/

/-- Concrete `4 × 4` (`n = 3`) sanity check for Introduction items 1--4 over `ℤ`. -/
theorem basisChangeMatrix_intro_examples :
    basisChangeMatrix ℤ (fun _ ↦ 0) (fun _ ↦ -1) (3 : Fin 4) (2 : Fin 4) = 3 ∧
      basisChangeMatrix ℤ (fun i ↦ (i.1 : ℤ)) (fun _ ↦ 0) (3 : Fin 4) (2 : Fin 4) = 3 ∧
      basisChangeMatrix ℤ (fun _ ↦ 0) (fun i ↦ -(i.1 : ℤ)) (3 : Fin 4) (2 : Fin 4) = 3 ∧
      basisChangeMatrix ℤ (fun i ↦ (i.1 : ℤ)) (fun i ↦ -(i.1 : ℤ)) (3 : Fin 4) (2 : Fin 4) = 6 := by
  rw [basisChangeMatrix_choose, basisChangeMatrix_stirlingSecond, basisChangeMatrix_stirlingFirst,
    basisChangeMatrix_lahNumber]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Concrete Ferrers board sanity checks: staircase column heights `b i = i + 1` and a monotone
board `b i = if i < 2 then 0 else 3` whose column-`0` product vanishes via the discrete IVT. -/
theorem basisChangeMatrix_ferrersRook_examples :
    let b₁ : ℕ → ℕ := fun i ↦ i + 1
    let b₂ : ℕ → ℕ := fun i ↦ if i < 2 then 0 else 3
    Monotone b₁ ∧ Monotone b₂ ∧
      basisChangeMatrix ℤ (fun i ↦ (i.1 : ℤ)) (fun i ↦ (i.1 : ℤ) - (b₁ i.1 : ℤ))
        (2 : Fin 3) (1 : Fin 3) = 3 ∧
      basisChangeMatrix ℤ (fun i ↦ (i.1 : ℤ)) (fun i ↦ (i.1 : ℤ) - (b₁ i.1 : ℤ))
        (2 : Fin 3) (0 : Fin 3) = 1 ∧
      basisChangeMatrix ℤ (fun i ↦ (i.1 : ℤ)) (fun i ↦ (i.1 : ℤ) - (b₂ i.1 : ℤ))
        (2 : Fin 3) (0 : Fin 3) = 0 := by
  let b₁ : ℕ → ℕ := fun i ↦ i + 1
  let b₂ : ℕ → ℕ := fun i ↦ if i < 2 then 0 else 3
  have hb₁ : Monotone b₁ := fun _ _ h ↦ Nat.add_le_add_right h 1
  have hb₂ : Monotone b₂ := fun i j h ↦ by
    dsimp [b₂]
    split_ifs <;> omega
  refine ⟨hb₁, hb₂, ?_, ?_, ?_⟩
  · rw [basisChangeMatrix_ferrersRook_of_le hb₁ (by decide)]
    decide
  · rw [basisChangeMatrix_ferrersRook_of_le hb₁ (by decide)]
    decide
  · rw [basisChangeMatrix_ferrersRook_col_zero hb₂ (2 : Fin 3),
      show ((2 : Fin 3) : ℕ) = 2 from rfl, rookNumber_ferrersBoard_self hb₂ 2]
    decide

/-- Guard sharpness for `basisChangeMatrix_ferrersRook`:
1. Dropping `k ≤ m` at `m = 0, k = 1` violates the unguarded formula because `0 - 1 = 0` in `ℕ`
   gives `rookNumber _ 0 = 1 ≠ 0`.
2. Dropping `Monotone b` at `b = ![2, 0]` (`b 0 = 2 > 0 = b 1`) gives
   `basisChangeMatrix = -2 ≠ 0 = rookNumber (ferrersBoard b 2) 2`. -/
theorem basisChangeMatrix_ferrersRook_guard_witness :
    let b₁ : ℕ → ℕ := fun _ ↦ 1
    let b₂ : ℕ → ℕ := fun i ↦ if i = 0 then 2 else 0
    basisChangeMatrix ℤ (fun i ↦ (i.1 : ℤ)) (fun i ↦ (i.1 : ℤ) - (b₁ i.1 : ℤ))
        (0 : Fin 3) (1 : Fin 3) ≠
      (rookNumber (ferrersBoard b₁ 0) (0 - 1) : ℤ) ∧
    basisChangeMatrix ℤ (fun i ↦ (i.1 : ℤ)) (fun i ↦ (i.1 : ℤ) - (b₂ i.1 : ℤ))
        (2 : Fin 3) (0 : Fin 3) ≠
      (rookNumber (ferrersBoard b₂ 2) (2 - 0) : ℤ) := by
  let b₁ : ℕ → ℕ := fun _ ↦ 1
  let b₂ : ℕ → ℕ := fun i ↦ if i = 0 then 2 else 0
  constructor
  · rw [basisChangeMatrix_zero_of_pos _ _ (by decide)]
    decide
  · have hcol := basisChangeMatrix_col_zero (fun i : Fin 2 ↦ (i.1 : ℤ))
      (fun i : Fin 2 ↦ (i.1 : ℤ) - (b₂ i.1 : ℤ)) (2 : Fin 3) (by decide)
    have hLHS :
        basisChangeMatrix ℤ (fun i : Fin 2 ↦ (i.1 : ℤ))
          (fun i : Fin 2 ↦ (i.1 : ℤ) - (b₂ i.1 : ℤ)) (2 : Fin 3) (0 : Fin 3) = -2 := by
      rw [hcol]
      simp [Fin.prod_univ_two, b₂]
    have hRHS : rookNumber (ferrersBoard b₂ 2) (2 - 0) = 0 := by
      decide
    rw [hLHS, hRHS]
    norm_num


/-- Concrete sanity checks for `centralFactorialSecond_add_two`, `centralFactorialSecond_two_mul`,
and `algebraMap_centralFactorialSecond_two_mul`. -/
theorem centralFactorialSecond_basisChange_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      centralFactorialSecond 6 4 = 5 ∧
      centralFactorialSecond 6 2 = 1 ∧
      centralFactorialSecond 6 4 =
        basisChangeMatrix ℚ (fun i : Fin 3 ↦ (i.1 : ℚ) ^ 2) (fun _ ↦ 0)
          (3 : Fin 4) (2 : Fin 4) ∧
      algebraMap ℚ ℝ (centralFactorialSecond 6 2) =
        basisChangeMatrix ℝ (fun i : Fin 3 ↦ (i.1 : ℝ) ^ 2) (fun _ ↦ 0)
          (3 : Fin 4) (1 : Fin 4) := by
  have h42 : centralFactorialSecond 4 2 = 1 := centralFactorialSecond_four_two
  have h44 : centralFactorialSecond 4 4 = 1 := centralFactorialSecond_self 4
  have h40 : centralFactorialSecond 4 0 = 0 := by simp
  have h64 : centralFactorialSecond 6 4 = 5 := by
    rw [centralFactorialSecond_add_two 4 2, h42, h44]
    norm_num
  have h62 : centralFactorialSecond 6 2 = 1 := by
    rw [centralFactorialSecond_add_two 4 0, h40, h42]
    norm_num
  refine ⟨inferInstance, inferInstance, h64, h62, ?_, ?_⟩
  · simpa using centralFactorialSecond_two_mul (3 : Fin 4) (2 : Fin 4)
  · simpa using algebraMap_centralFactorialSecond_two_mul (R := ℝ) (3 : Fin 4) (1 : Fin 4)

end Papers.arxiv_2208_12375
