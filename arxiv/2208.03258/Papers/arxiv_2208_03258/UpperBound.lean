module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren, "A
   convex set with a rich difference", arXiv:2208.03258, https://arxiv.org/abs/2208.03258.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexFinset
public import PaperLib.Combinatorics.DifferenceSet.Defs

/-!
# Representation Upper Bound for Additively Convex Finite Sets

This module formalizes Section "A matching upper bound for the representation function" of
Oliver Roche-Newton and Audie Warren, *"A convex set with a rich difference"* (`arXiv:2208.03258`),
under standard Lean axioms.

For an additively convex finite set `A` with sorted elements `a_0 < a_1 < ⋯ < a_{n-1}` in a
linearly ordered additive abelian group `G`, any nonzero difference `d ≠ 0` has at most
`⌊#A / 2⌋` representations `a - b = d` with `(a, b) ∈ A ×ˢ A`.

## Main declarations

* `Papers.arxiv_2208_03258.gap_strictMono_left`: for a fixed step `k ≥ 1`, the difference
  `j ↦ a_{j+k} - a_j` is strictly increasing in `j`.
* `Papers.arxiv_2208_03258.gap_strictMono_right`: for a fixed base index `j`, the difference
  `k ↦ a_{j+k} - a_j` is strictly increasing in `k`.
* `Papers.arxiv_2208_03258.claim_gap_index_step`: if two equal nonzero differences
  `a_{j₀ + k₀} - a_{j₀} = a_{j₁ + k₁} - a_{j₁}` have `1 ≤ k₁ < k₀`, then `j₀ + 2 ≤ j₁`.
* `Papers.arxiv_2208_03258.addDiffCount_le_card_div_two_of_ne_zero`: for any additively convex
  finite subset `A` of a linearly ordered additive abelian group and any `d ≠ 0`,
  `Finset.addDiffCount A A d ≤ A.card / 2`.
* `Papers.arxiv_2208_03258.addDiffCount_real_le_card_div_two_of_ne_zero`: specialization to
  finite additively convex subsets `A ⊆ ℝ` and `d ≠ 0`.
* `Papers.arxiv_2208_03258.addDiffCount_real_eq_card_at_zero`: at `d = 0`,
  `Finset.addDiffCount A A 0 = A.card`, showing sharpness of the hypothesis `d ≠ 0` when
  `1 ≤ A.card`.

## Source correspondence

Corresponds to Section "A matching upper bound for the representation function" of
`main.tex` (`arXiv:2208.03258`):

* Equation `\eqref{inc1}`: `Papers.arxiv_2208_03258.gap_strictMono_left`
* Equation `\eqref{inc2}`: `Papers.arxiv_2208_03258.gap_strictMono_right`
* Claim 1 (`\begin{claim}`): `Papers.arxiv_2208_03258.claim_gap_index_step`
* Theorem 2 (`\begin{theorem}`):
  `Papers.arxiv_2208_03258.addDiffCount_le_card_div_two_of_ne_zero`,
  `Papers.arxiv_2208_03258.addDiffCount_real_le_card_div_two_of_ne_zero`,
  `Papers.arxiv_2208_03258.addDiffCount_real_eq_card_at_zero`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03258

section GapMonotonicity

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- For an additively convex finite set `A` with sorted enumeration `a_r` and a fixed step
`k ≥ 1`, the difference `j ↦ a_{j + k} - a_j` is strictly increasing in `j`. -/
theorem gap_strictMono_left {A : Finset G} (hA : A.IsAddConvex)
    {j₀ j₁ k : ℕ} (hk : 1 ≤ k) (h0 : j₀ + k < A.card) (h1 : j₁ + k < A.card) (hj : j₀ < j₁) :
    A.orderEmbOfFin rfl ⟨j₀ + k, h0⟩ - A.orderEmbOfFin rfl ⟨j₀, by omega⟩ <
      A.orderEmbOfFin rfl ⟨j₁ + k, h1⟩ - A.orderEmbOfFin rfl ⟨j₁, by omega⟩ := by
  let e : ℕ → G := fun r ↦ if hr : r < A.card then A.orderEmbOfFin rfl ⟨r, hr⟩ else 0
  have he : ∀ r (hr : r < A.card), e r = A.orderEmbOfFin rfl ⟨r, hr⟩ := fun r hr ↦ by
    simp [e, hr]
  rw [← he (j₀ + k) h0, ← he j₀ (by omega), ← he (j₁ + k) h1, ← he j₁ (by omega)]
  rw [← Finset.sum_Ico_sub e (by omega : j₀ ≤ j₀ + k),
    ← Finset.sum_Ico_sub e (by omega : j₁ ≤ j₁ + k)]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hk⟩ fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [he (j₀ + r + 1) (by omega), he (j₀ + r) (by omega),
    he (j₁ + r + 1) (by omega), he (j₁ + r) (by omega)]
  exact hA.gap_lt_gap (i := ⟨j₀ + r, by omega⟩) (j := ⟨j₁ + r, by omega⟩)
    (by dsimp; omega) (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega))

/-- Non-strict monotonicity of `j ↦ a_{j + k} - a_j` for fixed `k ≥ 1`. -/
private lemma gap_le_of_le_left {A : Finset G} (hA : A.IsAddConvex)
    {j₀ j₁ k : ℕ} (hk : 1 ≤ k) (h0 : j₀ + k < A.card) (h1 : j₁ + k < A.card) (hj : j₀ ≤ j₁) :
    A.orderEmbOfFin rfl ⟨j₀ + k, h0⟩ - A.orderEmbOfFin rfl ⟨j₀, by omega⟩ ≤
      A.orderEmbOfFin rfl ⟨j₁ + k, h1⟩ - A.orderEmbOfFin rfl ⟨j₁, by omega⟩ := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact le_rfl
  · exact (gap_strictMono_left hA hk h0 h1 hlt).le

/-- For a finite set `A` with sorted enumeration `a_r` and a fixed base index `j`, the difference
`k ↦ a_{j + k} - a_j` is strictly increasing in `k`. -/
theorem gap_strictMono_right {A : Finset G}
    {j k₀ k₁ : ℕ} (h0 : j + k₀ < A.card) (h1 : j + k₁ < A.card) (hk : k₀ < k₁) :
    A.orderEmbOfFin rfl ⟨j + k₀, h0⟩ - A.orderEmbOfFin rfl ⟨j, by omega⟩ <
      A.orderEmbOfFin rfl ⟨j + k₁, h1⟩ - A.orderEmbOfFin rfl ⟨j, by omega⟩ := by
  have hlt : A.orderEmbOfFin rfl ⟨j + k₀, h0⟩ < A.orderEmbOfFin rfl ⟨j + k₁, h1⟩ :=
    (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  exact sub_lt_sub_right hlt _

/-- In an additively convex finite set `A` with sorted enumeration `a_r`, if two equal
differences `a_{j₀ + k₀} - a_{j₀} = a_{j₁ + k₁} - a_{j₁}` satisfy `1 ≤ k₁ < k₀`, then
`j₀ + 2 ≤ j₁`. -/
theorem claim_gap_index_step {A : Finset G} (hA : A.IsAddConvex)
    {j₀ k₀ j₁ k₁ : ℕ} (hk₁ : 1 ≤ k₁) (h0 : j₀ + k₀ < A.card) (h1 : j₁ + k₁ < A.card)
    (hdiff : A.orderEmbOfFin rfl ⟨j₀ + k₀, h0⟩ - A.orderEmbOfFin rfl ⟨j₀, by omega⟩ =
      A.orderEmbOfFin rfl ⟨j₁ + k₁, h1⟩ - A.orderEmbOfFin rfl ⟨j₁, by omega⟩)
    (hk : k₁ < k₀) :
    j₀ + 2 ≤ j₁ := by
  by_contra hj
  push Not at hj
  let e := A.orderEmbOfFin rfl
  have hle_jk : e ⟨j₁ + k₁, h1⟩ ≤ e ⟨j₀ + k₀, h0⟩ :=
    e.monotone (Fin.mk_le_mk.mpr (by omega))
  have hsum : e ⟨j₀ + k₀, h0⟩ + e ⟨j₁, by omega⟩ =
      e ⟨j₁ + k₁, h1⟩ + e ⟨j₀, by omega⟩ :=
    sub_eq_sub_iff_add_eq_add.mp hdiff
  have hle_val : e ⟨j₁, by omega⟩ ≤ e ⟨j₀, by omega⟩ :=
    le_of_add_le_add_left (a := e ⟨j₁ + k₁, h1⟩) (hsum ▸ add_le_add_left hle_jk _)
  have hj_le : j₁ ≤ j₀ := e.le_iff_le.mp hle_val
  have h01 : j₀ + k₁ < A.card := by omega
  have hstep1 : e ⟨j₁ + k₁, h1⟩ - e ⟨j₁, by omega⟩ ≤ e ⟨j₀ + k₁, h01⟩ - e ⟨j₀, by omega⟩ :=
    gap_le_of_le_left hA hk₁ h1 h01 hj_le
  have hstep2 : e ⟨j₀ + k₁, h01⟩ - e ⟨j₀, by omega⟩ < e ⟨j₀ + k₀, h0⟩ - e ⟨j₀, by omega⟩ :=
    gap_strictMono_right h01 h0 hk
  exact lt_irrefl _ (hdiff ▸ hstep1.trans_lt hstep2)

end GapMonotonicity

section UpperBound

/-- Upper bound `Finset.addDiffCount A A d ≤ A.card / 2` for positive `d > 0`. -/
private lemma addDiffCount_le_card_div_two_of_pos
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq G]
    {A : Finset G} (hA : A.IsAddConvex) {d : G} (hd : 0 < d) :
    Finset.addDiffCount A A d ≤ A.card / 2 := by
  rw [Finset.addDiffCount_eq_card_filter_sub]
  set S : Finset (G × G) := (A ×ˢ A).filter fun p ↦ p.1 - p.2 = d
  classical
  let e := A.orderEmbOfFin rfl
  have hex : ∀ x ∈ A, ∃ r : Fin A.card, e r = x := fun x hx ↦ by
    have hx' : x ∈ Finset.univ.map e.toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact hx
    rcases Finset.mem_map.mp hx' with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  let pos : G → ℕ := fun x ↦ if hx : x ∈ A then (Classical.choose (hex x hx)).1 else 0
  have hpos_lt : ∀ {x : G} (hx : x ∈ A), pos x < A.card := fun {x} hx ↦ by
    simp only [pos, hx, ↓reduceDIte]
    exact (Classical.choose (hex x hx)).2
  have hpos_eq : ∀ {x : G} (hx : x ∈ A), e ⟨pos x, hpos_lt hx⟩ = x := fun {x} hx ↦ by
    simp only [pos, hx, ↓reduceDIte]
    exact Classical.choose_spec (hex x hx)
  have hlt_of_sub : ∀ {x y : G}, x ∈ A → y ∈ A → x - y = d → pos y < pos x := by
    intro x y hx hy hxy
    have hlt_e : e ⟨pos y, hpos_lt hy⟩ < e ⟨pos x, hpos_lt hx⟩ := by
      rw [hpos_eq hy, hpos_eq hx]
      exact sub_pos.mp (hxy.symm ▸ hd)
    exact e.lt_iff_lt.mp hlt_e
  have hgap_of_sub : ∀ {x y : G} (hx : x ∈ A) (hy : y ∈ A) (hxy : x - y = d)
      (hlt : pos y < pos x),
      e ⟨pos y + (pos x - pos y), by have := hpos_lt hx; omega⟩ - e ⟨pos y, hpos_lt hy⟩ = d := by
    intro x y hx hy hxy hlt
    have hfin : (⟨pos y + (pos x - pos y), by have := hpos_lt hx; omega⟩ : Fin A.card) =
        ⟨pos x, hpos_lt hx⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, hpos_eq hx, hpos_eq hy, hxy]
  let K : Finset ℕ := (Finset.range A.card).filter fun k ↦
    1 ≤ k ∧ ∃ (j : ℕ) (hjk : j + k < A.card),
      e ⟨j + k, hjk⟩ - e ⟨j, by omega⟩ = d
  let f : G × G → ℕ := fun p ↦ pos p.1 - pos p.2
  have hmaps : Set.MapsTo f (S : Set (G × G)) (K : Set ℕ) := by
    rintro ⟨x, y⟩ hp
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, hxy⟩
    have hlt_pos := hlt_of_sub hx hy hxy
    have hpx := hpos_lt hx
    simp only [K, f, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, pos y, by omega, hgap_of_sub hx hy hxy hlt_pos⟩
  have hinj : Set.InjOn f (S : Set (G × G)) := by
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hfeq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hx₁, hy₁⟩, hxy₁⟩
    rcases hp₂ with ⟨⟨hx₂, hy₂⟩, hxy₂⟩
    have hlt₁ := hlt_of_sub hx₁ hy₁ hxy₁
    have hlt₂ := hlt_of_sub hx₂ hy₂ hxy₂
    let k := pos x₁ - pos y₁
    have hk_eq : pos x₂ - pos y₂ = k := by simpa [f, k] using hfeq.symm
    have hpx₁ := hpos_lt hx₁
    have hpy₁ := hpos_lt hy₁
    have hpx₂ := hpos_lt hx₂
    have hpy₂ := hpos_lt hy₂
    have h1 : pos y₁ + k < A.card := by omega
    have h2 : pos y₂ + k < A.card := by omega
    have hdiff₁ : e ⟨pos y₁ + k, h1⟩ - e ⟨pos y₁, hpy₁⟩ = d :=
      hgap_of_sub hx₁ hy₁ hxy₁ hlt₁
    have hdiff₂ : e ⟨pos y₂ + k, h2⟩ - e ⟨pos y₂, hpy₂⟩ = d := by
      have hfin : (⟨pos y₂ + k, h2⟩ : Fin A.card) =
          ⟨pos y₂ + (pos x₂ - pos y₂), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact hgap_of_sub hx₂ hy₂ hxy₂ hlt₂
    have hy_eq : pos y₁ = pos y₂ := by
      rcases lt_trichotomy (pos y₁) (pos y₂) with hlt | heq | hgt
      · have := gap_strictMono_left hA (by omega : 1 ≤ k) h1 h2 hlt
        exact absurd (hdiff₁.trans hdiff₂.symm) this.ne
      · exact heq
      · have := gap_strictMono_left hA (by omega : 1 ≤ k) h2 h1 hgt
        exact absurd (hdiff₂.trans hdiff₁.symm) this.ne
    have hx_eq : pos x₁ = pos x₂ := by omega
    have hx_val : x₁ = x₂ := by
      rw [← hpos_eq hx₁, ← hpos_eq hx₂]
      exact congrArg e (Fin.ext hx_eq)
    have hy_val : y₁ = y₂ := by
      rw [← hpos_eq hy₁, ← hpos_eq hy₂]
      exact congrArg e (Fin.ext hy_eq)
    exact Prod.ext hx_val hy_val
  have hSK : S.card ≤ K.card := Finset.card_le_card_of_injOn f hmaps hinj
  change S.card ≤ A.card / 2
  rcases Nat.eq_zero_or_pos K.card with hK0 | hKpos
  · have hS0 : S.card = 0 := by omega
    rw [hS0]
    exact Nat.zero_le _
  · let kSeq : Fin K.card → ℕ := fun i ↦ K.orderEmbOfFin rfl ⟨K.card - 1 - i.1, by omega⟩
    have hkSeq_mem : ∀ i : Fin K.card, kSeq i ∈ K := fun i ↦
      Finset.orderEmbOfFin_mem K rfl _
    have hkSeq_dec : ∀ (i : ℕ) (hi : i + 1 < K.card),
        kSeq ⟨i + 1, hi⟩ < kSeq ⟨i, by omega⟩ := fun i hi ↦
      (K.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by dsimp; omega))
    have hex_j : ∀ i : Fin K.card, ∃ (j : ℕ) (hjk : j + kSeq i < A.card),
        e ⟨j + kSeq i, hjk⟩ - e ⟨j, by omega⟩ = d := fun i ↦
      (Finset.mem_filter.mp (hkSeq_mem i)).2.2
    choose j hj_lt hj_eq using hex_j
    have hj_step : ∀ (i : ℕ) (hi : i + 1 < K.card),
        j ⟨i, by omega⟩ + 2 ≤ j ⟨i + 1, hi⟩ := by
      intro i hi
      have hk1 : 1 ≤ kSeq ⟨i + 1, hi⟩ := (Finset.mem_filter.mp (hkSeq_mem ⟨i + 1, hi⟩)).2.1
      exact claim_gap_index_step hA hk1 (hj_lt ⟨i, by omega⟩) (hj_lt ⟨i + 1, hi⟩)
        ((hj_eq ⟨i, by omega⟩).trans (hj_eq ⟨i + 1, hi⟩).symm) (hkSeq_dec i hi)
    have hj_lower : ∀ (i : ℕ) (hi : i < K.card), 2 * i ≤ j ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hstep := hj_step i hi
        omega
    let m := K.card - 1
    have hm : m < K.card := by omega
    have hm_low := hj_lower m hm
    have hm_lt := hj_lt ⟨m, hm⟩
    have hm_k : 1 ≤ kSeq ⟨m, hm⟩ := (Finset.mem_filter.mp (hkSeq_mem ⟨m, hm⟩)).2.1
    have h2K : K.card * 2 ≤ A.card := by omega
    exact hSK.trans ((Nat.le_div_iff_mul_le (by norm_num)).mpr h2K)

/-- Representation upper bound for additively convex finite sets: for any additively convex
finite subset `A` of a linearly ordered additive abelian group and any nonzero `d`, the number
of pairs `(a, b) ∈ A ×ˢ A` with `a - b = d` is at most `#A / 2`. -/
theorem addDiffCount_le_card_div_two_of_ne_zero
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq G]
    {A : Finset G} (hA : A.IsAddConvex) {d : G} (hd : d ≠ 0) :
    Finset.addDiffCount A A d ≤ A.card / 2 := by
  rcases lt_trichotomy d 0 with hd_neg | rfl | hd_pos
  · rw [← Finset.addDiffCount_neg A d]
    exact addDiffCount_le_card_div_two_of_pos hA (neg_pos.mpr hd_neg)
  · exact absurd rfl hd
  · exact addDiffCount_le_card_div_two_of_pos hA hd_pos

/-- Representation upper bound for additively convex finite subsets `A ⊆ ℝ`: for any `d ≠ 0`,
`Finset.addDiffCount A A d ≤ A.card / 2`. -/
theorem addDiffCount_real_le_card_div_two_of_ne_zero
    {A : Finset ℝ} (hA : A.IsAddConvex) {d : ℝ} (hd : d ≠ 0) :
    Finset.addDiffCount A A d ≤ A.card / 2 :=
  addDiffCount_le_card_div_two_of_ne_zero hA hd

/-- At `d = 0`, every diagonal pair `(a, a)` with `a ∈ A` contributes to `Finset.addDiffCount`,
giving `Finset.addDiffCount A A 0 = A.card` (which exceeds `A.card / 2` whenever `1 ≤ A.card`). -/
theorem addDiffCount_real_eq_card_at_zero (A : Finset ℝ) :
    Finset.addDiffCount A A 0 = A.card :=
  Finset.addDiffCount_self_zero A

end UpperBound

end Papers.arxiv_2208_03258
