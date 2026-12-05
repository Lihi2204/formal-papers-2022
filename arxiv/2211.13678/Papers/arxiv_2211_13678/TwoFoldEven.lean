module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2211_13678.CriticalNumbers
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-Fold Sumsets in Groups of Even Order (Theorems 3.2 and 3.3)

This module formalizes the even-order results of Section 3 of Béla Bajnok and Péter Pál Pach,
*On sumsets of nonbases of maximum size* (`arXiv:2211.13678`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_13678.projSet`, `Papers.arxiv_2211_13678.card_projSet`,
  `Papers.arxiv_2211_13678.claim_two_projection_inter_card`: $2$-elementary projections and the
  reflected binary Gray-code intersection claim.
- `Papers.arxiv_2211_13678.thm_two_unequal_components`: Theorem 3.2.
- `Papers.arxiv_2211_13678.exists_zmod2_prod_zmod4_equal_components`: sharpness in
  $\mathbb{Z}_2 \times \mathbb{Z}_4$.
- `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes_two_of_four_dvd_exponent`,
  `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes_two_of_two_dvd_not_four_dvd_exponent`,
  `Papers.arxiv_2211_13678.thm_h_eq_two_even`: Theorem 3.3.

## Source correspondence

- Section 3 (`arXiv:2211.13678`, lines 292–340): Theorem 3.2,
  $\mathbb{Z}_2 \times \mathbb{Z}_4$ example, and Theorem 3.3.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. Reflected Binary Gray Code and 2-Elementary Projections -/

section GrayCodeAndProjections

private def graySeq : ∀ k : ℕ, Fin (2 ^ k) → (Fin k → ZMod 2)
  | 0, _ => Fin.elim0
  | k + 1, j =>
    if h : j.1 < 2 ^ k then Fin.cons 0 (graySeq k ⟨j.1, h⟩)
    else Fin.cons 1 (graySeq k ⟨2 ^ (k + 1) - 1 - j.1, by
      have := j.2; have := pow_succ 2 k; omega⟩)

private lemma zmod_two_dichotomy_of_ne {u w : ZMod 2} (hne : u ≠ w) (z : ZMod 2) :
    z = u ∨ z = w := by revert hne; revert u w z; decide

private lemma zmod_two_one_add_of_add_add_one_eq_zero {a b : ZMod 2} (h : a + b + 1 = 0) :
    1 + a = b := by revert h; revert a b; decide

private lemma graySeq_surjective : ∀ k : ℕ, Function.Surjective (graySeq k)
  | 0 => fun v ↦ ⟨⟨0, Nat.two_pow_pos 0⟩, funext fun p ↦ p.elim0⟩
  | k + 1 => fun v ↦ by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    obtain ⟨j₀, hj₀⟩ := graySeq_surjective k (Fin.tail v)
    rcases zmod_two_dichotomy_of_ne (by decide : (0 : ZMod 2) ≠ 1) (v 0) with hv0 | hv1
    · exact ⟨⟨j₀.1, by have := j₀.2; omega⟩, by
        simp only [graySeq, j₀.2, ↓reduceDIte, hj₀, ← hv0, Fin.cons_self_tail]⟩
    · let j : Fin (2 ^ (k + 1)) := ⟨2 ^ (k + 1) - 1 - j₀.1, by have := j₀.2; omega⟩
      have hj_not : ¬ j.1 < 2 ^ k := by dsimp [j]; have := j₀.2; omega
      have hj_idx : (⟨2 ^ (k + 1) - 1 - j.1, by have := j.2; omega⟩ : Fin (2 ^ k)) = j₀ := by
        ext; dsimp [j]; have := j₀.2; omega
      exact ⟨j, by simp only [graySeq, hj_not, ↓reduceDIte, hj_idx, hj₀, ← hv1, Fin.cons_self_tail]⟩

private lemma graySeq_bijective (k : ℕ) : Function.Bijective (graySeq k) :=
  (Fintype.bijective_iff_surjective_and_card (graySeq k)).mpr ⟨graySeq_surjective k, by simp⟩

private lemma graySeq_adj_diff :
    ∀ (k m : ℕ) (hm1 : m + 1 < 2 ^ k),
      ∃ p₀ : Fin k, graySeq k ⟨m, by omega⟩ p₀ ≠ graySeq k ⟨m + 1, hm1⟩ p₀ ∧
        ∀ p : Fin k, p ≠ p₀ → graySeq k ⟨m, by omega⟩ p = graySeq k ⟨m + 1, hm1⟩ p
  | 0, _, hm1 => absurd hm1 (by omega)
  | k + 1, m, hm1 => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rcases lt_trichotomy (m + 1) (2 ^ k) with hlt | heq_mid | hgt
    · have hm_lt : m < 2 ^ k := by omega
      obtain ⟨p₀, hne, heq⟩ := graySeq_adj_diff k m hlt
      refine ⟨p₀.succ, by simp [graySeq, hm_lt, hlt, hne], fun p hp ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
      · simp [graySeq, hm_lt, hlt]
      · simp [graySeq, hm_lt, hlt, heq q (fun h ↦ hp (congrArg Fin.succ h))]
    · have hm_lt : m < 2 ^ k := by omega
      have hm1_not : ¬ m + 1 < 2 ^ k := by omega
      refine ⟨0, by simp [graySeq, hm_lt, hm1_not], fun p hp ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
      · exact absurd rfl hp
      · simp only [graySeq, hm_lt, hm1_not, ↓reduceDIte, Fin.cons_succ]
        exact congrFun (congrArg (graySeq k) (by ext; dsimp; omega)) q
    · have hm_not : ¬ m < 2 ^ k := by omega
      have hm1_not : ¬ m + 1 < 2 ^ k := by omega
      let m' := 2 ^ (k + 1) - 1 - (m + 1)
      obtain ⟨p₀, hne, heq⟩ := graySeq_adj_diff k m' (by dsimp [m']; omega)
      have hidx0 : (⟨2 ^ (k + 1) - 1 - m, by omega⟩ : Fin (2 ^ k)) =
          ⟨m' + 1, by dsimp [m']; omega⟩ := by ext; dsimp [m']; omega
      refine ⟨p₀.succ, by simp [graySeq, hm_not, hm1_not, hidx0, m', hne.symm], fun p hp ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
      · simp [graySeq, hm_not, hm1_not]
      · simp [graySeq, hm_not, hm1_not, hidx0, m',
          (heq q (fun h ↦ hp (congrArg Fin.succ h))).symm]

private lemma graySeq_sum_eq_natCast :
    ∀ (k : ℕ) (j : Fin (2 ^ k)), ∑ p : Fin k, graySeq k j p = (j.1 : ZMod 2)
  | 0, j => by rw [show j.1 = 0 by have := j.2; omega]; simp
  | k + 1, j => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases hlt : j.1 < 2 ^ k
    · simp only [graySeq, hlt, ↓reduceDIte, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        zero_add]
      exact graySeq_sum_eq_natCast k ⟨j.1, hlt⟩
    · simp only [graySeq, hlt, ↓reduceDIte, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [graySeq_sum_eq_natCast k ⟨2 ^ (k + 1) - 1 - j.1, by have := j.2; omega⟩]
      set m := 2 ^ (k + 1) - 1 - j.1
      have hcast : ((m + j.1 + 1 : ℕ) : ZMod 2) = ((2 * 2 ^ k : ℕ) : ZMod 2) :=
        congrArg Nat.cast (show m + j.1 + 1 = 2 * 2 ^ k by dsimp [m]; have := j.2; omega)
      rw [Nat.cast_mul, (by decide : ((2 : ℕ) : ZMod 2) = 0), zero_mul] at hcast
      exact zmod_two_one_add_of_add_add_one_eq_zero (by simpa [Nat.cast_add] using hcast)

/-- The coordinate projection subset of `G` along `Ψ : G →+ (Fin r → ZMod 2)` determined by
fixing the coordinates in `I` to agree with `c`. -/
def projSet {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ} (Ψ : G →+ (Fin r → ZMod 2))
    (I : Finset (Fin r)) (c : Fin r → ZMod 2) : Finset G :=
  Finset.univ.filter (fun g ↦ ∀ j ∈ I, Ψ g j = c j)

/-- Definitional unfolding of `projSet`. -/
theorem projSet_def {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    (Ψ : G →+ (Fin r → ZMod 2)) (I : Finset (Fin r)) (c : Fin r → ZMod 2) :
    projSet Ψ I c = Finset.univ.filter (fun g ↦ ∀ j ∈ I, Ψ g j = c j) := by rw [projSet]

@[simp]
theorem mem_projSet_iff {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    {Ψ : G →+ (Fin r → ZMod 2)} {I : Finset (Fin r)} {c : Fin r → ZMod 2} {g : G} :
    g ∈ projSet Ψ I c ↔ ∀ j ∈ I, Ψ g j = c j := by simp [projSet]

private lemma card_filter_pi_zmod_two {r : ℕ} (I : Finset (Fin r)) (c : Fin r → ZMod 2) :
    #(Finset.univ.filter (fun v : Fin r → ZMod 2 ↦ ∀ j ∈ I, v j = c j)) = 2 ^ (r - #I) := by
  let eSub : {v : Fin r → ZMod 2 // ∀ j ∈ I, v j = c j} ≃ (↑(Iᶜ) → ZMod 2) :=
    { toFun := fun v j ↦ v.1 j.1
      invFun := fun w ↦ ⟨fun j ↦ if hj : j ∈ I then c j else w ⟨j, Finset.mem_compl.mpr hj⟩,
        fun j hj ↦ by simp [hj]⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j ∈ I <;> [simp [hj, hv j hj]; simp [hj]]
      right_inv := fun w ↦ funext fun ⟨j, hj⟩ ↦ by simp [Finset.mem_compl.mp hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr eSub, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- Every `k`-projection along a surjective homomorphism `Ψ : G →+ (Fin r → ZMod 2)` has
cardinality `Fintype.card G / 2 ^ #I`, with `2 ^ #I ∣ Fintype.card G`. -/
theorem card_projSet {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    (Ψ : G →+ (Fin r → ZMod 2)) (hΨ : Function.Surjective Ψ)
    (I : Finset (Fin r)) (c : Fin r → ZMod 2) :
    2 ^ #I * #(projSet Ψ I c) = Fintype.card G ∧
      #(projSet Ψ I c) = Fintype.card G / 2 ^ #I := by
  classical
  let B : Finset (Fin r → ZMod 2) := Finset.univ.filter (fun v ↦ ∀ j ∈ I, v j = c j)
  have hpre := (lemma_surjective_preimage Ψ hΨ (le_refl 1) B).2.1
  have hpre_u := (lemma_surjective_preimage Ψ hΨ (le_refl 1)
    (Finset.univ : Finset (Fin r → ZMod 2))).2.1
  have hcard_Q : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by simp
  have hI_le : #I ≤ r := by simpa using Finset.card_le_univ I
  have hcard_G : Fintype.card G = (Fintype.card G / 2 ^ r) * 2 ^ r := by
    simpa [hcard_Q] using hpre_u
  have hmul : 2 ^ #I * #(projSet Ψ I c) = Fintype.card G := by
    rw [show projSet Ψ I c = Finset.univ.filter (fun g ↦ Ψ g ∈ B) by ext g; simp [B],
      hpre, hcard_Q, card_filter_pi_zmod_two]
    calc 2 ^ #I * ((Fintype.card G / 2 ^ r) * 2 ^ (r - #I))
        = (Fintype.card G / 2 ^ r) * (2 ^ #I * 2 ^ (r - #I)) := by ring
      _ = (Fintype.card G / 2 ^ r) * 2 ^ r := by rw [← pow_add, Nat.add_sub_of_le hI_le]
      _ = Fintype.card G := hcard_G.symm
  exact ⟨hmul, by rw [← hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos #I)]⟩

private lemma nat_seq_const_of_adj_and_even_sum {k n : ℕ} (a : Fin (2 ^ (k + 1)) → ℕ)
    (hadj : ∀ (m : ℕ) (hm1 : m + 1 < 2 ^ (k + 1)),
      2 ^ (k + 1) * (a ⟨m, by omega⟩ + a ⟨m + 1, hm1⟩) = n)
    (heven_sum : 4 * (∑ t : Fin (2 ^ k), a ⟨2 * t.1, by
      have := t.2; have := pow_succ 2 k; omega⟩) = n) :
    ∀ j : Fin (2 ^ (k + 1)), 2 ^ (k + 2) * a j = n := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  let z0 : Fin (2 ^ (k + 1)) := ⟨0, hpos⟩
  have heven_eq : ∀ (t : ℕ) (ht : t < 2 ^ k), a ⟨2 * t, by omega⟩ = a z0 := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      have hsum_eq := Nat.eq_of_mul_eq_mul_left hpos
        ((hadj (2 * s) (by omega)).trans (hadj (2 * s + 1) (by omega)).symm)
      have hidx : (⟨2 * (s + 1), by omega⟩ : Fin (2 ^ (k + 1))) = ⟨2 * s + 1 + 1, by omega⟩ := by
        ext; dsimp; omega
      exact (by rw [hidx]; omega : a ⟨2 * (s + 1), by omega⟩ = a ⟨2 * s, by omega⟩).trans
        (ih (by omega))
  have hsum_eval : (∑ t : Fin (2 ^ k), a ⟨2 * t.1, by have := t.2; omega⟩) = 2 ^ k * a z0 := by
    simp [fun t : Fin (2 ^ k) ↦ heven_eq t.1 t.2]
  have hz0_mul : 2 ^ (k + 2) * a z0 = n := by
    rw [hsum_eval] at heven_sum; linarith [show 2 ^ (k + 2) * a z0 = 4 * (2 ^ k * a z0) by ring]
  have hall_eq : ∀ (m : ℕ) (hm : m < 2 ^ (k + 1)), a ⟨m, hm⟩ = a z0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm1
      have h2z0 : 2 ^ (k + 1) * (2 * a z0) = n := by
        linarith [show 2 ^ (k + 1) * (2 * a z0) = 2 ^ (k + 2) * a z0 by ring]
      have hpair := Nat.eq_of_mul_eq_mul_left hpos ((hadj m hm1).trans h2z0.symm)
      have hm_eq := ih (by omega)
      omega
  exact fun j ↦ by rw [hall_eq j.1 j.2, hz0_mul]

private lemma card_univ_filter_mem_addSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    #(Finset.univ.filter (· ∈ H)) = Nat.card H := by
  rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype (· ∈ H)).symm

/-- If `Ψ : G →+ (Fin r → ZMod 2)` is surjective on an even-order group `G`, `A ⊆ G` has size
`Fintype.card G / 2`, and every subgroup `H ≤ G` of order `Fintype.card G / 2` splits `A` into two
equal halves, then every projection `projSet Ψ I c` intersects `A` in
`Fintype.card G / 2 ^ (#I + 1)` elements (half the projection size). -/
theorem claim_two_projection_inter_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (heven : Even (Fintype.card G)) {r : ℕ} (Ψ : G →+ (Fin r → ZMod 2))
    (hΨ : Function.Surjective Ψ) {A : Finset G} (hA : #A = Fintype.card G / 2)
    (heq_half : ∀ H : AddSubgroup G, Nat.card H = Fintype.card G / 2 →
      #(@Finset.filter G (· ∈ H) (Classical.decPred _) A) =
        #(@Finset.filter G (· ∉ H) (Classical.decPred _) A))
    (I : Finset (Fin r)) (c : Fin r → ZMod 2) :
    2 ^ (#I + 1) * #(A ∩ projSet Ψ I c) = Fintype.card G ∧
      2 * #(A ∩ projSet Ψ I c) = #(projSet Ψ I c) ∧
      #(A ∩ projSet Ψ I c) = Fintype.card G / 2 ^ (#I + 1) := by
  classical
  have h2dvd : 2 ∣ Fintype.card G := even_iff_two_dvd.mp heven
  have hind : ∀ k : ℕ, ∀ J : Finset (Fin r), #J = k → ∀ d : Fin r → ZMod 2,
      2 ^ (k + 1) * #(A ∩ projSet Ψ J d) = Fintype.card G := by
    intro k; induction k with
    | zero =>
      intro J hJ d
      rw [Finset.card_eq_zero.mp hJ, show projSet Ψ ∅ d = Finset.univ by ext g; simp,
        Finset.inter_univ, pow_one, hA]
      exact Nat.mul_div_cancel' h2dvd
    | succ k ih =>
      intro J hJ d
      let eJ : Fin (k + 1) ≃ ↑J := (J.equivFinOfCardEq hJ).symm
      let C : Fin (2 ^ (k + 1)) → Finset G := fun j ↦
        projSet Ψ J (fun x ↦ if hx : x ∈ J then graySeq (k + 1) j (eJ.symm ⟨x, hx⟩) else 0)
      have hC_mem : ∀ (j : Fin (2 ^ (k + 1))) (g : G),
          g ∈ C j ↔ ∀ p : Fin (k + 1), Ψ g (eJ p).1 = graySeq (k + 1) j p := fun j g ↦ by
        simp only [C, mem_projSet_iff]
        exact ⟨fun hg p ↦ by simpa [(eJ p).2] using hg (eJ p).1 (eJ p).2,
          fun hg x hx ↦ by simpa [hx] using hg (eJ.symm ⟨x, hx⟩)⟩
      have hC_disj : ∀ j₁ j₂ : Fin (2 ^ (k + 1)), j₁ ≠ j₂ → Disjoint (C j₁) (C j₂) :=
        fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne <|
          (graySeq_bijective (k + 1)).1 <| funext fun p ↦ by
            rw [← (hC_mem j₁ g).mp hg₁ p, (hC_mem j₂ g).mp hg₂ p]
      have hadj : ∀ (m : ℕ) (hm1 : m + 1 < 2 ^ (k + 1)),
          2 ^ (k + 1) * (#(A ∩ C ⟨m, by omega⟩) + #(A ∩ C ⟨m + 1, hm1⟩)) = Fintype.card G := by
        intro m hm1
        obtain ⟨p₀, hp₀_ne, hp₀_eq⟩ := graySeq_adj_diff (k + 1) m hm1
        let j₀ : Fin (2 ^ (k + 1)) := ⟨m, by omega⟩
        let j₁ : Fin (2 ^ (k + 1)) := ⟨m + 1, hm1⟩
        let x₀ : Fin r := (eJ p₀).1
        let c_m : Fin r → ZMod 2 :=
          fun x ↦ if hx : x ∈ J then graySeq (k + 1) j₀ (eJ.symm ⟨x, hx⟩) else 0
        have hunion : C j₀ ∪ C j₁ = projSet Ψ (J.erase x₀) c_m := by
          ext g; simp only [Finset.mem_union, hC_mem, mem_projSet_iff, Finset.mem_erase, c_m]
          refine ⟨?_, fun hg ↦ ?_⟩
          · rintro (hg0 | hg1) x ⟨hx_ne, hxJ⟩
            · have hval := hg0 (eJ.symm ⟨x, hxJ⟩)
              rw [show (eJ (eJ.symm ⟨x, hxJ⟩)).1 = x by simp] at hval; simpa [hxJ] using hval
            · have hval := hg1 (eJ.symm ⟨x, hxJ⟩)
              have hp_ne : eJ.symm ⟨x, hxJ⟩ ≠ p₀ := fun heq ↦
                hx_ne (by simpa [x₀] using congrArg (fun u ↦ (eJ u).1) heq)
              rw [show (eJ (eJ.symm ⟨x, hxJ⟩)).1 = x by simp, ← hp₀_eq _ hp_ne] at hval
              simpa [hxJ] using hval
          · have hall : ∀ p : Fin (k + 1), p ≠ p₀ → Ψ g (eJ p).1 = graySeq (k + 1) j₀ p :=
              fun p hp ↦ by
                have hx_ne : (eJ p).1 ≠ x₀ := fun heq ↦ hp (eJ.injective (Subtype.ext heq))
                simpa [(eJ p).2] using hg (eJ p).1 ⟨hx_ne, (eJ p).2⟩
            rcases zmod_two_dichotomy_of_ne hp₀_ne (Ψ g x₀) with hz0 | hz1
            · exact Or.inl fun p ↦ if hp : p = p₀ then hp ▸ hz0 else hall p hp
            · exact Or.inr fun p ↦ if hp : p = p₀ then hp ▸ hz1 else hp₀_eq p hp ▸ hall p hp
        have hj_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
        have hdisj_A : Disjoint (A ∩ C j₀) (A ∩ C j₁) :=
          (hC_disj j₀ j₁ hj_ne).mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hdisj_A, ← Finset.inter_union_distrib_left, hunion]
        exact ih (J.erase x₀) (by rw [Finset.card_erase_of_mem (eJ p₀).2, hJ]; rfl) c_m
      let φ_J : G →+ ZMod 2 :=
        { toFun := fun g ↦ ∑ x ∈ J, Ψ g x, map_zero' := by simp,
          map_add' := fun u v ↦ by simp [Finset.sum_add_distrib] }
      have hφ_surj : Function.Surjective φ_J := fun z ↦ by
        obtain ⟨g, hg⟩ := hΨ (Pi.single (eJ 0).1 z); exact ⟨g, by simp [φ_J, hg, (eJ 0).2]⟩
      let H_J : AddSubgroup G := φ_J.ker
      have hHJ_card : Nat.card H_J = Fintype.card G / 2 := by
        have hpre := (lemma_surjective_preimage φ_J hφ_surj (le_refl 1) ({0} : Finset (ZMod 2))).2.1
        rw [← card_univ_filter_mem_addSubgroup H_J]
        simpa [H_J, AddMonoidHom.mem_ker, ZMod.card] using hpre
      have h4_HJ : 4 * #(A.filter (· ∈ H_J)) = Fintype.card G := by
        have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := (· ∈ H_J))
        have heq : #(A.filter (· ∈ H_J)) = #(A.filter (· ∉ H_J)) := by convert heq_half H_J hHJ_card
        have := Nat.mul_div_cancel' h2dvd; omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      let evenIdx : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun t ↦ ⟨2 * t.1, by have := t.2; omega⟩
      have hφ_on_C : ∀ (j : Fin (2 ^ (k + 1))) (g : G), g ∈ C j → φ_J g = (j.1 : ZMod 2) := by
        intro j g hg
        have hsum_eJ : (∑ x ∈ J, Ψ g x) = ∑ p : Fin (k + 1), Ψ g (eJ p).1 := by
          rw [← Finset.sum_attach J]; exact Fintype.sum_equiv eJ.symm _ _ fun x ↦ by simp
        change (∑ x ∈ J, Ψ g x) = (j.1 : ZMod 2)
        rw [hsum_eJ]; simp_rw [(hC_mem j g).mp hg]; exact graySeq_sum_eq_natCast (k + 1) j
      have hHJ_union : A.filter (· ∈ H_J) =
          Finset.univ.biUnion (fun t : Fin (2 ^ k) ↦ A ∩ C (evenIdx t)) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_inter]
        refine ⟨fun ⟨hgA, hgH⟩ ↦ ?_, fun ⟨t, hgA, hgC⟩ ↦ ⟨hgA, AddMonoidHom.mem_ker.mpr ?_⟩⟩
        · obtain ⟨j, hj⟩ := graySeq_surjective (k + 1) (fun p ↦ Ψ g (eJ p).1)
          have hgC : g ∈ C j := (hC_mem j g).mpr fun p ↦ (congrFun hj p).symm
          have h2j : 2 ∣ j.1 := (ZMod.natCast_eq_zero_iff j.1 2).mp
            ((hφ_on_C j g hgC).symm.trans (AddMonoidHom.mem_ker.mp hgH))
          let t : Fin (2 ^ k) := ⟨j.1 / 2, by have := j.2; omega⟩
          have ht_eq : evenIdx t = j := by ext; dsimp [evenIdx, t]; exact Nat.mul_div_cancel' h2j
          exact ⟨t, hgA, ht_eq ▸ hgC⟩
        · rw [hφ_on_C (evenIdx t) g hgC]; dsimp [evenIdx]
          rw [Nat.cast_mul, (by decide : ((2 : ℕ) : ZMod 2) = 0), zero_mul]
      have heven_sum : 4 * (∑ t : Fin (2 ^ k), #(A ∩ C (evenIdx t))) = Fintype.card G := by
        rw [← h4_HJ, hHJ_union, Finset.card_biUnion]
        intro t₁ _ t₂ _ hne
        have he_ne : evenIdx t₁ ≠ evenIdx t₂ := fun h ↦ hne <| by
          ext; have := congrArg Fin.val h; dsimp [evenIdx] at this; omega
        exact (hC_disj _ _ he_ne).mono Finset.inter_subset_right Finset.inter_subset_right
      obtain ⟨j_d, hj_d⟩ := graySeq_surjective (k + 1) (fun p ↦ d (eJ p).1)
      have hproj_eq_C : projSet Ψ J d = C j_d := by
        ext g; simp only [mem_projSet_iff, C]; refine forall₂_congr fun x hx ↦ ?_
        simp only [hx, ↓reduceDIte, congrFun hj_d (eJ.symm ⟨x, hx⟩)]; simp
      rw [hproj_eq_C]
      exact nat_seq_const_of_adj_and_even_sum (fun j ↦ #(A ∩ C j)) hadj heven_sum j_d
  have h1 := hind #I I rfl c
  obtain ⟨hproj_mul, _⟩ := card_projSet Ψ hΨ I c
  have h2 : 2 * #(A ∩ projSet Ψ I c) = #(projSet Ψ I c) :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos #I) <| by
      linarith [show 2 ^ #I * (2 * #(A ∩ projSet Ψ I c)) =
        2 ^ (#I + 1) * #(A ∩ projSet Ψ I c) by ring]
  exact ⟨h1, h2, by rw [← h1, Nat.mul_div_cancel_left _ (Nat.two_pow_pos (#I + 1))]⟩

end GrayCodeAndProjections

/-! ### 2. Unequal Index-2 Subgroup Components and $\mathbb{Z}_2 \times \mathbb{Z}_4$ Sharpness -/

section UnequalComponents

private lemma chain_dvd_last :
    ∀ {s : ℕ} {m : Fin (s + 1) → ℕ},
      (∀ k : Fin s, m k.castSucc ∣ m k.succ) → ∀ i : Fin (s + 1), m i ∣ m (Fin.last s)
  | 0, _, _, i => by rw [show i = Fin.last 0 by ext; omega]
  | s + 1, m, hdvd, i => Fin.lastCases dvd_rfl (fun j ↦
      (chain_dvd_last (m := fun x : Fin (s + 1) ↦ m x.castSucc)
        (fun k ↦ hdvd k.castSucc) j).trans (hdvd (Fin.last s))) i

private lemma dvd_finset_prod_two {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : 2 ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, 2 ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; omega
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases Nat.prime_two.dvd_mul.mp h with hfa | hprod
    · exact ⟨a, Finset.mem_insert_self a t, hfa⟩
    · obtain ⟨b, hb, hfb⟩ := ih hprod
      exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

/-- If `G` is a finite additive abelian group of even order whose exponent is not divisible by `4`,
then every subset `A ⊆ G` of size `Fintype.card G / 2` admits an additive subgroup `H ≤ G` of
cardinality `Fintype.card G / 2` such that `#(A.filter (· ∈ H)) ≠ #(A.filter (· ∉ H))`. -/
theorem thm_two_unequal_components {G : Type*} [AddCommGroup G] [Fintype G]
    (heven : Even (Fintype.card G)) (hnot4 : ¬ 4 ∣ AddMonoid.exponent G)
    {A : Finset G} (hA : #A = Fintype.card G / 2) :
    ∃ H : AddSubgroup G, Nat.card H = Fintype.card G / 2 ∧
      #(@Finset.filter G (· ∈ H) (Classical.decPred _) A) ≠
        #(@Finset.filter G (· ∉ H) (Classical.decPred _) A) := by
  classical
  by_contra hcontra; push Not at hcontra
  have h2n : 2 ∣ Fintype.card G := even_iff_two_dvd.mp heven
  obtain ⟨s, m, ⟨e⟩, _, hm_dvd, hm_prod, hm_last⟩ :=
    exists_invariantFactor_pi_zmod (Nat.le_of_dvd Fintype.card_pos h2n)
  have hm_dvd_exp : ∀ i : Fin (s + 1), m i ∣ AddMonoid.exponent G := fun i ↦
    hm_last ▸ chain_dvd_last hm_dvd i
  let S_even : Finset (Fin (s + 1)) := Finset.univ.filter (fun i ↦ 2 ∣ m i)
  let r := #S_even
  let idx : Fin r ≃ ↑S_even := (S_even.equivFinOfCardEq rfl).symm
  let Ψ : G →+ (Fin r → ZMod 2) :=
    { toFun := fun g j ↦ ZMod.castHom (Finset.mem_filter.mp (idx j).2).2 (ZMod 2) (e g (idx j).1),
      map_zero' := by ext j; simp, map_add' := fun x y ↦ by ext j; simp [map_add] }
  have hΨ_surj : Function.Surjective Ψ := fun v ↦ by
    let x : ∀ i : Fin (s + 1), ZMod (m i) := fun i ↦
      if hi : i ∈ S_even then ((v (idx.symm ⟨i, hi⟩)).val : ZMod (m i)) else 0
    refine ⟨e.symm x, funext fun j ↦ ?_⟩
    simp only [Ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply, x, (idx j).2,
      ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, map_natCast, ZMod.natCast_zmod_val]
  have hodd_quot : Odd (Fintype.card G / 2 ^ r) := by
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (s + 1)))
      (fun i ↦ 2 ∣ m i) m).symm
    rw [hm_prod] at hsplit
    have heven_prod : (∏ i ∈ S_even, m i) = 2 ^ r * ∏ i ∈ S_even, (m i / 2) := by
      rw [Finset.prod_congr rfl fun i hi ↦
        (Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2).symm,
        Finset.prod_mul_distrib, Finset.prod_const]
    have h1 : Fintype.card G = 2 ^ r * ((∏ i ∈ S_even, (m i / 2)) *
        ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ 2 ∣ m i), m i) := by
      rw [hsplit, heven_prod, mul_assoc]
    rw [h1, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
    refine Nat.odd_iff.mpr (by
      by_contra hmod
      have h2prod : 2 ∣ (∏ i ∈ S_even, (m i / 2)) *
          ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ 2 ∣ m i), m i := by omega
      rcases Nat.prime_two.dvd_mul.mp h2prod with h2left | h2right
      · obtain ⟨i, hi_mem, q, hq⟩ := dvd_finset_prod_two S_even (fun i ↦ m i / 2) h2left
        have := Nat.mul_div_cancel' (Finset.mem_filter.mp hi_mem).2
        exact hnot4 (dvd_trans ⟨q, by omega⟩ (hm_dvd_exp i))
      · obtain ⟨i, hi_mem, h2_mi⟩ :=
          dvd_finset_prod_two (Finset.univ.filter (fun i ↦ ¬ 2 ∣ m i)) m h2right
        exact (Finset.mem_filter.mp hi_mem).2 h2_mi)
  have hclaim := (claim_two_projection_inter_card heven Ψ hΨ_surj hA hcontra
    (Finset.univ : Finset (Fin r)) 0).1
  simp only [Finset.card_univ, Fintype.card_fin] at hclaim
  have hmul : 2 ^ r * (2 * #(A ∩ projSet Ψ Finset.univ 0)) = Fintype.card G := by
    linarith [show 2 ^ r * (2 * #(A ∩ projSet Ψ Finset.univ 0)) =
      2 ^ (r + 1) * #(A ∩ projSet Ψ Finset.univ 0) by ring]
  have heven_quot : Fintype.card G / 2 ^ r = 2 * #(A ∩ projSet Ψ Finset.univ 0) := by
    rw [← hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  obtain ⟨t, ht⟩ := hodd_quot; omega

private lemma sub_mem_iff_not_mem_of_card_eq_half {G : Type*} [AddCommGroup G] [Fintype G]
    (heven : Even (Fintype.card G)) {H : AddSubgroup G}
    (hH_card : Nat.card H = Fintype.card G / 2) {g₀ : G} (hg₀ : g₀ ∉ H) (x : G) :
    x - g₀ ∈ H ↔ x ∉ H := by
  classical
  refine ⟨fun hsub hx ↦ hg₀ (by simpa using H.sub_mem hx hsub), fun hx ↦ ?_⟩
  let S₀ : Finset G := Finset.univ.filter (· ∈ H)
  have hS₀_card : #S₀ = Fintype.card G / 2 := (card_univ_filter_mem_addSubgroup H).trans hH_card
  have hdisj : Disjoint S₀ (g₀ +ᵥ S₀) := Finset.disjoint_left.mpr fun y hy0 hy1 ↦ hg₀ <| by
    obtain ⟨h, hh0, rfl⟩ := Finset.mem_vadd_finset.mp hy1
    simpa using H.sub_mem (Finset.mem_filter.mp hy0).2 (Finset.mem_filter.mp hh0).2
  have huniv : S₀ ∪ (g₀ +ᵥ S₀) = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_vadd_finset, hS₀_card]
    have := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven); omega
  obtain ⟨h, hh0, rfl⟩ := Finset.mem_vadd_finset.mp
    ((Finset.mem_union.mp (huniv ▸ Finset.mem_univ x)).resolve_left (by simpa [S₀] using hx))
  simpa [add_sub_cancel_left] using (Finset.mem_filter.mp hh0).2

/-- Sharpness of the non-divisibility-by-`4` hypothesis: in `ZMod 2 × ZMod 4` (whose exponent is
divisible by `4`), the subset `Finset.univ ×ˢ {0, 1}` of size `4` intersects every subgroup of
order `4` in exactly `2` elements. -/
theorem exists_zmod2_prod_zmod4_equal_components :
    4 ∣ AddMonoid.exponent (ZMod 2 × ZMod 4) ∧
      let A : Finset (ZMod 2 × ZMod 4) := Finset.univ ×ˢ ({0, 1} : Finset (ZMod 4))
      #A = 4 ∧ #A = Fintype.card (ZMod 2 × ZMod 4) / 2 ∧
        ∀ H : AddSubgroup (ZMod 2 × ZMod 4), Nat.card H = 4 →
          #(@Finset.filter (ZMod 2 × ZMod 4) (· ∈ H) (Classical.decPred _) A) = 2 ∧
            #(@Finset.filter (ZMod 2 × ZMod 4) (· ∉ H) (Classical.decPred _) A) = 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : AddMonoid.exponent (ZMod 2 × ZMod 4) • (1 : ZMod 4) = 0 :=
      congrArg Prod.snd (AddMonoid.exponent_nsmul_eq_zero ((0 : ZMod 2), (1 : ZMod 4)))
    rw [nsmul_eq_mul, mul_one] at h1; exact (ZMod.natCast_eq_zero_iff _ 4).mp h1
  · dsimp only
    let A : Finset (ZMod 2 × ZMod 4) := Finset.univ ×ˢ ({0, 1} : Finset (ZMod 4))
    have hA4 : #A = 4 := by decide
    refine ⟨hA4, by decide, fun H hH ↦ ?_⟩
    classical
    have hnot_both : ¬ (((1 : ZMod 2), (0 : ZMod 4)) ∈ H ∧ ((0 : ZMod 2), (1 : ZMod 4)) ∈ H) := by
      rintro ⟨h10, h01⟩
      have hall : Finset.univ.filter (· ∈ H) = (Finset.univ : Finset (ZMod 2 × ZMod 4)) :=
        Finset.eq_univ_of_forall fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
          rw [show x = x.1.val • ((1 : ZMod 2), (0 : ZMod 4)) +
            x.2.val • ((0 : ZMod 2), (1 : ZMod 4)) by revert x; decide]
          exact H.add_mem (nsmul_mem h10 _) (nsmul_mem h01 _)⟩
      have hcard8 : Nat.card H = 8 := by rw [← card_univ_filter_mem_addSubgroup H, hall]; decide
      omega
    have h00 : ((0 : ZMod 2), (0 : ZMod 4)) ∈ H := H.zero_mem
    have hcard_in : #(A.filter (· ∈ H)) = 2 := by
      rw [(by decide : A = {(0, 0), (1, 0), (0, 1), (1, 1)})]
      repeat rw [Finset.filter_insert]
      rw [Finset.filter_singleton]
      by_cases h10 : ((1 : ZMod 2), (0 : ZMod 4)) ∈ H
      · have hn01 : ((0 : ZMod 2), (1 : ZMod 4)) ∉ H := fun h01 ↦ hnot_both ⟨h10, h01⟩
        have hn11 : ((1 : ZMod 2), (1 : ZMod 4)) ∉ H := fun h11 ↦ hn01
          ((by decide : ((1 : ZMod 2), (1 : ZMod 4)) - (1, 0) = (0, 1)) ▸ H.sub_mem h11 h10)
        simp only [h00, h10, hn01, hn11, ↓reduceIte]; decide
      · have hiff : ((0 : ZMod 2), (1 : ZMod 4)) ∈ H ↔ ((1 : ZMod 2), (1 : ZMod 4)) ∉ H := by
          have hsub := sub_mem_iff_not_mem_of_card_eq_half (by decide) (hH.trans (by decide))
            h10 (1, 1)
          rwa [(by decide : ((1 : ZMod 2), (1 : ZMod 4)) - (1, 0) = (0, 1))] at hsub
        by_cases h01 : ((0 : ZMod 2), (1 : ZMod 4)) ∈ H
        · simp only [h00, h10, h01, hiff.mp h01, ↓reduceIte]; decide
        · have h11 : ((1 : ZMod 2), (1 : ZMod 4)) ∈ H := by tauto
          simp only [h00, h10, h01, h11, ↓reduceIte]; decide
    have hsplit := (Finset.card_filter_add_card_filter_not (s := A) (p := (· ∈ H))).trans hA4
    have hcard_out : #(A.filter (· ∉ H)) = 2 := by omega
    exact ⟨by convert hcard_in, by convert hcard_out⟩

end UnequalComponents

/-! ### 3. Exact Determination of $S(G, 2)$ for Even-Order Groups -/

section EvenTwoFoldSumsets

private lemma two_nsmul_subset_subgroup_eq_of_gt_half {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {H : AddSubgroup G} [DecidablePred (· ∈ H)] {U : Finset G}
    (hU_sub : ∀ u ∈ U, u ∈ H) (hcard : Nat.card H < 2 * #U) :
    2 • U = Finset.univ.filter (· ∈ H) := by
  let S₀ : Finset G := Finset.univ.filter (· ∈ H)
  have hS₀_card : #S₀ = Nat.card H := card_univ_filter_mem_addSubgroup H
  rw [two_nsmul]
  refine Finset.Subset.antisymm (fun z hz ↦ ?_) (fun h hh ↦ ?_)
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact H.add_mem (hU_sub u hu) (hU_sub v hv)
  · have hhH : h ∈ H := (Finset.mem_filter.mp hh).2
    let V : Finset G := U.map ⟨fun u ↦ h - u, fun _ _ heq ↦ by
      simpa using congrArg (fun z ↦ h - z) heq⟩
    have hUS₀ : U ⊆ S₀ := fun u hu ↦ by simp [S₀, hU_sub u hu]
    have hVS₀ : V ⊆ S₀ := fun v hv ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact H.sub_mem hhH (hU_sub u hu)
    have hnot_disj : ¬ Disjoint U V := fun hdisj ↦ by
      have hle := Finset.card_le_card (Finset.union_subset hUS₀ hVS₀)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hS₀_card] at hle; omega
    obtain ⟨u, hu, huV⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨b, hb, hub⟩ := Finset.mem_map.mp huV
    exact Finset.mem_add.mpr ⟨u, hu, b, hb, by change h - b = u at hub; rw [← hub, sub_add_cancel]⟩

private lemma card_two_nsmul_ne_three_quarters {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (h4n : 4 ∣ Fintype.card G) (hnot4 : ¬ 4 ∣ AddMonoid.exponent G)
    {A : Finset G} (hA : #A = Fintype.card G / 2) :
    #(2 • A) ≠ Fintype.card G - Fintype.card G / 4 := by
  classical
  intro heq34
  have heven : Even (Fintype.card G) := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4n)
  obtain ⟨H, hH_card, hne_comp⟩ := thm_two_unequal_components heven hnot4 hA
  have hne_comp' : #(A.filter (· ∈ H)) ≠ #(A.filter (· ∉ H)) := by convert hne_comp
  have hsplit_A := Finset.card_filter_add_card_filter_not (s := A) (p := (· ∈ H))
  have hwlog : ∃ A' : Finset G, #(2 • A') = #(2 • A) ∧
      Fintype.card G / 4 < #(A'.filter (· ∈ H)) := by
    obtain ⟨q, hq⟩ := h4n
    rcases lt_or_gt_of_ne hne_comp' with hlt | hgt
    · have hgt_out : Fintype.card G / 4 < #(A.filter (· ∉ H)) := by omega
      obtain ⟨g₀, hg₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < #(A.filter (· ∉ H)))
      have hg₀_notH : g₀ ∉ H := (Finset.mem_filter.mp hg₀_mem).2
      have hfilt_eq : ((-g₀) +ᵥ A).filter (· ∈ H) = (-g₀) +ᵥ (A.filter (· ∉ H)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_vadd_finset, vadd_eq_add]; constructor
        · rintro ⟨⟨x, hxA, rfl⟩, hyH⟩
          exact ⟨x, ⟨hxA, (sub_mem_iff_not_mem_of_card_eq_half heven hH_card hg₀_notH x).mp
            (by simpa [sub_eq_add_neg, add_comm] using hyH)⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hx_notH⟩, rfl⟩
          exact ⟨⟨x, hxA, rfl⟩, by simpa [sub_eq_add_neg, add_comm] using
            (sub_mem_iff_not_mem_of_card_eq_half heven hH_card hg₀_notH x).mpr hx_notH⟩
      exact ⟨(-g₀) +ᵥ A, card_nsmul_vadd_finset 2 (-g₀) A, by
        rw [hfilt_eq, Finset.card_vadd_finset]; exact hgt_out⟩
    · exact ⟨A, rfl, by omega⟩
  obtain ⟨A', h2A'_eq, hA₁_gt⟩ := hwlog
  rw [← h2A'_eq] at heq34
  let A₁ := A'.filter (· ∈ H)
  let S₀ : Finset G := Finset.univ.filter (· ∈ H)
  have hS₀_card : #S₀ = Fintype.card G / 2 := (card_univ_filter_mem_addSubgroup H).trans hH_card
  have h2A₁ : 2 • A₁ = S₀ := two_nsmul_subset_subgroup_eq_of_gt_half
    (fun _ hu ↦ (Finset.mem_filter.mp hu).2) (by
      rw [hH_card]; obtain ⟨q, hq⟩ := h4n; change Fintype.card G / 4 < #A₁ at hA₁_gt; omega)
  by_cases hA₂ : (A'.filter (· ∉ H)).Nonempty
  · obtain ⟨b, hb⟩ := hA₂
    have hS₀_sub : S₀ ⊆ 2 • A' := by
      rw [← h2A₁, two_nsmul, two_nsmul]
      exact Finset.add_subset_add (Finset.filter_subset _ A') (Finset.filter_subset _ A')
    have hT_sub : b +ᵥ A₁ ⊆ 2 • A' := fun y hy ↦ by
      obtain ⟨a, ha₁, rfl⟩ := Finset.mem_vadd_finset.mp hy; rw [two_nsmul]
      exact Finset.add_mem_add (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha₁).1
    have hdisj : Disjoint S₀ (b +ᵥ A₁) := Finset.disjoint_left.mpr fun y hy0 hyT ↦
      (Finset.mem_filter.mp hb).2 <| by
        obtain ⟨a, ha₁, rfl⟩ := Finset.mem_vadd_finset.mp hyT
        simpa using H.sub_mem (Finset.mem_filter.mp hy0).2 (Finset.mem_filter.mp ha₁).2
    have hle := Finset.card_le_card (Finset.union_subset hS₀_sub hT_sub)
    rw [Finset.card_union_of_disjoint hdisj, hS₀_card, Finset.card_vadd_finset] at hle
    change Fintype.card G / 4 < #A₁ at hA₁_gt; obtain ⟨q, hq⟩ := h4n; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA₂
    have hA'_eq : A' = A₁ := by
      simpa [A₁, hA₂] using (Finset.filter_union_filter_not_eq (· ∈ H) A').symm
    rw [hA'_eq, h2A₁, hS₀_card] at heq34
    obtain ⟨q, hq⟩ := h4n; have := Fintype.card_pos (α := G); omega

private lemma exists_two_sumset_card_pred_of_even_ge_six {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] (h2 : 2 ∣ Fintype.card K) (h6 : 6 ≤ Fintype.card K) :
    ∃ B : Finset K, #B = Fintype.card K / 2 ∧ #(2 • B) = Fintype.card K - 1 := by
  classical
  obtain ⟨M, _, hM_card⟩ := exists_addSubgroup_index_eq_of_dvd h2
  let S₀ : Finset K := Finset.univ.filter (· ∈ M)
  have hS₀_card : #S₀ = Fintype.card K / 2 := (card_univ_filter_mem_addSubgroup M).trans hM_card
  obtain ⟨g₀, _, hg₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show #S₀ < #(Finset.univ : Finset K) by rw [hS₀_card, Finset.card_univ]; omega)
  have hg₀_notM : g₀ ∉ M := by simpa [S₀] using hg₀_not
  let S₀' : Finset K := S₀.erase 0
  let B : Finset K := insert g₀ S₀'
  have hS₀'_card : #S₀' = Fintype.card K / 2 - 1 := by
    rw [Finset.card_erase_of_mem (by simp [S₀, M.zero_mem]), hS₀_card]
  have hg₀_notS₀' : g₀ ∉ S₀' := fun h ↦
    hg₀_notM (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  have hB_card : #B = Fintype.card K / 2 := by
    rw [Finset.card_insert_of_notMem hg₀_notS₀', hS₀'_card]; omega
  have h2S₀' : 2 • S₀' = S₀ := two_nsmul_subset_subgroup_eq_of_gt_half
    (fun _ hu ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2)
    (by rw [hM_card, hS₀'_card]; omega)
  have h2B_eq : 2 • B = Finset.univ.erase g₀ := by
    rw [two_nsmul]; ext z; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hz hzg ↦ ?_, fun hz_ne ↦ ?_⟩
    · rw [hzg] at hz; obtain ⟨x, hx, y, hy, hsum⟩ := Finset.mem_add.mp hz
      rcases Finset.mem_insert.mp hx with hx_eq | hx'
      · rw [hx_eq] at hsum; rcases Finset.mem_insert.mp hy with hy_eq | hy'
        · rw [hy_eq] at hsum; exact hg₀_notM ((add_eq_left.mp hsum) ▸ M.zero_mem)
        · exact (Finset.mem_erase.mp hy').1 (add_eq_left.mp hsum)
      · rcases Finset.mem_insert.mp hy with hy_eq | hy'
        · rw [hy_eq] at hsum; exact (Finset.mem_erase.mp hx').1 (add_eq_right.mp hsum)
        · exact hg₀_notM (hsum ▸ M.add_mem
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx')).2
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy')).2)
    · by_cases hzM : z ∈ M
      · have hzS₀ : z ∈ S₀ := by simp [S₀, hzM]
        rw [← h2S₀', two_nsmul] at hzS₀
        exact Finset.add_subset_add (Finset.subset_insert _ _) (Finset.subset_insert _ _) hzS₀
      · have hsubM := (sub_mem_iff_not_mem_of_card_eq_half
          (even_iff_two_dvd.mpr h2) hM_card hg₀_notM z).mpr hzM
        have hsub_mem : z - g₀ ∈ S₀' :=
          Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hz_ne, by simp [S₀, hsubM]⟩
        exact Finset.mem_add.mpr ⟨z - g₀, Finset.mem_insert_of_mem hsub_mem,
          g₀, Finset.mem_insert_self g₀ S₀', sub_add_cancel z g₀⟩
  exact ⟨B, hB_card, by rw [h2B_eq, Finset.card_erase_of_mem (Finset.mem_univ g₀),
    Finset.card_univ]⟩

private lemma mem_two_sumset_sizes_of_surjective {G Q : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (φ : G →+ Q) (hφ : Function.Surjective φ)
    {B : Finset Q} (h2B : 2 * #B = Fintype.card Q) (hcard_2B : #(2 • B) = Fintype.card Q - 1) :
    Fintype.card G - Fintype.card G / Fintype.card Q ∈ maxHIncompleteSumsetSizes G 2 := by
  classical
  have hpre := lemma_surjective_preimage φ hφ (by omega : 1 ≤ 2) B
  have hpre_u := (lemma_surjective_preimage φ hφ (le_refl 1) (Finset.univ : Finset Q)).2.1
  set q := Fintype.card G / Fintype.card Q
  have hG_eq : Fintype.card G = q * Fintype.card Q := by simpa [q] using hpre_u
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_right (hG_eq ▸ Fintype.card_pos)
  have hB_pos : 0 < #B := by have := Fintype.card_pos (α := Q); omega
  let A := Finset.univ.filter (fun g : G ↦ φ g ∈ B)
  have hA_card : #A = Fintype.card G / 2 := by
    rw [hpre.2.1, show Fintype.card G = 2 * (q * #B) by rw [hG_eq, ← h2B]; ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have h2A_card : #(2 • A) = Fintype.card G - q := by
    rw [hpre.2.2, hcard_2B, Nat.mul_sub_left_distrib, mul_one, ← hG_eq]
  have hAne : A.Nonempty := Finset.card_pos.mp (hpre.2.1 ▸ Nat.mul_pos hq_pos hB_pos)
  have hlt : #(2 • A) < Fintype.card G := by have := Fintype.card_pos (α := G); omega
  rw [mem_maxHIncompleteSumsetSizes_iff, prop_two_critical G, Nat.add_sub_cancel]
  exact ⟨A, (isHIncomplete_iff_card_lt hAne).mpr hlt, hA_card, h2A_card⟩

private lemma mem_two_sumset_sizes_of_even_divisor_ne_four {G : Type*} [AddCommGroup G]
    [Fintype G] {d : ℕ} (hd_dvd : d ∣ Fintype.card G) (h2d : 2 ∣ d) (hd_ne4 : d ≠ 4) :
    Fintype.card G - Fintype.card G / d ∈ maxHIncompleteSumsetSizes G 2 := by
  classical
  have hd_ge2 : 2 ≤ d := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd_dvd Fintype.card_pos) h2d
  obtain ⟨N, hidx, _⟩ := exists_addSubgroup_index_eq_of_dvd hd_dvd
  have hQ_card : Fintype.card (G ⧸ N) = d := by rwa [← Nat.card_eq_fintype_card]
  rw [← hQ_card]
  rcases eq_or_lt_of_le hd_ge2 with rfl | hd_gt2
  · refine mem_two_sumset_sizes_of_surjective (QuotientAddGroup.mk' N)
      (QuotientAddGroup.mk'_surjective N) (B := {0}) (by simp [hQ_card]) ?_
    rw [two_nsmul, hQ_card]; simp
  · obtain ⟨B, hB_card, h2B_card⟩ := exists_two_sumset_card_pred_of_even_ge_six
      (K := G ⧸ N) (hQ_card ▸ h2d) (hQ_card ▸ by obtain ⟨t, rfl⟩ := h2d; omega)
    exact mem_two_sumset_sizes_of_surjective (QuotientAddGroup.mk' N)
      (QuotientAddGroup.mk'_surjective N)
      (by rw [hB_card, hQ_card]; exact Nat.mul_div_cancel' h2d) h2B_card

private lemma exists_even_divisor_of_mem_two_sumset_sizes {G : Type*} [AddCommGroup G] [Fintype G]
    (h2n : 2 ∣ Fintype.card G) {s : ℕ} (hs : s ∈ maxHIncompleteSumsetSizes G 2) :
    ∃ d ∈ (Fintype.card G).divisors, 2 ∣ d ∧ s = Fintype.card G - Fintype.card G / d := by
  classical
  obtain ⟨A, hinc, hA_max, rfl⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hs
  have hlem := lemma_k2_ge (by omega : 1 ≤ 2) hinc hA_max
  dsimp only at hlem
  set H := AddAction.stabilizer G (2 • A)
  set K := (2 • A).addStabilizer
  set d := Fintype.card (G ⧸ H)
  set k₁ := #(A.image (QuotientAddGroup.mk' H))
  set k₂ := #((2 • A).image (QuotientAddGroup.mk' H))
  rcases hlem with ⟨_, _, hcardA, hcard2A, hcardG, hk2_ge, hk2_lt⟩
  rw [prop_two_critical G, Nat.add_sub_cancel] at hA_max
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hK_pos : 0 < #K := Nat.pos_of_mul_pos_left (hcardG ▸ hn_pos)
  have hd_eq : d = 2 * k₁ := Nat.eq_of_mul_eq_mul_right hK_pos <| by
    calc d * #K = Fintype.card G := hcardG.symm
      _ = 2 * (Fintype.card G / 2) := (Nat.mul_div_cancel' h2n).symm
      _ = (2 * k₁) * #K := by rw [← hA_max, hcardA]; ring
  have hk2_eq : k₂ = d - 1 := by omega
  have hK_eq : #K = Fintype.card G / d := by rw [hcardG, Nat.mul_div_cancel_left _ Fintype.card_pos]
  have hd_dvd : d ∣ Fintype.card G := ⟨#K, hcardG⟩
  refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, hn_pos.ne'⟩, ⟨k₁, hd_eq⟩, ?_⟩
  rw [hcard2A, hk2_eq, hK_eq, Nat.sub_mul, one_mul, Nat.mul_div_cancel' hd_dvd]

/-- If `4` divides the exponent of a finite additive abelian group `G` of order `n`, then
`maxHIncompleteSumsetSizes G 2` consists of all integers `n - n / d` as `d` ranges over the even
divisors of `n`. -/
theorem maxHIncompleteSumsetSizes_two_of_four_dvd_exponent {G : Type*} [AddCommGroup G]
    [Fintype G] (h4 : 4 ∣ AddMonoid.exponent G) :
    maxHIncompleteSumsetSizes G 2 =
      ((Fintype.card G).divisors.filter (fun d ↦ 2 ∣ d)).image
        (fun d ↦ Fintype.card G - Fintype.card G / d) := by
  have h2n : 2 ∣ Fintype.card G := ((by decide : 2 ∣ 4).trans h4).trans AddGroup.exponent_dvd_card
  ext s; simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨d, hd_mem, h2d, rfl⟩ := exists_even_divisor_of_mem_two_sumset_sizes h2n hs
    exact ⟨d, ⟨hd_mem, h2d⟩, rfl⟩
  · rintro ⟨d, ⟨hd_mem, h2d⟩, rfl⟩
    by_cases hd4 : d = 4
    · subst hd4
      obtain ⟨φ, hφ⟩ := exists_surjective_zmod_of_dvd_exponent (by omega : 1 < 4) h4
      simpa [ZMod.card] using mem_two_sumset_sizes_of_surjective φ hφ
        (B := ({0, 1} : Finset (ZMod 4))) (by decide) (by decide)
    · exact mem_two_sumset_sizes_of_even_divisor_ne_four (Nat.mem_divisors.mp hd_mem).1 h2d hd4

/-- If the exponent of a finite additive abelian group `G` of order `n` is even and not divisible
by `4`, then `maxHIncompleteSumsetSizes G 2` consists of all integers `n - n / d` as `d` ranges
over the even divisors of `n` different from `4`. -/
theorem maxHIncompleteSumsetSizes_two_of_two_dvd_not_four_dvd_exponent {G : Type*}
    [AddCommGroup G] [Fintype G] (h2 : 2 ∣ AddMonoid.exponent G)
    (hnot4 : ¬ 4 ∣ AddMonoid.exponent G) :
    maxHIncompleteSumsetSizes G 2 =
      ((Fintype.card G).divisors.filter (fun d ↦ 2 ∣ d ∧ d ≠ 4)).image
        (fun d ↦ Fintype.card G - Fintype.card G / d) := by
  classical
  have h2n : 2 ∣ Fintype.card G := h2.trans AddGroup.exponent_dvd_card
  ext s; simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun hs ↦ ?_, fun ⟨d, ⟨hd_mem, h2d, hd_ne4⟩, h_eq⟩ ↦
    h_eq ▸ mem_two_sumset_sizes_of_even_divisor_ne_four (Nat.mem_divisors.mp hd_mem).1 h2d hd_ne4⟩
  obtain ⟨d, hd_mem, h2d, rfl⟩ := exists_even_divisor_of_mem_two_sumset_sizes h2n hs
  refine ⟨d, ⟨hd_mem, h2d, ?_⟩, rfl⟩
  rintro rfl
  obtain ⟨A, _, hA_max, h2A_eq⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hs
  rw [prop_two_critical G, Nat.add_sub_cancel] at hA_max
  exact card_two_nsmul_ne_three_quarters (Nat.mem_divisors.mp hd_mem).1 hnot4 hA_max h2A_eq

/-- Complete determination of `maxHIncompleteSumsetSizes G 2` for finite additive abelian groups
`G` of even exponent: `{n - n / d : d ∣ n, 2 ∣ d}` when `4 ∣ AddMonoid.exponent G`, and
`{n - n / d : d ∣ n, 2 ∣ d, d ≠ 4}` when `2 ∣ AddMonoid.exponent G` and
`¬ 4 ∣ AddMonoid.exponent G`. -/
theorem thm_h_eq_two_even {G : Type*} [AddCommGroup G] [Fintype G] :
    (4 ∣ AddMonoid.exponent G →
      maxHIncompleteSumsetSizes G 2 =
        ((Fintype.card G).divisors.filter (fun d ↦ 2 ∣ d)).image
          (fun d ↦ Fintype.card G - Fintype.card G / d)) ∧
    (2 ∣ AddMonoid.exponent G → ¬ 4 ∣ AddMonoid.exponent G →
      maxHIncompleteSumsetSizes G 2 =
        ((Fintype.card G).divisors.filter (fun d ↦ 2 ∣ d ∧ d ≠ 4)).image
          (fun d ↦ Fintype.card G - Fintype.card G / d)) :=
  ⟨maxHIncompleteSumsetSizes_two_of_four_dvd_exponent,
    maxHIncompleteSumsetSizes_two_of_two_dvd_not_four_dvd_exponent⟩

end EvenTwoFoldSumsets

end Papers.arxiv_2211_13678
