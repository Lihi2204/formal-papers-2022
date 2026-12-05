module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.Prelims
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit Hard Word Polynomial `P_w` for `SP` and `APP`

Formalization of Lemma 4.7 (`lem:hard-poly`, `sec_low_depth_lb.tex:232-239`,
`app_low_depth_lb.tex:59-110`) of `arXiv:2211.07691`:

- `exists_balanced_unbiased_word`: for `h > 100`, `1 ≤ k`, `d ≤ 30 * k`, `2 * k ≤ d`, constructs
  an `h`-unbiased balanced word `w : Fin d → ℤ` (`∑ i, w i = 0`) with `k` positive entries equal
  to `+h` and `d - k` negative entries in `{-⌊h'⌋, -⌈h'⌉}` where `h' = h k / (d - k)`.
- `wordPoly_hard_sp_app` (Lemma 4.7, `lem:hard-poly`): proves that for this word `w` with
  `N = Fintype.card (WordVar w)` variables, `n₀ = #{v : WordVar w | w v.1 < 0}` negative
  variables, and `ℓ = ⌊N * d / n₀⌋`, we have `2 * d ≤ n₀`, `3 * n₀ ≤ 2 * N`,
  `n₀ ≤ 2 * (d - k) * (N / k)^{k / (d - k)}`, `k * 2^h ≤ N ≤ d * 2^h`,
  `APP_{k, n₀}(P_w) ≥ 180^(-d) * M(N, k)`, and
  `SP_{k, ℓ}(P_w) ≥ 4860^(-d) * M(N, k) * M(N, ℓ)`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Greedy construction of the balanced `h`-unbiased 3-weight word -/

section GreedyBalancedWord

/-- Recursive greedy interleaving of `p` copies of `+h`, `n₁` copies of `-a₁`, and `n₂` copies of
`-a₂` starting from running prefix sum `s`, maintaining `-h ≤ prefixSum ≤ h`. -/
private def greedyBalancedList (h a₁ a₂ : ℕ) : ℕ → ℕ → ℕ → ℤ → List ℤ
  | 0, 0, 0, _ => []
  | p, n₁, n₂, s =>
    if 0 ≤ s then
      match n₁, n₂ with
      | n₁' + 1, n₂ => -(a₁ : ℤ) :: greedyBalancedList h a₁ a₂ p n₁' n₂ (s - a₁)
      | 0, n₂' + 1 => -(a₂ : ℤ) :: greedyBalancedList h a₁ a₂ p 0 n₂' (s - a₂)
      | 0, 0 =>
        match p with
        | p' + 1 => (h : ℤ) :: greedyBalancedList h a₁ a₂ p' 0 0 (s + h)
        | 0 => []
    else
      match p with
      | p' + 1 => (h : ℤ) :: greedyBalancedList h a₁ a₂ p' n₁ n₂ (s + h)
      | 0 =>
        match n₁, n₂ with
        | n₁' + 1, n₂ => -(a₁ : ℤ) :: greedyBalancedList h a₁ a₂ 0 n₁' n₂ (s - a₁)
        | 0, n₂' + 1 => -(a₂ : ℤ) :: greedyBalancedList h a₁ a₂ 0 0 n₂' (s - a₂)
        | 0, 0 => []
termination_by p n₁ n₂ _ => p + n₁ + n₂

private theorem greedyBalancedList_spec {h a₁ a₂ : ℕ}
    (ha₁_pos : 1 ≤ a₁) (ha₁_le : a₁ ≤ h) (ha₂_pos : 1 ≤ a₂) (ha₂_le : a₂ ≤ h) :
    ∀ (m p n₁ n₂ : ℕ) (s : ℤ),
      p + n₁ + n₂ = m →
      s + (p : ℤ) * h - (n₁ : ℤ) * a₁ - (n₂ : ℤ) * a₂ = 0 →
      -(h : ℤ) ≤ s → s ≤ (h : ℤ) →
      let L := greedyBalancedList h a₁ a₂ p n₁ n₂ s
      L.length = m ∧
      L.sum = -s ∧
      (L.count (h : ℤ) = p) ∧
      (∀ t ≤ L.length, (s + (L.take t).sum).natAbs ≤ h) ∧
      (∀ x ∈ L, x = (h : ℤ) ∨ x = -(a₁ : ℤ) ∨ x = -(a₂ : ℤ)) ∧
      ((L.filter fun x => decide (0 ≤ x)).length = p) ∧
      ((L.filter fun x => decide (x < 0)).map (fun x => 2 ^ x.natAbs)).sum =
        n₁ * 2 ^ a₁ + n₂ * 2 ^ a₂ := by
  intro m
  induction m with
  | zero =>
    intro p n₁ n₂ s hm hbal hlo hhi
    have hp : p = 0 := by omega
    have hn1 : n₁ = 0 := by omega
    have hn2 : n₂ = 0 := by omega
    subst hp hn1 hn2
    have hs0 : s = 0 := by
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at hbal
      exact hbal
    subst hs0
    simp [greedyBalancedList]
  | succ m ih =>
    intro p n₁ n₂ s hm hbal hlo hhi
    have hcases : (p = 0 ∧ n₁ = 0 ∧ n₂ = 0) → False := by omega
    -- Unfold `greedyBalancedList` according to the sign of `s`.
    by_cases hs : 0 ≤ s
    · -- Since `s ≥ 0` and `s + p * h = n₁ * a₁ + n₂ * a₂`, at least one of `n₁, n₂` is positive.
      have hneg_pos : 0 < n₁ + n₂ := by
        by_contra h0
        have hn1 : n₁ = 0 := by omega
        have hn2 : n₂ = 0 := by omega
        have hp_pos : 1 ≤ p := by omega
        have hh_pos : 1 ≤ h := by omega
        nlinarith
      cases n₁ with
      | succ n₁' =>
        have hdef : greedyBalancedList h a₁ a₂ p (n₁' + 1) n₂ s =
            -(a₁ : ℤ) :: greedyBalancedList h a₁ a₂ p n₁' n₂ (s - a₁) := by
          cases p <;> simp [greedyBalancedList, hs]
        have hih := ih p n₁' n₂ (s - a₁) (by omega)
          (by push_cast at hbal ⊢; linarith) (by omega) (by omega)
        dsimp only at hih ⊢
        rw [hdef]
        have hne : -(a₁ : ℤ) ≠ (h : ℤ) := by omega
        have hlt0 : -(a₁ : ℤ) < 0 := by omega
        have ha1_ne : a₁ ≠ 0 := by omega
        refine ⟨by simp [hih.1], by simp [hih.2.1]; ring,
          by rw [List.count_cons, beq_eq_false_iff_ne.mpr hne]; simpa using hih.2.2.1,
          fun t ht => ?_, fun x hx => ?_,
          by simp [ha1_ne, hih.2.2.2.2.2.1],
          by simp only [List.filter_cons, decide_eq_true hlt0, ↓reduceIte, List.map_cons,
              List.sum_cons, Int.natAbs_neg, Int.natAbs_natCast, hih.2.2.2.2.2.2]; ring⟩
        · cases t with
          | zero => simp; omega
          | succ t' =>
            simp only [List.take_succ_cons, List.sum_cons]
            have h1 : s + (-(a₁ : ℤ) +
                ((greedyBalancedList h a₁ a₂ p n₁' n₂ (s - a₁)).take t').sum) =
                (s - a₁) + ((greedyBalancedList h a₁ a₂ p n₁' n₂ (s - a₁)).take t').sum := by ring
            rw [h1]
            exact hih.2.2.2.1 t' (by simp at ht; omega)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inr (Or.inl rfl)
          · exact hih.2.2.2.2.1 x hx'
      | zero =>
        cases n₂ with
        | zero => omega
        | succ n₂' =>
          have hdef : greedyBalancedList h a₁ a₂ p 0 (n₂' + 1) s =
              -(a₂ : ℤ) :: greedyBalancedList h a₁ a₂ p 0 n₂' (s - a₂) := by
            cases p <;> simp [greedyBalancedList, hs]
          have hih := ih p 0 n₂' (s - a₂) (by omega)
            (by push_cast at hbal ⊢; linarith) (by omega) (by omega)
          dsimp only at hih ⊢
          rw [hdef]
          have hne : -(a₂ : ℤ) ≠ (h : ℤ) := by omega
          have hlt0 : -(a₂ : ℤ) < 0 := by omega
          have ha2_ne : a₂ ≠ 0 := by omega
          refine ⟨by simp [hih.1], by simp [hih.2.1]; ring,
            by rw [List.count_cons, beq_eq_false_iff_ne.mpr hne]; simpa using hih.2.2.1,
            fun t ht => ?_, fun x hx => ?_,
            by simp [ha2_ne, hih.2.2.2.2.2.1],
            by simp only [List.filter_cons, decide_eq_true hlt0, ↓reduceIte, List.map_cons,
                List.sum_cons, Int.natAbs_neg, Int.natAbs_natCast, hih.2.2.2.2.2.2]; ring⟩
          · cases t with
            | zero => simp; omega
            | succ t' =>
              simp only [List.take_succ_cons, List.sum_cons]
              have h1 : s + (-(a₂ : ℤ) +
                  ((greedyBalancedList h a₁ a₂ p 0 n₂' (s - a₂)).take t').sum) =
                  (s - a₂) + ((greedyBalancedList h a₁ a₂ p 0 n₂' (s - a₂)).take t').sum := by ring
              rw [h1]
              exact hih.2.2.2.1 t' (by simp at ht; omega)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr (Or.inr rfl)
            · exact hih.2.2.2.2.1 x hx'
    · -- `s < 0`: then `p` must be positive!
      have hp_pos : 0 < p := by
        by_contra h0
        have hp0 : p = 0 := by omega
        subst hp0
        simp only [Nat.cast_zero, zero_mul, add_zero] at hbal
        have h1 : (0 : ℤ) ≤ (n₁ : ℤ) * a₁ := by positivity
        have h2 : (0 : ℤ) ≤ (n₂ : ℤ) * a₂ := by positivity
        linarith
      cases p with
      | zero => omega
      | succ p' =>
        have hdef : greedyBalancedList h a₁ a₂ (p' + 1) n₁ n₂ s =
            (h : ℤ) :: greedyBalancedList h a₁ a₂ p' n₁ n₂ (s + h) := by
          conv_lhs => unfold greedyBalancedList
          simp [hs]
        have hih := ih p' n₁ n₂ (s + h) (by omega)
          (by push_cast at hbal ⊢; linarith) (by omega) (by omega)
        dsimp only at hih ⊢
        rw [hdef]
        have hge0 : (0 : ℤ) ≤ (h : ℤ) := by omega
        have hnotlt : ¬ ((h : ℤ) < 0) := by omega
        refine ⟨by simp [hih.1], by simp [hih.2.1],
          by rw [List.count_cons, beq_self_eq_true]; simpa using hih.2.2.1,
          fun t ht => ?_, fun x hx => ?_,
          by simp [hge0, hih.2.2.2.2.2.1],
          by simp [hnotlt, hih.2.2.2.2.2.2]⟩
        · cases t with
          | zero => simp; omega
          | succ t' =>
            simp only [List.take_succ_cons, List.sum_cons]
            have h1 : s + ((h : ℤ) +
                ((greedyBalancedList h a₁ a₂ p' n₁ n₂ (s + h)).take t').sum) =
                (s + h) + ((greedyBalancedList h a₁ a₂ p' n₁ n₂ (s + h)).take t').sum := by ring
            rw [h1]
            exact hih.2.2.2.1 t' (by simp at ht; omega)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact hih.2.2.2.2.1 x hx'

/-- Existence of the balanced `h`-unbiased word `w : Fin d → ℤ` of Lemma 4.7
(`app_low_depth_lb.tex:61-74`). -/
theorem exists_balanced_unbiased_word {h d k : ℕ} (hh : 100 < h) (hk1 : 1 ≤ k)
    (hd30 : d ≤ 30 * k) (h2k : 2 * k ≤ d) :
    ∃ w : Fin d → ℤ,
      IsUnbiased w h ∧
      ∑ i : Fin d, w i = 0 ∧
      (∀ i : Fin d, 0 ≤ w i → w i = (h : ℤ)) ∧
      (Finset.univ.filter fun i : Fin d => 0 ≤ w i).card = k ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => w i < 0), 2 ^ (w i).natAbs =
        ((d - k) - (h * k) % (d - k)) * 2 ^ ((h * k) / (d - k)) +
          ((h * k) % (d - k)) * 2 ^ ((h * k) / (d - k) + 1) := by
  set a₁ := (h * k) / (d - k)
  set k₂ := (h * k) % (d - k)
  set k₁ := (d - k) - k₂
  have hdk_pos : 0 < d - k := by omega
  have hdiv_mod : (d - k) * a₁ + k₂ = h * k := Nat.div_add_mod (h * k) (d - k)
  have hk₂_lt : k₂ < d - k := Nat.mod_lt (h * k) hdk_pos
  have ha₁_ge3 : 3 ≤ a₁ := by
    have hdk29 : d - k ≤ 29 * k := by omega
    have h1 : 3 * (d - k) ≤ h * k := by nlinarith
    exact (Nat.le_div_iff_mul_le hdk_pos).mpr h1
  have ha₁_le_h : a₁ ≤ h := by
    have h1 : h * k ≤ (d - k) * h := by
      rw [mul_comm h k]; exact Nat.mul_le_mul_right h (by omega)
    exact (Nat.div_le_iff_le_mul_add_pred hdk_pos).mpr (by omega)
  -- Define `a₂ = min (a₁ + 1) h`: when `k₂ > 0`, `a₁ < h` so `a₂ = a₁ + 1 ≤ h`.
  set a₂ := min (a₁ + 1) h
  have ha₂_eq : k₂ ≠ 0 → a₂ = a₁ + 1 := fun hk2 => by
    have hlt : a₁ < h := by
      by_contra hge
      have heq : a₁ = h := by omega
      have hdm : (d - k) * h + k₂ = h * k := by rwa [heq] at hdiv_mod
      have hge2 : h * k ≤ (d - k) * h := by
        rw [mul_comm h k]; exact Nat.mul_le_mul_right h (by omega)
      have hk2_pos : 1 ≤ k₂ := Nat.pos_of_ne_zero hk2
      omega
    omega
  have hbal : (0 : ℤ) + (k : ℤ) * h - (k₁ : ℤ) * a₁ - (k₂ : ℤ) * a₂ = 0 := by
    by_cases hk2 : k₂ = 0
    · simp only [hk2, Nat.cast_zero, zero_mul, sub_zero, zero_add]
      have hk1_eq : k₁ = d - k := by omega
      rw [hk1_eq]
      have hnat : k * h = (d - k) * a₁ := by nlinarith
      have hZ : (k : ℤ) * h = ((d - k : ℕ) : ℤ) * a₁ := by exact_mod_cast hnat
      linarith
    · rw [ha₂_eq hk2]
      have hnat : k * h = k₁ * a₁ + k₂ * (a₁ + 1) := by
        have h1 : k₁ + k₂ = d - k := by omega
        calc k * h = h * k := Nat.mul_comm k h
          _ = (d - k) * a₁ + k₂ := hdiv_mod.symm
          _ = (k₁ + k₂) * a₁ + k₂ := by rw [h1]
          _ = k₁ * a₁ + k₂ * (a₁ + 1) := by ring
      have hZ : (k : ℤ) * h = (k₁ : ℤ) * a₁ + (k₂ : ℤ) * (a₁ + 1 : ℕ) := by exact_mod_cast hnat
      push_cast at hZ ⊢
      linarith
  have hspec := greedyBalancedList_spec (by omega : 1 ≤ a₁) ha₁_le_h
    (by omega : 1 ≤ a₂) (min_le_right _ _) d k k₁ k₂ 0 (by omega) hbal (by omega) (by omega)
  dsimp only at hspec
  set L := greedyBalancedList h a₁ a₂ k k₁ k₂ 0 with hL_def
  let w : Fin d → ℤ := fun i => L.get (i.cast hspec.1.symm)
  have hofFn : List.ofFn w = L := by
    exact List.ext_get (by simp [hspec.1]) fun i hi₁ hi₂ => by simp [w]
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsUnbiased w h`.
    intro t ht
    have hsum_take : (∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < t), w i) =
        (L.take t).sum := by
      have h1 : (L.take t).sum = ((List.finRange d).take t |>.map w).sum := by
        rw [← hofFn, List.ofFn_eq_map, ← List.map_take]
      rw [h1]
      have hnd : ((List.finRange d).take t).Nodup := (List.nodup_finRange d).take
      rw [← List.sum_toFinset _ hnd]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have hidx : (i : ℕ) < ((List.finRange d).take t).length := by
          rw [List.length_take, List.length_finRange]; omega
        have hget : ((List.finRange d).take t)[(i : ℕ)]'hidx = i := by
          rw [List.getElem_take, List.getElem_finRange]
          exact Fin.ext rfl
        rw [← hget]
        exact List.getElem_mem hidx
      · intro hi
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hi
        have hlen : idx < t := by
          have := List.length_take_le t (List.finRange d)
          omega
        have hget : (List.finRange d)[idx]'(by simp; omega) = ⟨idx, by omega⟩ :=
          List.getElem_finRange _
        rw [List.getElem_take, hget] at heq
        rw [← heq]
        exact hlen
    change (∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < t), w i).natAbs ≤ h
    rw [hsum_take]
    simpa using hspec.2.2.2.1 t (by omega)
  · -- `∑ i, w i = 0`.
    have hsum : ∑ i : Fin d, w i = L.sum := by
      rw [← hofFn, List.sum_ofFn]
    rw [hsum, hspec.2.1, neg_zero]
  · -- Positive entries equal `h`.
    intro i hi
    have hmem : w i ∈ L := List.get_mem L _
    rcases hspec.2.2.2.2.1 (w i) hmem with heq | heq | heq
    · exact heq
    · omega
    · omega
  · -- Number of nonnegative entries is `k`.
    have hcard : (Finset.univ.filter fun i : Fin d => 0 ≤ w i).card =
        (L.filter fun x => decide (0 ≤ x)).length := by
      rw [← hofFn, List.ofFn_eq_map, List.filter_map, List.length_map]
      have hnd : (List.finRange d).Nodup := List.nodup_finRange d
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext i
      simp
    rw [hcard, hspec.2.2.2.2.2.1]
  · -- Sum of `2^|w i|` over negative entries.
    have hsum_neg :
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => w i < 0), 2 ^ (w i).natAbs =
          ((L.filter fun x => decide (x < 0)).map fun x => 2 ^ x.natAbs).sum := by
      rw [← hofFn, List.ofFn_eq_map, List.filter_map, List.map_map]
      have hnd : ((List.finRange d).filter fun i => decide (w i < 0)).Nodup :=
        (List.nodup_finRange d).filter _
      have h1 := List.sum_toFinset (f := fun i : Fin d => 2 ^ (w i).natAbs) hnd
      change _ = (List.map (fun i : Fin d => 2 ^ (w i).natAbs)
        (List.filter (fun i : Fin d => decide (w i < 0)) (List.finRange d))).sum
      rw [← h1]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp
    rw [hsum_neg, hspec.2.2.2.2.2.2]
    by_cases hk2 : k₂ = 0
    · simp [hk2]
    · rw [ha₂_eq hk2]

end GreedyBalancedWord

/-! ### Partial derivatives of balanced word polynomials -/

section BalancedWordDerivatives

/-- For a balanced word `w` (`∑ i, w i = 0`), every choice `x_neg` on the negative blocks matches
a unique choice `x_pos` on the positive blocks such that the full choice `x` has `wordRest w x =
some 0`. Differentiating `wordPolyAllSinks K w` by the `k` positive variables of `x_pos` yields
the negative monomial `∏_{w i < 0} X ⟨i, x_neg i⟩`. -/
private theorem neg_monomial_mem_pderivSet_wordPoly {d k : ℕ} {w : Fin d → ℤ}
    (hbal : ∑ i : Fin d, w i = 0)
    (hk : (Finset.univ.filter fun i : Fin d => 0 ≤ w i).card = k)
    (e : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    (x_neg : (i : Fin d) → w i < 0 → Fin (2 ^ (w i).natAbs)) :
    (∏ i : { i : Fin d // w i < 0 },
        (X (e ⟨i.1, x_neg i.1 i.2⟩) : MvPolynomial (Fin (Fintype.card (WordVar w))) K)) ∈
      pderivSet k (rename e (wordPolyAllSinks K w)) := by
  classical
  -- Total positive and negative bit-lengths are equal since `∑ w = 0`.
  have hlen_eq : wordStringLen (fun a => 0 ≤ a) (wordSeq w) d =
      wordStringLen (fun a => a < 0) (wordSeq w) d := by
    have hsub : ((wordStringLen (fun a => 0 ≤ a) (wordSeq w) d : ℤ) -
        (wordStringLen (fun a => a < 0) (wordSeq w) d : ℤ)) = wordPrefixSum (wordSeq w) d := by
      -- Prove inductively for all `m : ℕ`.
      suffices ∀ m, ((wordStringLen (fun a => 0 ≤ a) (wordSeq w) m : ℤ) -
          (wordStringLen (fun a => a < 0) (wordSeq w) m : ℤ)) = wordPrefixSum (wordSeq w) m from
        this d
      intro m
      induction m with
      | zero => simp [wordStringLen, wordPrefixSum]
      | succ m ih =>
        simp only [wordStringLen, wordPrefixSum, Finset.sum_range_succ, Nat.cast_add] at ih ⊢
        by_cases h : 0 ≤ wordSeq w m
        · have hnot : ¬ (wordSeq w m < 0) := by omega
          simp only [h, hnot, ↓reduceIte, Int.natAbs_of_nonneg h, Nat.cast_zero, add_zero]
          linarith
        · have hlt : wordSeq w m < 0 := by omega
          have habs : ((wordSeq w m).natAbs : ℤ) = -wordSeq w m := by omega
          simp only [h, hlt, ↓reduceIte, habs, Nat.cast_zero, add_zero]
          linarith
    have hpref : wordPrefixSum (wordSeq w) d = ∑ i : Fin d, w i := by
      rw [wordPrefixSum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => wordSeq_val w i
    rw [hpref, hbal] at hsub
    omega
  -- Compute the negative bitstring value `V` from `x_neg` (independently of positive digits).
  let negDigits : ℕ → ℕ := fun j =>
    if h1 : j < d then
      if h2 : w ⟨j, h1⟩ < 0 then (x_neg ⟨j, h1⟩ h2).val else 0
    else 0
  let V : ℕ := wordStringVal (fun a => a < 0) (wordSeq w) negDigits d
  have hV_lt : V < 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) d := by
    suffices ∀ m, wordStringVal (fun a => a < 0) (wordSeq w) negDigits m <
        2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m from this d
    intro m
    induction m with
    | zero => simp [wordStringVal, wordStringLen]
    | succ m ih =>
      have hval_s : wordStringVal (fun a => a < 0) (wordSeq w) negDigits (m + 1) =
          wordStringVal (fun a => a < 0) (wordSeq w) negDigits m +
            if wordSeq w m < 0 then
              2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * negDigits m
            else 0 := Finset.sum_range_succ _ m
      have hlen_s : wordStringLen (fun a => a < 0) (wordSeq w) (m + 1) =
          wordStringLen (fun a => a < 0) (wordSeq w) m +
            if wordSeq w m < 0 then (wordSeq w m).natAbs else 0 := Finset.sum_range_succ _ m
      rw [hval_s, hlen_s]
      split_ifs with h
      · rw [pow_add]
        have hdig : negDigits m < 2 ^ (wordSeq w m).natAbs := by
          dsimp only [negDigits]
          by_cases hm : m < d
          · rw [dite_eq_left hm]
            have hwm : w ⟨m, hm⟩ < 0 := by simpa [wordSeq, hm] using h
            rw [dite_eq_left hwm]
            simp [wordSeq, hm]
          · simp [wordSeq, hm] at h
        calc wordStringVal (fun a => a < 0) (wordSeq w) negDigits m +
              2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * negDigits m
            < 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m +
              2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * negDigits m :=
              Nat.add_lt_add_right ih _
          _ = 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * (negDigits m + 1) := by ring
          _ ≤ 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * 2 ^ (wordSeq w m).natAbs :=
              Nat.mul_le_mul_left _ hdig
      · simpa using ih
  -- Extract the unique positive digit choice `x_pos` whose positive bitstring equals `V`.
  let x₀ : WordChoice w := fun i =>
    if h : w i < 0 then x_neg i h
    else
      ⟨(V / 2 ^ wordStringLen (fun a => 0 ≤ a) (wordSeq w) i.1) % 2 ^ (w i).natAbs,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  -- Helper: `wordStringVal` on positive blocks of `x₀` reconstructs `V % 2^(len m)`.
  have hx₀_pos : ∀ m ≤ d,
      wordStringVal (fun a => 0 ≤ a) (wordSeq w) x₀.digits m =
        V % 2 ^ wordStringLen (fun a => 0 ≤ a) (wordSeq w) m := by
    intro m hm
    induction m with
    | zero => simp [wordStringVal, wordStringLen, Nat.mod_one]
    | succ m ih =>
      have hval_s : wordStringVal (fun a => 0 ≤ a) (wordSeq w) x₀.digits (m + 1) =
          wordStringVal (fun a => 0 ≤ a) (wordSeq w) x₀.digits m +
            if 0 ≤ wordSeq w m then
              2 ^ wordStringLen (fun a => 0 ≤ a) (wordSeq w) m * x₀.digits m
            else 0 := Finset.sum_range_succ _ m
      have hlen_s : wordStringLen (fun a => 0 ≤ a) (wordSeq w) (m + 1) =
          wordStringLen (fun a => 0 ≤ a) (wordSeq w) m +
            if 0 ≤ wordSeq w m then (wordSeq w m).natAbs else 0 := Finset.sum_range_succ _ m
      rw [hval_s, hlen_s]
      split_ifs with h
      · have hm' : m < d := by omega
        have hwm : 0 ≤ w ⟨m, hm'⟩ := by simpa [wordSeq, hm'] using h
        have hnot : ¬ (w ⟨m, hm'⟩ < 0) := by omega
        have hdig : x₀.digits m =
            (V / 2 ^ wordStringLen (fun a => 0 ≤ a) (wordSeq w) m) % 2 ^ (wordSeq w m).natAbs := by
          have hv := WordChoice.digits_val x₀ ⟨m, hm'⟩
          simpa [x₀, hnot, wordSeq, hm'] using hv
        rw [ih (by omega), hdig, pow_add, Nat.mod_mul]
      · simpa using ih (by omega)
  have hx₀_neg : ∀ m ≤ d,
      wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits m =
        wordStringVal (fun a => a < 0) (wordSeq w) negDigits m := by
    intro m hm
    induction m with
    | zero => simp [wordStringVal]
    | succ m ih =>
      have hval_1 : wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits (m + 1) =
          wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits m +
            if wordSeq w m < 0 then
              2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * x₀.digits m
            else 0 := Finset.sum_range_succ _ m
      have hval_2 : wordStringVal (fun a => a < 0) (wordSeq w) negDigits (m + 1) =
          wordStringVal (fun a => a < 0) (wordSeq w) negDigits m +
            if wordSeq w m < 0 then
              2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * negDigits m
            else 0 := Finset.sum_range_succ _ m
      rw [hval_1, hval_2]
      split_ifs with h
      · have hm' : m < d := by omega
        have hwm : w ⟨m, hm'⟩ < 0 := by simpa [wordSeq, hm'] using h
        have hdig : x₀.digits m = negDigits m := by
          have hv := WordChoice.digits_val x₀ ⟨m, hm'⟩
          simp [hv, x₀, negDigits, hm', hwm]
        rw [ih (by omega), hdig]
      · exact congrArg (· + 0) (ih (by omega))
  have hx₀_rest : (wordRest w x₀).isSome = true := by
    have hP : wordStringVal (fun a => 0 ≤ a) (wordSeq w) x₀.digits d = V := by
      rw [hx₀_pos d le_rfl, hlen_eq, Nat.mod_eq_of_lt hV_lt]
    have hN : wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits d = V :=
      hx₀_neg d le_rfl
    unfold wordRest wordRestAt prefixRest
    rw [hlen_eq, hP, hN]
    simp [Nat.mod_eq_of_lt hV_lt]
  -- Also note: any `x : WordChoice w` agreeing with `x₀` on all positive blocks AND having
  -- `(wordRest w x).isSome = true` MUST equal `x₀`!
  have hx_uniq : ∀ x : WordChoice w,
      (∀ i : Fin d, 0 ≤ w i → x i = x₀ i) →
      (wordRest w x).isSome = true → x = x₀ := by
    intro x hpos hsome
    have hP_eq : wordStringVal (fun a => 0 ≤ a) (wordSeq w) x.digits d = V := by
      have h1 : ∀ m ≤ d,
          wordStringVal (fun a => 0 ≤ a) (wordSeq w) x.digits m =
            wordStringVal (fun a => 0 ≤ a) (wordSeq w) x₀.digits m := by
        intro m hm
        induction m with
        | zero => simp [wordStringVal]
        | succ m ih =>
          have hval_1 : wordStringVal (fun a => 0 ≤ a) (wordSeq w) x.digits (m + 1) =
              wordStringVal (fun a => 0 ≤ a) (wordSeq w) x.digits m +
                if 0 ≤ wordSeq w m then
                  2 ^ wordStringLen (fun a => 0 ≤ a) (wordSeq w) m * x.digits m
                else 0 := Finset.sum_range_succ _ m
          have hval_2 : wordStringVal (fun a => 0 ≤ a) (wordSeq w) x₀.digits (m + 1) =
              wordStringVal (fun a => 0 ≤ a) (wordSeq w) x₀.digits m +
                if 0 ≤ wordSeq w m then
                  2 ^ wordStringLen (fun a => 0 ≤ a) (wordSeq w) m * x₀.digits m
                else 0 := Finset.sum_range_succ _ m
          rw [hval_1, hval_2]
          split_ifs with h
          · have hm' : m < d := by omega
            have hwm : 0 ≤ w ⟨m, hm'⟩ := by simpa [wordSeq, hm'] using h
            have hdig : x.digits m = x₀.digits m := by
              rw [WordChoice.digits_val x ⟨m, hm'⟩, WordChoice.digits_val x₀ ⟨m, hm'⟩,
                hpos ⟨m, hm'⟩ hwm]
            rw [ih (by omega), hdig]
          · exact congrArg (· + 0) (ih (by omega))
      rw [h1 d le_rfl, hx₀_pos d le_rfl, hlen_eq, Nat.mod_eq_of_lt hV_lt]
    -- From `hsome` and `hlen_eq`, `wordStringVal (< 0) x d = V`.
    have hN_eq : wordStringVal (fun a => a < 0) (wordSeq w) x.digits d = V := by
      unfold wordRest wordRestAt prefixRest at hsome
      rw [hlen_eq, hP_eq] at hsome
      simp only [le_refl, ↓reduceIte] at hsome
      split_ifs at hsome with hmod
      · rw [Nat.mod_eq_of_lt hV_lt] at hmod
        exact hmod.symm
      · simp at hsome
    -- Helper: `wordStringVal (< 0) f m < 2 ^ wordStringLen (< 0) m` whenever digits are bounded.
    have hlt_bound : ∀ (f : ℕ → ℕ), (∀ r, wordSeq w r < 0 → f r < 2 ^ (wordSeq w r).natAbs) →
        ∀ m, wordStringVal (fun a => a < 0) (wordSeq w) f m <
          2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m := by
      intro f hf m
      induction m with
      | zero => simp [wordStringVal, wordStringLen]
      | succ m ih =>
        have hval_s : wordStringVal (fun a => a < 0) (wordSeq w) f (m + 1) =
            wordStringVal (fun a => a < 0) (wordSeq w) f m +
              if wordSeq w m < 0 then
                2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * f m
              else 0 := Finset.sum_range_succ _ m
        have hlen_s : wordStringLen (fun a => a < 0) (wordSeq w) (m + 1) =
            wordStringLen (fun a => a < 0) (wordSeq w) m +
              if wordSeq w m < 0 then (wordSeq w m).natAbs else 0 := Finset.sum_range_succ _ m
        rw [hval_s, hlen_s]
        split_ifs with h
        · rw [pow_add]
          calc _ < 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m +
                2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * f m :=
                Nat.add_lt_add_right ih _
            _ = 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * (f m + 1) := by ring
            _ ≤ 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m *
                2 ^ (wordSeq w m).natAbs := Nat.mul_le_mul_left _ (hf m h)
        · simpa using ih
    -- Recover each negative digit by induction from `m = d` down to `0` (unique base expansion).
    have hneg_eq : ∀ m ≤ d,
        wordStringVal (fun a => a < 0) (wordSeq w) x.digits m =
          wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits m →
        ∀ j : Fin d, (j : ℕ) < m → w j < 0 → x j = x₀ j := by
      intro m hm
      induction m with
      | zero => intro _ j hj; omega
      | succ m ih =>
        intro hval j hj hlt
        have hval_x : wordStringVal (fun a => a < 0) (wordSeq w) x.digits (m + 1) =
            wordStringVal (fun a => a < 0) (wordSeq w) x.digits m +
              if wordSeq w m < 0 then
                2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * x.digits m
              else 0 := Finset.sum_range_succ _ m
        have hval_x0 : wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits (m + 1) =
            wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits m +
              if wordSeq w m < 0 then
                2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m * x₀.digits m
              else 0 := Finset.sum_range_succ _ m
        rw [hval_x, hval_x0] at hval
        split_ifs at hval with h
        · have hm' : m < d := by omega
          have hlt1 : wordStringVal (fun a => a < 0) (wordSeq w) x.digits m <
              2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m :=
            hlt_bound x.digits (fun r _ => x.digits_lt r) m
          have hlt2 : wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits m <
              2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m :=
            hlt_bound x₀.digits (fun r _ => x₀.digits_lt r) m
          have hmod_eq : wordStringVal (fun a => a < 0) (wordSeq w) x.digits m =
              wordStringVal (fun a => a < 0) (wordSeq w) x₀.digits m := by
            have := congrArg (· % 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m) hval
            rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
          have hdig_eq : x.digits m = x₀.digits m := by
            have := congrArg (· / 2 ^ wordStringLen (fun a => a < 0) (wordSeq w) m) hval
            rwa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, zero_add, zero_add] at this
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
          · exact ih (by omega) hmod_eq j hjlt hlt
          · have hjeq' : j = ⟨m, hm'⟩ := Fin.ext hjeq
            subst hjeq'
            have hdx := WordChoice.digits_val x ⟨m, hm'⟩
            have hdx0 := WordChoice.digits_val x₀ ⟨m, hm'⟩
            dsimp only at hdx hdx0
            rw [hdx, hdx0] at hdig_eq
            exact Fin.ext hdig_eq
        · simp only [add_zero] at hval
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
          · exact ih (by omega) hval j hjlt hlt
          · have hm' : m < d := by omega
            have hjeq' : j = ⟨m, hm'⟩ := Fin.ext hjeq
            subst hjeq'
            have hge : 0 ≤ w ⟨m, hm'⟩ := by simpa [wordSeq, hm'] using h
            exact absurd hlt (not_lt.mpr hge)
    funext i
    by_cases hi : 0 ≤ w i
    · exact hpos i hi
    · exact hneg_eq d le_rfl (by rw [hN_eq, hx₀_neg d le_rfl]) i i.isLt (by omega)
  -- Now differentiate `rename e (wordPolyAllSinks K w)` along the multiset of `k` positive vars.
  let PosI : Finset (Fin d) := Finset.univ.filter fun i : Fin d => 0 ≤ w i
  let M : Multiset (WordVar w) := PosI.val.map fun i => ⟨i, x₀ i⟩
  rw [mem_pderivSet_iff]
  refine ⟨M.map e, ?_, ?_⟩
  · rw [Multiset.card_map, Multiset.card_map, ← Finset.card_def]
    exact hk
  rw [pderivMultiset_rename e.injective, wordPolyAllSinks, map_sum, map_sum]
  -- Evaluate `pderivMultiset M` on each summand `x : WordChoice w`.
  have hderiv_mono : ∀ x : WordChoice w,
      pderivMultiset M (∏ i : Fin d, (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K)) =
        if ∀ i ∈ PosI, x i = x₀ i then
          ∏ i ∈ PosIᶜ, (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K)
        else 0 := by
    intro x
    suffices ∀ S : Finset (Fin d),
        pderivMultiset (S.val.map fun i => ⟨i, x₀ i⟩)
          (∏ i : Fin d, (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K)) =
        if ∀ i ∈ S, x i = x₀ i then ∏ i ∈ Sᶜ, (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K) else 0
      from this PosI
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hval : (insert a S).val.map (fun i => (⟨i, x₀ i⟩ : WordVar w)) =
          ⟨a, x₀ a⟩ ::ₘ S.val.map (fun i => ⟨i, x₀ i⟩) := by
        rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons]
      rw [hval, pderivMultiset_cons_apply, ih]
      split_ifs with h1 h2 h3
      · have haSc : a ∈ Sᶜ := Finset.mem_compl.mpr ha
        have hxa : x a = x₀ a := h2 a (Finset.mem_insert_self a S)
        rw [← Finset.prod_erase_mul Sᶜ _ haSc, pderiv_mul, hxa, pderiv_X_self, mul_one,
          pderiv_eq_zero_of_notMem_vars, zero_mul, zero_add]
        · congr 1
          ext u
          simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, not_or]
        · intro hmem
          have hm := vars_prod (s := Sᶜ.erase a)
            (fun i => (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K)) hmem
          rw [Finset.mem_biUnion] at hm
          obtain ⟨u, hu, hvu⟩ := hm
          rw [vars_X, Finset.mem_singleton] at hvu
          exact (Finset.mem_erase.mp hu).1 (congrArg Sigma.fst hvu.symm)
      · have hne : x a ≠ x₀ a := by
          intro heq
          apply h2
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact heq
          · exact h1 i hiS
        rw [pderiv_eq_zero_of_notMem_vars]
        intro hmem
        have hm := vars_prod (s := Sᶜ)
          (fun i => (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K)) hmem
        rw [Finset.mem_biUnion] at hm
        obtain ⟨u, hu, hvu⟩ := hm
        rw [vars_X, Finset.mem_singleton] at hvu
        have hua : u = a := congrArg Sigma.fst hvu.symm
        subst hua
        have hβ : x u = x₀ u := by
          have := (Sigma.mk.inj_iff.mp hvu.symm).2
          exact eq_of_heq this
        exact hne hβ
      · exfalso
        exact h1 fun i hi => h3 i (Finset.mem_insert_of_mem hi)
      · rw [map_zero]
  rw [Finset.sum_eq_single x₀]
  · simp only [hx₀_rest, ↓reduceIte, hderiv_mono x₀, implies_true, map_prod, rename_X]
    have hcompl : PosIᶜ = Finset.univ.filter (fun i : Fin d => w i < 0) := by
      ext i
      simp only [PosI, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hcompl, Finset.prod_subtype (Finset.univ.filter fun i : Fin d => w i < 0)
      (p := fun i : Fin d => w i < 0) (fun i => by simp)
      (fun i => (X (e ⟨i, x₀ i⟩) : MvPolynomial _ K))]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    simp [x₀, i.2]
  · intro x _ hxne
    split_ifs with hrest
    · rw [hderiv_mono x]
      split_ifs with hpos
      · exfalso
        exact hxne (hx_uniq x (fun i hi => hpos i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
          hrest)
      · rw [map_zero]
    · rw [map_zero, map_zero]
  · simp

end BalancedWordDerivatives

/-! ### Lemma 4.7: `P_w` as a hard polynomial for `SP` and `APP` -/

section HardWordPoly

/-- Helper: for `0 ≤ x ≤ 2/3`, `-(3 * x) ≤ Real.log (1 - x)`. -/
private theorem neg_three_mul_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx23 : x ≤ 2 / 3) :
    -(3 * x) ≤ Real.log (1 - x) := by
  have h1x_pos : (0 : ℝ) < 1 - x := by linarith
  have hlog_inv : Real.log (1 / (1 - x)) ≤ 3 * x := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - x) by positivity)
    have h2 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [h1x_pos.ne']; ring
    have h3 : x / (1 - x) ≤ 3 * x := by
      rw [div_le_iff₀ h1x_pos]
      nlinarith
    linarith
  have : Real.log (1 / (1 - x)) = -Real.log (1 - x) := by
    rw [one_div, Real.log_inv]
  linarith

/-- **Lemma 4.7 (`P_w` as a hard polynomial)** (`lem:hard-poly`, `sec_low_depth_lb.tex:232-239`,
`app_low_depth_lb.tex:59-110`): for `h > 100`, `1 ≤ k`, `d ≤ 30 * k`, `2 * k ≤ d`, there exists
an `h`-unbiased balanced word `w : Fin d → ℤ` (`∑ i, w i = 0`) such that, letting
`N = Fintype.card (WordVar w)`, `n₀ = ∑_{w i < 0} 2^|w i|`, `ℓ = ⌊N * d / n₀⌋`, and for any
variable numbering `e : WordVar w ≃ Fin N`:
1. `k * 2^h ≤ N ≤ d * 2^h`, `2 * d ≤ n₀`, `3 * n₀ ≤ 2 * N`, and
   `n₀ ≤ 2 * (d - k) * (N / k)^{k / (d - k)}`;
2. `APP_{k, n₀}(rename e (wordPolyAllSinks K w)) ≥ 180^(-d) * M(N, k)`;
3. `SP_{k, ℓ}(rename e (wordPolyAllSinks K w)) ≥ 4860^(-d) * M(N, k) * M(N, ℓ)`. -/
theorem wordPoly_hard_sp_app {h d k : ℕ} (hh : 100 < h) (hk1 : 1 ≤ k)
    (hd30 : d ≤ 30 * k) (h2k : 2 * k ≤ d) :
    ∃ (w : Fin d → ℤ) (n₀ : ℕ),
      IsUnbiased w h ∧
      ∑ i : Fin d, w i = 0 ∧
      let N := Fintype.card (WordVar w)
      k * 2 ^ h ≤ N ∧ N ≤ d * 2 ^ h ∧
      2 * d ≤ n₀ ∧ 3 * n₀ ≤ 2 * N ∧
      (n₀ : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) *
        ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) ∧
      ∀ e : WordVar w ≃ Fin N,
        ((180 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ) ≤
          (affineProjPartialDim k n₀ (rename e (wordPolyAllSinks K w)) : ℝ) ∧
        ((4860 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ) *
          (monomialCount N ⌊(N : ℝ) * (d : ℝ) / (n₀ : ℝ)⌋.toNat : ℝ) ≤
          (shiftedPartialDim k ⌊(N : ℝ) * (d : ℝ) / (n₀ : ℝ)⌋.toNat
            (rename e (wordPolyAllSinks K w)) : ℝ) := by
  classical
  obtain ⟨w, hunb, hbal, hpos_val, hpos_card, hneg_sum⟩ :=
    exists_balanced_unbiased_word hh hk1 hd30 h2k
  set N := Fintype.card (WordVar w)
  let PosI : Finset (Fin d) := Finset.univ.filter fun i : Fin d => 0 ≤ w i
  let NegI : Finset (Fin d) := Finset.univ.filter fun i : Fin d => w i < 0
  set n₀ := ∑ i ∈ NegI, 2 ^ (w i).natAbs
  have hNeg_compl : NegI = PosIᶜ := by
    ext i; simp only [NegI, PosI, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le]
  have hN_eq : N = ∑ i : Fin d, 2 ^ (w i).natAbs := by
    simp [N, Fintype.card_sigma]
  have hPos_sum : ∑ i ∈ PosI, 2 ^ (w i).natAbs = k * 2 ^ h := by
    have h1 : ∑ i ∈ PosI, 2 ^ (w i).natAbs = ∑ _i ∈ PosI, 2 ^ h := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hpos_val i (Finset.mem_filter.mp hi).2, Int.natAbs_natCast]
    rw [h1, Finset.sum_const, smul_eq_mul, hpos_card]
  have hN_split : N = k * 2 ^ h + n₀ := by
    rw [hN_eq, ← Finset.sum_add_sum_compl PosI, hPos_sum, ← hNeg_compl]
  -- Parameter bounds on `n₀` and `N`.
  set a₁ := (h * k) / (d - k)
  set k₂ := (h * k) % (d - k)
  set k₁ := (d - k) - k₂
  have hdk_pos : 0 < d - k := by omega
  have hk₂_lt : k₂ < d - k := Nat.mod_lt (h * k) hdk_pos
  have ha₁_ge3 : 3 ≤ a₁ := by
    have hdk29 : d - k ≤ 29 * k := by omega
    exact (Nat.le_div_iff_mul_le hdk_pos).mpr (by nlinarith)
  have ha₁_le_h : a₁ ≤ h := by
    have h1 : h * k ≤ (d - k) * h := by
      rw [mul_comm h k]; exact Nat.mul_le_mul_right h (by omega)
    exact (Nat.div_le_iff_le_mul_add_pred hdk_pos).mpr (by omega)
  have hn₀_eq : n₀ = k₁ * 2 ^ a₁ + k₂ * 2 ^ (a₁ + 1) := hneg_sum
  have hn₀_eq2 : n₀ = (d - k + k₂) * 2 ^ a₁ := by
    rw [hn₀_eq, pow_succ]
    dsimp only [k₁]
    zify [hk₂_lt.le]
    ring
  have hn₀_le_dk2h : n₀ ≤ (d - k) * 2 ^ h := by
    by_cases hk2 : k₂ = 0
    · rw [hn₀_eq2, hk2, add_zero]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ha₁_le_h)
    · have hdiv_mod : (d - k) * a₁ + k₂ = h * k := Nat.div_add_mod (h * k) (d - k)
      have ha₁_lt : a₁ + 1 ≤ h := by
        by_contra hge
        have heq : a₁ = h := by omega
        have hdm : (d - k) * h + k₂ = h * k := by rwa [heq] at hdiv_mod
        have hge2 : h * k ≤ (d - k) * h := by
          rw [mul_comm h k]; exact Nat.mul_le_mul_right h (by omega)
        have hk2_pos : 1 ≤ k₂ := Nat.pos_of_ne_zero hk2
        omega
      calc n₀ = k₁ * 2 ^ a₁ + k₂ * 2 ^ (a₁ + 1) := hn₀_eq
        _ ≤ k₁ * 2 ^ h + k₂ * 2 ^ h :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ha₁_le_h))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ha₁_lt))
        _ = (k₁ + k₂) * 2 ^ h := by ring
        _ = (d - k) * 2 ^ h := by rw [Nat.sub_add_cancel hk₂_lt.le]
  have hN_lo : k * 2 ^ h ≤ N := by omega
  have hN_hi : N ≤ d * 2 ^ h := by
    calc N = k * 2 ^ h + n₀ := hN_split
      _ ≤ k * 2 ^ h + (d - k) * 2 ^ h := Nat.add_le_add_left hn₀_le_dk2h _
      _ = (k + (d - k)) * 2 ^ h := by ring
      _ = d * 2 ^ h := by rw [Nat.add_sub_of_le (by omega)]
  have hn₀_ge_2d : 2 * d ≤ n₀ := by
    have h1 : 8 ≤ 2 ^ a₁ := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right two_pos ha₁_ge3
    calc 2 * d ≤ 4 * (d - k) := by omega
      _ ≤ (d - k + k₂) * 8 := by nlinarith
      _ ≤ (d - k + k₂) * 2 ^ a₁ := Nat.mul_le_mul_left _ h1
      _ = n₀ := hn₀_eq2.symm
  -- Key real inequality: `n₀ ≤ 2 * (d - k) * 2^{h k / (d - k)}` and `3 * n₀ ≤ 2 * N`.
  have ha₁_R : (a₁ : ℝ) ≤ (h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hdk_pos)]
    exact_mod_cast Nat.div_mul_le_self (h * k) (d - k)
  have h2a₁_le : ((2 ^ a₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ha₁_R
  have hn₀_le_2dk : (n₀ : ℝ) ≤
      2 * ((d - k : ℕ) : ℝ) * (2 : ℝ) ^ ((h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ)) := by
    have h1 : (n₀ : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) * ((2 ^ a₁ : ℕ) : ℝ) := by
      have hnat : n₀ ≤ 2 * (d - k) * 2 ^ a₁ := by
        rw [hn₀_eq2]; exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hnat
    exact h1.trans (mul_le_mul_of_nonneg_left h2a₁_le (by positivity))
  have h3n₀_le : 3 * n₀ ≤ 2 * N := by
    suffices h2 : (n₀ : ℝ) ≤ 2 * (k : ℝ) * ((2 ^ h : ℕ) : ℝ) by
      have h2' : (n₀ : ℝ) ≤ ((2 * (k * 2 ^ h) : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
      have hnat : n₀ ≤ 2 * (k * 2 ^ h) := by exact_mod_cast h2'
      omega
    -- `u := (d - k) / k ∈ [1, 29]`: `log u ≤ u - 1 ≤ 29 * (1 - 1 / u) ≤ h * log 2 * (1 - 1 / u)`.
    set u : ℝ := ((d - k : ℕ) : ℝ) / (k : ℝ)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hu_ge1 : (1 : ℝ) ≤ u := by
      rw [one_le_div hk_pos]; exact_mod_cast (show k ≤ d - k by omega)
    have hu_le29 : u ≤ 29 := by
      rw [div_le_iff₀ hk_pos]; exact_mod_cast (show d - k ≤ 29 * k by omega)
    have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_u : Real.log u ≤ (h : ℝ) * Real.log 2 * (1 - 1 / u) := by
      have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have h2 : u - 1 = u * (1 - 1 / u) := by field_simp [show u ≠ 0 by linarith]
      have h1u_nn : 0 ≤ 1 - 1 / u := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hu_ge1
      have h3 : u * (1 - 1 / u) ≤ 29 * (1 - 1 / u) :=
        mul_le_mul_of_nonneg_right hu_le29 h1u_nn
      have h29 : (29 : ℝ) ≤ (h : ℝ) * Real.log 2 := by
        have hhR : (101 : ℝ) ≤ h := by exact_mod_cast hh
        nlinarith
      linarith [mul_le_mul_of_nonneg_right h29 h1u_nn]
    have hu_le_pow : u ≤ (2 : ℝ) ^ ((h : ℝ) * (1 - 1 / u)) := by
      calc u = Real.exp (Real.log u) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((h : ℝ) * Real.log 2 * (1 - 1 / u)) := Real.exp_le_exp.mpr hlog_u
        _ = (2 : ℝ) ^ ((h : ℝ) * (1 - 1 / u)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
    have hexp_eq : (h : ℝ) * (1 - 1 / u) + (h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ) = (h : ℝ) := by
      have hinv : 1 / u = (k : ℝ) / ((d - k : ℕ) : ℝ) := by
        dsimp only [u]; field_simp [hk_pos.ne', (show ((d - k : ℕ) : ℝ) ≠ 0 by positivity)]
      rw [hinv]; ring
    have hdk_mul : ((d - k : ℕ) : ℝ) * (2 : ℝ) ^ ((h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ)) ≤
        (k : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
      have h1 : ((d - k : ℕ) : ℝ) = (k : ℝ) * u := by
        dsimp only [u]; field_simp [hk_pos.ne']
      calc ((d - k : ℕ) : ℝ) * (2 : ℝ) ^ ((h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ))
          = (k : ℝ) * (u * (2 : ℝ) ^ ((h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ))) := by
              rw [h1, mul_assoc]
        _ ≤ (k : ℝ) * ((2 : ℝ) ^ ((h : ℝ) * (1 - 1 / u)) *
              (2 : ℝ) ^ ((h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ))) := by gcongr
        _ = (k : ℝ) * (2 : ℝ) ^ (h : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp_eq]
        _ = (k : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    linarith [hn₀_le_2dk]
  have hn₀_formula : (n₀ : ℝ) ≤
      2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) := by
    have h2h_le : (2 : ℝ) ^ (h : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
      rw [Real.rpow_natCast, le_div_iff₀ (by exact_mod_cast hk1)]
      exact_mod_cast (by simpa [mul_comm] using hN_lo)
    have hrpow : (2 : ℝ) ^ ((h : ℝ) * (k : ℝ) / ((d - k : ℕ) : ℝ)) ≤
        ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) := by
      rw [mul_div_assoc, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow (by positivity) h2h_le (by positivity)
    exact hn₀_le_2dk.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  -- Also prove the common lower bound `2^(h * k) ≥ 180^(-d) * M(N, k)`.
  have h2hk_ge : ((180 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ) ≤ ((2 ^ (h * k) : ℕ) : ℝ) := by
    have hN_pos : 0 < N := by omega
    have hk_le_N : k ≤ N := by omega
    have hMk := (monomialCount_bounds hN_pos hk1 hk_le_N).2
    have hN_div : (N : ℝ) / (k : ℝ) ≤ 30 * ((2 ^ h : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hk1)]
      have hnat : N ≤ 30 * 2 ^ h * k := by
        calc N ≤ d * 2 ^ h := hN_hi
          _ ≤ (30 * k) * 2 ^ h := Nat.mul_le_mul_right _ hd30
          _ = 30 * 2 ^ h * k := by ring
      exact_mod_cast hnat
    have hMk2 : (monomialCount N k : ℝ) ≤ (180 : ℝ) ^ d * ((2 ^ (h * k) : ℕ) : ℝ) := by
      calc (monomialCount N k : ℝ)
          ≤ (6 * (N : ℝ) / (k : ℝ)) ^ k := hMk
        _ = (6 * ((N : ℝ) / (k : ℝ))) ^ k := by ring
        _ ≤ (6 * (30 * ((2 ^ h : ℕ) : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (180 : ℝ) ^ k * (((2 ^ h : ℕ) : ℝ) ^ k) := by rw [← mul_pow]; congr 1; ring
        _ = (180 : ℝ) ^ k * ((2 ^ (h * k) : ℕ) : ℝ) := by
            rw [← Nat.cast_pow, ← pow_mul]
        _ ≤ (180 : ℝ) ^ d * ((2 ^ (h * k) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hMk2
  -- Package the word `w` and `n₀` and prove the `APP` and `SP` lower bounds for every `e`.
  refine ⟨w, n₀, hunb, hbal, hN_lo, hN_hi, hn₀_ge_2d, h3n₀_le, hn₀_formula, fun e => ?_⟩
  -- Define the `2^(h * k)` negative set-multilinear choices `NegChoice`.
  let NegChoice := (i : { i : Fin d // w i < 0 }) → Fin (2 ^ (w i.1).natAbs)
  have hNegChoice_card : Fintype.card NegChoice = 2 ^ (h * k) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    have hprod : ∏ i : { i : Fin d // w i < 0 }, 2 ^ (w i.1).natAbs =
        2 ^ (∑ i ∈ NegI, (w i).natAbs) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact (Finset.prod_subtype NegI (p := fun i : Fin d => w i < 0)
        (fun i => by simp [NegI]) (fun i => 2 ^ (w i).natAbs)).symm
    rw [hprod]
    congr 1
    -- `∑_{i ∈ NegI} |w i| = ∑_{i ∈ PosI} w i = h * k`.
    have hsum_pos : ∑ i ∈ PosI, w i = (h * k : ℕ) := by
      have h1 : ∑ i ∈ PosI, w i = ∑ _i ∈ PosI, (h : ℤ) :=
        Finset.sum_congr rfl fun i hi => hpos_val i (Finset.mem_filter.mp hi).2
      rw [h1, Finset.sum_const, nsmul_eq_mul, hpos_card]
      push_cast; ring
    have hsum_neg : ∑ i ∈ NegI, w i = -((∑ i ∈ NegI, (w i).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : w i < 0 := (Finset.mem_filter.mp hi).2
      omega
    have hsplit : ∑ i ∈ PosI, w i + ∑ i ∈ NegI, w i = 0 := by
      rw [hNeg_compl, Finset.sum_add_sum_compl, hbal]
    omega
  -- Map each `x : NegChoice` to its monic negative monomial in `Fin N` variables.
  let negExp (x : NegChoice) : Fin N →₀ ℕ :=
    ∑ i : { i : Fin d // w i < 0 }, Finsupp.single (e ⟨i.1, x i⟩) 1
  have hnegExp_inj : Function.Injective negExp := by
    intro x y hxy
    funext i
    have h1 := congrArg (fun m : Fin N →₀ ℕ => m (e ⟨i.1, x i⟩)) hxy
    simp only [negExp, Finsupp.finsetSum_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · rw [Finsupp.single_eq_same] at h1
      rw [Finset.sum_eq_single i] at h1
      · rw [Finsupp.single_apply] at h1
        by_contra hne
        have hne' : e ⟨i.1, y i⟩ ≠ e ⟨i.1, x i⟩ := fun h => by
          have := e.injective h
          exact hne (eq_of_heq (Sigma.mk.inj_iff.mp this).2).symm
        simp [hne'] at h1
      · intro j _ hji
        rw [Finsupp.single_apply]
        have hne : e ⟨j.1, y j⟩ ≠ e ⟨i.1, x i⟩ := fun h =>
          hji (Subtype.ext (congrArg Sigma.fst (e.injective h)))
        simp [hne]
      · simp
    · intro j _ hji
      rw [Finsupp.single_apply]
      have hne : e ⟨j.1, x j⟩ ≠ e ⟨i.1, x i⟩ := fun h =>
        hji (Subtype.ext (congrArg Sigma.fst (e.injective h)))
      simp [hne]
    · simp
  have hnegMono_eq (x : NegChoice) :
      (∏ i : { i : Fin d // w i < 0 },
          (X (e ⟨i.1, x i⟩) : MvPolynomial (Fin N) K)) = monomial (negExp x) 1 := by
    simp only [negExp, X]
    induction (Finset.univ : Finset { i : Fin d // w i < 0 }) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
  have hnegMono_mem (x : NegChoice) :
      monomial (negExp x) (1 : K) ∈ pderivSet k (rename e (wordPolyAllSinks K w)) := by
    rw [← hnegMono_eq x]
    exact neg_monomial_mem_pderivSet_wordPoly hbal hpos_card e (fun i hi => x ⟨i, hi⟩)
  constructor
  · -- Part 1: `APP_{k, n₀} ≥ 2^(h * k) ≥ 180^(-d) * M(N, k)`.
    let NegVar := { v : WordVar w // w v.1 < 0 }
    have hNegVar_card : Fintype.card NegVar = n₀ := by
      have heq : NegVar ≃ Σ i : NegI, Fin (2 ^ (w i.1).natAbs) :=
        { toFun := fun ⟨⟨i, β⟩, hi⟩ => ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, β⟩
          invFun := fun ⟨⟨i, hi⟩, β⟩ => ⟨⟨i, β⟩, (Finset.mem_filter.mp hi).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact Finset.sum_coe_sort NegI fun i => 2 ^ (w i).natAbs
    let eNeg : NegVar ≃ Fin n₀ :=
      (Fintype.equivFin NegVar).trans (Equiv.cast (by rw [hNegVar_card]))
    -- Projection matrix `A`: identity on negative variables (`e v ↦ eNeg v`), `0` on positive vars.
    let A : Matrix (Fin N) (Fin n₀) K := Matrix.of fun u j =>
      if h : w (e.symm u).1 < 0 then
        if eNeg ⟨e.symm u, h⟩ = j then 1 else 0
      else 0
    have hA_neg (i : { i : Fin d // w i < 0 }) (β : Fin (2 ^ (w i.1).natAbs)) :
        linearSubst A (X (e ⟨i.1, β⟩)) = (X (eNeg ⟨⟨i.1, β⟩, i.2⟩) : MvPolynomial (Fin n₀) K) := by
      rw [linearSubst, aeval_X]
      rw [Finset.sum_eq_single (eNeg ⟨⟨i.1, β⟩, i.2⟩)]
      · simp [A, i.2]
      · intro j _ hj
        simp [A, i.2, Ne.symm hj]
      · simp
    let imgExp (x : NegChoice) : Fin n₀ →₀ ℕ :=
      ∑ i : { i : Fin d // w i < 0 }, Finsupp.single (eNeg ⟨⟨i.1, x i⟩, i.2⟩) 1
    have himgExp_inj : Function.Injective imgExp := by
      intro x y hxy
      funext i
      have h1 := congrArg (fun m : Fin n₀ →₀ ℕ => m (eNeg ⟨⟨i.1, x i⟩, i.2⟩)) hxy
      simp only [imgExp, Finsupp.finsetSum_apply] at h1
      rw [Finset.sum_eq_single i] at h1
      · rw [Finsupp.single_eq_same] at h1
        rw [Finset.sum_eq_single i] at h1
        · rw [Finsupp.single_apply] at h1
          by_contra hne
          have hne' : eNeg ⟨⟨i.1, y i⟩, i.2⟩ ≠ eNeg ⟨⟨i.1, x i⟩, i.2⟩ := fun h => by
            have := congrArg Subtype.val (eNeg.injective h)
            exact hne (eq_of_heq (Sigma.mk.inj_iff.mp this).2).symm
          simp [hne'] at h1
        · intro j _ hji
          rw [Finsupp.single_apply]
          have hne : eNeg ⟨⟨j.1, y j⟩, j.2⟩ ≠ eNeg ⟨⟨i.1, x i⟩, i.2⟩ := fun h =>
            hji (Subtype.ext (congrArg (fun z : NegVar => z.1.1) (eNeg.injective h)))
          simp [hne]
        · simp
      · intro j _ hji
        rw [Finsupp.single_apply]
        have hne : eNeg ⟨⟨j.1, x j⟩, j.2⟩ ≠ eNeg ⟨⟨i.1, x i⟩, i.2⟩ := fun h =>
          hji (Subtype.ext (congrArg (fun z : NegVar => z.1.1) (eNeg.injective h)))
        simp [hne]
      · simp
    have himg_eq (x : NegChoice) :
        linearSubst A (monomial (negExp x) (1 : K)) = monomial (imgExp x) 1 := by
      rw [← hnegMono_eq x, map_prod]
      have h1 : ∏ i : { i : Fin d // w i < 0 }, linearSubst A (X (e ⟨i.1, x i⟩)) =
          ∏ i : { i : Fin d // w i < 0 },
            (X (eNeg ⟨⟨i.1, x i⟩, i.2⟩) : MvPolynomial (Fin n₀) K) :=
        Finset.prod_congr rfl fun i _ => hA_neg i (x i)
      rw [h1]
      simp only [imgExp, X]
      induction (Finset.univ : Finset { i : Fin d // w i < 0 }) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
    have hmem_proj (x : NegChoice) :
        monomial (imgExp x) (1 : K) ∈
          projPartialSpace k A (rename e (wordPolyAllSinks K w)) := by
      rw [projPartialSpace_eq_span, ← himg_eq x]
      exact Submodule.subset_span ⟨monomial (negExp x) 1, Finset.mem_coe.mpr (hnegMono_mem x), rfl⟩
    have hlin : LinearIndependent K (fun x : NegChoice =>
        (⟨monomial (imgExp x) (1 : K), hmem_proj x⟩ :
          projPartialSpace k A (rename e (wordPolyAllSinks K w)))) := by
      have hbase : LinearIndependent K (fun x : NegChoice =>
          (monomial (imgExp x) (1 : K) : MvPolynomial (Fin n₀) K)) :=
        (MvPolynomial.basisMonomials (Fin n₀) K).linearIndependent.comp imgExp himgExp_inj
      exact hbase.of_comp (projPartialSpace k A (rename e (wordPolyAllSinks K w))).subtype
    have : FiniteDimensional K (projPartialSpace k A (rename e (wordPolyAllSinks K w))) :=
      finiteDimensional_projPartialSpace k A _
    have hdim : 2 ^ (h * k) ≤ affineProjPartialDim k n₀ (rename e (wordPolyAllSinks K w)) := by
      calc 2 ^ (h * k) = Fintype.card NegChoice := hNegChoice_card.symm
        _ ≤ Module.finrank K (projPartialSpace k A (rename e (wordPolyAllSinks K w))) :=
            hlin.fintype_card_le_finrank
        _ ≤ affineProjPartialDim k n₀ (rename e (wordPolyAllSinks K w)) :=
            finrank_projPartialSpace_le_app k n₀ A _
    exact h2hk_ge.trans (by exact_mod_cast hdim)
  · -- Part 2: `SP_{k, ℓ} ≥ M(N - n₀, ℓ) * 2^(h * k) ≥ 4860^(-d) * M(N, k) * M(N, ℓ)`.
    set ℓ := ⌊(N : ℝ) * (d : ℝ) / (n₀ : ℝ)⌋.toNat
    let PosVar := { v : WordVar w // 0 ≤ w v.1 }
    have hPosVar_card : Fintype.card PosVar = N - n₀ := by
      have heq : PosVar ≃ Σ i : PosI, Fin (2 ^ (w i.1).natAbs) :=
        { toFun := fun ⟨⟨i, β⟩, hi⟩ => ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, β⟩
          invFun := fun ⟨⟨i, hi⟩, β⟩ => ⟨⟨i, β⟩, (Finset.mem_filter.mp hi).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have h1 : (∑ i : PosI, 2 ^ (w i.1).natAbs) = k * 2 ^ h := by
        rw [Finset.sum_coe_sort PosI (fun i => 2 ^ (w i).natAbs)]; exact hPos_sum
      omega
    let ePos : Fin (N - n₀) ≃ PosVar :=
      (Equiv.cast (by rw [hPosVar_card])).trans (Fintype.equivFin PosVar).symm
    let ιPos : Fin (N - n₀) ↪ Fin N :=
      ⟨fun j => e (ePos j).1, fun a b hab => ePos.injective (Subtype.ext (e.injective hab))⟩
    -- Pair each degree-`ℓ` exponent in `PosVar` with each `x : NegChoice`.
    let Pair := { m : Fin (N - n₀) →₀ ℕ // m ∈ expSet (N - n₀) ℓ } × NegChoice
    let pairExp (p : Pair) : Fin N →₀ ℕ :=
      Finsupp.mapDomain ιPos p.1.1 + negExp p.2
    -- Positive and negative supports are disjoint, so `pairExp` is injective!
    have hpairExp_inj : Function.Injective pairExp := by
      intro p q hpq
      have hpos_part : Finsupp.mapDomain ιPos p.1.1 = Finsupp.mapDomain ιPos q.1.1 := by
        ext u
        by_cases hu : 0 ≤ w (e.symm u).1
        · have hneg0 : ∀ x : NegChoice, negExp x u = 0 := fun x => by
            simp only [negExp, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [Finsupp.single_apply]
            have hne : e ⟨i.1, x i⟩ ≠ u := fun h => by
              have h1 := congrArg (fun z => w z.1) (e.symm_apply_eq.mpr h.symm)
              dsimp only at h1
              have hi2 : w i.1 < 0 := i.2
              omega
            simp [hne]
          have h1 := congrArg (fun m : Fin N →₀ ℕ => m u) hpq
          simp only [pairExp, Finsupp.add_apply, hneg0, add_zero] at h1
          exact h1
        · have hpos0 : ∀ m : Fin (N - n₀) →₀ ℕ, Finsupp.mapDomain ιPos m u = 0 := fun m => by
            apply Finsupp.mapDomain_of_notMem_range
            rintro ⟨j, rfl⟩
            have h1 : (e.symm (ιPos j)) = (ePos j).1 := by
              change e.symm (e (ePos j).1) = (ePos j).1
              exact e.symm_apply_apply _
            have := (ePos j).2
            rw [h1] at hu
            exact hu this
          rw [hpos0, hpos0]
      have hneg_part : negExp p.2 = negExp q.2 := by
        have h1 : Finsupp.mapDomain ιPos p.1.1 + negExp p.2 =
            Finsupp.mapDomain ιPos p.1.1 + negExp q.2 := by
          simpa [pairExp, hpos_part] using hpq
        exact add_left_cancel h1
      exact Prod.ext
        (Subtype.ext (Finsupp.mapDomain_injective ιPos.injective hpos_part))
        (hnegExp_inj hneg_part)
    have hpair_mem (p : Pair) :
        monomial (pairExp p) (1 : K) ∈
          shiftedPartialSpace k ℓ (rename e (wordPolyAllSinks K w)) := by
      rw [shiftedPartialSpace_eq_span]
      refine Submodule.subset_span (Finset.mem_coe.mpr (mem_polySetMul_iff.mpr ?_))
      refine ⟨monomial (Finsupp.mapDomain ιPos p.1.1) 1, mem_monomialSet_iff.mpr ?_,
        monomial (negExp p.2) 1, hnegMono_mem p.2, by rw [monomial_mul_monomial, one_mul]⟩
      refine ⟨Finsupp.mapDomain ιPos p.1.1, ?_, rfl⟩
      have hdeg : (Finsupp.mapDomain ιPos p.1.1).degree = p.1.1.degree := by
        change (Finsupp.mapDomain ιPos p.1.1).sum (fun _ e => e) = p.1.1.sum (fun _ e => e)
        exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hdeg]
      exact mem_expSet_iff.mp p.1.2
    have hlin : LinearIndependent K (fun p : Pair =>
        (⟨monomial (pairExp p) (1 : K), hpair_mem p⟩ :
          shiftedPartialSpace k ℓ (rename e (wordPolyAllSinks K w)))) := by
      have hbase : LinearIndependent K (fun p : Pair =>
          (monomial (pairExp p) (1 : K) : MvPolynomial (Fin N) K)) :=
        (MvPolynomial.basisMonomials (Fin N) K).linearIndependent.comp pairExp hpairExp_inj
      exact hbase.of_comp (shiftedPartialSpace k ℓ (rename e (wordPolyAllSinks K w))).subtype
    have : FiniteDimensional K (shiftedPartialSpace k ℓ (rename e (wordPolyAllSinks K w))) :=
      finiteDimensional_shiftedPartialSpace k ℓ _
    have hcard_pair : Fintype.card Pair = monomialCount (N - n₀) ℓ * 2 ^ (h * k) := by
      rw [Fintype.card_prod, Fintype.card_coe, card_expSet, hNegChoice_card]
    have hsp_ge : monomialCount (N - n₀) ℓ * 2 ^ (h * k) ≤
        shiftedPartialDim k ℓ (rename e (wordPolyAllSinks K w)) := by
      rw [shiftedPartialDim_eq_finrank, ← hcard_pair]
      exact hlin.fintype_card_le_finrank
    -- Numeric lower bound: `M(N - n₀, ℓ) ≥ 27^(-d) * M(N, ℓ)`.
    have hM_shift_ge : ((27 : ℝ) ^ d)⁻¹ * (monomialCount N ℓ : ℝ) ≤
        (monomialCount (N - n₀) ℓ : ℝ) := by
      have hN_pos : 0 < N := by omega
      have hNn₀_pos : 0 < N - n₀ := by omega
      have hrat := monomialCount_var_ratio_ge hNn₀_pos (Nat.sub_le N n₀) ℓ
      have hmN_pos : (0 : ℝ) < monomialCount N ℓ := by exact_mod_cast monomialCount_pos hN_pos ℓ
      rw [le_div_iff₀ hmN_pos] at hrat
      -- Show `((N - n₀) / N)^ℓ ≥ 27^(-d)` via `neg_three_mul_le_log_one_sub`.
      have hpow_ge : ((27 : ℝ) ^ d)⁻¹ ≤ (((N - n₀ : ℕ) : ℝ) / (N : ℝ)) ^ ℓ := by
        set x : ℝ := (n₀ : ℝ) / (N : ℝ)
        have hNR_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
        have hn₀R_pos : (0 : ℝ) < n₀ := by exact_mod_cast (show 0 < n₀ by omega)
        have hx_nn : 0 ≤ x := div_nonneg hn₀R_pos.le hNR_pos.le
        have hx_le : x ≤ 2 / 3 := by
          rw [div_le_iff₀ hNR_pos]
          have : 3 * (n₀ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h3n₀_le
          linarith
        have h1x_pos : (0 : ℝ) < 1 - x := by linarith
        have h1x_eq : ((N - n₀ : ℕ) : ℝ) / (N : ℝ) = 1 - x := by
          rw [Nat.cast_sub (by omega : n₀ ≤ N), sub_div, div_self hNR_pos.ne']
        rw [h1x_eq]
        have hlog_ge : -(3 * x) ≤ Real.log (1 - x) := neg_three_mul_le_log_one_sub hx_nn hx_le
        have hℓ_le : (ℓ : ℝ) ≤ (N : ℝ) * (d : ℝ) / (n₀ : ℝ) := by
          have hnn : 0 ≤ (N : ℝ) * (d : ℝ) / (n₀ : ℝ) :=
            div_nonneg (mul_nonneg hNR_pos.le (Nat.cast_nonneg d)) hn₀R_pos.le
          have hcast : (ℓ : ℝ) = (⌊(N : ℝ) * (d : ℝ) / (n₀ : ℝ)⌋ : ℝ) := by
            dsimp only [ℓ]
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
          rw [hcast]
          exact Int.floor_le _
        have hℓx_le : (ℓ : ℝ) * x ≤ (d : ℝ) := by
          calc (ℓ : ℝ) * x ≤ ((N : ℝ) * (d : ℝ) / (n₀ : ℝ)) * ((n₀ : ℝ) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hℓ_le hx_nn
            _ = (d : ℝ) := by field_simp [hNR_pos.ne', hn₀R_pos.ne']
        have hexp_ge : -(3 * (d : ℝ)) ≤ (ℓ : ℝ) * Real.log (1 - x) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg (α := ℝ) ℓ)
          nlinarith
        have h3d_pos : (0 : ℝ) < (Real.exp 1) ^ (3 * d) := pow_pos (Real.exp_pos 1) _
        calc ((27 : ℝ) ^ d)⁻¹
            = ((3 : ℝ) ^ (3 * d))⁻¹ := by
                congr 1
                rw [pow_mul]
                norm_num
          _ ≤ ((Real.exp 1) ^ (3 * d))⁻¹ :=
                inv_anti₀ h3d_pos
                  (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _)
          _ = Real.exp (-(3 * (d : ℝ))) := by
                rw [← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
                push_cast; ring_nf
          _ ≤ Real.exp ((ℓ : ℝ) * Real.log (1 - x)) := Real.exp_le_exp.mpr hexp_ge
          _ = (1 - x) ^ ℓ := by
                rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1x_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right hpow_ge hmN_pos.le).trans hrat
    have hsp_R : (monomialCount (N - n₀) ℓ : ℝ) * ((2 ^ (h * k) : ℕ) : ℝ) ≤
        (shiftedPartialDim k ℓ (rename e (wordPolyAllSinks K w)) : ℝ) := by
      exact_mod_cast hsp_ge
    calc ((4860 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ) * (monomialCount N ℓ : ℝ)
        = (((27 : ℝ) ^ d)⁻¹ * (monomialCount N ℓ : ℝ)) *
            (((180 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ)) := by
            have h4860 : (4860 : ℝ) ^ d = (27 : ℝ) ^ d * (180 : ℝ) ^ d := by
              rw [← mul_pow]; norm_num
            rw [h4860, mul_inv]
            ring
      _ ≤ (monomialCount (N - n₀) ℓ : ℝ) * ((2 ^ (h * k) : ℕ) : ℝ) := by gcongr
      _ ≤ (shiftedPartialDim k ℓ (rename e (wordPolyAllSinks K w)) : ℝ) := hsp_R

end HardWordPoly

end Papers.arxiv_2211_07691
