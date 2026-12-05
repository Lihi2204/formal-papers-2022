module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15496.Concentration

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsequence Restriction Laws for `N`-Balanced and `N`-Uniform Models (`arXiv:2203.15496`)

This module proves the stream-restriction lemmas used in Sections 4.2 and 4.3 of
`arXiv:2203.15496`:

- **Exact `N`-balanced marginal** (`balancedModelProb_filter_eq`): filtering a uniformly random
  `N`-balanced sequence on `E_set` to any subset `E' ⊆ E_set` yields an exact uniformly random
  `N`-balanced sequence on `E'`.
- **Binomial Chebyshev inequality** (`binomial_chebyshev_finsetProb`): variance-based tail bound
  for the number of draws falling in any subset `A ⊆ E_set` during a uniform stream.
- **Uniform subsequence transfer** (`uniform_filterSeq_transfer`): for any upward-closed event
  `Q` on `E'`, upper-bounds `P_unif(Q (filter E' s))` by the length-excess probability plus
  `P_{N_+-unif on E'}(Q)`.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset

section SubsequenceLaws

variable {V E : Type*}

/-- **Exact `N`-balanced marginal on a subset of edges `E' ⊆ E_set`**:
filtering a uniformly random `N`-balanced sequence on `E_set` to `E'` produces a uniformly
random `N`-balanced sequence on `E'`. -/
theorem balancedModelProb_filter_eq {E_set E' : Finset E} (hsub : E' ⊆ E_set) (N : ℕ)
    (Q : List E → Prop) :
    finsetProb (balancedSeqs E_set N) (fun s ↦ Q (filterSeq E' (seqToList s))) =
      finsetProb (balancedSeqs E' N) (fun s' ↦ Q (seqToList s')) := by
  classical
  rw [finsetProb_eq_div, finsetProb_eq_div]
  have hnum := card_balancedSeqs_filter_eq hsub N Q
  have hden := card_balancedSeqs_filter_eq hsub N (fun _ ↦ True)
  simp only [Finset.filter_true] at hden
  rw [hnum, hden, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hch_pos : (0 : ℝ) < ((N * E_set.card).choose (N * E'.card) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_left N (Finset.card_le_card hsub))
  have hrest_pos : (0 : ℝ) < ((balancedSeqs (E_set \ E') N).card : ℝ) := by
    exact_mod_cast (balancedSeqs_nonempty (E_set \ E') N).card_pos
  field_simp [hch_pos.ne', hrest_pos.ne']

/-- **Binomial Chebyshev inequality** on `Fin T → E_set`: for any `A ⊆ E_set`, `m = |E_set| ≥ 1`,
and `δ > 0`, the count `X(s) = #{i | s i ∈ A}` has mean `T * |A| / m` and satisfies
`P(|X - T * |A| / m| ≥ δ) ≤ (T * |A| / m) / δ²`. -/
theorem binomial_chebyshev_finsetProb {E_set A : Finset E} (hsub : A ⊆ E_set)
    (hm : 0 < E_set.card) (T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    finsetProb (Finset.univ : Finset (Fin T → E_set))
      (fun s ↦ δ ≤ |((@Finset.filter (Fin T) (fun i ↦ (s i).1 ∈ A)
        (Classical.decPred _) Finset.univ).card : ℝ) -
        (T : ℝ) * (A.card : ℝ) / (E_set.card : ℝ)|) ≤
      (T : ℝ) * (A.card : ℝ) / (E_set.card : ℝ) / δ ^ 2 := by
  classical
  set m := E_set.card
  set p : ℝ := (A.card : ℝ) / (m : ℝ)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hmpos]
    exact_mod_cast Finset.card_le_card hsub
  have hfilt_congr : ∀ s : Fin T → E_set,
      (@Finset.filter (Fin T) (fun i ↦ (s i).1 ∈ A) (Classical.decPred _) Finset.univ) =
      (Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A) := fun s ↦ by
    ext i; simp
  have hprob_eq :
      finsetProb (Finset.univ : Finset (Fin T → E_set))
        (fun s ↦ δ ≤ |((@Finset.filter (Fin T) (fun i ↦ (s i).1 ∈ A)
          (Classical.decPred _) Finset.univ).card : ℝ) - (T : ℝ) * p|) =
      finsetProb (Finset.univ : Finset (Fin T → E_set))
        (fun s ↦ δ ≤ |((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) -
          (T : ℝ) * p|) := by
    refine finsetProb_congr _ fun s _ ↦ by rw [hfilt_congr s]
  have hTp : (T : ℝ) * (A.card : ℝ) / (m : ℝ) = (T : ℝ) * p := by
    dsimp only [p]; ring
  rw [hTp, hprob_eq]
  let ind : E_set → ℝ := fun x ↦ (if x.1 ∈ A then (1 : ℝ) else 0) - p
  have hcardA : (Finset.univ.filter fun x : E_set ↦ x.1 ∈ A).card = A.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, hsub ha⟩, by simp [ha], rfl⟩)
  have hind_sum : ∑ x : E_set, ind x = 0 := by
    simp only [ind, Finset.sum_sub_distrib, Finset.sum_boole, hcardA, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    dsimp only [p]
    field_simp [hmpos.ne']
    ring
  have hind_sq_sum : ∑ x : E_set, (ind x) ^ 2 = (m : ℝ) * p * (1 - p) := by
    have hsq : ∀ x : E_set, (ind x) ^ 2 =
        (if x.1 ∈ A then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2 := fun x ↦ by
      dsimp only [ind]
      split_ifs <;> ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, hcardA, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    dsimp only [p]
    field_simp [hmpos.ne']
    ring
  have hvar_sum :
      ∑ s : Fin T → E_set,
        (((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) - (T : ℝ) * p) ^ 2 =
      (T : ℝ) * p * (1 - p) * (m : ℝ) ^ T := by
    have hdiff : ∀ s : Fin T → E_set,
        (((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) - (T : ℝ) * p) =
        ∑ i : Fin T, ind (s i) := fun s ↦ by
      simp only [ind, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hdiff, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin T,
        ∑ s : Fin T → E_set, ∑ j : Fin T, ind (s i) * ind (s j) =
          p * (1 - p) * (m : ℝ) ^ T := by
      intro i
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      let eqv : (Fin T → E_set) ≃ E_set × ({k : Fin T // k ≠ i} → E_set) :=
        { toFun := fun s ↦ (s i, fun k ↦ s k.1)
          invFun := fun q k ↦ if h : k = i then q.1 else q.2 ⟨k, h⟩
          left_inv := fun s ↦ by
            funext k
            dsimp only
            split_ifs with h
            · rw [h]
            · rfl
          right_inv := fun q ↦ by
            rcases q with ⟨x, f⟩
            refine Prod.ext (by simp) (funext fun k ↦ by simp [k.2]) }
      have hoff : ∀ j ∈ Finset.univ.erase i,
          ∑ s : Fin T → E_set, ind (s i) * ind (s j) = 0 := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Equiv.sum_comp eqv.symm]
        simp only [Fintype.sum_prod_type]
        have hfactor : ∀ x : E_set, ∀ f : {k : Fin T // k ≠ i} → E_set,
            ind (eqv.symm (x, f) i) * ind (eqv.symm (x, f) j) =
              ind x * ind (f ⟨j, hji⟩) := fun x f ↦ by
          simp [eqv, hji]
        simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, hind_sum, zero_mul]
      rw [Finset.sum_eq_zero hoff, add_zero]
      rw [← Equiv.sum_comp eqv.symm]
      simp only [Fintype.sum_prod_type]
      have hdiag : ∀ x : E_set, ∀ f : {k : Fin T // k ≠ i} → E_set,
          ind (eqv.symm (x, f) i) * ind (eqv.symm (x, f) i) = (ind x) ^ 2 := fun x f ↦ by
        simp [eqv, sq]
      have hcard_ne : Fintype.card {k : Fin T // k ≠ i} = T - 1 := by
        rw [Fintype.card_subtype,
          show (Finset.univ.filter fun k : Fin T ↦ k ≠ i) = Finset.univ.erase i by ext k; simp,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        hcard_ne, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, hind_sq_sum]
      have hT1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos i).ne')
      have hpow : (m : ℝ) * (m : ℝ) ^ (T - 1) = (m : ℝ) ^ T := by
        rw [← pow_succ', Nat.sub_add_cancel hT1]
      calc (m : ℝ) ^ (T - 1) * ((m : ℝ) * p * (1 - p))
          = p * (1 - p) * ((m : ℝ) * (m : ℝ) ^ (T - 1)) := by ring
        _ = p * (1 - p) * (m : ℝ) ^ T := by rw [hpow]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmarkov := finsetProb_markov (Finset.univ : Finset (Fin T → E_set))
    (fun s ↦ (((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) - (T : ℝ) * p) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (sq_pos_of_pos hδ)
  have hmono :
      finsetProb (Finset.univ : Finset (Fin T → E_set))
        (fun s ↦ δ ≤ |((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) -
          (T : ℝ) * p|) ≤
      finsetProb (Finset.univ : Finset (Fin T → E_set))
        (fun s ↦ δ ^ 2 ≤ (((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) -
          (T : ℝ) * p) ^ 2) := by
    refine finsetProb_mono _ fun s _ h ↦ ?_
    calc δ ^ 2
        ≤ |((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) - (T : ℝ) * p| ^ 2 :=
          pow_le_pow_left₀ hδ.le h 2
      _ = (((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) - (T : ℝ) * p) ^ 2 :=
          sq_abs _
  have hcard_u : ((Finset.univ : Finset (Fin T → E_set)).card : ℝ) = (m : ℝ) ^ T := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
  have hbound :
      (∑ s : Fin T → E_set,
        (((Finset.univ.filter fun i : Fin T ↦ (s i).1 ∈ A).card : ℝ) - (T : ℝ) * p) ^ 2) /
        (δ ^ 2 * ((Finset.univ : Finset (Fin T → E_set)).card : ℝ)) ≤
      (T : ℝ) * p / δ ^ 2 := by
    rw [hvar_sum, hcard_u]
    have hpow_pos : 0 < (m : ℝ) ^ T := pow_pos hmpos T
    rw [show (T : ℝ) * p * (1 - p) * (m : ℝ) ^ T / (δ ^ 2 * (m : ℝ) ^ T) =
        (T : ℝ) * p * (1 - p) / δ ^ 2 by field_simp [hpow_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg δ)
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg T) hp0) (by linarith)
  exact (hmono.trans hmarkov).trans hbound

/-- Length of `filterSeq E' (seqToList s)` equals the count of coordinates in `E'`. -/
theorem length_filterSeq_seqToList [DecidableEq E] {L : ℕ} {E_set E' : Finset E}
    (s : Fin L → E_set) :
    (filterSeq E' (seqToList s)).length =
      (Finset.univ.filter fun i : Fin L ↦ (s i).1 ∈ E').card := by
  rw [seqToList_eq_map_finRange, filterSeq_eq_filter, List.filter_map, List.length_map]
  dsimp only [Function.comp_def]
  have hnd : ((List.finRange L).filter fun i ↦ decide ((s i).1 ∈ E')).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

/-- **Uniform subsequence transfer lemma** (`main.tex:624–625, 705–706`):
for `E' ⊆ E_set` (`E'.Nonempty`) and any event `Q : List E → Prop` that is upward-closed under
appending elements of `E'`, for any `N, N_+ : ℕ`:
`P_unif(Q (filter E' s)) ≤ P_unif(|filter E' s| > N_+ * |E'|) + P_{N_+-unif on E'}(Q)`. -/
theorem uniform_filterSeq_transfer {E_set E' : Finset E} (hsub : E' ⊆ E_set)
    (hE' : E'.Nonempty) (N N_plus : ℕ) (Q : List E → Prop)
    (hQmono : ∀ s₁ s₂ : List E, (∀ e ∈ s₂, e ∈ E') → Q s₁ → Q (s₁ ++ s₂)) :
    finsetProb (Finset.univ : Finset (UniformSeq E_set N))
      (fun s ↦ Q (filterSeq E' (seqToList s))) ≤
      finsetProb (Finset.univ : Finset (UniformSeq E_set N))
        (fun s ↦ N_plus * E'.card < (filterSeq E' (seqToList s)).length) +
      finsetProb (Finset.univ : Finset (UniformSeq E' N_plus))
        (fun s' ↦ Q (seqToList s')) := by
  classical
  set m := E_set.card
  set m' := E'.card
  have hm' : 0 < m' := hE'.card_pos
  have hm : 0 < m := lt_of_lt_of_le hm' (Finset.card_le_card hsub)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast hm'
  -- Step 1: length monotonicity on `Fin ℓ → E'` for `ℓ ≤ N_plus * m'`.
  have hlen_mono : ∀ ℓ : ℕ, ℓ ≤ N_plus * m' →
      finsetProb (Finset.univ : Finset (Fin ℓ → E')) (fun s' ↦ Q (seqToList s')) ≤
        finsetProb (Finset.univ : Finset (UniformSeq E' N_plus)) (fun s' ↦ Q (seqToList s')) := by
    intro ℓ hℓ
    let eqv := splitFinFun (α := E') hℓ
    rw [finsetProb_eq_div, finsetProb_eq_div]
    have hcard1 : ((Finset.univ : Finset (Fin ℓ → E')).card : ℝ) = (m' : ℝ) ^ ℓ := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    have hcard2 : ((Finset.univ : Finset (UniformSeq E' N_plus)).card : ℝ) =
        (m' : ℝ) ^ (N_plus * m') := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    rw [hcard1, hcard2]
    let G₁ := (Finset.univ : Finset (Fin ℓ → E')).filter (fun s' ↦ Q (seqToList s'))
    let G₂ := (Finset.univ : Finset (UniformSeq E' N_plus)).filter (fun s' ↦ Q (seqToList s'))
    have hcard_le : G₁.card * m' ^ (N_plus * m' - ℓ) ≤ G₂.card := by
      have hprod : (G₁ ×ˢ (Finset.univ : Finset (Fin (N_plus * m' - ℓ) → E'))).card =
          G₁.card * m' ^ (N_plus * m' - ℓ) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin]
      rw [← hprod]
      refine Finset.card_le_card_of_injOn eqv.symm (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ eqv.symm.injective h)
      rw [Finset.mem_coe, Finset.mem_product] at hp
      have hQ₁ : Q (seqToList p.1) := (Finset.mem_filter.mp hp.1).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have happ : seqToList (eqv.symm p) = seqToList p.1 ++ seqToList p.2 :=
        seqToList_splitFinFun_symm hℓ p.1 p.2
      rw [happ]
      exact hQmono _ _ (fun _ h ↦ mem_of_mem_seqToList p.2 h) hQ₁
    have hpow_eq : (m' : ℝ) ^ (N_plus * m') = (m' : ℝ) ^ ℓ * (m' : ℝ) ^ (N_plus * m' - ℓ) := by
      rw [← pow_add, Nat.add_sub_of_le hℓ]
    rw [hpow_eq,
      div_le_div_iff₀ (pow_pos hm'_pos ℓ) (mul_pos (pow_pos hm'_pos ℓ) (pow_pos hm'_pos _))]
    have hreal : (G₁.card : ℝ) * (m' : ℝ) ^ (N_plus * m' - ℓ) ≤ (G₂.card : ℝ) := by
      exact_mod_cast hcard_le
    nlinarith [pow_pos hm'_pos ℓ]
  -- Step 2: fiber decomposition by `I = {i | s i ∈ E'}` using `fiberSplitEquiv`.
  let U : Finset (UniformSeq E_set N) := Finset.univ
  have hU_card : (U.card : ℝ) = (m : ℝ) ^ (N * m) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
  have hfiber_le : ∀ I : Finset (Fin (N * m)), I.card ≤ N_plus * m' →
      ((U.filter fun s ↦
        (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧
        Q (filterSeq E' (seqToList s))).card : ℝ) ≤
      ((U.filter fun s ↦ (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I).card : ℝ) *
        finsetProb (Finset.univ : Finset (UniformSeq E' N_plus)) (fun s' ↦ Q (seqToList s')) := by
    intro I hI_le
    set ℓ := I.card
    let eqv := fiberSplitEquiv hsub I rfl
    let F_all := (Finset.univ : Finset (Fin ℓ → E')) ×ˢ
      (Finset.univ : Finset (Fin (N * m - ℓ) → {e : E // e ∈ E_set \ E'}))
    let F_good := ((Finset.univ : Finset (Fin ℓ → E')).filter (fun s' ↦ Q (seqToList s'))) ×ˢ
      (Finset.univ : Finset (Fin (N * m - ℓ) → {e : E // e ∈ E_set \ E'}))
    have hcard_f_all :
        (U.filter fun s ↦ (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I).card = F_all.card := by
      refine Finset.card_bij
        (fun s hs ↦ eqv ⟨s, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (eqv.injective h))
        (fun p _ ↦ ⟨(eqv.symm p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv.symm p).2⟩,
          eqv.apply_symm_apply p⟩)
    have hcard_f_good :
        (U.filter fun s ↦
          (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧
          Q (filterSeq E' (seqToList s))).card = F_good.card := by
      refine Finset.card_bij
        (fun s hs ↦ eqv ⟨s, (Finset.mem_filter.mp hs).2.1⟩)
        (fun s hs ↦ by
          rcases (Finset.mem_filter.mp hs).2 with ⟨hpos, hQ⟩
          rw [Finset.mem_product, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          rwa [← filterSeq_eq_fiberSplit_fst hsub I rfl s hpos])
        (fun _ _ _ _ h ↦ congrArg Subtype.val (eqv.injective h))
        (fun p hp ↦ by
          rw [Finset.mem_product, Finset.mem_filter] at hp
          let ssub := eqv.symm p
          have hQs : Q (filterSeq E' (seqToList ssub.1)) := by
            rw [filterSeq_eq_fiberSplit_fst hsub I rfl ssub.1 ssub.2, eqv.apply_symm_apply p]
            exact hp.1.2
          exact ⟨ssub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ssub.2, hQs⟩,
            eqv.apply_symm_apply p⟩)
    rw [hcard_f_good, hcard_f_all]
    dsimp only [F_good, F_all]
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    have hprob_le := hlen_mono ℓ hI_le
    rw [finsetProb_eq_div (Finset.univ : Finset (Fin ℓ → E'))] at hprob_le
    have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset (Fin ℓ → E')).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
      exact pow_pos hm'_pos ℓ
    have h1 :
        (((Finset.univ : Finset (Fin ℓ → E')).filter (fun s' ↦ Q (seqToList s'))).card : ℝ) ≤
        ((Finset.univ : Finset (Fin ℓ → E')).card : ℝ) *
          finsetProb (Finset.univ : Finset (UniformSeq E' N_plus)) (fun s' ↦ Q (seqToList s')) := by
      simpa only [mul_comm] using (div_le_iff₀ hcard_pos).mp hprob_le
    calc _ ≤ (((Finset.univ : Finset (Fin ℓ → E')).card : ℝ) *
              finsetProb (Finset.univ : Finset (UniformSeq E' N_plus))
                (fun s' ↦ Q (seqToList s'))) * _ :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = _ := by ring
  -- Step 3: split `Q` into `{len > N_plus * m'}` and `{len ≤ N_plus * m' ∧ Q}`, sum over `I`.
  have hsplit :
      finsetProb U (fun s ↦ Q (filterSeq E' (seqToList s))) ≤
      finsetProb U (fun s ↦ N_plus * m' < (filterSeq E' (seqToList s)).length) +
        finsetProb U (fun s ↦
          (filterSeq E' (seqToList s)).length ≤ N_plus * m' ∧
            Q (filterSeq E' (seqToList s))) := by
    have hm1 : finsetProb U (fun s ↦ Q (filterSeq E' (seqToList s))) ≤
        finsetProb U (fun s ↦
          N_plus * m' < (filterSeq E' (seqToList s)).length ∨
          ((filterSeq E' (seqToList s)).length ≤ N_plus * m' ∧
            Q (filterSeq E' (seqToList s)))) := by
      refine finsetProb_mono U fun s _ hQ ↦ ?_
      rcases lt_or_ge (N_plus * m') (filterSeq E' (seqToList s)).length with hgt | hle
      · exact Or.inl hgt
      · exact Or.inr ⟨hle, hQ⟩
    exact hm1.trans (finsetProb_or_le U _ _)
  refine hsplit.trans (add_le_add le_rfl ?_)
  rw [finsetProb_eq_div]
  let smallI := (Finset.univ : Finset (Finset (Fin (N * m)))).filter fun I ↦ I.card ≤ N_plus * m'
  have hdisj1 : Set.PairwiseDisjoint (smallI : Set (Finset (Fin (N * m))))
      (fun I ↦ U.filter fun s ↦
        (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧ Q (filterSeq E' (seqToList s))) := by
    intro I₁ _ I₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  have hbiU1 :
      U.filter (fun s ↦
        (filterSeq E' (seqToList s)).length ≤ N_plus * m' ∧ Q (filterSeq E' (seqToList s))) =
      smallI.biUnion (fun I ↦ U.filter fun s ↦
        (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧ Q (filterSeq E' (seqToList s))) := by
    ext s
    simp only [Finset.mem_biUnion, smallI, Finset.mem_filter, Finset.mem_univ, true_and,
      length_filterSeq_seqToList]
    constructor
    · rintro ⟨hsU, hle, hQ⟩
      exact ⟨_, hle, hsU, rfl, hQ⟩
    · rintro ⟨_, hle, hsU, heq, hQ⟩
      exact ⟨hsU, heq ▸ hle, hQ⟩
  have hdisj2 : Set.PairwiseDisjoint (smallI : Set (Finset (Fin (N * m))))
      (fun I ↦ U.filter fun s ↦ (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I) := by
    intro I₁ _ I₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hsum_le_U :
      (∑ I ∈ smallI,
        ((U.filter fun s ↦ (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I).card : ℝ)) ≤
        (U.card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj2]
    exact_mod_cast Finset.card_le_card
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ U)
  rw [hbiU1, Finset.card_biUnion hdisj1, Nat.cast_sum]
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by rw [hU_card]; exact pow_pos hm_pos _
  rw [div_le_iff₀ hU_pos]
  calc ∑ I ∈ smallI, ((U.filter fun s ↦
          (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧
            Q (filterSeq E' (seqToList s))).card : ℝ)
      ≤ ∑ I ∈ smallI,
          ((U.filter fun s ↦ (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I).card : ℝ) *
            finsetProb (Finset.univ : Finset (UniformSeq E' N_plus)) (fun s' ↦ Q (seqToList s')) :=
        Finset.sum_le_sum fun I hI ↦ hfiber_le I (Finset.mem_filter.mp hI).2
    _ = (∑ I ∈ smallI,
          ((U.filter fun s ↦ (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I).card : ℝ)) *
          finsetProb (Finset.univ : Finset (UniformSeq E' N_plus)) (fun s' ↦ Q (seqToList s')) := by
        rw [Finset.sum_mul]
    _ ≤ (U.card : ℝ) *
          finsetProb (Finset.univ : Finset (UniformSeq E' N_plus)) (fun s' ↦ Q (seqToList s')) :=
        mul_le_mul_of_nonneg_right hsum_le_U (finsetProb_nonneg _ _)
    _ = finsetProb (Finset.univ : Finset (UniformSeq E' N_plus)) (fun s' ↦ Q (seqToList s')) *
          (U.card : ℝ) := mul_comm _ _

end SubsequenceLaws

end Papers.arxiv_2203_15496
