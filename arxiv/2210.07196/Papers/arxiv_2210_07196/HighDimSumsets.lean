module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07196.Defs
public import PaperLib.Combinatorics.Additive.FreimanBiluSubspace
public import PaperLib.Combinatorics.Additive.SumsetWalks
public import PaperLib.Combinatorics.Additive.SubspaceCovering
public import PaperLib.Combinatorics.Additive.AlmostAllSumsets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Dimensional Sumset Bounds in $\mathbb{Z}^d$

This module formalizes Section 4 ("Higher-dimensional versions") of Jacob Fox, Sammy Luo, Huy Tuan
Pham, and Yunkun Zhou, *Small subsets with large sumset: Beyond the Cauchy–Davenport bound*
(`arXiv:2210.07196`):

1. **Negative answer to the medium-sized high-dimensional question
   (`exists_finset_intVec_notCoveredByHyperplanes_medium_upper`)**: For all positive integers
   $d, t, n$, there exists $A \subseteq \mathbb{Z}^d$ of size at least $n$ that cannot be covered
   by $t$ parallel hyperplanes, while every $A' \subseteq A$ of size at most $s \le n$ satisfies
   $|A' + A'| \le 2|A| + O_{d,t}(s)$.
2. **Bounded-subset dimension-filling lemma (`exists_finset_notCoveredByParallelSubspaces`)**:
   For any $t \ge 1$ and $0 \le k < d$, there exist $C, T$ such that every
   $A \subseteq \mathbb{R}^d$ not covered by $T$ parallel $k$-dimensional subspaces contains a
   finite subset $A_{(C)}$ of size at most $C$ not covered by $t$ parallel $k$-dimensional
   subspaces.
3. **Bounded-size high-dimensional sumset theorem (`exists_subset_card_add_ge_two_pow_sub`)**:
   Using `PaperLib.Int.freiman_bilu_subspace_covering`, for every $d \ge 1$ and $\epsilon > 0$,
   there exist
   $T_0, C_0$ such that for every $t \ge T_0$ and every finite $A \subseteq \mathbb{Z}^d$ not
   covered by $t$ parallel hyperplanes, there exists $A' \subseteq A$ of size at most $C_0$
   satisfying $|A + A'| \ge (2^d - \epsilon)|A|$.

## Main declarations

* `Papers.arxiv_2210_07196.exists_finset_intVec_notCoveredByHyperplanes_medium_upper`
* `Papers.arxiv_2210_07196.exists_finset_notCoveredByParallelSubspaces`
* `Papers.arxiv_2210_07196.exists_subset_card_add_ge_two_pow_sub`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, Section 4):
*  (lines 445–464):
  `exists_finset_intVec_notCoveredByHyperplanes_medium_upper`.
*  (lines 453–459): `exists_finset_notCoveredByParallelSubspaces`.
*  (lines 98–100 and 450–486): `exists_subset_card_add_ge_two_pow_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Proposition 4.1 and Lemma 4.2 -/

/-- **Proposition 4.1**: for all positive integers `d ≥ 1` and `t ≥ 1`,
there exists `K : ℕ` such that for every `n ≥ 1`, there exists a finite subset `A ⊆ (Fin d → ℤ)`
of size `#A ≥ n` whose real embedding is not covered by `t` parallel hyperplanes, while every
subset `A' ⊆ A` of size `#A' ≤ s` satisfies `#(A' + A') ≤ 2 * #A + K * s`. -/
theorem exists_finset_intVec_notCoveredByHyperplanes_medium_upper
    {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ A : Finset (Fin d → ℤ),
        n ≤ #A ∧
          Set.NotCoveredByParallelSubspaces t (d - 1)
            ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∧
          ∀ (s : ℕ), ∀ A' ⊆ A, #A' ≤ s → #(A' + A') ≤ 2 * #A + K * s := by
  obtain ⟨K, hK⟩ := Int.exists_finset_notCoveredByHyperplanes_card_add_le hd ht
  refine ⟨K, fun n hn ↦ ?_⟩
  obtain ⟨A, hAn, hAnot, hAadd⟩ := hK n hn
  rw [← Finset.coe_image] at hAnot
  exact ⟨A, hAn, hAnot, hAadd⟩

/-- **Lemma 4.2**: for any integers `t ≥ 1` and `k < d`, there exist
constants `C` and `T` (`1 ≤ T`) depending only on `(d, t, k)` such that every set `A ⊆ ℝ^d` not
covered by `T` parallel subspaces of dimension at most `k` contains a finite subset `X ⊆ A` of size
`#X ≤ C` not covered by `t` parallel subspaces of dimension at most `k`. -/
theorem exists_finset_notCoveredByParallelSubspaces
    {d t k : ℕ} (ht : 1 ≤ t) (hk : k < d) :
    ∃ C T : ℕ, 1 ≤ T ∧ ∀ A : Set (Fin d → ℝ),
      Set.NotCoveredByParallelSubspaces T k A →
        ∃ X : Finset (Fin d → ℝ),
          (X : Set (Fin d → ℝ)) ⊆ A ∧ #X ≤ C ∧
            Set.NotCoveredByParallelSubspaces t k (X : Set (Fin d → ℝ)) :=
  Set.exists_finset_notCoveredByParallelSubspaces ht hk

/-! ### Theorem 1.4 / Theorem 4.3: High-Dimensional Sumsets from Bounded Subsets -/

private lemma exists_almost_all_subset_pair_add_ge {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ C' : ℕ, 1 ≤ C' ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G},
        A.Nonempty →
          ∃ A_hat ⊆ A, A_hat.Nonempty ∧ (1 - δ) * (#A : ℝ) ≤ (#A_hat : ℝ) ∧
            ∃ A_tilde ⊆ A_hat, #A_tilde ≤ C' ∧
              min ((1 - δ) * (#(A_hat + A_hat) : ℝ)) (lam * (#A : ℝ)) ≤
                (#(A_hat + A_tilde) : ℝ) := by
  obtain ⟨C', hC', hrand⟩ := Finset.exists_almost_all_subset_random_add_ge hlam hδ
  refine ⟨C', hC', fun {G} _ _ {A} hA ↦ ?_⟩
  obtain ⟨A_hat, hA_hat, hA_hat_ne, hcard, hexp⟩ := hrand hA
  have hexists_f : ∃ f : Fin C' → ↥A_hat,
      min ((1 - δ) * (#(A_hat + A_hat) : ℝ)) (lam * (#A : ℝ)) ≤
        (#(A_hat + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := by
    by_contra! hlt
    have ⟨a₀, ha₀⟩ := hA_hat_ne
    have hne_pi : (Finset.univ : Finset (Fin C' → ↥A_hat)).Nonempty :=
      ⟨fun _ ↦ ⟨a₀, ha₀⟩, Finset.mem_univ _⟩
    let M := min ((1 - δ) * (#(A_hat + A_hat) : ℝ)) (lam * (#A : ℝ))
    have hsum_lt : (∑ f : Fin C' → ↥A_hat,
          (#(A_hat + Finset.univ.image (fun i ↦ (f i : G))) : ℝ)) <
        (#A_hat : ℝ) ^ C' * M := by
      calc (∑ f : Fin C' → ↥A_hat,
              (#(A_hat + Finset.univ.image (fun i ↦ (f i : G))) : ℝ))
          < ∑ _ : Fin C' → ↥A_hat, M :=
            Finset.sum_lt_sum_of_nonempty hne_pi fun f _ ↦ hlt f
        _ = (#A_hat : ℝ) ^ C' * M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    have hpos : (0 : ℝ) < (#A_hat : ℝ) ^ C' :=
      pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA_hat_ne)) C'
    rw [inv_mul_eq_div] at hexp
    have hle := (le_div_iff₀ hpos).mp hexp
    linarith
  obtain ⟨f, hf⟩ := hexists_f
  refine ⟨A_hat, hA_hat, hA_hat_ne, hcard,
    Finset.univ.image (fun i ↦ (f i : G)), ?_, ?_, hf⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (f i).2
  · exact Finset.card_image_le.trans (by simp)

private lemma exists_int_finset_notCoveredByParallelSubspaces
    {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∃ C T : ℕ, 1 ≤ T ∧ ∀ A : Finset (Fin d → ℤ),
      Set.NotCoveredByParallelSubspaces T (d - 1)
        ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) →
        ∃ A_C ⊆ A, #A_C ≤ C ∧
          Set.NotCoveredByParallelSubspaces t (d - 1)
            ((A_C.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  classical
  have hk : d - 1 < d := by omega
  obtain ⟨C, T, hT, hfill⟩ := exists_finset_notCoveredByParallelSubspaces ht hk
  refine ⟨C, T, hT, fun A hA ↦ ?_⟩
  obtain ⟨X, hXsub, hXcard, hXnot⟩ :=
    hfill ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) hA
  let pull : (Fin d → ℝ) → Fin d → ℤ := fun x ↦
    if h : x ∈ A.image Int.castRealVec then (Finset.mem_image.mp h).choose else 0
  have hpull_spec : ∀ x ∈ X, pull x ∈ A ∧ Int.castRealVec (pull x) = x := by
    intro x hxX
    have hxA : x ∈ A.image Int.castRealVec := Finset.mem_coe.mp (hXsub hxX)
    dsimp only [pull]
    rw [dite_eq_left hxA]
    exact (Finset.mem_image.mp hxA).choose_spec
  let A_C : Finset (Fin d → ℤ) := X.image pull
  refine ⟨A_C, ?_, Finset.card_image_le.trans hXcard, ?_⟩
  · intro z hz
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hz
    exact (hpull_spec x hxX).1
  · have himg : ((A_C.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
        (X : Set (Fin d → ℝ)) := by
      ext x
      simp only [A_C, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨y, hyX, rfl⟩, rfl⟩
        rw [(hpull_spec y hyX).2]
        exact hyX
      · intro hxX
        exact ⟨pull x, ⟨x, hxX, rfl⟩, (hpull_spec x hxX).2⟩
    rwa [himg]

private lemma card_separated_translates_bound
    {d K t₀ : ℕ} {A_hat A_tilde A_C : Finset (Fin d → ℤ)}
    (hA_hat_ne : A_hat.Nonempty) (hA_tilde_sub : A_tilde ⊆ A_hat)
    {Q : Submodule ℝ (Fin d → ℝ)} {T_Q : Finset (Fin d → ℝ)}
    (hQdim : Module.finrank ℝ Q ≤ d - 1) (hTQ_card : #T_Q ≤ K)
    (hA_hat_cov : ((A_hat.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆
      (T_Q : Set (Fin d → ℝ)) + (Q : Set (Fin d → ℝ)))
    (hAC_not : Set.NotCoveredByParallelSubspaces t₀ (d - 1)
      ((A_C.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    ∃ S ⊆ A_C,
      t₀ ≤ K ^ 3 + 2 * #S * K ^ 2 ∧
      #S * #A_hat ≤ #(A_C + A_hat) := by
  classical
  let E₁ : Finset (Fin d → ℤ) := A_tilde + A_hat - A_hat
  let E₂ : Finset (Fin d → ℤ) := A_hat - A_hat
  let GoodS : Finset (Fin d → ℤ) → Prop := fun S ↦
    S ⊆ A_C ∧ Disjoint S E₁ ∧ ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → s₁ - s₂ ∉ E₂
  let valid := A_C.powerset.filter GoodS
  have hvalid_ne : valid.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
      Finset.empty_subset _, Finset.disjoint_empty_left _, by simp⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
  obtain ⟨hS_sub, hS_disj, hS_sep⟩ := (Finset.mem_filter.mp hS_mem).2
  have hAC_cov : A_C ⊆ E₁ ∪ (S + E₂) ∪ (S - E₂) := by
    intro a haC
    by_cases haS : a ∈ S
    · obtain ⟨u, hu⟩ := hA_hat_ne
      have h0_E₂ : (0 : Fin d → ℤ) ∈ E₂ := by
        rw [← sub_self u]
        exact Finset.sub_mem_sub hu hu
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [← add_zero a]
      exact Finset.add_mem_add haS h0_E₂
    · have hnot_good : ¬ GoodS (insert a S) := by
        intro hgood
        have hmem_v : insert a S ∈ valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hgood.1, hgood⟩
        have hle := hS_max (insert a S) hmem_v
        rw [Finset.card_insert_of_notMem haS] at hle
        omega
      by_cases haE₁ : a ∈ E₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ haE₁)
      · have hdisj_ins : Disjoint (insert a S) E₁ :=
          Finset.disjoint_insert_left.mpr ⟨haE₁, hS_disj⟩
        have hsub_ins : insert a S ⊆ A_C := Finset.insert_subset haC hS_sub
        have hnot_sep : ¬ ∀ s₁ ∈ insert a S, ∀ s₂ ∈ insert a S, s₁ ≠ s₂ → s₁ - s₂ ∉ E₂ :=
          fun hsep ↦ hnot_good ⟨hsub_ins, hdisj_ins, hsep⟩
        push Not at hnot_sep
        obtain ⟨s₁, hs₁, s₂, hs₂, hne, hdiff⟩ := hnot_sep
        rcases Finset.mem_insert.mp hs₁ with rfl | hs₁S
        · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂S
          · exact False.elim (hne rfl)
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            have heq : s₂ + (s₁ - s₂) = s₁ := add_sub_cancel s₂ s₁
            rw [← heq]
            exact Finset.add_mem_add hs₂S hdiff
        · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂S
          · refine Finset.mem_union_right _ ?_
            have heq : s₁ - (s₁ - s₂) = s₂ := sub_sub_cancel s₁ s₂
            rw [← heq]
            exact Finset.sub_mem_sub hs₁S hdiff
          · exact False.elim (hS_sep s₁ hs₁S s₂ hs₂S hne hdiff)
  have hcast_hat : ∀ x ∈ A_hat,
      Int.castRealVec x ∈ (T_Q : Set (Fin d → ℝ)) + (Q : Set (Fin d → ℝ)) :=
    fun x hx ↦ hA_hat_cov (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  have hE₁_cov : ∀ x ∈ E₁,
      Int.castRealVec x ∈ ((T_Q + T_Q - T_Q : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) +
        (Q : Set (Fin d → ℝ)) := by
    intro x hx
    obtain ⟨u, hu, c, hc, rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨t₁, ht₁, q₁, hq₁, h1⟩ := Set.mem_add.mp (hcast_hat a (hA_tilde_sub ha))
    obtain ⟨t₂, ht₂, q₂, hq₂, h2⟩ := Set.mem_add.mp (hcast_hat b hb)
    obtain ⟨t₃, ht₃, q₃, hq₃, h3⟩ := Set.mem_add.mp (hcast_hat c hc)
    refine ⟨t₁ + t₂ - t₃,
      Finset.mem_coe.mpr (Finset.sub_mem_sub (Finset.add_mem_add ht₁ ht₂) ht₃),
      q₁ + q₂ - q₃, Q.sub_mem (Q.add_mem hq₁ hq₂) hq₃, ?_⟩
    dsimp only at h1 h2 h3 ⊢
    rw [map_sub, map_add, ← h1, ← h2, ← h3]
    abel_nf
  have hE₂_cov : ∀ x ∈ E₂,
      Int.castRealVec x ∈ ((T_Q - T_Q : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) +
        (Q : Set (Fin d → ℝ)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨t₁, ht₁, q₁, hq₁, h1⟩ := Set.mem_add.mp (hcast_hat a ha)
    obtain ⟨t₂, ht₂, q₂, hq₂, h2⟩ := Set.mem_add.mp (hcast_hat b hb)
    refine ⟨t₁ - t₂, Finset.mem_coe.mpr (Finset.sub_mem_sub ht₁ ht₂),
      q₁ - q₂, Q.sub_mem hq₁ hq₂, ?_⟩
    dsimp only at h1 h2 ⊢
    rw [map_sub, ← h1, ← h2]
    abel_nf
  let U_trans : Finset (Fin d → ℝ) :=
    (T_Q + T_Q - T_Q) ∪ (S.image Int.castRealVec + (T_Q - T_Q)) ∪
      (S.image Int.castRealVec - (T_Q - T_Q))
  have hAC_real_cov :
      ((A_C.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆
        (U_trans : Set (Fin d → ℝ)) + (Q : Set (Fin d → ℝ)) := by
    rintro _ hx
    obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rcases Finset.mem_union.mp (hAC_cov haC) with ha12 | ha3
    · rcases Finset.mem_union.mp ha12 with haE₁ | haSE₂
      · obtain ⟨t, ht, q, hq, hEq⟩ := hE₁_cov a haE₁
        exact ⟨t, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ ht)),
          q, hq, hEq⟩
      · obtain ⟨s, hsS, e, heE₂, rfl⟩ := Finset.mem_add.mp haSE₂
        obtain ⟨t, ht, q, hq, hEq⟩ := hE₂_cov e heE₂
        refine ⟨Int.castRealVec s + t,
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.add_mem_add (Finset.mem_image_of_mem _ hsS) ht))),
          q, hq, ?_⟩
        dsimp only at hEq ⊢
        rw [map_add, ← hEq, add_assoc]
    · obtain ⟨s, hsS, e, heE₂, rfl⟩ := Finset.mem_sub.mp ha3
      obtain ⟨t, ht, q, hq, hEq⟩ := hE₂_cov e heE₂
      refine ⟨Int.castRealVec s - t,
        Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.sub_mem_sub (Finset.mem_image_of_mem _ hsS) ht)),
        -q, Q.neg_mem hq, ?_⟩
      dsimp only at hEq ⊢
      rw [map_sub, ← hEq]
      abel_nf
  have hU_card : #U_trans ≤ K ^ 3 + 2 * #S * K ^ 2 := by
    have hT3 : #(T_Q + T_Q - T_Q) ≤ K ^ 3 := by
      calc #(T_Q + T_Q - T_Q) ≤ #(T_Q + T_Q) * #T_Q := Finset.card_sub_le
        _ ≤ (#T_Q * #T_Q) * #T_Q := Nat.mul_le_mul_right _ Finset.card_add_le
        _ ≤ (K * K) * K := Nat.mul_le_mul (Nat.mul_le_mul hTQ_card hTQ_card) hTQ_card
        _ = K ^ 3 := by ring
    have hT2 : #(T_Q - T_Q) ≤ K ^ 2 := by
      calc #(T_Q - T_Q) ≤ #T_Q * #T_Q := Finset.card_sub_le
        _ ≤ K * K := Nat.mul_le_mul hTQ_card hTQ_card
        _ = K ^ 2 := by ring
    have hST2_add : #(S.image Int.castRealVec + (T_Q - T_Q)) ≤ #S * K ^ 2 :=
      (Finset.card_add_le (s := S.image Int.castRealVec) (t := T_Q - T_Q)).trans
        (Nat.mul_le_mul Finset.card_image_le hT2)
    have hST2_sub : #(S.image Int.castRealVec - (T_Q - T_Q)) ≤ #S * K ^ 2 := by
      have hcard_S : #(S.image (Int.castRealVec (d := d))) ≤ #S := Finset.card_image_le
      have hsub : #(S.image (Int.castRealVec (d := d)) - (T_Q - T_Q)) ≤
          #(S.image (Int.castRealVec (d := d))) * #(T_Q - T_Q) := Finset.card_sub_le
      exact hsub.trans (Nat.mul_le_mul hcard_S hT2)
    have h1 : #U_trans ≤ #(T_Q + T_Q - T_Q) + #(S.image Int.castRealVec + (T_Q - T_Q)) +
        #(S.image Int.castRealVec - (T_Q - T_Q)) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc #U_trans ≤ #(T_Q + T_Q - T_Q) + #(S.image Int.castRealVec + (T_Q - T_Q)) +
          #(S.image Int.castRealVec - (T_Q - T_Q)) := h1
      _ ≤ K ^ 3 + #S * K ^ 2 + #S * K ^ 2 :=
          Nat.add_le_add (Nat.add_le_add hT3 hST2_add) hST2_sub
      _ = K ^ 3 + 2 * #S * K ^ 2 := by ring
  have ht₀_le : t₀ ≤ K ^ 3 + 2 * #S * K ^ 2 := by
    by_contra hlt
    exact hAC_not ⟨Q, U_trans, hQdim, hU_card.trans (by omega), hAC_real_cov⟩
  have hS_disj_trans :
      (S : Set (Fin d → ℤ)).PairwiseDisjoint (fun s ↦ ({s} : Finset _) + A_hat) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint ({s₁} + A_hat) ({s₂} + A_hat)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u₁, hu₁, a₁, ha₁, rfl⟩ := Finset.mem_add.mp hx₁
    obtain ⟨u₂, hu₂, a₂, ha₂, heq⟩ := Finset.mem_add.mp hx₂
    rw [Finset.mem_singleton] at hu₁ hu₂
    subst u₁ u₂
    have hdiff : s₁ - s₂ ∈ E₂ := by
      have hsub_eq : s₁ - s₂ = a₂ - a₁ :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm a₂ s₂]; exact heq.symm)
      rw [hsub_eq]
      exact Finset.sub_mem_sub ha₂ ha₁
    exact hS_sep s₁ hs₁ s₂ hs₂ hne hdiff
  have hbi_sub : S.biUnion (fun s ↦ ({s} : Finset _) + A_hat) ⊆ A_C + A_hat := by
    intro x hx
    obtain ⟨s, hsS, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u, hu, a, ha, rfl⟩ := Finset.mem_add.mp hx'
    rw [Finset.mem_singleton] at hu
    subst hu
    exact Finset.add_mem_add (hS_sub hsS) ha
  have hbi_card : #(S.biUnion (fun s ↦ ({s} : Finset _) + A_hat)) = #S * #A_hat := by
    rw [Finset.card_biUnion hS_disj_trans]
    calc ∑ s ∈ S, #(({s} : Finset _) + A_hat) = ∑ _s ∈ S, #A_hat :=
          Finset.sum_congr rfl fun s _ ↦ Finset.card_singleton_add s A_hat
      _ = #S * #A_hat := by simp
  refine ⟨S, hS_sub, ht₀_le, ?_⟩
  rw [← hbi_card]
  exact Finset.card_le_card hbi_sub

/-- **Theorem 1.4 / Theorem 4.3**: via the Freiman–Bilu subspace covering
theorem (`PaperLib.Int.freiman_bilu_subspace_covering`), for every `d ≥ 1` and `ε > 0`, there exist
`T₀ : ℕ` and `C₀ : ℕ` such that for every `t ≥ T₀` and every finite `A : Finset (Fin d → ℤ)`
satisfying
`Set.NotCoveredByParallelSubspaces t (d - 1) ((A.image Int.castRealVec : Finset _) : Set _)`,
there exists `A' ⊆ A` with `#A' ≤ C₀` and `((2 : ℝ) ^ d - ε) * (#A : ℝ) ≤ (#(A + A') : ℝ)`. -/
theorem exists_subset_card_add_ge_two_pow_sub
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ C₀ : ℕ, ∀ {t : ℕ}, T₀ ≤ t → ∀ (A : Finset (Fin d → ℤ)),
      Set.NotCoveredByParallelSubspaces t (d - 1)
        ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) →
      ∃ A' ⊆ A, #A' ≤ C₀ ∧ ((2 : ℝ) ^ d - ε) * (#A : ℝ) ≤ (#(A + A') : ℝ) := by
  classical
  let δ : ℝ := min (1 / 2 : ℝ) (ε / ((2 : ℝ) ^ (d + 1) + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_poly : ((2 : ℝ) ^ d - ε) ≤ (1 - δ) * ((2 : ℝ) ^ d - δ) * (1 - δ) := by
    have h1 : δ * ((2 : ℝ) ^ (d + 1) + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hpow : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ]; ring
    have h2 : (1 - δ) * ((2 : ℝ) ^ d - δ) * (1 - δ) =
        (2 : ℝ) ^ d - δ * ((2 : ℝ) ^ (d + 1) + 1) + δ ^ 2 * ((2 : ℝ) ^ d + 2 - δ) := by
      rw [hpow]; ring
    have h3 : 0 ≤ δ ^ 2 * ((2 : ℝ) ^ d + 2 - δ) := by
      have : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      nlinarith [sq_nonneg δ]
    linarith
  obtain ⟨C', _hC', hAA_pair⟩ :=
    exists_almost_all_subset_pair_add_ge (lam := (2 : ℝ) ^ (2 * d)) (by positivity) hδ_pos
  have hK_ex : ∀ m ∈ Finset.Icc 1 d, ∃ K_m : ℕ, ∀ (B : Finset (Fin d → ℤ)),
      (#(B + B) : ℝ) < ((2 : ℝ) ^ m - δ) * (#B : ℝ) →
      Set.IsCoveredByParallelSubspaces K_m (m - 1)
        ((B.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact PaperLib.Int.freiman_bilu_subspace_covering hm.1 hm.2 hδ_pos
  choose K_fn hK_fn using hK_ex
  let K : ℕ := (Finset.Icc 1 d).sup fun m ↦ if hm : m ∈ Finset.Icc 1 d then K_fn m hm else 0
  let t₀ : ℕ := max 1 (K ^ 3 + 2 ^ (d + 2) * (K ^ 2 + 1))
  have ht₀_pos : 1 ≤ t₀ := le_max_left _ _
  obtain ⟨C, T, hT_pos, hfill⟩ := exists_int_finset_notCoveredByParallelSubspaces hd ht₀_pos
  refine ⟨T, C' + C, fun {t} ht A hAnot ↦ ?_⟩
  have hA_ne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hAnot
    simpa using Set.IsCoveredByParallelSubspaces.empty t (d - 1)
  have hAnotT : Set.NotCoveredByParallelSubspaces T (d - 1)
      ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
    hAnot.anti_left ht
  obtain ⟨A_hat, hA_hat_sub, hA_hat_ne, hA_hat_card, A_tilde, hA_tilde_sub, hA_tilde_card, hmin⟩ :=
    hAA_pair hA_ne
  by_cases hbig : ((2 : ℝ) ^ d - δ) * (#A_hat : ℝ) ≤ (#(A_hat + A_hat) : ℝ)
  · refine ⟨A_tilde, hA_tilde_sub.trans hA_hat_sub,
      hA_tilde_card.trans (Nat.le_add_right _ _), ?_⟩
    have hsub_add : (#(A_hat + A_tilde) : ℝ) ≤ (#(A + A_tilde) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add_right hA_hat_sub))
    rcases min_le_iff.mp hmin with h1 | h2
    · have hcase1 : ((2 : ℝ) ^ d - ε) * (#A : ℝ) ≤ (1 - δ) * (#(A_hat + A_hat) : ℝ) := by
        have h1_sub_nn : 0 ≤ 1 - δ := by linarith
        have hd_sub_nn : 0 ≤ (2 : ℝ) ^ d - δ := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
            have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d :=
              pow_le_pow_right₀ (by norm_num) hd
            linarith
          linarith
        calc ((2 : ℝ) ^ d - ε) * (#A : ℝ)
            ≤ ((1 - δ) * ((2 : ℝ) ^ d - δ) * (1 - δ)) * (#A : ℝ) :=
              mul_le_mul_of_nonneg_right hδ_poly (Nat.cast_nonneg _)
          _ = (1 - δ) * (((2 : ℝ) ^ d - δ) * ((1 - δ) * (#A : ℝ))) := by ring
          _ ≤ (1 - δ) * (((2 : ℝ) ^ d - δ) * (#A_hat : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_hat_card hd_sub_nn) h1_sub_nn
          _ ≤ (1 - δ) * (#(A_hat + A_hat) : ℝ) :=
              mul_le_mul_of_nonneg_left hbig h1_sub_nn
      exact hcase1.trans (h1.trans hsub_add)
    · have hpow_le : ((2 : ℝ) ^ d - ε) ≤ (2 : ℝ) ^ (2 * d) := by
        have h1 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * d) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      calc ((2 : ℝ) ^ d - ε) * (#A : ℝ)
          ≤ (2 : ℝ) ^ (2 * d) * (#A : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
        _ ≤ (#(A_hat + A_tilde) : ℝ) := h2
        _ ≤ (#(A + A_tilde) : ℝ) := hsub_add
  · push Not at hbig
    have hm_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hd, le_rfl⟩
    obtain ⟨Q, T_Q, hQdim_m, hTQ_le, hcov_Q⟩ := hK_fn d hm_mem A_hat hbig
    have hKm_le_K : K_fn d hm_mem ≤ K := by
      have hle : (if hm : d ∈ Finset.Icc 1 d then K_fn d hm else 0) ≤ K :=
        Finset.le_sup (f := fun m ↦ if hm : m ∈ Finset.Icc 1 d then K_fn m hm else 0) hm_mem
      rwa [dite_eq_left hm_mem] at hle
    have hTQ_K : #T_Q ≤ K := hTQ_le.trans hKm_le_K
    have hQdim : Module.finrank ℝ Q ≤ d - 1 := hQdim_m
    obtain ⟨A_C, hAC_sub, hAC_card, hAC_not⟩ := hfill A hAnotT
    obtain ⟨S, hS_sub, ht₀_le, hS_sum⟩ :=
      card_separated_translates_bound hA_hat_ne hA_tilde_sub hQdim hTQ_K hcov_Q hAC_not
    let A' := A_tilde ∪ A_C
    refine ⟨A', Finset.union_subset (hA_tilde_sub.trans hA_hat_sub) hAC_sub,
      (Finset.card_union_le _ _).trans (Nat.add_le_add hA_tilde_card hAC_card), ?_⟩
    have hK_pos : 1 ≤ K := by
      obtain ⟨a₀, ha₀⟩ := hA_hat_ne
      have hx : Int.castRealVec a₀ ∈ (T_Q : Set (Fin d → ℝ)) + (Q : Set (Fin d → ℝ)) :=
        hcov_Q (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha₀))
      obtain ⟨t_q, ht_q, _, _, _⟩ := Set.mem_add.mp hx
      have hTQ_pos : 1 ≤ #T_Q := Finset.card_pos.mpr ⟨t_q, ht_q⟩
      exact hTQ_pos.trans hTQ_K
    have ht₀_real : (K : ℝ) ^ 3 + 2 ^ (d + 2) * ((K : ℝ) ^ 2 + 1) ≤ (t₀ : ℝ) := by
      have hnat : K ^ 3 + 2 ^ (d + 2) * (K ^ 2 + 1) ≤ t₀ := le_max_right _ _
      exact_mod_cast hnat
    have ht₀_le_real : (t₀ : ℝ) ≤ (K : ℝ) ^ 3 + 2 * (#S : ℝ) * (K : ℝ) ^ 2 := by
      exact_mod_cast ht₀_le
    have hS_ge : (2 : ℝ) ^ (d + 1) ≤ (#S : ℝ) := by
      have hK2_pos : (0 : ℝ) < 2 * (K : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
        positivity
      have hpow_eq : (2 : ℝ) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
      have hmul : (2 : ℝ) ^ (d + 1) * (2 * (K : ℝ) ^ 2) ≤ (#S : ℝ) * (2 * (K : ℝ) ^ 2) := by
        nlinarith [show (0 : ℝ) < 2 ^ (d + 2) by positivity]
      exact le_of_mul_le_mul_right hmul hK2_pos
    have hA_hat_half : (1 / 2 : ℝ) * (#A : ℝ) ≤ (#A_hat : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (#A : ℝ) ≤ (1 - δ) * (#A : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact h1.trans hA_hat_card
    have hS_sum_real : (#S : ℝ) * (#A_hat : ℝ) ≤ (#(A_C + A_hat) : ℝ) := by
      exact_mod_cast hS_sum
    have hsub_add : (#(A_C + A_hat) : ℝ) ≤ (#(A + A') : ℝ) := by
      rw [add_comm A A']
      exact Nat.cast_le.mpr (Finset.card_le_card
        (Finset.add_subset_add Finset.subset_union_right hA_hat_sub))
    calc ((2 : ℝ) ^ d - ε) * (#A : ℝ)
        ≤ (2 : ℝ) ^ d * (#A : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (d + 1) * ((1 / 2 : ℝ) * (#A : ℝ)) := by rw [pow_succ]; ring
      _ ≤ (#S : ℝ) * (#A_hat : ℝ) :=
          mul_le_mul hS_ge hA_hat_half (by positivity) (Nat.cast_nonneg _)
      _ ≤ (#(A_C + A_hat) : ℝ) := hS_sum_real
      _ ≤ (#(A + A') : ℝ) := hsub_add

end Papers.arxiv_2210_07196
