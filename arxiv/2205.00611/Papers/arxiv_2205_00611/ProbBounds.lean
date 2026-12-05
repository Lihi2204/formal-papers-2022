module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", arXiv:2205.00611,
   https://arxiv.org/abs/2205.00611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2205_00611.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Probabilistic Lower Bounds on Partitioned Sign Sums (Claims 6 and 10)

Formalizes the clubbing procedure and the two probabilistic concentration bounds on partitioned
random `±1` sums from Section 3 of Kush and Saraf (`arXiv:2205.00611`):

* **Clubbing procedure** (`main.tex:283-290`): coarsens any partition of a set `U` whose parts all
  have size `< T` into a partition whose parts all lie in `[T / 2, 3 * T / 2)`, without increasing
  `∑_j |w_{S_j}|`.
* **Claim 6 (`clm:sum-lb`, `main.tex:276-298`)**: for `|U| ≥ 2 ^ 17` and `Δ ≥ 1`, any partition of
  `U` with part sizes `< |U| ^ (Δ / (Δ + 1))` satisfies
  `Pr[∑_j |w_{S_j}| < |U| ^ (1 / (Δ + 1)) / 10] ≤ |U| ^ (-|U| ^ (1 / (Δ + 1)) / 12)`.
* **Claim 10 (`clm:sum-lb-easy`, `main.tex:359-372`)**: for `d ≥ 2 ^ 21`, any partition of `Fin d`
  with `(1 / 3) ^ j * d ≤ |S_j| ≤ (2 / 3) ^ j * d` and `|S_ℓ| = 1` satisfies
  `Pr[∑_j |w_{S_j}| < log₂ d / 10] ≤ d ^ (-log₂ d / 60)` (and hence also with natural `log`).
-/

public section

namespace Papers.arxiv_2205_00611

open Function

/-! ### Clubbing Procedure (`main.tex:283-290`) -/

section Clubbing

/-- Helper: clubbing on a list of pairwise disjoint nonempty subsets of `Fin d`. -/
private theorem clubbing_list {d : ℕ} (T : ℝ) (hT : 0 < T) :
    ∀ (n : ℕ) (L : List (Finset (Fin d))),
      L.length ≤ n →
      L.Pairwise Disjoint →
      (∀ A ∈ L, A.Nonempty) →
      (∀ A ∈ L, (A.card : ℝ) < T) →
      T < ((L.foldr (· ∪ ·) (∅ : Finset (Fin d))).card : ℝ) →
      ∃ L' : List (Finset (Fin d)),
        L'.Pairwise Disjoint ∧
        L'.foldr (· ∪ ·) (∅ : Finset (Fin d)) = L.foldr (· ∪ ·) (∅ : Finset (Fin d)) ∧
        (∀ A ∈ L', T / 2 ≤ (A.card : ℝ) ∧ (A.card : ℝ) < 3 * T / 2) ∧
        (∀ σ : Fin d → ℤ,
          (L'.map fun A => |∑ i ∈ A, σ i|).sum ≤ (L.map fun A => |∑ i ∈ A, σ i|).sum) := by
  intro n
  induction n with
  | zero =>
    intro L hlen _ _ _ hU
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL
    simp only [List.foldr_nil, Finset.card_empty, Nat.cast_zero] at hU
    linarith
  | succ n ih =>
    intro L hlen hdisj hne hlt hU
    classical
    -- Partition `L` into small sets (`< T / 2`) and large sets (`≥ T / 2`).
    let small := L.filter fun A => decide ((A.card : ℝ) < T / 2)
    let large := L.filter fun A => !decide ((A.card : ℝ) < T / 2)
    have hperm_part : ∀ (p : Finset (Fin d) → Bool) (M : List (Finset (Fin d))),
        M.Perm (M.filter p ++ M.filter fun x => !p x) := fun p M => by
      induction M with
      | nil => simp
      | cons a m ihm =>
        cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false]
        · exact (ihm.cons a).trans List.perm_middle.symm
        · exact ihm.cons a
    have hperm : L.Perm (small ++ large) := hperm_part _ L
    have hdisj_app : (small ++ large).Pairwise Disjoint :=
      hperm.pairwise_iff (fun {_ _} h => h.symm) |>.mp hdisj
    have hfold_perm : ∀ {M₁ M₂ : List (Finset (Fin d))}, M₁.Perm M₂ →
        M₁.foldr (· ∪ ·) (∅ : Finset (Fin d)) = M₂.foldr (· ∪ ·) (∅ : Finset (Fin d)) :=
      fun hP => by
      induction hP with
      | nil => rfl
      | cons a _ ihP => simp [ihP]
      | swap a b l =>
        simp only [List.foldr_cons]
        rw [← Finset.union_assoc, Finset.union_comm b a, Finset.union_assoc]
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hsum_perm : ∀ {M₁ M₂ : List (Finset (Fin d))} (σ : Fin d → ℤ), M₁.Perm M₂ →
        (M₁.map fun A => |∑ i ∈ A, σ i|).sum = (M₂.map fun A => |∑ i ∈ A, σ i|).sum :=
      fun σ hP => (hP.map _).sum_eq
    match hs : small with
    | [] =>
      -- No small sets: `L` already satisfies the bounds!
      refine ⟨L, hdisj, rfl, fun A hA => ⟨?_, (hlt A hA).trans (by linarith)⟩, fun _ => le_rfl⟩
      by_contra hlt2
      push Not at hlt2
      have hmem : A ∈ small := List.mem_filter.mpr ⟨hA, decide_eq_true hlt2⟩
      rw [hs] at hmem
      exact List.not_mem_nil hmem
    | [A] =>
      -- Exactly one small set `A`. Since `T < |U|`, `large` must be nonempty!
      match hl : large with
      | [] =>
        have hperm1 : L.Perm [A] := by simpa [hs, hl] using hperm
        have hfold : L.foldr (· ∪ ·) (∅ : Finset (Fin d)) = A := by
          rw [hfold_perm hperm1]
          simp
        rw [hfold] at hU
        have hAmem : A ∈ L := hperm1.symm.subset (by simp)
        linarith [hlt A hAmem]
      | B :: rest =>
        -- Merge `A` with `B` and halt.
        have hpermAB : L.Perm (A :: B :: rest) := by simpa [hs, hl] using hperm
        have hdisjAB : (A :: B :: rest).Pairwise Disjoint :=
          (hpermAB.pairwise_iff (fun {_ _} h => h.symm)).mp hdisj
        have hA_disj_B : Disjoint A B := (List.pairwise_cons.mp hdisjAB).1 B (by simp)
        have hA_disj_rest : ∀ C ∈ rest, Disjoint A C :=
          fun C hC => (List.pairwise_cons.mp hdisjAB).1 C (by simp [hC])
        have hB_disj_rest : ∀ C ∈ rest, Disjoint B C :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hdisjAB).2).1
        have hrest_disj : rest.Pairwise Disjoint :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hdisjAB).2).2
        have hA_small : (A.card : ℝ) < T / 2 := by
          have : A ∈ small := by simp [hs]
          simpa [small] using (List.mem_filter.mp this).2
        have hB_large : ¬ (B.card : ℝ) < T / 2 := by
          have : B ∈ large := by simp [hl]
          simpa [large] using (List.mem_filter.mp this).2
        have hB_lt : (B.card : ℝ) < T := hlt B (hpermAB.symm.subset (by simp))
        refine ⟨(A ∪ B) :: rest, ?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨fun C hC => Finset.disjoint_union_left.mpr ⟨hA_disj_rest C hC, hB_disj_rest C hC⟩,
            hrest_disj⟩
        · rw [hfold_perm hpermAB]
          simp [Finset.union_assoc]
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hCrest
          · rw [Finset.card_union_of_disjoint hA_disj_B, Nat.cast_add]
            exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) A.card], by linarith⟩
          · have hClarge : C ∈ large := by simp [hl, hCrest]
            have hCge : ¬ (C.card : ℝ) < T / 2 := by
              simpa [large] using (List.mem_filter.mp hClarge).2
            have hClt : (C.card : ℝ) < T := hlt C (hpermAB.symm.subset (by simp [hCrest]))
            exact ⟨by linarith, by linarith⟩
        · intro σ
          rw [hsum_perm σ hpermAB]
          simp only [List.map_cons, List.sum_cons]
          rw [Finset.sum_union hA_disj_B]
          linarith [abs_add_le (∑ i ∈ A, σ i) (∑ i ∈ B, σ i)]
    | A :: B :: srest =>
      -- At least two small sets `A` and `B`: merge them and recurse!
      have hpermAB : L.Perm (A :: B :: (srest ++ large)) := by
        simpa [hs, List.cons_append] using hperm
      have hdisjAB : (A :: B :: (srest ++ large)).Pairwise Disjoint :=
        (hpermAB.pairwise_iff (fun {_ _} h => h.symm)).mp hdisj
      have hA_disj_B : Disjoint A B := (List.pairwise_cons.mp hdisjAB).1 B (by simp)
      have hA_disj_tail : ∀ C ∈ srest ++ large, Disjoint A C :=
        fun C hC => (List.pairwise_cons.mp hdisjAB).1 C (by simp [hC])
      have hB_disj_tail : ∀ C ∈ srest ++ large, Disjoint B C :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hdisjAB).2).1
      have htail_disj : (srest ++ large).Pairwise Disjoint :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hdisjAB).2).2
      have hA_small : (A.card : ℝ) < T / 2 := by
        have : A ∈ small := by simp [hs]
        simpa [small] using (List.mem_filter.mp this).2
      have hB_small : (B.card : ℝ) < T / 2 := by
        have : B ∈ small := by simp [hs]
        simpa [small] using (List.mem_filter.mp this).2
      let L₁ : List (Finset (Fin d)) := (A ∪ B) :: (srest ++ large)
      have hlen₁ : L₁.length ≤ n := by
        have hlenEq := hpermAB.length_eq
        simp only [List.length_cons] at hlenEq
        simp only [L₁, List.length_cons]
        omega
      have hdisj₁ : L₁.Pairwise Disjoint := by
        rw [List.pairwise_cons]
        exact ⟨fun C hC => Finset.disjoint_union_left.mpr ⟨hA_disj_tail C hC, hB_disj_tail C hC⟩,
          htail_disj⟩
      have hne₁ : ∀ C ∈ L₁, C.Nonempty := by
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hCt
        · exact (hne A (hpermAB.symm.subset (by simp))).mono Finset.subset_union_left
        · exact hne C (hpermAB.symm.subset (by simp [hCt]))
      have hlt₁ : ∀ C ∈ L₁, (C.card : ℝ) < T := by
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hCt
        · rw [Finset.card_union_of_disjoint hA_disj_B, Nat.cast_add]
          linarith
        · exact hlt C (hpermAB.symm.subset (by simp [hCt]))
      have hfold₁ : L₁.foldr (· ∪ ·) (∅ : Finset (Fin d)) =
          L.foldr (· ∪ ·) (∅ : Finset (Fin d)) := by
        rw [hfold_perm hpermAB]
        simp [L₁, Finset.union_assoc]
      obtain ⟨L', hL'disj, hL'fold, hL'card, hL'sum⟩ :=
        ih L₁ hlen₁ hdisj₁ hne₁ hlt₁ (hfold₁.symm ▸ hU)
      refine ⟨L', hL'disj, hL'fold.trans hfold₁, hL'card, fun σ => ?_⟩
      refine (hL'sum σ).trans ?_
      rw [hsum_perm σ hpermAB]
      simp only [L₁, List.map_cons, List.sum_cons]
      rw [Finset.sum_union hA_disj_B]
      linarith [abs_add_le (∑ i ∈ A, σ i) (∑ i ∈ B, σ i)]

/-- **Clubbing procedure on a finite partition** (`main.tex:283-290`): given a partition
`S : Fin ℓ → Finset (Fin d)` of `U` where every part has size `< T` (with `0 < T < |U|`), there
exists a coarsened partition `S' : Fin ℓ' → Finset (Fin d)` of `U` whose part sizes all lie in
`[T / 2, 3 * T / 2)` and such that `∑_{j'} |w_{S'_{j'}}| ≤ ∑_j |w_{S_j}|` for every `w`. -/
theorem exists_clubbed_partition {d ℓ : ℕ} {U : Finset (Fin d)} {T : ℝ}
    (hT : 0 < T) (hTU : T < (U.card : ℝ))
    (S : Fin ℓ → Finset (Fin d)) (hdisj : Pairwise (Disjoint on S))
    (hU : Finset.univ.biUnion S = U) (hlt : ∀ j, ((S j).card : ℝ) < T) :
    ∃ (ℓ' : ℕ) (S' : Fin ℓ' → Finset (Fin d)),
      Pairwise (Disjoint on S') ∧
      Finset.univ.biUnion S' = U ∧
      (∀ j, T / 2 ≤ ((S' j).card : ℝ) ∧ ((S' j).card : ℝ) < 3 * T / 2) ∧
      (∀ σ : Fin d → ℤ, ∑ j : Fin ℓ', |∑ i ∈ S' j, σ i| ≤ ∑ j : Fin ℓ, |∑ i ∈ S j, σ i|) := by
  classical
  let L : List (Finset (Fin d)) := ((List.finRange ℓ).map S).filter fun A => decide A.Nonempty
  have hLdisj : L.Pairwise Disjoint := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    exact (List.nodup_finRange ℓ).imp fun h => hdisj h
  have hLne : ∀ A ∈ L, A.Nonempty := fun A hA => by
    simpa [L] using (List.mem_filter.mp hA).2
  have hLlt : ∀ A ∈ L, (A.card : ℝ) < T := fun A hA => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hA).1
    exact hlt j
  have hLfold : L.foldr (· ∪ ·) ∅ = U := by
    rw [← hU]
    ext x
    have hmem_fold : ∀ M : List (Finset (Fin d)), x ∈ M.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ M, x ∈ A := by
      intro M
      induction M with
      | nil => simp
      | cons a m ihm => simp [ihm]
    rw [hmem_fold, Finset.mem_biUnion]
    constructor
    · rintro ⟨A, hAL, hxA⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hAL).1
      exact ⟨j, Finset.mem_univ j, hxA⟩
    · rintro ⟨j, -, hxSj⟩
      refine ⟨S j, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩, hxSj⟩
      exact decide_eq_true ⟨x, hxSj⟩
  have hLsum : ∀ σ : Fin d → ℤ,
      (L.map fun A => |∑ i ∈ A, σ i|).sum = ∑ j : Fin ℓ, |∑ i ∈ S j, σ i| := fun σ => by
    have haux : ∀ M : List (Finset (Fin d)),
        ((M.filter fun A => decide A.Nonempty).map fun A => |∑ i ∈ A, σ i|).sum =
          (M.map fun A => |∑ i ∈ A, σ i|).sum := by
      intro M
      induction M with
      | nil => simp
      | cons A M ihM =>
        by_cases hA : A.Nonempty
        · simp [hA, ihM]
        · rw [Finset.not_nonempty_iff_eq_empty] at hA
          simp [hA, ihM]
    rw [haux, List.map_map, ← Fin.sum_univ_def]
    rfl
  obtain ⟨L', hL'disj, hL'fold, hL'card, hL'sum⟩ :=
    clubbing_list T hT L.length L le_rfl hLdisj hLne hLlt (hLfold.symm ▸ hTU)
  refine ⟨L'.length, fun j => L'[j], ?_, ?_, fun j => hL'card _ (List.getElem_mem j.2),
    fun σ => ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.mp hL'disj i.1 j.1 i.2 j.2 h
    · exact (List.pairwise_iff_getElem.mp hL'disj j.1 i.1 j.2 i.2 h).symm
  · rw [← hLfold, ← hL'fold]
    ext x
    have hmem_fold : ∀ M : List (Finset (Fin d)), x ∈ M.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ M, x ∈ A := by
      intro M
      induction M with
      | nil => simp
      | cons a m ihm => simp [ihm]
    rw [hmem_fold, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, -, hx⟩
      exact ⟨L'[j], List.getElem_mem j.2, hx⟩
    · rintro ⟨A, hA, hx⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hA
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hx⟩
  · have hsum_eq : ∑ j : Fin L'.length, |∑ i ∈ L'[j], σ i| =
        (L'.map fun A => |∑ i ∈ A, σ i|).sum := by
      rw [← List.sum_ofFn (f := fun j : Fin L'.length => |∑ i ∈ L'[j], σ i|)]
      congr 1
      refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp
    rw [hsum_eq, ← hLsum σ]
    exact hL'sum σ

end Clubbing

/-! ### Claim 6 (`clm:sum-lb`, `main.tex:276-298`) -/

section ClaimSumLB

/-- **Claim 6 (`clm:sum-lb`, `main.tex:276-298`)** on any subset `U : Finset (Fin d)` of size
`|U| ≥ 2 ^ 17` and any `Δ ≥ 1`: for any partition `(S_1, …, S_ℓ)` of `U` with each
`|S_j| < |U| ^ (Δ / (Δ + 1))`,
`Pr[∑_j |w_{S_j}| < |U| ^ (1 / (Δ + 1)) / 10] ≤ |U| ^ (-|U| ^ (1 / (Δ + 1)) / 12)`. -/
theorem claim_sum_lb_subset {d ℓ Δ : ℕ} {U : Finset (Fin d)} (hΔ : 1 ≤ Δ)
    (hUcard : 2 ^ 17 ≤ U.card)
    (S : Fin ℓ → Finset (Fin d)) (hdisj : Pairwise (Disjoint on S))
    (hU : Finset.univ.biUnion S = U)
    (hlt : ∀ j, ((S j).card : ℝ) < (U.card : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))) :
    probUniform (fun σ : Fin d → Bool =>
      (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) <
        (U.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10) ≤
      (U.card : ℝ) ^ (-((U.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 12)) := by
  classical
  set D : ℝ := (U.card : ℝ)
  have hDge : (2 : ℝ) ^ 17 ≤ D := by dsimp only [D]; exact_mod_cast hUcard
  have hDpos : 0 < D := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 17 by norm_num]
  have hD1 : 1 < D := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 17 by norm_num]
  have hΔpos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  set T : ℝ := D ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))
  set M : ℝ := D ^ (1 / ((Δ : ℝ) + 1))
  have hTpos : 0 < T := Real.rpow_pos_of_pos hDpos _
  have hMpos : 0 < M := Real.rpow_pos_of_pos hDpos _
  have hTM : T * M = D := by
    rw [← Real.rpow_add hDpos]
    have hexp : (Δ : ℝ) / ((Δ : ℝ) + 1) + 1 / ((Δ : ℝ) + 1) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hTD : T < D := by
    conv_rhs => rw [← Real.rpow_one D]
    refine Real.rpow_lt_rpow_of_exponent_lt hD1 ?_
    rw [div_lt_one hΔpos]
    linarith
  -- Step 1: Apply the clubbing procedure.
  obtain ⟨ℓ', S', hdisj', hU', hcard', hsum_le⟩ :=
    exists_clubbed_partition hTpos hTD S hdisj hU hlt
  have hmono_event :
      probUniform (fun σ : Fin d → Bool =>
        (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) < M / 10) ≤
      probUniform (fun σ : Fin d → Bool =>
        (∑ j : Fin ℓ', |∑ i ∈ S' j, signVal (σ i)| : ℝ) < M / 10) := by
    refine probUniform_mono fun σ hσ => lt_of_le_of_lt ?_ hσ
    exact_mod_cast hsum_le (fun i => signVal (σ i))
  refine hmono_event.trans ?_
  -- Step 2: Deduce `(2 / 3) * M < ℓ'` and `|S' j| ≥ D ^ (1 / 2) / 2`.
  have hsum_cards : ∑ j : Fin ℓ', ((S' j).card : ℝ) = D := by
    have : ∑ j : Fin ℓ', (S' j).card = U.card := by
      rw [← Finset.card_biUnion (hdisj'.set_pairwise _), hU']
    dsimp only [D]
    exact_mod_cast this
  have hℓ'_gt : (2 / 3 : ℝ) * M < (ℓ' : ℝ) := by
    have hup : D < (ℓ' : ℝ) * (3 * T / 2) := by
      have hneℓ : 0 < ℓ' := by
        by_contra h0
        have hℓ0 : ℓ' = 0 := by omega
        subst hℓ0
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum_cards
        linarith
      have hlt_sum : ∑ j : Fin ℓ', ((S' j).card : ℝ) < ∑ _j : Fin ℓ', (3 * T / 2) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hneℓ⟩⟩)
          fun j _ => (hcard' j).2
      simpa [hsum_cards] using hlt_sum
    have hmul : (2 / 3 : ℝ) * M * (3 * T / 2) = D := by
      calc (2 / 3 : ℝ) * M * (3 * T / 2) = T * M := by ring
        _ = D := hTM
    nlinarith
  -- Step 3: On the event `∑ |w_{S'_j}| < M / 10`, at least `(17 / 20) * ℓ'` sets have sum `0`.
  let goodSubsets : Finset (Finset (Fin ℓ')) :=
    Finset.univ.filter fun A => (17 / 20 : ℝ) * (ℓ' : ℝ) ≤ (A.card : ℝ)
  have hcover : ∀ σ : Fin d → Bool,
      (∑ j : Fin ℓ', |∑ i ∈ S' j, signVal (σ i)| : ℝ) < M / 10 →
      ∃ A ∈ goodSubsets, ∀ j ∈ A, ∑ i ∈ S' j, signVal (σ i) = 0 := by
    intro σ hσ
    let Z : Finset (Fin ℓ') := Finset.univ.filter fun j => ∑ i ∈ S' j, signVal (σ i) = 0
    refine ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, ?_⟩,
      fun j hj => (Finset.mem_filter.mp hj).2⟩
    have hnz : ((Zᶜ : Finset (Fin ℓ')).card : ℝ) ≤
        (∑ j : Fin ℓ', |∑ i ∈ S' j, signVal (σ i)| : ℝ) := by
      have h1 : (Zᶜ : Finset (Fin ℓ')).card ≤
          (∑ j : Fin ℓ', (∑ i ∈ S' j, signVal (σ i)).natAbs) := by
        calc (Zᶜ : Finset (Fin ℓ')).card
            = ∑ _j ∈ Zᶜ, 1 := by simp
          _ ≤ ∑ j ∈ Zᶜ, (∑ i ∈ S' j, signVal (σ i)).natAbs := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hne0 : ∑ i ∈ S' j, signVal (σ i) ≠ 0 := by
                simpa [Z] using hj
              exact Int.natAbs_pos.mpr hne0
          _ ≤ ∑ j : Fin ℓ', (∑ i ∈ S' j, signVal (σ i)).natAbs :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2 : ((∑ j : Fin ℓ', (∑ i ∈ S' j, signVal (σ i)).natAbs : ℕ) : ℝ) =
          (∑ j : Fin ℓ', |∑ i ∈ S' j, signVal (σ i)| : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Int.cast_sum]
        rcases Int.natAbs_eq (∑ i ∈ S' j, signVal (σ i)) with h | h
        · have hz : (0 : ℝ) ≤ (∑ i ∈ S' j, signVal (σ i) : ℤ) := by
            exact_mod_cast (h ▸ Int.natCast_nonneg _)
          rw [abs_of_nonneg hz, ← Int.cast_natCast (R := ℝ), ← h]
        · have hz : ((∑ i ∈ S' j, signVal (σ i) : ℤ) : ℝ) ≤ 0 := by
            have : (∑ i ∈ S' j, signVal (σ i) : ℤ) ≤ 0 := by omega
            exact_mod_cast this
          rw [abs_of_nonpos hz, ← Int.cast_natCast (R := ℝ)]
          have hneg : ((∑ i ∈ S' j, signVal (σ i)).natAbs : ℤ) =
              -(∑ i ∈ S' j, signVal (σ i) : ℤ) := by omega
          rw [hneg, Int.cast_neg]
      exact (Nat.cast_le.mpr h1).trans_eq h2
    have hcomp : (Z.card : ℝ) + ((Zᶜ : Finset (Fin ℓ')).card : ℝ) = (ℓ' : ℝ) := by
      have := Finset.card_add_card_compl Z
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    linarith
  -- Step 4: Bound each fixed subset `A ∈ goodSubsets` via independence and
  -- `probUniform_sum_eq_zero_le`.
  have hbase_le : ∀ j : Fin ℓ',
      probUniform (fun σ : Fin d → Bool => ∑ i ∈ S' j, signVal (σ i) = 0) ≤
        √2 / D ^ (1 / 4 : ℝ) := fun j => by
    have hTge : D ^ (1 / 2 : ℝ) ≤ T := by
      refine Real.rpow_le_rpow_of_exponent_le hD1.le ?_
      rw [div_le_div_iff₀ (by positivity) hΔpos]
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      linarith
    have hSj_ge : D ^ (1 / 2 : ℝ) / 2 ≤ (S' j).card := by linarith [(hcard' j).1]
    have hSj_ne : (S' j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hSj_ge
      have : (0 : ℝ) < D ^ (1 / 2 : ℝ) / 2 := by positivity
      linarith
    refine (probUniform_sum_eq_zero_le (S' j) hSj_ne).trans ?_
    have hsqrt_ge : D ^ (1 / 4 : ℝ) / √2 ≤ √((S' j).card : ℝ) := by
      have h1 : √(D ^ (1 / 2 : ℝ) / 2) ≤ √((S' j).card : ℝ) := Real.sqrt_le_sqrt hSj_ge
      refine le_trans ?_ h1
      rw [Real.sqrt_div (by positivity)]
      simp_rw [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hDpos.le]
      norm_num
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSj_ne.card_pos)) (by positivity)]
    have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge h2pos.le
    rw [mul_div_cancel₀ _ h2pos.ne'] at hmul
    linarith
  have hbase_le_one : √2 / D ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    rw [Real.sqrt_eq_rpow]
    have h4 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ 17) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    exact h4.trans (Real.rpow_le_rpow (by positivity) hDge (by norm_num))
  have hsub_prob : ∀ A ∈ goodSubsets,
      probUniform (fun σ : Fin d → Bool => ∀ j ∈ A, ∑ i ∈ S' j, signVal (σ i) = 0) ≤
        (√2 / D ^ (1 / 4 : ℝ)) ^ ((17 / 20 : ℝ) * (ℓ' : ℝ)) := by
    intro A hA
    let eA := A.equivFin
    have hdisjA : Pairwise (Disjoint on fun r : Fin A.card => S' (eA.symm r).1) :=
      fun r₁ r₂ hne => hdisj' (fun h => hne (eA.symm.injective (Subtype.ext h)))
    have hpeq : (fun σ : Fin d → Bool => ∀ j ∈ A, ∑ i ∈ S' j, signVal (σ i) = 0) =
        (fun σ : Fin d → Bool =>
          ∀ r : Fin A.card,
            (∑ i : S' (eA.symm r).1, signVal (σ i.1)) = 0) := by
      funext σ
      apply propext
      constructor
      · intro h r
        rw [Finset.sum_coe_sort _ (fun x => signVal (σ x))]
        exact h (eA.symm r).1 (eA.symm r).2
      · intro h j hj
        have hr := h (eA ⟨j, hj⟩)
        rw [Equiv.symm_apply_apply, Finset.sum_coe_sort _ (fun x => signVal (σ x))] at hr
        exact hr
    rw [hpeq, probUniform_disjoint_pi hdisjA (fun _ p => (∑ i, signVal (p i)) = 0)]
    have hprod_le : ∏ r : Fin A.card,
        probUniform (fun σ : Fin d → Bool => (∑ i : S' (eA.symm r).1, signVal (σ i.1)) = 0) ≤
        ∏ _r : Fin A.card, (√2 / D ^ (1 / 4 : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => probUniform_nonneg _) fun r _ => ?_
      have hterm : (fun σ : Fin d → Bool => (∑ i : S' (eA.symm r).1, signVal (σ i.1)) = 0) =
          (fun σ : Fin d → Bool => ∑ i ∈ S' (eA.symm r).1, signVal (σ i) = 0) := by
        funext σ
        rw [Finset.sum_coe_sort _ (fun x => signVal (σ x))]
      rw [hterm]
      exact hbase_le (eA.symm r).1
    refine hprod_le.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le_one
      (Finset.mem_filter.mp hA).2
  -- Step 5: Union bound over `goodSubsets` (at most `2 ^ ℓ'` subsets) and simplify exponent.
  calc probUniform (fun σ : Fin d → Bool =>
          (∑ j : Fin ℓ', |∑ i ∈ S' j, signVal (σ i)| : ℝ) < M / 10)
      ≤ probUniform (fun σ : Fin d → Bool =>
          ∃ A ∈ goodSubsets, ∀ j ∈ A, ∑ i ∈ S' j, signVal (σ i) = 0) :=
        probUniform_mono hcover
    _ ≤ ∑ A ∈ goodSubsets,
          probUniform (fun σ : Fin d → Bool => ∀ j ∈ A, ∑ i ∈ S' j, signVal (σ i) = 0) :=
        probUniform_exists_le goodSubsets _
    _ ≤ ∑ _A ∈ goodSubsets, (√2 / D ^ (1 / 4 : ℝ)) ^ ((17 / 20 : ℝ) * (ℓ' : ℝ)) :=
        Finset.sum_le_sum hsub_prob
    _ = (goodSubsets.card : ℝ) * (√2 / D ^ (1 / 4 : ℝ)) ^ ((17 / 20 : ℝ) * (ℓ' : ℝ)) := by
        simp
    _ ≤ (2 : ℝ) ^ ℓ' * (√2 / D ^ (1 / 4 : ℝ)) ^ ((17 / 20 : ℝ) * (ℓ' : ℝ)) := by
        have hgc : goodSubsets.card ≤ 2 ^ ℓ' := by
          calc goodSubsets.card ≤ Fintype.card (Finset (Fin ℓ')) := Finset.card_le_univ _
            _ = 2 ^ ℓ' := by simp
        gcongr
        exact_mod_cast hgc
    _ = ((2 : ℝ) ^ (57 / 40 : ℝ) / D ^ (17 / 80 : ℝ)) ^ (ℓ' : ℝ) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hDpos.le,
          ← Real.rpow_natCast (2 : ℝ) ℓ', ← mul_div_assoc, ← Real.rpow_add two_pos,
          Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul hDpos.le]
        congr 1 <;> congr 1 <;> ring
    _ ≤ (D ^ (-(1 / 8 : ℝ))) ^ (ℓ' : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (Nat.cast_nonneg ℓ')
        rw [div_le_iff₀ (by positivity), ← Real.rpow_add hDpos]
        have hexp : -(1 / 8 : ℝ) + 17 / 80 = 7 / 80 := by norm_num
        rw [hexp]
        calc (2 : ℝ) ^ (57 / 40 : ℝ)
            ≤ (2 : ℝ) ^ (119 / 80 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = ((2 : ℝ) ^ 17) ^ (7 / 80 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
              norm_num
          _ ≤ D ^ (7 / 80 : ℝ) := Real.rpow_le_rpow (by positivity) hDge (by norm_num)
    _ ≤ (D ^ (-(1 / 8 : ℝ))) ^ ((2 / 3 : ℝ) * M) := by
        have hDneg_le : D ^ (-(1 / 8 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hD1.le (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hDneg_le hℓ'_gt.le
    _ = D ^ (-(M / 12)) := by
        rw [← Real.rpow_mul hDpos.le]
        congr 1
        ring

/-- **Claim 6 (`clm:sum-lb`, `main.tex:276-281`)** on `[d]`: verbatim specialization of
`claim_sum_lb_subset` to `U = Finset.univ`. -/
theorem claim_sum_lb {d ℓ Δ : ℕ} (hΔ : 1 ≤ Δ) (hd : 2 ^ 17 ≤ d)
    (S : Fin ℓ → Finset (Fin d)) (hdisj : Pairwise (Disjoint on S))
    (hU : Finset.univ.biUnion S = Finset.univ)
    (hlt : ∀ j, ((S j).card : ℝ) < (d : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))) :
    probUniform (fun σ : Fin d → Bool =>
      (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) <
        (d : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10) ≤
      (d : ℝ) ^ (-((d : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 12)) := by
  simpa using claim_sum_lb_subset hΔ (U := Finset.univ) (by simpa using hd) S hdisj hU
    (by simpa using hlt)

end ClaimSumLB

/-! ### Claim 10 (`clm:sum-lb-easy`, `main.tex:359-372`) -/

section ClaimSumLBEasy

/-- Elementary bound `Real.logb 2 3 < 8 / 5` (since `3 ^ 5 = 243 < 256 = 2 ^ 8`). -/
private theorem logb_two_three_lt : Real.logb 2 3 < 8 / 5 := by
  rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)]
  have h : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- **Claim 10 (`clm:sum-lb-easy`, `main.tex:359-372`)** in base-2 logarithm form:
for `d ≥ 2 ^ 21`, any partition `(S_1, …, S_ℓ)` of `Fin d` satisfying
`(1 / 3) ^ j * d ≤ |S_j| ≤ (2 / 3) ^ j * d` for all `j ∈ [ℓ]` and `|S_ℓ| = 1` satisfies
`Pr[∑_j |w_{S_j}| < log₂ d / 10] ≤ d ^ (-log₂ d / 60)`. -/
theorem claim_sum_lb_easy {d ℓ : ℕ} (hd : 2 ^ 21 ≤ d) (hℓpos : 0 < ℓ)
    (S : Fin ℓ → Finset (Fin d)) (hdisj : Pairwise (Disjoint on S))
    (hlower : ∀ j : Fin ℓ, (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * d ≤ (S j).card)
    (hlast : (S ⟨ℓ - 1, by omega⟩).card = 1) :
    probUniform (fun σ : Fin d → Bool =>
      (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) < Real.logb 2 d / 10) ≤
      (d : ℝ) ^ (-(Real.logb 2 d / 60)) := by
  classical
  set D : ℝ := (d : ℝ)
  have hDge : (2 : ℝ) ^ 21 ≤ D := by dsimp only [D]; exact_mod_cast hd
  have hDpos : 0 < D := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 21 by norm_num]
  have hD1 : 1 < D := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 21 by norm_num]
  set L : ℝ := Real.logb 2 D
  have hLge : (21 : ℝ) ≤ L := by
    calc (21 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (21 : ℝ)) := (Real.logb_rpow two_pos one_lt_two.ne').symm
      _ ≤ Real.logb 2 D := Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by simpa [Real.rpow_natCast] using hDge)
  have hlog3_gt : (5 / 8 : ℝ) * L < Real.logb 3 D := by
    have h3pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have h2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hDlog : 0 < Real.log D := Real.log_pos hD1
    have hratio : Real.log 3 / Real.log 2 < 8 / 5 := logb_two_three_lt
    rw [div_lt_iff₀ h2pos] at hratio
    simp only [L, Real.logb]
    rw [mul_div_assoc', div_lt_div_iff₀ h2pos h3pos]
    nlinarith
  have hlog3_le : Real.logb 3 D ≤ L := by
    have h2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have h3pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hDlog : 0 < Real.log D := Real.log_pos hD1
    simp only [L, Real.logb]
    exact div_le_div_of_nonneg_left hDlog.le h2pos (Real.log_le_log two_pos (by norm_num))
  -- From `(1 / 3) ^ ℓ * d ≤ |S_{ℓ-1}| = 1`, deduce `Real.logb 3 D ≤ ℓ`.
  have hℓ_ge : Real.logb 3 D ≤ (ℓ : ℝ) := by
    have hlow := hlower ⟨ℓ - 1, by omega⟩
    rw [hlast, Nat.cast_one, show ℓ - 1 + 1 = ℓ by omega] at hlow
    have hD_le_pow : D ≤ (3 : ℝ) ^ ℓ := by
      rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at hlow
      exact hlow
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hDpos hD_le_pow
    simpa [Real.logb_pow] using h1
  -- Restrict attention to the first `m = ⌊(1 / 2) * log_3 d⌋` parts.
  let m : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.logb 3 D)
  have hm_le_half : (m : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 3 D :=
    Nat.floor_le (by linarith)
  have hm_gt : (5 / 16 : ℝ) * L - 1 < (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.logb 3 D)
    linarith
  have hm_le_ℓ : m ≤ ℓ := by
    have : (m : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  -- Every `j < m` has `|S j| ≥ D ^ (1 / 2)`, hence `Pr[w_{S j} = 0] ≤ D ^ (-1 / 4)`.
  have hprob_j : ∀ r : Fin m,
      probUniform (fun σ : Fin d → Bool =>
        ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) = 0) ≤ D ^ (-(1 / 4 : ℝ)) := by
    intro r
    have hr_le : ((r : ℕ) + 1 : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 3 D := by
      have : ((r : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast r.2
      exact this.trans hm_le_half
    have h3pow : (3 : ℝ) ^ ((r : ℕ) + 1) ≤ D ^ (1 / 2 : ℝ) := by
      calc (3 : ℝ) ^ ((r : ℕ) + 1)
          = (3 : ℝ) ^ (((r : ℕ) + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (3 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 3 D) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hr_le)
        _ = ((3 : ℝ) ^ Real.logb 3 D) ^ (1 / 2 : ℝ) := by
            rw [mul_comm, Real.rpow_mul (by norm_num)]
        _ = D ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hDpos]
    have hcard_ge : D ^ (1 / 2 : ℝ) ≤ ((S (Fin.castLE hm_le_ℓ r)).card : ℝ) := by
      have hlow := hlower (Fin.castLE hm_le_ℓ r)
      simp only [Fin.val_castLE, one_div, inv_pow] at hlow
      have hdiv : D / (3 : ℝ) ^ ((r : ℕ) + 1) ≤ ((S (Fin.castLE hm_le_ℓ r)).card : ℝ) := by
        rwa [inv_mul_eq_div] at hlow
      have hDhalf : D ^ (1 / 2 : ℝ) ≤ D / (3 : ℝ) ^ ((r : ℕ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        calc D ^ (1 / 2 : ℝ) * (3 : ℝ) ^ ((r : ℕ) + 1)
            ≤ D ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) := by gcongr
          _ = D := by rw [← Real.rpow_add hDpos]; norm_num
      exact hDhalf.trans hdiv
    have hne : (S (Fin.castLE hm_le_ℓ r)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard_ge
      have : (0 : ℝ) < D ^ (1 / 2 : ℝ) := by positivity
      linarith
    refine (probUniform_sum_eq_zero_le _ hne).trans ?_
    have hsqrt_ge : D ^ (1 / 4 : ℝ) ≤ √((S (Fin.castLE hm_le_ℓ r)).card : ℝ) := by
      have := Real.sqrt_le_sqrt hcard_ge
      rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hDpos.le,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at this
    calc 1 / √((S (Fin.castLE hm_le_ℓ r)).card : ℝ)
        ≤ 1 / D ^ (1 / 4 : ℝ) := one_div_le_one_div_of_le (by positivity) hsqrt_ge
      _ = D ^ (-(1 / 4 : ℝ)) := by rw [one_div, Real.rpow_neg hDpos.le]
  -- Threshold `k₀ = 2 + L / 15`: any `σ` with `∑ |w_{S j}| < L / 10` has `≥ k₀` zero sums in `m`.
  set k₀ : ℝ := 2 + L / 15
  let goodSubsets : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun A => k₀ ≤ (A.card : ℝ)
  have hcover : ∀ σ : Fin d → Bool,
      (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) < L / 10 →
      ∃ A ∈ goodSubsets, ∀ r ∈ A, ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) = 0 := by
    intro σ hσ
    let Z : Finset (Fin m) :=
      Finset.univ.filter fun r => ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) = 0
    refine ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, ?_⟩,
      fun r hr => (Finset.mem_filter.mp hr).2⟩
    have hnz : ((Zᶜ : Finset (Fin m)).card : ℝ) ≤
        (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) := by
      have h1 : (Zᶜ : Finset (Fin m)).card ≤
          ∑ r : Fin m, (∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i)).natAbs := by
        calc (Zᶜ : Finset (Fin m)).card
            = ∑ _r ∈ Zᶜ, 1 := by simp
          _ ≤ ∑ r ∈ Zᶜ, (∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i)).natAbs := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hne0 : ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) ≠ 0 := by
                simpa [Z] using hr
              exact Int.natAbs_pos.mpr hne0
          _ ≤ ∑ r : Fin m, (∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i)).natAbs :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2 : ∑ r : Fin m, (∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i)).natAbs ≤
          ∑ j : Fin ℓ, (∑ i ∈ S j, signVal (σ i)).natAbs := by
        rw [← Finset.sum_image (f := fun j => (∑ i ∈ S j, signVal (σ i)).natAbs)
          (g := Fin.castLE hm_le_ℓ) (fun _ _ _ _ h => Fin.castLE_injective hm_le_ℓ h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h3 : ((∑ j : Fin ℓ, (∑ i ∈ S j, signVal (σ i)).natAbs : ℕ) : ℝ) =
          (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Int.cast_sum]
        rcases Int.natAbs_eq (∑ i ∈ S j, signVal (σ i)) with h | h
        · have hz : (0 : ℝ) ≤ (∑ i ∈ S j, signVal (σ i) : ℤ) := by
            exact_mod_cast (h ▸ Int.natCast_nonneg _)
          rw [abs_of_nonneg hz, ← Int.cast_natCast (R := ℝ), ← h]
        · have hz : ((∑ i ∈ S j, signVal (σ i) : ℤ) : ℝ) ≤ 0 := by
            have : (∑ i ∈ S j, signVal (σ i) : ℤ) ≤ 0 := by omega
            exact_mod_cast this
          rw [abs_of_nonpos hz, ← Int.cast_natCast (R := ℝ)]
          have hneg : ((∑ i ∈ S j, signVal (σ i)).natAbs : ℤ) =
              -(∑ i ∈ S j, signVal (σ i) : ℤ) := by omega
          rw [hneg, Int.cast_neg]
      exact (Nat.cast_le.mpr (h1.trans h2)).trans_eq h3
    have hcomp : (Z.card : ℝ) + ((Zᶜ : Finset (Fin m)).card : ℝ) = (m : ℝ) := by
      have := Finset.card_add_card_compl Z
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    dsimp only [k₀]
    linarith
  have hsub_prob : ∀ A ∈ goodSubsets,
      probUniform (fun σ : Fin d → Bool =>
        ∀ r ∈ A, ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) = 0) ≤
        (D ^ (-(1 / 4 : ℝ))) ^ k₀ := by
    intro A hA
    let eA := A.equivFin
    have hdisjA : Pairwise (Disjoint on fun t : Fin A.card =>
        S (Fin.castLE hm_le_ℓ (eA.symm t).1)) := fun t₁ t₂ hne =>
      hdisj (fun h => hne (eA.symm.injective (Subtype.ext (Fin.castLE_injective hm_le_ℓ h))))
    have hpeq : (fun σ : Fin d → Bool =>
          ∀ r ∈ A, ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) = 0) =
        (fun σ : Fin d → Bool =>
          ∀ t : Fin A.card,
            (∑ i : S (Fin.castLE hm_le_ℓ (eA.symm t).1), signVal (σ i.1)) = 0) := by
      funext σ
      apply propext
      constructor
      · intro h t
        rw [Finset.sum_coe_sort _ (fun x => signVal (σ x))]
        exact h (eA.symm t).1 (eA.symm t).2
      · intro h r hr
        have ht := h (eA ⟨r, hr⟩)
        rw [Equiv.symm_apply_apply, Finset.sum_coe_sort _ (fun x => signVal (σ x))] at ht
        exact ht
    rw [hpeq, probUniform_disjoint_pi hdisjA (fun _ p => (∑ i, signVal (p i)) = 0)]
    have hprod_le : ∏ t : Fin A.card,
        probUniform (fun σ : Fin d → Bool =>
          (∑ i : S (Fin.castLE hm_le_ℓ (eA.symm t).1), signVal (σ i.1)) = 0) ≤
        ∏ _t : Fin A.card, D ^ (-(1 / 4 : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => probUniform_nonneg _) fun t _ => ?_
      have hterm : (fun σ : Fin d → Bool =>
            (∑ i : S (Fin.castLE hm_le_ℓ (eA.symm t).1), signVal (σ i.1)) = 0) =
          (fun σ : Fin d → Bool =>
            ∑ i ∈ S (Fin.castLE hm_le_ℓ (eA.symm t).1), signVal (σ i) = 0) := by
        funext σ
        rw [Finset.sum_coe_sort _ (fun x => signVal (σ x))]
      rw [hterm]
      exact hprob_j (eA.symm t).1
    refine hprod_le.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast]
    have hle1 : D ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hD1.le (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hle1 (Finset.mem_filter.mp hA).2
  have h2m_le : (2 : ℝ) ^ m ≤ D ^ (1 / 2 : ℝ) := by
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * L) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = ((2 : ℝ) ^ L) ^ (1 / 2 : ℝ) := by rw [mul_comm, Real.rpow_mul zero_le_two]
      _ = D ^ (1 / 2 : ℝ) := by rw [Real.rpow_logb two_pos one_lt_two.ne' hDpos]
  calc probUniform (fun σ : Fin d → Bool =>
          (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) < L / 10)
      ≤ probUniform (fun σ : Fin d → Bool =>
          ∃ A ∈ goodSubsets, ∀ r ∈ A, ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) = 0) :=
        probUniform_mono hcover
    _ ≤ ∑ A ∈ goodSubsets, probUniform (fun σ : Fin d → Bool =>
          ∀ r ∈ A, ∑ i ∈ S (Fin.castLE hm_le_ℓ r), signVal (σ i) = 0) :=
        probUniform_exists_le goodSubsets _
    _ ≤ ∑ _A ∈ goodSubsets, (D ^ (-(1 / 4 : ℝ))) ^ k₀ := Finset.sum_le_sum hsub_prob
    _ = (goodSubsets.card : ℝ) * (D ^ (-(1 / 4 : ℝ))) ^ k₀ := by simp
    _ ≤ (2 : ℝ) ^ m * (D ^ (-(1 / 4 : ℝ))) ^ k₀ := by
        have hgc : goodSubsets.card ≤ 2 ^ m := by
          calc goodSubsets.card ≤ Fintype.card (Finset (Fin m)) := Finset.card_le_univ _
            _ = 2 ^ m := by simp
        gcongr
        exact_mod_cast hgc
    _ ≤ D ^ (1 / 2 : ℝ) * (D ^ (-(1 / 4 : ℝ))) ^ k₀ := by gcongr
    _ = D ^ (-(L / 60)) := by
        rw [← Real.rpow_mul hDpos.le, ← Real.rpow_add hDpos]
        congr 1
        dsimp [k₀]
        ring

/-- Natural-logarithm corollary of Claim 10 (`clm:sum-lb-easy`), immediate since
`Real.log d ≤ Real.logb 2 d`. -/
theorem claim_sum_lb_easy_log {d ℓ : ℕ} (hd : 2 ^ 21 ≤ d) (hℓpos : 0 < ℓ)
    (S : Fin ℓ → Finset (Fin d)) (hdisj : Pairwise (Disjoint on S))
    (hlower : ∀ j : Fin ℓ, (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * d ≤ (S j).card)
    (hlast : (S ⟨ℓ - 1, by omega⟩).card = 1) :
    probUniform (fun σ : Fin d → Bool =>
      (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) < Real.log d / 10) ≤
      (d : ℝ) ^ (-(Real.log d / 60)) := by
  have hD1 : (1 : ℝ) < d := by
    have : 2 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos h2e
      _ = 1 := Real.log_exp 1
  have hlog_le : Real.log (d : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_pos hD1]
  have hmono :
      probUniform (fun σ : Fin d → Bool =>
        (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) < Real.log d / 10) ≤
      probUniform (fun σ : Fin d → Bool =>
        (∑ j : Fin ℓ, |∑ i ∈ S j, signVal (σ i)| : ℝ) < Real.logb 2 d / 10) :=
    probUniform_mono fun _ hσ => lt_of_lt_of_le hσ (by linarith)
  refine hmono.trans ?_
  refine (claim_sum_lb_easy hd hℓpos S hdisj hlower hlast).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hD1.le (by linarith)

end ClaimSumLBEasy

end Papers.arxiv_2205_00611
