module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darlison Nyirenda, Molatelo Rapudi, "Some
   consequences of Glaisher's map and a generalization of Sylvester's theorem",
   arXiv:2209.10274 (v1), https://arxiv.org/abs/2209.10274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10274.Defs

/-!
# Explicit Bijection for $(\mu, \gamma)$-Symmetric Partitions and Sylvester's Theorem

Explicit bijective theory of $(\mu, \gamma)$-symmetric partitions and Sylvester's self-conjugate
partition theorem for Nyirenda and Rapudi, *Some consequences of Glaisher's map and a
generalization of Sylvester's theorem* (`arXiv:2209.10274v3`). All declarations hold under
standard Lean axioms.

## Main declarations

* `muGammaBeta_sub_succ`, `muGammaToDistinctCongr`, `distinctCongrToMuGamma`,
  `muGammaSymmetricEquiv`, `partAt_muGammaSymmetricEquiv`, `partAt_muGammaSymmetricEquiv_symm`,
  `card_parts_muGammaSymmetricEquiv`, `order_muGammaSymmetricEquiv_symm`,
  `gCount_eq_distinctCongrCount`: explicit weight- and length-preserving bijection between
  $(\mu, \gamma)$-symmetric partitions and distinct congruence-restricted partitions for $\mu \ge 2$
  and bijective proof of Theorem 3.1.
* `isMuGammaSymmetric_two_zero_iff_selfConjugate`,
  `muGammaSymmetrics_two_zero_eq_selfConjugateSet`, `DistinctCongrSet_two_zero_eq_oddDistincts`,
  `sylvesterEquiv`, `sylvesterEquiv_val_eq_muGammaSymmetricEquiv`, `card_parts_sylvesterEquiv`,
  `partAt_sylvesterEquiv`, `sort_parts_sylvesterEquiv`, `bCount_two_two_eq_selfConjugateCount`:
  specialization at $(\mu, \gamma) = (2, 0)$, agreement with Sylvester's explicit bijection, and
  Sylvester's theorem.

## Source correspondence

* Section 2 (`main.tex`, , L205–212): Theorem 2.2 (Sylvester) and explicit
  bijection $\lambda \mapsto (2\lambda_1 - 1, 2\lambda_2 - 3, \ldots, 2\lambda_s - 2s + 1)$.
* Section 3.0 (`main.tex`, , L233–268): Theorem 3.1, equivalence
  between $(2, 0)$-symmetric partitions and self-conjugate partitions, and specialization to
  distinct odd parts.
* Subsection 3.1 (`main.tex`, , L270–304): forward map (L272–275), strict part
  gap (L277), Abel summation weight proof (L280–290), Remark 3.1 (L291–292), and inverse map
  (L293–304).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10274

open scoped Finset

/-! ### Sorted-List Partition Builders and Abel Summation Helpers -/

private def partitionOfList {n : ℕ} (l : List ℕ) (hpos : ∀ m ∈ l, 0 < m)
    (hsum : l.sum = n) : n.Partition where
  parts := l
  parts_pos hx := hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

private theorem sort_parts_partitionOfList {n : ℕ} (l : List ℕ) (hpos : ∀ m ∈ l, 0 < m)
    (hsum : l.sum = n) (hl : l.SortedGE) :
    (partitionOfList l hpos hsum).parts.sort (· ≥ ·) = l :=
  List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE hl
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·)))

private theorem partition_eq_of_sort_eq {n : ℕ} {p q : n.Partition}
    (h : p.parts.sort (· ≥ ·) = q.parts.sort (· ≥ ·)) : p = q := by
  ext1
  rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·), h]

private theorem mem_expectedTail_bounds {μ γ s m : ℕ} {f : ℕ → ℕ}
    (hm : m ∈ expectedTail μ γ s f) : 1 ≤ m ∧ m ≤ s := by
  have hpos : 0 < (expectedTail μ γ s f).count m := List.count_pos_iff.mpr hm
  refine ⟨?_, ?_⟩
  · by_contra! h0
    have hm0 : m = 0 := by omega
    subst hm0
    rw [count_expectedTail_zero] at hpos
    omega
  · by_contra! hgt
    rw [count_expectedTail_of_lt μ γ s f hgt] at hpos
    omega

private theorem expectedTail_congr (μ γ s : ℕ) {f g : ℕ → ℕ}
    (hfg : ∀ i ∈ Finset.Icc 1 s, f i = g i) :
    expectedTail μ γ s f = expectedTail μ γ s g := by
  refine List.Perm.eq_of_sortedGE (expectedTail_sortedGE μ γ s f)
    (expectedTail_sortedGE μ γ s g) (List.perm_iff_count.mpr fun m ↦ ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [count_expectedTail_zero]
  · rcases lt_trichotomy m s with hlt | rfl | hgt
    · rw [count_expectedTail_of_pos_of_lt μ γ s f hm_pos hlt,
        count_expectedTail_of_pos_of_lt μ γ s g hm_pos hlt,
        hfg m (Finset.mem_Icc.mpr ⟨hm_pos, hlt.le⟩),
        hfg (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hlt⟩)]
    · rw [count_expectedTail_self μ γ hm_pos f, count_expectedTail_self μ γ hm_pos g,
        hfg m (Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩)]
    · rw [count_expectedTail_of_lt μ γ s f hgt, count_expectedTail_of_lt μ γ s g hgt]

private theorem antitone_on_Icc_of_step {s : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ j ∈ Finset.Ico 1 s, f (j + 1) ≤ f j) {i k : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) (hks : k ≤ s) : f k ≤ f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  induction d with
  | zero => simp
  | succ d ih =>
    exact (hstep (i + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).trans (ih (by omega) (by omega))

private theorem abel_sum_int (M G : ℤ) {s : ℕ} (hs : 1 ≤ s) (F : ℕ → ℤ) :
    (∑ i ∈ Finset.Icc 1 s, F i) + (s : ℤ) * ((M - 1) * (F s - s) + G) +
        ∑ j ∈ Finset.Ico 1 s, (j : ℤ) * ((M - 1) * (F j - F (j + 1) + 1) - 1) =
      ∑ i ∈ Finset.Icc 1 s, (M * (F i - i) + 1 + G) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero =>
    have h1 : Finset.Icc (1 : ℕ) (1 + 0) = {1} := by decide
    have h2 : Finset.Ico (1 : ℕ) (1 + 0) = ∅ := by decide
    simp only [h1, h2, Finset.sum_singleton, Finset.sum_empty, Nat.add_zero, Nat.cast_one]
    ring
  | succ k ih =>
    have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico 1 (1 + (k + 1)) = insert (1 + k) (Finset.Ico 1 (1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), show 1 + (k + 1) = 1 + k + 1 by omega]
    have ih' := ih (by omega); push_cast at ih' ⊢
    linarith [show (F (1 + k + 1) +
        (1 + (k : ℤ) + 1) * ((M - 1) * (F (1 + k + 1) - (1 + (k : ℤ) + 1)) + G) +
        (1 + (k : ℤ)) * ((M - 1) * (F (1 + k) - F (1 + k + 1) + 1) - 1)) -
        (1 + (k : ℤ)) * ((M - 1) * (F (1 + k) - (1 + (k : ℤ))) + G) =
        M * (F (1 + k + 1) - (1 + (k : ℤ) + 1)) + 1 + G by ring]

private theorem sum_head_add_expectedTail {μ : ℕ} (hμ : 2 ≤ μ) (γ s : ℕ) (f : ℕ → ℕ)
    (hfs : 1 ≤ s → s ≤ f s) (hstep : ∀ j ∈ Finset.Ico 1 s, f (j + 1) ≤ f j) :
    (∑ i ∈ Finset.Icc 1 s, f i) + (expectedTail μ γ s f).sum =
      ∑ i ∈ Finset.Icc 1 s, (μ * (f i - i) + 1 + γ) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [sum_expectedTail μ γ hs f, ← add_assoc]
    refine Int.ofNat.inj ?_
    have hfi : ∀ i ∈ Finset.Icc 1 s, i ≤ f i := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact hi.2.trans ((hfs hs).trans (antitone_on_Icc_of_step hstep hi.1 hi.2 le_rfl))
    have hcast_lhs : (↑((∑ i ∈ Finset.Icc 1 s, f i) + s * ((μ - 1) * (f s - s) + γ) +
          ∑ j ∈ Finset.Ico 1 s, j * ((μ - 1) * (f j - f (j + 1) + 1) - 1)) : ℤ) =
        (∑ i ∈ Finset.Icc 1 s, (f i : ℤ)) +
          (s : ℤ) * (((μ : ℤ) - 1) * ((f s : ℤ) - s) + γ) +
          ∑ j ∈ Finset.Ico 1 s,
            (j : ℤ) * (((μ : ℤ) - 1) * ((f j : ℤ) - f (j + 1) + 1) - 1) := by
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ μ), Nat.cast_sub (hfs hs)]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub (Nat.mul_pos (by omega) (by omega))]
      have hsub1 : ((μ - 1 : ℕ) : ℤ) = (μ : ℤ) - 1 := Nat.cast_sub (by omega)
      have hsub2 : ((f j - f (j + 1) : ℕ) : ℤ) = (f j : ℤ) - f (j + 1) := Nat.cast_sub (hstep j hj)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub1, hsub2]
    have hcast_rhs : (↑(∑ i ∈ Finset.Icc 1 s, (μ * (f i - i) + 1 + γ)) : ℤ) =
        ∑ i ∈ Finset.Icc 1 s, ((μ : ℤ) * ((f i : ℤ) - i) + 1 + γ) := by
      push_cast; exact Finset.sum_congr rfl fun i hi ↦ by rw [Nat.cast_sub (hfi i hi)]
    change (↑((∑ i ∈ Finset.Icc 1 s, f i) + s * ((μ - 1) * (f s - s) + γ) +
        ∑ j ∈ Finset.Ico 1 s, j * ((μ - 1) * (f j - f (j + 1) + 1) - 1)) : ℤ) =
      ↑(∑ i ∈ Finset.Icc 1 s, (μ * (f i - i) + 1 + γ))
    rw [hcast_lhs, hcast_rhs]; exact abel_sum_int μ γ hs (fun i ↦ (f i : ℤ))

private theorem sum_range_add_one {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → M) :
    (∑ i ∈ Finset.range s, g (i + 1)) = ∑ i ∈ Finset.Icc 1 s, g i := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm 1 i]

private theorem list_sum_map_range (s : ℕ) (g : ℕ → ℕ) :
    ((List.range s).map g).sum = ∑ i ∈ Finset.range s, g i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ]

/-! ### Explicit Bijection for $(\mu, \gamma)$-Symmetric Partitions -/

/-- Consecutive part difference identity for the image of a partition under
`i ↦ μ * (partAt lam i - i) + 1 + γ`. -/
theorem muGammaBeta_sub_succ {n : ℕ} (μ γ : ℕ) (lam : n.Partition) {i : ℕ}
    (hi : 1 ≤ i) (hs : i + 1 ≤ order lam) :
    (μ * (partAt lam i - i) + 1 + γ) - (μ * (partAt lam (i + 1) - (i + 1)) + 1 + γ) =
      μ * (partAt lam i - partAt lam (i + 1)) + μ := by
  have h1 : i + 1 ≤ partAt lam (i + 1) := (le_order_iff_le_partAt (by omega)).mp hs
  have h2 : partAt lam (i + 1) ≤ partAt lam i := partAt_antitone lam hi (by omega)
  have hsub : partAt lam i - i = (partAt lam i - partAt lam (i + 1)) +
      (partAt lam (i + 1) - (i + 1)) + 1 := by omega
  rw [hsub, show μ * ((partAt lam i - partAt lam (i + 1)) +
      (partAt lam (i + 1) - (i + 1)) + 1) =
    (μ * (partAt lam i - partAt lam (i + 1)) + μ) + μ * (partAt lam (i + 1) - (i + 1)) by ring]
  omega

private def betaList (μ γ : ℕ) {n : ℕ} (lam : n.Partition) : List ℕ :=
  (List.range (order lam)).map fun i ↦ μ * (partAt lam (i + 1) - (i + 1)) + 1 + γ

private theorem betaList_pairwise_gt {μ : ℕ} (hμ : 1 ≤ μ) (γ : ℕ) {n : ℕ} (lam : n.Partition) :
    (betaList μ γ lam).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [betaList, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range] at hi hj ⊢
  obtain ⟨d, hd, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hstep_all : ∀ k : ℕ, k + 1 < order lam →
      μ * (partAt lam (k + 1 + 1) - (k + 1 + 1)) + 1 + γ <
        μ * (partAt lam (k + 1) - (k + 1)) + 1 + γ := fun k hk ↦ by
    have hdiff := muGammaBeta_sub_succ μ γ lam (i := k + 1) (by omega) (by omega)
    have hpos : 0 < μ * (partAt lam (k + 1) - partAt lam (k + 1 + 1)) + μ := by omega
    omega
  have hchain : ∀ t : ℕ, i + t < order lam → 0 < t →
      μ * (partAt lam (i + t + 1) - (i + t + 1)) + 1 + γ <
        μ * (partAt lam (i + 1) - (i + 1)) + 1 + γ := by
    intro t; induction t with
    | zero => intro _ h0; omega
    | succ t ih =>
      intro ht _
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact hstep_all i ht
      · rw [show i + (t + 1) + 1 = i + t + 1 + 1 by omega]
        exact (hstep_all (i + t) ht).trans (ih (by omega) htpos)
  exact hchain (d + 1) hj (Nat.succ_pos d)

private theorem sum_betaList {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {lam : n.Partition}
    (hlam : IsMuGammaSymmetric μ γ lam) : (betaList μ γ lam).sum = n := by
  have hsplit := congrArg List.sum (take_order_append_tailList lam)
  rw [List.sum_append, take_order_sort_parts, (isMuGammaSymmetric_def μ γ lam).mp hlam] at hsplit
  have hrhs : (lam.parts.sort (· ≥ ·)).sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, lam.parts_sum]
  rw [hrhs] at hsplit
  have hhead : ((List.range (order lam)).map fun i ↦ partAt lam (i + 1)).sum =
      ∑ i ∈ Finset.Icc 1 (order lam), partAt lam i := by
    rw [list_sum_map_range]; exact sum_range_add_one _ _
  have hbeta : (betaList μ γ lam).sum =
      ∑ i ∈ Finset.Icc 1 (order lam), (μ * (partAt lam i - i) + 1 + γ) := by
    change ((List.range (order lam)).map
        (fun i ↦ μ * (partAt lam (i + 1) - (i + 1)) + 1 + γ)).sum =
      ∑ i ∈ Finset.Icc 1 (order lam), (μ * (partAt lam i - i) + 1 + γ)
    rw [list_sum_map_range]; exact sum_range_add_one _ (fun i ↦ μ * (partAt lam i - i) + 1 + γ)
  rw [hbeta, ← sum_head_add_expectedTail hμ γ (order lam) (partAt lam)
    (fun hs ↦ partAt_order_ge hs)
    (fun j hj ↦ partAt_antitone lam (Finset.mem_Ico.mp hj).1 (by omega)), ← hhead, hsplit]

private theorem betaList_pos {n : ℕ} (μ γ : ℕ) (lam : n.Partition) :
    ∀ m ∈ betaList μ γ lam, 0 < m := fun m hm ↦ by
  rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
  omega

/-- Forward map sending a `(μ, γ)`-symmetric partition `lam` to the distinct congruence-restricted
partition `(μ(λ₁ - 1) + 1 + γ, ..., μ(λ_s - s) + 1 + γ)`. -/
def muGammaToDistinctCongr {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (x : muGammaSymmetrics n μ γ) : DistinctCongrSet n μ γ :=
  ⟨partitionOfList (betaList μ γ x.1) (betaList_pos μ γ x.1)
    (sum_betaList hμ γ (mem_muGammaSymmetrics.mp x.2)), by
    rw [mem_distinctCongrSet_iff_exists]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · change ((betaList μ γ x.1 : Multiset ℕ)).Nodup
      exact Multiset.coe_nodup.mpr ((betaList_pairwise_gt (by omega) γ x.1).imp ne_of_gt)
    · change m ∈ (betaList μ γ x.1 : Multiset ℕ) at hm
      rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨i, _, rfl⟩
      exact ⟨partAt x.1 (i + 1) - (i + 1), by omega⟩⟩

theorem muGammaToDistinctCongr_def {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (x : muGammaSymmetrics n μ γ) :
    (muGammaToDistinctCongr hμ γ x).1.parts =
      ((List.range (order x.1)).map fun i ↦ μ * (partAt x.1 (i + 1) - (i + 1)) + 1 + γ :
        Multiset ℕ) := by rfl

private theorem sort_parts_muGammaToDistinctCongr {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (x : muGammaSymmetrics n μ γ) :
    (muGammaToDistinctCongr hμ γ x).1.parts.sort (· ≥ ·) = betaList μ γ x.1 :=
  sort_parts_partitionOfList (betaList μ γ x.1) (betaList_pos μ γ x.1)
    (sum_betaList hμ γ (mem_muGammaSymmetrics.mp x.2))
    ((betaList_pairwise_gt (by omega) γ x.1).imp le_of_lt).sortedGE

private def invHeadFn (μ γ : ℕ) {n : ℕ} (β : n.Partition) (i : ℕ) : ℕ :=
  i + (partAt β i - 1 - γ) / μ

private def invFullList (μ γ : ℕ) {n : ℕ} (β : n.Partition) : List ℕ :=
  ((List.range β.parts.card).map fun i ↦ invHeadFn μ γ β (i + 1)) ++
    expectedTail μ γ β.parts.card (invHeadFn μ γ β)

private theorem partAt_mem_parts_of_le {n : ℕ} (β : n.Partition) {i : ℕ}
    (hi1 : 1 ≤ i) (hiℓ : i ≤ β.parts.card) : partAt β i ∈ β.parts := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi1
  rw [add_comm 1 k, partAt_succ]
  have hklt : k < (β.parts.sort (· ≥ ·)).length := by rw [Multiset.length_sort]; omega
  rw [List.getD_eq_getElem _ _ hklt]
  exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hklt)

private theorem partAt_eq_mul_div_of_mem_distinctCongr {n μ : ℕ} (hμ : 1 ≤ μ) {γ : ℕ}
    {β : n.Partition} (hβ : β ∈ DistinctCongrSet n μ γ) {i : ℕ}
    (hi1 : 1 ≤ i) (hiℓ : i ≤ β.parts.card) :
    μ * ((partAt β i - 1 - γ) / μ) + 1 + γ = partAt β i := by
  obtain ⟨k, hk⟩ := (mem_distinctCongrSet_iff_exists.mp hβ).2 _ (partAt_mem_parts_of_le β hi1 hiℓ)
  have hsub : partAt β i - 1 - γ = μ * k := by omega
  rw [hsub, Nat.mul_div_cancel_left k (by omega)]
  omega

private theorem partAt_strict_anti_of_nodup {n : ℕ} {β : n.Partition} (hnod : β.parts.Nodup)
    {j : ℕ} (hj1 : 1 ≤ j) (hjℓ : j < β.parts.card) :
    partAt β (j + 1) < partAt β j := by
  have hle : partAt β (j + 1) ≤ partAt β j := partAt_antitone β hj1 (by omega)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj1
  have hsort_nodup : (β.parts.sort (· ≥ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact hnod
  have hk1 : k < (β.parts.sort (· ≥ ·)).length := by rw [Multiset.length_sort]; omega
  have hk2 : k + 1 < (β.parts.sort (· ≥ ·)).length := by rw [Multiset.length_sort]; omega
  have h1 : partAt β (1 + k) = (β.parts.sort (· ≥ ·))[k] := by
    rw [add_comm 1 k, partAt_succ, List.getD_eq_getElem _ _ hk1]
  have h2 : partAt β (1 + k + 1) = (β.parts.sort (· ≥ ·))[k + 1] := by
    rw [show 1 + k + 1 = (k + 1) + 1 by omega, partAt_succ, List.getD_eq_getElem _ _ hk2]
  rw [h1, h2] at heq
  exact absurd ((List.Nodup.getElem_inj_iff hsort_nodup).mp heq.symm) (by omega)

private theorem invHeadFn_step {n μ : ℕ} (hμ : 1 ≤ μ) {γ : ℕ} {β : n.Partition}
    (hβ : β ∈ DistinctCongrSet n μ γ) {j : ℕ} (hj : j ∈ Finset.Ico 1 β.parts.card) :
    invHeadFn μ γ β (j + 1) ≤ invHeadFn μ γ β j := by
  rw [Finset.mem_Ico] at hj
  have hlt := partAt_strict_anti_of_nodup (mem_DistinctCongrSet.mp hβ).1 hj.1 hj.2
  have eq1 := partAt_eq_mul_div_of_mem_distinctCongr hμ hβ hj.1 hj.2.le
  have eq2 := partAt_eq_mul_div_of_mem_distinctCongr hμ hβ (by omega : 1 ≤ j + 1) hj.2
  have hdiv_lt : (partAt β (j + 1) - 1 - γ) / μ < (partAt β j - 1 - γ) / μ := by
    by_contra! hge
    have := Nat.mul_le_mul_left μ hge
    omega
  dsimp [invHeadFn]
  omega

private theorem invFullList_sortedGE {n μ : ℕ} (hμ : 1 ≤ μ) {γ : ℕ} {β : n.Partition}
    (hβ : β ∈ DistinctCongrSet n μ γ) : (invFullList μ γ β).SortedGE := by
  rw [invFullList, List.sortedGE_append]
  refine ⟨?_, expectedTail_sortedGE μ γ _ _, fun x hx y hy ↦ ?_⟩
  · rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_range, List.getElem_map,
      List.getElem_range] at hi hj ⊢
    exact antitone_on_Icc_of_step (s := β.parts.card) (f := invHeadFn μ γ β)
      (fun k hk ↦ invHeadFn_step hμ hβ hk) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hyb := (mem_expectedTail_bounds hy).2
    have hle : invHeadFn μ γ β β.parts.card ≤ invHeadFn μ γ β (i + 1) :=
      antitone_on_Icc_of_step (s := β.parts.card) (f := invHeadFn μ γ β)
        (fun k hk ↦ invHeadFn_step hμ hβ hk) (by omega) (by omega) (by omega)
    have hge : β.parts.card ≤ invHeadFn μ γ β β.parts.card := by
      rw [invHeadFn]; exact Nat.le_add_right _ _
    omega

private theorem invFullList_pos {n : ℕ} (μ γ : ℕ) (β : n.Partition) :
    ∀ m ∈ invFullList μ γ β, 0 < m := fun m hm ↦ by
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
    rw [invHeadFn]; exact Nat.add_pos_left (Nat.succ_pos i) _
  · exact (mem_expectedTail_bounds h2).1

private theorem sum_invFullList {n μ : ℕ} (hμ : 2 ≤ μ) {γ : ℕ} {β : n.Partition}
    (hβ : β ∈ DistinctCongrSet n μ γ) : (invFullList μ γ β).sum = n := by
  rw [invFullList, List.sum_append, list_sum_map_range, sum_range_add_one]
  rw [sum_head_add_expectedTail hμ γ β.parts.card (invHeadFn μ γ β)
    (fun _ ↦ by rw [invHeadFn]; exact Nat.le_add_right _ _)
    (fun k hk ↦ invHeadFn_step (by omega) hβ hk)]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 β.parts.card, (μ * (invHeadFn μ γ β i - i) + 1 + γ) =
      ∑ i ∈ Finset.Icc 1 β.parts.card, partAt β i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hsub : invHeadFn μ γ β i - i = (partAt β i - 1 - γ) / μ := by
      rw [invHeadFn]; exact Nat.add_sub_cancel_left _ _
    rw [hsub]
    exact partAt_eq_mul_div_of_mem_distinctCongr (by omega) hβ hi.1 hi.2
  rw [hsum_eq, sum_partAt β]

private theorem order_partitionOf_invFullList {n μ : ℕ} (hμ : 2 ≤ μ) {γ : ℕ} {β : n.Partition}
    (hβ : β ∈ DistinctCongrSet n μ γ) :
    order (partitionOfList (invFullList μ γ β) (invFullList_pos μ γ β)
      (sum_invFullList hμ hβ)) = β.parts.card := by
  set lam := partitionOfList (invFullList μ γ β) (invFullList_pos μ γ β) (sum_invFullList hμ hβ)
  have hsort : lam.parts.sort (· ≥ ·) = invFullList μ γ β :=
    sort_parts_partitionOfList _ _ _ (invFullList_sortedGE (by omega) hβ)
  rcases Nat.eq_zero_or_pos β.parts.card with h0 | hpos
  · have hn0 : n = 0 := by
      rw [← β.parts_sum, Multiset.card_eq_zero.mp h0, Multiset.sum_zero]
    subst hn0; simp
  · refine le_antisymm ?_ ?_
    · by_contra! hgt
      have hle : β.parts.card + 1 ≤ partAt lam (β.parts.card + 1) :=
        (le_order_iff_le_partAt (by omega)).mp hgt
      rw [partAt_succ, hsort, invFullList] at hle
      have hlen : ((List.range β.parts.card).map fun i ↦ invHeadFn μ γ β (i + 1)).length =
          β.parts.card := by simp
      rw [List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self] at hle
      rcases htail : expectedTail μ γ β.parts.card (invHeadFn μ γ β) with _ | ⟨hd, tl⟩
      · simp [htail] at hle
      · rw [htail, List.getD_cons_zero] at hle
        have hbd := (mem_expectedTail_bounds (htail ▸ List.mem_cons_self)).2; omega
    · rw [le_order_iff_le_partAt hpos]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
      rw [hk, add_comm 1 k, partAt_succ, hsort, invFullList]
      have hlen : k < ((List.range β.parts.card).map fun i ↦ invHeadFn μ γ β (i + 1)).length := by
        rw [List.length_map, List.length_range]; omega
      rw [List.getD_append _ _ _ _ hlen, List.getD_eq_getElem _ _ hlen, List.getElem_map,
        List.getElem_range, ← add_comm 1 k, ← hk, invHeadFn]
      exact Nat.le_add_right _ _

private theorem partAt_partitionOf_invFullList {n μ : ℕ} (hμ : 2 ≤ μ) {γ : ℕ} {β : n.Partition}
    (hβ : β ∈ DistinctCongrSet n μ γ) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ β.parts.card) :
    partAt (partitionOfList (invFullList μ γ β) (invFullList_pos μ γ β)
      (sum_invFullList hμ hβ)) i = invHeadFn μ γ β i := by
  set lam := partitionOfList (invFullList μ γ β) (invFullList_pos μ γ β) (sum_invFullList hμ hβ)
  have hsort : lam.parts.sort (· ≥ ·) = invFullList μ γ β :=
    sort_parts_partitionOfList _ _ _ (invFullList_sortedGE (by omega) hβ)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi1
  have hlen : k < ((List.range β.parts.card).map fun j ↦ invHeadFn μ γ β (j + 1)).length := by
    simp; omega
  rw [add_comm 1 k, partAt_succ, hsort, invFullList, List.getD_append _ _ _ _ hlen,
    List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range, add_comm k 1]

/-- Inverse map sending a partition `β ∈ DistinctCongrSet n μ γ` of length `ℓ` to the
`(μ, γ)`-symmetric partition with head parts `i + (βᵢ - 1 - γ) / μ` (`1 ≤ i ≤ ℓ`). -/
def distinctCongrToMuGamma {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (y : DistinctCongrSet n μ γ) : muGammaSymmetrics n μ γ :=
  ⟨partitionOfList (invFullList μ γ y.1) (invFullList_pos μ γ y.1) (sum_invFullList hμ y.2), by
    rw [mem_muGammaSymmetrics, isMuGammaSymmetric_def]
    set lam := partitionOfList (invFullList μ γ y.1) (invFullList_pos μ γ y.1)
      (sum_invFullList hμ y.2)
    have hsort : lam.parts.sort (· ≥ ·) = invFullList μ γ y.1 :=
      sort_parts_partitionOfList _ _ _ (invFullList_sortedGE (by omega) y.2)
    have hord : order lam = y.1.parts.card := order_partitionOf_invFullList hμ y.2
    rw [tailList_def, hsort, hord]
    change (invFullList μ γ y.1).drop y.1.parts.card =
      expectedTail μ γ y.1.parts.card (partAt lam)
    have hlen : ((List.range y.1.parts.card).map fun i ↦ invHeadFn μ γ y.1 (i + 1)).length =
        y.1.parts.card := by simp
    rw [invFullList, List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le hlen.le, List.nil_append]
    exact expectedTail_congr μ γ y.1.parts.card fun i hi ↦
      (partAt_partitionOf_invFullList hμ y.2 (Finset.mem_Icc.mp hi).1
        (Finset.mem_Icc.mp hi).2).symm⟩

theorem distinctCongrToMuGamma_def {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (y : DistinctCongrSet n μ γ) :
    (distinctCongrToMuGamma hμ γ y).1.parts =
      ((((List.range y.1.parts.card).map fun i ↦ i + 1 + (partAt y.1 (i + 1) - 1 - γ) / μ) ++
        expectedTail μ γ y.1.parts.card (fun i ↦ i + (partAt y.1 i - 1 - γ) / μ)) :
          Multiset ℕ) := by rfl

private theorem sort_parts_distinctCongrToMuGamma {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (y : DistinctCongrSet n μ γ) :
    (distinctCongrToMuGamma hμ γ y).1.parts.sort (· ≥ ·) = invFullList μ γ y.1 :=
  sort_parts_partitionOfList (invFullList μ γ y.1) (invFullList_pos μ γ y.1)
    (sum_invFullList hμ y.2) (invFullList_sortedGE (by omega) y.2)

/-- Explicit bijection between `(μ, γ)`-symmetric partitions of `n` and partitions of `n` into
distinct parts congruent to `1 + γ (mod μ)` and at least `γ + 1`, for `2 ≤ μ`. -/
def muGammaSymmetricEquiv (n : ℕ) {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    muGammaSymmetrics n μ γ ≃ DistinctCongrSet n μ γ where
  toFun := muGammaToDistinctCongr hμ γ
  invFun := distinctCongrToMuGamma hμ γ
  left_inv x := by
    ext1; refine partition_eq_of_sort_eq ?_
    set y := muGammaToDistinctCongr hμ γ x
    have hy_sort : y.1.parts.sort (· ≥ ·) = betaList μ γ x.1 :=
      sort_parts_muGammaToDistinctCongr hμ γ x
    have hy_card : y.1.parts.card = order x.1 := by
      have := congrArg List.length hy_sort; simpa [betaList] using this
    rw [sort_parts_distinctCongrToMuGamma hμ γ y, invFullList, hy_card]
    have hfn : ∀ i ∈ Finset.Icc 1 (order x.1), invHeadFn μ γ y.1 i = partAt x.1 i := by
      intro i hi; rw [Finset.mem_Icc] at hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.1
      have hklt : k < (betaList μ γ x.1).length := by simp [betaList]; omega
      have hpart_y : partAt y.1 (1 + k) = μ * (partAt x.1 (1 + k) - (1 + k)) + 1 + γ := by
        rw [add_comm 1 k, partAt_succ, hy_sort, List.getD_eq_getElem _ _ hklt]; simp [betaList]
      have hge : 1 + k ≤ partAt x.1 (1 + k) := (le_order_iff_le_partAt (by omega)).mp hi.2
      rw [invHeadFn, hpart_y, show μ * (partAt x.1 (1 + k) - (1 + k)) + 1 + γ - 1 - γ =
          μ * (partAt x.1 (1 + k) - (1 + k)) by omega,
        Nat.mul_div_cancel_left _ (by omega)]; omega
    have hhead : ((List.range (order x.1)).map fun i ↦ invHeadFn μ γ y.1 (i + 1)) =
        (x.1.parts.sort (· ≥ ·)).take (order x.1) := by
      rw [take_order_sort_parts]
      refine List.map_congr_left fun i hi ↦ hfn (i + 1) ?_
      rw [List.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hhead, expectedTail_congr μ γ (order x.1) hfn,
      ← (isMuGammaSymmetric_def μ γ x.1).mp (mem_muGammaSymmetrics.mp x.2),
      take_order_append_tailList]
  right_inv y := by
    ext1; refine partition_eq_of_sort_eq ?_
    set x := distinctCongrToMuGamma hμ γ y
    rw [sort_parts_muGammaToDistinctCongr hμ γ x]
    have hx_ord : order x.1 = y.1.parts.card := order_partitionOf_invFullList hμ y.2
    refine List.ext_getElem (by simp [betaList, hx_ord]) fun i hi1 hi2 ↦ ?_
    simp only [betaList, hx_ord, List.getElem_map, List.getElem_range]
    have hi_le : i + 1 ≤ y.1.parts.card := by simp [betaList, hx_ord] at hi1; omega
    have hpx : partAt x.1 (i + 1) = invHeadFn μ γ y.1 (i + 1) :=
      partAt_partitionOf_invFullList hμ y.2 (by omega) hi_le
    have hsub : invHeadFn μ γ y.1 (i + 1) - (i + 1) = (partAt y.1 (i + 1) - 1 - γ) / μ := by
      rw [invHeadFn]; exact Nat.add_sub_cancel_left _ _
    rw [hpx, hsub, partAt_eq_mul_div_of_mem_distinctCongr (by omega) y.2 (by omega) hi_le,
      partAt_succ, List.getD_eq_getElem _ _ hi2]

theorem muGammaSymmetricEquiv_apply {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (x : muGammaSymmetrics n μ γ) :
    muGammaSymmetricEquiv n hμ γ x = muGammaToDistinctCongr hμ γ x := by rfl

theorem muGammaSymmetricEquiv_symm_apply {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (y : DistinctCongrSet n μ γ) :
    (muGammaSymmetricEquiv n hμ γ).symm y = distinctCongrToMuGamma hμ γ y := by rfl

@[simp] theorem card_parts_muGammaSymmetricEquiv {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (x : muGammaSymmetrics n μ γ) :
    (muGammaSymmetricEquiv n hμ γ x).1.parts.card = order x.1 := by
  have := congrArg List.length (sort_parts_muGammaToDistinctCongr hμ γ x)
  simpa [betaList, muGammaSymmetricEquiv_apply] using this

@[simp] theorem order_muGammaSymmetricEquiv_symm {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (y : DistinctCongrSet n μ γ) :
    order ((muGammaSymmetricEquiv n hμ γ).symm y).1 = y.1.parts.card :=
  order_partitionOf_invFullList hμ y.2

@[simp] theorem partAt_muGammaSymmetricEquiv {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (x : muGammaSymmetrics n μ γ) {i : ℕ} (hi1 : 1 ≤ i) (his : i ≤ order x.1) :
    partAt (muGammaSymmetricEquiv n hμ γ x).1 i = μ * (partAt x.1 i - i) + 1 + γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi1
  have hklt : k < (betaList μ γ x.1).length := by simp [betaList]; omega
  rw [add_comm 1 k, partAt_succ, muGammaSymmetricEquiv_apply,
    sort_parts_muGammaToDistinctCongr hμ γ x, List.getD_eq_getElem _ _ hklt]
  simp [betaList]

@[simp] theorem partAt_muGammaSymmetricEquiv_symm {n μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ)
    (y : DistinctCongrSet n μ γ) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ y.1.parts.card) :
    partAt ((muGammaSymmetricEquiv n hμ γ).symm y).1 i =
      i + (partAt y.1 i - 1 - γ) / μ :=
  partAt_partitionOf_invFullList hμ y.2 hi1 hiℓ

/-- **Theorem 3.1 (, bijective proof)**: for `n ≥ 0`, `2 ≤ μ`, and `γ ≥ 0`,
`g(n, μ, γ)` equals the number of partitions of `n` into distinct parts congruent to
`1 + γ (mod μ)` and at least `γ + 1`. -/
theorem gCount_eq_distinctCongrCount (n : ℕ) {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    gCount n μ γ = distinctCongrCount n μ γ := by
  rw [gCount_def, distinctCongrCount_def]
  exact Finset.card_eq_of_equiv (muGammaSymmetricEquiv n hμ γ)

/-! ### Self-Conjugacy at $(\mu, \gamma) = (2, 0)$ and Sylvester's Theorem -/

private theorem partAt_conjugate_eq_order_add_sum_tailList {n : ℕ} (lam : n.Partition) {m : ℕ}
    (hm1 : 1 ≤ m) (hms : m ≤ order lam) :
    partAt lam.conjugate m = order lam +
      ∑ k ∈ Finset.Icc m (order lam), (tailList lam).count k := by
  rw [partAt_conjugate lam hm1]
  have hcard : (lam.parts.filter (m ≤ ·)).card =
      ((lam.parts.sort (· ≥ ·)).filter (fun x ↦ decide (m ≤ x))).length := by
    conv_lhs => rw [← Multiset.sort_eq lam.parts (· ≥ ·)]
    rw [Multiset.filter_coe, Multiset.coe_card]
  rw [hcard, ← take_order_append_tailList lam, List.filter_append, List.length_append]
  have htake : (((lam.parts.sort (· ≥ ·)).take (order lam)).filter
      (fun x ↦ decide (m ≤ x))).length = order lam := by
    rw [List.filter_eq_self.mpr]
    · simp [order_le_card_parts lam]
    · intro x hx
      rw [take_order_sort_parts, List.mem_map] at hx
      rcases hx with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; simp only [decide_eq_true_eq]
      exact hms.trans ((partAt_order_ge (by omega)).trans
        (partAt_antitone lam (by omega) (by omega)))
  rw [htake]; congr 1
  have hlen : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x ∧ x ≤ order lam) →
      (l.filter (fun x ↦ decide (m ≤ x))).length =
        ∑ k ∈ Finset.Icc m (order lam), l.count k := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      have habd := hl a List.mem_cons_self
      have hsum_cons : ∑ k ∈ Finset.Icc m (order lam), (a :: l).count k =
          (∑ k ∈ Finset.Icc m (order lam), l.count k) +
            ∑ k ∈ Finset.Icc m (order lam), if a = k then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [List.count_cons, beq_iff_eq]
      rw [hsum_cons, ← ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx), List.filter_cons]
      by_cases hma : m ≤ a
      · simp [hma, Finset.mem_Icc.mpr ⟨hma, habd.2⟩]
      · simp [hma, (by simp [Finset.mem_Icc, hma] : a ∉ Finset.Icc m (order lam))]
  exact hlen (tailList lam) fun x hx ↦ mem_tailList_bounds hx

/-- A partition is `(2, 0)`-symmetric if and only if it is self-conjugate. -/
theorem isMuGammaSymmetric_two_zero_iff_selfConjugate {n : ℕ} {lam : n.Partition} :
    IsMuGammaSymmetric 2 0 lam ↔ lam.conjugate = lam := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hord : order lam = 0 := (order_eq_zero_iff lam).mpr rfl
    simp [isMuGammaSymmetric_def, tailList_def, hord, eq_iff_true_of_subsingleton]
  · have hs : 1 ≤ order lam := by
      by_contra! h0; have hz : order lam = 0 := by omega
      rw [order_eq_zero_iff] at hz; omega
    rw [isMuGammaSymmetric_iff_count_tailList hs]
    refine ⟨fun ⟨hself, hlt⟩ ↦ ?_, fun hconj ↦ ?_⟩
    · have hhead_eq : ∀ m ∈ Finset.Icc 1 (order lam), partAt lam.conjugate m = partAt lam m := by
        intro m hm; rw [Finset.mem_Icc] at hm
        rw [partAt_conjugate_eq_order_add_sum_tailList lam hm.1 hm.2]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm.2
        have htel : ∀ t : ℕ, m + t ≤ order lam →
            order lam + ∑ k ∈ Finset.Icc (order lam - t) (order lam), (tailList lam).count k =
              partAt lam (order lam - t) := by
          intro t hmt; induction t with
          | zero =>
            simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, hself, Nat.add_zero]
            have := partAt_order_ge hs; omega
          | succ t iht =>
            have hsub_eq : Finset.Icc (order lam - (t + 1)) (order lam) =
                insert (order lam - (t + 1)) (Finset.Icc (order lam - t) (order lam)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnotmem : order lam - (t + 1) ∉ Finset.Icc (order lam - t) (order lam) := by
              simp only [Finset.mem_Icc]; omega
            rw [hsub_eq, Finset.sum_insert hnotmem, ← add_assoc,
              add_comm (order lam) ((tailList lam).count _), add_assoc, iht (by omega)]
            have hcnt := hlt (order lam - (t + 1)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            rw [show order lam - (t + 1) + 1 = order lam - t by omega] at hcnt
            have hanti := partAt_antitone lam (i := order lam - (t + 1)) (j := order lam - t)
              (by omega) (by omega)
            omega
        simpa [show order lam - d = m by omega] using htel d (by omega)
      refine partition_eq_of_sort_eq ?_
      rw [← take_order_append_tailList lam.conjugate, ← take_order_append_tailList lam]
      have htake_eq : (lam.conjugate.parts.sort (· ≥ ·)).take (order lam.conjugate) =
          (lam.parts.sort (· ≥ ·)).take (order lam) := by
        rw [take_order_sort_parts lam.conjugate, order_conjugate, take_order_sort_parts lam]
        refine List.map_congr_left fun i hi ↦ hhead_eq (i + 1) ?_
        rw [List.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [htake_eq]; congr 1
      refine List.Perm.eq_of_sortedGE (tailList_sortedGE _) (tailList_sortedGE _)
        (List.perm_iff_count.mpr fun m ↦ ?_)
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [List.count_eq_zero.mpr fun h ↦ (by omega : ¬ 1 ≤ 0) (mem_tailList_bounds h).1,
          List.count_eq_zero.mpr fun h ↦ (by omega : ¬ 1 ≤ 0) (mem_tailList_bounds h).1]
      · rcases lt_trichotomy m (order lam) with hmlt | rfl | hmgt
        · have hc1 := partAt_conjugate_eq_order_add_sum_tailList lam.conjugate (m := m) hm_pos
            (by rw [order_conjugate]; exact hmlt.le)
          have hc2 := partAt_conjugate_eq_order_add_sum_tailList lam.conjugate (m := m + 1)
            (by omega) (by rw [order_conjugate]; exact hmlt)
          rw [lam.conjugate_conjugate, order_conjugate] at hc1 hc2
          have hIcc_split : Finset.Icc m (order lam) =
              insert m (Finset.Icc (m + 1) (order lam)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc_split, Finset.sum_insert (by simp)] at hc1
          have hcnt := hlt m (Finset.mem_Ico.mpr ⟨hm_pos, hmlt⟩)
          have hanti := partAt_antitone lam hm_pos (by omega : m ≤ m + 1)
          omega
        · have hc1 := partAt_conjugate_eq_order_add_sum_tailList lam.conjugate (m := order lam)
            hm_pos (by rw [order_conjugate])
          rw [lam.conjugate_conjugate, order_conjugate, Finset.Icc_self,
            Finset.sum_singleton] at hc1
          have hself_eq := hhead_eq (order lam) (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
          have hge := partAt_order_ge hs; omega
        · rw [count_tailList_of_order_lt _ (by rw [order_conjugate]; exact hmgt),
            count_tailList_of_order_lt _ hmgt]
    · refine ⟨?_, fun m hm ↦ ?_⟩
      · have hc := partAt_conjugate_eq_order_add_sum_tailList lam (m := order lam) hs le_rfl
        rw [hconj, Finset.Icc_self, Finset.sum_singleton] at hc; omega
      · rw [Finset.mem_Ico] at hm
        have hc1 := partAt_conjugate_eq_order_add_sum_tailList lam (m := m) hm.1 hm.2.le
        have hc2 := partAt_conjugate_eq_order_add_sum_tailList lam (m := m + 1) (by omega) hm.2
        rw [hconj] at hc1 hc2
        have hIcc_split : Finset.Icc m (order lam) =
            insert m (Finset.Icc (m + 1) (order lam)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_split, Finset.sum_insert (by simp)] at hc1
        have hanti := partAt_antitone lam hm.1 (by omega : m ≤ m + 1)
        change (tailList lam).count m =
          (2 - 1) * (partAt lam m - partAt lam (m + 1) + 1) - 1
        omega

/-- The `(2, 0)`-symmetric partitions of `n` are precisely the self-conjugate partitions of `n`. -/
theorem muGammaSymmetrics_two_zero_eq_selfConjugateSet (n : ℕ) :
    muGammaSymmetrics n 2 0 = SelfConjugateSet n := by
  ext lam
  simp [isMuGammaSymmetric_two_zero_iff_selfConjugate]

/-- At `(μ, γ) = (2, 0)`, `DistinctCongrSet n 2 0` coincides with `Nat.Partition.oddDistincts n`. -/
theorem DistinctCongrSet_two_zero_eq_oddDistincts (n : ℕ) :
    DistinctCongrSet n 2 0 = Nat.Partition.oddDistincts n := by
  ext lam
  simp only [mem_distinctCongrSet_iff_exists, Nat.Partition.oddDistincts, Finset.mem_inter,
    Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.Partition.distincts, Nat.not_even_iff_odd, Odd]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun m hm ↦ let ⟨k, hk⟩ := h2 m hm; ⟨k, by omega⟩, h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, fun m hm ↦ let ⟨k, hk⟩ := h1 m hm; ⟨k, by omega⟩⟩⟩

/-- Explicit Sylvester bijection from self-conjugate partitions of `n` onto `BSet n 2 2`
(partitions of `n` into distinct odd parts), sending `λ` to `(2λ₁ - 1, ..., 2λ_s - 2s + 1)`. -/
def sylvesterEquiv (n : ℕ) : SelfConjugateSet n ≃ BSet n 2 2 where
  toFun x :=
    let y := muGammaSymmetricEquiv n (μ := 2) le_rfl 0
      ⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸ x.2⟩
    ⟨y.1, (BSet_two_two_eq_oddDistincts n).symm ▸
      (DistinctCongrSet_two_zero_eq_oddDistincts n) ▸ y.2⟩
  invFun y :=
    let x := (muGammaSymmetricEquiv n (μ := 2) le_rfl 0).symm
      ⟨y.1, (DistinctCongrSet_two_zero_eq_oddDistincts n).symm ▸
        (BSet_two_two_eq_oddDistincts n) ▸ y.2⟩
    ⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n) ▸ x.2⟩
  left_inv x := Subtype.ext <| congrArg (fun z : muGammaSymmetrics n 2 0 ↦ z.1)
    ((muGammaSymmetricEquiv n (μ := 2) le_rfl 0).left_inv
      ⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸ x.2⟩)
  right_inv y := Subtype.ext <| congrArg (fun z : DistinctCongrSet n 2 0 ↦ z.1)
    ((muGammaSymmetricEquiv n (μ := 2) le_rfl 0).right_inv
      ⟨y.1, (DistinctCongrSet_two_zero_eq_oddDistincts n).symm ▸
        (BSet_two_two_eq_oddDistincts n) ▸ y.2⟩)

theorem sylvesterEquiv_def (n : ℕ) (x : SelfConjugateSet n) :
    (sylvesterEquiv n x).1 =
      (muGammaSymmetricEquiv n (μ := 2) le_rfl 0
        ⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸ x.2⟩).1 := by rfl

/-- Sylvester's bijection is the `(μ, γ) = (2, 0)` specialization of `muGammaSymmetricEquiv`,
agreeing as partitions and at every part index. -/
theorem sylvesterEquiv_val_eq_muGammaSymmetricEquiv {n : ℕ} (x : SelfConjugateSet n) :
    (sylvesterEquiv n x).1 =
      (muGammaSymmetricEquiv n (μ := 2) le_rfl 0
        ⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸ x.2⟩).1 := by rfl

@[simp] theorem card_parts_sylvesterEquiv {n : ℕ} (x : SelfConjugateSet n) :
    (sylvesterEquiv n x).1.parts.card = order x.1 := by
  rw [sylvesterEquiv_def, card_parts_muGammaSymmetricEquiv]

@[simp] theorem partAt_sylvesterEquiv {n : ℕ} (x : SelfConjugateSet n) {i : ℕ}
    (hi1 : 1 ≤ i) (his : i ≤ order x.1) :
    partAt (sylvesterEquiv n x).1 i = 2 * partAt x.1 i - (2 * i - 1) := by
  let x' : muGammaSymmetrics n 2 0 :=
    ⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸ x.2⟩
  have hpart := partAt_muGammaSymmetricEquiv (n := n) le_rfl 0 x' hi1 his
  have hge : i ≤ partAt x.1 i := (le_order_iff_le_partAt hi1).mp his
  rw [sylvesterEquiv_def, show (⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸
    x.2⟩ : muGammaSymmetrics n 2 0) = x' by rfl, hpart]
  change 2 * (partAt x.1 i - i) + 1 + 0 = 2 * partAt x.1 i - (2 * i - 1); omega

/-- The sorted parts of `sylvesterEquiv n x` equal `(2λ₁ - 1, 2λ₂ - 3, ..., 2λ_s - (2s - 1))`. -/
theorem sort_parts_sylvesterEquiv {n : ℕ} (x : SelfConjugateSet n) :
    (sylvesterEquiv n x).1.parts.sort (· ≥ ·) =
      (List.range (order x.1)).map fun i ↦ 2 * partAt x.1 (i + 1) - (2 * (i + 1) - 1) := by
  let x' : muGammaSymmetrics n 2 0 :=
    ⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸ x.2⟩
  have hord : order x'.1 = order x.1 := rfl
  rw [sylvesterEquiv_def, show (⟨x.1, (muGammaSymmetrics_two_zero_eq_selfConjugateSet n).symm ▸
    x.2⟩ : muGammaSymmetrics n 2 0) = x' by rfl, muGammaSymmetricEquiv_apply,
    sort_parts_muGammaToDistinctCongr, betaList, hord]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  have hge : i + 1 ≤ partAt x.1 (i + 1) := (le_order_iff_le_partAt (by omega)).mp (by omega)
  change 2 * (partAt x.1 (i + 1) - (i + 1)) + 1 + 0 = 2 * partAt x.1 (i + 1) - (2 * (i + 1) - 1)
  omega

/-- For all `n ≥ 0`, `b(n, 2, 2)` (partitions of `n` into distinct odd parts) equals the number of
self-conjugate partitions of `n`. -/
theorem bCount_two_two_eq_selfConjugateCount (n : ℕ) :
    bCount n 2 2 = selfConjugateCount n := by
  rw [bCount_def, selfConjugateCount_def]
  exact Finset.card_eq_of_equiv (sylvesterEquiv n).symm

end Papers.arxiv_2209_10274
