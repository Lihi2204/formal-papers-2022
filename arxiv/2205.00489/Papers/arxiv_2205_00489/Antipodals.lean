module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_00489.AntipodalCycles

/-!
# Classification and Enumeration of Antipodals in $\mathcal{T}_n$

This module formalizes the full antipodal classification and enumeration in Section 3.2 of
Dominique Désérable, *Arrowhead and Diamond Diameters* (`arXiv:2205.00489v1`,
`ADD_arXiv.tex`), building on the recursive $3$-cycles
$\Omega_n$ and $\overline{\Omega}_n$ from `Papers.arxiv_2205_00489.AntipodalCycles` to establish
the exact antipodal sets and exact antipodal counts $\mathcal{N}_{A,n}$ in $\mathcal{T}_n$.

## Main declarations

- `omegaBarSet1_two_eq`, `torusAntipodals_eq_odd`, `torusAntipodals_eq_even`,
  `omegaSet_subset_torusAntipodals`, `omegaSet1_subset_torusAntipodals_of_even`,
  `disjoint_omegaSet_omegaSet1`.
- `ncard_omegaSet1`, `ncard_omegaBarSet1`, `ncard_torusAntipodals_zero`,
  `ncard_torusAntipodals_one`, `ncard_torusAntipodals_two`,
  `ncard_torusAntipodals_odd_of_gt_two`, `ncard_torusAntipodals_even_of_gt_two`.

## Source correspondence

- `ADD_arXiv.tex`:
  - : `torusAntipodals_eq_odd`,
    `torusAntipodals_eq_even`, `omegaSet_subset_torusAntipodals`,
    `omegaSet1_subset_torusAntipodals_of_even`, `ncard_torusAntipodals_zero`,
    `ncard_torusAntipodals_one`, `ncard_torusAntipodals_two`,
    `ncard_torusAntipodals_odd_of_gt_two`, `ncard_torusAntipodals_even_of_gt_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_00489

/-! ### Full classification and enumeration of antipodals in $\mathcal{T}_n$ -/

private lemma vertex_eq_natCast_iff {n : ℕ} (v : Vertex n) (a b : ℕ) :
    v = ((a : ZMod (2 ^ n)), (b : ZMod (2 ^ n))) ↔
      v.1.val = a % 2 ^ n ∧ v.2.val = b % 2 ^ n := by
  constructor
  · intro h
    have h1 := congrArg (fun p : Vertex n ↦ p.1.val) h
    have h2 := congrArg (fun p : Vertex n ↦ p.2.val) h
    simp only [ZMod.val_natCast] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    ext
    · apply ZMod.val_injective; rw [ZMod.val_natCast]; exact h1
    · apply ZMod.val_injective; rw [ZMod.val_natCast]; exact h2

private lemma arith_torus_min_even {N D d x y : ℕ}
    (hxy : x ≤ y) (hyN : y < N) (hrel : d + D = N - 1) (h3 : 3 * D = 2 * (N - 1)) :
    min y (min (N - x) (N + x - y)) = D ↔
      (x = d ∧ y = D) ∨ (x = d ∧ y = D + 1) ∨ (x = d + 1 ∧ y = D + 1) ∨
      (x = d - 1 ∧ y = D) ∨ (x = d + 1 ∧ y = D) ∨ (x = d + 1 ∧ y = D + 2) := by
  have hle_y : ∀ a b c : ℕ, min a (min b c) = D ↔ D ≤ a ∧ D ≤ b ∧ D ≤ c ∧
      (a = D ∨ b = D ∨ c = D) := by
    intro a b c; omega
  rw [hle_y]
  constructor
  · rintro ⟨h1, h2, h3', _⟩
    have hy_cases : y = D ∨ y = D + 1 ∨ y = D + 2 := by omega
    rcases hy_cases with rfl | rfl | rfl
    · have hx_cases : x = d - 1 ∨ x = d ∨ x = d + 1 := by omega
      rcases hx_cases with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · have hx_cases : x = d ∨ x = d + 1 := by omega
      rcases hx_cases with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hx_eq : x = d + 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx_eq, rfl⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨by omega, by omega, by omega, ?_⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by omega))

private lemma arith_torus_min_odd {N D d x y : ℕ}
    (hxy : x ≤ y) (hyN : y < N) (hrel : d + D = N - 1) (h3 : 3 * D = 2 * N - 1) :
    min y (min (N - x) (N + x - y)) = D ↔
      (x = d ∧ y = D) ∨ (x = d + 1 ∧ y = D) ∨ (x = d + 1 ∧ y = D + 1) := by
  constructor
  · intro hmin
    have h1 : D ≤ y := hmin ▸ min_le_left _ _
    have h2 : D ≤ N - x := hmin ▸ le_trans (min_le_right _ _) (min_le_left _ _)
    have h3' : D ≤ N + x - y := hmin ▸ le_trans (min_le_right _ _) (min_le_right _ _)
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

private lemma mem_omegaSet1_even_of_le_iff {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {v : Vertex n} (hxy : v.1.val ≤ v.2.val) :
    v ∈ omegaSet1 n hn ↔
      (v.1.val = torusDiamSeq (n - 1) - 1 ∧ v.2.val = torusDiamSeq n) ∨
      (v.1.val = torusDiamSeq (n - 1) + 1 ∧ v.2.val = torusDiamSeq n) ∨
      (v.1.val = torusDiamSeq (n - 1) + 1 ∧ v.2.val = torusDiamSeq n + 2) := by
  have hn2 : 2 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
  have hodd_pred : Odd (n - 1) := by rcases heven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  have hD_eq : torusDiamSeq n = 2 * torusDiamSeq (n - 1) := by
    have := diam_torusGraph_even (by omega) heven
    simpa [diam_torusGraph_eq_seq] using this
  have h2N : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  have h3 := three_mul_torusDiamSeq_even heven
  have h3p := three_mul_torusDiamSeq_odd hodd_pred
  have hrel := torusDiamSeq_add_pred (n := n) (by omega)
  have hpred_rel : torusDiamSeq (n - 2) + torusDiamSeq (n - 1) = 2 ^ (n - 1) - 1 := by
    have h := torusDiamSeq_add_pred (n := n - 1) (by omega)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rwa [hsub] at h
  have hN4 : 4 ≤ 2 ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
    simpa using this
  have h2e : 2 * torusDiamSeq (n - 2) = torusDiamSeq (n - 1) - 1 := by omega
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hA1 : dilationHom n 1 hn (omegaA (n - 1)) =
      (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n : ℕ) : ZMod (2 ^ n))) := by
    rw [omegaA_odd hodd_pred, dilationHom_natCast]
    simp only [hsub, pow_one, ← Nat.cast_mul]
    ext
    · exact congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (by omega)
    · exact congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (by omega)
  have hB1 : dilationHom n 1 hn (omegaB (n - 1)) =
      (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n + 2 : ℕ) : ZMod (2 ^ n))) := by
    rw [omegaB_odd hodd_pred, dilationHom_natCast]
    simp only [hsub, pow_one, ← Nat.cast_mul]
    ext
    · exact congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (by omega)
    · exact congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (by omega)
  have hC1 : dilationHom n 1 hn (omegaC (n - 1)) =
      (((torusDiamSeq (n - 1) - 1 : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n : ℕ) : ZMod (2 ^ n))) := by
    rw [omegaC_odd hodd_pred, dilationHom_natCast]
    simp only [hsub, pow_one, ← Nat.cast_mul]
    ext
    · exact congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (by omega)
    · exact congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (by omega)
  have hset : omegaSet1 n hn =
      {dilationHom n 1 hn (omegaA (n - 1)), dilationHom n 1 hn (omegaB (n - 1)),
        dilationHom n 1 hn (omegaC (n - 1))} := by
    ext w
    simp only [omegaSet1_def, omegaSet_def, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨omegaA (n - 1), Or.inl rfl, rfl⟩
      · exact ⟨omegaB (n - 1), Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨omegaC (n - 1), Or.inr (Or.inr rfl), rfl⟩
  rw [hset, hA1, hB1, hC1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [vertex_eq_natCast_iff v (torusDiamSeq (n - 1) + 1) (torusDiamSeq n),
    vertex_eq_natCast_iff v (torusDiamSeq (n - 1) + 1) (torusDiamSeq n + 2),
    vertex_eq_natCast_iff v (torusDiamSeq (n - 1) - 1) (torusDiamSeq n),
    Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) + 1 < 2 ^ n),
    Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) - 1 < 2 ^ n),
    Nat.mod_eq_of_lt (by omega : torusDiamSeq n < 2 ^ n)]
  by_cases hn2_eq : n = 2
  · subst hn2_eq
    have hlt2 : v.2.val < 4 := v.2.val_lt
    simp only [Nat.reduceSub, torusDiamSeq_one, torusDiamSeq_two, Nat.reduceAdd, Nat.reducePow,
      Nat.mod_self]
    omega
  · have hN16 : 16 ≤ 2 ^ n := by
      have hn4 : 4 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
      have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn4
      simpa using this
    rw [Nat.mod_eq_of_lt (by omega : torusDiamSeq n + 2 < 2 ^ n)]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rintro (h | h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- Exact arithmetic classification of antipodal vertices $(x, y)$ with $x.\mathrm{val} \le
y.\mathrm{val}$ in $\mathcal{T}_n$ for $n \ge 1$. -/
private lemma mem_torusAntipodals_of_le_iff {n : ℕ} (hn : 1 ≤ n) {v : Vertex n}
    (hxy : v.1.val ≤ v.2.val) :
    v ∈ torusAntipodals n ↔
      (Odd n ∧ v ∈ omegaSet n) ∨
      (Even n ∧ (v ∈ omegaSet n ∨ v ∈ omegaSet1 n hn)) := by
  rw [mem_torusAntipodals, dist_torusGraph_of_le hxy, diam_torusGraph_eq_seq]
  have hxN : v.1.val < 2 ^ n := v.1.val_lt
  have hyN : v.2.val < 2 ^ n := v.2.val_lt
  have hrel := torusDiamSeq_add_pred (n := n) (by omega)
  have h2n : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  rcases Nat.even_or_odd n with heven | hodd
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
    simp only [hno, false_and, false_or, heven, true_and]
    have h3 := three_mul_torusDiamSeq_even heven
    have hn2 : 2 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    have hN4 : 4 ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
      simpa using this
    rw [arith_torus_min_even hxy hyN hrel h3, mem_omegaSet1_even_of_le_iff hn heven hxy]
    have hO : v ∈ omegaSet n ↔
        (v.1.val = torusDiamSeq (n - 1) ∧ v.2.val = torusDiamSeq n) ∨
        (v.1.val = torusDiamSeq (n - 1) ∧ v.2.val = torusDiamSeq n + 1) ∨
        (v.1.val = torusDiamSeq (n - 1) + 1 ∧ v.2.val = torusDiamSeq n + 1) := by
      rw [mem_omegaSet_iff, omegaA_even (by omega) heven, omegaB_even (by omega) heven,
        omegaC_even (by omega) heven,
        vertex_eq_natCast_iff v (torusDiamSeq (n - 1)) (torusDiamSeq n + 1),
        vertex_eq_natCast_iff v (torusDiamSeq (n - 1)) (torusDiamSeq n),
        vertex_eq_natCast_iff v (torusDiamSeq (n - 1) + 1) (torusDiamSeq n + 1),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) + 1 < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n + 1 < 2 ^ n)]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    rw [hO]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro ((h | h | h) | (h | h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · have hno_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hodd, true_and, hno_even, false_and, or_false]
    have h3 := three_mul_torusDiamSeq_odd hodd
    rw [arith_torus_min_odd hxy hyN hrel h3, mem_omegaSet_iff,
      omegaA_odd hodd, omegaB_odd hodd, omegaC_odd hodd,
      vertex_eq_natCast_iff v (torusDiamSeq (n - 1) + 1) (torusDiamSeq n),
      vertex_eq_natCast_iff v (torusDiamSeq (n - 1) + 1) (torusDiamSeq n + 1),
      vertex_eq_natCast_iff v (torusDiamSeq (n - 1)) (torusDiamSeq n)]
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.sub_self, torusDiamSeq_zero, torusDiamSeq_one, Nat.reducePow] at hxy hxN hyN ⊢
      omega
    · have hN4 : 4 ≤ 2 ^ n := by
        have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      rw [Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) + 1 < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n + 1 < 2 ^ n)]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h

/-- For $n = 2$, $\Omega_{2,1} = \overline{\Omega}_{2,1}$. -/
theorem omegaBarSet1_two_eq : omegaBarSet1 2 (by decide) = omegaSet1 2 (by decide) := by
  rw [omegaBarSet1_def, omegaSet1_def, ← Set.image_comp]
  have hcomp : Neg.neg ∘ dilationHom 2 1 (by decide) = dilationHom 2 1 (by decide) ∘ Neg.neg := by
    ext u <;> simp [map_neg]
  rw [hcomp, Set.image_comp, ← omegaBarSet_eq_neg_image, omegaBarSet_one_eq]

/-- For $n \ge 1$ odd, the antipodal set of $\mathcal{T}_n$ is $\Omega_n \cup
\overline{\Omega}_n$. -/
theorem torusAntipodals_eq_odd {n : ℕ} (hodd : Odd n) :
    torusAntipodals n = omegaSet n ∪ omegaBarSet n := by
  have hn : 1 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
  have hno_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hmem_omega : ∀ u ∈ omegaSet n, u ∈ torusAntipodals n := by
    intro u hu
    by_cases hle : u.1.val ≤ u.2.val
    · exact (mem_torusAntipodals_of_le_iff hn hle).mpr (Or.inl ⟨hodd, hu⟩)
    · have hn1 : n = 1 := by
        by_contra hne
        have := omegaSet_fst_lt_snd (by omega) hu
        omega
      subst hn1
      have hswap_mem : u.swap ∈ omegaSet 1 := by
        rw [← omegaBarSet_one_eq, omegaBarSet_eq_swap_image]
        exact ⟨u, hu, rfl⟩
      have hle' : u.swap.1.val ≤ u.swap.2.val := by simp; omega
      have hswap_antip := (mem_torusAntipodals_of_le_iff le_rfl hle').mpr (Or.inl ⟨hodd, hswap_mem⟩)
      rw [mem_torusAntipodals, ← dist_torusGraph_swap u]
      exact hswap_antip
  ext v
  simp only [Set.mem_union]
  constructor
  · intro hv
    by_cases hle : v.1.val ≤ v.2.val
    · have h := (mem_torusAntipodals_of_le_iff hn hle).mp hv
      simpa [hodd, hno_even] using Or.inl h
    · right
      rw [omegaBarSet_eq_swap_image]
      have hle' : v.swap.1.val ≤ v.swap.2.val := by simp; omega
      have hv' : v.swap ∈ torusAntipodals n := by
        simpa [mem_torusAntipodals, dist_torusGraph_swap] using hv
      have h := (mem_torusAntipodals_of_le_iff hn hle').mp hv'
      exact ⟨v.swap, by simpa [hodd, hno_even] using h, by simp⟩
  · rintro (hv | hv)
    · exact hmem_omega v hv
    · rw [omegaBarSet_eq_swap_image] at hv
      rcases hv with ⟨u, hu, rfl⟩
      rw [mem_torusAntipodals, dist_torusGraph_swap]
      exact hmem_omega u hu

/-- For $n \ge 2$ even, the antipodal set of $\mathcal{T}_n$ is
$(\Omega_n \cup \overline{\Omega}_n) \cup (\Omega_{n,1} \cup \overline{\Omega}_{n,1})$. -/
theorem torusAntipodals_eq_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    torusAntipodals n = (omegaSet n ∪ omegaBarSet n) ∪
      (omegaSet1 n hn ∪ omegaBarSet1 n hn) := by
  have hno_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
  have hn2 : 2 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
  have hbar1_swap : omegaBarSet1 n hn = Prod.swap '' omegaSet1 n hn := by
    rw [omegaBarSet1_def, omegaSet1_def, ← Set.image_comp, ← Set.image_comp]
    have hcomp1 : Neg.neg ∘ dilationHom n 1 hn = dilationHom n 1 hn ∘ Neg.neg := by
      ext u <;> simp [map_neg]
    have hcomp2 : Prod.swap ∘ dilationHom n 1 hn = dilationHom n 1 hn ∘ Prod.swap := by
      ext u <;> simp [dilationHom_fst, dilationHom_snd]
    rw [hcomp1, hcomp2, Set.image_comp, Set.image_comp, ← omegaBarSet_eq_neg_image,
      omegaBarSet_eq_swap_image]
  have hmem_iff : ∀ w : Vertex n, w ∈ omegaSet n ∪ omegaSet1 n hn → w ∈ torusAntipodals n := by
    intro w hw
    by_cases hle : w.1.val ≤ w.2.val
    · exact (mem_torusAntipodals_of_le_iff hn hle).mpr (Or.inr ⟨heven, hw⟩)
    · rcases hw with hw | hw
      · exact absurd (omegaSet_fst_lt_snd hn2 hw) (by omega)
      · by_cases h2 : n = 2
        · subst h2
          have hswap_mem : w.swap ∈ omegaSet1 2 hn := by
            have h1 : omegaBarSet1 2 hn = omegaSet1 2 hn := omegaBarSet1_two_eq
            rw [← h1, hbar1_swap]
            exact ⟨w, hw, rfl⟩
          have hle' : w.swap.1.val ≤ w.swap.2.val := by simp; omega
          have hswap_antip :=
            (mem_torusAntipodals_of_le_iff hn hle').mpr (Or.inr ⟨heven, Or.inr hswap_mem⟩)
          rw [mem_torusAntipodals, ← dist_torusGraph_swap w]
          exact hswap_antip
        · exfalso
          have hn4 : 4 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
          rw [mem_omegaSet1_iff] at hw
          rcases hw with ⟨u, hu, rfl⟩
          have hu_lt := omegaSet_fst_lt_snd (by omega : 2 ≤ n - 1) hu
          have hval1 : (dilationHom n 1 hn u).1.val = 2 * u.1.val := by
            simpa [pow_one] using dilationHom_fst_val hn u
          have hval2 : (dilationHom n 1 hn u).2.val = 2 * u.2.val := by
            simpa [pow_one] using dilationHom_snd_val hn u
          omega
  ext v
  simp only [Set.mem_union]
  constructor
  · intro hv
    by_cases hle : v.1.val ≤ v.2.val
    · have h := (mem_torusAntipodals_of_le_iff hn hle).mp hv
      rcases h with ⟨hodd, _⟩ | ⟨_, hO | hO1⟩
      · exact absurd hodd hno_odd
      · exact Or.inl (Or.inl hO)
      · exact Or.inr (Or.inl hO1)
    · have hle' : v.swap.1.val ≤ v.swap.2.val := by simp; omega
      have hv' : v.swap ∈ torusAntipodals n := by
        simpa [mem_torusAntipodals, dist_torusGraph_swap] using hv
      have h := (mem_torusAntipodals_of_le_iff hn hle').mp hv'
      rcases h with ⟨hodd, _⟩ | ⟨_, hO | hO1⟩
      · exact absurd hodd hno_odd
      · left; right; rw [omegaBarSet_eq_swap_image]; exact ⟨v.swap, hO, by simp⟩
      · right; right; rw [hbar1_swap]; exact ⟨v.swap, hO1, by simp⟩
  · rintro ((h | h) | (h | h))
    · exact hmem_iff v (Or.inl h)
    · rw [omegaBarSet_eq_swap_image] at h
      rcases h with ⟨u, hu, rfl⟩
      rw [mem_torusAntipodals, dist_torusGraph_swap]
      exact hmem_iff u (Or.inl hu)
    · exact hmem_iff v (Or.inr h)
    · rw [hbar1_swap] at h
      rcases h with ⟨u, hu, rfl⟩
      rw [mem_torusAntipodals, dist_torusGraph_swap]
      exact hmem_iff u (Or.inr hu)

/-- For every $n \in \mathbb{N}$, $\Omega_n \subseteq \mathrm{Antipodals}(\mathcal{T}_n)$. -/
theorem omegaSet_subset_torusAntipodals (n : ℕ) : omegaSet n ⊆ torusAntipodals n := by
  rcases n with _ | k
  · rw [omegaSet_zero]
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    simp [mem_torusAntipodals, Prod.mk_zero_zero, diam_torusGraph_zero]
  · rcases Nat.even_or_odd (k + 1) with heven | hodd
    · rw [torusAntipodals_eq_even (Nat.succ_pos k) heven]
      exact Set.subset_union_left.trans' Set.subset_union_left
    · rw [torusAntipodals_eq_odd hodd]
      exact Set.subset_union_left

/-- For $n \ge 1$ even, $\Omega_{n,1} \subseteq \mathrm{Antipodals}(\mathcal{T}_n)$. -/
theorem omegaSet1_subset_torusAntipodals_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    omegaSet1 n hn ⊆ torusAntipodals n := by
  rw [torusAntipodals_eq_even hn heven]
  exact Set.subset_union_left.trans Set.subset_union_right

/-- For $n \ge 2$ even, $\Omega_n \cup \overline{\Omega}_n$ and
$\Omega_{n,1} \cup \overline{\Omega}_{n,1}$ are disjoint (every element of $\Omega_{n,1} \cup
\overline{\Omega}_{n,1}$ has both coordinates even, whereas every element of $\Omega_n \cup
\overline{\Omega}_n$ has at least one odd coordinate). -/
theorem disjoint_omegaSet_omegaSet1 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Disjoint (omegaSet n ∪ omegaBarSet n) (omegaSet1 n (by omega) ∪ omegaBarSet1 n (by omega)) := by
  rw [Set.disjoint_left]
  intro v hv hv1
  have heven_coords : 2 ∣ v.1.val ∧ 2 ∣ v.2.val := by
    have h2N : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have hdil_even : ∀ u : Vertex (n - 1),
        2 ∣ (dilationHom n 1 (by omega) u).1.val ∧
        2 ∣ (dilationHom n 1 (by omega) u).2.val := by
      intro u
      rw [dilationHom_fst_val, dilationHom_snd_val, pow_one]
      exact ⟨dvd_mul_right 2 u.1.val, dvd_mul_right 2 u.2.val⟩
    have hneg_even : ∀ x : ZMod (2 ^ n), 2 ∣ x.val → 2 ∣ (-x).val := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [ZMod.neg_val]
        simp only [hx0, ↓reduceIte]
        exact Nat.dvd_sub h2N hx
    simp only [Set.mem_union, mem_omegaBarSet1_iff, mem_omegaSet1_iff] at hv1
    rcases hv1 with ⟨u, _, rfl⟩ | ⟨u, _, hu⟩
    · exact hdil_even u
    · have h := hdil_even u
      rw [hu] at h
      exact ⟨by simpa using hneg_even _ h.1, by simpa using hneg_even _ h.2⟩
  have hodd_d : Odd (torusDiamSeq (n - 1)) := by
    have hodd_pred : Odd (n - 1) := by rcases heven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
    rcases hn_eq : n - 1 with _ | m
    · omega
    · rw [hn_eq] at hodd_pred
      rw [torusDiamSeq_succ_odd hodd_pred]
      exact ⟨torusDiamSeq m, rfl⟩
  have heven_D : Even (torusDiamSeq n) := by
    have := diam_torusGraph_even (by omega) heven
    rw [diam_torusGraph_eq_seq, diam_torusGraph_eq_seq] at this
    exact ⟨torusDiamSeq (n - 1), by omega⟩
  have h3 := three_mul_torusDiamSeq_even heven
  have hrel := torusDiamSeq_add_pred (n := n) (by omega)
  have hN4 : 4 ≤ 2 ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  have hnot_both_even : ∀ u ∈ omegaSet n, ¬ (2 ∣ u.1.val ∧ 2 ∣ u.2.val) := by
    intro u hu
    rw [mem_omegaSet_iff, omegaA_even (by omega) heven, omegaB_even (by omega) heven,
      omegaC_even (by omega) heven] at hu
    have hlt1 : torusDiamSeq (n - 1) < 2 ^ n := by omega
    have hlt2 : torusDiamSeq (n - 1) + 1 < 2 ^ n := by omega
    have hlt3 : torusDiamSeq n < 2 ^ n := by omega
    have hlt4 : torusDiamSeq n + 1 < 2 ^ n := by omega
    rcases hodd_d with ⟨a, ha⟩
    rcases heven_D with ⟨b, hb⟩
    rcases hu with rfl | rfl | rfl
    · rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt4]; omega
    · rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt3]; omega
    · rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_natCast_of_lt hlt4]; omega
  rcases hv with hv | hv
  · exact hnot_both_even v hv heven_coords
  · rw [omegaBarSet_eq_swap_image] at hv
    rcases hv with ⟨u, hu, rfl⟩
    exact hnot_both_even u hu ⟨heven_coords.2, heven_coords.1⟩

/-- For every $n \ge 2$, $|\Omega_{n,1}| = 3$. -/
theorem ncard_omegaSet1 {n : ℕ} (hn : 2 ≤ n) : (omegaSet1 n (by omega)).ncard = 3 := by
  rw [omegaSet1_def, Set.ncard_image_of_injective _ (dilationHom_injective _),
    ncard_omegaSet (by omega)]

/-- For every $n \ge 2$, $|\overline{\Omega}_{n,1}| = 3$. -/
theorem ncard_omegaBarSet1 {n : ℕ} (hn : 2 ≤ n) : (omegaBarSet1 n (by omega)).ncard = 3 := by
  rw [omegaBarSet1_def, Set.ncard_image_of_injective _ neg_injective, ncard_omegaSet1 hn]

/-- In $\mathcal{T}_0$, $(0, 0)$ is the unique antipodal vertex, so
$|\mathrm{Antipodals}(\mathcal{T}_0)| = 1$. -/
theorem ncard_torusAntipodals_zero : (torusAntipodals 0).ncard = 1 := by
  have hsub : Subsingleton (Vertex 0) := by
    have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    infer_instance
  have heq : torusAntipodals 0 = {(0 : Vertex 0)} := by
    ext v
    rw [Subsingleton.elim v 0]
    simp [mem_torusAntipodals, diam_torusGraph_zero]
  rw [heq, Set.ncard_singleton]

/-- In $\mathcal{T}_1$, the number of antipodal vertices is
$|\Omega_1 \cup \overline{\Omega}_1| = |\Omega_1| = 3$. -/
theorem ncard_torusAntipodals_one : (torusAntipodals 1).ncard = 3 := by
  rw [torusAntipodals_eq_odd (by decide : Odd 1), omegaBarSet_one_eq, Set.union_self,
    ncard_omegaSet le_rfl]

/-- In $\mathcal{T}_2$, the number of antipodal vertices is
$|\Omega_2 \cup \overline{\Omega}_2| + |\Omega_{2,1}| = 9$. -/
theorem ncard_torusAntipodals_two : (torusAntipodals 2).ncard = 9 := by
  rw [torusAntipodals_eq_even (by decide) (by decide : Even 2),
    Set.ncard_union_eq (disjoint_omegaSet_omegaSet1 le_rfl (by decide)),
    ncard_omegaSet_union_omegaBarSet le_rfl, omegaBarSet1_two_eq, Set.union_self,
    ncard_omegaSet1 le_rfl]

/-- For $n > 2$ odd, $\mathcal{T}_n$ has exactly $|\Omega_n \cup \overline{\Omega}_n| = 6$
antipodal vertices. -/
theorem ncard_torusAntipodals_odd_of_gt_two {n : ℕ} (hn : 2 < n) (hodd : Odd n) :
    (torusAntipodals n).ncard = 6 := by
  rw [torusAntipodals_eq_odd hodd, ncard_omegaSet_union_omegaBarSet (by omega)]

/-- For $n > 2$ even, $\mathcal{T}_n$ has exactly
$|\Omega_n \cup \overline{\Omega}_n| + |\Omega_{n,1} \cup \overline{\Omega}_{n,1}| = 12$
antipodal vertices. -/
theorem ncard_torusAntipodals_even_of_gt_two {n : ℕ} (hn : 2 < n) (heven : Even n) :
    (torusAntipodals n).ncard = 12 := by
  rw [torusAntipodals_eq_even (by omega) heven,
    Set.ncard_union_eq (disjoint_omegaSet_omegaSet1 (by omega) heven),
    ncard_omegaSet_union_omegaBarSet (by omega)]
  have hbar1_eq : omegaSet1 n (by omega) ∪ omegaBarSet1 n (by omega) =
      dilationHom n 1 (by omega) '' (omegaSet (n - 1) ∪ omegaBarSet (n - 1)) := by
    rw [Set.image_union, omegaSet1_def, omegaBarSet1_def, omegaSet1_def, ← Set.image_comp]
    have hcomp : Neg.neg ∘ dilationHom n 1 (by omega) =
        dilationHom n 1 (by omega) ∘ Neg.neg := by
      ext u <;> simp [map_neg]
    rw [hcomp, Set.image_comp, ← omegaBarSet_eq_neg_image]
  rw [hbar1_eq, Set.ncard_image_of_injective _ (dilationHom_injective _),
    ncard_omegaSet_union_omegaBarSet (by omega)]

end Papers.arxiv_2205_00489
