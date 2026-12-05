module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Monochromatic products and
   sums in 2-colorings of N", arXiv:2205.12921, https://arxiv.org/abs/2205.12921, DOI:
   https://doi.org/10.1016/j.aim.2024.110095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12921.Defs

/-!
# Thick Color-Class Ramsey Theorems for arXiv:2205.12921

Formalizes the thick-case analyses and Moreira-to-configuration bridges for Matt Bowen,
*"Monochromatic products and sums in $2$-colorings of $\mathbb{N}$"* (`arXiv:2205.12921`,
*Advances in Mathematics*, 2025), under standard Lean axioms.

## Main declarations

- `exists_gt_mul_mem_of_isThickSet`: arbitrarily large multiplicative-dilation witnesses inside a
  multiplicatively thick subset of `ℕ+`.
- `thm_1_2_m2_of_isThickSet`: monochromatic `{x, y, x * y, x + n * y}` configurations in any
  2-coloring of `ℕ+` having a multiplicatively thick color class.
- `thm_1_1_main_of_isThickSet`: arbitrarily large distinct monochromatic sum-product chains
  `HasMonoSumProdChain` in any 2-coloring of `ℕ+` having a multiplicatively thick color class.
- `hasMonoSumProdChain_of_moreira`, `hasMonoQuad_m2_of_moreira`: bridges extracting
  `HasMonoSumProdChain` and `{x, y, x * y, x + n * y}` monochromatic configurations from a
  monochromatic Moreira configuration together with monochromatic step sizes.

## Source correspondence

- Thick-case dilation lemma (`main.tex:328`, `main.tex:358`): `exists_gt_mul_mem_of_isThickSet`.
- Thick-case proof of `Theorem 1.2` (`\label{m2}`, `main.tex:106-108`, `main.tex:327-350`):
  `thm_1_2_m2_of_isThickSet`.
- Thick-case proof of `Theorem 1.1` (`\label{main}`, `main.tex:97-99`, `main.tex:357-380`):
  `thm_1_1_main_of_isThickSet`.
- Moreira-to-chain and Moreira-to-`m2` observations (`main.tex:120`):
  `hasMonoSumProdChain_of_moreira`, `hasMonoQuad_m2_of_moreira`.
-/

public section

namespace Papers.arxiv_2205_12921

open Filter Function Set

/-! ### 1. Multiplicative Thickness Witnesses and Two-Color Helpers -/

/-- Every multiplicatively thick subset `T ⊆ ℕ+` contains an element `a > M` such that
`t * a ∈ T` for every `t : ℕ+` with `(t : ℕ) ≤ B`. -/
theorem exists_gt_mul_mem_of_isThickSet {T : Set ℕ+} (hT : Set.IsThickSet T) (B M : ℕ)
    (hB : 1 ≤ B) :
    ∃ a : ℕ+, M < (a : ℕ) ∧ a ∈ T ∧ ∀ t : ℕ+, (t : ℕ) ≤ B → t * a ∈ T := by
  obtain ⟨L, hL, hLT⟩ := Set.isThickSet_iff_exists_isMinimalMulLeftIdeal_subset.mp hT
  obtain ⟨p, hpL⟩ := hL.nonempty
  have hgt : {a : ℕ+ | (⟨M + 1, Nat.succ_pos M⟩ : ℕ+) < a} ∈ p :=
    Ultrafilter.mem_Ioi_of_isMinimalMulLeftIdeal hL hpL ⟨M + 1, Nat.succ_pos M⟩
  let F : Finset ℕ+ := (Finset.Icc 1 B).attach.image fun k ↦ ⟨k.1, (Finset.mem_Icc.mp k.2).1⟩
  have hmul : (⋂ t ∈ F, {a : ℕ+ | t * a ∈ T}) ∈ p := by
    refine (Filter.biInter_finset_mem F).mpr fun t _ ↦ ?_
    have htp : T ∈ Ultrafilter.betaMul (pure t) p := hLT _ (hL.betaMul_mem (pure t) hpL)
    exact Ultrafilter.mem_map.mp (Ultrafilter.betaMul_pure_left t p ▸ htp)
  obtain ⟨a, ha_gt, ha_mul⟩ := Filter.nonempty_of_mem (Filter.inter_mem hgt hmul)
  have hmul_all : ∀ t : ℕ+, (t : ℕ) ≤ B → t * a ∈ T := by
    intro t htB
    have htF : t ∈ F := by
      refine Finset.mem_image.mpr ⟨⟨(t : ℕ), Finset.mem_Icc.mpr ⟨t.pos, htB⟩⟩,
        Finset.mem_attach _ _, PNat.eq rfl⟩
    exact Set.mem_iInter₂.mp ha_mul t htF
  have haT : a ∈ T := by
    simpa only [one_mul] using hmul_all 1 hB
  have haM : M < (a : ℕ) := by
    have hlt : M + 1 < (a : ℕ) := ha_gt
    omega
  exact ⟨a, haM, haT, hmul_all⟩

private lemma fin2_eq_or_eq_sub (col x : Fin 2) : x = col ∨ x = 1 - col := by
  have h1 : col = 0 ∨ col = 1 := by
    have := col.isLt; simp only [Fin.ext_iff]; change col.1 = 0 ∨ col.1 = 1; omega
  have h2 : x = 0 ∨ x = 1 := by
    have := x.isLt; simp only [Fin.ext_iff]; change x.1 = 0 ∨ x.1 = 1; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

/-! ### 2. Thick-Case Proof for `{x, y, x * y, x + n * y}` -/

/-- If a 2-coloring of `ℕ+` has a multiplicatively thick color class, then for every `n : ℕ+`
there exist `col' : Fin 2` and `x, y : ℕ+` with `{x, y, x * y, x + n * y}` monochromatic in
color `col'`. -/
theorem thm_1_2_m2_of_isThickSet (c : ℕ+ → Fin 2) (col : Fin 2)
    (hT : Set.IsThickSet {m : ℕ+ | c m = col}) (n : ℕ+) :
    ∃ (col' : Fin 2) (x y : ℕ+),
      c x = col' ∧ c y = col' ∧ c (x * y) = col' ∧ c (x + n * y) = col' := by
  set other : Fin 2 := 1 - col
  obtain ⟨a0, _, ha0, _⟩ := exists_gt_mul_mem_of_isThickSet hT 1 (n : ℕ) le_rfl
  obtain ⟨a1, _, ha1, ha1_mul⟩ := exists_gt_mul_mem_of_isThickSet hT (a0 : ℕ) 0 a0.pos
  set B2 : ℕ+ := a1 + n * a0
  obtain ⟨a2, _, ha2, ha2_mul⟩ := exists_gt_mul_mem_of_isThickSet hT (B2 : ℕ) 0 B2.pos
  set y0 : ℕ+ := a2 + a1 + n * a0
  set B3 : ℕ+ := y0 * y0 * a2
  obtain ⟨a3, _, ha3, ha3_mul⟩ := exists_gt_mul_mem_of_isThickSet hT (B3 : ℕ) 0 B3.pos
  set z0 : ℕ+ := a3 + n * y0
  set B4 : ℕ+ := z0 + y0 * y0 * a3
  obtain ⟨a4, _, ha4, ha4_mul⟩ := exists_gt_mul_mem_of_isThickSet hT (B4 : ℕ) 0 B4.pos
  have hB2_le_y0 : (B2 : ℕ) ≤ (y0 : ℕ) := by
    change (a1 : ℕ) + (n : ℕ) * (a0 : ℕ) ≤ (a2 : ℕ) + (a1 : ℕ) + (n : ℕ) * (a0 : ℕ)
    omega
  have ha2_le_B3 : (a2 : ℕ) ≤ (B3 : ℕ) :=
    Nat.le_mul_of_pos_left (a2 : ℕ) (Nat.mul_pos y0.pos y0.pos)
  have hB2_le_B3 : (B2 : ℕ) ≤ (B3 : ℕ) :=
    le_trans (le_trans hB2_le_y0 (Nat.le_mul_of_pos_right (y0 : ℕ) y0.pos))
      (Nat.le_mul_of_pos_right _ a2.pos)
  have hB2sq_le_B3 : ((B2 * B2 * a2 : ℕ+) : ℕ) ≤ (B3 : ℕ) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hB2_le_y0 hB2_le_y0)
  have hy0_le_B3 : (y0 : ℕ) ≤ (B3 : ℕ) :=
    le_trans (Nat.le_mul_of_pos_right _ y0.pos) (Nat.le_mul_of_pos_right _ a2.pos)
  have ha3_le_B4 : (a3 : ℕ) ≤ (B4 : ℕ) := by
    change (a3 : ℕ) ≤ (z0 : ℕ) + (y0 : ℕ) * (y0 : ℕ) * (a3 : ℕ)
    have h1 : (a3 : ℕ) ≤ (y0 : ℕ) * (y0 : ℕ) * (a3 : ℕ) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos y0.pos y0.pos)
    omega
  have hz0_le_B4 : (z0 : ℕ) ≤ (B4 : ℕ) := by
    change (z0 : ℕ) ≤ (z0 : ℕ) + (y0 : ℕ) * (y0 : ℕ) * (a3 : ℕ); omega
  have hy0_le_B4 : (y0 : ℕ) ≤ (B4 : ℕ) := by
    change (y0 : ℕ) ≤ (z0 : ℕ) + (y0 : ℕ) * (y0 : ℕ) * (a3 : ℕ)
    have h1 : (y0 : ℕ) ≤ (y0 : ℕ) * (y0 : ℕ) * (a3 : ℕ) :=
      le_trans (Nat.le_mul_of_pos_right _ y0.pos) (Nat.le_mul_of_pos_right _ a3.pos)
    omega
  have hy0sq_a3_le_B4 : ((y0 * y0 * a3 : ℕ+) : ℕ) ≤ (B4 : ℕ) := by
    change (y0 : ℕ) * (y0 : ℕ) * (a3 : ℕ) ≤ (z0 : ℕ) + (y0 : ℕ) * (y0 : ℕ) * (a3 : ℕ); omega
  -- Case 1: check `a1 + n * a0`, `a3 + n * a2`, and `a3 + n * a4`.
  rcases fin2_eq_or_eq_sub col (c (a1 + n * a0)) with h10 | h10
  · exact ⟨col, a1, a0, ha1, ha0, mul_comm a1 a0 ▸ ha1_mul a0 le_rfl, h10⟩
  rcases fin2_eq_or_eq_sub col (c (a3 + n * a2)) with h32 | h32
  · exact ⟨col, a3, a2, ha3, ha2, mul_comm a3 a2 ▸ ha3_mul a2 ha2_le_B3, h32⟩
  rcases fin2_eq_or_eq_sub col (c (a3 + n * a4)) with h34 | h34
  · exact ⟨col, a3, a4, ha3, ha4, ha4_mul a3 ha3_le_B4, h34⟩
  -- Case 2: check `(a3 + n * a2) * (a1 + n * a0)`.
  rcases fin2_eq_or_eq_sub col (c ((a3 + n * a2) * (a1 + n * a0))) with hprod | hprod
  · refine ⟨col, B2 * a3, B2 * a2, ha3_mul B2 hB2_le_B3, ha2_mul B2 le_rfl, ?_, ?_⟩
    · have hmul_eq : (B2 * a3) * (B2 * a2) = (B2 * B2 * a2) * a3 := by
        apply PNat.eq; simp only [PNat.mul_coe]; ring
      exact hmul_eq ▸ ha3_mul (B2 * B2 * a2) hB2sq_le_B3
    · have hsum_eq : B2 * a3 + n * (B2 * a2) = (a3 + n * a2) * (a1 + n * a0) := by
        apply PNat.eq; simp only [PNat.add_coe, PNat.mul_coe, B2]; ring
      exact hsum_eq ▸ hprod
  -- Case 3: check `z0 = (a3 + n * a2) + n * (a1 + n * a0)`.
  have hz0_eq : (a3 + n * a2) + n * (a1 + n * a0) = z0 := by
    apply PNat.eq; simp only [PNat.add_coe, PNat.mul_coe, z0, y0]; ring
  rcases fin2_eq_or_eq_sub col (c z0) with hz0 | hz0
  · -- Case 4: check `z0 + n * a4`.
    rcases fin2_eq_or_eq_sub col (c (z0 + n * a4)) with hz4 | hz4
    · exact ⟨col, z0, a4, hz0, ha4, ha4_mul z0 hz0_le_B4, hz4⟩
    -- Cases 5 & 6: split on the color of `y0 = a2 + a1 + n * a0`.
    rcases fin2_eq_or_eq_sub col (c y0) with hy0 | hy0
    · exact ⟨col, a3, y0, ha3, hy0, mul_comm a3 y0 ▸ ha3_mul y0 hy0_le_B3, hz0⟩
    · set x6 : ℕ+ := a3 + n * a4
      have hx6_sum : x6 + n * y0 = z0 + n * a4 := by
        apply PNat.eq; simp only [PNat.add_coe, PNat.mul_coe, x6, z0]; ring
      rcases fin2_eq_or_eq_sub col (c (x6 * y0)) with hxy6 | hxy6
      · refine ⟨col, y0 * a3, y0 * a4, ha3_mul y0 hy0_le_B3, ha4_mul y0 hy0_le_B4, ?_, ?_⟩
        · have hmul_eq : (y0 * a3) * (y0 * a4) = (y0 * y0 * a3) * a4 := by
            apply PNat.eq; simp only [PNat.mul_coe]; ring
          exact hmul_eq ▸ ha4_mul (y0 * y0 * a3) hy0sq_a3_le_B4
        · have hsum_eq : y0 * a3 + n * (y0 * a4) = x6 * y0 := by
            apply PNat.eq; simp only [PNat.add_coe, PNat.mul_coe, x6]; ring
          exact hsum_eq ▸ hxy6
      · exact ⟨other, x6, y0, h34, hy0, hxy6, hx6_sum ▸ hz4⟩
  · exact ⟨other, a3 + n * a2, a1 + n * a0, h32, h10, hprod, hz0_eq ▸ hz0⟩

/-! ### 3. Thick-Case Proof for Arbitrarily Large Monochromatic Sum-Product Chains -/

private lemma pnat_prod_coe {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma pnat_prod_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ+) {B k : ℕ}
    (hB : 1 ≤ B) (hcard : s.card ≤ k) (hfac : ∀ i ∈ s, (f i : ℕ) ≤ B) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) ≤ B ^ k := by
  rw [pnat_prod_coe]
  calc ∏ i ∈ s, (f i : ℕ)
      ≤ ∏ _i ∈ s, B := Finset.prod_le_prod hfac
    _ = B ^ s.card := Finset.prod_const B
    _ ≤ B ^ k := Nat.pow_le_pow_right hB hcard

private lemma fin_sum_zero_cons {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) (g : Fin (n - 1) → ℕ)
    (hfg : ∀ (i : Fin n) (hi : i.1 ≠ 0), f i = g ⟨i.1 - 1, by have := i.isLt; omega⟩) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ r : Fin (n - 1), g r := by
  let i0 : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  refine Finset.sum_bij
    (fun i hi ↦ (⟨i.1 - 1, by
      have h0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have := i.isLt; omega⟩ : Fin (n - 1)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
    have h2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · intro r _
    refine ⟨⟨r.1 + 1, by have := r.isLt; omega⟩, ?_, Fin.ext (Nat.add_sub_cancel r.1 1)⟩
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ Nat.succ_ne_zero r.1 (congrArg Fin.val h), Finset.mem_univ _⟩
  · intro i hi
    exact hfg i (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h))

private lemma fin_zero_cons_injective {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ+) (g : Fin (n - 1) → ℕ+)
    (hg : StrictMono g) (hlt : ∀ r : Fin (n - 1), g r < f ⟨0, hn⟩)
    (hfg : ∀ (i : Fin n) (hi : i.1 ≠ 0), f i = g ⟨i.1 - 1, by have := i.isLt; omega⟩) :
    Function.Injective f := by
  intro i j hij
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · exact Fin.ext (by omega)
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    rw [hi_eq, hfg j hj0] at hij
    exact False.elim (ne_of_gt (hlt _) hij)
  · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
    rw [hj_eq, hfg i hi0] at hij
    exact False.elim (ne_of_lt (hlt _) hij)
  · rw [hfg i hi0, hfg j hj0] at hij
    have hfin := hg.injective hij
    exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)

/-- Positive-integer sum of a sequence `a : ℕ → ℕ+` over a nonempty finite index set `I`. -/
private def pnatFinsetSum (a : ℕ → ℕ+) (I : Finset ℕ) (hI : I.Nonempty) : ℕ+ :=
  ⟨∑ l ∈ I, (a l : ℕ), Finset.sum_pos (fun l _ ↦ (a l).pos) hI⟩

private lemma pnatFinsetSum_coe (a : ℕ → ℕ+) (I : Finset ℕ) (hI : I.Nonempty) :
    (pnatFinsetSum a I hI : ℕ) = ∑ l ∈ I, (a l : ℕ) := rfl

private lemma pnatFinsetSum_gt {a : ℕ → ℕ+} {M : ℕ} (hM : ∀ l, M < (a l : ℕ))
    {I : Finset ℕ} (hI : I.Nonempty) : M < (pnatFinsetSum a I hI : ℕ) := by
  rcases hI with ⟨l, hl⟩
  exact lt_of_lt_of_le (hM l)
    (Finset.single_le_sum (f := fun k ↦ (a k : ℕ)) (fun _ _ ↦ Nat.zero_le _) hl)

private lemma pnatFinsetSum_le_rangeSum (a : ℕ → ℕ+) {I : Finset ℕ} (hI : I.Nonempty) {m : ℕ}
    (hIm : ∀ l ∈ I, l < m) :
    (pnatFinsetSum a I hI : ℕ) ≤ ∑ l ∈ Finset.range m, (a l : ℕ) :=
  Finset.sum_le_sum_of_subset fun l hl ↦ Finset.mem_range.mpr (hIm l hl)

private lemma pnatFinsetSum_lt_of_forall_lt {a : ℕ → ℕ+}
    (hsuper : ∀ m, ∑ l ∈ Finset.range m, (a l : ℕ) < (a m : ℕ))
    {I : Finset ℕ} (hI : I.Nonempty) {m : ℕ} (hIm : ∀ l ∈ I, l < m) :
    (pnatFinsetSum a I hI : ℕ) < (a m : ℕ) :=
  lt_of_le_of_lt (pnatFinsetSum_le_rangeSum a hI hIm) (hsuper m)

private lemma pnatFinsetSum_lt_pnatFinsetSum {a : ℕ → ℕ+}
    (hsuper : ∀ m, ∑ l ∈ Finset.range m, (a l : ℕ) < (a m : ℕ))
    {I₁ I₂ : Finset ℕ} (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty)
    (hsep : ∀ i ∈ I₁, ∀ j ∈ I₂, i < j) :
    pnatFinsetSum a I₁ hI₁ < pnatFinsetSum a I₂ hI₂ := by
  have ⟨m, hm⟩ := hI₂
  change (pnatFinsetSum a I₁ hI₁ : ℕ) < (pnatFinsetSum a I₂ hI₂ : ℕ)
  exact lt_of_lt_of_le (pnatFinsetSum_lt_of_forall_lt hsuper hI₁ (fun i hi ↦ hsep i hi m hm))
    (Finset.single_le_sum (f := fun k ↦ (a k : ℕ)) (fun _ _ ↦ Nat.zero_le _) hm)

private lemma strictMono_of_superincreasing {a : ℕ → ℕ+}
    (hsuper : ∀ m, ∑ l ∈ Finset.range m, (a l : ℕ) < (a m : ℕ)) :
    StrictMono a := by
  intro i j hij
  change (a i : ℕ) < (a j : ℕ)
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := fun k ↦ (a k : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr hij))
    (hsuper j)

private lemma exists_superincreasing_thick_seq {T : Set ℕ+} (hT : Set.IsThickSet T) (E M : ℕ) :
    ∃ a : ℕ → ℕ+,
      (∀ m, a m ∈ T) ∧
      (∀ m, M < (a m : ℕ)) ∧
      (∀ m, ∑ l ∈ Finset.range m, (a l : ℕ) < (a m : ℕ)) ∧
      (∀ m (t : ℕ+), (t : ℕ) ≤ (max 1 (∑ l ∈ Finset.range m, (a l : ℕ))) ^ E → t * a m ∈ T) := by
  let step : ℕ → ℕ+ × ℕ := Nat.rec
    (let h0 := exists_gt_mul_mem_of_isThickSet hT (1 ^ E) M (one_le_pow₀ le_rfl)
     let a0 := Classical.choose h0
     (a0, (a0 : ℕ)))
    (fun _ prev ↦
      let hm := exists_gt_mul_mem_of_isThickSet hT ((max 1 prev.2) ^ E) (max M prev.2)
        (one_le_pow₀ (le_max_left 1 prev.2))
      let am := Classical.choose hm
      (am, prev.2 + (am : ℕ)))
  let a : ℕ → ℕ+ := fun m ↦ (step m).1
  have hsum : ∀ m, (step m).2 = ∑ l ∈ Finset.range (m + 1), (a l : ℕ) := by
    intro m
    induction m with
    | zero => simp [step, a]
    | succ m ih => rw [Finset.sum_range_succ, ← ih]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro m
    cases m with
    | zero =>
      exact (Classical.choose_spec
        (exists_gt_mul_mem_of_isThickSet hT (1 ^ E) M (one_le_pow₀ le_rfl))).2.1
    | succ m =>
      exact (Classical.choose_spec
        (exists_gt_mul_mem_of_isThickSet hT ((max 1 (step m).2) ^ E) (max M (step m).2)
          (one_le_pow₀ (le_max_left 1 (step m).2)))).2.1
  · intro m
    cases m with
    | zero =>
      exact (Classical.choose_spec
        (exists_gt_mul_mem_of_isThickSet hT (1 ^ E) M (one_le_pow₀ le_rfl))).1
    | succ m =>
      have hgt := (Classical.choose_spec
        (exists_gt_mul_mem_of_isThickSet hT ((max 1 (step m).2) ^ E) (max M (step m).2)
          (one_le_pow₀ (le_max_left 1 (step m).2)))).1
      exact lt_of_le_of_lt (le_max_left M (step m).2) hgt
  · intro m
    cases m with
    | zero => simp
    | succ m =>
      have hgt := (Classical.choose_spec
        (exists_gt_mul_mem_of_isThickSet hT ((max 1 (step m).2) ^ E) (max M (step m).2)
          (one_le_pow₀ (le_max_left 1 (step m).2)))).1
      rw [← hsum m]
      exact lt_of_le_of_lt (le_max_right M (step m).2) hgt
  · intro m t ht
    cases m with
    | zero =>
      have hspec := (Classical.choose_spec
        (exists_gt_mul_mem_of_isThickSet hT (1 ^ E) M (one_le_pow₀ le_rfl))).2.2
      exact hspec t (by simpa using ht)
    | succ m =>
      have hspec := (Classical.choose_spec
        (exists_gt_mul_mem_of_isThickSet hT ((max 1 (step m).2) ^ E) (max M (step m).2)
          (one_le_pow₀ (le_max_left 1 (step m).2)))).2.2
      exact hspec t (hsum m ▸ ht)

private lemma rangeSum_mono (a : ℕ → ℕ+) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    max 1 (∑ l ∈ Finset.range m₁, (a l : ℕ)) ≤ max 1 (∑ l ∈ Finset.range m₂, (a l : ℕ)) :=
  max_le_max_left 1 (Finset.sum_le_sum_of_subset (Finset.range_mono h))

/-- Scaling a sorted `n`-element subset `I` of a superincreasing thick sequence `a` by a cofactor
`P` with `P ≤ (max 1 (∑_{l < m₀} a_l)) ^ (n - 1)` and `P * ∑_{l ∈ I} a_l ∈ A` yields a
monochromatic sum-product chain in color `col`. -/
private lemma scaled_chain_of_prod_mem {c : ℕ+ → Fin 2} {col : Fin 2} {n M : ℕ} (hn : 1 ≤ n)
    {a : ℕ → ℕ+}
    (ha_gt : ∀ m, M < (a m : ℕ))
    (ha_super : ∀ m, ∑ l ∈ Finset.range m, (a l : ℕ) < (a m : ℕ))
    (ha_mul : ∀ m (t : ℕ+),
      (t : ℕ) ≤ (max 1 (∑ l ∈ Finset.range m, (a l : ℕ))) ^ (n ^ 2) → c (t * a m) = col)
    {P : ℕ+} {m₀ : ℕ}
    (hP : (P : ℕ) ≤ (max 1 (∑ l ∈ Finset.range m₀, (a l : ℕ))) ^ (n - 1))
    {I : Finset ℕ} (hIcard : I.card = n) (hIm₀ : ∀ l ∈ I, m₀ ≤ l)
    (hprod : c (P * pnatFinsetSum a I (Finset.card_pos.mp (by omega))) = col) :
    ∃ x : Fin n → ℕ+,
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ HasMonoSumProdChain c col hn x := by
  let e : Fin n ↪o ℕ := I.orderEmbOfFin hIcard
  let x : Fin n → ℕ+ := fun i ↦ P * a (e i)
  have he_mem : ∀ i : Fin n, e i ∈ I := fun i ↦ I.orderEmbOfFin_mem hIcard i
  have hP_le : ∀ i : Fin n, (P : ℕ) ≤ (max 1 (∑ l ∈ Finset.range (e i), (a l : ℕ))) ^ (n - 1) :=
    fun i ↦ le_trans hP (Nat.pow_le_pow_left (rangeSum_mono a (hIm₀ (e i) (he_mem i))) _)
  have ha_strict : StrictMono a := strictMono_of_superincreasing ha_super
  refine ⟨x, ?_, ?_, hasMonoSumProdChain_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    exact e.injective (ha_strict.injective (mul_left_cancel hij))
  · intro i
    exact lt_of_lt_of_le (ha_gt (e i)) (Nat.le_mul_of_pos_left _ P.pos)
  · intro i
    have hexp : n - 1 ≤ n ^ 2 :=
      le_trans (Nat.sub_le n 1) (sq n ▸ Nat.le_mul_self n)
    exact ha_mul (e i) P (le_trans (hP_le i) (Nat.pow_le_pow_right (le_max_left 1 _) hexp))
  · intro i
    have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
      ext j; simp [le_iff_eq_or_lt]
    have hprod_split :
        ∏ j ∈ Finset.univ.filter (· ≤ i), x j =
          ((∏ j ∈ Finset.univ.filter (· < i), x j) * P) * a (e i) := by
      rw [hfilt, Finset.prod_insert (by simp)]
      change (P * a (e i)) * ∏ j ∈ Finset.univ.filter (· < i), x j = _
      ring
    rw [hprod_split]
    set S : ℕ := max 1 (∑ l ∈ Finset.range (e i), (a l : ℕ))
    have hS1 : 1 ≤ S := le_max_left 1 _
    have hx_le : ∀ j ∈ Finset.univ.filter (· < i), (x j : ℕ) ≤ S ^ n := by
      intro j hj
      have hej : e j < e i := e.strictMono (Finset.mem_filter.mp hj).2
      have haj_le : (a (e j) : ℕ) ≤ S :=
        le_trans (Finset.single_le_sum (f := fun k ↦ (a k : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr hej)) (le_max_right 1 _)
      calc (x j : ℕ) = (P : ℕ) * (a (e j) : ℕ) := rfl
        _ ≤ S ^ (n - 1) * S := Nat.mul_le_mul (hP_le i) haj_le
        _ = S ^ (n - 1 + 1) := (pow_succ S (n - 1)).symm
        _ = S ^ n := by congr 1; omega
    have hcard_lt : (Finset.univ.filter (· < i)).card ≤ n - 1 := by
      have hsub : Finset.univ.filter (· < i) ⊆ Finset.univ.erase i := fun j hj ↦
        Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
      calc (Finset.univ.filter (· < i)).card
          ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
        _ = n - 1 := by simp [Finset.card_erase_of_mem]
    have h1 : ((∏ j ∈ Finset.univ.filter (· < i), x j : ℕ+) : ℕ) ≤ (S ^ n) ^ (n - 1) :=
      pnat_prod_le_pow _ x (one_le_pow₀ hS1) hcard_lt hx_le
    rw [← pow_mul] at h1
    have hexp : n * (n - 1) + (n - 1) ≤ n ^ 2 := by
      have hsq : n ^ 2 = n * (n - 1) + n := by
        calc n ^ 2 = n * n := sq n
          _ = n * (n - 1 + 1) := by congr 1; omega
          _ = n * (n - 1) + n := by ring
      omega
    have hprod_le : (((∏ j ∈ Finset.univ.filter (· < i), x j) * P : ℕ+) : ℕ) ≤ S ^ (n ^ 2) := by
      rw [PNat.mul_coe]
      calc ((∏ j ∈ Finset.univ.filter (· < i), x j : ℕ+) : ℕ) * (P : ℕ)
          ≤ S ^ (n * (n - 1)) * S ^ (n - 1) := Nat.mul_le_mul h1 (hP_le i)
        _ = S ^ (n * (n - 1) + (n - 1)) := (pow_add S _ _).symm
        _ ≤ S ^ (n ^ 2) := Nat.pow_le_pow_right hS1 hexp
    exact ha_mul (e i) _ hprod_le
  · have hsum_eq :
        (⟨∑ j : Fin n, (x j : ℕ), Finset.sum_pos (fun j _ ↦ (x j).pos)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ : ℕ+) =
          P * pnatFinsetSum a I (Finset.card_pos.mp (by omega)) := by
      apply PNat.eq
      change ∑ j : Fin n, (P : ℕ) * (a (e j) : ℕ) = (P : ℕ) * ∑ l ∈ I, (a l : ℕ)
      rw [← Finset.mul_sum]
      congr 1
      have himg : Finset.univ.image e = I := by
        ext l
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ he_mem j,
          fun hl ↦ Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin]; exact hl)⟩
      rw [← himg, Finset.sum_image (fun i _ j _ h ↦ e.injective h)]
    exact hsum_eq ▸ hprod

/-- If a 2-coloring of `ℕ+` has a multiplicatively thick color class, then for every `n ≥ 1`
and `M : ℕ` there exist `col' : Fin 2` and an injective `x : Fin n → ℕ+` with `∀ i, M < x i`
and `HasMonoSumProdChain c col' hn x`. -/
theorem thm_1_1_main_of_isThickSet (c : ℕ+ → Fin 2) (col : Fin 2)
    (hT : Set.IsThickSet {m : ℕ+ | c m = col}) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∃ (col' : Fin 2) (x : Fin n → ℕ+),
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ HasMonoSumProdChain c col' hn x := by
  -- Trivial base case `n = 1`.
  by_cases hn1 : n = 1
  · subst hn1
    let x0 : ℕ+ := ⟨M + 1, Nat.succ_pos M⟩
    refine ⟨c x0, fun _ ↦ x0, Function.injective_of_subsingleton _, fun _ ↦ Nat.lt_succ_self M,
      hasMonoSumProdChain_iff.mpr ⟨fun _ ↦ rfl, ?_, ?_⟩⟩
    · intro i
      have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact iff_of_true (Subsingleton.elim j i ▸ le_rfl) (Subsingleton.elim j i)
      rw [hfilt, Finset.prod_singleton]
    · have hsum : (⟨∑ _j : Fin 1, (x0 : ℕ), Finset.sum_pos (fun _ _ ↦ x0.pos)
          ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩⟩ : ℕ+) = x0 := by
        apply PNat.eq; simp
      rw [hsum]
  have hn2 : 2 ≤ n := by omega
  have hnsq_pos : 0 < n ^ 2 := Nat.pow_pos hn
  have hnsqn1_pos : 0 < n ^ 2 + n - 1 := by omega
  set other : Fin 2 := 1 - col
  obtain ⟨a, ha_mem, ha_gt, ha_super, ha_mul⟩ :=
    exists_superincreasing_thick_seq hT (n ^ 2) M
  have ha_strict : StrictMono a := strictMono_of_superincreasing ha_super
  -- Case 1: check whether some `n`-element sum of `a` has color `col`.
  by_cases hcase1 : ∃ (I : Finset ℕ) (hI : I.card = n),
      c (pnatFinsetSum a I (Finset.card_pos.mp (hI.symm ▸ hn))) = col
  · obtain ⟨I, hI, hIcol⟩ := hcase1
    have hP1 : ((1 : ℕ+) : ℕ) ≤ (max 1 (∑ l ∈ Finset.range 0, (a l : ℕ))) ^ (n - 1) := by simp
    obtain ⟨x, hinj, hgt, hchain⟩ := scaled_chain_of_prod_mem hn ha_gt ha_super ha_mul
      (P := 1) (m₀ := 0) hP1 hI (fun _ _ ↦ Nat.zero_le _) (by simpa using hIcol)
    exact ⟨col, x, hinj, hgt, hchain⟩
  have hall_n_other : ∀ (I : Finset ℕ) (hI : I.card = n),
      c (pnatFinsetSum a I (Finset.card_pos.mp (hI.symm ▸ hn))) = other := by
    intro I hI
    rcases fin2_eq_or_eq_sub col
        (c (pnatFinsetSum a I (Finset.card_pos.mp (hI.symm ▸ hn)))) with h | h
    · exact False.elim (hcase1 ⟨I, hI, h⟩)
    · exact h
  -- Case 2: check whether some increasing chain of `n` disjoint `n`-blocks has a prefix product
  -- in color `col`.
  by_cases hcase2 :
      ∃ (I : Fin n → Finset ℕ) (hcard : ∀ k, (I k).card = n),
        (∀ k₁ k₂ : Fin n, k₁ < k₂ → ∀ u ∈ I k₁, ∀ v ∈ I k₂, u < v) ∧
        ∃ j : Fin n,
          c (∏ k ∈ Finset.univ.filter (· ≤ j),
            pnatFinsetSum a (I k) (Finset.card_pos.mp ((hcard k).symm ▸ hn))) = col
  · obtain ⟨I, hcard, hsep, j, hjcol⟩ := hcase2
    let eI : Fin n ↪o ℕ := (I j).orderEmbOfFin (hcard j)
    let m₀ : ℕ := eI ⟨0, hn⟩
    have hm₀_mem : m₀ ∈ I j := (I j).orderEmbOfFin_mem (hcard j) ⟨0, hn⟩
    have hIm₀ : ∀ l ∈ I j, m₀ ≤ l := by
      intro l hl
      obtain ⟨r, rfl⟩ : l ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hl
      exact eI.monotone (Nat.zero_le r.1)
    let P : ℕ+ := ∏ k ∈ Finset.univ.filter (· < j),
      pnatFinsetSum a (I k) (Finset.card_pos.mp ((hcard k).symm ▸ hn))
    have hcard_lt : (Finset.univ.filter (· < j)).card ≤ n - 1 := by
      have hsub : Finset.univ.filter (· < j) ⊆ Finset.univ.erase j := fun k hk ↦
        Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩
      calc (Finset.univ.filter (· < j)).card
          ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
        _ = n - 1 := by simp [Finset.card_erase_of_mem]
    have hP_bound : (P : ℕ) ≤ (max 1 (∑ l ∈ Finset.range m₀, (a l : ℕ))) ^ (n - 1) :=
      pnat_prod_le_pow _ _ (le_max_left 1 _) hcard_lt fun k hk ↦
        le_trans (pnatFinsetSum_le_rangeSum a _
          (fun u hu ↦ hsep k j (Finset.mem_filter.mp hk).2 u hu m₀ hm₀_mem))
          (le_max_right 1 _)
    have hPprod : P * pnatFinsetSum a (I j) (Finset.card_pos.mp ((hcard j).symm ▸ hn)) =
        ∏ k ∈ Finset.univ.filter (· ≤ j),
          pnatFinsetSum a (I k) (Finset.card_pos.mp ((hcard k).symm ▸ hn)) := by
      have hfilt : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
        ext k; simp [le_iff_eq_or_lt]
      rw [hfilt, Finset.prod_insert (by simp), mul_comm]
    obtain ⟨x, hinj, hgt, hchain⟩ := scaled_chain_of_prod_mem hn ha_gt ha_super ha_mul
      hP_bound (hcard j) hIm₀ (hPprod.symm ▸ hjcol)
    exact ⟨col, x, hinj, hgt, hchain⟩
  -- Case 3: every `n^2`-element sum of `a` must lie in color `col`, else we finish in `other`.
  by_cases hcase3 : ∃ (J : Finset ℕ) (hJ : J.card = n ^ 2),
      c (pnatFinsetSum a J (Finset.card_pos.mp (hJ.symm ▸ hnsq_pos))) = other
  · obtain ⟨J, hJ, hJother⟩ := hcase3
    let eJ : Fin (n ^ 2) ↪o ℕ := J.orderEmbOfFin hJ
    have hidx_lt : ∀ k r : Fin n, k.1 * n + r.1 < n ^ 2 := fun k r ↦ by
      calc k.1 * n + r.1 < k.1 * n + n := Nat.add_lt_add_left r.isLt _
        _ = (k.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n k.isLt
        _ = n ^ 2 := (sq n).symm
    let block : Fin n → Finset ℕ := fun k ↦
      Finset.univ.image fun r : Fin n ↦ eJ ⟨k.1 * n + r.1, hidx_lt k r⟩
    have hblock_card : ∀ k : Fin n, (block k).card = n := fun k ↦ by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hr
        have hfin : (⟨k.1 * n + r₁.1, _⟩ : Fin (n ^ 2)) = ⟨k.1 * n + r₂.1, _⟩ := eJ.injective hr
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
    have hblock_sep : ∀ k₁ k₂ : Fin n, k₁ < k₂ → ∀ u ∈ block k₁, ∀ v ∈ block k₂, u < v := by
      intro k₁ k₂ hk u hu v hv
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hv
      apply eJ.strictMono
      change k₁.1 * n + r₁.1 < k₂.1 * n + r₂.1
      calc k₁.1 * n + r₁.1 < k₁.1 * n + n := Nat.add_lt_add_left r₁.isLt _
        _ = (k₁.1 + 1) * n := by ring
        _ ≤ k₂.1 * n := Nat.mul_le_mul_right n hk
        _ ≤ k₂.1 * n + r₂.1 := Nat.le_add_right _ _
    let x : Fin n → ℕ+ := fun k ↦
      pnatFinsetSum a (block k) (Finset.card_pos.mp ((hblock_card k).symm ▸ hn))
    have hx_strict : StrictMono x := fun k₁ k₂ hk ↦
      pnatFinsetSum_lt_pnatFinsetSum ha_super _ _ (hblock_sep k₁ k₂ hk)
    refine ⟨other, x, hx_strict.injective, fun k ↦ pnatFinsetSum_gt ha_gt _,
      hasMonoSumProdChain_iff.mpr ⟨fun k ↦ hall_n_other (block k) (hblock_card k), ?_, ?_⟩⟩
    · intro j
      rcases fin2_eq_or_eq_sub col (c (∏ k ∈ Finset.univ.filter (· ≤ j), x k)) with h | h
      · exact False.elim (hcase2 ⟨block, hblock_card, hblock_sep, j, h⟩)
      · exact h
    · have hsum_eq :
          (⟨∑ k : Fin n, (x k : ℕ), Finset.sum_pos (fun k _ ↦ (x k).pos)
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ : ℕ+) =
            pnatFinsetSum a J (Finset.card_pos.mp (hJ.symm ▸ hnsq_pos)) := by
        apply PNat.eq
        change ∑ k : Fin n, ∑ l ∈ block k, (a l : ℕ) = ∑ l ∈ J, (a l : ℕ)
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) block := by
          intro k₁ _ k₂ _ hne
          change Disjoint (block k₁) (block k₂)
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact lt_irrefl u (hblock_sep k₁ k₂ hlt u hu₁ u hu₂)
          · exact lt_irrefl u (hblock_sep k₂ k₁ hgt u hu₂ u hu₁)
        rw [← Finset.sum_biUnion hdisj]
        congr 1
        ext l
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, block, Finset.mem_image]
        constructor
        · rintro ⟨k, r, rfl⟩; exact J.orderEmbOfFin_mem hJ _
        · intro hl
          obtain ⟨t, rfl⟩ : l ∈ Set.range eJ := by rw [Finset.range_orderEmbOfFin]; exact hl
          refine ⟨⟨t.1 / n, Nat.div_lt_of_lt_mul (sq n ▸ t.isLt)⟩,
            ⟨t.1 % n, Nat.mod_lt t.1 hn⟩, ?_⟩
          congr 1; exact Fin.ext (by dsimp; exact Nat.div_add_mod' t.1 n)
      exact hsum_eq ▸ hJother
  have hall_nsq_col : ∀ (J : Finset ℕ) (hJ : J.card = n ^ 2),
      c (pnatFinsetSum a J (Finset.card_pos.mp (hJ.symm ▸ hnsq_pos))) = col := by
    intro J hJ
    rcases fin2_eq_or_eq_sub col
        (c (pnatFinsetSum a J (Finset.card_pos.mp (hJ.symm ▸ hnsq_pos)))) with h | h
    · exact h
    · exact False.elim (hcase3 ⟨J, hJ, h⟩)
  -- Case 4: every `(n^2 + n - 1)`-element sum of `a` must lie in color `other`, else we split
  -- into its smallest `n^2` elements and remaining `n - 1` singletons in color `col`.
  by_cases hcase4 : ∃ (K : Finset ℕ) (hK : K.card = n ^ 2 + n - 1),
      c (pnatFinsetSum a K (Finset.card_pos.mp (hK.symm ▸ hnsqn1_pos))) = col
  · obtain ⟨K, hK, hKcol⟩ := hcase4
    let eK : Fin (n ^ 2 + n - 1) ↪o ℕ := K.orderEmbOfFin hK
    let I0 : Finset ℕ :=
      Finset.univ.image fun r : Fin (n ^ 2) ↦ eK ⟨r.1, by have := r.isLt; omega⟩
    have hI0_card : I0.card = n ^ 2 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hr
        have hfin : (⟨r₁.1, _⟩ : Fin (n ^ 2 + n - 1)) = ⟨r₂.1, _⟩ := eK.injective hr
        exact Fin.ext (by have := congrArg Fin.val hfin; simpa using this)
    let x0 : ℕ+ := pnatFinsetSum a I0 (Finset.card_pos.mp (hI0_card.symm ▸ hnsq_pos))
    let idx : Fin n → ℕ := fun i ↦ eK ⟨n ^ 2 + (i.1 - 1), by have := i.isLt; omega⟩
    let x : Fin n → ℕ+ := fun i ↦ if i.1 = 0 then x0 else a (idx i)
    have hI0_lt_idx : ∀ i : Fin n, i.1 ≠ 0 → ∀ l ∈ I0, l < idx i := by
      intro i hi l hl
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hl
      apply eK.strictMono
      change r.1 < n ^ 2 + (i.1 - 1)
      have := r.isLt; omega
    have hx_strict : StrictMono x := by
      intro i j hij
      have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
      by_cases hi0 : i.1 = 0
      · simp only [x, hi0, hj0, ite_true, ite_false]
        exact pnatFinsetSum_lt_of_forall_lt ha_super _ (hI0_lt_idx j hj0)
      · simp only [x, hi0, hj0, ite_false]
        apply ha_strict
        apply eK.strictMono
        change n ^ 2 + (i.1 - 1) < n ^ 2 + (j.1 - 1)
        have : i.1 < j.1 := hij; omega
    refine ⟨col, x, hx_strict.injective, ?_, hasMonoSumProdChain_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      by_cases hi0 : i.1 = 0
      · simp only [x, hi0, ite_true]; exact pnatFinsetSum_gt ha_gt _
      · simp only [x, hi0, ite_false]; exact ha_gt _
    · intro i
      by_cases hi0 : i.1 = 0
      · simp only [x, hi0, ite_true]; exact hall_nsq_col I0 hI0_card
      · simp only [x, hi0, ite_false]; exact ha_mem _
    · intro i
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
        subst hi_eq
        have hfilt : Finset.univ.filter (· ≤ (⟨0, hn⟩ : Fin n)) = {⟨0, hn⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_def, Fin.ext_iff]
          omega
        rw [hfilt, Finset.prod_singleton]
        simp only [x, ite_true]; exact hall_nsq_col I0 hI0_card
      · have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
          ext j; simp [le_iff_eq_or_lt]
        rw [hfilt, Finset.prod_insert (by simp)]
        simp only [x, hi0, ite_false]
        rw [mul_comm]
        have hcard_lt : (Finset.univ.filter (· < i)).card ≤ n ^ 2 :=
          le_trans (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp))
            (sq n ▸ Nat.le_mul_self n)
        refine ha_mul (idx i) _ (pnat_prod_le_pow _ x (le_max_left 1 _) hcard_lt fun j hj ↦ ?_)
        have hji : j < i := (Finset.mem_filter.mp hj).2
        by_cases hj0 : j.1 = 0
        · simp only [x, hj0, ite_true]
          exact le_trans (pnatFinsetSum_le_rangeSum a _ (hI0_lt_idx i hi0)) (le_max_right 1 _)
        · simp only [x, hj0, ite_false]
          have hlt : idx j < idx i := by
            apply eK.strictMono
            change n ^ 2 + (j.1 - 1) < n ^ 2 + (i.1 - 1)
            have : j.1 < i.1 := hji; omega
          exact le_trans
            (Finset.single_le_sum (f := fun k ↦ (a k : ℕ)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr hlt)) (le_max_right 1 _)
    · have hsum_eq :
          (⟨∑ i : Fin n, (x i : ℕ), Finset.sum_pos (fun i _ ↦ (x i).pos)
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ : ℕ+) =
            pnatFinsetSum a K (Finset.card_pos.mp (hK.symm ▸ hnsqn1_pos)) := by
        apply PNat.eq
        change ∑ i : Fin n, (x i : ℕ) = ∑ l ∈ K, (a l : ℕ)
        let i0 : Fin n := ⟨0, hn⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hx0_val : (x i0 : ℕ) = ∑ l ∈ I0, (a l : ℕ) := by simp [x, i0, x0, pnatFinsetSum_coe]
        rw [hx0_val]
        let I1 : Finset ℕ := (Finset.univ.erase i0).image idx
        have hsum_erase : ∑ i ∈ Finset.univ.erase i0, (x i : ℕ) = ∑ l ∈ I1, (a l : ℕ) := by
          have hcongr : ∑ i ∈ Finset.univ.erase i0, (x i : ℕ) =
              ∑ i ∈ Finset.univ.erase i0, (a (idx i) : ℕ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp [x, hi0]
          rw [hcongr, Finset.sum_image]
          intro i₁ hi₁ i₂ hi₂ hidx
          have h1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
          have h2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
          have hfin : (⟨n ^ 2 + (i₁.1 - 1), _⟩ : Fin (n ^ 2 + n - 1)) =
              ⟨n ^ 2 + (i₂.1 - 1), _⟩ := eK.injective hidx
          exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
        rw [hsum_erase]
        have hdisj : Disjoint I0 I1 := by
          rw [Finset.disjoint_left]
          intro l hl0 hl1
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl1
          exact lt_irrefl (idx i)
            (hI0_lt_idx i (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)) (idx i) hl0)
        rw [← Finset.sum_union hdisj]
        congr 1
        ext l
        simp only [Finset.mem_union, I0, I1, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro (⟨r, rfl⟩ | ⟨i, _, rfl⟩) <;> exact K.orderEmbOfFin_mem hK _
        · intro hl
          obtain ⟨t, rfl⟩ : l ∈ Set.range eK := by rw [Finset.range_orderEmbOfFin]; exact hl
          by_cases ht : t.1 < n ^ 2
          · exact Or.inl ⟨⟨t.1, ht⟩, rfl⟩
          · refine Or.inr ⟨⟨t.1 - n ^ 2 + 1, by have := t.isLt; omega⟩, ?_, ?_⟩
            · exact ⟨fun h ↦ Nat.succ_ne_zero (t.1 - n ^ 2) (congrArg Fin.val h), trivial⟩
            · exact congrArg eK (Fin.ext (by dsimp; omega))
      exact hsum_eq ▸ hKcol
  have hall_nsqn1_other : ∀ (K : Finset ℕ) (hK : K.card = n ^ 2 + n - 1),
      c (pnatFinsetSum a K (Finset.card_pos.mp (hK.symm ▸ hnsqn1_pos))) = other := by
    intro K hK
    rcases fin2_eq_or_eq_sub col
        (c (pnatFinsetSum a K (Finset.card_pos.mp (hK.symm ▸ hnsqn1_pos)))) with h | h
    · exact False.elim (hcase4 ⟨K, hK, h⟩)
    · exact h
  -- Cases 5 & 6: consider disjoint `(n + 1)`-blocks `J k = [k*(n+1), (k+1)*(n+1))`.
  let J : ℕ → Finset ℕ := fun k ↦ Finset.Ico (k * (n + 1)) ((k + 1) * (n + 1))
  have hJcard : ∀ k, (J k).card = n + 1 := fun k ↦ by
    simp [J, Nat.card_Ico]; ring_nf; omega
  have hJne : ∀ k, (J k).Nonempty := fun k ↦ Finset.card_pos.mp (by rw [hJcard k]; omega)
  have hJsep : ∀ k₁ k₂, k₁ < k₂ → ∀ u ∈ J k₁, ∀ v ∈ J k₂, u < v := by
    intro k₁ k₂ hk u hu v hv
    have hu2 : u < (k₁ + 1) * (n + 1) := (Finset.mem_Ico.mp hu).2
    have hv1 : k₂ * (n + 1) ≤ v := (Finset.mem_Ico.mp hv).1
    have hle : (k₁ + 1) * (n + 1) ≤ k₂ * (n + 1) := Nat.mul_le_mul_right (n + 1) hk
    omega
  let s : ℕ → ℕ+ := fun k ↦ pnatFinsetSum a (J k) (hJne k)
  let SA : Set ℕ := {k : ℕ | c (s k) = col}
  let SB : Set ℕ := {k : ℕ | c (s k) = other}
  have hcov : SA ∪ SB = Set.univ := by
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, SA, SB]
    exact fin2_eq_or_eq_sub col (c (s k))
  have hinf : SA.Infinite ∨ SB.Infinite := by
    by_contra h
    push Not at h
    exact Set.infinite_univ (hcov ▸ h.1.union h.2)
  have hdisj_of_emb : ∀ (eF : Fin (n - 1) ↪o ℕ),
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (n - 1))) : Set (Fin (n - 1)))
        (fun r ↦ J (eF r)) := by
    intro eF r₁ _ r₂ _ hne
    change Disjoint (J (eF r₁)) (J (eF r₂))
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl u (hJsep _ _ (eF.strictMono hlt) u hu₁ u hu₂)
    · exact lt_irrefl u (hJsep _ _ (eF.strictMono hgt) u hu₂ u hu₁)
  have hmul_id : (n - 1) * (n + 1) + 1 = n ^ 2 := by
    calc (n - 1) * (n + 1) + 1
        = (n - 1) * ((n - 1) + 2) + 1 := by congr 2; omega
      _ = (n - 1 + 1) ^ 2 := by ring
      _ = n ^ 2 := by rw [Nat.sub_add_cancel hn]
  rcases hinf with hSA | hSB
  · -- Case 5: infinitely many `(n + 1)`-blocks in color `col`.
    obtain ⟨F, hFSA, hFcard⟩ := hSA.exists_subset_card_eq (n - 1)
    let eF : Fin (n - 1) ↪o ℕ := F.orderEmbOfFin hFcard
    have heF_mem : ∀ r : Fin (n - 1), c (s (eF r)) = col := fun r ↦
      hFSA (F.orderEmbOfFin_mem hFcard r)
    let m : ℕ := (eF ⟨n - 2, by omega⟩ + 1) * (n + 1)
    have hJ_lt_m : ∀ r : Fin (n - 1), ∀ l ∈ J (eF r), l < m := by
      intro r l hl
      have hl2 : l < (eF r + 1) * (n + 1) := (Finset.mem_Ico.mp hl).2
      have hle : eF r ≤ eF ⟨n - 2, by omega⟩ :=
        eF.monotone (show r.1 ≤ n - 2 by have := r.isLt; omega)
      have hmul : (eF r + 1) * (n + 1) ≤ m :=
        Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hle 1)
      omega
    let x : Fin n → ℕ+ := fun i ↦
      if i.1 = 0 then a m else s (eF ⟨i.1 - 1, by have := i.isLt; omega⟩)
    have hx_inj : Function.Injective x :=
      fin_zero_cons_injective hn x (fun r ↦ s (eF r))
        (fun r₁ r₂ hr ↦ pnatFinsetSum_lt_pnatFinsetSum ha_super _ _ (hJsep _ _ (eF.strictMono hr)))
        (fun r ↦ by
          change (s (eF r) : ℕ) < (x ⟨0, hn⟩ : ℕ)
          simpa [x] using pnatFinsetSum_lt_of_forall_lt ha_super _ (hJ_lt_m r))
        (fun i hi ↦ by simp [x, hi])
    refine ⟨col, x, hx_inj, ?_, hasMonoSumProdChain_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      by_cases hi0 : i.1 = 0
      · simp only [x, hi0, ite_true]; exact ha_gt m
      · simp only [x, hi0, ite_false]; exact pnatFinsetSum_gt ha_gt _
    · intro i
      by_cases hi0 : i.1 = 0
      · simp only [x, hi0, ite_true]; exact ha_mem m
      · simp only [x, hi0, ite_false]; exact heF_mem _
    · intro i
      let i0 : Fin n := ⟨0, hn⟩
      have hi0_mem : i0 ∈ Finset.univ.filter (· ≤ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
      rw [← Finset.mul_prod_erase _ _ hi0_mem]
      have hx0 : x i0 = a m := by simp [x, i0]
      rw [hx0, mul_comm]
      have hcard_le : ((Finset.univ.filter (· ≤ i)).erase i0).card ≤ n ^ 2 :=
        le_trans (le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp))
          (sq n ▸ Nat.le_mul_self n)
      refine ha_mul m _ (pnat_prod_le_pow _ x (le_max_left 1 _) hcard_le fun j hj ↦ ?_)
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp only [x, hj0, ite_false]
      exact le_trans (pnatFinsetSum_le_rangeSum a _ (hJ_lt_m _)) (le_max_right 1 _)
    · let K : Finset ℕ := insert m (Finset.univ.biUnion fun r : Fin (n - 1) ↦ J (eF r))
      have hdisjJ := hdisj_of_emb eF
      have hm_notmem : m ∉ Finset.univ.biUnion fun r : Fin (n - 1) ↦ J (eF r) := by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
        intro r hmr; exact lt_irrefl m (hJ_lt_m r m hmr)
      have hKcard : K.card = n ^ 2 := by
        rw [Finset.card_insert_of_notMem hm_notmem, Finset.card_biUnion hdisjJ]
        simp only [hJcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      have hsum_eq :
          (⟨∑ i : Fin n, (x i : ℕ), Finset.sum_pos (fun i _ ↦ (x i).pos)
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ : ℕ+) =
            pnatFinsetSum a K (Finset.card_pos.mp (hKcard.symm ▸ hnsq_pos)) := by
        apply PNat.eq
        change ∑ i : Fin n, (x i : ℕ) = ∑ l ∈ K, (a l : ℕ)
        rw [fin_sum_zero_cons hn (fun i ↦ (x i : ℕ)) (fun r ↦ (s (eF r) : ℕ))
          (fun i hi ↦ by simp [x, hi])]
        rw [Finset.sum_insert hm_notmem, Finset.sum_biUnion hdisjJ]
        simp [x, s, pnatFinsetSum_coe]
      exact hsum_eq ▸ hall_nsq_col K hKcard
  · -- Case 6: infinitely many `(n + 1)`-blocks in color `other`.
    obtain ⟨F, hFSB, hFcard⟩ := hSB.exists_subset_card_eq (n - 1)
    let eF : Fin (n - 1) ↪o ℕ := F.orderEmbOfFin hFcard
    have heF_mem : ∀ r : Fin (n - 1), c (s (eF r)) = other := fun r ↦
      hFSB (F.orderEmbOfFin_mem hFcard r)
    let m₀ : ℕ := (eF ⟨n - 2, by omega⟩ + 1) * (n + 1)
    have hJ_lt_m₀ : ∀ r : Fin (n - 1), ∀ l ∈ J (eF r), l < m₀ := by
      intro r l hl
      have hl2 : l < (eF r + 1) * (n + 1) := (Finset.mem_Ico.mp hl).2
      have hle : eF r ≤ eF ⟨n - 2, by omega⟩ :=
        eF.monotone (show r.1 ≤ n - 2 by have := r.isLt; omega)
      have hmul : (eF r + 1) * (n + 1) ≤ m₀ :=
        Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hle 1)
      omega
    let I0 : Finset ℕ := Finset.Ico m₀ (m₀ + n)
    have hI0_card : I0.card = n := by simp [I0, Nat.card_Ico]
    let x0 : ℕ+ := pnatFinsetSum a I0 (Finset.card_pos.mp (hI0_card.symm ▸ hn))
    let x : Fin n → ℕ+ := fun i ↦
      if i.1 = 0 then x0 else s (eF ⟨i.1 - 1, by have := i.isLt; omega⟩)
    by_cases hprod_col : ∃ r : Fin n, c (∏ j ∈ Finset.univ.filter (· ≤ r), x j) = col
    · -- Subcase 6b: some prefix product lies in color `col`; scale `I0` by the cofactor `P`.
      obtain ⟨r, hrcol⟩ := hprod_col
      let i0 : Fin n := ⟨0, hn⟩
      have hi0_mem : i0 ∈ Finset.univ.filter (· ≤ r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
      let P : ℕ+ := ∏ j ∈ (Finset.univ.filter (· ≤ r)).erase i0, x j
      have hcard_le : ((Finset.univ.filter (· ≤ r)).erase i0).card ≤ n - 1 := by
        have hsub : (Finset.univ.filter (· ≤ r)).erase i0 ⊆ Finset.univ.erase i0 :=
          Finset.erase_subset_erase i0 (Finset.filter_subset _ _)
        calc ((Finset.univ.filter (· ≤ r)).erase i0).card
            ≤ (Finset.univ.erase i0).card := Finset.card_le_card hsub
          _ = n - 1 := by simp [Finset.card_erase_of_mem]
      have hP_bound : (P : ℕ) ≤ (max 1 (∑ l ∈ Finset.range m₀, (a l : ℕ))) ^ (n - 1) :=
        pnat_prod_le_pow _ x (le_max_left 1 _) hcard_le fun j hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp only [x, hj0, ite_false]
          exact le_trans (pnatFinsetSum_le_rangeSum a _ (hJ_lt_m₀ _)) (le_max_right 1 _)
      have hPprod : P * x0 = ∏ j ∈ Finset.univ.filter (· ≤ r), x j := by
        have hx0_eq : x i0 = x0 := by simp [x, i0]
        rw [← Finset.mul_prod_erase _ _ hi0_mem, hx0_eq, mul_comm]
      obtain ⟨x', hinj', hgt', hchain'⟩ := scaled_chain_of_prod_mem hn ha_gt ha_super ha_mul
        hP_bound hI0_card (fun l hl ↦ (Finset.mem_Ico.mp hl).1) (hPprod.symm ▸ hrcol)
      exact ⟨col, x', hinj', hgt', hchain'⟩
    · -- Subcase 6a: all prefix products lie in color `other`; `x` itself finishes in `other`.
      have hx_inj : Function.Injective x :=
        fin_zero_cons_injective hn x (fun r ↦ s (eF r))
          (fun r₁ r₂ hr ↦
            pnatFinsetSum_lt_pnatFinsetSum ha_super _ _ (hJsep _ _ (eF.strictMono hr)))
          (fun r ↦ by
            have hlt : s (eF r) < x0 :=
              pnatFinsetSum_lt_pnatFinsetSum ha_super _ _
                (fun u hu v hv ↦ lt_of_lt_of_le (hJ_lt_m₀ r u hu) (Finset.mem_Ico.mp hv).1)
            simpa [x] using hlt)
          (fun i hi ↦ by simp [x, hi])
      refine ⟨other, x, hx_inj, ?_, hasMonoSumProdChain_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · intro i
        by_cases hi0 : i.1 = 0
        · simp only [x, hi0, ite_true]; exact pnatFinsetSum_gt ha_gt _
        · simp only [x, hi0, ite_false]; exact pnatFinsetSum_gt ha_gt _
      · intro i
        by_cases hi0 : i.1 = 0
        · simp only [x, hi0, ite_true]; exact hall_n_other I0 hI0_card
        · simp only [x, hi0, ite_false]; exact heF_mem _
      · intro r
        rcases fin2_eq_or_eq_sub col (c (∏ j ∈ Finset.univ.filter (· ≤ r), x j)) with h | h
        · exact False.elim (hprod_col ⟨r, h⟩)
        · exact h
      · let K : Finset ℕ := I0 ∪ Finset.univ.biUnion fun r : Fin (n - 1) ↦ J (eF r)
        have hdisjJ := hdisj_of_emb eF
        have hdisj0 : Disjoint I0 (Finset.univ.biUnion fun r : Fin (n - 1) ↦ J (eF r)) := by
          rw [Finset.disjoint_left]
          intro l hl0 hlU
          obtain ⟨r, _, hlr⟩ := Finset.mem_biUnion.mp hlU
          have h1 : m₀ ≤ l := (Finset.mem_Ico.mp hl0).1
          have h2 : l < m₀ := hJ_lt_m₀ r l hlr
          omega
        have hKcard : K.card = n ^ 2 + n - 1 := by
          rw [Finset.card_union_of_disjoint hdisj0, hI0_card, Finset.card_biUnion hdisjJ]
          simp only [hJcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          omega
        have hsum_eq :
            (⟨∑ i : Fin n, (x i : ℕ), Finset.sum_pos (fun i _ ↦ (x i).pos)
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ : ℕ+) =
              pnatFinsetSum a K (Finset.card_pos.mp (hKcard.symm ▸ hnsqn1_pos)) := by
          apply PNat.eq
          change ∑ i : Fin n, (x i : ℕ) = ∑ l ∈ K, (a l : ℕ)
          rw [fin_sum_zero_cons hn (fun i ↦ (x i : ℕ)) (fun r ↦ (s (eF r) : ℕ))
            (fun i hi ↦ by simp [x, hi])]
          rw [Finset.sum_union hdisj0, Finset.sum_biUnion hdisjJ]
          simp [x, x0, s, pnatFinsetSum_coe]
        exact hsum_eq ▸ hall_nsqn1_other K hKcard

/-! ### 4. Bridges from Monochromatic Moreira Configurations -/

/-- A monochromatic Moreira configuration with coefficient bound `1` together with monochromatic
step sizes yields a monochromatic sum-product chain `HasMonoSumProdChain`. -/
theorem hasMonoSumProdChain_of_moreira {c : ℕ+ → Fin 2} {col : Fin 2} {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℕ+} (hx : ∀ i, c (x i) = col) (hmor : HasMonoMoreiraConfig c col 1 x) :
    HasMonoSumProdChain c col hn x := by
  have hmor' := hasMonoMoreiraConfig_iff.mp hmor
  refine hasMonoSumProdChain_iff.mpr ⟨hx, ?_, ?_⟩
  · intro i
    have h0 := hmor' i (fun _ ↦ 0) (fun _ ↦ Nat.zero_le 1)
    have heq :
        (⟨((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
            ∑ j ∈ Finset.univ.filter (i < ·), 0 * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i), x j).pos _⟩ : ℕ+) =
          ∏ j ∈ Finset.univ.filter (· ≤ i), x j := by
      apply PNat.eq; simp
    exact heq ▸ h0
  · let i0 : Fin n := ⟨0, hn⟩
    have h1 := hmor' i0 (fun _ ↦ 1) (fun _ ↦ le_rfl)
    have heq :
        (⟨((∏ j ∈ Finset.univ.filter (· ≤ i0), x j : ℕ+) : ℕ) +
            ∑ j ∈ Finset.univ.filter (i0 < ·), 1 * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i0), x j).pos _⟩ : ℕ+) =
          ⟨∑ j : Fin n, (x j : ℕ), Finset.sum_pos (fun j _ ↦ (x j).pos)
            ⟨i0, Finset.mem_univ _⟩⟩ := by
      apply PNat.eq
      change ((∏ j ∈ Finset.univ.filter (· ≤ i0), x j : ℕ+) : ℕ) +
          ∑ j ∈ Finset.univ.filter (i0 < ·), 1 * (x j : ℕ) = ∑ j : Fin n, (x j : ℕ)
      have hle : Finset.univ.filter (· ≤ i0) = {i0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff, i0]
        omega
      have hgt : Finset.univ.filter (i0 < ·) = Finset.univ.erase i0 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Fin.lt_def, and_true, i0]
        rw [ne_eq, Fin.ext_iff]
        change 0 < j.1 ↔ ¬ j.1 = 0; omega
      rw [hle, Finset.prod_singleton, hgt]
      simp only [one_mul]
      exact Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (x j : ℕ)) (Finset.mem_univ i0)
    exact heq ▸ h1

/-- A monochromatic Moreira configuration of length `2` with coefficient bound `n` together with
monochromatic step sizes yields a monochromatic `{x 0, x 1, x 0 * x 1, x 0 + n * x 1}`
configuration. -/
theorem hasMonoQuad_m2_of_moreira {c : ℕ+ → Fin 2} {col : Fin 2} {n : ℕ+} {x : Fin 2 → ℕ+}
    (hx : ∀ i, c (x i) = col) (hmor : HasMonoMoreiraConfig c col (n : ℕ) x) :
    c (x 0) = col ∧ c (x 1) = col ∧ c (x 0 * x 1) = col ∧ c (x 0 + n * x 1) = col := by
  have hmor' := hasMonoMoreiraConfig_iff.mp hmor
  refine ⟨hx 0, hx 1, ?_, ?_⟩
  · have h1 := hmor' 1 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)
    have heq :
        (⟨((∏ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), x j : ℕ+) : ℕ) +
            ∑ j ∈ Finset.univ.filter ((1 : Fin 2) < ·), 0 * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), x j).pos _⟩ : ℕ+) =
          x 0 * x 1 := by
      apply PNat.eq
      have hfilt : Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        have := j.isLt; change j.1 ≤ 1 ↔ j.1 = 0 ∨ j.1 = 1; omega
      change ((∏ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), x j : ℕ+) : ℕ) +
          ∑ j ∈ Finset.univ.filter ((1 : Fin 2) < ·), 0 * (x j : ℕ) = (x 0 * x 1 : ℕ+)
      rw [hfilt, Finset.prod_pair (by decide)]
      simp
    exact heq ▸ h1
  · have h0 := hmor' 0 (fun _ ↦ (n : ℕ)) (fun _ ↦ le_rfl)
    have heq :
        (⟨((∏ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), x j : ℕ+) : ℕ) +
            ∑ j ∈ Finset.univ.filter ((0 : Fin 2) < ·), (n : ℕ) * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), x j).pos _⟩ : ℕ+) =
          x 0 + n * x 1 := by
      apply PNat.eq
      have hle : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        change j.1 ≤ 0 ↔ j.1 = 0; omega
      have hgt : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.lt_def, Fin.ext_iff]
        have := j.isLt; change 0 < j.1 ↔ j.1 = 1; omega
      change ((∏ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), x j : ℕ+) : ℕ) +
          ∑ j ∈ Finset.univ.filter ((0 : Fin 2) < ·), (n : ℕ) * (x j : ℕ) = (x 0 + n * x 1 : ℕ+)
      rw [hle, hgt, Finset.prod_singleton, Finset.sum_singleton]
      rfl
    exact heq ▸ h0

end Papers.arxiv_2205_12921
