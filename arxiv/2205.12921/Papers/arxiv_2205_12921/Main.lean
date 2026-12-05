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

public import Papers.arxiv_2205_12921.LocallyBalanced
public import Papers.arxiv_2205_12921.ThickColoring

/-!
# Main Monochromatic Sum-Product Theorems for arXiv:2205.12921

Combines the locally balanced case (`Papers.arxiv_2205_12921.LocallyBalanced`) and the thick
color-class case (`Papers.arxiv_2205_12921.ThickColoring`) to establish the unconditional main
results of Matt Bowen, *"Monochromatic products and sums in $2$-colorings of $\mathbb{N}$"*
(`arXiv:2205.12921`, *Advances in Mathematics*, 2025), under standard Lean axioms.

## Main declarations

- `thm_1_2_m2`: every 2-coloring of `ℕ+` contains a monochromatic `{x, y, x * y, x + n * y}`
  configuration for every `n : ℕ+`.
- `thm_1_1_main`: every 2-coloring of `ℕ+` contains arbitrarily large distinct monochromatic
  sum-product chains `{x_i, ∏_{j ≤ i} x_j, ∑_{j = 1}^n x_j}` for every `n ≥ 1`.
- `cor_infinitely_many_quads`, `cor_infinite_monoQuad_sets`: every 2-coloring of `ℕ+` contains
  arbitrarily large distinct monochromatic `{x, y, x * y, x + y}` pairs and infinitely many
  4-element monochromatic sets of this form.

## Source correspondence

- `Theorem 1.1` (`\label{main}`, `main.tex:97-99`): `thm_1_1_main`.
- `Theorem 1.2` (`\label{m2}`, `main.tex:106-108`): `thm_1_2_m2`.
- Abstract (`main.tex:80-82`, infinitely many monochromatic `{x, y, x * y, x + y}` sets):
  `cor_infinitely_many_quads`, `cor_infinite_monoQuad_sets`.
-/

public section

namespace Papers.arxiv_2205_12921

/-- **Theorem 1.2**: for every 2-coloring `c : ℕ+ → Fin 2` and every `n : ℕ+`,
there exist `col : Fin 2` and `x, y : ℕ+` such that `{x, y, x * y, x + n * y}` is monochromatic in
color `col`. -/
theorem thm_1_2_m2 (c : ℕ+ → Fin 2) (n : ℕ+) :
    ∃ (col : Fin 2) (x y : ℕ+),
      c x = col ∧ c y = col ∧ c (x * y) = col ∧ c (x + n * y) = col := by
  rcases isLocallyBalancedColoring_or_exists_isThickSet c with hbal | hT0 | hT1
  · obtain ⟨col, x, _, _, hx, hmor⟩ := thm_1_6_local_repaired c hbal (n := 2) (by decide) (n : ℕ) 0
    exact ⟨col, x 0, x 1, hasMonoQuad_m2_of_moreira hx hmor⟩
  · exact thm_1_2_m2_of_isThickSet c 0 hT0 n
  · exact thm_1_2_m2_of_isThickSet c 1 hT1 n

/-- **Theorem 1.1**: for every 2-coloring `c : ℕ+ → Fin 2`, every length `n ≥ 1`,
and every lower bound `M : ℕ`, there exist a color `col : Fin 2` and an injective tuple
`x : Fin n → ℕ+` with `M < (x i : ℕ)` for all `i` such that `HasMonoSumProdChain c col hn x`. -/
theorem thm_1_1_main (c : ℕ+ → Fin 2) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∃ (col : Fin 2) (x : Fin n → ℕ+),
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ HasMonoSumProdChain c col hn x := by
  rcases isLocallyBalancedColoring_or_exists_isThickSet c with hbal | hT0 | hT1
  · obtain ⟨col, x, hinj, hgt, hx, hmor⟩ := thm_1_6_local_repaired c hbal hn 1 M
    exact ⟨col, x, hinj, hgt, hasMonoSumProdChain_of_moreira hn hx hmor⟩
  · exact thm_1_1_main_of_isThickSet c 0 hT0 hn M
  · exact thm_1_1_main_of_isThickSet c 1 hT1 hn M

private lemma filter_le_one_fin2 :
    (Finset.univ.filter (· ≤ (1 : Fin 2)) : Finset (Fin 2)) = {0, 1} := by
  decide

private lemma univ_fin2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  decide

/-- For every 2-coloring `c : ℕ+ → Fin 2` and every lower bound `M : ℕ`, there exist `col : Fin 2`
and distinct `x, y : ℕ+` strictly exceeding `M` with `HasMonoQuad c col x y`. -/
theorem cor_infinitely_many_quads (c : ℕ+ → Fin 2) (M : ℕ) :
    ∃ (col : Fin 2) (x y : ℕ+),
      M < (x : ℕ) ∧ M < (y : ℕ) ∧ x ≠ y ∧ HasMonoQuad c col x y := by
  obtain ⟨col, x, hinj, hgt, hchain⟩ := thm_1_1_main c (n := 2) (by decide) M
  obtain ⟨hx_col, hprod_col, hsum_col⟩ := hasMonoSumProdChain_iff.mp hchain
  have hne : x 0 ≠ x 1 := hinj.ne (by decide)
  have hmul : ∏ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), x j = x 0 * x 1 := by
    rw [filter_le_one_fin2, Finset.prod_pair (by decide)]
  have hsum :
      (⟨∑ j : Fin 2, (x j : ℕ), Finset.sum_pos (fun j _ ↦ (x j).pos)
        ⟨⟨0, by decide⟩, Finset.mem_univ _⟩⟩ : ℕ+) = x 0 + x 1 := by
    apply PNat.eq
    change ∑ j : Fin 2, (x j : ℕ) = (x 0 : ℕ) + (x 1 : ℕ)
    rw [univ_fin2, Finset.sum_pair (by decide)]
  refine ⟨col, x 0, x 1, hgt 0, hgt 1, hne, hasMonoQuad_iff.mpr ⟨hx_col 0, hx_col 1, ?_, ?_⟩⟩
  · exact hmul ▸ hprod_col 1
  · exact hsum ▸ hsum_col

/-- Every 2-coloring `c : ℕ+ → Fin 2` admits infinitely many monochromatic 4-element sets of the
form `{x, y, x * y, x + y}`. -/
theorem cor_infinite_monoQuad_sets (c : ℕ+ → Fin 2) :
    ({S : Finset ℕ+ | S.card = 4 ∧
      ∃ (col : Fin 2) (x y : ℕ+), S = {x, y, x * y, x + y} ∧ HasMonoQuad c col x y}).Infinite := by
  intro hfin
  let M : ℕ := max 2 (hfin.toFinset.sup fun S ↦ S.sup PNat.val)
  obtain ⟨col, x, y, hxM, hyM, hxy, hquad⟩ := cor_infinitely_many_quads c M
  have hx3 : 3 ≤ (x : ℕ) := by have := le_trans (le_max_left 2 _) hxM.le; omega
  have hy3 : 3 ≤ (y : ℕ) := by have := le_trans (le_max_left 2 _) hyM.le; omega
  have hadd_lt_mul : x + y < x * y := by
    change (x : ℕ) + (y : ℕ) < (x : ℕ) * (y : ℕ)
    have h1 : 3 * (x : ℕ) ≤ (y : ℕ) * (x : ℕ) := Nat.mul_le_mul_right (x : ℕ) hy3
    have h2 : 3 * (y : ℕ) ≤ (x : ℕ) * (y : ℕ) := Nat.mul_le_mul_right (y : ℕ) hx3
    rw [Nat.mul_comm (y : ℕ) (x : ℕ)] at h1
    omega
  have hx_lt_add : x < x + y := by
    change (x : ℕ) < (x : ℕ) + (y : ℕ); exact Nat.lt_add_of_pos_right y.pos
  have hy_lt_add : y < x + y := by
    change (y : ℕ) < (x : ℕ) + (y : ℕ); exact Nat.lt_add_of_pos_left x.pos
  have hx_lt_mul : x < x * y := lt_trans hx_lt_add hadd_lt_mul
  have hy_lt_mul : y < x * y := lt_trans hy_lt_add hadd_lt_mul
  let S : Finset ℕ+ := {x, y, x * y, x + y}
  have hcard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hadd_lt_mul.ne'
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hy_lt_mul.ne h
      · exact hy_lt_add.ne h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact hxy h
      · exact hx_lt_mul.ne h
      · exact hx_lt_add.ne h
  have hSmem : S ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hcard, col, x, y, rfl, hquad⟩
  have hle_M : (x : ℕ) ≤ M := by
    calc (x : ℕ) ≤ S.sup PNat.val := Finset.le_sup (f := PNat.val) (Finset.mem_insert_self x _)
      _ ≤ hfin.toFinset.sup fun T ↦ T.sup PNat.val :=
        Finset.le_sup (f := fun T : Finset ℕ+ ↦ T.sup PNat.val) hSmem
      _ ≤ M := le_max_right _ _
  omega

end Papers.arxiv_2205_12921
