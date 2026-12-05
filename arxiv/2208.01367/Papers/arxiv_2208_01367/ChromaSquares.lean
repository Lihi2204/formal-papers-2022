module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Gutiérrez, Hugo Parlier, Paul Turner,
   "Quadratis Puzzles", arXiv:2208.01367, https://arxiv.org/abs/2208.01367. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01367.ExampleBoards

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Quadratis Puzzles: Chroma-Squares and Torus Configuration Spaces

Formalization of the chroma-squares puzzle family, exact configuration counts, torus move-group
generation and connectivity, and the `3 × 3` torus examples from
`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`).

## Main declarations

- `Papers.arxiv_2208_01367.chromaRowHomeConfig`,
  `Papers.arxiv_2208_01367.chromaColHomeConfig`,
  `Papers.arxiv_2208_01367.card_chromaSquares_config`,
  `Papers.arxiv_2208_01367.card_chromaSquares_six`,
  `Papers.arxiv_2208_01367.card_chromaSquares_six_approx`: row- and column-striped home
  configurations for the $N \times N$ chroma-squares puzzle, the exact multinomial count
  $(N^2)! / (N!)^N$, and the `6 × 6` value `2670177736637149247308800` matching Figure 7.
- `Papers.arxiv_2208_01367.alternatingGroup_le_moveGroup_gridTorus` and
  `Papers.arxiv_2208_01367.chromaSquares_configGraph_connected`: for $N \ge 3$ the torus move
  group contains the alternating group on `gridSquares N`, and for all $N \ge 1$ the
  chroma-squares configuration graph is connected.
- `Papers.arxiv_2208_01367.threeByThree36Scheme`,
  `Papers.arxiv_2208_01367.threeByThree36HomeConfig`,
  `Papers.arxiv_2208_01367.card_threeByThree36Config`,
  `Papers.arxiv_2208_01367.threeByThree36_configGraph_connected`: the 84-vertex `(3, 6)` puzzle
  on the `3 × 3` torus (Figure 6(a)) and proof that its configuration graph is connected.
- `Papers.arxiv_2208_01367.threeByThreeDistinctScheme`,
  `Papers.arxiv_2208_01367.threeByThreeDistinctHomeConfig`,
  `Papers.arxiv_2208_01367.card_threeByThreeDistinctConfig`,
  `Papers.arxiv_2208_01367.moveGroup_gridTorusThree_le_alternating`,
  `Papers.arxiv_2208_01367.threeByThreeDistinct_not_connected`: the 362880-vertex distinct-color
  `3 × 3` torus configuration graph and parity obstruction showing it is disconnected.

## Source correspondence

`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`):
- Section *The configuration spaces of puzzles* (L145–L165, Fig. 5 & Fig. 6(a)):
  `threeByThreeDistinctScheme`, `threeByThreeDistinctHomeConfig`,
  `card_threeByThreeDistinctConfig`, `moveGroup_gridTorusThree_le_alternating`,
  `threeByThreeDistinct_not_connected`, `threeByThree36Scheme`, `threeByThree36HomeConfig`,
  `card_threeByThree36Config`, `threeByThree36_configGraph_connected`.
- Section *Visualizing puzzle spaces -> The first examples: chroma-squares* (L207–L220, Fig. 7):
  `chromaRowHomeConfig`, `chromaColHomeConfig`, `card_chromaSquares_config_mul`,
  `card_chromaSquares_config`, `card_chromaSquares_six`, `card_chromaSquares_six_approx`,
  `alternatingGroup_le_moveGroup_gridTorus`, `chromaSquares_configGraph_connected`.

## Formalization notes

None in this module (standard Lean axioms only).
-/

public section

namespace Papers.arxiv_2208_01367

open scoped Nat

section ChromaSquaresCounts

/-- Row-striped home configuration for the `N × N` chroma-squares puzzle: square `(i, j)` receives
color `j`. -/
def chromaRowHomeConfig (N : ℕ) :
    Config (gridSquares N) (Fin N) (chromaScheme N) where
  color s := ((gridEquiv N).symm s).2
  card_fiber c := by
    have hbij : (Finset.univ.filter fun s : gridSquares N ↦
        ((gridEquiv N).symm s).2 = c).card = (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun s _ ↦ ((gridEquiv N).symm s).1) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro s₁ hs₁ s₂ hs₂ h
        have hc₁ : ((gridEquiv N).symm s₁).2 = c := (Finset.mem_filter.mp hs₁).2
        have hc₂ : ((gridEquiv N).symm s₂).2 = c := (Finset.mem_filter.mp hs₂).2
        exact (gridEquiv N).symm.injective (Prod.ext h (hc₁.trans hc₂.symm))
      · intro i _
        exact ⟨gridEquiv N (i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
    rw [chromaScheme_apply, hbij, Finset.card_univ, Fintype.card_fin]

/-- Color assignment formula for `chromaRowHomeConfig`. -/
@[simp]
theorem chromaRowHomeConfig_color (N : ℕ) (s : gridSquares N) :
    (chromaRowHomeConfig N).color s = ((gridEquiv N).symm s).2 := by
  rfl

/-- Evaluation of `chromaRowHomeConfig` on grid coordinates `(i, j)`. -/
theorem chromaRowHomeConfig_color_gridEquiv {N : ℕ} (i j : Fin N) :
    (chromaRowHomeConfig N).color (gridEquiv N (i, j)) = j := by
  simp

/-- Column-striped home configuration for the `N × N` chroma-squares puzzle: square `(i, j)`
receives color `i`. -/
def chromaColHomeConfig (N : ℕ) :
    Config (gridSquares N) (Fin N) (chromaScheme N) where
  color s := ((gridEquiv N).symm s).1
  card_fiber c := by
    have hbij : (Finset.univ.filter fun s : gridSquares N ↦
        ((gridEquiv N).symm s).1 = c).card = (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun s _ ↦ ((gridEquiv N).symm s).2) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro s₁ hs₁ s₂ hs₂ h
        have hc₁ : ((gridEquiv N).symm s₁).1 = c := (Finset.mem_filter.mp hs₁).2
        have hc₂ : ((gridEquiv N).symm s₂).1 = c := (Finset.mem_filter.mp hs₂).2
        exact (gridEquiv N).symm.injective (Prod.ext (hc₁.trans hc₂.symm) h)
      · intro j _
        exact ⟨gridEquiv N (c, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
    rw [chromaScheme_apply, hbij, Finset.card_univ, Fintype.card_fin]

/-- Color assignment formula for `chromaColHomeConfig`. -/
@[simp]
theorem chromaColHomeConfig_color (N : ℕ) (s : gridSquares N) :
    (chromaColHomeConfig N).color s = ((gridEquiv N).symm s).1 := by
  rfl

/-- Evaluation of `chromaColHomeConfig` on grid coordinates `(i, j)`. -/
theorem chromaColHomeConfig_color_gridEquiv {N : ℕ} (i j : Fin N) :
    (chromaColHomeConfig N).color (gridEquiv N (i, j)) = i := by
  simp

/-- Multiplicative factorial identity for the number of `N × N` chroma-squares configurations. -/
theorem card_chromaSquares_config_mul (N : ℕ) :
    Fintype.card (Config (gridSquares N) (Fin N) (chromaScheme N)) * (N !) ^ N = (N * N)! := by
  have hsum : ∑ c : Fin N, chromaScheme N c = Fintype.card (gridSquares N) := by
    simp [chromaScheme_apply, Fintype.card_coe, card_gridSquares]
  have hmul := card_config_mul_prod_factorial (gridSquares N) (Fin N) (chromaScheme N) hsum
  simpa [chromaScheme_apply, Fintype.card_coe, card_gridSquares, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using hmul

/-- Exact formula `(N * N)! / (N !)^N` for the number of `N × N` chroma-squares configurations. -/
theorem card_chromaSquares_config (N : ℕ) :
    Fintype.card (Config (gridSquares N) (Fin N) (chromaScheme N)) = (N * N)! / (N !) ^ N := by
  rw [← card_chromaSquares_config_mul N, Nat.mul_div_cancel _ (by positivity)]

/-- Exact number of configurations for the `6 × 6` chroma-squares puzzle. -/
theorem card_chromaSquares_six :
    Fintype.card (Config (gridSquares 6) (Fin 6) (chromaScheme 6)) =
      2670177736637149247308800 := by
  have hmul := card_chromaSquares_config_mul 6
  have h36 : (6 * 6)! = 2670177736637149247308800 * (6 !) ^ 6 := by
    norm_num [Nat.factorial]
  rw [h36] at hmul
  exact Nat.mul_right_cancel (by positivity) hmul

/-- Scientific-notation bracket confirming the `6 × 6` configuration count is approximately
`2.7 × 10 ^ 24`. -/
theorem card_chromaSquares_six_approx :
    (265 : ℕ) * 10 ^ 22 < Fintype.card (Config (gridSquares 6) (Fin 6) (chromaScheme 6)) ∧
      Fintype.card (Config (gridSquares 6) (Fin 6) (chromaScheme 6)) < 270 * 10 ^ 22 := by
  rw [card_chromaSquares_six]
  constructor <;> norm_num

end ChromaSquaresCounts

section ChromaSquaresConnected

private lemma horizMovePerm_gridTorusOrigami_inv {N : ℕ} [NeZero N] (i j i' j' : Fin N) :
    (horizMovePerm (gridTorusOrigami N) (gridEquiv N (i, j)))⁻¹ (gridEquiv N (i', j')) =
      gridEquiv N (if j = j' then i' - 1 else i', j') := by
  rw [Equiv.Perm.inv_eq_iff_eq, horizMovePerm_gridTorusOrigami]
  split_ifs <;> simp

private lemma vertMovePerm_gridTorusOrigami_inv {N : ℕ} [NeZero N] (i j i' j' : Fin N) :
    (vertMovePerm (gridTorusOrigami N) (gridEquiv N (i, j)))⁻¹ (gridEquiv N (i', j')) =
      gridEquiv N (i', if i = i' then j' - 1 else j') := by
  rw [Equiv.Perm.inv_eq_iff_eq, vertMovePerm_gridTorusOrigami]
  split_ifs <;> simp

private lemma conj_basePair_threeCycle {α : Type*} [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} {a b x : α} (σ : Equiv.Perm α) (hσ : σ ∈ H)
    (hτ : Equiv.swap a x * Equiv.swap a b ∈ H) (ha : σ a = a) (hb : σ b = b) :
    Equiv.swap a (σ x) * Equiv.swap a b ∈ H := by
  have hconj : σ * (Equiv.swap a x * Equiv.swap a b) * σ⁻¹ =
      Equiv.swap a (σ x) * Equiv.swap a b := by
    calc
      σ * (Equiv.swap a x * Equiv.swap a b) * σ⁻¹
          = (σ * Equiv.swap a x) * Equiv.swap a b * σ⁻¹ := by simp only [mul_assoc]
      _ = (Equiv.swap (σ a) (σ x) * σ) * Equiv.swap a b * σ⁻¹ := by
        rw [Equiv.mul_swap_eq_swap_mul σ]
      _ = Equiv.swap a (σ x) * (σ * Equiv.swap a b) * σ⁻¹ := by
        simp only [ha, mul_assoc]
      _ = Equiv.swap a (σ x) * (Equiv.swap (σ a) (σ b) * σ) * σ⁻¹ := by
        rw [Equiv.mul_swap_eq_swap_mul σ]
      _ = Equiv.swap a (σ x) * Equiv.swap a b * (σ * σ⁻¹) := by
        simp only [ha, hb, mul_assoc]
      _ = Equiv.swap a (σ x) * Equiv.swap a b := by rw [mul_inv_cancel, mul_one]
  rw [← hconj]
  exact Subgroup.mul_mem H (Subgroup.mul_mem H hσ hτ) (Subgroup.inv_mem H hσ)

/-- For every `N ≥ 3`, the move group of the `N × N` torus board contains the alternating group on
`gridSquares N`. -/
theorem alternatingGroup_le_moveGroup_gridTorus (N : ℕ) (hN : 3 ≤ N) :
    alternatingGroup (gridSquares N) ≤ moveGroup (gridTorusOrigami N) := by
  have : NeZero N := ⟨by omega⟩
  let a := gridEquiv N (0, 0)
  let b := gridEquiv N (0, 1)
  have h01 : (0 : Fin N) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    have hv1 : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_zero, hv1] at hv
    omega
  have h02 : (0 : Fin N) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    have hv2 : (2 : Fin N).1 = 2 := by change 2 % N = 2; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_zero, hv2] at hv
    omega
  have h12 : (1 : Fin N) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    have hv1 : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
    have hv2 : (2 : Fin N).1 = 2 := by change 2 % N = 2; exact Nat.mod_eq_of_lt (by omega)
    rw [hv1, hv2] at hv
    omega
  have h0m1 : (0 : Fin N) ≠ 0 - 1 := by
    intro h
    have h1 := congrArg (· + (1 : Fin N)) h
    simp only [zero_add, sub_add_cancel] at h1
    exact h01 h1.symm
  let h₀ := horizMovePerm (gridTorusOrigami N) a
  let v₀ := vertMovePerm (gridTorusOrigami N) a
  have hcomm : (h₀ * v₀ * h₀⁻¹ * v₀⁻¹)⁻¹ =
      Equiv.swap a (gridEquiv N (1, 0)) * Equiv.swap a b := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv N).surjective x
    rw [Equiv.Perm.inv_eq_iff_eq]
    have hab : a ≠ b := fun h ↦ h01 (congrArg Prod.snd ((gridEquiv N).injective h))
    have hac : a ≠ gridEquiv N (1, 0) :=
      fun h ↦ h01 (congrArg Prod.fst ((gridEquiv N).injective h))
    have hbc : b ≠ gridEquiv N (1, 0) :=
      fun h ↦ h01 (congrArg Prod.fst ((gridEquiv N).injective h))
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · subst hi0 hj0
        change gridEquiv N (0, 0) =
          h₀ (v₀ (h₀⁻¹ (v₀⁻¹ (Equiv.swap a (gridEquiv N (1, 0)) (Equiv.swap a b a)))))
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
        dsimp only [b, a, v₀, h₀]
        rw [vertMovePerm_gridTorusOrigami_inv, ite_eq_left rfl, sub_self,
          horizMovePerm_gridTorusOrigami_inv, ite_eq_left rfl,
          vertMovePerm_gridTorusOrigami, ite_eq_right h0m1,
          horizMovePerm_gridTorusOrigami, ite_eq_left rfl, sub_add_cancel]
      · by_cases hj1 : j = 1
        · subst hi0 hj1
          change gridEquiv N (0, 1) =
            h₀ (v₀ (h₀⁻¹ (v₀⁻¹ (Equiv.swap a (gridEquiv N (1, 0)) (Equiv.swap a b b)))))
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          dsimp only [a, v₀, h₀]
          rw [vertMovePerm_gridTorusOrigami_inv, ite_eq_right h01,
            horizMovePerm_gridTorusOrigami_inv, ite_eq_left rfl, sub_self,
            vertMovePerm_gridTorusOrigami, ite_eq_left rfl, zero_add,
            horizMovePerm_gridTorusOrigami, ite_eq_right h01]
        · have hj0' : (0 : Fin N) ≠ j := fun h ↦ hj0 h.symm
          have hjm1 : (0 : Fin N) ≠ j - 1 :=
            fun h ↦ hj1 ((eq_add_of_sub_eq h.symm).trans (zero_add 1))
          have hne_a : gridEquiv N (i, j) ≠ a := by
            subst hi0
            intro h
            exact hj0 (congrArg Prod.snd ((gridEquiv N).injective h))
          have hne_b : gridEquiv N (i, j) ≠ b := by
            subst hi0
            intro h
            exact hj1 (congrArg Prod.snd ((gridEquiv N).injective h))
          have hne_c : gridEquiv N (i, j) ≠ gridEquiv N (1, 0) := by
            subst hi0
            intro h
            exact h01 (congrArg Prod.fst ((gridEquiv N).injective h))
          subst hi0
          rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
            Equiv.swap_apply_of_ne_of_ne hne_a hne_c]
          dsimp only [a, v₀, h₀]
          rw [vertMovePerm_gridTorusOrigami_inv, ite_eq_left rfl,
            horizMovePerm_gridTorusOrigami_inv, ite_eq_right hjm1,
            vertMovePerm_gridTorusOrigami, ite_eq_left rfl, sub_add_cancel,
            horizMovePerm_gridTorusOrigami, ite_eq_right hj0']
    · by_cases hj0 : j = 0
      · by_cases hi1 : i = 1
        · subst hi1 hj0
          change gridEquiv N (1, 0) =
            h₀ (v₀ (h₀⁻¹ (v₀⁻¹ (Equiv.swap a (gridEquiv N (1, 0))
              (Equiv.swap a b (gridEquiv N (1, 0)))))))
          rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right]
          dsimp only [a, v₀, h₀]
          rw [vertMovePerm_gridTorusOrigami_inv, ite_eq_left rfl,
            horizMovePerm_gridTorusOrigami_inv, ite_eq_right h0m1,
            vertMovePerm_gridTorusOrigami, ite_eq_left rfl, sub_add_cancel,
            horizMovePerm_gridTorusOrigami, ite_eq_left rfl, zero_add]
        · have hi0' : (0 : Fin N) ≠ i := fun h ↦ hi0 h.symm
          have him1 : (0 : Fin N) ≠ i - 1 :=
            fun h ↦ hi1 ((eq_add_of_sub_eq h.symm).trans (zero_add 1))
          have hne_a : gridEquiv N (i, 0) ≠ a :=
            fun h ↦ hi0 (congrArg Prod.fst ((gridEquiv N).injective h))
          have hne_b : gridEquiv N (i, 0) ≠ b :=
            fun h ↦ hi0 (congrArg Prod.fst ((gridEquiv N).injective h))
          have hne_c : gridEquiv N (i, 0) ≠ gridEquiv N (1, 0) :=
            fun h ↦ hi1 (congrArg Prod.fst ((gridEquiv N).injective h))
          subst hj0
          rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
            Equiv.swap_apply_of_ne_of_ne hne_a hne_c]
          dsimp only [a, v₀, h₀]
          rw [vertMovePerm_gridTorusOrigami_inv, ite_eq_right hi0',
            horizMovePerm_gridTorusOrigami_inv, ite_eq_left rfl,
            vertMovePerm_gridTorusOrigami, ite_eq_right him1,
            horizMovePerm_gridTorusOrigami, ite_eq_left rfl, sub_add_cancel]
      · have hi0' : (0 : Fin N) ≠ i := fun h ↦ hi0 h.symm
        have hj0' : (0 : Fin N) ≠ j := fun h ↦ hj0 h.symm
        have hne_a : gridEquiv N (i, j) ≠ a :=
          fun h ↦ hi0 (congrArg Prod.fst ((gridEquiv N).injective h))
        have hne_b : gridEquiv N (i, j) ≠ b :=
          fun h ↦ hi0 (congrArg Prod.fst ((gridEquiv N).injective h))
        have hne_c : gridEquiv N (i, j) ≠ gridEquiv N (1, 0) :=
          fun h ↦ hj0 (congrArg Prod.snd ((gridEquiv N).injective h))
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
          Equiv.swap_apply_of_ne_of_ne hne_a hne_c]
        dsimp only [a, v₀, h₀]
        rw [vertMovePerm_gridTorusOrigami_inv, ite_eq_right hi0',
          horizMovePerm_gridTorusOrigami_inv, ite_eq_right hj0',
          vertMovePerm_gridTorusOrigami, ite_eq_right hi0',
          horizMovePerm_gridTorusOrigami, ite_eq_right hj0']
  have hc10 : Equiv.swap a (gridEquiv N (1, 0)) * Equiv.swap a b ∈
      moveGroup (gridTorusOrigami N) := by
    rw [← hcomm]
    refine Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (horizMovePerm_mem_moveGroup _ a) (vertMovePerm_mem_moveGroup _ a))
      (Subgroup.inv_mem _ (horizMovePerm_mem_moveGroup _ a)))
      (Subgroup.inv_mem _ (vertMovePerm_mem_moveGroup _ a)))
  let v₁ := vertMovePerm (gridTorusOrigami N) (gridEquiv N (1, 0))
  have hv1_a : v₁ a = a := by
    dsimp only [v₁, a]
    rw [vertMovePerm_gridTorusOrigami, ite_eq_right h01.symm]
  have hv1_b : v₁ b = b := by
    dsimp only [v₁, b]
    rw [vertMovePerm_gridTorusOrigami, ite_eq_right h01.symm]
  have hc11 : Equiv.swap a (gridEquiv N (1, 1)) * Equiv.swap a b ∈
      moveGroup (gridTorusOrigami N) := by
    have hstep : v₁ (gridEquiv N (1, 0)) = gridEquiv N (1, 1) := by
      dsimp only [v₁]
      rw [vertMovePerm_gridTorusOrigami, ite_eq_left rfl, zero_add]
    rw [← hstep]
    exact conj_basePair_threeCycle v₁ (vertMovePerm_mem_moveGroup _ _) hc10 hv1_a hv1_b
  have hc12 : Equiv.swap a (gridEquiv N (1, 2)) * Equiv.swap a b ∈
      moveGroup (gridTorusOrigami N) := by
    have hstep : v₁ (gridEquiv N (1, 1)) = gridEquiv N (1, 2) := by
      have hv1 : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
      have hv2 : (2 : Fin N).1 = 2 := by change 2 % N = 2; exact Nat.mod_eq_of_lt (by omega)
      have h112 : (1 : Fin N) + 1 = 2 :=
        Fin.ext (by rw [Fin.val_add, hv1, hv2, Nat.mod_eq_of_lt (by omega)])
      dsimp only [v₁]
      rw [vertMovePerm_gridTorusOrigami, ite_eq_left rfl, h112]
    rw [← hstep]
    exact conj_basePair_threeCycle v₁ (vertMovePerm_mem_moveGroup _ _) hc11 hv1_a hv1_b
  let h₂ := horizMovePerm (gridTorusOrigami N) (gridEquiv N (0, 2))
  have hh2_a : h₂ a = a := by
    dsimp only [h₂, a]
    rw [horizMovePerm_gridTorusOrigami, ite_eq_right h02.symm]
  have hh2_b : h₂ b = b := by
    dsimp only [h₂, b]
    rw [horizMovePerm_gridTorusOrigami, ite_eq_right h12.symm]
  have hrow2_nat : ∀ k : ℕ,
      Equiv.swap a (gridEquiv N (1 + Fin.ofNat N k, 2)) * Equiv.swap a b ∈
        moveGroup (gridTorusOrigami N) := by
    intro k
    induction k with
    | zero => simpa using hc12
    | succ m ih =>
      have hstep : h₂ (gridEquiv N (1 + Fin.ofNat N m, 2)) =
          gridEquiv N (1 + Fin.ofNat N (m + 1), 2) := by
        have hsucc : Fin.ofNat N (m + 1) = Fin.ofNat N m + 1 :=
          Fin.ext (by simp [Fin.val_add])
        dsimp only [h₂]
        rw [horizMovePerm_gridTorusOrigami, ite_eq_left rfl, hsucc, add_assoc]
      rw [← hstep]
      exact conj_basePair_threeCycle h₂ (horizMovePerm_mem_moveGroup _ _) ih hh2_a hh2_b
  have hrow2 : ∀ i : Fin N,
      Equiv.swap a (gridEquiv N (i, 2)) * Equiv.swap a b ∈
        moveGroup (gridTorusOrigami N) := by
    intro i
    have hi : 1 + Fin.ofNat N (i - 1).1 = i := by
      have hcast : Fin.ofNat N (i - 1).1 = i - 1 := Fin.ext (by simp)
      rw [hcast, add_sub_cancel]
    simpa [hi] using hrow2_nat (i - 1).1
  have hcol_ne0 : ∀ (i j : Fin N), i ≠ 0 →
      Equiv.swap a (gridEquiv N (i, j)) * Equiv.swap a b ∈
        moveGroup (gridTorusOrigami N) := by
    intro i j hi0
    let vᵢ := vertMovePerm (gridTorusOrigami N) (gridEquiv N (i, 0))
    have hvi_a : vᵢ a = a := by
      dsimp only [vᵢ, a]
      rw [vertMovePerm_gridTorusOrigami, ite_eq_right hi0]
    have hvi_b : vᵢ b = b := by
      dsimp only [vᵢ, b]
      rw [vertMovePerm_gridTorusOrigami, ite_eq_right hi0]
    have hcol_nat : ∀ k : ℕ,
        Equiv.swap a (gridEquiv N (i, 2 + Fin.ofNat N k)) * Equiv.swap a b ∈
          moveGroup (gridTorusOrigami N) := by
      intro k
      induction k with
      | zero => simpa using hrow2 i
      | succ m ih =>
        have hstep : vᵢ (gridEquiv N (i, 2 + Fin.ofNat N m)) =
            gridEquiv N (i, 2 + Fin.ofNat N (m + 1)) := by
          have hsucc : Fin.ofNat N (m + 1) = Fin.ofNat N m + 1 :=
            Fin.ext (by simp [Fin.val_add])
          dsimp only [vᵢ]
          rw [vertMovePerm_gridTorusOrigami, ite_eq_left rfl, hsucc, add_assoc]
        rw [← hstep]
        exact conj_basePair_threeCycle vᵢ (vertMovePerm_mem_moveGroup _ _) ih hvi_a hvi_b
    have hj : 2 + Fin.ofNat N (j - 2).1 = j := by
      have hcast : Fin.ofNat N (j - 2).1 = j - 2 := Fin.ext (by simp)
      rw [hcast, add_sub_cancel]
    simpa [hj] using hcol_nat (j - 2).1
  refine alternatingGroup_le_of_basePair_threeCycles (a := a) (b := b) fun x hxa hxb ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv N).surjective x
  by_cases hi0 : i = 0
  · subst hi0
    have hj0 : j ≠ 0 := fun h ↦ hxa (by subst h; rfl)
    have hj1 : j ≠ 1 := fun h ↦ hxb (by subst h; rfl)
    let hⱼ := horizMovePerm (gridTorusOrigami N) (gridEquiv N (0, j))
    have hhj_a : hⱼ⁻¹ a = a := by
      dsimp only [hⱼ, a]
      rw [horizMovePerm_gridTorusOrigami_inv, ite_eq_right hj0]
    have hhj_b : hⱼ⁻¹ b = b := by
      dsimp only [hⱼ, b]
      rw [horizMovePerm_gridTorusOrigami_inv, ite_eq_right hj1]
    have hstep : hⱼ⁻¹ (gridEquiv N (1, j)) = gridEquiv N (0, j) := by
      dsimp only [hⱼ]
      rw [horizMovePerm_gridTorusOrigami_inv, ite_eq_left rfl, sub_self]
    rw [← hstep]
    exact conj_basePair_threeCycle hⱼ⁻¹ (Subgroup.inv_mem _ (horizMovePerm_mem_moveGroup _ _))
      (hcol_ne0 1 j h01.symm) hhj_a hhj_b
  · exact hcol_ne0 i j hi0

private lemma two_by_two_config_reachable (f : Config (gridSquares 2) (Fin 2) (chromaScheme 2)) :
    (configGraph (gridTorusOrigami 2) (chromaScheme 2)).Reachable
      (chromaRowHomeConfig 2) f := by
  rw [configGraph_reachable_iff_mem_moveGroup]
  have h2 : chromaScheme 2 0 = 2 := by simp
  have hcard0 :
      (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ f.color (gridEquiv 2 p) = 0).card = 2 := by
    have hf0 := f.card_fiber 0
    rw [h2] at hf0
    refine (Finset.card_bij (fun p _ ↦ gridEquiv 2 p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ (gridEquiv 2).injective h)
      (fun s hs ↦ ⟨(gridEquiv 2).symm s,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hs).2⟩,
        (gridEquiv 2).apply_symm_apply s⟩)).trans hf0
  let h₀ := horizMovePerm (gridTorusOrigami 2) (gridEquiv 2 (0, 0))
  let h₁ := horizMovePerm (gridTorusOrigami 2) (gridEquiv 2 (0, 1))
  let v₀ := vertMovePerm (gridTorusOrigami 2) (gridEquiv 2 (0, 0))
  let v₁ := vertMovePerm (gridTorusOrigami 2) (gridEquiv 2 (1, 0))
  have hh0 : h₀ ∈ moveGroup (gridTorusOrigami 2) := horizMovePerm_mem_moveGroup _ _
  have hh1 : h₁ ∈ moveGroup (gridTorusOrigami 2) := horizMovePerm_mem_moveGroup _ _
  have hv0 : v₀ ∈ moveGroup (gridTorusOrigami 2) := vertMovePerm_mem_moveGroup _ _
  have hv1 : v₁ ∈ moveGroup (gridTorusOrigami 2) := vertMovePerm_mem_moveGroup _ _
  have hext : ∀ g : Equiv.Perm (gridSquares 2),
      (∀ i j : Fin 2, f.color (gridEquiv 2 (i, j)) =
        (chromaRowHomeConfig 2).color (g⁻¹ (gridEquiv 2 (i, j)))) →
      f = applyMove g (chromaRowHomeConfig 2) := by
    intro g hg
    apply Config.ext
    funext s
    obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv 2).surjective s
    rw [applyMove_color]
    exact hg i j
  generalize hc00 : f.color (gridEquiv 2 (0, 0)) = c00
  generalize hc10 : f.color (gridEquiv 2 (1, 0)) = c10
  generalize hc01 : f.color (gridEquiv 2 (0, 1)) = c01
  generalize hc11 : f.color (gridEquiv 2 (1, 1)) = c11
  have hsum : (if c00 = 0 then 1 else 0) + (if c01 = 0 then 1 else 0) +
      (if c10 = 0 then 1 else 0) + (if c11 = 0 then 1 else 0) = 2 := by
    have huniv : (Finset.univ : Finset (Fin 2 × Fin 2)) =
        {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
    have hcard_eq : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
        f.color (gridEquiv 2 p) = 0).card =
        (if c00 = 0 then 1 else 0) + (if c01 = 0 then 1 else 0) +
          (if c10 = 0 then 1 else 0) + (if c11 = 0 then 1 else 0) := by
      rw [huniv, Finset.card_filter,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), hc00, hc01, hc10, hc11]
      omega
    exact hcard_eq.symm.trans hcard0
  have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases hfin2 c00 with rfl | rfl <;> rcases hfin2 c10 with rfl | rfl <;>
      rcases hfin2 c01 with rfl | rfl <;> rcases hfin2 c11 with rfl | rfl <;>
    try exact absurd hsum (by decide)
  · refine ⟨1, Subgroup.one_mem _, hext 1 fun i j ↦ ?_⟩
    rw [inv_one, Equiv.Perm.one_apply, chromaRowHomeConfig_color, Equiv.symm_apply_apply]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      first | rw [hc00] | rw [hc10] | rw [hc01] | rw [hc11]
  · refine ⟨h₀ * v₀, Subgroup.mul_mem _ hh0 hv0, hext (h₀ * v₀) fun i j ↦ ?_⟩
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    dsimp only [h₀, v₀]
    rw [horizMovePerm_gridTorusOrigami_inv, vertMovePerm_gridTorusOrigami_inv,
      chromaRowHomeConfig_color, Equiv.symm_apply_apply]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      first | (rw [hc00]; decide) | (rw [hc10]; decide) |
        (rw [hc01]; decide) | (rw [hc11]; decide)
  · refine ⟨v₁, hv1, hext v₁ fun i j ↦ ?_⟩
    dsimp only [v₁]
    rw [vertMovePerm_gridTorusOrigami_inv, chromaRowHomeConfig_color, Equiv.symm_apply_apply]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      first | (rw [hc00]; decide) | (rw [hc10]; decide) |
        (rw [hc01]; decide) | (rw [hc11]; decide)
  · refine ⟨v₀, hv0, hext v₀ fun i j ↦ ?_⟩
    dsimp only [v₀]
    rw [vertMovePerm_gridTorusOrigami_inv, chromaRowHomeConfig_color, Equiv.symm_apply_apply]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      first | (rw [hc00]; decide) | (rw [hc10]; decide) |
        (rw [hc01]; decide) | (rw [hc11]; decide)
  · refine ⟨h₁ * v₀, Subgroup.mul_mem _ hh1 hv0, hext (h₁ * v₀) fun i j ↦ ?_⟩
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    dsimp only [h₁, v₀]
    rw [horizMovePerm_gridTorusOrigami_inv, vertMovePerm_gridTorusOrigami_inv,
      chromaRowHomeConfig_color, Equiv.symm_apply_apply]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      first | (rw [hc00]; decide) | (rw [hc10]; decide) |
        (rw [hc01]; decide) | (rw [hc11]; decide)
  · refine ⟨v₀ * v₁, Subgroup.mul_mem _ hv0 hv1, hext (v₀ * v₁) fun i j ↦ ?_⟩
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    dsimp only [v₀, v₁]
    rw [vertMovePerm_gridTorusOrigami_inv, vertMovePerm_gridTorusOrigami_inv,
      chromaRowHomeConfig_color, Equiv.symm_apply_apply]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      first | (rw [hc00]; decide) | (rw [hc10]; decide) |
        (rw [hc01]; decide) | (rw [hc11]; decide)

/-- For every `1 ≤ N`, the `N × N` chroma-squares configuration graph is connected. -/
theorem chromaSquares_configGraph_connected (N : ℕ) (hN : 1 ≤ N) :
    (configGraph (gridTorusOrigami N) (chromaScheme N)).Connected := by
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | h3
  · refine { preconnected := fun f₁ f₂ ↦ ?_, nonempty := ⟨chromaRowHomeConfig 1⟩ }
    have hsub : f₁ = f₂ := Config.ext (funext fun s ↦ Subsingleton.elim _ _)
    subst hsub
    exact SimpleGraph.Reachable.refl _
  · refine { preconnected := fun f₁ f₂ ↦ ?_, nonempty := ⟨chromaRowHomeConfig 2⟩ }
    exact (two_by_two_config_reachable f₁).symm.trans (two_by_two_config_reachable f₂)
  · exact configGraph_connected_of_alternatingGroup_le (gridTorusOrigami N) (chromaScheme N)
      ⟨chromaRowHomeConfig N⟩ (alternatingGroup_le_moveGroup_gridTorus N h3)
      ⟨⟨0, by omega⟩, by simp [chromaScheme_apply]; omega⟩

end ChromaSquaresConnected

section ThreeByThreeExamples

/-- Color scheme for the `3 × 3` torus puzzle with 3 squares of color `0` and 6 squares of
color `1`. -/
def threeByThree36Scheme : Fin 2 → ℕ
  | 0 => 3
  | 1 => 6

@[simp]
theorem threeByThree36Scheme_zero : threeByThree36Scheme 0 = 3 := by rfl

@[simp]
theorem threeByThree36Scheme_one : threeByThree36Scheme 1 = 6 := by rfl

/-- Home configuration for the `(3, 6)` puzzle on the `3 × 3` torus: the bottom row `(i, 0)` has
color `0`, and the remaining six squares have color `1`. -/
def threeByThree36HomeConfig : Config (gridSquares 3) (Fin 2) threeByThree36Scheme where
  color s := if ((gridEquiv 3).symm s).2 = 0 then 0 else 1
  card_fiber c := by
    have hcard : (Finset.univ.filter fun s : gridSquares 3 ↦
        (if ((gridEquiv 3).symm s).2 = 0 then (0 : Fin 2) else 1) = c).card =
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
          (if p.2 = 0 then (0 : Fin 2) else 1) = c).card := by
      refine Finset.card_bij (fun s _ ↦ (gridEquiv 3).symm s)
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h ↦ (gridEquiv 3).symm.injective h)
        (fun p hp ↦ ⟨gridEquiv 3 p,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩,
          by simp⟩)
    rw [hcard]
    fin_cases c <;> decide

/-- Color assignment formula for `threeByThree36HomeConfig`. -/
@[simp]
theorem threeByThree36HomeConfig_color (s : gridSquares 3) :
    threeByThree36HomeConfig.color s = if ((gridEquiv 3).symm s).2 = 0 then 0 else 1 := by
  rfl

/-- Exact configuration count `9! / (3! 6!) = 84` for the `3 × 3` `(3, 6)` puzzle. -/
theorem card_threeByThree36Config :
    Fintype.card (Config (gridSquares 3) (Fin 2) threeByThree36Scheme) = 84 := by
  have hsum : ∑ c : Fin 2, threeByThree36Scheme c = Fintype.card (gridSquares 3) := by
    rw [Fintype.card_coe, card_gridSquares]
    decide
  have hmul := card_config_mul_prod_factorial (gridSquares 3) (Fin 2) threeByThree36Scheme hsum
  rw [Fintype.card_coe, card_gridSquares] at hmul
  have hprod : ∏ c : Fin 2, (threeByThree36Scheme c)! = 4320 := by decide
  have h9 : 9! = 84 * 4320 := by decide
  rw [hprod, h9] at hmul
  exact Nat.mul_right_cancel (by positivity) hmul

/-- The configuration graph of the `3 × 3` `(3, 6)` puzzle is connected. -/
theorem threeByThree36_configGraph_connected :
    (configGraph (gridTorusOrigami 3) threeByThree36Scheme).Connected :=
  configGraph_connected_of_alternatingGroup_le (gridTorusOrigami 3) threeByThree36Scheme
    ⟨threeByThree36HomeConfig⟩ (alternatingGroup_le_moveGroup_gridTorus 3 (by omega))
    ⟨0, by decide⟩

/-- Distinct-color scheme on the `3 × 3` torus: 9 colors with 1 square each. -/
def threeByThreeDistinctScheme : Fin 9 → ℕ := fun _ ↦ 1

@[simp]
theorem threeByThreeDistinctScheme_apply (c : Fin 9) :
    threeByThreeDistinctScheme c = 1 := by rfl

/-- Home configuration assigning distinct colors to all 9 squares of the `3 × 3` torus. -/
def threeByThreeDistinctHomeConfig :
    Config (gridSquares 3) (Fin 9) threeByThreeDistinctScheme where
  color s :=
    ⟨((gridEquiv 3).symm s).1.1 * 3 + ((gridEquiv 3).symm s).2.1, by omega⟩
  card_fiber c := by
    have hcard : (Finset.univ.filter fun s : gridSquares 3 ↦
        (⟨((gridEquiv 3).symm s).1.1 * 3 + ((gridEquiv 3).symm s).2.1,
          by omega⟩ : Fin 9) = c).card =
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
          (⟨p.1.1 * 3 + p.2.1, by omega⟩ : Fin 9) = c).card := by
      refine Finset.card_bij (fun s _ ↦ (gridEquiv 3).symm s)
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h ↦ (gridEquiv 3).symm.injective h)
        (fun p hp ↦ ⟨gridEquiv 3 p,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩,
          by simp⟩)
    rw [hcard, threeByThreeDistinctScheme_apply]
    fin_cases c <;> decide

/-- Color assignment formula for `threeByThreeDistinctHomeConfig`. -/
@[simp]
theorem threeByThreeDistinctHomeConfig_color (s : gridSquares 3) :
    threeByThreeDistinctHomeConfig.color s =
      ⟨((gridEquiv 3).symm s).1.1 * 3 + ((gridEquiv 3).symm s).2.1, by omega⟩ := by
  rfl

private lemma threeByThreeDistinctHomeConfig_color_injective :
    Function.Injective threeByThreeDistinctHomeConfig.color := by
  intro s₁ s₂ h
  simp only [threeByThreeDistinctHomeConfig_color, Fin.ext_iff] at h
  have h1 : ((gridEquiv 3).symm s₁).1.1 = ((gridEquiv 3).symm s₂).1.1 := by omega
  have h2 : ((gridEquiv 3).symm s₁).2.1 = ((gridEquiv 3).symm s₂).2.1 := by omega
  exact (gridEquiv 3).symm.injective (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Exact configuration count `9! = 362880` for the distinct-color `3 × 3` torus puzzle. -/
theorem card_threeByThreeDistinctConfig :
    Fintype.card (Config (gridSquares 3) (Fin 9) threeByThreeDistinctScheme) = 362880 := by
  have hsum : ∑ c : Fin 9, threeByThreeDistinctScheme c = Fintype.card (gridSquares 3) := by
    rw [Fintype.card_coe, card_gridSquares]
    decide
  have hmul :=
    card_config_mul_prod_factorial (gridSquares 3) (Fin 9) threeByThreeDistinctScheme hsum
  rw [Fintype.card_coe, card_gridSquares] at hmul
  have hprod : ∏ c : Fin 9, (threeByThreeDistinctScheme c)! = 1 := by decide
  have h9 : (9 : ℕ)! = 362880 := by decide
  rw [hprod, mul_one, h9] at hmul
  exact hmul

/-- Every push move on the `3 × 3` torus is a 3-cycle, so the entire move group lies in the
alternating group on `gridSquares 3`. -/
theorem moveGroup_gridTorusThree_le_alternating :
    moveGroup (gridTorusOrigami 3) ≤ alternatingGroup (gridSquares 3) := by
  rw [moveGroup_def, Subgroup.closure_le]
  intro g hg
  rcases hg with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv 3).surjective s
    let a := gridEquiv 3 (0, j)
    let b := gridEquiv 3 (1, j)
    let c := gridEquiv 3 (2, j)
    have hab : a ≠ b := fun h ↦
      absurd (congrArg Prod.fst ((gridEquiv 3).injective h)) (by change (0 : Fin 3) ≠ 1; decide)
    have hac : a ≠ c := fun h ↦
      absurd (congrArg Prod.fst ((gridEquiv 3).injective h)) (by change (0 : Fin 3) ≠ 2; decide)
    have heq : horizMovePerm (gridTorusOrigami 3) (gridEquiv 3 (i, j)) =
        Equiv.swap a c * Equiv.swap a b := by
      apply Equiv.ext
      intro x
      obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 3).surjective x
      rw [horizMovePerm_gridTorusOrigami]
      by_cases hj : j = j'
      · subst hj
        fin_cases i' <;> simp [a, b, c, Equiv.swap_apply_def]
      · have hxa : gridEquiv 3 (i', j') ≠ a := fun h ↦
          hj (congrArg Prod.snd ((gridEquiv 3).injective h)).symm
        have hxb : gridEquiv 3 (i', j') ≠ b := fun h ↦
          hj (congrArg Prod.snd ((gridEquiv 3).injective h)).symm
        have hxc : gridEquiv 3 (i', j') ≠ c := fun h ↦
          hj (congrArg Prod.snd ((gridEquiv 3).injective h)).symm
        simp [hj, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]
    refine Equiv.Perm.mem_alternatingGroup.mpr ?_
    rw [heq, map_mul, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hab]
    decide
  · obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv 3).surjective s
    let a := gridEquiv 3 (i, 0)
    let b := gridEquiv 3 (i, 1)
    let c := gridEquiv 3 (i, 2)
    have hab : a ≠ b := fun h ↦
      absurd (congrArg Prod.snd ((gridEquiv 3).injective h)) (by change (0 : Fin 3) ≠ 1; decide)
    have hac : a ≠ c := fun h ↦
      absurd (congrArg Prod.snd ((gridEquiv 3).injective h)) (by change (0 : Fin 3) ≠ 2; decide)
    have heq : vertMovePerm (gridTorusOrigami 3) (gridEquiv 3 (i, j)) =
        Equiv.swap a c * Equiv.swap a b := by
      apply Equiv.ext
      intro x
      obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 3).surjective x
      rw [vertMovePerm_gridTorusOrigami]
      by_cases hi : i = i'
      · subst hi
        fin_cases j' <;> simp [a, b, c, Equiv.swap_apply_def]
      · have hxa : gridEquiv 3 (i', j') ≠ a := fun h ↦
          hi (congrArg Prod.fst ((gridEquiv 3).injective h)).symm
        have hxb : gridEquiv 3 (i', j') ≠ b := fun h ↦
          hi (congrArg Prod.fst ((gridEquiv 3).injective h)).symm
        have hxc : gridEquiv 3 (i', j') ≠ c := fun h ↦
          hi (congrArg Prod.fst ((gridEquiv 3).injective h)).symm
        simp [hi, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]
    refine Equiv.Perm.mem_alternatingGroup.mpr ?_
    rw [heq, map_mul, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hab]
    decide

/-- The configuration graph of the `3 × 3` torus with 9 distinct colors is disconnected: swapping
two squares produces a configuration unreachable from `threeByThreeDistinctHomeConfig`. -/
theorem threeByThreeDistinct_not_connected :
    ¬ (configGraph (gridTorusOrigami 3) threeByThreeDistinctScheme).Connected := by
  intro hconn
  let τ : Equiv.Perm (gridSquares 3) :=
    Equiv.swap (gridEquiv 3 (0, 0)) (gridEquiv 3 (1, 0))
  have hne : gridEquiv 3 (0, 0) ≠ gridEquiv 3 (1, 0) := fun h ↦
    absurd (congrArg Prod.fst ((gridEquiv 3).injective h)) (by decide)
  have hreach : (configGraph (gridTorusOrigami 3) threeByThreeDistinctScheme).Reachable
      threeByThreeDistinctHomeConfig (applyMove τ threeByThreeDistinctHomeConfig) :=
    hconn.preconnected _ _
  rw [configGraph_reachable_iff_mem_moveGroup] at hreach
  obtain ⟨g, hg, hcfg⟩ := hreach
  have hginv : g⁻¹ = τ⁻¹ := by
    apply Equiv.ext
    intro s
    have hs := congrArg (fun c ↦ c.color s) hcfg
    simp only [applyMove_color] at hs
    exact threeByThreeDistinctHomeConfig_color_injective hs.symm
  have hgeq : g = τ := inv_injective hginv
  have halt : τ ∈ alternatingGroup (gridSquares 3) :=
    moveGroup_gridTorusThree_le_alternating (hgeq ▸ hg)
  have hsign : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp halt
  rw [Equiv.Perm.sign_swap hne] at hsign
  exact absurd hsign (by decide)

end ThreeByThreeExamples

end Papers.arxiv_2208_01367
