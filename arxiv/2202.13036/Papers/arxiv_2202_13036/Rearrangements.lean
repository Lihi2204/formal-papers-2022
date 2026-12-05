module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Hehui Wang, "New error bounds
   for the extended vertical LCP", arXiv:2202.13036, https://arxiv.org/abs/2202.13036. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_13036.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Row Rearrangements and Combinatorial Complexity of the Classical Error Bound

Formalization of Section 2 ("Old error bound") of Wu and Wang (`arXiv:2202.13036`), analyzing the
row rearrangement set $\mathcal{R}(\mathbf{A})$ and the classical error-bound constant
$\alpha_\infty(\mathbf{A})$ from Eq. (1.6) / Eq. (2.1):

1. **Cardinality of $\mathcal{R}(\mathbf{A})$ (Proposition 2.1)**: sharp upper bound
   $|\mathcal{R}(\mathbf{A})| \le ((k+1)!)^n$ (`card_rowRearrangementSet_le`), exact equality
   $|\mathcal{R}(\mathbf{A})| = ((k+1)!)^n$ whenever the rows $(A_j)_{i\cdot}$ across blocks $j$
   are pairwise distinct for each row index $i$ (`card_rowRearrangementSet_eq`), and an explicit
   repeated-row counterexample (`prop_2_1_counterexample`) showing equality can fail otherwise.
2. **Two-block collapse (Proposition 2.2)**: for $\mathbf{A} = (A_0, A_1)$, the row rearrangement
   supremum $\alpha_\infty(\mathbf{A})$ collapses to the single-pair supremum
   $\max_{d \in [0, 1]^n} \|((I - D) A_0 + D A_1)^{-1}\|_\infty$
   (`rearrangementErrorConst_finTwo_eq`).
3. **Unordered row-pair reduction (Proposition 2.3)**: for general
   $\mathbf{A} = (A_0, \dots, A_k)$, $\alpha_\infty(\mathbf{A})$ reduces to the supremum over the
   $\binom{k+1}{2}^n$ row-wise ordered-pair selections $(B_1, B_2)$ (`rowOrderedPairSet`,
   `card_rowOrderedPairSet_le`, `rearrangementErrorConst_eq_orderedPairs`).

## Main declarations

- `Papers.arxiv_2202_13036.card_rowRearrangementSet_le`,
  `Papers.arxiv_2202_13036.applyRowRearrangement_injective`,
  `Papers.arxiv_2202_13036.card_rowRearrangementSet_eq`,
  `Papers.arxiv_2202_13036.prop_2_1_counterexample`: Proposition 2.1 and its sharp
  row-distinctness condition.
- `Papers.arxiv_2202_13036.rearrangement_pair_inv_image_eq_finTwo`,
  `Papers.arxiv_2202_13036.rearrangementErrorConst_finTwo_eq`: Proposition 2.2.
- `Papers.arxiv_2202_13036.RowOrderedPairIndex`,
  `Papers.arxiv_2202_13036.applyRowOrderedPair`, `Papers.arxiv_2202_13036.rowOrderedPairSet`,
  `Papers.arxiv_2202_13036.card_rowOrderedPairSet_le`,
  `Papers.arxiv_2202_13036.rearrangement_pair_inv_image_eq_orderedPairs`,
  `Papers.arxiv_2202_13036.rearrangementErrorConst_eq_orderedPairs`: Proposition 2.3.

## Source correspondence

- `main.tex`, Section 2: Proposition 2.1 (lines 235–247),
  Proposition 2.2 (lines 264–299), and Proposition 2.3 (lines 315–326).
-/

public section

open Matrix

namespace Papers.arxiv_2202_13036

/-! ### 1. Cardinality of the row rearrangement set (Proposition 2.1) -/

section CardRearrangements

/-- For any finite block matrix family `A : κ → Matrix ι ι ℝ`, the row rearrangement set
`rowRearrangementSet A` has cardinality at most `(|κ|!) ^ |ι|`. -/
theorem card_rowRearrangementSet_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : κ → Matrix ι ι ℝ) :
    Nat.card (rowRearrangementSet A) ≤ (Nat.factorial (Fintype.card κ)) ^ Fintype.card ι := by
  classical
  have hset : rowRearrangementSet A = Set.range (applyRowRearrangement A) := by
    ext B
    exact mem_rowRearrangementSet_iff
  have hcard : Nat.card (rowRearrangementSet A) =
      (Finset.univ.image (applyRowRearrangement A)).card := by
    rw [hset, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [hcard]
  calc
    (Finset.univ.image (applyRowRearrangement A)).card
        ≤ (Finset.univ : Finset (RowRearrangementPerm κ ι)).card := Finset.card_image_le
    _ = (Nat.factorial (Fintype.card κ)) ^ Fintype.card ι := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_perm]

/-- If for every row index `i : ι` the rows `j ↦ A j i` are pairwise distinct across `j : κ`,
then `applyRowRearrangement A` is injective on `RowRearrangementPerm κ ι`. -/
theorem applyRowRearrangement_injective {κ ι : Type*} (A : κ → Matrix ι ι ℝ)
    (hinj : ∀ i : ι, Function.Injective fun j : κ ↦ A j i) :
    Function.Injective (applyRowRearrangement A) := by
  intro σ₁ σ₂ h
  ext i j
  have hrow : A (σ₁ i j) i = A (σ₂ i j) i := by
    ext l
    exact congrFun (congrFun (congrFun h j) i) l
  exact hinj i hrow

/-- **Proposition 2.1** (sharp form): when the `i`-th rows `(A_j)_{i·}` across blocks `j : κ` are
pairwise distinct for every `i : ι`, the cardinality of `rowRearrangementSet A` equals
`(|κ|!) ^ |ι|`. -/
theorem card_rowRearrangementSet_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : κ → Matrix ι ι ℝ) (hinj : ∀ i : ι, Function.Injective fun j : κ ↦ A j i) :
    Nat.card (rowRearrangementSet A) = (Nat.factorial (Fintype.card κ)) ^ Fintype.card ι := by
  have hset : rowRearrangementSet A = Set.range (applyRowRearrangement A) := by
    ext B
    exact mem_rowRearrangementSet_iff
  rw [hset, Nat.card_range_of_injective (applyRowRearrangement_injective A hinj),
    Nat.card_fun, Nat.card_perm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Counterexample to the unguarded statement of Proposition 2.1 when rows coincide across blocks:
for `A = (1, 1)` on `Fin 1`, `rowRearrangementSet A` is a singleton of cardinality `1 ≠ (2!)^1`. -/
theorem prop_2_1_counterexample :
    ∃ A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ,
      Nat.card (rowRearrangementSet A) ≠
        (Nat.factorial (Fintype.card (Fin 2))) ^ Fintype.card (Fin 1) := by
  refine ⟨fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ), ?_⟩
  have hrange : rowRearrangementSet (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      {fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)} := by
    ext B
    simp only [mem_rowRearrangementSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      ext j i l
      simp
    · rintro rfl
      exact ⟨fun _ ↦ 1, rfl⟩
  rw [hrange, Nat.card_unique]
  norm_num

end CardRearrangements

/-! ### 2. Two-block collapse of `rearrangementErrorConst` (Proposition 2.2) -/

section TwoBlockCollapse

private lemma finTwo_row_comb_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Matrix ι ι ℝ) (σ : RowRearrangementPerm (Fin 2) ι) (d : ι → ℝ) :
    let dHat : ι → ℝ := fun i ↦ if σ i 0 = 0 then d i else 1 - d i
    (1 - diagonal d) * applyRowRearrangement A σ 0 + diagonal d * applyRowRearrangement A σ 1 =
      (1 - diagonal dHat) * A 0 + diagonal dHat * A 1 := by
  intro dHat
  ext i l
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, applyRowRearrangement_apply]
  have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
      (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
    intro c f
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [Ne.symm hmi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
      (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
        (1 - c) * f i := by
    intro c f
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [Ne.symm hmi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsub_i, hsum_i, hsub_i, hsum_i]
  have hne : σ i 0 ≠ σ i 1 := (σ i).injective.ne (by decide)
  match h0 : σ i 0, h1 : σ i 1 with
  | 0, 0 => exact absurd (h0.trans h1.symm) hne
  | 0, 1 => simp [dHat, h0]
  | 1, 0 =>
    simp [dHat, h0]
    ring
  | 1, 1 => exact absurd (h0.trans h1.symm) hne

/-- Equality of inverse-matrix image sets underlying Proposition 2.2: every row-rearranged
convex combination of `(A 0, A 1)` coincides with a non-rearranged convex combination for a
flipped row-weight vector `dHat ∈ [0, 1]^ι`. -/
theorem rearrangement_pair_inv_image_eq_finTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Matrix ι ι ℝ) :
    {M : Matrix ι ι ℝ | ∃ (A' : Fin 2 → Matrix ι ι ℝ) (_ : A' ∈ rowRearrangementSet A)
      (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
      M = ((1 - diagonal d) * A' 0 + diagonal d * A' 1)⁻¹} =
    {M : Matrix ι ι ℝ | ∃ (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
      M = ((1 - diagonal d) * A 0 + diagonal d * A 1)⁻¹} := by
  ext M
  simp only [Set.mem_ofPred_eq, mem_rowRearrangementSet_iff]
  constructor
  · rintro ⟨A', ⟨σ, rfl⟩, d, hd, rfl⟩
    let dHat : ι → ℝ := fun i ↦ if σ i 0 = 0 then d i else 1 - d i
    have hdHat : dHat ∈ Set.Icc (0 : ι → ℝ) 1 := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h0i : 0 ≤ d i := hd.1 i
        have h1i : d i ≤ 1 := hd.2 i
        simp only [Pi.zero_apply]
        dsimp only [dHat]
        split_ifs <;> linarith
      · have h0i : 0 ≤ d i := hd.1 i
        have h1i : d i ≤ 1 := hd.2 i
        simp only [Pi.one_apply]
        dsimp only [dHat]
        split_ifs <;> linarith
    exact ⟨dHat, hdHat, congrArg Inv.inv (finTwo_row_comb_eq A σ d)⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨A, ⟨fun _ ↦ 1, rfl⟩, d, hd, rfl⟩

/-- **Proposition 2.2**: for a two-block family `A : Fin 2 → Matrix ι ι ℝ`,
`rearrangementErrorConst A` simplifies to `sSup` over `d ∈ [0, 1]^ι` of
`‖((1 - diag(d)) A_0 + diag(d) A_1)⁻¹‖_∞`. -/
theorem rearrangementErrorConst_finTwo_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Matrix ι ι ℝ) :
    rearrangementErrorConst A =
      sSup ((fun d : ι → ℝ ↦ (((1 - diagonal d) * A 0 + diagonal d * A 1)⁻¹).linftyOpNorm) ''
        Set.Icc (0 : ι → ℝ) 1) := by
  rw [rearrangementErrorConst_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨A', hA', j, l, hjl, d, hd, rfl⟩
    fin_cases j <;> fin_cases l <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, lt_self_iff_false, not_lt_of_gt,
        Fin.zero_lt_one] at hjl
    simp only [Fin.zero_eta, Fin.mk_one]
    have hmem : ((1 - diagonal d) * A' 0 + diagonal d * A' 1)⁻¹ ∈
        {M : Matrix ι ι ℝ | ∃ (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
          M = ((1 - diagonal d) * A 0 + diagonal d * A 1)⁻¹} := by
      rw [← rearrangement_pair_inv_image_eq_finTwo A]
      exact ⟨A', hA', d, hd, rfl⟩
    obtain ⟨dHat, hdHat, hMeq⟩ := hmem
    exact ⟨dHat, hdHat, congrArg Matrix.linftyOpNorm hMeq.symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨A, ⟨fun _ ↦ 1, rfl⟩, 0, 1, zero_lt_one, d, hd, rfl⟩

end TwoBlockCollapse

/-! ### 3. Unordered row-pair reduction (Proposition 2.3) -/

section OrderedPairs

/-- Row-wise selection of ordered pairs `(j_i, l_i)` with `j_i < l_i` in `κ`. -/
abbrev RowOrderedPairIndex (κ ι : Type*) [LinearOrder κ] :=
  ι → {p : κ × κ // p.1 < p.2}

/-- Form the pair of matrices `(B₁, B₂)` whose `i`-th rows are `(A_{j_i})_{i·}` and
`(A_{l_i})_{i·}` for `p i = (j_i, l_i)` with `j_i < l_i`. -/
@[expose] def applyRowOrderedPair {κ ι : Type*} [LinearOrder κ] (A : κ → Matrix ι ι ℝ)
    (p : RowOrderedPairIndex κ ι) : Matrix ι ι ℝ × Matrix ι ι ℝ :=
  (fun i l ↦ A (p i).1.1 i l, fun i l ↦ A (p i).1.2 i l)

theorem applyRowOrderedPair_def {κ ι : Type*} [LinearOrder κ] (A : κ → Matrix ι ι ℝ)
    (p : RowOrderedPairIndex κ ι) :
    applyRowOrderedPair A p = (fun i l ↦ A (p i).1.1 i l, fun i l ↦ A (p i).1.2 i l) :=
  rfl

@[simp, grind =]
theorem applyRowOrderedPair_fst_apply {κ ι : Type*} [LinearOrder κ] (A : κ → Matrix ι ι ℝ)
    (p : RowOrderedPairIndex κ ι) (i l : ι) :
    (applyRowOrderedPair A p).1 i l = A (p i).1.1 i l :=
  rfl

@[simp, grind =]
theorem applyRowOrderedPair_snd_apply {κ ι : Type*} [LinearOrder κ] (A : κ → Matrix ι ι ℝ)
    (p : RowOrderedPairIndex κ ι) (i l : ι) :
    (applyRowOrderedPair A p).2 i l = A (p i).1.2 i l :=
  rfl

/-- The set of all row-wise ordered-pair matrix pairs `(B₁, B₂)` formed from `A`. -/
def rowOrderedPairSet {κ ι : Type*} [LinearOrder κ] (A : κ → Matrix ι ι ℝ) :
    Set (Matrix ι ι ℝ × Matrix ι ι ℝ) :=
  Set.range (applyRowOrderedPair A)

theorem mem_rowOrderedPairSet_iff {κ ι : Type*} [LinearOrder κ] {A : κ → Matrix ι ι ℝ}
    {B : Matrix ι ι ℝ × Matrix ι ι ℝ} :
    B ∈ rowOrderedPairSet A ↔ ∃ p : RowOrderedPairIndex κ ι, applyRowOrderedPair A p = B :=
  Iff.rfl

private theorem card_ordered_pairs_eq_choose {κ : Type*} [Fintype κ] [LinearOrder κ] :
    Fintype.card {p : κ × κ // p.1 < p.2} = Nat.choose (Fintype.card κ) 2 := by
  let iso : κ ≃o Fin (Fintype.card κ) :=
    (Fintype.orderIsoFinOfCardEq κ (rfl : Fintype.card κ = Fintype.card κ)).symm
  let e : κ ≃ Fin (Fintype.card κ) := iso.toEquiv
  have hmono : ∀ a b : κ, a < b ↔ e a < e b := fun a b ↦ iso.lt_iff_lt.symm
  have hcard_eq : Fintype.card {p : κ × κ // p.1 < p.2} =
      Fintype.card {p : Fin (Fintype.card κ) × Fin (Fintype.card κ) // p.1 < p.2} := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨(e a, e b), (hmono a b).mp hab⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨(e.symm a, e.symm b), by
          rw [hmono, e.apply_symm_apply, e.apply_symm_apply]
          exact hab⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by simp
        right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by simp }
  rw [hcard_eq]
  have hfilter : Fintype.card {p : Fin (Fintype.card κ) × Fin (Fintype.card κ) // p.1 < p.2} =
      ((Finset.univ : Finset (Fin (Fintype.card κ))).powersetCard 2).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij
      (fun (p : Fin (Fintype.card κ) × Fin (Fintype.card κ)) _ ↦ ({p.1, p.2} : Finset _))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Finset.mem_powersetCard, Finset.card_pair hp.ne]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) :=
        heq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) hp₁.ne
      · exact Prod.ext h1a h2b
      · exfalso; exact lt_asymm hp₁ (h1b ▸ h2a ▸ hp₂)
      · exact absurd (h1b.trans h2b.symm) hp₁.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        exact Finset.pair_comm b a
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Proposition 2.3** (cardinality bound): the number of row-wise ordered-pair selections
`(B₁, B₂)` is at most `(Nat.choose |κ| 2) ^ |ι|`. -/
theorem card_rowOrderedPairSet_le {κ ι : Type*} [Fintype κ] [LinearOrder κ] [Fintype ι]
    (A : κ → Matrix ι ι ℝ) :
    Nat.card (rowOrderedPairSet A) ≤ (Nat.choose (Fintype.card κ) 2) ^ Fintype.card ι := by
  classical
  have hcard : Nat.card (rowOrderedPairSet A) =
      (Finset.univ.image (applyRowOrderedPair A)).card := by
    rw [rowOrderedPairSet, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [hcard]
  calc
    (Finset.univ.image (applyRowOrderedPair A)).card
        ≤ (Finset.univ : Finset (RowOrderedPairIndex κ ι)).card := Finset.card_image_le
    _ = (Nat.choose (Fintype.card κ) 2) ^ Fintype.card ι := by
          rw [Finset.card_univ, Fintype.card_fun, card_ordered_pairs_eq_choose]

private lemma perm_maps_pair {κ : Type*} {j₀ l₀ u v : κ}
    (hjl : j₀ ≠ l₀) (huv : u ≠ v) :
    ∃ τ : Equiv.Perm κ, τ j₀ = u ∧ τ l₀ = v := by
  classical
  let τ₁ : Equiv.Perm κ := Equiv.swap j₀ u
  let τ₂ : Equiv.Perm κ := Equiv.swap (τ₁ l₀) v
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, τ₁, Equiv.swap_apply_left, τ₂]
    have hne : u ≠ Equiv.swap j₀ u l₀ := by
      intro heq
      have h1 : Equiv.swap j₀ u u = Equiv.swap j₀ u (Equiv.swap j₀ u l₀) :=
        congrArg (Equiv.swap j₀ u) heq
      rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h1
      exact hjl h1
    exact Equiv.swap_apply_of_ne_of_ne hne huv
  · simp [τ₂]

private lemma row_comb_diag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ N₁ N₂ : Matrix ι ι ℝ) (d dHat : ι → ℝ)
    (hrow : ∀ i l : ι, (1 - d i) * M₁ i l + d i * M₂ i l =
      (1 - dHat i) * N₁ i l + dHat i * N₂ i l) :
    (1 - diagonal d) * M₁ + diagonal d * M₂ =
      (1 - diagonal dHat) * N₁ + diagonal dHat * N₂ := by
  ext i l
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
      (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
    intro c f
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [Ne.symm hmi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
      (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
        (1 - c) * f i := by
    intro c f
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [Ne.symm hmi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsub_i, hsum_i, hsub_i, hsum_i]
  exact hrow i l

/-- Equality of inverse-matrix image sets underlying Proposition 2.3 (when `∃ j l : κ, j < l`,
i.e., `2 ≤ |κ|`): row rearrangements with arbitrary `j < l` produce the exact same set of
convex-combination inverses as row-wise ordered pairs `(B₁, B₂) ∈ rowOrderedPairSet A`. -/
theorem rearrangement_pair_inv_image_eq_orderedPairs {κ ι : Type*} [LinearOrder κ]
    (hκ : ∃ j l : κ, j < l) [Fintype ι] [DecidableEq ι] (A : κ → Matrix ι ι ℝ) :
    {M : Matrix ι ι ℝ | ∃ (A' : κ → Matrix ι ι ℝ) (_ : A' ∈ rowRearrangementSet A)
      (j l : κ) (_ : j < l) (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
      M = ((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹} =
    {M : Matrix ι ι ℝ | ∃ (B : Matrix ι ι ℝ × Matrix ι ι ℝ) (_ : B ∈ rowOrderedPairSet A)
      (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
      M = ((1 - diagonal d) * B.1 + diagonal d * B.2)⁻¹} := by
  classical
  ext M
  simp only [Set.mem_ofPred_eq, mem_rowRearrangementSet_iff, mem_rowOrderedPairSet_iff]
  constructor
  · rintro ⟨A', ⟨σ, rfl⟩, j, l, hjl, d, hd, rfl⟩
    have hne : ∀ i : ι, σ i j ≠ σ i l := fun i ↦ (σ i).injective.ne hjl.ne
    let p : RowOrderedPairIndex κ ι := fun i ↦
      if hlt : σ i j < σ i l then ⟨(σ i j, σ i l), hlt⟩
      else ⟨(σ i l, σ i j), lt_of_le_of_ne (not_lt.mp hlt) (hne i).symm⟩
    let dHat : ι → ℝ := fun i ↦ if σ i j < σ i l then d i else 1 - d i
    have hdHat : dHat ∈ Set.Icc (0 : ι → ℝ) 1 := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h0i : 0 ≤ d i := hd.1 i
        have h1i : d i ≤ 1 := hd.2 i
        simp only [Pi.zero_apply]
        dsimp only [dHat]
        split_ifs <;> linarith
      · have h0i : 0 ≤ d i := hd.1 i
        have h1i : d i ≤ 1 := hd.2 i
        simp only [Pi.one_apply]
        dsimp only [dHat]
        split_ifs <;> linarith
    refine ⟨applyRowOrderedPair A p, ⟨p, rfl⟩, dHat, hdHat, congrArg Inv.inv ?_⟩
    refine row_comb_diag_eq _ _ _ _ d dHat fun i m ↦ ?_
    simp only [applyRowRearrangement_apply, applyRowOrderedPair_fst_apply,
      applyRowOrderedPair_snd_apply, p, dHat]
    split_ifs with hlt
    · rfl
    · ring
  · rintro ⟨B, ⟨p, rfl⟩, d, hd, rfl⟩
    cases isEmpty_or_nonempty ι with
    | inl hEmpty =>
      obtain ⟨j₀, l₀, hjl⟩ := hκ
      refine ⟨A, ⟨fun _ ↦ 1, rfl⟩, j₀, l₀, hjl, d, hd, congrArg Inv.inv ?_⟩
      ext i
      exact hEmpty.elim i
    | inr hNonempty =>
      obtain ⟨i₀⟩ := hNonempty
      let j₀ : κ := (p i₀).1.1
      let l₀ : κ := (p i₀).1.2
      have hjl : j₀ < l₀ := (p i₀).2
      have hperm : ∀ i : ι, ∃ τ : Equiv.Perm κ, τ j₀ = (p i).1.1 ∧ τ l₀ = (p i).1.2 :=
        fun i ↦ perm_maps_pair hjl.ne (p i).2.ne
      let σ : RowRearrangementPerm κ ι := fun i ↦ Classical.choose (hperm i)
      have hσ_spec : ∀ i : ι, σ i j₀ = (p i).1.1 ∧ σ i l₀ = (p i).1.2 :=
        fun i ↦ Classical.choose_spec (hperm i)
      refine ⟨applyRowRearrangement A σ, ⟨σ, rfl⟩, j₀, l₀, hjl, d, hd, congrArg Inv.inv ?_⟩
      refine row_comb_diag_eq _ _ _ _ d d fun i m ↦ ?_
      simp only [applyRowRearrangement_apply, applyRowOrderedPair_fst_apply,
        applyRowOrderedPair_snd_apply, (hσ_spec i).1, (hσ_spec i).2]

/-- **Proposition 2.3**: `rearrangementErrorConst A` equals the `sSup` over all row-wise
ordered-pair matrix selections `(B₁, B₂) ∈ rowOrderedPairSet A` and `d ∈ [0, 1]^ι` of
`‖((1 - diag(d)) B₁ + diag(d) B₂)⁻¹‖_∞` (when `∃ j l : κ, j < l`). -/
theorem rearrangementErrorConst_eq_orderedPairs {κ ι : Type*} [LinearOrder κ]
    (hκ : ∃ j l : κ, j < l) [Fintype ι] [DecidableEq ι] (A : κ → Matrix ι ι ℝ) :
    rearrangementErrorConst A =
      sSup {r : ℝ | ∃ (B : Matrix ι ι ℝ × Matrix ι ι ℝ) (_ : B ∈ rowOrderedPairSet A)
        (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
        r = (((1 - diagonal d) * B.1 + diagonal d * B.2)⁻¹).linftyOpNorm} := by
  rw [rearrangementErrorConst_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A', hA', j, l, hjl, d, hd, rfl⟩
    have hmem : ((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹ ∈
        {M : Matrix ι ι ℝ | ∃ (B : Matrix ι ι ℝ × Matrix ι ι ℝ) (_ : B ∈ rowOrderedPairSet A)
          (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
          M = ((1 - diagonal d) * B.1 + diagonal d * B.2)⁻¹} := by
      rw [← rearrangement_pair_inv_image_eq_orderedPairs hκ A]
      exact ⟨A', hA', j, l, hjl, d, hd, rfl⟩
    obtain ⟨B, hB, dHat, hdHat, hMeq⟩ := hmem
    exact ⟨B, hB, dHat, hdHat, congrArg Matrix.linftyOpNorm hMeq⟩
  · rintro ⟨B, hB, d, hd, rfl⟩
    have hmem : ((1 - diagonal d) * B.1 + diagonal d * B.2)⁻¹ ∈
        {M : Matrix ι ι ℝ | ∃ (A' : κ → Matrix ι ι ℝ) (_ : A' ∈ rowRearrangementSet A)
          (j l : κ) (_ : j < l) (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
          M = ((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹} := by
      rw [rearrangement_pair_inv_image_eq_orderedPairs hκ A]
      exact ⟨B, hB, d, hd, rfl⟩
    obtain ⟨A', hA', j, l, hjl, dHat, hdHat, hMeq⟩ := hmem
    exact ⟨A', hA', j, l, hjl, dHat, hdHat, congrArg Matrix.linftyOpNorm hMeq⟩

end OrderedPairs

end Papers.arxiv_2202_13036
