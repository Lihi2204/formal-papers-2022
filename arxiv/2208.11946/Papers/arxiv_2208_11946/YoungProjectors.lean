module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Price, Kasper Peeters, Marija
   Zamaklar, "Hiding canonicalisation in tensor computer algebra", arXiv:2208.11946,
   https://arxiv.org/abs/2208.11946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Papers.arxiv_2208_11946.Defs
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Dimension

/-!
# Young Projection Operators, Hermitian Projectors, and Symmetrization Complexity

This module formalizes the Young-diagram and Young-projector theory from Sections 2.3, 2.7.2, and
2.8 of Dominic Price, Kasper Peeters, and Marija Zamaklar, *"Hiding canonicalisation in tensor
computer algebra"* (`arXiv:2208.11946`):

* **Idempotence & antipode duality** (Section 2.3, Eq. (9)): `isIdempotentElem_youngProjectorPos`
  (`P⁺(Λ)² = P⁺(Λ)`), `antipode_youngProjectorPos` (`S(P⁺(Λ)) = P⁻(Λ)`), and
  `isIdempotentElem_youngProjectorNeg` (`P⁻(Λ)² = P⁻(Λ)`).
* **General orthogonality criteria** (Section 2.3): column-meets-row orthogonality
  (`youngProjectorOfCard_mul_eq_zero_of_col_meets_row`) and universal distinct-shape
  orthogonality (`youngProjectorOfCard_mul_eq_zero_of_ne_shape`).
* **Exact symmetrization term counts & worst-case complexity** (Section 2.8, Eqs. (31)–(32),
  `main.tex:1166-1259`): `colLen_eq_sum_heaviside_rowLen` (with counterexample
  `paper_theta_typo_ne_colLen` to the printed `Θ ≡ 1` typo at `main.tex:1173`),
  `card_support_youngSymmetrizer_eq_youngTermCount`, worst-case optimality
  `youngTermCount_le_factorial` and `youngTermCount_eq_factorial_iff`, and square box-tableau
  complexity `youngTermCount_squareDiagram`.
* **Computable tableau coefficients & Section 2.3 concrete examples**: `tableauCoeff`
  with correctness `youngSymmetrizer_coeff_eq_tableauCoeff`, `mkSYT` and
  `mem_ofPartition_iff_of_sort_eq`, matrix decomposition (`matrix_sym_antisym_decomp`), hook
  product of `(5, 4, 1)` (`hookLength_prod_5_4_1`), and cycle-multiplication note
  (`cycle_mul_123_24_eq_and_ne`).

Explicit `S₃` projections, Littlewood–Richardson failure, Keppeler–Sjödahl Hermitian projectors,
completeness/orthogonality for `n = 2, 3, 4`, and the `n = 5` counterexamples live in
`Papers.arxiv_2208_11946.YoungCompleteness`.
-/

public section

namespace Papers.arxiv_2208_11946

open scoped BigOperators Pointwise
open TauCeti

/-! ### General Young Projector Properties (Section 2.3, Eq. (9)) -/

/-- **Idempotence of `P⁺(Λ)`** (Section 2.3, Eq. (9) of `arXiv:2208.11946`): every hook-length
normalised Young projection operator `P⁺(Λ) = (1 / N) S(r) A(c)` is idempotent in `ℚ[Sₙ]`. -/
theorem isIdempotentElem_youngProjectorPos {μ : YoungDiagram} (t : YoungTableau μ) :
    IsIdempotentElem (youngProjectorPos t) := by
  rw [youngProjectorPos_eq]
  exact YoungTableau.isIdempotentElem_prod_hookLength_inv_smul_youngSymmetrizer t

/-- Applying the group-algebra antipode `σ ↦ σ⁻¹` reverses `P⁺(Λ)` to `P⁻(Λ)`. -/
theorem antipode_youngProjectorPos {μ : YoungDiagram} (t : YoungTableau μ) :
    HopfAlgebra.antipode ℚ (youngProjectorPos t) = youngProjectorNeg t := by
  rw [youngProjectorPos_eq, youngProjectorNeg_eq, map_smul, YoungTableau.antipode_youngSymmetrizer]

/-- **Idempotence of `P⁻(Λ)`** (Section 2.3, `main.tex:405-409` of `arXiv:2208.11946`): the
reversed Young projection operator `P⁻(Λ) = (1 / N) A(c) S(r)` is also idempotent in `ℚ[Sₙ]`. -/
theorem isIdempotentElem_youngProjectorNeg {μ : YoungDiagram} (t : YoungTableau μ) :
    IsIdempotentElem (youngProjectorNeg t) := by
  rw [IsIdempotentElem, ← antipode_youngProjectorPos, ← HopfAlgebra.antipode_mul_antidistrib,
    isIdempotentElem_youngProjectorPos t]

/-- Transports `youngProjectorPos t` from `ℚ[Perm (Fin μ.card)]` to `ℚ[Perm (Fin n)]` along an
equality `hcard : μ.card = n`. -/
noncomputable def youngProjectorOfCard {μ : YoungDiagram} {n : ℕ} (hcard : μ.card = n)
    (t : YoungTableau μ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.domCongr ℚ ℚ (finCongr hcard).permCongrHom (youngProjectorPos t)

/-- Transported Young projectors `youngProjectorOfCard hcard t` are idempotent in `ℚ[Sₙ]`. -/
theorem isIdempotentElem_youngProjectorOfCard {μ : YoungDiagram} {n : ℕ} (hcard : μ.card = n)
    (t : YoungTableau μ) : IsIdempotentElem (youngProjectorOfCard hcard t) := by
  rw [IsIdempotentElem, youngProjectorOfCard, ← map_mul]
  exact congrArg _ (isIdempotentElem_youngProjectorPos t)

/-- The sum of all normalised Young projectors `∑_{Λ ∈ SYT(n)} P⁺(Λ)` over all standard Young
tableaux of all partitions of `n` (Section 2.3, Eq. (12), `main.tex:431`). -/
noncomputable def sumAllSYTProjectors (n : ℕ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ p : Nat.Partition n,
    ∑ T : StandardYoungTableau (YoungDiagram.ofPartition p),
      youngProjectorOfCard (YoungDiagram.card_ofPartition p) T.toTableau

/-- Defining expansion of `sumAllSYTProjectors`. -/
theorem sumAllSYTProjectors_eq (n : ℕ) :
    sumAllSYTProjectors n =
      ∑ p : Nat.Partition n,
        ∑ T : StandardYoungTableau (YoungDiagram.ofPartition p),
          youngProjectorOfCard (YoungDiagram.card_ofPartition p) T.toTableau := by
  rfl

/-! ### Row–Column Injectivity, Coefficient Formulas & Complexity (Section 2.8) -/

/-- **Injectivity of the row–column product map**: `(p, q) ↦ p * q` is injective on
`rowSubgroup t × colSubgroup t` because `rowSubgroup t ⊓ colSubgroup t = ⊥`. -/
theorem mul_rowSubgroup_colSubgroup_injective {μ : YoungDiagram} (t : YoungTableau μ) :
    Function.Injective fun pq : YoungTableau.rowSubgroup t × YoungTableau.colSubgroup t ↦
      (pq.1 : Equiv.Perm (Fin μ.card)) * (pq.2 : Equiv.Perm (Fin μ.card)) := by
  rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ h
  dsimp only at h
  have heq : p₂⁻¹ * p₁ = q₂ * q₁⁻¹ := by
    calc p₂⁻¹ * p₁ = p₂⁻¹ * (p₁ * q₁) * q₁⁻¹ := by group
      _ = p₂⁻¹ * (p₂ * q₂) * q₁⁻¹ := by rw [h]
      _ = q₂ * q₁⁻¹ := by group
  have hmem : p₂⁻¹ * p₁ ∈ YoungTableau.rowSubgroup t ⊓ YoungTableau.colSubgroup t := by
    refine ⟨(YoungTableau.rowSubgroup t).mul_mem ((YoungTableau.rowSubgroup t).inv_mem hp₂) hp₁, ?_⟩
    rw [heq]
    exact (YoungTableau.colSubgroup t).mul_mem hq₂ ((YoungTableau.colSubgroup t).inv_mem hq₁)
  rw [YoungTableau.rowSubgroup_inf_colSubgroup_eq_bot, Subgroup.mem_bot] at hmem
  have hp : p₁ = p₂ := by
    calc p₁ = p₂ * (p₂⁻¹ * p₁) := by group
      _ = p₂ * 1 := by rw [hmem]
      _ = p₂ := mul_one p₂
  have hq : q₁ = q₂ := by
    rw [hmem] at heq
    calc q₁ = (q₂ * q₁⁻¹)⁻¹ * q₂ := by group
      _ = 1⁻¹ * q₂ := by rw [← heq]
      _ = q₂ := by group
  ext <;> simp [hp, hq]

/-- Coefficient formula for `youngSymmetrizer` as a double sum over `rowSubgroup t` and
`colSubgroup t`. -/
private theorem youngSymmetrizer_coeff_eq_double_sum {R : Type*} [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) [Fintype (YoungTableau.rowSubgroup t)]
    [Fintype (YoungTableau.colSubgroup t)] (σ : Equiv.Perm (Fin μ.card)) :
    (YoungTableau.youngSymmetrizer (R := R) t).coeff σ =
      ∑ p : YoungTableau.rowSubgroup t, ∑ q : YoungTableau.colSubgroup t,
        if (p : Equiv.Perm (Fin μ.card)) * (q : Equiv.Perm (Fin μ.card)) = σ then
          ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R)
        else 0 := by
  classical
  rw [YoungTableau.youngSymmetrizer_def, YoungTableau.rowSymmetrizer_def,
    YoungTableau.columnAntisymmetrizer_def, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_smul_comm, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_univ]) fun p _ ↦
    Finset.sum_congr (by ext x; simp only [Finset.mem_univ]) fun q _ ↦ rfl

/-- **Coefficient formula on `rowSubgroup * colSubgroup`**: for `p ∈ rowSubgroup t` and
`q ∈ colSubgroup t`, the coefficient of `p * q` in `youngSymmetrizer t` equals `sgn(q)`. -/
theorem youngSymmetrizer_coeff_mul {R : Type*} [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (p : YoungTableau.rowSubgroup t) (q : YoungTableau.colSubgroup t) :
    (YoungTableau.youngSymmetrizer (R := R) t).coeff
      ((p : Equiv.Perm (Fin μ.card)) * (q : Equiv.Perm (Fin μ.card))) =
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) := by
  classical
  rw [youngSymmetrizer_coeff_eq_double_sum, ← Finset.sum_product']
  rw [Finset.sum_eq_single (p, q)]
  · simp
  · rintro ⟨p', q'⟩ _ hne
    have hneq : (p' : Equiv.Perm (Fin μ.card)) * (q' : Equiv.Perm (Fin μ.card)) ≠
        (p : Equiv.Perm (Fin μ.card)) * (q : Equiv.Perm (Fin μ.card)) := fun heq ↦
      hne (mul_rowSubgroup_colSubgroup_injective t heq)
    simp only [hneq, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ (p, q)) h

/-- Any permutation outside `(rowSubgroup t) * (colSubgroup t)` has coefficient `0` in
`youngSymmetrizer t`. -/
theorem youngSymmetrizer_coeff_eq_zero_of_notMem {R : Type*} [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) {σ : Equiv.Perm (Fin μ.card)}
    (hσ : σ ∉ (YoungTableau.rowSubgroup t : Set (Equiv.Perm (Fin μ.card))) *
      (YoungTableau.colSubgroup t : Set (Equiv.Perm (Fin μ.card)))) :
    (YoungTableau.youngSymmetrizer (R := R) t).coeff σ = 0 := by
  classical
  rw [youngSymmetrizer_coeff_eq_double_sum]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hneq : (p : Equiv.Perm (Fin μ.card)) * (q : Equiv.Perm (Fin μ.card)) ≠ σ := fun heq ↦
    hσ ⟨p.1, p.2, q.1, q.2, heq⟩
  simp only [hneq, ↓reduceIte]

/-- **Repaired column-length formula** (Section 2.8, Eq. (31), `main.tex:1173`): with the true
Heaviside indicator `Θ(x) = 1` if `x ≥ 0` else `0`, the `k`-th column length (`1 ≤ k`, 1-based)
equals `∑ᵢ Θ(rᵢ - k)`. -/
theorem colLen_eq_sum_heaviside_rowLen (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    μ.colLen (k - 1) =
      ∑ i ∈ Finset.range (μ.colLen 0), if (k : ℤ) ≤ (μ.rowLen i : ℤ) then 1 else 0 := by
  have hfilter : ((Finset.range (μ.colLen 0)).filter fun i ↦ (k : ℤ) ≤ (μ.rowLen i : ℤ)) =
      Finset.range (μ.colLen (k - 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Int.ofNat_le]
    constructor
    · rintro ⟨_, hki⟩
      have hlt : k - 1 < μ.rowLen i := by omega
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    · intro hi
      have hmem : (i, k - 1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi
      have hrow : k - 1 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have h0 : i < μ.colLen 0 :=
        YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hmem)
      exact ⟨h0, by omega⟩
  rw [Finset.sum_boole, Nat.cast_id, hfilter, Finset.card_range]

/-- Helper: column length of a Young diagram whose row lengths match `L.getD · 0`. -/
theorem colLen_eq_count_gt_of_rowLen_eq (μ : YoungDiagram) (L : List ℕ)
    (hrow : ∀ i, μ.rowLen i = L.getD i 0) (hcol0 : μ.colLen 0 ≤ L.length) (j : ℕ) :
    μ.colLen j = (L.filter fun x ↦ decide (j < x)).length := by
  have h1 := colLen_eq_sum_heaviside_rowLen μ (k := j + 1) (Nat.succ_pos j)
  simp only [Nat.add_sub_cancel, Int.ofNat_le] at h1
  rw [h1, Finset.sum_boole, Nat.cast_id]
  have hsub : ((Finset.range (μ.colLen 0)).filter fun i ↦ j + 1 ≤ μ.rowLen i) =
      ((Finset.range L.length).filter fun i ↦ j < L.getD i 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hrow]
    constructor
    · rintro ⟨hi, hji⟩
      exact ⟨lt_of_lt_of_le hi hcol0, by omega⟩
    · rintro ⟨_, hji⟩
      have hpos : 0 < μ.rowLen i := by rw [hrow]; omega
      have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mp hmem, by omega⟩
  rw [hsub]
  have hlist : ∀ (xs : List ℕ),
      ((Finset.range xs.length).filter fun i ↦ j < xs.getD i 0).card =
        (xs.filter fun x ↦ decide (j < x)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      rw [List.length_cons, Finset.range_eq_Ico]
      have heq : (Finset.Ico 0 (as.length + 1)).filter (fun i ↦ j < (a :: as).getD i 0) =
          (if j < a then {0} else ∅) ∪
            ((Finset.range as.length).filter (fun i ↦ j < as.getD i 0)).image Nat.succ := by
        ext k
        cases k with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, Nat.succ_pos, true_and,
            List.getD_cons_zero, Finset.mem_union, Finset.mem_image, Finset.mem_range,
            Nat.succ_ne_zero, and_false, exists_false, or_false]
          by_cases hja : j < a
          · simp [hja]
          · simp [hja]
        | succ m =>
          simp only [Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, Nat.succ_lt_succ_iff,
            true_and, List.getD_cons_succ, Finset.mem_union, Finset.mem_image, Finset.mem_range,
            Nat.succ.injEq, exists_eq_right]
          by_cases hja : j < a
          · simp [hja]
          · simp [hja]
      rw [heq, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective,
        ih, List.filter_cons]
      · by_cases hja : j < a <;> simp [hja, Nat.add_comm]
      · rw [Finset.disjoint_left]
        intro x hx
        by_cases hja : j < a
        · simp only [hja, ↓reduceIte, Finset.mem_singleton] at hx
          subst hx
          simp
        · simp [hja] at hx
  exact hlist L

/-- Helper: hook-length product of any Young diagram whose row lengths equal `L.getD · 0`. -/
theorem prod_hookLength_of_rowLen_eq (μ : YoungDiagram) (L : List ℕ)
    (hrow : ∀ i, μ.rowLen i = L.getD i 0) (hcol0 : μ.colLen 0 ≤ L.length) :
    ∏ c ∈ μ.cells, μ.hookLength c =
      ((List.range L.length).map fun i ↦
        ((List.range (L.getD i 0)).map fun j ↦
          (L.getD i 0 - j - 1) +
            ((L.filter fun x ↦ decide (j < x)).length - i - 1) + 1).prod).prod := by
  have hcol := colLen_eq_count_gt_of_rowLen_eq μ L hrow hcol0
  rw [YoungDiagram.prod_cells_eq_prod_range μ hcol0]
  have hprod_list : ∀ (n : ℕ) (f : ℕ → ℕ),
      ∏ i ∈ Finset.range n, f i = ((List.range n).map f).prod := by
    intro n f
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append, ih]
      simp
  rw [hprod_list]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [hrow i, hprod_list]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hrow, hcol]

/-- Helper: `rowLen` of `YoungDiagram.ofRowLens w hw` equals `w.getD i 0`. -/
theorem rowLen_ofRowLens_eq_getD (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    by_contra hne
    have hmem : (i, 0) ∈ YoungDiagram.ofRowLens w hw :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    rw [YoungDiagram.mem_ofRowLens] at hmem
    obtain ⟨hlt, _⟩ := hmem
    exact hi hlt

/-- Helper: `colLen 0` of `YoungDiagram.ofRowLens w hw` is at most `w.length`. -/
theorem colLen_zero_ofRowLens_le (w : List ℕ) (hw : w.SortedGE) :
    (YoungDiagram.ofRowLens w hw).colLen 0 ≤ w.length := by
  by_contra hgt
  push Not at hgt
  have hmem : (w.length, 0) ∈ YoungDiagram.ofRowLens w hw :=
    YoungDiagram.mem_iff_lt_colLen.mpr hgt
  rw [YoungDiagram.mem_ofRowLens] at hmem
  exact lt_irrefl w.length hmem.1

/-- **Formalization note (`main.tex:1173`)**: the literal printed piecewise definition
`Θ(x) = 1` for both `x ≥ 0` and otherwise yields `∑_{i=1}^n Θ(rᵢ - k) = n`, which fails to
equal the column length `c_k` (witnessed on the `(2, 1)` diagram, where `c₁ = 2 ≠ 3 = n`). -/
theorem paper_theta_typo_ne_colLen :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    (∑ _i ∈ Finset.range μ.card, (1 : ℕ)) ≠ μ.colLen 0 := by
  intro μ
  have hcard : μ.card = 3 := by decide
  have hcol : μ.colLen 0 = 2 := by
    rw [colLen_eq_count_gt_of_rowLen_eq μ [2, 1] (rowLen_ofRowLens_eq_getD _ _)
      (colLen_zero_ofRowLens_le _ _)]
    decide
  simp [hcard, hcol]

/-- Cardinality of `rowSubgroup t` equals `∏_{i < μ.colLen 0} (μ.rowLen i)!`. -/
theorem card_rowSubgroup_eq_prod_factorial {μ : YoungDiagram} (t : YoungTableau μ) :
    Nat.card (YoungTableau.rowSubgroup t) =
      ∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i).factorial := by
  classical
  rw [Nat.card_congr (YoungTableau.rowSubgroupMulEquiv t).toEquiv]
  let e : (∀ i : ℕ, Equiv.Perm ↥(μ.row i)) ≃
      (∀ i : Fin (μ.colLen 0), Equiv.Perm ↥(μ.row i.1)) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun g i ↦ if h : i < μ.colLen 0 then g ⟨i, h⟩ else 1
      left_inv := fun f ↦ by
        funext i
        by_cases h : i < μ.colLen 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          refine Equiv.ext fun ⟨c, hc⟩ ↦ ?_
          exfalso
          have hmem : c ∈ μ := (YoungDiagram.mem_row_iff.mp hc).1
          have hrow : c.1 = i := (YoungDiagram.mem_row_iff.mp hc).2
          have hlt : c.1 < μ.colLen 0 :=
            YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le c.2) hmem)
          omega
      right_inv := fun g ↦ by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hrowcard : ∀ i : ℕ, Fintype.card ↥(μ.row i) = μ.rowLen i := fun i ↦ by
    rw [Fintype.card_coe, ← μ.rowLen_eq_card]
  simp_rw [Fintype.card_perm, hrowcard]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ (μ.rowLen i).factorial) (μ.colLen 0)

/-- Cardinality of `colSubgroup t` equals `∏_{j < μ.rowLen 0} (μ.colLen j)!`. -/
theorem card_colSubgroup_eq_prod_factorial {μ : YoungDiagram} (t : YoungTableau μ) :
    Nat.card (YoungTableau.colSubgroup t) =
      ∏ j ∈ Finset.range (μ.rowLen 0), (μ.colLen j).factorial := by
  classical
  rw [Nat.card_congr (YoungTableau.colSubgroupMulEquiv t).toEquiv]
  let e : (∀ j : ℕ, Equiv.Perm ↥(μ.col j)) ≃
      (∀ j : Fin (μ.rowLen 0), Equiv.Perm ↥(μ.col j.1)) :=
    { toFun := fun f j ↦ f j.1
      invFun := fun g j ↦ if h : j < μ.rowLen 0 then g ⟨j, h⟩ else 1
      left_inv := fun f ↦ by
        funext j
        by_cases h : j < μ.rowLen 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          refine Equiv.ext fun ⟨c, hc⟩ ↦ ?_
          exfalso
          have hmem : c ∈ μ := (YoungDiagram.mem_col_iff.mp hc).1
          have hcol : c.2 = j := (YoungDiagram.mem_col_iff.mp hc).2
          have hlt : c.2 < μ.rowLen 0 :=
            YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le c.1) le_rfl hmem)
          omega
      right_inv := fun g ↦ by
        funext ⟨j, hj⟩
        simp [hj] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hcolcard : ∀ j : ℕ, Fintype.card ↥(μ.col j) = μ.colLen j := fun j ↦ by
    rw [Fintype.card_coe, ← μ.colLen_eq_card]
  simp_rw [Fintype.card_perm, hcolcard]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ (μ.colLen j).factorial) (μ.rowLen 0)

/-- **Exact support size of the Young symmetrizer** (Section 2.8, Eq. (32), `main.tex:1179`):
over any characteristic-zero commutative ring `R`, the number of nonzero permutation terms in
`youngSymmetrizer t` equals `youngTermCount μ = (∏ rᵢ!) (∏ cⱼ!)`. -/
theorem card_support_youngSymmetrizer_eq_youngTermCount {R : Type*} [CommRing R] [CharZero R]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    (YoungTableau.youngSymmetrizer (R := R) t).coeff.support.card = youngTermCount μ := by
  classical
  have hsupp : (YoungTableau.youngSymmetrizer (R := R) t).coeff.support =
      Finset.univ.image (fun pq : YoungTableau.rowSubgroup t × YoungTableau.colSubgroup t ↦
        (pq.1 : Equiv.Perm (Fin μ.card)) * (pq.2 : Equiv.Perm (Fin μ.card))) := by
    ext σ
    simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      apply youngSymmetrizer_coeff_eq_zero_of_notMem t
      rintro ⟨p, hp, q, hq, rfl⟩
      exact hnot ⟨⟨p, hp⟩, ⟨q, hq⟩, rfl⟩
    · rintro ⟨p, q, rfl⟩
      rw [youngSymmetrizer_coeff_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card))) with h | h <;>
        simp [h]
  rw [hsupp, Finset.card_image_of_injective _ (mul_rowSubgroup_colSubgroup_injective t),
    Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_rowSubgroup_eq_prod_factorial, card_colSubgroup_eq_prod_factorial, youngTermCount_eq]

/-- **Universal worst-case bound `N(Y) ≤ n!`** (Section 2.8, `main.tex:1244-1247`): for every
Young diagram `μ` of size `n`, the Young-symmetrization term count never exceeds `n!`. -/
theorem youngTermCount_le_factorial (μ : YoungDiagram) :
    youngTermCount μ ≤ μ.card.factorial := by
  classical
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  have hle := Fintype.card_le_of_injective _ (mul_rowSubgroup_colSubgroup_injective t)
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_rowSubgroup_eq_prod_factorial, card_colSubgroup_eq_prod_factorial,
    ← youngTermCount_eq, Fintype.card_perm, Fintype.card_fin] at hle
  exact hle

/-- **Exact characterization of worst-case shapes `N(Y) = n!`** (Section 2.8, `main.tex:1244-1247`):
`N(Y) = n!` holds if and only if `Y` is totally symmetric (at most one row, `μ.colLen 0 ≤ 1`) or
totally antisymmetric (at most one column, `μ.rowLen 0 ≤ 1`). -/
theorem youngTermCount_eq_factorial_iff (μ : YoungDiagram) :
    youngTermCount μ = μ.card.factorial ↔ μ.colLen 0 ≤ 1 ∨ μ.rowLen 0 ≤ 1 := by
  classical
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    have h01 : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hnot.2
    have h10 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hnot.1
    have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le 1) le_rfl h10
    set a := t ⟨(0, 0), h00⟩
    set b := t ⟨(0, 1), h01⟩
    set c := t ⟨(1, 0), h10⟩
    have hab : a ≠ b := fun h ↦ by
      have := t.injective h
      simp at this
    have hac : a ≠ c := fun h ↦ by
      have := t.injective h
      simp at this
    have hnot_surj : ¬ Function.Surjective
        (fun pq : YoungTableau.rowSubgroup t × YoungTableau.colSubgroup t ↦
          (pq.1 : Equiv.Perm (Fin μ.card)) * (pq.2 : Equiv.Perm (Fin μ.card))) := by
      intro hsurj
      obtain ⟨⟨p, q⟩, hpq⟩ := hsurj (Equiv.swap b c)
      have hpc : (p : Equiv.Perm (Fin μ.card)) ((q : Equiv.Perm (Fin μ.card)) c) = b := by
        have h := congrFun (congrArg DFunLike.coe hpq) c
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using h
      have hpa : (p : Equiv.Perm (Fin μ.card)) ((q : Equiv.Perm (Fin μ.card)) a) = a := by
        have h := congrFun (congrArg DFunLike.coe hpq) a
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac] using h
      have hqc_row : YoungTableau.rowIndex t ((q : Equiv.Perm (Fin μ.card)) c) = 0 := by
        have hp_row := (YoungTableau.mem_rowSubgroup.mp p.2) ((q : Equiv.Perm (Fin μ.card)) c)
        rw [hpc] at hp_row
        simpa [b] using hp_row.symm
      have hqc_col : YoungTableau.colIndex t ((q : Equiv.Perm (Fin μ.card)) c) = 0 := by
        have hq_col := (YoungTableau.mem_colSubgroup.mp q.2) c
        simpa [c] using hq_col
      have hqa_row : YoungTableau.rowIndex t ((q : Equiv.Perm (Fin μ.card)) a) = 0 := by
        have hp_row := (YoungTableau.mem_rowSubgroup.mp p.2) ((q : Equiv.Perm (Fin μ.card)) a)
        rw [hpa] at hp_row
        simpa [a] using hp_row.symm
      have hqa_col : YoungTableau.colIndex t ((q : Equiv.Perm (Fin μ.card)) a) = 0 := by
        have hq_col := (YoungTableau.mem_colSubgroup.mp q.2) a
        simpa [a] using hq_col
      have hqeq : (q : Equiv.Perm (Fin μ.card)) c = (q : Equiv.Perm (Fin μ.card)) a :=
        YoungTableau.rowIndex_colIndex_injective t (Prod.ext (hqc_row.trans hqa_row.symm)
          (hqc_col.trans hqa_col.symm))
      exact hac ((q : Equiv.Perm (Fin μ.card)).injective hqeq).symm
    have hcard : Fintype.card (YoungTableau.rowSubgroup t × YoungTableau.colSubgroup t) =
        Fintype.card (Equiv.Perm (Fin μ.card)) := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        card_rowSubgroup_eq_prod_factorial, card_colSubgroup_eq_prod_factorial,
        ← youngTermCount_eq, Fintype.card_perm, Fintype.card_fin]
      exact heq
    have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨mul_rowSubgroup_colSubgroup_injective t, hcard⟩
    exact hnot_surj hbij.2
  · rintro (hcol | hrow)
    · have hrowtop : YoungTableau.rowSubgroup t = ⊤ :=
        (YoungTableau.rowSubgroup_eq_top_iff t).mpr hcol
      have hcolbot : YoungTableau.colSubgroup t = ⊥ :=
        YoungTableau.colSubgroup_eq_bot_of_rowSubgroup_eq_top t hrowtop
      rw [youngTermCount_eq, ← card_rowSubgroup_eq_prod_factorial t,
        ← card_colSubgroup_eq_prod_factorial t, hrowtop, hcolbot,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simp [Fintype.card_perm]
    · have hcoltop : YoungTableau.colSubgroup t = ⊤ :=
        (YoungTableau.colSubgroup_eq_top_iff t).mpr hrow
      have hrowbot : YoungTableau.rowSubgroup t = ⊥ :=
        YoungTableau.rowSubgroup_eq_bot_of_colSubgroup_eq_top t hcoltop
      rw [youngTermCount_eq, ← card_rowSubgroup_eq_prod_factorial t,
        ← card_colSubgroup_eq_prod_factorial t, hrowbot, hcoltop,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simp [Fintype.card_perm]

/-- The `m × m` square box Young diagram `B_{m²}` having `m` rows and `m` columns of length `m`
(Section 2.8, `main.tex:1251-1252`). -/
def squareDiagram (m : ℕ) : YoungDiagram where
  cells := Finset.range m ×ˢ Finset.range m
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha ⊢
    exact ⟨lt_of_le_of_lt hab.1 ha.1, lt_of_le_of_lt hab.2 ha.2⟩

/-- **Box-tableau symmetrization complexity `N(B_{m²}) = (m!)^{2m}`** (Section 2.8,
`main.tex:1251-1252`, where `m = √n`). -/
theorem youngTermCount_squareDiagram (m : ℕ) :
    (squareDiagram m).card = m * m ∧
      youngTermCount (squareDiagram m) = (m.factorial) ^ (2 * m) := by
  have hcard : (squareDiagram m).card = m * m := by
    change (Finset.range m ×ˢ Finset.range m).card = m * m
    simp
  have hrow : ∀ i, (squareDiagram m).rowLen i = if i < m then m else 0 := by
    intro i
    by_cases hi : i < m
    · simp only [hi, ↓reduceIte]
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hmem : (i, m) ∈ squareDiagram m := YoungDiagram.mem_iff_lt_rowLen.mpr hgt
        change (i, m) ∈ Finset.range m ×ˢ Finset.range m at hmem
        simp at hmem
      · exact YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ by
          change (i, j) ∈ Finset.range m ×ˢ Finset.range m
          simp [hi, hj]
    · simp only [hi, ↓reduceIte]
      by_contra hne
      have hmem : (i, 0) ∈ squareDiagram m :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      change (i, 0) ∈ Finset.range m ×ˢ Finset.range m at hmem
      simp [hi] at hmem
  have hcol : ∀ j, (squareDiagram m).colLen j = if j < m then m else 0 := by
    intro j
    by_cases hj : j < m
    · simp only [hj, ↓reduceIte]
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hmem : (m, j) ∈ squareDiagram m := YoungDiagram.mem_iff_lt_colLen.mpr hgt
        change (m, j) ∈ Finset.range m ×ˢ Finset.range m at hmem
        simp at hmem
      · by_contra hlt
        push Not at hlt
        have hmem : ((squareDiagram m).colLen j, j) ∈ squareDiagram m := by
          change ((squareDiagram m).colLen j, j) ∈ Finset.range m ×ˢ Finset.range m
          simp [hlt, hj]
        exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hmem)
    · simp only [hj, ↓reduceIte]
      by_contra hne
      have hmem : (0, j) ∈ squareDiagram m :=
        YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
      change (0, j) ∈ Finset.range m ×ˢ Finset.range m at hmem
      simp [hj] at hmem
  refine ⟨hcard, ?_⟩
  rw [youngTermCount_eq]
  cases m with
  | zero =>
    simp [hrow, hcol]
  | succ k =>
    have h0 : 0 < k + 1 := Nat.succ_pos k
    simp only [hcol 0, hrow 0, h0, ↓reduceIte]
    have hp1 : ∏ i ∈ Finset.range (k + 1), ((squareDiagram (k + 1)).rowLen i).factorial =
        ((k + 1).factorial) ^ (k + 1) := by
      calc ∏ i ∈ Finset.range (k + 1), ((squareDiagram (k + 1)).rowLen i).factorial
          = ∏ i ∈ Finset.range (k + 1), (k + 1).factorial :=
            Finset.prod_congr rfl fun i hi ↦ by
              simp only [hrow i, Finset.mem_range.mp hi, ↓reduceIte]
        _ = ((k + 1).factorial) ^ (k + 1) := by simp
    have hp2 : ∏ j ∈ Finset.range (k + 1), ((squareDiagram (k + 1)).colLen j).factorial =
        ((k + 1).factorial) ^ (k + 1) := by
      calc ∏ j ∈ Finset.range (k + 1), ((squareDiagram (k + 1)).colLen j).factorial
          = ∏ j ∈ Finset.range (k + 1), (k + 1).factorial :=
            Finset.prod_congr rfl fun j hj ↦ by
              simp only [hcol j, Finset.mem_range.mp hj, ↓reduceIte]
        _ = ((k + 1).factorial) ^ (k + 1) := by simp
    rw [hp1, hp2, ← pow_add, two_mul]

/-! ### Section 2.3 Concrete Examples (Matrix Decomposition, Hook Product, Cycle Product) -/

/-- **Symmetric–antisymmetric matrix decomposition** (Section 2.3, Eq. (7), `main.tex:344-349`):
every two-index tensor decomposes into its symmetric and antisymmetric projections, and pure
symmetry (resp. antisymmetry) annihilates the complementary summand. -/
theorem matrix_sym_antisym_decomp {ι : Type*} (M : ι → ι → ℚ) (a b : ι) :
    M a b = (1 / 2 : ℚ) * (M a b + M b a) + (1 / 2 : ℚ) * (M a b - M b a) ∧
      ((∀ x y, M x y = M y x) → (1 / 2 : ℚ) * (M a b - M b a) = 0) ∧
      ((∀ x y, M x y = -M y x) → (1 / 2 : ℚ) * (M a b + M b a) = 0) := by
  refine ⟨by ring, ?_, ?_⟩
  · intro hsym
    rw [hsym b a]
    ring
  · intro hanti
    rw [hanti b a]
    ring

/-- **Hook-length normalisation example** (Section 2.3, Eq. (10), `main.tex:402-405`): for the
Young diagram `(5, 4, 1)` of size `10`, the product of its hook lengths equals
`7 × 5² × 4 × 3² × 2 × 1³ = 12600`. -/
theorem hookLength_prod_5_4_1 :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [5, 4, 1] (by decide)
    ∏ c ∈ μ.cells, μ.hookLength c = 12600 := by
  intro μ
  rw [prod_hookLength_of_rowLen_eq μ [5, 4, 1] (rowLen_ofRowLens_eq_getD _ _)
    (colLen_zero_ofRowLens_le _ _)]
  decide

/-- **Formalization note (`main.tex:312`)**: in right-to-left cycle composition on `{1, 2, 3, 4}`
(represented as `Fin 4` via `0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 4`), the product `(1 2 3)(2 4)` equals
`(2 4 3 1)` rather than `(2 4 1 3)` (and in left-to-right order `(2 4)(1 2 3)` equals `(2 3 1 4)`,
also distinct from `(2 4 1 3)`). -/
theorem cycle_mul_123_24_eq_and_ne :
    let c123 : Equiv.Perm (Fin 4) := c[0, 1, 2]
    let c24 : Equiv.Perm (Fin 4) := c[1, 3]
    let c2431 : Equiv.Perm (Fin 4) := c[1, 3, 2, 0]
    let c2413 : Equiv.Perm (Fin 4) := c[1, 3, 0, 2]
    c123 * c24 = c2431 ∧ c123 * c24 ≠ c2413 ∧ c24 * c123 ≠ c2413 := by
  decide

/-! ### General Orthogonality Criteria (Column-Meets-Row & Distinct Shapes) -/

/-- Helper: conjugating a swap by an equivalence yields the swap of the images. -/
private theorem permCongrHom_symm_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x y : β) :
    e.permCongrHom.symm (Equiv.swap x y) = Equiv.swap (e.symm x) (e.symm y) := by
  ext k
  rw [Equiv.permCongrHom_symm, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_symm]
  by_cases h1 : k = e.symm x
  · subst h1; simp
  · by_cases h2 : k = e.symm y
    · subst h2; simp
    · have h1' : e k ≠ x := fun h ↦ h1 (e.injective (by simpa using h))
      have h2' : e k ≠ y := fun h ↦ h2 (e.injective (by simpa using h))
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']

/-- **Column-meets-row orthogonality**: if two labels `x ≠ y` lie in the same column of `t₁` and
the same row of `t₂` (transported to `Fin n`), then `youngProjectorOfCard h₁ t₁ *
youngProjectorOfCard h₂ t₂ = 0`. -/
theorem youngProjectorOfCard_mul_eq_zero_of_col_meets_row {μ ν : YoungDiagram} {n : ℕ}
    (h₁ : μ.card = n) (h₂ : ν.card = n) (t₁ : YoungTableau μ) (t₂ : YoungTableau ν)
    (x y : Fin n) (hxy : x ≠ y)
    (hcol : YoungTableau.colIndex t₁ ((finCongr h₁).symm x) =
      YoungTableau.colIndex t₁ ((finCongr h₁).symm y))
    (hrow : YoungTableau.rowIndex t₂ ((finCongr h₂).symm x) =
      YoungTableau.rowIndex t₂ ((finCongr h₂).symm y)) :
    youngProjectorOfCard h₁ t₁ * youngProjectorOfCard h₂ t₂ = 0 := by
  set s : Equiv.Perm (Fin n) := Equiv.swap x y
  set s₁ : Equiv.Perm (Fin μ.card) := (finCongr h₁).permCongrHom.symm s
  set s₂ : Equiv.Perm (Fin ν.card) := (finCongr h₂).permCongrHom.symm s
  have hs₁_eq : s₁ = Equiv.swap ((finCongr h₁).symm x) ((finCongr h₁).symm y) :=
    permCongrHom_symm_swap (finCongr h₁) x y
  have hs₂_eq : s₂ = Equiv.swap ((finCongr h₂).symm x) ((finCongr h₂).symm y) :=
    permCongrHom_symm_swap (finCongr h₂) x y
  have hs₁_mem : s₁ ∈ YoungTableau.colSubgroup t₁ := by
    rw [hs₁_eq]
    exact YoungTableau.swap_mem_colSubgroup hcol
  have hs₂_mem : s₂ ∈ YoungTableau.rowSubgroup t₂ := by
    rw [hs₂_eq]
    exact YoungTableau.swap_mem_rowSubgroup hrow
  have hs₁_sign : Equiv.Perm.sign s₁ = -1 := by
    rw [hs₁_eq, Equiv.Perm.sign_swap (fun h ↦ hxy ((finCongr h₁).symm.injective h))]
  have hright : youngProjectorOfCard h₁ t₁ * MonoidAlgebra.single s (1 : ℚ) =
      -youngProjectorOfCard h₁ t₁ := by
    have h1 : YoungTableau.youngSymmetrizer (R := ℚ) t₁ * MonoidAlgebra.single s₁ (1 : ℚ) =
        -YoungTableau.youngSymmetrizer (R := ℚ) t₁ := by
      have hmul := YoungTableau.mul_youngSymmetrizer_right (R := ℚ) t₁ ⟨s₁, hs₁_mem⟩
      simpa [hs₁_sign] using hmul
    have hmap := congrArg (MonoidAlgebra.domCongr ℚ ℚ (finCongr h₁).permCongrHom) h1
    simp only [map_mul, map_neg, MonoidAlgebra.domCongr_single] at hmap
    have hs1 : (finCongr h₁).permCongrHom s₁ = s := MulEquiv.apply_symm_apply _ s
    rw [hs1] at hmap
    rw [youngProjectorOfCard, youngProjectorPos_eq, map_smul, smul_mul_assoc, hmap, smul_neg]
  have hleft : MonoidAlgebra.single s (1 : ℚ) * youngProjectorOfCard h₂ t₂ =
      youngProjectorOfCard h₂ t₂ := by
    have h2 := YoungTableau.mul_youngSymmetrizer_left (R := ℚ) t₂ ⟨s₂, hs₂_mem⟩
    have hmap := congrArg (MonoidAlgebra.domCongr ℚ ℚ (finCongr h₂).permCongrHom) h2
    simp only [map_mul, MonoidAlgebra.domCongr_single] at hmap
    have hs2 : (finCongr h₂).permCongrHom s₂ = s := MulEquiv.apply_symm_apply _ s
    rw [hs2] at hmap
    rw [youngProjectorOfCard, youngProjectorPos_eq, map_smul, mul_smul_comm, hmap]
  have hneg : youngProjectorOfCard h₁ t₁ * youngProjectorOfCard h₂ t₂ =
      -(youngProjectorOfCard h₁ t₁ * youngProjectorOfCard h₂ t₂) := by
    calc youngProjectorOfCard h₁ t₁ * youngProjectorOfCard h₂ t₂
        = youngProjectorOfCard h₁ t₁ *
            (MonoidAlgebra.single s (1 : ℚ) * youngProjectorOfCard h₂ t₂) := by rw [hleft]
      _ = (youngProjectorOfCard h₁ t₁ * MonoidAlgebra.single s (1 : ℚ)) *
            youngProjectorOfCard h₂ t₂ := by rw [mul_assoc]
      _ = (-youngProjectorOfCard h₁ t₁) * youngProjectorOfCard h₂ t₂ := by rw [hright]
      _ = -(youngProjectorOfCard h₁ t₁ * youngProjectorOfCard h₂ t₂) := neg_mul _ _
  have h2zero : (2 : ℚ) • (youngProjectorOfCard h₁ t₁ * youngProjectorOfCard h₂ t₂) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2zero).resolve_left (by norm_num)

/-- Combinatorial dominance lemma: if `μ` does not dominate `ν` (some partial sum of `ν.rowLens`
exceeds that of `μ.rowLens`), then for every `μ`-tableau `t₁` and `ν`-tableau `t₂` of the same
size `n`, there exist two distinct labels in a common column of `t₁` and a common row of `t₂`. -/
private theorem exists_col_eq_row_eq_of_not_dominates {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.card = n) (hν : ν.card = n)
    (hnot : ¬ ∀ k, (ν.rowLens.take k).sum ≤ (μ.rowLens.take k).sum)
    (t₁ : YoungTableau μ) (t₂ : YoungTableau ν) :
    ∃ x y : Fin n, x ≠ y ∧
      YoungTableau.colIndex t₁ ((finCongr hμ).symm x) =
        YoungTableau.colIndex t₁ ((finCongr hμ).symm y) ∧
      YoungTableau.rowIndex t₂ ((finCongr hν).symm x) =
        YoungTableau.rowIndex t₂ ((finCongr hν).symm y) := by
  by_contra hall
  push Not at hall
  apply hnot
  intro k
  let e₁ : Fin μ.card ≃ Fin n := finCongr hμ
  let e₂ : Fin ν.card ≃ Fin n := finCongr hν
  have hle := YoungDiagram.card_filter_le_sum_take_rowLens μ
    (r := fun x : Fin n ↦ YoungTableau.rowIndex t₂ (e₂.symm x))
    (f := fun x : Fin n ↦ (t₁.symm (e₁.symm x) : ℕ × ℕ))
    (fun x ↦ (t₁.symm (e₁.symm x)).2)
    (fun a b h ↦ e₁.symm.injective (t₁.symm.injective (Subtype.ext h)))
    (fun a b hr hc ↦ by
      by_contra hab
      exact hall a b hab (by
        rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def]; exact hc) hr)
    k
  have hcard : (Finset.univ.filter fun x : Fin n ↦ YoungTableau.rowIndex t₂ (e₂.symm x) < k).card =
      (ν.rowLens.take k).sum := by
    rw [← YoungTableau.card_filter_rowIndex_lt t₂ k]
    refine Finset.card_bij (fun x _ ↦ e₂.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro a _ b _ h
      exact e₂.symm.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e₂ y, by simp [hy], by simp⟩
  rw [← hcard]
  exact hle

/-- **General distinct-shape orthogonality of Young projectors**: for ANY `n : ℕ` and any two
distinct partitions `p ≠ q` of `n`, `P⁺(t₁) * P⁺(t₂) = 0` in `ℚ[Sₙ]`. -/
theorem youngProjectorOfCard_mul_eq_zero_of_ne_shape {n : ℕ} {p q : Nat.Partition n}
    (hpq : p ≠ q)
    (t₁ : YoungTableau (YoungDiagram.ofPartition p))
    (t₂ : YoungTableau (YoungDiagram.ofPartition q)) :
    youngProjectorOfCard (YoungDiagram.card_ofPartition p) t₁ *
      youngProjectorOfCard (YoungDiagram.card_ofPartition q) t₂ = 0 := by
  have hnot_both : ¬ ((∀ k, ((YoungDiagram.ofPartition q).rowLens.take k).sum ≤
        ((YoungDiagram.ofPartition p).rowLens.take k).sum) ∧
      (∀ k, ((YoungDiagram.ofPartition p).rowLens.take k).sum ≤
        ((YoungDiagram.ofPartition q).rowLens.take k).sum)) := by
    rintro ⟨hqp, hpq'⟩
    have hrow : ∀ k, (YoungDiagram.ofPartition p).rowLen k =
        (YoungDiagram.ofPartition q).rowLen k := by
      intro k
      have h1 : ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition p).rowLen i =
          ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition q).rowLen i := by
        rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
          YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
          ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
          ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst]
        exact le_antisymm (hpq' k) (hqp k)
      have h2 : ∑ i ∈ Finset.range (k + 1), (YoungDiagram.ofPartition p).rowLen i =
          ∑ i ∈ Finset.range (k + 1), (YoungDiagram.ofPartition q).rowLen i := by
        rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
          YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
          ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
          ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst]
        exact le_antisymm (hpq' (k + 1)) (hqp (k + 1))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h1] at h2
      omega
    exact hpq (YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext hrow)))
  by_cases hdom1 : ∀ k, ((YoungDiagram.ofPartition q).rowLens.take k).sum ≤
      ((YoungDiagram.ofPartition p).rowLens.take k).sum
  · have hnot2 : ¬ ∀ k, ((YoungDiagram.ofPartition p).rowLens.take k).sum ≤
        ((YoungDiagram.ofPartition q).rowLens.take k).sum := fun h ↦ hnot_both ⟨hdom1, h⟩
    -- Since `q` does not dominate `p`, `A₁ * single σ 1 * B₂ = 0` for all `σ ∈ Sₙ`.
    let e₁ := finCongr (YoungDiagram.card_ofPartition p)
    let e₂ := finCongr (YoungDiagram.card_ofPartition q)
    let A₁ : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
      MonoidAlgebra.domCongr ℚ ℚ e₁.permCongrHom (YoungTableau.rowSymmetrizer (R := ℚ) t₁)
    let B₁ : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
      MonoidAlgebra.domCongr ℚ ℚ e₁.permCongrHom (YoungTableau.columnAntisymmetrizer (R := ℚ) t₁)
    let A₂ : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
      MonoidAlgebra.domCongr ℚ ℚ e₂.permCongrHom (YoungTableau.rowSymmetrizer (R := ℚ) t₂)
    let B₂ : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
      MonoidAlgebra.domCongr ℚ ℚ e₂.permCongrHom (YoungTableau.columnAntisymmetrizer (R := ℚ) t₂)
    have hsingle : ∀ σ : Equiv.Perm (Fin n), A₁ * MonoidAlgebra.single σ 1 * B₂ = 0 := by
      intro σ
      obtain ⟨x, y, hxy, hcol, hrow⟩ := exists_col_eq_row_eq_of_not_dominates
        (YoungDiagram.card_ofPartition q) (YoungDiagram.card_ofPartition p) hnot2
        t₂ (YoungTableau.relabel (e₁.permCongrHom.symm σ⁻¹) t₁)
      have hrow' : YoungTableau.rowIndex t₁ (e₁.symm (σ x)) =
          YoungTableau.rowIndex t₁ (e₁.symm (σ y)) := by
        rw [YoungTableau.rowIndex_relabel, YoungTableau.rowIndex_relabel] at hrow
        have hinv : ∀ z : Fin n,
            (e₁.permCongrHom.symm σ⁻¹)⁻¹ ((finCongr (YoungDiagram.card_ofPartition p)).symm z) =
              e₁.symm (σ z) := by
          intro z
          rw [← map_inv, inv_inv, Equiv.permCongrHom_symm, Equiv.permCongrHom_coe,
            Equiv.permCongr_apply, Equiv.symm_symm]
          change e₁.symm (σ (e₁ (e₁.symm z))) = e₁.symm (σ z)
          rw [e₁.apply_symm_apply]
        rwa [hinv x, hinv y] at hrow
      let s : Equiv.Perm (Fin n) := Equiv.swap x y
      let s' : Equiv.Perm (Fin n) := Equiv.swap (σ x) (σ y)
      have hcomm : s' * σ = σ * s := by
        ext k
        simp only [Equiv.Perm.mul_apply, s, s']
        by_cases h1 : k = x
        · subst h1; simp
        · by_cases h2 : k = y
          · subst h2; simp
          · have h1' : σ k ≠ σ x := fun h ↦ h1 (σ.injective h)
            have h2' : σ k ≠ σ y := fun h ↦ h2 (σ.injective h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
      have hA₁ : A₁ * MonoidAlgebra.single s' 1 = A₁ := by
        let s₁ := e₁.permCongrHom.symm s'
        have hs₁_eq : s₁ = Equiv.swap (e₁.symm (σ x)) (e₁.symm (σ y)) :=
          permCongrHom_symm_swap e₁ (σ x) (σ y)
        have hs₁_mem : s₁ ∈ YoungTableau.rowSubgroup t₁ := by
          rw [hs₁_eq]; exact YoungTableau.swap_mem_rowSubgroup hrow'
        have hmul := YoungTableau.mul_rowSymmetrizer_right (R := ℚ) t₁ ⟨s₁, hs₁_mem⟩
        have hmap := congrArg (MonoidAlgebra.domCongr ℚ ℚ e₁.permCongrHom) hmul
        simp only [map_mul, MonoidAlgebra.domCongr_single] at hmap
        rw [MulEquiv.apply_symm_apply] at hmap
        exact hmap
      have hB₂ : MonoidAlgebra.single s 1 * B₂ = -B₂ := by
        let s₂ := e₂.permCongrHom.symm s
        have hs₂_eq : s₂ = Equiv.swap (e₂.symm x) (e₂.symm y) := permCongrHom_symm_swap e₂ x y
        have hs₂_mem : s₂ ∈ YoungTableau.colSubgroup t₂ := by
          rw [hs₂_eq]; exact YoungTableau.swap_mem_colSubgroup hcol
        have hs₂_sign : Equiv.Perm.sign s₂ = -1 := by
          rw [hs₂_eq, Equiv.Perm.sign_swap (fun h ↦ hxy (e₂.symm.injective h))]
        have hmul := YoungTableau.mul_columnAntisymmetrizer_left (R := ℚ) t₂ ⟨s₂, hs₂_mem⟩
        have hmul' : MonoidAlgebra.single s₂ (1 : ℚ) *
            YoungTableau.columnAntisymmetrizer (R := ℚ) t₂ =
            -YoungTableau.columnAntisymmetrizer (R := ℚ) t₂ := by
          simpa [hs₂_sign] using hmul
        have hmap := congrArg (MonoidAlgebra.domCongr ℚ ℚ e₂.permCongrHom) hmul'
        simp only [map_mul, map_neg, MonoidAlgebra.domCongr_single] at hmap
        rw [MulEquiv.apply_symm_apply] at hmap
        exact hmap
      have hneg : A₁ * MonoidAlgebra.single σ 1 * B₂ = -(A₁ * MonoidAlgebra.single σ 1 * B₂) := by
        calc A₁ * MonoidAlgebra.single σ 1 * B₂
            = (A₁ * MonoidAlgebra.single s' 1) * MonoidAlgebra.single σ 1 * B₂ := by rw [hA₁]
          _ = A₁ * (MonoidAlgebra.single s' 1 * MonoidAlgebra.single σ 1) * B₂ := by
              simp only [mul_assoc]
          _ = A₁ * MonoidAlgebra.single (s' * σ) 1 * B₂ := by
              rw [MonoidAlgebra.single_mul_single, one_mul]
          _ = A₁ * MonoidAlgebra.single (σ * s) 1 * B₂ := by rw [hcomm]
          _ = A₁ * (MonoidAlgebra.single σ 1 * MonoidAlgebra.single s 1) * B₂ := by
              rw [MonoidAlgebra.single_mul_single, one_mul]
          _ = A₁ * MonoidAlgebra.single σ 1 * (MonoidAlgebra.single s 1 * B₂) := by
              simp only [mul_assoc]
          _ = A₁ * MonoidAlgebra.single σ 1 * (-B₂) := by rw [hB₂]
          _ = -(A₁ * MonoidAlgebra.single σ 1 * B₂) := mul_neg _ _
      have h2 : (2 : ℚ) • (A₁ * MonoidAlgebra.single σ 1 * B₂) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hneg
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hmid : ∀ x : MonoidAlgebra ℚ (Equiv.Perm (Fin n)), A₁ * x * B₂ = 0 := by
      intro x
      refine MonoidAlgebra.induction_on (motive := fun x ↦ A₁ * x * B₂ = 0) x ?_ ?_ ?_
      · intro σ
        simpa [MonoidAlgebra.of_apply] using hsingle σ
      · intro a b ha hb
        rw [mul_add, add_mul, ha, hb, add_zero]
      · intro r a ha
        rw [mul_smul_comm, smul_mul_assoc, ha, smul_zero]
    rw [youngProjectorOfCard, youngProjectorOfCard, youngProjectorPos_eq, youngProjectorPos_eq,
      map_smul, map_smul, smul_mul_smul_comm, YoungTableau.youngSymmetrizer_def,
      YoungTableau.youngSymmetrizer_def, map_mul, map_mul]
    have hassoc : (A₁ * B₁) * (A₂ * B₂) = A₁ * (B₁ * A₂) * B₂ := by simp only [mul_assoc]
    change _ • ((A₁ * B₁) * (A₂ * B₂)) = 0
    rw [hassoc, hmid, smul_zero]
  · obtain ⟨x, y, hxy, hcol, hrow⟩ := exists_col_eq_row_eq_of_not_dominates
      (YoungDiagram.card_ofPartition p) (YoungDiagram.card_ofPartition q) hdom1 t₁ t₂
    exact youngProjectorOfCard_mul_eq_zero_of_col_meets_row
      (YoungDiagram.card_ofPartition p) (YoungDiagram.card_ofPartition q) t₁ t₂ x y hxy hcol hrow

/-! ### Pure Computable Tableau Coefficient & Explicit `mkSYT` Helpers -/

/-- Pure computable inversion count of a function `f : Fin n → Fin n`: the number of pairs
`(i, j)` with `i < j` and `f j < f i`. -/
@[expose] def permInversionCount {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  ((List.finRange n).flatMap fun i ↦
    (List.finRange n).filter fun j ↦ decide (i < j ∧ f j < f i)).length

/-- Agreement of the computable inversion count with `Finset.univ.inversions`. -/
private theorem permInversionCount_eq_card_inversions {n : ℕ} (f : Fin n → Fin n) :
    permInversionCount f = (Finset.univ.inversions f).card := by
  rw [permInversionCount, List.length_flatMap, Finset.inversions_univ]
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ f p.2 < f p.1).card =
      ∑ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ i < j ∧ f j < f i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp.2]
      exact hp.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨(i, j), by simp [hj], rfl⟩
  rw [hcard, ← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  have hnd : ((List.finRange n).filter fun j ↦ decide (i < j ∧ f j < f i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext j
  simp

/-- Pure computable closed-form coefficient `(youngSymmetrizer t).coeff σ ∈ {-1, 0, 1}` given
the cell coordinates `pos : Fin n → ℕ × ℕ` of each label of a Young tableau. -/
@[expose] def tableauCoeff {n : ℕ} (pos : Fin n → ℕ × ℕ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  match (List.finRange n).mapM fun k ↦
    (List.finRange n).find? fun m ↦ pos m == ((pos (σ k)).1, (pos k).2) with
  | none => 0
  | some l =>
    if hlen : l.length = n then
      let f : Fin n → Fin n := fun k ↦ l[k.1]'(hlen.symm ▸ k.2)
      if (List.finRange n).all fun a ↦
          (List.finRange n).all fun b ↦ decide (f a = f b → a = b) then
        (-1 : ℤ) ^ permInversionCount f
      else 0
    else 0

/-- **Correctness of `tableauCoeff`**: for any Young tableau `t` of shape `μ` with
`hcard : μ.card = n`, `(youngSymmetrizer t).coeff σ` equals `tableauCoeff pos σ` where
`pos k = (t.symm k : ℕ × ℕ)`. -/
theorem youngSymmetrizer_coeff_eq_tableauCoeff {μ : YoungDiagram} {n : ℕ} (hcard : μ.card = n)
    (t : YoungTableau μ) (σ : Equiv.Perm (Fin n)) :
    (MonoidAlgebra.domCongr ℚ ℚ (finCongr hcard).permCongrHom
      (YoungTableau.youngSymmetrizer (R := ℚ) t)).coeff σ =
      (tableauCoeff (fun k : Fin n ↦ (t.symm ((finCongr hcard).symm k) : ℕ × ℕ)) σ : ℚ) := by
  classical
  set pos : Fin n → ℕ × ℕ := fun k ↦ (t.symm ((finCongr hcard).symm k) : ℕ × ℕ)
  set e : Fin μ.card ≃ Fin n := finCongr hcard
  set σ₀ : Equiv.Perm (Fin μ.card) := e.permCongrHom.symm σ
  have hdom : (MonoidAlgebra.domCongr ℚ ℚ e.permCongrHom
      (YoungTableau.youngSymmetrizer (R := ℚ) t)).coeff σ =
      (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff σ₀ := by
    exact MonoidAlgebra.coeff_domCongr e.permCongrHom _ σ
  rw [hdom]
  have hpos_inj : Function.Injective pos := fun a b h ↦
    e.symm.injective (t.symm.injective (Subtype.ext h))
  have hrow_pos : ∀ k : Fin n, YoungTableau.rowIndex t (e.symm k) = (pos k).1 := fun k ↦
    YoungTableau.rowIndex_def t (e.symm k)
  have hcol_pos : ∀ k : Fin n, YoungTableau.colIndex t (e.symm k) = (pos k).2 := fun k ↦
    YoungTableau.colIndex_def t (e.symm k)
  have hσ₀_apply : ∀ k : Fin n, e (σ₀ (e.symm k)) = σ k := by
    intro k
    change e (e.permCongrHom.symm σ (e.symm k)) = σ k
    rw [Equiv.permCongrHom_symm, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_symm,
      e.apply_symm_apply, e.apply_symm_apply]
  unfold tableauCoeff
  cases hmap : (List.finRange n).mapM fun k ↦
      (List.finRange n).find? fun m ↦ pos m == ((pos (σ k)).1, (pos k).2) with
  | none =>
    simp only [Int.cast_zero]
    apply youngSymmetrizer_coeff_eq_zero_of_notMem t
    rintro ⟨p, hp, q, hq, hpq⟩
    have hex : ∀ k : Fin n, ∃ m : Fin n, pos m = ((pos (σ k)).1, (pos k).2) := by
      intro k
      refine ⟨e (q (e.symm k)), ?_⟩
      apply Prod.ext
      · rw [← hrow_pos, e.symm_apply_apply, ← hrow_pos]
        have hp_row := (YoungTableau.mem_rowSubgroup.mp hp) (q (e.symm k))
        have hpqk : p (q (e.symm k)) = e.symm (σ k) := by
          have := congrFun (congrArg DFunLike.coe hpq) (e.symm k)
          rw [Equiv.Perm.mul_apply] at this
          rw [this]
          exact e.injective (by rw [hσ₀_apply, e.apply_symm_apply])
        rw [← hp_row, hpqk]
      · rw [← hcol_pos, e.symm_apply_apply, ← hcol_pos]
        exact (YoungTableau.mem_colSubgroup.mp hq) (e.symm k)
    have hsome : ∀ k ∈ List.finRange n,
        ((List.finRange n).find? fun m ↦ pos m == ((pos (σ k)).1, (pos k).2)).isSome := by
      intro k _
      obtain ⟨m, hm⟩ := hex k
      rw [List.find?_isSome]
      exact ⟨m, List.mem_finRange m, by simp [hm]⟩
    have hmap_some : ((List.finRange n).mapM fun k ↦
        (List.finRange n).find? fun m ↦ pos m == ((pos (σ k)).1, (pos k).2)).isSome := by
      have hgen : ∀ (xs : List (Fin n)) (g : Fin n → Option (Fin n)),
          (∀ x ∈ xs, (g x).isSome) → (xs.mapM g).isSome := by
        intro xs g
        induction xs with
        | nil => intro _; rfl
        | cons a as ih =>
          intro hall
          have ha : (g a).isSome := hall a List.mem_cons_self
          have has : (as.mapM g).isSome := ih fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
          cases hga : g a with
          | none => simp [hga] at ha
          | some b =>
            cases hgas : as.mapM g with
            | none => simp [hgas] at has
            | some bs => simp [List.mapM_cons, hga, hgas]
      exact hgen (List.finRange n) _ hsome
    simp [hmap] at hmap_some
  | some l =>
    have hspec : ∃ (hlen : l.length = n), ∀ (k : Fin n),
        (List.finRange n).find? (fun m ↦ pos m == ((pos (σ k)).1, (pos k).2)) =
          some (l[k.1]'(hlen.symm ▸ k.2)) := by
      have hgen : ∀ (xs ys : List (Fin n)) (g : Fin n → Option (Fin n)),
          xs.mapM g = some ys →
            ∃ (hlen : ys.length = xs.length), ∀ (i : ℕ) (hi : i < xs.length),
              g (xs[i]'hi) = some (ys[i]'(hlen.symm ▸ hi)) := by
        intro xs ys g
        induction xs generalizing ys with
        | nil =>
          intro h
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
          subst h
          exact ⟨rfl, fun i hi ↦ by simp at hi⟩
        | cons a as ih =>
          intro h
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at h
          rcases h with ⟨b, hga, bs, hgas, rfl⟩
          obtain ⟨hlen, hget⟩ := ih bs hgas
          refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
          cases i with
          | zero => simpa using hga
          | succ j =>
            have hj : j < as.length := by simpa using hi
            simpa using hget j hj
      obtain ⟨hlen, hget⟩ := hgen (List.finRange n) l _ hmap
      rw [List.length_finRange] at hlen
      refine ⟨hlen, fun k ↦ ?_⟩
      have hk := hget k.1 (by simp)
      simpa using hk
    obtain ⟨hlen, hfind⟩ := hspec
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    set f : Fin n → Fin n := fun k ↦ l[k.1]'(hlen.symm ▸ k.2)
    change (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff σ₀ =
      Int.cast (R := ℚ) (if ((List.finRange n).all fun a ↦
          (List.finRange n).all fun b ↦ decide (f a = f b → a = b)) = true then
        (-1 : ℤ) ^ permInversionCount f else 0)
    have hfpos : ∀ k : Fin n, pos (f k) = ((pos (σ k)).1, (pos k).2) := by
      intro k
      have hk := List.find?_some (hfind k)
      simpa [f] using hk
    have hall_iff : ((List.finRange n).all fun a ↦
        (List.finRange n).all fun b ↦ decide (f a = f b → a = b)) = true ↔
        Function.Injective f := by
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq]
      rfl
    by_cases hinj : Function.Injective f
    · have htrue : ((List.finRange n).all fun a ↦
          (List.finRange n).all fun b ↦ decide (f a = f b → a = b)) = true :=
        hall_iff.mpr hinj
      simp only [htrue, ↓reduceIte]
      set qn : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      set q₀ : Equiv.Perm (Fin μ.card) := e.permCongrHom.symm qn
      set p₀ : Equiv.Perm (Fin μ.card) := σ₀ * q₀⁻¹
      have hq₀_apply : ∀ k : Fin n, q₀ (e.symm k) = e.symm (f k) := by
        intro k
        change e.permCongrHom.symm qn (e.symm k) = e.symm (f k)
        rw [Equiv.permCongrHom_symm, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
          Equiv.symm_symm, e.apply_symm_apply]
        rfl
      have hq₀_mem : q₀ ∈ YoungTableau.colSubgroup t := by
        rw [YoungTableau.mem_colSubgroup]
        intro x
        obtain ⟨k, rfl⟩ := e.symm.surjective x
        rw [hq₀_apply, hcol_pos, hcol_pos]
        have h := congrArg Prod.snd (hfpos k)
        exact h
      have hp₀_mem : p₀ ∈ YoungTableau.rowSubgroup t := by
        rw [YoungTableau.mem_rowSubgroup]
        intro x
        obtain ⟨k, hk⟩ := e.symm.surjective (q₀⁻¹ x)
        have hx : x = q₀ (e.symm k) := by rw [hk]; simp
        rw [hx]
        have hpapply : p₀ (q₀ (e.symm k)) = σ₀ (e.symm k) := by
          simp [p₀, Equiv.Perm.mul_apply]
        rw [hpapply, hq₀_apply]
        have hσk : σ₀ (e.symm k) = e.symm (σ k) := by
          apply e.injective
          rw [hσ₀_apply, e.apply_symm_apply]
        rw [hσk, hrow_pos, hrow_pos]
        have h := congrArg Prod.fst (hfpos k)
        exact h.symm
      have hσ₀_eq : σ₀ = (⟨p₀, hp₀_mem⟩ : YoungTableau.rowSubgroup t).1 *
          (⟨q₀, hq₀_mem⟩ : YoungTableau.colSubgroup t).1 := by
        simp [p₀]
      rw [hσ₀_eq, youngSymmetrizer_coeff_mul]
      have hsign_eq : Equiv.Perm.sign q₀ = Equiv.Perm.sign qn := by
        change Equiv.Perm.sign (e.permCongrHom.symm qn) = Equiv.Perm.sign qn
        rw [Equiv.permCongrHom_symm, Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr]
      rw [hsign_eq, TauCeti.sign_eq_neg_one_pow_card_inversion qn,
        permInversionCount_eq_card_inversions f]
      have hfqn : (qn : Fin n → Fin n) = f := rfl
      rw [hfqn]
      simp
    · have hfalse : ((List.finRange n).all fun a ↦
          (List.finRange n).all fun b ↦ decide (f a = f b → a = b)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hinj (hall_iff.mp h)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
      apply youngSymmetrizer_coeff_eq_zero_of_notMem t
      rintro ⟨p, hp, q, hq, hpq⟩
      apply hinj
      intro a b hab
      have hfq : ∀ k : Fin n, f k = e (q (e.symm k)) := by
        intro k
        apply hpos_inj
        rw [hfpos k]
        apply Prod.ext
        · rw [← hrow_pos, ← hrow_pos, e.symm_apply_apply]
          have hp_row := (YoungTableau.mem_rowSubgroup.mp hp) (q (e.symm k))
          have hpqk : p (q (e.symm k)) = e.symm (σ k) := by
            have := congrFun (congrArg DFunLike.coe hpq) (e.symm k)
            rw [Equiv.Perm.mul_apply] at this
            rw [this]
            exact e.injective (by rw [hσ₀_apply, e.apply_symm_apply])
          rw [← hp_row, hpqk]
        · rw [← hcol_pos, ← hcol_pos, e.symm_apply_apply]
          exact ((YoungTableau.mem_colSubgroup.mp hq) (e.symm k)).symm
      rw [hfq a, hfq b] at hab
      exact e.symm.injective (q.injective (e.injective hab))

/-- Helper: sorting a decreasing list of parts recovers the list itself. -/
theorem sort_parts_of_pairwise {n : ℕ} (p : Nat.Partition n) (L : List ℕ)
    (hparts : p.parts = (L : Multiset ℕ)) (hsorted : L.Pairwise (· ≥ ·)) :
    p.parts.sort (· ≥ ·) = L := by
  rw [hparts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hsorted

/-- Helper: cell membership in `YoungDiagram.ofPartition p` given its decreasing row list `L`. -/
theorem mem_ofPartition_iff_of_sort_eq {n : ℕ} (p : Nat.Partition n) (L : List ℕ)
    (hsort : p.parts.sort (· ≥ ·) = L) (c : ℕ × ℕ) :
    c ∈ YoungDiagram.ofPartition p ↔ c.2 < L.getD c.1 0 := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, hsort]

/-- Helper: hook-length product of `YoungDiagram.ofPartition p` given its decreasing row list. -/
theorem prod_hookLength_ofPartition_eq {n : ℕ} (p : Nat.Partition n) (L : List ℕ)
    (hsort : p.parts.sort (· ≥ ·) = L) :
    ∏ c ∈ (YoungDiagram.ofPartition p).cells, (YoungDiagram.ofPartition p).hookLength c =
      ((List.range L.length).map fun i ↦
        ((List.range (L.getD i 0)).map fun j ↦
          (L.getD i 0 - j - 1) +
            ((L.filter fun x ↦ decide (j < x)).length - i - 1) + 1).prod).prod := by
  refine prod_hookLength_of_rowLen_eq (YoungDiagram.ofPartition p) L
    (fun i ↦ by rw [YoungDiagram.rowLen_ofPartition, hsort]) ?_
  rw [YoungDiagram.colLen_zero_ofPartition, ← Multiset.length_sort (r := (· ≥ ·)), hsort]

/-- Build a `StandardYoungTableau (YoungDiagram.ofPartition p)` from explicit cell coordinates
`pos : Fin n → ℕ × ℕ` satisfying cell membership, injectivity, and strict row/column increase. -/
noncomputable def mkSYT {n : ℕ} (p : Nat.Partition n) (pos : Fin n → ℕ × ℕ)
    (hmem : ∀ k : Fin n, pos k ∈ YoungDiagram.ofPartition p)
    (hinj : Function.Injective pos)
    (hrow : ∀ a b : Fin n, (pos a).1 = (pos b).1 → (pos a).2 < (pos b).2 → a < b)
    (hcol : ∀ a b : Fin n, (pos a).2 = (pos b).2 → (pos a).1 < (pos b).1 → a < b) :
    StandardYoungTableau (YoungDiagram.ofPartition p) := by
  let f : Fin n → ↥(YoungDiagram.ofPartition p).cells := fun k ↦ ⟨pos k, hmem k⟩
  have hfinj : Function.Injective f := fun a b h ↦ hinj (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin n) = Fintype.card ↥(YoungDiagram.ofPartition p).cells := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (YoungDiagram.card_ofPartition p).symm
  let e : Fin n ≃ ↥(YoungDiagram.ofPartition p).cells :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)
  let t : YoungTableau (YoungDiagram.ofPartition p) :=
    e.symm.trans (finCongr (YoungDiagram.card_ofPartition p).symm)
  refine ⟨t, ?_, ?_⟩
  · intro i j₁ j₂ hj hcell
    set a : Fin n := e.symm ⟨(i, j₁), (YoungDiagram.ofPartition p).up_left_mem le_rfl hj.le hcell⟩
    set b : Fin n := e.symm ⟨(i, j₂), hcell⟩
    have ha : pos a = (i, j₁) := congrArg Subtype.val (e.apply_symm_apply _)
    have hb : pos b = (i, j₂) := congrArg Subtype.val (e.apply_symm_apply _)
    have hlt : a < b := hrow a b (by rw [ha, hb]) (by rw [ha, hb]; exact hj)
    simpa [t, a, b] using hlt
  · intro i₁ i₂ j hi hcell
    set a : Fin n := e.symm ⟨(i₁, j), (YoungDiagram.ofPartition p).up_left_mem hi.le le_rfl hcell⟩
    set b : Fin n := e.symm ⟨(i₂, j), hcell⟩
    have ha : pos a = (i₁, j) := congrArg Subtype.val (e.apply_symm_apply _)
    have hb : pos b = (i₂, j) := congrArg Subtype.val (e.apply_symm_apply _)
    have hlt : a < b := hcol a b (by rw [ha, hb]) (by rw [ha, hb]; exact hi)
    simpa [t, a, b] using hlt

/-- The inverse of `mkSYT` returns the supplied cell coordinates `pos k`. -/
theorem mkSYT_symm_val {n : ℕ} (p : Nat.Partition n) (pos : Fin n → ℕ × ℕ)
    (hmem : ∀ k : Fin n, pos k ∈ YoungDiagram.ofPartition p)
    (hinj : Function.Injective pos)
    (hrow : ∀ a b : Fin n, (pos a).1 = (pos b).1 → (pos a).2 < (pos b).2 → a < b)
    (hcol : ∀ a b : Fin n, (pos a).2 = (pos b).2 → (pos a).1 < (pos b).1 → a < b)
    (k : Fin n) :
    (((mkSYT p pos hmem hinj hrow hcol).toTableau.symm
      ((finCongr (YoungDiagram.card_ofPartition p)).symm k)) : ℕ × ℕ) = pos k := by
  simp [mkSYT]

/-- Two `mkSYT` tableaux with different positions for some label `k` are distinct. -/
theorem mkSYT_ne_of_pos_ne {n : ℕ} (p : Nat.Partition n) (pos₁ pos₂ : Fin n → ℕ × ℕ)
    (hm₁ hm₂ hi₁ hi₂ hr₁ hr₂ hc₁ hc₂) (k : Fin n) (hne : pos₁ k ≠ pos₂ k) :
    mkSYT p pos₁ hm₁ hi₁ hr₁ hc₁ ≠ mkSYT p pos₂ hm₂ hi₂ hr₂ hc₂ := by
  intro h
  have hv := congrArg (fun T : StandardYoungTableau (YoungDiagram.ofPartition p) ↦
    (T.toTableau.symm ((finCongr (YoungDiagram.card_ofPartition p)).symm k) : ℕ × ℕ)) h
  rw [mkSYT_symm_val, mkSYT_symm_val] at hv
  exact hne hv

/-- Coefficient of `youngProjectorOfCard` of a `mkSYT` tableau reduces directly to
`tableauCoeff` divided by the hook-length product. -/
theorem coeff_youngProjectorOfCard_mkSYT {n : ℕ} (p : Nat.Partition n)
    (pos : Fin n → ℕ × ℕ)
    (hmem : ∀ k : Fin n, pos k ∈ YoungDiagram.ofPartition p)
    (hinj : Function.Injective pos)
    (hrow : ∀ a b : Fin n, (pos a).1 = (pos b).1 → (pos a).2 < (pos b).2 → a < b)
    (hcol : ∀ a b : Fin n, (pos a).2 = (pos b).2 → (pos a).1 < (pos b).1 → a < b)
    (σ : Equiv.Perm (Fin n)) :
    (youngProjectorOfCard (YoungDiagram.card_ofPartition p)
      (mkSYT p pos hmem hinj hrow hcol).toTableau).coeff σ =
      (∏ c ∈ (YoungDiagram.ofPartition p).cells,
        ((YoungDiagram.ofPartition p).hookLength c : ℚ))⁻¹ * (tableauCoeff pos σ : ℚ) := by
  rw [youngProjectorOfCard, youngProjectorPos_eq, map_smul, MonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, youngSymmetrizer_coeff_eq_tableauCoeff]
  have hfn : (fun k : Fin n ↦
      ((mkSYT p pos hmem hinj hrow hcol).toTableau.symm
        ((finCongr (YoungDiagram.card_ofPartition p)).symm k) : ℕ × ℕ)) = pos :=
    funext (mkSYT_symm_val p pos hmem hinj hrow hcol)
  rw [hfn]

/-- Given a nodup list `L` of standard Young tableaux of shape `ofPartition p` whose length equals
`standardCount (ofPartition p)`, `Finset.univ` equals `L.toFinset`. -/
theorem syt_univ_eq_toFinset {n : ℕ} (p : Nat.Partition n)
    (L : List (StandardYoungTableau (YoungDiagram.ofPartition p)))
    (hnd : L.Nodup) (hlen : L.length = standardCount (YoungDiagram.ofPartition p)) :
    (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition p))) = L.toFinset := by
  classical
  symm
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup hnd, hlen, standardCount_def]

/-- `standardCount (ofPartition p)` computed via the hook-length formula. -/
theorem standardCount_ofPartition_eq {n : ℕ} (p : Nat.Partition n) (k : ℕ)
    (h : n.factorial / ∏ c ∈ (YoungDiagram.ofPartition p).cells,
      (YoungDiagram.ofPartition p).hookLength c = k) :
    standardCount (YoungDiagram.ofPartition p) = k := by
  rw [standardCount_eq_factorial_div_prod_hookLength, YoungDiagram.card_ofPartition, h]

/-- Prove `L.Nodup` for a list of standard Young tableaux by comparing their coordinate tuples. -/
theorem nodup_of_map_pos {n : ℕ} (p : Nat.Partition n)
    (L : List (StandardYoungTableau (YoungDiagram.ofPartition p)))
    (hmap : (L.map fun T ↦ List.ofFn fun k : Fin n ↦
      (T.toTableau.symm ((finCongr (YoungDiagram.card_ofPartition p)).symm k) : ℕ × ℕ)).Nodup) :
    L.Nodup :=
  List.Nodup.of_map _ hmap

end Papers.arxiv_2208_11946
