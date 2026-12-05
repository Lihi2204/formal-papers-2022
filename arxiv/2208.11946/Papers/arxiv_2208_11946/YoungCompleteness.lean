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
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Papers.arxiv_2208_11946.Defs
public import Papers.arxiv_2208_11946.YoungProjectors
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Partitions

/-!
# Explicit `S₃` Projectors, Hermitian Projectors, and Completeness Boundary (`n = 2..5`)

This module formalizes the explicit `S₃` projections, Littlewood–Richardson failure, Keppeler–
Sjödahl Hermitian projectors, and the exact boundary at `n = 4` vs. `n = 5` for non-Hermitian Young
projection operators `P⁺(Λ)` from Sections 2.3 and 2.7.2 (Eqs. (11)–(14), `main.tex:412-446,
1002-1014`) of Dominic Price, Kasper Peeters, and Marija Zamaklar, *"Hiding canonicalisation in
tensor computer algebra"* (`arXiv:2208.11946`):

* **Explicit `S₃` projections & Hermitian KS projectors**: `s3_youngProjectors_explicit` (Eq. (11)),
  `s3_littlewoodRichardson_sum_ne` (Eq. (13)), and `hermitianKS_s3_properties` (Section 2.7.2).
* **Completeness for `n = 2, 3, 4`**: `s2_youngProjectors_sum_eq_one`,
  `s3_youngProjectors_sum_eq_one`, and `s4_youngProjectors_sum_eq_one`
  (`∑_{Λ ∈ SYT(n)} P⁺(Λ) = 1`).
* **Full mutual orthogonality for `n = 3, 4`**: `s3_youngProjectors_orthogonal` and
  `s4_youngProjectors_orthogonal` (`P⁺(Λ₁) * P⁺(Λ₂) = 0` for all distinct `Λ₁ ≠ Λ₂`).
* **Failure of orthogonality at `n = 5`** (Eq. (14)): `s5_youngProjectors_not_orthogonal`,
  exhibiting two distinct standard Young tableaux of shape `(3, 2)` whose product has coefficient
  `1 / 24` at `(1 3)(2 4)`.
* **Failure of completeness at `n = 5`** (formalization note for `main.tex:431`):
  `s5_youngProjectors_sum_ne_one`, proving `∑_{Λ ∈ SYT(5)} P⁺(Λ) ≠ 1` (coefficient `1 / 24 ≠ 0`
  at the 4-cycle `c[1, 2, 4, 3]`).
-/

public section

namespace Papers.arxiv_2208_11946

open scoped BigOperators
open TauCeti

/-! ### Partition Enumeration & `mkSYT` Helpers -/

/-- Fuel-bounded structurally recursive generator of all decreasing lists of positive integers
summing to `n` with parts at most `m`. -/
private def decreasingPartitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, m + 1, n + 1 =>
    (if m + 1 ≤ n + 1 then
      (decreasingPartitions fuel (m + 1) (n - m)).map ((m + 1) :: ·)
     else []) ++ decreasingPartitions fuel m (n + 1)

private theorem mem_decreasingPartitions : ∀ {fuel m n : ℕ} {L : List ℕ},
    m + n + 1 ≤ fuel →
    (∀ x ∈ L, 0 < x) → (∀ x ∈ L, x ≤ m) → L.Pairwise (· ≥ ·) → L.sum = n →
    L ∈ decreasingPartitions fuel m n
  | 0, _, _, _, hfuel, _, _, _, _ => by omega
  | _ + 1, _, 0, L, _, hpos, _, _, hsum => by
    cases L with
    | nil => simp [decreasingPartitions]
    | cons a as =>
      have ha : 0 < a := hpos a List.mem_cons_self
      simp only [List.sum_cons] at hsum; omega
  | _ + 1, 0, n + 1, L, _, hpos, hbound, _, hsum => by
    cases L with
    | nil => simp at hsum
    | cons a as =>
      have ha1 : 0 < a := hpos a List.mem_cons_self
      have ha2 : a ≤ 0 := hbound a List.mem_cons_self; omega
  | fuel + 1, m + 1, n + 1, L, hfuel, hpos, hbound, hsorted, hsum => by
    cases L with
    | nil => simp at hsum
    | cons a as =>
      rw [decreasingPartitions, List.mem_append]
      have ha_le : a ≤ m + 1 := hbound a List.mem_cons_self
      by_cases ha_eq : a = m + 1
      · left; subst ha_eq
        have hle : m + 1 ≤ n + 1 := by simp only [List.sum_cons] at hsum; omega
        simp only [hle, ↓reduceIte, List.mem_map]
        refine ⟨as, mem_decreasingPartitions (by omega)
          (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ (List.pairwise_cons.mp hsorted).1 x hx)
          (List.pairwise_cons.mp hsorted).2
          (by simp only [List.sum_cons] at hsum; omega), rfl⟩
      · right
        refine mem_decreasingPartitions (by omega) hpos
          (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · have := (List.pairwise_cons.mp hsorted).1 x hx'; omega)
          hsorted hsum

private theorem partition_sort_mem_decreasingPartitions {n : ℕ} (p : Nat.Partition n) :
    p.parts.sort (· ≥ ·) ∈ decreasingPartitions (2 * n + 1) n n := by
  refine mem_decreasingPartitions (by omega) ?_ ?_ (Multiset.pairwise_sort p.parts (· ≥ ·)) ?_
  · intro x hx; rw [Multiset.mem_sort] at hx; exact p.parts_pos hx
  · intro x hx
    have hsum : (p.parts.sort (· ≥ ·)).sum = n := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    exact hsum ▸ List.le_sum_of_mem hx
  · rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

private theorem partition_eq_of_parts_sort {n : ℕ} {p q : Nat.Partition n}
    (h : p.parts.sort (· ≥ ·) = q.parts.sort (· ≥ ·)) : p = q := by
  ext1
  rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·), h]

private theorem partition_ne_of_list_ne {n : ℕ} {p q : Nat.Partition n} {L₁ L₂ : List ℕ}
    (h1 : p.parts = (L₁ : Multiset ℕ)) (hs1 : L₁.Pairwise (· ≥ ·))
    (h2 : q.parts = (L₂ : Multiset ℕ)) (hs2 : L₂.Pairwise (· ≥ ·))
    (hne : L₁ ≠ L₂) : p ≠ q := by
  intro heq
  apply hne
  rw [← sort_parts_of_pairwise p L₁ h1 hs1, ← sort_parts_of_pairwise q L₂ h2 hs2, heq]

private structure SYTSpec {n : ℕ} (p : Nat.Partition n) where
  L : List ℕ
  hparts : p.parts = (L : Multiset ℕ)
  hsorted : L.Pairwise (· ≥ ·)
  pos : Fin n → ℕ × ℕ
  hmem : ∀ k : Fin n, (pos k).2 < L.getD (pos k).1 0
  hinj : Function.Injective pos
  hrow : ∀ a b : Fin n, (pos a).1 = (pos b).1 → (pos a).2 < (pos b).2 → a < b
  hcol : ∀ a b : Fin n, (pos a).2 = (pos b).2 → (pos a).1 < (pos b).1 → a < b

private noncomputable def SYTSpec.toSYT {n : ℕ} {p : Nat.Partition n} (s : SYTSpec p) :
    StandardYoungTableau (YoungDiagram.ofPartition p) :=
  mkSYT p s.pos
    (fun k ↦ (mem_ofPartition_iff_of_sort_eq p s.L
      (sort_parts_of_pairwise p s.L s.hparts s.hsorted) _).mpr (s.hmem k))
    s.hinj s.hrow s.hcol

private theorem SYTSpec.toSYT_symm_val {n : ℕ} {p : Nat.Partition n} (s : SYTSpec p)
    (k : Fin n) :
    ((s.toSYT.toTableau.symm
      ((finCongr (YoungDiagram.card_ofPartition p)).symm k)) : ℕ × ℕ) = s.pos k :=
  mkSYT_symm_val p s.pos _ s.hinj s.hrow s.hcol k

private theorem SYTSpec.toSYT_map_pos {n : ℕ} {p : Nat.Partition n} (s : SYTSpec p) :
    (List.ofFn fun k : Fin n ↦
      ((s.toSYT.toTableau.symm
        ((finCongr (YoungDiagram.card_ofPartition p)).symm k)) : ℕ × ℕ)) =
      List.ofFn s.pos := by
  congr 1
  funext k
  exact s.toSYT_symm_val k

private theorem SYTSpec.coeff_youngProjectorOfCard {n : ℕ} {p : Nat.Partition n} (s : SYTSpec p)
    (σ : Equiv.Perm (Fin n)) :
    (youngProjectorOfCard (YoungDiagram.card_ofPartition p) s.toSYT.toTableau).coeff σ =
      (∏ c ∈ (YoungDiagram.ofPartition p).cells,
        ((YoungDiagram.ofPartition p).hookLength c : ℚ))⁻¹ * (tableauCoeff s.pos σ : ℚ) :=
  coeff_youngProjectorOfCard_mkSYT p s.pos _ s.hinj s.hrow s.hcol σ

private theorem SYTSpec.ne_of_pos_ne {n : ℕ} {p : Nat.Partition n} (s₁ s₂ : SYTSpec p)
    (k : Fin n) (hne : s₁.pos k ≠ s₂.pos k) : s₁.toSYT ≠ s₂.toSYT :=
  mkSYT_ne_of_pos_ne p s₁.pos s₂.pos _ _ s₁.hinj s₂.hinj s₁.hrow s₂.hrow s₁.hcol s₂.hcol k hne

private theorem SYTSpec.col_meets_row {n : ℕ} {p : Nat.Partition n} (s₁ s₂ : SYTSpec p)
    (x y : Fin n) (hxy : x ≠ y)
    (hcol : (s₁.pos x).2 = (s₁.pos y).2) (hrow : (s₂.pos x).1 = (s₂.pos y).1) :
    youngProjectorOfCard (YoungDiagram.card_ofPartition p) s₁.toSYT.toTableau *
    youngProjectorOfCard (YoungDiagram.card_ofPartition p) s₂.toSYT.toTableau = 0 := by
  refine youngProjectorOfCard_mul_eq_zero_of_col_meets_row _ _ _ _ x y hxy ?_ ?_
  · rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def, s₁.toSYT_symm_val, s₁.toSYT_symm_val]
    exact hcol
  · rw [YoungTableau.rowIndex_def, YoungTableau.rowIndex_def, s₂.toSYT_symm_val, s₂.toSYT_symm_val]
    exact hrow

private theorem coeff_one_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((1 : MonoidAlgebra ℚ (Equiv.Perm (Fin n))).coeff σ) = if σ = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : σ = 1 <;> simp [h, eq_comm]

/-! ### Explicit `S₃` Projectors, Littlewood–Richardson Failure & Hermitian KS Projectors -/

/-- Action of a group-algebra element `a ∈ ℚ[S₃]` on a three-index tensor `T : ι → ι → ι → ℚ`
via left index permutation `(σ · T)(i₀, i₁, i₂) = T(i_{σ⁻¹ 0}, i_{σ⁻¹ 1}, i_{σ⁻¹ 2})`
(Section 2.3, Eq. (11) of `arXiv:2208.11946`). -/
noncomputable def actTensor3 {ι : Type*} (a : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
    (T : ι → ι → ι → ℚ) (i₀ i₁ i₂ : ι) : ℚ :=
  ∑ σ : Equiv.Perm (Fin 3),
    a.coeff σ * T (![i₀, i₁, i₂] (σ.symm 0)) (![i₀, i₁, i₂] (σ.symm 1)) (![i₀, i₁, i₂] (σ.symm 2))

/-- The trivial partition `(3)` of `3`. -/
def part3_3 : Nat.Partition 3 := Nat.Partition.ofSums 3 {3} rfl

/-- The standard partition `(2, 1)` of `3`. -/
def part3_21 : Nat.Partition 3 := Nat.Partition.ofSums 3 {2, 1} rfl

/-- The alternating partition `(1, 1, 1)` of `3`. -/
def part3_111 : Nat.Partition 3 := Nat.Partition.ofSums 3 {1, 1, 1} rfl

/-- Standard Young tableau `[[0, 1, 2]]` of shape `(3)`. -/
noncomputable def syt3_triv : StandardYoungTableau (YoungDiagram.ofPartition part3_3) :=
  SYTSpec.toSYT ⟨[3], rfl, by decide, ![(0, 0), (0, 1), (0, 2)],
    by decide, by decide, by decide, by decide⟩

/-- Standard Young tableau `[[0, 1], [2]]` of shape `(2, 1)`. -/
noncomputable def syt3_std1 : StandardYoungTableau (YoungDiagram.ofPartition part3_21) :=
  SYTSpec.toSYT ⟨[2, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0)],
    by decide, by decide, by decide, by decide⟩

/-- Standard Young tableau `[[0, 2], [1]]` of shape `(2, 1)`. -/
noncomputable def syt3_std2 : StandardYoungTableau (YoungDiagram.ofPartition part3_21) :=
  SYTSpec.toSYT ⟨[2, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1)],
    by decide, by decide, by decide, by decide⟩

/-- Standard Young tableau `[[0], [1], [2]]` of shape `(1, 1, 1)`. -/
noncomputable def syt3_alt : StandardYoungTableau (YoungDiagram.ofPartition part3_111) :=
  SYTSpec.toSYT ⟨[1, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0)],
    by decide, by decide, by decide, by decide⟩

private theorem hookProd_part3_3 :
    ∏ x ∈ (YoungDiagram.ofPartition part3_3).cells,
      (YoungDiagram.ofPartition part3_3).hookLength x = 6 := by
  rw [prod_hookLength_ofPartition_eq part3_3 [3] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part3_21 :
    ∏ x ∈ (YoungDiagram.ofPartition part3_21).cells,
      (YoungDiagram.ofPartition part3_21).hookLength x = 3 := by
  rw [prod_hookLength_ofPartition_eq part3_21 [2, 1] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part3_111 :
    ∏ x ∈ (YoungDiagram.ofPartition part3_111).cells,
      (YoungDiagram.ofPartition part3_111).hookLength x = 6 := by
  rw [prod_hookLength_ofPartition_eq part3_111 [1, 1, 1]
    (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part3_3_rat :
    ∏ x ∈ (YoungDiagram.ofPartition part3_3).cells,
      ((YoungDiagram.ofPartition part3_3).hookLength x : ℚ) = 6 := by
  exact_mod_cast hookProd_part3_3

private theorem hookProd_part3_21_rat :
    ∏ x ∈ (YoungDiagram.ofPartition part3_21).cells,
      ((YoungDiagram.ofPartition part3_21).hookLength x : ℚ) = 3 := by
  exact_mod_cast hookProd_part3_21

private theorem hookProd_part3_111_rat :
    ∏ x ∈ (YoungDiagram.ofPartition part3_111).cells,
      ((YoungDiagram.ofPartition part3_111).hookLength x : ℚ) = 6 := by
  exact_mod_cast hookProd_part3_111

/-- **Explicit `S₃` Young projections** (Section 2.3, Eq. (11), `main.tex:412-421`): the four
standard Young projectors of `S₃` act on any three-index tensor `T_{a b c}` by the exact formulas
of Eq. (11) and sum to `T_{a b c}`. -/
theorem s3_youngProjectors_explicit {ι : Type*} (T : ι → ι → ι → ℚ) (a b c : ι) :
    let P_triv := youngProjectorOfCard (YoungDiagram.card_ofPartition part3_3) syt3_triv.toTableau
    let P_std1 := youngProjectorOfCard (YoungDiagram.card_ofPartition part3_21) syt3_std1.toTableau
    let P_std2 := youngProjectorOfCard (YoungDiagram.card_ofPartition part3_21) syt3_std2.toTableau
    let P_alt := youngProjectorOfCard (YoungDiagram.card_ofPartition part3_111) syt3_alt.toTableau
    actTensor3 P_triv T a b c =
      (1 / 6 : ℚ) * (T a b c + T a c b + T b a c + T b c a + T c a b + T c b a) ∧
    actTensor3 P_std1 T a b c = (1 / 3 : ℚ) * (T a b c + T b a c - T c b a - T b c a) ∧
    actTensor3 P_std2 T a b c = (1 / 3 : ℚ) * (T a b c + T c b a - T b a c - T c a b) ∧
    actTensor3 P_alt T a b c =
      (1 / 6 : ℚ) * (T a b c - T a c b - T b a c + T b c a + T c a b - T c b a) ∧
    actTensor3 P_triv T a b c + actTensor3 P_std1 T a b c +
      actTensor3 P_std2 T a b c + actTensor3 P_alt T a b c = T a b c := by
  intro P_triv P_std1 P_std2 P_alt
  have hhook3 := hookProd_part3_3_rat
  have hhook21 := hookProd_part3_21_rat
  have hhook111 := hookProd_part3_111_rat
  let e_id : Equiv.Perm (Fin 3) := 1
  let e_12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let e_01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let e_02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let e_012 : Equiv.Perm (Fin 3) := c[0, 1, 2]
  let e_021 : Equiv.Perm (Fin 3) := c[0, 2, 1]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {e_id, e_12, e_01, e_021, e_012, e_02} := by decide
  have hsum_perm : ∀ f : Equiv.Perm (Fin 3) → ℚ,
      ∑ σ : Equiv.Perm (Fin 3), f σ =
        f e_id + f e_12 + f e_01 + f e_021 + f e_012 + f e_02 := by
    intro f
    rw [huniv]
    have h1 : e_id ∉ ({e_12, e_01, e_021, e_012, e_02} : Finset _) := by decide
    have h2 : e_12 ∉ ({e_01, e_021, e_012, e_02} : Finset _) := by decide
    have h3 : e_01 ∉ ({e_021, e_012, e_02} : Finset _) := by decide
    have h4 : e_021 ∉ ({e_012, e_02} : Finset _) := by decide
    have h5 : e_012 ∉ ({e_02} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
    ring
  have s_id : e_id.symm 0 = 0 ∧ e_id.symm 1 = 1 ∧ e_id.symm 2 = 2 := by decide
  have s_12 : e_12.symm 0 = 0 ∧ e_12.symm 1 = 2 ∧ e_12.symm 2 = 1 := by decide
  have s_01 : e_01.symm 0 = 1 ∧ e_01.symm 1 = 0 ∧ e_01.symm 2 = 2 := by decide
  have s_021 : e_021.symm 0 = 1 ∧ e_021.symm 1 = 2 ∧ e_021.symm 2 = 0 := by decide
  have s_012 : e_012.symm 0 = 2 ∧ e_012.symm 1 = 0 ∧ e_012.symm 2 = 1 := by decide
  have s_02 : e_02.symm 0 = 2 ∧ e_02.symm 1 = 1 ∧ e_02.symm 2 = 0 := by decide
  have hv0 : (![a, b, c] : Fin 3 → ι) 0 = a := rfl
  have hv1 : (![a, b, c] : Fin 3 → ι) 1 = b := rfl
  have hv2 : (![a, b, c] : Fin 3 → ι) 2 = c := rfl
  have h1 : actTensor3 P_triv T a b c =
      (1 / 6 : ℚ) * (T a b c + T a c b + T b a c + T b c a + T c a b + T c b a) := by
    rw [actTensor3, hsum_perm]
    simp only [P_triv, syt3_triv, SYTSpec.coeff_youngProjectorOfCard, hhook3]
    have c1 : tableauCoeff ![(0, 0), (0, 1), (0, 2)] e_id = 1 := by decide
    have c2 : tableauCoeff ![(0, 0), (0, 1), (0, 2)] e_12 = 1 := by decide
    have c3 : tableauCoeff ![(0, 0), (0, 1), (0, 2)] e_01 = 1 := by decide
    have c4 : tableauCoeff ![(0, 0), (0, 1), (0, 2)] e_021 = 1 := by decide
    have c5 : tableauCoeff ![(0, 0), (0, 1), (0, 2)] e_012 = 1 := by decide
    have c6 : tableauCoeff ![(0, 0), (0, 1), (0, 2)] e_02 = 1 := by decide
    simp only [c1, c2, c3, c4, c5, c6, s_id, s_12, s_01, s_021, s_012, s_02, hv0, hv1, hv2,
      Int.cast_one]
    ring
  have h2 : actTensor3 P_std1 T a b c =
      (1 / 3 : ℚ) * (T a b c + T b a c - T c b a - T b c a) := by
    rw [actTensor3, hsum_perm]
    simp only [P_std1, syt3_std1, SYTSpec.coeff_youngProjectorOfCard, hhook21]
    have c1 : tableauCoeff ![(0, 0), (0, 1), (1, 0)] e_id = 1 := by decide
    have c2 : tableauCoeff ![(0, 0), (0, 1), (1, 0)] e_12 = 0 := by decide
    have c3 : tableauCoeff ![(0, 0), (0, 1), (1, 0)] e_01 = 1 := by decide
    have c4 : tableauCoeff ![(0, 0), (0, 1), (1, 0)] e_021 = -1 := by decide
    have c5 : tableauCoeff ![(0, 0), (0, 1), (1, 0)] e_012 = 0 := by decide
    have c6 : tableauCoeff ![(0, 0), (0, 1), (1, 0)] e_02 = -1 := by decide
    simp only [c1, c2, c3, c4, c5, c6, s_id, s_12, s_01, s_021, s_012, s_02, hv0, hv1, hv2,
      Int.cast_one, Int.cast_zero, Int.cast_neg]
    ring
  have h3 : actTensor3 P_std2 T a b c =
      (1 / 3 : ℚ) * (T a b c + T c b a - T b a c - T c a b) := by
    rw [actTensor3, hsum_perm]
    simp only [P_std2, syt3_std2, SYTSpec.coeff_youngProjectorOfCard, hhook21]
    have c1 : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_id = 1 := by decide
    have c2 : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_12 = 0 := by decide
    have c3 : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_01 = -1 := by decide
    have c4 : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_021 = 0 := by decide
    have c5 : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_012 = -1 := by decide
    have c6 : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_02 = 1 := by decide
    simp only [c1, c2, c3, c4, c5, c6, s_id, s_12, s_01, s_021, s_012, s_02, hv0, hv1, hv2,
      Int.cast_one, Int.cast_zero, Int.cast_neg]
    ring
  have h4 : actTensor3 P_alt T a b c =
      (1 / 6 : ℚ) * (T a b c - T a c b - T b a c + T b c a + T c a b - T c b a) := by
    rw [actTensor3, hsum_perm]
    simp only [P_alt, syt3_alt, SYTSpec.coeff_youngProjectorOfCard, hhook111]
    have c1 : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_id = 1 := by decide
    have c2 : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_12 = -1 := by decide
    have c3 : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_01 = -1 := by decide
    have c4 : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_021 = 1 := by decide
    have c5 : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_012 = 1 := by decide
    have c6 : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_02 = -1 := by decide
    simp only [c1, c2, c3, c4, c5, c6, s_id, s_12, s_01, s_021, s_012, s_02, hv0, hv1, hv2,
      Int.cast_one, Int.cast_neg]
    ring
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h1, h2, h3, h4]
  ring

/-- **Failure of naive Littlewood–Richardson projector sum** (Section 2.3, Eq. (13),
`main.tex:437-441`): `P((0/1) ⊗ (2)) ≠ P(02/1) + P(0/1/2)`. -/
theorem s3_littlewoodRichardson_sum_ne :
    ((1 / 2 : ℚ) • antisymmetrizerOn ℚ ({0, 1} : Finset (Fin 3))) ≠
      youngProjectorOfCard (YoungDiagram.card_ofPartition part3_21) syt3_std2.toTableau +
        youngProjectorOfCard (YoungDiagram.card_ofPartition part3_111) syt3_alt.toTableau := by
  intro heq
  have hcoeff := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ↦
    x.coeff (Equiv.swap (0 : Fin 3) 2)) heq
  have hhook21 := hookProd_part3_21_rat
  have hhook111 := hookProd_part3_111_rat
  have c2 : tableauCoeff ![(0, 0), (1, 0), (0, 1)] (Equiv.swap 0 2) = 1 := by decide
  have c3 : tableauCoeff ![(0, 0), (1, 0), (2, 0)] (Equiv.swap 0 2) = -1 := by decide
  have hnot : ¬ ∀ k ∉ ({0, 1} : Finset (Fin 3)), (Equiv.swap (0 : Fin 3) 2) k = k := by decide
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, Finsupp.coe_smul, Finsupp.coe_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, antisymmetrizerOn_coeff, hnot, ↓reduceIte, mul_zero,
    syt3_std2, syt3_alt, SYTSpec.coeff_youngProjectorOfCard, hhook21, hhook111, c2, c3,
    Int.cast_one, Int.cast_neg] at hcoeff
  norm_num at hcoeff

/-- **Keppeler–Sjödahl Hermitian projectors for `S₃`** (Section 2.7.2, `main.tex:1002-1014`):
`H(02/1) = P(0/1) P(02/1) P(0/1)` and `H(0/1/2) = P(0/1) P(0/1/2) P(0/1)` are Hermitian
(antipode-invariant), idempotent, mutually orthogonal, and sum exactly to `P((0/1) ⊗ (2))`. -/
theorem hermitianKS_s3_properties :
    let P01 : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
      (1 / 2 : ℚ) • antisymmetrizerOn ℚ ({0, 1} : Finset (Fin 3))
    let P02_1 := youngProjectorOfCard (YoungDiagram.card_ofPartition part3_21) syt3_std2.toTableau
    let P012 := youngProjectorOfCard (YoungDiagram.card_ofPartition part3_111) syt3_alt.toTableau
    let H1 := P01 * P02_1 * P01
    let H2 := P01 * P012 * P01
    HopfAlgebra.antipode ℚ H1 = H1 ∧
    HopfAlgebra.antipode ℚ H2 = H2 ∧
    H1 * H1 = H1 ∧
    H2 * H2 = H2 ∧
    H1 * H2 = 0 ∧
    H2 * H1 = 0 ∧
    H1 + H2 = P01 := by
  intro P01 P02_1 P012 H1 H2
  have hhook21 := hookProd_part3_21_rat
  have hhook111 := hookProd_part3_111_rat
  let e_id : Equiv.Perm (Fin 3) := 1
  let e_01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let e_02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let e_12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let e_012 : Equiv.Perm (Fin 3) := c[0, 1, 2]
  let e_021 : Equiv.Perm (Fin 3) := c[0, 2, 1]
  have hS3 : ∀ σ : Equiv.Perm (Fin 3),
      σ = e_id ∨ σ = e_01 ∨ σ = e_02 ∨ σ = e_12 ∨ σ = e_012 ∨ σ = e_021 := by
    intro σ
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {e_id, e_01, e_02, e_12, e_012, e_021} := by decide
    have hm : σ ∈ ({e_id, e_01, e_02, e_12, e_012, e_021} : Finset _) := hu ▸ Finset.mem_univ σ
    simpa using hm
  have hne : e_id ≠ e_01 ∧ e_id ≠ e_02 ∧ e_id ≠ e_12 ∧ e_id ≠ e_012 ∧ e_id ≠ e_021 ∧
      e_01 ≠ e_02 ∧ e_01 ≠ e_12 ∧ e_01 ≠ e_012 ∧ e_01 ≠ e_021 ∧
      e_02 ≠ e_12 ∧ e_02 ≠ e_012 ∧ e_02 ≠ e_021 ∧
      e_12 ≠ e_012 ∧ e_12 ≠ e_021 ∧ e_012 ≠ e_021 := by decide
  have hP01_eq : P01 =
      (1 / 2 : ℚ) • (MonoidAlgebra.single e_id 1 - MonoidAlgebra.single e_01 1) := by
    ext σ
    simp only [P01, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub, Finsupp.coe_smul,
      Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul, antisymmetrizerOn_coeff]
    rcases hS3 σ with rfl | rfl | rfl | rfl | rfl | rfl
    · have hf : ∀ k ∉ ({0, 1} : Finset (Fin 3)), e_id k = k := by decide
      have hs : Equiv.Perm.sign e_id = 1 := by decide
      simp only [eq_true hf, hs, hne.1.symm, ↓reduceIte, Units.val_one, Int.cast_one, mul_one,
        sub_zero]
    · have hf : ∀ k ∉ ({0, 1} : Finset (Fin 3)), e_01 k = k := by decide
      have hs : Equiv.Perm.sign e_01 = -1 := by decide
      simp only [eq_true hf, hs, hne.1, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, mul_neg, mul_one, zero_sub]
    · have hf : ¬ ∀ k ∉ ({0, 1} : Finset (Fin 3)), e_02 k = k := by decide
      simp only [hf, hne.2.1, hne.2.2.2.2.2.1, ↓reduceIte, mul_zero, sub_self]
    · have hf : ¬ ∀ k ∉ ({0, 1} : Finset (Fin 3)), e_12 k = k := by decide
      simp only [hf, hne.2.2.1, hne.2.2.2.2.2.2.1, ↓reduceIte, mul_zero, sub_self]
    · have hf : ¬ ∀ k ∉ ({0, 1} : Finset (Fin 3)), e_012 k = k := by decide
      simp only [hf, hne.2.2.2.1, hne.2.2.2.2.2.2.2.1, ↓reduceIte, mul_zero, sub_self]
    · have hf : ¬ ∀ k ∉ ({0, 1} : Finset (Fin 3)), e_021 k = k := by decide
      simp only [hf, hne.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, ↓reduceIte, mul_zero, sub_self]
  have hP02_1_eq : P02_1 = (1 / 3 : ℚ) •
      (MonoidAlgebra.single e_id 1 - MonoidAlgebra.single e_01 1 +
        MonoidAlgebra.single e_02 1 - MonoidAlgebra.single e_012 1) := by
    ext σ
    simp only [P02_1, syt3_std2, SYTSpec.coeff_youngProjectorOfCard, hhook21,
      MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
      Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
    rcases hS3 σ with rfl | rfl | rfl | rfl | rfl | rfl
    · have c : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_id = 1 := by decide
      simp [c, hne.1.symm, hne.2.1.symm, hne.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_01 = -1 := by decide
      simp [c, hne.1, hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_02 = 1 := by decide
      simp [c, hne.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_12 = 0 := by decide
      simp [c, hne.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_012 = -1 := by decide
      simp [c, hne.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1]
    · have c : tableauCoeff ![(0, 0), (1, 0), (0, 1)] e_021 = 0 := by decide
      simp [c, hne.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hP012_eq : P012 = (1 / 6 : ℚ) • (MonoidAlgebra.single e_id 1 - MonoidAlgebra.single e_01 1 -
      MonoidAlgebra.single e_02 1 - MonoidAlgebra.single e_12 1 +
      MonoidAlgebra.single e_012 1 + MonoidAlgebra.single e_021 1) := by
    ext σ
    simp only [P012, syt3_alt, SYTSpec.coeff_youngProjectorOfCard, hhook111,
      MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
      Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
    rcases hS3 σ with rfl | rfl | rfl | rfl | rfl | rfl
    · have c : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_id = 1 := by decide
      simp [c, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_01 = -1 := by decide
      simp [c, hne.1, hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_02 = -1 := by decide
      simp [c, hne.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_12 = -1 := by decide
      simp [c, hne.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_012 = 1 := by decide
      simp [c, hne.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
    · have c : tableauCoeff ![(0, 0), (1, 0), (2, 0)] e_021 = 1 := by decide
      simp [c, hne.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hm : e_id * e_id = e_id ∧ e_id * e_01 = e_01 ∧ e_id * e_02 = e_02 ∧
      e_id * e_12 = e_12 ∧ e_id * e_012 = e_012 ∧ e_id * e_021 = e_021 ∧
      e_01 * e_id = e_01 ∧ e_01 * e_01 = e_id ∧ e_01 * e_02 = e_021 ∧
      e_01 * e_12 = e_012 ∧ e_01 * e_012 = e_12 ∧ e_01 * e_021 = e_02 ∧
      e_02 * e_id = e_02 ∧ e_02 * e_01 = e_012 ∧
      e_12 * e_id = e_12 ∧ e_12 * e_01 = e_021 ∧
      e_012 * e_id = e_012 ∧ e_012 * e_01 = e_02 ∧
      e_021 * e_id = e_021 ∧ e_021 * e_01 = e_12 := by decide
  have hP01_P012 : P01 * P012 = P012 := by
    rw [hP01_eq, hP012_eq]
    simp only [smul_mul_smul_comm, mul_add, mul_sub, sub_mul,
      MonoidAlgebra.single_mul_single, one_mul, hm]
    ext σ
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
      Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hP012_P01 : P012 * P01 = P012 := by
    rw [hP012_eq, hP01_eq]
    simp only [smul_mul_smul_comm, mul_sub, add_mul, sub_mul,
      MonoidAlgebra.single_mul_single, one_mul, hm]
    ext σ
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
      Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hH2_eq : H2 = P012 := by
    change P01 * P012 * P01 = P012
    rw [hP01_P012, hP012_P01]
  have hH1_eq : H1 = P01 - P012 := by
    change P01 * P02_1 * P01 = P01 - P012
    rw [hP01_eq, hP02_1_eq, hP012_eq]
    simp only [smul_mul_smul_comm, mul_add, mul_sub, add_mul, sub_mul,
      MonoidAlgebra.single_mul_single, one_mul, hm]
    ext σ
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
      Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hP01_sq : P01 * P01 = P01 := by
    rw [hP01_eq]
    simp only [smul_mul_smul_comm, mul_sub, sub_mul, MonoidAlgebra.single_mul_single, one_mul, hm]
    ext σ
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub, Finsupp.coe_smul,
      Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hP012_sq : P012 * P012 = P012 :=
    isIdempotentElem_youngProjectorOfCard (YoungDiagram.card_ofPartition part3_111)
      syt3_alt.toTableau
  have hant1 : HopfAlgebra.antipode ℚ (1 : ℚ) = 1 := HopfAlgebra.antipode_one
  have hantP01 : HopfAlgebra.antipode ℚ P01 = P01 := by
    rw [hP01_eq, map_smul, map_sub, MonoidAlgebra.antipode_single, MonoidAlgebra.antipode_single]
    have hinv : e_id⁻¹ = e_id ∧ e_01⁻¹ = e_01 := by decide
    simp only [hinv, hant1]
  have hantP012 : HopfAlgebra.antipode ℚ P012 = P012 := by
    rw [hP012_eq, map_smul, map_add, map_add, map_sub, map_sub, map_sub]
    simp only [MonoidAlgebra.antipode_single, hant1]
    have hinv : e_id⁻¹ = e_id ∧ e_01⁻¹ = e_01 ∧ e_02⁻¹ = e_02 ∧ e_12⁻¹ = e_12 ∧
        e_012⁻¹ = e_021 ∧ e_021⁻¹ = e_012 := by decide
    simp only [hinv]
    ext σ
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
      Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH1_eq, map_sub, hantP01, hantP012]
  · rw [hH2_eq, hantP012]
  · rw [hH1_eq, mul_sub, sub_mul, sub_mul, hP01_sq, hP01_P012, hP012_P01, hP012_sq]; abel
  · rw [hH2_eq, hP012_sq]
  · rw [hH1_eq, hH2_eq, sub_mul, hP01_P012, hP012_sq, sub_self]
  · rw [hH1_eq, hH2_eq, mul_sub, hP012_P01, hP012_sq, sub_self]
  · rw [hH1_eq, hH2_eq, sub_add_cancel]

/-! ### Completeness for `n = 2` -/

private def part2_2 : Nat.Partition 2 := Nat.Partition.ofSums 2 {2} rfl
private def part2_11 : Nat.Partition 2 := Nat.Partition.ofSums 2 {1, 1} rfl

private theorem univ_partition_2 :
    (Finset.univ : Finset (Nat.Partition 2)) = {part2_2, part2_11} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hmem := partition_sort_mem_decreasingPartitions p
  have hlist : decreasingPartitions 5 2 2 = [[2], [1, 1]] := rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part2_2 [2] rfl
      (by decide)).symm)
  · right; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part2_11 [1, 1] rfl
      (by decide)).symm)

private noncomputable def syt2_2 : StandardYoungTableau (YoungDiagram.ofPartition part2_2) :=
  SYTSpec.toSYT ⟨[2], rfl, by decide, ![(0, 0), (0, 1)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt2_11 : StandardYoungTableau (YoungDiagram.ofPartition part2_11) :=
  SYTSpec.toSYT ⟨[1, 1], rfl, by decide, ![(0, 0), (1, 0)],
    by decide, by decide, by decide, by decide⟩

/-- **Completeness of `S₂` Young projectors** (Section 2.3, Eq. (12) for `n = 2`):
`∑_{Λ ∈ SYT(2)} P⁺(Λ) = 1`. -/
theorem s2_youngProjectors_sum_eq_one : sumAllSYTProjectors 2 = 1 := by
  classical
  have hne : part2_2 ≠ part2_11 :=
    partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)
  have hh2 : ∏ x ∈ (YoungDiagram.ofPartition part2_2).cells,
      (YoungDiagram.ofPartition part2_2).hookLength x = 2 := by
    rw [prod_hookLength_ofPartition_eq part2_2 [2] (sort_parts_of_pairwise _ _ rfl (by decide))]
    decide
  have hh11 : ∏ x ∈ (YoungDiagram.ofPartition part2_11).cells,
      (YoungDiagram.ofPartition part2_11).hookLength x = 2 := by
    rw [prod_hookLength_ofPartition_eq part2_11 [1, 1] (sort_parts_of_pairwise _ _ rfl (by decide))]
    decide
  have hu2 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part2_2))) =
      ([syt2_2] : List _).toFinset :=
    syt_univ_eq_toFinset part2_2 [syt2_2] (by simp)
      (standardCount_ofPartition_eq part2_2 1 (by rw [hh2]; decide)).symm
  have hu11 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part2_11))) =
      ([syt2_11] : List _).toFinset :=
    syt_univ_eq_toFinset part2_11 [syt2_11] (by simp)
      (standardCount_ofPartition_eq part2_11 1 (by rw [hh11]; decide)).symm
  have hq2 : ∏ x ∈ (YoungDiagram.ofPartition part2_2).cells,
      ((YoungDiagram.ofPartition part2_2).hookLength x : ℚ) = 2 := by exact_mod_cast hh2
  have hq11 : ∏ x ∈ (YoungDiagram.ofPartition part2_11).cells,
      ((YoungDiagram.ofPartition part2_11).hookLength x : ℚ) = 2 := by exact_mod_cast hh11
  ext σ
  rw [sumAllSYTProjectors_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [univ_partition_2, Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hu2, hu11,
    List.sum_toFinset _ (by simp), List.sum_toFinset _ (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, coeff_one_apply,
    syt2_2, syt2_11, SYTSpec.coeff_youngProjectorOfCard, hq2, hq11]
  have hint : ∀ σ : Equiv.Perm (Fin 2),
      tableauCoeff ![(0, 0), (0, 1)] σ + tableauCoeff ![(0, 0), (1, 0)] σ =
        if σ = 1 then 2 else 0 := by decide
  have hq : (tableauCoeff ![(0, 0), (0, 1)] σ : ℚ) + (tableauCoeff ![(0, 0), (1, 0)] σ : ℚ) =
      if σ = 1 then 2 else 0 := by
    have h := congrArg (Int.cast (R := ℚ)) (hint σ)
    push_cast at h
    split_ifs at h ⊢ <;> simpa using h
  split_ifs at hq ⊢ <;> linarith

/-! ### Completeness & Mutual Orthogonality for `n = 3` -/

private theorem univ_partition_3 :
    (Finset.univ : Finset (Nat.Partition 3)) = {part3_3, part3_21, part3_111} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hmem := partition_sort_mem_decreasingPartitions p
  have hlist : decreasingPartitions 7 3 3 = [[3], [2, 1], [1, 1, 1]] := rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part3_3 [3] rfl
      (by decide)).symm)
  · right; left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part3_21 [2, 1]
      rfl (by decide)).symm)
  · right; right; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part3_111
      [1, 1, 1] rfl (by decide)).symm)

/-- **Completeness of `S₃` Young projectors** (Section 2.3, Eq. (12) for `n = 3`):
`∑_{Λ ∈ SYT(3)} P⁺(Λ) = 1`. -/
theorem s3_youngProjectors_sum_eq_one : sumAllSYTProjectors 3 = 1 := by
  classical
  have hne1 : part3_3 ≠ part3_21 :=
    partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)
  have hne2 : part3_3 ≠ part3_111 :=
    partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)
  have hne3 : part3_21 ≠ part3_111 :=
    partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)
  have hu3 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part3_3))) =
      ([syt3_triv] : List _).toFinset :=
    syt_univ_eq_toFinset part3_3 [syt3_triv] (by simp)
      (standardCount_ofPartition_eq part3_3 1 (by rw [hookProd_part3_3]; decide)).symm
  have hne_21 : syt3_std1 ≠ syt3_std2 :=
    SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
  have hu21 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part3_21))) =
      ([syt3_std1, syt3_std2] : List _).toFinset :=
    syt_univ_eq_toFinset part3_21 [syt3_std1, syt3_std2] (by simp [hne_21])
      (standardCount_ofPartition_eq part3_21 2 (by rw [hookProd_part3_21]; decide)).symm
  have hu111 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part3_111))) =
      ([syt3_alt] : List _).toFinset :=
    syt_univ_eq_toFinset part3_111 [syt3_alt] (by simp)
      (standardCount_ofPartition_eq part3_111 1 (by rw [hookProd_part3_111]; decide)).symm
  have hhook3 := hookProd_part3_3_rat
  have hhook21 := hookProd_part3_21_rat
  have hhook111 := hookProd_part3_111_rat
  ext σ
  rw [sumAllSYTProjectors_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [univ_partition_3, Finset.sum_insert (by simp [hne1, hne2]),
    Finset.sum_insert (by simp [hne3]), Finset.sum_singleton, hu3, hu21, hu111,
    List.sum_toFinset _ (by simp), List.sum_toFinset _ (by simp [hne_21]),
    List.sum_toFinset _ (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, coeff_one_apply,
    syt3_triv, syt3_std1, syt3_std2, syt3_alt,
    SYTSpec.coeff_youngProjectorOfCard, hhook3, hhook21, hhook111]
  have hint : ∀ σ : Equiv.Perm (Fin 3),
      tableauCoeff ![(0, 0), (0, 1), (0, 2)] σ +
      2 * tableauCoeff ![(0, 0), (0, 1), (1, 0)] σ +
      2 * tableauCoeff ![(0, 0), (1, 0), (0, 1)] σ +
      tableauCoeff ![(0, 0), (1, 0), (2, 0)] σ = if σ = 1 then 6 else 0 := by decide
  have hq : ((tableauCoeff ![(0, 0), (0, 1), (0, 2)] σ : ℚ) +
      2 * (tableauCoeff ![(0, 0), (0, 1), (1, 0)] σ : ℚ) +
      2 * (tableauCoeff ![(0, 0), (1, 0), (0, 1)] σ : ℚ) +
      (tableauCoeff ![(0, 0), (1, 0), (2, 0)] σ : ℚ)) = if σ = 1 then 6 else 0 := by
    have h := congrArg (Int.cast (R := ℚ)) (hint σ)
    push_cast at h
    split_ifs at h ⊢ <;> simpa using h
  split_ifs at hq ⊢ <;> linarith

/-- **Mutual orthogonality of all `S₃` Young projectors** (Section 2.3): for any two distinct
standard Young tableaux of `n = 3`, `P⁺(T₁) * P⁺(T₂) = 0`. -/
theorem s3_youngProjectors_orthogonal {p q : Nat.Partition 3}
    (T₁ : StandardYoungTableau (YoungDiagram.ofPartition p))
    (T₂ : StandardYoungTableau (YoungDiagram.ofPartition q))
    (hne : (⟨p, T₁⟩ : Σ r : Nat.Partition 3, StandardYoungTableau (YoungDiagram.ofPartition r)) ≠
      ⟨q, T₂⟩) :
    youngProjectorOfCard (YoungDiagram.card_ofPartition p) T₁.toTableau *
      youngProjectorOfCard (YoungDiagram.card_ofPartition q) T₂.toTableau = 0 := by
  by_cases hpq : p = q
  · subst hpq
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (by subst h; rfl)
    have hmemp : p ∈ ({part3_3, part3_21, part3_111} : Finset _) :=
      univ_partition_3 ▸ Finset.mem_univ p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemp
    rcases hmemp with rfl | rfl | rfl
    · have hu := syt_univ_eq_toFinset part3_3 [syt3_triv] (by simp)
        (standardCount_ofPartition_eq part3_3 1 (by rw [hookProd_part3_3]; decide)).symm
      have h1 : T₁ ∈ ([syt3_triv] : List _).toFinset := hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt3_triv] : List _).toFinset := hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      exact absurd (h1.trans h2.symm) hTne
    · have hne_21 : syt3_std1 ≠ syt3_std2 :=
        SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
      have hu := syt_univ_eq_toFinset part3_21 [syt3_std1, syt3_std2] (by simp [hne_21])
        (standardCount_ofPartition_eq part3_21 2 (by rw [hookProd_part3_21]; decide)).symm
      have h1 : T₁ ∈ ([syt3_std1, syt3_std2] : List _).toFinset := hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt3_std1, syt3_std2] : List _).toFinset := hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hTne
      · exact SYTSpec.col_meets_row _ _ 0 2
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 1
          (by decide) (by decide) (by decide)
      · exact absurd rfl hTne
    · have hu := syt_univ_eq_toFinset part3_111 [syt3_alt] (by simp)
        (standardCount_ofPartition_eq part3_111 1 (by rw [hookProd_part3_111]; decide)).symm
      have h1 : T₁ ∈ ([syt3_alt] : List _).toFinset := hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt3_alt] : List _).toFinset := hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      exact absurd (h1.trans h2.symm) hTne
  · exact youngProjectorOfCard_mul_eq_zero_of_ne_shape hpq T₁.toTableau T₂.toTableau

/-! ### Completeness & Mutual Orthogonality for `n = 4` -/

private def part4_4 : Nat.Partition 4 := Nat.Partition.ofSums 4 {4} rfl
private def part4_31 : Nat.Partition 4 := Nat.Partition.ofSums 4 {3, 1} rfl
private def part4_22 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 2} rfl
private def part4_211 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} rfl
private def part4_1111 : Nat.Partition 4 := Nat.Partition.ofSums 4 {1, 1, 1, 1} rfl

private theorem univ_partition_4 :
    (Finset.univ : Finset (Nat.Partition 4)) =
      {part4_4, part4_31, part4_22, part4_211, part4_1111} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hmem := partition_sort_mem_decreasingPartitions p
  have hlist : decreasingPartitions 9 4 4 =
      [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]] := rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part4_4 [4] rfl
      (by decide)).symm)
  · right; left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part4_31 [3, 1]
      rfl (by decide)).symm)
  · right; right; left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part4_22
      [2, 2] rfl (by decide)).symm)
  · right; right; right; left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise
      part4_211 [2, 1, 1] rfl (by decide)).symm)
  · right; right; right; right; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise
      part4_1111 [1, 1, 1, 1] rfl (by decide)).symm)

private noncomputable def syt4_4_a : StandardYoungTableau (YoungDiagram.ofPartition part4_4) :=
  SYTSpec.toSYT ⟨[4], rfl, by decide, ![(0, 0), (0, 1), (0, 2), (0, 3)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt4_31_a : StandardYoungTableau (YoungDiagram.ofPartition part4_31) :=
  SYTSpec.toSYT ⟨[3, 1], rfl, by decide, ![(0, 0), (0, 1), (0, 2), (1, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt4_31_b : StandardYoungTableau (YoungDiagram.ofPartition part4_31) :=
  SYTSpec.toSYT ⟨[3, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (0, 2)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt4_31_c : StandardYoungTableau (YoungDiagram.ofPartition part4_31) :=
  SYTSpec.toSYT ⟨[3, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (0, 2)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt4_22_a : StandardYoungTableau (YoungDiagram.ofPartition part4_22) :=
  SYTSpec.toSYT ⟨[2, 2], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (1, 1)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt4_22_b : StandardYoungTableau (YoungDiagram.ofPartition part4_22) :=
  SYTSpec.toSYT ⟨[2, 2], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (1, 1)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt4_211_a : StandardYoungTableau (YoungDiagram.ofPartition part4_211) :=
  SYTSpec.toSYT ⟨[2, 1, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (2, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt4_211_b : StandardYoungTableau (YoungDiagram.ofPartition part4_211) :=
  SYTSpec.toSYT ⟨[2, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (2, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt4_211_c : StandardYoungTableau (YoungDiagram.ofPartition part4_211) :=
  SYTSpec.toSYT ⟨[2, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0), (0, 1)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt4_1111_a :
    StandardYoungTableau (YoungDiagram.ofPartition part4_1111) :=
  SYTSpec.toSYT ⟨[1, 1, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0), (3, 0)],
    by decide, by decide, by decide, by decide⟩

private theorem hookProd_part4_4 :
    ∏ x ∈ (YoungDiagram.ofPartition part4_4).cells,
      (YoungDiagram.ofPartition part4_4).hookLength x = 24 := by
  rw [prod_hookLength_ofPartition_eq part4_4 [4] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part4_31 :
    ∏ x ∈ (YoungDiagram.ofPartition part4_31).cells,
      (YoungDiagram.ofPartition part4_31).hookLength x = 8 := by
  rw [prod_hookLength_ofPartition_eq part4_31 [3, 1] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part4_22 :
    ∏ x ∈ (YoungDiagram.ofPartition part4_22).cells,
      (YoungDiagram.ofPartition part4_22).hookLength x = 12 := by
  rw [prod_hookLength_ofPartition_eq part4_22 [2, 2] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part4_211 :
    ∏ x ∈ (YoungDiagram.ofPartition part4_211).cells,
      (YoungDiagram.ofPartition part4_211).hookLength x = 8 := by
  rw [prod_hookLength_ofPartition_eq part4_211 [2, 1, 1]
    (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part4_1111 :
    ∏ x ∈ (YoungDiagram.ofPartition part4_1111).cells,
      (YoungDiagram.ofPartition part4_1111).hookLength x = 24 := by
  rw [prod_hookLength_ofPartition_eq part4_1111 [1, 1, 1, 1]
    (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

/-- **Completeness of `S₄` Young projectors** (Section 2.3, Eq. (12) for `n = 4`):
the ten standard Young projectors of `S₄` sum identically to `1`. -/
theorem s4_youngProjectors_sum_eq_one : sumAllSYTProjectors 4 = 1 := by
  classical
  have hp1 : part4_4 ∉ ({part4_31, part4_22, part4_211, part4_1111} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide),
      partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide),
      partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide),
      partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)⟩
  have hp2 : part4_31 ∉ ({part4_22, part4_211, part4_1111} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide),
      partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide),
      partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)⟩
  have hp3 : part4_22 ∉ ({part4_211, part4_1111} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide),
      partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)⟩
  have hp4 : part4_211 ∉ ({part4_1111} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact partition_ne_of_list_ne rfl (by decide) rfl (by decide) (by decide)
  have h31_ab : syt4_31_a ≠ syt4_31_b :=
    SYTSpec.ne_of_pos_ne _ _ 2 (by decide)
  have h31_ac : syt4_31_a ≠ syt4_31_c :=
    SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
  have h31_bc : syt4_31_b ≠ syt4_31_c :=
    SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
  have h22_ab : syt4_22_a ≠ syt4_22_b :=
    SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
  have h211_ab : syt4_211_a ≠ syt4_211_b :=
    SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
  have h211_ac : syt4_211_a ≠ syt4_211_c :=
    SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
  have h211_bc : syt4_211_b ≠ syt4_211_c :=
    SYTSpec.ne_of_pos_ne _ _ 2 (by decide)
  have hu4 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part4_4))) =
      ([syt4_4_a] : List _).toFinset :=
    syt_univ_eq_toFinset part4_4 [syt4_4_a] (by simp)
      (standardCount_ofPartition_eq part4_4 1 (by rw [hookProd_part4_4]; decide)).symm
  have hu31 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part4_31))) =
      ([syt4_31_a, syt4_31_b, syt4_31_c] : List _).toFinset :=
    syt_univ_eq_toFinset part4_31 [syt4_31_a, syt4_31_b, syt4_31_c]
      (by simp [h31_ab, h31_ac, h31_bc])
      (standardCount_ofPartition_eq part4_31 3 (by rw [hookProd_part4_31]; decide)).symm
  have hu22 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part4_22))) =
      ([syt4_22_a, syt4_22_b] : List _).toFinset :=
    syt_univ_eq_toFinset part4_22 [syt4_22_a, syt4_22_b] (by simp [h22_ab])
      (standardCount_ofPartition_eq part4_22 2 (by rw [hookProd_part4_22]; decide)).symm
  have hu211 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part4_211))) =
      ([syt4_211_a, syt4_211_b, syt4_211_c] : List _).toFinset :=
    syt_univ_eq_toFinset part4_211 [syt4_211_a, syt4_211_b, syt4_211_c]
      (by simp [h211_ab, h211_ac, h211_bc])
      (standardCount_ofPartition_eq part4_211 3 (by rw [hookProd_part4_211]; decide)).symm
  have hu1111 :
      (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part4_1111))) =
        ([syt4_1111_a] : List _).toFinset :=
    syt_univ_eq_toFinset part4_1111 [syt4_1111_a] (by simp)
      (standardCount_ofPartition_eq part4_1111 1 (by rw [hookProd_part4_1111]; decide)).symm
  have hhk4 : ∏ x ∈ (YoungDiagram.ofPartition part4_4).cells,
      ((YoungDiagram.ofPartition part4_4).hookLength x : ℚ) = 24 := by
    exact_mod_cast hookProd_part4_4
  have hhk31 : ∏ x ∈ (YoungDiagram.ofPartition part4_31).cells,
      ((YoungDiagram.ofPartition part4_31).hookLength x : ℚ) = 8 := by
    exact_mod_cast hookProd_part4_31
  have hhk22 : ∏ x ∈ (YoungDiagram.ofPartition part4_22).cells,
      ((YoungDiagram.ofPartition part4_22).hookLength x : ℚ) = 12 := by
    exact_mod_cast hookProd_part4_22
  have hhk211 : ∏ x ∈ (YoungDiagram.ofPartition part4_211).cells,
      ((YoungDiagram.ofPartition part4_211).hookLength x : ℚ) = 8 := by
    exact_mod_cast hookProd_part4_211
  have hhk1111 : ∏ x ∈ (YoungDiagram.ofPartition part4_1111).cells,
      ((YoungDiagram.ofPartition part4_1111).hookLength x : ℚ) = 24 := by
    exact_mod_cast hookProd_part4_1111
  ext σ
  rw [sumAllSYTProjectors_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [univ_partition_4, Finset.sum_insert hp1, Finset.sum_insert hp2,
    Finset.sum_insert hp3, Finset.sum_insert hp4, Finset.sum_singleton,
    hu4, hu31, hu22, hu211, hu1111,
    List.sum_toFinset _ (by simp),
    List.sum_toFinset _ (by simp [h31_ab, h31_ac, h31_bc]),
    List.sum_toFinset _ (by simp [h22_ab]),
    List.sum_toFinset _ (by simp [h211_ab, h211_ac, h211_bc]),
    List.sum_toFinset _ (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, coeff_one_apply,
    syt4_4_a, syt4_31_a, syt4_31_b, syt4_31_c, syt4_22_a, syt4_22_b,
    syt4_211_a, syt4_211_b, syt4_211_c, syt4_1111_a,
    SYTSpec.coeff_youngProjectorOfCard, hhk4, hhk31, hhk22, hhk211, hhk1111]
  have hint : ∀ σ : Equiv.Perm (Fin 4),
      tableauCoeff ![(0, 0), (0, 1), (0, 2), (0, 3)] σ +
      3 * tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0)] σ +
      3 * tableauCoeff ![(0, 0), (0, 1), (1, 0), (0, 2)] σ +
      3 * tableauCoeff ![(0, 0), (1, 0), (0, 1), (0, 2)] σ +
      2 * tableauCoeff ![(0, 0), (0, 1), (1, 0), (1, 1)] σ +
      2 * tableauCoeff ![(0, 0), (1, 0), (0, 1), (1, 1)] σ +
      3 * tableauCoeff ![(0, 0), (0, 1), (1, 0), (2, 0)] σ +
      3 * tableauCoeff ![(0, 0), (1, 0), (0, 1), (2, 0)] σ +
      3 * tableauCoeff ![(0, 0), (1, 0), (2, 0), (0, 1)] σ +
      tableauCoeff ![(0, 0), (1, 0), (2, 0), (3, 0)] σ =
        if σ = 1 then 24 else 0 := by decide
  have hq : ((tableauCoeff ![(0, 0), (0, 1), (0, 2), (0, 3)] σ : ℚ) +
      3 * (tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0)] σ : ℚ) +
      3 * (tableauCoeff ![(0, 0), (0, 1), (1, 0), (0, 2)] σ : ℚ) +
      3 * (tableauCoeff ![(0, 0), (1, 0), (0, 1), (0, 2)] σ : ℚ) +
      2 * (tableauCoeff ![(0, 0), (0, 1), (1, 0), (1, 1)] σ : ℚ) +
      2 * (tableauCoeff ![(0, 0), (1, 0), (0, 1), (1, 1)] σ : ℚ) +
      3 * (tableauCoeff ![(0, 0), (0, 1), (1, 0), (2, 0)] σ : ℚ) +
      3 * (tableauCoeff ![(0, 0), (1, 0), (0, 1), (2, 0)] σ : ℚ) +
      3 * (tableauCoeff ![(0, 0), (1, 0), (2, 0), (0, 1)] σ : ℚ) +
      (tableauCoeff ![(0, 0), (1, 0), (2, 0), (3, 0)] σ : ℚ)) =
        if σ = 1 then 24 else 0 := by
    have h := congrArg (Int.cast (R := ℚ)) (hint σ)
    push_cast at h
    split_ifs at h ⊢ <;> simpa using h
  split_ifs at hq ⊢ <;> linarith

/-- **Mutual orthogonality of all `S₄` Young projectors** (Section 2.3, `main.tex:442`):
for any two distinct standard Young tableaux `T₁ ≠ T₂` of `n = 4` (same or distinct shapes),
`P⁺(T₁) * P⁺(T₂) = 0`. -/
theorem s4_youngProjectors_orthogonal {p q : Nat.Partition 4}
    (T₁ : StandardYoungTableau (YoungDiagram.ofPartition p))
    (T₂ : StandardYoungTableau (YoungDiagram.ofPartition q))
    (hne : (⟨p, T₁⟩ : Σ r : Nat.Partition 4, StandardYoungTableau (YoungDiagram.ofPartition r)) ≠
      ⟨q, T₂⟩) :
    youngProjectorOfCard (YoungDiagram.card_ofPartition p) T₁.toTableau *
      youngProjectorOfCard (YoungDiagram.card_ofPartition q) T₂.toTableau = 0 := by
  by_cases hpq : p = q
  · subst hpq
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (by subst h; rfl)
    have hmemp : p ∈ ({part4_4, part4_31, part4_22, part4_211, part4_1111} : Finset _) :=
      univ_partition_4 ▸ Finset.mem_univ p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemp
    rcases hmemp with rfl | rfl | rfl | rfl | rfl
    · have hu := syt_univ_eq_toFinset part4_4 [syt4_4_a] (by simp)
        (standardCount_ofPartition_eq part4_4 1 (by rw [hookProd_part4_4]; decide)).symm
      have h1 : T₁ ∈ ([syt4_4_a] : List _).toFinset := hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt4_4_a] : List _).toFinset := hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      exact absurd (h1.trans h2.symm) hTne
    · have h31_ab : syt4_31_a ≠ syt4_31_b :=
        SYTSpec.ne_of_pos_ne _ _ 2 (by decide)
      have h31_ac : syt4_31_a ≠ syt4_31_c :=
        SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
      have h31_bc : syt4_31_b ≠ syt4_31_c :=
        SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
      have hu := syt_univ_eq_toFinset part4_31 [syt4_31_a, syt4_31_b, syt4_31_c]
        (by simp [h31_ab, h31_ac, h31_bc])
        (standardCount_ofPartition_eq part4_31 3 (by rw [hookProd_part4_31]; decide)).symm
      have h1 : T₁ ∈ ([syt4_31_a, syt4_31_b, syt4_31_c] : List _).toFinset :=
        hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt4_31_a, syt4_31_b, syt4_31_c] : List _).toFinset :=
        hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      · exact absurd rfl hTne
      · exact SYTSpec.col_meets_row _ _ 0 3
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 3
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 2
          (by decide) (by decide) (by decide)
      · exact absurd rfl hTne
      · exact SYTSpec.col_meets_row _ _ 0 2
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 1
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 1
          (by decide) (by decide) (by decide)
      · exact absurd rfl hTne
    · have h22_ab : syt4_22_a ≠ syt4_22_b :=
        SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
      have hu := syt_univ_eq_toFinset part4_22 [syt4_22_a, syt4_22_b] (by simp [h22_ab])
        (standardCount_ofPartition_eq part4_22 2 (by rw [hookProd_part4_22]; decide)).symm
      have h1 : T₁ ∈ ([syt4_22_a, syt4_22_b] : List _).toFinset := hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt4_22_a, syt4_22_b] : List _).toFinset := hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hTne
      · exact SYTSpec.col_meets_row _ _ 0 2
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 1
          (by decide) (by decide) (by decide)
      · exact absurd rfl hTne
    · have h211_ab : syt4_211_a ≠ syt4_211_b :=
        SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
      have h211_ac : syt4_211_a ≠ syt4_211_c :=
        SYTSpec.ne_of_pos_ne _ _ 1 (by decide)
      have h211_bc : syt4_211_b ≠ syt4_211_c :=
        SYTSpec.ne_of_pos_ne _ _ 2 (by decide)
      have hu := syt_univ_eq_toFinset part4_211 [syt4_211_a, syt4_211_b, syt4_211_c]
        (by simp [h211_ab, h211_ac, h211_bc])
        (standardCount_ofPartition_eq part4_211 3 (by rw [hookProd_part4_211]; decide)).symm
      have h1 : T₁ ∈ ([syt4_211_a, syt4_211_b, syt4_211_c] : List _).toFinset :=
        hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt4_211_a, syt4_211_b, syt4_211_c] : List _).toFinset :=
        hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      · exact absurd rfl hTne
      · exact SYTSpec.col_meets_row _ _ 0 2
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 3
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 1
          (by decide) (by decide) (by decide)
      · exact absurd rfl hTne
      · exact SYTSpec.col_meets_row _ _ 0 3
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 1
          (by decide) (by decide) (by decide)
      · exact SYTSpec.col_meets_row _ _ 0 2
          (by decide) (by decide) (by decide)
      · exact absurd rfl hTne
    · have hu := syt_univ_eq_toFinset part4_1111 [syt4_1111_a] (by simp)
        (standardCount_ofPartition_eq part4_1111 1 (by rw [hookProd_part4_1111]; decide)).symm
      have h1 : T₁ ∈ ([syt4_1111_a] : List _).toFinset := hu ▸ Finset.mem_univ T₁
      have h2 : T₂ ∈ ([syt4_1111_a] : List _).toFinset := hu ▸ Finset.mem_univ T₂
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      exact absurd (h1.trans h2.symm) hTne
  · exact youngProjectorOfCard_mul_eq_zero_of_ne_shape hpq T₁.toTableau T₂.toTableau

/-! ### Non-Orthogonality and Completeness Failure at `n = 5` -/

private def part5_5 : Nat.Partition 5 := Nat.Partition.ofSums 5 {5} rfl
private def part5_41 : Nat.Partition 5 := Nat.Partition.ofSums 5 {4, 1} rfl
private def part5_32 : Nat.Partition 5 := Nat.Partition.ofSums 5 {3, 2} rfl
private def part5_311 : Nat.Partition 5 := Nat.Partition.ofSums 5 {3, 1, 1} rfl
private def part5_221 : Nat.Partition 5 := Nat.Partition.ofSums 5 {2, 2, 1} rfl
private def part5_2111 : Nat.Partition 5 := Nat.Partition.ofSums 5 {2, 1, 1, 1} rfl
private def part5_11111 : Nat.Partition 5 := Nat.Partition.ofSums 5 {1, 1, 1, 1, 1} rfl

private theorem univ_partition_5 :
    (Finset.univ : Finset (Nat.Partition 5)) =
      {part5_5, part5_41, part5_32, part5_311, part5_221, part5_2111, part5_11111} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hmem := partition_sort_mem_decreasingPartitions p
  have hlist : decreasingPartitions 11 5 5 =
      [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]] := rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part5_5 [5] rfl
      (by decide)).symm)
  · right; left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part5_41 [4, 1]
      rfl (by decide)).symm)
  · right; right; left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise part5_32
      [3, 2] rfl (by decide)).symm)
  · right; right; right; left; exact partition_eq_of_parts_sort (h.trans (sort_parts_of_pairwise
      part5_311 [3, 1, 1] rfl (by decide)).symm)
  · right; right; right; right; left; exact partition_eq_of_parts_sort (h.trans
      (sort_parts_of_pairwise part5_221 [2, 2, 1] rfl (by decide)).symm)
  · right; right; right; right; right; left; exact partition_eq_of_parts_sort (h.trans
      (sort_parts_of_pairwise part5_2111 [2, 1, 1, 1] rfl (by decide)).symm)
  · right; right; right; right; right; right; exact partition_eq_of_parts_sort (h.trans
      (sort_parts_of_pairwise part5_11111 [1, 1, 1, 1, 1] rfl (by decide)).symm)

private theorem hookProd_part5_5 :
    ∏ x ∈ (YoungDiagram.ofPartition part5_5).cells,
      (YoungDiagram.ofPartition part5_5).hookLength x = 120 := by
  rw [prod_hookLength_ofPartition_eq part5_5 [5] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part5_41 :
    ∏ x ∈ (YoungDiagram.ofPartition part5_41).cells,
      (YoungDiagram.ofPartition part5_41).hookLength x = 30 := by
  rw [prod_hookLength_ofPartition_eq part5_41 [4, 1] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part5_32 :
    ∏ x ∈ (YoungDiagram.ofPartition part5_32).cells,
      (YoungDiagram.ofPartition part5_32).hookLength x = 24 := by
  rw [prod_hookLength_ofPartition_eq part5_32 [3, 2] (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part5_311 :
    ∏ x ∈ (YoungDiagram.ofPartition part5_311).cells,
      (YoungDiagram.ofPartition part5_311).hookLength x = 20 := by
  rw [prod_hookLength_ofPartition_eq part5_311 [3, 1, 1]
    (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part5_221 :
    ∏ x ∈ (YoungDiagram.ofPartition part5_221).cells,
      (YoungDiagram.ofPartition part5_221).hookLength x = 24 := by
  rw [prod_hookLength_ofPartition_eq part5_221 [2, 2, 1]
    (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part5_2111 :
    ∏ x ∈ (YoungDiagram.ofPartition part5_2111).cells,
      (YoungDiagram.ofPartition part5_2111).hookLength x = 30 := by
  rw [prod_hookLength_ofPartition_eq part5_2111 [2, 1, 1, 1]
    (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private theorem hookProd_part5_11111 :
    ∏ x ∈ (YoungDiagram.ofPartition part5_11111).cells,
      (YoungDiagram.ofPartition part5_11111).hookLength x = 120 := by
  rw [prod_hookLength_ofPartition_eq part5_11111 [1, 1, 1, 1, 1]
    (sort_parts_of_pairwise _ _ rfl (by decide))]
  decide

private noncomputable def syt5_32_1 : StandardYoungTableau (YoungDiagram.ofPartition part5_32) :=
  SYTSpec.toSYT ⟨[3, 2], rfl, by decide, ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt5_32_2 : StandardYoungTableau (YoungDiagram.ofPartition part5_32) :=
  SYTSpec.toSYT ⟨[3, 2], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (1, 1), (0, 2)],
    by decide, by decide, by decide, by decide⟩

/-- **Non-orthogonality of Young projectors at `n = 5`** (Section 2.3, Eq. (14),
`main.tex:442-446`): the two distinct standard Young tableaux `[[0, 1, 2], [3, 4]]` and
`[[0, 2, 4], [1, 3]]` of shape `(3, 2)` satisfy `P⁺(T₁) * P⁺(T₂) ≠ 0` (the coefficient of
`(1 3)(2 4)` equals `1 / 24`). -/
theorem s5_youngProjectors_not_orthogonal :
    ∃ (p : Nat.Partition 5) (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition p)),
      T₁ ≠ T₂ ∧
      youngProjectorOfCard (YoungDiagram.card_ofPartition p) T₁.toTableau *
        youngProjectorOfCard (YoungDiagram.card_ofPartition p) T₂.toTableau ≠ 0 := by
  refine ⟨part5_32, syt5_32_1, syt5_32_2,
    SYTSpec.ne_of_pos_ne _ _ 1 (by decide), ?_⟩
  intro hzero
  set τ : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 2 4
  have hcoeff : (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_32) syt5_32_1.toTableau *
      youngProjectorOfCard (YoungDiagram.card_ofPartition part5_32) syt5_32_2.toTableau).coeff τ =
      0 := by rw [hzero, MonoidAlgebra.coeff_zero]; rfl
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hcoeff
  have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_32).cells,
      ((YoungDiagram.ofPartition part5_32).hookLength x : ℚ) = 24 := by
    exact_mod_cast hookProd_part5_32
  have hterm : ∀ σ : Equiv.Perm (Fin 5),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_32) syt5_32_1.toTableau).coeff σ *
        (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_32) syt5_32_2.toTableau).coeff
          (σ⁻¹ * τ) =
        ((24 : ℚ)⁻¹ * (24 : ℚ)⁻¹) *
          ((tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)] σ *
            tableauCoeff ![(0, 0), (1, 0), (0, 1), (1, 1), (0, 2)] (σ⁻¹ * τ) : ℤ) : ℚ) := by
    intro σ
    simp only [syt5_32_1, syt5_32_2, SYTSpec.coeff_youngProjectorOfCard, hhk, Int.cast_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Int.cast_sum] at hcoeff
  have hsum_int : ∑ σ : Equiv.Perm (Fin 5),
      tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)] σ *
        tableauCoeff ![(0, 0), (1, 0), (0, 1), (1, 1), (0, 2)] (σ⁻¹ * τ) = 24 := by
    let fiber : Fin 5 → ℤ := fun i ↦ ∑ π : Equiv.Perm (Fin 4),
      tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)]
        (Equiv.Perm.decomposeFin.symm (i, π)) *
      tableauCoeff ![(0, 0), (1, 0), (0, 1), (1, 1), (0, 2)]
        ((Equiv.Perm.decomposeFin.symm (i, π))⁻¹ * τ)
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := 4)).symm, Fintype.sum_prod_type]
    change ∑ i : Fin 5, fiber i = 24
    rw [Fin.sum_univ_five]
    have v0 : fiber 0 = 5 := by decide
    have v1 : fiber 1 = 5 := by decide
    have v2 : fiber 2 = 6 := by decide
    have v3 : fiber 3 = 4 := by decide
    have v4 : fiber 4 = 4 := by decide
    omega
  rw [hsum_int] at hcoeff
  norm_num at hcoeff

private noncomputable def syt5_5_1 : StandardYoungTableau (YoungDiagram.ofPartition part5_5) :=
  SYTSpec.toSYT ⟨[5], rfl, by decide, ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt5_41_1 : StandardYoungTableau (YoungDiagram.ofPartition part5_41) :=
  SYTSpec.toSYT ⟨[4, 1], rfl, by decide, ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_41_2 : StandardYoungTableau (YoungDiagram.ofPartition part5_41) :=
  SYTSpec.toSYT ⟨[4, 1], rfl, by decide, ![(0, 0), (0, 1), (0, 2), (1, 0), (0, 3)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_41_3 : StandardYoungTableau (YoungDiagram.ofPartition part5_41) :=
  SYTSpec.toSYT ⟨[4, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (0, 2), (0, 3)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_41_4 : StandardYoungTableau (YoungDiagram.ofPartition part5_41) :=
  SYTSpec.toSYT ⟨[4, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (0, 2), (0, 3)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt5_32_3 : StandardYoungTableau (YoungDiagram.ofPartition part5_32) :=
  SYTSpec.toSYT ⟨[3, 2], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (0, 2), (1, 1)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_32_4 : StandardYoungTableau (YoungDiagram.ofPartition part5_32) :=
  SYTSpec.toSYT ⟨[3, 2], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (1, 1), (0, 2)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_32_5 : StandardYoungTableau (YoungDiagram.ofPartition part5_32) :=
  SYTSpec.toSYT ⟨[3, 2], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (0, 2), (1, 1)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt5_311_1 : StandardYoungTableau (YoungDiagram.ofPartition part5_311) :=
  SYTSpec.toSYT ⟨[3, 1, 1], rfl, by decide, ![(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_311_2 : StandardYoungTableau (YoungDiagram.ofPartition part5_311) :=
  SYTSpec.toSYT ⟨[3, 1, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (0, 2), (2, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_311_3 : StandardYoungTableau (YoungDiagram.ofPartition part5_311) :=
  SYTSpec.toSYT ⟨[3, 1, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (2, 0), (0, 2)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_311_4 : StandardYoungTableau (YoungDiagram.ofPartition part5_311) :=
  SYTSpec.toSYT ⟨[3, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (0, 2), (2, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_311_5 : StandardYoungTableau (YoungDiagram.ofPartition part5_311) :=
  SYTSpec.toSYT ⟨[3, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (2, 0), (0, 2)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_311_6 : StandardYoungTableau (YoungDiagram.ofPartition part5_311) :=
  SYTSpec.toSYT ⟨[3, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt5_221_1 : StandardYoungTableau (YoungDiagram.ofPartition part5_221) :=
  SYTSpec.toSYT ⟨[2, 2, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_221_2 : StandardYoungTableau (YoungDiagram.ofPartition part5_221) :=
  SYTSpec.toSYT ⟨[2, 2, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (2, 0), (1, 1)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_221_3 : StandardYoungTableau (YoungDiagram.ofPartition part5_221) :=
  SYTSpec.toSYT ⟨[2, 2, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_221_4 : StandardYoungTableau (YoungDiagram.ofPartition part5_221) :=
  SYTSpec.toSYT ⟨[2, 2, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_221_5 : StandardYoungTableau (YoungDiagram.ofPartition part5_221) :=
  SYTSpec.toSYT ⟨[2, 2, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt5_2111_1 :
    StandardYoungTableau (YoungDiagram.ofPartition part5_2111) :=
  SYTSpec.toSYT ⟨[2, 1, 1, 1], rfl, by decide, ![(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_2111_2 :
    StandardYoungTableau (YoungDiagram.ofPartition part5_2111) :=
  SYTSpec.toSYT ⟨[2, 1, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (0, 1), (2, 0), (3, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_2111_3 :
    StandardYoungTableau (YoungDiagram.ofPartition part5_2111) :=
  SYTSpec.toSYT ⟨[2, 1, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0), (0, 1), (3, 0)],
    by decide, by decide, by decide, by decide⟩
private noncomputable def syt5_2111_4 :
    StandardYoungTableau (YoungDiagram.ofPartition part5_2111) :=
  SYTSpec.toSYT ⟨[2, 1, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1)],
    by decide, by decide, by decide, by decide⟩

private noncomputable def syt5_11111_1 :
    StandardYoungTableau (YoungDiagram.ofPartition part5_11111) :=
  SYTSpec.toSYT ⟨[1, 1, 1, 1, 1], rfl, by decide, ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)],
    by decide, by decide, by decide, by decide⟩

/-- **Formalization note (`main.tex:431`)**: while `∑_{Λ ∈ SYT(n)} P⁺(Λ) = 1` holds for `n ≤ 4`
(see `s2_youngProjectors_sum_eq_one`, `s3_youngProjectors_sum_eq_one`, and
`s4_youngProjectors_sum_eq_one`), the sum of all 26 non-Hermitian Young projectors `P⁺(Λ)` for
`n = 5` does NOT equal `1` (its coefficient at the 4-cycle `c[1, 2, 4, 3]` equals `1 / 24 ≠ 0`). -/
theorem s5_youngProjectors_sum_ne_one : sumAllSYTProjectors 5 ≠ 1 := by
  classical
  intro h1
  set σ : Equiv.Perm (Fin 5) := c[1, 2, 4, 3]
  have hσne : σ ≠ 1 := by decide
  have hcoeff : (sumAllSYTProjectors 5).coeff σ = 0 := by
    rw [h1, coeff_one_apply]
    simp only [hσne, ↓reduceIte]
  have hnd41 : ([syt5_41_1, syt5_41_2, syt5_41_3, syt5_41_4] : List _).Nodup := by
    refine nodup_of_map_pos _ _ ?_
    simp only [List.map_cons, List.map_nil, syt5_41_1, syt5_41_2, syt5_41_3, syt5_41_4,
      SYTSpec.toSYT_map_pos]
    decide
  have hnd32 : ([syt5_32_1, syt5_32_2, syt5_32_3, syt5_32_4, syt5_32_5] : List _).Nodup := by
    refine nodup_of_map_pos _ _ ?_
    simp only [List.map_cons, List.map_nil, syt5_32_1, syt5_32_2, syt5_32_3, syt5_32_4, syt5_32_5,
      SYTSpec.toSYT_map_pos]
    decide
  have hnd311 : ([syt5_311_1, syt5_311_2, syt5_311_3, syt5_311_4, syt5_311_5, syt5_311_6] :
      List _).Nodup := by
    refine nodup_of_map_pos _ _ ?_
    simp only [List.map_cons, List.map_nil, syt5_311_1, syt5_311_2, syt5_311_3, syt5_311_4,
      syt5_311_5, syt5_311_6, SYTSpec.toSYT_map_pos]
    decide
  have hnd221 : ([syt5_221_1, syt5_221_2, syt5_221_3, syt5_221_4, syt5_221_5] : List _).Nodup := by
    refine nodup_of_map_pos _ _ ?_
    simp only [List.map_cons, List.map_nil, syt5_221_1, syt5_221_2, syt5_221_3, syt5_221_4,
      syt5_221_5, SYTSpec.toSYT_map_pos]
    decide
  have hnd2111 : ([syt5_2111_1, syt5_2111_2, syt5_2111_3, syt5_2111_4] : List _).Nodup := by
    refine nodup_of_map_pos _ _ ?_
    simp only [List.map_cons, List.map_nil, syt5_2111_1, syt5_2111_2, syt5_2111_3, syt5_2111_4,
      SYTSpec.toSYT_map_pos]
    decide
  have hu5 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part5_5))) =
      ([syt5_5_1] : List _).toFinset :=
    syt_univ_eq_toFinset part5_5 [syt5_5_1] (by simp)
      (standardCount_ofPartition_eq part5_5 1 (by rw [hookProd_part5_5]; decide)).symm
  have hu41 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part5_41))) =
      ([syt5_41_1, syt5_41_2, syt5_41_3, syt5_41_4] : List _).toFinset :=
    syt_univ_eq_toFinset part5_41 _ hnd41
      (standardCount_ofPartition_eq part5_41 4 (by rw [hookProd_part5_41]; decide)).symm
  have hu32 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part5_32))) =
      ([syt5_32_1, syt5_32_2, syt5_32_3, syt5_32_4, syt5_32_5] : List _).toFinset :=
    syt_univ_eq_toFinset part5_32 _ hnd32
      (standardCount_ofPartition_eq part5_32 5 (by rw [hookProd_part5_32]; decide)).symm
  have hu311 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part5_311))) =
      ([syt5_311_1, syt5_311_2, syt5_311_3, syt5_311_4, syt5_311_5, syt5_311_6] :
        List _).toFinset :=
    syt_univ_eq_toFinset part5_311 _ hnd311
      (standardCount_ofPartition_eq part5_311 6 (by rw [hookProd_part5_311]; decide)).symm
  have hu221 : (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part5_221))) =
      ([syt5_221_1, syt5_221_2, syt5_221_3, syt5_221_4, syt5_221_5] : List _).toFinset :=
    syt_univ_eq_toFinset part5_221 _ hnd221
      (standardCount_ofPartition_eq part5_221 5 (by rw [hookProd_part5_221]; decide)).symm
  have hu2111 :
      (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part5_2111))) =
        ([syt5_2111_1, syt5_2111_2, syt5_2111_3, syt5_2111_4] : List _).toFinset :=
    syt_univ_eq_toFinset part5_2111 _ hnd2111
      (standardCount_ofPartition_eq part5_2111 4 (by rw [hookProd_part5_2111]; decide)).symm
  have hu11111 :
      (Finset.univ : Finset (StandardYoungTableau (YoungDiagram.ofPartition part5_11111))) =
        ([syt5_11111_1] : List _).toFinset :=
    syt_univ_eq_toFinset part5_11111 [syt5_11111_1] (by simp)
      (standardCount_ofPartition_eq part5_11111 1 (by rw [hookProd_part5_11111]; decide)).symm
  have hsum_list : ∀ {p : Nat.Partition 5}
      (L : List (StandardYoungTableau (YoungDiagram.ofPartition p))), L.Nodup →
      (∑ T ∈ L.toFinset,
        (youngProjectorOfCard (YoungDiagram.card_ofPartition p) T.toTableau).coeff σ) =
        (L.map fun T ↦
          (youngProjectorOfCard (YoungDiagram.card_ofPartition p) T.toTableau).coeff σ).sum :=
    fun L hnd ↦ List.sum_toFinset _ hnd
  have h5_val : ∑ T : StandardYoungTableau (YoungDiagram.ofPartition part5_5),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_5) T.toTableau).coeff σ =
        1 / 120 := by
    rw [hu5, hsum_list _ (by simp)]
    have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_5).cells,
        ((YoungDiagram.ofPartition part5_5).hookLength x : ℚ) = 120 := by
      exact_mod_cast hookProd_part5_5
    have hc : tableauCoeff ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] σ = 1 := by decide
    simp [syt5_5_1, SYTSpec.coeff_youngProjectorOfCard, hhk, hc]
  have h41_val : ∑ T : StandardYoungTableau (YoungDiagram.ofPartition part5_41),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_41) T.toTableau).coeff σ = 0 := by
    rw [hu41, hsum_list _ hnd41]
    have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_41).cells,
        ((YoungDiagram.ofPartition part5_41).hookLength x : ℚ) = 30 := by
      exact_mod_cast hookProd_part5_41
    have c1 : tableauCoeff ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)] σ = 0 := by decide
    have c2 : tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0), (0, 3)] σ = 0 := by decide
    have c3 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (0, 2), (0, 3)] σ = 0 := by decide
    have c4 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (0, 2), (0, 3)] σ = 0 := by decide
    simp [syt5_41_1, syt5_41_2, syt5_41_3, syt5_41_4, SYTSpec.coeff_youngProjectorOfCard,
      hhk, c1, c2, c3, c4]
  have h32_val : ∑ T : StandardYoungTableau (YoungDiagram.ofPartition part5_32),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_32) T.toTableau).coeff σ =
        -(1 / 24) := by
    rw [hu32, hsum_list _ hnd32]
    have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_32).cells,
        ((YoungDiagram.ofPartition part5_32).hookLength x : ℚ) = 24 := by
      exact_mod_cast hookProd_part5_32
    have c1 : tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)] σ = 0 := by decide
    have c2 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (1, 1), (0, 2)] σ = 0 := by decide
    have c3 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (0, 2), (1, 1)] σ = -1 := by decide
    have c4 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (1, 1), (0, 2)] σ = 0 := by decide
    have c5 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (0, 2), (1, 1)] σ = 0 := by decide
    simp [syt5_32_1, syt5_32_2, syt5_32_3, syt5_32_4, syt5_32_5,
      SYTSpec.coeff_youngProjectorOfCard, hhk, c1, c2, c3, c4, c5]
  have h311_val : ∑ T : StandardYoungTableau (YoungDiagram.ofPartition part5_311),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_311) T.toTableau).coeff σ = 0 := by
    rw [hu311, hsum_list _ hnd311]
    have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_311).cells,
        ((YoungDiagram.ofPartition part5_311).hookLength x : ℚ) = 20 := by
      exact_mod_cast hookProd_part5_311
    have c1 : tableauCoeff ![(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)] σ = 0 := by decide
    have c2 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (0, 2), (2, 0)] σ = 0 := by decide
    have c3 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (2, 0), (0, 2)] σ = 0 := by decide
    have c4 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (0, 2), (2, 0)] σ = 0 := by decide
    have c5 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (2, 0), (0, 2)] σ = 0 := by decide
    have c6 : tableauCoeff ![(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)] σ = 0 := by decide
    simp [syt5_311_1, syt5_311_2, syt5_311_3, syt5_311_4, syt5_311_5, syt5_311_6,
      SYTSpec.coeff_youngProjectorOfCard, hhk, c1, c2, c3, c4, c5, c6]
  have h221_val : ∑ T : StandardYoungTableau (YoungDiagram.ofPartition part5_221),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_221) T.toTableau).coeff σ =
        2 / 24 := by
    rw [hu221, hsum_list _ hnd221]
    have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_221).cells,
        ((YoungDiagram.ofPartition part5_221).hookLength x : ℚ) = 24 := by
      exact_mod_cast hookProd_part5_221
    have c1 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)] σ = 1 := by decide
    have c2 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (2, 0), (1, 1)] σ = 0 := by decide
    have c3 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)] σ = 0 := by decide
    have c4 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)] σ = 0 := by decide
    have c5 : tableauCoeff ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)] σ = 1 := by decide
    simp [syt5_221_1, syt5_221_2, syt5_221_3, syt5_221_4, syt5_221_5,
      SYTSpec.coeff_youngProjectorOfCard, hhk, c1, c2, c3, c4, c5]
    norm_num
  have h2111_val : ∑ T : StandardYoungTableau (YoungDiagram.ofPartition part5_2111),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_2111) T.toTableau).coeff σ =
        0 := by
    rw [hu2111, hsum_list _ hnd2111]
    have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_2111).cells,
        ((YoungDiagram.ofPartition part5_2111).hookLength x : ℚ) = 30 := by
      exact_mod_cast hookProd_part5_2111
    have c1 : tableauCoeff ![(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)] σ = 0 := by decide
    have c2 : tableauCoeff ![(0, 0), (1, 0), (0, 1), (2, 0), (3, 0)] σ = 0 := by decide
    have c3 : tableauCoeff ![(0, 0), (1, 0), (2, 0), (0, 1), (3, 0)] σ = 0 := by decide
    have c4 : tableauCoeff ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1)] σ = 0 := by decide
    simp [syt5_2111_1, syt5_2111_2, syt5_2111_3, syt5_2111_4,
      SYTSpec.coeff_youngProjectorOfCard, hhk, c1, c2, c3, c4]
  have h11111_val : ∑ T : StandardYoungTableau (YoungDiagram.ofPartition part5_11111),
      (youngProjectorOfCard (YoungDiagram.card_ofPartition part5_11111) T.toTableau).coeff σ =
        -(1 / 120) := by
    rw [hu11111, hsum_list _ (by simp)]
    have hhk : ∏ x ∈ (YoungDiagram.ofPartition part5_11111).cells,
        ((YoungDiagram.ofPartition part5_11111).hookLength x : ℚ) = 120 := by
      exact_mod_cast hookProd_part5_11111
    have hc : tableauCoeff ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] σ = -1 := by decide
    simp [syt5_11111_1, SYTSpec.coeff_youngProjectorOfCard, hhk, hc]
  have hndp : ([part5_5, part5_41, part5_32, part5_311, part5_221, part5_2111, part5_11111] :
      List _).Nodup := by
    refine List.Nodup.of_map (fun p : Nat.Partition 5 ↦ p.parts.sort (· ≥ ·)) ?_
    simp only [List.map_cons, List.map_nil,
      sort_parts_of_pairwise part5_5 [5] rfl (by decide),
      sort_parts_of_pairwise part5_41 [4, 1] rfl (by decide),
      sort_parts_of_pairwise part5_32 [3, 2] rfl (by decide),
      sort_parts_of_pairwise part5_311 [3, 1, 1] rfl (by decide),
      sort_parts_of_pairwise part5_221 [2, 2, 1] rfl (by decide),
      sort_parts_of_pairwise part5_2111 [2, 1, 1, 1] rfl (by decide),
      sort_parts_of_pairwise part5_11111 [1, 1, 1, 1, 1] rfl (by decide)]
    decide
  have hup5 : (Finset.univ : Finset (Nat.Partition 5)) =
      ([part5_5, part5_41, part5_32, part5_311, part5_221, part5_2111, part5_11111] :
        List _).toFinset := by
    rw [univ_partition_5]
    ext p; simp
  rw [sumAllSYTProjectors_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
  rw [hup5, List.sum_toFinset _ hndp] at hcoeff
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h5_val, h41_val, h32_val, h311_val, h221_val, h2111_val, h11111_val] at hcoeff
  norm_num at hcoeff

end Papers.arxiv_2208_11946
