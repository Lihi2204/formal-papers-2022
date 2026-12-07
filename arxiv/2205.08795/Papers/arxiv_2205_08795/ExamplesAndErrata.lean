module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, "Degenerations and order of
   graphs realized by finite abelian groups", arXiv:2205.08795 (v2),
   https://arxiv.org/abs/2205.08795. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08795.PrimeFamilyPoset

import Mathlib.Data.Fintype.Order

/-!
# Concrete Examples, Standing-Hypothesis Non-Vacuity, and Errata Refutations

Concrete computations (Example 5, Figure 1--5, $\mathbb{Z}/2^3\mathbb{Z}$,
$\mathbb{Z}/2^4\mathbb{Z}$, $\mathbb{Z}/3^2\mathbb{Z}$, $\mathbb{Z}/5^2\mathbb{Z}$), literal
disproofs of Section 3 and Section 4 errata (`\label{prp1}`, degeneration vs.
`SubgraphLE`, non-lattice structure of `PrimeFamilyGraphPosetWithBot`, fixed-order slice
non-containment, rank generating function, and saturated chain counts), and unconditional
standing-hypothesis non-vacuity witnesses for Rameez Raja, *"Degenerations and order of graphs
realized by finite abelian groups"* (`Degenerations.tex`, `arXiv:2205.08795v2`), under standard
Lean axioms inside `namespace Papers.arxiv_2205_08795`.
-/

public section

namespace Papers.arxiv_2205_08795

open scoped Papers.arxiv_2205_08795 BigOperators Polynomial

/-! ### Private Degree-Diagram & Orbit-Valuation Helpers -/

section Helpers

private theorem rowLens_eq_of_forall_rowLen {μ : YoungDiagram} {L : List ℕ}
    (hpos : ∀ x ∈ L, 0 < x) (hsorted : L.SortedGE) (h : ∀ i : ℕ, μ.rowLen i = L.getD i 0) :
    μ.rowLens = L := by
  have heq : μ = YoungDiagram.ofRowLens L hsorted := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h i, YoungDiagram.mem_cells,
      YoungDiagram.mem_ofRowLens]
    by_cases hi : i < L.length
    · dsimp only; rw [List.getD_eq_getElem _ _ hi]; simp [hi]
    · dsimp only; rw [List.getD_eq_default _ 0 (not_lt.mp hi)]; simp [hi]
  rw [heq, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

private theorem degree_zmod_eq_ite {p k : ℕ} [NeZero p] (hp : p.Prime) (x : ZMod (p ^ k)) :
    (groupAnnihilatorGraph (ZMod (p ^ k))).degree x =
      if 2 * cyclicOrbitExp p k x < k then p ^ cyclicOrbitExp p k x
      else p ^ cyclicOrbitExp p k x - 1 := by
  split_ifs with hlt
  · exact degree_groupAnnihilatorGraph_of_lt hp (mem_cyclicOrbit_cyclicOrbitExp hp x) hlt
  · exact degree_groupAnnihilatorGraph_of_ge hp (mem_cyclicOrbit_cyclicOrbitExp hp x)
      (cyclicOrbitExp_le hp x) (Nat.le_of_not_lt hlt)

private noncomputable def finPowEquivOrbitExpGe {p k m : ℕ} (hp : p.Prime) (hm : m ≤ k) :
    Fin (p ^ (k - m)) ≃ { y : ZMod (p ^ k) // m ≤ cyclicOrbitExp p k y } := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hlt : ∀ c : Fin (p ^ (k - m)), c.val * p ^ m < p ^ k := fun c ↦
    (Nat.mul_lt_mul_of_pos_right c.isLt (Nat.pow_pos hp.pos)).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel hm])
  have hmem : ∀ c : Fin (p ^ (k - m)),
      m ≤ cyclicOrbitExp p k ((c.val * p ^ m : ℕ) : ZMod (p ^ k)) := fun c ↦ by
    by_cases hc : ((c.val * p ^ m : ℕ) : ZMod (p ^ k)) = 0
    · rw [hc, cyclicOrbitExp_zero]; exact hm
    · rw [cyclicOrbitExp_def, ite_eq_right hc, ZMod.val_natCast_of_lt (hlt c), Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one
        (fun h0 ↦ hc (by rw [h0, Nat.cast_zero]))).mp (dvd_mul_left _ _)
  refine Equiv.ofBijective (fun c ↦ ⟨((c.val * p ^ m : ℕ) : ZMod (p ^ k)), hmem c⟩) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    have hval := congrArg (fun z : { y : ZMod (p ^ k) // _ } ↦ z.1.val) h
    simp only [ZMod.val_natCast_of_lt (hlt c₁), ZMod.val_natCast_of_lt (hlt c₂)] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hval)
  · rintro ⟨y, hy⟩
    by_cases hy0 : y = 0
    · exact ⟨⟨0, Nat.pow_pos hp.pos⟩, Subtype.ext (by simp [hy0])⟩
    · have hval0 : y.val ≠ 0 := (ZMod.val_eq_zero y).not.mpr hy0
      rw [cyclicOrbitExp_def, ite_eq_right hy0, Nat.padicValNat_def] at hy
      obtain ⟨q, hq⟩ := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hval0).mpr hy
      have hq_lt : q < p ^ (k - m) := by
        by_contra! hge
        exact (Nat.not_le_of_lt (ZMod.val_lt y))
          (calc p ^ k = p ^ m * p ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
            _ ≤ p ^ m * q := Nat.mul_le_mul_left _ hge
            _ = y.val := hq.symm)
      exact ⟨⟨q, hq_lt⟩, Subtype.ext (by simp only [mul_comm q, ← hq, ZMod.natCast_zmod_val])⟩

private theorem card_filter_orbitExp_ge {p k m : ℕ} [NeZero p] (hp : p.Prime) (hm : m ≤ k) :
    (Finset.univ.filter fun y : ZMod (p ^ k) ↦ m ≤ cyclicOrbitExp p k y).card = p ^ (k - m) := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (finPowEquivOrbitExpGe hp hm), Fintype.card_fin]

private theorem rowLen_transpose_eq_of_filter_orbitExp {p k j m : ℕ} [NeZero p] (hp : p.Prime)
    (hm : m ≤ k)
    (hiff : ∀ v : ZMod (p ^ k),
      j + 1 ≤ (groupAnnihilatorGraph (ZMod (p ^ k))).degree v ↔ m ≤ cyclicOrbitExp p k v) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.rowLen j = p ^ (k - m) := by
  rw [YoungDiagram.rowLen_transpose, colLen_degreeDiagram,
    show (Finset.univ.filter fun v : ZMod (p ^ k) ↦
        j + 1 ≤ (groupAnnihilatorGraph (ZMod (p ^ k))).degree v) =
        Finset.univ.filter fun v : ZMod (p ^ k) ↦ m ≤ cyclicOrbitExp p k v by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff v],
    card_filter_orbitExp_ge hp hm]

private theorem rowLen_transpose_eq_zero_of_forall_lt {p k j : ℕ} [NeZero p]
    (hlt : ∀ v : ZMod (p ^ k), (groupAnnihilatorGraph (ZMod (p ^ k))).degree v < j + 1) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.rowLen j = 0 := by
  rw [YoungDiagram.rowLen_transpose, colLen_degreeDiagram, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro v _; exact Nat.not_le.mpr (hlt v)

private theorem rowLen_transpose_star {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hstar : k = 1 ∨ (p = 2 ∧ k = 2)) (j : ℕ) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.rowLen j =
      if j = 0 then p ^ k else if j < p ^ k - 1 then 1 else 0 := by
  have hdeg : ∀ v : ZMod (p ^ k),
      (groupAnnihilatorGraph (ZMod (p ^ k))).degree v =
        if cyclicOrbitExp p k v = k then p ^ k - 1 else 1 := fun v ↦ by
    rw [degree_zmod_eq_ite hp v]
    have hle := cyclicOrbitExp_le hp v
    rcases hstar with rfl | ⟨rfl, rfl⟩
    · have : cyclicOrbitExp p 1 v = 0 ∨ cyclicOrbitExp p 1 v = 1 := by omega
      rcases this with h | h <;> simp [h]
    · have : cyclicOrbitExp 2 2 v = 0 ∨ cyclicOrbitExp 2 2 v = 1 ∨
        cyclicOrbitExp 2 2 v = 2 := by omega
      rcases this with h | h | h <;> simp [h]
  have hpk2 : 2 ≤ p ^ k := by
    rcases hstar with rfl | ⟨rfl, rfl⟩
    · simpa using hp.two_le
    · decide
  split_ifs with hj0 hjlt
  · subst hj0
    exact rowLen_transpose_eq_of_filter_orbitExp hp (Nat.zero_le k) fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega
  · have h1 : p ^ (k - k) = 1 := by simp
    rw [← h1]
    exact rowLen_transpose_eq_of_filter_orbitExp hp le_rfl fun v ↦ by
      have hle := cyclicOrbitExp_le hp v; rw [hdeg v]; split_ifs <;> omega
  · exact rowLen_transpose_eq_zero_of_forall_lt fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega

private theorem rowLen_transpose_zmod_sq {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (j : ℕ) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ 2)))).transpose.rowLen j =
      if j = 0 then p ^ 2 else if j < p - 1 then p else if j < p ^ 2 - 1 then 1 else 0 := by
  have hdeg : ∀ v : ZMod (p ^ 2),
      (groupAnnihilatorGraph (ZMod (p ^ 2))).degree v =
        if cyclicOrbitExp p 2 v = 0 then 1
        else if cyclicOrbitExp p 2 v = 1 then p - 1
        else p ^ 2 - 1 := fun v ↦ by
    rw [degree_zmod_eq_ite hp v]
    have hle := cyclicOrbitExp_le hp v
    have : cyclicOrbitExp p 2 v = 0 ∨ cyclicOrbitExp p 2 v = 1 ∨
        cyclicOrbitExp p 2 v = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have hp2 : p < p ^ 2 := by nlinarith
  split_ifs with hj0 hjp hjp2
  · subst hj0
    exact rowLen_transpose_eq_of_filter_orbitExp hp (by omega : 0 ≤ 2) fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega
  · simpa using rowLen_transpose_eq_of_filter_orbitExp hp (by omega : 1 ≤ 2) fun v ↦ by
      have hle := cyclicOrbitExp_le hp v; rw [hdeg v]; split_ifs <;> omega
  · have : p ^ (2 - 2) = 1 := by simp
    rw [← this]
    exact rowLen_transpose_eq_of_filter_orbitExp hp le_rfl fun v ↦ by
      have hle := cyclicOrbitExp_le hp v; rw [hdeg v]; split_ifs <;> omega
  · exact rowLen_transpose_eq_zero_of_forall_lt fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega

private theorem rowLen_transpose_zmod8 (j : ℕ) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 3)))).transpose.rowLen j =
      if j = 0 then 8 else if j = 1 then 4 else if j = 2 then 2
      else if j < 7 then 1 else 0 := by
  have hdeg : ∀ v : ZMod (2 ^ 3),
      (groupAnnihilatorGraph (ZMod (2 ^ 3))).degree v =
        if cyclicOrbitExp 2 3 v = 0 then 1
        else if cyclicOrbitExp 2 3 v = 1 then 2
        else if cyclicOrbitExp 2 3 v = 2 then 3
        else 7 := fun v ↦ by
    rw [degree_zmod_eq_ite Nat.prime_two v]
    have hle := cyclicOrbitExp_le Nat.prime_two v
    have : cyclicOrbitExp 2 3 v = 0 ∨ cyclicOrbitExp 2 3 v = 1 ∨
        cyclicOrbitExp 2 3 v = 2 ∨ cyclicOrbitExp 2 3 v = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  split_ifs with hj0 hj1 hj2 hj7
  · subst hj0
    exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 0 ≤ 3) fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega
  · subst hj1
    exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 1 ≤ 3) fun v ↦ by
      have hle := cyclicOrbitExp_le Nat.prime_two v; rw [hdeg v]; split_ifs <;> omega
  · subst hj2
    exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 2 ≤ 3) fun v ↦ by
      have hle := cyclicOrbitExp_le Nat.prime_two v; rw [hdeg v]; split_ifs <;> omega
  · exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 3 ≤ 3) fun v ↦ by
      have hle := cyclicOrbitExp_le Nat.prime_two v; rw [hdeg v]; split_ifs <;> omega
  · exact rowLen_transpose_eq_zero_of_forall_lt fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega

private theorem rowLen_transpose_zmod16 (j : ℕ) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 4)))).transpose.rowLen j =
      if j = 0 then 16 else if j = 1 then 8 else if j = 2 then 4
      else if j < 7 then 2 else if j < 15 then 1 else 0 := by
  have hdeg : ∀ v : ZMod (2 ^ 4),
      (groupAnnihilatorGraph (ZMod (2 ^ 4))).degree v =
        if cyclicOrbitExp 2 4 v = 0 then 1
        else if cyclicOrbitExp 2 4 v = 1 then 2
        else if cyclicOrbitExp 2 4 v = 2 then 3
        else if cyclicOrbitExp 2 4 v = 3 then 7
        else 15 := fun v ↦ by
    rw [degree_zmod_eq_ite Nat.prime_two v]
    have hle := cyclicOrbitExp_le Nat.prime_two v
    have : cyclicOrbitExp 2 4 v = 0 ∨ cyclicOrbitExp 2 4 v = 1 ∨
        cyclicOrbitExp 2 4 v = 2 ∨ cyclicOrbitExp 2 4 v = 3 ∨
        cyclicOrbitExp 2 4 v = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [h]
  split_ifs with hj0 hj1 hj2 hj7 hj15
  · subst hj0
    exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 0 ≤ 4) fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega
  · subst hj1
    exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 1 ≤ 4) fun v ↦ by
      have hle := cyclicOrbitExp_le Nat.prime_two v; rw [hdeg v]; split_ifs <;> omega
  · subst hj2
    exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 2 ≤ 4) fun v ↦ by
      have hle := cyclicOrbitExp_le Nat.prime_two v; rw [hdeg v]; split_ifs <;> omega
  · exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 3 ≤ 4) fun v ↦ by
      have hle := cyclicOrbitExp_le Nat.prime_two v; rw [hdeg v]; split_ifs <;> omega
  · exact rowLen_transpose_eq_of_filter_orbitExp Nat.prime_two (by omega : 4 ≤ 4) fun v ↦ by
      have hle := cyclicOrbitExp_le Nat.prime_two v; rw [hdeg v]; split_ifs <;> omega
  · exact rowLen_transpose_eq_zero_of_forall_lt fun v ↦ by
      rw [hdeg v]; split_ifs <;> omega

private theorem rowLen_of_transpose_rowLen {μ : YoungDiagram} {L : List ℕ}
    (hpos : ∀ x ∈ L, 0 < x) (hsorted : L.SortedGE)
    (h : ∀ j : ℕ, μ.transpose.rowLen j = L.getD j 0) :
    μ.transpose.rowLens = L :=
  rowLens_eq_of_forall_rowLen hpos hsorted h

private theorem rowLens_of_transpose_rowLens {μ : YoungDiagram} {L T : List ℕ}
    (hT : μ.transpose.rowLens = T) (hpos : ∀ x ∈ L, 0 < x) (hsorted : L.SortedGE)
    (hcol : ∀ i : ℕ, (T.filter (fun x ↦ i < x)).length = L.getD i 0) :
    μ.rowLens = L := by
  refine rowLens_eq_of_forall_rowLen hpos hsorted fun i ↦ ?_
  rw [← YoungDiagram.colLen_transpose, ← hcol i]
  have hcol_eq : μ.transpose.colLen i = (μ.transpose.rowLens.filter (fun x ↦ i < x)).length := by
    have hlt : ∀ j : ℕ, (j, i) ∈ μ.transpose ↔ j < μ.transpose.rowLens.length ∧
        i < μ.transpose.rowLens.getD j 0 := fun j ↦ by
      rw [YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.getD_rowLens]
      constructor
      · intro hi
        refine ⟨?_, hi⟩
        by_contra hge
        rw [List.getD_eq_default _ 0 (not_lt.mp hge)] at hi; omega
      · exact And.right
    have hcard : μ.transpose.colLen i =
        (Finset.range μ.transpose.rowLens.length |>.filter
          fun j ↦ i < μ.transpose.rowLens.getD j 0).card := by
      have : (Finset.range μ.transpose.rowLens.length |>.filter
          fun j ↦ i < μ.transpose.rowLens.getD j 0) = Finset.range (μ.transpose.colLen i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen, hlt]
      rw [this, Finset.card_range]
    rw [hcard]
    have hlen : ∀ (M : List ℕ), (Finset.range M.length |>.filter fun j ↦ i < M.getD j 0).card =
        (M.filter fun x ↦ decide (i < x)).length := by
      intro M; induction M with
      | nil => simp
      | cons a tl ih =>
        rw [List.length_cons, List.filter_cons, Finset.range_eq_Ico]
        have hsplit : (Finset.Ico 0 (tl.length + 1)).filter
            (fun j ↦ i < (a :: tl).getD j 0) =
            (if i < a then {0} else ∅) ∪
              ((Finset.range tl.length).filter (fun j ↦ i < tl.getD j 0)).image Nat.succ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, true_and,
            Finset.mem_union, Finset.mem_image, Finset.mem_range]
          cases j with
          | zero => split_ifs with ha <;> simp [ha]
          | succ k => split_ifs with ha <;> simp
        rw [hsplit, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ Nat.succ_injective, ih]
        · by_cases ha : i < a
          · simp [ha, add_comm]
          · simp [ha]
        · rw [Finset.disjoint_left]; intro j hj₁ hj₂
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj₂
          split_ifs at hj₁ <;> simp at hj₁
    simpa only [decide_eq_true_eq] using hlen μ.transpose.rowLens
  rw [hcol_eq, hT]

private theorem diagramTrace_eq_of_rowLen {μ : YoungDiagram} {t : ℕ}
    (h1 : ∀ i < t, i < μ.rowLen i) (h2 : μ.rowLen t ≤ t) : diagramTrace μ = t := by
  have hle : diagramTrace μ ≤ t := by
    by_contra! hgt
    have := lt_diagramTrace_iff_lt_rowLen.mp hgt; omega
  have hge : t ≤ diagramTrace μ := by
    by_contra! hlt
    have := lt_diagramTrace_iff_lt_rowLen.not.mp (not_lt.mpr (le_refl (diagramTrace μ)))
    exact this (h1 (diagramTrace μ) hlt)
  omega

private theorem mem_cyclicOrbit_two_four_iff {i : ℕ} {x : ZMod (2 ^ 4)} :
    x ∈ cyclicOrbit 2 4 i ↔ ∃ a : Fin 16, Nat.Coprime a.val 16 ∧
      (2 ^ i : ZMod (2 ^ 4)) * (a.val : ZMod (2 ^ 4)) = x := by
  rw [mem_cyclicOrbit_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨(u : ZMod (2 ^ 4)).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, by
      simp only [ZMod.natCast_zmod_val, Nat.cast_ofNat]⟩
  · rintro ⟨a, hcop, rfl⟩
    exact ⟨ZMod.unitOfCoprime a.val hcop, by
      simp only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]⟩

private theorem prime_pow_le_four_cases {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hle : p ^ k ≤ 4) :
    (p = 2 ∧ k = 1) ∨ (p = 3 ∧ k = 1) ∨ (p = 2 ∧ k = 2) := by
  have hp2 := hp.two_le
  have hp4 : p ≤ 4 := le_trans (by simpa using Nat.pow_le_pow_right hp.pos hk) hle
  have hk2 : k ≤ 2 := by
    by_contra! hgt
    have : 8 ≤ p ^ k := (by decide : 8 = 2 ^ 3).le.trans
      ((Nat.pow_le_pow_left hp2 3).trans (Nat.pow_le_pow_right hp.pos hgt))
    omega
  interval_cases p <;> interval_cases k
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · norm_num at hle
  · exfalso; exact absurd hp (by decide)
  · exfalso; exact absurd hp (by decide)

private theorem prime_pow_lt_eight_cases {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hlt : p ^ k < 8) :
    k = 1 ∨ (p = 2 ∧ k = 2) := by
  have hp2 := hp.two_le
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact Or.inl rfl
  · right
    have hk_le : k ≤ 2 := by
      by_contra! hgt
      have : 8 ≤ p ^ k := (by decide : 8 = 2 ^ 3).le.trans
        ((Nat.pow_le_pow_left hp2 3).trans (Nat.pow_le_pow_right hp.pos hgt))
      omega
    have hk_eq : k = 2 := by omega
    subst hk_eq
    have hp_eq : p = 2 := by
      by_contra hne
      have : 3 ≤ p := by omega
      have : 9 ≤ p ^ 2 := by nlinarith
      omega
    exact ⟨hp_eq, rfl⟩

private theorem prime_pow_between_nine_sixteen {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hlo : 9 ≤ p ^ k) (hhi : p ^ k ≤ 16) :
    (p = 3 ∧ k = 2) ∨ (p = 11 ∧ k = 1) ∨ (p = 13 ∧ k = 1) ∨ (p = 2 ∧ k = 4) := by
  have hp2 := hp.two_le
  have hp16 : p ≤ 16 := le_trans (by simpa using Nat.pow_le_pow_right hp.pos hk) hhi
  have hk4 : k ≤ 4 := by
    by_contra! hgt
    have : 32 ≤ p ^ k := (by decide : 32 = 2 ^ 5).le.trans
      ((Nat.pow_le_pow_left hp2 5).trans (Nat.pow_le_pow_right hp.pos hgt))
    omega
  interval_cases p <;> interval_cases k <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | exact absurd hp (by decide)
    | (norm_num at hlo; contradiction)
    | (norm_num at hhi; contradiction)

private theorem eq_and_eq_of_prime_pow_eq {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hk₁ : 1 ≤ k₁) (h : p₁ ^ k₁ = p₂ ^ k₂) : p₁ = p₂ ∧ k₁ = k₂ := by
  have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp
    (hp₁.dvd_of_dvd_pow (h ▸ dvd_pow_self p₁ (by omega)))
  subst hp_eq; exact ⟨rfl, Nat.pow_right_injective hp₁.two_le h⟩

end Helpers

/-! ### Part 1: Concrete Paper Examples -/

section ConcreteExamples

/-- Example 5 (`Degenerations.tex:253`, Fig 1): `cyclicOrbit 2 4 0` has cardinality `8`. -/
theorem cyclicOrbit_two_four_zero_ncard : (cyclicOrbit 2 4 0).ncard = 8 := by
  rw [← Nat.card_coe_set_eq, card_cyclicOrbit Nat.prime_two (by decide : 0 < 4)]
  decide

/-- Example 5 (`Degenerations.tex:253` vs Fig 1): `9 ∈ cyclicOrbit 2 4 0` (the prose lists only
`{1, 3, 5, 7}` while Fig 1 shows all 8 odd residues modulo 16). -/
theorem nine_mem_cyclicOrbit_two_four_zero : (9 : ZMod (2 ^ 4)) ∈ cyclicOrbit 2 4 0 :=
  mem_cyclicOrbit_iff.mpr ⟨ZMod.unitOfCoprime 9 (by decide), by decide⟩

/-- Example 5 (`Degenerations.tex:253`): `cyclicOrbit 2 4 1 = {2, 6, 10, 14}`. -/
theorem cyclicOrbit_two_four_one_eq :
    cyclicOrbit 2 4 1 = {(2 : ZMod (2 ^ 4)), 6, 10, 14} := by
  ext x; rw [mem_cyclicOrbit_two_four_iff]
  revert x; decide +kernel

/-- Example 5 (`Degenerations.tex:253`): `cyclicOrbit 2 4 2 = {4, 12}`. -/
theorem cyclicOrbit_two_four_two_eq :
    cyclicOrbit 2 4 2 = {(4 : ZMod (2 ^ 4)), 12} := by
  ext x; rw [mem_cyclicOrbit_two_four_iff]
  revert x; decide +kernel

/-- Example 5 (`Degenerations.tex:253`): `cyclicOrbit 2 4 3 = {8}`. -/
theorem cyclicOrbit_two_four_three_eq :
    cyclicOrbit 2 4 3 = {(8 : ZMod (2 ^ 4))} := by
  ext x; rw [mem_cyclicOrbit_two_four_iff]
  revert x; decide +kernel

/-- Example 5 (`Degenerations.tex:253`): `cyclicOrbit 2 4 4 = {0}`. -/
theorem cyclicOrbit_two_four_four_eq :
    cyclicOrbit 2 4 4 = {(0 : ZMod (2 ^ 4))} :=
  cyclicOrbit_self 2 4

/-- Section 4 (`Degenerations.tex:486-488`, Fig 3): conjugate degree partition of `Γ(ℤ/2^4ℤ)`. -/
theorem rowLens_transpose_degreeDiagram_zmod16 :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 4)))).transpose.rowLens =
      [16, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] := by
  refine rowLen_of_transpose_rowLen (by decide) (by decide) fun j ↦ ?_
  rw [rowLen_transpose_zmod16 j]
  rcases lt_or_ge j 15 with hj | hj
  · interval_cases j <;> rfl
  · rw [List.getD_eq_default _ 0 hj]; split_ifs <;> omega

/-- Section 4 (`Degenerations.tex:480-483`, Fig 3): degree partition of `Γ(ℤ/2^4ℤ)`. -/
theorem rowLens_degreeDiagram_zmod16 :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 4)))).rowLens =
      [15, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] := by
  refine rowLens_of_transpose_rowLens rowLens_transpose_degreeDiagram_zmod16
    (by decide) (by decide) fun i ↦ ?_
  rcases lt_or_ge i 16 with hi | hi
  · interval_cases i <;> decide
  · rw [List.getD_eq_default _ 0 hi, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp only [decide_eq_true_eq, not_lt]
    have : x ≤ 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    omega

/-- Section 4 (`Degenerations.tex:490`, Fig 3): trace of `Y(σ*)` for `Γ(ℤ/2^4ℤ)` equals `3`. -/
theorem diagramTrace_transpose_degreeDiagram_zmod16 :
    diagramTrace (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 4)))).transpose = 3 := by
  refine diagramTrace_eq_of_rowLen (fun i hi ↦ ?_) ?_
  · rw [rowLen_transpose_zmod16 i]; interval_cases i <;> decide
  · rw [rowLen_transpose_zmod16 3]; decide

/-- Figure 2 (`Degenerations.tex:395-403`): `Γ(ℤ/2^3ℤ)` embeds as a subgraph of `Γ(ℤ/2^5ℤ)`. -/
theorem subgraphLE_zmod8_zmod32 :
    SubgraphLE (groupAnnihilatorGraph (ZMod (2 ^ 3)))
      (groupAnnihilatorGraph (ZMod (2 ^ 5))) := by
  let τ : ZMod (2 ^ 3) →+ ZMod (2 ^ 5) :=
    ZMod.lift (2 ^ 3) ⟨zmultiplesHom (ZMod (2 ^ 5)) (2 ^ 2 : ZMod (2 ^ 5)), by decide⟩
  have hτ1 : τ 1 = (2 ^ 2 : ZMod (2 ^ 5)) := by
    rw [show (1 : ZMod (2 ^ 3)) = ((1 : ℤ) : ZMod (2 ^ 3)) by simp, ZMod.lift_coe]; simp
  have hinj : Function.Injective τ :=
    (injective_addMonoidHom_zmod_prime_pow_iff Nat.prime_two τ).mpr
      ⟨by decide, mem_cyclicOrbit_iff.mpr ⟨1, by simpa using hτ1⟩⟩
  exact subgraphLE_iff.mpr
    ⟨⟨τ, hinj⟩, (groupAnnihilatorGraph_hom_of_addMonoidHom_iff Nat.prime_two τ).mpr hinj⟩

/-- Figure 2 (`Degenerations.tex:395-403`): `Γ(ℤ/2^3ℤ)` degenerates to `Γ(ℤ/2^5ℤ)`. -/
theorem graphDegeneratesTo_zmod8_zmod32 :
    GraphDegeneratesTo (groupAnnihilatorGraph (ZMod (2 ^ 3)))
      (groupAnnihilatorGraph (ZMod (2 ^ 5))) :=
  subgraphLE_zmod8_zmod32.graphDegeneratesTo

/-- Section 4 (`Degenerations.tex:525`, Fig 4): conjugate degree partition of `Γ(ℤ/2^3ℤ)`. -/
theorem rowLens_transpose_degreeDiagram_zmod8 :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 3)))).transpose.rowLens =
      [8, 4, 2, 1, 1, 1, 1] := by
  refine rowLen_of_transpose_rowLen (by decide) (by decide) fun j ↦ ?_
  rw [rowLen_transpose_zmod8 j]
  rcases lt_or_ge j 7 with hj | hj
  · interval_cases j <;> rfl
  · rw [List.getD_eq_default _ 0 hj]; split_ifs <;> omega

/-- Section 4 (`Degenerations.tex:520`, Fig 4): degree partition of `Γ(ℤ/2^3ℤ)`. -/
theorem rowLens_degreeDiagram_zmod8 :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 3)))).rowLens =
      [7, 3, 2, 2, 1, 1, 1, 1] := by
  refine rowLens_of_transpose_rowLens rowLens_transpose_degreeDiagram_zmod8
    (by decide) (by decide) fun i ↦ ?_
  rcases lt_or_ge i 8 with hi | hi
  · interval_cases i <;> decide
  · rw [List.getD_eq_default _ 0 hi, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp only [decide_eq_true_eq, not_lt]
    have : x ≤ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    omega

/-- Section 4 (`Degenerations.tex:522`, Fig 4): conjugate degree partition of `Γ(ℤ/3^2ℤ)` is
`[9, 3, 1, 1, 1, 1, 1, 1]`. -/
theorem rowLens_transpose_degreeDiagram_zmod9 :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (3 ^ 2)))).transpose.rowLens =
      [9, 3, 1, 1, 1, 1, 1, 1] := by
  refine rowLen_of_transpose_rowLen (by decide) (by decide) fun j ↦ ?_
  rw [rowLen_transpose_zmod_sq Nat.prime_three le_rfl j]
  rcases lt_or_ge j 8 with hj | hj
  · interval_cases j <;> decide
  · rw [List.getD_eq_default _ 0 hj]; split_ifs <;> omega

/-- Section 4 (`Degenerations.tex:522`, Fig 4): degree partition of `Γ(ℤ/3^2ℤ)`. -/
theorem rowLens_degreeDiagram_zmod9 :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (3 ^ 2)))).rowLens =
      [8, 2, 2, 1, 1, 1, 1, 1, 1] := by
  refine rowLens_of_transpose_rowLens rowLens_transpose_degreeDiagram_zmod9
    (by decide) (by decide) fun i ↦ ?_
  rcases lt_or_ge i 9 with hi | hi
  · interval_cases i <;> decide
  · rw [List.getD_eq_default _ 0 hi, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp only [decide_eq_true_eq, not_lt]
    have : x ≤ 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    omega

/-- Section 4 (`Degenerations.tex:518-525`, Fig 4): the threshold eigenvalue partition
`[8, 4, 2, 1, 1, 1, 1]` of `Γ(ℤ/2^3ℤ)` majorizes the degree partition
`[8, 2, 2, 1, 1, 1, 1, 1, 1]` of `Γ(ℤ/3^2ℤ)`. -/
theorem majorizes_zmod8_zmod9 :
    Majorizes ([8, 4, 2, 1, 1, 1, 1].map (Nat.cast : ℕ → ℝ))
      ([8, 2, 2, 1, 1, 1, 1, 1, 1].map (Nat.cast : ℕ → ℝ)) := by
  rw [majorizes_iff, weaklyMajorizes_iff]
  have hsort : ∀ L : List ℕ, L.SortedGE → (L.map (Nat.cast : ℕ → ℝ)).SortedGE := fun L hL ↦
    List.sortedGE_iff_pairwise.mpr (hL.pairwise.map _ fun _ _ h ↦ Nat.cast_le.mpr h)
  refine ⟨⟨hsort _ (by decide), hsort _ (by decide), by decide, fun k hk ↦ ?_, by norm_num⟩,
    by norm_num⟩
  simp only [List.length_map, List.length_cons, List.length_nil] at hk
  interval_cases k <;> norm_num

/-- Section 4 (`Degenerations.tex:604`): `Γ(ℤ/2^3ℤ)` has `9` edges. -/
theorem edgeCount_zmod8_eq_nine :
    (groupAnnihilatorGraph (ZMod (2 ^ 3))).edgeFinset.card = 9 := by
  have h := card_degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 3)))
  rw [← YoungDiagram.sum_rowLens_eq_card, rowLens_degreeDiagram_zmod8] at h
  norm_num at h; omega

/-- Section 4 (`Degenerations.tex:604`): `Γ(ℤ/3^2ℤ)` has `9` edges. -/
theorem edgeCount_zmod9_eq_nine :
    (groupAnnihilatorGraph (ZMod (3 ^ 2))).edgeFinset.card = 9 := by
  have h := card_degreeDiagram (groupAnnihilatorGraph (ZMod (3 ^ 2)))
  rw [← YoungDiagram.sum_rowLens_eq_card, rowLens_degreeDiagram_zmod9] at h
  norm_num at h; omega

/-- Section 4 (`Degenerations.tex:604`): `Γ(ℤ/2^3ℤ)` and `Γ(ℤ/3^2ℤ)` are non-isomorphic. -/
theorem not_iso_zmod8_zmod9 :
    ¬ Nonempty (groupAnnihilatorGraph (ZMod (2 ^ 3)) ≃g
      groupAnnihilatorGraph (ZMod (3 ^ 2))) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  simp only [ZMod.card] at h; norm_num at h

/-- Section 4 (`Degenerations.tex:591-597`, Fig 5): exact transposed row lengths of `Γ(ℤ/5^2ℤ)`. -/
theorem rowLen_transpose_degreeDiagram_zmod25 (j : ℕ) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (5 ^ 2)))).transpose.rowLen j =
      if j = 0 then 25 else if j < 4 then 5 else if j < 24 then 1 else 0 := by
  simpa using rowLen_transpose_zmod_sq Nat.prime_five (by decide : 3 ≤ 5) j

/-- Section 4 (`Degenerations.tex:591-597`, Fig 5): trace of the transposed degree diagram of
`Γ(ℤ/5^2ℤ)` equals `4`. -/
theorem diagramTrace_transpose_degreeDiagram_zmod25 :
    diagramTrace (degreeDiagram (groupAnnihilatorGraph (ZMod (5 ^ 2)))).transpose = 4 := by
  refine diagramTrace_eq_of_rowLen (fun i hi ↦ ?_) ?_
  · rw [rowLen_transpose_degreeDiagram_zmod25 i]; interval_cases i <;> decide
  · rw [rowLen_transpose_degreeDiagram_zmod25 4]; decide

end ConcreteExamples

/-! ### Part 2: Literal Refutations of Section 3 & Section 4 Errata -/

section ErrataRefutations

/-- Literal disproof of Section 3 Proposition 3.1 (`\label{prp1}`, `Degenerations.tex:272-274`):
not every additive group homomorphism mapping orbits into orbits is a graph homomorphism of
group-annihilator graphs. -/
theorem not_prp1_literal :
    ¬ (∀ (p k l : ℕ), p.Prime → k ≤ l →
      ∀ (τ : ZMod (p ^ k) →+ ZMod (p ^ l)),
        (∀ i ≤ k, ∃ j ≤ l, τ '' cyclicOrbit p k i ⊆ cyclicOrbit p l j) →
        ∀ a b : ZMod (p ^ k),
          (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b →
          (groupAnnihilatorGraph (ZMod (p ^ l))).Adj (τ a) (τ b)) := by
  intro hall
  obtain ⟨τ, horb, hadj, hnot⟩ := exists_orbit_mapping_addMonoidHom_not_graphHom
  exact hnot (hall 3 2 2 Nat.prime_three le_rfl τ
    (fun i hi ↦ ⟨min (i + 1) 2, Nat.min_le_right _ _, horb i hi⟩) 0 3 hadj)

/-- Literal disproof of Section 3 Theorem 7 (`\label{thm1}`, `Degenerations.tex:335-337`):
zero-preserving edge degeneration does not imply `r ≤ r' ∧ s ≤ s'`. -/
theorem not_sec3_thm1_iff_literal :
    ¬ (∀ (p k l r s r' s' : ℕ), p.Prime → k ≤ l →
      r < k → s < k → r' < l → s' < l →
      ∀ (u : ℕ), Nat.Coprime u p →
        (groupAnnihilatorGraph (ZMod (p ^ k))).Adj
          ((p ^ r * u : ℕ) : ZMod (p ^ k)) ((p ^ s * u : ℕ) : ZMod (p ^ k)) →
        (groupAnnihilatorGraph (ZMod (p ^ l))).Adj
          ((p ^ r' * u : ℕ) : ZMod (p ^ l)) ((p ^ s' * u : ℕ) : ZMod (p ^ l)) →
        (ZeroPreservingEdgeDegeneratesTo p k l
            ((p ^ r * u : ℕ) : ZMod (p ^ k)) ((p ^ s * u : ℕ) : ZMod (p ^ k))
            ((p ^ r' * u : ℕ) : ZMod (p ^ l)) ((p ^ s' * u : ℕ) : ZMod (p ^ l)) ↔
          r ≤ r' ∧ s ≤ s')) := by
  intro hall
  have hce := zeroPreservingEdgeDegeneratesTo_thirtyTwo_counterexample
  obtain ⟨hadj₁, hadj₂, hφ⟩ := zeroPreservingEdgeDegeneratesTo_iff.mp hce
  have hadj₁' : (groupAnnihilatorGraph (ZMod (2 ^ 5))).Adj
      ((2 ^ 4 * 1 : ℕ) : ZMod (2 ^ 5)) ((2 ^ 3 * 1 : ℕ) : ZMod (2 ^ 5)) := by
    simpa only [mul_one, Nat.cast_pow, Nat.cast_ofNat] using hadj₁
  have hadj₂' : (groupAnnihilatorGraph (ZMod (2 ^ 5))).Adj
      ((2 ^ 3 * 1 : ℕ) : ZMod (2 ^ 5)) ((2 ^ 2 * 1 : ℕ) : ZMod (2 ^ 5)) := by
    simpa only [mul_one, Nat.cast_pow, Nat.cast_ofNat] using hadj₂
  have hce' : ZeroPreservingEdgeDegeneratesTo 2 5 5
      ((2 ^ 4 * 1 : ℕ) : ZMod (2 ^ 5)) ((2 ^ 3 * 1 : ℕ) : ZMod (2 ^ 5))
      ((2 ^ 3 * 1 : ℕ) : ZMod (2 ^ 5)) ((2 ^ 2 * 1 : ℕ) : ZMod (2 ^ 5)) :=
    zeroPreservingEdgeDegeneratesTo_iff.mpr ⟨hadj₁', hadj₂', by
      simpa only [mul_one, Nat.cast_pow, Nat.cast_ofNat] using hφ⟩
  have hiff := hall 2 5 5 4 3 3 2 Nat.prime_two le_rfl (by omega) (by omega) (by omega) (by omega)
    1 (Nat.coprime_one_left 2) hadj₁' hadj₂'
  have hle := hiff.mp hce'
  omega

/-- Erratum E8 (`Degenerations.tex:555`): `Γ(ℤ/3ℤ)` degenerates to `Γ(ℤ/2ℤ)` via the
graph homomorphism folding both nonzero vertices onto `1`. -/
theorem graphDegeneratesTo_zmod3_zmod2 :
    GraphDegeneratesTo (groupAnnihilatorGraph (ZMod (3 ^ 1)))
      (groupAnnihilatorGraph (ZMod (2 ^ 1))) := by
  let f : ZMod (3 ^ 1) → ZMod (2 ^ 1) := fun x ↦ if x = 0 then 0 else 1
  refine GraphDegeneratesTo.of_hom ⟨f, fun {a b} hab ↦ ?_⟩
  obtain ⟨hne, hsum⟩ := (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp Nat.prime_three).mp hab
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hne.symm
    have h0 : f 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have h1 : f b = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hb
    rw [h0, h1]
    exact zero_adj_groupAnnihilatorGraph (by decide)
  · by_cases hb : b = 0
    · subst hb
      have ha1 : f a = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h ha
      have h0 : f 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [ha1, h0]
      exact adj_zero_groupAnnihilatorGraph (by decide)
    · have := (cyclicOrbitExp_lt_iff_ne_zero Nat.prime_three).mpr ha
      have := (cyclicOrbitExp_lt_iff_ne_zero Nat.prime_three).mpr hb
      omega

/-- Erratum E8 (`Degenerations.tex:555`): `Γ(ℤ/2ℤ)` degenerates to `Γ(ℤ/3ℤ)`. -/
theorem graphDegeneratesTo_zmod2_zmod3 :
    GraphDegeneratesTo (groupAnnihilatorGraph (ZMod (2 ^ 1)))
      (groupAnnihilatorGraph (ZMod (3 ^ 1))) := by
  let f : ZMod (2 ^ 1) → ZMod (3 ^ 1) := fun x ↦ if x = 0 then 0 else 1
  refine GraphDegeneratesTo.of_hom ⟨f, fun {a b} hab ↦ ?_⟩
  have hne : a ≠ b := hab.ne
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · have h0 : f 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have h1 : f 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    change (groupAnnihilatorGraph (ZMod (3 ^ 1))).Adj (f 0) (f 1)
    rw [h0, h1]
    exact zero_adj_groupAnnihilatorGraph (by decide)
  · have h1 : f 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have h0 : f 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    change (groupAnnihilatorGraph (ZMod (3 ^ 1))).Adj (f 1) (f 0)
    rw [h1, h0]
    exact adj_zero_groupAnnihilatorGraph (by decide)
  · exact absurd rfl hne

/-- Erratum E8 (`Degenerations.tex:555`): `Γ(ℤ/3ℤ)` is not subgraph-contained in `Γ(ℤ/2ℤ)`. -/
theorem not_subgraphLE_zmod3_zmod2 :
    ¬ SubgraphLE (groupAnnihilatorGraph (ZMod (3 ^ 1)))
      (groupAnnihilatorGraph (ZMod (2 ^ 1))) := by
  intro hsub
  obtain ⟨f, -⟩ := subgraphLE_iff.mp hsub
  have h := Fintype.card_le_of_injective f f.injective
  simp only [ZMod.card] at h; norm_num at h

/-- Erratum E8 (`Degenerations.tex:555`): `Γ(ℤ/3ℤ)` and `Γ(ℤ/2ℤ)` are non-isomorphic despite
mutually degenerating into one another. -/
theorem not_iso_zmod3_zmod2 :
    ¬ Nonempty (groupAnnihilatorGraph (ZMod (3 ^ 1)) ≃g
      groupAnnihilatorGraph (ZMod (2 ^ 1))) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  simp only [ZMod.card] at h; norm_num at h

private theorem primeFamily_le_zmod16_of_zmod8 {P : Set ℕ} (h2 : 2 ∈ P) :
    PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3) ≤
      PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 4) := by
  rw [PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le,
    YoungDiagram.le_iff_forall_rowLen_le]
  intro j; rw [rowLen_transpose_zmod8 j, rowLen_transpose_zmod16 j]; split_ifs <;> omega

private theorem primeFamily_le_zmod16_of_zmod9 {P : Set ℕ} (h2 : 2 ∈ P) (h3 : 3 ∈ P) :
    PrimeFamilyGraphPosetWithBot.ofPrimePow h3 Nat.prime_three (by decide : 1 ≤ 2) ≤
      PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 4) := by
  rw [PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le,
    YoungDiagram.le_iff_forall_rowLen_le]
  intro j
  rw [rowLen_transpose_zmod_sq Nat.prime_three le_rfl j, rowLen_transpose_zmod16 j]
  split_ifs <;> omega

private theorem primeFamily_le_zmod25_of_zmod8 {P : Set ℕ} (h2 : 2 ∈ P) (h5 : 5 ∈ P) :
    PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3) ≤
      PrimeFamilyGraphPosetWithBot.ofPrimePow h5 Nat.prime_five (by decide : 1 ≤ 2) := by
  rw [PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le,
    YoungDiagram.le_iff_forall_rowLen_le]
  intro j
  rw [rowLen_transpose_zmod8 j, rowLen_transpose_degreeDiagram_zmod25 j]
  split_ifs <;> omega

private theorem primeFamily_le_zmod25_of_zmod9 {P : Set ℕ} (h3 : 3 ∈ P) (h5 : 5 ∈ P) :
    PrimeFamilyGraphPosetWithBot.ofPrimePow h3 Nat.prime_three (by decide : 1 ≤ 2) ≤
      PrimeFamilyGraphPosetWithBot.ofPrimePow h5 Nat.prime_five (by decide : 1 ≤ 2) := by
  rw [PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le,
    YoungDiagram.le_iff_forall_rowLen_le]
  intro j
  rw [rowLen_transpose_zmod_sq Nat.prime_three le_rfl j, rowLen_transpose_degreeDiagram_zmod25 j]
  split_ifs <;> omega

private theorem eq_bot_of_val_eq_bot {P : Set ℕ} {x : PrimeFamilyGraphPosetWithBot P}
    (h : x.1 = ⊥) : x = ⊥ :=
  PrimeFamilyGraphPosetWithBot.ext
    ((PrimeFamilyGraphPosetWithBot.val_coe x).trans
      (h.trans (PrimeFamilyGraphPosetWithBot.val_bot P).symm))

private theorem eq_ofPrimePow_of_val_eq {P : Set ℕ} {x : PrimeFamilyGraphPosetWithBot P}
    {p k : ℕ} (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) [NeZero p]
    (h : x.1 = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
      (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp)) :
    x = PrimeFamilyGraphPosetWithBot.ofPrimePow hpP hp hk :=
  PrimeFamilyGraphPosetWithBot.ext
    ((PrimeFamilyGraphPosetWithBot.val_coe x).trans
      (h.trans (PrimeFamilyGraphPosetWithBot.val_ofPrimePow hpP hp hk).symm))

private theorem no_primeFamily_between_zmod8_zmod9_and_zmod16_zmod25 {P : Set ℕ}
    (h2 : 2 ∈ P) (h3 : 3 ∈ P) (h5 : 5 ∈ P) (u : PrimeFamilyGraphPosetWithBot P)
    (h8u : PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3) ≤ u)
    (h9u : PrimeFamilyGraphPosetWithBot.ofPrimePow h3 Nat.prime_three (by decide : 1 ≤ 2) ≤ u)
    (hu16 : u ≤ PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 4))
    (hu25 : u ≤ PrimeFamilyGraphPosetWithBot.ofPrimePow h5 Nat.prime_five (by decide : 1 ≤ 2)) :
    False := by
  rcases u.2 with hbot | ⟨p, k, hpP, hp, hk, hu_eq⟩
  · have hu_bot : u = ⊥ := eq_bot_of_val_eq_bot hbot
    have h9bot : PrimeFamilyGraphPosetWithBot.ofPrimePow h3 Nat.prime_three (by decide : 1 ≤ 2) ≤
        (⊥ : PrimeFamilyGraphPosetWithBot P) := hu_bot ▸ h9u
    have hrow := (YoungDiagram.le_iff_forall_rowLen_le.mp
      ((PrimeFamilyGraphPosetWithBot.le_iff_thresholdEigen _ _).mp h9bot)) 0
    rw [PrimeFamilyGraphPosetWithBot.val_ofPrimePow,
      ConnThresholdIso.val_orderIsoThresholdEigenDiagram_toConnThresholdIso,
      PrimeFamilyGraphPosetWithBot.val_bot, ConnThresholdIso.orderIsoThresholdEigenDiagram_bot,
      ThresholdEigenDiagram.val_bot, YoungDiagram.rowLen_bot,
      rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph Nat.prime_three (by decide)] at hrow
    norm_num at hrow
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hu_eq' : u = PrimeFamilyGraphPosetWithBot.ofPrimePow hpP hp hk :=
      eq_ofPrimePow_of_val_eq hpP hp hk hu_eq
    subst hu_eq'
    have hlo : 9 ≤ p ^ k := PrimeFamilyGraphPosetWithBot.card_verts_le_of_le
      h3 Nat.prime_three (by decide) hpP hp hk h9u
    have hhi : p ^ k ≤ 16 := PrimeFamilyGraphPosetWithBot.card_verts_le_of_le
      hpP hp hk h2 Nat.prime_two (by decide) hu16
    have h8u' := YoungDiagram.le_iff_forall_rowLen_le.mp
      ((PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le
        h2 Nat.prime_two (by decide) hpP hp hk).mp h8u) 1
    have hu25' := YoungDiagram.le_iff_forall_rowLen_le.mp
      ((PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le
        hpP hp hk h5 Nat.prime_five (by decide)).mp hu25) 1
    rw [rowLen_transpose_zmod8 1] at h8u'
    rw [rowLen_transpose_degreeDiagram_zmod25 1] at hu25'
    rcases prime_pow_between_nine_sixteen hp hk hlo hhi with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [rowLen_transpose_zmod_sq Nat.prime_three le_rfl 1] at h8u'; norm_num at h8u'
    · rw [rowLen_transpose_star (by decide) (Or.inl rfl) 1] at h8u'; norm_num at h8u'
    · rw [rowLen_transpose_star (by decide) (Or.inl rfl) 1] at h8u'; norm_num at h8u'
    · rw [rowLen_transpose_zmod16 1] at hu25'; norm_num at hu25'

/-- Erratum E9 (`Degenerations.tex:561, 583, 601`): the pair `{Γ(ℤ/2^3ℤ), Γ(ℤ/3^2ℤ)}` has no
least upper bound in `PrimeFamilyGraphPosetWithBot P` whenever `2, 3, 5 ∈ P`, so
`PrimeFamilyGraphPosetWithBot P` is not a lattice. -/
theorem not_exists_isLUB_primeFamily_zmod8_zmod9 {P : Set ℕ} (h2 : 2 ∈ P) (h3 : 3 ∈ P)
    (h5 : 5 ∈ P) :
    ¬ ∃ u : PrimeFamilyGraphPosetWithBot P,
      IsLUB {PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3),
        PrimeFamilyGraphPosetWithBot.ofPrimePow h3 Nat.prime_three (by decide : 1 ≤ 2)} u := by
  rintro ⟨u, hu⟩
  exact no_primeFamily_between_zmod8_zmod9_and_zmod16_zmod25 h2 h3 h5 u
    (hu.1 (by simp)) (hu.1 (by simp))
    (hu.2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact primeFamily_le_zmod16_of_zmod8 h2
      · exact primeFamily_le_zmod16_of_zmod9 h2 h3)
    (hu.2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact primeFamily_le_zmod25_of_zmod8 h2 h5
      · exact primeFamily_le_zmod25_of_zmod9 h3 h5)

/-- Erratum E9 (`Degenerations.tex:561, 583, 601`): the pair `{Γ(ℤ/2^4ℤ), Γ(ℤ/5^2ℤ)}` has no
greatest lower bound in `PrimeFamilyGraphPosetWithBot P` whenever `2, 3, 5 ∈ P`. -/
theorem not_exists_isGLB_primeFamily_zmod16_zmod25 {P : Set ℕ} (h2 : 2 ∈ P) (h3 : 3 ∈ P)
    (h5 : 5 ∈ P) :
    ¬ ∃ l : PrimeFamilyGraphPosetWithBot P,
      IsGLB {PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 4),
        PrimeFamilyGraphPosetWithBot.ofPrimePow h5 Nat.prime_five (by decide : 1 ≤ 2)} l := by
  rintro ⟨l, hl⟩
  exact no_primeFamily_between_zmod8_zmod9_and_zmod16_zmod25 h2 h3 h5 l
    (hl.2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact primeFamily_le_zmod16_of_zmod8 h2
      · exact primeFamily_le_zmod25_of_zmod8 h2 h5)
    (hl.2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact primeFamily_le_zmod16_of_zmod9 h2 h3
      · exact primeFamily_le_zmod25_of_zmod9 h3 h5)
    (hl.1 (by simp)) (hl.1 (by simp))

private theorem exists_fin_graph_of_connThresholdIsoOfCard {n : ℕ}
    (z : ConnThresholdIsoOfCard (n + 1)) :
    ∃ (G : SimpleGraph (Fin (n + 1))) (_ : DecidableRel G.Adj)
      (hcG : G.Connected) (hTG : G.IsThresholdGraph),
      ConnThresholdIsoOfCard.toConnThresholdIsoOrderEmbedding n z =
        toConnThresholdIso G hcG hTG := by
  let π : ThresholdEigenOfCard (n + 1) :=
    ConnThresholdIsoOfCard.orderIsoThresholdEigenOfCard (n + 1) z
  obtain ⟨G, instG, hcG, hTG, hdeg⟩ := π.exists_graph
  have hz_eq : z = toConnThresholdIsoOfCard G hcG hTG (Fintype.card_fin (n + 1)) := by
    apply (ConnThresholdIsoOfCard.orderIsoThresholdEigenOfCard (n + 1)).injective
    apply ThresholdEigenOfCard.ext
    apply ThresholdEigenDiagram.ext
    rw [ConnThresholdIsoOfCard.val_orderIsoThresholdEigenOfCard_apply]
    exact hdeg.symm
  refine ⟨G, instG, hcG, hTG, ?_⟩
  rw [hz_eq]
  exact ConnThresholdIsoOfCard.toConnThresholdIsoOrderEmbedding_apply G hcG hTG (Fintype.card_fin _)

/-- Erratum E9 (`Degenerations.tex:583`): `PrimeFamilyGraphPoset {2, 3, 5}` contains graphs of
distinct vertex counts (`2 ≠ 3`), so it is not contained in any single fixed-order slice
`ConnThresholdIsoOfCard (n + 1)`. -/
theorem not_isEmpty_card_distinct_primeFamily :
    ¬ ∃ n : ℕ,
      ∀ x : PrimeFamilyGraphPoset ({2, 3, 5} : Set ℕ),
        x.val ∈ Set.range (ConnThresholdIsoOfCard.toConnThresholdIsoOrderEmbedding n) := by
  rintro ⟨n, hall⟩
  have hcard : ∀ (p : ℕ) (hpP : p ∈ ({2, 3, 5} : Set ℕ)) (hp : p.Prime), p = n + 1 := by
    intro p hpP hp
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨z, hz⟩ := hall (PrimeFamilyGraphPoset.ofPrimePow hpP hp le_rfl)
    obtain ⟨G, _, hcG, hTG, hEmb⟩ := exists_fin_graph_of_connThresholdIsoOfCard z
    have hEq : toConnThresholdIso G hcG hTG =
        toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ 1)))
          (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp) := by
      rw [← hEmb, hz, PrimeFamilyGraphPoset.val_ofPrimePow]
    obtain ⟨e⟩ := toConnThresholdIso_eq_iff.mp hEq
    have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin, ZMod.card, pow_one] at hc
    exact hc.symm
  have h2 := hcard 2 (by simp) Nat.prime_two
  have h3 := hcard 3 (by simp) Nat.prime_three
  omega

private theorem edgeCount_star_zmod {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hstar : k = 1 ∨ (p = 2 ∧ k = 2)) :
    (groupAnnihilatorGraph (ZMod (p ^ k))).edgeFinset.card = p ^ k - 1 := by
  have hcard := card_degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))
  rw [← YoungDiagram.card_transpose, ← YoungDiagram.sum_rowLens_eq_card] at hcard
  have hpk2 : 2 ≤ p ^ k := by
    rcases hstar with rfl | ⟨rfl, rfl⟩
    · simpa using hp.two_le
    · decide
  have hrowLens : (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.rowLens =
      (p ^ k) :: List.replicate (p ^ k - 2) 1 := by
    refine rowLen_of_transpose_rowLen ?_ ?_ fun j ↦ ?_
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · rw [List.mem_replicate.mp hx |>.2]; omega
    · rw [List.sortedGE_iff_pairwise, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, by simp⟩
      rw [(List.mem_replicate.mp hx).2]; omega
    · rw [rowLen_transpose_star hp hstar j]
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_succ]
        by_cases hm : m < p ^ k - 2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
            List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_replicate]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            List.getD_eq_default _ 0 (by simp; omega)]
  rw [hrowLens, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at hcard
  omega

/-- Erratum E10 (`Degenerations.tex:603-610`, Remark 4.2): in `PrimeFamilyGraphPosetWithBot P`
(with `2 ∈ P`), there is a unique element with `3` edges (namely `Γ(ℤ/2^2ℤ)`). -/
theorem card_edgeCount_three_primeFamily_eq_one {P : Set ℕ} (h2 : 2 ∈ P) :
    Nat.card { x : PrimeFamilyGraphPosetWithBot P // x.val.edgeCount = 3 } = 1 := by
  let x₀ : PrimeFamilyGraphPosetWithBot P :=
    PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 2)
  have hx₀ : x₀.val.edgeCount = 3 := by
    rw [PrimeFamilyGraphPosetWithBot.val_ofPrimePow, ConnThresholdIso.edgeCount_toConnThresholdIso,
      edgeCount_star_zmod Nat.prime_two (Or.inr ⟨rfl, rfl⟩)]
    decide
  have hU : Nonempty (Unique { x : PrimeFamilyGraphPosetWithBot P // x.val.edgeCount = 3 }) :=
    ⟨{ default := ⟨x₀, hx₀⟩
       uniq := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
         rcases x.2 with hbot | ⟨p, k, hpP, hp, hk, hx_eq⟩
         · exfalso
           have hx_bot : x = ⊥ := eq_bot_of_val_eq_bot hbot
           rw [hx_bot, PrimeFamilyGraphPosetWithBot.val_bot, ConnThresholdIso.edgeCount_bot] at hx
           norm_num at hx
         · have : NeZero p := ⟨hp.ne_zero⟩
           have hx_eq' : x = PrimeFamilyGraphPosetWithBot.ofPrimePow hpP hp hk :=
             eq_ofPrimePow_of_val_eq hpP hp hk hx_eq
           subst hx_eq'
           have hle : p ^ k - 1 ≤ 3 := by
             have := PrimeFamilyGraphPoset.pred_le_edgeCount_ofPrimePow hpP hp hk
             rw [PrimeFamilyGraphPoset.toConnThresholdIsoOrderEmbedding_apply,
               PrimeFamilyGraphPoset.val_ofPrimePow] at this
             rw [PrimeFamilyGraphPosetWithBot.val_ofPrimePow] at hx
             omega
           have hpk4 : p ^ k ≤ 4 := by omega
           rcases prime_pow_le_four_cases hp hk hpk4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
           · exfalso
             rw [PrimeFamilyGraphPosetWithBot.val_ofPrimePow,
               ConnThresholdIso.edgeCount_toConnThresholdIso,
               edgeCount_star_zmod Nat.prime_two (Or.inl rfl)] at hx
             norm_num at hx
           · exfalso
             rw [PrimeFamilyGraphPosetWithBot.val_ofPrimePow,
               ConnThresholdIso.edgeCount_toConnThresholdIso,
               edgeCount_star_zmod Nat.prime_three (Or.inl rfl)] at hx
             norm_num at hx
           · exact PrimeFamilyGraphPosetWithBot.ext rfl }⟩
  have : Unique { x : PrimeFamilyGraphPosetWithBot P // x.val.edgeCount = 3 } := hU.some
  exact Nat.card_unique

/-- Erratum E10 (`Degenerations.tex:607`, Remark 4.2): the `z^3` coefficient of
`∏_{t=1}^3 (1 + z^t)` equals `2`. -/
theorem coeff_three_rankGenFun_eq_two :
    (∏ t ∈ Finset.Icc 1 3, (1 + Polynomial.X ^ t : Polynomial ℕ)).coeff 3 = 2 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton]
  have hpoly : (1 + Polynomial.X ^ 1 : Polynomial ℕ) * ((1 + Polynomial.X ^ 2) *
      (1 + Polynomial.X ^ 3)) =
      1 + Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by ring
  rw [hpoly]
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Erratum E10 (`Degenerations.tex:603-610`, Remark 4.2): the edge-count generating function of
`PrimeFamilyGraphPosetWithBot P` (`2 ∈ P`) disagrees with `∏_{t ≥ 1} (1 + z^t)` at `q = 3`
(`1 ≠ 2`). -/
theorem card_edgeCount_three_primeFamily_ne_coeff_prod {P : Set ℕ} (h2 : 2 ∈ P) :
    Nat.card { x : PrimeFamilyGraphPosetWithBot P // x.val.edgeCount = 3 } ≠
      (∏ t ∈ Finset.Icc 1 3, (1 + Polynomial.X ^ t : Polynomial ℕ)).coeff 3 := by
  rw [card_edgeCount_three_primeFamily_eq_one h2, coeff_three_rankGenFun_eq_two]
  decide

/-- A saturated covering chain from `⊥` to `x` inside `PrimeFamilyGraphPosetWithBot P`. -/
structure SaturatedChainInPrimePoset {P : Set ℕ} (x : PrimeFamilyGraphPosetWithBot P) where
  /-- Length of the saturated chain. -/
  len : ℕ
  /-- Sequence of elements along the chain from `⊥` to `x`. -/
  chain : Fin (len + 1) → PrimeFamilyGraphPosetWithBot P
  /-- The chain begins at `⊥`. -/
  chain_zero : chain 0 = ⊥
  /-- The chain terminates at `x`. -/
  chain_last : chain (Fin.last len) = x
  /-- Each consecutive step is a covering relation in `PrimeFamilyGraphPosetWithBot P`. -/
  chain_covBy : ∀ i : Fin len, chain i.castSucc ⋖ chain i.succ

private theorem le_total_Iic_zmod8 {P : Set ℕ} (h2 : 2 ∈ P)
    {y₁ y₂ : PrimeFamilyGraphPosetWithBot P}
    (hy₁ : y₁ ≤ PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3))
    (hy₂ : y₂ ≤ PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3)) :
    y₁ ≤ y₂ ∨ y₂ ≤ y₁ := by
  rcases y₁.2 with hbot₁ | ⟨p₁, k₁, hp₁P, hp₁, hk₁, hy₁_eq⟩
  · left; rw [eq_bot_of_val_eq_bot hbot₁]; exact bot_le
  rcases y₂.2 with hbot₂ | ⟨p₂, k₂, hp₂P, hp₂, hk₂, hy₂_eq⟩
  · right; rw [eq_bot_of_val_eq_bot hbot₂]; exact bot_le
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩; have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  have hy₁_eq' : y₁ = PrimeFamilyGraphPosetWithBot.ofPrimePow hp₁P hp₁ hk₁ :=
    eq_ofPrimePow_of_val_eq hp₁P hp₁ hk₁ hy₁_eq
  have hy₂_eq' : y₂ = PrimeFamilyGraphPosetWithBot.ofPrimePow hp₂P hp₂ hk₂ :=
    eq_ofPrimePow_of_val_eq hp₂P hp₂ hk₂ hy₂_eq
  subst hy₁_eq'; subst hy₂_eq'
  have hle₁ : p₁ ^ k₁ ≤ 8 := PrimeFamilyGraphPosetWithBot.card_verts_le_of_le
    hp₁P hp₁ hk₁ h2 Nat.prime_two (by decide) hy₁
  have hle₂ : p₂ ^ k₂ ≤ 8 := PrimeFamilyGraphPosetWithBot.card_verts_le_of_le
    hp₂P hp₂ hk₂ h2 Nat.prime_two (by decide) hy₂
  rcases eq_or_lt_of_le hle₁ with heq₁ | hlt₁
  · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_prime_pow_eq hp₁ Nat.prime_two hk₁
      (heq₁.trans (by decide : 8 = 2 ^ 3))
    right; exact hy₂
  rcases eq_or_lt_of_le hle₂ with heq₂ | hlt₂
  · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_prime_pow_eq hp₂ Nat.prime_two hk₂
      (heq₂.trans (by decide : 8 = 2 ^ 3))
    left; exact hy₁
  have hstar₁ := prime_pow_lt_eight_cases hp₁ hk₁ hlt₁
  have hstar₂ := prime_pow_lt_eight_cases hp₂ hk₂ hlt₂
  rcases le_total (p₁ ^ k₁) (p₂ ^ k₂) with hpow | hpow
  · left
    rw [PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le,
      YoungDiagram.le_iff_forall_rowLen_le]
    intro j; rw [rowLen_transpose_star hp₁ hstar₁ j, rowLen_transpose_star hp₂ hstar₂ j]
    split_ifs <;> omega
  · right
    rw [PrimeFamilyGraphPosetWithBot.ofPrimePow_le_iff_transpose_le,
      YoungDiagram.le_iff_forall_rowLen_le]
    intro j; rw [rowLen_transpose_star hp₂ hstar₂ j, rowLen_transpose_star hp₁ hstar₁ j]
    split_ifs <;> omega

private theorem unique_saturatedChain_of_linear_Iic {P : Set ℕ}
    (x : PrimeFamilyGraphPosetWithBot P)
    (htot : ∀ y₁ y₂ : PrimeFamilyGraphPosetWithBot P, y₁ ≤ x → y₂ ≤ x → y₁ ≤ y₂ ∨ y₂ ≤ y₁) :
    Nonempty (Unique (SaturatedChainInPrimePoset x)) := by
  classical
  let α := { y : PrimeFamilyGraphPosetWithBot P // y ≤ x }
  let instLin : LinearOrder α :=
    { (inferInstance : PartialOrder α) with
      le_total := fun a b ↦ htot a.1 b.1 a.2 b.2
      toDecidableLE := fun a b ↦ inferInstanceAs (Decidable (a.1 ≤ b.1))
      toDecidableEq := fun a b ↦ inferInstanceAs (Decidable (a = b))
      toDecidableLT := fun a b ↦ inferInstanceAs (Decidable (a.1 < b.1)) }
  let eFin : α ≃ { y // y ∈ Finset.Iic x } :=
    { toFun := fun a ↦ ⟨a.1, Finset.mem_Iic.mpr a.2⟩
      invFun := fun a ↦ ⟨a.1, Finset.mem_Iic.mp a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let instFin : Fintype α := Fintype.ofEquiv _ eFin.symm
  have hpos : 0 < @Fintype.card α instFin :=
    (@Fintype.card_pos_iff α instFin).mpr ⟨⟨⊥, bot_le⟩⟩
  set m : ℕ := @Fintype.card α instFin - 1
  have hm : @Fintype.card α instFin = m + 1 := (Nat.sub_add_cancel hpos).symm
  let e : Fin (m + 1) ≃o α := @Fintype.orderIsoFinOfCardEq α instLin instFin (m + 1) hm
  have he0 : (e 0).1 = ⊥ := by
    have h1 : e 0 ≤ ⟨⊥, bot_le⟩ :=
      (e.monotone (Fin.zero_le (e.symm ⟨⊥, bot_le⟩))).trans_eq
        (e.apply_symm_apply ⟨⊥, bot_le⟩)
    exact le_antisymm h1 bot_le
  have helast : (e (Fin.last m)).1 = x := by
    have h1 : ⟨x, le_rfl⟩ ≤ e (Fin.last m) :=
      (e.apply_symm_apply ⟨x, le_rfl⟩).symm.trans_le
        (e.monotone (Fin.le_last (e.symm ⟨x, le_rfl⟩)))
    exact le_antisymm (e (Fin.last m)).2 h1
  let C₀ : SaturatedChainInPrimePoset x :=
    { len := m
      chain := fun k ↦ (e k).1
      chain_zero := he0
      chain_last := helast
      chain_covBy := fun i ↦ by
        refine ⟨e.strictMono i.castSucc_lt_succ, fun z hz₁ hz₂ ↦ ?_⟩
        have hzx : z ≤ x := hz₂.le.trans (e i.succ).2
        let k : Fin (m + 1) := e.symm ⟨z, hzx⟩
        have h1 : i.castSucc < k := e.lt_iff_lt.mp <| by
          change (e i.castSucc).1 < (e k).1
          rwa [e.apply_symm_apply]
        have h2 : k < i.succ := e.lt_iff_lt.mp <| by
          change (e k).1 < (e i.succ).1
          rwa [e.apply_symm_apply]
        have h1' : i.val < k.val := h1
        have h2' : k.val < i.val + 1 := h2
        omega }
  refine ⟨{ default := C₀, uniq := fun C ↦ ?_ }⟩
  have hmono : ∀ a b : Fin (C.len + 1), a ≤ b → C.chain a ≤ C.chain b := by
    intro a b hab
    have hstep : ∀ n : ℕ, ∀ (k : Fin (C.len + 1)) (hkn : k.val + n ≤ C.len),
        C.chain k ≤ C.chain ⟨k.val + n, by omega⟩ := by
      intro n; induction n with
      | zero => intro k hkn; exact le_rfl
      | succ d ih =>
        intro k hk
        refine (ih k (by omega)).trans ?_
        let i : Fin C.len := ⟨k.val + d, by omega⟩
        have hc := (C.chain_covBy i).lt.le
        have hidx : i.succ = ⟨k.val + (d + 1), by omega⟩ := Fin.ext (Nat.add_assoc _ _ _)
        simpa [i, hidx] using hc
    have h := hstep (b.val - a.val) a (by have := b.isLt; omega)
    have hfin : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin (C.len + 1)) = b :=
      Fin.ext (Nat.add_sub_of_le hab)
    simpa [hfin] using h
  have hle_x : ∀ k : Fin (C.len + 1), C.chain k ≤ x := fun k ↦
    (hmono k (Fin.last C.len) (Fin.le_last k)).trans_eq C.chain_last
  let f : Fin (C.len + 1) → Fin (m + 1) := fun k ↦ e.symm ⟨C.chain k, hle_x k⟩
  have hf_val : ∀ k : Fin (C.len + 1), (f k).val = k.val := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have : f 0 = 0 := e.injective <| Subtype.ext <| by
        change (e (f 0)).1 = (e 0).1
        rw [e.apply_symm_apply]
        exact C.chain_zero.trans he0.symm
      simp [this]
    | succ i ih =>
      have hcov := C.chain_covBy i
      have hlt : f i.castSucc < f i.succ := e.lt_iff_lt.mp <| by
        change (e (f i.castSucc)).1 < (e (f i.succ)).1
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hcov.lt
      have hlt' : (f i.castSucc).val < (f i.succ).val := hlt
      have hle' : (f i.succ).val ≤ (f i.castSucc).val + 1 := by
        by_contra! hgt
        let mid : Fin (m + 1) := ⟨(f i.castSucc).val + 1, by have := (f i.succ).isLt; omega⟩
        have h1 : C.chain i.castSucc < (e mid).1 := by
          have : (e (f i.castSucc)).1 < (e mid).1 := e.strictMono (show f i.castSucc < mid by
            change (f i.castSucc).val < (f i.castSucc).val + 1; omega)
          rwa [e.apply_symm_apply] at this
        have h2 : (e mid).1 < C.chain i.succ := by
          have : (e mid).1 < (e (f i.succ)).1 := e.strictMono (show mid < f i.succ by
            change (f i.castSucc).val + 1 < (f i.succ).val; omega)
          rwa [e.apply_symm_apply] at this
        exact hcov.2 h1 h2
      have ih' : (f i.castSucc).val = i.val := ih
      change (f i.succ).val = i.val + 1
      omega
  have hlen_eq : C.len = m := by
    have hflast : f (Fin.last C.len) = Fin.last m := e.injective <| Subtype.ext <| by
      change (e (f (Fin.last C.len))).1 = (e (Fin.last m)).1
      rw [e.apply_symm_apply]
      exact C.chain_last.trans helast.symm
    have h1 := hf_val (Fin.last C.len)
    rw [hflast] at h1
    simpa using h1.symm
  cases C with
  | mk len chain cz cl cc =>
    dsimp only at hlen_eq
    subst hlen_eq
    congr 1
    funext k
    have hfk : f k = k := Fin.ext (hf_val k)
    have : (e (f k)).1 = (e k).1 := congrArg (fun j ↦ (e j).1) hfk
    rwa [e.apply_symm_apply] at this

/-- Erratum E11 (`Degenerations.tex:626-635`, Corollary 16 `\label{eq3}`): in
`PrimeFamilyGraphPosetWithBot P` (`2 ∈ P`), there is a unique saturated chain from `⊥` to
`Γ(ℤ/2^3ℤ)`. -/
theorem saturatedChainInPrimePoset_zmod8_unique {P : Set ℕ} (h2 : 2 ∈ P) :
    Nat.card (SaturatedChainInPrimePoset
      (PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3))) = 1 := by
  obtain ⟨hU⟩ := unique_saturatedChain_of_linear_Iic
    (PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3))
    (fun _ _ hy₁ hy₂ ↦ le_total_Iic_zmod8 h2 hy₁ hy₂)
  have : Unique (SaturatedChainInPrimePoset
    (PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3))) := hU
  exact Nat.card_unique

/-- Erratum E11 (`Degenerations.tex:626-635`, Corollary 16 `\label{eq3}`): in the ambient lattice
`ConnThresholdIso`, Schur's shifted hook-length formula gives `20` saturated chains from `⊥` to
`Γ(ℤ/2^3ℤ)`. -/
theorem saturatedChainCount_connThresholdIso_zmod8_eq_twenty :
    (toConnThresholdIso (groupAnnihilatorGraph (ZMod (2 ^ 3)))
      (connected_groupAnnihilatorGraph _)
      (isThresholdGraph_groupAnnihilatorGraph Nat.prime_two)).saturatedChainCount = 20 := by
  have htr : diagramTrace (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 3)))).transpose = 2 := by
    refine diagramTrace_eq_of_rowLen (fun i hi ↦ ?_) ?_
    · rw [rowLen_transpose_zmod8 i]; interval_cases i <;> decide
    · rw [rowLen_transpose_zmod8 2]; decide
  have hq := ConnThresholdIso.cast_saturatedChainCount_toConnThresholdIso_eq_schur
    (groupAnnihilatorGraph (ZMod (2 ^ 3)))
    (connected_groupAnnihilatorGraph _)
    (isThresholdGraph_groupAnnihilatorGraph Nat.prime_two)
  simp only [] at hq
  rw [edgeCount_zmod8_eq_nine, htr] at hq
  rw [Finset.prod_range_succ, Finset.prod_range_one, Finset.prod_range_succ,
    Finset.prod_range_one] at hq
  have hIco0 : Finset.Ico 1 2 = {1} := by decide
  have hIco1 : Finset.Ico 2 2 = ∅ := by decide
  rw [hIco0, hIco1, Finset.prod_singleton, Finset.prod_empty, mul_one,
    rowLen_transpose_zmod8 0, rowLen_transpose_zmod8 1] at hq
  norm_num [Nat.factorial] at hq
  rw [ConnThresholdIso.saturatedChainCount_eq_thresholdEigen,
    ThresholdEigenDiagram.saturatedChainCount_eq_shifted,
    ConnThresholdIso.val_orderIsoThresholdEigenDiagram_toConnThresholdIso]
  exact Nat.cast_injective (R := ℚ) hq

/-- Erratum E11 (`Degenerations.tex:626-635`, Corollary 16 `\label{eq3}`): the number of saturated
chains from `⊥` to `Γ(ℤ/2^3ℤ)` inside `PrimeFamilyGraphPosetWithBot P` (`1`) differs from Schur's
shifted hook-length count in `ConnThresholdIso` (`20`). -/
theorem card_saturatedChainInPrimePoset_zmod8_ne_schur {P : Set ℕ} (h2 : 2 ∈ P) :
    Nat.card (SaturatedChainInPrimePoset
      (PrimeFamilyGraphPosetWithBot.ofPrimePow h2 Nat.prime_two (by decide : 1 ≤ 3))) ≠
      (toConnThresholdIso (groupAnnihilatorGraph (ZMod (2 ^ 3)))
        (connected_groupAnnihilatorGraph _)
        (isThresholdGraph_groupAnnihilatorGraph Nat.prime_two)).saturatedChainCount := by
  rw [saturatedChainInPrimePoset_zmod8_unique h2,
    saturatedChainCount_connThresholdIso_zmod8_eq_twenty]
  decide

end ErrataRefutations

/-! ### Part 3: Unconditional Non-Vacuity Witnesses -/

section NonVacuity

/-- Unconditional standing-hypothesis non-vacuity witness: concrete non-degenerate instances on
`ZMod (2 ^ 3)`, `ZMod (2 ^ 4)`, `ZMod (3 ^ 2)`, `PrimeFamilyGraphPoset {2, 3, 5}`, and
`ZeroPreservingEdgeDegeneratesTo`. -/
theorem nonvacuity_standing_hypotheses :
    IsAddPGroup 2 (ZMod (2 ^ 3)) ∧
    IsAddPGroup 2 (ZMod (2 ^ 4)) ∧
    IsAddPGroup 3 (ZMod (3 ^ 2)) ∧
    AddCommGroup.pRank (ZMod (2 ^ 3)) 2 = 1 ∧
    AddCommGroup.pRank (ZMod (2 ^ 4)) 2 = 1 ∧
    AddCommGroup.pRank (ZMod (3 ^ 2)) 3 = 1 ∧
    (groupAnnihilatorGraph (ZMod (2 ^ 3))).IsThresholdGraph ∧
    (groupAnnihilatorGraph (ZMod (2 ^ 4))).IsThresholdGraph ∧
    (groupAnnihilatorGraph (ZMod (3 ^ 2))).IsThresholdGraph ∧
    IsThresholdEigenPartition (degreeDiagram (groupAnnihilatorGraph (ZMod (2 ^ 4)))).transpose ∧
    IsIdealAnnihilator (ZMod (2 ^ 3)) (4 : ZMod (2 ^ 3)) ∧
    (PrimeFamilyGraphPoset.ofPrimePow (P := ({2, 3, 5} : Set ℕ)) (by simp) Nat.prime_two
        (by decide : 1 ≤ 3) ≠
      PrimeFamilyGraphPoset.ofPrimePow (P := ({2, 3, 5} : Set ℕ)) (by simp) Nat.prime_three
        (by decide : 1 ≤ 2)) ∧
    ZeroPreservingEdgeDegeneratesTo 2 5 5 (2 ^ 4 : ZMod (2 ^ 5)) (2 ^ 3 : ZMod (2 ^ 5))
      (2 ^ 3 : ZMod (2 ^ 5)) (2 ^ 2 : ZMod (2 ^ 5)) := by
  refine ⟨isAddPGroup_zmod_prime_pow Nat.prime_two,
    isAddPGroup_zmod_prime_pow Nat.prime_two,
    isAddPGroup_zmod_prime_pow Nat.prime_three,
    pRank_zmod_prime_pow_eq_one Nat.prime_two (by decide),
    pRank_zmod_prime_pow_eq_one Nat.prime_two (by decide),
    pRank_zmod_prime_pow_eq_one Nat.prime_three (by decide),
    isThresholdGraph_groupAnnihilatorGraph Nat.prime_two,
    isThresholdGraph_groupAnnihilatorGraph Nat.prime_two,
    isThresholdGraph_groupAnnihilatorGraph Nat.prime_three,
    isThresholdEigenPartition_transpose_degreeDiagram
      (isThresholdGraph_groupAnnihilatorGraph Nat.prime_two),
    ?_, ?_, zeroPreservingEdgeDegeneratesTo_thirtyTwo_counterexample⟩
  · refine isIdealAnnihilator_iff.mpr ⟨2, by decide, ?_⟩
    have h2 : (2 : ZMod (2 ^ 3)) ∈ cyclicOrbit 2 3 1 :=
      mem_cyclicOrbit_iff.mpr ⟨1, by decide⟩
    have h4 : (4 : ZMod (2 ^ 3)) ∈ cyclicOrbit 2 3 2 :=
      mem_cyclicOrbit_iff.mpr ⟨1, by decide⟩
    exact (groupAnnihilatorGraph_adj_of_mem_cyclicOrbit Nat.prime_two (by decide) (by decide)
      h4 h2).mpr ⟨by decide, by decide⟩ |> fun h ↦ (groupAnnihilatorGraph_adj.mp h).2
  · intro heq
    have hval := congrArg PrimeFamilyGraphPoset.val heq
    rw [PrimeFamilyGraphPoset.val_ofPrimePow, PrimeFamilyGraphPoset.val_ofPrimePow,
      toConnThresholdIso_eq_iff] at hval
    exact not_iso_zmod8_zmod9 hval

end NonVacuity

end Papers.arxiv_2205_08795
