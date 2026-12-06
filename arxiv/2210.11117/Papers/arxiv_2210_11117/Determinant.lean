module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.Basic

/-!
# Determinants of Complete Non-Ambiguous Matrices and Parity Conjecture

This module proves that the determinant of the binary matrix `M.toMatrix R` associated to a
complete non-ambiguous matrix `M` over any commutative ring `R` equals the sign of its
associated permutation `M.perm`, states the determinant parity conjecture for odd sizes `n > 1`
as an explicit `Prop` predicate, and verifies the small-size enumerations and determinant counts
for `n = 1, 2, 3`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.det_toMatrix`: `(M.toMatrix R).det = M.perm.sign`
  for any `[CommRing R]`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.det_toMatrix_int`: integer determinant
  `(M.toMatrix ℤ).det = M.perm.sign`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.DetParityConjecture`,
  `detParityConjecture_def`: the open determinant parity conjecture for odd `n > 1` and its
  definitional unfolding lemma.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.card_cnm_one`, `card_cnm_two`, `card_cnm_three`:
  exact cardinalities of `CNM 1`, `CNM 2`, and `CNM 3`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.detParity_one`, `detParity_two`, `detParity_three`:
  exact integer determinant counts for `n = 1, 2, 3`.

## Source correspondence

- Proposition 2.5 (Section 2.2, lines 205–216 of Chen and Ohlig, `arXiv:2210.11117v2`):
  `CNM.det_toMatrix` and `CNM.det_toMatrix_int`.
- Conjecture 2.6 and small-size verification table (Section 2.2, lines 242–258):
  `DetParityConjecture`, `detParityConjecture_def`, `card_cnm_one`, `card_cnm_two`,
  `card_cnm_three`, `detParity_one`, `detParity_two`, and `detParity_three`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

section Determinant

private def matOf {n : ℕ} (R : Type*) [Zero R] [One R]
    (S : Finset (Fin n × Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then 1 else 0

private lemma matOf_apply {n : ℕ} (R : Type*) [Zero R] [One R]
    (S : Finset (Fin n × Fin n)) (i j : Fin n) :
    matOf R S i j = if (i, j) ∈ S then 1 else 0 := by
  rw [matOf, Matrix.of_apply]

private lemma matOf_vertices {n : ℕ} (M : CNM n) (R : Type*) [Zero R] [One R] :
    matOf R M.vertices = M.toMatrix R := by
  ext i j
  simp [matOf_apply, CNM.toMatrix_apply]

private lemma matOf_leaves {n : ℕ} (M : CNM n) (R : Type*) [Zero R] [One R] :
    matOf R M.leaves = M.leafMatrix R := by
  ext i j
  simp [matOf_apply, CNM.leafMatrix_apply, CNM.mem_leaves]

private lemma det_matOf_eq_det_leafMatrix {n : ℕ} (M : CNM n) (R : Type*) [CommRing R]
    (k : ℕ) :
    ∀ S : Finset (Fin n × Fin n),
      M.leaves ⊆ S → S ⊆ M.vertices → (S \ M.leaves).card = k →
        (matOf R S).det = (M.leafMatrix R).det := by
  induction k with
  | zero =>
    intro S hLS hSV hk
    have hdiff : S \ M.leaves = ∅ := Finset.card_eq_zero.mp hk
    have hSL : S ⊆ M.leaves := Finset.sdiff_eq_empty_iff_subset.mp hdiff
    rw [Finset.Subset.antisymm hSL hLS, matOf_leaves]
  | succ m ih =>
    intro S hLS hSV hk
    have hne : (S \ M.leaves).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨u, v⟩, huv⟩ := hne
    rcases Finset.mem_sdiff.mp huv with ⟨huvS, huvL⟩
    have huvV : (u, v) ∈ M.vertices := hSV huvS
    have hnotLeaf : ¬ M.isLeaf (u, v) := by
      simpa [CNM.mem_leaves] using huvL
    let j : Fin n := M.perm u
    have hle : v ≤ j := M.le_perm_of_mem huvV
    have hvj_ne : v ≠ j := by
      intro h
      apply hnotLeaf
      exact h ▸ M.isLeaf_perm u
    have hvj_lt : v < j := lt_of_le_of_ne hle hvj_ne
    have huj_leaf : M.isLeaf (u, j) := M.isLeaf_perm u
    have hujL : (u, j) ∈ M.leaves := CNM.mem_leaves.mpr huj_leaf
    have hujV : (u, j) ∈ M.vertices := M.perm_mem_vertices u
    have huj_ne_root : (u, j) ≠ M.root := by
      intro h
      have hj0 : j.val = 0 := by
        have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
        simpa [CNM.root_snd_val] using this
      have hlt : v.val < j.val := hvj_lt
      omega
    have hnoUp : ¬ ∃ r ∈ M.vertices, r.2 = j ∧ r.1 < u := by
      rcases M.nonAmbiguous (u, j) hujV huj_ne_root with ⟨_, hno⟩ | ⟨_, hnoL⟩
      · exact hno
      · exact False.elim (hnoL ⟨(u, v), huvV, rfl, hvj_lt⟩)
    have hcol_iff : ∀ i : Fin n, (i, j) ∈ S ↔ i = u := by
      intro i
      constructor
      · intro hijS
        have hijV : (i, j) ∈ M.vertices := hSV hijS
        have hle_u : i ≤ u := ((CNM.isLeaf_def M (u, j)).mp huj_leaf).2.2 (i, j) hijV rfl
        have hnot_lt : ¬ i < u := fun hlt ↦ hnoUp ⟨(i, j), hijV, rfl, hlt⟩
        exact le_antisymm hle_u (le_of_not_gt hnot_lt)
      · rintro rfl
        exact hLS hujL
    have hdet_eq : (matOf R S).det = (matOf R (S.erase (u, v))).det := by
      have hcol_op := Matrix.det_updateCol_add_smul_self (matOf R S) hvj_ne (-1 : R)
      rw [← hcol_op]
      congr 1
      ext i k
      by_cases hkv : k = v
      · rw [hkv]
        simp only [Matrix.updateCol_self, matOf_apply]
        by_cases hiu : i = u
        · rw [hiu]
          have hujS : (u, j) ∈ S := hLS hujL
          simp [huvS, hujS]
        · have hijS : (i, j) ∉ S := fun h ↦ hiu ((hcol_iff i).mp h)
          have hine : (i, v) ≠ (u, v) := fun h ↦ hiu (congrArg Prod.fst h)
          simp [hijS, Finset.mem_erase, hine]
      · simp [matOf_apply, Finset.mem_erase, hkv]
    rw [hdet_eq]
    refine ih (S.erase (u, v)) ?_ (Finset.Subset.trans (Finset.erase_subset _ _) hSV) ?_
    · intro p hp
      exact Finset.mem_erase.mpr ⟨fun h ↦ huvL (h ▸ hp), hLS hp⟩
    · have hsdiff : S.erase (u, v) \ M.leaves = (S \ M.leaves).erase (u, v) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [hsdiff, Finset.card_erase_of_mem huv, hk]
      omega

/-- The determinant of the binary matrix `M.toMatrix R` of a complete non-ambiguous matrix `M`
over a commutative ring `R` equals the sign of its associated permutation `M.perm`. -/
@[simp]
theorem det_toMatrix {n : ℕ} (M : CNM n) (R : Type*) [CommRing R] :
    (M.toMatrix R).det = M.perm.sign := by
  rw [← matOf_vertices M R,
    det_matOf_eq_det_leafMatrix M R (M.vertices \ M.leaves).card M.vertices
      M.leaves_subset_vertices Finset.Subset.rfl rfl,
    M.leafMatrix_eq_permMatrix R, Matrix.det_permutation]

/-- The integer determinant of `M.toMatrix ℤ` equals the sign of its associated permutation
`M.perm`. -/
theorem det_toMatrix_int {n : ℕ} (M : CNM n) :
    (M.toMatrix ℤ).det = M.perm.sign :=
  M.det_toMatrix ℤ

end Determinant

end CNM

/-! ### Open parity conjecture and small-size verifications (`n = 1, 2, 3`) -/

/-- **Determinant Parity Conjecture** (Chen and Ohlig, `arXiv:2210.11117v2`): for every odd integer
`n > 1`, exactly half of all `n × n` complete non-ambiguous matrices have determinant `1` and half
have determinant `-1`. -/
def DetParityConjecture : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    2 * (Finset.univ.filter fun M : CNM n ↦ (M.toMatrix ℤ).det = 1).card =
      Fintype.card (CNM n) ∧
    2 * (Finset.univ.filter fun M : CNM n ↦ (M.toMatrix ℤ).det = -1).card =
      Fintype.card (CNM n)

/-- Definitional unfolding of `DetParityConjecture`. -/
theorem detParityConjecture_def :
    DetParityConjecture ↔
      ∀ n : ℕ, 1 < n → Odd n →
        2 * (Finset.univ.filter fun M : CNM n ↦ (M.toMatrix ℤ).det = 1).card =
          Fintype.card (CNM n) ∧
        2 * (Finset.univ.filter fun M : CNM n ↦ (M.toMatrix ℤ).det = -1).card =
          Fintype.card (CNM n) := by
  rw [DetParityConjecture]

private lemma root_mem_internals_of_two_le {n : ℕ} (hn : 2 ≤ n) (M : CNM n) :
    M.root ∈ M.internals := by
  let S := M.vertices.erase M.root
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := M.row_nonempty ⟨1, by omega⟩
    refine ⟨(⟨1, by omega⟩, j), Finset.mem_erase.mpr ⟨?_, hj⟩⟩
    intro heq
    have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
    simp only [CNM.root_fst_val] at h1
    omega
  obtain ⟨q, hqS, hmin⟩ := S.exists_min_image (fun p : Fin n × Fin n ↦ p.1.val + p.2.val) hS
  rcases Finset.mem_erase.mp hqS with ⟨hqne, hqmem⟩
  rcases M.nonAmbiguous q hqmem hqne with ⟨⟨r, hr, hr1, hr2⟩, _⟩ | ⟨⟨r, hr, hr2, hr1⟩, _⟩
  · have hlt : r.1.val + r.2.val < q.1.val + q.2.val := by
      have : r.1.val = q.1.val := congrArg Fin.val hr1
      have : r.2.val < q.2.val := hr2
      omega
    have hrNotS : r ∉ S := fun hrS ↦ Nat.not_lt_of_ge (hmin r hrS) hlt
    have hrRoot : r = M.root := by
      by_contra hne
      exact hrNotS (Finset.mem_erase.mpr ⟨hne, hr⟩)
    rw [hrRoot] at hr1 hr2
    exact (M.mem_internals_iff_exists_right M.root_mem_vertices).mpr ⟨q, hqmem, hr1.symm, hr2⟩
  · have hlt : r.1.val + r.2.val < q.1.val + q.2.val := by
      have : r.2.val = q.2.val := congrArg Fin.val hr2
      have : r.1.val < q.1.val := hr1
      omega
    have hrNotS : r ∉ S := fun hrS ↦ Nat.not_lt_of_ge (hmin r hrS) hlt
    have hrRoot : r = M.root := by
      by_contra hne
      exact hrNotS (Finset.mem_erase.mpr ⟨hne, hr⟩)
    rw [hrRoot] at hr1 hr2
    exact (M.mem_internals_iff_exists_down M.root_mem_vertices).mpr ⟨q, hqmem, hr2.symm, hr1⟩

private lemma cnm_one_eq (M : CNM 1) : M = CNM.one := by
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j
  have h1 : (0, 0) = M.root :=
    Prod.ext (Fin.ext M.root_fst_val.symm) (Fin.ext M.root_snd_val.symm)
  exact iff_of_true (h1 ▸ M.root_mem_vertices) (by simp [CNM.one_vertices])

/-- There is a unique `1 × 1` complete non-ambiguous matrix. -/
theorem card_cnm_one : Fintype.card (CNM 1) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨CNM.one, cnm_one_eq⟩

/-- For `n = 1`, the unique `1 × 1` CNM has determinant `1`, and none has determinant `-1`. -/
theorem detParity_one :
    (Finset.univ.filter fun M : CNM 1 ↦ (M.toMatrix ℤ).det = 1).card = 1 ∧
    (Finset.univ.filter fun M : CNM 1 ↦ (M.toMatrix ℤ).det = -1).card = 0 := by
  have huniv : (Finset.univ : Finset (CNM 1)) = {CNM.one} := by
    ext M
    simp [cnm_one_eq M]
  have hdet : (CNM.one.toMatrix ℤ).det = 1 := by
    rw [CNM.det_toMatrix_int, CNM.one_perm]
    rfl
  rw [huniv]
  simp only [Finset.filter_singleton, hdet]
  decide

private lemma not_mem_one_one_of_cnm_two (M : CNM 2) : (1, 1) ∉ M.vertices := by
  intro h11
  have hne : (1, 1) ≠ M.root := by
    intro h
    have h0 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) h
    simp only [CNM.root_fst_val] at h0
    omega
  rcases M.nonAmbiguous (1, 1) h11 hne with ⟨⟨r, hr, hr1, hr2⟩, _⟩ | ⟨⟨r, hr, hr2, hr1⟩, _⟩
  · have hr_eq : r = (1, 0) := by
      rcases r with ⟨r1, r2⟩
      fin_cases r1 <;> fin_cases r2
      · simp at hr1
      · simp at hr1
      · rfl
      · exact False.elim (lt_irrefl _ hr2)
    have h10 : (1, 0) ∈ M.vertices := hr_eq ▸ hr
    have hdown := (M.complete (1, 0) h10).mp ⟨(1, 1), h11, rfl, by decide⟩
    rcases hdown with ⟨q, _, _, hq1⟩
    have hqlt : q.1.val < 2 := q.1.isLt
    have hqgt : 1 < q.1.val := hq1
    omega
  · have hr_eq : r = (0, 1) := by
      rcases r with ⟨r1, r2⟩
      fin_cases r1 <;> fin_cases r2
      · simp at hr2
      · rfl
      · simp at hr2
      · exact False.elim (lt_irrefl _ hr1)
    have h01 : (0, 1) ∈ M.vertices := hr_eq ▸ hr
    have hright := (M.complete (0, 1) h01).mpr ⟨(1, 1), h11, rfl, by decide⟩
    rcases hright with ⟨q, _, _, hq2⟩
    have hqlt : q.2.val < 2 := q.2.isLt
    have hqgt : 1 < q.2.val := hq2
    omega

private lemma mem_vertices_cnm_two (M : CNM 2) (p : Fin 2 × Fin 2) :
    p ∈ M.vertices ↔ p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) := by
  have h11 : (1, 1) ∉ M.vertices := not_mem_one_one_of_cnm_two M
  have h00 : (0, 0) ∈ M.vertices := by
    have hr : (0, 0) = M.root :=
      Prod.ext (Fin.ext M.root_fst_val.symm) (Fin.ext M.root_snd_val.symm)
    exact hr ▸ M.root_mem_vertices
  have h10 : (1, 0) ∈ M.vertices := by
    obtain ⟨j, hj⟩ := M.row_nonempty 1
    fin_cases j
    · exact hj
    · exact False.elim (h11 hj)
  have h01 : (0, 1) ∈ M.vertices := by
    obtain ⟨i, hi⟩ := M.col_nonempty 1
    fin_cases i
    · exact hi
    · exact False.elim (h11 hi)
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma cnm_two_eq (M : CNM 2) : M = CNM.two := by
  ext p
  simp only [mem_vertices_cnm_two, CNM.two_vertices, Finset.mem_insert, Finset.mem_singleton]

/-- There is a unique `2 × 2` complete non-ambiguous matrix. -/
theorem card_cnm_two : Fintype.card (CNM 2) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨CNM.two, cnm_two_eq⟩

/-- For `n = 2`, the unique `2 × 2` CNM has determinant `-1`, and none has determinant `1`. -/
theorem detParity_two :
    (Finset.univ.filter fun M : CNM 2 ↦ (M.toMatrix ℤ).det = 1).card = 0 ∧
    (Finset.univ.filter fun M : CNM 2 ↦ (M.toMatrix ℤ).det = -1).card = 1 := by
  have huniv : (Finset.univ : Finset (CNM 2)) = {CNM.two} := by
    ext M
    simp [cnm_two_eq M]
  have hdet : (CNM.two.toMatrix ℤ).det = -1 := by
    rw [CNM.det_toMatrix_int, CNM.two_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  rw [huniv]
  simp only [Finset.filter_singleton, hdet]
  decide

private def cnm3A : CNM 3 :=
  CNM.ofFinset (by omega) {(0, 0), (0, 1), (0, 2), (1, 0), (2, 1)} (by decide)

private def cnm3B : CNM 3 :=
  CNM.ofFinset (by omega) {(0, 0), (0, 1), (0, 2), (1, 1), (2, 0)} (by decide)

private def cnm3C : CNM 3 :=
  CNM.ofFinset (by omega) {(0, 0), (0, 1), (1, 0), (1, 2), (2, 0)} (by decide)

private def cnm3D : CNM 3 :=
  CNM.ofFinset (by omega) {(0, 0), (0, 2), (1, 0), (1, 1), (2, 0)} (by decide)

private lemma cnm3_exhaustive (M : CNM 3) :
    M = cnm3A ∨ M = cnm3B ∨ M = cnm3C ∨ M = cnm3D := by
  have hroot : M.root ∈ M.internals := root_mem_internals_of_two_le (by omega) M
  have hcardI : M.internals.card = 2 := by simpa using M.card_internals
  have hcardE : (M.internals.erase M.root).card = 1 := by
    rw [Finset.card_erase_of_mem hroot, hcardI]
  obtain ⟨p, hpE⟩ := Finset.card_eq_one.mp hcardE
  have hpI : p ∈ M.internals :=
    Finset.mem_of_mem_erase (hpE ▸ Finset.mem_singleton_self p)
  have hp_ne : p ≠ M.root :=
    Finset.ne_of_mem_erase (hpE ▸ Finset.mem_singleton_self p)
  have hI_eq : M.internals = {M.root, p} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxr : x = M.root
      · exact Or.inl hxr
      · have hxE : x ∈ M.internals.erase M.root := Finset.mem_erase.mpr ⟨hxr, hx⟩
        rw [hpE, Finset.mem_singleton] at hxE
        exact Or.inr hxE
    · rintro (rfl | rfl)
      · exact hroot
      · exact hpI
  have hlt2 : ∀ x ∈ M.internals, x.1.val < 2 ∧ x.2.val < 2 := by
    intro x hx
    have hxV : x ∈ M.vertices := M.internals_subset_vertices hx
    obtain ⟨qR, _, hqR1, hqR2⟩ := (M.mem_internals_iff_exists_right hxV).mp hx
    obtain ⟨qD, _, hqD2, hqD1⟩ := (M.mem_internals_iff_exists_down hxV).mp hx
    have hqR_lt : qR.2.val < 3 := qR.2.isLt
    have hqD_lt : qD.1.val < 3 := qD.1.isLt
    have hR : x.2.val < qR.2.val := hqR2
    have hD : x.1.val < qD.1.val := hqD1
    omega
  obtain ⟨par, hpar, -⟩ := M.existsUnique_parent (M.internals_subset_vertices hpI) hp_ne
  have hparI : par ∈ M.internals := CNM.isParent_mem_internals hpar
  have hpar_ne : par ≠ p := by
    rintro rfl
    rw [CNM.isParent_def] at hpar
    rcases hpar with hL | hU
    · rw [CNM.isLeftParent_def] at hL; exact lt_irrefl _ hL.2.2.2.1
    · rw [CNM.isUpParent_def] at hU; exact lt_irrefl _ hU.2.2.2.1
  have hpar_eq : par = M.root := by
    rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hparI
    exact hparI.resolve_right hpar_ne
  rw [hpar_eq, CNM.isParent_def] at hpar
  have hroot00 : M.root = (0, 0) :=
    Prod.ext (Fin.ext M.root_fst_val) (Fin.ext M.root_snd_val)
  obtain ⟨hp_lt1, hp_lt2⟩ := hlt2 p hpI
  have h00V : (0, 0) ∈ M.vertices := hroot00 ▸ M.root_mem_vertices
  have hcardV : M.vertices.card = 5 := by simpa using M.card_vertices
  rcases hpar with hL | hU
  · rw [CNM.isLeftParent_def] at hL
    have hp_eq : p = (0, 1) := by
      have hp1 : p.1.val = 0 := by
        simpa [hroot00] using congrArg Fin.val hL.2.2.1
      have hp2_gt : 0 < p.2.val := by
        simpa [hroot00] using hL.2.2.2.1
      have hp2 : p.2.val = 1 := by omega
      exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)
    have h01I : (0, 1) ∈ M.internals := hp_eq ▸ hpI
    have h01V : (0, 1) ∈ M.vertices := M.internals_subset_vertices h01I
    obtain ⟨qR, hqRV, hqR1, hqR2⟩ := (M.mem_internals_iff_exists_right h01V).mp h01I
    have h02V : (0, 2) ∈ M.vertices := by
      have hqR_eq : qR = (0, 2) := by
        have hlt : qR.2.val < 3 := qR.2.isLt
        have hgt : 1 < qR.2.val := hqR2
        have hqR2_val : qR.2.val = 2 := by omega
        exact Prod.ext hqR1 (Fin.ext hqR2_val)
      exact hqR_eq ▸ hqRV
    obtain ⟨qD0, hqD0V, hqD02, hqD01⟩ :=
      (M.mem_internals_iff_exists_down (M.internals_subset_vertices hroot)).mp hroot
    obtain ⟨qD1, hqD1V, hqD12, hqD11⟩ :=
      (M.mem_internals_iff_exists_down h01V).mp h01I
    have hqD0_eq : qD0 = (1, 0) ∨ qD0 = (2, 0) := by
      have h2 : qD0.2 = 0 := by simpa [hroot00] using hqD02
      have h1gt : 0 < qD0.1.val := by simpa [hroot00] using hqD01
      have h1lt : qD0.1.val < 3 := qD0.1.isLt
      rcases (by omega : qD0.1.val = 1 ∨ qD0.1.val = 2) with h1 | h1
      · exact Or.inl (Prod.ext (Fin.ext h1) h2)
      · exact Or.inr (Prod.ext (Fin.ext h1) h2)
    have hqD1_eq : qD1 = (1, 1) ∨ qD1 = (2, 1) := by
      have h2 : qD1.2 = 1 := hqD12
      have h1gt : 0 < qD1.1.val := hqD11
      have h1lt : qD1.1.val < 3 := qD1.1.isLt
      rcases (by omega : qD1.1.val = 1 ∨ qD1.1.val = 2) with h1 | h1
      · exact Or.inl (Prod.ext (Fin.ext h1) h2)
      · exact Or.inr (Prod.ext (Fin.ext h1) h2)
    rcases hqD0_eq with h10 | h20 <;> rcases hqD1_eq with h11 | h21
    · exfalso
      have h10V : (1, 0) ∈ M.vertices := h10 ▸ hqD0V
      have h11V : (1, 1) ∈ M.vertices := h11 ▸ hqD1V
      let T : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
      have hsub : T ⊆ M.vertices := by
        intro x hx
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardT : T.card = 5 := by decide
      have heq : M.vertices = T :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardT])).symm
      obtain ⟨j, hj⟩ := M.row_nonempty 2
      rw [heq] at hj
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hj
      rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · left
      ext x
      have h10V : (1, 0) ∈ M.vertices := h10 ▸ hqD0V
      have h21V : (2, 1) ∈ M.vertices := h21 ▸ hqD1V
      have hsub : cnm3A.vertices ⊆ M.vertices := by
        intro y hy
        simp only [cnm3A, CNM.ofFinset_vertices, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardA : cnm3A.vertices.card = 5 := by decide
      have heq : M.vertices = cnm3A.vertices :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardA])).symm
      simp [heq]
    · right; left
      ext x
      have h20V : (2, 0) ∈ M.vertices := h20 ▸ hqD0V
      have h11V : (1, 1) ∈ M.vertices := h11 ▸ hqD1V
      have hsub : cnm3B.vertices ⊆ M.vertices := by
        intro y hy
        simp only [cnm3B, CNM.ofFinset_vertices, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardB : cnm3B.vertices.card = 5 := by decide
      have heq : M.vertices = cnm3B.vertices :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardB])).symm
      simp [heq]
    · exfalso
      have h20V : (2, 0) ∈ M.vertices := h20 ▸ hqD0V
      have h21V : (2, 1) ∈ M.vertices := h21 ▸ hqD1V
      let T : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (0, 2), (2, 0), (2, 1)}
      have hsub : T ⊆ M.vertices := by
        intro x hx
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardT : T.card = 5 := by decide
      have heq : M.vertices = T :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardT])).symm
      obtain ⟨j, hj⟩ := M.row_nonempty 1
      rw [heq] at hj
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hj
      rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  · rw [CNM.isUpParent_def] at hU
    have hp_eq : p = (1, 0) := by
      have hp2 : p.2.val = 0 := by
        simpa [hroot00] using congrArg Fin.val hU.2.2.1
      have hp1_gt : 0 < p.1.val := by
        simpa [hroot00] using hU.2.2.2.1
      have hp1 : p.1.val = 1 := by omega
      exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)
    have h10I : (1, 0) ∈ M.internals := hp_eq ▸ hpI
    have h10V : (1, 0) ∈ M.vertices := M.internals_subset_vertices h10I
    obtain ⟨qD, hqDV, hqD2, hqD1⟩ := (M.mem_internals_iff_exists_down h10V).mp h10I
    have h20V : (2, 0) ∈ M.vertices := by
      have hqD_eq : qD = (2, 0) := by
        have hlt : qD.1.val < 3 := qD.1.isLt
        have hgt : 1 < qD.1.val := hqD1
        have hqD1_val : qD.1.val = 2 := by omega
        exact Prod.ext (Fin.ext hqD1_val) hqD2
      exact hqD_eq ▸ hqDV
    obtain ⟨qR0, hqR0V, hqR01, hqR02⟩ :=
      (M.mem_internals_iff_exists_right (M.internals_subset_vertices hroot)).mp hroot
    obtain ⟨qR1, hqR1V, hqR11, hqR12⟩ :=
      (M.mem_internals_iff_exists_right h10V).mp h10I
    have hqR0_eq : qR0 = (0, 1) ∨ qR0 = (0, 2) := by
      have h1 : qR0.1 = 0 := by simpa [hroot00] using hqR01
      have h2gt : 0 < qR0.2.val := by simpa [hroot00] using hqR02
      have h2lt : qR0.2.val < 3 := qR0.2.isLt
      rcases (by omega : qR0.2.val = 1 ∨ qR0.2.val = 2) with h2 | h2
      · exact Or.inl (Prod.ext h1 (Fin.ext h2))
      · exact Or.inr (Prod.ext h1 (Fin.ext h2))
    have hqR1_eq : qR1 = (1, 1) ∨ qR1 = (1, 2) := by
      have h1 : qR1.1 = 1 := hqR11
      have h2gt : 0 < qR1.2.val := hqR12
      have h2lt : qR1.2.val < 3 := qR1.2.isLt
      rcases (by omega : qR1.2.val = 1 ∨ qR1.2.val = 2) with h2 | h2
      · exact Or.inl (Prod.ext h1 (Fin.ext h2))
      · exact Or.inr (Prod.ext h1 (Fin.ext h2))
    rcases hqR0_eq with h01 | h02 <;> rcases hqR1_eq with h11 | h12
    · exfalso
      have h01V : (0, 1) ∈ M.vertices := h01 ▸ hqR0V
      have h11V : (1, 1) ∈ M.vertices := h11 ▸ hqR1V
      let T : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)}
      have hsub : T ⊆ M.vertices := by
        intro x hx
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardT : T.card = 5 := by decide
      have heq : M.vertices = T :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardT])).symm
      obtain ⟨i, hi⟩ := M.col_nonempty 2
      rw [heq] at hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hi
      rcases hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
    · right; right; left
      ext x
      have h01V : (0, 1) ∈ M.vertices := h01 ▸ hqR0V
      have h12V : (1, 2) ∈ M.vertices := h12 ▸ hqR1V
      have hsub : cnm3C.vertices ⊆ M.vertices := by
        intro y hy
        simp only [cnm3C, CNM.ofFinset_vertices, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardC : cnm3C.vertices.card = 5 := by decide
      have heq : M.vertices = cnm3C.vertices :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardC])).symm
      simp [heq]
    · right; right; right
      ext x
      have h02V : (0, 2) ∈ M.vertices := h02 ▸ hqR0V
      have h11V : (1, 1) ∈ M.vertices := h11 ▸ hqR1V
      have hsub : cnm3D.vertices ⊆ M.vertices := by
        intro y hy
        simp only [cnm3D, CNM.ofFinset_vertices, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardD : cnm3D.vertices.card = 5 := by decide
      have heq : M.vertices = cnm3D.vertices :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardD])).symm
      simp [heq]
    · exfalso
      have h02V : (0, 2) ∈ M.vertices := h02 ▸ hqR0V
      have h12V : (1, 2) ∈ M.vertices := h12 ▸ hqR1V
      let T : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0), (2, 0), (0, 2), (1, 2)}
      have hsub : T ⊆ M.vertices := by
        intro x hx
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcardT : T.card = 5 := by decide
      have heq : M.vertices = T :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcardV, hcardT])).symm
      obtain ⟨i, hi⟩ := M.col_nonempty 1
      rw [heq] at hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hi
      rcases hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h

private lemma univ_cnm_three :
    (Finset.univ : Finset (CNM 3)) = {cnm3A, cnm3B, cnm3C, cnm3D} := by
  ext M
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cnm3_exhaustive M

private lemma cnm3_pairwise_ne :
    cnm3A ≠ cnm3B ∧ cnm3A ≠ cnm3C ∧ cnm3A ≠ cnm3D ∧
    cnm3B ≠ cnm3C ∧ cnm3B ≠ cnm3D ∧ cnm3C ≠ cnm3D := by
  decide

/-- There are exactly `4` complete non-ambiguous matrices of size `3 × 3`. -/
theorem card_cnm_three : Fintype.card (CNM 3) = 4 := by
  rw [← Finset.card_univ, univ_cnm_three]
  rcases cnm3_pairwise_ne with ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩
  rw [Finset.card_insert_of_notMem (by simp [hAB, hAC, hAD])]
  rw [Finset.card_insert_of_notMem (by simp [hBC, hBD])]
  rw [Finset.card_insert_of_notMem (by simp [hCD])]
  rw [Finset.card_singleton]

private lemma det_cnm3A : (cnm3A.toMatrix ℤ).det = 1 := by
  have hp : cnm3A.perm = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i <;> rfl
  rw [CNM.det_toMatrix_int, hp, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  rfl

private lemma det_cnm3B : (cnm3B.toMatrix ℤ).det = -1 := by
  have hp : cnm3B.perm = Equiv.swap 0 2 := by
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i <;> rfl
  rw [CNM.det_toMatrix_int, hp, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
  rfl

private lemma det_cnm3C : (cnm3C.toMatrix ℤ).det = 1 := by
  have hp : cnm3C.perm = Equiv.swap 0 1 * Equiv.swap 1 2 := by
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i <;> rfl
  rw [CNM.det_toMatrix_int, hp, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  rfl

private lemma det_cnm3D : (cnm3D.toMatrix ℤ).det = -1 := by
  have hp : cnm3D.perm = Equiv.swap 0 2 := by
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i <;> rfl
  rw [CNM.det_toMatrix_int, hp, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
  rfl

/-- Of the four `3 × 3` complete non-ambiguous matrices, two have determinant `1` and two have
determinant `-1`. -/
theorem detParity_three :
    (Finset.univ.filter fun M : CNM 3 ↦ (M.toMatrix ℤ).det = 1).card = 2 ∧
    (Finset.univ.filter fun M : CNM 3 ↦ (M.toMatrix ℤ).det = -1).card = 2 := by
  rcases cnm3_pairwise_ne with ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩
  rw [univ_cnm_three]
  constructor
  · have hf :
        ({cnm3A, cnm3B, cnm3C, cnm3D} : Finset (CNM 3)).filter
          (fun M ↦ (M.toMatrix ℤ).det = 1) = {cnm3A, cnm3C} := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hdet⟩
        · exact Or.inl rfl
        · rw [det_cnm3B] at hdet; omega
        · exact Or.inr rfl
        · rw [det_cnm3D] at hdet; omega
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, det_cnm3A⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), det_cnm3C⟩
    rw [hf, Finset.card_pair hAC]
  · have hf :
        ({cnm3A, cnm3B, cnm3C, cnm3D} : Finset (CNM 3)).filter
          (fun M ↦ (M.toMatrix ℤ).det = -1) = {cnm3B, cnm3D} := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hdet⟩
        · rw [det_cnm3A] at hdet; omega
        · exact Or.inl rfl
        · rw [det_cnm3C] at hdet; omega
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), det_cnm3B⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), det_cnm3D⟩
    rw [hf, Finset.card_pair hBD]

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
