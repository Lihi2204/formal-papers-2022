module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14100.Defs
public import PaperLib.NumberTheory.NumericalSemigroup.SmallEmbeddingDim

import Mathlib.Tactic.FinCases

/-!
# Row-Factorization Matrices and Extremal Gap Parameters

This module formalizes the basic theory of row-factorization (RF-)matrices, Proposition 1, the
extremal non-membership parameters `lambdaVal` ($\lambda_{ij}$), `bigLambdaVal` ($\Lambda_{ij}$),
and `lambdaMultiset` ($\Lambda$), the refutation and sharp repair of the claimed bound
$\lambda_{ij} \ge 2$, and the embedding-dimension-4 type bound $t(S) \le 25$ from Alessio
Moscariello, *"On the boundedness of the type of an almost Gorenstein monomial curve in
$\mathbb{A}^5$"* (`arXiv:2208.14100`).

## Main declarations

- `IsRFMatrix.diag_eq_neg_one`, `exists_rfMatrix_nonneg_diag_of_mem`,
  `mem_iff_exists_rfMatrix_nonneg_diag`, `exists_rfMatrix_of_mem_pseudoFrobeniusSet`,
  `mem_pseudoFrobeniusSet_iff_exists_rfMatrix`: diagonal characterization and existence of
  RF-matrices for semigroup elements and pseudo-Frobenius numbers.
- `prop1_mul_eq_zero`, `prop1_zero_card_ge`: complementary zero entries for RF-matrices of
  dual pseudo-Frobenius numbers `f` and `F(S) - f`.
- `not_two_le_lambdaVal`, `one_le_lambdaVal`, `lambdaMultiset_card`, `remark_lambda`:
  disproof of `2 ≤ lambdaVal` on `⟨5, 6, 7, 8, 9⟩`, sharp lower bound `1 ≤ lambdaVal`,
  cardinality `e * (e - 1)`, and uniqueness of pseudo-Frobenius realizations in `lambdaMultiset`.
- `remark_e4_mem_lambda`, `remark_e4_type_bounded`: embedding-dimension-4 membership in
  `lambdaMultiset` and type bound `S.numericalType ≤ 25`.

## Source correspondence

- `main.tex` lines 115–149 (`arXiv:2208.14100`):
  - Lines 119–121: `IsRFMatrix.diag_eq_neg_one`, `exists_rfMatrix_nonneg_diag_of_mem`,
    `mem_iff_exists_rfMatrix_nonneg_diag`, `exists_rfMatrix_of_mem_pseudoFrobeniusSet`,
    `mem_pseudoFrobeniusSet_iff_exists_rfMatrix`.
  - Lines 133–136: `prop1_mul_eq_zero`, `prop1_zero_card_ge`.
  - Lines 139–144: `not_two_le_lambdaVal`, `one_le_lambdaVal`,
    `lambdaMultiset_card`, `remark_lambda`.
  - Lines 146–148: `remark_e4_mem_lambda`, `remark_e4_type_bounded`.

## Formalization Notes

- On `main.tex:139`, the paper asserts $\lambda_{ij} \ge 2$ for every $i \ne j$. This fails even
  for almost symmetric numerical semigroups of embedding dimension $5$, e.g.
  $S = \langle 5, 6, 7, 8, 9 \rangle$ with $\lambda_{0,3} = 1$ (`not_two_le_lambdaVal`); the sharp
  general lower bound is $\lambda_{ij} \ge 1$ (`one_le_lambdaVal`).
- On `main.tex:141–144`, the characterization of $k g_j - g_i \in PF(S)$
  requires $g_j \in S$ (part of the standing assumption that $g_1, \dots, g_e$ generate $S$).
-/

public section

namespace Papers.arxiv_2208_14100

section Helpers

private lemma mem_closure_range_iff {e : ℕ} {g : Fin e → ℕ} {x : ℕ} :
    x ∈ AddSubmonoid.closure (Set.range g) ↔ ∃ c : Fin e → ℕ, ∑ j : Fin e, c j * g j = x := by
  classical
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
      simp
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      refine ⟨ca + cb, ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hca, hcb]
  · rintro ⟨c, rfl⟩
    have hg_mem : ∀ j : Fin e, g j ∈ AddSubmonoid.closure (Set.range g) := fun j ↦
      AddSubmonoid.subset_closure ⟨j, rfl⟩
    exact AddSubmonoid.sum_mem _ fun j _ ↦ by
      simpa [smul_eq_mul] using (AddSubmonoid.closure (Set.range g)).nsmul_mem (hg_mem j) (c j)

private lemma sum_update_sub_one_add {e : ℕ} (c : Fin e → ℕ) (g : Fin e → ℕ) {i : Fin e}
    (hci : 0 < c i) :
    (∑ j : Fin e, (if j = i then c i - 1 else c j) * g j) + g i =
      ∑ j : Fin e, c j * g j := by
  classical
  have hL :
      (∑ j : Fin e, (if j = i then c i - 1 else c j) * g j) =
        (c i - 1) * g i + ∑ j ∈ Finset.univ.erase i, c j * g j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]
  have hR : ∑ j : Fin e, c j * g j = c i * g i + ∑ j ∈ Finset.univ.erase i, c j * g j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hsub : (c i - 1) * g i + g i = c i * g i := by
    calc (c i - 1) * g i + g i = (c i - 1 + 1) * g i := by ring
      _ = c i * g i := by rw [Nat.sub_add_cancel hci]
  rw [hL, hR]
  linarith

private lemma card_offDiag_fin (e : ℕ) :
    (Finset.univ.filter fun p : Fin e × Fin e ↦ p.1 ≠ p.2).card = e * (e - 1) := by
  let diag : Finset (Fin e × Fin e) := Finset.univ.image fun i : Fin e ↦ (i, i)
  have hflt : (Finset.univ.filter fun p : Fin e × Fin e ↦ p.1 ≠ p.2) = Finset.univ \ diag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, Prod.mk.injEq, diag]
    exact ⟨fun hij ⟨x, hx1, hx2⟩ ↦ hij (hx1.symm.trans hx2), fun h hij ↦ h ⟨i, rfl, hij⟩⟩
  have hdiag_card : diag.card = e := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_univ, Fintype.card_fin]
  rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ diag), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, hdiag_card, Nat.mul_sub_one]

end Helpers

section RFMatrixCharacterizations

/-- Every diagonal entry of an RF-matrix for a pseudo-Frobenius number equals `-1`, provided
each generator `g i` belongs to `S` and is strictly positive. -/
theorem IsRFMatrix.diag_eq_neg_one {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A : Matrix (Fin e) (Fin e) ℤ} (hA : IsRFMatrix S g f A)
    (hg_mem : ∀ i, g i ∈ S ∧ 0 < g i) (hf : f ∈ S.pseudoFrobeniusSet) :
    ∀ i : Fin e, A i i = -1 := by
  intro i
  rw [AddSubmonoid.mem_pseudoFrobeniusSet_iff] at hf
  rcases lt_trichotomy (A i i) (-1) with hlt | heq | hgt
  · let k : ℕ := (-(A i i + 1)).toNat
    have hk_pos : 0 < k := by omega
    have hk_cast : (k : ℤ) = -(A i i + 1) := Int.toNat_of_nonneg (by omega)
    have hkg_mem : k * g i ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem (hg_mem i).1 k
    have hkg_ne : k * g i ≠ 0 := Nat.mul_ne_zero hk_pos.ne' (hg_mem i).2.ne'
    obtain ⟨t, htS, ht_eq⟩ := hf.2 (k * g i) hkg_mem hkg_ne
    refine absurd ?_ (hA.sub_diag_succ_notMem i t htS)
    push_cast at ht_eq
    rw [hk_cast] at ht_eq
    linarith
  · exact heq
  · have hnn : 0 ≤ A i i := by omega
    obtain ⟨s, hsS, hs_eq⟩ := hA.sub_diag_mem i
    let k : ℕ := (A i i).toNat
    have hk_cast : (k : ℤ) = A i i := Int.toNat_of_nonneg hnn
    have hmem : s + k * g i ∈ S :=
      S.add_mem hsS (by simpa [smul_eq_mul] using S.nsmul_mem (hg_mem i).1 k)
    refine absurd ?_ (hf.1 (s + k * g i) hmem)
    push_cast
    rw [hk_cast]
    linarith

/-- Any element `f ∈ S` admits an RF-matrix with nonnegative diagonal entries. -/
theorem exists_rfMatrix_nonneg_diag_of_mem {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ}
    {f : ℤ} (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i, 0 < g i)
    (hf : ∃ s ∈ S, (s : ℤ) = f) :
    ∃ A : Matrix (Fin e) (Fin e) ℤ, IsRFMatrix S g f A ∧ ∀ i : Fin e, 0 ≤ A i i := by
  classical
  obtain ⟨s₀, hs₀, rfl⟩ := hf
  let P : Fin e → ℕ → Prop := fun i k ↦ ∃ t ∈ S, t + k * g i = s₀
  let k : Fin e → ℕ := fun i ↦ Nat.findGreatest (P i) s₀
  have hk_spec : ∀ i, P i (k i) := fun i ↦
    Nat.findGreatest_spec (P := P i) (Nat.zero_le s₀) ⟨s₀, hs₀, by simp⟩
  have hk_not_succ : ∀ i, ¬ P i (k i + 1) := fun i ⟨t, htS, ht⟩ ↦ by
    have hle : k i + 1 ≤ s₀ := by
      have h1 : 1 ≤ g i := hg_pos i
      nlinarith
    have hle_k : k i + 1 ≤ Nat.findGreatest (P i) s₀ :=
      Nat.le_findGreatest hle ⟨t, htS, ht⟩
    change k i + 1 ≤ k i at hle_k
    omega
  let t : Fin e → ℕ := fun i ↦ Classical.choose (hk_spec i)
  have ht_spec : ∀ i, t i ∈ S ∧ t i + k i * g i = s₀ := fun i ↦
    Classical.choose_spec (hk_spec i)
  have hc_ex : ∀ i, ∃ c : Fin e → ℕ, ∑ j : Fin e, c j * g j = t i := fun i ↦
    mem_closure_range_iff.mp (hg_gen.symm ▸ (ht_spec i).1)
  let c : Fin e → Fin e → ℕ := fun i ↦ Classical.choose (hc_ex i)
  have hc_eq : ∀ i, ∑ j : Fin e, c i j * g j = t i := fun i ↦
    Classical.choose_spec (hc_ex i)
  have hcii : ∀ i, c i i = 0 := fun i ↦ by
    by_contra hne
    have hpos : 0 < c i i := Nat.pos_of_ne_zero hne
    let t' : ℕ := ∑ j : Fin e, (if j = i then c i i - 1 else c i j) * g j
    have ht'S : t' ∈ S := hg_gen ▸ mem_closure_range_iff.mpr ⟨_, rfl⟩
    have ht'_add : t' + g i = t i := (sum_update_sub_one_add (c i) g hpos).trans (hc_eq i)
    have hP : P i (k i + 1) := ⟨t', ht'S, by
      calc t' + (k i + 1) * g i = (t' + g i) + k i * g i := by ring
        _ = t i + k i * g i := by rw [ht'_add]
        _ = s₀ := (ht_spec i).2⟩
    exact hk_not_succ i hP
  let A : Matrix (Fin e) (Fin e) ℤ :=
    Matrix.of fun i j ↦ if j = i then (k i : ℤ) else (c i j : ℤ)
  refine ⟨A, ?_, fun i ↦ by simp [A]⟩
  rw [isRFMatrix_iff]
  intro i
  refine ⟨⟨t i, (ht_spec i).1, ?_⟩, ?_, ?_, ?_⟩
  · have ht_int : (t i : ℤ) + (k i : ℤ) * (g i : ℤ) = (s₀ : ℤ) := by
      exact_mod_cast (ht_spec i).2
    simp only [A, Matrix.of_apply, ↓reduceIte]
    linarith
  · intro s hs hseq
    apply hk_not_succ i
    refine ⟨s, hs, ?_⟩
    simp only [A, Matrix.of_apply, ↓reduceIte] at hseq
    zify
    linarith
  · intro j hji
    simp [A, hji]
  · have hsum : ∑ j : Fin e, A i j * (g j : ℤ) =
        (k i : ℤ) * (g i : ℤ) + ∑ j : Fin e, (c i j : ℤ) * (g j : ℤ) := by
      have hA_split : ∀ j : Fin e,
          A i j * (g j : ℤ) =
            (if j = i then (k i : ℤ) * (g i : ℤ) else 0) + (c i j : ℤ) * (g j : ℤ) := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp [A, hcii j]
        · simp [A, hji]
      simp_rw [hA_split, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum]
    have hc_int : ∑ j : Fin e, (c i j : ℤ) * (g j : ℤ) = (t i : ℤ) := by
      exact_mod_cast hc_eq i
    have ht_int : (t i : ℤ) + (k i : ℤ) * (g i : ℤ) = (s₀ : ℤ) := by
      exact_mod_cast (ht_spec i).2
    linarith

/-- For `0 < e`, `f ∈ S` if and only if `f` admits an RF-matrix with nonnegative diagonal. -/
theorem mem_iff_exists_rfMatrix_nonneg_diag {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ}
    {f : ℤ} (he : 0 < e) (hg_gen : AddSubmonoid.closure (Set.range g) = S)
    (hg_pos : ∀ i, 0 < g i) :
    (∃ s ∈ S, (s : ℤ) = f) ↔
      ∃ A : Matrix (Fin e) (Fin e) ℤ, IsRFMatrix S g f A ∧ ∀ i : Fin e, 0 ≤ A i i := by
  constructor
  · exact exists_rfMatrix_nonneg_diag_of_mem hg_gen hg_pos
  · rintro ⟨A, hA, hdiag⟩
    let i : Fin e := ⟨0, he⟩
    obtain ⟨s, hsS, hs_eq⟩ := hA.sub_diag_mem i
    have hg_mem : g i ∈ S := hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩
    refine ⟨s + (A i i).toNat * g i,
      S.add_mem hsS (by simpa [smul_eq_mul] using S.nsmul_mem hg_mem _), ?_⟩
    have hcast : ((A i i).toNat : ℤ) = A i i := Int.toNat_of_nonneg (hdiag i)
    push_cast
    rw [hcast]
    linarith

/-- Every pseudo-Frobenius number `f ∈ S.pseudoFrobeniusSet` admits an RF-matrix. -/
theorem exists_rfMatrix_of_mem_pseudoFrobeniusSet {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ}
    {f : ℤ} (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i, 0 < g i)
    (hf : f ∈ S.pseudoFrobeniusSet) :
    ∃ A : Matrix (Fin e) (Fin e) ℤ, IsRFMatrix S g f A := by
  classical
  rw [AddSubmonoid.mem_pseudoFrobeniusSet_iff] at hf
  have ht_ex : ∀ i : Fin e, ∃ t ∈ S, (t : ℤ) = f + (g i : ℤ) := fun i ↦
    hf.2 (g i) (hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩) (hg_pos i).ne'
  let t : Fin e → ℕ := fun i ↦ Classical.choose (ht_ex i)
  have ht_spec : ∀ i, t i ∈ S ∧ (t i : ℤ) = f + (g i : ℤ) := fun i ↦
    Classical.choose_spec (ht_ex i)
  have hc_ex : ∀ i, ∃ c : Fin e → ℕ, ∑ j : Fin e, c j * g j = t i := fun i ↦
    mem_closure_range_iff.mp (hg_gen.symm ▸ (ht_spec i).1)
  let c : Fin e → Fin e → ℕ := fun i ↦ Classical.choose (hc_ex i)
  have hc_eq : ∀ i, ∑ j : Fin e, c i j * g j = t i := fun i ↦
    Classical.choose_spec (hc_ex i)
  have hcii : ∀ i, c i i = 0 := fun i ↦ by
    by_contra hne
    have hpos : 0 < c i i := Nat.pos_of_ne_zero hne
    let t' : ℕ := ∑ j : Fin e, (if j = i then c i i - 1 else c i j) * g j
    have ht'S : t' ∈ S := hg_gen ▸ mem_closure_range_iff.mpr ⟨_, rfl⟩
    have ht'_add : t' + g i = t i := (sum_update_sub_one_add (c i) g hpos).trans (hc_eq i)
    refine hf.1 t' ht'S ?_
    have h1 : (t' : ℤ) + (g i : ℤ) = (t i : ℤ) := by exact_mod_cast ht'_add
    have h2 := (ht_spec i).2
    linarith
  let A : Matrix (Fin e) (Fin e) ℤ :=
    Matrix.of fun i j ↦ if j = i then (-1 : ℤ) else (c i j : ℤ)
  refine ⟨A, ?_⟩
  rw [isRFMatrix_iff]
  intro i
  refine ⟨⟨t i, (ht_spec i).1, ?_⟩, ?_, ?_, ?_⟩
  · simp only [A, Matrix.of_apply, ↓reduceIte]
    linarith [(ht_spec i).2]
  · intro s hs hseq
    simp only [A, Matrix.of_apply, ↓reduceIte] at hseq
    exact hf.1 s hs (by linarith)
  · intro j hji
    simp [A, hji]
  · have hsum : ∑ j : Fin e, A i j * (g j : ℤ) =
        -(g i : ℤ) + ∑ j : Fin e, (c i j : ℤ) * (g j : ℤ) := by
      have hA_split : ∀ j : Fin e,
          A i j * (g j : ℤ) =
            (if j = i then -(g i : ℤ) else 0) + (c i j : ℤ) * (g j : ℤ) := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp [A, hcii j]
        · simp [A, hji]
      simp_rw [hA_split, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum]
    have hc_int : ∑ j : Fin e, (c i j : ℤ) * (g j : ℤ) = (t i : ℤ) := by
      exact_mod_cast hc_eq i
    linarith [(ht_spec i).2]

/-- For `0 < e`, `f ∈ S.pseudoFrobeniusSet` if and only if `f` admits an RF-matrix with diagonal
entries all equal to `-1`. -/
theorem mem_pseudoFrobeniusSet_iff_exists_rfMatrix {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ}
    {f : ℤ} (he : 0 < e) (hg_gen : AddSubmonoid.closure (Set.range g) = S)
    (hg_pos : ∀ i, 0 < g i) :
    f ∈ S.pseudoFrobeniusSet ↔
      ∃ A : Matrix (Fin e) (Fin e) ℤ, IsRFMatrix S g f A ∧ ∀ i : Fin e, A i i = -1 := by
  constructor
  · intro hf
    obtain ⟨A, hA⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hf
    have hg_mem : ∀ i, g i ∈ S ∧ 0 < g i := fun i ↦
      ⟨hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩, hg_pos i⟩
    exact ⟨A, hA, hA.diag_eq_neg_one hg_mem hf⟩
  · rintro ⟨A, hA, hdiag⟩
    rw [AddSubmonoid.mem_pseudoFrobeniusSet_iff]
    refine ⟨?_, ?_⟩
    · intro s hs heq
      let i : Fin e := ⟨0, he⟩
      have hnot := hA.sub_diag_succ_notMem i s hs
      rw [hdiag i] at hnot
      exact hnot (by linarith)
    · intro s hs hs0
      obtain ⟨c, hc⟩ := mem_closure_range_iff.mp (hg_gen.symm ▸ hs)
      have hci : ∃ i : Fin e, 0 < c i := by
        by_contra hnot
        push Not at hnot
        have hsum0 : ∑ i : Fin e, c i * g i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [Nat.eq_zero_of_le_zero (hnot i)]
        exact hs0 (hc.symm.trans hsum0)
      obtain ⟨i, hci_pos⟩ := hci
      let s' : ℕ := ∑ j : Fin e, (if j = i then c i - 1 else c j) * g j
      have hs'S : s' ∈ S := hg_gen ▸ mem_closure_range_iff.mpr ⟨_, rfl⟩
      have hs'_add : s' + g i = s := (sum_update_sub_one_add c g hci_pos).trans hc
      obtain ⟨r, hrS, hr_eq⟩ := hA.sub_diag_mem i
      rw [hdiag i] at hr_eq
      refine ⟨r + s', S.add_mem hrS hs'S, ?_⟩
      have hs'_int : (s' : ℤ) + (g i : ℤ) = (s : ℤ) := by exact_mod_cast hs'_add
      push_cast
      linarith

end RFMatrixCharacterizations

section PropositionOne

/-- Complementary off-diagonal zeros: if `A` and `B` are RF-matrices for `f ∈ PF(S)` and
`F(S) - f ∈ PF(S)` respectively (for a numerical semigroup `S` with positive generators
`g i ∈ S`), then `A i j * B j i = 0` for all `i ≠ j`. -/
theorem prop1_mul_eq_zero {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A B : Matrix (Fin e) (Fin e) ℤ} (hS : S.IsNumericalSemigroup)
    (hg_mem : ∀ i, g i ∈ S ∧ 0 < g i) (hf : f ∈ S.pseudoFrobeniusSet)
    (hFf : S.numericalFrobenius - f ∈ S.pseudoFrobeniusSet)
    (hA : IsRFMatrix S g f A) (hB : IsRFMatrix S g (S.numericalFrobenius - f) B) :
    ∀ i j : Fin e, i ≠ j → A i j * B j i = 0 := by
  intro i j hij
  by_contra hne
  have hA_pos : 1 ≤ A i j := by
    have hnn := hA.nonneg_of_ne hij.symm
    have ha0 : A i j ≠ 0 := left_ne_zero_of_mul hne
    omega
  have hB_pos : 1 ≤ B j i := by
    have hnn := hB.nonneg_of_ne hij
    have hb0 : B j i ≠ 0 := right_ne_zero_of_mul hne
    omega
  have hAdiag := hA.diag_eq_neg_one hg_mem hf i
  have hBdiag := hB.diag_eq_neg_one hg_mem hFf j
  have hcoeff_nn : ∀ k : Fin e, 0 ≤ A i k + B j k := by
    intro k
    by_cases hki : k = i
    · subst hki; linarith
    · by_cases hkj : k = j
      · subst hkj; linarith
      · exact add_nonneg (hA.nonneg_of_ne hki) (hB.nonneg_of_ne hkj)
  let s : ℕ := ∑ k : Fin e, (A i k + B j k).toNat * g k
  have hsS : s ∈ S := by
    refine S.sum_mem fun k _ ↦ ?_
    simpa [smul_eq_mul] using S.nsmul_mem (hg_mem k).1 _
  have hs_eq : (s : ℤ) = S.numericalFrobenius := by
    have hsum_cast : (s : ℤ) = ∑ k : Fin e, (A i k + B j k) * (g k : ℤ) := by
      push_cast [s]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.toNat_of_nonneg (hcoeff_nn k)]
    rw [hsum_cast]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hA.row_sum_eq i, hB.row_sum_eq j]
    ring
  exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp
    (AddSubmonoid.numericalFrobenius_mem_pseudoFrobeniusSet hS)).1 s hsS hs_eq

/-- Lower bound on zero entries: for RF-matrices `A` of `f ∈ PF(S)` and `B` of
`F(S) - f ∈ PF(S)` (for a numerical semigroup `S` with positive generators `g i ∈ S`), the
total number of zero entries across `A` and `B` is at least `e * (e - 1)`. -/
theorem prop1_zero_card_ge {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A B : Matrix (Fin e) (Fin e) ℤ} (hS : S.IsNumericalSemigroup)
    (hg_mem : ∀ i, g i ∈ S ∧ 0 < g i) (hf : f ∈ S.pseudoFrobeniusSet)
    (hFf : S.numericalFrobenius - f ∈ S.pseudoFrobeniusSet)
    (hA : IsRFMatrix S g f A) (hB : IsRFMatrix S g (S.numericalFrobenius - f) B) :
    e * (e - 1) ≤
      (Finset.univ.filter fun p : Fin e × Fin e ↦ A p.1 p.2 = 0).card +
        (Finset.univ.filter fun p : Fin e × Fin e ↦ B p.1 p.2 = 0).card := by
  let off : Finset (Fin e × Fin e) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let zA : Finset (Fin e × Fin e) := Finset.univ.filter fun p ↦ A p.1 p.2 = 0
  let zB : Finset (Fin e × Fin e) := Finset.univ.filter fun p ↦ B p.1 p.2 = 0
  have hsub : off ⊆ zA ∪ zB.image Prod.swap := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hmul := prop1_mul_eq_zero hS hg_mem hf hFf hA hB p.1 p.2 hne
    rcases mul_eq_zero.mp hmul with hA0 | hB0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hA0⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.2, p.1), ?_, by simp⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0⟩
  calc e * (e - 1) = off.card := (card_offDiag_fin e).symm
    _ ≤ (zA ∪ zB.image Prod.swap).card := Finset.card_le_card hsub
    _ ≤ zA.card + (zB.image Prod.swap).card := Finset.card_union_le zA (zB.image Prod.swap)
    _ ≤ zA.card + zB.card :=
      Nat.add_le_add_left Finset.card_image_le zA.card

end PropositionOne

section LambdaAndErratum

private lemma closure_56789_eq_deltaSemigroup :
    AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) = AddSubmonoid.deltaSemigroup 4 := by
  have hmin : (AddSubmonoid.deltaSemigroup 4).minimalGenerators = ({5, 6, 7, 8, 9} : Set ℕ) := by
    rw [AddSubmonoid.minimalGenerators_deltaSemigroup 4]
    ext n
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [← hmin, AddSubmonoid.closure_minimalGenerators]

/-- Disproof of the lower bound `2 ≤ lambdaVal S g i j`: on the almost symmetric numerical
semigroup `⟨5, 6, 7, 8, 9⟩` of embedding dimension `5` with injective minimal generator tuple
`g = ![5, 6, 7, 8, 9]`, we have `(0 : Fin 5) ≠ 3` and `lambdaVal S g 0 3 = 1`. -/
theorem not_two_le_lambdaVal :
    let S : AddSubmonoid ℕ := AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ)
    let g : Fin 5 → ℕ := ![5, 6, 7, 8, 9]
    S.IsNumericalSemigroup ∧ S.IsAlmostSymmetricNumerical ∧ S.embeddingDimension = 5 ∧
      Set.range g = S.minimalGenerators ∧ Function.Injective g ∧
      (0 : Fin 5) ≠ 3 ∧ lambdaVal S g 0 3 = 1 ∧ ¬ 2 ≤ lambdaVal S g 0 3 := by
  dsimp only
  have hS_eq := closure_56789_eq_deltaSemigroup
  have hmin : (AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ)).minimalGenerators =
      ({5, 6, 7, 8, 9} : Set ℕ) := by
    rw [hS_eq, AddSubmonoid.minimalGenerators_deltaSemigroup 4]
    ext n
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hrange : Set.range (![5, 6, 7, 8, 9] : Fin 5 → ℕ) =
      (AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ)).minimalGenerators := by
    rw [hmin]
    ext n
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hinj : Function.Injective (![5, 6, 7, 8, 9] : Fin 5 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have he : (AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ)).embeddingDimension = 5 := by
    rw [AddSubmonoid.embeddingDimension_def, hmin]
    have hfin : ({5, 6, 7, 8, 9} : Set ℕ) = ↑({5, 6, 7, 8, 9} : Finset ℕ) := by simp
    rw [hfin, Set.ncard_coe_finset]
    decide
  have hlam : lambdaVal (AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ)) ![5, 6, 7, 8, 9] 0 3 =
      1 := by
    have hg0 : (![5, 6, 7, 8, 9] : Fin 5 → ℕ) 0 = 5 := rfl
    have hg3 : (![5, 6, 7, 8, 9] : Fin 5 → ℕ) 3 = 8 := rfl
    rw [lambdaVal_def, hS_eq, hg0, hg3]
    let A : Set ℕ :=
      {k : ℕ | ∀ s ∈ AddSubmonoid.deltaSemigroup 4, (s : ℤ) ≠ (k : ℤ) * 8 - 5}
    have h1 : 1 ∈ A := by
      intro s hs
      rw [AddSubmonoid.mem_deltaSemigroup_iff] at hs
      omega
    have hle : ∀ k ∈ A, k ≤ 1 := by
      intro k hk
      by_contra! hgt
      have hmem : k * 8 - 5 ∈ AddSubmonoid.deltaSemigroup 4 :=
        AddSubmonoid.mem_deltaSemigroup_iff.mpr (Or.inr (by omega))
      refine hk (k * 8 - 5) hmem ?_
      omega
    exact le_antisymm (csSup_le ⟨1, h1⟩ hle) (le_csSup ⟨1, hle⟩ h1)
  refine ⟨?_, ?_, he, hrange, hinj, by decide, hlam, by omega⟩
  · rw [hS_eq]
    exact AddSubmonoid.isNumericalSemigroup_deltaSemigroup 4
  · rw [hS_eq]
    exact AddSubmonoid.isAlmostSymmetricNumerical_deltaSemigroup 4

/-- Sharp lower bound and extremal characterization for `lambdaVal`: for any injective subset `g`
of minimal generators of a numerical semigroup `S` and `i ≠ j`, the non-membership set defining
`lambdaVal S g i j` is bounded above, `1 ≤ lambdaVal S g i j`,
`lambdaVal S g i j * g j - g i ∉ S`, and `(lambdaVal S g i j + 1) * g j - g i ∈ S`. -/
theorem one_le_lambdaVal {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {i j : Fin e}
    (hS : S.IsNumericalSemigroup) (hg_sub : Set.range g ⊆ S.minimalGenerators)
    (hg_inj : Function.Injective g) (hij : i ≠ j) :
    BddAbove {k : ℕ | ∀ s ∈ S, (s : ℤ) ≠ (k : ℤ) * (g j : ℤ) - (g i : ℤ)} ∧
      1 ≤ lambdaVal S g i j ∧
      (∀ s ∈ S, (s : ℤ) ≠ (lambdaVal S g i j : ℤ) * (g j : ℤ) - (g i : ℤ)) ∧
      ∃ s ∈ S, (s : ℤ) = ((lambdaVal S g i j + 1 : ℕ) : ℤ) * (g j : ℤ) - (g i : ℤ) := by
  let A : Set ℕ := {k : ℕ | ∀ s ∈ S, (s : ℤ) ≠ (k : ℤ) * (g j : ℤ) - (g i : ℤ)}
  have hgi_mg : S.IsMinimalGenerator (g i) :=
    (AddSubmonoid.mem_minimalGenerators_iff S).mp (hg_sub ⟨i, rfl⟩)
  have hgj_mg : S.IsMinimalGenerator (g j) :=
    (AddSubmonoid.mem_minimalGenerators_iff S).mp (hg_sub ⟨j, rfl⟩)
  rw [AddSubmonoid.isMinimalGenerator_iff] at hgi_mg hgj_mg
  have hbdd : BddAbove A := by
    refine ⟨S.numericalConductor + g i, fun k hk ↦ ?_⟩
    by_contra! hgt
    have hgj_ge : 1 ≤ g j := hgj_mg.2.1
    have hmul : k ≤ k * g j := Nat.le_mul_of_pos_right k hgj_ge
    have hge_c : S.numericalConductor ≤ k * g j - g i := by omega
    have hmem : k * g j - g i ∈ S := AddSubmonoid.mem_of_numericalConductor_le hS hge_c
    refine hk (k * g j - g i) hmem ?_
    have hle : g i ≤ k * g j := by omega
    zify [hle]
  have h1_mem : 1 ∈ A := by
    intro s hs heq
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hij (hg_inj (by omega))
    · exact hgj_mg.2.2 s hs (g i) hgi_mg.1 (Nat.pos_of_ne_zero hs0) hgi_mg.2.1 (by omega)
  have hle1 : 1 ≤ lambdaVal S g i j := by
    rw [lambdaVal_def]
    exact le_csSup hbdd h1_mem
  have hnot : ∀ s ∈ S, (s : ℤ) ≠ (lambdaVal S g i j : ℤ) * (g j : ℤ) - (g i : ℤ) := by
    rw [lambdaVal_def]
    exact Nat.sSup_mem ⟨1, h1_mem⟩ hbdd
  have hsucc : ∃ s ∈ S, (s : ℤ) = ((lambdaVal S g i j + 1 : ℕ) : ℤ) * (g j : ℤ) - (g i : ℤ) := by
    by_contra hnone
    push Not at hnone
    have hmem_succ : lambdaVal S g i j + 1 ∈ A := by simpa [A] using hnone
    have hle_succ : lambdaVal S g i j + 1 ≤ sSup A := le_csSup hbdd hmem_succ
    rw [← lambdaVal_def] at hle_succ
    omega
  exact ⟨hbdd, hle1, hnot, hsucc⟩

/-- The multiset `lambdaMultiset S g` has cardinality `e * (e - 1)`. -/
theorem lambdaMultiset_card (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) :
    (lambdaMultiset S g).card = e * (e - 1) := by
  rw [lambdaMultiset_def, Multiset.card_map, Finset.card_val, card_offDiag_fin]

/-- Uniqueness of pseudo-Frobenius realizations of the form `k * g j - g i`: if `g j ∈ S`,
`0 < g j`, `i ≠ j`, and `(k : ℤ) * (g j : ℤ) - (g i : ℤ) ∈ S.pseudoFrobeniusSet`, then
`k = lambdaVal S g i j`, the element equals `bigLambdaVal S g i j`, and it belongs to
`lambdaMultiset S g`. -/
theorem remark_lambda {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {i j : Fin e}
    (hgj_mem : g j ∈ S) (hgj_pos : 0 < g j) (hij : i ≠ j) {k : ℕ}
    (hk : (k : ℤ) * (g j : ℤ) - (g i : ℤ) ∈ S.pseudoFrobeniusSet) :
    k = lambdaVal S g i j ∧
      (k : ℤ) * (g j : ℤ) - (g i : ℤ) = bigLambdaVal S g i j ∧
      bigLambdaVal S g i j ∈ lambdaMultiset S g := by
  rw [AddSubmonoid.mem_pseudoFrobeniusSet_iff] at hk
  let A : Set ℕ := {m : ℕ | ∀ s ∈ S, (s : ℤ) ≠ (m : ℤ) * (g j : ℤ) - (g i : ℤ)}
  have hk_mem : k ∈ A := hk.1
  have hm_le : ∀ m ∈ A, m ≤ k := by
    intro m hm
    by_contra! hgt
    let d : ℕ := m - k
    have hd_pos : 0 < d := by omega
    have hdg_mem : d * g j ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hgj_mem d
    have hdg_ne : d * g j ≠ 0 := Nat.mul_ne_zero hd_pos.ne' hgj_pos.ne'
    obtain ⟨t, htS, ht_eq⟩ := hk.2 (d * g j) hdg_mem hdg_ne
    refine hm t htS ?_
    have hmk : (k : ℤ) + (d : ℤ) = (m : ℤ) := by exact_mod_cast (Nat.add_sub_cancel' hgt.le)
    rw [ht_eq]
    push_cast
    calc ((k : ℤ) * (g j : ℤ) - (g i : ℤ)) + (d : ℤ) * (g j : ℤ)
        = ((k : ℤ) + (d : ℤ)) * (g j : ℤ) - (g i : ℤ) := by ring
      _ = (m : ℤ) * (g j : ℤ) - (g i : ℤ) := by rw [hmk]
  have hlam : k = lambdaVal S g i j := by
    rw [lambdaVal_def]
    exact le_antisymm (le_csSup ⟨k, hm_le⟩ hk_mem) (csSup_le ⟨k, hk_mem⟩ hm_le)
  have hbig : (k : ℤ) * (g j : ℤ) - (g i : ℤ) = bigLambdaVal S g i j := by
    rw [bigLambdaVal_def, ← hlam]
  have hmem_ms : bigLambdaVal S g i j ∈ lambdaMultiset S g := by
    rw [lambdaMultiset_def, Multiset.mem_map]
    refine ⟨(i, j), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  exact ⟨hlam, hbig, hmem_ms⟩

end LambdaAndErratum

section EmbeddingDimFour

private lemma sum_filter_eq_zero_rows {e : ℕ} (M : Matrix (Fin e) (Fin e) ℤ) :
    (Finset.univ.filter fun p : Fin e × Fin e ↦ M p.1 p.2 = 0).card =
      ∑ i : Fin e, (Finset.univ.filter fun j : Fin e ↦ M i j = 0).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

private lemma mem_lambdaMultiset_of_two_zero_row {S : AddSubmonoid ℕ} {g : Fin 4 → ℕ} {f' : ℤ}
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    (hg_mem : ∀ i, g i ∈ S ∧ 0 < g i) (hf' : f' ∈ S.pseudoFrobeniusSet)
    (hM : IsRFMatrix S g f' M) {i : Fin 4}
    (hzeros : 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦ M i j = 0).card) :
    f' ∈ lambdaMultiset S g := by
  have hMdiag : ∀ l, M l l = -1 := hM.diag_eq_neg_one hg_mem hf'
  let off : Finset (Fin 4) := Finset.univ.erase i
  let Z : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ M i j = 0
  have hZ_card : 2 ≤ Z.card := hzeros
  have hZ_sub : Z ⊆ off := fun j hj ↦ by
    have hj0 : M i j = 0 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_erase.mpr ⟨fun hji ↦ ?_, Finset.mem_univ j⟩
    rw [hji, hMdiag i] at hj0
    omega
  let P : Finset (Fin 4) := off \ Z
  have hP_card : P.card ≤ 1 := by
    have hoff_card : off.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset hZ_sub]
    omega
  have hP_ne : P.Nonempty := by
    by_contra hP_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hP_empty
    have hoff_sub : off ⊆ Z := Finset.sdiff_eq_empty_iff_subset.mp hP_empty
    have hrow_zero : ∀ j ∈ off, M i j = 0 := fun j hj ↦ (Finset.mem_filter.mp (hoff_sub hj)).2
    have hsum : f' = -(g i : ℤ) := by
      have hrs := hM.row_sum_eq i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrs
      have h0 : ∑ j ∈ off, M i j * (g j : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hrow_zero j hj]
      rw [show Finset.univ.erase i = off from rfl, h0, add_zero, hMdiag i] at hrs
      linarith
    have hf'_pos := AddSubmonoid.pos_of_mem_pseudoFrobeniusSet hS hne hf'
    omega
  have hP_eq_one : P.card = 1 := le_antisymm hP_card (Finset.one_le_card.mpr hP_ne)
  obtain ⟨j, hPj⟩ := Finset.card_eq_one.mp hP_eq_one
  have hj_mem : j ∈ P := hPj ▸ Finset.mem_singleton_self j
  have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj_mem).1).1
  have hij : i ≠ j := hji.symm
  have hj_ne0 : M i j ≠ 0 := fun hj0 ↦
    (Finset.mem_sdiff.mp hj_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
  have hj_pos : 0 < M i j := lt_of_le_of_ne (hM.nonneg_of_ne hji) hj_ne0.symm
  have hother_zero : ∀ l : Fin 4, l ≠ i → l ≠ j → M i l = 0 := by
    intro l hli hlj
    have hl_off : l ∈ off := Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩
    have hl_notP : l ∉ P := by rw [hPj, Finset.mem_singleton]; exact hlj
    by_contra hl_ne
    exact hl_notP (Finset.mem_sdiff.mpr ⟨hl_off, by simp [Z, hl_ne]⟩)
  have hf'_eq : f' = (M i j : ℤ) * (g j : ℤ) - (g i : ℤ) := by
    have hrs := hM.row_sum_eq i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrs
    have hj_off : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_off] at hrs
    have h0 : ∑ l ∈ (Finset.univ.erase i).erase j, M i l * (g l : ℤ) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hl1 := Finset.mem_erase.mp hl
        have hl2 := Finset.mem_erase.mp hl1.2
        simp [hother_zero l hl2.1 hl1.1]
    rw [h0, add_zero, hMdiag i] at hrs
    linarith
  let k : ℕ := (M i j).toNat
  have hk_cast : (k : ℤ) = M i j := Int.toNat_of_nonneg hj_pos.le
  have hk_pf : (k : ℤ) * (g j : ℤ) - (g i : ℤ) ∈ S.pseudoFrobeniusSet := by
    rwa [hk_cast, ← hf'_eq]
  obtain ⟨_, hbig, hmem⟩ := remark_lambda (hg_mem j).1 (hg_mem j).2 hij hk_pf
  rw [hk_cast, ← hf'_eq] at hbig
  rwa [hbig]

/-- If `S` is almost symmetric with `4` generators `g : Fin 4 → ℕ` satisfying `0 < g i`, and
`f, F(S) - f ∈ PF(S)`, then either `f ∈ lambdaMultiset S g` or
`F(S) - f ∈ lambdaMultiset S g`. -/
theorem remark_e4_mem_lambda {S : AddSubmonoid ℕ} {g : Fin 4 → ℕ} {f : ℤ}
    (hS : S.IsAlmostSymmetricNumerical)
    (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i, 0 < g i)
    (hf : f ∈ S.pseudoFrobeniusSet)
    (hFf : S.numericalFrobenius - f ∈ S.pseudoFrobeniusSet) :
    f ∈ lambdaMultiset S g ∨ S.numericalFrobenius - f ∈ lambdaMultiset S g := by
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  have hne : S ≠ ⊤ := by
    rintro rfl
    rw [AddSubmonoid.pseudoFrobeniusSet_top] at hf hFf
    rw [AddSubmonoid.numericalFrobenius_top] at hFf
    simp only [Set.mem_singleton_iff] at hf hFf
    omega
  obtain ⟨A, hA⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hf
  obtain ⟨B, hB⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hFf
  have hg_mem : ∀ i, g i ∈ S ∧ 0 < g i := fun i ↦
    ⟨hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩, hg_pos i⟩
  have hcard := prop1_zero_card_ge hS_ns hg_mem hf hFf hA hB
  rw [sum_filter_eq_zero_rows A, sum_filter_eq_zero_rows B] at hcard
  have htwo :
      (∃ i : Fin 4, 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦ A i j = 0).card) ∨
        (∃ i : Fin 4, 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦ B i j = 0).card) := by
    by_contra hnot
    push Not at hnot
    have hsumA : ∑ i : Fin 4, (Finset.univ.filter fun j : Fin 4 ↦ A i j = 0).card ≤ 4 := by
      calc ∑ i : Fin 4, (Finset.univ.filter fun j : Fin 4 ↦ A i j = 0).card
          ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun i _ ↦ by have := hnot.1 i; omega
        _ = 4 := by simp
    have hsumB : ∑ i : Fin 4, (Finset.univ.filter fun j : Fin 4 ↦ B i j = 0).card ≤ 4 := by
      calc ∑ i : Fin 4, (Finset.univ.filter fun j : Fin 4 ↦ B i j = 0).card
          ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun i _ ↦ by have := hnot.2 i; omega
        _ = 4 := by simp
    omega
  rcases htwo with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl (mem_lambdaMultiset_of_two_zero_row hS_ns hne hg_mem hf hA hi)
  · exact Or.inr (mem_lambdaMultiset_of_two_zero_row hS_ns hne hg_mem hFf hB hi)

/-- Every almost symmetric numerical semigroup of embedding dimension `4` satisfies
`S.numericalType ≤ 25`. -/
theorem remark_e4_type_bounded {S : AddSubmonoid ℕ} (hS : S.IsAlmostSymmetricNumerical)
    (he : S.embeddingDimension = 4) :
    S.numericalType ≤ 25 := by
  classical
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  let Fmin : Finset ℕ := S.finite_minimalGenerators.toFinset
  have hFmin_card : Fmin.card = 4 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← AddSubmonoid.embeddingDimension_def, he]
  let e₀ : Fmin ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFmin_card])
  let g : Fin 4 → ℕ := fun i ↦ (e₀.symm i).1
  have hrange : Set.range g = S.minimalGenerators := by
    ext x
    simp only [Set.mem_range, g]
    constructor
    · rintro ⟨i, rfl⟩
      exact S.finite_minimalGenerators.mem_toFinset.mp (e₀.symm i).2
    · intro hx
      refine ⟨e₀ ⟨x, S.finite_minimalGenerators.mem_toFinset.mpr hx⟩, ?_⟩
      simp
  have hg_gen : AddSubmonoid.closure (Set.range g) = S := by
    rw [hrange, AddSubmonoid.closure_minimalGenerators]
  have hg_pos : ∀ i : Fin 4, 0 < g i := fun i ↦ by
    have hi : g i ∈ S.minimalGenerators := hrange ▸ ⟨i, rfl⟩
    rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff] at hi
    exact hi.2.1
  let L : Finset ℤ := (lambdaMultiset S g).toFinset
  let T : Finset (ℤ × Bool) := L ×ˢ ({false, true} : Finset Bool)
  let P' : Set ℤ := S.pseudoFrobeniusSet \ {S.numericalFrobenius}
  let φ : ℤ → ℤ × Bool := fun f ↦ if f ∈ L then (f, false) else (S.numericalFrobenius - f, true)
  have hmaps : Set.MapsTo φ P' (T : Set (ℤ × Bool)) := by
    rintro f ⟨hf_pf, hf_ne⟩
    have hf_ne_val : f ≠ S.numericalFrobenius := by simpa [Set.mem_singleton_iff] using hf_ne
    have hFf_pf : S.numericalFrobenius - f ∈ S.pseudoFrobeniusSet := by
      have hf_not : ∀ s ∈ S, (s : ℤ) ≠ f := (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf_pf).1
      rcases ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).2 f hf_not with
        ⟨s, hsS, hs_eq⟩ | ⟨_, hFf⟩
      · exfalso
        have hs0 : s ≠ 0 := fun h0 ↦ hf_ne_val (by omega)
        obtain ⟨t, htS, ht_eq⟩ :=
          (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf_pf).2 s hsS hs0
        exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp
          (AddSubmonoid.numericalFrobenius_mem_pseudoFrobeniusSet hS_ns)).1 t htS (by omega)
      · exact hFf
    rw [Finset.mem_coe, Finset.mem_product]
    dsimp only [φ]
    split_ifs with hfL
    · exact ⟨hfL, by simp⟩
    · refine ⟨?_, by simp⟩
      have hmem := remark_e4_mem_lambda hS hg_gen hg_pos hf_pf hFf_pf
      rcases hmem with hf_ms | hFf_ms
      · exact absurd (Multiset.mem_toFinset.mpr hf_ms) hfL
      · exact Multiset.mem_toFinset.mpr hFf_ms
  have hinj : Set.InjOn φ P' := by
    intro f₁ _ f₂ _ hfeq
    dsimp only [φ] at hfeq
    by_cases h1 : f₁ ∈ L <;> by_cases h2 : f₂ ∈ L <;> simp only [h1, h2, ↓reduceIte] at hfeq
    · exact (Prod.ext_iff.mp hfeq).1
    · have h2nd := (Prod.ext_iff.mp hfeq).2
      simp at h2nd
    · have h2nd := (Prod.ext_iff.mp hfeq).2
      simp at h2nd
    · have hsub := (Prod.ext_iff.mp hfeq).1
      omega
  have hP'_card : P'.ncard ≤ 24 := by
    have hle := Set.ncard_le_ncard_of_injOn φ hmaps hinj T.finite_toSet
    have hT_card : (T : Set (ℤ × Bool)).ncard ≤ 24 := by
      rw [Set.ncard_coe_finset]
      have hL_card : L.card ≤ 12 := by
        calc L.card ≤ (lambdaMultiset S g).card := Multiset.toFinset_card_le _
          _ = 4 * (4 - 1) := lambdaMultiset_card S g
          _ = 12 := by decide
      calc T.card = L.card * ({false, true} : Finset Bool).card := Finset.card_product _ _
        _ = L.card * 2 := by simp
        _ ≤ 12 * 2 := Nat.mul_le_mul_right 2 hL_card
        _ = 24 := by decide
    exact hle.trans hT_card
  have hP_sub : S.pseudoFrobeniusSet ⊆ insert S.numericalFrobenius P' := fun f hf ↦ by
    by_cases hfeq : f = S.numericalFrobenius
    · exact hfeq ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hf, hfeq⟩
  have hP'_fin : P'.Finite :=
    (AddSubmonoid.finite_pseudoFrobeniusSet hS_ns).subset Set.sdiff_subset
  rw [AddSubmonoid.numericalType_def]
  calc S.pseudoFrobeniusSet.ncard
      ≤ (insert S.numericalFrobenius P').ncard :=
        Set.ncard_le_ncard hP_sub (hP'_fin.insert S.numericalFrobenius)
    _ ≤ P'.ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ 24 + 1 := Nat.add_le_add_right hP'_card 1
    _ = 25 := by decide

end EmbeddingDimFour

end Papers.arxiv_2208_14100
