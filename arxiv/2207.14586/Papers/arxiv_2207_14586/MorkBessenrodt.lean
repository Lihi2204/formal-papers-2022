module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14586.MorkBijection

/-!
# Bessenrodt's Bijection, Refined Euler Theorem, and Product Identities

Formalization of the $2$-modular diagram bijection $\mathrm{D} : \mathcal{P} \to \mathcal{O}$ and
Bessenrodt's bijection $\mathrm{B} : \mathcal{O} \to \mathcal{D}$, the linear refinement of Euler's
partition theorem, and Mork's bivariate infinite-product identities from Sections 1 and 3 of Hunter
Waldron, *Bijective Approaches for Schmidt-Type Theorems* (`arXiv:2207.14586v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.14586».diagramToOddMap`, `Papers.«arxiv-2207.14586».diagramToOddEquiv`,
  `Papers.«arxiv-2207.14586».bessenrodtRowLen`, `Papers.«arxiv-2207.14586».bessenrodtMap`,
  `Papers.«arxiv-2207.14586».bessenrodtEquiv`, `Papers.«arxiv-2207.14586».card_bessenrodtEquiv`:
  the $2$-modular bijection $\mathrm{D}$, Bessenrodt's map $\mathrm{B} = \mathrm{M} \circ
  \mathrm{D}^{-1}$, and size preservation.
- `Papers.«arxiv-2207.14586».euler_refinement`,
  `Papers.«arxiv-2207.14586».euler_refinement_rowLen_nat`,
  `Papers.«arxiv-2207.14586».euler_refinement_colLen`,
  `Papers.«arxiv-2207.14586».bessenrodtPartitionEquiv`,
  `Papers.«arxiv-2207.14586».euler_refinement_partition`,
  `Papers.«arxiv-2207.14586».euler_refinement_zero`,
  `Papers.«arxiv-2207.14586».euler_refinement_zero_counterexample`,
  `Papers.«arxiv-2207.14586».euler_refinement_seven_example`,
  `Papers.«arxiv-2207.14586».bessenrodt_table_seven`,
  `Papers.«arxiv-2207.14586».bessenrodt_table_seven_weights`,
  `Papers.«arxiv-2207.14586».bessenrodt_prose_ones_counterexample`: the linear refinement of Euler's
  partition theorem, worked `n = 7` examples, and the Section 3 prose slip counterexample.
- `Papers.«arxiv-2207.14586».hasSum_pow_mul_invOfUnit_qPochhammer_mul_tprod`,
  `Papers.«arxiv-2207.14586».schmidt_gf_eq_partition_tsum`,
  `Papers.«arxiv-2207.14586».schmidt_gf_mul_tprod`,
  `Papers.«arxiv-2207.14586».schmidt_gf_eq_invOfUnit`,
  `Papers.«arxiv-2207.14586».mork_product_identity_1`,
  `Papers.«arxiv-2207.14586».mork_product_identity_1_coeff_q`,
  `Papers.«arxiv-2207.14586».mork_product_identity_2`,
  `Papers.«arxiv-2207.14586».infinite_isStrictPartition_schmidtWeight_two_two_zero`: Euler's
  $q$-series identity, univariate and bivariate infinite-product identities, and polynomial
  coefficient extraction.
- `Papers.«arxiv-2207.14586».generalizedBessenrodtRowLen`,
  `Papers.«arxiv-2207.14586».generalizedBessenrodtMap`,
  `Papers.«arxiv-2207.14586».generalizedBessenrodt_three_collision`: the generalized $m$-modular
  Bessenrodt map and the `3`-modular collision `(8, 4, 1), (7, 4, 2) ↦ (5, 4, 3, 1)`.

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (`Introduction`: Proposition 1.2, Table 1, Theorem 1.4
  eqs. (1)–(2), and Remark eqs. (3)–(4)),
  Section 3 (`Mork's bijection`), and `Further work` ($m$-modular generalization and `3`-modular
  non-injectivity example).

## Formalization notes

- Section 1, Proposition 1.2 (`final_draft.tex`, lines 111–115): `euler_refinement` adds the
  positivity hypothesis `0 < n` (`\lambda` nonempty), since at `n = 0` (`k = 0`, `m = 0`), the
  empty partition maps to `\mu = \bot` with first part `0 \ne 1 = 1 + 2 \cdot 0 + 2 \cdot 0 -
  4 \cdot 0` (`euler_refinement_zero_counterexample`), while the part-count formula `2 * m - n`
  holds unconditionally (`euler_refinement_colLen`).
- Section 3, p. 8 (`final_draft.tex`, lines 470–471): the prose summary of Bessenrodt's map states
  that $\mathrm{B}(\mu)_{2i}$ counts "the number of $1$s" in the $i$-th diagonal hook of the
  $2$-modular diagram of $\mu \in \mathcal{O}$, whereas Bessenrodt's map (and the paper's own
  proof immediately below, as well as Table 1 on p. 2) counts **the number of $2$s** in that
  diagonal hook; see `bessenrodt_prose_ones_counterexample` for the $\mu = (7)$ counterexample.
-/

public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

/-! ### 2-Modular Bijection, Bessenrodt's Bijection, and Refined Euler Theorem -/

section BessenrodtBijection

open _root_.YoungDiagram

/-- The `2`-modular reverse map $\mathrm{D} : \mathcal{P} \to \mathcal{O}$ sending `ν` to the odd
Young diagram with row lengths `2 * ν.rowLen i - 1`. -/
def diagramToOddMap (ν : _root_.YoungDiagram) : _root_.YoungDiagram :=
  ofRowLensFin (fun i : Fin (ν.colLen 0) ↦ 2 * ν.rowLen i - 1)
    (show Antitone _ from fun i j h ↦
      Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (ν.rowLen_anti i j h)) 1)

@[simp] theorem rowLen_diagramToOddMap (ν : _root_.YoungDiagram) (i : ℕ) :
    (diagramToOddMap ν).rowLen i = 2 * ν.rowLen i - 1 := by
  rw [diagramToOddMap]
  by_cases hi : i < ν.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      rowLen_eq_zero_of_colLen_le (not_lt.mp hi)]

@[simp] theorem colLen_zero_diagramToOddMap (ν : _root_.YoungDiagram) :
    (diagramToOddMap ν).colLen 0 = ν.colLen 0 :=
  eq_of_forall_lt_iff fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_diagramToOddMap,
      ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    omega

/-- The size of `diagramToOddMap ν` is `2 * ν.card - ν.colLen 0`. -/
theorem card_diagramToOddMap (ν : _root_.YoungDiagram) :
    (diagramToOddMap ν).card = 2 * ν.card - ν.colLen 0 := by
  let K := ν.colLen 0
  have hadd : (diagramToOddMap ν).card + K = 2 * ν.card := by
    rw [card_eq_sum_range_rowLen _ (colLen_zero_diagramToOddMap ν).le,
      card_eq_sum_range_rowLen ν le_rfl, Finset.mul_sum]
    conv_lhs => rhs; rw [show K = ∑ _i ∈ Finset.range K, 1 from by simp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))
    rw [rowLen_diagramToOddMap]; omega
  omega

/-- Every image `diagramToOddMap ν` is an odd partition. -/
theorem isOddPartition_diagramToOddMap (ν : _root_.YoungDiagram) :
    YoungDiagram.IsOddPartition (diagramToOddMap ν) := by
  rw [YoungDiagram.isOddPartition_iff]; intro i hi
  rw [rowLen_diagramToOddMap] at hi ⊢; exact ⟨ν.rowLen i - 1, by omega⟩

/-- Taking the `2`-modular shape of `diagramToOddMap ν` recovers `ν`. -/
theorem modularShape_two_diagramToOddMap (ν : _root_.YoungDiagram) :
    YoungDiagram.modularShape 2 (diagramToOddMap ν) = ν :=
  rowLen_injective <| funext fun i ↦ by
    rw [YoungDiagram.rowLen_modularShape, rowLen_diagramToOddMap]; omega

/-- Applying `diagramToOddMap` to `modularShape 2 μ` recovers any odd partition `μ`. -/
theorem diagramToOddMap_modularShape_two {μ : _root_.YoungDiagram}
    (hμ : YoungDiagram.IsOddPartition μ) :
    diagramToOddMap (YoungDiagram.modularShape 2 μ) = μ :=
  rowLen_injective <| funext fun i ↦ by
    rw [rowLen_diagramToOddMap, YoungDiagram.rowLen_modularShape]
    rcases Nat.eq_zero_or_pos (μ.rowLen i) with h0 | hpos
    · simp [h0]
    · obtain ⟨k, hk⟩ := YoungDiagram.isOddPartition_iff.mp hμ i hpos; omega

/-- Bijection $\mathrm{D} : \mathcal{P} \simeq \mathcal{O}$ between all Young diagrams and odd
Young diagrams, with inverse `YoungDiagram.modularShape 2`. -/
def diagramToOddEquiv :
    _root_.YoungDiagram ≃ { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ } :=
  ⟨fun ν ↦ ⟨diagramToOddMap ν, isOddPartition_diagramToOddMap ν⟩,
   fun μ ↦ YoungDiagram.modularShape 2 μ.1,
   modularShape_two_diagramToOddMap, fun μ ↦ Subtype.ext (diagramToOddMap_modularShape_two μ.2)⟩

@[simp] theorem diagramToOddEquiv_apply_coe (ν : _root_.YoungDiagram) :
    (diagramToOddEquiv ν).1 = diagramToOddMap ν := by rfl

@[simp] theorem diagramToOddEquiv_symm_apply
    (μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }) :
    diagramToOddEquiv.symm μ = YoungDiagram.modularShape 2 μ.1 := by rfl

/-- Row `k` of Bessenrodt's map $\mathrm{B}$ defined directly from the `2`-modular diagram of `μ`:
for `k = 2 * i` (odd $1$-based index $2i - 1$), the count of `2`s and `1`s in the `i`-th diagonal
hook of `modularShape 2 μ`; for `k = 2 * i + 1` (even $1$-based index $2i$), the count of `2`s in
the `i`-th diagonal hook of `modularShape 2 μ`. -/
def bessenrodtRowLen (μ : _root_.YoungDiagram) (k : ℕ) : ℕ :=
  let ν := YoungDiagram.modularShape 2 μ
  if (k / 2, k / 2) ∈ ν then
    if Even k then
      ((ν.hook (k / 2, k / 2)).filter fun c ↦
        YoungDiagram.modularEntry 2 μ c = 2 ∨ YoungDiagram.modularEntry 2 μ c = 1).card
    else
      ((ν.hook (k / 2, k / 2)).filter fun c ↦ YoungDiagram.modularEntry 2 μ c = 2).card
  else 0

private lemma modularEntry_two_eq_two_or_one {μ : _root_.YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ YoungDiagram.modularShape 2 μ) :
    YoungDiagram.modularEntry 2 μ c = 2 ∨ YoungDiagram.modularEntry 2 μ c = 1 := by
  rw [YoungDiagram.modularEntry_def]; split_ifs with hnext
  · exact Or.inl rfl
  · rw [mem_iff_lt_rowLen, YoungDiagram.rowLen_modularShape] at hc hnext; omega

private lemma modularEntry_two_eq_two_iff_of_isOdd {μ : _root_.YoungDiagram}
    (hμ : YoungDiagram.IsOddPartition μ) {c : ℕ × ℕ} (hc : c ∈ YoungDiagram.modularShape 2 μ) :
    YoungDiagram.modularEntry 2 μ c = 2 ↔ (c.1, c.2 + 1) ∈ YoungDiagram.modularShape 2 μ := by
  rw [YoungDiagram.modularEntry_def]; split_ifs with hnext
  · simp [hnext]
  · simp only [hnext, iff_false]
    rw [mem_iff_lt_rowLen, YoungDiagram.rowLen_modularShape] at hc hnext
    obtain ⟨m, hm⟩ := YoungDiagram.isOddPartition_iff.mp hμ c.1 (by omega); omega

private lemma card_filter_hook_succ_col {ν : _root_.YoungDiagram} (i : ℕ) :
    ((ν.hook (i, i)).filter fun c ↦ (c.1, c.2 + 1) ∈ ν).card = morkRowLen ν (2 * i + 1) := by
  rw [morkRowLen_two_mul_add_one]; split_ifs with hi1
  · rw [← card_hook ν (i, i + 1)]
    refine Finset.card_bij (fun c _ ↦ (c.1, c.2 + 1)) (fun ⟨r, c⟩ hc ↦ ?_)
      (fun ⟨r₁, c₁⟩ _ ⟨r₂, c₂⟩ _ h ↦ by injection h with hr hc; exact Prod.ext hr (Nat.succ.inj hc))
      (fun ⟨r, c⟩ hd ↦ ?_)
    · obtain ⟨hch, hc1⟩ := Finset.mem_filter.mp hc
      rw [mem_hook] at hch ⊢; dsimp only at hch hc1 ⊢
      rcases hch with heq | ⟨_, hr, hc2⟩ | ⟨_, hc2, hr⟩
      · injection heq with hr hc2; rw [hr, hc2]; exact Or.inl rfl
      · rw [hr] at hc1 ⊢; exact Or.inr (Or.inl ⟨hc1, rfl, by omega⟩)
      · rw [hc2] at hc1 ⊢; exact Or.inr (Or.inr ⟨hc1, rfl, hr⟩)
    · rw [mem_hook] at hd; dsimp only at hd
      rcases hd with heq | ⟨hdν, hr, hc2⟩ | ⟨hdν, hc2, hr⟩
      · injection heq with hr hc2; rw [hr, hc2]
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨mem_hook_self, hi1⟩, rfl⟩
      · rw [hr] at hdν
        refine ⟨(i, c - 1), Finset.mem_filter.mpr ⟨mem_hook.mpr (Or.inr (Or.inl
          ⟨ν.up_left_mem le_rfl (by omega) hdν, rfl, by omega⟩)),
          by simpa [Nat.sub_add_cancel (by omega : 1 ≤ c)] using hdν⟩,
          Prod.ext hr.symm (Nat.sub_add_cancel (by omega))⟩
      · rw [hc2] at hdν
        exact ⟨(r, i), Finset.mem_filter.mpr ⟨mem_hook.mpr (Or.inr (Or.inr
          ⟨ν.up_left_mem le_rfl (Nat.le_succ i) hdν, rfl, hr⟩)), hdν⟩, Prod.ext rfl hc2.symm⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨r, c⟩ hch hc1; apply hi1; rw [mem_hook] at hch; dsimp only at hch hc1
    rcases hch with heq | ⟨_, hr, _⟩ | ⟨_, hc2, _⟩
    · injection heq with hr hc2; rwa [hr, hc2] at hc1
    · rw [hr] at hc1; exact ν.up_left_mem le_rfl (by omega) hc1
    · rw [hc2] at hc1; exact ν.up_left_mem (by omega) le_rfl hc1

/-- At odd $1$-based indices (`2 * i`), `bessenrodtRowLen μ` equals the `i`-th diagonal hook length
of `modularShape 2 μ`. -/
theorem bessenrodtRowLen_two_mul (μ : _root_.YoungDiagram) (i : ℕ) :
    bessenrodtRowLen μ (2 * i) = morkRowLen (YoungDiagram.modularShape 2 μ) (2 * i) := by
  rw [bessenrodtRowLen, morkRowLen_two_mul, show 2 * i / 2 = i from by omega]
  split_ifs with hi hev
  · rw [Finset.filter_eq_self.mpr fun c hc ↦
      modularEntry_two_eq_two_or_one ((mem_cells _).mp (hook_subset_cells hi hc)), card_hook]
  · exact absurd ⟨i, by omega⟩ hev
  · rfl

/-- At even $1$-based indices (`2 * i + 1`), `bessenrodtRowLen μ` agrees with
`morkRowLen (modularShape 2 μ)` when `IsOddPartition μ`. -/
theorem bessenrodtRowLen_two_mul_add_one {μ : _root_.YoungDiagram}
    (hμ : YoungDiagram.IsOddPartition μ) (i : ℕ) :
    bessenrodtRowLen μ (2 * i + 1) = morkRowLen (YoungDiagram.modularShape 2 μ) (2 * i + 1) := by
  let ν := YoungDiagram.modularShape 2 μ
  rw [bessenrodtRowLen, show (2 * i + 1) / 2 = i from by omega]
  split_ifs with hi hev
  · exact absurd hev (Nat.not_even_iff_odd.mpr ⟨i, rfl⟩)
  · rw [Finset.filter_congr fun c hc ↦
      modularEntry_two_eq_two_iff_of_isOdd hμ ((mem_cells _).mp (hook_subset_cells hi hc)),
      card_filter_hook_succ_col i]
  · symm; rw [morkRowLen_two_mul_add_one, ite_eq_right_iff]; intro hi1
    exact absurd (ν.up_left_mem le_rfl (Nat.le_succ i) hi1) hi

/-- `bessenrodtRowLen μ` is antitone on `ℕ`. -/
theorem bessenrodtRowLen_anti (μ : _root_.YoungDiagram) : Antitone (bessenrodtRowLen μ) := by
  let ν := YoungDiagram.modularShape 2 μ
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [show i + i = 2 * i from by omega, bessenrodtRowLen, bessenrodtRowLen,
      show (2 * i + 1) / 2 = i from by omega, show 2 * i / 2 = i from by omega]
    change (if (i, i) ∈ ν then _ else 0) ≤ (if (i, i) ∈ ν then _ else 0)
    by_cases hi : (i, i) ∈ ν
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨i, rfl⟩),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, by omega⟩ h]
      exact Finset.card_le_card fun c hc ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hc).1, Or.inl (Finset.mem_filter.mp hc).2⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  · rw [show 2 * i + 1 + 1 = 2 * (i + 1) from by omega, bessenrodtRowLen_two_mul]
    refine (morkRowLen_anti ν (by omega : 2 * i + 1 ≤ 2 * (i + 1))).trans ?_
    rw [bessenrodtRowLen, show (2 * i + 1) / 2 = i from by omega]
    split_ifs with hi hev
    · exact absurd hev (Nat.not_even_iff_odd.mpr ⟨i, rfl⟩)
    · rw [← card_filter_hook_succ_col i]
      exact Finset.card_le_card fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
        by rw [YoungDiagram.modularEntry_def,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hc).2 h]⟩
    · rw [morkRowLen_two_mul_add_one, ite_eq_right_iff.mpr fun h ↦
        absurd (ν.up_left_mem le_rfl (Nat.le_succ i) h) hi]

/-- `bessenrodtRowLen μ k = 0` for `2 * (YoungDiagram.modularShape 2 μ).durfeeLen ≤ k`. -/
theorem bessenrodtRowLen_eq_zero_of_le {μ : _root_.YoungDiagram} {k : ℕ}
    (hk : 2 * (YoungDiagram.modularShape 2 μ).durfeeLen ≤ k) :
    bessenrodtRowLen μ k = 0 := by
  rw [bessenrodtRowLen, ite_eq_right_iff]; intro hmem
  have := diag_mem_iff_lt_durfeeLen.mp hmem; omega

/-- **Bessenrodt's map** $\mathrm{B}$ constructed directly from the `2`-modular diagram of `μ`. -/
def bessenrodtMap (μ : _root_.YoungDiagram) : _root_.YoungDiagram :=
  ofRowLensFin (fun k : Fin (2 * (YoungDiagram.modularShape 2 μ).durfeeLen) ↦ bessenrodtRowLen μ k)
    (show Antitone _ from fun _ _ h ↦ bessenrodtRowLen_anti μ h)

@[simp] theorem rowLen_bessenrodtMap (μ : _root_.YoungDiagram) (k : ℕ) :
    (bessenrodtMap μ).rowLen k = bessenrodtRowLen μ k := by
  rw [bessenrodtMap]
  by_cases hk : k < 2 * (YoungDiagram.modularShape 2 μ).durfeeLen
  · exact rowLen_ofRowLensFin _ _ ⟨k, hk⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hk),
      bessenrodtRowLen_eq_zero_of_le (not_lt.mp hk)]

/-- Equivalence of Bessenrodt's and Mork's maps: on odd partitions `μ`,
`bessenrodtMap μ = morkMap (D⁻¹(μ))`. -/
theorem bessenrodtMap_eq_morkMap_symm
    (μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }) :
    bessenrodtMap μ.1 = morkMap (diagramToOddEquiv.symm μ) :=
  rowLen_injective <| funext fun k ↦ by
    rw [rowLen_bessenrodtMap, rowLen_morkMap, diagramToOddEquiv_symm_apply]
    rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show i + i = 2 * i from by omega]; exact bessenrodtRowLen_two_mul μ.1 i
    · exact bessenrodtRowLen_two_mul_add_one μ.2 i

/-- **Bessenrodt's bijection** $\mathrm{B} : \mathcal{O} \simeq \mathcal{D}$ between odd Young
diagrams and strict Young diagrams. -/
def bessenrodtEquiv :
    { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ } ≃
      { lam : _root_.YoungDiagram // lam.IsStrictPartition } where
  toFun μ := ⟨bessenrodtMap μ.1, bessenrodtMap_eq_morkMap_symm μ ▸ isStrictPartition_morkMap _⟩
  invFun lam := diagramToOddEquiv (morkBijection.symm lam)
  left_inv μ := Subtype.ext <| by
    change (diagramToOddEquiv (morkBijection.symm ⟨bessenrodtMap μ.1, _⟩)).1 = μ.1
    rw [morkBijection_symm_apply]; dsimp only
    rw [bessenrodtMap_eq_morkMap_symm, morkInv_morkMap, diagramToOddEquiv_apply_coe,
      diagramToOddEquiv_symm_apply, diagramToOddMap_modularShape_two μ.2]
  right_inv lam := Subtype.ext <| by
    change bessenrodtMap (diagramToOddEquiv (morkBijection.symm lam)).1 = lam.1
    rw [bessenrodtMap_eq_morkMap_symm, diagramToOddEquiv.symm_apply_apply,
      morkBijection_symm_apply, morkMap_morkInv lam.2]

@[simp] theorem bessenrodtEquiv_apply_coe
    (μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }) :
    (bessenrodtEquiv μ).1 = bessenrodtMap μ.1 := by rfl

/-- Bessenrodt's bijection preserves total partition size (`|B(μ)| = |μ|`). -/
theorem card_bessenrodtEquiv
    (μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }) :
    (bessenrodtEquiv μ).1.card = μ.1.card := by
  rw [bessenrodtEquiv_apply_coe, bessenrodtMap_eq_morkMap_symm, card_morkMap,
    ← card_diagramToOddMap, diagramToOddEquiv_symm_apply, diagramToOddMap_modularShape_two μ.2]

/-- Linear refinement of Euler's partition theorem: if `lam` is a nonempty strict partition of size
`n > 0` with first part `k` and `(2, 1)`-Schmidt weight `m`, and `bessenrodtEquiv μ = ⟨lam, _⟩`,
then `μ` has `2 * m - n` parts and first part `1 + 2 * k + 2 * n - 4 * m` (stated both additively
in `ℕ` and in `ℤ`). -/
theorem euler_refinement {lam : _root_.YoungDiagram} (hstrict : lam.IsStrictPartition)
    {n k m : ℕ} (hn_pos : 0 < n) (hn : lam.card = n) (hk : lam.rowLen 0 = k)
    (hm : YoungDiagram.schmidtWeight 2 1 lam = m)
    {μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }}
    (hb : bessenrodtEquiv μ = ⟨lam, hstrict⟩) :
    μ.1.colLen 0 = 2 * m - n ∧ μ.1.rowLen 0 + 4 * m = 1 + 2 * k + 2 * n ∧
      (μ.1.rowLen 0 : ℤ) = 1 + 2 * (k : ℤ) + 2 * (n : ℤ) - 4 * (m : ℤ) := by
  let ν := diagramToOddEquiv.symm μ
  have hmap : morkMap ν = lam := by
    have := congrArg Subtype.val hb
    rwa [bessenrodtEquiv_apply_coe, bessenrodtMap_eq_morkMap_symm] at this
  have hμ_eq : diagramToOddMap ν = μ.1 := diagramToOddMap_modularShape_two μ.2
  have hν_card : ν.card = m := by rw [← schmidtWeight_two_one_morkMap ν, hmap, hm]
  have hν_col_eq : ν.colLen 0 = μ.1.colLen 0 := by rw [← hμ_eq, colLen_zero_diagramToOddMap]
  have hν_col_le : ν.colLen 0 ≤ m := by
    have := YoungDiagram.card_shiftLeft_add_colLen_zero ν; omega
  have hcard_lam : n = 2 * m - μ.1.colLen 0 := by
    have := card_morkMap ν; rwa [hmap, hn, hν_card, hν_col_eq] at this
  have hmem00 : (0, 0) ∈ ν := by
    by_contra hnot
    have hr0 : ν.rowLen 0 = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hnot (mem_iff_lt_rowLen.mpr hp)
    have hbot : ν = ⊥ := rowLen_injective <| funext fun i ↦ by
      rw [rowLen_bot]; exact Nat.eq_zero_of_le_zero ((ν.rowLen_anti 0 i i.zero_le).trans_eq hr0)
    rw [hbot, morkMap_bot] at hmap
    rw [← hmap] at hn; simp [_root_.YoungDiagram.card] at hn; omega
  have := mem_iff_lt_rowLen.mp hmem00; have := mem_iff_lt_colLen.mp hmem00
  have hk_eq : k = ν.rowLen 0 + ν.colLen 0 - 1 := by
    rw [← hk, ← hmap, rowLen_morkMap, morkRowLen_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem00 h]
    simp only [hookLength_def, armLength_def, legLength_def]; omega
  have hμ_r0 : μ.1.rowLen 0 = 2 * ν.rowLen 0 - 1 := by rw [← hμ_eq, rowLen_diagramToOddMap]
  exact ⟨by omega, by omega, by omega⟩

/-- Part-count identity in the linear refinement of Euler's partition theorem, holding for all
strict partitions `lam` (including the empty partition): if `lam` has size `n`, `(2, 1)`-Schmidt
weight `m`, and `bessenrodtEquiv μ = ⟨lam, hstrict⟩`, then `μ.1.colLen 0 = 2 * m - n`,
`μ.1.colLen 0 + n = 2 * m`, and `(μ.1.colLen 0 : ℤ) = 2 * m - n`. -/
theorem euler_refinement_colLen {lam : _root_.YoungDiagram} (hstrict : lam.IsStrictPartition)
    {n m : ℕ} (hn : lam.card = n) (hm : YoungDiagram.schmidtWeight 2 1 lam = m)
    {μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }}
    (hb : bessenrodtEquiv μ = ⟨lam, hstrict⟩) :
    μ.1.colLen 0 = 2 * m - n ∧ μ.1.colLen 0 + n = 2 * m ∧
      (μ.1.colLen 0 : ℤ) = 2 * (m : ℤ) - (n : ℤ) := by
  let ν := diagramToOddEquiv.symm μ
  have hmap : morkMap ν = lam := by
    have := congrArg Subtype.val hb
    rwa [bessenrodtEquiv_apply_coe, bessenrodtMap_eq_morkMap_symm] at this
  have hμ_eq : diagramToOddMap ν = μ.1 := diagramToOddMap_modularShape_two μ.2
  have hν_card : ν.card = m := by rw [← schmidtWeight_two_one_morkMap ν, hmap, hm]
  have hν_col_eq : ν.colLen 0 = μ.1.colLen 0 := by rw [← hμ_eq, colLen_zero_diagramToOddMap]
  have hν_col_le : ν.colLen 0 ≤ m := by
    have := YoungDiagram.card_shiftLeft_add_colLen_zero ν; omega
  have hcard_lam : n = 2 * m - μ.1.colLen 0 := by
    have := card_morkMap ν; rwa [hmap, hn, hν_card, hν_col_eq] at this
  exact ⟨by omega, by omega, by omega⟩

private lemma bessenrodt_rowLens_of_diagramToOdd {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hlen : L.length ≤ 2 * n)
    (hL : ∀ k : Fin (2 * n), morkRowLenFin f k.1 = L.getD k.1 0) :
    (bessenrodtMap (diagramToOddMap (ofRowLensFin f hf))).rowLens = L := by
  have hb : bessenrodtMap (diagramToOddMap (ofRowLensFin f hf)) = morkMap (ofRowLensFin f hf) := by
    simpa using bessenrodtMap_eq_morkMap_symm (diagramToOddEquiv (ofRowLensFin f hf))
  rw [hb]; refine rowLens_eq_of_rowLen L (fun k ↦ ?_) hpos
  rw [rowLen_morkMap, morkRowLen_ofRowLensFin]
  by_cases hk : k < 2 * n
  · exact hL ⟨k, hk⟩
  · rw [morkRowLenFin_def, dite_eq_right (by omega : ¬ k / 2 < n),
      List.getD_eq_default _ _ (by omega)]

/-- For the odd partition `μ = (7)`, the single diagonal hook of `modularShape 2 μ` has three `2`s
and one `1`, so Bessenrodt's image is `(4, 3)` (size `7`), whereas counting `1`s at the second row
would produce `(4, 1)` of size `5 ≠ 7`. -/
theorem bessenrodt_prose_ones_counterexample :
    let μ := ofRowLensFin ![7] (by decide)
    let ν := YoungDiagram.modularShape 2 μ
    YoungDiagram.IsOddPartition μ ∧ μ.card = 7 ∧
      ((ν.hook (0, 0)).filter fun c ↦ YoungDiagram.modularEntry 2 μ c = 2).card = 3 ∧
      ((ν.hook (0, 0)).filter fun c ↦ YoungDiagram.modularEntry 2 μ c = 1).card = 1 ∧
      (bessenrodtMap μ).rowLens = [4, 3] := by
  intro μ ν; let ν₀ := ofRowLensFin ![4] (by decide)
  have hμ_eq : μ = diagramToOddMap ν₀ := rowLen_injective <| funext fun i ↦ by
    rw [rowLen_diagramToOddMap]
    by_cases hi : i < 1
    · obtain rfl : i = 0 := by omega
      rw [rowLen_ofRowLensFin _ _ ⟨0, by omega⟩, rowLen_ofRowLensFin _ _ ⟨0, by omega⟩]; rfl
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
  have hodd : YoungDiagram.IsOddPartition μ := hμ_eq ▸ isOddPartition_diagramToOddMap ν₀
  have hν_eq : ν = ν₀ := by dsimp [ν]; rw [hμ_eq, modularShape_two_diagramToOddMap]
  have hbess : (bessenrodtMap μ).rowLens = [4, 3] := by
    rw [hμ_eq]; exact bessenrodt_rowLens_of_diagramToOdd ![4] _ [4, 3] (by decide) (by decide)
      (by decide)
  have hmem00' : (0, 0) ∈ ν₀ := by
    rw [mem_iff_lt_rowLen, rowLen_ofRowLensFin _ _ ⟨0, by omega⟩]; decide
  have hmem00 : (0, 0) ∈ ν := by rwa [hν_eq]
  have htwos : ((ν.hook (0, 0)).filter fun c ↦ YoungDiagram.modularEntry 2 μ c = 2).card = 3 := by
    have h := bessenrodtRowLen_two_mul_add_one hodd 0
    rw [bessenrodtRowLen, show (2 * 0 + 1) / 2 = 0 from rfl] at h
    change (if (0, 0) ∈ ν then _ else 0) = morkRowLen ν (2 * 0 + 1) at h
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hmem00 h',
      ite_eq_right_iff.mpr fun hev ↦ absurd hev (by decide)] at h
    rw [h, hν_eq, show 2 * 0 + 1 = 1 from rfl, morkRowLen_ofRowLensFin, morkRowLenFin_def]; rfl
  have hones : ((ν.hook (0, 0)).filter fun c ↦ YoungDiagram.modularEntry 2 μ c = 1).card = 1 := by
    have hall : (ν.hook (0, 0)).card = 4 := by
      rw [card_hook, hν_eq]; have hm := morkRowLen_ofRowLensFin ![4] (by decide) 0
      rwa [morkRowLen_zero, ite_eq_left_iff.mpr fun h' ↦ absurd hmem00' h'] at hm
    have hunion : (ν.hook (0, 0)).filter (fun c ↦ YoungDiagram.modularEntry 2 μ c = 2) ∪
        (ν.hook (0, 0)).filter (fun c ↦ YoungDiagram.modularEntry 2 μ c = 1) = ν.hook (0, 0) := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hc ↦
        (modularEntry_two_eq_two_or_one ((mem_cells _).mp (hook_subset_cells hmem00 hc))).imp
          (fun h2 ↦ ⟨hc, h2⟩) (fun h1 ↦ ⟨hc, h1⟩)⟩
    have hdisj : Disjoint ((ν.hook (0, 0)).filter fun c ↦ YoungDiagram.modularEntry 2 μ c = 2)
        ((ν.hook (0, 0)).filter fun c ↦ YoungDiagram.modularEntry 2 μ c = 1) :=
      Finset.disjoint_left.mpr fun _ h2 h1 ↦ by
        have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hall, htwos] at hsum; omega
  exact ⟨hodd, by simp [μ, card_ofRowLensFin], htwos, hones, hbess⟩

/-- Images under Bessenrodt's bijection of the five odd partitions of `7`:
`(1⁷) ↦ (7)`, `(3, 1⁴) ↦ (6, 1)`, `(5, 1, 1) ↦ (5, 2)`, `(3, 3, 1) ↦ (4, 2, 1)`, and
`(7) ↦ (4, 3)`. -/
theorem bessenrodt_table_seven :
    (bessenrodtMap (diagramToOddMap (ofRowLensFin ![1, 1, 1, 1, 1, 1, 1] (by decide)))).rowLens =
      [7] ∧
    (bessenrodtMap (diagramToOddMap (ofRowLensFin ![2, 1, 1, 1, 1] (by decide)))).rowLens =
      [6, 1] ∧
    (bessenrodtMap (diagramToOddMap (ofRowLensFin ![3, 1, 1] (by decide)))).rowLens =
      [5, 2] ∧
    (bessenrodtMap (diagramToOddMap (ofRowLensFin ![2, 2, 1] (by decide)))).rowLens =
      [4, 2, 1] ∧
    (bessenrodtMap (diagramToOddMap (ofRowLensFin ![4] (by decide)))).rowLens = [4, 3] :=
  ⟨bessenrodt_rowLens_of_diagramToOdd _ _ [7] (by decide) (by decide) (by decide),
   bessenrodt_rowLens_of_diagramToOdd _ _ [6, 1] (by decide) (by decide) (by decide),
   bessenrodt_rowLens_of_diagramToOdd _ _ [5, 2] (by decide) (by decide) (by decide),
   bessenrodt_rowLens_of_diagramToOdd _ _ [4, 2, 1] (by decide) (by decide) (by decide),
   bessenrodt_rowLens_of_diagramToOdd _ _ [4, 3] (by decide) (by decide) (by decide)⟩

/-- Concrete verification of the linear refinement of Euler's partition theorem on
`λ = (4, 2, 1)` (`n = 7`, `k = 4`, `m = 5`) and `μ = (3, 3, 1)`:
`μ.colLen 0 = 3 = 2 * 5 - 7` and `μ.rowLen 0 = 3 = 1 + 2 * 4 + 2 * 7 - 4 * 5`. -/
theorem euler_refinement_seven_example :
    let lam := ofRowLensFin ![4, 2, 1] (by decide)
    let μ := ofRowLensFin ![3, 3, 1] (by decide)
    lam.IsStrictPartition ∧ YoungDiagram.IsOddPartition μ ∧
      lam.card = 7 ∧ lam.rowLen 0 = 4 ∧ YoungDiagram.schmidtWeight 2 1 lam = 5 ∧
      bessenrodtMap μ = lam ∧ μ.colLen 0 = 2 * 5 - 7 ∧
      (μ.rowLen 0 : ℤ) = 1 + 2 * 4 + 2 * 7 - 4 * 5 ∧
      μ.colLen 0 = 3 ∧ μ.rowLen 0 = 3 := by
  intro lam μ
  have hlam_lens : lam.rowLens = [4, 2, 1] :=
    rowLens_eq_of_rowLen [4, 2, 1] (fun i ↦ by
      by_cases hi : i < 3
      · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩]; lift i to Fin 3 using hi; revert i; decide
      · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
          List.getD_eq_default _ _ (by simpa using not_lt.mp hi)]) (by decide)
  have hstrict : lam.IsStrictPartition := by
    rw [YoungDiagram.isStrictPartition_iff_nodup_rowLens, hlam_lens]; decide
  have hcard : lam.card = 7 := by rw [card_ofRowLensFin]; decide
  have hrow0 : lam.rowLen 0 = 4 := rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3)
  have hsw : YoungDiagram.schmidtWeight 2 1 lam = 5 := by
    have hcol : lam.colLen 0 ≤ 2 * 2 + (1 - 1) :=
      (colLen_zero_ofRowLensFin_le _ _).trans (by decide)
    rw [YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) lam hcol,
      Finset.sum_range_succ, Finset.sum_range_one]
    change lam.rowLen (0 : Fin 3) + lam.rowLen (2 : Fin 3) = 5
    rw [rowLen_ofRowLensFin, rowLen_ofRowLensFin]; decide
  let ν₀ := ofRowLensFin ![2, 2, 1] (by decide)
  have hμ_eq : μ = diagramToOddMap ν₀ := rowLen_injective <| funext fun i ↦ by
    rw [rowLen_diagramToOddMap]
    by_cases hi : i < 3
    · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
      lift i to Fin 3 using hi; revert i; decide
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
  have hodd : YoungDiagram.IsOddPartition μ := hμ_eq ▸ isOddPartition_diagramToOddMap ν₀
  have hbess_lens : (bessenrodtMap μ).rowLens = [4, 2, 1] := by
    rw [hμ_eq]; exact bessenrodt_table_seven.2.2.2.1
  have hbess : bessenrodtMap μ = lam := rowLen_injective <| funext fun i ↦ by
    rw [← getD_rowLens, ← getD_rowLens, hbess_lens, hlam_lens]
  obtain ⟨hc_eq, hr_add, hr_int⟩ := euler_refinement hstrict (by decide : 0 < 7) hcard hrow0 hsw
    (Subtype.ext hbess : bessenrodtEquiv ⟨μ, hodd⟩ = ⟨lam, hstrict⟩)
  dsimp only at hc_eq hr_add hr_int
  exact ⟨hstrict, hodd, hcard, hrow0, hsw, hbess, hc_eq, hr_int, by omega, by omega⟩

/-- Bessenrodt's bijection $\mathrm{B}_n : \mathcal{O}_n \simeq \mathcal{D}_n$ on
`Nat.Partition` of fixed size `n`, obtained by conjugating `bessenrodtEquiv` with
`YoungDiagram.equivOddPartition n` and `YoungDiagram.equivStrictPartition n`. -/
def bessenrodtPartitionEquiv (n : ℕ) : Nat.Partition.odds n ≃ Nat.Partition.distincts n :=
  let e : { μ : _root_.YoungDiagram // μ.card = n ∧ YoungDiagram.IsOddPartition μ } ≃
      { lam : _root_.YoungDiagram // lam.card = n ∧ lam.IsStrictPartition } :=
    { toFun := fun μ ↦
        let lam := bessenrodtEquiv ⟨μ.1, μ.2.2⟩
        ⟨lam.1, (card_bessenrodtEquiv ⟨μ.1, μ.2.2⟩).trans μ.2.1, lam.2⟩
      invFun := fun lam ↦
        let μ := bessenrodtEquiv.symm ⟨lam.1, lam.2.2⟩
        have hcard : μ.1.card = n := by
          rw [← card_bessenrodtEquiv μ, bessenrodtEquiv.apply_symm_apply]; exact lam.2.1
        ⟨μ.1, hcard, μ.2⟩
      left_inv := fun μ ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (bessenrodtEquiv.symm_apply_apply ⟨μ.1, μ.2.2⟩)
      right_inv := fun lam ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (bessenrodtEquiv.apply_symm_apply ⟨lam.1, lam.2.2⟩) }
  ((YoungDiagram.equivOddPartition n).symm.trans e).trans (YoungDiagram.equivStrictPartition n)

/-- Natural-number subtraction form of the largest-part identity in the linear refinement of Euler's
partition theorem (`final_draft.tex`, line 113): `μ.1.rowLen 0 = 1 + 2 * k + 2 * n - 4 * m`. -/
theorem euler_refinement_rowLen_nat {lam : _root_.YoungDiagram} (hstrict : lam.IsStrictPartition)
    {n k m : ℕ} (hn_pos : 0 < n) (hn : lam.card = n) (hk : lam.rowLen 0 = k)
    (hm : YoungDiagram.schmidtWeight 2 1 lam = m)
    {μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }}
    (hb : bessenrodtEquiv μ = ⟨lam, hstrict⟩) :
    μ.1.rowLen 0 = 1 + 2 * k + 2 * n - 4 * m := by
  have := (euler_refinement hstrict hn_pos hn hk hm hb).2.1; omega

/-- `Nat.Partition` form of the linear refinement of Euler's partition theorem
(`final_draft.tex`, line 111). -/
theorem euler_refinement_partition {n k m : ℕ} (hn_pos : 0 < n) (lam : Nat.Partition.distincts n)
    (hk : (_root_.YoungDiagram.ofPartition lam.1).rowLen 0 = k)
    (hm : YoungDiagram.schmidtWeight 2 1 (_root_.YoungDiagram.ofPartition lam.1) = m) :
    let μ := (bessenrodtPartitionEquiv n).symm lam
    μ.1.parts.card = 2 * m - n ∧
      (_root_.YoungDiagram.ofPartition μ.1).rowLen 0 = 1 + 2 * k + 2 * n - 4 * m ∧
      ((_root_.YoungDiagram.ofPartition μ.1).rowLen 0 : ℤ) =
        1 + 2 * (k : ℤ) + 2 * (n : ℤ) - 4 * (m : ℤ) := by
  intro μ
  let lamYD := (YoungDiagram.equivStrictPartition n).symm lam
  let μYD := bessenrodtEquiv.symm ⟨lamYD.1, lamYD.2.2⟩
  have hcard : μYD.1.card = n := by
    rw [← card_bessenrodtEquiv μYD, bessenrodtEquiv.apply_symm_apply]; exact lamYD.2.1
  have hμ_val : μ = YoungDiagram.equivOddPartition n ⟨μYD.1, hcard, μYD.2⟩ := rfl
  have hof : _root_.YoungDiagram.ofPartition μ.1 = μYD.1 := by
    rw [hμ_val, YoungDiagram.equivOddPartition_apply_coe, ofPartition_toPartition hcard]
  have hparts : μ.1.parts.card = μYD.1.colLen 0 := by
    rw [hμ_val, YoungDiagram.equivOddPartition_apply_parts, Multiset.coe_card, length_rowLens]
  have hlamYD : lamYD.1 = _root_.YoungDiagram.ofPartition lam.1 :=
    YoungDiagram.equivStrictPartition_symm_apply_coe n lam
  have hb : bessenrodtEquiv μYD = ⟨lamYD.1, lamYD.2.2⟩ := bessenrodtEquiv.apply_symm_apply _
  obtain ⟨hc, _, hr_int⟩ :=
    euler_refinement lamYD.2.2 hn_pos lamYD.2.1 (hlamYD.symm ▸ hk) (hlamYD.symm ▸ hm) hb
  have hr_nat :=
    euler_refinement_rowLen_nat lamYD.2.2 hn_pos lamYD.2.1 (hlamYD.symm ▸ hk) (hlamYD.symm ▸ hm) hb
  rw [hparts, hof]
  exact ⟨hc, hr_nat, hr_int⟩

/-- Boundary behavior at `n = 0`: the empty strict partition `⊥` maps under `bessenrodtEquiv.symm`
to `⊥` (explaining the positivity hypothesis `0 < n` in `euler_refinement`). -/
theorem euler_refinement_zero :
    let lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition } :=
      ⟨⊥, _root_.YoungDiagram.isStrictPartition_bot⟩
    let μ := bessenrodtEquiv.symm lam
    μ.1 = ⊥ ∧ μ.1.colLen 0 = 0 ∧ μ.1.rowLen 0 = 0 := by
  intro lam μ
  have hμ : μ.1 = ⊥ := by
    have h1 : μ.1 = diagramToOddMap (morkInv ⊥) := by
      have h0 : μ = diagramToOddEquiv (morkBijection.symm lam) := rfl
      rw [h0, diagramToOddEquiv_apply_coe, morkBijection_symm_apply]
    rw [h1, morkInv_bot]
    exact rowLen_injective <| funext fun i ↦ by simp [rowLen_diagramToOddMap]
  rw [hμ]
  exact ⟨rfl, by simp, by simp⟩

/-- Genuine-carrier counterexample showing why Proposition 1.2 (`final_draft.tex`, lines 111–115)
requires `0 < n`: at `n = 0` (`k = 0`, `m = 0`), the empty partition `⊥` maps under
`bessenrodtEquiv.symm` to `⊥`, whose part count matches `2 * 0 - 0 = 0` (`euler_refinement_colLen`),
whereas its first part is `0 ≠ 1 = 1 + 2 * 0 + 2 * 0 - 4 * 0`. -/
theorem euler_refinement_zero_counterexample :
    ∃ (lam : _root_.YoungDiagram) (hstrict : lam.IsStrictPartition)
      (μ : { μ : _root_.YoungDiagram // YoungDiagram.IsOddPartition μ }),
      lam.card = 0 ∧ lam.rowLen 0 = 0 ∧ YoungDiagram.schmidtWeight 2 1 lam = 0 ∧
        bessenrodtEquiv μ = ⟨lam, hstrict⟩ ∧
        μ.1.colLen 0 = 2 * 0 - 0 ∧
        μ.1.rowLen 0 + 4 * 0 ≠ 1 + 2 * 0 + 2 * 0 ∧
        (μ.1.rowLen 0 : ℤ) ≠ 1 + 2 * (0 : ℤ) + 2 * (0 : ℤ) - 4 * (0 : ℤ) := by
  refine ⟨⊥, _root_.YoungDiagram.isStrictPartition_bot,
    bessenrodtEquiv.symm ⟨⊥, _root_.YoungDiagram.isStrictPartition_bot⟩,
    by simp [_root_.YoungDiagram.card], by simp, by simp,
    bessenrodtEquiv.apply_symm_apply _, ?_, ?_, ?_⟩
  · simpa using euler_refinement_zero.2.1
  · have hr := euler_refinement_zero.2.2; omega
  · have hr := euler_refinement_zero.2.2; omega

/-- Verification of the `(2, 1)`-Schmidt weights of the five strict partitions of `7`
(`final_draft.tex`, lines 126–137): `(7) ↦ 7`, `(6, 1) ↦ 6`, `(5, 2) ↦ 5`, `(4, 2, 1) ↦ 5`, and
`(4, 3) ↦ 4`. -/
theorem bessenrodt_table_seven_weights :
    YoungDiagram.schmidtWeight 2 1 (ofRowLensFin ![7] (by decide)) = 7 ∧
    YoungDiagram.schmidtWeight 2 1 (ofRowLensFin ![6, 1] (by decide)) = 6 ∧
    YoungDiagram.schmidtWeight 2 1 (ofRowLensFin ![5, 2] (by decide)) = 5 ∧
    YoungDiagram.schmidtWeight 2 1 (ofRowLensFin ![4, 2, 1] (by decide)) = 5 ∧
    YoungDiagram.schmidtWeight 2 1 (ofRowLensFin ![4, 3] (by decide)) = 4 := by
  have hcalc : ∀ {k : ℕ} (f : Fin k → ℕ) (hf : Antitone f) {r : ℕ} (hk : k ≤ 2 * r),
      YoungDiagram.schmidtWeight 2 1 (ofRowLensFin f hf) =
        ∑ i ∈ Finset.range r, (ofRowLensFin f hf).rowLen (2 * i) :=
    fun {k} f hf {r} hk ↦ by
      have hcol : (ofRowLensFin f hf).colLen 0 ≤ r * 2 + (1 - 1) :=
        (colLen_zero_ofRowLensFin_le f hf).trans (by omega)
      rw [YoungDiagram.schmidtWeight_eq_sum_range_of_le (t := 2) (r := 1) (by decide) _ hcol]
      simp [mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcalc _ _ (by decide : 1 ≤ 2 * 1), Finset.sum_range_one]
    exact rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 1)
  · rw [hcalc _ _ (by decide : 2 ≤ 2 * 1), Finset.sum_range_one]
    exact rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 2)
  · rw [hcalc _ _ (by decide : 2 ≤ 2 * 1), Finset.sum_range_one]
    exact rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 2)
  · rw [hcalc _ _ (by decide : 3 ≤ 2 * 2), Finset.sum_range_succ, Finset.sum_range_one]
    change (ofRowLensFin ![4, 2, 1] _).rowLen (0 : Fin 3) +
      (ofRowLensFin ![4, 2, 1] _).rowLen (2 : Fin 3) = 5
    rw [rowLen_ofRowLensFin, rowLen_ofRowLensFin]; decide
  · rw [hcalc _ _ (by decide : 2 ≤ 2 * 1), Finset.sum_range_one]
    exact rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 2)

end BessenrodtBijection

/-! ### Generating Function Product Identities -/

section MorkProductIdentities

open _root_.MvPowerSeries WithPiTopology

private def colLenEqEquivLe (n : ℕ) :
    { μ : _root_.YoungDiagram // μ.colLen 0 = n } ≃
      { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n } where
  toFun μ := ⟨YoungDiagram.shiftLeft μ.1, by
    rw [YoungDiagram.colLen_shiftLeft]; exact (μ.1.colLen_anti 0 1 (Nat.zero_le 1)).trans_eq μ.2⟩
  invFun ν := ⟨(ν.1.transpose.insertRow n).transpose, by
    rw [_root_.YoungDiagram.colLen_transpose]
    exact _root_.YoungDiagram.rowLen_insertRow_zero_of_le
      (by rw [_root_.YoungDiagram.rowLen_transpose]; exact ν.2)⟩
  left_inv μ := Subtype.ext <| by
    dsimp only; rw [YoungDiagram.shiftLeft_def]
    have hins := _root_.YoungDiagram.insertRow_eraseFirstRow μ.1.transpose
    rw [_root_.YoungDiagram.rowLen_transpose, μ.2] at hins
    rw [_root_.YoungDiagram.transpose_transpose, hins, _root_.YoungDiagram.transpose_transpose]
  right_inv ν := Subtype.ext <| by
    dsimp only; rw [YoungDiagram.shiftLeft_def]
    have hν : ν.1.transpose.rowLen 0 ≤ n := by rw [_root_.YoungDiagram.rowLen_transpose]; exact ν.2
    rw [_root_.YoungDiagram.transpose_transpose,
      _root_.YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le hν,
      _root_.YoungDiagram.transpose_transpose]

private lemma card_colLenEqEquivLe_symm {n : ℕ}
    (ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n }) :
    ((colLenEqEquivLe n).symm ν).1.card = ν.1.card + n := by
  change (ν.1.transpose.insertRow n).transpose.card = _
  rw [_root_.YoungDiagram.card_transpose, _root_.YoungDiagram.card_insertRow,
    _root_.YoungDiagram.card_transpose]

private lemma summable_pow_card_colLen_le {σ R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) {w : _root_.MvPowerSeries σ R} (hw : constantCoeff w = 0) :
    Summable fun ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n } ↦ w ^ ν.1.card := by
  classical rw [summable_iff_summable_coeff]; intro d
  have := YoungDiagram.finite_card_le d.degree
  let S : Set { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n } := { ν | ν.1.card ≤ d.degree }
  have hS : S.Finite := Finite.of_injective
    (fun x : S ↦ (⟨x.1.1, x.2⟩ : { μ : _root_.YoungDiagram // μ.card ≤ d.degree }))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) h)))
  refine summable_of_hasFiniteSupport <| hS.subset fun ν hν ↦ ?_
  change ν.1.card ≤ d.degree; by_contra! hgt; rw [Function.mem_support] at hν; apply hν
  have hw1 : 1 ≤ w.order := one_le_order_iff_constCoeff_eq_zero.mpr hw
  exact coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr hgt).trans_le <|
    calc (ν.1.card : ℕ∞) = ν.1.card • (1 : ℕ∞) := by simp [nsmul_eq_mul]
      _ ≤ ν.1.card • w.order := by gcongr
      _ ≤ (w ^ ν.1.card).order := le_order_pow _)

private lemma tsum_pow_card_colLen_le {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (n : ℕ) {w : _root_.MvPowerSeries σ R}
    (hw : constantCoeff w = 0) :
    (∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n }, w ^ ν.1.card) =
      invOfUnit (QAnalogue.qPochhammer w w n) 1 := by
  refine MvPowerSeries.eq_invOfUnit_of_mul_eq_one ?_
    (by rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp [hw])
  induction n with
  | zero =>
    rw [tsum_eq_single ⟨⊥, by simp⟩ fun ⟨ν, hν⟩ hne ↦ absurd (Subtype.ext <|
      _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ by
        rw [_root_.YoungDiagram.rowLen_bot]
        exact _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans i.zero_le)) hne]
    simp [_root_.YoungDiagram.card]
  | succ n ih =>
    let g : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n + 1 } → _root_.MvPowerSeries σ R :=
      fun ν ↦ w ^ ν.1.card
    have hsumm : Summable g := summable_pow_card_colLen_le (n + 1) hw
    let S : Set { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n + 1 } := { ν | ν.1.colLen 0 ≤ n }
    let e0 : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n } ≃ S :=
      ⟨fun ν ↦ ⟨⟨ν.1, ν.2.trans (Nat.le_succ n)⟩, ν.2⟩, fun ν ↦ ⟨ν.1.1, ν.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e1 : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n + 1 } ≃ ↑Sᶜ :=
      { toFun := fun ν ↦
          let μ := (colLenEqEquivLe (n + 1)).symm ν
          ⟨⟨μ.1, μ.2.le⟩, by change ¬ μ.1.colLen 0 ≤ n; rw [μ.2]; omega⟩
        invFun := fun μ ↦ colLenEqEquivLe (n + 1)
          ⟨μ.1.1, by have := μ.1.2; have : ¬ μ.1.1.colLen 0 ≤ n := μ.2; omega⟩
        left_inv := fun ν ↦ (colLenEqEquivLe (n + 1)).apply_symm_apply ν
        right_inv := fun μ ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1)
          ((colLenEqEquivLe (n + 1)).symm_apply_apply
            ⟨μ.1.1, by have := μ.1.2; have : ¬ μ.1.1.colLen 0 ≤ n := μ.2; omega⟩))) }
    have he1_eq : ∀ ν, g (e1 ν).1 = w ^ (n + 1) * g ν := fun ν ↦ by
      change w ^ ((colLenEqEquivLe (n + 1)).symm ν).1.card = _
      rw [card_colLenEqEquivLe_symm, add_comm, pow_add]
    have hs : Summable (g ∘ Subtype.val : S → _) :=
      e0.summable_iff.mp (summable_pow_card_colLen_le n hw)
    have hsc : Summable (g ∘ Subtype.val : ↑Sᶜ → _) :=
      e1.summable_iff.mp ((hsumm.mul_left (w ^ (n + 1))).congr fun ν ↦ (he1_eq ν).symm)
    have hsplit : (∑' ν, g ν) =
        (∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n }, w ^ ν.1.card) +
          w ^ (n + 1) * ∑' ν, g ν := by
      have hpart : ∑' ν, g ν = (∑' x : S, g x.1) + (∑' x : ↑Sᶜ, g x.1) :=
        (HasSum.add_compl (s := S) (f := g) hs.hasSum hsc.hasSum).tsum_eq
      have h0 : (∑' x : S, g x.1) =
          ∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n }, w ^ ν.1.card := by
        rw [← e0.tsum_eq]; rfl
      have h1 : (∑' x : ↑Sᶜ, g x.1) = w ^ (n + 1) * ∑' ν, g ν := by
        rw [← e1.tsum_eq, ← hsumm.tsum_mul_left]; exact tsum_congr he1_eq
      conv_lhs => rw [hpart, h0, h1]
    have hmul : (∑' ν, g ν) * (1 - w * w ^ n) =
        ∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n }, w ^ ν.1.card := by
      rw [← pow_succ']
      exact (by ring : (∑' ν, g ν) * (1 - w ^ (n + 1)) =
        (∑' ν, g ν) - w ^ (n + 1) * ∑' ν, g ν).trans (sub_eq_of_eq_add hsplit)
    rw [QAnalogue.qPochhammer_succ_right,
      show (∑' ν, g ν) * (QAnalogue.qPochhammer w w n * (1 - w * w ^ n)) =
        ((∑' ν, g ν) * (1 - w * w ^ n)) * QAnalogue.qPochhammer w w n from by ring, hmul, ih]

private lemma tsum_eq_tsum_colLen_qPochhammer {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R]
    {F : _root_.YoungDiagram → _root_.MvPowerSeries σ R} (hF : Summable F)
    {u w : _root_.MvPowerSeries σ R} (hw : constantCoeff w = 0)
    (hterm : ∀ n (ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n }),
      F ((colLenEqEquivLe n).symm ν).1 = u ^ n * w ^ ν.1.card) :
    (∑' μ, F μ) = ∑' n : ℕ, u ^ n * invOfUnit (QAnalogue.qPochhammer w w n) 1 := by
  let hsigma : _root_.YoungDiagram ≃ Σ n : ℕ, { μ : _root_.YoungDiagram // μ.colLen 0 = n } :=
    ⟨fun μ ↦ ⟨μ.colLen 0, ⟨μ, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl, fun ⟨n, ⟨μ, h⟩⟩ ↦ by subst h; rfl⟩
  have hfib : ∀ n, Summable fun μ : { μ : _root_.YoungDiagram // μ.colLen 0 = n } ↦
      (F ∘ hsigma.symm) ⟨n, μ⟩ := fun n ↦ ((colLenEqEquivLe n).symm.summable_iff).mp
    (((summable_pow_card_colLen_le n hw).mul_left (u ^ n)).congr fun ν ↦ (hterm n ν).symm)
  rw [← hsigma.symm.tsum_eq]; change ∑' p, (F ∘ hsigma.symm) p = _
  rw [Summable.tsum_sigma' hfib ((hsigma.symm.summable_iff).mpr hF)]
  refine tsum_congr fun n ↦ ?_
  rw [← (colLenEqEquivLe n).symm.tsum_eq]
  have hcon : (∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n },
      (F ∘ hsigma.symm) ⟨n, (colLenEqEquivLe n).symm ν⟩) =
      ∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ n }, u ^ n * w ^ ν.1.card :=
    tsum_congr (hterm n)
  rw [hcon, (summable_pow_card_colLen_le n hw).tsum_mul_left, tsum_pow_card_colLen_le n hw]

private lemma summable_pow_mul_invOfUnit {σ R : Type*} [CommRing R] [TopologicalSpace R]
    {v : _root_.MvPowerSeries σ R} (hv : constantCoeff v = 0)
    (I : ℕ → _root_.MvPowerSeries σ R) :
    Summable fun n : ℕ ↦ v ^ n * I n := by
  classical rw [summable_iff_summable_coeff]; intro d
  refine summable_of_hasFiniteSupport <| (Set.finite_Iio (d.degree + 1)).subset fun n hn ↦ ?_
  rw [Set.mem_Iio]; by_contra! hge; rw [Function.mem_support] at hn; apply hn
  have hv1 : 1 ≤ v.order := one_le_order_iff_constCoeff_eq_zero.mpr hv
  exact coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr (by omega : d.degree < n)).trans_le <|
    calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp [nsmul_eq_mul]
      _ ≤ n • v.order := by gcongr
      _ ≤ (v ^ n).order := le_order_pow _
      _ ≤ (v ^ n).order + (I n).order := le_self_add
      _ ≤ (v ^ n * I n).order := le_order_mul)

/-- Euler's $q$-series identity in `MvPowerSeries`:
`(∑' n, u ^ n * invOfUnit (qPochhammer w w n) 1) * ∏' k, (1 - u * w ^ k) = 1` whenever
`constantCoeff u = 0` and `constantCoeff w = 0`. -/
theorem hasSum_pow_mul_invOfUnit_qPochhammer_mul_tprod {σ R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] {u w : _root_.MvPowerSeries σ R}
    (hu : constantCoeff u = 0) (hw : constantCoeff w = 0) :
    (∑' n : ℕ, u ^ n * invOfUnit (QAnalogue.qPochhammer w w n) 1) *
      ∏' k : ℕ, (1 - u * w ^ k) = 1 := by
  let P : ℕ → _root_.MvPowerSeries σ R := fun n ↦ QAnalogue.qPochhammer w w n
  let I : ℕ → _root_.MvPowerSeries σ R := fun n ↦ invOfUnit (P n) 1
  have hcP : ∀ n, constantCoeff (P n) = 1 := fun n ↦ by
    dsimp [P]; rw [QAnalogue.qPochhammer_def, map_prod]
    exact Finset.prod_eq_one fun k _ ↦ by simp [hw]
  have hI_zero : I 0 = 1 :=
    (MvPowerSeries.eq_invOfUnit_of_mul_eq_one (by simp [P] : 1 * P 0 = 1) (hcP 0)).symm
  have hI_step : ∀ n, (1 - w ^ (n + 1)) * I (n + 1) = I n := fun n ↦ by
    have hmul1 : P (n + 1) * I (n + 1) = 1 := mul_invOfUnit (P (n + 1)) 1 (hcP (n + 1))
    have hmul2 : I n * P n = 1 := mul_comm (I n) (P n) ▸ mul_invOfUnit (P n) 1 (hcP n)
    have hPsucc : P (n + 1) = P n * (1 - w ^ (n + 1)) := by
      dsimp [P]; rw [QAnalogue.qPochhammer_succ_right, pow_succ']
    calc (1 - w ^ (n + 1)) * I (n + 1)
        = (I n * P n) * ((1 - w ^ (n + 1)) * I (n + 1)) := by rw [hmul2, one_mul]
      _ = I n * ((P n * (1 - w ^ (n + 1))) * I (n + 1)) := by ring
      _ = I n * (P (n + 1) * I (n + 1)) := by rw [← hPsucc]
      _ = I n := by rw [hmul1, mul_one]
  let S : _root_.MvPowerSeries σ R → _root_.MvPowerSeries σ R := fun v ↦ ∑' n : ℕ, v ^ n * I n
  have hS_step : ∀ v, constantCoeff v = 0 → S v * (1 - v) = S (v * w) := fun v hv ↦ by
    have hv_summ := summable_pow_mul_invOfUnit hv I
    have hvw_summ := summable_pow_mul_invOfUnit (v := v * w) (by simp [hv]) I
    have hvw_succ : Summable fun n : ℕ ↦ (v * w) ^ (n + 1) * I (n + 1) :=
      (summable_nat_add_iff 1).mpr hvw_summ
    have hterm : ∀ n : ℕ, v ^ (n + 1) * I (n + 1) =
        (v * w) ^ (n + 1) * I (n + 1) + v * (v ^ n * I n) := fun n ↦
      add_comm (v * (v ^ n * I n)) _ ▸ eq_add_of_sub_eq
        (calc v ^ (n + 1) * I (n + 1) - (v * w) ^ (n + 1) * I (n + 1)
            = v ^ (n + 1) * ((1 - w ^ (n + 1)) * I (n + 1)) := by rw [mul_pow]; ring
          _ = v ^ (n + 1) * I n := by rw [hI_step]
          _ = v * (v ^ n * I n) := by rw [pow_succ']; ring)
    have h1 : S v = 1 + ∑' n : ℕ, v ^ (n + 1) * I (n + 1) := by
      dsimp only [S]; rw [hv_summ.tsum_eq_zero_add, pow_zero, one_mul, hI_zero]
    have h2 : S (v * w) = 1 + ∑' n : ℕ, (v * w) ^ (n + 1) * I (n + 1) := by
      dsimp only [S]; rw [hvw_summ.tsum_eq_zero_add, pow_zero, one_mul, hI_zero]
    have hrel : S v = S (v * w) + v * S v := by
      conv_lhs => rw [h1]
      rw [h2, tsum_congr hterm, Summable.tsum_add hvw_succ (hv_summ.mul_left v),
        hv_summ.tsum_mul_left]; dsimp only [S]; ring
    exact (by ring : S v * (1 - v) = S v - v * S v).trans (sub_eq_of_eq_add hrel)
  have hS_iter : ∀ K : ℕ, S u * ∏ k ∈ Finset.range K, (1 - u * w ^ k) = S (u * w ^ K) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih,
        hS_step (u * w ^ K) (by simp [hu]), mul_assoc, ← pow_succ]
  have hu1 : 1 ≤ u.order := one_le_order_iff_constCoeff_eq_zero.mpr hu
  have hw1 : 1 ≤ w.order := one_le_order_iff_constCoeff_eq_zero.mpr hw
  have hord_uw : ∀ k : ℕ, (k + 1 : ℕ∞) ≤ (u * w ^ k).order := fun k ↦
    calc (k + 1 : ℕ∞) = 1 + k • (1 : ℕ∞) := by simp [nsmul_eq_mul, add_comm]
      _ ≤ u.order + k • w.order := by gcongr
      _ ≤ u.order + (w ^ k).order := by gcongr; exact le_order_pow _
      _ ≤ (u * w ^ k).order := le_order_mul
  have hg_zero : ∀ e : σ →₀ ℕ, ∀ k ≥ e.degree, coeff e ((1 - u * w ^ k) - 1) = 0 := fun e k hk ↦ by
    rw [sub_sub_cancel_left, map_neg, neg_eq_zero]
    exact coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr (by omega : e.degree < k + 1)).trans_le
      (by simpa using hord_uw k))
  classical
  ext d; let K := d.degree
  have hP_coeff : ∀ e' ≤ d, coeff e' (∏' k, (1 - u * w ^ k)) =
      coeff e' (∏ k ∈ Finset.range K, (1 - u * w ^ k)) := fun e' he' ↦
    MvPowerSeries.coeff_tprod_of_coeff_eventually_zero (fun e ↦ ⟨e.degree, hg_zero e⟩) (K := K)
      fun e'' he'' k hk ↦ hg_zero e'' k ((Finsupp.degree_mono (he''.trans he')).trans hk)
  have hSK_coeff : coeff d (S (u * w ^ K)) = coeff d 1 := by
    have hv_summ := summable_pow_mul_invOfUnit (v := u * w ^ K) (by simp [hu]) I
    have hv_succ : Summable fun n : ℕ ↦ (u * w ^ K) ^ (n + 1) * I (n + 1) :=
      (summable_nat_add_iff 1).mpr hv_summ
    dsimp only [S]
    rw [hv_summ.tsum_eq_zero_add, pow_zero, one_mul, hI_zero, map_add,
      ← (hv_succ.hasSum.map (coeff d) (continuous_coeff R d)).tsum_eq, Function.comp_def]
    have htail : (∑' n : ℕ, coeff d ((u * w ^ K) ^ (n + 1) * I (n + 1))) = 0 :=
      (tsum_congr fun n ↦ coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr
        (Nat.lt_succ_self d.degree)).trans_le <|
          calc (K + 1 : ℕ∞) ≤ (u * w ^ K).order := by simpa using hord_uw K
            _ = 1 • (u * w ^ K).order := (one_smul _ _).symm
            _ ≤ (n + 1) • (u * w ^ K).order := by gcongr; omega
            _ ≤ ((u * w ^ K) ^ (n + 1)).order := le_order_pow _
            _ ≤ ((u * w ^ K) ^ (n + 1)).order + (I (n + 1)).order := le_self_add
            _ ≤ ((u * w ^ K) ^ (n + 1) * I (n + 1)).order := le_order_mul)).trans tsum_zero
    rw [htail, add_zero]
  have hmain := congrArg (coeff d) (hS_iter K)
  rw [hSK_coeff, coeff_mul] at hmain; rw [coeff_mul]
  refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans hmain
  rw [Finset.mem_antidiagonal] at hp; rw [hP_coeff p.2 ((le_add_left le_rfl).trans hp.le)]

/-- Univariate generating function form of Schmidt's theorem. -/
theorem schmidt_gf_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
      (X () : _root_.MvPowerSeries Unit R) ^ YoungDiagram.schmidtWeight 2 1 lam.1) *
      ∏' n : ℕ, (1 - (X () : _root_.MvPowerSeries Unit R) ^ (n + 1)) = 1 := by
  let q : _root_.MvPowerSeries Unit R := X ()
  have hq0 : constantCoeff q = 0 := by simp [q]
  have hsumm : Summable fun μ : _root_.YoungDiagram ↦ q ^ μ.card := by
    let e : _root_.YoungDiagram → Unit →₀ ℕ := fun μ ↦ Finsupp.single () μ.card
    have hfin : ∀ d : Unit →₀ ℕ, Finite { μ : _root_.YoungDiagram // e μ = d } := fun d ↦ by
      have := YoungDiagram.finite_card_le (d ())
      exact Finite.of_injective (fun x ↦ (⟨x.1, by
        have h := congrArg (fun f : Unit →₀ ℕ ↦ f ()) x.2; simp [e] at h; omega⟩ :
        { μ : _root_.YoungDiagram // μ.card ≤ d () }))
        (fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h))
    exact (MvPowerSeries.summable_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R))).congr
      fun μ ↦ by simp [q, e, X_pow_eq]
  have hbij : (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
        q ^ YoungDiagram.schmidtWeight 2 1 lam.1) = ∑' μ : _root_.YoungDiagram, q ^ μ.card := by
    rw [← morkBijection.tsum_eq]
    exact tsum_congr fun μ ↦ by rw [morkBijection_apply_coe, schmidtWeight_two_one_morkMap]
  rw [hbij, tsum_eq_tsum_colLen_qPochhammer hsumm hq0 (u := q) fun n ν ↦ by
    rw [card_colLenEqEquivLe_symm, add_comm, pow_add]]
  simpa [q, pow_succ'] using hasSum_pow_mul_invOfUnit_qPochhammer_mul_tprod hq0 hq0

private lemma summable_mork_bivariate {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : _root_.YoungDiagram → ℕ) :
    Summable fun μ : _root_.YoungDiagram ↦
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (2 * μ.card - μ.colLen 0) *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ f μ := by
  let e : _root_.YoungDiagram → Fin 2 →₀ ℕ := fun μ ↦
    Finsupp.single 0 (2 * μ.card - μ.colLen 0) + Finsupp.single 1 (f μ)
  have hfin : ∀ d : Fin 2 →₀ ℕ, Finite { μ : _root_.YoungDiagram // e μ = d } := fun d ↦ by
    have := YoungDiagram.finite_card_le (d 0)
    refine Finite.of_injective (fun x ↦ (⟨x.1, ?_⟩ : { μ : _root_.YoungDiagram // μ.card ≤ d 0 }))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h))
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) x.2
    have hle := YoungDiagram.card_shiftLeft_add_colLen_zero x.1; simp [e] at h0; omega
  exact (MvPowerSeries.summable_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R))).congr
    fun μ ↦ by simp [e, X_pow_eq, monomial_mul_monomial]

private lemma tsum_mork_bivariate_eq_qPochhammer {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (c : ℕ) (hc : c ≤ 1) :
    (∑' μ : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (2 * μ.card - μ.colLen 0) *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (μ.card - c * μ.colLen 0)) =
      ∑' n : ℕ, ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (1 - c) * X 0) ^ n *
        invOfUnit (QAnalogue.qPochhammer (X 1 * X 0 ^ 2) (X 1 * X 0 ^ 2) n) 1 :=
  tsum_eq_tsum_colLen_qPochhammer (summable_mork_bivariate _) (by simp) fun n ν ↦ by
    rw [card_colLenEqEquivLe_symm, ((colLenEqEquivLe n).symm ν).2,
      show 2 * (ν.1.card + n) - n = n + 2 * ν.1.card from by omega]
    rcases Nat.eq_zero_or_pos c with rfl | _
    · simp only [zero_mul, Nat.sub_zero, pow_one, mul_pow, pow_add, pow_mul]; ring
    · obtain rfl : c = 1 := by omega
      simp only [one_mul, Nat.sub_self, pow_zero, Nat.add_sub_cancel, mul_pow, pow_add, pow_mul]
      ring

/-- First bivariate product identity for strict partitions weighted by `(2, 1)`-Schmidt weight:
`(∑_{λ ∈ D} z^{|λ|} q^{λ₁ + λ₃ + ⋯}) * ∏_{n ≥ 0} (1 - q^{n+1} z^{2n+1}) = 1`. -/
theorem mork_product_identity_1 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam.1) *
      ∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * (X 0) ^ (2 * n + 1)) =
      1 := by
  have hbij : (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
          (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam.1) =
      ∑' μ : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (2 * μ.card - μ.colLen 0) *
          (X 1) ^ (μ.card - 0 * μ.colLen 0) :=
    (morkBijection.tsum_eq _).symm.trans <| tsum_congr fun μ ↦ by
      simp [morkBijection_apply_coe, card_morkMap, schmidtWeight_two_one_morkMap]
  rw [hbij, tsum_mork_bivariate_eq_qPochhammer 0 (Nat.zero_le 1), Nat.sub_zero,
    ← (tprod_congr fun n ↦ by rw [pow_one, mul_pow, ← pow_mul, pow_succ']; ring :
      (∏' n : ℕ, (1 - ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ 1 * X 0) *
        (X 1 * X 0 ^ 2) ^ n)) = _)]
  exact hasSum_pow_mul_invOfUnit_qPochhammer_mul_tprod (by simp) (by simp)

/-- `invOfUnit` form of `mork_product_identity_1`. -/
theorem mork_product_identity_1_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam.1) =
      invOfUnit
        (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * (X 0) ^ (2 * n + 1)))
        1 :=
  MvPowerSeries.eq_invOfUnit_of_mul_eq_one mork_product_identity_1 <|
    MvPowerSeries.constantCoeff_tprod_eq_one fun n ↦ by simp

/-- Second bivariate product identity for strict partitions weighted by `(2, 2)`-Schmidt weight:
`(∑_{λ ∈ D} z^{|λ|} q^{λ₂ + λ₄ + ⋯}) * ∏_{n ≥ 0} (1 - q^n z^{2n+1}) = 1`. -/
theorem mork_product_identity_2 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight 2 2 lam.1) *
      ∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ n * (X 0) ^ (2 * n + 1)) = 1 := by
  have hbij : (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
          (X 1) ^ YoungDiagram.schmidtWeight 2 2 lam.1) =
      ∑' μ : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (2 * μ.card - μ.colLen 0) *
          (X 1) ^ (μ.card - 1 * μ.colLen 0) :=
    (morkBijection.tsum_eq _).symm.trans <| tsum_congr fun μ ↦ by
      simp [morkBijection_apply_coe, card_morkMap, schmidtWeight_two_two_morkMap]
  rw [hbij, tsum_mork_bivariate_eq_qPochhammer 1 le_rfl, Nat.sub_self,
    ← (tprod_congr fun n ↦ by rw [pow_zero, one_mul, mul_pow, ← pow_mul, pow_succ]; ring :
      (∏' n : ℕ, (1 - ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ 0 * X 0) *
        (X 1 * X 0 ^ 2) ^ n)) = _)]
  exact hasSum_pow_mul_invOfUnit_qPochhammer_mul_tprod (by simp) (by simp)

/-- `invOfUnit` form of `mork_product_identity_2`. -/
theorem mork_product_identity_2_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight 2 2 lam.1) =
      invOfUnit
        (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ n * (X 0) ^ (2 * n + 1))) 1 :=
  MvPowerSeries.eq_invOfUnit_of_mul_eq_one mork_product_identity_2 <|
    MvPowerSeries.constantCoeff_tprod_eq_one fun n ↦ by simp

/-- Generating-function equality corresponding to Schmidt's theorem (`final_draft.tex`,
lines 84–87): `∑_{λ ∈ D} q^{λ₁ + λ₃ + ⋯} = ∑_{μ ∈ P} q^{|μ|}`. -/
theorem schmidt_gf_eq_partition_tsum {R : Type*} [CommRing R] [TopologicalSpace R] :
    (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
      (X () : _root_.MvPowerSeries Unit R) ^ YoungDiagram.schmidtWeight 2 1 lam.1) =
      ∑' μ : _root_.YoungDiagram, (X () : _root_.MvPowerSeries Unit R) ^ μ.card := by
  rw [← morkBijection.tsum_eq]
  exact tsum_congr fun μ ↦ by rw [morkBijection_apply_coe, schmidtWeight_two_one_morkMap]

/-- `invOfUnit` form of the univariate Schmidt generating function (`final_draft.tex`,
lines 89–90): `∑_{λ ∈ D} q^{λ₁ + λ₃ + ⋯} = 1 / (q; q)_∞`. -/
theorem schmidt_gf_eq_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
      (X () : _root_.MvPowerSeries Unit R) ^ YoungDiagram.schmidtWeight 2 1 lam.1) =
      invOfUnit (∏' n : ℕ, (1 - (X () : _root_.MvPowerSeries Unit R) ^ (n + 1))) 1 :=
  MvPowerSeries.eq_invOfUnit_of_mul_eq_one schmidt_gf_mul_tprod <|
    MvPowerSeries.constantCoeff_tprod_eq_one fun n ↦ by simp

/-- Coefficient extraction from `mork_product_identity_1` (`final_draft.tex`, lines 169–186):
the coefficient of `z^m q^n` in `∑_{λ ∈ D} z^{|λ|} q^{λ₁ + λ₃ + ⋯}` equals the coefficient of `z^m`
in the refinement polynomial `p_n(z) = ∑_{μ ⊢ n} z^{2n - ℓ(μ)}`. -/
theorem mork_product_identity_1_coeff_q {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (n m : ℕ) :
    coeff (Finsupp.single 0 m + Finsupp.single 1 n)
      (∑' lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
          (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam.1) =
      (∑ p : Nat.Partition n, (Polynomial.X : Polynomial R) ^ (2 * n - p.parts.card)).coeff m := by
  classical
  let D := { lam : _root_.YoungDiagram // lam.IsStrictPartition }
  let e : D → (Fin 2 →₀ ℕ) := fun lam ↦
    Finsupp.single 0 lam.1.card + Finsupp.single 1 (YoungDiagram.schmidtWeight 2 1 lam.1)
  have hfin : ∀ d : Fin 2 →₀ ℕ, Finite { lam : D // e lam = d } := fun d ↦ by
    have := YoungDiagram.finite_card_le (d 0)
    refine Finite.of_injective
      (fun x : { lam : D // e lam = d } ↦
        (⟨x.1.1, ?_⟩ : { μ : _root_.YoungDiagram // μ.card ≤ d 0 }))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) h)))
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) x.2
    simp [e] at h0
    exact h0.le
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n
  let _ := Fintype.ofFinite { lam : D // e lam = d₀ }
  have hlhs : coeff d₀ (∑' lam : D,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam.1) =
      ∑ _lam : { lam : D // e lam = d₀ }, (1 : R) := by
    have hterm : (fun lam : D ↦ (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam.1) =
        fun lam : D ↦ monomial (e lam) (1 : R) :=
      funext fun lam ↦ by simp [e, X_pow_eq, monomial_mul_monomial]
    rw [hterm, MvPowerSeries.coeff_tsum_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R)) d₀]
  rw [hlhs, ← schmidt_refinement_poly_eq n]
  let A := { lam : _root_.YoungDiagram //
    lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = n }
  have hrhs : (∑ lam : A, (Polynomial.X : Polynomial R) ^ lam.1.card).coeff m =
      ∑ _lam : { lam : A // lam.1.card = m }, (1 : R) := by
    have hcoeff : ∀ s : Finset A,
        (∑ lam ∈ s, (Polynomial.X : Polynomial R) ^ lam.1.card).coeff m =
          ∑ lam ∈ s, if m = lam.1.card then (1 : R) else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha,
          Polynomial.coeff_X_pow]
    rw [hcoeff, ← Finset.sum_filter]
    simp_rw [eq_comm (a := m)]
    refine Finset.sum_subtype (Finset.univ.filter fun lam : A ↦ lam.1.card = m)
      (p := fun lam : A ↦ lam.1.card = m) (fun lam ↦ by simp) (fun _ ↦ (1 : R))
  have hequiv : { lam : D // e lam = d₀ } ≃ { lam : A // lam.1.card = m } :=
    { toFun := fun x ↦
        have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) x.2
        have h1 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) x.2
        have hm' : x.1.1.card = m := by
          simpa [e, d₀, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using h0
        have hn' : YoungDiagram.schmidtWeight 2 1 x.1.1 = n := by
          simpa [e, d₀, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using h1
        ⟨⟨x.1.1, x.1.2, hn'⟩, hm'⟩
      invFun := fun y ↦
        ⟨⟨y.1.1, y.1.2.1⟩, by simp [e, d₀, y.2, y.1.2.2]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hrhs]
  exact Fintype.sum_equiv hequiv _ _ fun _ ↦ rfl

/-- Infinitely many strict partitions have `(2, 2)`-Schmidt weight `0` (`final_draft.tex`,
lines 188–190), witnessed by the one-part partitions `(k + 1)` for `k : ℕ`. -/
theorem infinite_isStrictPartition_schmidtWeight_two_two_zero :
    Infinite { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 2 lam = 0 } := by
  let hf : ∀ k : ℕ, Antitone ![k + 1] := fun k i j _ ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact le_rfl
  let f : ℕ → { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 2 lam = 0 } := fun k ↦
    ⟨_root_.YoungDiagram.ofRowLensFin ![k + 1] (hf k), by
      rw [_root_.YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]; intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [zero_add]
        rw [_root_.YoungDiagram.rowLen_ofRowLensFin ![k + 1] (hf k) (⟨0, by decide⟩ : Fin 1)]
          at hi ⊢
        rw [_root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![k + 1] (hf k)
          (by decide : 1 ≤ 1)]
        simp
      · rw [_root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![k + 1] (hf k)
            (by omega : 1 ≤ i)] at hi
        omega,
      YoungDiagram.schmidtWeight_eq_zero_of_colLen_lt
        ((_root_.YoungDiagram.colLen_zero_ofRowLensFin_le ![k + 1] (hf k)).trans_lt
          (by decide : 1 < 2))⟩
  refine Infinite.of_injective f fun a b hab ↦ ?_
  have h0 := congrArg (fun z ↦ z.1.rowLen 0) hab
  simp only [f] at h0
  rw [_root_.YoungDiagram.rowLen_ofRowLensFin ![a + 1] (hf a) (⟨0, by decide⟩ : Fin 1),
    _root_.YoungDiagram.rowLen_ofRowLensFin ![b + 1] (hf b) (⟨0, by decide⟩ : Fin 1)] at h0
  simpa using h0

end MorkProductIdentities

/-! ### Generalized $m$-Modular Bessenrodt Map (`Further work`) -/

section GeneralizedBessenrodt

open _root_.YoungDiagram

/-- Row `k` of the generalized $m$-modular Bessenrodt map (`final_draft.tex`, lines 800–804):
for `k = i * m + r` (`0 ≤ r < m`), counts the cells in the `i`-th diagonal hook of
`modularShape m μ` whose `m`-modular entry is at least `r + 1`. -/
def generalizedBessenrodtRowLen (m : ℕ) (μ : _root_.YoungDiagram) (k : ℕ) : ℕ :=
  let ν := YoungDiagram.modularShape m μ
  if m = 0 then 0
  else if (k / m, k / m) ∈ ν then
    ((ν.hook (k / m, k / m)).filter fun c ↦ k % m + 1 ≤ YoungDiagram.modularEntry m μ c).card
  else 0

/-- `generalizedBessenrodtRowLen m μ` is antitone on `ℕ`. -/
theorem generalizedBessenrodtRowLen_anti (m : ℕ) (μ : _root_.YoungDiagram) :
    Antitone (generalizedBessenrodtRowLen m μ) := by
  let ν := YoungDiagram.modularShape m μ
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [generalizedBessenrodtRowLen]
  · have hdiv_mod : m * (k / m) + k % m = k := Nat.div_add_mod k m
    have hmod_lt : k % m < m := Nat.mod_lt k hm
    by_cases hr : k % m + 1 < m
    · have hk1 : k + 1 = (k % m + 1) + m * (k / m) := by omega
      have hdiv_eq : (k + 1) / m = k / m := by
        rw [hk1, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add]
      have hmod_eq : (k + 1) % m = k % m + 1 := by
        rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      dsimp only [generalizedBessenrodtRowLen]
      rw [ite_eq_right hm.ne', ite_eq_right hm.ne', hdiv_eq, hmod_eq]
      split_ifs with hi
      · exact Finset.card_le_card fun c hc ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hc).1, by have := (Finset.mem_filter.mp hc).2; omega⟩
      · exact le_rfl
    · have hrem : k % m + 1 = m := by omega
      have hk1 : k + 1 = m * (k / m + 1) := by
        calc k + 1 = m * (k / m) + (k % m + 1) := by omega
          _ = m * (k / m) + m := by rw [hrem]
          _ = m * (k / m + 1) := by ring
      have hdiv_succ : (k + 1) / m = k / m + 1 := by
        rw [hk1, Nat.mul_div_cancel_left _ hm]
      have hmod_zero : (k + 1) % m = 0 := by
        rw [hk1, Nat.mul_mod_right]
      let i := k / m
      dsimp only [generalizedBessenrodtRowLen]
      rw [ite_eq_right hm.ne', ite_eq_right hm.ne', hdiv_succ, hmod_zero]
      change (if (i + 1, i + 1) ∈ ν then _ else 0) ≤ (if (i, i) ∈ ν then _ else 0)
      split_ifs with hi1 hi
      · have hle_hook : ((ν.hook (i + 1, i + 1)).filter fun c ↦
            0 + 1 ≤ YoungDiagram.modularEntry m μ c).card ≤ ν.hookLength (i + 1, i + 1) := by
          rw [← card_hook]; exact Finset.card_filter_le _ _
        have hge_hook : ν.hookLength (i, i + 1) ≤ ((ν.hook (i, i)).filter fun c ↦
            k % m + 1 ≤ YoungDiagram.modularEntry m μ c).card := by
          have hi01 : (i, i + 1) ∈ ν := ν.up_left_mem (Nat.le_succ i) le_rfl hi1
          have hmork : morkRowLen ν (2 * i + 1) = ν.hookLength (i, i + 1) := by
            rw [morkRowLen_two_mul_add_one, ite_eq_left hi01]
          rw [← hmork, ← card_filter_hook_succ_col i]
          refine Finset.card_le_card fun c hc ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          have hc1 : (c.1, c.2 + 1) ∈ YoungDiagram.modularShape m μ :=
            (Finset.mem_filter.mp hc).2
          have hent : YoungDiagram.modularEntry m μ c = m := by
            rw [YoungDiagram.modularEntry_def, ite_eq_left hc1]
          omega
        have hhook_cmp : ν.hookLength (i + 1, i + 1) ≤ ν.hookLength (i, i + 1) := by
          have hmem11 := mem_iff_lt_rowLen.mp hi1
          have hmem11c := mem_iff_lt_colLen.mp hi1
          have hmem01 := mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.le_succ i) le_rfl hi1)
          have hrow_le := ν.rowLen_anti i (i + 1) (Nat.le_succ i)
          simp only [hookLength_def, armLength_def, legLength_def]
          omega
        exact hle_hook.trans (hhook_cmp.trans hge_hook)
      · exact absurd (ν.up_left_mem (Nat.le_succ i) (Nat.le_succ i) hi1) hi
      · exact Nat.zero_le _
      · exact Nat.zero_le _

/-- `generalizedBessenrodtRowLen m μ k = 0` for
`m * (YoungDiagram.modularShape m μ).durfeeLen ≤ k`. -/
theorem generalizedBessenrodtRowLen_eq_zero_of_le {m : ℕ} {μ : _root_.YoungDiagram} {k : ℕ}
    (hk : m * (YoungDiagram.modularShape m μ).durfeeLen ≤ k) :
    generalizedBessenrodtRowLen m μ k = 0 := by
  dsimp only [generalizedBessenrodtRowLen]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ite_eq_right hm.ne', ite_eq_right]; intro hmem
    have hlt := diag_mem_iff_lt_durfeeLen.mp hmem
    have hmul : m * (k / m + 1) ≤ m * (YoungDiagram.modularShape m μ).durfeeLen :=
      Nat.mul_le_mul_left m hlt
    rw [Nat.mul_add, mul_one] at hmul
    have hdiv := Nat.div_add_mod k m
    have hmod := Nat.mod_lt k hm
    omega

/-- Generalized $m$-modular Bessenrodt map (`final_draft.tex`, lines 800–804), mapping a
partition `μ` to the Young diagram whose rows are the threshold counts of entries `1..m` across
the diagonal hooks of `modularShape m μ`. -/
def generalizedBessenrodtMap (m : ℕ) (μ : _root_.YoungDiagram) : _root_.YoungDiagram :=
  ofRowLensFin (fun k : Fin (m * (YoungDiagram.modularShape m μ).durfeeLen) ↦
      generalizedBessenrodtRowLen m μ k)
    (show Antitone _ from fun _ _ h ↦ generalizedBessenrodtRowLen_anti m μ h)

@[simp] theorem rowLen_generalizedBessenrodtMap (m : ℕ) (μ : _root_.YoungDiagram) (k : ℕ) :
    (generalizedBessenrodtMap m μ).rowLen k = generalizedBessenrodtRowLen m μ k := by
  rw [generalizedBessenrodtMap]
  by_cases hk : k < m * (YoungDiagram.modularShape m μ).durfeeLen
  · exact rowLen_ofRowLensFin _ _ ⟨k, hk⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hk),
      generalizedBessenrodtRowLen_eq_zero_of_le (not_lt.mp hk)]

private lemma mem_staircase3_iff (c : ℕ × ℕ) :
    c ∈ ofRowLensFin ![3, 2, 1] (by decide) ↔
      (c.1 = 0 ∧ c.2 < 3) ∨ (c.1 = 1 ∧ c.2 < 2) ∨ (c.1 = 2 ∧ c.2 < 1) := by
  rw [mem_iff_lt_rowLen]
  match c.1 with
  | 0 => simp [rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3)]
  | 1 => simp [rowLen_ofRowLensFin _ _ (⟨1, by decide⟩ : Fin 3)]
  | 2 => simp [rowLen_ofRowLensFin _ _ (⟨2, by decide⟩ : Fin 3)]
  | _ + 3 =>
    simp [rowLen_ofRowLensFin_eq_zero_of_le ![3, 2, 1] (by decide) (by omega : 3 ≤ _ + 3)]

private lemma hook_staircase3_zero :
    (ofRowLensFin ![3, 2, 1] (by decide)).hook (0, 0) =
      {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)} := by
  ext ⟨r, s⟩
  simp only [mem_hook, mem_staircase3_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma hook_staircase3_one :
    (ofRowLensFin ![3, 2, 1] (by decide)).hook (1, 1) = {(1, 1)} := by
  ext ⟨r, s⟩
  simp only [mem_hook, mem_staircase3_iff, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma three_modular_collision_rowLens (μ : _root_.YoungDiagram)
    (hν : YoungDiagram.modularShape 3 μ = ofRowLensFin ![3, 2, 1] (by decide))
    (hr0 : μ.rowLen 0 = 8 ∨ μ.rowLen 0 = 7) (hr1 : μ.rowLen 1 = 4)
    (hr2 : μ.rowLen 2 = if μ.rowLen 0 = 8 then 1 else 2) :
    (generalizedBessenrodtMap 3 μ).rowLens = [5, 4, 3, 1] := by
  let f : ℕ → ℕ := fun r ↦ match r with
    | 0 => if μ.rowLen 0 = 8 then 8 else 7
    | 1 => 4
    | 2 => if μ.rowLen 0 = 8 then 1 else 2
    | _ => 0
  have hf_eq : ∀ i, μ.rowLen i = f i := fun i ↦ by
    match i with
    | 0 =>
      rcases hr0 with h8 | h7
      · simp [f, h8]
      · simp [f, h7]
    | 1 => simp [f, hr1]
    | 2 => simp [f, hr2]
    | i + 3 =>
      have h0 := rowLen_ofRowLensFin_eq_zero_of_le ![3, 2, 1] (by decide) (by omega : 3 ≤ i + 3)
      rw [← hν, YoungDiagram.rowLen_modularShape] at h0
      simp only [f]
      omega
  refine rowLens_eq_of_rowLen [5, 4, 3, 1] (fun k ↦ ?_) (by decide)
  rw [rowLen_generalizedBessenrodtMap]
  dsimp only [generalizedBessenrodtRowLen]
  rw [hν, ite_eq_right (by decide : 3 ≠ 0)]
  by_cases hk : k < 6
  · have hent : ∀ c : ℕ × ℕ, YoungDiagram.modularEntry 3 μ c =
        if (c.1, c.2 + 1) ∈ ofRowLensFin ![3, 2, 1] (by decide) then 3
        else if c ∈ ofRowLensFin ![3, 2, 1] (by decide) then f c.1 - 3 * c.2
        else 0 := fun c ↦ by
      rw [YoungDiagram.modularEntry_def, hν, hf_eq]
    simp_rw [hent, mem_staircase3_iff, f]
    rcases hr0 with h8 | h7
    · simp only [h8, ↓reduceIte]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hook_staircase3_zero]; decide
      · rw [hook_staircase3_zero]; decide
      · rw [hook_staircase3_zero]; decide
      · rw [hook_staircase3_one]; decide
      · rw [hook_staircase3_one]; decide
      · rw [hook_staircase3_one]; decide
    · simp only [h7, Nat.reduceEqDiff, ↓reduceIte]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hook_staircase3_zero]; decide
      · rw [hook_staircase3_zero]; decide
      · rw [hook_staircase3_zero]; decide
      · rw [hook_staircase3_one]; decide
      · rw [hook_staircase3_one]; decide
      · rw [hook_staircase3_one]; decide
  · rw [ite_eq_right, List.getD_eq_default _ _ (by simp; omega)]
    intro hmem
    rw [mem_staircase3_iff] at hmem
    omega

/-- Non-injectivity of the generalized `3`-modular Bessenrodt map (`final_draft.tex`,
lines 805–817): the distinct partitions `(8, 4, 1)` and `(7, 4, 2)` both map to `(5, 4, 3, 1)`. -/
theorem generalizedBessenrodt_three_collision :
    let μ₁ := ofRowLensFin ![8, 4, 1] (by decide)
    let μ₂ := ofRowLensFin ![7, 4, 2] (by decide)
    μ₁ ≠ μ₂ ∧
      (generalizedBessenrodtMap 3 μ₁).rowLens = [5, 4, 3, 1] ∧
      (generalizedBessenrodtMap 3 μ₂).rowLens = [5, 4, 3, 1] := by
  intro μ₁ μ₂
  have hne : μ₁ ≠ μ₂ := fun h ↦ by
    have h0 := congrArg (fun d : _root_.YoungDiagram ↦ d.rowLen 0) h
    have r1 : μ₁.rowLen 0 = 8 := rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3)
    have r2 : μ₂.rowLen 0 = 7 := rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3)
    omega
  have hν₁ : YoungDiagram.modularShape 3 μ₁ = ofRowLensFin ![3, 2, 1] (by decide) :=
    rowLen_injective <| funext fun i ↦ by
      rw [YoungDiagram.rowLen_modularShape]
      by_cases hi : i < 3
      · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
        lift i to Fin 3 using hi; revert i; decide
      · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
          rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
  have hν₂ : YoungDiagram.modularShape 3 μ₂ = ofRowLensFin ![3, 2, 1] (by decide) :=
    rowLen_injective <| funext fun i ↦ by
      rw [YoungDiagram.rowLen_modularShape]
      by_cases hi : i < 3
      · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
        lift i to Fin 3 using hi; revert i; decide
      · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
          rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
  refine ⟨hne, ?_, ?_⟩
  · exact three_modular_collision_rowLens μ₁ hν₁
      (Or.inl (rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3)))
      (rowLen_ofRowLensFin _ _ (⟨1, by decide⟩ : Fin 3))
      (by rw [rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3),
            rowLen_ofRowLensFin _ _ (⟨2, by decide⟩ : Fin 3)]; rfl)
  · exact three_modular_collision_rowLens μ₂ hν₂
      (Or.inr (rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3)))
      (rowLen_ofRowLensFin _ _ (⟨1, by decide⟩ : Fin 3))
      (by rw [rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 3),
            rowLen_ofRowLensFin _ _ (⟨2, by decide⟩ : Fin 3)]; rfl)

end GeneralizedBessenrodt

end Papers.arxiv_2207_14586
