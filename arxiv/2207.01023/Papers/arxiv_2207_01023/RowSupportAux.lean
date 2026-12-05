module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.MatrixAux

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row-Support Counts and Block-Matrix Builders for `arXiv:2207.01023`

Row-support subsets `rowSupport M c`, support multiplicity counts `supportCount M S`,
disjoint-support upper bounds, singleton/pair elimination lemmas, and horizontal block-matrix
builders for Mirko Horňák, *"On the achromatic number of the Cartesian product of two complete
graphs"* (`arXiv:2207.01023`), formalized on canonical `SimpleGraph` and `Finset` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.rowSupport`: set of row indices in which color `c` appears.
- `Papers.arxiv_2207_01023.supportCount`: number of colors whose row-support equals `S`.
- `Papers.arxiv_2207_01023.rowSupport_nonempty`: every color in `MatClass p q Finset.univ`
  appears in at least one row when `1 ≤ p` and `1 ≤ q`.
- `Papers.arxiv_2207_01023.supportCount_empty`: no color has empty row-support when `1 ≤ p`
  and `1 ≤ q`.
- `Papers.arxiv_2207_01023.sum_supportCount_eq`: the sum of `supportCount M S` over all
  subsets `S : Finset (Fin p)` equals `a`.
- `Papers.arxiv_2207_01023.sum_supportCount_mem_eq`: for each row `i`, the sum of
  `supportCount M S` over subsets `S` containing `i` equals `q`.
- `Papers.arxiv_2207_01023.sum_rowSupport_card_eq_mul`: the weighted sum
  `∑ S, S.card * supportCount M S` equals `p * q`.
- `Papers.arxiv_2207_01023.sum_supportCount_subset_le`: if `Disjoint A B` and
  `0 < supportCount M A`, then `∑ S ∈ B.powerset, supportCount M S ≤ A.card * B.card`.
- `Papers.arxiv_2207_01023.achrCompleteProd_le_of_supportCount_singleton_pos`: if
  `0 < supportCount M {i}`, then `a ≤ p + q - 1`.
- `Papers.arxiv_2207_01023.supportCount_singleton_eq_zero`: if `p + q ≤ a`, then
  `supportCount M {i} = 0` for all `i`.
- `Papers.arxiv_2207_01023.card_le_card_mul_of_forall_not_disjoint`: if every active row-support
  meets `U`, then `a ≤ U.card * q`.
- `Papers.arxiv_2207_01023.achrCompleteProd_le_two_mul_of_paired_edge`: if `i ≠ j` and no
  active support is disjoint from `{i, j}`, then `a ≤ 2 * q`.
- `Papers.arxiv_2207_01023.le_achrCompleteProd_of_isCompleteBoxMatrix`: lower bound
  `a ≤ achrCompleteProd p q` from any complete box matrix `Fin p → β → γ`.
- `Papers.arxiv_2207_01023.matStarClass_nonempty_of_isRowCompleteBoxMatrix`: witness in
  `MatStarClass p q C` from any row-complete box matrix `Fin p → β → γ`.
- `Papers.arxiv_2207_01023.isProperBoxMatrix_sumElim`: horizontal concatenation of two proper
  matrices with disjoint color ranges is proper.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. Row-Supports and Support Multiplicities -/

/-- The set of row indices `i : Fin p` in which color `c : Fin a` appears in `M`. -/
@[expose] def rowSupport {p q a : ℕ} (M : Fin p → Fin q → Fin a) (c : Fin a) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ ∃ j : Fin q, M i j = c

/-- Definitional expansion of `rowSupport`. -/
theorem rowSupport_def {p q a : ℕ} (M : Fin p → Fin q → Fin a) (c : Fin a) :
    rowSupport M c = Finset.univ.filter fun i ↦ ∃ j : Fin q, M i j = c :=
  rfl

/-- Membership characterization for `rowSupport`. -/
@[simp, grind =]
theorem mem_rowSupport_iff {p q a : ℕ} {M : Fin p → Fin q → Fin a} {c : Fin a} {i : Fin p} :
    i ∈ rowSupport M c ↔ ∃ j : Fin q, M i j = c := by
  simp [rowSupport]

/-- The number of colors `c : Fin a` whose row-support in `M` equals `S`. -/
@[expose] def supportCount {p q a : ℕ} (M : Fin p → Fin q → Fin a) (S : Finset (Fin p)) : ℕ :=
  (Finset.univ.filter fun c : Fin a ↦ rowSupport M c = S).card

/-- Definitional expansion of `supportCount`. -/
theorem supportCount_def {p q a : ℕ} (M : Fin p → Fin q → Fin a) (S : Finset (Fin p)) :
    supportCount M S = (Finset.univ.filter fun c : Fin a ↦ rowSupport M c = S).card :=
  rfl

/-- Cardinality characterization for `supportCount`. -/
theorem supportCount_eq_card {p q a : ℕ} (M : Fin p → Fin q → Fin a) (S : Finset (Fin p)) :
    supportCount M S = (Finset.univ.filter fun c : Fin a ↦ rowSupport M c = S).card :=
  rfl

/-- In a complete matrix `M ∈ MatClass p q Finset.univ` (`1 ≤ p`, `1 ≤ q`), every color appears
in at least one row. -/
theorem rowSupport_nonempty {p q a : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {M : Fin p → Fin q → Fin a} (hM : M ∈ MatClass p q Finset.univ) (c : Fin a) :
    (rowSupport M c).Nonempty := by
  rcases (mem_matClass_iff).mp hM with ⟨_, _, hcomp⟩
  by_cases hsub : ∃ c₂ : Fin a, c₂ ≠ c
  · obtain ⟨c₂, hne⟩ := hsub
    rcases hcomp c (Finset.mem_univ _) c₂ (Finset.mem_univ _) hne.symm with
      ⟨i, j₁, _, h1, _⟩ | ⟨j, i₁, _, h1, _⟩
    · exact ⟨i, mem_rowSupport_iff.mpr ⟨j₁, h1⟩⟩
    · exact ⟨i₁, mem_rowSupport_iff.mpr ⟨j, h1⟩⟩
  · push Not at hsub
    let i₀ : Fin p := ⟨0, hp⟩
    let j₀ : Fin q := ⟨0, hq⟩
    exact ⟨i₀, mem_rowSupport_iff.mpr ⟨j₀, hsub (M i₀ j₀)⟩⟩

/-- In a complete matrix `M ∈ MatClass p q Finset.univ` (`1 ≤ p`, `1 ≤ q`), no color has empty
row-support. -/
theorem supportCount_empty {p q a : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {M : Fin p → Fin q → Fin a} (hM : M ∈ MatClass p q Finset.univ) :
    supportCount M ∅ = 0 := by
  rw [supportCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ h
  obtain ⟨i, hi⟩ := rowSupport_nonempty hp hq hM c
  rw [h] at hi
  exact Finset.notMem_empty i hi

/-- The sum of `supportCount M S` over all row subsets `S : Finset (Fin p)` equals `a`. -/
theorem sum_supportCount_eq {p q a : ℕ} (M : Fin p → Fin q → Fin a) :
    ∑ S : Finset (Fin p), supportCount M S = a := by
  simp only [supportCount_eq_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin a)))
    (t := (Finset.univ : Finset (Finset (Fin p))))
    (g := rowSupport M)]
  simp

private def rowColorSet {p q a : ℕ} (M : Fin p → Fin q → Fin a) (i : Fin p) : Finset (Fin a) :=
  Finset.univ.image (M i)

private lemma mem_rowColorSet_iff {p q a : ℕ} (M : Fin p → Fin q → Fin a) (i : Fin p)
    (c : Fin a) :
    c ∈ rowColorSet M i ↔ i ∈ rowSupport M c := by
  simp [rowColorSet, mem_rowSupport_iff]

private lemma card_rowColorSet {p q a : ℕ} {M : Fin p → Fin q → Fin a}
    (hM : M ∈ MatClass p q Finset.univ) (i : Fin p) :
    (rowColorSet M i).card = q := by
  have hinj : Function.Injective (M i) := ((mem_matClass_iff).mp hM).2.1.1 i
  rw [rowColorSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For each row `i : Fin p` in `M ∈ MatClass p q Finset.univ`, the sum of `supportCount M S`
over all subsets `S` containing `i` equals `q`. -/
theorem sum_supportCount_mem_eq {p q a : ℕ} {M : Fin p → Fin q → Fin a}
    (hM : M ∈ MatClass p q Finset.univ) (i : Fin p) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ i ∈ S), supportCount M S = q := by
  simp only [supportCount_eq_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin a)))
    (t := Finset.univ.filter fun S : Finset (Fin p) ↦ i ∈ S)
    (g := rowSupport M)]
  have hfilter :
      (Finset.univ.filter fun c : Fin a ↦
          rowSupport M c ∈ Finset.univ.filter fun S : Finset (Fin p) ↦ i ∈ S) =
        rowColorSet M i := by
    ext c
    simp [mem_rowColorSet_iff]
  rw [hfilter, card_rowColorSet hM i]

/-- In `M ∈ MatClass p q Finset.univ`, the weighted sum `∑ S, S.card * supportCount M S` equals
`p * q`. -/
theorem sum_rowSupport_card_eq_mul {p q a : ℕ} {M : Fin p → Fin q → Fin a}
    (hM : M ∈ MatClass p q Finset.univ) :
    ∑ S : Finset (Fin p), S.card * supportCount M S = p * q := by
  have hstep1 :
      ∑ S : Finset (Fin p), S.card * supportCount M S =
        ∑ S : Finset (Fin p), ∑ _i ∈ S, supportCount M S := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hstep2 :
      (∑ S : Finset (Fin p), ∑ _i ∈ S, supportCount M S) =
        ∑ i : Fin p, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ i ∈ S),
          supportCount M S := by
    have hfilter_eq : ∀ S : Finset (Fin p),
        (∑ _i ∈ S, supportCount M S) =
          ∑ i : Fin p, if i ∈ S then supportCount M S else 0 := by
      intro S
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hfilter_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
  rw [hstep1, hstep2]
  have hterm : ∀ i : Fin p,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ i ∈ S), supportCount M S = q :=
    fun i ↦ sum_supportCount_mem_eq hM i
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_fin]

/-! ### 2. Disjoint-Support Upper Bound and Singleton/Pair Elimination -/

/-- Fundamental disjoint-support upper bound: if `Disjoint A B` and `0 < supportCount M A` in
`M ∈ MatClass p q Finset.univ` (`1 ≤ p`, `1 ≤ q`), then the number of colors whose row-support is
a subset of `B` is at most `A.card * B.card`. -/
theorem sum_supportCount_subset_le {p q a : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {M : Fin p → Fin q → Fin a} (hM : M ∈ MatClass p q Finset.univ) {A B : Finset (Fin p)}
    (hAB : Disjoint A B) (hA : 0 < supportCount M A) :
    ∑ S ∈ B.powerset, supportCount M S ≤ A.card * B.card := by
  classical
  rcases (mem_matClass_iff).mp hM with ⟨_, hprop, hcomp⟩
  rw [supportCount_eq_card, Finset.card_pos] at hA
  obtain ⟨c₀, hc₀⟩ := hA
  have hsupp₀ : rowSupport M c₀ = A := (Finset.mem_filter.mp hc₀).2
  have hAne : A.Nonempty := hsupp₀ ▸ rowSupport_nonempty hp hq hM c₀
  let T : Finset (Fin a) := Finset.univ.filter fun c : Fin a ↦ rowSupport M c ⊆ B
  have hsum_T : ∑ S ∈ B.powerset, supportCount M S = T.card := by
    simp only [supportCount_eq_card]
    rw [Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin a)))
      (t := B.powerset)
      (g := rowSupport M)]
    congr 1
    ext c
    simp [T, Finset.mem_powerset]
  rw [hsum_T, ← Finset.card_product]
  have hpair : ∀ c ∈ T, ∃ x : Fin p × Fin p,
      x ∈ A ×ˢ B ∧ ∃ j : Fin q, M x.1 j = c₀ ∧ M x.2 j = c := by
    intro c hc
    have hsubB : rowSupport M c ⊆ B := (Finset.mem_filter.mp hc).2
    have hdisj : Disjoint (rowSupport M c₀) (rowSupport M c) := by
      rw [hsupp₀]
      exact Finset.disjoint_of_subset_right hsubB hAB
    have hne : c₀ ≠ c := by
      rintro rfl
      obtain ⟨i, hiA⟩ := hAne
      have hi₀ : i ∈ rowSupport M c₀ := hsupp₀ ▸ hiA
      exact Finset.disjoint_left.mp hdisj hi₀ hi₀
    rcases hcomp c₀ (Finset.mem_univ _) c (Finset.mem_univ _) hne with
      ⟨i, j₁, j₂, h1, h2⟩ | ⟨j, i₁, i₂, h1, h2⟩
    · have hi₀ : i ∈ rowSupport M c₀ := mem_rowSupport_iff.mpr ⟨j₁, h1⟩
      have hi : i ∈ rowSupport M c := mem_rowSupport_iff.mpr ⟨j₂, h2⟩
      exact False.elim (Finset.disjoint_left.mp hdisj hi₀ hi)
    · have hi₁ : i₁ ∈ A := hsupp₀ ▸ mem_rowSupport_iff.mpr ⟨j, h1⟩
      have hi₂ : i₂ ∈ B := hsubB (mem_rowSupport_iff.mpr ⟨j, h2⟩)
      exact ⟨(i₁, i₂), Finset.mem_product.mpr ⟨hi₁, hi₂⟩, j, h1, h2⟩
  choose f hf_mem hf_col using hpair
  let g : Fin a → Fin p × Fin p := fun c ↦ if hc : c ∈ T then f c hc else (⟨0, hp⟩, ⟨0, hp⟩)
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe] at hc ⊢
    dsimp [g]
    rw [dite_eq_left hc]
    exact hf_mem c hc
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe] at hc₁ hc₂
    dsimp [g] at heq
    rw [dite_eq_left hc₁, dite_eq_left hc₂] at heq
    obtain ⟨j₁, hj₁_c₀, hj₁_c₁⟩ := hf_col c₁ hc₁
    obtain ⟨j₂, hj₂_c₀, hj₂_c₂⟩ := hf_col c₂ hc₂
    have hfst : (f c₁ hc₁).1 = (f c₂ hc₂).1 := congrArg Prod.fst heq
    have hsnd : (f c₁ hc₁).2 = (f c₂ hc₂).2 := congrArg Prod.snd heq
    have hj_eq : j₁ = j₂ := hprop.1 (f c₁ hc₁).1 (hj₁_c₀.trans (hfst ▸ hj₂_c₀.symm))
    exact hj₁_c₁.symm.trans (hj_eq ▸ hsnd ▸ hj₂_c₂)

/-- If a singleton `{i}` has `0 < supportCount M {i}` in `M ∈ MatClass p q Finset.univ`
(`1 ≤ p`, `1 ≤ q`), then `a ≤ p + q - 1`. -/
theorem achrCompleteProd_le_of_supportCount_singleton_pos {p q a : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {M : Fin p → Fin q → Fin a} (hM : M ∈ MatClass p q Finset.univ) (i : Fin p)
    (hi : 0 < supportCount M {i}) :
    a ≤ p + q - 1 := by
  classical
  let B : Finset (Fin p) := Finset.univ.erase i
  have hdisj : Disjoint ({i} : Finset (Fin p)) B := Finset.disjoint_singleton_left.mpr
    (Finset.notMem_erase i Finset.univ)
  have hB_le : ∑ S ∈ B.powerset, supportCount M S ≤ p - 1 := by
    have hle := sum_supportCount_subset_le hp hq hM hdisj hi
    have hcard_i : ({i} : Finset (Fin p)).card = 1 := Finset.card_singleton i
    have hcard_B : B.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard_i, hcard_B, one_mul] at hle
    exact hle
  let F : Finset (Finset (Fin p)) := Finset.univ.filter fun S : Finset (Fin p) ↦ i ∈ S
  have hF_eq : ∑ S ∈ F, supportCount M S = q := sum_supportCount_mem_eq hM i
  have huniv_sub : (Finset.univ : Finset (Finset (Fin p))) ⊆ F ∪ B.powerset := by
    intro S _
    by_cases hiS : i ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩)
    · refine Finset.mem_union_right _ (Finset.mem_powerset.mpr fun x hx ↦ ?_)
      exact Finset.mem_erase.mpr ⟨fun hxi ↦ hiS (hxi ▸ hx), Finset.mem_univ _⟩
  have hunion_le : ∑ S ∈ F ∪ B.powerset, supportCount M S ≤
      ∑ S ∈ F, supportCount M S + ∑ S ∈ B.powerset, supportCount M S := by
    have hui := Finset.sum_union_inter (s₁ := F) (s₂ := B.powerset) (f := supportCount M)
    omega
  have hsum_all :
      a ≤ ∑ S ∈ F, supportCount M S + ∑ S ∈ B.powerset, supportCount M S := by
    calc
      a = ∑ S : Finset (Fin p), supportCount M S := (sum_supportCount_eq M).symm
      _ ≤ ∑ S ∈ F ∪ B.powerset, supportCount M S := Finset.sum_le_sum_of_subset huniv_sub
      _ ≤ ∑ S ∈ F, supportCount M S + ∑ S ∈ B.powerset, supportCount M S := hunion_le
  omega

/-- If `p + q ≤ a`, then no singleton row-support `{i}` appears in `M ∈ MatClass p q Finset.univ`.
-/
theorem supportCount_singleton_eq_zero {p q a : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpa : p + q ≤ a)
    {M : Fin p → Fin q → Fin a} (hM : M ∈ MatClass p q Finset.univ) (i : Fin p) :
    supportCount M {i} = 0 := by
  by_contra hne
  have hpos : 0 < supportCount M {i} := Nat.pos_of_ne_zero hne
  have hle := achrCompleteProd_le_of_supportCount_singleton_pos hp hq hM i hpos
  omega

/-- If every active row-support (`0 < supportCount M S`) in `M ∈ MatClass p q Finset.univ` meets
`U`, then `a ≤ U.card * q`. -/
theorem card_le_card_mul_of_forall_not_disjoint {p q a : ℕ}
    {M : Fin p → Fin q → Fin a} (hM : M ∈ MatClass p q Finset.univ) (U : Finset (Fin p))
    (hcov : ∀ S : Finset (Fin p), 0 < supportCount M S → ¬ Disjoint U S) :
    a ≤ U.card * q := by
  classical
  let act : Finset (Finset (Fin p)) :=
    Finset.univ.filter fun S : Finset (Fin p) ↦ 0 < supportCount M S
  have ha_act : a = ∑ S ∈ act, supportCount M S := by
    have hsub : ∑ S ∈ act, supportCount M S = ∑ S : Finset (Fin p), supportCount M S := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS ↦ ?_
      simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hS
      exact hS
    exact (hsub.trans (sum_supportCount_eq M)).symm
  let fiber : Fin p → Finset (Finset (Fin p)) :=
    fun i ↦ Finset.univ.filter fun S : Finset (Fin p) ↦ i ∈ S
  have hact_sub : act ⊆ U.biUnion fiber := by
    intro S hS
    have hpos : 0 < supportCount M S := (Finset.mem_filter.mp hS).2
    obtain ⟨i, hiU, hiS⟩ := Finset.not_disjoint_iff.mp (hcov S hpos)
    exact Finset.mem_biUnion.mpr ⟨i, hiU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩⟩
  have hbiUnion_le : ∀ V : Finset (Fin p),
      ∑ S ∈ V.biUnion fiber, supportCount M S ≤ ∑ i ∈ V, ∑ S ∈ fiber i, supportCount M S := by
    intro V
    induction V using Finset.induction with
    | empty => simp
    | @insert i V' hiV ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hiV]
      have hui := Finset.sum_union_inter (s₁ := fiber i) (s₂ := V'.biUnion fiber)
        (f := supportCount M)
      omega
  have hsum_le : ∑ S ∈ act, supportCount M S ≤ ∑ i ∈ U, ∑ S ∈ fiber i, supportCount M S :=
    le_trans (Finset.sum_le_sum_of_subset hact_sub) (hbiUnion_le U)
  have hsum_rhs : ∑ i ∈ U, ∑ S ∈ fiber i, supportCount M S = U.card * q := by
    have hterm : ∀ i ∈ U, ∑ S ∈ fiber i, supportCount M S = q :=
      fun i _ ↦ sum_supportCount_mem_eq hM i
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  omega

/-- If `i ≠ j` and no active row-support in `M ∈ MatClass p q Finset.univ` is a subset of
`Finset.univ \ {i, j}`, then `a ≤ 2 * q`. -/
theorem achrCompleteProd_le_two_mul_of_paired_edge {p q a : ℕ}
    {M : Fin p → Fin q → Fin a} (hM : M ∈ MatClass p q Finset.univ) {i j : Fin p} (hij : i ≠ j)
    (hzero : ∑ S ∈ (Finset.univ \ ({i, j} : Finset (Fin p))).powerset, supportCount M S = 0) :
    a ≤ 2 * q := by
  have hcov : ∀ S : Finset (Fin p), 0 < supportCount M S →
      ¬ Disjoint ({i, j} : Finset (Fin p)) S := by
    intro S hpos hdisj
    have hsub : S ∈ (Finset.univ \ ({i, j} : Finset (Fin p))).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxij ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj hxij hx
    have hle : supportCount M S ≤
        ∑ T ∈ (Finset.univ \ ({i, j} : Finset (Fin p))).powerset, supportCount M T :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hsub
    omega
  have hle := card_le_card_mul_of_forall_not_disjoint hM {i, j} hcov
  rwa [Finset.card_pair hij] at hle

/-! ### 3. Block-Matrix Lower-Bound Builders -/

/-- Any complete box matrix `M : Fin p → β → γ` over arbitrary finite types `β` and `γ` yields
the lower bound `Fintype.card γ ≤ achrCompleteProd p (Fintype.card β)`. -/
theorem le_achrCompleteProd_of_isCompleteBoxMatrix {p : ℕ} {β γ : Type*}
    [Fintype β] [Fintype γ] {M : Fin p → β → γ} (hM : SimpleGraph.IsCompleteBoxMatrix M) :
    Fintype.card γ ≤ achrCompleteProd p (Fintype.card β) := by
  let eCol : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  let eVal : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let M' : Fin p → Fin (Fintype.card β) → Fin (Fintype.card γ) :=
    fun i j ↦ eVal (M i (eCol j))
  have hM' : SimpleGraph.IsCompleteBoxMatrix M' := by
    refine ⟨⟨fun i j₁ j₂ h ↦ eCol.injective (hM.1.1 i (eVal.injective h)),
      fun j i₁ i₂ h ↦ hM.1.2 (eCol j) (eVal.injective h)⟩, ?_, fun c₁ c₂ hne ↦ ?_⟩
    · intro c
      obtain ⟨⟨i, j⟩, hij⟩ := hM.2.1 (eVal.symm c)
      change M i j = eVal.symm c at hij
      exact ⟨(i, eCol.symm j), by simp [M', hij]⟩
    · have hne' : eVal.symm c₁ ≠ eVal.symm c₂ := fun h ↦ hne (eVal.symm.injective h)
      rcases hM.2.2 (eVal.symm c₁) (eVal.symm c₂) hne' with
        ⟨i, j₁, j₂, h1, h2⟩ | ⟨j, i₁, i₂, h1, h2⟩
      · exact Or.inl ⟨i, eCol.symm j₁, eCol.symm j₂, by simp [M', h1], by simp [M', h2]⟩
      · exact Or.inr ⟨eCol.symm j, i₁, i₂, by simp [M', h1], by simp [M', h2]⟩
  have hcol : (completeGraphBoxProd p (Fintype.card β)).CompleteColorable (Fintype.card γ) :=
    (SimpleGraph.completeColorable_completeGraph_boxProd_iff
      (Fin p) (Fin (Fintype.card β)) (Fintype.card γ)).mpr ⟨M', hM'⟩
  have hle : ((Fintype.card γ : ℕ) : ℕ∞) ≤
      (achrCompleteProd p (Fintype.card β) : ℕ∞) := by
    rw [natCast_achrCompleteProd]
    exact hcol.le_achromaticNumber
  exact Nat.cast_le.mp hle

/-- Any row-complete box matrix `M : Fin p → β → γ` over arbitrary finite types `β` and `γ`
produces a natural-number color set `C : Finset ℕ` of size `Fintype.card γ` such that
`MatStarClass p (Fintype.card β) C` is nonempty. -/
theorem matStarClass_nonempty_of_isRowCompleteBoxMatrix {p : ℕ} {β γ : Type*}
    [Fintype β] [Fintype γ] {M : Fin p → β → γ} (hM : SimpleGraph.IsRowCompleteBoxMatrix M) :
    ∃ C : Finset ℕ, C.card = Fintype.card γ ∧
      (MatStarClass p (Fintype.card β) C).Nonempty := by
  let eCol : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  let eVal : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let C : Finset ℕ := (Finset.univ : Finset (Fin (Fintype.card γ))).image Fin.val
  let M' : Fin p → Fin (Fintype.card β) → ℕ := fun i j ↦ (eVal (M i (eCol j))).1
  have hC : C.card = Fintype.card γ := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin]
  have hprop : SimpleGraph.IsProperBoxMatrix M' := by
    refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
    · exact eCol.injective (hM.1.1 i (eVal.injective (Fin.ext h)))
    · exact hM.1.2 (eCol j) (eVal.injective (Fin.ext h))
  have hrow : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ i j₁ j₂, M' i j₁ = c₁ ∧ M' i j₂ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    have hx : eVal.symm x₁ ≠ eVal.symm x₂ :=
      fun h ↦ hne (congrArg Fin.val (eVal.symm.injective h))
    obtain ⟨i, j₁, j₂, h1, h2⟩ := hM.2.2 (eVal.symm x₁) (eVal.symm x₂) hx
    exact ⟨i, eCol.symm j₁, eCol.symm j₂, by simp [M', h1], by simp [M', h2]⟩
  refine ⟨C, hC, M', mem_matStarClass_iff.mpr ⟨mem_matClass_iff.mpr
    ⟨fun i j ↦ Finset.mem_image_of_mem Fin.val (Finset.mem_univ (eVal (M i (eCol j)))), hprop,
      fun c₁ hc₁ c₂ hc₂ hne ↦ Or.inl (hrow c₁ hc₁ c₂ hc₂ hne)⟩, hrow⟩⟩

/-- Horizontal concatenation `fun i ↦ Sum.elim (M₁ i) (M₂ i)` of two proper box matrices with
disjoint color ranges is a proper box matrix. -/
theorem isProperBoxMatrix_sumElim {α β₁ β₂ γ : Type*}
    {M₁ : α → β₁ → γ} {M₂ : α → β₂ → γ}
    (h₁ : SimpleGraph.IsProperBoxMatrix M₁) (h₂ : SimpleGraph.IsProperBoxMatrix M₂)
    (hdisj : ∀ i₁ j₁ i₂ j₂, M₁ i₁ j₁ ≠ M₂ i₂ j₂) :
    SimpleGraph.IsProperBoxMatrix (fun i ↦ Sum.elim (M₁ i) (M₂ i)) := by
  refine ⟨fun i x y h ↦ ?_, fun x i₁ i₂ h ↦ ?_⟩
  · rcases x with j₁ | j₂ <;> rcases y with k₁ | k₂
    · exact congrArg Sum.inl (h₁.1 i h)
    · exact False.elim (hdisj i j₁ i k₂ h)
    · exact False.elim (hdisj i k₁ i j₂ h.symm)
    · exact congrArg Sum.inr (h₂.1 i h)
  · rcases x with j₁ | j₂
    · exact h₁.2 j₁ h
    · exact h₂.2 j₂ h

end Papers.arxiv_2207_01023
