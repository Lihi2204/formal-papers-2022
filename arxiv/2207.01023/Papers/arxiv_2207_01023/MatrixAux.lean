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

public import Papers.arxiv_2207_01023.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Auxiliary Matrix Results for `arXiv:2207.01023`

Matrix characterization of proper complete colorings of $K_p \square K_q$, frequency and color
count bounds for optimal complete matrices, and inductive one-column extension of row-complete
matrices, formalized on canonical `SimpleGraph` and `Finset` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.proposition_mat`: equivalence between proper complete
  `C`-colorings of $K_p \square K_q$ and nonemptiness of $\mathcal{M}(p, q, C)$ for $p, q \ge 1$.
- `Papers.arxiv_2207_01023.card_le_achrCompleteProd_of_matClass_nonempty`: upper bound
  $|C| \le \mathrm{achr}(K_p \square K_q)$ when $\mathcal{M}(p, q, C)$ is nonempty.
- `Papers.arxiv_2207_01023.exists_matClass_of_achrCompleteProd`: existence of a matrix in
  $\mathcal{M}(p, q, \mathrm{Fin}(\mathrm{achr}(K_p \square K_q)))$.
- `Papers.arxiv_2207_01023.lemma_opt`: bounds on minimum color frequency and color count in
  $\mathcal{M}(p, q, C)$ when $|C| = \mathrm{achr}(K_p \square K_q)$.
- `Papers.arxiv_2207_01023.lemma_plus_one`: extending row-complete matrices in
  $\mathcal{M}^*(p, q, C)$ by one column and one new color when $p \ge 3$ and $q \ge 2p - 1$.
- `Papers.arxiv_2207_01023.matStarClass_add_nat`: inductive extension of row-complete matrices
  over `t` additional columns and colors.

## Source correspondence

- Proposition 2 (`\label{mat}`, `main.tex:81-87`): `proposition_mat`.
- Lemma 3 (`\label{opt}`, `main.tex:123-131`): `lemma_opt`, with parts `lemma_opt_part1`,
  `lemma_opt_part2`, and `lemma_opt_part3`.
- Lemma 4 (`\label{+1}`, `main.tex:141-144`): `lemma_plus_one`, with components
  `matStarClass_succ_insert` and `lemma_plus_one_achr`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

private theorem isProperBoxMatrix_subtype {p q : ℕ} {α : Type*} {C : Finset α}
    {M : Fin p → Fin q → α} (hmem : ∀ i j, M i j ∈ C)
    (hprop : SimpleGraph.IsProperBoxMatrix M) :
    SimpleGraph.IsProperBoxMatrix (fun i j ↦ (⟨M i j, hmem i j⟩ : C)) := by
  rw [SimpleGraph.isProperBoxMatrix_iff] at hprop ⊢
  exact ⟨fun i j₁ j₂ h ↦ hprop.1 i (congrArg Subtype.val h),
    fun j i₁ i₂ h ↦ hprop.2 j (congrArg Subtype.val h)⟩

private theorem boxMatrixFreq_subtype_eq {p q : ℕ} {α : Type*} [DecidableEq α]
    {C : Finset α} (M : Fin p → Fin q → α) (hmem : ∀ i j, M i j ∈ C) (x : C) :
    SimpleGraph.boxMatrixFreq (fun i j ↦ (⟨M i j, hmem i j⟩ : C)) x =
      SimpleGraph.boxMatrixFreq M x.1 := by
  simp only [SimpleGraph.boxMatrixFreq_eq_card]
  congr 1
  ext ⟨i, j⟩
  simp [Subtype.ext_iff]

private theorem isCompleteBoxMatrix_subtype_of_mem_matClass {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α : Type*} {C : Finset α} {M : Fin p → Fin q → α} (hM : M ∈ MatClass p q C) :
    SimpleGraph.IsCompleteBoxMatrix
      (fun i j ↦ (⟨M i j, ((mem_matClass_iff).mp hM).1 i j⟩ : C)) := by
  rcases (mem_matClass_iff).mp hM with ⟨hmem, hprop, hcomp⟩
  let M₀ : Fin p → Fin q → C := fun i j ↦ ⟨M i j, hmem i j⟩
  have hprop₀ : SimpleGraph.IsProperBoxMatrix M₀ := isProperBoxMatrix_subtype hmem hprop
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty M₀]
  refine ⟨hprop₀, fun x y hxy ↦ ?_⟩
  have hne : (x : α) ≠ (y : α) := fun h ↦ hxy (Subtype.ext h)
  rcases hcomp x.1 x.2 y.1 y.2 hne with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
  · exact Or.inl ⟨i, j₁, j₂, Subtype.ext h₁, Subtype.ext h₂⟩
  · exact Or.inr ⟨j, i₁, i₂, Subtype.ext h₁, Subtype.ext h₂⟩

/-! ### 1. Matrix Characterization of Complete Colorings -/

/-- For `1 ≤ p`, `1 ≤ q`, and a finite set `C`, there exists a proper complete vertex coloring
of $K_p \square K_q$ with color set `C` if and only if $\mathcal{M}(p, q, C)$ is nonempty. -/
theorem proposition_mat {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {α : Type*} (C : Finset α) :
    (∃ c : (completeGraphBoxProd p q).Coloring C, c.IsComplete) ↔
      (MatClass p q C).Nonempty := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i j ↦ (c (i, j) : α), (mem_matClass_iff).mpr ⟨fun i j ↦ (c (i, j)).2, ?_, ?_⟩⟩
    · have hprop := SimpleGraph.isProperBoxMatrix_curry_iff c
      rw [SimpleGraph.isProperBoxMatrix_iff] at hprop ⊢
      exact ⟨fun i ↦ Subtype.coe_injective.comp (hprop.1 i),
        fun j ↦ Subtype.coe_injective.comp (hprop.2 j)⟩
    · intro c₁ hc₁ c₂ hc₂ hne
      have hcomp := (SimpleGraph.isCompleteBoxMatrix_iff (Function.curry c)).mp
        ((SimpleGraph.isCompleteBoxMatrix_curry_iff c).mp hc)
      have hne' : (⟨c₁, hc₁⟩ : C) ≠ ⟨c₂, hc₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
      rcases hcomp.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hne' with
        ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
      · exact Or.inl ⟨i, j₁, j₂, congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
      · exact Or.inr ⟨j, i₁, i₂, congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  · rintro ⟨M, hM⟩
    rcases (mem_matClass_iff).mp hM with ⟨hmem, hprop, hcomp⟩
    let M₀ : Fin p → Fin q → C := fun i j ↦ ⟨M i j, hmem i j⟩
    have hprop₀ : SimpleGraph.IsProperBoxMatrix M₀ := isProperBoxMatrix_subtype hmem hprop
    refine ⟨SimpleGraph.Coloring.ofBoxMatrix M₀ hprop₀, ?_⟩
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    rw [SimpleGraph.isComplete_ofBoxMatrix_iff hprop₀,
      SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty M₀]
    refine ⟨hprop₀, fun x y hxy ↦ ?_⟩
    have hne : (x : α) ≠ (y : α) := fun h ↦ hxy (Subtype.ext h)
    rcases hcomp x.1 x.2 y.1 y.2 hne with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
    · exact Or.inl ⟨i, j₁, j₂, Subtype.ext h₁, Subtype.ext h₂⟩
    · exact Or.inr ⟨j, i₁, i₂, Subtype.ext h₁, Subtype.ext h₂⟩

/-- If $\mathcal{M}(p, q, C)$ is nonempty for `1 ≤ p` and `1 ≤ q`, then
`C.card ≤ achrCompleteProd p q`. -/
theorem card_le_achrCompleteProd_of_matClass_nonempty {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α : Type*} {C : Finset α} (hM : (MatClass p q C).Nonempty) :
    C.card ≤ achrCompleteProd p q := by
  obtain ⟨c, hc⟩ := (proposition_mat hp hq C).mpr hM
  let e : C ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  have hcol : (completeGraphBoxProd p q).CompleteColorable C.card :=
    (SimpleGraph.completeColorable_iff (completeGraphBoxProd p q) C.card).mpr
      ⟨(completeGraphBoxProd p q).recolorOfEquiv e c, hc.recolorOfEquiv e⟩
  have hle := hcol.le_achromaticNumber
  rw [← natCast_achrCompleteProd p q, Nat.cast_le] at hle
  exact hle

/-- For `1 ≤ p` and `1 ≤ q`, there exists an optimal matrix in
$\mathcal{M}(p, q, \mathrm{Fin}(\mathrm{achr}(K_p \square K_q)))$. -/
theorem exists_matClass_of_achrCompleteProd {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ M : Fin p → Fin q → Fin (achrCompleteProd p q),
      M ∈ MatClass p q (Finset.univ : Finset (Fin (achrCompleteProd p q))) := by
  have hcol : (completeGraphBoxProd p q).CompleteColorable (achrCompleteProd p q) := by
    rw [achrCompleteProd_def]
    exact SimpleGraph.completeColorable_toNat_achromaticNumber (completeGraphBoxProd p q)
  obtain ⟨c, hc⟩ := (SimpleGraph.completeColorable_iff _ _).mp hcol
  let e : Fin (achrCompleteProd p q) ≃
      (Finset.univ : Finset (Fin (achrCompleteProd p q))) :=
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (proposition_mat hp hq _).mp
    ⟨(completeGraphBoxProd p q).recolorOfEquiv e c, hc.recolorOfEquiv e⟩

/-- If `d ∉ C` and $\mathcal{M}^*(p, q, \mathrm{insert}\ d\ C)$ is nonempty (`1 ≤ p`, `1 ≤ q`),
then `C.card + 1 ≤ achrCompleteProd p q`. -/
theorem card_add_one_le_achrCompleteProd_of_matStarClass_succ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α : Type*} [DecidableEq α] {C : Finset α} {d : α} (hd : d ∉ C)
    (hM : (MatStarClass p q (insert d C)).Nonempty) :
    C.card + 1 ≤ achrCompleteProd p q := by
  have hle := card_le_achrCompleteProd_of_matClass_nonempty hp hq
    (hM.mono (matStarClass_subset_matClass p q (insert d C)))
  rwa [Finset.card_insert_of_notMem hd] at hle

/-! ### 2. Frequency and Color Count Bounds in $\mathcal{M}(p, q, C)$ -/

/-- Every minimum color frequency `l` in a matrix `M ∈ MatClass p q C` (`1 ≤ p`, `1 ≤ q`) satisfies
`1 ≤ l`. -/
theorem lemma_opt_one_le_freq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α : Type*} [DecidableEq α] {C : Finset α} {M : Fin p → Fin q → α}
    (hM : M ∈ MatClass p q C) {l : ℕ} (hl : IsMinColorFreq C M l) :
    1 ≤ l := by
  rcases (isMinColorFreq_iff C M l).mp hl with ⟨⟨c₀, hc₀, hfreq₀⟩, _⟩
  have hcomp₀ := isCompleteBoxMatrix_subtype_of_mem_matClass hp hq hM
  have h1 := hcomp₀.one_le_boxMatrixFreq ⟨c₀, hc₀⟩
  rwa [boxMatrixFreq_subtype_eq, hfreq₀] at h1

/-- Any minimum color frequency `l` in `M ∈ MatClass p q C` (`1 ≤ p`, `1 ≤ q`) satisfies
`l ≤ p`. -/
theorem lemma_opt_part1 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α : Type*} [DecidableEq α] {C : Finset α} {M : Fin p → Fin q → α}
    (hM : M ∈ MatClass p q C) {l : ℕ} (hl : IsMinColorFreq C M l) :
    l ≤ p := by
  rcases (isMinColorFreq_iff C M l).mp hl with ⟨⟨c₀, hc₀, hfreq₀⟩, _⟩
  have hcomp₀ := isCompleteBoxMatrix_subtype_of_mem_matClass hp hq hM
  have hle := hcomp₀.isProperBoxMatrix.boxMatrixFreq_le_left ⟨c₀, hc₀⟩
  rw [boxMatrixFreq_subtype_eq, hfreq₀, Fintype.card_fin] at hle
  exact hle

/-- If `C.card = a` and `l` is the minimum color frequency in `M ∈ MatClass p q C`, then
`l * a ≤ p * q`. -/
theorem lemma_opt_part2_mul {p q a : ℕ}
    {α : Type*} [DecidableEq α] {C : Finset α} (hC : C.card = a)
    {M : Fin p → Fin q → α} (hM : M ∈ MatClass p q C) {l : ℕ} (hl : IsMinColorFreq C M l) :
    l * a ≤ p * q := by
  rcases (isMinColorFreq_iff C M l).mp hl with ⟨_, hmin⟩
  have hmem : ∀ i j, M i j ∈ C := ((mem_matClass_iff).mp hM).1
  have hle := SimpleGraph.mul_card_le_of_le_boxMatrixFreq
    (M := fun i j ↦ (⟨M i j, hmem i j⟩ : C)) fun x : C ↦ by
      rw [boxMatrixFreq_subtype_eq]
      exact hmin x.1 x.2
  rwa [Fintype.card_coe, hC, Fintype.card_fin, Fintype.card_fin] at hle

/-- If `C.card = a` and `l` is the minimum color frequency in `M ∈ MatClass p q C`, then
`l ≤ (p * q) / a`. -/
theorem lemma_opt_part2 {p q a : ℕ}
    {α : Type*} [DecidableEq α] {C : Finset α} (hC : C.card = a)
    {M : Fin p → Fin q → α} (hM : M ∈ MatClass p q C) {l : ℕ} (hl : IsMinColorFreq C M l) :
    l ≤ (p * q) / a := by
  rcases (isMinColorFreq_iff C M l).mp hl with ⟨⟨c₀, hc₀, _⟩, _⟩
  have ha_pos : 0 < a := hC ▸ Finset.card_pos.mpr ⟨c₀, hc₀⟩
  exact (Nat.le_div_iff_mul_le ha_pos).mpr (lemma_opt_part2_mul hC hM hl)

/-- If `C.card = a` and `l` is the minimum color frequency in `M ∈ MatClass p q C` (`1 ≤ p`,
`1 ≤ q`), then `a ≤ l * (p + q - l - 1) + 1`. -/
theorem lemma_opt_part3 {p q a : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α : Type*} [DecidableEq α] {C : Finset α} (hC : C.card = a)
    {M : Fin p → Fin q → α} (hM : M ∈ MatClass p q C) {l : ℕ} (hl : IsMinColorFreq C M l) :
    a ≤ l * (p + q - l - 1) + 1 := by
  rcases (isMinColorFreq_iff C M l).mp hl with ⟨⟨c₀, hc₀, hfreq₀⟩, _⟩
  have hcomp₀ := isCompleteBoxMatrix_subtype_of_mem_matClass hp hq hM
  have hle := hcomp₀.card_le_boxMatrixFreq_mul_add_sub ⟨c₀, hc₀⟩
  rw [Fintype.card_coe, hC, boxMatrixFreq_subtype_eq, hfreq₀,
    Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/-- For `1 ≤ p ≤ q`, `a = achrCompleteProd p q`, `C.card = a`, `M ∈ MatClass p q C`, and
minimum color frequency `l`, we have `l ≤ p`, `l ≤ (p * q) / a`, and
`a ≤ l * (p + q - l - 1) + 1`. -/
theorem lemma_opt {p q a : ℕ} (hp : 1 ≤ p) (hq : p ≤ q) (ha : a = achrCompleteProd p q)
    {α : Type*} [DecidableEq α] {C : Finset α} (hC : C.card = a)
    {M : Fin p → Fin q → α} (hM : M ∈ MatClass p q C)
    {l : ℕ} (hl : IsMinColorFreq C M l) :
    l ≤ p ∧ l ≤ (p * q) / a ∧ a ≤ l * (p + q - l - 1) + 1 := by
  subst ha
  have hq1 : 1 ≤ q := le_trans hp hq
  exact ⟨lemma_opt_part1 hp hq1 hM hl,
    lemma_opt_part2 hC hM hl,
    lemma_opt_part3 hp hq1 hC hM hl⟩

/-! ### 3. Extending Row-Complete Matrices -/

/-- Extending a row-complete matrix in $\mathcal{M}^*(p, q, C)$ by one column and one fresh color
`d ∉ C` yields a matrix in $\mathcal{M}^*(p, q + 1, \mathrm{insert}\ d\ C)$ whenever `3 ≤ p` and
`2 * p - 1 ≤ q`. -/
theorem matStarClass_succ_insert {p q : ℕ} (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q)
    {α : Type*} [DecidableEq α] {C : Finset α} (hM : (MatStarClass p q C).Nonempty)
    {d : α} (hd : d ∉ C) :
    (MatStarClass p (q + 1) (insert d C)).Nonempty := by
  rcases hM with ⟨M, hM⟩
  rcases (mem_matStarClass_iff).mp hM with ⟨hM_class, hrowcomp⟩
  rcases (mem_matClass_iff).mp hM_class with ⟨hmem, hprop, _⟩
  let M₀ : Fin p → Fin q → C := fun i j ↦ ⟨M i j, hmem i j⟩
  have hprop₀ : SimpleGraph.IsProperBoxMatrix M₀ := isProperBoxMatrix_subtype hmem hprop
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hM₀ : SimpleGraph.IsRowCompleteBoxMatrix M₀ := by
    rw [SimpleGraph.isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty M₀]
    refine ⟨hprop₀, fun x y hxy ↦ ?_⟩
    have hne : (x : α) ≠ (y : α) := fun h ↦ hxy (Subtype.ext h)
    rcases hrowcomp x.1 x.2 y.1 y.2 hne with ⟨i, j₁, j₂, h₁, h₂⟩
    exact ⟨i, j₁, j₂, Subtype.ext h₁, Subtype.ext h₂⟩
  obtain ⟨M', hM'⟩ := hM₀.exists_succ_option hp hq
  rcases (SimpleGraph.isRowCompleteBoxMatrix_iff M').mp hM' with ⟨hprop', _, hrow'⟩
  let φ : Option C → α := fun o ↦ Option.elim o d Subtype.val
  have hφ_mem : ∀ o : Option C, φ o ∈ insert d C := by
    rintro (_ | x)
    · exact Finset.mem_insert_self d C
    · exact Finset.mem_insert_of_mem x.2
  have hφ_inj : Function.Injective φ := by
    rintro (_ | x) (_ | y) h <;> dsimp [φ] at h
    · rfl
    · exact False.elim (hd (h ▸ y.2))
    · exact False.elim (hd (h ▸ x.2))
    · exact congrArg some (Subtype.ext h)
  have hφ_surj : ∀ c ∈ insert d C, ∃ o : Option C, φ o = c := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcC
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨c, hcC⟩, rfl⟩
  let M'' : Fin p → Fin (q + 1) → α := fun i j ↦ φ (M' i j)
  have hprop'' : SimpleGraph.IsProperBoxMatrix M'' :=
    (SimpleGraph.isProperBoxMatrix_iff M'').mpr
      ⟨fun i ↦ hφ_inj.comp (hprop'.1 i), fun j ↦ hφ_inj.comp (hprop'.2 j)⟩
  have hrowcomp'' : ∀ c₁ ∈ insert d C, ∀ c₂ ∈ insert d C, c₁ ≠ c₂ →
      ∃ i j₁ j₂, M'' i j₁ = c₁ ∧ M'' i j₂ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨o₁, rfl⟩ := hφ_surj c₁ hc₁
    obtain ⟨o₂, rfl⟩ := hφ_surj c₂ hc₂
    have ho : o₁ ≠ o₂ := fun h ↦ hne (congrArg φ h)
    obtain ⟨i, j₁, j₂, h₁, h₂⟩ := hrow' o₁ o₂ ho
    exact ⟨i, j₁, j₂, congrArg φ h₁, congrArg φ h₂⟩
  exact ⟨M'', (mem_matStarClass_iff).mpr
    ⟨(mem_matClass_iff).mpr ⟨fun i j ↦ hφ_mem (M' i j), hprop'',
      fun c₁ hc₁ c₂ hc₂ hne ↦ Or.inl (hrowcomp'' c₁ hc₁ c₂ hc₂ hne)⟩, hrowcomp''⟩⟩

/-- For `3 ≤ p`, `2 * p - 1 ≤ q`, `a = achrCompleteProd p q`, `C.card = a`,
`MatStarClass p q C` nonempty, and `d ∉ C`, we have
`achrCompleteProd p q + 1 ≤ achrCompleteProd p (q + 1)`. -/
theorem lemma_plus_one_achr {p q a : ℕ} (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q)
    (ha : a = achrCompleteProd p q) {α : Type*} {C : Finset α}
    (hC : C.card = a) (hM : (MatStarClass p q C).Nonempty) {d : α} (hd : d ∉ C) :
    achrCompleteProd p q + 1 ≤ achrCompleteProd p (q + 1) := by
  classical
  have hM' := matStarClass_succ_insert hp hq hM hd
  have hle := card_add_one_le_achrCompleteProd_of_matStarClass_succ
    (by omega) (by omega) hd hM'
  rwa [hC, ha] at hle

/-- For `3 ≤ p`, `2 * p - 1 ≤ q`, `a = achrCompleteProd p q`, `C.card = a`,
`MatStarClass p q C` nonempty, and `d ∉ C`, both `MatStarClass p (q + 1) (insert d C)` is
nonempty and `achrCompleteProd p q + 1 ≤ achrCompleteProd p (q + 1)`. -/
theorem lemma_plus_one {p q a : ℕ} (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q)
    (ha : a = achrCompleteProd p q) {α : Type*} [DecidableEq α] {C : Finset α}
    (hC : C.card = a) (hM : (MatStarClass p q C).Nonempty) {d : α} (hd : d ∉ C) :
    (MatStarClass p (q + 1) (insert d C)).Nonempty ∧
      achrCompleteProd p q + 1 ≤ achrCompleteProd p (q + 1) :=
  ⟨matStarClass_succ_insert hp hq hM hd, lemma_plus_one_achr hp hq ha hC hM hd⟩

/-- Inductive extension of a row-complete matrix in $\mathcal{M}^*(p, q, C)$ over `t`
additional columns and `t` fresh natural-number colors. -/
theorem matStarClass_add_nat {p q : ℕ} (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q)
    {C : Finset ℕ} (hM : (MatStarClass p q C).Nonempty) (t : ℕ) :
    ∃ C' : Finset ℕ, C'.card = C.card + t ∧ (MatStarClass p (q + t) C').Nonempty := by
  induction t with
  | zero =>
    exact ⟨C, rfl, hM⟩
  | succ t ih =>
    obtain ⟨C', hcard, hM'⟩ := ih
    obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset C'
    have hM'' : (MatStarClass p (q + t + 1) (insert d C')).Nonempty :=
      matStarClass_succ_insert hp (by omega) hM' hd
    refine ⟨insert d C', ?_, hM''⟩
    rw [Finset.card_insert_of_notMem hd, hcard, Nat.add_assoc]

/-- Lower bound `C.card + t ≤ achrCompleteProd p (q + t)` obtained by inductively extending a
row-complete matrix in $\mathcal{M}^*(p, q, C)$. -/
theorem le_achrCompleteProd_add_of_matStarClass {p q : ℕ} (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q)
    {C : Finset ℕ} (hM : (MatStarClass p q C).Nonempty) (t : ℕ) :
    C.card + t ≤ achrCompleteProd p (q + t) := by
  obtain ⟨C', hcard, hM'⟩ := matStarClass_add_nat hp hq hM t
  have hle := card_le_achrCompleteProd_of_matClass_nonempty (by omega) (by omega)
    (hM'.mono (matStarClass_subset_matClass p (q + t) C'))
  rwa [hcard] at hle

end Papers.arxiv_2207_01023
