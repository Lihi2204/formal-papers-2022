module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2210_08543.PosetIdeals

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Minimal Ideals of `ℕ × ℕ`, Young Diagrams, and One-Dimensional Numberings (`arXiv:2210.08543`)

Formalization of Example (a) and the one-dimensional numbering definitions and examples from
Section 1.2 of A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`):

1. **Minimal ideals of `ℕ × ℕ` (`Min(ℕ × ℕ)`)**: `rectStripIdeal`,
   `isMinimalInfiniteIdeal_rectStripIdeal`, `isMinimalInfiniteIdeal_top_natProd`,
   `exists_rectStripIdeal_of_isMinimalInfiniteIdeal_ne_top`, `minIdealPosetNatProdOrderIso`,
   and `isOneDimIdeal_iff_ne_top_of_mem_minIdealPoset_natProd`.
2. **Young diagrams**: `youngDiagramOrderIsoFinLowerSet`, identifying `YoungDiagram`
   order-isomorphically with `FinLowerSet (ℕ × ℕ)`.
3. **One-dimensional numberings**: `IsOrderedChainFamily`, `IsOneDimNumbering`, and the
   explicit anti-diagonal numbering `diagNatProdNumbering` of `⊤ : LowerSet (ℕ × ℕ)`.

## Source correspondence

`arXiv:2210.08543v1` (`main.tex`, before `\end{document}`):
- Section 1.1 (`main.tex`, line 54): `youngDiagramOrderIsoFinLowerSet`.
- Section 1.2 (`main.tex`, lines 70–75): Example (a), `rectStripIdeal`,
  `minIdealPosetNatProdOrderIso`, `isOneDimIdeal_iff_ne_top_of_mem_minIdealPoset_natProd`.
- Section 1.2 (`main.tex`, lines 91–97): `IsOrderedChainFamily`, `IsOneDimNumbering`,
  `diagNatProdNumbering`, `isOneDimNumbering_diagNatProdNumbering`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_08543

/-! ### 1. Example (a): `Min(ℕ × ℕ)` -/

section NatProd

/-- The strip lower set `{(a, b) ∈ ℕ × ℕ | a < t₁ ∨ b < t₂}` consisting of the first `t₁`
rows and first `t₂` columns. -/
def rectStripIdeal (t₁ t₂ : ℕ) : LowerSet (ℕ × ℕ) where
  carrier := { p : ℕ × ℕ | p.1 < t₁ ∨ p.2 < t₂ }
  lower' _ _ hqp hp :=
    hp.imp (fun h ↦ lt_of_le_of_lt hqp.1 h) (fun h ↦ lt_of_le_of_lt hqp.2 h)

/-- Definitional unfolding of `rectStripIdeal`. -/
lemma rectStripIdeal_def (t₁ t₂ : ℕ) :
    rectStripIdeal t₁ t₂ =
      ⟨{ p : ℕ × ℕ | p.1 < t₁ ∨ p.2 < t₂ },
        fun _ _ hqp hp ↦
          hp.imp (fun h ↦ lt_of_le_of_lt hqp.1 h) (fun h ↦ lt_of_le_of_lt hqp.2 h)⟩ := by rfl

/-- Membership characterization for `rectStripIdeal t₁ t₂`. -/
@[simp, grind =] lemma mem_rectStripIdeal {t₁ t₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ rectStripIdeal t₁ t₂ ↔ p.1 < t₁ ∨ p.2 < t₂ := by rfl

/-- Inclusion order on `rectStripIdeal` matches coordinatewise order on `(t₁, t₂)`. -/
lemma rectStripIdeal_le_iff {t₁ t₂ s₁ s₂ : ℕ} :
    rectStripIdeal t₁ t₂ ≤ rectStripIdeal s₁ s₂ ↔ t₁ ≤ s₁ ∧ t₂ ≤ s₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ _ hp ↦
    hp.imp (fun h ↦ lt_of_lt_of_le h h₁) (fun h ↦ lt_of_lt_of_le h h₂)⟩
  · by_cases ht₁ : t₁ = 0
    · simp [ht₁]
    · rcases h (Or.inl (Nat.sub_lt (Nat.pos_of_ne_zero ht₁) zero_lt_one) :
          (t₁ - 1, s₂) ∈ rectStripIdeal t₁ t₂) with h1 | h2
      · exact Nat.le_of_pred_lt h1
      · exact False.elim (lt_irrefl s₂ h2)
  · by_cases ht₂ : t₂ = 0
    · simp [ht₂]
    · rcases h (Or.inr (Nat.sub_lt (Nat.pos_of_ne_zero ht₂) zero_lt_one) :
          (s₁, t₂ - 1) ∈ rectStripIdeal t₁ t₂) with h1 | h2
      · exact False.elim (lt_irrefl s₁ h1)
      · exact Nat.le_of_pred_lt h2

/-- Equality of strip ideals `rectStripIdeal` holds if and only if their parameters coincide. -/
lemma rectStripIdeal_inj {t₁ t₂ s₁ s₂ : ℕ} :
    rectStripIdeal t₁ t₂ = rectStripIdeal s₁ s₂ ↔ t₁ = s₁ ∧ t₂ = s₂ := by
  rw [le_antisymm_iff, rectStripIdeal_le_iff, rectStripIdeal_le_iff]; omega

/-- Every strip ideal `rectStripIdeal t₁ t₂` is strictly smaller than `⊤`. -/
lemma rectStripIdeal_ne_top (t₁ t₂ : ℕ) : rectStripIdeal t₁ t₂ ≠ (⊤ : LowerSet (ℕ × ℕ)) := by
  intro h
  have hmem : (t₁, t₂) ∈ rectStripIdeal t₁ t₂ := h ▸ trivial
  simp only [mem_rectStripIdeal, lt_self_iff_false, or_self] at hmem

/-- Every strip ideal `rectStripIdeal t₁ t₂` is strictly below `⊤`. -/
lemma rectStripIdeal_lt_top (t₁ t₂ : ℕ) : rectStripIdeal t₁ t₂ < (⊤ : LowerSet (ℕ × ℕ)) :=
  lt_top_iff_ne_top.mpr (rectStripIdeal_ne_top t₁ t₂)

/-- Every strip ideal `rectStripIdeal t₁ t₂` with `(t₁, t₂) ≠ (0, 0)` is a minimal infinite
ideal of `ℕ × ℕ`. -/
theorem isMinimalInfiniteIdeal_rectStripIdeal {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0)) :
    IsMinimalInfiniteIdeal (rectStripIdeal t₁ t₂) := by
  rw [isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt]
  refine ⟨⟨(0, 0), ?_⟩, fun p hp ↦ ?_⟩
  · have hpos : t₁ ≠ 0 ∨ t₂ ≠ 0 := by
      by_contra! hzero; exact ht (Prod.ext hzero.1 hzero.2)
    exact hpos.imp Nat.pos_of_ne_zero Nat.pos_of_ne_zero
  · rcases hp with hp1 | hp2
    · exact ⟨(p.1, p.2 + 1), Or.inl hp1, Prod.mk_lt_mk_iff_right.mpr (Nat.lt_succ_self p.2)⟩
    · exact ⟨(p.1 + 1, p.2), Or.inr hp2, Prod.mk_lt_mk_iff_left.mpr (Nat.lt_succ_self p.1)⟩

/-- The improper ideal `⊤ : LowerSet (ℕ × ℕ)` is a minimal infinite ideal of `ℕ × ℕ`. -/
theorem isMinimalInfiniteIdeal_top_natProd :
    IsMinimalInfiniteIdeal (⊤ : LowerSet (ℕ × ℕ)) := by
  rw [isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt]
  exact ⟨⟨(0, 0), trivial⟩,
    fun p _ ↦ ⟨(p.1 + 1, p.2), trivial, Prod.mk_lt_mk_iff_left.mpr (Nat.lt_succ_self p.1)⟩⟩

private lemma mem_full_row_or_col_of_isMinimalInfiniteIdeal {I : LowerSet (ℕ × ℕ)}
    (hI : IsMinimalInfiniteIdeal I) {i j : ℕ} (hij : (i, j) ∈ I) :
    (∀ b : ℕ, (i, b) ∈ I) ∨ (∀ a : ℕ, (a, j) ∈ I) := by
  by_contra! hnot
  obtain ⟨⟨j₀, hj₀⟩, ⟨i₀, hi₀⟩⟩ := hnot
  let S : Set (ℕ × ℕ) := { p : ℕ × ℕ | p ∈ I ∧ i ≤ p.1 ∧ j ≤ p.2 ∧ p.1 < i₀ ∧ p.2 < j₀ }
  have hS_ne : S.Nonempty := by
    have hii₀ : i < i₀ := by
      by_contra! h; exact hi₀ (I.lower (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩) hij)
    have hjj₀ : j < j₀ := by
      by_contra! h; exact hj₀ (I.lower (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩) hij)
    exact ⟨(i, j), hij, le_rfl, le_rfl, hii₀, hjj₀⟩
  have hS_fin : S.Finite :=
    ((Set.finite_lt_nat i₀).prod (Set.finite_lt_nat j₀)).subset
      fun _ hp ↦ ⟨hp.2.2.2.1, hp.2.2.2.2⟩
  obtain ⟨⟨a, b⟩, hab_max⟩ := hS_fin.exists_maximal hS_ne
  obtain ⟨⟨a', b'⟩, ha'b'_mem, hab_lt⟩ :=
    (isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt.mp hI).2 (a, b) hab_max.prop.1
  have ha'i₀ : a' < i₀ := by
    by_contra! h
    exact hi₀ (I.lower (Prod.mk_le_mk.mpr ⟨h, hab_max.prop.2.2.1.trans
      (Prod.le_def.mp hab_lt.le).2⟩) ha'b'_mem)
  have hb'j₀ : b' < j₀ := by
    by_contra! h
    exact hj₀ (I.lower (Prod.mk_le_mk.mpr ⟨hab_max.prop.2.1.trans
      (Prod.le_def.mp hab_lt.le).1, h⟩) ha'b'_mem)
  exact hab_lt.not_ge (hab_max.le_of_ge ⟨ha'b'_mem,
    hab_max.prop.2.1.trans (Prod.le_def.mp hab_lt.le).1,
    hab_max.prop.2.2.1.trans (Prod.le_def.mp hab_lt.le).2, ha'i₀, hb'j₀⟩ hab_lt.le)

/-- Every proper minimal infinite ideal of `ℕ × ℕ` is a strip ideal `rectStripIdeal t₁ t₂`
for some `(t₁, t₂) ≠ (0, 0)`. -/
theorem exists_rectStripIdeal_of_isMinimalInfiniteIdeal_ne_top {I : LowerSet (ℕ × ℕ)}
    (hI : IsMinimalInfiniteIdeal I) (hne : I ≠ ⊤) :
    ∃ p : { p : ℕ × ℕ // p ≠ (0, 0) }, I = rectStripIdeal p.1.1 p.1.2 := by
  let A₁ : Set ℕ := { i : ℕ | ∀ b : ℕ, (i, b) ∈ I }
  let A₂ : Set ℕ := { j : ℕ | ∀ a : ℕ, (a, j) ∈ I }
  have hA₁ : IsLowerSet A₁ := fun _ _ hxy hx b ↦ I.lower (Prod.mk_le_mk.mpr ⟨hxy, le_rfl⟩) (hx b)
  have hA₂ : IsLowerSet A₂ := fun _ _ hxy hx a ↦ I.lower (Prod.mk_le_mk.mpr ⟨le_rfl, hxy⟩) (hx a)
  obtain ⟨t₁, ht₁⟩ := hA₁.eq_univ_or_Iio.resolve_left fun hu ↦ hne <| by
    ext ⟨i, j⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ (hu ▸ Set.mem_univ i) j⟩
  obtain ⟨t₂, ht₂⟩ := hA₂.eq_univ_or_Iio.resolve_left fun hu ↦ hne <| by
    ext ⟨i, j⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ (hu ▸ Set.mem_univ j) i⟩
  have heq : I = rectStripIdeal t₁ t₂ := by
    ext ⟨i, j⟩
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_rectStripIdeal]
    refine ⟨fun hij ↦ (mem_full_row_or_col_of_isMinimalInfiniteIdeal hI hij).imp
      (fun hrow ↦ (ht₁ ▸ hrow : i ∈ Set.Iio t₁)) (fun hcol ↦ (ht₂ ▸ hcol : j ∈ Set.Iio t₂)),
      fun h ↦ h.elim (fun hi ↦ (ht₁ ▸ hi : i ∈ A₁) j) (fun hj ↦ (ht₂ ▸ hj : j ∈ A₂) i)⟩
  have hne_zero : (t₁, t₂) ≠ (0, 0) := by
    intro hzero; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzero
    obtain ⟨⟨a, b⟩, hab⟩ := hI.nonempty; simp [heq] at hab
  exact ⟨⟨(t₁, t₂), hne_zero⟩, heq⟩

private noncomputable def rectParams {I : LowerSet (ℕ × ℕ)} (hI : IsMinimalInfiniteIdeal I)
    (hne : I ≠ ⊤) : { p : ℕ × ℕ // p ≠ (0, 0) } :=
  Classical.choose (exists_rectStripIdeal_of_isMinimalInfiniteIdeal_ne_top hI hne)

private lemma eq_rectStripIdeal_rectParams {I : LowerSet (ℕ × ℕ)} (hI : IsMinimalInfiniteIdeal I)
    (hne : I ≠ ⊤) :
    I = rectStripIdeal (rectParams hI hne).1.1 (rectParams hI hne).1.2 :=
  Classical.choose_spec (exists_rectStripIdeal_of_isMinimalInfiniteIdeal_ne_top hI hne)

/-- Explicit order isomorphism between `MinIdealPoset (ℕ × ℕ)` and
`WithTop { p : ℕ × ℕ // p ≠ (0, 0) }`. -/
noncomputable def minIdealPosetNatProdOrderIso :
    MinIdealPoset (ℕ × ℕ) ≃o WithTop { p : ℕ × ℕ // p ≠ (0, 0) } where
  toFun I :=
    @dite _ (I.1 = ⊤) (Classical.propDecidable _) (fun _ ↦ ⊤) fun h ↦ (rectParams I.2 h : _)
  invFun :=
    WithTop.recTopCoe ⟨⊤, isMinimalInfiniteIdeal_top_natProd⟩
      fun p ↦ ⟨rectStripIdeal p.1.1 p.1.2, isMinimalInfiniteIdeal_rectStripIdeal p.2⟩
  left_inv I := by
    dsimp; split_ifs with h
    · exact Subtype.ext h.symm
    · exact Subtype.ext (eq_rectStripIdeal_rectParams I.2 h).symm
  right_inv x := by
    cases x with
    | top => dsimp; split_ifs with h <;> first | rfl | exact absurd rfl h
    | coe p =>
      dsimp; split_ifs with h
      · exact absurd h (rectStripIdeal_ne_top p.1.1 p.1.2)
      · obtain ⟨h1, h2⟩ := rectStripIdeal_inj.mp
          (eq_rectStripIdeal_rectParams (isMinimalInfiniteIdeal_rectStripIdeal p.2) h).symm
        exact congrArg WithTop.some (Subtype.ext (Prod.ext h1 h2))
  map_rel_iff' := by
    intro I J; dsimp
    by_cases hI : I.1 = ⊤ <;> by_cases hJ : J.1 = ⊤ <;> split_ifs
    · change _ ↔ I.1 ≤ J.1; simp [hI, hJ]
    · change _ ↔ I.1 ≤ J.1
      simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
      exact fun hle ↦ hJ (top_unique (hI ▸ hle))
    · change _ ↔ I.1 ≤ J.1; simp [hJ]
    · have hcoe : ((rectParams I.2 hI : { p : ℕ × ℕ // p ≠ (0, 0) }) :
            WithTop { p : ℕ × ℕ // p ≠ (0, 0) }) ≤ rectParams J.2 hJ ↔
          rectStripIdeal (rectParams I.2 hI).1.1 (rectParams I.2 hI).1.2 ≤
            rectStripIdeal (rectParams J.2 hJ).1.1 (rectParams J.2 hJ).1.2 := by
        rw [WithTop.coe_le_coe, ← Subtype.coe_le_coe, Prod.le_def, rectStripIdeal_le_iff]
      rw [hcoe]; change _ ↔ I.1 ≤ J.1
      exact Eq.to_iff (congrArg₂ (· ≤ ·)
        (eq_rectStripIdeal_rectParams I.2 hI).symm (eq_rectStripIdeal_rectParams J.2 hJ).symm)

/-- Inverse of `minIdealPosetNatProdOrderIso` sends `⊤` to the improper minimal ideal. -/
@[simp] lemma minIdealPosetNatProdOrderIso_symm_top :
    minIdealPosetNatProdOrderIso.symm ⊤ = ⟨⊤, isMinimalInfiniteIdeal_top_natProd⟩ := by rfl

/-- Inverse of `minIdealPosetNatProdOrderIso` sends `(p : WithTop _)` to `rectStripIdeal`. -/
@[simp] lemma minIdealPosetNatProdOrderIso_symm_coe (p : { p : ℕ × ℕ // p ≠ (0, 0) }) :
    minIdealPosetNatProdOrderIso.symm p =
      ⟨rectStripIdeal p.1.1 p.1.2, isMinimalInfiniteIdeal_rectStripIdeal p.2⟩ := by rfl

/-- Characterization of when `minIdealPosetNatProdOrderIso I = ⊤`. -/
@[simp] lemma minIdealPosetNatProdOrderIso_eq_top_iff (I : MinIdealPoset (ℕ × ℕ)) :
    minIdealPosetNatProdOrderIso I = ⊤ ↔ I.1 = ⊤ := by
  rw [← OrderIso.eq_symm_apply, minIdealPosetNatProdOrderIso_symm_top, Subtype.ext_iff, eq_comm]

/-- Characterization of when `minIdealPosetNatProdOrderIso I = (p : WithTop _)`. -/
@[simp] lemma minIdealPosetNatProdOrderIso_eq_coe_iff (I : MinIdealPoset (ℕ × ℕ))
    (p : { p : ℕ × ℕ // p ≠ (0, 0) }) :
    minIdealPosetNatProdOrderIso I = p ↔ I.1 = rectStripIdeal p.1.1 p.1.2 := by
  rw [← OrderIso.eq_symm_apply, minIdealPosetNatProdOrderIso_symm_coe, Subtype.ext_iff, eq_comm]

/-- Every proper strip ideal `rectStripIdeal t₁ t₂` with `(t₁, t₂) ≠ (0, 0)` is a one-dimensional
minimal ideal of `ℕ × ℕ`. -/
theorem isOneDimIdeal_rectStripIdeal {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0)) :
    IsOneDimIdeal (rectStripIdeal t₁ t₂) := by
  refine (isOneDimIdeal_def _).mpr ⟨isMinimalInfiniteIdeal_rectStripIdeal ht, t₁ + t₂,
    fun k ↦ if (k : ℕ) < t₁ then { p : ℕ × ℕ | p.1 = (k : ℕ) }
      else { p : ℕ × ℕ | p.2 = (k : ℕ) - t₁ }, fun k ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ _ ↦ ?_, ?_⟩
  · by_cases hk : (k : ℕ) < t₁ <;> simp only [hk, ↓reduceIte, Set.mem_ofPred_eq] at h₁ h₂
    · exact (le_total b₁ b₂).imp (fun hb ↦ Prod.mk_le_mk.mpr ⟨by omega, hb⟩)
        (fun hb ↦ Prod.mk_le_mk.mpr ⟨by omega, hb⟩)
    · exact (le_total a₁ a₂).imp (fun ha ↦ Prod.mk_le_mk.mpr ⟨ha, by omega⟩)
        (fun ha ↦ Prod.mk_le_mk.mpr ⟨ha, by omega⟩)
  · ext ⟨a, b⟩
    simp only [SetLike.mem_coe, mem_rectStripIdeal, Set.mem_iUnion]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rintro (ha | hb)
      · exact ⟨⟨a, Nat.lt_add_right t₂ ha⟩, by simp [ha]⟩
      · exact ⟨⟨t₁ + b, Nat.add_lt_add_left hb t₁⟩, by simp⟩
    · by_cases hlt : (k : ℕ) < t₁ <;> simp only [hlt, ↓reduceIte, Set.mem_ofPred_eq] at hk
      · exact Or.inl (hk ▸ hlt)
      · exact Or.inr (by omega)

/-- The improper lower set `⊤ : LowerSet (ℕ × ℕ)` is not a one-dimensional minimal ideal. -/
theorem not_isOneDimIdeal_top_natProd : ¬ IsOneDimIdeal (⊤ : LowerSet (ℕ × ℕ)) := by
  intro htop
  obtain ⟨_, n, C, hC, huniv⟩ := (isOneDimIdeal_def _).mp htop
  let f : Fin (n + 1) → ℕ × ℕ := fun k ↦ (k.1, n - k.1)
  have hf_mem : ∀ k : Fin (n + 1), ∃ i : Fin n, f k ∈ C i := fun k ↦ by
    have hk : f k ∈ ((⊤ : LowerSet (ℕ × ℕ)) : Set (ℕ × ℕ)) := trivial
    exact Set.mem_iUnion.mp (huniv ▸ hk)
  choose g hg using hf_mem
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  rcases (hC (g k₁)).total (hg k₁) (heq ▸ hg k₂) with hle | hle
  · dsimp only [f] at hle
    have h1 := hle.1; have h2 := hle.2; have hne' := Fin.val_ne_of_ne hne
    have hk₂ := Nat.le_of_lt_succ k₂.isLt; omega
  · dsimp only [f] at hle
    have h1 := hle.1; have h2 := hle.2; have hne' := Fin.val_ne_of_ne hne
    have hk₁ := Nat.le_of_lt_succ k₁.isLt; omega

/-- In `ℕ × ℕ`, a minimal infinite ideal is one-dimensional if and only if it is proper
(`I ≠ ⊤`). -/
theorem isOneDimIdeal_iff_ne_top_of_mem_minIdealPoset_natProd {I : LowerSet (ℕ × ℕ)}
    (hI : IsMinimalInfiniteIdeal I) :
    IsOneDimIdeal I ↔ I ≠ ⊤ := by
  refine ⟨fun h1 htop ↦ not_isOneDimIdeal_top_natProd (htop ▸ h1), fun hne ↦ ?_⟩
  obtain ⟨p, rfl⟩ := exists_rectStripIdeal_of_isMinimalInfiniteIdeal_ne_top hI hne
  exact isOneDimIdeal_rectStripIdeal p.2

end NatProd

/-! ### 2. Young Diagrams as Finite Ideals of `ℕ × ℕ` -/

section YoungDiagrams

/-- Order isomorphism between Mathlib's `YoungDiagram` and `FinLowerSet (ℕ × ℕ)`. -/
noncomputable def youngDiagramOrderIsoFinLowerSet : YoungDiagram ≃o FinLowerSet (ℕ × ℕ) where
  toFun μ := ⟨⟨(μ.cells : Set (ℕ × ℕ)), μ.isLowerSet⟩, μ.cells.finite_toSet⟩
  invFun I := ⟨I.toFinset, by rw [FinLowerSet.coe_toFinset]; exact I.isLowerSet⟩
  left_inv μ := by ext x; simp
  right_inv I := by ext x; simp
  map_rel_iff' := by intro _ _; rfl

/-- Membership in `youngDiagramOrderIsoFinLowerSet μ` coincides with membership in `μ`. -/
@[simp] lemma mem_youngDiagramOrderIsoFinLowerSet {μ : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ youngDiagramOrderIsoFinLowerSet μ ↔ p ∈ μ := by rfl

/-- Membership in `youngDiagramOrderIsoFinLowerSet.symm I` coincides with membership in `I`. -/
@[simp] lemma mem_youngDiagramOrderIsoFinLowerSet_symm {I : FinLowerSet (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ youngDiagramOrderIsoFinLowerSet.symm I ↔ p ∈ I := FinLowerSet.mem_toFinset

/-- `youngDiagramOrderIsoFinLowerSet` preserves cardinality. -/
@[simp] lemma card_youngDiagramOrderIsoFinLowerSet (μ : YoungDiagram) :
    (youngDiagramOrderIsoFinLowerSet μ).card = μ.card := by
  rw [FinLowerSet.card_def]; congr 1; ext x; simp

end YoungDiagrams

/-! ### 3. One-Dimensional Numberings and Diagonal Example on `ℕ × ℕ` -/

section OneDimNumberings

/-- A family of chains `C : ι → Set P` indexed by a linear order `ι` covers `I` consistently
with a numbering `ψ : IdealNumbering I` if every `C i` is a chain, `I` is their union, and
earlier chains dominate later chains in every finite prefix of `ψ`. -/
def IsOrderedChainFamily {P ι : Type*} [PartialOrder P] [LinearOrder ι]
    (I : LowerSet P) (C : ι → Set P) (ψ : IdealNumbering I) : Prop :=
  (∀ i, IsChain (· ≤ ·) (C i)) ∧ (I : Set P) = ⋃ i, C i ∧
    ∀ ⦃i j : ι⦄, i < j → ∀ n : ℕ,
      (let _ := Classical.decPred (· ∈ C i)
       let _ := Classical.decPred (· ∈ C j)
       ((Finset.range n).filter fun k ↦ ψ.val k ∈ C j).card ≤
         ((Finset.range n).filter fun k ↦ ψ.val k ∈ C i).card)

/-- Definitional unfolding of `IsOrderedChainFamily`. -/
lemma isOrderedChainFamily_def {P ι : Type*} [PartialOrder P] [LinearOrder ι]
    (I : LowerSet P) (C : ι → Set P) (ψ : IdealNumbering I) :
    IsOrderedChainFamily I C ψ ↔
      (∀ i, IsChain (· ≤ ·) (C i)) ∧ (I : Set P) = ⋃ i, C i ∧
        ∀ ⦃i j : ι⦄, i < j → ∀ n : ℕ,
          (let _ := Classical.decPred (· ∈ C i)
           let _ := Classical.decPred (· ∈ C j)
           ((Finset.range n).filter fun k ↦ ψ.val k ∈ C j).card ≤
             ((Finset.range n).filter fun k ↦ ψ.val k ∈ C i).card) := by rfl

/-- Every component `C i` of an ordered chain family is a chain. -/
lemma IsOrderedChainFamily.isChain {P ι : Type*} [PartialOrder P] [LinearOrder ι]
    {I : LowerSet P} {C : ι → Set P} {ψ : IdealNumbering I}
    (h : IsOrderedChainFamily I C ψ) (i : ι) : IsChain (· ≤ ·) (C i) :=
  ((isOrderedChainFamily_def I C ψ).mp h).1 i

/-- An ordered chain family covers `I`. -/
lemma IsOrderedChainFamily.iUnion_eq {P ι : Type*} [PartialOrder P] [LinearOrder ι]
    {I : LowerSet P} {C : ι → Set P} {ψ : IdealNumbering I}
    (h : IsOrderedChainFamily I C ψ) : (I : Set P) = ⋃ i, C i :=
  ((isOrderedChainFamily_def I C ψ).mp h).2.1

/-- Prefix dominance along an ordered chain family for arbitrary decidable membership
predicates. -/
lemma IsOrderedChainFamily.card_filter_le {P ι : Type*} [PartialOrder P] [LinearOrder ι]
    {I : LowerSet P} {C : ι → Set P} {ψ : IdealNumbering I}
    (h : IsOrderedChainFamily I C ψ) {i j : ι} (hij : i < j) (n : ℕ)
    [DecidablePred (· ∈ C i)] [DecidablePred (· ∈ C j)] :
    ((Finset.range n).filter fun k ↦ ψ.val k ∈ C j).card ≤
      ((Finset.range n).filter fun k ↦ ψ.val k ∈ C i).card := by
  convert ((isOrderedChainFamily_def I C ψ).mp h).2.2 hij n

/-- A numbering `ψ : IdealNumbering I` is *one-dimensional* if either `I` itself is a
one-dimensional minimal ideal or `I` decomposes as a countable linearly ordered family of chains
whose ordering agrees with `ψ` by prefix dominance. -/
def IsOneDimNumbering.{u, v} {P : Type u} [PartialOrder P] {I : LowerSet P}
    (ψ : IdealNumbering I) : Prop :=
  IsOneDimIdeal I ∨
    ∃ (ι : Type v) (_ : LinearOrder ι) (_ : Countable ι) (C : ι → Set P),
      IsOrderedChainFamily I C ψ

/-- Definitional characterization of `IsOneDimNumbering`. -/
theorem isOneDimNumbering_iff.{u, v} {P : Type u} [PartialOrder P] {I : LowerSet P}
    (ψ : IdealNumbering I) :
    IsOneDimNumbering.{u, v} ψ ↔
      IsOneDimIdeal I ∨
        ∃ (ι : Type v) (_ : LinearOrder ι) (_ : Countable ι) (C : ι → Set P),
          IsOrderedChainFamily I C ψ := by rfl

/-- Any numbering of a one-dimensional minimal ideal is a one-dimensional numbering. -/
theorem IsOneDimIdeal.isOneDimNumbering {P : Type*} [PartialOrder P] {I : LowerSet P}
    (hI : IsOneDimIdeal I) (ψ : IdealNumbering I) : IsOneDimNumbering ψ :=
  Or.inl hI

/-- An ordered chain family indexed by any countable linear order witnesses `IsOneDimNumbering`
at any target universe level. -/
theorem isOneDimNumbering_of_isOrderedChainFamily.{u, w, v} {P : Type u} [PartialOrder P]
    {I : LowerSet P} {ψ : IdealNumbering I} {ι : Type w} [LinearOrder ι] [Countable ι]
    {C : ι → Set P} (hC : IsOrderedChainFamily I C ψ) : IsOneDimNumbering.{u, v} ψ := by
  classical
  right
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let e := Equiv.ofInjective f hf
  let _ : LinearOrder (ULift.{v} (Set.range f)) :=
    LinearOrder.lift' (fun x ↦ e.symm x.down) fun _ _ h ↦ congrArg ULift.up (e.symm.injective h)
  refine ⟨ULift.{v} (Set.range f), inferInstance, inferInstance, fun x ↦ C (e.symm x.down),
    fun x ↦ hC.isChain _, ?_, fun x y hxy n ↦ ?_⟩
  · rw [hC.iUnion_eq]
    ext p
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨e i⟩, by simpa using hi⟩, fun ⟨x, hx⟩ ↦ ⟨e.symm x.down, hx⟩⟩
  · exact ((isOrderedChainFamily_def I C ψ).mp hC).2.2 hxy n

private def tri (s : ℕ) : ℕ := s * (s + 1) / 2

private lemma tri_succ (s : ℕ) : tri (s + 1) = tri s + (s + 1) := by
  have hmul : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
    rw [show s + 1 + 1 = s + 2 by omega, Nat.mul_add, Nat.mul_comm (s + 1) s,
      Nat.mul_comm (s + 1) 2]
  simp only [tri, hmul, Nat.add_mul_div_left _ _ zero_lt_two]

private lemma tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun s ↦ by rw [tri_succ]; omega

/-- Anti-diagonal Cantor index of `(a, b) ∈ ℕ × ℕ`: `(a + b)(a + b + 1) / 2 + a`. -/
def diagNatProdIndex (p : ℕ × ℕ) : ℕ := (p.1 + p.2) * (p.1 + p.2 + 1) / 2 + p.1

/-- Definitional unfolding of `diagNatProdIndex`. -/
lemma diagNatProdIndex_def (p : ℕ × ℕ) :
    diagNatProdIndex p = (p.1 + p.2) * (p.1 + p.2 + 1) / 2 + p.1 := by rfl

private lemma diagNatProdIndex_eq_tri (p : ℕ × ℕ) :
    diagNatProdIndex p = tri (p.1 + p.2) + p.1 := by rfl

private lemma diagNatProdIndex_lt_of_sum_lt {p q : ℕ × ℕ} (h : p.1 + p.2 < q.1 + q.2) :
    diagNatProdIndex p < diagNatProdIndex q :=
  calc diagNatProdIndex p = tri (p.1 + p.2) + p.1 := diagNatProdIndex_eq_tri p
    _ < tri (p.1 + p.2 + 1) := by rw [tri_succ]; omega
    _ ≤ tri (q.1 + q.2) := tri_mono h
    _ ≤ diagNatProdIndex q := Nat.le_add_right _ _

private lemma diagNatProdIndex_injective : Function.Injective diagNatProdIndex := by
  intro p q heq
  rcases lt_trichotomy (p.1 + p.2) (q.1 + q.2) with hlt | hsum | hgt
  · exact False.elim ((diagNatProdIndex_lt_of_sum_lt hlt).ne heq)
  · have h1 : p.1 = q.1 := by
      have htri : tri (p.1 + p.2) + p.1 = tri (q.1 + q.2) + q.1 := heq
      rw [hsum] at htri; omega
    exact Prod.ext h1 (by omega)
  · exact False.elim ((diagNatProdIndex_lt_of_sum_lt hgt).ne heq.symm)

private lemma diagNatProdIndex_surjective : Function.Surjective diagNatProdIndex := by
  intro n
  induction n with
  | zero => exact ⟨(0, 0), rfl⟩
  | succ n ih =>
    obtain ⟨⟨a, b⟩, hab⟩ := ih
    by_cases hb : 0 < b
    · refine ⟨(a + 1, b - 1), ?_⟩
      rw [diagNatProdIndex_eq_tri]; dsimp only
      rw [show a + 1 + (b - 1) = a + b by omega, ← hab, diagNatProdIndex_eq_tri]
      dsimp only; omega
    · obtain rfl : b = 0 := Nat.eq_zero_of_not_pos hb
      refine ⟨(0, a + 1), ?_⟩
      rw [diagNatProdIndex_eq_tri]; dsimp only
      rw [zero_add, tri_succ, ← hab, diagNatProdIndex_eq_tri]
      dsimp only; simp only [Nat.add_zero]; omega

private noncomputable def diagNatProdEquiv : ℕ × ℕ ≃ ℕ :=
  Equiv.ofBijective diagNatProdIndex ⟨diagNatProdIndex_injective, diagNatProdIndex_surjective⟩

/-- Standard anti-diagonal enumeration `(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0), ...`
as an `IdealNumbering` of the improper lower set `⊤ : LowerSet (ℕ × ℕ)`. -/
noncomputable def diagNatProdNumbering : IdealNumbering (⊤ : LowerSet (ℕ × ℕ)) where
  toEquiv :=
    { toFun := fun n ↦ ⟨diagNatProdEquiv.symm n, trivial⟩
      invFun := fun p ↦ diagNatProdIndex p.1
      left_inv := fun n ↦ diagNatProdEquiv.apply_symm_apply n
      right_inv := fun p ↦ Subtype.ext (diagNatProdEquiv.symm_apply_apply p.1) }
  strictMono_symm := by
    rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ hlt
    change diagNatProdIndex (a₁, b₁) < diagNatProdIndex (a₂, b₂)
    refine diagNatProdIndex_lt_of_sum_lt ?_
    rcases lt_iff_le_and_ne.mp hlt with ⟨hle, hne⟩
    have ha : a₁ ≤ a₂ := hle.1
    have hb : b₁ ≤ b₂ := hle.2
    have hne' : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra! heq; exact hne (Subtype.ext (Prod.ext heq.1 heq.2))
    omega

/-- The inverse of `diagNatProdNumbering` computes `diagNatProdIndex`. -/
@[simp] lemma diagNatProdNumbering_symm_apply (p : (⊤ : LowerSet (ℕ × ℕ))) :
    diagNatProdNumbering.toEquiv.symm p = diagNatProdIndex p.1 := by rfl

/-- Applying `diagNatProdIndex` to `diagNatProdNumbering.val k` recovers `k`. -/
@[simp] lemma diagNatProdIndex_val (k : ℕ) :
    diagNatProdIndex (diagNatProdNumbering.val k) = k := by
  rw [IdealNumbering.val_def]; exact diagNatProdNumbering.symm_apply k

/-- `diagNatProdNumbering.val` at index `diagNatProdIndex p` equals `p`. -/
@[simp] lemma diagNatProdNumbering_val_index (p : ℕ × ℕ) :
    diagNatProdNumbering.val (diagNatProdIndex p) = p := by
  rw [IdealNumbering.val_def]
  exact congrArg Subtype.val (diagNatProdNumbering.apply_symm ⟨p, trivial⟩)

/-- The anti-diagonal numbering `diagNatProdNumbering` of the non-one-dimensional improper ideal
`⊤ : LowerSet (ℕ × ℕ)` is a one-dimensional numbering with respect to horizontal rows. -/
theorem isOneDimNumbering_diagNatProdNumbering : IsOneDimNumbering diagNatProdNumbering := by
  classical
  refine isOneDimNumbering_of_isOrderedChainFamily
    (C := fun i : ℕ ↦ { p : ℕ × ℕ | p.1 = i }) ⟨fun i ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ _ ↦ ?_, ?_, ?_⟩
  · change a₁ = i at h₁; change a₂ = i at h₂
    exact (le_total b₁ b₂).imp (fun hb ↦ Prod.mk_le_mk.mpr ⟨(h₁.trans h₂.symm).le, hb⟩)
      (fun hb ↦ Prod.mk_le_mk.mpr ⟨(h₂.trans h₁.symm).le, hb⟩)
  · ext ⟨a, b⟩
    simp only [LowerSet.coe_top, Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨a, rfl⟩
  · intro i j hij n
    let φ : ℕ → ℕ := fun k ↦ diagNatProdIndex (i, (diagNatProdNumbering.val k).2 + (j - i))
    let s := (Finset.range n).filter fun k ↦ diagNatProdNumbering.val k ∈ { p : ℕ × ℕ | p.1 = j }
    let t := (Finset.range n).filter fun k ↦ diagNatProdNumbering.val k ∈ { p : ℕ × ℕ | p.1 = i }
    convert Finset.card_le_card_of_injOn (s := s) (t := t) φ (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    · simp only [s, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
      have hrow : (diagNatProdNumbering.val k).1 = j := hk.2
      have hlt : φ k < k := by
        calc φ k
            = tri (i + ((diagNatProdNumbering.val k).2 + (j - i))) + i := diagNatProdIndex_eq_tri _
          _ = tri ((diagNatProdNumbering.val k).1 + (diagNatProdNumbering.val k).2) + i := by
              rw [hrow, show i + ((diagNatProdNumbering.val k).2 + (j - i)) =
                j + (diagNatProdNumbering.val k).2 by omega]
          _ < tri ((diagNatProdNumbering.val k).1 + (diagNatProdNumbering.val k).2) +
                (diagNatProdNumbering.val k).1 := by rw [hrow]; omega
          _ = diagNatProdIndex (diagNatProdNumbering.val k) := (diagNatProdIndex_eq_tri _).symm
          _ = k := diagNatProdIndex_val k
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans hk.1), ?_⟩)
      change (diagNatProdNumbering.val (φ k)).1 = i
      dsimp only [φ]
      rw [diagNatProdNumbering_val_index]
    · simp only [s, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk₁ hk₂
      have h2 := congrArg Prod.snd (diagNatProdIndex_injective heq)
      exact diagNatProdNumbering.val_injective (Prod.ext (hk₁.2.trans hk₂.2.symm) (by omega))

end OneDimNumberings

end Papers.arxiv_2210_08543
