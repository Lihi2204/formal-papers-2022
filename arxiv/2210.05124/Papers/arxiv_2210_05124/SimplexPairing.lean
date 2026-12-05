module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_05124.PrefixHomology

/-!
# Edelsbrunner–Harer Birth/Death Simplex Pairing and Fundamental Pairing Theorem

Formalization of Section 2.3 and `\label{lem:only_order}` of Hickok (`arXiv:2210.05124v2`):
`BirthDeathEntry`, `evalBirthDeathEntry`, `birthDeathTemplate`, uniqueness of simplex occurrences
across entries, the Fundamental Pairing Theorem recovering `offDiagPersistenceMultiset` and
`persistenceDiagramSet`, and constancy of the simplex template under equal `simplexOrder`.

## Main declarations
- `Papers.arxiv_2210_05124.BirthDeathEntry`, `Papers.arxiv_2210_05124.birthSimplex`,
  `Papers.arxiv_2210_05124.deathSimplex?`, `Papers.arxiv_2210_05124.AppearsInEntry`,
  `Papers.arxiv_2210_05124.evalBirthDeathEntry`.
- `Papers.arxiv_2210_05124.finiteBirthDeathPairs`,
  `Papers.arxiv_2210_05124.birthDeathTemplate`,
  `Papers.arxiv_2210_05124.idx_lt_and_cards_of_mem_birthDeathTemplate_some`,
  `Papers.arxiv_2210_05124.card_of_mem_birthDeathTemplate_none`,
  `Papers.arxiv_2210_05124.card_birth_of_mem_birthDeathTemplate`,
  `Papers.arxiv_2210_05124.eq_of_mem_birthDeathTemplate_of_appearsInEntry`.
- `Papers.arxiv_2210_05124.strictSublevelFaceCount`,
  `Papers.arxiv_2210_05124.strictWeightSublevel_eq_prefixComplex_of_compatible`,
  `Papers.arxiv_2210_05124.filter_map_evalBirthDeathEntry_eq_offDiagPersistenceMultiset`,
  `Papers.arxiv_2210_05124.persistenceDiagramSet_eq_union_image_birthDeathTemplate`,
  `Papers.arxiv_2210_05124.birthDeathTemplate_induced_eq_of_simplexOrder_eq`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`)
- `\label{sec:ph}`, `\label{def:spx_indexing}`: `BirthDeathEntry`, `evalBirthDeathEntry`,
  `finiteBirthDeathPairs`, `birthDeathTemplate`,
  `filter_map_evalBirthDeathEntry_eq_offDiagPersistenceMultiset`,
  `persistenceDiagramSet_eq_union_image_birthDeathTemplate`.
- `\label{lem:only_order}`: `birthDeathTemplate_congr`,
  `birthDeathTemplate_induced_eq_of_simplexOrder_eq`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124
open Set
universe u

section BirthDeathPairing
variable {V : Type u} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- A birth/death simplex template entry `(σ_b, σ_d?)`, where `σ_d? = some σ_d` is a finite pair
and `σ_d? = none` is an unpaired (essential) birth simplex. -/
abbrev BirthDeathEntry (K : PreAbstractSimplicialComplex V) : Type u :=
  TauCeti.SetLike.Face K × Option (TauCeti.SetLike.Face K)

/-- Birth simplex `σ_b` of a `BirthDeathEntry`. -/
@[expose] def birthSimplex (e : BirthDeathEntry K) : TauCeti.SetLike.Face K := e.1
@[simp] lemma birthSimplex_apply (e : BirthDeathEntry K) : birthSimplex e = e.1 := rfl

/-- Optional death simplex `σ_d?` of a `BirthDeathEntry`. -/
@[expose] def deathSimplex? (e : BirthDeathEntry K) : Option (TauCeti.SetLike.Face K) := e.2
@[simp] lemma deathSimplex?_apply (e : BirthDeathEntry K) : deathSimplex? e = e.2 := rfl

/-- Whether a simplex `σ` appears as the birth or death simplex of `e : BirthDeathEntry K`. -/
@[expose] def AppearsInEntry (σ : TauCeti.SetLike.Face K) (e : BirthDeathEntry K) : Prop :=
  σ = e.1 ∨ e.2 = some σ
@[simp, grind =] lemma appearsInEntry_iff {σ : TauCeti.SetLike.Face K} {e : BirthDeathEntry K} :
    AppearsInEntry σ e ↔ σ = e.1 ∨ e.2 = some σ := Iff.rfl

/-- Evaluation of a `BirthDeathEntry` under `f : Finset V → ℝ` into `EReal × EReal`. -/
@[expose] noncomputable def evalBirthDeathEntry (f : Finset V → ℝ) (e : BirthDeathEntry K) :
    EReal × EReal :=
  match e.2 with
  | some σ_d => ((f e.1.1 : EReal), (f σ_d.1 : EReal))
  | none => ((f e.1.1 : EReal), ⊤)

@[simp] lemma evalBirthDeathEntry_some (f : Finset V → ℝ) (σ_b σ_d : TauCeti.SetLike.Face K) :
    evalBirthDeathEntry f (σ_b, some σ_d) = ((f σ_b.1 : EReal), (f σ_d.1 : EReal)) := rfl
@[simp] lemma evalBirthDeathEntry_none (f : Finset V → ℝ) (σ_b : TauCeti.SetLike.Face K) :
    evalBirthDeathEntry f (σ_b, none) = ((f σ_b.1 : EReal), ⊤) := rfl

/-- Finite `(birth, death)` simplex pairs `(σ_b, σ_d)` induced by `hidx` in degree `q`. -/
noncomputable def finiteBirthDeathPairs {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) :
    Finset (TauCeti.SetLike.Face K × TauCeti.SetLike.Face K) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin N × Fin N ↦
    indexPairMult hidx q ij.1 ij.2 = 1).image fun ij ↦ (idx.symm ij.1, idx.symm ij.2)

/-- Complete Edelsbrunner–Harer birth/death template `S_idx` (finite pairs plus unpaired births). -/
noncomputable def birthDeathTemplate {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) : Finset (BirthDeathEntry K) := by
  classical
  exact (finiteBirthDeathPairs hidx q).image (fun p ↦ (p.1, some p.2)) ∪
    (Finset.univ.filter fun i : Fin N ↦ indexUnpairedMult hidx q i = 1).image
      fun i ↦ (idx.symm i, none)

@[simp] theorem mem_finiteBirthDeathPairs_iff {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {σ_b σ_d : TauCeti.SetLike.Face K} :
    (σ_b, σ_d) ∈ finiteBirthDeathPairs hidx q ↔ indexPairMult hidx q (idx σ_b) (idx σ_d) = 1 := by
  classical
  simp only [finiteBirthDeathPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨i, j, h, hb, hd⟩ ↦ by subst hb hd; simpa using h,
    fun h ↦ ⟨idx σ_b, idx σ_d, h, idx.symm_apply_apply _, idx.symm_apply_apply _⟩⟩

@[simp] theorem mem_birthDeathTemplate_some_iff {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {σ_b σ_d : TauCeti.SetLike.Face K} :
    (σ_b, some σ_d) ∈ birthDeathTemplate hidx q ↔
      indexPairMult hidx q (idx σ_b) (idx σ_d) = 1 := by
  classical
  simp only [birthDeathTemplate, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
    and_false, exists_false, or_false]
  exact ⟨fun ⟨b, d, hbd, hb, hd⟩ ↦ by
      subst hb hd; exact (mem_finiteBirthDeathPairs_iff hidx q).mp hbd,
    fun h ↦ ⟨σ_b, σ_d, (mem_finiteBirthDeathPairs_iff hidx q).mpr h, rfl, rfl⟩⟩

@[simp] theorem mem_birthDeathTemplate_none_iff {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {σ_b : TauCeti.SetLike.Face K} :
    (σ_b, none) ∈ birthDeathTemplate hidx q ↔ indexUnpairedMult hidx q (idx σ_b) = 1 := by
  classical
  simp only [birthDeathTemplate, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, false_or,
    and_true]
  exact ⟨fun ⟨i, hi, hb⟩ ↦ by subst hb; simpa using hi,
    fun h ↦ ⟨idx σ_b, h, idx.symm_apply_apply _⟩⟩

/-- Congruence of `birthDeathTemplate` when two face-compatible indexings are equal. -/
theorem birthDeathTemplate_congr {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (heq : idx₀ = idx₁) (q : ℕ) :
    birthDeathTemplate hidx₀ q = birthDeathTemplate hidx₁ q := by subst heq; rfl

/-- Every finite pair `(σ_b, some σ_d) ∈ birthDeathTemplate hidx q` satisfies `idx σ_b < idx σ_d`,
`σ_b.1.card = q + 1`, and `σ_d.1.card = q + 2`. -/
theorem idx_lt_and_cards_of_mem_birthDeathTemplate_some {idx : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx : IsFaceCompatibleOrder K idx} {q : ℕ} {σ_b σ_d : TauCeti.SetLike.Face K}
    (hmem : (σ_b, some σ_d) ∈ birthDeathTemplate hidx q) :
    idx σ_b < idx σ_d ∧ σ_b.1.card = q + 1 ∧ σ_d.1.card = q + 2 := by
  have hm := (mem_birthDeathTemplate_some_iff hidx q).mp hmem
  have hlt : idx σ_b < idx σ_d := by
    by_contra hnot; rw [indexPairMult_of_not_lt hidx q hnot] at hm; exact zero_ne_one hm
  refine ⟨hlt, ?_, ?_⟩
  · by_contra hcard
    have hcard' : (idx.symm (idx σ_b)).1.card ≠ q + 1 := by simpa using hcard
    rw [indexPairMult_of_lt hidx q hlt,
      prefixBetti_step_left_eq_of_card_ne hidx (idx σ_b) (Nat.succ_le_of_lt hlt) hcard',
      prefixBetti_step_left_eq_of_card_ne hidx (idx σ_b) (by omega) hcard'] at hm
    omega
  · by_contra hcard
    have hcol := sum_indexPairMult_col hidx q (idx σ_d)
    rw [prefixBetti_step_right_eq_of_card_ne hidx (idx σ_d) (by simpa using hcard),
      Nat.sub_self] at hcol
    have hzero := (Finset.sum_eq_zero_iff.mp hcol) (idx σ_b) (Finset.mem_univ _); omega

/-- Every unpaired birth `(σ_b, none) ∈ birthDeathTemplate hidx q` has `σ_b.1.card = q + 1`. -/
theorem card_of_mem_birthDeathTemplate_none {idx : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx : IsFaceCompatibleOrder K idx} {q : ℕ} {σ_b : TauCeti.SetLike.Face K}
    (hmem : (σ_b, none) ∈ birthDeathTemplate hidx q) : σ_b.1.card = q + 1 := by
  have hm := (mem_birthDeathTemplate_none_iff hidx q).mp hmem
  by_contra hcard
  rw [indexUnpairedMult_def, prefixBetti_step_left_eq_of_card_ne hidx (idx σ_b)
    (Nat.succ_le_of_lt (idx σ_b).2) (by simpa using hcard), Nat.sub_self] at hm
  exact zero_ne_one hm

/-- Every entry `e ∈ birthDeathTemplate hidx q` has birth simplex cardinality `q + 1`. -/
theorem card_birth_of_mem_birthDeathTemplate {idx : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx : IsFaceCompatibleOrder K idx} {q : ℕ} {e : BirthDeathEntry K}
    (hmem : e ∈ birthDeathTemplate hidx q) : e.1.1.card = q + 1 := by
  rcases e with ⟨σ_b, _ | σ_d⟩
  exacts [card_of_mem_birthDeathTemplate_none hmem,
    (idx_lt_and_cards_of_mem_birthDeathTemplate_some hmem).2.1]

/-- Disjointness of `birthDeathTemplate`: no simplex `σ` appears in two distinct entries. -/
theorem eq_of_mem_birthDeathTemplate_of_appearsInEntry {idx : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx : IsFaceCompatibleOrder K idx} {q : ℕ} {σ : TauCeti.SetLike.Face K}
    {e₁ e₂ : BirthDeathEntry K} (he₁ : e₁ ∈ birthDeathTemplate hidx q)
    (he₂ : e₂ ∈ birthDeathTemplate hidx q) (hσ₁ : AppearsInEntry σ e₁)
    (hσ₂ : AppearsInEntry σ e₂) : e₁ = e₂ := by
  rcases e₁ with ⟨b₁, o₁⟩; rcases e₂ with ⟨b₂, o₂⟩
  have hcard_b1 : b₁.1.card = q + 1 := card_birth_of_mem_birthDeathTemplate he₁
  have hcard_b2 : b₂.1.card = q + 1 := card_birth_of_mem_birthDeathTemplate he₂
  rcases hσ₁ with hbirth₁ | hdeath₁ <;> rcases hσ₂ with hbirth₂ | hdeath₂
  · dsimp only at hbirth₁ hbirth₂; subst hbirth₁ hbirth₂
    have hrow := sum_indexPairMult_add_unpaired hidx q (idx σ)
    have hbound := prefixBetti_step_left_sub_le_one hidx (idx σ) q le_rfl
    rcases o₁ with _ | d₁ <;> rcases o₂ with _ | d₂
    · rfl
    · have hu := (mem_birthDeathTemplate_none_iff hidx q).mp he₁
      have hp := (mem_birthDeathTemplate_some_iff hidx q).mp he₂
      have := Finset.single_le_sum (f := indexPairMult hidx q (idx σ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (idx d₂)); omega
    · have hp := (mem_birthDeathTemplate_some_iff hidx q).mp he₁
      have hu := (mem_birthDeathTemplate_none_iff hidx q).mp he₂
      have := Finset.single_le_sum (f := indexPairMult hidx q (idx σ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (idx d₁)); omega
    · by_contra hne
      have hd_ne : idx d₁ ≠ idx d₂ := fun h ↦ hne (Prod.ext rfl (congrArg some (idx.injective h)))
      have hsum2 := Finset.sum_le_sum_of_subset (f := indexPairMult hidx q (idx σ))
        (Finset.subset_univ ({idx d₁, idx d₂} : Finset (Fin N)))
      rw [Finset.sum_pair hd_ne, (mem_birthDeathTemplate_some_iff hidx q).mp he₁,
        (mem_birthDeathTemplate_some_iff hidx q).mp he₂] at hsum2; omega
  · dsimp only at hbirth₁ hdeath₂; subst hbirth₁; rcases o₂ with _ | d₂; · cases hdeath₂
    injection hdeath₂ with hd₂; subst hd₂
    have := (idx_lt_and_cards_of_mem_birthDeathTemplate_some he₂).2.2; omega
  · dsimp only at hdeath₁ hbirth₂; subst hbirth₂; rcases o₁ with _ | d₁; · cases hdeath₁
    injection hdeath₁ with hd₁; subst hd₁
    have := (idx_lt_and_cards_of_mem_birthDeathTemplate_some he₁).2.2; omega
  · dsimp only at hdeath₁ hdeath₂
    rcases o₁ with _ | d₁; · cases hdeath₁
    rcases o₂ with _ | d₂; · cases hdeath₂
    injection hdeath₁ with hd₁; injection hdeath₂ with hd₂
    have hd₂_eq : d₁ = d₂ := hd₁.trans hd₂.symm; subst hd₂_eq
    by_contra hne
    have hb_ne : idx b₁ ≠ idx b₂ := fun h ↦ hne (Prod.ext (idx.injective h) rfl)
    have hcol := sum_indexPairMult_col hidx q (idx d₁)
    have hbound := prefixBetti_step_right_sub_le_one hidx (idx d₁) q
    have hsum2 := Finset.sum_le_sum_of_subset (f := fun i ↦ indexPairMult hidx q i (idx d₁))
      (Finset.subset_univ ({idx b₁, idx b₂} : Finset (Fin N)))
    rw [Finset.sum_pair hb_ne, (mem_birthDeathTemplate_some_iff hidx q).mp he₁,
      (mem_birthDeathTemplate_some_iff hidx q).mp he₂] at hsum2; omega

/-- Number of faces of `K` with strict filtration value `< r`. -/
noncomputable def strictSublevelFaceCount (idx : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → ℝ) (r : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin N ↦ f (idx.symm i).1 < r).card

private lemma idx_lt_card_filter_lt_iff {f : Finset V → ℝ} {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hcompat : IsCompatibleSimplexIndexing K f idx) (r : ℝ) (i : Fin N) :
    i.1 < strictSublevelFaceCount idx f r ↔ f (idx.symm i).1 < r := by
  classical
  refine Fin.lt_card_filter_univ_iff_apply_of_imp _ fun a b hba ha ↦ by_contra fun hnot ↦ ?_
  have hord : simplexOrder K f (idx.symm a) (idx.symm b) := lt_of_lt_of_le ha (not_lt.mp hnot)
  exact not_lt_of_ge hba (by simpa using hcompat (idx.symm a) (idx.symm b) (Or.inl hord))

/-- Under a compatible simplex indexing, `strictWeightSublevel K hf r` equals `prefixComplex` at
`strictSublevelFaceCount idx f r`. -/
theorem strictWeightSublevel_eq_prefixComplex_of_compatible {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hcompat : IsCompatibleSimplexIndexing K f idx) (r : ℝ) :
    strictWeightSublevel K hf r =
      prefixComplex hcompat.isFaceCompatibleOrder (strictSublevelFaceCount idx f r) := by
  refine SetLike.ext fun σ ↦ ?_; rw [mem_strictWeightSublevel_iff, mem_prefixComplex_iff]
  exact ⟨fun ⟨hσ, hlt⟩ ↦ ⟨hσ, (idx_lt_card_filter_lt_iff hcompat r (idx ⟨σ, hσ⟩)).mpr
    (by simpa using hlt)⟩, fun ⟨hσ, hlt⟩ ↦ ⟨hσ, by
    simpa using (idx_lt_card_filter_lt_iff hcompat r (idx ⟨σ, hσ⟩)).mp hlt⟩⟩

private lemma mem_levelInterval_iff {f : Finset V → ℝ} {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hcompat : IsCompatibleSimplexIndexing K f idx) (r : ℝ) (i : Fin N) :
    (strictSublevelFaceCount idx f r ≤ i.1 ∧ i.1 < sublevelFaceCount idx f r) ↔
      f (idx.symm i).1 = r := by
  classical
  have himp_le : ∀ a b : Fin N, b ≤ a → f (idx.symm a).1 ≤ r → f (idx.symm b).1 ≤ r :=
    fun a b hba ha ↦ by_contra fun hnot ↦ not_lt_of_ge hba <| by
      simpa using hcompat (idx.symm a) (idx.symm b)
        (Or.inl ((simplexOrder_iff).mpr (lt_of_le_of_lt ha (not_le.mp hnot))))
  have h2 : i.1 < sublevelFaceCount idx f r ↔ f (idx.symm i).1 ≤ r :=
    Fin.lt_card_filter_univ_iff_apply_of_imp _ himp_le
  rw [← not_lt, idx_lt_card_filter_lt_iff hcompat r i, h2]
  exact ⟨fun ⟨hge, hle⟩ ↦ le_antisymm hle (not_lt.mp hge), fun heq ↦ ⟨not_lt.mpr heq.ge, heq.le⟩⟩

private lemma sublevelFaceCount_bounds (idx : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → ℝ) :
    (∀ r : ℝ, strictSublevelFaceCount idx f r ≤ sublevelFaceCount idx f r) ∧
      (∀ r : ℝ, sublevelFaceCount idx f r ≤ N) ∧
      (∀ a b : ℝ, a < b → sublevelFaceCount idx f a ≤ strictSublevelFaceCount idx f b) := by
  classical
  refine ⟨fun r ↦ Finset.card_le_card fun i hi ↦ ?_,
    fun r ↦ (Finset.card_filter_le _ _).trans (by simp),
    fun a b hab ↦ Finset.card_le_card fun i hi ↦ ?_⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exacts [hi.le, hi.trans_lt hab]

private lemma sum_filter_eq_card_of_le_one {α : Type*} (s : Finset α) (g : α → ℕ)
    (hg : ∀ a ∈ s, g a ≤ 1) : (∑ a ∈ s, g a) = (s.filter fun a ↦ g a = 1).card := by
  classical
  calc (∑ a ∈ s, g a) = ∑ a ∈ s with g a ≠ 0, g a := (Finset.sum_filter_ne_zero s).symm
    _ = ∑ _ ∈ s.filter (fun a ↦ g a = 1), 1 := Finset.sum_congr
        (by ext a; simp only [Finset.mem_filter, and_congr_right_iff]; exact
          fun ha ↦ ⟨fun h0 ↦ by have := hg a ha; omega, fun h1 ↦ by omega⟩)
        (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
    _ = _ := (Finset.sum_const_nat fun _ _ ↦ rfl).trans (mul_one _)

/-- Fundamental Pairing Theorem (off-diagonal multiset form): evaluating `birthDeathTemplate`
under `f` and filtering out `diagramDiagonal` recovers `offDiagPersistenceMultiset hK hf q`. -/
theorem filter_map_evalBirthDeathEntry_eq_offDiagPersistenceMultiset (hK : K.faces.Finite)
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hcompat : IsCompatibleSimplexIndexing K f idx) (q : ℕ)
    [DecidablePred (· ∉ diagramDiagonal)] :
    (((birthDeathTemplate hcompat.isFaceCompatibleOrder q).val.map
      (evalBirthDeathEntry f)).filter (· ∉ diagramDiagonal)) =
      offDiagPersistenceMultiset hK hf q := by
  classical
  let hidx := hcompat.isFaceCompatibleOrder
  obtain ⟨h_lt_le, h_le_N, h_step⟩ := sublevelFaceCount_bounds idx f
  refine Multiset.ext.mpr fun z ↦ ?_
  rw [count_offDiagPersistenceMultiset, Multiset.count_filter]
  by_cases hz_diag : z ∈ diagramDiagonal
  · rw [ite_eq_right (not_not.mpr hz_diag)]; symm; by_contra hpos
    exact ne_of_lt (lt_of_homologicalMultiplicity_pos (Nat.pos_of_ne_zero hpos)) hz_diag
  · rw [ite_eq_left hz_diag, Multiset.count_map]
    change ((birthDeathTemplate hidx q).filter fun e ↦ z = evalBirthDeathEntry f e).card = _
    have hzero_of_not_lt : (¬ z.1 < z.2) → (∀ e, z ≠ evalBirthDeathEntry f e) →
        ((birthDeathTemplate hidx q).filter fun e ↦ z = evalBirthDeathEntry f e).card =
          homologicalMultiplicity hK hf q z := fun hnlt hne_ev ↦ by
      have h0 : homologicalMultiplicity hK hf q z = 0 := by
        by_contra hp; exact hnlt (lt_of_homologicalMultiplicity_pos (Nat.pos_of_ne_zero hp))
      rw [h0]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ ↦ hne_ev e)
    rcases z with ⟨x, y⟩
    induction x using EReal.rec with
    | bot =>
      rw [show homologicalMultiplicity hK hf q (⊥, y) = 0 from by
        change (if ((⊥ : EReal) ≠ ⊥ ∧ (⊥ : EReal) ≠ ⊤) then _ else 0) = 0; simp]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ ↦ ?_)
      rcases e with ⟨_, _ | _⟩ <;> simp
    | top =>
      refine hzero_of_not_lt not_top_lt fun e ↦ ?_
      rcases e with ⟨_, _ | _⟩ <;> simp
    | coe b =>
      induction y using EReal.rec with
      | bot =>
        refine hzero_of_not_lt not_lt_bot fun e ↦ ?_
        rcases e with ⟨_, _ | _⟩ <;> simp
      | top =>
        rw [homologicalMultiplicity_coe_top]
        let Ib := Finset.univ.filter fun i : Fin N ↦
          strictSublevelFaceCount idx f b ≤ i.1 ∧ i.1 < sublevelFaceCount idx f b
        have hbij : ((birthDeathTemplate hidx q).filter fun e ↦
            ((b : EReal), ⊤) = evalBirthDeathEntry f e) =
            (Ib.filter fun i ↦ indexUnpairedMult hidx q i = 1).image (idx.symm ·, none) := by
          ext ⟨σ_b, _ | σ_d⟩
          · simp only [Ib, Finset.mem_filter, mem_birthDeathTemplate_none_iff,
              evalBirthDeathEntry_none, Prod.mk.injEq, EReal.coe_eq_coe_iff, and_true,
              Finset.mem_image, Finset.mem_univ, true_and, mem_levelInterval_iff hcompat b]
            exact ⟨fun ⟨hu, hb⟩ ↦ ⟨idx σ_b, ⟨by simpa using hb.symm, hu⟩,
                by simp [idx.symm_apply_apply]⟩,
              fun ⟨i, ⟨hb, hu⟩, heq⟩ ↦ by subst heq; simpa using ⟨hu, hb.symm⟩⟩
          · simp
        rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ idx.symm.injective (Prod.mk.inj h).1,
          ← sum_filter_eq_card_of_le_one Ib _ fun i _ ↦ indexUnpairedMult_le_one hidx q i]
        by_cases hb_crit : b ∈ critVals hK f
        · rw [ite_eq_left hb_crit]
          have hcast : ((∑ i ∈ Ib, indexUnpairedMult hidx q i : ℕ) : ℤ) =
              (prefixBetti hidx q (sublevelFaceCount idx f b) N : ℤ) -
                prefixBetti hidx q (strictSublevelFaceCount idx f b) N := by
            push_cast
            have hcongr : (∑ i ∈ Ib, (indexUnpairedMult hidx q i : ℤ)) =
                ∑ i ∈ Ib, ((prefixBetti hidx q (i.1 + 1) N : ℤ) - prefixBetti hidx q i.1 N) :=
              Finset.sum_congr rfl fun i _ ↦ by
                have :=
                  prefixBetti_mono_left hidx q (Nat.le_add_right i.1 1) (Nat.succ_le_of_lt i.2)
                rw [indexUnpairedMult_def]; omega
            rw [hcongr]
            have hIco : (∑ i ∈ Ib, ((prefixBetti hidx q (i.1 + 1) N : ℤ) -
                prefixBetti hidx q i.1 N)) = ∑ k ∈ Finset.Ico (strictSublevelFaceCount idx f b)
                (sublevelFaceCount idx f b), ((prefixBetti hidx q (k + 1) N : ℤ) -
                  prefixBetti hidx q k N) :=
              Finset.sum_bij (fun i _ ↦ i.1)
                (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2.trans_le (h_le_N b)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
                (fun _ _ ↦ rfl)
            rw [hIco, Finset.sum_sub_distrib,
              Finset.sum_Ico_add' (fun k ↦ (prefixBetti hidx q k N : ℤ)) _ _ 1,
              Finset.sum_Ico_eq_sub _ (h_lt_le b),
              Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right (h_lt_le b) 1),
              Finset.sum_range_succ (fun k ↦ (prefixBetti hidx q k N : ℤ))
                (sublevelFaceCount idx f b),
              Finset.sum_range_succ (fun k ↦ (prefixBetti hidx q k N : ℤ))
                (strictSublevelFaceCount idx f b)]
            linarith
          rw [show inclusionBetti (K.weightSublevel_le_self hf b) q =
              prefixBetti hidx q (sublevelFaceCount idx f b) N from
              (prefixBetti_of_le hidx q (h_le_N b)).symm ▸ inclusionBetti_congr
                (weightSublevel_eq_prefixComplex_of_compatible hf hcompat b)
                (prefixComplex_eq_self hidx le_rfl).symm _ _ q,
            show inclusionBetti (strictWeightSublevel_le_self K hf b) q =
              prefixBetti hidx q (strictSublevelFaceCount idx f b) N from
              (prefixBetti_of_le hidx q ((h_lt_le b).trans (h_le_N b))).symm ▸ inclusionBetti_congr
                (strictWeightSublevel_eq_prefixComplex_of_compatible hf hcompat b)
                (prefixComplex_eq_self hidx le_rfl).symm _ _ q]
          have hm := prefixBetti_mono_left hidx q (h_lt_le b) (h_le_N b); omega
        · rw [ite_eq_right hb_crit]
          exact Finset.sum_eq_zero fun i hi ↦ (hb_crit ((mem_critVals_iff hK f).mpr
            ⟨(idx.symm i).1, (idx.symm i).2,
              (mem_levelInterval_iff hcompat b i).mp (Finset.mem_filter.mp hi).2⟩)).elim
      | coe d =>
        have hne_bd : b ≠ d := fun h ↦ hz_diag (by simp [h])
        rw [homologicalMultiplicity_coe_coe]
        rcases lt_trichotomy b d with hlt_bd | rfl | hgt_bd
        · let Ib := Finset.univ.filter fun i : Fin N ↦
            strictSublevelFaceCount idx f b ≤ i.1 ∧ i.1 < sublevelFaceCount idx f b
          let Id := Finset.univ.filter fun j : Fin N ↦
            strictSublevelFaceCount idx f d ≤ j.1 ∧ j.1 < sublevelFaceCount idx f d
          have hbij : ((birthDeathTemplate hidx q).filter fun e ↦
              ((b : EReal), (d : EReal)) = evalBirthDeathEntry f e) =
              ((Ib ×ˢ Id).filter fun ij ↦ indexPairMult hidx q ij.1 ij.2 = 1).image
                fun ij ↦ (idx.symm ij.1, some (idx.symm ij.2)) := by
            ext ⟨σ_b, _ | σ_d⟩; · simp
            · simp only [Ib, Id, Finset.mem_filter, mem_birthDeathTemplate_some_iff,
                evalBirthDeathEntry_some, Prod.mk.injEq, EReal.coe_eq_coe_iff, Finset.mem_image,
                Finset.mem_product, Finset.mem_univ, true_and, Option.some.injEq, Prod.exists,
                mem_levelInterval_iff hcompat b, mem_levelInterval_iff hcompat d]
              exact ⟨fun ⟨hp, hb, hd⟩ ↦ ⟨idx σ_b, idx σ_d, ⟨⟨by simpa using hb.symm,
                by simpa using hd.symm⟩, hp⟩, idx.symm_apply_apply _, idx.symm_apply_apply _⟩,
                fun ⟨i, j, ⟨⟨hb, hd⟩, hp⟩, hi, hj⟩ ↦ by
                  subst hi hj; simpa using ⟨hp, hb.symm, hd.symm⟩⟩
          rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ Prod.ext
            (idx.symm.injective (Prod.mk.inj h).1)
            (idx.symm.injective (Option.some.inj (Prod.mk.inj h).2)),
            ← sum_filter_eq_card_of_le_one _ _ fun ij _ ↦ indexPairMult_le_one hidx q ij.1 ij.2,
            Finset.sum_product']
          by_cases hbd_crit : b < d ∧ b ∈ critVals hK f ∧ d ∈ critVals hK f
          · rw [dite_eq_left hbd_crit, indexPairMult_rect_sum hidx q (h_lt_le b)
              (h_step b d hlt_bd) (h_lt_le d) (h_le_N d)]
            have ew_b := weightSublevel_eq_prefixComplex_of_compatible hf hcompat b
            have ew_d := weightSublevel_eq_prefixComplex_of_compatible hf hcompat d
            have es_b := strictWeightSublevel_eq_prefixComplex_of_compatible hf hcompat b
            have es_d := strictWeightSublevel_eq_prefixComplex_of_compatible hf hcompat d
            rw [show inclusionBetti (weightSublevel_le_strictWeightSublevel K hf hbd_crit.1) q = _
                from (prefixBetti_of_le hidx q (h_step b d hlt_bd)).symm ▸
                  inclusionBetti_congr ew_b es_d _ _ q,
              show inclusionBetti (strictWeightSublevel_mono K hf hbd_crit.1.le) q = _ from
                (prefixBetti_of_le hidx q ((h_lt_le b).trans (h_step b d hlt_bd))).symm ▸
                  inclusionBetti_congr es_b es_d _ _ q,
              show inclusionBetti (K.weightSublevel_mono hf hbd_crit.1.le) q = _ from
                (prefixBetti_of_le hidx q ((h_step b d hlt_bd).trans (h_lt_le d))).symm ▸
                  inclusionBetti_congr ew_b ew_d _ _ q,
              show inclusionBetti (strictWeightSublevel_le_weightSublevel K hf hbd_crit.1.le) q = _
                from (prefixBetti_of_le hidx q
                  (((h_lt_le b).trans (h_step b d hlt_bd)).trans (h_lt_le d))).symm ▸
                  inclusionBetti_congr es_b ew_d _ _ q]
          · rw [dite_eq_right hbd_crit]
            by_cases hb_c : b ∈ critVals hK f
            · have hd_nc : d ∉ critVals hK f := fun hd_c ↦ hbd_crit ⟨hlt_bd, hb_c, hd_c⟩
              exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j hj ↦
                (hd_nc ((mem_critVals_iff hK f).mpr ⟨(idx.symm j).1, (idx.symm j).2,
                  (mem_levelInterval_iff hcompat d j).mp (Finset.mem_filter.mp hj).2⟩)).elim
            · exact Finset.sum_eq_zero fun i hi ↦
                (hb_c ((mem_critVals_iff hK f).mpr ⟨(idx.symm i).1, (idx.symm i).2,
                  (mem_levelInterval_iff hcompat b i).mp (Finset.mem_filter.mp hi).2⟩)).elim
        · exact (hne_bd rfl).elim
        · rw [dite_eq_right fun h ↦ not_lt_of_gt hgt_bd h.1]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he ↦ ?_)
          rcases e with ⟨σ_b, _ | σ_d⟩; · simp
          · intro heval
            simp only [evalBirthDeathEntry_some, Prod.mk.injEq, EReal.coe_eq_coe_iff] at heval
            exact lt_asymm (idx_lt_and_cards_of_mem_birthDeathTemplate_some he).1 (hcompat σ_d σ_b
              (Or.inl (by rw [simplexOrder_iff, ← heval.1, ← heval.2]; exact hgt_bd)))

/-- Fundamental Pairing Theorem (underlying set form): `persistenceDiagramSet hK hf q` equals
`diagramDiagonal` union the image of `birthDeathTemplate` under `evalBirthDeathEntry f`. -/
theorem persistenceDiagramSet_eq_union_image_birthDeathTemplate (hK : K.faces.Finite)
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hcompat : IsCompatibleSimplexIndexing K f idx) (q : ℕ) :
    persistenceDiagramSet hK hf q =
      diagramDiagonal ∪ evalBirthDeathEntry f ''
        (birthDeathTemplate hcompat.isFaceCompatibleOrder q : Set (BirthDeathEntry K)) := by
  classical
  have hmult := filter_map_evalBirthDeathEntry_eq_offDiagPersistenceMultiset hK hf hcompat q
  ext z; rw [mem_persistenceDiagramSet_iff, Set.mem_union, Set.mem_image]
  by_cases hz : z ∈ diagramDiagonal
  · exact ⟨fun _ ↦ Or.inl hz, fun _ ↦ Or.inl hz⟩
  · simp only [hz, false_or, Finset.mem_coe]
    rw [← count_offDiagPersistenceMultiset hK hf q z, ← hmult, Multiset.count_pos,
      Multiset.mem_filter, Multiset.mem_map]
    exact ⟨fun ⟨⟨e, he, heq⟩, _⟩ ↦ ⟨e, he, heq⟩, fun ⟨e, he, heq⟩ ↦ ⟨⟨e, he, heq⟩, hz⟩⟩

/-- Lemma 2.3: if `simplexOrder K f₀ = simplexOrder K f₁`, then the
induced simplex indexings and their birth/death simplex templates coincide. -/
theorem birthDeathTemplate_induced_eq_of_simplexOrder_eq
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} (hidx₀ : IsFaceCompatibleOrder K idx₀)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    (hord : simplexOrder K f₀ = simplexOrder K f₁) (q : ℕ) :
    inducedSimplexIndexing idx₀ f₀ = inducedSimplexIndexing idx₀ f₁ ∧
      birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ hf₀) q =
        birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ hf₁) q := by
  have hidx_eq := inducedSimplexIndexing_eq_of_simplexOrder_eq idx₀ hord
  exact ⟨hidx_eq, birthDeathTemplate_congr _ _ hidx_eq q⟩

end BirthDeathPairing

end Papers.arxiv_2210_05124

end
