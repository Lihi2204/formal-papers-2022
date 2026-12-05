module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14032.Defs
import Mathlib.Data.Fintype.Card

/-!
# Set-Colouring Ramsey Numbers for Dubroff–Girão–Hurley–Yap (`arXiv:2202.14032v2`)

Formalizes the set-colouring Ramsey number $R_k(t; q, s)$ and its exact identity and comparison
bound with the generalized hypergraph Ramsey number $r_k(t; q, p)$ from the introduction of
`arXiv:2202.14032v2`:

* `IsSetColoringMono`, `IsSetColoringRamsey`, and `setColoringRamsey` ($R_k(t; q, s)$).
* `exists_isSetColoringRamsey`, `setColoringRamsey_le_iff`, and `lt_setColoringRamsey_iff`.
* `setColoringRamsey_sub_one_eq`: $R_k(t; q, q - 1) = r_k(t; q, q)$ for $q \ge 2$.
* `cliqueRainbowRamsey_le_setColoringRamsey`:
  $r_k(t; q, p) \le R_k\left(t; \binom{q}{p-1}, \binom{q-1}{p-2}\right)$ for $2 \le p \le q$.
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-- A vertex subset `S` is monochromatic under a `(q, s)`-set colouring `c` of $K_n^{(k)}$ if
some single colour `col : Fin q` lies in `(c ⟨e, he⟩).1` for every `k`-subset `e ⊆ S`. -/
def IsSetColoringMono {k q s n : ℕ}
    (c : {e : Finset (Fin n) // e.card = k} → {A : Finset (Fin q) // A.card = s})
    (S : Finset (Fin n)) : Prop :=
  ∃ col : Fin q, ∀ (e : Finset (Fin n)) (he : e.card = k), e ⊆ S → col ∈ (c ⟨e, he⟩).1

/-- Unfolding lemma for `IsSetColoringMono`. -/
lemma isSetColoringMono_iff {k q s n : ℕ}
    {c : {e : Finset (Fin n) // e.card = k} → {A : Finset (Fin q) // A.card = s}}
    {S : Finset (Fin n)} :
    IsSetColoringMono c S ↔
      ∃ col : Fin q, ∀ (e : Finset (Fin n)) (he : e.card = k), e ⊆ S → col ∈ (c ⟨e, he⟩).1 := by
  rfl

/-- Every `(q, s)`-set colouring of $K_n^{(k)}$ contains a monochromatic `t`-subset of vertices. -/
def IsSetColoringRamsey (k t q s n : ℕ) : Prop :=
  ∀ c : {e : Finset (Fin n) // e.card = k} → {A : Finset (Fin q) // A.card = s},
    ∃ S : Finset (Fin n), S.card = t ∧ IsSetColoringMono c S

/-- Unfolding lemma for `IsSetColoringRamsey`. -/
lemma isSetColoringRamsey_iff {k t q s n : ℕ} :
    IsSetColoringRamsey k t q s n ↔
      ∀ c : {e : Finset (Fin n) // e.card = k} → {A : Finset (Fin q) // A.card = s},
        ∃ S : Finset (Fin n), S.card = t ∧ IsSetColoringMono c S := by
  rfl

/-- The set-colouring Ramsey number $R_k(t; q, s)$: the minimum `n` such that every
`(q, s)`-set colouring of $K_n^{(k)}$ contains a monochromatic $K_t^{(k)}$. -/
noncomputable def setColoringRamsey (k t q s : ℕ) : ℕ :=
  sInf {n : ℕ | IsSetColoringRamsey k t q s n}

/-- Definition lemma for `setColoringRamsey`. -/
lemma setColoringRamsey_def (k t q s : ℕ) :
    setColoringRamsey k t q s = sInf {n : ℕ | IsSetColoringRamsey k t q s n} := by
  rfl

private lemma isSetColoringRamsey_mono_n {k t q s n m : ℕ} (hnm : n ≤ m)
    (h : IsSetColoringRamsey k t q s n) :
    IsSetColoringRamsey k t q s m := by
  intro c
  let emb : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let c' : {e : Finset (Fin n) // e.card = k} → {A : Finset (Fin q) // A.card = s} :=
    fun e => c ⟨e.1.map emb, by rw [Finset.card_map]; exact e.2⟩
  obtain ⟨S, hScard, col, hmono⟩ := h c'
  refine ⟨S.map emb, by rw [Finset.card_map, hScard], col, fun e' he'card he'sub => ?_⟩
  let e : Finset (Fin n) := Finset.univ.filter fun x => emb x ∈ e'
  have hmap : e.map emb = e' := by
    ext y
    simp only [Finset.mem_map, e, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hy' := he'sub hy
      rw [Finset.mem_map] at hy'
      obtain ⟨x, -, rfl⟩ := hy'
      exact ⟨x, hy, rfl⟩
  have hecard : e.card = k := by rw [← Finset.card_map emb, hmap, he'card]
  have hesub : e ⊆ S := by
    intro x hx
    simp only [e, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' := he'sub hx
    rw [Finset.mem_map] at hx'
    obtain ⟨x', hx'S, hx'eq⟩ := hx'
    rwa [← emb.injective hx'eq]
  have heq : (⟨e.map emb, by rw [Finset.card_map]; exact hecard⟩ :
      {e : Finset (Fin m) // e.card = k}) = ⟨e', he'card⟩ := Subtype.ext hmap
  rw [← heq]
  exact hmono e hecard hesub

/-- Finiteness of the set-colouring Ramsey number for `1 ≤ s ≤ q`, deduced from
`Finset.exists_isHypergraphRamsey`. -/
lemma exists_isSetColoringRamsey {k t q s : ℕ} (hs1 : 1 ≤ s) (_hsq : s ≤ q) :
    ∃ n : ℕ, IsSetColoringRamsey k t q s n := by
  obtain ⟨N, hN⟩ :=
    Finset.exists_isHypergraphRamsey k (fun _ : {A : Finset (Fin q) // A.card = s} => t)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨A, S, hScard, hmono⟩ := Finset.isHypergraphRamsey_iff.mp hN c
  have hAne : A.1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨col, hcol⟩ := hAne
  refine ⟨S, hScard, col, fun e he hesub => ?_⟩
  rw [Finset.isUniformMono_iff] at hmono
  rw [hmono e he hesub]
  exact hcol

/-- `setColoringRamsey k t q s ≤ n ↔ IsSetColoringRamsey k t q s n` whenever `1 ≤ s ≤ q`. -/
lemma setColoringRamsey_le_iff {k t q s n : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    setColoringRamsey k t q s ≤ n ↔ IsSetColoringRamsey k t q s n := by
  constructor
  · intro hle
    have hne : {m : ℕ | IsSetColoringRamsey k t q s m}.Nonempty :=
      exists_isSetColoringRamsey hs1 hsq
    exact isSetColoringRamsey_mono_n hle (Nat.sInf_mem hne)
  · intro h
    exact Nat.sInf_le h

/-- `n < setColoringRamsey k t q s` iff there exists a `(q, s)`-set colouring of $K_n^{(k)}$
with no monochromatic `t`-subset. -/
lemma lt_setColoringRamsey_iff {k t q s n : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    n < setColoringRamsey k t q s ↔
      ∃ c : {e : Finset (Fin n) // e.card = k} → {A : Finset (Fin q) // A.card = s},
        ∀ S : Finset (Fin n), S.card = t → ¬ IsSetColoringMono c S := by
  rw [← not_le, setColoringRamsey_le_iff hs1 hsq, isSetColoringRamsey_iff]
  push Not
  rfl

private lemma isSetColoringRamsey_sub_one_iff {k t q n : ℕ} (hq : 2 ≤ q) :
    IsSetColoringRamsey k t q (q - 1) n ↔
      IsRainbowRamsey k (TauCeti.UniformHypergraph.complete k (Fin t)) q q n := by
  constructor
  · intro h
    rw [isRainbowRamsey_iff]
    intro c
    let c' : {e : Finset (Fin n) // e.card = k} → {A : Finset (Fin q) // A.card = q - 1} :=
      fun e => ⟨Finset.univ.erase (c e), by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]⟩
    obtain ⟨S, hScard, col, hmono⟩ := h c'
    have hEqv : Fin t ≃ S :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hScard])
    let f : Fin t ↪ Fin n :=
      ⟨fun i => (hEqv i).1, fun _ _ heq => hEqv.injective (Subtype.ext heq)⟩
    have hmap : Finset.univ.map f = S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨i, rfl⟩; exact (hEqv i).2
      · intro hx
        exact ⟨hEqv.symm ⟨x, hx⟩, congrArg Subtype.val (hEqv.apply_symm_apply ⟨x, hx⟩)⟩
    refine ⟨f, ?_⟩
    rw [spansFewColors_iff, colorSet_complete_eq, hmap]
    have hsub : cliqueColorSet c S ⊆ Finset.univ.erase col := by
      intro col' hcol'
      rw [mem_cliqueColorSet_iff] at hcol'
      obtain ⟨e, he, hesub, rfl⟩ := hcol'
      have hmem := hmono e he hesub
      simp only [c', Finset.mem_erase, Finset.mem_univ, and_true] at hmem ⊢
      exact Ne.symm hmem
    calc (cliqueColorSet c S).card
        ≤ (Finset.univ.erase col).card := Finset.card_le_card hsub
      _ = q - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      _ < q := by omega
  · intro h c
    rw [isRainbowRamsey_iff] at h
    have hex : ∀ A : {A : Finset (Fin q) // A.card = q - 1}, ∃ x : Fin q, x ∉ A.1 := by
      intro A
      by_contra hall
      push Not at hall
      have huniv : A.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hcard := congrArg Finset.card huniv
      rw [A.2, Finset.card_fin] at hcard
      omega
    let miss : {A : Finset (Fin q) // A.card = q - 1} → Fin q :=
      fun A => Classical.choose (hex A)
    have hmiss_notMem : ∀ A, miss A ∉ A.1 := fun A => Classical.choose_spec (hex A)
    have hmiss_erase : ∀ A, A.1 = Finset.univ.erase (miss A) := by
      intro A
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rw [Finset.mem_erase]
        exact ⟨fun heq => hmiss_notMem A (heq ▸ hy), Finset.mem_univ y⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, A.2]
    let c' : {e : Finset (Fin n) // e.card = k} → Fin q := fun e => miss (c e)
    obtain ⟨f, hf⟩ := h c'
    rw [spansFewColors_iff, colorSet_complete_eq] at hf
    let S := Finset.univ.map f
    change (cliqueColorSet c' S).card < q at hf
    have hScard : S.card = t := by simp [S]
    have hcol_ex : ∃ col : Fin q, col ∉ cliqueColorSet c' S := by
      by_contra hall
      push Not at hall
      have huniv : cliqueColorSet c' S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hcard := congrArg Finset.card huniv
      rw [Finset.card_fin] at hcard
      omega
    obtain ⟨col, hcol⟩ := hcol_ex
    refine ⟨S, hScard, col, fun e he hesub => ?_⟩
    have hne_col : c' ⟨e, he⟩ ≠ col := fun heq =>
      hcol (mem_cliqueColorSet_iff.mpr ⟨e, he, hesub, heq⟩)
    rw [hmiss_erase (c ⟨e, he⟩), Finset.mem_erase]
    exact ⟨Ne.symm hne_col, Finset.mem_univ col⟩

/-- Exact identity $R_k(t; q, q - 1) = r_k(t; q, q)$ for $q \ge 2$. -/
theorem setColoringRamsey_sub_one_eq {k t q : ℕ} (hq : 2 ≤ q) :
    setColoringRamsey k t q (q - 1) = cliqueRainbowRamsey k t q q := by
  rw [setColoringRamsey_def, cliqueRainbowRamsey_def, rainbowRamsey_def]
  congr 1
  ext n
  exact isSetColoringRamsey_sub_one_iff hq

/-- Comparison bound between generalized hypergraph Ramsey numbers and set-colouring Ramsey
numbers: $r_k(t; q, p) \le R_k(t; \binom{q}{p-1}, \binom{q-1}{p-2})$ for $2 \le p \le q$. -/
theorem cliqueRainbowRamsey_le_setColoringRamsey {k t q p : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    cliqueRainbowRamsey k t q p ≤
      setColoringRamsey k t (q.choose (p - 1)) ((q - 1).choose (p - 2)) := by
  have hs1 : 1 ≤ (q - 1).choose (p - 2) := Nat.choose_pos (by omega)
  have hsq : (q - 1).choose (p - 2) ≤ q.choose (p - 1) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    conv_rhs => rw [hq1, hp1, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  rw [cliqueRainbowRamsey_def, rainbowRamsey_le_iff hp, isRainbowRamsey_iff]
  let N := setColoringRamsey k t (q.choose (p - 1)) ((q - 1).choose (p - 2))
  have hN : IsSetColoringRamsey k t (q.choose (p - 1)) ((q - 1).choose (p - 2)) N :=
    (setColoringRamsey_le_iff hs1 hsq).mp le_rfl
  intro c
  let P := (Finset.univ : Finset (Fin q)).powersetCard (p - 1)
  have hPcard : P.card = q.choose (p - 1) := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  let eP : P ≃ Fin (q.choose (p - 1)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hPcard, Fintype.card_fin])
  let setsWith (x : Fin q) : Finset P := Finset.univ.filter (fun B : P => x ∈ B.1)
  have hsetsWith_card : ∀ x : Fin q, (setsWith x).card = (q - 1).choose (p - 2) := by
    intro x
    let Q := (Finset.univ.erase x : Finset (Fin q)).powersetCard (p - 2)
    have hQcard : Q.card = (q - 1).choose (p - 2) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [← hQcard]
    symm
    refine Finset.card_bij (fun A hA => ⟨insert x A, ?_⟩) ?_ ?_ ?_
    · rw [Finset.mem_powersetCard] at hA
      have hxnot : x ∉ A := fun hx => (Finset.notMem_erase x _) (hA.1 hx)
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hxnot, hA.2]
      omega
    · intro A _
      simp only [setsWith, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_insert_self x A
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_powersetCard] at hA₁ hA₂
      have hx₁ : x ∉ A₁ := fun hx => (Finset.notMem_erase x _) (hA₁.1 hx)
      have hx₂ : x ∉ A₂ := fun hx => (Finset.notMem_erase x _) (hA₂.1 hx)
      have heq1 : insert x A₁ = insert x A₂ := congrArg Subtype.val heq
      have heq2 := congrArg (fun S => S.erase x) heq1
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using heq2
    · rintro ⟨B, hBP⟩ hB
      simp only [setsWith, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rw [Finset.mem_powersetCard] at hBP
      refine ⟨B.erase x, ?_, Subtype.ext (Finset.insert_erase hB)⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase x (Finset.subset_univ B), ?_⟩
      rw [Finset.card_erase_of_mem hB, hBP.2]
      omega
  let phi (x : Fin q) :
      {A : Finset (Fin (q.choose (p - 1))) // A.card = (q - 1).choose (p - 2)} :=
    ⟨(setsWith x).image eP, by
      rw [Finset.card_image_of_injective _ eP.injective, hsetsWith_card x]⟩
  let c' : {e : Finset (Fin N) // e.card = k} →
      {A : Finset (Fin (q.choose (p - 1))) // A.card = (q - 1).choose (p - 2)} :=
    fun e => phi (c e)
  obtain ⟨S, hScard, colQ, hmono⟩ := hN c'
  let B₀ : P := eP.symm colQ
  have hsub : cliqueColorSet c S ⊆ B₀.1 := by
    intro col hcol
    rw [mem_cliqueColorSet_iff] at hcol
    obtain ⟨e, he, hesub, rfl⟩ := hcol
    have hmem : colQ ∈ (c' ⟨e, he⟩).1 := hmono e he hesub
    simp only [c', phi, Finset.mem_image, setsWith, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    obtain ⟨B, hB, hBeq⟩ := hmem
    have hBB₀ : B = B₀ := by
      have := congrArg eP.symm hBeq
      simpa [B₀] using this
    rwa [← hBB₀]
  have hB₀card : B₀.1.card = p - 1 := (Finset.mem_powersetCard.mp B₀.2).2
  have hEqv : Fin t ≃ S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hScard])
  let f : Fin t ↪ Fin N :=
    ⟨fun i => (hEqv i).1, fun _ _ heq => hEqv.injective (Subtype.ext heq)⟩
  have hmap : Finset.univ.map f = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨i, rfl⟩; exact (hEqv i).2
    · intro hx
      exact ⟨hEqv.symm ⟨x, hx⟩, congrArg Subtype.val (hEqv.apply_symm_apply ⟨x, hx⟩)⟩
  refine ⟨f, ?_⟩
  rw [spansFewColors_iff, colorSet_complete_eq, hmap]
  calc (cliqueColorSet c S).card
      ≤ B₀.1.card := Finset.card_le_card hsub
    _ = p - 1 := hB₀card
    _ < p := by omega

end Papers.arxiv_2202_14032

end
