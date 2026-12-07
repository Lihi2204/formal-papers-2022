module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.SlaterEntropy
public import Papers.arxiv_2205_03425.AntisymmetricBasis

/-!
# Bipartite Site Configuration Decomposition and Sign Factorization

Formalization of the site-configuration bipartition across the middle cut $L = 2l$ from Section V.B
(`\label{sec:entropy}`, lines 494–501) of Zhang and Mussardo (`arXiv:2205.03425v3`) under standard
Lean axioms:

- Allowed left-subsystem particle counts `validLeftCountSet l n = Icc (n - l) (min n l)`.
- Canonical bipartition equivalence `siteConfigSplitEquiv l n` between `SiteConfig (2 * l) n` and
  `(Σ nA : validLeftCountSet l n, SiteConfig l nA.1 × SiteConfig l (n - nA.1))` via
  `joinSiteConfig`, `splitSiteConfigCount`, `splitSiteConfigLeft`, and `splitSiteConfigRight`.
- Background index splitting `bgSiteEquiv`, restriction of `complSiteIso` under `joinSiteConfig`
  (`complSiteIso_joinSiteConfig`), and parity sign factorization `scarSign_joinSiteConfig`.

## Main declarations

- `instDecidableEqSiteConfig`: scoped decidable equality on `SiteConfig L n`.
- `validLeftCountSet`, `validLeftCountSet_def`, `mem_validLeftCountSet_iff`,
  `validLeftCountSet_nonempty`.
- `joinSiteConfig`, `joinSiteConfig_apply_lt`, `joinSiteConfig_apply_ge`,
  `mem_range_joinSiteConfig_inl_iff`, `mem_range_joinSiteConfig_inr_iff`.
- `splitSiteConfigCount`, `splitSiteConfigCount_lt_iff`,
  `splitSiteConfigCount_mem_validLeftCountSet`, `splitSiteConfigLeft`, `splitSiteConfigRight`,
  `siteConfigSplitEquiv`, `siteConfigSplitEquiv_symm_apply`.
- `bgSiteEquiv`, `bgSiteEquiv_symm_inl`, `bgSiteEquiv_symm_inr`, `complSiteIso_joinSiteConfig`,
  `scarSign_joinSiteConfig`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`), Section V.B
  (`\label{sec:entropy}`, lines 494–501).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

/-- Scoped computable decidable equality on ordered site configurations `SiteConfig L n`. -/
scoped instance instDecidableEqSiteConfig {L n : ℕ} : DecidableEq (SiteConfig L n) :=
  fun I J ↦ decidable_of_iff ((I : Fin n → Fin L) = J) DFunLike.coe_injective.eq_iff

/-- Valid left-subsystem particle counts `nA` for `n` particles on a chain of length `2 * l`:
`n - l ≤ nA ≤ min n l`. -/
def validLeftCountSet (l n : ℕ) : Finset ℕ :=
  Finset.Icc (n - l) (min n l)

/-- Defining `Icc` formula for `validLeftCountSet`. -/
theorem validLeftCountSet_def (l n : ℕ) :
    validLeftCountSet l n = Finset.Icc (n - l) (min n l) := by
  rfl

@[simp]
theorem mem_validLeftCountSet_iff {l n nA : ℕ} :
    nA ∈ validLeftCountSet l n ↔ n - l ≤ nA ∧ nA ≤ n ∧ nA ≤ l := by
  simp [validLeftCountSet]

/-- If `n ≤ 2 * l`, then `validLeftCountSet l n` is nonempty. -/
theorem validLeftCountSet_nonempty {l n : ℕ} (hn : n ≤ 2 * l) :
    (validLeftCountSet l n).Nonempty :=
  ⟨min n l, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩

/-- Join left and right half-chain configurations `IA : SiteConfig l nA` and
`IB : SiteConfig l (n - nA)` into a full-chain configuration in `SiteConfig (2 * l) n`. -/
def joinSiteConfig {l n nA : ℕ} (hnA : nA ≤ n) (IA : SiteConfig l nA)
    (IB : SiteConfig l (n - nA)) : SiteConfig (2 * l) n :=
  let f : Fin n → Fin (2 * l) := fun a ↦
    if ha : a.1 < nA then
      (bipartiteSiteEquiv l).symm (Sum.inl (IA ⟨a.1, ha⟩))
    else
      (bipartiteSiteEquiv l).symm (Sum.inr (IB ⟨a.1 - nA, by omega⟩))
  OrderEmbedding.ofStrictMono f (fun a b hab ↦ by
    dsimp only [f]
    have hab' : a.1 < b.1 := Fin.lt_def.mp hab
    split_ifs with ha hb hb
    · simp only [bipartiteSiteEquiv_symm_inl, Fin.lt_def]
      exact IA.strictMono (Fin.lt_def.mpr hab')
    · simp only [bipartiteSiteEquiv_symm_inl, bipartiteSiteEquiv_symm_inr, Fin.lt_def]
      have := (IA ⟨a.1, ha⟩).2
      omega
    · exfalso; omega
    · simp only [bipartiteSiteEquiv_symm_inr, Fin.lt_def]
      have hlt : IB ⟨a.1 - nA, by omega⟩ < IB ⟨b.1 - nA, by omega⟩ :=
        IB.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      rw [Fin.lt_def] at hlt
      omega)

/-- Left-half evaluation of `joinSiteConfig`. -/
theorem joinSiteConfig_apply_lt {l n nA : ℕ} (hnA : nA ≤ n) (IA : SiteConfig l nA)
    (IB : SiteConfig l (n - nA)) {a : Fin n} (ha : a.1 < nA) :
    joinSiteConfig hnA IA IB a = (bipartiteSiteEquiv l).symm (Sum.inl (IA ⟨a.1, ha⟩)) := by
  have h1 : joinSiteConfig hnA IA IB a =
      if h : a.1 < nA then (bipartiteSiteEquiv l).symm (Sum.inl (IA ⟨a.1, h⟩))
      else (bipartiteSiteEquiv l).symm (Sum.inr (IB ⟨a.1 - nA, by omega⟩)) := rfl
  rw [h1]
  split_ifs
  rfl

/-- Right-half evaluation of `joinSiteConfig`. -/
theorem joinSiteConfig_apply_ge {l n nA : ℕ} (hnA : nA ≤ n) (IA : SiteConfig l nA)
    (IB : SiteConfig l (n - nA)) {a : Fin n} (ha : nA ≤ a.1) :
    joinSiteConfig hnA IA IB a =
      (bipartiteSiteEquiv l).symm (Sum.inr (IB ⟨a.1 - nA, by omega⟩)) := by
  have h1 : joinSiteConfig hnA IA IB a =
      if h : a.1 < nA then (bipartiteSiteEquiv l).symm (Sum.inl (IA ⟨a.1, h⟩))
      else (bipartiteSiteEquiv l).symm (Sum.inr (IB ⟨a.1 - nA, by omega⟩)) := rfl
  rw [h1]
  split_ifs
  · omega
  · rfl

/-- Occupied left-half sites of `joinSiteConfig` coincide with `Set.range IA`. -/
theorem mem_range_joinSiteConfig_inl_iff {l n nA : ℕ} (hnA : nA ≤ n) (IA : SiteConfig l nA)
    (IB : SiteConfig l (n - nA)) (x : Fin l) :
    (bipartiteSiteEquiv l).symm (Sum.inl x) ∈ Set.range (joinSiteConfig hnA IA IB) ↔
      x ∈ Set.range IA := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases hlt : a.1 < nA
    · rw [joinSiteConfig_apply_lt hnA IA IB hlt] at ha
      have hsum := (bipartiteSiteEquiv l).symm.injective ha
      exact ⟨⟨a.1, hlt⟩, Sum.inl.inj hsum⟩
    · rw [joinSiteConfig_apply_ge hnA IA IB (Nat.not_lt.mp hlt)] at ha
      exact False.elim (by cases (bipartiteSiteEquiv l).symm.injective ha)
  · rintro ⟨a, rfl⟩
    refine ⟨⟨a.1, lt_of_lt_of_le a.2 hnA⟩, ?_⟩
    rw [joinSiteConfig_apply_lt hnA IA IB a.2]

/-- Occupied right-half sites of `joinSiteConfig` coincide with `Set.range IB`. -/
theorem mem_range_joinSiteConfig_inr_iff {l n nA : ℕ} (hnA : nA ≤ n) (IA : SiteConfig l nA)
    (IB : SiteConfig l (n - nA)) (y : Fin l) :
    (bipartiteSiteEquiv l).symm (Sum.inr y) ∈ Set.range (joinSiteConfig hnA IA IB) ↔
      y ∈ Set.range IB := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases hlt : a.1 < nA
    · rw [joinSiteConfig_apply_lt hnA IA IB hlt] at ha
      exact False.elim (by cases (bipartiteSiteEquiv l).symm.injective ha)
    · rw [joinSiteConfig_apply_ge hnA IA IB (Nat.not_lt.mp hlt)] at ha
      have hsum := (bipartiteSiteEquiv l).symm.injective ha
      exact ⟨⟨a.1 - nA, by omega⟩, Sum.inr.inj hsum⟩
  · rintro ⟨b, rfl⟩
    have hlt : nA + b.1 < n := by have := b.2; omega
    refine ⟨⟨nA + b.1, hlt⟩, ?_⟩
    rw [joinSiteConfig_apply_ge hnA IA IB (by dsimp; omega)]
    congr 2; ext; simp

/-- Number of particles of `I : SiteConfig (2 * l) n` located in the left half `< l`. -/
def splitSiteConfigCount {l n : ℕ} (I : SiteConfig (2 * l) n) : ℕ :=
  (Finset.univ.filter fun a : Fin n ↦ (I a : ℕ) < l).card

/-- Characterization of left-half occupancy in `I` by index `< splitSiteConfigCount I`. -/
theorem splitSiteConfigCount_lt_iff {l n : ℕ} (I : SiteConfig (2 * l) n) (a : Fin n) :
    (I a : ℕ) < l ↔ a.1 < splitSiteConfigCount I := by
  let S := Finset.univ.filter fun b : Fin n ↦ (I b : ℕ) < l
  have ha_mem : a ∈ S ↔ (I a : ℕ) < l := by simp [S]
  have hcard_eq : S.card = splitSiteConfigCount I := rfl
  rw [← ha_mem, ← hcard_eq]
  constructor
  · intro ha
    have hsub : Finset.Iic a ⊆ S := by
      intro b hb
      rw [Finset.mem_Iic] at hb
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ b, lt_of_le_of_lt (I.monotone hb) (Finset.mem_filter.mp ha).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro ha
    by_contra hnot
    have hsub : S ⊆ Finset.Iio a := by
      intro b hb
      rw [Finset.mem_Iio]
      rw [Finset.mem_filter] at hb
      have hnot' : l ≤ (I a : ℕ) := Nat.not_lt.mp (by simpa [S] using hnot)
      exact I.lt_iff_lt.mp (Fin.lt_def.mpr (lt_of_lt_of_le hb.2 hnot'))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

/-- `splitSiteConfigCount I` always lies in `validLeftCountSet l n`. -/
theorem splitSiteConfigCount_mem_validLeftCountSet {l n : ℕ} (I : SiteConfig (2 * l) n) :
    splitSiteConfigCount I ∈ validLeftCountSet l n := by
  rw [mem_validLeftCountSet_iff]
  let S := Finset.univ.filter fun a : Fin n ↦ (I a : ℕ) < l
  have hle_n : S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have hle_l : S.card ≤ l := by
    by_cases hl : 0 < l
    · have hcard := Finset.card_le_card_of_injOn (s := S) (t := (Finset.univ : Finset (Fin l)))
        (fun a ↦ if h : a ∈ S then ⟨(I a : ℕ), (Finset.mem_filter.mp h).2⟩ else ⟨0, hl⟩)
        (fun a _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ by
          have ha' : a ∈ S := ha
          have hb' : b ∈ S := hb
          dsimp only at hab
          split_ifs at hab
          have hval : (I a : ℕ) = (I b : ℕ) := congrArg (Fin.val : Fin l → ℕ) hab
          exact I.injective (Fin.ext hval))
      simpa [Fintype.card_fin] using hcard
    · have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have := (Finset.mem_filter.mp hx).2; omega
      simp [hS0]
  have hge_nl : n - l ≤ S.card := by
    have hc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hSc_le : Sᶜ.card ≤ l := by
      by_cases hl : 0 < l
      · have hinj : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, (I a : ℕ) - l = (I b : ℕ) - l → a = b := by
          intro a ha b hb hab
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_lt] at ha hb
          exact I.injective (Fin.ext (by omega))
        have hcard := Finset.card_le_card_of_injOn (s := Sᶜ)
          (t := (Finset.univ : Finset (Fin l)))
          (fun a ↦ if h : a ∈ Sᶜ then ⟨(I a : ℕ) - l, by
            simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_lt] at h
            have := (I a).2; omega⟩ else ⟨0, hl⟩)
          (fun a _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ by
            have ha' : a ∈ Sᶜ := ha
            have hb' : b ∈ Sᶜ := hb
            dsimp only at hab
            split_ifs at hab
            exact hinj a ha' b hb' (congrArg Fin.val hab))
        simpa [Fintype.card_fin] using hcard
      · have hSc0 : Sᶜ = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ by
          have := (I x).2; omega
        simp [hSc0]
    omega
  exact ⟨hge_nl, hle_n, hle_l⟩

/-- Left-half restriction of `I : SiteConfig (2 * l) n`. -/
def splitSiteConfigLeft {l n : ℕ} (I : SiteConfig (2 * l) n) :
    SiteConfig l (splitSiteConfigCount I) :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ ⟨(I ⟨a.1, lt_of_lt_of_le a.2
      (mem_validLeftCountSet_iff.mp (splitSiteConfigCount_mem_validLeftCountSet I)).2.1⟩ : ℕ),
      (splitSiteConfigCount_lt_iff I _).mpr a.2⟩)
    (fun _ _ hab ↦ I.strictMono (Fin.lt_def.mpr hab))

/-- Right-half restriction of `I : SiteConfig (2 * l) n`, shifted by `-l`. -/
def splitSiteConfigRight {l n : ℕ} (I : SiteConfig (2 * l) n) :
    SiteConfig l (n - splitSiteConfigCount I) :=
  OrderEmbedding.ofStrictMono
    (fun b ↦ ⟨(I ⟨splitSiteConfigCount I + b.1, by have := b.2; omega⟩ : ℕ) - l, by
      have hnot : ¬ (splitSiteConfigCount I + b.1 < splitSiteConfigCount I) := by omega
      have hge : l ≤ (I ⟨splitSiteConfigCount I + b.1, by have := b.2; omega⟩ : ℕ) :=
        Nat.not_lt.mp ((splitSiteConfigCount_lt_iff I _).not.mpr hnot)
      have hlt := (I ⟨splitSiteConfigCount I + b.1, by have := b.2; omega⟩).2
      omega⟩)
    (fun b₁ b₂ hb ↦ by
      have hnot1 : ¬ (splitSiteConfigCount I + b₁.1 < splitSiteConfigCount I) := by omega
      have hge1 : l ≤ (I ⟨splitSiteConfigCount I + b₁.1, by have := b₁.2; omega⟩ : ℕ) :=
        Nat.not_lt.mp ((splitSiteConfigCount_lt_iff I _).not.mpr hnot1)
      have hb_lt : b₁.1 < b₂.1 := Fin.lt_def.mp hb
      have hlt : I ⟨splitSiteConfigCount I + b₁.1, by have := b₁.2; omega⟩ <
          I ⟨splitSiteConfigCount I + b₂.1, by have := b₂.2; omega⟩ :=
        I.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      rw [Fin.lt_def] at hlt
      change (I ⟨splitSiteConfigCount I + b₁.1, _⟩ : ℕ) - l <
        (I ⟨splitSiteConfigCount I + b₂.1, _⟩ : ℕ) - l
      omega)

private lemma prod_siteConfig_heq {l n n₁ n₂ : ℕ} (h : n₁ = n₂)
    (A₁ : SiteConfig l n₁) (B₁ : SiteConfig l (n - n₁))
    (A₂ : SiteConfig l n₂) (B₂ : SiteConfig l (n - n₂))
    (hA : ∀ i (hi : i < n₁), A₁ ⟨i, hi⟩ = A₂ ⟨i, h ▸ hi⟩)
    (hB : ∀ j (hj : j < n - n₁), B₁ ⟨j, hj⟩ = B₂ ⟨j, h ▸ hj⟩) :
    ((A₁, B₁) : SiteConfig l n₁ × SiteConfig l (n - n₁)) ≍
      ((A₂, B₂) : SiteConfig l n₂ × SiteConfig l (n - n₂)) := by
  subst h
  exact heq_of_eq (Prod.ext (DFunLike.ext _ _ fun ⟨i, hi⟩ ↦ hA i hi)
    (DFunLike.ext _ _ fun ⟨j, hj⟩ ↦ hB j hj))

/-- Canonical bipartition equivalence splitting `SiteConfig (2 * l) n` by left-half particle
count `nA ∈ validLeftCountSet l n`. -/
def siteConfigSplitEquiv (l n : ℕ) :
    SiteConfig (2 * l) n ≃
      Σ nA : validLeftCountSet l n, SiteConfig l nA.1 × SiteConfig l (n - nA.1) where
  toFun I :=
    ⟨⟨splitSiteConfigCount I, splitSiteConfigCount_mem_validLeftCountSet I⟩,
      splitSiteConfigLeft I, splitSiteConfigRight I⟩
  invFun p := joinSiteConfig (mem_validLeftCountSet_iff.mp p.1.2).2.1 p.2.1 p.2.2
  left_inv I := by
    refine DFunLike.ext _ _ fun a ↦ Fin.ext ?_
    have hnA : splitSiteConfigCount I ≤ n :=
      (mem_validLeftCountSet_iff.mp (splitSiteConfigCount_mem_validLeftCountSet I)).2.1
    by_cases ha : a.1 < splitSiteConfigCount I
    · rw [joinSiteConfig_apply_lt hnA _ _ ha, bipartiteSiteEquiv_symm_inl]
      rfl
    · have hge : splitSiteConfigCount I ≤ a.1 := Nat.not_lt.mp ha
      rw [joinSiteConfig_apply_ge hnA _ _ hge, bipartiteSiteEquiv_symm_inr]
      have hnot : ¬ (splitSiteConfigCount I + (a.1 - splitSiteConfigCount I) <
          splitSiteConfigCount I) := by omega
      have hle : l ≤ (I ⟨splitSiteConfigCount I + (a.1 - splitSiteConfigCount I),
          by omega⟩ : ℕ) :=
        Nat.not_lt.mp ((splitSiteConfigCount_lt_iff I _).not.mpr hnot)
      have hval : (⟨splitSiteConfigCount I + (a.1 - splitSiteConfigCount I), by omega⟩ : Fin n) =
          a := Fin.ext (by dsimp; omega)
      change l + ((I _ : ℕ) - l) = (I a : ℕ)
      rw [hval] at hle ⊢
      omega
  right_inv p := by
    rcases p with ⟨⟨nA, hnA⟩, IA, IB⟩
    have hnA_le : nA ≤ n := (mem_validLeftCountSet_iff.mp hnA).2.1
    let J := joinSiteConfig hnA_le IA IB
    have hcount : splitSiteConfigCount J = nA := by
      rw [splitSiteConfigCount]
      have hfilter : (Finset.univ.filter fun a : Fin n ↦ (J a : ℕ) < l) =
          Finset.univ.filter fun a : Fin n ↦ a.1 < nA := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : a.1 < nA
        · simp only [ha, iff_true, J, joinSiteConfig_apply_lt hnA_le IA IB ha,
            bipartiteSiteEquiv_symm_inl]
          exact (IA ⟨a.1, ha⟩).2
        · have hge : nA ≤ a.1 := Nat.not_lt.mp ha
          simp only [ha, iff_false, not_lt, J, joinSiteConfig_apply_ge hnA_le IA IB hge,
            bipartiteSiteEquiv_symm_inr]
          omega
      rw [hfilter]
      have hcard := Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, lt_of_lt_of_le hi hnA_le⟩)
        (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2, rfl⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        (fun i j _ _ h ↦ congrArg Fin.val h)
      simpa using hcard
    refine Sigma.ext (Subtype.ext hcount) ?_
    refine prod_siteConfig_heq hcount _ _ IA IB ?_ ?_
    · intro i hi
      have hi' : i < nA := hcount ▸ hi
      have hilt' : (⟨i, lt_of_lt_of_le hi' hnA_le⟩ : Fin n).1 < nA := hi'
      ext
      change (J ⟨i, _⟩ : ℕ) = (IA ⟨i, hi'⟩ : ℕ)
      dsimp only [J]
      rw [joinSiteConfig_apply_lt hnA_le IA IB hilt', bipartiteSiteEquiv_symm_inl]
    · intro j hj
      have hj' : j < n - nA := hcount ▸ hj
      have hge : nA ≤ (⟨splitSiteConfigCount J + j, by omega⟩ : Fin n).1 := by
        dsimp; omega
      ext
      change (J ⟨splitSiteConfigCount J + j, _⟩ : ℕ) - l = (IB ⟨j, hj'⟩ : ℕ)
      dsimp only [J]
      rw [joinSiteConfig_apply_ge hnA_le IA IB hge, bipartiteSiteEquiv_symm_inr]
      have hsub : splitSiteConfigCount J + j - nA = j := by omega
      simp [hsub]

@[simp]
theorem siteConfigSplitEquiv_symm_apply (l n : ℕ)
    (p : Σ nA : validLeftCountSet l n, SiteConfig l nA.1 × SiteConfig l (n - nA.1)) :
    (siteConfigSplitEquiv l n).symm p =
      joinSiteConfig (mem_validLeftCountSet_iff.mp p.1.2).2.1 p.2.1 p.2.2 := by
  rfl

/-- Splitting of the `2 * l - n` background color indices into `l - nA` left indices and
`l - (n - nA)` right indices. -/
def bgSiteEquiv (l n nA : ℕ) (h : nA ∈ validLeftCountSet l n) :
    Fin (2 * l - n) ≃ Fin (l - nA) ⊕ Fin (l - (n - nA)) :=
  (finCongr (by rw [mem_validLeftCountSet_iff] at h; omega)).trans finSumFinEquiv.symm

/-- Explicit value of `(bgSiteEquiv l n nA h).symm (Sum.inl p)`. -/
theorem bgSiteEquiv_symm_inl (l n nA : ℕ) (h : nA ∈ validLeftCountSet l n) (p : Fin (l - nA)) :
    (bgSiteEquiv l n nA h).symm (Sum.inl p) =
      ⟨p.1, by rw [mem_validLeftCountSet_iff] at h; have := p.2; omega⟩ := by
  ext; simp [bgSiteEquiv]

/-- Explicit value of `(bgSiteEquiv l n nA h).symm (Sum.inr q)`. -/
theorem bgSiteEquiv_symm_inr (l n nA : ℕ) (h : nA ∈ validLeftCountSet l n)
    (q : Fin (l - (n - nA))) :
    (bgSiteEquiv l n nA h).symm (Sum.inr q) =
      ⟨(l - nA) + q.1, by rw [mem_validLeftCountSet_iff] at h; have := q.2; omega⟩ := by
  ext; simp [bgSiteEquiv, add_comm]

/-- Compatibility of `complSiteIso` with `joinSiteConfig` and `bgSiteEquiv`. -/
theorem complSiteIso_joinSiteConfig {l n nA : ℕ} (h : nA ∈ validLeftCountSet l n)
    (IA : SiteConfig l nA) (IB : SiteConfig l (n - nA)) :
    (∀ p : Fin (l - nA),
      (complSiteIso (joinSiteConfig (mem_validLeftCountSet_iff.mp h).2.1 IA IB)
        ((bgSiteEquiv l n nA h).symm (Sum.inl p)) : Fin (2 * l)) =
          (bipartiteSiteEquiv l).symm (Sum.inl (complSiteIso IA p : Fin l))) ∧
    (∀ q : Fin (l - (n - nA)),
      (complSiteIso (joinSiteConfig (mem_validLeftCountSet_iff.mp h).2.1 IA IB)
        ((bgSiteEquiv l n nA h).symm (Sum.inr q)) : Fin (2 * l)) =
          (bipartiteSiteEquiv l).symm (Sum.inr (complSiteIso IB q : Fin l))) := by
  have hnA : nA ≤ n := (mem_validLeftCountSet_iff.mp h).2.1
  let J := joinSiteConfig hnA IA IB
  let g : Fin (2 * l - n) → Fin (2 * l) := fun k ↦
    match bgSiteEquiv l n nA h k with
    | Sum.inl p => (bipartiteSiteEquiv l).symm (Sum.inl (complSiteIso IA p : Fin l))
    | Sum.inr q => (bipartiteSiteEquiv l).symm (Sum.inr (complSiteIso IB q : Fin l))
  have hg_mem : ∀ k, g k ∈ complSites J := fun k ↦ by
    dsimp only [g]
    cases hk : bgSiteEquiv l n nA h k with
    | inl p =>
      rw [mem_complSites_iff, mem_range_joinSiteConfig_inl_iff]
      exact mem_complSites_iff.mp (complSiteIso IA p).2
    | inr q =>
      rw [mem_complSites_iff, mem_range_joinSiteConfig_inr_iff]
      exact mem_complSites_iff.mp (complSiteIso IB q).2
  have hg_mono : StrictMono g := fun k₁ k₂ hk ↦ by
    dsimp only [g]
    cases h1 : bgSiteEquiv l n nA h k₁ with
    | inl p₁ =>
      have hk1 : k₁ = (bgSiteEquiv l n nA h).symm (Sum.inl p₁) :=
        (bgSiteEquiv l n nA h).eq_symm_apply.mpr h1
      cases h2 : bgSiteEquiv l n nA h k₂ with
      | inl p₂ =>
        have hk2 : k₂ = (bgSiteEquiv l n nA h).symm (Sum.inl p₂) :=
          (bgSiteEquiv l n nA h).eq_symm_apply.mpr h2
        rw [hk1, hk2, bgSiteEquiv_symm_inl, bgSiteEquiv_symm_inl] at hk
        simp only [bipartiteSiteEquiv_symm_inl, Fin.lt_def]
        exact (complSiteIso IA).strictMono (Fin.lt_def.mpr hk)
      | inr q₂ =>
        simp only [bipartiteSiteEquiv_symm_inl, bipartiteSiteEquiv_symm_inr, Fin.lt_def]
        have := (complSiteIso IA p₁ : Fin l).2
        omega
    | inr q₁ =>
      have hk1 : k₁ = (bgSiteEquiv l n nA h).symm (Sum.inr q₁) :=
        (bgSiteEquiv l n nA h).eq_symm_apply.mpr h1
      cases h2 : bgSiteEquiv l n nA h k₂ with
      | inl p₂ =>
        have hk2 : k₂ = (bgSiteEquiv l n nA h).symm (Sum.inl p₂) :=
          (bgSiteEquiv l n nA h).eq_symm_apply.mpr h2
        rw [hk1, hk2, bgSiteEquiv_symm_inr, bgSiteEquiv_symm_inl] at hk
        have hp2 := p₂.2
        have hlt : (l - nA) + q₁.1 < p₂.1 := hk
        omega
      | inr q₂ =>
        have hk2 : k₂ = (bgSiteEquiv l n nA h).symm (Sum.inr q₂) :=
          (bgSiteEquiv l n nA h).eq_symm_apply.mpr h2
        rw [hk1, hk2, bgSiteEquiv_symm_inr, bgSiteEquiv_symm_inr] at hk
        simp only [bipartiteSiteEquiv_symm_inr, Fin.lt_def]
        have hq : q₁ < q₂ := Fin.lt_def.mpr (by
          show q₁.1 < q₂.1
          change (l - nA) + q₁.1 < (l - nA) + q₂.1 at hk
          omega)
        have hlt := (complSiteIso IB).strictMono hq
        change ((complSiteIso IB q₁ : Fin l) : ℕ) < ((complSiteIso IB q₂ : Fin l) : ℕ) at hlt
        omega
  have hg_eq : g = (complSites J).orderEmbOfFin (card_complSites J) :=
    Finset.orderEmbOfFin_unique (card_complSites J) hg_mem hg_mono
  refine ⟨fun p ↦ ?_, fun q ↦ ?_⟩
  · rw [coe_complSiteIso_apply, ← hg_eq]
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
  · rw [coe_complSiteIso_apply, ← hg_eq]
    dsimp only [g]
    rw [Equiv.apply_symm_apply]

/-- Factorization of `scarSign` on `joinSiteConfig hnA IA IB`. -/
theorem scarSign_joinSiteConfig {l n nA : ℕ} (hnA : nA ≤ n) (IA : SiteConfig l nA)
    (IB : SiteConfig l (n - nA)) :
    scarSign (joinSiteConfig hnA IA IB) =
      (-1 : ℂ) ^ ((n - nA) * l) * scarSign IA * scarSign IB := by
  let e : Fin (nA + (n - nA)) ≃ Fin n := finCongr (Nat.add_sub_cancel' hnA)
  have hsum : (∑ a : Fin n, ((joinSiteConfig hnA IA IB a : ℕ) + 1)) =
      (∑ a : Fin nA, ((IA a : ℕ) + 1)) +
        ((n - nA) * l + ∑ b : Fin (n - nA), ((IB b : ℕ) + 1)) := by
    rw [Fintype.sum_equiv e.symm (fun a ↦ ((joinSiteConfig hnA IA IB a : ℕ) + 1))
      (fun x ↦ ((joinSiteConfig hnA IA IB (e x) : ℕ) + 1)) fun _ ↦ by simp]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : (e (Fin.castAdd (n - nA) a)).1 < nA := by simp [e]
      rw [joinSiteConfig_apply_lt hnA IA IB ha, bipartiteSiteEquiv_symm_inl]
      rfl
    · have hterm : ∀ b : Fin (n - nA),
          ((joinSiteConfig hnA IA IB (e (Fin.natAdd nA b)) : ℕ) + 1) =
            l + ((IB b : ℕ) + 1) := fun b ↦ by
        have hb : nA ≤ (e (Fin.natAdd nA b)).1 := by simp [e]
        rw [joinSiteConfig_apply_ge hnA IA IB hb, bipartiteSiteEquiv_symm_inr]
        have hsub : (e (Fin.natAdd nA b)).1 - nA = b.1 := by simp [e]
        change l + (IB ⟨_, _⟩ : ℕ) + 1 = l + ((IB b : ℕ) + 1)
        have hfin : (⟨(e (Fin.natAdd nA b)).1 - nA, by omega⟩ : Fin (n - nA)) = b :=
          Fin.ext hsub
        rw [hfin]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [scarSign_def, scarSign_def, scarSign_def, hsum, pow_add, pow_add]
  ring

end Papers.arxiv_2205_03425

end
