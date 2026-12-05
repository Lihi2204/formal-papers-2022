module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Trombetti, "A note on the series' of
   ordinal numbers", arXiv:2201.07345v1, https://arxiv.org/abs/2201.07345. Original paper
   copyright (c) 2022 Marco Trombetti, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07345.Defs

import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Rearrangement Sums of $\omega \cdot 2$-Series and Injective Sums of $\omega$-Series

This module formalizes Lemma 2.1 and Corollary 2.2 of
Marco Trombetti, *A note on the series' of ordinal numbers* (`arXiv:2201.07345v1`):

* **Lemma 2.1**: For any $\omega \cdot 2$-indexed ordinal series
  $\mathcal{S} = \{\alpha_i\}_{i < \omega \cdot 2}$, both $M(\mathcal{S})$ and $T(\mathcal{S})$
  are at most countable (`# ≤ ℵ₀`).
* **Corollary 2.2**: For any $\omega$-indexed ordinal series
  $\mathcal{S} = \{\alpha_i\}_{i < \omega}$, both $M'(\mathcal{S})$ and $T'(\mathcal{S})$ are at
  most countable (`# ≤ ℵ₀`), proved via Sierpiński's theorem on finite-complement injections and
  Lemma 2.1 on infinite-complement injections.

## Main declarations

* `Papers.arxiv_2201_07345.dominantFirstHalf`,
  `Papers.arxiv_2201_07345.dominantSecondHalf`,
  `Papers.arxiv_2201_07345.finite_dominantFirstHalf`,
  `Papers.arxiv_2201_07345.finite_dominantSecondHalf`: finiteness of the dominant index sets
  $\mathcal{T}_1$ and $\mathcal{T}_2$ on $[0, \omega)$ and $[\omega, \omega \cdot 2)$.
* `Papers.arxiv_2201_07345.countable_bijectiveRemainders_omega0_mul_two`,
  `Papers.arxiv_2201_07345.card_bijectiveRemainders_omega0_mul_two_le_aleph0`: countability of
  $M(\mathcal{S})$ on $\omega \cdot 2$.
* `Papers.arxiv_2201_07345.countable_bijectiveSums_omega0_mul_two`,
  `Papers.arxiv_2201_07345.card_bijectiveSums_omega0_mul_two_le_aleph0`: Lemma 2.1.
* `Papers.arxiv_2201_07345.infiniteComplRemainders_eq_bijectiveRemainders`,
  `Papers.arxiv_2201_07345.countable_injectiveRemainders_omega0`: equality $U = M(\mathcal{T})$
  and countability of $M'(\mathcal{S})$ for $\lambda = \omega$.
* `Papers.arxiv_2201_07345.countable_injectiveSums_omega0`,
  `Papers.arxiv_2201_07345.card_injectiveSums_omega0_le_aleph0`: Corollary 2.2.

## Source correspondence

* `main.tex` (`arXiv:2201.07345v1`):
  -  (lines 173–190): `countable_bijectiveSums_omega0_mul_two`,
    `card_bijectiveSums_omega0_mul_two_le_aleph0`,
    `countable_bijectiveRemainders_omega0_mul_two`.
  -  (lines 193–200): `countable_injectiveSums_omega0`,
    `card_injectiveSums_omega0_le_aleph0`, `countable_injectiveRemainders_omega0`,
    `infiniteComplRemainders_eq_bijectiveRemainders`.

## Formalization Notes

In the proof of Lemma 2.1 (`main.tex`, lines 179–185), the intermediate claim that every
rearranged remainder $\psi(\mathcal{S}_f)$ belongs to a fixed three-element set
$\{\mu_1, \mu_2, \mu_3\}$ does not hold in general (in fact $M(\mathcal{S})$ can be countably
infinite). Replacing that three-element bound by the subset-supremum countability of $\omega$-tail
remainders proves countability of $M(\mathcal{S})$ and Lemma 2.1 verbatim with no change to its
statement or hypotheses; see `README.md#formalization-notes` and
`Papers/arxiv_2201_07345/Errata.lean`.
-/

public noncomputable section

namespace Papers.arxiv_2201_07345

open Function Order Set
open scoped Cardinal Ordinal

universe u

section OmegaTwoEquiv

/-- Canonical equivalence between `ℕ ⊕ ℕ` and `Set.Iio (ω * 2 : Ordinal.{u})` splitting
`[0, ω * 2)` into `[0, ω)` and `[ω, ω * 2)`. -/
def natSumNatEquivIioOmega0MulTwo :
    (ℕ ⊕ ℕ) ≃ Set.Iio (ω * 2 : Ordinal.{u}) where
  toFun := Sum.elim
    (fun n ↦ ⟨n, Set.mem_Iio.mpr (natCast_lt_omega0_mul_two n)⟩)
    (fun n ↦ ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩)
  invFun i :=
    if h : i.1 < ω then
      Sum.inl (Ordinal.lt_omega0.mp h).choose
    else
      have hge : ω ≤ i.1 := not_lt.mp h
      have hsub : i.1 - ω < ω := by
        have hlt2 : ω + (i.1 - ω) < ω + ω := by
          rw [Ordinal.add_sub_cancel_of_le hge, ← Ordinal.mul_two]
          exact Set.mem_Iio.mp i.2
        exact (add_lt_add_iff_left ω).mp hlt2
      Sum.inr (Ordinal.lt_omega0.mp hsub).choose
  left_inv s := by
    cases s with
    | inl n =>
      have hn : (n : Ordinal.{u}) < ω := Ordinal.natCast_lt_omega0 n
      simp only [Sum.elim_inl, hn, ↓reduceDIte]
      congr 1
      exact Nat.cast_inj.mp (Ordinal.lt_omega0.mp hn).choose_spec.symm
    | inr n =>
      have hnot : ¬ (ω : Ordinal.{u}) + n < ω := not_lt.mpr le_self_add
      simp only [Sum.elim_inr, hnot, ↓reduceDIte]
      congr 1
      have hsub : ((ω : Ordinal.{u}) + n) - ω < ω := by
        rw [Ordinal.add_sub_cancel]
        exact Ordinal.natCast_lt_omega0 n
      have hspec : ((Ordinal.lt_omega0.mp hsub).choose : Ordinal.{u}) =
          ((ω : Ordinal.{u}) + n) - ω :=
        (Ordinal.lt_omega0.mp hsub).choose_spec.symm
      exact Nat.cast_inj.mp (hspec.trans (Ordinal.add_sub_cancel ω (n : Ordinal.{u})))
  right_inv i := by
    by_cases h : i.1 < ω
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      exact Subtype.ext (Ordinal.lt_omega0.mp h).choose_spec.symm
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      apply Subtype.ext
      have hge : ω ≤ i.1 := not_lt.mp h
      have hsub : i.1 - ω < ω := by
        have hlt2 : ω + (i.1 - ω) < ω + ω := by
          rw [Ordinal.add_sub_cancel_of_le hge, ← Ordinal.mul_two]
          exact Set.mem_Iio.mp i.2
        exact (add_lt_add_iff_left ω).mp hlt2
      have hspec := (Ordinal.lt_omega0.mp hsub).choose_spec.symm
      change ω + ((Ordinal.lt_omega0.mp hsub).choose : Ordinal.{u}) = i.1
      rw [hspec, Ordinal.add_sub_cancel_of_le hge]

@[simp]
theorem natSumNatEquivIioOmega0MulTwo_inl (n : ℕ) :
    natSumNatEquivIioOmega0MulTwo.{u} (Sum.inl n) =
      ⟨n, Set.mem_Iio.mpr (natCast_lt_omega0_mul_two n)⟩ := by
  rfl

@[simp]
theorem natSumNatEquivIioOmega0MulTwo_inr (n : ℕ) :
    natSumNatEquivIioOmega0MulTwo.{u} (Sum.inr n) =
      ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩ := by
  rfl

/-- Canonical equivalence between `ℕ` and `Set.Iio (ω : Ordinal.{u})`. -/
def natEquivIioOmega0 : ℕ ≃ Set.Iio (ω : Ordinal.{u}) :=
  (Ordinal.natOrderIsoOmega0ToType.{u}.trans Ordinal.ToType.mk.symm).toEquiv

@[simp]
theorem natEquivIioOmega0_apply (n : ℕ) :
    natEquivIioOmega0.{u} n = ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ := by
  apply Subtype.ext
  change (Ordinal.natOrderIsoOmega0ToType.{u} n).toOrd.1 = (n : Ordinal.{u})
  rw [Ordinal.natOrderIsoOmega0ToType_apply]
  exact congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)

private def natSumNatEquivNat : (ℕ ⊕ ℕ) ≃ ℕ where
  toFun := Sum.elim (2 * ·) (fun n ↦ 2 * n + 1)
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
  left_inv s := by
    cases s with
    | inl n =>
      have h0 : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp [h0, hdiv]
    | inr n =>
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [hdiv]
  right_inv k := by
    by_cases h : k % 2 = 0
    · simp only [h, ↓reduceIte, Sum.elim_inl]
      omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      omega

/-- Explicit bijection `Set.Iio (ω * 2) ≃ Set.Iio ω` used in Corollary 2.2. -/
def iioOmega0MulTwoEquivIioOmega0 :
    Set.Iio (ω * 2 : Ordinal.{u}) ≃ Set.Iio (ω : Ordinal.{u}) :=
  natSumNatEquivIioOmega0MulTwo.{u}.symm.trans (natSumNatEquivNat.trans natEquivIioOmega0.{u})

end OmegaTwoEquiv

section Lemma1

/-- The dominant index set $\mathcal{T}_1 \subseteq \omega$ of indices $i < \omega$ for which only
finitely many $j < \omega$ satisfy $\alpha_j \ge \alpha_i$. -/
def dominantFirstHalf (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) : Set ℕ :=
  { i : ℕ |
    { j : ℕ |
      S ⟨i, Set.mem_Iio.mpr (natCast_lt_omega0_mul_two i)⟩ ≤
        S ⟨j, Set.mem_Iio.mpr (natCast_lt_omega0_mul_two j)⟩ }.Finite }

/-- The dominant index set $\mathcal{T}_2$ of offsets $i < \omega$ on $[\omega, \omega \cdot 2)$
for which only finitely many $j < \omega$ satisfy $\alpha_{\omega + j} \ge \alpha_{\omega + i}$. -/
def dominantSecondHalf (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) : Set ℕ :=
  { i : ℕ |
    { j : ℕ |
      S ⟨ω + i, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two i)⟩ ≤
        S ⟨ω + j, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two j)⟩ }.Finite }

/-- Finiteness of $\mathcal{T}_1$ (`main.tex`, line 177). -/
theorem finite_dominantFirstHalf (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    (dominantFirstHalf S).Finite := by
  let g : ℕ → Ordinal.{u} := fun n ↦ S ⟨n, Set.mem_Iio.mpr (natCast_lt_omega0_mul_two n)⟩
  by_cases hne : (dominantFirstHalf S).Nonempty
  · obtain ⟨i₀, hi₀, hi₀Eq⟩ := csInf_mem (hne.image g)
    refine hi₀.subset fun j hj ↦ ?_
    have hjmem : g j ∈ g '' dominantFirstHalf S := ⟨j, hj, rfl⟩
    change g i₀ ≤ g j
    rw [hi₀Eq]
    exact csInf_le (OrderBot.bddBelow _) hjmem
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Finiteness of $\mathcal{T}_2$ (`main.tex`, line 177). -/
theorem finite_dominantSecondHalf (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    (dominantSecondHalf S).Finite := by
  let g : ℕ → Ordinal.{u} := fun n ↦ S ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩
  by_cases hne : (dominantSecondHalf S).Nonempty
  · obtain ⟨i₀, hi₀, hi₀Eq⟩ := csInf_mem (hne.image g)
    refine hi₀.subset fun j hj ↦ ?_
    have hjmem : g j ∈ g '' dominantSecondHalf S := ⟨j, hj, rfl⟩
    change g i₀ ≤ g j
    rw [hi₀Eq]
    exact csInf_le (OrderBot.bddBelow _) hjmem
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

private lemma countable_range_omega0_mul_two (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    (Set.range S).Countable := by
  have _ : Countable (Set.Iio (ω * 2 : Ordinal.{u})) :=
    Countable.of_equiv (ℕ ⊕ ℕ) natSumNatEquivIioOmega0MulTwo.{u}
  exact Set.countable_range S

/-- For any $\omega \cdot 2$-series $\mathcal{S}$, the set $M(\mathcal{S})$ of bijective
rearranged remainders is at most countable (`main.tex`, Lemma 2.1 / line 199). -/
theorem countable_bijectiveRemainders_omega0_mul_two
    (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    (bijectiveRemainders S).Countable := by
  have hC : (Set.range S).Countable := countable_range_omega0_mul_two S
  have hSup : { θ : Ordinal.{u} | ∃ X ⊆ (· * ω) '' Set.range S, θ = sSup X }.Countable :=
    PaperLib.Ordinal.countable_sSup_subsets (hC.image (· * ω))
  refine hSup.mono fun x hx ↦ ?_
  rw [mem_bijectiveRemainders_iff] at hx
  rcases hx with ⟨f, _, rfl⟩
  rw [seriesRemainder_omega0_mul_two_eq]
  exact natRemainder_mem_sSup_mul_omega0 fun n ↦ ⟨f _, rfl⟩

/-- Cardinal bound `#(M(S)) ≤ ℵ₀` for any $\omega \cdot 2$-series $\mathcal{S}$. -/
theorem card_bijectiveRemainders_omega0_mul_two_le_aleph0
    (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    #(bijectiveRemainders S) ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0_iff.mpr (countable_bijectiveRemainders_omega0_mul_two S).to_subtype

/-- **Lemma 2.1** (, `arXiv:2201.07345v1`): if
$\mathcal{S} = \{\alpha_i\}_{i \in \omega \cdot 2}$ is a collection of ordinal numbers, then
$T(\mathcal{S})$ is at most countable. -/
theorem countable_bijectiveSums_omega0_mul_two
    (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    (bijectiveSums S).Countable := by
  have hC : (Set.range S).Countable := countable_range_omega0_mul_two S
  let F := { β : Ordinal.{u} |
    ∃ (m : ℕ) (g : Fin m → Ordinal.{u}), (∀ k, g k ∈ Set.range S) ∧ β = Ordinal.iSum g }
  let R := { θ : Ordinal.{u} | ∃ X ⊆ (· * ω) '' Set.range S, θ = sSup X }
  have hF : F.Countable := countable_finSums_of_countable hC
  have hR : R.Countable := PaperLib.Ordinal.countable_sSup_subsets (hC.image (· * ω))
  have hProd : ((F ×ˢ R) ×ˢ (F ×ˢ R)).Countable := (hF.prod hR).prod (hF.prod hR)
  refine (hProd.image fun p : (Ordinal.{u} × Ordinal.{u}) × (Ordinal.{u} × Ordinal.{u}) ↦
      (p.1.1 + p.1.2) + (p.2.1 + p.2.2)).mono fun x hx ↦ ?_
  rw [mem_bijectiveSums_iff] at hx
  rcases hx with ⟨f, _, rfl⟩
  rw [Ordinal.sumIio_omega0_mul_two]
  let α₁ : ℕ → Ordinal.{u} := fun n ↦
    (S ∘ f) ⟨n, Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 n).trans_le
      (Ordinal.mul_two ω ▸ le_self_add))⟩
  let α₂ : ℕ → Ordinal.{u} := fun n ↦
    (S ∘ f) ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩
  obtain ⟨m₁, hm₁⟩ := exists_finPrefix_add_natRemainder α₁
  obtain ⟨m₂, hm₂⟩ := exists_finPrefix_add_natRemainder α₂
  refine ⟨((Ordinal.iSum fun k : Fin m₁ ↦ α₁ k.1, natRemainder α₁),
      (Ordinal.iSum fun k : Fin m₂ ↦ α₂ k.1, natRemainder α₂)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · exact ⟨m₁, fun k ↦ α₁ k.1, fun k ↦ ⟨f _, rfl⟩, rfl⟩
  · exact natRemainder_mem_sSup_mul_omega0 fun n ↦ ⟨f _, rfl⟩
  · exact ⟨m₂, fun k ↦ α₂ k.1, fun k ↦ ⟨f _, rfl⟩, rfl⟩
  · exact natRemainder_mem_sSup_mul_omega0 fun n ↦ ⟨f _, rfl⟩
  · dsimp only
    exact (congrArg₂ (· + ·) hm₁ hm₂).symm

/-- Cardinal formulation of **Lemma 2.1** (, `arXiv:2201.07345v1`): for any
collection $\mathcal{S} = \{\alpha_i\}_{i \in \omega \cdot 2}$ of ordinals,
`#(bijectiveSums S) ≤ ℵ₀`. -/
theorem card_bijectiveSums_omega0_mul_two_le_aleph0
    (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    #(bijectiveSums S) ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0_iff.mpr (countable_bijectiveSums_omega0_mul_two S).to_subtype

end Lemma1

section Corollary1

/-- Injections $\tau : \omega \to \omega$ whose range has infinite complement in $\omega$
(the set $A$ in the proof of Corollary 2.2, `main.tex` line 197). -/
def infiniteComplInjections :
    Set (Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u})) :=
  { τ | Function.Injective τ ∧ (Set.range τ)ᶜ.Infinite }

/-- Injections $\tau : \omega \to \omega$ whose range has finite complement in $\omega$
(the set $B$ in the proof of Corollary 2.2, `main.tex` line 197). -/
def finiteComplInjections :
    Set (Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u})) :=
  { τ | Function.Injective τ ∧ (Set.range τ)ᶜ.Finite }

/-- Remainders $U = \{\psi(\mathcal{S}_\tau) \mid \tau \in A\}$ over infinite-complement
injections. -/
def infiniteComplRemainders (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) : Set Ordinal.{u} :=
  { x | ∃ τ ∈ infiniteComplInjections.{u}, x = seriesRemainder (S ∘ τ) }

/-- Remainders $V = \{\psi(\mathcal{S}_\tau) \mid \tau \in B\}$ over finite-complement
injections. -/
def finiteComplRemainders (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) : Set Ordinal.{u} :=
  { x | ∃ τ ∈ finiteComplInjections.{u}, x = seriesRemainder (S ∘ τ) }

/-- Decomposition $M'(\mathcal{S}) = U \cup V$ (`main.tex`, line 197). -/
theorem injectiveRemainders_eq_union (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    injectiveRemainders S = infiniteComplRemainders S ∪ finiteComplRemainders S := by
  ext x
  simp only [mem_injectiveRemainders_iff, Set.mem_union, infiniteComplRemainders,
    finiteComplRemainders, infiniteComplInjections, finiteComplInjections, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    by_cases hfin : (Set.range τ)ᶜ.Finite
    · exact Or.inr ⟨τ, ⟨hτ, hfin⟩, rfl⟩
    · exact Or.inl ⟨τ, ⟨hτ, hfin⟩, rfl⟩
  · rintro (⟨τ, ⟨hτ, _⟩, rfl⟩ | ⟨τ, ⟨hτ, _⟩, rfl⟩) <;> exact ⟨τ, hτ, rfl⟩

/-- Countability of $V$ proved from Sierpiński's finiteness of $T(\mathcal{S})$ (`main.tex`,
line 197): extending any finite-complement injection $\tau$ to a bijection $\varphi$ preserves the
remainder and recovers $\psi(\mathcal{S}_\tau) = s - \beta$ with $s \in T(\mathcal{S})$. -/
theorem countable_finiteComplRemainders (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    (finiteComplRemainders S).Countable := by
  have hT_cnt : (bijectiveSums S).Countable := (finite_bijectiveSums_omega0 S).countable
  have _ : Countable (Set.Iio (ω : Ordinal.{u})) :=
    Countable.of_equiv ℕ natEquivIioOmega0.{u}
  have hC : (Set.range S).Countable := Set.countable_range S
  let F := { β : Ordinal.{u} |
    ∃ (m : ℕ) (g : Fin m → Ordinal.{u}), (∀ k, g k ∈ Set.range S) ∧ β = Ordinal.iSum g }
  have hF_cnt : F.Countable := countable_finSums_of_countable hC
  refine ((hT_cnt.prod hF_cnt).image fun p : Ordinal.{u} × Ordinal.{u} ↦ p.1 - p.2).mono ?_
  rintro _ ⟨τ, ⟨hτ_inj, hτ_fin⟩, rfl⟩
  let eNat := natEquivIioOmega0.{u}
  let τ₀ : ℕ → ℕ := eNat.symm ∘ τ ∘ eNat
  have hτ₀_inj : Function.Injective τ₀ :=
    eNat.symm.injective.comp (hτ_inj.comp eNat.injective)
  let K : Set ℕ := (Set.range τ₀)ᶜ
  have hK_sub : K ⊆ eNat.symm '' (Set.range τ)ᶜ := by
    intro y hy
    refine ⟨eNat y, ?_, eNat.symm_apply_apply y⟩
    rintro ⟨x, hx⟩
    apply hy
    refine ⟨eNat.symm x, ?_⟩
    dsimp only [τ₀, Function.comp_apply]
    rw [eNat.apply_symm_apply, hx, eNat.symm_apply_apply]
  have hK_fin : K.Finite := (hτ_fin.image eNat.symm).subset hK_sub
  have _ : Finite K := hK_fin.to_subtype
  obtain ⟨r, ⟨eK⟩⟩ := Finite.exists_equiv_fin K
  let φ₀ : ℕ → ℕ := fun k ↦ if hk : k < r then (eK.symm ⟨k, hk⟩).1 else τ₀ (k - r)
  have hφ₀_bij : Function.Bijective φ₀ := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      dsimp only [φ₀] at hab
      split_ifs at hab with ha hb hb
      · have hsub := Subtype.ext hab
        have hfin := eK.symm.injective hsub
        exact congrArg Fin.val hfin
      · exfalso
        exact (eK.symm ⟨a, ha⟩).2 ⟨b - r, hab.symm⟩
      · exfalso
        exact (eK.symm ⟨b, hb⟩).2 ⟨a - r, hab⟩
      · have hsub := hτ₀_inj hab
        omega
    · intro y
      by_cases hy : y ∈ Set.range τ₀
      · obtain ⟨n, rfl⟩ := hy
        refine ⟨r + n, ?_⟩
        have hnot : ¬ r + n < r := by omega
        simp [φ₀, hnot]
      · let k : Fin r := eK ⟨y, hy⟩
        refine ⟨k.1, ?_⟩
        simp [φ₀, k.isLt, k]
  let φ : Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u}) := eNat ∘ φ₀ ∘ eNat.symm
  have hφ_bij : Function.Bijective φ :=
    eNat.bijective.comp (hφ₀_bij.comp eNat.symm.bijective)
  have hs_mem : Ordinal.sumIio ω (S ∘ φ) ∈ bijectiveSums S :=
    mem_bijectiveSums_iff.mpr ⟨φ, hφ_bij, rfl⟩
  have hrem_eq : seriesRemainder (S ∘ φ) = seriesRemainder (S ∘ τ) := by
    rw [seriesRemainder_omega0_eq, seriesRemainder_omega0_eq]
    have h1 : (fun n : ℕ ↦ (S ∘ φ) ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩) =
        fun n : ℕ ↦ S (eNat (φ₀ n)) := by
      ext n
      dsimp only [φ, Function.comp_apply]
      congr 2
      have hn : (⟨(n : Ordinal.{u}), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ :
          Set.Iio (ω : Ordinal.{u})) = eNat n := (natEquivIioOmega0_apply n).symm
      rw [hn, eNat.symm_apply_apply]
    have h2 : (fun n : ℕ ↦ (S ∘ τ) ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩) =
        fun n : ℕ ↦ S (eNat (τ₀ n)) := by
      ext n
      dsimp only [τ₀, Function.comp_apply]
      rw [eNat.apply_symm_apply]
      congr 2
      exact (natEquivIioOmega0_apply n).symm
    rw [h1, h2, ← natRemainder_shift (fun n : ℕ ↦ S (eNat (φ₀ n))) r]
    refine natRemainder_congr fun n ↦ ?_
    have hnot : ¬ r + n < r := by omega
    simp [φ₀, hnot]
  let α : ℕ → Ordinal.{u} :=
    fun n ↦ (S ∘ φ) ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩
  obtain ⟨m, hm⟩ := exists_finPrefix_add_natRemainder α
  have hsum_eq : Ordinal.sumIio ω (S ∘ φ) =
      Ordinal.iSum (fun k : Fin m ↦ α k.1) + seriesRemainder (S ∘ τ) := by
    rw [Ordinal.sumIio_omega0, hm, ← seriesRemainder_omega0_eq (S ∘ φ), hrem_eq]
  have hF_mem : (Ordinal.iSum fun k : Fin m ↦ α k.1) ∈ F :=
    ⟨m, fun k ↦ α k.1, fun k ↦ ⟨φ _, rfl⟩, rfl⟩
  refine ⟨(Ordinal.sumIio ω (S ∘ φ), Ordinal.iSum fun k : Fin m ↦ α k.1),
    ⟨hs_mem, hF_mem⟩, ?_⟩
  dsimp only
  rw [hsum_eq, Ordinal.add_sub_cancel]

/-- Exact set equality $U = M(\mathcal{T})$ along the canonical bijection
$f : \omega \cdot 2 \xrightarrow{\sim} \omega$ (`main.tex`, line 199). -/
theorem infiniteComplRemainders_eq_bijectiveRemainders
    (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    infiniteComplRemainders S =
      bijectiveRemainders (S ∘ iioOmega0MulTwoEquivIioOmega0.{u}) := by
  let f := iioOmega0MulTwoEquivIioOmega0.{u}
  let eNat := natEquivIioOmega0.{u}
  let eTwo := natSumNatEquivIioOmega0MulTwo.{u}
  ext μ
  rw [mem_bijectiveRemainders_iff]
  constructor
  · rintro ⟨τ, ⟨hτ_inj, hτ_inf⟩, rfl⟩
    let τ₀ : ℕ → ℕ := eNat.symm ∘ τ ∘ eNat
    have hτ₀_inj : Function.Injective τ₀ :=
      eNat.symm.injective.comp (hτ_inj.comp eNat.injective)
    let K : Set ℕ := (Set.range τ₀)ᶜ
    have hK_inf : K.Infinite := by
      intro hK_fin
      have hsub : (Set.range τ)ᶜ ⊆ eNat '' K := by
        intro z hz
        refine ⟨eNat.symm z, ?_, eNat.apply_symm_apply z⟩
        rintro ⟨n, hn⟩
        apply hz
        refine ⟨eNat n, ?_⟩
        have := congrArg eNat hn
        dsimp only [τ₀, Function.comp_apply] at this
        rwa [eNat.apply_symm_apply, eNat.apply_symm_apply] at this
      exact hτ_inf ((hK_fin.image eNat).subset hsub)
    have _ : Infinite K := hK_inf.to_subtype
    have hcard : #K = ℵ₀ :=
      le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk K)
    obtain ⟨eK⟩ : Nonempty (ℕ ≃ K) := Cardinal.eq.mp (by rw [Cardinal.mk_nat, hcard])
    let g₀ : (ℕ ⊕ ℕ) ≃ ℕ :=
      { toFun := Sum.elim (fun n ↦ (eK n).1) τ₀
        invFun := fun y ↦
          by
            classical
            exact if hy : y ∈ Set.range τ₀ then Sum.inr hy.choose else Sum.inl (eK.symm ⟨y, hy⟩)
        left_inv := fun s ↦ by
          classical
          cases s with
          | inl n =>
            have hnot : (eK n).1 ∉ Set.range τ₀ := (eK n).2
            simp [hnot]
          | inr n =>
            have hmem : τ₀ n ∈ Set.range τ₀ := ⟨n, rfl⟩
            simp only [Sum.elim_inr, hmem, ↓reduceDIte]
            exact congrArg Sum.inr (hτ₀_inj hmem.choose_spec)
        right_inv := fun y ↦ by
          classical
          by_cases hy : y ∈ Set.range τ₀
          · simp only [hy, ↓reduceDIte, Sum.elim_inr]
            exact hy.choose_spec
          · simp [hy] }
    let h : Set.Iio (ω * 2 : Ordinal.{u}) ≃ Set.Iio (ω * 2 : Ordinal.{u}) :=
      eTwo.symm.trans (g₀.trans (eNat.trans f.symm))
    refine ⟨h, h.bijective, ?_⟩
    rw [seriesRemainder_omega0_eq, seriesRemainder_omega0_mul_two_eq]
    refine natRemainder_congr fun n ↦ ?_
    have hhn : f (h ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) =
        τ ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ := by
      have hinr : eTwo.symm ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩ =
          Sum.inr n := by
        rw [← natSumNatEquivIioOmega0MulTwo_inr n, eTwo.symm_apply_apply]
      dsimp only [h, Equiv.trans_apply]
      rw [hinr]
      dsimp only [g₀, Equiv.coe_fn_mk, Sum.elim_inr, τ₀, Function.comp_apply]
      rw [f.apply_symm_apply, eNat.apply_symm_apply, natEquivIioOmega0_apply]
    exact (congrArg S hhn).symm
  · rintro ⟨h, hh_bij, rfl⟩
    let eh : Set.Iio (ω * 2 : Ordinal.{u}) ≃ Set.Iio (ω * 2 : Ordinal.{u}) :=
      Equiv.ofBijective h hh_bij
    let g : (ℕ ⊕ ℕ) ≃ Set.Iio (ω : Ordinal.{u}) := eTwo.trans (eh.trans f)
    let τ : Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u}) :=
      fun i ↦ g (Sum.inr (eNat.symm i))
    have hτ_inj : Function.Injective τ :=
      g.injective.comp (Sum.inr_injective.comp eNat.symm.injective)
    have hτ_inf : (Set.range τ)ᶜ.Infinite := by
      let ι : ℕ → Set.Iio (ω : Ordinal.{u}) := fun n ↦ g (Sum.inl n)
      have hι_inj : Function.Injective ι := g.injective.comp Sum.inl_injective
      refine (Set.infinite_range_of_injective hι_inj).mono ?_
      rintro _ ⟨n, rfl⟩ ⟨x, hx⟩
      have heq := g.injective hx
      cases heq
    refine ⟨τ, ⟨hτ_inj, hτ_inf⟩, ?_⟩
    rw [seriesRemainder_omega0_mul_two_eq, seriesRemainder_omega0_eq]
    refine natRemainder_congr fun n ↦ ?_
    have hn : eNat.symm ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ = n := by
      rw [← natEquivIioOmega0_apply n, eNat.symm_apply_apply]
    dsimp only [Function.comp_apply, τ, g, Equiv.trans_apply, eh]
    rw [hn]
    rfl

/-- Countability of $M'(\mathcal{S})$ for any $\omega$-series $\mathcal{S}$ (`main.tex`,
lines 197–200). -/
theorem countable_injectiveRemainders_omega0
    (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    (injectiveRemainders S).Countable := by
  rw [injectiveRemainders_eq_union, infiniteComplRemainders_eq_bijectiveRemainders]
  exact (countable_bijectiveRemainders_omega0_mul_two _).union
    (countable_finiteComplRemainders S)

/-- **Corollary 2.2** (, `arXiv:2201.07345v1`): for any $\omega$-indexed collection
$\mathcal{S} = \{\alpha_i\}_{i \in \omega}$ of ordinal numbers, $T'(\mathcal{S})$ is at most
countable. -/
theorem countable_injectiveSums_omega0
    (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    (injectiveSums S).Countable := by
  have _ : Countable (Set.Iio (ω : Ordinal.{u})) :=
    Countable.of_equiv ℕ natEquivIioOmega0.{u}
  have hC : (Set.range S).Countable := Set.countable_range S
  let F := { β : Ordinal.{u} |
    ∃ (m : ℕ) (g : Fin m → Ordinal.{u}), (∀ k, g k ∈ Set.range S) ∧ β = Ordinal.iSum g }
  have hF : F.Countable := countable_finSums_of_countable hC
  have hM : (injectiveRemainders S).Countable := countable_injectiveRemainders_omega0 S
  refine ((hF.prod hM).image fun p : Ordinal.{u} × Ordinal.{u} ↦ p.1 + p.2).mono fun x hx ↦ ?_
  rw [mem_injectiveSums_iff] at hx
  rcases hx with ⟨τ, hτ, rfl⟩
  let α : ℕ → Ordinal.{u} :=
    fun n ↦ (S ∘ τ) ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩
  obtain ⟨m, hm⟩ := exists_finPrefix_add_natRemainder α
  refine ⟨(Ordinal.iSum fun k : Fin m ↦ α k.1, seriesRemainder (S ∘ τ)),
    ⟨⟨m, fun k ↦ α k.1, fun k ↦ ⟨τ _, rfl⟩, rfl⟩,
      mem_injectiveRemainders_iff.mpr ⟨τ, hτ, rfl⟩⟩, ?_⟩
  dsimp only
  rw [Ordinal.sumIio_omega0, hm, ← seriesRemainder_omega0_eq (S ∘ τ)]

/-- Cardinal formulation of **Corollary 2.2** (, `arXiv:2201.07345v1`): for any
$\mathcal{S} = \{\alpha_i\}_{i \in \omega}$, `#(injectiveSums S) ≤ ℵ₀`. -/
theorem card_injectiveSums_omega0_le_aleph0
    (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    #(injectiveSums S) ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0_iff.mpr (countable_injectiveSums_omega0 S).to_subtype

end Corollary1

end Papers.arxiv_2201_07345
