module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Armon, "A proof of the $\frac{n!}{2}$
   conjecture for hook shapes", arXiv:2203.15146 (v1), https://arxiv.org/abs/2203.15146.
   Original paper copyright (c) 2022 Sam Armon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2203_15146.HalfNFactorialTheta

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Forbidden Divisors, Intersection Basis, and the $\frac{n!}{2}$ and $\frac{n!}{k}$ Theorems

This module establishes the upper bound and exact monomial basis for the intersection of two hook
Artin subspaces, completing the proof of the $\frac{n!}{2}$ and $\frac{n!}{k}$ theorems for hook
shapes in Section 4 of `arXiv:2203.15146v1`:

1. **Forbidden divisors (`badMonomialMu`, `badMonomialRho`)**: constructs $m_S(Y)$ for
   $S \in \mathrm{SF}_>(\mu)$ and $m_T(X)$ for $T \in \mathrm{SF}_>(\rho)$, proves divisibility
   into $\varphi_S$ and $\varphi_T$, proves non-divisibility into every monomial of the opposite
   hook Artin basis, and deduces $\varphi_S \ne \varphi_T$.
2. **Intersection bases (`artinSubspaceInfBasisMu`, `artinSubspaceInfBasisRho`) and $\frac{n!}{2}$
   theorem**: proves vanishing of $\mathrm{SF}_>$-linear combinations in $\mathcal{H}_\mu \cap
   \mathcal{H}_\rho$, establishes $\mathcal{H}_\mu \cap \mathcal{H}_\rho =
   \mathrm{span}(\varphi(\mathrm{SF}_<(\mu)))$, and proves $\dim_{\mathbb{Q}}(\mathcal{H}_\mu
   \cap \mathcal{H}_\rho) = (a + \ell - 1)! / 2$.
3. **Full $\frac{n!}{k}$ theorem for arbitrary hook shapes (`finrank_iInf_cornerArtinSubspace`)**:
   bounds the corner count at $2$, identifies corner deletions with `hookCornerArm` and
   `hookCornerLeg`, proves $\dim_{\mathbb{Q}}(\bigcap_{i = 1}^k \mathcal{H}_{\mu^{(i)}}) = n! / k$,
   and evaluates concrete benchmarks.

## Main declarations

* `Papers.arxiv_2203_15146.badMonomialMu`, `Papers.arxiv_2203_15146.badMonomialRho`,
  `Papers.arxiv_2203_15146.badMonomialMu_eq_prod`,
  `Papers.arxiv_2203_15146.badMonomialMu_dvd_muPhiPoly`,
  `Papers.arxiv_2203_15146.not_badMonomialMu_dvd_rhoPhiPoly`,
  `Papers.arxiv_2203_15146.muPhiPoly_ne_rhoPhiPoly_of_mem_sfGtMu`,
  `Papers.arxiv_2203_15146.rhoPhiPoly_ne_muPhiPoly_of_mem_sfGtRho`
* `Papers.arxiv_2203_15146.eq_zero_of_sum_sfGtMu_mem_inf`,
  `Papers.arxiv_2203_15146.eq_zero_of_sum_sfGtRho_mem_inf`,
  `Papers.arxiv_2203_15146.artinSubspace_inf_eq_span_sfLtMu`,
  `Papers.arxiv_2203_15146.artinSubspaceInfBasisMu`,
  `Papers.arxiv_2203_15146.artinSubspaceInfBasisRho`,
  `Papers.arxiv_2203_15146.finrank_artinSubspace_inf_le_half_factorial`,
  `Papers.arxiv_2203_15146.finrank_artinSubspace_inf_eq_half_factorial`,
  `Papers.arxiv_2203_15146.two_mul_finrank_artinSubspace_inf_eq_factorial`
* `Papers.arxiv_2203_15146.erase_hookDiagram_corner`,
  `Papers.arxiv_2203_15146.cornerArtinSubspace`,
  `Papers.arxiv_2203_15146.finrank_iInf_cornerArtinSubspace`,
  `Papers.arxiv_2203_15146.mul_finrank_iInf_cornerArtinSubspace`

## Source correspondence

* Section 4 (, lines 298–312, 597–650 of `half-n-fact-hooks-short.tex`,
  `arXiv:2203.15146v1`):
  - Conjecture 4.1 for hook shapes: `erase_hookDiagram_corner`,
    `finrank_iInf_cornerArtinSubspace`, `mul_finrank_iInf_cornerArtinSubspace`.
  - Theorem 4.1: `finrank_artinSubspace_inf_eq_half_factorial`,
    `two_mul_finrank_artinSubspace_inf_eq_factorial`.
  - Lemma 4.1: `badMonomialMu`, `badMonomialRho`, `badMonomialMu_dvd_muPhiPoly`,
    `not_badMonomialMu_dvd_rhoPhiPoly`, `muPhiPoly_ne_rhoPhiPoly_of_mem_sfGtMu`,
    `rhoPhiPoly_ne_muPhiPoly_of_mem_sfGtRho`.
  - Theorem 4.3: `eq_zero_of_sum_sfGtMu_mem_inf`,
    `eq_zero_of_sum_sfGtRho_mem_inf`, `artinSubspace_inf_eq_span_sfLtMu`,
    `artinSubspaceInfBasisMu`, `artinSubspaceInfBasisRho`,
    `finrank_artinSubspace_inf_le_half_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15146

section UpperBoundAndMainTheorem

private lemma monomial_one_dvd_monomial_one_iff {σ : Type*} (e₁ e₂ : σ →₀ ℕ) :
    (MvPolynomial.monomial e₁ (1 : ℚ)) ∣ (MvPolynomial.monomial e₂ (1 : ℚ)) ↔ e₁ ≤ e₂ := by
  classical
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨q, hq⟩
    have hmul : MvPolynomial.monomial e₁ (1 : ℚ) * q =
        ∑ m ∈ q.support, MvPolynomial.monomial (e₁ + m) (q.coeff m) := by
      conv_lhs => rw [q.as_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have hc : (∑ m ∈ q.support,
        (MvPolynomial.monomial (e₁ + m) (q.coeff m)).coeff e₂) = 1 := by
      rw [← MvPolynomial.coeff_sum, ← hmul, ← hq, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    obtain ⟨m, _, hm_ne⟩ : ∃ m ∈ q.support,
        (MvPolynomial.monomial (e₁ + m) (q.coeff m)).coeff e₂ ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero hall] at hc; exact zero_ne_one hc
    rw [MvPolynomial.coeff_monomial] at hm_ne
    by_cases heq : e₁ + m = e₂
    · intro v; have hv := Finsupp.ext_iff.mp heq v; rw [Finsupp.add_apply] at hv; omega
    · rw [ite_eq_right heq] at hm_ne; exact absurd rfl hm_ne
  · have hadd : e₁ + (e₂ - e₁) = e₂ := by
      ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have := hle v; omega
    exact ⟨MvPolynomial.monomial (e₂ - e₁) 1, by
      rw [MvPolynomial.monomial_mul_monomial, one_mul, hadd]⟩

private lemma prod_X_monomial {ι σ : Type*} [DecidableEq σ] (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial σ ℚ)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 ∧
    ∀ w : σ, (∑ i ∈ s, Finsupp.single (f i) (1 : ℕ)) w = (s.filter (fun i ↦ f i = w)).card := by
  classical
  refine ⟨?_, fun w ↦ ?_⟩
  · induction s using Finset.induction_on with
    | empty => simp
    | insert x s hxs ih =>
      rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  · induction s using Finset.induction_on with
    | empty => simp
    | insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finsupp.coe_add, Pi.add_apply, ih, Finset.filter_insert]
      by_cases hxw : f x = w
      · rw [ite_eq_left hxw, Finset.card_insert_of_notMem (by simp [hxs]),
          Finsupp.single_apply, ite_eq_left hxw, add_comm]
      · rw [ite_eq_right hxw, Finsupp.single_apply, ite_eq_right hxw, zero_add]

/-! #### Forbidden Divisor $m_S(Y)$ for $S \in \mathrm{SF}_>(\mu)$ -/

/-- Set of labels occurring in row $0$ of `S : HookFilling a (ℓ - 1)`. -/
def muRowSet {a ℓ : ℕ} (ha : 2 ≤ a) (S : HookFilling a (ℓ - 1)) : Finset (Fin (a + (ℓ - 1))) :=
  (Finset.univ : Finset (Fin a)).image (fun q ↦ S (rowCell (by omega) q))

/-- Labels in row $0$ of `S` strictly less than $S_{0, 0}$ and distinct from $S_{0, a - 1}$. -/
def muRowLtSet {a ℓ : ℕ} (ha : 2 ≤ a) (S : HookFilling a (ℓ - 1)) : Finset (Fin (a + (ℓ - 1))) :=
  (muRowSet ha S).filter (fun t ↦
    t < S (rowCell (by omega) ⟨0, by omega⟩) ∧ t ≠ S (rowCell (by omega) ⟨a - 1, by omega⟩))

/-- Subset of `muRowLtSet ha S` strictly greater than $S_{0, a - 1}$. -/
def muRowMidSet {a ℓ : ℕ} (ha : 2 ≤ a) (S : HookFilling a (ℓ - 1)) : Finset (Fin (a + (ℓ - 1))) :=
  (muRowLtSet ha S).filter (fun t ↦ S (rowCell (by omega) ⟨a - 1, by omega⟩) < t)

/-- Exponent vector of the forbidden monomial $m_S(Y)$ for `S ∈ sfGtMu ha`. -/
noncomputable def badExpMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (_hS : S ∈ sfGtMu ha) :
    (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) →₀ ℕ :=
  let e := finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)
  let r := S (rowCell (by omega) ⟨a - 1, by omega⟩)
  Finsupp.equivFunOnFinite.symm <| Sum.elim (fun _ ↦ 0) fun y ↦
    if y = e r then a - (muRowLtSet ha S).card - 1 + (muRowMidSet ha S).card
    else if e.symm y ∈ muRowLtSet ha S then 1 else 0

@[simp] theorem badExpMu_inl {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) (x : Fin (a + ℓ - 1)) :
    badExpMu ha hℓ hS (.inl x) = 0 := by rfl

@[simp] theorem badExpMu_inr {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) (y : Fin (a + ℓ - 1)) :
    badExpMu ha hℓ hS (.inr y) =
      let e := finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)
      if y = e (S (rowCell (by omega) ⟨a - 1, by omega⟩)) then
        a - (muRowLtSet ha S).card - 1 + (muRowMidSet ha S).card
      else if e.symm y ∈ muRowLtSet ha S then 1 else 0 := by rfl

/-- Forbidden monomial $m_S(Y) = y_r^{a - k_0 - 1 + j} \prod_{t \in T_<} y_t$ associated to
`S ∈ sfGtMu ha`. -/
noncomputable def badMonomialMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) :
    MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ :=
  MvPolynomial.monomial (badExpMu ha hℓ hS) 1

/-- Explicit product formula $m_S(Y) = y_r^{a - k_0 - 1 + j} \prod_{t \in T_<} y_t$. -/
theorem badMonomialMu_eq_prod {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) :
    let e := finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)
    let r := S (rowCell (by omega) ⟨a - 1, by omega⟩)
    badMonomialMu ha hℓ hS =
      MvPolynomial.X (.inr (e r)) ^
          (a - (muRowLtSet ha S).card - 1 + (muRowMidSet ha S).card) *
        ∏ t ∈ muRowLtSet ha S, MvPolynomial.X (.inr (e t)) := by
  classical
  intro e r
  obtain ⟨hp1, hp2⟩ := prod_X_monomial (muRowLtSet ha S)
    (fun t ↦ (Sum.inr (e t) : Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)))
  rw [badMonomialMu, hp1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul]
  refine congrArg (fun d ↦ MvPolynomial.monomial d 1) ?_
  ext (x | y)
  · rw [Finsupp.coe_add, Pi.add_apply, hp2]; simp
  · rw [Finsupp.coe_add, Pi.add_apply, hp2, badExpMu_inr, Finsupp.single_apply]
    change (if y = e r then _ else if e.symm y ∈ muRowLtSet ha S then 1 else 0) =
      (if Sum.inr (e r) = (Sum.inr y : Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) then _ else 0) +
        ((muRowLtSet ha S).filter (fun t ↦
          (Sum.inr (e t) : Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) = Sum.inr y)).card
    simp only [Sum.inr.injEq]
    by_cases hyr : y = e r
    · subst hyr
      have hemp : (muRowLtSet ha S).filter (fun t ↦ e t = e r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t ht heq ↦
          (Finset.mem_filter.mp ht).2.2 (e.injective heq)
      rw [ite_eq_left rfl, ite_eq_left rfl, hemp, Finset.card_empty, add_zero]
    · rw [ite_eq_right hyr, ite_eq_right (Ne.symm hyr), zero_add]
      by_cases hmem : e.symm y ∈ muRowLtSet ha S
      · have hsing : (muRowLtSet ha S).filter (fun t ↦ e t = y) = {e.symm y} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, ht⟩ ↦ by rw [← ht, e.symm_apply_apply],
            fun ht ↦ ⟨ht ▸ hmem, by rw [ht, e.apply_symm_apply]⟩⟩
        rw [ite_eq_left hmem, hsing, Finset.card_singleton]
      · have hemp : (muRowLtSet ha S).filter (fun t ↦ e t = y) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun t ht heq ↦
            hmem (by rw [← heq, e.symm_apply_apply]; exact ht)
        rw [ite_eq_right hmem, hemp, Finset.card_empty]

private lemma one_le_sub_muRowLtSet_card {a ℓ : ℕ} (ha : 2 ≤ a)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) :
    1 ≤ a - (muRowLtSet ha S).card - 1 ∧
      rowInvCount (by omega) S (S (rowCell (by omega) ⟨a - 1, by omega⟩)) =
        a - (muRowLtSet ha S).card - 1 + (muRowMidSet ha S).card := by
  classical
  let u₀ := S (rowCell (by omega) ⟨0, by omega⟩)
  let r := S (rowCell (by omega) ⟨a - 1, by omega⟩)
  have hru : r < u₀ := mem_sfGtMu_iff.mp hS
  let tGe := (muRowSet ha S).filter (fun t ↦ u₀ ≤ t)
  have hu₀_mem : u₀ ∈ tGe := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, le_rfl⟩
  have hpart : insert r (muRowLtSet ha S ∪ tGe) = muRowSet ha S := by
    ext t; simp only [Finset.mem_insert, Finset.mem_union, muRowLtSet, tGe, Finset.mem_filter]
    refine ⟨?_, fun ht ↦ ?_⟩
    · rintro (rfl | ⟨ht, _, _⟩ | ⟨ht, _⟩)
      · exact Finset.mem_image.mpr ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ht
      · exact ht
    · by_cases htr : t = r
      · exact Or.inl htr
      · exact if htu : t < u₀ then Or.inr (Or.inl ⟨ht, htu, htr⟩)
          else Or.inr (Or.inr ⟨ht, le_of_not_gt htu⟩)
  have hdisj1 : Disjoint (muRowLtSet ha S) tGe := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
  have hr_not : r ∉ muRowLtSet ha S ∪ tGe := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (Finset.mem_filter.mp h1).2.2 rfl
    · exact not_lt_of_ge (Finset.mem_filter.mp h2).2 hru
  have hrow_card : (muRowSet ha S).card = a := by
    rw [muRowSet, Finset.card_image_of_injective _
      (fun _ _ h ↦ rowCell_injective (by omega) (S.injective h)), Finset.card_fin]
  have hcard_sum : (muRowLtSet ha S).card + tGe.card + 1 = a := by
    have hc := congrArg Finset.card hpart
    rwa [Finset.card_insert_of_notMem hr_not, Finset.card_union_of_disjoint hdisj1,
      hrow_card] at hc
  have htGe_pos : 1 ≤ tGe.card := Finset.card_pos.mpr ⟨u₀, hu₀_mem⟩
  have hcount : rowInvCount (by omega) S r = (muRowMidSet ha S ∪ tGe).card := by
    rw [rowInvCount_def]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨t, r'⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
      rcases (mem_rowInv_iff (by omega)).mp hmem with ⟨hlt, j₁, _, _, h1, _⟩
      have ht_row : t ∈ muRowSet ha S := Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, h1⟩
      exact if htu : t < u₀ then Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨ht_row, htu, ne_of_gt hlt⟩, hlt⟩)
        else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht_row, le_of_not_gt htu⟩)
    · rintro ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ h
      exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    · intro t ht
      have ⟨ht_row, hrt⟩ : t ∈ muRowSet ha S ∧ r < t := by
        rcases Finset.mem_union.mp ht with hmid | hge
        · exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hmid).1).1,
            (Finset.mem_filter.mp hmid).2⟩
        · exact ⟨(Finset.mem_filter.mp hge).1, lt_of_lt_of_le hru (Finset.mem_filter.mp hge).2⟩
      obtain ⟨q, _, hq_eq⟩ := Finset.mem_image.mp ht_row
      have hq_lt : q < ⟨a - 1, by omega⟩ := by
        by_contra hge
        have hq_ge : a - 1 ≤ q.1 := by
          have : ¬ q.1 < a - 1 := by simpa [Fin.lt_def] using hge
          omega
        have hq_end : q = ⟨a - 1, by omega⟩ := by
          apply Fin.ext; dsimp; have := q.2; omega
        rw [hq_end] at hq_eq; exact (ne_of_gt hrt) hq_eq.symm
      exact ⟨(t, r), Finset.mem_filter.mpr ⟨(mem_rowInv_iff (by omega)).mpr
        ⟨hrt, q, ⟨a - 1, by omega⟩, hq_lt, hq_eq, rfl⟩, rfl⟩, rfl⟩
  have hdisj_mid : Disjoint (muRowMidSet ha S) tGe :=
    Disjoint.mono_left (Finset.filter_subset _ _) hdisj1
  have hu : (muRowMidSet ha S ∪ tGe).card = (muRowMidSet ha S).card + tGe.card :=
    Finset.card_union_of_disjoint hdisj_mid
  rw [hcount, hu]
  exact ⟨by omega, by omega⟩

/-- For `S ∈ sfGtMu ha`, `badMonomialMu ha hℓ hS` divides `muPhiPoly ha hℓ S`. -/
theorem badMonomialMu_dvd_muPhiPoly {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) :
    badMonomialMu ha hℓ hS ∣ muPhiPoly ha hℓ S := by
  rw [badMonomialMu, muPhiPoly_eq_monomial, monomial_one_dvd_monomial_one_iff]
  obtain ⟨_, hr_cnt⟩ := one_le_sub_muRowLtSet_card ha hS
  let e := finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)
  rintro (d | y)
  · simp
  · rw [badExpMu_inr, muPhiExp_def, phiExpOfCard_inr]
    dsimp only
    split_ifs with hyr hmem
    · rw [hyr, Equiv.symm_apply_apply, hr_cnt]
    · obtain ⟨ht_row, htu, _⟩ := Finset.mem_filter.mp hmem
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht_row
      have hq_pos : (⟨0, by omega⟩ : Fin a) < q := by
        by_contra h0
        have hq_le : q.1 ≤ 0 := by simpa [Fin.lt_def] using h0
        have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hq0] at hq; exact (ne_of_lt htu) hq.symm
      rw [rowInvCount_def]
      exact Finset.card_pos.mpr ⟨(S (rowCell (by omega) ⟨0, by omega⟩), e.symm y),
        Finset.mem_filter.mpr ⟨(mem_rowInv_iff (by omega)).mpr
          ⟨htu, ⟨0, by omega⟩, q, hq_pos, rfl, hq⟩, rfl⟩⟩
    · exact Nat.zero_le _

/-- For `S ∈ sfGtMu ha`, `badMonomialMu ha hℓ hS` does not divide `rhoPhiPoly ha T` for any
`T : HookFilling (a - 1) ℓ`. -/
theorem not_badMonomialMu_dvd_rhoPhiPoly {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) (T : HookFilling (a - 1) ℓ) :
    ¬ (badMonomialMu ha hℓ hS ∣ rhoPhiPoly ha T) := by
  classical
  rw [badMonomialMu, rhoPhiPoly_eq_monomial, monomial_one_dvd_monomial_one_iff]
  intro hle
  obtain ⟨hpos_ge, _⟩ := one_le_sub_muRowLtSet_card ha hS
  let eMu : Fin (a + (ℓ - 1)) ≃o Fin (a + ℓ - 1) := Fin.castOrderIso (by omega)
  let eRho : Fin ((a - 1) + ℓ) ≃o Fin (a + ℓ - 1) := Fin.castOrderIso (by omega)
  let r' : Fin (a + ℓ - 1) := eMu (S (rowCell (by omega) ⟨a - 1, by omega⟩))
  let tLt' : Finset (Fin (a + ℓ - 1)) := (muRowLtSet ha S).map eMu.toEmbedding
  let rowT : Finset (Fin (a + ℓ - 1)) :=
    (Finset.univ : Finset (Fin (a - 1))).image (fun q ↦ eRho (T (rowCell (by omega) q)))
  have hrowT_card : rowT.card = a - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      rowCell_injective (by omega) (T.injective (eRho.injective h))), Finset.card_fin]
  have hmem_rowT : ∀ y : Fin (a + ℓ - 1), 0 < rhoPhiExp ha T (.inr y) → y ∈ rowT := by
    intro y hy
    rw [rhoPhiExp_def, phiExpOfCard_inr, rowInvCount_def, Finset.card_pos] at hy
    obtain ⟨⟨t₀, r₀⟩, hp⟩ := hy
    rcases Finset.mem_filter.mp hp with ⟨hinv, hr₀⟩
    rcases (mem_rowInv_iff (by omega)).mp hinv with ⟨_, _, q₂, _, _, h2⟩
    refine Finset.mem_image.mpr ⟨q₂, Finset.mem_univ _, ?_⟩
    change finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1) (T (rowCell (by omega) q₂)) = y
    rw [h2, hr₀, Equiv.apply_symm_apply]
  have hbad_r' : badExpMu ha hℓ hS (.inr r') =
      a - (muRowLtSet ha S).card - 1 + (muRowMidSet ha S).card := by
    rw [badExpMu_inr]; exact ite_eq_left rfl
  have hr'_in : r' ∈ rowT := hmem_rowT r' (by have h := hle (.inr r'); omega)
  have htLt'_sub : tLt' ⊆ rowT := by
    intro y hy; rcases Finset.mem_map.mp hy with ⟨t, ht, rfl⟩
    apply hmem_rowT
    have hne : eMu t ≠ finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)
        (S (rowCell (by omega) ⟨a - 1, by omega⟩)) := fun h ↦
      (Finset.mem_filter.mp ht).2.2 (eMu.injective (Fin.ext (congrArg Fin.val h)))
    have hsymm : (finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)).symm (eMu t) = t :=
      Fin.ext rfl
    have hbad : badExpMu ha hℓ hS (.inr (eMu t)) = 1 := by
      rw [badExpMu_inr]; dsimp only
      rw [ite_eq_right hne, hsymm, ite_eq_left ht]
    have hle_t := hle (.inr (eMu t))
    exact lt_of_lt_of_le (by rw [hbad]; exact Nat.zero_lt_one) hle_t
  let rowGt : Finset (Fin (a + ℓ - 1)) := rowT.filter (fun z ↦ r' < z)
  have hdeg_le : a - (muRowLtSet ha S).card - 1 + (muRowMidSet ha S).card ≤ rowGt.card := by
    refine (hbad_r' ▸ hle (.inr r')).trans ?_
    rw [rhoPhiExp_def, phiExpOfCard_inr, rowInvCount_def]
    refine Finset.card_le_card_of_injOn (fun p ↦ eRho p.1) ?_ ?_
    · rintro ⟨t₀, r₀⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hinv, rfl⟩
      rcases (mem_rowInv_iff (by omega)).mp hinv with ⟨hlt, q₁, _, _, h1', _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q₁, Finset.mem_univ _, h1' ▸ rfl⟩, ?_⟩
      have hr'eq : r' = eRho ((finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)).symm r') :=
        Fin.ext (by simp [eRho])
      rw [hr'eq, eRho.lt_iff_lt]; exact hlt
    · rintro ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ heq
      exact Prod.ext (eRho.injective heq)
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
  have hinter_le : (rowGt ∩ tLt').card ≤ (muRowMidSet ha S).card := by
    refine (Finset.card_le_card (s := rowGt ∩ tLt')
      (t := (muRowMidSet ha S).map eMu.toEmbedding) fun z hz ↦ ?_).trans (by rw [Finset.card_map])
    rcases Finset.mem_inter.mp hz with ⟨hz_gt, hz_lt⟩
    rcases Finset.mem_map.mp hz_lt with ⟨t, ht, rfl⟩
    exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr
      ⟨ht, eMu.lt_iff_lt.mp (Finset.mem_filter.mp hz_gt).2⟩, rfl⟩
  have hsdiff_card : a - (muRowLtSet ha S).card - 1 ≤ (rowGt \ tLt').card := by
    have := Finset.card_inter_add_card_sdiff rowGt tLt'; omega
  have hr'_not : r' ∉ tLt' ∪ (rowGt \ tLt') := by
    refine Finset.notMem_union.mpr ⟨fun hm ↦ ?_, fun hm ↦
      lt_irrefl r' (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2⟩
    rcases Finset.mem_map.mp hm with ⟨t, ht, heq⟩
    exact (Finset.mem_filter.mp ht).2.2 (eMu.injective heq)
  have hunion_sub : insert r' (tLt' ∪ (rowGt \ tLt')) ⊆ rowT := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hr'_in
    · exact (Finset.mem_union.mp hz').elim (fun h1 ↦ htLt'_sub h1)
        (fun h2 ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1)
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_insert_of_notMem hr'_not, Finset.card_union_of_disjoint disjoint_sdiff_self_right,
    Finset.card_map, hrowT_card] at hcard_le
  omega

/-- First separation property: for any `S ∈ sfGtMu ha`, `muPhiPoly ha hℓ S ≠ rhoPhiPoly ha T`
for all `T : HookFilling (a - 1) ℓ`. -/
theorem muPhiPoly_ne_rhoPhiPoly_of_mem_sfGtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfGtMu ha) (T : HookFilling (a - 1) ℓ) :
    muPhiPoly ha hℓ S ≠ rhoPhiPoly ha T := fun heq ↦
  not_badMonomialMu_dvd_rhoPhiPoly ha hℓ hS T (heq ▸ badMonomialMu_dvd_muPhiPoly ha hℓ hS)

/-! #### Forbidden Divisor $m_T(X)$ for $T \in \mathrm{SF}_>(\rho)$ -/

/-- Set of labels occurring in column $0$ of `T : HookFilling (a - 1) ℓ`. -/
def rhoColSet {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) : Finset (Fin ((a - 1) + ℓ)) :=
  (Finset.univ : Finset (Fin (ℓ + 1))).image (fun i ↦ T (colCell (by omega) i))

/-- Labels in column $0$ of `T` strictly greater than $T_{0, 0}$ and distinct from $T_{\ell, 0}$. -/
def rhoColGtSet {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) : Finset (Fin ((a - 1) + ℓ)) :=
  (rhoColSet ha T).filter (fun c ↦
    T (colCell (by omega) 0) < c ∧ c ≠ T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩))

/-- Subset of `rhoColGtSet ha T` strictly less than $T_{\ell, 0}$. -/
def rhoColMidSet {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) : Finset (Fin ((a - 1) + ℓ)) :=
  (rhoColGtSet ha T).filter (fun c ↦ c < T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩))

/-- Exponent vector of the forbidden monomial $m_T(X)$ for `T ∈ sfGtRho ha`. -/
noncomputable def badExpRho {a ℓ : ℕ} (ha : 2 ≤ a) (_hℓ : 1 ≤ ℓ)
    {T : HookFilling (a - 1) ℓ} (_hT : T ∈ sfGtRho ha) :
    (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) →₀ ℕ :=
  let e := finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)
  let d := T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩)
  Finsupp.equivFunOnFinite.symm <| Sum.elim
    (fun x ↦
      if x = e d then ℓ - (rhoColGtSet ha T).card + (rhoColMidSet ha T).card
      else if e.symm x ∈ rhoColGtSet ha T then 1 else 0)
    (fun _ ↦ 0)

@[simp] theorem badExpRho_inl {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {T : HookFilling (a - 1) ℓ} (hT : T ∈ sfGtRho ha) (x : Fin (a + ℓ - 1)) :
    badExpRho ha hℓ hT (.inl x) =
      let e := finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)
      if x = e (T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩)) then
        ℓ - (rhoColGtSet ha T).card + (rhoColMidSet ha T).card
      else if e.symm x ∈ rhoColGtSet ha T then 1 else 0 := by rfl

@[simp] theorem badExpRho_inr {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {T : HookFilling (a - 1) ℓ} (hT : T ∈ sfGtRho ha) (y : Fin (a + ℓ - 1)) :
    badExpRho ha hℓ hT (.inr y) = 0 := by rfl

/-- Forbidden monomial $m_T(X) = x_d^{\ell - k_0 + j} \prod_{c \in C_>} x_c$ associated to
`T ∈ sfGtRho ha`. -/
noncomputable def badMonomialRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {T : HookFilling (a - 1) ℓ} (hT : T ∈ sfGtRho ha) :
    MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ :=
  MvPolynomial.monomial (badExpRho ha hℓ hT) 1

private lemma one_le_sub_rhoColGtSet_card {a ℓ : ℕ} (ha : 2 ≤ a)
    {T : HookFilling (a - 1) ℓ} (hT : T ∈ sfGtRho ha) :
    1 ≤ ℓ - (rhoColGtSet ha T).card ∧
      colInvCount (by omega) T (T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩)) =
        ℓ - (rhoColGtSet ha T).card + (rhoColMidSet ha T).card := by
  classical
  let v₀ := T (colCell (by omega) 0)
  let d := T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩)
  have hvd : v₀ < d := mem_sfGtRho_iff.mp hT
  let cLe := (rhoColSet ha T).filter (fun c ↦ c ≤ v₀)
  have hv₀_mem : v₀ ∈ cLe := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, le_rfl⟩
  have hpart : insert d (rhoColGtSet ha T ∪ cLe) = rhoColSet ha T := by
    ext c; simp only [Finset.mem_insert, Finset.mem_union, rhoColGtSet, cLe, Finset.mem_filter]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro (rfl | ⟨hc, _, _⟩ | ⟨hc, _⟩)
      · exact Finset.mem_image.mpr ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, Finset.mem_univ _, rfl⟩
      · exact hc
      · exact hc
    · by_cases hcd : c = d
      · exact Or.inl hcd
      · exact if hvc : v₀ < c then Or.inr (Or.inl ⟨hc, hvc, hcd⟩)
          else Or.inr (Or.inr ⟨hc, le_of_not_gt hvc⟩)
  have hdisj1 : Disjoint (rhoColGtSet ha T) cLe := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
  have hd_not : d ∉ rhoColGtSet ha T ∪ cLe := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (Finset.mem_filter.mp h1).2.2 rfl
    · exact not_lt_of_ge (Finset.mem_filter.mp h2).2 hvd
  have hcol_card : (rhoColSet ha T).card = ℓ + 1 := by
    rw [rhoColSet, Finset.card_image_of_injective _
      (fun _ _ h ↦ colCell_injective (by omega) (T.injective h)), Finset.card_fin]
  have hcard_sum : (rhoColGtSet ha T).card + cLe.card + 1 = ℓ + 1 := by
    have hc := congrArg Finset.card hpart
    rwa [Finset.card_insert_of_notMem hd_not, Finset.card_union_of_disjoint hdisj1,
      hcol_card] at hc
  have hcLe_pos : 1 ≤ cLe.card := Finset.card_pos.mpr ⟨v₀, hv₀_mem⟩
  have hcount : colInvCount (by omega) T d = (rhoColMidSet ha T ∪ cLe).card := by
    rw [colInvCount_def]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨d', c⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
      rcases (mem_colInv_iff (by omega)).mp hmem with ⟨hlt, i₁, _, _, h1, _⟩
      have hc_col : c ∈ rhoColSet ha T := Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, h1⟩
      exact if hvc : v₀ < c then Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hc_col, hvc, ne_of_lt hlt⟩, hlt⟩)
        else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc_col, le_of_not_gt hvc⟩)
    · rintro ⟨d₁, c₁⟩ hp₁ ⟨d₂, c₂⟩ hp₂ h
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
    · intro c hc
      have ⟨hc_col, hcd⟩ : c ∈ rhoColSet ha T ∧ c < d := by
        rcases Finset.mem_union.mp hc with hmid | hle
        · exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hmid).1).1,
            (Finset.mem_filter.mp hmid).2⟩
        · exact ⟨(Finset.mem_filter.mp hle).1, lt_of_le_of_lt (Finset.mem_filter.mp hle).2 hvd⟩
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hc_col
      have hi_lt : i < ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
        by_contra hge
        have hi_ge : ℓ ≤ i.1 := by
          have : ¬ i.1 < ℓ := by simpa [Fin.lt_def] using hge
          omega
        have hi_end : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
          apply Fin.ext; dsimp; have := i.2; omega
        rw [hi_end] at hi_eq; exact (ne_of_lt hcd) hi_eq.symm
      exact ⟨(d, c), Finset.mem_filter.mpr ⟨(mem_colInv_iff (by omega)).mpr
        ⟨hcd, i, ⟨ℓ, Nat.lt_succ_self ℓ⟩, hi_lt, hi_eq, rfl⟩, rfl⟩, rfl⟩
  have hdisj_mid : Disjoint (rhoColMidSet ha T) cLe :=
    Disjoint.mono_left (Finset.filter_subset _ _) hdisj1
  have hu : (rhoColMidSet ha T ∪ cLe).card = (rhoColMidSet ha T).card + cLe.card :=
    Finset.card_union_of_disjoint hdisj_mid
  rw [hcount, hu]
  exact ⟨by omega, by omega⟩

/-- For `T ∈ sfGtRho ha`, `badMonomialRho ha hℓ hT` divides `rhoPhiPoly ha T`. -/
theorem badMonomialRho_dvd_rhoPhiPoly {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {T : HookFilling (a - 1) ℓ} (hT : T ∈ sfGtRho ha) :
    badMonomialRho ha hℓ hT ∣ rhoPhiPoly ha T := by
  rw [badMonomialRho, rhoPhiPoly_eq_monomial, monomial_one_dvd_monomial_one_iff]
  obtain ⟨_, hd_cnt⟩ := one_le_sub_rhoColGtSet_card ha hT
  let e := finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)
  rintro (x | y)
  · rw [badExpRho_inl, rhoPhiExp_def, phiExpOfCard_inl]
    dsimp only
    split_ifs with hxd hmem
    · rw [hxd, Equiv.symm_apply_apply, hd_cnt]
    · obtain ⟨hc_col, hvc, _⟩ := Finset.mem_filter.mp hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc_col
      have hi_pos : (0 : Fin (ℓ + 1)) < i := by
        by_contra h0
        have hi0 : i = 0 := Fin.ext (by
          have : ¬ (0 : ℕ) < i.1 := Fin.lt_def.not.mp h0
          dsimp; omega)
        rw [hi0] at hi; exact (ne_of_gt hvc) hi.symm
      rw [colInvCount_def]
      exact Finset.card_pos.mpr ⟨(e.symm x, T (colCell (by omega) 0)),
        Finset.mem_filter.mpr ⟨(mem_colInv_iff (by omega)).mpr
          ⟨hvc, 0, i, hi_pos, rfl, hi⟩, rfl⟩⟩
    · exact Nat.zero_le _
  · rw [badExpRho_inr]; exact Nat.zero_le _

/-- For `T ∈ sfGtRho ha`, `badMonomialRho ha hℓ hT` does not divide `muPhiPoly ha hℓ S` for any
`S : HookFilling a (ℓ - 1)`. -/
theorem not_badMonomialRho_dvd_muPhiPoly {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {T : HookFilling (a - 1) ℓ} (hT : T ∈ sfGtRho ha) (S : HookFilling a (ℓ - 1)) :
    ¬ (badMonomialRho ha hℓ hT ∣ muPhiPoly ha hℓ S) := by
  classical
  rw [badMonomialRho, muPhiPoly_eq_monomial, monomial_one_dvd_monomial_one_iff]
  intro hle
  obtain ⟨hpos_le, _⟩ := one_le_sub_rhoColGtSet_card ha hT
  let eMu : Fin (a + (ℓ - 1)) ≃o Fin (a + ℓ - 1) := Fin.castOrderIso (by omega)
  let eRho : Fin ((a - 1) + ℓ) ≃o Fin (a + ℓ - 1) := Fin.castOrderIso (by omega)
  let d' : Fin (a + ℓ - 1) := eRho (T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩))
  let cGt' : Finset (Fin (a + ℓ - 1)) := (rhoColGtSet ha T).map eRho.toEmbedding
  let colS : Finset (Fin (a + ℓ - 1)) :=
    (Finset.univ : Finset (Fin ((ℓ - 1) + 1))).image (fun i ↦ eMu (S (colCell (by omega) i)))
  have hcolS_card : colS.card = ℓ := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      colCell_injective (by omega) (S.injective (eMu.injective h))), Finset.card_fin]; omega
  have hmem_colS : ∀ x : Fin (a + ℓ - 1), 0 < muPhiExp ha hℓ S (.inl x) → x ∈ colS := by
    intro x hx
    rw [muPhiExp_def, phiExpOfCard_inl, colInvCount_def, Finset.card_pos] at hx
    obtain ⟨⟨d₀, c₀⟩, hp⟩ := hx
    rcases Finset.mem_filter.mp hp with ⟨hinv, hd₀⟩
    rcases (mem_colInv_iff (by omega)).mp hinv with ⟨_, _, i₂, _, _, h2⟩
    refine Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, ?_⟩
    change finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1) (S (colCell (by omega) i₂)) = x
    rw [h2, hd₀, Equiv.apply_symm_apply]
  have hbad_d' : badExpRho ha hℓ hT (.inl d') =
      ℓ - (rhoColGtSet ha T).card + (rhoColMidSet ha T).card := by
    rw [badExpRho_inl]; exact ite_eq_left rfl
  have hd'_in : d' ∈ colS := hmem_colS d' (by have h := hle (.inl d'); omega)
  have hcGt'_sub : cGt' ⊆ colS := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨c, hc, rfl⟩
    apply hmem_colS
    have hne : eRho c ≠ finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)
        (T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩)) := fun h ↦
      (Finset.mem_filter.mp hc).2.2 (eRho.injective (Fin.ext (congrArg Fin.val h)))
    have hsymm : (finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)).symm (eRho c) = c :=
      Fin.ext rfl
    have hbad : badExpRho ha hℓ hT (.inl (eRho c)) = 1 := by
      rw [badExpRho_inl]; dsimp only
      rw [ite_eq_right hne, hsymm, ite_eq_left hc]
    have hle_c := hle (.inl (eRho c))
    exact lt_of_lt_of_le (by rw [hbad]; exact Nat.zero_lt_one) hle_c
  let colLt : Finset (Fin (a + ℓ - 1)) := colS.filter (fun z ↦ z < d')
  have hdeg_le : ℓ - (rhoColGtSet ha T).card + (rhoColMidSet ha T).card ≤ colLt.card := by
    refine (hbad_d' ▸ hle (.inl d')).trans ?_
    rw [muPhiExp_def, phiExpOfCard_inl, colInvCount_def]
    refine Finset.card_le_card_of_injOn (fun p ↦ eMu p.2) ?_ ?_
    · rintro ⟨d₀, c₀⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hinv, rfl⟩
      rcases (mem_colInv_iff (by omega)).mp hinv with ⟨hlt, i₁, _, _, h1', _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, h1' ▸ rfl⟩, ?_⟩
      have hd'eq : d' = eMu ((finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)).symm d') :=
        Fin.ext (by simp [eMu])
      rw [hd'eq, eMu.lt_iff_lt]; exact hlt
    · rintro ⟨d₁, c₁⟩ hp₁ ⟨d₂, c₂⟩ hp₂ heq
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        (eMu.injective heq)
  have hinter_le : (colLt ∩ cGt').card ≤ (rhoColMidSet ha T).card := by
    refine (Finset.card_le_card (s := colLt ∩ cGt')
      (t := (rhoColMidSet ha T).map eRho.toEmbedding) fun z hz ↦ ?_).trans (by rw [Finset.card_map])
    rcases Finset.mem_inter.mp hz with ⟨hz_lt, hz_gt⟩
    rcases Finset.mem_map.mp hz_gt with ⟨c, hc, rfl⟩
    exact Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr
      ⟨hc, eRho.lt_iff_lt.mp (Finset.mem_filter.mp hz_lt).2⟩, rfl⟩
  have hsdiff_card : ℓ - (rhoColGtSet ha T).card ≤ (colLt \ cGt').card := by
    have := Finset.card_inter_add_card_sdiff colLt cGt'; omega
  have hd'_not : d' ∉ cGt' ∪ (colLt \ cGt') := by
    refine Finset.notMem_union.mpr ⟨fun hm ↦ ?_, fun hm ↦
      lt_irrefl d' (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2⟩
    rcases Finset.mem_map.mp hm with ⟨c, hc, heq⟩
    exact (Finset.mem_filter.mp hc).2.2 (eRho.injective heq)
  have hunion_sub : insert d' (cGt' ∪ (colLt \ cGt')) ⊆ colS := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hd'_in
    · exact (Finset.mem_union.mp hz').elim (fun h1 ↦ hcGt'_sub h1)
        (fun h2 ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1)
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_insert_of_notMem hd'_not, Finset.card_union_of_disjoint disjoint_sdiff_self_right,
    Finset.card_map, hcolS_card] at hcard_le
  omega

/-- Second separation property: for any `T ∈ sfGtRho ha`, `rhoPhiPoly ha T ≠ muPhiPoly ha hℓ S`
for all `S : HookFilling a (ℓ - 1)`. -/
theorem rhoPhiPoly_ne_muPhiPoly_of_mem_sfGtRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {T : HookFilling (a - 1) ℓ} (hT : T ∈ sfGtRho ha) (S : HookFilling a (ℓ - 1)) :
    rhoPhiPoly ha T ≠ muPhiPoly ha hℓ S := fun heq ↦
  not_badMonomialRho_dvd_muPhiPoly ha hℓ hT S (heq ▸ badMonomialRho_dvd_rhoPhiPoly ha hℓ hT)

/-! #### Vanishing of $\mathrm{SF}_>$-Linear Combinations and Explicit Intersection Bases -/

/-- No nontrivial $\mathbb{Q}$-linear combination of `{muPhiPoly ha hℓ S : S ∈ sfGtMu ha}` lies in
`muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha`. -/
theorem eq_zero_of_sum_sfGtMu_mem_inf {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (c : HookFilling a (ℓ - 1) → ℚ)
    (hmem : (∑ S ∈ sfGtMu ha, c S • muPhiPoly ha hℓ S) ∈
      muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) :
    ∀ S ∈ sfGtMu ha, c S = 0 := by
  classical
  have hrho := hmem.2
  rw [rhoArtinSubspace_eq_span, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hrho
  obtain ⟨d, hd⟩ := hrho
  intro S₀ hS₀
  have hcoeff := congrArg (fun p ↦ p.coeff (muPhiExp ha hℓ S₀)) hd
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
  have hlhs : (∑ T : HookFilling (a - 1) ℓ,
      (d T • rhoPhiPoly ha T).coeff (muPhiExp ha hℓ S₀)) = 0 :=
    Finset.sum_eq_zero fun T _ ↦ by
      have hne_exp : rhoPhiExp ha T ≠ muPhiExp ha hℓ S₀ := fun he ↦
        muPhiPoly_ne_rhoPhiPoly_of_mem_sfGtMu ha hℓ hS₀ T
          (by rw [muPhiPoly_eq_monomial, rhoPhiPoly_eq_monomial, he])
      rw [rhoPhiPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_right hne_exp]
  have hrhs : (∑ S ∈ sfGtMu ha,
      (c S • muPhiPoly ha hℓ S).coeff (muPhiExp ha hℓ S₀)) = c S₀ := by
    rw [Finset.sum_eq_single S₀]
    · rw [muPhiPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro S _ hne
      have hne_exp : muPhiExp ha hℓ S ≠ muPhiExp ha hℓ S₀ := fun he ↦
        hne (muPhiExp_injective ha hℓ he)
      rw [muPhiPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_right hne_exp]
    · intro hnot; exact absurd hS₀ hnot
  rw [hlhs, hrhs] at hcoeff; exact hcoeff.symm

/-- No nontrivial $\mathbb{Q}$-linear combination of `{rhoPhiPoly ha T : T ∈ sfGtRho ha}` lies in
`muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha`. -/
theorem eq_zero_of_sum_sfGtRho_mem_inf {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (d : HookFilling (a - 1) ℓ → ℚ)
    (hmem : (∑ T ∈ sfGtRho ha, d T • rhoPhiPoly ha T) ∈
      muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) :
    ∀ T ∈ sfGtRho ha, d T = 0 := by
  classical
  have hmu := hmem.1
  rw [muArtinSubspace_eq_span, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hmu
  obtain ⟨c, hc⟩ := hmu
  intro T₀ hT₀
  have hcoeff := congrArg (fun p ↦ p.coeff (rhoPhiExp ha T₀)) hc
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
  have hlhs : (∑ S : HookFilling a (ℓ - 1),
      (c S • muPhiPoly ha hℓ S).coeff (rhoPhiExp ha T₀)) = 0 :=
    Finset.sum_eq_zero fun S _ ↦ by
      have hne_exp : muPhiExp ha hℓ S ≠ rhoPhiExp ha T₀ := fun he ↦
        rhoPhiPoly_ne_muPhiPoly_of_mem_sfGtRho ha hℓ hT₀ S
          (by rw [muPhiPoly_eq_monomial, rhoPhiPoly_eq_monomial, he])
      rw [muPhiPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_right hne_exp]
  have hrhs : (∑ T ∈ sfGtRho ha,
      (d T • rhoPhiPoly ha T).coeff (rhoPhiExp ha T₀)) = d T₀ := by
    rw [Finset.sum_eq_single T₀]
    · rw [rhoPhiPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro T _ hne
      have hne_exp : rhoPhiExp ha T ≠ rhoPhiExp ha T₀ := fun he ↦
        hne (rhoPhiExp_injective ha he)
      rw [rhoPhiPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_right hne_exp]
    · intro hnot; exact absurd hT₀ hnot
  rw [hlhs, hrhs] at hcoeff; exact hcoeff.symm

/-- Exact span identity `muArtinSubspace ⊓ rhoArtinSubspace = span(φ(SF_<(μ)))`. -/
theorem artinSubspace_inf_eq_span_sfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha =
      Submodule.span ℚ (((sfLtMu (ℓ := ℓ) ha).image (muPhiPoly ha hℓ) : Set _)) := by
  classical
  refine le_antisymm ?_ (span_sfLtMu_le_artinSubspace_inf ha hℓ)
  intro f hf
  have hf_mu := hf.1
  rw [muArtinSubspace_eq_span, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hf_mu
  obtain ⟨c, rfl⟩ := hf_mu
  have huniv : (Finset.univ : Finset (HookFilling a (ℓ - 1))) = sfLtMu ha ∪ sfGtMu ha := by
    rw [sfGtMu_eq_sdiff ha, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hdisj : Disjoint (sfLtMu (ℓ := ℓ) ha) (sfGtMu ha) := by
    rw [sfGtMu_eq_sdiff ha]; exact disjoint_sdiff_self_right
  have hsplit : (∑ S : HookFilling a (ℓ - 1), c S • muPhiPoly ha hℓ S) =
      (∑ S ∈ sfLtMu ha, c S • muPhiPoly ha hℓ S) + (∑ S ∈ sfGtMu ha, c S • muPhiPoly ha hℓ S) := by
    conv_lhs => rw [huniv]
    exact Finset.sum_union hdisj
  have hlt_span : (∑ S ∈ sfLtMu ha, c S • muPhiPoly ha hℓ S) ∈
      Submodule.span ℚ (((sfLtMu (ℓ := ℓ) ha).image (muPhiPoly ha hℓ) : Set _)) :=
    Submodule.sum_mem _ fun S hS ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hS))
  have hgt_inf : (∑ S ∈ sfGtMu ha, c S • muPhiPoly ha hℓ S) ∈
      muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha := by
    have hsub := Submodule.sub_mem _ hf (span_sfLtMu_le_artinSubspace_inf ha hℓ hlt_span)
    rwa [hsplit, add_sub_cancel_left] at hsub
  have hc0 := eq_zero_of_sum_sfGtMu_mem_inf ha hℓ c hgt_inf
  have hgt0 : (∑ S ∈ sfGtMu ha, c S • muPhiPoly ha hℓ S) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by rw [hc0 S hS, zero_smul]
  rw [hsplit, hgt0, add_zero]; exact hlt_span

/-- Exact span identity `muArtinSubspace ⊓ rhoArtinSubspace = span(φ(SF_<(ρ)))`. -/
theorem artinSubspace_inf_eq_span_sfLtRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha =
      Submodule.span ℚ (((sfLtRho (ℓ := ℓ) ha).image (rhoPhiPoly ha) : Set _)) := by
  rw [artinSubspace_inf_eq_span_sfLtMu ha hℓ, image_muPhiPoly_sfLtMu_eq ha hℓ]

private lemma linearIndependent_muPhiPoly_sfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    LinearIndependent ℚ (fun S : ↥(sfLtMu (ℓ := ℓ) ha) ↦ muPhiPoly ha hℓ S.1) := by
  have hfun : (fun S : ↥(sfLtMu (ℓ := ℓ) ha) ↦ muPhiPoly ha hℓ S.1) =
      fun S : ↥(sfLtMu (ℓ := ℓ) ha) ↦
        phiPolyOfCard (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) S.1 :=
    funext fun S ↦ muPhiPoly_def ha hℓ S.1
  rw [hfun]
  exact (linearIndependent_phiPolyOfCard (by omega : 1 ≤ a)
    (by omega : a + (ℓ - 1) = a + ℓ - 1)).comp Subtype.val Subtype.val_injective

private lemma span_range_muPhiPoly_sfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Submodule.span ℚ (Set.range fun S : ↥(sfLtMu (ℓ := ℓ) ha) ↦ muPhiPoly ha hℓ S.1) =
      muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha := by
  classical
  rw [artinSubspace_inf_eq_span_sfLtMu ha hℓ]
  congr 1; ext p
  simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Subtype.exists]
  exact ⟨fun ⟨S, hS, hp⟩ ↦ ⟨S, hS, hp⟩, fun ⟨S, hS, hp⟩ ↦ ⟨S, hS, hp⟩⟩

/-- Explicit Artin monomial $\mathbb{Q}$-basis of `muArtinSubspace ⊓ rhoArtinSubspace` indexed by
`↥(sfLtMu ha)`. -/
noncomputable def artinSubspaceInfBasisMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Module.Basis ↥(sfLtMu (ℓ := ℓ) ha) ℚ
      ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) :=
  (Module.Basis.span (linearIndependent_muPhiPoly_sfLtMu ha hℓ)).map
    (LinearEquiv.ofEq _ _ (span_range_muPhiPoly_sfLtMu ha hℓ))

@[simp, grind =] theorem coe_artinSubspaceInfBasisMu_apply {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    ((artinSubspaceInfBasisMu ha hℓ S :
      ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha)) :
      MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ) = muPhiPoly ha hℓ S.1 := by
  rw [artinSubspaceInfBasisMu, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- Explicit Artin monomial $\mathbb{Q}$-basis of `muArtinSubspace ⊓ rhoArtinSubspace` indexed by
`↥(sfLtRho ha)`. -/
noncomputable def artinSubspaceInfBasisRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Module.Basis ↥(sfLtRho (ℓ := ℓ) ha) ℚ
      ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) :=
  (artinSubspaceInfBasisMu ha hℓ).reindex (thetaEquiv ha hℓ)

@[simp, grind =] theorem coe_artinSubspaceInfBasisRho_apply {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (T : ↥(sfLtRho (ℓ := ℓ) ha)) :
    ((artinSubspaceInfBasisRho ha hℓ T :
      ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha)) :
      MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ) = rhoPhiPoly ha T.1 := by
  rw [artinSubspaceInfBasisRho, Module.Basis.reindex_apply, coe_artinSubspaceInfBasisMu_apply,
    muPhiPoly_eq_rhoPhiPoly_thetaMap]
  have h := (thetaEquiv ha hℓ).apply_symm_apply T
  rw [thetaEquiv_apply] at h; rw [h]

/-- Upper bound $\dim_{\mathbb{Q}}(\mathcal{H}_\mu \cap \mathcal{H}_\rho) \le
\frac{(a + \ell - 1)!}{2}$ on the intersection of the two hook Artin subspaces. -/
theorem finrank_artinSubspace_inf_le_half_factorial {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Module.finrank ℚ ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) ≤
      (a + ℓ - 1).factorial / 2 := by
  rw [Module.finrank_eq_card_basis (artinSubspaceInfBasisMu ha hℓ), Fintype.card_coe,
    card_sfLtMu ha hℓ]

/-- The $\frac{n!}{2}$ theorem for hook shapes under standard Lean axioms: for $2 \le a$ and
$1 \le \ell$ ($\mu = (a, 1^{\ell - 1})$, $\rho = (a - 1, 1^\ell)$, $n = a + \ell - 1$), the
intersection of the two hook Artin subspaces has $\mathbb{Q}$-dimension $(a + \ell - 1)! / 2$. -/
theorem finrank_artinSubspace_inf_eq_half_factorial {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Module.finrank ℚ ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) =
      (a + ℓ - 1).factorial / 2 :=
  le_antisymm (finrank_artinSubspace_inf_le_half_factorial ha hℓ)
    (half_factorial_le_finrank_artinSubspace_inf ha hℓ)

/-- Remainder-free form of the $\frac{n!}{2}$ theorem for hook shapes:
`2 * finrank ℚ (muArtinSubspace ⊓ rhoArtinSubspace) = (a + ℓ - 1).factorial`. -/
theorem two_mul_finrank_artinSubspace_inf_eq_factorial {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    2 * Module.finrank ℚ ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) =
      (a + ℓ - 1).factorial := by
  rw [finrank_artinSubspace_inf_eq_half_factorial ha hℓ,
    Nat.mul_div_cancel' (two_dvd_factorial_hook ha hℓ)]

/-! #### Full $\frac{n!}{k}$ Resolution for Arbitrary Hook Shapes -/

/-- Every hook Young diagram `hookDiagram a ℓ` has at most $2$ removable corners. -/
theorem card_corners_hookDiagram_le_two (a ℓ : ℕ) :
    (hookDiagram a ℓ).corners.card ≤ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · have hemp : (⊥ : YoungDiagram).corners = ∅ := by
      ext x; simp [YoungDiagram.mem_corners, YoungDiagram.isCorner_def]
    simp [hemp]
  · have hsub : (hookDiagram a ℓ).corners ⊆ {(0, a - 1), (ℓ, 0)} := by
      rintro ⟨i, j⟩ hc
      rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_hookDiagram_iff ha1,
        mem_hookDiagram_iff ha1, mem_hookDiagram_iff ha1] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma two_le_arm_and_one_le_leg_of_two_le_corners {a ℓ : ℕ} (ha : 1 ≤ a)
    (h2 : 2 ≤ (hookDiagram a ℓ).corners.card) : 2 ≤ a ∧ 1 ≤ ℓ := by
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have ha_eq : a = 1 := by omega
    subst ha_eq
    have hsub : (hookDiagram 1 ℓ).corners ⊆ {(ℓ, 0)} := by
      rintro ⟨i, j⟩ hc
      rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_hookDiagram_iff le_rfl,
        mem_hookDiagram_iff le_rfl, mem_hookDiagram_iff le_rfl] at hc
      simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
    have hle1 : (hookDiagram 1 ℓ).corners.card ≤ 1 :=
      Finset.card_singleton (ℓ, 0) ▸ Finset.card_le_card hsub
    omega
  · by_contra hnot
    have hℓ_eq : ℓ = 0 := by omega
    subst hℓ_eq
    have hsub : (hookDiagram a 0).corners ⊆ {(0, a - 1)} := by
      rintro ⟨i, j⟩ hc
      rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_hookDiagram_iff ha,
        mem_hookDiagram_iff ha, mem_hookDiagram_iff ha] at hc
      simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
    have hle1 : (hookDiagram a 0).corners.card ≤ 1 :=
      Finset.card_singleton (0, a - 1) ▸ Finset.card_le_card hsub
    omega

/-- Arm length $a_i$ of `(hookDiagram a ℓ).erase c` for a removable corner `c`. -/
def hookCornerArm (a : ℕ) (c : ℕ × ℕ) : ℕ := if c.1 = 0 then a - 1 else a

/-- Leg parameter $\ell_i$ of `(hookDiagram a ℓ).erase c` for a removable corner `c`. -/
def hookCornerLeg (ℓ : ℕ) (c : ℕ × ℕ) : ℕ := if c.1 = 0 then ℓ else ℓ - 1

/-- Removing any removable corner `c` from `hookDiagram a ℓ` (with $1 \le a$, $1 \le n$,
$a + \ell = n + 1$) yields `hookDiagram (hookCornerArm a c) (hookCornerLeg ℓ c)` with positive arm
and size $n$. -/
theorem erase_hookDiagram_corner {a ℓ n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hcard : a + ℓ = n + 1)
    (c : ↥(hookDiagram a ℓ).corners) :
    1 ≤ hookCornerArm a c.1 ∧ hookCornerArm a c.1 + hookCornerLeg ℓ c.1 = n ∧
      (hookDiagram a ℓ).erase c.1 =
        hookDiagram (hookCornerArm a c.1) (hookCornerLeg ℓ c.1) := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  have hcor := hc
  rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_hookDiagram_iff ha,
    mem_hookDiagram_iff ha, mem_hookDiagram_iff ha] at hcor
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have ha2 : 2 ≤ a := by omega
    have hj_eq : j = a - 1 := by omega
    subst hj_eq
    simp only [hookCornerArm, hookCornerLeg, ↓reduceIte]
    exact ⟨by omega, by omega, erase_hookDiagram_rowEnd ha2 ℓ⟩
  · have hℓ1 : 1 ≤ ℓ := by omega
    have hi_eq : i = ℓ := by omega
    have hj_eq : j = 0 := by omega
    subst hi_eq; subst hj_eq
    have hi_ne : i ≠ 0 := by omega
    dsimp only [hookCornerArm, hookCornerLeg]
    rw [ite_eq_right hi_ne, ite_eq_right hi_ne]
    exact ⟨ha, by omega, erase_hookDiagram_colEnd ha hℓ1⟩

/-- Ambient Artin subspace in `MvPolynomial (Fin n ⊕ Fin n) ℚ` attached to the corner-deleted hook
`(hookDiagram a ℓ).erase c`. -/
noncomputable def cornerArtinSubspace {a ℓ n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hcard : a + ℓ = n + 1) (c : ↥(hookDiagram a ℓ).corners) :
    Submodule ℚ (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  artinSubspaceOfCard (hookCornerArm a c.1) (hookCornerLeg ℓ c.1)
    (erase_hookDiagram_corner ha hn hcard c).1
    (erase_hookDiagram_corner ha hn hcard c).2.1

/-- Resolution of the $\frac{n!}{k}$ conjecture for all hook shapes: for any hook diagram
`hookDiagram a ℓ` of size $n + 1 \ge 2$, any $k \ge 1$, and any embedding `c : Fin k ↪ corners`
of $k$ distinct removable corners, the $k$-fold intersection of the corresponding Artin subspaces
has $\mathbb{Q}$-dimension $n! / k$. -/
theorem finrank_iInf_cornerArtinSubspace {a ℓ n k : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hcard : a + ℓ = n + 1) (hk : 1 ≤ k) (c : Fin k ↪ ↥(hookDiagram a ℓ).corners) :
    Module.finrank ℚ ↥(⨅ i : Fin k, cornerArtinSubspace ha hn hcard (c i)) =
      n.factorial / k := by
  have hk_le : k ≤ 2 := by
    have hc := Fintype.card_le_of_injective c c.injective
    rw [Fintype.card_fin, Fintype.card_coe] at hc
    exact hc.trans (card_corners_hookDiagram_le_two a ℓ)
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · have hiInf : (⨅ i : Fin 1, cornerArtinSubspace ha hn hcard (c i)) =
        cornerArtinSubspace ha hn hcard (c 0) :=
      iInf_unique (fun i : Fin 1 ↦ cornerArtinSubspace ha hn hcard (c i))
    rw [hiInf, Nat.div_one, cornerArtinSubspace, finrank_artinSubspaceOfCard]
  · have h2_le : 2 ≤ (hookDiagram a ℓ).corners.card := by
      simpa using Fintype.card_le_of_injective c c.injective
    obtain ⟨ha2, hℓ1⟩ := two_le_arm_and_one_le_leg_of_two_le_corners ha h2_le
    have hn_eq : a + ℓ - 1 = n := by omega
    subst hn_eq
    have hiInf : (⨅ i : Fin 2, cornerArtinSubspace ha hn hcard (c i)) =
        cornerArtinSubspace ha hn hcard (c 0) ⊓ cornerArtinSubspace ha hn hcard (c 1) :=
      le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
        (le_iInf fun i ↦ by fin_cases i <;> [exact inf_le_left; exact inf_le_right])
    let p₀ : ℕ × ℕ := (c 0).1
    let p₁ : ℕ × ℕ := (c 1).1
    have hc0_mem : p₀ ∈ (hookDiagram a ℓ).corners := (c 0).2
    have hc1_mem : p₁ ∈ (hookDiagram a ℓ).corners := (c 1).2
    rw [corners_hookDiagram ha2 hℓ1, Finset.mem_insert, Finset.mem_singleton] at hc0_mem hc1_mem
    have hc_ne : p₀ ≠ p₁ := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (c.injective (Subtype.ext h))
    have hpair : (p₀ = (0, a - 1) ∧ p₁ = (ℓ, 0)) ∨ (p₀ = (ℓ, 0) ∧ p₁ = (0, a - 1)) := by
      rcases hc0_mem with h0 | h0 <;> rcases hc1_mem with h1 | h1
      · exact absurd (h0.trans h1.symm) hc_ne
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact absurd (h0.trans h1.symm) hc_ne
    have hℓ_ne : ℓ ≠ 0 := by omega
    rw [hiInf]
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hW0 : cornerArtinSubspace ha hn hcard (c 0) = rhoArtinSubspace a ℓ ha2 := by
        dsimp only [cornerArtinSubspace, p₀] at h0 ⊢
        simp [h0, hookCornerArm, hookCornerLeg, rhoArtinSubspace_def]
      have hW1 : cornerArtinSubspace ha hn hcard (c 1) = muArtinSubspace a ℓ ha2 hℓ1 := by
        dsimp only [cornerArtinSubspace, p₁] at h1 ⊢
        simp [h1, hookCornerArm, hookCornerLeg, hℓ_ne, muArtinSubspace_def]
      rw [hW0, hW1, inf_comm, finrank_artinSubspace_inf_eq_half_factorial ha2 hℓ1]
    · have hW0 : cornerArtinSubspace ha hn hcard (c 0) = muArtinSubspace a ℓ ha2 hℓ1 := by
        dsimp only [cornerArtinSubspace, p₀] at h0 ⊢
        simp [h0, hookCornerArm, hookCornerLeg, hℓ_ne, muArtinSubspace_def]
      have hW1 : cornerArtinSubspace ha hn hcard (c 1) = rhoArtinSubspace a ℓ ha2 := by
        dsimp only [cornerArtinSubspace, p₁] at h1 ⊢
        simp [h1, hookCornerArm, hookCornerLeg, rhoArtinSubspace_def]
      rw [hW0, hW1, finrank_artinSubspace_inf_eq_half_factorial ha2 hℓ1]

/-- Remainder-free form of the hook-shape $\frac{n!}{k}$ theorem:
`k * finrank ℚ (⨅ i : Fin k, cornerArtinSubspace ... (c i)) = n.factorial`. -/
theorem mul_finrank_iInf_cornerArtinSubspace {a ℓ n k : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hcard : a + ℓ = n + 1) (hk : 1 ≤ k) (c : Fin k ↪ ↥(hookDiagram a ℓ).corners) :
    k * Module.finrank ℚ ↥(⨅ i : Fin k, cornerArtinSubspace ha hn hcard (c i)) =
      n.factorial := by
  have hk_le : k ≤ 2 := by
    have hc := Fintype.card_le_of_injective c c.injective
    rw [Fintype.card_fin, Fintype.card_coe] at hc
    exact hc.trans (card_corners_hookDiagram_le_two a ℓ)
  rw [finrank_iInf_cornerArtinSubspace ha hn hcard hk c]
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · simp
  · have h2_le : 2 ≤ (hookDiagram a ℓ).corners.card := by
      simpa using Fintype.card_le_of_injective c c.injective
    obtain ⟨ha2, hℓ1⟩ := two_le_arm_and_one_le_leg_of_two_le_corners ha h2_le
    exact Nat.mul_div_cancel' (Nat.dvd_factorial (by decide : 0 < 2) (by omega))

/-! #### Concrete Non-Degenerate Intended-Domain Evaluations -/

/-- Concrete evaluation at $(a, \ell) = (2, 2)$ ($\mu = (2, 1)$, $\rho = (1, 1^2)$, $n = 3$):
$\dim_{\mathbb{Q}}(\mathcal{H}_{(2, 1)} \cap \mathcal{H}_{(1, 1^2)}) = 3! / 2 = 3$. -/
theorem finrank_artinSubspace_inf_two_two :
    Module.finrank ℚ
      ↥(muArtinSubspace 2 2 (by decide) (by decide) ⊓ rhoArtinSubspace 2 2 (by decide)) = 3 := by
  rw [finrank_artinSubspace_inf_eq_half_factorial (by decide) (by decide)]
  decide

/-- Concrete evaluation at $(a, \ell) = (5, 5)$ ($\mu = (5, 1^4)$, $\rho = (4, 1^5)$, $n = 9$):
$\dim_{\mathbb{Q}}(\mathcal{H}_{(5, 1^4)} \cap \mathcal{H}_{(4, 1^5)}) = 9! / 2 = 181440$. -/
theorem finrank_artinSubspace_inf_five_five :
    Module.finrank ℚ
      ↥(muArtinSubspace 5 5 (by decide) (by decide) ⊓ rhoArtinSubspace 5 5 (by decide)) =
      181440 := by
  rw [finrank_artinSubspace_inf_eq_half_factorial (by decide) (by decide)]
  norm_num [Nat.factorial_succ]

end UpperBoundAndMainTheorem

end Papers.arxiv_2203_15146
