module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.CouplingLemmas

import Mathlib.Data.Fin.VecNotation

/-!
# Disagreement Concentration and the Fixed-Size OSSS Inequality (Theorem 1.1)

Formalization of the remainder of Section 2.2 and Theorem 1.1 of van den Berg and Don
(`arXiv:2210.16100`): Chebyshev concentration of the disagreement distance $d({\bf X}, {\bf Y})$,
Theorem 1.1(a)–(b) (`\label{Maint}`, including the
explicit constant $C = 20$ for $|E| \ge 10$), Remark 2.5, and Erratum #1.

## Main declarations

- `couplingProb_disagreeDist_lt_le_chebyshev`: Chebyshev tail bound for $d({\bf X}, {\bf Y})$.
- `theorem_1_1_a`, `theorem_1_1_a_explicit_twenty`, `theorem_1_1_b`: Theorem 1.1(a)–(b).
- `exists_pos_corr_slice_event_disagreeDist`,
  `exists_literal_matching_exits_slice`: Remark 2.5 and Erratum #1.

## Formalization Notes

1. In Section 2.1, the literal non-involutive condition "If $\sigma(e) = \sigma(f)$, then
   $\sigma(f) = \sigma(e)$" together with mapping type-$(1,0)$ points to type-$(0,1)$ points
   allows ${\bf Z}^{(j)}$ to exit $\Omega_{k,E}$ (`exists_literal_matching_exits_slice`).
2. In Eq. (18), $\mathbb{P}((e,f)\text{ is piv. in }{\bf Y}) =
   2 \mathbb{P}({\bf Y} \notin A, {\bf Y}^{(e,f)} \in A) \le 2(I(e) + I(f))$, giving constant
   $4 / c_1$ rather than $2 / c_1$; Theorem 1.1(a)–(b) and $C = 20$ for $|E| \ge 10$
   (`theorem_1_1_a_explicit_twenty`) remain valid as stated.
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-- Local discrete measurable space on `E`. -/
local instance instMeasurableSpaceDiscreteMain (E : Type*) : MeasurableSpace E := ⊤

private lemma kOutOfEProb_union_of_disjoint {E : Type*} [Fintype E] (k : ℕ)
    {S₁ S₂ : Set (E → Bool)} (hd : Disjoint S₁ S₂) :
    kOutOfEProb E k (S₁ ∪ S₂) = kOutOfEProb E k S₁ + kOutOfEProb E k S₂ := by
  rw [kOutOfEProb_def, measureReal_union hd (Set.toFinite S₂).measurableSet]; rfl

private lemma couplingProb_union_of_disjoint {E : Type*} [Fintype E] (k : ℕ)
    {S₁ S₂ : Set (CouplingSpace E)} (hd : Disjoint S₁ S₂) :
    couplingProb E k (S₁ ∪ S₂) = couplingProb E k S₁ + couplingProb E k S₂ := by
  rw [couplingProb_def, measureReal_union hd (Set.toFinite S₂).measurableSet]; rfl

/-! ### Disagreement-distance concentration and Theorem 1.1 -/

section ConcentrationAndMainTheorem

private lemma kOutOfEProb_site_true {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (e : E) :
    kOutOfEProb E k {x | x e = true} = (k : ℝ) / (Fintype.card E : ℝ) := by
  classical
  have hnat : ∑ g : E, ((sliceFinset E k).filter fun x ↦ x g = true).card =
      k * (Fintype.card E).choose k := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hrow : ∀ x ∈ sliceFinset E k, (∑ g : E, if x g = true then 1 else 0) = k := fun x hx ↦ by
      rw [← Finset.card_filter, ← hammingWeight_def]; exact mem_sliceFinset_iff.mp hx
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, card_sliceFinset, smul_eq_mul, mul_comm]
  have hc0 : ((Fintype.card E).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hsum : ∑ g : E, kOutOfEProb E k {x | x g = true} = (k : ℝ) := by
    rw [show ∑ g : E, kOutOfEProb E k {x | x g = true} =
        ((∑ g : E, ((sliceFinset E k).filter fun x ↦ x g = true).card : ℕ) : ℝ) /
          ((Fintype.card E).choose k : ℝ) from by
        push_cast; simp_rw [Finset.sum_div, kOutOfEProb_eq_card_filter_div]
        refine Finset.sum_congr rfl fun g _ ↦ ?_; congr 2, hnat, Nat.cast_mul]; field_simp
  have hsym : ∀ g : E, kOutOfEProb E k {x | x g = true} = kOutOfEProb E k {x | x e = true} :=
    fun g ↦ by
      have h := kOutOfEProb_preimage_swapSites k g e {x | x e = true}
      rw [show (fun x : E → Bool ↦ swapSites x g e) ⁻¹' {x | x e = true} = {x | x g = true} from by
        ext x; simp] at h; exact h
  simp_rw [hsym] at hsum; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hn0 : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨e⟩).ne'
  field_simp; linarith

private lemma kOutOfEProb_pair_true_true {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (hn : 2 ≤ Fintype.card E) {e f : E} (hef : e ≠ f) :
    kOutOfEProb E k {x | x e = true ∧ x f = true} =
      (((k - 1 : ℕ) : ℝ) * (k : ℝ)) /
        (((Fintype.card E - 1 : ℕ) : ℝ) * (Fintype.card E : ℝ)) := by
  classical
  have hnat : ∑ g ∈ Finset.univ.filter (· ≠ e),
      ((sliceFinset E k).filter fun x ↦ x e = true ∧ x g = true).card =
      (k - 1) * ((sliceFinset E k).filter fun x ↦ x e = true).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hrow : ∀ x ∈ sliceFinset E k,
        (∑ g ∈ Finset.univ.filter (· ≠ e), if x e = true ∧ x g = true then 1 else 0) =
          (if x e = true then 1 else 0) * (k - 1) := by
      intro x hx
      by_cases hxe : x e = true
      · simp only [hxe, true_and, ↓reduceIte, one_mul, ← Finset.card_filter]
        rw [show (Finset.univ.filter (· ≠ e)).filter (fun g ↦ x g = true) =
            (Finset.univ.filter (fun g ↦ x g = true)).erase e from by ext g; simp [and_comm],
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hxe⟩),
          ← hammingWeight_def, mem_sliceFinset_iff.mp hx]
      · simp [hxe]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, mul_comm]
  have hsum : ∑ g ∈ Finset.univ.filter (· ≠ e),
      kOutOfEProb E k {x | x e = true ∧ x g = true} =
        ((k - 1 : ℕ) : ℝ) * kOutOfEProb E k {x | x e = true} := by
    rw [show ∑ g ∈ Finset.univ.filter (· ≠ e), kOutOfEProb E k {x | x e = true ∧ x g = true} =
        ((∑ g ∈ Finset.univ.filter (· ≠ e),
          ((sliceFinset E k).filter fun x ↦ x e = true ∧ x g = true).card : ℕ) : ℝ) /
          ((Fintype.card E).choose k : ℝ) from by
        push_cast; simp_rw [Finset.sum_div, kOutOfEProb_eq_card_filter_div]
        refine Finset.sum_congr rfl fun g _ ↦ ?_; congr 2,
      hnat, Nat.cast_mul, mul_div_assoc, kOutOfEProb_eq_card_filter_div]; congr 2
  have hsym : ∀ g ∈ Finset.univ.filter (· ≠ e),
      kOutOfEProb E k {x | x e = true ∧ x g = true} =
        kOutOfEProb E k {x | x e = true ∧ x f = true} := fun g hg ↦ by
    have h := kOutOfEProb_preimage_swapSites k g f {x | x e = true ∧ x f = true}
    rw [show (fun x : E → Bool ↦ swapSites x g f) ⁻¹' {x | x e = true ∧ x f = true} =
      {x | x e = true ∧ x g = true} from by
        ext x; simp [swapSites_of_ne x (Finset.mem_filter.mp hg).2.symm hef]] at h; exact h
  rw [Finset.sum_congr rfl hsym, Finset.sum_const,
    show (Finset.univ.filter (· ≠ e)).card = Fintype.card E - 1 from by
      rw [show Finset.univ.filter (· ≠ e) = Finset.univ.erase e from by ext _; simp,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ],
    nsmul_eq_mul, kOutOfEProb_site_true hk e] at hsum
  have hn1 : ((Fintype.card E - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp at hsum ⊢; linarith

/-- Chebyshev tail bound for the disagreement distance $d({\bf X}, {\bf Y})$ under the
$k$-out-of-$E$ coupling ($2 \le |E|$): for $\mu = \frac{2k(n-k)}{n}$ and $c_1 n < \mu$,
$\mathbb{P}(d({\bf X}, {\bf Y}) < c_1 n) \le \frac{\mu^2 / (n - 1)}{(\mu - c_1 n)^2}$. -/
theorem couplingProb_disagreeDist_lt_le_chebyshev {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (hn : 2 ≤ Fintype.card E) {c₁ : ℝ}
    (hc₁ : c₁ * (Fintype.card E : ℝ) <
      2 * (k : ℝ) * ((Fintype.card E - k : ℕ) : ℝ) / (Fintype.card E : ℝ)) :
    couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)} ≤
      (((2 * (k : ℝ) * ((Fintype.card E - k : ℕ) : ℝ) / (Fintype.card E : ℝ)) ^ 2) /
          ((Fintype.card E - 1 : ℕ) : ℝ)) /
        ((2 * (k : ℝ) * ((Fintype.card E - k : ℕ) : ℝ) / (Fintype.card E : ℝ) -
          c₁ * (Fintype.card E : ℝ)) ^ 2) := by
  classical
  let n := Fintype.card E
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  let p₁ : ℝ := (k : ℝ) / (n : ℝ)
  let p₀ : ℝ := ((n - k : ℕ) : ℝ) / (n : ℝ)
  let p₁₁ : ℝ := (((k - 1 : ℕ) : ℝ) * (k : ℝ)) / (((n - 1 : ℕ) : ℝ) * (n : ℝ))
  let p₁₀ : ℝ := p₁ - p₁₁
  let p₀₀ : ℝ := p₀ - p₁₀
  let q₁ : ℝ := 2 * p₁ * p₀
  let q₁₂ : ℝ := 2 * p₁₁ * p₀₀ + 2 * p₁₀ ^ 2
  let μ : ℝ := 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)
  have hsite_f : ∀ e : E, kOutOfEProb E k {x | x e = false} = p₀ := fun e ↦ by
    rw [show {x : E → Bool | x e = false} = {x | x e = true}ᶜ from by ext x; simp,
      kOutOfEProb_compl hk, kOutOfEProb_site_true hk e]
    dsimp only [p₀, n]; rw [Nat.cast_sub hk]; field_simp
  have hpair_tf : ∀ {e f : E}, e ≠ f → kOutOfEProb E k {x | x e = true ∧ x f = false} = p₁₀ :=
    fun {e f} hef ↦ by
      have hm := kOutOfEProb_union_of_disjoint k
        (S₁ := {x | x e = true ∧ x f = true}) (S₂ := {x | x e = true ∧ x f = false})
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h2.2.symm.trans h1.2))
      rw [show ({x : E → Bool | x e = true ∧ x f = true} ∪ {x | x e = true ∧ x f = false}) =
          {x | x e = true} from by ext x; cases hxf : x f <;> simp [hxf],
        kOutOfEProb_site_true hk e, kOutOfEProb_pair_true_true hk hn hef] at hm
      dsimp only [p₁₀, p₁, p₁₁]; linarith
  have hpair_ff : ∀ {e f : E}, e ≠ f → kOutOfEProb E k {x | x e = false ∧ x f = false} = p₀₀ :=
    fun {e f} hef ↦ by
      have hft : kOutOfEProb E k {x | x e = false ∧ x f = true} = p₁₀ := by
        rw [show {x : E → Bool | x e = false ∧ x f = true} = {x | x f = true ∧ x e = false} by
          ext x; simp [and_comm], hpair_tf hef.symm]
      have hm := kOutOfEProb_union_of_disjoint k
        (S₁ := {x | x e = false ∧ x f = true}) (S₂ := {x | x e = false ∧ x f = false})
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h2.2.symm.trans h1.2))
      rw [show ({x : E → Bool | x e = false ∧ x f = true} ∪ {x | x e = false ∧ x f = false}) =
          {x | x e = false} from by ext x; cases hxf : x f <;> simp [hxf],
        hsite_f e, hft] at hm
      dsimp only [p₀₀]; linarith
  let Exy : ((E → Bool) × (E → Bool) → ℝ) → ℝ := fun g ↦
    ((n.choose k : ℝ) ^ 2)⁻¹ * ∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k, g (x, y)
  have hExy_prob : ∀ (P : (E → Bool) × (E → Bool) → Prop) [DecidablePred P],
      Exy (fun p ↦ if P p then 1 else 0) = couplingProb E k {ω | P (ω.1, ω.2.1)} :=
    fun P _ ↦ by
      rw [show {ω : CouplingSpace E | P (ω.1, ω.2.1)} =
          {ω | (ω.1, ω.2.1) ∈ {p | P p}} from rfl, couplingProb_xy_mem_card]
      dsimp only [Exy, n]
      rw [← Finset.sum_product', div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ by simp [Set.mem_ofPred_eq]
  have hq1_prob : ∀ e : E, couplingProb E k {ω | ω.1 e ≠ ω.2.1 e} = q₁ := fun e ↦ by
    let S₁ := {ω : CouplingSpace E | ω.1 e = true ∧ ω.2.1 e = false}
    let S₂ := {ω : CouplingSpace E | ω.1 e = false ∧ ω.2.1 e = true}
    rw [show {ω : CouplingSpace E | ω.1 e ≠ ω.2.1 e} = S₁ ∪ S₂ from by
        ext ω; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
        cases h1 : ω.1 e <;> cases h2 : ω.2.1 e <;> simp,
      couplingProb_union_of_disjoint k (S₁ := S₁) (S₂ := S₂)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [S₁, S₂] at h1 h2; simp [h1.1] at h2)]
    dsimp only [S₁, S₂]
    change couplingProb E k {ω | ω.1 ∈ {x | x e = true} ∧ ω.2.1 ∈ {y | y e = false}} +
      couplingProb E k {ω | ω.1 ∈ {x | x e = false} ∧ ω.2.1 ∈ {y | y e = true}} = q₁
    rw [couplingProb_xy_mem_prod hk {x | x e = true} {y | y e = false},
      couplingProb_xy_mem_prod hk {x | x e = false} {y | y e = true},
      kOutOfEProb_site_true hk e, hsite_f e]; dsimp only [q₁]; ring
  have hq12_prob : ∀ {e f : E}, e ≠ f →
      couplingProb E k {ω | ω.1 e ≠ ω.2.1 e ∧ ω.1 f ≠ ω.2.1 f} = q₁₂ := fun {e f} hef ↦ by
    let E1 := {ω : CouplingSpace E |
      ω.1 ∈ {x | x e = true ∧ x f = true} ∧ ω.2.1 ∈ {y | y e = false ∧ y f = false}}
    let E2 := {ω : CouplingSpace E |
      ω.1 ∈ {x | x e = false ∧ x f = false} ∧ ω.2.1 ∈ {y | y e = true ∧ y f = true}}
    let E3 := {ω : CouplingSpace E |
      ω.1 ∈ {x | x e = true ∧ x f = false} ∧ ω.2.1 ∈ {y | y e = false ∧ y f = true}}
    let E4 := {ω : CouplingSpace E |
      ω.1 ∈ {x | x e = false ∧ x f = true} ∧ ω.2.1 ∈ {y | y e = true ∧ y f = false}}
    rw [show {ω : CouplingSpace E | ω.1 e ≠ ω.2.1 e ∧ ω.1 f ≠ ω.2.1 f} =
        E1 ∪ (E2 ∪ (E3 ∪ E4)) from by
        ext ω; simp only [E1, E2, E3, E4, Set.mem_union, Set.mem_ofPred_eq]
        cases ω.1 e <;> cases ω.2.1 e <;> cases ω.1 f <;> cases ω.2.1 f <;> simp,
      couplingProb_union_of_disjoint k (S₁ := E1) (S₂ := E2 ∪ (E3 ∪ E4))
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [E1, E2, E3, E4, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
          rcases h2 with h2 | h2 | h2 <;> simp [h1.1, h1.2] at h2),
      couplingProb_union_of_disjoint k (S₁ := E2) (S₂ := E3 ∪ E4)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [E2, E3, E4, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
          rcases h2 with h2 | h2 <;> simp [h1.1, h1.2] at h2),
      couplingProb_union_of_disjoint k (S₁ := E3) (S₂ := E4)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [E3, E4, Set.mem_ofPred_eq] at h1 h2; simp [h1.1] at h2)]
    have hft : kOutOfEProb E k {x | x e = false ∧ x f = true} = p₁₀ := by
      rw [show {x : E → Bool | x e = false ∧ x f = true} = {x | x f = true ∧ x e = false} by
        ext x; simp [and_comm], hpair_tf hef.symm]
    dsimp only [E1, E2, E3, E4]
    rw [couplingProb_xy_mem_prod hk, couplingProb_xy_mem_prod hk,
      couplingProb_xy_mem_prod hk, couplingProb_xy_mem_prod hk,
      kOutOfEProb_pair_true_true hk hn hef, hpair_ff hef, hpair_tf hef, hft]
    dsimp only [q₁₂]; ring
  have hExy_swap : ∀ (s : Finset E) (g : E → (E → Bool) × (E → Bool) → ℝ),
      Exy (fun p ↦ ∑ i ∈ s, g i p) = ∑ i ∈ s, Exy (g i) := fun s g ↦ by
    dsimp only [Exy]; simp_rw [Finset.sum_comm (s := sliceFinset E k) (t := s)]; rw [Finset.mul_sum]
  have hdiag : Exy (fun p ↦ ∑ e : E, if p.1 e ≠ p.2 e then (1 : ℝ) else 0) = (n : ℝ) * q₁ := by
    rw [hExy_swap Finset.univ (fun e p ↦ if p.1 e ≠ p.2 e then (1 : ℝ) else 0),
      Finset.sum_congr rfl fun e _ ↦ (hExy_prob (fun p ↦ p.1 e ≠ p.2 e)).trans (hq1_prob e),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmean : Exy (fun p ↦ (disagreeDist p.1 p.2 : ℝ)) = μ := by
    simp_rw [show ∀ x y : E → Bool,
        (disagreeDist x y : ℝ) = ∑ e : E, if x e ≠ y e then 1 else 0 from
      fun x y ↦ by rw [disagreeDist_def, disagreeSet_def, Finset.card_filter]; push_cast; rfl]
    rw [hdiag]; dsimp only [q₁, p₁, p₀, μ, n]; field_simp
  have hsec : Exy (fun p ↦ (disagreeDist p.1 p.2 : ℝ) ^ 2) =
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * μ ^ 2 := by
    have hd2 : ∀ x y : E → Bool,
        (disagreeDist x y : ℝ) ^ 2 = (∑ e : E, if x e ≠ y e then (1 : ℝ) else 0) +
          ∑ e : E, ∑ f ∈ Finset.univ.filter (· ≠ e),
            if x e ≠ y e ∧ x f ≠ y f then (1 : ℝ) else 0 := fun x y ↦ by
      rw [disagreeDist_def, disagreeSet_def, Finset.card_filter]; push_cast
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      have her : (Finset.univ : Finset E) = insert e (Finset.univ.filter (· ≠ e)) := by
        ext f; by_cases hfe : f = e <;> simp [hfe]
      conv_lhs => rw [her, Finset.sum_insert (by simp)]
      congr 1
      · split_ifs <;> ring
      · exact Finset.sum_congr rfl fun f _ ↦ by
          by_cases h1 : x e ≠ y e <;> by_cases h2 : x f ≠ y f <;> simp [h1, h2]
    have hoff : Exy (fun p ↦ ∑ e : E, ∑ f ∈ Finset.univ.filter (· ≠ e),
        if p.1 e ≠ p.2 e ∧ p.1 f ≠ p.2 f then (1 : ℝ) else 0) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * q₁₂ := by
      rw [hExy_swap Finset.univ (fun e p ↦
        ∑ f ∈ Finset.univ.filter (· ≠ e), if p.1 e ≠ p.2 e ∧ p.1 f ≠ p.2 f then (1 : ℝ) else 0)]
      have hc : ∀ e : E, Exy (fun p ↦ ∑ f ∈ Finset.univ.filter (· ≠ e),
          if p.1 e ≠ p.2 e ∧ p.1 f ≠ p.2 f then (1 : ℝ) else 0) =
          ((n - 1 : ℕ) : ℝ) * q₁₂ := fun e ↦ by
        rw [hExy_swap (Finset.univ.filter (· ≠ e))
          (fun f p ↦ if p.1 e ≠ p.2 e ∧ p.1 f ≠ p.2 f then (1 : ℝ) else 0),
          Finset.sum_congr rfl fun f hf ↦
            (hExy_prob (fun p ↦ p.1 e ≠ p.2 e ∧ p.1 f ≠ p.2 f)).trans
              (hq12_prob (Finset.mem_filter.mp hf).2.symm),
          Finset.sum_const,
          show (Finset.univ.filter (· ≠ e)).card = n - 1 from by
            rw [show Finset.univ.filter (· ≠ e) = Finset.univ.erase e from by ext _; simp,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ],
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun e _ ↦ hc e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_assoc]
    rw [show Exy (fun p ↦ (disagreeDist p.1 p.2 : ℝ) ^ 2) =
        Exy (fun p ↦ ∑ e : E, if p.1 e ≠ p.2 e then (1 : ℝ) else 0) +
        Exy (fun p ↦ ∑ e : E, ∑ f ∈ Finset.univ.filter (· ≠ e),
          if p.1 e ≠ p.2 e ∧ p.1 f ≠ p.2 f then (1 : ℝ) else 0) from by
        dsimp only [Exy]; simp_rw [hd2, Finset.sum_add_distrib, mul_add],
      hdiag, hoff]
    have hk1 : ((k - 1 : ℕ) : ℝ) * (k : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with | zero => simp | succ m => push_cast; ring
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp only [q₁, q₁₂, p₁, p₀, p₁₁, p₁₀, p₀₀, μ]
    rw [hk1, hnm1, Nat.cast_sub hk]
    have hn1' : (n : ℝ) - 1 ≠ 0 := by rw [← hnm1]; exact hn1
    field_simp; ring
  have hvar : Exy (fun p ↦ ((disagreeDist p.1 p.2 : ℝ) - μ) ^ 2) = μ ^ 2 / ((n - 1 : ℕ) : ℝ) := by
    have hone : Exy (fun _ ↦ (1 : ℝ)) = 1 := by
      dsimp only [Exy, n]
      rw [Finset.sum_const, card_sliceFinset, Finset.sum_const, card_sliceFinset, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hc0)]
    rw [show Exy (fun p ↦ ((disagreeDist p.1 p.2 : ℝ) - μ) ^ 2) =
        Exy (fun p ↦ (disagreeDist p.1 p.2 : ℝ) ^ 2) -
          2 * μ * Exy (fun p ↦ (disagreeDist p.1 p.2 : ℝ)) +
          μ ^ 2 * Exy (fun _ ↦ (1 : ℝ)) from by
        dsimp only [Exy]
        simp_rw [show ∀ x y : E → Bool, ((disagreeDist x y : ℝ) - μ) ^ 2 =
            (disagreeDist x y : ℝ) ^ 2 - 2 * μ * (disagreeDist x y : ℝ) +
              μ ^ 2 * 1 from fun _ _ ↦ by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring,
      hsec, hmean, hone, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn1' : (n : ℝ) - 1 ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]; exact hn1
    field_simp [hn1']; ring
  have hcheb : ((μ - c₁ * (n : ℝ)) ^ 2) *
      couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (n : ℝ)} ≤
      Exy (fun p ↦ ((disagreeDist p.1 p.2 : ℝ) - μ) ^ 2) := by
    rw [← hExy_prob (fun p ↦ (disagreeDist p.1 p.2 : ℝ) < c₁ * (n : ℝ))]
    dsimp only [Exy]; rw [mul_left_comm]
    have hsum_le :
        (∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k,
          ((μ - c₁ * (n : ℝ)) ^ 2) * if (disagreeDist x y : ℝ) < c₁ * (n : ℝ) then 1 else 0) ≤
        ∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k, ((disagreeDist x y : ℝ) - μ) ^ 2 := by
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hlt : (disagreeDist x y : ℝ) < c₁ * (n : ℝ)
      · rw [ite_eq_left hlt, mul_one]
        have hle : 0 ≤ μ - c₁ * (n : ℝ) := sub_nonneg.mpr hc₁.le
        have hsub : μ - c₁ * (n : ℝ) ≤ μ - (disagreeDist x y : ℝ) := by linarith
        nlinarith
      · rw [ite_eq_right hlt, mul_zero]; positivity
    have hsum_mul :
        ((μ - c₁ * (n : ℝ)) ^ 2) *
          (∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k,
            if (disagreeDist x y : ℝ) < c₁ * (n : ℝ) then 1 else 0) =
        ∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k,
          ((μ - c₁ * (n : ℝ)) ^ 2) * if (disagreeDist x y : ℝ) < c₁ * (n : ℝ) then 1 else 0 := by
      simp_rw [Finset.mul_sum]
    rw [hsum_mul]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _))
  rw [hvar] at hcheb
  exact (le_div_iff₀' (sq_pos_of_pos (sub_pos.mpr hc₁))).mpr hcheb

private lemma ooss_slice_small_card {E : Type*} [Fintype E] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Fintype.card E) {A : Set (E → Bool)} (hA : IsUpperSet A)
    (T : DecisionTree E) :
    kOutOfEProb E k A * (1 - kOutOfEProb E k A) ≤
      ((Fintype.card E : ℝ) * (2 : ℝ) ^ Fintype.card E) *
        (∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
          ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T) := by
  classical
  let n := Fintype.card E
  let p := kOutOfEProb E k A
  have hp0 : 0 ≤ p := kOutOfEProb_nonneg k A
  have hp1 : p ≤ 1 := kOutOfEProb_le_one k A
  have hInf_nn : ∀ e : E, 0 ≤ zeroPivotalInfluence k A e := zeroPivotalInfluence_nonneg k A
  have hrev_nn : ∀ e : E, 0 ≤ revealment k A T e := revealment_nonneg k A T
  by_cases hp_eq : p = 0 ∨ p = 1
  · rw [show p * (1 - p) = 0 from by rcases hp_eq with h | h <;> simp [h]]
    exact mul_nonneg (by positivity) (add_nonneg
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hInf_nn e) (hrev_nn e))
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hInf_nn e) (avgRevealment_nonneg k A T)))
  · push Not at hp_eq
    have hex1 : ∃ x₁ ∈ sliceFinset E k, x₁ ∈ A := by
      by_contra hno; push Not at hno; apply hp_eq.1; dsimp only [p]
      rw [kOutOfEProb_eq_card_filter_div,
        show (sliceFinset E k).filter (· ∈ A) = ∅ from by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact hno x,
        Finset.card_empty, Nat.cast_zero, zero_div]
    have hex0 : ∃ x₀ ∈ sliceFinset E k, x₀ ∉ A := by
      by_contra hno; push Not at hno; apply hp_eq.2; dsimp only [p]
      rw [kOutOfEProb_eq_card_filter_div,
        show (sliceFinset E k).filter (· ∈ A) = sliceFinset E k from by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hno x,
        card_sliceFinset, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn.le).ne')]
    rcases hex1 with ⟨x₁, hx₁s, hx₁A⟩; rcases hex0 with ⟨x₀, hx₀s, hx₀A⟩
    have hpiv_exists : ∃ x ∈ sliceFinset E k, ∃ g : E, IsZeroPivotal A x g := by
      suffices ∀ d : ℕ, ∀ x ∈ sliceFinset E k, x ∉ A → disagreeDist x x₁ = d →
          ∃ z ∈ sliceFinset E k, ∃ g : E, IsZeroPivotal A z g from
        this (disagreeDist x₀ x₁) x₀ hx₀s hx₀A rfl
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
          intro x hxs hxA hd
          have hd_pos : 0 < disagreeDist x x₁ := by
            by_contra h0; push Not at h0
            have hset0 : disagreeSet x x₁ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
            exact hxA ((funext fun e ↦ by
              by_contra hne; exact Finset.notMem_empty e (hset0 ▸ mem_disagreeSet_iff.mpr hne) :
              x = x₁) ▸ hx₁A)
          have h10_pos : 0 < (disagree10 x x₁).card := by
            have := disagreeDist_eq_two_mul_card_disagree10 (mem_sliceFinset_iff.mp hxs)
              (mem_sliceFinset_iff.mp hx₁s); omega
          have h01_pos : 0 < (disagree01 x x₁).card := by
            rw [← card_disagree10_eq_card_disagree01 (mem_sliceFinset_iff.mp hxs)
              (mem_sliceFinset_iff.mp hx₁s)]; exact h10_pos
          rcases Finset.card_pos.mp h10_pos with ⟨f, hf⟩
          rcases Finset.card_pos.mp h01_pos with ⟨e, he⟩
          rcases mem_disagree10_iff.mp hf with ⟨hxf, hx1f⟩
          rcases mem_disagree01_iff.mp he with ⟨hxe, hx1e⟩
          have hef : e ≠ f := fun h ↦ by simp [h, hxf] at hxe
          let x' := swapSites x e f
          have hx's : x' ∈ sliceFinset E k := mem_sliceFinset_iff.mpr
            ((swapSites_mem_sliceSet_iff x e f).mpr (mem_sliceFinset_iff.mp hxs))
          by_cases hx'A : x' ∈ A
          · exact (isZeroPivotal_or_of_isPivotalPair_of_not_mem hA hxA hef hx'A).elim
              (fun hg ↦ ⟨x, hxs, e, hg⟩) (fun hg ↦ ⟨x, hxs, f, hg⟩)
          · refine ih (disagreeDist x' x₁) ?_ x' hx's hx'A rfl
            rw [← hd, disagreeDist_def, disagreeDist_def]
            refine Finset.card_lt_card ⟨fun g hg ↦ ?_, fun hsub ↦ ?_⟩
            · rw [mem_disagreeSet_iff] at hg ⊢
              by_cases hge : g = e
              · subst hge; dsimp only [x'] at hg; rw [swapSites_left] at hg
                exact absurd (hxf.trans hx1e.symm) hg
              · by_cases hgf : g = f
                · subst hgf; dsimp only [x'] at hg; rw [swapSites_right] at hg
                  exact absurd (hxe.trans hx1f.symm) hg
                · dsimp only [x'] at hg; rwa [swapSites_of_ne x hge hgf] at hg
            · have hf_not : f ∉ disagreeSet x' x₁ := by
                rw [mem_disagreeSet_iff]; dsimp only [x']; rw [swapSites_right]; simp [hxe, hx1f]
              exact hf_not (hsub (mem_disagreeSet_iff.mpr (by simp [hxf, hx1f])))
    rcases hpiv_exists with ⟨x, hxs, g, hg⟩
    have hinf_lb : ((2 : ℝ) ^ n)⁻¹ ≤ ∑ e : E, zeroPivotalInfluence k A e := by
      have hsing : kOutOfEProb E k {x} ≤ zeroPivotalInfluence k A g :=
        kOutOfEProb_mono k fun z hz ↦ by subst hz; exact hg
      rw [kOutOfEProb_singleton hkn.le x, ite_eq_left (mem_sliceFinset_iff.mp hxs)] at hsing
      have hch_nat : n.choose k ≤ 2 ^ n :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose n)
      have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / (n.choose k : ℝ) := by
        rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos hkn.le))
          (by exact_mod_cast hch_nat)
      exact hinv.trans (hsing.trans
        (Finset.single_le_sum (fun e _ ↦ hInf_nn e) (Finset.mem_univ g)))
    have h2 : (1 / (n : ℝ)) * ((2 : ℝ) ^ n)⁻¹ ≤
        ∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
          ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T :=
      le_add_of_nonneg_of_le (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hInf_nn e) (hrev_nn e)) (by
        rw [← Finset.sum_mul, mul_comm]
        exact mul_le_mul hinf_lb (one_div_card_le_avgRevealment hkn.le A T) (by positivity)
          (Finset.sum_nonneg fun e _ ↦ hInf_nn e))
    have hprod := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hcancel : ((n : ℝ) * (2 : ℝ) ^ n) * ((1 / (n : ℝ)) * ((2 : ℝ) ^ n)⁻¹) = 1 := by
      field_simp
    exact (show p * (1 - p) ≤ 1 by nlinarith).trans (by rw [hcancel] at hprod; exact hprod)

private lemma couplingProb_disagreeDist_le_two_le {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) :
    couplingProb E k {ω | disagreeDist ω.1 ω.2.1 ≤ 2} ≤
      ((1 + k * (Fintype.card E - k) : ℕ) : ℝ) / ((Fintype.card E).choose k : ℝ) := by
  classical
  let n := Fintype.card E
  rw [show {ω : CouplingSpace E | disagreeDist ω.1 ω.2.1 ≤ 2} =
      {ω | (ω.1, ω.2.1) ∈ {p : (E → Bool) × (E → Bool) | disagreeDist p.1 p.2 ≤ 2}} from rfl,
    couplingProb_xy_mem_card]
  have hrow : ∀ x ∈ sliceFinset E k,
      ((sliceFinset E k).filter fun y ↦ disagreeDist x y ≤ 2).card ≤ 1 + k * (n - k) := by
    intro x hx
    have hwt : hammingWeight x = k := mem_sliceFinset_iff.mp hx
    let S1 := Finset.univ.filter fun e : E ↦ x e = true
    let S0 := Finset.univ.filter fun f : E ↦ x f = false
    have hS0 : S0.card = n - k := by
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
        (fun e ↦ x e = true)
      rw [Finset.card_univ] at hp; rw [hammingWeight_def] at hwt
      rw [show S0 = Finset.univ.filter fun e : E ↦ ¬(x e = true) from by
        ext e; cases x e <;> simp [S0]]; omega
    let img := insert x ((S1 ×ˢ S0).image fun p : E × E ↦ swapSites x p.1 p.2)
    have hsub : (sliceFinset E k).filter (fun y ↦ disagreeDist x y ≤ 2) ⊆ img := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hys, hd⟩
      have hd_even := disagreeDist_eq_two_mul_card_disagree10 (mem_sliceFinset_iff.mp hx)
        (mem_sliceFinset_iff.mp hys)
      by_cases h10 : (disagree10 x y).card = 0
      · have h01 : (disagree01 x y).card = 0 := by
          rw [← card_disagree10_eq_card_disagree01 (mem_sliceFinset_iff.mp hx)
            (mem_sliceFinset_iff.mp hys)]; exact h10
        exact Finset.mem_insert.mpr (Or.inl (by
          ext e; cases hxe : x e <;> cases hye : y e
          · rfl
          · exact absurd (Finset.card_pos.mpr ⟨e, mem_disagree01_iff.mpr ⟨hxe, hye⟩⟩) (by omega)
          · exact absurd (Finset.card_pos.mpr ⟨e, mem_disagree10_iff.mpr ⟨hxe, hye⟩⟩) (by omega)
          · rfl))
      · have hc1 : (disagree10 x y).card = 1 := by omega
        have hc01 : (disagree01 x y).card = 1 := by
          rw [← card_disagree10_eq_card_disagree01 (mem_sliceFinset_iff.mp hx)
            (mem_sliceFinset_iff.mp hys)]; exact hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨e, he_eq⟩
        rcases Finset.card_eq_one.mp hc01 with ⟨f, hf_eq⟩
        rcases mem_disagree10_iff.mp (he_eq ▸ Finset.mem_singleton_self e) with ⟨hxe, hye⟩
        rcases mem_disagree01_iff.mp (hf_eq ▸ Finset.mem_singleton_self f) with ⟨hxf, hyf⟩
        have hy_eq : y = swapSites x e f := by
          ext g; by_cases hge : g = e
          · subst hge; simp [hye, hxf]
          · by_cases hgf : g = f
            · subst hgf; simp [hxe, hyf]
            · rw [swapSites_of_ne x hge hgf]; by_contra hne
              cases hxg : x g <;> cases hyg : y g
              · exact hne (hyg.trans hxg.symm)
              · exact hgf (Finset.mem_singleton.mp (hf_eq ▸ mem_disagree01_iff.mpr ⟨hxg, hyg⟩))
              · exact hge (Finset.mem_singleton.mp (he_eq ▸ mem_disagree10_iff.mpr ⟨hxg, hyg⟩))
              · exact hne (hyg.trans hxg.symm)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨(e, f),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf⟩⟩, hy_eq.symm⟩))
    calc
      ((sliceFinset E k).filter fun y ↦ disagreeDist x y ≤ 2).card
        ≤ img.card := Finset.card_le_card hsub
      _ ≤ ((S1 ×ˢ S0).image fun p : E × E ↦ swapSites x p.1 p.2).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (S1 ×ˢ S0).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + k * (n - k) := by rw [Finset.card_product, show S1.card = k from hwt, hS0, add_comm]
  have hrow' : ∀ x ∈ sliceFinset E k,
      (∑ y ∈ sliceFinset E k, if disagreeDist x y ≤ 2 then 1 else 0) ≤ 1 + k * (n - k) := by
    intro x hx; have h := hrow x hx; rw [Finset.card_filter] at h; exact h
  have htot : ((sliceFinset E k ×ˢ sliceFinset E k).filter fun p ↦ disagreeDist p.1 p.2 ≤ 2).card ≤
      (n.choose k) * (1 + k * (n - k)) := by
    simp_rw [Finset.card_filter, Finset.sum_product]
    exact (Finset.sum_le_sum hrow').trans_eq
      (by simp only [Finset.sum_const, card_sliceFinset, smul_eq_mul]; rfl)
  have hc_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [sq, ← div_div, div_le_div_iff_of_pos_right hc_pos, div_le_iff₀ hc_pos,
    Finset.filter_congr_decidable]
  exact_mod_cast (by rw [mul_comm]; exact htot :
    ((sliceFinset E k ×ˢ sliceFinset E k).filter
      fun p : (E → Bool) × (E → Bool) ↦ p ∈ {q | disagreeDist q.1 q.2 ≤ 2}).card ≤
      (1 + k * (n - k)) * (n.choose k))

/-- **Theorem 1.1(b)**: for every $\varepsilon \in (0, 1/2]$
there exists $C(\varepsilon) > 0$ such that for every finite ground set $E$, every
$k \in [\varepsilon |E|, (1 - \varepsilon)|E|]$, every increasing event $A \subseteq \{0,1\}^E$,
and every decision tree $T$,
$P_{k,E}(A)(1 - P_{k,E}(A)) \le C(\varepsilon) (\sum_{e \in E} I_{k,E}^A(e) \delta_e +
\sum_{e \in E} I_{k,E}^A(e) \bar{\delta})$. -/
theorem theorem_1_1_b {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∀ (E : Type*) [Fintype E] (k : ℕ),
      ε * (Fintype.card E : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (1 - ε) * (Fintype.card E : ℝ) →
      ∀ (A : Set (E → Bool)), IsUpperSet A → ∀ (T : DecisionTree E),
        kOutOfEProb E k A * (1 - kOutOfEProb E k A) ≤
          C * (∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
            ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T) := by
  let c₁ : ℝ := ε * (1 - ε)
  have hc₁ : 0 < c₁ := mul_pos hε0 (by linarith)
  refine ⟨max (4 / c₁) (16 * (2 : ℝ) ^ 16), by positivity, fun E _ k hlo hhi A hA T ↦ ?_⟩
  let n := Fintype.card E
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr T.card_pos
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hε0 hn_r) hlo))
  have hkn : k < n := Nat.cast_lt.mp (lt_of_le_of_lt hhi (mul_lt_of_lt_one_left hn_r (by linarith)))
  have hS_nn : 0 ≤ ∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
      ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T :=
    add_nonneg
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (zeroPivotalInfluence_nonneg k A e)
        (revealment_nonneg k A T e))
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (zeroPivotalInfluence_nonneg k A e)
        (avgRevealment_nonneg k A T))
  by_cases hn17 : 17 ≤ n
  · let μ : ℝ := 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)
    have hμ_lb : 2 * c₁ * (n : ℝ) ≤ μ := by
      dsimp only [μ, c₁]; rw [Nat.cast_sub hkn.le, le_div_iff₀ hn_r]; nlinarith
    have hμ_lt : c₁ * (n : ℝ) < μ := by linarith [show 0 < c₁ * (n : ℝ) by positivity]
    have hp_tail : couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (n : ℝ)} ≤ 1 / 4 := by
      have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lb
      calc
        couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (n : ℝ)}
          ≤ (μ ^ 2 / ((n - 1 : ℕ) : ℝ)) / ((μ - c₁ * (n : ℝ)) ^ 2) :=
            couplingProb_disagreeDist_lt_le_chebyshev (E := E) hkn.le (by omega) (c₁ := c₁) hμ_lt
        _ ≤ (μ ^ 2 / ((n - 1 : ℕ) : ℝ)) / ((μ / 2) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = 4 / ((n - 1 : ℕ) : ℝ) := by field_simp; ring
        _ ≤ 4 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by exact_mod_cast (show 16 ≤ n - 1 by omega))
        _ = 1 / 4 := by norm_num
    have hcomb := two_mul_prob_mul_one_sub_le_combined hkn.le hA T hc₁
    let p := kOutOfEProb E k A
    have hp_prod : 0 ≤ p * (1 - p) :=
      mul_nonneg (kOutOfEProb_nonneg k A) (sub_nonneg.mpr (kOutOfEProb_le_one k A))
    have ht1 : 4 * p * (1 - p) *
        couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (n : ℝ)} ≤ p * (1 - p) := by
      nlinarith
    exact (by dsimp only [p] at hcomb ht1 ⊢; linarith : p * (1 - p) ≤ (4 / c₁) *
      (∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
        ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)
  · push Not at hn17
    exact (ooss_slice_small_card hk1 hkn hA T).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul (by exact_mod_cast (show n ≤ 16 by omega))
        (pow_le_pow_right₀ (by norm_num) (show n ≤ 16 by omega))
        (by positivity) (by norm_num)).trans (le_max_right _ _)) hS_nn)

/-- **Theorem 1.1(a)**: uniform middle-slice OSSS
inequality for even $|E|$ and $k = |E| / 2$. -/
theorem theorem_1_1_a :
    ∃ C > 0, ∀ (E : Type*) [Fintype E], Even (Fintype.card E) →
      ∀ (A : Set (E → Bool)), IsUpperSet A → ∀ (T : DecisionTree E),
        kOutOfEProb E (Fintype.card E / 2) A * (1 - kOutOfEProb E (Fintype.card E / 2) A) ≤
          C * (∑ e : E, zeroPivotalInfluence (Fintype.card E / 2) A e *
              revealment (Fintype.card E / 2) A T e +
            ∑ e : E, zeroPivotalInfluence (Fintype.card E / 2) A e *
              avgRevealment (Fintype.card E / 2) A T) := by
  rcases theorem_1_1_b (ε := 1 / 2) (by norm_num) le_rfl with ⟨C, hC, hmain⟩
  refine ⟨C, hC, fun E _ hEven A hA T ↦ ?_⟩
  rcases hEven with ⟨m, hm⟩
  have hcast : ((Fintype.card E / 2 : ℕ) : ℝ) = (Fintype.card E : ℝ) / 2 := by
    rw [show Fintype.card E / 2 = m by omega, hm]; push_cast; ring
  exact hmain E (Fintype.card E / 2) (by linarith) (by linarith) A hA T

/-- **Quantitative Theorem 1.1(a) (`\label{Maint}`, lines 281–282)**: whenever $|E| \ge 10$ is
even, Eq. (1) holds with the explicit constant $C = 20$. -/
theorem theorem_1_1_a_explicit_twenty {E : Type*} [Fintype E]
    (hEven : Even (Fintype.card E)) (hCard : 10 ≤ Fintype.card E)
    {A : Set (E → Bool)} (hA : IsUpperSet A) (T : DecisionTree E) :
    kOutOfEProb E (Fintype.card E / 2) A * (1 - kOutOfEProb E (Fintype.card E / 2) A) ≤
      20 * (∑ e : E, zeroPivotalInfluence (Fintype.card E / 2) A e *
          revealment (Fintype.card E / 2) A T e +
        ∑ e : E, zeroPivotalInfluence (Fintype.card E / 2) A e *
          avgRevealment (Fintype.card E / 2) A T) := by
  let n := Fintype.card E
  let k := n / 2
  rcases hEven with ⟨m, hm⟩
  have hkn : k ≤ n := by omega
  have hp_tail : couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < (1 / 5 : ℝ) * (n : ℝ)} ≤
      1 / 4 := by
    by_cases hn14 : 14 ≤ n
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hμ_eq : 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ) = (n : ℝ) / 2 := by
        rw [show k = m by omega, show n - m = m by omega, show n = 2 * m by omega]
        push_cast; field_simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcheb := couplingProb_disagreeDist_lt_le_chebyshev (E := E) hkn (by omega)
        (c₁ := 1 / 5) (by dsimp only [n, k] at hμ_eq ⊢; rw [hμ_eq]; linarith)
      rw [hμ_eq] at hcheb
      have hn1_ge : (13 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 13 ≤ n - 1 by omega)
      calc
        couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < (1 / 5 : ℝ) * (n : ℝ)}
          ≤ (((n : ℝ) / 2) ^ 2 / ((n - 1 : ℕ) : ℝ)) / (((n : ℝ) / 2 - (1 / 5 : ℝ) * (n : ℝ)) ^ 2) :=
            hcheb
        _ = 25 / (9 * ((n - 1 : ℕ) : ℝ)) := by field_simp; ring
        _ ≤ 25 / (9 * 13) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        _ ≤ 1 / 4 := by norm_num
    · push Not at hn14
      have hle2 := (couplingProb_mono k
        (S₁ := {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < (1 / 5 : ℝ) * (n : ℝ)})
        (S₂ := {ω | disagreeDist ω.1 ω.2.1 ≤ 2}) fun ω hω ↦ by
          have hn13 : (n : ℝ) ≤ 13 := by exact_mod_cast (show n ≤ 13 by omega)
          have hlt : (disagreeDist ω.1 ω.2.1 : ℝ) < ((3 : ℕ) : ℝ) := by
            have := show (disagreeDist ω.1 ω.2.1 : ℝ) < (1 / 5 : ℝ) * (n : ℝ) from hω
            push_cast; linarith
          exact Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)).trans
        (couplingProb_disagreeDist_le_two_le hkn)
      rcases (by omega : m = 5 ∨ m = 6) with rfl | rfl
      · have h10 : Fintype.card E = 10 := by omega
        dsimp only [n, k] at hle2 ⊢; rw [h10] at hle2 ⊢
        norm_num [Nat.choose] at hle2 ⊢; exact hle2.trans (by norm_num)
      · have h12 : Fintype.card E = 12 := by omega
        dsimp only [n, k] at hle2 ⊢; rw [h12] at hle2 ⊢
        norm_num [Nat.choose] at hle2 ⊢; exact hle2.trans (by norm_num)
  have hcomb := two_mul_prob_mul_one_sub_le_combined hkn hA T (c₁ := 1 / 5) (by norm_num)
  let p := kOutOfEProb E k A
  have hp_prod : 0 ≤ p * (1 - p) :=
    mul_nonneg (kOutOfEProb_nonneg k A) (sub_nonneg.mpr (kOutOfEProb_le_one k A))
  have ht1 : 4 * p * (1 - p) *
      couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < (1 / 5 : ℝ) * (n : ℝ)} ≤
      p * (1 - p) := by nlinarith
  rw [show (4 / (1 / 5 : ℝ)) = 20 by norm_num] at hcomb
  dsimp only [p] at hcomb ht1 ⊢; linarith

end ConcentrationAndMainTheorem

/-! ### Remark 2.5 counterexample and Erratum #1 witness -/

section RemarkAndErratum

/-- **Remark 2.5**: on $E = \mathrm{Fin}\, 4$, $k = 2$, $c_1 = 3 / 4$, the
events $\{!({\bf X}, {\bf Y}, A)\}$ and $\{d({\bf X}, {\bf Y}) < c_1 |E|\}$ can be strictly
positively correlated for an increasing event $A$. -/
theorem exists_pos_corr_slice_event_disagreeDist :
    ∃ (A : Set (Fin 4 → Bool)), IsUpperSet A ∧
      couplingProb (Fin 4) 2 {ω | ExclusivelyIn ω.1 ω.2.1 A} *
        couplingProb (Fin 4) 2 {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < (3 / 4 : ℝ) * 4} <
      couplingProb (Fin 4) 2 {ω | ExclusivelyIn ω.1 ω.2.1 A ∧
        (disagreeDist ω.1 ω.2.1 : ℝ) < (3 / 4 : ℝ) * 4} := by
  let A_b : (Fin 4 → Bool) → Bool := fun z ↦
    decide (3 ≤ hammingWeight z) || decide (z = ![true, true, false, false]) ||
      decide (z = ![false, false, true, true]) || decide (z = ![true, false, true, false]) ||
      decide (z = ![false, true, false, true])
  let A : Set (Fin 4 → Bool) := {x | A_b x = true}
  refine ⟨A, ?_, ?_⟩
  · intro x y hxy hxA
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hxA
    · have hwt_lt : hammingWeight x < hammingWeight y := by
        rw [hammingWeight_def, hammingWeight_def]
        refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ hlt.not_ge fun e ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have hle := hxy e; revert hle he; cases x e <;> cases y e <;> simp
        · by_cases hye : y e = true
          · have hxe := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hye⟩)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxe; simp [hye, hxe]
          · have hye' : y e = false := Bool.eq_false_iff.mpr hye
            have hle := hxy e; revert hle; rw [hye']; cases x e <;> simp
      have hx_ge2 : 2 ≤ hammingWeight x := (by decide : ∀ z : Fin 4 → Bool,
        A_b z = true → 2 ≤ hammingWeight z) x hxA
      have h3 : 3 ≤ hammingWeight y := by omega
      change A_b y = true; simp [A_b, h3]
  · have hcard_pair : ∀ (P : (Fin 4 → Bool) × (Fin 4 → Bool) → Bool) (m : ℕ),
        (Finset.univ.filter fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦
          hammingWeight p.1 = 2 ∧ hammingWeight p.2 = 2 ∧ P p = true).card = m →
        couplingProb (Fin 4) 2 {ω | P (ω.1, ω.2.1) = true} = (m : ℝ) / 36 := by
      intro P m hm
      rw [show {ω : CouplingSpace (Fin 4) | P (ω.1, ω.2.1) = true} =
          {ω | (ω.1, ω.2.1) ∈ {p | P p = true}} from rfl, couplingProb_xy_mem_card,
        show (@Finset.filter ((Fin 4 → Bool) × (Fin 4 → Bool)) (· ∈ {p | P p = true})
            (fun _ ↦ Classical.propDecidable _)
            (sliceFinset (Fin 4) 2 ×ˢ sliceFinset (Fin 4) 2)).card =
          (Finset.univ.filter fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦
            hammingWeight p.1 = 2 ∧ hammingWeight p.2 = 2 ∧ P p = true).card from by
          congr 1; ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, mem_sliceFinset_iff, Finset.mem_univ,
            true_and, Set.mem_ofPred_eq, and_assoc], hm]
      norm_num [Nat.choose]
    have h1 : couplingProb (Fin 4) 2 {ω | ExclusivelyIn ω.1 ω.2.1 A} = 4 / 9 := by
      rw [show {ω : CouplingSpace (Fin 4) | ExclusivelyIn ω.1 ω.2.1 A} =
          {ω | xor (A_b ω.1) (A_b ω.2.1) = true} from by
          ext ω; simp only [exclusivelyIn_def, Set.mem_ofPred_eq, A]
          cases A_b ω.1 <;> cases A_b ω.2.1 <;> decide,
        hcard_pair (fun p ↦ xor (A_b p.1) (A_b p.2)) 16 (by decide)]; norm_num
    have h2 : couplingProb (Fin 4) 2
        {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < (3 / 4 : ℝ) * 4} = 5 / 6 := by
      rw [show {ω : CouplingSpace (Fin 4) | (disagreeDist ω.1 ω.2.1 : ℝ) < (3 / 4 : ℝ) * 4} =
          {ω | decide (disagreeDist ω.1 ω.2.1 < 3) = true} from by
          ext ω; simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
          exact ⟨fun h ↦ Nat.cast_lt.mp (show (disagreeDist ω.1 ω.2.1 : ℝ) < ((3 : ℕ) : ℝ) by
              push_cast; linarith),
            fun h ↦ by have : (disagreeDist ω.1 ω.2.1 : ℝ) < 3 := Nat.cast_lt.mpr h; linarith⟩,
        hcard_pair (fun p ↦ decide (disagreeDist p.1 p.2 < 3)) 30 (by decide)]; norm_num
    have h12 : couplingProb (Fin 4) 2 {ω | ExclusivelyIn ω.1 ω.2.1 A ∧
        (disagreeDist ω.1 ω.2.1 : ℝ) < (3 / 4 : ℝ) * 4} = 4 / 9 := by
      rw [show {ω : CouplingSpace (Fin 4) | ExclusivelyIn ω.1 ω.2.1 A ∧
          (disagreeDist ω.1 ω.2.1 : ℝ) < (3 / 4 : ℝ) * 4} =
          {ω | (xor (A_b ω.1) (A_b ω.2.1) && decide (disagreeDist ω.1 ω.2.1 < 3)) = true} from by
          ext ω; simp only [exclusivelyIn_def, Set.mem_ofPred_eq, Bool.and_eq_true,
            decide_eq_true_eq, A]
          refine ⟨fun ⟨hA, hd⟩ ↦ ⟨by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all,
            Nat.cast_lt.mp (show (disagreeDist ω.1 ω.2.1 : ℝ) < ((3 : ℕ) : ℝ) by
              push_cast; linarith)⟩, fun ⟨hx, hd⟩ ↦ ⟨by
            cases h1' : A_b ω.1 <;> cases h2' : A_b ω.2.1 <;> simp_all, by
            have : (disagreeDist ω.1 ω.2.1 : ℝ) < 3 := Nat.cast_lt.mpr hd; linarith⟩⟩,
        hcard_pair (fun p ↦ xor (A_b p.1) (A_b p.2) && decide (disagreeDist p.1 p.2 < 3))
          16 (by decide)]; norm_num
    rw [h1, h2, h12]; norm_num

/-- **Erratum #1 counterexample**: the literal non-involutive condition
"$\sigma(e) = \sigma(f) \Rightarrow \sigma(f) = \sigma(e)$" together with mapping type-$(1,0)$
points to type-$(0,1)$ points and fixing singletons allows ${\bf Z}^{(j)}$ to exit
$\Omega_{k,E}$. -/
theorem exists_literal_matching_exits_slice :
    ∃ (x y : Fin 4 → Bool) (σ : Fin 4 → Fin 4) (A : Set (Fin 4 → Bool)) (T : DecisionTree (Fin 4)),
      x ∈ sliceSet (Fin 4) 2 ∧ y ∈ sliceSet (Fin 4) 2 ∧
      (∀ e f, σ e = σ f → σ f = σ e) ∧
      (∀ f, x f = y f → σ f = f) ∧
      (∀ e, x e = true ∧ y e = false → x (σ e) = false ∧ y (σ e) = true) ∧
      ¬Function.Involutive σ ∧
      IsUpperSet A ∧
      coupledZ A T (x, y, σ) 2 ∉ sliceSet (Fin 4) 2 := by
  let x : Fin 4 → Bool := ![true, false, true, false]
  let y : Fin 4 → Bool := ![false, true, false, true]
  let σ : Fin 4 → Fin 4 := ![1, 2, 1, 0]
  let A : Set (Fin 4 → Bool) := {z | z 0 = true ∧ z 2 = true}
  let T : DecisionTree (Fin 4) :=
    { first := 0
      next := fun {m} _ hm es _ ↦
        if h0 : ∀ i : Fin m, (2 : Fin 4) ≠ es i then ⟨2, h0⟩
        else if h1 : ∀ i : Fin m, (1 : Fin 4) ≠ es i then ⟨1, h1⟩
        else if h2 : ∀ i : Fin m, (0 : Fin 4) ≠ es i then ⟨0, h2⟩
        else ⟨3, fun i hi ↦ by
          have hall : Function.Surjective es := fun v ↦ by
            fin_cases v
            · by_contra h; push Not at h; exact h2 (fun j hj ↦ h j hj.symm)
            · by_contra h; push Not at h; exact h1 (fun j hj ↦ h j hj.symm)
            · by_contra h; push Not at h; exact h0 (fun j hj ↦ h j hj.symm)
            · exact ⟨i, hi.symm⟩
          have hcard := Fintype.card_le_of_surjective es hall
          simp only [Fintype.card_fin] at hm hcard; omega⟩ }
  refine ⟨x, y, σ, A, T, by rw [mem_sliceSet_iff]; decide, by rw [mem_sliceSet_iff]; decide,
    fun _ _ h ↦ h.symm, by decide, by decide,
    fun hinv ↦ by have := hinv 0; revert this; decide,
    fun z₁ z₂ hle ⟨hz0, hz2⟩ ↦
      ⟨Bool.eq_true_of_true_le (hz0 ▸ hle 0), Bool.eq_true_of_true_le (hz2 ▸ hle 2)⟩, ?_⟩
  have hq0 : querySeq T x ⟨0, by decide⟩ = 0 := querySeq_zero T x (by decide)
  have hq1 : querySeq T x ⟨1, by decide⟩ = 2 := by
    rw [querySeq_succ T x (by decide) (by decide)]; rfl
  have hdet2 : DeterminesAt A T x 2 := by
    refine ⟨by norm_num, by decide, fun z hz ↦ ?_⟩
    have hz0 := hz 0 (mem_queriedFinset_iff.mpr ⟨⟨0, by decide⟩, by decide, hq0⟩)
    have hz2 := hz 2 (mem_queriedFinset_iff.mpr ⟨⟨1, by decide⟩, by decide, hq1⟩)
    simp only [A, Set.mem_ofPred_eq, x, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hz0 hz2 ⊢
    simp [hz0, hz2]
  have hτ2 : stoppingTime A T x = 2 := by
    refine le_antisymm (stoppingTime_le_of_determinesAt hdet2) ?_
    by_contra hlt; push Not at hlt
    have hτ1 : stoppingTime A T x = 1 :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (one_le_stoppingTime A T x)
    have hdet1 := determinesAt_stoppingTime A T x
    rw [hτ1] at hdet1
    have hcontra := (hdet1.2.2 ![true, false, false, false] fun e he ↦ by
      rcases mem_queriedFinset_iff.mp he with ⟨⟨iv, hiv⟩, hi, rfl⟩
      rw [(Fin.ext (by dsimp only at hi ⊢; omega) :
        (⟨iv, hiv⟩ : Fin (Fintype.card (Fin 4))) = ⟨0, by decide⟩), hq0]; decide).mpr (by decide)
    revert hcontra; decide
  have hz1 : coupledZ A T (x, y, σ) 1 = ![false, true, true, false] := by
    rw [coupledZ_succ_of_le A T (x, y, σ) (by dsimp only; omega)]
    simp only [hq0]; ext i; fin_cases i <;> decide
  have hz2 : coupledZ A T (x, y, σ) 2 = ![false, true, false, false] := by
    rw [coupledZ_succ_of_le A T (x, y, σ) (by dsimp only; omega), hz1]
    simp only [hq1]; ext i; fin_cases i <;> decide
  rw [hz2, mem_sliceSet_iff]; decide

end RemarkAndErratum

end Papers.arxiv_2210_16100
