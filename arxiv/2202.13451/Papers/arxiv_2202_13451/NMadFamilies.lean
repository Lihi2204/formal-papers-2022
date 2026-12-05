module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Jardón Santos, "A note on infinite
   partitions of free products of Boolean algebras", arXiv:2202.13451,
   https://arxiv.org/abs/2202.13451. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.ProductInvariants
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants

import Papers.arxiv_2202_13451.RothbergerBound
import Papers.arxiv_2202_13451.SplittingBound

/-!
# $n$-Mad Families and Finite Free Powers of $\mathcal{P}(\omega)/\mathrm{fin}$

This module formalizes $n$-almost disjoint ($n$-ad) and maximal $n$-almost disjoint ($n$-mad)
families on $\mathbb{N}$, the cardinal invariant $\mathfrak{a}(n)$ (`Cardinal.nMadNumber n`), its
identification with the partition number of finite free powers
$\bigoplus_{i < n} \mathcal{P}(\omega)/\mathrm{fin}$, Jardón's splitting and Rothberger-gap
lower bounds, Monk Problem 8 counterexample constraints, and internal ZFC model-configuration
predicates (`Cardinal.JardonQuestionOneProp`, `Cardinal.JardonQuestionTwoProp`) for Jardón's open
questions (consistency of these configurations over ZFC being metamathematical).

## Main declarations

- `BooleanAlgebra.FreePower.twoOrderIso`, `BooleanAlgebra.FreePower.twoOrderIso_def`,
  `BooleanAlgebra.FreePower.twoOrderIso_rectPi`,
  `BooleanAlgebra.FreePower.exists_fin_disjoint_rectPi_eq`
- `BooleanAlgebra.pseudointersectionNumber_freePower_eq`,
  `BooleanAlgebra.partitionNumber_freePower_succ_le`,
  `BooleanAlgebra.aleph_one_le_partitionNumber_freePower_pomegaFin`
- `Set.IsNAdFamily`, `Set.isNAdFamily_def`, `Set.isNAdFamily_iff`, `Set.IsNAdFamily.mono`,
  `Set.IsNAdFamily.infinite_of_mem`, `Set.IsNAdFamily.exists_finite_inter`
- `Set.IsMaximalNAdFamily`, `Set.isMaximalNAdFamily_def`, `Set.isMaximalNAdFamily_iff`,
  `Set.IsMaximalNAdFamily.isNAdFamily`, `Set.IsMaximalNAdFamily.infinite`,
  `Set.IsMaximalNAdFamily.exists_infinite_inter`, `Set.isMaximalNAdFamily_iff_not_insert`,
  `Set.not_isMaximalNAdFamily_zero`, `Set.not_isMaximalNAdFamily_singleton_const_univ`
- `Cardinal.nMadNumber`, `Cardinal.nMadNumber_def`,
  `Cardinal.nMadNumber_le_of_isMaximalNAdFamily`, `Cardinal.nMadNumber_zero_eq_zero`,
  `Cardinal.exists_isMaximalNAdFamily_card_eq`, `Cardinal.le_nMadNumber_iff`,
  `Cardinal.nMadNumber_one_eq_almostDisjointnessNumber`,
  `Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin`
- `Cardinal.aleph_one_le_nMadNumber`, `Cardinal.nMadNumber_succ_le`,
  `Cardinal.nMadNumber_le_almostDisjointnessNumber`,
  `Cardinal.min_splittingNumber_nMadNumber_le_nMadNumber_succ`,
  `Cardinal.min_splittingNumber_nMadNumber_pred_le_nMadNumber`,
  `Cardinal.boundingNumber_le_nMadNumber_two`
- `Cardinal.JardonQuestionOneProp`, `Cardinal.jardonQuestionOneProp_def`,
  `Cardinal.jardonQuestionOneProp_iff`, `Cardinal.JardonQuestionTwoProp`,
  `Cardinal.jardonQuestionTwoProp_def`, `Cardinal.jardonQuestionTwoProp_iff`,
  `Cardinal.jardonQuestionOneProp_of_two`,
  `Cardinal.not_monk_and_not_ch_of_jardonQuestionOneProp`,
  `Cardinal.not_monk_and_not_ch_of_jardonQuestionTwoProp`
- `BooleanAlgebra.splittingNumber_lt_of_partitionNumber_freePower_pomegaFin_lt`,
  `BooleanAlgebra.splittingNumber_lt_pred_of_partitionNumber_freePower_lt`,
  `BooleanAlgebra.splittingNumber_and_boundingNumber_lt_of_partitionNumber_freePower_two_lt`,
  `BooleanAlgebra.splittingNumber_and_boundingNumber_lt_of_freeProduct_pomegaFin_lt`,
  `BooleanAlgebra.pomegaFin_freePower_nmad_eq_aleph_one_of_ch`,
  `BooleanAlgebra.pomegaFin_freePower_nmad_witness`

## Source correspondence

- `main.tex` (`\label{n-mad}`):
  - Definition of $n$-ad and $n$-mad families and $\mathfrak{a}(n)$:
    `Set.IsNAdFamily`, `Set.IsMaximalNAdFamily`, `Cardinal.nMadNumber`,
    `Cardinal.nMadNumber_one_eq_almostDisjointnessNumber`,
    `Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin`.
  - Corollary on $n$-mad cardinal-invariant inequalities (lines 192–206, following `\label{n-mad}`):
    `Cardinal.nMadNumber_succ_le`, `Cardinal.nMadNumber_le_almostDisjointnessNumber`,
    `Cardinal.min_splittingNumber_nMadNumber_le_nMadNumber_succ`,
    `Cardinal.min_splittingNumber_nMadNumber_pred_le_nMadNumber`,
    `Cardinal.boundingNumber_le_nMadNumber_two`.
  - Discussion on counterexample models to Monk's free-product partition problem for finite free
    powers of $\mathcal{P}(\omega)/\mathrm{fin}$ (line 208):
    `BooleanAlgebra.splittingNumber_lt_of_partitionNumber_freePower_pomegaFin_lt`,
    `BooleanAlgebra.splittingNumber_lt_pred_of_partitionNumber_freePower_lt`,
    `BooleanAlgebra.splittingNumber_and_boundingNumber_lt_of_partitionNumber_freePower_two_lt`,
    `BooleanAlgebra.splittingNumber_and_boundingNumber_lt_of_freeProduct_pomegaFin_lt`.
  - Unlabelled open consistency questions (lines 210–216, internal ZFC cardinal-configuration
    predicates and conditional implications): `Cardinal.JardonQuestionOneProp`,
    `Cardinal.JardonQuestionTwoProp`, `Cardinal.jardonQuestionOneProp_of_two`,
    `Cardinal.not_monk_and_not_ch_of_jardonQuestionOneProp`,
    `Cardinal.not_monk_and_not_ch_of_jardonQuestionTwoProp`.

## Formalization notes

Note that `Set.IsNAdFamily` / `Set.IsMaximalNAdFamily` and `Cardinal.nMadNumber` are
defined for all `n : ℕ` (with `n = 0` degenerating cleanly via `Set.not_isMaximalNAdFamily_zero`
and `Cardinal.nMadNumber_zero_eq_zero`), for `2 ≤ n` the hypothesis
`partitionNumber (FreePower B n) < partitionNumber B` yields `Cardinal.splittingNumber <
Cardinal.almostDisjointnessNumber` while the step hypothesis `partitionNumber (FreePower B n) <
partitionNumber (FreePower B (n - 1))` yields `Cardinal.splittingNumber < Cardinal.nMadNumber
(n - 1)`, and the open consistency questions are represented internally as ZFC `Prop` predicates
(`Cardinal.JardonQuestionOneProp`, `Cardinal.JardonQuestionTwoProp`).
-/

@[expose] public section

open scoped Cardinal

universe u

namespace Papers.arxiv_2202_13451

/-! ### Finite free powers: box decompositions and partition-number bounds -/

namespace BooleanAlgebra

open _root_.BooleanAlgebra

namespace FreePower

open _root_.BooleanAlgebra.FreePower

/-- Canonical order isomorphism identifying the two-fold free power `FreePower B 2` with the
binary free product `FreeProduct B B`. -/
noncomputable def twoOrderIso (B : Type*) [BooleanAlgebra B] :
    FreePower B 2 ≃o FreeProduct B B :=
  (succOrderIso B 1).trans (FreeProduct.orderIso (OrderIso.refl B) (oneOrderIso B))

/-- Definitional formula for `BooleanAlgebra.FreePower.twoOrderIso`. -/
theorem twoOrderIso_def (B : Type*) [BooleanAlgebra B] :
    twoOrderIso B =
      (succOrderIso B 1).trans (FreeProduct.orderIso (OrderIso.refl B) (oneOrderIso B)) :=
  rfl

/-- Evaluation of `BooleanAlgebra.FreePower.twoOrderIso` on a basic box `rectPi b`. -/
@[simp, grind =]
theorem twoOrderIso_rectPi {B : Type*} [BooleanAlgebra B] (b : Fin 2 → B) :
    twoOrderIso B (rectPi b) = FreeProduct.rect (b 0) (b 1) := by
  rw [twoOrderIso_def, OrderIso.trans_apply, succOrderIso_rectPi, FreeProduct.orderIso_rect,
    OrderIso.refl_apply, oneOrderIso_rectPi]
  rfl

/-- Finite pairwise-disjoint nonzero box normal form for `FreePower B n`. -/
theorem exists_fin_disjoint_rectPi_eq {B : Type*} [BooleanAlgebra B] {n : ℕ}
    (c : FreePower B n) :
    ∃ (k : ℕ) (b : Fin k → Fin n → B),
      (∀ j i, b j i ≠ ⊥) ∧
      (Pairwise fun j₁ j₂ ↦ Disjoint (rectPi (b j₁)) (rectPi (b j₂))) ∧
      c = Finset.univ.sup fun j ↦ rectPi (b j) := by
  classical
  induction n with
  | zero =>
    by_cases hc : zeroOrderIso B c = true
    · refine ⟨1, fun _ ↦ Fin.elim0, fun _ i ↦ Fin.elim0 i, fun j₁ j₂ hne ↦
        False.elim (hne (Subsingleton.elim j₁ j₂)), ?_⟩
      apply (zeroOrderIso B).injective
      rw [hc]
      have hsup : (Finset.univ.sup fun _ : Fin 1 ↦ rectPi (Fin.elim0 : Fin 0 → B)) =
          rectPi (Fin.elim0 : Fin 0 → B) := by simp
      rw [hsup, zeroOrderIso_rectPi]
    · have hbot : c = ⊥ := (zeroOrderIso B).injective
        ((Bool.eq_false_iff.mpr hc).trans (map_bot (zeroOrderIso B)).symm)
      exact ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, by simp [hbot]⟩
  | succ m ih =>
    obtain ⟨p, a, d, hne_ad, hdisj_a, hrect⟩ :=
      FreeProduct.exists_fin_disjoint_left_rect_eq (succOrderIso B m c)
    choose kr br hbr_ne hbr_disj hdr using fun r : Fin p ↦ ih (d r)
    let k : ℕ := Fintype.card (Σ r : Fin p, Fin (kr r))
    let e : Fin k ≃ (Σ r : Fin p, Fin (kr r)) := (Fintype.equivFin _).symm
    let b : Fin k → Fin (m + 1) → B := fun u ↦ Fin.cons (a (e u).1) (br (e u).1 (e u).2)
    refine ⟨k, b, ?_, ?_, ?_⟩
    · intro u i
      exact Fin.cases (hne_ad (e u).1).1 (fun l ↦ hbr_ne (e u).1 (e u).2 l) i
    · intro u₁ u₂ hne
      have hpair_disj : ∀ x₁ x₂ : (Σ r : Fin p, Fin (kr r)), x₁ ≠ x₂ →
          Disjoint (rectPi (Fin.cons (a x₁.1) (br x₁.1 x₁.2)))
            (rectPi (Fin.cons (a x₂.1) (br x₂.1 x₂.2))) := by
        rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hne_x
        by_cases hr : r₁ = r₂
        · subst hr
          have hj : j₁ ≠ j₂ := fun h ↦ hne_x (by subst h; rfl)
          obtain ⟨i, hi⟩ := disjoint_rectPi_iff.mp (hbr_disj r₁ hj)
          exact disjoint_rectPi_iff.mpr ⟨i.succ, by simpa using hi⟩
        · exact disjoint_rectPi_iff.mpr ⟨0, by simpa using hdisj_a hr⟩
      exact hpair_disj (e u₁) (e u₂) (e.injective.ne hne)
    · apply (succOrderIso B m).injective
      rw [hrect, map_finset_sup]
      simp only [Function.comp_def, succOrderIso_rectPi]
      have hcons :
          (Finset.univ.sup fun u : Fin k ↦
            FreeProduct.rect (b u 0) (rectPi (Fin.tail (b u)))) =
            Finset.univ.sup fun u : Fin k ↦
              FreeProduct.rect (a (e u).1) (rectPi (br (e u).1 (e u).2)) :=
        Finset.sup_congr rfl fun u _ ↦ by simp [b]
      have hreindex :
          (Finset.univ.sup fun u : Fin k ↦
            FreeProduct.rect (a (e u).1) (rectPi (br (e u).1 (e u).2))) =
            Finset.univ.sup fun x : (Σ r : Fin p, Fin (kr r)) ↦
              FreeProduct.rect (a x.1) (rectPi (br x.1 x.2)) := by
        rw [← Finset.map_univ_equiv e, Finset.sup_map]; rfl
      rw [hcons, hreindex, ← Finset.univ_sigma_univ, Finset.sup_sigma]
      refine Finset.sup_congr rfl fun r _ ↦ ?_
      rw [hdr r, FreeProduct.rect_def, map_finset_sup, Finset.sup_inf_distrib_left]
      exact Finset.sup_congr rfl fun j _ ↦ rfl

end FreePower

section FreePowerInvariants

/-- Every positive finite free power `FreePower B n` (`1 ≤ n`) of an infinite Boolean algebra `B`
has the same pseudointersection number as `B`. -/
theorem pseudointersectionNumber_freePower_eq {B : Type u} [BooleanAlgebra B] [Infinite B]
    {n : ℕ} (hn : 1 ≤ n) :
    pseudointersectionNumber (FreePower B n) = pseudointersectionNumber B := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    rcases m with _ | m'
    · exact (FreePower.oneOrderIso B).pseudointersectionNumber_eq
    · have hm : 0 < m' + 1 := Nat.succ_pos m'
      have hinf : Infinite (FreePower B (m' + 1)) := FreePower.instInfinite hm
      rw [(FreePower.succOrderIso B (m' + 1)).pseudointersectionNumber_eq,
        pseudointersectionNumber_freeProduct_eq_min, ih (Nat.succ_le_succ (Nat.zero_le m')),
        min_self]

/-- Partition numbers of positive finite free powers are antitone:
`partitionNumber (FreePower B (n + 1)) ≤ partitionNumber (FreePower B n)` for `1 ≤ n`. -/
theorem partitionNumber_freePower_succ_le {B : Type u} [BooleanAlgebra B] [Infinite B]
    {n : ℕ} (hn : 1 ≤ n) :
    partitionNumber (FreePower B (n + 1)) ≤ partitionNumber (FreePower B n) := by
  have hinf : Infinite (FreePower B n) := FreePower.instInfinite hn
  rw [(FreePower.succOrderIso B n).partitionNumber_eq]
  exact partitionNumber_freeProduct_le_right

/-- Every positive finite free power of $\mathcal{P}(\omega)/\mathrm{fin}$ has uncountable
partition number: `ℵ₁ ≤ partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n)`
for all `1 ≤ n`. -/
theorem aleph_one_le_partitionNumber_freePower_pomegaFin {n : ℕ} (hn : 1 ≤ n) :
    ℵ₁ ≤ partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n) := by
  let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
  have hB_inf : Infinite B := infinite_pomegaFin
  have hB_part : ℵ₁ ≤ partitionNumber B := by
    rw [partitionNumber_pomegaFin_eq]
    exact Cardinal.aleph_one_le_almostDisjointnessNumber
  induction n with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    rcases m with _ | m'
    · rw [(FreePower.oneOrderIso B).partitionNumber_eq]
      exact hB_part
    · have hm : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
      have hFm_inf : Infinite (FreePower B (m' + 1)) := FreePower.instInfinite hm
      have hFm_part : ℵ₁ ≤ partitionNumber (FreePower B (m' + 1)) := ih hm
      have hlower := jardon_partitionNumber_freeProduct_lower_bound (A := B)
        (B := FreePower B (m' + 1))
      rw [(FreePower.succOrderIso B (m' + 1)).partitionNumber_eq]
      refine le_trans ?_ hlower
      exact le_min (le_min hB_part hFm_part)
        (aleph_one_le_pseudointersectionNumber_pomegaFin.trans (le_max_left _ _))

end FreePowerInvariants

end BooleanAlgebra

/-! ### $n$-almost disjoint and maximal $n$-almost disjoint families on `ℕ` -/

namespace Set

open _root_.Set

section NAdFamilies

/-- A family `ℱ : Set (Fin n → Set ℕ)` is an **$n$-almost disjoint ($n$-ad) family** if every
coordinate of every member is infinite and any two distinct members have finite intersection in at
least one coordinate. -/
def IsNAdFamily (n : ℕ) (ℱ : Set (Fin n → Set ℕ)) : Prop :=
  (∀ f ∈ ℱ, ∀ i : Fin n, (f i).Infinite) ∧
    ℱ.Pairwise fun f g ↦ ∃ i : Fin n, (f i ∩ g i).Finite

/-- Definitional formula for `Set.IsNAdFamily`. -/
theorem isNAdFamily_def (n : ℕ) (ℱ : Set (Fin n → Set ℕ)) :
    IsNAdFamily n ℱ = ((∀ f ∈ ℱ, ∀ i : Fin n, (f i).Infinite) ∧
      ℱ.Pairwise fun f g ↦ ∃ i : Fin n, (f i ∩ g i).Finite) := rfl

/-- Characterization of `Set.IsNAdFamily`. -/
@[simp, grind =]
theorem isNAdFamily_iff (n : ℕ) (ℱ : Set (Fin n → Set ℕ)) :
    IsNAdFamily n ℱ ↔ (∀ f ∈ ℱ, ∀ i : Fin n, (f i).Infinite) ∧
      ℱ.Pairwise fun f g ↦ ∃ i : Fin n, (f i ∩ g i).Finite := Iff.rfl

/-- Every subfamily of an $n$-ad family is an $n$-ad family. -/
theorem IsNAdFamily.mono {n : ℕ} {ℱ 𝒢 : Set (Fin n → Set ℕ)} (h𝒢 : IsNAdFamily n 𝒢)
    (hsub : ℱ ⊆ 𝒢) : IsNAdFamily n ℱ := ⟨fun f hf ↦ h𝒢.1 f (hsub hf), h𝒢.2.mono hsub⟩

/-- Every coordinate of a member of an $n$-ad family is infinite. -/
theorem IsNAdFamily.infinite_of_mem {n : ℕ} {ℱ : Set (Fin n → Set ℕ)} (hℱ : IsNAdFamily n ℱ)
    {f : Fin n → Set ℕ} (hf : f ∈ ℱ) (i : Fin n) : (f i).Infinite := hℱ.1 f hf i

/-- Any two distinct members of an $n$-ad family have finite intersection in some coordinate. -/
theorem IsNAdFamily.exists_finite_inter {n : ℕ} {ℱ : Set (Fin n → Set ℕ)}
    (hℱ : IsNAdFamily n ℱ) {f g : Fin n → Set ℕ} (hf : f ∈ ℱ) (hg : g ∈ ℱ) (hne : f ≠ g) :
    ∃ i : Fin n, (f i ∩ g i).Finite := hℱ.2 hf hg hne

/-- A family `ℱ : Set (Fin n → Set ℕ)` is a **maximal $n$-almost disjoint ($n$-mad) family** if
it is an infinite $n$-ad family meeting every $n$-tuple of infinite subsets of `ℕ` in an infinite
intersection in all coordinates simultaneously. -/
def IsMaximalNAdFamily (n : ℕ) (ℱ : Set (Fin n → Set ℕ)) : Prop :=
  IsNAdFamily n ℱ ∧ ℱ.Infinite ∧
    ∀ f : Fin n → Set ℕ, (∀ i : Fin n, (f i).Infinite) →
      ∃ g ∈ ℱ, ∀ i : Fin n, (f i ∩ g i).Infinite

/-- Definitional formula for `Set.IsMaximalNAdFamily`. -/
theorem isMaximalNAdFamily_def (n : ℕ) (ℱ : Set (Fin n → Set ℕ)) :
    IsMaximalNAdFamily n ℱ = (IsNAdFamily n ℱ ∧ ℱ.Infinite ∧
      ∀ f : Fin n → Set ℕ, (∀ i : Fin n, (f i).Infinite) →
        ∃ g ∈ ℱ, ∀ i : Fin n, (f i ∩ g i).Infinite) := rfl

/-- Characterization of `Set.IsMaximalNAdFamily`. -/
@[simp, grind =]
theorem isMaximalNAdFamily_iff (n : ℕ) (ℱ : Set (Fin n → Set ℕ)) :
    IsMaximalNAdFamily n ℱ ↔ IsNAdFamily n ℱ ∧ ℱ.Infinite ∧
      ∀ f : Fin n → Set ℕ, (∀ i : Fin n, (f i).Infinite) →
        ∃ g ∈ ℱ, ∀ i : Fin n, (f i ∩ g i).Infinite := Iff.rfl

/-- Every $n$-mad family is an $n$-ad family. -/
theorem IsMaximalNAdFamily.isNAdFamily {n : ℕ} {ℱ : Set (Fin n → Set ℕ)}
    (hℱ : IsMaximalNAdFamily n ℱ) : IsNAdFamily n ℱ := hℱ.1

/-- Every $n$-mad family is infinite. -/
theorem IsMaximalNAdFamily.infinite {n : ℕ} {ℱ : Set (Fin n → Set ℕ)}
    (hℱ : IsMaximalNAdFamily n ℱ) : ℱ.Infinite := hℱ.2.1

/-- Every $n$-tuple of infinite subsets of `ℕ` has infinite coordinatewise intersection with some
member of an $n$-mad family. -/
theorem IsMaximalNAdFamily.exists_infinite_inter {n : ℕ} {ℱ : Set (Fin n → Set ℕ)}
    (hℱ : IsMaximalNAdFamily n ℱ) {f : Fin n → Set ℕ} (hf : ∀ i : Fin n, (f i).Infinite) :
    ∃ g ∈ ℱ, ∀ i : Fin n, (f i ∩ g i).Infinite := hℱ.2.2 f hf

/-- Maximality of an $n$-ad family is equivalent to the impossibility of inserting any new
infinite-coordinate tuple while remaining an $n$-ad family. -/
theorem isMaximalNAdFamily_iff_not_insert {n : ℕ} {ℱ : Set (Fin n → Set ℕ)} :
    IsMaximalNAdFamily n ℱ ↔
      IsNAdFamily n ℱ ∧ ℱ.Infinite ∧
        ∀ f : Fin n → Set ℕ, (∀ i : Fin n, (f i).Infinite) → f ∉ ℱ →
          ¬ IsNAdFamily n (insert f ℱ) := by
  rw [isMaximalNAdFamily_iff]
  refine and_congr_right fun hnad ↦ and_congr_right fun _ ↦ ⟨fun hmax f _ hfn hins ↦ ?_, ?_⟩
  · obtain ⟨g, hgℱ, hfg⟩ := hmax f (hins.1 f (mem_insert f ℱ))
    have hne : f ≠ g := fun heq ↦ hfn (heq ▸ hgℱ)
    obtain ⟨i, hi⟩ := hins.2 (mem_insert f ℱ) (mem_insert_of_mem f hgℱ) hne
    exact hfg i hi
  · intro hno f hf_inf
    by_cases hfℱ : f ∈ ℱ
    · refine ⟨f, hfℱ, fun i ↦ ?_⟩
      simpa [inter_self] using hf_inf i
    · have hnot : ¬ IsNAdFamily n (insert f ℱ) := hno f hf_inf hfℱ
      rw [isNAdFamily_iff] at hnot
      push Not at hnot
      have hall : ∀ g ∈ insert f ℱ, ∀ i : Fin n, (g i).Infinite := by
        rintro g (rfl | hgℱ)
        · exact hf_inf
        · exact hnad.1 g hgℱ
      have hnpw := hnot hall
      rw [Set.pairwise_insert] at hnpw
      push Not at hnpw
      obtain ⟨g, hgℱ, -, hfail⟩ := hnpw hnad.2
      refine ⟨g, hgℱ, fun i ↦ ?_⟩
      by_contra hfin
      have hgfin : (g i ∩ f i).Infinite := hfail ⟨i, Set.not_infinite.mp hfin⟩ i
      rw [Set.inter_comm] at hgfin
      exact hfin hgfin

/-- Negative boundary witness: no family of `0`-tuples of subsets of `ℕ` is $0$-mad. -/
theorem not_isMaximalNAdFamily_zero (ℱ : Set (Fin 0 → Set ℕ)) : ¬ IsMaximalNAdFamily 0 ℱ :=
  fun h ↦ h.infinite (Set.toFinite ℱ)

/-- Negative sharpness witness: the singleton `{fun _ ↦ Set.univ}` is an $n$-ad family but is
never $n$-mad. -/
theorem not_isMaximalNAdFamily_singleton_const_univ (n : ℕ) :
    ¬ IsMaximalNAdFamily n {fun _ ↦ Set.univ} :=
  fun h ↦ h.infinite (Set.finite_singleton _)

end NAdFamilies

end Set

/-! ### The cardinal invariant $\mathfrak{a}(n)$ and its $\mathcal{P}(\omega)/\mathrm{fin}$
identification -/

namespace Cardinal

open _root_.Cardinal

section NMadNumber

/-- The **$n$-almost disjointness number** $\mathfrak{a}(n)$: the minimum cardinality of a
maximal $n$-almost disjoint ($n$-mad) family on `ℕ` (and `0` at `n = 0`). -/
noncomputable def nMadNumber (n : ℕ) : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ ℱ : Set (Fin n → Set ℕ), Set.IsMaximalNAdFamily n ℱ ∧ #ℱ = κ}

/-- Definitional formula for `Cardinal.nMadNumber`. -/
theorem nMadNumber_def (n : ℕ) :
    nMadNumber n =
      sInf {κ : Cardinal.{0} | ∃ ℱ : Set (Fin n → Set ℕ), Set.IsMaximalNAdFamily n ℱ ∧ #ℱ = κ} :=
  rfl

/-- Any $n$-mad family `ℱ` witnesses `nMadNumber n ≤ #ℱ`. -/
theorem nMadNumber_le_of_isMaximalNAdFamily {n : ℕ} {ℱ : Set (Fin n → Set ℕ)}
    (hℱ : Set.IsMaximalNAdFamily n ℱ) : nMadNumber n ≤ #ℱ := by
  rw [nMadNumber_def]
  exact csInf_le' ⟨ℱ, hℱ, rfl⟩

/-- At `n = 0`, `nMadNumber 0 = 0` since no $0$-mad family exists. -/
theorem nMadNumber_zero_eq_zero : nMadNumber 0 = 0 := by
  have hemp :
      {κ : Cardinal.{0} |
        ∃ ℱ : Set (Fin 0 → Set ℕ), Set.IsMaximalNAdFamily 0 ℱ ∧ #ℱ = κ} = ∅ := by
    ext κ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ℱ hℱ
    exact False.elim (Set.not_isMaximalNAdFamily_zero ℱ hℱ)
  rw [nMadNumber_def, hemp, Cardinal.sInf_empty]

private lemma exists_isMaximalNAdFamily {n : ℕ} (hn : 1 ≤ n) :
    ∃ ℱ : Set (Fin n → Set ℕ), Set.IsMaximalNAdFamily n ℱ := by
  let 𝒜 : Set (Set ℕ) := Topology.continuumMadFamily
  have h𝒜 : Topology.IsMaximalAlmostDisjointFamily 𝒜 :=
    Topology.isMaximalAlmostDisjointFamily_continuumMadFamily
  let i₀ : Fin n := ⟨0, hn⟩
  let pad : Set ℕ → (Fin n → Set ℕ) := fun A i ↦ if i.1 = 0 then A else Set.univ
  have hpad_inj : Function.Injective pad := fun A₁ A₂ h ↦ by
    have hi := congrFun h i₀
    simpa [pad, i₀] using hi
  refine ⟨pad '' 𝒜, ?_, h𝒜.infinite.image hpad_inj.injOn, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩ i
      by_cases hi : i.1 = 0
      · simpa [pad, hi] using h𝒜.isAlmostDisjointFamily.infinite_of_mem hA
      · simpa [pad, hi] using Set.infinite_univ
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      refine ⟨i₀, ?_⟩
      have hAB : A ≠ B := fun h ↦ hne (congrArg pad h)
      simpa [pad, i₀] using h𝒜.isAlmostDisjointFamily.finite_inter hA hB hAB
  · intro f hf
    obtain ⟨A, hA, hinf⟩ := h𝒜.exists_infinite_inter (hf i₀)
    refine ⟨pad A, ⟨A, hA, rfl⟩, fun i ↦ ?_⟩
    by_cases hi : i.1 = 0
    · have hi0 : i = i₀ := Fin.ext hi
      rw [hi0]
      simpa [pad, i₀] using hinf
    · simpa [pad, hi] using hf i

/-- For every `1 ≤ n`, there exists an $n$-mad family attaining cardinality `nMadNumber n`. -/
theorem exists_isMaximalNAdFamily_card_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ ℱ : Set (Fin n → Set ℕ), Set.IsMaximalNAdFamily n ℱ ∧ #ℱ = nMadNumber n := by
  obtain ⟨ℱ, hℱ⟩ := exists_isMaximalNAdFamily hn
  have hne :
      {κ : Cardinal.{0} |
        ∃ 𝒢 : Set (Fin n → Set ℕ), Set.IsMaximalNAdFamily n 𝒢 ∧ #𝒢 = κ}.Nonempty :=
    ⟨#ℱ, ℱ, hℱ, rfl⟩
  rw [nMadNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `nMadNumber n` for `1 ≤ n`. -/
theorem le_nMadNumber_iff {n : ℕ} (hn : 1 ≤ n) {κ : Cardinal.{0}} :
    κ ≤ nMadNumber n ↔
      ∀ ℱ : Set (Fin n → Set ℕ), Set.IsMaximalNAdFamily n ℱ → κ ≤ #ℱ := by
  refine ⟨fun h ℱ hℱ ↦ h.trans (nMadNumber_le_of_isMaximalNAdFamily hℱ), fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isMaximalNAdFamily_card_eq hn
  exact hcard ▸ h ℱ hℱ

/-- At `n = 1`, `nMadNumber 1` equals the classical almost disjointness number $\mathfrak{a}$. -/
theorem nMadNumber_one_eq_almostDisjointnessNumber :
    nMadNumber 1 = almostDisjointnessNumber := by
  let e : (Fin 1 → Set ℕ) ≃ Set ℕ := Equiv.funUnique (Fin 1) (Set ℕ)
  have hset :
      {κ : Cardinal.{0} | ∃ ℱ : Set (Fin 1 → Set ℕ), Set.IsMaximalNAdFamily 1 ℱ ∧ #ℱ = κ} =
        {κ : Cardinal.{0} |
          ∃ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧ #𝒜 = κ} := by
    ext κ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ℱ, hℱ, rfl⟩
      refine ⟨e '' ℱ, ?_, Cardinal.mk_image_eq e.injective⟩
      rw [Topology.isMaximalAlmostDisjointFamily_iff]
      refine ⟨⟨?_, ?_⟩, hℱ.infinite.image e.injective.injOn, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact hℱ.isNAdFamily.infinite_of_mem hf 0
      · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
        obtain ⟨i, hi⟩ := hℱ.isNAdFamily.exists_finite_inter hf hg (fun h ↦ hne (congrArg e h))
        rwa [Fin.eq_zero i] at hi
      · intro S hS
        obtain ⟨g, hgℱ, hg⟩ := hℱ.exists_infinite_inter (f := e.symm S) (fun _ ↦ hS)
        exact ⟨e g, ⟨g, hgℱ, rfl⟩, hg 0⟩
    · rintro ⟨𝒜, h𝒜, rfl⟩
      refine ⟨e.symm '' 𝒜, ?_, Cardinal.mk_image_eq e.symm.injective⟩
      rw [Set.isMaximalNAdFamily_iff, Set.isNAdFamily_iff]
      refine ⟨⟨?_, ?_⟩, h𝒜.infinite.image e.symm.injective.injOn, ?_⟩
      · rintro _ ⟨A, hA, rfl⟩ _
        exact h𝒜.isAlmostDisjointFamily.infinite_of_mem hA
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
        exact ⟨0, h𝒜.isAlmostDisjointFamily.finite_inter hA hB (fun h ↦ hne (congrArg e.symm h))⟩
      · intro f hf
        obtain ⟨A, hA𝒜, hinf⟩ := h𝒜.exists_infinite_inter (hf 0)
        exact ⟨e.symm A, ⟨A, hA𝒜, rfl⟩, fun i ↦ by rw [Fin.eq_zero i]; exact hinf⟩
  rw [nMadNumber_def, almostDisjointnessNumber_def, hset]

/-- For every `1 ≤ n`, `nMadNumber n` equals the partition number of the $n$-fold free power
`BooleanAlgebra.FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n`. -/
theorem nMadNumber_eq_partitionNumber_freePower_pomegaFin {n : ℕ} (hn : 1 ≤ n) :
    nMadNumber n =
      BooleanAlgebra.partitionNumber
        (BooleanAlgebra.FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n) := by
  let I := Order.Ideal.finiteIdeal ℕ
  let B := I.BooleanQuotient
  have hB_inf : Infinite B := BooleanAlgebra.infinite_pomegaFin
  have hFn_inf : Infinite (BooleanAlgebra.FreePower B n) :=
    BooleanAlgebra.FreePower.instInfinite hn
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP, hPinf, hPcard⟩ :=
      BooleanAlgebra.exists_isPartition_card_eq (B := BooleanAlgebra.FreePower B n)
    choose k b hb_ne hb_disj hb_eq using
      fun p : P ↦ BooleanAlgebra.FreePower.exists_fin_disjoint_rectPi_eq p.1
    have hk_pos : ∀ p : P, 0 < k p := fun p ↦ by
      by_contra h0
      have hbot : p.1 = ⊥ := by simpa [Nat.eq_zero_of_not_pos h0] using hb_eq p
      exact hP.1.1 (hbot ▸ p.2)
    let J := Σ p : P, Fin (k p)
    have hJ_le : #J ≤ #P := by
      have hinj : Function.Injective (fun α : J ↦ (α.1, (α.2 : ℕ))) := fun α β h ↦ by
        rcases α with ⟨p, j₁⟩; rcases β with ⟨q, j₂⟩
        obtain rfl : p = q := congrArg Prod.fst h
        exact congrArg (Sigma.mk p) (Fin.ext (congrArg Prod.snd h))
      calc
        #J ≤ #(P × ℕ) := mk_le_of_injective hinj
        _ = #P * ℵ₀ := by simp
        _ = #P := mul_eq_left (aleph0_le_mk_set.mpr hPinf) (aleph0_le_mk_set.mpr hPinf)
            aleph0_ne_zero
    have hP_sub_inf : Infinite P := hPinf.to_subtype
    have hJ_inf : Infinite J :=
      Infinite.of_injective (fun p : P ↦ (⟨p, ⟨0, hk_pos p⟩⟩ : J)) fun _ _ h ↦
        congrArg Sigma.fst h
    let box : J → BooleanAlgebra.FreePower B n :=
      fun α ↦ BooleanAlgebra.FreePower.rectPi (b α.1 α.2)
    have hbox_disj : Pairwise fun α β : J ↦ Disjoint (box α) (box β) := by
      rintro ⟨p, j₁⟩ ⟨q, j₂⟩ hne
      by_cases hpq : p = q
      · subst hpq; exact hb_disj p (fun h ↦ hne (by subst h; rfl))
      · exact (hP.1.2 p.2 q.2 (fun h ↦ hpq (Subtype.ext h))).mono
          (hb_eq p ▸ Finset.le_sup (f := fun j ↦ BooleanAlgebra.FreePower.rectPi (b p j))
            (Finset.mem_univ j₁))
          (hb_eq q ▸ Finset.le_sup (f := fun j ↦ BooleanAlgebra.FreePower.rectPi (b q j))
            (Finset.mem_univ j₂))
    let X : J → Fin n → Set ℕ :=
      fun α i ↦ Classical.choose (I.mkBooleanQuotient_surjective (b α.1 α.2 i))
    have hX_mk : ∀ α : J, ∀ i : Fin n, I.mkBooleanQuotient (X α i) = b α.1 α.2 i :=
      fun α i ↦ Classical.choose_spec (I.mkBooleanQuotient_surjective (b α.1 α.2 i))
    have hX_inj : Function.Injective X := fun α β h ↦ by
      by_contra hne
      have hbox_eq : box α = box β :=
        congrArg BooleanAlgebra.FreePower.rectPi
          (funext fun i ↦ by rw [← hX_mk α i, ← hX_mk β i, h])
      have hbot : box α = ⊥ := by
        have hd : Disjoint (box α) (box β) := hbox_disj hne
        rw [hbox_eq, disjoint_self] at hd; exact hbox_eq.trans hd
      obtain ⟨i, hi⟩ := BooleanAlgebra.FreePower.rectPi_eq_bot_iff.mp hbot
      exact hb_ne α.1 α.2 i hi
    let ℱ : Set (Fin n → Set ℕ) := Set.range X
    have hℱ_mad : Set.IsMaximalNAdFamily n ℱ := by
      rw [Set.isMaximalNAdFamily_iff, Set.isNAdFamily_iff]
      refine ⟨⟨?_, ?_⟩, Set.infinite_range_of_injective hX_inj, ?_⟩
      · rintro _ ⟨α, rfl⟩ i
        refine Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mp ?_
        rw [hX_mk α i]; exact hb_ne α.1 α.2 i
      · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
        obtain ⟨i, hi⟩ := BooleanAlgebra.FreePower.disjoint_rectPi_iff.mp
          (hbox_disj (fun h ↦ hne (congrArg X h)))
        refine ⟨i, Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mp ?_⟩
        rw [hX_mk α i, hX_mk β i]; exact hi
      · intro f hf
        let y : BooleanAlgebra.FreePower B n :=
          BooleanAlgebra.FreePower.rectPi fun i ↦ I.mkBooleanQuotient (f i)
        have hy_ne : y ≠ ⊥ := BooleanAlgebra.FreePower.rectPi_ne_bot_iff.mpr fun i ↦
          Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr (hf i)
        obtain ⟨p, hpP, hpy⟩ := hP.2 y hy_ne
        have hdisj_all : ¬ ∀ j : Fin (k ⟨p, hpP⟩), Disjoint (box ⟨⟨p, hpP⟩, j⟩) y := by
          intro hall; apply hpy; change Disjoint (⟨p, hpP⟩ : P).1 y
          rw [hb_eq ⟨p, hpP⟩]; exact Finset.disjoint_sup_left.mpr fun j _ ↦ hall j
        push Not at hdisj_all
        obtain ⟨j, hj⟩ := hdisj_all
        refine ⟨X ⟨⟨p, hpP⟩, j⟩, ⟨⟨⟨p, hpP⟩, j⟩, rfl⟩, fun i hfin ↦ hj ?_⟩
        refine BooleanAlgebra.FreePower.disjoint_rectPi_iff.mpr ⟨i, ?_⟩
        rw [← hX_mk ⟨⟨p, hpP⟩, j⟩ i, Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff,
          Set.inter_comm]
        exact hfin
    have hℱ_card : #ℱ = #J := by simpa only [lift_id] using mk_range_eq_of_injective hX_inj
    exact (nMadNumber_le_of_isMaximalNAdFamily hℱ_mad).trans
      (hℱ_card.trans_le (hJ_le.trans_eq hPcard))
  · obtain ⟨ℱ, hℱ, hℱ_card⟩ := exists_isMaximalNAdFamily_card_eq hn
    let box : (Fin n → Set ℕ) → BooleanAlgebra.FreePower B n :=
      fun f ↦ BooleanAlgebra.FreePower.rectPi fun i ↦ I.mkBooleanQuotient (f i)
    have hinjOn : Set.InjOn box ℱ := by
      intro f hf g hg hfg
      by_contra hne
      obtain ⟨i, hi⟩ := hℱ.isNAdFamily.exists_finite_inter hf hg hne
      have hdisj : Disjoint (box f) (box g) := BooleanAlgebra.FreePower.disjoint_rectPi_iff.mpr
        ⟨i, Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mpr hi⟩
      rw [hfg, disjoint_self] at hdisj
      obtain ⟨j, hj⟩ := BooleanAlgebra.FreePower.rectPi_eq_bot_iff.mp hdisj
      exact Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr
        (hℱ.isNAdFamily.infinite_of_mem hg j) hj
    let P : Set (BooleanAlgebra.FreePower B n) := box '' ℱ
    have hP_part : BooleanAlgebra.IsPartition P := by
      rw [BooleanAlgebra.isPartition_iff, BooleanAlgebra.isDisjointFamily_iff]
      refine ⟨⟨?_, ?_⟩, fun x hx ↦ ?_⟩
      · rintro ⟨f, hf, hbot⟩
        obtain ⟨i, hi⟩ := BooleanAlgebra.FreePower.rectPi_eq_bot_iff.mp hbot
        exact Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr
          (hℱ.isNAdFamily.infinite_of_mem hf i) hi
      · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
        obtain ⟨i, hi⟩ := hℱ.isNAdFamily.exists_finite_inter hf hg (fun h ↦ hne (congrArg box h))
        exact BooleanAlgebra.FreePower.disjoint_rectPi_iff.mpr
          ⟨i, Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mpr hi⟩
      · obtain ⟨k, b, hb_ne, rfl⟩ := BooleanAlgebra.FreePower.exists_fin_rectPi_eq x
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact False.elim (hx (by simp))
        · let j₀ : Fin k := ⟨0, hk⟩
          let X : Fin n → Set ℕ :=
            fun i ↦ Classical.choose (I.mkBooleanQuotient_surjective (b j₀ i))
          have hX_mk : ∀ i : Fin n, I.mkBooleanQuotient (X i) = b j₀ i :=
            fun i ↦ Classical.choose_spec (I.mkBooleanQuotient_surjective (b j₀ i))
          have hX_inf : ∀ i : Fin n, (X i).Infinite := fun i ↦
            Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mp ((hX_mk i).symm ▸ hb_ne j₀ i)
          obtain ⟨g, hgℱ, hgX⟩ := hℱ.exists_infinite_inter hX_inf
          refine ⟨box g, ⟨g, hgℱ, rfl⟩, fun hdisj ↦ ?_⟩
          obtain ⟨i, hi⟩ := BooleanAlgebra.FreePower.disjoint_rectPi_iff.mp
            (hdisj.mono_right (Finset.le_sup (f := fun j ↦ BooleanAlgebra.FreePower.rectPi (b j))
              (Finset.mem_univ j₀)))
          rw [← hX_mk i, Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff,
            Set.inter_comm] at hi
          exact hgX i hi
    have hP_inf : P.Infinite := hℱ.infinite.image hinjOn
    have hP_card : #P = nMadNumber n := (mk_image_eq_of_injOn box ℱ hinjOn).trans hℱ_card
    exact hP_card ▸ BooleanAlgebra.partitionNumber_le_of_isPartition hP_part hP_inf

end NMadNumber

/-! ### Main ZFC inequalities for $\mathfrak{a}(n)$ -/

section NMadInequalities

/-- For every `1 ≤ n`, `ℵ₁ ≤ nMadNumber n`. -/
theorem aleph_one_le_nMadNumber {n : ℕ} (hn : 1 ≤ n) : ℵ₁ ≤ nMadNumber n := by
  rw [nMadNumber_eq_partitionNumber_freePower_pomegaFin hn]
  exact BooleanAlgebra.aleph_one_le_partitionNumber_freePower_pomegaFin hn

/-- Monotonicity of $\mathfrak{a}(n)$: `nMadNumber (n + 1) ≤ nMadNumber n` for all `1 ≤ n`. -/
theorem nMadNumber_succ_le {n : ℕ} (hn : 1 ≤ n) : nMadNumber (n + 1) ≤ nMadNumber n := by
  have hB_inf : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
    BooleanAlgebra.infinite_pomegaFin
  rw [nMadNumber_eq_partitionNumber_freePower_pomegaFin hn,
    nMadNumber_eq_partitionNumber_freePower_pomegaFin (Nat.le_succ_of_le hn)]
  exact BooleanAlgebra.partitionNumber_freePower_succ_le hn

/-- Upper bound `nMadNumber n ≤ almostDisjointnessNumber` for all `1 ≤ n`. -/
theorem nMadNumber_le_almostDisjointnessNumber {n : ℕ} (hn : 1 ≤ n) :
    nMadNumber n ≤ almostDisjointnessNumber := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    rcases m with _ | m'
    · exact nMadNumber_one_eq_almostDisjointnessNumber.le
    · have hm : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
      exact (nMadNumber_succ_le hm).trans (ih hm)

/-- Jardón's splitting lower bound for $\mathfrak{a}(n + 1)$:
`min splittingNumber (nMadNumber n) ≤ nMadNumber (n + 1)` for all `1 ≤ n`. -/
theorem min_splittingNumber_nMadNumber_le_nMadNumber_succ {n : ℕ} (hn : 1 ≤ n) :
    min splittingNumber (nMadNumber n) ≤ nMadNumber (n + 1) := by
  let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
  have hB_inf : Infinite B := BooleanAlgebra.infinite_pomegaFin
  have hB_hom : BooleanAlgebra.IsHomogeneous B := BooleanAlgebra.isHomogeneous_pomegaFin
  have hB_atom : BooleanAlgebra.IsAtomless B := BooleanAlgebra.isAtomless_pomegaFin
  have hFn_inf : Infinite (BooleanAlgebra.FreePower B n) :=
    BooleanAlgebra.FreePower.instInfinite hn
  have hFn_hom : BooleanAlgebra.IsHomogeneous (BooleanAlgebra.FreePower B n) :=
    BooleanAlgebra.FreePower.instIsHomogeneous n
  have hFn_atom : BooleanAlgebra.IsAtomless (BooleanAlgebra.FreePower B n) :=
    BooleanAlgebra.FreePower.isAtomless hn
  have hB_part : ℵ₁ ≤ BooleanAlgebra.partitionNumber B := by
    rw [BooleanAlgebra.partitionNumber_pomegaFin_eq]
    exact aleph_one_le_almostDisjointnessNumber
  have hFn_part : ℵ₁ ≤ BooleanAlgebra.partitionNumber (BooleanAlgebra.FreePower B n) :=
    BooleanAlgebra.aleph_one_le_partitionNumber_freePower_pomegaFin hn
  have hbound := BooleanAlgebra.jardon_splitting_partitionNumber_freeProduct_lower_bound
    (A := B) (B := BooleanAlgebra.FreePower B n) hB_part hFn_part
  rw [← (BooleanAlgebra.FreePower.succOrderIso B n).partitionNumber_eq,
    ← nMadNumber_eq_partitionNumber_freePower_pomegaFin (Nat.le_succ_of_le hn)] at hbound
  rw [BooleanAlgebra.partitionNumber_pomegaFin_eq,
    ← nMadNumber_eq_partitionNumber_freePower_pomegaFin hn,
    min_eq_right (nMadNumber_le_almostDisjointnessNumber hn),
    BooleanAlgebra.splittingNumber_freePower_eq hn, BooleanAlgebra.splittingNumber_pomegaFin_eq,
    max_self, min_comm] at hbound
  exact hbound

/-- Source-indexed version of Jardón's splitting lower bound:
`min splittingNumber (nMadNumber (m - 1)) ≤ nMadNumber m` for all `2 ≤ m`. -/
theorem min_splittingNumber_nMadNumber_pred_le_nMadNumber {m : ℕ} (hm : 2 ≤ m) :
    min splittingNumber (nMadNumber (m - 1)) ≤ nMadNumber m := by
  have hm1 : 1 ≤ m - 1 := by omega
  have heq : (m - 1) + 1 = m := by omega
  simpa only [heq] using min_splittingNumber_nMadNumber_le_nMadNumber_succ hm1

/-- Jardón's Rothberger-gap lower bound for $\mathfrak{a}(2)$:
`boundingNumber ≤ nMadNumber 2`. -/
theorem boundingNumber_le_nMadNumber_two : boundingNumber ≤ nMadNumber 2 := by
  let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
  have hB_inf : Infinite B := BooleanAlgebra.infinite_pomegaFin
  have hB_hom : BooleanAlgebra.IsHomogeneous B := BooleanAlgebra.isHomogeneous_pomegaFin
  have hB_part : ℵ₁ ≤ BooleanAlgebra.partitionNumber B := by
    rw [BooleanAlgebra.partitionNumber_pomegaFin_eq]
    exact aleph_one_le_almostDisjointnessNumber
  have hbound := BooleanAlgebra.jardon_rothbergerGap_partitionNumber_freeProduct_lower_bound
    (A := B) (B := B) hB_part hB_part
  rw [BooleanAlgebra.rothbergerGapNumber_pomegaFin_eq, min_self] at hbound
  rw [nMadNumber_eq_partitionNumber_freePower_pomegaFin (by omega),
    (BooleanAlgebra.FreePower.twoOrderIso B).partitionNumber_eq]
  exact hbound

end NMadInequalities

section OpenQuestions

/-- Internal ZFC cardinal-configuration predicate expressing
$\aleph_1 = \mathfrak{s} = \mathfrak{a}(n) < \mathfrak{a}(n - 1) = \aleph_2$. -/
def JardonQuestionOneProp (n : ℕ) : Prop :=
  ℵ₁ = splittingNumber ∧ splittingNumber = nMadNumber n ∧
    nMadNumber n < nMadNumber (n - 1) ∧ nMadNumber (n - 1) = aleph 2

/-- Definitional formula for `Cardinal.JardonQuestionOneProp`. -/
theorem jardonQuestionOneProp_def (n : ℕ) :
    JardonQuestionOneProp n = (ℵ₁ = splittingNumber ∧ splittingNumber = nMadNumber n ∧
      nMadNumber n < nMadNumber (n - 1) ∧ nMadNumber (n - 1) = aleph 2) := rfl

/-- Characterization of `Cardinal.JardonQuestionOneProp`. -/
@[simp, grind =]
theorem jardonQuestionOneProp_iff (n : ℕ) :
    JardonQuestionOneProp n ↔ ℵ₁ = splittingNumber ∧ splittingNumber = nMadNumber n ∧
      nMadNumber n < nMadNumber (n - 1) ∧ nMadNumber (n - 1) = aleph 2 := Iff.rfl

/-- Internal ZFC cardinal-configuration predicate expressing
$\aleph_1 = \mathfrak{s} = \mathfrak{b} = \mathfrak{a}(2) < \mathfrak{a} = \aleph_2$. -/
def JardonQuestionTwoProp : Prop :=
  ℵ₁ = splittingNumber ∧ splittingNumber = boundingNumber ∧ boundingNumber = nMadNumber 2 ∧
    nMadNumber 2 < almostDisjointnessNumber ∧ almostDisjointnessNumber = aleph 2

/-- Definitional formula for `Cardinal.JardonQuestionTwoProp`. -/
theorem jardonQuestionTwoProp_def :
    JardonQuestionTwoProp = (ℵ₁ = splittingNumber ∧ splittingNumber = boundingNumber ∧
      boundingNumber = nMadNumber 2 ∧ nMadNumber 2 < almostDisjointnessNumber ∧
      almostDisjointnessNumber = aleph 2) := rfl

/-- Characterization of `Cardinal.JardonQuestionTwoProp`. -/
@[simp, grind =]
theorem jardonQuestionTwoProp_iff :
    JardonQuestionTwoProp ↔ ℵ₁ = splittingNumber ∧ splittingNumber = boundingNumber ∧
      boundingNumber = nMadNumber 2 ∧ nMadNumber 2 < almostDisjointnessNumber ∧
      almostDisjointnessNumber = aleph 2 := Iff.rfl

/-- `JardonQuestionTwoProp` implies the $n = 2$ specialization `JardonQuestionOneProp 2`. -/
theorem jardonQuestionOneProp_of_two (h : JardonQuestionTwoProp) : JardonQuestionOneProp 2 := by
  rw [jardonQuestionTwoProp_iff] at h; rw [jardonQuestionOneProp_iff]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2.trans h3,
    by simpa only [Nat.reduceSub, nMadNumber_one_eq_almostDisjointnessNumber] using h4,
    by simpa only [Nat.reduceSub, nMadNumber_one_eq_almostDisjointnessNumber] using h5⟩

/-- Any model satisfying `JardonQuestionOneProp n` (`2 ≤ n`) refutes both
`BooleanAlgebra.MonkFreeProductPartitionProblem.{0}` and `ContinuumHypothesis`. -/
theorem not_monk_and_not_ch_of_jardonQuestionOneProp {n : ℕ} (hn : 2 ≤ n)
    (h : JardonQuestionOneProp n) :
    ¬ BooleanAlgebra.MonkFreeProductPartitionProblem.{0} ∧ ¬ ContinuumHypothesis := by
  rw [jardonQuestionOneProp_iff] at h
  obtain ⟨-, -, hlt, h2⟩ := h
  have hn1 : 1 ≤ n := by omega
  have hpred1 : 1 ≤ n - 1 := by omega
  have hsucc : (n - 1) + 1 = n := by omega
  let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
  have hB_inf : Infinite B := BooleanAlgebra.infinite_pomegaFin
  have hFp_inf : Infinite (BooleanAlgebra.FreePower B (n - 1)) :=
    BooleanAlgebra.FreePower.instInfinite hpred1
  have hdrop :
      BooleanAlgebra.partitionNumber (BooleanAlgebra.FreeProduct B
          (BooleanAlgebra.FreePower B (n - 1))) <
        min (BooleanAlgebra.partitionNumber B)
          (BooleanAlgebra.partitionNumber (BooleanAlgebra.FreePower B (n - 1))) := by
    rw [← (BooleanAlgebra.FreePower.succOrderIso B (n - 1)).partitionNumber_eq, hsucc,
      ← nMadNumber_eq_partitionNumber_freePower_pomegaFin hn1,
      BooleanAlgebra.partitionNumber_pomegaFin_eq,
      ← nMadNumber_eq_partitionNumber_freePower_pomegaFin hpred1,
      min_eq_right (nMadNumber_le_almostDisjointnessNumber hpred1)]
    exact hlt
  refine ⟨fun hmonk ↦ hdrop.ne
      (BooleanAlgebra.monkFreeProductPartitionProblem_def.mp hmonk B
        (BooleanAlgebra.FreePower B (n - 1))),
    fun hch ↦ (aleph_lt_aleph.mpr (by norm_num : (1 : Ordinal) < 2)).not_ge ?_⟩
  exact h2.symm.trans_le ((nMadNumber_le_almostDisjointnessNumber hpred1).trans
    (almostDisjointnessNumber_le_continuum.trans_eq (continuumHypothesis_iff.mp hch)))

/-- Any model satisfying `JardonQuestionTwoProp` refutes both
`BooleanAlgebra.MonkFreeProductPartitionProblem.{0}` and `ContinuumHypothesis`. -/
theorem not_monk_and_not_ch_of_jardonQuestionTwoProp (h : JardonQuestionTwoProp) :
    ¬ BooleanAlgebra.MonkFreeProductPartitionProblem.{0} ∧ ¬ ContinuumHypothesis :=
  not_monk_and_not_ch_of_jardonQuestionOneProp (by omega) (jardonQuestionOneProp_of_two h)

end OpenQuestions

end Cardinal

/-! ### Monk Problem 8 counterexample constraints and joint non-vacuity witness -/

namespace BooleanAlgebra

open _root_.BooleanAlgebra

section CounterexampleConstraintsAndWitnesses

private theorem partitionNumber_freePower_eq_of_monk
    (hmonk : MonkFreeProductPartitionProblem.{0})
    {B : Type} [BooleanAlgebra B] [Infinite B] {n : ℕ} (hn : 1 ≤ n) :
    partitionNumber (FreePower B n) = partitionNumber B := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    rcases m with _ | m'
    · exact (FreePower.oneOrderIso B).partitionNumber_eq
    · have hm : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
      have hFm_inf : Infinite (FreePower B (m' + 1)) := FreePower.instInfinite hm
      rw [(FreePower.succOrderIso B (m' + 1)).partitionNumber_eq,
        monkFreeProductPartitionProblem_def.mp hmonk B (FreePower B (m' + 1)), ih hm, min_self]

private theorem almostDisjointnessNumber_le_nMadNumber_of_le
    (hsa : Cardinal.almostDisjointnessNumber ≤ Cardinal.splittingNumber)
    {n : ℕ} (hn : 1 ≤ n) :
    Cardinal.almostDisjointnessNumber ≤ Cardinal.nMadNumber n := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    rcases m with _ | m'
    · exact Cardinal.nMadNumber_one_eq_almostDisjointnessNumber.ge
    · have hm : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
      exact (le_min hsa (ih hm)).trans
        (Cardinal.min_splittingNumber_nMadNumber_le_nMadNumber_succ hm)

/-- Any finite free power `FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n` (`2 ≤ n`)
whose partition number drops strictly below
`partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient`
forces `Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber` and refutes
`MonkFreeProductPartitionProblem.{0}`. -/
theorem splittingNumber_lt_of_partitionNumber_freePower_pomegaFin_lt {n : ℕ} (hn : 2 ≤ n)
    (hlt : partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n) <
      partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) :
    Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber ∧
      ¬ MonkFreeProductPartitionProblem.{0} := by
  have hn1 : 1 ≤ n := by omega
  rw [← Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hn1,
    partitionNumber_pomegaFin_eq] at hlt
  refine ⟨?_, fun hmonk ↦ ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    exact hlt.not_ge (almostDisjointnessNumber_le_nMadNumber_of_le hle hn1)
  · have hB_inf : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := infinite_pomegaFin
    have heq := partitionNumber_freePower_eq_of_monk
      (B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) hmonk hn1
    rw [← Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hn1,
      partitionNumber_pomegaFin_eq] at heq
    exact hlt.ne heq

/-- Any step drop `partitionNumber (FreePower B n) < partitionNumber (FreePower B (n - 1))`
(`2 ≤ n`) on `B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient` forces both
`Cardinal.splittingNumber < Cardinal.nMadNumber (n - 1)` and
`Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber`, and refutes
`MonkFreeProductPartitionProblem.{0}`. -/
theorem splittingNumber_lt_pred_of_partitionNumber_freePower_lt {n : ℕ} (hn : 2 ≤ n)
    (hlt : partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n) <
      partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient (n - 1))) :
    Cardinal.splittingNumber < Cardinal.nMadNumber (n - 1) ∧
      Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber ∧
      ¬ MonkFreeProductPartitionProblem.{0} := by
  have hn1 : 1 ≤ n := by omega
  have hpred1 : 1 ≤ n - 1 := by omega
  rw [← Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hn1,
    ← Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hpred1] at hlt
  have hmin : min Cardinal.splittingNumber (Cardinal.nMadNumber (n - 1)) <
      Cardinal.nMadNumber (n - 1) :=
    (Cardinal.min_splittingNumber_nMadNumber_pred_le_nMadNumber hn).trans_lt hlt
  have hsn : Cardinal.splittingNumber < Cardinal.nMadNumber (n - 1) := lt_of_not_ge fun hle ↦
    (lt_irrefl _ (by rwa [min_eq_right hle] at hmin))
  refine ⟨hsn, hsn.trans_le (Cardinal.nMadNumber_le_almostDisjointnessNumber hpred1),
    fun hmonk ↦ ?_⟩
  have hB_inf : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := infinite_pomegaFin
  have heq_n := partitionNumber_freePower_eq_of_monk
    (B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) hmonk hn1
  have heq_pred := partitionNumber_freePower_eq_of_monk
    (B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) hmonk hpred1
  rw [← Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hn1] at heq_n
  rw [← Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hpred1] at heq_pred
  exact hlt.ne (heq_n.trans heq_pred.symm)

/-- In the $n = 2$ case, a strict partition drop on
`FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient 2` forces both
`Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber` and
`Cardinal.boundingNumber < Cardinal.almostDisjointnessNumber`, and refutes
`MonkFreeProductPartitionProblem.{0}`. -/
theorem splittingNumber_and_boundingNumber_lt_of_partitionNumber_freePower_two_lt
    (hlt : partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient 2) <
      partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) :
    Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber ∧
      Cardinal.boundingNumber < Cardinal.almostDisjointnessNumber ∧
      ¬ MonkFreeProductPartitionProblem.{0} := by
  obtain ⟨hs, hnot⟩ :=
    splittingNumber_lt_of_partitionNumber_freePower_pomegaFin_lt (n := 2) le_rfl hlt
  rw [← Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin (by omega),
    partitionNumber_pomegaFin_eq] at hlt
  exact ⟨hs, Cardinal.boundingNumber_le_nMadNumber_two.trans_lt hlt, hnot⟩

/-- Binary free-product form: a strict partition drop on
`FreeProduct B B` for `B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient` forces
`Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber`,
`Cardinal.boundingNumber < Cardinal.almostDisjointnessNumber`, and
`¬ MonkFreeProductPartitionProblem.{0}`. -/
theorem splittingNumber_and_boundingNumber_lt_of_freeProduct_pomegaFin_lt
    (hlt : partitionNumber (FreeProduct (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
        (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) <
      partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) :
    Cardinal.splittingNumber < Cardinal.almostDisjointnessNumber ∧
      Cardinal.boundingNumber < Cardinal.almostDisjointnessNumber ∧
      ¬ MonkFreeProductPartitionProblem.{0} := by
  let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
  have hlt' : partitionNumber (FreePower B 2) < partitionNumber B := by
    rwa [(FreePower.twoOrderIso B).partitionNumber_eq]
  exact splittingNumber_and_boundingNumber_lt_of_partitionNumber_freePower_two_lt hlt'

/-- Under `Cardinal.ContinuumHypothesis` (`𝔠 = ℵ₁`), all invariants `nMadNumber n` and
`partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n)` (`1 ≤ n`) collapse to
`ℵ₁`. -/
theorem pomegaFin_freePower_nmad_eq_aleph_one_of_ch (hch : Cardinal.ContinuumHypothesis)
    {n : ℕ} (hn : 1 ≤ n) :
    Cardinal.nMadNumber n = ℵ₁ ∧
      partitionNumber (FreePower (Order.Ideal.finiteIdeal ℕ).BooleanQuotient n) = ℵ₁ := by
  have ha_eq : Cardinal.almostDisjointnessNumber = ℵ₁ :=
    le_antisymm (Cardinal.almostDisjointnessNumber_le_continuum.trans_eq
      (Cardinal.continuumHypothesis_iff.mp hch)) Cardinal.aleph_one_le_almostDisjointnessNumber
  have hnmad : Cardinal.nMadNumber n = ℵ₁ :=
    le_antisymm ((Cardinal.nMadNumber_le_almostDisjointnessNumber hn).trans_eq ha_eq)
      (Cardinal.aleph_one_le_nMadNumber hn)
  exact ⟨hnmad, (Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hn).symm.trans hnmad⟩

/-- Joint non-vacuity witness on $B := \mathcal{P}(\omega)/\mathrm{fin}$ and its finite free
powers `FreePower B n`: all structural hypotheses (`Infinite`, `IsAtomless`, `IsHomogeneous`)
and inequalities (under standard Lean axioms) (`ℵ₁ ≤ b ≤ a(2) ≤ a(1) = a`, `min s a(n) ≤ a(n + 1)`,
and
`partitionNumber (FreePower B n) = a(n)`) are simultaneously satisfied, and under
`Cardinal.ContinuumHypothesis` every invariant collapses to `ℵ₁`. -/
theorem pomegaFin_freePower_nmad_witness :
    let B := (Order.Ideal.finiteIdeal ℕ).BooleanQuotient
    (Infinite B ∧ IsAtomless B ∧ IsHomogeneous B) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      Infinite (FreePower B n) ∧ IsAtomless (FreePower B n) ∧ IsHomogeneous (FreePower B n)) ∧
    (ℵ₁ ≤ Cardinal.boundingNumber ∧ Cardinal.boundingNumber ≤ Cardinal.nMadNumber 2 ∧
      Cardinal.nMadNumber 2 ≤ Cardinal.nMadNumber 1 ∧
      Cardinal.nMadNumber 1 = Cardinal.almostDisjointnessNumber) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      ℵ₁ ≤ Cardinal.nMadNumber n ∧
      Cardinal.nMadNumber (n + 1) ≤ Cardinal.nMadNumber n ∧
      min Cardinal.splittingNumber (Cardinal.nMadNumber n) ≤ Cardinal.nMadNumber (n + 1) ∧
      partitionNumber (FreePower B n) = Cardinal.nMadNumber n) ∧
    partitionNumber (FreeProduct B B) = Cardinal.nMadNumber 2 ∧
    (Cardinal.ContinuumHypothesis →
      Cardinal.boundingNumber = ℵ₁ ∧ Cardinal.splittingNumber = ℵ₁ ∧
      Cardinal.almostDisjointnessNumber = ℵ₁ ∧
      ∀ {n : ℕ}, 1 ≤ n → Cardinal.nMadNumber n = ℵ₁) := by
  intro B
  have hB_inf : Infinite B := infinite_pomegaFin
  have hB_atom : IsAtomless B := isAtomless_pomegaFin
  have hB_hom : IsHomogeneous B := isHomogeneous_pomegaFin
  refine ⟨⟨hB_inf, hB_atom, hB_hom⟩,
    fun hn ↦ ⟨FreePower.instInfinite hn, FreePower.isAtomless hn, FreePower.instIsHomogeneous _⟩,
    ⟨Cardinal.aleph_one_le_boundingNumber, Cardinal.boundingNumber_le_nMadNumber_two,
      Cardinal.nMadNumber_succ_le le_rfl, Cardinal.nMadNumber_one_eq_almostDisjointnessNumber⟩,
    fun hn ↦ ⟨Cardinal.aleph_one_le_nMadNumber hn, Cardinal.nMadNumber_succ_le hn,
      Cardinal.min_splittingNumber_nMadNumber_le_nMadNumber_succ hn,
      (Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin hn).symm⟩, ?_, fun hch ↦ ?_⟩
  · rw [← (FreePower.twoOrderIso B).partitionNumber_eq,
      Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin (by omega)]
  · have hch_eq : (𝔠 : Cardinal.{0}) = ℵ₁ := Cardinal.continuumHypothesis_iff.mp hch
    exact ⟨le_antisymm (Cardinal.boundingNumber_le_continuum.trans_eq hch_eq)
        Cardinal.aleph_one_le_boundingNumber,
      le_antisymm (Cardinal.splittingNumber_le_continuum.trans_eq hch_eq)
        Cardinal.aleph_one_le_splittingNumber,
      le_antisymm (Cardinal.almostDisjointnessNumber_le_continuum.trans_eq hch_eq)
        Cardinal.aleph_one_le_almostDisjointnessNumber,
      fun hn ↦ (pomegaFin_freePower_nmad_eq_aleph_one_of_ch hch hn).1⟩

end CounterexampleConstraintsAndWitnesses

end BooleanAlgebra

end Papers.arxiv_2202_13451
