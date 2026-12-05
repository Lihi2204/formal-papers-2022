module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_05107.PrimePowerRamanujan

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Multi-Prime-Power Cayley Constructions for Fractional Revival

This module formalizes the multi-prime-power direct-product family (`\label{thm-2.8}`,
`main.tex:650-675`) and its two existence consequences in Remark 3 (`main.tex:715-717`) of
Xiwang Cao and Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*, `arXiv:2208.05107v1`,
proved under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Multi-prime-power direct-product family (`\label{thm-2.8}`)**: `prop211Partner`,
  `prop211Partner_def`, `prop211Partner_apply_zero`, `prop211Partner_apply_of_ne`, `prop211Set`,
  `prop211Set_def`, `mem_prop211Set_iff`, `instDecidableMemProp211Set`, `neg_prop211Set`,
  `zero_notMem_prop211Set`, `cayleyDeg_prop211Set`, `connected_addCayley_prop211Set`,
  `prop211AddChar`, `prop211AddChar_def`, `prop211AddChar_apply`, `prop211AddChar_surjective`,
  `ofReal_addCayleyAdjEig_prop211Set`, `addCayleyAdjEig_prop211Set`,
  `isIntegral_addCayley_prop211Set`, `spectralGcd_prop211Set`,
  `prop211_hasProperFractionalRevivalAt`, `prop211_hasProperFractionalRevival`.
- **Eigenvalue sign erratum witness (`main.tex:668`)**: `prop211_eig_one_zero_counterexample`.
- **Remark 3 consequences (`main.tex:715-717`)**: `prop211_order18_hasProperFractionalRevival`,
  `exists_prop211_singlyEven_hasProperFractionalRevival`,
  `exists_prop211_connected_hasProperFractionalRevival_of_even_of_odd_prime_sq_dvd`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2208.05107v1`), lines 648–718.
In the proof of Proposition 2.11 (`\label{thm-2.8}`, `main.tex:668`), the middle eigenvalue case
writes `1 + A` instead of `(-1) ^ x₀ + A`; when `r₀ = 1` and `x₀ = 1` (e.g., `p = ![2, 3]`,
`r = ![1, 2]`, `x = ![1, 0]`), `(-1) ^ (x 0).val = -1`, giving `-7` rather than
`1 + (-6) = -5` (`prop211_eig_one_zero_counterexample`). See `README.md#formalization-notes`.
-/

public section

open scoped ArithmeticFunction.Moebius Matrix Pointwise

namespace Papers.arxiv_2208_05107

/-! ### 1. Multi-Prime-Power Direct-Product Family -/

section Prop211Family

/-- The order-two partner `Pi.single 0 (2 ^ (r 0 - 1))` in
`∀ j : Fin (s + 1), ZMod (p j ^ r j)`. -/
def prop211Partner {s : ℕ} (p r : Fin (s + 1) → ℕ) :
    ∀ j : Fin (s + 1), ZMod (p j ^ r j) :=
  Pi.single 0 ((2 ^ (r 0 - 1) : ℕ) : ZMod (p 0 ^ r 0))

theorem prop211Partner_def {s : ℕ} (p r : Fin (s + 1) → ℕ) :
    prop211Partner p r = Pi.single (M := fun j ↦ ZMod (p j ^ r j)) 0
      ((2 ^ (r 0 - 1) : ℕ) : ZMod (p 0 ^ r 0)) := by rfl

@[simp, grind =]
theorem prop211Partner_apply_zero {s : ℕ} (p r : Fin (s + 1) → ℕ) :
    prop211Partner p r 0 = ((2 ^ (r 0 - 1) : ℕ) : ZMod (p 0 ^ r 0)) :=
  Pi.single_eq_same 0 _

@[simp, grind =]
theorem prop211Partner_apply_of_ne {s : ℕ} (p r : Fin (s + 1) → ℕ) {j : Fin (s + 1)} (hj : j ≠ 0) :
    prop211Partner p r j = 0 :=
  Pi.single_eq_of_ne hj _

/-- The direct-product connection set of tuples coprime to `p j` at each coordinate `j`, together
with `prop211Partner p r`. -/
def prop211Set {s : ℕ} (p r : Fin (s + 1) → ℕ) :
    Set (∀ j : Fin (s + 1), ZMod (p j ^ r j)) :=
  {g | (∀ j : Fin (s + 1), (g j).val.Coprime (p j)) ∨ g = prop211Partner p r}

theorem prop211Set_def {s : ℕ} (p r : Fin (s + 1) → ℕ) :
    prop211Set p r =
      {g : ∀ j : Fin (s + 1), ZMod (p j ^ r j) |
        (∀ j : Fin (s + 1), (g j).val.Coprime (p j)) ∨ g = prop211Partner p r} := by rfl

@[simp, grind =]
theorem mem_prop211Set_iff {s : ℕ} (p r : Fin (s + 1) → ℕ)
    (g : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    g ∈ prop211Set p r ↔
      (∀ j : Fin (s + 1), (g j).val.Coprime (p j)) ∨ g = prop211Partner p r := by rfl

/-- Decidable membership in `prop211Set p r`. -/
instance instDecidableMemProp211Set {s : ℕ} (p r : Fin (s + 1) → ℕ) :
    DecidablePred (· ∈ prop211Set p r) :=
  fun g ↦ decidable_of_iff _ (mem_prop211Set_iff p r g).symm

private lemma neZero_pow_of_prime {p r : ℕ} (hp : p.Prime) : NeZero (p ^ r) :=
  ⟨(pow_pos hp.pos r).ne'⟩

private lemma two_nsmul_prop211Partner {s : ℕ} {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hr : ∀ j, 1 ≤ r j) : 2 • prop211Partner p r = 0 := by
  ext j
  by_cases hj : j = 0
  · subst hj
    rw [Pi.smul_apply, prop211Partner_apply_zero, Pi.zero_apply, nsmul_eq_mul,
      hp0, ← Nat.cast_two, ← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel (hr 0),
      ZMod.natCast_self]
  · rw [Pi.smul_apply, prop211Partner_apply_of_ne p r hj, Pi.zero_apply, smul_zero]

private lemma prop211Partner_ne_zero {s : ℕ} {p r : Fin (s + 1) → ℕ} (hp0 : p 0 = 2)
    (hr : ∀ j, 1 ≤ r j) : prop211Partner p r ≠ 0 := fun h0 ↦ by
  have hz := congrFun h0 0; rw [prop211Partner_apply_zero, Pi.zero_apply] at hz
  let _ : NeZero (p 0 ^ r 0) := ⟨by rw [hp0]; exact (pow_pos zero_lt_two _).ne'⟩
  have hlt : 2 ^ (r 0 - 1) < p 0 ^ r 0 := by
    rw [hp0, show 2 ^ r 0 = 2 ^ (r 0 - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (hr 0)]]
    exact lt_mul_of_one_lt_right (pow_pos zero_lt_two _) one_lt_two
  exact natCast_zmod_ne_zero (pow_pos zero_lt_two (r 0 - 1)) hlt hz

private lemma prop211Partner_not_forall_coprime {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp : ∀ j, (p j).Prime) :
    ¬ (∀ j : Fin (s + 1), (prop211Partner p r j).val.Coprime (p j)) := fun h ↦ by
  let j1 : Fin (s + 1) := ⟨1, by omega⟩
  have h1 := h j1
  rw [prop211Partner_apply_of_ne p r (fun hc ↦ by simpa [j1] using congrArg Fin.val hc),
    ZMod.val_zero, Nat.coprime_zero_left] at h1
  exact (hp j1).ne_one h1

/-- `prop211Set p r` is symmetric under negation. -/
theorem neg_prop211Set {s : ℕ} {p r : Fin (s + 1) → ℕ} (hp0 : p 0 = 2)
    (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j) : -prop211Set p r = prop211Set p r := by
  have (j : Fin (s + 1)) : NeZero (p j ^ r j) := neZero_pow_of_prime (hp j)
  refine neg_set_eq_self_of_mem fun g hg ↦ ?_
  rw [mem_prop211Set_iff] at hg ⊢
  rcases hg with hcop | rfl
  · exact Or.inl fun j ↦ (coprime_prime_iff_isUnit (hr j) (-g j)).mpr
      ((coprime_prime_iff_isUnit (hr j) (g j)).mp (hcop j)).neg
  · have h2 := two_nsmul_prop211Partner hp0 hr; rw [two_nsmul] at h2
    exact Or.inr (eq_neg_of_add_eq_zero_left h2).symm

/-- Zero never belongs to `prop211Set p r`. -/
theorem zero_notMem_prop211Set {s : ℕ} {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j) :
    (0 : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) ∉ prop211Set p r := by
  rw [mem_prop211Set_iff]
  rintro (hcop | heq)
  · have h1 := hcop 0; rw [Pi.zero_apply, ZMod.val_zero, Nat.coprime_zero_left] at h1
    exact (hp 0).ne_one h1
  · exact prop211Partner_ne_zero hp0 hr heq.symm

private noncomputable def prop211USet {s : ℕ} (p r : Fin (s + 1) → ℕ) [∀ j, NeZero (p j ^ r j)] :
    Finset (∀ j : Fin (s + 1), ZMod (p j ^ r j)) := by
  classical
  exact Finset.univ.filter (fun g ↦ ∀ j : Fin (s + 1), IsUnit (g j))

private lemma prop211Finset_spec {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j) [∀ j, NeZero (p j ^ r j)] :
    (let _ := Classical.decPred (· ∈ SimpleGraph.addCayleyAdjSet (prop211Set p r))
     Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet (prop211Set p r)) =
       prop211USet p r ∪ {prop211Partner p r}) ∧
      Disjoint (prop211USet p r) {prop211Partner p r} := by
  classical
  have hfilter : Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet (prop211Set p r)) =
      prop211USet p r ∪ {prop211Partner p r} := by
    ext g
    simp only [prop211USet, SimpleGraph.addCayleyAdjSet_eq_of_neg_eq (neg_prop211Set hp0 hp hr)
        (zero_notMem_prop211Set hp0 hp hr),
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
      mem_prop211Set_iff, coprime_prime_iff_isUnit (hr _)]
  have hdisj : Disjoint (prop211USet p r) {prop211Partner p r} :=
    Finset.disjoint_singleton_right.mpr fun hm ↦
      prop211Partner_not_forall_coprime hs hp fun j ↦
        (coprime_prime_iff_isUnit (hr j) _).mpr ((Finset.mem_filter.mp hm).2 j)
  exact ⟨hfilter, hdisj⟩

private lemma sum_prop211USet_eq_prod {s : ℕ} {p r : Fin (s + 1) → ℕ} [∀ j, NeZero (p j ^ r j)]
    {M : Type*} [CommSemiring M] (f : ∀ j : Fin (s + 1), ZMod (p j ^ r j) → M) :
    ∑ g ∈ prop211USet p r, (∏ j : Fin (s + 1), f j (g j)) =
      ∏ j : Fin (s + 1), ∑ x : ZMod (p j ^ r j),
        by classical exact if IsUnit x then f j x else 0 := by
  classical
  rw [Fintype.prod_sum, prop211USet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : ∀ j : Fin (s + 1), IsUnit (g j)
  · rw [ite_eq_left hg]; exact (Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hg j)).symm
  · rw [ite_eq_right hg]; push Not at hg; obtain ⟨j₀, hj₀⟩ := hg
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)).symm

/-- Effective Cayley degree of `prop211Set p r`:
`cayleyDeg (prop211Set p r) = (∏ j, p j ^ (r j - 1) * (p j - 1)) + 1`. -/
theorem cayleyDeg_prop211Set {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)] :
    cayleyDeg (prop211Set p r) = (∏ j : Fin (s + 1), p j ^ (r j - 1) * (p j - 1)) + 1 := by
  classical
  obtain ⟨hfilter, hdisj⟩ := prop211Finset_spec hs hp0 hp hr
  have hcard_U : (prop211USet p r).card = ∏ j : Fin (s + 1), p j ^ (r j - 1) * (p j - 1) := by
    rw [Finset.card_eq_sum_ones,
      show ∑ g ∈ prop211USet p r, (1 : ℕ) = ∑ g ∈ prop211USet p r, ∏ j : Fin (s + 1),
        (fun _ (_ : ZMod (p j ^ r j)) ↦ (1 : ℕ)) j (g j) by simp,
      sum_prop211USet_eq_prod (fun _ _ ↦ (1 : ℕ))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    convert card_filter_isUnit_zmod_prime_pow (hp j) (hr j)
  rw [cayleyDeg_def]
  change (Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet (prop211Set p r))).card = _
  rw [hfilter, Finset.card_union_of_disjoint hdisj, hcard_U, Finset.card_singleton]

private lemma coprime_finset_prod_of_ne {s : ℕ} {p r : Fin (s + 1) → ℕ} (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (i : Fin (s + 1)) :
    Nat.Coprime (∏ j ∈ Finset.univ.erase i, p j ^ r j) (p i ^ r i) :=
  Nat.coprime_prod_left_iff.mpr fun j hj ↦
    ((Nat.coprime_primes (hp j) (hp i)).mpr
      (fun heq ↦ (Finset.mem_erase.mp hj).1 (hinj heq))).pow (r j) (r i)

/-- The Cayley graph `SimpleGraph.addCayley (prop211Set p r)` is connected when `1 ≤ s`,
`p 0 = 2`, `p` is an injective family of primes, and `1 ≤ r j`. -/
theorem connected_addCayley_prop211Set {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (hr : ∀ j, 1 ≤ r j) :
    (SimpleGraph.addCayley (prop211Set p r)).Connected := by
  have (j : Fin (s + 1)) : NeZero (p j ^ r j) := neZero_pow_of_prime (hp j)
  set K := reachableAddSubgroup (prop211Set p r)
  let uPlus : ∀ j : Fin (s + 1), ZMod (p j ^ r j) := fun _ ↦ 1
  let uMinus : ∀ j : Fin (s + 1), ZMod (p j ^ r j) := Function.update uPlus 0 (-1)
  have hone_ne (j : Fin (s + 1)) : (1 : ZMod (p j ^ r j)) ≠ 0 := by
    have h2le : 2 ≤ p j ^ r j := le_trans (hp j).two_le (Nat.le_self_pow (by have := hr j; omega) _)
    simpa using natCast_zmod_ne_zero (N := p j ^ r j) zero_lt_one (by omega)
  have huPlus_mem : uPlus ∈ K := mem_reachableAddSubgroup_of_mem
    (Or.inl fun j ↦ (coprime_prime_iff_isUnit (hr j) 1).mpr isUnit_one)
    fun h0 ↦ hone_ne 0 (by simpa [uPlus] using congrFun h0 0)
  have huMinus_mem : uMinus ∈ K := by
    let j1 : Fin (s + 1) := ⟨1, by omega⟩
    have hj1_ne : j1 ≠ 0 := fun hc ↦ by simpa [j1] using congrArg Fin.val hc
    refine mem_reachableAddSubgroup_of_mem (Or.inl fun j ↦ ?_) fun h0 ↦
      hone_ne j1 (by simpa [uMinus, hj1_ne, uPlus] using congrFun h0 j1)
    by_cases hj : j = 0
    · subst hj
      simpa [uMinus] using (coprime_prime_iff_isUnit (hr 0) (-1)).mpr isUnit_one.neg
    · simpa [uMinus, hj, uPlus] using (coprime_prime_iff_isUnit (hr j) 1).mpr isUnit_one
  let wTail : ∀ j : Fin (s + 1), ZMod (p j ^ r j) := uPlus + uMinus
  have hwTail_mem : wTail ∈ K := K.add_mem huPlus_mem huMinus_mem
  have hsingle_ne (i : Fin (s + 1)) (hi : i ≠ 0) :
      Pi.single (M := fun j ↦ ZMod (p j ^ r j)) i (1 : ZMod (p i ^ r i)) ∈ K := by
    have h2_cop : Nat.Coprime 2 (p i ^ r i) :=
      ((Nat.coprime_primes Nat.prime_two (hp i)).mpr
        (fun h2 ↦ hi (hinj (hp0.trans h2)).symm)).pow_right (r i)
    let N : ℕ := ∏ j ∈ Finset.univ.erase i, p j ^ r j
    have hN_cop : Nat.Coprime (2 * N) (p i ^ r i) :=
      h2_cop.mul_left (coprime_finset_prod_of_ne hp hinj i)
    let m : ℕ := ((ZMod.unitOfCoprime (2 * N) hN_cop)⁻¹ : (ZMod (p i ^ r i))ˣ).val.val
    have hm_eq : ((m : ℕ) : ZMod (p i ^ r i)) * ((2 * N : ℕ) : ZMod (p i ^ r i)) = 1 := by
      rw [show ((m : ℕ) : ZMod (p i ^ r i)) =
          ((ZMod.unitOfCoprime (2 * N) hN_cop)⁻¹ : (ZMod (p i ^ r i))ˣ) from
            ZMod.natCast_zmod_val _,
        ← ZMod.coe_unitOfCoprime (2 * N) hN_cop, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hmul_eq : (m * N) • wTail = Pi.single (M := fun j ↦ ZMod (p j ^ r j)) i 1 := by
      ext j; rw [Pi.smul_apply, nsmul_eq_mul]
      by_cases hj : j = 0
      · subst hj; rw [show wTail 0 = 0 by simp [wTail, uPlus, uMinus], mul_zero,
          Pi.single_eq_of_ne hi.symm]
      · by_cases hji : j = i
        · subst hji
          rw [show wTail j = 2 by simp [wTail, uPlus, uMinus, hj]; ring, Pi.single_eq_same,
            Nat.cast_mul, show (2 : ZMod (p j ^ r j)) = ((2 : ℕ) : ZMod (p j ^ r j)) by norm_num,
            mul_assoc, ← Nat.cast_mul, mul_comm N 2, hm_eq]
        · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k ↦ p k ^ r k)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          change ((m * N : ℕ) : ZMod (p j ^ r j)) * wTail j = _
          rw [Pi.single_eq_of_ne hji, show N = p j ^ r j * q from hq, Nat.cast_mul,
            Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, zero_mul]
    exact hmul_eq ▸ K.nsmul_mem hwTail_mem (m * N)
  have hsingle0 : Pi.single (M := fun j ↦ ZMod (p j ^ r j)) 0 1 ∈ K := by
    have hdiff : uPlus - ∑ j ∈ Finset.univ.erase 0,
        Pi.single (M := fun k ↦ ZMod (p k ^ r k)) j (1 : ZMod (p j ^ r j)) =
        Pi.single (M := fun k ↦ ZMod (p k ^ r k)) 0 1 := by
      ext j; rw [Pi.sub_apply, Finset.sum_apply]
      by_cases hj : j = 0
      · subst hj
        rw [Finset.sum_eq_zero fun k hk ↦
            Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1.symm _,
          sub_zero, Pi.single_eq_same]
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ Pi.single_eq_of_ne hkj.symm _)
          (fun hc ↦ absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hc),
          Pi.single_eq_same, sub_self, Pi.single_eq_of_ne hj]
    exact hdiff ▸
      K.sub_mem huPlus_mem (K.sum_mem fun j hj ↦ hsingle_ne j (Finset.mem_erase.mp hj).1)
  refine connected_addCayley_of_reachableAddSubgroup_eq_top fun g ↦ ?_
  have hdecomp : g = ∑ j : Fin (s + 1), (g j).val •
      Pi.single (M := fun k ↦ ZMod (p k ^ r k)) j (1 : ZMod (p j ^ r j)) := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun k _ hkj ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hkj.symm, smul_zero])
      (fun hc ↦ absurd (Finset.mem_univ j) hc)]; simp
  rw [hdecomp]
  refine K.sum_mem fun j _ ↦ K.nsmul_mem ?_ (g j).val
  by_cases hj : j = 0
  · subst hj; exact hsingle0
  · exact hsingle_ne j hj

/-- Product additive character `g ↦ ∏ j, e_{p_j^{r_j}}(x j * g j)` on
`∀ j : Fin (s + 1), ZMod (p j ^ r j)`. -/
noncomputable def prop211AddChar {s : ℕ} (p r : Fin (s + 1) → ℕ)
    [∀ j, NeZero (p j ^ r j)] (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    AddChar (∀ j : Fin (s + 1), ZMod (p j ^ r j)) ℂ where
  toFun g := ∏ j : Fin (s + 1), ZMod.stdAddChar (x j * g j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp_rw [Pi.add_apply, mul_add, ZMod.stdAddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem prop211AddChar_def {s : ℕ} (p r : Fin (s + 1) → ℕ) [∀ j, NeZero (p j ^ r j)]
    (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    (prop211AddChar p r x : (∀ j : Fin (s + 1), ZMod (p j ^ r j)) → ℂ) =
      fun g ↦ ∏ j : Fin (s + 1), ZMod.stdAddChar (x j * g j) := by rfl

@[simp, grind =]
theorem prop211AddChar_apply {s : ℕ} (p r : Fin (s + 1) → ℕ) [∀ j, NeZero (p j ^ r j)]
    (x g : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    prop211AddChar p r x g = ∏ j : Fin (s + 1), ZMod.stdAddChar (x j * g j) := by rfl

/-- Every complex additive character on `∀ j : Fin (s + 1), ZMod (p j ^ r j)` equals
`prop211AddChar p r x` for some `x`. -/
theorem prop211AddChar_surjective {s : ℕ} (p r : Fin (s + 1) → ℕ) [∀ j, NeZero (p j ^ r j)]
    (χ : AddChar (∀ j : Fin (s + 1), ZMod (p j ^ r j)) ℂ) :
    ∃ x : ∀ j : Fin (s + 1), ZMod (p j ^ r j), prop211AddChar p r x = χ := by
  let χ_comp (j : Fin (s + 1)) : AddChar (ZMod (p j ^ r j)) ℂ :=
    ⟨fun y ↦ χ (Pi.single j y), by simp, fun a b ↦ by rw [Pi.single_add, χ.map_add_eq_mul]⟩
  refine ⟨fun j ↦ (ZMod.stdAddCharEquiv (p j ^ r j)).symm (χ_comp j), ?_⟩
  ext g
  rw [prop211AddChar_apply]
  simp_rw [zmod_stdAddCharEquiv_symm_mul (χ_comp _)]
  have hsum : g = ∑ j : Fin (s + 1), Pi.single j (g j) := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun k _ hkj ↦ Pi.single_eq_of_ne hkj.symm _)
      (fun hc ↦ absurd (Finset.mem_univ j) hc), Pi.single_eq_same]
  have hmap (t : Finset (Fin (s + 1))) :
      χ (∑ j ∈ t, Pi.single j (g j)) = ∏ j ∈ t, χ (Pi.single j (g j)) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih => rw [Finset.sum_cons, Finset.prod_cons, χ.map_add_eq_mul, ih]
  conv_rhs => rw [hsum, hmap]
  rfl

private lemma prop211AddChar_partner {s : ℕ} {p r : Fin (s + 1) → ℕ}
    [∀ j, NeZero (p j ^ r j)] (hp0 : p 0 = 2) (hr : ∀ j, 1 ≤ r j)
    (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    prop211AddChar p r x (prop211Partner p r) = (-1 : ℂ) ^ (x 0).val := by
  rw [prop211AddChar_apply, Finset.prod_eq_single 0
    (fun j _ hj ↦ by simp [prop211Partner_apply_of_ne p r hj])
    (fun hc ↦ absurd (Finset.mem_univ 0) hc), prop211Partner_apply_zero]
  have hhalf : ZMod.stdAddChar ((2 ^ (r 0 - 1) : ℕ) : ZMod (p 0 ^ r 0)) = -1 :=
    ZMod.stdAddChar_half_period (by rw [hp0, ← pow_succ', Nat.sub_add_cancel (hr 0)])
  conv_lhs => rw [← ZMod.natCast_zmod_val (x 0)]
  rw [← nsmul_eq_mul, ZMod.stdAddChar.map_nsmul_eq_pow, hhalf]

/-- Complex-cast adjacency eigenvalue formula for `SimpleGraph.addCayley (prop211Set p r)` as
`χ (prop211Partner p r)` plus the product of prime-power Ramanujan sums. -/
theorem ofReal_addCayleyAdjEig_prop211Set {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)] (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    (SimpleGraph.addCayleyAdjEig (prop211Set p r) (prop211AddChar p r x) : ℂ) =
      prop211AddChar p r x (prop211Partner p r) +
        ∏ j : Fin (s + 1), ZMod.ramanujanSum (p j ^ r j) (x j) := by
  classical
  obtain ⟨hfilter, hdisj⟩ := prop211Finset_spec hs hp0 hp hr
  have hprod : (∏ j : Fin (s + 1), ZMod.ramanujanSum (p j ^ r j) (x j)) =
      ∑ g ∈ prop211USet p r, prop211AddChar p r x g := by
    simp_rw [ZMod.ramanujanSum_eq_sum_ite_isUnit]
    exact (sum_prop211USet_eq_prod fun j y ↦ ZMod.stdAddChar (x j * y)).symm
  rw [SimpleGraph.ofReal_addCayleyAdjEig]
  change ∑ g ∈ Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet (prop211Set p r)),
      prop211AddChar p r x g = _
  rw [hfilter, Finset.sum_union hdisj, Finset.sum_singleton, hprod, add_comm]

/-- Real adjacency eigenvalue formula for `SimpleGraph.addCayley (prop211Set p r)` in terms of
`ZMod.intRamanujanSum`. -/
theorem addCayleyAdjEig_prop211Set {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)] (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    SimpleGraph.addCayleyAdjEig (prop211Set p r) (prop211AddChar p r x) =
      (-1 : ℝ) ^ (x 0).val +
        ∏ j : Fin (s + 1), (ZMod.intRamanujanSum (p j ^ r j) (x j).val : ℝ) := by
  apply Complex.ofReal_injective
  rw [ofReal_addCayleyAdjEig_prop211Set hs hp0 hp hr x, prop211AddChar_partner hp0 hr x]
  simp_rw [ZMod.ramanujanSum_eq_intRamanujanSum_val]; push_cast; rfl

private lemma prop211_mod_eig {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)] :
    (∀ χ ∈ charSet0 (prop211Partner p r),
      ∃ k : ℤ, ((1 + ((∏ j : Fin (s + 1), p j ^ (r j - 1) : ℕ) : ℤ) * k : ℤ) : ℝ) =
        SimpleGraph.addCayleyAdjEig (prop211Set p r) χ) ∧
    (∀ χ ∈ charSet1 (prop211Partner p r),
      ∃ k : ℤ, ((-1 + ((∏ j : Fin (s + 1), p j ^ (r j - 1) : ℕ) : ℤ) * k : ℤ) : ℝ) =
        SimpleGraph.addCayleyAdjEig (prop211Set p r) χ) := by
  set M : ℕ := ∏ j : Fin (s + 1), p j ^ (r j - 1)
  have hdvd_prod (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
      ∃ k : ℤ, (∏ j : Fin (s + 1), (ZMod.intRamanujanSum (p j ^ r j) (x j).val : ℝ)) =
        ((M : ℤ) : ℝ) * (k : ℝ) := by
    have hdvd : (M : ℤ) ∣ ∏ j : Fin (s + 1), ZMod.intRamanujanSum (p j ^ r j) (x j).val := by
      rw [show (M : ℤ) = ∏ j : Fin (s + 1), ((p j ^ (r j - 1) : ℕ) : ℤ) by simp [M]]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦
        pow_pred_dvd_intRamanujanSum_prime_pow_val (hp j) (hr j) (x j)
    obtain ⟨k, hk⟩ := hdvd; exact ⟨k, by exact_mod_cast hk⟩
  refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := prop211AddChar_surjective p r χ
    have h1 := (mem_charSet0_iff _ _).mp hχ
    rw [prop211AddChar_partner hp0 hr x] at h1
    have heven : Even (x 0).val := (Nat.even_or_odd _).resolve_right fun ho ↦ by
      rw [ho.neg_one_pow] at h1; norm_num at h1
    obtain ⟨k, hk⟩ := hdvd_prod x; refine ⟨k, ?_⟩
    rw [addCayleyAdjEig_prop211Set hs hp0 hp hr x, heven.neg_one_pow, hk]; push_cast; rfl
  · obtain ⟨x, rfl⟩ := prop211AddChar_surjective p r χ
    have hm1 := (mem_charSet1_iff _ _).mp hχ
    rw [prop211AddChar_partner hp0 hr x] at hm1
    have hodd : Odd (x 0).val := (Nat.even_or_odd _).resolve_left fun he ↦ by
      rw [he.neg_one_pow] at hm1; norm_num at hm1
    obtain ⟨k, hk⟩ := hdvd_prod x; refine ⟨k, ?_⟩
    rw [addCayleyAdjEig_prop211Set hs hp0 hp hr x, hodd.neg_one_pow, hk]; push_cast; rfl

/-- The Cayley graph `SimpleGraph.addCayley (prop211Set p r)` is integral. -/
theorem isIntegral_addCayley_prop211Set {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)] :
    (SimpleGraph.addCayley (prop211Set p r)).IsIntegral :=
  isIntegral_of_mod_eig (two_nsmul_prop211Partner hp0 hr)
    (prop211_mod_eig hs hp0 hp hr).1 (prop211_mod_eig hs hp0 hp hr).2

/-- Whenever `∏ j, p j ^ (r j - 1) ∉ {1, 2}`, the spectral GCD of `prop211Set p r` with respect
to `prop211Partner p r` equals `∏ j, p j ^ (r j - 1)`. -/
theorem spectralGcd_prop211Set {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)]
    (hM1 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 1)
    (hM2 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 2) :
    spectralGcd (prop211Set p r) (prop211Partner p r) =
      ∏ j : Fin (s + 1), p j ^ (r j - 1) := by
  classical
  set M : ℕ := ∏ j : Fin (s + 1), p j ^ (r j - 1)
  set P : ℕ := ∏ j : Fin (s + 1), (p j - 1)
  set a := prop211Partner p r
  obtain ⟨he0, he1⟩ := prop211_mod_eig hs hp0 hp hr
  have hdeg : (cayleyDeg (prop211Set p r) : ℤ) = 1 + (M : ℤ) * (P : ℤ) := by
    rw [cayleyDeg_prop211Set hs hp0 hp hr,
      show (∏ j : Fin (s + 1), p j ^ (r j - 1) * (p j - 1)) = M * P from Finset.prod_mul_distrib]
    push_cast; ring
  refine Nat.dvd_antisymm ?_ (dvd_spectralGcd_of_mod_eig hdeg he0 he1)
  have hex_one : ∃ χ_z ∈ charFinset0 a, intCayleyEig (prop211Set p r) χ_z = 1 := by
    have hcase : 3 ≤ r 0 ∨ ∃ i : Fin (s + 1), i ≠ 0 ∧ 2 ≤ r i := by
      by_contra hnot; push Not at hnot
      by_cases htail : ∀ i : Fin (s + 1), i ≠ 0 → r i = 1
      · by_cases hr0 : r 0 = 1
        · exact hM1 (Finset.prod_eq_one fun j _ ↦ by
            by_cases hj : j = 0 <;> simp [hj, hr0, htail])
        · have hr0_2 : r 0 = 2 := by have := hr 0; have := hnot.1; omega
          apply hM2; dsimp only [M]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0),
            Finset.prod_eq_one fun j hj ↦ by simp [htail j (Finset.mem_erase.mp hj).1],
            mul_one, hp0, hr0_2]; norm_num
      · push Not at htail; obtain ⟨i, hi_ne, hi_ne1⟩ := htail
        exact absurd (hnot.2 i hi_ne) (not_lt.mpr (by have := hr i; omega))
    rcases hcase with hr0_3 | ⟨i, hi_ne, hri_2⟩
    · let xz : ∀ j : Fin (s + 1), ZMod (p j ^ r j) := Pi.single 0 (2 : ZMod (p 0 ^ r 0))
      have h2_lt : 2 < p 0 ^ r 0 := by
        rw [hp0]; exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by omega) hr0_3)
      have hxz0_val : (xz 0).val = 2 := by
        simp only [xz, Pi.single_eq_same]; exact ZMod.val_natCast_of_lt h2_lt
      have hxz0_ne : xz 0 ≠ 0 := by simpa [xz] using natCast_zmod_ne_zero zero_lt_two h2_lt
      have hndvd : ¬ (p 0 ^ (r 0 - 1) ∣ (xz 0).val) := by
        rw [hxz0_val, hp0]
        have h4 : 4 ≤ 2 ^ (r 0 - 1) := le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.not_dvd_of_pos_of_lt zero_lt_two (by omega)
      refine ⟨prop211AddChar p r xz, by
          rw [mem_charFinset0_iff, prop211AddChar_partner hp0 hr xz, hxz0_val]; norm_num,
        intCayleyEig_eq_of_coe_eq ?_⟩
      rw [addCayleyAdjEig_prop211Set hs hp0 hp hr xz, hxz0_val,
        Finset.prod_eq_zero (Finset.mem_univ 0) (by
          rw [intRamanujanSum_prime_pow_val (hp 0) (hr 0) (xz 0)]
          simp [hxz0_ne, hndvd])]; norm_num
    · let xz : ∀ j : Fin (s + 1), ZMod (p j ^ r j) := Pi.single i (1 : ZMod (p i ^ r i))
      have h1_lt : 1 < p i ^ r i := one_lt_pow₀ (hp i).one_lt (by have := hr i; omega)
      have hxzi_val : (xz i).val = 1 := by
        simp only [xz, Pi.single_eq_same]; exact @ZMod.val_one (p i ^ r i) ⟨h1_lt⟩
      have hxzi_ne : xz i ≠ 0 := by simpa [xz] using natCast_zmod_ne_zero zero_lt_one h1_lt
      have hndvd : ¬ (p i ^ (r i - 1) ∣ (xz i).val) := by
        have hri_pos : 0 < r i - 1 := by omega
        rw [hxzi_val]
        exact Nat.not_dvd_of_pos_of_lt zero_lt_one (one_lt_pow₀ (hp i).one_lt hri_pos.ne')
      refine ⟨prop211AddChar p r xz, by
          rw [mem_charFinset0_iff, prop211AddChar_partner hp0 hr xz]
          simp [xz, Pi.single_eq_of_ne hi_ne.symm],
        intCayleyEig_eq_of_coe_eq ?_⟩
      rw [addCayleyAdjEig_prop211Set hs hp0 hp hr xz,
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [intRamanujanSum_prime_pow_val (hp i) (hr i) (xz i)]
          simp [hxzi_ne, hndvd])]
      simp [xz, Pi.single_eq_of_ne hi_ne.symm]
  obtain ⟨χ_z, hχ_z_mem, hχ_z_eig⟩ := hex_one
  have hdvd_MP : spectralGcd (prop211Set p r) a ∣ M * P :=
    spectralGcd_dvd_deg_sub_of_mem hχ_z_mem (n := M * P)
      (by rw [hdeg, hχ_z_eig]; push_cast; ring)
  let xs : ∀ j : Fin (s + 1), ZMod (p j ^ r j) :=
    fun j ↦ if j = 0 then 0 else ((p j ^ (r j - 1) : ℕ) : ZMod (p j ^ r j))
  have hxs0 : xs 0 = 0 := by simp [xs]
  have hχ_s_mem : prop211AddChar p r xs ∈ charFinset0 a := by
    rw [mem_charFinset0_iff, prop211AddChar_partner hp0 hr xs, hxs0]; simp
  have hprod_xs : (∏ j : Fin (s + 1), ZMod.intRamanujanSum (p j ^ r j) (xs j).val) =
      (-1 : ℤ) ^ s * (M : ℤ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]
    have hf0 : ZMod.intRamanujanSum (p 0 ^ r 0) (xs 0).val =
        ((p 0 ^ (r 0 - 1) : ℕ) : ℤ) := by
      rw [hxs0, intRamanujanSum_prime_pow_val (hp 0) (hr 0) 0, ite_eq_left rfl, hp0]; norm_num
    have hferase : (∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)),
          ZMod.intRamanujanSum (p j ^ r j) (xs j).val) =
        ∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)), (-((p j ^ (r j - 1) : ℕ) : ℤ)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hlt : p j ^ (r j - 1) < p j ^ r j := by
        rw [← show p j ^ (r j - 1) * p j = p j ^ r j by rw [← pow_succ, Nat.sub_add_cancel (hr j)]]
        exact lt_mul_of_one_lt_right (pow_pos (hp j).pos _) (hp j).one_lt
      have hxsj : xs j = ((p j ^ (r j - 1) : ℕ) : ZMod (p j ^ r j)) := ite_eq_right hj_ne
      have hval : (xs j).val = p j ^ (r j - 1) := hxsj ▸ ZMod.val_natCast_of_lt hlt
      have hne0 : xs j ≠ 0 := hxsj ▸ natCast_zmod_ne_zero (pow_pos (hp j).pos _) hlt
      rw [intRamanujanSum_prime_pow_val (hp j) (hr j) (xs j)]
      simp [hne0, hval]
    rw [hf0, hferase, Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have hM_split : ((p 0 ^ (r 0 - 1) : ℕ) : ℤ) *
        (∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)), ((p j ^ (r j - 1) : ℕ) : ℤ)) = (M : ℤ) := by
      rw [show (M : ℤ) = ∏ j : Fin (s + 1), ((p j ^ (r j - 1) : ℕ) : ℤ) by simp [M],
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]
    linear_combination (-1 : ℤ) ^ s * hM_split
  have hχ_s_eig : intCayleyEig (prop211Set p r) (prop211AddChar p r xs) =
      1 + (-1 : ℤ) ^ s * (M : ℤ) := by
    refine intCayleyEig_eq_of_coe_eq ?_
    rw [addCayleyAdjEig_prop211Set hs hp0 hp hr xs, hxs0, ZMod.val_zero, pow_zero]
    have hpc : ((∏ j : Fin (s + 1), ZMod.intRamanujanSum (p j ^ r j) (xs j).val : ℤ) : ℝ) =
        (((-1 : ℤ) ^ s * (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hprod_xs
    push_cast at hpc ⊢; linarith
  have hfinish {Q : ℕ} (hcop : Nat.Coprime P Q)
      (hdeg_eq : (cayleyDeg (prop211Set p r) : ℤ) -
        intCayleyEig (prop211Set p r) (prop211AddChar p r xs) = ((M * Q : ℕ) : ℤ)) :
      spectralGcd (prop211Set p r) a ∣ M := by
    rw [← show Nat.gcd (M * P) (M * Q) = M by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]]
    exact Nat.dvd_gcd hdvd_MP (spectralGcd_dvd_deg_sub_of_mem hχ_s_mem hdeg_eq)
  rcases Nat.even_or_odd s with heven | hodd
  · have hP1 : 1 ≤ P := Finset.one_le_prod fun j _ ↦ Nat.sub_pos_of_lt (hp j).one_lt
    refine hfinish (Q := P - 1) (by rw [show P = (P - 1) + 1 by omega]; simp) ?_
    rw [hdeg, hχ_s_eig, heven.neg_one_pow, one_mul, Nat.cast_mul, Nat.cast_sub hP1, Nat.cast_one]
    ring
  · refine hfinish (Q := P + 1) (by simp) ?_
    rw [hdeg, hχ_s_eig, hodd.neg_one_pow, neg_one_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- When `∏ j, p j ^ (r j - 1) ∉ {1, 2, 4}`, `SimpleGraph.addCayley (prop211Set p r)` exhibits
proper fractional revival between `x` and `x + prop211Partner p r` at time
`t = 2 * π / ∏ j, p j ^ (r j - 1)`. -/
theorem prop211_hasProperFractionalRevivalAt {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)]
    (h1 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 1)
    (h2 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 2)
    (h4 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 4)
    (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (prop211Set p r))
      (Complex.cos (2 * Real.pi / ((∏ j : Fin (s + 1), p j ^ (r j - 1) : ℕ) : ℝ)))
      (Complex.I * Complex.sin (2 * Real.pi / ((∏ j : Fin (s + 1), p j ^ (r j - 1) : ℕ) : ℝ)))
      x (x + prop211Partner p r)
      (2 * Real.pi / ((∏ j : Fin (s + 1), p j ^ (r j - 1) : ℕ) : ℝ)) := by
  have ha : addOrderOf (prop211Partner p r) = 2 :=
    addOrderOf_eq_two_iff.mpr ⟨prop211Partner_ne_zero hp0 hr, two_nsmul_prop211Partner hp0 hr⟩
  have h0 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (pow_pos (hp j).pos _).ne'
  obtain ⟨he0, he1⟩ := prop211_mod_eig hs hp0 hp hr
  exact hasProperFractionalRevivalAt_of_mod_eig ha h0 h1 h2 h4 he0 he1 x

/-- Existence of proper fractional revival between `x` and `x + prop211Partner p r` on
`SimpleGraph.addCayley (prop211Set p r)` when `∏ j, p j ^ (r j - 1) ∉ {1, 2, 4}`. -/
theorem prop211_hasProperFractionalRevival {s : ℕ} (hs : 1 ≤ s) {p r : Fin (s + 1) → ℕ}
    (hp0 : p 0 = 2) (hp : ∀ j, (p j).Prime) (hr : ∀ j, 1 ≤ r j)
    [∀ j, NeZero (p j ^ r j)]
    (h1 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 1)
    (h2 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 2)
    (h4 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 4)
    (x : ∀ j : Fin (s + 1), ZMod (p j ^ r j)) :
    HasProperFractionalRevival (SimpleGraph.addCayley (prop211Set p r))
      x (x + prop211Partner p r) := by
  rw [hasProperFractionalRevival_def]
  have hMpos : (0 : ℝ) < ((∏ j : Fin (s + 1), p j ^ (r j - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ pow_pos (hp j).pos _)
  exact ⟨2 * Real.pi / ((∏ j : Fin (s + 1), p j ^ (r j - 1) : ℕ) : ℝ),
    div_pos (by positivity) hMpos, _, _,
    prop211_hasProperFractionalRevivalAt hs hp0 hp hr h1 h2 h4 x⟩

end Prop211Family

/-! ### 2. Eigenvalue Sign Erratum Witness (`main.tex:668`) -/

section EigenvalueSignErratum

/-- Concrete sign witness on `prop211Set`: when `s = 1`, `p = ![2, 3]`, `r = ![1, 2]`, and
`x = (1, 0)` (so `x 0 ≠ 0`, `padicValNat 2 (x 0).val = 0 = r 0 - 1`, and `x 1 = 0`), the exact
eigenvalue is `(-1) ^ 1 + (-1) * 6 = -7`, distinct from `1 + (-6) = -5`. -/
theorem prop211_eig_one_zero_counterexample :
    let p : Fin (1 + 1) → ℕ := ![2, 3]
    let r : Fin (1 + 1) → ℕ := ![1, 2]
    ∃ (_ : ∀ j, NeZero (p j ^ r j)) (x : ∀ j : Fin (1 + 1), ZMod (p j ^ r j)),
      p 0 = 2 ∧ (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, 1 ≤ r j) ∧
      (∏ j : Fin (1 + 1), p j ^ (r j - 1)) ∉ ({1, 2, 4} : Set ℕ) ∧
      x 0 = 1 ∧ x 0 ≠ 0 ∧ padicValNat 2 (x 0).val = r 0 - 1 ∧ x 1 = 0 ∧
      SimpleGraph.addCayleyAdjEig (prop211Set p r) (prop211AddChar p r x) = -7 ∧
      SimpleGraph.addCayleyAdjEig (prop211Set p r) (prop211AddChar p r x) ≠
        1 + ((-1 : ℝ) ^ (1 : ℕ) * ((p 0 ^ (r 0 - 1) : ℕ) : ℝ) *
          ((p 1 ^ (r 1 - 1) * (p 1 - 1) : ℕ) : ℝ)) := by
  let p : Fin (1 + 1) → ℕ := ![2, 3]
  let r : Fin (1 + 1) → ℕ := ![1, 2]
  have hp0 : p 0 = 2 := rfl
  have hp : ∀ j, (p j).Prime := Fin.forall_fin_two.mpr ⟨Nat.prime_two, Nat.prime_three⟩
  have hinj : Function.Injective p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hr : ∀ j, 1 ≤ r j := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  let hnz : ∀ j, NeZero (p j ^ r j) := fun j ↦ neZero_pow_of_prime (hp j)
  let x : ∀ j : Fin (1 + 1), ZMod (p j ^ r j) := fun j ↦ if j = 0 then 1 else 0
  have hv0 : (x 0).val = 1 := by dsimp [x, p, r]; decide
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0; rw [hv0, ZMod.val_zero] at hv; exact one_ne_zero hv
  have hpad : padicValNat 2 (x 0).val = r 0 - 1 :=
    (dvd_prime_pow_pred_val_iff_padicValNat (hp 0) (hr 0) hx0_ne).mp (by rw [hv0]; simp [p, r])
  have hM : (∏ j : Fin (1 + 1), p j ^ (r j - 1)) = 3 := by rw [Fin.prod_univ_two]; decide
  have heig : SimpleGraph.addCayleyAdjEig (prop211Set p r) (prop211AddChar p r x) = -7 := by
    rw [addCayleyAdjEig_prop211Set le_rfl hp0 hp hr x, Fin.prod_univ_two,
      intRamanujanSum_prime_pow_val (hp 0) (hr 0) (x 0),
      intRamanujanSum_prime_pow_val (hp 1) (hr 1) (x 1),
      show x 1 = 0 from rfl, ite_eq_left rfl, ite_eq_right hx0_ne,
      ite_eq_left (by rw [hv0]; simp [p, r] : p 0 ^ (r 0 - 1) ∣ (x 0).val), hv0]
    norm_num [p, r]
  refine ⟨hnz, x, hp0, hp, hinj, hr, by rw [hM]; decide, rfl, hx0_ne, hpad, rfl, heig, ?_⟩
  rw [heig]; norm_num [p, r]

end EigenvalueSignErratum

/-! ### 3. Remark 3 Existence Consequences (`main.tex:715-717`) -/

section Remark3Consequences

/-- For every odd prime `q`, taking `p = ![2, q]` and `r = ![1, 2]` in `prop211Set` produces a
connected abelian Cayley graph of singly-even order `2 * q ^ 2` (`¬ 4 ∣ 2 * q ^ 2`) admitting
proper fractional revival. -/
theorem exists_prop211_singlyEven_hasProperFractionalRevival
    {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (S : Set G) (_ : DecidablePred (· ∈ S)) (x y : G),
      Fintype.card G = 2 * q ^ 2 ∧ Even (Fintype.card G) ∧ ¬ (4 ∣ Fintype.card G) ∧
        -S = S ∧ (0 : G) ∉ S ∧
        (SimpleGraph.addCayley S).Connected ∧
        HasProperFractionalRevival (SimpleGraph.addCayley S) x y := by
  let p : Fin (1 + 1) → ℕ := ![2, q]
  let r : Fin (1 + 1) → ℕ := ![1, 2]
  have hp0 : p 0 = 2 := rfl
  have hp : ∀ j, (p j).Prime := Fin.forall_fin_two.mpr ⟨Nat.prime_two, hq⟩
  have hq_ne2 : q ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h ▸ even_two)
  have hinj : Function.Injective p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hr : ∀ j, 1 ≤ r j := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  let _ : ∀ j, NeZero (p j ^ r j) := fun j ↦ neZero_pow_of_prime (hp j)
  have hM : (∏ j : Fin (1 + 1), p j ^ (r j - 1)) = q := by rw [Fin.prod_univ_two]; simp [p, r]
  have hM4 : (∏ j : Fin (1 + 1), p j ^ (r j - 1)) ≠ 4 := fun h4 ↦
    (Nat.not_even_iff_odd.mpr hq_odd) ((hM ▸ h4) ▸ by decide)
  have hcard : Fintype.card (∀ j : Fin (1 + 1), ZMod (p j ^ r j)) = 2 * q ^ 2 := by
    rw [Fintype.card_pi]; simp_rw [ZMod.card]; rw [Fin.prod_univ_two]; simp [p, r]
  have hn4 : ¬ (4 ∣ 2 * q ^ 2) := fun hdvd ↦ hq_ne2 ((Nat.prime_dvd_prime_iff_eq
    Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow
      ((Nat.mul_dvd_mul_iff_left zero_lt_two).mp hdvd))).symm
  refine ⟨∀ j : Fin (1 + 1), ZMod (p j ^ r j), inferInstance, inferInstance, inferInstance,
    prop211Set p r, inferInstance, 0, 0 + prop211Partner p r, hcard,
    hcard ▸ ⟨q ^ 2, by ring⟩, hcard ▸ hn4, neg_prop211Set hp0 hp hr,
    zero_notMem_prop211Set hp0 hp hr, connected_addCayley_prop211Set le_rfl hp0 hp hinj hr,
    prop211_hasProperFractionalRevival le_rfl hp0 hp hr (hM ▸ hq.ne_one) (hM ▸ hq_ne2) hM4 0⟩

/-- Concrete singly-even order-18 witness (`q = 3`) from `prop211Set ![2, 3] ![1, 2]`. -/
theorem prop211_order18_hasProperFractionalRevival :
    let p : Fin (1 + 1) → ℕ := ![2, 3]
    let r : Fin (1 + 1) → ℕ := ![1, 2]
    ∃ (_ : ∀ j, NeZero (p j ^ r j)),
      Fintype.card (∀ j : Fin (1 + 1), ZMod (p j ^ r j)) = 18 ∧
        ¬ (4 ∣ Fintype.card (∀ j : Fin (1 + 1), ZMod (p j ^ r j))) ∧
        (SimpleGraph.addCayley (prop211Set p r)).Connected ∧
        HasProperFractionalRevival (SimpleGraph.addCayley (prop211Set p r))
          0 (prop211Partner p r) := by
  let p : Fin (1 + 1) → ℕ := ![2, 3]
  let r : Fin (1 + 1) → ℕ := ![1, 2]
  have hp0 : p 0 = 2 := rfl
  have hp : ∀ j, (p j).Prime := Fin.forall_fin_two.mpr ⟨Nat.prime_two, Nat.prime_three⟩
  have hinj : Function.Injective p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hr : ∀ j, 1 ≤ r j := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  let hnz : ∀ j, NeZero (p j ^ r j) := fun j ↦ neZero_pow_of_prime (hp j)
  have hM : (∏ j : Fin (1 + 1), p j ^ (r j - 1)) = 3 := by rw [Fin.prod_univ_two]; decide
  have hcard : Fintype.card (∀ j : Fin (1 + 1), ZMod (p j ^ r j)) = 18 := by
    rw [Fintype.card_pi]; simp_rw [ZMod.card]; rw [Fin.prod_univ_two]; decide
  refine ⟨hnz, hcard, by rw [hcard]; decide,
    connected_addCayley_prop211Set le_rfl hp0 hp hinj hr, ?_⟩
  simpa using prop211_hasProperFractionalRevival le_rfl hp0 hp hr
    (by rw [hM]; decide) (by rw [hM]; decide) (by rw [hM]; decide) 0

/-- For every positive even integer `n` divisible by `q ^ 2` for some odd prime `q`, factoring
`n` into its distinct prime powers yields a connected multi-prime-power Cayley graph
`SimpleGraph.addCayley (prop211Set p r)` of order `n` admitting proper fractional revival. -/
theorem exists_prop211_connected_hasProperFractionalRevival_of_even_of_odd_prime_sq_dvd
    {n : ℕ} (hn : 0 < n) (heven : Even n) (hq : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ^ 2 ∣ n) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (S : Set G) (_ : DecidablePred (· ∈ S)) (x y : G),
      Fintype.card G = n ∧ -S = S ∧ (0 : G) ∉ S ∧
        (SimpleGraph.addCayley S).Connected ∧
        HasProperFractionalRevival (SimpleGraph.addCayley S) x y := by
  obtain ⟨q, hq_prime, hq_odd, hq2_dvd⟩ := hq
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hn.ne'⟩
  have hq_ne2 : q ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h ▸ even_two)
  have hq_mem : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq_ne2,
    Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans (dvd_pow_self q (by decide)) hq2_dvd, hn.ne'⟩⟩
  set F : Finset ℕ := n.primeFactors.erase 2
  set s : ℕ := F.card
  have hs : 1 ≤ s := Finset.card_pos.mpr ⟨q, hq_mem⟩
  let e : Fin s ↪o ℕ := F.orderEmbOfFin rfl
  let p : Fin (s + 1) → ℕ := Fin.cons 2 e
  let r : Fin (s + 1) → ℕ := fun j ↦ n.factorization (p j)
  have hp0 : p 0 = 2 := rfl
  have hp_mem (j : Fin (s + 1)) : p j ∈ n.primeFactors := by
    induction j using Fin.cases with
    | zero => exact h2_mem
    | succ i => exact Finset.erase_subset 2 n.primeFactors (F.orderEmbOfFin_mem rfl i)
  have hp (j : Fin (s + 1)) : (p j).Prime := Nat.prime_of_mem_primeFactors (hp_mem j)
  have hinj : Function.Injective p := fun i j hij ↦ by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => rfl
      | succ j' => exact absurd hij.symm (Finset.mem_erase.mp (F.orderEmbOfFin_mem rfl j')).1
    | succ i' => induction j using Fin.cases with
      | zero => exact absurd hij (Finset.mem_erase.mp (F.orderEmbOfFin_mem rfl i')).1
      | succ j' => exact congrArg Fin.succ (e.injective hij)
  have hr (j : Fin (s + 1)) : 1 ≤ r j :=
    (hp j).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors (hp_mem j))
  let _ : ∀ j, NeZero (p j ^ r j) := fun j ↦ neZero_pow_of_prime (hp j)
  have hprod_F : (∏ i : Fin s, (e i) ^ n.factorization (e i)) =
      ∏ m ∈ F, m ^ n.factorization m := by
    refine Finset.prod_bij (fun i _ ↦ e i) (fun i _ ↦ F.orderEmbOfFin_mem rfl i)
      (fun _ _ _ _ h ↦ e.injective h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨i, rfl⟩ := (show m ∈ Set.range e by rwa [Finset.range_orderEmbOfFin])
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have hprod_n : (∏ j : Fin (s + 1), p j ^ r j) = n := by
    rw [Fin.prod_univ_succ]
    change 2 ^ n.factorization 2 * (∏ i : Fin s, (e i) ^ n.factorization (e i)) = n
    rw [hprod_F, Finset.mul_prod_erase n.primeFactors (fun m ↦ m ^ n.factorization m) h2_mem,
      ← Nat.support_factorization n]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  obtain ⟨j₁, hj₁⟩ := (show q ∈ Set.range e by rwa [Finset.range_orderEmbOfFin])
  have hq_dvd_M : q ∣ ∏ j : Fin (s + 1), p j ^ (r j - 1) := by
    have h2_le : 2 ≤ r j₁.succ := by
      change 2 ≤ n.factorization (e j₁)
      rw [hj₁]; exact (hq_prime.pow_dvd_iff_le_factorization hn.ne').mp hq2_dvd
    have hq_dvd_pow : q ∣ p j₁.succ ^ (r j₁.succ - 1) := by
      change q ∣ (e j₁) ^ (r j₁.succ - 1)
      rw [hj₁]; exact dvd_pow_self q (by omega)
    exact dvd_trans hq_dvd_pow (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have hM1 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 1 := fun h1 ↦
    hq_prime.ne_one (Nat.dvd_one.mp (h1 ▸ hq_dvd_M))
  have hM2 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 2 := fun h2 ↦
    hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp (h2 ▸ hq_dvd_M))
  have hM4 : (∏ j : Fin (s + 1), p j ^ (r j - 1)) ≠ 4 := fun h4 ↦
    hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
      (hq_prime.dvd_of_dvd_pow (n := 2) (by simpa [h4] using hq_dvd_M)))
  have hcard : Fintype.card (∀ j : Fin (s + 1), ZMod (p j ^ r j)) = n := by
    rw [Fintype.card_pi]; simp_rw [ZMod.card]; exact hprod_n
  refine ⟨∀ j : Fin (s + 1), ZMod (p j ^ r j), inferInstance, inferInstance, inferInstance,
    prop211Set p r, inferInstance, 0, 0 + prop211Partner p r, hcard,
    neg_prop211Set hp0 hp hr, zero_notMem_prop211Set hp0 hp hr,
    connected_addCayley_prop211Set hs hp0 hp hinj hr,
    prop211_hasProperFractionalRevival hs hp0 hp hr hM1 hM2 hM4 0⟩

end Remark3Consequences

end Papers.arxiv_2208_05107
