module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09852.MarkoffHomomorphism

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Christoffel–Markoff Tree Bijection, Surjectivity, and Markoff Injectivity Conjecture

This module formalizes under standard Lean axioms the bijection between the Christoffel tree and
ordered positive Markoff triples, surjectivity onto all Markoff numbers, and the equivalence
between the Markoff Injectivity Conjecture and Frobenius's Markoff Uniqueness Conjecture from
Sébastien Labbé, Mélodie Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity
conjecture holds* (`arXiv:2212.09852v4`, `qmarkoff.tex`).

## Main declarations

- **Unique standard splitting and ordered triple map**: `christoffelSplitLen`,
  `christoffelTripleVal`, `christoffelTripleVal_append`, `christoffelToOrderedTriple`,
  `christoffelToOrderedTriple_bijective`.
- **Surjectivity onto Markoff numbers and Conjecture 1.1**: `isMarkoffNumber_mu_12`,
  `isMarkoffNumber_iff_exists_christoffelWord`, `MarkoffInjectivityConjecture`,
  `markoffInjectivityConjecture_iff_markoffUniquenessConjecture`.

## Source correspondence

- `qmarkoff.tex`, Section 1 (lines 109–137) and Section 2
  (lines 486–494): surjectivity of $w \mapsto \mu(w)_{12}$ onto Markoff numbers and
  Conjecture 1.1 (Markoff Injectivity Conjecture) — `christoffelToOrderedTriple_bijective`,
  `isMarkoffNumber_iff_exists_christoffelWord`, `MarkoffInjectivityConjecture`,
  `markoffInjectivityConjecture_iff_markoffUniquenessConjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Standard Factorization Length and Ordered-Triple Map -/

/-- Prefix length of the unique standard factorization `w = u ++ v` of a proper Christoffel word. -/
def christoffelSplitLen (w : List Bool) : ℕ :=
  (Nat.gcdA (countOne w) w.length % (w.length : ℤ)).toNat

lemma christoffelSplitLen_def (w : List Bool) :
    christoffelSplitLen w = (Nat.gcdA (countOne w) w.length % (w.length : ℤ)).toNat := by rfl

private lemma christoffelSplitLen_append {u v : List Bool}
    (hu : IsChristoffelWord u) (hv : IsChristoffelWord v) (huv : IsChristoffelWord (u ++ v)) :
    christoffelSplitLen (u ++ v) = u.length := by
  obtain ⟨a₁, b₁, hc₁, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hu
  obtain ⟨a₂, b₂, hc₂, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hv
  obtain ⟨a₃, b₃, hc₃, heq⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp huv
  obtain ⟨rfl, rfl, hdet⟩ := det_eq_one_of_lowerChristoffel_append hc₁ hc₂ hc₃ heq
  have hp1 := add_pos_of_coprime hc₁; have hp2 := add_pos_of_coprime hc₂
  set n₁ := a₁ + b₁; set n₂ := a₂ + b₂
  set N := n₁ + n₂; set B := b₁ + b₂
  have hlen : (List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂).length = N := by
    simp [N, n₁, n₂]
  have hcnt : countOne (List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂) = B := by
    rw [countOne_append, countOne_lowerChristoffel hp1, countOne_lowerChristoffel hp2]
  have hcop_BN : Nat.Coprime B N := by
    have hc : Nat.Coprime ((a₁ + a₂) + B) B := Nat.coprime_add_self_left.mpr hc₃
    rw [show (a₁ + a₂) + B = N by omega] at hc; exact hc.symm
  rw [christoffelSplitLen_def, hlen, hcnt, List.length_lowerChristoffel]
  set k := (Nat.gcdA B N % (N : ℤ)).toNat
  obtain ⟨hk1, hkN, hk_mod⟩ := gcdA_mod_toNat_spec hcop_BN (by omega : 2 ≤ N)
  have hn1_eq : n₁ * B = N * b₁ + 1 := by dsimp only [n₁, n₂, N, B]; nlinarith
  have hn1_mod : (n₁ * B) % N = 1 := by
    rw [hn1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hdvd : (N : ℤ) ∣ ((k : ℤ) - n₁) * B := by
    apply Int.dvd_of_emod_eq_zero
    have hk_z : ((k : ℤ) * B) % N = 1 := by exact_mod_cast hk_mod
    have hn1_z : ((n₁ : ℤ) * B) % N = 1 := by exact_mod_cast hn1_mod
    rw [sub_mul, Int.sub_emod, hk_z, hn1_z, sub_self, Int.zero_emod]
  obtain ⟨c, hc⟩ := (Nat.isCoprime_iff_coprime.mpr hcop_BN.symm).dvd_of_dvd_mul_right hdvd
  have hlo : -(N : ℤ) < (N : ℤ) * c := by omega
  have hhi : (N : ℤ) * c < N := by omega
  have h1 : -1 < c := by nlinarith
  have h2 : c < 1 := by nlinarith
  have hc0 : c = 0 := by omega
  rw [hc0, mul_zero] at hc; omega

private lemma length_pos_of_isChristoffelWord {w : List Bool} (hw : IsChristoffelWord w) :
    1 ≤ w.length := by
  obtain ⟨a, b, hc, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hw
  rw [List.length_lowerChristoffel]; exact add_pos_of_coprime hc

private lemma isProperChristoffelWord_of_standardPair {u v : List Bool}
    (hu : IsChristoffelWord u) (hv : IsChristoffelWord v) (huv : IsChristoffelWord (u ++ v)) :
    IsProperChristoffelWord (u ++ v) := by
  have hlu := length_pos_of_isChristoffelWord hu; have hlv := length_pos_of_isChristoffelWord hv
  exact isProperChristoffelWord_iff.mpr ⟨huv,
    fun h ↦ by have hl := congrArg List.length h; simp at hl; omega,
    fun h ↦ by have hl := congrArg List.length h; simp at hl; omega⟩

private lemma exists_standard_pair_of_proper {w : List Bool} (hw : IsProperChristoffelWord w) :
    ∃ u v, IsChristoffelWord u ∧ IsChristoffelWord v ∧ w = u ++ v := by
  obtain ⟨a, b, ha, hb, hcop, rfl⟩ := isProperChristoffelWord_iff_exists_lowerChristoffel.mp hw
  obtain ⟨a₁, b₁, a₂, b₂, hp1, hp2, rfl, rfl, hdet⟩ := exists_standard_split ha hb hcop
  obtain ⟨hu, hv, _⟩ := isChristoffelWord_standardPair_of_det_eq_one hp1 hp2 hdet
  exact ⟨_, _, hu, hv, (lowerChristoffel_append_of_det_eq_one hp1 hp2 hdet).symm⟩

private lemma standard_pair_unique {u₁ v₁ u₂ v₂ : List Bool}
    (hu₁ : IsChristoffelWord u₁) (hv₁ : IsChristoffelWord v₁)
    (hu₂ : IsChristoffelWord u₂) (hv₂ : IsChristoffelWord v₂)
    (huv₁ : IsChristoffelWord (u₁ ++ v₁)) (heq : u₁ ++ v₁ = u₂ ++ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have huv₂ : IsChristoffelWord (u₂ ++ v₂) := heq ▸ huv₁
  have hs₁ := christoffelSplitLen_append hu₁ hv₁ huv₁
  have hs₂ := christoffelSplitLen_append hu₂ hv₂ huv₂
  refine ⟨?_, ?_⟩
  · have ht₁ : (u₁ ++ v₁).take (christoffelSplitLen (u₁ ++ v₁)) = u₁ := by rw [hs₁, List.take_left]
    have ht₂ : (u₂ ++ v₂).take (christoffelSplitLen (u₂ ++ v₂)) = u₂ := by rw [hs₂, List.take_left]
    rw [← ht₁, ← ht₂, heq]
  · have hd₁ : (u₁ ++ v₁).drop (christoffelSplitLen (u₁ ++ v₁)) = v₁ := by rw [hs₁, List.drop_left]
    have hd₂ : (u₂ ++ v₂).drop (christoffelSplitLen (u₂ ++ v₂)) = v₂ := by rw [hs₂, List.drop_left]
    rw [← hd₁, ← hd₂, heq]

/-- Raw ordered triple `(a, b, c) ∈ ℤ × ℤ × ℤ` associated to a binary word `w`:
`[false] ↦ (1, 1, 1)`, `[true] ↦ (1, 1, 2)`, and any other word `w` with split `(u, v)` at
`christoffelSplitLen w` maps to `(min (mu u 0 1) (mu v 0 1), max (mu u 0 1) (mu v 0 1), mu w 0 1)`.
-/
def christoffelTripleVal (w : List Bool) : ℤ × ℤ × ℤ :=
  if w = [false] then (1, 1, 1) else if w = [true] then (1, 1, 2) else
    let u := w.take (christoffelSplitLen w); let v := w.drop (christoffelSplitLen w)
    (min (mu u 0 1) (mu v 0 1), max (mu u 0 1) (mu v 0 1), mu w 0 1)

lemma christoffelTripleVal_def (w : List Bool) :
    christoffelTripleVal w = if w = [false] then (1, 1, 1) else if w = [true] then (1, 1, 2) else
      let u := w.take (christoffelSplitLen w); let v := w.drop (christoffelSplitLen w)
      (min (mu u 0 1) (mu v 0 1), max (mu u 0 1) (mu v 0 1), mu w 0 1) := by rfl

@[simp, grind =] lemma christoffelTripleVal_false : christoffelTripleVal [false] = (1, 1, 1) := by
  simp [christoffelTripleVal]

@[simp, grind =] lemma christoffelTripleVal_true : christoffelTripleVal [true] = (1, 1, 2) := by
  simp [christoffelTripleVal]

@[simp, grind =] lemma christoffelTripleVal_snd_snd (w : List Bool) :
    (christoffelTripleVal w).2.2 = mu w 0 1 := by
  by_cases h0 : w = [false]
  · subst h0; simp [christoffelTripleVal, mu_cons, mu_nil]
  · by_cases h1 : w = [true]
    · subst h1; simp [christoffelTripleVal, mu_cons, mu_nil]
    · simp [christoffelTripleVal, h0, h1]

/-- For any Christoffel standard pair `(u, v)`, `christoffelTripleVal (u ++ v)` yields the ordered
triple `(min (mu u 0 1) (mu v 0 1), max (mu u 0 1) (mu v 0 1), mu (u ++ v) 0 1)`. -/
lemma christoffelTripleVal_append {u v : List Bool}
    (hu : IsChristoffelWord u) (hv : IsChristoffelWord v) (huv : IsChristoffelWord (u ++ v)) :
    christoffelTripleVal (u ++ v) =
      (min (mu u 0 1) (mu v 0 1), max (mu u 0 1) (mu v 0 1), mu (u ++ v) 0 1) := by
  obtain ⟨_, hne0, hne1⟩ :=
    isProperChristoffelWord_iff.mp (isProperChristoffelWord_of_standardPair hu hv huv)
  simp only [christoffelTripleVal_def, hne0, hne1, ↓reduceIte]
  rw [christoffelSplitLen_append hu hv huv, List.take_left, List.drop_left]

private lemma christoffelTripleVal_spec {w : List Bool} (hw : IsChristoffelWord w) :
    let t := christoffelTripleVal w
    0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * t.1 * t.2.1 * t.2.2 := by
  by_cases h0 : w = [false]
  · subst h0; simp [christoffelTripleVal]
  · by_cases h1 : w = [true]
    · subst h1; simp [christoffelTripleVal]
    · obtain ⟨u, v, hu, hv, rfl⟩ :=
        exists_standard_pair_of_proper (isProperChristoffelWord_iff.mpr ⟨hw, h0, h1⟩)
      rw [christoffelTripleVal_append hu hv hw]
      obtain ⟨_, _, _, hrec, _⟩ := mu_standardPair_invariant hu hv hw
      obtain ⟨ht, hxy, hzy⟩ := isRecursiveMarkoffTriple_iff.mp hrec
      obtain ⟨hx, _, hz, hmark⟩ := unpack_mem_positiveMarkoffTriples ht
      refine ⟨lt_min hx hz, min_le_max, max_le hxy hzy, ?_⟩
      rcases le_total (mu u 0 1) (mu v 0 1) with hle | hge
      · rw [min_eq_left hle, max_eq_right hle]; linear_combination hmark
      · rw [min_eq_right hge, max_eq_left hge]; linear_combination hmark

/-- Canonical map from Christoffel words `{w : List Bool // IsChristoffelWord w}` to ordered
positive Markoff triples `{t : ℤ × ℤ × ℤ // 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * t.1 * t.2.1 * t.2.2}`, sending `[false] ↦ (1, 1, 1)`,
`[true] ↦ (1, 1, 2)`, and every proper Christoffel word `u ++ v` of unique standard pair `(u, v)`
to `(min (mu u 0 1) (mu v 0 1), max (mu u 0 1) (mu v 0 1), mu (u ++ v) 0 1)`. -/
def christoffelToOrderedTriple (w : {w : List Bool // IsChristoffelWord w}) :
    {t : ℤ × ℤ × ℤ //
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * t.1 * t.2.1 * t.2.2} :=
  ⟨christoffelTripleVal w.1, christoffelTripleVal_spec w.2⟩

lemma christoffelToOrderedTriple_def (w : {w : List Bool // IsChristoffelWord w}) :
    (christoffelToOrderedTriple w).1 = christoffelTripleVal w.1 := by rfl

@[simp, grind =]
lemma coe_christoffelToOrderedTriple (w : {w : List Bool // IsChristoffelWord w}) :
    (christoffelToOrderedTriple w).1 = christoffelTripleVal w.1 := by rfl

/-! ### 2. Christoffel–Markoff Tree Bijection, Surjectivity, and Conjecture 1.1 -/

private lemma standard_pair_cases {u v : List Bool}
    (hu : IsChristoffelWord u) (hv : IsChristoffelWord v) (huv : IsChristoffelWord (u ++ v)) :
    (u = [false] ∧ v = [true]) ∨
      (∃ v', IsChristoffelWord v' ∧ IsChristoffelWord (u ++ v') ∧ v = u ++ v') ∨
      (∃ u', IsChristoffelWord u' ∧ IsChristoffelWord (u' ++ v) ∧ u = u' ++ v) := by
  refine standard_pair_induction
    (P := fun u v ↦ (u = [false] ∧ v = [true]) ∨
      (∃ v', IsChristoffelWord v' ∧ IsChristoffelWord (u ++ v') ∧ v = u ++ v') ∨
      (∃ u', IsChristoffelWord u' ∧ IsChristoffelWord (u' ++ v) ∧ u = u' ++ v))
    ?_ ?_ ?_ hu hv huv
  · exact Or.inl ⟨rfl, rfl⟩
  · intro x y _ hy hxy _; exact Or.inr (Or.inl ⟨y, hy, hxy, rfl⟩)
  · intro x y hx _ hxy _; exact Or.inr (Or.inr ⟨x, hx, hxy, rfl⟩)

private lemma mu_12_ge_five_of_proper {w : List Bool} (hw : IsProperChristoffelWord w) :
    5 ≤ mu w 0 1 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_standard_pair_of_proper hw
  exact (mu_standardPair_invariant hu hv (isProperChristoffelWord_iff.mp hw).1).2.2.2.2

private lemma mu_12_ne_of_standardPair {u v : List Bool}
    (hu : IsChristoffelWord u) (hv : IsChristoffelWord v) (huv : IsChristoffelWord (u ++ v)) :
    mu u 0 1 ≠ mu v 0 1 := by
  obtain ⟨_, _, _, hrec, _⟩ := mu_standardPair_invariant hu hv huv
  have ht := (isRecursiveMarkoffTriple_iff.mp hrec).1
  have hns : ¬ TauCeti.IsSingularMarkoffTriple ![mu u 0 1, mu (u ++ v) 0 1, mu v 0 1] := by
    intro hs
    have hle2 : mu (u ++ v) 0 1 ≤ 2 := by simpa using hs.2 1
    omega
  have hinj := TauCeti.injective_of_mem_positiveMarkoffTriples_of_not_isSingular ht hns
  intro heq
  exact absurd (hinj (by simpa using heq) : (0 : Fin 3) = 2) (by decide)

private lemma standard_pair_child_info {u v : List Bool} {a b c : ℤ}
    (hu : IsChristoffelWord u) (hv : IsChristoffelWord v) (huv : IsChristoffelWord (u ++ v))
    (hval : christoffelTripleVal (u ++ v) = (a, b, c)) :
    (u = [false] ∧ v = [true] ∧ b = 2) ∨
      (∃ v', IsChristoffelWord v' ∧ v = u ++ v' ∧ IsProperChristoffelWord v ∧ 5 ≤ b ∧
        mu u 0 1 = a ∧
        christoffelTripleVal v = (min a (3 * a * b - c), max a (3 * a * b - c), b)) ∨
      (∃ u', IsChristoffelWord u' ∧ u = u' ++ v ∧ IsProperChristoffelWord u ∧ 5 ≤ b ∧
        mu v 0 1 = a ∧
        christoffelTripleVal u = (min a (3 * a * b - c), max a (3 * a * b - c), b)) := by
  rw [christoffelTripleVal_append hu hv huv] at hval
  have hmin : min (mu u 0 1) (mu v 0 1) = a := congrArg Prod.fst hval
  have hmax : max (mu u 0 1) (mu v 0 1) = b := congrArg (fun p ↦ p.2.1) hval
  have hmid : mu (u ++ v) 0 1 = c := congrArg (fun p ↦ p.2.2) hval
  rcases standard_pair_cases hu hv huv with
    ⟨rfl, rfl⟩ | ⟨v', hv', huv', rfl⟩ | ⟨u', hu', hu'v, rfl⟩
  · exact Or.inl ⟨rfl, rfl, by rw [← hmax]; simp [mu_cons, mu_nil]⟩
  · right; left
    obtain ⟨_, _, _, hrec', hge5'⟩ := mu_standardPair_invariant hu hv' huv'
    obtain ⟨_, hle_u, _⟩ := isRecursiveMarkoffTriple_iff.mp hrec'
    have hmu_u : mu u 0 1 = a := by rw [← hmin, min_eq_left hle_u]
    have hmu_v : mu (u ++ v') 0 1 = b := by rw [← hmax, max_eq_right hle_u]
    have hc_step : c = 3 * a * b - mu v' 0 1 := by
      rw [← hmid, mu_left_child_01 hu, hmu_u, hmu_v]
    refine ⟨v', hv', rfl, isProperChristoffelWord_of_standardPair hu hv' huv', by omega,
      hmu_u, ?_⟩
    rw [christoffelTripleVal_append hu hv' huv', hmu_u, show mu v' 0 1 = 3 * a * b - c by linarith,
      hmu_v]
  · right; right
    obtain ⟨_, _, _, hrec', hge5'⟩ := mu_standardPair_invariant hu' hv hu'v
    obtain ⟨_, _, hle_v⟩ := isRecursiveMarkoffTriple_iff.mp hrec'
    have hmu_v : mu v 0 1 = a := by rw [← hmin, min_eq_right hle_v]
    have hmu_u : mu (u' ++ v) 0 1 = b := by rw [← hmax, max_eq_left hle_v]
    have hc_step : c = 3 * a * b - mu u' 0 1 := by
      rw [← hmid, mu_right_child_01 hv, hmu_v, hmu_u]; ring
    refine ⟨u', hu', rfl, isProperChristoffelWord_of_standardPair hu' hv hu'v, by omega,
      hmu_v, ?_⟩
    rw [christoffelTripleVal_append hu' hv hu'v, show mu u' 0 1 = 3 * a * b - c by linarith,
      hmu_v, hmu_u, min_comm, max_comm]

private lemma christoffelTripleVal_inj_proper :
    ∀ (n : ℕ) {w₁ w₂ : List Bool}, w₁.length = n →
      IsProperChristoffelWord w₁ → IsProperChristoffelWord w₂ →
      christoffelTripleVal w₁ = christoffelTripleVal w₂ → w₁ = w₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w₁ w₂ hn hw₁ hw₂ heq
    obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := exists_standard_pair_of_proper hw₁
    obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := exists_standard_pair_of_proper hw₂
    set a := (christoffelTripleVal (u₁ ++ v₁)).1
    set b := (christoffelTripleVal (u₁ ++ v₁)).2.1
    set c := (christoffelTripleVal (u₁ ++ v₁)).2.2
    have hval₁ : christoffelTripleVal (u₁ ++ v₁) = (a, b, c) := rfl
    have hval₂ : christoffelTripleVal (u₂ ++ v₂) = (a, b, c) := heq.symm
    rcases standard_pair_child_info hu₁ hv₁ (isProperChristoffelWord_iff.mp hw₁).1 hval₁ with
      ⟨rfl, rfl, hb2⟩ |
      ⟨v₁', hv₁', hv₁_eq, hp_v₁, hb5, hmu_u₁, hpar_v₁⟩ |
      ⟨u₁', hu₁', hu₁_eq, hp_u₁, hb5, hmu_v₁, hpar_u₁⟩
    · rcases standard_pair_child_info hu₂ hv₂ (isProperChristoffelWord_iff.mp hw₂).1 hval₂ with
        ⟨rfl, rfl, _⟩ | ⟨_, _, _, _, hb5', _, _⟩ | ⟨_, _, _, _, hb5', _, _⟩
      · rfl
      · omega
      · omega
    · have hlen_v₁ : v₁.length < n := by
        have := length_pos_of_isChristoffelWord hu₁; simp at hn; omega
      rcases standard_pair_child_info hu₂ hv₂ (isProperChristoffelWord_iff.mp hw₂).1 hval₂ with
        ⟨_, _, hb2⟩ |
        ⟨v₂', hv₂', hv₂_eq, hp_v₂, _, _, hpar_v₂⟩ |
        ⟨u₂', hu₂', hu₂_eq, hp_u₂, _, hmu_v₂, hpar_u₂⟩
      · omega
      · have hv_eq : v₁ = v₂ := ih v₁.length hlen_v₁ rfl hp_v₁ hp_v₂ (hpar_v₁.trans hpar_v₂.symm)
        have hu_eq : u₁ = u₂ := (standard_pair_unique hu₁ hv₁' hu₂ hv₂' (hv₁_eq ▸ hv₁)
          (hv₁_eq.symm.trans (hv_eq.trans hv₂_eq))).1
        rw [hu_eq, hv_eq]
      · have hp_eq : v₁ = u₂ := ih v₁.length hlen_v₁ rfl hp_v₁ hp_u₂ (hpar_v₁.trans hpar_u₂.symm)
        have hv'_eq : v₁' = v₂ := (standard_pair_unique hu₁ hv₁' hu₂' hv₂ (hv₁_eq ▸ hv₁)
          (hv₁_eq.symm.trans (hp_eq.trans hu₂_eq))).2
        exfalso
        apply mu_12_ne_of_standardPair hu₁ hv₁' (hv₁_eq ▸ hv₁)
        rw [hmu_u₁, hv'_eq, hmu_v₂]
    · have hlen_u₁ : u₁.length < n := by
        have := length_pos_of_isChristoffelWord hv₁; simp at hn; omega
      rcases standard_pair_child_info hu₂ hv₂ (isProperChristoffelWord_iff.mp hw₂).1 hval₂ with
        ⟨_, _, hb2⟩ |
        ⟨v₂', hv₂', hv₂_eq, hp_v₂, _, hmu_u₂, hpar_v₂⟩ |
        ⟨u₂', hu₂', hu₂_eq, hp_u₂, _, _, hpar_u₂⟩
      · omega
      · have hp_eq : u₁ = v₂ := ih u₁.length hlen_u₁ rfl hp_u₁ hp_v₂ (hpar_u₁.trans hpar_v₂.symm)
        have hu'_eq : u₁' = u₂ := (standard_pair_unique hu₁' hv₁ hu₂ hv₂' (hu₁_eq ▸ hu₁)
          (hu₁_eq.symm.trans (hp_eq.trans hv₂_eq))).1
        exfalso
        apply mu_12_ne_of_standardPair hu₁' hv₁ (hu₁_eq ▸ hu₁)
        rw [hu'_eq, hmu_u₂, hmu_v₁]
      · have hu_eq : u₁ = u₂ := ih u₁.length hlen_u₁ rfl hp_u₁ hp_u₂ (hpar_u₁.trans hpar_u₂.symm)
        have hv_eq : v₁ = v₂ := (standard_pair_unique hu₁' hv₁ hu₂' hv₂ (hu₁_eq ▸ hu₁)
          (hu₁_eq.symm.trans (hu_eq.trans hu₂_eq))).2
        rw [hu_eq, hv_eq]

private lemma christoffelTripleVal_surj_gt_two :
    ∀ (n : ℕ) (a b c : ℤ), c.toNat = n →
      0 < a → a ≤ b → b ≤ c → 2 < c → a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c →
      ∃ w, IsProperChristoffelWord w ∧ christoffelTripleVal w = (a, b, c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c hn ha hab hbc hc2 heq
    have ht : (![a, b, c] : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples :=
      mem_positiveMarkoffTriples_mk ha (ha.trans_le hab) (ha.trans_le (hab.trans hbc)) heq
    have hns : ¬ TauCeti.IsSingularMarkoffTriple ![a, b, c] := fun hs ↦ by
      have hle2 : c ≤ 2 := by simpa using hs.2 2
      omega
    have hinj := TauCeti.injective_of_mem_positiveMarkoffTriples_of_not_isSingular ht hns
    have hab_lt : a < b := hab.lt_of_ne fun h ↦
      absurd (hinj (by simpa using h) : (0 : Fin 3) = 1) (by decide)
    have hbc_lt : b < c := hbc.lt_of_ne fun h ↦
      absurd (hinj (by simpa using h) : (1 : Fin 3) = 2) (by decide)
    by_cases hb2 : b ≤ 2
    · have ha1 : a = 1 := by omega
      have hb_eq2 : b = 2 := by omega
      subst ha1 hb_eq2
      have hfac : (c - 1) * (c - 5) = 0 := by linear_combination heq
      have hc5 : c = 5 := by rcases mul_eq_zero.mp hfac with h1 | h5 <;> omega
      subst hc5
      exact ⟨[false, true], isProperChristoffelWord_iff.mpr ⟨.zero_one, by decide, by decide⟩,
        by simpa [mu_cons, mu_nil] using christoffelTripleVal_append .zero .one .zero_one⟩
    · set d := 3 * a * b - c
      have hd_pos := TauCeti.three_mul_mul_sub_pos_of_markoff heq (ha.trans_le (hab.trans hbc))
      have hd_le := TauCeti.three_mul_mul_sub_le_of_markoff heq ha hab hbc (by omega)
      have heq_par : (min a d) ^ 2 + (max a d) ^ 2 + b ^ 2 = 3 * (min a d) * (max a d) * b := by
        rcases le_total a d with had | hda
        · rw [min_eq_left had, max_eq_right had]; dsimp only [d]; linear_combination heq
        · rw [min_eq_right hda, max_eq_left hda]; dsimp only [d]; linear_combination heq
      obtain ⟨w₀, hw₀, hval₀⟩ := ih b.toNat (by omega) (min a d) (max a d) b rfl
        (lt_min ha hd_pos) min_le_max (max_le hab hd_le) (by omega) heq_par
      obtain ⟨u₀, v₀, hu₀, hv₀, rfl⟩ := exists_standard_pair_of_proper hw₀
      rw [christoffelTripleVal_append hu₀ hv₀ (isProperChristoffelWord_iff.mp hw₀).1] at hval₀
      have hmin : min (mu u₀ 0 1) (mu v₀ 0 1) = min a d := congrArg Prod.fst hval₀
      have hmax : max (mu u₀ 0 1) (mu v₀ 0 1) = max a d := congrArg (fun p ↦ p.2.1) hval₀
      have hmid : mu (u₀ ++ v₀) 0 1 = b := congrArg (fun p ↦ p.2.2) hval₀
      have hpair : (mu u₀ 0 1 = a ∧ mu v₀ 0 1 = d) ∨ (mu u₀ 0 1 = d ∧ mu v₀ 0 1 = a) := by
        rcases le_total (mu u₀ 0 1) (mu v₀ 0 1) with h1 | h1 <;> rcases le_total a d with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2] at hmin
          rw [max_eq_right h1, max_eq_right h2] at hmax; exact Or.inl ⟨hmin, hmax⟩
        · rw [min_eq_left h1, min_eq_right h2] at hmin
          rw [max_eq_right h1, max_eq_left h2] at hmax; exact Or.inr ⟨hmin, hmax⟩
        · rw [min_eq_right h1, min_eq_left h2] at hmin
          rw [max_eq_left h1, max_eq_right h2] at hmax; exact Or.inr ⟨hmax, hmin⟩
        · rw [min_eq_right h1, min_eq_right h2] at hmin
          rw [max_eq_left h1, max_eq_left h2] at hmax; exact Or.inl ⟨hmax, hmin⟩
      rcases hpair with ⟨hmu_u, hmu_v⟩ | ⟨hmu_u, hmu_v⟩
      · have hw₀c : IsChristoffelWord (u₀ ++ v₀) := (isProperChristoffelWord_iff.mp hw₀).1
        have hchild : IsChristoffelWord (u₀ ++ (u₀ ++ v₀)) := by
          rw [← List.append_assoc]; exact .left_child hu₀ hv₀ hw₀c
        refine ⟨u₀ ++ (u₀ ++ v₀), isProperChristoffelWord_of_standardPair hu₀ hw₀c hchild, ?_⟩
        rw [christoffelTripleVal_append hu₀ hw₀c hchild, mu_left_child_01 hu₀, hmu_u, hmid,
          hmu_v, min_eq_left hab, max_eq_right hab]
        exact Prod.ext rfl (Prod.ext rfl (by dsimp only [d]; ring))
      · have hw₀c : IsChristoffelWord (u₀ ++ v₀) := (isProperChristoffelWord_iff.mp hw₀).1
        have hchild : IsChristoffelWord ((u₀ ++ v₀) ++ v₀) := .right_child hu₀ hv₀ hw₀c
        refine ⟨(u₀ ++ v₀) ++ v₀, isProperChristoffelWord_of_standardPair hw₀c hv₀ hchild, ?_⟩
        rw [christoffelTripleVal_append hw₀c hv₀ hchild, mu_right_child_01 hv₀, hmu_u, hmid,
          hmu_v, min_eq_right hab, max_eq_left hab]
        exact Prod.ext rfl (Prod.ext rfl (by dsimp only [d]; ring))

/-- **Christoffel–Markoff tree bijection**: `christoffelToOrderedTriple` is a bijection between the
set of all Christoffel words and the set of all ordered positive Markoff triples
`0 < a ≤ b ≤ c` solving `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem christoffelToOrderedTriple_bijective :
    Function.Bijective christoffelToOrderedTriple := by
  constructor
  · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hval : christoffelTripleVal w₁ = christoffelTripleVal w₂ := congrArg Subtype.val heq
    have hc : mu w₁ 0 1 = mu w₂ 0 1 := by
      simpa [christoffelTripleVal_snd_snd] using congrArg (fun p ↦ p.2.2) hval
    by_cases h10 : w₁ = [false]
    · subst h10; by_cases h20 : w₂ = [false]
      · exact Subtype.ext h20.symm
      · by_cases h21 : w₂ = [true]
        · subst h21; simp [mu_cons, mu_nil] at hc
        · have := mu_12_ge_five_of_proper (isProperChristoffelWord_iff.mpr ⟨hw₂, h20, h21⟩)
          simp [mu_cons, mu_nil] at hc; omega
    · by_cases h11 : w₁ = [true]
      · subst h11; by_cases h21 : w₂ = [true]
        · exact Subtype.ext h21.symm
        · by_cases h20 : w₂ = [false]
          · subst h20; simp [mu_cons, mu_nil] at hc
          · have := mu_12_ge_five_of_proper (isProperChristoffelWord_iff.mpr ⟨hw₂, h20, h21⟩)
            simp [mu_cons, mu_nil] at hc; omega
      · have hp1 : IsProperChristoffelWord w₁ := isProperChristoffelWord_iff.mpr ⟨hw₁, h10, h11⟩
        have hge5_1 := mu_12_ge_five_of_proper hp1
        have h20 : w₂ ≠ [false] := by rintro rfl; simp [mu_cons, mu_nil] at hc; omega
        have h21 : w₂ ≠ [true] := by rintro rfl; simp [mu_cons, mu_nil] at hc; omega
        exact Subtype.ext (christoffelTripleVal_inj_proper w₁.length rfl hp1
          (isProperChristoffelWord_iff.mpr ⟨hw₂, h20, h21⟩) hval)
  · rintro ⟨⟨a, b, c⟩, ha, hab, hbc, heq⟩
    dsimp only at ha hab hbc heq
    by_cases hc2 : c ≤ 2
    · have ht := mem_positiveMarkoffTriples_mk ha (ha.trans_le hab) (ha.trans_le (hab.trans hbc))
        heq
      have hall : ∀ i : Fin 3, (![a, b, c] : Fin 3 → ℤ) i ≤ 2 := fun i ↦ by
        fin_cases i <;> simp <;> omega
      rcases (TauCeti.forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples ht).mp hall with
        h1 | h211 | h121 | h112
      · obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 :=
          ⟨congrFun h1 0, congrFun h1 1, congrFun h1 2⟩
        exact ⟨⟨[false], .zero⟩, Subtype.ext christoffelTripleVal_false⟩
      · have : a = 2 := congrFun h211 0; have : b = 1 := congrFun h211 1; omega
      · have : b = 2 := congrFun h121 1; have : c = 1 := congrFun h121 2; omega
      · obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 2 :=
          ⟨congrFun h112 0, congrFun h112 1, congrFun h112 2⟩
        exact ⟨⟨[true], .one⟩, Subtype.ext christoffelTripleVal_true⟩
    · obtain ⟨w, hw, hval⟩ := christoffelTripleVal_surj_gt_two c.toNat a b c rfl
        ha hab hbc (by omega) heq
      exact ⟨⟨w, (isProperChristoffelWord_iff.mp hw).1⟩, Subtype.ext hval⟩

/-- For every Christoffel word `w`, the upper-right entry `mu w 0 1` is a Markoff number. -/
theorem isMarkoffNumber_mu_12 {w : List Bool} (hw : IsChristoffelWord w) :
    TauCeti.IsMarkoffNumber (mu w 0 1) := by
  set t := christoffelToOrderedTriple ⟨w, hw⟩
  obtain ⟨ha, hab, hbc, heq⟩ := t.2
  have hc : t.1.2.2 = mu w 0 1 := by simp [t]
  rw [← hc]
  have ht := mem_positiveMarkoffTriples_mk ha (ha.trans_le hab) (ha.trans_le (hab.trans hbc)) heq
  exact TauCeti.isMarkoffNumber_of_mem_positiveMarkoffTriples ht 2

/-- An integer `m` is a Markoff number iff `m = mu w 0 1` for some Christoffel word `w`. -/
theorem isMarkoffNumber_iff_exists_christoffelWord {m : ℤ} :
    TauCeti.IsMarkoffNumber m ↔ ∃ w, IsChristoffelWord w ∧ mu w 0 1 = m := by
  constructor
  · intro hm
    obtain ⟨a, b, ha, hab, hbm, heq⟩ := hm.exists_ordered_triple
    obtain ⟨⟨w, hw⟩, hval⟩ := christoffelToOrderedTriple_bijective.2 ⟨(a, b, m), ha, hab, hbm, heq⟩
    exact ⟨w, hw, by simpa using congrArg (fun t ↦ t.1.2.2) hval⟩
  · rintro ⟨w, hw, rfl⟩; exact isMarkoffNumber_mu_12 hw

/-- **Markoff Injectivity Conjecture**: the map `w ↦ mu w 0 1` is injective on the set of
Christoffel words. -/
def MarkoffInjectivityConjecture : Prop :=
  Set.InjOn (fun w ↦ mu w 0 1) {w | IsChristoffelWord w}

lemma markoffInjectivityConjecture_def :
    MarkoffInjectivityConjecture = Set.InjOn (fun w ↦ mu w 0 1) {w | IsChristoffelWord w} := by rfl

@[simp, grind =] theorem markoffInjectivityConjecture_iff :
    MarkoffInjectivityConjecture ↔ Set.InjOn (fun w ↦ mu w 0 1) {w | IsChristoffelWord w} := by rfl

/-- The Markoff Injectivity Conjecture on Christoffel words is equivalent to Frobenius's Markoff
Uniqueness Conjecture (`TauCeti.MarkoffUniquenessConjecture`). -/
theorem markoffInjectivityConjecture_iff_markoffUniquenessConjecture :
    MarkoffInjectivityConjecture ↔ TauCeti.MarkoffUniquenessConjecture := by
  rw [markoffInjectivityConjecture_iff, TauCeti.markoffUniquenessConjecture_iff_ordered]
  constructor
  · intro hinj a₁ b₁ a₂ b₂ q ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂
    obtain ⟨⟨w₁, hw₁⟩, hv₁⟩ := christoffelToOrderedTriple_bijective.2
      ⟨(a₁, b₁, q), ha₁, hab₁, hbq₁, heq₁⟩
    obtain ⟨⟨w₂, hw₂⟩, hv₂⟩ := christoffelToOrderedTriple_bijective.2
      ⟨(a₂, b₂, q), ha₂, hab₂, hbq₂, heq₂⟩
    have hmu₁ : mu w₁ 0 1 = q := by simpa using congrArg (fun t ↦ t.1.2.2) hv₁
    have hmu₂ : mu w₂ 0 1 = q := by simpa using congrArg (fun t ↦ t.1.2.2) hv₂
    have hsub : (⟨w₁, hw₁⟩ : {w // IsChristoffelWord w}) = ⟨w₂, hw₂⟩ :=
      Subtype.ext (hinj hw₁ hw₂ (hmu₁.trans hmu₂.symm))
    have ht_eq : (a₁, b₁, q) = (a₂, b₂, q) :=
      congrArg Subtype.val (hv₁.symm.trans ((congrArg christoffelToOrderedTriple hsub).trans hv₂))
    exact ⟨congrArg Prod.fst ht_eq, congrArg (fun p ↦ p.2.1) ht_eq⟩
  · intro hord w₁ hw₁ w₂ hw₂ hmu
    set t₁ := christoffelToOrderedTriple ⟨w₁, hw₁⟩
    set t₂ := christoffelToOrderedTriple ⟨w₂, hw₂⟩
    have hq₁ : t₁.1.2.2 = mu w₁ 0 1 := by simp [t₁]
    have hq₂ : t₂.1.2.2 = mu w₂ 0 1 := by simp [t₂]
    have hmu' : mu w₁ 0 1 = mu w₂ 0 1 := hmu
    have hq_eq : t₁.1.2.2 = t₂.1.2.2 := hq₁.trans (hmu'.trans hq₂.symm)
    obtain ⟨ha_eq, hb_eq⟩ := hord t₁.1.1 t₁.1.2.1 t₂.1.1 t₂.1.2.1 t₁.1.2.2
      t₁.2.1 t₁.2.2.1 t₁.2.2.2.1
      t₂.2.1 t₂.2.2.1 (hq_eq ▸ t₂.2.2.2.1)
      t₁.2.2.2.2 (hq_eq ▸ t₂.2.2.2.2)
    have ht_eq : t₁ = t₂ := Subtype.ext (Prod.ext ha_eq (Prod.ext hb_eq hq_eq))
    exact congrArg Subtype.val (christoffelToOrderedTriple_bijective.1 ht_eq)

end Papers.arxiv_2212_09852
