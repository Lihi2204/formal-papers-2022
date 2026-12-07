module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On Power
   Values of Sum of Divisors function in Arithmetic Progressions", arXiv:2201.06939 (v2),
   https://arxiv.org/abs/2201.06939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Group Order Thresholds and Non-Abelian Counterexample for Lemma 2

This module defines the group element-order invariant and cardinality thresholds from
`arXiv:2201.06939v2`, together with a concrete finite non-abelian counterexample to the
unqualified subgroup subsequence statement in Lemma 2, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_06939.maxElementOrder`: maximal element order $\lambda(G)$ of a finite
  group `G`, with basic API lemmas (`maxElementOrder_def`, `orderOf_le_maxElementOrder`,
  `exists_orderOf_eq_maxElementOrder`, `two_le_maxElementOrder`) and comparison with the group
  exponent (`maxElementOrder_eq_exponent`).
- `Papers.arxiv_2201_06939.matomakiSubseqThreshold`: subsequence length threshold $s(G)$
  (`matomakiSubseqThreshold_def`).
- `Papers.arxiv_2201_06939.smoothProductThreshold`: cardinality threshold for extracting a
  $k$-th power subset product of prescribed size modulo $t$ (`smoothProductThreshold_def`).
- `Papers.arxiv_2201_06939.exists_nonabelian_counterexample_lemma2`: concrete finite nontrivial
  non-abelian counterexample to the unqualified group statement of Lemma 2.

## Source correspondence

- `main.tex`, lines 124–128 (`LemmaMatomaki2`, Lemma 2): definitions
  of the maximal element order $\lambda(G)$ (`maxElementOrder`) and subsequence length threshold
  $s(G)$ (`matomakiSubseqThreshold`).
- `main.tex`, line 134 (`NewLemma3`, Lemma 3): threshold expression
  specialized to $(\mathbb{Z}/k\mathbb{Z})^{|S|} \times (\mathbb{Z}/t\mathbb{Z})$
  (`smoothProductThreshold`).

## Remarks

In `arXiv:2201.06939v2` (`main.tex`, lines 126–128, Lemma 2), the subgroup subsequence threshold
is stated for an arbitrary multiplicative group $G$ (citing Lemma 6 of Matomäki, which assumes a
finite abelian group). Without finiteness and nontriviality, $|G|$ or a nontrivial subgroup
$H \leq G$ need not exist, and even for finite nontrivial groups the conclusion does not hold
without commutativity: iterating direct products of $A_4$ with $S_3$ yields
`exists_nonabelian_counterexample_lemma2`, a finite nontrivial group $G$ with $2^{18}$ nonidentity
elements exceeding $s(G)$ in which every nontrivial subgroup $H \leq G$ contains an element not
representable as a sublist product from $A \cap H$. The companion module
`Papers.arxiv_2201_06939.SubgroupSubsequence` establishes the corresponding theorem for finite
nontrivial commutative groups (`[CommGroup G] [Fintype G] [Nontrivial G]`).
-/

public section

namespace Papers.arxiv_2201_06939

open scoped BigOperators ArithmeticFunction.Omega

/-- Maximal element order $\lambda(G) = \sup_{g \in G} \mathrm{ord}(g)$ of a finite group `G`. -/
noncomputable def maxElementOrder (G : Type*) [Group G] [Fintype G] : ℕ :=
  Finset.univ.sup (orderOf : G → ℕ)

/-- Unfolding equation expressing `maxElementOrder G` as the supremum of `orderOf` over `G`. -/
lemma maxElementOrder_def (G : Type*) [Group G] [Fintype G] :
    maxElementOrder G = Finset.univ.sup (orderOf : G → ℕ) := by rfl

/-- Every element of a finite group `G` has order at most `maxElementOrder G`. -/
@[simp]
lemma orderOf_le_maxElementOrder {G : Type*} [Group G] [Fintype G] (g : G) :
    orderOf g ≤ maxElementOrder G := by
  exact Finset.le_sup (f := (orderOf : G → ℕ)) (Finset.mem_univ g)

/-- Every finite group `G` contains an element whose order attains `maxElementOrder G`. -/
lemma exists_orderOf_eq_maxElementOrder (G : Type*) [Group G] [Fintype G] :
    ∃ g : G, orderOf g = maxElementOrder G := by
  classical
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (orderOf : G → ℕ)
  exact ⟨g, hg.symm⟩

/-- In a finite nontrivial group `G`, the maximal element order `maxElementOrder G` is at least
`2`. -/
lemma two_le_maxElementOrder (G : Type*) [Group G] [Fintype G] [Nontrivial G] :
    2 ≤ maxElementOrder G := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg
  have hpos : 0 < orderOf g := orderOf_pos g
  exact le_trans (by omega) (orderOf_le_maxElementOrder g)

/-- For a finite commutative group `G`, the maximal element order `maxElementOrder G` equals the
group exponent `Monoid.exponent G`. -/
lemma maxElementOrder_eq_exponent (G : Type*) [CommGroup G] [Fintype G] :
    maxElementOrder G = Monoid.exponent G := by
  classical
  apply le_antisymm
  · rw [maxElementOrder_def]
    exact Finset.sup_le fun g _ => Nat.le_of_dvd
      (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite) (Monoid.order_dvd_exponent g)
  · rw [Monoid.exponent_eq_max'_orderOf]
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp
      (Finset.max'_mem ((@Finset.univ G _).image (orderOf : G → ℕ)) ⟨1, by simp⟩)
    rw [← hg]; exact orderOf_le_maxElementOrder g

/-- Subsequence length threshold
$s(G) = \lceil 5 \lambda(G)^2 \Omega(|G|) \log(3 \lambda(G) \Omega(|G|)) \rceil$ for a finite
group `G`, where $\lambda(G)$ is `maxElementOrder G` and $\Omega(|G|)$ counts prime factors of
$|G|$ with multiplicity. -/
noncomputable def matomakiSubseqThreshold (G : Type*) [Group G] [Fintype G] : ℕ :=
  ⌈(5 : ℝ) * (maxElementOrder G : ℝ) ^ 2 *
    (ArithmeticFunction.cardFactors (Fintype.card G) : ℝ) *
    Real.log (3 * (maxElementOrder G : ℝ) *
      (ArithmeticFunction.cardFactors (Fintype.card G) : ℝ))⌉₊

/-- Unfolding formula for `matomakiSubseqThreshold G`. -/
lemma matomakiSubseqThreshold_def (G : Type*) [Group G] [Fintype G] :
    matomakiSubseqThreshold G =
      ⌈(5 : ℝ) * (maxElementOrder G : ℝ) ^ 2 *
        (ArithmeticFunction.cardFactors (Fintype.card G) : ℝ) *
        Real.log (3 * (maxElementOrder G : ℝ) *
          (ArithmeticFunction.cardFactors (Fintype.card G) : ℝ))⌉₊ := by rfl

/-- Cardinality threshold
$\lceil 5 k^2 t^2 (s \Omega(k) + \Omega(t)) \log(3 k t (s \Omega(k) + \Omega(t))) \rceil$ for
extracting a nonempty subset of an $S$-smooth finite set (with $|S| = s$) whose product is a $k$-th
power and whose cardinality is congruent to $1$ modulo $t$. -/
noncomputable def smoothProductThreshold (k t sCard : ℕ) : ℕ :=
  ⌈(5 : ℝ) * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 *
    ((sCard * ArithmeticFunction.cardFactors k + ArithmeticFunction.cardFactors t : ℕ) : ℝ) *
    Real.log (3 * (k : ℝ) * (t : ℝ) *
      ((sCard * ArithmeticFunction.cardFactors k +
        ArithmeticFunction.cardFactors t : ℕ) : ℝ))⌉₊

/-- Unfolding formula for `smoothProductThreshold k t sCard`. -/
lemma smoothProductThreshold_def (k t sCard : ℕ) :
    smoothProductThreshold k t sCard =
      ⌈(5 : ℝ) * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 *
        ((sCard * ArithmeticFunction.cardFactors k +
          ArithmeticFunction.cardFactors t : ℕ) : ℝ) *
        Real.log (3 * (k : ℝ) * (t : ℝ) *
          ((sCard * ArithmeticFunction.cardFactors k +
            ArithmeticFunction.cardFactors t : ℕ) : ℝ))⌉₊ := by rfl

/-! ### Non-abelian Counterexample to Unqualified Lemma 2 -/

private def BadSeq {G : Type*} [Group G] (A : List G) : Prop :=
  (∀ g ∈ A, g ≠ 1) ∧ ∀ H : Subgroup G, H ≠ ⊥ →
    ∃ h ∈ H, ∀ L : List G, L.Sublist A → (∀ x ∈ L, x ∈ H) → L.prod ≠ h

private def g0C1 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def g0C2 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma g0_badSeq : BadSeq [g0C1, g0C2] := by
  have hdec : ∀ {a b : alternatingGroup (Fin 4)}, (a : Equiv.Perm (Fin 4)) ≠ b → a ≠ b :=
    fun hne h => hne (congrArg Subtype.val h)
  refine ⟨fun g hg => ?_, fun H hH => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact hdec (by decide)
  · by_cases h1 : g0C1 ∈ H
    · refine ⟨g0C1 ^ 2, H.pow_mem h1 2, fun L hL _ => ?_⟩
      rcases List.sublist_cons_iff.mp hL with hL | ⟨_, rfl, hL'⟩
      · rcases List.sublist_cons_iff.mp hL with hL | ⟨_, rfl, hL'⟩ <;>
          [rw [List.sublist_nil.mp hL]; rw [List.sublist_nil.mp hL']] <;> exact hdec (by decide)
      · rcases List.sublist_cons_iff.mp hL' with hL' | ⟨_, rfl, hL''⟩ <;>
          [rw [List.sublist_nil.mp hL']; rw [List.sublist_nil.mp hL'']] <;> exact hdec (by decide)
    · by_cases h2 : g0C2 ∈ H
      · refine ⟨g0C2 ^ 2, H.pow_mem h2 2, fun L hL hLH => ?_⟩
        have hsub : L.Sublist [g0C2] := by
          rcases List.sublist_cons_iff.mp hL with hL | ⟨_, rfl, _⟩
          · exact hL
          · exact False.elim (h1 (hLH g0C1 List.mem_cons_self))
        rcases List.sublist_cons_iff.mp hsub with hsub | ⟨_, rfl, hsub'⟩ <;>
          [rw [List.sublist_nil.mp hsub]; rw [List.sublist_nil.mp hsub']] <;> exact hdec (by decide)
      · obtain ⟨h, hh, hhne⟩ : ∃ h ∈ H, h ≠ 1 := by
          by_contra hcon; push Not at hcon; exact hH (eq_bot_iff.mpr hcon)
        refine ⟨h, hh, fun L hL hLH => ?_⟩
        have hnil : L = [] := by
          by_contra hne; obtain ⟨x, hxL⟩ := List.exists_mem_of_ne_nil L hne
          have hxA := hL.subset hxL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxA
          rcases hxA with rfl | rfl <;> [exact h1 (hLH _ hxL); exact h2 (hLH _ hxL)]
        subst hnil; simpa using hhne.symm

private def s3Swap1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s3Swap2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private lemma s3_pow_mem (k : ℕ) (s : Equiv.Perm (Fin 3)) (hs : s ^ 2 = 1) :
    s ^ k = 1 ∨ s ^ k = s := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [← two_mul, pow_mul, hs, one_pow]
  · right; rw [pow_add, pow_one, pow_mul, hs, one_pow, one_mul]

private lemma s3_prod_ne (a b : ℕ) : s3Swap1 ^ a * s3Swap2 ^ b ≠ s3Swap2 * s3Swap1 := by
  rcases s3_pow_mem a s3Swap1 (by decide) with ha | ha <;>
    rcases s3_pow_mem b s3Swap2 (by decide) with hb | hb <;> rw [ha, hb] <;> decide

private lemma step_badSeq {G : Type*} [Group G] {A : List G} (hA : BadSeq A) :
    BadSeq (A.map (fun g => (g, s3Swap1)) ++ A.map (fun g => (g, s3Swap2))) := by
  refine ⟨fun x hx => ?_, fun H hH => ?_⟩
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ <;> exact fun h1 => hA.1 g hg (congrArg Prod.fst h1)
  · let Q := H.map (MonoidHom.snd G (Equiv.Perm (Fin 3)))
    by_cases h21 : s3Swap2 * s3Swap1 ∈ Q
    · obtain ⟨h, hh, hh2⟩ := Subgroup.mem_map.mp h21; change h.2 = s3Swap2 * s3Swap1 at hh2
      refine ⟨h, hh, fun L hL _ hprod => ?_⟩
      rcases List.sublist_append_iff.mp hL with ⟨L₁, L₂, rfl, hL₁, hL₂⟩
      obtain ⟨A₁, _, rfl⟩ := List.sublist_map_iff.mp hL₁
      obtain ⟨A₂, _, rfl⟩ := List.sublist_map_iff.mp hL₂
      have hf1 : ∀ (B : List G) (t : Equiv.Perm (Fin 3)),
          (B.map (fun g => (g, t))).prod.2 = t ^ B.length := fun B t => by
        induction B with | nil => simp | cons b bs ih => simp [ih, pow_succ']
      have hcontra := congrArg Prod.snd hprod
      rw [List.prod_append, Prod.snd_mul, hf1, hf1, hh2] at hcontra
      exact s3_prod_ne A₁.length A₂.length hcontra
    · have hnot : ¬ (s3Swap1 ∈ Q ∧ s3Swap2 ∈ Q) := fun ⟨hs1, hs2⟩ => h21 (Q.mul_mem hs2 hs1)
      have one_branch : ∀ (sKeep : Equiv.Perm (Fin 3)),
          (∀ L : List (G × Equiv.Perm (Fin 3)),
            L.Sublist (A.map (fun g => (g, s3Swap1)) ++ A.map (fun g => (g, s3Swap2))) →
            (∀ x ∈ L, x ∈ H) → L.Sublist (A.map (fun g => (g, sKeep)))) →
          ∃ h ∈ H, ∀ L : List (G × Equiv.Perm (Fin 3)),
            L.Sublist (A.map (fun g => (g, s3Swap1)) ++ A.map (fun g => (g, s3Swap2))) →
            (∀ x ∈ L, x ∈ H) → L.prod ≠ h := fun sKeep hrestrict => by
        let K := H.map (MonoidHom.fst G (Equiv.Perm (Fin 3)))
        by_cases hK : K = ⊥
        · obtain ⟨h, hh, hhne⟩ : ∃ h ∈ H, h ≠ 1 := by
            by_contra hcon; push Not at hcon; exact hH (eq_bot_iff.mpr hcon)
          refine ⟨h, hh, fun L hL hLH => ?_⟩
          have hnil : L = [] := by
            by_contra hne; obtain ⟨x, hxL⟩ := List.exists_mem_of_ne_nil L hne
            have hx1 : x.1 = 1 := by
              have : x.1 ∈ K := Subgroup.mem_map.mpr ⟨x, hLH x hxL, rfl⟩
              rwa [hK, Subgroup.mem_bot] at this
            rcases List.mem_map.mp ((hrestrict L hL hLH).subset hxL) with ⟨g, hg, rfl⟩
            exact hA.1 g hg hx1
          subst hnil; simpa using hhne.symm
        · obtain ⟨k, hkK, hk_bad⟩ := hA.2 K hK
          obtain ⟨h, hh, hh1⟩ := Subgroup.mem_map.mp hkK; change h.1 = k at hh1
          refine ⟨h, hh, fun L hL hLH hprod => ?_⟩
          obtain ⟨L₀, hL₀, rfl⟩ := List.sublist_map_iff.mp (hrestrict L hL hLH)
          have hL₀K : ∀ y ∈ L₀, y ∈ K := fun y hy => Subgroup.mem_map.mpr
            ⟨(y, sKeep), hLH (y, sKeep) (List.mem_map_of_mem (f := fun g => (g, sKeep)) hy), rfl⟩
          have hprodfst : ∀ xs : List G, (xs.map (fun g => (g, sKeep))).prod.1 = xs.prod :=
            fun xs => by induction xs with | nil => simp | cons _ _ ih => simp [ih]
          have h1 := congrArg Prod.fst hprod; rw [hh1, hprodfst L₀] at h1
          exact hk_bad L₀ hL₀ hL₀K h1
      rcases not_and_or.mp hnot with hs1 | hs2
      · refine one_branch s3Swap2 fun L hL hLH => ?_
        rcases List.sublist_append_iff.mp hL with ⟨L₁, L₂, rfl, hL₁, hL₂⟩
        have hL₁_nil : L₁ = [] := by
          by_contra hne; obtain ⟨x, hxL₁⟩ := List.exists_mem_of_ne_nil L₁ hne
          rcases List.mem_map.mp (hL₁.subset hxL₁) with ⟨g, _, rfl⟩
          exact hs1 (Subgroup.mem_map.mpr ⟨(g, s3Swap1), hLH _ (List.mem_append_left _ hxL₁), rfl⟩)
        subst hL₁_nil; simpa using hL₂
      · refine one_branch s3Swap1 fun L hL hLH => ?_
        rcases List.sublist_append_iff.mp hL with ⟨L₁, L₂, rfl, hL₁, hL₂⟩
        have hL₂_nil : L₂ = [] := by
          by_contra hne; obtain ⟨x, hxL₂⟩ := List.exists_mem_of_ne_nil L₂ hne
          rcases List.mem_map.mp (hL₂.subset hxL₂) with ⟨g, _, rfl⟩
          exact hs2 (Subgroup.mem_map.mpr ⟨(g, s3Swap2), hLH _ (List.mem_append_right _ hxL₂), rfl⟩)
        subst hL₂_nil; simpa using hL₁

private lemma exists_bad_iter (n : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G) (A : List G),
      BadSeq A ∧ A.length = 2 ^ (n + 1) ∧ Fintype.card G = 12 * 6 ^ n ∧
      (∀ x : G, x ^ 12 = 1) := by
  induction n with
  | zero =>
    have hcard : Fintype.card (alternatingGroup (Fin 4)) = 12 * 6 ^ 0 := by
      rw [card_alternatingGroup, Fintype.card_fin]; norm_num
    have hnt : Nontrivial (alternatingGroup (Fin 4)) := ⟨⟨g0C1, 1, fun h => by
      have hv : (g0C1 : Equiv.Perm (Fin 4)) = 1 := congrArg Subtype.val h; revert hv; decide⟩⟩
    refine ⟨alternatingGroup (Fin 4), inferInstance, inferInstance, hnt,
      [g0C1, g0C2], g0_badSeq, rfl, hcard, fun x => ?_⟩
    exact (by simpa using hcard : Fintype.card (alternatingGroup (Fin 4)) = 12) ▸
      pow_card_eq_one (x := x)
  | succ n ih =>
    rcases ih with ⟨G, _, _, _, A, hbad, hlen, hcard, hpow⟩
    refine ⟨G × Equiv.Perm (Fin 3), inferInstance, inferInstance, inferInstance,
      A.map (fun g => (g, s3Swap1)) ++ A.map (fun g => (g, s3Swap2)),
      step_badSeq hbad, ?_, ?_, fun x => ?_⟩
    · rw [List.length_append, List.length_map, List.length_map, hlen]; ring
    · rw [Fintype.card_prod, hcard, Fintype.card_perm, Fintype.card_fin]; norm_num; ring
    · have hp3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
        rw [Fintype.card_perm, Fintype.card_fin]; norm_num
      have h6 : x.2 ^ 6 = 1 := hp3 ▸ pow_card_eq_one (x := x.2)
      exact Prod.ext (hpow x.1) (by
        change x.2 ^ 12 = 1; rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h6, one_pow])

/-- There exist a finite nontrivial group `G` and a list `A` of nonidentity elements of `G` with
`matomakiSubseqThreshold G ≤ A.length` such that every nontrivial subgroup `H ≤ G` contains an
element not representable as the product of any sublist of `A` whose entries all belong to `H`. -/
theorem exists_nonabelian_counterexample_lemma2 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G) (A : List G),
      (∀ g ∈ A, g ≠ 1) ∧ matomakiSubseqThreshold G ≤ A.length ∧
      ∀ H : Subgroup G, H ≠ ⊥ →
        ∃ h ∈ H, ∀ L : List G, L.Sublist A → (∀ x ∈ L, x ∈ H) → L.prod ≠ h := by
  obtain ⟨G, hG, hF, hN, A, hbad, hlen, hcard, hpow⟩ := exists_bad_iter 17
  refine ⟨G, hG, hF, hN, A, hbad.1, ?_, hbad.2⟩
  have hcf : ArithmeticFunction.cardFactors (Fintype.card G) = 37 := by
    rw [hcard, ArithmeticFunction.cardFactors_mul (by norm_num) (by positivity),
      ArithmeticFunction.cardFactors_pow,
      show ArithmeticFunction.cardFactors 12 = 3 by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
          ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_three],
      show ArithmeticFunction.cardFactors 6 = 2 by
        rw [show (6 : ℕ) = 2 * 3 by norm_num,
          ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]]
  have hlam : maxElementOrder G ≤ 12 := by
    rw [maxElementOrder_def]
    exact Finset.sup_le fun x _ =>
      Nat.le_of_dvd (by norm_num) (orderOf_dvd_iff_pow_eq_one.mpr (hpow x))
  have hlam_r : (maxElementOrder G : ℝ) ≤ 12 := by exact_mod_cast hlam
  have hlam_1 : (1 : ℝ) ≤ (maxElementOrder G : ℝ) := by
    exact_mod_cast le_trans (by norm_num) (two_le_maxElementOrder G)
  have hlog : Real.log (3 * (maxElementOrder G : ℝ) * (37 : ℝ)) ≤ 8 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow8 : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
    rw [← Real.exp_nat_mul, mul_one] at hpow8
    have h1332 : (1332 : ℝ) < Real.exp 8 := by
      linarith [show (1332 : ℝ) < (2.7 : ℝ) ^ 8 by norm_num]
    exact (Real.log_le_log (by positivity) (by linarith)).trans
      ((Real.log_le_log (by norm_num) h1332.le).trans (by rw [Real.log_exp]))
  have hlog_nn : 0 ≤ Real.log (3 * (maxElementOrder G : ℝ) * (37 : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hsq : (maxElementOrder G : ℝ) ^ 2 ≤ 144 := by nlinarith
  have h1 : (5 : ℝ) * (maxElementOrder G : ℝ) ^ 2 * (37 : ℝ) ≤ 26640 := by linarith
  have h2 : (5 : ℝ) * (maxElementOrder G : ℝ) ^ 2 * (37 : ℝ) *
      Real.log (3 * (maxElementOrder G : ℝ) * (37 : ℝ)) ≤ 26640 * 8 := by nlinarith
  rw [matomakiSubseqThreshold_def, hcf, hlen]
  refine Nat.ceil_le.mpr ?_; push_cast; linarith [show (26640 : ℝ) * 8 ≤ (2 : ℝ) ^ 18 by norm_num]

end Papers.arxiv_2201_06939
