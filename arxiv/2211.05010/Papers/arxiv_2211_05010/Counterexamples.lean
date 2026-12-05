module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, Azizul
   Hoque, "On a conjecture of Franu\v si\'c and Jadrijevi\' c: Counter-examples",
   arXiv:2211.05010, https://arxiv.org/abs/2211.05010. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Papers.arxiv_2211_05010.PreliminaryDescent

import Mathlib.Algebra.Ring.ULift
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_05010.BunyakovskyFamilies
import Papers.arxiv_2211_05010.InfiniteQuadruples
import Papers.arxiv_2211_05010.PellNorms
import Papers.arxiv_2211_05010.PrimeRepresentation
import Papers.arxiv_2211_05010.SquareDifferences

/-!
# Counterexamples to the Franušić–Jadrijević Conjecture in $\mathbb{Z}[\sqrt{d}]$

This module assembles the Section 5 counterexample theorems of Chakraborty, Gupta, and Hoque,
*On a conjecture of Franušić and Jadrijević: Counter-examples* (`arXiv:2211.05010`), under
standard Lean axioms.

For every squarefree integer $d \equiv 2 \pmod{4}$ such that $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$ admit integer solutions, we combine the ray-class / Chebotarev prime
representation of primes $p \equiv 3 \pmod{4}$ as $(2 m + 1)^2 - d (2 k + 1)^2 = p$, the
nonexistence of norm-$\pm 2$ elements in $\mathbb{Z}[\sqrt{d}]$, the resulting obstruction to
writing $(4 m + 2) + (4 k + 2)\sqrt{d}$ as a difference of two squares, and the infinitude of
$D(n)$-quadruples for $n = (4 m + 2) + (4 k + 2)\sqrt{d}$ to prove that infinitely many nonzero
$n \in \mathbb{Z}[\sqrt{d}]$ admit infinitely many $D(n)$-quadruples while failing to be a
difference of two squares. Consequently:

1. $\mathbb{Z}[\sqrt{d}]$ fails `Ring.HasFranusicJadrijevicProperty`, including the five concrete
   rings $\mathbb{Z}[\sqrt{10}]$, $\mathbb{Z}[\sqrt{58}]$, $\mathbb{Z}[\sqrt{106}]$,
   $\mathbb{Z}[\sqrt{202}]$, and $\mathbb{Z}[\sqrt{298}]$ of Table 1;
2. `FranusicJadrijevicConjecture` is false in every type universe;
3. assuming `Polynomial.BunyakovskyConjecture`, infinitely many positive squarefree integers
   $d \equiv 2 \pmod{4}$ yield quadratic rings $\mathbb{Z}[\sqrt{d}]$ failing
   `Ring.HasFranusicJadrijevicProperty`.

## Main declarations

* `Papers.arxiv_2211_05010.infinite_not_isDiffOfSquares_four_add_two`: infinitely many pairs
  $(m, k) \in \mathbb{Z}^2$ for which $(4 m + 2) + (4 k + 2)\sqrt{d}$ is not a difference of two
  squares in $\mathbb{Z}[\sqrt{d}]$.
* `Papers.arxiv_2211_05010.infinite_quadruples_and_not_isDiffOfSquares`: infinitely many nonzero
  $n \in \mathbb{Z}[\sqrt{d}]$ admit infinitely many $D(n)$-quadruples yet are not differences of
  two squares.
* `Papers.arxiv_2211_05010.not_hasFranusicJadrijevicProperty_zsqrtd`: refutation of
  `Ring.HasFranusicJadrijevicProperty (ℤ√d)` whenever $d \equiv 2 \pmod{4}$ is squarefree and
  $x^2 - d y^2 = -1$, $x^2 - d y^2 = 6$ are solvable.
* `Papers.arxiv_2211_05010.not_hasFranusicJadrijevicProperty_zsqrtd_10`,
  `Papers.arxiv_2211_05010.not_hasFranusicJadrijevicProperty_zsqrtd_58`,
  `Papers.arxiv_2211_05010.not_hasFranusicJadrijevicProperty_zsqrtd_106`,
  `Papers.arxiv_2211_05010.not_hasFranusicJadrijevicProperty_zsqrtd_202`,
  `Papers.arxiv_2211_05010.not_hasFranusicJadrijevicProperty_zsqrtd_298`: concrete refutations
  for the five discriminants in Table 1.
* `Papers.arxiv_2211_05010.not_franusicJadrijevicConjecture`: refutation of
  `FranusicJadrijevicConjecture.{u}` in every universe `u`.
* `Papers.arxiv_2211_05010.infinite_quadruples_twenty_six_six_zsqrtd_10`,
  `Papers.arxiv_2211_05010.infinite_quadruples_eighteen_two_zsqrtd_58`: infinitude of
  $D(26 + 6\sqrt{10})$-quadruples in $\mathbb{Z}[\sqrt{10}]$ and $D(18 + 2\sqrt{58})$-quadruples
  in $\mathbb{Z}[\sqrt{58}]$.
* `Papers.arxiv_2211_05010.infinite_counterexample_discriminants_of_bunyakovsky`: conditional
  infinitude of counterexample discriminants $d$ assuming `Polynomial.BunyakovskyConjecture`.

## Source correspondence

* Section 1 (`\label{Con1.1}` refutation and conditional infinitude remark) and Section 5
  (main counterexample deduction, Table 1, `\label{bc}` consequence, and Section 5.1 infinitude
  claims):
  `infinite_not_isDiffOfSquares_four_add_two`,
  `infinite_quadruples_and_not_isDiffOfSquares`,
  `not_hasFranusicJadrijevicProperty_zsqrtd`,
  `not_hasFranusicJadrijevicProperty_zsqrtd_10`,
  `not_hasFranusicJadrijevicProperty_zsqrtd_58`,
  `not_hasFranusicJadrijevicProperty_zsqrtd_106`,
  `not_hasFranusicJadrijevicProperty_zsqrtd_202`,
  `not_hasFranusicJadrijevicProperty_zsqrtd_298`,
  `not_franusicJadrijevicConjecture`,
  `infinite_quadruples_twenty_six_six_zsqrtd_10`,
  `infinite_quadruples_eighteen_two_zsqrtd_58`,
  `infinite_counterexample_discriminants_of_bunyakovsky`.

## Formalization Notes

None.
-/

namespace Finset
export PaperLib.Finset (IsRingDiophantineTuple)
end Finset

public section

namespace Papers.arxiv_2211_05010

open PaperLib

universe u

/-! ### Infinitely many non-difference-of-squares shifts with $D(n)$-quadruples -/

private lemma infinite_odd_repr_pairs_of_prime_mod_four_eq_three {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d) :
    {q : ℤ × ℤ | ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧
      (2 * q.1 + 1) ^ 2 - d * (2 * q.2 + 1) ^ 2 = p}.Infinite := by
  let P : Set ℕ := {p : ℕ | p.Prime ∧ p % 4 = 3 ∧
    ∃ m k : ℤ, (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 = p}
  have hP : P.Infinite := infinite_primes_mod_four_eq_three_odd_repr hd_sf hd_mod
  let M : Set (ℤ × ℤ) := {q : ℤ × ℤ | ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧
    (2 * q.1 + 1) ^ 2 - d * (2 * q.2 + 1) ^ 2 = p}
  intro hfin
  let f : ℤ × ℤ → ℕ := fun q ↦ ((2 * q.1 + 1) ^ 2 - d * (2 * q.2 + 1) ^ 2).toNat
  have hsub : P ⊆ f '' M := by
    rintro p ⟨hp, hp4, m, k, hrepr⟩
    refine ⟨(m, k), ⟨p, hp, hp4, hrepr⟩, ?_⟩
    dsimp [f]
    rw [hrepr, Int.toNat_natCast]
  exact hP ((hfin.image f).subset hsub)

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then there exist infinitely many integer pairs $(m, k) \in \mathbb{Z}^2$
for which $(4 m + 2) + (4 k + 2)\sqrt{d}$ cannot be expressed as a difference of two squares in
$\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_not_isDiffOfSquares_four_add_two {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {q : ℤ × ℤ | ¬ Ring.IsDiffOfSquares (⟨4 * q.1 + 2, 4 * q.2 + 2⟩ : ℤ√d)}.Infinite := by
  have hno2 := not_exists_pell_two_or_neg_two hd_mod hd_sf h_neg_one h_six
  refine (infinite_odd_repr_pairs_of_prime_mod_four_eq_three hd_mod hd_sf).mono ?_
  rintro ⟨m, k⟩ ⟨p, hp, -, hrepr⟩
  exact not_isDiffOfSquares_four_add_two_of_prime_odd_repr hd_mod hp hrepr hno2

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then infinitely many nonzero elements $n \in \mathbb{Z}[\sqrt{d}]$
simultaneously admit infinitely many ring $D(n)$-quadruples and fail to be differences of two
squares in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_quadruples_and_not_isDiffOfSquares {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {n : ℤ√d |
      n ≠ 0 ∧ {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}.Infinite ∧
        ¬ Ring.IsDiffOfSquares n}.Infinite := by
  let g : ℤ × ℤ → ℤ√d := fun q ↦ ⟨4 * q.1 + 2, 4 * q.2 + 2⟩
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    have hre := congrArg Zsqrtd.re hq
    have him := congrArg Zsqrtd.im hq
    dsimp [g] at hre him
    ext <;> omega
  have hQ := infinite_not_isDiffOfSquares_four_add_two hd_mod hd_sf h_neg_one h_six
  refine (hQ.image hg_inj.injOn).mono ?_
  rintro _ ⟨⟨m, k⟩, hnot, rfl⟩
  refine ⟨?_, infinite_quadruples_four_add_two_four_add_two hd_mod hd_sf h_neg_one h_six m k, hnot⟩
  intro h0
  have hre := congrArg Zsqrtd.re h0
  dsimp [g] at hre
  omega

/-- For any squarefree integer $d \equiv 2 \pmod{4}$ such that $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$ are solvable in integers, the quadratic ring $\mathbb{Z}[\sqrt{d}]$ does not
satisfy `Ring.HasFranusicJadrijevicProperty`. -/
theorem not_hasFranusicJadrijevicProperty_zsqrtd {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√d) := by
  apply Ring.not_hasFranusicJadrijevicProperty_of_infinite
  refine (infinite_quadruples_and_not_isDiffOfSquares hd_mod hd_sf h_neg_one h_six).mono ?_
  rintro n ⟨hn0, hinf, hnot⟩
  exact ⟨hn0, hinf.nonempty, hnot⟩

/-! ### Explicit unconditional counterexamples from Table 1 and Section 5.1 -/

/-- The quadratic ring $\mathbb{Z}[\sqrt{10}]$ ($l = 0$ in Table 1) fails
`Ring.HasFranusicJadrijevicProperty`. -/
theorem not_hasFranusicJadrijevicProperty_zsqrtd_10 :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√10) := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_10
  exact not_hasFranusicJadrijevicProperty_zsqrtd hd_mod hd_sf h_neg_one h_six

/-- The quadratic ring $\mathbb{Z}[\sqrt{58}]$ ($l = 1$ in Table 1) fails
`Ring.HasFranusicJadrijevicProperty`. -/
theorem not_hasFranusicJadrijevicProperty_zsqrtd_58 :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√58) := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_58
  exact not_hasFranusicJadrijevicProperty_zsqrtd hd_mod hd_sf h_neg_one h_six

/-- The quadratic ring $\mathbb{Z}[\sqrt{106}]$ ($l = 2$ in Table 1) fails
`Ring.HasFranusicJadrijevicProperty`. -/
theorem not_hasFranusicJadrijevicProperty_zsqrtd_106 :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√106) := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_106
  exact not_hasFranusicJadrijevicProperty_zsqrtd hd_mod hd_sf h_neg_one h_six

/-- The quadratic ring $\mathbb{Z}[\sqrt{202}]$ ($l = 4$ in Table 1) fails
`Ring.HasFranusicJadrijevicProperty`. -/
theorem not_hasFranusicJadrijevicProperty_zsqrtd_202 :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√202) := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_202
  exact not_hasFranusicJadrijevicProperty_zsqrtd hd_mod hd_sf h_neg_one h_six

/-- The quadratic ring $\mathbb{Z}[\sqrt{298}]$ ($l = 6$ in Table 1) fails
`Ring.HasFranusicJadrijevicProperty`. -/
theorem not_hasFranusicJadrijevicProperty_zsqrtd_298 :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√298) := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_298
  exact not_hasFranusicJadrijevicProperty_zsqrtd hd_mod hd_sf h_neg_one h_six

/-- In $\mathbb{Z}[\sqrt{10}]$, the shift $n = 26 + 6\sqrt{10}$ admits infinitely many ring
$D(n)$-quadruples while not being expressible as a difference of two squares. -/
theorem infinite_quadruples_twenty_six_six_zsqrtd_10 :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple ⟨26, 6⟩ 4}.Infinite ∧
      ¬ Ring.IsDiffOfSquares (⟨26, 6⟩ : ℤ√10) := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_10
  have heq : (⟨26, 6⟩ : ℤ√10) = ⟨4 * 6 + 2, 4 * 1 + 2⟩ := by norm_num
  refine ⟨?_, not_isDiffOfSquares_twenty_six_six_zsqrtd_10⟩
  rw [heq]
  exact infinite_quadruples_four_add_two_four_add_two hd_mod hd_sf h_neg_one h_six 6 1

/-- In $\mathbb{Z}[\sqrt{58}]$, the shift $n = 18 + 2\sqrt{58}$ admits infinitely many ring
$D(n)$-quadruples while not being expressible as a difference of two squares. -/
theorem infinite_quadruples_eighteen_two_zsqrtd_58 :
    {S : Finset (ℤ√58) | S.IsRingDiophantineTuple ⟨18, 2⟩ 4}.Infinite ∧
      ¬ Ring.IsDiffOfSquares (⟨18, 2⟩ : ℤ√58) := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_58
  have heq : (⟨18, 2⟩ : ℤ√58) = ⟨4 * 4 + 2, 4 * 0 + 2⟩ := by norm_num
  refine ⟨?_, not_isDiffOfSquares_eighteen_two_zsqrtd_58⟩
  rw [heq]
  exact infinite_quadruples_four_add_two_four_add_two hd_mod hd_sf h_neg_one h_six 4 0

/-! ### Universe-polymorphic refutation of `FranusicJadrijevicConjecture` -/

private lemma map_isRingDiophantineTuple_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) {S : Finset R} {n : R} {m : ℕ} (hS : S.IsRingDiophantineTuple n m) :
    (S.map e.toEmbedding).IsRingDiophantineTuple (e n) m := by
  rw [Finset.isRingDiophantineTuple_iff, Finset.isRingDiophantineSet_iff_exists_sq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b hb
    rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
    intro h0
    exact hS.ne_zero ha (e.injective (h0.trans (map_zero e).symm))
  · intro b₁ hb₁ b₂ hb₂ hne
    rcases Finset.mem_map.mp ( Finset.mem_coe.mp hb₁ ) with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp ( Finset.mem_coe.mp hb₂ ) with ⟨a₂, ha₂, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg e h)
    obtain ⟨r, hr⟩ := hS.exists_sq_of_ne ha₁ ha₂ ha_ne
    refine ⟨e r, ?_⟩
    calc e a₁ * e a₂ + e n
      _ = e (a₁ * a₂ + n) := by rw [← map_mul, ← map_add]
      _ = e (r ^ 2) := by rw [hr]
      _ = (e r) ^ 2 := map_pow e r 2
  · rw [Finset.card_map, hS.card_eq]

private lemma not_hasFranusicJadrijevicProperty_of_ringEquiv {R T : Type*} [CommRing R]
    [CommRing T] (e : R ≃+* T)
    (hinf : {n : R |
      n ≠ 0 ∧ (∃ S : Finset R, S.IsRingDiophantineTuple n 4) ∧
        ¬ Ring.IsDiffOfSquares n}.Infinite) :
    ¬ Ring.HasFranusicJadrijevicProperty T := by
  apply Ring.not_hasFranusicJadrijevicProperty_of_infinite
  refine (hinf.image e.injective.injOn).mono ?_
  rintro _ ⟨n, ⟨hn0, ⟨S, hS⟩, hnot⟩, rfl⟩
  refine ⟨?_, ⟨S.map e.toEmbedding, map_isRingDiophantineTuple_ringEquiv e hS⟩, ?_⟩
  · intro he0
    exact hn0 (e.injective (he0.trans (map_zero e).symm))
  · rintro ⟨α, β, hαβ⟩
    apply hnot
    rw [Ring.isDiffOfSquares_iff]
    refine ⟨e.symm α, e.symm β, ?_⟩
    calc n
      _ = e.symm (e n) := (e.symm_apply_apply n).symm
      _ = e.symm (α ^ 2 - β ^ 2) := by rw [hαβ]
      _ = (e.symm α) ^ 2 - (e.symm β) ^ 2 := by rw [map_sub, map_pow, map_pow]

/-- The Franušić–Jadrijević conjecture (`FranusicJadrijevicConjecture`) is false in every type
universe `u`. -/
theorem not_franusicJadrijevicConjecture : ¬ FranusicJadrijevicConjecture.{u} := by
  rw [franusicJadrijevicConjecture_iff]
  intro h
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_10
  have hinf : {n : ℤ√10 |
      n ≠ 0 ∧ (∃ S : Finset (ℤ√10), S.IsRingDiophantineTuple n 4) ∧
        ¬ Ring.IsDiffOfSquares n}.Infinite := by
    refine (infinite_quadruples_and_not_isDiffOfSquares hd_mod hd_sf h_neg_one h_six).mono ?_
    rintro n ⟨hn0, hS, hnot⟩
    exact ⟨hn0, hS.nonempty, hnot⟩
  exact not_hasFranusicJadrijevicProperty_of_ringEquiv
    (ULift.ringEquiv : ULift.{u} (ℤ√10) ≃+* ℤ√10).symm hinf (h (ULift.{u} (ℤ√10)))

/-! ### Conditional infinitude of counterexample rings under Bunyakovsky's conjecture -/

/-- Assuming Bunyakovsky's conjecture (`Polynomial.BunyakovskyConjecture`), there exist infinitely
many positive squarefree integers $d \equiv 2 \pmod{4}$ for which the quadratic ring
$\mathbb{Z}[\sqrt{d}]$ fails `Ring.HasFranusicJadrijevicProperty`. -/
theorem infinite_counterexample_discriminants_of_bunyakovsky
    (hB : Polynomial.BunyakovskyConjecture) :
    {d : ℤ | 0 < d ∧ Squarefree d ∧ d % 4 = 2 ∧
      ¬ Ring.HasFranusicJadrijevicProperty (ℤ√d)}.Infinite := by
  refine (infinite_admissible_discriminants_of_bunyakovsky hB).mono ?_
  rintro d ⟨hd_pos, hd_sf, hd_mod, h_neg_one, h_six⟩
  exact ⟨hd_pos, hd_sf, hd_mod,
    not_hasFranusicJadrijevicProperty_zsqrtd hd_mod hd_sf h_neg_one h_six⟩

end Papers.arxiv_2211_05010
