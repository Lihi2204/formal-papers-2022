module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Algebra.HopfAlgebra.KillingForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.HopfAlgebra.Quotient

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-!
# Killing Radicals of Dihedral Group Algebras

Formalization of Example 5.6 of Wang, Liu, and Li (`arXiv:2201.10710v1`, Section 5, `main.tex`
lines 707–710): positive-characteristic counterexamples for $k[D_7]$ over $\mathbb{F}_3$ and
$k[D_4]$ over $\mathbb{F}_5$, sharp characterization of $(k[D_n])^\perp$ over any field $k$ with
$2n \neq 0$, the two-sided Hopf ideal $\langle 1 - r^m \rangle$ of dimension $2m$ with quotient
$k[D_{2m}] / \langle 1 - r^m \rangle \simeq_{\mathrm{bialg}} k[D_m]$, and characteristic-zero
specializations.

## Source correspondence & formalization notes
- `main.tex` (`arXiv:2201.10710v1`): lines 707–710 (Example 5.6).
- On the span of the rotation sum and reflection sum in $k[D_n]$, the Killing form has eigenvalues
  $n(n + 3), n(n - 1)$ (odd $n$) and $2n(n/2 + 3), 2n(n/2 - 1)$ (even $n$), requiring
  $(n : k) - 1 \neq 0 \neq (n : k) + 3$ (odd $n$) or $(n/2 : k) - 1 \neq 0 \neq (n/2 : k) + 3$
  (even $n$) in positive characteristic.
-/

public section
namespace Papers.arxiv_2201_10710
open Coalgebra HopfAlgebra

section DihedralCentralizer
private lemma sum_dihedralGroup {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (f : DihedralGroup n → M) :
    (∑ g : DihedralGroup n, f g) = (∑ i : ZMod n, f (.r i)) + ∑ i : ZMod n, f (.sr i) := by
  rw [Fintype.sum_equiv DihedralGroup.equivSum f
    (Sum.elim (fun i ↦ f (.r i)) (fun i ↦ f (.sr i))) (by rintro (i | i) <;> rfl),
    Fintype.sum_sum_type]; rfl
private lemma monoidAlgebra_dihedral_eq_sum {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    (a : MonoidAlgebra R (DihedralGroup n)) :
    a = ∑ g : DihedralGroup n, a.coeff g • MonoidAlgebra.single g (1 : R) := by
  conv_lhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ MonoidAlgebra.single_zero _)]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
private def twoTorsion (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter (fun u : ZMod n ↦ u + u = 0)
private noncomputable def dihedralSignElem (R : Type*) [CommRing R] (n : ℕ) [NeZero n] (s : R) :
    MonoidAlgebra R (DihedralGroup n) :=
  (∑ i : ZMod n, MonoidAlgebra.single (.r i) 1) + s • ∑ i : ZMod n, MonoidAlgebra.single (.sr i) 1
private lemma dihedralSignElem_coeff_r {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (s : R)
    (i : ZMod n) : (dihedralSignElem R n s).coeff (.r i) = 1 := by
  simp [dihedralSignElem, Finsupp.single_apply]
private lemma dihedralSignElem_coeff_sr {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (s : R)
    (i : ZMod n) : (dihedralSignElem R n s).coeff (.sr i) = s := by
  simp [dihedralSignElem, Finsupp.single_apply]
private lemma card_centralizer_dihedral_r {n : ℕ} [NeZero n] (i : ZMod n) :
    (Finset.univ.filter (fun x : DihedralGroup n ↦
      DihedralGroup.r i * x = x * DihedralGroup.r i)).card = if i + i = 0 then 2 * n else n := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, sum_dihedralGroup, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
  have hr : (Finset.univ.filter (fun j : ZMod n ↦
      DihedralGroup.r i * DihedralGroup.r j = DihedralGroup.r j * DihedralGroup.r i)).card = n := by
    rw [show Finset.univ.filter (fun j : ZMod n ↦ DihedralGroup.r i * DihedralGroup.r j =
      DihedralGroup.r j * DihedralGroup.r i) = Finset.univ by ext j; simp [add_comm],
      Finset.card_univ, ZMod.card]
  have hsr (j : ZMod n) : (DihedralGroup.r i * DihedralGroup.sr j =
      DihedralGroup.sr j * DihedralGroup.r i) ↔ i + i = 0 := by
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  by_cases hi0 : i + i = 0
  · have h2 : Finset.univ.filter (fun j : ZMod n ↦ DihedralGroup.r i * DihedralGroup.sr j =
        DihedralGroup.sr j * DihedralGroup.r i) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, hsr, hi0, and_self]
    simp only [hi0, ↓reduceIte, hr, h2, Finset.card_univ, ZMod.card, two_mul]
  · have h2 : Finset.univ.filter (fun j : ZMod n ↦ DihedralGroup.r i * DihedralGroup.sr j =
        DihedralGroup.sr j * DihedralGroup.r i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, hsr, hi0]
    simp only [hi0, ↓reduceIte, hr, h2, Finset.card_empty, add_zero]
private lemma card_centralizer_dihedral_sr {n : ℕ} [NeZero n] (i : ZMod n) :
    (Finset.univ.filter (fun x : DihedralGroup n ↦
      DihedralGroup.sr i * x = x * DihedralGroup.sr i)).card = 2 * (twoTorsion n).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, sum_dihedralGroup, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones, two_mul]
  have hr : Finset.univ.filter (fun j : ZMod n ↦
      DihedralGroup.sr i * DihedralGroup.r j = DihedralGroup.r j * DihedralGroup.sr i) =
      twoTorsion n := by
    ext j; simp only [twoTorsion, Finset.mem_filter, Finset.mem_univ, true_and,
      DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have hsr : (Finset.univ.filter (fun j : ZMod n ↦
      DihedralGroup.sr i * DihedralGroup.sr j = DihedralGroup.sr j * DihedralGroup.sr i)).card =
      (twoTorsion n).card := by
    refine Finset.card_bij (fun j _ ↦ j - i) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by
        linear_combination h) (fun u hu ↦ ⟨u + i, ?_, add_sub_cancel_right u i⟩)
    · simp only [twoTorsion, Finset.mem_filter, Finset.mem_univ, true_and, DihedralGroup.sr_mul_sr,
        DihedralGroup.r.injEq] at hj ⊢; linear_combination hj
    · have hu0 : u + u = 0 := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, DihedralGroup.sr_mul_sr,
        DihedralGroup.r.injEq]; linear_combination hu0
  rw [hr, hsr]
private lemma killingForm_dihedral_single_right {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : MonoidAlgebra R (DihedralGroup n)) (h : DihedralGroup n) :
    killingForm R (MonoidAlgebra R (DihedralGroup n)) a (MonoidAlgebra.single h 1) =
      ∑ g : DihedralGroup n, a.coeff g *
        ((Finset.univ.filter (fun x : DihedralGroup n ↦ (g * h) * x = x * (g * h))).card : R) := by
  conv_lhs => rw [monoidAlgebra_dihedral_eq_sum a]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    MonoidAlgebra.killingForm_single, mul_one, smul_eq_mul]
private lemma killingForm_dihedral_r {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : MonoidAlgebra R (DihedralGroup n)) (j : ZMod n) :
    killingForm R (MonoidAlgebra R (DihedralGroup n)) a (MonoidAlgebra.single (.r (-j)) 1) =
      (n : R) * (∑ u ∈ twoTorsion n, a.coeff (.r (j + u))) +
        (n : R) * (∑ i : ZMod n, a.coeff (.r i)) +
        2 * ((twoTorsion n).card : R) * ∑ i : ZMod n, a.coeff (.sr i) := by
  rw [killingForm_dihedral_single_right, sum_dihedralGroup]
  have hr (i : ZMod n) : a.coeff (.r i) * ((Finset.univ.filter (fun x : DihedralGroup n ↦
        (DihedralGroup.r i * DihedralGroup.r (-j)) * x =
          x * (DihedralGroup.r i * DihedralGroup.r (-j)))).card : R) =
      a.coeff (.r i) * (n : R) +
        if (i + -j) + (i + -j) = 0 then a.coeff (.r i) * (n : R) else 0 := by
    rw [DihedralGroup.r_mul_r, card_centralizer_dihedral_r]; split_ifs <;> push_cast <;> ring
  have hsr (i : ZMod n) : a.coeff (.sr i) * ((Finset.univ.filter (fun x : DihedralGroup n ↦
        (DihedralGroup.sr i * DihedralGroup.r (-j)) * x =
          x * (DihedralGroup.sr i * DihedralGroup.r (-j)))).card : R) =
      a.coeff (.sr i) * (2 * ((twoTorsion n).card : R)) := by
    rw [DihedralGroup.sr_mul_r, card_centralizer_dihedral_sr]; push_cast; ring
  have hshift : (∑ i : ZMod n, (if (i + -j) + (i + -j) = 0 then a.coeff (.r i) * (n : R) else 0)) =
      (∑ u ∈ twoTorsion n, a.coeff (.r (j + u))) * (n : R) := by
    let e : ZMod n ≃ ZMod n := ⟨(j + ·), (-j + ·), neg_add_cancel_left j, add_neg_cancel_left j⟩
    rw [← Equiv.sum_comp e]; dsimp [e]
    have hcan (u : ZMod n) : ((j + u + -j) + (j + u + -j) = 0) ↔ u + u = 0 :=
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    simp only [hcan, ← Finset.sum_filter, Finset.sum_mul]; rfl
  simp_rw [hr, hsr, Finset.sum_add_distrib, ← Finset.sum_mul, hshift]; ring
private lemma killingForm_dihedral_sr {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : MonoidAlgebra R (DihedralGroup n)) (j : ZMod n) :
    killingForm R (MonoidAlgebra R (DihedralGroup n)) a (MonoidAlgebra.single (.sr j) 1) =
      (n : R) * (∑ u ∈ twoTorsion n, a.coeff (.sr (j + u))) +
        2 * ((twoTorsion n).card : R) * (∑ i : ZMod n, a.coeff (.r i)) +
        (n : R) * ∑ i : ZMod n, a.coeff (.sr i) := by
  rw [killingForm_dihedral_single_right, sum_dihedralGroup]
  have hr (i : ZMod n) : a.coeff (.r i) * ((Finset.univ.filter (fun x : DihedralGroup n ↦
        (DihedralGroup.r i * DihedralGroup.sr j) * x =
          x * (DihedralGroup.r i * DihedralGroup.sr j))).card : R) =
      a.coeff (.r i) * (2 * ((twoTorsion n).card : R)) := by
    rw [DihedralGroup.r_mul_sr, card_centralizer_dihedral_sr]; push_cast; ring
  have hsr (i : ZMod n) : a.coeff (.sr i) * ((Finset.univ.filter (fun x : DihedralGroup n ↦
        (DihedralGroup.sr i * DihedralGroup.sr j) * x =
          x * (DihedralGroup.sr i * DihedralGroup.sr j))).card : R) =
      a.coeff (.sr i) * (n : R) +
        if (j - i) + (j - i) = 0 then a.coeff (.sr i) * (n : R) else 0 := by
    rw [DihedralGroup.sr_mul_sr, card_centralizer_dihedral_r]; split_ifs <;> push_cast <;> ring
  have hshift : (∑ i : ZMod n, (if (j - i) + (j - i) = 0 then a.coeff (.sr i) * (n : R) else 0)) =
      (∑ u ∈ twoTorsion n, a.coeff (.sr (j + u))) * (n : R) := by
    let e : ZMod n ≃ ZMod n := ⟨(j + ·), (-j + ·), neg_add_cancel_left j, add_neg_cancel_left j⟩
    rw [← Equiv.sum_comp e]; dsimp [e]
    have hneg (u : ZMod n) : ((j - (j + u)) + (j - (j + u)) = 0) ↔ u + u = 0 :=
      ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    simp only [hneg, ← Finset.sum_filter, Finset.sum_mul]; rfl
  simp_rw [hr, hsr, Finset.sum_add_distrib, ← Finset.sum_mul, hshift]; ring
private lemma mem_killingRadical_dihedral_iff {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {a : MonoidAlgebra R (DihedralGroup n)} :
    a ∈ killingRadical R (MonoidAlgebra R (DihedralGroup n)) ↔
      (∀ j : ZMod n, killingForm R _ a (MonoidAlgebra.single (.r (-j)) 1) = 0) ∧
      (∀ j : ZMod n, killingForm R _ a (MonoidAlgebra.single (.sr j) 1) = 0) := by
  rw [mem_killingRadical_iff]; refine ⟨fun h ↦ ⟨fun j ↦ h _, fun j ↦ h _⟩, fun ⟨hr, hsr⟩ b ↦ ?_⟩
  rw [monoidAlgebra_dihedral_eq_sum b, map_sum]
  refine Finset.sum_eq_zero fun g _ ↦ ?_; rw [map_smul, smul_eq_mul]
  rcases g with i | i
  · simpa [neg_neg] using congrArg (b.coeff (.r i) * ·) (hr (-i))
  · exact mul_eq_zero_of_right _ (hsr i)
private lemma dihedralSignElem_mem_killingRadical {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {s : R} (hs : s * s = 1) (heig : (n : R) * (((twoTorsion n).card : R) + (n : R) +
      2 * ((twoTorsion n).card : R) * s) = 0) :
    dihedralSignElem R n s ∈ killingRadical R (MonoidAlgebra R (DihedralGroup n)) := by
  rw [mem_killingRadical_dihedral_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [killingForm_dihedral_r]; simp_rw [dihedralSignElem_coeff_r, dihedralSignElem_coeff_sr,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; linear_combination heig
  · rw [killingForm_dihedral_sr]; simp_rw [dihedralSignElem_coeff_r, dihedralSignElem_coeff_sr,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    linear_combination s * heig - 2 * (n : R) * ((twoTorsion n).card : R) * hs
private lemma solve_two_by_two {k : Type*} [Field k] {c Sr Ssr : k} (h2 : (2 : k) ≠ 0)
    (hc1 : c - 1 ≠ 0) (hc3 : c + 3 ≠ 0) (heq1 : (c + 1) * Sr + 2 * Ssr = 0)
    (heq2 : 2 * Sr + (c + 1) * Ssr = 0) : Sr = 0 ∧ Ssr = 0 := by
  have hp : Sr + Ssr = 0 :=
    (mul_eq_zero.mp (by linear_combination heq1 + heq2 : (c + 3) * (Sr + Ssr) = 0)).resolve_left hc3
  have hm : Sr - Ssr = 0 :=
    (mul_eq_zero.mp (by linear_combination heq1 - heq2 : (c - 1) * (Sr - Ssr) = 0)).resolve_left hc1
  exact ⟨(mul_eq_zero.mp (by linear_combination hp + hm : 2 * Sr = 0)).resolve_left h2,
    (mul_eq_zero.mp (by linear_combination hp - hm : 2 * Ssr = 0)).resolve_left h2⟩
end DihedralCentralizer

section OddDihedral
private lemma twoTorsion_odd {n : ℕ} [NeZero n] (hn : Odd n) : twoTorsion n = {0} := by
  ext u; simp [twoTorsion, ZMod.add_self_eq_zero_iff_eq_zero hn]
/-- Over any field $k$ with $2n \neq 0$ in $k$ and odd $n$, $(k[D_n])^\perp = 0$ iff
$(n : k) - 1 \neq 0$ and $(n : k) + 3 \neq 0$. -/
theorem killingRadical_dihedral_odd_eq_bot_iff {k : Type*} [Field k] {n : ℕ} (hn : Odd n)
    (h2n : 2 * (n : k) ≠ 0) :
    killingRadical k (MonoidAlgebra k (DihedralGroup n)) = ⊥ ↔
      (n : k) - 1 ≠ 0 ∧ (n : k) + 3 ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := left_ne_zero_of_mul h2n
  have hnk : (n : k) ≠ 0 := right_ne_zero_of_mul h2n
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcard : ((twoTorsion n).card : k) = 1 := by rw [twoTorsion_odd hn]; simp
  have hbot_ne (hbot : killingRadical k (MonoidAlgebra k (DihedralGroup n)) = ⊥) (s : k)
      (hs : s * s = 1) (he : (1 : k) + (n : k) + 2 * 1 * s = 0) : False := by
    have hw := dihedralSignElem_mem_killingRadical (R := k) (n := n) hs
      (by rw [hcard]; linear_combination (n : k) * he)
    rw [hbot, Submodule.mem_bot] at hw
    simpa using (dihedralSignElem_coeff_r (R := k) (n := n) s 0).symm.trans
      (congrArg (fun x : MonoidAlgebra k (DihedralGroup n) ↦ x.coeff (.r 0)) hw)
  refine ⟨fun hbot ↦ ⟨fun hn1 ↦ hbot_ne hbot (-1) (by ring) (by linear_combination hn1),
    fun hn3 ↦ hbot_ne hbot 1 (by ring) (by linear_combination hn3)⟩, fun ⟨hn1, hn3⟩ ↦ ?_⟩
  rw [eq_bot_iff]; intro a ha; rw [Submodule.mem_bot]
  obtain ⟨har, hasr⟩ := mem_killingRadical_dihedral_iff.mp ha
  have hsum_r : (n : k) * (((n : k) + 1) * (∑ i : ZMod n, a.coeff (.r i)) +
      2 * ∑ i : ZMod n, a.coeff (.sr i)) = 0 := by
    have hs : (∑ j : ZMod n, killingForm k _ a (MonoidAlgebra.single (.r (-j)) 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ har j
    simp_rw [killingForm_dihedral_r, twoTorsion_odd hn, Finset.sum_singleton, add_zero,
      Finset.card_singleton, Nat.cast_one, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs; linear_combination hs
  have hsum_sr : (n : k) * (2 * (∑ i : ZMod n, a.coeff (.r i)) +
      ((n : k) + 1) * ∑ i : ZMod n, a.coeff (.sr i)) = 0 := by
    have hs : (∑ j : ZMod n, killingForm k _ a (MonoidAlgebra.single (.sr j) 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hasr j
    simp_rw [killingForm_dihedral_sr, twoTorsion_odd hn, Finset.sum_singleton, add_zero,
      Finset.card_singleton, Nat.cast_one, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs; linear_combination hs
  obtain ⟨hSr, hSsr⟩ := solve_two_by_two h2 hn1 hn3
    ((mul_eq_zero.mp hsum_r).resolve_left hnk) ((mul_eq_zero.mp hsum_sr).resolve_left hnk)
  rw [monoidAlgebra_dihedral_eq_sum a]; refine Finset.sum_eq_zero fun g _ ↦ ?_
  rcases g with j | j
  · have hj := har j; rw [killingForm_dihedral_r, twoTorsion_odd hn, Finset.sum_singleton,
      add_zero, hSr, hSsr, mul_zero, mul_zero, add_zero, add_zero] at hj
    rw [(mul_eq_zero.mp hj).resolve_left hnk, zero_smul]
  · have hj := hasr j; rw [killingForm_dihedral_sr, twoTorsion_odd hn, Finset.sum_singleton,
      add_zero, hSr, hSsr, mul_zero, mul_zero, add_zero, add_zero] at hj
    rw [(mul_eq_zero.mp hj).resolve_left hnk, zero_smul]
/-- Over any field $k$ of characteristic zero and any odd $n \ge 3$, $(k[D_n])^\perp = 0$. -/
theorem killingRadical_dihedral_odd_eq_bot_of_charZero {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) :
    killingRadical k (MonoidAlgebra k (DihedralGroup n)) = ⊥ := by
  rw [killingRadical_dihedral_odd_eq_bot_iff hn (by exact_mod_cast (by omega : 2 * n ≠ 0))]
  exact ⟨fun h1 ↦ absurd (Nat.cast_injective (by push_cast; linear_combination h1 :
      (n : k) = (1 : ℕ))) (by omega),
    fun h3 ↦ absurd (Nat.cast_injective (by push_cast; exact h3 :
      ((n + 3 : ℕ) : k) = (0 : ℕ))) (by omega)⟩
/-- Explicit nonzero element $\sum_i r_i - \sum_i sr_i \in (\mathbb{F}_3[D_7])^\perp$. -/
noncomputable def oddDihedralCounterexampleElem : MonoidAlgebra (ZMod 3) (DihedralGroup 7) :=
  (∑ i : ZMod 7, MonoidAlgebra.single (.r i) 1) - ∑ i : ZMod 7, MonoidAlgebra.single (.sr i) 1
/-- Counterexample for odd $n \ge 3$ in positive characteristic ($n = 7$, $k = \mathbb{F}_3$). -/
theorem killingRadical_dihedralSeven_zmodThree_ne_bot :
    Odd 7 ∧ 3 ≤ 7 ∧ (2 * (7 : ZMod 3)) ≠ 0 ∧ oddDihedralCounterexampleElem ≠ 0 ∧
      oddDihedralCounterexampleElem ∈
        killingRadical (ZMod 3) (MonoidAlgebra (ZMod 3) (DihedralGroup 7)) ∧
      killingRadical (ZMod 3) (MonoidAlgebra (ZMod 3) (DihedralGroup 7)) ≠ ⊥ := by
  have hodd : Odd 7 := ⟨3, by norm_num⟩
  have heq : oddDihedralCounterexampleElem = dihedralSignElem (ZMod 3) 7 (-1) := by
    simp [oddDihedralCounterexampleElem, dihedralSignElem, sub_eq_add_neg]
  have hne : oddDihedralCounterexampleElem ≠ 0 := by
    rw [heq]; intro h0
    simpa using (dihedralSignElem_coeff_r (R := ZMod 3) (n := 7) (-1) 0).symm.trans
      (congrArg (fun x : MonoidAlgebra (ZMod 3) (DihedralGroup 7) ↦ x.coeff (.r 0)) h0)
  have hmem : oddDihedralCounterexampleElem ∈
      killingRadical (ZMod 3) (MonoidAlgebra (ZMod 3) (DihedralGroup 7)) := by
    rw [heq]
    exact dihedralSignElem_mem_killingRadical (by decide) (by rw [twoTorsion_odd hodd]; decide)
  exact ⟨hodd, by decide, by decide, hne, hmem, fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hmem; exact hne hmem⟩
end OddDihedral

section EvenDihedral
/-- The ideal $\langle 1 - r^m \rangle$ of $k[D_{2m}]$ for even dihedral order $n = 2m$. -/
@[expose] noncomputable def evenDihedralIdeal (k : Type*) [CommRing k] (m : ℕ) :
    Ideal (MonoidAlgebra k (DihedralGroup (2 * m))) :=
  Ideal.span {1 - MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) 1}
/-- Unfolding identity for `evenDihedralIdeal`. -/
theorem evenDihedralIdeal_def (k : Type*) [CommRing k] (m : ℕ) :
    evenDihedralIdeal k m =
      Ideal.span {1 - MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) 1} := rfl
private lemma r_half_add_self (m : ℕ) : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
  have : ((m + m : ℕ) : ZMod (2 * m)) = 0 := by rw [← two_mul]; exact ZMod.natCast_self (2 * m)
  simpa [Nat.cast_add] using this
private lemma neg_r_half (m : ℕ) : -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
  linear_combination -(r_half_add_self m)
/-- `evenDihedralIdeal k m` is a two-sided ideal because $r^m$ is central in $D_{2m}$. -/
instance instIsTwoSidedEvenDihedralIdeal (k : Type*) [CommRing k] (m : ℕ) :
    (evenDihedralIdeal k m).IsTwoSided := by
  refine ⟨fun {a} b ha ↦ ?_⟩; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have hcomm (g : DihedralGroup (2 * m)) :
      MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) (1 : k) * MonoidAlgebra.single g 1 =
      MonoidAlgebra.single g 1 * MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) 1 := by
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    rcases g with i | i <;> simp [add_comm, sub_eq_add_neg, neg_r_half]
  have hrb : MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) (1 : k) * b =
      b * MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) 1 := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [mul_add, add_mul, hu, hv]
    | single g c =>
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], mul_smul_comm, hcomm, smul_mul_assoc]
  rw [mul_assoc, show (1 - MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) (1 : k)) * b =
    b * (1 - MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) 1) by
    rw [sub_mul, one_mul, mul_sub, mul_one, hrb], ← mul_assoc]
  exact Ideal.mem_span_singleton'.mpr ⟨r * b, rfl⟩

private def zmodHalfHom (m : ℕ) : ZMod (2 * m) →+* ZMod m := ZMod.castHom (dvd_mul_left m 2) _
private def dihedralHalfHom (m : ℕ) : DihedralGroup (2 * m) →* DihedralGroup m where
  toFun | .r i => .r (zmodHalfHom m i) | .sr i => .sr (zmodHalfHom m i)
  map_one' := by change DihedralGroup.r (zmodHalfHom m 0) = DihedralGroup.r 0; rw [map_zero]
  map_mul' := by rintro (i | i) (j | j) <;> simp [map_add, map_sub]
private lemma dihedralHalfHom_surjective (m : ℕ) : Function.Surjective (dihedralHalfHom m) := by
  rintro (i | i) <;> obtain ⟨j, rfl⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) i <;>
    [exact ⟨.r j, rfl⟩; exact ⟨.sr j, rfl⟩]
private noncomputable def dihedralHalfBialgHom (k : Type*) [CommRing k] (m : ℕ) :
    MonoidAlgebra k (DihedralGroup (2 * m)) →ₐc[k] MonoidAlgebra k (DihedralGroup m) :=
  MonoidAlgebra.mapDomainBialgHom k (dihedralHalfHom m)
private lemma dihedralHalfBialgHom_surjective (k : Type*) [CommRing k] (m : ℕ) :
    Function.Surjective (dihedralHalfBialgHom k m) := fun y ↦ by
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv => obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv; exact ⟨u' + v', map_add _ _ _⟩
  | single g c => obtain ⟨x, rfl⟩ := dihedralHalfHom_surjective m g
                  exact ⟨MonoidAlgebra.single x c, MonoidAlgebra.mapDomainBialgHom_single _ _ _⟩
private lemma r_half_ne_zero {m : ℕ} [NeZero m] : (m : ZMod (2 * m)) ≠ 0 := by
  have hm0 : m ≠ 0 := NeZero.ne m; have : NeZero (2 * m) := ⟨by omega⟩
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : m < 2 * m), ZMod.val_zero] at hv; exact hm0 hv
private lemma zmod_two_mul_dvd_iff {m : ℕ} [NeZero m] (x : ZMod (2 * m)) :
    m ∣ x.val ↔ x = 0 ∨ x = (m : ZMod (2 * m)) := by
  have hm0 : m ≠ 0 := NeZero.ne m; have : NeZero (2 * m) := ⟨by omega⟩
  have hlt : x.val < 2 * m := ZMod.val_lt x; refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · rcases c with _ | _ | c
    · left; exact (ZMod.val_eq_zero x).mp (by simpa using hc)
    · right; apply ZMod.val_injective; rw [hc, Nat.mul_one, ZMod.val_natCast_of_lt (by omega)]
    · exfalso; simp only [mul_add] at hc; omega
  · rintro (rfl | rfl) <;> [simp; rw [ZMod.val_natCast_of_lt (by omega)]]
private lemma zmodHalfHom_eq_zero_iff {m : ℕ} [NeZero m] (x : ZMod (2 * m)) :
    zmodHalfHom m x = 0 ↔ x = 0 ∨ x = (m : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hx : zmodHalfHom m x = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast (zmodHalfHom m) x.val
  rw [hx, ZMod.natCast_eq_zero_iff, zmod_two_mul_dvd_iff]
private lemma twoTorsion_even {m : ℕ} [NeZero m] :
    twoTorsion (2 * m) = {0, (m : ZMod (2 * m))} := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  ext x; simp only [twoTorsion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [← ZMod.val_eq_zero, ZMod.val_add, Nat.dvd_iff_mod_eq_zero.symm, ← two_mul,
    mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0), zmod_two_mul_dvd_iff]
private lemma filter_dihedralHalfHom_eq {m : ℕ} [NeZero m] (g : DihedralGroup (2 * m)) :
    Finset.univ.filter (fun x : DihedralGroup (2 * m) ↦
      dihedralHalfHom m x = dihedralHalfHom m g) = {g, g * .r (m : ZMod (2 * m))} := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rcases x with i | i <;> rcases g with j | j <;>
    simp only [dihedralHalfHom, MonoidHom.coe_mk, OneHom.coe_mk, DihedralGroup.r_mul_r,
      DihedralGroup.sr_mul_r, DihedralGroup.r.injEq, DihedralGroup.sr.injEq, reduceCtorEq, or_self]
  · rw [← sub_eq_zero, ← map_sub, zmodHalfHom_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add,
      add_comm (m : ZMod (2 * m)) j]
  · rw [← sub_eq_zero, ← map_sub, zmodHalfHom_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add,
      add_comm (m : ZMod (2 * m)) j]
private lemma dihedralHalfBialgHom_coeff {k : Type*} [CommRing k] {m : ℕ} [NeZero m]
    (a : MonoidAlgebra k (DihedralGroup (2 * m))) (g : DihedralGroup (2 * m)) :
    (dihedralHalfBialgHom k m a).coeff (dihedralHalfHom m g) =
      a.coeff g + a.coeff (g * .r (m : ZMod (2 * m))) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  conv_lhs => rw [monoidAlgebra_dihedral_eq_sum a]
  simp only [map_sum, dihedralHalfBialgHom, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  let ev : (DihedralGroup m →₀ k) →+ k :=
    AddMonoidHom.mk' (fun f ↦ f (dihedralHalfHom m g)) fun _ _ ↦ Finsupp.add_apply _ _ _
  change ev _ = _; rw [map_sum ev]; simp only [ev, AddMonoidHom.mk'_apply, Finsupp.single_apply]
  rw [← Finset.sum_filter, filter_dihedralHalfHom_eq, Finset.sum_pair]
  intro h; rcases g with j | j
  · exact r_half_ne_zero (by linear_combination -(DihedralGroup.r.inj h))
  · exact r_half_ne_zero (by linear_combination -(DihedralGroup.sr.inj h))
private lemma evenDihedralIdeal_eq_ker (k : Type*) [CommRing k] (m : ℕ) [NeZero m] :
    evenDihedralIdeal k m = RingHom.ker (dihedralHalfBialgHom k m).toAlgHom.toRingHom := by
  have hm0 : m ≠ 0 := NeZero.ne m; have : NeZero (2 * m) := ⟨by omega⟩
  apply le_antisymm
  · rw [evenDihedralIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker]
    change dihedralHalfBialgHom k m
      (1 - MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) 1) = 0
    rw [map_sub, map_one, dihedralHalfBialgHom, MonoidAlgebra.mapDomainBialgHom_single]
    simp [dihedralHalfHom, (zmodHalfHom_eq_zero_iff _).mpr (Or.inr rfl), ← MonoidAlgebra.one_def]
  · intro a ha; rw [RingHom.mem_ker] at ha; change dihedralHalfBialgHom k m a = 0 at ha
    have hanti (g : DihedralGroup (2 * m)) : a.coeff (g * .r (m : ZMod (2 * m))) = -a.coeff g := by
      have h0 : (dihedralHalfBialgHom k m a).coeff (dihedralHalfHom m g) = 0 := by rw [ha]; rfl
      rw [dihedralHalfBialgHom_coeff] at h0; linear_combination h0
    let S : Finset (ZMod (2 * m)) := Finset.univ.filter (fun j : ZMod (2 * m) ↦ j.val < m)
    have hdisj : Disjoint S (S.image (· + (m : ZMod (2 * m)))) := by
      rw [Finset.disjoint_left]; rintro i hi him; rcases Finset.mem_image.mp him with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hi hj
      have hv : (j + (m : ZMod (2 * m))).val = j.val + m := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : m < 2 * m),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hunion : S ∪ S.image (· + (m : ZMod (2 * m))) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hlt : i.val < m
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · right; have := ZMod.val_lt i
        refine Finset.mem_image.mpr ⟨((i.val - m : ℕ) : ZMod (2 * m)), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩, ?_⟩
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    let gen : MonoidAlgebra k (DihedralGroup (2 * m)) :=
      1 - MonoidAlgebra.single (DihedralGroup.r (m : ZMod (2 * m))) 1
    have hpair (g : DihedralGroup (2 * m)) :
        a.coeff g • MonoidAlgebra.single g (1 : k) + a.coeff (g * .r (m : ZMod (2 * m))) •
          MonoidAlgebra.single (g * .r (m : ZMod (2 * m))) 1 =
          (a.coeff g • MonoidAlgebra.single g 1) * gen := by
      rw [hanti g, neg_smul, ← sub_eq_add_neg, smul_mul_assoc, mul_sub, mul_one,
        MonoidAlgebra.single_mul_single, mul_one, ← smul_sub]
    have hsum_split (F : ZMod (2 * m) → MonoidAlgebra k (DihedralGroup (2 * m))) :
        (∑ i : ZMod (2 * m), F i) = ∑ j ∈ S, (F j + F (j + (m : ZMod (2 * m)))) := by
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h ↦ add_left_injective _ h), ← Finset.sum_add_distrib]
    have ha_eq : a = ((∑ j ∈ S, a.coeff (.r j) • MonoidAlgebra.single (.r j) (1 : k)) +
          ∑ j ∈ S, a.coeff (.sr j) • MonoidAlgebra.single (.sr j) (1 : k)) * gen := by
      conv_lhs => rw [monoidAlgebra_dihedral_eq_sum a]
      rw [sum_dihedralGroup, hsum_split, hsum_split, add_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ hpair (.r j))
        (Finset.sum_congr rfl fun j _ ↦ hpair (.sr j))
    rw [ha_eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton gen))

/-- Membership characterization for `evenDihedralIdeal k m` ($m \ge 1$). -/
theorem mem_evenDihedralIdeal_iff {k : Type*} [CommRing k] {m : ℕ} [NeZero m]
    {a : MonoidAlgebra k (DihedralGroup (2 * m))} :
    a ∈ evenDihedralIdeal k m ↔
      (∀ j : ZMod (2 * m), a.coeff (.r j) + a.coeff (.r (j + (m : ZMod (2 * m)))) = 0) ∧
      (∀ j : ZMod (2 * m), a.coeff (.sr j) + a.coeff (.sr (j + (m : ZMod (2 * m)))) = 0) := by
  rw [evenDihedralIdeal_eq_ker, RingHom.mem_ker]; change dihedralHalfBialgHom k m a = 0 ↔ _
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hr, hsr⟩ ↦ ?_⟩
  · simpa using (dihedralHalfBialgHom_coeff a (.r j)).symm.trans (by rw [h]; rfl)
  · simpa using (dihedralHalfBialgHom_coeff a (.sr j)).symm.trans (by rw [h]; rfl)
  · ext g; rcases dihedralHalfHom_surjective m g with ⟨x, rfl⟩
    rw [dihedralHalfBialgHom_coeff]; rcases x with j | j <;> [exact hr j; exact hsr j]

/-- `evenDihedralIdeal k m` is a Hopf ideal of $k[D_{2m}]$ for every $m \ge 1$. -/
instance instIsHopfIdealEvenDihedralIdeal (k : Type*) [CommRing k] (m : ℕ) [NeZero m] :
    (evenDihedralIdeal k m).IsHopfIdeal k := by
  rw [(evenDihedralIdeal_eq_ker k m).trans (TauCeti.HopfIdeal.kerOfSurjective_toIdeal
    (dihedralHalfBialgHom k m) (dihedralHalfBialgHom_surjective k m)).symm]; infer_instance

/-- Quotient Hopf algebra equivalence $k[D_{2m}] / \langle 1 - r^m \rangle \simeq_{\mathrm{bialg}}
k[D_m]$ for $m \ge 1$. -/
noncomputable def evenDihedralQuotientBialgEquiv (k : Type*) [CommRing k] (m : ℕ) [NeZero m] :
    (MonoidAlgebra k (DihedralGroup (2 * m)) ⧸ evenDihedralIdeal k m) ≃ₐc[k]
      MonoidAlgebra k (DihedralGroup m) :=
  BialgEquiv.ofBijective
    (Bialgebra.Quotient.liftBialgHom (evenDihedralIdeal k m) (dihedralHalfBialgHom k m)
      (evenDihedralIdeal_eq_ker k m).le)
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [Bialgebra.Quotient.liftBialgHom_mk] at hq
        rwa [Ideal.Quotient.eq_zero_iff_mem, evenDihedralIdeal_eq_ker, RingHom.mem_ker],
      fun y ↦ by obtain ⟨x, rfl⟩ := dihedralHalfBialgHom_surjective k m y
                 exact ⟨Ideal.Quotient.mk _ x, Bialgebra.Quotient.liftBialgHom_mk _ _ _ x⟩⟩

/-- Over any field $k$ and $m \ge 1$, $\dim_k(\langle 1 - r^m \rangle) = 2m$. -/
theorem finrank_evenDihedralIdeal (k : Type*) [Field k] (m : ℕ) [NeZero m] :
    Module.finrank k ((evenDihedralIdeal k m).restrictScalars k) = 2 * m := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  let f : MonoidAlgebra k (DihedralGroup (2 * m)) →ₗ[k] MonoidAlgebra k (DihedralGroup m) :=
    (dihedralHalfBialgHom k m).toAlgHom.toLinearMap
  have hker : (evenDihedralIdeal k m).restrictScalars k = LinearMap.ker f := by
    ext x; rw [Submodule.restrictScalars_mem, evenDihedralIdeal_eq_ker]; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [(LinearMap.range_eq_top (f := f)).mpr (dihedralHalfBialgHom_surjective k m),
    finrank_top, ← hker, Module.finrank_eq_card_basis (MonoidAlgebra.basis (DihedralGroup m) k),
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (DihedralGroup (2 * m)) k),
    DihedralGroup.card, DihedralGroup.card] at hrn; omega
/-- The Hopf ideal $\langle 1 - r^m \rangle$ is contained in $(k[D_{2m}])^\perp$ whenever
$2 \cdot (2m) \neq 0$ in $k$. -/
theorem evenDihedralIdeal_le_killingRadical {k : Type*} [Field k] {m : ℕ}
    (h2n : 2 * ((2 * m : ℕ) : k) ≠ 0) :
    (evenDihedralIdeal k m).restrictScalars k ≤
      killingRadical k (MonoidAlgebra k (DihedralGroup (2 * m))) := by
  have h2 : (2 : k) ≠ 0 := left_ne_zero_of_mul h2n
  have h2m : ((2 * m : ℕ) : k) ≠ 0 := right_ne_zero_of_mul h2n
  have : NeZero m := ⟨by rintro rfl; simp at h2m⟩
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  intro a ha; rw [Submodule.restrictScalars_mem, mem_evenDihedralIdeal_iff] at ha
  obtain ⟨har, hasr⟩ := ha
  have hsum_zero (f : ZMod (2 * m) → k) (hf : ∀ j, f j + f (j + (m : ZMod (2 * m))) = 0) :
      (∑ i, f i) = 0 := by
    have hs : (∑ j, (f j + f (j + (m : ZMod (2 * m))))) = 0 := Finset.sum_eq_zero fun j _ ↦ hf j
    have hsh : (∑ j, f (j + (m : ZMod (2 * m)))) = ∑ i, f i :=
      Equiv.sum_comp (Equiv.addRight (m : ZMod (2 * m))) f
    rw [Finset.sum_add_distrib, hsh] at hs
    exact (mul_eq_zero.mp (by linear_combination hs : 2 * ∑ i, f i = 0)).resolve_left h2
  rw [mem_killingRadical_dihedral_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [killingForm_dihedral_r, twoTorsion_even, Finset.sum_pair r_half_ne_zero.symm, add_zero,
      har j, hsum_zero _ har, hsum_zero _ hasr]; ring
  · rw [killingForm_dihedral_sr, twoTorsion_even, Finset.sum_pair r_half_ne_zero.symm, add_zero,
      hasr j, hsum_zero _ har, hsum_zero _ hasr]; ring

/-- Over any field $k$ with $2 \cdot (2m) \neq 0$ in $k$, $(k[D_{2m}])^\perp =
\langle 1 - r^m \rangle$ iff $(m : k) - 1 \neq 0$ and $(m : k) + 3 \neq 0$. -/
theorem killingRadical_dihedral_even_eq_ideal_iff {k : Type*} [Field k] {m : ℕ}
    (h2n : 2 * ((2 * m : ℕ) : k) ≠ 0) :
    killingRadical k (MonoidAlgebra k (DihedralGroup (2 * m))) =
        (evenDihedralIdeal k m).restrictScalars k ↔
      (m : k) - 1 ≠ 0 ∧ (m : k) + 3 ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := left_ne_zero_of_mul h2n
  have h2m_nat : ((2 * m : ℕ) : k) ≠ 0 := right_ne_zero_of_mul h2n
  have h2m : (2 * (m : k)) ≠ 0 := by simpa [Nat.cast_mul] using h2m_nat
  have hm_k : (m : k) ≠ 0 := right_ne_zero_of_mul h2m
  have : NeZero m := ⟨by rintro rfl; simp at hm_k⟩
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hcard : ((twoTorsion (2 * m)).card : k) = 2 := by
    rw [twoTorsion_even, Finset.card_pair r_half_ne_zero.symm]; norm_num
  have hid_ne (heq : killingRadical k (MonoidAlgebra k (DihedralGroup (2 * m))) =
      (evenDihedralIdeal k m).restrictScalars k) (s : k) (hs : s * s = 1)
      (he : (1 : k) + (m : k) + 2 * s = 0) : False := by
    have hw := dihedralSignElem_mem_killingRadical (R := k) (n := 2 * m) hs
      (by rw [hcard]; push_cast; linear_combination 4 * (m : k) * he)
    rw [heq, Submodule.restrictScalars_mem, mem_evenDihedralIdeal_iff] at hw; have h11 := hw.1 0
    rw [dihedralSignElem_coeff_r, dihedralSignElem_coeff_r, one_add_one_eq_two] at h11; exact h2 h11
  refine ⟨fun heq ↦ ⟨fun hm1 ↦ hid_ne heq (-1) (by ring) (by linear_combination hm1),
    fun hm3 ↦ hid_ne heq 1 (by ring) (by linear_combination hm3)⟩, fun ⟨hm1, hm3⟩ ↦ ?_⟩
  apply le_antisymm _ (evenDihedralIdeal_le_killingRadical h2n)
  intro a ha; obtain ⟨har, hasr⟩ := mem_killingRadical_dihedral_iff.mp ha
  have h4m : (4 * (m : k)) ≠ 0 :=
    (show (4 * (m : k)) = 2 * (2 * (m : k)) by ring) ▸ mul_ne_zero h2 h2m
  have hshift_r : (∑ j : ZMod (2 * m), a.coeff (.r (j + (m : ZMod (2 * m))))) =
      ∑ i : ZMod (2 * m), a.coeff (.r i) :=
    Equiv.sum_comp (Equiv.addRight (m : ZMod (2 * m))) fun i ↦ a.coeff (.r i)
  have hshift_sr : (∑ j : ZMod (2 * m), a.coeff (.sr (j + (m : ZMod (2 * m))))) =
      ∑ i : ZMod (2 * m), a.coeff (.sr i) :=
    Equiv.sum_comp (Equiv.addRight (m : ZMod (2 * m))) fun i ↦ a.coeff (.sr i)
  have hsum_r : (4 * (m : k)) * (((m : k) + 1) * (∑ i : ZMod (2 * m), a.coeff (.r i)) +
      2 * ∑ i : ZMod (2 * m), a.coeff (.sr i)) = 0 := by
    have hs : (∑ j : ZMod (2 * m), killingForm k _ a (MonoidAlgebra.single (.r (-j)) 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ har j
    simp_rw [killingForm_dihedral_r, hcard, twoTorsion_even,
      Finset.sum_pair r_half_ne_zero.symm, add_zero] at hs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      hshift_r] at hs
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
    push_cast at hs; linear_combination hs
  have hsum_sr : (4 * (m : k)) * (2 * (∑ i : ZMod (2 * m), a.coeff (.r i)) +
      ((m : k) + 1) * ∑ i : ZMod (2 * m), a.coeff (.sr i)) = 0 := by
    have hs : (∑ j : ZMod (2 * m), killingForm k _ a (MonoidAlgebra.single (.sr j) 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hasr j
    simp_rw [killingForm_dihedral_sr, hcard, twoTorsion_even,
      Finset.sum_pair r_half_ne_zero.symm, add_zero] at hs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      hshift_sr] at hs
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
    push_cast at hs; linear_combination hs
  obtain ⟨hSr, hSsr⟩ := solve_two_by_two h2 hm1 hm3
    ((mul_eq_zero.mp hsum_r).resolve_left h4m) ((mul_eq_zero.mp hsum_sr).resolve_left h4m)
  rw [Submodule.restrictScalars_mem, mem_evenDihedralIdeal_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hj := har j; rw [killingForm_dihedral_r, twoTorsion_even,
      Finset.sum_pair r_half_ne_zero.symm, add_zero, hSr, hSsr, mul_zero, mul_zero, add_zero,
      add_zero] at hj; exact (mul_eq_zero.mp hj).resolve_left h2m_nat
  · have hj := hasr j; rw [killingForm_dihedral_sr, twoTorsion_even,
      Finset.sum_pair r_half_ne_zero.symm, add_zero, hSr, hSsr, mul_zero, mul_zero, add_zero,
      add_zero] at hj; exact (mul_eq_zero.mp hj).resolve_left h2m_nat

/-- Over any field $k$ of characteristic zero and any $m \ge 2$ (even $n = 2m \ge 4$),
$(k[D_{2m}])^\perp = \langle 1 - r^m \rangle$ and $\dim_k((k[D_{2m}])^\perp) = 2m$. -/
theorem killingRadical_dihedral_even_of_charZero {k : Type*} [Field k] [CharZero k] {m : ℕ}
    (hm2 : 2 ≤ m) :
    killingRadical k (MonoidAlgebra k (DihedralGroup (2 * m))) =
        (evenDihedralIdeal k m).restrictScalars k ∧
      Module.finrank k (killingRadical k (MonoidAlgebra k (DihedralGroup (2 * m)))) = 2 * m := by
  have : NeZero m := ⟨by omega⟩
  have heq : killingRadical k (MonoidAlgebra k (DihedralGroup (2 * m))) =
      (evenDihedralIdeal k m).restrictScalars k := by
    rw [killingRadical_dihedral_even_eq_ideal_iff
      (by exact_mod_cast (by omega : 2 * (2 * m) ≠ 0))]
    exact ⟨fun h1 ↦ absurd (Nat.cast_injective (by push_cast; linear_combination h1 :
        (m : k) = (1 : ℕ))) (by omega),
      fun h3 ↦ absurd (Nat.cast_injective (by push_cast; exact h3 :
        ((m + 3 : ℕ) : k) = (0 : ℕ))) (by omega)⟩
  exact ⟨heq, heq ▸ finrank_evenDihedralIdeal k m⟩

/-- Explicit group-sum element $\sum_{g \in D_4} g \in \mathbb{F}_5[D_4]$. -/
@[expose] noncomputable def evenDihedralCounterexampleElem :
    MonoidAlgebra (ZMod 5) (DihedralGroup 4) :=
  ∑ g : DihedralGroup 4, MonoidAlgebra.single g (1 : ZMod 5)

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma evenDihedral_counterexample_aux (n : ℕ) [NeZero n] (hn : n = 2 * 2) :
    (∑ g : DihedralGroup n, MonoidAlgebra.single g (1 : ZMod 5)) ∈
        killingRadical (ZMod 5) (MonoidAlgebra (ZMod 5) (DihedralGroup n)) ∧
      (∑ g : DihedralGroup n, MonoidAlgebra.single g (1 : ZMod 5)) ∉
        Ideal.span {1 - MonoidAlgebra.single (DihedralGroup.r ((2 : ℕ) : ZMod n)) (1 : ZMod 5)} ∧
      Module.finrank (ZMod 5)
        (killingRadical (ZMod 5) (MonoidAlgebra (ZMod 5) (DihedralGroup n))) ≠ n := by
  subst hn
  have heq : (∑ g : DihedralGroup (2 * 2), MonoidAlgebra.single g (1 : ZMod 5)) =
      dihedralSignElem (ZMod 5) (2 * 2) 1 := by rw [sum_dihedralGroup, dihedralSignElem, one_smul]
  have hmem : (∑ g : DihedralGroup (2 * 2), MonoidAlgebra.single g (1 : ZMod 5)) ∈
      killingRadical (ZMod 5) (MonoidAlgebra (ZMod 5) (DihedralGroup (2 * 2))) := by
    rw [heq]; exact dihedralSignElem_mem_killingRadical (one_mul 1)
      (by rw [twoTorsion_even, Finset.card_pair r_half_ne_zero.symm]; decide)
  have hnot_ideal : (∑ g : DihedralGroup (2 * 2), MonoidAlgebra.single g (1 : ZMod 5)) ∉
      evenDihedralIdeal (ZMod 5) 2 := by
    rw [heq, mem_evenDihedralIdeal_iff (m := 2)]; rintro ⟨hr, _⟩; have h0 := hr 0
    rw [dihedralSignElem_coeff_r, dihedralSignElem_coeff_r] at h0; exact absurd h0 (by decide)
  have hfin_ne : Module.finrank (ZMod 5)
      (killingRadical (ZMod 5) (MonoidAlgebra (ZMod 5) (DihedralGroup (2 * 2)))) ≠ 2 * 2 := by
    intro hfin
    have heqI := Submodule.eq_of_le_of_finrank_eq
      (evenDihedralIdeal_le_killingRadical (k := ZMod 5) (m := 2) (by decide))
      ((finrank_evenDihedralIdeal (ZMod 5) 2).trans hfin.symm)
    exact hnot_ideal ((Submodule.restrictScalars_mem _ _ _).mp (heqI.ge hmem))
  rw [evenDihedralIdeal_def] at hnot_ideal; exact ⟨hmem, hnot_ideal, hfin_ne⟩

/-- Counterexample for even $n \ge 3$ in positive characteristic ($n = 4$, $k = \mathbb{F}_5$). -/
theorem evenDihedralFour_zmodFive_counterexample :
    Even 4 ∧ 3 ≤ 4 ∧ (2 * (4 : ZMod 5)) ≠ 0 ∧
      evenDihedralCounterexampleElem ∈
        killingRadical (ZMod 5) (MonoidAlgebra (ZMod 5) (DihedralGroup 4)) ∧
      evenDihedralCounterexampleElem ∉
        Ideal.span {1 - MonoidAlgebra.single (DihedralGroup.r (2 : ZMod 4)) (1 : ZMod 5)} ∧
      Module.finrank (ZMod 5)
        (killingRadical (ZMod 5) (MonoidAlgebra (ZMod 5) (DihedralGroup 4))) ≠ 4 :=
  ⟨⟨2, rfl⟩, by decide, by decide, evenDihedral_counterexample_aux 4 rfl⟩
end EvenDihedral

end Papers.arxiv_2201_10710
