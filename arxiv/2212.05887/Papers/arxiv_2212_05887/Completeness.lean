module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v2,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2212_05887.ConicsSidon

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Papers.arxiv_2212_05887.CurveLemmas

/-!
# Completeness of Non-Divisible Conic Sidon Sets Over $\mathbb{F}_{2^m}$

Formalizes Sections 6 and 7 (`sec:completeness`, `sec:proof`) of `arXiv:2212.05887v2`
(`apn_sidon_dist5.tex`, lines 474–547): Proposition `pr:completeness`, Theorem 2 (`thm:conics`)
establishing that for `4 ≤ m` ($q = 2^m \ge 16$), hyperbolas (`Even m`) and ellipses (`Odd m`)
are complete Sidon sets in $\mathbb{F}_q^2$, whereas hyperbolas with nucleus (`Odd m`) and
ellipses with nucleus (`Even m`) are complete Sidon sets of size $q$ and $q + 2$ respectively,
together with all small-field remarks (Remark 19(a)–(b) for $m \in \{1, 2, 3\}$) and a concrete
$q = 16$ complete Sidon set witness of size $18$.

## Main declarations

* `Papers.arxiv_2212_05887.hyperbolaSet_exists_three_sum_eq`,
  `Papers.arxiv_2212_05887.hyperbolaSet_not_isSidonSet_insert`: for `16 ≤ Fintype.card F` and
  `p ∉ insert 0 (hyperbolaSet F)`, `p` is the sum of three distinct points of `hyperbolaSet F`
  and `insert p (hyperbolaSet F)` is not Sidon.
* `Papers.arxiv_2212_05887.ellipseSet_exists_three_sum_eq`,
  `Papers.arxiv_2212_05887.ellipseSet_not_isSidonSet_insert`: for any finite field `F` of
  characteristic `2` and `p ∉ insert 0 (ellipseSet γ)`, `p` is the sum of three distinct points of
  `ellipseSet γ` and `insert p (ellipseSet γ)` is not Sidon.
* `Papers.arxiv_2212_05887.isCompleteSidonSet_hyperbolaSet_of_even`: `hyperbolaSet F` is a
  complete Sidon set when `Nat.card F = 2 ^ m` with `4 ≤ m` and `Even m`.
* `Papers.arxiv_2212_05887.isCompleteSidonSet_insert_zero_hyperbolaSet_of_odd`:
  `insert 0 (hyperbolaSet F)` is a complete Sidon set of size `2 ^ m` when `Nat.card F = 2 ^ m`
  with `4 ≤ m` and `Odd m`.
* `Papers.arxiv_2212_05887.isCompleteSidonSet_ellipseSet_of_odd`: `ellipseSet γ` is a complete
  Sidon set when `Nat.card F = 2 ^ m` with `Odd m` (covering all odd `m`, including `4 ≤ m`).
* `Papers.arxiv_2212_05887.isCompleteSidonSet_insert_zero_ellipseSet_of_even`:
  `insert 0 (ellipseSet γ)` is a complete Sidon set of size `2 ^ m + 2` when `Nat.card F = 2 ^ m`
  with `Even m` (covering all even `m`, including `4 ≤ m`).
* `Papers.arxiv_2212_05887.not_isCompleteSidonSet_insert_zero_hyperbolaSet_fin2`,
  `Papers.arxiv_2212_05887.not_isCompleteSidonSet_hyperbolaSet_fin4`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_insert_zero_hyperbolaSet_of_card_eight`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_insert_zero_hyperbolaSet_fin8`: small-$m$
  hyperbola completeness / incompleteness for `m ∈ {1, 2, 3}`.
* `Papers.arxiv_2212_05887.exists_completeSidonSet_ellipse_fin2`,
  `Papers.arxiv_2212_05887.exists_completeSidonSet_ellipse_fin4`,
  `Papers.arxiv_2212_05887.exists_completeSidonSet_ellipse_fin8`: small-$m$ ellipse
  completeness and parity-clarification witnesses for `m ∈ {1, 2, 3}`.
* `Papers.arxiv_2212_05887.exists_completeSidonSet_card_eighteen_fin16`: concrete witness in
  $\mathbb{F}_{16} \times \mathbb{F}_{16} \cong \mathbb{F}_2^8$ of a complete Sidon set of size
  `18`.

## Source correspondence

* Proposition `pr:completeness` (`apn_sidon_dist5.tex`, lines 474–532):
  `hyperbolaSet_exists_three_sum_eq`, `hyperbolaSet_not_isSidonSet_insert`,
  `ellipseSet_exists_three_sum_eq`, `ellipseSet_not_isSidonSet_insert`.
* Theorem `thm:conics` (`apn_sidon_dist5.tex`, lines 148–154, 537–539):
  `isCompleteSidonSet_hyperbolaSet_of_even`,
  `isCompleteSidonSet_insert_zero_hyperbolaSet_of_odd`,
  `isCompleteSidonSet_ellipseSet_of_odd`,
  `isCompleteSidonSet_insert_zero_ellipseSet_of_even`.
* Section 7 Remark 19(a) (`apn_sidon_dist5.tex`, line 543):
  `exists_completeSidonSet_ellipse_fin2`, `exists_completeSidonSet_ellipse_fin4`,
  `exists_completeSidonSet_ellipse_fin8`.
* Section 7 Remark 19(b) (`apn_sidon_dist5.tex`, line 544):
  `not_isCompleteSidonSet_insert_zero_hyperbolaSet_fin2`,
  `not_isCompleteSidonSet_hyperbolaSet_fin4`,
  `isCompleteSidonSet_insert_zero_hyperbolaSet_of_card_eight`,
  `isCompleteSidonSet_insert_zero_hyperbolaSet_fin8`.

## Formalization Notes

* Section 7 Remark 19(a) (`apn_sidon_dist5.tex`, line 543) states that for an ellipse $C$ with
  $m \le 3$, "$|C|$ (if $m = 2$) or $|C \cup \{N\}|$ (if $m = 1, 3$) is $3$, $6$ or $9$". The
  parities are inverted relative to Theorem `thm:conics` and Proposition `pr:conicsidon`: since
  $|C| = 2^m + 1$, for odd $m \in \{1, 3\}$ we have $3 \mid |C|$ and $|C| \in \{3, 9\}$ is a
  complete Sidon set while $C \cup \{N\}$ (size $4, 10$) is not a Sidon set
  (`exists_completeSidonSet_ellipse_fin2`, `exists_completeSidonSet_ellipse_fin8`), whereas for
  even $m = 2$, $|C| = 5$ is not complete and $C \cup \{N\}$ of size $6$ is a complete Sidon set
  (`exists_completeSidonSet_ellipse_fin4`).
-/

public section

namespace Papers.arxiv_2212_05887

open Finset Function Polynomial

section DivisibilityHelpers

private lemma three_dvd_two_pow_sub_one_iff (m : ℕ) : 3 ∣ 2 ^ m - 1 ↔ Even m := by
  have hmod : ∀ k : ℕ, 2 ^ k % 3 = if Even k then 1 else 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1]
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1]
  have hge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : (2 ^ m - 1) % 3 = (2 ^ m % 3 + 2) % 3 := by omega
  rw [h1, hmod m]
  by_cases hm : Even m <;> simp [hm]

private lemma three_dvd_two_pow_add_one_iff (m : ℕ) : 3 ∣ 2 ^ m + 1 ↔ Odd m := by
  have hmod : ∀ k : ℕ, 2 ^ k % 3 = if Even k then 1 else 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1]
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod m]
  by_cases hm : Even m
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
    simp [hm, hno]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    simp [hm, hodd]

private lemma exists_three_sum_eq_implies_not_isSidonSet_insert
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Set V} {p : V} (hp_not : p ∉ S)
    (hsum : ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = p) :
    ¬ IsSidonSet (insert p S) := by
  intro hSidon
  obtain ⟨p₁, hp1, p₂, hp2, p₃, hp3, h12, h13, h23, hadd⟩ := hsum
  have hcard : 3 ≤ ({p₁, p₂, p₃, p} : Set V).ncard := by
    classical
    have hp1_ne : p₁ ≠ p := fun h ↦ hp_not (h ▸ hp1)
    have hp2_ne : p₂ ≠ p := fun h ↦ hp_not (h ▸ hp2)
    have hp3_ne : p₃ ≠ p := fun h ↦ hp_not (h ▸ hp3)
    have hcoe : (({p₁, p₂, p₃, p} : Finset V) : Set V) = {p₁, p₂, p₃, p} := by simp
    rw [← hcoe, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp [h12, h13, hp1_ne]),
      Finset.card_insert_of_notMem (by simp [h23, hp2_ne]),
      Finset.card_pair hp3_ne]
    omega
  have heq : p₁ + p₂ = p₃ + p := by
    calc p₁ + p₂ = p₁ + p₂ + (p₃ + p₃) := by rw [ZModModule.add_self, add_zero]
      _ = (p₁ + p₂ + p₃) + p₃ := by abel
      _ = p + p₃ := by rw [hadd]
      _ = p₃ + p := add_comm p p₃
  exact (isSidonSet_def _).mp hSidon (Set.mem_insert_of_mem p hp1) (Set.mem_insert_of_mem p hp2)
    (Set.mem_insert_of_mem p hp3) (Set.mem_insert p S) hcard heq

end DivisibilityHelpers

section PropositionCompleteness

private lemma hyperbolaAction_transport_three_sum {F : Type*} [Field F]
    {p : F × F} (hp0 : p ≠ (0, 0))
    (q₁ q₂ q₃ : F × F) (hq1 : q₁ ∈ hyperbolaSet F) (hq2 : q₂ ∈ hyperbolaSet F)
    (hq3 : q₃ ∈ hyperbolaSet F) (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hprod : (q₁ + q₂ + q₃).1 * (q₁ + q₂ + q₃).2 = p.1 * p.2)
    (hzero : p.1 * p.2 = 0 →
      ((q₁ + q₂ + q₃).1 = 0 ↔ p.1 = 0) ∧ ((q₁ + q₂ + q₃).2 = 0 ↔ p.2 = 0)) :
    ∃ p₁ ∈ hyperbolaSet F, ∃ p₂ ∈ hyperbolaSet F, ∃ p₃ ∈ hyperbolaSet F,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = p := by
  let qsum := q₁ + q₂ + q₃
  have hg_ex : ∃ g : Fˣ, hyperbolaAction g qsum = p := by
    by_cases hs0 : p.1 * p.2 = 0
    · obtain ⟨hz1, hz2⟩ := hzero hs0
      rcases mul_eq_zero.mp hs0 with hp10 | hp20
      · have hp2_ne : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext hp10 h)
        have hq1_0 : qsum.1 = 0 := hz1.mpr hp10
        have hq2_ne : qsum.2 ≠ 0 := fun h ↦ hp2_ne (hz2.mp h)
        exact (hyperbolaGroup_zeroLevel_orbits F).2.1 qsum p ⟨hq1_0, hq2_ne⟩ ⟨hp10, hp2_ne⟩
      · have hp1_ne : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h hp20)
        have hq2_0 : qsum.2 = 0 := hz2.mpr hp20
        have hq1_ne : qsum.1 ≠ 0 := fun h ↦ hp1_ne (hz1.mp h)
        exact (hyperbolaGroup_zeroLevel_orbits F).2.2 qsum p ⟨hq1_ne, hq2_0⟩ ⟨hp1_ne, hp20⟩
    · exact hyperbolaGroup_levelSet_orbit hs0 qsum hprod p rfl
  obtain ⟨g, hg⟩ := hg_ex
  have hlin : ∀ a b, hyperbolaAction g (a + b) = hyperbolaAction g a + hyperbolaAction g b :=
    fun a b ↦ by ext <;> simp [hyperbolaAction_apply, mul_add]
  have hg_inj : Function.Injective (hyperbolaAction g) := fun a b hab ↦ by
    have h1 := congrArg (hyperbolaAction g⁻¹) hab
    simpa [← hyperbolaAction_mul, hyperbolaAction_one] using h1
  refine ⟨hyperbolaAction g q₁, ?_, hyperbolaAction g q₂, ?_, hyperbolaAction g q₃, ?_,
    fun h ↦ h12 (hg_inj h), fun h ↦ h13 (hg_inj h), fun h ↦ h23 (hg_inj h), ?_⟩
  · rw [mem_hyperbolaSet_iff]
    exact (hyperbolaAction_preserves_quad g q₁).trans (mem_hyperbolaSet_iff.mp hq1)
  · rw [mem_hyperbolaSet_iff]
    exact (hyperbolaAction_preserves_quad g q₂).trans (mem_hyperbolaSet_iff.mp hq2)
  · rw [mem_hyperbolaSet_iff]
    exact (hyperbolaAction_preserves_quad g q₃).trans (mem_hyperbolaSet_iff.mp hq3)
  · calc hyperbolaAction g q₁ + hyperbolaAction g q₂ + hyperbolaAction g q₃
        = hyperbolaAction g (q₁ + q₂ + q₃) := by rw [← hlin, ← hlin]
      _ = p := hg

private lemma hyperbolaSet_exists_three_sum_eq_of_mul_eq_zero
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (h5 : 5 ≤ Fintype.card F) {p : F × F} (hp0 : p ≠ (0, 0)) (hs0 : p.1 * p.2 = 0) :
    ∃ p₁ ∈ hyperbolaSet F, ∃ p₂ ∈ hyperbolaSet F, ∃ p₃ ∈ hyperbolaSet F,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = p := by
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hex_x : ∃ x : F, x ≠ 0 ∧ x ≠ 1 ∧ x ^ 2 + x + 1 ≠ 0 := by
    let bad : Finset F := ({0, 1} : Finset F) ∪ ((X ^ 2 + X + 1 : F[X]).roots.toFinset)
    have hpoly_ne : (X ^ 2 + X + 1 : F[X]) ≠ 0 := by
      have hdeg : (X ^ 2 + X + 1 : F[X]).natDegree = 2 := by compute_degree!
      intro h0; rw [h0, natDegree_zero] at hdeg; omega
    have hbad_le : #bad ≤ 4 := by
      calc #bad ≤ #({0, 1} : Finset F) + #(X ^ 2 + X + 1 : F[X]).roots.toFinset :=
            Finset.card_union_le _ _
        _ ≤ 2 + (X ^ 2 + X + 1 : F[X]).roots.card :=
            Nat.add_le_add Finset.card_le_two (Multiset.toFinset_card_le _)
        _ ≤ 2 + (X ^ 2 + X + 1 : F[X]).natDegree :=
            Nat.add_le_add_left (Polynomial.card_roots' _) 2
        _ ≤ 2 + 2 := Nat.add_le_add_left (by compute_degree!) 2
        _ = 4 := rfl
    have hlt : #bad < #(Finset.univ : Finset F) := by
      rw [Finset.card_univ]; omega
    obtain ⟨x, -, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [bad, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_add, eval_pow, eval_X,
      eval_one, not_or] at hx_not
    exact ⟨x, hx_not.1.1, hx_not.1.2, hx_not.2⟩
  obtain ⟨x, hx0, hx1, hxquad⟩ := hex_x
  let y : F := x + 1
  have hy0 : y ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
  have hxy : x ≠ y := fun h ↦
    one_ne_zero (add_left_cancel (by simpa [y] using h.symm : x + 1 = x + 0))
  have hy1 : y ≠ 1 := fun h ↦
    hx0 (add_right_cancel (by simpa [y] using h : x + 1 = 0 + 1))
  have hx1_ne : x + 1 ≠ 0 := hy0
  have hsum_inv : x⁻¹ + y⁻¹ + 1 ≠ 0 := by
    have hid : x * (x + 1) * (x⁻¹ + (x + 1)⁻¹ + 1) = (x ^ 2 + x + 1) + 2 * x := by
      field_simp [hx0, hx1_ne]; ring
    intro h0; apply hxquad
    change x⁻¹ + (x + 1)⁻¹ + 1 = 0 at h0
    rw [h0, mul_zero, h2, zero_mul, add_zero] at hid
    exact hid.symm
  have hsum1 : x + y + 1 = 0 := by
    dsimp only [y]
    calc x + (x + 1) + 1 = (x + x) + (1 + 1) := by ring
      _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  rcases mul_eq_zero.mp hs0 with hp10 | hp20
  · have hp2_ne : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext hp10 h)
    refine hyperbolaAction_transport_three_sum hp0 (x, x⁻¹) (y, y⁻¹) (1, 1)
      (by simp [hx0]) (by simp [hy0]) (by simp)
      (fun h ↦ hxy (congrArg Prod.fst h)) (fun h ↦ hx1 (congrArg Prod.fst h))
      (fun h ↦ hy1 (congrArg Prod.fst h)) ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, hsum1, zero_mul, hs0]
    · intro _
      refine ⟨⟨fun _ ↦ hp10, fun _ ↦ hsum1⟩,
        ⟨fun h ↦ (hsum_inv h).elim, fun h ↦ (hp2_ne h).elim⟩⟩
  · have hp1_ne : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h hp20)
    refine hyperbolaAction_transport_three_sum hp0 (x⁻¹, x) (y⁻¹, y) (1, 1)
      (by simp [hx0]) (by simp [hy0]) (by simp)
      (fun h ↦ hxy (inv_injective (congrArg Prod.fst h)))
      (fun h ↦ hx1 (inv_injective (by simpa using congrArg Prod.fst h)))
      (fun h ↦ hy1 (inv_injective (by simpa using congrArg Prod.fst h))) ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, hsum1, mul_zero, hs0]
    · intro _
      refine ⟨⟨fun h ↦ (hsum_inv h).elim, fun h ↦ (hp1_ne h).elim⟩,
        ⟨fun _ ↦ hp20, fun _ ↦ hsum1⟩⟩

/-- Over any finite field `F` of characteristic `2` with `16 ≤ Fintype.card F`, every point
`p ∉ insert 0 (hyperbolaSet F)` is the sum of three distinct points of `hyperbolaSet F`. -/
theorem hyperbolaSet_exists_three_sum_eq {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (h16 : 16 ≤ Fintype.card F) {p : F × F} (hp : p ∉ insert (0 : F × F) (hyperbolaSet F)) :
    ∃ p₁ ∈ hyperbolaSet F, ∃ p₂ ∈ hyperbolaSet F, ∃ p₃ ∈ hyperbolaSet F,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = p := by
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hp0 : p ≠ (0, 0) := fun h ↦ hp (by simp [h])
  have hpH : p.1 * p.2 ≠ 1 := fun h ↦ hp (Set.mem_insert_of_mem _ (mem_hyperbolaSet_iff.mpr h))
  by_cases hs0 : p.1 * p.2 = 0
  · exact hyperbolaSet_exists_three_sum_eq_of_mul_eq_zero (by omega : 5 ≤ Fintype.card F) hp0 hs0
  · let s : F := p.1 * p.2
    have hsc0 : s + 1 ≠ 0 := fun h ↦ hpH (CharTwo.add_eq_zero.mp h)
    have hsc1 : s + 1 ≠ 1 := fun h ↦ hs0 (add_right_cancel (by simpa using h : s + 1 = 0 + 1))
    obtain ⟨x, y, hx0, hy0, hxy, hx1, hy1, hcurve⟩ :=
      exists_hyperbola_completeness_sol_distinct h16 hsc0 hsc1
    refine hyperbolaAction_transport_three_sum hp0 (x, x⁻¹) (y, y⁻¹) (1, 1)
      (by simp [hx0]) (by simp [hy0]) (by simp)
      (fun h ↦ hxy (congrArg Prod.fst h)) (fun h ↦ hx1 (congrArg Prod.fst h))
      (fun h ↦ hy1 (congrArg Prod.fst h)) ?_ (fun h ↦ (hs0 h).elim)
    have hid : x * y * ((x + y + 1) * (x⁻¹ + y⁻¹ + 1) - s) =
        (x ^ 2 * y + x * y ^ 2 + (s + 1) * x * y + x ^ 2 + y ^ 2 + x + y) +
          2 * (x * y - s * x * y) := by
      field_simp [hx0, hy0]; ring
    rw [hcurve, zero_add, h2, zero_mul] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (mul_ne_zero hx0 hy0))

/-- Over any finite field `F` of characteristic `2` with `16 ≤ Fintype.card F`, adjoining any
point `p ∉ insert 0 (hyperbolaSet F)` to `hyperbolaSet F` destroys the Sidon property. -/
theorem hyperbolaSet_not_isSidonSet_insert {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (h16 : 16 ≤ Fintype.card F) {p : F × F} (hp : p ∉ insert (0 : F × F) (hyperbolaSet F)) :
    ¬ IsSidonSet (insert p (hyperbolaSet F)) := by
  let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
  exact exists_three_sum_eq_implies_not_isSidonSet_insert
    (fun h ↦ hp (Set.mem_insert_of_mem _ h)) (hyperbolaSet_exists_three_sum_eq h16 hp)

/-- Over any finite field `F` of characteristic `2` and `γ : F` such that `X ^ 2 + γ X + 1` is
irreducible, every point `p ∉ insert 0 (ellipseSet γ)` is the sum of three distinct points of
`ellipseSet γ`. -/
theorem ellipseSet_exists_three_sum_eq {F : Type*} [Field F] [Finite F] [CharP F 2]
    {γ : F} (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X]))
    {p : F × F} (hp : p ∉ insert (0 : F × F) (ellipseSet γ)) :
    ∃ p₁ ∈ ellipseSet γ, ∃ p₂ ∈ ellipseSet γ, ∃ p₃ ∈ ellipseSet γ,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = p := by
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hp0 : p ≠ (0, 0) := fun h ↦ hp (by simp [h])
  have hpE : p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 ≠ 1 :=
    fun h ↦ hp (Set.mem_insert_of_mem _ (mem_ellipseSet_iff.mpr h))
  let s : F := p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2
  have hs0 : s ≠ 0 := fun h ↦ by
    have hmem : p ∈ ({q : F × F | q.1 ^ 2 + γ * q.1 * q.2 + q.2 ^ 2 = 0} : Set _) := h
    rw [ellipseGroup_zeroLevel_eq_singleton hγ, Set.mem_singleton_iff] at hmem
    exact hp0 hmem
  have hs_plus_1 : s + 1 ≠ 0 := fun h ↦ hpE (CharTwo.add_eq_zero.mp h)
  have hγ0 : γ ≠ 0 := fun h0 ↦
    quad_ne_zero_of_irreducible hγ 1 (by rw [h0]; simpa [zero_mul] using CharTwo.add_self_eq_zero 1)
  let c : F := γ ^ 3 / (s + 1)
  have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero 3 hγ0) hs_plus_1
  have hcγ : c ≠ γ ^ 3 := fun h ↦ by
    have heq1 : s + 1 = 1 := (mul_left_cancel₀ (pow_ne_zero 3 hγ0) (calc
      γ ^ 3 * 1 = γ ^ 3 := mul_one _
      _ = (γ ^ 3 / (s + 1)) * (s + 1) := (div_mul_cancel₀ _ hs_plus_1).symm
      _ = γ ^ 3 * (s + 1) := by rw [show γ ^ 3 / (s + 1) = γ ^ 3 from h])).symm
    exact hs0 (add_right_cancel (by simpa using heq1 : s + 1 = 0 + 1))
  obtain ⟨x, y, hxy, hcurve⟩ := exists_ellipse_completeness_sol hγ hc0 hcγ
  let q₁ : F × F := ellipseParamMap γ x
  let q₂ : F × F := ellipseParamMap γ y
  let q₃ : F × F := (0, 1)
  have hq1_mem : q₁ ∈ ellipseSet γ := ellipseParamMap_mem hγ x
  have hq2_mem : q₂ ∈ ellipseSet γ := ellipseParamMap_mem hγ y
  have hq3_mem : q₃ ∈ ellipseSet γ := by simp [q₃, mem_ellipseSet_iff]
  have hq12 : q₁ ≠ q₂ := fun h ↦ hxy (Option.some.inj ((ellipseSetEquivOption hγ).injective
    (Subtype.ext (by
      rw [ellipseSetEquivOption_apply_some, ellipseSetEquivOption_apply_some]; exact h))))
  have hq13 : q₁ ≠ q₃ := fun h ↦ div_ne_zero hγ0 (quad_ne_zero_of_irreducible hγ x)
    (by simpa [q₁, q₃, ellipseParamMap_def] using congrArg Prod.fst h)
  have hq23 : q₂ ≠ q₃ := fun h ↦ div_ne_zero hγ0 (quad_ne_zero_of_irreducible hγ y)
    (by simpa [q₂, q₃, ellipseParamMap_def] using congrArg Prod.fst h)
  let Qx : F := x ^ 2 + γ * x + 1
  let Qy : F := y ^ 2 + γ * y + 1
  have hQx0 : Qx ≠ 0 := quad_ne_zero_of_irreducible hγ x
  have hQy0 : Qy ≠ 0 := quad_ne_zero_of_irreducible hγ y
  let A : F := (q₁ + q₂ + q₃).1
  let B : F := (q₁ + q₂ + q₃).2
  have hA : A = (γ * Qx + γ * Qy) / (Qx * Qy) := by
    have hA_eq : A = γ / Qx + γ / Qy + 0 := by simp [A, q₁, q₂, q₃, ellipseParamMap_def, Qx, Qy]
    rw [hA_eq, add_zero]; field_simp [hQx0, hQy0]; ring
  have hB : B = ((y ^ 2 + 1) * Qx + γ * x * Qy) / (Qx * Qy) := by
    have hB_eq : B = (x ^ 2 + 1) / Qx + (y ^ 2 + 1) / Qy + 1 := by
      simp [B, q₁, q₂, q₃, ellipseParamMap_def, Qx, Qy]
    rw [hB_eq]; field_simp [hQx0, hQy0]
    have hid : (x ^ 2 + 1) * Qy + (y ^ 2 + 1) * Qx + Qx * Qy -
        ((y ^ 2 + 1) * Qx + γ * x * Qy) = 2 * ((x ^ 2 + 1) * Qy) := by
      dsimp only [Qx]; ring
    rw [h2, zero_mul, sub_eq_zero] at hid
    linear_combination hid
  have hQ_num : (γ * Qx + γ * Qy) ^ 2 + γ * (γ * Qx + γ * Qy) * ((y ^ 2 + 1) * Qx + γ * x * Qy) +
      ((y ^ 2 + 1) * Qx + γ * x * Qy) ^ 2 = Qx * Qy * (Qx * Qy + γ ^ 3 * (x + y)) := by
    have hsq_add : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := CharTwo.add_sq
    have hV : (y ^ 2 + 1) * Qx + γ * x * Qy = Qx * Qy + γ * (y * Qx + x * Qy) := by
      have hid : (y ^ 2 + 1) * Qx + γ * x * Qy - (Qx * Qy + γ * (y * Qx + x * Qy)) =
          -2 * (γ * y * Qx) := by dsimp only [Qy]; ring
      rw [h2, neg_zero, zero_mul, sub_eq_zero] at hid; exact hid
    have hU : γ * Qx + γ * Qy = γ * (Qx + Qy) := by ring
    have hcomb1 : Qx + Qy = x ^ 2 + y ^ 2 + γ * (x + y) := by
      have hid : Qx + Qy - (x ^ 2 + y ^ 2 + γ * (x + y)) = 2 * 1 := by dsimp only [Qx, Qy]; ring
      rw [h2, zero_mul, sub_eq_zero] at hid; exact hid
    have hcomb2 : y * Qx + x * Qy = (x + y) * (x * y + 1) := by
      have hid : y * Qx + x * Qy - (x + y) * (x * y + 1) = 2 * (γ * x * y) := by
        dsimp only [Qx, Qy]; ring
      rw [h2, zero_mul, sub_eq_zero] at hid; exact hid
    have hcomb1_sq : (Qx + Qy) ^ 2 = (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 + γ ^ 2) := by
      rw [hcomb1, hsq_add, hsq_add (x ^ 2) (y ^ 2), mul_pow, hsq_add x y]
      have hid : x ^ 2 * x ^ 2 + y ^ 2 * y ^ 2 + γ ^ 2 * (x ^ 2 + y ^ 2) -
          (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 + γ ^ 2) = -2 * (x ^ 2 * y ^ 2) := by ring
      rw [h2, neg_zero, zero_mul, sub_eq_zero] at hid; linear_combination hid
    have hcomb2_sq : (y * Qx + x * Qy) ^ 2 = (x ^ 2 + y ^ 2) * (x ^ 2 * y ^ 2 + 1) := by
      rw [hcomb2, mul_pow, hsq_add x y, hsq_add (x * y) 1, mul_pow, one_pow]
    have hfact1 : (Qx + Qy) ^ 2 + (y * Qx + x * Qy) ^ 2 =
        (x ^ 2 + y ^ 2) * ((x ^ 2 + 1) * (y ^ 2 + 1) + γ ^ 2) := by
      rw [hcomb1_sq, hcomb2_sq]; ring
    have hQxQy : Qx * Qy =
        (x ^ 2 + 1) * (y ^ 2 + 1) + γ * (x * (y ^ 2 + 1) + y * (x ^ 2 + 1) + γ * x * y) := by
      dsimp only [Qx, Qy]; ring
    have hfact2 : (x ^ 2 + y ^ 2) * ((x ^ 2 + 1) * (y ^ 2 + 1)) +
        (Qx + Qy) * (Qx * Qy) =
        γ * (x + y) * (Qx * Qy) +
          γ * (x ^ 2 + y ^ 2) * (x * (y ^ 2 + 1) + y * (x ^ 2 + 1) + γ * x * y) := by
      rw [hcomb1, hQxQy]
      set P := (x ^ 2 + 1) * (y ^ 2 + 1)
      set R := x * (y ^ 2 + 1) + y * (x ^ 2 + 1) + γ * x * y
      have hid : ((x ^ 2 + y ^ 2) * P + (x ^ 2 + y ^ 2 + γ * (x + y)) * (P + γ * R)) -
          (γ * (x + y) * (P + γ * R) + γ * (x ^ 2 + y ^ 2) * R) =
          2 * ((x ^ 2 + y ^ 2) * P) := by ring
      rw [h2, zero_mul, sub_eq_zero] at hid; exact hid
    have hfact3 : γ * (Qx + Qy) * (y * Qx + x * Qy) +
        (x ^ 2 + y ^ 2) * γ ^ 2 +
        γ * (x ^ 2 + y ^ 2) * (x * (y ^ 2 + 1) + y * (x ^ 2 + 1) + γ * x * y) = 0 := by
      have hR : x * (y ^ 2 + 1) + y * (x ^ 2 + 1) + γ * x * y =
          (x + y) * (x * y + 1) + γ * x * y := by ring
      rw [hcomb1, hcomb2, hR]
      have hid1 :
          γ * (x ^ 2 + y ^ 2 + γ * (x + y)) * ((x + y) * (x * y + 1)) +
            (x ^ 2 + y ^ 2) * γ ^ 2 +
            γ * (x ^ 2 + y ^ 2) * ((x + y) * (x * y + 1) + γ * x * y) =
          2 * (γ * (x ^ 2 + y ^ 2) * ((x + y) * (x * y + 1))) +
            γ ^ 2 * ((x + y) ^ 2 * (x * y + 1) + (x ^ 2 + y ^ 2) +
              (x ^ 2 + y ^ 2) * (x * y)) := by ring
      rw [hid1, h2, zero_mul, zero_add, hsq_add x y]
      have hid2 : (x ^ 2 + y ^ 2) * (x * y + 1) + (x ^ 2 + y ^ 2) + (x ^ 2 + y ^ 2) * (x * y) =
          2 * ((x ^ 2 + y ^ 2) * (x * y + 1)) := by ring
      rw [hid2, h2, zero_mul, mul_zero]
    rw [hU, hV, mul_pow, hsq_add (Qx * Qy), mul_pow γ]
    calc γ ^ 2 * (Qx + Qy) ^ 2 + γ * (γ * (Qx + Qy)) * (Qx * Qy + γ * (y * Qx + x * Qy)) +
          ((Qx * Qy) ^ 2 + γ ^ 2 * (y * Qx + x * Qy) ^ 2)
        = (Qx * Qy) ^ 2 + γ ^ 2 * ((Qx + Qy) ^ 2 + (y * Qx + x * Qy) ^ 2 +
            (Qx + Qy) * (Qx * Qy) + γ * (Qx + Qy) * (y * Qx + x * Qy)) := by ring
      _ = (Qx * Qy) ^ 2 + γ ^ 2 * ((x ^ 2 + y ^ 2) * ((x ^ 2 + 1) * (y ^ 2 + 1)) +
            (Qx + Qy) * (Qx * Qy) +
            (γ * (Qx + Qy) * (y * Qx + x * Qy) + (x ^ 2 + y ^ 2) * γ ^ 2)) := by
            rw [hfact1]; ring
      _ = (Qx * Qy) ^ 2 + γ ^ 2 * (γ * (x + y) * (Qx * Qy) +
            (γ * (Qx + Qy) * (y * Qx + x * Qy) + (x ^ 2 + y ^ 2) * γ ^ 2 +
              γ * (x ^ 2 + y ^ 2) * (x * (y ^ 2 + 1) + y * (x ^ 2 + 1) + γ * x * y))) := by
            rw [hfact2]; ring
      _ = (Qx * Qy) ^ 2 + γ ^ 2 * (γ * (x + y) * (Qx * Qy) + 0) := by rw [hfact3]
      _ = Qx * Qy * (Qx * Qy + γ ^ 3 * (x + y)) := by ring
  have hQAB : A ^ 2 + γ * A * B + B ^ 2 = s := by
    rw [hA, hB]
    have hmul_eq :
        ((γ * Qx + γ * Qy) / (Qx * Qy)) ^ 2 +
          γ * ((γ * Qx + γ * Qy) / (Qx * Qy)) * (((y ^ 2 + 1) * Qx + γ * x * Qy) / (Qx * Qy)) +
          (((y ^ 2 + 1) * Qx + γ * x * Qy) / (Qx * Qy)) ^ 2 =
        ((γ * Qx + γ * Qy) ^ 2 + γ * (γ * Qx + γ * Qy) * ((y ^ 2 + 1) * Qx + γ * x * Qy) +
          ((y ^ 2 + 1) * Qx + γ * x * Qy) ^ 2) / (Qx * Qy) ^ 2 := by
      field_simp [hQx0, hQy0]
    rw [hmul_eq, hQ_num]
    have hcurve' : Qx * Qy + γ ^ 3 * (x + y) = s * (Qx * Qy) := by
      have hmul := congrArg (· * (s + 1)) hcurve
      change (Qx * Qy + (γ ^ 3 / (s + 1)) * (x + y)) * (s + 1) = 0 * (s + 1) at hmul
      rw [zero_mul, add_mul, mul_right_comm (γ ^ 3 / (s + 1)),
        div_mul_cancel₀ _ hs_plus_1] at hmul
      have hid : Qx * Qy * (s + 1) + γ ^ 3 * (x + y) =
          (Qx * Qy + γ ^ 3 * (x + y) - s * (Qx * Qy)) + 2 * (s * (Qx * Qy)) := by ring
      rw [hid, h2, zero_mul, add_zero] at hmul
      exact sub_eq_zero.mp hmul
    rw [hcurve']
    field_simp [hQx0, hQy0]
  obtain ⟨g, hg_mem, hg_eq⟩ := ellipseGroup_levelSet_orbit s hs0 (q₁ + q₂ + q₃) p hQAB rfl
  have hlin : ∀ a b, ellipseAction γ g (a + b) = ellipseAction γ g a + ellipseAction γ g b :=
    fun a b ↦ by ext <;> simp [ellipseAction_apply] <;> ring
  have hg_inj : Function.Injective (ellipseAction γ g) := fun a b hab ↦ by
    let ginv : F × F := (g.1 + γ * g.2, g.2)
    have hinv : ∀ z, ellipseAction γ ginv (ellipseAction γ g z) = z := fun z ↦ by
      have hgq := hg_mem; rw [mem_ellipseSet_iff] at hgq
      ext
      · rw [ellipseAction_apply, ellipseAction_apply]
        calc (g.1 + γ * g.2) * (g.1 * z.1 + g.2 * z.2) +
              g.2 * (g.2 * z.1 + (g.1 + γ * g.2) * z.2)
            = z.1 * (g.1 ^ 2 + γ * g.1 * g.2 + g.2 ^ 2) +
                2 * (g.1 * g.2 * z.2 + γ * g.2 ^ 2 * z.2) := by ring
          _ = z.1 := by rw [hgq, mul_one, h2, zero_mul, add_zero]
      · rw [ellipseAction_apply, ellipseAction_apply]
        calc g.2 * (g.1 * z.1 + g.2 * z.2) +
              ((g.1 + γ * g.2) + γ * g.2) * (g.2 * z.1 + (g.1 + γ * g.2) * z.2)
            = z.2 * (g.1 ^ 2 + γ * g.1 * g.2 + g.2 ^ 2) +
                2 * (g.1 * g.2 * z.1 + γ * g.2 ^ 2 * z.1 +
                  γ * g.1 * g.2 * z.2 + γ ^ 2 * g.2 ^ 2 * z.2) := by ring
          _ = z.2 := by rw [hgq, mul_one, h2, zero_mul, add_zero]
    have h1 := congrArg (ellipseAction γ ginv) hab; rwa [hinv a, hinv b] at h1
  refine ⟨ellipseAction γ g q₁, ?_, ellipseAction γ g q₂, ?_, ellipseAction γ g q₃, ?_,
    fun h ↦ hq12 (hg_inj h), fun h ↦ hq13 (hg_inj h), fun h ↦ hq23 (hg_inj h), ?_⟩
  · rw [mem_ellipseSet_iff]
    have hpr := ellipseAction_preserves_quad γ hg_mem q₁
    rw [mem_ellipseSet_iff] at hq1_mem; dsimp only at hpr; rw [hpr, hq1_mem]
  · rw [mem_ellipseSet_iff]
    have hpr := ellipseAction_preserves_quad γ hg_mem q₂
    rw [mem_ellipseSet_iff] at hq2_mem; dsimp only at hpr; rw [hpr, hq2_mem]
  · rw [mem_ellipseSet_iff]
    have hpr := ellipseAction_preserves_quad γ hg_mem q₃
    rw [mem_ellipseSet_iff] at hq3_mem; dsimp only at hpr; rw [hpr, hq3_mem]
  · calc ellipseAction γ g q₁ + ellipseAction γ g q₂ + ellipseAction γ g q₃
        = ellipseAction γ g (q₁ + q₂ + q₃) := by rw [← hlin, ← hlin]
      _ = p := hg_eq

/-- Over any finite field `F` of characteristic `2` and `γ : F` such that `X ^ 2 + γ X + 1` is
irreducible, adjoining any point `p ∉ insert 0 (ellipseSet γ)` to `ellipseSet γ` destroys the
Sidon property. -/
theorem ellipseSet_not_isSidonSet_insert {F : Type*} [Field F] [Finite F] [CharP F 2]
    {γ : F} (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X]))
    {p : F × F} (hp : p ∉ insert (0 : F × F) (ellipseSet γ)) :
    ¬ IsSidonSet (insert p (ellipseSet γ)) := by
  let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
  exact exists_three_sum_eq_implies_not_isSidonSet_insert
    (fun h ↦ hp (Set.mem_insert_of_mem _ h)) (ellipseSet_exists_three_sum_eq hγ hp)

end PropositionCompleteness

section MainTheoremConics

/-- If `F` is a finite field of order `2 ^ m` with `4 ≤ m` and `Even m`, then `hyperbolaSet F` is
a complete Sidon set in `F × F`. -/
theorem isCompleteSidonSet_hyperbolaSet_of_even {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hm4 : 4 ≤ m) (hcard : Nat.card F = 2 ^ m) (heven : Even m) :
    IsCompleteSidonSet (hyperbolaSet F) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
  have h16 : 16 ≤ Fintype.card F := by
    rw [hcard']
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4
  refine isCompleteSidonSet_iff.mpr ⟨isSidonSet_hyperbolaSet, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have h3 : 3 ∣ (hyperbolaSet F).ncard := by
      rw [ncard_hyperbolaSet, hcard']
      exact (three_dvd_two_pow_sub_one_iff m).mpr heven
    intro hS
    exact (isSidonSet_insert_zero_hyperbolaSet_iff.mp hS) h3
  · exact hyperbolaSet_not_isSidonSet_insert h16 (by simpa [Set.mem_insert_iff, hp0] using hp)

/-- If `F` is a finite field of order `2 ^ m` with `4 ≤ m` and `Odd m`, then
`insert 0 (hyperbolaSet F)` is a complete Sidon set of size `2 ^ m` in `F × F`. -/
theorem isCompleteSidonSet_insert_zero_hyperbolaSet_of_odd {F : Type*} [Field F] [Finite F]
    [CharP F 2] {m : ℕ} (hm4 : 4 ≤ m) (hcard : Nat.card F = 2 ^ m) (hodd : Odd m) :
    IsCompleteSidonSet (insert (0 : F × F) (hyperbolaSet F)) ∧
      (insert (0 : F × F) (hyperbolaSet F)).ncard = 2 ^ m := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
  have h16 : 16 ≤ Fintype.card F := by
    rw [hcard']
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4
  have hnot3 : ¬ 3 ∣ (hyperbolaSet F).ncard := by
    rw [ncard_hyperbolaSet, hcard', three_dvd_two_pow_sub_one_iff]
    exact Nat.not_even_iff_odd.mpr hodd
  have h0_not : (0 : F × F) ∉ hyperbolaSet F := by simp [mem_hyperbolaSet_iff]
  have hncard : (insert (0 : F × F) (hyperbolaSet F)).ncard = 2 ^ m := by
    have hge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Set.ncard_insert_of_notMem h0_not, ncard_hyperbolaSet, hcard']
    omega
  refine ⟨isCompleteSidonSet_iff.mpr ⟨isSidonSet_insert_zero_hyperbolaSet_iff.mpr hnot3,
    fun p hp hS ↦ ?_⟩, hncard⟩
  have hmem_sub : insert p (hyperbolaSet F) ⊆ insert p (insert 0 (hyperbolaSet F)) := by
    rintro u (rfl | hu)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hu)
  exact hyperbolaSet_not_isSidonSet_insert h16 hp (hS.mono hmem_sub)

/-- If `F` is a finite field of order `2 ^ m` with `Odd m` and `X ^ 2 + γ X + 1` irreducible over
`F`, then `ellipseSet γ` is a complete Sidon set in `F × F`. -/
theorem isCompleteSidonSet_ellipseSet_of_odd {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) (hodd : Odd m) {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) :
    IsCompleteSidonSet (ellipseSet γ) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
  refine isCompleteSidonSet_iff.mpr ⟨isSidonSet_ellipseSet hγ, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have h3 : 3 ∣ (ellipseSet γ).ncard := by
      rw [ncard_ellipseSet hγ, hcard']
      exact (three_dvd_two_pow_add_one_iff m).mpr hodd
    intro hS
    exact ((isSidonSet_insert_zero_ellipseSet_iff hγ).mp hS) h3
  · exact ellipseSet_not_isSidonSet_insert hγ (by simpa [Set.mem_insert_iff, hp0] using hp)

/-- If `F` is a finite field of order `2 ^ m` with `Even m` and `X ^ 2 + γ X + 1` irreducible over
`F`, then `insert 0 (ellipseSet γ)` is a complete Sidon set of size `2 ^ m + 2` in `F × F`. -/
theorem isCompleteSidonSet_insert_zero_ellipseSet_of_even {F : Type*} [Field F] [Finite F]
    [CharP F 2] {m : ℕ} (hcard : Nat.card F = 2 ^ m) (heven : Even m) {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) :
    IsCompleteSidonSet (insert (0 : F × F) (ellipseSet γ)) ∧
      (insert (0 : F × F) (ellipseSet γ)).ncard = 2 ^ m + 2 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
  have hnot3 : ¬ 3 ∣ (ellipseSet γ).ncard := by
    rw [ncard_ellipseSet hγ, hcard', three_dvd_two_pow_add_one_iff]
    exact Nat.not_odd_iff_even.mpr heven
  have h0_not : (0 : F × F) ∉ ellipseSet γ := by simp [mem_ellipseSet_iff]
  have hncard : (insert (0 : F × F) (ellipseSet γ)).ncard = 2 ^ m + 2 := by
    rw [Set.ncard_insert_of_notMem h0_not, ncard_ellipseSet hγ, hcard']
  refine ⟨isCompleteSidonSet_iff.mpr ⟨(isSidonSet_insert_zero_ellipseSet_iff hγ).mpr hnot3,
    fun p hp hS ↦ ?_⟩, hncard⟩
  have hmem_sub : insert p (ellipseSet γ) ⊆ insert p (insert 0 (ellipseSet γ)) := by
    rintro u (rfl | hu)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hu)
  exact ellipseSet_not_isSidonSet_insert hγ hp (hS.mono hmem_sub)

end MainTheoremConics

section SmallFieldAndWitness

private lemma four_distinct_of_add_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y z w : V} (hcard3 : 3 ≤ ({x, y, z, w} : Set V).ncard) (hsum : x + y = z + w) :
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  have hle2 : ∀ u v : V, ¬ 3 ≤ ({u, v} : Set V).ncard := fun u v h ↦ by
    have hle : ({u, v} : Set V).ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans (by simp)
    omega
  have hcancel : ∀ {u v : V}, u + v = 0 → u = v := fun {u v} h ↦ by
    calc u = u + (v + v) := by rw [ZModModule.add_self, add_zero]
      _ = (u + v) + v := by rw [add_assoc]
      _ = v := by rw [h, zero_add]
  have hxy : x ≠ y := fun h ↦ by
    subst h
    have hzw := hcancel (by simpa [ZModModule.add_self] using hsum.symm : z + w = 0)
    subst hzw
    exact hle2 x z ((by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto :
      ({x, x, z, z} : Set V) = {x, z}) ▸ hcard3)
  have hxz : x ≠ z := fun h ↦ by
    subst h; have hyw := add_left_cancel hsum; subst hyw
    exact hle2 x y ((by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto :
      ({x, y, x, y} : Set V) = {x, y}) ▸ hcard3)
  have hxw : x ≠ w := fun h ↦ by
    subst h; have hyz := add_left_cancel (hsum.trans (add_comm z x)); subst hyz
    exact hle2 x y ((by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto :
      ({x, y, y, x} : Set V) = {x, y}) ▸ hcard3)
  have hyz : y ≠ z := fun h ↦ by
    subst h; exact hxw (add_right_cancel (by rwa [add_comm y w] at hsum))
  have hyw : y ≠ w := fun h ↦ by subst h; exact hxz (add_right_cancel hsum)
  have hzw : z ≠ w := fun h ↦ by
    subst h; exact hxy (hcancel (by simpa [ZModModule.add_self] using hsum : x + y = 0))
  exact ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩

/-- Over `ZMod 2` (`m = 1`), `insert 0 (hyperbolaSet (ZMod 2))` equals `{(0, 0), (1, 1)}`, which
is not a complete Sidon set in `ZMod 2 × ZMod 2` (extending by `(1, 0)` gives a Sidon set of size
`3`). -/
theorem not_isCompleteSidonSet_insert_zero_hyperbolaSet_fin2 :
    ¬ IsCompleteSidonSet (insert (0 : ZMod 2 × ZMod 2) (hyperbolaSet (ZMod 2))) := by
  let _ : Module (ZMod 2) (ZMod 2 × ZMod 2) := (ZMod.algebra (ZMod 2 × ZMod 2) 2).toModule
  rw [isCompleteSidonSet_iff]
  rintro ⟨_, hmax⟩
  have hnot : (1, 0) ∉ insert (0 : ZMod 2 × ZMod 2) (hyperbolaSet (ZMod 2)) := by
    simp [mem_hyperbolaSet_iff]
  refine hmax (1, 0) hnot ?_
  rw [isSidonSet_def]
  intro x hx y hy z hz w hw hcard3 hsum
  have hle3 : ({x, y, z, w} : Set (ZMod 2 × ZMod 2)).ncard ≤ 3 := by
    have hsub : ({x, y, z, w} : Set (ZMod 2 × ZMod 2)) ⊆
        (({(1, 0), (0, 0), (1, 1)} : Finset (ZMod 2 × ZMod 2)) : Set (ZMod 2 × ZMod 2)) := by
      intro u hu
      have hmem : u ∈ insert (1, 0) (insert (0 : ZMod 2 × ZMod 2) (hyperbolaSet (ZMod 2))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      rcases u with ⟨a, b⟩
      simp only [Set.mem_insert_iff, mem_hyperbolaSet_iff] at hmem
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> revert hmem <;> decide
    exact (Set.ncard_le_ncard hsub).trans (by rw [Set.ncard_coe_finset]; decide)
  obtain ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ := four_distinct_of_add_eq hcard3 hsum
  have hc4 : ({x, y, z, w} : Set (ZMod 2 × ZMod 2)).ncard = 4 := by
    have hcoe : (({x, y, z, w} : Finset (ZMod 2 × ZMod 2)) : Set _) = {x, y, z, w} := by simp
    rw [← hcoe, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
      Finset.card_insert_of_notMem (by simp [hyz, hyw]),
      Finset.card_pair hzw]
  omega

/-- Over `GaloisField 2 2` ($\mathbb{F}_4$, `m = 2`), `hyperbolaSet (GaloisField 2 2)` is not a
complete Sidon set: adjoining `(1, 0)` yields a Sidon set of size `4`. -/
theorem not_isCompleteSidonSet_hyperbolaSet_fin4 :
    ¬ IsCompleteSidonSet (hyperbolaSet (GaloisField 2 2)) := by
  classical
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; rfl
  rw [isCompleteSidonSet_iff]
  rintro ⟨_, hmax⟩
  have hnot : ((1 : F), (0 : F)) ∉ hyperbolaSet F := by simp [mem_hyperbolaSet_iff]
  refine hmax (1, 0) hnot ?_
  have hdvd : 3 ∣ Fintype.card Fˣ := by rw [Fintype.card_units, hcard]
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have ha3 : a ^ 3 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have ha3F : (a : F) ^ 3 = 1 := by
    have h := congrArg Units.val ha3; simpa [Units.val_pow_eq_pow_val] using h
  have ha1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ha; omega
  have ha2 : a ^ 2 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h; rw [ha] at hd; omega
  have ha_sum : 1 + (a : F) + (a : F) ^ 2 = 0 := by
    have hmul : ((a : F) - 1) * (1 + (a : F) + (a : F) ^ 2) = 0 := by
      calc ((a : F) - 1) * (1 + (a : F) + (a : F) ^ 2) = (a : F) ^ 3 - 1 := by ring
        _ = 0 := by rw [ha3F, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr fun h ↦ ha1 (Units.ext h))
  let p₁ : F × F := (1, 1)
  let p₂ : F × F := ((a : F), (a : F) ^ 2)
  let p₃ : F × F := ((a : F) ^ 2, (a : F))
  let q : F × F := (1, 0)
  have hp2_mem : p₂ ∈ hyperbolaSet F := by
    rw [mem_hyperbolaSet_iff]; dsimp only [p₂]
    calc (a : F) * (a : F) ^ 2 = (a : F) ^ 3 := by ring
      _ = 1 := ha3F
  have hp3_mem : p₃ ∈ hyperbolaSet F := by
    rw [mem_hyperbolaSet_iff]; dsimp only [p₃]
    calc (a : F) ^ 2 * (a : F) = (a : F) ^ 3 := by ring
      _ = 1 := ha3F
  have h12 : p₁ ≠ p₂ := fun h ↦ ha1 (Units.ext (congrArg Prod.fst h).symm)
  have h13 : p₁ ≠ p₃ := fun h ↦ ha2 (Units.ext (congrArg Prod.fst h).symm)
  have h23 : p₂ ≠ p₃ := fun h ↦ ha1 (Units.ext (by
    have h1 : (a : F) = (a : F) ^ 2 := congrArg Prod.fst h
    exact (mul_left_cancel₀ a.ne_zero
      (by simpa [sq] using h1 : (a : F) * 1 = (a : F) * (a : F))).symm))
  have hH_eq : hyperbolaSet F = (({p₁, p₂, p₃} : Finset (F × F)) : Set (F × F)) := by
    apply (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · simp [p₁]
      · exact hp2_mem
      · exact hp3_mem
    · rw [ncard_hyperbolaSet, hcard, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]
  have hS4 : insert q (hyperbolaSet F) = (({q, p₁, p₂, p₃} : Finset (F × F)) : Set (F × F)) := by
    rw [hH_eq]; simp
  have hsum4 : q + p₁ + p₂ + p₃ ≠ (0, 0) := by
    intro h0
    have hf := congrArg Prod.fst h0
    dsimp only [q, p₁, p₂, p₃, Prod.fst_add] at hf
    have h1 : (1 : F) + (1 + (a : F) + (a : F) ^ 2) = 0 := by linear_combination hf
    rw [ha_sum, add_zero] at h1
    exact one_ne_zero h1
  rw [isSidonSet_def]
  intro x hx y hy z hz w hw hcard3 hsum
  obtain ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ := four_distinct_of_add_eq hcard3 hsum
  have hfin_eq : ({x, y, z, w} : Finset (F × F)) = {q, p₁, p₂, p₃} := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      have hmem : u ∈ insert q (hyperbolaSet F) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      rwa [hS4, Finset.mem_coe] at hmem
    · have hle4 : ({q, p₁, p₂, p₃} : Finset (F × F)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
      have hc4 : ({x, y, z, w} : Finset (F × F)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
          Finset.card_insert_of_notMem (by simp [hyz, hyw]),
          Finset.card_pair hzw]
      omega
  have hsum_fin1 : ∑ u ∈ ({x, y, z, w} : Finset (F × F)), u = x + y + (z + w) := by
    rw [Finset.sum_insert (by simp [hxy, hxz, hxw]),
      Finset.sum_insert (by simp [hyz, hyw]),
      Finset.sum_pair hzw]
    abel
  have hqp1 : q ≠ p₁ := fun h ↦ zero_ne_one (congrArg Prod.snd h)
  have hqp2 : q ≠ p₂ := fun h ↦ by
    have h0 : (0 : F) = (a : F) ^ 2 := congrArg Prod.snd h
    exact pow_ne_zero 2 a.ne_zero h0.symm
  have hqp3 : q ≠ p₃ := fun h ↦ a.ne_zero (congrArg Prod.snd h).symm
  have hsum_fin2 : ∑ u ∈ ({q, p₁, p₂, p₃} : Finset (F × F)), u = q + p₁ + p₂ + p₃ := by
    rw [Finset.sum_insert (by simp [hqp1, hqp2, hqp3]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23]
    abel
  apply hsum4
  rw [← hsum_fin2, ← hfin_eq, hsum_fin1, hsum, ZModModule.add_self]; rfl

private lemma exists_irreducible_quad_unit_const {F : Type*} [Field F] [Finite F] [CharP F 2] :
    ∃ γ : F, Irreducible (X ^ 2 + C γ * X + 1 : F[X]) := by
  let f : F → F := fun t ↦ t ^ 2 + t
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
    have hf1 : f 1 = f 0 := by
      dsimp only [f]
      rw [one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, CharTwo.add_self_eq_zero]
    exact one_ne_zero (hinj hf1)
  have hex_a : ∃ a : F, ∀ t : F, f t ≠ a := by
    by_contra! hsurj
    exact hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  obtain ⟨a, ha⟩ := hex_a
  have ha0 : a ≠ 0 := fun h ↦ ha 0 (by simp [f, h])
  have hsurj_frob : Function.Surjective (frobenius F 2) :=
    Finite.surjective_of_injective (RingHom.injective (frobenius F 2))
  obtain ⟨b, hb2⟩ := hsurj_frob a
  change b ^ 2 = a at hb2
  have hb0 : b ≠ 0 := fun h ↦ ha0 (by rw [← hb2, h, zero_pow (by decide)])
  let γ : F := b⁻¹
  have hγ0 : γ ≠ 0 := inv_ne_zero hb0
  have hno_root : ∀ t : F, t ^ 2 + γ * t + 1 ≠ 0 := fun t ht ↦ by
    refine ha (t / γ) ?_
    dsimp only [f]
    have hid : (t / γ) ^ 2 + (t / γ) + γ⁻¹ ^ 2 = (t ^ 2 + γ * t + 1) / γ ^ 2 := by
      field_simp [hγ0]
    rw [ht, zero_div] at hid
    rw [CharTwo.add_eq_zero.mp hid, show γ⁻¹ = b from inv_inv b, hb2]
  refine ⟨γ, ?_⟩
  set q : F[X] := X ^ 2 + C γ * X + 1
  have hq_deg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hq_deg; omega
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun r s hrs ↦ ?_⟩
  · have hu0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hr0 : r ≠ 0 := fun h0 ↦ hq_ne (by rw [hrs, h0, zero_mul])
    have hs0 : s ≠ 0 := fun h0 ↦ hq_ne (by rw [hrs, h0, mul_zero])
    have hdeg_sum : r.natDegree + s.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hr0 hs0, ← hrs, hq_deg]
    by_cases hr_deg0 : r.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hr_deg0
      have hc0 : c ≠ 0 := fun h0 ↦ hr0 (by simp [h0])
      exact Or.inl (Polynomial.isUnit_C.mpr hc0.isUnit)
    · by_cases hs_deg0 : s.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hs_deg0
        have hc0 : c ≠ 0 := fun h0 ↦ hs0 (by simp [h0])
        exact Or.inr (Polynomial.isUnit_C.mpr hc0.isUnit)
      · have hr1 : r.degree = 1 := by
          rw [Polynomial.degree_eq_natDegree hr0]
          have : r.natDegree = 1 := by omega
          simp [this]
        obtain ⟨t, ht⟩ := Polynomial.exists_root_of_degree_eq_one hr1
        have hqt : Polynomial.eval t q = 0 := by
          rw [hrs, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ht, zero_mul]
        exact (hno_root t (by simpa [q] using hqt)).elim

/-- For any finite field `F` of characteristic `2` with `Nat.card F = 8` (`m = 3`),
`insert 0 (hyperbolaSet F)` is a complete Sidon set of size `8` in `F × F`. -/
theorem isCompleteSidonSet_insert_zero_hyperbolaSet_of_card_eight
    {F : Type*} [Field F] [Finite F] [CharP F 2] (hcard : Nat.card F = 8) :
    IsCompleteSidonSet (insert (0 : F × F) (hyperbolaSet F)) ∧
      (insert (0 : F × F) (hyperbolaSet F)).ncard = 8 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
  have hcard' : Fintype.card F = 8 := by rwa [← Nat.card_eq_fintype_card]
  have h0_not : (0 : F × F) ∉ hyperbolaSet F := by simp [mem_hyperbolaSet_iff]
  have hnot3 : ¬ 3 ∣ (hyperbolaSet F).ncard := by
    rw [ncard_hyperbolaSet, hcard']; decide
  have hncard : (insert (0 : F × F) (hyperbolaSet F)).ncard = 8 := by
    rw [Set.ncard_insert_of_notMem h0_not, ncard_hyperbolaSet, hcard']
  refine ⟨isCompleteSidonSet_iff.mpr ⟨isSidonSet_insert_zero_hyperbolaSet_iff.mpr hnot3,
    fun p hp ↦ ?_⟩, hncard⟩
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hp0 : p ≠ (0, 0) := fun h ↦ hp (by simp [h])
  have hpH : p.1 * p.2 ≠ 1 := fun h ↦ hp (Set.mem_insert_of_mem _ (mem_hyperbolaSet_iff.mpr h))
  by_cases hs0 : p.1 * p.2 = 0
  · obtain ⟨p₁, hp1, p₂, hp2, p₃, hp3, h12, h13, h23, hsum⟩ :=
      hyperbolaSet_exists_three_sum_eq_of_mul_eq_zero (by omega : 5 ≤ Fintype.card F) hp0 hs0
    exact exists_three_sum_eq_implies_not_isSidonSet_insert hp
      ⟨p₁, Set.mem_insert_of_mem _ hp1, p₂, Set.mem_insert_of_mem _ hp2,
        p₃, Set.mem_insert_of_mem _ hp3, h12, h13, h23, hsum⟩
  · let s : F := p.1 * p.2
    have hs7 : s ^ 7 = 1 := by
      have hsub1 : Fintype.card F - 1 = 7 := by rw [hcard']
      rw [← hsub1]
      exact FiniteField.pow_card_sub_one_eq_one s hs0
    have hs1 : s ≠ 1 := hpH
    have hfac : (s ^ 3 + s + 1) * (s ^ 3 + s ^ 2 + 1) = 0 := by
      have hid1 : (s - 1) * (s ^ 6 + s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2 + s + 1) = s ^ 7 - 1 := by
        ring
      have hid2 : (s ^ 3 + s + 1) * (s ^ 3 + s ^ 2 + 1) =
          (s ^ 6 + s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2 + s + 1) + 2 * s ^ 3 := by
        ring
      rw [hs7, sub_self] at hid1
      have h6 : s ^ 6 + s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2 + s + 1 = 0 :=
        (mul_eq_zero.mp hid1).resolve_left (sub_ne_zero.mpr hs1)
      rw [hid2, h6, zero_add, h2, zero_mul]
    have htransport_ins : ∀ q₁ q₂ q₃ : F × F,
        q₁ ∈ insert (0 : F × F) (hyperbolaSet F) →
        q₂ ∈ insert (0 : F × F) (hyperbolaSet F) →
        q₃ ∈ insert (0 : F × F) (hyperbolaSet F) →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
        (q₁ + q₂ + q₃).1 * (q₁ + q₂ + q₃).2 = s →
        ¬ IsSidonSet (insert p (insert (0 : F × F) (hyperbolaSet F))) := by
      intro q₁ q₂ q₃ hq1 hq2 hq3 h12 h13 h23 hprod
      obtain ⟨g, hg⟩ := hyperbolaGroup_levelSet_orbit hs0 (q₁ + q₂ + q₃) hprod p rfl
      have hlin : ∀ a b, hyperbolaAction g (a + b) = hyperbolaAction g a + hyperbolaAction g b :=
        fun a b ↦ by ext <;> simp [hyperbolaAction_apply, mul_add]
      have hg_inj : Function.Injective (hyperbolaAction g) := fun a b hab ↦ by
        have h1 := congrArg (hyperbolaAction g⁻¹) hab
        simpa [← hyperbolaAction_mul, hyperbolaAction_one] using h1
      have hpres : ∀ q ∈ insert (0 : F × F) (hyperbolaSet F),
          hyperbolaAction g q ∈ insert (0 : F × F) (hyperbolaSet F) := by
        rintro q (rfl | hq)
        · exact Set.mem_insert_iff.mpr (Or.inl (hyperbolaAction_zero g))
        · exact Set.mem_insert_of_mem _ (mem_hyperbolaSet_iff.mpr
            ((hyperbolaAction_preserves_quad g q).trans (mem_hyperbolaSet_iff.mp hq)))
      exact exists_three_sum_eq_implies_not_isSidonSet_insert hp
        ⟨hyperbolaAction g q₁, hpres q₁ hq1, hyperbolaAction g q₂, hpres q₂ hq2,
          hyperbolaAction g q₃, hpres q₃ hq3,
          fun h ↦ h12 (hg_inj h), fun h ↦ h13 (hg_inj h), fun h ↦ h23 (hg_inj h),
          by rw [← hlin, ← hlin, hg]⟩
    rcases mul_eq_zero.mp hfac with hs_a | hs_b
    · have hs2 : s ^ 2 ≠ 1 := fun h ↦ hs1 (by
        have hsq : (s + 1) ^ 2 = 0 := by
          rw [CharTwo.add_sq, one_pow, h, CharTwo.add_self_eq_zero]
        exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hs_s2 : s ≠ s ^ 2 := fun h ↦ hs1 (by
        have h1 : s * 1 = s * s := by rw [mul_one, ← sq]; exact h
        exact (mul_left_cancel₀ hs0 h1).symm)
      have hs0' : s ≠ 0 := hs0
      refine htransport_ins (s, s⁻¹) (s ^ 2, (s ^ 2)⁻¹) (1, 1)
        (Set.mem_insert_of_mem _ (mem_hyperbolaSet_iff.mpr (mul_inv_cancel₀ hs0')))
        (Set.mem_insert_of_mem _
          (mem_hyperbolaSet_iff.mpr (mul_inv_cancel₀ (pow_ne_zero 2 hs0'))))
        (Set.mem_insert_of_mem _ (by simp))
        (fun h ↦ hs_s2 (congrArg Prod.fst h))
        (fun h ↦ hs1 (congrArg Prod.fst h))
        (fun h ↦ hs2 (congrArg Prod.fst h)) ?_
      have hs2_inv : s ^ 2 * s⁻¹ = s := by rw [sq, mul_assoc, mul_inv_cancel₀ hs0', mul_one]
      have hid : s ^ 2 * ((s + s ^ 2 + 1) * (s⁻¹ + (s ^ 2)⁻¹ + 1) - s) =
          (s + 1) * (s ^ 3 + s + 1) + 2 * s ^ 2 := by
        calc s ^ 2 * ((s + s ^ 2 + 1) * (s⁻¹ + (s ^ 2)⁻¹ + 1) - s)
            = (s + s ^ 2 + 1) * (s ^ 2 * s⁻¹ + s ^ 2 * (s ^ 2)⁻¹ + s ^ 2) - s ^ 3 := by ring
          _ = (s + s ^ 2 + 1) * (s + 1 + s ^ 2) - s ^ 3 := by
              rw [hs2_inv, mul_inv_cancel₀ (pow_ne_zero 2 hs0')]
          _ = (s + 1) * (s ^ 3 + s + 1) + 2 * s ^ 2 := by ring
      rw [hs_a, mul_zero, zero_add, h2, zero_mul] at hid
      exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hs0'))
    · have hs3_0 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
      have hs3_1 : s ^ 3 ≠ 1 := fun h ↦ hs1 (by
        calc s = s * (s ^ 3) ^ 2 := by rw [h, one_pow, mul_one]
          _ = s ^ 7 := by ring
          _ = 1 := hs7)
      refine htransport_ins (s ^ 3, (s ^ 3)⁻¹) (1, 1) (0, 0)
        (Set.mem_insert_of_mem _ (by simp [mem_hyperbolaSet_iff, mul_inv_cancel₀ hs3_0]))
        (Set.mem_insert_of_mem _ (by simp))
        (Set.mem_insert _ _)
        (fun h ↦ hs3_1 (congrArg Prod.fst h))
        (fun h ↦ hs3_0 (congrArg Prod.fst h))
        (fun h ↦ one_ne_zero (congrArg Prod.fst h)) ?_
      have hs3_add : s ^ 3 + 1 = s ^ 2 := by
        have h1 : (s ^ 3 + 1) + s ^ 2 = 0 := by linear_combination hs_b
        exact CharTwo.add_eq_zero.mp h1
      have hid : s ^ 3 * ((s ^ 3 + 1 + 0) * ((s ^ 3)⁻¹ + 1 + 0)) = (s ^ 3 + 1) ^ 2 := by
        calc s ^ 3 * ((s ^ 3 + 1 + 0) * ((s ^ 3)⁻¹ + 1 + 0))
            = (s ^ 3 + 1) * (s ^ 3 * (s ^ 3)⁻¹ + s ^ 3) := by ring
          _ = (s ^ 3 + 1) ^ 2 := by rw [mul_inv_cancel₀ hs3_0]; ring
      have heq4 : s ^ 3 * ((s ^ 3 + 1 + 0) * ((s ^ 3)⁻¹ + 1 + 0)) = s ^ 3 * s := by
        rw [hid, hs3_add]; ring
      exact mul_left_cancel₀ hs3_0 heq4

/-- Concrete Remark `19` (b) witness (`m = 3`): over `GaloisField 2 3` ($\mathbb{F}_8$),
`insert 0 (hyperbolaSet (GaloisField 2 3))` is a complete Sidon set of size `8`. -/
theorem isCompleteSidonSet_insert_zero_hyperbolaSet_fin8 :
    IsCompleteSidonSet
        (insert (0 : GaloisField 2 3 × GaloisField 2 3) (hyperbolaSet (GaloisField 2 3))) ∧
      (insert (0 : GaloisField 2 3 × GaloisField 2 3)
        (hyperbolaSet (GaloisField 2 3))).ncard = 8 :=
  isCompleteSidonSet_insert_zero_hyperbolaSet_of_card_eight (GaloisField.card 2 3 (by decide))

/-- Remark `19` (a) and source clarification witness at `m = 1` (`q = 2`): over `ZMod 2`,
`X ^ 2 + X + 1` is irreducible, `ellipseSet 1` is a complete Sidon set of size `3`, while
`insert 0 (ellipseSet 1)` has size `4` and is not a Sidon set. -/
theorem exists_completeSidonSet_ellipse_fin2 :
    Irreducible (X ^ 2 + C (1 : ZMod 2) * X + 1 : (ZMod 2)[X]) ∧
      IsCompleteSidonSet (ellipseSet (1 : ZMod 2)) ∧
      (ellipseSet (1 : ZMod 2)).ncard = 3 ∧
      ¬ IsSidonSet (insert (0 : ZMod 2 × ZMod 2) (ellipseSet (1 : ZMod 2))) ∧
      (insert (0 : ZMod 2 × ZMod 2) (ellipseSet (1 : ZMod 2))).ncard = 4 := by
  have hirr : Irreducible (X ^ 2 + C (1 : ZMod 2) * X + 1 : (ZMod 2)[X]) := by
    have hno_root : ∀ t : ZMod 2, t ^ 2 + 1 * t + 1 ≠ 0 := by decide
    set q : (ZMod 2)[X] := X ^ 2 + C 1 * X + 1
    have hq_deg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
    have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hq_deg; omega
    refine irreducible_iff.mpr ⟨fun hu ↦ by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun r s hrs ↦ ?_⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hq_ne (by rw [hrs, h0, zero_mul])
    have hs0 : s ≠ 0 := fun h0 ↦ hq_ne (by rw [hrs, h0, mul_zero])
    have hdeg_sum : r.natDegree + s.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hr0 hs0, ← hrs, hq_deg]
    by_cases hr0d : r.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hr0d
      have hc : c ≠ 0 := fun h0 ↦ hr0 (by simp [h0])
      exact Or.inl (Polynomial.isUnit_C.mpr hc.isUnit)
    · by_cases hs0d : s.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hs0d
        have hc : c ≠ 0 := fun h0 ↦ hs0 (by simp [h0])
        exact Or.inr (Polynomial.isUnit_C.mpr hc.isUnit)
      · have hr1 : r.degree = 1 := by
          rw [Polynomial.degree_eq_natDegree hr0]
          have : r.natDegree = 1 := by omega
          simp [this]
        obtain ⟨t, ht⟩ := Polynomial.exists_root_of_degree_eq_one hr1
        have hqt : Polynomial.eval t q = 0 := by
          rw [hrs, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ht, zero_mul]
        exact (hno_root t (by simpa [q] using hqt)).elim
  have hcard : Nat.card (ZMod 2) = 2 ^ 1 := by simp
  have hnc3 : (ellipseSet (1 : ZMod 2)).ncard = 3 := by simp [ncard_ellipseSet hirr]
  have h0_not : (0 : ZMod 2 × ZMod 2) ∉ ellipseSet (1 : ZMod 2) := by simp [mem_ellipseSet_iff]
  have hnc4 : (insert (0 : ZMod 2 × ZMod 2) (ellipseSet (1 : ZMod 2))).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem h0_not, hnc3]
  refine ⟨hirr, isCompleteSidonSet_ellipseSet_of_odd hcard (by decide) hirr, hnc3, ?_, hnc4⟩
  rw [isSidonSet_insert_zero_ellipseSet_iff hirr, hnc3]
  decide

/-- Remark `19` (a) and source clarification witness at `m = 2` (`q = 4`): over `GaloisField 2 2`,
there exists `γ` with `X ^ 2 + γ X + 1` irreducible such that `insert 0 (ellipseSet γ)` is a
complete Sidon set of size `6`, while `ellipseSet γ` has size `5` and is not complete. -/
theorem exists_completeSidonSet_ellipse_fin4 :
    ∃ γ : GaloisField 2 2,
      Irreducible (X ^ 2 + C γ * X + 1 : (GaloisField 2 2)[X]) ∧
      IsCompleteSidonSet (insert (0 : GaloisField 2 2 × GaloisField 2 2) (ellipseSet γ)) ∧
      (insert (0 : GaloisField 2 2 × GaloisField 2 2) (ellipseSet γ)).ncard = 6 ∧
      ¬ IsCompleteSidonSet (ellipseSet γ) ∧
      (ellipseSet γ).ncard = 5 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  obtain ⟨γ, hγ⟩ := exists_irreducible_quad_unit_const (F := GaloisField 2 2)
  obtain ⟨hc, hnc⟩ := isCompleteSidonSet_insert_zero_ellipseSet_of_even (m := 2)
    hcard (by decide) hγ
  have hnc5 : (ellipseSet γ).ncard = 5 := by
    rw [ncard_ellipseSet hγ, ← Nat.card_eq_fintype_card, hcard]
    norm_num
  have h0_not : (0 : GaloisField 2 2 × GaloisField 2 2) ∉ ellipseSet γ := by
    simp [mem_ellipseSet_iff]
  have hnot_comp : ¬ IsCompleteSidonSet (ellipseSet γ) := fun hE ↦
    (isCompleteSidonSet_iff.mp hE).2 0 h0_not (isCompleteSidonSet_iff.mp hc).1
  exact ⟨γ, hγ, hc, hnc, hnot_comp, hnc5⟩

/-- Remark `19` (a) and source clarification witness at `m = 3` (`q = 8`): over `GaloisField 2 3`,
there exists `γ` with `X ^ 2 + γ X + 1` irreducible such that `ellipseSet γ` is a complete Sidon set
of size `9`, while `insert 0 (ellipseSet γ)` has size `10` and is not a Sidon set. -/
theorem exists_completeSidonSet_ellipse_fin8 :
    ∃ γ : GaloisField 2 3,
      Irreducible (X ^ 2 + C γ * X + 1 : (GaloisField 2 3)[X]) ∧
      IsCompleteSidonSet (ellipseSet γ) ∧
      (ellipseSet γ).ncard = 9 ∧
      ¬ IsSidonSet (insert (0 : GaloisField 2 3 × GaloisField 2 3) (ellipseSet γ)) ∧
      (insert (0 : GaloisField 2 3 × GaloisField 2 3) (ellipseSet γ)).ncard = 10 := by
  classical
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by decide)
  obtain ⟨γ, hγ⟩ := exists_irreducible_quad_unit_const (F := GaloisField 2 3)
  have hnc9 : (ellipseSet γ).ncard = 9 := by
    rw [ncard_ellipseSet hγ, ← Nat.card_eq_fintype_card, hcard]
    norm_num
  have h0_not : (0 : GaloisField 2 3 × GaloisField 2 3) ∉ ellipseSet γ := by
    simp [mem_ellipseSet_iff]
  have hnc10 : (insert (0 : GaloisField 2 3 × GaloisField 2 3) (ellipseSet γ)).ncard = 10 := by
    rw [Set.ncard_insert_of_notMem h0_not, hnc9]
  refine ⟨γ, hγ, isCompleteSidonSet_ellipseSet_of_odd (m := 3) hcard (by decide) hγ, hnc9, ?_,
    hnc10⟩
  rw [isSidonSet_insert_zero_ellipseSet_iff hγ, hnc9]
  decide

/-- Concrete intended-domain witness: over `GaloisField 2 4` ($\mathbb{F}_{16}$, `m = 4`), there
exists `γ` with `X ^ 2 + γ X + 1` irreducible over $\mathbb{F}_{16}$, yielding a complete Sidon
set `insert 0 (ellipseSet γ)` of size `18` in $\mathbb{F}_{16} \times \mathbb{F}_{16}$. -/
theorem exists_completeSidonSet_card_eighteen_fin16 :
    ∃ (γ : GaloisField 2 4),
      Irreducible (X ^ 2 + C γ * X + 1 : (GaloisField 2 4)[X]) ∧
      IsCompleteSidonSet (insert (0 : GaloisField 2 4 × GaloisField 2 4) (ellipseSet γ)) ∧
      (insert (0 : GaloisField 2 4 × GaloisField 2 4) (ellipseSet γ)).ncard = 18 := by
  have hcard : Nat.card (GaloisField 2 4) = 2 ^ 4 := GaloisField.card 2 4 (by decide)
  obtain ⟨γ, hγ⟩ := exists_irreducible_quad_unit_const (F := GaloisField 2 4)
  obtain ⟨hc, hnc⟩ := isCompleteSidonSet_insert_zero_ellipseSet_of_even (m := 4)
    hcard (by decide) hγ
  exact ⟨γ, hγ, hc, hnc⟩

end SmallFieldAndWitness

end Papers.arxiv_2212_05887
