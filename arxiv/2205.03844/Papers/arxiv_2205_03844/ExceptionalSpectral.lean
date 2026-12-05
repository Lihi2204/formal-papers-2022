module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.ExceptionalFG
public import Papers.arxiv_2205_03844.ExceptionalE6
public import Papers.arxiv_2205_03844.ExceptionalE7
public import Papers.arxiv_2205_03844.ExceptionalE8
public import Papers.arxiv_2205_03844.CoxeterSpectral

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral Realizations and Cyclotomic Exponents of Exceptional Affine Toda Models

Formalizes Section 5.2 of Gerdjikov, Grahovski, and Stefanov (`arXiv:2205.03844v1`) for
`G₂⁽¹⁾`, `F₄⁽¹⁾`, `E₆⁽¹⁾`, `E₇⁽¹⁾`, and `E₈⁽¹⁾`: cyclotomic root classifications for all six
characteristic polynomials, projected fundamental weights for `E₆` and `E₇`, unconditional
Perron--Frobenius bipartite Coxeter-plane realizations, and explicit Coxeter-matrix eigenvectors.
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix Polynomial

/-! ### Cyclotomic Characteristic Polynomial Exponent Equivalences -/

/-- Distinct powers `0 ≤ m < h` of `coxeterPrimitiveRoot h` are pairwise distinct. -/
theorem coxeterPrimitiveRoot_pow_injOn {h : ℕ} (hh : 0 < h) :
    Set.InjOn (fun m : ℕ ↦ coxeterPrimitiveRoot h ^ m) (Set.Iio h) := by
  intro m₁ hm₁ m₂ hm₂ heq; simp only [Set.mem_Iio] at hm₁ hm₂
  simp only [coxeterPrimitiveRoot_def, ← Complex.exp_nat_mul] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm := congrArg (· * (h : ℂ)) hk
  rw [mul_assoc (m₁ : ℂ), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hh.ne'), add_mul,
    mul_assoc (m₂ : ℂ), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hh.ne')] at hm
  have hint : (m₁ : ℤ) = (m₂ : ℤ) + k * (h : ℤ) := Int.cast_injective (α := ℂ)
    (mul_right_cancel₀ hpi (by push_cast; linear_combination hm))
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with _ | _ <;>
      nlinarith [show (m₁ : ℤ) < h from Int.ofNat_lt.mpr hm₁,
        show (m₂ : ℤ) < h from Int.ofNat_lt.mpr hm₂]
  subst hk0; omega

private lemma coxeterPrimitiveRoot_pow_mod {h : ℕ} (hh : 0 < h) (n : ℕ) :
    coxeterPrimitiveRoot h ^ n = coxeterPrimitiveRoot h ^ (n % h) := by
  conv_lhs =>
    rw [← Nat.div_add_mod n h, pow_add, pow_mul, coxeterPrimitiveRoot_pow hh, one_pow, one_mul]

/-- Equivalence of powers of `coxeterPrimitiveRoot h` modulo `h` (`h > 0`). -/
theorem coxeterPrimitiveRoot_pow_eq_iff {h : ℕ} (hh : 0 < h) (a b : ℕ) :
    coxeterPrimitiveRoot h ^ a = coxeterPrimitiveRoot h ^ b ↔ a % h = b % h := by
  rw [coxeterPrimitiveRoot_pow_mod hh a, coxeterPrimitiveRoot_pow_mod hh b]
  exact ⟨fun heq ↦ coxeterPrimitiveRoot_pow_injOn hh (Nat.mod_lt a hh) (Nat.mod_lt b hh) heq,
    fun heq ↦ by rw [heq]⟩

private lemma coxeterPrimitiveRoot_half_pow {k : ℕ} (hk : 0 < k) :
    coxeterPrimitiveRoot (2 * k) ^ k = -1 := by
  rw [coxeterPrimitiveRoot_def, ← Complex.exp_nat_mul,
    show (k : ℂ) * (2 * Real.pi * Complex.I / ((2 * k : ℕ) : ℂ)) = Real.pi * Complex.I by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hk.ne'], Complex.exp_pi_mul_I]

private lemma coxeterPrimitiveRoot_pow_neg_one_of_odd {k m : ℕ} (hk : 0 < k) (hm : m % 2 = 1) :
    (coxeterPrimitiveRoot (2 * k) ^ m) ^ k = -1 := by
  rw [← pow_mul, mul_comm m k, pow_mul, coxeterPrimitiveRoot_half_pow hk,
    (Nat.odd_iff.mpr hm).neg_one_pow]

private lemma coxeterPrimitiveRoot_pow_ne_neg_one {k : ℕ} (n : ℕ) (hk : 0 < k)
    (hn : n % (2 * k) ≠ k) : coxeterPrimitiveRoot (2 * k) ^ n ≠ -1 := by
  rw [← coxeterPrimitiveRoot_half_pow hk, ne_eq,
    coxeterPrimitiveRoot_pow_eq_iff (by omega : 0 < 2 * k),
    Nat.mod_eq_of_lt (by omega : k < 2 * k)]
  exact hn

private lemma charpoly_roots_of_exps {d h : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hh : 0 < h)
    (exps : Finset ℕ) (hcard : exps.card = d) (hlt : ∀ m ∈ exps, m < h)
    (hroots : ∀ m ∈ exps, Polynomial.aeval (coxeterPrimitiveRoot h ^ m) M.charpoly = 0) (z : ℂ) :
    Polynomial.aeval z M.charpoly = 0 ↔ ∃ m ∈ exps, z = coxeterPrimitiveRoot h ^ m := by
  let pC : ℂ[X] := M.charpoly.map (algebraMap ℝ ℂ)
  have hpC : pC ≠ 0 := (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  let S : Finset ℂ := exps.image (fun m ↦ coxeterPrimitiveRoot h ^ m)
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injOn ((coxeterPrimitiveRoot_pow_injOn hh).mono fun m hm ↦ hlt m hm),
      hcard]
  have hSsub : S ⊆ pC.roots.toFinset := by
    intro w hw; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    simpa [pC, Polynomial.mem_roots hpC, Polynomial.aeval_def] using hroots m hm
  have hTle : pC.roots.toFinset.card ≤ S.card := calc
    pC.roots.toFinset.card ≤ pC.roots.card := Multiset.toFinset_card_le _
    _ ≤ pC.natDegree := Polynomial.card_roots' pC
    _ = d := by
      dsimp only [pC]; rw [M.charpoly_monic.natDegree_map, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
    _ = S.card := hScard.symm
  have hmem : Polynomial.aeval z M.charpoly = 0 ↔ z ∈ pC.roots.toFinset := by
    simp [pC, Polynomial.mem_roots hpC, Polynomial.aeval_def]
  rw [hmem, ← Finset.eq_of_subset_of_card_le hSsub hTle, Finset.mem_image]
  exact ⟨fun ⟨m, hm, heq⟩ ↦ ⟨m, hm, heq.symm⟩, fun ⟨m, hm, heq⟩ ↦ ⟨m, hm, heq.symm⟩⟩

/-- Coxeter exponents `{1, 5}` of `G₂` (`h = 6`, `\label{eq:laG2}`). -/
def g2Exponents : Finset ℕ := {1, 5}
theorem g2Exponents_def : g2Exponents = {1, 5} := by rfl

/-- Cyclotomic root characterization of `P'_{G₂}(z) = z^2 - z + 1` (`\label{eq:PG2}`). -/
theorem matrixCG2_2D_charpoly_roots_iff (z : ℂ) :
    Polynomial.aeval z matrixCG2_2D.charpoly = 0 ↔
      ∃ m ∈ g2Exponents, z = coxeterPrimitiveRoot 6 ^ m := by
  refine charpoly_roots_of_exps matrixCG2_2D (by decide) g2Exponents
    (by rw [g2Exponents_def]; decide) (by rw [g2Exponents_def]; decide) (fun m hm ↦ ?_) z
  set w := coxeterPrimitiveRoot 6 ^ m
  have h3 : w ^ 3 = -1 := coxeterPrimitiveRoot_pow_neg_one_of_odd (k := 3) (by decide)
    ((by rw [g2Exponents_def]; decide : ∀ m ∈ g2Exponents, m % 2 = 1) m hm)
  have hne : w + 1 ≠ 0 := fun h0 ↦ coxeterPrimitiveRoot_pow_ne_neg_one (k := 3) m (by decide)
    ((by rw [g2Exponents_def]; decide : ∀ m ∈ g2Exponents, m % 6 ≠ 3) m hm)
    (eq_neg_of_add_eq_zero_left h0)
  rw [matrixCG2_2D_charpoly]
  simpa using
    (mul_eq_zero.mp (by linear_combination h3 : (w + 1) * (w ^ 2 - w + 1) = 0)).resolve_left hne

/-- Root characterization of `P_{G₂}(z) = (z - 1)(z^2 - z + 1)` (`\label{eq:2G2}`). -/
theorem matrixCG2_3D_charpoly_roots_iff (z : ℂ) :
    Polynomial.aeval z matrixCG2_3D.charpoly = 0 ↔
      ∃ m ∈ ({0, 1, 5} : Finset ℕ), z = coxeterPrimitiveRoot 6 ^ m := by
  refine charpoly_roots_of_exps matrixCG2_3D (by decide) {0, 1, 5} (by decide) (by decide)
    (fun m hm ↦ ?_) z
  rw [matrixCG2_3D_charpoly]; simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one]
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · simp
  · have hg2 := (matrixCG2_2D_charpoly_roots_iff (coxeterPrimitiveRoot 6 ^ m)).mpr
      ⟨m, by simpa [g2Exponents_def] using hm', rfl⟩
    rw [matrixCG2_2D_charpoly] at hg2
    simp only [map_add, map_sub, map_pow, aeval_X, map_one] at hg2; rw [hg2, mul_zero]

/-- Coxeter exponents `{1, 5, 7, 11}` of `F₄` (`h = 12`, `\label{eq:laF4}`). -/
def f4Exponents : Finset ℕ := {1, 5, 7, 11}
theorem f4Exponents_def : f4Exponents = {1, 5, 7, 11} := by rfl

private lemma f4_root_eval {m : ℕ} (hm : m ∈ f4Exponents) :
    let w := coxeterPrimitiveRoot 12 ^ m; w ^ 4 - w ^ 2 + 1 = 0 := by
  intro w
  have h6 : w ^ 6 = -1 := coxeterPrimitiveRoot_pow_neg_one_of_odd (k := 6) (by decide)
    ((by rw [f4Exponents_def]; decide : ∀ m ∈ f4Exponents, m % 2 = 1) m hm)
  have hne : w ^ 2 + 1 ≠ 0 := fun h0 ↦
    coxeterPrimitiveRoot_pow_ne_neg_one (k := 6) (m * 2) (by decide)
      ((by rw [f4Exponents_def]; decide : ∀ m ∈ f4Exponents, (m * 2) % 12 ≠ 6) m hm)
      (by rw [pow_mul]; exact eq_neg_of_add_eq_zero_left h0)
  exact (mul_eq_zero.mp
    (by linear_combination h6 : (w ^ 2 + 1) * (w ^ 4 - w ^ 2 + 1) = 0)).resolve_left hne

/-- Cyclotomic root characterization of `P_{F₄}(z) = z^4 - z^2 + 1` (`\label{eq:PF4}`). -/
theorem matrixCF4_charpoly_roots_iff (z : ℂ) :
    Polynomial.aeval z matrixCF4.charpoly = 0 ↔
      ∃ m ∈ f4Exponents, z = coxeterPrimitiveRoot 12 ^ m :=
  charpoly_roots_of_exps matrixCF4 (by decide) f4Exponents (by rw [f4Exponents_def]; decide)
    (by rw [f4Exponents_def]; decide)
    (fun m hm ↦ by rw [matrixCF4_charpoly]; simpa using f4_root_eval hm) z

/-- Coxeter exponents `{1, 4, 5, 7, 8, 11}` of `E₆` (`h = 12`, `\label{eq:laE6}`). -/
def e6Exponents : Finset ℕ := {1, 4, 5, 7, 8, 11}
theorem e6Exponents_def : e6Exponents = {1, 4, 5, 7, 8, 11} := by rfl

/-- Cyclotomic root characterization of `P_{E₆}(z) = z^6 + z^5 - z^3 + z + 1` (`\label{eq:Pe6}`).
-/
theorem matrixCE6_charpoly_roots_iff (z : ℂ) :
    Polynomial.aeval z matrixCE6.charpoly = 0 ↔
      ∃ m ∈ e6Exponents, z = coxeterPrimitiveRoot 12 ^ m := by
  refine charpoly_roots_of_exps matrixCE6 (by decide) e6Exponents (by rw [e6Exponents_def]; decide)
    (by rw [e6Exponents_def]; decide) (fun m hm ↦ ?_) z
  rw [matrixCE6_charpoly]; set w := coxeterPrimitiveRoot 12 ^ m
  simp only [map_add, map_sub, map_pow, aeval_X, map_one]
  rw [show w ^ 6 + w ^ 5 - w ^ 3 + w + 1 = (w ^ 4 - w ^ 2 + 1) * (w ^ 2 + w + 1) by ring]
  rcases (by rw [e6Exponents_def, f4Exponents_def]; decide :
      ∀ m ∈ e6Exponents, m ∈ f4Exponents ∨ m = 4 ∨ m = 8) m hm with hf4 | ha
  · rw [f4_root_eval hf4, zero_mul]
  · have h3 : w ^ 3 = 1 := by
      rw [show w ^ 3 = coxeterPrimitiveRoot 12 ^ (m * 3) by rw [pow_mul]]
      rcases ha with rfl | rfl
      · rw [show 4 * 3 = 12 by decide, coxeterPrimitiveRoot_pow (by decide)]
      · rw [show 8 * 3 = 12 * 2 by decide, pow_mul, coxeterPrimitiveRoot_pow (by decide), one_pow]
    have hne : w - 1 ≠ 0 := fun h0 ↦ by
      have heq := (coxeterPrimitiveRoot_pow_eq_iff (by decide : 0 < 12) m 0).mp
        (by simpa using sub_eq_zero.mp h0)
      rcases ha with rfl | rfl <;> omega
    rw [(mul_eq_zero.mp (by linear_combination h3 : (w - 1) * (w ^ 2 + w + 1) = 0)).resolve_left
      hne, mul_zero]

/-- Coxeter exponents `{1, 5, 7, 9, 11, 13, 17}` of `E₇` (`h = 18`, `\label{eq:laE7}`). -/
def e7Exponents : Finset ℕ := {1, 5, 7, 9, 11, 13, 17}
theorem e7Exponents_def : e7Exponents = {1, 5, 7, 9, 11, 13, 17} := by rfl

/-- Cyclotomic root characterization of `P_{E₇}(z) = z^7 + z^6 - z^4 - z^3 + z + 1`
(`\label{eq:Pe7}`). -/
theorem matrixCE7_charpoly_roots_iff (z : ℂ) :
    Polynomial.aeval z matrixCE7.charpoly = 0 ↔
      ∃ m ∈ e7Exponents, z = coxeterPrimitiveRoot 18 ^ m := by
  refine charpoly_roots_of_exps matrixCE7 (by decide) e7Exponents (by rw [e7Exponents_def]; decide)
    (by rw [e7Exponents_def]; decide) (fun m hm ↦ ?_) z
  rw [matrixCE7_charpoly]; set w := coxeterPrimitiveRoot 18 ^ m
  simp only [map_add, map_sub, map_pow, aeval_X, map_one]
  rw [show w ^ 7 + w ^ 6 - w ^ 4 - w ^ 3 + w + 1 = (w + 1) * (w ^ 6 - w ^ 3 + 1) by ring]
  rcases (by rw [e7Exponents_def]; decide :
      ∀ m ∈ e7Exponents, m = 9 ∨ (m % 2 = 1 ∧ (m * 3) % 18 ≠ 9)) m hm with rfl | ⟨hodd, hm3⟩
  · rw [show w = coxeterPrimitiveRoot (2 * 9) ^ 9 by rfl,
      coxeterPrimitiveRoot_half_pow (by decide)]; norm_num
  · have h9 : w ^ 9 = -1 := coxeterPrimitiveRoot_pow_neg_one_of_odd (k := 9) (by decide) hodd
    have hne : w ^ 3 + 1 ≠ 0 := fun h0 ↦
      coxeterPrimitiveRoot_pow_ne_neg_one (k := 9) (m * 3) (by decide) hm3
        (by rw [pow_mul]; exact eq_neg_of_add_eq_zero_left h0)
    rw [(mul_eq_zero.mp (by linear_combination h9 :
      (w ^ 3 + 1) * (w ^ 6 - w ^ 3 + 1) = 0)).resolve_left hne, mul_zero]

/-- Coxeter exponents `{1, 7, 11, 13, 17, 19, 23, 29}` of `E₈` (`h = 30`, `\label{eq:laE8}`). -/
def e8Exponents : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
theorem e8Exponents_def : e8Exponents = {1, 7, 11, 13, 17, 19, 23, 29} := by rfl

/-- Cyclotomic root characterization of `P_{E₈}(z) = z^8 + z^7 - z^5 - z^4 - z^3 + z + 1`
(`\label{eq:PE8}`). -/
theorem matrixCE8_charpoly_roots_iff (z : ℂ) :
    Polynomial.aeval z matrixCE8.charpoly = 0 ↔
      ∃ m ∈ e8Exponents, z = coxeterPrimitiveRoot 30 ^ m := by
  refine charpoly_roots_of_exps matrixCE8 (by decide) e8Exponents (by rw [e8Exponents_def]; decide)
    (by rw [e8Exponents_def]; decide) (fun m hm ↦ ?_) z
  rw [matrixCE8_charpoly]; set w := coxeterPrimitiveRoot 30 ^ m
  have h15 : w ^ 15 = -1 := coxeterPrimitiveRoot_pow_neg_one_of_odd (k := 15) (by decide)
    ((by rw [e8Exponents_def]; decide : ∀ m ∈ e8Exponents, m % 2 = 1) m hm)
  have hne3 : w ^ 3 + 1 ≠ 0 := fun h0 ↦
    coxeterPrimitiveRoot_pow_ne_neg_one (k := 15) (m * 3) (by decide)
      ((by rw [e8Exponents_def]; decide : ∀ m ∈ e8Exponents, (m * 3) % 30 ≠ 15) m hm)
      (by rw [pow_mul]; exact eq_neg_of_add_eq_zero_left h0)
  have hne5 : w ^ 4 - w ^ 3 + w ^ 2 - w + 1 ≠ 0 := fun h0 ↦
    coxeterPrimitiveRoot_pow_ne_neg_one (k := 15) (m * 5) (by decide)
      ((by rw [e8Exponents_def]; decide : ∀ m ∈ e8Exponents, (m * 5) % 30 ≠ 15) m hm)
      (by have hw5 : w ^ 5 + 1 = 0 := by linear_combination (w + 1) * h0
          rw [pow_mul]; exact eq_neg_of_add_eq_zero_left hw5)
  have hprod : (w ^ 3 + 1) * (w ^ 4 - w ^ 3 + w ^ 2 - w + 1) *
      (w ^ 8 + w ^ 7 - w ^ 5 - w ^ 4 - w ^ 3 + w + 1) = 0 := by linear_combination h15
  simpa using (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hne3 hne5)

/-! ### Generic Coxeter-Plane & Orthogonal Matrix Bridge Helpers -/

private noncomputable abbrev reflList {r : ℕ} (L : List (EuclideanSpace ℝ (Fin r))) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id

private lemma reflection_comm_local {r : ℕ} {α β : EuclideanSpace ℝ (Fin r)}
    (horth : inner ℝ α β = 0) (v : EuclideanSpace ℝ (Fin r)) :
    Submodule.reflection (ℝ ∙ α)ᗮ (Submodule.reflection (ℝ ∙ β)ᗮ v) =
      Submodule.reflection (ℝ ∙ β)ᗮ (Submodule.reflection (ℝ ∙ α)ᗮ v) := by
  have horth' : inner ℝ β α = 0 := by rw [real_inner_comm, horth]
  simp only [reflection_orthogonal_singleton_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, horth, horth', mul_zero, sub_zero]
  abel

private lemma reflList_inner {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    (u v : EuclideanSpace ℝ (Fin r)) : inner ℝ (reflList L u) (reflList L v) = inner ℝ u v := by
  induction L with | nil => rfl | cons _ _ ih =>
    simp [reflList, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.inner_map_map, ih]

private lemma reflList_comm {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    {β : EuclideanSpace ℝ (Fin r)} (h : ∀ α ∈ L, inner ℝ β α = 0)
    (v : EuclideanSpace ℝ (Fin r)) :
    reflList L (Submodule.reflection (ℝ ∙ β)ᗮ v) =
      Submodule.reflection (ℝ ∙ β)ᗮ (reflList L v) := by
  induction L generalizing v with | nil => rfl | cons α L ih =>
    simp only [reflList, List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [ih fun γ hγ ↦ h γ (List.mem_cons_of_mem α hγ)]
    exact reflection_comm_local (by rw [real_inner_comm]; exact h α (.head _)) _

private lemma reflList_inv {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    (hpw : L.Pairwise fun α β ↦ inner ℝ α β = 0) (v : EuclideanSpace ℝ (Fin r)) :
    reflList L (reflList L v) = v := by
  induction L generalizing v with | nil => rfl | cons _ _ ih =>
    rw [List.pairwise_cons] at hpw
    simp only [reflList, List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [reflList_comm hpw.1, Submodule.reflection_involutive, ih hpw.2]

private lemma reflList_adjoint {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    (hpw : L.Pairwise fun α β ↦ inner ℝ α β = 0) (u v : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (reflList L u) v = inner ℝ u (reflList L v) := by
  calc inner ℝ (reflList L u) v
      = inner ℝ (reflList L u) (reflList L (reflList L v)) := by rw [reflList_inv hpw]
    _ = inner ℝ u (reflList L v) := reflList_inner u (reflList L v)

private lemma pairwise_orth_filter_local {r : ℕ} (f : Fin r → EuclideanSpace ℝ (Fin r))
    (p : Fin r → Bool)
    (hp : ∀ i j : Fin r, p i = true → p j = true → i ≠ j → inner ℝ (f i) (f j) = 0) :
    (((List.finRange r).filter p).map f).Pairwise (inner ℝ · · = 0) :=
  List.pairwise_map.mpr <| ((List.nodup_finRange r).filter p).imp_of_mem fun {i j} hi hj hne ↦
    hp i j (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2 hne

private noncomputable def embedBasis {r N : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun v := ∑ k : Fin r, v.ofLp k • b k
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

private lemma embedBasis_apply {r N : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin r)) : embedBasis b v = ∑ k : Fin r, v.ofLp k • b k := rfl

private lemma embedBasis_stdBasisVec {r N : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin N))
    (i : Fin r) : embedBasis b (stdBasisVec r i) = b i := by
  simp [embedBasis_apply, stdBasisVec_ofLp]

private lemma embedBasis_inner {r N : ℕ} {b : Fin r → EuclideanSpace ℝ (Fin N)}
    (hb : ∀ i j : Fin r, inner ℝ (b i) (b j) = if i = j then 1 else 0)
    (x y : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (embedBasis b x) (embedBasis b y) = inner ℝ x y := by
  simp only [embedBasis_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, euclidean_inner_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma embedBasis_reflList {r N : ℕ} {b : Fin r → EuclideanSpace ℝ (Fin N)}
    (hb : ∀ i j : Fin r, inner ℝ (b i) (b j) = if i = j then 1 else 0)
    (L : List (EuclideanSpace ℝ (Fin r))) (v : EuclideanSpace ℝ (Fin r)) :
    embedBasis b (reflList L v) = reflList (L.map (embedBasis b)) (embedBasis b v) := by
  induction L generalizing v with | nil => rfl | cons _ _ ih =>
    simp only [reflList, List.foldr_cons, List.map_cons, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      reflection_orthogonal_singleton_apply, map_sub, map_smul]
    rw [← ih, embedBasis_inner hb, embedBasis_inner hb]

private lemma star_coxeterPrimitiveRoot_local (h : ℕ) :
    star (coxeterPrimitiveRoot h) = (coxeterPrimitiveRoot h)⁻¹ := by
  rw [← coxeterHalfRoot_sq, star_pow, star_coxeterHalfRoot, inv_pow]

private lemma conj_mulVec_of_real {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℂ) :
    (A.map (algebraMap ℝ ℂ)) *ᵥ star u = star ((A.map (algebraMap ℝ ℂ)) *ᵥ u) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma mulVec_star_eig {r h : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℂ)
    (hv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = (coxeterPrimitiveRoot h)⁻¹ • v) :
    (M.map (algebraMap ℝ ℂ)) *ᵥ star v = coxeterPrimitiveRoot h • star v := by
  have hst := congrArg star hv
  rwa [star_smul, star_inv₀, star_coxeterPrimitiveRoot_local h, inv_inv,
    ← conj_mulVec_of_real] at hst

private lemma matrix_eig_via_signed_embed {r N h : ℕ} {d : AdmissibleRootDatum r}
    (P : BipartiteRootPartition d) (b : Fin r → EuclideanSpace ℝ (Fin N))
    (hb : ∀ i j : Fin r, inner ℝ (b i) (b j) = if i = j then 1 else 0)
    (emb : Fin r → EuclideanSpace ℝ (Fin N)) (hemb : ∀ k, emb k = embedBasis b (d.simpleRoots k))
    (M : Matrix (Fin r) (Fin r) ℝ) (hM_orth : M * Mᵀ = 1)
    (s : Fin r → ℝ) (hs : ∀ i, s i * s i = 1)
    (hM_eq : ∀ i j : Fin r, inner ℝ (b i)
      ((reflList (((List.finRange r).filter fun k ↦ !P.isWhite k.succ).map emb) ∘ₗ
        reflList (((List.finRange r).filter fun k ↦ P.isWhite k.succ).map emb)) (b j)) =
      s i * s j * M i j)
    (v₀ : Fin r → ℂ) (hv₀ : complexifyLinearMap
      (reflList (((List.finRange r).filter fun k ↦ P.isWhite k.succ).map d.simpleRoots) ∘ₗ
        reflList (((List.finRange r).filter fun k ↦ !P.isWhite k.succ).map d.simpleRoots)) v₀ =
      coxeterPrimitiveRoot h • v₀) :
    let w := fun i ↦ (s i : ℂ) * v₀ i
    (Mᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = coxeterPrimitiveRoot h • w ∧
      (M.map (algebraMap ℝ ℂ)) *ᵥ w = (coxeterPrimitiveRoot h)⁻¹ • w ∧
      (M.map (algebraMap ℝ ℂ)) *ᵥ star w = coxeterPrimitiveRoot h • star w ∧
      (Mᵀ.map (algebraMap ℝ ℂ)) *ᵥ star w = (coxeterPrimitiveRoot h)⁻¹ • star w := by
  intro w
  let Lb := ((List.finRange r).filter fun k ↦ !P.isWhite k.succ).map d.simpleRoots
  let Lw := ((List.finRange r).filter fun k ↦ P.isWhite k.succ).map d.simpleRoots
  have hpw_b : Lb.Pairwise (inner ℝ · · = 0) :=
    pairwise_orth_filter_local d.simpleRoots _ fun i j hi hj hij ↦ by
      simpa [AdmissibleRootDatum.extRoot_succ] using P.black_orthogonal i.succ j.succ
        (by simpa using hi) (by simpa using hj) ((Fin.succ_injective _).ne hij)
  have hpw_w : Lw.Pairwise (inner ℝ · · = 0) :=
    pairwise_orth_filter_local d.simpleRoots _ fun i j hi hj hij ↦ by
      simpa [AdmissibleRootDatum.extRoot_succ] using
        P.white_orthogonal i.succ j.succ hi hj ((Fin.succ_injective _).ne hij)
  have hSwSb : ∀ i j : Fin r, inner ℝ (stdBasisVec r i)
      ((reflList Lw ∘ₗ reflList Lb) (stdBasisVec r j)) = s i * s j * Mᵀ i j := fun i j ↦ by
    simp only [LinearMap.comp_apply]
    rw [← reflList_adjoint hpw_w, ← reflList_adjoint hpw_b, real_inner_comm,
      ← embedBasis_inner hb, embedBasis_stdBasisVec, embedBasis_reflList hb,
      embedBasis_reflList hb, embedBasis_stdBasisVec]
    have hmap : ∀ L : List (Fin r), (L.map d.simpleRoots).map (embedBasis b) = L.map emb :=
      fun L ↦ by rw [List.map_map]; exact List.map_congr_left fun k _ ↦ (hemb k).symm
    change inner ℝ (b j) ((reflList _ ∘ₗ reflList _) (b i)) = _
    rw [hmap, hmap, hM_eq j i, Matrix.transpose_apply]; ring
  have hMT : (Mᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = coxeterPrimitiveRoot h • w := by
    ext i; have hi := congrFun hv₀ i; rw [complexifyLinearMap_apply] at hi
    have hsi : (s i : ℂ) * (s i : ℂ) = 1 := by exact_mod_cast hs i
    calc ((Mᵀ.map (algebraMap ℝ ℂ)) *ᵥ w) i
        = (s i : ℂ) * ∑ j : Fin r, ((s i * s j * Mᵀ i j : ℝ) : ℂ) * v₀ j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, w,
            Finset.mul_sum]; push_cast
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc (Mᵀ i j : ℂ) * ((s j : ℂ) * v₀ j)
              = ((s i : ℂ) * (s i : ℂ)) * ((Mᵀ i j : ℂ) * ((s j : ℂ) * v₀ j)) := by
                rw [hsi, one_mul]
            _ = (s i : ℂ) * ((s i : ℂ) * (s j : ℂ) * (Mᵀ i j : ℂ) * v₀ j) := by ring
      _ = (s i : ℂ) * ∑ j : Fin r,
          ((((reflList Lw ∘ₗ reflList Lb) (EuclideanSpace.single j 1)).ofLp i : ℝ) : ℂ) * v₀ j := by
          refine congrArg ((s i : ℂ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          have hij : ((reflList Lw ∘ₗ reflList Lb) (EuclideanSpace.single j 1)).ofLp i =
              s i * s j * Mᵀ i j := by
            simpa [stdBasisVec_def, euclidean_inner_eq_sum] using hSwSb i j
          rw [hij]
      _ = (s i : ℂ) * (coxeterPrimitiveRoot h * v₀ i) := by rw [hi]; rfl
      _ = (coxeterPrimitiveRoot h • w) i := by simp [w]; ring
  have hMMT : (M.map (algebraMap ℝ ℂ)) * (Mᵀ.map (algebraMap ℝ ℂ)) = 1 := by
    rw [← Matrix.map_mul, hM_orth, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have h1 : (M.map (algebraMap ℝ ℂ)) *ᵥ w = (coxeterPrimitiveRoot h)⁻¹ • w := by
    have hstep := congrArg ((M.map (algebraMap ℝ ℂ)) *ᵥ ·) hMT
    rw [Matrix.mulVec_mulVec, hMMT, Matrix.one_mulVec, Matrix.mulVec_smul] at hstep
    exact (eq_inv_smul_iff₀ (coxeterPrimitiveRoot_def h ▸ Complex.exp_ne_zero _)).mpr hstep.symm
  refine ⟨hMT, h1, mulVec_star_eig M w h1, ?_⟩
  rw [conj_mulVec_of_real, hMT, star_smul, star_coxeterPrimitiveRoot_local h]

private lemma bipartiteCoxeterPlane_of_cartan {r h : ℕ} (hh1 : 1 < h)
    {d : AdmissibleRootDatum r} (P : BipartiteRootPartition d) (C : Matrix (Fin r) (Fin r) ℤ)
    (hC : ∀ i j : Fin r, (2 * inner ℝ (d.simpleRoots i) (d.simpleRoots j)) /
      inner ℝ (d.simpleRoots j) (d.simpleRoots j) = (C i j : ℝ))
    (ω : Fin r → EuclideanSpace ℝ (Fin r))
    (hω : ∀ i j : Fin r, 2 * inner ℝ (ω i) (d.simpleRoots j) /
      inner ℝ (d.simpleRoots j) (d.simpleRoots j) = if i = j then 1 else 0)
    (x : Fin r → ℝ) (hsum : ∀ j : Fin r,
      (∑ k : Fin r with P.isWhite k.succ ≠ P.isWhite j.succ, -(C k j : ℝ) * x k) =
      (2 * Real.cos (Real.pi / (h : ℝ))) * x j)
    (hx_pos : ∀ j : Fin r, 0 < x j) :
    let v₀ := bipartiteCoxeterVector (h := h) (fun k ↦ P.isWhite k.succ) ω x
    let Sb := reflList (((List.finRange r).filter fun k ↦ !P.isWhite k.succ).map d.simpleRoots)
    let Sw := reflList (((List.finRange r).filter fun k ↦ P.isWhite k.succ).map d.simpleRoots)
    complexifyLinearMap (Sw.comp Sb) v₀ = coxeterPrimitiveRoot h • v₀ ∧
      complexifyLinearMap Sb v₀ = -star v₀ ∧
      complexifyLinearMap Sw (coxeterHalfRoot h • v₀) = -star (coxeterHalfRoot h • v₀) ∧
      (∀ j, P.isWhite j.succ = false → realPairing v₀ (d.simpleRoots j) =
        ((inner ℝ (d.simpleRoots j) (d.simpleRoots j) / 2 * x j : ℝ) : ℂ)) ∧
      (∀ k, P.isWhite k.succ = true → coxeterHalfRoot h * realPairing v₀ (-d.simpleRoots k) =
        ((inner ℝ (d.simpleRoots k) (d.simpleRoots k) / 2 * x k : ℝ) : ℂ)) ∧
      (∀ j, isRayRealRoot h 0 (realPairing v₀) (d.simpleRoots j) ↔ P.isWhite j.succ = false) ∧
      (∀ j, isRayRealRoot h 1 (realPairing v₀) (d.simpleRoots j) ↔ P.isWhite j.succ = true) ∧
      (∀ j, realPairing v₀ (d.simpleRoots j) ≠ 0) := by
  intro v₀ Sb Sw
  have hα : ∀ j : Fin r, d.simpleRoots j ≠ 0 := fun j ↦ by
    simpa [AdmissibleRootDatum.extRoot_succ] using P.extRoot_ne_zero j.succ
  obtain ⟨hCox, hSb, hSw, hbp, hwp⟩ := bipartiteCoxeterPlane_of_cartanEigen d
    (fun k ↦ P.isWhite k.succ)
    (fun i j hi hj hij ↦ by
      simpa [AdmissibleRootDatum.extRoot_succ] using
        P.white_orthogonal i.succ j.succ hi hj ((Fin.succ_injective _).ne hij))
    (fun i j hi hj hij ↦ by
      simpa [AdmissibleRootDatum.extRoot_succ] using
        P.black_orthogonal i.succ j.succ hi hj ((Fin.succ_injective _).ne hij))
    hα ω hω x (fun j ↦ by convert hsum j using 2 with k _; rw [← hC k j]; ring)
  obtain ⟨hr0, hr1, hnz⟩ := bipartiteCoxeterPlane_rayReal_iff hh1 d
    (fun k ↦ P.isWhite k.succ)
    (fun i j hi hj hij ↦ by
      simpa [AdmissibleRootDatum.extRoot_succ] using
        P.white_orthogonal i.succ j.succ hi hj ((Fin.succ_injective _).ne hij))
    (fun i j hi hj hij ↦ by
      simpa [AdmissibleRootDatum.extRoot_succ] using
        P.black_orthogonal i.succ j.succ hi hj ((Fin.succ_injective _).ne hij))
    hα ω hω x (fun j ↦ by convert hsum j using 2 with k _; rw [← hC k j]; ring)
    (fun j ↦ (hx_pos j).ne')
  exact ⟨hCox, hSb, hSw, hbp, hwp, hr0, hr1, hnz⟩

private lemma unitCartan_dual_scale {r : ℕ} {d : AdmissibleRootDatum r}
    (C : Matrix (Fin r) (Fin r) ℤ) (ω : Fin r → EuclideanSpace ℝ (Fin r))
    (hC : ∀ i j, inner ℝ (d.simpleRoots i) (d.simpleRoots j) = (C i j : ℝ))
    (hCdiag : ∀ j, C j j = 2)
    (hω : ∀ i j, inner ℝ (ω i) (d.simpleRoots j) = if i = j then 1 else 0) :
    (∀ i j, 2 * inner ℝ (d.simpleRoots i) (d.simpleRoots j) /
      inner ℝ (d.simpleRoots j) (d.simpleRoots j) = (C i j : ℝ)) ∧
    (∀ i j, 2 * inner ℝ (ω i) (d.simpleRoots j) /
      inner ℝ (d.simpleRoots j) (d.simpleRoots j) = if i = j then 1 else 0) ∧
    (∀ j, inner ℝ (d.simpleRoots j) (d.simpleRoots j) / 2 = 1) := by
  have h2 : ∀ j, inner ℝ (d.simpleRoots j) (d.simpleRoots j) = 2 := fun j ↦ by
    rw [hC j j, hCdiag j]; norm_num
  exact ⟨fun i j ↦ by rw [h2 j, hC i j]; ring,
    fun i j ↦ by rw [hω i j, h2 j]; split_ifs <;> norm_num, fun j ↦ by rw [h2 j]; norm_num⟩

private lemma two_cos_eq_exp_add_inv (θ : ℝ) :
    (2 * Real.cos θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma two_cos_div_gt_sqrt3 {h : ℕ} (hh : 12 < h) :
    Real.sqrt 3 < (2 * Real.cos (Real.pi / (h : ℝ))) ^ 2 - 2 := by
  have hcos_eq : (2 * Real.cos (Real.pi / (h : ℝ))) ^ 2 - 2 =
      2 * Real.cos (Real.pi / ((h : ℝ) / 2)) := by
    rw [show Real.pi / ((h : ℝ) / 2) = 2 * (Real.pi / (h : ℝ)) by ring]
    have hc : Real.cos (2 * (Real.pi / (h : ℝ))) = 2 * Real.cos (Real.pi / (h : ℝ)) ^ 2 - 1 := by
      exact_mod_cast (by push_cast; exact Complex.cos_two_mul _ :
        Complex.cos ((2 * (Real.pi / (h : ℝ)) : ℝ) : ℂ) =
          2 * Complex.cos ((Real.pi / (h : ℝ) : ℝ) : ℂ) ^ 2 - 1)
    rw [hc]; ring
  have hhR : (12 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hlt : Real.pi / ((h : ℝ) / 2) < Real.pi / 6 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hpi6 : Real.pi / 6 ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hmono := Real.strictAntiOn_cos ⟨by positivity, hlt.le.trans hpi6⟩ ⟨by positivity, hpi6⟩ hlt
  rw [Real.cos_pi_div_six] at hmono; rw [hcos_eq]; linarith

private lemma perron_cheb_pos {τ : ℝ} (hτ : 0 < τ) (hτ2 : Real.sqrt 3 < τ ^ 2 - 2) :
    3 < τ ^ 2 ∧ 0 < τ ^ 2 - 1 ∧ 0 < τ ^ 3 - τ ∧ 0 < τ ^ 4 - 3 * τ ^ 2 + 1 ∧
      0 < τ ^ 5 - 4 * τ ^ 3 + 2 * τ ∧ 0 < τ ^ 6 - 5 * τ ^ 4 + 5 * τ ^ 2 - 1 := by
  have hs3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : 3 < (τ ^ 2 - 2) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  refine ⟨by linarith, by linarith,
    by rw [show τ ^ 3 - τ = τ * (τ ^ 2 - 1) by ring]; exact mul_pos hτ (by linarith),
    by nlinarith [show τ ^ 4 - 3 * τ ^ 2 + 1 = (τ ^ 2 - 2) ^ 2 + (τ ^ 2 - 3) by ring],
    by rw [show τ ^ 5 - 4 * τ ^ 3 + 2 * τ = τ * ((τ ^ 2 - 2) ^ 2 - 2) by ring]
       exact mul_pos hτ (by linarith),
    by rw [show τ ^ 6 - 5 * τ ^ 4 + 5 * τ ^ 2 - 1 = (τ ^ 2 - 1) * ((τ ^ 2 - 2) ^ 2 - 3) by ring]
       exact mul_pos (by linarith) (by linarith)⟩

/-! ### Projected Fundamental Weights for `E₆` and `E₇` -/

private lemma e6SubspaceBasis_orth (a b : Fin 6) :
    inner ℝ (e6SubspaceBasis a) (e6SubspaceBasis b) = if a = b then 1 else 0 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h55 : inner ℝ (e6SubspaceBasis 5) (e6SubspaceBasis 5) = 1 := by
    simp [Fin.sum_univ_eight, e6SubspaceBasis_def]; field_simp; linarith [hsq3]
  fin_cases a <;> fin_cases b <;>
    first | exact h55 | simp [euclidean_inner_eq_sum, e6SubspaceBasis_def]

/-- Projected fundamental weights `ω₁, …, ω₆` of `E₆` in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def e6FundWeight6D : Fin 6 → EuclideanSpace ℝ (Fin 6)
  | 0 => (2 / 3 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5)
  | 1 => (1 / 2 : ℝ) • (stdBasisVec 6 0 + stdBasisVec 6 1 + stdBasisVec 6 2 +
      stdBasisVec 6 3 + stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5)
  | 2 => (1 / 2 : ℝ) • (-stdBasisVec 6 0 + stdBasisVec 6 1 + stdBasisVec 6 2 +
      stdBasisVec 6 3 + stdBasisVec 6 4) + (5 / 6 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5)
  | 3 => stdBasisVec 6 2 + stdBasisVec 6 3 + stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5
  | 4 => stdBasisVec 6 3 + stdBasisVec 6 4 + (2 / 3 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5)
  | 5 => stdBasisVec 6 4 + (1 / 3 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5)

theorem e6FundWeight6D_def :
    e6FundWeight6D = ![(2 / 3 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5),
      (1 / 2 : ℝ) • (stdBasisVec 6 0 + stdBasisVec 6 1 + stdBasisVec 6 2 +
        stdBasisVec 6 3 + stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5),
      (1 / 2 : ℝ) • (-stdBasisVec 6 0 + stdBasisVec 6 1 + stdBasisVec 6 2 +
        stdBasisVec 6 3 + stdBasisVec 6 4) + (5 / 6 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5),
      stdBasisVec 6 2 + stdBasisVec 6 3 + stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5,
      stdBasisVec 6 3 + stdBasisVec 6 4 + (2 / 3 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5),
      stdBasisVec 6 4 + (1 / 3 : ℝ) • (Real.sqrt 3 • stdBasisVec 6 5)] := by
  ext k; fin_cases k <;> rfl

/-- The 6D coordinates `e6FundWeight6D` reconstruct `e6FundWeight` in `e6SubspaceBasis`. -/
theorem e6FundWeight_eq_embed (i : Fin 6) :
    e6FundWeight i = ∑ k : Fin 6, (e6FundWeight6D i).ofLp k • e6SubspaceBasis k := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [Fin.sum_univ_six, e6FundWeight_def, e6FundWeight6D_def, e6SubspaceBasis_def]

/-- Fundamental weight duality `⟪ω_i, α_j⟫ = δ_{ij}` for the projected `E₆` roots. -/
theorem e6_fundWeight6D_dual (i j : Fin 6) :
    inner ℝ (e6FundWeight6D i) (e6SimpleRoot6D j) = if i = j then 1 else 0 := by
  rw [← embedBasis_inner e6SubspaceBasis_orth, embedBasis_apply, embedBasis_apply,
    ← e6FundWeight_eq_embed, ← e6SimpleRoot_eq_embed]
  exact e6_fundWeight_dual i j

private lemma e7SubspaceBasis_orth (a b : Fin 7) :
    inner ℝ (e7SubspaceBasis a) (e7SubspaceBasis b) = if a = b then 1 else 0 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h66 : inner ℝ (e7SubspaceBasis 6) (e7SubspaceBasis 6) = 1 := by
    simp [Fin.sum_univ_eight, e7SubspaceBasis_def]; field_simp; linarith [hsq2]
  fin_cases a <;> fin_cases b <;>
    first | exact h66 | simp [euclidean_inner_eq_sum, e7SubspaceBasis_def]

/-- Projected fundamental weights `ω₁, …, ω₇` of `E₇` in `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def e7FundWeight7D : Fin 7 → EuclideanSpace ℝ (Fin 7)
  | 0 => -(Real.sqrt 2 • stdBasisVec 7 6)
  | 1 => (1 / 2 : ℝ) • (stdBasisVec 7 0 + stdBasisVec 7 1 + stdBasisVec 7 2 +
      stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5) - Real.sqrt 2 • stdBasisVec 7 6
  | 2 => (1 / 2 : ℝ) • (-stdBasisVec 7 0 + stdBasisVec 7 1 + stdBasisVec 7 2 +
      stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5) -
      (3 / 2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6)
  | 3 => stdBasisVec 7 2 + stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5 -
      (2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6)
  | 4 => stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5 -
      (3 / 2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6)
  | 5 => stdBasisVec 7 4 + stdBasisVec 7 5 - Real.sqrt 2 • stdBasisVec 7 6
  | 6 => stdBasisVec 7 5 - (1 / 2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6)

theorem e7FundWeight7D_def :
    e7FundWeight7D = ![-(Real.sqrt 2 • stdBasisVec 7 6),
      (1 / 2 : ℝ) • (stdBasisVec 7 0 + stdBasisVec 7 1 + stdBasisVec 7 2 +
        stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5) - Real.sqrt 2 • stdBasisVec 7 6,
      (1 / 2 : ℝ) • (-stdBasisVec 7 0 + stdBasisVec 7 1 + stdBasisVec 7 2 +
        stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5) -
        (3 / 2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6),
      stdBasisVec 7 2 + stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5 -
        (2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6),
      stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5 -
        (3 / 2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6),
      stdBasisVec 7 4 + stdBasisVec 7 5 - Real.sqrt 2 • stdBasisVec 7 6,
      stdBasisVec 7 5 - (1 / 2 : ℝ) • (Real.sqrt 2 • stdBasisVec 7 6)] := by
  ext k; fin_cases k <;> rfl

/-- The 7D coordinates `e7FundWeight7D` reconstruct `e7FundWeight` in `e7SubspaceBasis`. -/
theorem e7FundWeight_eq_embed (i : Fin 7) :
    e7FundWeight i = ∑ k : Fin 7, (e7FundWeight7D i).ofLp k • e7SubspaceBasis k := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [Fin.sum_univ_seven, e7FundWeight_def, e7FundWeight7D_def, e7SubspaceBasis_def]

/-- Fundamental weight duality `⟪ω_i, α_j⟫ = δ_{ij}` for the projected `E₇` roots. -/
theorem e7_fundWeight7D_dual (i j : Fin 7) :
    inner ℝ (e7FundWeight7D i) (e7SimpleRoot7D j) = if i = j then 1 else 0 := by
  rw [← embedBasis_inner e7SubspaceBasis_orth, embedBasis_apply, embedBasis_apply,
    ← e7FundWeight_eq_embed, ← e7SimpleRoot_eq_embed]
  exact e7_fundWeight_dual i j

/-! ### Unconditional Coxeter-Plane Realizations for `G₂⁽¹⁾`, `F₄⁽¹⁾`, `E₆⁽¹⁾`, `E₇⁽¹⁾`, `E₈⁽¹⁾` -/

/-- Perron--Frobenius eigenvector `(√3, 1)` of `G₂` for `2 cos(π/6) = √3`. -/
noncomputable def g2PerronVector : Fin 2 → ℝ | 0 => Real.sqrt 3 | 1 => 1
theorem g2PerronVector_def : g2PerronVector = ![Real.sqrt 3, 1] := by ext k; fin_cases k <;> rfl
theorem g2PerronVector_pos (j : Fin 2) : 0 < g2PerronVector j := by
  fin_cases j <;> simp [g2PerronVector]

/-- Bipartite Coxeter-plane eigenvector `v₀` of `G₂⁽¹⁾` (`h = 6`, `\label{eq:laG2}`). -/
noncomputable def g2CoxeterPlaneVector : Fin 2 → ℂ :=
  bipartiteCoxeterVector (h := 6) (fun k : Fin 2 ↦ g2BipartitePartition.isWhite k.succ)
    g2FundWeight2D g2PerronVector
theorem g2CoxeterPlaneVector_def :
    g2CoxeterPlaneVector = bipartiteCoxeterVector (h := 6)
      (fun k : Fin 2 ↦ g2BipartitePartition.isWhite k.succ) g2FundWeight2D g2PerronVector := by rfl

/-- Unconditional Coxeter-plane realization for `G₂⁽¹⁾` (`h = 6`). -/
theorem g2_coxeterPlane_realization :
    let isW : Fin 2 → Bool := fun k ↦ g2BipartitePartition.isWhite k.succ
    let Sb := (((List.finRange 2).filter fun k ↦ !isW k).map g2SimpleRoot2D).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    let Sw := (((List.finRange 2).filter fun k ↦ isW k).map g2SimpleRoot2D).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    complexifyLinearMap (Sw.comp Sb) g2CoxeterPlaneVector =
        coxeterPrimitiveRoot 6 • g2CoxeterPlaneVector ∧
      complexifyLinearMap Sb g2CoxeterPlaneVector = -star g2CoxeterPlaneVector ∧
      complexifyLinearMap Sw (coxeterHalfRoot 6 • g2CoxeterPlaneVector) =
        -star (coxeterHalfRoot 6 • g2CoxeterPlaneVector) ∧
      (∀ j, isW j = false → realPairing g2CoxeterPlaneVector (g2SimpleRoot2D j) =
        ((inner ℝ (g2SimpleRoot2D j) (g2SimpleRoot2D j) / 2 * g2PerronVector j : ℝ) : ℂ)) ∧
      (∀ k, isW k = true →
        coxeterHalfRoot 6 * realPairing g2CoxeterPlaneVector (-g2SimpleRoot2D k) =
          ((inner ℝ (g2SimpleRoot2D k) (g2SimpleRoot2D k) / 2 * g2PerronVector k : ℝ) : ℂ)) ∧
      (∀ j, isRayRealRoot 6 0 (realPairing g2CoxeterPlaneVector) (g2SimpleRoot2D j) ↔
        isW j = false) ∧
      (∀ j, isRayRealRoot 6 1 (realPairing g2CoxeterPlaneVector) (g2SimpleRoot2D j) ↔
        isW j = true) ∧
      (∀ j, realPairing g2CoxeterPlaneVector (g2SimpleRoot2D j) ≠ 0) := by
  have hres := bipartiteCoxeterPlane_of_cartan (r := 2) (h := 6) (by decide) g2BipartitePartition
    TauCeti.DynkinType.G2.cartanMatrix
    (by simpa only [g2AdmissibleRootDatum_simpleRoots] using g2_cartanMatrix_eq)
    g2FundWeight2D
    (by simpa only [g2AdmissibleRootDatum_simpleRoots] using g2_fundWeight2D_coroot_dual)
    g2PerronVector (fun j ↦ by
      rw [show (Real.pi / (6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, Real.cos_pi_div_six,
        TauCeti.DynkinType.cartanMatrix_G2]; simp only [Matrix.transpose_apply, CartanMatrix.G₂]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_two, g2BipartitePartition_isWhite_eq,
        g2PerronVector]
      · nlinarith [hsq3]
      · ring) g2PerronVector_pos
  simpa only [g2CoxeterPlaneVector_def, g2AdmissibleRootDatum_simpleRoots] using hres

/-- Simple-root ray-real classification for `G₂⁽¹⁾` (`\label{eq:del01}`, `\label{eq:laG2}`):
`l₀` carries the black simple root `α₂`, while `l₁` carries `±α₁` (white simple root). -/
theorem g2_rayReal_iff (j : Fin 2) :
    (isRayRealRoot 6 0 (realPairing g2CoxeterPlaneVector) (g2SimpleRoot2D j) ↔
      g2BipartitePartition.isWhite j.succ = false) ∧
    (isRayRealRoot 6 1 (realPairing g2CoxeterPlaneVector) (g2SimpleRoot2D j) ↔
      g2BipartitePartition.isWhite j.succ = true) ∧
    (isRayRealRoot 6 1 (realPairing g2CoxeterPlaneVector) (-g2SimpleRoot2D j) ↔
      g2BipartitePartition.isWhite j.succ = true) := by
  rw [isRayRealRoot_neg]
  exact ⟨g2_coxeterPlane_realization.2.2.2.2.2.1 j,
    g2_coxeterPlane_realization.2.2.2.2.2.2.1 j,
    g2_coxeterPlane_realization.2.2.2.2.2.2.1 j⟩

/-- Explicit 2D coordinates of `g2CoxeterPlaneVector` in `{ε₁, ε₂}` (`g2PlaneBasis2D`). -/
noncomputable def g2PlaneEigenvector2D : Fin 2 → ℂ :=
  ![-(Real.sqrt 2 * (coxeterPrimitiveRoot 6)⁻¹), Real.sqrt 2 * coxeterPrimitiveRoot 6]
theorem g2PlaneEigenvector2D_def :
    g2PlaneEigenvector2D =
      ![-(Real.sqrt 2 * (coxeterPrimitiveRoot 6)⁻¹), Real.sqrt 2 * coxeterPrimitiveRoot 6] := by
  rfl

private lemma coxeterHalfRoot_six :
    coxeterHalfRoot 6 = (Real.sqrt 3 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I := by
  rw [coxeterHalfRoot_def, show Real.pi * Complex.I / ((6 : ℕ) : ℂ) =
    ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_six, Real.sin_pi_div_six]; push_cast; ring
private lemma coxeterHalfRoot_six_inv :
    (coxeterHalfRoot 6)⁻¹ = (Real.sqrt 3 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I := by
  rw [← star_coxeterHalfRoot 6, coxeterHalfRoot_six]; simp [sub_eq_add_neg]
private lemma coxeterPrimitiveRoot_six :
    coxeterPrimitiveRoot 6 = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [← coxeterHalfRoot_sq, coxeterHalfRoot_six]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ring_nf; rw [Complex.I_sq, hsq3]; ring
private lemma coxeterPrimitiveRoot_six_inv :
    (coxeterPrimitiveRoot 6)⁻¹ = (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [← star_coxeterPrimitiveRoot_local 6, coxeterPrimitiveRoot_six]; simp [sub_eq_add_neg]

/-- Explicit eigenvector relations for `matrixCG2_2D` (`\label{eq:CG2}`). -/
theorem g2_matrixCG2_2D_eigenvectors :
    (∀ c : Fin 2, g2CoxeterPlaneVector c =
      g2PlaneEigenvector2D 0 * ((g2PlaneBasis2D 0).ofLp c : ℂ) +
      g2PlaneEigenvector2D 1 * ((g2PlaneBasis2D 1).ofLp c : ℂ)) ∧
      (matrixCG2_2D.map (algebraMap ℝ ℂ)) *ᵥ g2PlaneEigenvector2D =
        (coxeterPrimitiveRoot 6)⁻¹ • g2PlaneEigenvector2D ∧
      (matrixCG2_2D.map (algebraMap ℝ ℂ)) *ᵥ star g2PlaneEigenvector2D =
        coxeterPrimitiveRoot 6 • star g2PlaneEigenvector2D ∧
      (matrixCG2_2D.map (algebraMap ℝ ℂ)) *ᵥ ![1, coxeterPrimitiveRoot 6] =
        coxeterPrimitiveRoot 6 • ![1, coxeterPrimitiveRoot 6] := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hsq3_cube : (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have h1 : (matrixCG2_2D.map (algebraMap ℝ ℂ)) *ᵥ g2PlaneEigenvector2D =
      (coxeterPrimitiveRoot 6)⁻¹ • g2PlaneEigenvector2D := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixCG2_2D_def,
      g2PlaneEigenvector2D_def, coxeterPrimitiveRoot_six_inv, coxeterPrimitiveRoot_six]
    fin_cases i <;> simp <;> ring_nf <;> simp [hsq3] <;> ring
  have hquad : coxeterPrimitiveRoot 6 ^ 2 - coxeterPrimitiveRoot 6 + 1 = 0 := by
    have h := (matrixCG2_2D_charpoly_roots_iff (coxeterPrimitiveRoot 6)).mpr
      ⟨1, by rw [g2Exponents_def]; decide, by simp⟩
    rw [matrixCG2_2D_charpoly] at h; simpa using h
  refine ⟨fun c ↦ ?_, h1, mulVec_star_eig matrixCG2_2D g2PlaneEigenvector2D h1, funext fun i ↦ ?_⟩
  · rw [g2CoxeterPlaneVector_def, bipartiteCoxeterVector_def, Fin.sum_univ_two,
      g2PlaneEigenvector2D_def, g2FundWeight2D_def, g2PerronVector_def]
    simp only [g2BipartitePartition_isWhite_eq, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    rw [coxeterHalfRoot_six_inv, coxeterPrimitiveRoot_six_inv, coxeterPrimitiveRoot_six]
    fin_cases c <;> simp [g2PlaneBasis2D_def] <;> ring_nf <;> simp [hsq3, hsq3_cube] <;> ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixCG2_2D_def]
    fin_cases i <;> simp; linear_combination -hquad

/-- Explicit 3D Coxeter-plane eigenvector `[(ω₆)⁻¹, -1, ω₆]` of `G₂⁽¹⁾` (`\label{eq:0G2}`). -/
noncomputable def g2CoxeterPlaneVector3D : Fin 3 → ℂ :=
  ![(coxeterPrimitiveRoot 6)⁻¹, -1, coxeterPrimitiveRoot 6]
theorem g2CoxeterPlaneVector3D_def :
    g2CoxeterPlaneVector3D = ![(coxeterPrimitiveRoot 6)⁻¹, -1, coxeterPrimitiveRoot 6] := by rfl

/-- Explicit eigenvector relations and ray-real pairings for `matrixCG2_3D` (`\label{eq:0G2}`). -/
theorem g2_matrixCG2_3D_eigenvectors :
    g2CoxeterPlaneVector3D = (fun c ↦ ∑ j : Fin 2,
      (if g2BipartitePartition.isWhite j.succ then -(coxeterHalfRoot 6)⁻¹ * (g2PerronVector j : ℂ)
        else (g2PerronVector j : ℂ)) * ((g2FundWeight3D j).ofLp c : ℂ)) ∧
      (matrixCG2_3D.map (algebraMap ℝ ℂ)) *ᵥ g2CoxeterPlaneVector3D =
        coxeterPrimitiveRoot 6 • g2CoxeterPlaneVector3D ∧
      (matrixCG2_3Dᵀ.map (algebraMap ℝ ℂ)) *ᵥ g2CoxeterPlaneVector3D =
        (coxeterPrimitiveRoot 6)⁻¹ • g2CoxeterPlaneVector3D ∧
      (matrixCG2_3Dᵀ.map (algebraMap ℝ ℂ)) *ᵥ star g2CoxeterPlaneVector3D =
        coxeterPrimitiveRoot 6 • star g2CoxeterPlaneVector3D ∧
      realPairing g2CoxeterPlaneVector3D (g2Root3D 2) = (3 : ℂ) ∧
      coxeterHalfRoot 6 * realPairing g2CoxeterPlaneVector3D (-g2Root3D 1) =
        ((Real.sqrt 3 : ℝ) : ℂ) := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hMT : (matrixCG2_3Dᵀ.map (algebraMap ℝ ℂ)) *ᵥ g2CoxeterPlaneVector3D =
      (coxeterPrimitiveRoot 6)⁻¹ • g2CoxeterPlaneVector3D := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matrixCG2_3D_def,
      g2CoxeterPlaneVector3D_def, coxeterPrimitiveRoot_six_inv, coxeterPrimitiveRoot_six]
    fin_cases i <;> simp <;> ring_nf <;> simp [hsq3] <;> ring
  refine ⟨funext fun c ↦ ?_, funext fun i ↦ ?_, hMT,
      mulVec_star_eig matrixCG2_3Dᵀ g2CoxeterPlaneVector3D hMT, ?_, ?_⟩
  · rw [Fin.sum_univ_two, g2CoxeterPlaneVector3D_def, g2FundWeight3D_def, g2PerronVector_def]
    simp only [g2BipartitePartition_isWhite_eq, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    rw [coxeterHalfRoot_six_inv, coxeterPrimitiveRoot_six_inv, coxeterPrimitiveRoot_six]
    fin_cases c <;> simp <;> ring_nf <;> simp [hsq3] <;> ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matrixCG2_3D_def,
      g2CoxeterPlaneVector3D_def, coxeterPrimitiveRoot_six_inv, coxeterPrimitiveRoot_six]
    fin_cases i <;> simp <;> ring_nf <;> simp [hsq3] <;> ring
  · rw [realPairing_def, Fin.sum_univ_three, g2CoxeterPlaneVector3D_def, g2Root3D_def,
      coxeterPrimitiveRoot_six_inv, coxeterPrimitiveRoot_six]; simp; ring
  · rw [map_neg, realPairing_def, Fin.sum_univ_three, g2CoxeterPlaneVector3D_def, g2Root3D_def,
      coxeterHalfRoot_six, coxeterPrimitiveRoot_six_inv, coxeterPrimitiveRoot_six]
    simp; ring_nf; simp [hsq3]; ring

private noncomputable def τ12 : ℝ := 2 * Real.cos (Real.pi / 12)
private lemma τ12_sq_eq : τ12 ^ 2 = 2 + Real.sqrt 3 := by
  have hcr : Real.cos (2 * (Real.pi / 12)) = 2 * Real.cos (Real.pi / 12) ^ 2 - 1 := by
    exact_mod_cast (by push_cast; exact Complex.cos_two_mul _ :
      Complex.cos ((2 * (Real.pi / 12) : ℝ) : ℂ) =
        2 * Complex.cos ((Real.pi / 12 : ℝ) : ℂ) ^ 2 - 1)
  rw [show (2 : ℝ) * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at hcr
  rw [τ12]; linarith
private lemma τ12_poly : τ12 ^ 4 - 4 * τ12 ^ 2 + 1 = 0 := by
  have hsq : (τ12 ^ 2 - 2) ^ 2 = 3 := by
    rw [show τ12 ^ 2 - 2 = Real.sqrt 3 by linarith [τ12_sq_eq], Real.sq_sqrt (by norm_num)]
  linarith
private lemma τ12_pos : 0 < τ12 := by
  have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 12)
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [τ12]; linarith

/-- Perron--Frobenius eigenvector `[1, τ, τ² - 1, τ (τ² - 3)]` of `F₄` for `τ = 2 cos(π/12)`. -/
noncomputable def f4PerronVector : Fin 4 → ℝ
  | 0 => 1 | 1 => τ12 | 2 => τ12 ^ 2 - 1 | 3 => τ12 * (τ12 ^ 2 - 3)
theorem f4PerronVector_def : f4PerronVector =
    let τ := 2 * Real.cos (Real.pi / 12); ![1, τ, τ ^ 2 - 1, τ * (τ ^ 2 - 3)] := by
  ext k; fin_cases k <;> rfl
theorem f4PerronVector_pos (j : Fin 4) : 0 < f4PerronVector j := by
  have hτ := τ12_pos; have hτ2 := τ12_sq_eq
  have hs3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  fin_cases j <;> dsimp only [f4PerronVector]
  exacts [by norm_num, hτ, by linarith, mul_pos hτ (by linarith)]

/-- Bipartite Coxeter-plane eigenvector `v₀` of `F₄⁽¹⁾` (`h = 12`, `\label{eq:laF4}`). -/
noncomputable def f4CoxeterPlaneVector : Fin 4 → ℂ :=
  bipartiteCoxeterVector (h := 12) (fun k : Fin 4 ↦ f4BipartitePartition.isWhite k.succ)
    f4FundWeight f4PerronVector
theorem f4CoxeterPlaneVector_def :
    f4CoxeterPlaneVector = bipartiteCoxeterVector (h := 12)
      (fun k : Fin 4 ↦ f4BipartitePartition.isWhite k.succ) f4FundWeight f4PerronVector := by rfl

/-- Unconditional Coxeter-plane realization for `F₄⁽¹⁾` (`h = 12`). -/
theorem f4_coxeterPlane_realization :
    let isW : Fin 4 → Bool := fun k ↦ f4BipartitePartition.isWhite k.succ
    let Sb := (((List.finRange 4).filter fun k ↦ !isW k).map f4SimpleRoot).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    let Sw := (((List.finRange 4).filter fun k ↦ isW k).map f4SimpleRoot).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    complexifyLinearMap (Sw.comp Sb) f4CoxeterPlaneVector =
        coxeterPrimitiveRoot 12 • f4CoxeterPlaneVector ∧
      complexifyLinearMap Sb f4CoxeterPlaneVector = -star f4CoxeterPlaneVector ∧
      complexifyLinearMap Sw (coxeterHalfRoot 12 • f4CoxeterPlaneVector) =
        -star (coxeterHalfRoot 12 • f4CoxeterPlaneVector) ∧
      (∀ j, isW j = false → realPairing f4CoxeterPlaneVector (f4SimpleRoot j) =
        ((inner ℝ (f4SimpleRoot j) (f4SimpleRoot j) / 2 * f4PerronVector j : ℝ) : ℂ)) ∧
      (∀ k, isW k = true → coxeterHalfRoot 12 * realPairing f4CoxeterPlaneVector (-f4SimpleRoot k) =
        ((inner ℝ (f4SimpleRoot k) (f4SimpleRoot k) / 2 * f4PerronVector k : ℝ) : ℂ)) ∧
      (∀ j, isRayRealRoot 12 0 (realPairing f4CoxeterPlaneVector) (f4SimpleRoot j) ↔
        isW j = false) ∧
      (∀ j, isRayRealRoot 12 1 (realPairing f4CoxeterPlaneVector) (f4SimpleRoot j) ↔
        isW j = true) ∧
      (∀ j, realPairing f4CoxeterPlaneVector (f4SimpleRoot j) ≠ 0) := by
  have hres := bipartiteCoxeterPlane_of_cartan (r := 4) (h := 12) (by decide) f4BipartitePartition
    TauCeti.DynkinType.F4.cartanMatrix
    (by simpa only [f4AdmissibleRootDatum_simpleRoots] using f4_cartanMatrix_eq)
    f4FundWeight (by simpa only [f4AdmissibleRootDatum_simpleRoots] using f4_fundWeight_coroot_dual)
    f4PerronVector (fun j ↦ by
      rw [show (2 * Real.cos (Real.pi / (12 : ℕ)) : ℝ) = τ12 by norm_num [τ12],
        TauCeti.DynkinType.cartanMatrix_F4, CartanMatrix.F₄]
      fin_cases j <;> simp only [Finset.sum_filter, Fin.sum_univ_four,
        f4BipartitePartition_isWhite_eq, f4PerronVector] <;> norm_num <;> ring_nf
      linear_combination -τ12_poly) f4PerronVector_pos
  simpa only [f4CoxeterPlaneVector_def, f4AdmissibleRootDatum_simpleRoots] using hres

/-- Simple-root ray-real classification for `F₄⁽¹⁾` (`\label{eq:del01}`, `\label{eq:laF4}`):
`l₀` carries the black simple roots and `l₁` carries the white simple roots (and their
negatives). -/
theorem f4_rayReal_iff (j : Fin 4) :
    (isRayRealRoot 12 0 (realPairing f4CoxeterPlaneVector) (f4SimpleRoot j) ↔
      f4BipartitePartition.isWhite j.succ = false) ∧
    (isRayRealRoot 12 1 (realPairing f4CoxeterPlaneVector) (f4SimpleRoot j) ↔
      f4BipartitePartition.isWhite j.succ = true) ∧
    (isRayRealRoot 12 1 (realPairing f4CoxeterPlaneVector) (-f4SimpleRoot j) ↔
      f4BipartitePartition.isWhite j.succ = true) := by
  rw [isRayRealRoot_neg]
  exact ⟨f4_coxeterPlane_realization.2.2.2.2.2.1 j,
    f4_coxeterPlane_realization.2.2.2.2.2.2.1 j,
    f4_coxeterPlane_realization.2.2.2.2.2.2.1 j⟩

/-- Signed-basis vector `w₀ = diag(1, -1, 1, -1) v₀` matching `matrixCF4` (`\label{eq:CF4}`). -/
noncomputable def f4SignedCoxeterVector : Fin 4 → ℂ :=
  fun i ↦ ((![(1 : ℝ), -1, 1, -1] i : ℝ) : ℂ) * f4CoxeterPlaneVector i
theorem f4SignedCoxeterVector_def (i : Fin 4) :
    f4SignedCoxeterVector i = ((![(1 : ℝ), -1, 1, -1] i : ℝ) : ℂ) * f4CoxeterPlaneVector i := by
  rfl

/-- Explicit eigenvector relations for `matrixCF4` and `matrixCF4ᵀ` (`\label{eq:CF4}`). -/
theorem f4_matrixCF4_eigenvectors :
    (matrixCF4ᵀ.map (algebraMap ℝ ℂ)) *ᵥ f4SignedCoxeterVector =
        coxeterPrimitiveRoot 12 • f4SignedCoxeterVector ∧
      (matrixCF4.map (algebraMap ℝ ℂ)) *ᵥ f4SignedCoxeterVector =
        (coxeterPrimitiveRoot 12)⁻¹ • f4SignedCoxeterVector ∧
      (matrixCF4.map (algebraMap ℝ ℂ)) *ᵥ star f4SignedCoxeterVector =
        coxeterPrimitiveRoot 12 • star f4SignedCoxeterVector ∧
      (matrixCF4ᵀ.map (algebraMap ℝ ℂ)) *ᵥ star f4SignedCoxeterVector =
        (coxeterPrimitiveRoot 12)⁻¹ • star f4SignedCoxeterVector := by
  let s : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hs : ∀ i : Fin 4, s i * s i = 1 := fun i ↦ by fin_cases i <;> simp [s]
  have hM : ∀ i j : Fin 4, inner ℝ (stdBasisVec 4 i)
      ((reflList (((List.finRange 4).filter fun k ↦ !f4BipartitePartition.isWhite k.succ).map
          f4SimpleRoot) ∘ₗ
        reflList (((List.finRange 4).filter fun k ↦ f4BipartitePartition.isWhite k.succ).map
          f4SimpleRoot)) (stdBasisVec 4 j)) =
      s i * s j * matrixCF4 i j := fun i j ↦ by
    have hL1 : (((List.finRange 4).filter fun k ↦ !f4BipartitePartition.isWhite k.succ).map
        f4SimpleRoot) = [f4SimpleRoot 0, f4SimpleRoot 2] := by
      simp [List.finRange_succ, f4BipartitePartition_isWhite_eq]
    have hL2 : (((List.finRange 4).filter fun k ↦ f4BipartitePartition.isWhite k.succ).map
        f4SimpleRoot) = [f4SimpleRoot 1, f4SimpleRoot 3] := by
      simp [List.finRange_succ, f4BipartitePartition_isWhite_eq]
    rw [hL1, hL2]
    have hdiag := matrixCF4_eq_dihedralCoxeter i j; dsimp only at hdiag
    have hbi : s i • stdBasisVec 4 i = (![stdBasisVec 4 0, -stdBasisVec 4 1,
        stdBasisVec 4 2, -stdBasisVec 4 3] : Fin 4 → _) i := by fin_cases i <;> simp [s]
    have hbj : s j • stdBasisVec 4 j = (![stdBasisVec 4 0, -stdBasisVec 4 1,
        stdBasisVec 4 2, -stdBasisVec 4 3] : Fin 4 → _) j := by fin_cases j <;> simp [s]
    rw [← hbi, ← hbj, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hdiag
    have hL : s i * (s j * inner ℝ (stdBasisVec 4 i) ((reflList [f4SimpleRoot 0, f4SimpleRoot 2]
        ∘ₗ reflList [f4SimpleRoot 1, f4SimpleRoot 3]) (stdBasisVec 4 j))) = matrixCF4 i j := by
      simpa [reflList] using hdiag
    calc inner ℝ (stdBasisVec 4 i) _
        = (s i * s i) * (s j * s j) * inner ℝ (stdBasisVec 4 i) _ := by
          rw [hs i, hs j, one_mul, one_mul]
      _ = s i * s j * (s i * (s j * inner ℝ (stdBasisVec 4 i) _)) := by ring
      _ = s i * s j * matrixCF4 i j := by rw [hL]
  exact matrix_eig_via_signed_embed (h := 12) f4BipartitePartition (stdBasisVec 4)
    (inner_stdBasisVec 4) f4SimpleRoot
    (fun k ↦ by ext c; simp [embedBasis_apply, stdBasisVec_ofLp])
    matrixCF4 matrixCF4_orthogonal s hs hM f4CoxeterPlaneVector
    (by simpa only [f4AdmissibleRootDatum_simpleRoots] using f4_coxeterPlane_realization.1)

/-- Perron--Frobenius eigenvector `[1, τ (τ² - 3), τ, τ² - 1, τ, 1]` of `E₆` for
`τ = 2 cos(π/12)`. -/
noncomputable def e6PerronVector : Fin 6 → ℝ
  | 0 => 1 | 1 => τ12 * (τ12 ^ 2 - 3) | 2 => τ12 | 3 => τ12 ^ 2 - 1 | 4 => τ12 | 5 => 1
theorem e6PerronVector_def : e6PerronVector =
    let τ := 2 * Real.cos (Real.pi / 12); ![1, τ * (τ ^ 2 - 3), τ, τ ^ 2 - 1, τ, 1] := by
  ext k; fin_cases k <;> rfl
theorem e6PerronVector_pos (j : Fin 6) : 0 < e6PerronVector j := by
  have hτ := τ12_pos; have hτ2 := τ12_sq_eq
  have hs3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  fin_cases j <;> dsimp only [e6PerronVector]
  exacts [by norm_num, mul_pos hτ (by linarith), hτ, by linarith, hτ, by norm_num]

/-- Bipartite Coxeter-plane eigenvector `v₀` of `E₆⁽¹⁾` (`h = 12`, `\label{eq:laE6}`). -/
noncomputable def e6CoxeterPlaneVector : Fin 6 → ℂ :=
  bipartiteCoxeterVector (h := 12) (fun k : Fin 6 ↦ e6BipartitePartition.isWhite k.succ)
    e6FundWeight6D e6PerronVector
theorem e6CoxeterPlaneVector_def :
    e6CoxeterPlaneVector = bipartiteCoxeterVector (h := 12)
      (fun k : Fin 6 ↦ e6BipartitePartition.isWhite k.succ) e6FundWeight6D e6PerronVector := by rfl

/-- Unconditional Coxeter-plane realization for `E₆⁽¹⁾` (`h = 12`). -/
theorem e6_coxeterPlane_realization :
    let isW : Fin 6 → Bool := fun k ↦ e6BipartitePartition.isWhite k.succ
    let Sb := (((List.finRange 6).filter fun k ↦ !isW k).map e6SimpleRoot6D).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    let Sw := (((List.finRange 6).filter fun k ↦ isW k).map e6SimpleRoot6D).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    complexifyLinearMap (Sw.comp Sb) e6CoxeterPlaneVector =
        coxeterPrimitiveRoot 12 • e6CoxeterPlaneVector ∧
      complexifyLinearMap Sb e6CoxeterPlaneVector = -star e6CoxeterPlaneVector ∧
      complexifyLinearMap Sw (coxeterHalfRoot 12 • e6CoxeterPlaneVector) =
        -star (coxeterHalfRoot 12 • e6CoxeterPlaneVector) ∧
      (∀ j, isW j = false → realPairing e6CoxeterPlaneVector (e6SimpleRoot6D j) =
        ((e6PerronVector j : ℝ) : ℂ)) ∧
      (∀ k, isW k = true → coxeterHalfRoot 12 * realPairing e6CoxeterPlaneVector (-e6SimpleRoot6D k)
        = ((e6PerronVector k : ℝ) : ℂ)) ∧
      (∀ j, isRayRealRoot 12 0 (realPairing e6CoxeterPlaneVector) (e6SimpleRoot6D j) ↔
        isW j = false) ∧
      (∀ j, isRayRealRoot 12 1 (realPairing e6CoxeterPlaneVector) (e6SimpleRoot6D j) ↔
        isW j = true) ∧
      (∀ j, realPairing e6CoxeterPlaneVector (e6SimpleRoot6D j) ≠ 0) := by
  obtain ⟨hC, hω, hhalf⟩ := unitCartan_dual_scale (d := e6AdmissibleRootDatum)
    TauCeti.DynkinType.E6.cartanMatrix e6FundWeight6D
    (by simpa only [e6AdmissibleRootDatum_simpleRoots] using e6_cartanMatrix_eq)
    (fun j ↦ by rw [TauCeti.DynkinType.cartanMatrix_E6, CartanMatrix.E_six_eq]; fin_cases j <;> rfl)
    (by simpa only [e6AdmissibleRootDatum_simpleRoots] using e6_fundWeight6D_dual)
  simp only [e6AdmissibleRootDatum_simpleRoots] at hhalf
  have hres := bipartiteCoxeterPlane_of_cartan (r := 6) (h := 12) (by decide) e6BipartitePartition
    TauCeti.DynkinType.E6.cartanMatrix hC e6FundWeight6D hω e6PerronVector (fun j ↦ by
      rw [show (2 * Real.cos (Real.pi / (12 : ℕ)) : ℝ) = τ12 by norm_num [τ12],
        TauCeti.DynkinType.cartanMatrix_E6, CartanMatrix.E_six_eq]
      fin_cases j <;> simp only [Finset.sum_filter, Fin.sum_univ_six,
        e6BipartitePartition_isWhite_eq, e6PerronVector] <;> norm_num <;> ring_nf
      linear_combination -τ12_poly) e6PerronVector_pos
  simpa only [reflList, e6CoxeterPlaneVector_def, e6AdmissibleRootDatum_simpleRoots, hhalf,
    one_mul] using hres

/-- Simple-root ray-real classification for `E₆⁽¹⁾` (`\label{eq:del01}`, `\label{eq:laE6}`):
`l₀` carries the black simple roots `{α₂, α₃, α₅}` and `l₁` carries the white simple roots
`{α₁, α₄, α₆}` (and their negatives). -/
theorem e6_rayReal_iff (j : Fin 6) :
    (isRayRealRoot 12 0 (realPairing e6CoxeterPlaneVector) (e6SimpleRoot6D j) ↔
      e6BipartitePartition.isWhite j.succ = false) ∧
    (isRayRealRoot 12 1 (realPairing e6CoxeterPlaneVector) (e6SimpleRoot6D j) ↔
      e6BipartitePartition.isWhite j.succ = true) ∧
    (isRayRealRoot 12 1 (realPairing e6CoxeterPlaneVector) (-e6SimpleRoot6D j) ↔
      e6BipartitePartition.isWhite j.succ = true) := by
  rw [isRayRealRoot_neg]
  exact ⟨e6_coxeterPlane_realization.2.2.2.2.2.1 j,
    e6_coxeterPlane_realization.2.2.2.2.2.2.1 j,
    e6_coxeterPlane_realization.2.2.2.2.2.2.1 j⟩

/-- Explicit eigenvector relations for `matrixCE6` and `matrixCE6ᵀ` (`\label{eq:Ce6}`). -/
theorem e6_matrixCE6_eigenvectors :
    (matrixCE6ᵀ.map (algebraMap ℝ ℂ)) *ᵥ e6CoxeterPlaneVector =
        coxeterPrimitiveRoot 12 • e6CoxeterPlaneVector ∧
      (matrixCE6.map (algebraMap ℝ ℂ)) *ᵥ e6CoxeterPlaneVector =
        (coxeterPrimitiveRoot 12)⁻¹ • e6CoxeterPlaneVector ∧
      (matrixCE6.map (algebraMap ℝ ℂ)) *ᵥ star e6CoxeterPlaneVector =
        coxeterPrimitiveRoot 12 • star e6CoxeterPlaneVector ∧
      (matrixCE6ᵀ.map (algebraMap ℝ ℂ)) *ᵥ star e6CoxeterPlaneVector =
        (coxeterPrimitiveRoot 12)⁻¹ • star e6CoxeterPlaneVector := by
  simpa using matrix_eig_via_signed_embed (h := 12) e6BipartitePartition e6SubspaceBasis
    e6SubspaceBasis_orth e6SimpleRoot
    (fun k ↦ by
      rw [embedBasis_apply, e6AdmissibleRootDatum_simpleRoots]; exact e6SimpleRoot_eq_embed k)
    matrixCE6 matrixCE6_orthogonal (fun _ ↦ 1) (fun _ ↦ mul_one 1)
    (fun i j ↦ by
      have hL1 : (((List.finRange 6).filter fun k ↦ !e6BipartitePartition.isWhite k.succ).map
          e6SimpleRoot) = [e6SimpleRoot 1, e6SimpleRoot 2, e6SimpleRoot 4] := by
        simp [List.finRange_succ, e6BipartitePartition_isWhite_eq]
      have hL2 : (((List.finRange 6).filter fun k ↦ e6BipartitePartition.isWhite k.succ).map
          e6SimpleRoot) = [e6SimpleRoot 0, e6SimpleRoot 3, e6SimpleRoot 5] := by
        simp [List.finRange_succ, e6BipartitePartition_isWhite_eq]
      change inner ℝ (e6SubspaceBasis i) ((reflList _ ∘ₗ reflList _) (e6SubspaceBasis j)) = _
      rw [hL1, hL2, one_mul, one_mul]; simpa [reflList] using matrixCE6_eq_dihedralCoxeter i j)
    e6CoxeterPlaneVector
    (by simpa only [e6AdmissibleRootDatum_simpleRoots] using e6_coxeterPlane_realization.1)

private noncomputable def τ18 : ℝ := 2 * Real.cos (Real.pi / 18)
private lemma τ18_poly : τ18 ^ 6 - 6 * τ18 ^ 4 + 9 * τ18 ^ 2 - 3 = 0 := by
  let z : ℂ := Complex.exp (((Real.pi / 18 : ℝ) : ℂ) * Complex.I)
  have hz : (τ18 : ℂ) = z + z⁻¹ := by
    rw [τ18, Complex.ofReal_mul, Complex.ofReal_ofNat]; exact two_cos_eq_exp_add_inv _
  have hpow3 : z ^ 3 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz3 : z ^ 3 + (z ^ 3)⁻¹ = (Real.sqrt 3 : ℂ) := by
    rw [hpow3, ← two_cos_eq_exp_add_inv, Real.cos_pi_div_six]; push_cast; ring
  have hcubic : (τ18 : ℂ) ^ 3 - 3 * (τ18 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [hz, ← hz3]; field_simp [Complex.exp_ne_zero _]; ring
  have hsq : (τ18 ^ 3 - 3 * τ18) ^ 2 = 3 := by
    apply Complex.ofReal_injective
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast; rw [hcubic, hsq3]
  linear_combination hsq

/-- Perron--Frobenius eigenvector `[τ, τ² - 1, τ², τ³ - τ, τ⁴ - 3τ² + 1, τ⁵ - 4τ³ + 2τ,
τ⁶ - 5τ⁴ + 5τ² - 1]` of `E₇` for `τ = 2 cos(π/18)`. -/
noncomputable def e7PerronVector : Fin 7 → ℝ
  | 0 => τ18 | 1 => τ18 ^ 2 - 1 | 2 => τ18 ^ 2 | 3 => τ18 ^ 3 - τ18
  | 4 => τ18 ^ 4 - 3 * τ18 ^ 2 + 1 | 5 => τ18 ^ 5 - 4 * τ18 ^ 3 + 2 * τ18
  | 6 => τ18 ^ 6 - 5 * τ18 ^ 4 + 5 * τ18 ^ 2 - 1
theorem e7PerronVector_def : e7PerronVector =
    let τ := 2 * Real.cos (Real.pi / 18)
    ![τ, τ ^ 2 - 1, τ ^ 2, τ ^ 3 - τ, τ ^ 4 - 3 * τ ^ 2 + 1,
      τ ^ 5 - 4 * τ ^ 3 + 2 * τ, τ ^ 6 - 5 * τ ^ 4 + 5 * τ ^ 2 - 1] := by
  ext k; fin_cases k <;> rfl
theorem e7PerronVector_pos (j : Fin 7) : 0 < e7PerronVector j := by
  have hτ : 0 < τ18 := by
    have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 18)
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [τ18]; linarith
  obtain ⟨_, h1, h3, h4, h5, h6⟩ := perron_cheb_pos hτ (two_cos_div_gt_sqrt3 (by decide))
  fin_cases j <;> dsimp only [e7PerronVector]
  exacts [hτ, h1, by positivity, h3, h4, h5, h6]

/-- Bipartite Coxeter-plane eigenvector `v₀` of `E₇⁽¹⁾` (`h = 18`, `\label{eq:laE7}`). -/
noncomputable def e7CoxeterPlaneVector : Fin 7 → ℂ :=
  bipartiteCoxeterVector (h := 18) (fun k : Fin 7 ↦ e7BipartitePartition.isWhite k.succ)
    e7FundWeight7D e7PerronVector
theorem e7CoxeterPlaneVector_def :
    e7CoxeterPlaneVector = bipartiteCoxeterVector (h := 18)
      (fun k : Fin 7 ↦ e7BipartitePartition.isWhite k.succ) e7FundWeight7D e7PerronVector := by rfl

/-- Unconditional Coxeter-plane realization for `E₇⁽¹⁾` (`h = 18`). -/
theorem e7_coxeterPlane_realization :
    let isW : Fin 7 → Bool := fun k ↦ e7BipartitePartition.isWhite k.succ
    let Sb := (((List.finRange 7).filter fun k ↦ !isW k).map e7SimpleRoot7D).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    let Sw := (((List.finRange 7).filter fun k ↦ isW k).map e7SimpleRoot7D).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    complexifyLinearMap (Sw.comp Sb) e7CoxeterPlaneVector =
        coxeterPrimitiveRoot 18 • e7CoxeterPlaneVector ∧
      complexifyLinearMap Sb e7CoxeterPlaneVector = -star e7CoxeterPlaneVector ∧
      complexifyLinearMap Sw (coxeterHalfRoot 18 • e7CoxeterPlaneVector) =
        -star (coxeterHalfRoot 18 • e7CoxeterPlaneVector) ∧
      (∀ j, isW j = false → realPairing e7CoxeterPlaneVector (e7SimpleRoot7D j) =
        ((e7PerronVector j : ℝ) : ℂ)) ∧
      (∀ k, isW k = true → coxeterHalfRoot 18 * realPairing e7CoxeterPlaneVector (-e7SimpleRoot7D k)
        = ((e7PerronVector k : ℝ) : ℂ)) ∧
      (∀ j, isRayRealRoot 18 0 (realPairing e7CoxeterPlaneVector) (e7SimpleRoot7D j) ↔
        isW j = false) ∧
      (∀ j, isRayRealRoot 18 1 (realPairing e7CoxeterPlaneVector) (e7SimpleRoot7D j) ↔
        isW j = true) ∧
      (∀ j, realPairing e7CoxeterPlaneVector (e7SimpleRoot7D j) ≠ 0) := by
  obtain ⟨hC, hω, hhalf⟩ := unitCartan_dual_scale (d := e7AdmissibleRootDatum)
    TauCeti.DynkinType.E7.cartanMatrix e7FundWeight7D
    (by simpa only [e7AdmissibleRootDatum_simpleRoots] using e7_cartanMatrix_eq)
    (fun j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E7, CartanMatrix.E_seven_eq]; fin_cases j <;> rfl)
    (by simpa only [e7AdmissibleRootDatum_simpleRoots] using e7_fundWeight7D_dual)
  simp only [e7AdmissibleRootDatum_simpleRoots] at hhalf
  have hres := bipartiteCoxeterPlane_of_cartan (r := 7) (h := 18) (by decide) e7BipartitePartition
    TauCeti.DynkinType.E7.cartanMatrix hC e7FundWeight7D hω e7PerronVector (fun j ↦ by
      rw [show (2 * Real.cos (Real.pi / (18 : ℕ)) : ℝ) = τ18 by norm_num [τ18],
        TauCeti.DynkinType.cartanMatrix_E7, CartanMatrix.E_seven_eq]
      fin_cases j <;> simp only [Finset.sum_filter, Fin.sum_univ_seven,
        e7BipartitePartition_isWhite_eq, e7PerronVector] <;> norm_num <;> ring_nf
      linear_combination -τ18 * τ18_poly) e7PerronVector_pos
  simpa only [reflList, e7CoxeterPlaneVector_def, e7AdmissibleRootDatum_simpleRoots, hhalf,
    one_mul] using hres

/-- Simple-root ray-real classification for `E₇⁽¹⁾` (`\label{eq:del01}`, `\label{eq:laE7}`):
`l₀` carries the black simple roots `{α₁, α₄, α₆}` and `l₁` carries the white simple roots
`{α₂, α₃, α₅, α₇}` (and their negatives). -/
theorem e7_rayReal_iff (j : Fin 7) :
    (isRayRealRoot 18 0 (realPairing e7CoxeterPlaneVector) (e7SimpleRoot7D j) ↔
      e7BipartitePartition.isWhite j.succ = false) ∧
    (isRayRealRoot 18 1 (realPairing e7CoxeterPlaneVector) (e7SimpleRoot7D j) ↔
      e7BipartitePartition.isWhite j.succ = true) ∧
    (isRayRealRoot 18 1 (realPairing e7CoxeterPlaneVector) (-e7SimpleRoot7D j) ↔
      e7BipartitePartition.isWhite j.succ = true) := by
  rw [isRayRealRoot_neg]
  exact ⟨e7_coxeterPlane_realization.2.2.2.2.2.1 j,
    e7_coxeterPlane_realization.2.2.2.2.2.2.1 j,
    e7_coxeterPlane_realization.2.2.2.2.2.2.1 j⟩

/-- Explicit eigenvector relations for `matrixCE7` and `matrixCE7ᵀ` (`\label{eq:Ce7}`). -/
theorem e7_matrixCE7_eigenvectors :
    (matrixCE7ᵀ.map (algebraMap ℝ ℂ)) *ᵥ e7CoxeterPlaneVector =
        coxeterPrimitiveRoot 18 • e7CoxeterPlaneVector ∧
      (matrixCE7.map (algebraMap ℝ ℂ)) *ᵥ e7CoxeterPlaneVector =
        (coxeterPrimitiveRoot 18)⁻¹ • e7CoxeterPlaneVector ∧
      (matrixCE7.map (algebraMap ℝ ℂ)) *ᵥ star e7CoxeterPlaneVector =
        coxeterPrimitiveRoot 18 • star e7CoxeterPlaneVector ∧
      (matrixCE7ᵀ.map (algebraMap ℝ ℂ)) *ᵥ star e7CoxeterPlaneVector =
        (coxeterPrimitiveRoot 18)⁻¹ • star e7CoxeterPlaneVector := by
  simpa using matrix_eig_via_signed_embed (h := 18) e7BipartitePartition e7SubspaceBasis
    e7SubspaceBasis_orth e7SimpleRoot
    (fun k ↦ by
      rw [embedBasis_apply, e7AdmissibleRootDatum_simpleRoots]; exact e7SimpleRoot_eq_embed k)
    matrixCE7 matrixCE7_orthogonal (fun _ ↦ 1) (fun _ ↦ mul_one 1)
    (fun i j ↦ by
      have hL1 : (((List.finRange 7).filter fun k ↦ !e7BipartitePartition.isWhite k.succ).map
          e7SimpleRoot) = [e7SimpleRoot 0, e7SimpleRoot 3, e7SimpleRoot 5] := by
        simp [List.finRange_succ, e7BipartitePartition_isWhite_eq]
      have hL2 : (((List.finRange 7).filter fun k ↦ e7BipartitePartition.isWhite k.succ).map
          e7SimpleRoot) = [e7SimpleRoot 1, e7SimpleRoot 2, e7SimpleRoot 4, e7SimpleRoot 6] := by
        simp [List.finRange_succ, e7BipartitePartition_isWhite_eq]
      change inner ℝ (e7SubspaceBasis i) ((reflList _ ∘ₗ reflList _) (e7SubspaceBasis j)) = _
      rw [hL1, hL2, one_mul, one_mul]; simpa [reflList] using matrixCE7_eq_dihedralCoxeter i j)
    e7CoxeterPlaneVector
    (by simpa only [e7AdmissibleRootDatum_simpleRoots] using e7_coxeterPlane_realization.1)

private noncomputable def τ30 : ℝ := 2 * Real.cos (Real.pi / 30)
private lemma τ30_poly : τ30 ^ 8 - 7 * τ30 ^ 6 + 14 * τ30 ^ 4 - 8 * τ30 ^ 2 + 1 = 0 := by
  let z : ℂ := Complex.exp (((Real.pi / 30 : ℝ) : ℂ) * Complex.I)
  have hz : (τ30 : ℂ) = z + z⁻¹ := by
    rw [τ30, Complex.ofReal_mul, Complex.ofReal_ofNat]; exact two_cos_eq_exp_add_inv _
  have hpow5 : z ^ 5 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz5 : z ^ 5 + (z ^ 5)⁻¹ = (Real.sqrt 3 : ℂ) := by
    rw [hpow5, ← two_cos_eq_exp_add_inv, Real.cos_pi_div_six]; push_cast; ring
  have hquint : (τ30 : ℂ) ^ 5 - 5 * (τ30 : ℂ) ^ 3 + 5 * (τ30 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [hz, ← hz5]; field_simp [Complex.exp_ne_zero _]; ring
  have hsq : (τ30 ^ 5 - 5 * τ30 ^ 3 + 5 * τ30) ^ 2 - 3 = 0 := by
    have h1 : (τ30 ^ 5 - 5 * τ30 ^ 3 + 5 * τ30) ^ 2 = 3 := by
      apply Complex.ofReal_injective
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      push_cast; rw [hquint, hsq3]
    linarith
  have hfac : (τ30 ^ 2 - 3) * (τ30 ^ 8 - 7 * τ30 ^ 6 + 14 * τ30 ^ 4 - 8 * τ30 ^ 2 + 1) = 0 := by
    linear_combination hsq
  have hτ2 : Real.sqrt 3 < τ30 ^ 2 - 2 := two_cos_div_gt_sqrt3 (by decide)
  have hs3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (mul_eq_zero.mp hfac).resolve_left (by linarith)

/-- Perron--Frobenius eigenvector `[τ, τ² - 1, τ², τ³ - τ, τ⁴ - 3τ² + 1, τ⁵ - 4τ³ + 2τ,
τ⁶ - 5τ⁴ + 5τ² - 1, τ⁷ - 6τ⁵ + 9τ³ - 3τ]` of `E₈` for `τ = 2 cos(π/30)`. -/
noncomputable def e8PerronVector : Fin 8 → ℝ
  | 0 => τ30 | 1 => τ30 ^ 2 - 1 | 2 => τ30 ^ 2 | 3 => τ30 ^ 3 - τ30
  | 4 => τ30 ^ 4 - 3 * τ30 ^ 2 + 1 | 5 => τ30 ^ 5 - 4 * τ30 ^ 3 + 2 * τ30
  | 6 => τ30 ^ 6 - 5 * τ30 ^ 4 + 5 * τ30 ^ 2 - 1
  | 7 => τ30 ^ 7 - 6 * τ30 ^ 5 + 9 * τ30 ^ 3 - 3 * τ30
theorem e8PerronVector_def : e8PerronVector =
    let τ := 2 * Real.cos (Real.pi / 30)
    ![τ, τ ^ 2 - 1, τ ^ 2, τ ^ 3 - τ, τ ^ 4 - 3 * τ ^ 2 + 1,
      τ ^ 5 - 4 * τ ^ 3 + 2 * τ, τ ^ 6 - 5 * τ ^ 4 + 5 * τ ^ 2 - 1,
      τ ^ 7 - 6 * τ ^ 5 + 9 * τ ^ 3 - 3 * τ] := by
  ext k; fin_cases k <;> rfl
theorem e8PerronVector_pos (j : Fin 8) : 0 < e8PerronVector j := by
  have hτ : 0 < τ30 := by
    have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 30)
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [τ30]; linarith
  obtain ⟨_, h1, h3, h4, h5, h6⟩ := perron_cheb_pos hτ (two_cos_div_gt_sqrt3 (by decide))
  fin_cases j <;> dsimp only [e8PerronVector]
  exacts [hτ, h1, by positivity, h3, h4, h5, h6,
    pos_of_mul_pos_right (a := τ30) (by
      have h7 : τ30 * (τ30 ^ 7 - 6 * τ30 ^ 5 + 9 * τ30 ^ 3 - 3 * τ30) =
          τ30 ^ 6 - 5 * τ30 ^ 4 + 5 * τ30 ^ 2 - 1 := by linear_combination τ30_poly
      linarith) hτ.le]

/-- Bipartite Coxeter-plane eigenvector `v₀` of `E₈⁽¹⁾` (`h = 30`, `\label{eq:laE8}`). -/
noncomputable def e8CoxeterPlaneVector : Fin 8 → ℂ :=
  bipartiteCoxeterVector (h := 30) (fun k : Fin 8 ↦ e8BipartitePartition.isWhite k.succ)
    e8FundWeight e8PerronVector
theorem e8CoxeterPlaneVector_def :
    e8CoxeterPlaneVector = bipartiteCoxeterVector (h := 30)
      (fun k : Fin 8 ↦ e8BipartitePartition.isWhite k.succ) e8FundWeight e8PerronVector := by rfl

/-- Unconditional Coxeter-plane realization for `E₈⁽¹⁾` (`h = 30`). -/
theorem e8_coxeterPlane_realization :
    let isW : Fin 8 → Bool := fun k ↦ e8BipartitePartition.isWhite k.succ
    let Sb := (((List.finRange 8).filter fun k ↦ !isW k).map e8SimpleRoot).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    let Sw := (((List.finRange 8).filter fun k ↦ isW k).map e8SimpleRoot).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    complexifyLinearMap (Sw.comp Sb) e8CoxeterPlaneVector =
        coxeterPrimitiveRoot 30 • e8CoxeterPlaneVector ∧
      complexifyLinearMap Sb e8CoxeterPlaneVector = -star e8CoxeterPlaneVector ∧
      complexifyLinearMap Sw (coxeterHalfRoot 30 • e8CoxeterPlaneVector) =
        -star (coxeterHalfRoot 30 • e8CoxeterPlaneVector) ∧
      (∀ j, isW j = false → realPairing e8CoxeterPlaneVector (e8SimpleRoot j) =
        ((e8PerronVector j : ℝ) : ℂ)) ∧
      (∀ k, isW k = true → coxeterHalfRoot 30 * realPairing e8CoxeterPlaneVector (-e8SimpleRoot k) =
        ((e8PerronVector k : ℝ) : ℂ)) ∧
      (∀ j, isRayRealRoot 30 0 (realPairing e8CoxeterPlaneVector) (e8SimpleRoot j) ↔
        isW j = false) ∧
      (∀ j, isRayRealRoot 30 1 (realPairing e8CoxeterPlaneVector) (e8SimpleRoot j) ↔
        isW j = true) ∧
      (∀ j, realPairing e8CoxeterPlaneVector (e8SimpleRoot j) ≠ 0) := by
  obtain ⟨hC, hω, hhalf⟩ := unitCartan_dual_scale (d := e8AdmissibleRootDatum)
    TauCeti.DynkinType.E8.cartanMatrix e8FundWeight
    (by simpa only [e8AdmissibleRootDatum_simpleRoots] using e8_cartanMatrix_eq)
    (fun j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E8, CartanMatrix.E_eight_eq]; fin_cases j <;> rfl)
    (by simpa only [e8AdmissibleRootDatum_simpleRoots] using e8_fundWeight_dual)
  simp only [e8AdmissibleRootDatum_simpleRoots] at hhalf
  have hres := bipartiteCoxeterPlane_of_cartan (r := 8) (h := 30) (by decide) e8BipartitePartition
    TauCeti.DynkinType.E8.cartanMatrix hC e8FundWeight hω e8PerronVector (fun j ↦ by
      rw [show (2 * Real.cos (Real.pi / (30 : ℕ)) : ℝ) = τ30 by norm_num [τ30],
        TauCeti.DynkinType.cartanMatrix_E8, CartanMatrix.E_eight_eq]
      fin_cases j <;> simp only [Finset.sum_filter, Fin.sum_univ_eight,
        e8BipartitePartition_isWhite_eq, e8PerronVector] <;> norm_num <;> ring_nf
      linear_combination -τ30_poly) e8PerronVector_pos
  simpa only [reflList, e8CoxeterPlaneVector_def, e8AdmissibleRootDatum_simpleRoots, hhalf,
    one_mul] using hres

/-- Simple-root ray-real classification for `E₈⁽¹⁾` (`\label{eq:del01}`, `\label{eq:laE8}`):
`l₀` carries the black simple roots `{α₁, α₄, α₆, α₈}` and `l₁` carries the white simple roots
`{α₂, α₃, α₅, α₇}` (and their negatives). -/
theorem e8_rayReal_iff (j : Fin 8) :
    (isRayRealRoot 30 0 (realPairing e8CoxeterPlaneVector) (e8SimpleRoot j) ↔
      e8BipartitePartition.isWhite j.succ = false) ∧
    (isRayRealRoot 30 1 (realPairing e8CoxeterPlaneVector) (e8SimpleRoot j) ↔
      e8BipartitePartition.isWhite j.succ = true) ∧
    (isRayRealRoot 30 1 (realPairing e8CoxeterPlaneVector) (-e8SimpleRoot j) ↔
      e8BipartitePartition.isWhite j.succ = true) := by
  rw [isRayRealRoot_neg]
  exact ⟨e8_coxeterPlane_realization.2.2.2.2.2.1 j,
    e8_coxeterPlane_realization.2.2.2.2.2.2.1 j,
    e8_coxeterPlane_realization.2.2.2.2.2.2.1 j⟩

/-- Explicit eigenvector relations for `matrixCE8` and `matrixCE8ᵀ` (`\label{eq:CE8}`). -/
theorem e8_matrixCE8_eigenvectors :
    (matrixCE8ᵀ.map (algebraMap ℝ ℂ)) *ᵥ e8CoxeterPlaneVector =
        coxeterPrimitiveRoot 30 • e8CoxeterPlaneVector ∧
      (matrixCE8.map (algebraMap ℝ ℂ)) *ᵥ e8CoxeterPlaneVector =
        (coxeterPrimitiveRoot 30)⁻¹ • e8CoxeterPlaneVector ∧
      (matrixCE8.map (algebraMap ℝ ℂ)) *ᵥ star e8CoxeterPlaneVector =
        coxeterPrimitiveRoot 30 • star e8CoxeterPlaneVector ∧
      (matrixCE8ᵀ.map (algebraMap ℝ ℂ)) *ᵥ star e8CoxeterPlaneVector =
        (coxeterPrimitiveRoot 30)⁻¹ • star e8CoxeterPlaneVector := by
  simpa using matrix_eig_via_signed_embed (h := 30) e8BipartitePartition (stdBasisVec 8)
    (inner_stdBasisVec 8) e8SimpleRoot (fun k ↦ by ext i; simp [embedBasis_apply, stdBasisVec_ofLp])
    matrixCE8 matrixCE8_orthogonal (fun _ ↦ 1) (fun _ ↦ mul_one 1)
    (fun i j ↦ by
      have hL1 : (((List.finRange 8).filter fun k ↦ !e8BipartitePartition.isWhite k.succ).map
          e8SimpleRoot) = [e8SimpleRoot 0, e8SimpleRoot 3, e8SimpleRoot 5, e8SimpleRoot 7] := by
        simp [List.finRange_succ, e8BipartitePartition_isWhite_eq]
      have hL2 : (((List.finRange 8).filter fun k ↦ e8BipartitePartition.isWhite k.succ).map
          e8SimpleRoot) = [e8SimpleRoot 1, e8SimpleRoot 2, e8SimpleRoot 4, e8SimpleRoot 6] := by
        simp [List.finRange_succ, e8BipartitePartition_isWhite_eq]
      have hdiag := matrixCE8_eq_dihedralCoxeter i j
      dsimp only at hdiag
      change inner ℝ (stdBasisVec 8 i) ((reflList _ ∘ₗ reflList _) (stdBasisVec 8 j)) = _
      rw [hL1, hL2, one_mul, one_mul]
      simp only [reflList, List.foldr_cons, List.foldr_nil, LinearMap.comp_id]
      convert hdiag)
    e8CoxeterPlaneVector
    (by simpa only [e8AdmissibleRootDatum_simpleRoots] using e8_coxeterPlane_realization.1)

end Papers.arxiv_2205_03844
