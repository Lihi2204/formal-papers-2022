module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Somlai, "A new proof of Rédei's
   theorem on the number of directions", arXiv:2212.12823v1, https://arxiv.org/abs/2212.12823.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2212_12823.PolyValueSum
public import Papers.arxiv_2212_12823.SpecialDirections

import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# The Kiss–Somlai Lemma

This module formalizes the Kiss–Somlai lemma on `k`-special projective directions of subsets of
cardinality `k * p` in `ZMod p × ZMod p`, corresponding to Lemma 2.1 of
Gábor Somlai, *A new proof of Rédei's theorem on the number of directions*
(`main.tex`, `arXiv:2212.12823v1`).

## Main declarations

* `Papers.arxiv_2212_12823.reducedProjPoly`, `reducedProjPoly_def`, `eval_reducedProjPoly`,
  `natDegree_reducedProjPoly_lt`, `modByMonic_reducedProjPoly`, `reducedProjPoly_eq_iff`,
  `one_le_natDegree_reducedProjPoly_iff`, `sum_eval_reducedProjPoly`,
  `polyValueSum_reducedProjPoly`, `natDegree_reducedProjPoly_le_sub_two_of_dvd_card`.
* `Papers.arxiv_2212_12823.horizProjPoly`, `horizProjPoly_def`, `eval_horizProjPoly`.
* `Papers.arxiv_2212_12823.kiss_somlai_lemma`, `kiss_somlai_lemma_of_not_isConst`,
  `kiss_somlai_lemma_affine`, `kiss_somlai_lemma_horiz`, `kiss_somlai_unrepaired_counterexample`,
  `not_kiss_somlai_unrepaired`.
* `Papers.arxiv_2212_12823.witness_kiss_somlai_parabola_five`,
  `witness_kiss_somlai_k_two_three`.

## Source correspondence

* `main.tex` (`arXiv:2212.12823v1`), Section 2
  (Lemma 2.1, lines 281–285): `Papers.arxiv_2212_12823.reducedProjPoly`,
  `kiss_somlai_lemma`, `kiss_somlai_lemma_of_not_isConst`, `kiss_somlai_lemma_affine`, and
  `kiss_somlai_lemma_horiz`.

## Formalization notes

In `main.tex` (`arXiv:2212.12823v1`), Section 2
(Lemma 2.1, lines 281–284) omits the assumption that the projection function `r` is
non-constant (`1 ≤ (reducedProjPoly A).natDegree`, or `¬ IsConstPolyFun (reducedProjPoly A)`).
For the horizontal line `A = {(i, 0) | i : ZMod p}` with `k = 1`, `reducedProjPoly A = 1` has
degree `0`, whereas `specialDirs (ZMod p) 1 A` has cardinality `1 < 0 + 2`
(`Papers.arxiv_2212_12823.kiss_somlai_unrepaired_counterexample`,
`Papers.arxiv_2212_12823.not_kiss_somlai_unrepaired`).
-/

@[expose] public section

namespace Papers.arxiv_2212_12823

open Finset Polynomial FiniteField
open scoped LinearAlgebra.Projectivization

section ReducedProjPoly

/-- The unique polynomial of degree `< p` over `ZMod p` interpolating the vertical projection counts
`i ↦ (verticalProjCount A i : ZMod p)`. -/
noncomputable def reducedProjPoly {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) :
    Polynomial (ZMod p) :=
  Lagrange.interpolate Finset.univ id (fun i : ZMod p ↦ (verticalProjCount A i : ZMod p))

/-- Definitional unfolding of `Papers.arxiv_2212_12823.reducedProjPoly`. -/
theorem reducedProjPoly_def {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) :
    reducedProjPoly A =
      Lagrange.interpolate Finset.univ id (fun i : ZMod p ↦ (verticalProjCount A i : ZMod p)) :=
  rfl

/-- Evaluating `reducedProjPoly A` at `i : ZMod p` recovers `(verticalProjCount A i : ZMod p)`. -/
@[simp]
theorem eval_reducedProjPoly {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) (i : ZMod p) :
    (reducedProjPoly A).eval i = (verticalProjCount A i : ZMod p) := by
  rw [reducedProjPoly_def]
  exact Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn (Finset.mem_univ i)

/-- The natural degree of `reducedProjPoly A` is strictly less than `p`. -/
theorem natDegree_reducedProjPoly_lt {p : ℕ} [hp : Fact p.Prime] (A : Set (ZMod p × ZMod p)) :
    (reducedProjPoly A).natDegree < p := by
  by_cases h0 : reducedProjPoly A = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact hp.out.pos
  · have hdeg : (reducedProjPoly A).degree < #(Finset.univ : Finset (ZMod p)) := by
      rw [reducedProjPoly_def]
      exact Lagrange.degree_interpolate_lt _ Function.injective_id.injOn
    rw [Polynomial.degree_eq_natDegree h0, Finset.card_univ, ZMod.card p] at hdeg
    exact_mod_cast hdeg

/-- `reducedProjPoly A` equals its own Euclidean remainder modulo `X ^ p - X`. -/
theorem modByMonic_reducedProjPoly {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) :
    reducedProjPoly A %ₘ (Polynomial.X ^ p - Polynomial.X) = reducedProjPoly A :=
  modByMonic_X_pow_sub_X_eq_self (natDegree_reducedProjPoly_lt A)

/-- A polynomial `g` of `natDegree < p` equals `reducedProjPoly A` if and only if its evaluations
match `(verticalProjCount A i : ZMod p)` at every `i : ZMod p`. -/
theorem reducedProjPoly_eq_iff {p : ℕ} [Fact p.Prime] {A : Set (ZMod p × ZMod p)}
    {g : Polynomial (ZMod p)} (hdeg : g.natDegree < p) :
    g = reducedProjPoly A ↔ ∀ i : ZMod p, g.eval i = (verticalProjCount A i : ZMod p) := by
  constructor
  · rintro rfl i; exact eval_reducedProjPoly A i
  · intro heval
    rw [reducedProjPoly_def]
    refine Lagrange.eq_interpolate_of_eval_eq _ Function.injective_id.injOn ?_
      fun i _ ↦ heval i
    rw [Finset.card_univ, ZMod.card p]
    by_cases hg0 : g = 0
    · subst hg0; simp
    · rw [Polynomial.degree_eq_natDegree hg0]; exact_mod_cast hdeg

/-- `reducedProjPoly A` has `natDegree ≥ 1` if and only if it is not a constant polynomial
function on `ZMod p`. -/
theorem one_le_natDegree_reducedProjPoly_iff {p : ℕ} [Fact p.Prime]
    {A : Set (ZMod p × ZMod p)} :
    1 ≤ (reducedProjPoly A).natDegree ↔ ¬ IsConstPolyFun (reducedProjPoly A) := by
  rw [isConstPolyFun_iff_natDegree_modByMonic_eq_zero, modByMonic_reducedProjPoly]
  omega

/-- The values of `reducedProjPoly A` over `ZMod p` sum to `(A.ncard : ZMod p)`. -/
theorem sum_eval_reducedProjPoly {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) :
    ∑ i : ZMod p, (reducedProjPoly A).eval i = (A.ncard : ZMod p) := by
  simp_rw [eval_reducedProjPoly]
  rw [← Nat.cast_sum, sum_verticalProjCount]

/-- When all vertical fibers of `A` have size `< p`, the lifted integer value sum of
`reducedProjPoly A` equals `A.ncard`. -/
theorem polyValueSum_reducedProjPoly {p : ℕ} [Fact p.Prime] {A : Set (ZMod p × ZMod p)}
    (h : ∀ i : ZMod p, verticalProjCount A i < p) :
    polyValueSum p (reducedProjPoly A) = A.ncard := by
  rw [polyValueSum_def]
  simp_rw [eval_reducedProjPoly, ZMod.val_natCast]
  have hmod : ∀ i : ZMod p, verticalProjCount A i % p = verticalProjCount A i :=
    fun i ↦ Nat.mod_eq_of_lt (h i)
  simp_rw [hmod]
  exact sum_verticalProjCount A

/-- If `p ∣ A.ncard`, then `reducedProjPoly A` has `natDegree ≤ p - 2`. -/
theorem natDegree_reducedProjPoly_le_sub_two_of_dvd_card {p : ℕ} [Fact p.Prime]
    {A : Set (ZMod p × ZMod p)} (h : p ∣ A.ncard) :
    (reducedProjPoly A).natDegree ≤ p - 2 := by
  have hsum : ∑ i : ZMod p, (reducedProjPoly A).eval i = 0 := by
    rw [sum_eval_reducedProjPoly, ZMod.natCast_eq_zero_iff]; exact h
  rw [FiniteField.sum_eval_eq_zero_iff_natDegree_modByMonic_le, ZMod.card p,
    modByMonic_reducedProjPoly] at hsum
  exact hsum

/-- The reduced horizontal projection polynomial of `A`, obtained by swapping coordinates and
taking `reducedProjPoly`. -/
noncomputable def horizProjPoly {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) :
    Polynomial (ZMod p) :=
  reducedProjPoly (swapCoordAffineEquiv (ZMod p) '' A)

/-- Definitional unfolding of `Papers.arxiv_2212_12823.horizProjPoly`. -/
theorem horizProjPoly_def {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) :
    horizProjPoly A = reducedProjPoly (swapCoordAffineEquiv (ZMod p) '' A) :=
  rfl

/-- Evaluating `horizProjPoly A` at `j : ZMod p` recovers the horizontal fiber size
`({i : ZMod p | (i, j) ∈ A}.ncard : ZMod p)`. -/
@[simp]
theorem eval_horizProjPoly {p : ℕ} [Fact p.Prime] (A : Set (ZMod p × ZMod p)) (j : ZMod p) :
    (horizProjPoly A).eval j = ({i : ZMod p | (i, j) ∈ A}.ncard : ZMod p) := by
  rw [horizProjPoly_def, eval_reducedProjPoly, verticalProjCount_def]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨q, hq, hqeq⟩
    have hswap := congrArg (swapCoordAffineEquiv (ZMod p)).symm hqeq
    rw [AffineEquiv.symm_apply_apply, swapCoordAffineEquiv_symm_apply] at hswap
    simpa [hswap] using hq
  · intro hi; exact ⟨(i, j), hi, swapCoordAffineEquiv_apply (i, j)⟩

end ReducedProjPoly

section KissSomlaiLemma

private lemma natDegree_C_mul_X_sub_C_pow_le {R : Type*} [CommRing R] (a b : R) (j : ℕ) :
    ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j).natDegree ≤ j := by
  have hlin : (Polynomial.C a * Polynomial.X - Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])) (by simp))
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j hlin)

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_C_mul_X_sub_C_pow {R : Type*} [CommRing R] (a b : R) (j : ℕ) :
    ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j).coeff j = a ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_sub, Polynomial.coeff_sub, ← mul_assoc, mul_comm _ (Polynomial.C a),
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, mul_comm _ (Polynomial.C b),
      Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (natDegree_C_mul_X_sub_C_pow_le a b j)),
      mul_zero, sub_zero, ih, pow_succ']

private lemma verticalDir_mem_specialDirs_of_natDegree_pos {p : ℕ} [hp : Fact p.Prime]
    {k : ℕ} {A : Set (ZMod p × ZMod p)} (hdeg : 1 ≤ (reducedProjPoly A).natDegree) :
    verticalDir (ZMod p) ∈ specialDirs (ZMod p) k A := by
  by_contra hnot
  rw [mem_specialDirs_iff, isSpecialDir_iff] at hnot
  push Not at hnot
  have hconst : ∀ i : ZMod p, verticalProjCount A i = k := fun i ↦ by
    rw [verticalProjCount_eq_line_ncard]
    exact hnot (AffineSubspace.mk' (i, (0 : ZMod p)) (verticalDir (ZMod p)).submodule)
      (AffineSubspace.direction_mk' _ _)
  have hcdeg : (Polynomial.C (k : ZMod p) : Polynomial (ZMod p)).natDegree < p := by
    rw [Polynomial.natDegree_C]; exact hp.out.pos
  have heq : Polynomial.C (k : ZMod p) = reducedProjPoly A :=
    (reducedProjPoly_eq_iff hcdeg).mpr fun i ↦ by simp [hconst i]
  have h0 : (reducedProjPoly A).natDegree = 0 := by rw [← heq, Polynomial.natDegree_C]
  omega

/-- **Kiss–Somlai lemma**: if `A ⊆ ZMod p × ZMod p` has cardinality `k * p` and its reduced
vertical projection polynomial `reducedProjPoly A` is non-constant (`1 ≤ natDegree`), then `A`
determines at least `(reducedProjPoly A).natDegree + 2` `k`-special projective directions. -/
theorem kiss_somlai_lemma {p : ℕ} [hp : Fact p.Prime] {k : ℕ} {A : Set (ZMod p × ZMod p)}
    (hA : A.ncard = k * p) (hdeg : 1 ≤ (reducedProjPoly A).natDegree) :
    (reducedProjPoly A).natDegree + 2 ≤ (specialDirs (ZMod p) k A).ncard := by
  classical
  have hv_mem := verticalDir_mem_specialDirs_of_natDegree_pos (k := k) hdeg
  have hr_le := natDegree_reducedProjPoly_le_sub_two_of_dvd_card ⟨k, by rw [hA, mul_comm]⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  let e : Option (ZMod p) ≃ ℙ (ZMod p) (ZMod p × ZMod p) :=
    Equiv.ofBijective (fun o ↦ Option.elim o (verticalDir (ZMod p)) (slopeDir (ZMod p))) ⟨
      by
        rintro (x | x) (y | y) h
        · rfl
        · exact absurd h (verticalDir_ne_slopeDir y)
        · exact absurd h (slopeDir_ne_verticalDir x)
        · exact congrArg some (slopeDir_inj.mp h),
      fun d ↦ by
        rcases eq_verticalDir_or_exists_slopeDir d with rfl | ⟨m, rfl⟩
        · exact ⟨none, rfl⟩
        · exact ⟨some m, rfl⟩⟩
  let S : Finset (ZMod p) :=
    Finset.univ.filter fun m : ZMod p ↦ slopeDir (ZMod p) m ∉ specialDirs (ZMod p) k A
  let T : Finset (Option (ZMod p)) :=
    Finset.univ.filter fun o ↦ e o ∈ specialDirs (ZMod p) k A
  have hT_card : T.card = (specialDirs (ZMod p) k A).ncard := by
    have himg : e '' (T : Set (Option (ZMod p))) = specialDirs (ZMod p) k A := by
      ext d
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T]
      exact ⟨fun ⟨o, ho, h⟩ ↦ h ▸ ho, fun hd ↦ ⟨e.symm d, by simpa using hd, e.apply_symm_apply d⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]
  have he_none : e none = verticalDir (ZMod p) := rfl
  have he_some : ∀ m : ZMod p, e (some m) = slopeDir (ZMod p) m := fun _ ↦ rfl
  have hTc_eq : Tᶜ = S.image some := by
    ext o
    rcases o with _ | m
    · simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false, not_not, T, he_none]
      exact hv_mem
    · simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Option.some.injEq, exists_eq_right, T, S, he_some]
  have hsum_dir : (specialDirs (ZMod p) k A).ncard + S.card = p + 1 := by
    have hc : T.card + Tᶜ.card = p + 1 := by
      rw [Finset.card_add_card_compl, Fintype.card_option, ZMod.card p]
    rwa [hT_card, hTc_eq,
      Finset.card_image_of_injective _ (Option.some_injective (α := ZMod p))] at hc
  by_contra! hlt
  let j : ℕ := p - 1 - (reducedProjPoly A).natDegree
  have hj1 : 1 ≤ j := by omega
  have hjS : j < S.card := by omega
  have hdeg_add : (reducedProjPoly A).natDegree + j = p - 1 := by omega
  let A_fin : Finset (ZMod p × ZMod p) := Finset.univ.filter (· ∈ A)
  let P : Polynomial (ZMod p) :=
    ∑ ab ∈ A_fin, (Polynomial.C ab.1 * Polynomial.X - Polynomial.C ab.2) ^ j
  let c₀ : ZMod p := (k : ZMod p) * ∑ c : ZMod p, c ^ j
  have hP_deg : P.degree ≤ (j : WithBot ℕ) :=
    (Polynomial.degree_sum_le A_fin _).trans (Finset.sup_le fun ab _ ↦
      Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.mpr (natDegree_C_mul_X_sub_C_pow_le ab.1 ab.2 j)))
  have hdiff_deg : (P - Polynomial.C c₀).degree < S.card :=
    (Polynomial.degree_sub_le _ _).trans_lt ((max_le hP_deg
      (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le j)))).trans_lt
      (WithBot.coe_lt_coe.mpr hjS))
  have heval_zero : ∀ m ∈ S, (P - Polynomial.C c₀).eval m = 0 := by
    intro m hm
    have hm_not : slopeDir (ZMod p) m ∉ specialDirs (ZMod p) k A := (Finset.mem_filter.mp hm).2
    have hfib_card : ∀ c : ZMod p, (A_fin.filter fun ab ↦ ab.1 * m - ab.2 = c).card = k := by
      intro c
      have hset : ((A_fin.filter fun ab ↦ ab.1 * m - ab.2 = c : Finset (ZMod p × ZMod p)) :
          Set (ZMod p × ZMod p)) = {ab ∈ A | ab.1 * m - ab.2 = c} := by ext ab; simp [A_fin]
      rw [← Set.ncard_coe_finset, hset]
      exact (notMem_specialDirs_slopeDir_iff k A m).mp hm_not c
    have hPm : P.eval m = c₀ := by
      calc P.eval m
          = ∑ ab ∈ A_fin, (ab.1 * m - ab.2) ^ j := by
              simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        _ = ∑ c : ZMod p, ∑ _ab ∈ A_fin.filter (fun ab ↦ ab.1 * m - ab.2 = c), c ^ j := by
              rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod p)))
                (g := fun ab ↦ ab.1 * m - ab.2) (fun _ _ ↦ Finset.mem_univ _)]
              exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ab hab ↦ by
                rw [(Finset.mem_filter.mp hab).2]
        _ = ∑ c : ZMod p, (k : ZMod p) * c ^ j :=
              Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_const, nsmul_eq_mul, hfib_card c]
        _ = c₀ := (Finset.mul_sum Finset.univ (fun c : ZMod p ↦ c ^ j) (k : ZMod p)).symm
    simp [hPm]
  have hP_eq : P = Polynomial.C c₀ :=
    sub_eq_zero.mp (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero S hdiff_deg heval_zero)
  have hcoeff_zero : P.coeff j = 0 := by rw [hP_eq, Polynomial.coeff_C_of_ne_zero (by omega)]
  have hcoeff_eq : P.coeff j = -(reducedProjPoly A).leadingCoeff := by
    have h1 : P.coeff j = ∑ ab ∈ A_fin, ab.1 ^ j := by
      dsimp only [P]; rw [coeff_finset_sum]
      exact Finset.sum_congr rfl fun ab _ ↦ coeff_C_mul_X_sub_C_pow ab.1 ab.2 j
    have hfib_v : ∀ i : ZMod p,
        (A_fin.filter fun ab ↦ ab.1 = i).card = verticalProjCount A i := by
      intro i
      rw [verticalProjCount_def, ← Set.ncard_coe_finset]
      have himg : (fun y : ZMod p ↦ (i, y)) '' {y : ZMod p | (i, y) ∈ A} =
          ((A_fin.filter fun ab ↦ ab.1 = i : Finset (ZMod p × ZMod p)) :
            Set (ZMod p × ZMod p)) := by
        ext ab
        simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, A_fin]
        exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨hy, rfl⟩,
          fun ⟨hab, h⟩ ↦ ⟨ab.2, h ▸ hab, Prod.ext h.symm rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h]
    have h2 : ∑ ab ∈ A_fin, ab.1 ^ j =
        ∑ i : ZMod p, (reducedProjPoly A * Polynomial.X ^ j).eval i := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod p)))
        (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∑ ab ∈ A_fin.filter (fun ab ↦ ab.1 = i), ab.1 ^ j =
          ∑ _ab ∈ A_fin.filter (fun ab ↦ ab.1 = i), i ^ j :=
        Finset.sum_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib_v i, ← eval_reducedProjPoly A i]
      simp
    have hmul_deg : (reducedProjPoly A * Polynomial.X ^ j).natDegree < p := by
      have hle := Polynomial.natDegree_mul_le (p := reducedProjPoly A) (q := Polynomial.X ^ j)
      rw [Polynomial.natDegree_X_pow] at hle; omega
    rw [h1, h2, FiniteField.sum_eval_eq_neg_coeff_modByMonic, ZMod.card p,
      modByMonic_X_pow_sub_X_eq_self hmul_deg, ← hdeg_add, Polynomial.coeff_mul_X_pow,
      Polynomial.leadingCoeff]
  have hr0 : reducedProjPoly A = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero]
    rw [hcoeff_eq, neg_eq_zero] at hcoeff_zero
    exact hcoeff_zero
  rw [hr0, Polynomial.natDegree_zero] at hdeg
  omega

/-- Constant-function formulation of `Papers.arxiv_2212_12823.kiss_somlai_lemma`. -/
theorem kiss_somlai_lemma_of_not_isConst {p : ℕ} [Fact p.Prime] {k : ℕ}
    {A : Set (ZMod p × ZMod p)} (hA : A.ncard = k * p)
    (hnc : ¬ IsConstPolyFun (reducedProjPoly A)) :
    (reducedProjPoly A).natDegree + 2 ≤ (specialDirs (ZMod p) k A).ncard :=
  kiss_somlai_lemma hA (one_le_natDegree_reducedProjPoly_iff.mpr hnc)

/-- Affine-equivariant version of `Papers.arxiv_2212_12823.kiss_somlai_lemma`: applying any
affine equivalence `e` before forming the reduced vertical projection polynomial still bounds
`(specialDirs (ZMod p) k A).ncard`. -/
theorem kiss_somlai_lemma_affine {p : ℕ} [Fact p.Prime] {k : ℕ} {A : Set (ZMod p × ZMod p)}
    (e : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p))
    (hA : A.ncard = k * p) (hdeg : 1 ≤ (reducedProjPoly (e '' A)).natDegree) :
    (reducedProjPoly (e '' A)).natDegree + 2 ≤ (specialDirs (ZMod p) k A).ncard := by
  rw [← ncard_specialDirs_image_affineEquiv k e A]
  refine kiss_somlai_lemma ?_ hdeg
  rw [Set.ncard_image_of_injective _ e.injective, hA]

/-- Horizontal projection version of `Papers.arxiv_2212_12823.kiss_somlai_lemma`. -/
theorem kiss_somlai_lemma_horiz {p : ℕ} [Fact p.Prime] {k : ℕ} {A : Set (ZMod p × ZMod p)}
    (hA : A.ncard = k * p) (hdeg : 1 ≤ (horizProjPoly A).natDegree) :
    (horizProjPoly A).natDegree + 2 ≤ (specialDirs (ZMod p) k A).ncard := by
  rw [horizProjPoly_def] at hdeg ⊢
  exact kiss_somlai_lemma_affine (swapCoordAffineEquiv (ZMod p)) hA hdeg

/-- Counterexample showing that the non-constancy hypothesis in
`Papers.arxiv_2212_12823.kiss_somlai_lemma` is necessary for every prime `p`: for the horizontal
line `A = {(i, 0) | i : ZMod p}` with `k = 1`, `reducedProjPoly A = 1` has degree `0`, whereas
`(specialDirs (ZMod p) 1 A).ncard = 1 < 0 + 2`. -/
theorem kiss_somlai_unrepaired_counterexample {p : ℕ} [hp : Fact p.Prime] :
    (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = 1 * p ∧
      reducedProjPoly (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))) = 1 ∧
      (reducedProjPoly (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).natDegree = 0 ∧
      specialDirs (ZMod p) 1 (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))) =
        {slopeDir (ZMod p) 0} ∧
      (specialDirs (ZMod p) 1 (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).ncard <
        (reducedProjPoly (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).natDegree + 2 := by
  have hA_card : (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = p :=
    ncard_range_zmod fun _ _ h ↦ congrArg Prod.fst h
  have hv_one : ∀ i : ZMod p,
      verticalProjCount (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))) i = 1 := by
    intro i
    have hset : {j : ZMod p | (i, j) ∈ Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))} = {0} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ h ▸ ⟨i, rfl, rfl⟩⟩
    rw [verticalProjCount_def, hset, Set.ncard_singleton]
  have hr_eq : reducedProjPoly (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))) = 1 := by
    have hdeg1 : (1 : Polynomial (ZMod p)).natDegree < p := by
      rw [Polynomial.natDegree_one]; exact hp.out.pos
    exact ((reducedProjPoly_eq_iff hdeg1).mpr fun i ↦ by simp [hv_one i]).symm
  have hr_deg : (reducedProjPoly (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).natDegree = 0 := by
    rw [hr_eq, Polynomial.natDegree_one]
  have hspec : specialDirs (ZMod p) 1 (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))) =
      {slopeDir (ZMod p) 0} := by
    have hA_natCard : (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p))).ncard = Nat.card (ZMod p) := by
      rw [hA_card, Nat.card_zmod]
    rw [specialDirs_one_eq_projDirs hA_natCard, projDirs_graph_eq (fun _ : ZMod p ↦ (0 : ZMod p)),
      directionSet_const, Set.image_singleton]
  have hlt : (specialDirs (ZMod p) 1 (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).ncard <
      (reducedProjPoly (Set.range fun i : ZMod p ↦ (i, (0 : ZMod p)))).natDegree + 2 := by
    rw [hspec, Set.ncard_singleton, hr_deg]; omega
  exact ⟨by simpa [one_mul] using hA_card, hr_eq, hr_deg, hspec, hlt⟩

/-- Negation of the un-repaired literal statement of Lemma 2.1: without the
non-constancy assumption on `reducedProjPoly A`, the degree bound fails. -/
theorem not_kiss_somlai_unrepaired :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (A : Set (ZMod p × ZMod p)),
      A.ncard = k * p →
      (reducedProjPoly A).natDegree + 2 ≤ (specialDirs (ZMod p) k A).ncard := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨hcard, _, _, _, hlt⟩ := kiss_somlai_unrepaired_counterexample (p := 2)
  have hle := h 2 1 (Set.range fun i : ZMod 2 ↦ (i, (0 : ZMod 2))) hcard
  omega

end KissSomlaiLemma

section Witnesses

/-- Local primality witness `Nat.Prime 5` for concrete `ZMod 5` witnesses in this section. -/
@[local instance]
private lemma fact_prime_five_kiss : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality witness `Nat.Prime 3` for concrete `ZMod 3` witnesses in this section. -/
@[local instance]
private lemma fact_prime_three_kiss : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Positive non-degenerate witness on `ZMod 5`: for `k = 1` and the parabola
`A = {(x ^ 2, x) | x : ZMod 5}`, `reducedProjPoly A = X ^ 2 + 1` has degree `2`, and
`4 ≤ (specialDirs (ZMod 5) 1 A).ncard`. -/
theorem witness_kiss_somlai_parabola_five :
    (Set.range fun x : ZMod 5 ↦ (x ^ 2, x)).ncard = 1 * 5 ∧
      @reducedProjPoly 5 ⟨Nat.prime_five⟩ (Set.range fun x : ZMod 5 ↦ (x ^ 2, x)) =
        Polynomial.X ^ 2 + 1 ∧
      (@reducedProjPoly 5 ⟨Nat.prime_five⟩
        (Set.range fun x : ZMod 5 ↦ (x ^ 2, x))).natDegree = 2 ∧
      4 ≤ (@specialDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) 1
        (Set.range fun x : ZMod 5 ↦ (x ^ 2, x))).ncard := by
  have hA_card : (Set.range fun x : ZMod 5 ↦ (x ^ 2, x)).ncard = 1 * 5 := by
    rw [one_mul]; exact ncard_range_zmod fun _ _ h ↦ congrArg Prod.snd h
  have hv_counts : ∀ i : ZMod 5,
      (verticalProjCount (Set.range fun x : ZMod 5 ↦ (x ^ 2, x)) i : ZMod 5) =
        (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 5)).eval i := by
    intro i
    have hfib : ∀ j : ZMod 5,
        j ∈ {y : ZMod 5 | (i, y) ∈ Set.range fun x : ZMod 5 ↦ (x ^ 2, x)} ↔
          j ∈ (Finset.univ.filter fun y : ZMod 5 ↦ y ^ 2 = i) := by
      intro j
      simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hj ↦ ⟨j, hj, rfl⟩⟩
    rw [verticalProjCount_def, ncard_eq_finset_card hfib]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases i <;> decide
  have hdeg_rhs : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 5)).natDegree < 5 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]; decide
  have hpoly : reducedProjPoly (Set.range fun x : ZMod 5 ↦ (x ^ 2, x)) = Polynomial.X ^ 2 + 1 :=
    ((reducedProjPoly_eq_iff hdeg_rhs).mpr fun i ↦ (hv_counts i).symm).symm
  have hdeg : (reducedProjPoly (Set.range fun x : ZMod 5 ↦ (x ^ 2, x))).natDegree = 2 := by
    rw [hpoly, ← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  have hspec : 4 ≤ (specialDirs (ZMod 5) 1 (Set.range fun x : ZMod 5 ↦ (x ^ 2, x))).ncard := by
    have hle := kiss_somlai_lemma hA_card (by omega); omega
  exact ⟨hA_card, hpoly, hdeg, hspec⟩

/-- Positive non-degenerate witness on `ZMod 3` with `k = 2`: the `6`-element set
`{(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)}` has `reducedProjPoly A = X + 1` of degree `1`
and attains equality `(specialDirs (ZMod 3) 2 A).ncard = 3 = 1 + 2`. -/
theorem witness_kiss_somlai_k_two_three :
    ({(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} : Set (ZMod 3 × ZMod 3)).ncard = 2 * 3 ∧
      @reducedProjPoly 3 ⟨Nat.prime_three⟩
        ({(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} : Set (ZMod 3 × ZMod 3)) =
        Polynomial.X + 1 ∧
      (@reducedProjPoly 3 ⟨Nat.prime_three⟩
        ({(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} :
          Set (ZMod 3 × ZMod 3))).natDegree = 1 ∧
      (@specialDirs (ZMod 3) (@ZMod.instField 3 ⟨Nat.prime_three⟩) 2
        ({(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} :
          Set (ZMod 3 × ZMod 3))).ncard = 3 := by
  let A : Set (ZMod 3 × ZMod 3) := {(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)}
  let F : Finset (ZMod 3 × ZMod 3) := {(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)}
  have hA_card : A.ncard = 2 * 3 := by
    rw [ncard_eq_finset_card (F := F) (fun q ↦ by simp [A, F])]
    decide
  have hv_counts : ∀ i : ZMod 3,
      (verticalProjCount A i : ZMod 3) = (Polynomial.X + 1 : Polynomial (ZMod 3)).eval i := by
    intro i
    rw [verticalProjCount_def, ncard_eq_finset_card
      (F := Finset.univ.filter fun y : ZMod 3 ↦ (i, y) ∈ F)
      (fun j ↦ by simp [A, F])]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases i <;> decide
  have hdeg_rhs : (Polynomial.X + 1 : Polynomial (ZMod 3)).natDegree < 3 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]; decide
  have hpoly : reducedProjPoly A = Polynomial.X + 1 :=
    ((reducedProjPoly_eq_iff hdeg_rhs).mpr fun i ↦ (hv_counts i).symm).symm
  have hdeg : (reducedProjPoly A).natDegree = 1 := by
    rw [hpoly, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hge3 : 3 ≤ (specialDirs (ZMod 3) 2 A).ncard := by
    have hle := kiss_somlai_lemma hA_card (by omega); omega
  have hnot0 : slopeDir (ZMod 3) 0 ∉ specialDirs (ZMod 3) 2 A := by
    rw [notMem_specialDirs_slopeDir_iff]
    intro c
    rw [ncard_eq_finset_card (F := F.filter fun q ↦ q.1 * 0 - q.2 = c)
      (fun ab ↦ by simp [A, F])]
    fin_cases c <;> decide
  have hsub : specialDirs (ZMod 3) 2 A ⊆
      ({verticalDir (ZMod 3), slopeDir (ZMod 3) 1, slopeDir (ZMod 3) 2} :
        Set (ℙ (ZMod 3) (ZMod 3 × ZMod 3))) := by
    intro d hd
    rcases eq_verticalDir_or_exists_slopeDir d with rfl | ⟨m, rfl⟩
    · simp
    · fin_cases m
      · exact absurd hd hnot0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hle3 : (specialDirs (ZMod 3) 2 A).ncard ≤ 3 := by
    have hle_set := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h1 : ({slopeDir (ZMod 3) 1, slopeDir (ZMod 3) 2} :
        Set (ℙ (ZMod 3) (ZMod 3 × ZMod 3))).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp)
    exact hle_set.trans ((Set.ncard_insert_le _ _).trans (by omega))
  exact ⟨hA_card, hpoly, hdeg, le_antisymm hle3 hge3⟩

end Witnesses

end Papers.arxiv_2212_12823
