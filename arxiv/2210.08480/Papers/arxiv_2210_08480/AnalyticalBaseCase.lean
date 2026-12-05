module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume
public import Papers.arxiv_2210_08480.RecursiveVolume
public import Papers.arxiv_2210_08480.PhiIdentities

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-!
# Analytical Volume Base Case `N = n` (Theorem 4 Base Step)

This module formalizes the base case `N = n` (`\label{eq:e220253}`–`\label{eq:e220264}`) of
Theorem 4 from `arXiv:2210.08480v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Using univariate polynomial interpolation at `0`, `1`, `μ_r`, and `μ_r⁻¹` together with
continuity extension off the algebraic discriminant locus, it proves
`analyticalVolumeSum n lam = ∏_{i < j} (λ_j - λ_i)` whenever `λ_i ≠ 1` and `λ_i λ_j ≠ 1`
for all `i < j`.

## Main declarations

- `Papers.arxiv_2210_08480.analyticalVolumeSum_self`: proves that `analyticalVolumeSum n lam`
  equals the Vandermonde product `∏_{i < j} (λ_j - λ_i)`.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{eq:e220253}`–`\label{eq:e220264}`:
  `Papers.arxiv_2210_08480.analyticalVolumeSum_self`.
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology

private def signField (K : Type*) [Ring K] (n : ℕ) (J : Finset (Fin n)) : K :=
  (-1 : K) ^ ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1))

private def analyticalVolumeSumField {K : Type*} [Field K] {n : ℕ} (N : ℕ)
    (lam : Fin n → K) : K :=
  ∑ J : Finset (Fin n),
    signField K n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ

private def vandermondeProd {K : Type*} [CommRing K] {n : ℕ} (lam : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (lam j - lam i)

private def succEmb (m : ℕ) : Fin m ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono Fin.succ (fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr hij)

@[simp]
private lemma succEmb_apply {m : ℕ} (r : Fin m) : (succEmb m).toEmbedding r = r.succ := rfl

private lemma neg_one_pow_add_eq_zero {K : Type*} [CommRing K] {a b k : ℕ}
    (h : a + b = 2 * k + 1) : (-1 : K) ^ a + (-1 : K) ^ b = 0 := by
  have hprod : (-1 : K) ^ a * (-1 : K) ^ b = -1 := by
    rw [← pow_add, h, pow_succ, pow_mul, neg_one_sq, one_pow]; ring
  have hsq : (-1 : K) ^ a * (-1 : K) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : K) ^ a + (-1 : K) ^ b
      = ((-1 : K) ^ a * (-1 : K) ^ a) * ((-1 : K) ^ a + (-1 : K) ^ b) := by rw [hsq, one_mul]
    _ = (-1 : K) ^ a * ((-1 : K) ^ a * (-1 : K) ^ a + (-1 : K) ^ a * (-1 : K) ^ b) := by ring
    _ = 0 := by rw [hsq, hprod, add_neg_cancel, mul_zero]

private lemma sum_map_succEmb {m : ℕ} (S : Finset (Fin m)) :
    (∑ x ∈ S.map (succEmb m).toEmbedding, ((x : ℕ) + 1)) =
      (∑ x ∈ S, ((x : ℕ) + 1)) + S.card := by
  rw [Finset.sum_map, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), mul_one]
  rfl

private lemma signField_map_succ {K : Type*} [Ring K] {m : ℕ} (S : Finset (Fin m)) :
    signField K (m + 1) (S.map (succEmb m).toEmbedding) = signField K m S := by
  simp only [signField, Finset.card_map, sum_map_succEmb]
  have hmul : (m + 1 + 1) * S.card = (m + 1) * S.card + S.card := by ring
  rw [hmul, Nat.add_sub_add_right]

private lemma signField_insert_zero_map_succ {K : Type*} [Ring K] {m : ℕ} (S : Finset (Fin m)) :
    signField K (m + 1) (insert 0 (S.map (succEmb m).toEmbedding)) =
      (-1 : K) ^ (m + 1) * signField K m S := by
  have h0 : (0 : Fin (m + 1)) ∉ S.map (succEmb m).toEmbedding := by simp [Fin.succ_ne_zero]
  simp only [signField, Finset.card_insert_of_notMem h0, Finset.card_map,
    Finset.sum_insert h0, sum_map_succEmb, Fin.val_zero, zero_add]
  have hle := sum_index_le_mul_card S
  have hmul : (m + 1 + 1) * (S.card + 1) = (m + 1) * S.card + S.card + (m + 2) := by ring
  rw [hmul, ← pow_add]; congr 2
  set A := (m + 1) * S.card; set B := ∑ i ∈ S, ((i : ℕ) + 1); set C := S.card; omega

private lemma compl_map_succ {m : ℕ} (S : Finset (Fin m)) :
    (S.map (succEmb m).toEmbedding)ᶜ = insert 0 (Sᶜ.map (succEmb m).toEmbedding) := by
  ext x; induction x using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j => simp

private lemma compl_insert_zero_map_succ {m : ℕ} (S : Finset (Fin m)) :
    (insert 0 (S.map (succEmb m).toEmbedding))ᶜ = Sᶜ.map (succEmb m).toEmbedding := by
  ext x; induction x using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j => simp

private lemma phiFactor_clear_zero_aux {K : Type*} [Field K] {m : ℕ} (lam : Fin (m + 1) → K)
    (T : Finset (Fin m)) (h0 : 1 - lam 0 ≠ 0)
    (hprod : ∀ r ∈ T, 1 - lam 0 * lam r.succ ≠ 0) :
    phiFactor lam (insert 0 (T.map (succEmb m).toEmbedding)) *
      ((1 - lam 0) * ∏ r ∈ T, (1 - lam 0 * lam r.succ)) =
      phiFactor (lam ∘ Fin.succ) T * ∏ r ∈ T, (lam r.succ - lam 0) := by
  have h0_not : (0 : Fin (m + 1)) ∉ T.map (succEmb m).toEmbedding := by simp [Fin.succ_ne_zero]
  rw [phiFactor_extract lam (Finset.mem_insert_self _ _), Finset.erase_insert h0_not]
  have hlt0 : (insert 0 (T.map (succEmb m).toEmbedding)).filter (fun q ↦ q < 0) = ∅ := by
    ext q; simp
  have hgt0 : (insert 0 (T.map (succEmb m).toEmbedding)).filter (fun q ↦ 0 < q) =
      T.map (succEmb m).toEmbedding := by
    ext q; induction q using Fin.cases <;> simp [Fin.succ_ne_zero]
  rw [hlt0, Finset.prod_empty, mul_one, hgt0, Finset.prod_map, Finset.prod_div_distrib,
    ← phiFactor_comp_orderEmbedding]
  have hne : (∏ r ∈ T, (1 - lam 0 * lam r.succ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hprod
  have hcomp : lam ∘ (succEmb m) = lam ∘ Fin.succ := rfl
  rw [hcomp]
  calc (phiFactor (lam ∘ Fin.succ) T / (1 - lam 0)) *
        ((∏ r ∈ T, (lam r.succ - lam 0)) / ∏ r ∈ T, (1 - lam 0 * lam r.succ)) *
        ((1 - lam 0) * ∏ r ∈ T, (1 - lam 0 * lam r.succ))
      = ((phiFactor (lam ∘ Fin.succ) T / (1 - lam 0)) * (1 - lam 0)) *
          (((∏ r ∈ T, (lam r.succ - lam 0)) / ∏ r ∈ T, (1 - lam 0 * lam r.succ)) *
            ∏ r ∈ T, (1 - lam 0 * lam r.succ)) := by ring
    _ = phiFactor (lam ∘ Fin.succ) T * ∏ r ∈ T, (lam r.succ - lam 0) := by
        rw [div_mul_cancel₀ _ h0, div_mul_cancel₀ _ hne]

private lemma card_filter_lt_add_gt_eq {m : ℕ} (S : Finset (Fin m)) (r : Fin m) :
    (S.filter (fun q ↦ r < q)).card + (Sᶜ.filter (fun q ↦ r < q)).card = m - 1 - (r : ℕ) := by
  have hunion : S.filter (fun q ↦ r < q) ∪ Sᶜ.filter (fun q ↦ r < q) =
      Finset.univ.filter (fun q : Fin m ↦ r < q) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint (S.filter (fun q ↦ r < q)) (Sᶜ.filter (fun q ↦ r < q)) :=
    Finset.disjoint_left.mpr fun _ hS hSc ↦
      (Finset.mem_compl.mp (Finset.mem_filter.mp hSc).1) (Finset.mem_filter.mp hS).1
  have hcard : (Finset.univ.filter (fun q : Fin m ↦ r < q)).card = m - 1 - (r : ℕ) := by
    rw [← Fin.card_Ioi r]; congr 1; ext q; simp
  rw [← hcard, ← hunion, Finset.card_union_of_disjoint hdisj]

private lemma paired_insert_sum_eq_zero {K : Type*} [Ring K] {m : ℕ} (r : Fin m)
    (f g : Finset (Fin m) → K) (hf : ∀ S : Finset (Fin m), r ∉ S → f S = 0)
    (hg : ∀ T : Finset (Fin m), r ∈ T → g T = 0)
    (hpair : ∀ T : Finset (Fin m), r ∉ T → f (insert r T) + g T = 0) :
    (∑ S : Finset (Fin m), (f S + g S)) = 0 := by
  rw [Finset.sum_add_distrib]
  have hf_filt : (∑ S : Finset (Fin m), f S) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ r ∈ S), f S := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    exact fun S _ hr ↦ hf S (by simpa using hr)
  have hg_filt : (∑ T : Finset (Fin m), g T) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ r ∉ T), g T := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    exact fun T _ hr ↦ hg T (by simpa using hr)
  have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ r ∈ S), f S) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ r ∉ T), f (insert r T) :=
    Finset.sum_bij (fun S _ ↦ S.erase r)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase r S⟩)
      (fun S₁ hS₁ S₂ hS₂ h ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h])
      (fun T hT ↦ ⟨insert r T,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self r T⟩,
        Finset.erase_insert (Finset.mem_filter.mp hT).2⟩)
      (fun S hS ↦ by rw [Finset.insert_erase (Finset.mem_filter.mp hS).2])
  rw [hf_filt, hg_filt, hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun T hT ↦ hpair T (Finset.mem_filter.mp hT).2

private def GoodTuple {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) : Prop :=
  (∀ i, lam i ≠ 0) ∧ (∀ i, lam i ≠ 1) ∧ (∀ i, lam i ≠ -1) ∧
    Function.Injective lam ∧ (∀ i j, i < j → lam i * lam j ≠ 1)

private lemma goodTuple_tail {K : Type*} [Field K] {m : ℕ} {lam : Fin (m + 1) → K}
    (hgood : GoodTuple lam) : GoodTuple (lam ∘ Fin.succ) := by
  rcases hgood with ⟨h0, h1, hm1, hinj, hprod⟩
  exact ⟨fun r ↦ h0 r.succ, fun r ↦ h1 r.succ, fun r ↦ hm1 r.succ,
    hinj.comp (Fin.succ_injective m),
    fun r s hrs ↦ hprod r.succ s.succ (Fin.succ_lt_succ_iff.mpr hrs)⟩

private lemma goodTuple_eval_points_card {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {μ : Fin m → K} (hμ : GoodTuple μ) :
    (insert (0 : K) (insert (1 : K)
      ((Finset.univ.image μ) ∪ (Finset.univ.image fun r ↦ (μ r)⁻¹)))).card = 2 * m + 2 := by
  rcases hμ with ⟨h0, h1, hm1, hinj, hprod⟩
  have hdisj : Disjoint (Finset.univ.image μ) (Finset.univ.image fun r ↦ (μ r)⁻¹) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨r, rfl⟩ ⟨s, hs⟩
    have hmul : μ r * μ s = 1 := by
      have := congrArg (· * μ s) hs.symm; rwa [inv_mul_cancel₀ (h0 s)] at this
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · exact hprod r s hlt hmul
    · have hsq : (μ r - 1) * (μ r + 1) = 0 := by linear_combination hmul
      rcases mul_eq_zero.mp hsq with h | h
      · exact h1 r (sub_eq_zero.mp h)
      · exact hm1 r (eq_neg_of_add_eq_zero_left h)
    · exact hprod s r hgt (mul_comm (μ s) (μ r) ▸ hmul)
  have h1_notMem : (1 : K) ∉ (Finset.univ.image μ) ∪ (Finset.univ.image fun r ↦ (μ r)⁻¹) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨fun ⟨r, hr⟩ ↦ h1 r hr, fun ⟨r, hr⟩ ↦ h1 r (inv_eq_one.mp hr)⟩
  have h0_notMem : (0 : K) ∉ insert (1 : K)
      ((Finset.univ.image μ) ∪ (Finset.univ.image fun r ↦ (μ r)⁻¹)) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      not_or]
    exact ⟨zero_ne_one, fun ⟨r, hr⟩ ↦ h0 r hr, fun ⟨r, hr⟩ ↦ inv_ne_zero (h0 r) hr⟩
  have hinv_inj : Function.Injective (fun r : Fin m ↦ (μ r)⁻¹) := inv_injective.comp hinj
  rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_insert_of_notMem h1_notMem,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinv_inj, Finset.card_univ, Fintype.card_fin]
  omega

private lemma natDegree_linear_le {K : Type*} [Field K] (a b : K) :
    (Polynomial.C a - Polynomial.X * Polynomial.C b).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp)
    (le_trans Polynomial.natDegree_mul_le
      (by rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_X_le)))

private noncomputable def interpCoeff {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K)
    (S : Finset (Fin m)) : K :=
  signField K m S * upsilonProd μ S * upsilonPow μ S m * phiFactor μ S * phiFactor μ Sᶜ

private noncomputable def interpP0 {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K)
    (S : Finset (Fin m)) : Polynomial K :=
  Polynomial.C (interpCoeff μ S) * (∏ r ∈ Sᶜ, (Polynomial.C (μ r) - Polynomial.X)) *
    (∏ r ∈ S, (1 - Polynomial.X * Polynomial.C (μ r)))

private noncomputable def interpP1 {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K)
    (S : Finset (Fin m)) : Polynomial K :=
  Polynomial.C ((-1 : K) ^ (m + 1) * interpCoeff μ S) * Polynomial.X ^ (m + 1) *
    (∏ r ∈ S, (Polynomial.C (μ r) - Polynomial.X)) *
    (∏ r ∈ Sᶜ, (1 - Polynomial.X * Polynomial.C (μ r)))

private noncomputable def interpP {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K) :
    Polynomial K :=
  ∑ S : Finset (Fin m), (interpP0 μ S + interpP1 μ S)

private noncomputable def interpQ {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K) :
    Polynomial K :=
  Polynomial.C (vandermondeProd μ) * (1 - Polynomial.X) *
    (∏ r : Fin m, (Polynomial.C (μ r) - Polynomial.X)) *
    (∏ r : Fin m, (1 - Polynomial.X * Polynomial.C (μ r)))

private lemma interp_natDegree_le {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K) :
    (interpP μ).natDegree ≤ 2 * m + 1 ∧ (interpQ μ).natDegree ≤ 2 * m + 1 := by
  have hdeg_C_sub : ∀ (W : Finset (Fin m)),
      (∏ r ∈ W, (Polynomial.C (μ r) - Polynomial.X)).natDegree ≤ W.card := fun W ↦
    le_trans (Polynomial.natDegree_prod_le _ _)
      (le_trans (Finset.sum_le_sum fun r _ ↦ by simpa using natDegree_linear_le (μ r) 1)
        (by simp))
  have hdeg_one_sub : ∀ (W : Finset (Fin m)),
      (∏ r ∈ W, (1 - Polynomial.X * Polynomial.C (μ r))).natDegree ≤ W.card := fun W ↦
    le_trans (Polynomial.natDegree_prod_le _ _)
      (le_trans (Finset.sum_le_sum fun r _ ↦ by simpa using natDegree_linear_le 1 (μ r))
        (by simp))
  have hdeg_P : (interpP μ).natDegree ≤ 2 * m + 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun S _ ↦ ?_)
    have hcard : S.card + Sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hd0 : (interpP0 μ S).natDegree ≤ Sᶜ.card + S.card := le_trans Polynomial.natDegree_mul_le
      (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, zero_add]; exact hdeg_C_sub Sᶜ)) (hdeg_one_sub S))
    have hd1 : (interpP1 μ S).natDegree ≤ (m + 1) + S.card + Sᶜ.card :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le
        (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le
          (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le _))
          (hdeg_C_sub S))) (hdeg_one_sub Sᶜ))
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) (by omega))
  have hdeg_Q : (interpQ μ).natDegree ≤ 2 * m + 1 := by
    have hd1 : (Polynomial.C (vandermondeProd μ) * (1 - Polynomial.X)).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, zero_add]; simpa using natDegree_linear_le (1 : K) 1)
    have hc : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
    have h1' := hdeg_C_sub Finset.univ; rw [hc] at h1'
    have h2' := hdeg_one_sub Finset.univ; rw [hc] at h2'
    have htot : (interpQ μ).natDegree ≤ 1 + m + m := le_trans Polynomial.natDegree_mul_le
      (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hd1 h1')) h2')
    omega
  exact ⟨hdeg_P, hdeg_Q⟩

private lemma interp_eval_zero {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K)
    (ih : analyticalVolumeSumField m μ = vandermondeProd μ) :
    (interpP μ).eval 0 = (interpQ μ).eval 0 := by
  simp only [interpP, interpQ, interpP0, interpP1, interpCoeff, Polynomial.eval_finsetSum,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_prod,
    zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul, sub_zero, mul_one,
    Finset.prod_const_one, add_zero]
  have hterm : ∀ S : Finset (Fin m),
      signField K m S * upsilonProd μ S * upsilonPow μ S m * phiFactor μ S * phiFactor μ Sᶜ *
        (∏ r ∈ Sᶜ, μ r) =
      upsilonProd μ Finset.univ *
        (signField K m S * upsilonPow μ S m * phiFactor μ S * phiFactor μ Sᶜ) := fun S ↦ by
    have hups : upsilonProd μ S * (∏ r ∈ Sᶜ, μ r) = upsilonProd μ Finset.univ := by
      rw [upsilonProd_def, upsilonProd_def, Finset.prod_mul_prod_compl]
    linear_combination
      (signField K m S * upsilonPow μ S m * phiFactor μ S * phiFactor μ Sᶜ) * hups
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.mul_sum,
    ← analyticalVolumeSumField, ih, upsilonProd_def, mul_comm]

private lemma interp_eval_one {K : Type*} [Field K] {m : ℕ} (μ : Fin m → K) :
    (interpP μ).eval 1 = (interpQ μ).eval 1 := by
  simp only [interpP, interpQ, interpP0, interpP1, Polynomial.eval_finsetSum, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_prod, one_pow, mul_one, one_mul,
    sub_self, mul_zero, zero_mul]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hflip_Sc : (∏ r ∈ Sᶜ, (μ r - 1)) = (-1 : K) ^ Sᶜ.card * ∏ r ∈ Sᶜ, (1 - μ r) := by
    rw [Finset.prod_congr rfl (fun r _ ↦ show μ r - 1 = (-1 : K) * (1 - μ r) by ring),
      Finset.prod_mul_distrib, Finset.prod_const]
  have hflip_S : (∏ r ∈ S, (μ r - 1)) = (-1 : K) ^ S.card * ∏ r ∈ S, (1 - μ r) := by
    rw [Finset.prod_congr rfl (fun r _ ↦ show μ r - 1 = (-1 : K) * (1 - μ r) by ring),
      Finset.prod_mul_distrib, Finset.prod_const]
  have hprod_S : (∏ r ∈ Sᶜ, (1 - μ r)) * (∏ r ∈ S, (1 - μ r)) = ∏ r : Fin m, (1 - μ r) := by
    rw [mul_comm, Finset.prod_mul_prod_compl]
  have hprod_Sc : (∏ r ∈ S, (1 - μ r)) * (∏ r ∈ Sᶜ, (1 - μ r)) = ∏ r : Fin m, (1 - μ r) :=
    Finset.prod_mul_prod_compl S (fun r ↦ 1 - μ r)
  have hsign : (-1 : K) ^ Sᶜ.card + (-1 : K) ^ (m + 1 + S.card) = 0 := by
    have hcard : S.card + Sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    exact neg_one_pow_add_eq_zero (k := S.card + Sᶜ.card) (by omega)
  rw [hflip_Sc, hflip_S]
  have hre : (-1 : K) ^ (m + 1) * interpCoeff μ S * ((-1 : K) ^ S.card * ∏ r ∈ S, (1 - μ r)) *
      (∏ r ∈ Sᶜ, (1 - μ r)) =
      (-1 : K) ^ (m + 1 + S.card) * interpCoeff μ S *
        (∏ r ∈ S, (1 - μ r)) * (∏ r ∈ Sᶜ, (1 - μ r)) := by
    rw [pow_add]; ring
  rw [hre]
  calc interpCoeff μ S * ((-1 : K) ^ Sᶜ.card * ∏ r ∈ Sᶜ, (1 - μ r)) * (∏ r ∈ S, (1 - μ r)) +
        (-1 : K) ^ (m + 1 + S.card) * interpCoeff μ S *
          (∏ r ∈ S, (1 - μ r)) * (∏ r ∈ Sᶜ, (1 - μ r))
      = interpCoeff μ S * (∏ r : Fin m, (1 - μ r)) *
          ((-1 : K) ^ Sᶜ.card + (-1 : K) ^ (m + 1 + S.card)) := by
          linear_combination interpCoeff μ S * (-1 : K) ^ Sᶜ.card * hprod_S +
            (-1 : K) ^ (m + 1 + S.card) * interpCoeff μ S * hprod_Sc
    _ = 0 := by rw [hsign, mul_zero]

private lemma interp_pair_setup {K : Type*} [Field K] {m : ℕ} {μ : Fin m → K}
    (hμ : GoodTuple μ) (r : Fin m) (T : Finset (Fin m)) (hrT : r ∉ T) :
    (∏ q ∈ T, (1 - μ q * μ r)) ≠ 0 ∧ (∏ q ∈ (insert r T)ᶜ, (1 - μ q * μ r)) ≠ 0 ∧
      phiFactor μ (insert r T) = (-1 : K) ^ ((insert r T).filter (fun q ↦ r < q)).card *
        (phiFactor μ T / (1 - μ r)) * ∏ q ∈ T, (μ r - μ q) / (1 - μ q * μ r) ∧
      phiFactor μ Tᶜ = (-1 : K) ^ (Tᶜ.filter (fun q ↦ r < q)).card *
        (phiFactor μ (insert r T)ᶜ / (1 - μ r)) *
        ∏ q ∈ (insert r T)ᶜ, (μ r - μ q) / (1 - μ q * μ r) ∧
      upsilonProd μ (insert r T) * upsilonPow μ (insert r T) m =
        (μ r) ^ (m + 1) * (upsilonProd μ T * upsilonPow μ T m) ∧
      signField K m (insert r T) = (-1 : K) ^ (m - (r : ℕ)) * signField K m T ∧
      ((insert r T).filter (fun q ↦ r < q)).card + (Tᶜ.filter (fun q ↦ r < q)).card =
        m - 1 - (r : ℕ) ∧
      (insert r T)ᶜ.card + T.card = m - 1 := by
  have hμ_prod := hμ.2.2.2.2
  have hTc_eq : Tᶜ = insert r (insert r T)ᶜ := by
    ext q; simp only [Finset.mem_compl, Finset.mem_insert]
    by_cases hqr : q = r <;> simp [hqr, hrT]
  have hrSc : r ∉ (insert r T)ᶜ := by simp
  have hprod_ne : ∀ W : Finset (Fin m), r ∉ W → (∏ q ∈ W, (1 - μ q * μ r)) ≠ 0 :=
    fun W hrW ↦ Finset.prod_ne_zero_iff.mpr fun q hq ↦ by
      rcases lt_or_gt_of_ne (show q ≠ r from fun h ↦ hrW (h ▸ hq)) with hlt | hgt
      · exact sub_ne_zero.mpr (hμ_prod q r hlt).symm
      · rw [mul_comm]; exact sub_ne_zero.mpr (hμ_prod r q hgt).symm
  have hphi_S := phiFactor_eq_signed_extract μ (Finset.mem_insert_self r T)
  rw [Finset.erase_insert hrT] at hphi_S
  have hphi_Tc := phiFactor_eq_signed_extract μ (show r ∈ Tᶜ by simp [hrT])
  rw [hTc_eq, Finset.erase_insert hrSc, ← hTc_eq] at hphi_Tc
  refine ⟨hprod_ne T hrT, hprod_ne (insert r T)ᶜ hrSc, hphi_S, hphi_Tc, ?_, ?_, ?_, ?_⟩
  · simp only [upsilonProd_def, upsilonPow_def, Finset.prod_insert hrT, pow_succ]; ring
  · simp only [signField, Finset.card_insert_of_notMem hrT, Finset.sum_insert hrT]
    have hle := sum_index_le_mul_card T
    have hr_le : (r : ℕ) + 1 ≤ m := r.2
    have hmul : (m + 1) * (T.card + 1) = (m + 1) * T.card + (m + 1) := by ring
    rw [hmul, ← pow_add]; congr 2
    set A := (m + 1) * T.card; set B := ∑ i ∈ T, ((i : ℕ) + 1); set R := (r : ℕ); omega
  · have hf_eq : Tᶜ.filter (fun q ↦ r < q) = (insert r T)ᶜ.filter (fun q ↦ r < q) := by
      ext q; by_cases hqr : q = r
      · subst hqr; simp
      · simp [hqr]
    rw [hf_eq, card_filter_lt_add_gt_eq]
  · have h1' : (insert r T).card + (insert r T)ᶜ.card = m := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have h2' : (insert r T).card = T.card + 1 := Finset.card_insert_of_notMem hrT
    omega

private lemma interp_eval_mu {K : Type*} [Field K] {m : ℕ} {μ : Fin m → K}
    (hμ : GoodTuple μ) (r : Fin m) :
    (interpP μ).eval (μ r) = (interpQ μ).eval (μ r) := by
  have hμ1 := hμ.2.1
  have hQ0 : (interpQ μ).eval (μ r) = 0 := by
    simp only [interpQ, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (sub_self (μ r)), mul_zero, zero_mul]
  rw [hQ0]; simp only [interpP, Polynomial.eval_finsetSum, Polynomial.eval_add]
  refine paired_insert_sum_eq_zero r
    (fun S ↦ (interpP0 μ S).eval (μ r)) (fun T ↦ (interpP1 μ T).eval (μ r))
    (fun S hrS ↦ ?_) (fun T hrT ↦ ?_) (fun T hrT ↦ ?_)
  · simp only [interpP0, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hrS) (sub_self (μ r)), mul_zero, zero_mul]
  · simp only [interpP1, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.prod_eq_zero hrT (sub_self (μ r)), mul_zero, zero_mul]
  · obtain ⟨hprod_T_ne, hprod_Sc_ne, hphi_S, hphi_Tc, hups_S, hsign_S, hfg, hcard⟩ :=
      interp_pair_setup hμ r T hrT
    set S := insert r T
    have hTc_eq : Tᶜ = insert r Sᶜ := by
      ext q; simp only [S, Finset.mem_compl, Finset.mem_insert]
      by_cases hqr : q = r <;> simp [hqr, hrT]
    have hrSc : r ∉ Sᶜ := by simp [S]
    have h1_r : 1 - μ r ≠ 0 := sub_ne_zero.mpr (hμ1 r).symm
    have hflip_Sc : (∏ q ∈ Sᶜ, (μ q - μ r)) = (-1 : K) ^ Sᶜ.card * ∏ q ∈ Sᶜ, (μ r - μ q) := by
      rw [Finset.prod_congr rfl (fun q _ ↦ show μ q - μ r = (-1 : K) * (μ r - μ q) by ring),
        Finset.prod_mul_distrib, Finset.prod_const]
    have hflip_T : (∏ q ∈ T, (μ q - μ r)) = (-1 : K) ^ T.card * ∏ q ∈ T, (μ r - μ q) := by
      rw [Finset.prod_congr rfl (fun q _ ↦ show μ q - μ r = (-1 : K) * (μ r - μ q) by ring),
        Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_S_eval : (∏ q ∈ S, (1 - μ r * μ q)) =
        (1 - μ r * μ r) * ∏ q ∈ T, (1 - μ q * μ r) := by
      simp only [S, Finset.prod_insert hrT]; congr 1
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have hprod_Tc_eval : (∏ q ∈ Tᶜ, (1 - μ r * μ q)) =
        (1 - μ r * μ r) * ∏ q ∈ Sᶜ, (1 - μ q * μ r) := by
      rw [hTc_eq, Finset.prod_insert hrSc]; congr 1
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    let B₀ := signField K m T * (μ r) ^ (m + 1) * upsilonProd μ T * upsilonPow μ T m *
      (phiFactor μ T / (1 - μ r)) * phiFactor μ Sᶜ * (1 - μ r * μ r) *
      (∏ q ∈ T, (μ r - μ q)) * (∏ q ∈ Sᶜ, (μ r - μ q))
    have hP0_val : (interpP0 μ S).eval (μ r) =
        (-1 : K) ^ ((m - (r : ℕ)) + (S.filter (fun q ↦ r < q)).card + Sᶜ.card) * B₀ := by
      have hc0 : interpCoeff μ S =
          (-1 : K) ^ (m - (r : ℕ)) * signField K m T *
            (upsilonProd μ S * upsilonPow μ S m) * phiFactor μ S * phiFactor μ Sᶜ := by
        dsimp [interpCoeff]; rw [hsign_S]; ring
      have hprod_S_eval' : (∏ q ∈ S, (1 - μ r * μ q)) =
          (1 - μ r * μ r) * ∏ q ∈ T, (1 - μ q * μ r) := hprod_S_eval
      have hdiv_T : ((∏ q ∈ T, (μ r - μ q)) / ∏ q ∈ T, (1 - μ q * μ r)) *
          ∏ q ∈ T, (1 - μ q * μ r) = ∏ q ∈ T, (μ r - μ q) := div_mul_cancel₀ _ hprod_T_ne
      simp only [interpP0, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      rw [hc0, hups_S, hphi_S, hflip_Sc, hprod_S_eval', Finset.prod_div_distrib]
      have hre : (-1 : K) ^ (m - (r : ℕ)) * signField K m T *
            (μ r ^ (m + 1) * (upsilonProd μ T * upsilonPow μ T m)) *
            ((-1 : K) ^ (S.filter (fun q ↦ r < q)).card * (phiFactor μ T / (1 - μ r)) *
              ((∏ q ∈ T, (μ r - μ q)) / ∏ q ∈ T, (1 - μ q * μ r))) *
            phiFactor μ Sᶜ * ((-1 : K) ^ Sᶜ.card * ∏ q ∈ Sᶜ, (μ r - μ q)) *
            ((1 - μ r * μ r) * ∏ q ∈ T, (1 - μ q * μ r)) =
          (-1 : K) ^ (m - (r : ℕ)) * (-1 : K) ^ (S.filter (fun q ↦ r < q)).card *
            (-1 : K) ^ Sᶜ.card *
            (signField K m T * μ r ^ (m + 1) * upsilonProd μ T * upsilonPow μ T m *
              (phiFactor μ T / (1 - μ r)) * phiFactor μ Sᶜ * (1 - μ r * μ r) *
              (∏ q ∈ Sᶜ, (μ r - μ q)) *
              (((∏ q ∈ T, (μ r - μ q)) / ∏ q ∈ T, (1 - μ q * μ r)) *
                ∏ q ∈ T, (1 - μ q * μ r))) := by ring
      rw [hre, hdiv_T, pow_add, pow_add]; dsimp [B₀]; ring
    have hP1_val : (interpP1 μ T).eval (μ r) =
        (-1 : K) ^ ((m + 1) + (Tᶜ.filter (fun q ↦ r < q)).card + T.card) * B₀ := by
      have hdiv_Sc : ((∏ q ∈ Sᶜ, (μ r - μ q)) / ∏ q ∈ Sᶜ, (1 - μ q * μ r)) *
          ∏ q ∈ Sᶜ, (1 - μ q * μ r) = ∏ q ∈ Sᶜ, (μ r - μ q) := div_mul_cancel₀ _ hprod_Sc_ne
      simp only [interpP1, interpCoeff, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      rw [hphi_Tc, hflip_T, hprod_Tc_eval, Finset.prod_div_distrib]
      have hre : (-1 : K) ^ (m + 1) * (signField K m T * upsilonProd μ T * upsilonPow μ T m *
            phiFactor μ T * ((-1 : K) ^ (Tᶜ.filter (fun q ↦ r < q)).card *
              (phiFactor μ Sᶜ / (1 - μ r)) *
              ((∏ q ∈ Sᶜ, (μ r - μ q)) / ∏ q ∈ Sᶜ, (1 - μ q * μ r)))) *
            μ r ^ (m + 1) * ((-1 : K) ^ T.card * ∏ q ∈ T, (μ r - μ q)) *
            ((1 - μ r * μ r) * ∏ q ∈ Sᶜ, (1 - μ q * μ r)) =
          (-1 : K) ^ (m + 1) * (-1 : K) ^ (Tᶜ.filter (fun q ↦ r < q)).card * (-1 : K) ^ T.card *
            (signField K m T * μ r ^ (m + 1) * upsilonProd μ T * upsilonPow μ T m *
              (phiFactor μ T / (1 - μ r)) * phiFactor μ Sᶜ * (1 - μ r * μ r) *
              (∏ q ∈ T, (μ r - μ q)) *
              (((∏ q ∈ Sᶜ, (μ r - μ q)) / ∏ q ∈ Sᶜ, (1 - μ q * μ r)) *
                ∏ q ∈ Sᶜ, (1 - μ q * μ r))) := by ring
      rw [hre, hdiv_Sc, pow_add, pow_add]; dsimp [B₀]; ring
    have hr_le : (r : ℕ) + 1 ≤ m := r.2
    have hsum_odd : ((m - (r : ℕ)) + (S.filter (fun q ↦ r < q)).card + Sᶜ.card) +
        ((m + 1) + (Tᶜ.filter (fun q ↦ r < q)).card + T.card) =
        2 * (2 * m - (r : ℕ) - 1) + 1 := by
      set a := (S.filter (fun q ↦ r < q)).card; set b := (Tᶜ.filter (fun q ↦ r < q)).card
      set c := Sᶜ.card; set d := T.card; set e := (r : ℕ); omega
    rw [hP0_val, hP1_val, ← add_mul, neg_one_pow_add_eq_zero hsum_odd, zero_mul]

private lemma interp_eval_inv_mu {K : Type*} [Field K] {m : ℕ} {μ : Fin m → K}
    (hμ : GoodTuple μ) (r : Fin m) :
    (interpP μ).eval (μ r)⁻¹ = (interpQ μ).eval (μ r)⁻¹ := by
  have hμ0 := hμ.1; have hμ1 := hμ.2.1
  have hQ0 : (interpQ μ).eval (μ r)⁻¹ = 0 := by
    simp only [interpQ, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    have hzero : 1 - (μ r)⁻¹ * μ r = 0 := sub_eq_zero.mpr (inv_mul_cancel₀ (hμ0 r)).symm
    have hprod_zero : (∏ x : Fin m, (1 - (μ r)⁻¹ * μ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) hzero
    rw [hprod_zero, mul_zero]
  rw [hQ0]; simp only [interpP, Polynomial.eval_finsetSum, Polynomial.eval_add,
    add_comm (interpP0 μ _)]
  refine paired_insert_sum_eq_zero r
    (fun S ↦ (interpP1 μ S).eval (μ r)⁻¹) (fun T ↦ (interpP0 μ T).eval (μ r)⁻¹)
    (fun S hrS ↦ ?_) (fun T hrT ↦ ?_) (fun T hrT ↦ ?_)
  · simp only [interpP1, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    have hzero : 1 - (μ r)⁻¹ * μ r = 0 := sub_eq_zero.mpr (inv_mul_cancel₀ (hμ0 r)).symm
    have hprod_zero : (∏ x ∈ Sᶜ, (1 - (μ r)⁻¹ * μ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hrS) hzero
    rw [hprod_zero, mul_zero]
  · simp only [interpP0, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    have hzero : 1 - (μ r)⁻¹ * μ r = 0 := sub_eq_zero.mpr (inv_mul_cancel₀ (hμ0 r)).symm
    have hprod_zero : (∏ x ∈ T, (1 - (μ r)⁻¹ * μ x)) = 0 := Finset.prod_eq_zero hrT hzero
    rw [hprod_zero, mul_zero]
  · obtain ⟨hprod_T_ne, hprod_Sc_ne, hphi_S, hphi_Tc, hups_S0, hsign_S, hfg, hcard⟩ :=
      interp_pair_setup hμ r T hrT
    set S := insert r T
    have hTc_eq : Tᶜ = insert r Sᶜ := by
      ext q; simp only [S, Finset.mem_compl, Finset.mem_insert]
      by_cases hqr : q = r <;> simp [hqr, hrT]
    have hrSc : r ∉ Sᶜ := by simp [S]
    have h1_r : 1 - μ r ≠ 0 := sub_ne_zero.mpr (hμ1 r).symm
    have hμr0 : μ r ≠ 0 := hμ0 r
    have hups_S : upsilonProd μ S * upsilonPow μ S m * ((μ r)⁻¹) ^ (m + 1) =
        upsilonProd μ T * upsilonPow μ T m := by
      have hcancel : (μ r) ^ (m + 1) * ((μ r)⁻¹) ^ (m + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hμr0, one_pow]
      rw [hups_S0]; linear_combination (upsilonProd μ T * upsilonPow μ T m) * hcancel
    have hconv1 : ∀ W : Finset (Fin m), (∏ q ∈ W, (μ q - (μ r)⁻¹)) =
        (-1 : K) ^ W.card * ((∏ q ∈ W, (1 - μ q * μ r)) / (μ r) ^ W.card) := fun W ↦ by
      rw [Finset.prod_congr rfl (fun q _ ↦ show μ q - (μ r)⁻¹ =
          (-1 : K) * ((1 - μ q * μ r) / μ r) by field_simp [hμr0]; ring),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_div_distrib, Finset.prod_const]
    have hconv2 : ∀ W : Finset (Fin m), (∏ q ∈ W, (1 - (μ r)⁻¹ * μ q)) =
        (∏ q ∈ W, (μ r - μ q)) / (μ r) ^ W.card := fun W ↦ by
      rw [Finset.prod_congr rfl (fun q _ ↦ show 1 - (μ r)⁻¹ * μ q =
          (μ r - μ q) / μ r by field_simp [hμr0]), Finset.prod_div_distrib, Finset.prod_const]
    have hpow_m : (μ r) ^ T.card * (μ r) ^ Sᶜ.card * μ r = (μ r) ^ m := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    let B₁ := signField K m T * upsilonProd μ T * upsilonPow μ T m * phiFactor μ T *
      phiFactor μ Sᶜ * ((1 + μ r) / (μ r) ^ m) *
      (∏ q ∈ T, (μ r - μ q)) * (∏ q ∈ Sᶜ, (μ r - μ q))
    have hμr1 : μ r - (μ r)⁻¹ = -(1 - μ r) * (1 + μ r) / μ r := by
      field_simp [hμr0]; ring
    have hP1_val : (interpP1 μ S).eval (μ r)⁻¹ =
        (-1 : K) ^ ((m + 1) + (m - (r : ℕ)) + (S.filter (fun q ↦ r < q)).card + T.card + 1) *
          B₁ := by
      have hprod_S_eval : (∏ q ∈ S, (μ q - (μ r)⁻¹)) =
          (μ r - (μ r)⁻¹) * ∏ q ∈ T, (μ q - (μ r)⁻¹) := by simp only [S, Finset.prod_insert hrT]
      have h1 : (interpP1 μ S).eval (μ r)⁻¹ =
          (-1 : K) ^ (m + 1) * signField K m S *
            (upsilonProd μ S * upsilonPow μ S m * ((μ r)⁻¹) ^ (m + 1)) *
            phiFactor μ S * phiFactor μ Sᶜ *
            (∏ q ∈ S, (μ q - (μ r)⁻¹)) * ∏ q ∈ Sᶜ, (1 - (μ r)⁻¹ * μ q) := by
        simp only [interpP1, interpCoeff, Polynomial.eval_mul, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
        ring
      have hdiv_T : ((∏ q ∈ T, (μ r - μ q)) / ∏ q ∈ T, (1 - μ q * μ r)) *
          ∏ q ∈ T, (1 - μ q * μ r) = ∏ q ∈ T, (μ r - μ q) := div_mul_cancel₀ _ hprod_T_ne
      rw [h1, hsign_S, hups_S, hphi_S, hprod_S_eval, hconv1 T, hconv2 Sᶜ, hμr1,
        Finset.prod_div_distrib]
      have hre : (-1 : K) ^ (m + 1) * ((-1 : K) ^ (m - (r : ℕ)) * signField K m T) *
            (upsilonProd μ T * upsilonPow μ T m) *
            ((-1 : K) ^ (S.filter (fun q ↦ r < q)).card * (phiFactor μ T / (1 - μ r)) *
              ((∏ q ∈ T, (μ r - μ q)) / ∏ q ∈ T, (1 - μ q * μ r))) *
            phiFactor μ Sᶜ *
            ((-(1 - μ r) * (1 + μ r) / μ r) *
              ((-1 : K) ^ T.card * ((∏ q ∈ T, (1 - μ q * μ r)) / μ r ^ T.card))) *
            ((∏ q ∈ Sᶜ, (μ r - μ q)) / μ r ^ Sᶜ.card) =
          (-1 : K) ^ (m + 1) * (-1 : K) ^ (m - (r : ℕ)) *
            (-1 : K) ^ (S.filter (fun q ↦ r < q)).card * (-1 : K) ^ T.card * (-1 : K) *
            (signField K m T * upsilonProd μ T * upsilonPow μ T m * phiFactor μ T *
              phiFactor μ Sᶜ * ((1 - μ r) / (1 - μ r)) *
              ((1 + μ r) / (μ r ^ T.card * μ r ^ Sᶜ.card * μ r)) *
              (∏ q ∈ Sᶜ, (μ r - μ q)) *
              (((∏ q ∈ T, (μ r - μ q)) / ∏ q ∈ T, (1 - μ q * μ r)) *
                ∏ q ∈ T, (1 - μ q * μ r))) := by ring
      rw [hre, hdiv_T, div_self h1_r, hpow_m]
      rw [pow_add, pow_add, pow_add, pow_add, pow_one]
      dsimp [B₁]; ring
    have hP0_val : (interpP0 μ T).eval (μ r)⁻¹ =
        (-1 : K) ^ ((Tᶜ.filter (fun q ↦ r < q)).card + Sᶜ.card + 1) * B₁ := by
      simp only [interpP0, interpCoeff, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      have hprod_Tc_eval : (∏ q ∈ Tᶜ, (μ q - (μ r)⁻¹)) =
          (μ r - (μ r)⁻¹) * ∏ q ∈ Sᶜ, (μ q - (μ r)⁻¹) := by
        rw [hTc_eq, Finset.prod_insert hrSc]
      have hdiv_Sc : ((∏ q ∈ Sᶜ, (μ r - μ q)) / ∏ q ∈ Sᶜ, (1 - μ q * μ r)) *
          ∏ q ∈ Sᶜ, (1 - μ q * μ r) = ∏ q ∈ Sᶜ, (μ r - μ q) := div_mul_cancel₀ _ hprod_Sc_ne
      rw [hphi_Tc, hprod_Tc_eval, hconv1 Sᶜ, hconv2 T, hμr1, Finset.prod_div_distrib]
      have hre : signField K m T * upsilonProd μ T * upsilonPow μ T m * phiFactor μ T *
            ((-1) ^ (Tᶜ.filter (fun q ↦ r < q)).card * (phiFactor μ Sᶜ / (1 - μ r)) *
              ((∏ q ∈ Sᶜ, (μ r - μ q)) / ∏ q ∈ Sᶜ, (1 - μ q * μ r))) *
            ((-(1 - μ r) * (1 + μ r) / μ r) *
              ((-1 : K) ^ Sᶜ.card * ((∏ q ∈ Sᶜ, (1 - μ q * μ r)) / μ r ^ Sᶜ.card))) *
            ((∏ q ∈ T, (μ r - μ q)) / μ r ^ T.card) =
          (-1 : K) ^ (Tᶜ.filter (fun q ↦ r < q)).card * (-1 : K) ^ Sᶜ.card * (-1 : K) *
            (signField K m T * upsilonProd μ T * upsilonPow μ T m * phiFactor μ T *
              phiFactor μ Sᶜ * ((1 - μ r) / (1 - μ r)) *
              ((1 + μ r) / (μ r ^ T.card * μ r ^ Sᶜ.card * μ r)) *
              (∏ q ∈ T, (μ r - μ q)) *
              (((∏ q ∈ Sᶜ, (μ r - μ q)) / ∏ q ∈ Sᶜ, (1 - μ q * μ r)) *
                ∏ q ∈ Sᶜ, (1 - μ q * μ r))) := by ring
      rw [hre, hdiv_Sc, div_self h1_r, hpow_m]
      rw [pow_add, pow_add, pow_one]
      dsimp [B₁]; ring
    have hr_le : (r : ℕ) + 1 ≤ m := r.2
    have hsum_odd : ((m + 1) + (m - (r : ℕ)) + (S.filter (fun q ↦ r < q)).card + T.card + 1) +
        ((Tᶜ.filter (fun q ↦ r < q)).card + Sᶜ.card + 1) =
        2 * (2 * m - (r : ℕ)) + 1 := by
      set a := (S.filter (fun q ↦ r < q)).card; set b := (Tᶜ.filter (fun q ↦ r < q)).card
      set c := Sᶜ.card; set d := T.card; set e := (r : ℕ); omega
    rw [hP1_val, hP0_val, ← add_mul, neg_one_pow_add_eq_zero hsum_odd, zero_mul]

private lemma analyticalVolumeSumField_self_of_good {K : Type*} [Field K] :
    ∀ {n : ℕ} (lam : Fin n → K), GoodTuple lam →
      analyticalVolumeSumField n lam = vandermondeProd lam
  | 0, lam, _ => by
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [analyticalVolumeSumField, huniv, Finset.sum_singleton]; simp [vandermondeProd, signField]
  | m + 1, lam, hgood => by
    classical
    let μ : Fin m → K := lam ∘ Fin.succ
    have hμ : GoodTuple μ := goodTuple_tail hgood
    have ih := analyticalVolumeSumField_self_of_good μ hμ
    have h1 := hgood.2.1; have hprod := hgood.2.2.2.2
    let D : K := (1 - lam 0) * ∏ r : Fin m, (1 - lam 0 * μ r)
    have hD_ne : D ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (h1 0).symm)
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr (hprod 0 r.succ (Fin.succ_pos r)).symm)
    obtain ⟨hdeg_P, hdeg_Q⟩ := interp_natDegree_le μ
    let Ev : Finset K := insert (0 : K) (insert (1 : K)
      ((Finset.univ.image μ) ∪ (Finset.univ.image fun r ↦ (μ r)⁻¹)))
    have heval_Ev : ∀ x ∈ Ev, (interpP μ).eval x = (interpQ μ).eval x := by
      intro x hx; dsimp only [Ev] at hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact interp_eval_zero μ ih
      · exact interp_eval_one μ
      · exact interp_eval_mu hμ r
      · exact interp_eval_inv_mu hμ r
    have hPQ : interpP μ = interpQ μ :=
      Polynomial.eq_of_natDegree_lt_card_of_eval_eq' (interpP μ) (interpQ μ) Ev heval_Ev
        (by rw [goodTuple_eval_points_card hμ]
            exact max_lt (Nat.lt_succ_of_le hdeg_P) (Nat.lt_succ_of_le hdeg_Q))
    have heval_lam0 := congrArg (Polynomial.eval (lam 0)) hPQ
    have hLHS_D : analyticalVolumeSumField (m + 1) lam * D = (interpP μ).eval (lam 0) := by
      rw [analyticalVolumeSumField]
      have hsplit : (∑ J : Finset (Fin (m + 1)),
            signField K (m + 1) J * upsilonPow lam J (m + 1) * phiFactor lam J * phiFactor lam Jᶜ) =
          ∑ S : Finset (Fin m),
            (signField K (m + 1) (S.map (succEmb m).toEmbedding) *
              upsilonPow lam (S.map (succEmb m).toEmbedding) (m + 1) *
              phiFactor lam (S.map (succEmb m).toEmbedding) *
              phiFactor lam (S.map (succEmb m).toEmbedding)ᶜ +
             signField K (m + 1) (insert 0 (S.map (succEmb m).toEmbedding)) *
              upsilonPow lam (insert 0 (S.map (succEmb m).toEmbedding)) (m + 1) *
              phiFactor lam (insert 0 (S.map (succEmb m).toEmbedding)) *
              phiFactor lam (insert 0 (S.map (succEmb m).toEmbedding))ᶜ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun J : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∉ J), Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_bij (fun (S : Finset (Fin m)) _ ↦ S.map (succEmb m).toEmbedding)
            (fun _ _ ↦ by simp [Fin.succ_ne_zero])
            (fun S₁ _ S₂ _ h ↦ Finset.map_injective (succEmb m).toEmbedding h)
            (fun J hJ ↦ ?_) (fun _ _ ↦ rfl)).symm
          have h0J : (0 : Fin (m + 1)) ∉ J := (Finset.mem_filter.mp hJ).2
          refine ⟨J.preimage (succEmb m).toEmbedding
            (fun a _ b _ h ↦ (succEmb m).injective h), Finset.mem_univ _, ?_⟩
          ext x; induction x using Fin.cases with
          | zero => simp [Fin.succ_ne_zero, h0J]
          | succ i =>
            rw [Finset.mem_map]; constructor
            · rintro ⟨a, ha, h⟩; rw [succEmb_apply] at h; rw [← h]; exact Finset.mem_preimage.mp ha
            · intro hi; exact ⟨i, Finset.mem_preimage.mpr (by simpa [succEmb_apply] using hi), rfl⟩
        · refine (Finset.sum_bij
            (fun (S : Finset (Fin m)) _ ↦ insert 0 (S.map (succEmb m).toEmbedding))
            (fun _ _ ↦ by simp)
            (fun S₁ _ S₂ _ h ↦ ?_)
            (fun J hJ ↦ ?_) (fun _ _ ↦ rfl)).symm
          · have h0₁ : (0 : Fin (m + 1)) ∉ S₁.map (succEmb m).toEmbedding := by
              simp [Fin.succ_ne_zero]
            have h0₂ : (0 : Fin (m + 1)) ∉ S₂.map (succEmb m).toEmbedding := by
              simp [Fin.succ_ne_zero]
            have her := congrArg (fun T : Finset (Fin (m + 1)) ↦ T.erase 0) h
            simpa [Finset.erase_insert h0₁, Finset.erase_insert h0₂] using her
          · have h0J : (0 : Fin (m + 1)) ∈ J := by simpa using (Finset.mem_filter.mp hJ).2
            refine ⟨(J.erase 0).preimage (succEmb m).toEmbedding
              (fun a _ b _ h ↦ (succEmb m).injective h), Finset.mem_univ _, ?_⟩
            ext x; induction x using Fin.cases with
            | zero => simp [Fin.succ_ne_zero, h0J]
            | succ i =>
              rw [Finset.mem_insert]; simp only [Fin.succ_ne_zero, false_or]
              rw [Finset.mem_map]; constructor
              · rintro ⟨a, ha, h⟩; rw [succEmb_apply] at h
                rw [← h]; exact (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2
              · intro hi
                refine ⟨i, Finset.mem_preimage.mpr ?_, rfl⟩
                exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, by simpa [succEmb_apply] using hi⟩
      rw [hsplit, Finset.sum_mul]
      simp only [interpP, Polynomial.eval_finsetSum, Polynomial.eval_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have h0_not : (0 : Fin (m + 1)) ∉ S.map (succEmb m).toEmbedding := by simp [Fin.succ_ne_zero]
      have hphi_S : phiFactor lam (S.map (succEmb m).toEmbedding) = phiFactor μ S := by
        rw [← phiFactor_comp_orderEmbedding]; rfl
      have hphi_Sc : phiFactor lam (Sᶜ.map (succEmb m).toEmbedding) = phiFactor μ Sᶜ := by
        rw [← phiFactor_comp_orderEmbedding]; rfl
      have hups_S : upsilonPow lam (S.map (succEmb m).toEmbedding) (m + 1) =
          upsilonProd μ S * upsilonPow μ S m := by
        simp [μ, upsilonPow_def, upsilonProd_def, Finset.prod_map, pow_succ',
          ← Finset.prod_mul_distrib]
      have hups_0S : upsilonPow lam (insert 0 (S.map (succEmb m).toEmbedding)) (m + 1) =
          lam 0 ^ (m + 1) * upsilonProd μ S * upsilonPow μ S m := by
        rw [upsilonPow_def, Finset.prod_insert h0_not, ← upsilonPow_def, hups_S]; ring
      have hD_Sc : D =
          ((1 - lam 0) * ∏ r ∈ Sᶜ, (1 - lam 0 * μ r)) * ∏ r ∈ S, (1 - lam 0 * μ r) := by
        dsimp [D]; rw [← Finset.prod_mul_prod_compl S (fun r ↦ 1 - lam 0 * μ r),
          mul_comm (∏ r ∈ S, _), mul_assoc]
      have hD_S : D = ((1 - lam 0) * ∏ r ∈ S, (1 - lam 0 * μ r)) * ∏ r ∈ Sᶜ, (1 - lam 0 * μ r) := by
        dsimp [D]; rw [← Finset.prod_mul_prod_compl S (fun r ↦ 1 - lam 0 * μ r), mul_assoc]
      have hclr_Sc := phiFactor_clear_zero_aux lam Sᶜ (sub_ne_zero.mpr (h1 0).symm)
        (fun r _ ↦ sub_ne_zero.mpr (hprod 0 r.succ (Fin.succ_pos r)).symm)
      have hclr_S := phiFactor_clear_zero_aux lam S (sub_ne_zero.mpr (h1 0).symm)
        (fun r _ ↦ sub_ne_zero.mpr (hprod 0 r.succ (Fin.succ_pos r)).symm)
      change phiFactor lam (insert 0 (Sᶜ.map (succEmb m).toEmbedding)) *
          ((1 - lam 0) * ∏ r ∈ Sᶜ, (1 - lam 0 * μ r)) =
        phiFactor μ Sᶜ * ∏ r ∈ Sᶜ, (μ r - lam 0) at hclr_Sc
      change phiFactor lam (insert 0 (S.map (succEmb m).toEmbedding)) *
          ((1 - lam 0) * ∏ r ∈ S, (1 - lam 0 * μ r)) =
        phiFactor μ S * ∏ r ∈ S, (μ r - lam 0) at hclr_S
      rw [add_mul, signField_map_succ, signField_insert_zero_map_succ, compl_map_succ,
        compl_insert_zero_map_succ, hphi_S, hphi_Sc, hups_S, hups_0S]
      simp only [interpP0, interpP1, interpCoeff, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      congr 1
      · calc signField K m S * (upsilonProd μ S * upsilonPow μ S m) * phiFactor μ S *
              phiFactor lam (insert 0 (Sᶜ.map (succEmb m).toEmbedding)) * D
            = signField K m S * upsilonProd μ S * upsilonPow μ S m * phiFactor μ S *
                (phiFactor lam (insert 0 (Sᶜ.map (succEmb m).toEmbedding)) *
                  ((1 - lam 0) * ∏ r ∈ Sᶜ, (1 - lam 0 * μ r))) *
                ∏ r ∈ S, (1 - lam 0 * μ r) := by rw [hD_Sc]; ring
          _ = signField K m S * upsilonProd μ S * upsilonPow μ S m * phiFactor μ S *
                phiFactor μ Sᶜ * (∏ r ∈ Sᶜ, (μ r - lam 0)) * ∏ r ∈ S, (1 - lam 0 * μ r) := by
                rw [hclr_Sc]; ring
      · calc (-1 : K) ^ (m + 1) * signField K m S *
              (lam 0 ^ (m + 1) * upsilonProd μ S * upsilonPow μ S m) *
              phiFactor lam (insert 0 (S.map (succEmb m).toEmbedding)) * phiFactor μ Sᶜ * D
            = (-1 : K) ^ (m + 1) * signField K m S * upsilonProd μ S * upsilonPow μ S m *
                phiFactor μ Sᶜ * lam 0 ^ (m + 1) *
                (phiFactor lam (insert 0 (S.map (succEmb m).toEmbedding)) *
                  ((1 - lam 0) * ∏ r ∈ S, (1 - lam 0 * μ r))) *
                ∏ r ∈ Sᶜ, (1 - lam 0 * μ r) := by rw [hD_S]; ring
          _ = (-1 : K) ^ (m + 1) * (signField K m S * upsilonProd μ S * upsilonPow μ S m *
                phiFactor μ S * phiFactor μ Sᶜ) * lam 0 ^ (m + 1) *
                (∏ r ∈ S, (μ r - lam 0)) * ∏ r ∈ Sᶜ, (1 - lam 0 * μ r) := by
                rw [hclr_S]; ring
    have hRHS_D : vandermondeProd lam * D = (interpQ μ).eval (lam 0) := by
      have hvand : vandermondeProd lam = (∏ r : Fin m, (μ r - lam 0)) * vandermondeProd μ := by
        rw [vandermondeProd, Fin.prod_univ_succ]; congr 1
        · have hfilt0 : (Finset.univ.filter (fun j : Fin (m + 1) ↦ (0 : Fin (m + 1)) < j)) =
              Finset.univ.map (succEmb m).toEmbedding := by
            ext x; induction x using Fin.cases <;> simp [Fin.succ_ne_zero]
          rw [hfilt0, Finset.prod_map]; rfl
        · rw [vandermondeProd]; refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hfiltr : (Finset.univ.filter (fun j : Fin (m + 1) ↦ r.succ < j)) =
              (Finset.univ.filter (fun j : Fin m ↦ r < j)).map (succEmb m).toEmbedding := by
            ext x; induction x using Fin.cases <;> simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff]
          rw [hfiltr, Finset.prod_map]; rfl
      rw [hvand]; dsimp [D, interpQ]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]; ring
    exact mul_right_cancel₀ hD_ne (by rw [hLHS_D, hRHS_D, heval_lam0])

private lemma linear_root_finset (a b : ℝ) (hb : b ≠ 0) :
    ∃ F : Finset ℝ, ∀ t : ℝ, a + t * b = 0 → t ∈ F := by
  refine ⟨{-a / b}, fun t ht ↦ Finset.mem_singleton.mpr ?_⟩
  have h1 : t * b = -a := by linear_combination ht
  exact eq_div_of_mul_eq hb h1

private lemma quad_root_finset (a b c d : ℝ) (hbd : b * d ≠ 0) :
    ∃ F : Finset ℝ, ∀ t : ℝ, (a + t * b) * (c + t * d) = 1 → t ∈ F := by
  let p : Polynomial ℝ := (Polynomial.C a + Polynomial.C b * Polynomial.X) *
    (Polynomial.C c + Polynomial.C d * Polynomial.X) - 1
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hev0 : p.eval 0 = 0 := by rw [hp0, Polynomial.eval_zero]
    have hev1 : p.eval 1 = 0 := by rw [hp0, Polynomial.eval_zero]
    have hevm1 : p.eval (-1) = 0 := by rw [hp0, Polynomial.eval_zero]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hev0 hev1 hevm1
    exact hbd (by linarith)
  refine ⟨p.roots.toFinset, fun t ht ↦ ?_⟩
  refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr ?_)
  simp only [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination ht

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousAt_finset_prod_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun t ↦ ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma analyticalVolumeSum_eq_field {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) :
    analyticalVolumeSum N lam = analyticalVolumeSumField N lam := by
  simp only [analyticalVolumeSum_def, analyticalVolumeSumField, signCoeff_def, signField]

/-- **Base case `N = n` of Theorem 4** (`\label{eq:e220253}`–`\label{eq:e220264}`): for any tuple
`lam : Fin n → ℝ` with `λ_i ≠ 1` and `λ_i λ_j ≠ 1` (`i < j`), the analytical subset sum at
`N = n` equals the Vandermonde product `∏_{i < j} (λ_j - λ_i)`. -/
theorem analyticalVolumeSum_self {n : ℕ} (lam : Fin n → ℝ)
    (h1 : ∀ i, lam i ≠ 1) (h2 : ∀ i j, i < j → lam i * lam j ≠ 1) :
    analyticalVolumeSum n lam =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (lam j - lam i) := by
  classical
  let step : Fin n → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ)
  let lamT : ℝ → Fin n → ℝ := fun t i ↦ lam i + t * step i
  have hstep_pos : ∀ i : Fin n, 0 < step i := fun i ↦ by dsimp [step]; positivity
  have hstep_inj : Function.Injective step := fun i j hij ↦ by
    dsimp [step] at hij
    have : (i : ℕ) = (j : ℕ) := by exact_mod_cast add_right_cancel hij
    exact Fin.ext this
  choose F0 hF0 using fun i : Fin n ↦ linear_root_finset (lam i) (step i) (ne_of_gt (hstep_pos i))
  choose F1 hF1 using fun i : Fin n ↦
    linear_root_finset (lam i - 1) (step i) (ne_of_gt (hstep_pos i))
  choose Fm1 hFm1 using fun i : Fin n ↦
    linear_root_finset (lam i + 1) (step i) (ne_of_gt (hstep_pos i))
  choose Fpr hFpr using fun p : Fin n × Fin n ↦
    quad_root_finset (lam p.1) (step p.1) (lam p.2) (step p.2)
      (mul_ne_zero (ne_of_gt (hstep_pos p.1)) (ne_of_gt (hstep_pos p.2)))
  let Feq : Fin n × Fin n → Finset ℝ := fun p ↦
    if p.1 = p.2 then ∅ else {-(lam p.1 - lam p.2) / (step p.1 - step p.2)}
  have hFeq : ∀ (i j : Fin n) (t : ℝ), i ≠ j → lamT t i = lamT t j → t ∈ Feq (i, j) := by
    intro i j t hne hij
    dsimp [Feq]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), Finset.mem_singleton]
    have hsub : t * (step i - step j) = -(lam i - lam j) := by
      dsimp [lamT] at hij; linear_combination hij
    exact eq_div_of_mul_eq (sub_ne_zero.mpr fun heq ↦ hne (hstep_inj heq)) hsub
  let B : Finset ℝ :=
    (Finset.univ.biUnion F0) ∪ (Finset.univ.biUnion F1) ∪ (Finset.univ.biUnion Fm1) ∪
      (Finset.univ.biUnion Feq) ∪ (Finset.univ.biUnion Fpr)
  have hev_notB : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∉ B := by
    have hnot : ∀ b ∈ B, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ≠ b := fun b _ ↦ by
      by_cases hb0 : b = 0
      · subst hb0; filter_upwards [self_mem_nhdsWithin] with t ht; exact ne_of_gt ht
      · exact nhdsWithin_le_nhds (isOpen_ne.eventually_mem (Ne.symm hb0))
    have hall := (Filter.eventually_all_finset B).mpr hnot
    filter_upwards [hall] with t ht htB
    exact ht t htB rfl
  have hev_eq : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      analyticalVolumeSum n (lamT t) = vandermondeProd (lamT t) := by
    filter_upwards [hev_notB] with t htB
    have hgood : GoodTuple (lamT t) := by
      refine ⟨fun i h0 ↦ htB ?_, fun i h1' ↦ htB ?_, fun i hm1' ↦ htB ?_,
        fun i j hij ↦ by_contra fun hne ↦ htB ?_, fun i j hij hpr ↦ htB ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hF0 i t h0⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, hF1 i t (by dsimp [lamT] at h1'; linear_combination h1')⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, hFm1 i t (by dsimp [lamT] at hm1'; linear_combination hm1')⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hFeq i j t hne hij⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(i, j), Finset.mem_univ _, hFpr (i, j) t hpr⟩)
    rw [analyticalVolumeSum_eq_field]
    exact analyticalVolumeSumField_self_of_good (lamT t) hgood
  have hcont_lam : ∀ i : Fin n, Continuous (fun t : ℝ ↦ lamT t i) := fun i ↦ by
    dsimp [lamT]; fun_prop
  have hcont_phi : ∀ J : Finset (Fin n), ContinuousAt (fun t : ℝ ↦ phiFactor (lamT t) J) 0 :=
    fun J ↦ by
      simp only [phiFactor_def]
      refine ContinuousAt.mul ?_ ?_
      · refine continuousAt_finset_prod_aux J _ 0 fun i _ ↦
          continuousAt_finset_prod_aux _ _ 0 fun j hj ↦ ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        refine ((hcont_lam j).sub (hcont_lam i)).continuousAt.div
          (continuous_const.sub ((hcont_lam i).mul (hcont_lam j))).continuousAt ?_
        simpa [lamT] using sub_ne_zero.mpr (h2 i j hij).symm
      · refine continuousAt_finset_prod_aux J _ 0 fun i _ ↦ ?_
        refine continuousAt_const.div (continuous_const.sub (hcont_lam i)).continuousAt ?_
        simpa [lamT] using sub_ne_zero.mpr (h1 i).symm
  have hcont_lhs : ContinuousAt (fun t : ℝ ↦ analyticalVolumeSum n (lamT t)) 0 := by
    simp only [analyticalVolumeSum_def, upsilonPow_def]
    refine continuousAt_finset_sum_aux Finset.univ _ 0 fun J _ ↦ ?_
    refine ((continuousAt_const.mul (continuousAt_finset_prod_aux J _ 0 fun i _ ↦
      ((hcont_lam i).pow n).continuousAt)).mul (hcont_phi J)).mul (hcont_phi Jᶜ)
  have hcont_rhs : ContinuousAt (fun t : ℝ ↦ vandermondeProd (lamT t)) 0 := by
    simp only [vandermondeProd]
    refine continuousAt_finset_prod_aux Finset.univ _ 0 fun i _ ↦
      continuousAt_finset_prod_aux _ _ 0 fun j _ ↦ ?_
    exact ((hcont_lam j).sub (hcont_lam i)).continuousAt
  have hlam0 : lamT 0 = lam := by ext i; simp [lamT]
  have heq0 := tendsto_nhds_unique
    (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hev_eq)
    (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [hlam0, vandermondeProd] using heq0

end Papers.arxiv_2210_08480
