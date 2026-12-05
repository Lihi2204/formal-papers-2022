module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.GenericEvaluation
public import Papers.arxiv_2201_07113.GMMFBent

/-!
# Subspace Balancedness, Ternary Character-Sum Weights, and $t$-Weight Codes

This module formalizes subspace balancedness, integer character sums for symmetric ternary defining
sets, preimage character-sum identities, and the $t$-weight linear code predicate from Sections 2.5,
3, and 4 of Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent
Functions* (`arXiv:2201.07113v1`):

- Subspace balancedness of $x \mapsto B(u, x)$ on $D \le V$ when $u \notin D^\perp$ (`fact_bal`).
- Integer character sums `charSumInt` and ternary Hamming weight formulas for symmetric defining
  sets $S = -S \subseteq V$.
- Preimage character-sum decompositions across $C_0(f), C_1(f), C_2(f)$ and $D_0(f), D_1(f),
  D_2(f)$.
- The $t$-weight linear code predicate `IsTWeightCode` and weight-distribution criteria for two-
  and three-weight codes and their minimum Hamming distances.

## Main declarations

- `fact_bal`: fiber balancedness and character-sum vanishing on subspaces.
- `charSumInt`, `sum_pRootOfUnityZMod_eq_charSumInt`,
  `three_mul_hammingNorm_genericEvalMap_eq`,
  `three_mul_hammingNorm_genericEvalMap_eq_nonzeroSubset`: ternary Hamming weight formulas.
- `sum_charSumInt_mul_pRootOfUnityZMod_pos`, `sum_charSumInt_mul_pRootOfUnityZMod_neg`,
  `sum_charSumInt_bentPosPreimage_eq`, `sum_charSumInt_bentNegPreimage_eq`: preimage character-sum
  relations on $C_i(f)$ and $D_i(f)$.
- `IsTWeightCode`, `isTWeightCode_three_and_minDist_of_weightDistribution`,
  `isTWeightCode_two_and_minDist_of_weightDistribution`: $t$-weight linear codes and minimum
  distance from weight distributions.

## Source correspondence

- Section 2.5 (`main.tex:556-562`): `IsTWeightCode`.
- Section 3 (`\label{SectionConstruction}`): `fact_bal` (Fact `\ref{bal}`),
  `three_mul_hammingNorm_genericEvalMap_eq` (`\eqref{wt}`),
  `three_mul_hammingNorm_genericEvalMap_eq_nonzeroSubset` (`\eqref{wts}`).
- Section 4 (`\label{SectionConstruction-}`):
  `three_mul_hammingNorm_genericEvalMap_eq_nonzeroSubset` (`\eqref{wts-}`).

## Formalization notes

In Section 2.5 (`main.tex:561`), the definition of a $t$-weight code writes
$|\{a : a \in \mathbb{F}_p^\star \mid E_a \ne 0\}| = t$ instead of indexing over positive
integer Hamming weights $a \in \{1, \dots, n\}$ (matching `main.tex:560` where the weight
distribution is $(1, E_1, \dots, E_n)$); over $\mathbb{F}_3^\star$ there are only $2$ elements,
which would preclude any three-weight ternary code. `IsTWeightCode` counts positive integer weights
$w \ne 0$ with nonzero `Set.weightDistribution`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction TauCeti InformationTheory
open scoped BigOperators

section TernaryCharacterWeights

/-- **Balancedness on subspaces**: if $D \le V$ is a subspace over $\mathbb{F}_p$
and $u \notin D^\perp$, then $x \mapsto B(u, x)$ is balanced on $D$ (each fiber in $D$ has size
$|D| / p$) and $\sum_{x \in D} \zeta_p^{B(u, x)} = 0$. -/
theorem fact_bal {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB_refl : B.IsRefl) (D : Submodule (ZMod p) V) [Fintype D] {u : V}
    (hu : u ∉ B.orthogonal D) :
    (∀ c : ZMod p,
      Fintype.card {x : D // B u x.1 = c} * p = Fintype.card D) ∧
    (∑ x : D, pRootOfUnityZMod p (B u x.1)) = 0 := by
  have hp : p.Prime := Fact.out
  refine ⟨fun c ↦ ?_, ?_⟩
  · have hcard := card_bilin_eq_on_submodule_of_not_mem_orthogonal D hB_refl u hu c
    rw [hcard, ZMod.card, card_eq_pow_finrank (p := p), ← pow_succ]
    congr 1
    have hpos : 0 < Module.finrank (ZMod p) D := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu
      push Not at hu
      obtain ⟨w, hwD, hwu⟩ := hu
      have hw0 : (⟨w, hwD⟩ : D) ≠ 0 := by
        intro h0
        have hw0' : w = 0 := congrArg Subtype.val h0
        rw [hw0', B.zero_left] at hwu
        exact hwu rfl
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hwD⟩, hw0⟩
    omega
  · let ℓ : D →ₗ[ZMod p] ZMod p :=
      { toFun := fun x ↦ B u x.1
        map_add' := fun x y ↦ B.add_right u x.1 y.1
        map_smul' := fun a x ↦ by simp [B.smul_right] }
    have hℓ : ℓ ≠ 0 := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu
      push Not at hu
      obtain ⟨w, hwD, hwu⟩ := hu
      intro h0
      have h1 : ℓ ⟨w, hwD⟩ = 0 := by rw [h0]; rfl
      exact hwu (hB_refl.eq_iff.mp h1)
    exact sum_pRootOfUnityZMod_linearMap_of_ne_zero hℓ

private lemma pRootOfUnity_three_sq :
    pRootOfUnity 3 ^ 2 = -1 - pRootOfUnity 3 := by
  have hsum := sum_pRootOfUnityZMod 3 (by decide)
  have h3 : (∑ j : ZMod 3, pRootOfUnityZMod 3 j) =
      pRootOfUnityZMod 3 0 + pRootOfUnityZMod 3 1 + pRootOfUnityZMod 3 2 := by
    exact Fin.sum_univ_three (pRootOfUnityZMod 3)
  rw [h3, pRootOfUnityZMod_zero, pRootOfUnityZMod_def, pRootOfUnityZMod_def] at hsum
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rw [hv1, hv2, pow_one] at hsum
  linear_combination hsum

/-- Integer value of the ternary character sum $\sum_{x \in S} \zeta_3^{B(u, x)}$ for a
symmetric subset $S = -S \subseteq V$. -/
noncomputable def charSumInt {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod 3) V) (S : Set V) (u : V) : ℤ := by
  classical
  exact ((Finset.univ.filter fun x : V ↦ x ∈ S ∧ B u x = 0).card : ℤ) -
    ((Finset.univ.filter fun x : V ↦ x ∈ S ∧ B u x = 1).card : ℤ)

/-- Character-sum identity $\sum_{x \in S} \zeta_3^{B(u, x)} = \mathrm{charSumInt}\ B\ S\ u$
for any symmetric subset $S = -S$. -/
lemma sum_pRootOfUnityZMod_eq_charSumInt {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V} [Fintype S]
    (hS : ∀ x ∈ S, -x ∈ S) (u : V) :
    (∑ x ∈ S.toFinset, pRootOfUnityZMod 3 (B u x)) = (charSumInt B S u : ℂ) := by
  classical
  let F0 := S.toFinset.filter fun x ↦ B u x = 0
  let F1 := S.toFinset.filter fun x ↦ B u x = 1
  let F2 := S.toFinset.filter fun x ↦ B u x = 2
  have hF0_card : (Finset.univ.filter fun x : V ↦ x ∈ S ∧ B u x = 0).card = F0.card := by
    refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hx.1, hx.2⟩
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mp hy'.1, hy'.2⟩, rfl⟩
  have hF1_card : (Finset.univ.filter fun x : V ↦ x ∈ S ∧ B u x = 1).card = F1.card := by
    refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hx.1, hx.2⟩
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mp hy'.1, hy'.2⟩, rfl⟩
  have hcard12 : F1.card = F2.card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ (fun _ _ _ _ h ↦ neg_injective h) ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (hS x (Set.mem_toFinset.mp hx'.1)), ?_⟩
      rw [B.neg_right, hx'.2]
      decide
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      refine ⟨-y, Finset.mem_filter.mpr
        ⟨Set.mem_toFinset.mpr (hS y (Set.mem_toFinset.mp hy'.1)), ?_⟩, neg_neg y⟩
      rw [B.neg_right, hy'.2]
      decide
  have hdisj01 : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hdisj012 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun x hx01 hx2 ↦ by
    have h2 := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · rw [(Finset.mem_filter.mp hx0).2] at h2; exact absurd h2 (by decide)
    · rw [(Finset.mem_filter.mp hx1).2] at h2; exact absurd h2 (by decide)
  have hunion : (F0 ∪ F1) ∪ F2 = S.toFinset := by
    ext x
    simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hlt : (B u x).val < 3 := ZMod.val_lt (B u x)
      have hval : ((B u x).val : ZMod 3) = B u x := ZMod.natCast_zmod_val (B u x)
      interval_cases h : (B u x).val
      · left; left; refine ⟨hx, ?_⟩; rw [← hval]; norm_num
      · left; right; refine ⟨hx, ?_⟩; rw [← hval]; norm_num
      · right; refine ⟨hx, ?_⟩; rw [← hval]; norm_num
  have hs0 : ∑ x ∈ F0, pRootOfUnityZMod 3 (B u x) = (F0.card : ℂ) := by
    have hterm : ∀ x ∈ F0, pRootOfUnityZMod 3 (B u x) = 1 := fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, pRootOfUnityZMod_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs1 : ∑ x ∈ F1, pRootOfUnityZMod 3 (B u x) = (F1.card : ℂ) * pRootOfUnity 3 := by
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hterm : ∀ x ∈ F1, pRootOfUnityZMod 3 (B u x) = pRootOfUnity 3 := fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, pRootOfUnityZMod_def, hv1, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hs2 : ∑ x ∈ F2, pRootOfUnityZMod 3 (B u x) =
      (F1.card : ℂ) * (-1 - pRootOfUnity 3) := by
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    have hterm : ∀ x ∈ F2, pRootOfUnityZMod 3 (B u x) = -1 - pRootOfUnity 3 := fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, pRootOfUnityZMod_def, hv2, pRootOfUnity_three_sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard12]
  rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01, hs0, hs1, hs2]
  unfold charSumInt
  rw [hF0_card, hF1_card]
  push_cast
  ring

/-- Ternary Hamming weight formula:
for any symmetric subset $S = -S$,
$3 \cdot \mathrm{wt}(c_u) = 2 |S| - 2 \chi_u(S) = 2 |S^\star| - 2 \chi_u(S^\star)$. -/
theorem three_mul_hammingNorm_genericEvalMap_eq {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V} [Fintype S]
    [Fintype (nonzeroSubset S)] (hS : ∀ x ∈ S, -x ∈ S) (u : V) :
    (3 : ℤ) * (hammingNorm (genericEvalMap B S u) : ℤ) =
      2 * (S.toFinset.card : ℤ) - 2 * charSumInt B S u := by
  classical
  obtain ⟨Z, hZsum, hZwt⟩ := exists_int_sum_exp_ternary_of_neg_mem_toFinset B hS u
  have hchar := sum_pRootOfUnityZMod_eq_charSumInt B hS u
  have hfin : (∑ x ∈ S.toFinset, pRootOfUnityZMod 3 (B u x)) =
      ∑ x ∈ S.toFinset, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x).val := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pRootOfUnityZMod_def, pRootOfUnity_def]
    congr 2
  have hZeq : Z = charSumInt B S u :=
    Int.cast_injective (hZsum.symm.trans (hfin.symm.trans hchar))
  rwa [hZeq] at hZwt

/-- Nonzero-subset form of `three_mul_hammingNorm_genericEvalMap_eq`:
$3 \cdot \mathrm{wt}(c_u) = 2 |S^\star| - 2 (\chi_u(S) - \mathbf{1}_{0 \in S})$. -/
theorem three_mul_hammingNorm_genericEvalMap_eq_nonzeroSubset {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] [Fintype V] (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V}
    [Decidable ((0 : V) ∈ S)] [Fintype (nonzeroSubset S)] (hS : ∀ x ∈ S, -x ∈ S) (u : V) :
    (3 : ℤ) * (hammingNorm (genericEvalMap B S u) : ℤ) =
      2 * (Fintype.card (nonzeroSubset S) : ℤ) -
        2 * (charSumInt B S u - if (0 : V) ∈ S then 1 else 0) := by
  by_cases h0 : (0 : V) ∈ S
  · simp only [h0, ↓reduceIte]
    classical
    obtain ⟨Z, hZsum, hZwt⟩ := exists_int_sum_exp_ternary_of_neg_mem B hS u
    have hchar := sum_pRootOfUnityZMod_eq_charSumInt B hS u
    have hfin : (∑ x ∈ S.toFinset, pRootOfUnityZMod 3 (B u x)) =
        ∑ x ∈ S.toFinset, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x).val := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pRootOfUnityZMod_def, pRootOfUnity_def]
      congr 2
    have herase :
        ∑ x ∈ S.toFinset.erase 0, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x).val =
          ∑ x : nonzeroSubset S, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x.1).val := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp (Finset.mem_of_mem_erase hx),
        Finset.ne_of_mem_erase hx⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ (fun _ _ ↦ rfl)
      intro x _
      exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2, Set.mem_toFinset.mpr x.2.1⟩, Subtype.ext rfl⟩
    have h0fin : (0 : V) ∈ S.toFinset := Set.mem_toFinset.mpr h0
    have hsplit := Finset.add_sum_erase S.toFinset
      (fun x ↦ Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x).val) h0fin
    rw [B.zero_right, ZMod.val_zero, pow_zero, herase, hZsum] at hsplit
    have hcast : ((1 + Z : ℤ) : ℂ) = (charSumInt B S u : ℂ) := by
      push_cast
      exact hsplit.trans (hfin.symm.trans hchar)
    have hZ1 : 1 + Z = charSumInt B S u := Int.cast_injective hcast
    omega
  · simp only [h0, ↓reduceIte, sub_zero]
    classical
    obtain ⟨Z, hZsum, hZwt⟩ := exists_int_sum_exp_ternary_of_neg_mem B hS u
    have hchar := sum_pRootOfUnityZMod_eq_charSumInt B hS u
    have hfin : (∑ x ∈ S.toFinset, pRootOfUnityZMod 3 (B u x)) =
        ∑ x ∈ S.toFinset, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x).val := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pRootOfUnityZMod_def, pRootOfUnity_def]
      congr 2
    have herase :
        ∑ x ∈ S.toFinset.erase 0, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x).val =
          ∑ x : nonzeroSubset S, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x.1).val := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp (Finset.mem_of_mem_erase hx),
        Finset.ne_of_mem_erase hx⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ (fun _ _ ↦ rfl)
      intro x _
      exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2, Set.mem_toFinset.mpr x.2.1⟩, Subtype.ext rfl⟩
    have h0fin : (0 : V) ∉ S.toFinset := mt Set.mem_toFinset.mp h0
    have heq : S.toFinset.erase 0 = S.toFinset := Finset.erase_eq_of_notMem h0fin
    have hZ_char : (Z : ℂ) = (charSumInt B S u : ℂ) := by
      rw [← hZsum, ← herase, heq, ← hfin, hchar]
    have hZ0 : Z = charSumInt B S u := Int.cast_injective hZ_char
    omega

/-- Relation between $\sum_{i \in \mathbb{F}_3} \chi_u(C_i(f)) \zeta_3^i$ and $S_0(f, u)$. -/
lemma sum_charSumInt_mul_pRootOfUnityZMod_pos {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) {f : V → ZMod 3} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) (u : V) :
    (∑ i : ZMod 3, (charSumInt B (bentPosPreimage B f i) u : ℂ) * pRootOfUnityZMod 3 i) =
      bentPosCharSum B f u := by
  rw [bentPosCharSum_eq_sum_bentPosPreimage B f u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : ∀ x ∈ bentPosPreimage B f i, -x ∈ bentPosPreimage B f i := by
    intro x hx
    rw [← Set.mem_neg, neg_bentPosPreimage_eq_of_even (by decide) hf heven i]
    exact hx
  have hcomm :
      (∑ α ∈ (bentPosPreimage B f i).toFinset, pRootOfUnityZMod 3 (B α u)) =
        ∑ α ∈ (bentPosPreimage B f i).toFinset, pRootOfUnityZMod 3 (B u α) :=
    Finset.sum_congr rfl fun α _ ↦ by rw [hB_symm.eq α u]
  rw [hcomm, sum_pRootOfUnityZMod_eq_charSumInt B hsym u]

/-- Relation between $\sum_{i \in \mathbb{F}_3} \chi_u(D_i(f)) \zeta_3^i$ and $S_1(f, u)$. -/
lemma sum_charSumInt_mul_pRootOfUnityZMod_neg {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) {f : V → ZMod 3} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) (u : V) :
    (∑ i : ZMod 3, (charSumInt B (bentNegPreimage B f i) u : ℂ) * pRootOfUnityZMod 3 i) =
      bentNegCharSum B f u := by
  rw [bentNegCharSum_eq_sum_bentNegPreimage B f u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : ∀ x ∈ bentNegPreimage B f i, -x ∈ bentNegPreimage B f i := by
    intro x hx
    rw [← Set.mem_neg, neg_bentNegPreimage_eq_of_even (by decide) hf heven i]
    exact hx
  have hcomm :
      (∑ α ∈ (bentNegPreimage B f i).toFinset, pRootOfUnityZMod 3 (B α u)) =
        ∑ α ∈ (bentNegPreimage B f i).toFinset, pRootOfUnityZMod 3 (B u α) :=
    Finset.sum_congr rfl fun α _ ↦ by rw [hB_symm.eq α u]
  rw [hcomm, sum_pRootOfUnityZMod_eq_charSumInt B hsym u]

/-- Sum of integer character sums across $C_0(f), C_1(f), C_2(f)$ when $B_+(f) = W$ is a
subspace of dimension $r$: equals $3^r$ if $u \in W^\perp$ and $0$ otherwise. -/
lemma sum_charSumInt_bentPosPreimage_eq {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_refl : B.IsRefl) {f : V → ZMod 3} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) (u : V) [Decidable (u ∈ B.orthogonal W)] :
    charSumInt B (bentPosPreimage B f 0) u +
      charSumInt B (bentPosPreimage B f 1) u +
      charSumInt B (bentPosPreimage B f 2) u =
      if u ∈ B.orthogonal W then (3 ^ Module.finrank (ZMod 3) W : ℤ) else 0 := by
  by_cases hu : u ∈ B.orthogonal W
  · simp only [hu, ↓reduceIte]
    classical
    have hsym (i : ZMod 3) : ∀ x ∈ bentPosPreimage B f i, -x ∈ bentPosPreimage B f i := by
      intro x hx
      rw [← Set.mem_neg, neg_bentPosPreimage_eq_of_even (by decide) hf heven i]
      exact hx
    have hunion :
        (W : Set V).toFinset =
          Finset.univ.biUnion (fun i : ZMod 3 ↦ (bentPosPreimage B f i).toFinset) := by
      ext x
      simp only [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_bentPosPreimage_iff]
      refine ⟨fun hx ↦ ⟨paryBentDual B f x, hW_eq ▸ hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ ?_⟩
      change x ∈ (W : Set V)
      rwa [hW_eq]
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
          (fun i : ZMod 3 ↦ (bentPosPreimage B f i).toFinset) := by
      intro i _ j _ hij
      exact Set.disjoint_toFinset.mpr (disjoint_bentPosPreimage B f hij)
    have hsumC :
        ((charSumInt B (bentPosPreimage B f 0) u +
          charSumInt B (bentPosPreimage B f 1) u +
          charSumInt B (bentPosPreimage B f 2) u : ℤ) : ℂ) =
          ∑ x : W, pRootOfUnityZMod 3 (B u x.1) := by
      have hW_bij :
          (∑ x ∈ (W : Set V).toFinset, pRootOfUnityZMod 3 (B u x)) =
            ∑ x : W, pRootOfUnityZMod 3 (B u x.1) :=
        Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp hx⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Set.mem_toFinset.mpr x.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
      rw [← hW_bij, hunion, Finset.sum_biUnion hdisj]
      have h3 : ∀ g : ZMod 3 → ℂ, (∑ i : ZMod 3, g i) = g 0 + g 1 + g 2 := fun g ↦
        Fin.sum_univ_three g
      rw [h3]
      simp only [sum_pRootOfUnityZMod_eq_charSumInt B (hsym _) u]
      push_cast
      ring
    have hW_sum : (∑ x : W, pRootOfUnityZMod 3 (B u x.1)) =
        ((3 ^ Module.finrank (ZMod 3) W : ℤ) : ℂ) := by
      have hterm : ∀ x : W, pRootOfUnityZMod 3 (B u x.1) = 1 := fun x ↦ by
        rw [hB_refl x.1 u (hu x.1 x.2), pRootOfUnityZMod_zero]
      simp only [hterm, Finset.sum_const, Finset.card_univ, card_eq_pow_finrank (p := 3),
        nsmul_eq_mul, mul_one]
      norm_cast
    exact Int.cast_injective (hsumC.trans hW_sum)
  · simp only [hu, ↓reduceIte]
    classical
    have hsym (i : ZMod 3) : ∀ x ∈ bentPosPreimage B f i, -x ∈ bentPosPreimage B f i := by
      intro x hx
      rw [← Set.mem_neg, neg_bentPosPreimage_eq_of_even (by decide) hf heven i]
      exact hx
    have hunion :
        (W : Set V).toFinset =
          Finset.univ.biUnion (fun i : ZMod 3 ↦ (bentPosPreimage B f i).toFinset) := by
      ext x
      simp only [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_bentPosPreimage_iff]
      refine ⟨fun hx ↦ ⟨paryBentDual B f x, hW_eq ▸ hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ ?_⟩
      change x ∈ (W : Set V)
      rwa [hW_eq]
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
          (fun i : ZMod 3 ↦ (bentPosPreimage B f i).toFinset) := by
      intro i _ j _ hij
      exact Set.disjoint_toFinset.mpr (disjoint_bentPosPreimage B f hij)
    have hsumC :
        ((charSumInt B (bentPosPreimage B f 0) u +
          charSumInt B (bentPosPreimage B f 1) u +
          charSumInt B (bentPosPreimage B f 2) u : ℤ) : ℂ) =
          ∑ x : W, pRootOfUnityZMod 3 (B u x.1) := by
      have hW_bij :
          (∑ x ∈ (W : Set V).toFinset, pRootOfUnityZMod 3 (B u x)) =
            ∑ x : W, pRootOfUnityZMod 3 (B u x.1) :=
        Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp hx⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Set.mem_toFinset.mpr x.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
      rw [← hW_bij, hunion, Finset.sum_biUnion hdisj]
      have h3 : ∀ g : ZMod 3 → ℂ, (∑ i : ZMod 3, g i) = g 0 + g 1 + g 2 := fun g ↦
        Fin.sum_univ_three g
      rw [h3]
      simp only [sum_pRootOfUnityZMod_eq_charSumInt B (hsym _) u]
      push_cast
      ring
    have hW_sum : (∑ x : W, pRootOfUnityZMod 3 (B u x.1)) = 0 := (fact_bal hB_refl W hu).2
    exact Int.cast_injective (hsumC.trans (hW_sum.trans Int.cast_zero.symm))

/-- Sum of integer character sums across $D_0(f), D_1(f), D_2(f)$ when $B_-(f) = W$ is a
subspace of dimension $r$: equals $3^r$ if $u \in W^\perp$ and $0$ otherwise. -/
lemma sum_charSumInt_bentNegPreimage_eq {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_refl : B.IsRefl) {f : V → ZMod 3} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) (u : V) [Decidable (u ∈ B.orthogonal W)] :
    charSumInt B (bentNegPreimage B f 0) u +
      charSumInt B (bentNegPreimage B f 1) u +
      charSumInt B (bentNegPreimage B f 2) u =
      if u ∈ B.orthogonal W then (3 ^ Module.finrank (ZMod 3) W : ℤ) else 0 := by
  by_cases hu : u ∈ B.orthogonal W
  · simp only [hu, ↓reduceIte]
    classical
    have hsym (i : ZMod 3) : ∀ x ∈ bentNegPreimage B f i, -x ∈ bentNegPreimage B f i := by
      intro x hx
      rw [← Set.mem_neg, neg_bentNegPreimage_eq_of_even (by decide) hf heven i]
      exact hx
    have hunion :
        (W : Set V).toFinset =
          Finset.univ.biUnion (fun i : ZMod 3 ↦ (bentNegPreimage B f i).toFinset) := by
      ext x
      simp only [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_bentNegPreimage_iff]
      refine ⟨fun hx ↦ ⟨paryBentDual B f x, hW_eq ▸ hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ ?_⟩
      change x ∈ (W : Set V)
      rwa [hW_eq]
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
          (fun i : ZMod 3 ↦ (bentNegPreimage B f i).toFinset) := by
      intro i _ j _ hij
      exact Set.disjoint_toFinset.mpr (disjoint_bentNegPreimage B f hij)
    have hsumD :
        ((charSumInt B (bentNegPreimage B f 0) u +
          charSumInt B (bentNegPreimage B f 1) u +
          charSumInt B (bentNegPreimage B f 2) u : ℤ) : ℂ) =
          ∑ x : W, pRootOfUnityZMod 3 (B u x.1) := by
      have hW_bij :
          (∑ x ∈ (W : Set V).toFinset, pRootOfUnityZMod 3 (B u x)) =
            ∑ x : W, pRootOfUnityZMod 3 (B u x.1) :=
        Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp hx⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Set.mem_toFinset.mpr x.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
      rw [← hW_bij, hunion, Finset.sum_biUnion hdisj]
      have h3 : ∀ g : ZMod 3 → ℂ, (∑ i : ZMod 3, g i) = g 0 + g 1 + g 2 := fun g ↦
        Fin.sum_univ_three g
      rw [h3]
      simp only [sum_pRootOfUnityZMod_eq_charSumInt B (hsym _) u]
      push_cast
      ring
    have hW_sum : (∑ x : W, pRootOfUnityZMod 3 (B u x.1)) =
        ((3 ^ Module.finrank (ZMod 3) W : ℤ) : ℂ) := by
      have hterm : ∀ x : W, pRootOfUnityZMod 3 (B u x.1) = 1 := fun x ↦ by
        rw [hB_refl x.1 u (hu x.1 x.2), pRootOfUnityZMod_zero]
      simp only [hterm, Finset.sum_const, Finset.card_univ, card_eq_pow_finrank (p := 3),
        nsmul_eq_mul, mul_one]
      norm_cast
    exact Int.cast_injective (hsumD.trans hW_sum)
  · simp only [hu, ↓reduceIte]
    classical
    have hsym (i : ZMod 3) : ∀ x ∈ bentNegPreimage B f i, -x ∈ bentNegPreimage B f i := by
      intro x hx
      rw [← Set.mem_neg, neg_bentNegPreimage_eq_of_even (by decide) hf heven i]
      exact hx
    have hunion :
        (W : Set V).toFinset =
          Finset.univ.biUnion (fun i : ZMod 3 ↦ (bentNegPreimage B f i).toFinset) := by
      ext x
      simp only [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_bentNegPreimage_iff]
      refine ⟨fun hx ↦ ⟨paryBentDual B f x, hW_eq ▸ hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ ?_⟩
      change x ∈ (W : Set V)
      rwa [hW_eq]
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
          (fun i : ZMod 3 ↦ (bentNegPreimage B f i).toFinset) := by
      intro i _ j _ hij
      exact Set.disjoint_toFinset.mpr (disjoint_bentNegPreimage B f hij)
    have hsumD :
        ((charSumInt B (bentNegPreimage B f 0) u +
          charSumInt B (bentNegPreimage B f 1) u +
          charSumInt B (bentNegPreimage B f 2) u : ℤ) : ℂ) =
          ∑ x : W, pRootOfUnityZMod 3 (B u x.1) := by
      have hW_bij :
          (∑ x ∈ (W : Set V).toFinset, pRootOfUnityZMod 3 (B u x)) =
            ∑ x : W, pRootOfUnityZMod 3 (B u x.1) :=
        Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp hx⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Set.mem_toFinset.mpr x.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
      rw [← hW_bij, hunion, Finset.sum_biUnion hdisj]
      have h3 : ∀ g : ZMod 3 → ℂ, (∑ i : ZMod 3, g i) = g 0 + g 1 + g 2 := fun g ↦
        Fin.sum_univ_three g
      rw [h3]
      simp only [sum_pRootOfUnityZMod_eq_charSumInt B (hsym _) u]
      push_cast
      ring
    have hW_sum : (∑ x : W, pRootOfUnityZMod 3 (B u x.1)) = 0 := (fact_bal hB_refl W hu).2
    exact Int.cast_injective (hsumD.trans (hW_sum.trans Int.cast_zero.symm))


/-- A linear code `C : LinearCode F ι` is a `t`-weight code if exactly `t` positive integer
Hamming weights `w ≠ 0` occur in `C` with nonzero multiplicity `Set.weightDistribution C w ≠ 0`. -/
def IsTWeightCode {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (t : ℕ) : Prop :=
  ({w : ℕ | w ≠ 0 ∧ Set.weightDistribution (C : Set (ι → F)) w ≠ 0}).ncard = t

/-- Definitional unfolding of `IsTWeightCode`. -/
lemma isTWeightCode_def {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (t : ℕ) :
    IsTWeightCode C t =
      (({w : ℕ | w ≠ 0 ∧ Set.weightDistribution (C : Set (ι → F)) w ≠ 0}).ncard = t) :=
  rfl

/-- Characterization of `IsTWeightCode`. -/
@[simp, grind =]
lemma isTWeightCode_iff {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {t : ℕ} :
    IsTWeightCode C t ↔
      ({w : ℕ | w ≠ 0 ∧ Set.weightDistribution (C : Set (ι → F)) w ≠ 0}).ncard = t :=
  Iff.rfl

/-- Three-weight and minimum-distance criterion from an explicit weight distribution: if
`0 < w₁ < w₂ < w₃` have positive multiplicities in a finite linear code `C` and all other nonzero
weights have multiplicity `0`, then `C` is a `3`-weight code with minimum Hamming distance `w₁`. -/
theorem isTWeightCode_three_and_minDist_of_weightDistribution {F ι : Type*} [Ring F] [Finite F]
    [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) {w₁ w₂ w₃ : ℕ}
    (hw₀ : 0 < w₁) (hw₁₂ : w₁ < w₂) (hw₂₃ : w₂ < w₃)
    (he₁ : Set.weightDistribution (C : Set (ι → F)) w₁ ≠ 0)
    (he₂ : Set.weightDistribution (C : Set (ι → F)) w₂ ≠ 0)
    (he₃ : Set.weightDistribution (C : Set (ι → F)) w₃ ≠ 0)
    (hother : ∀ w : ℕ, w ≠ 0 → w ≠ w₁ → w ≠ w₂ → w ≠ w₃ →
      Set.weightDistribution (C : Set (ι → F)) w = 0) :
    IsTWeightCode C 3 ∧ Set.hammingMinDist (C : Set (ι → F)) = w₁ := by
  have hfin : (C : Set (ι → F)).Finite := Set.toFinite _
  have hset :
      {w : ℕ | w ≠ 0 ∧ Set.weightDistribution (C : Set (ι → F)) w ≠ 0} = {w₁, w₂, w₃} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw0, hwe⟩
      by_contra hall
      push Not at hall
      exact hwe (hother w hw0 hall.1 hall.2.1 hall.2.2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, he₁⟩
      · exact ⟨by omega, he₂⟩
      · exact ⟨by omega, he₃⟩
  have hncard : ({w₁, w₂, w₃} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp; omega),
      Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_singleton]
  refine ⟨by rw [isTWeightCode_iff, hset, hncard], ?_⟩
  obtain ⟨c₁, hc₁C, hc₁wt⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp he₁
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    subst h0
    rw [hammingNorm_zero] at hc₁wt
    omega
  have hC_ne : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have : c₁ ∈ C.toAddSubgroup := hc₁C
    rw [hbot, AddSubgroup.mem_bot] at this
    exact hc₁0 this
  apply le_antisymm
  · rw [← hc₁wt, ← Submodule.coe_toAddSubgroup]
    exact (Set.le_hammingMinDist_iff_hammingNorm hC_ne).mp le_rfl c₁ hc₁C hc₁0
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne]
    intro c hc hc0
    have hwt0 : hammingNorm c ≠ 0 := hammingNorm_ne_zero_iff.mpr hc0
    have hdist_ne : Set.weightDistribution (C : Set (ι → F)) (hammingNorm c) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff hfin).mpr ⟨c, hc, rfl⟩
    have hmem : hammingNorm c ∈ ({w₁, w₂, w₃} : Set ℕ) := by
      rw [← hset]
      exact ⟨hwt0, hdist_ne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> omega

/-- Two-weight and minimum-distance criterion from an explicit weight distribution: if `0 < w₁ < w₂`
have positive multiplicities in a finite linear code `C` and all other nonzero weights have
multiplicity `0`, then `C` is a `2`-weight code with minimum Hamming distance `w₁`. -/
theorem isTWeightCode_two_and_minDist_of_weightDistribution {F ι : Type*} [Ring F] [Finite F]
    [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) {w₁ w₂ : ℕ}
    (hw₀ : 0 < w₁) (hw₁₂ : w₁ < w₂)
    (he₁ : Set.weightDistribution (C : Set (ι → F)) w₁ ≠ 0)
    (he₂ : Set.weightDistribution (C : Set (ι → F)) w₂ ≠ 0)
    (hother : ∀ w : ℕ, w ≠ 0 → w ≠ w₁ → w ≠ w₂ →
      Set.weightDistribution (C : Set (ι → F)) w = 0) :
    IsTWeightCode C 2 ∧ Set.hammingMinDist (C : Set (ι → F)) = w₁ := by
  have hfin : (C : Set (ι → F)).Finite := Set.toFinite _
  have hset :
      {w : ℕ | w ≠ 0 ∧ Set.weightDistribution (C : Set (ι → F)) w ≠ 0} = {w₁, w₂} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw0, hwe⟩
      by_contra hall
      push Not at hall
      exact hwe (hother w hw0 hall.1 hall.2)
    · rintro (rfl | rfl)
      · exact ⟨by omega, he₁⟩
      · exact ⟨by omega, he₂⟩
  have hncard : ({w₁, w₂} : Set ℕ).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_singleton]
  refine ⟨by rw [isTWeightCode_iff, hset, hncard], ?_⟩
  obtain ⟨c₁, hc₁C, hc₁wt⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp he₁
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    subst h0
    rw [hammingNorm_zero] at hc₁wt
    omega
  have hC_ne : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have : c₁ ∈ C.toAddSubgroup := hc₁C
    rw [hbot, AddSubgroup.mem_bot] at this
    exact hc₁0 this
  apply le_antisymm
  · rw [← hc₁wt, ← Submodule.coe_toAddSubgroup]
    exact (Set.le_hammingMinDist_iff_hammingNorm hC_ne).mp le_rfl c₁ hc₁C hc₁0
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne]
    intro c hc hc0
    have hwt0 : hammingNorm c ≠ 0 := hammingNorm_ne_zero_iff.mpr hc0
    have hdist_ne : Set.weightDistribution (C : Set (ι → F)) (hammingNorm c) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff hfin).mpr ⟨c, hc, rfl⟩
    have hmem : hammingNorm c ∈ ({w₁, w₂} : Set ℕ) := by
      rw [← hset]
      exact ⟨hwt0, hdist_ne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> omega

end TernaryCharacterWeights

end Papers.arxiv_2201_07113
