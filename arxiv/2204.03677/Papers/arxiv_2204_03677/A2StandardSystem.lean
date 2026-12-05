module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.A2StandardDefs
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import all Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import Papers.arxiv_2204_03677.RatListHelpers
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases

/-!
# Standard $A_2$ Limit System in $\mathbb{C}^3$ ($m = 0$)

Formalizes, under standard Lean axioms, Proposition 7.2 of Feigin and Vrabec on the standard
three-variable $A_2$ realization $A_2 = \{e_i - e_j : 1 \le i \neq j \le 3\} \subset \mathbb{C}^3$
of the $m = 0$ dual difference operator $\widetilde{D}_0$ (`satisfiesSingularityCond_a2StdCoeff`,
`satisfiesResidueCondAt_a2StdCoeff`, `satisfiesOffAxiomatics_a2StdCoeff`,
`sum_a2StdCoeff_eq_24`, `a2StdTildeD0_eq_add_twentyfour`, `hasEntireApplication_a2StdTildeD0`, and
`applyEntire_a2StdTildeD0_mem_a2StdQuasiInvariantSubring`).

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 7 (, lines 1282–1301):

* Equation `(7.2)` (, lines 1289–1297):
  `sum_a2StdCoeff_eq_24`, `a2StdTildeD0_eq_add_twentyfour`.
* Proposition 7.2 (lines 1285–1299): `satisfiesSingularityCond_a2StdCoeff`,
  `satisfiesResidueCondAt_a2StdCoeff`, `satisfiesOffAxiomatics_a2StdCoeff`,
  `hasEntireApplication_a2StdTildeD0`, `applyEntire_a2StdTildeD0_mem_a2StdQuasiInvariantSubring`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Singularity, Residue Cancellation, Off-Axiomatics, and Sum `24` -/

section TildeD0OperatorProps

private noncomputable def posRootPair (x : (Fin 3 → ℂ) × ℚ × ℚ) : (Fin 3 → ℂ) × ℚ × ℚ := by
  classical exact if x.1 ∈ a2StdPosRoots then x else (-x.1, -x.2.1, -x.2.2)

private lemma posRootPair_pos {α : Fin 3 → ℂ} (hα : α ∈ a2StdPosRoots) (a b : ℚ) :
    posRootPair (α, a, b) = (α, a, b) := by
  classical simp [posRootPair, hα]

private lemma posRootPair_neg {α : Fin 3 → ℂ} (hα : α ∈ a2StdPosRoots) (a b : ℚ) :
    posRootPair (-α, a, b) = (α, -a, -b) := by
  classical simp [posRootPair, neg_notMem_a2StdPosRoots hα]

private lemma posRootPair_neg_sub {i j : Fin 3} (h : stdBasis3 i - stdBasis3 j ∈ a2StdPosRoots)
    (a b : ℚ) :
    posRootPair (stdBasis3 j - stdBasis3 i, a, b) = (stdBasis3 i - stdBasis3 j, -a, -b) := by
  rw [show stdBasis3 j - stdBasis3 i = -(stdBasis3 i - stdBasis3 j) by abel]
  exact posRootPair_neg h a b

private lemma ratListProd_map_posRootPair (L : List ((Fin 3 → ℂ) × ℚ × ℚ)) :
    ratListProd (L.map posRootPair) = ratListProd L := by
  induction L with
  | nil => simp [ratListProd_def]
  | cons x tl ih =>
    simp only [ratListProd_def, List.map_cons, List.prod_cons]
    rw [← ratListProd_def, ← ratListProd_def, ih]; congr 1
    classical
    dsimp only [posRootPair]
    split_ifs with hp
    · rfl
    · dsimp only
      have h := ratLinFactor_neg_rat_n (-x.1) x.2.1 x.2.2
      simp only [neg_neg, bilinPair_neg_left, bilinPair_neg_right] at h ⊢
      exact h.symm

private lemma pairs_filter_eq (τ : Fin 3 → ℂ) (c : ℂ) (T : Finset (Fin 3 × Fin 3))
    (hT : ∀ i j : Fin 3, (i, j) ∈ T ↔ i ≠ j ∧ τ i - τ j = c) :
    (by
      classical
      exact Finset.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = c)
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2)) = T := by
  classical
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bilinPair_sub_right,
    bilinPair_stdBasis3_right]
  exact (hT i j).symm

private lemma a2StdCoeff_S1_pair {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS1)
    {p₁ p₂ : Fin 3 × Fin 3} (hne : p₁ ≠ p₂)
    (hT : ∀ i j : Fin 3, (i, j) ∈ ({p₁, p₂} : Finset (Fin 3 × Fin 3)) ↔ i ≠ j ∧ τ i - τ j = 3) :
    a2StdCoeff τ = ratListProd [(stdBasis3 p₁.1 - stdBasis3 p₁.2, -1 / 2, 1),
      (stdBasis3 p₂.1 - stdBasis3 p₂.2, -1 / 2, 1)] := by
  classical
  rw [a2StdCoeff_of_mem_a2StdS1 hτ]; dsimp only
  rw [pairs_filter_eq τ 3 {p₁, p₂} hT, Finset.prod_pair hne]
  simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, bilinPair_stdBasis3_sub_self (hT p₁.1 p₁.2 |>.mp (by simp)).1,
    bilinPair_stdBasis3_sub_self (hT p₂.1 p₂.2 |>.mp (by simp)).1]
  norm_num

private lemma a2StdCoeff_300 :
    a2StdCoeff ![3, 0, 0] =
      ratListProd [(stdBasis3 0 - stdBasis3 1, -1 / 2, 1),
        (stdBasis3 0 - stdBasis3 2, -1 / 2, 1)] :=
  a2StdCoeff_S1_pair (τ := ![3, 0, 0]) (by rw [a2StdS1_def]; simp) (p₁ := (0, 1)) (p₂ := (0, 2))
    (by decide) (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num)

private lemma a2StdCoeff_22m1 :
    a2StdCoeff ![2, 2, -1] =
      ratListProd [(stdBasis3 0 - stdBasis3 2, -1 / 2, 1),
        (stdBasis3 1 - stdBasis3 2, -1 / 2, 1)] :=
  a2StdCoeff_S1_pair (τ := ![2, 2, -1]) (by rw [a2StdS1_def]; simp) (p₁ := (0, 2)) (p₂ := (1, 2))
    (by decide) (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num)

private lemma a2StdCoeff_210 :
    a2StdCoeff ![2, 1, 0] = algebraMap ℂ (RatFuncn 3) 3 *
      ratListProd [(stdBasis3 0 - stdBasis3 1, 1 / 2, 1),
        (stdBasis3 1 - stdBasis3 2, 1 / 2, 1), (stdBasis3 0 - stdBasis3 2, 0, 1)] := by
  classical
  rw [a2StdCoeff_of_mem_a2StdS2 (by rw [a2StdS2_def]; simp)]; dsimp only
  rw [pairs_filter_eq ![2, 1, 0] 1 {(0, 1), (1, 2)} (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp <;> norm_num),
    pairs_filter_eq ![2, 1, 0] 2 {(0, 2)} (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp <;> norm_num),
    Finset.prod_pair (by decide), Finset.prod_singleton]
  simp only [ratListProd_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bilinPair_stdBasis3_sub_self (by decide : (0 : Fin 3) ≠ 1),
    bilinPair_stdBasis3_sub_self (by decide : (1 : Fin 3) ≠ 2),
    bilinPair_stdBasis3_sub_self (by decide : (0 : Fin 3) ≠ 2)]
  norm_num; ring

private lemma a2StdCoeff_perm3Equiv_eq (σ : Equiv.Perm (Fin 3)) (τ₀ τ₁ : Fin 3 → ℂ)
    {κ : ℂ} {L L' : List ((Fin 3 → ℂ) × ℚ × ℚ)}
    (h : a2StdCoeff τ₀ = algebraMap ℂ (RatFuncn 3) κ * ratListProd L)
    (hL : (L.map fun x ↦ (perm3Equiv σ x.1, x.2)).map posRootPair = L')
    (hτ : perm3Equiv σ τ₀ = τ₁ := by ext k; fin_cases k <;> simp [Equiv.swap_apply_def]) :
    a2StdCoeff τ₁ = algebraMap ℂ (RatFuncn 3) κ * ratListProd L' := by
  have h1 := congrArg (ratMapLinearEquiv (perm3Equiv σ)) h
  rw [ratMapLinearEquiv_perm3Equiv_a2StdCoeff, hτ, map_mul, AlgEquiv.commutes,
    ratMapLinearEquiv_ratListProd (bilinPair_perm3Equiv σ), ← ratListProd_map_posRootPair,
    hL] at h1
  exact h1

private lemma mem_pos_01 : stdBasis3 0 - stdBasis3 1 ∈ a2StdPosRoots :=
  mem_a2StdPosRoots.mpr (Or.inl rfl)

private lemma mem_pos_02 : stdBasis3 0 - stdBasis3 2 ∈ a2StdPosRoots :=
  mem_a2StdPosRoots.mpr (Or.inr (Or.inl rfl))

private lemma mem_pos_12 : stdBasis3 1 - stdBasis3 2 ∈ a2StdPosRoots :=
  mem_a2StdPosRoots.mpr (Or.inr (Or.inr rfl))

private lemma mem_red_01 : stdBasis3 0 - stdBasis3 1 ∈ a2StdConfig.reducedPosRoots := by
  rw [a2StdConfig_reducedPosRoots]; exact mem_pos_01

private lemma ratListProd_swap2 {α₁ α₂ : Fin 3 → ℂ} {a₁ b₁ a₂ b₂ : ℚ}
    (L : List ((Fin 3 → ℂ) × ℚ × ℚ)) :
    ratListProd ((α₁, a₁, b₁) :: (α₂, a₂, b₂) :: L) =
      ratListProd ((α₂, a₂, b₂) :: (α₁, a₁, b₁) :: L) := by
  simp only [ratListProd_def, List.map_cons, List.prod_cons]; ring

private lemma a2StdCoeff_030_list :
    a2StdCoeff ![0, 3, 0] = algebraMap ℂ (RatFuncn 3) 1 *
      ratListProd [(stdBasis3 0 - stdBasis3 1, 1 / 2, -1),
        (stdBasis3 1 - stdBasis3 2, -1 / 2, 1)] :=
  a2StdCoeff_perm3Equiv_eq (Equiv.swap 0 1) ![3, 0, 0] ![0, 3, 0]
    (by rw [map_one, one_mul]; exact a2StdCoeff_300)
    (by simp only [Fin.isValue, List.map_cons, List.map_nil, map_sub, perm3Equiv_stdBasis3,
          Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [posRootPair_neg_sub mem_pos_01, posRootPair_pos mem_pos_12]; norm_num)

private lemma a2StdCoeff_m122_list :
    a2StdCoeff ![-1, 2, 2] = algebraMap ℂ (RatFuncn 3) 1 *
      ratListProd [(stdBasis3 0 - stdBasis3 1, 1 / 2, -1),
        (stdBasis3 0 - stdBasis3 2, 1 / 2, -1)] := by
  rw [ratListProd_swap2]
  exact a2StdCoeff_perm3Equiv_eq (Equiv.swap 0 2) ![2, 2, -1] ![-1, 2, 2]
    (by rw [map_one, one_mul]; exact a2StdCoeff_22m1)
    (by simp only [Fin.isValue, List.map_cons, List.map_nil, map_sub, perm3Equiv_stdBasis3,
          Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [posRootPair_neg_sub mem_pos_02, posRootPair_neg_sub mem_pos_01]; norm_num)

private lemma a2StdCoeff_102_list :
    a2StdCoeff ![1, 0, 2] = algebraMap ℂ (RatFuncn 3) 3 *
      ratListProd [(stdBasis3 0 - stdBasis3 1, 1 / 2, 1),
        (stdBasis3 0 - stdBasis3 2, -1 / 2, -1), (stdBasis3 1 - stdBasis3 2, 0, -1)] := by
  rw [ratListProd_swap2]
  exact a2StdCoeff_perm3Equiv_eq (Equiv.swap 1 2 * Equiv.swap 0 1) ![2, 1, 0] ![1, 0, 2]
    a2StdCoeff_210
    (by simp only [Fin.isValue, List.map_cons, List.map_nil, map_sub, perm3Equiv_stdBasis3,
          Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [posRootPair_neg_sub mem_pos_02, posRootPair_pos mem_pos_01,
          posRootPair_neg_sub mem_pos_12]; norm_num)

private lemma a2StdCoeff_2m12_list :
    a2StdCoeff ![2, -1, 2] = algebraMap ℂ (RatFuncn 3) 1 *
      ratListProd [(stdBasis3 0 - stdBasis3 1, -1 / 2, 1),
        (stdBasis3 1 - stdBasis3 2, 1 / 2, -1)] :=
  a2StdCoeff_perm3Equiv_eq (Equiv.swap 1 2) ![2, 2, -1] ![2, -1, 2]
    (by rw [map_one, one_mul]; exact a2StdCoeff_22m1)
    (by simp only [Fin.isValue, List.map_cons, List.map_nil, map_sub, perm3Equiv_stdBasis3,
          Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [posRootPair_pos mem_pos_01, posRootPair_neg_sub mem_pos_12]; norm_num)

private lemma a2StdCoeff_201_list :
    a2StdCoeff ![2, 0, 1] = algebraMap ℂ (RatFuncn 3) 3 *
      ratListProd [(stdBasis3 0 - stdBasis3 2, 1 / 2, 1),
        (stdBasis3 1 - stdBasis3 2, -1 / 2, -1), (stdBasis3 0 - stdBasis3 1, 0, 1)] :=
  a2StdCoeff_perm3Equiv_eq (Equiv.swap 1 2) ![2, 1, 0] ![2, 0, 1] a2StdCoeff_210
    (by simp only [Fin.isValue, List.map_cons, List.map_nil, map_sub, perm3Equiv_stdBasis3,
          Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [posRootPair_pos mem_pos_02, posRootPair_neg_sub mem_pos_12,
          posRootPair_pos mem_pos_01]; norm_num)

private lemma a2StdCoeff_120_list :
    a2StdCoeff ![1, 2, 0] = algebraMap ℂ (RatFuncn 3) 3 *
      ratListProd [(stdBasis3 0 - stdBasis3 1, -1 / 2, -1),
        (stdBasis3 0 - stdBasis3 2, 1 / 2, 1), (stdBasis3 1 - stdBasis3 2, 0, 1)] :=
  a2StdCoeff_perm3Equiv_eq (Equiv.swap 0 1) ![2, 1, 0] ![1, 2, 0] a2StdCoeff_210
    (by simp only [Fin.isValue, List.map_cons, List.map_nil, map_sub, perm3Equiv_stdBasis3,
          Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [posRootPair_neg_sub mem_pos_01, posRootPair_pos mem_pos_02,
          posRootPair_pos mem_pos_12]; norm_num)

private lemma a2StdCoeff_012_list :
    a2StdCoeff ![0, 1, 2] = algebraMap ℂ (RatFuncn 3) 3 *
      ratListProd [(stdBasis3 1 - stdBasis3 2, -1 / 2, -1),
        (stdBasis3 0 - stdBasis3 1, -1 / 2, -1), (stdBasis3 0 - stdBasis3 2, 0, -1)] :=
  a2StdCoeff_perm3Equiv_eq (Equiv.swap 0 2) ![2, 1, 0] ![0, 1, 2] a2StdCoeff_210
    (by simp only [Fin.isValue, List.map_cons, List.map_nil, map_sub, perm3Equiv_stdBasis3,
          Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [posRootPair_neg_sub mem_pos_12, posRootPair_neg_sub mem_pos_01,
          posRootPair_neg_sub mem_pos_02]; norm_num)

private lemma partnerShift_stdBasis3_sub {i j : Fin 3} (hij : i ≠ j) (τ : Fin 3 → ℂ) (c : ℂ) :
    partnerShift (stdBasis3 i - stdBasis3 j) τ c =
      τ - (τ i - τ j + 2 * c) • (stdBasis3 i - stdBasis3 j) := by
  rw [partnerShift_def, orthoReflect_def, coroot_def, bilinPair_stdBasis3_sub_self hij,
    bilinPair_smul_right, bilinPair_sub_right, bilinPair_stdBasis3_right, bilinPair_stdBasis3_right,
    show (2 : ℂ) / 2 = 1 by norm_num, one_mul, sub_sub, ← add_smul]

private lemma partnerShift_ne_zero_a2Std {α τ : Fin 3 → ℂ} {c : ℂ}
    (hα : α ∈ a2StdConfig.reducedPosRoots) (hτ : τ ∈ a2StdS) :
    partnerShift α τ c ≠ 0 := by
  intro h0
  rw [a2StdConfig_reducedPosRoots] at hα
  obtain ⟨i, j, hij, rfl⟩ := mem_a2StdPosRoots_iff_lt.mp hα
  have hsum_α : (stdBasis3 i - stdBasis3 j) 0 + (stdBasis3 i - stdBasis3 j) 1 +
      (stdBasis3 i - stdBasis3 j) 2 = 0 := by fin_cases i <;> fin_cases j <;> simp_all
  simp only [Pi.sub_apply] at hsum_α
  rw [partnerShift_stdBasis3_sub (ne_of_lt hij)] at h0
  have hs := congrArg (fun u : Fin 3 → ℂ ↦ u 0 + u 1 + u 2) h0
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
  have hzero : (3 : ℂ) = 0 := by
    linear_combination -(coordSum_eq_three_of_mem_a2StdS hτ) + hs +
      (τ i - τ j + 2 * c) * hsum_α
  exact three_ne_zero hzero

private lemma singularitySet_a2Std_case {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS) {p : (Fin 3 → ℂ) × ℂ}
    (hp : p ∈ singularitySet a2StdConfig a2StdS a2StdConfig.axiomShifts τ) :
    ∃ i j : Fin 3, i < j ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      p = (stdBasis3 i - stdBasis3 j, s - (τ i - τ j) / 2) ∧
      τ - (2 * s) • (stdBasis3 i - stdBasis3 j) ∈ a2StdS := by
  rw [mem_singularitySet, inSingularitySet_iff, a2StdConfig_reducedPosRoots] at hp
  obtain ⟨hα, hlam, hs⟩ := hp
  have hlamS := hlam.resolve_left (partnerShift_ne_zero_a2Std
    (by rwa [a2StdConfig_reducedPosRoots]) hτ)
  obtain ⟨i, j, hij, hα_eq⟩ := mem_a2StdPosRoots_iff_lt.mp hα
  rw [hα_eq] at hlamS hs
  rw [a2StdConfig_axiomShifts (mem_a2StdPosRoots_iff_lt.mpr ⟨i, j, hij, rfl⟩)] at hs
  obtain ⟨t, ht, htc⟩ := hs
  rw [Finset.mem_singleton] at ht; subst ht
  rw [bilinPair_coroot_two_smul, bilinPair_stdBasis3_sub_self (ne_of_lt hij),
    bilinPair_sub_right, bilinPair_stdBasis3_right, bilinPair_stdBasis3_right] at htc
  have hs_ex : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ p.2 = s - (τ i - τ j) / 2 := by
    rcases htc with h1 | h1
    · exact ⟨1, Or.inl rfl, by linear_combination h1⟩
    · exact ⟨-1, Or.inr rfl, by linear_combination h1⟩
  obtain ⟨s, hs1, hc⟩ := hs_ex
  refine ⟨i, j, hij, s, hs1, Prod.ext hα_eq hc, ?_⟩
  rw [hc, partnerShift_stdBasis3_sub (ne_of_lt hij)] at hlamS
  rwa [show τ i - τ j + 2 * (s - (τ i - τ j) / 2) = 2 * s by ring] at hlamS

private lemma singularitySet_a2Std_mk1 {i j : Fin 3} (hij : i < j) {τ : Fin 3 → ℂ}
    (μ : Fin 3 → ℂ) {c : ℂ} (hc : 1 - (τ i - τ j) / 2 = c := by norm_num)
    (heq : ∀ k : Fin 3, τ k - 2 * (stdBasis3 i k - stdBasis3 j k) = μ k := by
      intro k; fin_cases k <;> simp <;> norm_num)
    (hμ : μ ∈ a2StdS := by rw [a2StdS_def]; simp [a2StdS1_def, a2StdS2_def]) :
    (stdBasis3 i - stdBasis3 j, c) ∈
      singularitySet a2StdConfig a2StdS a2StdConfig.axiomShifts τ := by
  subst hc
  have hα : stdBasis3 i - stdBasis3 j ∈ a2StdPosRoots :=
    mem_a2StdPosRoots_iff_lt.mpr ⟨i, j, hij, rfl⟩
  rw [mem_singularitySet, inSingularitySet_iff, a2StdConfig_reducedPosRoots,
    a2StdConfig_axiomShifts hα]
  refine ⟨hα, Or.inr ?_, ⟨1, Finset.mem_singleton_self 1, ?_⟩⟩
  · rw [partnerShift_stdBasis3_sub (ne_of_lt hij),
      show τ i - τ j + 2 * (1 - (τ i - τ j) / 2) = 2 by ring]
    have hsub : τ - (2 : ℂ) • (stdBasis3 i - stdBasis3 j) = μ := by
      ext k; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using heq k
    rwa [hsub]
  · rw [bilinPair_coroot_two_smul, bilinPair_stdBasis3_sub_self (ne_of_lt hij),
      bilinPair_sub_right, bilinPair_stdBasis3_right, bilinPair_stdBasis3_right]
    left; ring

private lemma absurd_re_bound {P : Prop} {μ : Fin 3 → ℂ} (hμ : μ ∈ a2StdS) (k : Fin 3)
    (h : ¬ (-1 ≤ (μ k).re ∧ (μ k).re ≤ 3) := by
      simp; all_goals first | done | norm_num) : P :=
  False.elim (h (re_bounds_of_mem_a2StdS hμ k))

private lemma mem_singularitySet_a2Std_300 (p : (Fin 3 → ℂ) × ℂ) :
    p ∈ singularitySet a2StdConfig a2StdS a2StdConfig.axiomShifts ![3, 0, 0] ↔
      p = (stdBasis3 0 - stdBasis3 1, -1 / 2) ∨
        p = (stdBasis3 0 - stdBasis3 2, -1 / 2) := by
  constructor
  · intro hp
    obtain ⟨i, j, hij, s, hs1, rfl, hlam⟩ := singularitySet_a2Std_case
      (by rw [a2StdS_def, a2StdS1_def]; simp) hp
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals rcases hs1 with rfl | rfl
    · left; norm_num
    · exact absurd_re_bound hlam 0
    · right; norm_num
    · exact absurd_re_bound hlam 0
    · exact absurd_re_bound hlam 1
    · exact absurd_re_bound hlam 2
  · rintro (rfl | rfl)
    · exact singularitySet_a2Std_mk1 (by decide : (0 : Fin 3) < 1) ![1, 2, 0]
    · exact singularitySet_a2Std_mk1 (by decide : (0 : Fin 3) < 2) ![1, 0, 2]

private lemma mem_singularitySet_a2Std_22m1 (p : (Fin 3 → ℂ) × ℂ) :
    p ∈ singularitySet a2StdConfig a2StdS a2StdConfig.axiomShifts ![2, 2, -1] ↔
      p = (stdBasis3 0 - stdBasis3 2, -1 / 2) ∨
        p = (stdBasis3 1 - stdBasis3 2, -1 / 2) := by
  constructor
  · intro hp
    obtain ⟨i, j, hij, s, hs1, rfl, hlam⟩ := singularitySet_a2Std_case
      (by rw [a2StdS_def, a2StdS1_def]; simp) hp
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals rcases hs1 with rfl | rfl
    · exact absurd_re_bound hlam 1
    · exact absurd_re_bound hlam 0
    · left; norm_num
    · exact absurd_re_bound hlam 0
    · right; norm_num
    · exact absurd_re_bound hlam 1
  · rintro (rfl | rfl)
    · exact singularitySet_a2Std_mk1 (by decide : (0 : Fin 3) < 2) ![0, 2, 1]
    · exact singularitySet_a2Std_mk1 (by decide : (1 : Fin 3) < 2) ![2, 0, 1]

private lemma mem_singularitySet_a2Std_210 (p : (Fin 3 → ℂ) × ℂ) :
    p ∈ singularitySet a2StdConfig a2StdS a2StdConfig.axiomShifts ![2, 1, 0] ↔
      p = (stdBasis3 0 - stdBasis3 1, 1 / 2) ∨
        p = (stdBasis3 1 - stdBasis3 2, 1 / 2) ∨
        p = (stdBasis3 0 - stdBasis3 2, 0) := by
  constructor
  · intro hp
    obtain ⟨i, j, hij, s, hs1, rfl, hlam⟩ := singularitySet_a2Std_case
      (by rw [a2StdS_def, a2StdS2_def]; simp) hp
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals rcases hs1 with rfl | rfl
    · left; norm_num
    · exact absurd_re_bound hlam 0
    · right; right; norm_num
    · exact absurd_re_bound hlam 0
    · right; left; norm_num
    · exact absurd_re_bound hlam 2
  · rintro (rfl | rfl | rfl)
    · exact singularitySet_a2Std_mk1 (by decide : (0 : Fin 3) < 1) ![0, 3, 0]
    · exact singularitySet_a2Std_mk1 (by decide : (1 : Fin 3) < 2) ![2, -1, 2]
    · exact singularitySet_a2Std_mk1 (by decide : (0 : Fin 3) < 2) ![0, 1, 2]

private lemma stdBasis3_sub_inj {i₁ j₁ i₂ j₂ : Fin 3} (h1 : i₁ ≠ j₁) (_ : i₂ ≠ j₂)
    (heq : stdBasis3 i₁ - stdBasis3 j₁ = stdBasis3 i₂ - stdBasis3 j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi := congrFun heq i₁
  have hj := congrFun heq j₁
  simp only [Pi.sub_apply, stdBasis3_apply] at hi hj
  have hi2 : i₁ = i₂ := by
    by_contra hne; simp [hne, h1] at hi
    split_ifs at hi <;> norm_num at hi
  have hj2 : j₁ = j₂ := by
    by_contra hne; simp [hne, h1.symm, show j₁ ≠ i₂ from fun h ↦ h1 (hi2.trans h.symm)] at hj
  exact ⟨hi2, hj2⟩

private lemma stdBasis3_sub_ne (i₁ j₁ i₂ j₂ : Fin 3) (h1 : i₁ ≠ j₁ := by decide)
    (h2 : i₂ ≠ j₂ := by decide) (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by decide) :
    stdBasis3 i₁ - stdBasis3 j₁ ≠ stdBasis3 i₂ - stdBasis3 j₂ :=
  fun h ↦ have hij := stdBasis3_sub_inj h1 h2 h
    hne.elim (fun hi ↦ hi hij.1) (fun hj ↦ hj hij.2)

/-- Condition $(D_2)$ (`SatisfiesSingularityCond`) for `a2StdCoeff` under `a2StdConfig`. -/
theorem satisfiesSingularityCond_a2StdCoeff :
    SatisfiesSingularityCond a2StdConfig a2StdS a2StdConfig.axiomShifts a2StdCoeff := by
  have hne01_02 := stdBasis3_sub_ne 0 1 0 2
  have hne02_12 := stdBasis3_sub_ne 0 2 1 2
  have hne01_12 := stdBasis3_sub_ne 0 1 1 2
  have h300 := satisfiesSingularityCondAtN_of_ratFactorList (cfg := a2StdConfig)
    (S := a2StdS) (A := a2StdConfig.axiomShifts) (a := a2StdCoeff) one_ne_zero
    [(stdBasis3 0 - stdBasis3 1, -1 / 2, 1), (stdBasis3 0 - stdBasis3 2, -1 / 2, 1)]
    (by rw [map_one, one_mul]; exact a2StdCoeff_300)
    (by simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots])
    (by simp [hne01_02])
    (fun p ↦ by rw [mem_singularitySet_a2Std_300]; simp)
    (by simp [hne01_02, hne01_02.symm]; norm_num)
  have h22m1 := satisfiesSingularityCondAtN_of_ratFactorList (cfg := a2StdConfig)
    (S := a2StdS) (A := a2StdConfig.axiomShifts) (a := a2StdCoeff) one_ne_zero
    [(stdBasis3 0 - stdBasis3 2, -1 / 2, 1), (stdBasis3 1 - stdBasis3 2, -1 / 2, 1)]
    (by rw [map_one, one_mul]; exact a2StdCoeff_22m1)
    (by simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots])
    (by simp [hne02_12])
    (fun p ↦ by rw [mem_singularitySet_a2Std_22m1]; simp)
    (by simp [hne02_12, hne02_12.symm]; norm_num)
  have h210 := satisfiesSingularityCondAtN_of_ratFactorList (cfg := a2StdConfig)
    (S := a2StdS) (A := a2StdConfig.axiomShifts) (a := a2StdCoeff)
    (by norm_num : (3 : ℂ) ≠ 0)
    [(stdBasis3 0 - stdBasis3 1, 1 / 2, 1), (stdBasis3 1 - stdBasis3 2, 1 / 2, 1),
      (stdBasis3 0 - stdBasis3 2, 0, 1)]
    a2StdCoeff_210
    (by simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots])
    (by simp [hne01_12, hne01_02, hne02_12.symm])
    (fun p ↦ by rw [mem_singularitySet_a2Std_210]; simp)
    (by simp [hne01_12, hne01_12.symm, hne01_02, hne01_02.symm, hne02_12, hne02_12.symm])
  let hpermW {τ₀ : Fin 3 → ℂ} (σ : Equiv.Perm (Fin 3)) {τ : Fin 3 → ℂ}
      (h0 : SatisfiesSingularityCondAtN a2StdConfig a2StdS a2StdConfig.axiomShifts a2StdCoeff τ₀)
      (hτ₀ : τ₀ ∈ a2StdS)
      (h : perm3Equiv σ τ₀ = τ := by ext k; fin_cases k <;> simp [Equiv.swap_apply_def]) :
      SatisfiesSingularityCondAtN a2StdConfig a2StdS a2StdConfig.axiomShifts a2StdCoeff τ :=
    h ▸ satisfiesSingularityCondAtN_weylGroup isWeylInvariantConfig_a2StdConfig
      isWeylInvariantShifts_a2StdS
      (fun _ hw _ hβ ↦ a2StdConfig_axiomShifts_absRoot hw hβ)
      satisfiesSymmetryCond_a2StdCoeff (perm3Equiv_mem_weylGroup_a2StdConfig σ) hτ₀ h0
  have hs1 : ![3, 0, 0] ∈ a2StdS := by rw [a2StdS_def, a2StdS1_def]; simp
  have hs1' : ![2, 2, -1] ∈ a2StdS := by rw [a2StdS_def, a2StdS1_def]; simp
  have hs2 : ![2, 1, 0] ∈ a2StdS := by rw [a2StdS_def, a2StdS2_def]; simp
  have hall : ∀ τ ∈ a2StdS,
      SatisfiesSingularityCondAtN a2StdConfig a2StdS a2StdConfig.axiomShifts a2StdCoeff τ := by
    intro τ hτ
    rcases mem_a2StdS_cases hτ with
      (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h300
    · exact hpermW (Equiv.swap 0 1) h300 hs1
    · exact hpermW (Equiv.swap 0 2) h300 hs1
    · exact h22m1
    · exact hpermW (Equiv.swap 1 2) h22m1 hs1'
    · exact hpermW (Equiv.swap 0 2) h22m1 hs1'
    · exact h210
    · exact hpermW (Equiv.swap 1 2) h210 hs2
    · exact hpermW (Equiv.swap 0 1) h210 hs2
    · exact hpermW (Equiv.swap 0 1 * Equiv.swap 1 2) h210 hs2
    · exact hpermW (Equiv.swap 1 2 * Equiv.swap 0 1) h210 hs2
    · exact hpermW (Equiv.swap 0 2) h210 hs2
  exact ⟨fun τ hτ ↦ ((satisfiesSingularityCondAtN_iff _ _ _ _ _).mp (hall τ hτ)).1,
    fun τ hτ ↦ ((satisfiesSingularityCondAtN_iff _ _ _ _ _).mp (hall τ hτ)).2⟩

private lemma a2Std_res_pair_eval {z : Fin 3 → ℂ}
    (hz : bilinPair (stdBasis3 0 - stdBasis3 1) z =
      ((1 / 2 : ℚ) : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1)) :
    z 0 - z 1 = 1 ∧ z 0 - z 2 = z 1 - z 2 + 1 := by
  rw [bilinPair_stdBasis3_sub_self (by decide : (0 : Fin 3) ≠ 1), bilinPair_sub_left,
    bilinPair_stdBasis3_left, bilinPair_stdBasis3_left] at hz
  push_cast at hz
  have hz' : z 0 - z 1 = 1 := by linear_combination hz
  exact ⟨hz', by linear_combination hz'⟩

private lemma ratFactor_prod_eq (z : Fin 3 → ℂ) (f : (Fin 3 → ℂ) × ℚ × ℚ → ℚ)
    (L : List ((Fin 3 → ℂ) × ℚ × ℚ)) (hL : ∀ x ∈ L, x.1 ∈ a2StdConfig.reducedPosRoots) :
    (L.map fun x ↦ bilinPair x.1 z - (f x : ℂ) * bilinPair x.1 x.1).prod =
      (L.map fun x ↦ bilinPair x.1 z - 2 * (f x : ℂ)).prod := by
  congr 1; refine List.map_congr_left fun x hx ↦ ?_
  have hmem := hL x hx
  rw [a2StdConfig_reducedPosRoots] at hmem
  rw [bilinPair_self_of_mem_a2StdRoots (by rw [a2StdRoots_def]; exact Finset.mem_union_left _ hmem),
    mul_comm _ (2 : ℂ)]

private lemma a2Std_res_pair_of_lists {τ μ : Fin 3 → ℂ} {κ₁ κ₂ : ℂ}
    (T₁ T₂ : List ((Fin 3 → ℂ) × ℚ × ℚ))
    (hτ : a2StdCoeff τ = algebraMap ℂ (RatFuncn 3) κ₁ *
      ratListProd ((stdBasis3 0 - stdBasis3 1, 1 / 2, -1) :: T₁))
    (hμ : a2StdCoeff μ = algebraMap ℂ (RatFuncn 3) κ₂ *
      ratListProd ((stdBasis3 0 - stdBasis3 1, 1 / 2, 1) :: T₂))
    (hvan : ∀ z : Fin 3 → ℂ, z 0 - z 1 = 1 → z 0 - z 2 = z 1 - z 2 + 1 →
      κ₁ * (bilinPair (stdBasis3 0 - stdBasis3 1) z - 2 * ((-1 : ℚ) : ℂ)) *
        ((T₁.map fun x ↦ bilinPair x.1 z - 2 * (x.2.2 : ℂ)).prod *
          (T₂.map fun x ↦ bilinPair x.1 z - 2 * (x.2.1 : ℂ)).prod) +
      κ₂ * (bilinPair (stdBasis3 0 - stdBasis3 1) z - 2 * ((1 : ℚ) : ℂ)) *
        ((T₂.map fun x ↦ bilinPair x.1 z - 2 * (x.2.2 : ℂ)).prod *
          (T₁.map fun x ↦ bilinPair x.1 z - 2 * (x.2.1 : ℂ)).prod) = 0)
    (hne₁ : ∀ x ∈ T₁, x.1 = stdBasis3 0 - stdBasis3 1 → x.2.1 ≠ 1 / 2 := by
      simp [stdBasis3_sub_ne 1 2 0 1, stdBasis3_sub_ne 0 2 0 1])
    (hne₂ : ∀ x ∈ T₂, x.1 = stdBasis3 0 - stdBasis3 1 → x.2.1 ≠ 1 / 2 := by
      simp [stdBasis3_sub_ne 1 2 0 1, stdBasis3_sub_ne 0 2 0 1])
    (hred₁ : ∀ x ∈ T₁, x.1 ∈ a2StdConfig.reducedPosRoots := by
      simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots])
    (hred₂ : ∀ x ∈ T₂, x.1 ∈ a2StdConfig.reducedPosRoots := by
      simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots]) :
    hyperplaneResidue (stdBasis3 0 - stdBasis3 1)
        ((1 / 2 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
        (a2StdCoeff τ + a2StdCoeff μ) = 0 := by
  have hres := hyperplaneResidue_add_of_ratLists_n mem_red_01 (κ₁ := κ₁) (κ₂ := κ₂)
    (c := 1 / 2) (b₁ := -1) (b₂ := 1) T₁ T₂ hτ hμ hred₁ hred₂ hne₁ hne₂ fun z hz ↦ by
      obtain ⟨hz01, hz02⟩ := a2Std_res_pair_eval hz
      rw [bilinPair_stdBasis3_sub_self (by decide : (0 : Fin 3) ≠ 1),
        mul_comm ((-1 : ℚ) : ℂ) 2, mul_comm ((1 : ℚ) : ℂ) 2,
        ratFactor_prod_eq z (fun x ↦ x.2.2) T₁ hred₁,
        ratFactor_prod_eq z (fun x ↦ x.2.1) T₂ hred₂,
        ratFactor_prod_eq z (fun x ↦ x.2.2) T₂ hred₂,
        ratFactor_prod_eq z (fun x ↦ x.2.1) T₁ hred₁]
      exact hvan z hz01 hz02
  simpa using hres

private lemma a2Std_res_pairA :
    hyperplaneResidue (stdBasis3 0 - stdBasis3 1)
        ((1 / 2 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
        (a2StdCoeff ![0, 3, 0] + a2StdCoeff ![2, 1, 0]) = 0 :=
  a2Std_res_pair_of_lists [(stdBasis3 1 - stdBasis3 2, -1 / 2, 1)]
    [(stdBasis3 1 - stdBasis3 2, 1 / 2, 1), (stdBasis3 0 - stdBasis3 2, 0, 1)]
    a2StdCoeff_030_list a2StdCoeff_210 fun z h01 h02 ↦ by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        bilinPair_sub_left, bilinPair_stdBasis3_left]
      rw [h01, h02]; push_cast; ring

private lemma a2Std_res_pairB :
    hyperplaneResidue (stdBasis3 0 - stdBasis3 1)
        ((1 / 2 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
        (a2StdCoeff ![-1, 2, 2] + a2StdCoeff ![1, 0, 2]) = 0 :=
  a2Std_res_pair_of_lists [(stdBasis3 0 - stdBasis3 2, 1 / 2, -1)]
    [(stdBasis3 0 - stdBasis3 2, -1 / 2, -1), (stdBasis3 1 - stdBasis3 2, 0, -1)]
    a2StdCoeff_m122_list a2StdCoeff_102_list fun z h01 h02 ↦ by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        bilinPair_sub_left, bilinPair_stdBasis3_left]
      rw [h01, h02]; push_cast; ring

private lemma a2Std_res_impossible {r : ℝ} (hr : 0 < r) {τ : Fin 3 → ℂ} {s : ℂ}
    (hr_eq : (r : ℂ) = s - (τ 0 - τ 1) / 2)
    (hlam : τ - (2 * s) • (stdBasis3 0 - stdBasis3 1) ∈ a2StdS)
    (h : (s - (τ 0 - τ 1) / 2).re ≤ 0 ∨
      ¬ (-1 ≤ ((τ - (2 * s) • (stdBasis3 0 - stdBasis3 1)) 0).re ∧
        ((τ - (2 * s) • (stdBasis3 0 - stdBasis3 1)) 0).re ≤ 3) ∨
      ¬ (-1 ≤ ((τ - (2 * s) • (stdBasis3 0 - stdBasis3 1)) 1).re ∧
        ((τ - (2 * s) • (stdBasis3 0 - stdBasis3 1)) 1).re ≤ 3)) : False := by
  rcases h with hle | hb0 | hb1
  · rw [← hr_eq] at hle; simp at hle; linarith
  · exact hb0 (re_bounds_of_mem_a2StdS hlam 0)
  · exact hb1 (re_bounds_of_mem_a2StdS hlam 1)

private lemma a2Std_res_eq_zero {r : ℝ} {τ : Fin 3 → ℂ} (μ : Fin 3 → ℂ) {s : ℂ}
    (hr_eq : (r : ℂ) = s - (τ 0 - τ 1) / 2)
    (hres : hyperplaneResidue (stdBasis3 0 - stdBasis3 1)
      ((1 / 2 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
      (a2StdCoeff τ + a2StdCoeff μ) = 0)
    (hr_val : (s - (τ 0 - τ 1) / 2 : ℂ) = 1 / 2 := by simp; norm_num)
    (hlam : τ - (2 * s) • (stdBasis3 0 - stdBasis3 1) = μ := by
      ext k; fin_cases k <;> simp <;> norm_num) :
    hyperplaneResidue (stdBasis3 0 - stdBasis3 1)
      ((r : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
      (a2StdCoeff τ + a2StdCoeff (τ - (2 * s) • (stdBasis3 0 - stdBasis3 1))) = 0 := by
  rw [hr_eq, hr_val, hlam]; exact hres

/-- Residue cancellation `SatisfiesResidueCondAt` for `a2StdCoeff` at all $\beta \in A_{2,+}$
and $c \in \mathbb{C}$. -/
theorem satisfiesResidueCondAt_a2StdCoeff {β : Fin 3 → ℂ}
    (hβ : β ∈ a2StdConfig.reducedPosRoots) (c : ℂ) :
    SatisfiesResidueCondAt a2StdConfig a2StdS a2StdConfig.axiomShifts a2StdCoeff β c := by
  have hβ_pos : β ∈ a2StdPosRoots := by rwa [← a2StdConfig_reducedPosRoots]
  obtain ⟨i, j, hij, rfl⟩ := mem_a2StdPosRoots_iff_lt.mp hβ_pos
  obtain ⟨w, hw, hwi⟩ := exists_weylGroup_a2StdConfig_pos (ne_of_lt hij)
  have habs : absRoot a2StdConfig (w (stdBasis3 0 - stdBasis3 1)) = stdBasis3 i - stdBasis3 j := by
    rw [hwi, absRoot_of_mem_posRoots (by rw [a2StdConfig_posRoots]; exact hβ_pos)]
  rw [← habs]
  refine satisfiesResidueCondAt_orbit_of_pos_real isWeylInvariantConfig_a2StdConfig
    isWeylInvariantShifts_a2StdS (fun _ hw' _ hβ' ↦ a2StdConfig_axiomShifts_absRoot hw' hβ')
    satisfiesSingularityCond_a2StdCoeff satisfiesSymmetryCond_a2StdCoeff
    (by rw [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots]; exact Or.inl rfl)
    (fun τ hτ ↦ ?_) (fun r hr τ hτ hm _ ↦ ?_) hw c
  · rw [bilinPair_coroot_two_smul, bilinPair_stdBasis3_sub_self (by decide : (0 : Fin 3) ≠ 1),
      bilinPair_sub_right, bilinPair_stdBasis3_right, bilinPair_stdBasis3_right]
    rcases mem_a2StdS_cases hτ with
      (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · obtain ⟨i', j', hij', s, hs1, hpair, hlam⟩ := singularitySet_a2Std_case hτ hm
    obtain ⟨rfl, rfl⟩ := stdBasis3_sub_inj (ne_of_lt hij') (by decide : (0 : Fin 3) ≠ 1)
      (Prod.mk.inj hpair).1.symm
    have hr_eq : (r : ℂ) = s - (τ 0 - τ 1) / 2 := (Prod.mk.inj hpair).2
    have hps_eq : partnerShift (stdBasis3 0 - stdBasis3 1) τ (r : ℂ) =
        τ - (2 * s) • (stdBasis3 0 - stdBasis3 1) := by
      rw [partnerShift_stdBasis3_sub (by decide), hr_eq,
        show τ 0 - τ 1 + 2 * (s - (τ 0 - τ 1) / 2) = 2 * s by ring]
    rw [hps_eq]
    rcases mem_a2StdS_cases hτ with
      (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rcases hs1 with rfl | rfl <;>
      try (refine False.elim (a2Std_res_impossible hr hr_eq hlam ?_)
           simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
             Matrix.cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis3_apply,
             ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, mul_one, mul_neg, sub_neg_eq_add,
             Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re,
             Complex.re_ofNat, Complex.one_re, Complex.zero_re]
           norm_num; done)
    · exact a2Std_res_eq_zero ![2, 1, 0] hr_eq a2Std_res_pairA
    · exact a2Std_res_eq_zero ![1, 0, 2] hr_eq a2Std_res_pairB
    · exact a2Std_res_eq_zero ![0, 3, 0] hr_eq
        (add_comm (a2StdCoeff ![2, 1, 0]) (a2StdCoeff ![0, 3, 0]) ▸ a2Std_res_pairA)
    · exact a2Std_res_eq_zero ![-1, 2, 2] hr_eq
        (add_comm (a2StdCoeff ![1, 0, 2]) (a2StdCoeff ![-1, 2, 2]) ▸ a2Std_res_pairB)

private lemma a2Std_off_eval {z : Fin 3 → ℂ}
    (hz : bilinPair (stdBasis3 0 - stdBasis3 1) z =
      ((1 : ℚ) : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1)) :
    z 0 - z 1 = 2 ∧ z 0 - z 2 = z 1 - z 2 + 2 := by
  rw [bilinPair_stdBasis3_sub_self (by decide : (0 : Fin 3) ≠ 1), bilinPair_sub_left,
    bilinPair_stdBasis3_left, bilinPair_stdBasis3_left, Rat.cast_one, one_mul] at hz
  exact ⟨hz, by linear_combination hz⟩

private lemma a2Std_off_absurd_mem {τ : Fin 3 → ℂ} (h01 : τ 0 - τ 1 = 0)
    (hα_pos : stdBasis3 0 - stdBasis3 1 ∈ a2StdPosRoots) :
    ∀ t ∈ a2StdConfig.axiomShifts (stdBasis3 0 - stdBasis3 1),
      ¬ MemSignedShifts (a2StdConfig.axiomShifts (stdBasis3 0 - stdBasis3 1))
        ((t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • (stdBasis3 0 - stdBasis3 1)))) → False := by
  intro t ht hns
  rw [a2StdConfig_axiomShifts hα_pos, Finset.mem_singleton] at ht; subst ht
  rw [bilinPair_coroot_two_smul, bilinPair_stdBasis3_sub_self (by decide),
    bilinPair_sub_right, bilinPair_stdBasis3_right, bilinPair_stdBasis3_right, h01] at hns
  exact hns ⟨1, by rw [a2StdConfig_axiomShifts hα_pos]; exact Finset.mem_singleton_self 1,
    Or.inl (by simp)⟩

private lemma a2Std_off_eq_of_lists {τ μ : Fin 3 → ℂ} {κ₁ κ₂ : ℂ}
    (L₁ L₂ : List ((Fin 3 → ℂ) × ℚ × ℚ))
    (hτ : a2StdCoeff τ = algebraMap ℂ (RatFuncn 3) κ₁ * ratListProd L₁)
    (hμ : a2StdCoeff μ = algebraMap ℂ (RatFuncn 3) κ₂ * ratListProd L₂)
    (heval : ∀ z : Fin 3 → ℂ, z 0 - z 1 = 2 → z 0 - z 2 = z 1 - z 2 + 2 →
      κ₁ * (L₁.map fun x ↦ bilinPair x.1 z - 2 * (x.2.2 : ℂ)).prod *
        (L₂.map fun x ↦ bilinPair x.1 z - 2 * (x.2.1 : ℂ)).prod =
      κ₂ * (L₂.map fun x ↦ bilinPair x.1 z - 2 * (x.2.2 : ℂ)).prod *
        (L₁.map fun x ↦ bilinPair x.1 z - 2 * (x.2.1 : ℂ)).prod)
    (hred₁ : ∀ x ∈ L₁, x.1 ∈ a2StdConfig.reducedPosRoots := by
      simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots])
    (hred₂ : ∀ x ∈ L₂, x.1 ∈ a2StdConfig.reducedPosRoots := by
      simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots])
    (hne₁ : ∀ x ∈ L₁, x.1 = stdBasis3 0 - stdBasis3 1 → x.2.1 ≠ 1 := by simp; try norm_num)
    (hne₂ : ∀ x ∈ L₂, x.1 = stdBasis3 0 - stdBasis3 1 → x.2.1 ≠ 1 := by simp; try norm_num) :
    restrHyperplane (stdBasis3 0 - stdBasis3 1)
        ((1 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
        (a2StdCoeff τ) =
      restrHyperplane (stdBasis3 0 - stdBasis3 1)
        ((1 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
        (a2StdCoeff μ) := by
  have h := restrHyperplane_eq_of_ratLists_n mem_red_01 1 L₁ L₂ hτ hμ hred₁ hred₂ hne₁ hne₂
    fun z hz ↦ by
      obtain ⟨hz01, hz02⟩ := a2Std_off_eval hz
      rw [ratFactor_prod_eq z (fun x ↦ x.2.2) L₁ hred₁,
        ratFactor_prod_eq z (fun x ↦ x.2.1) L₂ hred₂,
        ratFactor_prod_eq z (fun x ↦ x.2.2) L₂ hred₂,
        ratFactor_prod_eq z (fun x ↦ x.2.1) L₁ hred₁]
      exact heval z hz01 hz02
  simpa [Rat.cast_one] using h

private lemma a2Std_off_mk0 {τ : Fin 3 → ℂ} {κ : ℂ} (L : List ((Fin 3 → ℂ) × ℚ × ℚ))
    (hτ : τ ∈ a2StdS) (ha : a2StdCoeff τ = algebraMap ℂ (RatFuncn 3) κ * ratListProd L)
    (hne : ∀ x ∈ L, x.1 = stdBasis3 0 - stdBasis3 1 → x.2.1 ≠ 1 := by simp; try norm_num)
    (hred : ∀ x ∈ L, x.1 ∈ a2StdConfig.reducedPosRoots := by
      simp [a2StdConfig_reducedPosRoots, mem_a2StdPosRoots])
    (hmem : (stdBasis3 0 - stdBasis3 1, (1 : ℚ)) ∈ L.map (fun x ↦ (x.1, x.2.2)) := by simp) :
    SatisfiesOffAxiomaticsAt a2StdS a2StdConfig.axiomShifts a2StdCoeff
      (stdBasis3 0 - stdBasis3 1) τ :=
  (satisfiesOffAxiomaticsAt_iff_of_singularityCond
    satisfiesSingularityCond_a2StdCoeff mem_red_01 hτ).mpr fun t ht _ _ ↦ by
      rw [a2StdConfig_axiomShifts mem_pos_01, Finset.mem_singleton] at ht
      subst ht; rw [Nat.cast_one]
      exact Or.inl (by simpa [Rat.cast_one] using
        restrHyperplane_eq_zero_of_ratList_n mem_red_01 1 L ha hred hne hmem)

private lemma a2Std_off_mk2b {τ : Fin 3 → ℂ} (lam : Fin 3 → ℂ)
    (hτ : τ ∈ a2StdS) (hlam : lam ∈ a2StdS)
    (heq : restrHyperplane (stdBasis3 0 - stdBasis3 1)
        ((1 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
        (a2StdCoeff lam) =
      restrHyperplane (stdBasis3 0 - stdBasis3 1)
        ((1 : ℂ) * bilinPair (stdBasis3 0 - stdBasis3 1) (stdBasis3 0 - stdBasis3 1))
        (a2StdCoeff τ))
    (hk : ∀ k : Fin 3, τ k - (τ 0 - τ 1 + 2 * 1) * (stdBasis3 0 k - stdBasis3 1 k) = lam k := by
      intro k; fin_cases k <;> simp; all_goals first | done | norm_num) :
    SatisfiesOffAxiomaticsAt a2StdS a2StdConfig.axiomShifts a2StdCoeff
      (stdBasis3 0 - stdBasis3 1) τ := by
  have hp : partnerShift (stdBasis3 0 - stdBasis3 1) τ 1 = lam := by
    rw [partnerShift_stdBasis3_sub (by decide)]
    ext k; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hk k
  exact (satisfiesOffAxiomaticsAt_iff_of_singularityCond
    satisfiesSingularityCond_a2StdCoeff mem_red_01 hτ).mpr fun t ht _ _ ↦ by
      rw [a2StdConfig_axiomShifts mem_pos_01, Finset.mem_singleton] at ht
      subst ht; rw [Nat.cast_one, hp]; exact Or.inr ⟨hlam, heq⟩

private lemma a2Std_offAxiomatics_01 :
    SatisfiesOffAxiomatics a2StdS a2StdConfig.axiomShifts a2StdCoeff
      (stdBasis3 0 - stdBasis3 1) := by
  have h2b_A := a2Std_off_eq_of_lists
    [(stdBasis3 0 - stdBasis3 1, 1 / 2, -1), (stdBasis3 1 - stdBasis3 2, -1 / 2, 1)]
    [(stdBasis3 0 - stdBasis3 1, -1 / 2, -1), (stdBasis3 0 - stdBasis3 2, 1 / 2, 1),
      (stdBasis3 1 - stdBasis3 2, 0, 1)]
    a2StdCoeff_030_list a2StdCoeff_120_list fun z hz' h02 ↦ by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        bilinPair_sub_left, bilinPair_stdBasis3_left]
      rw [hz', h02]; push_cast; ring
  have h2b_B := a2Std_off_eq_of_lists
    [(stdBasis3 0 - stdBasis3 1, 1 / 2, -1), (stdBasis3 0 - stdBasis3 2, 1 / 2, -1)]
    [(stdBasis3 1 - stdBasis3 2, -1 / 2, -1), (stdBasis3 0 - stdBasis3 1, -1 / 2, -1),
      (stdBasis3 0 - stdBasis3 2, 0, -1)]
    a2StdCoeff_m122_list a2StdCoeff_012_list fun z hz' h02 ↦ by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        bilinPair_sub_left, bilinPair_stdBasis3_left]
      rw [hz', h02]; push_cast; ring
  intro τ hτ
  have hτ' := hτ
  rcases mem_a2StdS_cases hτ' with
    (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact a2Std_off_mk0
      [(stdBasis3 0 - stdBasis3 1, -1 / 2, 1), (stdBasis3 0 - stdBasis3 2, -1 / 2, 1)]
      hτ (by rw [map_one, one_mul]; exact a2StdCoeff_300)
  · exact a2Std_off_mk2b ![1, 2, 0] hτ (by rw [a2StdS_def, a2StdS2_def]; simp) h2b_A.symm
  · exact fun t ht hns _ ↦ (a2Std_off_absurd_mem (by simp) mem_pos_01 t ht hns).elim
  · exact fun t ht hns _ ↦ (a2Std_off_absurd_mem (by simp) mem_pos_01 t ht hns).elim
  · exact a2Std_off_mk0
      [(stdBasis3 0 - stdBasis3 1, -1 / 2, 1), (stdBasis3 1 - stdBasis3 2, 1 / 2, -1)]
      hτ a2StdCoeff_2m12_list
  · exact a2Std_off_mk2b ![0, 1, 2] hτ (by rw [a2StdS_def, a2StdS2_def]; simp) h2b_B.symm
  · exact a2Std_off_mk0
      [(stdBasis3 0 - stdBasis3 1, 1 / 2, 1), (stdBasis3 1 - stdBasis3 2, 1 / 2, 1),
        (stdBasis3 0 - stdBasis3 2, 0, 1)] hτ a2StdCoeff_210
  · exact a2Std_off_mk0
      [(stdBasis3 0 - stdBasis3 2, 1 / 2, 1), (stdBasis3 1 - stdBasis3 2, -1 / 2, -1),
        (stdBasis3 0 - stdBasis3 1, 0, 1)] hτ a2StdCoeff_201_list
  · exact a2Std_off_mk2b ![0, 3, 0] hτ (by rw [a2StdS_def, a2StdS1_def]; simp) h2b_A
  · intro t ht _ hne0
    rw [a2StdConfig_axiomShifts mem_pos_01, Finset.mem_singleton] at ht; subst ht
    rw [bilinPair_coroot_two_smul, bilinPair_stdBasis3_sub_self (by decide),
      bilinPair_sub_right, bilinPair_stdBasis3_right, bilinPair_stdBasis3_right] at hne0
    exact (hne0 (by simp)).elim
  · exact a2Std_off_mk0
      [(stdBasis3 0 - stdBasis3 1, 1 / 2, 1), (stdBasis3 0 - stdBasis3 2, -1 / 2, -1),
        (stdBasis3 1 - stdBasis3 2, 0, -1)] hτ a2StdCoeff_102_list
  · exact a2Std_off_mk2b ![-1, 2, 2] hτ (by rw [a2StdS_def, a2StdS1_def]; simp) h2b_B

/-- Off-axiomatics condition (`SatisfiesOffAxiomatics`) for `a2StdCoeff` across all
$\alpha \in A_{2,+}$. -/
theorem satisfiesOffAxiomatics_a2StdCoeff {α : Fin 3 → ℂ}
    (hα : α ∈ a2StdConfig.reducedPosRoots) :
    SatisfiesOffAxiomatics a2StdS a2StdConfig.axiomShifts a2StdCoeff α := by
  have hα_pos : α ∈ a2StdPosRoots := by rwa [← a2StdConfig_reducedPosRoots]
  obtain ⟨i, j, hij, rfl⟩ := mem_a2StdPosRoots_iff_lt.mp hα_pos
  obtain ⟨w, hw, hwi⟩ := exists_weylGroup_a2StdConfig_pos (ne_of_lt hij)
  rw [← hwi]
  exact satisfiesOffAxiomatics_weylGroup isWeylInvariantShifts_a2StdS
    (fun _ hw' _ hβ' ↦ a2StdConfig_axiomShifts_absRoot hw' hβ')
    satisfiesSymmetryCond_a2StdCoeff mem_red_01 a2Std_offAxiomatics_01 hw
    (by rw [hwi]; exact hα)

/-- Constant sum identity $\sum_{\tau \in S} a_\tau(z) = 24$ for $\widetilde{D}_0$. -/
theorem sum_a2StdCoeff_eq_24 :
    ∑ τ ∈ a2StdS, a2StdCoeff τ = algebraMap ℂ (RatFuncn 3) 24 := by
  classical
  let constAt : (Fin 3 → ℂ) → ℂ := fun τ ↦ if τ ∈ a2StdS2 then 3 else 1
  have hsum_const : ∑ τ ∈ a2StdS, constAt τ = (24 : ℂ) := by
    rw [a2StdS_def, Finset.sum_union disjoint_a2StdS1_a2StdS2]
    have h1 : ∑ τ ∈ a2StdS1, constAt τ = 6 := by
      rw [Finset.sum_congr rfl fun τ hτ ↦ ite_eq_right_iff.mpr fun h2 ↦
        absurd h2 (Finset.disjoint_left.mp disjoint_a2StdS1_a2StdS2 hτ),
        Finset.sum_const, card_a2StdS1]; norm_num
    have h2 : ∑ τ ∈ a2StdS2, constAt τ = 18 := by
      rw [Finset.sum_congr rfl fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
        Finset.sum_const, card_a2StdS2]; norm_num
    rw [h1, h2]; norm_num
  have hdeg_tau : ∀ τ ∈ a2StdS,
      ratFuncDeg (a2StdCoeff τ - algebraMap ℂ (RatFuncn 3) (constAt τ)) ≤
        ((-1 : ℤ) : WithBot ℤ) := fun τ hτ ↦ by
    let E := Finset.univ.filter fun q : Fin 3 × Fin 3 ↦ q.1 ≠ q.2
    have hprod : ∀ (P : (Fin 3 × Fin 3) → Prop) [DecidablePred P] (a b : ℂ),
        ratFuncDeg ((∏ p ∈ E.filter P, ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) a b) - 1) ≤
          ((-1 : ℤ) : WithBot ℤ) := fun P _ a b ↦
      ratFuncDeg_finset_prod_sub_one_le _ _ fun p hp ↦
        ratFuncDeg_ratLinFactor_sub_one_le
          (stdBasis3_sub_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) a b
    rw [a2StdS_def, Finset.mem_union] at hτ
    rcases hτ with h1 | h2
    · have hnot2 : τ ∉ a2StdS2 := Finset.disjoint_left.mp disjoint_a2StdS1_a2StdS2 h1
      rw [show constAt τ = 1 from ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
        a2StdCoeff_of_mem_a2StdS1 h1, map_one]
      exact hprod (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 3) 3 (-1)
    · rw [show constAt τ = 3 from ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        a2StdCoeff_of_mem_a2StdS2 h2]
      let p1 := ∏ p ∈ E.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 1),
        ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 1 1
      let p2 := ∏ p ∈ E.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 2),
        ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 2 0
      change ratFuncDeg (algebraMap ℂ (RatFuncn 3) 3 * p1 * p2 - algebraMap ℂ (RatFuncn 3) 3) ≤ _
      rw [show algebraMap ℂ (RatFuncn 3) 3 * p1 * p2 - algebraMap ℂ (RatFuncn 3) 3 =
          algebraMap ℂ (RatFuncn 3) 3 * (p1 * p2 - 1) by ring,
        ratFuncDeg_mul, ratFuncDeg_algebraMap_C_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), zero_add]
      exact ratFuncDeg_mul_sub_one_le
        (hprod (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 1) 1 1)
        (hprod (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 2) 2 0)
  refine sum_coeff_eq_const_of_deg satisfiesSingularityCond_a2StdCoeff
    (fun α hα c τ hτ hm hne ↦ satisfiesResidueCondAt_a2StdCoeff hα c τ hτ hm hne)
    (fun α hα τ hτ _ _ ↦ partnerShift_ne_zero_a2Std hα hτ) 24 ?_
  rw [show (∑ τ ∈ a2StdS, a2StdCoeff τ) - algebraMap ℂ (RatFuncn 3) 24 =
      ∑ τ ∈ a2StdS, (a2StdCoeff τ - algebraMap ℂ (RatFuncn 3) (constAt τ)) by
    rw [Finset.sum_sub_distrib, ← map_sum, hsum_const]]
  exact Finset.sum_induction _ (fun f ↦ ratFuncDeg f ≤ ((-1 : ℤ) : WithBot ℤ))
    (fun f g hf hg ↦ (ratFuncDeg_add_le f g).trans (max_le hf hg)) (by simp) hdeg_tau

/-- Exact relation $\widetilde{D}_0 = D + 24$ between `a2StdTildeD0` and `a2StdOp`. -/
theorem a2StdTildeD0_eq_add_twentyfour :
    a2StdTildeD0 = a2StdOp + algebraMap ℂ (RationalShiftOp 3) 24 := by
  have hdiff : a2StdOp = a2StdTildeD0 - algebraMap ℂ (RationalShiftOp 3) 24 := by
    rw [a2StdOp_def, diffOp_def, Finset.sum_sub_distrib, a2StdTildeD0_def,
      singleShift_finset_sum, sum_a2StdCoeff_eq_24, ← RationalShiftOp.algebraMap_eq]
  rw [hdiff, sub_add_cancel]

end TildeD0OperatorProps

/-! ### 2. Ring Preservation and Non-Vacuity -/

section Proposition72AndNonVacuity

private lemma hasEntireApplication_a2StdOp {p : (Fin 3 → ℂ) → ℂ}
    (hp : p ∈ a2StdQuasiInvariantSubring) : HasEntireApplication a2StdOp p :=
  a2StdOp_def ▸ hasEntireApplication_diffOp_of_residueCond
    isWeylInvariantShifts_a2StdS.1 satisfiesSingularityCond_a2StdCoeff
    satisfiesSymmetryCond_a2StdCoeff (fun _ hβ c _ ↦ satisfiesResidueCondAt_a2StdCoeff hβ c)
    (a2StdQuasiInvariantSubring_eq ▸ hp)

private lemma applyEntire_a2StdOp_mem {p : (Fin 3 → ℂ) → ℂ}
    (hp : p ∈ a2StdQuasiInvariantSubring) :
    applyEntire a2StdOp p ∈ a2StdQuasiInvariantSubring :=
  a2StdQuasiInvariantSubring_eq ▸ a2StdOp_def ▸
    (applyEntire_diffOp_mem_quasiInvariantAnalyticSubring
      isWeylInvariantShifts_a2StdS satisfiesSingularityCond_a2StdCoeff
      satisfiesSymmetryCond_a2StdCoeff (fun _ hβ c _ ↦ satisfiesResidueCondAt_a2StdCoeff hβ c)
      (fun _ hα ↦ satisfiesOffAxiomatics_a2StdCoeff hα) (a2StdQuasiInvariantSubring_eq ▸ hp)).2

/-- Every function in `a2StdQuasiInvariantSubring` admits a global entire extension under
`a2StdTildeD0`. -/
theorem hasEntireApplication_a2StdTildeD0 {p : (Fin 3 → ℂ) → ℂ}
    (hp : p ∈ a2StdQuasiInvariantSubring) : HasEntireApplication a2StdTildeD0 p := by
  have hp_anal := (mem_a2StdQuasiInvariantSubring.mp hp).1
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp_anal z (mem_univ z)).continuousAt
  rw [a2StdTildeD0_eq_add_twentyfour]
  exact (hasEntireApplication_a2StdOp hp).add hp_cont (hasEntireApplication_algebraMap 24 hp_anal)

/-- `a2StdTildeD0` preserves `a2StdQuasiInvariantSubring`. -/
theorem applyEntire_a2StdTildeD0_mem_a2StdQuasiInvariantSubring {p : (Fin 3 → ℂ) → ℂ}
    (hp : p ∈ a2StdQuasiInvariantSubring) :
    applyEntire a2StdTildeD0 p ∈ a2StdQuasiInvariantSubring := by
  obtain ⟨hp_anal, hp_sym⟩ := mem_a2StdQuasiInvariantSubring.mp hp
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp_anal z (mem_univ z)).continuousAt
  have hop := hasEntireApplication_a2StdOp hp
  have h24 := hasEntireApplication_algebraMap (n := 3) 24 hp_anal
  rw [a2StdTildeD0_eq_add_twentyfour, applyEntire_add hp_cont hop h24,
    applyEntire_algebraMap 24 hp_anal]
  have h24p : (fun z : Fin 3 → ℂ ↦ 24 * p z) ∈ a2StdQuasiInvariantSubring := by
    rw [mem_a2StdQuasiInvariantSubring]
    refine ⟨fun z _ ↦ analyticAt_const.mul (hp_anal z (mem_univ z)), fun i j z hz ↦ ?_⟩
    rw [hp_sym i j z hz]
  exact a2StdQuasiInvariantSubring.add_mem (applyEntire_a2StdOp_mem hp) h24p

private lemma analyticAt_coord (k : Fin 3) (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (fun w : Fin 3 → ℂ ↦ w k) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k).analyticAt z

/-- Non-vacuity witness: the quadratic symmetric polynomial $z_1^2 + z_2^2 + z_3^2$ lies in
`a2StdQuasiInvariantSubring`. -/
theorem normSq3_mem_a2StdQuasiInvariantSubring :
    (fun z : Fin 3 → ℂ ↦ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ∈ a2StdQuasiInvariantSubring :=
  mem_a2StdQuasiInvariantSubring.mpr
    ⟨fun z _ ↦ (((analyticAt_coord 0 z).pow 2).add ((analyticAt_coord 1 z).pow 2)).add
      ((analyticAt_coord 2 z).pow 2),
     fun i j z hz ↦ by fin_cases i <;> fin_cases j <;> simp_all [stdBasis3_apply] <;> ring⟩

/-- Non-vacuity witness: the linear symmetric polynomial $z_1 + z_2 + z_3$ lies in
`a2StdQuasiInvariantSubring`. -/
theorem sum3_mem_a2StdQuasiInvariantSubring :
    (fun z : Fin 3 → ℂ ↦ z 0 + z 1 + z 2) ∈ a2StdQuasiInvariantSubring :=
  mem_a2StdQuasiInvariantSubring.mpr
    ⟨fun z _ ↦ ((analyticAt_coord 0 z).add (analyticAt_coord 1 z)).add (analyticAt_coord 2 z),
     fun i j z _ ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis3_apply] <;> ring⟩

/-- Explicit evaluation of `a2StdTildeD0` on $z_1 + z_2 + z_3$. -/
theorem applyEntire_a2StdTildeD0_sum3 :
    applyEntire a2StdTildeD0 (fun z : Fin 3 → ℂ ↦ z 0 + z 1 + z 2) =
      fun z ↦ 24 * (z 0 + z 1 + z 2) + 72 := by
  classical
  let p : (Fin 3 → ℂ) → ℂ := fun z ↦ z 0 + z 1 + z 2
  let q : (Fin 3 → ℂ) → ℂ := fun z ↦ 24 * (z 0 + z 1 + z 2) + 72
  have hp_anal := (mem_a2StdQuasiInvariantSubring.mp sum3_mem_a2StdQuasiInvariantSubring).1
  have hq_anal : AnalyticOnNhd ℂ q Set.univ :=
    fun z _ ↦ (analyticAt_const.mul (hp_anal z (mem_univ z))).add analyticAt_const
  obtain ⟨Q₀, P₀, hQ₀, hclear⟩ := exists_commonDenom a2StdTildeD0
  have hsup : a2StdTildeD0.support ⊆ a2StdS := fun τ hτ ↦ by
    rw [RationalShiftOp.mem_support_iff, a2StdTildeD0_def,
      RationalShiftOp.coeff_finset_sum] at hτ
    by_contra hnot
    exact hτ (Finset.sum_eq_zero fun σ hσ ↦ by
      simp [coeff_singleShift, show σ ≠ τ from fun heq ↦ hnot (heq ▸ hσ)])
  have hsum_P₀ : ∑ τ ∈ a2StdTildeD0.support, P₀ τ = MvPolynomial.C 24 * Q₀ := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℂ) (RatFuncn 3)
    rw [map_sum, map_mul, Finset.sum_congr rfl fun τ _ ↦ (hclear τ).symm, ← Finset.sum_mul]
    have hcoeff_sum : ∑ τ ∈ a2StdTildeD0.support, a2StdTildeD0.coeff τ =
        algebraMap ℂ (RatFuncn 3) 24 := by
      rw [Finset.sum_subset hsup fun τ _ hnot ↦
        a2StdTildeD0.coeff_eq_zero_of_notMem_support hnot]
      have hsub : ∑ τ ∈ a2StdS, a2StdTildeD0.coeff τ = ∑ τ ∈ a2StdS, a2StdCoeff τ :=
        Finset.sum_congr rfl fun τ hτ ↦ by
          rw [a2StdTildeD0_def, RationalShiftOp.coeff_finset_sum, Finset.sum_eq_single τ]
          · simp
          · intro σ _ hστ; simp [coeff_singleShift, hστ]
          · intro h; exact (h hτ).elim
      rw [hsub, sum_a2StdCoeff_eq_24]
    rw [hcoeff_sum, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 3) ℂ) (RatFuncn 3),
      MvPolynomial.algebraMap_eq]
  have hP₀_mul : ∀ z : Fin 3 → ℂ,
      ∑ τ ∈ a2StdTildeD0.support, MvPolynomial.eval z (P₀ τ) * p (z + τ) =
        MvPolynomial.eval z Q₀ * q z := fun z ↦ by
    rw [Finset.sum_congr rfl fun τ hτ ↦ by
        rw [show p (z + τ) = p z + 3 by
          dsimp only [p]; simp only [Pi.add_apply]
          linear_combination coordSum_eq_three_of_mem_a2StdS (hsup hτ)],
      ← Finset.sum_mul, ← map_sum, hsum_P₀, map_mul, MvPolynomial.eval_C]
    dsimp only [q]; ring
  exact ((isEntireExtension_iff_exists (continuous_iff_continuousAt.mpr fun z ↦
    (hp_anal z (mem_univ z)).continuousAt)).mpr
      ⟨hq_anal, Q₀, P₀, hQ₀, fun τ _ ↦ hclear τ, fun z ↦ (hP₀_mul z).symm⟩).applyEntire_eq

end Proposition72AndNonVacuity

end Papers.arxiv_2204_03677
