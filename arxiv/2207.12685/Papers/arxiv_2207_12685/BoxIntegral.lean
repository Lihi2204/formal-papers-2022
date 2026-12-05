module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Iterated Hyperrectangle Box Integration and Monomial Formulas

This module develops the recursive $T$-dimensional iterated interval integral
`iteratedBoxIntegral` over $[\underline{\mathbf{p}}^0, \bar{\mathbf{p}}^0] \subseteq \mathbb{R}^T$
used in Section III-A (Equations (19)–(20)) and Section III-B (Equations (26)–(27)) of Bai Cui,
Ahmed Zamzam, and Andrey Bernstein, *"Enabling Grid-Aware Market Participation of Aggregate
Flexible Resources"* (`arXiv:2207.12685v1`), proved under standard Lean axioms:

1. **Recursive $T$-fold box integral and linearity**: `iteratedBoxIntegral`, scalar pull-out
   lemmas `iteratedBoxIntegral_const_mul` and `iteratedBoxIntegral_mul_const`, separable product
   factorization `iteratedBoxIntegral_prod`, parametric continuity, and additivity
   `iteratedBoxIntegral_add` / `iteratedBoxIntegral_finset_sum` for continuous integrands.
2. **Hyperrectangle volume and coordinate monomial integrals**: `boxVolume`, strict positivity
   `boxVolume_pos`, nonnegativity `boxVolume_nonneg`, constant integration
   `iteratedBoxIntegral_const`, and closed-form monomial integrals `iteratedBoxIntegral_coord`,
   `iteratedBoxIntegral_coord_sq`, and `iteratedBoxIntegral_coord_mul_of_ne`.

## Main declarations

- `Papers.arxiv_2207_12685.iteratedBoxIntegral`
- `Papers.arxiv_2207_12685.iteratedBoxIntegral_const_mul`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_mul_const`
- `Papers.arxiv_2207_12685.iteratedBoxIntegral_prod`
- `Papers.arxiv_2207_12685.iteratedBoxIntegral_add`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_finset_sum`
- `Papers.arxiv_2207_12685.boxVolume`, `Papers.arxiv_2207_12685.boxVolume_pos`,
  `Papers.arxiv_2207_12685.boxVolume_nonneg`
- `Papers.arxiv_2207_12685.iteratedBoxIntegral_const`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_coord`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_coord_sq`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_coord_mul_of_ne`

## Source correspondence

- Section III-A, lines 597–607 (, Equations (19)–(20)) and Section III-B,
  lines 665–679 (, Equations (26)–(27)) of
  `irep2022_market.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12685

open BigOperators

private abbrev snocVec {T : ℕ} (p : Fin T → ℝ) (x : ℝ) : Fin (T + 1) → ℝ :=
  @Fin.snoc T (fun _ ↦ ℝ) p x

/-- The $T$-fold iterated interval integral
$\int_{\underline{p}^0_T}^{\bar{p}^0_T} \cdots \int_{\underline{p}^0_1}^{\bar{p}^0_1}
F(\mathbf{p}^0)\,\mathrm{d}p^0_1 \cdots \mathrm{d}p^0_T$ of a function
`F : (Fin T → ℝ) → ℝ` over the hyperrectangle $[\underline{\mathbf{p}}^0, \bar{\mathbf{p}}^0]$. -/
noncomputable def iteratedBoxIntegral :
    ∀ {T : ℕ}, (Fin T → ℝ) → (Fin T → ℝ) → ((Fin T → ℝ) → ℝ) → ℝ
  | 0, _, _, F => F Fin.elim0
  | T + 1, pLow, pHigh, F =>
      ∫ x in (pLow (Fin.last T))..(pHigh (Fin.last T)),
        iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh)
          (fun p ↦ F (@Fin.snoc T (fun _ ↦ ℝ) p x))

/-- Base case `T = 0` of `iteratedBoxIntegral`. -/
@[simp, grind =]
lemma iteratedBoxIntegral_zero (pLow pHigh : Fin 0 → ℝ) (F : (Fin 0 → ℝ) → ℝ) :
    iteratedBoxIntegral pLow pHigh F = F Fin.elim0 := by rfl

/-- Recursive step `T + 1` of `iteratedBoxIntegral`. -/
@[simp, grind =]
lemma iteratedBoxIntegral_succ {T : ℕ} (pLow pHigh : Fin (T + 1) → ℝ)
    (F : (Fin (T + 1) → ℝ) → ℝ) :
    iteratedBoxIntegral pLow pHigh F =
      ∫ x in (pLow (Fin.last T))..(pHigh (Fin.last T)),
        iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh)
          (fun p ↦ F (@Fin.snoc T (fun _ ↦ ℝ) p x)) := by rfl

/-- Constant left-multiplication pulls out of `iteratedBoxIntegral`. -/
theorem iteratedBoxIntegral_const_mul :
    ∀ {T : ℕ} (pLow pHigh : Fin T → ℝ) (c : ℝ) (F : (Fin T → ℝ) → ℝ),
      iteratedBoxIntegral pLow pHigh (fun p ↦ c * F p) =
        c * iteratedBoxIntegral pLow pHigh F
  | 0, _, _, _, _ => rfl
  | T + 1, pLow, pHigh, c, F => by
      simp only [iteratedBoxIntegral_succ, iteratedBoxIntegral_const_mul (Fin.init pLow)]
      exact intervalIntegral.integral_const_mul c _

/-- Constant right-multiplication pulls out of `iteratedBoxIntegral`. -/
theorem iteratedBoxIntegral_mul_const :
    ∀ {T : ℕ} (pLow pHigh : Fin T → ℝ) (F : (Fin T → ℝ) → ℝ) (c : ℝ),
      iteratedBoxIntegral pLow pHigh (fun p ↦ F p * c) =
        iteratedBoxIntegral pLow pHigh F * c
  | 0, _, _, _, _ => rfl
  | T + 1, pLow, pHigh, F, c => by
      simp only [iteratedBoxIntegral_succ, iteratedBoxIntegral_mul_const (Fin.init pLow)]
      exact intervalIntegral.integral_mul_const c _

/-- Fubini factorization of `iteratedBoxIntegral` on a separable product of 1D functions
$\prod_{k : \mathrm{Fin}\,T} \phi_k(p^0_k)$ into the product of 1D interval integrals
$\prod_{k : \mathrm{Fin}\,T} \int_{\underline{p}^0_k}^{\bar{p}^0_k} \phi_k(x)\,\mathrm{d}x$. -/
theorem iteratedBoxIntegral_prod :
    ∀ {T : ℕ} (pLow pHigh : Fin T → ℝ) (φ : Fin T → ℝ → ℝ),
      iteratedBoxIntegral pLow pHigh (fun p ↦ ∏ k : Fin T, φ k (p k)) =
        ∏ k : Fin T, ∫ x in (pLow k)..(pHigh k), φ k x
  | 0, _, _, _ => by simp
  | T + 1, pLow, pHigh, φ => by
      rw [iteratedBoxIntegral_succ]
      have hinner :
          (fun x : ℝ ↦ iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh)
            (fun p ↦ ∏ k : Fin (T + 1), φ k (snocVec p x k))) =
          fun x : ℝ ↦
            (∏ k : Fin T, ∫ y in (pLow k.castSucc)..(pHigh k.castSucc), φ k.castSucc y) *
              φ (Fin.last T) x := by
        ext x
        have hsnoc : (fun p : Fin T → ℝ ↦ ∏ k : Fin (T + 1), φ k (snocVec p x k)) =
            fun p : Fin T → ℝ ↦ (∏ k : Fin T, φ k.castSucc (p k)) * φ (Fin.last T) x := by
          ext p; rw [Fin.prod_univ_castSucc]; simp [snocVec, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsnoc, iteratedBoxIntegral_mul_const,
          iteratedBoxIntegral_prod (Fin.init pLow) (Fin.init pHigh) (fun k ↦ φ k.castSucc)]; rfl
      rw [hinner, intervalIntegral.integral_const_mul, Fin.prod_univ_castSucc]

private lemma continuous_snocVec_uncurry {X : Type*} [TopologicalSpace X] {T : ℕ} :
    Continuous (fun qp : (X × ℝ) × (Fin T → ℝ) ↦ snocVec qp.2 qp.1.2) := by
  refine continuous_pi fun k ↦ ?_
  induction k using Fin.lastCases with
  | last =>
      have heq : (fun qp : (X × ℝ) × (Fin T → ℝ) ↦ snocVec qp.2 qp.1.2 (Fin.last T)) =
          fun qp ↦ qp.1.2 := by ext qp; simp [snocVec]
      rw [heq]; exact continuous_fst.snd
  | cast i =>
      have heq : (fun qp : (X × ℝ) × (Fin T → ℝ) ↦ snocVec qp.2 qp.1.2 i.castSucc) =
          fun qp ↦ qp.2 i := by ext qp; simp [snocVec]
      rw [heq]; exact (continuous_apply i).comp continuous_snd

private lemma continuous_parametric_iteratedBoxIntegral {X : Type*} [TopologicalSpace X] :
    ∀ {T : ℕ} (pLow pHigh : Fin T → ℝ) {F : X → (Fin T → ℝ) → ℝ},
      Continuous F.uncurry → Continuous (fun x ↦ iteratedBoxIntegral pLow pHigh (F x))
  | 0, _, _, F, hF => by
      change Continuous (fun x : X ↦ F.uncurry (x, Fin.elim0))
      exact hF.comp (continuous_id.prodMk continuous_const)
  | T + 1, pLow, pHigh, F, hF => by
      simp only [iteratedBoxIntegral_succ]
      let G : X × ℝ → (Fin T → ℝ) → ℝ := fun xt p ↦ F xt.1 (snocVec p xt.2)
      have hG : Continuous G.uncurry := by
        have heq : G.uncurry =
            F.uncurry ∘ fun qp : (X × ℝ) × (Fin T → ℝ) ↦ (qp.1.1, snocVec qp.2 qp.1.2) := by
          ext qp; rfl
        rw [heq]; exact hF.comp (continuous_fst.fst.prodMk continuous_snocVec_uncurry)
      have hinner : Continuous (fun xt : X × ℝ ↦
          iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh) (G xt)) :=
        continuous_parametric_iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh) hG
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner
        (pLow (Fin.last T)) (pHigh (Fin.last T))

private lemma continuous_iteratedBoxIntegral_snoc {T : ℕ} (pLow pHigh : Fin T → ℝ)
    {F : (Fin (T + 1) → ℝ) → ℝ} (hF : Continuous F) :
    Continuous (fun x : ℝ ↦ iteratedBoxIntegral pLow pHigh (fun p ↦ F (snocVec p x))) := by
  let G : ℝ → (Fin T → ℝ) → ℝ := fun x p ↦ F (snocVec p x)
  have hG : Continuous G.uncurry := by
    refine hF.comp (continuous_pi fun k ↦ ?_)
    induction k using Fin.lastCases with
    | last =>
        have heq : (fun xp : ℝ × (Fin T → ℝ) ↦ snocVec xp.2 xp.1 (Fin.last T)) =
            fun xp ↦ xp.1 := by ext xp; simp [snocVec]
        rw [heq]; exact continuous_fst
    | cast i =>
        have heq : (fun xp : ℝ × (Fin T → ℝ) ↦ snocVec xp.2 xp.1 i.castSucc) =
            fun xp ↦ xp.2 i := by ext xp; simp [snocVec]
        rw [heq]; exact (continuous_apply i).comp continuous_snd
  exact continuous_parametric_iteratedBoxIntegral pLow pHigh hG

/-- Additivity of `iteratedBoxIntegral` for continuous integrands `F` and `G`. -/
theorem iteratedBoxIntegral_add :
    ∀ {T : ℕ} (pLow pHigh : Fin T → ℝ) {F G : (Fin T → ℝ) → ℝ},
      Continuous F → Continuous G →
      iteratedBoxIntegral pLow pHigh (fun p ↦ F p + G p) =
        iteratedBoxIntegral pLow pHigh F + iteratedBoxIntegral pLow pHigh G
  | 0, _, _, _, _, _, _ => rfl
  | T + 1, pLow, pHigh, F, G, hF, hG => by
      simp only [iteratedBoxIntegral_succ]
      have hcongr :
          (fun x : ℝ ↦ iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh)
            (fun p ↦ F (snocVec p x) + G (snocVec p x))) =
          fun x : ℝ ↦
            iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh) (fun p ↦ F (snocVec p x)) +
              iteratedBoxIntegral (Fin.init pLow) (Fin.init pHigh) (fun p ↦ G (snocVec p x)) := by
        ext x
        have hsnoc : Continuous (fun p : Fin T → ℝ ↦ snocVec p x) := by
          refine continuous_pi fun k ↦ ?_
          induction k using Fin.lastCases with
          | last =>
              have heq : (fun p : Fin T → ℝ ↦ snocVec p x (Fin.last T)) = fun _ ↦ x := by
                ext p; simp [snocVec]
              rw [heq]; exact continuous_const
          | cast i =>
              have heq : (fun p : Fin T → ℝ ↦ snocVec p x i.castSucc) = fun p ↦ p i := by
                ext p; simp [snocVec]
              rw [heq]; exact continuous_apply i
        exact iteratedBoxIntegral_add (Fin.init pLow) (Fin.init pHigh)
          (hF.comp hsnoc) (hG.comp hsnoc)
      rw [hcongr]
      exact intervalIntegral.integral_add
        ((continuous_iteratedBoxIntegral_snoc _ _ hF).intervalIntegrable _ _)
        ((continuous_iteratedBoxIntegral_snoc _ _ hG).intervalIntegrable _ _)

/-- Finite-sum linearity of `iteratedBoxIntegral` for continuous integrands. -/
theorem iteratedBoxIntegral_finset_sum {T : ℕ} {ι : Type*} (pLow pHigh : Fin T → ℝ)
    (s : Finset ι) (F : ι → (Fin T → ℝ) → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    iteratedBoxIntegral pLow pHigh (fun p ↦ ∑ i ∈ s, F i p) =
      ∑ i ∈ s, iteratedBoxIntegral pLow pHigh (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hzero : (fun _ : Fin T → ℝ ↦ (0 : ℝ)) = fun p ↦ (0 : ℝ) * (fun _ ↦ 0) p := by ext; simp
      rw [hzero, iteratedBoxIntegral_const_mul, zero_mul]
  | @insert a s ha ih =>
      have ha_cont : Continuous (F a) := hF a (Finset.mem_insert_self a s)
      have hs_cont : Continuous (fun p ↦ ∑ i ∈ s, F i p) := by
        have hsub : ∀ i ∈ s, Continuous (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
        fun_prop
      simp only [Finset.sum_insert ha]
      rw [iteratedBoxIntegral_add pLow pHigh ha_cont hs_cont,
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- Hyperrectangle box volume $\prod_{k \in \mathcal{T}} (\bar{p}^0_k - \underline{p}^0_k)$. -/
def boxVolume {T_idx : Type*} [Fintype T_idx] (pLow pHigh : T_idx → ℝ) : ℝ :=
  ∏ k : T_idx, (pHigh k - pLow k)

/-- Definitional equality for `boxVolume`. -/
lemma boxVolume_def {T_idx : Type*} [Fintype T_idx] (pLow pHigh : T_idx → ℝ) :
    boxVolume pLow pHigh = ∏ k : T_idx, (pHigh k - pLow k) := by rfl

/-- If `pLow k < pHigh k` for every `k`, then `0 < boxVolume pLow pHigh`. -/
theorem boxVolume_pos {T_idx : Type*} [Fintype T_idx] {pLow pHigh : T_idx → ℝ}
    (h : ∀ k, pLow k < pHigh k) : 0 < boxVolume pLow pHigh := by
  exact Finset.prod_pos fun k _ ↦ sub_pos.mpr (h k)

/-- If `pLow k ≤ pHigh k` for every `k`, then `0 ≤ boxVolume pLow pHigh`. -/
theorem boxVolume_nonneg {T_idx : Type*} [Fintype T_idx] {pLow pHigh : T_idx → ℝ}
    (h : ∀ k, pLow k ≤ pHigh k) : 0 ≤ boxVolume pLow pHigh := by
  exact Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (h k)

/-- Iterated box integral of a constant `c`. -/
@[simp]
theorem iteratedBoxIntegral_const {T : ℕ} (pLow pHigh : Fin T → ℝ) (c : ℝ) :
    iteratedBoxIntegral pLow pHigh (fun _ ↦ c) = c * ∏ k : Fin T, (pHigh k - pLow k) := by
  have heq : (fun _ : Fin T → ℝ ↦ c) = fun p : Fin T → ℝ ↦ c * ∏ _k : Fin T, (1 : ℝ) := by
    ext; simp
  rw [heq, iteratedBoxIntegral_const_mul,
    iteratedBoxIntegral_prod pLow pHigh (fun _ _ ↦ (1 : ℝ))]
  simp

/-- Iterated box integral of a single coordinate $p^0_i$. -/
theorem iteratedBoxIntegral_coord {T : ℕ} (pLow pHigh : Fin T → ℝ) (i : Fin T) :
    iteratedBoxIntegral pLow pHigh (fun p ↦ p i) =
      (1 / 2 : ℝ) * ((pHigh i) ^ 2 - (pLow i) ^ 2) *
        ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k) := by
  let φ : Fin T → ℝ → ℝ := fun k x ↦ if k = i then x else 1
  have hprod : (fun p : Fin T → ℝ ↦ p i) = fun p : Fin T → ℝ ↦ ∏ k : Fin T, φ k (p k) := by
    ext p; symm; rw [Finset.prod_eq_single i]
    · simp [φ]
    · intro k _ hki; simp [φ, hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hprod, iteratedBoxIntegral_prod pLow pHigh φ,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ x in (pLow k)..(pHigh k), φ k x)
      (Finset.mem_univ i)]
  have hi : (∫ x in (pLow i)..(pHigh i), φ i x) =
      (1 / 2 : ℝ) * ((pHigh i) ^ 2 - (pLow i) ^ 2) := by
    simp only [φ, ↓reduceIte, integral_id]; ring
  have hrest : (∏ k ∈ Finset.univ.erase i, ∫ x in (pLow k)..(pHigh k), φ k x) =
      ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [φ, (Finset.mem_erase.mp hk).1]
  rw [hi, hrest]

/-- Box-volume factored form of `iteratedBoxIntegral_coord`. -/
theorem iteratedBoxIntegral_coord_eq_boxVolume_mul {T : ℕ} (pLow pHigh : Fin T → ℝ) (i : Fin T) :
    iteratedBoxIntegral pLow pHigh (fun p ↦ p i) =
      (1 / 2 : ℝ) * boxVolume pLow pHigh * (pHigh i + pLow i) := by
  rw [iteratedBoxIntegral_coord, boxVolume_def,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ pHigh k - pLow k) (Finset.mem_univ i)]
  ring

/-- Iterated box integral of a squared coordinate $(p^0_i)^2$. -/
theorem iteratedBoxIntegral_coord_sq {T : ℕ} (pLow pHigh : Fin T → ℝ) (i : Fin T) :
    iteratedBoxIntegral pLow pHigh (fun p ↦ (p i) ^ 2) =
      (1 / 3 : ℝ) * ((pHigh i) ^ 3 - (pLow i) ^ 3) *
        ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k) := by
  let φ : Fin T → ℝ → ℝ := fun k x ↦ if k = i then x ^ 2 else 1
  have hprod : (fun p : Fin T → ℝ ↦ (p i) ^ 2) = fun p : Fin T → ℝ ↦ ∏ k : Fin T, φ k (p k) := by
    ext p; symm; rw [Finset.prod_eq_single i]
    · simp [φ]
    · intro k _ hki; simp [φ, hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hprod, iteratedBoxIntegral_prod pLow pHigh φ,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ x in (pLow k)..(pHigh k), φ k x)
      (Finset.mem_univ i)]
  have hi : (∫ x in (pLow i)..(pHigh i), φ i x) =
      (1 / 3 : ℝ) * ((pHigh i) ^ 3 - (pLow i) ^ 3) := by
    simp only [φ, ↓reduceIte, integral_pow]; ring
  have hrest : (∏ k ∈ Finset.univ.erase i, ∫ x in (pLow k)..(pHigh k), φ k x) =
      ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [φ, (Finset.mem_erase.mp hk).1]
  rw [hi, hrest]

/-- Box-volume factored form of `iteratedBoxIntegral_coord_sq`. -/
theorem iteratedBoxIntegral_coord_sq_eq_boxVolume_mul {T : ℕ} (pLow pHigh : Fin T → ℝ)
    (i : Fin T) :
    iteratedBoxIntegral pLow pHigh (fun p ↦ (p i) ^ 2) =
      (1 / 3 : ℝ) * boxVolume pLow pHigh *
        ((pHigh i) ^ 2 + pHigh i * pLow i + (pLow i) ^ 2) := by
  rw [iteratedBoxIntegral_coord_sq, boxVolume_def,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ pHigh k - pLow k) (Finset.mem_univ i)]
  ring

/-- Iterated box integral of a distinct-coordinate product $p^0_i p^0_j$ ($i \ne j$). -/
theorem iteratedBoxIntegral_coord_mul_of_ne {T : ℕ} (pLow pHigh : Fin T → ℝ)
    {i j : Fin T} (hij : i ≠ j) :
    iteratedBoxIntegral pLow pHigh (fun p ↦ p i * p j) =
      (1 / 4 : ℝ) * ((pHigh i) ^ 2 - (pLow i) ^ 2) * ((pHigh j) ^ 2 - (pLow j) ^ 2) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (pHigh k - pLow k) := by
  let φ : Fin T → ℝ → ℝ := fun k x ↦ if k = i then x else if k = j then x else 1
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hprod :
      (fun p : Fin T → ℝ ↦ p i * p j) = fun p : Fin T → ℝ ↦ ∏ k : Fin T, φ k (p k) := by
    ext p; symm
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ φ k (p k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ φ k (p k)) hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, φ k (p k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [φ, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    rw [hrest, mul_one]; simp [φ, hij.symm]
  rw [hprod, iteratedBoxIntegral_prod pLow pHigh φ,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ x in (pLow k)..(pHigh k), φ k x)
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ ∫ x in (pLow k)..(pHigh k), φ k x)
      hj_mem]
  have hi : (∫ x in (pLow i)..(pHigh i), φ i x) =
      (1 / 2 : ℝ) * ((pHigh i) ^ 2 - (pLow i) ^ 2) := by
    simp only [φ, ↓reduceIte, integral_id]; ring
  have hj : (∫ x in (pLow j)..(pHigh j), φ j x) =
      (1 / 2 : ℝ) * ((pHigh j) ^ 2 - (pLow j) ^ 2) := by
    simp only [φ, hij.symm, ↓reduceIte, integral_id]; ring
  have hrest :
      (∏ k ∈ (Finset.univ.erase i).erase j, ∫ x in (pLow k)..(pHigh k), φ k x) =
        ∏ k ∈ (Finset.univ.erase i).erase j, (pHigh k - pLow k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp [φ, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  rw [hi, hj, hrest]; ring

/-- Box-volume factored form of `iteratedBoxIntegral_coord_mul_of_ne`. -/
theorem iteratedBoxIntegral_coord_mul_of_ne_eq_boxVolume_mul {T : ℕ} (pLow pHigh : Fin T → ℝ)
    {i j : Fin T} (hij : i ≠ j) :
    iteratedBoxIntegral pLow pHigh (fun p ↦ p i * p j) =
      (1 / 4 : ℝ) * boxVolume pLow pHigh *
        ((pHigh i + pLow i) * (pHigh j + pLow j)) := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [iteratedBoxIntegral_coord_mul_of_ne pLow pHigh hij, boxVolume_def,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ pHigh k - pLow k) (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ pHigh k - pLow k) hj_mem]
  ring

end Papers.arxiv_2207_12685
