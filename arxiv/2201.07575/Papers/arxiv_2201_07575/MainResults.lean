module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhi Jaiswal, Thomas Berger, Nutan Kumar
   Tomar, "Partial impulse observability of linear descriptor systems", arXiv:2201.07575v1,
   https://arxiv.org/abs/2201.07575, DOI: https://doi.org/10.1016/j.sysconle.2022.105352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07575.DistSolutions
public import Papers.arxiv_2201_07575.KCFRankFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.TFAE
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Main Results: Theorem 1, Theorem 2, Lemma 4, and I-Observability Rank Criterion

This module completes the formalization of Jaiswal, Berger, and Tomar (`arXiv:2201.07575v1`):

- **Theorem 1** (, , `main.tex:270-408`): Characterization of
  partial impulse observability via the KCF block-Toeplitz kernel inclusion for all $l \ge n + 1$.
- **Theorem 2** (, `main.tex:540-581`): Full four-way equivalence of (a) partial
  impulse observability, (b) $\forall l \ge n + 1,\ \mathrm{rank}\,\mathcal{F}_l =
  \mathrm{rank}\,\mathcal{F}_{l,L}$, (c) $\mathrm{rank}\,\mathcal{F}_{n+1} =
  \mathrm{rank}\,\mathcal{F}_{n+1,L}$, and (d) $\mathcal{W}^*_{[\bar{E},\bar{A}]} \cap
  \bar{A}^{-1}(\mathrm{im}\,\bar{E}) \subseteq \ker L$.
- **Lemma 4** (, `main.tex:229-235`): Wong-sequence characterization of impulse
  observability (I-observability).
- **Equation (7)** (, `main.tex:195-197`): Algebraic rank criterion
  $\mathrm{rank}\begin{bmatrix} E & A \\ 0 & E \\ 0 & C \end{bmatrix} = n + \mathrm{rank}\,E$
  for I-observability.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_07575

open Matrix

/-! ### 1. Theorem 1 matrix (, `main.tex:272-290`) -/

/-- The block matrix appearing in Theorem 1 (, `main.tex:273-288`) for an output
matrix $M$ partitioned along the split KCF as $(M_1, M_2, M_f, M_\sigma, M_\eta)$:
for row $i \in \{0, \dots, l\}$, column $j \in \{0, \dots, l\}$ has $M_2$ on the diagonal
($i = j$), $M_1 A_1^{j - i - 1} A_2$ above the diagonal ($i < j$), and $0$ below; the final
column has $-M_\sigma J_\sigma^{i+1}$ for $i < l$ and $0$ for $i = l$. -/
def thm1Mat {K : Type*} [Ring K] {q mε pε nσ : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
    (Mσ : Matrix (Fin q) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (l : ℕ) :
    Matrix (Fin (l + 1) × Fin q) ((Fin (l + 1) × Fin pε) ⊕ Fin nσ) K :=
  fun ⟨i, a⟩ col ↦
    match col with
    | Sum.inl ⟨j, b⟩ =>
      if i.1 = j.1 then M₂ a b
      else if i.1 < j.1 then (M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) a b
      else 0
    | Sum.inr c =>
      if i.1 < l then -(Mσ * Jσ ^ (i.1 + 1)) a c else 0

theorem thm1Mat_def {K : Type*} [Ring K] {q mε pε nσ : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
    (Mσ : Matrix (Fin q) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (l : ℕ) :
    thm1Mat M₁ M₂ Mσ A₁ A₂ Jσ l =
      fun ⟨i, a⟩ col ↦
        match col with
        | Sum.inl ⟨j, b⟩ =>
          if i.1 = j.1 then M₂ a b
          else if i.1 < j.1 then (M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) a b
          else 0
        | Sum.inr c =>
          if i.1 < l then -(Mσ * Jσ ^ (i.1 + 1)) a c else 0 := by rfl

/-- Action of `thm1Mat` on a split vector `Sum.elim w v`. -/
theorem thm1Mat_mulVec {K : Type*} [CommRing K] {q mε pε nσ : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
    (Mσ : Matrix (Fin q) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (l : ℕ)
    (w : Fin (l + 1) × Fin pε → K) (v : Fin nσ → K) (i : Fin (l + 1)) (a : Fin q) :
    (thm1Mat M₁ M₂ Mσ A₁ A₂ Jσ l *ᵥ Sum.elim w v) (i, a) =
      (M₂ *ᵥ fun b ↦ w (i, b)) a +
      (∑ j : Fin (l + 1), if i.1 < j.1 then
        ((M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) *ᵥ fun b ↦ w (j, b)) a else 0) +
      (if i.1 < l then -((Mσ * Jσ ^ (i.1 + 1)) *ᵥ v) a else 0) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    thm1Mat_def, Fintype.sum_prod_type]
  have hL : ∑ j : Fin (l + 1), ∑ b : Fin pε,
      (if i.1 = j.1 then M₂ a b else if i.1 < j.1 then (M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) a b
        else 0) * w (j, b) =
      (∑ b : Fin pε, M₂ a b * w (i, b)) +
      ∑ j : Fin (l + 1), if i.1 < j.1 then
        ∑ b : Fin pε, (M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) a b * w (j, b) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∑ b : Fin pε,
        (if i.1 = i.1 then M₂ a b else if i.1 < i.1 then (M₁ * A₁ ^ (i.1 - i.1 - 1) * A₂) a b
          else 0) * w (i, b) = ∑ b : Fin pε, M₂ a b * w (i, b) := by simp
    rw [hdiag]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
    by_cases hlt : i.1 < j.1 <;> simp [hne, hlt]
  have hR : ∑ c : Fin nσ, (if i.1 < l then -(Mσ * Jσ ^ (i.1 + 1)) a c else 0) * v c =
      if i.1 < l then -(∑ c : Fin nσ, (Mσ * Jσ ^ (i.1 + 1)) a c * v c) else 0 := by
    by_cases hlt : i.1 < l
    · simp [hlt, Finset.sum_neg_distrib]
    · simp [hlt]
  rw [hL, hR]

/-- When $J_\sigma^{l+1} = 0$, the last column of `thm1Mat` evaluates uniformly to
$-(M_\sigma J_\sigma^{i+1}) v$ for all rows $i \in \mathrm{Fin}(l + 1)$ (including $i = l$). -/
theorem thm1Mat_mulVec_of_pow_eq_zero {K : Type*} [CommRing K] {q mε pε nσ : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
    (Mσ : Matrix (Fin q) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) {l : ℕ}
    (hJ : Jσ ^ (l + 1) = 0)
    (w : Fin (l + 1) × Fin pε → K) (v : Fin nσ → K) (i : Fin (l + 1)) (a : Fin q) :
    (thm1Mat M₁ M₂ Mσ A₁ A₂ Jσ l *ᵥ Sum.elim w v) (i, a) =
      (M₂ *ᵥ fun b ↦ w (i, b)) a +
      (∑ j : Fin (l + 1), if i.1 < j.1 then
        ((M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) *ᵥ fun b ↦ w (j, b)) a else 0) -
      ((Mσ * Jσ ^ (i.1 + 1)) *ᵥ v) a := by
  rw [thm1Mat_mulVec]
  by_cases hlt : i.1 < l
  · simp [hlt, sub_eq_add_neg]
  · have hi : i.1 = l := by omega
    simp [hi, hJ]

/-! ### 2. Theorem 1 (, `main.tex:270-408`) -/

private noncomputable def kcfDistBuild {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (x₁ : Fin mε → PwSmoothDistC) (x₂ : Fin pε → PwSmoothDistC)
    (xf : Fin nf → PwSmoothDistC) (xσ : Fin nσ → PwSmoothDistC)
    (xη : Fin nη → PwSmoothDistC) : Fin n → PwSmoothDistC :=
  fun j ↦ match (kcfColEquiv hε hn).symm j with
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl a))) => x₁ a
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr a))) => x₂ a
    | Sum.inl (Sum.inl (Sum.inr a)) => xf a
    | Sum.inl (Sum.inr a) => xσ a
    | Sum.inr a => xη a

private theorem kcfDistBuild_col1 {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (x₁ : Fin mε → PwSmoothDistC) (x₂ : Fin pε → PwSmoothDistC)
    (xf : Fin nf → PwSmoothDistC) (xσ : Fin nσ → PwSmoothDistC)
    (xη : Fin nη → PwSmoothDistC) (a : Fin mε) :
    kcfDistBuild hε hn x₁ x₂ xf xσ xη (kcfCol1 hε hn a) = x₁ a := by
  simp only [kcfDistBuild, ← kcfColEquiv_1 hε hn a, Equiv.symm_apply_apply]

private theorem kcfDistBuild_col2 {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (x₁ : Fin mε → PwSmoothDistC) (x₂ : Fin pε → PwSmoothDistC)
    (xf : Fin nf → PwSmoothDistC) (xσ : Fin nσ → PwSmoothDistC)
    (xη : Fin nη → PwSmoothDistC) (a : Fin pε) :
    kcfDistBuild hε hn x₁ x₂ xf xσ xη (kcfCol2 hε hn a) = x₂ a := by
  simp only [kcfDistBuild, ← kcfColEquiv_2 hε hn a, Equiv.symm_apply_apply]

private theorem kcfDistBuild_colF {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (x₁ : Fin mε → PwSmoothDistC) (x₂ : Fin pε → PwSmoothDistC)
    (xf : Fin nf → PwSmoothDistC) (xσ : Fin nσ → PwSmoothDistC)
    (xη : Fin nη → PwSmoothDistC) (a : Fin nf) :
    kcfDistBuild hε hn x₁ x₂ xf xσ xη (kcfColF hn a) = xf a := by
  simp only [kcfDistBuild, ← kcfColEquiv_F hε hn a, Equiv.symm_apply_apply]

private theorem kcfDistBuild_colSigma {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (x₁ : Fin mε → PwSmoothDistC) (x₂ : Fin pε → PwSmoothDistC)
    (xf : Fin nf → PwSmoothDistC) (xσ : Fin nσ → PwSmoothDistC)
    (xη : Fin nη → PwSmoothDistC) (a : Fin nσ) :
    kcfDistBuild hε hn x₁ x₂ xf xσ xη (kcfColSigma hn a) = xσ a := by
  simp only [kcfDistBuild, ← kcfColEquiv_Sigma hε hn a, Equiv.symm_apply_apply]

private theorem kcfDistBuild_colEta {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (x₁ : Fin mε → PwSmoothDistC) (x₂ : Fin pε → PwSmoothDistC)
    (xf : Fin nf → PwSmoothDistC) (xσ : Fin nσ → PwSmoothDistC)
    (xη : Fin nη → PwSmoothDistC) (a : Fin nη) :
    kcfDistBuild hε hn x₁ x₂ xf xσ xη (kcfColEta hn a) = xη a := by
  simp only [kcfDistBuild, ← kcfColEquiv_Eta hε hn a, Equiv.symm_apply_apply]

private theorem distVecC_impulse_kcf_decomp {q mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (M : Matrix (Fin q) (Fin n) ℂ) (x : Fin n → PwSmoothDistC)
    (a : Fin q) (t : ℝ) (r : ℕ) :
    (distVecC M x a).impulse t r =
      (kcfSub1 hε hn M *ᵥ fun j ↦ (x (kcfCol1 hε hn j)).impulse t r) a +
      (kcfSub2 hε hn M *ᵥ fun j ↦ (x (kcfCol2 hε hn j)).impulse t r) a +
      (kcfSubF hn M *ᵥ fun j ↦ (x (kcfColF hn j)).impulse t r) a +
      (kcfSubSigma hn M *ᵥ fun j ↦ (x (kcfColSigma hn j)).impulse t r) a +
      (kcfSubEta hn M *ᵥ fun j ↦ (x (kcfColEta hn j)).impulse t r) a := by
  rw [distVecC_impulse]
  simpa [Function.comp_def] using
    congrFun (mulVec_kcf_decomp hε hn M (fun j ↦ (x j).impulse t r)) a

private theorem pow_eq_zero_of_ge {m : ℕ} {K : Type*} [Ring K] {M : Matrix (Fin m) (Fin m) K}
    {h k : ℕ} (hM : M ^ h = 0) (hk : h ≤ k) : M ^ k = 0 := by
  rw [show k = h + (k - h) by omega, pow_add, hM, Matrix.zero_mul]

private theorem pow_card_eq_zero_of_pow_eq_zero {m : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin m) (Fin m) K} {h : ℕ} (hM : M ^ h = 0) : M ^ m = 0 := by
  have hpow : ∀ k : ℕ, M.mulVecLin ^ k = (M ^ k).mulVecLin := fun k ↦ by
    induction k with
    | zero => ext x; simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext x
      simp
  have hnil : IsNilpotent M.mulVecLin := ⟨h, by rw [hpow h, hM, Matrix.mulVecLin_zero]⟩
  have hcp : M.charpoly = Polynomial.X ^ m := by
    rw [← Matrix.charpoly_mulVecLin, hnil.charpoly_eq_X_pow_finrank, Module.finrank_fin_fun]
  have hae := Matrix.aeval_self_charpoly M
  rw [hcp, map_pow, Polynomial.aeval_X] at hae
  exact hae

private theorem sum_range_eq_sum_fin_gt {q mε pε : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) ℂ) (A₁ : Matrix (Fin mε) (Fin mε) ℂ)
    (A₂ : Matrix (Fin mε) (Fin pε) ℂ) {h₁ : ℕ} (hA₁ : A₁ ^ h₁ = 0)
    (l : ℕ) (w : Fin (l + 1) × Fin pε → ℂ) (i : Fin (l + 1)) (a : Fin q) :
    (M₁ *ᵥ fun c ↦ ∑ s ∈ Finset.range h₁,
      if h : i.1 + 1 + s ≤ l then
        ((A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b)) c else 0) a =
    ∑ j : Fin (l + 1), if i.1 < j.1 then
      ((M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) *ᵥ fun b ↦ w (j, b)) a else 0 := by
  have hvec : (fun c ↦ ∑ s ∈ Finset.range h₁,
      if h : i.1 + 1 + s ≤ l then
        ((A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b)) c else 0) =
      ∑ s ∈ Finset.range h₁, if h : i.1 + 1 + s ≤ l then
        (A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b) else 0 := by
    funext c; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  rw [hvec, mulVec_sum, Finset.sum_apply]
  have h1 : ∀ s ∈ Finset.range h₁,
      (M₁ *ᵥ if h : i.1 + 1 + s ≤ l then
        (A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b) else 0) a =
      if h : i.1 + 1 + s ≤ l then
        ((M₁ * A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b)) a else 0 := by
    intro s _
    split_ifs with h
    · rw [mulVec_mulVec, ← Matrix.mul_assoc]
    · simp
  rw [Finset.sum_congr rfl h1]
  have hLHS : ∑ s ∈ Finset.range h₁,
      (if h : i.1 + 1 + s ≤ l then
        ((M₁ * A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b)) a else 0) =
      ∑ s ∈ (Finset.range h₁).filter (fun s ↦ i.1 + 1 + s ≤ l),
        if h : i.1 + 1 + s ≤ l then
          ((M₁ * A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b)) a else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_
    have hgt : ¬ i.1 + 1 + s ≤ l := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hs, hle⟩)
    simp [hgt]
  have hRHS : (∑ j : Fin (l + 1), if i.1 < j.1 then
        ((M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) *ᵥ fun b ↦ w (j, b)) a else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (l + 1) ↦ i.1 < j.1 ∧ j.1 - i.1 - 1 < h₁),
        ((M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) *ᵥ fun b ↦ w (j, b)) a := by
    rw [← Finset.sum_filter]
    symm
    have hsub : Finset.univ.filter (fun j : Fin (l + 1) ↦ i.1 < j.1 ∧ j.1 - i.1 - 1 < h₁) ⊆
        Finset.univ.filter (fun j : Fin (l + 1) ↦ i.1 < j.1) :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    rw [Finset.sum_subset hsub]
    intro j hj hnot
    have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
    have hge : h₁ ≤ j.1 - i.1 - 1 := by
      by_contra hlt'
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, by omega⟩)
    rw [pow_eq_zero_of_ge hA₁ hge, Matrix.mul_zero, Matrix.zero_mul, zero_mulVec, Pi.zero_apply]
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun s hs ↦ ⟨i.1 + 1 + s, Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2⟩)
    (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun j hj ↦ ?_) (fun s hs ↦ ?_)
  · rcases Finset.mem_filter.mp hs with ⟨hsr, hle⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
    dsimp; have := Finset.mem_range.mp hsr; omega
  · have hv := congrArg Fin.val h; dsimp at hv; omega
  · rcases Finset.mem_filter.mp hj with ⟨_, hlt, hlt'⟩
    exact ⟨j.1 - i.1 - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', by omega⟩,
      Fin.ext (by dsimp; omega)⟩
  · have hle : i.1 + 1 + s ≤ l := (Finset.mem_filter.mp hs).2
    simp only [hle, ↓reduceDIte, show i.1 + 1 + s - i.1 - 1 = s by omega]

/-- Theorem 1, forward implication for a split-KCF system:
complex partial impulse observability implies the kernel inclusion  for every
$l \in \mathbb{N}$ such that $J_\sigma^{l+1} = 0$. -/
theorem theorem1_kcf_forward {mε pε nε nf nσ pη mη nη m n p r : ℕ}
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) ℂ) (A₂ : Matrix (Fin mε) (Fin pε) ℂ)
    (Jf : Matrix (Fin nf) (Fin nf) ℂ) (Jσ : Matrix (Fin nσ) (Fin nσ) ℂ)
    (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
    {h₁ h₂ : ℕ} (hA₁ : A₁ ^ h₁ = 0) (hJ₂ : Jσ ^ h₂ = 0)
    (C : Matrix (Fin p) (Fin n) ℂ) (L : Matrix (Fin r) (Fin n) ℂ)
    (hPIO : IsPartiallyImpulseObservableC
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) ℂ) 0) 1 Jσ
        (kroneckerEtaPencilE η hmη hnη))
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 (kroneckerEtaPencilA η hmη hnη)) C L)
    {l : ℕ} (hJl : Jσ ^ (l + 1) = 0) :
    LinearMap.ker (thm1Mat (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C)
        A₁ A₂ Jσ l).mulVecLin ≤
      LinearMap.ker (thm1Mat (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L)
        A₁ A₂ Jσ l).mulVecLin := by
  intro z hz
  let w : Fin (l + 1) × Fin pε → ℂ := z ∘ Sum.inl
  let v : Fin nσ → ℂ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim w v := funext fun x ↦ by cases x <;> rfl
  let w' : Fin (l + 1) → Fin pε → ℂ := fun k b ↦ w (k, b)
  have hA₁' : A₁ ^ (h₁ + 1) = 0 := pow_eq_zero_of_ge hA₁ (Nat.le_succ h₁)
  have hJ₂' : Jσ ^ (h₂ + 1) = 0 := pow_eq_zero_of_ge hJ₂ (Nat.le_succ h₂)
  let x : Fin n → PwSmoothDistC :=
    kcfDistBuild hε hn (s1ConstructX1 A₁ A₂ (h₁ + 1) l w') (s1ConstructX2 l w') 0
      (s3ConstructX Jσ (h₂ + 1) v) 0
  have hx_sat : SatisfiesDescriptorSysOnIciZeroC
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) ℂ) 0) 1 Jσ
        (kroneckerEtaPencilE η hmη hnη))
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 (kroneckerEtaPencilA η hmη hnη)) x := by
    rw [satisfiesDescriptorSysOnIciZeroC_blockDiag4_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [satisfiesDescriptorSysOnIciZeroC_horizCat_iff]
      have h1 : (fun j ↦ x (kcfCol1 hε hn j)) = s1ConstructX1 A₁ A₂ (h₁ + 1) l w' :=
        funext fun j ↦ kcfDistBuild_col1 _ _ _ _ _ _ _ j
      have h2 : (fun j ↦ x (kcfCol2 hε hn j)) = s1ConstructX2 l w' :=
        funext fun j ↦ kcfDistBuild_col2 _ _ _ _ _ _ _ j
      simp only [← kcfCol1_def, ← kcfCol2_def]
      change ∀ a : Fin mε, PwSmoothDistC.EqOnIciZero ((fun j ↦ x (kcfCol1 hε hn j)) a).deriv
        (distVecC A₁ (fun j ↦ x (kcfCol1 hε hn j)) a +
          distVecC A₂ (fun j ↦ x (kcfCol2 hε hn j)) a)
      rw [h1, h2]
      exact s1Construct_satisfies A₁ A₂ hA₁' l w'
    · rw [satisfiesDescriptorSysOnIciZeroC_iff]
      intro i
      have hf : (fun j ↦ x (kcfColF hn j)) = 0 :=
        funext fun j ↦ kcfDistBuild_colF _ _ _ _ _ _ _ j
      simp only [← kcfColF_def]
      change PwSmoothDistC.EqOnIciZero
        (distVecC 1 (fun j ↦ ((fun b ↦ x (kcfColF hn b)) j).deriv) i)
        (distVecC Jf (fun j ↦ x (kcfColF hn j)) i)
      rw [hf]
      simp only [Pi.zero_apply, PwSmoothDistC.deriv_zero]
      rw [show (fun _ : Fin nf ↦ (0 : PwSmoothDistC)) = 0 from rfl,
        distVecC_zero_vec, distVecC_zero_vec]
      exact PwSmoothDistC.EqOnIciZero.refl 0
    · have hσ : (fun j ↦ x (kcfColSigma hn j)) = s3ConstructX Jσ (h₂ + 1) v :=
        funext fun j ↦ kcfDistBuild_colSigma _ _ _ _ _ _ _ j
      simp only [← kcfColSigma_def]
      change SatisfiesDescriptorSysOnIciZeroC Jσ 1 (fun j ↦ x (kcfColSigma hn j))
      rw [hσ]
      exact s3ConstructX_satisfies Jσ hJ₂' v
    · rw [satisfiesDescriptorSysOnIciZeroC_iff]
      intro i
      have hη : (fun j ↦ x (kcfColEta hn j)) = 0 :=
        funext fun j ↦ kcfDistBuild_colEta _ _ _ _ _ _ _ j
      simp only [← kcfColEta_def]
      change PwSmoothDistC.EqOnIciZero
        (distVecC (kroneckerEtaPencilE η hmη hnη)
          (fun j ↦ ((fun b ↦ x (kcfColEta hn b)) j).deriv) i)
        (distVecC (kroneckerEtaPencilA η hmη hnη) (fun j ↦ x (kcfColEta hn j)) i)
      rw [hη]
      simp only [Pi.zero_apply, PwSmoothDistC.deriv_zero]
      rw [show (fun _ : Fin nη ↦ (0 : PwSmoothDistC)) = 0 from rfl,
        distVecC_zero_vec, distVecC_zero_vec]
      exact PwSmoothDistC.EqOnIciZero.refl 0
  have himp_pos : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin n) ℂ) {t : ℝ}, t > 0 →
      ∀ a : Fin q, ∀ k : ℕ, (distVecC M x a).impulse t k = 0 := by
    intro q M t ht a k
    rw [distVecC_impulse_kcf_decomp hε hn M x a t k]
    have h1 : (fun j ↦ (x (kcfCol1 hε hn j)).impulse t k) = 0 := funext fun j ↦ by
      simp [x, kcfDistBuild_col1, ht]
    have h2 : (fun j ↦ (x (kcfCol2 hε hn j)).impulse t k) = 0 := funext fun j ↦ by
      simp [x, kcfDistBuild_col2, ht]
    have hf : (fun j ↦ (x (kcfColF hn j)).impulse t k) = 0 := funext fun j ↦ by
      simp [x, kcfDistBuild_colF]
    have hσ : (fun j ↦ (x (kcfColSigma hn j)).impulse t k) = 0 := funext fun j ↦ by
      simp only [x, kcfDistBuild_colSigma, Pi.zero_apply]
      exact s3ConstructX_impulse_pos Jσ (h₂ + 1) v ht j k
    have hη : (fun j ↦ (x (kcfColEta hn j)).impulse t k) = 0 := funext fun j ↦ by
      simp [x, kcfDistBuild_colEta]
    rw [h1, h2, hf, hσ, hη]; simp
  have himp_zero_le : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin n) ℂ) (i : Fin (l + 1)) (a : Fin q),
      (distVecC M x a).impulse 0 i.1 =
        (thm1Mat (kcfSub1 hε hn M) (kcfSub2 hε hn M) (kcfSubSigma hn M)
          A₁ A₂ Jσ l *ᵥ z) (i, a) := by
    intro q M i a
    rw [hz_eq, thm1Mat_mulVec_of_pow_eq_zero _ _ _ _ _ _ hJl,
      distVecC_impulse_kcf_decomp hε hn M x a 0 i.1]
    have hf : (fun j ↦ (x (kcfColF hn j)).impulse 0 i.1) = 0 :=
      funext fun j ↦ by simp [x, kcfDistBuild_colF]
    have hη : (fun j ↦ (x (kcfColEta hn j)).impulse 0 i.1) = 0 :=
      funext fun j ↦ by simp [x, kcfDistBuild_colEta]
    have h2 : (fun j ↦ (x (kcfCol2 hε hn j)).impulse 0 i.1) = fun b ↦ w (i, b) :=
      funext fun b ↦ by
        simp only [x, kcfDistBuild_col2, s1ConstructX2_impulse_zero, Nat.le_of_lt_succ i.2,
          ↓reduceDIte, w']
    have hσ : (fun j ↦ (x (kcfColSigma hn j)).impulse 0 i.1) = -(Jσ ^ (i.1 + 1) *ᵥ v) :=
      funext fun c ↦ by
        simp only [x, kcfDistBuild_colSigma, s3ConstructX_impulse_zero Jσ hJ₂', Pi.neg_apply]
    have h1 : (kcfSub1 hε hn M *ᵥ fun j ↦ (x (kcfCol1 hε hn j)).impulse 0 i.1) a =
        ∑ j : Fin (l + 1), if i.1 < j.1 then
          ((kcfSub1 hε hn M * A₁ ^ (j.1 - i.1 - 1) * A₂) *ᵥ fun b ↦ w (j, b)) a else 0 := by
      have hx1 : (fun j ↦ (x (kcfCol1 hε hn j)).impulse 0 i.1) =
          fun c ↦ ∑ s ∈ Finset.range (h₁ + 1), if h : i.1 + 1 + s ≤ l then
            ((A₁ ^ s * A₂) *ᵥ fun b ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, b)) c else 0 :=
        funext fun c ↦ by simp only [x, kcfDistBuild_col1, s1ConstructX1_impulse_zero, w']
      rw [hx1]
      exact sum_range_eq_sum_fin_gt (kcfSub1 hε hn M) A₁ A₂ hA₁' l w i a
    rw [hf, hη, h2, hσ, h1, mulVec_zero, mulVec_zero, mulVec_neg, mulVec_mulVec]
    simp only [Pi.neg_apply, Pi.zero_apply, add_zero]; ring
  have himp_zero_gt : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin n) ℂ) {k : ℕ}, l < k →
      ∀ a : Fin q, (distVecC M x a).impulse 0 k = 0 := by
    intro q M k hk a
    rw [distVecC_impulse_kcf_decomp hε hn M x a 0 k]
    have h1 : (fun j ↦ (x (kcfCol1 hε hn j)).impulse 0 k) = 0 := funext fun c ↦ by
      simp only [x, kcfDistBuild_col1, s1ConstructX1_impulse_zero, Pi.zero_apply]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [show ¬ k + 1 + s ≤ l by omega]
    have h2 : (fun j ↦ (x (kcfCol2 hε hn j)).impulse 0 k) = 0 := funext fun b ↦ by
      simp [x, kcfDistBuild_col2, s1ConstructX2_impulse_zero, show ¬ k ≤ l by omega]
    have hf : (fun j ↦ (x (kcfColF hn j)).impulse 0 k) = 0 := funext fun j ↦ by
      simp [x, kcfDistBuild_colF]
    have hσ : (fun j ↦ (x (kcfColSigma hn j)).impulse 0 k) = 0 := funext fun c ↦ by
      simp only [x, kcfDistBuild_colSigma, s3ConstructX_impulse_zero Jσ hJ₂',
        pow_eq_zero_of_ge hJl (by omega : l + 1 ≤ k + 1), zero_mulVec, Pi.zero_apply, neg_zero]
    have hη : (fun j ↦ (x (kcfColEta hn j)).impulse 0 k) = 0 := funext fun j ↦ by
      simp [x, kcfDistBuild_colEta]
    rw [h1, h2, hf, hσ, hη]; simp
  have hy0 : ∀ t ≥ 0, ∀ a : Fin p, ∀ k : ℕ, (distVecC C x a).impulse t k = 0 := by
    intro t ht a k
    rcases lt_or_eq_of_le ht with hpos | rfl
    · exact himp_pos C hpos a k
    · by_cases hkl : k ≤ l
      · rw [show k = (⟨k, Nat.lt_succ_of_le hkl⟩ : Fin (l + 1)).1 from rfl,
          himp_zero_le C ⟨k, Nat.lt_succ_of_le hkl⟩ a]
        exact congrFun hz (⟨k, Nat.lt_succ_of_le hkl⟩, a)
      · exact himp_zero_gt C (by omega) a
  have hzL := (isPartiallyImpulseObservableC_def _ _ _ _).mp hPIO x hx_sat hy0 0 (le_refl 0)
  rw [LinearMap.mem_ker, mulVecLin_apply]
  ext ⟨i, a⟩
  rw [← himp_zero_le L i a]
  exact hzL a i.1

/-- Theorem 1, backward implication for a split-KCF system. -/
theorem theorem1_kcf_backward {mε pε nε nf nσ pη mη nη m n p r : ℕ}
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) ℂ) (A₂ : Matrix (Fin mε) (Fin pε) ℂ)
    (Jf : Matrix (Fin nf) (Fin nf) ℂ) (Jσ : Matrix (Fin nσ) (Fin nσ) ℂ)
    (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
    {h₁ h₂ : ℕ} (hA₁ : A₁ ^ h₁ = 0) (hJ₂ : Jσ ^ h₂ = 0)
    (C : Matrix (Fin p) (Fin n) ℂ) (L : Matrix (Fin r) (Fin n) ℂ)
    (hcond : ∀ l ≥ n + 1,
      LinearMap.ker (thm1Mat (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C)
          A₁ A₂ Jσ l).mulVecLin ≤
        LinearMap.ker (thm1Mat (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L)
          A₁ A₂ Jσ l).mulVecLin) :
    IsPartiallyImpulseObservableC
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) ℂ) 0) 1 Jσ
        (kroneckerEtaPencilE η hmη hnη))
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 (kroneckerEtaPencilA η hmη hnη)) C L := by
  rw [isPartiallyImpulseObservableC_def]
  intro x hx hy t ht a k
  rcases (satisfiesDescriptorSysOnIciZeroC_blockDiag4_iff hm hn _ _ _ _ _ _ _ _ x).mp hx with
    ⟨hxε, hxf, hxσ, hxη⟩
  have hx12 := (satisfiesDescriptorSysOnIciZeroC_horizCat_iff hε A₁ A₂ _).mp hxε
  have hf0 := s2_impulse_eq_zero Jf hxf t ht
  have hη0 := s4_solution_eq_zero η hmη hnη hxη
  have hσ_form := s3_solution_formula Jσ hJ₂ hxσ
  let v : Fin nσ → ℂ := if t = 0 then fun c ↦ (x (kcfColSigma hn c)).leftLimReg 0 else 0
  have hσ_at : ∀ m' : ℕ, (fun c ↦ (x (kcfColSigma hn c)).impulse t m') = -(Jσ ^ (m' + 1) *ᵥ v) := by
    intro m'
    by_cases ht0 : t = 0
    · subst ht0; simpa [v, kcfColSigma_def] using hσ_form.2.2 m'
    · have hpos : t > 0 := lt_of_le_of_ne ht (Ne.symm ht0)
      funext c; simp [v, ht0, hσ_form.2.1 t hpos c m', kcfColSigma_def]
  let N : ℕ := (Finset.univ : Finset (Fin pε)).sup
    (fun b ↦ Classical.choose ((x (kcfCol2 hε hn b)).impulse_finite t))
  have hN : ∀ b : Fin pε, ∀ m' ≥ N, (x (kcfCol2 hε hn b)).impulse t m' = 0 := fun b m' hm' ↦ by
    have hle : Classical.choose ((x (kcfCol2 hε hn b)).impulse_finite t) ≤ N :=
      Finset.le_sup (f := fun b ↦ Classical.choose ((x (kcfCol2 hε hn b)).impulse_finite t))
        (Finset.mem_univ b)
    exact Classical.choose_spec ((x (kcfCol2 hε hn b)).impulse_finite t) m' (le_trans hle hm')
  let l : ℕ := max (max (n + 1) N) k
  have hl_ge : l ≥ n + 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hl_N : N ≤ l := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_le : k ≤ l := le_max_right _ _
  have hJl : Jσ ^ (l + 1) = 0 := pow_eq_zero_of_ge (pow_card_eq_zero_of_pow_eq_zero hJ₂) (by omega)
  let w : Fin (l + 1) × Fin pε → ℂ := fun ⟨j, b⟩ ↦ (x (kcfCol2 hε hn b)).impulse t j.1
  have himp_eq : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin n) ℂ) (i : Fin (l + 1)) (b : Fin q),
      (distVecC M x b).impulse t i.1 =
        (thm1Mat (kcfSub1 hε hn M) (kcfSub2 hε hn M) (kcfSubSigma hn M) A₁ A₂ Jσ l *ᵥ
          Sum.elim w v) (i, b) := by
    intro q M i b
    rw [thm1Mat_mulVec_of_pow_eq_zero _ _ _ _ _ _ hJl,
      distVecC_impulse_kcf_decomp hε hn M x b t i.1]
    have hfv : (fun j ↦ (x (kcfColF hn j)).impulse t i.1) = 0 :=
      funext fun j ↦ by simpa [kcfColF_def] using hf0 j i.1
    have hηv : (fun j ↦ (x (kcfColEta hn j)).impulse t i.1) = 0 :=
      funext fun j ↦ by
        simpa [kcfColEta_def] using
          ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (hη0 j)).2 t ht i.1
    have h1v : (fun c ↦ (x (kcfCol1 hε hn c)).impulse t i.1) =
        fun c ↦ ∑ s ∈ Finset.range h₁, if h : i.1 + 1 + s ≤ l then
          ((A₁ ^ s * A₂) *ᵥ fun d ↦ w (⟨i.1 + 1 + s, Nat.lt_succ_of_le h⟩, d)) c else 0 := by
      have hx12' : ∀ j : Fin mε, PwSmoothDistC.EqOnIciZero (x (kcfCol1 hε hn j)).deriv
          (distVecC A₁ (fun b ↦ x (kcfCol1 hε hn b)) j +
            distVecC A₂ (fun b ↦ x (kcfCol2 hε hn b)) j) := by
        simpa only [← kcfCol1_def, ← kcfCol2_def] using hx12
      have hs1 := s1_impulse_eq A₁ A₂ hA₁ hx12' ht i.1
      funext c
      have hc := congrFun hs1 c
      simp only [Finset.sum_apply] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hle : i.1 + 1 + s ≤ l
      · simp [hle, w]
      · have hzero : (fun d ↦ (x (kcfCol2 hε hn d)).impulse t (i.1 + 1 + s)) = 0 :=
          funext fun d ↦ hN d _ (by omega)
        simp [hle, hzero]
    rw [hfv, hηv, hσ_at i.1, h1v,
      sum_range_eq_sum_fin_gt (kcfSub1 hε hn M) A₁ A₂ hA₁ l w i b,
      mulVec_zero, mulVec_zero, mulVec_neg, mulVec_mulVec]
    simp only [Pi.neg_apply, Pi.zero_apply, add_zero, w]; ring
  have hkerC : Sum.elim w v ∈ LinearMap.ker
      (thm1Mat (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ l).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext ⟨i, b⟩
    rw [← himp_eq C i b]
    exact hy t ht b i.1
  have hkerL := hcond l hl_ge hkerC
  rw [LinearMap.mem_ker, mulVecLin_apply] at hkerL
  have hLk := congrFun hkerL (⟨k, Nat.lt_succ_of_le hk_le⟩, a)
  rw [← himp_eq L ⟨k, Nat.lt_succ_of_le hk_le⟩ a] at hLk
  exact hLk

/-- **Theorem 1** (, , `main.tex:270-408`): for any real descriptor
system $(E, A, C, L)$ and any split-KCF transformation $(P, Q)$ of $(\lambda E - A)$,
$(E, A, C)$ is partially impulse observable with respect to $L$ if and only if the kernel
inclusion  holds for all $l \ge n + 1$. -/
theorem theorem1 {m n p r mε pε nε nf nσ pη mη nη : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ)
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) ℂ) (A₂ : Matrix (Fin mε) (Fin pε) ℂ)
    (Jf : Matrix (Fin nf) (Fin nf) ℂ) (Jσ : Matrix (Fin nσ) (Fin nσ) ℂ)
    (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
    {h₁ h₂ : ℕ} (hA₁ : A₁ ^ h₁ = 0) (hJ₂ : Jσ ^ h₂ = 0)
    (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hE : P * E.map Complex.ofReal * Q = blockDiag4 hm hn
      (horizCat hε (1 : Matrix (Fin mε) (Fin mε) ℂ) 0) 1 Jσ (kroneckerEtaPencilE η hmη hnη))
    (hA : P * A.map Complex.ofReal * Q = blockDiag4 hm hn
      (horizCat hε A₁ A₂) Jf 1 (kroneckerEtaPencilA η hmη hnη)) :
    IsPartiallyImpulseObservable E A C L ↔
      ∀ l ≥ n + 1,
        LinearMap.ker (thm1Mat (kcfSub1 hε hn (C.map Complex.ofReal * Q))
            (kcfSub2 hε hn (C.map Complex.ofReal * Q))
            (kcfSubSigma hn (C.map Complex.ofReal * Q)) A₁ A₂ Jσ l).mulVecLin ≤
          LinearMap.ker (thm1Mat (kcfSub1 hε hn (L.map Complex.ofReal * Q))
            (kcfSub2 hε hn (L.map Complex.ofReal * Q))
            (kcfSubSigma hn (L.map Complex.ofReal * Q)) A₁ A₂ Jσ l).mulVecLin := by
  rw [isPartiallyImpulseObservable_iff_complex,
    isPartiallyImpulseObservableC_iff_strictEquiv _ _ _ _ P Q hP hQ, hE, hA]
  exact ⟨fun hPIO l hl ↦ theorem1_kcf_forward hε hm hn A₁ A₂ Jf Jσ η hmη hnη hA₁ hJ₂ _ _ hPIO
      (pow_eq_zero_of_ge (pow_card_eq_zero_of_pow_eq_zero hJ₂) (by omega)),
    theorem1_kcf_backward hε hm hn A₁ A₂ Jf Jσ η hmη hnη hA₁ hJ₂ _ _⟩

/-- **Theorem 1** (, , `main.tex:270-291`), existential KCF form:
for any descriptor system $(E, A, C, L)$, there exists a split Kronecker canonical form
decomposition of $(\lambda E - A)$ such that $(E, A, C)$ is partially impulse observable with
respect to $L$ if and only if the kernel inclusion  holds for all $l \ge n + 1$. -/
theorem theorem1_exists {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    ∃ (pε mε nε nf nσ pf pσ pη mη nη : ℕ)
      (hε : mε + pε = nε)
      (rf : Fin pf → ℕ) (μf : Fin pf → ℂ) (hsum_f : ∑ i, rf i = nf)
      (rσ : Fin pσ → ℕ) (hsum_σ : ∑ i, rσ i = nσ)
      (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
      (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
      (A₁ : Matrix (Fin mε) (Fin mε) ℂ) (A₂ : Matrix (Fin mε) (Fin pε) ℂ)
      (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      A₁ ^ mε = 0 ∧ (jordanNormalMatrix (R := ℂ) rσ (fun _ ↦ 0) hsum_σ) ^ nσ = 0 ∧
      IsUnit P ∧ IsUnit Q ∧
      P * E.map Complex.ofReal * Q = blockDiag4 hm hn
        (horizCat hε (1 : Matrix (Fin mε) (Fin mε) ℂ) 0)
        (1 : Matrix (Fin nf) (Fin nf) ℂ)
        (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
        (kroneckerEtaPencilE η hmη hnη) ∧
      P * A.map Complex.ofReal * Q = blockDiag4 hm hn
        (horizCat hε A₁ A₂)
        (jordanNormalMatrix rf μf hsum_f)
        (1 : Matrix (Fin nσ) (Fin nσ) ℂ)
        (kroneckerEtaPencilA η hmη hnη) ∧
      (IsPartiallyImpulseObservable E A C L ↔
        ∀ l ≥ n + 1,
          LinearMap.ker (thm1Mat (kcfSub1 hε hn (C.map Complex.ofReal * Q))
              (kcfSub2 hε hn (C.map Complex.ofReal * Q))
              (kcfSubSigma hn (C.map Complex.ofReal * Q))
              A₁ A₂ (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) l).mulVecLin ≤
            LinearMap.ker (thm1Mat (kcfSub1 hε hn (L.map Complex.ofReal * Q))
              (kcfSub2 hε hn (L.map Complex.ofReal * Q))
              (kcfSubSigma hn (L.map Complex.ofReal * Q))
              A₁ A₂ (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) l).mulVecLin) := by
  obtain ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, hε, rf, μf, hsum_f, rσ, hsum_σ, η, hmη, hnη,
    hm, hn, A₁, A₂, P, Q, hA₁, hJσ, hP, hQ, hE, hA⟩ :=
    exists_split_kroneckerCanonicalForm (E.map Complex.ofReal) (A.map Complex.ofReal)
  exact ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, hε, rf, μf, hsum_f, rσ, hsum_σ, η, hmη, hnη,
    hm, hn, A₁, A₂, P, Q, hA₁, hJσ, hP, hQ, hE, hA,
    theorem1 E A C L hε hm hn A₁ A₂ (jordanNormalMatrix rf μf hsum_f)
      (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) η hmη hnη hA₁ hJσ P Q hP hQ hE hA⟩

/-! ### 3. Equivalence of  and , and Theorem 2 -/

/-- When $J_\sigma^{k+1} = 0$, the reduced KCF kernel inclusion  at $l = k + 2$
is equivalent to the Theorem 1 kernel inclusion  at index $k$. -/
theorem kcfRedC_ker_le_iff_thm1Mat_ker_le {K : Type*} [Field K] {p r mε pε nσ : ℕ}
    (C₁ : Matrix (Fin p) (Fin mε) K) (C₂ : Matrix (Fin p) (Fin pε) K)
    (Cσ : Matrix (Fin p) (Fin nσ) K)
    (L₁ : Matrix (Fin r) (Fin mε) K) (L₂ : Matrix (Fin r) (Fin pε) K)
    (Lσ : Matrix (Fin r) (Fin nσ) K)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jσ : Matrix (Fin nσ) (Fin nσ) K) {k : ℕ} (hJ : Jσ ^ (k + 1) = 0) :
    (LinearMap.ker (kcfRedC C₁ C₂ Cσ A₁ A₂ Jσ (k + 1)).mulVecLin ≤
      LinearMap.ker (kcfRedUpper L₁ L₂ Lσ A₁ A₂ Jσ (k + 1)).mulVecLin) ↔
    (LinearMap.ker (thm1Mat C₁ C₂ Cσ A₁ A₂ Jσ k).mulVecLin ≤
      LinearMap.ker (thm1Mat L₁ L₂ Lσ A₁ A₂ Jσ k).mulVecLin) := by
  have hJ2 : Jσ ^ (k + 2) = 0 := pow_eq_zero_of_ge hJ (Nat.le_succ _)
  have hmul : ∀ {q : ℕ} (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
      (Mσ : Matrix (Fin q) (Fin nσ) K) (w : Fin (k + 1) × Fin pε → K) (v : Fin nσ → K),
      kcfRedUpper M₁ M₂ Mσ A₁ A₂ Jσ (k + 1) *ᵥ Sum.elim (-v) w =
        thm1Mat M₁ M₂ Mσ A₁ A₂ Jσ k *ᵥ Sum.elim w v := by
    intro q M₁ M₂ Mσ w v
    ext ⟨i, a⟩
    rw [kcfRedUpper_mulVec, thm1Mat_mulVec_of_pow_eq_zero _ _ _ _ _ _ hJ, mulVec_neg, Pi.neg_apply]
    ring
  constructor
  · intro h z hz
    let w := z ∘ Sum.inl
    let v := z ∘ Sum.inr
    have hz_eq : z = Sum.elim w v := funext fun x ↦ by cases x <;> rfl
    rw [hz_eq] at hz ⊢
    have hmem : Sum.elim (-v) w ∈ LinearMap.ker (kcfRedC C₁ C₂ Cσ A₁ A₂ Jσ (k + 1)).mulVecLin := by
      rw [mem_ker_kcfRedC_iff]
      refine ⟨by rw [hmul]; exact hz, ?_⟩
      change Jσ ^ (k + 2) *ᵥ (-v) = 0
      rw [hJ2, zero_mulVec]
    have hL := h hmem
    rw [LinearMap.mem_ker, mulVecLin_apply] at hL ⊢
    rwa [← hmul]
  · intro h z hz
    let u := z ∘ Sum.inl
    let w := z ∘ Sum.inr
    have hz_eq : z = Sum.elim u w := funext fun x ↦ by cases x <;> rfl
    rw [hz_eq] at hz ⊢
    have hC := ((mem_ker_kcfRedC_iff _ _ _ _ _ _ _ _).mp hz).1
    have hmem : Sum.elim w (-u) ∈ LinearMap.ker (thm1Mat C₁ C₂ Cσ A₁ A₂ Jσ k).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← hmul, neg_neg]
      exact hC
    have hL := h hmem
    rw [LinearMap.mem_ker, mulVecLin_apply, ← hmul, neg_neg] at hL
    exact hL

/-- Theorem 2, equivalence `(a) ↔ (b)` (, `main.tex:540-551`):
$(E, A, C)$ is partially impulse observable with respect to $L$ if and only if
$\mathrm{rank}\,\mathcal{F}_l = \mathrm{rank}\,\mathcal{F}_{l,L}$ for all $l \ge n + 1$. -/
theorem isPartiallyImpulseObservable_iff_forall_rank_blockMatF {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C L ↔
      ∀ l ≥ n + 1, (blockMatF E A C l).rank = (blockMatFL E A C L l).rank := by
  by_cases hn0 : n = 0
  · subst hn0
    constructor
    · intro _ l _
      have h1le := LinearMap.finrank_range_le (blockMatF E A C l).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at h1le
      simp only [Fintype.card_prod, Fintype.card_fin, mul_zero] at h1le
      have h1 : (blockMatF E A C l).rank = 0 := Nat.eq_zero_of_le_zero h1le
      have h2le := LinearMap.finrank_range_le (blockMatFL E A C L l).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at h2le
      simp only [Fintype.card_prod, Fintype.card_fin, mul_zero] at h2le
      have h2 : (blockMatFL E A C L l).rank = 0 := Nat.eq_zero_of_le_zero h2le
      rw [h1, h2]
    · intro _
      rw [isPartiallyImpulseObservable_iff_forall_sol]
      intro x _ _ t _ a
      ext k; simp [distVec_def]
  · obtain ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, hε, rf, μf, hsum_f, rσ, hsum_σ, η, hmη, hnη,
      hm, hn, A₁, A₂, P, Q, hA₁, hJσ, hP, hQ, hE, hA⟩ :=
      exists_split_kroneckerCanonicalForm (E.map Complex.ofReal) (A.map Complex.ofReal)
    let Jf := jordanNormalMatrix (R := ℂ) rf μf hsum_f
    let Jσ := jordanNormalMatrix (R := ℂ) rσ (fun _ ↦ 0) hsum_σ
    let CQ := C.map Complex.ofReal * Q
    let LQ := L.map Complex.ofReal * Q
    let Ek := blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) ℂ) 0) 1 Jσ
      (kroneckerEtaPencilE η hmη hnη)
    let Ak := blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 (kroneckerEtaPencilA η hmη hnη)
    have hEη : LinearMap.ker (kroneckerEtaPencilE (R := ℂ) η hmη hnη).mulVecLin = ⊥ :=
      ker_kroneckerEtaPencilE_eq_bot η hmη hnη
    have hPIO_eq : IsPartiallyImpulseObservable E A C L ↔
        IsPartiallyImpulseObservableC Ek Ak CQ LQ := by
      rw [isPartiallyImpulseObservable_iff_complex,
        isPartiallyImpulseObservableC_iff_strictEquiv _ _ _ _ P Q hP hQ, hE, hA]
    have hrank_eq : ∀ l : ℕ,
        ((blockMatF E A C l).rank = (blockMatFL E A C L l).rank) ↔
        ((blockMatF Ek Ak CQ l).rank = (blockMatFL Ek Ak CQ LQ l).rank) := fun l ↦ by
      rw [← rank_blockMatF_map_complex, ← rank_blockMatFL_map_complex,
        ← rank_blockMatF_strictEquiv _ _ _ l P Q hP hQ,
        ← rank_blockMatFL_strictEquiv _ _ _ _ l P Q hP hQ, hE, hA]
    rw [hPIO_eq]
    constructor
    · intro hPIO l hl
      rw [hrank_eq l]
      have hl2 : l = (l - 2 + 1) + 1 := by omega
      rw [hl2, rank_blockMatF_eq_rank_blockMatFL_kcf_iff
        hε hm hn A₁ A₂ Jf Jσ _ _ hEη CQ LQ (l - 2 + 1)]
      have hJ : Jσ ^ (l - 2 + 1) = 0 := pow_eq_zero_of_ge hJσ (by omega)
      rw [kcfRedC_ker_le_iff_thm1Mat_ker_le _ _ _ _ _ _ _ _ _ hJ]
      exact theorem1_kcf_forward hε hm hn A₁ A₂ Jf Jσ η hmη hnη hA₁ hJσ CQ LQ hPIO hJ
    · intro hall
      refine theorem1_kcf_backward hε hm hn A₁ A₂ Jf Jσ η hmη hnη hA₁ hJσ CQ LQ ?_
      intro l hl
      have hJ : Jσ ^ (l + 1) = 0 := pow_eq_zero_of_ge hJσ (by omega)
      rw [← kcfRedC_ker_le_iff_thm1Mat_ker_le _ _ _ _ _ _ _ _ _ hJ,
        ← rank_blockMatF_eq_rank_blockMatFL_kcf_iff hε hm hn A₁ A₂ Jf Jσ _ _ hEη CQ LQ (l + 1),
        ← hrank_eq (l + 2)]
      exact hall (l + 2) (by omega)

/-- **Theorem 2** (, `main.tex:540-581`): For any linear descriptor system
$(E, A, C, L)$, the following four statements are equivalent:
- `(a)` $(E, A, C)$ is partially impulse observable with respect to $L$;
- `(b)` $\forall l \ge n + 1,\ \mathrm{rank}\,\mathcal{F}_l = \mathrm{rank}\,\mathcal{F}_{l,L}$;
- `(c)` $\mathrm{rank}\,\mathcal{F}_{n+1} = \mathrm{rank}\,\mathcal{F}_{n+1,L}$;
- `(d)` $\mathcal{W}^*_{[\bar{E},\bar{A}]} \cap \bar{A}^{-1}(\mathrm{im}\,\bar{E}) \subseteq
  \ker L$. -/
theorem theorem2 {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    (IsPartiallyImpulseObservable E A C L ↔
      ∀ l ≥ n + 1, (blockMatF E A C l).rank = (blockMatFL E A C L l).rank) ∧
    ((∀ l ≥ n + 1, (blockMatF E A C l).rank = (blockMatFL E A C L l).rank) ↔
      (blockMatF E A C (n + 1)).rank = (blockMatFL E A C L (n + 1)).rank) ∧
    ((blockMatF E A C (n + 1)).rank = (blockMatFL E A C L (n + 1)).rank ↔
      WongCondition E A C L) :=
  ⟨isPartiallyImpulseObservable_iff_forall_rank_blockMatF E A C L,
    rank_blockMatF_forall_iff_succ_iff_wongCondition E A C L⟩

/-- `List.TFAE` formulation of Theorem 2 (, `main.tex:540-581`). -/
theorem theorem2_tfae {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    List.TFAE
      [ IsPartiallyImpulseObservable E A C L
      , ∀ l ≥ n + 1, (blockMatF E A C l).rank = (blockMatFL E A C L l).rank
      , (blockMatF E A C (n + 1)).rank = (blockMatFL E A C L (n + 1)).rank
      , WongCondition E A C L
      ] := by
  have h := theorem2 E A C L
  tfae_have 1 ↔ 2 := h.1
  tfae_have 2 ↔ 3 := h.2.1
  tfae_have 3 ↔ 4 := h.2.2
  tfae_finish

/-- Theorem 2 `(a) ↔ (c)`: partial impulse observability is equivalent to
$\mathrm{rank}\,\mathcal{F}_{n+1} = \mathrm{rank}\,\mathcal{F}_{n+1,L}$. -/
theorem isPartiallyImpulseObservable_iff_rank_blockMatF_succ {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C L ↔
      (blockMatF E A C (n + 1)).rank = (blockMatFL E A C L (n + 1)).rank :=
  (theorem2 E A C L).1.trans (theorem2 E A C L).2.1

/-- Theorem 2 `(a) ↔ (d)`: partial impulse observability is equivalent to the Wong-sequence
inclusion $\mathcal{W}^*_{[\bar{E},\bar{A}]} \cap \bar{A}^{-1}(\mathrm{im}\,\bar{E}) \subseteq
\ker L$. -/
theorem isPartiallyImpulseObservable_iff_wongCondition {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C L ↔ WongCondition E A C L :=
  (isPartiallyImpulseObservable_iff_rank_blockMatF_succ E A C L).trans (theorem2 E A C L).2.2

/-! ### 4. Lemma 4 and I-observability rank criterion -/

/-- **Lemma 4** (, `main.tex:229-235`): The triple $(E, A, C)$ is impulse observable
(I-observable) if and only if
$\mathcal{W}^*_{[\bar{E},\bar{A}]} \cap \bar{A}^{-1}(\mathrm{im}\,\bar{E}) = \{0\}$. -/
theorem lemma4_isImpulseObservable_iff_wong {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    IsImpulseObservable E A C ↔
      wongLimit (barE (p := p) E) (barA A C) ⊓
        (LinearMap.range (barE (p := p) E).mulVecLin).comap (barA A C).mulVecLin = ⊥ := by
  rw [← isPartiallyImpulseObservable_one_iff, isPartiallyImpulseObservable_iff_wongCondition,
    wongCondition_one_iff]

private theorem rank_blockMatFL_one_two {K : Type*} [Field K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    (blockMatFL E A C (1 : Matrix (Fin n) (Fin n) K) 2).rank = n + E.rank := by
  have hker_iff : ∀ v : Fin 2 × Fin n → K,
      v ∈ LinearMap.ker (blockMatFL E A C (1 : Matrix (Fin n) (Fin n) K) 2).mulVecLin ↔
        (fun b ↦ v (0, b)) ∈ LinearMap.ker E.mulVecLin ∧ (fun b ↦ v (1, b)) = 0 := by
    intro v
    rw [blockMatFL_def, mem_ker_blockBidiag]
    constructor
    · intro hv
      have h0 := hv 0
      have hlt : (0 : Fin 2).1 + 1 < 2 := by decide
      simp only [hlt, ↓reduceDIte] at h0
      have hv1 : (fun b ↦ v (1, b)) = 0 := by
        ext a
        simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congrFun h0 (Sum.inr a)
      refine ⟨?_, hv1⟩
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext a
      have ha := congrFun h0 (Sum.inl (Sum.inl a))
      simp only [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec, Pi.add_apply,
        Sum.elim_inl, Pi.zero_apply] at ha
      have h1' : (⟨(0 : Fin 2).1 + 1, hlt⟩ : Fin 2) = 1 := rfl
      rw [h1', hv1, mulVec_zero, Pi.zero_apply, add_zero] at ha
      exact ha
    · rintro ⟨hv0, hv1⟩ i
      fin_cases i
      · change if h : (0 : Fin 2).1 + 1 < 2 then
            barE₁ E *ᵥ (fun b ↦ v (0, b)) +
              barA₁ A C 1 *ᵥ (fun b ↦ v (⟨(0 : Fin 2).1 + 1, h⟩, b)) = 0
          else barE₁ E *ᵥ (fun b ↦ v (0, b)) = 0
        split_ifs with hlt
        · have h1' : (⟨(0 : Fin 2).1 + 1, hlt⟩ : Fin 2) = 1 := rfl
          rw [h1', hv1, mulVec_zero, add_zero]
          ext a
          rcases a with (a | a) | a
          · simpa [barE₁_def, barE_def, Matrix.fromRows_mulVec] using congrFun hv0 a
          · simp [barE₁_def, barE_def, Matrix.fromRows_mulVec]
          · simp [barE₁_def, Matrix.fromRows_mulVec]
        · exfalso; revert hlt; decide
      · change if h : (1 : Fin 2).1 + 1 < 2 then
            barE₁ E *ᵥ (fun b ↦ v (1, b)) +
              barA₁ A C 1 *ᵥ (fun b ↦ v (⟨(1 : Fin 2).1 + 1, h⟩, b)) = 0
          else barE₁ E *ᵥ (fun b ↦ v (1, b)) = 0
        split_ifs with hnot
        · exfalso; revert hnot; decide
        · rw [hv1, mulVec_zero]
  let e : LinearMap.ker (blockMatFL E A C (1 : Matrix (Fin n) (Fin n) K) 2).mulVecLin ≃ₗ[K]
      LinearMap.ker E.mulVecLin :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨fun b ↦ v (0, b), ((hker_iff v).mp hv).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨u, hu⟩ ↦ ⟨fun ⟨i, b⟩ ↦ if i = 0 then u b else 0,
        (hker_iff _).mpr ⟨by simpa using hu, by ext b; simp⟩⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun ⟨i, b⟩ ↦ by
        fin_cases i
        · simp
        · simp [congrFun ((hker_iff v).mp hv).2 b]
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext <| funext fun b ↦ by simp }
  have hrnFL := LinearMap.finrank_range_add_finrank_ker
    (blockMatFL E A C (1 : Matrix (Fin n) (Fin n) K) 2).mulVecLin
  have hrnE := LinearMap.finrank_range_add_finrank_ker E.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrnFL
  rw [Module.finrank_fin_fun] at hrnE
  have hk := e.finrank_eq
  change (blockMatFL E A C (1 : Matrix (Fin n) (Fin n) K) 2).rank +
      Module.finrank K (LinearMap.ker (blockMatFL E A C 1 2).mulVecLin) = 2 * n at hrnFL
  change E.rank + Module.finrank K (LinearMap.ker E.mulVecLin) = n at hrnE
  omega

/-- Equation (7) (, `main.tex:195-197`), block-bidiagonal form:
$(E, A, C)$ is impulse observable (I-observable) if and only if
$\mathrm{rank}\,\mathcal{F}_2 = n + \mathrm{rank}\,E$. -/
theorem isImpulseObservable_iff_rank_blockMatF_two {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    IsImpulseObservable E A C ↔ (blockMatF E A C 2).rank = n + E.rank := by
  rw [← isPartiallyImpulseObservable_one_iff, isPartiallyImpulseObservable_iff_wongCondition,
    ← rank_blockMatFL_one_two (K := ℝ) E A C]
  constructor
  · intro hW
    exact rank_blockMatF_eq_of_wongCondition hW 2
  · intro hrank
    have hker2 := (rank_blockMatF_eq_rank_blockMatFL_iff_ker E A C 1 2).mp hrank
    have hW1 : wongSeq (barE (p := p) E) (barA A C) 1 ⊓
        (LinearMap.range (barE (p := p) E).mulVecLin).comap (barA A C).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      rintro v₁ ⟨hv₁, ⟨v₀, hv₀⟩⟩
      rw [wongSeq_one] at hv₁
      have hv₁ : barE (p := p) E *ᵥ v₁ = 0 := hv₁
      have hv₀ : barE (p := p) E *ᵥ v₀ = barA A C *ᵥ v₁ := hv₀
      let v : Fin 2 × Fin n → ℝ := fun ⟨i, b⟩ ↦ if i = 0 then -v₀ b else v₁ b
      have hv_mem : v ∈ LinearMap.ker (blockMatF E A C 2).mulVecLin := by
        rw [blockMatF_def, mem_ker_blockBidiag]
        intro i; fin_cases i <;> dsimp
        · change barE (p := p) E *ᵥ (-v₀) + barA A C *ᵥ v₁ = 0
          rw [mulVec_neg, hv₀, neg_add_cancel]
        · exact hv₁
      have h1 := hker2 v hv_mem 1 (by decide)
      simpa [v] using h1
    have hstab : wongSeq (barE (p := p) E) (barA A C) 2 =
        wongSeq (barE (p := p) E) (barA A C) 1 := by
      refine le_antisymm ?_ (wongSeq_mono _ _ (by decide))
      intro x hx
      rw [wongSeq_succ, Submodule.mem_comap, Submodule.mem_map] at hx
      rcases hx with ⟨w, hw, hEq⟩
      have hw0 : w = 0 := by
        have hmem : w ∈ wongSeq (barE (p := p) E) (barA A C) 1 ⊓
            (LinearMap.range (barE (p := p) E).mulVecLin).comap (barA A C).mulVecLin :=
          ⟨hw, ⟨x, hEq.symm⟩⟩
        rw [hW1] at hmem; exact hmem
      rw [hw0, map_zero] at hEq
      rw [wongSeq_one, LinearMap.mem_ker]
      exact hEq.symm
    rw [wongCondition_one_iff, wongLimit_eq_wongSeq_of_eq _ _ hstab]
    exact hW1

/-- Equation (7) (, `main.tex:195-197`), explicit block-matrix form:
$(E, A, C)$ is impulse observable (I-observable) if and only if
$\mathrm{rank}\begin{bmatrix} E & A \\ 0 & E \\ 0 & C \end{bmatrix} = n + \mathrm{rank}\,E$. -/
theorem isImpulseObservable_iff_rank_criterion {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    IsImpulseObservable E A C ↔
      (Matrix.fromBlocks E A (0 : Matrix (Fin m ⊕ Fin p) (Fin n) ℝ)
        (Matrix.fromRows E C)).rank = n + E.rank := by
  rw [isImpulseObservable_iff_rank_blockMatF_two]
  have hr : (Matrix.fromBlocks E A (0 : Matrix (Fin m ⊕ Fin p) (Fin n) ℝ)
      (Matrix.fromRows E C)).rank = (blockMatF E A C 2).rank := by
    let M := Matrix.fromBlocks E A (0 : Matrix (Fin m ⊕ Fin p) (Fin n) ℝ) (Matrix.fromRows E C)
    have hrn1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (blockMatF E A C 2).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hrn1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hrn2
    have hiff : ∀ v : Fin n ⊕ Fin n → ℝ,
        v ∈ LinearMap.ker M.mulVecLin ↔
          (fun q : Fin 2 × Fin n ↦ if q.1 = 0 then v (Sum.inl q.2) else v (Sum.inr q.2)) ∈
            LinearMap.ker (blockMatF E A C 2).mulVecLin := fun v ↦ by
      let vL : Fin n → ℝ := fun b ↦ v (Sum.inl b)
      let vR : Fin n → ℝ := fun b ↦ v (Sum.inr b)
      have hv_eq : v = Sum.elim vL vR := funext fun x ↦ by cases x <;> rfl
      rw [LinearMap.mem_ker, mulVecLin_apply, blockMatF_def, mem_ker_blockBidiag]
      constructor
      · intro hv i
        rw [hv_eq] at hv
        fin_cases i
        · have hlt : (0 : Fin 2).1 + 1 < 2 := by decide
          change if h : (0 : Fin 2).1 + 1 < 2 then
              barE (p := p) E *ᵥ vL +
                barA A C *ᵥ (fun b ↦ if (⟨(0 : Fin 2).1 + 1, h⟩ : Fin 2) = 0 then
                  vL b else vR b) = 0
            else barE (p := p) E *ᵥ vL = 0
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          have hne : (⟨(0 : Fin 2).1 + 1, hlt⟩ : Fin 2) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte]
          ext a
          cases a with
          | inl a =>
            have ha := congrFun hv (Sum.inl a)
            simpa [M, barE_def, barA_def, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using ha
          | inr a =>
            have ha := congrFun hv (Sum.inr (Sum.inr a))
            simpa [M, barE_def, barA_def, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using ha
        · have hnot : ¬ (1 : Fin 2).1 + 1 < 2 := by decide
          change if h : (1 : Fin 2).1 + 1 < 2 then
              barE (p := p) E *ᵥ vR +
                barA A C *ᵥ (fun b ↦ if (⟨(1 : Fin 2).1 + 1, h⟩ : Fin 2) = 0 then
                  vL b else vR b) = 0
            else barE (p := p) E *ᵥ vR = 0
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          ext a
          cases a with
          | inl a =>
            have ha := congrFun hv (Sum.inr (Sum.inl a))
            simpa [M, barE_def, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using ha
          | inr a => simp [barE_def, Matrix.fromRows_mulVec]
      · intro hv
        have h0 := hv 0
        have h1 := hv 1
        have hlt : (0 : Fin 2).1 + 1 < 2 := by decide
        have hnot : ¬ (1 : Fin 2).1 + 1 < 2 := by decide
        change (if h : (0 : Fin 2).1 + 1 < 2 then
            barE (p := p) E *ᵥ vL +
              barA A C *ᵥ (fun b ↦ if (⟨(0 : Fin 2).1 + 1, h⟩ : Fin 2) = 0 then
                vL b else vR b) = 0
          else barE (p := p) E *ᵥ vL = 0) at h0
        change (if h : (1 : Fin 2).1 + 1 < 2 then
            barE (p := p) E *ᵥ vR +
              barA A C *ᵥ (fun b ↦ if (⟨(1 : Fin 2).1 + 1, h⟩ : Fin 2) = 0 then
                vL b else vR b) = 0
          else barE (p := p) E *ᵥ vR = 0) at h1
        rw [dite_eq_left_of_eq_true (eq_true hlt)] at h0
        have hne : (⟨(0 : Fin 2).1 + 1, hlt⟩ : Fin 2) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ↓reduceIte] at h0
        rw [dite_eq_right_of_eq_false (eq_false hnot)] at h1
        rw [hv_eq]
        ext a
        rcases a with a | (a | a)
        · have ha := congrFun h0 (Sum.inl a)
          simpa [M, barE_def, barA_def, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using ha
        · have ha := congrFun h1 (Sum.inl a)
          simpa [M, barE_def, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using ha
        · have ha := congrFun h0 (Sum.inr a)
          simpa [M, barE_def, barA_def, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using ha
    let e : LinearMap.ker M.mulVecLin ≃ₗ[ℝ] LinearMap.ker (blockMatF E A C 2).mulVecLin :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨fun q ↦ if q.1 = 0 then v (Sum.inl q.2) else v (Sum.inr q.2), (hiff v).mp hv⟩
        map_add' := fun _ _ ↦ Subtype.ext <| funext fun ⟨i, b⟩ ↦ by fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ Subtype.ext <| funext fun ⟨i, b⟩ ↦ by fin_cases i <;> rfl
        invFun := fun ⟨w, hw⟩ ↦ ⟨Sum.elim (fun b ↦ w (0, b)) (fun b ↦ w (1, b)),
          (hiff _).mpr <| by
            convert hw using 1
            ext ⟨i, b⟩; fin_cases i <;> rfl⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun x ↦ by cases x <;> rfl
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun ⟨i, b⟩ ↦ by fin_cases i <;> rfl }
    have hk : Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
        Module.finrank ℝ (LinearMap.ker (blockMatF E A C 2).mulVecLin) := e.finrank_eq
    change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = n + n at hrn1
    change (blockMatF E A C 2).rank +
        Module.finrank ℝ (LinearMap.ker (blockMatF E A C 2).mulVecLin) = 2 * n at hrn2
    rw [← hk] at hrn2
    exact Nat.add_right_cancel (hrn1.trans ((by ring : n + n = 2 * n).trans hrn2.symm))
  rw [hr]

/-- Non-vacuity witness for Theorem 1: the hypotheses of `theorem1` are jointly
satisfiable on a non-degenerate descriptor system (Example 1, ), for which the
characterization `theorem1` holds. -/
theorem theorem1_nonvacuity :
    ∃ (m n p r mε pε nε nf nσ pη mη nη : ℕ)
      (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
      (L : Matrix (Fin r) (Fin n) ℝ)
      (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
      (A₁ : Matrix (Fin mε) (Fin mε) ℂ) (A₂ : Matrix (Fin mε) (Fin pε) ℂ)
      (Jf : Matrix (Fin nf) (Fin nf) ℂ) (Jσ : Matrix (Fin nσ) (Fin nσ) ℂ)
      (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
      (h₁ h₂ : ℕ) (_ : A₁ ^ h₁ = 0) (_ : Jσ ^ h₂ = 0)
      (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      0 < m ∧ 0 < n ∧ 0 < p ∧ 0 < r ∧
      IsUnit P ∧ IsUnit Q ∧
      P * E.map Complex.ofReal * Q = blockDiag4 hm hn
        (horizCat hε (1 : Matrix (Fin mε) (Fin mε) ℂ) 0) 1 Jσ
        (kroneckerEtaPencilE η hmη hnη) ∧
      P * A.map Complex.ofReal * Q = blockDiag4 hm hn
        (horizCat hε A₁ A₂) Jf 1 (kroneckerEtaPencilA η hmη hnη) ∧
      (IsPartiallyImpulseObservable E A C L ↔
        ∀ l ≥ n + 1,
          LinearMap.ker (thm1Mat (kcfSub1 hε hn (C.map Complex.ofReal * Q))
              (kcfSub2 hε hn (C.map Complex.ofReal * Q))
              (kcfSubSigma hn (C.map Complex.ofReal * Q)) A₁ A₂ Jσ l).mulVecLin ≤
            LinearMap.ker (thm1Mat (kcfSub1 hε hn (L.map Complex.ofReal * Q))
              (kcfSub2 hε hn (L.map Complex.ofReal * Q))
              (kcfSubSigma hn (L.map Complex.ofReal * Q)) A₁ A₂ Jσ l).mulVecLin) := by
  let E : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
  let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let L : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
  let A₁ : Matrix (Fin 1) (Fin 1) ℂ := 0
  let A₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Jf : Matrix (Fin 0) (Fin 0) ℂ := 0
  let Jσ : Matrix (Fin 0) (Fin 0) ℂ := 0
  let η : Fin 0 → ℕ := Fin.elim0
  have hA₁ : A₁ ^ 1 = 0 := by simp [A₁]
  have hJσ : Jσ ^ 1 = 0 := by simp [Jσ]
  have hblk : ∀ (X : Matrix (Fin 1) (Fin 2) ℂ) (Y : Matrix (Fin 0) (Fin 0) ℂ)
      (Z : Matrix (Fin 0) (Fin 0) ℂ) (W : Matrix (Fin 0) (Fin 0) ℂ)
      (i : Fin 1) (j : Fin 2),
      blockDiag4 (rfl : 1 + 0 + 0 + 0 = 1) (rfl : 2 + 0 + 0 + 0 = 2) X Y Z W i j = X i j := by
    intro X Y Z W i j
    rw [blockDiag4_def]
    exact (blockDiag2_apply_castAdd (rfl : 1 + 0 = 1) (rfl : 2 + 0 = 2)
      (blockDiag2 rfl rfl (blockDiag2 rfl rfl X Y) Z) W i j).trans
      ((blockDiag2_apply_castAdd (rfl : 1 + 0 = 1) (rfl : 2 + 0 = 2)
        (blockDiag2 rfl rfl X Y) Z i j).trans
        (blockDiag2_apply_castAdd (rfl : 1 + 0 = 1) (rfl : 2 + 0 = 2) X Y i j))
  have hE : (1 : Matrix (Fin 1) (Fin 1) ℂ) * E.map Complex.ofReal *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      blockDiag4 (rfl : 1 + 0 + 0 + 0 = 1) (rfl : 2 + 0 + 0 + 0 = 2)
        (horizCat (rfl : 1 + 1 = 2) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0) 1 Jσ
        (kroneckerEtaPencilE η (by simp [η]) (by simp [η])) := by
    rw [Matrix.one_mul, Matrix.mul_one]
    ext i j
    rw [hblk]
    fin_cases i
    fin_cases j
    · exact (horizCat_apply_castAdd (rfl : 1 + 1 = 2)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 0).symm.trans (by simp)
    · exact (horizCat_apply_natAdd (rfl : 1 + 1 = 2)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 0).symm.trans (by simp)
  have hA : (1 : Matrix (Fin 1) (Fin 1) ℂ) * A.map Complex.ofReal *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      blockDiag4 (rfl : 1 + 0 + 0 + 0 = 1) (rfl : 2 + 0 + 0 + 0 = 2)
        (horizCat (rfl : 1 + 1 = 2) A₁ A₂) Jf 1
        (kroneckerEtaPencilA η (by simp [η]) (by simp [η])) := by
    rw [Matrix.one_mul, Matrix.mul_one]
    ext i j
    rw [hblk]
    fin_cases i
    fin_cases j
    · exact (horizCat_apply_castAdd (rfl : 1 + 1 = 2) A₁ A₂ 0 0).symm.trans (by simp [A₁])
    · exact (horizCat_apply_natAdd (rfl : 1 + 1 = 2) A₁ A₂ 0 0).symm.trans (by simp [A₂])
  exact ⟨1, 2, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, E, A, C, L, rfl, rfl, rfl, A₁, A₂, Jf, Jσ,
    η, by simp [η], by simp [η], 1, 1, hA₁, hJσ, 1, 1, by decide, by decide, by decide, by decide,
    isUnit_one, isUnit_one, hE, hA,
    theorem1 E A C L rfl rfl rfl A₁ A₂ Jf Jσ η (by simp [η]) (by simp [η]) hA₁ hJσ
      1 1 isUnit_one isUnit_one hE hA⟩

end Papers.arxiv_2201_07575
