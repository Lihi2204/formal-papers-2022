module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2202_03214.FiliformModels

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Maximal Abelian Ideals and Invariants of Canonical Filiform Zinbiel Models

Exact computation of the invariants $\alpha(Z)$, $\beta(Z)$, and all maximal-dimension abelian
ideals over $\mathbb{C}$ for the canonical $n$-dimensional filiform Zinbiel models
$\mathcal{F}_n^1$, $\mathcal{F}_n^2$, and $\mathcal{F}_n^3$ (`main.tex`:211–224 of Ceballos–Towers,
`arXiv:2202.03214`), together with explicit counterexamples to the unamended dimension and
uniqueness statements at `main.tex`:213 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.filiformIdealA`, `filiformIdealB`,
  `finrank_filiformIdealA`, `finrank_filiformIdealB`
- `Papers.arxiv_2202_03214.filiformModel1_alpha_beta_unique`,
  `filiformModel2_alpha_beta_unique`, `filiformModel3_even_alpha_beta_unique`,
  `filiformModel3_odd_alpha_beta_two_ideals`
- `Papers.arxiv_2202_03214.filiformModel1_dim4_counterexample`,
  `filiformModel1_dim5_counterexample`, `filiformModel1_dim6_counterexample`,
  `filiformModel3_dim5_not_unique`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 4, canonical filiform models $\mathcal{F}_n^1, \mathcal{F}_n^2, \mathcal{F}_n^3$ and
    the filiform proposition (L211–224).

## Formalization Notes

- At L213, the unamended proposition states that $\alpha(Z) = \beta(Z)$ equals either
  $n - \lfloor (n + 1) / 2 \rfloor$ or $n - \lfloor (n + 1) / 2 + 1 \rfloor$ and that the maximal
  abelian ideal is always unique. Counting $\{e_{\lfloor (n+1)/2 \rfloor}, \ldots, e_n\}$ gives
  $n + 1 - \lfloor (n + 1) / 2 \rfloor$ for $\mathcal{F}_n^1$ and $\mathcal{F}_n^2$, and for odd
  $n = 2k + 1 \ge 5$ the algebra $\mathcal{F}_n^3$ has $\alpha = \beta = k + 1 =
  n + 1 - \lfloor (n + 1) / 2 \rfloor$ with two distinct maximal abelian ideals spanned by
  $e_k \pm r e_{2k+1}, e_{k+1}, \ldots, e_{2k}$ where $r^2 + \binom{2k-1}{k} = 0$.
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Exact $\alpha, \beta$ invariants and maximal abelian ideals over $\mathbb{C}$ -/

section MaximalAbelianIdeals

/-- The submodule $\mathrm{span}\{e_{\lfloor (n+1)/2 \rfloor}, \ldots, e_n\}$ of `Fin n → ℂ`. -/
def filiformIdealA (n : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ {x : Fin n → ℂ | ∃ j : Fin n, (n + 1) / 2 - 1 ≤ j.1 ∧ x = Pi.single j 1}

theorem filiformIdealA_def (n : ℕ) :
    filiformIdealA n = Submodule.span ℂ
      {x : Fin n → ℂ | ∃ j : Fin n, (n + 1) / 2 - 1 ≤ j.1 ∧ x = Pi.single j 1} := by rfl

/-- The submodule $\mathrm{span}\{e_{\lfloor (n+1)/2 \rfloor}, \ldots, e_{n-1}\}$ of `Fin n → ℂ`. -/
def filiformIdealB (n : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ
    {x : Fin n → ℂ | ∃ j : Fin n, (n + 1) / 2 - 1 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1}

theorem filiformIdealB_def (n : ℕ) :
    filiformIdealB n = Submodule.span ℂ
      {x : Fin n → ℂ | ∃ j : Fin n, (n + 1) / 2 - 1 ≤ j.1 ∧ j.1 < n - 1 ∧ x = Pi.single j 1} := by
  rfl

private theorem filiformIdealA_eq_Ico (n : ℕ) :
    filiformIdealA n = Submodule.span ℂ
      {x : Fin n → ℂ | ∃ j : Fin n, (n + 1) / 2 - 1 ≤ j.1 ∧ j.1 < n ∧ x = Pi.single j 1} := by
  rw [filiformIdealA_def]; congr 1; ext x; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, j.2, hx⟩, fun ⟨j, hj, _, hx⟩ ↦ ⟨j, hj, hx⟩⟩

/-- For `1 ≤ n`, `filiformIdealA n` has complex dimension `n + 1 - (n + 1) / 2`. -/
theorem finrank_filiformIdealA {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (filiformIdealA n) = n + 1 - (n + 1) / 2 := by
  rw [filiformIdealA_eq_Ico, finrank_span_piSingle_Ico ℂ le_rfl]; omega

/-- For `3 ≤ n`, `filiformIdealB n` has complex dimension `n - (n + 1) / 2`. -/
theorem finrank_filiformIdealB {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℂ (filiformIdealB n) = n - (n + 1) / 2 := by
  rw [filiformIdealB_def, finrank_span_piSingle_Ico ℂ (by omega : n - 1 ≤ n)]; omega

private theorem alpha_beta_unique_of_abelian_le {F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] [Module.Finite F A] {Z : ZinbielAlgebra F A} {I₀ : Submodule F A}
    (hId : IsIdeal Z I₀) (hAb : IsAbelian Z I₀)
    (hMax : ∀ S : Submodule F A, IsAbelian Z S → S ≤ I₀) :
    alphaInv Z = Module.finrank F I₀ ∧
    betaInv Z = Module.finrank F I₀ ∧
    ∃! I : Submodule F A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank F I = betaInv Z := by
  have halpha : alphaInv Z = Module.finrank F I₀ := le_antisymm
    (alphaInv_le_iff.mpr fun S _ hab ↦ Submodule.finrank_mono (hMax S hab))
    (finrank_le_alphaInv hId.isSubalgebra hAb)
  have hbeta : betaInv Z = Module.finrank F I₀ := le_antisymm
    ((betaInv_le_alphaInv Z).trans halpha.le) (finrank_le_betaInv hId hAb)
  refine ⟨halpha, hbeta, I₀, ⟨hId, hAb, hbeta.symm⟩, ?_⟩
  rintro I ⟨_, habI, hdimI⟩
  exact Submodule.eq_of_le_of_finrank_eq (hMax I habI) (hdimI.trans hbeta)

private theorem abelian_coord_eq_zero_lt {n : ℕ} (hn : 3 ≤ n) {a b : ℂ} (B : ℕ)
    (hB : ∀ m < B, m + m + 1 < n - 1 ∧ (m + m + 1 = n - 2 → (a = 0 ∨ 0 < m) ∧ b = 0))
    {S : Submodule ℂ (Fin n → ℂ)}
    (hab : IsAbelian
      (ofStruct (filiformParamStruct ℂ n a b) (isZinbielOp_filiformParamStruct hn a b)) S)
    {x : Fin n → ℂ} (hx : x ∈ S) :
    ∀ j : Fin n, j.1 < B → x j = 0 := by
  have hxx : (ofStruct (filiformParamStruct ℂ n a b)
      (isZinbielOp_filiformParamStruct hn a b)).prec x x = 0 := isAbelian_iff.mp hab x hx x hx
  have hind : ∀ m : ℕ, m < B → ∀ hm : m < n, x ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmB hmn
      obtain ⟨hlt_sq, hspec⟩ := hB m hmB
      let idx : Fin n := ⟨m + m + 1, by omega⟩
      have hidxv : idx.1 = m + m + 1 := rfl
      have h0 := congrFun hxx idx
      rw [prec_filiformParam_apply_mid hn a b x x (m := idx) (by omega) (by omega),
        Pi.zero_apply] at h0
      have hs : (∑ j : Fin idx.1,
          x ⟨idx.1 - 1 - j.1, by omega⟩ * x ⟨j.1, by omega⟩ *
            ((Nat.choose idx.1 (j.1 + 1) : ℕ) : ℂ)) =
          x ⟨m, hmn⟩ * x ⟨m, hmn⟩ * ((Nat.choose (m + m + 1) (m + 1) : ℕ) : ℂ) := by
        rw [Finset.sum_eq_single ⟨m, by omega⟩]
        · dsimp only
          have hfin1 : (⟨idx.1 - 1 - m, by omega⟩ : Fin n) = ⟨m, hmn⟩ :=
            Fin.ext (by simp [hidxv])
          have hch1 : Nat.choose idx.1 (m + 1) = Nat.choose (m + m + 1) (m + 1) := by rw [hidxv]
          rw [hfin1, hch1]
        · intro j _ hjm
          have hjv : j.1 ≠ m := fun h ↦ hjm (Fin.ext h)
          rcases lt_or_gt_of_ne hjv with hlt | hgt
          · rw [ih j.1 hlt (by omega) (by omega), mul_zero, zero_mul]
          · rw [ih (idx.1 - 1 - j.1) (by omega) (by omega) (by omega), zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have htail : (if idx.1 = n - 2 then
          a * x ⟨n - 1, by omega⟩ * x ⟨0, by omega⟩ +
            b * x ⟨n - 1, by omega⟩ * x ⟨n - 1, by omega⟩ else 0) = 0 := by
        split_ifs with heq
        · obtain ⟨ha0, hb0⟩ := hspec heq
          simp only [hb0, zero_mul, add_zero]
          rcases ha0 with rfl | hm_pos
          · simp
          · rw [ih 0 hm_pos (by omega) (by omega), mul_zero]
        · rfl
      rw [hs, htail, add_zero] at h0
      have hch : ((Nat.choose (m + m + 1) (m + 1) : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.choose_ne_zero (by omega : m + 1 ≤ m + m + 1)
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hch) with h | h <;> exact h
  exact fun j hj ↦ hind j.1 hj j.2

private theorem isIdeal_and_isAbelian_filiformIdealA_param {n : ℕ} (hn : 3 ≤ n) (a : ℂ) :
    let Z := ofStruct (filiformParamStruct ℂ n a 0) (isZinbielOp_filiformParamStruct hn a 0)
    IsIdeal Z (filiformIdealA n) ∧ IsAbelian Z (filiformIdealA n) := by
  intro Z
  have hmemA : ∀ x : Fin n → ℂ,
      x ∈ filiformIdealA n ↔ ∀ j : Fin n, j.1 < (n + 1) / 2 - 1 → x j = 0 := fun x ↦ by
    rw [filiformIdealA_eq_Ico, mem_span_piSingle_Ico_iff]
    exact ⟨fun h j hj ↦ h j (by omega), fun h j hj ↦ h j (by omega)⟩
  refine ⟨isIdeal_iff.mpr fun x hx y ↦ ?_, isAbelian_iff.mpr fun x hx y hy ↦ ?_⟩
  · rw [hmemA] at hx; rw [hmemA, hmemA]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩ <;>
      by_cases hm0 : m.1 = 0 ∨ n - 1 ≤ m.1
    · exact prec_filiformParam_eq_zero hn a 0 x y hm0
    · have hmn2 : m.1 ≠ n - 2 := by omega
      rw [prec_filiformParam_apply_mid hn a 0 x y (by omega) (by omega)]
      simp only [hmn2, ↓reduceIte, add_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hx ⟨m.1 - 1 - j.1, by omega⟩ (by simp; omega), zero_mul, zero_mul]
    · exact prec_filiformParam_eq_zero hn a 0 y x hm0
    · have hmn2 : m.1 ≠ n - 2 := by omega
      rw [prec_filiformParam_apply_mid hn a 0 y x (by omega) (by omega)]
      simp only [hmn2, ↓reduceIte, add_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hx ⟨j.1, by omega⟩ (by simp; omega), mul_zero, zero_mul]
  · rw [hmemA] at hx hy
    ext m
    by_cases hm0 : m.1 = 0 ∨ n - 1 ≤ m.1
    · exact prec_filiformParam_eq_zero hn a 0 x y hm0
    · rw [prec_filiformParam_apply_mid hn a 0 x y (by omega) (by omega), Pi.zero_apply]
      have hs : (∑ j : Fin m.1,
          x ⟨m.1 - 1 - j.1, by omega⟩ * y ⟨j.1, by omega⟩ *
            ((Nat.choose m.1 (j.1 + 1) : ℕ) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hjlt : j.1 < (n + 1) / 2 - 1
          · rw [hy ⟨j.1, by omega⟩ (by simp; omega), mul_zero, zero_mul]
          · rw [hx ⟨m.1 - 1 - j.1, by omega⟩ (by simp; omega), zero_mul, zero_mul]
      rw [hs, zero_add]; split_ifs
      · rw [hy ⟨0, by omega⟩ (by simp; omega)]; ring
      · rfl

/-- For `3 ≤ n`, `filiformIdealA n` is an ideal of `filiformModel1 ℂ n hn`. -/
theorem isIdeal_filiformModel1_filiformIdealA {n : ℕ} (hn : 3 ≤ n) :
    IsIdeal (filiformModel1 ℂ n hn) (filiformIdealA n) := by
  rw [filiformModel1_eq_param hn]; exact (isIdeal_and_isAbelian_filiformIdealA_param hn 0).1

/-- For `3 ≤ n`, `filiformIdealA n` is abelian in `filiformModel1 ℂ n hn`. -/
theorem isAbelian_filiformModel1_filiformIdealA {n : ℕ} (hn : 3 ≤ n) :
    IsAbelian (filiformModel1 ℂ n hn) (filiformIdealA n) := by
  rw [filiformModel1_eq_param hn]; exact (isIdeal_and_isAbelian_filiformIdealA_param hn 0).2

/-- For `3 ≤ n`, every abelian subalgebra of `filiformModel1 ℂ n hn` is contained in
`filiformIdealA n`. -/
theorem abelian_le_filiformIdealA_model1 {n : ℕ} (hn : 3 ≤ n)
    {S : Submodule ℂ (Fin n → ℂ)} (hab : IsAbelian (filiformModel1 ℂ n hn) S) :
    S ≤ filiformIdealA n := by
  rw [filiformModel1_eq_param hn] at hab
  intro x hx; rw [filiformIdealA_eq_Ico, mem_span_piSingle_Ico_iff]
  exact fun j hj ↦ abelian_coord_eq_zero_lt hn ((n + 1) / 2 - 1)
    (fun m hm ↦ ⟨by omega, fun _ ↦ ⟨Or.inl rfl, rfl⟩⟩) hab hx j (by omega)

/-- For `3 ≤ n`, `filiformModel1 ℂ n hn` has `α = β = n + 1 - ⌊(n + 1) / 2⌋` and `filiformIdealA n`
is its unique maximal-dimension abelian ideal. -/
theorem filiformModel1_alpha_beta_unique {n : ℕ} (hn : 3 ≤ n) :
    alphaInv (filiformModel1 ℂ n hn) = n + 1 - (n + 1) / 2 ∧
    betaInv (filiformModel1 ℂ n hn) = n + 1 - (n + 1) / 2 ∧
    ∃! I : Submodule ℂ (Fin n → ℂ),
      IsIdeal (filiformModel1 ℂ n hn) I ∧
      IsAbelian (filiformModel1 ℂ n hn) I ∧
      Module.finrank ℂ I = betaInv (filiformModel1 ℂ n hn) := by
  have h := alpha_beta_unique_of_abelian_le (isIdeal_filiformModel1_filiformIdealA hn)
    (isAbelian_filiformModel1_filiformIdealA hn) (fun _ ↦ abelian_le_filiformIdealA_model1 hn)
  rwa [finrank_filiformIdealA (by omega)] at h

/-- For `3 ≤ n`, `filiformIdealA n` is an ideal of `filiformModel2 ℂ n hn`. -/
theorem isIdeal_filiformModel2_filiformIdealA {n : ℕ} (hn : 3 ≤ n) :
    IsIdeal (filiformModel2 ℂ n hn) (filiformIdealA n) := by
  rw [filiformModel2_eq_param hn]; exact (isIdeal_and_isAbelian_filiformIdealA_param hn 1).1

/-- For `3 ≤ n`, `filiformIdealA n` is abelian in `filiformModel2 ℂ n hn`. -/
theorem isAbelian_filiformModel2_filiformIdealA {n : ℕ} (hn : 3 ≤ n) :
    IsAbelian (filiformModel2 ℂ n hn) (filiformIdealA n) := by
  rw [filiformModel2_eq_param hn]; exact (isIdeal_and_isAbelian_filiformIdealA_param hn 1).2

/-- For `4 ≤ n`, every abelian subalgebra of `filiformModel2 ℂ n` is contained in
`filiformIdealA n`. -/
theorem abelian_le_filiformIdealA_model2 {n : ℕ} (hn : 4 ≤ n)
    {S : Submodule ℂ (Fin n → ℂ)} (hab : IsAbelian (filiformModel2 ℂ n (by omega)) S) :
    S ≤ filiformIdealA n := by
  rw [filiformModel2_eq_param (by omega)] at hab
  intro x hx; rw [filiformIdealA_eq_Ico, mem_span_piSingle_Ico_iff]
  exact fun j hj ↦ abelian_coord_eq_zero_lt (by omega) ((n + 1) / 2 - 1)
    (fun m hm ↦ ⟨by omega, fun h ↦ ⟨Or.inr (by omega), rfl⟩⟩) hab hx j (by omega)

/-- For `4 ≤ n`, `filiformModel2 ℂ n` has `α = β = n + 1 - ⌊(n + 1) / 2⌋` and `filiformIdealA n`
is its unique maximal-dimension abelian ideal. -/
theorem filiformModel2_alpha_beta_unique {n : ℕ} (hn : 4 ≤ n) :
    alphaInv (filiformModel2 ℂ n (by omega)) = n + 1 - (n + 1) / 2 ∧
    betaInv (filiformModel2 ℂ n (by omega)) = n + 1 - (n + 1) / 2 ∧
    ∃! I : Submodule ℂ (Fin n → ℂ),
      IsIdeal (filiformModel2 ℂ n (by omega)) I ∧
      IsAbelian (filiformModel2 ℂ n (by omega)) I ∧
      Module.finrank ℂ I = betaInv (filiformModel2 ℂ n (by omega)) := by
  have h := alpha_beta_unique_of_abelian_le (isIdeal_filiformModel2_filiformIdealA (by omega))
    (isAbelian_filiformModel2_filiformIdealA (by omega))
    (fun _ ↦ abelian_le_filiformIdealA_model2 hn)
  rwa [finrank_filiformIdealA (by omega)] at h

/-- For `3 ≤ n`, `filiformIdealB n` is an ideal and abelian in `filiformModel3 ℂ n hn`. -/
theorem isIdeal_and_isAbelian_filiformModel3_filiformIdealB {n : ℕ} (hn : 3 ≤ n) :
    IsIdeal (filiformModel3 ℂ n hn) (filiformIdealB n) ∧
    IsAbelian (filiformModel3 ℂ n hn) (filiformIdealB n) := by
  have hls : filiformIdealB n = lowerSeries (filiformModel3 ℂ n hn) ((n + 1) / 2) := by
    rw [lowerSeries_filiformModel3 hn (by omega), filiformIdealB_def]
  rw [hls]
  refine ⟨isIdeal_lowerSeries _ _, isAbelian_iff.mpr fun x hx y hy ↦ ?_⟩
  have hmem := prec_mem_lowerSeries (i := (n + 1) / 2) (j := (n + 1) / 2)
    (by omega) (by omega) hx hy
  have hbot : lowerSeries (filiformModel3 ℂ n hn) n = ⊥ := by
    rw [lowerSeries_filiformModel3 hn (by omega), Submodule.span_eq_bot]
    rintro z ⟨j, _, _, _⟩; omega
  have h0 := lowerSeries_antitone (filiformModel3 ℂ n hn) (by omega : n ≤ _) hmem
  rwa [hbot, Submodule.mem_bot] at h0

/-- For even `n ≥ 4`, every abelian subalgebra of `filiformModel3 ℂ n` is contained in
`filiformIdealB n`. -/
theorem abelian_le_filiformIdealB_model3_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {S : Submodule ℂ (Fin n → ℂ)} (hab : IsAbelian (filiformModel3 ℂ n (by omega)) S) :
    S ≤ filiformIdealB n := by
  obtain ⟨k, rfl⟩ := heven
  rw [filiformModel3_eq_param (by omega)] at hab
  intro x hx
  have hlt : ∀ j : Fin (k + k), j.1 < (k + k + 1) / 2 - 1 → x j = 0 :=
    abelian_coord_eq_zero_lt (by omega) ((k + k + 1) / 2 - 1)
      (fun m hm ↦ ⟨by omega, fun h ↦ by omega⟩) hab hx
  let m₂ : Fin (k + k) := ⟨k + k - 2, by omega⟩
  have hm₂v : m₂.1 = k + k - 2 := rfl
  have h0 := congrFun (isAbelian_iff.mp hab x hx x hx) m₂
  rw [prec_filiformParam_apply_mid (by omega) 0 1 x x (m := m₂) (by omega) (by omega),
    Pi.zero_apply] at h0
  have hs : (∑ j : Fin m₂.1,
      x ⟨m₂.1 - 1 - j.1, by omega⟩ * x ⟨j.1, by omega⟩ *
        ((Nat.choose m₂.1 (j.1 + 1) : ℕ) : ℂ)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hjlt : j.1 < (k + k + 1) / 2 - 1
      · rw [hlt ⟨j.1, by omega⟩ (by simp; omega), mul_zero, zero_mul]
      · rw [hlt ⟨m₂.1 - 1 - j.1, by omega⟩ (by simp [hm₂v]; omega), zero_mul, zero_mul]
  rw [hs, zero_add] at h0
  simp only [hm₂v, ↓reduceIte, zero_mul, zero_add, one_mul] at h0
  have hlast : x ⟨k + k - 1, by omega⟩ = 0 := by rcases mul_eq_zero.mp h0 with h | h <;> exact h
  rw [filiformIdealB_def, mem_span_piSingle_Ico_iff]
  intro j hj
  by_cases hjlt : j.1 < (k + k + 1) / 2 - 1
  · exact hlt j hjlt
  · have hjeq : j = ⟨k + k - 1, by omega⟩ := Fin.ext (by have := j.2; simp; omega)
    rwa [hjeq]

/-- For even `n ≥ 4`, `filiformModel3 ℂ n` has `α = β = n - ⌊(n + 1) / 2⌋` and `filiformIdealB n`
is its unique maximal-dimension abelian ideal. -/
theorem filiformModel3_even_alpha_beta_unique {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    alphaInv (filiformModel3 ℂ n (by omega)) = n - (n + 1) / 2 ∧
    betaInv (filiformModel3 ℂ n (by omega)) = n - (n + 1) / 2 ∧
    ∃! I : Submodule ℂ (Fin n → ℂ),
      IsIdeal (filiformModel3 ℂ n (by omega)) I ∧
      IsAbelian (filiformModel3 ℂ n (by omega)) I ∧
      Module.finrank ℂ I = betaInv (filiformModel3 ℂ n (by omega)) := by
  obtain ⟨hid, hab⟩ := isIdeal_and_isAbelian_filiformModel3_filiformIdealB (n := n) (by omega)
  have h := alpha_beta_unique_of_abelian_le hid hab
    (fun _ ↦ abelian_le_filiformIdealB_model3_even hn heven)
  rwa [finrank_filiformIdealB (by omega)] at h

private def filiformOddBasis (n : ℕ) (hn : 5 ≤ n) (r : ℂ) :
    Fin (n / 2 + 1) → (Fin n → ℂ) := fun s ↦
  if s.1 = 0 then
    Pi.single ⟨n / 2 - 1, by omega⟩ 1 + r • Pi.single ⟨n - 1, by omega⟩ 1
  else
    Pi.single ⟨n / 2 - 1 + s.1, by omega⟩ 1

private def filiformOddIdeal (n : ℕ) (hn : 5 ≤ n) (r : ℂ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (Set.range (filiformOddBasis n hn r))

private theorem finrank_filiformOddIdeal {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (r : ℂ) :
    Module.finrank ℂ (filiformOddIdeal n hn r) = n + 1 - (n + 1) / 2 := by
  obtain ⟨k, hk⟩ := hodd
  let p : Fin (n / 2 + 1) → Fin n := fun s ↦ ⟨n / 2 - 1 + s.1, by omega⟩
  have hdim := finrank_span_range_eq_of_tri (filiformOddBasis n hn r) p
    (fun s ↦ by
      dsimp [filiformOddBasis, p]; split_ifs with hs
      · have hne : (⟨n / 2 - 1 + s.1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        have heq : (⟨n / 2 - 1 + s.1, by omega⟩ : Fin n) = ⟨n / 2 - 1, by omega⟩ :=
          Fin.ext (by simp [hs])
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, heq, Pi.single_eq_same]; simp
      · simp)
    (fun i j hij ↦ by
      have hi0 : i.1 ≠ 0 := by omega
      have hne : p j ≠ ⟨n / 2 - 1 + i.1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp [p] at this; omega
      simp only [filiformOddBasis, hi0, ↓reduceIte, Pi.single_eq_of_ne hne])
  change Module.finrank ℂ (Submodule.span ℂ (Set.range (filiformOddBasis n hn r))) = _
  rw [hdim]; omega

private theorem mem_filiformOddIdeal_iff {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (r : ℂ)
    (x : Fin n → ℂ) :
    x ∈ filiformOddIdeal n hn r ↔
      (∀ i : Fin n, i.1 < n / 2 - 1 → x i = 0) ∧
        x ⟨n - 1, by omega⟩ = r * x ⟨n / 2 - 1, by omega⟩ := by
  obtain ⟨k, hk⟩ := hodd
  let j₀ : Fin n := ⟨n / 2 - 1, by omega⟩
  let jN : Fin n := ⟨n - 1, by omega⟩
  have hkn : jN ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, jN] at this; omega
  constructor
  · intro hx
    refine Submodule.span_induction
      (p := fun y _ ↦ (∀ i : Fin n, i.1 < n / 2 - 1 → y i = 0) ∧ y jN = r * y j₀)
      ?_ ⟨fun _ _ ↦ rfl, by simp⟩
      (fun a b _ _ ha hb ↦ ⟨fun i hi ↦ by rw [Pi.add_apply, ha.1 i hi, hb.1 i hi, add_zero],
        by rw [Pi.add_apply, Pi.add_apply, ha.2, hb.2, mul_add]⟩)
      (fun c a _ ha ↦ ⟨fun i hi ↦ by rw [Pi.smul_apply, ha.1 i hi, smul_zero],
        by simp only [Pi.smul_apply, smul_eq_mul, ha.2]; ring⟩) hx
    rintro _ ⟨s, rfl⟩; dsimp [filiformOddBasis]; split_ifs with hs
    · refine ⟨fun i hi ↦ ?_, ?_⟩
      · have h1 : i ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [j₀] at this; omega
        have h2 : i ≠ jN := fun h ↦ by have := congrArg Fin.val h; simp [jN] at this; omega
        simp [j₀, jN, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      · change ((Pi.single j₀ (1 : ℂ) + r • Pi.single jN (1 : ℂ)) : Fin n → ℂ) jN =
          r * ((Pi.single j₀ (1 : ℂ) + r • Pi.single jN (1 : ℂ)) : Fin n → ℂ) j₀
        simp [Pi.single_eq_of_ne hkn, Pi.single_eq_of_ne hkn.symm]
    · have hspos : 0 < s.1 := Nat.pos_of_ne_zero hs
      refine ⟨fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega) 1, ?_⟩
      have h1 : jN ≠ ⟨n / 2 - 1 + s.1, by omega⟩ := fun h ↦ by
        have hv : n - 1 = n / 2 - 1 + s.1 := congrArg Fin.val h
        have hs2 := s.2
        omega
      have h2 : j₀ ≠ ⟨n / 2 - 1 + s.1, by omega⟩ := fun h ↦ by
        have hv : n / 2 - 1 = n / 2 - 1 + s.1 := congrArg Fin.val h
        omega
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, mul_zero]
  · rintro ⟨hlt, hrel⟩
    let mid : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ n / 2 ≤ j.1 ∧ j.1 < n - 1)
    have hx_eq : x = x j₀ • filiformOddBasis n hn r 0 + ∑ j ∈ mid, x j • Pi.single j 1 := by
      ext m
      simp only [filiformOddBasis, Fin.val_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      by_cases hmlt : m.1 < n / 2 - 1
      · have h1 : m ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [j₀] at this; omega
        have h2 : m ≠ jN := fun h ↦ by have := congrArg Fin.val h; simp [jN] at this; omega
        rw [hlt m hmlt, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
          Finset.sum_eq_zero fun j hj ↦ by
            have hmj : m ≠ j := fun h ↦ by
              have := (Finset.mem_filter.mp hj).2; subst h; omega
            rw [Pi.single_eq_of_ne hmj, mul_zero]]
        ring
      · by_cases hm0 : m = j₀
        · rw [hm0, Pi.single_eq_same, Pi.single_eq_of_ne hkn.symm,
            Finset.sum_eq_zero fun j hj ↦ by
              have hmj : j₀ ≠ j := fun h ↦ by
                have := (Finset.mem_filter.mp hj).2; rw [← h] at this; simp [j₀] at this; omega
              rw [Pi.single_eq_of_ne hmj, mul_zero]]
          ring
        · by_cases hmN : m = jN
          · rw [hmN, Pi.single_eq_of_ne hkn, Pi.single_eq_same,
              Finset.sum_eq_zero fun j hj ↦ by
                have hmj : jN ≠ j := fun h ↦ by
                  have := (Finset.mem_filter.mp hj).2; rw [← h] at this; simp [jN] at this
                rw [Pi.single_eq_of_ne hmj, mul_zero]]
            linear_combination hrel
          · have hm_mid : m ∈ mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : m.1 ≠ n / 2 - 1 := fun h ↦ hm0 (Fin.ext h)
              have : m.1 ≠ n - 1 := fun h ↦ hmN (Fin.ext h)
              omega⟩
            rw [Pi.single_eq_of_ne hm0, Pi.single_eq_of_ne hmN, Finset.sum_eq_single m
              (fun j _ hjm ↦ by rw [Pi.single_eq_of_ne hjm.symm, mul_zero])
              (fun h ↦ (h hm_mid).elim), Pi.single_eq_same]
            ring
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_)
    obtain ⟨_, hja, hjb⟩ := Finset.mem_filter.mp hj
    refine Submodule.subset_span ⟨⟨j.1 - (n / 2 - 1), by omega⟩, ?_⟩
    have hpos : j.1 - (n / 2 - 1) ≠ 0 := by omega
    simp only [filiformOddBasis, hpos, ↓reduceIte]
    congr 1; ext; simp; omega

private theorem prec_odd_n_sub_two {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) {x y : Fin n → ℂ}
    (hx : ∀ i : Fin n, i.1 < n / 2 - 1 → x i = 0)
    (hy : ∀ i : Fin n, i.1 < n / 2 - 1 → y i = 0) :
    (ofStruct (filiformParamStruct ℂ n 0 1) (isZinbielOp_filiformParamStruct (by omega) 0 1)).prec
        x y ⟨n - 2, by omega⟩ =
      x ⟨n / 2 - 1, by omega⟩ * y ⟨n / 2 - 1, by omega⟩ *
        ((Nat.choose (n - 2) (n / 2) : ℕ) : ℂ) +
      x ⟨n - 1, by omega⟩ * y ⟨n - 1, by omega⟩ := by
  obtain ⟨k, hk⟩ := hodd
  let m₂ : Fin n := ⟨n - 2, by omega⟩
  have hm₂v : m₂.1 = n - 2 := rfl
  change (ofStruct (filiformParamStruct ℂ n 0 1) _).prec x y m₂ = _
  rw [prec_filiformParam_apply_mid (by omega) 0 1 x y (m := m₂) (by omega) (by omega)]
  have hs : (∑ j : Fin m₂.1,
      x ⟨m₂.1 - 1 - j.1, by omega⟩ * y ⟨j.1, by omega⟩ *
        ((Nat.choose m₂.1 (j.1 + 1) : ℕ) : ℂ)) =
      x ⟨n / 2 - 1, by omega⟩ * y ⟨n / 2 - 1, by omega⟩ *
        ((Nat.choose (n - 2) (n / 2) : ℕ) : ℂ) := by
    rw [Finset.sum_eq_single ⟨n / 2 - 1, by omega⟩]
    · dsimp only
      have hfin1 : (⟨m₂.1 - 1 - (n / 2 - 1), by omega⟩ : Fin n) = ⟨n / 2 - 1, by omega⟩ :=
        Fin.ext (by simp [hm₂v]; omega)
      have hch1 : Nat.choose m₂.1 (n / 2 - 1 + 1) = Nat.choose (n - 2) (n / 2) := by
        rw [hm₂v, show n / 2 - 1 + 1 = n / 2 by omega]
      rw [hfin1, hch1]
    · intro j _ hjk
      have hjv : j.1 ≠ n / 2 - 1 := fun h ↦ hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hjv with hlt | hgt
      · rw [hy ⟨j.1, by omega⟩ (by simp; omega), mul_zero, zero_mul]
      · rw [hx ⟨m₂.1 - 1 - j.1, by omega⟩ (by simp [hm₂v]; omega), zero_mul, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs]; simp only [hm₂v, ↓reduceIte]; ring

private theorem isIdeal_and_isAbelian_filiformOddIdeal {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    {r : ℂ} (hr : r ^ 2 + ((Nat.choose (n - 2) (n / 2) : ℕ) : ℂ) = 0) :
    IsIdeal (filiformModel3 ℂ n (by omega)) (filiformOddIdeal n hn r) ∧
    IsAbelian (filiformModel3 ℂ n (by omega)) (filiformOddIdeal n hn r) := by
  obtain ⟨k, hk⟩ := hodd
  rw [filiformModel3_eq_param (by omega)]
  refine ⟨isIdeal_iff.mpr fun x hx y ↦ ?_, isAbelian_iff.mpr fun x hx y hy ↦ ?_⟩
  · obtain ⟨hxlt, _⟩ := (mem_filiformOddIdeal_iff hn ⟨k, hk⟩ r x).mp hx
    rw [mem_filiformOddIdeal_iff hn ⟨k, hk⟩ r, mem_filiformOddIdeal_iff hn ⟨k, hk⟩ r]
    have hvanL : ∀ m : Fin n, m.1 ≤ n / 2 - 1 ∨ m.1 = n - 1 →
        (ofStruct (filiformParamStruct ℂ n 0 1)
          (isZinbielOp_filiformParamStruct (by omega) 0 1)).prec x y m = 0 := fun m hm ↦ by
      by_cases hm0 : m.1 = 0 ∨ n - 1 ≤ m.1
      · exact prec_filiformParam_eq_zero (by omega) 0 1 x y hm0
      · have hmn2 : m.1 ≠ n - 2 := by omega
        rw [prec_filiformParam_apply_mid (by omega) 0 1 x y (by omega) (by omega)]
        simp only [hmn2, ↓reduceIte, add_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hxlt ⟨m.1 - 1 - j.1, by omega⟩ (by simp; omega), zero_mul, zero_mul]
    have hvanR : ∀ m : Fin n, m.1 ≤ n / 2 - 1 ∨ m.1 = n - 1 →
        (ofStruct (filiformParamStruct ℂ n 0 1)
          (isZinbielOp_filiformParamStruct (by omega) 0 1)).prec y x m = 0 := fun m hm ↦ by
      by_cases hm0 : m.1 = 0 ∨ n - 1 ≤ m.1
      · exact prec_filiformParam_eq_zero (by omega) 0 1 y x hm0
      · have hmn2 : m.1 ≠ n - 2 := by omega
        rw [prec_filiformParam_apply_mid (by omega) 0 1 y x (by omega) (by omega)]
        simp only [hmn2, ↓reduceIte, add_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hxlt ⟨j.1, by omega⟩ (by simp; omega), mul_zero, zero_mul]
    exact ⟨⟨fun i hi ↦ hvanL i (Or.inl (by omega)), by
        rw [hvanL _ (Or.inr rfl), hvanL _ (Or.inl (by simp)), mul_zero]⟩,
      ⟨fun i hi ↦ hvanR i (Or.inl (by omega)), by
        rw [hvanR _ (Or.inr rfl), hvanR _ (Or.inl (by simp)), mul_zero]⟩⟩
  · obtain ⟨hxlt, hxrel⟩ := (mem_filiformOddIdeal_iff hn ⟨k, hk⟩ r x).mp hx
    obtain ⟨hylt, hyrel⟩ := (mem_filiformOddIdeal_iff hn ⟨k, hk⟩ r y).mp hy
    ext m
    by_cases hm0 : m.1 = 0 ∨ n - 1 ≤ m.1
    · exact prec_filiformParam_eq_zero (by omega) 0 1 x y hm0
    · by_cases hm2 : m.1 = n - 2
      · rw [show m = ⟨n - 2, by omega⟩ from Fin.ext hm2,
          prec_odd_n_sub_two hn ⟨k, hk⟩ hxlt hylt, hxrel, hyrel, Pi.zero_apply]
        linear_combination (x ⟨n / 2 - 1, by omega⟩ * y ⟨n / 2 - 1, by omega⟩) * hr
      · rw [prec_filiformParam_apply_mid (by omega) 0 1 x y (by omega) (by omega), Pi.zero_apply]
        simp only [hm2, ↓reduceIte, add_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          by_cases hjlt : j.1 < n / 2 - 1
          · rw [hylt ⟨j.1, by omega⟩ (by simp; omega), mul_zero, zero_mul]
          · rw [hxlt ⟨m.1 - 1 - j.1, by omega⟩ (by simp; omega), zero_mul, zero_mul]

private theorem submodule_le_or_le_of_subset_union {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] {S I₁ I₂ : Submodule R A} (h : ∀ x ∈ S, x ∈ I₁ ∨ x ∈ I₂) :
    S ≤ I₁ ∨ S ≤ I₂ := by
  by_contra hnot; push Not at hnot
  obtain ⟨u, huS, hu1⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
  obtain ⟨v, hvS, hv2⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
  have hu2 : u ∈ I₂ := (h u huS).resolve_left hu1
  have hv1 : v ∈ I₁ := (h v hvS).resolve_right hv2
  rcases h (u + v) (S.add_mem huS hvS) with huv1 | huv2
  · exact hu1 (by simpa using I₁.sub_mem huv1 hv1)
  · exact hv2 (by simpa using I₂.sub_mem huv2 hu2)

/-- For odd `n ≥ 5`, `filiformModel3 ℂ n` has `α = β = n + 1 - ⌊(n + 1) / 2⌋` and possesses
two distinct maximal-dimension abelian ideals classifying all maximal abelian ideals. -/
theorem filiformModel3_odd_alpha_beta_two_ideals {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    alphaInv (filiformModel3 ℂ n (by omega)) = n + 1 - (n + 1) / 2 ∧
    betaInv (filiformModel3 ℂ n (by omega)) = n + 1 - (n + 1) / 2 ∧
    ∃ I₁ I₂ : Submodule ℂ (Fin n → ℂ), I₁ ≠ I₂ ∧
      ∀ I : Submodule ℂ (Fin n → ℂ),
        IsIdeal (filiformModel3 ℂ n (by omega)) I ∧
        IsAbelian (filiformModel3 ℂ n (by omega)) I ∧
        Module.finrank ℂ I = betaInv (filiformModel3 ℂ n (by omega)) ↔
          I = I₁ ∨ I = I₂ := by
  obtain ⟨k, hk⟩ := hodd
  let c : ℂ := ((Nat.choose (n - 2) (n / 2) : ℕ) : ℂ)
  have hc_ne : c ≠ 0 := by dsimp [c]; exact_mod_cast Nat.choose_ne_zero (by omega : n / 2 ≤ n - 2)
  have hdeg : ((Polynomial.X : Polynomial ℂ) ^ 2 + Polynomial.C c).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_add_C (by omega : 0 < 2) c]; decide
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root _ hdeg
  have hr : r ^ 2 + c = 0 := by simpa using hr_root
  have hr_neg : (-r) ^ 2 + c = 0 := by linear_combination hr
  have hr_ne : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide), zero_add] at hr
    exact hc_ne hr
  let Z := filiformModel3 ℂ n (by omega)
  let I₁ := filiformOddIdeal n hn r
  let I₂ := filiformOddIdeal n hn (-r)
  have hne : I₁ ≠ I₂ := by
    intro heq
    have hmem : filiformOddBasis n hn r 0 ∈ I₂ := heq ▸ Submodule.subset_span ⟨0, rfl⟩
    obtain ⟨_, hrel⟩ := (mem_filiformOddIdeal_iff hn ⟨k, hk⟩ (-r) _).mp hmem
    have hkn : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n / 2 - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    simp only [filiformOddBasis, Fin.val_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hkn, Pi.single_eq_of_ne hkn.symm, smul_eq_mul,
      mul_one, zero_add] at hrel
    have h2r : (2 : ℂ) * r = 0 := by linear_combination hrel
    exact hr_ne ((mul_eq_zero.mp h2r).resolve_left (by norm_num))
  obtain ⟨hid1, hab1⟩ := isIdeal_and_isAbelian_filiformOddIdeal hn ⟨k, hk⟩ hr
  obtain ⟨hid2, hab2⟩ := isIdeal_and_isAbelian_filiformOddIdeal hn ⟨k, hk⟩ hr_neg
  have hdim1 := finrank_filiformOddIdeal hn ⟨k, hk⟩ r
  have hdim2 := finrank_filiformOddIdeal hn ⟨k, hk⟩ (-r)
  have hab_le_or : ∀ S : Submodule ℂ (Fin n → ℂ), IsAbelian Z S → S ≤ I₁ ∨ S ≤ I₂ := by
    intro S habS
    refine submodule_le_or_le_of_subset_union fun x hxS ↦ ?_
    have habS' : IsAbelian (ofStruct (filiformParamStruct ℂ n 0 1)
        (isZinbielOp_filiformParamStruct (by omega) 0 1)) S :=
      filiformModel3_eq_param (F := ℂ) (n := n) (by omega) ▸ habS
    have hxlt : ∀ j : Fin n, j.1 < n / 2 - 1 → x j = 0 :=
      abelian_coord_eq_zero_lt (by omega) (n / 2 - 1)
        (fun m hm ↦ ⟨by omega, fun _ ↦ by omega⟩) habS' hxS
    have h0 := congrFun (isAbelian_iff.mp habS' x hxS x hxS) ⟨n - 2, by omega⟩
    rw [prec_odd_n_sub_two hn ⟨k, hk⟩ hxlt hxlt, Pi.zero_apply] at h0
    have hfac : (x ⟨n - 1, by omega⟩ - r * x ⟨n / 2 - 1, by omega⟩) *
        (x ⟨n - 1, by omega⟩ + r * x ⟨n / 2 - 1, by omega⟩) = 0 := by
      linear_combination h0 - (x ⟨n / 2 - 1, by omega⟩ * x ⟨n / 2 - 1, by omega⟩) * hr
    rcases mul_eq_zero.mp hfac with hp | hm
    · exact Or.inl ((mem_filiformOddIdeal_iff hn ⟨k, hk⟩ r x).mpr ⟨hxlt, sub_eq_zero.mp hp⟩)
    · exact Or.inr ((mem_filiformOddIdeal_iff hn ⟨k, hk⟩ (-r) x).mpr
        ⟨hxlt, by linear_combination hm⟩)
  have halpha : alphaInv Z = n + 1 - (n + 1) / 2 := le_antisymm
    (alphaInv_le_iff.mpr fun S _ habS ↦ by
      rcases hab_le_or S habS with h1 | h2
      · exact (Submodule.finrank_mono h1).trans hdim1.le
      · exact (Submodule.finrank_mono h2).trans hdim2.le)
    (hdim1 ▸ finrank_le_alphaInv hid1.isSubalgebra hab1)
  have hbeta : betaInv Z = n + 1 - (n + 1) / 2 := le_antisymm
    ((betaInv_le_alphaInv Z).trans halpha.le) (hdim1 ▸ finrank_le_betaInv hid1 hab1)
  refine ⟨halpha, hbeta, I₁, I₂, hne, fun I ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨_, habI, hdimI⟩
    rcases hab_le_or I habI with h1 | h2
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq h1 (by rw [hdimI, hbeta, hdim1]))
    · exact Or.inr (Submodule.eq_of_le_of_finrank_eq h2 (by rw [hdimI, hbeta, hdim2]))
  · rintro (rfl | rfl)
    · exact ⟨hid1, hab1, hdim1.trans hbeta.symm⟩
    · exact ⟨hid2, hab2, hdim2.trans hbeta.symm⟩

end MaximalAbelianIdeals

/-! ### 2. Explicit finite-dimensional counterexamples ($n = 4, 5, 6$) -/

section Counterexamples

/-- In dimension $n = 4$, `filiformModel1 ℂ 4` is $1$-filiform with $\alpha = \beta = 3$, whereas
$4 - \lfloor 5 / 2 \rfloor = 2$ and $4 - (\lfloor 5 / 2 \rfloor + 1) = 1$. -/
theorem filiformModel1_dim4_counterexample :
    let Z := filiformModel1 ℂ 4 (by decide)
    IsPFiliform Z 1 ∧
    Module.finrank ℂ (Fin 4 → ℂ) = 4 ∧
    alphaInv Z = 3 ∧ betaInv Z = 3 ∧
    alphaInv Z ≠ 4 - (4 + 1) / 2 ∧
    alphaInv Z ≠ 4 - ((4 + 1) / 2 + 1) := by
  dsimp only
  obtain ⟨hα, hβ, _⟩ := filiformModel1_alpha_beta_unique (n := 4) (by decide)
  exact ⟨isPFiliform_filiformModel1 (by decide), Module.finrank_fin_fun ℂ,
    by omega, by omega, by omega, by omega⟩

/-- In dimension $n = 5$, `filiformModel1 ℂ 5` is $1$-filiform with $\alpha = \beta = 3$, whereas
$5 - \lfloor 6 / 2 \rfloor = 2$ and $5 - (\lfloor 6 / 2 \rfloor + 1) = 1$. -/
theorem filiformModel1_dim5_counterexample :
    let Z := filiformModel1 ℂ 5 (by decide)
    IsPFiliform Z 1 ∧
    Module.finrank ℂ (Fin 5 → ℂ) = 5 ∧
    alphaInv Z = 3 ∧ betaInv Z = 3 ∧
    alphaInv Z ≠ 5 - (5 + 1) / 2 ∧
    alphaInv Z ≠ 5 - ((5 + 1) / 2 + 1) := by
  dsimp only
  obtain ⟨hα, hβ, _⟩ := filiformModel1_alpha_beta_unique (n := 5) (by decide)
  exact ⟨isPFiliform_filiformModel1 (by decide), Module.finrank_fin_fun ℂ,
    by omega, by omega, by omega, by omega⟩

/-- In dimension $n = 6$, `filiformModel1 ℂ 6` is $1$-filiform with $\alpha = \beta = 4$, whereas
$6 - \lfloor 7 / 2 \rfloor = 3$ and $6 - (\lfloor 7 / 2 \rfloor + 1) = 2$. -/
theorem filiformModel1_dim6_counterexample :
    let Z := filiformModel1 ℂ 6 (by decide)
    IsPFiliform Z 1 ∧
    Module.finrank ℂ (Fin 6 → ℂ) = 6 ∧
    alphaInv Z = 4 ∧ betaInv Z = 4 ∧
    alphaInv Z ≠ 6 - (6 + 1) / 2 ∧
    alphaInv Z ≠ 6 - ((6 + 1) / 2 + 1) := by
  dsimp only
  obtain ⟨hα, hβ, _⟩ := filiformModel1_alpha_beta_unique (n := 6) (by decide)
  exact ⟨isPFiliform_filiformModel1 (by decide), Module.finrank_fin_fun ℂ,
    by omega, by omega, by omega, by omega⟩

/-- In dimension $n = 5$, `filiformModel3 ℂ 5` is $1$-filiform with $\alpha = \beta = 3 \notin
\{2, 1\}$ and does not have a unique abelian ideal of maximal dimension $\beta$. -/
theorem filiformModel3_dim5_not_unique :
    let Z := filiformModel3 ℂ 5 (by decide)
    IsPFiliform Z 1 ∧
    Module.finrank ℂ (Fin 5 → ℂ) = 5 ∧
    alphaInv Z = 3 ∧ betaInv Z = 3 ∧
    alphaInv Z ≠ 5 - (5 + 1) / 2 ∧
    alphaInv Z ≠ 5 - ((5 + 1) / 2 + 1) ∧
    ¬ ∃! I : Submodule ℂ (Fin 5 → ℂ),
        IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank ℂ I = betaInv Z := by
  dsimp only
  obtain ⟨hα, hβ, I₁, I₂, hne, hiff⟩ :=
    filiformModel3_odd_alpha_beta_two_ideals (n := 5) (by decide) ⟨2, rfl⟩
  refine ⟨isPFiliform_filiformModel3 (by decide), Module.finrank_fin_fun ℂ,
    by omega, by omega, by omega, by omega, ?_⟩
  rintro ⟨I₀, _, huniq⟩
  exact hne ((huniq I₁ ((hiff I₁).mpr (Or.inl rfl))).trans
    (huniq I₂ ((hiff I₂).mpr (Or.inr rfl))).symm)

end Counterexamples

end Papers.arxiv_2202_03214
