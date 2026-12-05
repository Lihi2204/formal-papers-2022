module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus P. Albion, "Universal characters
   twisted by roots of unity", arXiv:2212.07343, https://arxiv.org/abs/2212.07343, DOI:
   https://doi.org/10.5802/alco.320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07343.RunnerEntries

import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Universal Orthogonal Character Factorization (Theorem 3.2 and Section 5.2)

This module formalizes Theorem 3.2 factoring $\varphi_t(\mathrm{o}_\lambda)$
and the Section 5.2 worked example $t = 4$, $n = 3$,
$\lambda = (12, 12, 12, 8, 8, 8, 7, 7, 3, 3, 2)$ from Seamus P. Albion, *Universal characters
twisted by roots of unity*, `arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.frobeniusSplit_univOrthogonal`: Theorem 3.2,
  factoring $\varphi_t(\mathrm{o}_\lambda)$ into $\mathrm{o}_{\lambda^{(0)}}$, paired rational
  factors $\mathrm{rs}_{\lambda^{(r)}, \lambda^{(t - r)}}$, and $\mathrm{so}^-_{\lambda^{(t/2)}}$
  (for even $t$).
- `Papers.arxiv_2212_07343.example42Diagram`,
  `Papers.arxiv_2212_07343.example42Core`,
  `Papers.arxiv_2212_07343.example42W`,
  `Papers.arxiv_2212_07343.example42Diagram_tCore`,
  `Papers.arxiv_2212_07343.example42Diagram_runnerSortPerm`,
  `Papers.arxiv_2212_07343.example42Diagram_macdonaldQuot`,
  `Papers.arxiv_2212_07343.frobeniusSplit_univOrthogonal_example42`: Section 5.2 worked example,
  including non-vanishing over every nontrivial commutative ring.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Theorem 3.2 `\label{Thm_AK_o}` (`main.tex:739–761`, proof `1256–1406`).
- Section 5.2 worked example `\label{Sec_example}` (`main.tex:1164–1253`).
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction YoungDiagram

/-! ### 1. Theorem 3.2: Universal Orthogonal Factorization ($\mathrm{o}_\lambda$) -/

section OrthogonalFactorization

private def orthOrderFun (t a : ℕ) : ℕ :=
  if a = 0 then 0
  else if t % 2 = 0 ∧ a = t - 1 then t / 2
  else if a % 2 = 1 then (a + 1) / 2
  else t - a / 2

private def orthPosFun (t r : ℕ) : ℕ :=
  if r = 0 then 0
  else if 2 * r < t then 2 * r - 1
  else if 2 * r = t then t - 1
  else 2 * (t - r)

private def orthGroupPerm {t : ℕ} (ht : 1 ≤ t) : Equiv.Perm (Fin t) where
  toFun a := ⟨orthOrderFun t a.1, by unfold orthOrderFun; have := a.2; split_ifs <;> omega⟩
  invFun r := ⟨orthPosFun t r.1, by unfold orthPosFun; have := r.2; split_ifs <;> omega⟩
  left_inv a := Fin.ext (by
    dsimp only; unfold orthOrderFun orthPosFun; have := a.2; split_ifs <;> omega)
  right_inv r := Fin.ext (by
    dsimp only; unfold orthOrderFun orthPosFun; have := r.2; split_ifs <;> omega)

private lemma orthGroupPerm_zero {t : ℕ} (ht : 1 ≤ t) :
    orthGroupPerm ht ⟨0, ht⟩ = ⟨0, ht⟩ :=
  Fin.ext (by change orthOrderFun t 0 = 0; unfold orthOrderFun; simp)

private lemma orthGroupPerm_pair_left {t : ℕ} (ht : 1 ≤ t) {i : ℕ} (hi : i < (t - 1) / 2) :
    orthGroupPerm ht ⟨1 + 2 * i, by omega⟩ = ⟨i + 1, by omega⟩ :=
  Fin.ext (by change orthOrderFun t (1 + 2 * i) = i + 1; unfold orthOrderFun; split_ifs <;> omega)

private lemma orthGroupPerm_pair_right {t : ℕ} (ht : 1 ≤ t) {i : ℕ} (hi : i < (t - 1) / 2) :
    orthGroupPerm ht ⟨2 + 2 * i, by omega⟩ = ⟨t - (i + 1), by omega⟩ :=
  Fin.ext (by
    change orthOrderFun t (2 + 2 * i) = t - (i + 1); unfold orthOrderFun; split_ifs <;> omega)

private lemma orthGroupPerm_mid {t : ℕ} (ht : 1 ≤ t) (h2 : 2 ∣ t) :
    orthGroupPerm ht ⟨t - 1, by omega⟩ = ⟨t / 2, by omega⟩ :=
  Fin.ext (by change orthOrderFun t (t - 1) = t / 2; unfold orthOrderFun; split_ifs <;> omega)

private lemma sign_blockPerm_orthGroupPerm_mul {t N n : ℕ} (ht : 1 ≤ t) (m : ℕ → ℕ)
    (hsum_lam : ∑ r : Fin t, m r.1 = N) (hsum_bot : ∑ _ : Fin t, n = N)
    (hpair : ∀ r, 1 ≤ r → r < t → m r + m (t - r) = 2 * n) :
    Equiv.Perm.sign (blockPerm (orthGroupPerm ht) (fun r ↦ m r.1) hsum_lam) *
        Equiv.Perm.sign (blockPerm (orthGroupPerm ht) (fun _ ↦ n) hsum_bot) =
      (-1 : ℤˣ) ^
        (if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
        else 0) := by
  let π := orthGroupPerm ht
  rw [sign_blockPerm, sign_blockPerm, ← pow_add]
  let S := Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 < p.2 ∧ π.symm p.2 < π.symm p.1
  have hsum_comb :
      (∑ r₁ : Fin t, ∑ r₂ : Fin t,
          if r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ then m r₁.1 * m r₂.1 else 0) +
        (∑ r₁ : Fin t, ∑ r₂ : Fin t,
          if r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ then n * n else 0) =
      ∑ p ∈ S, (m p.1.1 * m p.2.1 + n * n) := by
    rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
    have hprod : ∑ p : Fin t × Fin t,
        ((if p.1 < p.2 ∧ π.symm p.2 < π.symm p.1 then m p.1.1 * m p.2.1 else 0) +
          (if p.1 < p.2 ∧ π.symm p.2 < π.symm p.1 then n * n else 0)) =
      ∑ r₁ : Fin t, ∑ r₂ : Fin t,
        ((if r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ then m r₁.1 * m r₂.1 else 0) +
          (if r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ then n * n else 0)) := Fintype.sum_prod_type _
    rw [← hprod, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> omega
  rw [hsum_comb]
  let S_mid := S.filter fun p ↦ 2 * p.1.1 = t
  let S_rest := S.filter fun p ↦ 2 * p.1.1 ≠ t
  have hpart : ∑ p ∈ S, (m p.1.1 * m p.2.1 + n * n) =
      (∑ p ∈ S_mid, (m p.1.1 * m p.2.1 + n * n)) +
        ∑ p ∈ S_rest, (m p.1.1 * m p.2.1 + n * n) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p ↦ 2 * p.1.1 = t) _).symm
  have hS_cond (p : Fin t × Fin t) :
      p ∈ S ↔ p.1.1 < p.2.1 ∧ orthPosFun t p.2.1 < orthPosFun t p.1.1 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; rfl
  have hrest_even : Even (∑ p ∈ S_rest, (m p.1.1 * m p.2.1 + n * n)) := by
    let S_L := S_rest.filter fun p ↦ 2 * p.1.1 < t
    let S_R := S_rest.filter fun p ↦ t < 2 * p.1.1
    have hsplit_rest : ∑ p ∈ S_rest, (m p.1.1 * m p.2.1 + n * n) =
        (∑ p ∈ S_L, (m p.1.1 * m p.2.1 + n * n)) +
          ∑ p ∈ S_R, (m p.1.1 * m p.2.1 + n * n) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_rest (fun p ↦ 2 * p.1.1 < t)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [S_rest, S_R, Finset.mem_filter]
      exact ⟨fun ⟨⟨hp, hne⟩, h⟩ ↦ ⟨⟨hp, hne⟩, by omega⟩,
        fun ⟨⟨hp, hne⟩, h⟩ ↦ ⟨⟨hp, hne⟩, by omega⟩⟩
    have hbij : ∑ p ∈ S_R, (m p.1.1 * m p.2.1 + n * n) =
        ∑ p ∈ S_L, (m (t - p.1.1) * m p.2.1 + n * n) := by
      symm
      refine Finset.sum_bij (fun p hp ↦ (⟨t - p.1.1, by
          simp only [S_L, S_rest, Finset.mem_filter, hS_cond] at hp
          unfold orthPosFun at hp; split_ifs at hp <;> omega⟩, p.2))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [S_L, S_R, S_rest, Finset.mem_filter, hS_cond] at hp ⊢
        unfold orthPosFun at hp ⊢; split_ifs at hp ⊢ <;> omega
      · simp only [Prod.mk.injEq, Fin.ext_iff] at h
        simp only [S_L, S_rest, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2)
      · simp only [S_R, S_rest, Finset.mem_filter, hS_cond] at hq
        refine ⟨(⟨t - q.1.1, by omega⟩, q.2), ?_,
          Prod.ext (Fin.ext (by dsimp only; have := q.1.2; omega)) rfl⟩
        simp only [S_L, S_rest, Finset.mem_filter, hS_cond]
        unfold orthPosFun at hq ⊢; split_ifs at hq ⊢ <;> omega
    rw [hsplit_rest, hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
      fun p hp ↦ ?_
    simp only [S_L, S_rest, Finset.mem_filter, hS_cond] at hp
    have hp1 : 1 ≤ p.1.1 := by unfold orthPosFun at hp; split_ifs at hp <;> omega
    rw [show m p.1.1 * m p.2.1 + n * n + (m (t - p.1.1) * m p.2.1 + n * n) =
        (m p.1.1 + m (t - p.1.1)) * m p.2.1 + 2 * (n * n) by ring, hpair p.1.1 hp1 p.1.2]
    exact ⟨n * m p.2.1 + n * n, by ring⟩
  have hmid_val : ∑ p ∈ S_mid, (m p.1.1 * m p.2.1 + n * n) =
      if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
      else 0 := by
    by_cases h2 : 2 ∣ t
    · rw [ite_eq_left h2]
      have hmt : m (t / 2) = n := by
        have := hpair (t / 2) (by omega) (by omega)
        rw [show t - t / 2 = t / 2 by omega] at this; omega
      have hsum_mid : ∑ p ∈ S_mid, (m p.1.1 * m p.2.1 + n * n) =
          ∑ r ∈ Finset.Ico ((t + 2) / 2) t, (n * m r + n * n) := by
        refine Finset.sum_bij (fun p _ ↦ p.2.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun r hr ↦ ?_) (fun p hp ↦ ?_)
        · simp only [S_mid, Finset.mem_filter, hS_cond] at hp
          exact Finset.mem_Ico.mpr ⟨by omega, p.2.2⟩
        · simp only [S_mid, Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
        · rw [Finset.mem_Ico] at hr
          refine ⟨(⟨t / 2, by omega⟩, ⟨r, hr.2⟩), ?_, rfl⟩
          simp only [S_mid, Finset.mem_filter, hS_cond]; unfold orthPosFun; split_ifs <;> omega
        · simp only [S_mid, Finset.mem_filter] at hp; rw [show p.1.1 = t / 2 by omega, hmt]
      rw [hsum_mid, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
        smul_eq_mul, mul_comm ((t - (t + 2) / 2)), show t - (t + 2) / 2 = (t - 2) / 2 by omega]
    · rw [ite_eq_right h2]
      exact Finset.sum_eq_zero fun p hp ↦ by
        simp only [S_mid, Finset.mem_filter] at hp; exact absurd ⟨p.1.1, by omega⟩ h2
  refine neg_one_pow_eq_of_even_add ?_
  rw [hpart, hmid_val]; obtain ⟨k, hk⟩ := hrest_even
  exact ⟨(if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
    else 0) + k, by omega⟩

private def orthBlockDim (t n g : ℕ) : ℕ :=
  if g = 0 then n else if g ≤ (t - 1) / 2 then n + n else n

private lemma sum_orthBlockDim_prefix (t n : ℕ) :
    ∀ k ≤ (t - 1) / 2, ∑ g ∈ Finset.range (1 + k), orthBlockDim t n g = (1 + 2 * k) * n := by
  intro k; induction k with
  | zero => intro _; simp [orthBlockDim]
  | succ k ih =>
    intro hk
    rw [show 1 + (k + 1) = (1 + k) + 1 by ring, Finset.sum_range_succ, ih (by omega)]
    simp only [orthBlockDim, show 1 + k ≠ 0 by omega, ↓reduceIte,
      show 1 + k ≤ (t - 1) / 2 by omega]
    ring

private lemma sum_orthBlockDim {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    ∑ g : Fin ((t + 2) / 2), orthBlockDim t n g.1 = n * t := by
  rw [Fin.sum_univ_eq_sum_range (orthBlockDim t n) ((t + 2) / 2)]
  by_cases h2 : 2 ∣ t
  · have hsum_eq : (t + 2) / 2 = (1 + (t - 1) / 2) + 1 := by omega
    rw [hsum_eq, Finset.sum_range_succ, sum_orthBlockDim_prefix t n ((t - 1) / 2) le_rfl]
    simp only [orthBlockDim, show 1 + (t - 1) / 2 ≠ 0 by omega, ↓reduceIte,
      show ¬ 1 + (t - 1) / 2 ≤ (t - 1) / 2 by omega]
    calc (1 + 2 * ((t - 1) / 2)) * n + n = n * (2 + 2 * ((t - 1) / 2)) := by ring
      _ = n * t := by rw [show 2 + 2 * ((t - 1) / 2) = t by omega]
  · have hsum_eq : (t + 2) / 2 = 1 + (t - 1) / 2 := by omega
    rw [hsum_eq, sum_orthBlockDim_prefix t n ((t - 1) / 2) le_rfl, mul_comm]
    congr 1; omega

private def orthGroupEquiv {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    (g : Fin ((t + 2) / 2)) × Fin (orthBlockDim t n g.1) ≃ Fin (n * t) :=
  blockSigmaEquiv (fun g : Fin ((t + 2) / 2) ↦ orthBlockDim t n g.1) (sum_orthBlockDim ht n)

private lemma sum_orthOrder_prefix {t : ℕ} (ht : 1 ≤ t) (sz : ℕ → ℕ) (n : ℕ)
    (h0 : sz 0 = n) (hpair : ∀ r, 1 ≤ r → r < t → sz r + sz (t - r) = 2 * n) :
    ∀ k, 1 + 2 * k ≤ t →
      (∑ j ∈ Finset.range (1 + 2 * k),
        if hj : j < t then sz (orthGroupPerm ht ⟨j, hj⟩).1 else 0) = (1 + 2 * k) * n := by
  intro k; induction k with
  | zero =>
    intro _
    rw [Nat.mul_zero, add_zero, Finset.range_one, Finset.sum_singleton,
      dite_eq_left (by omega : 0 < t), orthGroupPerm_zero, Fin.val_mk, h0, one_mul]
  | succ k ih =>
    intro hk
    have hklt : k < (t - 1) / 2 := by omega
    have hpl : (orthGroupPerm ht ⟨1 + 2 * k, by omega⟩).1 = k + 1 :=
      congrArg Fin.val (orthGroupPerm_pair_left ht hklt)
    have hpr : (orthGroupPerm ht ⟨1 + 2 * k + 1, by omega⟩).1 = t - (k + 1) := by
      have heq : (⟨1 + 2 * k + 1, by omega⟩ : Fin t) = ⟨2 + 2 * k, by omega⟩ :=
        Fin.ext (by dsimp only; ring)
      rw [heq]; exact congrArg Fin.val (orthGroupPerm_pair_right ht hklt)
    rw [show 1 + 2 * (k + 1) = (1 + 2 * k) + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega),
      dite_eq_left (by omega : 1 + 2 * k < t),
      dite_eq_left (by omega : 1 + 2 * k + 1 < t),
      hpl, hpr, add_assoc, hpair (k + 1) (by omega) (by omega)]
    ring

private noncomputable def orthBlockMatrix (R : Type*) [CommRing R] (t : ℕ)
    (lam : YoungDiagram) (n : ℕ) (hpair : ∀ r, 1 ≤ r → r < t →
      lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - r) = 2 * n)
    (g : Fin ((t + 2) / 2)) :
    Matrix (Fin (orthBlockDim t n g.1)) (Fin (orthBlockDim t n g.1)) (SymmetricFunction R) :=
  if hg0 : g.1 = 0 then
    (univOrthogonalMatrix R (lam.macdonaldQuot t 0) n).submatrix
      (finCongr (by simp [orthBlockDim, hg0])) (finCongr (by simp [orthBlockDim, hg0]))
  else if hgp : g.1 ≤ (t - 1) / 2 then
    let r := g.1
    let m_a := lam.runnerCount t (n * t) r
    let m_b := lam.runnerCount t (n * t) (t - r)
    have hsum : m_a + m_b = n + n := by
      have := hpair r (by omega) (by have := g.2; omega); omega
    let α : Fin m_a → ℤ := fun k ↦ ((lam.macdonaldQuot t r).rowLen k.1 : ℤ)
    let β : Fin m_b → ℤ := fun k ↦ ((lam.macdonaldQuot t (t - r)).rowLen k.1 : ℤ)
    (((pairedRunnerBlockMatrix R n (-1) α β).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id).submatrix
      (finCongr (by simp [orthBlockDim, hg0, hgp])) (finCongr (by simp [orthBlockDim, hg0, hgp]))
  else
    (univOddOrthogonalMinusMatrix R (lam.macdonaldQuot t (t / 2)) n).submatrix
      (finCongr (by simp [orthBlockDim, hg0, hgp])) (finCongr (by simp [orthBlockDim, hg0, hgp]))

private lemma orthBlockMatrix_pair_det (R : Type*) [CommRing R] {t n : ℕ} (ht : 1 ≤ t)
    (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n * t)
    (hpair : ∀ r, 1 ≤ r → r < t →
      lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - r) = 2 * n)
    (g : Fin ((t + 2) / 2)) (hg0 : g.1 ≠ 0) (hgp : g.1 ≤ (t - 1) / 2) :
    (orthBlockMatrix R t lam n hpair g).det =
      ((((-1 : ℤˣ) ^ ((lam.runnerCount t (n * t) g.1 + 1).choose 2 + (n + 1).choose 2) : ℤˣ) :
        ℤ) : SymmetricFunction R) *
        univRational R (lam.macdonaldQuot t g.1) (lam.macdonaldQuot t (t - g.1)) := by
  have hg_lt : g.1 < t := by have := g.2; omega
  have htr_lt : t - g.1 < t := by omega
  have hsum : lam.runnerCount t (n * t) g.1 + lam.runnerCount t (n * t) (t - g.1) = n + n := by
    have := hpair g.1 (by omega) hg_lt; omega
  unfold orthBlockMatrix
  rw [dite_eq_right hg0, dite_eq_left hgp, Matrix.det_submatrix_equiv_self,
    pairedRunnerBlock_det_eq hsum (-1), zsmul_eq_mul,
    ← univRational_eq_univRationalTuple (lam.macdonaldQuot t g.1) (lam.macdonaldQuot t (t - g.1))
      (colLen_macdonaldQuot_le_runnerCount ht hn hg_lt)
      (colLen_macdonaldQuot_le_runnerCount ht hn htr_lt)]
  have hpow : (-1 : ℤˣ) ^ (lam.runnerCount t (n * t) g.1 + n) *
      (-1 : ℤˣ) ^ ((lam.runnerCount t (n * t) g.1).choose 2 + n.choose 2) =
      (-1 : ℤˣ) ^ ((lam.runnerCount t (n * t) g.1 + 1).choose 2 + (n + 1).choose 2) := by
    rw [← pow_add]
    congr 1
    rw [Nat.choose_succ_succ' (lam.runnerCount t (n * t) g.1) 1, Nat.choose_succ_succ' n 1,
      Nat.choose_one_right, Nat.choose_one_right]
    ring
  rw [hpow]

private lemma choose_two_succ_pair_even {a b n : ℕ} (hab : a + b = 2 * n) :
    Even ((a + 1).choose 2 + (b + 1).choose 2 + ((a : ℤ) - n).natAbs) := by
  have hid (d : ℕ) (h : d ≤ n) :
      (n + d + 1).choose 2 + (n - d + 1).choose 2 + d = n * (n + 1) + d * (d + 1) := by
    have h2a := two_mul_choose_two (n + d + 1)
    have h2b := two_mul_choose_two (n - d + 1)
    rw [Nat.add_sub_cancel] at h2a h2b; zify [h] at h2a h2b ⊢; nlinarith
  have hev_prod (k : ℕ) : Even (k * (k + 1)) := by
    rcases Nat.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c * (c + c + 1), by ring⟩
    · exact ⟨(2 * c + 1) * (c + 1), by ring⟩
  let d := ((a : ℤ) - n).natAbs
  change Even ((a + 1).choose 2 + (b + 1).choose 2 + d)
  rcases le_or_gt n a with hna | hna
  · have ha : a = n + d := by dsimp only [d]; omega
    have hb : b = n - d := by dsimp only [d]; omega
    have hd : d ≤ n := by dsimp only [d]; omega
    rw [ha, hb, hid d hd]; exact (hev_prod n).add (hev_prod d)
  · have hb : b = n + d := by dsimp only [d]; omega
    have ha : a = n - d := by dsimp only [d]; omega
    have hd : d ≤ n := by dsimp only [d]; omega
    rw [ha, hb, add_comm ((n - d + 1).choose 2), hid d hd]; exact (hev_prod n).add (hev_prod d)

private lemma choose_two_add_half_parity {t : ℕ} (ht : 1 ≤ t) :
    Even (t.choose 2 + (t - 1) / 2 + if 2 ∣ t then 1 else 0) := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have h2 := two_mul_choose_two (k + k)
    rw [ite_eq_left ⟨k, by ring⟩]
    have hc : (k + k).choose 2 = k * (2 * k - 1) := by
      zify [show 1 ≤ k + k by omega, show 1 ≤ 2 * k by omega] at h2 ⊢; nlinarith
    rw [hc, show (k + k - 1) / 2 = k - 1 by omega]
    exact ⟨k * k, by zify [hk, show 1 ≤ 2 * k by omega]; ring⟩
  · have h2 := two_mul_choose_two (2 * k + 1)
    rw [Nat.add_sub_cancel] at h2
    rw [ite_eq_right (by omega)]
    have hc : (2 * k + 1).choose 2 = (2 * k + 1) * k := by zify at h2 ⊢; nlinarith
    rw [hc, show (2 * k + 1 - 1) / 2 = k by omega, add_zero]
    exact ⟨k * (k + 1), by ring⟩

private lemma blockPerm_symm_orthGroupEquiv {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (sz : ℕ → ℕ)
    (hsum : ∑ r : Fin t, sz r.1 = n * t) (h0 : sz 0 = n)
    (hpair : ∀ r, 1 ≤ r → r < t → sz r + sz (t - r) = 2 * n)
    (g : Fin ((t + 2) / 2)) (x : Fin (orthBlockDim t n g.1)) :
    ∃ (r : Fin t) (k : Fin (sz r.1)),
      (blockPerm (orthGroupPerm ht) (fun s ↦ sz s.1) hsum).symm
          (orthGroupEquiv ht n ⟨g, x⟩) =
        blockSigmaEquiv (fun s ↦ sz s.1) hsum ⟨r, k⟩ ∧
      if g.1 = 0 then r.1 = 0 ∧ (k : ℕ) = (x : ℕ)
      else if g.1 ≤ (t - 1) / 2 then
        if (x : ℕ) < sz g.1 then r.1 = g.1 ∧ (k : ℕ) = (x : ℕ)
        else r.1 = t - g.1 ∧ (k : ℕ) = (x : ℕ) - sz g.1
      else r.1 = t / 2 ∧ (k : ℕ) = (x : ℕ) := by
  let π := orthGroupPerm ht
  let szFin : Fin t → ℕ := fun s ↦ sz s.1
  let eOrd := blockSigmaEquiv (szFin ∘ π) ((Equiv.sum_comp π szFin).trans hsum)
  by_cases hg0 : g.1 = 0
  · let a : Fin t := ⟨0, ht⟩
    have hpa : π a = ⟨0, ht⟩ := orthGroupPerm_zero ht
    have hk : (x : ℕ) < sz (π a).1 := by
      have hdim : orthBlockDim t n g.1 = n := by simp [orthBlockDim, hg0]
      have hx : (x : ℕ) < n := x.2.trans_eq hdim
      rw [hpa, Fin.val_mk, h0]; exact hx
    have hpref_g : ∑ s ∈ Finset.range g.1, orthBlockDim t n s = 0 := by rw [hg0]; simp
    have heq : orthGroupEquiv ht n ⟨g, x⟩ = eOrd ⟨a, ⟨x.1, hk⟩⟩ := Fin.ext (by
      rw [orthGroupEquiv, blockSigmaEquiv_nat_val, hpref_g, blockSigmaEquiv_val_range]
      simp [a])
    exact ⟨π a, ⟨x.1, hk⟩,
      heq ▸ blockPerm_symm_apply_blockSigmaEquiv π szFin hsum a ⟨x.1, hk⟩, by simp [hg0, hpa]⟩
  · by_cases hgp : g.1 ≤ (t - 1) / 2
    · let i := g.1 - 1
      have hi : i < (t - 1) / 2 := by omega
      have hpref := sum_orthOrder_prefix ht sz n h0 hpair i (by omega)
      have hpref_g : ∑ s ∈ Finset.range g.1, orthBlockDim t n s = (1 + 2 * i) * n := by
        rw [show g.1 = 1 + i by omega, sum_orthBlockDim_prefix t n i hi.le]
      have hgoff : (orthGroupEquiv ht n ⟨g, x⟩ : ℕ) = (1 + 2 * i) * n + x.1 := by
        rw [orthGroupEquiv, blockSigmaEquiv_nat_val, hpref_g]
      by_cases hlt : (x : ℕ) < sz g.1
      · let a : Fin t := ⟨1 + 2 * i, by omega⟩
        have hpa : π a = ⟨g.1, by omega⟩ := by
          simpa [i, show i + 1 = g.1 by omega] using orthGroupPerm_pair_left ht hi
        have hk : (x : ℕ) < sz (π a).1 := by rw [hpa]; exact hlt
        have heq : orthGroupEquiv ht n ⟨g, x⟩ = eOrd ⟨a, ⟨x.1, hk⟩⟩ := Fin.ext (by
          rw [hgoff, blockSigmaEquiv_val_range]; dsimp only [a, Function.comp_apply, szFin]
          rw [hpref])
        exact ⟨π a, ⟨x.1, hk⟩,
          heq ▸ blockPerm_symm_apply_blockSigmaEquiv π szFin hsum a ⟨x.1, hk⟩,
          by simp [hg0, hgp, hlt, hpa]⟩
      · let a : Fin t := ⟨2 + 2 * i, by omega⟩
        have hpa : π a = ⟨t - g.1, by omega⟩ := by
          simpa [i, show i + 1 = g.1 by omega] using orthGroupPerm_pair_right ht hi
        have hpr : sz g.1 + sz (t - g.1) = 2 * n := hpair g.1 (by omega) (by omega)
        have hk : (x : ℕ) - sz g.1 < sz (π a).1 := by
          have hdim : orthBlockDim t n g.1 = n + n := by simp [orthBlockDim, hg0, hgp]
          have hx : (x : ℕ) < n + n := x.2.trans_eq hdim
          rw [hpa]; dsimp only; omega
        have heq : orthGroupEquiv ht n ⟨g, x⟩ = eOrd ⟨a, ⟨x.1 - sz g.1, hk⟩⟩ := Fin.ext (by
          rw [hgoff, blockSigmaEquiv_val_range]
          dsimp only [a, Function.comp_apply, szFin]
          rw [show (2 + 2 * i : ℕ) = (1 + 2 * i) + 1 by ring, Finset.sum_range_succ, hpref,
            dite_eq_left (by omega : 1 + 2 * i < t),
            show orthGroupPerm ht ⟨1 + 2 * i, by omega⟩ = ⟨g.1, by omega⟩ by
              simpa [i, show i + 1 = g.1 by omega] using orthGroupPerm_pair_left ht hi]
          dsimp only; omega)
        exact ⟨π a, ⟨x.1 - sz g.1, hk⟩,
          heq ▸ blockPerm_symm_apply_blockSigmaEquiv π szFin hsum a ⟨x.1 - sz g.1, hk⟩,
          by simp [hg0, hgp, hlt, hpa]⟩
    · have hg_eq : g.1 = 1 + (t - 1) / 2 := by have := g.2; omega
      have h2d : 2 ∣ t := by have := g.2; omega
      have hmt : sz (t / 2) = n := by
        have := hpair (t / 2) (by omega) (by omega)
        rw [show t - t / 2 = t / 2 by omega] at this; omega
      let a : Fin t := ⟨t - 1, by omega⟩
      have hpa : π a = ⟨t / 2, by omega⟩ := orthGroupPerm_mid ht h2d
      have hk : (x : ℕ) < sz (π a).1 := by
        have hdim : orthBlockDim t n g.1 = n := by simp [orthBlockDim, hg0, hgp]
        have hx : (x : ℕ) < n := x.2.trans_eq hdim
        rw [hpa, Fin.val_mk, hmt]; exact hx
      have h12 : 1 + 2 * ((t - 1) / 2) = t - 1 := by omega
      have hpref := sum_orthOrder_prefix ht sz n h0 hpair ((t - 1) / 2) (by omega)
      have hpref_g : ∑ s ∈ Finset.range g.1, orthBlockDim t n s = (t - 1) * n := by
        rw [hg_eq, sum_orthBlockDim_prefix t n ((t - 1) / 2) le_rfl, h12]
      have heq : orthGroupEquiv ht n ⟨g, x⟩ = eOrd ⟨a, ⟨x.1, hk⟩⟩ := Fin.ext (by
        rw [orthGroupEquiv, blockSigmaEquiv_nat_val, hpref_g, blockSigmaEquiv_val_range]
        dsimp only [a, Function.comp_apply, szFin]
        rw [← h12, hpref])
      exact ⟨π a, ⟨x.1, hk⟩,
        heq ▸ blockPerm_symm_apply_blockSigmaEquiv π szFin hsum a ⟨x.1, hk⟩,
        by simp [hg0, hgp, hpa]⟩

private lemma epsOrthogonal_parity_eq {t n : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    (hn : lam.colLen 0 ≤ n * t) (horth : (lam.macdonaldCore t).IsOrthogonalDiagram) :
    let m := lam.runnerCount t (n * t)
    Even ((n + 1).choose 2 * t.choose 2 +
        (∑ r ∈ Finset.Ico 1 ((t + 1) / 2), ((m r + 1).choose 2 + (n + 1).choose 2)) +
        (if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
        else 0) + epsOrthogonal t lam n) := by
  intro m
  obtain ⟨_, hpair⟩ := (isOrthogonalDiagram_tCore_iff_runnerCount ht lam hn).mp horth
  obtain ⟨hd1, hd2⟩ := durfee_tCore_eq_sum_orthogonal ht lam hn horth
  rw [epsOrthogonal_def]
  have hico_bij :
      ∑ r ∈ Finset.Ico ((t + 2) / 2) t, (m r + 1).choose 2 =
        ∑ r ∈ Finset.Ico 1 ((t + 1) / 2), (m (t - r) + 1).choose 2 := by
    refine Finset.sum_bij (fun r _ ↦ t - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun s hs ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Ico] at hr ⊢; omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · rw [Finset.mem_Ico] at hs; exact ⟨t - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hr; rw [show t - (t - r) = r by omega]
  have hsum_pair_even :
      Even ((∑ r ∈ Finset.Ico 1 ((t + 1) / 2), (m r + 1).choose 2) +
        (∑ r ∈ Finset.Ico ((t + 2) / 2) t, (m r + 1).choose 2) + (lam.macdonaldCore t).durfee) := by
    rw [hico_bij, hd1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
      fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr; exact choose_two_succ_pair_even (hpair r hr.1 (by omega))
  have hhalf_even :
      Even ((n + 1).choose 2 * t.choose 2 +
          (∑ _ ∈ Finset.Ico 1 ((t + 1) / 2), (n + 1).choose 2) +
          if 2 ∣ t then (n + 1).choose 2 else 0) := by
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, show (t + 1) / 2 - 1 = (t - 1) / 2 by omega,
      show (n + 1).choose 2 * t.choose 2 + ((t - 1) / 2) * (n + 1).choose 2 +
        (if 2 ∣ t then (n + 1).choose 2 else 0) =
        (t.choose 2 + (t - 1) / 2 + if 2 ∣ t then 1 else 0) * (n + 1).choose 2 by
      split_ifs <;> ring]
    exact (choose_two_add_half_parity ht).mul_right _
  have hmid_even :
      Even ((if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
          else 0) + if 2 ∣ t then n * (lam.macdonaldCore t).durfee else 0) := by
    by_cases h2 : 2 ∣ t
    · rw [ite_eq_left h2, ite_eq_left h2, hd2]
      have hcard : n * n * ((t - 2) / 2) = ∑ _ ∈ Finset.Ico ((t + 2) / 2) t, n * n := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm,
          show t - (t + 2) / 2 = (t - 2) / 2 by omega]
      rw [hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
        fun r _ ↦ ?_
      rw [show n * m r + n * n + n * ((m r : ℤ) - n).natAbs =
          n * (m r + n + ((m r : ℤ) - n).natAbs) by ring]
      exact (add_add_natAbs_sub_even (m r) n).mul_left n
    · rw [ite_eq_right h2, ite_eq_right h2]; exact ⟨0, rfl⟩
  rw [Finset.sum_add_distrib]
  have hre : (n + 1).choose 2 * t.choose 2 +
        ((∑ r ∈ Finset.Ico 1 ((t + 1) / 2), (m r + 1).choose 2) +
          ∑ _ ∈ Finset.Ico 1 ((t + 1) / 2), (n + 1).choose 2) +
        (if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
        else 0) +
        ((∑ r ∈ Finset.Ico ((t + 2) / 2) t, (m r + 1).choose 2) + (lam.macdonaldCore t).durfee +
          if 2 ∣ t then (n + 1).choose 2 + n * (lam.macdonaldCore t).durfee else 0) =
      ((∑ r ∈ Finset.Ico 1 ((t + 1) / 2), (m r + 1).choose 2) +
          (∑ r ∈ Finset.Ico ((t + 2) / 2) t, (m r + 1).choose 2) + (lam.macdonaldCore t).durfee) +
        ((n + 1).choose 2 * t.choose 2 +
          (∑ _ ∈ Finset.Ico 1 ((t + 1) / 2), (n + 1).choose 2) +
          if 2 ∣ t then (n + 1).choose 2 else 0) +
        ((if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
          else 0) + if 2 ∣ t then n * (lam.macdonaldCore t).durfee else 0) := by
    by_cases h2 : 2 ∣ t <;> simp only [h2, ↓reduceIte] <;> ring
  rw [hre]
  exact (hsum_pair_even.add hhalf_even).add hmid_even

private lemma frobeniusSplit_univOrthogonal_not_orth {R : Type*} [CommRing R] {t n : ℕ}
    (ht : 1 ≤ t) (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n * t)
    (hnot : ¬ (lam.macdonaldCore t).IsOrthogonalDiagram) :
    let m := lam.runnerCount t (n * t)
    let mFin : Fin t → ℕ := fun r ↦ m r.1
    let mBot : Fin t → ℕ := fun _ ↦ n
    ∀ (hsum_lam : ∑ r : Fin t, mFin r = n * t) (hsum_bot : ∑ r : Fin t, mBot r = n * t)
      (B : Matrix (Fin (n * t)) (Fin (n * t)) (SymmetricFunction R)),
      (∀ (r r' : Fin t) (k : Fin (m r.1)) (ℓ : Fin n),
        B (blockSigmaEquiv mFin hsum_lam ⟨r, k⟩) (blockSigmaEquiv mBot hsum_bot ⟨r', ℓ⟩) = 0 ∨
          (r.1 = 0 ∧ r'.1 = 0) ∨ (r.1 ≠ 0 ∧ (r'.1 = r.1 ∨ r'.1 = t - r.1))) →
      B.det = 0 := by
  intro m mFin mBot hsum_lam hsum_bot B hzero_entry
  classical
  let eLam := blockSigmaEquiv mFin hsum_lam
  let eBot := blockSigmaEquiv mBot hsum_bot
  have hcard_filter (P : Fin t → Prop) [DecidablePred P] (sz : Fin t → ℕ)
      (hsum : ∑ r : Fin t, sz r = n * t) :
      (Finset.univ.filter fun i : Fin (n * t) ↦ P ((blockSigmaEquiv sz hsum).symm i).1).card =
        ∑ r ∈ Finset.univ.filter P, sz r := by
    let e := blockSigmaEquiv sz hsum
    have hsum_eq : (∑ r ∈ Finset.univ.filter P, sz r) =
        ((Finset.univ.filter P).sigma fun r ↦ (Finset.univ : Finset (Fin (sz r)))).card := by
      simp [Finset.card_sigma, Fintype.card_fin]
    rw [hsum_eq]
    refine Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_univ _⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨e q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hq.1⟩, by simp [e]⟩
  rw [isOrthogonalDiagram_tCore_iff_runnerCount ht lam hn] at hnot
  push Not at hnot
  by_cases hm0 : m 0 ≠ n
  · let P : Fin t → Prop := fun r ↦ r.1 = 0
    let S := Finset.univ.filter fun i : Fin (n * t) ↦ P (eLam.symm i).1
    let T := Finset.univ.filter fun j : Fin (n * t) ↦ P (eBot.symm j).1
    have hS : S.card = m 0 := by
      rw [hcard_filter P mFin hsum_lam,
        show Finset.univ.filter P = {⟨0, ht⟩} by ext r; simp [P, Fin.ext_iff], Finset.sum_singleton]
    have hT : T.card = n := by
      rw [hcard_filter P mBot hsum_bot,
        show Finset.univ.filter P = {⟨0, ht⟩} by ext r; simp [P, Fin.ext_iff], Finset.sum_singleton]
    refine det_eq_zero_of_block_card_ne B S T (by omega) fun i j hij ↦ ?_
    obtain ⟨⟨r, k⟩, rfl⟩ := eLam.surjective i
    obtain ⟨⟨r', ℓ⟩, rfl⟩ := eBot.surjective j
    have hij' : ¬ (r.1 = 0 ↔ r'.1 = 0) := by simpa [S, T, eLam, eBot, P] using hij
    have := r.2; have := r'.2
    rcases hzero_entry r r' k ℓ with hz | ⟨_, _⟩ | ⟨_, hr'⟩
    · exact hz
    · exact absurd (by simp_all) hij'
    · rcases hr' with _ | _ <;> exact absurd (by constructor <;> omega) hij'
  · obtain ⟨r₀, hr₀1, hr₀t, hne⟩ := hnot (not_not.mp hm0)
    let P : Fin t → Prop := fun r ↦ r.1 = r₀ ∨ r.1 = t - r₀
    let S := Finset.univ.filter fun i : Fin (n * t) ↦ P (eLam.symm i).1
    let T := Finset.univ.filter fun j : Fin (n * t) ↦ P (eBot.symm j).1
    have hne_card : S.card ≠ T.card := by
      rw [hcard_filter P mFin hsum_lam, hcard_filter P mBot hsum_bot]
      by_cases hmid : r₀ = t - r₀
      · rw [show Finset.univ.filter P = {⟨r₀, hr₀t⟩} by ext r; simp [P, Fin.ext_iff, ← hmid],
          Finset.sum_singleton, Finset.sum_singleton]
        simp only [mFin, mBot]; rw [← hmid] at hne; dsimp only [m] at hne ⊢; omega
      · have hdisj : (⟨r₀, hr₀t⟩ : Fin t) ≠ ⟨t - r₀, by omega⟩ := by simp [Fin.ext_iff, hmid]
        have hf : Finset.univ.filter P = {⟨r₀, hr₀t⟩, ⟨t - r₀, by omega⟩} := by
          ext r; simp [P, Fin.ext_iff]
        rw [hf, Finset.sum_pair hdisj, Finset.sum_pair hdisj]
        change lam.runnerCount t (n * t) r₀ + lam.runnerCount t (n * t) (t - r₀) ≠ n + n; omega
    refine det_eq_zero_of_block_card_ne B S T hne_card fun i j hij ↦ ?_
    obtain ⟨⟨r, k⟩, rfl⟩ := eLam.surjective i
    obtain ⟨⟨r', ℓ⟩, rfl⟩ := eBot.surjective j
    have hij' : ¬ ((r.1 = r₀ ∨ r.1 = t - r₀) ↔ (r'.1 = r₀ ∨ r'.1 = t - r₀)) := by
      simpa [S, T, eLam, eBot, P] using hij
    have := r.2; have := r'.2
    rcases hzero_entry r r' k ℓ with hz | ⟨_, _⟩ | ⟨_, hr'⟩
    · exact hz
    · exact absurd (by constructor <;> omega) hij'
    · rcases hr' with _ | _ <;> exact absurd (by constructor <;> omega) hij'

private lemma succ_lt_add_two_div_two {t i : ℕ} (hi : i < (t - 1) / 2) : i + 1 < (t + 2) / 2 := by
  omega

private lemma succ_le_sub_one_div_two {t i : ℕ} (hi : i < (t - 1) / 2) : i + 1 ≤ (t - 1) / 2 := by
  omega

/-- **Theorem 3.2 (`\label{Thm_AK_o}`, Universal orthogonal factorization under $\varphi_t$)**:
for `1 ≤ t`, `n : ℕ`, and `lam.colLen 0 ≤ n * t`, $\varphi_t(\mathrm{o}_\lambda) = 0$ unless
`lam.macdonaldCore t` is orthogonal, in which case it factors as
$(-1)^{\varepsilon^{\mathrm{o}}_{\lambda; nt}} \mathrm{sgn}(w_t(\lambda; nt))\,
\mathrm{o}_{\lambda^{(0)}} \prod_{r = 1}^{\lfloor (t - 1)/2 \rfloor}
\mathrm{rs}_{\lambda^{(r)}, \lambda^{(t - r)}}$ times $\mathrm{so}^-_{\lambda^{(t/2)}}$ (for even
$t$) or $1$ (for odd $t$). -/
theorem frobeniusSplit_univOrthogonal {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t)
    (lam : YoungDiagram) {n : ℕ} (hn : lam.colLen 0 ≤ n * t) :
    frobeniusSplit R t (univOrthogonal R lam) =
      @ite _ (lam.macdonaldCore t).IsOrthogonalDiagram (Classical.propDecidable _)
        (((((-1 : ℤˣ) ^ epsOrthogonal t lam n *
            Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) : ℤˣ) : ℤ) : SymmetricFunction R) *
          (univOrthogonal R (lam.macdonaldQuot t 0) *
            (∏ r ∈ Finset.Ico 1 ((t + 1) / 2),
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r))) *
            if 2 ∣ t then univOddOrthogonalMinus R (lam.macdonaldQuot t (t / 2)) else 1))
        0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hlam : lam = ⊥ := by
      ext ⟨i, j⟩
      change (i, j) ∈ lam ↔ (i, j) ∈ (⊥ : YoungDiagram)
      simp only [YoungDiagram.mem_iff_lt_colLen, colLen_bot]
      exact ⟨fun h ↦ absurd (h.trans_le ((lam.colLen_anti 0 j j.zero_le).trans
          (by simpa using hn))) (Nat.not_lt_zero i), fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    subst hlam
    have hbot : (⊥ : YoungDiagram).macdonaldCore t = ⊥ := macdonaldCore_bot t
    have horth : ((⊥ : YoungDiagram).macdonaldCore t).IsOrthogonalDiagram :=
      (isOrthogonalDiagram_tCore_iff_runnerCount ht ⊥ hn).mpr ⟨by simp [runnerCount_def],
        fun _ _ _ ↦ by simp [runnerCount_def]⟩
    have he : IsEmpty (Fin (0 * t)) := ⟨fun x ↦ by have := x.2; omega⟩
    rw [ite_eq_left horth, ← univOrthogonal_eq_det ⊥ hn, Matrix.det_isEmpty, map_one]
    have heps : epsOrthogonal t ⊥ 0 = 0 := by simp [epsOrthogonal_def, hbot, runnerCount_def]
    have hico : ∏ r ∈ Finset.Ico 1 ((t + 1) / 2),
        univRational R ((⊥ : YoungDiagram).macdonaldQuot t r)
          ((⊥ : YoungDiagram).macdonaldQuot t (t - r)) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by
        rw [macdonaldQuot_bot, macdonaldQuot_bot, univRational_bot_bot]
    have hmid : (if 2 ∣ t then univOddOrthogonalMinus R ((⊥ : YoungDiagram).macdonaldQuot t (t / 2))
        else 1) = 1 := by
      split_ifs
      · rw [macdonaldQuot_bot, ← univOddOrthogonalMinus_eq_det (n := 0) ⊥ (by simp)]
        exact Matrix.det_isEmpty
      · rfl
    have h0 : univOrthogonal R ((⊥ : YoungDiagram).macdonaldQuot t 0) = 1 := by
      rw [macdonaldQuot_bot, ← univOrthogonal_eq_det (n := 0) ⊥ (by simp)]
      exact Matrix.det_isEmpty
    have hsign : Equiv.Perm.sign ((⊥ : YoungDiagram).runnerSortPerm t (0 * t)) = 1 := by
      rw [sign_runnerSortPerm_bot_mul ht 0]; simp
    rw [heps, hsign, h0, hico, hmid]; simp
  set N := n * t
  set m := lam.runnerCount t N
  let mFin : Fin t → ℕ := fun r ↦ m r.1
  let mBot : Fin t → ℕ := fun _ ↦ n
  have hsum_lam : ∑ r : Fin t, mFin r = N := by
    rw [Fin.sum_univ_eq_sum_range m t]; exact sum_runnerCount ht lam N
  have hsum_bot : ∑ r : Fin t, mBot r = N := by
    simp [mBot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, N, mul_comm]
  let eLam := blockSigmaEquiv mFin hsum_lam
  let eBot := blockSigmaEquiv mBot hsum_bot
  let w_lam := lam.runnerSortPerm t N
  let w_bot := (⊥ : YoungDiagram).runnerSortPerm t N
  rw [← univOrthogonal_eq_det lam hn, AlgHom.map_det]
  set M₀ : Matrix (Fin N) (Fin N) (SymmetricFunction R) :=
    (frobeniusSplit R t).mapMatrix (univOrthogonalMatrix R lam N)
  set B : Matrix (Fin N) (Fin N) (SymmetricFunction R) := M₀.submatrix w_lam w_bot
  have hM₀_det : M₀.det =
      (((Equiv.Perm.sign w_bot * Equiv.Perm.sign w_lam : ℤˣ) : ℤ) : SymmetricFunction R) *
        B.det := by
    rw [det_eq_sign_mul_submatrix M₀ w_lam w_bot, mul_comm (Equiv.Perm.sign w_lam)]
  have hB_entry (r r' : Fin t) (k : Fin (m r.1)) (ℓ : Fin n) :
      B (eLam ⟨r, k⟩) (eBot ⟨r', ℓ⟩) =
        if r.1 = 0 ∧ r'.1 = 0 then
          hsymmZ R (((lam.macdonaldQuot t 0).rowLen k.1 : ℤ) - (k.1 : ℤ) + (ℓ.1 : ℤ) +
            (m 0 : ℤ) - (n : ℤ)) -
            hsymmZ R (((lam.macdonaldQuot t 0).rowLen k.1 : ℤ) - (k.1 : ℤ) - (ℓ.1 : ℤ) +
              (m 0 : ℤ) - (n : ℤ) - 2)
        else if r.1 ≠ 0 ∧ r'.1 = r.1 ∧ r'.1 = t - r.1 then
          hsymmZ R (((lam.macdonaldQuot t r.1).rowLen k.1 : ℤ) - (k.1 : ℤ) + (ℓ.1 : ℤ) +
            (m r.1 : ℤ) - (n : ℤ)) -
            hsymmZ R (((lam.macdonaldQuot t r.1).rowLen k.1 : ℤ) - (k.1 : ℤ) - (ℓ.1 : ℤ) +
              (m r.1 : ℤ) - (n : ℤ) - 1)
        else if r.1 ≠ 0 ∧ r'.1 = r.1 then
          hsymmZ R (((lam.macdonaldQuot t r.1).rowLen k.1 : ℤ) - (k.1 : ℤ) + (ℓ.1 : ℤ) +
            (m r.1 : ℤ) - (n : ℤ))
        else if r.1 ≠ 0 ∧ r'.1 = t - r.1 then
          -hsymmZ R (((lam.macdonaldQuot t r.1).rowLen k.1 : ℤ) - (k.1 : ℤ) - (ℓ.1 : ℤ) +
            (m r.1 : ℤ) - (n : ℤ) - 1)
        else 0 := by
    have hi_val : (eLam ⟨r, k⟩ : ℕ) = (∑ s ∈ Finset.range r.1, m s) + k.1 :=
      blockSigmaEquiv_nat_val m hsum_lam r k
    have hj_val : (eBot ⟨r', ℓ⟩ : ℕ) = r'.1 * n + ℓ.1 := by
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using
        blockSigmaEquiv_nat_val (fun _ ↦ n) hsum_bot r' ℓ
    have heLam_eq : eLam ⟨r, k⟩ = ⟨(∑ s ∈ Finset.range r.1, m s) + k.1,
        hi_val ▸ (eLam ⟨r, k⟩).2⟩ := Fin.ext hi_val
    have heBot_eq : eBot ⟨r', ℓ⟩ = ⟨r'.1 * n + ℓ.1, hj_val ▸ (eBot ⟨r', ℓ⟩).2⟩ := Fin.ext hj_val
    change frobeniusSplit R t (univOrthogonalMatrix R lam N (w_lam (eLam ⟨r, k⟩))
      (w_bot (eBot ⟨r', ℓ⟩))) = _
    rw [heLam_eq, heBot_eq]
    exact frobeniusSplit_univOrthogonal_block_entry ht hn r.2 r'.2 k.2 ℓ.2 _ _
  by_cases horth : (lam.macdonaldCore t).IsOrthogonalDiagram
  · rw [ite_eq_left horth]
    obtain ⟨hm0, hpair⟩ := (isOrthogonalDiagram_tCore_iff_runnerCount ht lam hn).mp horth
    let π := orthGroupPerm ht
    let P_lam := blockPerm π mFin hsum_lam
    let P_bot := blockPerm π mBot hsum_bot
    let B_ord := B.submatrix P_lam.symm P_bot.symm
    have hB_ord_det : B.det =
        (((Equiv.Perm.sign P_lam * Equiv.Perm.sign P_bot : ℤˣ) : ℤ) : SymmetricFunction R) *
          B_ord.det := by
      rw [det_eq_sign_mul_submatrix B P_lam.symm P_bot.symm, Equiv.Perm.sign_symm,
        Equiv.Perm.sign_symm]
    let eOrth := orthGroupEquiv ht n
    let D := orthBlockMatrix R t lam n hpair
    have heLam_eOrth := blockPerm_symm_orthGroupEquiv ht n m hsum_lam hm0 hpair
    have heBot_eOrth := blockPerm_symm_orthGroupEquiv ht n (fun _ ↦ n) hsum_bot rfl
      (fun _ _ _ ↦ by omega)
    have hdiag : B_ord.submatrix eOrth eOrth = Matrix.blockDiagonal' D := by
      refine Matrix.ext fun ⟨g₁, x⟩ ⟨g₂, y⟩ ↦ ?_
      dsimp only [Matrix.submatrix_apply, B_ord]
      obtain ⟨a, k, ha_eq, ha_spec⟩ := heLam_eOrth g₁ x
      obtain ⟨b, ℓ, hb_eq, hb_spec⟩ := heBot_eOrth g₂ y
      rw [ha_eq, hb_eq, hB_entry]
      by_cases hg : g₁ = g₂
      · subst hg; rw [Matrix.blockDiagonal'_apply_eq]
        by_cases hg0 : g₁.1 = 0
        · simp only [hg0, ↓reduceIte] at ha_spec hb_spec
          have hm0' : m 0 = n := hm0
          simp [D, orthBlockMatrix, hg0, ha_spec.1, hb_spec.1, hm0', ha_spec.2, hb_spec.2,
            univOrthogonalMatrix_apply]
        · by_cases hgp : g₁.1 ≤ (t - 1) / 2
          · simp only [hg0, ↓reduceIte, hgp] at ha_spec hb_spec
            have hne0 : g₁.1 ≠ 0 := hg0
            have htr_ne : t - g₁.1 ≠ 0 := by have := g₁.2; omega
            have hne_pair : g₁.1 ≠ t - g₁.1 := by omega
            have htr_tr : t - (t - g₁.1) = g₁.1 := by have := g₁.2; omega
            have hsum_i : m g₁.1 + m (t - g₁.1) = n + n := by
              have := hpair g₁.1 (by omega) (by have := g₁.2; omega); dsimp [m, N] at *; omega
            dsimp only [D, orthBlockMatrix]
            rw [dite_eq_right hg0, dite_eq_left hgp, Matrix.submatrix_apply,
              pairedBlock_entry_fin hsum_i]
            simp only [finCongr_apply, Fin.val_cast]
            by_cases hxk : (x : ℕ) < m g₁.1 <;> by_cases hyl : (y : ℕ) < n
            · rw [dite_eq_left hxk, ite_eq_left hyl]
              rw [ite_eq_left hxk] at ha_spec; rw [ite_eq_left hyl] at hb_spec
              simp [ha_spec.1, hb_spec.1, ha_spec.2, hb_spec.2, hne0, hne_pair]
            · rw [dite_eq_left hxk, ite_eq_right hyl]
              rw [ite_eq_left hxk] at ha_spec; rw [ite_eq_right hyl] at hb_spec
              simp [ha_spec.1, hb_spec.1, ha_spec.2, hb_spec.2, hne0, hne_pair.symm]
            · rw [dite_eq_right hxk, ite_eq_left hyl]
              rw [ite_eq_right hxk] at ha_spec; rw [ite_eq_left hyl] at hb_spec
              simp [ha_spec.1, hb_spec.1, ha_spec.2, hb_spec.2, htr_ne, htr_tr, hne_pair]
            · rw [dite_eq_right hxk, ite_eq_right hyl]
              rw [ite_eq_right hxk] at ha_spec; rw [ite_eq_right hyl] at hb_spec
              simp [ha_spec.1, hb_spec.1, ha_spec.2, hb_spec.2, htr_ne, htr_tr, hne_pair.symm]
          · simp only [hg0, ↓reduceIte, hgp] at ha_spec hb_spec
            have h2d : 2 ∣ t := by have := g₁.2; omega
            have hmt : m (t / 2) = n := by
              have := hpair (t / 2) (by omega) (by omega)
              dsimp [m, N] at *; rw [show t - t / 2 = t / 2 by omega] at this; omega
            have hne0 : t / 2 ≠ 0 := by omega
            have hmid_tr : t / 2 = t - t / 2 := by omega
            dsimp only [D, orthBlockMatrix]; rw [dite_eq_right hg0, dite_eq_right hgp]
            simp [ha_spec.1, hb_spec.1, hmt, ha_spec.2, hb_spec.2, hne0, hmid_tr.symm,
              univOddOrthogonalMinusMatrix_apply]
      · rw [Matrix.blockDiagonal'_apply_ne D x y hg]
        have hdisj : ¬ (a.1 = 0 ∧ b.1 = 0) ∧ ¬ (a.1 ≠ 0 ∧ b.1 = a.1) ∧
            ¬ (a.1 ≠ 0 ∧ b.1 = t - a.1) := by
          have hne_val : g₁.1 ≠ g₂.1 := fun h ↦ hg (Fin.ext h)
          split_ifs at ha_spec <;> split_ifs at hb_spec <;> have := g₁.2 <;> have := g₂.2 <;> omega
        simp only [hdisj.1, hdisj.2.1, hdisj.2.2, ↓reduceIte]
        rw [ite_eq_right (fun h ↦ hdisj.2.1 ⟨h.1, h.2.1⟩)]
    have hB_ord_val : B_ord.det = ∏ g : Fin ((t + 2) / 2), (D g).det := by
      rw [← Matrix.det_submatrix_equiv_self eOrth B_ord, hdiag, Matrix.det_blockDiagonal']
    have hD_zero : (D ⟨0, by omega⟩).det = univOrthogonal R (lam.macdonaldQuot t 0) := by
      dsimp only [D, orthBlockMatrix]; rw [dite_eq_left rfl, Matrix.det_submatrix_equiv_self,
        univOrthogonal_eq_det]
      exact (colLen_macdonaldQuot_le_runnerCount ht hn ht).trans_eq hm0
    have hD_pair (i : Fin ((t - 1) / 2)) :
        (D ⟨i.1 + 1, succ_lt_add_two_div_two i.2⟩).det =
          ((((-1 : ℤˣ) ^ ((m (i.1 + 1) + 1).choose 2 + (n + 1).choose 2) : ℤˣ) : ℤ) :
            SymmetricFunction R) *
            univRational R (lam.macdonaldQuot t (i.1 + 1))
              (lam.macdonaldQuot t (t - (i.1 + 1))) :=
      orthBlockMatrix_pair_det R ht lam hn hpair ⟨i.1 + 1, succ_lt_add_two_div_two i.2⟩
        (Nat.succ_ne_zero _) (succ_le_sub_one_div_two i.2)
    have hD_prod : (∏ g : Fin ((t + 2) / 2), (D g).det) =
        ((((-1 : ℤˣ) ^ ∑ r ∈ Finset.Ico 1 ((t + 1) / 2),
            ((m r + 1).choose 2 + (n + 1).choose 2) : ℤˣ) : ℤ) : SymmetricFunction R) *
          (univOrthogonal R (lam.macdonaldQuot t 0) *
            (∏ r ∈ Finset.Ico 1 ((t + 1) / 2),
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r))) *
            if 2 ∣ t then univOddOrthogonalMinus R (lam.macdonaldQuot t (t / 2)) else 1) := by
      let f : ℕ → SymmetricFunction R := fun g ↦
        if hg : g < (t + 2) / 2 then (D ⟨g, hg⟩).det else 1
      have hprod_rng : (∏ g : Fin ((t + 2) / 2), (D g).det) =
          ∏ g ∈ Finset.Ico 0 ((t + 2) / 2), f g := by
        rw [← Finset.range_eq_Ico, ← Fin.prod_univ_eq_prod_range f]
        exact Fintype.prod_congr _ _ fun g ↦ by dsimp only [f]; rw [dite_eq_left g.2]
      rw [hprod_rng, ← Finset.prod_Ico_consecutive f (by omega : 0 ≤ 1)
          (by omega : 1 ≤ (t + 2) / 2),
        ← Finset.prod_Ico_consecutive f (by omega : 1 ≤ (t + 1) / 2)
          (by omega : (t + 1) / 2 ≤ (t + 2) / 2),
        ← Finset.range_eq_Ico, Finset.range_one, Finset.prod_singleton]
      have hf0 : f 0 = univOrthogonal R (lam.macdonaldQuot t 0) := by simp [f, hD_zero]
      have hD_congr (g₁ g₂ : Fin ((t + 2) / 2)) (hg : g₁ = g₂) : (D g₁).det = (D g₂).det := by
        subst hg; rfl
      have hf_pair : (∏ r ∈ Finset.Ico 1 ((t + 1) / 2), f r) =
          ((((-1 : ℤˣ) ^ ∑ r ∈ Finset.Ico 1 ((t + 1) / 2),
              ((m r + 1).choose 2 + (n + 1).choose 2) : ℤˣ) : ℤ) : SymmetricFunction R) *
            ∏ r ∈ Finset.Ico 1 ((t + 1) / 2),
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r)) := by
        have hcongr : ∀ r ∈ Finset.Ico 1 ((t + 1) / 2), f r =
            ((((-1 : ℤˣ) ^ ((m r + 1).choose 2 + (n + 1).choose 2) : ℤˣ) : ℤ) :
              SymmetricFunction R) *
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r)) := by
          intro r hr; rw [Finset.mem_Ico] at hr
          have hgr : r < (t + 2) / 2 := by omega
          have hmr : r - 1 + 1 = r := by omega
          have hd := hD_pair ⟨r - 1, by omega⟩
          dsimp only [f]
          rw [dite_eq_left hgr,
            hD_congr ⟨r, hgr⟩ ⟨(⟨r - 1, by omega⟩ : Fin ((t - 1) / 2)).1 + 1, by omega⟩
              (Fin.ext (by dsimp only; exact hmr.symm)), hd]
          dsimp only; rw [hmr]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, prod_units_neg_one_pow]
      have hf_mid : (∏ r ∈ Finset.Ico ((t + 1) / 2) ((t + 2) / 2), f r) =
          if 2 ∣ t then univOddOrthogonalMinus R (lam.macdonaldQuot t (t / 2)) else 1 := by
        by_cases h2d : 2 ∣ t
        · rw [ite_eq_left h2d, show (t + 1) / 2 = t / 2 by omega,
            show (t + 2) / 2 = t / 2 + 1 by omega, Nat.Ico_succ_singleton, Finset.prod_singleton]
          dsimp only [f]; rw [dite_eq_left (by omega : t / 2 < (t + 2) / 2)]
          have hmt : m (t / 2) = n := by
            have := hpair (t / 2) (by omega) (by omega)
            dsimp [m, N] at *; rw [show t - t / 2 = t / 2 by omega] at this; omega
          dsimp only [D, orthBlockMatrix]
          rw [dite_eq_right (by omega : t / 2 ≠ 0),
            dite_eq_right (by omega : ¬ t / 2 ≤ (t - 1) / 2),
            Matrix.det_submatrix_equiv_self, univOddOrthogonalMinus_eq_det]
          exact (colLen_macdonaldQuot_le_runnerCount ht hn (by omega)).trans_eq hmt
        · rw [ite_eq_right h2d, show (t + 1) / 2 = (t + 2) / 2 by omega, Finset.Ico_self,
            Finset.prod_empty]
      rw [hf0, hf_pair, hf_mid]; ring
    let u₁ := Equiv.Perm.sign w_bot * Equiv.Perm.sign w_lam
    let u₂ := Equiv.Perm.sign P_lam * Equiv.Perm.sign P_bot
    let u₃ := (-1 : ℤˣ) ^ ∑ r ∈ Finset.Ico 1 ((t + 1) / 2),
      ((m r + 1).choose 2 + (n + 1).choose 2)
    have hsign_tot : u₁ * u₂ * u₃ = (-1 : ℤˣ) ^ epsOrthogonal t lam n * Equiv.Perm.sign w_lam := by
      have hP : u₂ = (-1 : ℤˣ) ^
          (if 2 ∣ t then n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2)
          else 0) := sign_blockPerm_orthGroupPerm_mul ht m hsum_lam hsum_bot hpair
      have hbot : Equiv.Perm.sign w_bot = (-1 : ℤˣ) ^ ((n + 1).choose 2 * t.choose 2) :=
        sign_runnerSortPerm_bot_mul ht n
      have hpow_eq := neg_one_pow_eq_of_even_add (epsOrthogonal_parity_eq ht lam hn horth)
      dsimp [u₁, u₃]; rw [hbot, hP]
      calc ((-1 : ℤˣ) ^ ((n + 1).choose 2 * t.choose 2) * Equiv.Perm.sign w_lam) *
              (-1 : ℤˣ) ^ (if 2 ∣ t then
                n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2) else 0) *
              (-1 : ℤˣ) ^ (∑ r ∈ Finset.Ico 1 ((t + 1) / 2),
                ((m r + 1).choose 2 + (n + 1).choose 2))
          = ((-1 : ℤˣ) ^ ((n + 1).choose 2 * t.choose 2) *
              (-1 : ℤˣ) ^ (∑ r ∈ Finset.Ico 1 ((t + 1) / 2),
                ((m r + 1).choose 2 + (n + 1).choose 2)) *
              (-1 : ℤˣ) ^ (if 2 ∣ t then
                n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2) else 0)) *
              Equiv.Perm.sign w_lam := by ac_rfl
        _ = (-1 : ℤˣ) ^ ((n + 1).choose 2 * t.choose 2 +
              (∑ r ∈ Finset.Ico 1 ((t + 1) / 2), ((m r + 1).choose 2 + (n + 1).choose 2)) +
              (if 2 ∣ t then
                n * (∑ r ∈ Finset.Ico ((t + 2) / 2) t, m r) + n * n * ((t - 2) / 2) else 0)) *
              Equiv.Perm.sign w_lam := by rw [← pow_add, ← pow_add]
        _ = (-1 : ℤˣ) ^ epsOrthogonal t lam n * Equiv.Perm.sign w_lam := by rw [hpow_eq]
    rw [hM₀_det, hB_ord_det, hB_ord_val, hD_prod]
    change ((u₁ : ℤ) : SymmetricFunction R) * (((u₂ : ℤ) : SymmetricFunction R) *
        (((u₃ : ℤ) : SymmetricFunction R) * _)) = _
    simp only [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, hsign_tot]; rfl
  · rw [ite_eq_right horth, hM₀_det]
    have hzero : B.det = 0 := by
      refine frobeniusSplit_univOrthogonal_not_orth ht lam hn horth hsum_lam hsum_bot B
        fun r r' k ℓ ↦ ?_
      rw [hB_entry r r' k ℓ]
      split_ifs with h0 hmid hrr' htr
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr ⟨hmid.1, Or.inl hmid.2.1⟩)
      · exact Or.inr (Or.inr ⟨hrr'.1, Or.inl hrr'.2⟩)
      · exact Or.inr (Or.inr ⟨htr.1, Or.inr htr.2⟩)
      · exact Or.inl rfl
    rw [hzero, mul_zero]

end OrthogonalFactorization

/-! ### 2. Section 5.2 Worked Example ($t = 4, n = 3, \lambda = (12^3, 8^3, 7^2, 3^2, 2)$) -/

section Example42

/-- Partition $\lambda = (12, 12, 12, 8, 8, 8, 7, 7, 3, 3, 2)$ of Section 5.2
(`main.tex:1167`). -/
def example42Diagram : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![12, 12, 12, 8, 8, 8, 7, 7, 3, 3, 2]
    (Fin.antitone_iff_succ_le.mpr (by decide))

/-- $4$-core $\mathrm{core}_4(\lambda) = (4, 1, 1)$ of Section 5.2 (`main.tex:1168`). -/
def example42Core : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![4, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

private def example42WVec : Fin 12 → Fin 12 := ![3, 6, 11, 2, 9, 1, 5, 8, 0, 4, 7, 10]
private def example42WInvVec : Fin 12 → Fin 12 := ![8, 5, 3, 0, 9, 6, 1, 10, 7, 4, 11, 2]

/-- Runner-sorting permutation $w_4(\lambda; 12) = [3, 6, 11, 2, 9, 1, 5, 8, 0, 4, 7, 10]$
(`main.tex:1196–1197`). -/
def example42W : Equiv.Perm (Fin 12) where
  toFun := example42WVec
  invFun := example42WInvVec
  left_inv := by decide
  right_inv := by decide

private lemma example42Diagram_colLen_le : example42Diagram.colLen 0 ≤ 3 * 4 :=
  (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by decide)

private lemma example42Diagram_betaNumber (i : Fin 12) :
    example42Diagram.betaNumber 12 i =
      (![23, 22, 21, 16, 15, 14, 12, 11, 6, 5, 3, 0] : Fin 12 → ℕ) i := by
  fin_cases i <;> simp [betaNumber_def, example42Diagram, rowLen_ofRowLensFin_nat]

private lemma example42Core_betaNumber (i : Fin 12) :
    example42Core.betaNumber 12 i =
      (![15, 11, 10, 8, 7, 6, 5, 4, 3, 2, 1, 0] : Fin 12 → ℕ) i := by
  fin_cases i <;> simp [betaNumber_def, example42Core, rowLen_ofRowLensFin_nat]

private lemma runnerCount_12_eq_fin {μ : YoungDiagram} (v : Fin 12 → ℕ)
    (hβ : ∀ i : Fin 12, μ.betaNumber 12 i = v i) (r : ℕ) :
    μ.runnerCount 4 12 r = ((Finset.univ : Finset (Fin 12)).filter fun i ↦ v i % 4 = r).card := by
  rw [runnerCount_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    rw [← hβ ⟨i, hi.1⟩]; exact hi.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, by rw [hβ i]; exact hi⟩, rfl⟩

private lemma example42Diagram_runnerCount (r : Fin 4) :
    example42Diagram.runnerCount 4 12 r.1 = (![3, 2, 3, 4] : Fin 4 → ℕ) r := by
  rw [runnerCount_12_eq_fin _ example42Diagram_betaNumber]; fin_cases r <;> decide

private lemma example42Core_runnerCount (r : Fin 4) :
    example42Core.runnerCount 4 12 r.1 = (![3, 2, 3, 4] : Fin 4 → ℕ) r := by
  rw [runnerCount_12_eq_fin _ example42Core_betaNumber]; fin_cases r <;> decide

private lemma example42Core_isCore : example42Core.IsCore 4 := by
  rw [YoungDiagram.isCore_iff_intBetaNumber_sub_mem (by omega)]
  intro i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega with rfl | rfl | rfl | hi
  · exact ⟨1, by simp [YoungDiagram.intBetaNumber_apply, example42Core, rowLen_ofRowLensFin_nat]⟩
  · exact ⟨4, by simp [YoungDiagram.intBetaNumber_apply, example42Core, rowLen_ofRowLensFin_nat]⟩
  · exact ⟨5, by simp [YoungDiagram.intBetaNumber_apply, example42Core, rowLen_ofRowLensFin_nat]⟩
  · exact ⟨i + 4, by
      simp only [YoungDiagram.intBetaNumber_apply, example42Core, rowLen_ofRowLensFin_nat,
        dite_eq_right (by omega : ¬ i < 3), dite_eq_right (by omega : ¬ i + 4 < 3)]
      omega⟩

/-- Exact $4$-core identity `example42Diagram.macdonaldCore 4 = example42Core` and orthogonality. -/
theorem example42Diagram_tCore :
    example42Diagram.macdonaldCore 4 = example42Core ∧
      (example42Diagram.macdonaldCore 4).IsOrthogonalDiagram := by
  have hcol_c : example42Core.colLen 0 ≤ 3 * 4 :=
    (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by decide)
  have ht : example42Diagram.macdonaldCore 4 = example42Core := by
    rw [← macdonaldCore_of_isCore example42Core_isCore]
    exact tCore_eq_of_runnerCount_eq (by omega) example42Diagram_colLen_le hcol_c fun r hr ↦ by
      rw [show r = (⟨r, hr⟩ : Fin 4).1 from rfl, example42Diagram_runnerCount,
        example42Core_runnerCount]
  have horth : (example42Diagram.macdonaldCore 4).IsOrthogonalDiagram :=
    (isOrthogonalDiagram_tCore_iff_runnerCount (by omega) example42Diagram
      example42Diagram_colLen_le).mpr
      ⟨example42Diagram_runnerCount 0, fun r hr1 hrt ↦ by
        rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl | rfl | rfl
        · exact show example42Diagram.runnerCount 4 12 (1 : Fin 4).1 +
              example42Diagram.runnerCount 4 12 (3 : Fin 4).1 = 6 by
            rw [example42Diagram_runnerCount, example42Diagram_runnerCount]; decide
        · exact show example42Diagram.runnerCount 4 12 (2 : Fin 4).1 +
              example42Diagram.runnerCount 4 12 (2 : Fin 4).1 = 6 by
            rw [example42Diagram_runnerCount]; decide
        · exact show example42Diagram.runnerCount 4 12 (3 : Fin 4).1 +
              example42Diagram.runnerCount 4 12 (1 : Fin 4).1 = 6 by
            rw [example42Diagram_runnerCount, example42Diagram_runnerCount]; decide⟩
  exact ⟨ht, horth⟩

/-- Exact equality `example42Diagram.runnerSortPerm 4 12 = example42W` and sign `-1`. -/
theorem example42Diagram_runnerSortPerm :
    example42Diagram.runnerSortPerm 4 12 = example42W ∧
      Equiv.Perm.sign (example42Diagram.runnerSortPerm 4 12) = -1 := by
  have hw : example42W = example42Diagram.runnerSortPerm 4 12 := by
    rw [eq_runnerSortPerm_iff_mod_mono]
    constructor
    · intro j₁ j₂ hj
      simp only [example42Diagram_betaNumber]; revert j₁ j₂ hj; decide
    · intro j₁ j₂ hj hmod
      simp only [example42Diagram_betaNumber] at hmod; revert j₁ j₂ hj hmod; decide
  have hsign : Equiv.Perm.sign example42W = -1 := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ]
    have hc : (Finset.univ.filter fun p : Fin 12 × Fin 12 ↦
        p.1 < p.2 ∧ example42W p.2 < example42W p.1).card = 31 := by decide
    rw [hc]; decide
  exact ⟨hw.symm, hw ▸ hsign⟩

private lemma macdonaldQuot_example42_aux {r offset m : ℕ} (hr : r < 4)
    (hoffset : offset = ∑ s ∈ Finset.range r, example42Diagram.runnerCount 4 12 s)
    (hm : m = example42Diagram.runnerCount 4 12 r)
    (q : YoungDiagram) (hq : q.colLen 0 ≤ m) (hoff : offset + m ≤ 12)
    (hmatch : ∀ k (hk : k < m),
      example42Diagram.betaNumber 12 (example42W ⟨offset + k, by omega⟩) =
        4 * q.betaNumber m k + r) :
    example42Diagram.macdonaldQuot 4 r = q := by
  refine eq_of_betaNumber_eq
    (colLen_macdonaldQuot_le_runnerCount (by omega) example42Diagram_colLen_le hr)
    (hq.trans_eq hm) ?_
  intro k hk
  have hk' : k < example42Diagram.runnerCount 4 12 r := by simpa [show 3 * 4 = 12 by rfl] using hk
  have hk_m : k < m := hk'.trans_eq hm.symm
  have hβ := betaNumber_runnerSortPerm_block_offset_eq (by omega) example42Diagram_colLen_le hr hk
  rw [example42Diagram_runnerSortPerm.1] at hβ
  have h34 : 3 * 4 = 12 := rfl
  have hcast : (⟨(∑ s ∈ Finset.range r, example42Diagram.runnerCount 4 12 s) + k, by
      have := sum_runnerCount_le_of_lt (by omega) example42Diagram 12 r hr
      rw [Finset.sum_range_succ] at this; omega⟩ : Fin 12) =
      ⟨offset + k, by omega⟩ := Fin.ext (by dsimp only; rw [← hoffset])
  rw [hcast, hmatch k hk_m, hm] at hβ
  simp_rw [h34] at hβ hk ⊢
  omega

/-- Exact 4-quotients of `example42Diagram`: `(2,2), (4,1), (3,2,1), (2,1,1)`
(`main.tex:1171–1172`). -/
theorem example42Diagram_macdonaldQuot :
    example42Diagram.macdonaldQuot 4 0 =
        YoungDiagram.ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide)) ∧
      example42Diagram.macdonaldQuot 4 1 =
        YoungDiagram.ofRowLensFin ![4, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) ∧
      example42Diagram.macdonaldQuot 4 2 =
        YoungDiagram.ofRowLensFin ![3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) ∧
      example42Diagram.macdonaldQuot 4 3 =
        YoungDiagram.ofRowLensFin ![2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  have hm0 : example42Diagram.runnerCount 4 12 0 = 3 := example42Diagram_runnerCount 0
  have hm1 : example42Diagram.runnerCount 4 12 1 = 2 := example42Diagram_runnerCount 1
  have hm2 : example42Diagram.runnerCount 4 12 2 = 3 := example42Diagram_runnerCount 2
  have hm3 : example42Diagram.runnerCount 4 12 3 = 4 := example42Diagram_runnerCount 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine macdonaldQuot_example42_aux (r := 0) (offset := 0) (by decide) (by simp) hm0.symm _
      ((colLen_zero_ofRowLensFin_le _ _).trans (by decide)) (by decide) ?_
    intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;>
      simp [betaNumber_def, example42W, example42WVec, example42Diagram, rowLen_ofRowLensFin_nat]
  · refine macdonaldQuot_example42_aux (r := 1) (offset := 3) (by decide) (by simp [hm0])
      hm1.symm _ (colLen_zero_ofRowLensFin_le _ _) (by decide) ?_
    intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;>
      simp [betaNumber_def, example42W, example42WVec, example42Diagram, rowLen_ofRowLensFin_nat]
  · refine macdonaldQuot_example42_aux (r := 2) (offset := 5) (by decide)
      (by simp [Finset.sum_range_succ, hm0, hm1]) hm2.symm _
      (colLen_zero_ofRowLensFin_le _ _) (by decide) ?_
    intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;>
      simp [betaNumber_def, example42W, example42WVec, example42Diagram, rowLen_ofRowLensFin_nat]
  · refine macdonaldQuot_example42_aux (r := 3) (offset := 8) (by decide)
      (by simp [Finset.sum_range_succ, hm0, hm1, hm2]) hm3.symm _
      ((colLen_zero_ofRowLensFin_le _ _).trans (by decide)) (by decide) ?_
    intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl <;>
      simp [betaNumber_def, example42W, example42WVec, example42Diagram, rowLen_ofRowLensFin_nat]

/-- **Section 5.2 worked example (`\label{Sec_example}`, `main.tex:1164–1253`)**:
for every commutative ring `R`, at $t = 4$, $n = 3$, and
$\lambda = (12, 12, 12, 8, 8, 8, 7, 7, 3, 3, 2)$, we have `epsOrthogonal 4 example42Diagram 3 = 20`,
and $\varphi_4(\mathrm{o}_\lambda) = -\,\mathrm{o}_{(2,2)}\,\mathrm{rs}_{(4,1),(2,1,1)}\,
\mathrm{so}^-_{(3,2,1)}$, which is nonzero whenever `R` is nontrivial. -/
theorem frobeniusSplit_univOrthogonal_example42 {R : Type*} [CommRing R] :
    let q0 := YoungDiagram.ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let q1 := YoungDiagram.ofRowLensFin ![4, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let q2 := YoungDiagram.ofRowLensFin ![3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let q3 := YoungDiagram.ofRowLensFin ![2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    epsOrthogonal 4 example42Diagram 3 = 20 ∧
      frobeniusSplit R 4 (univOrthogonal R example42Diagram) =
        -(univOrthogonal R q0 * univRational R q1 q3 * univOddOrthogonalMinus R q2) ∧
      (∀ [Nontrivial R], frobeniusSplit R 4 (univOrthogonal R example42Diagram) ≠ 0) := by
  intro q0 q1 q2 q3
  have hm3 : example42Diagram.runnerCount 4 12 3 = 4 := example42Diagram_runnerCount 3
  have heps : epsOrthogonal 4 example42Diagram 3 = 20 := by
    rw [epsOrthogonal_def, example42Diagram_tCore.1]
    have hdur : example42Core.durfee = 1 := by
      have h := (durfee_tCore_eq_sum_orthogonal (by omega : 1 ≤ 4) example42Diagram
        example42Diagram_colLen_le example42Diagram_tCore.2).2
      rw [example42Diagram_tCore.1] at h
      rw [h, show Finset.Ico ((4 + 2) / 2) 4 = {3} by decide, Finset.sum_singleton,
        show 3 * 4 = 12 by rfl, hm3]
      decide
    rw [hdur, show Finset.Ico ((4 + 2) / 2) 4 = {3} by decide, Finset.sum_singleton,
      show 3 * 4 = 12 by rfl, hm3]
    decide
  have hfact : frobeniusSplit R 4 (univOrthogonal R example42Diagram) =
      -(univOrthogonal R q0 * univRational R q1 q3 * univOddOrthogonalMinus R q2) := by
    rw [frobeniusSplit_univOrthogonal (by omega) example42Diagram example42Diagram_colLen_le,
      ite_eq_left example42Diagram_tCore.2, heps, show 3 * 4 = 12 by rfl,
      example42Diagram_runnerSortPerm.2,
      show Finset.Ico 1 ((4 + 1) / 2) = {1} by decide, Finset.prod_singleton,
      ite_eq_left (by decide : 2 ∣ 4),
      show 4 - 1 = 3 by rfl, show 4 / 2 = 2 by rfl,
      example42Diagram_macdonaldQuot.1, example42Diagram_macdonaldQuot.2.1,
      example42Diagram_macdonaldQuot.2.2.1, example42Diagram_macdonaldQuot.2.2.2,
      show ((-1 : ℤˣ) ^ 20 * -1 : ℤˣ) = -1 by decide]
    simp; rfl
  refine ⟨heps, hfact, ?_⟩
  intro _
  rw [hfact, neg_ne_zero]
  have htop := isTopPoly_mul (isTopPoly_mul (isTopPoly_univOrthogonal R 3 q0)
      (isTopPoly_univRational R 3 q1 q3)) (isTopPoly_univOddOrthogonalMinus R 3 q2)
  have hdom := isRowDom_mul (isRowDom_mul (isRowDom_diagramSchurPoly (R := R) (N := 3) (ξ := q0)
      ((colLen_zero_ofRowLensFin_le _ _).trans (by decide)))
    (isRowDom_mul (isRowDom_diagramSchurPoly (R := R) (N := 3) (ξ := q1)
        ((colLen_zero_ofRowLensFin_le _ _).trans (by decide)))
      (isRowDom_diagramSchurPoly (R := R) (N := 3) (ξ := q3)
        ((colLen_zero_ofRowLensFin_le _ _).trans (by decide)))))
    (isRowDom_diagramSchurPoly (R := R) (N := 3) (ξ := q2)
      ((colLen_zero_ofRowLensFin_le _ _).trans (by decide)))
  exact ne_zero_of_isTopPoly_of_isRowDom htop hdom

end Example42

end Papers.arxiv_2212_07343
