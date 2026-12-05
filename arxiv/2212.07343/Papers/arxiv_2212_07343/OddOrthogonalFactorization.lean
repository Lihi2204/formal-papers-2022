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
# Universal Odd-Orthogonal Character Factorization (Theorem 3.4 and Footnote 1)

This module formalizes Theorem 3.4 (`\label{Thm_AK_so}`, `main.tex:786–810`, Section 5.5
`1457–1526`) factoring $\varphi_t(\mathrm{so}_\lambda)$ into paired rational factors and (for
odd $t$) $\mathrm{so}_{\lambda^{((t - 1)/2)}}$, together with the Footnote 1 sign-correction
witness ($\lambda = \emptyset, t = 3, n = 1$) and a nontrivial witness ($\lambda = (4, 3), t = 3,
n = 1$) from Seamus P. Albion, *Universal characters twisted by roots of unity*,
`arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2212_07343.frobeniusSplit_univOddOrthogonal`: Theorem 3.4.
- `Papers.arxiv_2212_07343.frobeniusSplit_univOddOrthogonal_footnote1_witness`: Footnote 1
  witness (`main.tex:798–801`) at $\lambda = \emptyset, t = 3, n = 1$.
- `Papers.arxiv_2212_07343.frobeniusSplit_univOddOrthogonal_witness`: nontrivial witness at
  $\lambda = (4, 3), t = 3, n = 1$, including non-vanishing over every nontrivial `CommRing`.
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction YoungDiagram

/-! ### 1. Theorem 3.4: Universal Odd-Orthogonal Factorization ($\mathrm{so}_\lambda$) -/

private def oddOrderFun (t a : ℕ) : ℕ :=
  if t % 2 = 1 ∧ a = 0 then (t - 1) / 2
  else if (a - t % 2) % 2 = 0 then (a - t % 2) / 2
  else t - 1 - (a - t % 2) / 2

private def oddPosFun (t r : ℕ) : ℕ :=
  if 2 * r + 1 = t then 0
  else if 2 * r + 1 < t then 2 * r + t % 2
  else 2 * (t - 1 - r) + 1 + t % 2

private def oddGroupPerm {t : ℕ} (ht : 1 ≤ t) : Equiv.Perm (Fin t) where
  toFun a := ⟨oddOrderFun t a.1, by unfold oddOrderFun; have := a.2; split_ifs <;> omega⟩
  invFun r := ⟨oddPosFun t r.1, by unfold oddPosFun; have := r.2; split_ifs <;> omega⟩
  left_inv a := Fin.ext (by
    dsimp only; unfold oddOrderFun oddPosFun; have := a.2; split_ifs <;> omega)
  right_inv r := Fin.ext (by
    dsimp only; unfold oddOrderFun oddPosFun; have := r.2; split_ifs <;> omega)

private lemma oddGroupPerm_mid {t : ℕ} (ht : 1 ≤ t) (hmod : t % 2 = 1) :
    oddGroupPerm ht ⟨0, ht⟩ = ⟨(t - 1) / 2, by omega⟩ :=
  Fin.ext (by change oddOrderFun t 0 = (t - 1) / 2; unfold oddOrderFun; split_ifs <;> omega)

private lemma oddGroupPerm_pair_left {t : ℕ} (ht : 1 ≤ t) {i : ℕ} (hi : i < t / 2) :
    oddGroupPerm ht ⟨t % 2 + 2 * i, by omega⟩ = ⟨i, by omega⟩ :=
  Fin.ext (by change oddOrderFun t (t % 2 + 2 * i) = i; unfold oddOrderFun; split_ifs <;> omega)

private lemma oddGroupPerm_pair_right {t : ℕ} (ht : 1 ≤ t) {i : ℕ} (hi : i < t / 2) :
    oddGroupPerm ht ⟨t % 2 + 2 * i + 1, by omega⟩ = ⟨t - 1 - i, by omega⟩ :=
  Fin.ext (by
    change oddOrderFun t (t % 2 + 2 * i + 1) = t - 1 - i; unfold oddOrderFun
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega)

private lemma pair_mid_eq {t n : ℕ} (sz : ℕ → ℕ) (ht_odd : t % 2 = 1)
    (hpair : ∀ r < t, sz r + sz (t - 1 - r) = 2 * n) : sz ((t - 1) / 2) = n := by
  have := hpair ((t - 1) / 2) (by omega)
  rw [show t - 1 - (t - 1) / 2 = (t - 1) / 2 by omega] at this; omega

private lemma sign_blockPerm_oddGroupPerm_mul {t N n : ℕ} (ht : 1 ≤ t) (m : ℕ → ℕ)
    (hsum_lam : ∑ r : Fin t, m r.1 = N) (hsum_bot : ∑ _ : Fin t, n = N)
    (hpair : ∀ r < t, m r + m (t - 1 - r) = 2 * n) :
    Equiv.Perm.sign (blockPerm (oddGroupPerm ht) (fun r ↦ m r.1) hsum_lam) *
        Equiv.Perm.sign (blockPerm (oddGroupPerm ht) (fun _ ↦ n) hsum_bot) =
      (-1 : ℤˣ) ^
        (if 2 ∣ t then 0
        else n * (∑ r ∈ Finset.range ((t - 1) / 2), m r) + n * n * ((t - 1) / 2)) := by
  let π := oddGroupPerm ht; let f : Fin t × Fin t → ℕ := fun p ↦ m p.1.1 * m p.2.1 + n * n
  let S := Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 < p.2 ∧ π.symm p.2 < π.symm p.1
  let S_mid := S.filter fun p ↦ 2 * p.2.1 + 1 = t
  let S_rest := S.filter fun p ↦ 2 * p.2.1 + 1 ≠ t
  let midVal := if 2 ∣ t then 0
    else n * (∑ r ∈ Finset.range ((t - 1) / 2), m r) + n * n * ((t - 1) / 2)
  have hS_cond (p : Fin t × Fin t) :
      p ∈ S ↔ p.1.1 < p.2.1 ∧ oddPosFun t p.2.1 < oddPosFun t p.1.1 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; rfl
  rw [sign_blockPerm, sign_blockPerm, ← pow_add]
  have hsum_comb : (∑ r₁ : Fin t, ∑ r₂ : Fin t,
        if r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ then m r₁.1 * m r₂.1 else 0) +
      (∑ r₁ : Fin t, ∑ r₂ : Fin t,
        if r₁ < r₂ ∧ π.symm r₂ < π.symm r₁ then n * n else 0) = ∑ p ∈ S, f p := by
    rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
    rw [← Fintype.sum_prod_type (fun p : Fin t × Fin t ↦
      (if p.1 < p.2 ∧ π.symm p.2 < π.symm p.1 then m p.1.1 * m p.2.1 else 0) +
        if p.1 < p.2 ∧ π.symm p.2 < π.symm p.1 then n * n else 0), Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp [f]; split_ifs <;> omega
  have hpart : ∑ p ∈ S, f p = (∑ p ∈ S_mid, f p) + ∑ p ∈ S_rest, f p :=
    (Finset.sum_filter_add_sum_filter_not S (fun p ↦ 2 * p.2.1 + 1 = t) f).symm
  have hrest_even : Even (∑ p ∈ S_rest, f p) := by
    let S_L := S_rest.filter fun p ↦ 2 * p.1.1 + 1 < t
    let S_R := S_rest.filter fun p ↦ t < 2 * p.1.1 + 1
    have hsplit_rest : ∑ p ∈ S_rest, f p = (∑ p ∈ S_L, f p) + ∑ p ∈ S_R, f p := by
      rw [← Finset.sum_filter_add_sum_filter_not S_rest (fun p ↦ 2 * p.1.1 + 1 < t)]
      refine congrArg _ (Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl)
      simp only [S_rest, S_R, Finset.mem_filter, hS_cond]
      refine ⟨fun ⟨⟨hp, hne⟩, _⟩ ↦ ⟨⟨hp, hne⟩, ?_⟩, fun ⟨⟨hp, hne⟩, _⟩ ↦ ⟨⟨hp, hne⟩, by omega⟩⟩
      have : 2 * p.1.1 + 1 ≠ t := by unfold oddPosFun at hp; split_ifs at hp <;> omega
      omega
    have hbij : ∑ p ∈ S_R, f p = ∑ p ∈ S_L, f (⟨t - 1 - p.1.1, by omega⟩, p.2) := by
      symm; refine Finset.sum_bij (fun p _ ↦ (⟨t - 1 - p.1.1, by omega⟩, p.2))
        (fun p hp ↦ by
          simp only [S_L, S_R, S_rest, Finset.mem_filter, hS_cond] at hp ⊢
          have := p.1.2; have := p.2.2; unfold oddPosFun at hp ⊢; split_ifs at hp ⊢ <;> omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Prod.mk.injEq, Fin.ext_iff] at h
          simp only [S_L, S_rest, Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2))
        (fun q hq ↦ ⟨(⟨t - 1 - q.1.1, by omega⟩, q.2), by
          simp only [S_R, S_rest, S_L, Finset.mem_filter, hS_cond] at hq ⊢
          have := q.1.2; have := q.2.2; unfold oddPosFun at hq ⊢; split_ifs at hq ⊢ <;> omega,
          Prod.ext (Fin.ext (by dsimp; have := q.1.2; omega)) rfl⟩) (fun _ _ ↦ rfl)
    rw [hsplit_rest, hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
      fun p hp ↦ ?_
    simp only [S_L, S_rest, Finset.mem_filter] at hp
    rw [show f p + f (⟨t - 1 - p.1.1, by omega⟩, p.2) =
        (m p.1.1 + m (t - 1 - p.1.1)) * m p.2.1 + 2 * (n * n) by dsimp [f]; ring,
      hpair p.1.1 p.1.2]; exact ⟨n * m p.2.1 + n * n, by ring⟩
  have hmid_val : ∑ p ∈ S_mid, f p = midVal := by
    by_cases h2 : 2 ∣ t
    · rw [show midVal = 0 from ite_eq_left h2]; exact Finset.sum_eq_zero fun p hp ↦ by
        simp only [S_mid, Finset.mem_filter] at hp; obtain ⟨k, rfl⟩ := h2; omega
    · rw [show midVal = n * (∑ r ∈ Finset.range ((t - 1) / 2), m r) + n * n * ((t - 1) / 2)
        from ite_eq_right h2]
      have hmt := pair_mid_eq m (by omega) hpair
      have hsum_mid : ∑ p ∈ S_mid, f p = ∑ r ∈ Finset.range ((t - 1) / 2), (n * m r + n * n) :=
        Finset.sum_bij (fun p _ ↦ p.1.1)
          (fun p hp ↦ Finset.mem_range.mpr (by
            simp only [S_mid, Finset.mem_filter, hS_cond] at hp; omega))
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext (Fin.ext h) (Fin.ext (by
            simp only [S_mid, Finset.mem_filter] at hp₁ hp₂; omega)))
          (fun r hr ↦ ⟨(⟨r, by rw [Finset.mem_range] at hr; omega⟩, ⟨(t - 1) / 2, by omega⟩), by
            rw [Finset.mem_range] at hr; simp only [S_mid, Finset.mem_filter, hS_cond]
            unfold oddPosFun; split_ifs <;> omega, rfl⟩)
          (fun p hp ↦ by
            simp only [S_mid, Finset.mem_filter] at hp; dsimp [f]
            rw [show p.2.1 = (t - 1) / 2 by omega, hmt, mul_comm (m p.1.1) n])
      rw [hsum_mid, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_comm ((t - 1) / 2)]
  rw [hsum_comb, hpart, hmid_val]; obtain ⟨k, hk⟩ := hrest_even
  exact neg_one_pow_eq_of_even_add ⟨midVal + k, by omega⟩

private def oddBlockDim (t n g : ℕ) : ℕ := if t % 2 = 1 ∧ g = 0 then n else n + n

private lemma sum_oddBlockDim_prefix (t n : ℕ) :
    ∀ k ≤ t / 2, ∑ g ∈ Finset.range (t % 2 + k), oddBlockDim t n g = (t % 2 + 2 * k) * n := by
  intro k; induction k with
  | zero => intro _; rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, oddBlockDim]
  | succ k ih =>
    intro hk; rw [show t % 2 + (k + 1) = (t % 2 + k) + 1 by ring, Finset.sum_range_succ,
      ih (by omega), oddBlockDim, ite_eq_right (by omega)]; ring

private lemma sum_oddBlockDim (t n : ℕ) :
    ∑ g : Fin ((t + 1) / 2), oddBlockDim t n g.1 = n * t := by
  rw [Fin.sum_univ_eq_sum_range (oddBlockDim t n) ((t + 1) / 2),
    show (t + 1) / 2 = t % 2 + t / 2 by omega, sum_oddBlockDim_prefix t n (t / 2) le_rfl,
    mul_comm]; congr 1; omega

private def oddGroupEquiv (t n : ℕ) :
    (g : Fin ((t + 1) / 2)) × Fin (oddBlockDim t n g.1) ≃ Fin (n * t) :=
  blockSigmaEquiv (fun g : Fin ((t + 1) / 2) ↦ oddBlockDim t n g.1) (sum_oddBlockDim t n)

private lemma sum_oddOrder_prefix {t : ℕ} (ht : 1 ≤ t) (sz : ℕ → ℕ) (n : ℕ)
    (hpair : ∀ r < t, sz r + sz (t - 1 - r) = 2 * n) : ∀ k ≤ t / 2,
      (∑ j ∈ Finset.range (t % 2 + 2 * k),
        if hj : j < t then sz (oddGroupPerm ht ⟨j, hj⟩).1 else 0) = (t % 2 + 2 * k) * n := by
  intro k; induction k with
  | zero =>
    intro _; rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod; · simp [hmod]
    rw [hmod, Nat.mul_zero, add_zero, Finset.range_one, Finset.sum_singleton,
      dite_eq_left (by omega : 0 < t), oddGroupPerm_mid ht hmod, Fin.val_mk,
      pair_mid_eq sz hmod hpair, one_mul]
  | succ k ih =>
    intro hk; have hlt : k < t / 2 := by omega
    rw [show t % 2 + 2 * (k + 1) = (t % 2 + 2 * k) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih (by omega), dite_eq_left (by omega : t % 2 + 2 * k < t),
      dite_eq_left (by omega : t % 2 + 2 * k + 1 < t),
      congrArg Fin.val (oddGroupPerm_pair_left ht hlt),
      congrArg Fin.val (oddGroupPerm_pair_right ht hlt), add_assoc, hpair k (by omega)]; ring

private noncomputable def oddBlockMatrix (R : Type*) [CommRing R] (t : ℕ)
    (lam : YoungDiagram) (n : ℕ) (hpair : ∀ r < t,
      lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - 1 - r) = 2 * n)
    (g : Fin ((t + 1) / 2)) :
    Matrix (Fin (oddBlockDim t n g.1)) (Fin (oddBlockDim t n g.1)) (SymmetricFunction R) :=
  if hg0 : t % 2 = 1 ∧ g.1 = 0 then
    (univOddOrthogonalMatrix R (lam.macdonaldQuot t ((t - 1) / 2)) n).submatrix
      (finCongr (by simp [oddBlockDim, hg0])) (finCongr (by simp [oddBlockDim, hg0]))
  else
    let r := g.1 - t % 2
    have hsum : lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - 1 - r) = n + n := by
      have := hpair r (by have := g.2; omega); omega
    (((pairedRunnerBlockMatrix R n 1
          (fun k : Fin (lam.runnerCount t (n * t) r) ↦ ((lam.macdonaldQuot t r).rowLen k.1 : ℤ))
          (fun k : Fin (lam.runnerCount t (n * t) (t - 1 - r)) ↦
            ((lam.macdonaldQuot t (t - 1 - r)).rowLen k.1 : ℤ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).submatrix (finCongr hsum.symm) id).submatrix
      (finCongr (by simp [oddBlockDim, hg0])) (finCongr (by simp [oddBlockDim, hg0]))

private lemma oddBlockMatrix_pair_det (R : Type*) [CommRing R] {t n : ℕ} (ht : 1 ≤ t)
    (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n * t)
    (hpair : ∀ r < t,
      lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - 1 - r) = 2 * n)
    (g : Fin ((t + 1) / 2)) (hnot : ¬ (t % 2 = 1 ∧ g.1 = 0)) :
    let r := g.1 - t % 2
    (oddBlockMatrix R t lam n hpair g).det =
      ((((-1 : ℤˣ) ^ ((lam.runnerCount t (n * t) r).choose 2 + n.choose 2) : ℤˣ) : ℤ) :
        SymmetricFunction R) *
        univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 1)) := by
  intro r; have hr_lt : r < t := by have := g.2; omega
  have hsum : lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - 1 - r) = n + n := by
    have := hpair r hr_lt; omega
  simp only [oddBlockMatrix, hnot, ↓reduceDIte]
  rw [Matrix.det_submatrix_equiv_self, pairedRunnerBlock_det_eq hsum 1, one_pow, one_mul,
    zsmul_eq_mul, ← univRational_eq_univRationalTuple (lam.macdonaldQuot t r)
      (lam.macdonaldQuot t (t - 1 - r)) (colLen_macdonaldQuot_le_runnerCount ht hn hr_lt)
      (colLen_macdonaldQuot_le_runnerCount ht hn (by omega)), show t - 1 - r = t - r - 1 by omega]

private lemma two_mul_choose_two_int (k : ℕ) : (2 : ℤ) * k.choose 2 = (k : ℤ) * ((k : ℤ) - 1) := by
  rcases k with _ | k; · simp
  have h0 : (2 : ℤ) * ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * k := by
    exact_mod_cast (by simpa using two_mul_choose_two (k + 1))
  rw [h0]; push_cast; ring

private lemma choose_two_add_succ_pair_even {a b n : ℕ} (hab : a + b = 2 * n) :
    Even (a.choose 2 + (b + 1).choose 2 + n) := by
  have h2a := two_mul_choose_two_int a; have h2b := two_mul_choose_two_int (b + 1)
  have hbn : (b : ℤ) = 2 * n - a := by omega
  have hZ : ((a.choose 2 + (b + 1).choose 2 + n : ℕ) : ℤ) =
      2 * ((a.choose 2 : ℤ) - (n : ℤ) * a + n * n + n) := by
    push_cast at h2b ⊢; rw [hbn] at h2b; nlinarith
  exact ⟨((a.choose 2 : ℤ) - n * a + n * n + n).toNat, by omega⟩

private lemma choose_two_add_div_two_even (t : ℕ) : Even (t.choose 2 + t / 2) := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 := two_mul_choose_two_int (k + k); rw [show (k + k) / 2 = k by omega]
    have hZ : (((k + k).choose 2 + k : ℕ) : ℤ) = ((k * k + k * k : ℕ) : ℤ) := by
      push_cast at h2 ⊢; nlinarith
    exact ⟨k * k, Int.ofNat.inj hZ⟩
  · have h2 := two_mul_choose_two_int (2 * k + 1); rw [show (2 * k + 1) / 2 = k by omega]
    have hZ : (((2 * k + 1).choose 2 + k : ℕ) : ℤ) =
        ((k * (k + 1) + k * (k + 1) : ℕ) : ℤ) := by push_cast at h2 ⊢; nlinarith
    exact ⟨k * (k + 1), Int.ofNat.inj hZ⟩

private lemma blockPerm_symm_oddGroupEquiv {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (sz : ℕ → ℕ)
    (hsum : ∑ r : Fin t, sz r.1 = n * t) (hpair : ∀ r < t, sz r + sz (t - 1 - r) = 2 * n)
    (g : Fin ((t + 1) / 2)) (x : Fin (oddBlockDim t n g.1)) :
    ∃ (r : Fin t) (k : Fin (sz r.1)),
      (blockPerm (oddGroupPerm ht) (fun s ↦ sz s.1) hsum).symm (oddGroupEquiv t n ⟨g, x⟩) =
        blockSigmaEquiv (fun s ↦ sz s.1) hsum ⟨r, k⟩ ∧
      if t % 2 = 1 ∧ g.1 = 0 then r.1 = (t - 1) / 2 ∧ (k : ℕ) = (x : ℕ)
      else if (x : ℕ) < sz (g.1 - t % 2) then r.1 = g.1 - t % 2 ∧ (k : ℕ) = (x : ℕ)
      else r.1 = t - 1 - (g.1 - t % 2) ∧ (k : ℕ) = (x : ℕ) - sz (g.1 - t % 2) := by
  let π := oddGroupPerm ht; let szFin : Fin t → ℕ := fun s ↦ sz s.1
  let eOrd := blockSigmaEquiv (szFin ∘ π) ((Equiv.sum_comp π szFin).trans hsum)
  by_cases hg0 : t % 2 = 1 ∧ g.1 = 0
  · let a : Fin t := ⟨0, ht⟩; have hpa : π a = ⟨(t - 1) / 2, by omega⟩ := oddGroupPerm_mid ht hg0.1
    have hk : (x : ℕ) < sz (π a).1 := by
      rw [hpa, Fin.val_mk, pair_mid_eq sz hg0.1 hpair]
      exact x.2.trans_eq (by simp [oddBlockDim, hg0])
    have hpref_g : ∑ s ∈ Finset.range g.1, oddBlockDim t n s = 0 := by rw [hg0.2]; simp
    have heq : oddGroupEquiv t n ⟨g, x⟩ = eOrd ⟨a, ⟨x.1, hk⟩⟩ := Fin.ext (by
      rw [oddGroupEquiv, blockSigmaEquiv_nat_val, hpref_g, blockSigmaEquiv_val_range]; simp [a])
    exact ⟨π a, ⟨x.1, hk⟩,
      heq ▸ blockPerm_symm_apply_blockSigmaEquiv π szFin hsum a ⟨x.1, hk⟩, by simp [hg0, hpa]⟩
  · let i := g.1 - t % 2; have hi : i < t / 2 := by have := g.2; omega
    have hpref := sum_oddOrder_prefix ht sz n hpair i hi.le
    have hpref_g : ∑ s ∈ Finset.range g.1, oddBlockDim t n s = (t % 2 + 2 * i) * n := by
      rw [show g.1 = t % 2 + i by omega, sum_oddBlockDim_prefix t n i hi.le]
    have hgoff : (oddGroupEquiv t n ⟨g, x⟩ : ℕ) = (t % 2 + 2 * i) * n + x.1 := by
      rw [oddGroupEquiv, blockSigmaEquiv_nat_val, hpref_g]
    by_cases hlt : (x : ℕ) < sz i
    · let a : Fin t := ⟨t % 2 + 2 * i, by omega⟩
      have hpa : π a = ⟨i, by omega⟩ := oddGroupPerm_pair_left ht hi
      have hk : (x : ℕ) < sz (π a).1 := hpa ▸ hlt
      have heq : oddGroupEquiv t n ⟨g, x⟩ = eOrd ⟨a, ⟨x.1, hk⟩⟩ := Fin.ext (by
        rw [hgoff, blockSigmaEquiv_val_range]
        dsimp only [a, Function.comp_apply, szFin]; rw [hpref])
      exact ⟨π a, ⟨x.1, hk⟩, heq ▸ blockPerm_symm_apply_blockSigmaEquiv π szFin hsum a ⟨x.1, hk⟩,
        by simp [hg0, i, hlt, hpa]⟩
    · let a : Fin t := ⟨t % 2 + 2 * i + 1, by omega⟩
      have hpa : π a = ⟨t - 1 - i, by omega⟩ := oddGroupPerm_pair_right ht hi
      have hpr := hpair i (by omega)
      have hk : (x : ℕ) - sz i < sz (π a).1 := by
        have hx : (x : ℕ) < n + n := x.2.trans_eq (by simp [oddBlockDim, hg0])
        rw [hpa]; dsimp only; omega
      have heq : oddGroupEquiv t n ⟨g, x⟩ = eOrd ⟨a, ⟨x.1 - sz i, hk⟩⟩ := Fin.ext (by
        rw [hgoff, blockSigmaEquiv_val_range, Finset.sum_range_succ]
        dsimp only [a, Function.comp_apply, szFin]
        rw [hpref, dite_eq_left (by omega : t % 2 + 2 * i < t)]
        simp only [π, oddGroupPerm_pair_left ht hi]; omega)
      exact ⟨π a, ⟨x.1 - sz i, hk⟩,
        heq ▸ blockPerm_symm_apply_blockSigmaEquiv π szFin hsum a ⟨x.1 - sz i, hk⟩,
        by simp [hg0, i, hlt, hpa]⟩

private lemma epsOddOrthogonal_parity_eq {t n : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    (hn : lam.colLen 0 ≤ n * t) (hself : (lam.macdonaldCore t).transpose = lam.macdonaldCore t) :
    let m := lam.runnerCount t (n * t)
    Even ((n + 1).choose 2 * t.choose 2 +
        (∑ r ∈ Finset.range (t / 2), ((m r).choose 2 + n.choose 2)) +
        (if 2 ∣ t then 0
        else n * (∑ r ∈ Finset.range ((t - 1) / 2), m r) + n * n * ((t - 1) / 2)) +
        epsOddOrthogonal t lam n) := by
  intro m; have hpair := (transpose_tCore_eq_self_iff_runnerCount ht lam hn).mp hself
  have hd := (durfee_tCore_eq_sum_selfConjugate ht lam hn hself).1; rw [epsOddOrthogonal_def]
  have hico_bij : ∑ r ∈ Finset.Ico ((t + 1) / 2) t, (m r + 1).choose 2 =
      ∑ r ∈ Finset.range (t / 2), (m (t - 1 - r) + 1).choose 2 :=
    Finset.sum_bij (fun r _ ↦ t - 1 - r)
      (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
      (fun s hs ↦ ⟨t - 1 - s, Finset.mem_Ico.mpr
        ⟨by rw [Finset.mem_range] at hs; omega, by omega⟩, by rw [Finset.mem_range] at hs; omega⟩)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr; rw [show t - 1 - (t - 1 - r) = r by omega])
  let D : ℕ := (t / 2) * (n + 1).choose 2
  have hpair_even : Even ((∑ r ∈ Finset.range (t / 2), ((m r).choose 2 + n.choose 2)) +
        (∑ r ∈ Finset.Ico ((t + 1) / 2) t, (m r + 1).choose 2) + D) := by
    rw [hico_bij, show D = ∑ _ ∈ Finset.range (t / 2), (n + 1).choose 2 by simp [D],
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
      fun r hr ↦ ?_
    have := Finset.mem_range.mp hr
    rw [show (m r).choose 2 + n.choose 2 + (m (t - 1 - r) + 1).choose 2 + (n + 1).choose 2 =
        ((m r).choose 2 + (m (t - 1 - r) + 1).choose 2 + n) + 2 * n.choose 2 by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; ring]
    exact (choose_two_add_succ_pair_even (hpair r (by omega))).add (even_two_mul _)
  have hhalf_even : Even ((n + 1).choose 2 * t.choose 2 + D) := by
    rw [show (n + 1).choose 2 * t.choose 2 + D = (t.choose 2 + t / 2) * (n + 1).choose 2 by
      dsimp [D]; ring]; exact (choose_two_add_div_two_even t).mul_right _
  have hmid_even : Even ((if 2 ∣ t then 0
        else n * (∑ r ∈ Finset.range ((t - 1) / 2), m r) + n * n * ((t - 1) / 2)) +
        if 2 ∣ t then 0 else n * (lam.macdonaldCore t).durfee) := by
    by_cases h2 : 2 ∣ t
    · simp [h2]
    · simp only [h2, ↓reduceIte, hd, show t / 2 = (t - 1) / 2 by omega,
        show n * n * ((t - 1) / 2) = ∑ _ ∈ Finset.range ((t - 1) / 2), n * n by simp [mul_comm],
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
        fun r _ ↦ ?_
      rw [show n * m r + n * n + n * ((m r : ℤ) - n).natAbs =
          n * (m r + n + ((m r : ℤ) - n).natAbs) by ring]
      exact (add_add_natAbs_sub_even (m r) n).mul_left n
  refine (Nat.even_add.mp ?_).mpr (even_two_mul D)
  convert (hpair_even.add hhalf_even).add hmid_even using 1; dsimp only [m]; ring

/-- **Theorem 3.4 (`\label{Thm_AK_so}`, Universal odd-orthogonal factorization under $\varphi_t$)**:
for `1 ≤ t`, `n : ℕ`, and `lam.colLen 0 ≤ n * t`, $\varphi_t(\mathrm{so}_\lambda) = 0$ unless
`lam.macdonaldCore t` is self-conjugate, in which case it factors as
$(-1)^{\varepsilon^{\mathrm{so}}_{\lambda; nt}} \mathrm{sgn}(w_t(\lambda; nt))\,
\prod_{r = 0}^{\lfloor (t - 2)/2 \rfloor} \mathrm{rs}_{\lambda^{(r)}, \lambda^{(t - r - 1)}}$
times $1$ (for even $t$) or $\mathrm{so}_{\lambda^{((t - 1)/2)}}$ (for odd $t$). -/
theorem frobeniusSplit_univOddOrthogonal {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t)
    (lam : YoungDiagram) {n : ℕ} (hn : lam.colLen 0 ≤ n * t) :
    frobeniusSplit R t (univOddOrthogonal R lam) =
      @ite _ ((lam.macdonaldCore t).transpose = lam.macdonaldCore t) (Classical.propDecidable _)
        (((((-1 : ℤˣ) ^ epsOddOrthogonal t lam n *
            Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) : ℤˣ) : ℤ) : SymmetricFunction R) *
          ((∏ r ∈ Finset.Ico 0 (t / 2),
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 1))) *
            if 2 ∣ t then 1 else univOddOrthogonal R (lam.macdonaldQuot t ((t - 1) / 2))))
        0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hlam : lam = ⊥ := by
      ext ⟨i, j⟩; change (i, j) ∈ lam ↔ (i, j) ∈ (⊥ : YoungDiagram)
      simp only [mem_iff_lt_colLen, colLen_bot]
      have := (lam.colLen_anti 0 j j.zero_le).trans (hn.trans_eq (Nat.zero_mul t))
      constructor <;> omega
    subst hlam; have he : IsEmpty (Fin (0 * t)) := ⟨fun x ↦ by have := x.2; omega⟩
    have hself : ((⊥ : YoungDiagram).macdonaldCore t).transpose =
        (⊥ : YoungDiagram).macdonaldCore t := by
      rw [macdonaldCore_bot t]; ext ⟨i, j⟩; simp
    rw [← univOddOrthogonal_eq_det ⊥ hn, Matrix.det_isEmpty, map_one, ite_eq_left hself,
      Finset.prod_eq_one
        (fun _ _ ↦ by rw [macdonaldQuot_bot, macdonaldQuot_bot, univRational_bot_bot]),
      show (if 2 ∣ t then (1 : SymmetricFunction R)
        else univOddOrthogonal R ((⊥ : YoungDiagram).macdonaldQuot t ((t - 1) / 2))) = 1 from by
        split_ifs <;> [rfl; rw [macdonaldQuot_bot, univOddOrthogonal_bot]],
      show epsOddOrthogonal t ⊥ 0 = 0 by simp [epsOddOrthogonal_def, runnerCount_def],
      sign_runnerSortPerm_bot_mul ht 0]; simp
  set N := n * t; set m := lam.runnerCount t N
  let mFin : Fin t → ℕ := fun r ↦ m r.1; let mBot : Fin t → ℕ := fun _ ↦ n
  have hsum_lam : ∑ r : Fin t, mFin r = N :=
    (Fin.sum_univ_eq_sum_range m t).trans (sum_runnerCount ht lam N)
  have hsum_bot : ∑ r : Fin t, mBot r = N := by simp [mBot, N, mul_comm]
  let eLam := blockSigmaEquiv mFin hsum_lam; let eBot := blockSigmaEquiv mBot hsum_bot
  let w_lam := lam.runnerSortPerm t N; let w_bot := (⊥ : YoungDiagram).runnerSortPerm t N
  rw [← univOddOrthogonal_eq_det lam hn, AlgHom.map_det]
  set M₀ : Matrix (Fin N) (Fin N) (SymmetricFunction R) :=
    (frobeniusSplit R t).mapMatrix (univOddOrthogonalMatrix R lam N)
  set B : Matrix (Fin N) (Fin N) (SymmetricFunction R) := M₀.submatrix w_lam w_bot
  have hM₀_det : M₀.det = (((Equiv.Perm.sign w_bot * Equiv.Perm.sign w_lam : ℤˣ) : ℤ) :
      SymmetricFunction R) * B.det := by
    rw [det_eq_sign_mul_submatrix M₀ w_lam w_bot, mul_comm (Equiv.Perm.sign w_lam)]
  have hB_entry (r r' : Fin t) (k : Fin (m r.1)) (ℓ : Fin n) :
      B (eLam ⟨r, k⟩) (eBot ⟨r', ℓ⟩) =
        if r'.1 = r.1 ∧ r.1 + r'.1 + 1 = t then hsymmZ R (((lam.macdonaldQuot t r.1).rowLen k.1 :
            ℤ) - (k.1 : ℤ) + (ℓ.1 : ℤ) + (m r.1 : ℤ) - (n : ℤ)) + hsymmZ R
            (((lam.macdonaldQuot t r.1).rowLen k.1 : ℤ) - (k.1 : ℤ) - (ℓ.1 : ℤ) + (m r.1 : ℤ) -
              (n : ℤ) - 1)
        else if r'.1 = r.1 then hsymmZ R (((lam.macdonaldQuot t r.1).rowLen k.1 : ℤ) -
          (k.1 : ℤ) + (ℓ.1 : ℤ) + (m r.1 : ℤ) - (n : ℤ))
        else if r.1 + r'.1 + 1 = t then hsymmZ R (((lam.macdonaldQuot t r.1).rowLen k.1 : ℤ) -
          (k.1 : ℤ) - (ℓ.1 : ℤ) + (m r.1 : ℤ) - (n : ℤ) - 1)
        else 0 := by
    have hi_val := blockSigmaEquiv_nat_val m hsum_lam r k
    have hj_val : (eBot ⟨r', ℓ⟩ : ℕ) = r'.1 * n + ℓ.1 := by
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using
        blockSigmaEquiv_nat_val (fun _ ↦ n) hsum_bot r' ℓ
    rw [show eLam ⟨r, k⟩ = ⟨(∑ s ∈ Finset.range r.1, m s) + k.1, hi_val ▸ (eLam ⟨r, k⟩).2⟩ from
        Fin.ext hi_val,
      show eBot ⟨r', ℓ⟩ = ⟨r'.1 * n + ℓ.1, hj_val ▸ (eBot ⟨r', ℓ⟩).2⟩ from Fin.ext hj_val]
    exact frobeniusSplit_univOddOrthogonal_block_entry ht hn r.2 r'.2 k.2 ℓ.2 _ _
  by_cases hself : (lam.macdonaldCore t).transpose = lam.macdonaldCore t
  · rw [ite_eq_left hself]
    have hpair := (transpose_tCore_eq_self_iff_runnerCount ht lam hn).mp hself
    let π := oddGroupPerm ht
    let P_lam := blockPerm π mFin hsum_lam; let P_bot := blockPerm π mBot hsum_bot
    let B_ord := B.submatrix P_lam.symm P_bot.symm
    have hB_ord_det : B.det = (((Equiv.Perm.sign P_lam * Equiv.Perm.sign P_bot : ℤˣ) : ℤ) :
        SymmetricFunction R) * B_ord.det := by
      rw [det_eq_sign_mul_submatrix B P_lam.symm P_bot.symm, Equiv.Perm.sign_symm,
        Equiv.Perm.sign_symm]
    let eOdd := oddGroupEquiv t n; let D := oddBlockMatrix R t lam n hpair
    have heLam_eOdd := blockPerm_symm_oddGroupEquiv ht n m hsum_lam hpair
    have heBot_eOdd := blockPerm_symm_oddGroupEquiv ht n (fun _ ↦ n) hsum_bot (fun _ _ ↦ by omega)
    have hdiag : B_ord.submatrix eOdd eOdd = Matrix.blockDiagonal' D := by
      refine Matrix.ext fun ⟨g₁, x⟩ ⟨g₂, y⟩ ↦ ?_
      dsimp only [Matrix.submatrix_apply, B_ord]
      obtain ⟨a, k, ha_eq, ha_spec⟩ := heLam_eOdd g₁ x
      obtain ⟨b, ℓ, hb_eq, hb_spec⟩ := heBot_eOdd g₂ y
      rw [ha_eq, hb_eq, hB_entry]
      by_cases hg : g₁ = g₂
      · subst hg; rw [Matrix.blockDiagonal'_apply_eq]
        by_cases hg0 : t % 2 = 1 ∧ g₁.1 = 0
        · simp only [hg0, and_self, ↓reduceIte] at ha_spec hb_spec
          simp [D, oddBlockMatrix, hg0, ha_spec.1, hb_spec.1,
            show (t - 1) / 2 + (t - 1) / 2 + 1 = t by omega, pair_mid_eq m hg0.1 hpair,
            ha_spec.2, hb_spec.2, univOddOrthogonalMatrix_apply]
        · simp only [hg0, ↓reduceIte] at ha_spec hb_spec
          have hne_pair : g₁.1 - t % 2 ≠ t - 1 - (g₁.1 - t % 2) := by have := g₁.2; omega
          have hsum_pair : (g₁.1 - t % 2) + (t - 1 - (g₁.1 - t % 2)) + 1 = t := by
            have := g₁.2; omega
          have hsum_i : m (g₁.1 - t % 2) + m (t - 1 - (g₁.1 - t % 2)) = n + n := by
            have := hpair (g₁.1 - t % 2) (by have := g₁.2; omega); dsimp [m, N] at *; omega
          dsimp only [D, oddBlockMatrix]
          rw [dite_eq_right hg0, Matrix.submatrix_apply, pairedBlock_entry_fin hsum_i]
          simp only [finCongr_apply, Fin.val_cast]
          by_cases hxk : (x : ℕ) < m (g₁.1 - t % 2) <;> by_cases hyl : (y : ℕ) < n <;>
            simp only [hxk, hyl, ↓reduceDIte, ↓reduceIte] at ha_spec hb_spec ⊢ <;>
            simp [ha_spec.1, hb_spec.1, ha_spec.2, hb_spec.2, hne_pair, hne_pair.symm, hsum_pair,
              show ¬ ((g₁.1 - t % 2) + (g₁.1 - t % 2) + 1 = t) by omega,
              show (t - 1 - (g₁.1 - t % 2)) + (g₁.1 - t % 2) + 1 = t by omega,
              show ¬ ((t - 1 - (g₁.1 - t % 2)) + (t - 1 - (g₁.1 - t % 2)) + 1 = t) by omega]
      · rw [Matrix.blockDiagonal'_apply_ne D x y hg]
        have hdisj : ¬ (b.1 = a.1) ∧ ¬ (a.1 + b.1 + 1 = t) := by
          have hne_val : g₁.1 ≠ g₂.1 := fun h ↦ hg (Fin.ext h)
          have := g₁.2; have := g₂.2; split_ifs at ha_spec <;> split_ifs at hb_spec <;> omega
        simp only [hdisj.1, hdisj.2, and_false, ↓reduceIte]
    have hD_prod : (∏ g : Fin ((t + 1) / 2), (D g).det) =
        ((((-1 : ℤˣ) ^ ∑ r ∈ Finset.range (t / 2),
            ((m r).choose 2 + n.choose 2) : ℤˣ) : ℤ) : SymmetricFunction R) *
          ((∏ r ∈ Finset.Ico 0 (t / 2),
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 1))) *
            if 2 ∣ t then 1 else univOddOrthogonal R (lam.macdonaldQuot t ((t - 1) / 2))) := by
      let f : ℕ → SymmetricFunction R := fun g ↦ if hg : g < (t + 1) / 2 then (D ⟨g, hg⟩).det else 1
      have hprod_rng : (∏ g : Fin ((t + 1) / 2), (D g).det) =
          ∏ g ∈ Finset.Ico 0 ((t + 1) / 2), f g := by
        rw [← Finset.range_eq_Ico, ← Fin.prod_univ_eq_prod_range f]
        exact Fintype.prod_congr _ _ fun g ↦ by simp [f, g.2]
      rw [hprod_rng, ← Finset.prod_Ico_consecutive f (by omega : 0 ≤ t % 2)
          (by omega : t % 2 ≤ (t + 1) / 2)]
      have hf_mid : (∏ g ∈ Finset.Ico 0 (t % 2), f g) =
          if 2 ∣ t then 1 else univOddOrthogonal R (lam.macdonaldQuot t ((t - 1) / 2)) := by
        by_cases h2d : 2 ∣ t
        · simp [h2d, Nat.mod_eq_zero_of_dvd h2d]
        · have hmod : t % 2 = 1 := by omega
          simp only [h2d, ↓reduceIte, hmod, ← Finset.range_eq_Ico, Finset.range_one,
            Finset.prod_singleton, f, show 0 < (t + 1) / 2 by omega, ↓reduceDIte, D,
            oddBlockMatrix, Fin.val_mk, and_self, Matrix.det_submatrix_equiv_self]
          rw [univOddOrthogonal_eq_det]
          exact (colLen_macdonaldQuot_le_runnerCount ht hn (by omega)).trans_eq
            (pair_mid_eq m hmod hpair)
      have hf_pair : (∏ g ∈ Finset.Ico (t % 2) ((t + 1) / 2), f g) =
          ((((-1 : ℤˣ) ^ ∑ r ∈ Finset.range (t / 2),
              ((m r).choose 2 + n.choose 2) : ℤˣ) : ℤ) : SymmetricFunction R) *
            ∏ r ∈ Finset.Ico 0 (t / 2),
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 1)) := by
        rw [← prod_units_neg_one_pow, Finset.range_eq_Ico, ← Finset.prod_mul_distrib]
        refine Finset.prod_bij (fun g _ ↦ g - t % 2)
          (fun g hg ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_Ico] at hg; omega⟩)
          (fun g₁ hg₁ g₂ hg₂ h ↦ by rw [Finset.mem_Ico] at hg₁ hg₂; omega)
          (fun r hr ↦ ⟨r + t % 2, Finset.mem_Ico.mpr ⟨by omega, by
            rw [Finset.mem_Ico] at hr; omega⟩, by omega⟩)
          (fun g hg ↦ by
            rw [Finset.mem_Ico] at hg; have hlt : g < (t + 1) / 2 := hg.2
            simpa [f, hlt] using
              oddBlockMatrix_pair_det R ht lam hn hpair ⟨g, hlt⟩ (by dsimp; omega))
      rw [hf_mid, hf_pair]; ring
    have hsign_tot :
        (Equiv.Perm.sign w_bot * Equiv.Perm.sign w_lam) *
            (Equiv.Perm.sign P_lam * Equiv.Perm.sign P_bot) *
            ((-1 : ℤˣ) ^ ∑ r ∈ Finset.range (t / 2), ((m r).choose 2 + n.choose 2)) =
          (-1 : ℤˣ) ^ epsOddOrthogonal t lam n * Equiv.Perm.sign w_lam := by
      have hpow := neg_one_pow_eq_of_even_add (epsOddOrthogonal_parity_eq ht lam hn hself)
      rw [sign_runnerSortPerm_bot_mul ht n,
        sign_blockPerm_oddGroupPerm_mul ht m hsum_lam hsum_bot hpair,
        show ∀ a b c w : ℤˣ, (a * w) * b * c = (a * c * b) * w from fun _ _ _ _ ↦ by ac_rfl,
        ← pow_add, ← pow_add, hpow]
    rw [hM₀_det, hB_ord_det, ← Matrix.det_submatrix_equiv_self eOdd B_ord, hdiag,
      Matrix.det_blockDiagonal', hD_prod,
      show ∀ a b c d : SymmetricFunction R, a * (b * (c * d)) = (a * b * c) * d from
        fun _ _ _ _ ↦ by ring,
      ← Int.cast_mul, ← Units.val_mul, ← Int.cast_mul, ← Units.val_mul, hsign_tot]
  · rw [ite_eq_right hself, hM₀_det]; suffices hzero : B.det = 0 by rw [hzero, mul_zero]
    classical
    have hcard_filter (P : Fin t → Prop) [DecidablePred P] (sz : Fin t → ℕ)
        (hsum : ∑ r : Fin t, sz r = N) :
        (Finset.univ.filter fun i : Fin N ↦ P ((blockSigmaEquiv sz hsum).symm i).1).card =
          ∑ r ∈ Finset.univ.filter P, sz r := by
      let e := blockSigmaEquiv sz hsum
      rw [show ∑ r ∈ Finset.univ.filter P, sz r =
          ((Finset.univ.filter P).sigma fun r ↦ (Finset.univ : Finset (Fin (sz r)))).card by
        simp [Finset.card_sigma]]
      refine Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by simp⟩)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun q hq ↦ ⟨e q, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            by simpa [e] using (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2⟩,
          by simp [e]⟩)
    rw [transpose_tCore_eq_self_iff_runnerCount ht lam hn] at hself; push Not at hself
    obtain ⟨r₀, hr₀t, hne⟩ := hself
    let P : Fin t → Prop := fun r ↦ r.1 = r₀ ∨ r.1 = t - 1 - r₀
    let S := Finset.univ.filter fun i : Fin N ↦ P (eLam.symm i).1
    let T := Finset.univ.filter fun j : Fin N ↦ P (eBot.symm j).1
    have hne_card : S.card ≠ T.card := by
      rw [hcard_filter P mFin hsum_lam, hcard_filter P mBot hsum_bot]
      by_cases hmid : r₀ = t - 1 - r₀
      · rw [show Finset.univ.filter P = {⟨r₀, hr₀t⟩} by ext r; simp [P, Fin.ext_iff, ← hmid],
          Finset.sum_singleton, Finset.sum_singleton]
        simp only [mFin, mBot]; rw [← hmid] at hne; dsimp only [m, N] at hne ⊢; omega
      · have hdisj : (⟨r₀, hr₀t⟩ : Fin t) ≠ ⟨t - 1 - r₀, by omega⟩ := by simp [Fin.ext_iff, hmid]
        rw [show Finset.univ.filter P = {⟨r₀, hr₀t⟩, ⟨t - 1 - r₀, by omega⟩} by
            ext r; simp [P, Fin.ext_iff], Finset.sum_pair hdisj, Finset.sum_pair hdisj]
        change m r₀ + m (t - 1 - r₀) ≠ n + n; dsimp only [m, N] at hne ⊢; omega
    refine det_eq_zero_of_block_card_ne B S T hne_card fun i j hij ↦ ?_
    obtain ⟨⟨r, k⟩, rfl⟩ := eLam.surjective i; obtain ⟨⟨r', ℓ⟩, rfl⟩ := eBot.surjective j
    have hij' : ¬ ((r.1 = r₀ ∨ r.1 = t - 1 - r₀) ↔ (r'.1 = r₀ ∨ r'.1 = t - 1 - r₀)) := by
      simpa [S, T, eLam, eBot, P] using hij
    have := r.2; have := r'.2; rw [hB_entry r r' k ℓ]; split_ifs with hmid hrr' hsum_r <;>
      first | rfl | exact absurd (by constructor <;> omega) hij'

/-! ### 2. Footnote 1 Witness and Nontrivial Factorization Witness -/

/-- **Footnote 1 witness (`main.tex:798–801`)**: at `lam = ⊥`, `t = 3`, `n = 1`, the corrected
exponent `epsOddOrthogonal 3 ⊥ 1 = 1` produces the exact sign `+1` matching
$\varphi_3(\mathrm{so}_\emptyset) = 1$, whereas the earlier lower bound $\lfloor t/2 \rfloor$ in
Ayyer–Kumari Theorem 2.17 yields `akPrinted = 2` and the opposite sign `-1 ≠ 1` whenever
`(2 : R) ≠ 0`. -/
theorem frobeniusSplit_univOddOrthogonal_footnote1_witness {R : Type*} [CommRing R] :
    let lam : YoungDiagram := ⊥
    let t : ℕ := 3
    let n : ℕ := 1
    lam.colLen 0 ≤ n * t ∧
      epsOddOrthogonal t lam n = 1 ∧
      Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) = -1 ∧
      frobeniusSplit R t (univOddOrthogonal R lam) = 1 ∧
      (let akPrinted : ℕ :=
        (∑ r ∈ Finset.Ico (t / 2) t, (lam.runnerCount t (n * t) r + 1).choose 2) +
          if 2 ∣ t then 0 else n * (lam.macdonaldCore t).durfee
       akPrinted = 2 ∧
         ((2 : R) ≠ 0 →
           ((((-1 : ℤˣ) ^ akPrinted *
               Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) : ℤˣ) : ℤ) :
             SymmetricFunction R) *
               ((∏ r ∈ Finset.Ico 0 (t / 2),
                   univRational R (lam.macdonaldQuot t r)
                     (lam.macdonaldQuot t (t - r - 1))) *
                 univOddOrthogonal R (lam.macdonaldQuot t ((t - 1) / 2))) ≠
             frobeniusSplit R t (univOddOrthogonal R lam))) := by
  intro lam t n
  have hdur : (lam.macdonaldCore t).durfee = 0 := Nat.eq_zero_of_not_pos fun h ↦ by
    have h0 := lt_durfee_iff.mp h
    rw [show lam.macdonaldCore t = ⊥ from macdonaldCore_bot t] at h0; simp at h0
  have hm1 : lam.runnerCount 3 (1 * 3) 1 = 1 := runnerCount_bot_mul (by omega) 1 (by omega)
  have hm2 : lam.runnerCount 3 (1 * 3) 2 = 1 := runnerCount_bot_mul (by omega) 1 (by omega)
  have heps : epsOddOrthogonal t lam n = 1 := by
    rw [epsOddOrthogonal_def, show Finset.Ico ((3 + 1) / 2) 3 = {2} by decide, Finset.sum_singleton]
    simp only [t, n, (by decide : ¬ 2 ∣ 3), ↓reduceIte, hdur, mul_zero, add_zero, hm2]; decide
  have hsign : Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) = -1 := by
    rw [sign_runnerSortPerm_bot_mul (by omega) 1]; decide
  have hsplit : frobeniusSplit R t (univOddOrthogonal R lam) = 1 := by
    rw [univOddOrthogonal_bot, map_one]
  have hak : (∑ r ∈ Finset.Ico (t / 2) t, (lam.runnerCount t (n * t) r + 1).choose 2) +
      (if 2 ∣ t then 0 else n * (lam.macdonaldCore t).durfee) = 2 := by
    rw [show Finset.Ico (3 / 2) 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp only [t, n, (by decide : ¬ 2 ∣ 3), ↓reduceIte, hdur, mul_zero, add_zero, hm1, hm2]; decide
  refine ⟨by simp [lam], heps, hsign, hsplit, hak, fun h2 heq ↦ ?_⟩
  rw [hak, hsign, hsplit, show Finset.Ico 0 (3 / 2) = {0} by decide, Finset.prod_singleton] at heq
  simp only [lam, t, macdonaldQuot_bot, univRational_bot_bot, univOddOrthogonal_bot, mul_one,
    show ((-1 : ℤˣ) ^ 2 * -1 : ℤˣ) = -1 by decide, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one] at heq
  have hc := congrArg
    (fun f : SymmetricFunction R ↦ MvPolynomial.constantCoeff (specialization R 0 f)) heq
  simp only [map_neg, map_one] at hc
  exact h2 (by rw [← one_add_one_eq_two]; linear_combination -hc)

private lemma runnerCount_3_eq_fin {μ : YoungDiagram} (v : Fin 3 → ℕ)
    (hβ : ∀ i : Fin 3, μ.betaNumber 3 i = v i) (r : ℕ) :
    μ.runnerCount 3 3 r = ((Finset.univ : Finset (Fin 3)).filter fun i ↦ v i % 3 = r).card := by
  rw [runnerCount_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
      rw [← hβ ⟨i, hi.1⟩]; exact hi.2)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr i.2, by rw [hβ i]; exact (Finset.mem_filter.mp hi).2⟩, rfl⟩)

private lemma macdonaldQuot_3_witness_aux {lam q : YoungDiagram} (hcol : lam.colLen 0 ≤ 1 * 3)
    (w : Equiv.Perm (Fin 3)) (hw : lam.runnerSortPerm 3 3 = w) {r offset m : ℕ} (hr : r < 3)
    (hoff : offset = ∑ s ∈ Finset.range r, lam.runnerCount 3 (1 * 3) s)
    (hm : m = lam.runnerCount 3 (1 * 3) r) (hq : q.colLen 0 ≤ m) (hbd : offset + m ≤ 3)
    (hmatch : ∀ k (hk : k < m),
      lam.betaNumber 3 (w ⟨offset + k, by omega⟩) = 3 * q.betaNumber m k + r) :
    lam.macdonaldQuot 3 r = q := by
  refine eq_of_betaNumber_eq (colLen_macdonaldQuot_le_runnerCount (by omega) hcol hr)
    (hq.trans_eq hm) fun k hk ↦ ?_
  have hβ := betaNumber_runnerSortPerm_block_offset_eq (by omega) hcol hr hk
  rw [hw] at hβ; have h13 : 1 * 3 = 3 := rfl
  have hcast : (⟨(∑ s ∈ Finset.range r, lam.runnerCount 3 (1 * 3) s) + k, by
      have := sum_runnerCount_le_of_lt (t := 3) (by omega) lam (1 * 3) r hr
      rw [Finset.sum_range_succ] at this; omega⟩ : Fin 3) = ⟨offset + k, by omega⟩ :=
    Fin.ext (by dsimp only; rw [← hoff])
  rw [hcast, hmatch k (by omega), hm] at hβ; simp_rw [h13] at hβ hk ⊢; omega

/-- **Nontrivial odd-orthogonal witness (`lam = (4, 3)`, `t = 3`, `n = 1`)**:
`lam.macdonaldCore 3 = (1)`
is self-conjugate and nonempty, the 3-quotients are `(1), (1), ⊥`, `epsOddOrthogonal 3 lam 1 = 1`,
`Equiv.Perm.sign (lam.runnerSortPerm 3 3) = -1`, and $\varphi_3(\mathrm{so}_{(4,3)}) =
\mathrm{rs}_{(1),\emptyset}\,\mathrm{so}_{(1)}$, which is nonzero over every nontrivial
commutative ring `R`. -/
theorem frobeniusSplit_univOddOrthogonal_witness {R : Type*} [CommRing R] :
    let lam : YoungDiagram :=
      YoungDiagram.ofRowLensFin ![4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let q1 : YoungDiagram :=
      YoungDiagram.ofRowLensFin ![1] (Fin.antitone_iff_succ_le.mpr (by decide))
    lam.colLen 0 ≤ 1 * 3 ∧
      lam.macdonaldCore 3 = q1 ∧ q1.transpose = q1 ∧ q1 ≠ ⊥ ∧
      lam.macdonaldQuot 3 0 = q1 ∧
      lam.macdonaldQuot 3 1 = q1 ∧
      lam.macdonaldQuot 3 2 = ⊥ ∧
      epsOddOrthogonal 3 lam 1 = 1 ∧
      Equiv.Perm.sign (lam.runnerSortPerm 3 3) = -1 ∧
      frobeniusSplit R 3 (univOddOrthogonal R lam) =
        univRational R q1 ⊥ * univOddOrthogonal R q1 ∧
      (∀ [Nontrivial R], frobeniusSplit R 3 (univOddOrthogonal R lam) ≠ 0) := by
  intro lam q1
  have hcol_lam : lam.colLen 0 ≤ 1 * 3 := (colLen_zero_ofRowLensFin_le _ _).trans (by decide)
  have hcol_q1 : q1.colLen 0 ≤ 1 := colLen_zero_ofRowLensFin_le _ _
  have hβ_lam : ∀ i : Fin 3, lam.betaNumber 3 i = (![6, 4, 0] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i <;> simp [betaNumber_def, lam, rowLen_ofRowLensFin_nat]
  have hβ_q1 : ∀ i : Fin 3, q1.betaNumber 3 i = (![3, 1, 0] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i <;> simp [betaNumber_def, q1, rowLen_ofRowLensFin_nat]
  have hrc_lam : ∀ r : Fin 3, lam.runnerCount 3 3 r.1 = (![2, 1, 0] : Fin 3 → ℕ) r := fun r ↦ by
    rw [runnerCount_3_eq_fin _ hβ_lam]; fin_cases r <;> decide
  have hrc_q1 : ∀ r : Fin 3, q1.runnerCount 3 3 r.1 = (![2, 1, 0] : Fin 3 → ℕ) r := fun r ↦ by
    rw [runnerCount_3_eq_fin _ hβ_q1]; fin_cases r <;> decide
  have hq1_core : q1.IsCore 3 := by
    rw [isCore_iff_intBetaNumber_sub_mem (by omega)]; intro i
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨2, by simp [intBetaNumber_apply, q1, rowLen_ofRowLensFin_nat]⟩
    · exact ⟨i + 3, by simp only [intBetaNumber_apply, q1, rowLen_ofRowLensFin_nat]; split_ifs <;>
        omega⟩
  have hcore : lam.macdonaldCore 3 = q1 := by
    rw [← macdonaldCore_of_isCore hq1_core]
    exact tCore_eq_of_runnerCount_eq (by omega) hcol_lam (hcol_q1.trans (by decide))
      fun r hr ↦ by rw [show r = (⟨r, hr⟩ : Fin 3).1 from rfl, hrc_lam, hrc_q1]
  have hself : q1.transpose = q1 := by
    have hmem (i j : ℕ) : (i, j) ∈ q1 ↔ i = 0 ∧ j = 0 := by
      dsimp only [q1]; rw [mem_ofRowLensFin_iff]
      exact ⟨fun ⟨hi, hj⟩ ↦ ⟨by omega, by simpa [show i = 0 by omega] using hj⟩,
        by rintro ⟨rfl, rfl⟩; exact ⟨by omega, by decide⟩⟩
    ext ⟨i, j⟩; simpa [mem_transpose] using (hmem j i).trans (and_comm.trans (hmem i j).symm)
  have hne_bot : q1 ≠ ⊥ := fun h ↦ by
    simpa [q1, rowLen_ofRowLensFin_nat] using congrArg (fun d : YoungDiagram ↦ d.rowLen 0) h
  let w : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
  have hw : lam.runnerSortPerm 3 3 = w := (eq_runnerSortPerm_iff_mod_mono.mpr
    ⟨fun j₁ j₂ hj ↦ by simp only [hβ_lam]; revert j₁ j₂ hj; decide,
     fun j₁ j₂ hj hmod ↦ by simp only [hβ_lam] at hmod; revert j₁ j₂ hj hmod; decide⟩).symm
  have hsign : Equiv.Perm.sign (lam.runnerSortPerm 3 3) = -1 := by
    rw [hw, TauCeti.sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ]; decide
  have hm0 : lam.runnerCount 3 (1 * 3) 0 = 2 := hrc_lam 0
  have hm1 : lam.runnerCount 3 (1 * 3) 1 = 1 := hrc_lam 1
  have hm2 : lam.runnerCount 3 (1 * 3) 2 = 0 := hrc_lam 2
  have hquot0 : lam.macdonaldQuot 3 0 = q1 := by
    refine macdonaldQuot_3_witness_aux hcol_lam w hw (r := 0) (offset := 0) (by decide)
      (by simp) hm0.symm (hcol_q1.trans (by decide)) (by decide) fun k hk ↦ ?_
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;>
      simp [betaNumber_def, w, lam, q1, rowLen_ofRowLensFin_nat]
  have hquot1 : lam.macdonaldQuot 3 1 = q1 := by
    refine macdonaldQuot_3_witness_aux hcol_lam w hw (r := 1) (offset := 2) (by decide)
      (by simp [hm0]) hm1.symm hcol_q1 (by decide) fun k hk ↦ ?_
    obtain rfl : k = 0 := by omega
    simp [betaNumber_def, w, lam, q1, rowLen_ofRowLensFin_nat]
  have hquot2 : lam.macdonaldQuot 3 2 = ⊥ := by
    have hcol2 : (lam.macdonaldQuot 3 2).colLen 0 ≤ 0 :=
      (colLen_macdonaldQuot_le_runnerCount (by omega) hcol_lam (by decide)).trans_eq hm2
    ext ⟨i, j⟩; change (i, j) ∈ lam.macdonaldQuot 3 2 ↔ (i, j) ∈ (⊥ : YoungDiagram)
    simp only [mem_iff_lt_colLen, colLen_bot]
    have := ((lam.macdonaldQuot 3 2).colLen_anti 0 j j.zero_le).trans hcol2; constructor <;> omega
  have heps : epsOddOrthogonal 3 lam 1 = 1 := by
    have hdur := (durfee_tCore_eq_sum_selfConjugate (by omega : 1 ≤ 3) lam hcol_lam
      (by rw [hcore, hself])).1
    rw [epsOddOrthogonal_def, show Finset.Ico ((3 + 1) / 2) 3 = {2} by decide,
      Finset.sum_singleton, hdur, show 3 / 2 = 1 by rfl, Finset.range_one, Finset.sum_singleton]
    simp only [(by decide : ¬ 2 ∣ 3), ↓reduceIte, hm0, hm2]; decide
  have hfact : frobeniusSplit R 3 (univOddOrthogonal R lam) =
      univRational R q1 ⊥ * univOddOrthogonal R q1 := by
    rw [frobeniusSplit_univOddOrthogonal (by omega) lam hcol_lam]
    simp only [hcore, hself, ↓reduceIte, heps, hsign, show Finset.Ico 0 (3 / 2) = {0} by decide,
      Finset.prod_singleton, (by decide : ¬ 2 ∣ 3), show 3 - 0 - 1 = 2 by rfl,
      show (3 - 1) / 2 = 1 by rfl, hquot0, hquot1, hquot2,
      show ((-1 : ℤˣ) ^ 1 * -1 : ℤˣ) = 1 by decide]; simp
  refine ⟨hcol_lam, hcore, hself, hne_bot, hquot0, hquot1, hquot2, heps, hsign, hfact, ?_⟩
  intro _; rw [hfact]
  exact ne_zero_of_isTopPoly_of_isRowDom
    (isTopPoly_mul (isTopPoly_univRational R 1 q1 ⊥) (isTopPoly_univOddOrthogonal R 1 q1))
    (isRowDom_mul (isRowDom_mul (isRowDom_diagramSchurPoly (R := R) (N := 1) (ξ := q1) hcol_q1)
        (isRowDom_diagramSchurPoly (R := R) (N := 1) (ξ := ⊥) (by simp)))
      (isRowDom_diagramSchurPoly (R := R) (N := 1) (ξ := q1) hcol_q1))

end Papers.arxiv_2212_07343
