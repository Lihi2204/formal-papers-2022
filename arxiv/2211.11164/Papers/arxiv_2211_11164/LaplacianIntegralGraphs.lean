module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunyo Moon, Hyungkee Yoo, "On the Laplacian
   spectrum of k-symmetric graphs", arXiv:2211.11164, https://arxiv.org/abs/2211.11164, DOI:
   https://doi.org/10.1016/j.disc.2023.113681. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianIntegral
public import Papers.arxiv_2211_11164.SymmetricGraph

import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments
import PaperLib.LinearAlgebra.Matrix.ToeplitzInversion
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Laplacian Integral $k$-Symmetric Graphs $\mathcal{C}(n, m)$ and $\mathcal{C}(n, k, m)$

This module formalizes Section 5 (`Laplacian integral graphs`) and Theorem 1.2 of Sunyo Moon and
Hyungkee Yoo, *On the Laplacian spectrum of $k$-symmetric graphs* (`arXiv:2211.11164`).

## Main declarations

- **Canonical families $\mathcal{C}(n, k, m)$ and $\mathcal{C}(n, m)$ and $k$-symmetric join
  uniqueness**:
  `Papers.arxiv_2211_11164.cGenGraph`, `Papers.arxiv_2211_11164.cGraph`,
  `Papers.arxiv_2211_11164.cGenGraph_self_eq_cGraph`,
  `Papers.arxiv_2211_11164.kSymmJoinCompleteIsoCGenGraph`,
  `Papers.arxiv_2211_11164.isKSymmetric_cGenGraph`,
  `Papers.arxiv_2211_11164.isKSymmetric_cGraph`.
- **Induced $P_4$ and non-cograph characterization**:
  `Papers.arxiv_2211_11164.pathFourEmbeddingCGraph`,
  `Papers.arxiv_2211_11164.not_isCograph_cGraph`,
  `Papers.arxiv_2211_11164.isCograph_cGraph_one`.
- **Laplacian characteristic polynomials (Theorems 5.1 and 5.3)**:
  `Papers.arxiv_2211_11164.charpoly_lapMatrix_cGenGraph`,
  `Papers.arxiv_2211_11164.charpoly_lapMatrix_cGraph`,
  `Papers.arxiv_2211_11164.charpoly_lapMatrix_kSymmJoinComplete`.
- **Laplacian integrality, Vieta family, corollaries, counterexamples, and Theorem 1.2**:
  `Papers.arxiv_2211_11164.exists_real_root_cGraph_quad`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGenGraph_iff`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGraph_iff`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGraph_swap`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGraph_swap_of_two_le`,
  `Papers.arxiv_2211_11164.coro_5_2_a_counterexample`,
  `Papers.arxiv_2211_11164.vieta_rskl_eq`,
  `Papers.arxiv_2211_11164.vieta_rskl_eq_of_lt`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGraph_mul_succ_pred`,
  `Papers.arxiv_2211_11164.isRegularOfDegree_cGraph_self`,
  `Papers.arxiv_2211_11164.isRegular_and_laplacianIntegral_cGraph_sq_add`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGenGraph_div`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGenGraph_mul_div`,
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGenGraph_mul_div_of_two_le`,
  `Papers.arxiv_2211_11164.coro_5_5_counterexample`,
  `Papers.arxiv_2211_11164.infinite_laplacianIntegral_cGraph_pairs`,
  `Papers.arxiv_2211_11164.infinite_nonCograph_laplacianIntegral_cGraph_pairs`.

## Source correspondence

- Theorem 1.2 (`\label{thm:main2}`, `main_arxiv.tex` lines 132–142):
  `infinite_laplacianIntegral_cGraph_pairs`,
  `infinite_nonCograph_laplacianIntegral_cGraph_pairs`, `not_isCograph_cGraph`.
- Section 5 (`\label{sec:laplacian}`, `main_arxiv.tex` lines 623–831):
  - Construction of $\mathcal{C}(n, m)$ and induced $P_4$ (`main_arxiv.tex` lines 626–634):
    `cGraph`, `pathFourEmbeddingCGraph`, `not_isCograph_cGraph`, `isCograph_cGraph_one`.
  - Theorem 5.1 (`\label{thm:char}`, `main_arxiv.tex` lines 636–695):
    `charpoly_lapMatrix_cGraph`.
  - Corollary 5.2 (`main_arxiv.tex` lines 698–725):
    `isLaplacianIntegral_cGraph_swap`, `coro_5_2_a_counterexample`, `vieta_rskl_eq`,
    `isLaplacianIntegral_cGraph_mul_succ_pred`, `isRegularOfDegree_cGraph_self`,
    `isRegular_and_laplacianIntegral_cGraph_sq_add`.
  - Construction and uniqueness up to isomorphism of $\mathcal{C}(n, k, m)$
    (`main_arxiv.tex` lines 727–730): `cGenGraph`, `kSymmJoinCompleteIsoCGenGraph`.
  - Theorem 5.3 (`\label{thm:char-k}`, `main_arxiv.tex` lines 733–801):
    `charpoly_lapMatrix_cGenGraph`, `charpoly_lapMatrix_kSymmJoinComplete`.
  - Corollary 5.4 (`\label{coro:n-k}`, `main_arxiv.tex` lines 805–820):
    `isLaplacianIntegral_cGenGraph_div`.
  - Corollary 5.5 (`\label{coro:k-n}`, `main_arxiv.tex` lines 822–831):
    `isLaplacianIntegral_cGenGraph_mul_div`, `coro_5_5_counterexample`.

## Formalization Notes

- Corollary 5.2(a) (`main_arxiv.tex` line 701) omits the boundary guard $n \ge 2$ (or $m = 1$):
  at $n = 1, m = 2$, $\mathcal{C}(1, 2) \cong P_3$ is Laplacian integral because $(n - 1) = 0$
  eliminates the quadratic factor, whereas $\mathcal{C}(2, 1) \cong P_4$ has non-integer
  eigenvalues $2 \pm \sqrt{2}$ (`coro_5_2_a_counterexample`). The implication holds whenever
  $n \ge 2$ or $m = 1$ (`isLaplacianIntegral_cGraph_swap`).
- Corollary 5.5 (`\label{coro:k-n}`, `main_arxiv.tex` lines 822–824) omits the boundary guard
  $k \ge 2$ (or $n = 1$): at $n = 2, k = 1, m = 2$ ($d = 2$), $\mathcal{C}(2, 1, 2)$ is Laplacian
  integral because $(k - 1) = 0$ eliminates the quadratic factor, whereas $\mathcal{C}(2, 2, 4)$
  carries $x^2 - 7 x + 8$ with non-integer roots $(7 \pm \sqrt{17}) / 2$
  (`coro_5_5_counterexample`). The implication holds whenever $k \ge 2$ or $n = 1$
  (`isLaplacianIntegral_cGenGraph_mul_div`).
-/

public section

namespace Papers.arxiv_2211_11164

open SimpleGraph Matrix Polynomial
open scoped Matrix Polynomial Kronecker

/-! ### 1. The Families $\mathcal{C}(n, k, m)$ and $\mathcal{C}(n, m)$ -/

section GraphFamilies

/-- The canonical $k$-symmetric join graph $\mathcal{C}(n, k, m) = \overline{K}_k \vee_k m K_n$
on $\mathrm{Fin}\,k \oplus (\mathrm{Fin}\,m \times \mathrm{Fin}\,n)$: the left part
$\mathrm{Fin}\,k$ is edgeless, the right part consists of $m$ disjoint cliques $K_n$, and
`.inl j` is adjacent to `.inr (r, u)` iff $j \cdot \lfloor n/k \rfloor \le u <
(j + 1) \cdot \lfloor n/k \rfloor$. -/
def cGenGraph (n k m : ℕ) : SimpleGraph (Fin k ⊕ (Fin m × Fin n)) where
  Adj
    | .inl _, .inl _ => False
    | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2
    | .inl j, .inr x | .inr x, .inl j =>
        j.val * (n / k) ≤ x.2.val ∧ x.2.val < (j.val + 1) * (n / k)
  symm.symm
    | .inl _, .inl _ => id
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl _ => id
    | .inr _ => fun ⟨_, h⟩ ↦ h rfl

theorem cGenGraph_def (n k m : ℕ) :
    (cGenGraph n k m).Adj = fun x y ↦ match x, y with
      | .inl _, .inl _ => False
      | .inr a, .inr b => a.1 = b.1 ∧ a.2 ≠ b.2
      | .inl j, .inr a | .inr a, .inl j =>
          j.val * (n / k) ≤ a.2.val ∧ a.2.val < (j.val + 1) * (n / k) := by rfl

@[simp]
theorem cGenGraph_adj_inl {n k m : ℕ} (j₁ j₂ : Fin k) :
    (cGenGraph n k m).Adj (.inl j₁) (.inl j₂) ↔ False := by rfl

@[simp]
theorem cGenGraph_adj_inr {n k m : ℕ} (x y : Fin m × Fin n) :
    (cGenGraph n k m).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by rfl

@[simp]
theorem cGenGraph_adj_inl_inr {n k m : ℕ} (j : Fin k) (x : Fin m × Fin n) :
    (cGenGraph n k m).Adj (.inl j) (.inr x) ↔
      j.val * (n / k) ≤ x.2.val ∧ x.2.val < (j.val + 1) * (n / k) := by rfl

@[simp]
theorem cGenGraph_adj_inr_inl {n k m : ℕ} (x : Fin m × Fin n) (j : Fin k) :
    (cGenGraph n k m).Adj (.inr x) (.inl j) ↔
      j.val * (n / k) ≤ x.2.val ∧ x.2.val < (j.val + 1) * (n / k) := by rfl

instance instDecidableRelCGenGraphAdj (n k m : ℕ) : DecidableRel (cGenGraph n k m).Adj
  | .inl j₁, .inl j₂ => decidable_of_iff False (cGenGraph_adj_inl j₁ j₂).symm
  | .inr x, .inr y => decidable_of_iff _ (cGenGraph_adj_inr x y).symm
  | .inl j, .inr x => decidable_of_iff _ (cGenGraph_adj_inl_inr j x).symm
  | .inr x, .inl j => decidable_of_iff _ (cGenGraph_adj_inr_inl x j).symm

/-- The canonical $n$-symmetric join graph $\mathcal{C}(n, m) = \overline{K}_n \vee_n m K_n$
on $\mathrm{Fin}\,n \oplus (\mathrm{Fin}\,m \times \mathrm{Fin}\,n)$, joining `.inl j` to
`.inr (r, u)` iff $j = u$. -/
def cGraph (n m : ℕ) : SimpleGraph (Fin n ⊕ (Fin m × Fin n)) where
  Adj
    | .inl _, .inl _ => False
    | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2
    | .inl j, .inr x | .inr x, .inl j => j = x.2
  symm.symm
    | .inl _, .inl _ => id
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl _ => id
    | .inr _ => fun ⟨_, h⟩ ↦ h rfl

theorem cGraph_def (n m : ℕ) :
    (cGraph n m).Adj = fun x y ↦ match x, y with
      | .inl _, .inl _ => False
      | .inr a, .inr b => a.1 = b.1 ∧ a.2 ≠ b.2
      | .inl j, .inr a | .inr a, .inl j => j = a.2 := by rfl

@[simp]
theorem cGraph_adj_inl {n m : ℕ} (j₁ j₂ : Fin n) :
    (cGraph n m).Adj (.inl j₁) (.inl j₂) ↔ False := by rfl

@[simp]
theorem cGraph_adj_inr {n m : ℕ} (x y : Fin m × Fin n) :
    (cGraph n m).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by rfl

@[simp]
theorem cGraph_adj_inl_inr {n m : ℕ} (j : Fin n) (x : Fin m × Fin n) :
    (cGraph n m).Adj (.inl j) (.inr x) ↔ j = x.2 := by rfl

@[simp]
theorem cGraph_adj_inr_inl {n m : ℕ} (x : Fin m × Fin n) (j : Fin n) :
    (cGraph n m).Adj (.inr x) (.inl j) ↔ j = x.2 := by rfl

instance instDecidableRelCGraphAdj (n m : ℕ) : DecidableRel (cGraph n m).Adj
  | .inl j₁, .inl j₂ => decidable_of_iff False (cGraph_adj_inl j₁ j₂).symm
  | .inr x, .inr y => decidable_of_iff _ (cGraph_adj_inr x y).symm
  | .inl j, .inr x => decidable_of_iff _ (cGraph_adj_inl_inr j x).symm
  | .inr x, .inl j => decidable_of_iff _ (cGraph_adj_inr_inl x j).symm

/-- For $n > 0$, $\mathcal{C}(n, n, m)$ coincides identically with $\mathcal{C}(n, m)$. -/
theorem cGenGraph_self_eq_cGraph {n : ℕ} (hn : 0 < n) (m : ℕ) :
    cGenGraph n n m = cGraph n m := by
  ext x y
  rcases x with j | ⟨r, u⟩ <;> rcases y with j' | ⟨r', u'⟩
  · simp
  · simp only [cGenGraph_adj_inl_inr, cGraph_adj_inl_inr, Nat.div_self hn, mul_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
  · simp only [cGenGraph_adj_inr_inl, cGraph_adj_inr_inl, Nat.div_self hn, mul_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
  · simp

/-- Uniqueness up to isomorphism of $\overline{K}_k \vee_k m K_n$: for any $k \mid n$ with
$n > 0$, any family of $k$-symmetric automorphisms $\varphi_r$ of $K_n$, and any choice of bases
$B_r$ of $\varphi_r$, the resulting $k$-symmetric join is isomorphic to `cGenGraph n k m`. -/
noncomputable def kSymmJoinCompleteIsoCGenGraph {n k m : ℕ} [NeZero k] (hn : 0 < n) (hk : k ∣ n)
    (φ : Fin m → (completeGraph (Fin n) ≃g completeGraph (Fin n)))
    (hφ : ∀ r, IsKSymmetricAut (completeGraph (Fin n)) k (φ r))
    (B : Fin m → Set (Fin n))
    (hB : ∀ r, IsSymmBase (completeGraph (Fin n)) k (φ r) (B r)) :
    kSymmJoin k (⊥ : SimpleGraph (Fin k)) (botFinRot k) {0}
      (SimpleGraph.sigmaGraph fun _ : Fin m ↦ completeGraph (Fin n))
      (sigmaAut (fun _ : Fin m ↦ completeGraph (Fin n)) φ)
      {x | x.2 ∈ B x.1} ≃g cGenGraph n k m := by
  classical
  let d : ℕ := n / k
  have hkd : k * d = n := Nat.mul_div_cancel' hk
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hk) (NeZero.pos k)
  have hcardB : ∀ r : Fin m, Fintype.card (B r) = d := fun r ↦ by
    simpa [Fintype.card_fin] using (hφ r).card_base_eq_div (hB r)
  let eB : ∀ r : Fin m, B r ≃ Fin d := fun r ↦ Fintype.equivFinOfCardEq (hcardB r)
  let eFin : Fin k × Fin d ≃ Fin n := finProdFinEquiv.trans (finCongr hkd)
  let eFiber : ∀ r : Fin m, Fin n ≃ Fin n := fun r ↦
    ((hφ r).symmBaseOrbitEquiv (hB r)).symm.trans
      (((Equiv.refl (Fin k)).prodCongr (eB r)).trans eFin)
  let eRight : (Σ _ : Fin m, Fin n) ≃ Fin m × Fin n :=
    { toFun := fun p ↦ (p.1, eFiber p.1 p.2)
      invFun := fun p ↦ ⟨p.1, (eFiber p.1).symm p.2⟩
      left_inv := fun ⟨r, u⟩ ↦ by simp
      right_inv := fun ⟨r, u⟩ ↦ by simp }
  have hslice : ∀ (r : Fin m) (j : Fin k) (u : Fin n),
      u ∈ (⇑(φ r ^ (j : ℕ))) '' B r ↔
        j.val * d ≤ (eFiber r u).val ∧ (eFiber r u).val < (j.val + 1) * d := by
    intro r j u
    obtain ⟨⟨j₀, b₀⟩, rfl⟩ := ((hφ r).symmBaseOrbitEquiv (hB r)).surjective u
    have heF : eFiber r ((hφ r).symmBaseOrbitEquiv (hB r) (j₀, b₀)) =
        eFin (j₀, eB r b₀) := by
      dsimp only [eFiber, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    have hval : (eFin (j₀, eB r b₀)).val = j₀.val * d + (eB r b₀).val := by
      simp only [eFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv]
      change (eB r b₀).val + d * j₀.val = j₀.val * d + (eB r b₀).val
      ring
    rw [heF, hval, IsKSymmetricAut.symmBaseOrbitEquiv_apply]
    have hmem : (φ r ^ (j₀ : ℕ)) b₀.1 ∈ (⇑(φ r ^ (j : ℕ))) '' B r ↔ j₀ = j := by
      constructor
      · intro h
        by_contra hne
        exact Set.disjoint_left.mp ((hφ r).pairwise_disjoint_of_isSymmBase (hB r) hne)
          ⟨b₀.1, b₀.2, rfl⟩ h
      · rintro rfl
        exact ⟨b₀.1, b₀.2, rfl⟩
    rw [hmem]
    have hb_lt : (eB r b₀).val < d := (eB r b₀).isLt
    constructor
    · rintro rfl
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left hb_lt _
    · rintro ⟨hle, hlt⟩
      have hdiv : (j₀.val * d + (eB r b₀).val) / d = j₀.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hb_lt, add_zero]
      have hdiv_ge : j.val ≤ (j₀.val * d + (eB r b₀).val) / d :=
        (Nat.le_div_iff_mul_le hd).mpr hle
      have hdiv_lt : (j₀.val * d + (eB r b₀).val) / d < j.val + 1 :=
        (Nat.div_lt_iff_lt_mul hd).mpr hlt
      exact Fin.ext (by omega)
  have hcross : ∀ (j : Fin k) (p : Σ _ : Fin m, Fin n),
      (∃ i : Fin k, j ∈ (⇑((botFinRot k) ^ (i : ℕ))) '' ({0} : Set (Fin k)) ∧
          p ∈ (⇑((sigmaAut (fun _ : Fin m ↦ completeGraph (Fin n)) φ) ^ (i : ℕ))) ''
            {x : Σ _ : Fin m, Fin n | x.2 ∈ B x.1}) ↔
        j.val * d ≤ (eRight p).2.val ∧ (eRight p).2.val < (j.val + 1) * d := by
    intro j ⟨r, u⟩
    have hbot : ∀ i : Fin k,
        j ∈ (⇑((botFinRot k) ^ (i : ℕ))) '' ({0} : Set (Fin k)) ↔ i = j := by
      intro i
      simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, botFinRot_pow_apply,
        zero_add]
      constructor
      · intro h
        exact Fin.ext (by simpa [Fin.val_ofNat, Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val h)
      · intro h
        subst h
        exact Fin.ext (by simp)
    simp only [hbot, exists_eq_left]
    have hsig :
        (⟨r, u⟩ : Σ _ : Fin m, Fin n) ∈
            (⇑((sigmaAut (fun _ : Fin m ↦ completeGraph (Fin n)) φ) ^ (j : ℕ))) ''
              {x : Σ _ : Fin m, Fin n | x.2 ∈ B x.1} ↔
          u ∈ (⇑(φ r ^ (j : ℕ))) '' B r := by
      constructor
      · rintro ⟨⟨r', b'⟩, hb', heq⟩
        rw [sigmaAut_pow_apply, Sigma.mk.inj_iff] at heq
        rcases heq with ⟨rfl, hu⟩
        rw [heq_eq_eq] at hu
        exact ⟨b', hb', hu⟩
      · rintro ⟨b', hb', rfl⟩
        exact ⟨⟨r, b'⟩, hb', by rw [sigmaAut_pow_apply]⟩
    rw [hsig]
    exact hslice r j u
  exact
    { toEquiv := (Equiv.refl (Fin k)).sumCongr eRight
      map_rel_iff' := by
        rintro (j₁ | ⟨r₁, u₁⟩) (j₂ | ⟨r₂, u₂⟩)
        · simp
        · simpa [cGenGraph_adj_inl_inr, kSymmJoin_adj_inl_inr] using (hcross j₁ ⟨r₂, u₂⟩).symm
        · simpa [cGenGraph_adj_inr_inl, kSymmJoin_adj_inr_inl] using (hcross j₂ ⟨r₁, u₁⟩).symm
        · simp only [Equiv.sumCongr_apply, Sum.map_inr, cGenGraph_adj_inr, kSymmJoin_adj_inr]
          change (r₁ = r₂ ∧ eFiber r₁ u₁ ≠ eFiber r₂ u₂) ↔
            (SimpleGraph.sigmaGraph fun _ : Fin m ↦ completeGraph (Fin n)).Adj ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
          by_cases hr : r₁ = r₂
          · subst hr
            simp [(eFiber r₁).injective.eq_iff]
          · simp [hr, SimpleGraph.sigmaGraph_adj_mk] }

/-- Every graph $\mathcal{C}(n, k, m)$ with $0 < n$ and $k \mid n$ is $k$-symmetric. -/
theorem isKSymmetric_cGenGraph {n k m : ℕ} (hn : 0 < n) (hk : k ∣ n) :
    IsKSymmetric (cGenGraph n k m) k := by
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk hn
  have : NeZero k := ⟨hkpos.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let e : (⊥ : SimpleGraph (Fin k)) ≃g cGenGraph n k 0 :=
      { toEquiv :=
          { toFun := Sum.inl
            invFun := fun x ↦ match x with
              | .inl j => j
              | .inr p => Fin.elim0 p.1
            left_inv := fun _ ↦ rfl
            right_inv := fun x ↦ match x with
              | .inl _ => rfl
              | .inr p => Fin.elim0 p.1 }
        map_rel_iff' := fun {a b} ↦ by simp }
    exact (Iso.isKSymmetric_iff e).mp (isKSymmetricAut_botFinRot k).isKSymmetric
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let φ0 : completeGraph (Fin n) ≃g completeGraph (Fin n) :=
      (completeGraphFinRot n) ^ (n / k)
    have hφ0 : IsKSymmetricAut (completeGraph (Fin n)) k φ0 :=
      (isKSymmetricAut_completeGraphFinRot n).pow_div hk
    obtain ⟨B0, hB0⟩ := hφ0.exists_isSymmBase
    let e := kSymmJoinCompleteIsoCGenGraph (m := m) hn hk (fun _ ↦ φ0) (fun _ ↦ hφ0)
      (fun _ ↦ B0) (fun _ ↦ hB0)
    have hjoin :
        IsKSymmetric
          (kSymmJoin k (⊥ : SimpleGraph (Fin k)) (botFinRot k) {0}
            (sigmaGraph fun _ : Fin m ↦ completeGraph (Fin n))
            (sigmaAut (fun _ : Fin m ↦ completeGraph (Fin n)) fun _ ↦ φ0)
            {x | x.2 ∈ B0}) k :=
      IsKSymmetric.kSymmJoin {0} {x | x.2 ∈ B0}
        (isKSymmetricAut_botFinRot k) (IsKSymmetricAut.sigmaAut fun _ ↦ hφ0)
    exact (Iso.isKSymmetric_iff e).mp hjoin

/-- Every graph $\mathcal{C}(n, m)$ with $0 < n$ is $n$-symmetric. -/
theorem isKSymmetric_cGraph {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsKSymmetric (cGraph n m) n := by
  rw [← cGenGraph_self_eq_cGraph hn m]
  exact isKSymmetric_cGenGraph hn dvd_rfl

end GraphFamilies

/-! ### 2. Induced $P_4$ and Non-Cograph Characterization -/

section NonCograph

/-- Explicit induced $P_4$ embedding into $\mathcal{C}(n, m)$ for $n \ge 2$ and $m \ge 1$:
$0 \mapsto \mathrm{inl}(0)$, $1 \mapsto \mathrm{inr}(0, 0)$, $2 \mapsto \mathrm{inr}(0, 1)$,
$3 \mapsto \mathrm{inl}(1)$. -/
def pathFourEmbeddingCGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) :
    pathGraph 4 ↪g cGraph n m := by
  let g : Fin 4 → Fin n ⊕ (Fin m × Fin n)
    | ⟨0, _⟩ => .inl ⟨0, by omega⟩
    | ⟨1, _⟩ => .inr (⟨0, hm⟩, ⟨0, by omega⟩)
    | ⟨2, _⟩ => .inr (⟨0, hm⟩, ⟨1, by omega⟩)
    | ⟨3, _⟩ => .inl ⟨1, by omega⟩
  refine
    { toFun := g
      inj' := ?_
      map_rel_iff' := ?_ }
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [g, Fin.ext_iff] at hab ⊢
  · intro a b
    change (cGraph n m).Adj (g a) (g b) ↔ (pathGraph 4).Adj a b
    fin_cases a <;> fin_cases b <;>
      simp [g, SimpleGraph.pathGraph_adj, Fin.ext_iff]

/-- For every $n \ge 2$ and $m \ge 1$, $\mathcal{C}(n, m)$ contains $P_4$ as an induced subgraph
and is therefore not a cograph. -/
theorem not_isCograph_cGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) :
    ¬ (cGraph n m).IsCograph :=
  SimpleGraph.not_isCograph_iff.mpr ⟨pathFourEmbeddingCGraph hn hm⟩

/-- Sharpness of $n \ge 2$ in `not_isCograph_cGraph`: at $n = 1$, $\mathcal{C}(1, m)$ is the
complete join $\overline{K}_1 \vee \overline{K}_m$ (a star $K_{1, m}$) and is therefore a
cograph. -/
theorem isCograph_cGraph_one (m : ℕ) : (cGraph 1 m).IsCograph := by
  let e : ((⊥ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin m × Fin 1))) ≃g cGraph 1 m :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        rintro (j₁ | ⟨r₁, u₁⟩) (j₂ | ⟨r₂, u₂⟩)
        · simp [SimpleGraph.join_adj]
        · simp [SimpleGraph.join_adj, Subsingleton.elim j₁ u₂]
        · simp [SimpleGraph.join_adj, Subsingleton.elim j₂ u₁]
        · simp [SimpleGraph.join_adj, Subsingleton.elim u₁ u₂] }
  exact (SimpleGraph.Iso.isCograph_iff e).mp
    (SimpleGraph.isCograph_bot.join SimpleGraph.isCograph_bot)

end NonCograph

/-! ### 3. Laplacian Characteristic Polynomials of $\mathcal{C}(n, k, m)$ and $\mathcal{C}(n, m)$ -/

section LaplacianCharpoly

private lemma cGenGraph_degree_inl {n k m : ℕ} (hk : k ∣ n) (j : Fin k) :
    (cGenGraph n k m).degree (.inl j) = m * (n / k) := by
  let d : ℕ := n / k
  have hkd : k * d = n := Nat.mul_div_cancel' hk
  let f : Fin m × Fin d ↪ Fin k ⊕ (Fin m × Fin n) :=
    ⟨fun p ↦ .inr (p.1, ⟨j.val * d + p.2.val, by
      have h1 : j.val * d + p.2.val < (j.val + 1) * d := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left p.2.isLt _
      have h2 : (j.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d j.isLt
      omega⟩), by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext (Nat.add_left_cancel h.2))⟩
  have hnf : (cGenGraph n k m).neighborFinset (.inl j) = Finset.univ.map f := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and]
    rcases v with j' | ⟨r, u⟩
    · simp [f]
    · simp only [cGenGraph_adj_inl_inr]
      constructor
      · rintro ⟨hle, hlt⟩
        have hlt' : u.val - j.val * d < d := by
          have hd_eq : j.val * (n / k) = j.val * d := rfl
          have hd_eq2 : (j.val + 1) * (n / k) = j.val * d + d := by
            change (j.val + 1) * d = j.val * d + d
            rw [Nat.add_mul, one_mul]
          omega
        refine ⟨(r, ⟨u.val - j.val * d, hlt'⟩), ?_⟩
        change Sum.inr (r, ⟨j.val * d + (u.val - j.val * d), _⟩) = Sum.inr (r, u)
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
        exact Fin.ext (Nat.add_sub_of_le hle)
      · rintro ⟨⟨r', s⟩, h⟩
        change Sum.inr (r', ⟨j.val * d + s.val, _⟩) = Sum.inr (r, u) at h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, hu⟩
        have hu' : j.val * d + s.val = u.val := congrArg Fin.val hu
        rw [← hu']
        change j.val * d ≤ j.val * d + s.val ∧ j.val * d + s.val < (j.val + 1) * d
        refine ⟨Nat.le_add_right _ _, ?_⟩
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left s.isLt _
  rw [SimpleGraph.degree, hnf, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma cGenGraph_degree_inr {n k m : ℕ} (hn : 0 < n) (hk : k ∣ n) (x : Fin m × Fin n) :
    (cGenGraph n k m).degree (.inr x) = n := by
  let d : ℕ := n / k
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk hn
  have hkd : k * d = n := Nat.mul_div_cancel' hk
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hk) hkpos
  have hj_lt : x.2.val / d < k := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have hlt : x.2.val < n := x.2.isLt
    omega
  let j₀ : Fin k := ⟨x.2.val / d, hj_lt⟩
  let f : Fin n ↪ Fin k ⊕ (Fin m × Fin n) :=
    ⟨fun u ↦ if u = x.2 then .inl j₀ else .inr (x.1, u), by
      intro u₁ u₂ h
      by_cases h1 : u₁ = x.2 <;> by_cases h2 : u₂ = x.2
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at h
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at h
      · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
        exact h⟩
  have hnf : (cGenGraph n k m).neighborFinset (.inr x) = Finset.univ.map f := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and]
    rcases v with j | ⟨r, u⟩
    · simp only [cGenGraph_adj_inr_inl]
      constructor
      · rintro ⟨hle, hlt⟩
        refine ⟨x.2, ?_⟩
        change (if x.2 = x.2 then Sum.inl j₀ else Sum.inr (x.1, x.2)) = Sum.inl j
        simp only [↓reduceIte, Sum.inl.injEq]
        have hdiv : x.2.val / d = j.val := by
          have hge : j.val ≤ x.2.val / d := (Nat.le_div_iff_mul_le hd).mpr hle
          have hlt' : x.2.val / d < j.val + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
          omega
        exact Fin.ext hdiv
      · rintro ⟨u', hu'⟩
        change (if u' = x.2 then Sum.inl j₀ else Sum.inr (x.1, u')) = Sum.inl j at hu'
        by_cases hux : u' = x.2
        · simp only [hux, ↓reduceIte, Sum.inl.injEq] at hu'
          subst hu'
          change (x.2.val / d) * (n / k) ≤ x.2.val ∧ x.2.val < (x.2.val / d + 1) * (n / k)
          dsimp [d] at *
          refine ⟨?_, ?_⟩
          · rw [Nat.mul_comm]
            exact Nat.mul_div_le x.2.val (n / k)
          · rw [Nat.add_mul, one_mul, Nat.mul_comm]
            have hmod : x.2.val % (n / k) < n / k := Nat.mod_lt _ hd
            have hdm := Nat.div_add_mod x.2.val (n / k)
            omega
        · simp [hux] at hu'
    · simp only [cGenGraph_adj_inr]
      constructor
      · rintro ⟨hrx, hne⟩
        refine ⟨u, ?_⟩
        change (if u = x.2 then Sum.inl j₀ else Sum.inr (x.1, u)) = Sum.inr (r, u)
        have hux : u ≠ x.2 := hne.symm
        simp only [hux, ↓reduceIte, Sum.inr.injEq]
        exact Prod.ext hrx rfl
      · rintro ⟨u', hu'⟩
        change (if u' = x.2 then Sum.inl j₀ else Sum.inr (x.1, u')) = Sum.inr (r, u) at hu'
        by_cases hux : u' = x.2
        · simp [hux] at hu'
        · simp only [hux, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hu'
          rcases hu' with ⟨hrx, rfl⟩
          exact ⟨hrx, Ne.symm hux⟩
  rw [SimpleGraph.degree, hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma ratFunc_X_sub_natCast_ne_zero (c : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X - (c : RatFunc ℚ) ≠ 0 := by
  have hpoly : (Polynomial.X - (c : ℚ[X])) ≠ 0 := by
    intro h
    have h1 : (Polynomial.X - Polynomial.C (c : ℚ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (c : ℚ)
    rw [show Polynomial.C (c : ℚ) = (c : ℚ[X]) by simp] at h1
    rw [h] at h1
    simp at h1
  intro h0
  apply hpoly
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  rw [map_sub, map_natCast, map_zero]
  exact h0

private lemma charpoly_map_eq {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (M : Matrix ι ι R) (f : R →+* S) :
    (M.map f).charpoly = M.charpoly.map f := by
  rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private lemma det_fromBlocks_of_isUnit₂₂ {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (A₁₁ : Matrix m m R) (A₁₂ : Matrix m n R) (A₂₁ : Matrix n m R) (A₂₂ : Matrix n n R)
    (hA₂₂ : IsUnit A₂₂) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det =
      A₂₂.det * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det := by
  have hdet : IsUnit A₂₂.det := (Matrix.isUnit_iff_isUnit_det A₂₂).mp hA₂₂
  let _ : Invertible A₂₂ :=
    ⟨A₂₂⁻¹, Matrix.nonsing_inv_mul A₂₂ hdet, Matrix.mul_nonsing_inv A₂₂ hdet⟩
  exact Matrix.det_fromBlocks₂₂ A₁₁ A₁₂ A₂₁ A₂₂

open scoped Kronecker

private lemma isUnit_one_kronecker {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] {B : Matrix n n R} (hB : IsUnit B) :
    IsUnit ((1 : Matrix m m R) ⊗ₖ B) := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨⟨(1 : Matrix m m R) ⊗ₖ B, (1 : Matrix m m R) ⊗ₖ B⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, mul_one, Matrix.mul_nonsing_inv B hBdet,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, mul_one, Matrix.nonsing_inv_mul B hBdet,
      Matrix.one_kronecker_one]

private lemma inv_one_kronecker_of_isUnit {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] {B : Matrix n n R} (hB : IsUnit B) :
    ((1 : Matrix m m R) ⊗ₖ B)⁻¹ = (1 : Matrix m m R) ⊗ₖ B⁻¹ := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, mul_one, Matrix.mul_nonsing_inv B hBdet,
    Matrix.one_kronecker_one]

private lemma charpoly_lapMatrix_cGenGraph_rat {n k m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hk : k ∣ n) :
    let d := n / k
    ((cGenGraph n k m).lapMatrix ℚ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (m - 1) *
        (Polynomial.X - ((n + 1 : ℕ) : ℚ[X])) ^ (m * (n - 1) + 1 - k) *
        (Polynomial.X - ((m * d + 1 : ℕ) : ℚ[X])) *
        (Polynomial.X ^ 2 - ((m * d + n + 1 : ℕ) : ℚ[X]) * Polynomial.X +
          ((m * d * n : ℕ) : ℚ[X])) ^ (k - 1) := by
  intro d
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk hn
  have hkd : k * d = n := Nat.mul_div_cancel' hk
  have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hk) hkpos
  have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hdpos⟩⟩
  have : Nonempty (Fin k × Fin d) := inferInstance
  -- Reindex Fin n to Fin k × Fin d on the right summand so Kronecker blocks match directly
  let eN : Fin k × Fin d ≃ Fin n := finProdFinEquiv.trans (finCongr hkd)
  let eV : Fin k ⊕ (Fin m × (Fin k × Fin d)) ≃ Fin k ⊕ (Fin m × Fin n) :=
    (Equiv.refl (Fin k)).sumCongr ((Equiv.refl (Fin m)).prodCongr eN)
  have heN_slice : ∀ (j : Fin k) (p : Fin k × Fin d),
      (j.val * (n / k) ≤ (eN p).val ∧ (eN p).val < (j.val + 1) * (n / k)) ↔ j = p.1 := by
    intro j ⟨j₀, s⟩
    change (j.val * d ≤ (eN (j₀, s)).val ∧ (eN (j₀, s)).val < (j.val + 1) * d) ↔ j = j₀
    have hval : (eN (j₀, s)).val = j₀.val * d + s.val := by
      simp only [eN, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv]
      change s.val + d * j₀.val = j₀.val * d + s.val
      ring
    rw [hval]
    have hs : s.val < d := s.isLt
    constructor
    · rintro ⟨hle, hlt⟩
      have hdiv : (j₀.val * d + s.val) / d = j₀.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hs, add_zero]
      have hge : j.val ≤ (j₀.val * d + s.val) / d := (Nat.le_div_iff_mul_le hdpos).mpr hle
      have hlt' : (j₀.val * d + s.val) / d < j.val + 1 := (Nat.div_lt_iff_lt_mul hdpos).mpr hlt
      exact Fin.ext (by omega)
    · rintro rfl
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left hs _
  -- Embed ℚ[X] into the rational function field K = RatFunc ℚ
  let K := RatFunc ℚ
  let f : ℚ[X] →+* K := algebraMap ℚ[X] K
  let x : K := f Polynomial.X
  apply IsFractionRing.injective ℚ[X] K
  -- Express f(charpoly) as the determinant of the reindexed block matrix over K
  let M : Matrix (Fin k ⊕ (Fin m × (Fin k × Fin d))) (Fin k ⊕ (Fin m × (Fin k × Fin d))) K :=
    (Matrix.reindex eV.symm eV.symm ((cGenGraph n k m).lapMatrix ℚ).charmatrix).map f
  have hLHS : f ((cGenGraph n k m).lapMatrix ℚ).charpoly = M.det := by
    rw [Matrix.charpoly, RingHom.map_det, ← Matrix.det_reindex_self eV.symm]
    rfl
  let A₁₁ : Matrix (Fin k) (Fin k) K := (x - ((m * d : ℕ) : K)) • (1 : Matrix (Fin k) (Fin k) K)
  let A₁₂ : Matrix (Fin k) (Fin m × (Fin k × Fin d)) K :=
    Matrix.of fun j p ↦ if j = p.2.1 then 1 else 0
  let A₂₁ : Matrix (Fin m × (Fin k × Fin d)) (Fin k) K :=
    Matrix.of fun p j ↦ if j = p.2.1 then 1 else 0
  let B : Matrix (Fin k × Fin d) (Fin k × Fin d) K :=
    (x - ((n + 1 : ℕ) : K)) • (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) K) +
      Matrix.of fun _ _ ↦ (1 : K)
  let A₂₂ : Matrix (Fin m × (Fin k × Fin d)) (Fin m × (Fin k × Fin d)) K :=
    (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B
  have hM_blocks : M = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext u v
    rcases u with j₁ | ⟨r₁, p₁⟩ <;> rcases v with j₂ | ⟨r₂, p₂⟩
    · simp only [M, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, eV, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
        Matrix.fromBlocks_apply₁₁, A₁₁, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.charmatrix_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply,
        cGenGraph_adj_inl, ite_false, sub_zero, cGenGraph_degree_inl hk]
      by_cases h : j₁ = j₂
      · subst h
        simp only [↓reduceIte, mul_one, map_sub, ← Polynomial.algebraMap_eq, map_natCast]
        rfl
      · simp [h, f]
    · simp only [M, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, eV, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Matrix.fromBlocks_apply₁₂, A₁₂, Matrix.of_apply,
        Matrix.charmatrix_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply, reduceCtorEq,
        ite_false, zero_sub, cGenGraph_adj_inl_inr]
      by_cases h : j₁ = p₂.1
      · have hs : j₁.val * (n / k) ≤ (eN p₂).val ∧ (eN p₂).val < (j₁.val + 1) * (n / k) :=
          (heN_slice j₁ p₂).mpr h
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hs hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
        simp [f]
      · have hs : ¬ (j₁.val * (n / k) ≤ (eN p₂).val ∧ (eN p₂).val < (j₁.val + 1) * (n / k)) :=
          fun hc ↦ h ((heN_slice j₁ p₂).mp hc)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hs,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        simp [f]
    · simp only [M, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, eV, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Matrix.fromBlocks_apply₂₁, A₂₁, Matrix.of_apply,
        Matrix.charmatrix_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply, reduceCtorEq,
        ite_false, zero_sub, cGenGraph_adj_inr_inl]
      by_cases h : j₂ = p₁.1
      · have hs : j₂.val * (n / k) ≤ (eN p₁).val ∧ (eN p₁).val < (j₂.val + 1) * (n / k) :=
          (heN_slice j₂ p₁).mpr h
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hs hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
        simp [f]
      · have hs : ¬ (j₂.val * (n / k) ≤ (eN p₁).val ∧ (eN p₁).val < (j₂.val + 1) * (n / k)) :=
          fun hc ↦ h ((heN_slice j₂ p₁).mp hc)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hs,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        simp [f]
    · simp only [M, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, eV, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Matrix.fromBlocks_apply₂₂, A₂₂,
        Matrix.kroneckerMap_apply, Matrix.one_apply, B, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Matrix.charmatrix_apply, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, Sum.inr.injEq, Prod.mk.injEq, eN.injective.eq_iff,
        cGenGraph_adj_inr, cGenGraph_degree_inr hn hk]
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases hp : p₁ = p₂
        · subst hp
          have hne_false : ¬ (eN p₁ ≠ eN p₁) := not_not.mpr rfl
          simp only [and_self, hne_false, and_false, ↓reduceIte, sub_zero, map_sub,
            one_mul, mul_one, ← Polynomial.algebraMap_eq, map_natCast]
          change x - (n : K) = x - ((n + 1 : ℕ) : K) + 1
          push_cast
          ring
        · have hp' : eN p₁ ≠ eN p₂ := fun h ↦ hp (eN.injective h)
          simp [hp, hp']
      · simp [hr, f]
  -- Invertibility, determinant, and inverse of B and A₂₂ = I_m ⊗ B via Corollary 2.2
  have hx1 : x - 1 ≠ 0 := by
    simpa [x] using ratFunc_X_sub_natCast_ne_zero 1
  have hxn1 : x - ((n + 1 : ℕ) : K) ≠ 0 := ratFunc_X_sub_natCast_ne_zero (n + 1)
  have hcardB : Fintype.card (Fin k × Fin d) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hkd]
  have hB_shift : (x - ((n + 1 : ℕ) : K)) + (Fintype.card (Fin k × Fin d) : K) * 1 = x - 1 := by
    rw [hcardB]
    push_cast
    ring
  have hB_det : B.det = (x - ((n + 1 : ℕ) : K)) ^ (n - 1) * (x - 1) := by
    have h := Matrix.det_smul_one_add_smul_ones (ι := Fin k × Fin d)
      (x - ((n + 1 : ℕ) : K)) (1 : K)
    rw [one_smul, hcardB, nsmul_eq_mul, mul_one] at h
    rw [h]
    congr 1
    push_cast
    ring
  have hB_unit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, hB_det, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hxn1) hx1
  have hB_inv :
      B⁻¹ = ((x - ((n + 1 : ℕ) : K)) * (x - 1))⁻¹ •
        ((x - 1) • (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) K) -
          Matrix.of fun _ _ ↦ (1 : K)) := by
    have hab : (x - ((n + 1 : ℕ) : K)) + (Fintype.card (Fin k × Fin d) : K) * 1 ≠ 0 := by
      rw [hB_shift]
      exact hx1
    have h := Matrix.inv_smul_one_add_smul_ones_of_ne_zero (ι := Fin k × Fin d)
      (a := x - ((n + 1 : ℕ) : K)) (b := (1 : K)) hxn1 hab
    rw [one_smul, hB_shift] at h
    exact h
  have hA₂₂_unit : IsUnit A₂₂ := isUnit_one_kronecker hB_unit
  have hA₂₂_inv : A₂₂⁻¹ = (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B⁻¹ :=
    inv_one_kronecker_of_isUnit hB_unit
  have hA₂₂_det : A₂₂.det = ((x - ((n + 1 : ℕ) : K)) ^ (n - 1) * (x - 1)) ^ m := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin, hB_det]
  -- Compute the Schur complement A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁ directly matching eqs. (774)-(786)
  let c₀ : K := ((x - ((n + 1 : ℕ) : K)) * (x - 1))⁻¹
  have hB_inv_c₀ :
      B⁻¹ = c₀ • ((x - 1) • (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) K) -
        Matrix.of fun _ _ ↦ (1 : K)) := hB_inv
  have hschur_prod :
      A₁₂ * A₂₂⁻¹ * A₂₁ =
        c₀ • ((((m * d : ℕ) : K) * (x - 1)) • (1 : Matrix (Fin k) (Fin k) K) -
          ((m * d ^ 2 : ℕ) : K) • Matrix.of fun _ _ ↦ (1 : K)) := by
    ext i j
    have hEntry1 : ∀ (r : Fin m) (p : Fin k × Fin d),
        (A₁₂ * A₂₂⁻¹) i (r, p) =
          c₀ * ((x - 1) * (if i = p.1 then (1 : K) else 0) - (d : K)) := by
      rintro r ⟨jp, sp⟩
      rw [Matrix.mul_apply, hA₂₂_inv]
      simp only [A₁₂, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hB_inv_c₀,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp only [↓reduceIte, one_mul, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul]
          have hsp : (∑ s : Fin d, c₀ * ((x - 1) * (if (i, s) = (jp, sp) then 1 else 0) - 1)) =
              c₀ * ((x - 1) * (if i = jp then 1 else 0) - (d : K)) := by
            have hsum_ite : (∑ s : Fin d, if (i, s) = (jp, sp) then (1 : K) else 0) =
                if i = jp then 1 else 0 := by
              by_cases hij : i = jp
              · subst hij
                simp [Prod.mk.injEq]
              · simp [Prod.mk.injEq, hij]
            simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ite,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact hsp
        · intro j' _ hji
          have hij' : i ≠ j' := hji.symm
          simp [hij']
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · intro r' _ hrr'
        simp [hrr']
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, A₂₁]
    rw [Fintype.sum_prod_type]
    have hconst : ∀ r : Fin m,
        (∑ p : Fin k × Fin d, (A₁₂ * A₂₂⁻¹) i (r, p) * (if j = p.1 then 1 else 0)) =
          c₀ * ((d : K) * ((x - 1) * (if i = j then 1 else 0)) - (d : K) ^ 2) := by
      intro r
      simp_rw [hEntry1 r]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp only [mul_ite, mul_one, mul_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        split_ifs <;> ring
      · intro jp _ hjp
        have hne : j ≠ jp := hjp.symm
        simp [hne]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    split_ifs <;> ring
  -- Scale Schur complement by (x - (n + 1)) * (x - 1) and apply Matrix.det_smul_one_add_smul_ones
  let α : K := (x - ((m * d : ℕ) : K)) * (x - ((n + 1 : ℕ) : K)) * (x - 1) -
    ((m * d : ℕ) : K) * (x - 1)
  let β : K := ((m * d ^ 2 : ℕ) : K)
  have hscale :
      ((x - ((n + 1 : ℕ) : K)) * (x - 1)) • (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) =
        α • (1 : Matrix (Fin k) (Fin k) K) + β • Matrix.of fun _ _ ↦ (1 : K) := by
    have hc₀ : ((x - ((n + 1 : ℕ) : K)) * (x - 1)) * c₀ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero hxn1 hx1)
    rw [hschur_prod]
    ext i j
    simp only [A₁₁, α, β, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, mul_one]
    calc
      ((x - ((n + 1 : ℕ) : K)) * (x - 1)) *
          ((x - ((m * d : ℕ) : K)) * (if i = j then 1 else 0) -
            c₀ * (((m * d : ℕ) : K) * (x - 1) * (if i = j then 1 else 0) -
              ((m * d ^ 2 : ℕ) : K)))
        = ((x - ((n + 1 : ℕ) : K)) * (x - 1)) * (x - ((m * d : ℕ) : K)) *
            (if i = j then 1 else 0) -
          (((x - ((n + 1 : ℕ) : K)) * (x - 1)) * c₀) *
            (((m * d : ℕ) : K) * (x - 1) * (if i = j then 1 else 0) -
              ((m * d ^ 2 : ℕ) : K)) := by ring
      _ = ((x - ((n + 1 : ℕ) : K)) * (x - 1)) * (x - ((m * d : ℕ) : K)) *
            (if i = j then 1 else 0) -
          1 * (((m * d : ℕ) : K) * (x - 1) * (if i = j then 1 else 0) -
            ((m * d ^ 2 : ℕ) : K)) := by rw [hc₀]
      _ = ((x - ((m * d : ℕ) : K)) * (x - ((n + 1 : ℕ) : K)) * (x - 1) -
            ((m * d : ℕ) : K) * (x - 1)) * (if i = j then 1 else 0) +
          ((m * d ^ 2 : ℕ) : K) := by
        split_ifs <;> ring
  have hS_det_scaled :
      (((x - ((n + 1 : ℕ) : K)) * (x - 1)) ^ k) * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det =
        α ^ (k - 1) * (α + (k : K) * β) := by
    have h1 := congrArg Matrix.det hscale
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_smul_one_add_smul_ones, Fintype.card_fin,
      nsmul_eq_mul] at h1
    exact h1
  have hα_fact :
      α = (x - 1) * (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K)) := by
    dsimp only [α]
    push_cast
    ring
  have hαβ_fact :
      α + (k : K) * β = x * (x - ((m * d + 1 : ℕ) : K)) * (x - ((n + 1 : ℕ) : K)) := by
    dsimp only [α, β]
    have hkdK : (k : K) * (d : K) = (n : K) := by exact_mod_cast hkd
    push_cast
    calc
      (x - (m : K) * (d : K)) * (x - ((n : K) + 1)) * (x - 1) - (m : K) * (d : K) * (x - 1) +
          (k : K) * ((m : K) * (d : K) ^ 2)
        = (x - (m : K) * (d : K)) * (x - ((n : K) + 1)) * (x - 1) - (m : K) * (d : K) * (x - 1) +
            (m : K) * (d : K) * ((k : K) * (d : K)) := by ring
      _ = (x - (m : K) * (d : K)) * (x - ((n : K) + 1)) * (x - 1) - (m : K) * (d : K) * (x - 1) +
            (m : K) * (d : K) * (n : K) := by rw [hkdK]
      _ = x * (x - ((m : K) * (d : K) + 1)) * (x - ((n : K) + 1)) := by ring
  -- Combine A₂₂.det and the scaled Schur determinant in K
  have hM_det : M.det = A₂₂.det * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det := by
    rw [hM_blocks]
    exact det_fromBlocks_of_isUnit₂₂ A₁₁ A₁₂ A₂₁ A₂₂ hA₂₂_unit
  have hdenom_ne : ((x - ((n + 1 : ℕ) : K)) * (x - 1)) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero hxn1 hx1)
  have hS_det :
      (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det =
        (((x - 1) * (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K))) ^ (k - 1) *
          (x * (x - ((m * d + 1 : ℕ) : K)) * (x - ((n + 1 : ℕ) : K)))) /
            (((x - ((n + 1 : ℕ) : K)) * (x - 1)) ^ k) := by
    refine eq_div_of_mul_eq hdenom_ne ?_
    rw [mul_comm, hS_det_scaled, ← hαβ_fact, ← hα_fact]
  -- Exponent arithmetic without ℕ-truncation
  have hkle : k ≤ m * (n - 1) + 1 := by
    have hk_le_n : k ≤ n := Nat.le_of_dvd hn hk
    have h1 : n - 1 ≤ m * (n - 1) := Nat.le_mul_of_pos_left (n - 1) hm
    omega
  have hexp_n1 : (n - 1) * m + 1 = (m * (n - 1) + 1 - k) + k := by
    rw [Nat.mul_comm (n - 1) m]
    exact (Nat.sub_add_cancel hkle).symm
  have hexp_1 : m + (k - 1) = (m - 1) + k := by omega
  rw [hLHS, hM_det, hA₂₂_det, hS_det]
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_natCast]
  change (((x - ((n + 1 : ℕ) : K)) ^ (n - 1) * (x - 1)) ^ m) *
      (((x - 1) * (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K))) ^ (k - 1) *
          (x * (x - ((m * d + 1 : ℕ) : K)) * (x - ((n + 1 : ℕ) : K))) /
        (((x - ((n + 1 : ℕ) : K)) * (x - 1)) ^ k)) =
    x * (x - 1) ^ (m - 1) * (x - ((n + 1 : ℕ) : K)) ^ (m * (n - 1) + 1 - k) *
      (x - ((m * d + 1 : ℕ) : K)) *
      (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K)) ^ (k - 1)
  rw [← mul_div_assoc, div_eq_iff hdenom_ne]
  rw [mul_pow, ← pow_mul, mul_pow, mul_pow]
  have hpow1 : (x - 1) ^ m * (x - 1) ^ (k - 1) = (x - 1) ^ (m - 1) * (x - 1) ^ k := by
    rw [← pow_add, ← pow_add, hexp_1]
  have hpow2 :
      (x - ((n + 1 : ℕ) : K)) ^ ((n - 1) * m) * (x - ((n + 1 : ℕ) : K)) =
        (x - ((n + 1 : ℕ) : K)) ^ (m * (n - 1) + 1 - k) * (x - ((n + 1 : ℕ) : K)) ^ k := by
    rw [← pow_succ, ← pow_add, hexp_n1]
  calc
    (x - ((n + 1 : ℕ) : K)) ^ ((n - 1) * m) * (x - 1) ^ m *
        ((x - 1) ^ (k - 1) *
            (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K)) ^ (k - 1) *
          (x * (x - ((m * d + 1 : ℕ) : K)) * (x - ((n + 1 : ℕ) : K))))
      = x * ((x - 1) ^ m * (x - 1) ^ (k - 1)) *
          ((x - ((n + 1 : ℕ) : K)) ^ ((n - 1) * m) * (x - ((n + 1 : ℕ) : K))) *
          (x - ((m * d + 1 : ℕ) : K)) *
          (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K)) ^ (k - 1) := by ring
    _ = x * ((x - 1) ^ (m - 1) * (x - 1) ^ k) *
          ((x - ((n + 1 : ℕ) : K)) ^ (m * (n - 1) + 1 - k) * (x - ((n + 1 : ℕ) : K)) ^ k) *
          (x - ((m * d + 1 : ℕ) : K)) *
          (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K)) ^ (k - 1) := by
        rw [hpow1, hpow2]
    _ = x * (x - 1) ^ (m - 1) * (x - ((n + 1 : ℕ) : K)) ^ (m * (n - 1) + 1 - k) *
          (x - ((m * d + 1 : ℕ) : K)) *
          (x ^ 2 - ((m * d + n + 1 : ℕ) : K) * x + ((m * d * n : ℕ) : K)) ^ (k - 1) *
          ((x - ((n + 1 : ℕ) : K)) ^ k * (x - 1) ^ k) := by ring

private lemma lapMatrix_map_intCast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (G.lapMatrix ℤ).map (Int.castRingHom R) = G.lapMatrix R := by
  ext i j
  simp only [Matrix.map_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply, map_sub]
  split_ifs <;> simp

/-- **Laplacian characteristic polynomial of $\mathcal{C}(n, k, m)$** over any commutative ring
`R`: for $n, m > 0$ and $k \mid n$ with $d = n / k$,
$$\mu(L(\mathcal{C}(n, k, m)), x) =
  x (x - 1)^{m - 1} (x - (n + 1))^{m(n - 1) + 1 - k} (x - (m d + 1))
  (x^2 - (m d + n + 1) x + m d n)^{k - 1}.$$ -/
theorem charpoly_lapMatrix_cGenGraph {n k m : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : k ∣ n)
    (R : Type*) [CommRing R] :
    let d := n / k
    ((cGenGraph n k m).lapMatrix R).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (m - 1) *
        (Polynomial.X - ((n + 1 : ℕ) : R[X])) ^ (m * (n - 1) + 1 - k) *
        (Polynomial.X - ((m * d + 1 : ℕ) : R[X])) *
        (Polynomial.X ^ 2 - ((m * d + n + 1 : ℕ) : R[X]) * Polynomial.X +
          ((m * d * n : ℕ) : R[X])) ^ (k - 1) := by
  intro d
  have hZ :
      ((cGenGraph n k m).lapMatrix ℤ).charpoly =
        Polynomial.X * (Polynomial.X - 1) ^ (m - 1) *
          (Polynomial.X - ((n + 1 : ℕ) : ℤ[X])) ^ (m * (n - 1) + 1 - k) *
          (Polynomial.X - ((m * d + 1 : ℕ) : ℤ[X])) *
          (Polynomial.X ^ 2 - ((m * d + n + 1 : ℕ) : ℤ[X]) * Polynomial.X +
            ((m * d * n : ℕ) : ℤ[X])) ^ (k - 1) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hrat := charpoly_lapMatrix_cGenGraph_rat (m := m) hn hm hk
    dsimp only at hrat
    rw [← charpoly_map_eq, lapMatrix_map_intCast, hrat]
    dsimp [d]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add]
  rw [← lapMatrix_map_intCast (cGenGraph n k m) R, charpoly_map_eq, hZ]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add]

private lemma cGraph_degree_eq_cGenGraph {n m : ℕ} (hn : 0 < n) (v : Fin n ⊕ (Fin m × Fin n)) :
    (cGraph n m).degree v = (cGenGraph n n m).degree v := by
  have heq := (cGenGraph_self_eq_cGraph hn m).symm
  suffices hnf : (cGraph n m).neighborFinset v = (cGenGraph n n m).neighborFinset v by
    rw [SimpleGraph.degree, SimpleGraph.degree, hnf]
  ext w
  simp only [SimpleGraph.mem_neighborFinset, heq]

/-- **Laplacian characteristic polynomial of $\mathcal{C}(n, m)$** over any commutative ring `R`:
for $n, m > 0$,
$$\mu(L(\mathcal{C}(n, m)), x) =
  x (x - 1)^{m - 1} (x - (n + 1))^{(m - 1)(n - 1)} (x - (m + 1))
  (x^2 - (m + n + 1) x + m n)^{n - 1}.$$ -/
theorem charpoly_lapMatrix_cGraph {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (R : Type*) [CommRing R] :
    ((cGraph n m).lapMatrix R).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (m - 1) *
        (Polynomial.X - ((n + 1 : ℕ) : R[X])) ^ ((m - 1) * (n - 1)) *
        (Polynomial.X - ((m + 1 : ℕ) : R[X])) *
        (Polynomial.X ^ 2 - ((m + n + 1 : ℕ) : R[X]) * Polynomial.X +
          ((m * n : ℕ) : R[X])) ^ (n - 1) := by
  have hmat : (cGraph n m).lapMatrix R = (cGenGraph n n m).lapMatrix R := by
    have heq := (cGenGraph_self_eq_cGraph hn m).symm
    ext i j
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.sub_apply, Matrix.diagonal_apply]
    congr 1
    · by_cases h : i = j
      · subst h
        simp [cGraph_degree_eq_cGenGraph hn i]
      · simp [h]
    · by_cases h1 : (cGraph n m).Adj i j
      · have h2 : (cGenGraph n n m).Adj i j := heq ▸ h1
        simp [h1, h2]
      · have h2 : ¬ (cGenGraph n n m).Adj i j := fun hc ↦ h1 (heq.symm ▸ hc)
        simp [h1, h2]
  have hcp := charpoly_lapMatrix_cGenGraph (k := n) hn hm dvd_rfl R
  dsimp only at hcp
  have hexp : m * (n - 1) + 1 - n = (m - 1) * (n - 1) := by
    have h1 : m * (n - 1) = (m - 1) * (n - 1) + (n - 1) := by
      have hm1 : m = m - 1 + 1 := (Nat.sub_add_cancel hm).symm
      calc
        m * (n - 1) = (m - 1 + 1) * (n - 1) := by rw [← hm1]
        _ = (m - 1) * (n - 1) + 1 * (n - 1) := Nat.add_mul (m - 1) 1 (n - 1)
        _ = (m - 1) * (n - 1) + (n - 1) := by rw [one_mul]
    omega
  rw [hmat, hcp, Nat.div_self hn, mul_one, hexp]

/-- Isomorphism-invariant Laplacian characteristic polynomial over $\mathbb{R}$ for any
$k$-symmetric join $\overline{K}_k \vee_k m K_n$ regardless of the chosen automorphisms $\varphi_r$
and bases $B_r$. -/
theorem charpoly_lapMatrix_kSymmJoinComplete {n k m : ℕ} [NeZero k] (hn : 0 < n) (hm : 0 < m)
    (hk : k ∣ n)
    (φ : Fin m → (completeGraph (Fin n) ≃g completeGraph (Fin n)))
    (hφ : ∀ r, IsKSymmetricAut (completeGraph (Fin n)) k (φ r))
    (B : Fin m → Set (Fin n))
    (hB : ∀ r, IsSymmBase (completeGraph (Fin n)) k (φ r) (B r))
    [DecidableRel (kSymmJoin k (⊥ : SimpleGraph (Fin k)) (botFinRot k) {0}
      (SimpleGraph.sigmaGraph fun _ : Fin m ↦ completeGraph (Fin n))
      (sigmaAut (fun _ : Fin m ↦ completeGraph (Fin n)) φ)
      {x | x.2 ∈ B x.1}).Adj] :
    let d := n / k
    ((kSymmJoin k (⊥ : SimpleGraph (Fin k)) (botFinRot k) {0}
      (SimpleGraph.sigmaGraph fun _ : Fin m ↦ completeGraph (Fin n))
      (sigmaAut (fun _ : Fin m ↦ completeGraph (Fin n)) φ)
      {x | x.2 ∈ B x.1}).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (m - 1) *
        (Polynomial.X - ((n + 1 : ℕ) : ℝ[X])) ^ (m * (n - 1) + 1 - k) *
        (Polynomial.X - ((m * d + 1 : ℕ) : ℝ[X])) *
        (Polynomial.X ^ 2 - ((m * d + n + 1 : ℕ) : ℝ[X]) * Polynomial.X +
          ((m * d * n : ℕ) : ℝ[X])) ^ (k - 1) := by
  intro d
  let e := kSymmJoinCompleteIsoCGenGraph hn hk φ hφ B hB
  rw [e.charpoly_lapMatrix_eq, charpoly_lapMatrix_cGenGraph hn hm hk ℝ]

end LaplacianCharpoly

/-! ### 4. Laplacian Integrality, Vieta Family, Corollaries, and Counterexamples -/

section LaplacianIntegrality

/-- Every polynomial of the form $x^2 - (a + b + 1) x + a b$ ($a, b \in \mathbb{N}$) has two real
roots since its discriminant $(a + b + 1)^2 - 4 a b = (a - b)^2 + 2(a + b) + 1$ is strictly
positive. -/
theorem exists_real_root_cGraph_quad (a b : ℕ) :
    ∃ μ : ℝ, μ ^ 2 - ((a + b + 1 : ℕ) : ℝ) * μ + ((a * b : ℕ) : ℝ) = 0 := by
  let D : ℝ := ((a + b + 1 : ℕ) : ℝ) ^ 2 - 4 * ((a * b : ℕ) : ℝ)
  have hD : 0 ≤ D := by
    dsimp only [D]
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
  refine ⟨(((a + b + 1 : ℕ) : ℝ) + Real.sqrt D) / 2, ?_⟩
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  dsimp only [D] at hsq
  nlinarith

/-- Quadratic-root characterization of Laplacian integrality for $\mathcal{C}(n, k, m)$: for
$n, m > 0$ and $k \mid n$, $\mathcal{C}(n, k, m)$ is Laplacian integral iff either $k = 1$ or every
real root of $x^2 - (m d + n + 1) x + m d n$ is an integer (where $d = n / k$). -/
theorem isLaplacianIntegral_cGenGraph_iff {n k m : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : k ∣ n) :
    (cGenGraph n k m).IsLaplacianIntegral ↔
      k = 1 ∨ ∀ μ : ℝ,
        μ ^ 2 - ((m * (n / k) + n + 1 : ℕ) : ℝ) * μ + ((m * (n / k) * n : ℕ) : ℝ) = 0 →
          ∃ z : ℤ, (z : ℝ) = μ := by
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk hn
  rw [SimpleGraph.isLaplacianIntegral_iff_isRoot, charpoly_lapMatrix_cGenGraph hn hm hk ℝ]
  constructor
  · intro hint
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · right
      intro μ hμ
      apply hint μ
      rw [Polynomial.IsRoot.def]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast]
      have hkpred : k - 1 ≠ 0 := by omega
      rw [hμ, zero_pow hkpred, mul_zero]
  · intro h μ hroot
    rw [Polynomial.IsRoot.def] at hroot
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast, mul_eq_zero] at hroot
    rcases hroot with ((((rfl | h1) | h2) | h3) | h4)
    · exact ⟨0, by simp⟩
    · rw [pow_eq_zero_iff'] at h1
      exact ⟨1, by norm_num; exact (sub_eq_zero.mp h1.1).symm⟩
    · rw [pow_eq_zero_iff'] at h2
      exact ⟨((n + 1 : ℕ) : ℤ), by rw [Int.cast_natCast]; exact (sub_eq_zero.mp h2.1).symm⟩
    · exact ⟨((m * (n / k) + 1 : ℕ) : ℤ), by rw [Int.cast_natCast]; exact (sub_eq_zero.mp h3).symm⟩
    · rcases h with rfl | hquad
      · simp at h4
      · rw [pow_eq_zero_iff'] at h4
        exact hquad μ h4.1

/-- Quadratic-root characterization of Laplacian integrality for $\mathcal{C}(n, m)$
($n, m > 0$). -/
theorem isLaplacianIntegral_cGraph_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (cGraph n m).IsLaplacianIntegral ↔
      n = 1 ∨ ∀ μ : ℝ,
        μ ^ 2 - ((m + n + 1 : ℕ) : ℝ) * μ + ((m * n : ℕ) : ℝ) = 0 →
          ∃ z : ℤ, (z : ℝ) = μ := by
  have hiso : cGraph n m ≃g cGenGraph n n m :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro x y
        rw [cGenGraph_self_eq_cGraph hn m]
        rfl }
  rw [SimpleGraph.Iso.isLaplacianIntegral_iff hiso,
    isLaplacianIntegral_cGenGraph_iff hn hm dvd_rfl, Nat.div_self hn, mul_one]

/-- Repaired symmetry of Laplacian integrality for $\mathcal{C}(n, m)$: if $n, m > 0$ and either
$n \ge 2$ or $m = 1$, then Laplacian integrality of $\mathcal{C}(n, m)$ implies Laplacian
integrality of $\mathcal{C}(m, n)$. -/
theorem isLaplacianIntegral_cGraph_swap {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hguard : 2 ≤ n ∨ m = 1) (h : (cGraph n m).IsLaplacianIntegral) :
    (cGraph m n).IsLaplacianIntegral := by
  rw [isLaplacianIntegral_cGraph_iff hn hm] at h
  rw [isLaplacianIntegral_cGraph_iff hm hn]
  rcases hguard with hn2 | rfl
  · right
    rcases h with rfl | hquad
    · omega
    · intro μ hμ
      apply hquad μ
      have h1 : n + m + 1 = m + n + 1 := by omega
      have h2 : n * m = m * n := Nat.mul_comm n m
      rwa [h1, h2] at hμ
  · exact Or.inl rfl

/-- Specialization of `isLaplacianIntegral_cGraph_swap` for $n \ge 2$ and $m > 0$. -/
theorem isLaplacianIntegral_cGraph_swap_of_two_le {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (h : (cGraph n m).IsLaplacianIntegral) :
    (cGraph m n).IsLaplacianIntegral :=
  isLaplacianIntegral_cGraph_swap (by omega) hm (Or.inl hn) h

/-- Counterexample at $n = 1, m = 2$ showing the boundary guard $n \ge 2 \vee m = 1$ is sharp:
$\mathcal{C}(1, 2)$ is Laplacian integral (a cograph $P_3$), whereas $\mathcal{C}(2, 1)$ has
non-integer Laplacian eigenvalue $2 - \sqrt{2}$. -/
theorem coro_5_2_a_counterexample :
    (cGraph 1 2).IsLaplacianIntegral ∧ ¬ (cGraph 2 1).IsLaplacianIntegral := by
  refine ⟨(isCograph_cGraph_one 2).isLaplacianIntegral, ?_⟩
  rw [isLaplacianIntegral_cGraph_iff (by omega) (by omega)]
  rintro (h | hquad)
  · omega
  · have hroot : (2 - Real.sqrt 2) ^ 2 - ((1 + 2 + 1 : ℕ) : ℝ) * (2 - Real.sqrt 2) +
        ((1 * 2 : ℕ) : ℝ) = 0 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      push_cast
      nlinarith
    obtain ⟨z, hz⟩ := hquad (2 - Real.sqrt 2) hroot
    have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hlt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hz_pos : (0 : ℤ) < z := by
      exact_mod_cast (show (0 : ℝ) < (z : ℝ) by linarith)
    have hz_lt1 : z < (1 : ℤ) := by
      exact_mod_cast (show (z : ℝ) < (1 : ℝ) by linarith)
    omega

/-- Vieta Diophantine equation for roots $k r$ and $l s$ of $x^2 - (m + n + 1) x + m n$ with
$n = k l$ and $m = r s$: among positive integers $k, l, r, s$, $k r + l s = r s + k l + 1$ holds
iff either $(s = k + 1 \wedge r + 1 = l \wedge 2 \le l)$ or the dual solution
$(k = s + 1 \wedge l + 1 = r \wedge 2 \le r)$, both giving the same unordered pair
$\{n, m\} = \{a b, (a + 1)(b - 1)\}$. -/
theorem vieta_rskl_eq {k l r s : ℕ} (hk : 0 < k) (hl : 0 < l) (hr : 0 < r) (hs : 0 < s) :
    k * r + l * s = r * s + k * l + 1 ↔
      (s = k + 1 ∧ r + 1 = l ∧ 2 ≤ l) ∨ (k = s + 1 ∧ l + 1 = r ∧ 2 ≤ r) := by
  constructor
  · intro heq
    have hfact : ((s : ℤ) - (k : ℤ)) * ((l : ℤ) - (r : ℤ)) = 1 := by
      have hz : (k : ℤ) * r + l * s = r * s + k * l + 1 := by exact_mod_cast heq
      linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfact with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩) <;> ring

/-- Ordered branch $k < s$ of `vieta_rskl_eq`: when $k < s$, $k r + l s = r s + k l + 1$ holds iff
$s = k + 1$, $r + 1 = l$, and $2 \le l$. -/
theorem vieta_rskl_eq_of_lt {k l r s : ℕ} (hk : 0 < k) (hl : 0 < l) (hr : 0 < r) (hks : k < s) :
    k * r + l * s = r * s + k * l + 1 ↔ s = k + 1 ∧ r + 1 = l ∧ 2 ≤ l := by
  rw [vieta_rskl_eq hk hl hr (by omega)]
  exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩

/-- Infinite two-parameter family of Laplacian integral graphs: for all $k > 0$ and $l \ge 2$,
$\mathcal{C}(k l, (k + 1)(l - 1))$ is Laplacian integral, with quadratic factor splitting as
$(x - k(l - 1))(x - l(k + 1))$. -/
theorem isLaplacianIntegral_cGraph_mul_succ_pred {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hl1 : l ≠ 1) :
    (cGraph (k * l) ((k + 1) * (l - 1))).IsLaplacianIntegral := by
  have hl2 : 2 ≤ l := by omega
  have hn : 0 < k * l := Nat.mul_pos hk hl
  have hm : 0 < (k + 1) * (l - 1) := Nat.mul_pos (Nat.succ_pos k) (by omega)
  rw [isLaplacianIntegral_cGraph_iff hn hm]
  right
  intro μ hμ
  have hfact :
      (μ - ((k * (l - 1) : ℕ) : ℝ)) * (μ - ((l * (k + 1) : ℕ) : ℝ)) = 0 := by
    have hsum :
        ((k + 1) * (l - 1) + k * l + 1 : ℕ) = k * (l - 1) + l * (k + 1) := by
      rcases Nat.exists_eq_add_of_le hl2 with ⟨t, rfl⟩
      have ht : 2 + t - 1 = t + 1 := by omega
      rw [ht]
      ring
    have hprod :
        ((k + 1) * (l - 1) * (k * l) : ℕ) = (k * (l - 1)) * (l * (k + 1)) := by ring
    rw [hsum, hprod] at hμ
    push_cast at hμ ⊢
    linarith
  rcases mul_eq_zero.mp hfact with h1 | h2
  · exact ⟨((k * (l - 1) : ℕ) : ℤ), by rw [Int.cast_natCast]; exact (sub_eq_zero.mp h1).symm⟩
  · exact ⟨((l * (k + 1) : ℕ) : ℤ), by rw [Int.cast_natCast]; exact (sub_eq_zero.mp h2).symm⟩

/-- For every $n > 0$, $\mathcal{C}(n, n)$ is $n$-regular. -/
theorem isRegularOfDegree_cGraph_self {n : ℕ} (hn : 0 < n) :
    (cGraph n n).IsRegularOfDegree n := by
  intro v
  rw [cGraph_degree_eq_cGenGraph hn v]
  rcases v with j | x
  · simpa [Nat.div_self hn] using cGenGraph_degree_inl (m := n) dvd_rfl j
  · exact cGenGraph_degree_inr (m := n) hn dvd_rfl x

/-- Regular infinite family of Laplacian integral graphs: for every $k > 0$,
$\mathcal{C}(k^2 + k, k^2 + k)$ is both $(k^2 + k)$-regular and Laplacian integral. -/
theorem isRegular_and_laplacianIntegral_cGraph_sq_add {k : ℕ} (hk : 0 < k) :
    (cGraph (k ^ 2 + k) (k ^ 2 + k)).IsRegularOfDegree (k ^ 2 + k) ∧
      (cGraph (k ^ 2 + k) (k ^ 2 + k)).IsLaplacianIntegral := by
  have hpos : 0 < k ^ 2 + k := by nlinarith
  refine ⟨isRegularOfDegree_cGraph_self hpos, ?_⟩
  have h1 : k * (k + 1) = k ^ 2 + k := by ring
  have h2 : (k + 1) * (k + 1 - 1) = k ^ 2 + k := by
    simp only [Nat.add_sub_cancel]
    ring
  have h := isLaplacianIntegral_cGraph_mul_succ_pred hk (Nat.succ_pos k) (by omega)
  rwa [h1, h2] at h

/-- **Divisor-reduction preservation of Laplacian integrality**: for $n, m > 0$ and any common
divisor $d \mid n, d \mid m$, if $\mathcal{C}(n, n, m)$ is Laplacian integral, then
$\mathcal{C}(n, n / d, m / d)$ is Laplacian integral. -/
theorem isLaplacianIntegral_cGenGraph_div {n m d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdn : d ∣ n) (hdm : d ∣ m)
    (h : (cGenGraph n n m).IsLaplacianIntegral) :
    (cGenGraph n (n / d) (m / d)).IsLaplacianIntegral := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hdpos
  have hnd_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hdn
  have hdiv_self : n / (n / d) = d := Nat.div_div_self hdn hn.ne'
  have hmd_mul : m / d * (n / (n / d)) = m := by
    rw [hdiv_self, Nat.div_mul_cancel hdm]
  rw [isLaplacianIntegral_cGenGraph_iff hn hm dvd_rfl, Nat.div_self hn, mul_one] at h
  rw [isLaplacianIntegral_cGenGraph_iff hn hmd_pos hnd_dvd, hmd_mul]
  rcases h with rfl | hquad
  · left
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one hdn
    simp [hd1]
  · exact Or.inr hquad

/-- **Repaired divisor-lift preservation of Laplacian integrality**: for $n, m > 0$, $k \mid n$,
and $k \ge 2 \vee n = 1$, if $\mathcal{C}(n, k, m)$ is Laplacian integral, then
$\mathcal{C}(n, n, m (n / k))$ is Laplacian integral. -/
theorem isLaplacianIntegral_cGenGraph_mul_div {n k m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hk : k ∣ n) (hguard : 2 ≤ k ∨ n = 1)
    (h : (cGenGraph n k m).IsLaplacianIntegral) :
    (cGenGraph n n (m * (n / k))).IsLaplacianIntegral := by
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk hn
  have hdpos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hk) hkpos
  have hmd_pos : 0 < m * (n / k) := Nat.mul_pos hm hdpos
  rw [isLaplacianIntegral_cGenGraph_iff hn hm hk] at h
  rw [isLaplacianIntegral_cGenGraph_iff hn hmd_pos dvd_rfl, Nat.div_self hn, mul_one]
  rcases hguard with hk2 | rfl
  · rcases h with rfl | hquad
    · omega
    · exact Or.inr hquad
  · exact Or.inl rfl

/-- Specialization of `isLaplacianIntegral_cGenGraph_mul_div` for $k \ge 2$. -/
theorem isLaplacianIntegral_cGenGraph_mul_div_of_two_le {n k m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hk : k ∣ n) (hk2 : 2 ≤ k)
    (h : (cGenGraph n k m).IsLaplacianIntegral) :
    (cGenGraph n n (m * (n / k))).IsLaplacianIntegral :=
  isLaplacianIntegral_cGenGraph_mul_div hn hm hk (Or.inl hk2) h

/-- Counterexample at $n = 2, k = 1, m = 2$ showing the boundary guard $k \ge 2 \vee n = 1$ in
`isLaplacianIntegral_cGenGraph_mul_div` is sharp: $\mathcal{C}(2, 1, 2)$ is Laplacian integral
(with characteristic polynomial $x(x - 1)(x - 3)^2(x - 5)$), whereas $\mathcal{C}(2, 2, 4)$ has
non-integer Laplacian eigenvalue $(7 - \sqrt{17}) / 2 \in (1, 2)$. -/
theorem coro_5_5_counterexample :
    (2 : ℕ) % 1 = 0 ∧ (cGenGraph 2 1 2).IsLaplacianIntegral ∧
      ¬ (cGenGraph 2 2 4).IsLaplacianIntegral := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [isLaplacianIntegral_cGenGraph_iff (by omega) (by omega) (one_dvd 2)]
    exact Or.inl rfl
  · rw [isLaplacianIntegral_cGenGraph_iff (by omega) (by omega) dvd_rfl]
    rintro (h | hquad)
    · omega
    · have hroot :
          ((7 - Real.sqrt 17) / 2) ^ 2 -
            ((4 * (2 / 2) + 2 + 1 : ℕ) : ℝ) * ((7 - Real.sqrt 17) / 2) +
            ((4 * (2 / 2) * 2 : ℕ) : ℝ) = 0 := by
        have hs17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
        norm_num
        nlinarith
      obtain ⟨z, hz⟩ := hquad ((7 - Real.sqrt 17) / 2) hroot
      have hgt4 : (4 : ℝ) < Real.sqrt 17 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hlt5 : Real.sqrt 17 < 5 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hz_gt1 : (1 : ℤ) < z := by
        exact_mod_cast (show (1 : ℝ) < (z : ℝ) by linarith)
      have hz_lt2 : z < (2 : ℤ) := by
        exact_mod_cast (show (z : ℝ) < (2 : ℝ) by linarith)
      omega

/-- **Infinitely many pairs $(n, m)$ yielding Laplacian integral $\mathcal{C}(n, m)$**. -/
theorem infinite_laplacianIntegral_cGraph_pairs :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (cGraph p.1 p.2).IsLaplacianIntegral}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ((k + 1) ^ 2 + (k + 1), (k + 1) ^ 2 + (k + 1))) ?_ ?_
  · intro a b h
    have h1 : (a + 1) ^ 2 + (a + 1) = (b + 1) ^ 2 + (b + 1) := congrArg Prod.fst h
    nlinarith
  · intro k
    refine ⟨by positivity, by positivity,
      (isRegular_and_laplacianIntegral_cGraph_sq_add (Nat.succ_pos k)).2⟩

/-- **Infinitely many non-cograph Laplacian integral graphs $\mathcal{C}(n, m)$** with $n \ge 2$
and $m \ge 1$. -/
theorem infinite_nonCograph_laplacianIntegral_cGraph_pairs :
    {p : ℕ × ℕ | 2 ≤ p.1 ∧ 0 < p.2 ∧ ¬ (cGraph p.1 p.2).IsCograph ∧
      (cGraph p.1 p.2).IsLaplacianIntegral}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ((k + 1) ^ 2 + (k + 1), (k + 1) ^ 2 + (k + 1))) ?_ ?_
  · intro a b h
    have h1 : (a + 1) ^ 2 + (a + 1) = (b + 1) ^ 2 + (b + 1) := congrArg Prod.fst h
    nlinarith
  · intro k
    have h2 : 2 ≤ (k + 1) ^ 2 + (k + 1) := by nlinarith
    have hpos : 0 < (k + 1) ^ 2 + (k + 1) := by omega
    exact ⟨h2, hpos, not_isCograph_cGraph h2 hpos,
      (isRegular_and_laplacianIntegral_cGraph_sq_add (Nat.succ_pos k)).2⟩

end LaplacianIntegrality

end Papers.arxiv_2211_11164
