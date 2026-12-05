module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurOstrowskiExt
public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Papers.arxiv_2210_07754.DerivativeCalculus

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur Convexity of $f_{q,L,\ell}$, Monotonicity, and Convexity of $g_{q,L,\ell}$

Formalizes the Schur–Ostrowski criterion on $\mathbb{R}^d$ and $\Delta([q])$, Schur convexity of
$f_{q,L,\ell}$ and $f_{q,L}$, monotonicity and global minimization of $g_{q,L,\ell}$ and
$p_*(q,\ell,L,w)$, convexity of $g_{q,L}$ on $[0, (q - 1)/q]$, counterexamples to global and
threshold convexity of $g_{q,L,\ell}$ for $\ell \ge 2$, conditional convexity when
$G_\ell(\mathbf{a}) \ge 0$, and the unconditional lower convex envelope `gPolyLowerEnv`
(preserving monotonicity, minimum at $(q - \ell)/q$, and $\mathrm{lip}(g_{q,L,\ell})$-Lipschitz
continuity) under standard Lean axioms for `arXiv:2210.07754`.

## Source correspondence (`list-dec-qary-and-list-rec.tex`)

* `\label{thm:schur-criterion}`: `schurOstrowski_iff`, `schurOstrowski_iff_of_isPermInvariant`,
  `schurOstrowski_stdSimplex_iff`.
* `\label{thm:schur-convex-fql}`, `\label{thm:schur-convex-fqll}`: `isSchurConvexOn_fPoly_nonneg`,
  `isSchurConvexOn_fPoly`, `isSchurConvexOn_fQL`, `gPoly_colWeight_le_fPoly`,
  `gQL_one_sub_last_le_fQL`.
* `\label{prop:mono-gqL}`, `sec-list-rec-ub.tex:167-170`:
  `majorizedBy_twoBlockDist_of_le_threshold`, `majorizedBy_twoBlockDist_of_threshold_le`,
  `antitoneOn_gPoly`, `monotoneOn_gPoly`, `antitoneOn_gQL`, `monotoneOn_gQL`,
  `gPoly_threshold_le`, `monotoneOn_thresholdFun`, `antitoneOn_thresholdFun`,
  `thresholdFun_le_thresholdVal`.
* `\label{thm:convex-gql}`: `gEllCoeff_listDec_lower_bound`,
  `convexOn_gQL`.
* `\label{thm:convex-gqll}`: `not_convexOn_gPoly_tern3`,
  `not_convexOn_Icc_threshold_gPoly_7_4_3`, `convexOn_gPoly_of_gEllCoeff_nonneg`,
  `convexOn_gPoly_4_3_2`, `gPolyLowerEnv`, `convexOn_gPolyLowerEnv`, `gPolyLowerEnv_le_gPoly`,
  `isConvexEnvelopeOn_gPolyLowerEnv`, `gPoly_threshold_le_gPolyLowerEnv`,
  `gPolyLowerEnv_threshold_eq`, `antitoneOn_gPolyLowerEnv`, `monotoneOn_gPolyLowerEnv`,
  `abs_gPolyLowerEnv_sub_le_lipConstG`, `gPolyLowerEnv_one_eq_gPoly_of_le_threshold`,
  `gPolyLowerEnv_one_eq_gQL_of_le_threshold`, `thresholdUpperFun`, `concaveOn_thresholdUpperFun`,
  `thresholdFun_le_thresholdUpperFun`, `thresholdUpperVal_eq`, `thresholdUpperFun_le_thresholdVal`,
  `monotoneOn_thresholdUpperFun`, `antitoneOn_thresholdUpperFun`,
  `thresholdUpperFun_one_eq_thresholdFun`.

## Formalization Notes

1. In `\label{thm:convex-gqll}` (`list-dec-qary-and-list-rec.tex:696-703`,
   `\label{sec:proof-convex-gqll}` L1264-1321), $g_{q,L,\ell}$ is claimed convex on $[0, 1]$ for
   $2 \le \ell \le q - 1$, $L \ge 2$ via $G_\ell(\mathbf{a}) \ge 0$. Both global convexity and
   convexity on $[0, (q - \ell)/q]$ fail (`not_convexOn_gPoly_tern3`,
   `not_convexOn_Icc_threshold_gPoly_7_4_3`); `convexOn_gPoly_of_gEllCoeff_nonneg` (witnessed
   non-vacuous by `convexOn_gPoly_4_3_2`) and `gPolyLowerEnv` provide the conditional theorem and
   unconditional lower convex envelope.
2. At `list-dec-qary-and-list-rec.tex:989`, $w \in [0, (q-1)/q]$ is written as
   $(q - 1)\frac{1 - w}{w} \le 1$; the true bound is $1 \le (q - 1)\frac{1 - w}{w}$, used in
   `convexOn_gQL`.
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Real Set TauCeti
open scoped ContDiff

/-! ### 1. Schur–Ostrowski Criterion -/

section SchurOstrowskiCriterion

/-- **Schur–Ostrowski criterion on $\mathbb{R}^d$**. -/
theorem schurOstrowski_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) :
    IsSchurConvex f ↔
      IsPermInvariant f ∧
        ∀ (x : Fin d → ℝ) (i j : Fin d),
          0 ≤ (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) :=
  Convex.isSchurConvex_iff_schurOstrowski hf

/-- Symmetric-function form of the global Schur–Ostrowski criterion. -/
theorem schurOstrowski_iff_of_isPermInvariant {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hperm : IsPermInvariant f) (hf : Differentiable ℝ f) :
    IsSchurConvex f ↔
      ∀ (x : Fin d → ℝ) (i j : Fin d),
        0 ≤ (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) := by
  rw [schurOstrowski_iff hf]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hperm, h⟩⟩

/-- **Schur–Ostrowski criterion on the standard simplex**. -/
theorem schurOstrowski_stdSimplex_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ x ∈ stdSimplexSet (Fin d), DifferentiableAt ℝ f x) :
    IsSchurConvexOn (stdSimplexSet (Fin d)) f ↔
      IsPermInvariantOn (stdSimplexSet (Fin d)) f ∧
        ∀ x ∈ stdSimplexSet (Fin d), ∀ i j : Fin d,
          0 ≤ (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) := by
  rw [stdSimplexSet_def] at hf ⊢
  exact Convex.isSchurConvexOn_iff_schurOstrowski
    (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin d))
    (Convex.isSymmetricSet_stdSimplex d) hf

end SchurOstrowskiCriterion

/-! ### 2. Schur Convexity of $f_{q, L, \ell}$ and $f_{q, L}$ -/

section SchurConvexityF

private lemma topSum_add_single_le {q : ℕ} (ℓ : ℕ) (a : Fin q → ℕ) {j k : Fin q}
    (hajk : a j ≤ a k) :
    topSum ℓ (a + (Pi.single j 1 : Fin q → ℕ)) ≤ topSum ℓ (a + (Pi.single k 1 : Fin q → ℕ)) := by
  classical
  rcases eq_or_ne j k with rfl | hjk
  · exact le_rfl
  by_cases hℓq : ℓ ≤ q
  · obtain ⟨S, hScard, hSsum⟩ :=
      exists_card_eq_sum_eq_topSum hℓq (a + (Pi.single j 1 : Fin q → ℕ))
    rw [← hSsum]
    by_cases hjS : j ∈ S
    · by_cases hkS : k ∈ S
      · refine le_trans (le_of_eq ?_) (sum_le_topSum hScard (a + (Pi.single k 1 : Fin q → ℕ)))
        have hsum_single : ∀ {u : Fin q}, u ∈ S →
            ∑ i ∈ S, (Pi.single u 1 : Fin q → ℕ) i = 1 := fun {u} hu ↦ by
          rw [Finset.sum_eq_single u (fun i _ hi ↦ Pi.single_eq_of_ne hi 1)
            (fun h ↦ False.elim (h hu)), Pi.single_eq_same]
        simp only [Pi.add_apply, Finset.sum_add_distrib, hsum_single hjS, hsum_single hkS]
      · let S' : Finset (Fin q) := insert k (S.erase j)
        have hk_not : k ∉ S.erase j := fun h ↦ hkS (Finset.erase_subset j S h)
        have hS'card : S'.card = ℓ := by
          rw [Finset.card_insert_of_notMem hk_not, Finset.card_erase_of_mem hjS]
          have hj1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hjS⟩; omega
        refine le_trans ?_ (sum_le_topSum hS'card (a + (Pi.single k 1 : Fin q → ℕ)))
        have her1 : ∑ i ∈ S.erase j, (a + (Pi.single j 1 : Fin q → ℕ)) i =
            ∑ i ∈ S.erase j, a i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
        have hsum1 : ∑ i ∈ S, (a + (Pi.single j 1 : Fin q → ℕ)) i =
            (∑ i ∈ S.erase j, a i) + a j + 1 := by
          rw [← Finset.add_sum_erase S (fun i ↦ (a + (Pi.single j 1 : Fin q → ℕ)) i) hjS, her1]
          simp; omega
        have her2 : ∑ i ∈ S.erase j, (a + (Pi.single k 1 : Fin q → ℕ)) i =
            ∑ i ∈ S.erase j, a i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hik : i ≠ k := fun h ↦ hk_not (h ▸ hi); simp [hik]
        have hsum2 : ∑ i ∈ S', (a + (Pi.single k 1 : Fin q → ℕ)) i =
            (∑ i ∈ S.erase j, a i) + a k + 1 := by
          rw [Finset.sum_insert hk_not, her2]; simp; omega
        omega
    · refine le_trans ?_ (sum_le_topSum hScard (a + (Pi.single k 1 : Fin q → ℕ)))
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hjS (h ▸ hi)
      simp only [Pi.add_apply, Pi.single_apply, hij, ↓reduceIte, add_zero]; omega
  · have hemp : (Finset.univ : Finset (Fin q)).powersetCard ℓ = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    simp [topSum_def, hemp]

private lemma prod_pow_swap_diff_nonneg {q : ℕ} {P : Fin q → ℝ} (hP : ∀ i, 0 ≤ P i)
    {j k : Fin q} (hjk : j ≠ k) (hPjk : P j ≤ P k) {a : Fin q → ℕ} (hajk : a j ≤ a k) :
    0 ≤ (∏ i : Fin q, P i ^ a i) - ∏ i : Fin q, P i ^ (a ∘ Equiv.swap k j) i := by
  let rest : Finset (Fin q) := (Finset.univ.erase k).erase j
  have hj_rest : j ∉ rest := Finset.notMem_erase j (Finset.univ.erase k)
  have hk_rest : k ∉ rest := fun h ↦
    Finset.notMem_erase k Finset.univ (Finset.erase_subset j (Finset.univ.erase k) h)
  have hfac : ∀ b : Fin q → ℕ,
      ∏ i : Fin q, P i ^ b i = P k ^ b k * P j ^ b j * ∏ i ∈ rest, P i ^ b i := fun b ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ P i ^ b i) (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ P i ^ b i)
        (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
    ring
  have hrest_eq : ∏ i ∈ rest, P i ^ (a ∘ Equiv.swap k j) i = ∏ i ∈ rest, P i ^ a i :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hik : i ≠ k := fun h ↦ hk_rest (h ▸ hi)
      have hij : i ≠ j := fun h ↦ hj_rest (h ▸ hi)
      simp [comp_apply, Equiv.swap_apply_of_ne_of_ne hik hij]
  rw [hfac a, hfac (a ∘ Equiv.swap k j), hrest_eq]
  simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hajk
  have hdiff_pow : 0 ≤ P k ^ a k * P j ^ a j - P k ^ a j * P j ^ a k := by
    rw [hm, show P k ^ (a j + m) * P j ^ a j - P k ^ a j * P j ^ (a j + m) =
      (P k * P j) ^ a j * (P k ^ m - P j ^ m) by rw [pow_add, pow_add, mul_pow]; ring]
    exact mul_nonneg (pow_nonneg (mul_nonneg (hP k) (hP j)) _)
      (sub_nonneg.mpr (pow_le_pow_left₀ (hP j) hPjk m))
  nlinarith [Finset.prod_nonneg (s := rest) fun i _ ↦ pow_nonneg (hP i) (a i)]

private lemma multinomCoeff_comp_perm {q m : ℕ} (a : Fin q → ℕ) (σ : Equiv.Perm (Fin q)) :
    multinomCoeff m (a ∘ σ) = multinomCoeff m a := by
  rw [multinomCoeff_def, multinomCoeff_def]
  congr 1
  exact Fintype.prod_equiv σ (fun i ↦ ((a ∘ σ) i).factorial) (fun i ↦ (a i).factorial)
    fun _ ↦ rfl

private lemma mem_countTupleSet_comp_perm {q m : ℕ} {a : Fin q → ℕ} (σ : Equiv.Perm (Fin q)) :
    a ∘ σ ∈ countTupleSet q m ↔ a ∈ countTupleSet q m := by
  simp only [mem_countTupleSet]
  rw [Fintype.sum_equiv σ (fun i ↦ (a ∘ σ) i) a fun _ ↦ rfl]

private lemma single_comp_swap {q : ℕ} (j k : Fin q) :
    ((Pi.single j (1 : ℕ) : Fin q → ℕ) ∘ Equiv.swap k j) = Pi.single k (1 : ℕ) := by
  ext i
  by_cases hik : i = k
  · subst hik; simp
  · by_cases hij : i = j
    · subst hij; simp [Equiv.swap_apply_right, hik]
    · simp [Equiv.swap_apply_of_ne_of_ne hik hij, hij, hik]

/-- **Schur convexity of $f_{q, L, \ell}$ on the nonnegative orthant**: for all `q L ℓ : ℕ`,
`fPoly q L ℓ` is Schur-convex on
`{P : Fin q → ℝ | ∀ i, 0 ≤ P i}`. -/
theorem isSchurConvexOn_fPoly_nonneg (q L ℓ : ℕ) :
    TauCeti.IsSchurConvexOn {P : Fin q → ℝ | ∀ i, 0 ≤ P i} (fPoly q L ℓ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h0 : ∀ x : Fin 0 → Fin q, ellPlur ℓ x = 0 :=
      fun x ↦ Nat.eq_zero_of_le_zero (ellPlur_le ℓ x)
    rw [isSchurConvexOn_iff]; intro x _ y _ _; simp [fPoly_def, h0]
  have hs_conv : Convex ℝ {P : Fin q → ℝ | ∀ i, 0 ≤ P i} := fun _ hx _ hy _ _ ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  rw [Convex.isSchurConvexOn_iff_schurOstrowski hs_conv isSymmetricSet_nonneg
    fun P _ ↦ differentiable_fPoly q L ℓ P]
  refine ⟨isPermInvariantOn_iff.mpr fun P _ σ ↦ fPoly_comp_perm q L ℓ P σ, fun P hP j k ↦ ?_⟩
  suffices hmono : ∀ u v : Fin q, P v ≤ P u →
      0 ≤ MultiIndex.coordDeriv ℝ u (fPoly q L ℓ) P -
        MultiIndex.coordDeriv ℝ v (fPoly q L ℓ) P by
    rcases le_total (P k) (P j) with hkj | hjk
    · exact mul_nonneg (sub_nonneg.mpr hkj) (hmono j k hkj)
    · rw [show (P j - P k) * (MultiIndex.coordDeriv ℝ j (fPoly q L ℓ) P -
          MultiIndex.coordDeriv ℝ k (fPoly q L ℓ) P) =
        (P k - P j) * (MultiIndex.coordDeriv ℝ k (fPoly q L ℓ) P -
          MultiIndex.coordDeriv ℝ j (fPoly q L ℓ) P) by ring]
      exact mul_nonneg (sub_nonneg.mpr hjk) (hmono k j hjk)
  intro k' j' hPjk
  rcases eq_or_ne j' k' with rfl | hjk_ne
  · simp
  let τ : Equiv.Perm (Fin q) := Equiv.swap k' j'
  let Δ : (Fin q → ℕ) → ℝ := fun a ↦
    (topSum ℓ (a + (Pi.single k' 1 : Fin q → ℕ)) : ℝ) -
      (topSum ℓ (a + (Pi.single j' 1 : Fin q → ℕ)) : ℝ)
  have hdiff_eq :
      MultiIndex.coordDeriv ℝ k' (fPoly q L ℓ) P - MultiIndex.coordDeriv ℝ j' (fPoly q L ℓ) P =
        (L : ℝ) * ∑ a ∈ countTupleSet q (L - 1),
          (multinomCoeff (L - 1) a : ℝ) * Δ a * ∏ i : Fin q, P i ^ a i := by
    rw [coordDeriv_fPoly hL k' P, coordDeriv_fPoly hL j' P, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg ((L : ℝ) * ·) (Finset.sum_congr rfl fun a _ ↦ by dsimp only [Δ]; ring)
  have hΔ_swap : ∀ a : Fin q → ℕ, Δ (a ∘ τ) = -Δ a := fun a ↦ by
    have hk_eq : (a ∘ τ) + (Pi.single k' 1 : Fin q → ℕ) =
        (a + (Pi.single j' 1 : Fin q → ℕ)) ∘ τ := by
      ext i; simp only [Pi.add_apply, comp_apply, τ]; rw [← single_comp_swap j' k']; rfl
    have hj_eq : (a ∘ τ) + (Pi.single j' 1 : Fin q → ℕ) =
        (a + (Pi.single k' 1 : Fin q → ℕ)) ∘ τ := by
      ext i; simp only [Pi.add_apply, comp_apply, τ]
      rw [← single_comp_swap k' j', Equiv.swap_comm]; rfl
    dsimp only [Δ]; rw [hk_eq, hj_eq, topSum_comp_perm, topSum_comp_perm]; ring
  let g : (Fin q → ℕ) → ℝ := fun a ↦
    (multinomCoeff (L - 1) a : ℝ) * Δ a * ∏ i : Fin q, P i ^ a i
  let S : ℝ := ∑ a ∈ countTupleSet q (L - 1), g a
  have hS_swap : S = -∑ a ∈ countTupleSet q (L - 1),
      (multinomCoeff (L - 1) a : ℝ) * Δ a * ∏ i : Fin q, P i ^ (a ∘ τ) i := by
    let e : (Fin q → ℕ) ≃ (Fin q → ℕ) :=
      ⟨fun a ↦ a ∘ τ, fun a ↦ a ∘ τ, fun a ↦ by ext i; simp [τ], fun a ↦ by ext i; simp [τ]⟩
    have hsum_eq : ∑ a ∈ countTupleSet q (L - 1), g (e a) = S :=
      Finset.sum_equiv e (fun a ↦ (mem_countTupleSet_comp_perm (a := a) τ).symm) fun _ _ ↦ rfl
    rw [← hsum_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (multinomCoeff (L - 1) (a ∘ τ) : ℝ) * Δ (a ∘ τ) * ∏ i : Fin q, P i ^ (a ∘ τ) i = _
    rw [multinomCoeff_comp_perm, hΔ_swap]; ring
  have h2S : 2 * S = ∑ a ∈ countTupleSet q (L - 1), (multinomCoeff (L - 1) a : ℝ) * Δ a *
      ((∏ i : Fin q, P i ^ a i) - ∏ i : Fin q, P i ^ (a ∘ τ) i) := by
    calc 2 * S = S + S := by ring
      _ = ∑ a ∈ countTupleSet q (L - 1), g a - ∑ a ∈ countTupleSet q (L - 1),
            (multinomCoeff (L - 1) a : ℝ) * Δ a * ∏ i : Fin q, P i ^ (a ∘ τ) i := by
          conv_lhs => rhs; rw [hS_swap]
          rw [← sub_eq_add_neg]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [g]; ring
  have h2S_nn : 0 ≤ 2 * S := by
    rw [h2S]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [mul_assoc]; refine mul_nonneg (Nat.cast_nonneg _) ?_
    rcases le_total (a j') (a k') with hajk | hakj
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (topSum_add_single_le ℓ a hajk)))
        (prod_pow_swap_diff_nonneg hP hjk_ne hPjk hajk)
    · have hswap_a : (a ∘ τ) ∘ Equiv.swap k' j' = a := by ext i; simp [τ]
      have hpos := prod_pow_swap_diff_nonneg hP hjk_ne hPjk (a := a ∘ τ) (by simpa [τ] using hakj)
      rw [hswap_a] at hpos
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Nat.cast_le.mpr (topSum_add_single_le ℓ a hakj))) (by linarith)
  rw [hdiff_eq]; exact mul_nonneg (Nat.cast_nonneg L) (by linarith)

/-- **Schur convexity of $f_{q, L, \ell}$ on the standard simplex**. -/
theorem isSchurConvexOn_fPoly (q L ℓ : ℕ) :
    TauCeti.IsSchurConvexOn (stdSimplexSet (Fin q)) (fPoly q L ℓ) :=
  (isSchurConvexOn_fPoly_nonneg q L ℓ).mono fun _ hP i ↦ (mem_stdSimplexSet_iff.mp hP).1 i

/-- **Schur convexity of $f_{q, L}$ on the standard simplex**. -/
theorem isSchurConvexOn_fQL (q L : ℕ) :
    TauCeti.IsSchurConvexOn (stdSimplexSet (Fin q)) (fQL q L) := by
  rw [funext (fQL_def q L)]; exact isSchurConvexOn_fPoly q L 1

/-- **Two-block Schur lower bound**:
for `1 ≤ ℓ < q` and any `P ∈ stdSimplexSet (Fin q)`, replacing the lower block `{i | i < q - ℓ}`
and upper block `{i | q - ℓ ≤ i}` by their block averages cannot increase `fPoly q L ℓ`. -/
theorem gPoly_colWeight_le_fPoly {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) {P : Fin q → ℝ}
    (hP : P ∈ stdSimplexSet (Fin q)) :
    gPoly q L ℓ (∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ), P i) ≤
      fPoly q L ℓ P := by
  let T : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)
  let S : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ (i : ℕ) < q - ℓ
  let w : ℝ := ∑ i ∈ S, P i
  have hTc : Tᶜ = S := by
    ext i; simp only [T, S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hw_sum : ∑ j ∈ T, P j = 1 - w := by
    have htot := Finset.sum_add_sum_compl T P; rw [hTc] at htot
    linarith [(mem_stdSimplexSet_iff.mp hP).2]
  have hP' : P ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin q) ↦ (s.weights : Fin q → ℝ) := by
    rwa [← stdSimplexSet_def]
  obtain ⟨hu_mem, hmaj⟩ :=
    Convex.majorizedBy_twoBlockSimplex hP' (card_filter_ge_sub q ℓ hℓq.le) hℓ1 hℓq hw_sum
  have hu_eq : (fun i : Fin q ↦ if i ∈ T then (1 - w) / (ℓ : ℝ) else w / ((q - ℓ : ℕ) : ℝ)) =
      twoBlockDist q ℓ w := by
    ext i; rw [twoBlockDist_apply]
    by_cases hi : (i : ℕ) < q - ℓ
    · have hniT : i ∉ T := by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [hniT, hi, ↓reduceIte]
    · have hiT : i ∈ T := by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [hiT, hi, ↓reduceIte]
  rw [hu_eq] at hu_mem hmaj; rw [← stdSimplexSet_def] at hu_mem; rw [gPoly_def]
  exact isSchurConvexOn_iff.mp (isSchurConvexOn_fPoly q L ℓ) hu_mem hP hmaj

/-- List-decoding specialization of `gPoly_colWeight_le_fPoly`. -/
theorem gQL_one_sub_last_le_fQL {q L : ℕ} (hq : 2 ≤ q) {P : Fin q → ℝ}
    (hP : P ∈ stdSimplexSet (Fin q)) :
    gQL q L (1 - P ⟨q - 1, by omega⟩) ≤ fQL q L P := by
  have hS : (Finset.univ.filter fun i : Fin q ↦ (i : ℕ) < q - 1) =
      Finset.univ.erase ⟨q - 1, by omega⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, ne_eq,
      Fin.ext_iff]
    have hi := i.isLt; constructor <;> intro h <;> omega
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - 1), P i =
      1 - P ⟨q - 1, by omega⟩ := by
    rw [hS]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) P
      (Finset.mem_univ (⟨q - 1, by omega⟩ : Fin q))
    linarith [(mem_stdSimplexSet_iff.mp hP).2]
  rw [gQL_eq_gPoly, fQL_eq_fPoly, ← hsum]
  exact gPoly_colWeight_le_fPoly (by omega) (by omega) hP

end SchurConvexityF

/-! ### 3. Monotonicity Properties of $g_{q, L, \ell}$ and $p_*(q, \ell, L, w)$ -/

section MonotonicityG

private lemma majorizedBy_twoBlockDist_comb {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {u v t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv : (1 - t) * u + t * (((q - ℓ : ℕ) : ℝ) / q) = v) :
    TauCeti.MajorizedBy (twoBlockDist q ℓ v) (twoBlockDist q ℓ u) := by
  let wStar : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hcomb : twoBlockDist q ℓ v =
      (1 - t) • twoBlockDist q ℓ u + t • twoBlockDist q ℓ wStar := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoBlockDist_apply]
    split_ifs
    · rw [← hv]; ring
    · rw [← show (1 - t) * (1 - u) + t * (1 - wStar) = 1 - v by linarith [hv]]; ring
  rw [hcomb]
  have hmaj_star : MajorizedBy (twoBlockDist q ℓ wStar) (twoBlockDist q ℓ u) := by
    dsimp only [wStar]; rw [twoBlockDist_threshold hℓ1 hℓq.le]
    exact Convex.uniform_majorizedBy_of_sum_eq_one (by omega : 0 < q) (sum_twoBlockDist hℓ1 hℓq u)
  exact Convex.majorizedBy_convex_left (MajorizedBy.refl _) hmaj_star
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- On `[0, (q - ℓ)/q]`, increasing `w` produces a majorized two-block distribution. -/
theorem majorizedBy_twoBlockDist_of_le_threshold {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {u v : ℝ} (huv : u ≤ v) (hv : v ≤ ((q - ℓ : ℕ) : ℝ) / q) :
    TauCeti.MajorizedBy (twoBlockDist q ℓ v) (twoBlockDist q ℓ u) := by
  let wStar : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  rcases eq_or_lt_of_le (huv.trans hv) with hu_eq | hu_lt
  · have hvu : v = u := le_antisymm (hu_eq ▸ hv) huv; subst hvu; exact MajorizedBy.refl _
  refine majorizedBy_twoBlockDist_comb hℓ1 hℓq
    (div_nonneg (sub_nonneg.mpr huv) (sub_pos.mpr hu_lt).le)
    ((div_le_one (sub_pos.mpr hu_lt)).mpr (sub_le_sub_right hv u)) ?_
  have hne : ((q - ℓ : ℕ) : ℝ) / q - u ≠ 0 := (sub_pos.mpr hu_lt).ne'
  field_simp [hne]; ring

/-- On `[(q - ℓ)/q, 1]`, decreasing `w` toward `(q - ℓ)/q` produces a majorized two-block
distribution. -/
theorem majorizedBy_twoBlockDist_of_threshold_le {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {u v : ℝ} (hu : ((q - ℓ : ℕ) : ℝ) / q ≤ u) (huv : u ≤ v) :
    TauCeti.MajorizedBy (twoBlockDist q ℓ u) (twoBlockDist q ℓ v) := by
  let wStar : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  rcases eq_or_lt_of_le (hu.trans huv) with hv_eq | hv_lt
  · have huv_eq : u = v := le_antisymm huv (hv_eq ▸ hu); subst huv_eq; exact MajorizedBy.refl _
  refine majorizedBy_twoBlockDist_comb hℓ1 hℓq
    (div_nonneg (sub_nonneg.mpr huv) (sub_pos.mpr hv_lt).le)
    ((div_le_one (sub_pos.mpr hv_lt)).mpr (sub_le_sub_left hu v)) ?_
  have hne : v - ((q - ℓ : ℕ) : ℝ) / q ≠ 0 := (sub_pos.mpr hv_lt).ne'
  field_simp [hne]; ring

private lemma threshold_mem_Icc {q ℓ : ℕ} (hℓq : ℓ < q) :
    ((q - ℓ : ℕ) : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le,
    (div_le_one hq_pos).mpr (by exact_mod_cast Nat.sub_le q ℓ)⟩

/-- `gPoly q L ℓ` is non-increasing on `[0, (q - ℓ)/q]` for `1 ≤ ℓ < q`. -/
theorem antitoneOn_gPoly (q L ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    AntitoneOn (gPoly q L ℓ) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  intro u hu v hv huv
  have hthr := (threshold_mem_Icc hℓq).2
  rw [gPoly_def, gPoly_def]
  exact isSchurConvexOn_iff.mp (isSchurConvexOn_fPoly q L ℓ)
    (twoBlockDist_mem_stdSimplexSet hℓ1 hℓq ⟨hv.1, hv.2.trans hthr⟩)
    (twoBlockDist_mem_stdSimplexSet hℓ1 hℓq ⟨hu.1, hu.2.trans hthr⟩)
    (majorizedBy_twoBlockDist_of_le_threshold hℓ1 hℓq huv hv.2)

/-- `gPoly q L ℓ` is non-decreasing on `[(q - ℓ)/q, 1]` for `1 ≤ ℓ < q`. -/
theorem monotoneOn_gPoly (q L ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    MonotoneOn (gPoly q L ℓ) (Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1) := by
  intro u hu v hv huv
  have hthr := (threshold_mem_Icc hℓq).1
  rw [gPoly_def, gPoly_def]
  exact isSchurConvexOn_iff.mp (isSchurConvexOn_fPoly q L ℓ)
    (twoBlockDist_mem_stdSimplexSet hℓ1 hℓq ⟨hthr.trans hu.1, hu.2⟩)
    (twoBlockDist_mem_stdSimplexSet hℓ1 hℓq ⟨hthr.trans hv.1, hv.2⟩)
    (majorizedBy_twoBlockDist_of_threshold_le hℓ1 hℓq hu.1 huv)

/-- `gQL q L` is non-increasing on `[0, (q - 1)/q]` for `2 ≤ q`. -/
theorem antitoneOn_gQL (q L : ℕ) (hq : 2 ≤ q) :
    AntitoneOn (gQL q L) (Set.Icc 0 (((q - 1 : ℕ) : ℝ) / q)) := by
  rw [funext (gQL_def q L)]
  exact antitoneOn_gPoly q L 1 le_rfl (by omega)

/-- `gQL q L` is non-decreasing on `[(q - 1)/q, 1]` for `2 ≤ q`. -/
theorem monotoneOn_gQL (q L : ℕ) (hq : 2 ≤ q) :
    MonotoneOn (gQL q L) (Set.Icc (((q - 1 : ℕ) : ℝ) / q) 1) := by
  rw [funext (gQL_def q L)]
  exact monotoneOn_gPoly q L 1 le_rfl (by omega)

/-- Global minimum of `gPoly q L ℓ` on `[0, 1]` is attained at `w = (q - ℓ)/q` (`1 ≤ ℓ < q`). -/
theorem gPoly_threshold_le {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) :
    gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q) ≤ gPoly q L ℓ w := by
  have hmem := twoBlockDist_mem_stdSimplexSet hℓ1 hℓq hw
  have hmem_thr := twoBlockDist_mem_stdSimplexSet hℓ1 hℓq (threshold_mem_Icc hℓq)
  have hmaj : MajorizedBy (twoBlockDist q ℓ (((q - ℓ : ℕ) : ℝ) / q)) (twoBlockDist q ℓ w) := by
    rw [twoBlockDist_threshold hℓ1 hℓq.le]
    rw [stdSimplexSet_def] at hmem
    exact Convex.uniform_majorizedBy_of_mem_stdSimplex (by omega : 0 < q) hmem
  rw [gPoly_def, gPoly_def]
  exact isSchurConvexOn_iff.mp (isSchurConvexOn_fPoly q L ℓ) hmem_thr hmem hmaj

/-- `thresholdFun q ℓ L` is non-decreasing on `[0, (q - ℓ)/q]` for `1 ≤ ℓ < q`. -/
theorem monotoneOn_thresholdFun (q ℓ L : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    MonotoneOn (thresholdFun q ℓ L) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  intro u hu v hv huv
  simp only [thresholdFun_def]
  gcongr
  exact antitoneOn_gPoly q L ℓ hℓ1 hℓq hu hv huv

/-- `thresholdFun q ℓ L` is non-increasing on `[(q - ℓ)/q, 1]` for `1 ≤ ℓ < q`. -/
theorem antitoneOn_thresholdFun (q ℓ L : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    AntitoneOn (thresholdFun q ℓ L) (Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1) := by
  intro u hu v hv huv
  simp only [thresholdFun_def]
  gcongr
  exact monotoneOn_gPoly q L ℓ hℓ1 hℓq hu hv huv

/-- `thresholdVal q ℓ L` is the global maximum of `thresholdFun q ℓ L` on `[0, 1]` (`1 ≤ ℓ < q`).
-/
theorem thresholdFun_le_thresholdVal {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) :
    thresholdFun q ℓ L w ≤ thresholdVal q ℓ L := by
  rw [thresholdVal_def, thresholdFun_def, thresholdFun_def]
  gcongr
  exact gPoly_threshold_le hℓ1 hℓq hw

end MonotonicityG

/-! ### 4. Convexity of $g_{q, L}$ on $[0, (q - 1)/q]$ -/

section ConvexityGQL

private lemma topSum_one_add_two_ge {q : ℕ} (b : Fin q → ℕ) (i j : Fin q) :
    Finset.univ.sup b ≤
      topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) := by
  rw [topSum_one_eq_sup]
  refine Finset.sup_le fun k hk ↦ le_trans ?_
    (Finset.le_sup (f := b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) hk)
  simp only [Pi.add_apply]; omega

private lemma topSum_one_add_two_eq_of_eq {q : ℕ} {b : Fin q → ℕ} {i : Fin q}
    (hi : b i = Finset.univ.sup b) :
    topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single i 1 : Fin q → ℕ)) =
      Finset.univ.sup b + 2 := by
  rw [topSum_one_eq_sup]
  refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) ?_
  · have hbk : b k ≤ Finset.univ.sup b := Finset.le_sup hk
    simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
  · have hle := Finset.le_sup (f := b + (Pi.single i 1 : Fin q → ℕ) +
      (Pi.single i 1 : Fin q → ℕ)) (Finset.mem_univ i)
    simp only [Pi.add_apply, Pi.single_eq_same] at hle; omega

private lemma topSum_one_add_two_eq_of_ne_mem {q : ℕ} {b : Fin q → ℕ} {i j : Fin q} (hij : i ≠ j)
    (hmem : b i = Finset.univ.sup b ∨ b j = Finset.univ.sup b) :
    topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) =
      Finset.univ.sup b + 1 := by
  rw [topSum_one_eq_sup]
  refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) ?_
  · have hbk : b k ≤ Finset.univ.sup b := Finset.le_sup hk
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs with hki hkj
    · exact absurd (hki.symm.trans hkj) hij
    · omega
    · omega
    · omega
  · rcases hmem with hi | hj
    · have hle := Finset.le_sup (f := b + (Pi.single i 1 : Fin q → ℕ) +
        (Pi.single j 1 : Fin q → ℕ)) (Finset.mem_univ i)
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hle; omega
    · have hle := Finset.le_sup (f := b + (Pi.single i 1 : Fin q → ℕ) +
        (Pi.single j 1 : Fin q → ℕ)) (Finset.mem_univ j)
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hle; omega

private lemma topSum_one_add_two_eq_of_notMem {q : ℕ} {b : Fin q → ℕ} {i j : Fin q} (hij : i ≠ j)
    (hi : b i < Finset.univ.sup b) (hj : b j < Finset.univ.sup b) :
    topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) =
      Finset.univ.sup b := by
  rw [topSum_one_eq_sup]
  refine le_antisymm (Finset.sup_le fun k hk ↦ ?_)
    (by simpa [topSum_one_eq_sup] using topSum_one_add_two_ge b i j)
  have hbk : b k ≤ Finset.univ.sup b := Finset.le_sup hk
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs with hki hkj hkj₂
  · exact absurd (hki.symm.trans hkj) hij
  · subst hki; omega
  · subst hkj₂; omega
  · omega

private lemma sum_square_diff_ge {q : ℕ} (b : Fin q → ℕ) :
    let s := Finset.univ.sup b
    let S₁ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ (i : ℕ) < q - 1
    let M₁ : Finset (Fin q) := S₁.filter fun i : Fin q ↦ b i = s
    let r₁ : ℝ := (M₁.card : ℝ)
    2 * r₁ * ((q - 1 : ℕ) : ℝ) - r₁ * (r₁ - 1) ≤
      ∑ i ∈ S₁, ∑ j ∈ S₁,
        ((topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) -
          (s : ℝ)) := by
  intro s S₁ M₁ r₁
  let g : Fin q → Fin q → ℝ := fun i j ↦
    if i ∈ M₁ then (if j = i then 2 else 1) else (if j ∈ M₁ then 1 else 0)
  have hS₁_card : S₁.card = q - 1 := card_filter_lt_sub q 1
  have hM₁_sub : M₁ ⊆ S₁ := Finset.filter_subset _ _
  have hM₁_le : M₁.card ≤ q - 1 := (Finset.card_le_card hM₁_sub).trans_eq hS₁_card
  have hpoint : ∀ i ∈ S₁, ∀ j ∈ S₁, g i j ≤
      (topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) -
        (s : ℝ) := fun i _ j _ ↦ by
    dsimp only [g]
    by_cases hiM : i ∈ M₁
    · have hbi : b i = s := (Finset.mem_filter.mp hiM).2
      by_cases hji : j = i
      · subst hji; simp only [hiM, ↓reduceIte, topSum_one_add_two_eq_of_eq hbi]
        push_cast; linarith
      · simp only [hiM, hji, ↓reduceIte,
          topSum_one_add_two_eq_of_ne_mem (Ne.symm hji) (Or.inl hbi)]
        push_cast; linarith
    · by_cases hjM : j ∈ M₁
      · have hbj : b j = s := (Finset.mem_filter.mp hjM).2
        have hij : i ≠ j := fun h ↦ hiM (h ▸ hjM)
        simp only [hiM, hjM, ↓reduceIte, topSum_one_add_two_eq_of_ne_mem hij (Or.inr hbj)]
        push_cast; linarith
      · simp only [hiM, hjM, ↓reduceIte]
        have hcast : (s : ℝ) ≤ (topSum 1
            (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) :=
          Nat.cast_le.mpr (topSum_one_add_two_ge b i j)
        linarith
  have hsum_g : ∑ i ∈ S₁, ∑ j ∈ S₁, g i j = 2 * r₁ * ((q - 1 : ℕ) : ℝ) - r₁ * (r₁ - 1) := by
    rw [← Finset.sum_sdiff hM₁_sub, add_comm]
    have hsum1 : ∑ i ∈ M₁, ∑ j ∈ S₁, g i j = ∑ _i ∈ M₁, (((q - 1 : ℕ) : ℝ) + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hcon : ∑ j ∈ S₁, g i j = ∑ j ∈ S₁, ((1 : ℝ) + if j = i then 1 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [g]; simp only [hi, ↓reduceIte]; split_ifs <;> ring
        rw [hcon, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS₁_card,
          Finset.sum_ite_eq' S₁ i]
        simp [hM₁_sub hi]
    have hsum2 : ∑ i ∈ S₁ \ M₁, ∑ j ∈ S₁, g i j = ∑ _i ∈ S₁ \ M₁, r₁ :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hiM₁ : i ∉ M₁ := (Finset.mem_sdiff.mp hi).2
        have hcon : ∑ j ∈ S₁, g i j = ∑ j ∈ S₁, (if j ∈ M₁ then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; simp [hiM₁]
        have hfilt : S₁.filter (· ∈ M₁) = M₁ := by
          ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM₁_sub h, h⟩⟩
        rw [hcon, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1, hsum2, Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hM₁_sub,
      hS₁_card, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hM₁_le]
    dsimp only [r₁]; ring
  rw [← hsum_g]
  exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpoint i hi j hj

/-- **Lower bound on the second-derivative coefficient $G_1(\mathbf{b})$**: for `2 ≤ q` and `b :
Fin q → ℕ`, with `s = sup b` and
`r = #{i | b i = s}`, gives the sharp lower bounds in both cases `b (q - 1) < s` and
`b (q - 1) = s`. -/
theorem gEllCoeff_listDec_lower_bound {q : ℕ} (hq : 2 ≤ q) (b : Fin q → ℕ) :
    let s := Finset.univ.sup b
    let r : ℝ := ((Finset.univ.filter fun i : Fin q ↦ b i = s).card : ℝ)
    let qLast : Fin q := ⟨q - 1, by omega⟩
    (b qLast < s → -(r * (r - 1)) / ((q - 1 : ℕ) : ℝ) ^ 2 ≤ gEllCoeff q 1 b) ∧
      (b qLast = s →
        (2 * (r - 1) * ((q - 1 : ℕ) : ℝ) - (r - 1) * (r - 2)) / ((q - 1 : ℕ) : ℝ) ^ 2 ≤
          gEllCoeff q 1 b) := by
  intro s r qLast
  let S₁ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ (i : ℕ) < q - 1
  let S₂ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ q - 1 ≤ (i : ℕ)
  let T₂ : Fin q → Fin q → ℝ := fun i j ↦
    (topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) - (s : ℝ)
  have hS₁_card : S₁.card = q - 1 := card_filter_lt_sub q 1
  have hS₂_eq : S₂ = {qLast} := by
    ext i; simp only [S₂, qLast, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]
    have hi := i.isLt; constructor <;> intro h <;> omega
  have hq1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
  have hT_eq : ∀ i j : Fin q,
      (topSum 1 (b + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) =
        T₂ i j + (s : ℝ) := fun i j ↦ by dsimp only [T₂]; ring
  have hg_zero : gEllCoeff q 1 b =
      (1 / ((q - 1 : ℕ) : ℝ) ^ 2) * ∑ i ∈ S₁, ∑ j ∈ S₁, T₂ i j -
        (2 / ((q - 1 : ℕ) : ℝ)) * ∑ i ∈ S₁, T₂ i qLast + T₂ qLast qLast := by
    rw [gEllCoeff_def]; simp_rw [hT_eq]
    change (1 / ((q - 1 : ℕ) : ℝ) ^ 2) * ∑ i ∈ S₁, ∑ j ∈ S₁, (T₂ i j + s) -
        (2 / (((q - 1 : ℕ) : ℝ) * (1 : ℕ))) * ∑ i ∈ S₁, ∑ j ∈ S₂, (T₂ i j + s) +
        (1 / ((1 : ℕ) : ℝ) ^ 2) * ∑ i ∈ S₂, ∑ j ∈ S₂, (T₂ i j + s) = _
    rw [hS₂_eq]
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, div_one,
      one_pow, one_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hS₁_card]
    field_simp [hq1_ne]; ring
  let M : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ b i = s
  let M₁ : Finset (Fin q) := S₁.filter fun i : Fin q ↦ b i = s
  have hS₁_eq : S₁ = Finset.univ.erase qLast := by
    ext i; simp only [S₁, qLast, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
      and_true, ne_eq, Fin.ext_iff]
    have hi := i.isLt; constructor <;> intro h <;> omega
  have hM₁_eq : M₁ = M.erase qLast := by
    ext i; simp only [M₁, M, hS₁_eq, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and]; tauto
  have h1_bound : 2 * (M₁.card : ℝ) * ((q - 1 : ℕ) : ℝ) - (M₁.card : ℝ) * ((M₁.card : ℝ) - 1) ≤
      ∑ i ∈ S₁, ∑ j ∈ S₁, T₂ i j := sum_square_diff_ge b
  constructor
  · intro hlt
    have hqNotM : qLast ∉ M := by simp [M, hlt.ne]
    have hM₁_card : (M₁.card : ℝ) = r := by rw [hM₁_eq, Finset.erase_eq_self.mpr hqNotM]
    have h2_sum : ∑ i ∈ S₁, T₂ i qLast = r := by
      have hterm : ∀ i ∈ S₁, T₂ i qLast = if i ∈ M₁ then 1 else 0 := fun i hi ↦ by
        have hij : i ≠ qLast := fun h ↦ by
          have := (Finset.mem_filter.mp hi).2; simp [h, qLast] at this
        dsimp only [T₂]
        by_cases hiM : i ∈ M₁
        · simp only [hiM, ↓reduceIte, topSum_one_add_two_eq_of_ne_mem hij
            (Or.inl (Finset.mem_filter.mp hiM).2)]; push_cast; ring
        · have hbi_lt : b i < s := lt_of_le_of_ne (Finset.le_sup (Finset.mem_univ i))
            fun heq ↦ hiM (Finset.mem_filter.mpr ⟨hi, heq⟩)
          simp only [hiM, ↓reduceIte, topSum_one_add_two_eq_of_notMem hij hbi_lt hlt]; ring
      have hfilt : S₁.filter (· ∈ M₁) = M₁ := by
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.filter_subset _ _ h, h⟩⟩
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        mul_one, hM₁_card]
    have h3_ge : 0 ≤ T₂ qLast qLast :=
      sub_nonneg.mpr (Nat.cast_le.mpr (topSum_one_add_two_ge b qLast qLast))
    rw [hM₁_card] at h1_bound
    have h1_div : (2 * r * ((q - 1 : ℕ) : ℝ) - r * (r - 1)) / ((q - 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / ((q - 1 : ℕ) : ℝ) ^ 2) * ∑ i ∈ S₁, ∑ j ∈ S₁, T₂ i j := by
      rw [div_eq_mul_inv, mul_comm _ (((q - 1 : ℕ) : ℝ) ^ 2)⁻¹, ← one_div]
      exact mul_le_mul_of_nonneg_left h1_bound (by positivity)
    have halg : -(r * (r - 1)) / ((q - 1 : ℕ) : ℝ) ^ 2 =
        (2 * r * ((q - 1 : ℕ) : ℝ) - r * (r - 1)) / ((q - 1 : ℕ) : ℝ) ^ 2 -
          (2 / ((q - 1 : ℕ) : ℝ)) * r := by field_simp [hq1_ne]; ring
    rw [hg_zero, h2_sum]; linarith
  · intro heq
    have hqMem : qLast ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    have hM₁_card : (M₁.card : ℝ) = r - 1 := by
      rw [hM₁_eq, Finset.card_erase_of_mem hqMem,
        Nat.cast_sub (Finset.card_pos.mpr ⟨qLast, hqMem⟩), Nat.cast_one]
    have h2_sum : ∑ i ∈ S₁, T₂ i qLast = ((q - 1 : ℕ) : ℝ) := by
      have hterm : ∀ i ∈ S₁, T₂ i qLast = 1 := fun i hi ↦ by
        have hij : i ≠ qLast := fun h ↦ by
          have := (Finset.mem_filter.mp hi).2; simp [h, qLast] at this
        dsimp only [T₂]; rw [topSum_one_add_two_eq_of_ne_mem hij (Or.inr heq)]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hS₁_card]
    have h3_eq : T₂ qLast qLast = 2 := by
      dsimp only [T₂]; rw [topSum_one_add_two_eq_of_eq heq]; push_cast; ring
    rw [hM₁_card] at h1_bound
    have h1_div : (2 * (r - 1) * ((q - 1 : ℕ) : ℝ) - (r - 1) * (r - 2)) / ((q - 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / ((q - 1 : ℕ) : ℝ) ^ 2) * ∑ i ∈ S₁, ∑ j ∈ S₁, T₂ i j := by
      rw [show (r - 1) - 1 = r - 2 by ring] at h1_bound
      rw [div_eq_mul_inv, mul_comm _ (((q - 1 : ℕ) : ℝ) ^ 2)⁻¹, ← one_div]
      exact mul_le_mul_of_nonneg_left h1_bound (by positivity)
    have halg : (2 * (r - 1) * ((q - 1 : ℕ) : ℝ) - (r - 1) * (r - 2)) / ((q - 1 : ℕ) : ℝ) ^ 2 =
        (2 * (r - 1) * ((q - 1 : ℕ) : ℝ) - (r - 1) * (r - 2)) / ((q - 1 : ℕ) : ℝ) ^ 2 -
          (2 / ((q - 1 : ℕ) : ℝ)) * ((q - 1 : ℕ) : ℝ) + 2 := by field_simp [hq1_ne]; ring
    rw [hg_zero, h2_sum, h3_eq]; linarith

private lemma sum_perm_fiber_eq {q : ℕ} (hq : 0 < q) (f : Fin q → ℝ) :
    let qLast : Fin q := ⟨q - 1, by omega⟩
    let c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin q) ↦ σ qLast = qLast).card
    ∑ σ : Equiv.Perm (Fin q), f (σ qLast) = (c : ℝ) * ∑ i : Fin q, f i := by
  intro qLast c
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun σ : Equiv.Perm (Fin q) ↦ σ qLast) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcon : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin q) ↦ σ qLast = i), f (σ qLast) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin q) ↦ σ qLast = i), f i :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  have hcard_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin q) ↦ σ qLast = i).card = c := by
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap i qLast * σ) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun τ hτ ↦ ⟨Equiv.swap i qLast * τ, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul, comp_apply]
        at hσ ⊢; rw [hσ, Equiv.swap_apply_left]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul, comp_apply]
        at hτ ⊢; rw [hτ, Equiv.swap_apply_right]
    · simp [← mul_assoc]
  rw [hcon, Finset.sum_const, hcard_eq, nsmul_eq_mul]

private lemma gPoly_zero_eq (q ℓ : ℕ) : gPoly q 0 ℓ = fun _ ↦ (0 : ℝ) := by
  ext w
  have h0 : ∀ x : Fin 0 → Fin q, ellPlur ℓ x = 0 :=
    fun x ↦ Nat.eq_zero_of_le_zero (ellPlur_le ℓ x)
  simp [gPoly_def, fPoly_def, h0]

private lemma gPoly_one_eq {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    gPoly q 1 ℓ = fun _ ↦ (1 : ℝ) := by
  ext w; rw [gPoly_def, fPoly_def]
  have hterm : ∀ x : Fin 1 → Fin q,
      (ellPlur ℓ x : ℝ) * ∏ i : Fin 1, twoBlockDist q ℓ w (x i) = twoBlockDist q ℓ w (x 0) :=
    fun x ↦ by
      simp only [ellPlur_eq_L_of_le hℓ1 hℓq.le x, Nat.cast_one, one_mul, Fin.prod_univ_one]
  let e : (Fin 1 → Fin q) ≃ Fin q :=
    ⟨fun x ↦ x 0, fun a _ ↦ a, fun x ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  change ∑ x : Fin 1 → Fin q, twoBlockDist q ℓ w (e x) = 1
  rw [Fintype.sum_equiv e _ (twoBlockDist q ℓ w) fun _ ↦ rfl]
  exact sum_twoBlockDist hℓ1 hℓq w

/-- **Convexity of $g_{q, L}$ on $[0, (q - 1)/q]$**: for all `2 ≤ q`
and `L : ℕ`, `gQL q L` is convex on `Set.Icc 0 (((q - 1 : ℕ) : ℝ) / q)`. -/
theorem convexOn_gQL (q L : ℕ) (hq : 2 ≤ q) :
    ConvexOn ℝ (Set.Icc 0 (((q - 1 : ℕ) : ℝ) / q)) (gQL q L) := by
  rw [funext (gQL_def q L)]
  rcases Nat.lt_trichotomy L 1 with hL0 | rfl | hL2
  · have hL : L = 0 := by omega
    subst hL; rw [gPoly_zero_eq]; exact convexOn_const 0 (convex_Icc _ _)
  · rw [gPoly_one_eq le_rfl (by omega : 1 < q)]; exact convexOn_const 1 (convex_Icc _ _)
  · have hL : 2 ≤ L := hL2
    have hcont : ContDiff ℝ ∞ (gPoly q L 1) := contDiff_gPoly q L 1
    have hdiff' : Differentiable ℝ (deriv (gPoly q L 1)) := by
      simpa using (hcont.iterate_deriv 1).differentiable (by simp)
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) hcont.continuous.continuousOn
      ((hcont.differentiable (by simp)).differentiableOn) hdiff'.differentiableOn ?_
    intro w hw; rw [interior_Icc, Set.mem_Ioo] at hw
    have hw0 : 0 < w := hw.1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    change 0 ≤ deriv (deriv (gPoly q L 1)) w
    rw [deriv_deriv_gPoly_eq_ratio hL le_rfl (by omega : 1 < q) hw0.ne']
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg L) (sub_nonneg.mpr hL1))
      (pow_nonneg (div_nonneg hw0.le hq1_pos.le) _)) ?_
    let qLast : Fin q := ⟨q - 1, by omega⟩
    have hS₂_eq : (Finset.univ.filter fun i : Fin q ↦ q - 1 ≤ (i : ℕ)) = {qLast} := by
      ext i; simp only [qLast, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      have hi := i.isLt; constructor <;> intro h <;> omega
    simp_rw [hS₂_eq, Finset.sum_singleton, Nat.cast_one, one_mul]
    let x : ℝ := ((q - 1 : ℕ) : ℝ) * (1 - w) / w
    have hx_ge_one : 1 ≤ x := by
      dsimp only [x]; rw [one_le_div hw0]
      have hqw : w * (q : ℝ) < ((q - 1 : ℕ) : ℝ) := (lt_div_iff₀ hq_pos).mp hw.2
      have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      nlinarith
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    suffices hmul_perm : 0 ≤ (Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
        ∑ a ∈ countTupleSet q (L - 2),
          (multinomCoeff (L - 2) a : ℝ) * x ^ a qLast * gEllCoeff q 1 a from
      nonneg_of_mul_nonneg_right hmul_perm hperm_pos
    have hsum_perm : (Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
          ∑ a ∈ countTupleSet q (L - 2),
            (multinomCoeff (L - 2) a : ℝ) * x ^ a qLast * gEllCoeff q 1 a =
        ∑ a ∈ countTupleSet q (L - 2), (multinomCoeff (L - 2) a : ℝ) *
          ∑ σ : Equiv.Perm (Fin q), x ^ (a ∘ σ) qLast * gEllCoeff q 1 (a ∘ σ) := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      have hre : ∀ σ : Equiv.Perm (Fin q),
          ∑ a ∈ countTupleSet q (L - 2),
            (multinomCoeff (L - 2) a : ℝ) * x ^ a qLast * gEllCoeff q 1 a =
          ∑ a ∈ countTupleSet q (L - 2),
            (multinomCoeff (L - 2) a : ℝ) *
              (x ^ (a ∘ σ) qLast * gEllCoeff q 1 (a ∘ σ)) := fun σ ↦ by
        symm
        let e : (Fin q → ℕ) ≃ (Fin q → ℕ) :=
          ⟨fun a ↦ a ∘ σ, fun a ↦ a ∘ σ.symm, fun a ↦ by ext i; simp, fun a ↦ by ext i; simp⟩
        refine Finset.sum_equiv e
          (fun a ↦ by simpa [e] using (mem_countTupleSet_comp_perm (a := a) σ).symm)
          fun a _ ↦ ?_
        change (multinomCoeff (L - 2) a : ℝ) * (x ^ (a ∘ σ) qLast * gEllCoeff q 1 (a ∘ σ)) =
          (multinomCoeff (L - 2) (a ∘ σ) : ℝ) * x ^ (a ∘ σ) qLast * gEllCoeff q 1 (a ∘ σ)
        rw [multinomCoeff_comp_perm]; ring
      rw [Finset.sum_congr rfl fun σ _ ↦ hre σ, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_perm]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
    let s := Finset.univ.sup a
    let M : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ a i = s
    let r : ℝ := (M.card : ℝ)
    have hM_ne : M.Nonempty := by
      obtain ⟨m, _, hm⟩ :=
        Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨qLast⟩) a
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm.symm⟩⟩
    have hr1 : 1 ≤ r := by dsimp only [r]; exact_mod_cast (show 1 ≤ M.card from hM_ne.card_pos)
    have hMr_le : M.card ≤ q := by simpa [Fintype.card_fin] using Finset.card_le_univ M
    let A : ℝ := (2 * (r - 1) * ((q - 1 : ℕ) : ℝ) - (r - 1) * (r - 2)) /
      ((q - 1 : ℕ) : ℝ) ^ 2
    let B : ℝ := -(r * (r - 1)) / ((q - 1 : ℕ) : ℝ) ^ 2
    have hB_np : B ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr1))) (sq_nonneg _)
    have hxs_nn : 0 ≤ x ^ s := pow_nonneg (by linarith) s
    have hperm_lb : ∀ σ : Equiv.Perm (Fin q),
        x ^ s * (if σ qLast ∈ M then A else B) ≤
          x ^ (a ∘ σ) qLast * gEllCoeff q 1 (a ∘ σ) := fun σ ↦ by
      have hsup_eq : Finset.univ.sup (a ∘ σ) = s := le_antisymm
        (Finset.sup_le fun i _ ↦ Finset.le_sup (f := a) (Finset.mem_univ (σ i)))
        (Finset.sup_le fun i _ ↦
          (Finset.le_sup (f := a ∘ σ) (Finset.mem_univ (σ.symm i))).trans_eq' (by simp))
      have hcard_eq : (Finset.univ.filter fun i : Fin q ↦ (a ∘ σ) i = s).card = M.card :=
        Finset.card_bij (fun i _ ↦ σ i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
      have hgl := gEllCoeff_listDec_lower_bound hq (a ∘ σ)
      dsimp only at hgl; rw [hsup_eq, hcard_eq] at hgl
      by_cases hmem : σ qLast ∈ M
      · have heq : (a ∘ σ) qLast = s := (Finset.mem_filter.mp hmem).2
        simp only [hmem, ↓reduceIte, heq]
        exact mul_le_mul_of_nonneg_left (hgl.2 heq) hxs_nn
      · have hle : (a ∘ σ) qLast ≤ s := Finset.le_sup (Finset.mem_univ (σ qLast))
        have hlt : (a ∘ σ) qLast < s :=
          lt_of_le_of_ne hle fun h ↦ hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hmem, ↓reduceIte]
        exact (mul_le_mul_of_nonpos_right (pow_le_pow_right₀ hx_ge_one hle) hB_np).trans
          (mul_le_mul_of_nonneg_left (hgl.1 hlt) (pow_nonneg (by linarith) _))
    calc (0 : ℝ) ≤ ∑ σ : Equiv.Perm (Fin q), x ^ s * (if σ qLast ∈ M then A else B) := by
          have hfib := sum_perm_fiber_eq (by omega : 0 < q) (fun i ↦ if i ∈ M then A else B)
          dsimp only at hfib; rw [← Finset.mul_sum, mul_comm, hfib]
          refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) hxs_nn
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q)) (· ∈ M)]
          have h1 : ∑ i ∈ Finset.univ.filter (· ∈ M), (if i ∈ M then A else B) = r * A := by
            have hfilt : Finset.univ.filter (· ∈ M) = M := by ext i; simp
            rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
              False.elim (h (Finset.mem_filter.mp hi).2), hfilt, Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ i ∈ Finset.univ.filter (· ∉ M), (if i ∈ M then A else B) =
              ((q : ℝ) - r) * B := by
            have hfilt : Finset.univ.filter (· ∉ M) = Mᶜ := by ext i; simp
            rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
              False.elim ((Finset.mem_filter.mp hi : i ∈ Finset.univ ∧ i ∉ M).2 h), hfilt,
              Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub hMr_le]
          have hq1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
          have hsum_AB : r * A + ((q : ℝ) - r) * B =
              r * (r - 1) * (q : ℝ) / ((q - 1 : ℕ) : ℝ) ^ 2 := by
            dsimp only [A, B]; field_simp [hq1_ne]
            rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
          rw [h1, h2, hsum_AB]
          exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr1))
            (Nat.cast_nonneg q)) (sq_nonneg _)
      _ ≤ ∑ σ : Equiv.Perm (Fin q), x ^ (a ∘ σ) qLast * gEllCoeff q 1 (a ∘ σ) :=
          Finset.sum_le_sum fun σ _ ↦ hperm_lb σ

end ConvexityGQL

/-! ### 5. List-Recovery Convexity, Counterexamples, and Lower Convex Envelope -/

section ListRecoveryConvexity

/-- **Counterexample to global convexity of $g_{q,L,\ell}$**:
`gPoly 3 3 2` fails convexity on `[0, 1]`, witnessed at `w₁ = 2/3, w₂ = 1, t = 1/2`. -/
theorem not_convexOn_gPoly_tern3 : ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (gPoly 3 3 2) := by
  intro hconv
  have hmid := @hconv.2 (2 / 3 : ℝ) ⟨by norm_num, by norm_num⟩ (1 : ℝ) ⟨by norm_num, le_rfl⟩
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, gPoly_3_3_2_eq] at hmid; norm_num at hmid

private lemma gPoly_7_4_3_formula (w : ℝ) :
    gPoly 7 4 3 w =
      4 - (8 / 9 : ℝ) * w * (1 - w) ^ 3 - 3 * w ^ 2 * (1 - w) ^ 2 -
        (3 / 2 : ℝ) * w ^ 3 * (1 - w) - (3 / 32 : ℝ) * w ^ 4 := by
  have hsum : ∑ _x : Fin 4 → Fin 7, (4 : ℝ) * ∏ i : Fin 4, twoBlockDist 7 3 w (_x i) = 4 := by
    rw [← Finset.mul_sum, ← Fintype.sum_pow, sum_twoBlockDist (by omega) (by omega) w, one_pow,
      mul_one]
  have hdiff : gPoly 7 4 3 w - 4 =
      ∑ x : Fin 4 → Fin 7, ((ellPlur 3 x : ℝ) - 4) * ∏ i : Fin 4, twoBlockDist 7 3 w (x i) := by
    rw [gPoly_def, fPoly_def]; conv_lhs => rhs; rw [← hsum]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hnoninj : ∀ x : Fin 4 → Fin 7, ¬ Function.Injective x → ellPlur 3 x = 4 := fun x hni ↦ by
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hni
    have himg : Finset.univ.image x = (Finset.univ.erase i).image x := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      refine ⟨?_, fun ⟨k, _, hka⟩ ↦ ⟨k, hka⟩⟩; rintro ⟨k, rfl⟩
      by_cases hki : k = i
      · exact ⟨j, fun h ↦ hij_ne h.symm, hki ▸ hij_eq.symm⟩
      · exact ⟨k, hki, rfl⟩
    have hcard_img : (Finset.univ.image x).card ≤ 3 := by
      rw [himg]; exact Finset.card_image_le.trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp)
    have hcard_supp : (Finset.univ.filter fun a : Fin 7 ↦ symbolCount x a ≠ 0).card ≤ 3 :=
      (Finset.card_le_card fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, symbolCount_apply,
          Finset.card_ne_zero] at ha
        obtain ⟨k, hk⟩ := ha
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩).trans
        hcard_img
    rw [ellPlur_def, topSum_eq_sum_of_card_le (by omega) (symbolCount x) hcard_supp,
      sum_symbolCount]
  have hinj : ∀ x : Fin 4 → Fin 7, Function.Injective x → ellPlur 3 x = 3 := fun x hx ↦ by
    have hsc : ∀ a : Fin 7, symbolCount x a ≤ 1 := fun a ↦ by
      rw [symbolCount_apply, Finset.card_le_one]
      exact fun _ hi _ hj ↦
        hx ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    rw [ellPlur_def, topSum_def]
    apply le_antisymm (Finset.sup_le fun S hS ↦ (Finset.sum_le_sum fun a _ ↦ hsc a).trans_eq
      (by simp [(Finset.mem_powersetCard.mp hS).2]))
    let S : Finset (Fin 7) := (Finset.univ.erase 0).image x
    have hScard : S.card = 3 := by
      rw [Finset.card_image_of_injective _ hx, Finset.card_erase_of_mem (Finset.mem_univ 0)]; simp
    have hcon : ∑ a ∈ S, symbolCount x a = ∑ _a ∈ S, 1 := Finset.sum_congr rfl fun a ha ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      have hge1 : 1 ≤ symbolCount x (x i) := Nat.succ_le_of_lt (by
        rw [symbolCount_apply, Finset.card_pos]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
      exact le_antisymm (hsc (x i)) hge1
    have hsum3 : 3 ≤ ∑ a ∈ S, symbolCount x a := by rw [hcon, Finset.sum_const, hScard]; rfl
    exact hsum3.trans (Finset.le_sup (f := fun U ↦ ∑ a ∈ U, symbolCount x a)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 4 → Fin 7))
    Function.Injective] at hdiff
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → Fin 7 ↦ ¬ Function.Injective x),
      ((ellPlur 3 x : ℝ) - 4) * ∏ i : Fin 4, twoBlockDist 7 3 w (x i) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hnoninj x (Finset.mem_filter.mp hx).2]; norm_num
  have hinj_sum : ∑ x ∈ Finset.univ.filter Function.Injective,
      ((ellPlur 3 x : ℝ) - 4) * ∏ i : Fin 4, twoBlockDist 7 3 w (x i) =
      -∑ x ∈ Finset.univ.filter Function.Injective, ∏ i : Fin 4, twoBlockDist 7 3 w (x i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hinj x (Finset.mem_filter.mp hx).2]; ring
  rw [hzero, add_zero, hinj_sum] at hdiff
  let block : (Fin 4 → Fin 7) → Finset (Fin 4) := fun x ↦
    Finset.univ.filter fun i : Fin 4 ↦ (x i : ℕ) < 4
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter Function.Injective)
    (t := (Finset.univ : Finset (Finset (Fin 4)))) (g := block)
    (f := fun x ↦ ∏ i : Fin 4, twoBlockDist 7 3 w (x i)) (fun _ _ ↦ Finset.mem_univ _)
  have hterm_S : ∀ S : Finset (Fin 4),
      ∑ x ∈ (Finset.univ.filter Function.Injective).filter (fun x ↦ block x = S),
        ∏ i : Fin 4, twoBlockDist 7 3 w (x i) =
        (Nat.descFactorial 4 S.card * Nat.descFactorial 3 (4 - S.card) : ℝ) *
          (w / 4) ^ S.card * ((1 - w) / 3) ^ (4 - S.card) := fun S ↦ by
    have hprod_eq : ∀ x ∈ (Finset.univ.filter Function.Injective).filter (fun x ↦ block x = S),
        ∏ i : Fin 4, twoBlockDist 7 3 w (x i) =
          (w / 4) ^ S.card * ((1 - w) / 3) ^ (4 - S.card) := fun x hx ↦ by
      have hbx : block x = S := (Finset.mem_filter.mp hx).2
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 4)) (· ∈ S)]
      have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S), twoBlockDist 7 3 w (x i) =
          ∏ _i ∈ Finset.univ.filter (· ∈ S), (w / 4) := Finset.prod_congr rfl fun i hi ↦ by
        have hlt4 : (x i : ℕ) < 7 - 3 := by
          simpa [block] using (hbx ▸ (Finset.mem_filter.mp hi).2 : i ∈ block x)
        simp only [twoBlockDist_apply, hlt4, ↓reduceIte]; norm_num
      have h2 : ∏ i ∈ Finset.univ.filter (· ∉ S), twoBlockDist 7 3 w (x i) =
          ∏ _i ∈ Finset.univ.filter (· ∉ S), ((1 - w) / 3) := Finset.prod_congr rfl fun i hi ↦ by
        have hge4 : ¬ (x i : ℕ) < 7 - 3 := by
          simpa [block] using (hbx ▸ (Finset.mem_filter.mp hi).2 : i ∉ block x)
        simp only [twoBlockDist_apply, hge4, ↓reduceIte]; norm_num
      have hfilt1 : (Finset.univ.filter (· ∈ S)).card = S.card :=
        congrArg Finset.card (by ext i; simp)
      have hfilt2 : (Finset.univ.filter (· ∉ S)).card = 4 - S.card := by
        rw [show Finset.univ.filter (· ∉ S) = Sᶜ by ext i; simp,
          Finset.card_compl, Fintype.card_fin]
      rw [h1, h2, Finset.prod_const, Finset.prod_const, hfilt1, hfilt2]
    rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
    let Lo := {a : Fin 7 // (a : ℕ) < 4}; let Hi := {a : Fin 7 // 4 ≤ (a : ℕ)}
    let e : {x : Fin 4 → Fin 7 // Function.Injective x ∧ block x = S} ≃
        ({i : Fin 4 // i ∈ S} ↪ Lo) × ({i : Fin 4 // i ∉ S} ↪ Hi) :=
      { toFun := fun ⟨x, hx_inj, hbx⟩ ↦
          (⟨fun i ↦ ⟨x i.1, by simpa [block] using (hbx ▸ i.2 : i.1 ∈ block x)⟩,
            fun _ _ h ↦ Subtype.ext (hx_inj (congrArg Subtype.val h))⟩,
           ⟨fun i ↦ ⟨x i.1, by simpa [block, not_lt] using (hbx ▸ i.2 : i.1 ∉ block x)⟩,
            fun _ _ h ↦ Subtype.ext (hx_inj (congrArg Subtype.val h))⟩)
        invFun := fun ⟨f₁, f₂⟩ ↦
          ⟨fun i ↦ if hi : i ∈ S then (f₁ ⟨i, hi⟩).1 else (f₂ ⟨i, hi⟩).1,
           fun i j heq ↦ by
            by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
            · simp only [hi, hj, ↓reduceDIte] at heq
              exact congrArg Subtype.val (f₁.injective (Subtype.ext heq))
            · have h1 := (f₁ ⟨i, hi⟩).2; have h2 := (f₂ ⟨j, hj⟩).2
              simp only [hi, hj, ↓reduceDIte] at heq; omega
            · have h1 := (f₂ ⟨i, hi⟩).2; have h2 := (f₁ ⟨j, hj⟩).2
              simp only [hi, hj, ↓reduceDIte] at heq; omega
            · simp only [hi, hj, ↓reduceDIte] at heq
              exact congrArg Subtype.val (f₂.injective (Subtype.ext heq)),
           by
            ext i; simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp [hi, (f₁ ⟨i, hi⟩).2]
            · simp only [hi, ↓reduceDIte, iff_false, not_lt]; exact (f₂ ⟨i, hi⟩).2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun i ↦ by
          by_cases hi : i ∈ S <;> simp only [hi, ↓reduceDIte] <;> rfl)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext
          (Function.Embedding.ext fun _ ↦ Subtype.ext (by simp))
          (Function.Embedding.ext fun i ↦ Subtype.ext (by simp [i.2])) }
    have hcard_sub : ((Finset.univ.filter Function.Injective).filter (fun x ↦ block x = S)).card =
        Fintype.card {x : Fin 4 → Fin 7 // Function.Injective x ∧ block x = S} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa using hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, by simpa using hx⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hLo : Fintype.card Lo = 4 := (Fintype.card_subtype _).trans (card_filter_lt_sub 7 3)
    have hHi : Fintype.card Hi = 3 := by
      rw [Fintype.card_subtype]; exact card_filter_ge_sub 7 3 (by omega)
    rw [hcard_sub, Fintype.card_congr e, Fintype.card_prod, Fintype.card_embedding_eq,
      Fintype.card_embedding_eq, hLo, hHi, Fintype.card_coe S, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe]; push_cast; ring
  rw [← hfib, Finset.sum_congr rfl fun S _ ↦ hterm_S S] at hdiff
  have hcard_sum : ∑ S : Finset (Fin 4),
        (Nat.descFactorial 4 S.card * Nat.descFactorial 3 (4 - S.card) : ℝ) *
          (w / 4) ^ S.card * ((1 - w) / 3) ^ (4 - S.card) =
      ∑ k ∈ Finset.range 5,
        ((Nat.choose 4 k * Nat.descFactorial 4 k * Nat.descFactorial 3 (4 - k) : ℕ) : ℝ) *
          (w / 4) ^ k * ((1 - w) / 3) ^ (4 - k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 5)
      (g := Finset.card) (fun S _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.univ.filter fun S : Finset (Fin 4) ↦ S.card = k) =
        Finset.univ.powersetCard k := by ext S; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]), Finset.sum_const,
      hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hcard_sum] at hdiff
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hdiff
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hch] at hdiff
  calc gPoly 7 4 3 w = 4 + (gPoly 7 4 3 w - 4) := by ring
    _ = 4 - (8 / 9 : ℝ) * w * (1 - w) ^ 3 - 3 * w ^ 2 * (1 - w) ^ 2 -
        (3 / 2 : ℝ) * w ^ 3 * (1 - w) - (3 / 32 : ℝ) * w ^ 4 := by rw [hdiff]; norm_num; ring

/-- **Counterexample to list-recovery convexity on $[0, (q - \ell)/q]$**: `gPoly 7 4 3` fails
convexity on `[0, 4/7]`, witnessed at
`w₁ = 0, w₂ = 1/10, t = 1/2`. -/
theorem not_convexOn_Icc_threshold_gPoly_7_4_3 :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) (((7 - 3 : ℕ) : ℝ) / 7)) (gPoly 7 4 3) := by
  intro hconv
  have hmid := @hconv.2 (0 : ℝ) ⟨le_rfl, by norm_num⟩ (1 / 10 : ℝ) ⟨by norm_num, by norm_num⟩
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, gPoly_7_4_3_formula] at hmid; norm_num at hmid

/-- **Conditional convexity of $g_{q,L,\ell}$**: when `1 ≤ ℓ < q` and
every `a ∈ countTupleSet q (L - 2)` satisfies `0 ≤ gEllCoeff q ℓ a` (for `2 ≤ L`), `gPoly q L ℓ`
is convex on `[0, 1]`. -/
theorem convexOn_gPoly_of_gEllCoeff_nonneg {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hG : 2 ≤ L → ∀ a ∈ countTupleSet q (L - 2), 0 ≤ gEllCoeff q ℓ a) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) := by
  rcases Nat.lt_trichotomy L 1 with hL0 | rfl | hL2
  · have hL : L = 0 := by omega
    subst hL; rw [gPoly_zero_eq]; exact convexOn_const 0 (convex_Icc _ _)
  · rw [gPoly_one_eq hℓ1 hℓq]; exact convexOn_const 1 (convex_Icc _ _)
  · have hL : 2 ≤ L := hL2
    have hcont : ContDiff ℝ ∞ (gPoly q L ℓ) := contDiff_gPoly q L ℓ
    have hdiff' : Differentiable ℝ (deriv (gPoly q L ℓ)) := by
      simpa using (hcont.iterate_deriv 1).differentiable (by simp)
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) hcont.continuous.continuousOn
      ((hcont.differentiable (by simp)).differentiableOn) hdiff'.differentiableOn ?_
    intro w hw; rw [interior_Icc, Set.mem_Ioo] at hw
    change 0 ≤ deriv (deriv (gPoly q L ℓ)) w
    rw [deriv_deriv_gPoly_eq_ratio hL hℓ1 hℓq hw.1.ne']
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hqℓ_nn : (0 : ℝ) ≤ ((q - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
    refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg L) (sub_nonneg.mpr hL1))
      (pow_nonneg (div_nonneg hw.1.le hqℓ_nn) _)) (Finset.sum_nonneg fun a ha ↦ ?_)
    have hratio_nn : 0 ≤ ((q - ℓ : ℕ) : ℝ) * (1 - w) / ((ℓ : ℝ) * w) :=
      div_nonneg (mul_nonneg hqℓ_nn (sub_nonneg.mpr hw.2.le))
        (mul_nonneg (Nat.cast_nonneg ℓ) hw.1.le)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hratio_nn _)) (hG hL a ha)

private def topSum2Fin4 (b : Fin 4 → ℕ) : ℕ :=
  max (b 0 + b 1) (max (b 0 + b 2) (max (b 0 + b 3)
    (max (b 1 + b 2) (max (b 1 + b 3) (b 2 + b 3)))))

private lemma topSum_2_fin4 (b : Fin 4 → ℕ) : topSum 2 b = topSum2Fin4 b := by
  rw [topSum_def, topSum2Fin4]
  apply le_antisymm
  · refine Finset.sup_le fun S hS ↦ ?_
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_pair hxy]
    fin_cases x <;> fin_cases y <;> simp_all <;> omega
  · have hpair : ∀ x y : Fin 4, x ≠ y → b x + b y ≤
        (Finset.univ.powersetCard 2).sup fun S ↦ ∑ a ∈ S, b a := fun x y hxy ↦ by
      have hmem : ({x, y} : Finset (Fin 4)) ∈ Finset.univ.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
      simpa [Finset.sum_pair hxy] using Finset.le_sup (f := fun S ↦ ∑ a ∈ S, b a) hmem
    exact max_le (hpair 0 1 (by decide)) (max_le (hpair 0 2 (by decide))
      (max_le (hpair 0 3 (by decide)) (max_le (hpair 1 2 (by decide))
      (max_le (hpair 1 3 (by decide)) (hpair 2 3 (by decide))))))

/-- Unconditional non-vacuity witness for `convexOn_gPoly_of_gEllCoeff_nonneg`:
`gPoly 4 3 2` is convex on `[0, 1]`. -/
theorem convexOn_gPoly_4_3_2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (gPoly 4 3 2) := by
  refine convexOn_gPoly_of_gEllCoeff_nonneg (by omega) (by omega) fun _ a ha ↦ ?_
  have ha_sum := mem_countTupleSet.mp ha
  rw [Fin.sum_univ_four] at ha_sum
  have hS1 : (Finset.univ.filter fun i : Fin 4 ↦ (i : ℕ) < 4 - 2) = {0, 1} := by decide
  have hS2 : (Finset.univ.filter fun i : Fin 4 ↦ 4 - 2 ≤ (i : ℕ)) = {2, 3} := by decide
  have hnat : ∀ k : Fin 4,
      2 * (∑ i ∈ ({0, 1} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
        topSum2Fin4 ((Pi.single k 1 : Fin 4 → ℕ) + Pi.single i 1 + Pi.single j 1)) ≤
      (∑ i ∈ ({0, 1} : Finset (Fin 4)), ∑ j ∈ ({0, 1} : Finset (Fin 4)),
        topSum2Fin4 ((Pi.single k 1 : Fin 4 → ℕ) + Pi.single i 1 + Pi.single j 1)) +
      (∑ i ∈ ({2, 3} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
        topSum2Fin4 ((Pi.single k 1 : Fin 4 → ℕ) + Pi.single i 1 + Pi.single j 1)) := by
    decide
  have hk : ∃ k : Fin 4, a = (Pi.single k 1 : Fin 4 → ℕ) := by
    by_cases h0 : a 0 = 1
    · exact ⟨0, by ext i; fin_cases i <;> simp <;> omega⟩
    · by_cases h1 : a 1 = 1
      · exact ⟨1, by ext i; fin_cases i <;> simp <;> omega⟩
      · by_cases h2 : a 2 = 1
        · exact ⟨2, by ext i; fin_cases i <;> simp <;> omega⟩
        · exact ⟨3, by ext i; fin_cases i <;> simp <;> omega⟩
  obtain ⟨k, rfl⟩ := hk
  have hr : (2 : ℝ) * (∑ i ∈ ({0, 1} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
      (topSum 2 ((Pi.single k 1 : Fin 4 → ℕ) + Pi.single i 1 + Pi.single j 1) : ℝ)) ≤
      (∑ i ∈ ({0, 1} : Finset (Fin 4)), ∑ j ∈ ({0, 1} : Finset (Fin 4)),
        (topSum 2 ((Pi.single k 1 : Fin 4 → ℕ) + Pi.single i 1 + Pi.single j 1) : ℝ)) +
      (∑ i ∈ ({2, 3} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
        (topSum 2 ((Pi.single k 1 : Fin 4 → ℕ) + Pi.single i 1 + Pi.single j 1) : ℝ)) := by
    simp_rw [topSum_2_fin4]
    exact_mod_cast hnat k
  rw [gEllCoeff_def, hS1, hS2]
  norm_num at hr ⊢
  linarith

/-- Lower convex envelope $\underline{g}_{q,L,\ell}$ of $g_{q,L,\ell}$ on $[0, 1]$
(`\label{thm:convex-gqll}` replacement). -/
noncomputable def gPolyLowerEnv (q L ℓ : ℕ) (w : ℝ) : ℝ :=
  Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) w

/-- Definitional expansion of `gPolyLowerEnv`. -/
theorem gPolyLowerEnv_def (q L ℓ : ℕ) :
    gPolyLowerEnv q L ℓ = Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) := by rfl

/-- Pointwise expansion of `gPolyLowerEnv`. -/
theorem gPolyLowerEnv_apply (q L ℓ : ℕ) (w : ℝ) :
    gPolyLowerEnv q L ℓ w = Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) w := by rfl

private lemma bddBelow_gPoly_Icc (q L ℓ : ℕ) :
    BddBelow (gPoly q L ℓ '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (contDiff_gPoly q L ℓ).continuous).bddBelow

/-- Unconditional convexity of `gPolyLowerEnv q L ℓ` on `[0, 1]`. -/
theorem convexOn_gPolyLowerEnv (q L ℓ : ℕ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (gPolyLowerEnv q L ℓ) := by
  have hc := Convex.convexOn_convexEnvelopeOf (bddBelow_gPoly_Icc q L ℓ)
  rwa [(convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq] at hc

/-- `gPolyLowerEnv q L ℓ w ≤ gPoly q L ℓ w` for all `w ∈ [0, 1]`. -/
theorem gPolyLowerEnv_le_gPoly (q L ℓ : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    gPolyLowerEnv q L ℓ w ≤ gPoly q L ℓ w :=
  Convex.convexEnvelopeOf_le_of_mem (bddBelow_gPoly_Icc q L ℓ) hw

/-- `gPolyLowerEnv q L ℓ` is the exact convex envelope of `gPoly q L ℓ` on `[0, 1]`. -/
theorem isConvexEnvelopeOn_gPolyLowerEnv (q L ℓ : ℕ) :
    Convex.IsConvexEnvelopeOn (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) (gPolyLowerEnv q L ℓ) :=
  (Convex.isConvexEnvelopeOf_of_convex (convex_Icc (0 : ℝ) 1)).mp
    (Convex.isConvexEnvelopeOf_convexEnvelopeOf (bddBelow_gPoly_Icc q L ℓ))

/-- Global minimum bound: `gPoly q L ℓ ((q - ℓ)/q) ≤ gPolyLowerEnv q L ℓ w` for all `w ∈ [0, 1]`
(`1 ≤ ℓ < q`). -/
theorem gPoly_threshold_le_gPolyLowerEnv {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q) ≤ gPolyLowerEnv q L ℓ w := by
  have hmin : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ)
      (fun _ ↦ gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q)) :=
    Convex.IsConvexMinorantOf.const fun _ hy ↦ gPoly_threshold_le hℓ1 hℓq hy
  exact Convex.le_convexEnvelopeOf_of_mem hmin
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq.symm ▸ hw)

/-- Exact threshold equality: `gPolyLowerEnv q L ℓ ((q - ℓ)/q) = gPoly q L ℓ ((q - ℓ)/q)`
(`1 ≤ ℓ < q`). -/
theorem gPolyLowerEnv_threshold_eq {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    gPolyLowerEnv q L ℓ (((q - ℓ : ℕ) : ℝ) / q) = gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q) :=
  le_antisymm (gPolyLowerEnv_le_gPoly q L ℓ (threshold_mem_Icc hℓq))
    (gPoly_threshold_le_gPolyLowerEnv hℓ1 hℓq (threshold_mem_Icc hℓq))

/-- `gPolyLowerEnv q L ℓ` is non-increasing on `[0, (q - ℓ)/q]` for `1 ≤ ℓ < q`. -/
theorem antitoneOn_gPolyLowerEnv (q L ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    AntitoneOn (gPolyLowerEnv q L ℓ) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  have hw₀ := threshold_mem_Icc hℓq
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu.2 with hu_eq | hu_lt
  · rw [le_antisymm huv (hu_eq ▸ hv.2)]
  let t : ℝ := (v - u) / (((q - ℓ : ℕ) : ℝ) / q - u)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr huv) (sub_pos.mpr hu_lt).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hu_lt)).mpr (sub_le_sub_right hv.2 u)
  have hv_eq : (1 - t) * u + t * (((q - ℓ : ℕ) : ℝ) / q) = v := by
    dsimp only [t]; field_simp [(sub_pos.mpr hu_lt).ne']; ring
  have hcv := (convexOn_gPolyLowerEnv q L ℓ).2 ⟨hu.1, hu.2.trans hw₀.2⟩ hw₀
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hcv; rw [hv_eq] at hcv
  have hw₀_le : gPolyLowerEnv q L ℓ (((q - ℓ : ℕ) : ℝ) / q) ≤ gPolyLowerEnv q L ℓ u := by
    rw [gPolyLowerEnv_threshold_eq hℓ1 hℓq]
    exact gPoly_threshold_le_gPolyLowerEnv hℓ1 hℓq ⟨hu.1, hu.2.trans hw₀.2⟩
  nlinarith

/-- `gPolyLowerEnv q L ℓ` is non-decreasing on `[(q - ℓ)/q, 1]` for `1 ≤ ℓ < q`. -/
theorem monotoneOn_gPolyLowerEnv (q L ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    MonotoneOn (gPolyLowerEnv q L ℓ) (Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1) := by
  have hw₀ := threshold_mem_Icc hℓq
  intro u hu v hv huv
  rcases eq_or_lt_of_le hv.1 with hv_eq | hv_lt
  · rw [le_antisymm huv (hv_eq ▸ hu.1)]
  let t : ℝ := (v - u) / (v - ((q - ℓ : ℕ) : ℝ) / q)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr huv) (sub_pos.mpr hv_lt).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hv_lt)).mpr (sub_le_sub_left hu.1 v)
  have hu_eq : t * (((q - ℓ : ℕ) : ℝ) / q) + (1 - t) * v = u := by
    dsimp only [t]; field_simp [(sub_pos.mpr hv_lt).ne']; ring
  have hcv := (convexOn_gPolyLowerEnv q L ℓ).2 hw₀ ⟨hw₀.1.trans hv.1, hv.2⟩
    ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hcv; rw [hu_eq] at hcv
  have hw₀_le : gPolyLowerEnv q L ℓ (((q - ℓ : ℕ) : ℝ) / q) ≤ gPolyLowerEnv q L ℓ v := by
    rw [gPolyLowerEnv_threshold_eq hℓ1 hℓq]
    exact gPoly_threshold_le_gPolyLowerEnv hℓ1 hℓq ⟨hw₀.1.trans hv.1, hv.2⟩
  nlinarith

private lemma lip_sub_of_pair_le {f g : ℝ → ℝ} {K u v w₀ w₁ p₀ p₁ : ℝ}
    (hg_conv : ConvexOn ℝ (Set.Icc 0 1) g)
    (hg_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ f x)
    (hf_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ K * |x - y|)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp01 : p₀ ≤ p₁) (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hw_sum : w₀ + w₁ = 1)
    (hv_eq : w₀ * p₀ + w₁ * p₁ = v) (hgv_eq : w₀ * f p₀ + w₁ * f p₁ = g v) (hvu : v ≤ u) :
    g u - g v ≤ K * (u - v) := by
  have hw_id : ∀ z : ℝ, w₀ * z + w₁ * z = z := fun z ↦ by rw [← add_mul, hw_sum, one_mul]
  have hpv₁_eq : p₁ - v = w₀ * (p₁ - p₀) := by
    calc p₁ - v = (w₀ * p₁ + w₁ * p₁) - (w₀ * p₀ + w₁ * p₁) := by rw [hw_id, hv_eq]
      _ = w₀ * (p₁ - p₀) := by ring
  have hpv₀ : p₀ ≤ v := by
    have h : v - p₀ = w₁ * (p₁ - p₀) := by
      calc v - p₀ = (w₀ * p₀ + w₁ * p₁) - (w₀ * p₀ + w₁ * p₀) := by rw [hv_eq, hw_id]
        _ = w₁ * (p₁ - p₀) := by ring
    nlinarith [mul_nonneg hw1 (sub_nonneg.mpr hp01)]
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp₀.1.trans hpv₀, (by nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hp01)] : v ≤ p₁).trans hp₁.2⟩
  by_cases hup : u ≤ p₁
  · rcases eq_or_lt_of_le hvu with rfl | _
    · simp
    have hvp₁ : 0 < p₁ - v := by linarith
    let t : ℝ := (u - v) / (p₁ - v)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvu) hvp₁.le
    have ht1 : t ≤ 1 := (div_le_one hvp₁).mpr (sub_le_sub_right hup v)
    have hu_eq : (1 - t) * v + t * p₁ = u := by dsimp only [t]; field_simp [hvp₁.ne']; ring
    have hcv := hg_conv.2 hv_mem hp₁ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hu_eq] at hcv
    have hfp1_sub : f p₁ - g v = w₀ * (f p₁ - f p₀) := by
      calc f p₁ - g v = (w₀ * f p₁ + w₁ * f p₁) - (w₀ * f p₀ + w₁ * f p₁) := by
            rw [hw_id, hgv_eq]
        _ = w₀ * (f p₁ - f p₀) := by ring
    have hfp01 : |f p₁ - f p₀| ≤ K * (p₁ - p₀) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hp01)] using hf_lip p₁ hp₁ p₀ hp₀
    have hdiff1 : f p₁ - g v ≤ w₀ * (K * (p₁ - p₀)) := by
      rw [hfp1_sub]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hfp01) hw0
    calc g u - g v ≤ (1 - t) * g v + t * g p₁ - g v := by linarith
      _ ≤ (1 - t) * g v + t * f p₁ - g v := by
          linarith [mul_le_mul_of_nonneg_left (hg_le p₁ hp₁) ht0]
      _ = t * (f p₁ - g v) := by ring
      _ ≤ t * (w₀ * (K * (p₁ - p₀))) := mul_le_mul_of_nonneg_left hdiff1 ht0
      _ = K * (t * (p₁ - v)) := by rw [hpv₁_eq]; ring
      _ = K * (u - v) := by dsimp only [t]; rw [div_mul_cancel₀ _ hvp₁.ne']
  · push Not at hup
    have hfp_u0 : f u - f p₀ ≤ K * (u - p₀) :=
      ((le_abs_self _).trans (hf_lip u hu p₀ hp₀)).trans_eq (by rw [abs_of_nonneg (by linarith)])
    have hfp_u1 : f u - f p₁ ≤ K * (u - p₁) :=
      ((le_abs_self _).trans (hf_lip u hu p₁ hp₁)).trans_eq (by rw [abs_of_nonneg (by linarith)])
    calc g u - g v ≤ f u - (w₀ * f p₀ + w₁ * f p₁) := by linarith [hg_le u hu, hgv_eq]
      _ = (w₀ * f u + w₁ * f u) - (w₀ * f p₀ + w₁ * f p₁) := by rw [hw_id]
      _ = w₀ * (f u - f p₀) + w₁ * (f u - f p₁) := by ring
      _ ≤ w₀ * (K * (u - p₀)) + w₁ * (K * (u - p₁)) := add_le_add
          (mul_le_mul_of_nonneg_left hfp_u0 hw0) (mul_le_mul_of_nonneg_left hfp_u1 hw1)
      _ = K * ((w₀ * u + w₁ * u) - (w₀ * p₀ + w₁ * p₁)) := by ring
      _ = K * (u - v) := by rw [hw_id, hv_eq]

private lemma lip_sub_of_pair {f g : ℝ → ℝ} {K u v w₀ w₁ p₀ p₁ : ℝ}
    (hg_conv : ConvexOn ℝ (Set.Icc 0 1) g)
    (hg_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ f x)
    (hf_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ K * |x - y|)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp01 : p₀ ≤ p₁) (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hw_sum : w₀ + w₁ = 1)
    (hv_eq : w₀ * p₀ + w₁ * p₁ = v) (hgv_eq : w₀ * f p₀ + w₁ * f p₁ = g v) :
    g u - g v ≤ K * |u - v| := by
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact lip_sub_of_pair_le hg_conv hg_le hf_lip hu hp₀ hp₁ hp01 hw0 hw1 hw_sum hv_eq hgv_eq hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    have hflip : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 → 1 - z ∈ Set.Icc (0 : ℝ) 1 :=
      fun hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hg_conv' : ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ g (1 - x)) := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hcv := hg_conv.2 (hflip hx) (hflip hy) ha hb hab
      simp only [smul_eq_mul] at hcv ⊢
      rwa [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by
        calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
          _ = a * (1 - x) + b * (1 - y) := by ring]
    have hf_lip' : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |f (1 - x) - f (1 - y)| ≤ K * |x - y| := fun x hx y hy ↦
      (hf_lip (1 - x) (hflip hx) (1 - y) (hflip hy)).trans_eq
        (by rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg])
    have hv_eq' : w₁ * (1 - p₁) + w₀ * (1 - p₀) = 1 - v := by
      calc w₁ * (1 - p₁) + w₀ * (1 - p₀) = (w₀ + w₁) - (w₀ * p₀ + w₁ * p₁) := by ring
        _ = 1 - v := by rw [hw_sum, hv_eq]
    have h := lip_sub_of_pair_le hg_conv' (fun _ hx ↦ hg_le _ (hflip hx)) hf_lip'
      (hflip hu) (hflip hp₁) (hflip hp₀) (by linarith) hw1 hw0 (by linarith) hv_eq'
      (by simp only [sub_sub_cancel]; linarith [hgv_eq]) (by linarith)
    simp only [sub_sub_cancel] at h; linarith

private lemma gPolyLowerEnv_sub_le (q L ℓ : ℕ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    gPolyLowerEnv q L ℓ u - gPolyLowerEnv q L ℓ v ≤ lipConstG q L ℓ * |u - v| := by
  have hv_hull : v ∈ convexHull ℝ (Set.Icc (0 : ℝ) 1) := by
    rw [(convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq]; exact hv
  obtain ⟨w, p, hw0, hw1, hpS, hcomb, hval⟩ := Convex.exists_caratheodory_convexEnvelopeOf
    isCompact_Icc (contDiff_gPoly q L ℓ).continuous.continuousOn.lowerSemicontinuousOn hv_hull
  let e : Fin 2 ≃ Fin (Module.finrank ℝ ℝ + 1) := finCongr (by rw [Module.finrank_self])
  have hw_sum : w (e 0) + w (e 1) = 1 := by
    have hsum := Fintype.sum_equiv e (fun i ↦ w (e i)) w (fun _ ↦ rfl)
    rw [Fin.sum_univ_two] at hsum; exact hsum.trans hw1
  have hv_eq : w (e 0) * p (e 0) + w (e 1) * p (e 1) = v := by
    have hsum := Fintype.sum_equiv e (fun i ↦ w (e i) • p (e i)) (fun j ↦ w j • p j) (fun _ ↦ rfl)
    rw [Fin.sum_univ_two] at hsum; simpa [smul_eq_mul] using hsum.trans hcomb
  have hgv_eq : w (e 0) * gPoly q L ℓ (p (e 0)) + w (e 1) * gPoly q L ℓ (p (e 1)) =
      gPolyLowerEnv q L ℓ v := by
    have hsum := Fintype.sum_equiv e (fun i ↦ w (e i) * gPoly q L ℓ (p (e i)))
      (fun j ↦ w j * gPoly q L ℓ (p j)) (fun _ ↦ rfl)
    rw [Fin.sum_univ_two] at hsum
    exact hsum.trans (hval.trans (gPolyLowerEnv_apply q L ℓ v).symm)
  have hpair : ∀ {a b wa wb : Fin (Module.finrank ℝ ℝ + 1)},
      p a ≤ p b → w a + w b = 1 → w a * p a + w b * p b = v →
      w a * gPoly q L ℓ (p a) + w b * gPoly q L ℓ (p b) = gPolyLowerEnv q L ℓ v →
      gPolyLowerEnv q L ℓ u - gPolyLowerEnv q L ℓ v ≤ lipConstG q L ℓ * |u - v| :=
    fun {a b _ _} hab hs hv' hgv' ↦ lip_sub_of_pair (convexOn_gPolyLowerEnv q L ℓ)
      (fun _ hx ↦ gPolyLowerEnv_le_gPoly q L ℓ hx)
      (fun _ hx _ hy ↦ abs_gPoly_sub_le_lipConstG q L ℓ hx hy)
      hu (hpS a) (hpS b) hab (hw0 a) (hw0 b) hs hv' hgv'
  rcases le_total (p (e 0)) (p (e 1)) with hp01 | hp10
  · exact hpair (wa := e 0) (wb := e 1) hp01 hw_sum hv_eq hgv_eq
  · exact hpair (wa := e 1) (wb := e 0) hp10 (by linarith) (by linarith) (by linarith)

/-- **Lipschitz continuity of the lower convex envelope**: for all `q L ℓ : ℕ` and
`u, v ∈ [0, 1]`, `gPolyLowerEnv q L ℓ` is `lipConstG q L ℓ`-Lipschitz. -/
theorem abs_gPolyLowerEnv_sub_le_lipConstG (q L ℓ : ℕ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |gPolyLowerEnv q L ℓ u - gPolyLowerEnv q L ℓ v| ≤ lipConstG q L ℓ * |u - v| := by
  rw [abs_sub_le_iff]
  exact ⟨gPolyLowerEnv_sub_le q L ℓ hu hv,
    by rw [abs_sub_comm]; exact gPolyLowerEnv_sub_le q L ℓ hv hu⟩

/-- For `ℓ = 1` and `2 ≤ q`, `gPolyLowerEnv q L 1` agrees identically with `gPoly q L 1`
(and hence `gQL q L`) on `[0, (q - 1)/q]`. -/
theorem gPolyLowerEnv_one_eq_gPoly_of_le_threshold {q L : ℕ} (hq : 2 ≤ q) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q)) :
    gPolyLowerEnv q L 1 w = gPoly q L 1 w := by
  let w₀ : ℝ := ((q - 1 : ℕ) : ℝ) / q
  have hw₀ := threshold_mem_Icc (by omega : 1 < q)
  have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hw₀.2⟩
  let h : ℝ → ℝ := fun t ↦ gPoly q L 1 (min t w₀)
  have hmin_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, min t w₀ ∈ Set.Icc (0 : ℝ) w₀ := fun t ht ↦
    ⟨le_min ht.1 hw₀.1, min_le_right t w₀⟩
  have h_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb_mem := convex_Icc (0 : ℝ) w₀ (hmin_mem x hx) (hmin_mem y hy) ha hb hab
    have hmin_ge : a * min x w₀ + b * min y w₀ ≤ min (a * x + b * y) w₀ := le_min
      (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) hcomb_mem.2
    have hanti := antitoneOn_gPoly q L 1 le_rfl (by omega) hcomb_mem
      (hmin_mem (a * x + b * y) (convex_Icc (0 : ℝ) 1 hx hy ha hb hab)) hmin_ge
    have hconv_g := convexOn_gQL q L hq; rw [funext (gQL_def q L)] at hconv_g
    have hcv := hconv_g.2 (hmin_mem x hx) (hmin_mem y hy) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢; exact hanti.trans hcv
  have h_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ gPoly q L 1 t := fun t ht ↦ by
    dsimp only [h]
    rcases le_total t w₀ with htw | hwt
    · rw [min_eq_left htw]
    · rw [min_eq_right hwt]; exact gPoly_threshold_le le_rfl (by omega) ht
  have hminor : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) (gPoly q L 1) h :=
    (Convex.isConvexMinorantOf_of_convex (convex_Icc (0 : ℝ) 1)).mpr
      ((Convex.isConvexMinorantOn_def (Set.Icc (0 : ℝ) 1) (gPoly q L 1) h).mpr ⟨h_conv, h_le⟩)
  have hle_env := Convex.le_convexEnvelopeOf_of_mem hminor
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq.symm ▸ hw_Icc)
  rw [← gPolyLowerEnv_apply] at hle_env
  have hhw : h w = gPoly q L 1 w := by dsimp only [h]; rw [min_eq_left hw.2]
  rw [hhw] at hle_env; exact le_antisymm (gPolyLowerEnv_le_gPoly q L 1 hw_Icc) hle_env

/-- List-decoding form of `gPolyLowerEnv_one_eq_gPoly_of_le_threshold`. -/
theorem gPolyLowerEnv_one_eq_gQL_of_le_threshold {q L : ℕ} (hq : 2 ≤ q) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q)) :
    gPolyLowerEnv q L 1 w = gQL q L w :=
  (gPolyLowerEnv_one_eq_gPoly_of_le_threshold hq hw).trans (gQL_eq_gPoly q L w).symm

/-- Concave upper threshold surrogate $1 - \frac{1}{L}\underline{g}_{q,L,\ell}(w)$ obtained from
the lower convex envelope `gPolyLowerEnv`. -/
noncomputable def thresholdUpperFun (q ℓ L : ℕ) (w : ℝ) : ℝ :=
  1 - gPolyLowerEnv q L ℓ w / L

/-- Definitional expansion of `thresholdUpperFun`. -/
theorem thresholdUpperFun_def (q ℓ L : ℕ) (w : ℝ) :
    thresholdUpperFun q ℓ L w = 1 - gPolyLowerEnv q L ℓ w / L := by rfl

/-- `thresholdUpperFun q ℓ L` is concave on `[0, 1]`. -/
theorem concaveOn_thresholdUpperFun (q ℓ L : ℕ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (thresholdUpperFun q ℓ L) := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ((1 / (L : ℝ)) • gPolyLowerEnv q L ℓ) :=
    (convexOn_gPolyLowerEnv q L ℓ).smul (div_nonneg zero_le_one (Nat.cast_nonneg L))
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      ((fun _ ↦ (1 : ℝ)) + -((1 / (L : ℝ)) • gPolyLowerEnv q L ℓ)) :=
    (concaveOn_const (1 : ℝ) (convex_Icc (0 : ℝ) 1)).add hconv.neg
  refine hconc.congr fun w _ ↦ ?_
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, thresholdUpperFun_def]; ring

/-- `thresholdFun q ℓ L w ≤ thresholdUpperFun q ℓ L w` for all `w ∈ [0, 1]`. -/
theorem thresholdFun_le_thresholdUpperFun (q ℓ L : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    thresholdFun q ℓ L w ≤ thresholdUpperFun q ℓ L w := by
  rw [thresholdFun_def, thresholdUpperFun_def]; gcongr; exact gPolyLowerEnv_le_gPoly q L ℓ hw

/-- Exact threshold match: `thresholdUpperFun q ℓ L ((q - ℓ)/q) = thresholdVal q ℓ L`
(`1 ≤ ℓ < q`). -/
theorem thresholdUpperVal_eq {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    thresholdUpperFun q ℓ L (((q - ℓ : ℕ) : ℝ) / q) = thresholdVal q ℓ L := by
  rw [thresholdUpperFun_def, gPolyLowerEnv_threshold_eq hℓ1 hℓq,
    thresholdVal_def, thresholdFun_def]

/-- `thresholdUpperFun q ℓ L w ≤ thresholdVal q ℓ L` for all `w ∈ [0, 1]` (`1 ≤ ℓ < q`). -/
theorem thresholdUpperFun_le_thresholdVal {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    thresholdUpperFun q ℓ L w ≤ thresholdVal q ℓ L := by
  rw [thresholdUpperFun_def, thresholdVal_def, thresholdFun_def]
  gcongr; exact gPoly_threshold_le_gPolyLowerEnv hℓ1 hℓq hw

/-- `thresholdUpperFun q ℓ L` is non-decreasing on `[0, (q - ℓ)/q]` for `1 ≤ ℓ < q`. -/
theorem monotoneOn_thresholdUpperFun (q ℓ L : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    MonotoneOn (thresholdUpperFun q ℓ L) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  intro u hu v hv huv; simp only [thresholdUpperFun_def]; gcongr
  exact antitoneOn_gPolyLowerEnv q L ℓ hℓ1 hℓq hu hv huv

/-- `thresholdUpperFun q ℓ L` is non-increasing on `[(q - ℓ)/q, 1]` for `1 ≤ ℓ < q`. -/
theorem antitoneOn_thresholdUpperFun (q ℓ L : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    AntitoneOn (thresholdUpperFun q ℓ L) (Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1) := by
  intro u hu v hv huv; simp only [thresholdUpperFun_def]; gcongr
  exact monotoneOn_gPolyLowerEnv q L ℓ hℓ1 hℓq hu hv huv

/-- For `ℓ = 1` and `2 ≤ q`, `thresholdUpperFun q 1 L` equals `thresholdFun q 1 L` on
`[0, (q - 1)/q]`. -/
theorem thresholdUpperFun_one_eq_thresholdFun {q L : ℕ} (hq : 2 ≤ q) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q)) :
    thresholdUpperFun q 1 L w = thresholdFun q 1 L w := by
  rw [thresholdUpperFun_def, thresholdFun_def, gPolyLowerEnv_one_eq_gPoly_of_le_threshold hq hw]

end ListRecoveryConvexity

end Papers.arxiv_2210_07754
