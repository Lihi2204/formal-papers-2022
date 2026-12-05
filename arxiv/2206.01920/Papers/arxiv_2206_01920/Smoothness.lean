module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Prasad, S. Verma, "Fractal
   Interpolation Function On Products of the Sierpi\'nski Gaskets", arXiv:2206.01920,
   https://arxiv.org/abs/2206.01920, DOI: https://doi.org/10.1016/j.chaos.2022.112988. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2206_01920.IteratedExpansion
public import Papers.arxiv_2206_01920.ReadBajraktarevicFIF

/-!
# Smoothness and Hölder Regularity of Fractal Interpolation Functions on $SG(p) \times SG(q)$

This module establishes the $m$-block iterated functional expansion and three-regime Hölder
continuity theory for fractal interpolation functions on $SG(p) \times SG(q) \subseteq \mathbb{R}^2
\times \mathbb{R}^2$, together with explicit counterexamples witnessing two index/exponent statement
discrepancies:

1. **Iterated block-word expansion and shift-index sharpness**: `prodFIF_concatWordBlocks_eq` and
   `counterexample_smoothlem_shift_index`.
2. **Hölder and critical scaling exponents**: `minAlphaHolderExp`, `fifHolderExp`, and
   `fifCriticalExp`.
3. **Three-regime Hölder regularity and supercritical bound sharpness**: subcritical, critical, and
   supercritical Hölder theorems (`exists_holderOnWith_prodFIF_of_lt`, `..._of_eq`, `..._of_gt`,
   `..._critical_of_lt`, `..._of_le_shifted_bound`) and `counterexample_holder_case3_nonpos_bound`.

## Main declarations

- `Papers.arxiv_2206_01920.prodFIF_concatWordBlocks_eq`,
  `Papers.arxiv_2206_01920.counterexample_smoothlem_shift_index`
- `Papers.arxiv_2206_01920.minAlphaHolderExp`, `Papers.arxiv_2206_01920.fifHolderExp`,
  `Papers.arxiv_2206_01920.fifCriticalExp`, `Papers.arxiv_2206_01920.rpow_fifCriticalExp`
- `Papers.arxiv_2206_01920.exists_holderOnWith_prodFIF_of_lt`,
  `Papers.arxiv_2206_01920.exists_holderOnWith_prodFIF_of_eq`,
  `Papers.arxiv_2206_01920.exists_mu_holderOnWith_prodFIF_of_eq`,
  `Papers.arxiv_2206_01920.exists_holderOnWith_prodFIF_of_gt_lt_min`,
  `Papers.arxiv_2206_01920.exists_lambda_holderOnWith_prodFIF_of_gt`,
  `Papers.arxiv_2206_01920.exists_holderOnWith_prodFIF_critical_of_lt`,
  `Papers.arxiv_2206_01920.exists_holderOnWith_prodFIF_of_le_shifted_bound`,
  `Papers.arxiv_2206_01920.counterexample_holder_case3_nonpos_bound`

## Source correspondence

Formalizes Section `sec:sm` (`\label{sec:sm}`, lines 208–345) of `arXiv:2206.01920v1`
(`main.tex`), generalizing $\|(t, s) - (t', s')\|_2 \le 1$ (line 210)
to arbitrary equilateral triangles of side lengths $\ell_1, \ell_2 > 0$:
- `\label{Smoothlem}` (lines 216–236): `prodFIF_concatWordBlocks_eq`,
  `counterexample_smoothlem_shift_index`.
- `\label{Holder}` (lines 244–345): `minAlphaHolderExp`, `fifHolderExp`, `fifCriticalExp`,
  `exists_holderOnWith_prodFIF_of_lt`, `exists_holderOnWith_prodFIF_of_eq`,
  `exists_mu_holderOnWith_prodFIF_of_eq`, `exists_holderOnWith_prodFIF_of_gt_lt_min`,
  `exists_lambda_holderOnWith_prodFIF_of_gt`, `exists_holderOnWith_prodFIF_critical_of_lt`,
  `exists_holderOnWith_prodFIF_of_le_shifted_bound`, `counterexample_holder_case3_nonpos_bound`.

## Formalization Notes

Section `sec:sm` of `arXiv:2206.01920v1` (`main.tex`) contains two statement discrepancies:
1. `\label{Smoothlem}` (line 226; also lines 263, 288–291, 297–298) evaluates
   $h_{\boldsymbol{\omega}_r\boldsymbol{\eta}_r}$ at $\sigma^{r-1}$ rather than $\sigma^r$ (and line
   215 restricts $\sigma^k$ to $1 \le k \le m - 1$ while line 233 gives the affine formula for
   $0 \le k \le m$, with typo $b_{\boldsymbol{\omega}_{k+l}}$ for $b_{\boldsymbol{\eta}_{k+l}}$).
   Iterating the functional equation evaluates $h_{\boldsymbol{\omega}_r\boldsymbol{\eta}_r}$ at
   $\sigma^r$ (`r.1 + 1` in $0$-based indexing, `prodFIF_concatWordBlocks_eq`), and
   `counterexample_smoothlem_shift_index` shows both readings of $\sigma^{r-1}$ disagree with $f$.
2. `\label{Holder}` Case (3) (lines 249, 342) bounds $(a^{-k})^s \le a^{-k}$ (lines 299, 307),
   yielding $0 < \lambda \le s - 1 + \frac{\ln \|\alpha\|_\infty}{\ln a}$, which is negative when
   $s + \frac{\ln \|\alpha\|_\infty}{\ln a} < 1$ (`counterexample_holder_case3_nonpos_bound`).
   Retaining exact $s$-powers yields $\beta$-Hölder continuity for all
   $0 < \beta < \min\{s, \frac{\ln \|\alpha\|_\infty}{\ln a}\}$ (and at
   $\frac{\ln \|\alpha\|_\infty}{\ln a}$ when $\frac{\ln \|\alpha\|_\infty}{\ln a} < s$).
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section IteratedFIFExpansion

open Set

private lemma prodShiftMap_succ (p q : Fin 3 → Plane) (k : ℕ) {N m : ℕ}
    (ωs ηs : Fin (m + 1) → WordN N) (u : PlaneProd) :
    prodShiftMap p q (k + 1) ωs ηs u =
      prodShiftMap p q k (shiftWordTuple ωs) (shiftWordTuple ηs) u := by
  rw [prodShiftMap_apply, prodShiftMap_apply, shiftWordBlocks_succ_succ, shiftWordBlocks_succ_succ]

/-- Iterated $m$-block functional expansion of `Papers.arxiv_2206_01920.prodFIF` along shifted
product contractions: for any $m$-tuples $\boldsymbol{\omega}, \boldsymbol{\eta} : \mathrm{Fin}\,m$
$\to \mathrm{WordN}\,N$ and $u \in SG(p) \times SG(q)$, $f(L_{\boldsymbol{\omega}_0 \cdots
\boldsymbol{\omega}_{m-1}}(u_1), K_{\boldsymbol{\eta}_0 \cdots \boldsymbol{\eta}_{m-1}}(u_2))$
expands as the full scaling product against $f(u)$ plus the prefix-weighted sum of
$h_{\boldsymbol{\omega}_r\boldsymbol{\eta}_r}$ evaluated at shift index $r + 1$. -/
theorem prodFIF_concatWordBlocks_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {m : ℕ} (ωs ηs : Fin m → WordN N)
    {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    prodFIF hp hq hadm (prodWordMap p q (concatWordBlocks ωs) (concatWordBlocks ηs) u) =
      (∏ k : Fin m, α (ωs k) (ηs k) (prodShiftMap p q (k.1 + 1) ωs ηs u)) *
        prodFIF hp hq hadm u +
      ∑ r : Fin m, (∏ k : Fin r.1, α (ωs ⟨k.1, k.2.trans r.2⟩) (ηs ⟨k.1, k.2.trans r.2⟩)
        (prodShiftMap p q (k.1 + 1) ωs ηs u)) * h (ωs r) (ηs r)
        (prodShiftMap p q (r.1 + 1) ωs ηs u) := by
  induction m with
  | zero =>
    rw [concatWordBlocks_zero, concatWordBlocks_zero, prodWordMap_apply, wordGasketMap_nil,
      wordGasketMap_nil, id_eq, id_eq, mkPlaneProd_eta]; simp
  | succ m ih =>
    have hv_mem := prodShiftMap_mem_sierpinskiProd p q 1 ωs ηs hu
    have hstep0 : prodWordMap p q (concatWordBlocks ωs) (concatWordBlocks ηs) u =
        prodWordMap p q (ωs 0).1 (ηs 0).1 (prodShiftMap p q 1 ωs ηs u) := by
      rw [← prodShiftMap_zero]; exact prodShiftMap_step p q ωs ηs 0 u
    have hv_eq : prodShiftMap p q 1 ωs ηs u = prodWordMap p q
        (concatWordBlocks (shiftWordTuple ωs)) (concatWordBlocks (shiftWordTuple ηs)) u := by
      rw [prodShiftMap_succ, prodShiftMap_zero]
    rw [hstep0, prodFIF_prodWordMap_eq hp hq hadm (ωs 0) (ηs 0) hv_mem]
    have hrec := ih (shiftWordTuple ωs) (shiftWordTuple ηs)
    rw [← hv_eq] at hrec; rw [hrec, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hzero_term : (∏ k : Fin (0 : Fin (m + 1)).1,
        α (ωs ⟨k.1, k.2.trans (0 : Fin (m + 1)).2⟩) (ηs ⟨k.1, k.2.trans (0 : Fin (m + 1)).2⟩)
          (prodShiftMap p q (k.1 + 1) ωs ηs u)) *
        h (ωs 0) (ηs 0) (prodShiftMap p q ((0 : Fin (m + 1)).1 + 1) ωs ηs u) =
        h (ωs 0) (ηs 0) (prodShiftMap p q 1 ωs ηs u) := by
      change (∏ k : Fin 0, _) * h (ωs 0) (ηs 0) (prodShiftMap p q 1 ωs ηs u) = _
      rw [Fin.prod_univ_zero, one_mul]
    rw [hzero_term]; simp only [Fin.val_zero, zero_add, Fin.val_succ]
    have hprod_tail :
        (∏ k : Fin m, α (ωs k.succ) (ηs k.succ) (prodShiftMap p q (k.1 + 1 + 1) ωs ηs u)) =
          ∏ k : Fin m, α (shiftWordTuple ωs k) (shiftWordTuple ηs k)
            (prodShiftMap p q (k.1 + 1) (shiftWordTuple ωs) (shiftWordTuple ηs) u) :=
      Finset.prod_congr rfl fun _ _ ↦ by
        rw [shiftWordTuple_apply, shiftWordTuple_apply, prodShiftMap_succ]
    have hsum_tail :
        (∑ j : Fin m, (∏ k : Fin (j.1 + 1), α (ωs ⟨k.1, k.2.trans j.succ.2⟩)
            (ηs ⟨k.1, k.2.trans j.succ.2⟩) (prodShiftMap p q (k.1 + 1) ωs ηs u)) *
          h (ωs j.succ) (ηs j.succ) (prodShiftMap p q (j.1 + 1 + 1) ωs ηs u)) =
        α (ωs 0) (ηs 0) (prodShiftMap p q 1 ωs ηs u) * ∑ j : Fin m,
          (∏ k : Fin j.1, α (shiftWordTuple ωs ⟨k.1, k.2.trans j.2⟩)
            (shiftWordTuple ηs ⟨k.1, k.2.trans j.2⟩)
            (prodShiftMap p q (k.1 + 1) (shiftWordTuple ωs) (shiftWordTuple ηs) u)) *
          h (shiftWordTuple ωs j) (shiftWordTuple ηs j)
            (prodShiftMap p q (j.1 + 1) (shiftWordTuple ωs) (shiftWordTuple ηs) u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.prod_univ_succ]
      rw [show (⟨(0 : Fin (j.1 + 1)).1, (0 : Fin (j.1 + 1)).2.trans j.succ.2⟩ : Fin (m + 1)) = 0
          from rfl, show (0 : Fin (j.1 + 1)).1 + 1 = 1 from rfl,
        prodShiftMap_succ p q (j.1 + 1) ωs ηs u, shiftWordTuple_apply, shiftWordTuple_apply]
      have hinner : (∏ k : Fin j.1, α (ωs ⟨k.succ.1, k.succ.2.trans j.succ.2⟩)
            (ηs ⟨k.succ.1, k.succ.2.trans j.succ.2⟩) (prodShiftMap p q (k.succ.1 + 1) ωs ηs u)) =
          ∏ k : Fin j.1, α (shiftWordTuple ωs ⟨k.1, k.2.trans j.2⟩)
            (shiftWordTuple ηs ⟨k.1, k.2.trans j.2⟩)
            (prodShiftMap p q (k.1 + 1) (shiftWordTuple ωs) (shiftWordTuple ηs) u) :=
        Finset.prod_congr rfl fun _ _ ↦ by
          simp only [Fin.val_succ, shiftWordTuple_apply]; rw [prodShiftMap_succ]; rfl
      rw [hinner]; ring
    rw [hprod_tail, hsum_tail]; ring

/-- Sharpness of the shift index $r + 1$ in
`Papers.arxiv_2206_01920.prodFIF_concatWordBlocks_eq`: on `p = q = stdEquilateral (1 / 2)`
at level $N = 1$ and block length $m = 2$, there exist admissible parameters $(z, \alpha, h)$
($\alpha = 0$, $z = 0$) and $u_0 \in SG(p) \times SG(q)$ for which
$f(L_{\boldsymbol{\omega}_0\boldsymbol{\omega}_1}(u_{0,1}),
K_{\boldsymbol{\eta}_0\boldsymbol{\eta}_1}(u_{0,2})) = 1/16$, whereas replacing the shift index
$r + 1$ in the perturbation sum by $r$ yields $9/256$ under the full affine shift convention and
$0$ under the truncated shift convention. -/
theorem counterexample_smoothlem_shift_index :
    ∃ (p q : Fin 3 → Plane) (hp : IsEquilateralTriangle p (1 / 2))
      (hq : IsEquilateralTriangle q (1 / 2))
      (z : PlaneProd → ℝ) (α h : WordN 1 → WordN 1 → PlaneProd → ℝ)
      (hadm : IsAdmissibleFIFParams p q 1 z α h) (ωs ηs : Fin 2 → WordN 1) (u₀ : PlaneProd),
      (∀ u ∈ sierpinskiProd p q, ∀ v ∈ sierpinskiProd p q, dist u v ≤ 1) ∧
      u₀ ∈ sierpinskiProd p q ∧
      prodFIF hp hq hadm (prodWordMap p q (concatWordBlocks ωs) (concatWordBlocks ηs) u₀) =
        1 / 16 ∧
      (∏ k : Fin 2, α (ωs k) (ηs k) (prodShiftMap p q (k.1 + 1) ωs ηs u₀)) *
          prodFIF hp hq hadm u₀ +
        ∑ r : Fin 2, (∏ k : Fin r.1, α (ωs ⟨k.1, k.2.trans r.2⟩) (ηs ⟨k.1, k.2.trans r.2⟩)
            (prodShiftMap p q (k.1 + 1) ωs ηs u₀)) *
          h (ωs r) (ηs r) (prodShiftMap p q r.1 ωs ηs u₀) = 9 / 256 ∧
      (∏ k : Fin 2, α (ωs k) (ηs k) (prodShiftMap p q (k.1 + 1) ωs ηs u₀)) *
          prodFIF hp hq hadm u₀ +
        ∑ r : Fin 2, (∏ k : Fin r.1, α (ωs ⟨k.1, k.2.trans r.2⟩) (ηs ⟨k.1, k.2.trans r.2⟩)
            (prodShiftMap p q (k.1 + 1) ωs ηs u₀)) *
          h (ωs r) (ηs r)
            (if 1 ≤ r.1 ∧ r.1 ≤ 2 - 1 then prodShiftMap p q r.1 ωs ηs u₀ else u₀) = 0 := by
  let p := stdEquilateral (1 / 2)
  have hp := isEquilateralTriangle_stdEquilateral (ℓ := 1 / 2) (by norm_num)
  let ψ : Plane → ℝ := fun t ↦ baryCoord p (1 / 2) t 0 * baryCoord p (1 / 2) t 1
  let α : WordN 1 → WordN 1 → PlaneProd → ℝ := fun _ _ _ ↦ 0
  let h : WordN 1 → WordN 1 → PlaneProd → ℝ := fun _ _ u ↦ ψ u.fst * ψ u.snd
  have hψ_cont : Continuous ψ := ((continuous_apply 0).comp (continuous_baryCoord p (1 / 2))).mul
    ((continuous_apply 1).comp (continuous_baryCoord p (1 / 2)))
  have hψ_vert : ∀ i : Fin 3, ψ (p i) = 0 := fun i ↦ by
    dsimp only [ψ]; rw [baryCoord_vertex hp i 0, baryCoord_vertex hp i 1]; fin_cases i <;> norm_num
  have hadm : IsAdmissibleFIFParams p p 1 (fun _ ↦ 0) α h := isAdmissibleFIFParams_iff.mpr
    ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ by norm_num [α],
      fun _ _ ↦ ((hψ_cont.comp (WithLp.continuous_fst 2 Plane Plane)).mul
        (hψ_cont.comp (WithLp.continuous_snd 2 Plane Plane))).continuousOn,
      fun _ _ i _ ↦ by dsimp only [h]; rw [mkPlaneProd_fst, hψ_vert i, zero_mul],
      fun i _ _ _ ↦ by dsimp only [h]; rw [mkPlaneProd_fst, hψ_vert i, zero_mul],
      fun _ j _ _ ↦ by dsimp only [h]; rw [mkPlaneProd_snd, hψ_vert j, mul_zero],
      isOverlapJoined_iff.mpr ⟨fun _ _ _ i j _ _ _ ↦ by
          dsimp only [h]; rw [mkPlaneProd_fst, mkPlaneProd_fst, hψ_vert j, hψ_vert i, zero_mul,
            zero_mul],
        fun _ _ _ k l _ _ _ ↦ by
          dsimp only [h]; rw [mkPlaneProd_snd, mkPlaneProd_snd, hψ_vert l, hψ_vert k, mul_zero,
            mul_zero]⟩⟩
  let ωs : Fin 2 → WordN 1 := fun _ ↦ ⟨[0], rfl⟩
  let u₀ : PlaneProd := mkPlaneProd (p 1) (p 1)
  have hu₀ : u₀ ∈ sierpinskiProd p p :=
    mem_sierpinskiProd_iff.mpr ⟨vertex_mem_sierpinskiGasket p 1, vertex_mem_sierpinskiGasket p 1⟩
  let t₁ : Plane := gasketMap p 0 (p 1)
  let t₂ : Plane := gasketMap p 0 t₁
  have ht₁_ψ : ψ t₁ = 1 / 4 := by
    dsimp only [ψ, t₁]; rw [baryCoord_gasketMap hp 0 (p 1) 0, baryCoord_gasketMap hp 0 (p 1) 1,
      baryCoord_vertex hp 1 0, baryCoord_vertex hp 1 1]; norm_num
  have ht₂_ψ : ψ t₂ = 3 / 16 := by
    dsimp only [ψ, t₂, t₁]; rw [baryCoord_gasketMap hp 0 (gasketMap p 0 (p 1)) 0,
      baryCoord_gasketMap hp 0 (gasketMap p 0 (p 1)) 1, baryCoord_gasketMap hp 0 (p 1) 0,
      baryCoord_gasketMap hp 0 (p 1) 1, baryCoord_vertex hp 1 0, baryCoord_vertex hp 1 1]; norm_num
  have hshift1 : prodShiftMap p p 1 ωs ωs u₀ = mkPlaneProd t₁ t₁ := by
    have h1 := prodShiftMap_step p p ωs ωs 1 u₀; simp only [Fin.val_one] at h1
    rw [h1, prodShiftMap_of_le p p ωs ωs u₀ le_rfl, prodWordMap_apply, mkPlaneProd_fst,
      mkPlaneProd_snd]
    dsimp only [ωs, t₁]; rw [wordGasketMap_cons, wordGasketMap_nil, Function.comp_apply, id_eq]
  have hshift0 : prodShiftMap p p 0 ωs ωs u₀ = mkPlaneProd t₂ t₂ := by
    have h0 := prodShiftMap_step p p ωs ωs 0 u₀; simp only [Fin.val_zero, zero_add] at h0
    rw [h0, hshift1, prodWordMap_apply, mkPlaneProd_fst, mkPlaneProd_snd]
    dsimp only [ωs, t₂]; rw [wordGasketMap_cons, wordGasketMap_nil, Function.comp_apply, id_eq]
  have heval : ∀ pt : Fin 2 → PlaneProd,
      (∏ k : Fin 2, α (ωs k) (ωs k) (prodShiftMap p p (k.1 + 1) ωs ωs u₀)) *
        prodFIF hp hp hadm u₀ + ∑ r : Fin 2, (∏ k : Fin r.1, α (ωs ⟨k.1, k.2.trans r.2⟩)
          (ωs ⟨k.1, k.2.trans r.2⟩) (prodShiftMap p p (k.1 + 1) ωs ωs u₀)) *
          h (ωs r) (ωs r) (pt r) = h (ωs 0) (ωs 0) (pt 0) := fun pt ↦ by
    rw [Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.prod_univ_zero, one_mul, Fin.val_one, Fin.prod_univ_one, α]; ring
  refine ⟨p, p, hp, hp, fun _ ↦ 0, α, h, hadm, ωs, ωs, u₀,
    fun _ hu _ hv ↦ dist_le_one_sierpinskiProd_stdEquilateral_half hu hv, hu₀, ?_, ?_, ?_⟩
  · rw [prodFIF_concatWordBlocks_eq hp hp hadm ωs ωs hu₀,
      heval (fun r ↦ prodShiftMap p p (r.1 + 1) ωs ωs u₀)]
    simp only [Fin.val_zero, zero_add, hshift1, h, mkPlaneProd_fst, mkPlaneProd_snd, ht₁_ψ]
    norm_num
  · rw [heval (fun r ↦ prodShiftMap p p r.1 ωs ωs u₀)]
    simp only [Fin.val_zero, hshift0, h, mkPlaneProd_fst, mkPlaneProd_snd, ht₂_ψ]; norm_num
  · rw [heval (fun r ↦ if 1 ≤ r.1 ∧ r.1 ≤ 2 - 1 then prodShiftMap p p r.1 ωs ωs u₀ else u₀),
      ite_eq_right (by decide : ¬(1 ≤ (0 : Fin 2).1 ∧ (0 : Fin 2).1 ≤ 2 - 1))]
    dsimp only [h, u₀]; rw [mkPlaneProd_fst, hψ_vert 1, zero_mul]

end IteratedFIFExpansion

section HolderExponents

open scoped NNReal

/-- Minimum Hölder exponent $s_\alpha = \min_{\boldsymbol{\omega}, \boldsymbol{\eta} \in
\{0, 1, 2\}^N} s_{\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}}$ across all level-$N$ vertical
scaling branches. -/
noncomputable def minAlphaHolderExp (N : ℕ) (s_α : WordN N → WordN N → ℝ≥0) : ℝ≥0 :=
  (Finset.univ : Finset (WordN N × WordN N)).inf' Finset.univ_nonempty fun pair ↦ s_α pair.1 pair.2
lemma minAlphaHolderExp_def (N : ℕ) (s_α : WordN N → WordN N → ℝ≥0) :
    minAlphaHolderExp N s_α = (Finset.univ : Finset (WordN N × WordN N)).inf' Finset.univ_nonempty
      fun pair ↦ s_α pair.1 pair.2 := rfl

/-- `Papers.arxiv_2206_01920.minAlphaHolderExp` is bounded above by every individual branch
exponent $s_{\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}}$. -/
theorem minAlphaHolderExp_le (N : ℕ) (s_α : WordN N → WordN N → ℝ≥0) (ω η : WordN N) :
    minAlphaHolderExp N s_α ≤ s_α ω η :=
  Finset.inf'_le (fun pair : WordN N × WordN N ↦ s_α pair.1 pair.2) (Finset.mem_univ (ω, η))

/-- Positivity characterization of `Papers.arxiv_2206_01920.minAlphaHolderExp`. -/
@[simp, grind =] theorem pos_minAlphaHolderExp_iff {N : ℕ} {s_α : WordN N → WordN N → ℝ≥0} :
    0 < minAlphaHolderExp N s_α ↔ ∀ ω η : WordN N, 0 < s_α ω η := by
  rw [minAlphaHolderExp_def, Finset.lt_inf'_iff]
  exact ⟨fun h ω η ↦ h (ω, η) (Finset.mem_univ _), fun h ⟨ω, η⟩ _ ↦ h ω η⟩

/-- Combined parameter Hölder exponent $s = \min\{s_h, s_\alpha\}$ of a fractal interpolation
system. -/
noncomputable def fifHolderExp (N : ℕ) (s_h : ℝ≥0) (s_α : WordN N → WordN N → ℝ≥0) : ℝ≥0 :=
  min s_h (minAlphaHolderExp N s_α)
lemma fifHolderExp_def (N : ℕ) (s_h : ℝ≥0) (s_α : WordN N → WordN N → ℝ≥0) :
    fifHolderExp N s_h s_α = min s_h (minAlphaHolderExp N s_α) := rfl

/-- Positivity of `Papers.arxiv_2206_01920.fifHolderExp` when $s_h > 0$ and every
$s_{\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}} > 0$. -/
theorem fifHolderExp_pos {N : ℕ} {s_h : ℝ≥0} {s_α : WordN N → WordN N → ℝ≥0}
    (hs_h : 0 < s_h) (hs_α : ∀ ω η : WordN N, 0 < s_α ω η) : 0 < fifHolderExp N s_h s_α :=
  lt_min hs_h (pos_minAlphaHolderExp_iff.mpr hs_α)

/-- Upper bound `fifHolderExp N s_h s_α ≤ 1` when $s_h \le 1$. -/
theorem fifHolderExp_le_one {N : ℕ} {s_h : ℝ≥0} {s_α : WordN N → WordN N → ℝ≥0}
    (hs_h : (s_h : ℝ) ≤ 1) : (fifHolderExp N s_h s_α : ℝ) ≤ 1 :=
  (NNReal.coe_le_coe.mpr (min_le_left s_h (minAlphaHolderExp N s_α))).trans hs_h

/-- Critical logarithmic scaling exponent $\frac{\log \|\alpha\|_\infty}{\log(2^{-N})}$ comparing
the maximum vertical scaling factor to the spatial contraction ratio $2^{-N}$. -/
noncomputable def fifCriticalExp (p q : Fin 3 → Plane) (N : ℕ)
    (α : WordN N → WordN N → PlaneProd → ℝ) : ℝ :=
  Real.log (fifMaxScale p q N α) / Real.log ((1 / 2 : ℝ) ^ N)
lemma fifCriticalExp_def (p q : Fin 3 → Plane) (N : ℕ)
    (α : WordN N → WordN N → PlaneProd → ℝ) :
    fifCriticalExp p q N α = Real.log (fifMaxScale p q N α) / Real.log ((1 / 2 : ℝ) ^ N) := rfl

private lemma log_half_pow_neg {N : ℕ} (hN : 1 ≤ N) : Real.log ((1 / 2 : ℝ) ^ N) < 0 :=
  Real.log_neg (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

/-- Positivity of `Papers.arxiv_2206_01920.fifCriticalExp` when $N \ge 1$ and
$0 < \|\alpha\|_\infty < 1$. -/
theorem fifCriticalExp_pos {p q : Fin 3 → Plane} {N : ℕ} (hN : 1 ≤ N)
    {α : WordN N → WordN N → PlaneProd → ℝ}
    (hpos : 0 < fifMaxScale p q N α) (hlt : fifMaxScale p q N α < 1) :
    0 < fifCriticalExp p q N α :=
  div_pos_of_neg_of_neg (Real.log_neg hpos hlt) (log_half_pow_neg hN)

/-- Upper bound `fifCriticalExp p q N α < 1` when $N \ge 1$ and $2^{-N} < \|\alpha\|_\infty$. -/
theorem fifCriticalExp_lt_one {p q : Fin 3 → Plane} {N : ℕ} (hN : 1 ≤ N)
    {α : WordN N → WordN N → PlaneProd → ℝ} (hgt : (1 / 2 : ℝ) ^ N < fifMaxScale p q N α) :
    fifCriticalExp p q N α < 1 := by
  have hlog_neg := log_half_pow_neg hN
  have hsub := div_neg_of_pos_of_neg (sub_pos.mpr (Real.log_lt_log (by positivity) hgt)) hlog_neg
  rw [fifCriticalExp_def]
  linarith [show Real.log (fifMaxScale p q N α) / Real.log ((1 / 2 : ℝ) ^ N) - 1 =
    (Real.log (fifMaxScale p q N α) - Real.log ((1 / 2 : ℝ) ^ N)) / Real.log ((1 / 2 : ℝ) ^ N) by
    rw [sub_div, div_self hlog_neg.ne]]

/-- Exact power identity $(2^{-N})^{\gamma_\alpha} = \|\alpha\|_\infty$ for $N \ge 1$ and
$\|\alpha\|_\infty > 0$. -/
theorem rpow_fifCriticalExp {p q : Fin 3 → Plane} {N : ℕ} (hN : 1 ≤ N)
    {α : WordN N → WordN N → PlaneProd → ℝ} (hpos : 0 < fifMaxScale p q N α) :
    ((1 / 2 : ℝ) ^ N) ^ fifCriticalExp p q N α = fifMaxScale p q N α := by
  rw [Real.rpow_def_of_pos (by positivity), fifCriticalExp_def,
    mul_div_cancel₀ _ (log_half_pow_neg hN).ne, Real.exp_log hpos]

end HolderExponents

section HolderEngine

open Set
open scoped NNReal ENNReal

private lemma dist_le_sqrt_on_sierpinskiProd {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂)
    {u v : PlaneProd} (hu : u ∈ sierpinskiProd p q) (hv : v ∈ sierpinskiProd p q) :
    dist u v ≤ Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2) := by
  rw [mem_sierpinskiProd_iff] at hu hv
  refine Real.le_sqrt_of_sq_le ?_; rw [dist_planeProd_sq]
  nlinarith [pow_le_pow_left₀ dist_nonneg (dist_le_of_mem_sierpinskiGasket hp hu.1 hv.1) 2,
    pow_le_pow_left₀ dist_nonneg (dist_le_of_mem_sierpinskiGasket hq hu.2 hv.2) 2]

private lemma holderOnWith_sierpinskiProd_of_le {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂)
    {C β α_exp : ℝ≥0} {f : PlaneProd → ℝ}
    (hf : HolderOnWith C β f (sierpinskiProd p q)) (hle : α_exp ≤ β) :
    ∃ C' : ℝ≥0, HolderOnWith C' α_exp f (sierpinskiProd p q) := by
  let D : ℝ≥0 := Real.toNNReal (Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2))
  refine ⟨C * D ^ (β - α_exp : ℝ), hf.of_le (fun u hu v hv ↦ ?_) hle⟩
  rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, ← dist_nndist,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact dist_le_sqrt_on_sierpinskiProd hp hq hu hv

private lemma holderOnWith_of_abs_sub_le {C r : ℝ≥0} {f : PlaneProd → ℝ} {s : Set PlaneProd}
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := fun x hx y hy ↦ by
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast; rw [Real.dist_eq]; exact h x hx y hy

private lemma rpow_le_max_one_mul_rpow {D x : ℝ} (hx0 : 0 ≤ x) (hxD : x ≤ D)
    {s β : ℝ≥0} (hs : 0 < s) (hsβ : s ≤ β) (hβ1 : (β : ℝ) ≤ 1) :
    x ^ (β : ℝ) ≤ max 1 D * x ^ (s : ℝ) := by
  let M : ℝ := max 1 D
  have h1M : 1 ≤ M := le_max_left 1 D
  have hM_pos : 0 < M := zero_lt_one.trans_le h1M
  have hs_pos : 0 < (s : ℝ) := hs
  have hβ_pos : 0 < (β : ℝ) := hs.trans_le hsβ
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow hβ_pos.ne', Real.zero_rpow hs_pos.ne', mul_zero]
  · have hdiv := Real.rpow_le_rpow_of_exponent_ge (div_pos hx_pos hM_pos)
      ((div_le_one hM_pos).mpr (hxD.trans (le_max_right 1 D))) (NNReal.coe_le_coe.mpr hsβ)
    have hM_exp : M ^ ((β : ℝ) - (s : ℝ)) ≤ M :=
      (Real.rpow_le_rpow_of_exponent_le h1M (by linarith [s.coe_nonneg])).trans_eq (Real.rpow_one M)
    have hMx : M ^ (s : ℝ) * (x / M) ^ (s : ℝ) = x ^ (s : ℝ) := by
      rw [← Real.mul_rpow hM_pos.le (by positivity), mul_div_cancel₀ x hM_pos.ne']
    have hMβ : M ^ (β : ℝ) = M ^ ((β : ℝ) - (s : ℝ)) * M ^ (s : ℝ) := by
      rw [← Real.rpow_add hM_pos, sub_add_cancel]
    exact (((by rw [← Real.mul_rpow hM_pos.le (by positivity), mul_div_cancel₀ x hM_pos.ne'] :
      x ^ (β : ℝ) = M ^ (β : ℝ) * (x / M) ^ (β : ℝ)).trans_le
      (mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hM_pos.le _))).trans_eq
      (by rw [hMβ, mul_assoc, hMx])).trans (mul_le_mul_of_nonneg_right hM_exp (by positivity))

private lemma abs_prod_le_pow_fin {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {f : Fin n → ℝ}
    (hf : ∀ k, |f k| ≤ M) : |∏ k : Fin n, f k| ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, abs_mul, pow_succ']
    exact mul_le_mul (hf 0) (ih fun k ↦ hf k.succ) (abs_nonneg _) hM

private lemma inv_pow_rpow_eq {a : ℝ} (ha : 0 < a) (s : ℝ) (k : ℕ) :
    ((a⁻¹) ^ k) ^ s = ((a ^ s)⁻¹) ^ k := by
  rw [← Real.inv_rpow ha.le, ← Real.rpow_natCast a⁻¹, ← Real.rpow_mul (by positivity), mul_comm,
    Real.rpow_mul (by positivity), Real.rpow_natCast]

private lemma abs_holder_shift_le {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂)
    {N m k : ℕ} (hk : k ≤ m) (ωs ηs : Fin m → WordN N)
    {u₀ w₀ : PlaneProd} (hu₀ : u₀ ∈ sierpinskiProd p q) (hw₀ : w₀ ∈ sierpinskiProd p q)
    {K β s : ℝ≥0} (hs : 0 < s) (hsβ : s ≤ β) (hβ1 : (β : ℝ) ≤ 1) {g : PlaneProd → ℝ}
    (hg : HolderOnWith K β g (sierpinskiProd p q)) :
    |g (prodShiftMap p q k ωs ηs u₀) - g (prodShiftMap p q k ωs ηs w₀)| ≤
      (K : ℝ) * max 1 (Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2)) * ((((1 / 2 : ℝ) ^ N) ^ (s : ℝ))⁻¹) ^ k *
        dist (prodShiftMap p q 0 ωs ηs u₀) (prodShiftMap p q 0 ωs ηs w₀) ^ (s : ℝ) := by
  have hu_k := prodShiftMap_mem_sierpinskiProd p q k ωs ηs hu₀
  have hw_k := prodShiftMap_mem_sierpinskiProd p q k ωs ηs hw₀
  have hpull := dist_prodShiftMap_pullback p q hk ωs ηs
    (u := prodShiftMap p q 0 ωs ηs u₀) (v := prodShiftMap p q 0 ωs ηs w₀) rfl rfl
  rw [← Real.dist_eq]
  exact ((hg.dist_le hu_k hw_k).trans (mul_le_mul_of_nonneg_left
    (rpow_le_max_one_mul_rpow dist_nonneg (dist_le_sqrt_on_sierpinskiProd hp hq hu_k hw_k)
      hs hsβ hβ1) K.coe_nonneg)).trans_eq (by
    rw [hpull, Real.mul_rpow (by positivity) dist_nonneg,
      inv_pow_rpow_eq (by positivity) (s : ℝ) k]; ring)

private lemma abs_add_sum_sub_le {m : ℕ} (a₁ a₂ : ℝ) (f₁ g₁ f₂ g₂ : Fin m → ℝ) :
    |(a₁ + ∑ r : Fin m, f₁ r * g₁ r) - (a₂ + ∑ r : Fin m, f₂ r * g₂ r)| ≤
      |a₁ - a₂| + (∑ r : Fin m, |f₁ r * (g₁ r - g₂ r)| +
        ∑ r : Fin m, |(f₁ r - f₂ r) * g₂ r|) := by
  have hsub : (∑ r, f₁ r * g₁ r) - ∑ r, f₂ r * g₂ r =
      ∑ r, (f₁ r * (g₁ r - g₂ r) + (f₁ r - f₂ r) * g₂ r) :=
    (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [show (a₁ + ∑ r, f₁ r * g₁ r) - (a₂ + ∑ r, f₂ r * g₂ r) =
    (a₁ - a₂) + ((∑ r, f₁ r * g₁ r) - ∑ r, f₂ r * g₂ r) by ring, hsub, ← Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _)))

private lemma exists_fine_scale_level {a c₀ d : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc₀ : 0 < c₀)
    (hd0 : 0 < d) (hd_lt : d < c₀ * a) :
    ∃ m : ℕ, 1 ≤ m ∧ c₀ * a ^ (m + 1) ≤ d ∧ d < c₀ * a ^ m := by
  classical
  have hex : ∃ n : ℕ, c₀ * a ^ n ≤ d := by
    have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).const_mul c₀
    rw [mul_zero] at htend; exact (htend.eventually (ge_mem_nhds hd0)).exists
  let n := Nat.find hex
  have hn_le : c₀ * a ^ n ≤ d := Nat.find_spec hex
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt2; rcases (by omega : n = 0 ∨ n = 1) with hn0 | hn1
    · rw [hn0, pow_zero, mul_one] at hn_le; linarith [mul_lt_of_lt_one_right hc₀ ha1]
    · rw [hn1, pow_one] at hn_le; linarith
  exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)],
    lt_of_not_ge (Nat.find_min hex (by omega : n - 1 < n))⟩

private lemma maxScale_pow_le_dist_rpow {a c₀ d M_α γ : ℝ} {m : ℕ}
    (ha_pos : 0 < a) (hc₀_pos : 0 < c₀) (hM_nonneg : 0 ≤ M_α) (hγ_pos : 0 < γ)
    (hM_le : M_α ≤ a ^ γ) (hlo : c₀ * a ^ (m + 1) ≤ d) :
    M_α ^ m ≤ (1 / (c₀ * a) ^ γ) * d ^ γ := by
  have hca_pos : 0 < c₀ * a := mul_pos hc₀_pos ha_pos
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ c₀ * a ^ (m + 1)).trans hlo
  have ham_le : a ^ m ≤ d / (c₀ * a) := (le_div_iff₀ hca_pos).mpr
    ((by rw [pow_succ]; ring : a ^ m * (c₀ * a) = c₀ * a ^ (m + 1)).trans_le hlo)
  exact (((pow_le_pow_left₀ hM_nonneg hM_le m).trans_eq (by
    rw [← Real.rpow_natCast (a ^ γ), ← Real.rpow_mul ha_pos.le, mul_comm,
      Real.rpow_mul ha_pos.le, Real.rpow_natCast])).trans
    (Real.rpow_le_rpow (by positivity) ham_le hγ_pos.le)).trans_eq
    (by rw [Real.div_rpow hd0 hca_pos.le]; ring)

variable {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
  (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
  {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
  (hadm : IsAdmissibleFIFParams p q N z α h) {K_h s_h : ℝ≥0}
  (hs_h_pos : 0 < s_h) (hs_h_le : (s_h : ℝ) ≤ 1)
  (hh : ∀ ω η : WordN N, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q))
  {K_α s_α : WordN N → WordN N → ℝ≥0} (hs_α_pos : ∀ ω η : WordN N, 0 < s_α ω η)
  (hs_α_le : ∀ ω η : WordN N, (s_α ω η : ℝ) ≤ 1)
  (hα : ∀ ω η : WordN N, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q))

include hp hq hN hadm hs_h_pos hs_h_le hh hs_α_pos hs_α_le hα

private lemma abs_prodFIF_sub_le_on_prodCell :
    ∃ C_cell : ℝ, 0 ≤ C_cell ∧
      ∀ {m : ℕ} (ωs ηs : Fin m → WordN N) {u w : PlaneProd},
        u ∈ prodCell p q (concatWordBlocks ωs) (concatWordBlocks ηs) →
        w ∈ prodCell p q (concatWordBlocks ωs) (concatWordBlocks ηs) →
        |prodFIF hp hq hadm u - prodFIF hp hq hadm w| ≤
          C_cell *
            (∑ r : Fin m,
              (fifMaxScale p q N α / ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ)) ^ r.1) *
            dist u w ^ (fifHolderExp N s_h s_α : ℝ) +
          2 * prodFIFSupNorm hp hq hadm * fifMaxScale p q N α ^ m := by
  let a : ℝ := (1 / 2 : ℝ) ^ N
  have ha_pos : 0 < a := by positivity
  have ha_lt1 : a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let s : ℝ≥0 := fifHolderExp N s_h s_α
  have hs_pos : 0 < s := fifHolderExp_pos hs_h_pos hs_α_pos
  let b : ℝ := (a ^ (s : ℝ))⁻¹
  have hb_gt1 : 1 < b :=
    (one_lt_inv₀ (Real.rpow_pos_of_pos ha_pos _)).mpr (Real.rpow_lt_one ha_pos.le ha_lt1 hs_pos)
  let D : ℝ := Real.sqrt (ℓ₁ ^ 2 + ℓ₂ ^ 2)
  let M_α : ℝ := fifMaxScale p q N α
  have hM_α_nn : 0 ≤ M_α := fifMaxScale_nonneg p q N α
  let ω₀ : WordN N := Classical.arbitrary (WordN N)
  let fn_h : WordN N × WordN N → ℝ := fun pair ↦ fifBranchScale p q (h pair.1 pair.2)
  let M_h : ℝ := (Finset.univ : Finset (WordN N × WordN N)).sup' Finset.univ_nonempty fn_h
  have hM_h_nn : 0 ≤ M_h :=
    (fifBranchScale_nonneg p q (h ω₀ ω₀)).trans (Finset.le_sup' fn_h (Finset.mem_univ (ω₀, ω₀)))
  have h_abs_le : ∀ (ω η : WordN N) {x : PlaneProd}, x ∈ sierpinskiProd p q → |h ω η x| ≤ M_h :=
    fun ω η {_} hx ↦ (abs_le_fifBranchScale (hadm.continuousOn_h ω η) hx).trans
      (Finset.le_sup' fn_h (Finset.mem_univ (ω, η)))
  let fn_K : WordN N × WordN N → ℝ := fun pair ↦ (K_α pair.1 pair.2 : ℝ)
  let K_α_max : ℝ := (Finset.univ : Finset (WordN N × WordN N)).sup' Finset.univ_nonempty fn_K
  have hK_α_nn : 0 ≤ K_α_max :=
    (K_α ω₀ ω₀).coe_nonneg.trans (Finset.le_sup' fn_K (Finset.mem_univ (ω₀, ω₀)))
  have hK_α_le : ∀ ω η : WordN N, (K_α ω η : ℝ) ≤ K_α_max :=
    fun ω η ↦ Finset.le_sup' fn_K (Finset.mem_univ (ω, η))
  let C₁ : ℝ := (K_h : ℝ) * max 1 D * b
  let C₂ : ℝ := M_h * K_α_max * max 1 D * b ^ 2 / (b - 1)
  have hb_sub : 0 < b - 1 := sub_pos.mpr hb_gt1
  have hb_pos : 0 < b := zero_lt_one.trans hb_gt1
  have hC₂_nn : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, add_nonneg (by positivity) hC₂_nn, ?_⟩
  intro m ωs ηs u w hu hw
  rw [prodCell_eq_image_prodWordMap] at hu hw
  rcases hu with ⟨u₀, hu₀, rfl⟩; rcases hw with ⟨w₀, hw₀, rfl⟩
  let u_s : ℕ → PlaneProd := fun k ↦ prodShiftMap p q k ωs ηs u₀
  let w_s : ℕ → PlaneProd := fun k ↦ prodShiftMap p q k ωs ηs w₀
  let ρ : ℝ := M_α / a ^ (s : ℝ)
  have hρ_eq : ρ = M_α * b := div_eq_mul_inv M_α (a ^ (s : ℝ))
  have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; positivity
  have hu_m : ∀ k, u_s k ∈ sierpinskiProd p q :=
    fun k ↦ prodShiftMap_mem_sierpinskiProd p q k ωs ηs hu₀
  have hw_m : ∀ k, w_s k ∈ sierpinskiProd p q :=
    fun k ↦ prodShiftMap_mem_sierpinskiProd p q k ωs ηs hw₀
  rw [prodFIF_concatWordBlocks_eq hp hq hadm ωs ηs hu₀,
    prodFIF_concatWordBlocks_eq hp hq hadm ωs ηs hw₀]
  let P_u : ∀ n, n ≤ m → ℝ := fun n hn ↦
    ∏ k : Fin n, α (ωs ⟨k.1, k.2.trans_le hn⟩) (ηs ⟨k.1, k.2.trans_le hn⟩) (u_s (k.1 + 1))
  let P_w : ∀ n, n ≤ m → ℝ := fun n hn ↦
    ∏ k : Fin n, α (ωs ⟨k.1, k.2.trans_le hn⟩) (ηs ⟨k.1, k.2.trans_le hn⟩) (w_s (k.1 + 1))
  have hP_u : ∀ n hn, |P_u n hn| ≤ M_α ^ n := fun n hn ↦
    abs_prod_le_pow_fin hM_α_nn fun _ ↦ abs_le_fifMaxScale (hadm.continuousOn_alpha _ _) (hu_m _)
  have hP_w : ∀ n hn, |P_w n hn| ≤ M_α ^ n := fun n hn ↦
    abs_prod_le_pow_fin hM_α_nn fun _ ↦ abs_le_fifMaxScale (hadm.continuousOn_alpha _ _) (hw_m _)
  have htail : |P_u m le_rfl * prodFIF hp hq hadm u₀ - P_w m le_rfl * prodFIF hp hq hadm w₀| ≤
      2 * prodFIFSupNorm hp hq hadm * M_α ^ m :=
    (((abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])).trans (add_le_add
      (mul_le_mul (hP_u m le_rfl) (abs_prodFIF_le_prodFIFSupNorm hp hq hadm hu₀) (abs_nonneg _)
        (pow_nonneg hM_α_nn m))
      (mul_le_mul (hP_w m le_rfl) (abs_prodFIF_le_prodFIFSupNorm hp hq hadm hw₀) (abs_nonneg _)
        (pow_nonneg hM_α_nn m)))).trans_eq (by ring)
  have hterm_h : ∀ r : Fin m,
      |P_u r.1 r.2.le * (h (ωs r) (ηs r) (u_s (r.1 + 1)) - h (ωs r) (ηs r) (w_s (r.1 + 1)))| ≤
        C₁ * ρ ^ r.1 * dist (u_s 0) (w_s 0) ^ (s : ℝ) := fun r ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hP_u r.1 r.2.le) (abs_holder_shift_le hp hq (k := r.1 + 1) r.2 ωs ηs
      hu₀ hw₀ hs_pos (min_le_left _ _) hs_h_le (hh (ωs r) (ηs r))) (abs_nonneg _)
      (pow_nonneg hM_α_nn r.1)).trans_eq
      (by rw [hρ_eq]; dsimp only [C₁, b, D, u_s, w_s, a, s]; rw [mul_pow, pow_succ]; ring)
  have hsum_α : ∑ r : Fin m, |(P_u r.1 r.2.le - P_w r.1 r.2.le) *
      h (ωs r) (ηs r) (w_s (r.1 + 1))| ≤
      C₂ * (∑ r : Fin m, ρ ^ r.1) * dist (u_s 0) (w_s 0) ^ (s : ℝ) := by
    cases m with
    | zero => simp
    | succ m' =>
      rw [Fin.sum_univ_succ]
      have h0 : |(P_u (0 : Fin (m' + 1)).1 (0 : Fin (m' + 1)).2.le -
          P_w (0 : Fin (m' + 1)).1 (0 : Fin (m' + 1)).2.le) *
          h (ωs 0) (ηs 0) (w_s ((0 : Fin (m' + 1)).1 + 1))| = 0 := by simp [P_u, P_w]
      rw [h0, zero_add]
      have hsucc : ∀ j : Fin m', |(P_u j.succ.1 j.succ.2.le - P_w j.succ.1 j.succ.2.le) *
          h (ωs j.succ) (ηs j.succ) (w_s (j.succ.1 + 1))| ≤
          C₂ * ρ ^ j.1 * dist (u_s 0) (w_s 0) ^ (s : ℝ) := fun j ↦ by
        have hP_diff := abs_prod_sub_prod_le_sum (m := j.1 + 1) hM_α_nn
          (r := fun k ↦ α (ωs ⟨k.1, k.2.trans_le j.succ.2.le⟩)
            (ηs ⟨k.1, k.2.trans_le j.succ.2.le⟩) (u_s (k.1 + 1)))
          (q := fun k ↦ α (ωs ⟨k.1, k.2.trans_le j.succ.2.le⟩)
            (ηs ⟨k.1, k.2.trans_le j.succ.2.le⟩) (w_s (k.1 + 1)))
          (fun _ ↦ abs_le_fifMaxScale (hadm.continuousOn_alpha _ _) (hu_m _))
          (fun _ ↦ abs_le_fifMaxScale (hadm.continuousOn_alpha _ _) (hw_m _))
        have hk_bd : ∀ k : Fin (j.1 + 1),
            |α (ωs ⟨k.1, k.2.trans_le j.succ.2.le⟩) (ηs ⟨k.1, k.2.trans_le j.succ.2.le⟩)
                (u_s (k.1 + 1)) -
              α (ωs ⟨k.1, k.2.trans_le j.succ.2.le⟩) (ηs ⟨k.1, k.2.trans_le j.succ.2.le⟩)
                (w_s (k.1 + 1))| ≤
              K_α_max * max 1 D * b * dist (u_s 0) (w_s 0) ^ (s : ℝ) * b ^ k.1 := fun k ↦ by
          let ωk := ωs ⟨k.1, k.2.trans_le j.succ.2.le⟩
          let ηk := ηs ⟨k.1, k.2.trans_le j.succ.2.le⟩
          have hs_α_k : s ≤ s_α ωk ηk := (min_le_right _ _).trans (minAlphaHolderExp_le N s_α ωk ηk)
          exact (abs_holder_shift_le hp hq (k := k.1 + 1) (k.2.trans j.succ.2) ωs ηs hu₀ hw₀
            hs_pos hs_α_k (hs_α_le ωk ηk) (hα ωk ηk)).trans ((mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK_α_le ωk ηk)
                (by positivity)) (by positivity)) (by positivity)).trans_eq
              (by dsimp only [b, D, u_s, w_s, a, s]; rw [pow_succ]; ring))
        have hP_le2 : |P_u j.succ.1 j.succ.2.le - P_w j.succ.1 j.succ.2.le| ≤
            (K_α_max * max 1 D * b ^ 2 / (b - 1)) * ρ ^ j.1 * dist (u_s 0) (w_s 0) ^ (s : ℝ) := by
          calc |P_u j.succ.1 j.succ.2.le - P_w j.succ.1 j.succ.2.le|
              ≤ ∑ k : Fin (j.1 + 1), M_α ^ j.1 *
                  (K_α_max * max 1 D * b * dist (u_s 0) (w_s 0) ^ (s : ℝ) * b ^ k.1) :=
                hP_diff.trans (Finset.sum_le_sum fun k _ ↦ by
                  simp only [Nat.add_sub_cancel]
                  exact mul_le_mul_of_nonneg_left (hk_bd k) (pow_nonneg hM_α_nn j.1))
            _ = M_α ^ j.1 * (K_α_max * max 1 D * b * dist (u_s 0) (w_s 0) ^ (s : ℝ)) *
                  ∑ k : Fin (j.1 + 1), b ^ k.1 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ ≤ M_α ^ j.1 * (K_α_max * max 1 D * b * dist (u_s 0) (w_s 0) ^ (s : ℝ)) *
                  (b ^ (j.1 + 1) / (b - 1)) :=
                mul_le_mul_of_nonneg_left (sum_pow_le_of_one_lt hb_gt1 (j.1 + 1)) (by positivity)
            _ = _ := by rw [hρ_eq, mul_pow, pow_succ]; field_simp [hb_sub.ne']
        rw [abs_mul]
        exact (mul_le_mul hP_le2 (h_abs_le _ _ (hw_m _)) (abs_nonneg _)
          (by positivity)).trans_eq (by dsimp only [C₂]; ring)
      refine ((Finset.sum_le_sum fun j _ ↦ hsucc j).trans_eq
        (by rw [← Finset.sum_mul, ← Finset.mul_sum])).trans ?_
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (pow_nonneg hρ_nn m')) hC₂_nn) (by positivity)
  have hsum_h : ∑ r : Fin m,
      |P_u r.1 r.2.le * (h (ωs r) (ηs r) (u_s (r.1 + 1)) - h (ωs r) (ηs r) (w_s (r.1 + 1)))| ≤
      C₁ * (∑ r : Fin m, ρ ^ r.1) * dist (u_s 0) (w_s 0) ^ (s : ℝ) :=
    (Finset.sum_le_sum fun r _ ↦ hterm_h r).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum])
  exact (abs_add_sum_sub_le (P_u m le_rfl * prodFIF hp hq hadm u₀)
    (P_w m le_rfl * prodFIF hp hq hadm w₀) (fun r ↦ P_u r.1 r.2.le)
    (fun r ↦ h (ωs r) (ηs r) (u_s (r.1 + 1))) (fun r ↦ P_w r.1 r.2.le)
    (fun r ↦ h (ωs r) (ηs r) (w_s (r.1 + 1)))).trans
    ((add_le_add htail (add_le_add hsum_h hsum_α)).trans_eq
      (by dsimp only [u_s, w_s]; rw [prodShiftMap_zero, prodShiftMap_zero]; ring))

private lemma exists_holderOnWith_prodFIF_of_scale_est {β : ℝ≥0} (hβ : 0 < β)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hest : ∀ {m : ℕ} {d : ℝ}, 1 ≤ m →
      (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂ * ((1 / 2 : ℝ) ^ N) ^ (m + 1) ≤ d →
      d < (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂ * ((1 / 2 : ℝ) ^ N) ^ m →
      (∑ r : Fin m,
        (fifMaxScale p q N α / ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ)) ^ r.1) *
          d ^ (fifHolderExp N s_h s_α : ℝ) ≤ B₁ * d ^ (β : ℝ) ∧
      fifMaxScale p q N α ^ m ≤ B₂ * d ^ (β : ℝ)) :
    ∃ C : ℝ≥0, HolderOnWith C β (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  obtain ⟨C_cell, hCc_nn, hcell⟩ :=
    abs_prodFIF_sub_le_on_prodCell hp hq hN hadm hs_h_pos hs_h_le hh hs_α_pos hs_α_le hα
  let s : ℝ≥0 := fifHolderExp N s_h s_α; let a : ℝ := (1 / 2 : ℝ) ^ N
  let C₁ : ℝ := 2 * C_cell * (2 / Real.sqrt 3) ^ (s : ℝ)
  let C₂ : ℝ := 4 * prodFIFSupNorm hp hq hadm
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by norm_num) (prodFIFSupNorm_nonneg hp hq hadm)
  let c₀ : ℝ := (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂; let B : ℝ := C₁ * B₁ + C₂ * B₂
  have hc₀_pos : 0 < c₀ := mul_pos (by positivity) (lt_min hp.pos hq.pos)
  have ha_pos : 0 < a := by positivity
  have ha_lt1 : a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hca_pos : 0 < (c₀ * a) ^ (β : ℝ) := Real.rpow_pos_of_pos (mul_pos hc₀_pos ha_pos) _
  let C_coarse : ℝ := 2 * prodFIFSupNorm hp hq hadm / (c₀ * a) ^ (β : ℝ)
  have hCc_nn' : 0 ≤ C_coarse :=
    div_nonneg (mul_nonneg zero_le_two (prodFIFSupNorm_nonneg hp hq hadm)) hca_pos.le
  let C_tot : ℝ := max B C_coarse
  refine ⟨Real.toNNReal C_tot, holderOnWith_of_abs_sub_le fun u hu v hv ↦ ?_⟩
  rw [Real.coe_toNNReal C_tot ((by positivity : 0 ≤ B).trans (le_max_left _ _))]
  rcases (dist_nonneg (x := u) (y := v)).eq_or_lt with hd0 | hd_pos
  · rw [dist_eq_zero.mp hd0.symm, sub_self, abs_zero, dist_self,
      Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne', mul_zero]
  · by_cases hlt : dist u v < c₀ * a
    · obtain ⟨m, hm1, hlo, hhi⟩ := exists_fine_scale_level ha_pos ha_lt1 hc₀_pos hd_pos hlt
      obtain ⟨ωs, ωs', ηs, ηs', w, hu_c, hw_c, hw_c', hv_c', hduw, hdwv⟩ :=
        exists_prodCell_bridge_of_dist_lt hp hq hu hv hhi
      let S_m : ℝ := ∑ r : Fin m, (fifMaxScale p q N α / a ^ (s : ℝ)) ^ r.1
      have hSm_nn : 0 ≤ S_m := Finset.sum_nonneg fun _ _ ↦
        pow_nonneg (div_nonneg (fifMaxScale_nonneg p q N α) (by positivity)) _
      have hduw_s := (Real.rpow_le_rpow dist_nonneg hduw s.coe_nonneg).trans_eq
        (Real.mul_rpow (by positivity) dist_nonneg)
      have hdwv_s := (Real.rpow_le_rpow dist_nonneg hdwv s.coe_nonneg).trans_eq
        (Real.mul_rpow (by positivity) dist_nonneg)
      have htri : |prodFIF hp hq hadm u - prodFIF hp hq hadm v| ≤
          |prodFIF hp hq hadm u - prodFIF hp hq hadm w| +
            |prodFIF hp hq hadm w - prodFIF hp hq hadm v| := by
        simpa [sub_add_sub_cancel] using abs_add_le (prodFIF hp hq hadm u - prodFIF hp hq hadm w)
          (prodFIF hp hq hadm w - prodFIF hp hq hadm v)
      have hbd : |prodFIF hp hq hadm u - prodFIF hp hq hadm v| ≤
          C₁ * (S_m * dist u v ^ (s : ℝ)) + C₂ * fifMaxScale p q N α ^ m := by
        refine htri.trans
          ((add_le_add (hcell ωs ηs hu_c hw_c) (hcell ωs' ηs' hw_c' hv_c')).trans ?_)
        dsimp only [C₁, C₂, S_m, a, s]; nlinarith [mul_nonneg hCc_nn hSm_nn]
      obtain ⟨he1, he2⟩ := hest hm1 hlo hhi
      exact (hbd.trans ((add_le_add (mul_le_mul_of_nonneg_left he1 hC₁)
        (mul_le_mul_of_nonneg_left he2 hC₂)).trans_eq (by dsimp only [B]; ring))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hlt
      have hrpow_le := Real.rpow_le_rpow (mul_pos hc₀_pos ha_pos).le hlt β.coe_nonneg
      exact (((abs_sub _ _).trans (add_le_add (abs_prodFIF_le_prodFIFSupNorm hp hq hadm hu)
        (abs_prodFIF_le_prodFIFSupNorm hp hq hadm hv))).trans_eq
        (by dsimp only [C_coarse]; rw [div_mul_cancel₀ _ hca_pos.ne']; ring)).trans
        ((mul_le_mul_of_nonneg_left hrpow_le hCc_nn').trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

private lemma exists_holderOnWith_prodFIF_of_maxScale_lt_rpow
    (hscale : fifMaxScale p q N α < ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ)) :
    ∃ C : ℝ≥0,
      HolderOnWith C (fifHolderExp N s_h s_α) (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  let a : ℝ := (1 / 2 : ℝ) ^ N; let c₀ : ℝ := (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂
  let s : ℝ≥0 := fifHolderExp N s_h s_α; let ρ : ℝ := fifMaxScale p q N α / a ^ (s : ℝ)
  have hs_pos : 0 < s := fifHolderExp_pos hs_h_pos hs_α_pos
  have ha_pos : 0 < a := by positivity
  have hc₀_pos : 0 < c₀ := mul_pos (by positivity) (lt_min hp.pos hq.pos)
  have hρ0 : 0 ≤ ρ := div_nonneg (fifMaxScale_nonneg p q N α) (by positivity)
  have hρ1 : ρ < 1 := (div_lt_one (Real.rpow_pos_of_pos ha_pos _)).mpr hscale
  have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine exists_holderOnWith_prodFIF_of_scale_est hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα hs_pos (B₁ := 1 / (1 - ρ)) (B₂ := 1 / (c₀ * a) ^ (s : ℝ))
    (by positivity) (by positivity) fun {m d} _ hlo _ ↦ ⟨?_,
      maxScale_pow_le_dist_rpow ha_pos hc₀_pos (fifMaxScale_nonneg p q N α)
        (NNReal.coe_pos.mpr hs_pos) hscale.le hlo⟩
  exact mul_le_mul_of_nonneg_right (sum_pow_le_of_lt_one hρ0 hρ1 m)
    (Real.rpow_nonneg ((by positivity : 0 ≤ c₀ * a ^ (m + 1)).trans hlo) _)

private lemma exists_holderOnWith_prodFIF_of_maxScale_eq_rpow
    (hscale : fifMaxScale p q N α = ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ))
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < (fifHolderExp N s_h s_α : ℝ)) :
    ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal ((fifHolderExp N s_h s_α : ℝ) - μ))
      (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  let a : ℝ := (1 / 2 : ℝ) ^ N; let c₀ : ℝ := (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂
  let s : ℝ≥0 := fifHolderExp N s_h s_α; let β_nn : ℝ≥0 := Real.toNNReal ((s : ℝ) - μ)
  have hs_pos : 0 < s := fifHolderExp_pos hs_h_pos hs_α_pos
  have ha_pos : 0 < a := by positivity
  have ha_lt1 : a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hc₀_pos : 0 < c₀ := mul_pos (by positivity) (lt_min hp.pos hq.pos)
  have hneg_log : 0 < -Real.log a := neg_pos.mpr (log_half_pow_neg hN)
  have hβ_coe : (β_nn : ℝ) = (s : ℝ) - μ := Real.coe_toNNReal _ (sub_pos.mpr hμ_lt).le
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  let L : ℝ := c₀ ^ μ * ((1 / (μ * Real.exp 1)) / (-Real.log a))
  refine exists_holderOnWith_prodFIF_of_scale_est hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα (Real.toNNReal_pos.mpr (sub_pos.mpr hμ_lt))
    (B₁ := L) (B₂ := (1 / (c₀ * a) ^ (s : ℝ)) * L) (by positivity) (by positivity)
    fun {m d} hm1 hlo hhi ↦ ?_
  have hd_pos : 0 < d := (by positivity : 0 < c₀ * a ^ (m + 1)).trans_le hlo
  have hmd_le : (m : ℝ) * d ^ (s : ℝ) ≤ L * d ^ (β_nn : ℝ) := by
    let x : ℝ := d / c₀
    have hx_pos : 0 < x := div_pos hd_pos hc₀_pos
    have hx_lt_am : x < a ^ m := (div_lt_iff₀ hc₀_pos).mpr
      (by dsimp only [a, c₀] at hhi ⊢; linarith)
    have hx_le1 : x ≤ 1 := hx_lt_am.le.trans (pow_le_one₀ ha_pos.le ha_lt1.le)
    have hm_lt_log : (m : ℝ) ≤ (-Real.log x) / (-Real.log a) := by
      rw [le_div_iff₀ hneg_log]
      have hlog_lt := Real.log_lt_log hx_pos hx_lt_am; rw [Real.log_pow] at hlog_lt; linarith
    have hmx_le : (m : ℝ) * x ^ μ ≤ (1 / (μ * Real.exp 1)) / (-Real.log a) :=
      ((mul_le_mul_of_nonneg_right hm_lt_log (by positivity)).trans_eq (by ring)).trans
        (div_le_div_of_nonneg_right (rpow_mul_neg_log_le hx_pos hx_le1 hμ_pos).2 hneg_log.le)
    have hcx : c₀ ^ μ * x ^ μ = d ^ μ := by
      rw [← Real.mul_rpow hc₀_pos.le hx_pos.le, mul_div_cancel₀ _ hc₀_pos.ne']
    rw [show (m : ℝ) * d ^ (s : ℝ) = c₀ ^ μ * ((m : ℝ) * x ^ μ) * d ^ (β_nn : ℝ) by
      rw [hβ_coe, show d ^ (s : ℝ) = d ^ μ * d ^ ((s : ℝ) - μ) by
        rw [← Real.rpow_add hd_pos, add_sub_cancel], ← hcx]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmx_le (by positivity))
      (by positivity)
  refine ⟨?_, ?_⟩
  · rw [show fifMaxScale p q N α / a ^ (s : ℝ) = 1 by
      rw [hscale, div_self (Real.rpow_pos_of_pos ha_pos _).ne'], sum_pow_eq_of_eq_one m]
    exact hmd_le
  · have hpow := maxScale_pow_le_dist_rpow ha_pos hc₀_pos (fifMaxScale_nonneg p q N α)
      (NNReal.coe_pos.mpr hs_pos) hscale.le hlo
    exact (hpow.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hm1)) (by positivity))).trans
      ((mul_le_mul_of_nonneg_left hmd_le (by positivity)).trans_eq (by ring))

private lemma exists_holderOnWith_prodFIF_of_rpow_lt_maxScale
    (hscale : ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ) < fifMaxScale p q N α) :
    ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal (fifCriticalExp p q N α))
      (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  let a : ℝ := (1 / 2 : ℝ) ^ N; let c₀ : ℝ := (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂
  let s : ℝ≥0 := fifHolderExp N s_h s_α; let γ : ℝ := fifCriticalExp p q N α
  have ha_pos : 0 < a := by positivity
  have hc₀_pos : 0 < c₀ := mul_pos (by positivity) (lt_min hp.pos hq.pos)
  have has_pos : 0 < a ^ (s : ℝ) := Real.rpow_pos_of_pos ha_pos _
  have hM_pos : 0 < fifMaxScale p q N α := has_pos.trans hscale
  have hγ_pos : 0 < γ := fifCriticalExp_pos hN hM_pos hadm.fifMaxScale_lt_one
  let γ_nn : ℝ≥0 := Real.toNNReal γ; let ρ : ℝ := fifMaxScale p q N α / a ^ (s : ℝ)
  have hρ_gt1 : 1 < ρ := (one_lt_div has_pos).mpr hscale
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr hρ_gt1
  let B₂ : ℝ := 1 / (c₀ * a) ^ γ
  refine exists_holderOnWith_prodFIF_of_scale_est hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα (Real.toNNReal_pos.mpr hγ_pos)
    (B₁ := (c₀ ^ (s : ℝ) / (ρ - 1)) * B₂) (B₂ := B₂) (by positivity) (by positivity)
    fun {m d} _ hlo hhi ↦ ?_
  have hd_pos : 0 < d := (by positivity : 0 < c₀ * a ^ (m + 1)).trans_le hlo
  have hpow : fifMaxScale p q N α ^ m ≤ B₂ * d ^ (γ_nn : ℝ) := by
    rw [Real.coe_toNNReal γ hγ_pos.le]
    exact maxScale_pow_le_dist_rpow ha_pos hc₀_pos hM_pos.le hγ_pos
      (rpow_fifCriticalExp hN hM_pos).symm.le hlo
  refine ⟨?_, hpow⟩
  have hd_s : d ^ (s : ℝ) ≤ c₀ ^ (s : ℝ) * (a ^ (s : ℝ)) ^ m :=
    (Real.rpow_le_rpow hd_pos.le hhi.le s.coe_nonneg).trans_eq (by
      rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_natCast a,
        ← Real.rpow_mul ha_pos.le, mul_comm (m : ℝ), Real.rpow_mul ha_pos.le, Real.rpow_natCast])
  have hcancel : ρ ^ m * d ^ (s : ℝ) ≤ c₀ ^ (s : ℝ) * fifMaxScale p q N α ^ m :=
    (mul_le_mul_of_nonneg_left hd_s (by positivity)).trans_eq
      (by dsimp only [ρ]; rw [← mul_assoc, mul_comm (ρ ^ m), mul_assoc, ← mul_pow,
        div_mul_cancel₀ _ has_pos.ne'])
  calc (∑ r : Fin m, ρ ^ r.1) * d ^ (s : ℝ)
      ≤ (1 / (ρ - 1)) * (ρ ^ m * d ^ (s : ℝ)) :=
        (mul_le_mul_of_nonneg_right (sum_pow_le_of_one_lt hρ_gt1 m) (by positivity)).trans_eq
          (by dsimp only [s]; ring)
    _ ≤ (c₀ ^ (s : ℝ) / (ρ - 1)) * fifMaxScale p q N α ^ m :=
        (mul_le_mul_of_nonneg_left hcancel (by positivity)).trans_eq (by ring)
    _ ≤ ((c₀ ^ (s : ℝ) / (ρ - 1)) * B₂) * d ^ (γ_nn : ℝ) :=
        (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)

/-- Subcritical Hölder regularity of `Papers.arxiv_2206_01920.prodFIF`: when $N \ge 1$, the
parameter functions $h_{\boldsymbol{\omega}\boldsymbol{\eta}}$ and
$\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}$ are Hölder continuous on $SG(p) \times SG(q)$ with
exponents $s_h \in (0, 1]$ and $s_{\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}} \in (0, 1]$, and
$\|\alpha\|_\infty < 2^{-N}$, the fractal interpolation function $f$ is $s$-Hölder continuous on
$SG(p) \times SG(q)$, where $s = \min\{s_h, s_\alpha\}$. -/
theorem exists_holderOnWith_prodFIF_of_lt (hscale : fifMaxScale p q N α < (1 / 2 : ℝ) ^ N) :
    ∃ C : ℝ≥0,
      HolderOnWith C (fifHolderExp N s_h s_α) (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  have ha_le : (1 / 2 : ℝ) ^ N ≤ ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ) :=
    (Real.rpow_one ((1 / 2 : ℝ) ^ N)).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (fifHolderExp_le_one hs_h_le))
  exact exists_holderOnWith_prodFIF_of_maxScale_lt_rpow hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα (hscale.trans_le ha_le)

/-- Critical Hölder regularity of `Papers.arxiv_2206_01920.prodFIF` (universal in $\mu$): when
$\|\alpha\|_\infty = 2^{-N}$, for every $\mu \in (0, s)$, the fractal interpolation function $f$
is $(s - \mu)$-Hölder continuous on $SG(p) \times SG(q)$. -/
theorem exists_holderOnWith_prodFIF_of_eq (hscale : fifMaxScale p q N α = (1 / 2 : ℝ) ^ N)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < (fifHolderExp N s_h s_α : ℝ)) :
    ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal ((fifHolderExp N s_h s_α : ℝ) - μ))
      (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  rcases (fifHolderExp_le_one (s_α := s_α) hs_h_le).lt_or_eq with hs_lt1 | hs_eq1
  · have hlt : fifMaxScale p q N α < ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ) := by
      rw [hscale]; exact (Real.rpow_one ((1 / 2 : ℝ) ^ N)).symm.trans_lt
        (Real.rpow_lt_rpow_of_exponent_gt (by positivity)
          (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) hs_lt1)
    obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_of_maxScale_lt_rpow hp hq hN hadm hs_h_pos
      hs_h_le hh hs_α_pos hs_α_le hα hlt
    exact holderOnWith_sierpinskiProd_of_le hp hq hC (Real.toNNReal_le_iff_le_coe.mpr (by linarith))
  · exact exists_holderOnWith_prodFIF_of_maxScale_eq_rpow hp hq hN hadm hs_h_pos hs_h_le hh
      hs_α_pos hs_α_le hα (by rw [hscale, hs_eq1, Real.rpow_one]) hμ_pos hμ_lt

/-- Critical Hölder regularity of `Papers.arxiv_2206_01920.prodFIF` (existential form): when
$\|\alpha\|_\infty = 2^{-N}$, there exists $\mu \in (0, 1)$ with $s - \mu > 0$ such that $f$ is
$(s - \mu)$-Hölder continuous on $SG(p) \times SG(q)$. -/
theorem exists_mu_holderOnWith_prodFIF_of_eq (hscale : fifMaxScale p q N α = (1 / 2 : ℝ) ^ N) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < (fifHolderExp N s_h s_α : ℝ) - μ ∧
      ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal ((fifHolderExp N s_h s_α : ℝ) - μ))
        (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  have hs_pos : 0 < (fifHolderExp N s_h s_α : ℝ) := fifHolderExp_pos hs_h_pos hs_α_pos
  have hs_le1 : (fifHolderExp N s_h s_α : ℝ) ≤ 1 := fifHolderExp_le_one hs_h_le
  exact ⟨(fifHolderExp N s_h s_α : ℝ) / 2, by linarith, by linarith, by linarith,
    exists_holderOnWith_prodFIF_of_eq hp hq hN hadm hs_h_pos hs_h_le hh hs_α_pos hs_α_le hα
      hscale (by linarith) (by linarith)⟩

/-- Exact critical-exponent Hölder regularity of `Papers.arxiv_2206_01920.prodFIF`: when
$\|\alpha\|_\infty > 2^{-N}$ and $\gamma_\alpha = \frac{\log \|\alpha\|_\infty}{\log(2^{-N})} < s$,
$f$ achieves the exact critical Hölder exponent $\gamma_\alpha$ on $SG(p) \times SG(q)$. -/
theorem exists_holderOnWith_prodFIF_critical_of_lt
    (hscale : (1 / 2 : ℝ) ^ N < fifMaxScale p q N α)
    (hcrit : fifCriticalExp p q N α < (fifHolderExp N s_h s_α : ℝ)) :
    ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal (fifCriticalExp p q N α))
      (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  have ha_pos : 0 < (1 / 2 : ℝ) ^ N := by positivity
  have hrpow_lt : ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ) < fifMaxScale p q N α := by
    rw [← rpow_fifCriticalExp hN (ha_pos.trans hscale)]
    exact Real.rpow_lt_rpow_of_exponent_gt ha_pos
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) hcrit
  exact exists_holderOnWith_prodFIF_of_rpow_lt_maxScale hp hq hN hadm hs_h_pos hs_h_le hh
    hs_α_pos hs_α_le hα hrpow_lt

/-- Supercritical Hölder regularity of `Papers.arxiv_2206_01920.prodFIF` up to
$\min\{s, \gamma_\alpha\}$: when $\|\alpha\|_\infty > 2^{-N}$, for every $\beta$ satisfying
$0 < \beta < \min\{s, \frac{\log \|\alpha\|_\infty}{\log(2^{-N})}\}$, $f$ is $\beta$-Hölder
continuous on $SG(p) \times SG(q)$. -/
theorem exists_holderOnWith_prodFIF_of_gt_lt_min
    (hscale : (1 / 2 : ℝ) ^ N < fifMaxScale p q N α) {β : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < min (fifHolderExp N s_h s_α : ℝ) (fifCriticalExp p q N α)) :
    ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal β) (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  have ha_pos : 0 < (1 / 2 : ℝ) ^ N := by positivity
  have ha_lt1 : (1 / 2 : ℝ) ^ N < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hM_rpow := rpow_fifCriticalExp hN (ha_pos.trans hscale)
  have hβ_s : β < (fifHolderExp N s_h s_α : ℝ) := hβ_lt.trans_le (min_le_left _ _)
  have hβ_γ : β < fifCriticalExp p q N α := hβ_lt.trans_le (min_le_right _ _)
  rcases lt_trichotomy (fifCriticalExp p q N α) (fifHolderExp N s_h s_α : ℝ) with hlt | heq | hgt
  · obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_critical_of_lt hp hq hN hadm hs_h_pos hs_h_le hh
      hs_α_pos hs_α_le hα hscale hlt
    exact holderOnWith_sierpinskiProd_of_le hp hq hC (Real.toNNReal_le_toNNReal hβ_γ.le)
  · obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_of_maxScale_eq_rpow hp hq hN hadm hs_h_pos
      hs_h_le hh hs_α_pos hs_α_le hα (by rw [← hM_rpow, heq])
      (μ := (fifHolderExp N s_h s_α : ℝ) - β) (sub_pos.mpr hβ_s) (by linarith)
    rw [sub_sub_cancel] at hC; exact ⟨C, hC⟩
  · have hrpow_gt : fifMaxScale p q N α < ((1 / 2 : ℝ) ^ N) ^ (fifHolderExp N s_h s_α : ℝ) := by
      rw [← hM_rpow]; exact Real.rpow_lt_rpow_of_exponent_gt ha_pos ha_lt1 hgt
    obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_of_maxScale_lt_rpow hp hq hN hadm hs_h_pos
      hs_h_le hh hs_α_pos hs_α_le hα hrpow_gt
    exact holderOnWith_sierpinskiProd_of_le hp hq hC (Real.toNNReal_le_iff_le_coe.mpr hβ_s.le)

/-- Unconditional supercritical Hölder continuity of `Papers.arxiv_2206_01920.prodFIF`: whenever
$\|\alpha\|_\infty > 2^{-N}$, there exists $\beta \in (0, 1)$ such that $f$ is $\beta$-Hölder
continuous on $SG(p) \times SG(q)$. -/
theorem exists_lambda_holderOnWith_prodFIF_of_gt
    (hscale : (1 / 2 : ℝ) ^ N < fifMaxScale p q N α) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal β) (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  have ha_pos : 0 < (1 / 2 : ℝ) ^ N := by positivity
  have hγ_pos := fifCriticalExp_pos hN (ha_pos.trans hscale) hadm.fifMaxScale_lt_one
  have hγ_lt1 := fifCriticalExp_lt_one hN hscale
  have hs_pos : 0 < (fifHolderExp N s_h s_α : ℝ) := fifHolderExp_pos hs_h_pos hs_α_pos
  let m₀ : ℝ := min (fifHolderExp N s_h s_α : ℝ) (fifCriticalExp p q N α)
  have hm₀_pos : 0 < m₀ := lt_min hs_pos hγ_pos
  have hm₀_lt1 : m₀ < 1 := (min_le_right _ _).trans_lt hγ_lt1
  exact ⟨m₀ / 2, by linarith, by linarith,
    exists_holderOnWith_prodFIF_of_gt_lt_min hp hq hN hadm hs_h_pos hs_h_le hh hs_α_pos hs_α_le hα
      hscale (by linarith) (by linarith)⟩

/-- Supercritical Hölder regularity under the shifted bound $s - 1 + \gamma_\alpha$: when
$\|\alpha\|_\infty > 2^{-N}$, we have $s - 1 + \frac{\log \|\alpha\|_\infty}{\log(2^{-N})} < 1$,
and for every $\beta$ satisfying $0 < \beta \le s - 1 + \frac{\log \|\alpha\|_\infty}
{\log(2^{-N})}$, the fractal interpolation function $f$ is $\beta$-Hölder continuous on
$SG(p) \times SG(q)$. -/
theorem exists_holderOnWith_prodFIF_of_le_shifted_bound
    (hscale : (1 / 2 : ℝ) ^ N < fifMaxScale p q N α) :
    (fifHolderExp N s_h s_α : ℝ) - 1 + fifCriticalExp p q N α < 1 ∧
      ∀ β : ℝ, 0 < β → β ≤ (fifHolderExp N s_h s_α : ℝ) - 1 + fifCriticalExp p q N α →
        ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal β) (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  have hs_le1 : (fifHolderExp N s_h s_α : ℝ) ≤ 1 := fifHolderExp_le_one hs_h_le
  have hγ_lt1 : fifCriticalExp p q N α < 1 := fifCriticalExp_lt_one hN hscale
  refine ⟨by linarith, fun β hβ_pos hβ_le ↦ ?_⟩
  rcases hs_le1.lt_or_eq with hs_lt1 | hs_eq1
  · exact exists_holderOnWith_prodFIF_of_gt_lt_min hp hq hN hadm hs_h_pos hs_h_le hh
      hs_α_pos hs_α_le hα hscale hβ_pos (lt_min (by linarith) (by linarith))
  · obtain ⟨C, hC⟩ := exists_holderOnWith_prodFIF_critical_of_lt hp hq hN hadm hs_h_pos hs_h_le hh
      hs_α_pos hs_α_le hα hscale (by linarith)
    exact holderOnWith_sierpinskiProd_of_le hp hq hC (Real.toNNReal_le_toNNReal (by linarith))

end HolderEngine

section SupercriticalCounterexample

open Set
open scoped NNReal

/-- Non-positivity of the shifted supercritical bound $s - 1 + \frac{\log \|\alpha\|_\infty}
{\log(2^{-N})}$: on `p = q = stdEquilateral (1 / 2)` at level $N = 1$ with $s_h =
s_{\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}} = 1/2$, $\alpha \equiv 3/4$, $h = 0$, and $z = 0$,
all supercritical Hölder hypotheses hold ($\|\alpha\|_\infty = 3/4 > 2^{-1}$), yet
$s - 1 + \frac{\log \|\alpha\|_\infty}{\log(2^{-1})} < 0$, so no $\beta > 0$ satisfies
$\beta \le s - 1 + \frac{\log \|\alpha\|_\infty}{\log(2^{-1})}$. -/
theorem counterexample_holder_case3_nonpos_bound :
    ∃ (p q : Fin 3 → Plane) (z : PlaneProd → ℝ) (α h : WordN 1 → WordN 1 → PlaneProd → ℝ)
      (K_h s_h : ℝ≥0) (K_α s_α : WordN 1 → WordN 1 → ℝ≥0),
      IsEquilateralTriangle p (1 / 2) ∧ IsEquilateralTriangle q (1 / 2) ∧
      IsAdmissibleFIFParams p q 1 z α h ∧
      (∀ u ∈ sierpinskiProd p q, ∀ v ∈ sierpinskiProd p q, dist u v ≤ 1) ∧
      0 < s_h ∧ (s_h : ℝ) ≤ 1 ∧
      (∀ ω η : WordN 1, HolderOnWith K_h s_h (h ω η) (sierpinskiProd p q)) ∧
      (∀ ω η : WordN 1, 0 < s_α ω η) ∧ (∀ ω η : WordN 1, (s_α ω η : ℝ) ≤ 1) ∧
      (∀ ω η : WordN 1, HolderOnWith (K_α ω η) (s_α ω η) (α ω η) (sierpinskiProd p q)) ∧
      (1 / 2 : ℝ) ^ 1 < fifMaxScale p q 1 α ∧
      (fifHolderExp 1 s_h s_α : ℝ) - 1 + fifCriticalExp p q 1 α < 0 ∧
      ¬∃ β : ℝ, 0 < β ∧ β ≤ (fifHolderExp 1 s_h s_α : ℝ) - 1 + fifCriticalExp p q 1 α := by
  let p := stdEquilateral (1 / 2)
  have hp := isEquilateralTriangle_stdEquilateral (ℓ := 1 / 2) (by norm_num)
  let α : WordN 1 → WordN 1 → PlaneProd → ℝ := fun _ _ _ ↦ 3 / 4
  let h : WordN 1 → WordN 1 → PlaneProd → ℝ := fun _ _ _ ↦ 0
  have hadm : IsAdmissibleFIFParams p p 1 (fun _ ↦ 0) α h := isAdmissibleFIFParams_iff.mpr
    ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ by norm_num [α], fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      isOverlapJoined_iff.mpr ⟨fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩⟩
  let s₀ : ℝ≥0 := 1 / 2; let s_α : WordN 1 → WordN 1 → ℝ≥0 := fun _ _ ↦ s₀
  let ω₀ : WordN 1 := ⟨[0], rfl⟩
  have hbranch : ∀ ω η : WordN 1, fifBranchScale p p (α ω η) = 3 / 4 := fun ω η ↦ by
    rw [fifBranchScale_def]
    have himg : (fun u ↦ |α ω η u|) '' sierpinskiProd p p = {3 / 4} := by
      ext y; simp only [mem_image, mem_singleton_iff, α]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
        fun hy ↦ let ⟨u₀, hu₀⟩ := sierpinskiProd_nonempty p p; ⟨u₀, hu₀, hy.symm⟩⟩
    rw [himg, csSup_singleton]
  have hmax : fifMaxScale p p 1 α = 3 / 4 := by
    rw [fifMaxScale_def]
    exact le_antisymm (Finset.sup'_le _ _ fun pair _ ↦ (hbranch pair.1 pair.2).le)
      ((hbranch ω₀ ω₀).symm.trans_le (Finset.le_sup'
        (fun pair : WordN 1 × WordN 1 ↦ fifBranchScale p p (α pair.1 pair.2))
        (Finset.mem_univ (ω₀, ω₀))))
  have hs_eq : (fifHolderExp 1 s₀ s_α : ℝ) = 1 / 2 := by
    rw [fifHolderExp_def, minAlphaHolderExp_def]
    rw [le_antisymm (Finset.inf'_le (fun pair : WordN 1 × WordN 1 ↦ s_α pair.1 pair.2)
      (Finset.mem_univ (ω₀, ω₀))) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl), min_self]
    norm_num [s₀]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ineq : 3 * Real.log 2 < 2 * Real.log 3 := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 3)
      (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
  have hcrit_eq : fifCriticalExp p p 1 α = 2 - Real.log 3 / Real.log 2 := by
    rw [fifCriticalExp_def, hmax, pow_one, one_div, Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.log_pow]; push_cast; field_simp [hlog2_pos.ne']; ring
  have hneg : (fifHolderExp 1 s₀ s_α : ℝ) - 1 + fifCriticalExp p p 1 α < 0 := by
    rw [hs_eq, hcrit_eq]
    linarith [(div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog2_pos).mpr
      (by linarith : (3 : ℝ) * Real.log 2 < Real.log 3 * 2)]
  exact ⟨p, p, fun _ ↦ 0, α, h, 0, s₀, fun _ _ ↦ 0, s_α, hp, hp, hadm,
    fun _ hu _ hv ↦ dist_le_one_sierpinskiProd_stdEquilateral_half hu hv,
    by norm_num [s₀], by norm_num [s₀],
    fun _ _ ↦ (HolderWith.const (C := 0) (r := s₀)).holderOnWith _,
    fun _ _ ↦ by norm_num [s_α, s₀], fun _ _ ↦ by norm_num [s_α, s₀],
    fun _ _ ↦ (HolderWith.const (C := 0) (r := s₀)).holderOnWith _,
    by rw [hmax]; norm_num, hneg, fun ⟨_, hβ0, hβ_le⟩ ↦ by linarith⟩

end SupercriticalCounterexample

end Papers.arxiv_2206_01920
