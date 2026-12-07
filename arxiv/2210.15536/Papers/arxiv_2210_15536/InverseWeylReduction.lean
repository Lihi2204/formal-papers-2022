module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Kira V. Khmelnytskaya,
   Vladislav V. Kravchenko, "Recovery of a potential on a quantum star graph from Weyl's
   matrix", arXiv:2210.15536, https://arxiv.org/abs/2210.15536, DOI:
   https://doi.org/10.3934/ipi.2023034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_15536.EdgeNSBF

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Reduction of the Inverse Weyl-Matrix Problem via NSBF

Formalization of Subsection 6.1 (*Calculation of coefficients $\{g_{i,n}(L_i)\}_{n=0}^N$ and
$\{s_{i,n}(L_i)\}_{n=0}^N$*) of Avdonin, Khmelnytskaya, and Kravchenko,
*Recovery of a potential on a quantum star graph from Weyl's matrix* (`arXiv:2210.15536v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

From the central-vertex continuity relations of `IsWeylMatrixAt G ρ W` and the edge NSBF
representations of $\varphi_i(\rho, L_i)$ and $S_j(\rho, L_j)$, the inverse problem for each row
$i$ reduces to infinite-series equations (6.2) and (6.3). Truncating at order
$N$ yields linear algebraic systems at `Fin m` sample points using either only (6.2)
($M_k = 0$, $3(N+1)$ unknowns) or any subset $J \subseteq \text{type2IndexSet } i$ of
(6.3) equations ($0 \le M_k \le M - 2$, $(M+1)(N+1)$ unknowns), together with explicit
residual bounds, convergence as $N \to \infty$, and equation/unknown count thresholds.

## Main declarations

* `Papers.arxiv_2210_15536.cycSucc`, `Papers.arxiv_2210_15536.cycSucc_ne`,
  `Papers.arxiv_2210_15536.type2IndexSet`, `Papers.arxiv_2210_15536.card_type2IndexSet`:
  cyclic edge indexing and type-2 equation index set.
* `Papers.arxiv_2210_15536.hasSum_weyl_type1`, `Papers.arxiv_2210_15536.tsum_weyl_type1`,
  `Papers.arxiv_2210_15536.hasSum_weyl_type2`, `Papers.arxiv_2210_15536.tsum_weyl_type2`:
  exact infinite-series equations (6.2) and (6.3).
* `Papers.arxiv_2210_15536.type1SystemEval`, `Papers.arxiv_2210_15536.type1SystemRhs`,
  `Papers.arxiv_2210_15536.type1Matrix`, `Papers.arxiv_2210_15536.type1Rhs`,
  `Papers.arxiv_2210_15536.type1TrueVec`,
  `Papers.arxiv_2210_15536.type1_mulVec_trueVec_sub_rhs_norm_le`,
  `Papers.arxiv_2210_15536.tendsto_type1_residual_zero`: truncated $M_k = 0$ system, residual
  bounds, and convergence.
* `Papers.arxiv_2210_15536.type2SystemEval`, `Papers.arxiv_2210_15536.type2SystemRhs`,
  `Papers.arxiv_2210_15536.subsetSystemMatrix`, `Papers.arxiv_2210_15536.subsetSystemRhs`,
  `Papers.arxiv_2210_15536.fullSystemTrueVec`,
  `Papers.arxiv_2210_15536.subsetSystem_mulVec_trueVec_sub_rhs_norm_le`,
  `Papers.arxiv_2210_15536.tendsto_subsetSystem_residual_zero`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_strip_type1_normalized_residual_zero`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_strip_type2_residual_zero`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_strip_type2_normalized_residual_zero`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_bounded_strip_type1_residual_zero`:
  general $0 \le M_k \le M - 2$ systems, residual bounds, and grid/strip convergence.
* `Papers.arxiv_2210_15536.card_type1Unknowns`,
  `Papers.arxiv_2210_15536.card_fullSystemUnknowns`,
  `Papers.arxiv_2210_15536.card_subsetSystemRows`,
  `Papers.arxiv_2210_15536.card_fullSystemRows`,
  `Papers.arxiv_2210_15536.ceil_fullSystem_le_iff`,
  `Papers.arxiv_2210_15536.card_type1Unknowns_le_iff`: unknown/equation counts and
  overdeterminedness thresholds.

## Source correspondence

* `Weyl3.tex` (`\subsection{Calculation of coefficients ...}`,
  Eqs. (6.2)–(6.3)): all definitions and theorems in this module.

## Formalization Notes

* The uniform-convergence residual lemmas `tendstoUniformlyOn_strip_type1_normalized_residual_zero`,
  `tendstoUniformlyOn_strip_type2_residual_zero`,
  `tendstoUniformlyOn_strip_type2_normalized_residual_zero`, and
  `tendstoUniformlyOn_bounded_strip_type1_residual_zero` quantify over arbitrary subsets $S$ of the
  strip or bounded rectangle where `IsWeylMatrixAt G ρ (W ρ)` holds (avoiding the real Dirichlet
  eigenvalues of $G$ where $\mathbf{M}(\rho^2)$ has singularities); unconditional non-real strip
  and compact non-real instantiations for `weylMatrix G` are proved in `InverseProblem.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_15536

open Complex Filter MeasureTheory Set
open scoped Real Topology Matrix

/-! ### Cyclic edge indexing and type-2 index set -/

/-- Cyclic successor on `Fin M` mapping `i` to `(i + 1) mod M` (wrapping `M - 1` to `0`). -/
def cycSucc {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem cycSucc_def {M : ℕ} (i : Fin M) :
    cycSucc i = ⟨(i.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

@[simp] theorem cycSucc_val {M : ℕ} (i : Fin M) : (cycSucc i).val = (i.val + 1) % M := by rfl

/-- Injectivity of `cycSucc` on `Fin M`. -/
theorem cycSucc_injective (M : ℕ) : Function.Injective (@cycSucc M) := by
  intro j k hjk
  have hval : (j.val + 1) % M = (k.val + 1) % M := congrArg Fin.val hjk
  ext
  have hj1 := j.isLt; have hk1 := k.isLt
  by_cases hj : j.val + 1 < M <;> by_cases hk : k.val + 1 < M
  · rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hval; omega
  · have hkj : k.val + 1 = M := by omega
    rw [Nat.mod_eq_of_lt hj, hkj, Nat.mod_self] at hval; omega
  · have hji : j.val + 1 = M := by omega
    rw [hji, Nat.mod_self, Nat.mod_eq_of_lt hk] at hval; omega
  · omega

/-- For $M \ge 2$, `cycSucc i ≠ i`. -/
theorem cycSucc_ne {M : ℕ} (hM : 2 ≤ M) (i : Fin M) : cycSucc i ≠ i := by
  intro h
  have hval : (i.val + 1) % M = i.val := congrArg Fin.val h
  have hi1 := i.isLt
  by_cases hi : i.val + 1 < M
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have hlast : i.val + 1 = M := by omega
    rw [hlast, Nat.mod_self] at hval; omega

private def cycPred {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma cycSucc_cycPred {M : ℕ} (i : Fin M) : cycSucc (cycPred i) = i := by
  have hpos : 0 < M := Nat.zero_lt_of_lt i.isLt
  ext
  simp only [cycSucc_val, cycPred]
  have h1 : ((i.val + M - 1) % M + 1) % M = (i.val + M - 1 + 1) % M := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show i.val + M - 1 + 1 = i.val + M by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

private lemma cycPred_ne {M : ℕ} (hM : 2 ≤ M) (i : Fin M) : cycPred i ≠ i := by
  intro h
  have hs := congrArg cycSucc h
  rw [cycSucc_cycPred] at hs
  exact cycSucc_ne hM i hs.symm

/-- Index set of type-2 equations for row $i$:
`{j : Fin M | j ≠ i ∧ cycSucc j ≠ i}`. -/
def type2IndexSet {M : ℕ} (i : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ cycSucc j ≠ i

theorem type2IndexSet_def {M : ℕ} (i : Fin M) :
    type2IndexSet i = Finset.univ.filter fun j ↦ j ≠ i ∧ cycSucc j ≠ i := by rfl

@[simp] theorem mem_type2IndexSet {M : ℕ} (i j : Fin M) :
    j ∈ type2IndexSet i ↔ j ≠ i ∧ cycSucc j ≠ i := by simp [type2IndexSet]

theorem ne_of_mem_type2IndexSet {M : ℕ} {i j : Fin M} (hj : j ∈ type2IndexSet i) : j ≠ i :=
  ((mem_type2IndexSet i j).mp hj).1

theorem cycSucc_ne_of_mem_type2IndexSet {M : ℕ} {i j : Fin M} (hj : j ∈ type2IndexSet i) :
    cycSucc j ≠ i :=
  ((mem_type2IndexSet i j).mp hj).2

/-- For $M \ge 2$, there are exactly $M - 2$ type-2 equation indices for each row $i$. -/
theorem card_type2IndexSet {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    (type2IndexSet i).card = M - 2 := by
  have heq : type2IndexSet i = (Finset.univ.erase i).erase (cycPred i) := by
    ext j
    simp only [mem_type2IndexSet, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hji, hsi⟩ ↦ ⟨fun hp ↦ hsi (by rw [hp, cycSucc_cycPred]), hji⟩,
      fun ⟨hp, hji⟩ ↦ ⟨hji, fun hs ↦ hp (cycSucc_injective M (hs.trans (cycSucc_cycPred i).symm))⟩⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨cycPred_ne hM i, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-! ### Exact infinite-series equations (6.2) and (6.3) -/

private lemma end_mem_Icc {M : ℕ} (G : StarGraphData M) (i : Fin M) : G.L i ∈ Icc 0 (G.L i) :=
  ⟨(G.hL i).le, le_rfl⟩

/-- Scaled NSBF series expansion of $\rho S_i(\rho, x)$ valid for all $\rho \in \mathbb{C}$ and
$x \in [0, L_i]$ (including $\rho = 0$). -/
theorem hasSum_mul_edgeSin_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x))
      (ρ * edgeSin G i ρ x - sin (ρ * x)) := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp only [zero_mul, mul_zero, Complex.sin_zero, sub_zero,
      Complex.sphericalBesselJ_succ_zero_arg]
    exact (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)
  · have hs := (hasSum_edgeSin_nsbf_of_ne_zero G i hρ hx).mul_left ρ
    have htarget : ρ * (edgeSin G i ρ x - sin (ρ * x) / ρ) =
        ρ * edgeSin G i ρ x - sin (ρ * x) := by field_simp [hρ]
    rw [htarget] at hs
    refine hs.congr_fun fun n ↦ ?_
    field_simp [hρ]

/-- `tsum` form of the scaled NSBF expansion for $\rho S_i(\rho, x)$ on $\mathbb{C}$. -/
theorem tsum_mul_edgeSin_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    ρ * edgeSin G i ρ x = sin (ρ * x) + ∑' n : ℕ, (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
      sphericalBesselJ (2 * n + 1) (ρ * x) := by
  rw [(hasSum_mul_edgeSin_nsbf G i ρ hx).tsum_eq]; ring

/-- Exact `HasSum` form of the type-1 infinite-series equation (6.2). -/
theorem hasSum_weyl_type1 {M : ℕ} {G : StarGraphData M} {ρ : ℂ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : IsWeylMatrixAt G ρ W) (hM : 2 ≤ M) (i : Fin M) :
    HasSum (fun n : ℕ ↦
        ρ * ((-1 : ℂ) ^ n * (edgePhiCoeff G i n (G.L i) : ℂ) *
          sphericalBesselJ (2 * n) (ρ * G.L i)) +
        W i i * ((-1 : ℂ) ^ n * (edgeSinCoeff G i n (G.L i) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L i)) -
        W i (cycSucc i) * ((-1 : ℂ) ^ n * (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L (cycSucc i))))
      (W i (cycSucc i) * sin (ρ * G.L (cycSucc i)) - ρ * cos (ρ * G.L i) -
        W i i * sin (ρ * G.L i)) := by
  have h1 := (hasSum_edgePhi_nsbf G i ρ (end_mem_Icc G i)).mul_left ρ
  have h2 := (hasSum_mul_edgeSin_nsbf G i ρ (end_mem_Icc G i)).mul_left (W i i)
  have h3 := (hasSum_mul_edgeSin_nsbf G (cycSucc i) ρ
    (end_mem_Icc G (cycSucc i))).mul_left (W i (cycSucc i))
  have hcomb := (h1.add h2).sub h3
  have hcont := ((isWeylMatrixAt_iff G ρ W).mp hW).1 i (cycSucc i) (cycSucc_ne hM i)
  have htarget :
      ρ * (edgePhi G i ρ (G.L i) - cos (ρ * G.L i)) +
        W i i * (ρ * edgeSin G i ρ (G.L i) - sin (ρ * G.L i)) -
        W i (cycSucc i) * (ρ * edgeSin G (cycSucc i) ρ (G.L (cycSucc i)) -
          sin (ρ * G.L (cycSucc i))) =
        W i (cycSucc i) * sin (ρ * G.L (cycSucc i)) - ρ * cos (ρ * G.L i) -
          W i i * sin (ρ * G.L i) := by linear_combination ρ * hcont
  rwa [htarget] at hcomb

/-- Exact `tsum` form of the type-1 infinite-series equation (6.2). -/
theorem tsum_weyl_type1 {M : ℕ} {G : StarGraphData M} {ρ : ℂ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : IsWeylMatrixAt G ρ W) (hM : 2 ≤ M) (i : Fin M) :
    ρ * (∑' n : ℕ, (-1 : ℂ) ^ n * (edgePhiCoeff G i n (G.L i) : ℂ) *
        sphericalBesselJ (2 * n) (ρ * G.L i)) +
      W i i * (∑' n : ℕ, (-1 : ℂ) ^ n * (edgeSinCoeff G i n (G.L i) : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * G.L i)) -
      W i (cycSucc i) * (∑' n : ℕ, (-1 : ℂ) ^ n *
        (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * G.L (cycSucc i))) =
      W i (cycSucc i) * sin (ρ * G.L (cycSucc i)) - ρ * cos (ρ * G.L i) -
        W i i * sin (ρ * G.L i) := by
  rw [(hasSum_edgePhi_nsbf G i ρ (end_mem_Icc G i)).tsum_eq,
    (hasSum_mul_edgeSin_nsbf G i ρ (end_mem_Icc G i)).tsum_eq,
    (hasSum_mul_edgeSin_nsbf G (cycSucc i) ρ (end_mem_Icc G (cycSucc i))).tsum_eq]
  have hcont := ((isWeylMatrixAt_iff G ρ W).mp hW).1 i (cycSucc i) (cycSucc_ne hM i)
  linear_combination ρ * hcont

private lemma weyl_type2_continuity {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) {i j : Fin M}
    (hj : j ∈ type2IndexSet i) :
    W i j * edgeSin G j ρ (G.L j) =
      W i (cycSucc j) * edgeSin G (cycSucc j) ρ (G.L (cycSucc j)) :=
  let hW1 := ((isWeylMatrixAt_iff G ρ W).mp hW).1
  (hW1 i j (ne_of_mem_type2IndexSet hj)).symm.trans
    (hW1 i (cycSucc j) (cycSucc_ne_of_mem_type2IndexSet hj))

/-- Exact `HasSum` form of the type-2 infinite-series equation (6.3) for
`j ∈ type2IndexSet i`. -/
theorem hasSum_weyl_type2 {M : ℕ} {G : StarGraphData M} {ρ : ℂ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : IsWeylMatrixAt G ρ W) {i j : Fin M} (hj : j ∈ type2IndexSet i) :
    HasSum (fun n : ℕ ↦
        W i j * ((-1 : ℂ) ^ n * (edgeSinCoeff G j n (G.L j) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L j)) -
        W i (cycSucc j) * ((-1 : ℂ) ^ n * (edgeSinCoeff G (cycSucc j) n (G.L (cycSucc j)) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L (cycSucc j))))
      (W i (cycSucc j) * sin (ρ * G.L (cycSucc j)) - W i j * sin (ρ * G.L j)) := by
  have h1 := (hasSum_mul_edgeSin_nsbf G j ρ (end_mem_Icc G j)).mul_left (W i j)
  have h2 := (hasSum_mul_edgeSin_nsbf G (cycSucc j) ρ
    (end_mem_Icc G (cycSucc j))).mul_left (W i (cycSucc j))
  have hcomb := h1.sub h2
  have hcont := weyl_type2_continuity hW hj
  have htarget :
      W i j * (ρ * edgeSin G j ρ (G.L j) - sin (ρ * G.L j)) -
        W i (cycSucc j) * (ρ * edgeSin G (cycSucc j) ρ (G.L (cycSucc j)) -
          sin (ρ * G.L (cycSucc j))) =
        W i (cycSucc j) * sin (ρ * G.L (cycSucc j)) - W i j * sin (ρ * G.L j) := by
    linear_combination ρ * hcont
  rwa [htarget] at hcomb

/-- Exact `tsum` form of the type-2 infinite-series equation (6.3) for
`j ∈ type2IndexSet i`. -/
theorem tsum_weyl_type2 {M : ℕ} {G : StarGraphData M} {ρ : ℂ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : IsWeylMatrixAt G ρ W) {i j : Fin M} (hj : j ∈ type2IndexSet i) :
    W i j * (∑' n : ℕ, (-1 : ℂ) ^ n * (edgeSinCoeff G j n (G.L j) : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * G.L j)) -
      W i (cycSucc j) * (∑' n : ℕ, (-1 : ℂ) ^ n *
        (edgeSinCoeff G (cycSucc j) n (G.L (cycSucc j)) : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * G.L (cycSucc j))) =
      W i (cycSucc j) * sin (ρ * G.L (cycSucc j)) - W i j * sin (ρ * G.L j) := by
  rw [(hasSum_mul_edgeSin_nsbf G j ρ (end_mem_Icc G j)).tsum_eq,
    (hasSum_mul_edgeSin_nsbf G (cycSucc j) ρ (end_mem_Icc G (cycSucc j))).tsum_eq]
  have hcont := weyl_type2_continuity hW hj
  linear_combination ρ * hcont

/-! ### Truncated type-1 and type-2 evaluation operators -/

/-- Left-hand side of the truncated type-1 equation (6.2) at spectral parameter $\rho$
and truncation order $N$ for candidate coefficients `(g, s₁, s₂)`. -/
def type1SystemEval {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ) (ρ : ℂ) (N : ℕ)
    (i : Fin M) (g s₁ s₂ : Fin (N + 1) → ℂ) : ℂ :=
  ρ * ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * g n * sphericalBesselJ (2 * (n : ℕ)) (ρ * G.L i) +
    W i i * ∑ n : Fin (N + 1),
      (-1 : ℂ) ^ (n : ℕ) * s₁ n * sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L i) -
    W i (cycSucc i) * ∑ n : Fin (N + 1),
      (-1 : ℂ) ^ (n : ℕ) * s₂ n * sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L (cycSucc i))

theorem type1SystemEval_def {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ) (ρ : ℂ)
    (N : ℕ) (i : Fin M) :
    type1SystemEval G W ρ N i = fun g s₁ s₂ ↦
      ρ * ∑ n : Fin (N + 1),
          (-1 : ℂ) ^ (n : ℕ) * g n * sphericalBesselJ (2 * (n : ℕ)) (ρ * G.L i) +
        W i i * ∑ n : Fin (N + 1),
          (-1 : ℂ) ^ (n : ℕ) * s₁ n * sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L i) -
        W i (cycSucc i) * ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * s₂ n *
          sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L (cycSucc i)) := by rfl

@[simp] theorem type1SystemEval_apply {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ)
    (ρ : ℂ) (N : ℕ) (i : Fin M) (g s₁ s₂ : Fin (N + 1) → ℂ) :
    type1SystemEval G W ρ N i g s₁ s₂ =
      ρ * ∑ n : Fin (N + 1),
          (-1 : ℂ) ^ (n : ℕ) * g n * sphericalBesselJ (2 * (n : ℕ)) (ρ * G.L i) +
        W i i * ∑ n : Fin (N + 1),
          (-1 : ℂ) ^ (n : ℕ) * s₁ n * sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L i) -
        W i (cycSucc i) * ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * s₂ n *
          sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L (cycSucc i)) := by rfl

/-- Right-hand side of the type-1 equation (6.2) at spectral parameter $\rho$. -/
def type1SystemRhs {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ) (ρ : ℂ)
    (i : Fin M) : ℂ :=
  W i (cycSucc i) * sin (ρ * G.L (cycSucc i)) - ρ * cos (ρ * G.L i) - W i i * sin (ρ * G.L i)

theorem type1SystemRhs_def {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ)
    (ρ : ℂ) :
    type1SystemRhs G W ρ = fun i ↦
      W i (cycSucc i) * sin (ρ * G.L (cycSucc i)) - ρ * cos (ρ * G.L i) -
        W i i * sin (ρ * G.L i) := by rfl

@[simp] theorem type1SystemRhs_apply {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ)
    (ρ : ℂ) (i : Fin M) :
    type1SystemRhs G W ρ i =
      W i (cycSucc i) * sin (ρ * G.L (cycSucc i)) - ρ * cos (ρ * G.L i) -
        W i i * sin (ρ * G.L i) := by rfl

/-- Left-hand side of the truncated type-2 equation (6.3) at spectral parameter $\rho$,
edge row $i$, equation index $j$, and truncation order $N$. -/
def type2SystemEval {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ) (ρ : ℂ) (N : ℕ)
    (i j : Fin M) (s : Fin M → Fin (N + 1) → ℂ) : ℂ :=
  W i j * ∑ n : Fin (N + 1),
      (-1 : ℂ) ^ (n : ℕ) * s j n * sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L j) -
    W i (cycSucc j) * ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * s (cycSucc j) n *
      sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L (cycSucc j))

theorem type2SystemEval_def {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ) (ρ : ℂ)
    (N : ℕ) (i j : Fin M) :
    type2SystemEval G W ρ N i j = fun s ↦
      W i j * ∑ n : Fin (N + 1),
          (-1 : ℂ) ^ (n : ℕ) * s j n * sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L j) -
        W i (cycSucc j) * ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * s (cycSucc j) n *
          sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L (cycSucc j)) := by rfl

@[simp] theorem type2SystemEval_apply {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ)
    (ρ : ℂ) (N : ℕ) (i j : Fin M) (s : Fin M → Fin (N + 1) → ℂ) :
    type2SystemEval G W ρ N i j s =
      W i j * ∑ n : Fin (N + 1),
          (-1 : ℂ) ^ (n : ℕ) * s j n * sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L j) -
        W i (cycSucc j) * ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * s (cycSucc j) n *
          sphericalBesselJ (2 * (n : ℕ) + 1) (ρ * G.L (cycSucc j)) := by rfl

/-- Right-hand side of the type-2 equation (6.3) at spectral parameter $\rho$. -/
def type2SystemRhs {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ) (ρ : ℂ)
    (i j : Fin M) : ℂ :=
  W i (cycSucc j) * sin (ρ * G.L (cycSucc j)) - W i j * sin (ρ * G.L j)

theorem type2SystemRhs_def {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ) (ρ : ℂ)
    (i : Fin M) :
    type2SystemRhs G W ρ i = fun j ↦
      W i (cycSucc j) * sin (ρ * G.L (cycSucc j)) - W i j * sin (ρ * G.L j) := by rfl

@[simp] theorem type2SystemRhs_apply {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ)
    (ρ : ℂ) (i j : Fin M) :
    type2SystemRhs G W ρ i j =
      W i (cycSucc j) * sin (ρ * G.L (cycSucc j)) - W i j * sin (ρ * G.L j) := by rfl

/-! ### Private endpoint tail helpers and exact residual bounds -/

private lemma memLp_povznerLevitanKernel_unit {M : ℕ} (G : StarGraphData M) (i : Fin M) :
    MemLp (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hcont : ContinuousOn
      (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u))
      (Icc (-1 : ℝ) 1) := by
    refine (SturmLiouville.continuousOn_povznerLevitanKernel (G.hL i) (G.hq i)).comp
      (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id)) fun u hu ↦ ?_
    dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
    have hL := (G.hL i).le
    exact ⟨⟨hL, le_rfl⟩, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound
    ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact hC u (Ioo_subset_Icc_self hu)

private lemma cosh_im_mul_le_cosh_of_abs_le {ρ : ℂ} {x B : ℝ} (hx : 0 < x) (hB : |ρ.im| ≤ B) :
    Real.cosh (ρ * x).im ≤ Real.cosh (B * x) := by
  have him : (ρ * (x : ℂ)).im = ρ.im * x := by simp
  rw [him, ← Real.cosh_abs (ρ.im * x), ← Real.cosh_abs (B * x), abs_mul, abs_of_pos hx,
    abs_mul, abs_of_pos hx]
  have h1 : |ρ.im| * x ≤ |B| * x := mul_le_mul_of_nonneg_right (hB.trans (le_abs_self B)) hx.le
  have h0 : 0 ≤ (Real.exp (|B| * x) - Real.exp (|ρ.im| * x)) *
      (1 - Real.exp (-(|ρ.im| * x + |B| * x))) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h1))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hexp (y : ℝ) : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (Real.exp (|B| * x) - Real.exp (|ρ.im| * x)) *
      (1 - Real.exp (-(|ρ.im| * x + |B| * x))) =
      (Real.exp (|B| * x) + Real.exp (-(|B| * x))) -
        (Real.exp (|ρ.im| * x) + Real.exp (-(|ρ.im| * x))) := by
    rw [neg_add, Real.exp_add]
    linear_combination -Real.exp (-(|ρ.im| * x)) * hexp (|B| * x) +
      Real.exp (-(|B| * x)) * hexp (|ρ.im| * x)
  rw [Real.cosh_eq, Real.cosh_eq]; linarith

private lemma strip_even_nonneg {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (B : ℝ) :
    0 ≤ G.L i * legendreEvenTail N
      (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
      Real.sqrt 2 * Real.cosh (B * G.L i) := by
  have hL := (G.hL i).le
  have ht := legendreEvenTail_nonneg N
    (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u))
  have hc := (Real.cosh_pos (B * G.L i)).le
  positivity

private lemma strip_odd_nonneg {M : ℕ} (G : StarGraphData M) (j : Fin M) (N : ℕ) (B : ℝ) :
    0 ≤ G.L j * legendreOddTail N
      (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
      Real.sqrt 2 * Real.cosh (B * G.L j) := by
  have hL := (G.hL j).le
  have ht := legendreOddTail_nonneg N
    (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u))
  have hc := (Real.cosh_pos (B * G.L j)).le
  positivity

private lemma tendsto_strip_even_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (B : ℝ) :
    Tendsto (fun N : ℕ ↦ G.L i * legendreEvenTail N
      (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
      Real.sqrt 2 * Real.cosh (B * G.L i)) atTop (nhds 0) := by
  simpa [mul_assoc] using
    ((tendsto_legendreEvenTail (memLp_povznerLevitanKernel_unit G i)).const_mul (G.L i)).mul_const
      (Real.sqrt 2 * Real.cosh (B * G.L i))

private lemma tendsto_strip_odd_zero {M : ℕ} (G : StarGraphData M) (j : Fin M) (B : ℝ) :
    Tendsto (fun N : ℕ ↦ G.L j * legendreOddTail N
      (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
      Real.sqrt 2 * Real.cosh (B * G.L j)) atTop (nhds 0) := by
  simpa [mul_assoc] using
    ((tendsto_legendreOddTail (memLp_povznerLevitanKernel_unit G j)).const_mul (G.L j)).mul_const
      (Real.sqrt 2 * Real.cosh (B * G.L j))

private lemma endPhi_term_le {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    {ρ : ℂ} {a A B : ℝ} (ha : a ≤ A) (hA0 : 0 ≤ A) (hB : |ρ.im| ≤ B) :
    a * (G.L i * legendreEvenTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
        Real.sqrt 2 * Real.cosh (ρ * G.L i).im) ≤
      A * (G.L i * legendreEvenTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L i)) := by
  have hL := (G.hL i).le
  have ht := legendreEvenTail_nonneg N
    (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u))
  have hc0 := (Real.cosh_pos (ρ * G.L i).im).le
  exact mul_le_mul ha
    (mul_le_mul_of_nonneg_left (cosh_im_mul_le_cosh_of_abs_le (G.hL i) hB) (by positivity))
    (by positivity) hA0

private lemma endSin_term_le {M : ℕ} (G : StarGraphData M) (j : Fin M) (N : ℕ)
    {ρ : ℂ} {a A B : ℝ} (ha : a ≤ A) (hA0 : 0 ≤ A) (hB : |ρ.im| ≤ B) :
    a * (G.L j * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
        Real.sqrt 2 * Real.cosh (ρ * G.L j).im) ≤
      A * (G.L j * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L j)) := by
  have hL := (G.hL j).le
  have ht := legendreOddTail_nonneg N
    (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u))
  have hc0 := (Real.cosh_pos (ρ * G.L j).im).le
  exact mul_le_mul ha
    (mul_le_mul_of_nonneg_left (cosh_im_mul_le_cosh_of_abs_le (G.hL j) hB) (by positivity))
    (by positivity) hA0

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (nhds 0)) :
    Tendsto (fun N ↦ ∑ x ∈ s, f x N) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendstoUniformlyOn_strip_zero_of_bound {S : Set ℂ} {F : ℕ → ℂ → ℂ} {bd : ℕ → ℝ}
    (hbd_nn : ∀ N, 0 ≤ bd N) (htend : Tendsto bd atTop (nhds 0))
    (hle : ∀ N, ∀ ρ ∈ S, ‖F N ρ‖ ≤ bd N) :
    TendstoUniformlyOn F (fun _ ↦ 0) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN ρ hρ ↦ ?_⟩
  have hε0 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbd_nn N)] at hε0
  rw [Complex.dist_eq, zero_sub, norm_neg]
  exact (hle N ρ hρ).trans_lt hε0

/-- Exact identity relating the truncated type-1 residual at the true NSBF coefficients to the
endpoint partial sums $\varphi_{i,N}$ and $\rho S_{j,N}$. -/
theorem type1SystemEval_true_eq {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ)
    (ρ : ℂ) (N : ℕ) (i : Fin M) :
    type1SystemEval G W ρ N i
        (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
      type1SystemRhs G W ρ i =
        ρ * edgePhiPartial G i N ρ (G.L i) +
          W i i * (ρ * edgeSinPartial G i N ρ (G.L i)) -
          W i (cycSucc i) * (ρ * edgeSinPartial G (cycSucc i) N ρ (G.L (cycSucc i))) := by
  simp only [type1SystemEval_apply, type1SystemRhs_apply]
  rw [Fin.sum_univ_eq_sum_range (f := fun n ↦
        (-1 : ℂ) ^ n * (edgePhiCoeff G i n (G.L i) : ℂ) *
          sphericalBesselJ (2 * n) (ρ * G.L i)),
    Fin.sum_univ_eq_sum_range (f := fun n ↦
        (-1 : ℂ) ^ n * (edgeSinCoeff G i n (G.L i) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L i)),
    Fin.sum_univ_eq_sum_range (f := fun n ↦
        (-1 : ℂ) ^ n * (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L (cycSucc i))),
    edgePhiPartial_eq, mul_edgeSinPartial_eq, mul_edgeSinPartial_eq]
  ring

/-- Exact residual representation of the truncated type-1 equation at the true NSBF
coefficients when `IsWeylMatrixAt G ρ W` and $M \ge 2$. -/
theorem type1SystemEval_true_sub_rhs_of_isWeylMatrixAt {M : ℕ} {G : StarGraphData M}
    {W : Matrix (Fin M) (Fin M) ℂ} {ρ : ℂ} (hW : IsWeylMatrixAt G ρ W) (hM : 2 ≤ M)
    (N : ℕ) (i : Fin M) :
    type1SystemEval G W ρ N i
        (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
      type1SystemRhs G W ρ i =
        -(ρ * (edgePhi G i ρ (G.L i) - edgePhiPartial G i N ρ (G.L i)) +
          W i i * (ρ * (edgeSin G i ρ (G.L i) - edgeSinPartial G i N ρ (G.L i))) -
          W i (cycSucc i) * (ρ * (edgeSin G (cycSucc i) ρ (G.L (cycSucc i)) -
            edgeSinPartial G (cycSucc i) N ρ (G.L (cycSucc i))))) := by
  rw [type1SystemEval_true_eq]
  have hcont := ((isWeylMatrixAt_iff G ρ W).mp hW).1 i (cycSucc i) (cycSucc_ne hM i)
  linear_combination ρ * hcont

/-- Pointwise residual norm bound for the truncated type-1 equation at the true NSBF
coefficients. -/
theorem norm_type1SystemEval_true_sub_rhs_le {M : ℕ} {G : StarGraphData M}
    {W : Matrix (Fin M) (Fin M) ℂ} {ρ : ℂ} (hW : IsWeylMatrixAt G ρ W) (hM : 2 ≤ M)
    (N : ℕ) (i : Fin M) :
    ‖type1SystemEval G W ρ N i
        (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
      type1SystemRhs G W ρ i‖ ≤
      ‖ρ‖ * (G.L i * legendreEvenTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (ρ * G.L i).im) +
        ‖W i i‖ * (G.L i * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (ρ * G.L i).im) +
        ‖W i (cycSucc i)‖ * (G.L (cycSucc i) * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q (cycSucc i)) (G.L (cycSucc i))
            (G.L (cycSucc i) * u)) *
          Real.sqrt 2 * Real.cosh (ρ * G.L (cycSucc i)).im) := by
  rw [type1SystemEval_true_sub_rhs_of_isWeylMatrixAt hW hM N i, norm_neg]
  have h1 := norm_edgePhi_sub_edgePhiPartial_le G i N ρ (end_mem_Icc G i)
  have h2 := norm_mul_edgeSin_sub_edgeSinPartial_le G i N ρ (end_mem_Icc G i)
  have h3 := norm_mul_edgeSin_sub_edgeSinPartial_le G (cycSucc i) N ρ (end_mem_Icc G (cycSucc i))
  have htri : ‖ρ * (edgePhi G i ρ (G.L i) - edgePhiPartial G i N ρ (G.L i)) +
      W i i * (ρ * (edgeSin G i ρ (G.L i) - edgeSinPartial G i N ρ (G.L i))) -
      W i (cycSucc i) * (ρ * (edgeSin G (cycSucc i) ρ (G.L (cycSucc i)) -
        edgeSinPartial G (cycSucc i) N ρ (G.L (cycSucc i))))‖ ≤
      ‖ρ‖ * ‖edgePhi G i ρ (G.L i) - edgePhiPartial G i N ρ (G.L i)‖ +
        ‖W i i‖ * ‖ρ * (edgeSin G i ρ (G.L i) - edgeSinPartial G i N ρ (G.L i))‖ +
        ‖W i (cycSucc i)‖ * ‖ρ * (edgeSin G (cycSucc i) ρ (G.L (cycSucc i)) -
          edgeSinPartial G (cycSucc i) N ρ (G.L (cycSucc i)))‖ := by
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq ?_
    simp only [norm_mul]
  exact htri.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))

/-- Exact identity relating the truncated type-2 residual at the true NSBF coefficients to the
endpoint partial sums $\rho S_{j,N}$ and $\rho S_{\mathrm{cyc}(j), N}$. -/
theorem type2SystemEval_true_eq {M : ℕ} (G : StarGraphData M) (W : Matrix (Fin M) (Fin M) ℂ)
    (ρ : ℂ) (N : ℕ) (i j : Fin M) :
    type2SystemEval G W ρ N i j (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
      type2SystemRhs G W ρ i j =
        W i j * (ρ * edgeSinPartial G j N ρ (G.L j)) -
          W i (cycSucc j) * (ρ * edgeSinPartial G (cycSucc j) N ρ (G.L (cycSucc j))) := by
  simp only [type2SystemEval_apply, type2SystemRhs_apply]
  rw [Fin.sum_univ_eq_sum_range (f := fun n ↦
        (-1 : ℂ) ^ n * (edgeSinCoeff G j n (G.L j) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L j)),
    Fin.sum_univ_eq_sum_range (f := fun n ↦
        (-1 : ℂ) ^ n * (edgeSinCoeff G (cycSucc j) n (G.L (cycSucc j)) : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * G.L (cycSucc j))),
    mul_edgeSinPartial_eq, mul_edgeSinPartial_eq]
  ring

/-- Exact residual representation of the truncated type-2 equation at the true NSBF
coefficients when `IsWeylMatrixAt G ρ W` and `j ∈ type2IndexSet i`. -/
theorem type2SystemEval_true_sub_rhs_of_isWeylMatrixAt {M : ℕ} {G : StarGraphData M}
    {W : Matrix (Fin M) (Fin M) ℂ} {ρ : ℂ} (hW : IsWeylMatrixAt G ρ W) (N : ℕ)
    {i j : Fin M} (hj : j ∈ type2IndexSet i) :
    type2SystemEval G W ρ N i j (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
      type2SystemRhs G W ρ i j =
        -(W i j * (ρ * (edgeSin G j ρ (G.L j) - edgeSinPartial G j N ρ (G.L j))) -
          W i (cycSucc j) * (ρ * (edgeSin G (cycSucc j) ρ (G.L (cycSucc j)) -
            edgeSinPartial G (cycSucc j) N ρ (G.L (cycSucc j))))) := by
  rw [type2SystemEval_true_eq]
  have hcont := weyl_type2_continuity hW hj
  linear_combination ρ * hcont

/-- Pointwise residual norm bound for the truncated type-2 equation at the true NSBF
coefficients. -/
theorem norm_type2SystemEval_true_sub_rhs_le {M : ℕ} {G : StarGraphData M}
    {W : Matrix (Fin M) (Fin M) ℂ} {ρ : ℂ} (hW : IsWeylMatrixAt G ρ W) (N : ℕ)
    {i j : Fin M} (hj : j ∈ type2IndexSet i) :
    ‖type2SystemEval G W ρ N i j (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
      type2SystemRhs G W ρ i j‖ ≤
      ‖W i j‖ * (G.L j * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
          Real.sqrt 2 * Real.cosh (ρ * G.L j).im) +
        ‖W i (cycSucc j)‖ * (G.L (cycSucc j) * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q (cycSucc j)) (G.L (cycSucc j))
            (G.L (cycSucc j) * u)) *
          Real.sqrt 2 * Real.cosh (ρ * G.L (cycSucc j)).im) := by
  rw [type2SystemEval_true_sub_rhs_of_isWeylMatrixAt hW N hj, norm_neg]
  have h1 := norm_mul_edgeSin_sub_edgeSinPartial_le G j N ρ (end_mem_Icc G j)
  have h2 := norm_mul_edgeSin_sub_edgeSinPartial_le G (cycSucc j) N ρ (end_mem_Icc G (cycSucc j))
  have htri : ‖W i j * (ρ * (edgeSin G j ρ (G.L j) - edgeSinPartial G j N ρ (G.L j))) -
      W i (cycSucc j) * (ρ * (edgeSin G (cycSucc j) ρ (G.L (cycSucc j)) -
        edgeSinPartial G (cycSucc j) N ρ (G.L (cycSucc j))))‖ ≤
      ‖W i j‖ * ‖ρ * (edgeSin G j ρ (G.L j) - edgeSinPartial G j N ρ (G.L j))‖ +
        ‖W i (cycSucc j)‖ * ‖ρ * (edgeSin G (cycSucc j) ρ (G.L (cycSucc j)) -
          edgeSinPartial G (cycSucc j) N ρ (G.L (cycSucc j)))‖ :=
    (norm_sub_le _ _).trans_eq (by simp only [norm_mul])
  exact htri.trans (add_le_add
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))

/-! ### Type-1-only ($M_k = 0$) linear algebraic matrix system -/

/-- Coefficient matrix of the truncated type-1-only ($M_k = 0$, $3(N+1)$ unknowns) linear
algebraic system for edge row $i$ at sample spectral parameters `ρs : Fin m → ℂ`. -/
def type1Matrix {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) :
    Matrix (Fin m) (Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1)) ℂ :=
  Matrix.of fun k col ↦
    match col with
    | Sum.inl n =>
        ρs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (ρs k * G.L i))
    | Sum.inr (Sum.inl n) =>
        W k i i * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L i))
    | Sum.inr (Sum.inr n) =>
        -W k i (cycSucc i) * ((-1 : ℂ) ^ (n : ℕ) *
          sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L (cycSucc i)))

theorem type1Matrix_def {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) :
    type1Matrix G ρs W N i = Matrix.of fun k col ↦ match col with
      | Sum.inl n => ρs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (ρs k * G.L i))
      | Sum.inr (Sum.inl n) =>
          W k i i * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L i))
      | Sum.inr (Sum.inr n) => -W k i (cycSucc i) *
          ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L (cycSucc i))) := by
  have _ := G.L; rfl

@[simp] theorem type1Matrix_apply {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) (k : Fin m)
    (col : Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1)) :
    type1Matrix G ρs W N i k col = match col with
      | Sum.inl n => ρs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (ρs k * G.L i))
      | Sum.inr (Sum.inl n) =>
          W k i i * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L i))
      | Sum.inr (Sum.inr n) => -W k i (cycSucc i) *
          ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L (cycSucc i))) := by
  have _ := G.L; rfl

/-- Right-hand side vector of the truncated type-1-only linear algebraic system. -/
def type1Rhs {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (i : Fin M) : Fin m → ℂ :=
  fun k ↦ type1SystemRhs G (W k) (ρs k) i

theorem type1Rhs_def {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (i : Fin M) :
    type1Rhs G ρs W i = fun k ↦ type1SystemRhs G (W k) (ρs k) i := by rfl

@[simp] theorem type1Rhs_apply {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (i : Fin M) (k : Fin m) :
    type1Rhs G ρs W i k = type1SystemRhs G (W k) (ρs k) i := by rfl

/-- True endpoint NSBF coefficient vector `(g_{i,n}(L_i), s_{i,n}(L_i), s_{cyc(i),n}(L_{cyc(i)}))`
in the $3(N+1)$-dimensional unknown space for the type-1-only system. -/
def type1TrueVec {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1) → ℂ
  | Sum.inl n => (edgePhiCoeff G i n (G.L i) : ℂ)
  | Sum.inr (Sum.inl n) => (edgeSinCoeff G i n (G.L i) : ℂ)
  | Sum.inr (Sum.inr n) => (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)

@[simp] theorem type1TrueVec_inl {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (n : Fin (N + 1)) :
    type1TrueVec G i N (Sum.inl n) = (edgePhiCoeff G i n (G.L i) : ℂ) := by rfl

@[simp] theorem type1TrueVec_inr_inl {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (n : Fin (N + 1)) :
    type1TrueVec G i N (Sum.inr (Sum.inl n)) = (edgeSinCoeff G i n (G.L i) : ℂ) := by rfl

@[simp] theorem type1TrueVec_inr_inr {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (n : Fin (N + 1)) :
    type1TrueVec G i N (Sum.inr (Sum.inr n)) =
      (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ) := by rfl

theorem type1TrueVec_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    type1TrueVec G i N = fun col ↦ match col with
      | Sum.inl n => (edgePhiCoeff G i n (G.L i) : ℂ)
      | Sum.inr (Sum.inl n) => (edgeSinCoeff G i n (G.L i) : ℂ)
      | Sum.inr (Sum.inr n) => (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ) := by
  ext col; cases col with
  | inl n => exact type1TrueVec_inl G i N n
  | inr col' => cases col' <;> rfl

/-- Action of `type1Matrix` on any candidate unknown vector `v`. -/
theorem type1Matrix_mulVec_apply {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M)
    (v : Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1) → ℂ) (k : Fin m) :
    ((type1Matrix G ρs W N i).mulVec v) k =
      type1SystemEval G (W k) (ρs k) N i (fun n ↦ v (Sum.inl n))
        (fun n ↦ v (Sum.inr (Sum.inl n))) (fun n ↦ v (Sum.inr (Sum.inr n))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, type1Matrix_apply,
    type1SystemEval_apply, Finset.mul_sum]
  have h1 : (∑ x : Fin (N + 1),
      ρs k * ((-1 : ℂ) ^ (x : ℕ) * sphericalBesselJ (2 * (x : ℕ)) (ρs k * G.L i)) *
        v (Sum.inl x)) =
      ∑ x : Fin (N + 1),
        ρs k * ((-1 : ℂ) ^ (x : ℕ) * v (Sum.inl x) *
          sphericalBesselJ (2 * (x : ℕ)) (ρs k * G.L i)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ x : Fin (N + 1),
      W k i i * ((-1 : ℂ) ^ (x : ℕ) * sphericalBesselJ (2 * (x : ℕ) + 1) (ρs k * G.L i)) *
        v (Sum.inr (Sum.inl x))) =
      ∑ x : Fin (N + 1),
        W k i i * ((-1 : ℂ) ^ (x : ℕ) * v (Sum.inr (Sum.inl x)) *
          sphericalBesselJ (2 * (x : ℕ) + 1) (ρs k * G.L i)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ x : Fin (N + 1),
      -W k i (cycSucc i) * ((-1 : ℂ) ^ (x : ℕ) *
        sphericalBesselJ (2 * (x : ℕ) + 1) (ρs k * G.L (cycSucc i))) *
        v (Sum.inr (Sum.inr x))) =
      -(∑ x : Fin (N + 1),
        W k i (cycSucc i) * ((-1 : ℂ) ^ (x : ℕ) * v (Sum.inr (Sum.inr x)) *
          sphericalBesselJ (2 * (x : ℕ) + 1) (ρs k * G.L (cycSucc i)))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]; ring

/-- Sup-norm residual bound for the type-1-only linear system `(M_k = 0)` on a sample grid
`ρs : Fin m → ℂ` satisfying `|(ρs k).im| ≤ B`, `‖ρs k‖ ≤ R`, and `‖W k i ·‖ ≤ CW`. -/
theorem type1_mulVec_trueVec_sub_rhs_norm_le {M m : ℕ} (G : StarGraphData M)
    (ρs : Fin m → ℂ) (W : Fin m → Matrix (Fin M) (Fin M) ℂ)
    (hW : ∀ k : Fin m, IsWeylMatrixAt G (ρs k) (W k)) (hM : 2 ≤ M)
    (i : Fin M) (N : ℕ) {B R CW : ℝ} (hB : ∀ k, |(ρs k).im| ≤ B)
    (hR : ∀ k, ‖ρs k‖ ≤ R) (hR0 : 0 ≤ R)
    (hCW : ∀ k, ‖W k i i‖ ≤ CW ∧ ‖W k i (cycSucc i)‖ ≤ CW) (hCW0 : 0 ≤ CW) :
    ‖(type1Matrix G ρs W N i).mulVec (type1TrueVec G i N) - type1Rhs G ρs W i‖ ≤
      R * (G.L i * legendreEvenTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) +
        CW * (G.L i * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) +
        CW * (G.L (cycSucc i) * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q (cycSucc i)) (G.L (cycSucc i))
            (G.L (cycSucc i) * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L (cycSucc i))) := by
  have he_nn := strip_even_nonneg G i N B
  have ho1_nn := strip_odd_nonneg G i N B
  have ho2_nn := strip_odd_nonneg G (cycSucc i) N B
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  rw [Pi.sub_apply, type1Matrix_mulVec_apply, type1Rhs_apply]
  simpa only [type1TrueVec_inl, type1TrueVec_inr_inl, type1TrueVec_inr_inr] using
    (norm_type1SystemEval_true_sub_rhs_le (hW k) hM N i).trans (add_le_add (add_le_add
      (endPhi_term_le G i N (hR k) hR0 (hB k))
      (endSin_term_le G i N (hCW k).1 hCW0 (hB k)))
      (endSin_term_le G (cycSucc i) N (hCW k).2 hCW0 (hB k)))

/-- Convergence to zero of the type-1-only (`type1Matrix`) residual vector as $N \to \infty$ on any
finite spectral sample grid `ρs : Fin m → ℂ`. -/
theorem tendsto_type1_residual_zero {M m : ℕ} (G : StarGraphData M)
    (ρs : Fin m → ℂ) (W : Fin m → Matrix (Fin M) (Fin M) ℂ)
    (hW : ∀ k : Fin m, IsWeylMatrixAt G (ρs k) (W k)) (hM : 2 ≤ M) (i : Fin M) :
    Tendsto (fun N : ℕ ↦
        ‖(type1Matrix G ρs W N i).mulVec (type1TrueVec G i N) - type1Rhs G ρs W i‖)
      atTop (nhds 0) := by
  let R : ℝ := ↑(Finset.univ.sup fun k : Fin m ↦ ‖ρs k‖₊)
  let CW : ℝ := ↑(Finset.univ.sup fun k : Fin m ↦ max ‖W k i i‖₊ ‖W k i (cycSucc i)‖₊)
  let B : ℝ := ↑(Finset.univ.sup fun k : Fin m ↦ ‖(ρs k).im‖₊)
  have hR : ∀ k, ‖ρs k‖ ≤ R := fun k ↦ by
    exact_mod_cast Finset.le_sup (f := fun j : Fin m ↦ ‖ρs j‖₊) (Finset.mem_univ k)
  have hCW : ∀ k, ‖W k i i‖ ≤ CW ∧ ‖W k i (cycSucc i)‖ ≤ CW := fun k ↦ by
    have hs := Finset.le_sup (f := fun j : Fin m ↦ max ‖W j i i‖₊ ‖W j i (cycSucc i)‖₊)
      (Finset.mem_univ k)
    exact ⟨by exact_mod_cast (le_max_left _ _).trans hs,
      by exact_mod_cast (le_max_right _ _).trans hs⟩
  have hB : ∀ k, |(ρs k).im| ≤ B := fun k ↦ by
    have hs := Finset.le_sup (f := fun j : Fin m ↦ ‖(ρs j).im‖₊) (Finset.mem_univ k)
    simpa [Real.norm_eq_abs] using (show (‖(ρs k).im‖ : ℝ) ≤ B from by exact_mod_cast hs)
  have hbd_tendsto := by
    simpa only [mul_zero, add_zero] using (((tendsto_strip_even_zero G i B).const_mul R).add
      ((tendsto_strip_odd_zero G i B).const_mul CW)).add
      ((tendsto_strip_odd_zero G (cycSucc i) B).const_mul CW)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_tendsto
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun N ↦
      type1_mulVec_trueVec_sub_rhs_norm_le G ρs W hW hM i N hB hR
        (NNReal.coe_nonneg _) hCW (NNReal.coe_nonneg _))

/-! ### General $M_k$-subset and full ($M_k = M - 2$) linear systems -/

/-- Coefficient matrix of the general truncated linear algebraic system for edge row $i$ using a
subset `J ⊆ type2IndexSet i` of type-2 equations ($M_k = J.\mathrm{card}$), with unknowns
`(g_{i,n}(L_i))` and `(s_{j,n}(L_j))_{j=1}^M`. -/
def subsetSystemMatrix {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) (J : Finset (Fin M)) :
    Matrix (Fin m × Option J) (Fin (N + 1) ⊕ (Fin M × Fin (N + 1))) ℂ :=
  Matrix.of fun row col ↦
    match row.2, col with
    | none, Sum.inl n =>
        ρs row.1 * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (ρs row.1 * G.L i))
    | none, Sum.inr (r, n) =>
        (if r = i then W row.1 i i else 0) * ((-1 : ℂ) ^ (n : ℕ) *
            sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L i)) -
          (if r = cycSucc i then W row.1 i (cycSucc i) else 0) * ((-1 : ℂ) ^ (n : ℕ) *
            sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L (cycSucc i)))
    | some _, Sum.inl _ => 0
    | some j, Sum.inr (r, n) =>
        (if r = j.1 then W row.1 i j.1 else 0) * ((-1 : ℂ) ^ (n : ℕ) *
            sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L j.1)) -
          (if r = cycSucc j.1 then W row.1 i (cycSucc j.1) else 0) * ((-1 : ℂ) ^ (n : ℕ) *
            sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L (cycSucc j.1)))

theorem subsetSystemMatrix_def {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) (J : Finset (Fin M)) :
    subsetSystemMatrix G ρs W N i J = Matrix.of fun row col ↦ match row.2, col with
      | none, Sum.inl n =>
          ρs row.1 * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (ρs row.1 * G.L i))
      | none, Sum.inr (r, n) =>
          (if r = i then W row.1 i i else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L i)) -
            (if r = cycSucc i then W row.1 i (cycSucc i) else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L (cycSucc i)))
      | some _, Sum.inl _ => 0
      | some j, Sum.inr (r, n) =>
          (if r = j.1 then W row.1 i j.1 else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L j.1)) -
            (if r = cycSucc j.1 then W row.1 i (cycSucc j.1) else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L (cycSucc j.1))) := by rfl

@[simp] theorem subsetSystemMatrix_apply {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) (J : Finset (Fin M))
    (row : Fin m × Option J) (col : Fin (N + 1) ⊕ (Fin M × Fin (N + 1))) :
    subsetSystemMatrix G ρs W N i J row col = match row.2, col with
      | none, Sum.inl n =>
          ρs row.1 * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (ρs row.1 * G.L i))
      | none, Sum.inr (r, n) =>
          (if r = i then W row.1 i i else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L i)) -
            (if r = cycSucc i then W row.1 i (cycSucc i) else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L (cycSucc i)))
      | some _, Sum.inl _ => 0
      | some j, Sum.inr (r, n) =>
          (if r = j.1 then W row.1 i j.1 else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L j.1)) -
            (if r = cycSucc j.1 then W row.1 i (cycSucc j.1) else 0) * ((-1 : ℂ) ^ (n : ℕ) *
              sphericalBesselJ (2 * (n : ℕ) + 1) (ρs row.1 * G.L (cycSucc j.1))) := by rfl

/-- Right-hand side vector of the $M_k$-subset linear algebraic system. -/
def subsetSystemRhs {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (i : Fin M) (J : Finset (Fin M)) :
    Fin m × Option J → ℂ
  | (k, none) => type1SystemRhs G (W k) (ρs k) i
  | (k, some j) => type2SystemRhs G (W k) (ρs k) i j.1

theorem subsetSystemRhs_def {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (i : Fin M) (J : Finset (Fin M)) :
    subsetSystemRhs G ρs W i J = fun row ↦ match row.2 with
      | none => type1SystemRhs G (W row.1) (ρs row.1) i
      | some j => type2SystemRhs G (W row.1) (ρs row.1) i j.1 := by
  ext ⟨k, r⟩; cases r <;> rfl

@[simp] theorem subsetSystemRhs_none {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (i : Fin M) (J : Finset (Fin M)) (k : Fin m) :
    subsetSystemRhs G ρs W i J (k, none) = type1SystemRhs G (W k) (ρs k) i := by rfl

@[simp] theorem subsetSystemRhs_some {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (i : Fin M) (J : Finset (Fin M)) (k : Fin m)
    (j : J) :
    subsetSystemRhs G ρs W i J (k, some j) = type2SystemRhs G (W k) (ρs k) i j.1 := by rfl

/-- True endpoint NSBF coefficient vector `(g_{i,n}(L_i)) ⊕ (s_{j,n}(L_j))` in the
$(M+1)(N+1)$-dimensional unknown space for row $i$. -/
def fullSystemTrueVec {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    Fin (N + 1) ⊕ (Fin M × Fin (N + 1)) → ℂ
  | Sum.inl n => (edgePhiCoeff G i n (G.L i) : ℂ)
  | Sum.inr (j, n) => (edgeSinCoeff G j n (G.L j) : ℂ)

@[simp] theorem fullSystemTrueVec_inl {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (n : Fin (N + 1)) :
    fullSystemTrueVec G i N (Sum.inl n) = (edgePhiCoeff G i n (G.L i) : ℂ) := by rfl

@[simp] theorem fullSystemTrueVec_inr {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (j : Fin M) (n : Fin (N + 1)) :
    fullSystemTrueVec G i N (Sum.inr (j, n)) = (edgeSinCoeff G j n (G.L j) : ℂ) := by rfl

theorem fullSystemTrueVec_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    fullSystemTrueVec G i N = fun col ↦ match col with
      | Sum.inl n => (edgePhiCoeff G i n (G.L i) : ℂ)
      | Sum.inr (j, n) => (edgeSinCoeff G j n (G.L j) : ℂ) := by
  ext col; cases col with
  | inl n => exact fullSystemTrueVec_inl G i N n
  | inr jn => exact fullSystemTrueVec_inr G i N jn.1 jn.2

private lemma sum_ite_edge {M : ℕ} (N : ℕ) (a : Fin M) (w : ℂ) (f : Fin (N + 1) → ℂ)
    (s : Fin M → Fin (N + 1) → ℂ) :
    (∑ r : Fin M, ∑ n : Fin (N + 1), if r = a then w * (f n * s r n) else 0) =
      w * ∑ n : Fin (N + 1), f n * s a n := by
  have hr : ∀ r : Fin M, (∑ n : Fin (N + 1), if r = a then w * (f n * s r n) else 0) =
      if r = a then w * ∑ n : Fin (N + 1), f n * s a n else 0 := fun r ↦ by
    by_cases h : r = a <;> simp [h, Finset.mul_sum]
  simp [hr]

private lemma sum_ite_two_edges {M : ℕ} (N : ℕ) (a b : Fin M) (w₁ w₂ : ℂ)
    (f₁ f₂ : Fin (N + 1) → ℂ) (s : Fin M → Fin (N + 1) → ℂ) :
    (∑ p : Fin M × Fin (N + 1),
        ((if p.1 = a then w₁ else 0) * f₁ p.2 - (if p.1 = b then w₂ else 0) * f₂ p.2) *
          s p.1 p.2) =
      w₁ * (∑ n : Fin (N + 1), s a n * f₁ n) - w₂ * (∑ n : Fin (N + 1), s b n * f₂ n) := by
  rw [Fintype.sum_prod_type]
  have hsplit : (∑ r : Fin M, ∑ n : Fin (N + 1),
      ((if r = a then w₁ else 0) * f₁ n - (if r = b then w₂ else 0) * f₂ n) * s r n) =
      (∑ r : Fin M, ∑ n : Fin (N + 1), if r = a then w₁ * (f₁ n * s r n) else 0) -
        (∑ r : Fin M, ∑ n : Fin (N + 1), if r = b then w₂ * (f₂ n * s r n) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  rw [hsplit, sum_ite_edge N a w₁ f₁ s, sum_ite_edge N b w₂ f₂ s]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `subsetSystemMatrix` on a candidate unknown vector `v` in type-1 rows. -/
theorem subsetSystemMatrix_mulVec_none {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) (J : Finset (Fin M))
    (v : Fin (N + 1) ⊕ (Fin M × Fin (N + 1)) → ℂ) (k : Fin m) :
    ((subsetSystemMatrix G ρs W N i J).mulVec v) (k, none) =
      type1SystemEval G (W k) (ρs k) N i (fun n ↦ v (Sum.inl n))
        (fun n ↦ v (Sum.inr (i, n))) (fun n ↦ v (Sum.inr (cycSucc i, n))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, subsetSystemMatrix_apply,
    type1SystemEval_apply]
  have hleft : (∑ n : Fin (N + 1),
      ρs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (ρs k * G.L i)) *
        v (Sum.inl n)) =
      ρs k * ∑ n : Fin (N + 1),
        (-1 : ℂ) ^ (n : ℕ) * v (Sum.inl n) * sphericalBesselJ (2 * (n : ℕ)) (ρs k * G.L i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hright := sum_ite_two_edges N i (cycSucc i) (W k i i) (W k i (cycSucc i))
    (fun n ↦ (-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L i))
    (fun n ↦ (-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L (cycSucc i)))
    (fun r n ↦ v (Sum.inr (r, n)))
  have hc1 : (∑ n : Fin (N + 1), v (Sum.inr (i, n)) *
      ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L i))) =
      ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * v (Sum.inr (i, n)) *
        sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc2 : (∑ n : Fin (N + 1), v (Sum.inr (cycSucc i, n)) *
      ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L (cycSucc i)))) =
      ∑ n : Fin (N + 1), (-1 : ℂ) ^ (n : ℕ) * v (Sum.inr (cycSucc i, n)) *
        sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L (cycSucc i)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hleft, hright, hc1, hc2]; ring

/-- Action of `subsetSystemMatrix` on a candidate unknown vector `v` in type-2 rows. -/
theorem subsetSystemMatrix_mulVec_some {M m : ℕ} (G : StarGraphData M) (ρs : Fin m → ℂ)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (N : ℕ) (i : Fin M) (J : Finset (Fin M))
    (v : Fin (N + 1) ⊕ (Fin M × Fin (N + 1)) → ℂ) (k : Fin m) (j : J) :
    ((subsetSystemMatrix G ρs W N i J).mulVec v) (k, some j) =
      type2SystemEval G (W k) (ρs k) N i j.1 (fun r n ↦ v (Sum.inr (r, n))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, subsetSystemMatrix_apply,
    zero_mul, Finset.sum_const_zero, zero_add, type2SystemEval_apply]
  have hright := sum_ite_two_edges N j.1 (cycSucc j.1) (W k i j.1) (W k i (cycSucc j.1))
    (fun n ↦ (-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L j.1))
    (fun n ↦ (-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (ρs k * G.L (cycSucc j.1)))
    (fun r n ↦ v (Sum.inr (r, n)))
  rw [hright]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entrywise residual bound for `subsetSystemMatrix` evaluated on `fullSystemTrueVec` in every
row `row : Fin m × Option J` whenever `J ⊆ type2IndexSet i`. -/
theorem norm_subsetSystem_mulVec_trueVec_sub_rhs_apply_le {M m : ℕ} (G : StarGraphData M)
    (ρs : Fin m → ℂ) (W : Fin m → Matrix (Fin M) (Fin M) ℂ)
    (hW : ∀ k : Fin m, IsWeylMatrixAt G (ρs k) (W k)) (hM : 2 ≤ M)
    (i : Fin M) {J : Finset (Fin M)} (hJ : J ⊆ type2IndexSet i) (N : ℕ)
    {B R CW : ℝ} (hB : ∀ k, |(ρs k).im| ≤ B) (hR : ∀ k, ‖ρs k‖ ≤ R) (hR0 : 0 ≤ R)
    (hCW : ∀ k r c, ‖W k r c‖ ≤ CW) (hCW0 : 0 ≤ CW) (row : Fin m × Option J) :
    ‖((subsetSystemMatrix G ρs W N i J).mulVec (fullSystemTrueVec G i N) -
        subsetSystemRhs G ρs W i J) row‖ ≤
      R * (G.L i * legendreEvenTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) +
        2 * CW * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j : Fin M ↦
          G.L j * legendreOddTail N
            (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
            Real.sqrt 2 * Real.cosh (B * G.L j)) := by
  rcases row with ⟨k, opt⟩
  let tailOdd : Fin M → ℝ := fun j ↦
    G.L j * legendreOddTail N
      (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
      Real.sqrt 2 * Real.cosh (B * G.L j)
  let M_odd : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ tailOdd
  have heven_nn := mul_nonneg hR0 (strip_even_nonneg G i N B)
  have hodd_bound (r c : Fin M) :
      ‖W k r c‖ * (G.L c * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q c) (G.L c) (G.L c * u)) *
          Real.sqrt 2 * Real.cosh (ρs k * G.L c).im) ≤ CW * M_odd :=
    (endSin_term_le G c N (hCW k r c) hCW0 (hB k)).trans
      (mul_le_mul_of_nonneg_left (Finset.le_sup' tailOdd (Finset.mem_univ c)) hCW0)
  cases opt with
  | none =>
    rw [Pi.sub_apply, subsetSystemMatrix_mulVec_none, subsetSystemRhs_none]
    have hpt : ‖type1SystemEval G (W k) (ρs k) N i
          (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
        type1SystemRhs G (W k) (ρs k) i‖ ≤ _ :=
      norm_type1SystemEval_true_sub_rhs_le (hW k) hM N i
    have hsum : ‖type1SystemEval G (W k) (ρs k) N i
          (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
        type1SystemRhs G (W k) (ρs k) i‖ ≤
        R * (G.L i * legendreEvenTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) + 2 * CW * M_odd := by
      have h1 := endPhi_term_le G i N (hR k) hR0 (hB k)
      have h2 := hodd_bound i i
      have h3 := hodd_bound i (cycSucc i)
      linarith
    simpa only [fullSystemTrueVec_inl, fullSystemTrueVec_inr] using hsum
  | some j =>
    rw [Pi.sub_apply, subsetSystemMatrix_mulVec_some, subsetSystemRhs_some]
    have hpt := norm_type2SystemEval_true_sub_rhs_le (hW k) N (hJ j.2)
    have h1 := hodd_bound i j.1
    have h2 := hodd_bound i (cycSucc j.1)
    have hfull : ‖type2SystemEval G (W k) (ρs k) N i j.1
        (fun r n ↦ (edgeSinCoeff G r n (G.L r) : ℂ)) -
        type2SystemRhs G (W k) (ρs k) i j.1‖ ≤ 2 * CW * M_odd := by linarith
    simpa only [fullSystemTrueVec_inr] using hfull.trans (le_add_of_nonneg_left heven_nn)

/-- Sup-norm residual bound for the combined $M_k$-subset system (`J ⊆ type2IndexSet i`,
including the full $M_k = M - 2$ system) on any spectral sample grid `ρs : Fin m → ℂ`. -/
theorem subsetSystem_mulVec_trueVec_sub_rhs_norm_le {M m : ℕ} (G : StarGraphData M)
    (ρs : Fin m → ℂ) (W : Fin m → Matrix (Fin M) (Fin M) ℂ)
    (hW : ∀ k : Fin m, IsWeylMatrixAt G (ρs k) (W k)) (hM : 2 ≤ M)
    (i : Fin M) {J : Finset (Fin M)} (hJ : J ⊆ type2IndexSet i) (N : ℕ)
    {B R CW : ℝ} (hB : ∀ k, |(ρs k).im| ≤ B) (hR : ∀ k, ‖ρs k‖ ≤ R) (hR0 : 0 ≤ R)
    (hCW : ∀ k r c, ‖W k r c‖ ≤ CW) (hCW0 : 0 ≤ CW) :
    ‖(subsetSystemMatrix G ρs W N i J).mulVec (fullSystemTrueVec G i N) -
        subsetSystemRhs G ρs W i J‖ ≤
      R * (G.L i * legendreEvenTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) +
        2 * CW * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j : Fin M ↦
          G.L j * legendreOddTail N
            (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
            Real.sqrt 2 * Real.cosh (B * G.L j)) := by
  have he_nn := mul_nonneg hR0 (strip_even_nonneg G i N B)
  have hsup_nn : 0 ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j : Fin M ↦
      G.L j * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L j) :=
    (strip_odd_nonneg G i N B).trans (Finset.le_sup' (fun j : Fin M ↦
      G.L j * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L j)) (Finset.mem_univ i))
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun row ↦
    norm_subsetSystem_mulVec_trueVec_sub_rhs_apply_le G ρs W hW hM i hJ N hB hR hR0 hCW hCW0 row

/-- Convergence to zero of the combined $M_k$-subset linear system residual vector as
$N \to \infty$ on any finite spectral sample grid `ρs : Fin m → ℂ`. -/
theorem tendsto_subsetSystem_residual_zero {M m : ℕ} (G : StarGraphData M)
    (ρs : Fin m → ℂ) (W : Fin m → Matrix (Fin M) (Fin M) ℂ)
    (hW : ∀ k : Fin m, IsWeylMatrixAt G (ρs k) (W k)) (hM : 2 ≤ M)
    (i : Fin M) {J : Finset (Fin M)} (hJ : J ⊆ type2IndexSet i) :
    Tendsto (fun N : ℕ ↦
        ‖(subsetSystemMatrix G ρs W N i J).mulVec (fullSystemTrueVec G i N) -
          subsetSystemRhs G ρs W i J‖)
      atTop (nhds 0) := by
  let R : ℝ := ↑(Finset.univ.sup fun k : Fin m ↦ ‖ρs k‖₊)
  let CW : ℝ := ↑(Finset.univ.sup fun k : Fin m ↦
    Finset.univ.sup fun r : Fin M ↦ Finset.univ.sup fun c : Fin M ↦ ‖W k r c‖₊)
  let B : ℝ := ↑(Finset.univ.sup fun k : Fin m ↦ ‖(ρs k).im‖₊)
  have hR : ∀ k, ‖ρs k‖ ≤ R := fun k ↦ by
    exact_mod_cast Finset.le_sup (f := fun j : Fin m ↦ ‖ρs j‖₊) (Finset.mem_univ k)
  have hCW : ∀ k r c, ‖W k r c‖ ≤ CW := fun k r c ↦ by
    have h1 := Finset.le_sup (f := fun c' : Fin M ↦ ‖W k r c'‖₊) (Finset.mem_univ c)
    have h2 := Finset.le_sup
      (f := fun r' : Fin M ↦ Finset.univ.sup fun c' : Fin M ↦ ‖W k r' c'‖₊) (Finset.mem_univ r)
    have h3 := Finset.le_sup (f := fun k' : Fin m ↦
      Finset.univ.sup fun r' : Fin M ↦ Finset.univ.sup fun c' : Fin M ↦ ‖W k' r' c'‖₊)
      (Finset.mem_univ k)
    exact_mod_cast h1.trans (h2.trans h3)
  have hB : ∀ k, |(ρs k).im| ≤ B := fun k ↦ by
    have hs := Finset.le_sup (f := fun j : Fin m ↦ ‖(ρs j).im‖₊) (Finset.mem_univ k)
    simpa [Real.norm_eq_abs] using (show (‖(ρs k).im‖ : ℝ) ≤ B from by exact_mod_cast hs)
  let tailOddSum : ℕ → ℝ := fun N ↦ ∑ j : Fin M,
    G.L j * legendreOddTail N
      (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
      Real.sqrt 2 * Real.cosh (B * G.L j)
  have hsup_le_sum : ∀ N : ℕ,
      (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j : Fin M ↦
        G.L j * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L j)) ≤ tailOddSum N := fun N ↦
    Finset.sup'_le _ _ fun j _ ↦
      Finset.single_le_sum (fun r _ ↦ strip_odd_nonneg G r N B) (Finset.mem_univ j)
  have htail_sum := tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ tendsto_strip_odd_zero G j B
  have hbd_tendsto : Tendsto (fun N : ℕ ↦
      R * (G.L i * legendreEvenTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) +
        2 * CW * tailOddSum N) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_strip_even_zero G i B).const_mul R).add (htail_sum.const_mul (2 * CW))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_tendsto
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun N ↦ ?_)
  have hR0 : 0 ≤ R := NNReal.coe_nonneg _
  have hCW0 : 0 ≤ CW := NNReal.coe_nonneg _
  refine (subsetSystem_mulVec_trueVec_sub_rhs_norm_le G ρs W hW hM i hJ N hB hR hR0 hCW hCW0).trans
    ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsup_le_sum N) (mul_nonneg zero_le_two hCW0))

/-! ### Horizontal-strip uniform convergence of residuals -/

/-- Uniform convergence on horizontal strips $|\mathrm{Im}\,\rho| \le B$ of
$\rho S_{j,N}(\rho, L_j) \to \rho S_j(\rho, L_j)$. -/
theorem tendstoUniformlyOn_strip_mul_edgeSinPartial {M : ℕ} (G : StarGraphData M) (j : Fin M)
    (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ ρ * edgeSinPartial G j N ρ (G.L j))
      (fun ρ ↦ ρ * edgeSin G j ρ (G.L j)) atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  have h0 : TendstoUniformlyOn
      (fun N ρ ↦ ρ * edgeSinPartial G j N ρ (G.L j) - ρ * edgeSin G j ρ (G.L j))
      (fun _ ↦ 0) atTop {ρ : ℂ | |ρ.im| ≤ B} := by
    refine tendstoUniformlyOn_strip_zero_of_bound (fun N ↦ strip_odd_nonneg G j N B)
      (tendsto_strip_odd_zero G j B) fun N ρ hρ ↦ ?_
    rw [← mul_sub, ← neg_sub (edgeSin G j ρ (G.L j)), mul_neg, norm_neg]
    exact (norm_mul_edgeSin_sub_edgeSinPartial_le G j N ρ (end_mem_Icc G j)).trans
      (by simpa only [one_mul] using endSin_term_le G j N (le_refl (1 : ℝ)) zero_le_one hρ)
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  refine (h0 ε hε).mono fun N hN ρ hρ ↦ ?_
  simpa [Complex.dist_eq, norm_sub_rev] using hN ρ hρ

/-- Uniform convergence on any subset $S \subseteq \{z \in \mathbb{C} : |\mathrm{Im}\,z| \le B\}$
(avoiding the real Dirichlet spectrum where $\mathbf{M}(\rho^2)$ has poles) of the normalized
type-1 residual at the true NSBF coefficients. -/
theorem tendstoUniformlyOn_strip_type1_normalized_residual_zero {M : ℕ} (G : StarGraphData M)
    (W : ℂ → Matrix (Fin M) (Fin M) ℂ) (hM : 2 ≤ M) (i : Fin M) (B : ℝ)
    {S : Set ℂ} (hS : S ⊆ {z : ℂ | |z.im| ≤ B})
    (hW : ∀ ρ ∈ S, IsWeylMatrixAt G ρ (W ρ)) :
    TendstoUniformlyOn (fun N ρ ↦
        (((1 + ‖ρ‖ + ‖W ρ i i‖ + ‖W ρ i (cycSucc i)‖ : ℝ) : ℂ)⁻¹) *
          (type1SystemEval G (W ρ) ρ N i
            (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
            (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
            (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
          type1SystemRhs G (W ρ) ρ i))
      (fun _ ↦ 0) atTop S := by
  let bd : ℕ → ℝ := fun N ↦
    G.L i * legendreEvenTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L i) +
      G.L i * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L i) +
      G.L (cycSucc i) * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q (cycSucc i)) (G.L (cycSucc i))
          (G.L (cycSucc i) * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L (cycSucc i))
  refine tendstoUniformlyOn_strip_zero_of_bound (fun N ↦ add_nonneg
      (add_nonneg (strip_even_nonneg G i N B) (strip_odd_nonneg G i N B))
      (strip_odd_nonneg G (cycSucc i) N B))
    (by simpa only [add_zero] using ((tendsto_strip_even_zero G i B).add
      (tendsto_strip_odd_zero G i B)).add (tendsto_strip_odd_zero G (cycSucc i) B))
    fun N ρ hρ ↦ ?_
  have hBρ : |ρ.im| ≤ B := hS hρ
  let s : ℝ := 1 + ‖ρ‖ + ‖W ρ i i‖ + ‖W ρ i (cycSucc i)‖
  have hs_pos : 0 < s := by
    dsimp [s]
    linarith [norm_nonneg ρ, norm_nonneg (W ρ i i), norm_nonneg (W ρ i (cycSucc i))]
  have hs1 : ‖ρ‖ ≤ s := by
    dsimp [s]; linarith [norm_nonneg (W ρ i i), norm_nonneg (W ρ i (cycSucc i))]
  have hs2 : ‖W ρ i i‖ ≤ s := by
    dsimp [s]; linarith [norm_nonneg ρ, norm_nonneg (W ρ i (cycSucc i))]
  have hs3 : ‖W ρ i (cycSucc i)‖ ≤ s := by
    dsimp [s]; linarith [norm_nonneg ρ, norm_nonneg (W ρ i i)]
  have hres_le : ‖type1SystemEval G (W ρ) ρ N i
        (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
        (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
      type1SystemRhs G (W ρ) ρ i‖ ≤ s * bd N := by
    have h1 := endPhi_term_le G i N hs1 hs_pos.le hBρ
    have h2 := endSin_term_le G i N hs2 hs_pos.le hBρ
    have h3 := endSin_term_le G (cycSucc i) N hs3 hs_pos.le hBρ
    have hpt := norm_type1SystemEval_true_sub_rhs_le (hW ρ hρ) hM N i
    dsimp [bd]
    linarith
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  calc s⁻¹ * ‖type1SystemEval G (W ρ) ρ N i _ _ _ - type1SystemRhs G (W ρ) ρ i‖
      ≤ s⁻¹ * (s * bd N) := mul_le_mul_of_nonneg_left hres_le (by positivity)
    _ = bd N := by field_simp [hs_pos.ne']

/-- Uniform convergence on any subset $S \subseteq \{z \in \mathbb{C} : |\mathrm{Im}\,z| \le B\}$
of the type-2 residual at the true NSBF coefficients whenever `W` satisfies `IsWeylMatrixAt` and has
bounded entries on $S$. -/
theorem tendstoUniformlyOn_strip_type2_residual_zero {M : ℕ} (G : StarGraphData M)
    (W : ℂ → Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) (hj : j ∈ type2IndexSet i) (B CW : ℝ)
    {S : Set ℂ} (hS : S ⊆ {z : ℂ | |z.im| ≤ B})
    (hW : ∀ ρ ∈ S, IsWeylMatrixAt G ρ (W ρ))
    (hCW : ∀ ρ ∈ S, ∀ r c : Fin M, ‖W ρ r c‖ ≤ CW) :
    TendstoUniformlyOn (fun N ρ ↦
        type2SystemEval G (W ρ) ρ N i j (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
          type2SystemRhs G (W ρ) ρ i j)
      (fun _ ↦ 0) atTop S := by
  let CW' : ℝ := max CW 0
  have hCW'0 : 0 ≤ CW' := le_max_right _ _
  refine tendstoUniformlyOn_strip_zero_of_bound
    (fun N ↦ mul_nonneg hCW'0
      (add_nonneg (strip_odd_nonneg G j N B) (strip_odd_nonneg G (cycSucc j) N B)))
    (by simpa only [add_zero, mul_zero] using ((tendsto_strip_odd_zero G j B).add
      (tendsto_strip_odd_zero G (cycSucc j) B)).const_mul CW')
    fun N ρ hρ ↦ ?_
  have hBρ : |ρ.im| ≤ B := hS hρ
  have hpt := norm_type2SystemEval_true_sub_rhs_le (hW ρ hρ) N hj
  have ha := endSin_term_le G j N ((hCW ρ hρ i j).trans (le_max_left _ _)) hCW'0 hBρ
  have hb := endSin_term_le G (cycSucc j) N
    ((hCW ρ hρ i (cycSucc j)).trans (le_max_left _ _)) hCW'0 hBρ
  linarith

/-- Uniform convergence on any subset $S \subseteq \{z \in \mathbb{C} : |\mathrm{Im}\,z| \le B\}$
of the normalized type-2 residual at the true NSBF coefficients without assuming boundedness of `W`
on $S$. -/
theorem tendstoUniformlyOn_strip_type2_normalized_residual_zero {M : ℕ} (G : StarGraphData M)
    (W : ℂ → Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) (hj : j ∈ type2IndexSet i) (B : ℝ)
    {S : Set ℂ} (hS : S ⊆ {z : ℂ | |z.im| ≤ B})
    (hW : ∀ ρ ∈ S, IsWeylMatrixAt G ρ (W ρ)) :
    TendstoUniformlyOn (fun N ρ ↦
        (((1 + ‖W ρ i j‖ + ‖W ρ i (cycSucc j)‖ : ℝ) : ℂ)⁻¹) *
          (type2SystemEval G (W ρ) ρ N i j (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
            type2SystemRhs G (W ρ) ρ i j))
      (fun _ ↦ 0) atTop S := by
  let bd : ℕ → ℝ := fun N ↦
    G.L j * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q j) (G.L j) (G.L j * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L j) +
      G.L (cycSucc j) * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q (cycSucc j)) (G.L (cycSucc j))
          (G.L (cycSucc j) * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L (cycSucc j))
  refine tendstoUniformlyOn_strip_zero_of_bound
    (fun N ↦ add_nonneg (strip_odd_nonneg G j N B) (strip_odd_nonneg G (cycSucc j) N B))
    (by simpa only [add_zero] using
      (tendsto_strip_odd_zero G j B).add (tendsto_strip_odd_zero G (cycSucc j) B))
    fun N ρ hρ ↦ ?_
  have hBρ : |ρ.im| ≤ B := hS hρ
  let s : ℝ := 1 + ‖W ρ i j‖ + ‖W ρ i (cycSucc j)‖
  have hs_pos : 0 < s := by
    dsimp [s]; linarith [norm_nonneg (W ρ i j), norm_nonneg (W ρ i (cycSucc j))]
  have hs1 : ‖W ρ i j‖ ≤ s := by dsimp [s]; linarith [norm_nonneg (W ρ i (cycSucc j))]
  have hs2 : ‖W ρ i (cycSucc j)‖ ≤ s := by dsimp [s]; linarith [norm_nonneg (W ρ i j)]
  have hres_le : ‖type2SystemEval G (W ρ) ρ N i j
        (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
      type2SystemRhs G (W ρ) ρ i j‖ ≤ s * bd N := by
    have ha := endSin_term_le G j N hs1 hs_pos.le hBρ
    have hb := endSin_term_le G (cycSucc j) N hs2 hs_pos.le hBρ
    have hpt := norm_type2SystemEval_true_sub_rhs_le (hW ρ hρ) N hj
    dsimp [bd]
    linarith
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  calc s⁻¹ * ‖type2SystemEval G (W ρ) ρ N i j _ - type2SystemRhs G (W ρ) ρ i j‖
      ≤ s⁻¹ * (s * bd N) := mul_le_mul_of_nonneg_left hres_le (by positivity)
    _ = bd N := by field_simp [hs_pos.ne']

/-- Uniform convergence on any subset
$S \subseteq \{z \in \mathbb{C} : |\mathrm{Im}\,z| \le B \land \|z\| \le R\}$ (avoiding the real
Dirichlet spectrum) of the type-1 residual at the true NSBF coefficients whenever the Weyl matrix
entries are bounded on $S$. -/
theorem tendstoUniformlyOn_bounded_strip_type1_residual_zero {M : ℕ} (G : StarGraphData M)
    (W : ℂ → Matrix (Fin M) (Fin M) ℂ) (hM : 2 ≤ M) (i : Fin M) (B R CW : ℝ)
    {S : Set ℂ} (hS : S ⊆ {z : ℂ | |z.im| ≤ B ∧ ‖z‖ ≤ R})
    (hW : ∀ ρ ∈ S, IsWeylMatrixAt G ρ (W ρ))
    (hCW : ∀ ρ ∈ S, ∀ r c : Fin M, ‖W ρ r c‖ ≤ CW) :
    TendstoUniformlyOn (fun N ρ ↦
        type1SystemEval G (W ρ) ρ N i
          (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
          type1SystemRhs G (W ρ) ρ i)
      (fun _ ↦ 0) atTop S := by
  let R' : ℝ := max R 0
  let CW' : ℝ := max CW 0
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hCW'0 : 0 ≤ CW' := le_max_right _ _
  have hbd_tendsto : Tendsto (fun N : ℕ ↦
      R' * (G.L i * legendreEvenTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) +
        CW' * (G.L i * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) (G.L i) (G.L i * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L i)) +
        CW' * (G.L (cycSucc i) * legendreOddTail N
          (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q (cycSucc i)) (G.L (cycSucc i))
            (G.L (cycSucc i) * u)) *
          Real.sqrt 2 * Real.cosh (B * G.L (cycSucc i)))) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_strip_even_zero G i B).const_mul R').add
        ((tendsto_strip_odd_zero G i B).const_mul CW')).add
        ((tendsto_strip_odd_zero G (cycSucc i) B).const_mul CW')
  refine tendstoUniformlyOn_strip_zero_of_bound
    (fun N ↦ add_nonneg (add_nonneg (mul_nonneg hR'0 (strip_even_nonneg G i N B))
        (mul_nonneg hCW'0 (strip_odd_nonneg G i N B)))
      (mul_nonneg hCW'0 (strip_odd_nonneg G (cycSucc i) N B)))
    hbd_tendsto fun N ρ hρ ↦ ?_
  have hρS := hS hρ
  have hpt := norm_type1SystemEval_true_sub_rhs_le (hW ρ hρ) hM N i
  have ha := endPhi_term_le G i N (hρS.2.trans (le_max_left _ _)) hR'0 hρS.1
  have hb := endSin_term_le G i N ((hCW ρ hρ i i).trans (le_max_left _ _)) hCW'0 hρS.1
  have hc := endSin_term_le G (cycSucc i) N
    ((hCW ρ hρ i (cycSucc i)).trans (le_max_left _ _)) hCW'0 hρS.1
  linarith

/-! ### Unknown counts, equation counts, and sample-size thresholds -/

/-- Unknown count for the type-1-only ($M_k = 0$) system is $3(N+1)$. -/
theorem card_type1Unknowns (N : ℕ) :
    Fintype.card (Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1)) = 3 * (N + 1) := by
  simp [Fintype.card_sum]; ring

/-- Unknown count for the full ($M_k = M - 2$) and $M_k$-subset systems is $(M+1)(N+1)$. -/
theorem card_fullSystemUnknowns (M N : ℕ) :
    Fintype.card (Fin (N + 1) ⊕ (Fin M × Fin (N + 1))) = (M + 1) * (N + 1) := by
  simp [Fintype.card_sum, Fintype.card_prod]; ring

/-- Equation count for the $M_k$-subset system (`J : Finset (Fin M)`) at $m$ sample points is
$m(1 + M_k)$. -/
theorem card_subsetSystemRows {M : ℕ} (m : ℕ) (J : Finset (Fin M)) :
    Fintype.card (Fin m × Option J) = m * (1 + J.card) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_coe]; ring

/-- Equation count for the full ($M_k = M - 2$) system at $m$ sample points when $M \ge 2$ is
$m(M - 1)$. -/
theorem card_fullSystemRows {M : ℕ} (hM : 2 ≤ M) (m : ℕ) (i : Fin M) :
    Fintype.card (Fin m × Option (type2IndexSet i)) = m * (M - 1) := by
  rw [card_subsetSystemRows, card_type2IndexSet hM i, show 1 + (M - 2) = M - 1 by omega]

/-- Overdeterminedness threshold for the full ($M_k = M - 2$) system when $M \ge 2$:
$m \ge \lceil \frac{(M+1)(N+1)}{M-1} \rceil$ if and only if $(M+1)(N+1) \le m(M-1)$. -/
theorem ceil_fullSystem_le_iff {M : ℕ} (hM : 2 ≤ M) (N m : ℕ) :
    Nat.ceil (((M + 1) * (N + 1) : ℚ) / (M - 1)) ≤ m ↔ (M + 1) * (N + 1) ≤ m * (M - 1) := by
  have hM_sub : (0 : ℚ) < (M : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ M := by exact_mod_cast hM
    linarith
  rw [Nat.ceil_le, div_le_iff₀ hM_sub]
  have hcast : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hcast]
  norm_cast

/-- Overdeterminedness condition for the type-1-only ($M_k = 0$) system:
unknowns `3 * (N + 1)` $\le$ equations `m`. -/
theorem card_type1Unknowns_le_iff (N m : ℕ) :
    Fintype.card (Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1)) ≤ Fintype.card (Fin m) ↔
      3 * (N + 1) ≤ m := by
  rw [card_type1Unknowns, Fintype.card_fin]

end Papers.arxiv_2210_15536

end
