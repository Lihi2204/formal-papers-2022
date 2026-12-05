module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "On Robustness in
   Nonconvex Optimization with Application to Defense Planning", arXiv:2208.09725,
   https://arxiv.org/abs/2208.09725. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09725.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Envelope Reformulation and Regularity of Min-Value Functions

Minimax interchange, blockwise envelope functions $\psi_{ik}, \psi_k, \psi$, compactness of
unit balls for arbitrary norms on $\mathbb{R}^{m_k}$, local Lipschitz regularity of envelope
functions, and attainment of nominal and robust infima for `arXiv:2208.09725` (Section 4).

## Main declarations

- `Papers.arxiv_2208_09725.IsNormOn.isCompact_blockUnitBall`: compactness of `{w | normK k w ≤ 1}`
  for any positive-definite seminorm `normK k` on `BlockSpace m k`.
- `Papers.arxiv_2208_09725.psiBlockItem`, `Papers.arxiv_2208_09725.psiBlock`,
  `Papers.arxiv_2208_09725.psi`: intermediate envelope functions $\psi_{ik}, \psi_k, \psi$.
- `Papers.arxiv_2208_09725.robustInnerObj_eq_psi`: minimax interchange
  $\sup_{v \in U(u, \delta)} \text{nominalObj}(v, x) = \psi(u, \delta, x)$ for all $\delta \in
  \mathbb{R}$.
- `Papers.arxiv_2208_09725.isLocallyLipschitzAt_psiBlockItem`,
  `Papers.arxiv_2208_09725.isLocallyLipschitzAt_psiBlock`,
  `Papers.arxiv_2208_09725.isLocallyLipschitzAt_psi`: local Lipschitz continuity of the
  envelopes $\psi_{ik}, \psi_k, \psi$.
- `Papers.arxiv_2208_09725.nonempty_minimizerSet`,
  `Papers.arxiv_2208_09725.isCompact_minimizerSet`,
  `Papers.arxiv_2208_09725.exists_isMinOn_psi`,
  `Papers.arxiv_2208_09725.activeIndices_eventually_subset`.

## Source correspondence

Anchored to `Royset_elastic_rev_arxiv.tex` (`arXiv:2208.09725`,
Section 4, ):

- Minimax interchange and envelope definitions $\psi_{ik}, \psi_k$: `psiBlockItem`, `psiBlock`,
  `psi`, `robustInnerObj_eq_psi`.
- Continuity and local Lipschitz regularity of $\psi_{ik}, \psi_k$:
  `isLocallyLipschitzAt_psiBlockItem`, `isLocallyLipschitzAt_psiBlock`, `isLocallyLipschitzAt_psi`.
- Compactness of $M$, attainment of $p(u, \delta)$, and active-set stability:
  `nonempty_minimizerSet`, `isCompact_minimizerSet`, `exists_isMinOn_psi`,
  `activeIndices_eventually_subset`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2208_09725

/-! ### Norm Equivalence and Compactness of Block Unit Balls -/

section NormCompactness

/-- Any point-separating seminorm `p` on a finite-dimensional real normed space dominates a
positive multiple of the Euclidean norm. -/
theorem IsNormOn.exists_pos_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : IsNormOn p) :
    ∃ c > (0 : ℝ), ∀ x : E, c * ‖x‖ ≤ p x := by
  by_cases hnt : Nontrivial E
  · have hp_cont : Continuous p := p.continuous_of_finiteDimensional
    have hsp_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hsp_ne hp_cont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀S
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    have hc_pos : 0 < p x₀ :=
      lt_of_le_of_ne (apply_nonneg p x₀) (Ne.symm fun h0 ↦ hx₀_ne (hp x₀ h0))
    refine ⟨p x₀, hc_pos, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']
      have hle : p x₀ ≤ p (‖x‖⁻¹ • x) := hx₀_min hunit
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le)] at hle
      exact mul_comm ‖x‖ (p x₀) ▸ (le_inv_mul_iff₀ hnx).1 hle
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero]
    exact apply_nonneg p 0

/-- For any positive-definite seminorm `normK k`, `blockUnitBall normK k` is compact. -/
theorem IsNormOn.isCompact_blockUnitBall {s : ℕ} {m : Fin s → ℕ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k)) (k : Fin s) :
    IsCompact (blockUnitBall normK k) := by
  obtain ⟨c, hc_pos, hc⟩ := (hnormK k).exists_pos_mul_le
  have hclosed : IsClosed (blockUnitBall normK k) :=
    isClosed_le (normK k).continuous_of_finiteDimensional continuous_const
  have hsub : blockUnitBall normK k ⊆ Metric.closedBall (0 : BlockSpace m k) (1 / c) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact (hc w).trans hw
  exact (isCompact_closedBall (0 : BlockSpace m k) (1 / c)).of_isClosed_subset hclosed hsub

end NormCompactness

/-! ### Envelope Functions and Minimax Interchange -/

section EnvelopeDefs

/-- Itemwise worst-case envelope $\psi_{ik}(u^k, \delta, x) = \sup_{\|w\|_{(k)} \leq 1}
f_{ik}(u^k + \delta w, x)$. -/
noncomputable def psiBlockItem {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) (δ : ℝ) (x : DecisionSpace n) : ℝ :=
  sSup ((fun w : BlockSpace m k ↦ f k i (uk + δ • w) x) '' blockUnitBall normK k)

/-- Definitional unfolding of `psiBlockItem`. -/
theorem psiBlockItem_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) (δ : ℝ) (x : DecisionSpace n) :
    psiBlockItem f normK k i uk δ x =
      sSup ((fun w : BlockSpace m k ↦ f k i (uk + δ • w) x) '' blockUnitBall normK k) := rfl

/-- Blockwise worst-case envelope $\psi_k(u^k, \delta, x) = \max_{i=1, \dots, r_k}
\psi_{ik}(u^k, \delta, x)$. -/
noncomputable def psiBlock {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (k : Fin s) (uk : BlockSpace m k) (δ : ℝ) (x : DecisionSpace n) : ℝ :=
  Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k)))
    (fun i ↦ psiBlockItem f normK k i uk δ x)

/-- Definitional unfolding of `psiBlock`. -/
theorem psiBlock_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (k : Fin s) (uk : BlockSpace m k) (δ : ℝ) (x : DecisionSpace n) :
    psiBlock hr f normK k uk δ x =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k)))
        (fun i ↦ psiBlockItem f normK k i uk δ x) := rfl

/-- Total worst-case objective envelope $\psi(u, \delta, x) = f_0(x) + \sum_{k=1}^s
\psi_k(u^k, \delta, x)$. -/
noncomputable def psi {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (u : ParamSpace m) (δ : ℝ) (x : DecisionSpace n) : ℝ :=
  f₀ x + ∑ k : Fin s, psiBlock hr f normK k (u k) δ x

/-- Definitional unfolding of `psi`. -/
theorem psi_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (u : ParamSpace m) (δ : ℝ) (x : DecisionSpace n) :
    psi hr f₀ f normK u δ x = f₀ x + ∑ k : Fin s, psiBlock hr f normK k (u k) δ x := rfl

/-- Each `psiBlockItem` supremum is attained on `blockUnitBall normK k`. -/
theorem exists_mem_blockUnitBall_psiBlockItem_eq {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) (δ : ℝ) (x : DecisionSpace n)
    (hf_cont : ∀ k : Fin s, ∀ i : Fin (r k), Continuous (fun z : BlockSpace m k ↦ f k i z x)) :
    ∃ w ∈ blockUnitBall normK k, f k i (uk + δ • w) x = psiBlockItem f normK k i uk δ x := by
  have hcomp := IsNormOn.isCompact_blockUnitBall hnormK k
  have hcont_w : Continuous (fun w : BlockSpace m k ↦ f k i (uk + δ • w) x) :=
    (hf_cont k i).comp (continuous_const.add (continuous_const_smul δ))
  obtain ⟨w, hwB, hw_max⟩ :=
    hcomp.exists_isMaxOn (nonempty_blockUnitBall normK k) hcont_w.continuousOn
  refine ⟨w, hwB, le_antisymm ?_ ?_⟩
  · exact le_csSup (hcomp.image hcont_w).bddAbove ⟨w, hwB, rfl⟩
  · exact csSup_le ((nonempty_blockUnitBall normK k).image _) <| by
      rintro _ ⟨w', hw'B, rfl⟩
      exact hw_max hw'B

/-- Upper bound `f k i (uk + δ • w) x ≤ psiBlockItem f normK k i uk δ x` for `w ∈ blockUnitBall`. -/
theorem le_psiBlockItem {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    {k : Fin s} (i : Fin (r k)) (uk : BlockSpace m k) (δ : ℝ) (x : DecisionSpace n)
    (hf_cont : ∀ k : Fin s, ∀ i : Fin (r k), Continuous (fun z : BlockSpace m k ↦ f k i z x))
    {w : BlockSpace m k} (hw : w ∈ blockUnitBall normK k) :
    f k i (uk + δ • w) x ≤ psiBlockItem f normK k i uk δ x := by
  have hcomp := IsNormOn.isCompact_blockUnitBall hnormK k
  have hcont_w : Continuous (fun w' : BlockSpace m k ↦ f k i (uk + δ • w') x) :=
    (hf_cont k i).comp (continuous_const.add (continuous_const_smul δ))
  exact le_csSup (hcomp.image hcont_w).bddAbove ⟨w, hw, rfl⟩

/-- At `δ = 0`, `psiBlockItem` evaluates to `f k i uk x`. -/
@[simp]
theorem psiBlockItem_zero {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) (x : DecisionSpace n) :
    psiBlockItem f normK k i uk 0 x = f k i uk x := by
  have hset : (fun w : BlockSpace m k ↦ f k i (uk + (0 : ℝ) • w) x) '' blockUnitBall normK k =
      {f k i uk x} := by
    ext y
    simp only [zero_smul, add_zero, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, zero_mem_blockUnitBall normK k, h.symm⟩⟩
  rw [psiBlockItem, hset, csSup_singleton]

/-- At `δ = 0`, `psiBlock` evaluates to `blockMaxObj hr f k uk x`. -/
@[simp]
theorem psiBlock_zero {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (k : Fin s) (uk : BlockSpace m k) (x : DecisionSpace n) :
    psiBlock hr f normK k uk 0 x = blockMaxObj hr f k uk x := by
  simp [psiBlock, blockMaxObj_def]

/-- At `δ = 0`, `psi` evaluates to `nominalObj hr f₀ f u x`. -/
@[simp]
theorem psi_zero {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (u : ParamSpace m) (x : DecisionSpace n) :
    psi hr f₀ f normK u 0 x = nominalObj hr f₀ f u x := by
  simp [psi, nominalObj_def]

private lemma nominalObj_le_psi_of_mem_uncertaintySet {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_cont : ∀ k : Fin s, ∀ i : Fin (r k), ∀ x : DecisionSpace n,
      Continuous (fun z : BlockSpace m k ↦ f k i z x))
    {u v : ParamSpace m} {δ : ℝ} (hv : v ∈ uncertaintySet normK u δ) (x : DecisionSpace n) :
    nominalObj hr f₀ f v x ≤ psi hr f₀ f normK u δ x := by
  simp only [nominalObj_def, psi]
  gcongr with k _
  rw [blockMaxObj_le_iff hr]
  intro i
  have hex : ∃ w ∈ blockUnitBall normK k, v k = u k + δ • w := by
    rcases eq_or_ne δ 0 with rfl | hδ
    · have hv0 : normK k (v k - u k) ≤ 0 := by simpa using hv k
      have hveq : v k = u k :=
        sub_eq_zero.1 (hnormK k _ (le_antisymm hv0 (apply_nonneg (normK k) _)))
      exact ⟨0, zero_mem_blockUnitBall normK k, by simp [hveq]⟩
    · refine ⟨δ⁻¹ • (v k - u k), ?_, ?_⟩
      · rw [mem_blockUnitBall_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_inv]
        exact inv_mul_le_one_of_le₀ (hv k) (abs_nonneg δ)
      · rw [smul_smul, mul_inv_cancel₀ hδ, one_smul, add_sub_cancel]
  obtain ⟨w, hwB, hw_eq⟩ := hex
  calc f k i (v k) x
      = f k i (u k + δ • w) x := by rw [hw_eq]
    _ ≤ psiBlockItem f normK k i (u k) δ x :=
        le_psiBlockItem hnormK i (u k) δ x (hf_cont · · x) hwB
    _ ≤ psiBlock hr f normK k (u k) δ x :=
        Finset.le_sup' (fun j ↦ psiBlockItem f normK k j (u k) δ x) (Finset.mem_univ i)

/-- Minimax interchange: $\sup_{v \in U(u, \delta)} \text{nominalObj}(v, x) = \psi(u, \delta, x)$
for all $u \in \mathbb{R}^m$, $\delta \in \mathbb{R}$, and $x \in \mathbb{R}^n$. -/
theorem robustInnerObj_eq_psi {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_cont : ∀ k : Fin s, ∀ i : Fin (r k), ∀ x : DecisionSpace n,
      Continuous (fun z : BlockSpace m k ↦ f k i z x))
    (u : ParamSpace m) (δ : ℝ) (x : DecisionSpace n) :
    robustInnerObj hr f₀ f normK u δ x = psi hr f₀ f normK u δ x := by
  have h_attain : ∀ k : Fin s, ∃ vk : BlockSpace m k,
      normK k (vk - u k) ≤ |δ| ∧ blockMaxObj hr f k vk x = psiBlock hr f normK k (u k) δ x := by
    intro k
    have hne : (Finset.univ : Finset (Fin (r k))).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k))
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image Finset.univ (fun j ↦ psiBlockItem f normK k j (u k) δ x) hne
    obtain ⟨w, hwB, hw_eq⟩ :=
      exists_mem_blockUnitBall_psiBlockItem_eq hnormK k i (u k) δ x (hf_cont · · x)
    refine ⟨u k + δ • w, ?_, ?_⟩
    · rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg δ) hwB
    · have hpsi_eq : psiBlock hr f normK k (u k) δ x = psiBlockItem f normK k i (u k) δ x :=
        le_antisymm
          ((Finset.sup'_le_iff hne (fun j ↦ psiBlockItem f normK k j (u k) δ x)).2
            fun j _ ↦ hi j (Finset.mem_univ j))
          (Finset.le_sup' (fun j ↦ psiBlockItem f normK k j (u k) δ x) (Finset.mem_univ i))
      rw [hpsi_eq, ← hw_eq]
      refine le_antisymm ?_ (le_blockMaxObj hr f k i _ _)
      rw [blockMaxObj_le_iff hr]
      intro j
      calc f k j (u k + δ • w) x
          ≤ psiBlockItem f normK k j (u k) δ x :=
            le_psiBlockItem hnormK j (u k) δ x (hf_cont · · x) hwB
        _ ≤ psiBlockItem f normK k i (u k) δ x := hi j (Finset.mem_univ j)
        _ ≤ f k i (u k + δ • w) x := hw_eq.ge
  choose v_star hv_star_mem hv_star_eq using h_attain
  let vStar : ParamSpace m := WithLp.toLp 2 v_star
  have hvStar_mem : vStar ∈ uncertaintySet normK u δ := fun k ↦ hv_star_mem k
  have hvStar_val : nominalObj hr f₀ f vStar x = psi hr f₀ f normK u δ x := by
    simp only [nominalObj_def, psi, vStar, hv_star_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_of_mem (self_mem_uncertaintySet normK u δ)).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact nominalObj_le_psi_of_mem_uncertaintySet hr f₀ f hnormK hf_cont hv x
  · rw [← hvStar_val]
    refine le_csSup ?_ ⟨vStar, hvStar_mem, rfl⟩
    refine ⟨psi hr f₀ f normK u δ x, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact nominalObj_le_psi_of_mem_uncertaintySet hr f₀ f hnormK hf_cont hv x

end EnvelopeDefs

/-! ### Local Lipschitz Regularity of Envelopes and Attainment -/

section RegularityAndAttainment

/-- Pointwise maximum of two locally Lipschitz real functions is locally Lipschitz. -/
theorem isLocallyLipschitzAt_sup {E : Type*} [SeminormedAddCommGroup E]
    {g₁ g₂ : E → ℝ} {x : E}
    (hg₁ : VariationalAnalysis.IsLocallyLipschitzAt g₁ x)
    (hg₂ : VariationalAnalysis.IsLocallyLipschitzAt g₂ x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ max (g₁ z) (g₂ z)) x := by
  obtain ⟨K₁, hK₁, U₁, hU₁, hl₁⟩ := hg₁
  obtain ⟨K₂, hK₂, U₂, hU₂, hl₂⟩ := hg₂
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩
  have h1 : |g₁ y - g₁ z| ≤ max K₁ K₂ * ‖y - z‖ :=
    (hl₁ y hy.1 z hz.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : |g₂ y - g₂ z| ≤ max K₁ K₂ * ‖y - z‖ :=
    (hl₂ y hy.2 z hz.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [abs_le] at h1 h2 ⊢
  constructor
  · have hmin : -(max K₁ K₂ * ‖y - z‖) + max (g₁ z) (g₂ z) ≤ max (g₁ y) (g₂ y) := by
      rcases le_total (g₁ z) (g₂ z) with hle | hle
      · rw [max_eq_right hle]
        exact le_trans (by linarith [h2.1]) (le_max_right _ _)
      · rw [max_eq_left hle]
        exact le_trans (by linarith [h1.1]) (le_max_left _ _)
    linarith
  · have hmax : max (g₁ y) (g₂ y) ≤ max (g₁ z) (g₂ z) + max K₁ K₂ * ‖y - z‖ := by
      refine max_le ?_ ?_
      · exact le_trans (by linarith [h1.2]) (add_le_add_left (le_max_left (g₁ z) (g₂ z)) _)
      · exact le_trans (by linarith [h2.2]) (add_le_add_left (le_max_right (g₁ z) (g₂ z)) _)
    linarith

/-- Finite `Finset.sup'` of locally Lipschitz real functions is locally Lipschitz. -/
theorem isLocallyLipschitzAt_finset_sup' {E ι : Type*} [SeminormedAddCommGroup E]
    (S : Finset ι) (hS : S.Nonempty) {g : ι → E → ℝ} {x : E}
    (hg : ∀ i ∈ S, VariationalAnalysis.IsLocallyLipschitzAt (g i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ S.sup' hS (fun i ↦ g i z)) x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hg a (Finset.mem_singleton_self a)
    · have heq : (fun z ↦ (insert a t).sup' hS (fun i ↦ g i z)) =
          fun z ↦ max (g a z) (t.sup' ht (fun i ↦ g i z)) := by
        ext z
        exact Finset.sup'_insert ht (f := fun i ↦ g i z)
      rw [heq]
      exact isLocallyLipschitzAt_sup (hg a (Finset.mem_insert_self a t))
        (ih ht fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Finite `Finset.sum` of locally Lipschitz real functions is locally Lipschitz. -/
theorem isLocallyLipschitzAt_finset_sum {E ι : Type*} [SeminormedAddCommGroup E]
    (S : Finset ι) {g : ι → E → ℝ} {x : E}
    (hg : ∀ i ∈ S, VariationalAnalysis.IsLocallyLipschitzAt (g i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ ∑ i ∈ S, g i z) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert a t hat ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a t, g i z) = fun z ↦ g a z + ∑ i ∈ t, g i z := by
      ext z
      exact Finset.sum_insert hat
    rw [heq]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma locallyLipschitz_tube_bound {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {g : X → ℝ} (hg : LocallyLipschitz g) {K : Set Y}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {φ : Y → X} (hφ : Continuous φ) :
    ∃ L ≥ (0 : ℝ), ∃ ε > (0 : ℝ), ∀ w ∈ K, ∀ z₁ z₂ : X,
      dist z₁ (φ w) < ε → dist z₂ (φ w) < ε → |g z₁ - g z₂| ≤ L * ‖z₁ - z₂‖ := by
  classical
  have hcover : ∀ w ∈ K, ∃ (Lw : ℝ≥0) (εw : ℝ), 0 < εw ∧
      LipschitzOnWith Lw g (Metric.ball (φ w) εw) := by
    intro w _
    obtain ⟨Lw, U, hU, hLip⟩ := hg (φ w)
    obtain ⟨εw, hεw, hball⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨Lw, εw, hεw, hLip.mono hball⟩
  choose Lw εw hεw hLipw using fun w : K ↦ hcover w.1 w.2
  have hopen : ∀ w : K, IsOpen (φ ⁻¹' Metric.ball (φ w.1) (εw w / 2)) :=
    fun w ↦ Metric.isOpen_ball.preimage hφ
  have hsub : K ⊆ ⋃ w : K, φ ⁻¹' Metric.ball (φ w.1) (εw w / 2) := by
    intro w hw
    exact mem_iUnion.2 ⟨⟨w, hw⟩, by simp [Metric.mem_ball, half_pos (hεw ⟨w, hw⟩)]⟩
  obtain ⟨S, hS_cov⟩ := hK_comp.elim_finite_subcover _ hopen hsub
  obtain ⟨w₀, hw₀⟩ := hK_ne
  have hS_ne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hS_cov hw₀
    · exact hne
  let L : ℝ := S.sup' hS_ne (fun w ↦ (Lw w : ℝ))
  let ε : ℝ := S.inf' hS_ne (fun w ↦ εw w / 2)
  have hL : 0 ≤ L := le_trans (Lw hS_ne.choose).coe_nonneg
    (Finset.le_sup' (fun w ↦ (Lw w : ℝ)) hS_ne.choose_spec)
  have hε : 0 < ε := (Finset.lt_inf'_iff hS_ne).2 fun w _ ↦ half_pos (hεw w)
  refine ⟨L, hL, ε, hε, fun w hw z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  obtain ⟨wj, hwjS, hw_in⟩ := mem_iUnion₂.1 (hS_cov hw)
  have hεj : ε ≤ εw wj / 2 := Finset.inf'_le _ hwjS
  have hLj : (Lw wj : ℝ) ≤ L := Finset.le_sup' (fun u ↦ (Lw u : ℝ)) hwjS
  have hz₁_ball : z₁ ∈ Metric.ball (φ wj.1) (εw wj) := Metric.mem_ball.2 <| by
    have h1 : dist (φ w) (φ wj.1) < εw wj / 2 := Metric.mem_ball.1 hw_in
    linarith [dist_triangle z₁ (φ w) (φ wj.1), hz₁.trans_le hεj, half_lt_self (hεw wj)]
  have hz₂_ball : z₂ ∈ Metric.ball (φ wj.1) (εw wj) := Metric.mem_ball.2 <| by
    have h1 : dist (φ w) (φ wj.1) < εw wj / 2 := Metric.mem_ball.1 hw_in
    linarith [dist_triangle z₂ (φ w) (φ wj.1), hz₂.trans_le hεj, half_lt_self (hεw wj)]
  have hdist := (hLipw wj).dist_le_mul z₁ hz₁_ball z₂ hz₂_ball
  rw [Real.dist_eq, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right hLj (norm_nonneg _))

/-- If `f k i` is $C^1$, then `(uk, δ, x) ↦ psiBlockItem f normK k i uk δ x` is locally Lipschitz
at every point `(uBar k, δBar, xBar)`. -/
theorem isLocallyLipschitzAt_psiBlockItem {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    (k : Fin s) (i : Fin (r k))
    (p₀ : (BlockSpace m k × ℝ) × DecisionSpace n) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun p : (BlockSpace m k × ℝ) × DecisionSpace n ↦
        psiBlockItem f normK k i p.1.1 p.1.2 p.2) p₀ := by
  have hcomp_B := IsNormOn.isCompact_blockUnitBall hnormK k
  have hne_B := nonempty_blockUnitBall normK k
  obtain ⟨R, hR⟩ := hcomp_B.isBounded.subset_closedBall (0 : BlockSpace m k)
  let R' : ℝ := max R 0
  have hR' : ∀ w ∈ blockUnitBall normK k, ‖w‖ ≤ R' := fun w hw ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw : ‖w‖ ≤ R).trans
      (le_max_left _ _)
  let φ : BlockSpace m k → BlockSpace m k × DecisionSpace n :=
    fun w ↦ (p₀.1.1 + p₀.1.2 • w, p₀.2)
  have hφ_cont : Continuous φ :=
    Continuous.prodMk (continuous_const.add (continuous_const_smul p₀.1.2)) continuous_const
  obtain ⟨L, hL, ε, hε, htube⟩ :=
    locallyLipschitz_tube_bound (hf_c1 k i).locallyLipschitz hne_B hcomp_B hφ_cont
  let r₀ : ℝ := ε / (R' + 3)
  have hr₀ : 0 < r₀ := div_pos hε (by positivity)
  have hstep_dist : ∀ (p q : (BlockSpace m k × ℝ) × DecisionSpace n), ∀ w ∈ blockUnitBall normK k,
      dist (p.1.1 + p.1.2 • w, p.2) (q.1.1 + q.1.2 • w, q.2) ≤ (R' + 2) * ‖p - q‖ := by
    intro p q w hw
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    have hpq1 : ‖p.1.1 - q.1.1‖ ≤ ‖p - q‖ :=
      (norm_fst_le (p.1 - q.1)).trans (norm_fst_le (p - q))
    have hpq2 : |p.1.2 - q.1.2| ≤ ‖p - q‖ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le (p.1 - q.1)).trans (norm_fst_le (p - q))
    have hpq3 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
    have h1 : ‖(p.1.1 + p.1.2 • w) - (q.1.1 + q.1.2 • w)‖ ≤ (R' + 2) * ‖p - q‖ := by
      have heq : (p.1.1 + p.1.2 • w) - (q.1.1 + q.1.2 • w) =
          (p.1.1 - q.1.1) + (p.1.2 - q.1.2) • w := by module
      rw [heq]
      calc ‖(p.1.1 - q.1.1) + (p.1.2 - q.1.2) • w‖
          ≤ ‖p.1.1 - q.1.1‖ + ‖(p.1.2 - q.1.2) • w‖ := norm_add_le _ _
        _ = ‖p.1.1 - q.1.1‖ + |p.1.2 - q.1.2| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖p - q‖ + ‖p - q‖ * R' := by
            gcongr
            exact hR' w hw
        _ ≤ (R' + 2) * ‖p - q‖ := by nlinarith [norm_nonneg (p - q)]
    exact max_le h1 (hpq3.trans
      (by nlinarith [norm_nonneg (p - q), show 0 ≤ R' from le_max_right _ _]))
  refine ⟨L * (R' + 2), by positivity, Metric.ball p₀ r₀, Metric.ball_mem_nhds p₀ hr₀,
    fun p hp q hq ↦ ?_⟩
  have h_in : ∀ u ∈ Metric.ball p₀ r₀, ∀ w ∈ blockUnitBall normK k,
      dist (u.1.1 + u.1.2 • w, u.2) (φ w) < ε := by
    intro u hu w hw
    have hd := hstep_dist u p₀ w hw
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hmul : (R' + 2) * ‖u - p₀‖ < ε := calc
      (R' + 2) * ‖u - p₀‖ ≤ (R' + 3) * ‖u - p₀‖ := by nlinarith [norm_nonneg (u - p₀)]
      _ < (R' + 3) * r₀ := mul_lt_mul_of_pos_left hu (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
    exact hd.trans_lt hmul
  have h_one_side : ∀ u v : (BlockSpace m k × ℝ) × DecisionSpace n,
      u ∈ Metric.ball p₀ r₀ → v ∈ Metric.ball p₀ r₀ →
      psiBlockItem f normK k i u.1.1 u.1.2 u.2 - psiBlockItem f normK k i v.1.1 v.1.2 v.2 ≤
        L * (R' + 2) * ‖u - v‖ := by
    intro u v hu hv
    have hf_cont_u : ∀ k' i', Continuous (fun z : BlockSpace m k' ↦ f k' i' z u.2) := fun k' i' ↦
      (hf_c1 k' i').continuous.comp (continuous_id.prodMk continuous_const)
    have hf_cont_v : ∀ k' i', Continuous (fun z : BlockSpace m k' ↦ f k' i' z v.2) := fun k' i' ↦
      (hf_c1 k' i').continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨w, hwB, hw_eq⟩ :=
      exists_mem_blockUnitBall_psiBlockItem_eq hnormK k i u.1.1 u.1.2 u.2 hf_cont_u
    have hle_v : f k i (v.1.1 + v.1.2 • w) v.2 ≤ psiBlockItem f normK k i v.1.1 v.1.2 v.2 :=
      le_psiBlockItem hnormK i v.1.1 v.1.2 v.2 hf_cont_v hwB
    have hdiff := htube w hwB (u.1.1 + u.1.2 • w, u.2) (v.1.1 + v.1.2 • w, v.2)
      (h_in u hu w hwB) (h_in v hv w hwB)
    have hdiff' : f k i (u.1.1 + u.1.2 • w) u.2 - f k i (v.1.1 + v.1.2 • w) v.2 ≤
        L * (R' + 2) * ‖u - v‖ :=
      (abs_le.1 hdiff).2.trans
        ((mul_le_mul_of_nonneg_left (hstep_dist u v w hwB) hL).trans_eq (mul_assoc _ _ _).symm)
    linarith
  rw [abs_le]
  refine ⟨?_, h_one_side p q hp hq⟩
  have hswap := h_one_side q p hq hp
  rw [norm_sub_rev] at hswap
  linarith

/-- If each `f k i` is $C^1$, then `(uk, δ, x) ↦ psiBlock hr f normK k uk δ x` is locally
Lipschitz everywhere. -/
theorem isLocallyLipschitzAt_psiBlock {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    (k : Fin s) (p₀ : (BlockSpace m k × ℝ) × DecisionSpace n) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun p : (BlockSpace m k × ℝ) × DecisionSpace n ↦
        psiBlock hr f normK k p.1.1 p.1.2 p.2) p₀ :=
  isLocallyLipschitzAt_finset_sup' Finset.univ
    (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k)))
    fun i _ ↦ isLocallyLipschitzAt_psiBlockItem hnormK hf_c1 k i p₀

/-- If `f₀` is locally Lipschitz and each `f k i` is $C^1$, then `(z, x) ↦ psi hr f₀ f normK
z.ofLp.1 z.ofLp.2 x` is locally Lipschitz everywhere on `PerturbSpace m × DecisionSpace n`. -/
theorem isLocallyLipschitzAt_psi {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    (q₀ : PerturbSpace m × DecisionSpace n) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun q : PerturbSpace m × DecisionSpace n ↦
        psi hr f₀ f normK q.1.ofLp.1 q.1.ofLp.2 q.2) q₀ := by
  have hf₀_part : VariationalAnalysis.IsLocallyLipschitzAt
      (fun q : PerturbSpace m × DecisionSpace n ↦ f₀ q.2) q₀ := by
    obtain ⟨K, U, hU, hLip⟩ := hf₀ q₀.2
    refine ⟨(K : ℝ), K.coe_nonneg, Prod.snd ⁻¹' U, continuous_snd.continuousAt hU,
      fun p hp q hq ↦ ?_⟩
    have hd := hLip.dist_le_mul p.2 hp q.2 hq
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) K.coe_nonneg)
  refine hf₀_part.add (isLocallyLipschitzAt_finset_sum Finset.univ fun k _ ↦ ?_)
  let proj : PerturbSpace m × DecisionSpace n → (BlockSpace m k × ℝ) × DecisionSpace n :=
    fun q ↦ ((q.1.ofLp.1 k, q.1.ofLp.2), q.2)
  obtain ⟨K, hK, U, hU, hLip⟩ := isLocallyLipschitzAt_psiBlock hr hnormK hf_c1 k (proj q₀)
  have hofLp_cont : Continuous (fun z : PerturbSpace m ↦ z.ofLp) :=
    ((WithLp.linearEquiv 2 ℝ (ParamSpace m × ℝ)).toContinuousLinearEquiv).continuous
  have hproj_cont : Continuous proj :=
    Continuous.prodMk
      (Continuous.prodMk
        ((PiLp.continuous_apply 2 (fun k ↦ BlockSpace m k) k).comp
          (continuous_fst.comp (hofLp_cont.comp continuous_fst)))
        (continuous_snd.comp (hofLp_cont.comp continuous_fst)))
      continuous_snd
  refine ⟨K, hK, proj ⁻¹' U, hproj_cont.continuousAt hU, fun p hp q hq ↦ ?_⟩
  have hnorm_le : ‖proj p - proj q‖ ≤ ‖p - q‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    have h1 : ‖p.1.ofLp.1 k - q.1.ofLp.1 k‖ ≤ ‖p - q‖ :=
      (PiLp.norm_apply_le (p.1.ofLp.1 - q.1.ofLp.1) k).trans
        ((WithLp.norm_fst_le (x := p.1 - q.1)).trans (norm_fst_le (p - q)))
    have h2 : ‖p.1.ofLp.2 - q.1.ofLp.2‖ ≤ ‖p - q‖ :=
      (WithLp.norm_snd_le (x := p.1 - q.1)).trans (norm_fst_le (p - q))
    exact max_le (max_le h1 h2) (norm_snd_le (p - q))
  exact (hLip (proj p) hp (proj q) hq).trans (mul_le_mul_of_nonneg_left hnorm_le hK)

/-- Joint continuity of `psi hr f₀ f normK`. -/
theorem continuous_psi {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i))) :
    Continuous (fun q : PerturbSpace m × DecisionSpace n ↦
      psi hr f₀ f normK q.1.ofLp.1 q.1.ofLp.2 q.2) :=
  continuous_iff_continuousAt.2 fun q₀ ↦
    (isLocallyLipschitzAt_psi hr hf₀ hnormK hf_c1 q₀).continuousAt

/-- Continuity of `nominalObj hr f₀ f uBar` in `x`. -/
theorem continuous_nominalObj {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    (uBar : ParamSpace m) :
    Continuous (nominalObj hr f₀ f uBar) := by
  have hcont_psi := continuous_psi hr hf₀ (fun _ ↦ isNormOn_normSeminorm _) hf_c1
  have heq : nominalObj hr f₀ f uBar =
      (fun q : PerturbSpace m × DecisionSpace n ↦
        psi hr f₀ f (fun _ ↦ normSeminorm ℝ _) q.1.ofLp.1 q.1.ofLp.2 q.2) ∘
        fun x : DecisionSpace n ↦ (WithLp.toLp 2 (uBar, (0 : ℝ)), x) :=
    funext fun x ↦ (psi_zero hr f₀ f (fun _ ↦ normSeminorm ℝ _) uBar x).symm
  exact heq ▸ hcont_psi.comp (continuous_const.prodMk continuous_id)

/-- When `X` is nonempty and compact, the nominal minimizer set `M` is nonempty. -/
theorem nonempty_minimizerSet {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) :
    (minimizerSet hr f₀ f X uBar).Nonempty := by
  obtain ⟨xBar, hxBarX, hxBar_min⟩ :=
    hX_comp.exists_isMinOn hX_ne (continuous_nominalObj hr hf₀ hf_c1 uBar).continuousOn
  exact ⟨xBar, hxBarX, hxBar_min⟩

/-- When `X` is compact, the nominal minimizer set `M` is compact. -/
theorem isCompact_minimizerSet {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_comp : IsCompact X)
    (uBar : ParamSpace m) :
    IsCompact (minimizerSet hr f₀ f X uBar) := by
  have hcont := continuous_nominalObj hr hf₀ hf_c1 uBar
  have hclosed : IsClosed {x : DecisionSpace n | nominalObj hr f₀ f uBar x ≤
      nominalVal hr f₀ f X uBar} :=
    isClosed_le hcont continuous_const
  have heq : minimizerSet hr f₀ f X uBar =
      X ∩ {x : DecisionSpace n | nominalObj hr f₀ f uBar x ≤ nominalVal hr f₀ f X uBar} := by
    ext x
    simp only [mem_minimizerSet_iff, mem_inter_iff, mem_ofPred_eq, isMinOn_iff]
    refine and_congr_right fun hxX ↦ ⟨fun hmin ↦ ?_, fun hle y hyX ↦ ?_⟩
    · by_cases hX_ne : X.Nonempty
      · exact le_csInf (hX_ne.image _) (by rintro _ ⟨y, hyX, rfl⟩; exact hmin y hyX)
      · exact absurd ⟨x, hxX⟩ hX_ne
    · exact hle.trans (csInf_le (hX_comp.image hcont).bddBelow ⟨y, hyX, rfl⟩)
  rw [heq]
  exact hX_comp.inter_right hclosed

/-- For every `z : PerturbSpace m`, `minValueFun` is attained at some `x ∈ X` with value
`psi hr f₀ f normK z.ofLp.1 z.ofLp.2 x`. -/
theorem exists_isMinOn_psi {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (z : PerturbSpace m) :
    ∃ x ∈ X, psi hr f₀ f normK z.ofLp.1 z.ofLp.2 x = minValueFun hr f₀ f X normK z ∧
      ∀ y ∈ X, minValueFun hr f₀ f X normK z ≤ psi hr f₀ f normK z.ofLp.1 z.ofLp.2 y := by
  have hcont_x : Continuous (fun x : DecisionSpace n ↦
      psi hr f₀ f normK z.ofLp.1 z.ofLp.2 x) :=
    (continuous_psi hr hf₀ hnormK hf_c1).comp (continuous_const.prodMk continuous_id)
  have hf_cont_1 : ∀ k i x, Continuous (fun uk : BlockSpace m k ↦ f k i uk x) := fun k i x ↦
    (hf_c1 k i).continuous.comp (continuous_id.prodMk continuous_const)
  have hfun_eq : (fun x : DecisionSpace n ↦ robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2 x) =
      fun x ↦ psi hr f₀ f normK z.ofLp.1 z.ofLp.2 x := funext fun x ↦
    robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1 z.ofLp.1 z.ofLp.2 x
  obtain ⟨x, hxX, hx_min⟩ := hX_comp.exists_isMinOn hX_ne hcont_x.continuousOn
  have hval : minValueFun hr f₀ f X normK z = psi hr f₀ f normK z.ofLp.1 z.ofLp.2 x := by
    simp only [minValueFun_def, hfun_eq]
    refine le_antisymm ?_ ?_
    · exact csInf_le (hX_comp.image hcont_x).bddBelow ⟨x, hxX, rfl⟩
    · exact le_csInf (hX_ne.image _) (by rintro _ ⟨y, hyX, rfl⟩; exact hx_min hyX)
  exact ⟨x, hxX, hval.symm, fun y hyX ↦ hval ▸ hx_min hyX⟩

/-- Active-set stability: along `(u_ν, δ_ν, x_ν) → (uBar, 0, xBar)`, every index attaining
`psiBlock` eventually belongs to `activeIndices f uBar xBar k`. -/
theorem activeIndices_eventually_subset {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {uSeq : ℕ → ParamSpace m} {δSeq : ℕ → ℝ} {xSeq : ℕ → DecisionSpace n}
    {uBar : ParamSpace m} {xBar : DecisionSpace n}
    (hu : Tendsto uSeq atTop (𝓝 uBar))
    (hδ : Tendsto δSeq atTop (𝓝 0))
    (hx : Tendsto xSeq atTop (𝓝 xBar))
    (k : Fin s) :
    ∀ᶠ ν in atTop, ∀ i : Fin (r k),
      psiBlockItem f normK k i (uSeq ν k) (δSeq ν) (xSeq ν) =
        psiBlock hr f normK k (uSeq ν k) (δSeq ν) (xSeq ν) →
      i ∈ activeIndices f uBar xBar k := by
  let seq : ℕ → (BlockSpace m k × ℝ) × DecisionSpace n :=
    fun ν ↦ ((uSeq ν k, δSeq ν), xSeq ν)
  have hseq : Tendsto seq atTop (𝓝 ((uBar k, (0 : ℝ)), xBar)) :=
    ((((PiLp.continuous_apply 2 (fun j ↦ BlockSpace m j) k).tendsto uBar).comp
      hu).prodMk_nhds hδ).prodMk_nhds hx
  have hcont_item : ∀ i : Fin (r k),
      Tendsto (fun ν ↦ psiBlockItem f normK k i (uSeq ν k) (δSeq ν) (xSeq ν))
        atTop (𝓝 (f k i (uBar k) xBar)) := by
    intro i
    have hcont := (isLocallyLipschitzAt_psiBlockItem hnormK hf_c1 k i
      ((uBar k, (0 : ℝ)), xBar)).continuousAt
    rw [ContinuousAt, psiBlockItem_zero] at hcont
    exact hcont.comp hseq
  have hcont_block :
      Tendsto (fun ν ↦ psiBlock hr f normK k (uSeq ν k) (δSeq ν) (xSeq ν))
        atTop (𝓝 (blockMaxObj hr f k (uBar k) xBar)) := by
    have hcont := (isLocallyLipschitzAt_psiBlock hr hnormK hf_c1 k
      ((uBar k, (0 : ℝ)), xBar)).continuousAt
    rw [ContinuousAt, psiBlock_zero] at hcont
    change Tendsto ((fun p : (BlockSpace m k × ℝ) × DecisionSpace n ↦
      psiBlock hr f normK k p.1.1 p.1.2 p.2) ∘ seq) atTop (𝓝 (blockMaxObj hr f k (uBar k) xBar))
    exact hcont.comp hseq
  have h_each : ∀ i : Fin (r k), ∀ᶠ ν in atTop,
      psiBlockItem f normK k i (uSeq ν k) (δSeq ν) (xSeq ν) =
        psiBlock hr f normK k (uSeq ν k) (δSeq ν) (xSeq ν) →
      i ∈ activeIndices f uBar xBar k := by
    intro i
    by_cases hi : i ∈ activeIndices f uBar xBar k
    · exact Eventually.of_forall fun _ _ ↦ hi
    · rw [mem_activeIndices_iff_eq_blockMaxObj hr] at hi
      have hlt : f k i (uBar k) xBar < blockMaxObj hr f k (uBar k) xBar :=
        lt_of_le_of_ne (le_blockMaxObj hr f k i _ _) hi
      filter_upwards [(tendsto_order.1 (hcont_block.sub (hcont_item i))).1 0 (sub_pos.2 hlt)]
        with ν hν heq
      linarith
  exact eventually_all.2 h_each

end RegularityAndAttainment

end Papers.arxiv_2208_09725
