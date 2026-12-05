module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Frolkina, "All projections of a
   typical Cantor set are Cantor sets", arXiv:2212.02982, https://arxiv.org/abs/2212.02982, DOI:
   https://doi.org/10.1016/j.topol.2020.107192. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Dimension.ZeroDimensional
public import Papers.arxiv_2212_02982.Projections

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Zero-Dimensionality of All Projections of a Typical Cantor Set (Statement 1.6)

Formalization of Section 4 (Lemmas 4.1–4.3 and Statement 1.6) of Olga Frolkina,
*All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`),
under standard Lean axioms.

We prove the ball-chain lemma for connected unions of closed Euclidean balls (Lemma 4.1), define
the projected polygonal path-length infimum over nonzero subspaces (`nonzeroSubspaceProjPathInf`,
the sharp repair valid for all $N \ge 1$) and over proper nonzero subspaces
(`properSubspaceProjPathInf`, the source paper's $\lambda(A)$), prove their coincidence for
$N \ge 2$ and strict positivity on general-position configurations of size at least $N + 1$
(Lemma 4.2), exhibit a concrete $N = 1$ counterexample to the verbatim proper-subspace formulation
of Lemmas 4.2 and 4.3, prove the uniform diameter bound on connected components of projected ball
unions (Lemma 4.3), and construct the dense $G_\delta$ subset `zeroDimProjSet N` of
`CantorSubsets N` whose orthogonal projection onto every linear subspace has covering dimension
zero (Statement 1.6).

## Main declarations

- **Lemma 4.1**: `exists_chain_of_isConnected_iUnion_closedBall`, `lemma_ball_chain`.
- **Projected path infimum and Lemma 4.2**: `projPathSum`, `projPathSum_def`,
  `nonzeroSubspaceProjPathInf`, `nonzeroSubspaceProjPathInf_def`,
  `properSubspaceProjPathInf`, `properSubspaceProjPathInf_def`,
  `properSubspaceProjPathInf_eq_nonzeroSubspaceProjPathInf`,
  `nonzeroSubspaceProjPathInf_pos`, `properSubspaceProjPathInf_pos`,
  `erratum_lemma_4_2_and_4_3_dim_one`.
- **Lemma 4.3**: `diam_connectedComponent_orthProj_iUnion_closedBall_lt`,
  `diam_connectedComponentIn_orthProj_iUnion_closedBall_lt`,
  `diam_connectedComponentIn_orthProj_iUnion_closedBall_lt_of_two_le`.
- **Statement 1.6**: `zeroDimLayer`, `zeroDimLayer_def`, `mem_zeroDimLayer_iff`,
  `zeroDimProjSet`, `zeroDimProjSet_def`, `mem_zeroDimProjSet_iff`,
  `isOpen_zeroDimLayer`, `dense_zeroDimLayer`, `isGδ_zeroDimProjSet`, `dense_zeroDimProjSet`,
  `isTotallyDisconnected_orthProj_of_mem_zeroDimProjSet`,
  `coveringDim_orthProj_eq_zero_of_mem_zeroDimProjSet`, `statement_zero_dim`.

## Source correspondence

- `main.tex` (`arXiv:2212.02982v1`):
  - Section 1, Statement 1.6 (, lines 365–374) and Section 4 (lines 1299–1418):
    `zeroDimLayer`, `zeroDimProjSet`, `isOpen_zeroDimLayer`, `dense_zeroDimLayer`,
    `isGδ_zeroDimProjSet`, `dense_zeroDimProjSet`,
    `isTotallyDisconnected_orthProj_of_mem_zeroDimProjSet`,
    `coveringDim_orthProj_eq_zero_of_mem_zeroDimProjSet`, `statement_zero_dim`.
  - Section 4, Lemma 4.1 (, lines 1050–1172):
    `exists_chain_of_isConnected_iUnion_closedBall`, `lemma_ball_chain`.
  - Section 4, Notation $\lambda(A)$ and Lemma 4.2 (, lines 1177–1235):
    `projPathSum`, `nonzeroSubspaceProjPathInf`, `properSubspaceProjPathInf`,
    `properSubspaceProjPathInf_eq_nonzeroSubspaceProjPathInf`,
    `nonzeroSubspaceProjPathInf_pos`, `properSubspaceProjPathInf_pos`,
    `erratum_lemma_4_2_and_4_3_dim_one`.
  - Section 4, Lemma 4.3 (, lines 1238–1295):
    `diam_connectedComponent_orthProj_iUnion_closedBall_lt`,
    `diam_connectedComponentIn_orthProj_iUnion_closedBall_lt`,
    `diam_connectedComponentIn_orthProj_iUnion_closedBall_lt_of_two_le`.
-/

public section

namespace Papers.arxiv_2212_02982

open Filter Function Metric Set TopologicalSpace Topology
open scoped NNReal Papers.arxiv_2212_02982

/-! ### 1. Connected Ball-Chain Lemma (Lemma 4.1) -/

section BallChain

private lemma dist_le_sum_consecutive {X : Type*} [PseudoMetricSpace X] :
    ∀ (n : ℕ) (f : Fin (n + 1) → X),
      dist (f 0) (f (Fin.last n)) ≤ ∑ j : Fin n, dist (f j.castSucc) (f j.succ)
  | 0, f => by simp
  | n + 1, f => by
      have ih := dist_le_sum_consecutive n (fun i : Fin (n + 1) ↦ f i.castSucc)
      rw [Fin.castSucc_zero] at ih
      have htri : dist (f 0) (f (Fin.last (n + 1))) ≤
          dist (f 0) (f (Fin.last n).castSucc) +
            dist (f (Fin.last n).castSucc) (f (Fin.last (n + 1))) :=
        dist_triangle _ _ _
      have hsum : (∑ j : Fin (n + 1), dist (f j.castSucc) (f j.succ)) =
          (∑ j : Fin n, dist (f j.castSucc.castSucc) (f j.succ.castSucc)) +
            dist (f (Fin.last n).castSucc) (f (Fin.last (n + 1))) := by
        simpa [Fin.castSucc_succ] using Fin.sum_univ_castSucc
          (fun j : Fin (n + 1) ↦ dist (f j.castSucc) (f j.succ))
      rw [hsum]
      linarith

private noncomputable def ballReach {X : Type*} [PseudoMetricSpace X] {q : ℕ}
    (p : Fin q → X) (δ : ℝ) (α : Fin q) : ℕ → Finset (Fin q)
  | 0 => {α}
  | m + 1 => by
      classical
      exact ballReach p δ α m ∪ Finset.univ.filter fun j ↦
        ∃ k ∈ ballReach p δ α m,
          (Metric.closedBall (p j) δ ∩ Metric.closedBall (p k) δ).Nonempty

private lemma mem_ballReach_zero {X : Type*} [PseudoMetricSpace X] {q : ℕ}
    (p : Fin q → X) (δ : ℝ) (α j : Fin q) :
    j ∈ ballReach p δ α 0 ↔ j = α := by
  simp [ballReach]

private lemma mem_ballReach_succ {X : Type*} [PseudoMetricSpace X] {q : ℕ}
    (p : Fin q → X) (δ : ℝ) (α j : Fin q) (m : ℕ) :
    j ∈ ballReach p δ α (m + 1) ↔
      j ∈ ballReach p δ α m ∨
        ∃ k ∈ ballReach p δ α m,
          (Metric.closedBall (p j) δ ∩ Metric.closedBall (p k) δ).Nonempty := by
  simp [ballReach]

private lemma ballReach_subset_succ {X : Type*} [PseudoMetricSpace X] {q : ℕ}
    (p : Fin q → X) (δ : ℝ) (α : Fin q) (m : ℕ) :
    ballReach p δ α m ⊆ ballReach p δ α (m + 1) :=
  fun j hj ↦ (mem_ballReach_succ p δ α j m).mpr (Or.inl hj)

private lemma ballReach_mono {X : Type*} [PseudoMetricSpace X] {q : ℕ}
    (p : Fin q → X) (δ : ℝ) (α : Fin q) :
    Monotone (ballReach p δ α) :=
  monotone_nat_of_le_succ (ballReach_subset_succ p δ α)

private lemma exists_ballReach_simple_path {X : Type*} [PseudoMetricSpace X] {q : ℕ}
    (p : Fin q → X) (δ : ℝ) (α : Fin q) :
    ∀ k : ℕ, ∀ u : Fin q, u ∈ ballReach p δ α k → (∀ m < k, u ∉ ballReach p δ α m) →
      ∃ (m : ℕ) (idx : Fin (m + 1) → Fin q),
        idx 0 = u ∧ idx (Fin.last m) = α ∧
        Function.Injective idx ∧ (∀ a : Fin (m + 1), idx a ∈ ballReach p δ α k) ∧
        ∀ j : Fin m, dist (p (idx j.castSucc)) (p (idx j.succ)) ≤ 2 * δ := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro u hu hmin
      cases k with
      | zero =>
          have huα : u = α := (mem_ballReach_zero p δ α u).mp hu
          refine ⟨0, fun _ ↦ α, huα.symm, rfl, fun a b _ ↦ Fin.ext (by omega),
            fun _ ↦ (mem_ballReach_zero p δ α α).mpr rfl, fun j ↦ Fin.elim0 j⟩
      | succ k₀ =>
          have hu_not : u ∉ ballReach p δ α k₀ := hmin k₀ (Nat.lt_succ_self k₀)
          obtain ⟨v, hv, z, hzu, hzv⟩ :=
            ((mem_ballReach_succ p δ α u k₀).mp hu).resolve_left hu_not
          have huv_dist : dist (p u) (p v) ≤ 2 * δ := by
            have h1 : dist (p u) z ≤ δ := by
              rw [dist_comm]; exact Metric.mem_closedBall.mp hzu
            have h2 : dist z (p v) ≤ δ := Metric.mem_closedBall.mp hzv
            linarith [dist_triangle (p u) z (p v)]
          have hv_ex : ∃ m, v ∈ ballReach p δ α m := ⟨k₀, hv⟩
          let k' : ℕ := Nat.find hv_ex
          have hk'_le : k' ≤ k₀ := Nat.find_min' hv_ex hv
          have hv_k' : v ∈ ballReach p δ α k' := Nat.find_spec hv_ex
          have hv_min : ∀ m < k', v ∉ ballReach p δ α m := fun m hm ↦ Nat.find_min hv_ex hm
          obtain ⟨m', idx', h0', hlast', hinj', hmem', hstep'⟩ :=
            ih k' (by omega) v hv_k' hv_min
          refine ⟨m' + 1, Fin.cons u idx', by simp, ?_, ?_, ?_, ?_⟩
          · rw [← Fin.succ_last, Fin.cons_succ]
            exact hlast'
          · intro a b
            refine Fin.cases ?_ (fun a' ↦ ?_) a <;>
              refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
            · rfl
            · simp only [Fin.cons_zero, Fin.cons_succ] at hab
              exact False.elim (hmin k' (by omega) (hab ▸ hmem' b'))
            · simp only [Fin.cons_zero, Fin.cons_succ] at hab
              exact False.elim (hmin k' (by omega) (hab.symm ▸ hmem' a'))
            · simp only [Fin.cons_succ] at hab
              exact congrArg Fin.succ (hinj' hab)
          · intro a
            refine Fin.cases ?_ (fun a' ↦ ?_) a
            · simpa using hu
            · simp only [Fin.cons_succ]
              exact ballReach_mono p δ α (by omega : k' ≤ k₀ + 1) (hmem' a')
          · intro j
            refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [h0', huv_dist]
            · simpa [Fin.castSucc_succ] using hstep' j'

private lemma exists_chain_of_isConnected_iUnion_closedBall_proper
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {q N : ℕ}
    {p : Fin q → X} {δ : ℝ} (hδ : 0 < δ)
    (hconn : IsConnected (⋃ i : Fin q, Metric.closedBall (p i) δ))
    (hdiam : 2 * δ * (N + 1 : ℝ) ≤ Metric.diam (⋃ i : Fin q, Metric.closedBall (p i) δ)) :
    ∃ (s : ℕ) (idx : Fin s → Fin q),
      N + 1 ≤ s ∧ Function.Injective idx ∧
      ∀ j : Fin (s - 1),
        dist (p (idx ⟨j.1, by omega⟩)) (p (idx ⟨j.1 + 1, by omega⟩)) ≤ 2 * δ := by
  classical
  let U : Set X := ⋃ i : Fin q, Metric.closedBall (p i) δ
  have hU_comp : IsCompact U := isCompact_iUnion fun i ↦ isCompact_closedBall (p i) δ
  have hU_ne : U.Nonempty := hconn.nonempty
  obtain ⟨⟨x, y⟩, ⟨hxU, hyU⟩, hmax⟩ :=
    (hU_comp.prod hU_comp).exists_isMaxOn (hU_ne.prod hU_ne) continuous_dist.continuousOn
  have hdiam_le : Metric.diam U ≤ dist x y :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦
      isMaxOn_iff.mp hmax (a, b) ⟨ha, hb⟩
  have hxy : 2 * δ * (N + 1 : ℝ) ≤ dist x y := hdiam.trans hdiam_le
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp hxU
  obtain ⟨α, hα⟩ := mem_iUnion.mp hyU
  have hpi₁_α : 2 * δ * (N : ℝ) ≤ dist (p i₁) (p α) := by
    have h1 : dist x (p i₁) ≤ δ := Metric.mem_closedBall.mp hi₁
    have h2 : dist (p α) y ≤ δ := by rw [dist_comm]; exact Metric.mem_closedBall.mp hα
    linarith [dist_triangle4 x (p i₁) (p α) y]
  have hstab : ∃ m ≤ q, ballReach p δ α m = ballReach p δ α (m + 1) := by
    by_contra hne
    push Not at hne
    have hcard_ge : ∀ m ≤ q + 1, m + 1 ≤ (ballReach p δ α m).card := by
      intro m
      induction m with
      | zero => intro _; simp [ballReach]
      | succ m ih =>
          intro hm
          have hss : ballReach p δ α m ⊂ ballReach p δ α (m + 1) :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨ballReach_subset_succ p δ α m, hne m (by omega)⟩
          have hlt := Finset.card_lt_card hss
          have := ih (by omega)
          omega
    have hbig := hcard_ge q (by omega)
    have hle : (ballReach p δ α q).card ≤ q := by
      simpa using Finset.card_le_univ (ballReach p δ α q)
    omega
  obtain ⟨m_stab, -, hm_stab⟩ := hstab
  have hclosed_step : ∀ j k : Fin q, k ∈ ballReach p δ α m_stab →
      (Metric.closedBall (p j) δ ∩ Metric.closedBall (p k) δ).Nonempty →
        j ∈ ballReach p δ α m_stab := by
    intro j k hk hinter
    rw [hm_stab]
    exact (mem_ballReach_succ p δ α j m_stab).mpr (Or.inr ⟨k, hk, hinter⟩)
  have hreach_univ : ballReach p δ α m_stab = Finset.univ := by
    let U₁ : Set X := ⋃ j ∈ ballReach p δ α m_stab, Metric.closedBall (p j) δ
    let U₂ : Set X := ⋃ j ∈ (ballReach p δ α m_stab)ᶜ, Metric.closedBall (p j) δ
    have hU₁_closed : IsClosed U₁ :=
      (ballReach p δ α m_stab).finite_toSet.isClosed_biUnion
        fun _ _ ↦ Metric.isClosed_closedBall
    have hU₂_closed : IsClosed U₂ :=
      (ballReach p δ α m_stab)ᶜ.finite_toSet.isClosed_biUnion
        fun _ _ ↦ Metric.isClosed_closedBall
    have hU_sub : U ⊆ U₁ ∪ U₂ := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      by_cases hjm : j ∈ ballReach p δ α m_stab
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, hjm, hj⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_compl.mpr hjm, hj⟩)
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hz₁
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz₂
      exact (Finset.mem_compl.mp hj) (hclosed_step j k hk ⟨z, hzj, hzk⟩)
    have hα_mem : α ∈ ballReach p δ α m_stab :=
      ballReach_mono p δ α (Nat.zero_le m_stab) ((mem_ballReach_zero p δ α α).mpr rfl)
    have hpα_U : p α ∈ U := mem_iUnion.mpr ⟨α, Metric.mem_closedBall_self hδ.le⟩
    have hpα_U₁ : p α ∈ U₁ := mem_iUnion₂.mpr ⟨α, hα_mem, Metric.mem_closedBall_self hδ.le⟩
    have hsub_or : U ⊆ U₁ ∨ U ⊆ U₂ :=
      isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected U₁ U₂
        hU₁_closed hU₂_closed hU_sub (by rw [hdisj.inter_eq, Set.inter_empty])
    have hU_U₁ : U ⊆ U₁ := hsub_or.resolve_right fun hU₂ ↦
      Set.disjoint_left.mp hdisj hpα_U₁ (hU₂ hpα_U)
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hpj_U₁ : p j ∈ U₁ := hU_U₁ (mem_iUnion.mpr ⟨j, Metric.mem_closedBall_self hδ.le⟩)
    obtain ⟨k, hk, hjk⟩ := mem_iUnion₂.mp hpj_U₁
    exact hclosed_step j k hk ⟨p j, Metric.mem_closedBall_self hδ.le, hjk⟩
  have hi₁_ex : ∃ m, i₁ ∈ ballReach p δ α m :=
    ⟨m_stab, by rw [hreach_univ]; exact Finset.mem_univ i₁⟩
  let m₁ : ℕ := Nat.find hi₁_ex
  obtain ⟨m, idx, h0, hlast, hinj, -, hstep⟩ :=
    exists_ballReach_simple_path p δ α m₁ i₁
      (Nat.find_spec hi₁_ex) (fun k hk ↦ Nat.find_min hi₁_ex hk)
  have hchain_bound : 2 * δ * (N : ℝ) ≤ 2 * δ * (m : ℝ) := by
    calc
      2 * δ * (N : ℝ) ≤ dist (p i₁) (p α) := hpi₁_α
      _ = dist (p (idx 0)) (p (idx (Fin.last m))) := by rw [h0, hlast]
      _ ≤ ∑ j : Fin m, dist (p (idx j.castSucc)) (p (idx j.succ)) :=
          dist_le_sum_consecutive m (p ∘ idx)
      _ ≤ ∑ _j : Fin m, (2 * δ) := Finset.sum_le_sum fun j _ ↦ hstep j
      _ = 2 * δ * (m : ℝ) := by simp [mul_comm]
  have hN_le_m : N ≤ m := Nat.cast_le.mp (le_of_mul_le_mul_left hchain_bound (by positivity))
  refine ⟨m + 1, idx, by omega, hinj, fun j ↦ ?_⟩
  exact hstep ⟨j.1, by omega⟩

/-- Indexed ball-chain lemma: if a finite union of closed Euclidean balls of radius $\delta > 0$
is connected and has diameter at least $2\delta(N + 1)$, then there exists an
injective sequence of $s \ge N + 1$ centers whose consecutive distances are at most $2\delta$. -/
theorem exists_chain_of_isConnected_iUnion_closedBall {D q N : ℕ}
    {p : Fin q → EuclideanSpace ℝ (Fin D)} {δ : ℝ} (hδ : 0 < δ)
    (hconn : IsConnected (⋃ i : Fin q, Metric.closedBall (p i) δ))
    (hdiam : 2 * δ * (N + 1 : ℝ) ≤ Metric.diam (⋃ i : Fin q, Metric.closedBall (p i) δ)) :
    ∃ (s : ℕ) (idx : Fin s → Fin q),
      N + 1 ≤ s ∧ Function.Injective idx ∧
      ∀ j : Fin (s - 1),
        dist (p (idx ⟨j.1, by omega⟩)) (p (idx ⟨j.1 + 1, by omega⟩)) ≤ 2 * δ :=
  exists_chain_of_isConnected_iUnion_closedBall_proper hδ hconn hdiam

/-- For a pairwise distinct finite family of points $p_1, \dots, p_q \in \mathbb{R}^D$ whose closed
$\delta$-balls have a connected union of diameter at least $2\delta(N + 1)$, there exists a
sequence of $s \ge N + 1$ pairwise distinct indices $i_1, \dots, i_s \in \{1, \dots, q\}$ with
$d(p_{i_j}, p_{i_{j+1}}) \le 2\delta$ for all $j = 1, \dots, s - 1$. -/
theorem lemma_ball_chain {D q N : ℕ}
    {p : Fin q → EuclideanSpace ℝ (Fin D)} (hp : Function.Injective p)
    {δ : ℝ} (hδ : 0 < δ)
    (hconn : IsConnected (⋃ i : Fin q, Metric.closedBall (p i) δ))
    (hdiam : 2 * δ * (N + 1 : ℝ) ≤ Metric.diam (⋃ i : Fin q, Metric.closedBall (p i) δ)) :
    ∃ (s : ℕ) (idx : Fin s → Fin q),
      N + 1 ≤ s ∧ Function.Injective idx ∧ Function.Injective (p ∘ idx) ∧
      ∀ j : Fin (s - 1),
        dist (p (idx ⟨j.1, by omega⟩)) (p (idx ⟨j.1 + 1, by omega⟩)) ≤ 2 * δ := by
  obtain ⟨s, idx, hs, hinj, hstep⟩ :=
    exists_chain_of_isConnected_iUnion_closedBall hδ hconn hdiam
  exact ⟨s, idx, hs, hinj, hp.comp hinj, hstep⟩

end BallChain

/-! ### 2. Projected Path-Length Infimum, Lemma 4.2, $N = 1$ Erratum, and Lemma 4.3 -/

section ProjectedPathInf

/-- Sum of consecutive projected distances $\sum_{j=1}^N d(p_L a_j, p_L a_{j+1})$ along an ordered
$(N + 1)$-tuple $a : \mathrm{Fin}(N + 1) \to \mathbb{R}^N$. -/
noncomputable def projPathSum {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ j : Fin N, dist (orthProj L (a j.castSucc)) (orthProj L (a j.succ))

/-- Definitional unfolding of `projPathSum`. -/
theorem projPathSum_def {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)) :
    projPathSum L a =
      ∑ j : Fin N, dist (orthProj L (a j.castSucc)) (orthProj L (a j.succ)) := by
  unfold projPathSum; rfl

/-- `projPathSum` is always nonnegative. -/
theorem projPathSum_nonneg {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)) :
    0 ≤ projPathSum L a := by
  rw [projPathSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Infimum of `projPathSum L a` over all nonzero linear subspaces $L \subseteq \mathbb{R}^N$ and
all injective $(N + 1)$-tuples in a finite set $A \subseteq \mathbb{R}^N$. This is the sharp
version of the paper's $\lambda(A)$, coinciding with `properSubspaceProjPathInf A` for $N \ge 2$
and remaining well-defined and strictly positive for $N = 1$. -/
noncomputable def nonzeroSubspaceProjPathInf {N : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin N))) : ℝ :=
  sInf {r : ℝ | ∃ (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)),
    L ≠ ⊥ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a}

/-- Definitional unfolding of `nonzeroSubspaceProjPathInf`. -/
theorem nonzeroSubspaceProjPathInf_def {N : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin N))) :
    nonzeroSubspaceProjPathInf A =
      sInf {r : ℝ | ∃ (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
        (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a} := by
  unfold nonzeroSubspaceProjPathInf; rfl

/-- The paper's verbatim infimum $\lambda(A)$ of `projPathSum L a` over all proper nonzero linear
subspaces $L \subseteq \mathbb{R}^N$ ($\dim L \neq 0, N$) and all injective $(N + 1)$-tuples in
$A$. -/
noncomputable def properSubspaceProjPathInf {N : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin N))) : ℝ :=
  sInf {r : ℝ | ∃ (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)),
    L ≠ ⊥ ∧ L ≠ ⊤ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a}

/-- Definitional unfolding of `properSubspaceProjPathInf`. -/
theorem properSubspaceProjPathInf_def {N : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin N))) :
    properSubspaceProjPathInf A =
      sInf {r : ℝ | ∃ (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
        (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧ L ≠ ⊤ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a} := by
  unfold properSubspaceProjPathInf; rfl

private lemma nonzeroSubspaceProjPathInf_le {N : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : L ≠ ⊥)
    {a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)} (hinj : Function.Injective a)
    (ha : ∀ j, a j ∈ A) :
    nonzeroSubspaceProjPathInf A ≤ projPathSum L a := by
  rw [nonzeroSubspaceProjPathInf_def]
  refine csInf_le ⟨0, ?_⟩ ⟨L, a, hL, hinj, ha, rfl⟩
  rintro r ⟨L', a', -, -, -, rfl⟩
  exact projPathSum_nonneg L' a'

private lemma projPathSum_le_top {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)) :
    projPathSum L a ≤ projPathSum ⊤ a := by
  rw [projPathSum_def, projPathSum_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [orthProj_top] using dist_orthProj_le L (a j.castSucc) (a j.succ)

/-- For $N \ge 2$, including $L = \top$ does not change the infimum:
`properSubspaceProjPathInf A = nonzeroSubspaceProjPathInf A`. -/
theorem properSubspaceProjPathInf_eq_nonzeroSubspaceProjPathInf {N : ℕ} (hN : 2 ≤ N)
    (A : Finset (EuclideanSpace ℝ (Fin N))) :
    properSubspaceProjPathInf A = nonzeroSubspaceProjPathInf A := by
  let E := EuclideanSpace ℝ (Fin N)
  let S₀ : Set ℝ := {r | ∃ (L : Submodule ℝ E) (a : Fin (N + 1) → E),
    L ≠ ⊥ ∧ L ≠ ⊤ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a}
  let S₁ : Set ℝ := {r | ∃ (L : Submodule ℝ E) (a : Fin (N + 1) → E),
    L ≠ ⊥ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a}
  rw [properSubspaceProjPathInf_def, nonzeroSubspaceProjPathInf_def]
  change sInf S₀ = sInf S₁
  have hsub : S₀ ⊆ S₁ := by
    rintro r ⟨L, a, hL0, -, hinj, ha, rfl⟩; exact ⟨L, a, hL0, hinj, ha, rfl⟩
  rcases S₁.eq_empty_or_nonempty with hS₁_emp | hS₁_ne
  · have hS₀_emp : S₀ = ∅ := Set.subset_empty_iff.mp (hS₁_emp ▸ hsub)
    rw [hS₀_emp, hS₁_emp]
  · let e₀ : E := EuclideanSpace.single ⟨0, by omega⟩ 1
    let e₁ : E := EuclideanSpace.single ⟨1, by omega⟩ 1
    let L₁ : Submodule ℝ E := Submodule.span ℝ {e₀}
    have hL₁_ne_bot : L₁ ≠ ⊥ := by
      intro hbot
      have hmem : e₀ ∈ L₁ := Submodule.subset_span (Set.mem_singleton e₀)
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 : (1 : ℝ) = 0 := by
        simpa [e₀] using congr_fun (congr_arg WithLp.ofLp hmem) ⟨0, by omega⟩
      exact one_ne_zero h0
    have hL₁_ne_top : L₁ ≠ ⊤ := by
      intro htop
      have hmem : e₁ ∈ L₁ := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have := congr_fun (congr_arg WithLp.ofLp hc) ⟨1, by omega⟩
      rw [WithLp.ofLp_smul] at this
      simp [e₀, e₁] at this
    have hS₀_ne : S₀.Nonempty := by
      obtain ⟨_, _, a, -, hinj, ha, rfl⟩ := hS₁_ne
      exact ⟨projPathSum L₁ a, L₁, a, hL₁_ne_bot, hL₁_ne_top, hinj, ha, rfl⟩
    have hS₀_bdd : BddBelow S₀ :=
      ⟨0, by rintro _ ⟨L, a, -, -, -, -, rfl⟩; exact projPathSum_nonneg L a⟩
    have hS₁_bdd : BddBelow S₁ :=
      ⟨0, by rintro _ ⟨L, a, -, -, -, rfl⟩; exact projPathSum_nonneg L a⟩
    refine le_antisymm ?_ (csInf_le_csInf hS₁_bdd hS₀_ne hsub)
    refine le_csInf hS₁_ne ?_
    rintro r ⟨L, a, hL0, hinj, ha, rfl⟩
    by_cases hLtop : L = ⊤
    · subst hLtop
      exact (csInf_le hS₀_bdd ⟨L₁, a, hL₁_ne_bot, hL₁_ne_top, hinj, ha, rfl⟩).trans
        (projPathSum_le_top L₁ a)
    · exact csInf_le hS₀_bdd ⟨L, a, hL0, hLtop, hinj, ha, rfl⟩

private lemma projPathSum_pos_of_inGeneralPosition {N : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hA : SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin N))))
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : L ≠ ⊥)
    {a : Fin (N + 1) → EuclideanSpace ℝ (Fin N)} (hinj : Function.Injective a)
    (ha : ∀ j, a j ∈ A) :
    0 < projPathSum L a := by
  classical
  by_contra hle
  have hzero : projPathSum L a = 0 := le_antisymm (not_lt.mp hle) (projPathSum_nonneg L a)
  rw [projPathSum_def] at hzero
  have hstep : ∀ j : Fin N, orthProj L (a j.castSucc) = orthProj L (a j.succ) := fun j ↦ by
    have hterm : dist (orthProj L (a j.castSucc)) (orthProj L (a j.succ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ dist_nonneg)).mp hzero j (Finset.mem_univ j)
    exact dist_eq_zero.mp hterm
  have hconst : ∀ k : ℕ, (hk : k < N + 1) →
      orthProj L (a ⟨k, hk⟩) = orthProj L (a ⟨0, Nat.succ_pos N⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hjk := hstep ⟨k, by omega⟩
        exact hjk.symm.trans hprev
  let y := orthProj L (a ⟨0, Nat.succ_pos N⟩)
  let B : Finset (EuclideanSpace ℝ (Fin N)) := Finset.univ.image a
  have hB_sub : B ⊆ A.filter (fun x ↦ orthProj L x = y) := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨ha k, hconst k.1 k.2⟩
  have hB_card : B.card = N + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle_N := (Finset.card_le_card hB_sub).trans (card_filter_finset_orthProj_eq_le hA hL y)
  omega

private lemma exists_pos_le_projPathSum_grassmannian {N ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓ_le : ℓ ≤ N)
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hA : SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin N))))
    (a : Fin (N + 1) ↪ A) :
    ∃ m > 0, ∀ V : TauCeti.finiteGrassmannian ℝ ℓ N,
      m ≤ projPathSum V.toEuclidean (fun j ↦ (a j).1) := by
  have : CompactSpace (TauCeti.finiteGrassmannian ℝ ℓ N) :=
    TauCeti.finiteGrassmannian.withGapHomeomorph.compactSpace
  have hne : (Set.univ : Set (TauCeti.finiteGrassmannian ℝ ℓ N)).Nonempty := by
    obtain ⟨V⟩ := (TauCeti.finiteGrassmannian.nonempty_iff_le (𝕜 := ℝ) (r := ℓ) (N := N)).mpr hℓ_le
    exact ⟨V, trivial⟩
  let Φ : TauCeti.finiteGrassmannian ℝ ℓ N → ℝ :=
    fun V ↦ projPathSum V.toEuclidean (fun j ↦ (a j).1)
  have hΦ_cont : Continuous Φ := by
    have heq : Φ = fun V ↦ ∑ j : Fin N,
        dist (V.toEuclidean.starProjection (a j.castSucc).1)
          (V.toEuclidean.starProjection (a j.succ).1) := by
      ext V; exact projPathSum_def V.toEuclidean (fun j ↦ (a j).1)
    rw [heq]
    have hproj := TauCeti.finiteGrassmannian.continuous_starProjection_toEuclidean
      (𝕜 := ℝ) (r := ℓ) (N := N)
    have hterm : ∀ j : Fin N, Continuous fun V : TauCeti.finiteGrassmannian ℝ ℓ N ↦
        dist (V.toEuclidean.starProjection (a j.castSucc).1)
          (V.toEuclidean.starProjection (a j.succ).1) := fun j ↦ by
      have h1 : Continuous fun V : TauCeti.finiteGrassmannian ℝ ℓ N ↦
          V.toEuclidean.starProjection (a j.castSucc).1 :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (a j.castSucc).1).continuous.comp
          hproj
      have h2 : Continuous fun V : TauCeti.finiteGrassmannian ℝ ℓ N ↦
          V.toEuclidean.starProjection (a j.succ).1 :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (a j.succ).1).continuous.comp
          hproj
      exact h1.dist h2
    fun_prop
  obtain ⟨V₀, -, hmin⟩ := isCompact_univ.exists_isMinOn hne hΦ_cont.continuousOn
  have hV₀_ne : V₀.toEuclidean ≠ ⊥ := fun hbot ↦ by
    have hfin := V₀.finrank_toEuclidean
    rw [hbot, finrank_bot] at hfin
    omega
  have hpos : 0 < Φ V₀ := projPathSum_pos_of_inGeneralPosition hA hV₀_ne
    (Subtype.val_injective.comp a.injective) (fun j ↦ (a j).2)
  exact ⟨Φ V₀, hpos, fun V ↦ isMinOn_iff.mp hmin V trivial⟩

/-- For every $N \ge 1$ and every finite set $A \subseteq \mathbb{R}^N$ in general position with
$|A| \ge N + 1$, the infimum `nonzeroSubspaceProjPathInf A` over all nonzero linear subspaces is
strictly positive. -/
theorem nonzeroSubspaceProjPathInf_pos {N : ℕ} (hN : 1 ≤ N)
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hA : SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin N))))
    (hcard : N + 1 ≤ A.card) :
    0 < nonzeroSubspaceProjPathInf A := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hEmb_ne : Nonempty (Fin (N + 1) ↪ A) := by
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hcard
    let eB : Fin (N + 1) ≃ B := (B.equivFinOfCardEq hBcard).symm
    exact ⟨⟨fun j ↦ ⟨(eB j).1, hBA (eB j).2⟩,
      fun _ _ h ↦ eB.injective (Subtype.ext (Subtype.mk.inj h))⟩⟩
  let I := (Fin (N + 1) ↪ A) × Fin N
  have hI_ne : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨a₀⟩ := hEmb_ne
    exact ⟨(a₀, ⟨0, hN⟩), Finset.mem_univ _⟩
  have hex : ∀ p : I, ∃ m > 0, ∀ V : TauCeti.finiteGrassmannian ℝ (p.2.1 + 1) N,
      m ≤ projPathSum V.toEuclidean (fun j ↦ (p.1 j).1) :=
    fun p ↦ exists_pos_le_projPathSum_grassmannian (by omega) (by omega) hA p.1
  choose m hm_pos hm_le using hex
  let m₀ : ℝ := (Finset.univ : Finset I).inf' hI_ne m
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hI_ne).mpr fun p _ ↦ hm_pos p
  have htop_ne : (⊤ : Submodule ℝ E) ≠ ⊥ := by
    intro hEq
    have hmem : EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) ∈ (⊤ : Submodule ℝ E) := trivial
    rw [hEq, Submodule.mem_bot] at hmem
    have h1 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_arg WithLp.ofLp hmem) ⟨0, hN⟩
    exact one_ne_zero h1
  rw [nonzeroSubspaceProjPathInf_def]
  have hS_ne : {r : ℝ | ∃ (L : Submodule ℝ E) (a : Fin (N + 1) → E),
      L ≠ ⊥ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a}.Nonempty := by
    obtain ⟨a₀⟩ := hEmb_ne
    exact ⟨projPathSum ⊤ (fun j ↦ (a₀ j).1), ⊤, fun j ↦ (a₀ j).1, htop_ne,
      Subtype.val_injective.comp a₀.injective, fun j ↦ (a₀ j).2, rfl⟩
  refine hm₀_pos.trans_le (le_csInf hS_ne ?_)
  rintro r ⟨L, a, hL0, hinj, ha, rfl⟩
  let ℓ : ℕ := Module.finrank ℝ L
  have hℓ_pos : 1 ≤ ℓ := by
    have hne : ℓ ≠ 0 := fun h0 ↦ hL0 (Submodule.finrank_eq_zero.mp h0)
    omega
  have hℓ_le : ℓ ≤ N := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le L
  let aEmb : Fin (N + 1) ↪ A :=
    ⟨fun j ↦ ⟨a j, ha j⟩, fun _ _ h ↦ hinj (Subtype.mk.inj h)⟩
  let k : Fin N := ⟨ℓ - 1, by omega⟩
  have hk_eq : k.1 + 1 = ℓ := by dsimp [k]; omega
  let e : E ≃ₗ[ℝ] (Fin N → ℝ) := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  let V : TauCeti.finiteGrassmannian ℝ (k.1 + 1) N :=
    ⟨L.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hk_eq]⟩
  have hV_eq : V.toEuclidean = L := by
    ext x
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean]
    simp only [V, e, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      have : y = x := WithLp.ofLp_injective 2 hyx
      exact this ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hm₀_le_m : m₀ ≤ m (aEmb, k) := Finset.inf'_le m (Finset.mem_univ (aEmb, k))
  have hm_le_V := hm_le (aEmb, k) V
  rw [hV_eq] at hm_le_V
  exact hm₀_le_m.trans hm_le_V

/-- For every $N \ge 2$ and every finite set $A \subseteq \mathbb{R}^N$ in general position with
$|A| \ge N + 1$, the proper-subspace infimum `properSubspaceProjPathInf A` is strictly positive. -/
theorem properSubspaceProjPathInf_pos {N : ℕ} (hN : 2 ≤ N)
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hA : SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin N))))
    (hcard : N + 1 ≤ A.card) :
    0 < properSubspaceProjPathInf A := by
  rw [properSubspaceProjPathInf_eq_nonzeroSubspaceProjPathInf hN A]
  exact nonzeroSubspaceProjPathInf_pos (by omega) hA hcard

/-- Explicit $N = 1$ counterexample for the proper-subspace restriction in
`properSubspaceProjPathInf`: for $A = \{0, 1, 2, 3, 4\} \subset \mathbb{R}^1$, $A$ is in general
position with $|A| \ge 2$, yet there are no proper nonzero subspaces $L \subset \mathbb{R}^1$
($L \neq \perp$ and $L \neq \top$), so `properSubspaceProjPathInf A = 0` under real `sInf`, while
under the extended-real convention $\inf \emptyset = +\infty$ taking $\delta = 1$ and $L = \top$
yields a connected projection of diameter at least $6 \ge 2\delta(N + 1) = 4$. -/
theorem erratum_lemma_4_2_and_4_3_dim_one :
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
    let A : Finset (EuclideanSpace ℝ (Fin 1)) := {pt 0, pt 1, pt 2, pt 3, pt 4}
    SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 1))) ∧
    1 + 1 ≤ A.card ∧
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin 1)) | L ≠ ⊥ ∧ L ≠ ⊤} = ∅ ∧
    properSubspaceProjPathInf A = 0 ∧
    IsConnected (orthProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) ''
      (⋃ a ∈ A, Metric.closedBall a 1)) ∧
    2 * (1 : ℝ) * (1 + 1 : ℝ) ≤
      Metric.diam (orthProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) ''
        (⋃ a ∈ A, Metric.closedBall a 1)) := by
  classical
  dsimp only
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
  let A : Finset (EuclideanSpace ℝ (Fin 1)) := {pt 0, pt 1, pt 2, pt 3, pt 4}
  have hpt_inj : Function.Injective pt := fun s t h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simpa [pt] using this
  have hpt_dist : ∀ s t : ℝ, dist (pt s) (pt t) = |s - t| := fun s t ↦ by
    have hsub : pt s - pt t = pt (s - t) := by
      ext i; fin_cases i; simp [pt]
    rw [dist_eq_norm, hsub, EuclideanSpace.norm_eq]
    simp [pt, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hA_gp : SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [setInGeneralPosition_coe_finset_iff]
    intro B _ hBcard
    rcases Nat.le_succ_iff.mp (show B.card ≤ 2 by omega) with hle1 | hcard2
    · have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hle1)
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨x, y, hxy, hB_eq⟩ := Finset.card_eq_two.mp hcard2
      let ix : B := ⟨x, hB_eq ▸ Finset.mem_insert_self x {y}⟩
      let iy : B := ⟨y, hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ix, Fintype.linearIndependent_iff]
      intro g hg z
      have huniq : ∀ w : {z : B // z ≠ ix}, w = ⟨iy, fun h ↦ hxy (Subtype.mk.inj h).symm⟩ := by
        rintro ⟨⟨w, hwB⟩, hwne⟩
        have hwxy : w = x ∨ w = y := by
          rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hwB; exact hwB
        rcases hwxy with rfl | rfl
        · exact False.elim (hwne rfl)
        · rfl
      have hsum : (∑ w : {z : B // z ≠ ix},
            g w • ((w.1 : EuclideanSpace ℝ (Fin 1)) -ᵥ (ix : EuclideanSpace ℝ (Fin 1)))) =
          g ⟨iy, fun h ↦ hxy (Subtype.mk.inj h).symm⟩ •
            ((iy : EuclideanSpace ℝ (Fin 1)) -ᵥ (ix : EuclideanSpace ℝ (Fin 1))) := by
        rw [Finset.sum_eq_single ⟨iy, fun h ↦ hxy (Subtype.mk.inj h).symm⟩]
        · intro w _ hne; exact False.elim (hne (huniq w))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hsub_ne : (iy : EuclideanSpace ℝ (Fin 1)) -ᵥ (ix : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
        rw [vsub_eq_sub, sub_ne_zero]; exact hxy.symm
      rw [hsum, smul_eq_zero] at hg
      rw [huniq z]
      exact hg.resolve_right hsub_ne
  have hA_card : 1 + 1 ≤ A.card := by
    have h01 : pt 0 ≠ pt 1 := fun h ↦ zero_ne_one (hpt_inj h)
    have hsub : ({pt 0, pt 1} : Finset _) ⊆ A := by
      intro z hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have h2 : ({pt 0, pt 1} : Finset _).card = 2 := Finset.card_pair h01
    have hle := Finset.card_le_card hsub
    omega
  have hempty : {L : Submodule ℝ (EuclideanSpace ℝ (Fin 1)) | L ≠ ⊥ ∧ L ≠ ⊤} = ∅ := by
    ext L
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and_or, not_not]
    have hle : Module.finrank ℝ L ≤ 1 := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le L
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
    · exact Or.inr (Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace_fin] using h1))
  have hinf_zero : properSubspaceProjPathInf A = 0 := by
    rw [properSubspaceProjPathInf_def]
    have hS : {r : ℝ | ∃ (L : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))
        (a : Fin 2 → EuclideanSpace ℝ (Fin 1)),
        L ≠ ⊥ ∧ L ≠ ⊤ ∧ Function.Injective a ∧ (∀ j, a j ∈ A) ∧ r = projPathSum L a} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨L, -, h0, h1, -, -, -⟩
      have : L ∈ {L : Submodule ℝ (EuclideanSpace ℝ (Fin 1)) | L ≠ ⊥ ∧ L ≠ ⊤} := ⟨h0, h1⟩
      rw [hempty] at this
      exact this
    rw [hS, Real.sInf_empty]
  have hU_eq : orthProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) ''
      (⋃ a ∈ A, Metric.closedBall a 1) =
      Metric.closedBall (pt 0) 1 ∪ Metric.closedBall (pt 1) 1 ∪
        Metric.closedBall (pt 2) 1 ∪ Metric.closedBall (pt 3) 1 ∪
          Metric.closedBall (pt 4) 1 := by
    rw [orthProj_top, ContinuousLinearMap.coe_id', image_id]
    ext z
    simp [A, or_assoc]
  have hball_conn : ∀ t : ℝ, IsConnected (Metric.closedBall (pt t) 1) :=
    fun t ↦ (convex_closedBall (pt t) 1).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)
  have hconn_union : ∀ {S T : Set (EuclideanSpace ℝ (Fin 1))},
      IsConnected S → IsConnected T → (S ∩ T).Nonempty → IsConnected (S ∪ T) := by
    intro S T hS hT ⟨w, hwS, hwT⟩
    exact ⟨hS.nonempty.mono subset_union_left, hS.isPreconnected.union w hwS hwT hT.isPreconnected⟩
  have hU_conn : IsConnected (orthProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) ''
      (⋃ a ∈ A, Metric.closedBall a 1)) := by
    rw [hU_eq]
    have c01 : IsConnected (Metric.closedBall (pt 0) 1 ∪ Metric.closedBall (pt 1) 1) :=
      hconn_union (hball_conn 0) (hball_conn 1)
        ⟨pt 0, Metric.mem_closedBall_self zero_le_one,
          by rw [Metric.mem_closedBall, hpt_dist]; norm_num⟩
    have c012 : IsConnected (Metric.closedBall (pt 0) 1 ∪ Metric.closedBall (pt 1) 1 ∪
        Metric.closedBall (pt 2) 1) :=
      hconn_union c01 (hball_conn 2)
        ⟨pt 1, Or.inr (Metric.mem_closedBall_self zero_le_one),
          by rw [Metric.mem_closedBall, hpt_dist]; norm_num⟩
    have c0123 : IsConnected (Metric.closedBall (pt 0) 1 ∪ Metric.closedBall (pt 1) 1 ∪
        Metric.closedBall (pt 2) 1 ∪ Metric.closedBall (pt 3) 1) :=
      hconn_union c012 (hball_conn 3)
        ⟨pt 2, Or.inr (Metric.mem_closedBall_self zero_le_one),
          by rw [Metric.mem_closedBall, hpt_dist]; norm_num⟩
    exact hconn_union c0123 (hball_conn 4)
      ⟨pt 3, Or.inr (Metric.mem_closedBall_self zero_le_one),
        by rw [Metric.mem_closedBall, hpt_dist]; norm_num⟩
  have hU_diam : 2 * (1 : ℝ) * (1 + 1 : ℝ) ≤
      Metric.diam (orthProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) ''
        (⋃ a ∈ A, Metric.closedBall a 1)) := by
    rw [hU_eq]
    have hbdd : Bornology.IsBounded (Metric.closedBall (pt 0) 1 ∪ Metric.closedBall (pt 1) 1 ∪
        Metric.closedBall (pt 2) 1 ∪ Metric.closedBall (pt 3) 1 ∪
          Metric.closedBall (pt 4) 1) :=
      ((((Metric.isBounded_closedBall.union Metric.isBounded_closedBall).union
        Metric.isBounded_closedBall).union Metric.isBounded_closedBall).union
          Metric.isBounded_closedBall)
    have hm1 : pt (-1) ∈ Metric.closedBall (pt 0) 1 ∪ Metric.closedBall (pt 1) 1 ∪
        Metric.closedBall (pt 2) 1 ∪ Metric.closedBall (pt 3) 1 ∪
          Metric.closedBall (pt 4) 1 := by
      left; left; left; left; rw [Metric.mem_closedBall, hpt_dist]; norm_num
    have h5 : pt 5 ∈ Metric.closedBall (pt 0) 1 ∪ Metric.closedBall (pt 1) 1 ∪
        Metric.closedBall (pt 2) 1 ∪ Metric.closedBall (pt 3) 1 ∪
          Metric.closedBall (pt 4) 1 := by
      right; rw [Metric.mem_closedBall, hpt_dist]; norm_num
    have hle := Metric.dist_le_diam_of_mem hbdd hm1 h5
    rw [hpt_dist] at hle
    norm_num at hle ⊢
    linarith
  exact ⟨hA_gp, hA_card, hempty, hinf_zero, hU_conn, hU_diam⟩

/-- For $N \ge 1$, a finite set $A \subseteq \mathbb{R}^N$ with $|A| \ge N + 1$, and
$0 < \delta < \text{nonzeroSubspaceProjPathInf}\,A / (2(|A| - 1))$ (nonempty whenever $A$ is in
general position by `nonzeroSubspaceProjPathInf_pos`), every connected subset $Z$ of
$p_L(\bigcup_{a \in A} B(a, \delta))$ has diameter strictly less than $2\delta(N + 1)$. -/
theorem diam_connectedComponent_orthProj_iUnion_closedBall_lt {N : ℕ} (hN : 1 ≤ N)
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hcard : N + 1 ≤ A.card)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < nonzeroSubspaceProjPathInf A / (2 * (A.card - 1 : ℝ)))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {Z : Set (EuclideanSpace ℝ (Fin N))}
    (hZ : Z ⊆ orthProj L '' (⋃ a ∈ A, Metric.closedBall a δ))
    (hZ_conn : IsConnected Z) :
    Metric.diam Z < 2 * δ * (N + 1 : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  by_cases hL : L = ⊥
  · subst hL
    have hss : Z.Subsingleton := fun x hx y hy ↦ by
      obtain ⟨_, -, rfl⟩ := hZ hx
      obtain ⟨_, -, rfl⟩ := hZ hy
      simp
    rw [Metric.diam_subsingleton hss]
    positivity
  · by_contra hge
    have hdiam_Z : 2 * δ * (N + 1 : ℝ) ≤ Metric.diam Z := not_lt.mp hge
    let AZ : Finset E := A.filter fun a ↦ (Z ∩ Metric.closedBall (orthProj L a) δ).Nonempty
    let W : Set E := ⋃ a ∈ AZ, Metric.closedBall (orthProj L a) δ
    have hZW : Z ⊆ W := by
      intro z hz
      obtain ⟨x, hxU, rfl⟩ := hZ hz
      obtain ⟨a, haA, hxa⟩ := mem_iUnion₂.mp hxU
      have hza : orthProj L x ∈ Metric.closedBall (orthProj L a) δ := by
        rw [Metric.mem_closedBall]
        exact (dist_orthProj_le L x a).trans (Metric.mem_closedBall.mp hxa)
      exact mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, ⟨orthProj L x, hz, hza⟩⟩, hza⟩
    have hAZ_ne : AZ.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hZ_conn.nonempty
      obtain ⟨a, haAZ, -⟩ := mem_iUnion₂.mp (hZW hz₀)
      exact ⟨a, haAZ⟩
    have hW_conn : IsConnected W := by
      obtain ⟨z₀, hz₀⟩ := hZ_conn.nonempty
      have hW_eq : W = ⋃ a : AZ, (Z ∪ Metric.closedBall (orthProj L a.1) δ) := by
        ext z
        simp only [W, mem_iUnion, mem_union, Subtype.exists]
        refine ⟨fun ⟨a, ha, hza⟩ ↦ ⟨a, ha, Or.inr hza⟩, ?_⟩
        rintro ⟨a, ha, hzZ | hza⟩
        · exact mem_iUnion₂.mp (hZW hzZ)
        · exact ⟨a, ha, hza⟩
      rw [hW_eq]
      obtain ⟨a₀, ha₀⟩ := hAZ_ne
      refine ⟨⟨z₀, mem_iUnion.mpr ⟨⟨a₀, ha₀⟩, Or.inl hz₀⟩⟩, ?_⟩
      rw [← sUnion_range]
      refine isPreconnected_sUnion z₀
        (Set.range fun a : AZ ↦ Z ∪ Metric.closedBall (orthProj L a.1) δ) ?_ ?_
      · rintro _ ⟨a, rfl⟩; exact Or.inl hz₀
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hwZ, hwB⟩ := (Finset.mem_filter.mp a.2).2
        exact hZ_conn.isPreconnected.union w hwZ hwB
          ((convex_closedBall (orthProj L a.1) δ).isPreconnected)
    have hW_bdd : Bornology.IsBounded W :=
      (AZ.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _).isBounded
    have hdiam_W : 2 * δ * (N + 1 : ℝ) ≤ Metric.diam W :=
      hdiam_Z.trans (Metric.diam_mono hZW hW_bdd)
    let e : Fin AZ.card ≃ AZ := AZ.equivFin.symm
    let p : Fin AZ.card → E := fun i ↦ orthProj L (e i).1
    have hW_fin : (⋃ i : Fin AZ.card, Metric.closedBall (p i) δ) = W := by
      ext z
      simp only [W, p, mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).1, (e i).2, hi⟩, fun ⟨a, ha, hza⟩ ↦ ?_⟩
      refine ⟨e.symm ⟨a, ha⟩, ?_⟩
      simpa using hza
    rw [← hW_fin] at hW_conn hdiam_W
    obtain ⟨s, idx, hN_le_s, hidx_inj, hstep⟩ :=
      exists_chain_of_isConnected_iUnion_closedBall hδ hW_conn hdiam_W
    let aTuple : Fin (N + 1) → E := fun j ↦ (e (idx ⟨j.1, by omega⟩)).1
    have haTuple_inj : Function.Injective aTuple := fun j₁ j₂ heq ↦ by
      have h1 := hidx_inj (e.injective (Subtype.ext heq))
      exact Fin.ext (Fin.mk.inj h1)
    have haTuple_mem : ∀ j, aTuple j ∈ A :=
      fun j ↦ (Finset.mem_filter.mp (e (idx ⟨j.1, by omega⟩)).2).1
    have hlam_le : nonzeroSubspaceProjPathInf A ≤ projPathSum L aTuple :=
      nonzeroSubspaceProjPathInf_le hL haTuple_inj haTuple_mem
    have hsum_le : projPathSum L aTuple ≤ 2 * δ * (N : ℝ) := by
      rw [projPathSum_def]
      calc
        ∑ j : Fin N, dist (orthProj L (aTuple j.castSucc)) (orthProj L (aTuple j.succ))
            ≤ ∑ _j : Fin N, (2 * δ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simpa [aTuple, p] using hstep ⟨j.1, by omega⟩
        _ = 2 * δ * (N : ℝ) := by simp [mul_comm]
    have hA_sub_pos : (0 : ℝ) < 2 * (A.card - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 2 ≤ A.card by omega)
      linarith
    have hN_le_A : (N : ℝ) ≤ (A.card - 1 : ℝ) := by
      have : (N + 1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      linarith
    have hlt_lam : 2 * δ * (A.card - 1 : ℝ) < nonzeroSubspaceProjPathInf A := by
      have hmul := (lt_div_iff₀ hA_sub_pos).mp hδ_lt
      linarith
    have h2δN_le : 2 * δ * (N : ℝ) ≤ 2 * δ * (A.card - 1 : ℝ) :=
      mul_le_mul_of_nonneg_left hN_le_A (by positivity)
    linarith

/-- For $N \ge 1$, $|A| \ge N + 1$, and $0 < \delta < \text{nonzeroSubspaceProjPathInf}\,A /
(2(|A| - 1))$, every connected component of $p_L(\bigcup_{a \in A} B(a, \delta))$ has diameter
strictly less than $2\delta(N + 1)$. -/
theorem diam_connectedComponentIn_orthProj_iUnion_closedBall_lt {N : ℕ} (hN : 1 ≤ N)
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hcard : N + 1 ≤ A.card)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < nonzeroSubspaceProjPathInf A / (2 * (A.card - 1 : ℝ)))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ orthProj L '' (⋃ a ∈ A, Metric.closedBall a δ)) :
    Metric.diam (connectedComponentIn (orthProj L '' (⋃ a ∈ A, Metric.closedBall a δ)) y) <
      2 * δ * (N + 1 : ℝ) :=
  diam_connectedComponent_orthProj_iUnion_closedBall_lt hN hcard hδ hδ_lt L
    (connectedComponentIn_subset _ _)
    ⟨⟨y, mem_connectedComponentIn hy⟩, isPreconnected_connectedComponentIn⟩

/-- For $N \ge 2$, $|A| \ge N + 1$, and $0 < \delta < \text{properSubspaceProjPathInf}\,A /
(2(|A| - 1))$, every connected component of $p_L(\bigcup_{a \in A} B(a, \delta))$ has diameter
strictly less than $2\delta(N + 1)$. -/
theorem diam_connectedComponentIn_orthProj_iUnion_closedBall_lt_of_two_le {N : ℕ} (hN : 2 ≤ N)
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hcard : N + 1 ≤ A.card)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < properSubspaceProjPathInf A / (2 * (A.card - 1 : ℝ)))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ orthProj L '' (⋃ a ∈ A, Metric.closedBall a δ)) :
    Metric.diam (connectedComponentIn (orthProj L '' (⋃ a ∈ A, Metric.closedBall a δ)) y) <
      2 * δ * (N + 1 : ℝ) := by
  rw [properSubspaceProjPathInf_eq_nonzeroSubspaceProjPathInf hN A] at hδ_lt
  exact diam_connectedComponentIn_orthProj_iUnion_closedBall_lt (by omega) hcard hδ hδ_lt L hy

end ProjectedPathInf

/-! ### 3. Zero-Dimensional Projections for a Typical Cantor Set (Statement 1.6) -/

section StatementZeroDim

/-- The $k$-th open dense layer $\mathcal{Z}_k \subseteq \mathcal{C}(\mathbb{R}^N)$: Cantor sets
covered by finitely many pairwise disjoint closed balls whose interiors each meet $X$, whose
diameters are $< 1 / (k + 1)$, and whose orthogonal projections onto every linear subspace $L$
have all connected subsets of diameter $< 1 / (k + 1)$. -/
def zeroDimLayer (N k : ℕ) : Set (CantorSubsets N) :=
  {X | ∃ (s : ℕ) (c : Fin s → EuclideanSpace ℝ (Fin N)) (r : Fin s → ℝ),
    (∀ i, 0 < r i) ∧
    Pairwise (fun i j ↦ Disjoint (Metric.closedBall (c i) (r i))
      (Metric.closedBall (c j) (r j))) ∧
    (X.1 : Set (EuclideanSpace ℝ (Fin N))) ⊆ ⋃ i, Metric.ball (c i) (r i) ∧
    (∀ i, ((X.1 : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball (c i) (r i)).Nonempty) ∧
    (∀ i, Metric.diam (Metric.closedBall (c i) (r i)) < 1 / (k + 1 : ℝ)) ∧
    (∀ (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (C : Set (EuclideanSpace ℝ (Fin N))),
      C ⊆ orthProj L '' (⋃ i, Metric.closedBall (c i) (r i)) →
        IsConnected C → Metric.diam C < 1 / (k + 1 : ℝ))}

/-- Definitional unfolding of `zeroDimLayer`. -/
theorem zeroDimLayer_def (N k : ℕ) :
    zeroDimLayer N k =
      {X | ∃ (s : ℕ) (c : Fin s → EuclideanSpace ℝ (Fin N)) (r : Fin s → ℝ),
        (∀ i, 0 < r i) ∧
        Pairwise (fun i j ↦ Disjoint (Metric.closedBall (c i) (r i))
          (Metric.closedBall (c j) (r j))) ∧
        (X.1 : Set (EuclideanSpace ℝ (Fin N))) ⊆ ⋃ i, Metric.ball (c i) (r i) ∧
        (∀ i, ((X.1 : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball (c i) (r i)).Nonempty) ∧
        (∀ i, Metric.diam (Metric.closedBall (c i) (r i)) < 1 / (k + 1 : ℝ)) ∧
        (∀ (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (C : Set (EuclideanSpace ℝ (Fin N))),
          C ⊆ orthProj L '' (⋃ i, Metric.closedBall (c i) (r i)) →
            IsConnected C → Metric.diam C < 1 / (k + 1 : ℝ))} := by
  unfold zeroDimLayer; rfl

/-- Membership characterization for `zeroDimLayer N k`. -/
@[simp, grind =]
theorem mem_zeroDimLayer_iff {N k : ℕ} {X : CantorSubsets N} :
    X ∈ zeroDimLayer N k ↔
      ∃ (s : ℕ) (c : Fin s → EuclideanSpace ℝ (Fin N)) (r : Fin s → ℝ),
        (∀ i, 0 < r i) ∧
        Pairwise (fun i j ↦ Disjoint (Metric.closedBall (c i) (r i))
          (Metric.closedBall (c j) (r j))) ∧
        (X.1 : Set (EuclideanSpace ℝ (Fin N))) ⊆ ⋃ i, Metric.ball (c i) (r i) ∧
        (∀ i, ((X.1 : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball (c i) (r i)).Nonempty) ∧
        (∀ i, Metric.diam (Metric.closedBall (c i) (r i)) < 1 / (k + 1 : ℝ)) ∧
        (∀ (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (C : Set (EuclideanSpace ℝ (Fin N))),
          C ⊆ orthProj L '' (⋃ i, Metric.closedBall (c i) (r i)) →
            IsConnected C → Metric.diam C < 1 / (k + 1 : ℝ)) := by
  rw [zeroDimLayer_def]; rfl

/-- The dense $G_\delta$ set $\mathcal{Z} = \bigcap_{k=0}^\infty \mathcal{Z}_k \subseteq
\mathcal{C}(\mathbb{R}^N)$ of Cantor sets whose projections onto all linear subspaces are
zero-dimensional. -/
def zeroDimProjSet (N : ℕ) : Set (CantorSubsets N) :=
  ⋂ k : ℕ, zeroDimLayer N k

/-- Definitional unfolding of `zeroDimProjSet`. -/
theorem zeroDimProjSet_def (N : ℕ) :
    zeroDimProjSet N = ⋂ k : ℕ, zeroDimLayer N k := by
  unfold zeroDimProjSet; rfl

/-- Membership characterization for `zeroDimProjSet N`. -/
@[simp, grind =]
theorem mem_zeroDimProjSet_iff {N : ℕ} {X : CantorSubsets N} :
    X ∈ zeroDimProjSet N ↔ ∀ k : ℕ, X ∈ zeroDimLayer N k := by
  rw [zeroDimProjSet_def, mem_iInter]

/-- Each layer `zeroDimLayer N k` is open in `CantorSubsets N`. -/
theorem isOpen_zeroDimLayer (N k : ℕ) : IsOpen (zeroDimLayer N k) := by
  rw [Metric.isOpen_iff]
  intro X hX
  obtain ⟨s, c, r, hr, hdisj, hsub, hne, hdiam, hconn⟩ := mem_zeroDimLayer_iff.mp hX
  let E := EuclideanSpace ℝ (Fin N)
  let U : Set E := ⋃ i : Fin s, Metric.ball (c i) (r i)
  have hU_open : IsOpen U := isOpen_iUnion fun i ↦ Metric.isOpen_ball
  obtain ⟨δ₁, hδ₁_pos, hthick⟩ := X.1.isCompact.exists_thickening_subset_open hU_open hsub
  have hs_ne : Nonempty (Fin s) := by
    obtain ⟨x₀, hx₀⟩ := X.1.nonempty
    obtain ⟨i₀, -⟩ := mem_iUnion.mp (hsub hx₀)
    exact ⟨i₀⟩
  choose x hxX hxb using hne
  let δ₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin s ↦ r i - dist (x i) (c i)
  have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    sub_pos.mpr (Metric.mem_ball.mp (hxb i))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  refine ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
  have hdist : Metric.hausdorffDist (Y.1 : Set E) (X.1 : Set E) < δ := by
    simpa [Metric.mem_ball, Subtype.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq] using hY
  have hfin : Metric.hausdorffEDist (Y.1 : Set E) (X.1 : Set E) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded Y.1.nonempty X.1.nonempty
      Y.1.isCompact.isBounded X.1.isCompact.isBounded
  refine mem_zeroDimLayer_iff.mpr ⟨s, c, r, hr, hdisj, ?_, ?_, hdiam, hconn⟩
  · intro y hyY
    obtain ⟨x', hx'X, hyx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyY hdist hfin
    exact hthick (Metric.mem_thickening_iff.mpr ⟨x', hx'X, hyx'.trans_le (min_le_left δ₁ δ₂)⟩)
  · intro i
    obtain ⟨y, hyY, hyxi⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' (hxX i) hdist hfin
    have hδ_le : δ ≤ r i - dist (x i) (c i) :=
      (min_le_right δ₁ δ₂).trans (Finset.inf'_le (fun j : Fin s ↦ r j - dist (x j) (c j))
        (Finset.mem_univ i))
    have hyc : dist y (c i) < r i := by
      have htri := dist_triangle y (x i) (c i)
      linarith
    exact ⟨y, hyY, Metric.mem_ball.mpr hyc⟩

/-- For $N \ge 1$, each layer `zeroDimLayer N k` is dense in `CantorSubsets N`. -/
theorem dense_zeroDimLayer {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : Dense (zeroDimLayer N k) := by
  classical
  rw [Metric.dense_iff]
  intro K ε hε
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨A, hA_ne, hcard, hA_gp, hKA⟩ :=
    exists_finset_inGeneralPosition_hausdorffDist_lt hN (half_pos hε) K.1
  let lam : ℝ := nonzeroSubspaceProjPathInf A
  have hlam_pos : 0 < lam := nonzeroSubspaceProjPathInf_pos hN hA_gp hcard
  let P : Finset (E × E) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
  have hP_ne : P.Nonempty := by
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact ⟨(a₁, a₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, hne⟩⟩
  let m : ℝ := P.inf' hP_ne fun p ↦ dist p.1 p.2
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hP_ne).mpr fun p hp ↦
    dist_pos.mpr (Finset.mem_filter.mp hp).2
  have hA_sub_pos : (0 : ℝ) < 2 * (A.card - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 2 ≤ A.card by omega)
    linarith
  let b₁ : ℝ := min (m / 2) (lam / (2 * (A.card - 1 : ℝ)))
  let b₂ : ℝ := min (ε / 2) (1 / (2 * (k + 1 : ℝ) * (N + 1 : ℝ)))
  let δ : ℝ := min b₁ b₂ / 2
  have hb₁_pos : 0 < b₁ := lt_min (by positivity) (div_pos hlam_pos hA_sub_pos)
  have hb₂_pos : 0 < b₂ := lt_min (half_pos hε) (by positivity)
  have hδ_pos : 0 < δ := half_pos (lt_min hb₁_pos hb₂_pos)
  have hδ_lt_m : δ < m / 2 :=
    (half_lt_self (lt_min hb₁_pos hb₂_pos)).trans_le ((min_le_left b₁ b₂).trans (min_le_left _ _))
  have hδ_lt_lam : δ < lam / (2 * (A.card - 1 : ℝ)) :=
    (half_lt_self (lt_min hb₁_pos hb₂_pos)).trans_le ((min_le_left b₁ b₂).trans (min_le_right _ _))
  have hδ_lt_eps : δ < ε / 2 :=
    (half_lt_self (lt_min hb₁_pos hb₂_pos)).trans_le ((min_le_right b₁ b₂).trans (min_le_left _ _))
  have hδ_lt_k : δ < 1 / (2 * (k + 1 : ℝ) * (N + 1 : ℝ)) :=
    (half_lt_self (lt_min hb₁_pos hb₂_pos)).trans_le ((min_le_right b₁ b₂).trans (min_le_right _ _))
  have hball_disj : (A : Set E).PairwiseDisjoint fun a ↦ Metric.closedBall a δ := by
    intro a ha b hb hab
    refine Metric.closedBall_disjoint_closedBall ?_
    have hmem : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have hm_le : m ≤ dist a b := Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hmem
    linarith
  choose Xa hXa_cantor hXa_sub using fun a : E ↦ exists_cantorSet_subset_ball hN a hδ_pos
  have hXa_disj : (A : Set E).PairwiseDisjoint Xa := fun a ha b hb hab ↦
    (hball_disj ha hb hab).mono
      ((hXa_sub a).trans Metric.ball_subset_closedBall)
      ((hXa_sub b).trans Metric.ball_subset_closedBall)
  let Xset : Set E := ⋃ a ∈ A, Xa a
  have hXset_cantor : Descriptive.IsCantorSet Xset :=
    isCantorSet_biUnion_of_pairwiseDisjoint hA_ne (fun a _ ↦ hXa_cantor a) hXa_disj
  let X : CantorSubsets N := ⟨⟨⟨Xset, hXset_cantor.isCompact⟩, hXset_cantor.nonempty⟩, hXset_cantor⟩
  have h2δN_lt : 2 * δ * (N + 1 : ℝ) < 1 / (k + 1 : ℝ) := by
    have hden : (0 : ℝ) < 2 * (k + 1 : ℝ) * (N + 1 : ℝ) := by positivity
    have hmul := (lt_div_iff₀ hden).mp hδ_lt_k
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
    linarith
  have hX_mem : X ∈ zeroDimLayer N k := by
    let e : Fin A.card ≃ A := A.equivFin.symm
    let c : Fin A.card → E := fun i ↦ (e i).1
    let r : Fin A.card → ℝ := fun _ ↦ δ
    have hU_eq : (⋃ i : Fin A.card, Metric.closedBall (c i) (r i)) =
        ⋃ a ∈ A, Metric.closedBall a δ := by
      ext z
      simp only [c, r, mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).1, (e i).2, hi⟩, fun ⟨a, ha, hza⟩ ↦ ?_⟩
      exact ⟨e.symm ⟨a, ha⟩, by simpa using hza⟩
    refine mem_zeroDimLayer_iff.mpr ⟨A.card, c, r, fun _ ↦ hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact hball_disj (e i).2 (e j).2 fun heq ↦ hij (e.injective (Subtype.ext heq))
    · intro x hx
      obtain ⟨a, haA, hxa⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion.mpr ⟨e.symm ⟨a, haA⟩, ?_⟩
      simpa [c, r] using hXa_sub a hxa
    · intro i
      obtain ⟨x, hx⟩ := (hXa_cantor (c i)).nonempty
      exact ⟨x, mem_iUnion₂.mpr ⟨c i, (e i).2, hx⟩, hXa_sub (c i) hx⟩
    · intro i
      have hle : Metric.diam (Metric.closedBall (c i) δ) ≤ 2 * δ :=
        Metric.diam_closedBall hδ_pos.le
      have h1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith
      have h2 : 2 * δ ≤ 2 * δ * (N + 1 : ℝ) := le_mul_of_one_le_right (by positivity) h1
      exact (hle.trans h2).trans_lt h2δN_lt
    · intro L C hC hC_conn
      rw [hU_eq] at hC
      exact (diam_connectedComponent_orthProj_iUnion_closedBall_lt hN hcard hδ_pos hδ_lt_lam
        L hC hC_conn).trans h2δN_lt
  have hXA_le : Metric.hausdorffDist Xset (A : Set E) ≤ δ := by
    refine Metric.hausdorffDist_le_of_mem_dist hδ_pos.le ?_ ?_
    · intro x hx
      obtain ⟨a, haA, hxa⟩ := mem_iUnion₂.mp hx
      exact ⟨a, haA, (Metric.mem_ball.mp (hXa_sub a hxa)).le⟩
    · intro a ha
      obtain ⟨x, hxa⟩ := (hXa_cantor a).nonempty
      refine ⟨x, mem_iUnion₂.mpr ⟨a, ha, hxa⟩, ?_⟩
      rw [dist_comm]
      exact (Metric.mem_ball.mp (hXa_sub a hxa)).le
  have hdist_XK : dist X K < ε := by
    change Metric.hausdorffDist Xset (K.1 : Set E) < ε
    have hfin₁ : Metric.hausdorffEDist Xset (A : Set E) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hXset_cantor.nonempty hA_ne
        hXset_cantor.isCompact.isBounded A.finite_toSet.isBounded
    have htri := Metric.hausdorffDist_triangle (u := (K.1 : Set E)) hfin₁
    rw [Metric.hausdorffDist_comm (s := (A : Set E)) (t := (K.1 : Set E))] at htri
    linarith
  exact ⟨X, Metric.mem_ball.mpr hdist_XK, hX_mem⟩

/-- The set `zeroDimProjSet N` is a $G_\delta$ subset of `CantorSubsets N`. -/
theorem isGδ_zeroDimProjSet (N : ℕ) : IsGδ (zeroDimProjSet N) := by
  rw [zeroDimProjSet_def]
  exact IsGδ.iInter_of_isOpen (isOpen_zeroDimLayer N)

/-- For $N \ge 1$, `zeroDimProjSet N` is dense in `CantorSubsets N`. -/
theorem dense_zeroDimProjSet {N : ℕ} (hN : 1 ≤ N) : Dense (zeroDimProjSet N) := by
  rw [zeroDimProjSet_def]
  exact dense_iInter_of_isOpen (isOpen_zeroDimLayer N) (dense_zeroDimLayer hN)

/-- Every orthogonal projection of any $X \in \text{zeroDimProjSet}\,N$ onto any linear subspace
$L \subseteq \mathbb{R}^N$ is totally disconnected. -/
theorem isTotallyDisconnected_orthProj_of_mem_zeroDimProjSet {N : ℕ}
    {X : CantorSubsets N} (hX : X ∈ zeroDimProjSet N)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    IsTotallyDisconnected (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) := by
  intro t ht_sub ht_pre
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · exact subsingleton_empty
  · have ht_conn : IsConnected t := ⟨ht_ne, ht_pre⟩
    have ht_bdd : Bornology.IsBounded t :=
      (X.1.isCompact.image (orthProj L).continuous).isBounded.subset ht_sub
    have hdiam_zero : Metric.diam t = 0 := by
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) Metric.diam_nonneg
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨s, c, r, -, -, hX_sub, -, -, hconn⟩ :=
        mem_zeroDimLayer_iff.mp ((mem_zeroDimProjSet_iff.mp hX) k)
      have ht_U : t ⊆ orthProj L '' (⋃ i : Fin s, Metric.closedBall (c i) (r i)) :=
        ht_sub.trans (image_mono (hX_sub.trans
          (iUnion_mono fun i ↦ Metric.ball_subset_closedBall)))
      have hlt := hconn L t ht_U ht_conn
      linarith
    intro x hx y hy
    exact dist_le_zero.mp (hdiam_zero ▸ Metric.dist_le_diam_of_mem ht_bdd hx hy)

/-- Every orthogonal projection of any $X \in \text{zeroDimProjSet}\,N$ onto any linear subspace
$L \subseteq \mathbb{R}^N$ has covering dimension $0$. -/
theorem coveringDim_orthProj_eq_zero_of_mem_zeroDimProjSet {N : ℕ}
    {X : CantorSubsets N} (hX : X ∈ zeroDimProjSet N)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    coveringDim (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) = 0 := by
  let S := orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))
  have : CompactSpace S :=
    isCompact_iff_compactSpace.mp (X.1.isCompact.image (orthProj L).continuous)
  have : Nonempty S := (X.1.nonempty.image (orthProj L)).to_subtype
  have : TotallyDisconnectedSpace S :=
    ⟨fun t _ ht ↦ by
      have hsub : (Subtype.val '' t).Subsingleton :=
        isTotallyDisconnected_orthProj_of_mem_zeroDimProjSet hX L _
          (Subtype.coe_image_subset S t)
          (ht.image Subtype.val continuous_subtype_val.continuousOn)
      exact fun x hx y hy ↦ Subtype.ext (hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))⟩
  have : ZeroDimensionalSpace S :=
    zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr inferInstance
  exact coveringDim_eq_zero_of_zeroDimensionalSpace S

/-- For every $N \ge 1$, `zeroDimProjSet N` is a dense $G_\delta$ subset of `CantorSubsets N`
such that $\dim(p_L X) = 0$ for every $X \in \text{zeroDimProjSet}\,N$ and every linear subspace
$L \subseteq \mathbb{R}^N$. -/
theorem statement_zero_dim {N : ℕ} (hN : 1 ≤ N) :
    IsGδ (zeroDimProjSet N) ∧ Dense (zeroDimProjSet N) ∧
      ∀ X ∈ zeroDimProjSet N, ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        coveringDim (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) = 0 :=
  ⟨isGδ_zeroDimProjSet N, dense_zeroDimProjSet hN,
    fun _ hX L ↦ coveringDim_orthProj_eq_zero_of_mem_zeroDimProjSet hX L⟩

end StatementZeroDim

end Papers.arxiv_2212_02982
