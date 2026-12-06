module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.SumTree

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Sublinear Primal-Dual Minimax Solver

This module formalizes Algorithm 1 (`algo:opt-actual`), Lemma 5.5 (`clm:runtime`), and
Proposition 5.1 (`prop:opt-actual`) of Section 5 in `arXiv:2206.04549v1` under standard Lean
axioms (`optimizeMinimax`, `optimizeMinimax_maxOps_le`, `optimizeMinimax_prob_spec`,
`optimizeMinimax_spec`), building on `SumTree`, `lraStep`, and `clippedEstVal` from
`SumTree.lean`.

## Formalization Notes

- Lemma 5.2 (`lem:low-regret`, `main.tex:586-610`): Proposition 5.1 (`optimizeMinimax_prob_spec`)
  uses the repaired online mirror descent regret bound `lra_low_regret` from `SumTree.lean`
  (cf. `Errata.lean` for Lemma 5.2's recurrence index typo and reversed sign).
- Algorithm 1 (`algo:opt-actual`, `main.tex:652, 664, 686`): `minimaxSteps` fixes `T ← (log m)
  ε^{-2}` (which vanishes at $m = 1$ and fails $T \ge 4/\varepsilon^2$ at $m = 2$, violating
  `main.tex:691`), and `quadFactor η z := 1 + η * z + η^2 * z^2` fixes the linear sign of
  `(1 - η v_t(j) + η^2 v_t(j)^2)` needed for dual maximization over $\Delta_m$ (cf. `Errata.lean`).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 5: Sublinear Primal-Dual Minimax Algorithm -/
section MinimaxAlgorithm

/-- Logarithmic horizon factor $2 \lfloor \log_2(m + n + 2) \rfloor + 5$. -/
def minimaxLogFactor (m n : ℕ) : ℕ := 2 * Nat.log2 (m + n + 2) + 5
/-- Integer upper bound $\lceil \varepsilon^{-1} \rceil$ on $\varepsilon^{-1}$. -/
noncomputable def minimaxInvEps (ε : ℝ) : ℕ := Nat.ceil ε⁻¹
lemma minimaxInvEps_def (ε : ℝ) : minimaxInvEps ε = Nat.ceil ε⁻¹ := by rfl
/-- Number of primal-dual iterations $T = 20{,}000{,}000 \cdot \lceil \varepsilon^{-1} \rceil^2
\cdot (2 \lfloor \log_2(m + n + 2) \rfloor + 5)$. -/
noncomputable def minimaxSteps (m n : ℕ) (ε : ℝ) : ℕ :=
  20000000 * (minimaxInvEps ε) ^ 2 * minimaxLogFactor m n
/-- Step size $\eta = (2000 \lceil \varepsilon^{-1} \rceil)^{-1}$. -/
noncomputable def minimaxEta (ε : ℝ) : ℝ := 1 / (2000 * (minimaxInvEps ε : ℝ))
/-- Multiplicative weight factor $1 + \eta z + \eta^2 z^2$. -/
def quadFactor (η z : ℝ) : ℝ := 1 + η * z + η ^ 2 * z ^ 2

private lemma quadFactor_ge_three_fourths (η z : ℝ) : 3 / 4 ≤ quadFactor η z := by
  rw [quadFactor]; nlinarith [sq_nonneg (η * z + 1 / 2)]

private lemma exp_le_quadFactor {η z : ℝ} (h : |η * z| ≤ 1) :
    Real.exp (η * z - 128 * η ^ 2 * z ^ 2) ≤ quadFactor η z := by
  set u : ℝ := -η * z
  have hu : -1 ≤ u ∧ u ≤ 1 := abs_le.mp (by simpa [u, neg_mul] using h)
  rw [show η * z - 128 * η ^ 2 * z ^ 2 = -u - 128 * u ^ 2 by dsimp [u]; ring,
    show quadFactor η z = 1 - u + u ^ 2 by dsimp [quadFactor, u]; ring]
  by_cases hsmall : |u| ≤ 1 / 16
  · have hsu := abs_le.mp hsmall; set x : ℝ := -u - 128 * u ^ 2
    have hx_le : x ≤ 1 / 2 := by dsimp [x]; nlinarith [sq_nonneg u]
    have hexp := Real.exp_le_one_add_add_sq_div_of_le hx_le (by norm_num) (by norm_num)
    have hrew : x ^ 2 / (2 * (1 - 1 / 2 / 3)) = (3 / 5 : ℝ) * x ^ 2 := by ring
    have hxsq : x ^ 2 ≤ 81 * u ^ 2 := by
      have h1 : (1 + 128 * u) ^ 2 ≤ 81 := by nlinarith
      have h2 : x ^ 2 = u ^ 2 * (1 + 128 * u) ^ 2 := by dsimp [x]; ring
      nlinarith [sq_nonneg u]
    dsimp [x] at hexp hrew hxsq ⊢; nlinarith [sq_nonneg u]
  · push Not at hsmall
    have hle : -u - 128 * u ^ 2 ≤ -7 / 16 := by
      rcases lt_or_ge u 0 with hn | hp
      · rw [abs_of_neg hn] at hsmall; nlinarith
      · rw [abs_of_nonneg hp] at hsmall; nlinarith
    have hexp : Real.exp (-(7 / 16)) ≤ 3 / 4 := by
      rw [Real.exp_neg]
      have h1 : (23 / 16 : ℝ) ≤ Real.exp (7 / 16) := by
        linarith [Real.add_one_le_exp (7 / 16 : ℝ)]
      exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
    have h34 := quadFactor_ge_three_fourths η z
    rw [show quadFactor η z = 1 - u + u ^ 2 by dsimp [quadFactor, u]; ring] at h34
    linarith [Real.exp_le_exp.mpr hle]

private lemma vecL2Norm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    vecL2Norm (x + y) ≤ vecL2Norm x + vecL2Norm y := by
  rw [← Real.sqrt_sq (add_nonneg (vecL2Norm_nonneg x) (vecL2Norm_nonneg y)), vecL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  have hid : vecL2NormSq (x + y) = vecL2NormSq x + 2 * dotProd x y + vecL2NormSq y := by
    simp only [vecL2NormSq_apply, Pi.add_apply, dotProd_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hx2 : vecL2Norm x ^ 2 = vecL2NormSq x := by
    rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg x)]
  have hy2 : vecL2Norm y ^ 2 = vecL2NormSq y := by
    rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg y)]
  have hcs := (le_abs_self (dotProd x y)).trans (abs_dotProd_le_vecL2Norm x y); nlinarith

/-- Importance sampler on `Option (Fin n)` with operation budget `n`. -/
noncomputable def distL2Alg {n : ℕ} (x : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    RandAlg (Option (Fin n)) := ⟨distL2 x hx, n⟩

/-- Sparse multiplicative-weights update of the `SumTree` on the nonzeros of column `τ`. -/
noncomputable def updateTreeStep {m n : ℕ} (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ)
    (η : ℝ) (x : Fin n → ℝ) (tree : SumTree) : Option (Fin n) → SumTree × ℕ
  | none => (tree, 0)
  | some i =>
    let denom := quadFactor η (clippedEstVal (1 / η) x v' (some i))
    let J := (Finset.univ.filter fun j : Fin m ↦ v j i ≠ 0).sort (· ≤ ·)
    let tree' := J.foldl (fun t j ↦
      t.mult j.1 (Real.toNNReal (quadFactor η (clippedEstVal (1 / η) x (v' + v j) (some i)) /
        denom))) tree
    (tree', J.length * (4 * (tree.height + 1) + 2))

private lemma foldl_mult_props {m : ℕ} (L : List (Fin m)) (f : Fin m → ℝ≥0) (t : SumTree) :
    (L.foldl (fun acc j ↦ acc.mult j.1 (f j)) t).size = t.size ∧
      (L.foldl (fun acc j ↦ acc.mult j.1 (f j)) t).height = t.height ∧
      (t.WellFormed → (L.foldl (fun acc j ↦ acc.mult j.1 (f j)) t).WellFormed) := by
  induction L generalizing t with
  | nil => exact ⟨rfl, rfl, id⟩
  | cons j rest ih =>
    simp only [List.foldl_cons]; obtain ⟨hs, hh, hwf⟩ := ih (t.mult j.1 (f j))
    exact ⟨hs.trans (t.mult_size _ _), hh.trans (t.mult_height _ _),
      fun ht ↦ hwf (SumTree.mult_wellFormed ht j.1 (f j))⟩

private lemma foldl_mult_weight_of_nodup {m : ℕ} {L : List (Fin m)} (hnd : L.Nodup)
    (f : Fin m → ℝ≥0) (t : SumTree) (j : Fin m) :
    (L.foldl (fun acc a ↦ acc.mult a.1 (f a)) t).weight j.1 =
      (if j ∈ L then f j else 1) * t.weight j.1 := by
  induction L generalizing t with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons, List.mem_cons]
    rw [ih hnd.2, SumTree.mult_weight]; by_cases hja : j = a
    · subst hja; simp [hnd.1]
    · simp [hja, Fin.val_ne_of_ne hja]

private lemma quadFactor_pos_of_clipped {n : ℕ} {η : ℝ} (x u : Fin n → ℝ) (o : Option (Fin n)) :
    0 < quadFactor η (clippedEstVal (1 / η) x u o) := by
  linarith [quadFactor_ge_three_fourths η (clippedEstVal (1 / η) x u o)]

private lemma updateTreeStep_weight {m n : ℕ} (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ)
    (η : ℝ) (x : Fin n → ℝ) (tree : SumTree) (τ : Option (Fin n)) (j : Fin m) :
    (((updateTreeStep v' v η x tree τ).1.weight j.1 : ℝ)) =
      (quadFactor η (clippedEstVal (1 / η) x (v' + v j) τ) /
        quadFactor η (clippedEstVal (1 / η) x v' τ)) * (tree.weight j.1 : ℝ) := by
  cases τ with
  | none =>
    simp only [updateTreeStep, clippedEstVal_none]
    rw [div_self (by linarith [quadFactor_ge_three_fourths η (clipReal (1 / η) 0)]), one_mul]
  | some i =>
    dsimp [updateTreeStep]; set vStar := clippedEstVal (1 / η) x v' (some i)
    set denom := quadFactor η vStar
    set J := (Finset.univ.filter fun a : Fin m ↦ v a i ≠ 0).sort (· ≤ ·)
    rw [foldl_mult_weight_of_nodup (Finset.sort_nodup _ _), NNReal.coe_mul]
    have hdenom_pos : 0 < denom := quadFactor_pos_of_clipped (η := η) x v' (some i)
    by_cases hj : j ∈ J
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Real.coe_toNNReal]
      exact div_nonneg (quadFactor_pos_of_clipped (η := η) x (v' + v j) (some i)).le hdenom_pos.le
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), NNReal.coe_one]
      have hvji : v j i = 0 := by
        by_contra hne
        exact hj ((Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      have heq : clippedEstVal (1 / η) x (v' + v j) (some i) = vStar := by
        simp [vStar, clippedEstVal_some, hvji]
      rw [heq, div_self hdenom_pos.ne', one_mul]

/-- Internal state of Algorithm 1 (`optimizeMinimax`). -/
structure MinimaxState (n : ℕ) where
  /-- Current primal iterate in $[-1/\sqrt{n}, 1/\sqrt{n}]^n$. -/
  x : Fin n → ℝ
  hx : vecL2NormSq x ≤ 1
  /-- Dynamic `SumTree` maintaining the dual weights. -/
  tree : SumTree
  /-- Running sum of primal iterates across completed iterations. -/
  sumX : Fin n → ℝ

/-- One randomized primal-dual iteration of Algorithm 1 (`algo:opt-actual`). -/
noncomputable def minimaxStep {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ)
    (s : MinimaxState n) : RandAlg (MinimaxState n × (Option (Fin n) × Fin m)) :=
  (distL2Alg s.x s.hx).bind fun τ ↦
    let upd := updateTreeStep v' v η s.x s.tree τ
    s.tree.sample.map (fun idx ↦
      let js : Fin m := if h : idx < m then ⟨idx, h⟩ else ⟨0, hm⟩
      let x' := lraStep n η s.x (v' + v js)
      (⟨x', lraStep_vecL2NormSq_le_one hn η s.x (v' + v js), upd.1, s.sumX + x'⟩, (τ, js)))
      (k + upd.2 + lraStepOps n)

/-- `T`-step iteration of `minimaxStep`. -/
noncomputable def minimaxLoop {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) :
    ℕ → MinimaxState n → RandAlg (MinimaxState n)
  | 0, s => RandAlg.pure s
  | r + 1, s => (minimaxStep hm hn v' v k η s).bind fun p ↦ minimaxLoop hm hn v' v k η r p.1

/-- **Algorithm 1 (`algo:opt-actual`)**: Sublinear primal-dual minimax solver for
$\min_{x \in [-1/\sqrt{n}, 1/\sqrt{n}]^n} \max_{j \in [m]} \langle v' + v_j, x \rangle$. -/
noncomputable def optimizeMinimax {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (ε : ℝ) : RandAlg (Fin n → ℝ) :=
  let T := minimaxSteps m n ε
  let s0 : MinimaxState n := ⟨0, by simp, SumTree.init m (fun _ ↦ 1), 0⟩
  ((minimaxLoop hm hn v' v k (minimaxEta ε) T s0).map (fun s ↦ (1 / (T : ℝ)) • s.sumX) n).map id
    (SumTree.initOps m + n)

private lemma minimaxStep_support_mem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) (s : MinimaxState n)
    {p : MinimaxState n × (Option (Fin n) × Fin m)}
    (hp : p ∈ (minimaxStep hm hn v' v k η s).dist.support) :
    ∃ (τ : Option (Fin n)) (idx : ℕ), idx ∈ s.tree.sample.dist.support ∧
      let js : Fin m := if h : idx < m then ⟨idx, h⟩ else ⟨0, hm⟩
      p = (⟨lraStep n η s.x (v' + v js), lraStep_vecL2NormSq_le_one hn η s.x (v' + v js),
        (updateTreeStep v' v η s.x s.tree τ).1, s.sumX + lraStep n η s.x (v' + v js)⟩,
        (τ, js)) := by
  rw [minimaxStep, RandAlg.bind_dist, PMF.support_bind, Set.mem_iUnion] at hp
  rcases hp with ⟨τ, hp⟩; rw [Set.mem_iUnion] at hp; rcases hp with ⟨_, hp⟩
  rw [RandAlg.map_dist, PMF.support_map, Set.mem_image] at hp
  rcases hp with ⟨idx, hidx, rfl⟩; exact ⟨τ, idx, hidx, rfl⟩

private lemma minimaxStep_tree_height {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) (s : MinimaxState n)
    {p : MinimaxState n × (Option (Fin n) × Fin m)}
    (hp : p ∈ (minimaxStep hm hn v' v k η s).dist.support) :
    p.1.tree.height = s.tree.height := by
  rcases minimaxStep_support_mem hm hn v' v k η s hp with ⟨τ, _, _, rfl⟩
  cases τ with | none => rfl | some _ => exact (foldl_mult_props _ _ s.tree).2.1

private lemma nat_log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans hab)

/-- **Lemma 5.5 (`clm:runtime`)**: Worst-case operation count of `optimizeMinimax`. -/
theorem optimizeMinimax_maxOps_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ)
    (hk : ∀ i : Fin n, (Finset.univ.filter fun j : Fin m ↦ v j i ≠ 0).card ≤ k)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (optimizeMinimax hm hn v' v k ε).maxOps ≤
      10 ^ 9 * ((n + k) * (minimaxInvEps ε) ^ 2 * (Nat.log2 (m + n + 2) + 2) ^ 2 + m) := by
  set T := minimaxSteps m n ε; set η := minimaxEta ε
  set t0 := SumTree.init m (fun _ ↦ 1); set s0 : MinimaxState n := ⟨0, by simp, t0, 0⟩
  set H : ℕ := Nat.log2 (m + n + 2) + 2
  set stepB : ℕ := n + 4 * H + k + k * (4 * H + 2) + 4 * n
  have hlog_le : t0.height + 1 ≤ H := by
    have := SumTree.init_height_le m (fun _ : Fin m ↦ (1 : ℝ≥0))
    have := nat_log2_mono (show m ≤ m + n + 2 by omega); dsimp [t0, H] at *; omega
  have hupd_le : ∀ (x : Fin n → ℝ) (tr : SumTree), tr.height = t0.height →
      ∀ τ : Option (Fin n), (updateTreeStep v' v η x tr τ).2 ≤ k * (4 * H + 2) :=
    fun x tr htr τ ↦ by cases τ with
      | none => simp [updateTreeStep]
      | some i =>
        dsimp [updateTreeStep]; rw [Finset.length_sort]
        exact Nat.mul_le_mul (hk i) (by omega)
  have hstep_ops : ∀ s : MinimaxState n, s.tree.height = t0.height →
      (minimaxStep hm hn v' v k η s).maxOps ≤ stepB := fun s hs ↦ by
    rw [minimaxStep]
    refine (RandAlg.bind_maxOps_le _ _ (4 * H + k + k * (4 * H + 2) + 4 * n) fun τ _ ↦ ?_).trans
      (by dsimp [distL2Alg, stepB]; omega)
    dsimp only; rw [RandAlg.map_maxOps, lraStepOps_def]
    have := s.tree.sample_maxOps_le; rw [hs] at this; have := hupd_le s.x s.tree hs τ; omega
  have hloop_ops : ∀ (r : ℕ) (s : MinimaxState n), s.tree.height = t0.height →
      (minimaxLoop hm hn v' v k η r s).maxOps ≤ r * stepB := by
    intro r; induction r with
    | zero => intro s _; simp [minimaxLoop]
    | succ r ih =>
      intro s hs; rw [minimaxLoop]
      refine (RandAlg.bind_maxOps_le _ _ (r * stepB) fun p hp ↦ ?_).trans
        (by have := hstep_ops s hs; rw [Nat.succ_mul]; omega)
      exact ih p.1 ((minimaxStep_tree_height hm hn v' v k η s hp).trans hs)
  have hopt_ops :
      (optimizeMinimax hm hn v' v k ε).maxOps ≤ SumTree.initOps m + n + T * stepB + n := by
    rw [optimizeMinimax, RandAlg.map_maxOps, RandAlg.map_maxOps]
    have hl := hloop_ops T s0 rfl; dsimp [T, η, s0, t0] at hl ⊢; omega
  have hinit_le : SumTree.initOps m ≤ 5 * m := by have := SumTree.initOps_le m; omega
  have hT_le : T ≤ 60000000 * (minimaxInvEps ε) ^ 2 * H := by
    dsimp [T, minimaxSteps, minimaxLogFactor, H]
    exact (Nat.mul_le_mul_left _ (show 2 * Nat.log2 (m + n + 2) + 5 ≤ 3 * H by omega)).trans_eq
      (by ring)
  have hstepB_le : stepB ≤ 16 * (n + k) * H := by
    have hH2 : 2 ≤ H := by omega
    dsimp [stepB]; nlinarith
  have hprod_le : T * stepB ≤ 960000000 * ((n + k) * (minimaxInvEps ε) ^ 2 * H ^ 2) :=
    (Nat.mul_le_mul hT_le hstepB_le).trans_eq (by ring)
  have hn_le : 2 * n ≤ 10 ^ 7 * ((n + k) * (minimaxInvEps ε) ^ 2 * H ^ 2) := by
    have hE1 : 1 ≤ (minimaxInvEps ε) ^ 2 :=
      Nat.one_le_pow 2 _ (Nat.ceil_pos.mpr (inv_pos.mpr hε.1))
    have hH1 : 1 ≤ H ^ 2 := Nat.one_le_pow 2 H (by omega)
    have h1 : n ≤ (n + k) * (minimaxInvEps ε) ^ 2 * H ^ 2 :=
      (by omega : n ≤ (n + k) * 1 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hE1) hH1)
    omega
  omega

/-- Valid state invariant along Algorithm 1. -/
def ValidMinimaxState {m n : ℕ} (s : MinimaxState n) : Prop :=
  s.tree.WellFormed ∧ s.tree.size = m ∧ 0 < s.tree.totalWeight ∧
    ∀ j : Fin m, (0 : ℝ≥0) < s.tree.weight j.1

private lemma totalWeight_pos_of_weight_zero {t : SumTree} (hwf : t.WellFormed)
    (hsz : 1 ≤ t.size) (h0 : (0 : ℝ≥0) < t.weight 0) : 0 < t.totalWeight :=
  lt_of_lt_of_le h0 ((SumTree.sum_weight_eq_totalWeight hwf) ▸
    Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hsz))

private lemma validMinimaxState_init {m n : ℕ} (hm : 1 ≤ m) :
    ValidMinimaxState (m := m) (n := n) ⟨0, by simp, SumTree.init m (fun _ ↦ 1), 0⟩ := by
  have hwf := SumTree.init_wellFormed m (fun _ : Fin m ↦ (1 : ℝ≥0))
  have hsz := SumTree.init_size hm (fun _ : Fin m ↦ (1 : ℝ≥0))
  have hw : ∀ j : Fin m, (0 : ℝ≥0) < (SumTree.init m (fun _ ↦ 1)).weight j.1 := fun j ↦ by
    rw [SumTree.init_weight]; exact zero_lt_one
  exact ⟨hwf, hsz, totalWeight_pos_of_weight_zero hwf (hsz.symm ▸ hm)
    (by simpa using hw ⟨0, hm⟩), hw⟩

private lemma minimaxStep_preserves_valid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ)
    (s : MinimaxState n) (hs : ValidMinimaxState (m := m) s)
    {p : MinimaxState n × (Option (Fin n) × Fin m)}
    (hp : p ∈ (minimaxStep hm hn v' v k η s).dist.support) :
    ValidMinimaxState (m := m) p.1 := by
  rcases hs with ⟨hwf, hsize, _, hw_pos⟩
  rcases minimaxStep_support_mem hm hn v' v k η s hp with ⟨τ, _, _, rfl⟩
  have hwf' : (updateTreeStep v' v η s.x s.tree τ).1.WellFormed := by
    cases τ with | none => exact hwf | some _ => exact (foldl_mult_props _ _ s.tree).2.2 hwf
  have hsize' : (updateTreeStep v' v η s.x s.tree τ).1.size = m := by
    cases τ with
    | none => exact hsize
    | some _ => exact (foldl_mult_props _ _ s.tree).1.trans hsize
  have hw' : ∀ j : Fin m, (0 : ℝ≥0) < (updateTreeStep v' v η s.x s.tree τ).1.weight j.1 :=
    fun j ↦ by
      rw [← NNReal.coe_pos, updateTreeStep_weight]
      exact mul_pos (div_pos (quadFactor_pos_of_clipped s.x (v' + v j) τ)
        (quadFactor_pos_of_clipped s.x v' τ)) (NNReal.coe_pos.mpr (hw_pos j))
  exact ⟨hwf', hsize', totalWeight_pos_of_weight_zero hwf' (hsize'.symm ▸ hm)
    (by simpa using hw' ⟨0, hm⟩), hw'⟩

private noncomputable def treeProb {m : ℕ} (tree : SumTree) (j : Fin m) : ℝ :=
  (tree.weight j.1 : ℝ) / (tree.totalWeight : ℝ)
private lemma treeProb_nonneg {m : ℕ} (tree : SumTree) (j : Fin m) : 0 ≤ treeProb tree j :=
  div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
private lemma sum_treeProb_eq_one {m n : ℕ} (s : MinimaxState n)
    (hs : ValidMinimaxState (m := m) s) : ∑ j : Fin m, treeProb s.tree j = 1 := by
  rcases hs with ⟨hwf, hsize, htot, _⟩; dsimp [treeProb]
  rw [← Finset.sum_div, ← NNReal.coe_sum, Finset.sum_fin_eq_sum_range, Finset.sum_congr rfl
      (fun i hi ↦ dite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h),
    ← hsize, SumTree.sum_weight_eq_totalWeight hwf]
  exact div_self (NNReal.coe_ne_zero.mpr htot.ne')

private lemma minimaxStep_support_finite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) (s : MinimaxState n) :
    (minimaxStep hm hn v' v k η s).dist.support.Finite := by
  rw [minimaxStep, RandAlg.bind_dist, PMF.support_bind]
  exact (Set.toFinite _).biUnion fun _ _ ↦
    PMF.support_map _ _ ▸ s.tree.sample_support_finite.image _

private lemma pmfExpect_minimaxStep {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) (s : MinimaxState n)
    (hs : ValidMinimaxState (m := m) s) (φ : Option (Fin n) → Fin m → ℝ) :
    pmfExpect (minimaxStep hm hn v' v k η s).dist
        (minimaxStep_support_finite hm hn v' v k η s) (fun p ↦ φ p.2.1 p.2.2) =
      ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
        (∑ j : Fin m, treeProb s.tree j * φ o j) := by
  rcases hs with ⟨hwf, hsize, htot, _⟩
  simp only [minimaxStep, RandAlg.bind_dist, RandAlg.map_dist]
  rw [pmfExpect_bind (distL2Alg s.x s.hx).dist (Set.toFinite _) _
        (fun _ ↦ PMF.support_map _ _ ▸ s.tree.sample_support_finite.image _) _,
    pmfExpect_eq_of_subset _ _ (S := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [pmfExpect_map s.tree.sample.dist s.tree.sample_support_finite]; congr 1
  have hsub : s.tree.sample.dist.support ⊆ ((Finset.range m : Finset ℕ) : Set ℕ) := by
    intro idx hidx; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; push Not at hge
    exact (PMF.mem_support_iff _ _).mp hidx (SumTree.sample_dist_eq_zero_of_ge hwf (hsize ▸ hge))
  rw [pmfExpect_eq_of_subset _ _ hsub, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun idx hi ↦ ?_; have him : idx < m := Finset.mem_range.mp hi
  dsimp only; simp only [him, ↓reduceDIte]
  rw [SumTree.sample_dist_toReal hwf htot (hsize ▸ him)]; rfl

/-- Execution trace entry `(state, (τ_t, s_t))`. -/
abbrev TraceEntry (m n : ℕ) := MinimaxState n × (Option (Fin n) × Fin m)
/-- Trace-recording execution of `minimaxLoop`. -/
noncomputable def runTrace {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) :
    ℕ → MinimaxState n → RandAlg (MinimaxState n × List (TraceEntry m n))
  | 0, s => RandAlg.pure (s, [])
  | r + 1, s => (minimaxStep hm hn v' v k η s).bind fun p ↦
      (runTrace hm hn v' v k η r p.1).map (fun q ↦ (q.1, (s, p.2) :: q.2)) 0

private lemma runTrace_map_fst {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) :
    ∀ (r : ℕ) (s : MinimaxState n),
      (runTrace hm hn v' v k η r s).dist.map Prod.fst = (minimaxLoop hm hn v' v k η r s).dist
  | 0, s => by simp [runTrace, minimaxLoop, PMF.pure_map]
  | r + 1, s => by
    simp only [runTrace, minimaxLoop, RandAlg.bind_dist, RandAlg.map_dist]
    rw [PMF.map_bind]; congr 1; funext p; rw [PMF.map_comp]
    exact runTrace_map_fst hm hn v' v k η r p.1

private noncomputable def augMinimaxStep {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ)
    (err : TraceEntry m n → ℝ) (s : MinimaxState n) : RandAlg (MinimaxState n × ℝ) :=
  (minimaxStep hm hn v' v k η s).map (fun p ↦ (p.1, err (s, p.2))) 0

private lemma runTrace_map_err {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) (err : TraceEntry m n → ℝ) :
    ∀ (r : ℕ) (s : MinimaxState n),
      (runTrace hm hn v' v k η r s).dist.map (fun q ↦ (q.1, (q.2.map err).sum)) =
        (runSteps (augMinimaxStep hm hn v' v k η err) r s).dist
  | 0, s => by simp [runTrace, PMF.pure_map]
  | r + 1, s => by
    simp only [runTrace, runSteps_succ, augMinimaxStep, RandAlg.bind_dist, RandAlg.map_dist]
    rw [PMF.map_bind, PMF.bind_map]; congr 1; funext p; dsimp only [Function.comp_apply]
    rw [PMF.map_comp,
      show ((fun q : MinimaxState n × List (TraceEntry m n) ↦
          (q.1, (q.2.map err).sum)) ∘ fun q ↦ (q.1, (s, p.2) :: q.2)) =
        ((fun q : MinimaxState n × ℝ ↦ (q.1, err (s, p.2) + q.2)) ∘
          fun q : MinimaxState n × List (TraceEntry m n) ↦ (q.1, (q.2.map err).sum)) by
        ext q <;> simp, ← PMF.map_comp, runTrace_map_err hm hn v' v k η err r p.1]

/-- Deterministic trace consistency predicate along `runTrace`. -/
private def ValidTrace {m n : ℕ} (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (η : ℝ) :
    MinimaxState n → MinimaxState n × List (TraceEntry m n) → Prop
  | s0, (sEnd, []) => sEnd = s0 ∧ ValidMinimaxState (m := m) s0
  | s0, (sEnd, (s, step) :: rest) => s = s0 ∧ ValidMinimaxState (m := m) s ∧
      ∃ s1 : MinimaxState n, s1.x = lraStep n η s.x (v' + v step.2) ∧ s1.sumX = s.sumX + s1.x ∧
        (∀ j : Fin m, (s1.tree.weight j.1 : ℝ) =
          (quadFactor η (clippedEstVal (1 / η) s.x (v' + v j) step.1) /
            quadFactor η (clippedEstVal (1 / η) s.x v' step.1)) * (s.tree.weight j.1 : ℝ)) ∧
        ValidTrace v' v η s1 (sEnd, rest)

private lemma mem_support_runTrace {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (k : ℕ) (η : ℝ) :
    ∀ (r : ℕ) (s0 : MinimaxState n), ValidMinimaxState (m := m) s0 →
      ∀ q ∈ (runTrace hm hn v' v k η r s0).dist.support, ValidTrace v' v η s0 q ∧ q.2.length = r
  | 0, s0, hs0, q, hq => by
    rw [runTrace, RandAlg.pure_dist, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq; exact ⟨by rw [ValidTrace]; exact ⟨rfl, hs0⟩, rfl⟩
  | r + 1, s0, hs0, q, hq => by
    rw [runTrace, RandAlg.bind_dist, PMF.support_bind, Set.mem_iUnion] at hq
    rcases hq with ⟨p, hq⟩; rw [Set.mem_iUnion] at hq; rcases hq with ⟨hp, hq⟩
    rw [RandAlg.map_dist, PMF.support_map, Set.mem_image] at hq; rcases hq with ⟨q', hq', rfl⟩
    obtain ⟨hvt, hlen⟩ := mem_support_runTrace hm hn v' v k η r p.1
      (minimaxStep_preserves_valid hm hn v' v k η s0 hs0 hp) q' hq'
    rcases minimaxStep_support_mem hm hn v' v k η s0 hp with ⟨τ, _, _, hpeq⟩
    refine ⟨?_, by simp [hlen]⟩; rw [ValidTrace]
    exact ⟨rfl, hs0, p.1, hpeq ▸ rfl, hpeq ▸ rfl,
      fun j ↦ hpeq ▸ updateTreeStep_weight v' v η s0.x s0.tree τ j, hvt⟩

private abbrev BadEventIdx (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin 3

private noncomputable def stepError {m n : ℕ} (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (η : ℝ) :
    BadEventIdx m → TraceEntry m n → ℝ
  | Sum.inl jStar, e =>
    dotProd (v' + v jStar) e.1.x - clippedEstVal (1 / η) e.1.x (v' + v jStar) e.2.1 - η
  | Sum.inr (Sum.inl jStar), e => (clippedEstVal (1 / η) e.1.x (v' + v jStar) e.2.1) ^ 2 - 1
  | Sum.inr (Sum.inr ⟨0, _⟩), e =>
    (∑ j : Fin m, treeProb e.1.tree j * clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) -
      clippedEstVal (1 / η) e.1.x (v' + v e.2.2) e.2.1
  | Sum.inr (Sum.inr ⟨1, _⟩), e =>
    clippedEstVal (1 / η) e.1.x (v' + v e.2.2) e.2.1 - dotProd (v' + v e.2.2) e.1.x - η
  | Sum.inr (Sum.inr ⟨2, _⟩), e =>
    7 * η ^ 2 * (∑ j : Fin m, treeProb e.1.tree j *
      (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2) - 7 * η ^ 2

private noncomputable def stepThreshold {m : ℕ} (ε η : ℝ) (T : ℕ) : BadEventIdx m → ℝ
  | Sum.inl _ | Sum.inr (Sum.inr ⟨0, _⟩) | Sum.inr (Sum.inr ⟨1, _⟩) => (ε / 10) * (T : ℝ)
  | Sum.inr (Sum.inl _) => (ε / (1280 * η)) * (T : ℝ)
  | Sum.inr (Sum.inr ⟨2, _⟩) => (ε / 10) * η * (T : ℝ)

private lemma exp_clipped_sub_dot_le {n : ℕ} {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 2000)
    (s : MinimaxState n) {u : Fin n → ℝ} (hu : vecL2Norm u ≤ 1) (sgn : ℝ) (hsgn : |sgn| = 1) :
    ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
      Real.exp ((η / 4) * (sgn * (clippedEstVal (1 / η) s.x u o - dotProd u s.x) - η)) ≤
      Real.exp (5 * (η / 4) ^ 2) := by
  have hc_pos : 0 < 1 / η := one_div_pos.mpr hη
  have h2000 : 2000 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have hsgn_sq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
  have hdot : |dotProd u s.x| ≤ 1 := by
    have hx1 : vecL2Norm s.x ≤ 1 := by
      rw [vecL2Norm_apply, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt s.hx
    exact (abs_dotProd_le_vecL2Norm u s.x).trans
      ((mul_le_mul hu hx1 (vecL2Norm_nonneg _) zero_le_one).trans_eq (mul_one _))
  rw [show 5 * (η / 4) ^ 2 = (η / 4) ^ 2 * 5 by ring]
  refine mgf_le_exp_of_bounds Finset.univ (fun o ↦ (distL2 s.x s.hx o).toReal)
    (fun o ↦ sgn * (clippedEstVal (1 / η) s.x u o - dotProd u s.x) - η)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_distL2_toReal s.x s.hx) (by positivity)
    (fun o _ ↦ ?_) ?_ ?_
  · have h1 : |sgn * (clippedEstVal (1 / η) s.x u o - dotProd u s.x)| ≤ 1 / η + 1 := by
      rw [abs_mul, hsgn, one_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_clippedEstVal_le hc_pos.le s.x u o) hdot)
    have h2 : |sgn * (clippedEstVal (1 / η) s.x u o - dotProd u s.x) - η| ≤ 2 / η := by
      have := (abs_sub _ _).trans (add_le_add h1 (show |η| ≤ 1 by rw [abs_of_pos hη]; linarith))
      linarith [show (2 : ℝ) / η = 1 / η + 1 / η by ring]
    exact (mul_le_mul_of_nonneg_left (abs_le.mp h2).2 (by positivity)).trans_eq
      (by field_simp [hη.ne']; ring)
  · have hbias := abs_sum_distL2_clippedEstVal_sub_le hc_pos s.x u s.hx hu
    rw [show 1 / (1 / η) = η by field_simp [hη.ne']] at hbias
    have hdot_symm : dotProd u s.x = dotProd s.x u := by
      simp only [dotProd_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsum_eq : ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
          (sgn * (clippedEstVal (1 / η) s.x u o - dotProd u s.x) - η) =
        sgn * ((∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
          clippedEstVal (1 / η) s.x u o) - dotProd s.x u) - η := by
      trans ∑ o : Option (Fin n), (sgn * ((distL2 s.x s.hx o).toReal *
          clippedEstVal (1 / η) s.x u o) - (distL2 s.x s.hx o).toReal * (sgn * dotProd s.x u + η))
      · exact Finset.sum_congr rfl fun _ _ ↦ by rw [hdot_symm]; ring
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_distL2_toReal s.x s.hx]; ring
    rw [hsum_eq]
    have habs : |sgn * ((∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
        clippedEstVal (1 / η) s.x u o) - dotProd s.x u)| ≤ η := by
      rw [abs_mul, hsgn, one_mul]; exact hbias
    linarith [(abs_le.mp habs).2]
  · have hsec := sum_distL2_clippedEstVal_sq_le_one hc_pos.le s.x u s.hx hu
    have hcsq : (sgn * dotProd u s.x + η) ^ 2 ≤ 3 / 2 := by
      have hsd := abs_le.mp (show |sgn * dotProd u s.x| ≤ 1 by
        rw [abs_mul, hsgn, one_mul]; exact hdot)
      nlinarith
    have hsum_le : ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
          (sgn * (clippedEstVal (1 / η) s.x u o - dotProd u s.x) - η) ^ 2 ≤
        2 * (∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
          (clippedEstVal (1 / η) s.x u o) ^ 2) + 2 * (sgn * dotProd u s.x + η) ^ 2 := by
      refine (Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
        (show (sgn * (clippedEstVal (1 / η) s.x u o - dotProd u s.x) - η) ^ 2 ≤
            2 * (clippedEstVal (1 / η) s.x u o) ^ 2 + 2 * (sgn * dotProd u s.x + η) ^ 2 by
          set c := clippedEstVal (1 / η) s.x u o
          have : (sgn * c) ^ 2 = c ^ 2 := by rw [mul_pow, hsgn_sq, one_mul]
          nlinarith [sq_nonneg (sgn * c + (sgn * dotProd u s.x + η))])
        ENNReal.toReal_nonneg).trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_distL2_toReal s.x s.hx,
        one_mul, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

private lemma mgf_nonneg_sub_le {α : Type*} [Fintype α] (w Z : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {lam c B : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (hB1 : 1 ≤ B) (hlamB : lam * c * B ≤ 1 / 2) (hZ0 : ∀ a, 0 ≤ Z a) (hZB : ∀ a, Z a ≤ B)
    (hZm : ∑ a, w a * Z a ≤ 1) :
    ∑ a, w a * Real.exp (lam * (c * Z a - c)) ≤ Real.exp (lam ^ 2 * (2 * c ^ 2 * B)) := by
  refine mgf_le_exp_of_bounds Finset.univ w (fun a ↦ c * Z a - c) (fun a _ ↦ hw0 a) hw1 hlam
    (fun a _ ↦ by
      have := mul_le_mul_of_nonneg_left (hZB a) (mul_nonneg hlam.le hc)
      linarith [mul_nonneg hlam.le hc])
    ?_ ?_
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    have : ∑ a, w a * (c * Z a) = c * ∑ a, w a * Z a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [mul_le_mul_of_nonneg_left hZm hc]
  · have hstep : ∑ a, w a * (c * Z a - c) ^ 2 ≤ ∑ a, w a * (c ^ 2 * B * Z a + c ^ 2) :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
        have hZa := hZ0 a; have hZBa := hZB a; have hsq : (Z a) ^ 2 ≤ B * Z a := by nlinarith
        nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left hsq (sq_nonneg c)]) (hw0 a)
    have hrew : ∑ a, w a * (c ^ 2 * B * Z a + c ^ 2) = c ^ 2 * B * (∑ a, w a * Z a) + c ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew] at hstep
    nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left hZm (show 0 ≤ c ^ 2 * B by positivity)]

private lemma mgf_mean_sub_le_of_abs_le {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {lam c : ℝ} (hlam : 0 < lam) (_hc : 0 ≤ c)
    (hlc : 2 * lam * c ≤ 1 / 2) (hX : ∀ a, |X a| ≤ c) :
    let μ := ∑ a, w a * X a
    ∑ a, w a * Real.exp (lam * (μ - X a)) ≤ 1 + lam ^ 2 * ∑ a, w a * (X a) ^ 2 := by
  intro μ
  have hμ_le : μ ≤ c := (Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (abs_le.mp (hX a)).2 (hw0 a)).trans_eq
      (by rw [← Finset.sum_mul, hw1, one_mul])
  have hmean : ∑ a, w a * (μ - X a) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]; dsimp [μ]; ring
  have hvar : ∑ a, w a * (μ - X a) ^ 2 = (∑ a, w a * (X a) ^ 2) - μ ^ 2 := by
    simp_rw [show ∀ a, w a * (μ - X a) ^ 2 = w a * μ ^ 2 - 2 * μ * (w a * X a) + w a * (X a) ^ 2
      from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
      ← Finset.mul_sum]; dsimp [μ]; ring
  have h1 : ∑ a, w a * Real.exp (lam * (μ - X a)) ≤
      ∑ a, w a * (1 + lam * (μ - X a) + lam ^ 2 * (μ - X a) ^ 2) :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
      have ha := (abs_le.mp (hX a)).1
      have hub : lam * (μ - X a) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (show μ - X a ≤ 2 * c by linarith) hlam.le).trans
          (by linarith [show lam * (2 * c) = 2 * lam * c by ring])
      have hexp := Real.exp_le_one_add_add_sq_div_of_le hub (by norm_num) (by norm_num)
      have hrew : (lam * (μ - X a)) ^ 2 / (2 * (1 - 1 / 2 / 3)) =
          (3 / 5 : ℝ) * (lam ^ 2 * (μ - X a) ^ 2) := by ring
      have : 0 ≤ lam ^ 2 * (μ - X a) ^ 2 := by positivity
      linarith) (hw0 a)
  have h2 : ∑ a, w a * (1 + lam * (μ - X a) + lam ^ 2 * (μ - X a) ^ 2) =
      1 + lam ^ 2 * ((∑ a, w a * (X a) ^ 2) - μ ^ 2) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hw1]
    rw [show ∑ a, w a * (lam * (μ - X a)) = lam * ∑ a, w a * (μ - X a) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hmean, mul_zero,
      add_zero, show ∑ a, w a * (lam ^ 2 * (μ - X a) ^ 2) = lam ^ 2 * ∑ a, w a * (μ - X a) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hvar]
  have : 0 ≤ lam ^ 2 * μ ^ 2 := by positivity
  linarith

private lemma treeProb_clipped_sq_le {m n : ℕ} {η : ℝ} (hη : 0 < η)
    (v' : Fin n → ℝ) (v : Fin m → Fin n → ℝ) (s : MinimaxState n)
    (hs : ValidMinimaxState (m := m) s) (o : Option (Fin n)) :
    ∑ j : Fin m, treeProb s.tree j * (clippedEstVal (1 / η) s.x (v' + v j) o) ^ 2 ≤ (1 / η) ^ 2 :=
  (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    ((sq_abs (clippedEstVal (1 / η) s.x (v' + v j) o)).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _)
        (abs_clippedEstVal_le (one_div_nonneg.mpr hη.le) s.x (v' + v j) o) 2))
    (treeProb_nonneg s.tree j)).trans_eq
    (by rw [← Finset.sum_mul, sum_treeProb_eq_one s hs, one_mul])

private lemma augMinimaxStep_mgf_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v' : Fin n → ℝ} (hv' : vecL2Norm v' ≤ 1 / 2)
    {v : Fin m → Fin n → ℝ} (hv : ∀ j, vecL2Norm (v j) ≤ 1 / 2)
    (k : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (idx : BadEventIdx m) :
    let η := minimaxEta ε; let L := minimaxLogFactor m n; let T := minimaxSteps m n ε
    ∃ (lam μ : ℝ), 0 < lam ∧
      (∀ s, ValidMinimaxState (m := m) s →
        pmfExpect (augMinimaxStep hm hn v' v k η (stepError v' v η idx) s).dist
          (PMF.support_map _ _ ▸ (minimaxStep_support_finite hm hn v' v k η s).image _)
          (fun q ↦ Real.exp (lam * q.2)) ≤ Real.exp μ) ∧
      (L : ℝ) ≤ lam * stepThreshold ε η T idx - (T : ℝ) * μ := by
  intro η L T
  have hE_ge1 : (1 : ℝ) ≤ (minimaxInvEps ε : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (inv_pos.mpr hε.1)
  have hη_pos : 0 < η := by dsimp [η, minimaxEta]; positivity
  have hη_le : η ≤ 1 / 2000 := by
    dsimp [η, minimaxEta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc_pos : 0 < 1 / η := one_div_pos.mpr hη_pos
  have hB1 : (1 : ℝ) ≤ (1 / η) ^ 2 := by
    have : 1 ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    nlinarith
  have hu_norm : ∀ j : Fin m, vecL2Norm (v' + v j) ≤ 1 := fun j ↦
    (vecL2Norm_add_le v' (v j)).trans (by linarith [hv', hv j])
  have hE_pos : (0 : ℝ) < (minimaxInvEps ε : ℝ) := by linarith
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have h1E : (1 : ℝ) ≤ ε * (minimaxInvEps ε : ℝ) :=
    (mul_inv_cancel₀ hε.1.ne').symm.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.1.le)
  have hT_cast : (T : ℝ) = (20000000 : ℝ) * (minimaxInvEps ε : ℝ) ^ 2 * (L : ℝ) := by
    dsimp [T, minimaxSteps]; push_cast; ring
  have hmargin1 : (L : ℝ) ≤ (η / 4) * ((ε / 10) * (T : ℝ)) - (T : ℝ) * (5 * (η / 4) ^ 2) := by
    rw [hT_cast]; dsimp [η, minimaxEta]
    rw [show 1 / (2000 * (minimaxInvEps ε : ℝ)) / 4 *
          (ε / 10 * ((20000000 : ℝ) * (minimaxInvEps ε : ℝ) ^ 2 * (L : ℝ))) -
        (20000000 : ℝ) * (minimaxInvEps ε : ℝ) ^ 2 * (L : ℝ) *
          (5 * (1 / (2000 * (minimaxInvEps ε : ℝ)) / 4) ^ 2) =
        (250 * (ε * (minimaxInvEps ε : ℝ)) - 25 / 16) * (L : ℝ) by
      field_simp [hE_pos.ne']; ring]; nlinarith
  have haug_exp : ∀ (lam : ℝ) (s : MinimaxState n), ValidMinimaxState (m := m) s →
      pmfExpect (augMinimaxStep hm hn v' v k η (stepError v' v η idx) s).dist
        (PMF.support_map _ _ ▸ (minimaxStep_support_finite hm hn v' v k η s).image _)
        (fun q ↦ Real.exp (lam * q.2)) =
      ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
        (∑ j : Fin m, treeProb s.tree j * Real.exp (lam * stepError v' v η idx (s, (o, j)))) :=
    fun lam s hs ↦ (pmfExpect_map _ (minimaxStep_support_finite hm hn v' v k η s) _ _).trans
      (pmfExpect_minimaxStep hm hn v' v k η s hs
        (fun o j ↦ Real.exp (lam * stepError v' v η idx (s, (o, j)))))
  have hswap_sq : ∀ s : MinimaxState n, ValidMinimaxState (m := m) s →
      ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
        (∑ j : Fin m, treeProb s.tree j * (clippedEstVal (1 / η) s.x (v' + v j) o) ^ 2) ≤ 1 :=
    fun s hs ↦ by
      rw [show ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
          (∑ j : Fin m, treeProb s.tree j * (clippedEstVal (1 / η) s.x (v' + v j) o) ^ 2) =
        ∑ j : Fin m, treeProb s.tree j * (∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
          (clippedEstVal (1 / η) s.x (v' + v j) o) ^ 2) by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (sum_distL2_clippedEstVal_sq_le_one hc_pos.le s.x (v' + v j) s.hx (hu_norm j))
        (treeProb_nonneg s.tree j)).trans_eq
        (by rw [← Finset.sum_mul, sum_treeProb_eq_one s hs, one_mul])
  rcases idx with jStar | jStar | ⟨i3, hi3⟩
  · refine ⟨η / 4, 5 * (η / 4) ^ 2, by positivity, fun s hs ↦ ?_, hmargin1⟩
    rw [haug_exp _ s hs]
    simp only [stepError, ← Finset.sum_mul, sum_treeProb_eq_one s hs, one_mul]
    simp_rw [show ∀ o, Real.exp ((η / 4) *
        (dotProd (v' + v jStar) s.x - clippedEstVal (1 / η) s.x (v' + v jStar) o - η)) =
      Real.exp ((η / 4) * ((-1 : ℝ) * (clippedEstVal (1 / η) s.x (v' + v jStar) o -
        dotProd (v' + v jStar) s.x) - η)) from fun _ ↦ by congr 2; ring]
    exact exp_clipped_sub_dot_le hη_pos hη_le s (hu_norm jStar) (-1) (by norm_num)
  · refine ⟨η ^ 2 / 2, η ^ 2 / 2, by positivity, fun s hs ↦ ?_, ?_⟩
    · rw [haug_exp _ s hs]
      simp only [stepError, ← Finset.sum_mul, sum_treeProb_eq_one s hs, one_mul]
      have hmgf := mgf_nonneg_sub_le (fun o ↦ (distL2 s.x s.hx o).toReal)
        (fun o ↦ (clippedEstVal (1 / η) s.x (v' + v jStar) o) ^ 2)
        (fun _ ↦ ENNReal.toReal_nonneg) (sum_distL2_toReal s.x s.hx)
        (lam := η ^ 2 / 2) (c := 1) (B := (1 / η) ^ 2) (by positivity) zero_le_one hB1
        (by field_simp [hη_pos.ne']; norm_num) (fun _ ↦ sq_nonneg _)
        (fun o ↦ (sq_abs (clippedEstVal (1 / η) s.x (v' + v jStar) o)).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _)
            (abs_clippedEstVal_le hc_pos.le s.x (v' + v jStar) o) 2))
        (sum_distL2_clippedEstVal_sq_le_one hc_pos.le s.x (v' + v jStar) s.hx (hu_norm jStar))
      simp_rw [one_mul] at hmgf; exact hmgf.trans_eq (by congr 1; field_simp [hη_pos.ne'])
    · dsimp [stepThreshold]; rw [hT_cast]; dsimp [η, minimaxEta]
      rw [show (1 / (2000 * (minimaxInvEps ε : ℝ))) ^ 2 / 2 *
            (ε / (1280 * (1 / (2000 * (minimaxInvEps ε : ℝ)))) *
              ((20000000 : ℝ) * (minimaxInvEps ε : ℝ) ^ 2 * (L : ℝ))) -
          (20000000 : ℝ) * (minimaxInvEps ε : ℝ) ^ 2 * (L : ℝ) *
            ((1 / (2000 * (minimaxInvEps ε : ℝ))) ^ 2 / 2) =
          ((125 / 32) * (ε * (minimaxInvEps ε : ℝ)) - 5 / 2) * (L : ℝ) by
        field_simp [hE_pos.ne']; ring]; nlinarith
  · interval_cases i3
    · refine ⟨η / 4, (η / 4) ^ 2, by positivity, fun s hs ↦ ?_,
        hmargin1.trans (by dsimp [stepThreshold]; nlinarith [sq_nonneg η])⟩
      rw [haug_exp _ s hs]
      have htot : ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
            ∑ j : Fin m, treeProb s.tree j * Real.exp ((η / 4) *
              stepError v' v η (Sum.inr (Sum.inr ⟨0, hi3⟩)) (s, (o, j))) ≤
          1 + (η / 4) ^ 2 * ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
            ∑ j : Fin m, treeProb s.tree j * (clippedEstVal (1 / η) s.x (v' + v j) o) ^ 2 := by
        refine (Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (mgf_mean_sub_le_of_abs_le
          (treeProb s.tree) (fun j ↦ clippedEstVal (1 / η) s.x (v' + v j) o)
          (treeProb_nonneg s.tree) (sum_treeProb_eq_one s hs) (lam := η / 4) (c := 1 / η)
          (by positivity) hc_pos.le (by field_simp [hη_pos.ne']; norm_num)
          (fun j ↦ abs_clippedEstVal_le hc_pos.le s.x (v' + v j) o))
          ENNReal.toReal_nonneg).trans_eq ?_
        simp only [mul_add, mul_one, Finset.sum_add_distrib, sum_distL2_toReal s.x s.hx]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hvar_b := mul_le_mul_of_nonneg_left (hswap_sq s hs) (sq_nonneg (η / 4))
      linarith [Real.add_one_le_exp ((η / 4) ^ 2)]
    · refine ⟨η / 4, 5 * (η / 4) ^ 2, by positivity, fun s hs ↦ ?_, hmargin1⟩
      rw [haug_exp _ s hs]
      have hswap : ∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal *
            (∑ j : Fin m, treeProb s.tree j *
              Real.exp ((η / 4) * stepError v' v η (Sum.inr (Sum.inr ⟨1, hi3⟩)) (s, (o, j)))) =
          ∑ j : Fin m, treeProb s.tree j *
            (∑ o : Option (Fin n), (distL2 s.x s.hx o).toReal * Real.exp ((η / 4) * ((1 : ℝ) *
              (clippedEstVal (1 / η) s.x (v' + v j) o - dotProd (v' + v j) s.x) - η))) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun o _ ↦ by
          dsimp [stepError]; ring
      rw [hswap]
      exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (exp_clipped_sub_dot_le hη_pos hη_le s (hu_norm j) 1 (by norm_num))
        (treeProb_nonneg s.tree j)).trans_eq
        (by rw [← Finset.sum_mul, sum_treeProb_eq_one s hs, one_mul])
    · refine ⟨1 / 14, η ^ 2 / 2, by norm_num, fun s hs ↦ ?_, ?_⟩
      · rw [haug_exp _ s hs]
        simp only [stepError, ← Finset.sum_mul, sum_treeProb_eq_one s hs, one_mul]
        exact (mgf_nonneg_sub_le (fun o ↦ (distL2 s.x s.hx o).toReal)
          (fun o ↦ ∑ j : Fin m, treeProb s.tree j * (clippedEstVal (1 / η) s.x (v' + v j) o) ^ 2)
          (fun _ ↦ ENNReal.toReal_nonneg) (sum_distL2_toReal s.x s.hx) (lam := 1 / 14)
          (c := 7 * η ^ 2) (B := (1 / η) ^ 2) (by norm_num) (by positivity) hB1
          (by field_simp [hη_pos.ne']; norm_num)
          (fun _ ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (treeProb_nonneg s.tree j) (sq_nonneg _))
          (fun o ↦ treeProb_clipped_sq_le hη_pos v' v s hs o) (hswap_sq s hs)).trans_eq
          (by congr 1; field_simp [hη_pos.ne']; ring)
      · dsimp [stepThreshold]; rw [hT_cast]; dsimp [η, minimaxEta]
        rw [show (1 / 14 : ℝ) * (ε / 10 * (1 / (2000 * (minimaxInvEps ε : ℝ))) *
              ((20000000 : ℝ) * (minimaxInvEps ε : ℝ) ^ 2 * (L : ℝ))) -
            (20000000 : ℝ) * (minimaxInvEps ε : ℝ) ^ 2 * (L : ℝ) *
              ((1 / (2000 * (minimaxInvEps ε : ℝ))) ^ 2 / 2) =
            ((500 / 7) * (ε * (minimaxInvEps ε : ℝ)) - 5 / 2) * (L : ℝ) by
          field_simp [hE_pos.ne']; ring]; nlinarith

private lemma ValidTrace.valid_init {m n : ℕ} {v' : Fin n → ℝ} {v : Fin m → Fin n → ℝ}
    {η : ℝ} {s0 : MinimaxState n} :
    ∀ {q : MinimaxState n × List (TraceEntry m n)},
      ValidTrace v' v η s0 q → ValidMinimaxState (m := m) s0
  | (_, []), h => by rw [ValidTrace] at h; exact h.2
  | (_, _ :: _), h => by rw [ValidTrace] at h; rw [← h.1]; exact h.2.1

private lemma abs_dotProd_lraStep_sub_le {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {x : Fin n → ℝ} (hx : ∀ j, |x j| ≤ 1 / √(n : ℝ))
    {w u : Fin n → ℝ} (hw : vecL2Norm w ≤ 1) (hu : vecL2Norm u ≤ 1) :
    |dotProd w (lraStep n η x u) - dotProd w x| ≤ η := by
  have hstep_sq : vecL2NormSq (lraStep n η x u - x) ≤ η ^ 2 * vecL2NormSq u := by
    simp only [vecL2NormSq_apply, Pi.sub_apply, lraStep_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpj := proj_pythagorean_real (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (hx j)
      (y := x j - η * u j)
    nlinarith [hpj]
  have hstep_norm : vecL2Norm (lraStep n η x u - x) ≤ η := by
    have hu_sq : vecL2NormSq u ≤ 1 := by
      have h := pow_le_pow_left₀ (vecL2Norm_nonneg u) hu 2
      rwa [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg u), one_pow] at h
    rw [vecL2Norm_apply]; conv_rhs => rw [← Real.sqrt_sq hη]
    exact Real.sqrt_le_sqrt (hstep_sq.trans (mul_le_of_le_one_right (sq_nonneg η) hu_sq))
  rw [show dotProd w (lraStep n η x u) - dotProd w x = dotProd w (lraStep n η x u - x) by
    simp only [dotProd_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]]
  exact (abs_dotProd_le_vecL2Norm w _).trans
    ((mul_le_mul hw hstep_norm (vecL2Norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma list_map_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun e ↦ f e - g e)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

private lemma deterministic_trace_fold {m n : ℕ} (hm : 1 ≤ m)
    {v' : Fin n → ℝ} {v : Fin m → Fin n → ℝ} (hu : ∀ j, vecL2Norm (v' + v j) ≤ 1)
    {η : ℝ} (hη_pos : 0 < η) :
    ∀ {sInit sFin : MinimaxState n} {l : List (TraceEntry m n)} {wInit : Fin m → ℝ},
      ValidTrace v' v η sInit (sFin, l) → (∀ j : Fin n, |sInit.x j| ≤ 1 / √(n : ℝ)) →
      (∀ j : Fin m, 0 < wInit j) →
      (∀ j : Fin m, treeProb sInit.tree j = wInit j / ∑ j' : Fin m, wInit j') →
      ∃ wFin : Fin m → ℝ,
        (∀ i : Fin n, |(sFin.sumX - sInit.sumX) i| ≤ (l.length : ℝ) * (1 / √(n : ℝ))) ∧
        (∀ jStar : Fin m, dotProd (v' + v jStar) (sFin.sumX - sInit.sumX) ≤
          (l.map fun e ↦ dotProd (v' + v jStar) e.1.x).sum + η * (l.length : ℝ)) ∧
        (∀ xStar : Fin n → ℝ, (∀ i, |xStar i| ≤ 1 / √(n : ℝ)) →
          η * ((l.map fun e ↦ dotProd (v' + v e.2.2) e.1.x).sum -
              (l.map fun e ↦ dotProd (v' + v e.2.2) xStar).sum) ≤
            (1 / 2) * (vecL2NormSq (xStar - sInit.x) - vecL2NormSq (xStar - sFin.x)) +
              (η ^ 2 / 2) * (l.length : ℝ)) ∧
        (∀ j : Fin m, 0 < wFin j) ∧
        (∀ j : Fin m,
          Real.exp (η * (l.map (fun e ↦ clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1)).sum -
            128 * η ^ 2 *
              (l.map (fun e ↦ (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2)).sum) *
            wInit j ≤ wFin j) ∧
        ∑ j : Fin m, wFin j ≤ (∑ j : Fin m, wInit j) *
          Real.exp (η * (l.map (fun e ↦ ∑ j : Fin m, treeProb e.1.tree j *
              clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1)).sum +
            (l.map (fun e ↦ 7 * η ^ 2 * ∑ j : Fin m, treeProb e.1.tree j *
              (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2)).sum)
  | _, _, [], wInit, hvt, _, hw_pos, _ => by
    simp only [ValidTrace] at hvt; rcases hvt with ⟨rfl, _⟩
    exact ⟨wInit, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, hw_pos,
      fun _ ↦ by simp, by simp⟩
  | sInit, sFin, (s, step) :: rest, wInit, hvt, hx0, hw_pos, hprob0 => by
    have hc_pos : 0 < 1 / η := one_div_pos.mpr hη_pos
    simp only [ValidTrace] at hvt; rcases hvt with ⟨rfl, hs, s1, hs1x, hs1sum, hs1w, hvt_rest⟩
    have hs1 : ValidMinimaxState (m := m) s1 := hvt_rest.valid_init
    have hx1 : ∀ j : Fin n, |s1.x j| ≤ 1 / √(n : ℝ) := by
      rw [hs1x, lraStep_def]; exact abs_lraProj_le n _
    let w1 : Fin m → ℝ := fun j ↦
      wInit j * quadFactor η (clippedEstVal (1 / η) s.x (v' + v j) step.1)
    have hw1_pos : ∀ j : Fin m, 0 < w1 j :=
      fun j ↦ mul_pos (hw_pos j) (quadFactor_pos_of_clipped (η := η) s.x (v' + v j) step.1)
    have hprob1 : ∀ j : Fin m, treeProb s1.tree j = w1 j / ∑ j' : Fin m, w1 j' := by
      let W0 : ℝ := ∑ j' : Fin m, wInit j'
      have hW0_pos : 0 < W0 := Finset.sum_pos (fun j _ ↦ hw_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      let denom : ℝ := quadFactor η (clippedEstVal (1 / η) s.x v' step.1)
      have hdenom_pos : 0 < denom := quadFactor_pos_of_clipped (η := η) s.x v' step.1
      have htot0 : (0 : ℝ) < (s.tree.totalWeight : ℝ) := NNReal.coe_pos.mpr hs.2.2.1
      have htot1 : (0 : ℝ) < (s1.tree.totalWeight : ℝ) := NNReal.coe_pos.mpr hs1.2.2.1
      let c : ℝ := ((s.tree.totalWeight : ℝ) / (denom * W0)) / (s1.tree.totalWeight : ℝ)
      have hrel : ∀ j : Fin m, treeProb s1.tree j = c * w1 j := fun j ↦ by
        have hp0 := hprob0 j; dsimp [treeProb] at hp0 ⊢
        have hw0j : (s.tree.weight j.1 : ℝ) = ((s.tree.totalWeight : ℝ) / W0) * wInit j := by
          rw [div_eq_div_iff htot0.ne' hW0_pos.ne'] at hp0
          rw [div_mul_eq_mul_div, eq_div_iff hW0_pos.ne']; linarith
        rw [hs1w j, hw0j]; dsimp [c, denom, w1]
        field_simp [htot1.ne', hdenom_pos.ne', hW0_pos.ne']
      have hsum1 : 1 = c * ∑ j' : Fin m, w1 j' := by
        rw [← sum_treeProb_eq_one s1 hs1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hrel j
      intro j; rw [hrel j, div_eq_mul_inv, mul_comm]; congr 1
      exact eq_inv_of_mul_eq_one_left hsum1.symm
    obtain ⟨wFin, hsumX_rest, hstep_rest, homd_rest, hwfin_pos, hwfin_lb, hwfin_ub⟩ :=
      deterministic_trace_fold hm hu hη_pos hvt_rest hx1 hw1_pos hprob1
    refine ⟨wFin, fun i ↦ ?_, fun jStar ↦ ?_, fun xStar hxStar ↦ ?_, hwfin_pos, fun j ↦ ?_, ?_⟩
    · have hdecomp : (sFin.sumX - s.sumX) i = s1.x i + (sFin.sumX - s1.sumX) i := by
        simp only [Pi.sub_apply, hs1sum, Pi.add_apply]; ring
      rw [hdecomp, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact ((abs_add_le _ _).trans (add_le_add (hx1 i) (hsumX_rest i))).trans_eq (add_comm _ _)
    · have hdot_decomp : dotProd (v' + v jStar) (sFin.sumX - s.sumX) =
          dotProd (v' + v jStar) s1.x + dotProd (v' + v jStar) (sFin.sumX - s1.sumX) := by
        simp only [dotProd_apply, Pi.sub_apply, hs1sum, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1 : dotProd (v' + v jStar) s1.x ≤ dotProd (v' + v jStar) s.x + η := by
        have hd := abs_le.mp (hs1x ▸ abs_dotProd_lraStep_sub_le hη_pos.le hx0 (hu jStar)
          (hu step.2)); linarith
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hstep_rest jStar]
    · have h1 := lraStep_one_step_aux (η := η) hxStar s.x (v' + v step.2); rw [← hs1x] at h1
      have hnorm_u : vecL2NormSq (v' + v step.2) ≤ 1 := by
        have h := pow_le_pow_left₀ (vecL2Norm_nonneg _) (hu step.2) 2
        rwa [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg _), one_pow] at h
      have h2 : η ^ 2 / 2 * vecL2NormSq (v' + v step.2) ≤ η ^ 2 / 2 :=
        mul_le_of_le_one_right (div_nonneg (sq_nonneg η) zero_le_two) hnorm_u
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [homd_rest xStar hxStar]
    · simp only [List.map_cons, List.sum_cons]
      have hclip : |η * clippedEstVal (1 / η) s.x (v' + v j) step.1| ≤ 1 := by
        rw [abs_mul, abs_of_pos hη_pos]
        exact (mul_le_mul_of_nonneg_left (abs_clippedEstVal_le hc_pos.le _ _ _)
          hη_pos.le).trans_eq (mul_one_div_cancel hη_pos.ne')
      rw [show η * (clippedEstVal (1 / η) s.x (v' + v j) step.1 +
            (rest.map (fun e ↦ clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1)).sum) -
          128 * η ^ 2 * ((clippedEstVal (1 / η) s.x (v' + v j) step.1) ^ 2 +
            (rest.map (fun e ↦ (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2)).sum) =
          (η * clippedEstVal (1 / η) s.x (v' + v j) step.1 -
            128 * η ^ 2 * (clippedEstVal (1 / η) s.x (v' + v j) step.1) ^ 2) +
          (η * (rest.map (fun e ↦ clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1)).sum -
            128 * η ^ 2 * (rest.map (fun e ↦
              (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2)).sum) by ring,
        Real.exp_add, mul_assoc]
      exact ((mul_le_mul_of_nonneg_right (exp_le_quadFactor hclip)
        (mul_nonneg (Real.exp_pos _).le (hw_pos j).le)).trans_eq
        (by dsimp [w1]; ring)).trans (hwfin_lb j)
    · simp only [List.map_cons, List.sum_cons]; set W0 : ℝ := ∑ j : Fin m, wInit j
      have hW0_pos : 0 < W0 := Finset.sum_pos (fun j _ ↦ hw_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      set m1 : ℝ := ∑ j : Fin m, treeProb s.tree j * clippedEstVal (1 / η) s.x (v' + v j) step.1
      set m2 : ℝ := ∑ j : Fin m, treeProb s.tree j *
        (clippedEstVal (1 / η) s.x (v' + v j) step.1) ^ 2
      have hm2_nn : 0 ≤ m2 := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (treeProb_nonneg s.tree j) (sq_nonneg _)
      have hsum_w1 : ∑ j : Fin m, w1 j ≤ W0 * Real.exp (η * m1 + 7 * η ^ 2 * m2) := by
        have hw1_id : ∑ j : Fin m, w1 j = W0 * (1 + η * m1 + η ^ 2 * m2) := by
          have hw1_rew : ∀ j : Fin m, w1 j = W0 * (treeProb s.tree j *
              quadFactor η (clippedEstVal (1 / η) s.x (v' + v j) step.1)) := fun j ↦ by
            have hp0 : treeProb s.tree j = wInit j / W0 := hprob0 j
            rw [hp0]; dsimp [w1]; field_simp [hW0_pos.ne']
          simp_rw [hw1_rew, ← Finset.mul_sum]; congr 1; dsimp [quadFactor, m1, m2]
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_one,
            sum_treeProb_eq_one s hs]
          congr 1; · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hw1_id]; exact mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (η * m1 + 7 * η ^ 2 * m2),
            mul_nonneg (sq_nonneg η) hm2_nn]) hW0_pos.le
      rw [show η * (m1 + (rest.map (fun e ↦ ∑ j : Fin m, treeProb e.1.tree j *
            clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1)).sum) +
          (7 * η ^ 2 * m2 + (rest.map (fun e ↦ 7 * η ^ 2 * ∑ j : Fin m, treeProb e.1.tree j *
            (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2)).sum) =
          (η * m1 + 7 * η ^ 2 * m2) + (η * (rest.map (fun e ↦ ∑ j : Fin m, treeProb e.1.tree j *
            clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1)).sum +
            (rest.map (fun e ↦ 7 * η ^ 2 * ∑ j : Fin m, treeProb e.1.tree j *
              (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2)).sum) by ring, Real.exp_add]
      exact hwfin_ub.trans ((mul_le_mul_of_nonneg_right hsum_w1 (Real.exp_pos _).le).trans_eq
        (mul_assoc _ _ _))

private lemma deterministic_trace_optimality {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v' : Fin n → ℝ} (hv' : vecL2Norm v' ≤ 1 / 2)
    {v : Fin m → Fin n → ℝ} (hv : ∀ j, vecL2Norm (v j) ≤ 1 / 2)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {sEnd : MinimaxState n} {tr : List (TraceEntry m n)}
    (htr : ValidTrace v' v (minimaxEta ε) ⟨0, by simp, SumTree.init m (fun _ ↦ 1), 0⟩ (sEnd, tr))
    (hlen : tr.length = minimaxSteps m n ε)
    (hgood : ∀ idx : BadEventIdx m,
      (tr.map (stepError v' v (minimaxEta ε) idx)).sum <
        stepThreshold ε (minimaxEta ε) (minimaxSteps m n ε) idx) :
    (∀ i : Fin n, |((1 / (minimaxSteps m n ε : ℝ)) • sEnd.sumX) i| ≤ 1 / √(n : ℝ)) ∧
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun j ↦ dotProd (v' + v j) ((1 / (minimaxSteps m n ε : ℝ)) • sEnd.sumX)) ≤
        ε + sInf ((fun x ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j ↦ dotProd (v' + v j) x)) '' {x : Fin n → ℝ | ∀ i, |x i| ≤ 1 / √(n : ℝ)}) := by
  set T := minimaxSteps m n ε; set η := minimaxEta ε; set L := minimaxLogFactor m n
  have hE_ge1 : (1 : ℝ) ≤ (minimaxInvEps ε : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (inv_pos.mpr hε.1)
  have hE_pos : (0 : ℝ) < (minimaxInvEps ε : ℝ) := by linarith
  have hη_pos : 0 < η := by dsimp [η, minimaxEta]; positivity
  have h1E : (1 : ℝ) ≤ ε * (minimaxInvEps ε : ℝ) :=
    (mul_inv_cancel₀ hε.1.ne').symm.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.1.le)
  have hη_eps : η ≤ ε / 2000 := by
    dsimp [η, minimaxEta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hL_ge5 : 5 ≤ L := by dsimp [L, minimaxLogFactor]; omega
  have hT_ge1 : 1 ≤ T := by
    have : 1 ≤ minimaxInvEps ε := Nat.ceil_pos.mpr (inv_pos.mpr hε.1)
    dsimp [T, minimaxSteps]; nlinarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_norm : ∀ j : Fin m, vecL2Norm (v' + v j) ≤ 1 := fun j ↦
    (vecL2Norm_add_le v' (v j)).trans (by linarith [hv', hv j])
  let s0 : MinimaxState n := ⟨0, by simp, SumTree.init m (fun _ ↦ 1), 0⟩
  have hprob_init : ∀ j : Fin m,
      treeProb s0.tree j = (1 : ℝ) / ∑ _j' : Fin m, (1 : ℝ) := fun j ↦ by
    have hsum := SumTree.sum_weight_eq_totalWeight
      (SumTree.init_wellFormed m (fun _ : Fin m ↦ (1 : ℝ≥0)))
    rw [SumTree.init_size hm] at hsum
    have htot : (s0.tree.totalWeight : ℝ) = (m : ℝ) := by
      dsimp [s0]; rw [← hsum, NNReal.coe_sum]
      calc ∑ x ∈ Finset.range m, ((SumTree.init m (fun _ : Fin m ↦ (1 : ℝ≥0))).weight x : ℝ)
          = ∑ _x ∈ Finset.range m, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
              rw [show i = (⟨i, Finset.mem_range.mp hi⟩ : Fin m).1 from rfl,
                SumTree.init_weight]; simp
        _ = (m : ℝ) := by simp
    dsimp [treeProb]; rw [htot]; simp [s0, SumTree.init_weight]
  obtain ⟨wFin, hsumX_abs, hstep_dot, homd_tr, hwfin_pos, hwfin_lb, hwfin_ub⟩ :=
    deterministic_trace_fold hm hu_norm hη_pos (wInit := fun _ ↦ 1) htr (fun _ ↦ by simp)
      (fun _ ↦ zero_lt_one) hprob_init
  simp only [hlen, sub_zero] at hsumX_abs hstep_dot homd_tr
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos),
      one_div, inv_mul_le_iff₀ hT_pos]; linarith [hsumX_abs i]
  · rw [← sub_le_iff_le_add']; refine le_csInf ⟨_, 0, fun _ ↦ by simp, rfl⟩ ?_
    rintro _ ⟨xStar, hxStar, rfl⟩; rw [sub_le_iff_le_add']
    refine Finset.sup'_le _ _ fun jStar _ ↦ ?_
    set OPT : ℝ :=
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ dotProd (v' + v j) xStar)
    have hlogm : Real.log (m : ℝ) ≤ (L : ℝ) := by
      have hm_lt : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 (m + n + 2) + 1) := by
        exact_mod_cast (show m ≤ 2 ^ (Nat.log2 (m + n + 2) + 1) by
          have : m + n + 2 < 2 ^ (Nat.log2 (m + n + 2) + 1) := Nat.lt_log2_self; omega)
      refine (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm_lt).trans ?_
      rw [Real.log_pow]
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      exact (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans
        (by dsimp [L, minimaxLogFactor]; push_cast; linarith)
    have hηT : η * (T : ℝ) = (10000 : ℝ) * (minimaxInvEps ε : ℝ) * (L : ℝ) := by
      dsimp [η, minimaxEta, T, minimaxSteps]; push_cast; field_simp [hE_pos.ne']; ring
    have hmap_const : ∀ c : ℝ, (tr.map (fun _ ↦ c)).sum = c * (T : ℝ) :=
      fun _ ↦ by simp [hlen, mul_comm]
    set S_x_s : ℝ := (tr.map fun e ↦ dotProd (v' + v e.2.2) e.1.x).sum
    set S_est : ℝ := (tr.map fun e ↦ clippedEstVal (1 / η) e.1.x (v' + v jStar) e.2.1).sum
    set S_sq : ℝ := (tr.map fun e ↦ (clippedEstVal (1 / η) e.1.x (v' + v jStar) e.2.1) ^ 2).sum
    set S_mix : ℝ := (tr.map fun e ↦ ∑ j : Fin m, treeProb e.1.tree j *
      clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1).sum
    set S_7sq : ℝ := (tr.map fun e ↦ 7 * η ^ 2 * ∑ j : Fin m, treeProb e.1.tree j *
      (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2).sum
    set S_samp : ℝ := (tr.map fun e ↦ clippedEstVal (1 / η) e.1.x (v' + v e.2.2) e.2.1).sum
    have hpot : S_est - S_mix ≤ (Real.log (m : ℝ)) / η + 128 * η * S_sq + S_7sq / η := by
      have hchain : Real.exp (η * S_est - 128 * η ^ 2 * S_sq) ≤
          (m : ℝ) * Real.exp (η * S_mix + S_7sq) :=
        ((mul_one _).symm.trans_le (hwfin_lb jStar)).trans
          ((Finset.single_le_sum (fun j _ ↦ (hwfin_pos j).le) (Finset.mem_univ jStar)).trans
            (hwfin_ub.trans_eq (by simp)))
      have hlog := Real.log_le_log (Real.exp_pos _) hchain
      rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hη_pos.le
      rw [show (η * S_est - 128 * η ^ 2 * S_sq) / η =
            S_est - 128 * η * S_sq by field_simp [hη_pos.ne'],
          show (Real.log (m : ℝ) + (η * S_mix + S_7sq)) / η =
            (Real.log (m : ℝ)) / η + S_mix + S_7sq / η by field_simp [hη_pos.ne']; ring] at hdiv
      linarith
    have hdot_scale : (T : ℝ) * dotProd (v' + v jStar) ((1 / (T : ℝ)) • sEnd.sumX) =
        dotProd (v' + v jStar) sEnd.sumX := by
      simp only [dotProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hT_pos.ne']
    have hg0 : (T : ℝ) * dotProd (v' + v jStar) ((1 / (T : ℝ)) • sEnd.sumX) - S_est ≤
        (ε / 10 + 2 * η) * (T : ℝ) := by
      have h := hgood (Sum.inl jStar)
      change (tr.map fun e ↦ dotProd (v' + v jStar) e.1.x -
        clippedEstVal (1 / η) e.1.x (v' + v jStar) e.2.1 - η).sum < (ε / 10) * (T : ℝ) at h
      rw [list_map_sum_sub, list_map_sum_sub, hmap_const] at h
      have hstep := hstep_dot jStar; rw [hdot_scale]; linarith
    have hg1 : 128 * η * S_sq ≤ (128 * η + ε / 10) * (T : ℝ) := by
      have h := hgood (Sum.inr (Sum.inl jStar))
      change (tr.map fun e ↦ (clippedEstVal (1 / η) e.1.x (v' + v jStar) e.2.1) ^ 2 - 1).sum <
        (ε / (1280 * η)) * (T : ℝ) at h
      rw [list_map_sum_sub, hmap_const, one_mul] at h
      have hm := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 128 * η)
      rw [show 128 * η * (ε / (1280 * η) * (T : ℝ)) = (ε / 10) * (T : ℝ) by
        field_simp [hη_pos.ne']; ring] at hm; linarith
    have hg2 : S_mix - S_samp ≤ (ε / 10) * (T : ℝ) := by
      have h := hgood (Sum.inr (Sum.inr 0))
      change (tr.map fun e ↦ (∑ j : Fin m, treeProb e.1.tree j *
        clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) -
        clippedEstVal (1 / η) e.1.x (v' + v e.2.2) e.2.1).sum < (ε / 10) * (T : ℝ) at h
      rw [list_map_sum_sub] at h; exact h.le
    have hg3 : S_samp - S_x_s ≤ (ε / 10 + η) * (T : ℝ) := by
      have h := hgood (Sum.inr (Sum.inr 1))
      change (tr.map fun e ↦ clippedEstVal (1 / η) e.1.x (v' + v e.2.2) e.2.1 -
        dotProd (v' + v e.2.2) e.1.x - η).sum < (ε / 10) * (T : ℝ) at h
      rw [list_map_sum_sub, list_map_sum_sub, hmap_const] at h; linarith
    have hg4 : S_7sq / η ≤ (7 * η + ε / 10) * (T : ℝ) := by
      have h := hgood (Sum.inr (Sum.inr 2))
      change (tr.map fun e ↦ 7 * η ^ 2 * (∑ j : Fin m, treeProb e.1.tree j *
        (clippedEstVal (1 / η) e.1.x (v' + v j) e.2.1) ^ 2) - 7 * η ^ 2).sum <
        (ε / 10) * η * (T : ℝ) at h
      rw [list_map_sum_sub, hmap_const] at h
      have hd := div_le_div_of_nonneg_right h.le hη_pos.le
      rw [show (S_7sq - 7 * η ^ 2 * (T : ℝ)) / η = S_7sq / η - 7 * η * (T : ℝ) by
            field_simp [hη_pos.ne'],
          show ((ε / 10) * η * (T : ℝ)) / η = (ε / 10) * (T : ℝ) by
            field_simp [hη_pos.ne']] at hd; linarith
    have homd : S_x_s - (T : ℝ) * OPT ≤ 1 / (2 * η) + (η / 2) * (T : ℝ) := by
      have hopt_le : (tr.map fun e ↦ dotProd (v' + v e.2.2) xStar).sum ≤ (T : ℝ) * OPT := by
        have hl : ∀ l : List (TraceEntry m n),
            (l.map fun e ↦ dotProd (v' + v e.2.2) xStar).sum ≤ (l.length : ℝ) * OPT := by
          intro l; induction l with
          | nil => simp
          | cons e rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have hle := Finset.le_sup' (fun j ↦ dotProd (v' + v j) xStar) (Finset.mem_univ e.2.2)
            linarith
        exact hlen ▸ hl tr
      have hbound := homd_tr xStar hxStar
      have hxStar_sq := vecL2NormSq_le_one_of_abs_le_inv_sqrt hn hxStar
      have hsub_nn : 0 ≤ vecL2NormSq (xStar - sEnd.x) := vecL2NormSq_nonneg _
      have hmult : η * (S_x_s - (T : ℝ) * OPT) ≤ 1 / 2 + (η ^ 2 / 2) * (T : ℝ) := by
        have hopt' := mul_le_mul_of_nonneg_left hopt_le hη_pos.le; linarith
      have hdiv := div_le_div_of_nonneg_right hmult hη_pos.le
      rw [mul_div_cancel_left₀ _ hη_pos.ne',
        show (1 / 2 + (η ^ 2 / 2) * (T : ℝ)) / η = 1 / (2 * η) + (η / 2) * (T : ℝ) by
          field_simp [hη_pos.ne']] at hdiv; linarith
    have hlog_over_ηT : ((Real.log (m : ℝ)) / η + 1 / (2 * η)) / (T : ℝ) ≤ ε / 5000 := by
      have h5L : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge5
      have h1 : (Real.log (m : ℝ)) / η + 1 / (2 * η) ≤ (2 * (L : ℝ)) / η := by
        rw [show (Real.log (m : ℝ)) / η + 1 / (2 * η) = (Real.log (m : ℝ) + 1 / 2) / η by
          field_simp [hη_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hη_pos.le
      have h3 : (2 * (L : ℝ)) / (η * (T : ℝ)) ≤ ε / 5000 := by
        rw [hηT, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
      exact (div_le_div_of_nonneg_right h1 hT_pos.le).trans (by rw [div_div]; exact h3)
    have hsum_all : (T : ℝ) * (dotProd (v' + v jStar) ((1 / (T : ℝ)) • sEnd.sumX) - OPT) ≤
        (5 * (ε / 10) + (2 + 128 + 1 + 7 + 1 / 2) * η) * (T : ℝ) +
          ((Real.log (m : ℝ)) / η + 1 / (2 * η)) := by rw [mul_sub]; linarith
    have hdivT := div_le_div_of_nonneg_right hsum_all hT_pos.le
    rw [mul_div_cancel_left₀ _ hT_pos.ne', add_div, mul_div_cancel_right₀ _ hT_pos.ne'] at hdivT
    linarith [hε.1]

/-- **Proposition 5.1 (`prop:opt-actual`)**: With probability at least $1 - 1/n$,
`optimizeMinimax` outputs $x' \in [-1/\sqrt{n}, 1/\sqrt{n}]^n$ achieving $\varepsilon$-additive
minimax error. -/
theorem optimizeMinimax_prob_spec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v' : Fin n → ℝ} (hv' : vecL2Norm v' ≤ 1 / 2)
    {v : Fin m → Fin n → ℝ} (hv : ∀ j, vecL2Norm (v j) ≤ 1 / 2)
    (k : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    1 - 1 / (n : ℝ) ≤
      (optimizeMinimax hm hn v' v k ε).prob fun x' ↦
        (∀ i : Fin n, |x' i| ≤ 1 / √(n : ℝ)) ∧
          Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ dotProd (v' + v j) x') ≤
            ε + sInf ((fun x ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
              (fun j ↦ dotProd (v' + v j) x)) ''
                {x : Fin n → ℝ | ∀ i, |x i| ≤ 1 / √(n : ℝ)}) := by
  by_cases hn1 : n = 1
  · subst hn1; simp [RandAlg.prob_nonneg]
  have hn2 : 2 ≤ n := by omega
  let T := minimaxSteps m n ε; let η := minimaxEta ε; let L := minimaxLogFactor m n
  let s0 : MinimaxState n := ⟨0, by simp, SumTree.init m (fun _ ↦ 1), 0⟩
  let GoodOut : (Fin n → ℝ) → Prop := fun x' ↦
    (∀ i : Fin n, |x' i| ≤ 1 / √(n : ℝ)) ∧
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ dotProd (v' + v j) x') ≤
        ε + sInf ((fun x ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j ↦ dotProd (v' + v j) x)) '' {x : Fin n → ℝ | ∀ i, |x i| ≤ 1 / √(n : ℝ)})
  let GoodTrace : MinimaxState n × List (TraceEntry m n) → Prop := fun q ↦
    ValidTrace v' v η s0 q ∧ q.2.length = T ∧
      ∀ idx : BadEventIdx m, (q.2.map (stepError v' v η idx)).sum < stepThreshold ε η T idx
  have hprob_eq : (optimizeMinimax hm hn v' v k ε).prob GoodOut =
      (runTrace hm hn v' v k η T s0).prob (fun q ↦ GoodOut ((1 / (T : ℝ)) • q.1.sumX)) := by
    rw [RandAlg.prob_def, RandAlg.prob_def]
    simp only [optimizeMinimax, RandAlg.map_dist, PMF.map_id]
    rw [← runTrace_map_fst hm hn v' v k η T s0, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply]; rfl
  rw [hprob_eq]
  have hmono : (runTrace hm hn v' v k η T s0).prob GoodTrace ≤
      (runTrace hm hn v' v k η T s0).prob (fun q ↦ GoodOut ((1 / (T : ℝ)) • q.1.sumX)) :=
    RandAlg.prob_mono _ (fun q ⟨hvt, hlen, hgood⟩ ↦
      deterministic_trace_optimality hm hn hv' hv hε hvt hlen hgood)
  have hcompl : (runTrace hm hn v' v k η T s0).prob (fun q ↦ ¬ GoodTrace q) ≤
      (2 * (m : ℝ) + 3) * Real.exp (-(L : ℝ)) := by
    have hsub : ∀ q, ¬ GoodTrace q → (¬ (ValidTrace v' v η s0 q ∧ q.2.length = T)) ∨
        ∃ idx : BadEventIdx m,
          stepThreshold ε η T idx ≤ (q.2.map (stepError v' v η idx)).sum := by
      intro q hnot; by_cases hvt : ValidTrace v' v η s0 q ∧ q.2.length = T
      · right; have h2 : ¬ ∀ idx : BadEventIdx m,
            (q.2.map (stepError v' v η idx)).sum < stepThreshold ε η T idx :=
          fun h ↦ hnot ⟨hvt.1, hvt.2, h⟩
        push Not at h2; exact h2
      · exact Or.inl hvt
    have hbad_vt : (runTrace hm hn v' v k η T s0).prob
        (fun q ↦ ¬ (ValidTrace v' v η s0 q ∧ q.2.length = T)) = 0 := by
      rw [RandAlg.prob_def, PMF.toOuterMeasure_apply]
      rw [(tsum_congr fun q ↦ by
        by_cases hmem : ¬ (ValidTrace v' v η s0 q ∧ q.2.length = T)
        · rw [Set.indicator_of_mem hmem]; by_contra hne
          exact hmem (mem_support_runTrace hm hn v' v k η T s0 (validMinimaxState_init hm) q
            ((PMF.mem_support_iff _ _).mpr hne))
        · exact Set.indicator_of_notMem hmem _).trans tsum_zero, ENNReal.toReal_zero]
    refine (RandAlg.prob_mono _ hsub).trans ((RandAlg.prob_union_le _ _ _).trans ?_)
    refine (add_le_add hbad_vt.le (RandAlg.prob_exists_le_sum _ _)).trans ?_; rw [zero_add]
    refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (-(L : ℝ))) fun idx _ ↦ ?_).trans_eq ?_
    · obtain ⟨lam, μ, hlam, hmgf, hmargin⟩ := augMinimaxStep_mgf_le hm hn hv' hv k hε idx
      rw [show (runTrace hm hn v' v k η T s0).prob
            (fun q ↦ stepThreshold ε η T idx ≤ (q.2.map (stepError v' v η idx)).sum) =
          (runSteps (augMinimaxStep hm hn v' v k η (stepError v' v η idx)) T s0).prob
            (fun r ↦ stepThreshold ε η T idx ≤ r.2) by
        rw [RandAlg.prob_def, RandAlg.prob_def, ← runTrace_map_err hm hn v' v k η _ T s0,
          PMF.toOuterMeasure_map_apply]; rfl]
      exact (prob_runSteps_ge_le _ _ (ValidMinimaxState (m := m)) hlam
        (fun s hs p hp ↦ by
          rw [augMinimaxStep, RandAlg.map_dist, PMF.support_map, Set.mem_image] at hp
          rcases hp with ⟨p', hp', rfl⟩
          exact minimaxStep_preserves_valid hm hn v' v k η s hs hp')
        hmgf T s0 (validMinimaxState_init hm) (stepThreshold ε η T idx)).trans
        (Real.exp_le_exp.mpr (by linarith))
    · rw [Finset.sum_const, Finset.card_univ,
        show Fintype.card (BadEventIdx m) = 2 * m + 3 by dsimp [BadEventIdx]; simp; omega,
        nsmul_eq_mul]; push_cast; ring
  have hunion_le : (2 * (m : ℝ) + 3) * Real.exp (-(L : ℝ)) ≤ 1 / (n : ℝ) := by
    have hpow : (8 : ℝ) * ((m + n + 2 : ℕ) : ℝ) ^ 2 ≤ Real.exp (L : ℝ) := by
      have h2L : 8 * (m + n + 2) ^ 2 ≤ 2 ^ L := by
        have hsq := Nat.pow_le_pow_left
          (Nat.lt_log2_self : m + n + 2 < 2 ^ (Nat.log2 (m + n + 2) + 1)).le 2
        have hrew : 2 ^ L = 8 * (2 ^ (Nat.log2 (m + n + 2) + 1)) ^ 2 := by
          dsimp [L, minimaxLogFactor]; rw [pow_add, ← pow_mul]; ring
        omega
      exact ((by exact_mod_cast h2L : _ ≤ (2 : ℝ) ^ L).trans
        (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_lt_exp one_ne_zero]) L)).trans_eq
        ((Real.exp_nat_mul 1 L).symm.trans (by simp))
    have hexp_neg : Real.exp (-(L : ℝ)) ≤ 1 / ((8 : ℝ) * ((m + n + 2 : ℕ) : ℝ) ^ 2) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hpow
    have hnum : (2 * (m : ℝ) + 3) * (n : ℝ) ≤ 8 * ((m + n + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm,
        show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : (0 : ℝ) < 8 * ((m + n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hexp_neg (by positivity)).trans
      (by rw [mul_one_div, div_le_div_iff₀ hden_pos hn_pos]; linarith)
  linarith [(RandAlg.prob_compl (runTrace hm hn v' v k η T s0) GoodTrace).symm]

/-- **Proposition 5.1 (`prop:opt-actual`)**: Combined worst-case operation count and
high-probability $\varepsilon$-additive minimax optimality of `optimizeMinimax` under column
sparsity `k`. -/
theorem optimizeMinimax_spec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v' : Fin n → ℝ} (hv' : vecL2Norm v' ≤ 1 / 2)
    {v : Fin m → Fin n → ℝ} (hv : ∀ j, vecL2Norm (v j) ≤ 1 / 2)
    (k : ℕ) (hk : ∀ i : Fin n, (Finset.univ.filter fun j : Fin m ↦ v j i ≠ 0).card ≤ k)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (optimizeMinimax hm hn v' v k ε).maxOps ≤
        10 ^ 9 * ((n + k) * (minimaxInvEps ε) ^ 2 * (Nat.log2 (m + n + 2) + 2) ^ 2 + m) ∧
      1 - 1 / (n : ℝ) ≤
        (optimizeMinimax hm hn v' v k ε).prob fun x' ↦
          (∀ i : Fin n, |x' i| ≤ 1 / √(n : ℝ)) ∧
            Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ dotProd (v' + v j) x') ≤
              ε + sInf ((fun x ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
                (fun j ↦ dotProd (v' + v j) x)) ''
                  {x : Fin n → ℝ | ∀ i, |x i| ≤ 1 / √(n : ℝ)}) :=
  ⟨optimizeMinimax_maxOps_le hm hn v' v k hk hε, optimizeMinimax_prob_spec hm hn hv' hv k hε⟩

end MinimaxAlgorithm

attribute [nolint defsWithUnderscore] minimaxInvEps minimaxLogFactor minimaxSteps minimaxEta
attribute [nolint defsWithUnderscore] quadFactor distL2Alg MinimaxState.tree MinimaxState.x
attribute [nolint defsWithUnderscore] MinimaxState.sumX ValidMinimaxState TraceEntry
attribute [nolint defsWithUnderscore] updateTreeStep minimaxStep minimaxLoop runTrace
attribute [nolint defsWithUnderscore] optimizeMinimax

end Papers.arxiv_2206_04549
