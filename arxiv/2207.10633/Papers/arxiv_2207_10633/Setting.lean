module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Walk on the Complete Graph with Semi-Infinite Tails: Setting

Formalizes Section 2 and Definitions 1–2 of Higuchi–Sabri–Segawa (`arXiv:2207.10633v1`),
constructing the hedgehog graph $\tilde{K}_N$ from `SimpleGraph.completeGraph (Fin N)` by
attaching a semi-infinite path $\mathbb{P}_u$ to each vertex $u \in V(K_N)$, the Grover
scattering operator $U$ on $\mathbb{C}^{\tilde{A}}$ (`(hedgehogGraph N).Dart → ℂ`), the
constant-inflow initial state $\Psi_0$, the stationary limit $\Psi_\infty$, the normalized
finding probability $\nu_t(u)$ and its long-time limit $\mu_N(u)$, and the $\ell^2$-mixing time
$t_N(\theta)$.

## Main declarations

- `Papers.arxiv_2207_10633.hedgehogGraph`: the infinite graph $\tilde{K}_N$ on `Fin N × ℕ`.
- `Papers.arxiv_2207_10633.degree_hedgehogGraph_base`,
  `Papers.arxiv_2207_10633.degree_hedgehogGraph_tail`: vertex degrees $N$ on $K_N$ and $2$ on
  tail vertices.
- `Papers.arxiv_2207_10633.groverCoinMatrix`: the $r$-dimensional Grover matrix
  $\mathrm{Gr}(r) = (2/r) J_r - I_r$.
- `Papers.arxiv_2207_10633.walkStep`, `Papers.arxiv_2207_10633.walkState`,
  `Papers.arxiv_2207_10633.initialState`: the discrete-time quantum walk evolution on
  $\tilde{K}_N$ with phase flip $-1$ at marked vertex $u_*$.
- `Papers.arxiv_2207_10633.walkStep_local_grover`: equivalence with local Grover-matrix
  scattering at every vertex (`eq:TE2`).
- `Papers.arxiv_2207_10633.stationaryState`, `Papers.arxiv_2207_10633.unnormProb`,
  `Papers.arxiv_2207_10633.findingProb`, `Papers.arxiv_2207_10633.limitDist`,
  `Papers.arxiv_2207_10633.internalNorm`, `Papers.arxiv_2207_10633.mixingTime`: target
  probabilities, stationary distribution, and $\ell^2$-mixing time.

## Source correspondence

- `main01.tex:91-148` (Setting, $\tilde{K}_N$, $U$, `eq:TE2`, $\Psi_0$, $\Psi_\infty$):
  `hedgehogGraph`, `groverCoinMatrix`, `walkStep`, `walkStep_local_grover`, `initialState`,
  `walkState`, `stationaryState`.
- `main01.tex:149-165` (Relative probability & Definition 1): `unnormProb`, `findingProb`,
  `limitDist`.
- `main01.tex:176-181` (Definition 2): `internalNormSq`, `internalNorm`, `mixingTime`.

## Formalization Notes

- In `main01.tex:105`, `\deg(u)` omits binding `u = o(a)` (clear from `t(b) = o(a)` and
  `main01.tex:110`); in `main01.tex:108`, `\psi_t` is written for `\Psi_t`.
- In `main01.tex:151`, $\tilde{\nu}_t(u)$ prints `$A_0$` instead of `$A$`; `unnormProb`
  uses the intended internal-arc set $A$ (`unnormProbA0` preserves the literal $A_0$ sum for
  the errata witness in `Counterexamples.lean`).
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2207_10633

/-! ### 1. The Hedgehog Graph $\tilde{K}_N$ and Its Metric & Degree Structure -/

/-- Adjacency predicate for the hedgehog graph $\tilde{K}_N$ on `Fin N × ℕ`, gluing the
complete graph `SimpleGraph.completeGraph (Fin N)` at level `0` with a semi-infinite path
`ℕ` attached at each vertex `u : Fin N`. -/
def hedgehogAdj (N : ℕ) (x y : Fin N × ℕ) : Prop :=
  (x.2 = 0 ∧ y.2 = 0 ∧ x.1 ≠ y.1) ∨ (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1))

theorem hedgehogAdj_def (N : ℕ) (x y : Fin N × ℕ) :
    hedgehogAdj N x y ↔
      (x.2 = 0 ∧ y.2 = 0 ∧ x.1 ≠ y.1) ∨
        (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) := by
  rfl

/-- The hedgehog graph $\tilde{K}_N$ formed by attaching a semi-infinite tail to every vertex
of the complete graph $K_N$. -/
def hedgehogGraph (N : ℕ) : SimpleGraph (Fin N × ℕ) where
  Adj := hedgehogAdj N
  symm := ⟨fun x y h ↦ by
    rw [hedgehogAdj_def] at h ⊢
    rcases h with ⟨hx, hy, hne⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hy, hx, hne.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rw [hedgehogAdj_def] at h
    rcases h with ⟨_, _, hne⟩ | ⟨_, h2⟩
    · exact hne rfl
    · omega⟩

@[simp, grind =]
theorem hedgehogGraph_adj (N : ℕ) (x y : Fin N × ℕ) :
    (hedgehogGraph N).Adj x y ↔
      (x.2 = 0 ∧ y.2 = 0 ∧ x.1 ≠ y.1) ∨
        (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) := by
  rfl

/-- Decidable adjacency instance for `hedgehogGraph N`. -/
instance instDecidableRelHedgehogAdj (N : ℕ) : DecidableRel (hedgehogGraph N).Adj :=
  fun x y ↦ decidable_of_iff
    ((x.2 = 0 ∧ y.2 = 0 ∧ x.1 ≠ y.1) ∨ (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)))
    (hedgehogGraph_adj N x y).symm

/-- Explicit finite neighbor list of a vertex in `hedgehogGraph N`. -/
def hedgehogNeighborList (N : ℕ) (x : Fin N × ℕ) : Finset (Fin N × ℕ) :=
  match x with
  | (u, 0) =>
      insert (u, 1) ((Finset.univ.erase u).image (fun v : Fin N ↦ (v, 0)))
  | (u, k + 1) =>
      {(u, k), (u, k + 2)}

theorem mem_hedgehogNeighborList_iff (N : ℕ) (x y : Fin N × ℕ) :
    y ∈ hedgehogNeighborList N x ↔ (hedgehogGraph N).Adj x y := by
  rcases x with ⟨u, _ | k⟩ <;> rcases y with ⟨v, _ | m⟩
  · simp only [hedgehogNeighborList, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Prod.mk.injEq]
    rw [hedgehogGraph_adj]
    constructor
    · rintro (⟨_, h10⟩ | ⟨w, hw, rfl, _⟩)
      · omega
      · exact Or.inl ⟨rfl, rfl, Ne.symm hw⟩
    · rintro (⟨_, _, huv⟩ | ⟨_, h⟩)
      · exact Or.inr ⟨v, Ne.symm huv, rfl⟩
      · omega
  · simp only [hedgehogNeighborList, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Prod.mk.injEq, hedgehogGraph_adj]
    constructor
    · rintro (⟨rfl, hm⟩ | ⟨w, _, _, h0⟩)
      · exact Or.inr ⟨rfl, Or.inr (by omega)⟩
      · omega
    · rintro (⟨_, hm, _⟩ | ⟨rfl, h | h⟩)
      · omega
      · omega
      · left; exact ⟨rfl, by omega⟩
  · simp only [hedgehogNeighborList, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      hedgehogGraph_adj]
    constructor
    · rintro (⟨rfl, hk⟩ | ⟨_, hk⟩)
      · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
      · omega
    · rintro (⟨hk, _⟩ | ⟨rfl, h | h⟩)
      · omega
      · left; exact ⟨rfl, by omega⟩
      · omega
  · simp only [hedgehogNeighborList, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      hedgehogGraph_adj]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
      · exact Or.inr ⟨rfl, Or.inr (by omega)⟩
    · rintro (⟨hk, _⟩ | ⟨rfl, h | h⟩)
      · omega
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩

/-- Local finiteness of `hedgehogGraph N`: explicit `Fintype` on each `neighborSet x`. -/
instance instFintypeNeighborSetHedgehog (N : ℕ) (x : Fin N × ℕ) :
    Fintype ((hedgehogGraph N).neighborSet x) :=
  Fintype.subtype (hedgehogNeighborList N x) (fun y ↦ mem_hedgehogNeighborList_iff N x y)

theorem hedgehogGraph_neighborFinset_base (N : ℕ) (u : Fin N) :
    (hedgehogGraph N).neighborFinset (u, 0) =
      insert (u, 1) ((Finset.univ.erase u).image (fun v : Fin N ↦ (v, 0))) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, ← mem_hedgehogNeighborList_iff]
  rfl

theorem hedgehogGraph_neighborFinset_tail (N : ℕ) (u : Fin N) (k : ℕ) :
    (hedgehogGraph N).neighborFinset (u, k + 1) = {(u, k), (u, k + 2)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, ← mem_hedgehogNeighborList_iff]
  rfl

/-- Every base vertex `(u, 0)` of $K_N \subseteq \tilde{K}_N$ has degree `N` (when `0 < N`). -/
theorem degree_hedgehogGraph_base {N : ℕ} (hN : 0 < N) (u : Fin N) :
    (hedgehogGraph N).degree (u, 0) = N := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hedgehogGraph_neighborFinset_base]
  have hnot : (u, 1) ∉ (Finset.univ.erase u).image (fun v : Fin N ↦ (v, 0)) := by
    simp
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun a b h ↦ by
    simpa using congrArg Prod.fst h), Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_fin]
  omega

/-- Every tail vertex `(u, k + 1)` outside $K_N$ has degree `2`. -/
theorem degree_hedgehogGraph_tail (N : ℕ) (u : Fin N) (k : ℕ) :
    (hedgehogGraph N).degree (u, k + 1) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hedgehogGraph_neighborFinset_tail]
  rw [Finset.card_pair (by intro h; have := congrArg Prod.snd h; omega)]

/-- Direct path along the tail from `(u, k)` to `(u, 0)` in `hedgehogGraph N`. -/
def tailToBaseWalk (N : ℕ) (u : Fin N) : (k : ℕ) → (hedgehogGraph N).Walk (u, k) (u, 0)
  | 0 => .nil
  | k + 1 => .cons (by simp [hedgehogGraph_adj]) (tailToBaseWalk N u k)

theorem tailToBaseWalk_length (N : ℕ) (u : Fin N) (k : ℕ) :
    (tailToBaseWalk N u k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tailToBaseWalk, ih]

private lemma walk_snd_sub_le_length {N : ℕ} {x y : Fin N × ℕ} (p : (hedgehogGraph N).Walk x y) :
    x.2 ≤ y.2 + p.length := by
  induction p with
  | nil => omega
  | @cons a b c hadj _ ih =>
    rw [SimpleGraph.Walk.length_cons]
    rw [hedgehogGraph_adj] at hadj
    rcases hadj with ⟨ha, hb, _⟩ | ⟨_, h⟩ <;> omega

/-- Distance from `(u, k)` to the internal graph $K_N$ in $\tilde{K}_N$ is `k`. -/
theorem dist_hedgehogGraph_base (N : ℕ) (u : Fin N) (k : ℕ) :
    (hedgehogGraph N).dist (u, k) (u, 0) = k := by
  apply le_antisymm
  · exact (SimpleGraph.dist_le (tailToBaseWalk N u k)).trans_eq (tailToBaseWalk_length N u k)
  · have hr : (hedgehogGraph N).Reachable (u, k) (u, 0) := ⟨tailToBaseWalk N u k⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hle := walk_snd_sub_le_length p
    simpa [hp] using hle

/-- Shortest distance from `(u, k)` to any vertex `(v, 0)` of $K_N$ is at least `k`. -/
theorem le_dist_hedgehogGraph_base (N : ℕ) (u v : Fin N) (k : ℕ) :
    k ≤ (hedgehogGraph N).dist (u, k) (v, 0) := by
  have hr : (hedgehogGraph N).Reachable (u, k) (v, 0) := by
    by_cases huv : u = v
    · subst huv; exact ⟨tailToBaseWalk N u k⟩
    · exact ⟨(tailToBaseWalk N u k).append
        (.cons (by simp [hedgehogGraph_adj, huv]) .nil)⟩
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hle := walk_snd_sub_le_length p
  simpa [hp] using hle

/-- Shortest distance from `x` to $K_N$ in $\tilde{K}_N$, coinciding with `x.2`. -/
noncomputable def distToCore (N : ℕ) (x : Fin N × ℕ) : ℕ :=
  sInf (Set.range fun v : Fin N ↦ (hedgehogGraph N).dist x (v, 0))

theorem distToCore_eq_snd (N : ℕ) (x : Fin N × ℕ) : distToCore N x = x.2 := by
  rcases x with ⟨u, k⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨u, dist_hedgehogGraph_base N u k⟩
  · exact le_csInf ⟨_, ⟨u, rfl⟩⟩ (by
      rintro _ ⟨v, rfl⟩
      exact le_dist_hedgehogGraph_base N u v k)

/-! ### 2. Grover Coin, Evolution $U$, Initial State $\Psi_0$, and Fixed Point $\Psi_\infty$ -/

/-- The $r$-dimensional Grover matrix $\mathrm{Gr}(r) = (2/r) J_r - I_r$. -/
noncomputable def groverCoinMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ (2 / (r : ℂ)) - if i = j then 1 else 0

theorem groverCoinMatrix_def (r : ℕ) :
    groverCoinMatrix r =
      Matrix.of fun i j : Fin r ↦ (2 / (r : ℂ)) - if i = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem groverCoinMatrix_apply (r : ℕ) (i j : Fin r) :
    groverCoinMatrix r i j = (2 / (r : ℂ)) - if i = j then 1 else 0 := by
  rfl

/-- At $r = 2$, the Grover matrix reduces to the Pauli-X exchange matrix. -/
theorem groverCoinMatrix_two (i j : Fin 2) :
    groverCoinMatrix 2 i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Finite set of darts in `hedgehogGraph N` whose terminal vertex `b.snd` equals `v`. -/
def incomingDarts (N : ℕ) (v : Fin N × ℕ) : Finset (hedgehogGraph N).Dart :=
  ((hedgehogGraph N).neighborFinset v).attach.map
    ⟨fun w ↦ ⟨(w.1, v), ((SimpleGraph.mem_neighborFinset _ _ _).mp w.2).symm⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun d ↦ d.fst) h)⟩

theorem mem_incomingDarts (N : ℕ) (v : Fin N × ℕ) (b : (hedgehogGraph N).Dart) :
    b ∈ incomingDarts N v ↔ b.snd = v := by
  simp only [incomingDarts, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, _, rfl⟩; rfl
  · intro hb
    refine ⟨b.fst, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, ?_⟩
    · rw [← hb]; exact b.adj.symm
    · exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl hb.symm)

/-- Card of `incomingDarts N v` equals the degree of `v`. -/
theorem card_incomingDarts (N : ℕ) (v : Fin N × ℕ) :
    (incomingDarts N v).card = (hedgehogGraph N).degree v := by
  rw [incomingDarts, Finset.card_map, Finset.card_attach, SimpleGraph.card_neighborFinset_eq_degree]

/-- Time evolution operator $U : \mathbb{C}^{\tilde{A}} \to \mathbb{C}^{\tilde{A}}$ of the
quantum walk on $\tilde{K}_N$ with marked vertex `uStar : Fin N`. -/
noncomputable def walkStep (N : ℕ) (uStar : Fin N) :
    ((hedgehogGraph N).Dart → ℂ) →ₗ[ℂ] ((hedgehogGraph N).Dart → ℂ) where
  toFun ψ a :=
    (if a.fst = (uStar, 0) then (-1 : ℂ) else 1) *
      (-ψ a.symm + (2 / ((hedgehogGraph N).degree a.fst : ℂ)) *
        ∑ b ∈ incomingDarts N a.fst, ψ b)
  map_add' ψ₁ ψ₂ := by
    ext a
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c ψ := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem walkStep_def (N : ℕ) (uStar : Fin N) (ψ : (hedgehogGraph N).Dart → ℂ) :
    walkStep N uStar ψ = fun a ↦
      (if a.fst = (uStar, 0) then (-1 : ℂ) else 1) *
        (-ψ a.symm + (2 / ((hedgehogGraph N).degree a.fst : ℂ)) *
          ∑ b ∈ incomingDarts N a.fst, ψ b) := by
  rfl

@[simp, grind =]
theorem walkStep_apply (N : ℕ) (uStar : Fin N) (ψ : (hedgehogGraph N).Dart → ℂ)
    (a : (hedgehogGraph N).Dart) :
    walkStep N uStar ψ a =
      (if a.fst = (uStar, 0) then (-1 : ℂ) else 1) *
        (-ψ a.symm + (2 / ((hedgehogGraph N).degree a.fst : ℂ)) *
          ∑ b ∈ incomingDarts N a.fst, ψ b) := by
  rfl

/-- Local Grover-matrix recursion for `walkStep` at any vertex `u` under any enumeration
`a : Fin r ≃ incomingDarts N u` of incoming arcs at `u`. -/
theorem walkStep_local_grover {N : ℕ} (uStar : Fin N) (u : Fin N × ℕ) {r : ℕ}
    (a : Fin r ≃ incomingDarts N u) (ψ : (hedgehogGraph N).Dart → ℂ) (i : Fin r) :
    walkStep N uStar ψ (a i).1.symm =
      (if u = (uStar, 0) then (-1 : ℂ) else 1) *
        (groverCoinMatrix r *ᵥ (fun j ↦ ψ (a j).1)) i := by
  have hr : (hedgehogGraph N).degree u = r := by
    rw [← card_incomingDarts N u]
    exact (Fintype.card_coe (incomingDarts N u)).symm.trans
      ((Fintype.card_congr a.symm).trans (Fintype.card_fin r))
  have hfst : (a i).1.symm.fst = u := by
    simpa [SimpleGraph.Dart.fst_symm] using (mem_incomingDarts N u (a i).1).mp (a i).2
  rw [walkStep_apply, hfst, hr, SimpleGraph.Dart.symm_symm, Matrix.mulVec, dotProduct]
  have hsum : (∑ b ∈ incomingDarts N u, ψ b) = ∑ j : Fin r, ψ (a j).1 := by
    rw [← Finset.sum_attach (incomingDarts N u) (fun b ↦ ψ b)]
    exact (Equiv.sum_comp a (fun x : incomingDarts N u ↦ ψ x.1)).symm
  rw [hsum]
  congr 1
  have hsub : (∑ j : Fin r, groverCoinMatrix r i j * ψ (a j).1) =
      (2 / (r : ℂ)) * (∑ j : Fin r, ψ (a j).1) - ψ (a i).1 := by
    simp only [groverCoinMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
    congr 1
    simp [Finset.sum_ite_eq]
  rw [hsub]
  ring

/-- Predicate identifying internal darts $A \subset \tilde{A}$ inside $K_N$. -/
def isInternalDart {N : ℕ} (a : (hedgehogGraph N).Dart) : Prop :=
  a.fst.2 = 0 ∧ a.snd.2 = 0

instance instDecidablePredIsInternalDart (N : ℕ) :
    DecidablePred (@isInternalDart N) :=
  fun a ↦ inferInstanceAs (Decidable (a.fst.2 = 0 ∧ a.snd.2 = 0))

theorem isInternalDart_iff {N : ℕ} (a : (hedgehogGraph N).Dart) :
    isInternalDart a ↔ a.fst.2 = 0 ∧ a.snd.2 = 0 := by
  rfl

/-- Initial state $\Psi_0 \in \mathbb{C}^{\tilde{A}}$ supported with value `1` on inward tail
darts (`a ∉ A` and `dist(t(a), K_N) < dist(o(a), K_N)`). -/
noncomputable def initialState (N : ℕ) (a : (hedgehogGraph N).Dart) : ℂ :=
  if ¬isInternalDart a ∧ distToCore N a.snd < distToCore N a.fst then 1 else 0

theorem initialState_def (N : ℕ) :
    initialState N = fun a ↦
      if ¬isInternalDart a ∧ distToCore N a.snd < distToCore N a.fst then 1 else 0 := by
  rfl

@[simp, grind =]
theorem initialState_apply (N : ℕ) (a : (hedgehogGraph N).Dart) :
    initialState N a =
      if ¬isInternalDart a ∧ distToCore N a.snd < distToCore N a.fst then 1 else 0 := by
  rfl

/-- Inward tail characterization of `initialState N`: `a.fst.2 = a.snd.2 + 1`. -/
theorem initialState_eq_ite_succ (N : ℕ) (a : (hedgehogGraph N).Dart) :
    initialState N a = if a.fst.2 = a.snd.2 + 1 then 1 else 0 := by
  simp only [initialState_apply, distToCore_eq_snd, isInternalDart_iff]
  have hadj := (hedgehogGraph_adj N a.fst a.snd).mp a.adj
  congr 1
  refine propext ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hsucc ↦ ⟨fun ⟨h1, _⟩ ↦ by omega, by omega⟩⟩
  rcases hadj with ⟨h1, h2, _⟩ | ⟨_, h | h⟩ <;> omega

/-- The $t$-th iteration $\Psi_t = U^t \Psi_0$ of the quantum walk. -/
noncomputable def walkState (N : ℕ) (uStar : Fin N) (t : ℕ) : (hedgehogGraph N).Dart → ℂ :=
  (walkStep N uStar)^[t] (initialState N)

theorem walkState_zero (N : ℕ) (uStar : Fin N) :
    walkState N uStar 0 = initialState N := by
  rfl

theorem walkState_succ (N : ℕ) (uStar : Fin N) (t : ℕ) :
    walkState N uStar (t + 1) = walkStep N uStar (walkState N uStar t) := by
  exact Function.iterate_succ_apply' (walkStep N uStar) t (initialState N)

/-- Stationary state $\Psi_\infty \in \mathbb{C}^{\tilde{A}}$ of the quantum walk. -/
def stationaryState {N : ℕ} (uStar : Fin N) (a : (hedgehogGraph N).Dart) : ℂ :=
  if a.fst.2 = 0 ∧ a.snd.2 = 0 then
    if a.snd.1 = uStar then 1
    else if a.fst.1 = uStar then -1
    else 0
  else if a.fst.2 = a.snd.2 + 1 then 1
  else -1

theorem stationaryState_def {N : ℕ} (uStar : Fin N) :
    stationaryState uStar = fun a ↦
      if a.fst.2 = 0 ∧ a.snd.2 = 0 then
        if a.snd.1 = uStar then 1
        else if a.fst.1 = uStar then -1
        else 0
      else if a.fst.2 = a.snd.2 + 1 then 1
      else -1 := by
  rfl

@[simp, grind =]
theorem stationaryState_apply {N : ℕ} (uStar : Fin N) (a : (hedgehogGraph N).Dart) :
    stationaryState uStar a =
      if a.fst.2 = 0 ∧ a.snd.2 = 0 then
        if a.snd.1 = uStar then 1
        else if a.fst.1 = uStar then -1
        else 0
      else if a.fst.2 = a.snd.2 + 1 then 1
      else -1 := by
  rfl

/-! ### 3. Finding Measure, Limiting Distribution, Internal $\ell^2$-Norm, and Mixing Time -/

/-- Canonical internal dart from `(u, 0)` to `(v, 0)` in `hedgehogGraph N` for `u ≠ v`. -/
def internalDart (N : ℕ) {u v : Fin N} (hne : u ≠ v) : (hedgehogGraph N).Dart :=
  ⟨((u, 0), (v, 0)), (hedgehogGraph_adj N _ _).mpr (Or.inl ⟨rfl, rfl, hne⟩)⟩

@[simp, grind =]
theorem internalDart_fst (N : ℕ) {u v : Fin N} (hne : u ≠ v) :
    (internalDart N hne).fst = (u, 0) := by
  rfl

@[simp, grind =]
theorem internalDart_snd (N : ℕ) {u v : Fin N} (hne : u ≠ v) :
    (internalDart N hne).snd = (v, 0) := by
  rfl

/-- Finite set of all internal darts $A \subset \tilde{A}$ of $K_N$. -/
def internalDartsFinset (N : ℕ) : Finset (hedgehogGraph N).Dart :=
  (Finset.univ : Finset (Fin N)).offDiag.attach.map
    ⟨fun p ↦ internalDart N (Finset.mem_offDiag.mp p.2).2.2,
      fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg (fun d ↦ d.fst.1) h)
        (congrArg (fun d ↦ d.snd.1) h))⟩

theorem mem_internalDartsFinset (N : ℕ) (a : (hedgehogGraph N).Dart) :
    a ∈ internalDartsFinset N ↔ isInternalDart a := by
  rw [internalDartsFinset, Finset.mem_map, isInternalDart_iff]
  constructor
  · rintro ⟨⟨⟨u, v⟩, hp⟩, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha1, ha2⟩
    have hne : a.fst.1 ≠ a.snd.1 := fun h ↦
      a.fst_ne_snd (Prod.ext h (ha1.trans ha2.symm))
    have hp : (a.fst.1, a.snd.1) ∈ (Finset.univ : Finset (Fin N)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
    refine ⟨⟨(a.fst.1, a.snd.1), hp⟩, Finset.mem_attach _ _, ?_⟩
    ext <;> simp [internalDart, ha1, ha2]

@[simp, grind =]
theorem card_internalDartsFinset (N : ℕ) :
    (internalDartsFinset N).card = N * (N - 1) := by
  rw [internalDartsFinset, Finset.card_map, Finset.card_attach, Finset.offDiag_card,
    Finset.card_fin, Nat.mul_sub_left_distrib, mul_one]

/-- Finite set of internal darts $a \in A$ terminating at vertex `(u, 0)` of $K_N$. -/
def internalIncomingFinset (N : ℕ) (u : Fin N) : Finset (hedgehogGraph N).Dart :=
  (Finset.univ.erase u).attach.map
    ⟨fun v ↦ internalDart N (Finset.ne_of_mem_erase v.2),
      fun _ _ h ↦ Subtype.ext (congrArg (fun d ↦ d.fst.1) h)⟩

theorem mem_internalIncomingFinset (N : ℕ) (u : Fin N) (a : (hedgehogGraph N).Dart) :
    a ∈ internalIncomingFinset N u ↔ isInternalDart a ∧ a.snd.1 = u := by
  simp only [internalIncomingFinset, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_erase, Finset.mem_univ, and_true, isInternalDart_iff]
  constructor
  · rintro ⟨_, _, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨ha1, ha2⟩, hsnd⟩
    have hne : a.fst.1 ≠ u :=
      fun h ↦ a.fst_ne_snd (Prod.ext (h.trans hsnd.symm) (ha1.trans ha2.symm))
    refine ⟨a.fst.1, hne, ?_⟩
    ext <;> simp [internalDart, ha1, ha2, hsnd]

@[simp, grind =]
theorem card_internalIncomingFinset (N : ℕ) (u : Fin N) :
    (internalIncomingFinset N u).card = N - 1 := by
  rw [internalIncomingFinset, Finset.card_map, Finset.card_attach,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- Unnormalized finding weight $\tilde{\nu}_t(u) = \sum_{a \in A : t(a) = u} |\Psi_t(a)|^2$. -/
noncomputable def unnormProb (N : ℕ) (uStar : Fin N) (t : ℕ) (u : Fin N) : ℝ :=
  ∑ a ∈ internalIncomingFinset N u, ‖walkState N uStar t a‖ ^ 2

theorem unnormProb_def (N : ℕ) (uStar : Fin N) (t : ℕ) (u : Fin N) :
    unnormProb N uStar t u =
      ∑ a ∈ internalIncomingFinset N u, ‖walkState N uStar t a‖ ^ 2 := by
  rfl

/-- Total internal $\ell^2$-weight $\sum_{v \in V(K_N)} \tilde{\nu}_t(v)$ equals the sum of
`‖Ψ_t a‖^2` over `a ∈ internalDartsFinset N`. -/
theorem sum_unnormProb_eq_internal (N : ℕ) (uStar : Fin N) (t : ℕ) :
    (∑ v : Fin N, unnormProb N uStar t v) =
      ∑ a ∈ internalDartsFinset N, ‖walkState N uStar t a‖ ^ 2 := by
  simp only [unnormProb_def]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext a
    simp [Finset.mem_biUnion, mem_internalIncomingFinset, mem_internalDartsFinset]
  · intro u _ v _ huv
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [mem_internalIncomingFinset] at ha hb
    exact huv (ha.2.symm.trans hb.2)

/-- Variant of the unnormalized finding weight $\tilde{\nu}_t(u)$ restricted to internal darts in
$A_0 = \{a \in A : t(a), o(a) \neq u_*\}$. -/
noncomputable def unnormProbA0 (N : ℕ) (uStar : Fin N) (t : ℕ) (u : Fin N) : ℝ :=
  ∑ a ∈ (internalIncomingFinset N u).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar),
    ‖walkState N uStar t a‖ ^ 2

theorem unnormProbA0_def (N : ℕ) (uStar : Fin N) (t : ℕ) (u : Fin N) :
    unnormProbA0 N uStar t u =
      ∑ a ∈ (internalIncomingFinset N u).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar),
        ‖walkState N uStar t a‖ ^ 2 := by
  rfl

/-- Normalized finding probability $\nu_t(u) = \tilde{\nu}_t(u) / \sum_{v} \tilde{\nu}_t(v)$. -/
noncomputable def findingProb (N : ℕ) (uStar : Fin N) (t : ℕ) (u : Fin N) : ℝ :=
  unnormProb N uStar t u / ∑ v : Fin N, unnormProb N uStar t v

theorem findingProb_def (N : ℕ) (uStar : Fin N) (t : ℕ) (u : Fin N) :
    findingProb N uStar t u = unnormProb N uStar t u / ∑ v : Fin N, unnormProb N uStar t v := by
  rfl

/-- Limiting finding distribution $\mu_N(u) = \lim_{t \to \infty} \nu_t(u)$ on $V(K_N)$. -/
noncomputable def limitDist (N : ℕ) (uStar : Fin N) (u : Fin N) : ℝ :=
  limUnder atTop (fun t ↦ findingProb N uStar t u)

theorem limitDist_def (N : ℕ) (uStar : Fin N) (u : Fin N) :
    limitDist N uStar u = limUnder atTop (fun t ↦ findingProb N uStar t u) := by
  rfl

/-- Squared internal $\ell^2$-norm $\|f\|_{K_N}^2 = \sum_{a \in A} |f(a)|^2$. -/
noncomputable def internalNormSq (N : ℕ) (f : (hedgehogGraph N).Dart → ℂ) : ℝ :=
  ∑ a ∈ internalDartsFinset N, ‖f a‖ ^ 2

theorem internalNormSq_def (N : ℕ) (f : (hedgehogGraph N).Dart → ℂ) :
    internalNormSq N f = ∑ a ∈ internalDartsFinset N, ‖f a‖ ^ 2 := by
  rfl

/-- Internal $\ell^2$-norm $\|f\|_{K_N} = \sqrt{\sum_{a \in A} |f(a)|^2}$. -/
noncomputable def internalNorm (N : ℕ) (f : (hedgehogGraph N).Dart → ℂ) : ℝ :=
  Real.sqrt (internalNormSq N f)

theorem internalNorm_def (N : ℕ) (f : (hedgehogGraph N).Dart → ℂ) :
    internalNorm N f = Real.sqrt (internalNormSq N f) := by
  rfl

/-- Internal $\ell^2$-mixing time $t_N(\theta) = \min\{s > 0 : \forall t > s,
\|\Psi_\infty - \Psi_t\|_{K_N} < e^{-\theta}\}$. -/
noncomputable def mixingTime (N : ℕ) (uStar : Fin N) (θ : ℝ) : ℕ :=
  sInf {s : ℕ | 0 < s ∧
    ∀ t : ℕ, s < t → internalNorm N (stationaryState uStar - walkState N uStar t) < Real.exp (-θ)}

theorem mixingTime_def (N : ℕ) (uStar : Fin N) (θ : ℝ) :
    mixingTime N uStar θ =
      sInf {s : ℕ | 0 < s ∧
        ∀ t : ℕ, s < t →
          internalNorm N (stationaryState uStar - walkState N uStar t) < Real.exp (-θ)} := by
  rfl

end Papers.arxiv_2207_10633
