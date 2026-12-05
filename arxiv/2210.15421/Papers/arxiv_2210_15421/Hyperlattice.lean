module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Ulisse Pizzagalli, Rolf Krause,
   "AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties",
   arXiv:2210.15421, https://arxiv.org/abs/2210.15421. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15421.Lattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# N-Dimensional Hyperlattice Generalization of AnyDijkstra

Formalization of the N-dimensional hyperlattice generalization discussed in
*AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties*
(`arXiv:2210.15421`, Discussion, `paper.md:130`): an N-dimensional image is modeled as a
`d`-dimensional hyperlattice whose edges are parallel to coordinate axes, and each iteration
sweeps orthogonally along all `d` coordinate axes.

## Main definitions

- `Papers.arxiv_2210_15421.HyperCoord`: vertex type `∀ a : Fin d, Fin (dims a)`.
- `Papers.arxiv_2210_15421.hyperLatticeGraph`: `d`-dimensional orthogonal hyperlattice graph.
- `Papers.arxiv_2210_15421.axisSegmentWalk`, `Papers.arxiv_2210_15421.axisDist`: straight
  segment walk and additive cost along coordinate axis `a`.
- `Papers.arxiv_2210_15421.axisRelax`, `Papers.arxiv_2210_15421.hyperCycleRelax`,
  `Papers.arxiv_2210_15421.hyperAnyDijkstra`: per-axis relaxation, full `d`-axis orthogonal
  cycle, and iterated distance estimates.

## Main results

- `Papers.arxiv_2210_15421.hyperLatticeGraph_reachable`: every two vertices in a nonempty
  `d`-dimensional hyperlattice are reachable.
- `Papers.arxiv_2210_15421.hyperAnyDijkstra_antitone`: anytime pointwise monotonicity.
- `Papers.arxiv_2210_15421.vertexDist_le_hyperAnyDijkstra`: soundness upper-bound invariant.
- `Papers.arxiv_2210_15421.hyperAnyDijkstra_le_walkLength_of_length_le`: any walk of length
  `≤ K` (and in fact any walk with `≤ K - 1` axis changes) is captured within `K` orthogonal
  cycles.
- `Papers.arxiv_2210_15421.hyperAnyDijkstra_fixedPoint_eq_vertexDist`: fixed-point
  optimality.
- `Papers.arxiv_2210_15421.hyperAnyDijkstra_converges`: finite convergence to exact
  `SimpleGraph.vertexDist` on every `d`-dimensional hyperlattice with nonnegative edge weights.
-/

public section

namespace Papers.arxiv_2210_15421

open SimpleGraph

/-- Vertex coordinates on a `d`-dimensional hyperlattice with side lengths `dims : Fin d → ℕ`. -/
abbrev HyperCoord {d : ℕ} (dims : Fin d → ℕ) : Type :=
  ∀ a : Fin d, Fin (dims a)

/-- The `d`-dimensional orthogonal hyperlattice graph (`paper.md:130`): two vertices are
adjacent iff they differ in exactly one coordinate `a : Fin d`, and by `±1` in that coordinate. -/
@[expose] def hyperLatticeGraph {d : ℕ} (dims : Fin d → ℕ) : SimpleGraph (HyperCoord dims) where
  Adj u v :=
    ∃ a : Fin d,
      ((u a).val + 1 = (v a).val ∨ (v a).val + 1 = (u a).val) ∧
      ∀ b : Fin d, b ≠ a → u b = v b
  symm := ⟨fun _ _ ⟨a, hstep, hother⟩ ↦ ⟨a, hstep.symm, fun b hb ↦ (hother b hb).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hstep, _⟩ ↦ by omega⟩

private theorem hyperLatticeGraph_adj_step {d : ℕ} {dims : Fin d → ℕ}
    (x : HyperCoord dims) (a : Fin d) {i : ℕ} (hi : i + 1 < dims a) :
    (hyperLatticeGraph dims).Adj
      (Function.update x a ⟨i, by omega⟩) (Function.update x a ⟨i + 1, hi⟩) :=
  ⟨a, Or.inl (by simp), fun b hb ↦ by simp [Function.update_of_ne hb]⟩

/-- Helper constructing the monotone walk along axis `a` from coordinate `i` to `i + k`. -/
private def axisUpWalkAux {d : ℕ} {dims : Fin d → ℕ} (x : HyperCoord dims) (a : Fin d) :
    (i k : ℕ) → (hik : i + k < dims a) →
      (hyperLatticeGraph dims).Walk
        (Function.update x a ⟨i, by omega⟩)
        (Function.update x a ⟨i + k, hik⟩)
  | _, 0, _ => .nil
  | i, k + 1, hik =>
    .cons
      (hyperLatticeGraph_adj_step x a (by omega))
      ((axisUpWalkAux x a (i + 1) k (by omega)).copy rfl
        (by congr 1; apply Fin.ext; dsimp only; omega))

/-- Straight segment walk along coordinate axis `a` moving coordinate `a` from `i₁` to `i₂`. -/
def axisSegmentWalk {d : ℕ} {dims : Fin d → ℕ} (x : HyperCoord dims) (a : Fin d)
    (i₁ i₂ : Fin (dims a)) :
    (hyperLatticeGraph dims).Walk (Function.update x a i₁) (Function.update x a i₂) :=
  if h : i₁.val ≤ i₂.val then
    (axisUpWalkAux x a i₁.val (i₂.val - i₁.val) (by omega)).copy
      (by congr 1)
      (by congr 1; apply Fin.ext; dsimp only; omega)
  else
    ((axisUpWalkAux x a i₂.val (i₁.val - i₂.val) (by omega)).copy
      (u' := Function.update x a i₂) (v' := Function.update x a i₁)
      (by congr 1)
      (by congr 1; apply Fin.ext; dsimp only; omega)).reverse

/-- Additive cost along axis `a` keeping other coordinates fixed to `x`. -/
def axisDist {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (a : Fin d) (x : HyperCoord dims) (i₁ i₂ : Fin (dims a)) : ℝ :=
  SimpleGraph.walkLength w (axisSegmentWalk x a i₁ i₂)

/-- Every two vertices in `hyperLatticeGraph dims` are reachable from one another. -/
theorem hyperLatticeGraph_reachable {d : ℕ} {dims : Fin d → ℕ} (u v : HyperCoord dims) :
    (hyperLatticeGraph dims).Reachable u v := by
  suffices ∀ (k : ℕ) (hk : k ≤ d) (x y : HyperCoord dims),
      (∀ a : Fin d, k ≤ a.val → x a = y a) → (hyperLatticeGraph dims).Reachable x y from
    this d le_rfl u v (fun a ha ↦ absurd ha (not_le_of_gt a.isLt))
  intro k
  induction k with
  | zero =>
    intro _ x y hagree
    have hxy : x = y := funext fun a ↦ hagree a (Nat.zero_le _)
    subst hxy
    exact SimpleGraph.Reachable.refl x
  | succ k ih =>
    intro hk x y hagree
    let a₀ : Fin d := ⟨k, by omega⟩
    let mid : HyperCoord dims := Function.update x a₀ (y a₀)
    have h1 : (hyperLatticeGraph dims).Reachable x mid := by
      have hx : Function.update x a₀ (x a₀) = x := Function.update_eq_self a₀ x
      exact ⟨(axisSegmentWalk x a₀ (x a₀) (y a₀)).copy hx rfl⟩
    have h2 : (hyperLatticeGraph dims).Reachable mid y := by
      apply ih (by omega) mid y
      intro a ha
      by_cases hka : a = a₀
      · subst hka; simp [mid]
      · have hgt : k + 1 ≤ a.val := by
          have hne : a.val ≠ k := fun hv ↦ hka (Fin.ext hv)
          omega
        simp [mid, Function.update_of_ne hka, hagree a hgt]
    exact h1.trans h2

private theorem hyperWalkLength_copy {d : ℕ} {dims : Fin d → ℕ}
    (w : Sym2 (HyperCoord dims) → ℝ) {u v u' v' : HyperCoord dims}
    (p : (hyperLatticeGraph dims).Walk u v) (hu : u = u') (hv : v = v') :
    SimpleGraph.walkLength w (p.copy hu hv) = SimpleGraph.walkLength w p := by
  subst hu; subst hv; rfl

@[simp]
theorem axisDist_self {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (a : Fin d) (x : HyperCoord dims) (i : Fin (dims a)) :
    axisDist w a x i i = 0 := by
  unfold axisDist axisSegmentWalk
  simp only [le_refl, ↓reduceDIte]
  rw [hyperWalkLength_copy]
  have h0 : ∀ (k : ℕ) (hk : k = 0) (hik : i.val + k < dims a),
      SimpleGraph.walkLength w (axisUpWalkAux x a i.val k hik) = 0 := by
    intro k hk _
    subst hk
    rfl
  exact h0 (i.val - i.val) (Nat.sub_self i.val) _

/-- On a single edge along axis `a`, `axisDist` equals the edge weight `w`. -/
theorem axisDist_of_adj {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    {u v : HyperCoord dims} {a : Fin d}
    (hstep : (u a).val + 1 = (v a).val ∨ (v a).val + 1 = (u a).val)
    (hother : ∀ b : Fin d, b ≠ a → u b = v b) :
    axisDist w a v (u a) (v a) = w s(u, v) := by
  have hu_eq : Function.update v a (u a) = u := by
    ext b
    by_cases hba : b = a
    · subst hba; simp
    · simp [Function.update_of_ne hba, hother b hba]
  have hv_eq : Function.update v a (v a) = v := Function.update_eq_self a v
  have hcopy : ∀ {p₁ p₂ p₁' p₂' : HyperCoord dims}
      (p : (hyperLatticeGraph dims).Walk p₁ p₂) (h1 : p₁ = p₁') (h2 : p₂ = p₂'),
      SimpleGraph.walkLength w (p.copy h1 h2) = SimpleGraph.walkLength w p := by
    intro _ _ _ _ p h1 h2; subst h1; subst h2; rfl
  rcases hstep with h1 | h2
  · have hle : (u a).val ≤ (v a).val := by omega
    have hdiff : (v a).val - (u a).val = 1 := by omega
    unfold axisDist axisSegmentWalk
    simp only [hle, ↓reduceDIte]
    rw [hcopy]
    have haux : ∀ (k : ℕ) (hk : k = 1) (hik : (u a).val + k < dims a),
        SimpleGraph.walkLength w (axisUpWalkAux v a (u a).val k hik) =
          w s(Function.update v a ⟨(u a).val, by omega⟩,
            Function.update v a ⟨(u a).val + 1, by omega⟩) := by
      intro k hk hik
      subst hk
      unfold axisUpWalkAux
      rw [SimpleGraph.walkLength_cons, hcopy]
      simp [axisUpWalkAux]
    rw [haux _ hdiff]
    have h1' : Function.update v a ⟨(u a).val, by omega⟩ = u := by
      simpa only [Fin.eta] using hu_eq
    have h2' : Function.update v a ⟨(u a).val + 1, by omega⟩ = v := by
      have : (⟨(u a).val + 1, by omega⟩ : Fin (dims a)) = v a := Fin.ext h1
      rw [this]; exact hv_eq
    rw [h1', h2']
  · have hnotle : ¬ (u a).val ≤ (v a).val := by omega
    have hdiff : (u a).val - (v a).val = 1 := by omega
    unfold axisDist axisSegmentWalk
    simp only [hnotle, ↓reduceDIte, SimpleGraph.walkLength_reverse]
    rw [hcopy]
    have haux : ∀ (k : ℕ) (hk : k = 1) (hik : (v a).val + k < dims a),
        SimpleGraph.walkLength w (axisUpWalkAux v a (v a).val k hik) =
          w s(Function.update v a ⟨(v a).val, by omega⟩,
            Function.update v a ⟨(v a).val + 1, by omega⟩) := by
      intro k hk hik
      subst hk
      unfold axisUpWalkAux
      rw [SimpleGraph.walkLength_cons, hcopy]
      simp [axisUpWalkAux]
    rw [haux _ hdiff]
    have h1' : Function.update v a ⟨(v a).val, by omega⟩ = v := by
      simpa only [Fin.eta] using hv_eq
    have h2' : Function.update v a ⟨(v a).val + 1, by omega⟩ = u := by
      have : (⟨(v a).val + 1, by omega⟩ : Fin (dims a)) = u a := Fin.ext h2
      rw [this]; exact hu_eq
    rw [h1', h2', Sym2.eq_swap]

/-- Single-axis relaxation operator along coordinate axis `a : Fin d`. -/
def axisRelax {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (a : Fin d) (D : HyperCoord dims → WithTop ℝ) : HyperCoord dims → WithTop ℝ :=
  fun x ↦
    Finset.univ.inf' ⟨x a, Finset.mem_univ (x a)⟩ fun i' ↦
      D (Function.update x a i') + (axisDist w a x i' (x a) : WithTop ℝ)

theorem axisRelax_le_add {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (a : Fin d) (D : HyperCoord dims → WithTop ℝ) (i' : Fin (dims a)) (x : HyperCoord dims) :
    axisRelax w a D x ≤ D (Function.update x a i') + (axisDist w a x i' (x a) : WithTop ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ i')

theorem le_axisRelax_iff {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (a : Fin d) (D : HyperCoord dims → WithTop ℝ) (x : HyperCoord dims) (c : WithTop ℝ) :
    c ≤ axisRelax w a D x ↔
      ∀ i' : Fin (dims a),
        c ≤ D (Function.update x a i') + (axisDist w a x i' (x a) : WithTop ℝ) :=
  ⟨fun h i' ↦ h.trans (axisRelax_le_add w a D i' x),
    fun h ↦ Finset.le_inf' _ _ fun i' _ ↦ h i'⟩

theorem axisRelax_le {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (a : Fin d) (D : HyperCoord dims → WithTop ℝ) (x : HyperCoord dims) :
    axisRelax w a D x ≤ D x := by
  have h := axisRelax_le_add w a D (x a) x
  simpa only [Function.update_eq_self, axisDist_self, WithTop.coe_zero, add_zero] using h

theorem axisRelax_mono {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (a : Fin d) {D₁ D₂ : HyperCoord dims → WithTop ℝ} (h : ∀ x, D₁ x ≤ D₂ x)
    (x : HyperCoord dims) :
    axisRelax w a D₁ x ≤ axisRelax w a D₂ x := by
  rw [le_axisRelax_iff]
  intro i'
  exact (axisRelax_le_add w a D₁ i' x).trans (add_le_add (h _) le_rfl)

/-- Full orthogonal cycle sweeping along all `d` coordinate axes `0, 1, ..., d - 1`
(`paper.md:130`). -/
def hyperCycleRelax {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (D : HyperCoord dims → WithTop ℝ) : HyperCoord dims → WithTop ℝ :=
  (List.finRange d).foldl (fun acc a ↦ axisRelax w a acc) D

/-- Initial distance vector on the hyperlattice (`0` at `s`, `⊤` elsewhere). -/
@[expose] def hyperInitDist {d : ℕ} {dims : Fin d → ℕ} (s : HyperCoord dims) :
    HyperCoord dims → WithTop ℝ :=
  fun x ↦ if x = s then 0 else ⊤

/-- `K` full orthogonal cycles of `d`-dimensional AnyDijkstra starting from `s`. -/
def hyperAnyDijkstra {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (s : HyperCoord dims) (K : ℕ) : HyperCoord dims → WithTop ℝ :=
  (hyperCycleRelax w)^[K] (hyperInitDist s)

private theorem foldl_axisRelax_le {d : ℕ} {dims : Fin d → ℕ}
    (w : Sym2 (HyperCoord dims) → ℝ) (l : List (Fin d))
    (D : HyperCoord dims → WithTop ℝ) (x : HyperCoord dims) :
    l.foldl (fun acc a ↦ axisRelax w a acc) D x ≤ D x := by
  induction l generalizing D with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact (ih (axisRelax w a D)).trans (axisRelax_le w a D x)

private theorem foldl_axisRelax_mono {d : ℕ} {dims : Fin d → ℕ}
    (w : Sym2 (HyperCoord dims) → ℝ) (l : List (Fin d))
    {D₁ D₂ : HyperCoord dims → WithTop ℝ} (h : ∀ x, D₁ x ≤ D₂ x) (x : HyperCoord dims) :
    l.foldl (fun acc a ↦ axisRelax w a acc) D₁ x ≤
      l.foldl (fun acc a ↦ axisRelax w a acc) D₂ x := by
  induction l generalizing D₁ D₂ with
  | nil => exact h x
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (axisRelax_mono w a h)

theorem hyperCycleRelax_le {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (D : HyperCoord dims → WithTop ℝ) (x : HyperCoord dims) :
    hyperCycleRelax w D x ≤ D x :=
  foldl_axisRelax_le w (List.finRange d) D x

/-- Every axis `a : Fin d` is relaxed during a single orthogonal cycle `hyperCycleRelax`. -/
theorem hyperCycleRelax_le_axisRelax {d : ℕ} {dims : Fin d → ℕ}
    (w : Sym2 (HyperCoord dims) → ℝ) (D : HyperCoord dims → WithTop ℝ)
    (a : Fin d) (x : HyperCoord dims) :
    hyperCycleRelax w D x ≤ axisRelax w a D x := by
  have hmem : ∀ (l : List (Fin d)) (D₀ : HyperCoord dims → WithTop ℝ),
      a ∈ l → l.foldl (fun acc b ↦ axisRelax w b acc) D₀ x ≤ axisRelax w a D₀ x := by
    intro l
    induction l with
    | nil => intro _ ha; simp at ha
    | cons b rest ih =>
      intro D₀ ha
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with hab | hrest
      · subst hab
        exact foldl_axisRelax_le w rest (axisRelax w a D₀) x
      · exact (ih (axisRelax w b D₀) hrest).trans
          (axisRelax_mono w a (axisRelax_le w b D₀) x)
  exact hmem (List.finRange d) D (List.mem_finRange a)

/-- One orthogonal cycle relaxes every edge `(u, v)` of the hyperlattice. -/
theorem hyperCycleRelax_le_edge {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (D : HyperCoord dims → WithTop ℝ) {u v : HyperCoord dims}
    (hadj : (hyperLatticeGraph dims).Adj u v) :
    hyperCycleRelax w D v ≤ D u + (w s(u, v) : WithTop ℝ) := by
  obtain ⟨a, hstep, hother⟩ := hadj
  have hu_eq : Function.update v a (u a) = u := by
    ext b
    by_cases hba : b = a
    · subst hba; simp
    · simp [Function.update_of_ne hba, hother b hba]
  have h1 := hyperCycleRelax_le_axisRelax w D a v
  have h2 := axisRelax_le_add w a D (u a) v
  rw [hu_eq, axisDist_of_adj w hstep hother] at h2
  exact h1.trans h2

/-- Anytime pointwise monotonicity of `d`-dimensional AnyDijkstra. -/
theorem hyperAnyDijkstra_antitone {d : ℕ} {dims : Fin d → ℕ} (w : Sym2 (HyperCoord dims) → ℝ)
    (s : HyperCoord dims) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (x : HyperCoord dims) :
    hyperAnyDijkstra w s K₂ x ≤ hyperAnyDijkstra w s K₁ x := by
  induction hK with
  | refl => exact le_rfl
  | @step k _ ih =>
    unfold hyperAnyDijkstra
    rw [Function.iterate_succ_apply']
    exact (hyperCycleRelax_le w _ x).trans ih

/-- Soundness invariant: `vertexDist s x ≤ hyperAnyDijkstra w s K x`. -/
theorem vertexDist_le_hyperAnyDijkstra {d : ℕ} {dims : Fin d → ℕ}
    {w : Sym2 (HyperCoord dims) → ℝ} (hw : IsNonnegWeight (hyperLatticeGraph dims) w)
    (s : HyperCoord dims) (K : ℕ) (x : HyperCoord dims) :
    (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s x : WithTop ℝ) ≤
      hyperAnyDijkstra w s K x := by
  have haxis : ∀ (a : Fin d) {D : HyperCoord dims → WithTop ℝ},
      (∀ y, (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s y : WithTop ℝ) ≤ D y) →
      ∀ y, (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s y : WithTop ℝ) ≤
        axisRelax w a D y := by
    intro a D hD y
    rw [le_axisRelax_iff]
    intro i'
    have hseg : SimpleGraph.vertexDist (hyperLatticeGraph dims) w
        (Function.update y a i') y ≤ axisDist w a y i' (y a) := by
      have hy : Function.update y a (y a) = y := Function.update_eq_self a y
      let hwalk : (hyperLatticeGraph dims).Walk (Function.update y a i') y :=
        (axisSegmentWalk y a i' (y a)).copy rfl hy
      have hlen : SimpleGraph.walkLength w hwalk = axisDist w a y i' (y a) :=
        hyperWalkLength_copy w (axisSegmentWalk y a i' (y a)) rfl hy
      exact (SimpleGraph.vertexDist_le hw hwalk).trans_eq hlen
    have htri := SimpleGraph.vertexDist_triangle hw
      (hyperLatticeGraph_reachable s (Function.update y a i'))
      (hyperLatticeGraph_reachable (Function.update y a i') y)
    have hreal : SimpleGraph.vertexDist (hyperLatticeGraph dims) w s y ≤
        SimpleGraph.vertexDist (hyperLatticeGraph dims) w s (Function.update y a i') +
          axisDist w a y i' (y a) := by linarith
    calc
      (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s y : WithTop ℝ)
        ≤ (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s (Function.update y a i') :
            WithTop ℝ) + (axisDist w a y i' (y a) : WithTop ℝ) := by
            rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr hreal
      _ ≤ D (Function.update y a i') + (axisDist w a y i' (y a) : WithTop ℝ) :=
          add_le_add (hD _) le_rfl
  have hfold : ∀ (l : List (Fin d)) {D : HyperCoord dims → WithTop ℝ},
      (∀ y, (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s y : WithTop ℝ) ≤ D y) →
      ∀ y, (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s y : WithTop ℝ) ≤
        l.foldl (fun acc a ↦ axisRelax w a acc) D y := by
    intro l
    induction l with
    | nil => intro _ hD y; exact hD y
    | cons a rest ih =>
      intro D hD y
      simp only [List.foldl_cons]
      exact ih (haxis a hD) y
  induction K generalizing x with
  | zero =>
    unfold hyperAnyDijkstra hyperInitDist
    dsimp only [Function.iterate_zero, id_eq]
    by_cases hxs : x = s
    · subst hxs
      simp only [↓reduceIte, SimpleGraph.vertexDist_self hw, WithTop.coe_zero, le_rfl]
    · simp only [hxs, ↓reduceIte, le_top]
  | succ K ih =>
    unfold hyperAnyDijkstra
    rw [Function.iterate_succ_apply']
    exact hfold (List.finRange d) ih x

/-- After `K` full orthogonal cycles, every walk of length `≤ K` is upper-bounded by
`hyperAnyDijkstra w s K`. -/
theorem hyperAnyDijkstra_le_walkLength_of_length_le {d : ℕ} {dims : Fin d → ℕ}
    (w : Sym2 (HyperCoord dims) → ℝ) {s t : HyperCoord dims}
    (p : (hyperLatticeGraph dims).Walk s t) {K : ℕ} (hK : p.length ≤ K) :
    hyperAnyDijkstra w s K t ≤ (SimpleGraph.walkLength w p : WithTop ℝ) := by
  suffices ∀ (n : ℕ) {t' : HyperCoord dims} (q : (hyperLatticeGraph dims).Walk s t'),
      q.length ≤ n → hyperAnyDijkstra w s n t' ≤ (SimpleGraph.walkLength w q : WithTop ℝ) from
    this K p hK
  intro n
  induction n with
  | zero =>
    intro t' q hlen
    have hnil : q.Nil := Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    cases q with
    | nil => simp [hyperAnyDijkstra, hyperInitDist]
    | cons _ _ => exact absurd hnil Walk.not_nil_cons
  | succ n ih =>
    intro t' q hlen
    by_cases hnil : q.Nil
    · cases q with
      | nil =>
        have h0 : hyperAnyDijkstra w s 0 s ≤ 0 := by simp [hyperAnyDijkstra, hyperInitDist]
        exact (hyperAnyDijkstra_antitone w s (Nat.zero_le _) s).trans h0
      | cons _ _ => exact absurd hnil Walk.not_nil_cons
    · have hadj : (hyperLatticeGraph dims).Adj q.penultimate t' := Walk.adj_penultimate hnil
      have hdecomp : q.dropLast.concat hadj = q := Walk.concat_dropLast hadj
      have hlen' : q.dropLast.length ≤ n := by
        have := Walk.length_dropLast_add_one hnil
        omega
      have hih := ih q.dropLast hlen'
      have hwt : SimpleGraph.walkLength w q =
          SimpleGraph.walkLength w q.dropLast + w s(q.penultimate, t') := by
        calc
          SimpleGraph.walkLength w q = SimpleGraph.walkLength w (q.dropLast.concat hadj) := by
            rw [hdecomp]
          _ = SimpleGraph.walkLength w q.dropLast + w s(q.penultimate, t') := by
            rw [Walk.concat_eq_append, SimpleGraph.walkLength_append,
              SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero]
      rw [hwt, WithTop.coe_add]
      unfold hyperAnyDijkstra
      rw [Function.iterate_succ_apply']
      exact (hyperCycleRelax_le_edge w _ hadj).trans (add_le_add hih le_rfl)

/-- Fixed-point optimality on the `d`-dimensional hyperlattice: any fixed point of
`hyperCycleRelax` bounding `vertexDist s` from above with `D s ≤ 0` equals `vertexDist s`. -/
theorem hyperAnyDijkstra_fixedPoint_eq_vertexDist {d : ℕ} {dims : Fin d → ℕ}
    {w : Sym2 (HyperCoord dims) → ℝ} (hw : IsNonnegWeight (hyperLatticeGraph dims) w)
    (s : HyperCoord dims) {D : HyperCoord dims → WithTop ℝ}
    (hs : D s ≤ 0)
    (hge : ∀ x, (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s x : WithTop ℝ) ≤ D x)
    (hfix : hyperCycleRelax w D = D) (x : HyperCoord dims) :
    D x = (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s x : WithTop ℝ) := by
  have hwalk : ∀ {a b : HyperCoord dims} (p : (hyperLatticeGraph dims).Walk a b),
      D b ≤ D a + (SimpleGraph.walkLength w p : WithTop ℝ) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v y hadj q ih =>
      rw [SimpleGraph.walkLength_cons, WithTop.coe_add, ← add_assoc]
      have hedge : D v ≤ D u + (w s(u, v) : WithTop ℝ) := by
        calc
          D v = hyperCycleRelax w D v := (congrFun hfix v).symm
          _ ≤ D u + (w s(u, v) : WithTop ℝ) := hyperCycleRelax_le_edge w D hadj
      exact ih.trans (add_le_add hedge le_rfl)
  obtain ⟨p, -, hplen⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (hyperLatticeGraph_reachable s x)
  refine le_antisymm ?_ (hge x)
  calc
    D x ≤ D s + (SimpleGraph.walkLength w p : WithTop ℝ) := hwalk p
    _ ≤ 0 + (SimpleGraph.walkLength w p : WithTop ℝ) := add_le_add hs le_rfl
    _ = (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s x : WithTop ℝ) := by
        rw [zero_add, hplen]

/-- **N-dimensional Hyperlattice Convergence Theorem** (`paper.md:130`): on any `d`-dimensional
hyperlattice with nonnegative edge weights, `hyperAnyDijkstra w s K` converges to exact
`SimpleGraph.vertexDist` for every `K ≥ ∏ a, dims a`. -/
theorem hyperAnyDijkstra_converges {d : ℕ} {dims : Fin d → ℕ}
    {w : Sym2 (HyperCoord dims) → ℝ} (hw : IsNonnegWeight (hyperLatticeGraph dims) w)
    (s x : HyperCoord dims) {K : ℕ} (hK : ∏ a : Fin d, dims a ≤ K) :
    hyperAnyDijkstra w s K x =
      (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s x : WithTop ℝ) := by
  obtain ⟨p, hp_path, hp_len⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (hyperLatticeGraph_reachable s x)
  have hlen : p.length < Fintype.card (HyperCoord dims) := hp_path.length_lt
  rw [Fintype.card_pi] at hlen
  simp only [Fintype.card_fin] at hlen
  refine le_antisymm ?_ (vertexDist_le_hyperAnyDijkstra hw s K x)
  rw [← hp_len]
  exact hyperAnyDijkstra_le_walkLength_of_length_le w p (by omega)

end Papers.arxiv_2210_15421
