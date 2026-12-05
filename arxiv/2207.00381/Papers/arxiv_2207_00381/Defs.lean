module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Werner, Tim Zeitz, "Combining
   Predicted and Live Traffic with Time-Dependent A* Potentials", arXiv:2207.00381,
   https://arxiv.org/abs/2207.00381, DOI: https://doi.org/10.4230/LIPIcs.ESA.2022.89. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Lattice
public import TauCeti.Combinatorics.Digraph.ArrowWalk
import Mathlib.Tactic.Linarith

/-!
# Time-Dependent Road Networks, FIFO Property, and Combined Traffic Model

This module formalizes Section 2 (Preliminaries and Problem Model) and Appendix A of
Werner and Zeitz (`arXiv:2207.00381`, "Combining Predicted and Live Traffic with
Time-Dependent A* Potentials"):

* Simple directed graphs via Mathlib's `Digraph V` and walks via TauCeti's
  `TauCeti.ArrowWalk G.AdjHom s t`, together with the reversed digraph `reverseDigraph`.
* Time-dependent travel time functions `TDWeight G`, static weights `StaticWeight G`,
  path travel times `travelTime`, path arrival times `arrivalTime`, shortest-path travel
  times `tdDist` ($\mathcal{D}_w(s, t, \tau^{\mathrm{dep}})$), and shortest-path arrival
  times `tdArrival` ($\hat{\mathcal{D}}_w(s, t, \tau^{\mathrm{dep}})$).
* The First-In First-Out (FIFO) property `IsFIFOFun` / `IsFIFO`, its closure under path
  composition and shortest paths, weight monotonicity, and the **Prefix-Optimal Simple
  Shortest Path Theorem** (`exists_simple_prefixOptimal_walk`).
* A bridge `staticDist_eq_dijkstra_dist` linking static shortest-path distances on
  `Digraph (Fin n)` to `Cslib.Algorithms.Dijkstra.Instance.dist`.
* The combined predicted and live traffic model `combinedTravelTime` / `combinedWeight`
  ($c(e, \tau) = \max(p(e, \tau), \min(\ell(e), p(e, \tau^{\mathrm{end}}(e)) +
  \tau^{\mathrm{end}}(e) - \tau))$), including `pred_le_combinedTravelTime`, FIFO
  preservation (`isFIFO_combinedTravelTime`), switch-back to predicted traffic from
  $\tau^{\mathrm{end}}(e)$ onwards (`combinedTravelTime_eq_pred_of_ge`), and the
  blocked-edge ($\ell(e) = \infty$) waiting semantics (`blockedCombinedTravelTime`).
-/

public section

open TauCeti

namespace Papers.arxiv_2207_00381

universe u

/-! ### Directed graphs, reversal, and weight functions -/

/-- The reversed digraph $\overleftarrow{G} = (V, \overleftarrow{E})$ containing edge `v → u`
whenever `G` contains `u → v` (`main.tex:186`). -/
@[expose]
def reverseDigraph {V : Type u} (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

@[simp]
theorem reverseDigraph_adj {V : Type u} (G : Digraph V) (u v : V) :
    (reverseDigraph G).Adj u v ↔ G.Adj v u :=
  Iff.rfl

@[simp]
theorem reverseDigraph_reverse {V : Type u} (G : Digraph V) :
    reverseDigraph (reverseDigraph G) = G := by
  ext u v
  rfl

/-- A time-dependent edge travel-time function $w : E \to (\mathbb{Z} \to \mathbb{N})$ on a
digraph `G` (`main.tex:183`). -/
abbrev TDWeight {V : Type u} (G : Digraph V) :=
  ∀ ⦃u v : V⦄, G.Adj u v → ℤ → ℕ

/-- A time-independent (scalar) edge weight function $w : E \to \mathbb{N}$ on a digraph `G`
(`main.tex:185`). -/
abbrev StaticWeight {V : Type u} (G : Digraph V) :=
  ∀ ⦃u v : V⦄, G.Adj u v → ℕ

/-- Lift a time-independent weight function to a constant time-dependent weight function. -/
def staticToTD {V : Type u} {G : Digraph V} (w : StaticWeight G) : TDWeight G :=
  fun _ _ h _ ↦ w h

@[simp]
theorem staticToTD_apply {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {u v : V} (h : G.Adj u v) (τ : ℤ) :
    staticToTD w h τ = w h := by
  rfl

/-- The reversed time-independent weight function $\overleftarrow{w}(vu) = w(uv)$ on
$\overleftarrow{G}$ (`main.tex:188`). -/
def reverseStaticWeight {V : Type u} {G : Digraph V} (w : StaticWeight G) :
    StaticWeight (reverseDigraph G) :=
  fun _ _ h ↦ w h

@[simp]
theorem reverseStaticWeight_apply {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {u v : V} (h : G.Adj v u) :
    reverseStaticWeight w (u := u) (v := v) h = w h := by
  rfl

/-! ### Edge and path travel/arrival times -/

/-- The arrival time function $\hat{w}(uv, \tau) := w(uv, \tau) + \tau$ of a single edge
(`main.tex:879`). -/
def arrivalEdge {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v : V} (h : G.Adj u v) (τ : ℤ) : ℤ :=
  τ + (w h τ : ℤ)

/-- Unfolding equation for `arrivalEdge`. -/
theorem arrivalEdge_eq {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v : V} (h : G.Adj u v) (τ : ℤ) :
    arrivalEdge w h τ = τ + (w h τ : ℤ) := by
  rfl

/-- Every edge arrival time is at least the departure time. -/
theorem le_arrivalEdge {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v : V} (h : G.Adj u v) (τ : ℤ) :
    τ ≤ arrivalEdge w h τ := by
  rw [arrivalEdge_eq]
  omega

/-- Travel time $w(P, \tau)$ of a directed walk `p` departing at time `τ` (`main.tex:189`). -/
def travelTime {V : Type u} {G : Digraph V} (w : TDWeight G) {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → ℤ → ℕ
  | _, @Quiver.Path.nil _ .(_) .(s) => fun _ ↦ 0
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e => fun τ ↦
      travelTime w p τ + w e.down (τ + (travelTime w p τ : ℤ))

@[simp]
theorem travelTime_nil {V : Type u} {G : Digraph V} (w : TDWeight G) (s : V) (τ : ℤ) :
    travelTime w (ArrowWalk.nil (Q := G.AdjHom) s) τ = 0 := by
  rfl

@[simp]
theorem travelTime_cons {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s u v : V} (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u v) (τ : ℤ) :
    travelTime w (ArrowWalk.cons p e) τ =
      travelTime w p τ + w e.down (τ + (travelTime w p τ : ℤ)) := by
  rfl

/-- Arrival time $\hat{w}(P, \tau) := \tau + w(P, \tau)$ of a directed walk `p` departing at
time `τ` (`main.tex:880`). -/
def arrivalTime {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) : ℤ :=
  τ + (travelTime w p τ : ℤ)

@[simp]
theorem arrivalTime_nil {V : Type u} {G : Digraph V} (w : TDWeight G) (s : V) (τ : ℤ) :
    arrivalTime w (ArrowWalk.nil (Q := G.AdjHom) s) τ = τ := by
  simp [arrivalTime]

/-- Arrival time is departure time plus travel time. -/
theorem arrivalTime_eq_add_travelTime {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    arrivalTime w p τ = τ + (travelTime w p τ : ℤ) := by
  rfl

/-- Arrival time of a walk extended by one edge composes with `arrivalEdge`. -/
theorem arrivalTime_cons {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s u v : V} (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u v) (τ : ℤ) :
    arrivalTime w (ArrowWalk.cons p e) τ = arrivalEdge w e.down (arrivalTime w p τ) := by
  simp only [arrivalTime_eq_add_travelTime, travelTime_cons, arrivalEdge_eq, Nat.cast_add]
  omega

/-- Arrival time of a concatenated walk is function composition of arrival times
(`main.tex:880-881`). -/
theorem arrivalTime_comp {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s u t : V} (p : ArrowWalk G.AdjHom s u) (q : ArrowWalk G.AdjHom u t) (τ : ℤ) :
    arrivalTime w (ArrowWalk.comp p q) τ = arrivalTime w q (arrivalTime w p τ) := by
  induction q with
  | nil =>
    change arrivalTime w p τ = arrivalTime w (ArrowWalk.nil (Q := G.AdjHom) u) (arrivalTime w p τ)
    simp
  | cons q e ih =>
    change arrivalTime w (ArrowWalk.cons (ArrowWalk.comp p q) e) τ =
      arrivalTime w (ArrowWalk.cons q e) (arrivalTime w p τ)
    rw [arrivalTime_cons, ih, arrivalTime_cons]

/-- Travel time of a concatenated walk `p.comp q` departing at `τ`. -/
theorem travelTime_comp {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s u t : V} (p : ArrowWalk G.AdjHom s u) (q : ArrowWalk G.AdjHom u t) (τ : ℤ) :
    travelTime w (ArrowWalk.comp p q) τ =
      travelTime w p τ + travelTime w q (arrivalTime w p τ) := by
  have h := arrivalTime_comp w p q τ
  rw [arrivalTime_eq_add_travelTime, arrivalTime_eq_add_travelTime] at h
  rw [arrivalTime_eq_add_travelTime] at h ⊢
  omega

/-- Left-recursive travel-time equation matching `main.tex:189`:
$w((v_1, v_2, \dots, v_k), \tau) = w(v_1 v_2, \tau) + w((v_2, \dots, v_k),
\tau + w(v_1 v_2, \tau))$. -/
theorem travelTime_single_comp {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v t : V} (e : G.AdjHom u v) (q : ArrowWalk G.AdjHom v t) (τ : ℤ) :
    travelTime w (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) e) q) τ =
      w e.down τ + travelTime w q (τ + (w e.down τ : ℤ)) := by
  rw [travelTime_comp]
  simp [arrivalTime_eq_add_travelTime]

/-- Every walk arrival time is at least the departure time. -/
theorem le_arrivalTime {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    τ ≤ arrivalTime w p τ := by
  rw [arrivalTime_eq_add_travelTime]
  omega

/-- Static walk weight under a time-independent weight function. -/
def staticWalkWeight {V : Type u} {G : Digraph V} (w : StaticWeight G) {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → ℕ
  | _, @Quiver.Path.nil _ .(_) .(s) => 0
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e => staticWalkWeight w p + w e.down

@[simp]
theorem staticWalkWeight_nil {V : Type u} {G : Digraph V} (w : StaticWeight G) (s : V) :
    staticWalkWeight w (ArrowWalk.nil (Q := G.AdjHom) s) = 0 := by
  rfl

@[simp]
theorem staticWalkWeight_cons {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {s u v : V} (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u v) :
    staticWalkWeight w (ArrowWalk.cons p e) = staticWalkWeight w p + w e.down := by
  rfl

/-- Static walk weight is additive under walk concatenation. -/
theorem staticWalkWeight_comp {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {s u t : V} (p : ArrowWalk G.AdjHom s u) (q : ArrowWalk G.AdjHom u t) :
    staticWalkWeight w (ArrowWalk.comp p q) = staticWalkWeight w p + staticWalkWeight w q := by
  induction q with
  | nil =>
    change staticWalkWeight w p =
      staticWalkWeight w p + staticWalkWeight w (ArrowWalk.nil (Q := G.AdjHom) u)
    simp
  | cons q e ih =>
    change staticWalkWeight w (ArrowWalk.cons (ArrowWalk.comp p q) e) =
      staticWalkWeight w p + staticWalkWeight w (ArrowWalk.cons q e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons, ih, Nat.add_assoc]

/-- Time-dependent travel time for a lifted static weight equals `staticWalkWeight`. -/
theorem travelTime_staticToTD {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    travelTime (staticToTD w) p τ = staticWalkWeight w p := by
  induction p with
  | nil =>
    change travelTime (staticToTD w) (ArrowWalk.nil (Q := G.AdjHom) s) τ =
      staticWalkWeight w (ArrowWalk.nil (Q := G.AdjHom) s)
    simp
  | cons p e ih =>
    change travelTime (staticToTD w) (ArrowWalk.cons p e) τ =
      staticWalkWeight w (ArrowWalk.cons p e)
    simp [ih]

/-- Reversing a directed walk in `G` yields a directed walk in `reverseDigraph G`. -/
def reverseWalk {V : Type u} {G : Digraph V} {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → ArrowWalk (reverseDigraph G).AdjHom t s
  | _, @Quiver.Path.nil _ .(_) .(s) => ArrowWalk.nil (Q := (reverseDigraph G).AdjHom) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e =>
      ArrowWalk.comp
        (ArrowWalk.cons (ArrowWalk.nil (Q := (reverseDigraph G).AdjHom) _) ⟨e.down⟩)
        (reverseWalk p)

/-- Reversing a walk preserves its static weight under `reverseStaticWeight`. -/
theorem staticWalkWeight_reverseWalk {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) :
    staticWalkWeight (reverseStaticWeight w) (reverseWalk p) = staticWalkWeight w p := by
  induction p with
  | nil =>
    change staticWalkWeight (reverseStaticWeight w)
        (ArrowWalk.nil (Q := (reverseDigraph G).AdjHom) s) =
      staticWalkWeight w (ArrowWalk.nil (Q := G.AdjHom) s)
    simp
  | cons p e ih =>
    change staticWalkWeight (reverseStaticWeight w)
        (ArrowWalk.comp
          (ArrowWalk.cons (ArrowWalk.nil (Q := (reverseDigraph G).AdjHom) _) ⟨e.down⟩)
          (reverseWalk p)) =
      staticWalkWeight w (ArrowWalk.cons p e)
    rw [staticWalkWeight_comp, staticWalkWeight_cons, staticWalkWeight_nil, Nat.zero_add,
      reverseStaticWeight_apply, ih, staticWalkWeight_cons, Nat.add_comm]

/-! ### First-In First-Out (FIFO) property -/

/-- A travel-time function `f : ℤ → ℕ` satisfies the First-In First-Out (FIFO) property if
departing later never leads to an earlier arrival:
$\tau + f(\tau) \le (\tau + \epsilon) + f(\tau + \epsilon)$ for all $\epsilon \ge 0$
(`main.tex:192-193`). -/
def IsFIFOFun (f : ℤ → ℕ) : Prop :=
  ∀ (τ : ℤ) (ε : ℕ), τ + (f τ : ℤ) ≤ (τ + (ε : ℤ)) + (f (τ + (ε : ℤ)) : ℤ)

/-- `IsFIFOFun f` is equivalent to monotonicity of the arrival-time function `τ ↦ τ + f τ`. -/
theorem isFIFOFun_iff_monotone {f : ℤ → ℕ} :
    IsFIFOFun f ↔ Monotone (fun τ : ℤ ↦ τ + (f τ : ℤ)) := by
  constructor
  · intro hf τ₁ τ₂ hle
    have hdiff : τ₂ = τ₁ + ((τ₂ - τ₁).toNat : ℤ) := by omega
    dsimp only
    rw [hdiff]
    exact hf τ₁ (τ₂ - τ₁).toNat
  · intro hmono τ ε
    exact hmono (by omega)

/-- Constant travel-time functions satisfy FIFO. -/
theorem isFIFOFun_const (c : ℕ) : IsFIFOFun (fun _ ↦ c) := by
  rw [isFIFOFun_iff_monotone]
  intro τ₁ τ₂ hle
  dsimp only
  omega

/-- Pointwise minimum of two FIFO travel-time functions is FIFO. -/
theorem isFIFOFun_min {f g : ℤ → ℕ} (hf : IsFIFOFun f) (hg : IsFIFOFun g) :
    IsFIFOFun (fun τ ↦ min (f τ) (g τ)) := by
  rw [isFIFOFun_iff_monotone] at hf hg ⊢
  intro τ₁ τ₂ hle
  have h1 : τ₁ + (f τ₁ : ℤ) ≤ τ₂ + (f τ₂ : ℤ) := hf hle
  have h2 : τ₁ + (g τ₁ : ℤ) ≤ τ₂ + (g τ₂ : ℤ) := hg hle
  dsimp only
  omega

/-- Pointwise maximum of two FIFO travel-time functions is FIFO. -/
theorem isFIFOFun_max {f g : ℤ → ℕ} (hf : IsFIFOFun f) (hg : IsFIFOFun g) :
    IsFIFOFun (fun τ ↦ max (f τ) (g τ)) := by
  rw [isFIFOFun_iff_monotone] at hf hg ⊢
  intro τ₁ τ₂ hle
  have h1 : τ₁ + (f τ₁ : ℤ) ≤ τ₂ + (f τ₂ : ℤ) := hf hle
  have h2 : τ₁ + (g τ₁ : ℤ) ≤ τ₂ + (g τ₂ : ℤ) := hg hle
  dsimp only
  omega

/-- A time-dependent weight function `w` on `G` is FIFO if every edge travel-time function
satisfies `IsFIFOFun`. -/
def IsFIFO {V : Type u} (G : Digraph V) (w : TDWeight G) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v), IsFIFOFun (w h)

/-- Edgewise characterization of `IsFIFO`. -/
theorem isFIFO_iff {V : Type u} {G : Digraph V} {w : TDWeight G} :
    IsFIFO G w ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v), IsFIFOFun (w h) :=
  Iff.rfl

/-- Every static weight function is FIFO. -/
theorem isFIFO_staticToTD {V : Type u} (G : Digraph V) (w : StaticWeight G) :
    IsFIFO G (staticToTD w) :=
  fun _ _ h ↦ isFIFOFun_const (w h)

/-- In a FIFO digraph, every edge arrival-time function is monotone in departure time. -/
theorem arrivalEdge_mono {V : Type u} {G : Digraph V} {w : TDWeight G} (hw : IsFIFO G w)
    {u v : V} (h : G.Adj u v) : Monotone (arrivalEdge w h) :=
  isFIFOFun_iff_monotone.1 (hw h)

/-- In a FIFO digraph, every walk arrival-time function is monotone in departure time. -/
theorem arrivalTime_mono {V : Type u} {G : Digraph V} {w : TDWeight G} (hw : IsFIFO G w)
    {s t : V} (p : ArrowWalk G.AdjHom s t) : Monotone (arrivalTime w p) := by
  induction p with
  | nil =>
    intro τ₁ τ₂ hle
    change arrivalTime w (ArrowWalk.nil (Q := G.AdjHom) s) τ₁ ≤
      arrivalTime w (ArrowWalk.nil (Q := G.AdjHom) s) τ₂
    simpa using hle
  | cons p e ih =>
    intro τ₁ τ₂ hle
    change arrivalTime w (ArrowWalk.cons p e) τ₁ ≤ arrivalTime w (ArrowWalk.cons p e) τ₂
    rw [arrivalTime_cons, arrivalTime_cons]
    exact arrivalEdge_mono hw e.down (ih hle)

/-- In a FIFO digraph, every walk's travel-time function satisfies FIFO. -/
theorem isFIFOFun_travelTime {V : Type u} {G : Digraph V} {w : TDWeight G} (hw : IsFIFO G w)
    {s t : V} (p : ArrowWalk G.AdjHom s t) : IsFIFOFun (travelTime w p) :=
  isFIFOFun_iff_monotone.2 (arrivalTime_mono hw p)

/-- Pointwise comparison of FIFO weight functions implies comparison of walk arrival times. -/
theorem arrivalTime_mono_weight {V : Type u} {G : Digraph V} {w₁ w₂ : TDWeight G}
    (hw₁ : IsFIFO G w₁) (hle : ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), w₁ h τ ≤ w₂ h τ)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    arrivalTime w₁ p τ ≤ arrivalTime w₂ p τ := by
  induction p with
  | nil =>
    change arrivalTime w₁ (ArrowWalk.nil (Q := G.AdjHom) s) τ ≤
      arrivalTime w₂ (ArrowWalk.nil (Q := G.AdjHom) s) τ
    simp
  | cons p e ih =>
    change arrivalTime w₁ (ArrowWalk.cons p e) τ ≤ arrivalTime w₂ (ArrowWalk.cons p e) τ
    rw [arrivalTime_cons, arrivalTime_cons]
    calc arrivalEdge w₁ e.down (arrivalTime w₁ p τ)
        ≤ arrivalEdge w₁ e.down (arrivalTime w₂ p τ) := arrivalEdge_mono hw₁ e.down ih
      _ ≤ arrivalEdge w₂ e.down (arrivalTime w₂ p τ) := by
          rw [arrivalEdge_eq, arrivalEdge_eq]
          have := hle e.down (arrivalTime w₂ p τ)
          omega

/-- Pointwise comparison of FIFO weight functions implies comparison of walk travel times. -/
theorem travelTime_mono_weight {V : Type u} {G : Digraph V} {w₁ w₂ : TDWeight G}
    (hw₁ : IsFIFO G w₁) (hle : ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), w₁ h τ ≤ w₂ h τ)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    travelTime w₁ p τ ≤ travelTime w₂ p τ := by
  have h := arrivalTime_mono_weight hw₁ hle p τ
  rw [arrivalTime_eq_add_travelTime, arrivalTime_eq_add_travelTime] at h
  omega

/-- Monotonicity of static walk weights. -/
theorem staticWalkWeight_mono {V : Type u} {G : Digraph V} {w₁ w₂ : StaticWeight G}
    (hle : ∀ ⦃u v : V⦄ (h : G.Adj u v), w₁ h ≤ w₂ h)
    {s t : V} (p : ArrowWalk G.AdjHom s t) :
    staticWalkWeight w₁ p ≤ staticWalkWeight w₂ p := by
  induction p with
  | nil =>
    change staticWalkWeight w₁ (ArrowWalk.nil (Q := G.AdjHom) s) ≤
      staticWalkWeight w₂ (ArrowWalk.nil (Q := G.AdjHom) s)
    simp
  | cons p e ih =>
    change staticWalkWeight w₁ (ArrowWalk.cons p e) ≤ staticWalkWeight w₂ (ArrowWalk.cons p e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons]
    exact Nat.add_le_add ih (hle e.down)

/-! ### Shortest-path travel times and arrival times -/

/-- Lift addition of a departure time `τ : ℤ` and an extended nonnegative travel time in `ℕ∞`
to `WithTop ℤ`. -/
def addENat (τ : ℤ) : ℕ∞ → WithTop ℤ
  | (d : ℕ) => ((τ + (d : ℤ) : ℤ) : WithTop ℤ)
  | ⊤ => ⊤

@[simp]
theorem addENat_coe (τ : ℤ) (d : ℕ) : addENat τ (d : ℕ∞) = ((τ + (d : ℤ) : ℤ) : WithTop ℤ) := by
  rfl

@[simp]
theorem addENat_zero (τ : ℤ) : addENat τ 0 = (τ : WithTop ℤ) := by
  change addENat τ ((0 : ℕ) : ℕ∞) = (τ : WithTop ℤ)
  rw [addENat_coe]
  simp

@[simp]
theorem addENat_top (τ : ℤ) : addENat τ ⊤ = ⊤ := by
  rfl

/-- `addENat τ` is strictly monotone. -/
theorem addENat_strictMono (τ : ℤ) : StrictMono (addENat τ) := by
  intro x y hxy
  cases x with
  | top => exact absurd hxy not_top_lt
  | coe a =>
    cases y with
    | top => exact WithTop.coe_lt_top _
    | coe b =>
      simp only [addENat_coe, WithTop.coe_lt_coe]
      have hab : a < b := ENat.natCast_lt_natCast.1 hxy
      omega

/-- `addENat τ` is order-reflecting and monotone. -/
theorem addENat_le_iff (τ : ℤ) {x y : ℕ∞} : addENat τ x ≤ addENat τ y ↔ x ≤ y :=
  (addENat_strictMono τ).le_iff_le

/-- `addENat τ` is injective. -/
theorem addENat_injective (τ : ℤ) : Function.Injective (addENat τ) :=
  (addENat_strictMono τ).injective

/-- `addENat τ x = ⊤` iff `x = ⊤`. -/
theorem addENat_eq_top_iff (τ : ℤ) {x : ℕ∞} : addENat τ x = ⊤ ↔ x = ⊤ := by
  cases x <;> simp

/-- Shortest-path travel time $\mathcal{D}_w(s, t, \tau)$ in `ℕ∞`, equal to `⊤` when `t` is
unreachable from `s` (`main.tex:191`). -/
noncomputable def tdDist {V : Type u} (G : Digraph V) (w : TDWeight G)
    (s t : V) (τ : ℤ) : ℕ∞ :=
  ⨅ p : ArrowWalk G.AdjHom s t, (travelTime w p τ : ℕ∞)

/-- Shortest-path travel time $\mathcal{D}_w(s, t)$ for a static weight function. -/
noncomputable def staticDist {V : Type u} (G : Digraph V) (w : StaticWeight G)
    (s t : V) : ℕ∞ :=
  ⨅ p : ArrowWalk G.AdjHom s t, (staticWalkWeight w p : ℕ∞)

/-- Earliest arrival time $\hat{\mathcal{D}}_w(s, t, \tau) = \tau + \mathcal{D}_w(s, t, \tau)$
in `WithTop ℤ`. -/
noncomputable def tdArrival {V : Type u} (G : Digraph V) (w : TDWeight G)
    (s t : V) (τ : ℤ) : WithTop ℤ :=
  addENat τ (tdDist G w s t τ)

/-- Semantic equation expressing `tdArrival` in terms of `addENat` and `tdDist`. -/
theorem tdArrival_eq {V : Type u} (G : Digraph V) (w : TDWeight G)
    (s t : V) (τ : ℤ) :
    tdArrival G w s t τ = addENat τ (tdDist G w s t τ) := by
  rfl

/-- Lower-bound characterization for `tdDist`. -/
theorem le_tdDist_iff {V : Type u} {G : Digraph V} {w : TDWeight G}
    {s t : V} {τ : ℤ} {x : ℕ∞} :
    x ≤ tdDist G w s t τ ↔ ∀ p : ArrowWalk G.AdjHom s t, x ≤ (travelTime w p τ : ℕ∞) :=
  le_iInf_iff

/-- Lower-bound characterization for `staticDist`. -/
theorem le_staticDist_iff {V : Type u} {G : Digraph V} {w : StaticWeight G}
    {s t : V} {x : ℕ∞} :
    x ≤ staticDist G w s t ↔ ∀ p : ArrowWalk G.AdjHom s t, x ≤ (staticWalkWeight w p : ℕ∞) :=
  le_iInf_iff

/-- `tdArrival` is `⊤` iff `tdDist` is `⊤`. -/
theorem tdArrival_eq_top_iff {V : Type u} (G : Digraph V) (w : TDWeight G)
    (s t : V) (τ : ℤ) :
    tdArrival G w s t τ = ⊤ ↔ tdDist G w s t τ = ⊤ :=
  addENat_eq_top_iff τ

/-- `tdDist` for a lifted static weight equals `staticDist`. -/
theorem tdDist_staticToTD {V : Type u} (G : Digraph V) (w : StaticWeight G)
    (s t : V) (τ : ℤ) :
    tdDist G (staticToTD w) s t τ = staticDist G w s t := by
  simp only [tdDist, staticDist, travelTime_staticToTD]

/-- Shortest travel time from a vertex to itself is `0`. -/
@[simp]
theorem tdDist_self {V : Type u} (G : Digraph V) (w : TDWeight G) (s : V) (τ : ℤ) :
    tdDist G w s s τ = 0 :=
  le_antisymm (iInf_le_of_le (ArrowWalk.nil s) (by simp)) bot_le

/-- Shortest static distance from a vertex to itself is `0`. -/
@[simp]
theorem staticDist_self {V : Type u} (G : Digraph V) (w : StaticWeight G) (s : V) :
    staticDist G w s s = 0 :=
  le_antisymm (iInf_le_of_le (ArrowWalk.nil s) (by simp)) bot_le

/-- Earliest arrival time from a vertex to itself is the departure time. -/
@[simp]
theorem tdArrival_self {V : Type u} (G : Digraph V) (w : TDWeight G) (s : V) (τ : ℤ) :
    tdArrival G w s s τ = (τ : WithTop ℤ) := by
  simp [tdArrival]

/-- Every walk's travel time upper-bounds `tdDist`. -/
theorem tdDist_le_travelTime {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    tdDist G w s t τ ≤ (travelTime w p τ : ℕ∞) :=
  iInf_le _ p

/-- Every walk's arrival time upper-bounds `tdArrival`. -/
theorem tdArrival_le_arrivalTime {V : Type u} {G : Digraph V} (w : TDWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    tdArrival G w s t τ ≤ (arrivalTime w p τ : WithTop ℤ) := by
  rw [tdArrival, arrivalTime_eq_add_travelTime, ← addENat_coe, addENat_le_iff]
  exact tdDist_le_travelTime w p τ

/-- Every walk's static weight upper-bounds `staticDist`. -/
theorem staticDist_le_walkWeight {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) :
    staticDist G w s t ≤ (staticWalkWeight w p : ℕ∞) :=
  iInf_le _ p

/-- `tdDist` is `⊤` iff no walk connects `s` to `t`. -/
theorem tdDist_eq_top_iff {V : Type u} (G : Digraph V) (w : TDWeight G)
    (s t : V) (τ : ℤ) :
    tdDist G w s t τ = ⊤ ↔ IsEmpty (ArrowWalk G.AdjHom s t) := by
  constructor
  · intro h
    refine ⟨fun p ↦ ?_⟩
    have hle := tdDist_le_travelTime w p τ
    rw [h] at hle
    exact (ENat.natCast_ne_top _) (top_unique hle)
  · intro h
    simp [tdDist]

/-- Every finite `tdDist` value is attained by an actual walk in `G`. -/
theorem exists_walk_tdDist_eq {V : Type u} {G : Digraph V} {w : TDWeight G}
    {s t : V} {τ : ℤ} {d : ℕ} (hd : tdDist G w s t τ = d) :
    ∃ p : ArrowWalk G.AdjHom s t, travelTime w p τ = d := by
  classical
  have hne : Nonempty (ArrowWalk G.AdjHom s t) := by
    by_contra h
    have he : IsEmpty (ArrowWalk G.AdjHom s t) := not_nonempty_iff.1 h
    have htop := (tdDist_eq_top_iff G w s t τ).2 he
    rw [hd] at htop
    exact ENat.natCast_ne_top d htop
  have hex : ∃ n : ℕ, ∃ p : ArrowWalk G.AdjHom s t, travelTime w p τ = n :=
    let ⟨p⟩ := hne; ⟨travelTime w p τ, p, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hm_eq : tdDist G w s t τ = (Nat.find hex : ℕ∞) := by
    apply le_antisymm
    · rw [← hp]
      exact tdDist_le_travelTime w p τ
    · refine le_iInf fun q ↦ ENat.natCast_le_natCast.2 ?_
      exact Nat.find_min' hex ⟨q, rfl⟩
  rw [hd] at hm_eq
  exact ⟨p, hp.trans (ENat.natCast_inj.1 hm_eq).symm⟩

/-- Every finite `tdArrival` value is attained by an actual walk in `G`. -/
theorem exists_walk_tdArrival_eq {V : Type u} {G : Digraph V} {w : TDWeight G}
    {s t : V} {τ a : ℤ} (ha : tdArrival G w s t τ = (a : WithTop ℤ)) :
    ∃ p : ArrowWalk G.AdjHom s t, arrivalTime w p τ = a := by
  cases h : tdDist G w s t τ with
  | top =>
    simp [tdArrival, h] at ha
  | coe d =>
    obtain ⟨p, hp⟩ := exists_walk_tdDist_eq h
    refine ⟨p, ?_⟩
    rw [tdArrival, h, addENat_coe, WithTop.coe_eq_coe] at ha
    rw [arrivalTime_eq_add_travelTime, hp, ha]

/-- Every finite `staticDist` value is attained by an actual walk in `G`. -/
theorem exists_walk_staticDist_eq {V : Type u} {G : Digraph V} {w : StaticWeight G}
    {s t : V} {d : ℕ} (hd : staticDist G w s t = d) :
    ∃ p : ArrowWalk G.AdjHom s t, staticWalkWeight w p = d := by
  rw [← tdDist_staticToTD G w s t 0] at hd
  obtain ⟨p, hp⟩ := exists_walk_tdDist_eq hd
  exact ⟨p, by simpa [travelTime_staticToTD] using hp⟩

/-- Reversing a digraph and its static weights swaps the endpoints of `staticDist`. -/
theorem staticDist_reverse {V : Type u} (G : Digraph V) (w : StaticWeight G) (s t : V) :
    staticDist (reverseDigraph G) (reverseStaticWeight w) t s = staticDist G w s t := by
  apply le_antisymm
  · refine le_iInf fun p ↦ ?_
    calc staticDist (reverseDigraph G) (reverseStaticWeight w) t s
        ≤ (staticWalkWeight (reverseStaticWeight w) (reverseWalk p) : ℕ∞) :=
          staticDist_le_walkWeight _ _
      _ = (staticWalkWeight w p : ℕ∞) := by rw [staticWalkWeight_reverseWalk]
  · refine le_iInf fun q ↦ ?_
    let qrev : ArrowWalk (reverseDigraph (reverseDigraph G)).AdjHom s t :=
      reverseWalk (G := reverseDigraph G) q
    have hw : staticWalkWeight w qrev = staticWalkWeight (reverseStaticWeight w) q := by
      have h1 := staticWalkWeight_reverseWalk (G := reverseDigraph G) (reverseStaticWeight w) q
      exact h1
    calc staticDist G w s t
        ≤ (staticWalkWeight w qrev : ℕ∞) := staticDist_le_walkWeight _ qrev
      _ = (staticWalkWeight (reverseStaticWeight w) q : ℕ∞) := by rw [hw]

/-- Shortest-path arrival time is monotone in departure time when `w` is FIFO. -/
theorem tdArrival_mono {V : Type u} {G : Digraph V} {w : TDWeight G} (hw : IsFIFO G w)
    (s t : V) : Monotone (tdArrival G w s t) := by
  intro τ₁ τ₂ hle
  cases h₂ : tdDist G w s t τ₂ with
  | top => simp [tdArrival, h₂]
  | coe d₂ =>
    obtain ⟨p, hp⟩ := exists_walk_tdDist_eq h₂
    calc tdArrival G w s t τ₁
        ≤ (arrivalTime w p τ₁ : WithTop ℤ) := tdArrival_le_arrivalTime w p τ₁
      _ ≤ (arrivalTime w p τ₂ : WithTop ℤ) := WithTop.coe_le_coe.2 (arrivalTime_mono hw p hle)
      _ = tdArrival G w s t τ₂ := by
          rw [tdArrival, h₂, addENat_coe, arrivalTime_eq_add_travelTime, hp]

/-- Pointwise comparison of FIFO weight functions transfers to `tdDist`. -/
theorem tdDist_mono_weight {V : Type u} {G : Digraph V} {w₁ w₂ : TDWeight G}
    (hw₁ : IsFIFO G w₁) (hle : ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), w₁ h τ ≤ w₂ h τ)
    (s t : V) (τ : ℤ) :
    tdDist G w₁ s t τ ≤ tdDist G w₂ s t τ := by
  refine le_iInf fun p ↦ ?_
  exact le_trans (tdDist_le_travelTime w₁ p τ)
    (ENat.natCast_le_natCast.2 (travelTime_mono_weight hw₁ hle p τ))

/-- Pointwise comparison of static weight functions transfers to `staticDist`. -/
theorem staticDist_mono_weight {V : Type u} {G : Digraph V} {w₁ w₂ : StaticWeight G}
    (hle : ∀ ⦃u v : V⦄ (h : G.Adj u v), w₁ h ≤ w₂ h) (s t : V) :
    staticDist G w₁ s t ≤ staticDist G w₂ s t := by
  rw [← tdDist_staticToTD G w₁ s t 0, ← tdDist_staticToTD G w₂ s t 0]
  exact tdDist_mono_weight (isFIFO_staticToTD G w₁) (fun _ _ h _ ↦ hle h) s t 0

/-- Forward edge relaxation inequality for `tdDist` in a FIFO digraph. -/
theorem tdDist_le_add_edge {V : Type u} {G : Digraph V} {w : TDWeight G}
    {s u v : V} {τ : ℤ} {du : ℕ} (hdu : tdDist G w s u τ = du) (h : G.Adj u v) :
    tdDist G w s v τ ≤ (du + w h (τ + (du : ℤ)) : ℕ) := by
  obtain ⟨p, hp⟩ := exists_walk_tdDist_eq hdu
  have hle := tdDist_le_travelTime w (ArrowWalk.cons p ⟨h⟩) τ
  rw [travelTime_cons, hp] at hle
  exact hle

/-- Backward Bellman / triangle inequality for `tdDist`. -/
theorem tdDist_le_edge_add {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v t : V} (h : G.Adj u v) (τ : ℤ) :
    tdDist G w u t τ ≤ (w h τ : ℕ∞) + tdDist G w v t (arrivalEdge w h τ) := by
  cases hd : tdDist G w v t (arrivalEdge w h τ) with
  | top => simp
  | coe dv =>
    obtain ⟨q, hq⟩ := exists_walk_tdDist_eq hd
    have hle := tdDist_le_travelTime w
      (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) ⟨h⟩) q) τ
    rw [travelTime_single_comp, ← arrivalEdge_eq, hq] at hle
    simpa [Nat.cast_add] using hle

/-- Triangle inequality for `staticDist`. -/
theorem staticDist_le_edge_add {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {u v t : V} (h : G.Adj u v) :
    staticDist G w u t ≤ (w h : ℕ∞) + staticDist G w v t := by
  have htd := tdDist_le_edge_add (t := t) (staticToTD w) h 0
  simpa [tdDist_staticToTD] using htd

/-- Triangle inequality along a concatenation for `staticDist`. -/
theorem staticDist_triangle {V : Type u} {G : Digraph V} (w : StaticWeight G) (s u t : V) :
    staticDist G w s t ≤ staticDist G w s u + staticDist G w u t := by
  cases h₁ : staticDist G w s u with
  | top => simp
  | coe d₁ =>
    cases h₂ : staticDist G w u t with
    | top => simp
    | coe d₂ =>
      obtain ⟨p, hp⟩ := exists_walk_staticDist_eq h₁
      obtain ⟨q, hq⟩ := exists_walk_staticDist_eq h₂
      calc staticDist G w s t
          ≤ (staticWalkWeight w (ArrowWalk.comp p q) : ℕ∞) :=
            staticDist_le_walkWeight w (ArrowWalk.comp p q)
        _ = (d₁ : ℕ∞) + (d₂ : ℕ∞) := by rw [staticWalkWeight_comp, hp, hq, Nat.cast_add]

/-! ### Prefix-optimal simple shortest paths in FIFO digraphs -/

/-- A walk `p` from `s` to `t` is *prefix-optimal* for departure time `τ` if every prefix of `p`
achieves the exact shortest arrival time from `s` at `τ`. -/
def IsPrefixOptimal {V : Type u} {G : Digraph V} (w : TDWeight G) (τ : ℤ) {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → Prop
  | _, @Quiver.Path.nil _ .(_) .(s) => True
  | t, @Quiver.Path.cons _ .(_) .(s) _ _ p e =>
      IsPrefixOptimal w τ p ∧
        tdArrival G w s t τ = (arrivalTime w (ArrowWalk.cons p e) τ : WithTop ℤ)

@[simp]
theorem isPrefixOptimal_nil {V : Type u} {G : Digraph V} (w : TDWeight G) (τ : ℤ) (s : V) :
    IsPrefixOptimal w τ (ArrowWalk.nil (Q := G.AdjHom) s) := by
  trivial

/-- Cons characterization of `IsPrefixOptimal`. -/
theorem isPrefixOptimal_cons_iff {V : Type u} {G : Digraph V} (w : TDWeight G) (τ : ℤ)
    {s u t : V} (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u t) :
    IsPrefixOptimal w τ (ArrowWalk.cons p e) ↔
      IsPrefixOptimal w τ p ∧
        tdArrival G w s t τ = (arrivalTime w (ArrowWalk.cons p e) τ : WithTop ℤ) := by
  rfl

/-- Dropping the final edge of a prefix-optimal walk preserves prefix-optimality. -/
theorem IsPrefixOptimal.of_cons {V : Type u} {G : Digraph V} {w : TDWeight G} {τ : ℤ}
    {s u t : V} {p : ArrowWalk G.AdjHom s u} {e : G.AdjHom u t}
    (hp : IsPrefixOptimal w τ (ArrowWalk.cons p e)) : IsPrefixOptimal w τ p :=
  ((isPrefixOptimal_cons_iff w τ p e).1 hp).1

/-- A prefix-optimal walk attains the exact shortest arrival time at its endpoint. -/
theorem IsPrefixOptimal.arrivalTime_eq {V : Type u} {G : Digraph V} {w : TDWeight G} {τ : ℤ}
    {s t : V} {p : ArrowWalk G.AdjHom s t} (hp : IsPrefixOptimal w τ p) :
    tdArrival G w s t τ = (arrivalTime w p τ : WithTop ℤ) := by
  cases p with
  | nil => simp
  | cons p e => exact hp.2

/-- A prefix-optimal walk attains the exact shortest travel time at its endpoint. -/
theorem IsPrefixOptimal.travelTime_eq {V : Type u} {G : Digraph V} {w : TDWeight G} {τ : ℤ}
    {s t : V} {p : ArrowWalk G.AdjHom s t} (hp : IsPrefixOptimal w τ p) :
    tdDist G w s t τ = (travelTime w p τ : ℕ∞) := by
  have ha := hp.arrivalTime_eq
  rw [tdArrival, arrivalTime_eq_add_travelTime, ← addENat_coe] at ha
  exact addENat_injective τ ha

/-- Every prefix of a prefix-optimal walk (viewed via decomposition `p.comp q`) is prefix-optimal.
-/
theorem IsPrefixOptimal.of_comp_left {V : Type u} {G : Digraph V} {w : TDWeight G} {τ : ℤ}
    {s u t : V} {p : ArrowWalk G.AdjHom s u} {q : ArrowWalk G.AdjHom u t}
    (hpq : IsPrefixOptimal w τ (ArrowWalk.comp p q)) : IsPrefixOptimal w τ p := by
  induction q with
  | nil => exact hpq
  | cons q e ih => exact ih hpq.1

/-- Every suffix of a prefix-optimal walk achieves the exact shortest travel time from its start
vertex at the optimal arrival time there. -/
theorem IsPrefixOptimal.suffix_travelTime_eq {V : Type u} {G : Digraph V} {w : TDWeight G}
    {τ : ℤ} {s u t : V} {p : ArrowWalk G.AdjHom s u} {q : ArrowWalk G.AdjHom u t}
    (hpq : IsPrefixOptimal w τ (ArrowWalk.comp p q)) :
    tdDist G w u t (arrivalTime w p τ) = (travelTime w q (arrivalTime w p τ) : ℕ∞) := by
  apply le_antisymm (tdDist_le_travelTime w q _)
  refine le_iInf fun q' ↦ ?_
  have hopt := hpq.arrivalTime_eq
  have hle := tdArrival_le_arrivalTime w (ArrowWalk.comp p q') τ
  rw [hopt, WithTop.coe_le_coe, arrivalTime_comp, arrivalTime_comp] at hle
  rw [arrivalTime_eq_add_travelTime w q (arrivalTime w p τ),
    arrivalTime_eq_add_travelTime w q' (arrivalTime w p τ)] at hle
  exact ENat.natCast_le_natCast.2 (by omega)

private theorem exists_simple_prefixOptimal_of_prefixOptimal {V : Type u} {G : Digraph V}
    {w : TDWeight G} {τ : ℤ} {s t : V} (p : ArrowWalk G.AdjHom s t)
    (hp : IsPrefixOptimal w τ p) :
    ∃ q : ArrowWalk G.AdjHom s t, ArrowWalk.IsPath q ∧ IsPrefixOptimal w τ q ∧
      ArrowWalk.length q ≤ ArrowWalk.length p := by
  classical
  suffices ∀ (n : ℕ) {t : V} (p : ArrowWalk G.AdjHom s t), ArrowWalk.length p ≤ n →
      IsPrefixOptimal w τ p →
      ∃ q : ArrowWalk G.AdjHom s t, ArrowWalk.IsPath q ∧ IsPrefixOptimal w τ q ∧
        ArrowWalk.length q ≤ ArrowWalk.length p from
    this (ArrowWalk.length p) p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro t p hlen _
    cases p with
    | nil =>
      exact ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s, isPrefixOptimal_nil w τ s, le_rfl⟩
    | cons p e => simp [ArrowWalk.length] at hlen
  | succ n ih =>
    intro t p hlen hp
    cases p with
    | nil =>
      exact ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s, isPrefixOptimal_nil w τ s, le_rfl⟩
    | @cons u _ p e =>
      have hplen : ArrowWalk.length p ≤ n := by
        simp only [ArrowWalk.length, Quiver.Path.length_cons] at hlen ⊢
        omega
      obtain ⟨q, hqPath, hqOpt, hqLen⟩ := ih p hplen hp.1
      have hqArr : arrivalTime w q τ = arrivalTime w p τ := by
        have h1 := hqOpt.arrivalTime_eq
        have h2 := hp.1.arrivalTime_eq
        rw [h1] at h2
        exact WithTop.coe_inj.1 h2
      have hqeOpt : IsPrefixOptimal w τ (ArrowWalk.cons q e) := by
        refine (isPrefixOptimal_cons_iff w τ q e).2 ⟨hqOpt, ?_⟩
        rw [hp.2, arrivalTime_cons, arrivalTime_cons, hqArr]
      by_cases ht : t ∈ ArrowWalk.vertices q
      · have hprefix : ∀ {x : V} (r : ArrowWalk G.AdjHom s x),
            IsPrefixOptimal w τ r → ArrowWalk.IsPath r → t ∈ ArrowWalk.vertices r →
            ∃ r' : ArrowWalk G.AdjHom s t, ArrowWalk.IsPath r' ∧ IsPrefixOptimal w τ r' ∧
              ArrowWalk.length r' ≤ ArrowWalk.length r := by
          intro x r hrOpt hrPath hmem
          induction r with
          | nil =>
            simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hmem
            rcases hmem with rfl
            exact ⟨ArrowWalk.nil t, ArrowWalk.isPath_nil t, isPrefixOptimal_nil w τ t, le_rfl⟩
          | @cons y z r' e' ihr =>
            change t ∈ ArrowWalk.vertices (ArrowWalk.cons r' e') at hmem
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
              List.mem_singleton] at hmem
            rcases hmem with hmem | rfl
            · have hr'Path : ArrowWalk.IsPath r' := by
                rw [ArrowWalk.isPath_def] at hrPath ⊢
                change (ArrowWalk.vertices (ArrowWalk.cons r' e')).Nodup at hrPath
                rw [ArrowWalk.vertices_cons, List.concat_eq_append] at hrPath
                exact (List.nodup_append.1 hrPath).1
              obtain ⟨q', h1, h2, h3⟩ := ihr hrOpt.1 hr'Path hmem
              exact ⟨q', h1, h2, le_trans h3 (Nat.le_succ _)⟩
            · exact ⟨ArrowWalk.cons r' e', hrPath, hrOpt, le_rfl⟩
        obtain ⟨q', h1, h2, h3⟩ := hprefix q hqOpt hqPath ht
        refine ⟨q', h1, h2, ?_⟩
        calc ArrowWalk.length q' ≤ ArrowWalk.length q := h3
          _ ≤ ArrowWalk.length p := hqLen
          _ ≤ ArrowWalk.length (ArrowWalk.cons p e) := Nat.le_succ _
      · refine ⟨ArrowWalk.cons q e, ?_, hqeOpt, ?_⟩
        · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
            List.nodup_append]
          refine ⟨(ArrowWalk.isPath_def q).1 hqPath, List.nodup_singleton t, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy
          subst hy; subst hxy
          exact ht hx
        · simp only [ArrowWalk.length, Quiver.Path.length_cons]
          exact Nat.succ_le_succ hqLen

/-- **Prefix-Optimal Simple Shortest Path Theorem**: in any FIFO digraph, whenever `t` is
reachable from `s` at departure time `τ`, there exists a simple (`IsPath`) prefix-optimal walk
from `s` to `t` achieving the shortest travel time `tdDist G w s t τ`. -/
theorem exists_simple_prefixOptimal_walk {V : Type u} {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {s t : V} {τ : ℤ} {d : ℕ} (hd : tdDist G w s t τ = d) :
    ∃ p : ArrowWalk G.AdjHom s t, ArrowWalk.IsPath p ∧ IsPrefixOptimal w τ p ∧
      travelTime w p τ = d := by
  classical
  have hbuild : ∀ (d₀ len₀ : ℕ) {t : V}, tdDist G w s t τ = d₀ →
      (∃ p : ArrowWalk G.AdjHom s t, travelTime w p τ = d₀ ∧ ArrowWalk.length p ≤ len₀) →
      ∃ q : ArrowWalk G.AdjHom s t, IsPrefixOptimal w τ q := by
    intro d₀
    induction d₀ using Nat.strong_induction_on with
    | ind d₀ ihd =>
      intro len₀
      induction len₀ using Nat.strong_induction_on with
      | ind len₀ ihlen =>
        intro t hdt ⟨p, hpTime, hpLen⟩
        cases p with
        | nil => exact ⟨ArrowWalk.nil s, isPrefixOptimal_nil w τ s⟩
        | @cons u _ p' e =>
          have hp'_le_d : travelTime w p' τ ≤ d₀ := by
            change travelTime w (ArrowWalk.cons p' e) τ = d₀ at hpTime
            rw [travelTime_cons] at hpTime
            omega
          cases hu : tdDist G w s u τ with
          | top =>
            have hle := tdDist_le_travelTime w p' τ
            rw [hu] at hle
            exact absurd (top_unique hle) (ENat.natCast_ne_top _)
          | coe du =>
            have hdu_le : du ≤ travelTime w p' τ := by
              have hle := tdDist_le_travelTime w p' τ
              rw [hu] at hle
              exact ENat.natCast_le_natCast.1 hle
            have hq_ex : ∃ q : ArrowWalk G.AdjHom s u, IsPrefixOptimal w τ q := by
              by_cases hlt : du < d₀
              · obtain ⟨r, hr⟩ := exists_walk_tdDist_eq hu
                exact ihd du hlt (ArrowWalk.length r) hu ⟨r, hr, le_rfl⟩
              · have hdu_eq : du = d₀ := by omega
                have hp'_eq : travelTime w p' τ = d₀ := by omega
                have hlen_lt : ArrowWalk.length p' < len₀ := by
                  simp only [ArrowWalk.length, Quiver.Path.length_cons] at hpLen ⊢
                  omega
                exact ihlen (ArrowWalk.length p') hlen_lt (hdu_eq ▸ hu) ⟨p', hp'_eq, le_rfl⟩
            obtain ⟨q, hq⟩ := hq_ex
            refine ⟨ArrowWalk.cons q e, (isPrefixOptimal_cons_iff w τ q e).2 ⟨hq, ?_⟩⟩
            have hq_arr : arrivalTime w q τ ≤ arrivalTime w p' τ := by
              have h1 := hq.arrivalTime_eq
              have h2 := tdArrival_le_arrivalTime w p' τ
              rw [h1, WithTop.coe_le_coe] at h2
              exact h2
            have hstep : arrivalTime w (ArrowWalk.cons q e) τ ≤
                arrivalTime w (ArrowWalk.cons p' e) τ := by
              rw [arrivalTime_cons, arrivalTime_cons]
              exact arrivalEdge_mono hw e.down hq_arr
            apply le_antisymm (tdArrival_le_arrivalTime w (ArrowWalk.cons q e) τ)
            calc (arrivalTime w (ArrowWalk.cons q e) τ : WithTop ℤ)
                ≤ (arrivalTime w (ArrowWalk.cons p' e) τ : WithTop ℤ) :=
                  WithTop.coe_le_coe.2 hstep
              _ = tdArrival G w s t τ := by
                  rw [tdArrival, hdt, addENat_coe, arrivalTime_eq_add_travelTime, hpTime]
  obtain ⟨p0, hp0⟩ := exists_walk_tdDist_eq hd
  obtain ⟨q0, hq0⟩ := hbuild d (ArrowWalk.length p0) hd ⟨p0, hp0, le_rfl⟩
  obtain ⟨q, hqPath, hqOpt, _⟩ := exists_simple_prefixOptimal_of_prefixOptimal q0 hq0
  have hqt : travelTime w q τ = d := by
    have h1 := hqOpt.travelTime_eq
    rw [hd] at h1
    exact (ENat.natCast_inj.1 h1).symm
  exact ⟨q, hqPath, hqOpt, hqt⟩

/-! ### Bridge to `Cslib.Algorithms.Dijkstra.Instance` -/

/-- The underlying digraph of a `Cslib.Algorithms.Dijkstra.Instance`, with an edge `u → v`
whenever `I.weight u v` is `some c`. -/
@[expose]
def dijkstraDigraph (I : Cslib.Algorithms.Dijkstra.Instance) : Digraph (Fin I.n) where
  Adj u v := (I.weight u v).isSome

/-- Static edge weight extracted from a `Cslib.Algorithms.Dijkstra.Instance`. -/
def dijkstraStaticWeight (I : Cslib.Algorithms.Dijkstra.Instance) :
    StaticWeight (dijkstraDigraph I) :=
  fun _ _ h ↦ (I.weight _ _).get h

private def toDijkstraPath (I : Cslib.Algorithms.Dijkstra.Instance) {u : Fin I.n} :
    ∀ {v : Fin I.n}, ArrowWalk (dijkstraDigraph I).AdjHom u v →
      Quiver.Path (V := I.Vertex) u v
  | _, @Quiver.Path.nil _ .(_) .(u) => @Quiver.Path.nil I.Vertex _ u
  | _, @Quiver.Path.cons _ .(_) .(u) _ _ p e =>
      @Quiver.Path.cons I.Vertex _ u _ _ (toDijkstraPath I p)
        ⟨(I.weight _ _).get e.down, (Option.some_get e.down).symm⟩

private theorem addWeight_toDijkstraPath (I : Cslib.Algorithms.Dijkstra.Instance)
    {u v : Fin I.n} (p : ArrowWalk (dijkstraDigraph I).AdjHom u v) :
    (toDijkstraPath I p).addWeight I.arrowWeight =
      (staticWalkWeight (dijkstraStaticWeight I) p : ℕ∞) := by
  induction p with
  | nil =>
    have h1 : Quiver.Path.addWeight I.arrowWeight
        (@Quiver.Path.nil I.Vertex _ (u : I.Vertex)) = 0 :=
      Quiver.Path.addWeight_nil I.arrowWeight (u : I.Vertex)
    change Quiver.Path.addWeight I.arrowWeight (@Quiver.Path.nil I.Vertex _ (u : I.Vertex)) =
      (staticWalkWeight (dijkstraStaticWeight I) (ArrowWalk.nil (Q := _) u) : ℕ∞)
    rw [h1, staticWalkWeight_nil]
    rfl
  | @cons b c p e ih =>
    let arr : @Quiver.Hom I.Vertex _ b c :=
      ⟨(I.weight b c).get e.down, (Option.some_get e.down).symm⟩
    have h1 : Quiver.Path.addWeight I.arrowWeight
        (@Quiver.Path.cons I.Vertex _ (u : I.Vertex) (b : I.Vertex) (c : I.Vertex)
          (toDijkstraPath I p) arr) =
        Quiver.Path.addWeight I.arrowWeight (toDijkstraPath I p) + I.arrowWeight arr :=
      Quiver.Path.addWeight_cons I.arrowWeight (toDijkstraPath I p) arr
    change Quiver.Path.addWeight I.arrowWeight
        (@Quiver.Path.cons I.Vertex _ (u : I.Vertex) (b : I.Vertex) (c : I.Vertex)
          (toDijkstraPath I p) arr) =
      (staticWalkWeight (dijkstraStaticWeight I) (ArrowWalk.cons p e) : ℕ∞)
    rw [h1, ih, staticWalkWeight_cons, Nat.cast_add]
    rfl

private def ofDijkstraPath (I : Cslib.Algorithms.Dijkstra.Instance) {u : I.Vertex} :
    ∀ {v : I.Vertex}, Quiver.Path (V := I.Vertex) u v →
      ArrowWalk (dijkstraDigraph I).AdjHom (u : Fin I.n) (v : Fin I.n)
  | _, Quiver.Path.nil => ArrowWalk.nil (Q := (dijkstraDigraph I).AdjHom) (u : Fin I.n)
  | _, Quiver.Path.cons p e =>
      ArrowWalk.cons (ofDijkstraPath I p) ⟨Option.isSome_iff_exists.2 ⟨e.1, e.2⟩⟩

private theorem staticWalkWeight_ofDijkstraPath (I : Cslib.Algorithms.Dijkstra.Instance)
    {u v : I.Vertex} (p : Quiver.Path (V := I.Vertex) u v) :
    (staticWalkWeight (dijkstraStaticWeight I) (ofDijkstraPath I p) : ℕ∞) =
      p.addWeight I.arrowWeight := by
  induction p with
  | nil =>
    have h0 : staticWalkWeight (dijkstraStaticWeight I)
        (ArrowWalk.nil (Q := (dijkstraDigraph I).AdjHom) (u : Fin I.n)) = 0 :=
      staticWalkWeight_nil _ _
    change (staticWalkWeight (dijkstraStaticWeight I)
        (ArrowWalk.nil (Q := (dijkstraDigraph I).AdjHom) (u : Fin I.n)) : ℕ∞) =
      Quiver.Path.addWeight I.arrowWeight Quiver.Path.nil
    rw [h0, Quiver.Path.addWeight_nil]
    rfl
  | @cons b c p e ih =>
    have hcons : staticWalkWeight (dijkstraStaticWeight I)
        (ArrowWalk.cons (ofDijkstraPath I p) ⟨Option.isSome_iff_exists.2 ⟨e.1, e.2⟩⟩) =
        staticWalkWeight (dijkstraStaticWeight I) (ofDijkstraPath I p) +
          dijkstraStaticWeight I (u := (b : Fin I.n)) (v := (c : Fin I.n))
            (Option.isSome_iff_exists.2 ⟨e.1, e.2⟩) :=
      staticWalkWeight_cons _ _ _
    change (staticWalkWeight (dijkstraStaticWeight I)
        (ArrowWalk.cons (ofDijkstraPath I p) ⟨Option.isSome_iff_exists.2 ⟨e.1, e.2⟩⟩) : ℕ∞) =
      Quiver.Path.addWeight I.arrowWeight (Quiver.Path.cons p e)
    rw [hcons, Nat.cast_add, ih, Quiver.Path.addWeight_cons]
    congr 1
    have hget : (I.weight b c).get (Option.isSome_iff_exists.2 ⟨e.1, e.2⟩) = e.1 := by
      simp [e.2]
    exact congrArg (Nat.cast : ℕ → ℕ∞) hget

/-- Bridge theorem: `staticDist` on `(dijkstraDigraph I, dijkstraStaticWeight I)` coincides
with `Cslib.Algorithms.Dijkstra.Instance.dist`. -/
theorem staticDist_eq_dijkstra_dist (I : Cslib.Algorithms.Dijkstra.Instance) (u v : Fin I.n) :
    staticDist (dijkstraDigraph I) (dijkstraStaticWeight I) u v = I.dist u v := by
  apply le_antisymm
  · refine le_iInf fun p ↦ ?_
    rw [← staticWalkWeight_ofDijkstraPath I p]
    exact staticDist_le_walkWeight _ (ofDijkstraPath I p)
  · refine le_iInf fun p ↦ ?_
    rw [← addWeight_toDijkstraPath I p]
    exact iInf_le _ (toDijkstraPath I p)

/-! ### Combined predicted and live traffic model (§2.1 & Appendix A) -/

/-- The combined travel-time function for an edge with predicted traffic `p`, live travel time
`live`, and expected incident end time `tEnd` (`main.tex:244`):
$$c(e, \tau) = \max\bigl(p(e, \tau),\ \min\bigl(\ell(e),\ p(e, \tau^{\mathrm{end}}(e)) +
\tau^{\mathrm{end}}(e) - \tau\bigr)\bigr).$$ -/
def combinedTravelTime (p : ℤ → ℕ) (live : ℕ) (tEnd : ℤ) (τ : ℤ) : ℕ :=
  max (p τ) (min live ((p tEnd : ℤ) + tEnd - τ).toNat)

/-- Over `ℤ`, `combinedTravelTime` matches the exact formula in `main.tex:244` without
truncation artifacts. -/
theorem combinedTravelTime_coe_eq (p : ℤ → ℕ) (live : ℕ) (tEnd τ : ℤ) :
    (combinedTravelTime p live tEnd τ : ℤ) =
      max (p τ : ℤ) (min (live : ℤ) ((p tEnd : ℤ) + tEnd - τ)) := by
  simp only [combinedTravelTime, Nat.cast_max, Nat.cast_min]
  by_cases h : 0 ≤ (p tEnd : ℤ) + tEnd - τ
  · rw [Int.toNat_of_nonneg h]
  · have hneg : (p tEnd : ℤ) + tEnd - τ < 0 := Int.lt_of_not_ge h
    have htoNat : ((p tEnd : ℤ) + tEnd - τ).toNat = 0 := Int.toNat_of_nonpos hneg.le
    rw [htoNat]
    omega

/-- Combined arrival time equals $\max(\tau + p(\tau), \min(\tau + \ell, \tau^{\mathrm{end}} +
p(\tau^{\mathrm{end}})))$. -/
theorem arrival_combinedTravelTime (p : ℤ → ℕ) (live : ℕ) (tEnd τ : ℤ) :
    τ + (combinedTravelTime p live tEnd τ : ℤ) =
      max (τ + (p τ : ℤ)) (min (τ + (live : ℤ)) (tEnd + (p tEnd : ℤ))) := by
  rw [combinedTravelTime_coe_eq]
  omega

/-- Predicted travel time is always a lower bound on combined travel time (`main.tex:245`). -/
theorem pred_le_combinedTravelTime (p : ℤ → ℕ) (live : ℕ) (tEnd τ : ℤ) :
    p τ ≤ combinedTravelTime p live tEnd τ :=
  le_max_left _ _

/-- Combined travel time never exceeds `max (p τ) live`. -/
theorem combinedTravelTime_le_max (p : ℤ → ℕ) (live : ℕ) (tEnd τ : ℤ) :
    combinedTravelTime p live tEnd τ ≤ max (p τ) live :=
  max_le_max_left _ (min_le_left _ _)

/-- Combined travel time preserves the FIFO property whenever the predicted travel time is FIFO. -/
theorem isFIFO_combinedTravelTime {p : ℤ → ℕ} (hp : IsFIFOFun p) (live : ℕ) (tEnd : ℤ) :
    IsFIFOFun (combinedTravelTime p live tEnd) := by
  rw [isFIFOFun_iff_monotone] at hp ⊢
  intro τ₁ τ₂ hle
  dsimp only
  rw [arrival_combinedTravelTime, arrival_combinedTravelTime]
  have h1 : τ₁ + (p τ₁ : ℤ) ≤ τ₂ + (p τ₂ : ℤ) := hp hle
  omega

/-- From `tEnd` onwards, the combined travel time equals the predicted travel time whenever `p` is
FIFO (`main.tex:859`). -/
theorem combinedTravelTime_eq_pred_of_ge {p : ℤ → ℕ} (hp : IsFIFOFun p)
    (live : ℕ) {tEnd τ : ℤ} (hτ : tEnd ≤ τ) :
    combinedTravelTime p live tEnd τ = p τ := by
  have hfifo : tEnd + (p tEnd : ℤ) ≤ τ + (p τ : ℤ) := isFIFOFun_iff_monotone.1 hp hτ
  have hcoe := combinedTravelTime_coe_eq p live tEnd τ
  omega

/-- When `τ + live ≤ tEnd + p tEnd`, combined travel time reduces to `max (p τ) live`. -/
theorem combinedTravelTime_eq_max_of_le (p : ℤ → ℕ) (live : ℕ) {tEnd τ : ℤ}
    (h : τ + (live : ℤ) ≤ tEnd + (p tEnd : ℤ)) :
    combinedTravelTime p live tEnd τ = max (p τ) live := by
  have hcoe := combinedTravelTime_coe_eq p live tEnd τ
  omega

/-- Combined edge weight function on a digraph `G` (`main.tex:244`). -/
def combinedWeight {V : Type u} {G : Digraph V} (pred : TDWeight G)
    (live : StaticWeight G) (tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ) : TDWeight G :=
  fun _ _ h τ ↦ combinedTravelTime (pred h) (live h) (tEnd h) τ

/-- Evaluation equation for `combinedWeight`. -/
theorem combinedWeight_apply {V : Type u} {G : Digraph V} (pred : TDWeight G)
    (live : StaticWeight G) (tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ)
    {u v : V} (h : G.Adj u v) (τ : ℤ) :
    combinedWeight pred live tEnd h τ = combinedTravelTime (pred h) (live h) (tEnd h) τ := by
  rfl

/-- Combined edge weight never exceeds `max (pred h τ) (live h)`. -/
theorem combinedWeight_le_max {V : Type u} {G : Digraph V} (pred : TDWeight G)
    (live : StaticWeight G) (tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ)
    {u v : V} (h : G.Adj u v) (τ : ℤ) :
    combinedWeight pred live tEnd h τ ≤ max (pred h τ) (live h) :=
  combinedTravelTime_le_max _ _ _ _

/-- Predicted traffic is pointwise `≤` combined traffic on every edge (`main.tex:245`). -/
theorem pred_le_combinedWeight {V : Type u} {G : Digraph V} (pred : TDWeight G)
    (live : StaticWeight G) (tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ)
    {u v : V} (h : G.Adj u v) (τ : ℤ) :
    pred h τ ≤ combinedWeight pred live tEnd h τ :=
  pred_le_combinedTravelTime _ _ _ _

/-- Combined weight on `G` preserves FIFO whenever predicted weights are FIFO. -/
theorem isFIFO_combinedWeight {V : Type u} {G : Digraph V} {pred : TDWeight G}
    (hpred : IsFIFO G pred) (live : StaticWeight G) (tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ) :
    IsFIFO G (combinedWeight pred live tEnd) :=
  fun _ _ h ↦ isFIFO_combinedTravelTime (hpred h) (live h) (tEnd h)

/-- Shortest-path travel time under predicted traffic is a lower bound on shortest-path travel
time under combined traffic (`main.tex:245`). -/
theorem tdDist_pred_le_combined {V : Type u} {G : Digraph V} {pred : TDWeight G}
    (hpred : IsFIFO G pred) (live : StaticWeight G) (tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ)
    (s t : V) (τ : ℤ) :
    tdDist G pred s t τ ≤ tdDist G (combinedWeight pred live tEnd) s t τ :=
  tdDist_mono_weight hpred (fun _ _ h σ ↦ pred_le_combinedWeight pred live tEnd h σ) s t τ

/-- Blocked-edge ($\ell(e) = \infty$) combined travel-time function (`main.tex:861`):
`max (p τ) ((p tEnd + tEnd - τ).toNat)`. -/
def blockedCombinedTravelTime (p : ℤ → ℕ) (tEnd : ℤ) (τ : ℤ) : ℕ :=
  max (p τ) ((p tEnd : ℤ) + tEnd - τ).toNat

/-- Before `tEnd`, a blocked edge corresponds to waiting until `tEnd` and traversing at
`p tEnd` (`main.tex:861`). -/
theorem blockedCombinedTravelTime_eq_wait_of_le {p : ℤ → ℕ} (hp : IsFIFOFun p)
    {tEnd τ : ℤ} (hτ : τ ≤ tEnd) :
    (blockedCombinedTravelTime p tEnd τ : ℤ) = (tEnd - τ) + (p tEnd : ℤ) := by
  have hfifo : τ + (p τ : ℤ) ≤ tEnd + (p tEnd : ℤ) := isFIFOFun_iff_monotone.1 hp hτ
  have hnonneg : 0 ≤ (p tEnd : ℤ) + tEnd - τ := by omega
  simp only [blockedCombinedTravelTime, Nat.cast_max, Int.toNat_of_nonneg hnonneg]
  omega

/-- From `tEnd` onwards, a blocked edge reverts to the predicted travel time (`main.tex:859`). -/
theorem blockedCombinedTravelTime_eq_pred_of_ge {p : ℤ → ℕ} (hp : IsFIFOFun p)
    {tEnd τ : ℤ} (hτ : tEnd ≤ τ) :
    blockedCombinedTravelTime p tEnd τ = p τ := by
  have hfifo : tEnd + (p tEnd : ℤ) ≤ τ + (p τ : ℤ) := isFIFOFun_iff_monotone.1 hp hτ
  simp only [blockedCombinedTravelTime]
  omega

/-- Blocked-edge combined travel time preserves FIFO. -/
theorem isFIFO_blockedCombinedTravelTime {p : ℤ → ℕ} (hp : IsFIFOFun p) (tEnd : ℤ) :
    IsFIFOFun (blockedCombinedTravelTime p tEnd) := by
  rw [isFIFOFun_iff_monotone] at hp ⊢
  intro τ₁ τ₂ hle
  have h1 : τ₁ + (p τ₁ : ℤ) ≤ τ₂ + (p τ₂ : ℤ) := hp hle
  have hcoe : ∀ τ : ℤ, τ + (blockedCombinedTravelTime p tEnd τ : ℤ) =
      max (τ + (p τ : ℤ)) (tEnd + (p tEnd : ℤ)) := by
    intro τ
    simp only [blockedCombinedTravelTime, Nat.cast_max]
    by_cases h : 0 ≤ (p tEnd : ℤ) + tEnd - τ
    · rw [Int.toNat_of_nonneg h]; omega
    · have h0 : ((p tEnd : ℤ) + tEnd - τ).toNat = 0 := Int.toNat_of_nonpos (by omega)
      rw [h0]; omega
  dsimp only
  rw [hcoe, hcoe]
  omega

end Papers.arxiv_2207_00381
