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

public import Papers.arxiv_2207_00381.Defs
import Mathlib.Tactic.Linarith

/-!
# Time-Dependent A* Potentials and Modified Arrival-Time Weights

This module formalizes the potential definitions, correctness properties, and modified-weight
analysis from Section 2.2, Section 3, and Appendix B (`sec:appendix:correctness`) of Werner
and Zeitz (`arXiv:2207.00381`):

* Time-dependent potentials `TDPotential V` ($\pi_t : V \to \mathbb{Z} \to \mathbb{N}$),
  shifted arrival times `potentialArrival` ($\hat{\pi}_t(v, \tau) = \tau + \pi_t(v, \tau)$),
  and lifted queue keys `potentialKey`.
* Strong FIFO (`IsStrongFIFO`, `IsStrongFIFOFrom`), Feasibility (`IsFeasibleAt`,
  `IsFeasibleOn`, `IsFeasible`, `IsFeasibleFrom`, `IsFeasibleOnInterval`), and Lower Bound
  (`IsLowerBoundAt`, `IsLowerBoundFrom`, `IsLowerBoundAlongWalk`), together with
  feasibility-implies-lower-bound theorems (`isLowerBound_of_isFeasible`,
  `isLowerBound_of_isFeasibleFrom`, `potential_le_travelTime_of_isFeasibleOnInterval`,
  `staticDist_isFeasibleOn_of_le`).
* The modified arrival-time weight function `modifiedArrivalEdge`
  ($\hat{w}'(uv, \tau') = (\hat{\pi}_t(v) \circ \hat{w}(uv) \circ \hat{\pi}_t(u)^{-1})(\tau')$),
  path telescoping (`modifiedArrivalWalk_eq`), shortest-path order preservation
  (`modifiedArrivalWalk_le_iff`), equivalence of non-negative modified travel times with
  feasibility (`modifiedArrivalEdge_ge_iff_isFeasibleAt`), and absence of negative cycles
  even for infeasible potentials (`modifiedCycle_nonneg`).
-/

public section

open TauCeti

namespace Papers.arxiv_2207_00381

universe u

/-! ### Time-dependent potentials and Strong FIFO -/

/-- A time-dependent A* potential $\pi_t : V \to (\mathbb{Z} \to \mathbb{N})$ mapping each
vertex and visit time to a nonnegative distance estimate to target `t` (`main.tex:338`). -/
abbrev TDPotential (V : Type u) :=
  V → ℤ → ℕ

/-- Lift a time-independent potential `π : V → ℕ` to a constant time-dependent potential. -/
def staticPotential {V : Type u} (π : V → ℕ) : TDPotential V :=
  fun v _ ↦ π v

@[simp]
theorem staticPotential_apply {V : Type u} (π : V → ℕ) (v : V) (τ : ℤ) :
    staticPotential π v τ = π v := by
  rfl

/-- The potential-shifted arrival time (A* queue key)
$\hat{\pi}_t(v, \tau) := \tau + \pi_t(v, \tau)$ (`main.tex:885`). -/
def potentialArrival {V : Type u} (π : TDPotential V) (v : V) (τ : ℤ) : ℤ :=
  τ + (π v τ : ℤ)

/-- Unfolding equation for `potentialArrival`. -/
theorem potentialArrival_eq {V : Type u} (π : TDPotential V) (v : V) (τ : ℤ) :
    potentialArrival π v τ = τ + (π v τ : ℤ) := by
  rfl

/-- Every potential-shifted arrival time is at least the arrival time itself. -/
theorem le_potentialArrival {V : Type u} (π : TDPotential V) (v : V) (τ : ℤ) :
    τ ≤ potentialArrival π v τ := by
  rw [potentialArrival_eq]
  omega

/-- Queue key $\hat{\pi}_t(v, \mathtt{D}[v])$ lifted to `WithTop ℤ`. -/
def potentialKey {V : Type u} (π : TDPotential V) (v : V) : WithTop ℤ → WithTop ℤ
  | (τ : ℤ) => (potentialArrival π v τ : WithTop ℤ)
  | ⊤ => ⊤

@[simp]
theorem potentialKey_coe {V : Type u} (π : TDPotential V) (v : V) (τ : ℤ) :
    potentialKey π v (τ : WithTop ℤ) = (potentialArrival π v τ : WithTop ℤ) := by
  rfl

@[simp]
theorem potentialKey_top {V : Type u} (π : TDPotential V) (v : V) :
    potentialKey π v ⊤ = ⊤ := by
  rfl

/-- Strong First-In First-Out (FIFO) property at vertex `v` for all times $\tau \ge \mathrm{lb}$:
$\pi_t(v, \tau) < \pi_t(v, \tau + \epsilon) + \epsilon$ for all $\epsilon > 0$
(`main.tex:342, 895, 954`). -/
def IsStrongFIFOFrom {V : Type u} (π : TDPotential V) (v : V) (lb : ℤ) : Prop :=
  ∀ (τ : ℤ), lb ≤ τ → ∀ (ε : ℕ), 0 < ε →
    (π v τ : ℤ) < (π v (τ + (ε : ℤ)) : ℤ) + (ε : ℤ)

/-- Global Strong FIFO property: `potentialArrival π v` is strictly increasing for every `v`
(`main.tex:895`). -/
def IsStrongFIFO {V : Type u} (π : TDPotential V) : Prop :=
  ∀ (v : V) (τ : ℤ) (ε : ℕ), 0 < ε →
    (π v τ : ℤ) < (π v (τ + (ε : ℤ)) : ℤ) + (ε : ℤ)

/-- `IsStrongFIFOFrom π v lb` holds iff `potentialArrival π v` is strictly monotone on `[lb, ∞)`. -/
theorem isStrongFIFOFrom_iff_strictMonoOn {V : Type u} {π : TDPotential V} {v : V} {lb : ℤ} :
    IsStrongFIFOFrom π v lb ↔ StrictMonoOn (potentialArrival π v) (Set.Ici lb) := by
  constructor
  · intro h τ₁ h₁ τ₂ _ hlt
    have hdiff : τ₂ = τ₁ + ((τ₂ - τ₁).toNat : ℤ) := by omega
    have hpos : 0 < (τ₂ - τ₁).toNat := by omega
    have hstep := h τ₁ h₁ (τ₂ - τ₁).toNat hpos
    rw [potentialArrival_eq, potentialArrival_eq, hdiff]
    omega
  · intro hmono τ hτ ε hε
    have hmem₂ : τ + (ε : ℤ) ∈ Set.Ici lb := by
      change lb ≤ τ + (ε : ℤ)
      omega
    have hlt : potentialArrival π v τ < potentialArrival π v (τ + (ε : ℤ)) :=
      hmono hτ hmem₂ (by omega)
    rw [potentialArrival_eq, potentialArrival_eq] at hlt
    omega

/-- Global `IsStrongFIFO π` holds iff `potentialArrival π v` is strictly monotone for every `v`. -/
theorem isStrongFIFO_iff_strictMono {V : Type u} {π : TDPotential V} :
    IsStrongFIFO π ↔ ∀ v : V, StrictMono (potentialArrival π v) := by
  constructor
  · intro h v τ₁ τ₂ hlt
    have hdiff : τ₂ = τ₁ + ((τ₂ - τ₁).toNat : ℤ) := by omega
    have hpos : 0 < (τ₂ - τ₁).toNat := by omega
    have hstep := h v τ₁ (τ₂ - τ₁).toNat hpos
    rw [potentialArrival_eq, potentialArrival_eq, hdiff]
    omega
  · intro hmono v τ ε hε
    have hlt := hmono v (show τ < τ + (ε : ℤ) by omega)
    rw [potentialArrival_eq, potentialArrival_eq] at hlt
    omega

/-- Global Strong FIFO implies localized Strong FIFO from any lower bound. -/
theorem IsStrongFIFO.toFrom {V : Type u} {π : TDPotential V} (h : IsStrongFIFO π)
    (v : V) (lb : ℤ) : IsStrongFIFOFrom π v lb :=
  fun τ _ ε hε ↦ h v τ ε hε

/-- Strong FIFO guarantees injectivity of $\hat{\pi}_t(v, \cdot)$, so $\hat{\pi}_t(v)^{-1}$ is
well-defined on its range (`main.tex:892`). -/
theorem IsStrongFIFO.injective {V : Type u} {π : TDPotential V} (h : IsStrongFIFO π) (v : V) :
    Function.Injective (potentialArrival π v) :=
  (isStrongFIFO_iff_strictMono.1 h v).injective

/-- Any non-decreasing potential (in particular, piecewise constant with only increasing jumps)
satisfies global Strong FIFO (`main.tex:1005-1006`). -/
theorem isStrongFIFO_of_monotone {V : Type u} {π : TDPotential V}
    (hmono : ∀ v : V, Monotone (π v)) : IsStrongFIFO π := by
  rw [isStrongFIFO_iff_strictMono]
  intro v τ₁ τ₂ hlt
  have hle : π v τ₁ ≤ π v τ₂ := hmono v hlt.le
  rw [potentialArrival_eq, potentialArrival_eq]
  omega

/-- Every time-independent potential trivially satisfies Strong FIFO (`main.tex:344, 409, 469`). -/
theorem isStrongFIFO_staticPotential {V : Type u} (π : V → ℕ) :
    IsStrongFIFO (staticPotential π) :=
  isStrongFIFO_of_monotone (fun _ _ _ _ ↦ le_rfl)

/-! ### Feasibility and lower-bound properties -/

/-- Edge feasibility at edge `u → v` and departure time `τ` (`main.tex:345, 925-927`):
$w(uv, \tau) + \pi_t(v, \tau + w(uv, \tau)) - \pi_t(u, \tau) \ge 0$. -/
def IsFeasibleAt {V : Type u} {G : Digraph V} (w : TDWeight G) (π : TDPotential V)
    {u v : V} (h : G.Adj u v) (τ : ℤ) : Prop :=
  (π u τ : ℤ) ≤ (w h τ : ℤ) + (π v (arrivalEdge w h τ) : ℤ)

/-- Explicit inequality characterization of `IsFeasibleAt`. -/
theorem isFeasibleAt_iff {V : Type u} {G : Digraph V} {w : TDWeight G} {π : TDPotential V}
    {u v : V} {h : G.Adj u v} {τ : ℤ} :
    IsFeasibleAt w π h τ ↔ (π u τ : ℤ) ≤ (w h τ : ℤ) + (π v (arrivalEdge w h τ) : ℤ) :=
  Iff.rfl

/-- Equivalent arrival-time form of edge feasibility:
$\hat{\pi}_t(u, \tau) \le \hat{\pi}_t(v, \hat{w}(uv, \tau))$ (`main.tex:925`). -/
theorem isFeasibleAt_iff_potentialArrival {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {u v : V} {h : G.Adj u v} {τ : ℤ} :
    IsFeasibleAt w π h τ ↔
      potentialArrival π u τ ≤ potentialArrival π v (arrivalEdge w h τ) := by
  simp only [IsFeasibleAt, potentialArrival_eq, arrivalEdge_eq]
  omega

/-- Feasibility of a potential `π` on a domain predicate `P : V → ℤ → Prop`. -/
def IsFeasibleOn {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (P : V → ℤ → Prop) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), P u τ → IsFeasibleAt w π h τ

/-- Edgewise characterization of `IsFeasibleOn`. -/
theorem isFeasibleOn_iff {V : Type u} {G : Digraph V} {w : TDWeight G} {π : TDPotential V}
    {P : V → ℤ → Prop} :
    IsFeasibleOn G w π P ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), P u τ → IsFeasibleAt w π h τ :=
  Iff.rfl

/-- Global feasibility across all edges and all departure times (`main.tex:927`). -/
def IsFeasible {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V) : Prop :=
  IsFeasibleOn G w π (fun _ _ ↦ True)

/-- Edgewise characterization of global `IsFeasible`. -/
theorem isFeasible_iff {V : Type u} {G : Digraph V} {w : TDWeight G} {π : TDPotential V} :
    IsFeasible G w π ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), IsFeasibleAt w π h τ :=
  ⟨fun h _ _ e τ ↦ h e τ trivial, fun h _ _ e τ _ ↦ h e τ⟩

/-- Localized feasibility for all edges `u → v` and times $\tau \ge \hat{\mathcal{D}}_w(s, u,
\tau^{\mathrm{dep}})$ (`main.tex:345, 954`, repaired to arrival time and `≥`). -/
def IsFeasibleFrom {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (s : V) (tdep : ℤ) : Prop :=
  IsFeasibleOn G w π (fun u τ ↦ tdArrival G w s u tdep ≤ (τ : WithTop ℤ))

/-- Edgewise characterization of `IsFeasibleFrom`. -/
theorem isFeasibleFrom_iff {V : Type u} {G : Digraph V} {w : TDWeight G} {π : TDPotential V}
    {s : V} {tdep : ℤ} :
    IsFeasibleFrom G w π s tdep ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ),
        tdArrival G w s u tdep ≤ (τ : WithTop ℤ) → IsFeasibleAt w π h τ :=
  Iff.rfl

/-- View `IsFeasibleFrom` as an `IsFeasibleOn` predicate. -/
theorem IsFeasibleFrom.toOn {V : Type u} {G : Digraph V} {w : TDWeight G} {π : TDPotential V}
    {s : V} {tdep : ℤ} (h : IsFeasibleFrom G w π s tdep) :
    IsFeasibleOn G w π (fun u τ ↦ tdArrival G w s u tdep ≤ (τ : WithTop ℤ)) :=
  h

/-- Query-window feasibility for all edges `u → v` and times $\tau \in [\tau', \tau'']$. -/
def IsFeasibleOnInterval {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (τ' τ'' : ℤ) : Prop :=
  IsFeasibleOn G w π (fun _ τ ↦ τ' ≤ τ ∧ τ ≤ τ'')

/-- View `IsFeasibleOnInterval` as an `IsFeasibleOn` predicate. -/
theorem IsFeasibleOnInterval.toOn {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {τ' τ'' : ℤ} (h : IsFeasibleOnInterval G w π τ' τ'') :
    IsFeasibleOn G w π (fun _ τ ↦ τ' ≤ τ ∧ τ ≤ τ'') :=
  h

/-- Construct `IsFeasibleOnInterval` from edgewise interval feasibility. -/
theorem isFeasibleOnInterval_of_on {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {τ' τ'' : ℤ}
    (h : IsFeasibleOn G w π (fun _ τ ↦ τ' ≤ τ ∧ τ ≤ τ'')) :
    IsFeasibleOnInterval G w π τ' τ'' :=
  h

/-- Edgewise characterization of `IsFeasibleOnInterval`. -/
theorem isFeasibleOnInterval_iff {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {τ' τ'' : ℤ} :
    IsFeasibleOnInterval G w π τ' τ'' ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), τ' ≤ τ → τ ≤ τ'' → IsFeasibleAt w π h τ :=
  ⟨fun h _ _ e τ h1 h2 ↦ h e τ ⟨h1, h2⟩, fun h _ _ e τ ⟨h1, h2⟩ ↦ h e τ h1 h2⟩

/-- Time-dependent feasibility specializes to classical feasibility
$w(uv) + \pi_t(v) - \pi_t(u) \ge 0$ (`main.tex:282, 929`). -/
theorem isFeasible_static_iff {V : Type u} (G : Digraph V) (w : StaticWeight G) (π : V → ℕ) :
    IsFeasible G (staticToTD w) (staticPotential π) ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v), (π u : ℤ) ≤ (w h : ℤ) + (π v : ℤ) := by
  constructor
  · intro hf u v h
    have h0 := hf h 0 trivial
    simpa [IsFeasibleAt] using h0
  · intro hf u v h τ _
    simpa [IsFeasibleAt] using hf h

/-- Lower-bound property at vertex `v` and time `τ`:
$\pi_t(v, \tau) \le \mathcal{D}_w(v, t, \tau)$ (`main.tex:350, 933`). -/
def IsLowerBoundAt {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (t v : V) (τ : ℤ) : Prop :=
  (π v τ : ℕ∞) ≤ tdDist G w v t τ

/-- Inequality characterization of `IsLowerBoundAt`. -/
theorem isLowerBoundAt_iff {V : Type u} {G : Digraph V} {w : TDWeight G} {π : TDPotential V}
    {t v : V} {τ : ℤ} :
    IsLowerBoundAt G w π t v τ ↔ (π v τ : ℕ∞) ≤ tdDist G w v t τ :=
  Iff.rfl

/-- Localized lower-bound property at the exact optimal arrival time
$\tau = \hat{\mathcal{D}}_w(s, v, \tau^{\mathrm{dep}})$ (`main.tex:350, 955`, repaired to
arrival time). -/
def IsLowerBoundFrom {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (s t : V) (tdep : ℤ) : Prop :=
  ∀ (v : V) (τ : ℤ), tdArrival G w s v tdep = (τ : WithTop ℤ) → IsLowerBoundAt G w π t v τ

/-- Characterization of `IsLowerBoundFrom`. -/
theorem isLowerBoundFrom_iff {V : Type u} {G : Digraph V} {w : TDWeight G} {π : TDPotential V}
    {s t : V} {tdep : ℤ} :
    IsLowerBoundFrom G w π s t tdep ↔
      ∀ (v : V) (τ : ℤ), tdArrival G w s v tdep = (τ : WithTop ℤ) → IsLowerBoundAt G w π t v τ :=
  Iff.rfl

/-- Lower-bound property at every prefix vertex along a walk `p` departing `s` at `tdep`. -/
def IsLowerBoundAlongWalk {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (t : V) (tdep : ℤ) {s : V} : ∀ {x : V}, ArrowWalk G.AdjHom s x → Prop
  | _, @Quiver.Path.nil _ .(_) .(s) => IsLowerBoundAt G w π t s tdep
  | x, @Quiver.Path.cons _ .(_) .(s) _ _ p e =>
      IsLowerBoundAlongWalk G w π t tdep p ∧
        IsLowerBoundAt G w π t x (arrivalTime w (ArrowWalk.cons p e) tdep)

/-- Cons characterization of `IsLowerBoundAlongWalk`. -/
theorem isLowerBoundAlongWalk_cons_iff {V : Type u} (G : Digraph V) (w : TDWeight G)
    (π : TDPotential V) (t : V) (tdep : ℤ) {s u x : V}
    (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u x) :
    IsLowerBoundAlongWalk G w π t tdep (ArrowWalk.cons p e) ↔
      IsLowerBoundAlongWalk G w π t tdep p ∧
        IsLowerBoundAt G w π t x (arrivalTime w (ArrowWalk.cons p e) tdep) := by
  rfl

/-- Nil characterization of `IsLowerBoundAlongWalk`. -/
theorem isLowerBoundAlongWalk_nil_iff {V : Type u} (G : Digraph V) (w : TDWeight G)
    (π : TDPotential V) (t : V) (tdep : ℤ) (s : V) :
    IsLowerBoundAlongWalk G w π t tdep (ArrowWalk.nil (Q := G.AdjHom) s) ↔
      IsLowerBoundAt G w π t s tdep := by
  rfl

/-- Extract the lower bound at the endpoint of a walk satisfying `IsLowerBoundAlongWalk`. -/
theorem IsLowerBoundAlongWalk.at_end {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {t s x : V} {tdep : ℤ} {p : ArrowWalk G.AdjHom s x}
    (h : IsLowerBoundAlongWalk G w π t tdep p) :
    IsLowerBoundAt G w π t x (arrivalTime w p tdep) := by
  cases p with
  | nil =>
    change IsLowerBoundAt G w π t s (arrivalTime w (ArrowWalk.nil (Q := G.AdjHom) s) tdep)
    rw [arrivalTime_nil]
    exact h
  | cons p e =>
    exact ((isLowerBoundAlongWalk_cons_iff G w π t tdep p e).1 h).2

/-- Extract `IsLowerBoundAlongWalk` for a prefix `p₁` of `p₁.comp p₂`. -/
theorem IsLowerBoundAlongWalk.of_comp_left {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {t s u x : V} {tdep : ℤ}
    {p₁ : ArrowWalk G.AdjHom s u} {p₂ : ArrowWalk G.AdjHom u x}
    (h : IsLowerBoundAlongWalk G w π t tdep (ArrowWalk.comp p₁ p₂)) :
    IsLowerBoundAlongWalk G w π t tdep p₁ := by
  induction p₂ with
  | nil => exact h
  | cons p₂ e ih =>
    exact ih ((isLowerBoundAlongWalk_cons_iff G w π t tdep (ArrowWalk.comp p₁ p₂) e).1 h).1

/-- `IsLowerBoundFrom` implies `IsLowerBoundAlongWalk` for every prefix-optimal walk. -/
theorem IsLowerBoundFrom.along_prefixOptimal {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {s t x : V} {tdep : ℤ}
    (hlb : IsLowerBoundFrom G w π s t tdep)
    {p : ArrowWalk G.AdjHom s x} (hp : IsPrefixOptimal w tdep p) :
    IsLowerBoundAlongWalk G w π t tdep p := by
  induction p with
  | nil =>
    exact hlb s tdep (by simp)
  | @cons u v p e ih =>
    have hcons := (isPrefixOptimal_cons_iff w tdep p e).1 hp
    exact (isLowerBoundAlongWalk_cons_iff G w π t tdep p e).2
      ⟨ih hcons.1, hlb v (arrivalTime w (ArrowWalk.cons p e) tdep) hcons.2⟩

/-- Along any walk whose intermediate arrival times satisfy `P`, `IsFeasibleOn G w π P` makes
`potentialArrival` non-decreasing from start to end. -/
theorem potentialArrival_le_along_walk {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {P : V → ℤ → Prop}
    (hf : IsFeasibleOn G w π P) {u v : V} (p : ArrowWalk G.AdjHom u v) (τ : ℤ)
    (hP : ∀ {a b : V} (p₁ : ArrowWalk G.AdjHom u a) (e : G.AdjHom a b)
      (p₂ : ArrowWalk G.AdjHom b v),
      ArrowWalk.comp (ArrowWalk.cons p₁ e) p₂ = p → P a (arrivalTime w p₁ τ)) :
    potentialArrival π u τ ≤ potentialArrival π v (arrivalTime w p τ) := by
  induction p with
  | nil =>
    change potentialArrival π u τ ≤ potentialArrival π u (arrivalTime w (ArrowWalk.nil u) τ)
    simp
  | @cons a b p e ih =>
    have hP' : ∀ {a' b' : V} (p₁ : ArrowWalk G.AdjHom u a') (e' : G.AdjHom a' b')
        (p₂ : ArrowWalk G.AdjHom b' a),
        ArrowWalk.comp (ArrowWalk.cons p₁ e') p₂ = p → P a' (arrivalTime w p₁ τ) := by
      intro a' b' p₁ e' p₂ heq
      refine hP p₁ e' (ArrowWalk.cons p₂ e) ?_
      change ArrowWalk.cons (ArrowWalk.comp (ArrowWalk.cons p₁ e') p₂) e = ArrowWalk.cons p e
      rw [heq]
    have hprev := ih hP'
    have hPa : P a (arrivalTime w p τ) :=
      hP p e (ArrowWalk.nil (Q := G.AdjHom) b) rfl
    have hstep := isFeasibleAt_iff_potentialArrival.1 (hf e.down (arrivalTime w p τ) hPa)
    change potentialArrival π u τ ≤ potentialArrival π b (arrivalTime w (ArrowWalk.cons p e) τ)
    rw [arrivalTime_cons]
    exact le_trans hprev hstep

/-- Global feasibility together with $\pi_t(t, \cdot) = 0$ implies the lower-bound property
everywhere (`main.tex:284, 348`). -/
theorem isLowerBound_of_isFeasible {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {t : V} (hf : IsFeasible G w π) (ht : ∀ τ : ℤ, π t τ = 0)
    (v : V) (τ : ℤ) : IsLowerBoundAt G w π t v τ := by
  rw [IsLowerBoundAt, le_tdDist_iff]
  intro p
  have hle := potentialArrival_le_along_walk hf p τ (fun _ _ _ _ ↦ trivial)
  rw [potentialArrival_eq, potentialArrival_eq, ht, arrivalTime_eq_add_travelTime] at hle
  exact ENat.natCast_le_natCast.2 (by omega)

/-- Localized feasibility from `(s, tdep)` together with $\pi_t(t, \tau) = 0$ for reachable
target times implies the lower-bound property at every reachable arrival time (`main.tex:348,
954`). -/
theorem isLowerBound_of_isFeasibleFrom {V : Type u} {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s t : V} {tdep : ℤ}
    (hf : IsFeasibleFrom G w π s tdep)
    (ht : ∀ τ : ℤ, tdArrival G w s t tdep ≤ (τ : WithTop ℤ) → π t τ = 0)
    (v : V) (τ : ℤ) (hv : tdArrival G w s v tdep ≤ (τ : WithTop ℤ)) :
    IsLowerBoundAt G w π t v τ := by
  rw [IsLowerBoundAt, le_tdDist_iff]
  intro p
  have hreach : ∀ {x : V} (r : ArrowWalk G.AdjHom v x),
      tdArrival G w s x tdep ≤ (arrivalTime w r τ : WithTop ℤ) := by
    intro x r
    cases hv_eq : tdArrival G w s v tdep with
    | top =>
      rw [hv_eq] at hv
      exact absurd (top_unique hv) WithTop.coe_ne_top
    | coe a =>
      rw [hv_eq, WithTop.coe_le_coe] at hv
      obtain ⟨q, hq⟩ := exists_walk_tdArrival_eq hv_eq
      calc tdArrival G w s x tdep
          ≤ (arrivalTime w (ArrowWalk.comp q r) tdep : WithTop ℤ) :=
            tdArrival_le_arrivalTime w _ tdep
        _ = (arrivalTime w r a : WithTop ℤ) := by rw [arrivalTime_comp, hq]
        _ ≤ (arrivalTime w r τ : WithTop ℤ) := WithTop.coe_le_coe.2 (arrivalTime_mono hw r hv)
  have hle := potentialArrival_le_along_walk hf p τ (fun p₁ _ _ _ ↦ hreach p₁)
  rw [potentialArrival_eq, potentialArrival_eq, ht _ (hreach p), arrivalTime_eq_add_travelTime]
    at hle
  exact ENat.natCast_le_natCast.2 (by omega)

/-- Query-window feasibility on `[τ', τ'']` with $\pi_t(t, \cdot) = 0$ on `[τ', τ'']` implies the
lower-bound property for every walk staying inside `[τ', τ'']`. -/
theorem potential_le_travelTime_of_isFeasibleOnInterval {V : Type u} {G : Digraph V}
    {w : TDWeight G} {π : TDPotential V} {t : V} {τ' τ'' : ℤ}
    (hf : IsFeasibleOnInterval G w π τ' τ'') (ht : ∀ τ : ℤ, τ' ≤ τ → τ ≤ τ'' → π t τ = 0)
    {v : V} (p : ArrowWalk G.AdjHom v t) {τ : ℤ}
    (hlo : τ' ≤ τ) (hhi : arrivalTime w p τ ≤ τ'') :
    π v τ ≤ travelTime w p τ := by
  have hle := potentialArrival_le_along_walk hf p τ (fun p₁ e p₂ heq ↦ by
    have h1 : τ ≤ arrivalTime w p₁ τ := le_arrivalTime w p₁ τ
    have h2 : arrivalTime w p₁ τ ≤ arrivalTime w p τ := by
      rw [← heq, arrivalTime_comp, arrivalTime_cons]
      exact le_trans (le_arrivalEdge w e.down _) (le_arrivalTime w p₂ _)
    exact ⟨le_trans hlo h1, le_trans h2 hhi⟩)
  have ht0 : π t (arrivalTime w p τ) = 0 := ht _ (le_trans hlo (le_arrivalTime w p τ)) hhi
  rw [potentialArrival_eq, potentialArrival_eq, ht0, arrivalTime_eq_add_travelTime] at hle
  omega

/-- Shortest-path distances for any scalar lower-bound weight function `l` form a feasible
potential on any time window where `l ≤ w` (`main.tex:410`). -/
theorem staticDist_isFeasibleOn_of_le {V : Type u} {G : Digraph V} {w : TDWeight G}
    {l : StaticWeight G} {t : V} {P : V → ℤ → Prop}
    (hle : ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), P u τ → l h ≤ w h τ)
    (hfin : ∀ u : V, staticDist G l u t ≠ ⊤) :
    IsFeasibleOn G w (staticPotential fun v ↦ (staticDist G l v t).toNat) P := by
  intro u v h τ hP
  have htri := staticDist_le_edge_add (t := t) l h
  have hu : staticDist G l u t = ((staticDist G l u t).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hfin u)).symm
  have hv : staticDist G l v t = ((staticDist G l v t).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hfin v)).symm
  rw [hu, hv, ← Nat.cast_add, ENat.natCast_le_natCast] at htri
  have hlw : l h ≤ w h τ := hle h τ hP
  simp only [IsFeasibleAt, staticPotential_apply]
  omega

/-! ### Modified arrival-time weight function $\hat{w}'$ (Appendix B, `main.tex:883-946`) -/

/-- The modified arrival-time edge function
$\hat{w}'(uv, \tau') := (\hat{\pi}_t(v) \circ \hat{w}(uv) \circ \hat{\pi}_t(u)^{-1})(\tau')$
(`main.tex:890`). -/
noncomputable def modifiedArrivalEdge {V : Type u} {G : Digraph V} (w : TDWeight G)
    (π : TDPotential V) {u v : V} (h : G.Adj u v) (τ' : ℤ) : ℤ :=
  potentialArrival π v (arrivalEdge w h (Function.invFun (potentialArrival π u) τ'))

/-- Evaluating `modifiedArrivalEdge` at `potentialArrival π u τ` cancels $\hat{\pi}_t(u)^{-1}$
under Strong FIFO (`main.tex:890`). -/
theorem modifiedArrivalEdge_apply {V : Type u} {G : Digraph V} (w : TDWeight G)
    {π : TDPotential V} (hπ : IsStrongFIFO π) {u v : V} (h : G.Adj u v) (τ : ℤ) :
    modifiedArrivalEdge w π h (potentialArrival π u τ) =
      potentialArrival π v (arrivalEdge w h τ) := by
  unfold modifiedArrivalEdge
  rw [Function.leftInverse_invFun (hπ.injective u)]

/-- The modified arrival-time function composed along a walk `p` (`main.tex:906-909`). -/
noncomputable def modifiedArrivalWalk {V : Type u} {G : Digraph V} (w : TDWeight G)
    (π : TDPotential V) {s : V} : ∀ {t : V}, ArrowWalk G.AdjHom s t → ℤ → ℤ
  | _, @Quiver.Path.nil _ .(_) .(s) => fun τ' ↦ τ'
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e =>
      fun τ' ↦ modifiedArrivalEdge w π e.down (modifiedArrivalWalk w π p τ')

/-- **Path Telescoping Theorem** (`main.tex:906-911`): all inner potential evaluations
$\hat{\pi}_t(v_i)^{-1} \circ \hat{\pi}_t(v_i)$ cancel along any walk `p`, leaving
$\hat{w}'(P, \hat{\pi}_t(s, \tau)) = \hat{\pi}_t(t, \hat{w}(P, \tau))$. -/
theorem modifiedArrivalWalk_eq {V : Type u} {G : Digraph V} (w : TDWeight G)
    {π : TDPotential V} (hπ : IsStrongFIFO π) {s t : V} (p : ArrowWalk G.AdjHom s t) (τ : ℤ) :
    modifiedArrivalWalk w π p (potentialArrival π s τ) =
      potentialArrival π t (arrivalTime w p τ) := by
  induction p with
  | nil =>
    change potentialArrival π s τ =
      potentialArrival π s (arrivalTime w (ArrowWalk.nil (Q := G.AdjHom) s) τ)
    simp
  | cons p e ih =>
    change modifiedArrivalEdge w π e.down (modifiedArrivalWalk w π p (potentialArrival π s τ)) =
      potentialArrival π _ (arrivalTime w (ArrowWalk.cons p e) τ)
    rw [ih, modifiedArrivalEdge_apply w hπ e.down, arrivalTime_cons]

/-- **Shortest-Path Preservation Theorem** (`main.tex:902-916`): for any Strong FIFO potential,
the modified weights $w'$ induce the exact same order on $s$-$t$ paths as the original weights
$w$. -/
theorem modifiedArrivalWalk_le_iff {V : Type u} {G : Digraph V} (w : TDWeight G)
    {π : TDPotential V} (hπ : IsStrongFIFO π) {s t : V}
    (p₁ p₂ : ArrowWalk G.AdjHom s t) (tdep : ℤ) :
    modifiedArrivalWalk w π p₁ (potentialArrival π s tdep) ≤
        modifiedArrivalWalk w π p₂ (potentialArrival π s tdep) ↔
      arrivalTime w p₁ tdep ≤ arrivalTime w p₂ tdep := by
  rw [modifiedArrivalWalk_eq w hπ p₁ tdep, modifiedArrivalWalk_eq w hπ p₂ tdep]
  exact (isStrongFIFO_iff_strictMono.1 hπ t).le_iff_le

/-- **Feasibility Equivalence** (`main.tex:919-929`): non-negativity of the modified travel time
$\hat{w}'(uv, \tau') \ge \tau'$ at $\tau' = \hat{\pi}_t(u, \tau)$ is equivalent to edge
feasibility $w(uv, \tau) + \pi_t(v, \tau + w(uv, \tau)) - \pi_t(u, \tau) \ge 0$. -/
theorem modifiedArrivalEdge_ge_iff_isFeasibleAt {V : Type u} {G : Digraph V} (w : TDWeight G)
    {π : TDPotential V} (hπ : IsStrongFIFO π) {u v : V} (h : G.Adj u v) (τ : ℤ) :
    potentialArrival π u τ ≤ modifiedArrivalEdge w π h (potentialArrival π u τ) ↔
      IsFeasibleAt w π h τ := by
  rw [modifiedArrivalEdge_apply w hπ h τ, isFeasibleAt_iff_potentialArrival]

/-- **Absence of Negative Cycles** (`main.tex:943-946`): even when `π` is NOT feasible (so
individual modified edge travel times may be negative), every closed walk `c` from `v` to `v`
has non-negative modified length under Strong FIFO. -/
theorem modifiedCycle_nonneg {V : Type u} {G : Digraph V} (w : TDWeight G)
    {π : TDPotential V} (hπ : IsStrongFIFO π) {v : V} (c : ArrowWalk G.AdjHom v v) (τ : ℤ) :
    potentialArrival π v τ ≤ modifiedArrivalWalk w π c (potentialArrival π v τ) := by
  rw [modifiedArrivalWalk_eq w hπ c τ]
  exact (isStrongFIFO_iff_strictMono.1 hπ v).monotone (le_arrivalTime w c τ)

end Papers.arxiv_2207_00381
