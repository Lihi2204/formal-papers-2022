module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Zhou, Onur Günlü, Rafael G. L.
   D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer, "Rainbow Differential
   Privacy", arXiv:2202.03974 (v2), https://arxiv.org/abs/2202.03974. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.PiLex

/-!
# Rainbow Differential Privacy: Core Definitions and Pullback Theorem

This module formalizes the setting and foundational definitions of *Rainbow Differential Privacy*
(`arXiv:2202.03974v2`): rainbows (total preference orderings of a finite output space), pure
$\varepsilon$-differential privacy over a dataset adjacency graph, lexicographical domination and
order-reasonable utility functions, weak graph morphisms, rainbow graphs, interior and boundary of
constant-rainbow regions, boundary homogeneity, and pullback preservation of $\varepsilon$-DP.

## Main declarations

- `Papers.arxiv_2202_03974.Rainbow`, `Papers.arxiv_2202_03974.Color3`: preference orderings
  on a finite output space and the canonical three-color output space
  $\{\mathrm{blue}, \mathrm{red}, \mathrm{green}\}$.
- `Papers.arxiv_2202_03974.isPureDP_iff_subset`: equivalence between discrete
  $\varepsilon$-DP (`InformationTheory.IsPureDP`) on a simple graph and subset probability ratios.
- `Papers.arxiv_2202_03974.prefVec`, `Papers.arxiv_2202_03974.Dominates`,
  `Papers.arxiv_2202_03974.IsOrderReasonable`,
  `Papers.arxiv_2202_03974.IsOptimalMechanism`,
  `Papers.arxiv_2202_03974.IsGreatestMechanism`: lexicographical preference vectors,
  domination partial order, order-reasonable utilities, and optimality notions.
- `Papers.arxiv_2202_03974.WeakGraphHom`,
  `Papers.arxiv_2202_03974.IsRainbowPreserving`,
  `Papers.arxiv_2202_03974.WeakGraphHom.pullback_isPureDP`: graph morphisms allowing edge
  contractions and pullback invariance of $\varepsilon$-DP.
- `Papers.arxiv_2202_03974.region`, `Papers.arxiv_2202_03974.regionInterior`,
  `Papers.arxiv_2202_03974.regionBoundary`,
  `Papers.arxiv_2202_03974.IsBoundaryHomogeneous`,
  `Papers.arxiv_2202_03974.HasBoundaryDist`: constant-rainbow regions, interiors, boundaries,
  and boundary homogeneity conditions.

## Source correspondence

From `ISIT2022Paper_v9_forArxivAdapted.tex` (`arXiv:2202.03974v2`):

- Section 2 (`Setting`):
  - Unlabelled Definition (`Rainbow`): `Rainbow`, `rainbowEquivPerm`, `Color3`, `rainbowBRG`.
  - : `InformationTheory.IsPureDP`, `isPureDP_iff_subset`,
    `isPureDP_iff_singleton`.
  - : `prefVec`, `Dominates`, `IsOrderReasonable`,
    `IsOptimalMechanism`, `IsGreatestMechanism`.
  - : `WeakGraphHom`.
  - : `WeakGraphHom.pullback_isDiscreteMarkovKernel`,
    `WeakGraphHom.pullback_isPureDP`.
- Section 3 (`Optimal Rainbow Differential Privacy`):
  - Rainbow-preserving morphism: `IsRainbowPreserving`.
  - Unlabelled Definition (`region`, `interior`, `boundary`): `region`, `regionInterior`,
    `regionBoundary`.
  - : `IsBoundaryHomogeneous`, `HasBoundaryDist`.
  - Unlabelled Definition (`(n, c)`-line): `linePref`, `HasLineBoundary` (over
    `SimpleGraph.pathGraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03974

open InformationTheory ProbabilityTheory

section Rainbows

/-- A rainbow on a finite output space $V$ is a total preference ordering of $V$, represented as
a ranking bijection $\mathrm{Fin}\,|V| \simeq V$ where index $0$ is the highest-priority output
and $|V|-1$ is the lowest-priority output. -/
abbrev Rainbow (V : Type*) [Fintype V] : Type _ := Fin (Fintype.card V) ≃ V

/-- Identifying a finite output space $V$ with $\mathrm{Fin}\,|V|$ via a fixed reference
enumeration `e` puts `Rainbow V` in canonical bijection with `Equiv.Perm V`. -/
def rainbowEquivPerm {V : Type*} [Fintype V] (e : Fin (Fintype.card V) ≃ V) :
    Rainbow V ≃ Equiv.Perm V where
  toFun c := e.symm.trans c
  invFun σ := e.trans σ
  left_inv c := by ext i; simp
  right_inv σ := by ext v; simp

@[simp]
lemma rainbowEquivPerm_apply {V : Type*} [Fintype V] (e : Fin (Fintype.card V) ≃ V)
    (c : Rainbow V) : rainbowEquivPerm e c = e.symm.trans c := by rfl

@[simp]
lemma rainbowEquivPerm_symm_apply {V : Type*} [Fintype V] (e : Fin (Fintype.card V) ≃ V)
    (σ : Equiv.Perm V) : (rainbowEquivPerm e).symm σ = e.trans σ := by rfl

/-- The linear order on $V$ induced by a rainbow $c : \mathrm{Fin}\,|V| \simeq V$, ordering
more preferred outputs before less preferred outputs (`c.symm u ≤ c.symm v`). -/
@[instance_reducible]
def rainbowLinearOrder {V : Type*} [Fintype V] [DecidableEq V] (c : Rainbow V) :
    LinearOrder V :=
  Equiv.linearOrder c.symm

/-- Canonical three-color output space $\{\mathrm{blue}, \mathrm{red}, \mathrm{green}\}$. -/
inductive Color3 : Type
  | blue : Color3
  | red : Color3
  | green : Color3
  deriving DecidableEq, Repr

instance : Fintype Color3 where
  elems := {.blue, .red, .green}
  complete x := by cases x <;> simp

@[simp]
lemma card_color3 : Fintype.card Color3 = 3 := by rfl

/-- Construct a rainbow on `Color3` from three distinct colors `(c₀, c₁, c₂)`. -/
def mkRainbow3 (c₀ c₁ c₂ : Color3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) :
    Rainbow Color3 where
  toFun i := match i.1 with | 0 => c₀ | 1 => c₁ | _ => c₂
  invFun x :=
    if x = c₀ then ⟨0, by simp⟩
    else if x = c₁ then ⟨1, by simp⟩
    else ⟨2, by simp⟩
  left_inv i := by
    rcases i with ⟨k, hk⟩
    simp only [card_color3] at hk
    match k with
    | 0 => simp
    | 1 => simp [h01.symm]
    | 2 => simp [h02.symm, h12.symm]
  right_inv x := by
    by_cases hx0 : x = c₀
    · subst hx0; simp
    · by_cases hx1 : x = c₁
      · subst hx1; simp [hx0]
      · have hx2 : x = c₂ := by
          cases x <;> cases c₀ <;> cases c₁ <;> cases c₂ <;> simp_all
        subst hx2; simp [hx0, hx1]

/-- The standard rainbow $(\mathrm{blue}, \mathrm{red}, \mathrm{green})$ on `Color3`. -/
def rainbowBRG : Rainbow Color3 :=
  mkRainbow3 .blue .red .green (by decide) (by decide) (by decide)

/-- The rainbow $(\mathrm{blue}, \mathrm{green}, \mathrm{red})$ on `Color3`. -/
def rainbowBGR : Rainbow Color3 :=
  mkRainbow3 .blue .green .red (by decide) (by decide) (by decide)

/-- The rainbow $(\mathrm{red}, \mathrm{blue}, \mathrm{green})$ on `Color3`. -/
def rainbowRBG : Rainbow Color3 :=
  mkRainbow3 .red .blue .green (by decide) (by decide) (by decide)

/-- The rainbow $(\mathrm{red}, \mathrm{green}, \mathrm{blue})$ on `Color3`. -/
def rainbowRGB : Rainbow Color3 :=
  mkRainbow3 .red .green .blue (by decide) (by decide) (by decide)

/-- The rainbow $(\mathrm{green}, \mathrm{red}, \mathrm{blue})$ on `Color3`. -/
def rainbowGRB : Rainbow Color3 :=
  mkRainbow3 .green .red .blue (by decide) (by decide) (by decide)

/-- The rainbow $(\mathrm{green}, \mathrm{blue}, \mathrm{red})$ on `Color3`. -/
def rainbowGBR : Rainbow Color3 :=
  mkRainbow3 .green .blue .red (by decide) (by decide) (by decide)

@[simp] lemma mkRainbow3_zero (c₀ c₁ c₂ : Color3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂)
    (h12 : c₁ ≠ c₂) : mkRainbow3 c₀ c₁ c₂ h01 h02 h12 ⟨0, by simp⟩ = c₀ := by rfl

@[simp] lemma mkRainbow3_one (c₀ c₁ c₂ : Color3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂)
    (h12 : c₁ ≠ c₂) : mkRainbow3 c₀ c₁ c₂ h01 h02 h12 ⟨1, by simp⟩ = c₁ := by rfl

@[simp] lemma mkRainbow3_two (c₀ c₁ c₂ : Color3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂)
    (h12 : c₁ ≠ c₂) : mkRainbow3 c₀ c₁ c₂ h01 h02 h12 ⟨2, by simp⟩ = c₂ := by rfl

@[simp] lemma rainbowBRG_zero : rainbowBRG ⟨0, by simp⟩ = .blue := by rfl
@[simp] lemma rainbowBRG_one : rainbowBRG ⟨1, by simp⟩ = .red := by rfl
@[simp] lemma rainbowBRG_two : rainbowBRG ⟨2, by simp⟩ = .green := by rfl

@[simp] lemma rainbowBGR_zero : rainbowBGR ⟨0, by simp⟩ = .blue := by rfl
@[simp] lemma rainbowBGR_one : rainbowBGR ⟨1, by simp⟩ = .green := by rfl
@[simp] lemma rainbowBGR_two : rainbowBGR ⟨2, by simp⟩ = .red := by rfl

@[simp] lemma rainbowRBG_zero : rainbowRBG ⟨0, by simp⟩ = .red := by rfl
@[simp] lemma rainbowRBG_one : rainbowRBG ⟨1, by simp⟩ = .blue := by rfl
@[simp] lemma rainbowRBG_two : rainbowRBG ⟨2, by simp⟩ = .green := by rfl

@[simp] lemma rainbowRGB_zero : rainbowRGB ⟨0, by simp⟩ = .red := by rfl
@[simp] lemma rainbowRGB_one : rainbowRGB ⟨1, by simp⟩ = .green := by rfl
@[simp] lemma rainbowRGB_two : rainbowRGB ⟨2, by simp⟩ = .blue := by rfl

@[simp] lemma rainbowGRB_zero : rainbowGRB ⟨0, by simp⟩ = .green := by rfl
@[simp] lemma rainbowGRB_one : rainbowGRB ⟨1, by simp⟩ = .red := by rfl
@[simp] lemma rainbowGRB_two : rainbowGRB ⟨2, by simp⟩ = .blue := by rfl

@[simp] lemma rainbowGBR_zero : rainbowGBR ⟨0, by simp⟩ = .green := by rfl
@[simp] lemma rainbowGBR_one : rainbowGBR ⟨1, by simp⟩ = .blue := by rfl
@[simp] lemma rainbowGBR_two : rainbowGBR ⟨2, by simp⟩ = .red := by rfl

end Rainbows

section PureDifferentialPrivacy

variable {D V : Type*}

/-- Subset characterization of $\varepsilon$-pure differential privacy on a simple graph $G$:
`IsPureDP G.Adj M ε` holds if and only if $\sum_{v \in S} M(d, v) \le e^\varepsilon
\sum_{v \in S} M(d', v)$ for all adjacent $d, d'$ and subsets $S \subseteq V$. -/
theorem isPureDP_iff_subset (G : SimpleGraph D) (M : D → V → ℝ) (ε : ℝ) :
    IsPureDP G.Adj M ε ↔ ∀ ⦃d d' : D⦄, G.Adj d d' → ∀ S : Finset V,
      ∑ v ∈ S, M d v ≤ Real.exp ε * ∑ v ∈ S, M d' v := by
  simp [isPureDP_iff, isApproxDP_iff]

/-- Singleton characterization of $\varepsilon$-pure differential privacy on an output space $V$:
`IsPureDP G.Adj M ε` holds if and only if $M(d, v) \le e^\varepsilon M(d', v)$ for all
adjacent $d, d'$ and $v \in V$. -/
theorem isPureDP_iff_singleton (G : SimpleGraph D) (M : D → V → ℝ) (ε : ℝ) :
    IsPureDP G.Adj M ε ↔ ∀ ⦃d d' : D⦄, G.Adj d d' → ∀ v : V,
      M d v ≤ Real.exp ε * M d' v :=
  isPureDP_iff_pointwise G.Adj M ε

end PureDifferentialPrivacy

section OrderReasonableAndOptimality

variable {D V : Type*} [Fintype V]

/-- The preference-ordered probability vector $\vec{M}(d) \in \Delta(V)$ whose $k$-th entry is
$\Pr[M(d) = f(d)_k] = M(d, f(d)(k))$. -/
def prefVec (f : D → Rainbow V) (M : D → V → ℝ) (d : D) : Fin (Fintype.card V) → ℝ :=
  fun k ↦ M d (f d k)

lemma prefVec_def (f : D → Rainbow V) (M : D → V → ℝ) (d : D) :
    prefVec f M d = fun k ↦ M d (f d k) := by rfl

@[simp]
lemma prefVec_apply (f : D → Rainbow V) (M : D → V → ℝ) (d : D) (k : Fin (Fintype.card V)) :
    prefVec f M d k = M d (f d k) := by rfl

/-- When `M` is a discrete Markov kernel, `prefVec f M d` is a finite probability distribution
on $\mathrm{Fin}\,|V|$. -/
lemma isProbDist_prefVec {f : D → Rainbow V} {M : D → V → ℝ}
    (hM : IsDiscreteMarkovKernel M) (d : D) : IsProbDist (prefVec f M d) :=
  (hM d).comp_equiv (f d)

/-- Mechanism `M` lexicographically dominates `M'` relative to preference function `f` if
$\vec{M'}(d) \preceq \vec{M}(d)$ for every dataset $d \in D$. -/
def Dominates (f : D → Rainbow V) (M M' : D → V → ℝ) : Prop :=
  ∀ d : D, toLex (prefVec f M' d) ≤ toLex (prefVec f M d)

lemma dominates_def (f : D → Rainbow V) (M M' : D → V → ℝ) :
    Dominates f M M' = ∀ d : D, toLex (prefVec f M' d) ≤ toLex (prefVec f M d) := by rfl

@[simp]
lemma dominates_iff (f : D → Rainbow V) (M M' : D → V → ℝ) :
    Dominates f M M' ↔ ∀ d : D, toLex (prefVec f M' d) ≤ toLex (prefVec f M d) := by rfl

lemma dominates_refl (f : D → Rainbow V) (M : D → V → ℝ) : Dominates f M M :=
  fun _ ↦ le_rfl

lemma dominates_trans {f : D → Rainbow V} {M₁ M₂ M₃ : D → V → ℝ}
    (h₁₂ : Dominates f M₁ M₂) (h₂₃ : Dominates f M₂ M₃) : Dominates f M₁ M₃ :=
  fun d ↦ le_trans (h₂₃ d) (h₁₂ d)

lemma dominates_antisymm {f : D → Rainbow V} {M₁ M₂ : D → V → ℝ}
    (h₁₂ : Dominates f M₁ M₂) (h₂₁ : Dominates f M₂ M₁) : M₁ = M₂ := by
  ext d v
  have hlex : toLex (prefVec f M₁ d) = toLex (prefVec f M₂ d) := le_antisymm (h₂₁ d) (h₁₂ d)
  have hfun : prefVec f M₁ d = prefVec f M₂ d := congrArg ofLex hlex
  have hv := congrFun hfun ((f d).symm v)
  simpa [prefVec_apply] using hv

/-- A utility functional $U : (D \to V \to \mathbb{R}) \to \mathbb{R}$ is order reasonable on
$\varepsilon$-DP mechanisms over graph $G$ with preference function $f$ if domination implies
non-strictly greater utility. -/
def IsOrderReasonable (G : SimpleGraph D) (f : D → Rainbow V) (ε : ℝ)
    (U : (D → V → ℝ) → ℝ) : Prop :=
  ∀ M M' : D → V → ℝ, IsDiscreteMarkovKernel M → IsPureDP G.Adj M ε →
    IsDiscreteMarkovKernel M' → IsPureDP G.Adj M' ε → Dominates f M M' → U M' ≤ U M

/-- A mechanism $M$ is optimal within the class $S$ of $\varepsilon$-DP mechanisms on $(G, f)$
if $M$ is a feasible $\varepsilon$-DP mechanism in $S$ and no other feasible $\varepsilon$-DP
mechanism in $S$ dominates $M$. -/
def IsOptimalMechanism (G : SimpleGraph D) (f : D → Rainbow V) (ε : ℝ)
    (S : (D → V → ℝ) → Prop) (M : D → V → ℝ) : Prop :=
  IsDiscreteMarkovKernel M ∧ IsPureDP G.Adj M ε ∧ S M ∧
    ∀ M', IsDiscreteMarkovKernel M' → IsPureDP G.Adj M' ε → S M' →
      Dominates f M' M → M' = M

lemma isOptimalMechanism_iff (G : SimpleGraph D) (f : D → Rainbow V) (ε : ℝ)
    (S : (D → V → ℝ) → Prop) (M : D → V → ℝ) :
    IsOptimalMechanism G f ε S M ↔
      IsDiscreteMarkovKernel M ∧ IsPureDP G.Adj M ε ∧ S M ∧
        ∀ M', IsDiscreteMarkovKernel M' → IsPureDP G.Adj M' ε → S M' →
          Dominates f M' M → M' = M := by rfl

/-- A mechanism $M$ is a greatest (maximum) mechanism in the class $S$ of $\varepsilon$-DP
mechanisms on $(G, f)$ if it is feasible and dominates every feasible mechanism in $S$. -/
def IsGreatestMechanism (G : SimpleGraph D) (f : D → Rainbow V) (ε : ℝ)
    (S : (D → V → ℝ) → Prop) (M : D → V → ℝ) : Prop :=
  IsDiscreteMarkovKernel M ∧ IsPureDP G.Adj M ε ∧ S M ∧
    ∀ M', IsDiscreteMarkovKernel M' → IsPureDP G.Adj M' ε → S M' →
      Dominates f M M'

lemma isGreatestMechanism_iff (G : SimpleGraph D) (f : D → Rainbow V) (ε : ℝ)
    (S : (D → V → ℝ) → Prop) (M : D → V → ℝ) :
    IsGreatestMechanism G f ε S M ↔
      IsDiscreteMarkovKernel M ∧ IsPureDP G.Adj M ε ∧ S M ∧
        ∀ M', IsDiscreteMarkovKernel M' → IsPureDP G.Adj M' ε → S M' →
          Dominates f M M' := by rfl

lemma IsGreatestMechanism.isOptimalMechanism {G : SimpleGraph D} {f : D → Rainbow V}
    {ε : ℝ} {S : (D → V → ℝ) → Prop} {M : D → V → ℝ}
    (h : IsGreatestMechanism G f ε S M) : IsOptimalMechanism G f ε S M :=
  ⟨h.1, h.2.1, h.2.2.1, fun M' hM'1 hM'2 hM'3 hdom ↦
    dominates_antisymm hdom (h.2.2.2 M' hM'1 hM'2 hM'3)⟩

lemma IsOptimalMechanism.eq_of_isGreatestMechanism {G : SimpleGraph D} {f : D → Rainbow V}
    {ε : ℝ} {S : (D → V → ℝ) → Prop} {M M₀ : D → V → ℝ}
    (hopt : IsOptimalMechanism G f ε S M) (hmax : IsGreatestMechanism G f ε S M₀) :
    M = M₀ :=
  (hopt.2.2.2 M₀ hmax.1 hmax.2.1 hmax.2.2.1
    (hmax.2.2.2 M hopt.1 hopt.2.1 hopt.2.2.1)).symm

lemma IsGreatestMechanism.maximizes_orderReasonable {G : SimpleGraph D} {f : D → Rainbow V}
    {ε : ℝ} {S : (D → V → ℝ) → Prop} {M : D → V → ℝ}
    (hmax : IsGreatestMechanism G f ε S M) {U : (D → V → ℝ) → ℝ}
    (hU : IsOrderReasonable G f ε U) {M' : D → V → ℝ}
    (hM'k : IsDiscreteMarkovKernel M') (hM'dp : IsPureDP G.Adj M' ε) (hM'S : S M') :
    U M' ≤ U M :=
  hU M M' hmax.1 hmax.2.1 hM'k hM'dp (hmax.2.2.2 M' hM'k hM'dp hM'S)

end OrderReasonableAndOptimality

section WeakGraphMorphisms

variable {D₁ D₂ D₃ V : Type*}

/-- A weak graph morphism between simple graphs $G_1$ and $G_2$ is a vertex map
$g : D_1 \to D_2$ sending every edge $d \sim_1 d'$ either to an edge $g(d) \sim_2 g(d')$ or to
equal vertices $g(d) = g(d')$. -/
@[ext]
structure WeakGraphHom (G₁ : SimpleGraph D₁) (G₂ : SimpleGraph D₂) where
  /-- Underlying vertex map. -/
  toFun : D₁ → D₂
  /-- Adjacent vertices map to adjacent or equal vertices. -/
  map_adj_or_eq' : ∀ ⦃u v : D₁⦄, G₁.Adj u v → G₂.Adj (toFun u) (toFun v) ∨ toFun u = toFun v

instance {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂} :
    FunLike (WeakGraphHom G₁ G₂) D₁ D₂ where
  coe := WeakGraphHom.toFun
  coe_injective f g h := by cases f; cases g; congr

lemma WeakGraphHom.map_adj_or_eq {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂}
    (g : WeakGraphHom G₁ G₂) {u v : D₁} (h : G₁.Adj u v) :
    G₂.Adj (g u) (g v) ∨ g u = g v :=
  g.map_adj_or_eq' h

/-- Every strict `SimpleGraph.Hom` defines a `WeakGraphHom`. -/
def WeakGraphHom.ofSimpleGraphHom {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂}
    (g : G₁ →g G₂) : WeakGraphHom G₁ G₂ where
  toFun := g
  map_adj_or_eq' _ _ h := Or.inl (g.map_adj h)

@[simp]
lemma WeakGraphHom.ofSimpleGraphHom_apply {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂}
    (g : G₁ →g G₂) (d : D₁) : WeakGraphHom.ofSimpleGraphHom g d = g d := by rfl

/-- Identity weak graph morphism. -/
def WeakGraphHom.id (G : SimpleGraph D₁) : WeakGraphHom G G where
  toFun d := d
  map_adj_or_eq' _ _ h := Or.inl h

@[simp]
lemma WeakGraphHom.id_apply (G : SimpleGraph D₁) (d : D₁) : WeakGraphHom.id G d = d := by rfl

/-- Composition of weak graph morphisms. -/
def WeakGraphHom.comp {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂} {G₃ : SimpleGraph D₃}
    (g₂ : WeakGraphHom G₂ G₃) (g₁ : WeakGraphHom G₁ G₂) : WeakGraphHom G₁ G₃ where
  toFun := g₂ ∘ g₁
  map_adj_or_eq' _ _ h := by
    rcases g₁.map_adj_or_eq h with hadj | heq
    · exact g₂.map_adj_or_eq hadj
    · exact Or.inr (congrArg g₂ heq)

@[simp]
lemma WeakGraphHom.comp_apply {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂}
    {G₃ : SimpleGraph D₃} (g₂ : WeakGraphHom G₂ G₃) (g₁ : WeakGraphHom G₁ G₂) (d : D₁) :
    (g₂.comp g₁) d = g₂ (g₁ d) := by rfl

/-- Pullback of a discrete Markov kernel along a weak graph morphism preserves
`IsDiscreteMarkovKernel`. -/
theorem WeakGraphHom.pullback_isDiscreteMarkovKernel [Fintype V]
    {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂} (g : WeakGraphHom G₁ G₂)
    {M₂ : D₂ → V → ℝ} (hM₂ : IsDiscreteMarkovKernel M₂) :
    IsDiscreteMarkovKernel (fun d ↦ M₂ (g d)) :=
  fun d ↦ hM₂ (g d)

/-- Pullback theorem: for $\varepsilon \ge 0$, pulling back an $\varepsilon$-DP mechanism $M_2$
along a weak graph morphism $g : G_1 \to G_2$ yields an $\varepsilon$-DP mechanism $M_2 \circ g$
on $G_1$. -/
theorem WeakGraphHom.pullback_isPureDP {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂}
    (g : WeakGraphHom G₁ G₂) {M₂ : D₂ → V → ℝ} (hM₂k : ∀ d v, 0 ≤ M₂ d v)
    {ε : ℝ} (hε : 0 ≤ ε) (hM₂ : IsPureDP G₂.Adj M₂ ε) :
    IsPureDP G₁.Adj (fun d ↦ M₂ (g d)) ε := by
  rw [isPureDP_iff_singleton] at hM₂ ⊢
  intro d d' hadj v
  rcases g.map_adj_or_eq hadj with hadj2 | heq
  · exact hM₂ hadj2 v
  · rw [heq]
    have hnonneg : 0 ≤ M₂ (g d') v := hM₂k (g d') v
    have h1exp : 1 ≤ Real.exp ε := Real.one_le_exp hε
    calc
      M₂ (g d') v = 1 * M₂ (g d') v := (one_mul _).symm
      _ ≤ Real.exp ε * M₂ (g d') v := mul_le_mul_of_nonneg_right h1exp hnonneg

end WeakGraphMorphisms

section RainbowRegions

variable {D D₁ D₂ V : Type*} [Fintype V]

/-- A function $g : D_1 \to D_2$ is rainbow-preserving between preference functions $f_1$ and
$f_2$ if $f_1(d) = f_2(g(d))$ for every $d \in D_1$. -/
def IsRainbowPreserving (f₁ : D₁ → Rainbow V) (f₂ : D₂ → Rainbow V) (g : D₁ → D₂) : Prop :=
  ∀ d : D₁, f₁ d = f₂ (g d)

lemma isRainbowPreserving_def (f₁ : D₁ → Rainbow V) (f₂ : D₂ → Rainbow V) (g : D₁ → D₂) :
    IsRainbowPreserving f₁ f₂ g = (∀ d : D₁, f₁ d = f₂ (g d)) := by rfl

@[simp]
lemma isRainbowPreserving_iff (f₁ : D₁ → Rainbow V) (f₂ : D₂ → Rainbow V) (g : D₁ → D₂) :
    IsRainbowPreserving f₁ f₂ g ↔ ∀ d : D₁, f₁ d = f₂ (g d) := by rfl

/-- The constant-rainbow region $C = \{ d \in D \mid f(d) = c \}$ for a rainbow $c$. -/
def region (f : D → Rainbow V) (c : Rainbow V) : Set D :=
  {d : D | f d = c}

lemma region_def (f : D → Rainbow V) (c : Rainbow V) :
    region f c = {d : D | f d = c} := by rfl

@[simp]
lemma mem_region_iff (f : D → Rainbow V) (c : Rainbow V) (d : D) :
    d ∈ region f c ↔ f d = c := by rfl

/-- The interior $\interior{C} = \{ d \in C \mid \forall d', d \sim d' \implies d' \in C \}$
of a constant-rainbow region. -/
def regionInterior (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) : Set D :=
  {d ∈ region f c | ∀ d' : D, G.Adj d d' → d' ∈ region f c}

lemma regionInterior_def (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) :
    regionInterior G f c = {d ∈ region f c | ∀ d' : D, G.Adj d d' → d' ∈ region f c} := by rfl

@[simp]
lemma mem_regionInterior_iff (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) (d : D) :
    d ∈ regionInterior G f c ↔ f d = c ∧ ∀ d' : D, G.Adj d d' → f d' = c := by rfl

/-- The boundary $\partial C = C \setminus \interior{C}$ of a constant-rainbow region. -/
def regionBoundary (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) : Set D :=
  region f c \ regionInterior G f c

lemma regionBoundary_def (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) :
    regionBoundary G f c = region f c \ regionInterior G f c := by rfl

@[simp]
lemma mem_regionBoundary_iff (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) (d : D) :
    d ∈ regionBoundary G f c ↔ f d = c ∧ ∃ d' : D, G.Adj d d' ∧ f d' ≠ c := by
  simp only [regionBoundary_def, Set.mem_sdiff, mem_region_iff, mem_regionInterior_iff]
  constructor
  · rintro ⟨hd, hnot⟩
    refine ⟨hd, ?_⟩
    by_contra! hall
    exact hnot ⟨hd, hall⟩
  · rintro ⟨hd, d', hadj, hne⟩
    exact ⟨hd, fun ⟨_, hall⟩ ↦ hne (hall d' hadj)⟩

lemma regionBoundary_subset_region (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) :
    regionBoundary G f c ⊆ region f c :=
  fun _ h ↦ ((mem_regionBoundary_iff G f c _).mp h).1

lemma regionInterior_subset_region (G : SimpleGraph D) (f : D → Rainbow V) (c : Rainbow V) :
    regionInterior G f c ⊆ region f c :=
  fun _ h ↦ ((mem_regionInterior_iff G f c _).mp h).1

/-- Every edge joining two distinct rainbow regions has both endpoints in their respective
region boundaries. -/
lemma mem_regionBoundary_of_adj_ne {G : SimpleGraph D} {f : D → Rainbow V} {d d' : D}
    (hadj : G.Adj d d') (hne : f d ≠ f d') :
    d ∈ regionBoundary G f (f d) ∧ d' ∈ regionBoundary G f (f d') :=
  ⟨(mem_regionBoundary_iff G f (f d) d).mpr ⟨rfl, d', hadj, hne.symm⟩,
    (mem_regionBoundary_iff G f (f d') d').mpr ⟨rfl, d, hadj.symm, hne⟩⟩

/-- A mechanism $M : D \to V \to \mathbb{R}$ is boundary homogeneous with respect to $(G, f)$
if for every rainbow $c$, $M(d)$ is constant across all boundary datasets $d \in \partial C$. -/
def IsBoundaryHomogeneous (G : SimpleGraph D) (f : D → Rainbow V) (M : D → V → ℝ) : Prop :=
  ∀ c : Rainbow V, ∀ d ∈ regionBoundary G f c, ∀ d' ∈ regionBoundary G f c,
    ∀ v : V, M d v = M d' v

lemma isBoundaryHomogeneous_def (G : SimpleGraph D) (f : D → Rainbow V) (M : D → V → ℝ) :
    IsBoundaryHomogeneous G f M =
      (∀ c : Rainbow V, ∀ d ∈ regionBoundary G f c, ∀ d' ∈ regionBoundary G f c,
        ∀ v : V, M d v = M d' v) := by rfl

lemma isBoundaryHomogeneous_iff (G : SimpleGraph D) (f : D → Rainbow V) (M : D → V → ℝ) :
    IsBoundaryHomogeneous G f M ↔
      ∀ c : Rainbow V, ∀ d ∈ regionBoundary G f c, ∀ d' ∈ regionBoundary G f c,
        ∀ v : V, M d v = M d' v := by rfl

/-- A mechanism $M$ agrees with a prescribed boundary distribution family $m$ on all region
boundaries $\partial C$. -/
def HasBoundaryDist (G : SimpleGraph D) (f : D → Rainbow V) (M : D → V → ℝ)
    (m : Rainbow V → V → ℝ) : Prop :=
  ∀ c : Rainbow V, ∀ d ∈ regionBoundary G f c, M d = m c

lemma hasBoundaryDist_def (G : SimpleGraph D) (f : D → Rainbow V) (M : D → V → ℝ)
    (m : Rainbow V → V → ℝ) :
    HasBoundaryDist G f M m = (∀ c : Rainbow V, ∀ d ∈ regionBoundary G f c, M d = m c) := by rfl

@[simp]
lemma hasBoundaryDist_iff (G : SimpleGraph D) (f : D → Rainbow V) (M : D → V → ℝ)
    (m : Rainbow V → V → ℝ) :
    HasBoundaryDist G f M m ↔ ∀ c : Rainbow V, ∀ d ∈ regionBoundary G f c, M d = m c := by rfl

lemma HasBoundaryDist.isBoundaryHomogeneous {G : SimpleGraph D} {f : D → Rainbow V}
    {M : D → V → ℝ} {m : Rainbow V → V → ℝ} (h : HasBoundaryDist G f M m) :
    IsBoundaryHomogeneous G f M :=
  fun c d hd d' hd' v ↦ by rw [h c d hd, h c d' hd']

lemma IsBoundaryHomogeneous.exists_hasBoundaryDist {G : SimpleGraph D} {f : D → Rainbow V}
    {M : D → V → ℝ} (hM : IsDiscreteMarkovKernel M) (hbh : IsBoundaryHomogeneous G f M)
    (hbase : V → ℝ) (hbase_dist : IsProbDist hbase) :
    ∃ m : Rainbow V → V → ℝ, (∀ c, IsProbDist (m c)) ∧ HasBoundaryDist G f M m := by
  classical
  refine ⟨fun c ↦ if h : (regionBoundary G f c).Nonempty then M h.some else hbase, ?_, ?_⟩
  · intro c
    dsimp only
    split_ifs with h
    · exact hM h.some
    · exact hbase_dist
  · intro c d hd
    have hne : (regionBoundary G f c).Nonempty := ⟨d, hd⟩
    simp only [hne, ↓reduceDIte]
    ext v
    exact hbh c d hd hne.some hne.some_mem v

/-- Pulling back a mechanism along a rainbow-preserving weak graph morphism preserves
boundary values `HasBoundaryDist` whenever every boundary point maps to a boundary point (or
in general along boundary-to-boundary maps). -/
lemma pullback_hasBoundaryDist_of_mapsTo {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂}
    {f₁ : D₁ → Rainbow V} {f₂ : D₂ → Rainbow V} (g : D₁ → D₂)
    (hmap : ∀ c : Rainbow V, Set.MapsTo g (regionBoundary G₁ f₁ c) (regionBoundary G₂ f₂ c))
    {M₂ : D₂ → V → ℝ} {m : Rainbow V → V → ℝ} (hM₂ : HasBoundaryDist G₂ f₂ M₂ m) :
    HasBoundaryDist G₁ f₁ (fun d ↦ M₂ (g d)) m :=
  fun c d hd ↦ hM₂ c (g d) (hmap c hd)

/-- The $(n, c)$-line preference function on $\mathrm{Fin}\,n$, assigning the constant rainbow $c$
to every vertex of `SimpleGraph.pathGraph n`. -/
def linePref (n : ℕ) (c : Rainbow V) : Fin n → Rainbow V := fun _ ↦ c

@[simp]
lemma linePref_apply (n : ℕ) (c : Rainbow V) (i : Fin n) : linePref n c i = c := by rfl

omit [Fintype V] in
/-- Boundary condition on the $(n, c)$-line graph `SimpleGraph.pathGraph n`, prescribing the
output distribution $m_0$ at the boundary vertex $0$. -/
def HasLineBoundary (n : ℕ) [NeZero n] (M : Fin n → V → ℝ) (m₀ : V → ℝ) : Prop :=
  M 0 = m₀

omit [Fintype V] in
@[simp]
lemma hasLineBoundary_iff (n : ℕ) [NeZero n] (M : Fin n → V → ℝ) (m₀ : V → ℝ) :
    HasLineBoundary n M m₀ ↔ M 0 = m₀ := by rfl

end RainbowRegions

end Papers.arxiv_2202_03974
