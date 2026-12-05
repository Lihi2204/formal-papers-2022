module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aman Deep, Rakesh Batra, "Common best
   proximity point theorems under proximal $F$-weak dominance in complete metric spaces",
   arXiv:2204.07831, https://arxiv.org/abs/2204.07831. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07831.Preliminaries
public import PaperLib.Topology.FixedPoint.BestProximity

/-!
# Common Best Proximity Point Theorems under Proximal $F$-Weak Dominance

This module formalizes the proximal definitions and main common best proximity point and common
fixed point theorems from Sections 2 and 3 of Aman Deep and Rakesh Batra, *"Common best proximity
point theorems under proximal $F$-weak dominance in complete metric spaces"* (`arXiv:2204.07831`),
reusing `Metric.setInfDist`, `Metric.proximalSubset`, and `Metric.IsBestProximityPoint` from
`PaperLib.Topology.FixedPoint.BestProximity`.

## Main declarations

- `imageOn`, `restrictToImage`, `proximalPullback`: subset images, codomain restrictions, and
  pullback $\xi = (\psi_{|S_1^0})^{-1} \circ \phi_{|S_1^0}$ on canonical proximal subsets
  $S_1^0 = \mathrm{proximalSubset}(S_1, S_2)$ and $S_2^0 = \mathrm{proximalSubset}(S_2, S_1)$.
- `ProximallyCommuting`, `IsCommonBestProximityPt` (with `IsCommonBestProximityPt.isMinOn`),
  `ProximallyFDominates`, `ProximallyFWeaklyDominates`, `FWeaklyDominates`: proximal commutativity,
  common best proximity points via `Metric.IsBestProximityPoint`, dominance notions, and their
  equivalences and implications.
- `exists_seq_proximal_convergent`: construction and convergence of the proximal sequence $(a_i)$.
- `existsUnique_commonBestProximityPt_of_coincidence`: unique common best proximity point from a
  coincidence point in $S_1^0$.
- `existsUnique_commonBestProximityPt_of_continuous_of_closed`,
  `existsUnique_commonBestProximityPt_of_injective_of_closed`: main common best proximity theorems.
- `existsUnique_commonFixedPt_of_continuous_of_closed`: common fixed point specialization.
- `existsUnique_commonBestProximityPt_of_proximallyFDominates`: continuous $F$-dominance corollary.

## Source correspondence

- Specification file: `main.tex`
- Section 2 (notations): `Metric.setInfDist`, `Metric.proximalSubset`, `imageOn`,
  `restrictToImage`, `proximalPullback`.
- Section 2, Definition 2: `ProximallyCommuting`, `proximallyCommuting_self_iff`,
  `proximallyCommuting_univ_iff`.
- Section 2, Definition 3 and minimization remark: `IsCommonBestProximityPt`,
  `isCommonBestProximityPt_dist_iff`, `IsCommonBestProximityPt.isMinOn`,
  `isCommonBestProximityPt_self_iff`.
- `\label{F-dominating}` (Section 2, Definition 4): `ProximallyFDominates`.
- `\label{F-weakly-dominating}` (Section 3, Definition 6): `ProximallyFWeaklyDominates`.
- `\label{proper-extension-proposition}` (Section 3, Proposition 1):
  `ProximallyFDominates.proximallyFWeaklyDominates`.
- `\label{f-g-x-propostion}` (Section 3, Definition 7): `FWeaklyDominates`,
  `fWeaklyDominates_iff_proximallyFWeaklyDominates`.
- Section 3, Proposition 2: `fWeaklyDominates_id_iff_isFWeakContraction`.
- `\label{sequence-lemma}` (Section 3, Lemma 1): `exists_seq_proximal_convergent`.
- `\label{coincidence-lemma}` (Section 3, Lemma 2):
  `existsUnique_commonBestProximityPt_of_coincidence`.
- `\label{closed-continuous}` (Section 3, Theorem 3):
  `existsUnique_commonBestProximityPt_of_continuous_of_closed`.
- Section 3, Theorem 4: `existsUnique_commonBestProximityPt_of_injective_of_closed`.
- Section 3, Theorem 5: `existsUnique_commonFixedPt_of_continuous_of_closed`.
- `\label{sir-theorem}` (Section 3, Corollary 1):
  `existsUnique_commonBestProximityPt_of_proximallyFDominates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07831

section ProximalPreliminaries

open Filter
open scoped Topology

variable {M : Type*}

/-- If `Metric.proximalSubset S₁ S₂` is nonempty, then `S₁` is nonempty. -/
lemma nonempty_left_of_proximalSubset_nonempty [PseudoMetricSpace M] {S₁ S₂ : Set M}
    (h : (Metric.proximalSubset S₁ S₂).Nonempty) : S₁.Nonempty :=
  h.mono (Metric.proximalSubset_subset S₁ S₂)

/-- If `Metric.proximalSubset S₁ S₂` is nonempty, then `S₂` is nonempty. -/
lemma nonempty_right_of_proximalSubset_nonempty [PseudoMetricSpace M] {S₁ S₂ : Set M}
    (h : (Metric.proximalSubset S₁ S₂).Nonempty) : S₂.Nonempty :=
  (Metric.proximalSubset_nonempty_iff.mp h).mono (Metric.proximalSubset_subset S₂ S₁)

/-- Ambient image $\varphi(S) \subseteq M$ of $S \subseteq S_1$ under $\varphi : S_1 \to S_2$. -/
def imageOn {S₁ S₂ : Set M} (φ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) : Set M :=
  Set.range fun x : S ↦ (φ ⟨x.1, hS x.2⟩ : M)

/-- Definitional unfolding of `imageOn`. -/
lemma imageOn_def {S₁ S₂ : Set M} (φ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) :
    imageOn φ S hS = Set.range fun x : S ↦ (φ ⟨x.1, hS x.2⟩ : M) := by rfl

/-- Membership characterization for `imageOn`. -/
@[simp, grind =]
lemma mem_imageOn_iff {S₁ S₂ : Set M} (φ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) (y : M) :
    y ∈ imageOn φ S hS ↔ ∃ x : S, (φ ⟨x.1, hS x.2⟩ : M) = y := Iff.rfl

/-- Every value `(φ ⟨x.1, hS x.2⟩ : M)` for `x : S` belongs to `imageOn φ S hS`. -/
lemma mem_imageOn_self {S₁ S₂ : Set M} (φ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) (x : S) :
    (φ ⟨x.1, hS x.2⟩ : M) ∈ imageOn φ S hS := ⟨x, rfl⟩

/-- Restriction $\varphi_{|S} : S \to \varphi(S)$ of a map $\varphi : S_1 \to S_2$ to a subset
$S \subseteq S_1$, viewed as mapping into its range inside $S_2$. -/
def restrictToImage {S₁ S₂ : Set M} (φ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) :
    S → Set.range (fun x : S ↦ φ ⟨x.1, hS x.2⟩) :=
  fun x ↦ ⟨φ ⟨x.1, hS x.2⟩, x, rfl⟩

/-- Definitional unfolding of `restrictToImage`. -/
lemma restrictToImage_def {S₁ S₂ : Set M} (φ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) :
    restrictToImage φ S hS = fun x ↦ ⟨φ ⟨x.1, hS x.2⟩, x, rfl⟩ := by rfl

/-- Coercion of `restrictToImage φ S hS x` to `S₂`. -/
@[simp, grind =]
lemma restrictToImage_apply {S₁ S₂ : Set M} (φ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) (x : S) :
    (restrictToImage φ S hS x : S₂) = φ ⟨x.1, hS x.2⟩ := by rfl

/-- If `φ : S₁ → S₂` is continuous, then its restriction `restrictToImage φ S hS` is continuous. -/
theorem continuous_restrictToImage [TopologicalSpace M] {S₁ S₂ : Set M} {φ : S₁ → S₂}
    (hφ : Continuous φ) (S : Set M) (hS : S ⊆ S₁) :
    Continuous (restrictToImage φ S hS) :=
  Continuous.subtype_mk (hφ.comp (continuous_subtype_val.subtype_mk fun x ↦ hS x.2)) _

/-- If `fun x : S ↦ φ ⟨x.1, hS x.2⟩` has sequentially closed graph, then `restrictToImage φ S hS`
has sequentially closed graph. -/
theorem hasSeqClosedGraph_restrictToImage_of_comp [TopologicalSpace M] {S₁ S₂ : Set M}
    {φ : S₁ → S₂} (S : Set M) (hS : S ⊆ S₁)
    (hφ : HasSeqClosedGraph (fun x : S ↦ φ ⟨x.1, hS x.2⟩)) :
    HasSeqClosedGraph (restrictToImage φ S hS) := by
  refine hasSeqClosedGraph_iff.mpr fun x a b hx hb ↦ ?_
  have hb' : Tendsto (fun i ↦ φ ⟨(x i).1, hS (x i).2⟩) atTop (𝓝 (b : S₂)) :=
    (continuous_subtype_val.tendsto b).comp hb
  exact Subtype.ext (hasSeqClosedGraph_iff.mp hφ x a (b : S₂) hx hb')

/-- If `φ : S₁ → S₂` has sequentially closed graph, then `restrictToImage φ S hS` has sequentially
closed graph. -/
theorem hasSeqClosedGraph_restrictToImage [TopologicalSpace M] {S₁ S₂ : Set M} {φ : S₁ → S₂}
    (hφ : HasSeqClosedGraph φ) (S : Set M) (hS : S ⊆ S₁) :
    HasSeqClosedGraph (restrictToImage φ S hS) := by
  refine hasSeqClosedGraph_restrictToImage_of_comp S hS (hasSeqClosedGraph_iff.mpr ?_)
  intro x a b hx hb
  have hincl : Continuous (fun y : S ↦ (⟨y.1, hS y.2⟩ : S₁)) :=
    continuous_subtype_val.subtype_mk fun y ↦ hS y.2
  exact hasSeqClosedGraph_iff.mp hφ
    (fun i ↦ ⟨(x i).1, hS (x i).2⟩) ⟨a.1, hS a.2⟩ b ((hincl.tendsto a).comp hx) hb

/-- Injectivity of `restrictToImage ψ S hS` holds if and only if `ψ` is injective on `S`. -/
theorem restrictToImage_injective_iff {S₁ S₂ : Set M} (ψ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁) :
    Function.Injective (restrictToImage ψ S hS) ↔
      ∀ x₁ x₂ : S, ψ ⟨x₁.1, hS x₁.2⟩ = ψ ⟨x₂.1, hS x₂.2⟩ → x₁ = x₂ :=
  ⟨fun hinj _ _ heq ↦ hinj (Subtype.ext heq),
    fun h x₁ x₂ heq ↦ h x₁ x₂ (congrArg Subtype.val heq)⟩

/-- Noncomputable pullback map $\xi : S \to S$ satisfying $\psi(\xi(x)) = \phi(x)$ whenever
$\phi(S) \subseteq \psi(S)$. -/
noncomputable def proximalPullback {S₁ S₂ : Set M} (φ ψ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁)
    (hsub : imageOn φ S hS ⊆ imageOn ψ S hS) : S → S :=
  fun x ↦ Classical.choose ((mem_imageOn_iff ψ S hS _).mp (hsub (mem_imageOn_self φ S hS x)))

/-- Definitional unfolding of `proximalPullback`. -/
lemma proximalPullback_def {S₁ S₂ : Set M} (φ ψ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁)
    (hsub : imageOn φ S hS ⊆ imageOn ψ S hS) :
    proximalPullback φ ψ S hS hsub = fun x ↦
      Classical.choose ((mem_imageOn_iff ψ S hS _).mp (hsub (mem_imageOn_self φ S hS x))) := by
  rfl

/-- Characteristic equation of the pullback: `ψ` evaluated at `proximalPullback φ ψ S hS hsub x`
agrees with `φ` at `x`. -/
lemma proximalPullback_spec {S₁ S₂ : Set M} (φ ψ : S₁ → S₂) (S : Set M) (hS : S ⊆ S₁)
    (hsub : imageOn φ S hS ⊆ imageOn ψ S hS) (x : S) :
    ψ ⟨(proximalPullback φ ψ S hS hsub x).1, hS (proximalPullback φ ψ S hS hsub x).2⟩ =
      φ ⟨x.1, hS x.2⟩ :=
  Subtype.ext (Classical.choose_spec
    ((mem_imageOn_iff ψ S hS _).mp (hsub (mem_imageOn_self φ S hS x))))

/-- When `restrictToImage ψ S hS` is injective and `φ ⟨x.1, hS x.2⟩ = ψ ⟨y.1, hS y.2⟩`, the
pullback `proximalPullback φ ψ S hS hsub` sends `x` to `y`. -/
lemma proximalPullback_eq_of_eq {S₁ S₂ : Set M} {φ ψ : S₁ → S₂} {S : Set M} {hS : S ⊆ S₁}
    (hsub : imageOn φ S hS ⊆ imageOn ψ S hS)
    (hψ_inj : Function.Injective (restrictToImage ψ S hS))
    {x y : S} (heq : φ ⟨x.1, hS x.2⟩ = ψ ⟨y.1, hS y.2⟩) :
    proximalPullback φ ψ S hS hsub x = y :=
  (restrictToImage_injective_iff ψ S hS).mp hψ_inj _ y
    ((proximalPullback_spec φ ψ S hS hsub x).trans heq)

end ProximalPreliminaries

section ProximalDominanceDefinitions

variable {M : Type*}

/-- Two mappings $\phi, \psi : S_1 \to S_2$ are *proximally commuting* if whenever
$d(a, \phi x) = d(b, \psi x) = d(S_1, S_2)$ for $a, b, x \in S_1$, one has $\phi b = \psi a$. -/
def ProximallyCommuting [PseudoMetricSpace M] {S₁ S₂ : Set M} (φ ψ : S₁ → S₂) : Prop :=
  ∀ a b x : S₁,
    dist (a : M) (φ x) = Metric.setInfDist S₁ S₂ →
      dist (b : M) (ψ x) = Metric.setInfDist S₁ S₂ → φ b = ψ a

/-- Definitional unfolding of `ProximallyCommuting`. -/
lemma proximallyCommuting_def [PseudoMetricSpace M] {S₁ S₂ : Set M} (φ ψ : S₁ → S₂) :
    ProximallyCommuting φ ψ = (∀ a b x : S₁,
      dist (a : M) (φ x) = Metric.setInfDist S₁ S₂ →
        dist (b : M) (ψ x) = Metric.setInfDist S₁ S₂ → φ b = ψ a) := by rfl

/-- Unfolding characterization of `ProximallyCommuting`. -/
@[simp, grind =]
lemma proximallyCommuting_iff [PseudoMetricSpace M] {S₁ S₂ : Set M} {φ ψ : S₁ → S₂} :
    ProximallyCommuting φ ψ ↔ ∀ a b x : S₁,
      dist (a : M) (φ x) = Metric.setInfDist S₁ S₂ →
        dist (b : M) (ψ x) = Metric.setInfDist S₁ S₂ → φ b = ψ a := Iff.rfl

/-- Symmetry of proximal commutativity. -/
theorem ProximallyCommuting.symm [PseudoMetricSpace M] {S₁ S₂ : Set M} {φ ψ : S₁ → S₂}
    (h : ProximallyCommuting φ ψ) : ProximallyCommuting ψ φ :=
  fun a b x ha hb ↦ (h b a x hb ha).symm

/-- For self-maps $\phi, \psi : S \to S$ in a metric space, proximal commutativity coincides with
ordinary commutativity `Function.Commute φ ψ`. -/
theorem proximallyCommuting_self_iff [MetricSpace M] {S : Set M} {φ ψ : S → S} :
    ProximallyCommuting φ ψ ↔ Function.Commute φ ψ := by
  simp only [proximallyCommuting_iff, Metric.setInfDist_self, dist_eq_zero, Subtype.coe_inj]
  exact ⟨fun h x ↦ h (φ x) (ψ x) x rfl rfl, fun h a b x ha hb ↦ by subst ha hb; exact h x⟩

/-- Ambient self-maps $\phi, \psi : M \to M$ on a metric space commute if and only if their
restrictions to `Set.univ` commute proximally. -/
theorem proximallyCommuting_univ_iff [MetricSpace M] {φ ψ : M → M} :
    ProximallyCommuting
        (fun x : (Set.univ : Set M) ↦ (⟨φ x.1, Set.mem_univ _⟩ : (Set.univ : Set M)))
        (fun x : (Set.univ : Set M) ↦ (⟨ψ x.1, Set.mem_univ _⟩ : (Set.univ : Set M))) ↔
      Function.Commute φ ψ := by
  rw [proximallyCommuting_self_iff]
  exact ⟨fun h x ↦ congrArg Subtype.val (h ⟨x, Set.mem_univ x⟩), fun h x ↦ Subtype.ext (h x.1)⟩

/-- A point $x^* \in S_1$ is a *common best proximity point* of $\phi, \psi : S_1 \to S_2$ if it
is a best proximity point of both $\phi$ and $\psi$, i.e., $d(x^*, \phi x^*) = d(S_1, S_2)$ and
$d(x^*, \psi x^*) = d(S_1, S_2)$. -/
def IsCommonBestProximityPt [PseudoMetricSpace M] {S₁ S₂ : Set M} (φ ψ : S₁ → S₂)
    (x : S₁) : Prop :=
  Metric.IsBestProximityPoint S₁ S₂ φ x ∧ Metric.IsBestProximityPoint S₁ S₂ ψ x

/-- Definitional unfolding of `IsCommonBestProximityPt`. -/
lemma isCommonBestProximityPt_def [PseudoMetricSpace M] {S₁ S₂ : Set M} (φ ψ : S₁ → S₂)
    (x : S₁) :
    IsCommonBestProximityPt φ ψ x =
      (Metric.IsBestProximityPoint S₁ S₂ φ x ∧ Metric.IsBestProximityPoint S₁ S₂ ψ x) := by rfl

/-- Unfolding characterization of `IsCommonBestProximityPt`. -/
@[simp, grind =]
lemma isCommonBestProximityPt_iff [PseudoMetricSpace M] {S₁ S₂ : Set M} {φ ψ : S₁ → S₂}
    {x : S₁} :
    IsCommonBestProximityPt φ ψ x ↔
      Metric.IsBestProximityPoint S₁ S₂ φ x ∧ Metric.IsBestProximityPoint S₁ S₂ ψ x := Iff.rfl

/-- Distance characterization of `IsCommonBestProximityPt`. -/
lemma isCommonBestProximityPt_dist_iff [PseudoMetricSpace M] {S₁ S₂ : Set M} {φ ψ : S₁ → S₂}
    {x : S₁} :
    IsCommonBestProximityPt φ ψ x ↔
      dist (x : M) (φ x) = Metric.setInfDist S₁ S₂ ∧
        dist (x : M) (ψ x) = Metric.setInfDist S₁ S₂ := by
  simp only [isCommonBestProximityPt_iff, Metric.isBestProximityPoint_iff]

/-- Every common best proximity point of $\phi, \psi : S_1 \to S_2$ lies in $S_1^0$. -/
lemma IsCommonBestProximityPt.mem_proximalSubset [PseudoMetricSpace M] {S₁ S₂ : Set M}
    {φ ψ : S₁ → S₂} {x : S₁} (hx : IsCommonBestProximityPt φ ψ x) :
    (x : M) ∈ Metric.proximalSubset S₁ S₂ :=
  hx.1.mem_proximalSubset

/-- At any common best proximity point $x^* \in S_1$ of $\phi, \psi : S_1 \to S_2$, both
displacement functionals $z \mapsto d(z, \phi z)$ and $z \mapsto d(z, \psi z)$ attain their global
minimum over $S_1$. -/
theorem IsCommonBestProximityPt.isMinOn [PseudoMetricSpace M] {S₁ S₂ : Set M}
    {φ ψ : S₁ → S₂} {x : S₁} (hx : IsCommonBestProximityPt φ ψ x) :
    IsMinOn (fun z : S₁ ↦ dist (z : M) (φ z : M)) Set.univ x ∧
      IsMinOn (fun z : S₁ ↦ dist (z : M) (ψ z : M)) Set.univ x :=
  ⟨hx.1.isMinOn, hx.2.isMinOn⟩

/-- For self-maps $\phi, \psi : S \to S$ in a metric space, a common best proximity point is
precisely a common fixed point. -/
theorem isCommonBestProximityPt_self_iff [MetricSpace M] {S : Set M} {φ ψ : S → S} {x : S} :
    IsCommonBestProximityPt φ ψ x ↔ Function.IsFixedPt φ x ∧ Function.IsFixedPt ψ x := by
  simp only [isCommonBestProximityPt_iff, Metric.isBestProximityPoint_self_iff, Function.IsFixedPt]

/-- A mapping $\psi : S_1 \to S_2$ *$F$-dominates $\phi : S_1 \to S_2$ proximally* if
$F \in \mathcal{F}$ and there exists $\tau > 0$ such that whenever
$d(a_1, \phi x_1) = d(a_2, \phi x_2) = d(S_1, S_2)$,
$d(b_1, \psi x_1) = d(b_2, \psi x_2) = d(S_1, S_2)$, and $a_1 \neq a_2$, one has $b_1 \neq b_2$ and
$\tau + F(d(a_1, a_2)) \le F(d(b_1, b_2))$. -/
def ProximallyFDominates [MetricSpace M] {S₁ S₂ : Set M} (F : ℝ → ℝ) (ψ φ : S₁ → S₂) : Prop :=
  IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ a₁ a₂ b₁ b₂ x₁ x₂ : S₁,
      dist (a₁ : M) (φ x₁) = Metric.setInfDist S₁ S₂ →
      dist (a₂ : M) (φ x₂) = Metric.setInfDist S₁ S₂ →
      dist (b₁ : M) (ψ x₁) = Metric.setInfDist S₁ S₂ →
      dist (b₂ : M) (ψ x₂) = Metric.setInfDist S₁ S₂ →
      a₁ ≠ a₂ → b₁ ≠ b₂ ∧ τ + F (dist (a₁ : M) a₂) ≤ F (dist (b₁ : M) b₂)

/-- Definitional unfolding of `ProximallyFDominates`. -/
lemma proximallyFDominates_def [MetricSpace M] {S₁ S₂ : Set M} (F : ℝ → ℝ) (ψ φ : S₁ → S₂) :
    ProximallyFDominates F ψ φ = (IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ a₁ a₂ b₁ b₂ x₁ x₂ : S₁,
        dist (a₁ : M) (φ x₁) = Metric.setInfDist S₁ S₂ →
        dist (a₂ : M) (φ x₂) = Metric.setInfDist S₁ S₂ →
        dist (b₁ : M) (ψ x₁) = Metric.setInfDist S₁ S₂ →
        dist (b₂ : M) (ψ x₂) = Metric.setInfDist S₁ S₂ →
        a₁ ≠ a₂ → b₁ ≠ b₂ ∧ τ + F (dist (a₁ : M) a₂) ≤ F (dist (b₁ : M) b₂)) := by rfl

/-- Unfolding characterization of `ProximallyFDominates`. -/
@[simp, grind =]
lemma proximallyFDominates_iff [MetricSpace M] {S₁ S₂ : Set M} {F : ℝ → ℝ} {ψ φ : S₁ → S₂} :
    ProximallyFDominates F ψ φ ↔ IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ a₁ a₂ b₁ b₂ x₁ x₂ : S₁,
        dist (a₁ : M) (φ x₁) = Metric.setInfDist S₁ S₂ →
        dist (a₂ : M) (φ x₂) = Metric.setInfDist S₁ S₂ →
        dist (b₁ : M) (ψ x₁) = Metric.setInfDist S₁ S₂ →
        dist (b₂ : M) (ψ x₂) = Metric.setInfDist S₁ S₂ →
        a₁ ≠ a₂ → b₁ ≠ b₂ ∧ τ + F (dist (a₁ : M) a₂) ≤ F (dist (b₁ : M) b₂) := Iff.rfl

/-- The control function $F$ in `ProximallyFDominates` belongs to Wardowski's family
$\mathcal{F}$. -/
lemma ProximallyFDominates.isWardowskiFunction [MetricSpace M] {S₁ S₂ : Set M} {F : ℝ → ℝ}
    {ψ φ : S₁ → S₂} (h : ProximallyFDominates F ψ φ) : IsWardowskiFunction F := h.1

/-- A mapping $\psi : S_1 \to S_2$ *$F$-weakly dominates $\phi : S_1 \to S_2$ proximally* if
$F \in \mathcal{F}$ and there exists $\tau > 0$ such that whenever
$d(a_1, \phi x_1) = d(a_2, \phi x_2) = d(S_1, S_2)$,
$d(b_1, \psi x_1) = d(b_2, \psi x_2) = d(S_1, S_2)$, and $a_1 \neq a_2$, one has
$M_d(a_1, a_2, b_1, b_2) \neq 0$ and $\tau + F(d(a_1, a_2)) \le F(M_d(a_1, a_2, b_1, b_2))$. -/
def ProximallyFWeaklyDominates [MetricSpace M] {S₁ S₂ : Set M} (F : ℝ → ℝ) (ψ φ : S₁ → S₂) :
    Prop :=
  IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ a₁ a₂ b₁ b₂ x₁ x₂ : S₁,
      dist (a₁ : M) (φ x₁) = Metric.setInfDist S₁ S₂ →
      dist (a₂ : M) (φ x₂) = Metric.setInfDist S₁ S₂ →
      dist (b₁ : M) (ψ x₁) = Metric.setInfDist S₁ S₂ →
      dist (b₂ : M) (ψ x₂) = Metric.setInfDist S₁ S₂ →
      a₁ ≠ a₂ → ciricQuadMax (a₁ : M) a₂ b₁ b₂ ≠ 0 ∧
        τ + F (dist (a₁ : M) a₂) ≤ F (ciricQuadMax (a₁ : M) a₂ b₁ b₂)

/-- Definitional unfolding of `ProximallyFWeaklyDominates`. -/
lemma proximallyFWeaklyDominates_def [MetricSpace M] {S₁ S₂ : Set M} (F : ℝ → ℝ)
    (ψ φ : S₁ → S₂) :
    ProximallyFWeaklyDominates F ψ φ = (IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ a₁ a₂ b₁ b₂ x₁ x₂ : S₁,
        dist (a₁ : M) (φ x₁) = Metric.setInfDist S₁ S₂ →
        dist (a₂ : M) (φ x₂) = Metric.setInfDist S₁ S₂ →
        dist (b₁ : M) (ψ x₁) = Metric.setInfDist S₁ S₂ →
        dist (b₂ : M) (ψ x₂) = Metric.setInfDist S₁ S₂ →
        a₁ ≠ a₂ → ciricQuadMax (a₁ : M) a₂ b₁ b₂ ≠ 0 ∧
          τ + F (dist (a₁ : M) a₂) ≤ F (ciricQuadMax (a₁ : M) a₂ b₁ b₂)) := by rfl

/-- Unfolding characterization of `ProximallyFWeaklyDominates`. -/
@[simp, grind =]
lemma proximallyFWeaklyDominates_iff [MetricSpace M] {S₁ S₂ : Set M} {F : ℝ → ℝ}
    {ψ φ : S₁ → S₂} :
    ProximallyFWeaklyDominates F ψ φ ↔ IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ a₁ a₂ b₁ b₂ x₁ x₂ : S₁,
        dist (a₁ : M) (φ x₁) = Metric.setInfDist S₁ S₂ →
        dist (a₂ : M) (φ x₂) = Metric.setInfDist S₁ S₂ →
        dist (b₁ : M) (ψ x₁) = Metric.setInfDist S₁ S₂ →
        dist (b₂ : M) (ψ x₂) = Metric.setInfDist S₁ S₂ →
        a₁ ≠ a₂ → ciricQuadMax (a₁ : M) a₂ b₁ b₂ ≠ 0 ∧
          τ + F (dist (a₁ : M) a₂) ≤ F (ciricQuadMax (a₁ : M) a₂ b₁ b₂) := Iff.rfl

/-- The control function $F$ in `ProximallyFWeaklyDominates` belongs to Wardowski's family
$\mathcal{F}$. -/
lemma ProximallyFWeaklyDominates.isWardowskiFunction [MetricSpace M] {S₁ S₂ : Set M} {F : ℝ → ℝ}
    {ψ φ : S₁ → S₂} (h : ProximallyFWeaklyDominates F ψ φ) : IsWardowskiFunction F := h.1

/-- If $\psi$ $F$-dominates $\phi$ proximally, then $\psi$ also $F$-weakly dominates $\phi$
proximally. -/
theorem ProximallyFDominates.proximallyFWeaklyDominates [MetricSpace M] {S₁ S₂ : Set M}
    {F : ℝ → ℝ} {ψ φ : S₁ → S₂} (h : ProximallyFDominates F ψ φ) :
    ProximallyFWeaklyDominates F ψ φ := by
  rcases h with ⟨hF, τ, hτ, hdom⟩
  refine ⟨hF, τ, hτ, fun a₁ a₂ b₁ b₂ x₁ x₂ ha₁ ha₂ hb₁ hb₂ hne ↦ ?_⟩
  obtain ⟨hb_ne, hle⟩ := hdom a₁ a₂ b₁ b₂ x₁ x₂ ha₁ ha₂ hb₁ hb₂ hne
  have hb_pos : 0 < dist (b₁ : M) b₂ := dist_pos.mpr (Subtype.coe_ne_coe.mpr hb_ne)
  have hquad_pos : 0 < ciricQuadMax (a₁ : M) a₂ b₁ b₂ :=
    ciricQuadMax_pos_of_ne (b₁ : M) b₂ (Subtype.coe_ne_coe.mpr hne)
  exact ⟨hquad_pos.ne', hle.trans
    ((hF.le_iff_le hb_pos hquad_pos).mpr (dist_right_pair_le_ciricQuadMax (a₁ : M) a₂ b₁ b₂))⟩

/-- For ambient self-maps $\phi, \psi : M \to M$ on a metric space, $\psi$ *$F$-weakly dominates*
$\phi$ if $F \in \mathcal{F}$ and there exists $\tau > 0$ such that $\phi x_1 \neq \phi x_2$
implies $M_d(\phi x_1, \phi x_2, \psi x_1, \psi x_2) \neq 0$ and
$\tau + F(d(\phi x_1, \phi x_2)) \le F(M_d(\phi x_1, \phi x_2, \psi x_1, \psi x_2))$. -/
def FWeaklyDominates [MetricSpace M] (F : ℝ → ℝ) (ψ φ : M → M) : Prop :=
  IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ x₁ x₂ : M, φ x₁ ≠ φ x₂ →
      ciricQuadMax (φ x₁) (φ x₂) (ψ x₁) (ψ x₂) ≠ 0 ∧
        τ + F (dist (φ x₁) (φ x₂)) ≤ F (ciricQuadMax (φ x₁) (φ x₂) (ψ x₁) (ψ x₂))

/-- Definitional unfolding of `FWeaklyDominates`. -/
lemma fWeaklyDominates_def [MetricSpace M] (F : ℝ → ℝ) (ψ φ : M → M) :
    FWeaklyDominates F ψ φ = (IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ x₁ x₂ : M, φ x₁ ≠ φ x₂ →
        ciricQuadMax (φ x₁) (φ x₂) (ψ x₁) (ψ x₂) ≠ 0 ∧
          τ + F (dist (φ x₁) (φ x₂)) ≤ F (ciricQuadMax (φ x₁) (φ x₂) (ψ x₁) (ψ x₂))) := by rfl

/-- Unfolding characterization of `FWeaklyDominates`. -/
@[simp, grind =]
lemma fWeaklyDominates_iff [MetricSpace M] {F : ℝ → ℝ} {ψ φ : M → M} :
    FWeaklyDominates F ψ φ ↔ IsWardowskiFunction F ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ x₁ x₂ : M, φ x₁ ≠ φ x₂ →
        ciricQuadMax (φ x₁) (φ x₂) (ψ x₁) (ψ x₂) ≠ 0 ∧
          τ + F (dist (φ x₁) (φ x₂)) ≤ F (ciricQuadMax (φ x₁) (φ x₂) (ψ x₁) (ψ x₂)) := Iff.rfl

/-- The control function $F$ in `FWeaklyDominates` belongs to Wardowski's family $\mathcal{F}$. -/
lemma FWeaklyDominates.isWardowskiFunction [MetricSpace M] {F : ℝ → ℝ} {ψ φ : M → M}
    (h : FWeaklyDominates F ψ φ) : IsWardowskiFunction F := h.1

/-- Ambient $F$-weak dominance on $M$ is equivalent to proximal $F$-weak dominance of the
corresponding maps `Set.univ → Set.univ`. -/
theorem fWeaklyDominates_iff_proximallyFWeaklyDominates [MetricSpace M] {F : ℝ → ℝ}
    {φ ψ : M → M} :
    FWeaklyDominates F ψ φ ↔
      ProximallyFWeaklyDominates F
        (fun x : (Set.univ : Set M) ↦ (⟨ψ x.1, Set.mem_univ _⟩ : (Set.univ : Set M)))
        (fun x : (Set.univ : Set M) ↦ (⟨φ x.1, Set.mem_univ _⟩ : (Set.univ : Set M))) := by
  simp only [fWeaklyDominates_iff, proximallyFWeaklyDominates_iff, Metric.setInfDist_self,
    dist_eq_zero]
  refine and_congr_right fun _ ↦ exists_congr fun τ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h a₁ a₂ b₁ b₂ x₁ x₂ ha₁ ha₂ hb₁ hb₂ hne
    have hne' : φ x₁.1 ≠ φ x₂.1 := fun heq ↦ hne (Subtype.ext (ha₁.trans (heq.trans ha₂.symm)))
    simpa [ha₁, ha₂, hb₁, hb₂] using h x₁.1 x₂.1 hne'
  · intro h x₁ x₂ hne
    exact h ⟨φ x₁, Set.mem_univ _⟩ ⟨φ x₂, Set.mem_univ _⟩ ⟨ψ x₁, Set.mem_univ _⟩
      ⟨ψ x₂, Set.mem_univ _⟩ ⟨x₁, Set.mem_univ _⟩ ⟨x₂, Set.mem_univ _⟩
      rfl rfl rfl rfl (fun heq ↦ hne (congrArg Subtype.val heq))

/-- A mapping $\phi : M \to M$ on a metric space is $F$-weakly dominated by the identity map `id`
if and only if $\phi$ is an $F$-weak contraction. -/
theorem fWeaklyDominates_id_iff_isFWeakContraction [MetricSpace M] {F : ℝ → ℝ} {φ : M → M} :
    FWeaklyDominates F id φ ↔ IsFWeakContraction F φ := by
  simp only [fWeaklyDominates_iff, isFWeakContraction_iff, isFWeakContractionWith_iff, id_eq]
  refine ⟨fun ⟨hF, τ, hτ, h⟩ ↦ ⟨τ, hF, hτ, fun x₁ x₂ hne ↦ (h x₁ x₂ hne).2⟩, ?_⟩
  rintro ⟨τ, hF, hτ, h⟩
  exact ⟨hF, τ, hτ, fun x₁ x₂ hne ↦
    ⟨(ciricQuadMax_pos_of_ne x₁ x₂ hne).ne', h x₁ x₂ hne⟩⟩

end ProximalDominanceDefinitions

section MainLemmas

open Filter
open scoped Topology

/-- Under proximal commutativity, proximal $F$-weak dominance of $\psi$ over $\phi$, and
$\phi(S_1^0) \subseteq S_2^0 \cap \psi(S_1^0)$ on a complete metric space with nonempty closed
$S_1^0$, there exists a sequence $(a_i)$ in $S_1^0$ satisfying $\phi a_i = \psi a_{i+1}$ for all
$i$, and whenever $a_i \neq a_{i+1}$ for all $i$, the sequence $(a_i)$ converges in $S_1^0$. -/
theorem exists_seq_proximal_convergent {M : Type*} [MetricSpace M] [CompleteSpace M]
    {S₁ S₂ : Set M} {F : ℝ → ℝ} {φ ψ : S₁ → S₂}
    (hS₁0_ne : (Metric.proximalSubset S₁ S₂).Nonempty)
    (hS₁0_closed : IsClosed (Metric.proximalSubset S₁ S₂))
    (hcomm : ProximallyCommuting φ ψ)
    (hdom : ProximallyFWeaklyDominates F ψ φ)
    (hφ_right :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        Metric.proximalSubset S₂ S₁)
    (hφ_ψ :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        imageOn ψ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂)) :
    ∃ a : ℕ → Metric.proximalSubset S₁ S₂,
      (∀ i : ℕ,
        φ ⟨(a i).1, Metric.proximalSubset_subset S₁ S₂ (a i).2⟩ =
          ψ ⟨(a (i + 1)).1, Metric.proximalSubset_subset S₁ S₂ (a (i + 1)).2⟩) ∧
        ((∀ i : ℕ, a i ≠ a (i + 1)) →
          ∃ aLim : Metric.proximalSubset S₁ S₂, Tendsto a atTop (𝓝 aLim)) := by
  let S₁0 : Set M := Metric.proximalSubset S₁ S₂
  have hS₁0 : S₁0 ⊆ S₁ := Metric.proximalSubset_subset S₁ S₂
  let toS₁ : S₁0 → S₁ := fun z ↦ ⟨z.1, hS₁0 z.2⟩
  let ξ : S₁0 → S₁0 := proximalPullback φ ψ S₁0 hS₁0 hφ_ψ
  obtain ⟨x₀_val, hx₀_mem⟩ := hS₁0_ne
  let x₀ : S₁0 := ⟨x₀_val, hx₀_mem⟩
  let x : ℕ → S₁0 := fun i ↦ ξ^[i] x₀
  have hx_rel : ∀ i : ℕ, φ (toS₁ (x i)) = ψ (toS₁ (x (i + 1))) := fun i ↦ by
    have hspec := proximalPullback_spec φ ψ S₁0 hS₁0 hφ_ψ (x i)
    have harg := congrArg (fun z : S₁0 ↦ ψ (toS₁ z)) (Function.iterate_succ_apply' ξ i x₀)
    exact hspec.symm.trans harg.symm
  have ha_ex : ∀ i : ℕ, ∃ y : S₁0,
      dist (y : M) (φ (toS₁ (x i))) = Metric.setInfDist S₁ S₂ := fun i ↦ by
    have hmem : (φ (toS₁ (x i)) : M) ∈ Metric.proximalSubset S₂ S₁ :=
      hφ_right (mem_imageOn_self φ S₁0 hS₁0 (x i))
    obtain ⟨hs₂, y, hy₁, hdist⟩ := Metric.mem_proximalSubset_symm_iff.mp hmem
    exact ⟨⟨y, Metric.mem_proximalSubset_iff.mpr ⟨hy₁, _, hs₂, hdist⟩⟩, hdist⟩
  choose a ha_dist using ha_ex
  have ha_step : ∀ i : ℕ, φ (toS₁ (a i)) = ψ (toS₁ (a (i + 1))) := fun i ↦ by
    have h2 : dist (toS₁ (a i) : M) (ψ (toS₁ (x (i + 1)))) = Metric.setInfDist S₁ S₂ := by
      rw [← hx_rel i]; exact ha_dist i
    exact hcomm (toS₁ (a (i + 1))) (toS₁ (a i)) (toS₁ (x (i + 1))) (ha_dist (i + 1)) h2
  refine ⟨a, ha_step, fun hne ↦ ?_⟩
  rcases hdom with ⟨hF, τ, hτ, hdom⟩
  let u : ℕ → ℝ := fun i ↦ dist (a i) (a (i + 1))
  have hu_pos : ∀ i : ℕ, 0 < u i := fun i ↦ dist_pos.mpr (hne i)
  have hstep_le : ∀ i : ℕ, τ + F (u (i + 1)) ≤ F (u i) := fun i ↦ by
    have hb₁ : dist (toS₁ (a (i + 1)) : M) (ψ (toS₁ (x (i + 2)))) = Metric.setInfDist S₁ S₂ := by
      rw [← hx_rel (i + 1)]; exact ha_dist (i + 1)
    have hb₂ : dist (toS₁ (a i) : M) (ψ (toS₁ (x (i + 1)))) = Metric.setInfDist S₁ S₂ := by
      rw [← hx_rel i]; exact ha_dist i
    have hne' : toS₁ (a (i + 2)) ≠ toS₁ (a (i + 1)) :=
      fun heq ↦ hne (i + 1) (Subtype.ext (congrArg Subtype.val heq).symm)
    obtain ⟨-, hcontr⟩ := hdom (toS₁ (a (i + 2))) (toS₁ (a (i + 1))) (toS₁ (a (i + 1)))
      (toS₁ (a i)) (toS₁ (x (i + 2))) (toS₁ (x (i + 1)))
      (ha_dist (i + 2)) (ha_dist (i + 1)) hb₁ hb₂ hne'
    have hquad_pos : 0 < ciricQuadMax (a (i + 2) : M) (a (i + 1)) (a (i + 1)) (a i) :=
      ciricQuadMax_pos_of_ne (a (i + 1) : M) (a i) (Subtype.coe_ne_coe.mpr (hne (i + 1)).symm)
    have hmax_pos : 0 < max (u (i + 1)) (u i) := lt_max_of_lt_left (hu_pos (i + 1))
    have hle_max :
        F (ciricQuadMax (a (i + 2) : M) (a (i + 1)) (a (i + 1)) (a i)) ≤
          F (max (u (i + 1)) (u i)) := by
      refine (hF.le_iff_le hquad_pos hmax_pos).mpr ?_
      simpa only [u, Subtype.dist_eq, dist_comm (a (i + 1) : M) (a i : M)] using
        ciricQuadMax_step_le (a (i + 2) : M) (a (i + 1)) (a i)
    have hcomb : τ + F (u (i + 1)) ≤ F (max (u (i + 1)) (u i)) := by
      simpa only [toS₁, u, Subtype.dist_eq, dist_comm (a (i + 2) : M) (a (i + 1) : M)] using
        hcontr.trans hle_max
    have hlt_prev : u (i + 1) < u i := by
      by_contra hnot
      rw [max_eq_left (not_lt.mp hnot)] at hcomb
      linarith
    rwa [max_eq_right hlt_prev.le] at hcomb
  have hcauchy : CauchySeq a :=
    cauchySeq_of_summable_dist (IsWardowskiFunction.summable_of_add_le hF hτ hu_pos hstep_le)
  have : CompleteSpace S₁0 := hS₁0_closed.completeSpace_coe
  exact cauchySeq_tendsto_of_complete hcauchy

/-- If $\phi, \psi : S_1 \to S_2$ are proximally commuting, $\psi$ $F$-weakly dominates $\phi$
proximally, $\phi(S_1^0) \subseteq S_2^0$, and $\phi$ and $\psi$ admit a coincidence point in
$S_1^0$, then $\phi$ and $\psi$ have a unique common best proximity point in $S_1$. -/
theorem existsUnique_commonBestProximityPt_of_coincidence {M : Type*} [MetricSpace M]
    {S₁ S₂ : Set M} {F : ℝ → ℝ} {φ ψ : S₁ → S₂}
    (hcomm : ProximallyCommuting φ ψ)
    (hdom : ProximallyFWeaklyDominates F ψ φ)
    (hφ_right :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        Metric.proximalSubset S₂ S₁)
    (hcoinc : ∃ x : Metric.proximalSubset S₁ S₂,
      φ ⟨x.1, Metric.proximalSubset_subset S₁ S₂ x.2⟩ =
        ψ ⟨x.1, Metric.proximalSubset_subset S₁ S₂ x.2⟩) :
    ∃! xStar : S₁, IsCommonBestProximityPt φ ψ xStar := by
  let S₁0 : Set M := Metric.proximalSubset S₁ S₂
  have hS₁0 : S₁0 ⊆ S₁ := Metric.proximalSubset_subset S₁ S₂
  obtain ⟨x, hx_coinc⟩ := hcoinc
  have hx_mem : (φ ⟨x.1, hS₁0 x.2⟩ : M) ∈ Metric.proximalSubset S₂ S₁ :=
    hφ_right (mem_imageOn_self φ S₁0 hS₁0 x)
  obtain ⟨hs₂_a, a_val, ha_mem, ha_dist⟩ := Metric.mem_proximalSubset_symm_iff.mp hx_mem
  let a : S₁ := ⟨a_val, ha_mem⟩
  have ha_φ : dist (a : M) (φ ⟨x.1, hS₁0 x.2⟩) = Metric.setInfDist S₁ S₂ := ha_dist
  have ha_ψ : dist (a : M) (ψ ⟨x.1, hS₁0 x.2⟩) = Metric.setInfDist S₁ S₂ := by
    rw [← hx_coinc]; exact ha_φ
  have ha_coinc : φ a = ψ a := hcomm a a ⟨x.1, hS₁0 x.2⟩ ha_φ ha_ψ
  have ha_S₁0 : a_val ∈ S₁0 :=
    Metric.mem_proximalSubset_iff.mpr ⟨ha_mem, (φ ⟨x.1, hS₁0 x.2⟩ : M), hs₂_a, ha_φ⟩
  have ha_img : (φ a : M) ∈ Metric.proximalSubset S₂ S₁ :=
    hφ_right (mem_imageOn_self φ S₁0 hS₁0 ⟨a_val, ha_S₁0⟩)
  obtain ⟨-, b_val, hb_mem, hb_dist⟩ := Metric.mem_proximalSubset_symm_iff.mp ha_img
  let b : S₁ := ⟨b_val, hb_mem⟩
  have hb_φ : dist (b : M) (φ a) = Metric.setInfDist S₁ S₂ := hb_dist
  have hb_ψ : dist (b : M) (ψ a) = Metric.setInfDist S₁ S₂ := by
    rw [← ha_coinc]; exact hb_φ
  rcases hdom with ⟨-, τ, hτ, hdom⟩
  have hab : a = b := by
    by_contra hne
    obtain ⟨-, hcontr⟩ := hdom a b a b ⟨x.1, hS₁0 x.2⟩ a ha_φ hb_φ ha_ψ hb_ψ hne
    rw [ciricQuadMax_self_pairs] at hcontr
    linarith
  have ha_best : IsCommonBestProximityPt φ ψ a := by
    rw [← hab] at hb_φ hb_ψ
    exact isCommonBestProximityPt_dist_iff.mpr ⟨hb_φ, hb_ψ⟩
  refine ⟨a, ha_best, fun y hy ↦ ?_⟩
  by_contra hne
  obtain ⟨hy_φ, hy_ψ⟩ := isCommonBestProximityPt_dist_iff.mp hy
  obtain ⟨ha_φ', ha_ψ'⟩ := isCommonBestProximityPt_dist_iff.mp ha_best
  obtain ⟨-, hcontr⟩ := hdom y a y a y a hy_φ ha_φ' hy_ψ ha_ψ' hne
  rw [ciricQuadMax_self_pairs] at hcontr
  linarith

end MainLemmas

section MainTheorems

open Filter
open scoped Topology

/-- Common best proximity point theorem when $\phi_{|S_1^0}$ is continuous and $\psi_{|S_1^0}$
has sequentially closed graph. -/
theorem existsUnique_commonBestProximityPt_of_continuous_of_closed {M : Type*} [MetricSpace M]
    [CompleteSpace M] {S₁ S₂ : Set M} {F : ℝ → ℝ} {φ ψ : S₁ → S₂}
    (hS₁0_ne : (Metric.proximalSubset S₁ S₂).Nonempty)
    (hS₁0_closed : IsClosed (Metric.proximalSubset S₁ S₂))
    (hcomm : ProximallyCommuting φ ψ)
    (hdom : ProximallyFWeaklyDominates F ψ φ)
    (hφ_cont :
      Continuous
        (restrictToImage φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂)))
    (hψ_closed :
      HasSeqClosedGraph
        (restrictToImage ψ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂)))
    (hφ_right :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        Metric.proximalSubset S₂ S₁)
    (hφ_ψ :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        imageOn ψ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂)) :
    ∃! xStar : S₁, IsCommonBestProximityPt φ ψ xStar := by
  let S₁0 : Set M := Metric.proximalSubset S₁ S₂
  have hS₁0 : S₁0 ⊆ S₁ := Metric.proximalSubset_subset S₁ S₂
  obtain ⟨a, ha_step, ha_lim⟩ :=
    exists_seq_proximal_convergent hS₁0_ne hS₁0_closed hcomm hdom hφ_right hφ_ψ
  refine existsUnique_commonBestProximityPt_of_coincidence hcomm hdom hφ_right ?_
  by_cases hhit : ∃ i : ℕ, a i = a (i + 1)
  · obtain ⟨i, hi⟩ := hhit
    exact ⟨a i, (ha_step i).trans (congrArg (fun z : S₁0 ↦ ψ ⟨z.1, hS₁0 z.2⟩) hi.symm)⟩
  · push Not at hhit
    obtain ⟨aLim, ha_tend⟩ := ha_lim hhit
    have hφ_tend : Tendsto (fun i ↦ φ ⟨(a i).1, hS₁0 (a i).2⟩) atTop
        (𝓝 (φ ⟨aLim.1, hS₁0 aLim.2⟩)) := by
      have hres := (hφ_cont.tendsto aLim).comp ha_tend
      have hcoe := (continuous_subtype_val.tendsto (restrictToImage φ S₁0 hS₁0 aLim)).comp hres
      simpa only [Function.comp_def, restrictToImage_apply] using hcoe
    have hmem_range : φ ⟨aLim.1, hS₁0 aLim.2⟩ ∈ Set.range (fun x : S₁0 ↦ ψ ⟨x.1, hS₁0 x.2⟩) := by
      obtain ⟨y, hy⟩ := (mem_imageOn_iff ψ S₁0 hS₁0 _).mp
        (hφ_ψ (mem_imageOn_self φ S₁0 hS₁0 aLim))
      exact ⟨y, Subtype.ext hy⟩
    let b : Set.range (fun x : S₁0 ↦ ψ ⟨x.1, hS₁0 x.2⟩) := ⟨φ ⟨aLim.1, hS₁0 aLim.2⟩, hmem_range⟩
    have hψ_tend : Tendsto (fun i ↦ restrictToImage ψ S₁0 hS₁0 (a (i + 1))) atTop (𝓝 b) := by
      rw [tendsto_subtype_rng]
      exact hφ_tend.congr fun i ↦ by simp only [restrictToImage_apply, ha_step i]
    have ha_shift : Tendsto (fun i ↦ a (i + 1)) atTop (𝓝 aLim) :=
      (tendsto_add_atTop_iff_nat 1).mpr ha_tend
    have hclosed_eq := hasSeqClosedGraph_iff.mp hψ_closed (fun i ↦ a (i + 1)) aLim b ha_shift
      hψ_tend
    exact ⟨aLim, (congrArg Subtype.val hclosed_eq).symm⟩

/-- Common best proximity point theorem when $\psi_{|S_1^0}$ is injective and the pullback
$\xi = (\psi_{|S_1^0})^{-1} \circ \phi_{|S_1^0}$ has sequentially closed graph. -/
theorem existsUnique_commonBestProximityPt_of_injective_of_closed {M : Type*} [MetricSpace M]
    [CompleteSpace M] {S₁ S₂ : Set M} {F : ℝ → ℝ} {φ ψ : S₁ → S₂}
    (hS₁0_ne : (Metric.proximalSubset S₁ S₂).Nonempty)
    (hS₁0_closed : IsClosed (Metric.proximalSubset S₁ S₂))
    (hcomm : ProximallyCommuting φ ψ)
    (hdom : ProximallyFWeaklyDominates F ψ φ)
    (hψ_inj :
      Function.Injective
        (restrictToImage ψ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂)))
    (hφ_right :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        Metric.proximalSubset S₂ S₁)
    (hφ_ψ :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        imageOn ψ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂))
    (hξ_closed :
      HasSeqClosedGraph
        (proximalPullback φ ψ (Metric.proximalSubset S₁ S₂)
          (Metric.proximalSubset_subset S₁ S₂) hφ_ψ)) :
    ∃! xStar : S₁, IsCommonBestProximityPt φ ψ xStar := by
  let S₁0 : Set M := Metric.proximalSubset S₁ S₂
  have hS₁0 : S₁0 ⊆ S₁ := Metric.proximalSubset_subset S₁ S₂
  obtain ⟨a, ha_step, ha_lim⟩ :=
    exists_seq_proximal_convergent hS₁0_ne hS₁0_closed hcomm hdom hφ_right hφ_ψ
  refine existsUnique_commonBestProximityPt_of_coincidence hcomm hdom hφ_right ?_
  have hξ_step : ∀ i : ℕ, proximalPullback φ ψ S₁0 hS₁0 hφ_ψ (a i) = a (i + 1) :=
    fun i ↦ proximalPullback_eq_of_eq hφ_ψ hψ_inj (ha_step i)
  by_cases hhit : ∃ i : ℕ, a i = a (i + 1)
  · obtain ⟨i, hi⟩ := hhit
    exact ⟨a i, (ha_step i).trans (congrArg (fun z : S₁0 ↦ ψ ⟨z.1, hS₁0 z.2⟩) hi.symm)⟩
  · push Not at hhit
    obtain ⟨aLim, ha_tend⟩ := ha_lim hhit
    have hξ_tend : Tendsto (fun i ↦ proximalPullback φ ψ S₁0 hS₁0 hφ_ψ (a i)) atTop (𝓝 aLim) :=
      ((tendsto_add_atTop_iff_nat 1).mpr ha_tend).congr fun i ↦ (hξ_step i).symm
    have hfix : proximalPullback φ ψ S₁0 hS₁0 hφ_ψ aLim = aLim :=
      hasSeqClosedGraph_iff.mp hξ_closed a aLim aLim ha_tend hξ_tend
    exact ⟨aLim, (proximalPullback_spec φ ψ S₁0 hS₁0 hφ_ψ aLim).symm.trans
      (congrArg (fun z : S₁0 ↦ ψ ⟨z.1, hS₁0 z.2⟩) hfix)⟩

/-- Common fixed point theorem for commuting self-maps on a nonempty complete metric space when
$\psi$ $F$-weakly dominates $\phi$, $\phi$ is continuous, $\psi$ has sequentially closed graph,
and $\phi(M) \subseteq \psi(M)$. -/
theorem existsUnique_commonFixedPt_of_continuous_of_closed {M : Type*} [MetricSpace M]
    [CompleteSpace M] [Nonempty M] {F : ℝ → ℝ} {φ ψ : M → M}
    (hcomm : Function.Commute φ ψ)
    (hdom : FWeaklyDominates F ψ φ)
    (hφ_cont : Continuous φ)
    (hψ_closed : HasSeqClosedGraph ψ)
    (hrange : Set.range φ ⊆ Set.range ψ) :
    ∃! xStar : M, Function.IsFixedPt φ xStar ∧ Function.IsFixedPt ψ xStar := by
  let S : Set M := Set.univ
  let S0 : Set M := Metric.proximalSubset S S
  have hS0 : S0 ⊆ S := Metric.proximalSubset_subset S S
  have hS0_eq : S0 = Set.univ := Metric.proximalSubset_self Set.univ
  let φ' : S → S := fun x ↦ ⟨φ x.1, Set.mem_univ _⟩
  let ψ' : S → S := fun x ↦ ⟨ψ x.1, Set.mem_univ _⟩
  have hS_ne : S0.Nonempty := by rw [hS0_eq]; exact Set.univ_nonempty
  have hS_closed : IsClosed S0 := by rw [hS0_eq]; exact isClosed_univ
  have hcomm' : ProximallyCommuting φ' ψ' := proximallyCommuting_univ_iff.mpr hcomm
  have hdom' : ProximallyFWeaklyDominates F ψ' φ' :=
    fWeaklyDominates_iff_proximallyFWeaklyDominates.mp hdom
  have hφ'_cont : Continuous φ' := (hφ_cont.comp continuous_subtype_val).subtype_mk _
  have hψ'_closed : HasSeqClosedGraph ψ' := hasSeqClosedGraph_iff.mpr fun x a b hx hb ↦
    Subtype.ext (hasSeqClosedGraph_iff.mp hψ_closed (fun i ↦ (x i : M)) a.1 b.1
      ((continuous_subtype_val.tendsto a).comp hx) ((continuous_subtype_val.tendsto b).comp hb))
  have hφ'_right : imageOn φ' S0 hS0 ⊆ S0 := fun y _ ↦ by rw [hS0_eq]; exact Set.mem_univ y
  have hφ'_ψ' : imageOn φ' S0 hS0 ⊆ imageOn ψ' S0 hS0 := fun y hy ↦ by
    obtain ⟨x, hx⟩ := (mem_imageOn_iff φ' S0 hS0 y).mp hy
    obtain ⟨z, hz⟩ := hrange ⟨x.1, hx⟩
    have hz_mem : z ∈ S0 := by rw [hS0_eq]; exact Set.mem_univ z
    exact (mem_imageOn_iff ψ' S0 hS0 y).mpr ⟨⟨z, hz_mem⟩, hz⟩
  obtain ⟨xStar', hxStar', huniq⟩ :=
    existsUnique_commonBestProximityPt_of_continuous_of_closed hS_ne hS_closed hcomm' hdom'
      (continuous_restrictToImage hφ'_cont S0 hS0)
      (hasSeqClosedGraph_restrictToImage hψ'_closed S0 hS0) hφ'_right hφ'_ψ'
  rw [isCommonBestProximityPt_self_iff] at hxStar'
  refine ⟨xStar'.1, ⟨congrArg Subtype.val hxStar'.1, congrArg Subtype.val hxStar'.2⟩,
    fun y hy ↦ ?_⟩
  exact congrArg Subtype.val (huniq ⟨y, Set.mem_univ y⟩
    (isCommonBestProximityPt_self_iff.mpr ⟨Subtype.ext hy.1, Subtype.ext hy.2⟩))

/-- Common best proximity point corollary when $\phi$ and $\psi$ are continuous and $\psi$
$F$-dominates $\phi$ proximally. -/
theorem existsUnique_commonBestProximityPt_of_proximallyFDominates {M : Type*} [MetricSpace M]
    [CompleteSpace M] {S₁ S₂ : Set M} {F : ℝ → ℝ} {φ ψ : S₁ → S₂}
    (hS₁0_ne : (Metric.proximalSubset S₁ S₂).Nonempty)
    (hS₁0_closed : IsClosed (Metric.proximalSubset S₁ S₂))
    (hcomm : ProximallyCommuting φ ψ)
    (hdom : ProximallyFDominates F ψ φ)
    (hφ_cont : Continuous φ)
    (hψ_cont : Continuous ψ)
    (hφ_right :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        Metric.proximalSubset S₂ S₁)
    (hφ_ψ :
      imageOn φ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂) ⊆
        imageOn ψ (Metric.proximalSubset S₁ S₂) (Metric.proximalSubset_subset S₁ S₂)) :
    ∃! xStar : S₁, IsCommonBestProximityPt φ ψ xStar :=
  existsUnique_commonBestProximityPt_of_continuous_of_closed hS₁0_ne hS₁0_closed hcomm
    hdom.proximallyFWeaklyDominates
    (continuous_restrictToImage hφ_cont (Metric.proximalSubset S₁ S₂)
      (Metric.proximalSubset_subset S₁ S₂))
    (Continuous.hasSeqClosedGraph
      (continuous_restrictToImage hψ_cont (Metric.proximalSubset S₁ S₂)
        (Metric.proximalSubset_subset S₁ S₂)))
    hφ_right hφ_ψ

end MainTheorems

end Papers.arxiv_2204_07831
