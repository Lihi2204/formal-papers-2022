module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Dynamics.OmegaLimit

/-!
# Core Definitions for Interval Piecewise Affine Contractions (`arXiv:2211.14140v1`)

This module defines the dynamical objects, symbolic itinerary sets, and parameter perturbations
studied in José Pedro Gaivão, *Hausdorff dimension of the exceptional set of interval piecewise
affine contractions* (`arXiv:2211.14140v1`), strictly inside `namespace Papers.arxiv_2211_14140`:
1. **Periodic orbits, $\omega$-limit sets, and asymptotic periodicity**: `IsPeriodicOrbit`,
   `omegaLimitPt`, and `IsAsymptoticallyPeriodic`.
2. **Injective IFSs and piecewise contractions on $\mathbb{R}$**: `IsInjectiveIFS`, `omegaSimplex`,
   `shiftBreakpoints`, `piecewiseContraction`, `lipConst`, `ifsLambda`, `branchFixedPt`,
   `ifsMaxFixedNorm`, `ifsRadius`, `attractingInterval`, and `wordMap`.
3. **Singular sets, regular points, preimage traces, and symbolic coding sets**: `singularSet`,
   `HasSingularConnection`, `openPiece`, `IsRegularPt`, `preimageLevel`, `preimageUnion`,
   `preimageInCompact`, `IsItinerary`, `itinerarySet`, `thickenedItinerarySet`, and
   `omegaCodingSet`.
4. **Piecewise $\lambda$-affine maps and rotational perturbations on $[0, 1)$**:
   `IsPiecewiseLambdaAffine`, `intervalRot`, `rotPerturb`, and `exceptionalSet`.

## Main declarations

- `Papers.arxiv_2211_14140.IsPeriodicOrbit`
- `Papers.arxiv_2211_14140.omegaLimitPt`
- `Papers.arxiv_2211_14140.IsAsymptoticallyPeriodic`
- `Papers.arxiv_2211_14140.IsInjectiveIFS`
- `Papers.arxiv_2211_14140.omegaSimplex`
- `Papers.arxiv_2211_14140.shiftBreakpoints`
- `Papers.arxiv_2211_14140.piecewiseContraction`
- `Papers.arxiv_2211_14140.ifsLambda`, `Papers.arxiv_2211_14140.ifsRadius`,
  `Papers.arxiv_2211_14140.attractingInterval`, `Papers.arxiv_2211_14140.wordMap`
- `Papers.arxiv_2211_14140.HasSingularConnection`, `Papers.arxiv_2211_14140.preimageInCompact`,
  `Papers.arxiv_2211_14140.thickenedItinerarySet`, `Papers.arxiv_2211_14140.omegaCodingSet`
- `Papers.arxiv_2211_14140.IsPiecewiseLambdaAffine`, `Papers.arxiv_2211_14140.intervalRot`,
  `Papers.arxiv_2211_14140.rotPerturb`, `Papers.arxiv_2211_14140.exceptionalSet`

## Source correspondence

- Section 1 (`thmA`, `def of f`, `thmB`): `IsPeriodicOrbit`, `omegaLimitPt`,
  `IsAsymptoticallyPeriodic`, `IsInjectiveIFS`, `omegaSimplex`, `shiftBreakpoints`,
  `piecewiseContraction`, `IsPiecewiseLambdaAffine`, `intervalRot`, `rotPerturb`, `exceptionalSet`
- Section 2 (`prelim`): `lipConst`, `ifsLambda`, `branchFixedPt`, `ifsMaxFixedNorm`, `ifsRadius`,
  `attractingInterval`, `wordMap`, `singularSet`, `HasSingularConnection`, `openPiece`,
  `IsRegularPt`, `preimageLevel`, `preimageUnion`, `preimageInCompact`, `IsItinerary`,
  `itinerarySet`, `thickenedItinerarySet`, `omegaCodingSet`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter
open scoped NNReal Topology

/-! ### 1. Periodic Orbits, $\omega$-Limit Sets, and Asymptotic Periodicity -/

section AsymptoticPeriodicityDefs

variable {X : Type*}

/-- A subset $O \subseteq X$ is a periodic orbit of $f : X \to X$ if $O$ is the forward orbit
$\{f^n(x) : n \in \mathbb{N}\}$ of some periodic point $x \in \mathrm{periodicPts}(f)$. -/
def IsPeriodicOrbit (f : X → X) (O : Set X) : Prop :=
  ∃ x ∈ Function.periodicPts f, O = Set.range fun n : ℕ ↦ f^[n] x

lemma isPeriodicOrbit_def (f : X → X) (O : Set X) :
    IsPeriodicOrbit f O =
      (∃ x ∈ Function.periodicPts f, O = Set.range fun n : ℕ ↦ f^[n] x) := by rfl

@[simp, grind =]
lemma isPeriodicOrbit_iff {f : X → X} {O : Set X} :
    IsPeriodicOrbit f O ↔ ∃ x ∈ Function.periodicPts f, O = Set.range fun n : ℕ ↦ f^[n] x := by rfl

/-- The $\omega$-limit set $\omega(f, x)$ of a point $x \in X$ under iteration of $f : X \to X$,
defined as the topological $\omega$-limit of $\{x\}$ along `Filter.atTop`. -/
def omegaLimitPt [TopologicalSpace X] (f : X → X) (x : X) : Set X :=
  omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}

lemma omegaLimitPt_def [TopologicalSpace X] (f : X → X) (x : X) :
    omegaLimitPt f x = omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} := by rfl

/-- A self-map $f : X \to X$ on a topological space is asymptotically periodic if $f$ has at most
finitely many periodic orbits and the $\omega$-limit set $\omega(f, x)$ of every $x \in X$ is a
periodic orbit of $f$. -/
def IsAsymptoticallyPeriodic [TopologicalSpace X] (f : X → X) : Prop :=
  {O : Set X | IsPeriodicOrbit f O}.Finite ∧ ∀ x : X, IsPeriodicOrbit f (omegaLimitPt f x)

lemma isAsymptoticallyPeriodic_def [TopologicalSpace X] (f : X → X) :
    IsAsymptoticallyPeriodic f =
      ({O : Set X | IsPeriodicOrbit f O}.Finite ∧
        ∀ x : X, IsPeriodicOrbit f (omegaLimitPt f x)) := by
  rfl

@[simp, grind =]
lemma isAsymptoticallyPeriodic_iff [TopologicalSpace X] {f : X → X} :
    IsAsymptoticallyPeriodic f ↔
      {O : Set X | IsPeriodicOrbit f O}.Finite ∧
        ∀ x : X, IsPeriodicOrbit f (omegaLimitPt f x) := by rfl

end AsymptoticPeriodicityDefs

/-! ### 2. Injective IFSs, $\Omega_k$, Piecewise Contractions, and Contraction Parameters -/

section IFSDefs

/-- A finite family $\Phi : \mathrm{Fin}\,k \to \mathbb{R} \to \mathbb{R}$ is an injective IFS if
it is a hyperbolic IFS and each branch $\Phi_i$ is injective. -/
def IsInjectiveIFS {k : ℕ} (Φ : Fin k → ℝ → ℝ) : Prop :=
  Dynamics.IsHyperbolicIFS Φ ∧ ∀ i : Fin k, Function.Injective (Φ i)

lemma isInjectiveIFS_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) :
    IsInjectiveIFS Φ =
      (Dynamics.IsHyperbolicIFS Φ ∧ ∀ i : Fin k, Function.Injective (Φ i)) := by rfl

@[simp, grind =]
lemma isInjectiveIFS_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} :
    IsInjectiveIFS Φ ↔ Dynamics.IsHyperbolicIFS Φ ∧ ∀ i : Fin k, Function.Injective (Φ i) := by rfl

/-- The open chamber $\Omega_k = \{(a_1, \dots, a_{k-1}) \in \mathbb{R}^{k-1} : a_1 < \dots <
a_{k-1}\}$ of strictly increasing breakpoint tuples. -/
def omegaSimplex (k : ℕ) : Set (Fin (k - 1) → ℝ) := {a | StrictMono a}

lemma omegaSimplex_def (k : ℕ) : omegaSimplex k = {a : Fin (k - 1) → ℝ | StrictMono a} := by rfl

@[simp, grind =]
lemma mem_omegaSimplex_iff {k : ℕ} {a : Fin (k - 1) → ℝ} :
    a ∈ omegaSimplex k ↔ StrictMono a := by rfl

/-- Uniform translation $a + \delta = (a_1 + \delta, \dots, a_{k-1} + \delta)$ of a breakpoint
tuple by $\delta \in \mathbb{R}$. -/
def shiftBreakpoints {k : ℕ} (a : Fin (k - 1) → ℝ) (δ : ℝ) : Fin (k - 1) → ℝ := fun i ↦ a i + δ

lemma shiftBreakpoints_def {k : ℕ} (a : Fin (k - 1) → ℝ) (δ : ℝ) :
    shiftBreakpoints a δ = fun i ↦ a i + δ := by rfl

@[simp, grind =]
lemma shiftBreakpoints_apply {k : ℕ} (a : Fin (k - 1) → ℝ) (δ : ℝ) (i : Fin (k - 1)) :
    shiftBreakpoints a δ i = a i + δ := by rfl

/-- The piecewise contraction $f_{\Phi, a} : \mathbb{R} \to \mathbb{R}$ determined by a $k$-branch
family $\Phi$ and breakpoints $a : \mathrm{Fin}\,(k - 1) \to \mathbb{R}$, evaluating branch
$\Phi_m(x)$ where $m = \#\{j : a_j \le x\}$ when $k > 0$ (and $0$ when $k = 0$). -/
noncomputable def piecewiseContraction {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ)
    (x : ℝ) : ℝ :=
  if hk : 0 < k then
    Φ ⟨(Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x).card,
      (Finset.card_le_univ _).trans_lt (by simp; omega)⟩ x
  else 0

lemma piecewiseContraction_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (x : ℝ) :
    piecewiseContraction Φ a x =
      if hk : 0 < k then
        Φ ⟨(Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x).card,
          (Finset.card_le_univ _).trans_lt (by simp; omega)⟩ x
      else 0 := by rfl

/-- The optimal real Lipschitz constant $\mathrm{Lip}(\varphi) := \inf\{L \ge 0 : \varphi\text{ is
}L\text{-Lipschitz}\}$ of a self-map $\varphi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def lipConst (φ : ℝ → ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ LipschitzWith (Real.toNNReal L) φ}

lemma lipConst_def (φ : ℝ → ℝ) :
    lipConst φ = sInf {L : ℝ | 0 ≤ L ∧ LipschitzWith (Real.toNNReal L) φ} := by rfl

/-- Maximum Lipschitz constant $\lambda_\Phi := \max_i \mathrm{Lip}(\Phi_i)$ across the branches of
$\Phi$ (with value $0$ when $k = 0$). -/
noncomputable def ifsLambda {k : ℕ} (Φ : Fin k → ℝ → ℝ) : ℝ :=
  if hk : 0 < k then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ lipConst (Φ i)
  else 0

lemma ifsLambda_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) :
    ifsLambda Φ =
      if hk : 0 < k then
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ lipConst (Φ i)
      else 0 := by rfl

/-- The unique Banach fixed point $z_\varphi \in \mathbb{R}$ of a contracting self-map
$\varphi : \mathbb{R} \to \mathbb{R}$ (defaulting to $0$ if $\varphi$ is not contracting). -/
noncomputable def branchFixedPt (φ : ℝ → ℝ) : ℝ :=
  @dite ℝ (∃ K : ℝ≥0, ContractingWith K φ) (Classical.propDecidable _)
    (fun h ↦ h.choose_spec.fixedPoint φ) (fun _ ↦ 0)

lemma branchFixedPt_def (φ : ℝ → ℝ) :
    branchFixedPt φ =
      @dite ℝ (∃ K : ℝ≥0, ContractingWith K φ) (Classical.propDecidable _)
        (fun h ↦ h.choose_spec.fixedPoint φ) (fun _ ↦ 0) := by rfl

/-- Maximum absolute value $\max_i |z_i|$ of the branch fixed points of $\Phi$ (with value $0$ when
$k = 0$). -/
noncomputable def ifsMaxFixedNorm {k : ℕ} (Φ : Fin k → ℝ → ℝ) : ℝ :=
  if hk : 0 < k then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ |branchFixedPt (Φ i)|
  else 0

lemma ifsMaxFixedNorm_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) :
    ifsMaxFixedNorm Φ =
      if hk : 0 < k then
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ |branchFixedPt (Φ i)|
      else 0 := by rfl

/-- The attracting radius $r_\Phi := \frac{1 + \lambda_\Phi}{1 - \lambda_\Phi} \max_i |z_i|$ of an
IFS $\Phi$. -/
noncomputable def ifsRadius {k : ℕ} (Φ : Fin k → ℝ → ℝ) : ℝ :=
  (1 + ifsLambda Φ) / (1 - ifsLambda Φ) * ifsMaxFixedNorm Φ

lemma ifsRadius_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) :
    ifsRadius Φ = (1 + ifsLambda Φ) / (1 - ifsLambda Φ) * ifsMaxFixedNorm Φ := by rfl

/-- The compact attracting interval $K_\Phi := [-2 r_\Phi, 2 r_\Phi]$ associated with an IFS
$\Phi$. -/
noncomputable def attractingInterval {k : ℕ} (Φ : Fin k → ℝ → ℝ) : Set ℝ :=
  Set.Icc (-2 * ifsRadius Φ) (2 * ifsRadius Φ)

lemma attractingInterval_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) :
    attractingInterval Φ = Set.Icc (-2 * ifsRadius Φ) (2 * ifsRadius Φ) := by rfl

/-- Iterated composition $\phi_\omega := \Phi_{\omega_{n-1}} \circ \dots \circ \Phi_{\omega_0}$
associated with a word $\omega : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$, applying $\omega(0)$ first
and $\omega(n - 1)$ last. -/
def wordMap {k : ℕ} (Φ : Fin k → ℝ → ℝ) : ∀ {n : ℕ}, (Fin n → Fin k) → ℝ → ℝ
  | 0, _, x => x
  | n + 1, ω, x => Φ (ω (Fin.last n)) (wordMap Φ (ω ∘ Fin.castSucc) x)

/-- Evaluation of `wordMap` on the empty word of length $0$. -/
@[simp]
theorem wordMap_zero {k : ℕ} (Φ : Fin k → ℝ → ℝ) (ω : Fin 0 → Fin k) (x : ℝ) :
    wordMap Φ ω x = x := by rfl

/-- Recursive unfolding of `wordMap` peeling off the last symbol $\omega(n)$ of a word of length
$n + 1$. -/
theorem wordMap_succ_last {k n : ℕ} (Φ : Fin k → ℝ → ℝ) (ω : Fin (n + 1) → Fin k) (x : ℝ) :
    wordMap Φ ω x = Φ (ω (Fin.last n)) (wordMap Φ (ω ∘ Fin.castSucc) x) := by rfl

lemma wordMap_def {k n : ℕ} (Φ : Fin k → ℝ → ℝ) (ω : Fin n → Fin k) (x : ℝ) :
    wordMap Φ ω x = Fin.foldl n (fun y j ↦ Φ (ω j) y) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordMap_succ_last, Fin.foldl_succ_last, ih]; rfl

end IFSDefs

/-! ### 3. Singular Sets, Regular Points, Preimage Traces, and Symbolic Coding Sets -/

section SymbolicDefs

/-- The singular set $S_a := \{a_1, \dots, a_{k-1}\}$ of breakpoint values. -/
def singularSet {k : ℕ} (a : Fin (k - 1) → ℝ) : Set ℝ := Set.range a

lemma singularSet_def {k : ℕ} (a : Fin (k - 1) → ℝ) : singularSet a = Set.range a := by rfl

@[simp, grind =]
lemma mem_singularSet_iff {k : ℕ} {a : Fin (k - 1) → ℝ} {x : ℝ} :
    x ∈ singularSet a ↔ ∃ i : Fin (k - 1), a i = x := by rfl

/-- A pair $(\Phi, a)$ has a singular connection if there exist $n \ge 1$ and a word
$\omega : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$ such that $\phi_\omega(S_a) \cap S_a \neq
\emptyset$. -/
def HasSingularConnection {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) : Prop :=
  ∃ (n : ℕ) (_ : 1 ≤ n) (ω : Fin n → Fin k), (wordMap Φ ω '' singularSet a ∩ singularSet a).Nonempty

lemma hasSingularConnection_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) :
    HasSingularConnection Φ a =
      ∃ (n : ℕ) (_ : 1 ≤ n) (ω : Fin n → Fin k),
        (wordMap Φ ω '' singularSet a ∩ singularSet a).Nonempty := by rfl

@[simp, grind =]
lemma hasSingularConnection_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} :
    HasSingularConnection Φ a ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (ω : Fin n → Fin k),
        (wordMap Φ ω '' singularSet a ∩ singularSet a).Nonempty := by rfl

/-- The $i$-th open continuity interval $X_i$ of $\mathbb{R} \setminus S_a$ for $k \ge 2$:
$X_0 = (-\infty, a_1)$, $X_i = (a_i, a_{i+1})$ for $1 \le i < k - 1$, and
$X_{k-1} = (a_{k-1}, +\infty)$ (and $\mathbb{R}$ when $k < 2$). -/
def openPiece {k : ℕ} (a : Fin (k - 1) → ℝ) (i : Fin k) : Set ℝ :=
  if hk : 2 ≤ k then
    if i.1 = 0 then Set.Iio (a ⟨0, by omega⟩)
    else if hk1 : i.1 < k - 1 then Set.Ioo (a ⟨i.1 - 1, by omega⟩) (a ⟨i.1, hk1⟩)
    else Set.Ioi (a ⟨k - 2, by omega⟩)
  else Set.univ

lemma openPiece_def {k : ℕ} (a : Fin (k - 1) → ℝ) (i : Fin k) :
    openPiece a i =
      if hk : 2 ≤ k then
        if i.1 = 0 then Set.Iio (a ⟨0, by omega⟩)
        else if hk1 : i.1 < k - 1 then Set.Ioo (a ⟨i.1 - 1, by omega⟩) (a ⟨i.1, hk1⟩)
        else Set.Ioi (a ⟨k - 2, by omega⟩)
      else Set.univ := by rfl

/-- A point $x \in \mathbb{R}$ is an $n$-regular point of $(\Phi, a)$ if $x \in K_\Phi$ and
$f_{\Phi, a}^j(x) \notin S_a$ for every $0 \le j < n$. -/
def IsRegularPt {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) (x : ℝ) : Prop :=
  x ∈ attractingInterval Φ ∧ ∀ j < n, (piecewiseContraction Φ a)^[j] x ∉ singularSet a

lemma isRegularPt_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) (x : ℝ) :
    IsRegularPt Φ a n x =
      (x ∈ attractingInterval Φ ∧ ∀ j < n, (piecewiseContraction Φ a)^[j] x ∉ singularSet a) := by
        rfl

@[simp, grind =]
lemma isRegularPt_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {n : ℕ} {x : ℝ} :
    IsRegularPt Φ a n x ↔
      x ∈ attractingInterval Φ ∧ ∀ j < n, (piecewiseContraction Φ a)^[j] x ∉ singularSet a := by rfl

/-- Iterated preimage level $D_a^{(n)}$ of the singular set $S_a$ under $f_{\Phi, a}$, defined
recursively by $D_a^{(0)} = S_a$ and $D_a^{(n+1)} = f_{\Phi, a}^{-1}(D_a^{(n)})$. -/
noncomputable def preimageLevel {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) : ℕ → Set ℝ
  | 0 => singularSet a
  | n + 1 => piecewiseContraction Φ a ⁻¹' preimageLevel Φ a n

/-- Base level $D_a^{(0)} = S_a$. -/
@[simp, grind =]
theorem preimageLevel_zero {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) :
    preimageLevel Φ a 0 = singularSet a := by rfl

/-- Recursive step $D_a^{(n+1)} = f_{\Phi, a}^{-1}(D_a^{(n)})$. -/
@[simp, grind =]
theorem preimageLevel_succ {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    preimageLevel Φ a (n + 1) = piecewiseContraction Φ a ⁻¹' preimageLevel Φ a n := by rfl

lemma preimageLevel_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    preimageLevel Φ a n = (piecewiseContraction Φ a)^[n] ⁻¹' singularSet a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [preimageLevel_succ, ih, Function.iterate_succ, Set.preimage_comp]

/-- Cumulative singular preimage union $Q_a^{(n)} := \bigcup_{i < n} D_a^{(i)}$. -/
noncomputable def preimageUnion {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    Set ℝ := ⋃ i < n, preimageLevel Φ a i

lemma preimageUnion_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    preimageUnion Φ a n = ⋃ i < n, preimageLevel Φ a i := by rfl

/-- Full singular preimage trace $Q_a := \left(\bigcup_{n \ge 0} Q_a^{(n)}\right) \cap K_\Phi$
inside the compact attracting interval $K_\Phi$. -/
noncomputable def preimageInCompact {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) : Set ℝ :=
  (⋃ n : ℕ, preimageUnion Φ a n) ∩ attractingInterval Φ

lemma preimageInCompact_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) :
    preimageInCompact Φ a = (⋃ n : ℕ, preimageUnion Φ a n) ∩ attractingInterval Φ := by rfl

/-- A word $\omega : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$ is an itinerary of order $n$ of
$(\Phi, a)$ if there exists an $n$-regular point $x$ of $(\Phi, a)$ such that
$f_{\Phi, a}^j(x) \in X_{\omega_j}$ for all $0 \le j < n$. -/
def IsItinerary {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) {n : ℕ} (ω : Fin n → Fin k) :
    Prop :=
  ∃ x : ℝ, IsRegularPt Φ a n x ∧ ∀ j : Fin n, (piecewiseContraction Φ a)^[j.1] x ∈ openPiece a (ω j)

lemma isItinerary_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) {n : ℕ}
    (ω : Fin n → Fin k) :
    IsItinerary Φ a ω =
      (∃ x : ℝ, IsRegularPt Φ a n x ∧
        ∀ j : Fin n, (piecewiseContraction Φ a)^[j.1] x ∈ openPiece a (ω j)) := by rfl

@[simp, grind =]
lemma isItinerary_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {n : ℕ}
    {ω : Fin n → Fin k} :
    IsItinerary Φ a ω ↔
      ∃ x : ℝ, IsRegularPt Φ a n x ∧
        ∀ j : Fin n, (piecewiseContraction Φ a)^[j.1] x ∈ openPiece a (ω j) := by rfl

/-- The finite set $\mathcal{I}_{\Phi, a}^{(n)}$ of all itineraries of order $n$ of $(\Phi, a)$. -/
def itinerarySet {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) : Set (Fin n → Fin k) :=
  {ω : Fin n → Fin k | IsItinerary Φ a ω}

lemma itinerarySet_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    itinerarySet Φ a n = {ω : Fin n → Fin k | IsItinerary Φ a ω} := by rfl

@[simp, grind =]
lemma mem_itinerarySet_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {n : ℕ}
    {ω : Fin n → Fin k} : ω ∈ itinerarySet Φ a n ↔ IsItinerary Φ a ω := by rfl

/-- The $\varepsilon$-thickened itinerary set $\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon) :=
\bigcup_{|\delta| \le \varepsilon} \mathcal{I}_{\Phi, a + \delta}^{(n)}$. -/
def thickenedItinerarySet {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) (ε : ℝ) :
    Set (Fin n → Fin k) := ⋃ δ ∈ Set.Icc (-ε) ε, itinerarySet Φ (shiftBreakpoints a δ) n

lemma thickenedItinerarySet_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) (ε : ℝ) :
    thickenedItinerarySet Φ a n ε =
      ⋃ δ ∈ Set.Icc (-ε) ε, itinerarySet Φ (shiftBreakpoints a δ) n := by rfl

/-- The asymptotic coding limit set $\Omega_{\Phi, a}^\varepsilon := \bigcap_{m \ge 1}
\overline{\bigcup_{n \ge m} \bigcup_{\omega \in \mathcal{I}_{\Phi, a}^{(n)}(\varepsilon)}
\{\phi_\omega(0)\}}$. -/
def omegaCodingSet {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (ε : ℝ) : Set ℝ :=
  ⋂ (m : ℕ) (_ : 1 ≤ m),
    closure (⋃ (n : ℕ) (_ : m ≤ n) (ω ∈ thickenedItinerarySet Φ a n ε), ({wordMap Φ ω 0} : Set ℝ))

lemma omegaCodingSet_def {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (ε : ℝ) :
    omegaCodingSet Φ a ε = ⋂ (m : ℕ) (_ : 1 ≤ m),
      closure (⋃ (n : ℕ) (_ : m ≤ n) (ω ∈ thickenedItinerarySet Φ a n ε),
        ({wordMap Φ ω 0} : Set ℝ)) := by rfl

end SymbolicDefs

/-! ### 4. Piecewise $\lambda$-Affine Maps and Rotational Perturbations on $[0, 1)$ -/

section PiecewiseLambdaAffineDefs

/-- A self-map $f : [0, 1) \to [0, 1)$ is piecewise $\lambda$-affine (with slope `slope`) if there
exist $k \ge 2$, a strictly increasing partition $0 = a_0 < a_1 < \dots < a_k = 1$, and intercepts
$b_1, \dots, b_k \in \mathbb{R}$ such that $f(x) = \mathrm{slope} \cdot x + b_i$ on $[a_{i-1}, a_i)$
for each $i \in \mathrm{Fin}\,k$. -/
def IsPiecewiseLambdaAffine (slope : ℝ) (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) : Prop :=
  ∃ (k : ℕ) (_ : 2 ≤ k) (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ),
    a 0 = 0 ∧ a (Fin.last k) = 1 ∧ StrictMono a ∧
      ∀ (i : Fin k) (x : Set.Ico (0 : ℝ) 1),
        (x : ℝ) ∈ Set.Ico (a i.castSucc) (a i.succ) → (f x : ℝ) = slope * (x : ℝ) + b i

lemma isPiecewiseLambdaAffine_def (slope : ℝ) (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) :
    IsPiecewiseLambdaAffine slope f =
      (∃ (k : ℕ) (_ : 2 ≤ k) (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ),
        a 0 = 0 ∧ a (Fin.last k) = 1 ∧ StrictMono a ∧
          ∀ (i : Fin k) (x : Set.Ico (0 : ℝ) 1),
            (x : ℝ) ∈ Set.Ico (a i.castSucc) (a i.succ) → (f x : ℝ) = slope * (x : ℝ) + b i) := by
              rfl

@[simp, grind =]
lemma isPiecewiseLambdaAffine_iff {slope : ℝ} {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} :
    IsPiecewiseLambdaAffine slope f ↔
      ∃ (k : ℕ) (_ : 2 ≤ k) (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ),
        a 0 = 0 ∧ a (Fin.last k) = 1 ∧ StrictMono a ∧
          ∀ (i : Fin k) (x : Set.Ico (0 : ℝ) 1),
            (x : ℝ) ∈ Set.Ico (a i.castSucc) (a i.succ) → (f x : ℝ) = slope * (x : ℝ) + b i := by
              rfl

/-- Interval rotation $R_\delta : [0, 1) \to [0, 1)$ of angle $\delta \in \mathbb{R}$, given by
$R_\delta(x) = \{x + \delta\}$. -/
noncomputable def intervalRot (δ : ℝ) (x : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract ((x : ℝ) + δ), Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma intervalRot_def (δ : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    intervalRot δ x = ⟨Int.fract ((x : ℝ) + δ), Int.fract_nonneg _, Int.fract_lt_one _⟩ := by rfl

/-- Coercion of `intervalRot δ x` to $\mathbb{R}$ equals `Int.fract (x + δ)`. -/
@[simp, grind =]
theorem coe_intervalRot (δ : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    (intervalRot δ x : ℝ) = Int.fract ((x : ℝ) + δ) := by rfl

/-- One-parameter rotational perturbation $f_\delta := R_\delta \circ f$ of an interval map
$f : [0, 1) \to [0, 1)$. -/
noncomputable def rotPerturb (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (δ : ℝ) :
    Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 := intervalRot δ ∘ f

lemma rotPerturb_def (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (δ : ℝ) :
    rotPerturb f δ = intervalRot δ ∘ f := by rfl

/-- Pointwise evaluation of `rotPerturb`. -/
@[simp, grind =]
theorem rotPerturb_apply (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (δ : ℝ)
    (x : Set.Ico (0 : ℝ) 1) : rotPerturb f δ x = intervalRot δ (f x) := by rfl

/-- The exceptional set $\mathcal{E}_f := \{\delta \in \mathbb{R} : f_\delta\text{ is not
asymptotically periodic}\}$ of an interval map $f : [0, 1) \to [0, 1)$. -/
def exceptionalSet (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) : Set ℝ :=
  {δ : ℝ | ¬ IsAsymptoticallyPeriodic (rotPerturb f δ)}

lemma exceptionalSet_def (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) :
    exceptionalSet f = {δ : ℝ | ¬ IsAsymptoticallyPeriodic (rotPerturb f δ)} := by rfl

@[simp, grind =]
lemma mem_exceptionalSet_iff {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} {δ : ℝ} :
    δ ∈ exceptionalSet f ↔ ¬ IsAsymptoticallyPeriodic (rotPerturb f δ) := by rfl

end PiecewiseLambdaAffineDefs

end Papers.arxiv_2211_14140
