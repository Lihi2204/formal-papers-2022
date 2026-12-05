module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.Compactification
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.ContinuousMap.CEmbedded
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Core Carriers for *Some Realcompact Spaces* (`arXiv:2211.16545`)

Shared canonical carriers for Dow--Hart--van Mill--Vermeer, *Some realcompact spaces*
(`arXiv:2211.16545`), built on `Mathlib` and `PaperLib` types:

- `DiscreteOmega1`: the first uncountable ordinal $\omega_1$ with the discrete topology,
  `WithDiscreteTopology (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType`.
- `TychonoffPlank`: the classical deleted Tychonoff plank `Ordinal.DeletedPlank`.
- `DieudonnePlank`: the Dieudonné plank
  $(L(\omega_1) \times (\omega_0 + 1)) \setminus \{(\infty, \infty)\}$.
- `PlankJ`: the plank
  $\mathbb{J} = (A(\aleph_1) \times A(\aleph_0)) \setminus \{(\infty, \infty)\}$.
- `PlankP`: the intermediate plank
  $P = (A(\aleph_1) \times \beta\omega_0) \setminus (\{\infty\} \times \omega_0^*)$.
- `PlankV`: the extremally disconnected realcompact plank
  $\mathbb{V} = (\beta\omega_1 \times \beta\omega_0) \setminus (\omega_1^* \times \omega_0^*)$.
- `BinarySeq`: the countable discrete binary tree $D = 2^{<\omega}$,
  `WithDiscreteTopology (List Bool)`.
- `TreeCompactification`: the tree compactification $cD = D \cup 2^\omega$.
- `CantorLindelof`: the horizontal $P$-space
  $\mathfrak{C} = L(2^\omega) = 2^\omega \cup \{\infty\}$.
-/

public section

namespace Papers.arxiv_2211_16545

open Cardinal TopologicalSpace
open scoped OnePoint

/-- The first uncountable ordinal $\omega_1$ equipped with the discrete topology. -/
abbrev DiscreteOmega1 : Type :=
  WithDiscreteTopology (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

/-- The classical deleted Tychonoff plank $\mathbb{T}$, realized on `Ordinal.DeletedPlank`. -/
abbrev TychonoffPlank : Type 1 :=
  Ordinal.DeletedPlank

/-- The classical Dieudonné plank
$\mathbb{D} = ((\omega_1 + 1) \times (\omega_0 + 1)) \setminus \{(\omega_1, \omega_0)\}$
with points of $\omega_1$ isolated (`OnePointLindelof DiscreteOmega1`). -/
abbrev DieudonnePlank : Type :=
  {p : OnePointLindelof DiscreteOmega1 × OnePoint ℕ // p ≠ (OnePointLindelof.infty, ∞)}

/-- The plank $\mathbb{J} = (A(\aleph_1) \times A(\aleph_0)) \setminus \{(\infty, \infty)\}$,
where $A(\aleph_1) = \mathrm{OnePoint}\,\omega_1$ and
$A(\aleph_0) = \mathrm{OnePoint}\,\mathbb{N}$. -/
abbrev PlankJ : Type :=
  {p : OnePoint DiscreteOmega1 × OnePoint ℕ // p ≠ (∞, ∞)}

/-- The intermediate plank
$P = ((\omega_1 + 1) \times \beta\omega_0) \setminus (\{\omega_1\} \times \omega_0^*)$. -/
abbrev PlankP : Type :=
  {p : OnePoint DiscreteOmega1 × StoneCech ℕ // ¬ (p.1 = ∞ ∧ p.2 ∉ Set.range stoneCechUnit)}

/-- The plank $\mathbb{V} = (\beta\omega_1 \times \beta\omega_0) \setminus
(\omega_1^* \times \omega_0^*)$. -/
abbrev PlankV : Type :=
  {p : StoneCech DiscreteOmega1 × StoneCech ℕ //
    p.1 ∈ Set.range stoneCechUnit ∨ p.2 ∈ Set.range stoneCechUnit}

/-- The countable binary tree $D = 2^{<\omega}$ equipped with the discrete topology. -/
abbrev BinarySeq : Type :=
  WithDiscreteTopology (List Bool)

/-- Underlying list of Booleans of a node in `BinarySeq`. -/
@[expose] def BinarySeq.toList (s : BinarySeq) : List Bool :=
  WithTopology.ofTopology s

/-- Inclusion of a Boolean list into `BinarySeq`. -/
@[expose] def BinarySeq.ofList (l : List Bool) : BinarySeq :=
  WithTopology.toTopology ⊥ l

theorem BinarySeq.toList_def (s : BinarySeq) :
    s.toList = WithTopology.ofTopology s := rfl

theorem BinarySeq.ofList_def (l : List Bool) :
    BinarySeq.ofList l = WithTopology.toTopology ⊥ l := rfl

@[simp, grind =]
theorem BinarySeq.toList_ofList (l : List Bool) :
    (BinarySeq.ofList l).toList = l := rfl

@[simp, grind =]
theorem BinarySeq.ofList_toList (s : BinarySeq) :
    BinarySeq.ofList s.toList = s := rfl

theorem BinarySeq.ext {s t : BinarySeq} (h : s.toList = t.toList) : s = t :=
  (WithTopology.equiv (List Bool) ⊥).injective h

/-- Length $|s|$ of a finite binary sequence $s \in 2^{<\omega}$. -/
@[expose] def BinarySeq.length (s : BinarySeq) : ℕ :=
  s.toList.length

theorem BinarySeq.length_def (s : BinarySeq) :
    s.length = s.toList.length := rfl

@[simp, grind =]
theorem BinarySeq.length_ofList (l : List Bool) :
    (BinarySeq.ofList l).length = l.length := rfl

/-- Initial segment $x|_n \in 2^{<\omega}$ of an infinite binary sequence $x \in 2^\omega$. -/
@[expose] def BinarySeq.restrict (x : ℕ → Bool) (n : ℕ) : BinarySeq :=
  BinarySeq.ofList ((List.range n).map x)

theorem BinarySeq.restrict_def (x : ℕ → Bool) (n : ℕ) :
    BinarySeq.restrict x n = BinarySeq.ofList ((List.range n).map x) := rfl

@[simp, grind =]
theorem BinarySeq.restrict_length (x : ℕ → Bool) (n : ℕ) :
    (BinarySeq.restrict x n).length = n := by
  simp [length_def, restrict_def]

@[simp]
theorem BinarySeq.restrict_zero (x : ℕ → Bool) :
    BinarySeq.restrict x 0 = BinarySeq.ofList [] := by
  simp [restrict_def]

/-- The tree compactification $cD = 2^{<\omega} \cup 2^\omega$ of the discrete binary tree
$D = 2^{<\omega}$ with wedge neighborhoods $U(x, n) = \{s \in cD \mid x|_n \subseteq s\}$. -/
inductive TreeCompactification : Type
  /-- An isolated node $s \in 2^{<\omega}$. -/
  | node (s : BinarySeq) : TreeCompactification
  /-- A branch limit point $x \in 2^\omega$. -/
  | branch (x : ℕ → Bool) : TreeCompactification

/-- The horizontal $P$-space $\mathfrak{C} = 2^\omega \cup \{\infty\}$, realized as the one-point
Lindelöfication `OnePointLindelof (ℕ → Bool)`. -/
abbrev CantorLindelof : Type :=
  OnePointLindelof (ℕ → Bool)

end Papers.arxiv_2211_16545
