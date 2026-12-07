module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "A counterexample of two
   Romanov type conjectures", arXiv:2205.08511, https://arxiv.org/abs/2205.08511. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Primorial

/-!
# Core Definitions for Ding's Counterexample to Chen's Romanov-Type Conjectures

Core definitions and basic unfolding lemmas for Yuchen Ding's paper *"A counterexample of two
Romanov type conjectures"* (`arXiv:2205.08511v2`, `main.tex`):

* Positive-integer counting function `posCount` ($A(x) = |A \cap [1, x]|$).
* Romanov sumset `romanovSumset` ($2^A + B$) and Chen's conjectures `ChenConjectureA`
  and `ChenConjectureB`.
* Ding's construction: `oddPrime` ($p_i$), `oddPrimorial` ($d_t = p_1 \cdots p_t$), `dingTower`
  ($2^{2^{t^2}}$), `dingBlock` ($\mathscr{B}_t$), `dingSetB` ($\mathscr{B}$), `dingSetA`
  ($\mathscr{A}$), `dingSetC` ($\mathscr{C}$), `dingIndex` ($j(x)$), and `dingS1` / `dingS2`
  ($S_1(x), S_2(x)$).
* Section 3's open question `DingOpenQuestion`.

## Source correspondence

Corresponds to `main.tex`:
* Line 95: `posCount`.
*  (lines 97–99) and  (lines 101–103): `romanovSumset`, `ChenConjectureA`,
  `ChenConjectureB`.
* Lines 110–117: `oddPrime`, `oddPrimorial`, `dingTower`, `dingBlock`, `dingSetB`, `dingSetA`,
  `dingSetC`, `dingIndex`.
* – (lines 143–149): `dingS1`, `dingS2`.
* Lines 180–182: `DingOpenQuestion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08511

open Filter Set
open scoped Topology Asymptotics

/-! ### Positive-integer counting function -/

/-- The number of positive integers in $A \subseteq \mathbb{N}$ not exceeding $x \in \mathbb{R}$,
defined without decidability assumptions as `Dynamics.prefixCardIcc A ⌊x⌋₊`. -/
noncomputable def posCount (A : Set ℕ) (x : ℝ) : ℕ :=
  Dynamics.prefixCardIcc A ⌊x⌋₊

/-- Unfolding lemma for `posCount`. -/
lemma posCount_def (A : Set ℕ) (x : ℝ) : posCount A x = Dynamics.prefixCardIcc A ⌊x⌋₊ := by rfl

/-- At a natural-number argument $n$, `posCount A (n : ℝ)` coincides with
`Dynamics.prefixCardIcc A n`. -/
@[simp, grind =]
theorem posCount_natCast (A : Set ℕ) (n : ℕ) :
    posCount A (n : ℝ) = Dynamics.prefixCardIcc A n := by
  rw [posCount_def, Nat.floor_natCast]

/-- The empty set has `posCount` equal to $0$ at every $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem posCount_empty (x : ℝ) : posCount ∅ x = 0 := by
  rw [posCount_def, Dynamics.prefixCardIcc_empty]

/-! ### Romanov sumset and Chen's conjectures -/

/-- The Romanov sumset $2^A + B = \{2^a + b \mid a \in A,\, b \in B\} \subseteq \mathbb{N}$. -/
def romanovSumset (A B : Set ℕ) : Set ℕ :=
  {c : ℕ | ∃ a ∈ A, ∃ b ∈ B, c = 2 ^ a + b}

/-- Unfolding lemma for `romanovSumset`. -/
lemma romanovSumset_def (A B : Set ℕ) :
    romanovSumset A B = {c : ℕ | ∃ a ∈ A, ∃ b ∈ B, c = 2 ^ a + b} := by rfl

/-- Membership characterization for `romanovSumset`. -/
@[simp, grind =]
lemma mem_romanovSumset_iff {A B : Set ℕ} {c : ℕ} :
    c ∈ romanovSumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, c = 2 ^ a + b := Iff.rfl

/-- `romanovSumset ∅ B = ∅`. -/
@[simp, grind =]
lemma romanovSumset_empty_left (B : Set ℕ) : romanovSumset ∅ B = ∅ := by ext c; simp

/-- `romanovSumset A ∅ = ∅`. -/
@[simp, grind =]
lemma romanovSumset_empty_right (A : Set ℕ) : romanovSumset A ∅ = ∅ := by ext c; simp

/-- Chen's first Romanov-type conjecture: for any subsets
$A, B \subseteq [1, \infty)$, if there exists $c > 0$ such that
$A(\log x / \log 2) B(x) > c x$ for all sufficiently large real $x$, then
$\{2^a + b \mid a \in A,\, b \in B\}$ has positive lower asymptotic density. -/
def ChenConjectureA : Prop :=
  ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
    (∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) →
    0 < ProbabilityTheory.lowerAsymptoticDensity (romanovSumset A B)

/-- Unfolding equality for `ChenConjectureA`. -/
lemma chenConjectureA_def :
    ChenConjectureA =
      ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
          c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) →
        0 < ProbabilityTheory.lowerAsymptoticDensity (romanovSumset A B) := by rfl

/-- Logical equivalence unfolding `ChenConjectureA`. -/
lemma chenConjectureA_iff :
    ChenConjectureA ↔
      ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
          c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) →
        0 < ProbabilityTheory.lowerAsymptoticDensity (romanovSumset A B) := Iff.rfl

/-- Chen's second Romanov-type conjecture: for any subsets
$A, B \subseteq [1, \infty)$, if there exists $c > 0$ such that $A(\log x / \log 2) B(x) > c x$
for arbitrarily large real $x$, then $\{2^a + b \mid a \in A,\, b \in B\}$ has positive upper
natural density. -/
def ChenConjectureB : Prop :=
  ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
    (∃ c > (0 : ℝ), ∃ᶠ x : ℝ in Filter.atTop,
      c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) →
    0 < Dynamics.upperNaturalDensity (romanovSumset A B)

/-- Unfolding equality for `ChenConjectureB`. -/
lemma chenConjectureB_def :
    ChenConjectureB =
      ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ), ∃ᶠ x : ℝ in Filter.atTop,
          c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) →
        0 < Dynamics.upperNaturalDensity (romanovSumset A B) := by rfl

/-- Logical equivalence unfolding `ChenConjectureB`. -/
lemma chenConjectureB_iff :
    ChenConjectureB ↔
      ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ), ∃ᶠ x : ℝ in Filter.atTop,
          c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) →
        0 < Dynamics.upperNaturalDensity (romanovSumset A B) := Iff.rfl

/-! ### Ding's counterexample objects -/

/-- For $i \ge 1$, `oddPrime i` is the $i$-th odd prime $p_i$ (which equals `Nat.nth Nat.Prime i`
since the $0$-th prime is $2$); totalized at $i = 0$ by `oddPrime 0 = 3` so `oddPrime i` is an odd
prime for every $i \in \mathbb{N}$. -/
noncomputable def oddPrime (i : ℕ) : ℕ :=
  if i = 0 then 3 else Nat.nth Nat.Prime i

/-- Unfolding lemma for `oddPrime`. -/
lemma oddPrime_def (i : ℕ) : oddPrime i = if i = 0 then 3 else Nat.nth Nat.Prime i := by rfl

/-- Value of `oddPrime` at `0`. -/
@[simp, grind =] lemma oddPrime_zero : oddPrime 0 = 3 := by rfl

/-- Value of `oddPrime` at `1`. -/
@[simp, grind =] lemma oddPrime_one : oddPrime 1 = 3 := by simp [oddPrime_def]

/-- Value of `oddPrime` at `2`. -/
@[simp, grind =] lemma oddPrime_two : oddPrime 2 = 5 := by simp [oddPrime_def]

/-- The odd primorial $d_t = \prod_{i=1}^t p_i$ of the first $t$ odd primes. -/
noncomputable def oddPrimorial (t : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 t, oddPrime i

/-- Unfolding lemma for `oddPrimorial`. -/
lemma oddPrimorial_def (t : ℕ) : oddPrimorial t = ∏ i ∈ Finset.Icc 1 t, oddPrime i := by rfl

/-- Value of `oddPrimorial` at `0`. -/
@[simp, grind =] lemma oddPrimorial_zero : oddPrimorial 0 = 1 := by simp [oddPrimorial_def]

/-- Value of `oddPrimorial` at `1`. -/
@[simp, grind =] lemma oddPrimorial_one : oddPrimorial 1 = 3 := by simp [oddPrimorial_def]

/-- Doubly-exponential block endpoint $2^{2^{t^2}}$. -/
def dingTower (t : ℕ) : ℕ := 2 ^ (2 ^ (t ^ 2))

/-- Unfolding lemma for `dingTower`. -/
lemma dingTower_def (t : ℕ) : dingTower t = 2 ^ (2 ^ (t ^ 2)) := by rfl

/-- Value of `dingTower` at `0`. -/
@[simp, grind =] lemma dingTower_zero : dingTower 0 = 2 := by norm_num [dingTower_def]

/-- Value of `dingTower` at `1`. -/
@[simp, grind =] lemma dingTower_one : dingTower 1 = 4 := by norm_num [dingTower_def]

/-- Value of `dingTower` at `2`. -/
@[simp, grind =] lemma dingTower_two : dingTower 2 = 65536 := by norm_num [dingTower_def]

/-- Ding's $t$-th block $\mathscr{B}_t = \{n \in \mathbb{N} \mid d_t \mid n\} \cap
[2^{2^{t^2}}, 2^{2^{(t+1)^2}})$ for $t \ge 1$, and $\emptyset$ at $t = 0$. -/
def dingBlock (t : ℕ) : Set ℕ :=
  if t = 0 then ∅
  else {n : ℕ | oddPrimorial t ∣ n} ∩ Set.Ico (dingTower t) (dingTower (t + 1))

/-- Unfolding lemma for `dingBlock`. -/
lemma dingBlock_def (t : ℕ) :
    dingBlock t =
      if t = 0 then ∅
      else {n : ℕ | oddPrimorial t ∣ n} ∩ Set.Ico (dingTower t) (dingTower (t + 1)) := by rfl

/-- Value of `dingBlock` at `0`. -/
@[simp, grind =] lemma dingBlock_zero : dingBlock 0 = ∅ := by rfl

/-- Membership characterization for `dingBlock`. -/
@[simp, grind =]
theorem mem_dingBlock_iff {t n : ℕ} :
    n ∈ dingBlock t ↔
      1 ≤ t ∧ oddPrimorial t ∣ n ∧ dingTower t ≤ n ∧ n < dingTower (t + 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [dingBlock_def, ite_eq_right ht]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    tauto

/-- Ding's set $\mathscr{B} = \bigcup_{t=1}^\infty \mathscr{B}_t$ of positive integers. -/
def dingSetB : Set ℕ := ⋃ t ∈ Set.Ici 1, dingBlock t

/-- Unfolding lemma for `dingSetB`. -/
lemma dingSetB_def : dingSetB = ⋃ t ∈ Set.Ici 1, dingBlock t := by rfl

/-- Membership characterization for `dingSetB`. -/
@[simp, grind =]
theorem mem_dingSetB_iff {n : ℕ} : n ∈ dingSetB ↔ ∃ t ≥ 1, n ∈ dingBlock t := by
  simp only [dingSetB_def, Set.mem_iUnion, Set.mem_Ici, exists_prop]

/-- Ding's exponent set $\mathscr{A} = \mathbb{Z}_+ = [1, \infty) \subseteq \mathbb{N}$. -/
def dingSetA : Set ℕ := Set.Ici 1

/-- Unfolding lemma for `dingSetA`. -/
lemma dingSetA_def : dingSetA = Set.Ici 1 := by rfl

/-- Membership characterization for `dingSetA`. -/
@[simp, grind =] lemma mem_dingSetA_iff {n : ℕ} : n ∈ dingSetA ↔ 1 ≤ n := Iff.rfl

/-- Ding's sumset $\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$. -/
def dingSetC : Set ℕ := romanovSumset dingSetA dingSetB

/-- Unfolding lemma for `dingSetC`. -/
lemma dingSetC_def : dingSetC = romanovSumset dingSetA dingSetB := by rfl

/-- Membership characterization for `dingSetC`. -/
@[simp, grind =]
theorem mem_dingSetC_iff {c : ℕ} : c ∈ dingSetC ↔ ∃ a ≥ 1, ∃ b ∈ dingSetB, c = 2 ^ a + b := by
  simp only [dingSetC_def, mem_romanovSumset_iff, mem_dingSetA_iff]

/-- The block index $j(x) = \sup \{j \ge 1 \mid 2^{2^{j^2}} \le x\}$, which for $x \ge 4$ is the
unique integer $j \ge 1$ satisfying $2^{2^{j^2}} \le x < 2^{2^{(j+1)^2}}$ (and $0$ for $x < 4$). -/
noncomputable def dingIndex (x : ℝ) : ℕ :=
  sSup {j : ℕ | 1 ≤ j ∧ (dingTower j : ℝ) ≤ x}

/-- Unfolding lemma for `dingIndex`. -/
lemma dingIndex_def (x : ℝ) : dingIndex x = sSup {j : ℕ | 1 ≤ j ∧ (dingTower j : ℝ) ≤ x} := by rfl

/-- First counting term $S_1(x) = |\{c \le x \mid \exists a \in \mathscr{A},\, \exists b \in
\mathscr{B}_{j(x)},\, c = 2^a + b\}|$. -/
noncomputable def dingS1 (x : ℝ) : ℕ :=
  posCount (romanovSumset dingSetA (dingBlock (dingIndex x))) x

/-- Unfolding lemma for `dingS1`. -/
lemma dingS1_def (x : ℝ) :
    dingS1 x = posCount (romanovSumset dingSetA (dingBlock (dingIndex x))) x := by rfl

/-- Second counting term $S_2(x) = |\{c \le x \mid \exists a \in \mathscr{A},\, \exists b \in
\mathscr{B} \setminus \mathscr{B}_{j(x)},\, c = 2^a + b\}|$. -/
noncomputable def dingS2 (x : ℝ) : ℕ :=
  posCount (romanovSumset dingSetA (dingSetB \ dingBlock (dingIndex x))) x

/-- Unfolding lemma for `dingS2`. -/
lemma dingS2_def (x : ℝ) :
    dingS2 x = posCount (romanovSumset dingSetA (dingSetB \ dingBlock (dingIndex x))) x := by rfl

/-! ### Section 3 open question -/

/-- Ding's open question: for every nonempty set $B \subseteq [1, \infty)$ of positive integers
satisfying $B(x) = O(x / \log x)$, does $\limsup_{x \to \infty} C(x) / B(x) = \infty$ hold for
$C = \{2^k + b \mid k \ge 1,\, b \in B\}$? -/
def DingOpenQuestion : Prop :=
  ∀ B : Set ℕ, B ⊆ Set.Ici 1 → B.Nonempty →
    ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) →
    Filter.limsup
      (fun x : ℝ ↦
        (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal))
      Filter.atTop = ⊤

/-- Unfolding equality for `DingOpenQuestion`. -/
lemma dingOpenQuestion_def :
    DingOpenQuestion =
      ∀ B : Set ℕ, B ⊆ Set.Ici 1 → B.Nonempty →
        ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) →
        Filter.limsup
          (fun x : ℝ ↦
            (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal))
          Filter.atTop = ⊤ := by rfl

end Papers.arxiv_2205_08511
