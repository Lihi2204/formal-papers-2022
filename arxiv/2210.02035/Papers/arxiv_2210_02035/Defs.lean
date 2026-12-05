module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, Shivam Nadimpalli, Bhargav
   Narayanan, "A Counterexample to a Directed KKL Inequality", arXiv:2210.02035 (v1),
   https://arxiv.org/abs/2210.02035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry

/-!
# Core Definitions for the Directed KKL Counterexample

Core definitions and basic API for Dubroff–Nadimpalli–Narayanan (*A Counterexample to a Directed
KKL Inequality*, `arXiv:2210.02035v1`):

- The directed Kahn–Kalai–Linial and directed Eldan–Gross conjecture predicates (both uniform and
  asymptotic forms) and their immediate logical implications.
- Coordinate-splitting isomorphisms identifying $\{0, 1\}^{2n}$ with $\{0, 1\}^n \times \{0, 1\}^n$
  and the bipartite packaging `bipartiteCubeFun`.
- The monotone conjunction clause `tribeClause`, the bipartite directed-tribes function
  `directedTribes` / `directedTribesCube`, and the satisfied-clause set `activeTribes`.

## Main declarations

- `Papers.arxiv_2210_02035.DirectedKKLConjecture`,
  `Papers.arxiv_2210_02035.AsymptoticDirectedKKLConjecture`,
  `Papers.arxiv_2210_02035.DirectedEldanGrossConjecture`,
  `Papers.arxiv_2210_02035.AsymptoticDirectedEldanGrossConjecture`.
- `Papers.arxiv_2210_02035.finTwoMulSumEquiv`,
  `Papers.arxiv_2210_02035.finTwoMulCubeOrderIso`,
  `Papers.arxiv_2210_02035.bipartiteCubeFun`.
- `Papers.arxiv_2210_02035.tribeClause`, `Papers.arxiv_2210_02035.directedTribes`,
  `Papers.arxiv_2210_02035.directedTribesCube`, `Papers.arxiv_2210_02035.activeTribes`.

## Source correspondence

- `directed-kkl-is-false.tex`:
  - Conjecture 1 (, lines 149–152) & directed Eldan–Gross remark (line 164):
    `DirectedKKLConjecture`, `AsymptoticDirectedKKLConjecture`, `DirectedEldanGrossConjecture`,
    `AsymptoticDirectedEldanGrossConjecture`.
  - Section 2 construction (lines 182–192): `finTwoMulSumEquiv`, `finTwoMulCubeOrderIso`,
    `bipartiteCubeFun`, `tribeClause`, `directedTribes`, `directedTribesCube`, `activeTribes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02035

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Directed KKL and Directed Eldan–Gross Conjectures -/

section Conjectures

/-- The **Directed Kahn–Kalai–Linial Conjecture** (Conjecture 1, ): there
exists an absolute constant $c > 0$ such that for every $n \ge 1$ and every Boolean function
$f : \{0, 1\}^n \to \{0, 1\}$, some coordinate $i \in \mathrm{Fin}\,n$ satisfies
$c\,\varepsilon(f)\,\frac{\log n}{n} \le \mathrm{Inf}^-_i(f)$. -/
def DirectedKKLConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    ∃ i : Fin n, c * (monoDist f * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f

lemma directedKKLConjecture_def : DirectedKKLConjecture =
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ i : Fin n, c * (monoDist f * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f) := by
  rw [DirectedKKLConjecture]

@[simp, grind =] lemma directedKKLConjecture_iff : DirectedKKLConjecture ↔
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ i : Fin n, c * (monoDist f * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f := Iff.rfl

/-- Asymptotic form of the **Directed Kahn–Kalai–Linial Conjecture**, asserting a positive constant
$c > 0$ such that eventually for all sufficiently large $n \in \mathbb{N}$ and all
$f : \{0, 1\}^n \to \{0, 1\}$, some coordinate $i \in \mathrm{Fin}\,n$ satisfies
$c\,\varepsilon(f)\,\frac{\log n}{n} \le \mathrm{Inf}^-_i(f)$. -/
def AsymptoticDirectedKKLConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, ∀ f : (Fin n → Bool) → Bool,
    ∃ i : Fin n, c * (monoDist f * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f

lemma asymptoticDirectedKKLConjecture_def : AsymptoticDirectedKKLConjecture =
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, ∀ f : (Fin n → Bool) → Bool,
      ∃ i : Fin n, c * (monoDist f * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f) := by
  rw [AsymptoticDirectedKKLConjecture]

@[simp, grind =] lemma asymptoticDirectedKKLConjecture_iff : AsymptoticDirectedKKLConjecture ↔
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, ∀ f : (Fin n → Bool) → Bool,
      ∃ i : Fin n, c * (monoDist f * (Real.log (n : ℝ) / (n : ℝ))) ≤ negCoordInf i f := Iff.rfl

/-- `DirectedKKLConjecture` implies `AsymptoticDirectedKKLConjecture`. -/
theorem asymptoticDirectedKKLConjecture_of_directedKKLConjecture (h : DirectedKKLConjecture) :
    AsymptoticDirectedKKLConjecture := by
  obtain ⟨c, hc, hall⟩ := directedKKLConjecture_iff.mp h
  exact asymptoticDirectedKKLConjecture_iff.mpr
    ⟨c, hc, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hall n hn⟩⟩

/-- The **Directed Eldan–Gross Conjecture**: there exists an absolute constant $c > 0$ such that
for every $n \in \mathbb{N}$ and every non-monotone $f : \{0, 1\}^n \to \{0, 1\}$
($\varepsilon(f) > 0$),
$c\,\varepsilon(f)\,\sqrt{\log(2 + e / \sum_i \mathrm{Inf}^-_i(f)^2)} \le
\mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$. -/
def DirectedEldanGrossConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < monoDist f →
    c * (monoDist f *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, negCoordInf i f ^ 2))) ≤
      cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))

lemma directedEldanGrossConjecture_def : DirectedEldanGrossConjecture =
    (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < monoDist f →
      c * (monoDist f *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, negCoordInf i f ^ 2))) ≤
        cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))) := by
  rw [DirectedEldanGrossConjecture]

@[simp, grind =] lemma directedEldanGrossConjecture_iff : DirectedEldanGrossConjecture ↔
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < monoDist f →
      c * (monoDist f *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, negCoordInf i f ^ 2))) ≤
        cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := Iff.rfl

/-- Asymptotic form of the **Directed Eldan–Gross Conjecture**, asserting a positive constant
$c > 0$ such that eventually for all sufficiently large $n \in \mathbb{N}$ and every non-monotone
$f : \{0, 1\}^n \to \{0, 1\}$,
$c\,\varepsilon(f)\,\sqrt{\log(2 + e / \sum_i \mathrm{Inf}^-_i(f)^2)} \le
\mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$. -/
def AsymptoticDirectedEldanGrossConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, ∀ f : (Fin n → Bool) → Bool, 0 < monoDist f →
    c * (monoDist f *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, negCoordInf i f ^ 2))) ≤
      cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))

lemma asymptoticDirectedEldanGrossConjecture_def : AsymptoticDirectedEldanGrossConjecture =
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, ∀ f : (Fin n → Bool) → Bool, 0 < monoDist f →
      c * (monoDist f *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, negCoordInf i f ^ 2))) ≤
        cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))) := by
  rw [AsymptoticDirectedEldanGrossConjecture]

@[simp, grind =] lemma asymptoticDirectedEldanGrossConjecture_iff :
    AsymptoticDirectedEldanGrossConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, ∀ f : (Fin n → Bool) → Bool, 0 < monoDist f →
        c * (monoDist f *
            Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, negCoordInf i f ^ 2))) ≤
          cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := Iff.rfl

/-- `DirectedEldanGrossConjecture` implies `AsymptoticDirectedEldanGrossConjecture`. -/
theorem asymptoticDirectedEldanGrossConjecture_of_directedEldanGrossConjecture
    (h : DirectedEldanGrossConjecture) : AsymptoticDirectedEldanGrossConjecture := by
  obtain ⟨c, hc, hall⟩ := directedEldanGrossConjecture_iff.mp h
  exact asymptoticDirectedEldanGrossConjecture_iff.mpr
    ⟨c, hc, Filter.Eventually.of_forall fun n f hf ↦ hall n f hf⟩

end Conjectures

/-! ### Bipartite Hypercube Coordinate-Splitting Definitions -/

section BipartiteDefs

/-- Canonical equivalence $\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \simeq \mathrm{Fin}(2n)$ mapping
`Sum.inl j` to $j < n$ and `Sum.inr j` to $n + j$. -/
def finTwoMulSumEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)

lemma finTwoMulSumEquiv_def (n : ℕ) :
    finTwoMulSumEquiv n = finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm) := by
  rw [finTwoMulSumEquiv]

@[simp, grind =] lemma val_finTwoMulSumEquiv_inl {n : ℕ} (j : Fin n) :
    (finTwoMulSumEquiv n (Sum.inl j)).val = j.val := by simp [finTwoMulSumEquiv_def]

@[simp, grind =] lemma val_finTwoMulSumEquiv_inr {n : ℕ} (j : Fin n) :
    (finTwoMulSumEquiv n (Sum.inr j)).val = n + j.val := by
  simp [finTwoMulSumEquiv_def, Nat.add_comm]

lemma finTwoMulSumEquiv_symm_of_lt {n : ℕ} {i : Fin (2 * n)} (hi : i.val < n) :
    (finTwoMulSumEquiv n).symm i = Sum.inl ⟨i.val, hi⟩ := by
  rw [Equiv.symm_apply_eq]; ext; simp

lemma finTwoMulSumEquiv_symm_of_ge {n : ℕ} {i : Fin (2 * n)} (hi : n ≤ i.val) :
    (finTwoMulSumEquiv n).symm i = Sum.inr ⟨i.val - n, by omega⟩ := by
  rw [Equiv.symm_apply_eq]; ext; simp; omega

/-- Coordinate-splitting order isomorphism
$(\mathrm{Fin}(2n) \to \mathrm{Bool}) \simeq_{\mathrm{ord}}
((\mathrm{Fin}\,n \to \mathrm{Bool}) \times (\mathrm{Fin}\,n \to \mathrm{Bool}))$ identifying
$\{0, 1\}^{2n}$ with $\{0, 1\}^n \times \{0, 1\}^n$. -/
def finTwoMulCubeOrderIso (n : ℕ) :
    (Fin (2 * n) → Bool) ≃o ((Fin n → Bool) × (Fin n → Bool)) :=
  (cubeCongr (finTwoMulSumEquiv n).symm).trans (sumCubeOrderIso (Fin n) (Fin n))

lemma finTwoMulCubeOrderIso_def (n : ℕ) : finTwoMulCubeOrderIso n =
    (cubeCongr (finTwoMulSumEquiv n).symm).trans (sumCubeOrderIso (Fin n) (Fin n)) := by
  rw [finTwoMulCubeOrderIso]

@[simp, grind =] lemma finTwoMulCubeOrderIso_apply (n : ℕ) (z : Fin (2 * n) → Bool) :
    finTwoMulCubeOrderIso n z =
      (fun j ↦ z (finTwoMulSumEquiv n (Sum.inl j)),
        fun j ↦ z (finTwoMulSumEquiv n (Sum.inr j))) := by
  rw [finTwoMulCubeOrderIso_def]; rfl

@[simp, grind =] lemma finTwoMulCubeOrderIso_symm_apply (n : ℕ)
    (p : (Fin n → Bool) × (Fin n → Bool)) (i : Fin (2 * n)) :
    (finTwoMulCubeOrderIso n).symm p i = Sum.elim p.1 p.2 ((finTwoMulSumEquiv n).symm i) := by
  rw [finTwoMulCubeOrderIso_def]; rfl

/-- Packaging of a two-argument Boolean function
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$
as a function on $\mathrm{Fin}(2n) \to \mathrm{Bool}$ via `finTwoMulCubeOrderIso`. -/
def bipartiteCubeFun {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (z : Fin (2 * n) → Bool) : Bool :=
  f (finTwoMulCubeOrderIso n z).1 (finTwoMulCubeOrderIso n z).2

lemma bipartiteCubeFun_def {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (z : Fin (2 * n) → Bool) :
    bipartiteCubeFun f z = f (finTwoMulCubeOrderIso n z).1 (finTwoMulCubeOrderIso n z).2 := by
  rw [bipartiteCubeFun]

@[simp, grind =] lemma bipartiteCubeFun_apply {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (z : Fin (2 * n) → Bool) :
    bipartiteCubeFun f z = f (fun j ↦ z (finTwoMulSumEquiv n (Sum.inl j)))
      (fun j ↦ z (finTwoMulSumEquiv n (Sum.inr j))) := by
  rw [bipartiteCubeFun_def, finTwoMulCubeOrderIso_apply]

lemma bipartiteCubeFun_symm_apply {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (x y : Fin n → Bool) :
    bipartiteCubeFun f ((finTwoMulCubeOrderIso n).symm (x, y)) = f x y := by simp

end BipartiteDefs

/-! ### Directed-Tribes Definitions -/

section DirectedTribesDefs

/-- Monotone conjunction clause $\bigwedge_{j \in S} x_j$ on $\mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def tribeClause {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∀ j ∈ S, x j = true)

lemma tribeClause_def {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    tribeClause S x = decide (∀ j ∈ S, x j = true) := by
  rw [tribeClause]

@[simp, grind =] lemma tribeClause_eq_true_iff {n : ℕ} {S : Finset (Fin n)} {x : Fin n → Bool} :
    tribeClause S x = true ↔ ∀ j ∈ S, x j = true := by
  rw [tribeClause_def, decide_eq_true_iff]

@[simp] lemma tribeClause_empty {n : ℕ} (x : Fin n → Bool) : tribeClause ∅ x = true := by
  simp [tribeClause_def]

lemma monotone_tribeClause {n : ℕ} (S : Finset (Fin n)) : Monotone (tribeClause S) := by
  intro x₁ x₂ hx; rw [Bool.le_iff_imp, tribeClause_eq_true_iff, tribeClause_eq_true_iff]
  exact fun h j hj ↦ Bool.le_iff_imp.mp (hx j) (h j hj)

lemma toReal_tribeClause_mul {n : ℕ} (S U : Finset (Fin n)) (x : Fin n → Bool) :
    (tribeClause S x).toReal * (tribeClause U x).toReal = (tribeClause (S ∪ U) x).toReal := by
  have hiff : (tribeClause S x = true ∧ tribeClause U x = true) ↔ tribeClause (S ∪ U) x = true := by
    simp only [tribeClause_eq_true_iff, Finset.mem_union, or_imp, forall_and]
  cases hS : tribeClause S x <;> cases hU : tribeClause U x <;>
    cases hSU : tribeClause (S ∪ U) x <;> simp_all

/-- Two-argument directed-tribes function
$f_T(x, y) := \bigvee_{i=1}^n ((\bigwedge_{j \in T_i} x_j) \wedge \neg y_i)$. -/
def directedTribes {n : ℕ} (T : Fin n → Finset (Fin n)) (x y : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, tribeClause (T i) x = true ∧ y i = false)

lemma directedTribes_def {n : ℕ} (T : Fin n → Finset (Fin n)) (x y : Fin n → Bool) :
    directedTribes T x y = decide (∃ i : Fin n, tribeClause (T i) x = true ∧ y i = false) := by
  rw [directedTribes]

@[simp, grind =] lemma directedTribes_eq_true_iff {n : ℕ} {T : Fin n → Finset (Fin n)}
    {x y : Fin n → Bool} :
    directedTribes T x y = true ↔ ∃ i : Fin n, tribeClause (T i) x = true ∧ y i = false := by
  rw [directedTribes_def, decide_eq_true_iff]

/-- Packaging of `directedTribes` as a Boolean function on $\mathrm{Fin}(2n) \to \mathrm{Bool}$. -/
def directedTribesCube {n : ℕ} (T : Fin n → Finset (Fin n)) : (Fin (2 * n) → Bool) → Bool :=
  bipartiteCubeFun (directedTribes T)

lemma directedTribesCube_def {n : ℕ} (T : Fin n → Finset (Fin n)) :
    directedTribesCube T = bipartiteCubeFun (directedTribes T) := by
  rw [directedTribesCube]

@[simp, grind =] lemma directedTribesCube_apply {n : ℕ} (T : Fin n → Finset (Fin n))
    (z : Fin (2 * n) → Bool) : directedTribesCube T z =
      directedTribes T (fun j ↦ z (finTwoMulSumEquiv n (Sum.inl j)))
        (fun j ↦ z (finTwoMulSumEquiv n (Sum.inr j))) := by
  rw [directedTribesCube_def, bipartiteCubeFun_apply]

/-- Set of satisfied clauses $\{i \in \mathrm{Fin}\,n : \bigwedge_{j \in T_i} x_j = 1\}$ at
$x \in \{0, 1\}^n$. -/
def activeTribes {n : ℕ} (T : Fin n → Finset (Fin n)) (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ tribeClause (T i) x = true)

lemma activeTribes_def {n : ℕ} (T : Fin n → Finset (Fin n)) (x : Fin n → Bool) :
    activeTribes T x = Finset.univ.filter (fun i ↦ tribeClause (T i) x = true) := by
  rw [activeTribes]

@[simp, grind =] lemma mem_activeTribes_iff {n : ℕ} {T : Fin n → Finset (Fin n)}
    {x : Fin n → Bool} {i : Fin n} :
    i ∈ activeTribes T x ↔ tribeClause (T i) x = true := by simp [activeTribes_def]

lemma card_activeTribes_eq_sum {n : ℕ} (T : Fin n → Finset (Fin n)) (x : Fin n → Bool) :
    ((activeTribes T x).card : ℝ) = ∑ i : Fin n, (tribeClause (T i) x).toReal := by
  rw [activeTribes_def]; simp_rw [Bool.toReal_def]; rw [Finset.sum_boole]

end DirectedTribesDefs

end Papers.arxiv_2210_02035
