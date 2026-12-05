module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaorong He, Zhongqiang Yang, Dongsheng
   Zhao, "Quasiexact posets and the moderate meet-continuity", arXiv:2211.14707v2,
   https://arxiv.org/abs/2211.14707, DOI: https://doi.org/10.46298/entics.10383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14707.Defs

/-!
# Example Poset Carriers (`arXiv:2211.14707v2`)

Inductive poset carriers and `PartialOrder` instances for Example 3.14 (`FourPointChainPoset`)
and the Lemma 4.9 counterexample (`Lemma49CounterexamplePoset`).
-/

public section

namespace Papers.arxiv_2211_14707

/-- The poset $\{a, b, c, d\} \cup \{x_n : n \in \mathbb{N}\}$ with $a < b < c < d$,
$x_m < x_n$ for $m < n$, and $x_n < c$ for all $n \in \mathbb{N}$ (Example 3.14). -/
inductive FourPointChainPoset : Type
  | a : FourPointChainPoset
  | b : FourPointChainPoset
  | c : FourPointChainPoset
  | d : FourPointChainPoset
  | x : ℕ → FourPointChainPoset
  deriving DecidableEq

namespace FourPointChainPoset

/-- `FourPointChainPoset` is nontrivial. -/
instance instNontrivial : Nontrivial FourPointChainPoset :=
  ⟨⟨.a, .b, fun h ↦ FourPointChainPoset.noConfusion h⟩⟩

/-- Order relation on `FourPointChainPoset`. -/
@[expose, simp]
def le : FourPointChainPoset → FourPointChainPoset → Prop
  | .a, .a | .a, .b | .a, .c | .a, .d => True
  | .b, .b | .b, .c | .b, .d => True
  | .c, .c | .c, .d => True
  | .d, .d => True
  | .x m, .x n => m ≤ n
  | .x _, .c | .x _, .d => True
  | _, _ => False

/-- Partial order instance on `FourPointChainPoset`. -/
@[instance_reducible]
instance instPartialOrder : PartialOrder FourPointChainPoset where
  le := le
  le_refl p := by cases p <;> simp
  le_trans p q r hpq hqr := by
    cases p <;> cases q <;> cases r <;> simp_all only [le]
    exact Nat.le_trans hpq hqr
  le_antisymm p q hpq hqp := by
    cases p <;> cases q <;> simp_all only [le]
    exact congrArg x (Nat.le_antisymm hpq hqp)

@[simp]
lemma le_d (p : FourPointChainPoset) : p ≤ .d := by cases p <;> trivial

@[simp]
lemma x_le_x_iff {m n : ℕ} : FourPointChainPoset.x m ≤ .x n ↔ m ≤ n := Iff.rfl

@[simp]
lemma x_le_c (n : ℕ) : FourPointChainPoset.x n ≤ .c := trivial

end FourPointChainPoset

/-- Counterexample poset refuting the un-finitized statement of Lemma 4.9
for infinite subsets `F` on non-quasiexact moderately meet-continuous posets:
$\{h_j : j \in \mathbb{N}\} \cup \{g\} \cup (\mathbb{N} \to \mathbb{Z})$ with $h_j < h_{j'}$ for
$j < j'$, $h_j < g < f$ for all $j \in \mathbb{N}$ and $f : \mathbb{N} \to \mathbb{Z}$, and the
pointwise order on $\mathbb{N} \to \mathbb{Z}$. -/
inductive Lemma49CounterexamplePoset : Type
  | h : ℕ → Lemma49CounterexamplePoset
  | g : Lemma49CounterexamplePoset
  | fn : (ℕ → ℤ) → Lemma49CounterexamplePoset

namespace Lemma49CounterexamplePoset

/-- `Lemma49CounterexamplePoset` is nontrivial. -/
instance instNontrivial : Nontrivial Lemma49CounterexamplePoset :=
  ⟨⟨.g, .fn 0, fun h ↦ Lemma49CounterexamplePoset.noConfusion h⟩⟩

/-- Order relation on `Lemma49CounterexamplePoset`. -/
@[expose, simp]
def le : Lemma49CounterexamplePoset → Lemma49CounterexamplePoset → Prop
  | .h j, .h j' => j ≤ j'
  | .h _, .g => True
  | .h _, .fn _ => True
  | .g, .g => True
  | .g, .fn _ => True
  | .fn f₁, .fn f₂ => f₁ ≤ f₂
  | _, _ => False

/-- Partial order instance on `Lemma49CounterexamplePoset`. -/
@[instance_reducible]
instance instPartialOrder : PartialOrder Lemma49CounterexamplePoset where
  le := le
  le_refl p := by cases p <;> simp
  le_trans p q r hpq hqr := by
    cases p <;> cases q <;> cases r <;> simp_all only [le]
    · exact Nat.le_trans hpq hqr
    · exact le_trans hpq hqr
  le_antisymm p q hpq hqp := by
    cases p <;> cases q <;> simp_all only [le]
    · exact congrArg h (Nat.le_antisymm hpq hqp)
    · exact congrArg fn (le_antisymm hpq hqp)

@[simp]
lemma h_le_h_iff {j j' : ℕ} : Lemma49CounterexamplePoset.h j ≤ .h j' ↔ j ≤ j' := Iff.rfl

@[simp]
lemma h_le_g (j : ℕ) : Lemma49CounterexamplePoset.h j ≤ .g := trivial

@[simp]
lemma h_le_fn (j : ℕ) (f : ℕ → ℤ) : Lemma49CounterexamplePoset.h j ≤ .fn f := trivial

@[simp]
lemma g_le_fn (f : ℕ → ℤ) : Lemma49CounterexamplePoset.g ≤ .fn f := trivial

@[simp]
lemma fn_le_fn_iff {f₁ f₂ : ℕ → ℤ} :
    Lemma49CounterexamplePoset.fn f₁ ≤ .fn f₂ ↔ f₁ ≤ f₂ := Iff.rfl

end Lemma49CounterexamplePoset

end Papers.arxiv_2211_14707
