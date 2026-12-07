module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Jarosław Grytczuk,
   Bartłomiej Pawlik, "Extensions and reductions of squarefree words", arXiv:2209.08507v1,
   https://arxiv.org/abs/2209.08507v1, DOI: https://doi.org/10.1016/j.disc.2023.113825. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.NonrepetitiveColoring
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.NonrepetitiveColoring
public import Mathlib.Data.Rat.Defs

import Papers.arxiv_2209_08507.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order

/-!
# Dyadic Graphs $D_n$, $D$, and the Bi-Infinite Dyadic Graph

This module defines the finite dyadic graphs $D_n$ (`dyadicFiniteGraph n`), the countable dyadic
graph $D$ on $[0, 1] \cap \mathbb{Z}[1 / 2]$ (`dyadicGraph`), and the bi-infinite integer-periodic
dyadic union graph (`dyadicLineGraph`) constructed in Section 2.4 and Section 3 of Michał Dębski,
Jarosław Grytczuk, and Bartłomiej Pawlik, *"Extensions and reductions of square-free words"*
(`arXiv:2209.08507v1`), under standard Lean axioms.

We prove that every `dyadicFiniteGraph n` and every finite interval truncation has non-crossing
edges (`SimpleGraph.HasNoncrossingEdges`), hence is outerplanar, and deduce via Kündgen–Pelsmajer
and compactness that `dyadicFiniteGraph n`, `dyadicGraph`, and `dyadicLineGraph` all admit
square-free `12`-colorings.

## Main declarations

* `Papers.arxiv_2209_08507.dyadicFiniteGraph`: the finite dyadic graph $D_n = \bigcup_{j=0}^n P_j$
  on `Fin (2 ^ n + 1)`.
* `Papers.arxiv_2209_08507.dyadicFiniteGraph_hasNoncrossingEdges`,
  `Papers.arxiv_2209_08507.dyadicFiniteGraph_isOuterplanar`,
  `Papers.arxiv_2209_08507.dyadicFiniteGraph_hasSquareFreeColoring_twelve`.
* `Papers.arxiv_2209_08507.DyadicUnit`, `Papers.arxiv_2209_08507.dyadicUnitVal`,
  `Papers.arxiv_2209_08507.dyadicGraph`,
  `Papers.arxiv_2209_08507.dyadicGraph_hasSquareFreeColoring_twelve`.
* `Papers.arxiv_2209_08507.DyadicReal`, `Papers.arxiv_2209_08507.dyadicRealOfInt`,
  `Papers.arxiv_2209_08507.dyadicLineGraph`,
  `Papers.arxiv_2209_08507.dyadicLineGraph_hasSquareFreeColoring_twelve`.

## Source correspondence

Corresponds to `Jumping_Thue_18.09_arxiv.tex` (`arXiv:2209.08507v1`):
* Section 2.4, line 310 & Figure 1 (`Dyadic.png`): `dyadicFiniteGraph` ($D_n$) and
  `dyadicGraph` ($D$).
* Section 2.4, lines 315–316: outerplanarity of $D_n$ and compactness extension to a square-free
  `12`-coloring of $D$.
* Section 2.4, lines 322–324: countable union graph on $\mathbb{R}$ built from copies of $D$ on
  each $[n, n + 1]$ (`dyadicLineGraph`) and its square-free `12`-coloring.
* Section 3, line 347: vertices and structure of $D_n$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_08507

section DyadicArithmetic

private lemma dyadic_intervals_not_crossing {r₁ k₁ r₂ k₂ a₁ b₁ a₂ b₂ : ℕ}
    (h1 : a₁ = k₁ * 2 ^ r₁ ∧ b₁ = (k₁ + 1) * 2 ^ r₁)
    (h2 : a₂ = k₂ * 2 ^ r₂ ∧ b₂ = (k₂ + 1) * 2 ^ r₂) :
    ¬ (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) := by
  rintro ⟨hlt1, hlt2, hlt3⟩
  rcases le_total r₁ r₂ with hr | hr
  · have hpow : 2 ^ r₂ = 2 ^ (r₂ - r₁) * 2 ^ r₁ := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    have ha2' : a₂ = (k₂ * 2 ^ (r₂ - r₁)) * 2 ^ r₁ := by rw [h2.1, hpow, mul_assoc]
    have hlt1' : k₁ < k₂ * 2 ^ (r₂ - r₁) := by
      nlinarith [h1.1, ha2', pow_pos (by decide : 0 < 2) r₁]
    have hlt2' : k₂ * 2 ^ (r₂ - r₁) < k₁ + 1 := by
      nlinarith [h1.2, ha2', pow_pos (by decide : 0 < 2) r₁]
    omega
  · have hpow : 2 ^ r₁ = 2 ^ (r₁ - r₂) * 2 ^ r₂ := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    have hb1' : b₁ = ((k₁ + 1) * 2 ^ (r₁ - r₂)) * 2 ^ r₂ := by rw [h1.2, hpow, mul_assoc]
    have h1' : k₂ < (k₁ + 1) * 2 ^ (r₁ - r₂) := by
      nlinarith [h2.1, hb1', pow_pos (by decide : 0 < 2) r₂]
    have h2' : (k₁ + 1) * 2 ^ (r₁ - r₂) < k₂ + 1 := by
      nlinarith [h2.2, hb1', pow_pos (by decide : 0 < 2) r₂]
    omega

private lemma dyadic_denom_le_of_int_sub {a b : ℤ} {N n : ℕ} {k : ℤ}
    (ha : (a : ℚ) / (2 ^ N : ℚ) = (k : ℚ) / (2 ^ n : ℚ))
    (hb : (b : ℚ) / (2 ^ N : ℚ) = ((k + 1 : ℤ) : ℚ) / (2 ^ n : ℚ)) :
    n ≤ N ∧ ∃ m : ℤ, a = m * 2 ^ (N - n) ∧ b = (m + 1) * 2 ^ (N - n) := by
  have h2N : (2 ^ N : ℚ) ≠ 0 := by positivity
  have h2n : (2 ^ n : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) * 2 ^ n = k * 2 ^ N := (div_eq_div_iff h2N h2n).mp ha
  have hb' : (b : ℚ) * 2 ^ n = ((k + 1 : ℤ) : ℚ) * 2 ^ N := (div_eq_div_iff h2N h2n).mp hb
  have hdiff : ((b - a : ℤ) : ℚ) * 2 ^ n = (2 ^ N : ℚ) := by
    push_cast at ha' hb' ⊢
    linear_combination hb' - ha'
  have hdiffZ : (b - a) * (2 ^ n : ℤ) = (2 ^ N : ℤ) := by exact_mod_cast hdiff
  have hnle : n ≤ N := by
    by_contra hlt
    have hgt : N < n := Nat.lt_of_not_ge hlt
    have hpow : (2 ^ n : ℤ) = 2 ^ (n - N) * (2 ^ N : ℤ) := by
      rw [← pow_add, Nat.sub_add_cancel hgt.le]
    rw [hpow, ← mul_assoc] at hdiffZ
    have hone : (b - a) * (2 ^ (n - N) : ℤ) = 1 :=
      mul_right_cancel₀ (by positivity : (2 ^ N : ℤ) ≠ 0) (by simpa using hdiffZ)
    have htwo_dvd : (2 : ℤ) ∣ 1 := by
      have hn1 : 1 ≤ n - N := by omega
      have h2d : (2 : ℤ) ∣ (2 ^ (n - N) : ℤ) := dvd_pow_self 2 (by omega)
      exact hone ▸ dvd_mul_of_dvd_right h2d (b - a)
    norm_num at htwo_dvd
  refine ⟨hnle, k, ?_, ?_⟩
  · have haZ : a * (2 ^ n : ℤ) = k * (2 ^ N : ℤ) := by exact_mod_cast ha'
    have hpow : (2 ^ N : ℤ) = 2 ^ (N - n) * (2 ^ n : ℤ) := by
      rw [← pow_add, Nat.sub_add_cancel hnle]
    rw [hpow, ← mul_assoc] at haZ
    exact mul_right_cancel₀ (by positivity : (2 ^ n : ℤ) ≠ 0) haZ
  · have hbZ : b * (2 ^ n : ℤ) = (k + 1) * (2 ^ N : ℤ) := by exact_mod_cast hb'
    have hpow : (2 ^ N : ℤ) = 2 ^ (N - n) * (2 ^ n : ℤ) := by
      rw [← pow_add, Nat.sub_add_cancel hnle]
    rw [hpow, ← mul_assoc] at hbZ
    exact mul_right_cancel₀ (by positivity : (2 ^ n : ℤ) ≠ 0) hbZ

private lemma dyadic_interval_nat_of_step_le {n : ℕ} {i₁ i₂ : ℕ}
    (hstep : ∃ j ≤ n, ∃ k : ℕ, k < 2 ^ j ∧
      i₁ = k * 2 ^ (n - j) ∧ i₂ = (k + 1) * 2 ^ (n - j)) :
    ∃ r ≤ n, ∃ k : ℕ, i₁ = k * 2 ^ r ∧ i₂ = (k + 1) * 2 ^ r := by
  rcases hstep with ⟨j, hj, k, _, hi1, hi2⟩
  exact ⟨n - j, Nat.sub_le n j, k, hi1, hi2⟩

end DyadicArithmetic

section DyadicFiniteGraph

/-- The finite dyadic graph $D_n = \bigcup_{j=0}^n P_j$ on `Fin (2 ^ n + 1)`, where vertex `i`
represents `i / 2 ^ n` and `P_j` joins consecutive multiples of `2 ^ (n - j)`. -/
def dyadicFiniteGraph (n : ℕ) : SimpleGraph (Fin (2 ^ n + 1)) where
  Adj u v := ∃ j ≤ n, ∃ k : ℕ, k < 2 ^ j ∧
    ((u.val = k * 2 ^ (n - j) ∧ v.val = (k + 1) * 2 ^ (n - j)) ∨
     (v.val = k * 2 ^ (n - j) ∧ u.val = (k + 1) * 2 ^ (n - j)))
  symm := ⟨by
    rintro u v ⟨j, hj, k, hk, h | h⟩
    · exact ⟨j, hj, k, hk, Or.inr h⟩
    · exact ⟨j, hj, k, hk, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨j, _, k, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · have hpos : 0 < 2 ^ (n - j) := pow_pos (by decide) _
      nlinarith⟩

/-- Definitional characterization of adjacency in `dyadicFiniteGraph n`. -/
theorem dyadicFiniteGraph_adj_iff (n : ℕ) {u v : Fin (2 ^ n + 1)} :
    (dyadicFiniteGraph n).Adj u v ↔
      ∃ j ≤ n, ∃ k : ℕ, k < 2 ^ j ∧
        ((u.val = k * 2 ^ (n - j) ∧ v.val = (k + 1) * 2 ^ (n - j)) ∨
         (v.val = k * 2 ^ (n - j) ∧ u.val = (k + 1) * 2 ^ (n - j))) := by
  rfl

/-- Every consecutive pair `k, k + 1` in $P_n$ is adjacent in `dyadicFiniteGraph n`. -/
theorem dyadicFiniteGraph_adj_succ (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    (dyadicFiniteGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  rw [dyadicFiniteGraph_adj_iff]
  exact ⟨n, le_rfl, k, hk, Or.inl (by simp)⟩

/-- If `u, v : Fin (2 ^ n + 1)` are adjacent in `dyadicFiniteGraph n`, their natural indices form
a dyadic step `(k * 2 ^ r, (k + 1) * 2 ^ r)` with `r ≤ n`. -/
theorem dyadicFiniteGraph_adj_step {n : ℕ} {u v : Fin (2 ^ n + 1)}
    (h : (dyadicFiniteGraph n).Adj u v) :
    ∃ r ≤ n, ∃ k : ℕ,
      (u.val = k * 2 ^ r ∧ v.val = (k + 1) * 2 ^ r) ∨
      (v.val = k * 2 ^ r ∧ u.val = (k + 1) * 2 ^ r) := by
  rw [dyadicFiniteGraph_adj_iff] at h
  rcases h with ⟨j, hj, k, _, h | h⟩
  · exact ⟨n - j, Nat.sub_le n j, k, Or.inl h⟩
  · exact ⟨n - j, Nat.sub_le n j, k, Or.inr h⟩

/-- The finite dyadic graph `dyadicFiniteGraph n` has non-crossing edges in the canonical
linear vertex ordering `0 < 1 < ... < 2 ^ n`. -/
theorem dyadicFiniteGraph_hasNoncrossingEdges (n : ℕ) :
    (dyadicFiniteGraph n).HasNoncrossingEdges := by
  rw [SimpleGraph.hasNoncrossingEdges_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  have hik_lt : i.val < k.val := Fin.lt_def.mp (hij.trans hjk)
  have hjl_lt : j.val < l.val := Fin.lt_def.mp (hjk.trans hkl)
  rcases dyadicFiniteGraph_adj_step hik with ⟨r₁, _, k₁, h1 | h1⟩
  · rcases dyadicFiniteGraph_adj_step hjl with ⟨r₂, _, k₂, h2 | h2⟩
    · exact dyadic_intervals_not_crossing h1 h2
        ⟨Fin.lt_def.mp hij, Fin.lt_def.mp hjk, Fin.lt_def.mp hkl⟩
    · have hpos : 0 < 2 ^ r₂ := pow_pos (by decide) _
      nlinarith
  · have hpos : 0 < 2 ^ r₁ := pow_pos (by decide) _
    nlinarith

/-- Every finite dyadic graph `dyadicFiniteGraph n` is outerplanar. -/
theorem dyadicFiniteGraph_isOuterplanar (n : ℕ) :
    (dyadicFiniteGraph n).IsOuterplanar :=
  (dyadicFiniteGraph_hasNoncrossingEdges n).isOuterplanar

/-- By Kündgen–Pelsmajer, `dyadicFiniteGraph n` has a square-free `12`-coloring. -/
theorem dyadicFiniteGraph_hasSquareFreeColoring_twelve (n : ℕ) :
    (dyadicFiniteGraph n).HasSquareFreeColoring 12 :=
  (dyadicFiniteGraph_isOuterplanar n).hasSquareFreeColoring_twelve

end DyadicFiniteGraph

section DyadicGraph

/-- Dyadic rationals in the unit interval $[0, 1] \cap \mathbb{Z}[1 / 2]$. -/
abbrev DyadicUnit : Type :=
  {q : ℚ // ∃ n k : ℕ, k ≤ 2 ^ n ∧ q = (k : ℚ) / (2 ^ n : ℚ)}

/-- Canonical embedding of vertex `i : Fin (2 ^ n + 1)` of $D_n$ as the dyadic rational
`i / 2 ^ n` in `DyadicUnit`. -/
def dyadicUnitVal (n : ℕ) (i : Fin (2 ^ n + 1)) : DyadicUnit :=
  ⟨(i.val : ℚ) / (2 ^ n : ℚ), n, i.val, by omega, rfl⟩

/-- Unapplied definitional equation for `dyadicUnitVal`. -/
theorem dyadicUnitVal_def (n : ℕ) :
    dyadicUnitVal n = fun i : Fin (2 ^ n + 1) ↦
      (⟨(i.val : ℚ) / (2 ^ n : ℚ), n, i.val, by omega, rfl⟩ : DyadicUnit) := by
  rfl

@[simp, grind =]
theorem dyadicUnitVal_val (n : ℕ) (i : Fin (2 ^ n + 1)) :
    (dyadicUnitVal n i).1 = (i.val : ℚ) / (2 ^ n : ℚ) := by
  rfl

/-- `dyadicUnitVal n` is injective for every `n`. -/
theorem dyadicUnitVal_injective (n : ℕ) : Function.Injective (dyadicUnitVal n) := by
  intro i j hij
  have hq : (i.val : ℚ) / (2 ^ n : ℚ) = (j.val : ℚ) / (2 ^ n : ℚ) := congrArg Subtype.val hij
  have h2n : (2 ^ n : ℚ) ≠ 0 := by positivity
  have hi : (i.val : ℚ) = (j.val : ℚ) := (div_eq_div_iff h2n h2n).mp hq |> fun h ↦
    mul_right_cancel₀ h2n h
  exact Fin.ext (by exact_mod_cast hi)

/-- The countable infinite dyadic graph $D = \bigcup_{n \ge 0} D_n$ on `DyadicUnit`. -/
def dyadicGraph : SimpleGraph DyadicUnit where
  Adj u v := ∃ n k : ℕ, k < 2 ^ n ∧
    ((u.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ v.1 = ((k + 1 : ℕ) : ℚ) / (2 ^ n : ℚ)) ∨
     (v.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ u.1 = ((k + 1 : ℕ) : ℚ) / (2 ^ n : ℚ)))
  symm := ⟨by
    rintro u v ⟨n, k, hk, h | h⟩
    · exact ⟨n, k, hk, Or.inr h⟩
    · exact ⟨n, k, hk, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨n, k, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · have hlt : (k : ℚ) / (2 ^ n : ℚ) < ((k + 1 : ℕ) : ℚ) / (2 ^ n : ℚ) :=
        div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
      linarith⟩

/-- Characterization of adjacency in `dyadicGraph`. -/
theorem dyadicGraph_adj_iff {u v : DyadicUnit} :
    dyadicGraph.Adj u v ↔
      ∃ n k : ℕ, k < 2 ^ n ∧
        ((u.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ v.1 = ((k + 1 : ℕ) : ℚ) / (2 ^ n : ℚ)) ∨
         (v.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ u.1 = ((k + 1 : ℕ) : ℚ) / (2 ^ n : ℚ))) := by
  rfl

/-- Canonical graph embedding from `dyadicFiniteGraph n` into `dyadicGraph`. -/
def dyadicFiniteToDyadicHom (n : ℕ) : dyadicFiniteGraph n →g dyadicGraph where
  toFun := dyadicUnitVal n
  map_rel' := by
    intro u v h
    rw [dyadicFiniteGraph_adj_iff] at h
    rcases h with ⟨j, hj, k, hk, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · refine ⟨j, k, hk, Or.inl ?_⟩
      have h2j : (2 ^ j : ℚ) ≠ 0 := by positivity
      have h2n : (2 ^ n : ℚ) ≠ 0 := by positivity
      have hpow : (2 ^ (n - j) : ℚ) * (2 ^ j : ℚ) = (2 ^ n : ℚ) := by
        norm_cast; rw [← pow_add, Nat.sub_add_cancel hj]
      have hdiv_eq : ∀ m : ℕ,
          ((m * 2 ^ (n - j) : ℕ) : ℚ) / (2 ^ n : ℚ) = (m : ℚ) / (2 ^ j : ℚ) := fun m ↦ by
        rw [div_eq_div_iff h2n h2j]
        push_cast
        linear_combination (m : ℚ) * hpow
      rw [dyadicUnitVal_val, dyadicUnitVal_val, hu, hv, hdiv_eq k, hdiv_eq (k + 1)]
      exact ⟨rfl, rfl⟩
    · refine ⟨j, k, hk, Or.inr ?_⟩
      have h2j : (2 ^ j : ℚ) ≠ 0 := by positivity
      have h2n : (2 ^ n : ℚ) ≠ 0 := by positivity
      have hpow : (2 ^ (n - j) : ℚ) * (2 ^ j : ℚ) = (2 ^ n : ℚ) := by
        norm_cast; rw [← pow_add, Nat.sub_add_cancel hj]
      have hdiv_eq : ∀ m : ℕ,
          ((m * 2 ^ (n - j) : ℕ) : ℚ) / (2 ^ n : ℚ) = (m : ℚ) / (2 ^ j : ℚ) := fun m ↦ by
        rw [div_eq_div_iff h2n h2j]
        push_cast
        linear_combination (m : ℚ) * hpow
      rw [dyadicUnitVal_val, dyadicUnitVal_val, hu, hv, hdiv_eq (k + 1), hdiv_eq k]
      exact ⟨rfl, rfl⟩

/-- Lifting any finite subset of `DyadicUnit` into `dyadicUnitVal N` for a common exponent `N`,
giving an injective graph homomorphism into `dyadicFiniteGraph N`. -/
private lemma dyadicGraph_induce_hasSquareFreeColoring_twelve (S : Finset DyadicUnit) :
    (dyadicGraph.induce (S : Set DyadicUnit)).HasSquareFreeColoring 12 := by
  classical
  let expOf : DyadicUnit → ℕ := fun q ↦ q.2.choose
  have hexpOf : ∀ q : DyadicUnit, ∃ k : ℕ, k ≤ 2 ^ expOf q ∧ q.1 = (k : ℚ) / (2 ^ expOf q : ℚ) :=
    fun q ↦ q.2.choose_spec
  let N : ℕ := S.sup expOf
  have hmem : ∀ q ∈ S, ∃ i : Fin (2 ^ N + 1), dyadicUnitVal N i = q := by
    intro q hq
    obtain ⟨k, hk, hqk⟩ := hexpOf q
    have hle : expOf q ≤ N := Finset.le_sup (f := expOf) hq
    let iVal : ℕ := k * 2 ^ (N - expOf q)
    have hi_le : iVal ≤ 2 ^ N := by
      have hpow : 2 ^ N = 2 ^ expOf q * 2 ^ (N - expOf q) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow]
      exact Nat.mul_le_mul_right _ hk
    refine ⟨⟨iVal, Nat.lt_succ_of_le hi_le⟩, Subtype.ext ?_⟩
    rw [dyadicUnitVal_val, hqk]
    have h2e : (2 ^ expOf q : ℚ) ≠ 0 := by positivity
    have h2N : (2 ^ N : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff h2N h2e]
    have hpow : (2 ^ N : ℚ) = (2 ^ expOf q : ℚ) * (2 ^ (N - expOf q) : ℚ) := by
      norm_cast; rw [← pow_add, Nat.add_sub_cancel' hle]
    dsimp [iVal]
    push_cast
    linear_combination (k : ℚ) * hpow.symm
  let f : ↑(S : Set DyadicUnit) → Fin (2 ^ N + 1) := fun q ↦ (hmem q.1 q.2).choose
  have hf_val : ∀ q : ↑(S : Set DyadicUnit), dyadicUnitVal N (f q) = q.1 :=
    fun q ↦ (hmem q.1 q.2).choose_spec
  have hf_inj : Function.Injective f := fun q₁ q₂ heq ↦
    Subtype.ext (by rw [← hf_val q₁, ← hf_val q₂, heq])
  have hf_rel : ∀ {q₁ q₂ : ↑(S : Set DyadicUnit)},
      (dyadicGraph.induce (S : Set DyadicUnit)).Adj q₁ q₂ →
        (dyadicFiniteGraph N).Adj (f q₁) (f q₂) := by
    intro q₁ q₂ hrel
    change dyadicGraph.Adj q₁.1 q₂.1 at hrel
    rw [dyadicGraph_adj_iff] at hrel
    rcases hrel with ⟨j, k, hk, ⟨hq1, hq2⟩ | ⟨hq2, hq1⟩⟩
    · have hq1' : ((f q₁).val : ℚ) / (2 ^ N : ℚ) = (k : ℚ) / (2 ^ j : ℚ) := by
        simpa [dyadicUnitVal_val] using (congrArg Subtype.val (hf_val q₁)).trans hq1
      have hq2' : ((f q₂).val : ℚ) / (2 ^ N : ℚ) = ((k + 1 : ℕ) : ℚ) / (2 ^ j : ℚ) := by
        simpa [dyadicUnitVal_val] using (congrArg Subtype.val (hf_val q₂)).trans hq2
      obtain ⟨hjN, m, hm1, hm2⟩ := dyadic_denom_le_of_int_sub (a := (f q₁).val)
        (b := (f q₂).val) (k := (k : ℤ)) (by simpa using hq1') (by simpa using hq2')
      have hm_eq : m = k := by
        have h2j : (2 ^ j : ℚ) ≠ 0 := by positivity
        have h2N : (2 ^ N : ℚ) ≠ 0 := by positivity
        have hpow : (2 ^ N : ℚ) = (2 ^ (N - j) : ℚ) * (2 ^ j : ℚ) := by
          norm_cast; rw [← pow_add, Nat.sub_add_cancel hjN]
        have hmk : (m : ℚ) = k := by
          rw [div_eq_div_iff h2N h2j] at hq1'
          have hmQ : ((f q₁).val : ℚ) = (m : ℚ) * (2 ^ (N - j) : ℚ) := by exact_mod_cast hm1
          rw [hmQ, hpow] at hq1'
          have hpos1 : (2 ^ (N - j) : ℚ) ≠ 0 := by positivity
          have hpos2 : (2 ^ j : ℚ) ≠ 0 := by positivity
          have hmul : (m : ℚ) * ((2 ^ (N - j) : ℚ) * (2 ^ j : ℚ)) =
              (k : ℚ) * ((2 ^ (N - j) : ℚ) * (2 ^ j : ℚ)) := by linarith [hq1']
          exact mul_right_cancel₀ (mul_ne_zero hpos1 hpos2) hmul
        exact_mod_cast hmk
      rw [hm_eq] at hm1 hm2
      rw [dyadicFiniteGraph_adj_iff]
      exact ⟨j, hjN, k, hk, Or.inl ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩⟩
    · have hq2' : ((f q₂).val : ℚ) / (2 ^ N : ℚ) = (k : ℚ) / (2 ^ j : ℚ) := by
        simpa [dyadicUnitVal_val] using (congrArg Subtype.val (hf_val q₂)).trans hq2
      have hq1' : ((f q₁).val : ℚ) / (2 ^ N : ℚ) = ((k + 1 : ℕ) : ℚ) / (2 ^ j : ℚ) := by
        simpa [dyadicUnitVal_val] using (congrArg Subtype.val (hf_val q₁)).trans hq1
      obtain ⟨hjN, m, hm2, hm1⟩ := dyadic_denom_le_of_int_sub (a := (f q₂).val)
        (b := (f q₁).val) (k := (k : ℤ)) (by simpa using hq2') (by simpa using hq1')
      have hm_eq : m = k := by
        have h2j : (2 ^ j : ℚ) ≠ 0 := by positivity
        have h2N : (2 ^ N : ℚ) ≠ 0 := by positivity
        have hpow : (2 ^ N : ℚ) = (2 ^ (N - j) : ℚ) * (2 ^ j : ℚ) := by
          norm_cast; rw [← pow_add, Nat.sub_add_cancel hjN]
        have hmk : (m : ℚ) = k := by
          rw [div_eq_div_iff h2N h2j] at hq2'
          have hmQ : ((f q₂).val : ℚ) = (m : ℚ) * (2 ^ (N - j) : ℚ) := by exact_mod_cast hm2
          rw [hmQ, hpow] at hq2'
          have hpos1 : (2 ^ (N - j) : ℚ) ≠ 0 := by positivity
          have hpos2 : (2 ^ j : ℚ) ≠ 0 := by positivity
          have hmul : (m : ℚ) * ((2 ^ (N - j) : ℚ) * (2 ^ j : ℚ)) =
              (k : ℚ) * ((2 ^ (N - j) : ℚ) * (2 ^ j : ℚ)) := by linarith [hq2']
          exact mul_right_cancel₀ (mul_ne_zero hpos1 hpos2) hmul
        exact_mod_cast hmk
      rw [hm_eq] at hm2 hm1
      rw [dyadicFiniteGraph_adj_iff]
      exact ⟨j, hjN, k, hk, Or.inr ⟨by exact_mod_cast hm2, by exact_mod_cast hm1⟩⟩
  obtain ⟨c, hc⟩ := SimpleGraph.hasSquareFreeColoring_iff.mp
    (dyadicFiniteGraph_hasSquareFreeColoring_twelve N)
  exact SimpleGraph.hasSquareFreeColoring_iff.mpr ⟨c ∘ f, hc.comp_of_hom ⟨f, hf_rel⟩ hf_inj⟩

/-- By compactness and outerplanarity of each $D_n$, the infinite dyadic graph `dyadicGraph`
admits a square-free `12`-coloring. -/
theorem dyadicGraph_hasSquareFreeColoring_twelve : dyadicGraph.HasSquareFreeColoring 12 :=
  SimpleGraph.hasSquareFreeColoring_of_forall_finite_induce
    dyadicGraph_induce_hasSquareFreeColoring_twelve

end DyadicGraph

section DyadicLineGraph

/-- All dyadic rationals $\mathbb{Z}[1 / 2] \subseteq \mathbb{Q}$. -/
abbrev DyadicReal : Type :=
  {q : ℚ // ∃ n : ℕ, ∃ k : ℤ, q = (k : ℚ) / (2 ^ n : ℚ)}

/-- Canonical integer point `(m : ℚ)` inside `DyadicReal`. -/
def dyadicRealOfInt (m : ℤ) : DyadicReal :=
  ⟨(m : ℚ), 0, m, by simp⟩

@[simp, grind =]
theorem dyadicRealOfInt_val (m : ℤ) : (dyadicRealOfInt m).1 = (m : ℚ) := by
  rfl

/-- The countable union graph on `DyadicReal` formed by inserting a shifted copy of $D$ on every
unit interval `[m, m + 1]` (`m : ℤ`). -/
def dyadicLineGraph : SimpleGraph DyadicReal where
  Adj u v := ∃ n : ℕ, ∃ k : ℤ,
    ((u.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ v.1 = ((k + 1 : ℤ) : ℚ) / (2 ^ n : ℚ)) ∨
     (v.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ u.1 = ((k + 1 : ℤ) : ℚ) / (2 ^ n : ℚ)))
  symm := ⟨by
    rintro u v ⟨n, k, h | h⟩
    · exact ⟨n, k, Or.inr h⟩
    · exact ⟨n, k, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨n, k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · have hlt : (k : ℚ) / (2 ^ n : ℚ) < ((k + 1 : ℤ) : ℚ) / (2 ^ n : ℚ) :=
        div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
      linarith⟩

/-- Characterization of adjacency in `dyadicLineGraph`. -/
theorem dyadicLineGraph_adj_iff {u v : DyadicReal} :
    dyadicLineGraph.Adj u v ↔
      ∃ n : ℕ, ∃ k : ℤ,
        ((u.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ v.1 = ((k + 1 : ℤ) : ℚ) / (2 ^ n : ℚ)) ∨
         (v.1 = (k : ℚ) / (2 ^ n : ℚ) ∧ u.1 = ((k + 1 : ℤ) : ℚ) / (2 ^ n : ℚ))) := by
  rfl

/-- Finite interval dyadic graph on `Fin (M + 1)` with all dyadic steps of size `2 ^ r`
(`r ≤ N`). -/
private def dyadicGridGraph (M N : ℕ) : SimpleGraph (Fin (M + 1)) where
  Adj u v := ∃ r ≤ N, ∃ k : ℕ,
    (u.val = k * 2 ^ r ∧ v.val = (k + 1) * 2 ^ r) ∨
    (v.val = k * 2 ^ r ∧ u.val = (k + 1) * 2 ^ r)
  symm := ⟨by
    rintro u v ⟨r, hr, k, h | h⟩
    · exact ⟨r, hr, k, Or.inr h⟩
    · exact ⟨r, hr, k, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨r, _, k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · have hpos : 0 < 2 ^ r := pow_pos (by decide) _
      nlinarith⟩

private lemma dyadicGridGraph_hasNoncrossingEdges (M N : ℕ) :
    (dyadicGridGraph M N).HasNoncrossingEdges := by
  rw [SimpleGraph.hasNoncrossingEdges_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  have hik_lt : i.val < k.val := Fin.lt_def.mp (hij.trans hjk)
  have hjl_lt : j.val < l.val := Fin.lt_def.mp (hjk.trans hkl)
  rcases hik with ⟨r₁, _, k₁, h1 | h1⟩
  · rcases hjl with ⟨r₂, _, k₂, h2 | h2⟩
    · exact dyadic_intervals_not_crossing h1 h2
        ⟨Fin.lt_def.mp hij, Fin.lt_def.mp hjk, Fin.lt_def.mp hkl⟩
    · have hpos : 0 < 2 ^ r₂ := pow_pos (by decide) _
      nlinarith
  · have hpos : 0 < 2 ^ r₁ := pow_pos (by decide) _
    nlinarith

private lemma dyadicLineGraph_induce_hasSquareFreeColoring_twelve (S : Finset DyadicReal) :
    (dyadicLineGraph.induce (S : Set DyadicReal)).HasSquareFreeColoring 12 := by
  classical
  let expOf : DyadicReal → ℕ := fun q ↦ q.2.choose
  have hexpOf : ∀ q : DyadicReal, ∃ k : ℤ, q.1 = (k : ℚ) / (2 ^ expOf q : ℚ) :=
    fun q ↦ q.2.choose_spec
  let N : ℕ := S.sup expOf
  let numOf : DyadicReal → ℤ := fun q ↦ (hexpOf q).choose * (2 ^ (N - expOf q) : ℤ)
  have hnumOf : ∀ q ∈ S, q.1 = (numOf q : ℚ) / (2 ^ N : ℚ) := by
    intro q hq
    have hle : expOf q ≤ N := Finset.le_sup (f := expOf) hq
    have hqk := (hexpOf q).choose_spec
    have h2e : (2 ^ expOf q : ℚ) ≠ 0 := by positivity
    have h2N : (2 ^ N : ℚ) ≠ 0 := by positivity
    rw [hqk, div_eq_div_iff h2e h2N]
    have hpow : (2 ^ N : ℚ) = (2 ^ expOf q : ℚ) * (2 ^ (N - expOf q) : ℚ) := by
      norm_cast; rw [← pow_add, Nat.add_sub_cancel' hle]
    dsimp [numOf]
    push_cast
    linear_combination ((hexpOf q).choose : ℚ) * hpow
  by_cases hS : S.Nonempty
  · let lo : ℤ := S.inf' hS numOf
    let hi : ℤ := S.sup' hS numOf
    let rem : ℤ := lo % (2 ^ N : ℤ)
    let base : ℤ := lo - rem
    have hbase_le : base ≤ lo := by
      have hpos : (0 : ℤ) < 2 ^ N := by positivity
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg lo hpos.ne'
      omega
    have hbase_dvd : (2 ^ N : ℤ) ∣ base := by
      have hdiv : lo = (2 ^ N : ℤ) * (lo / (2 ^ N : ℤ)) + lo % (2 ^ N : ℤ) :=
        (Int.mul_ediv_add_emod lo (2 ^ N)).symm
      refine ⟨lo / (2 ^ N : ℤ), ?_⟩
      dsimp [base, rem]
      omega
    let M : ℕ := (hi - base).toNat
    let f : ↑(S : Set DyadicReal) → Fin (M + 1) := fun q ↦
      ⟨(numOf q.1 - base).toNat, by
        have hlo_q : lo ≤ numOf q.1 := Finset.inf'_le numOf q.2
        have hhi_q : numOf q.1 ≤ hi := Finset.le_sup' numOf q.2
        omega⟩
    have hf_inj : Function.Injective f := fun q₁ q₂ heq ↦ by
      have hq1_le : base ≤ numOf q₁.1 := hbase_le.trans (Finset.inf'_le numOf q₁.2)
      have hq2_le : base ≤ numOf q₂.1 := hbase_le.trans (Finset.inf'_le numOf q₂.2)
      have hval : (numOf q₁.1 - base).toNat = (numOf q₂.1 - base).toNat :=
        congrArg Fin.val heq
      have hnum_eq : numOf q₁.1 = numOf q₂.1 := by omega
      exact Subtype.ext (Subtype.ext (by rw [hnumOf q₁.1 q₁.2, hnumOf q₂.1 q₂.2, hnum_eq]))
    obtain ⟨b0, hb0⟩ := hbase_dvd
    have hf_rel : ∀ {q₁ q₂ : ↑(S : Set DyadicReal)},
        (dyadicLineGraph.induce (S : Set DyadicReal)).Adj q₁ q₂ →
          (dyadicGridGraph M N).Adj (f q₁) (f q₂) := by
      intro q₁ q₂ hrel
      change dyadicLineGraph.Adj q₁.1 q₂.1 at hrel
      rw [dyadicLineGraph_adj_iff] at hrel
      rcases hrel with ⟨j, k, ⟨hq1, hq2⟩ | ⟨hq2, hq1⟩⟩
      · have hq1' : (numOf q₁.1 : ℚ) / (2 ^ N : ℚ) = (k : ℚ) / (2 ^ j : ℚ) :=
          (hnumOf q₁.1 q₁.2).symm.trans hq1
        have hq2' : (numOf q₂.1 : ℚ) / (2 ^ N : ℚ) = ((k + 1 : ℤ) : ℚ) / (2 ^ j : ℚ) :=
          (hnumOf q₂.1 q₂.2).symm.trans hq2
        obtain ⟨hjN, m, hm1, hm2⟩ := dyadic_denom_le_of_int_sub hq1' hq2'
        have hpow : (2 ^ N : ℤ) = 2 ^ j * (2 ^ (N - j) : ℤ) := by
          rw [← pow_add, Nat.add_sub_cancel' hjN]
        have hsub_dvd : base = (b0 * 2 ^ j) * (2 ^ (N - j) : ℤ) := by
          rw [hb0, hpow]; ring
        let c : ℤ := m - b0 * 2 ^ j
        have hq1_le : base ≤ numOf q₁.1 := hbase_le.trans (Finset.inf'_le numOf q₁.2)
        have hq2_le : base ≤ numOf q₂.1 := hbase_le.trans (Finset.inf'_le numOf q₂.2)
        have hc_nn : 0 ≤ c := by
          have hpos : (0 : ℤ) < 2 ^ (N - j) := by positivity
          have : (0 : ℤ) ≤ c * 2 ^ (N - j) := by
            have : c * 2 ^ (N - j) = numOf q₁.1 - base := by
              dsimp [c]; rw [hm1, hsub_dvd]; ring
            linarith
          exact nonneg_of_mul_nonneg_left this hpos
        refine ⟨N - j, Nat.sub_le N j, c.toNat, Or.inl ⟨?_, ?_⟩⟩
        · have h1 : ((f q₁).val : ℤ) = c * (2 ^ (N - j) : ℤ) := by
            dsimp [f, c]
            rw [Int.toNat_of_nonneg (by omega), hm1, hsub_dvd]
            ring
          zify; rw [Int.toNat_of_nonneg hc_nn]; exact h1
        · have h2 : ((f q₂).val : ℤ) = (c + 1) * (2 ^ (N - j) : ℤ) := by
            dsimp [f, c]
            rw [Int.toNat_of_nonneg (by omega), hm2, hsub_dvd]
            ring
          zify; rw [Int.toNat_of_nonneg hc_nn]; exact h2
      · have hq2' : (numOf q₂.1 : ℚ) / (2 ^ N : ℚ) = (k : ℚ) / (2 ^ j : ℚ) :=
          (hnumOf q₂.1 q₂.2).symm.trans hq2
        have hq1' : (numOf q₁.1 : ℚ) / (2 ^ N : ℚ) = ((k + 1 : ℤ) : ℚ) / (2 ^ j : ℚ) :=
          (hnumOf q₁.1 q₁.2).symm.trans hq1
        obtain ⟨hjN, m, hm2, hm1⟩ := dyadic_denom_le_of_int_sub hq2' hq1'
        have hpow : (2 ^ N : ℤ) = 2 ^ j * (2 ^ (N - j) : ℤ) := by
          rw [← pow_add, Nat.add_sub_cancel' hjN]
        have hsub_dvd : base = (b0 * 2 ^ j) * (2 ^ (N - j) : ℤ) := by
          rw [hb0, hpow]; ring
        let c : ℤ := m - b0 * 2 ^ j
        have hq1_le : base ≤ numOf q₁.1 := hbase_le.trans (Finset.inf'_le numOf q₁.2)
        have hq2_le : base ≤ numOf q₂.1 := hbase_le.trans (Finset.inf'_le numOf q₂.2)
        have hc_nn : 0 ≤ c := by
          have hpos : (0 : ℤ) < 2 ^ (N - j) := by positivity
          have : (0 : ℤ) ≤ c * 2 ^ (N - j) := by
            have : c * 2 ^ (N - j) = numOf q₂.1 - base := by
              dsimp [c]; rw [hm2, hsub_dvd]; ring
            linarith
          exact nonneg_of_mul_nonneg_left this hpos
        refine ⟨N - j, Nat.sub_le N j, c.toNat, Or.inr ⟨?_, ?_⟩⟩
        · have h2 : ((f q₂).val : ℤ) = c * (2 ^ (N - j) : ℤ) := by
            dsimp [f, c]
            rw [Int.toNat_of_nonneg (by omega), hm2, hsub_dvd]
            ring
          zify; rw [Int.toNat_of_nonneg hc_nn]; exact h2
        · have h1 : ((f q₁).val : ℤ) = (c + 1) * (2 ^ (N - j) : ℤ) := by
            dsimp [f, c]
            rw [Int.toNat_of_nonneg (by omega), hm1, hsub_dvd]
            ring
          zify; rw [Int.toNat_of_nonneg hc_nn]; exact h1
    have houter : (dyadicGridGraph M N).IsOuterplanar :=
      (dyadicGridGraph_hasNoncrossingEdges M N).isOuterplanar
    obtain ⟨col, hcol⟩ := SimpleGraph.hasSquareFreeColoring_iff.mp
      houter.hasSquareFreeColoring_twelve
    exact SimpleGraph.hasSquareFreeColoring_iff.mpr
      ⟨col ∘ f, hcol.comp_of_hom ⟨f, hf_rel⟩ hf_inj⟩
  · refine SimpleGraph.hasSquareFreeColoring_iff.mpr ⟨fun _ ↦ 0, ?_⟩
    rw [SimpleGraph.isSquareFreeColoring_iff]
    intro q₁ _ _ _
    exact (hS ⟨q₁.1, q₁.2⟩).elim

/-- By compactness and Kündgen–Pelsmajer on finite non-crossing interval graphs, the bi-infinite
dyadic graph `dyadicLineGraph` admits a square-free `12`-coloring. -/
theorem dyadicLineGraph_hasSquareFreeColoring_twelve :
    dyadicLineGraph.HasSquareFreeColoring 12 :=
  SimpleGraph.hasSquareFreeColoring_of_forall_finite_induce
    dyadicLineGraph_induce_hasSquareFreeColoring_twelve

end DyadicLineGraph

end Papers.arxiv_2209_08507
