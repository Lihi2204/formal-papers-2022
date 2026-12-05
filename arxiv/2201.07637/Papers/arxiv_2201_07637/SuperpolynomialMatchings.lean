module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Balko, Marian Poljak, "On
   off-diagonal ordered Ramsey numbers of nested matchings", arXiv:2201.07637,
   https://arxiv.org/abs/2201.07637, DOI: https://doi.org/10.1016/j.disc.2022.113223. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderedGraph.NestedMatching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Superpolynomial Diagonal Ordered Ramsey Numbers of Ordered Matchings

Formalization of Theorem  and Problem  from
Balko and Poljak, *On off-diagonal ordered Ramsey numbers of nested matchings*, `arXiv:2201.07637`
(`main.tex`, lines 110–155), proved under standard Lean axioms.

## Main declarations

- **Ordered matchings**: `IsOrderedMatching`, `isOrderedMatching_def`, `isOrderedMatching_iff`,
  `isOrderedMatching_iff_degree_le_one`, `isOrderedMatching_bot`, `IsOrderedMatching.mono`,
  `isOrderedMatching_nestedMatchingGraph`.
- **Lexicographic graph powers**: `lexDigit`, `lexDigit_def`, `val_lexDigit`, `exists_lexDigit_ne`,
  `firstDiff`, `firstDiff_def`, `lexDigit_firstDiff_ne`, `lexDigit_eq_of_lt_firstDiff`,
  `firstDiff_symm`, `lexPowerGraph`, `lexPowerGraph_def`, `lexPowerGraph_adj`,
  `lexPowerGraph_adj_iff_firstDiff`, `compl_lexPowerGraph`.
- **Main theorem & problem**:
  `exists_orderedMatching_superpolynomial_ramsey`,
  `exists_orderedMatching_rpow_le_orderedRamseyNumber`, `SubquadraticMatchingTriangleProblem`.

## Source correspondence

Source: `main.tex` (`arXiv:2201.07637`, Section 1, lines 110–155):
- Line 127 (matchings of degree `≤ 1`): `IsOrderedMatching` and API.
- Theorem  (lines 129–133):
  `exists_orderedMatching_superpolynomial_ramsey` and
  `exists_orderedMatching_rpow_le_orderedRamseyNumber`.
- Problem  (lines 148–152): `SubquadraticMatchingTriangleProblem`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2201_07637

/-! ### 1. Ordered matchings -/

section OrderedMatching

/-- A simple graph is an (ordered) matching if every vertex has at most one neighbor. -/
def IsOrderedMatching {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v = w

/-- Definitional expansion of `IsOrderedMatching`. -/
theorem isOrderedMatching_def {V : Type*} (G : SimpleGraph V) :
    IsOrderedMatching G = (∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v = w) := rfl

/-- Characterization of `IsOrderedMatching`. -/
theorem isOrderedMatching_iff {V : Type*} {G : SimpleGraph V} :
    IsOrderedMatching G ↔ ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v = w := Iff.rfl

/-- A finite graph is an ordered matching iff every vertex has degree at most `1`. -/
@[simp]
theorem isOrderedMatching_iff_degree_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsOrderedMatching G ↔ ∀ v : V, G.degree v ≤ 1 := by
  simp_rw [← card_neighborFinset_eq_degree, Finset.card_le_one, mem_neighborFinset]
  exact ⟨fun h u v hv w hw ↦ h hv hw, fun h u v w huv huw ↦ h u v huv w huw⟩

/-- The edgeless graph `⊥` is an ordered matching. -/
theorem isOrderedMatching_bot {V : Type*} : IsOrderedMatching (⊥ : SimpleGraph V) :=
  fun _ _ _ h ↦ False.elim h

/-- Any subgraph of an ordered matching is an ordered matching. -/
theorem IsOrderedMatching.mono {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : IsOrderedMatching G₂) (hle : G₁ ≤ G₂) : IsOrderedMatching G₁ :=
  fun _ _ _ huv huw ↦ h (hle huv) (hle huw)

/-- Every nested matching `nestedMatchingGraph n` is an ordered matching. -/
theorem isOrderedMatching_nestedMatchingGraph (n : ℕ) :
    IsOrderedMatching (nestedMatchingGraph n) := fun _ _ _ huv huw ↦ by
  rw [nestedMatchingGraph_adj] at huv huw; exact huv.symm.trans huw

end OrderedMatching

/-! ### 2. Lexicographic graph powers -/

section LexPowerGraph

/-- The `j`-th base-`t` digit (most significant digit first) of `x : Fin (t ^ d)`. -/
def lexDigit {t d : ℕ} (x : Fin (t ^ d)) (j : Fin d) : Fin t :=
  ⟨(x.1 / t ^ (d - 1 - j.1)) % t, Nat.mod_lt _ (Nat.pos_of_ne_zero fun ht ↦ by
    have hx := x.isLt; subst ht; simp [Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)] at hx)⟩

/-- Definitional expansion of `lexDigit`. -/
theorem lexDigit_def {t d : ℕ} (x : Fin (t ^ d)) (j : Fin d) :
    lexDigit x j = ⟨(x.1 / t ^ (d - 1 - j.1)) % t, Nat.mod_lt _ (Nat.pos_of_ne_zero fun ht ↦ by
      have hx := x.isLt; subst ht; simp [Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)] at hx)⟩ := rfl

/-- Numeric value of `lexDigit`. -/
@[simp, grind =]
theorem val_lexDigit {t d : ℕ} (x : Fin (t ^ d)) (j : Fin d) :
    (lexDigit x j).1 = (x.1 / t ^ (d - 1 - j.1)) % t := rfl

private lemma div_pow_eq_iff_forall_lexDigit_eq {t d ℓ : ℕ} (hℓ : ℓ ≤ d) (x y : Fin (t ^ d)) :
    x.1 / t ^ (d - ℓ) = y.1 / t ^ (d - ℓ) ↔
      ∀ i : Fin d, i.1 < ℓ → lexDigit x i = lexDigit y i := by
  induction ℓ with
  | zero => simp [Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt]
  | succ ℓ ih =>
    have hpow : t ^ (d - ℓ) = t ^ (d - (ℓ + 1)) * t := by
      rw [show d - ℓ = (d - (ℓ + 1)) + 1 by omega, pow_succ]
    have hmod_eq : (x.1 / t ^ (d - (ℓ + 1))) % t = (y.1 / t ^ (d - (ℓ + 1))) % t ↔
        lexDigit x ⟨ℓ, hℓ⟩ = lexDigit y ⟨ℓ, hℓ⟩ := by
      simp [Fin.ext_iff, show d - 1 - ℓ = d - (ℓ + 1) by omega]
    have hsplit : x.1 / t ^ (d - (ℓ + 1)) = y.1 / t ^ (d - (ℓ + 1)) ↔
        x.1 / t ^ (d - ℓ) = y.1 / t ^ (d - ℓ) ∧ lexDigit x ⟨ℓ, hℓ⟩ = lexDigit y ⟨ℓ, hℓ⟩ := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← hmod_eq]
      refine ⟨fun h ↦ ⟨congrArg (· / t) h, congrArg (· % t) h⟩, fun ⟨hd, hm⟩ ↦ ?_⟩
      have hx := (Nat.div_add_mod (x.1 / t ^ (d - (ℓ + 1))) t).symm
      rw [hd, hm] at hx; exact hx.trans (Nat.div_add_mod (y.1 / t ^ (d - (ℓ + 1))) t)
    rw [hsplit, ih (Nat.le_of_lt hℓ)]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      h ⟨ℓ, hℓ⟩ (Nat.lt_succ_self ℓ)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl; exacts [h1 i hi', h2]

/-- Distinct vertices `x ≠ y : Fin (t ^ d)` differ in at least one base-`t` digit. -/
theorem exists_lexDigit_ne {t d : ℕ} {x y : Fin (t ^ d)} (h : x ≠ y) :
    (Finset.univ.filter (fun j : Fin d ↦ lexDigit x j ≠ lexDigit y j)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
  have hdiv := (div_pow_eq_iff_forall_lexDigit_eq le_rfl x y).mpr fun i _ ↦ by
    by_contra hne'; exact hne (Finset.mem_univ i) hne'
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at hdiv; exact h (Fin.ext hdiv)

/-- The first index in `Fin d` where distinct vertices `x ≠ y : Fin (t ^ d)` have different
base-`t` digits. -/
def firstDiff {t d : ℕ} {x y : Fin (t ^ d)} (h : x ≠ y) : Fin d :=
  (Finset.univ.filter (fun j : Fin d ↦ lexDigit x j ≠ lexDigit y j)).min' (exists_lexDigit_ne h)

/-- Definitional expansion of `firstDiff`. -/
theorem firstDiff_def {t d : ℕ} {x y : Fin (t ^ d)} (h : x ≠ y) :
    firstDiff h = (Finset.univ.filter (fun j : Fin d ↦ lexDigit x j ≠ lexDigit y j)).min'
      (exists_lexDigit_ne h) := rfl

/-- Distinct vertices `x ≠ y` differ at `firstDiff`. -/
theorem lexDigit_firstDiff_ne {t d : ℕ} {x y : Fin (t ^ d)} (h : x ≠ y) :
    lexDigit x (firstDiff h) ≠ lexDigit y (firstDiff h) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (exists_lexDigit_ne h))).2

/-- Every digit strictly before `firstDiff` agrees on `x` and `y`. -/
theorem lexDigit_eq_of_lt_firstDiff {t d : ℕ} {x y : Fin (t ^ d)} (h : x ≠ y) {i : Fin d}
    (hi : i < firstDiff h) : lexDigit x i = lexDigit y i := by
  by_contra hne
  exact not_lt_of_ge (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)) hi

/-- Symmetry of `firstDiff`. -/
theorem firstDiff_symm {t d : ℕ} {x y : Fin (t ^ d)} (h : x ≠ y) :
    firstDiff h.symm = firstDiff h := by
  simp only [firstDiff]; congr 1; ext j; simp [ne_comm]

/-- The `d`-fold lexicographic power of `H : SimpleGraph (Fin t)` on `Fin (t ^ d)`. -/
def lexPowerGraph {t : ℕ} (H : SimpleGraph (Fin t)) (d : ℕ) : SimpleGraph (Fin (t ^ d)) where
  Adj x y := ∃ j : Fin d, (∀ i : Fin d, i < j → lexDigit x i = lexDigit y i) ∧
    H.Adj (lexDigit x j) (lexDigit y j)
  symm.symm _ _ := fun ⟨j, hpre, hadj⟩ ↦ ⟨j, fun i hi ↦ (hpre i hi).symm, hadj.symm⟩
  loopless.irrefl _ := fun ⟨_, _, hadj⟩ ↦ H.loopless.irrefl _ hadj

/-- Definitional expansion of `lexPowerGraph`. -/
theorem lexPowerGraph_def {t : ℕ} (H : SimpleGraph (Fin t)) (d : ℕ) :
    lexPowerGraph H d =
      SimpleGraph.mk (fun x y : Fin (t ^ d) ↦
        ∃ j : Fin d, (∀ i : Fin d, i < j → lexDigit x i = lexDigit y i) ∧
          H.Adj (lexDigit x j) (lexDigit y j))
        ⟨fun _ _ ⟨j, hpre, hadj⟩ ↦ ⟨j, fun i hi ↦ (hpre i hi).symm, hadj.symm⟩⟩
        ⟨fun _ ⟨_, _, hadj⟩ ↦ H.loopless.irrefl _ hadj⟩ := rfl

/-- Characterization of adjacency in `lexPowerGraph`. -/
@[simp, grind =]
theorem lexPowerGraph_adj {t : ℕ} (H : SimpleGraph (Fin t)) (d : ℕ) {x y : Fin (t ^ d)} :
    (lexPowerGraph H d).Adj x y ↔
      ∃ j : Fin d, (∀ i : Fin d, i < j → lexDigit x i = lexDigit y i) ∧
        H.Adj (lexDigit x j) (lexDigit y j) := Iff.rfl

private lemma lexPowerGraph_adj_of_prefix_eq {t d : ℕ} {H : SimpleGraph (Fin t)}
    {x y : Fin (t ^ d)} {j : Fin d}
    (hpre : ∀ i : Fin d, i < j → lexDigit x i = lexDigit y i)
    (hne : lexDigit x j ≠ lexDigit y j) :
    (lexPowerGraph H d).Adj x y ↔ H.Adj (lexDigit x j) (lexDigit y j) := by
  refine ⟨fun ⟨j', hpre', hadj'⟩ ↦ ?_, fun hadj ↦ ⟨j, hpre, hadj⟩⟩
  rcases lt_trichotomy j' j with hlt | rfl | hgt
  · exact absurd (hpre j' hlt) (H.ne_of_adj hadj')
  · exact hadj'
  · exact absurd (hpre' j hgt) hne

/-- Characterization of adjacency in `lexPowerGraph H d` via `firstDiff`. -/
theorem lexPowerGraph_adj_iff_firstDiff {t d : ℕ} {H : SimpleGraph (Fin t)}
    {x y : Fin (t ^ d)} (h : x ≠ y) :
    (lexPowerGraph H d).Adj x y ↔ H.Adj (lexDigit x (firstDiff h)) (lexDigit y (firstDiff h)) :=
  lexPowerGraph_adj_of_prefix_eq (fun _ hi ↦ lexDigit_eq_of_lt_firstDiff h hi)
    (lexDigit_firstDiff_ne h)

/-- Complementation commutes with lexicographic graph powers. -/
@[simp]
theorem compl_lexPowerGraph {t : ℕ} (H : SimpleGraph (Fin t)) (d : ℕ) :
    (lexPowerGraph H d)ᶜ = lexPowerGraph Hᶜ d := by
  ext x y; rw [compl_adj]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [lexPowerGraph_adj_iff_firstDiff hxy, lexPowerGraph_adj_iff_firstDiff hxy, compl_adj]
    exact ⟨fun ⟨_, hna⟩ ↦ ⟨lexDigit_firstDiff_ne hxy, hna⟩, fun ⟨_, hna⟩ ↦ ⟨hxy, hna⟩⟩

end LexPowerGraph

/-! ### 3. Superpolynomial matching construction and proof of Theorem 1 -/

section SuperpolynomialConstruction

private def matchM (k ℓ : ℕ) : ℕ := (4 * (2 * k ^ 2)) ^ (k - 1 - ℓ) * (8 * k * k ^ k * (2 * k ^ 2))

private def matchBlock (k ℓ : ℕ) : ℕ := (4 * (k ^ k)) * matchM k ℓ
private def matchThreshold (k ℓ : ℕ) : ℕ := if ℓ < k then 2 * matchBlock k ℓ else 2
private def matchSize (k : ℕ) : ℕ := matchThreshold k 0

private lemma matchM_pos (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 < matchM k ℓ :=
  Nat.mul_pos (Nat.pow_pos (by positivity)) (by positivity)
private lemma matchBlock_pos (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 < matchBlock k ℓ :=
  Nat.mul_pos (by positivity) (matchM_pos ℓ hk)
private lemma matchSize_eq {k : ℕ} (hk : 1 ≤ k) : matchSize k = 2 * matchBlock k 0 := by
  dsimp [matchSize, matchThreshold]; split_ifs <;> first | rfl | omega
private lemma k_dvd_matchM (k ℓ : ℕ) : k ∣ matchM k ℓ :=
  ⟨(4 * (2 * k ^ 2)) ^ (k - 1 - ℓ) * (8 * (k ^ k) * (2 * k ^ 2)), by dsimp [matchM]; ring⟩
private lemma k_dvd_matchBlock (k ℓ : ℕ) : k ∣ matchBlock k ℓ :=
  dvd_mul_of_dvd_right (k_dvd_matchM k ℓ) _

private lemma mul_add_lt_matchM {k ℓ b : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k) (hb : b < 4 * k ^ k) :
    b * k + ℓ < matchM k ℓ := by
  have hm : (4 * k ^ k) * k ≤ matchM k ℓ := calc
    (4 * k ^ k) * k = 4 * (k * k ^ k) := by ring
      _ ≤ 8 * (k * k ^ k) * 1 := by omega
      _ ≤ 8 * (k * k ^ k) * (2 * k ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 1 * (8 * k * k ^ k * (2 * k ^ 2)) := by ring
      _ ≤ matchM k ℓ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by positivity))
  exact lt_of_lt_of_le (lt_of_lt_of_le (by nlinarith : b * k + ℓ < (b + 1) * k)
    (Nat.mul_le_mul_right k hb)) hm

private lemma mul_add_lt_matchBlock {k ℓ a r : ℕ} (ha : a < 4 * k ^ k) (hr : r < matchM k ℓ) :
    a * matchM k ℓ + r < matchBlock k ℓ :=
  lt_of_lt_of_le (by nlinarith : a * matchM k ℓ + r < (a + 1) * matchM k ℓ)
    (Nat.mul_le_mul_right _ ha)

private lemma matchBlock_dvd_matchSize {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k) :
    matchBlock k ℓ ∣ matchSize k := by
  refine ⟨2 * (4 * (2 * k ^ 2)) ^ ℓ, ?_⟩
  rw [matchSize_eq hk, matchBlock, matchBlock, matchM, matchM, Nat.sub_zero]
  nth_rw 1 [show k - 1 = ℓ + (k - 1 - ℓ) by omega, pow_add]; ring

private lemma matchM_dvd_matchSize {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k) :
    matchM k ℓ ∣ matchSize k :=
  dvd_trans ⟨4 * k ^ k, by rw [matchBlock]; ring⟩ (matchBlock_dvd_matchSize hk hℓ)

private lemma matchThreshold_step_le {k ℓ : ℕ} (hk : 16 ≤ k) (hℓ : ℓ < k) :
    2 * (2 * k ^ 2) * matchThreshold k (ℓ + 1) ≤ matchBlock k ℓ := by
  by_cases hlast : ℓ + 1 = k
  · rw [show matchThreshold k (ℓ + 1) = 2 by simp [matchThreshold, hlast], matchBlock, matchM]
    have hpow : 1 ≤ (4 * (2 * k ^ 2)) ^ (k - 1 - ℓ) := Nat.one_le_pow _ _ (by positivity)
    have htk : 1 ≤ k ^ k := Nat.one_le_pow _ _ (by omega)
    have h8 : 1 ≤ 8 * k * k ^ k := by nlinarith
    calc 2 * (2 * k ^ 2) * 2 = 4 * 1 * (1 * (1 * (2 * k ^ 2))) := by ring
      _ ≤ 4 * k ^ k * ((4 * (2 * k ^ 2)) ^ (k - 1 - ℓ) * (8 * k * k ^ k * (2 * k ^ 2))) := by
          gcongr
  · have hm : matchM k ℓ = 4 * (2 * k ^ 2) * matchM k (ℓ + 1) := by
      dsimp [matchM]; rw [show k - 1 - ℓ = (k - 1 - (ℓ + 1)) + 1 by omega, pow_succ]; ring
    rw [show matchThreshold k (ℓ + 1) = 2 * matchBlock k (ℓ + 1) by
      simp [matchThreshold, show ℓ + 1 < k by omega]]
    dsimp [matchBlock]; rw [hm]; ring_nf; exact le_rfl

private def matchVertex {k ℓ u a b : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k)
    (hu : (u + 1) * matchBlock k ℓ ≤ matchSize k) (ha : a < 4 * k ^ k) (hb : b < 4 * k ^ k) :
    Fin (matchSize k) :=
  ⟨u * matchBlock k ℓ + a * matchM k ℓ + b * k + ℓ, by
    have ham := mul_add_lt_matchBlock ha (mul_add_lt_matchM hk hℓ hb)
    calc u * matchBlock k ℓ + a * matchM k ℓ + b * k + ℓ < (u + 1) * matchBlock k ℓ := by nlinarith
      _ ≤ matchSize k := hu⟩

private lemma matchVertex_div_matchM {k ℓ u a b : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k)
    (hu : (u + 1) * matchBlock k ℓ ≤ matchSize k) (ha : a < 4 * k ^ k) (hb : b < 4 * k ^ k) :
    (matchVertex hk hℓ hu ha hb).1 / matchM k ℓ = u * (4 * k ^ k) + a := by
  have heq : (matchVertex hk hℓ hu ha hb).1 =
      (b * k + ℓ) + matchM k ℓ * (u * (4 * k ^ k) + a) := by dsimp [matchVertex, matchBlock]; ring
  rw [heq, Nat.add_mul_div_left _ _ (matchM_pos ℓ hk),
    Nat.div_eq_of_lt (mul_add_lt_matchM hk hℓ hb), zero_add]

private lemma mod_matchBlock_lt {x M : ℕ} (hdvd : M ∣ x) {v : ℕ} (hv : v < x) :
    (v / M + 1) * M ≤ x := by
  rcases hdvd with ⟨c, rfl⟩
  exact (Nat.mul_le_mul_right M (Nat.div_lt_of_lt_mul (mul_comm M c ▸ hv))).trans (mul_comm c M).le

private def matchMate {k : ℕ} (hk : 1 ≤ k) (x : Fin (matchSize k)) : Fin (matchSize k) :=
  let ℓ := x.1 % k; let M := matchBlock k ℓ; let m := matchM k ℓ
  let u := x.1 / M; let rem := x.1 % M; let a := rem / m; let b := (rem % m) / k
  if h : b < 4 * k ^ k ∧ a ≠ b then
    have hℓ : ℓ < k := Nat.mod_lt _ (by omega)
    have hu : (u + 1) * M ≤ matchSize k := mod_matchBlock_lt (matchBlock_dvd_matchSize hk hℓ) x.isLt
    have ha : a < 4 * k ^ k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (matchBlock_pos ℓ hk))
    matchVertex hk hℓ hu h.1 ha
  else x

private lemma matchMate_matchVertex {k ℓ u a b : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k)
    (hu : (u + 1) * matchBlock k ℓ ≤ matchSize k) (ha : a < 4 * k ^ k) (hb : b < 4 * k ^ k)
    (hne : a ≠ b) :
    matchMate hk (matchVertex hk hℓ hu ha hb) = matchVertex hk hℓ hu hb ha := by
  set x := matchVertex hk hℓ hu ha hb
  have hm_pos := matchM_pos ℓ hk; have hM_pos := matchBlock_pos ℓ hk
  have hbk := mul_add_lt_matchM hk hℓ hb; have hrem_lt := mul_add_lt_matchBlock ha hbk
  obtain ⟨cM, hcM⟩ := k_dvd_matchBlock k ℓ; obtain ⟨cm, hcm⟩ := k_dvd_matchM k ℓ
  have hx_mod_k : x.1 % k = ℓ := by
    rw [show x.1 = ℓ + k * (u * cM + a * cm + b) by dsimp [x, matchVertex]; rw [hcM, hcm]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ]
  have hx_mul : x.1 = (a * matchM k ℓ + (b * k + ℓ)) + matchBlock k ℓ * u := by
    dsimp [x, matchVertex]; ring
  have hx_div_M : x.1 / matchBlock k ℓ = u := by
    rw [hx_mul, Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
  have hx_mod_M : x.1 % matchBlock k ℓ = a * matchM k ℓ + (b * k + ℓ) := by
    rw [hx_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hrem_div_m : (x.1 % matchBlock k ℓ) / matchM k ℓ = a := by
    rw [hx_mod_M, add_comm, mul_comm a, Nat.add_mul_div_left _ _ hm_pos,
      Nat.div_eq_of_lt hbk, zero_add]
  have hpos_div_k : ((x.1 % matchBlock k ℓ) % matchM k ℓ) / k = b := by
    rw [hx_mod_M, add_comm, mul_comm a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbk,
      add_comm, mul_comm b, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hℓ, zero_add]
  apply Fin.ext; dsimp [matchMate]; simp only [hx_mod_k, hx_div_M, hrem_div_m, hpos_div_k]
  split_ifs with hc
  · simp [matchVertex]
  · exact absurd ⟨hb, hne⟩ hc

private lemma matchMate_involutive {k : ℕ} (hk : 1 ≤ k) (x : Fin (matchSize k)) :
    matchMate hk (matchMate hk x) = x := by
  set ℓ := x.1 % k; set M := matchBlock k ℓ; set m := matchM k ℓ
  set u := x.1 / M; set rem := x.1 % M; set a := rem / m; set pos := rem % m; set b := pos / k
  by_cases hact : b < 4 * k ^ k ∧ a ≠ b
  · have hℓ : ℓ < k := Nat.mod_lt _ (by omega)
    have hu : (u + 1) * M ≤ matchSize k := mod_matchBlock_lt (matchBlock_dvd_matchSize hk hℓ) x.isLt
    have ha : a < 4 * k ^ k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (matchBlock_pos ℓ hk))
    have hxM : x.1 = M * u + rem := (Nat.div_add_mod x.1 M).symm
    have hrm : rem = m * a + pos := (Nat.div_add_mod rem m).symm
    have hpos_mod_k : pos % k = ℓ := by
      obtain ⟨cM, hcM⟩ := k_dvd_matchBlock k ℓ; obtain ⟨cm, hcm⟩ := k_dvd_matchM k ℓ
      have hdecomp : x.1 = pos + k * (u * cM + a * cm) := by
        dsimp [M, m] at hxM hrm; rw [hxM, hrm, hcM, hcm]; ring
      change pos % k = x.1 % k; rw [hdecomp, Nat.add_mul_mod_self_left]
    have hpk : pos = k * b + ℓ := by rw [← hpos_mod_k]; exact (Nat.div_add_mod pos k).symm
    have hx_eq : x = matchVertex hk hℓ hu ha hact.1 :=
      Fin.ext (by dsimp [matchVertex]; rw [hxM, hrm, hpk]; ring)
    have hm1 : matchMate hk x = matchVertex hk hℓ hu hact.1 ha := by
      apply Fin.ext; dsimp [matchMate]; split_ifs with hc
      · rfl
      · exact absurd hact hc
    rw [hm1, matchMate_matchVertex hk hℓ hu hact.1 ha hact.2.symm, ← hx_eq]
  · have hm1 : matchMate hk x = x := by
      apply Fin.ext; dsimp [matchMate]; split_ifs <;> first | exact absurd ‹_› hact | rfl
    rw [hm1, hm1]

private def superpolyMatching {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (Fin (matchSize k)) where
  Adj x y := x ≠ y ∧ matchMate hk x = y
  symm.symm _ _ h := ⟨h.1.symm, h.2 ▸ matchMate_involutive hk _⟩
  loopless.irrefl _ h := h.1 rfl

private lemma isOrderedMatching_superpolyMatching {k : ℕ} (hk : 1 ≤ k) :
    IsOrderedMatching (superpolyMatching hk) := fun _ _ _ huv huw ↦ huv.2.symm.trans huw.2

private lemma superpolyMatching_adj_matchVertex {k ℓ u a b : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k)
    (hu : (u + 1) * matchBlock k ℓ ≤ matchSize k) (ha : a < 4 * k ^ k) (hb : b < 4 * k ^ k)
    (hne : a ≠ b) :
    (superpolyMatching hk).Adj (matchVertex hk hℓ hu ha hb) (matchVertex hk hℓ hu hb ha) := by
  refine ⟨fun hEq ↦ hne ?_, matchMate_matchVertex hk hℓ hu ha hb hne⟩
  have hdiv := congrArg (fun v : Fin (matchSize k) ↦ v.1 / matchM k ℓ) hEq
  rw [matchVertex_div_matchM hk hℓ hu ha hb, matchVertex_div_matchM hk hℓ hu hb ha] at hdiv; omega

private lemma lt_div_succ_mul {a L : ℕ} (hL : 0 < L) : a < (a / L + 1) * L := by
  have hdm : (a / L) * L + a % L = a := by rw [mul_comm]; exact Nat.div_add_mod a L
  have hm := Nat.mod_lt a hL; nlinarith

private lemma convex_contains_full_block {n L : ℕ} (hL : 0 < L) (hdvd : L ∣ n)
    {I : Finset (Fin n)}
    (hconv : ∀ ⦃x y z : Fin n⦄, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I)
    (hcard : 2 * L ≤ #I) :
    ∃ u : ℕ, (u + 1) * L ≤ n ∧ ∀ w : Fin n, w.1 / L = u → w ∈ I := by
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ := I.min' hne; let x₁ := I.max' hne
  have hx₀_mem := Finset.min'_mem I hne; have hx₁_mem := Finset.max'_mem I hne
  have hspan : 2 * L ≤ x₁.1 + 1 - x₀.1 := by
    have hc := Finset.card_le_card (show I.map Fin.valEmbedding ⊆ Finset.Icc x₀.1 x₁.1 from
      fun _ hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨w, hw, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp (Finset.min'_le I w hw),
          Fin.le_def.mp (Finset.le_max' I w hw)⟩)
    rw [Finset.card_map, Nat.card_Icc] at hc; omega
  let u₀ := x₀.1 / L; let u₁ := x₁.1 / L
  have hu₀_le : u₀ * L ≤ x₀.1 := Nat.div_mul_le_self x₀.1 L
  have hu₁_le : u₁ * L ≤ x₁.1 := Nat.div_mul_le_self x₁.1 L
  have hu₀_lt : x₀.1 < (u₀ + 1) * L := lt_div_succ_mul hL
  have hu₁_lt : x₁.1 < (u₁ + 1) * L := lt_div_succ_mul hL
  have hx₀₁ : u₀ ≤ u₁ := Nat.div_le_div_right (Fin.le_def.mp (Finset.min'_le I x₁ hx₁_mem))
  have hu₁_bound : (u₁ + 1) * L ≤ n := mod_matchBlock_lt hdvd x₁.isLt
  rcases eq_or_lt_of_le hx₀₁ with hEq | hlt
  · exfalso; have h1 : x₁.1 + 1 ≤ (u₀ + 1) * L := by rw [hEq]; exact hu₁_lt
    have h2 : (u₀ + 1) * L = u₀ * L + L := by ring
    omega
  · by_cases hstep : u₁ = u₀ + 1
    · have h1 : x₁.1 + 1 ≤ (u₀ + 1 + 1) * L := by rw [← hstep]; exact hu₁_lt
      have h2 : (u₀ + 1 + 1) * L = u₀ * L + 2 * L := by ring
      have hx₀_eq : x₀.1 = u₀ * L := by omega
      refine ⟨u₀, le_trans (Nat.mul_le_mul_right L (by omega : u₀ + 1 ≤ u₁ + 1)) hu₁_bound,
        fun w hw ↦ hconv hx₀_mem hx₁_mem
          (Fin.le_def.mpr (by rw [hx₀_eq, ← hw]; exact Nat.div_mul_le_self w.1 L))
          (Fin.le_def.mpr (by
            have : w.1 < (u₀ + 1) * L := by rw [← hw]; exact lt_div_succ_mul hL
            have : (u₀ + 1) * L ≤ x₁.1 := by rw [← hstep]; exact hu₁_le
            omega))⟩
    · refine ⟨u₀ + 1, le_trans (Nat.mul_le_mul_right L (by omega : u₀ + 2 ≤ u₁ + 1)) hu₁_bound,
        fun w hw ↦ hconv hx₀_mem hx₁_mem
          (Fin.le_def.mpr (le_trans hu₀_lt.le (by rw [← hw]; exact Nat.div_mul_le_self w.1 L)))
          (Fin.le_def.mpr (by
            have : w.1 < (u₀ + 2) * L := by
              rw [show u₀ + 2 = (u₀ + 1) + 1 by ring, ← hw]; exact lt_div_succ_mul hL
            have : (u₀ + 2) * L ≤ x₁.1 :=
              le_trans (Nat.mul_le_mul_right L (by omega : u₀ + 2 ≤ u₁)) hu₁_le
            omega))⟩

private lemma filter_div_convex {n T : ℕ} (g : Fin n → Fin T) (hg : StrictMono g) (D p : ℕ) :
    ∀ ⦃x y z : Fin n⦄, x ∈ Finset.univ.filter (fun v : Fin n ↦ (g v).1 / D = p) →
      z ∈ Finset.univ.filter (fun v : Fin n ↦ (g v).1 / D = p) →
      x ≤ y → y ≤ z → y ∈ Finset.univ.filter (fun v : Fin n ↦ (g v).1 / D = p) := by
  intro x y z hx hz hxy hyz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hz ⊢
  have h1 := Nat.div_le_div_right (c := D) (Fin.le_def.mp (hg.monotone hxy))
  have h2 := Nat.div_le_div_right (c := D) (Fin.le_def.mp (hg.monotone hyz))
  omega

private lemma block_card_eq {k ℓ u : ℕ} (hk : 1 ≤ k)
    (hu : (u + 1) * matchBlock k ℓ ≤ matchSize k) :
    #(Finset.univ.filter (fun v : Fin (matchSize k) ↦ v.1 / matchBlock k ℓ = u)) =
      matchBlock k ℓ :=
  (Finset.card_bij (fun v _ ↦ ⟨v.1 % matchBlock k ℓ, Nat.mod_lt _ (matchBlock_pos ℓ hk)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ hEq ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
      have hm : v₁.1 % matchBlock k ℓ = v₂.1 % matchBlock k ℓ := congrArg Fin.val hEq
      rw [← Nat.div_add_mod v₁.1 (matchBlock k ℓ), ← Nat.div_add_mod v₂.1 (matchBlock k ℓ),
        h1, h2, hm]))
    (fun j _ ↦ ⟨⟨u * matchBlock k ℓ + j.1, by have hj := j.isLt; nlinarith⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (u * matchBlock k ℓ + j.1) / matchBlock k ℓ = u
        rw [show u * matchBlock k ℓ + j.1 = j.1 + matchBlock k ℓ * u by ring,
          Nat.add_mul_div_left _ _ (matchBlock_pos ℓ hk), Nat.div_eq_of_lt j.isLt, zero_add]⟩,
      Fin.ext (by
        change (u * matchBlock k ℓ + j.1) % matchBlock k ℓ = j.1
        rw [show u * matchBlock k ℓ + j.1 = j.1 + matchBlock k ℓ * u by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt])⟩)).trans (Finset.card_fin _)

private lemma heavy_color_adj_of_convex {k ℓ r u p : ℕ} (hk : 1 ≤ k) (hℓ : ℓ < k)
    (hr : k - ℓ = r + 1) {H₀ : SimpleGraph (Fin (k ^ k))}
    (φ : (superpolyMatching hk).OrderedCopy (lexPowerGraph H₀ k))
    (hu_bound : (u + 1) * matchBlock k ℓ ≤ matchSize k)
    (hu_sub : ∀ w : Fin (matchSize k), w.1 / matchBlock k ℓ = u → (φ w).1 / (k ^ k) ^ (r + 1) = p)
    {c₁ c₂ : Fin (k ^ k)} (hcne : c₁ ≠ c₂)
    (hc₁ : 2 * matchM k ℓ ≤ #((Finset.univ.filter (fun v : Fin (matchSize k) ↦
      v.1 / matchBlock k ℓ = u)).filter (fun v ↦ (φ v).1 / (k ^ k) ^ r = p * k ^ k + c₁.1)))
    (hc₂ : 2 * matchM k ℓ ≤ #((Finset.univ.filter (fun v : Fin (matchSize k) ↦
      v.1 / matchBlock k ℓ = u)).filter (fun v ↦ (φ v).1 / (k ^ k) ^ r = p * k ^ k + c₂.1))) :
    H₀.Adj c₁ c₂ := by
  let W := Finset.univ.filter (fun v : Fin (matchSize k) ↦ v.1 / matchBlock k ℓ = u)
  let J : Fin (k ^ k) → Finset (Fin (matchSize k)) :=
    fun c ↦ W.filter (fun v ↦ (φ v).1 / (k ^ k) ^ r = p * k ^ k + c.1)
  have find_a : ∀ c : Fin (k ^ k), 2 * matchM k ℓ ≤ #(J c) → ∃ (a : ℕ) (ha : a < 4 * k ^ k),
      ∀ (b : ℕ) (hb : b < 4 * k ^ k), matchVertex hk hℓ hu_bound ha hb ∈ J c := by
    intro c hcard_c
    have hconvJ : ∀ ⦃x y z : Fin (matchSize k)⦄,
        x ∈ J c → z ∈ J c → x ≤ y → y ≤ z → y ∈ J c := fun x y z hx hz hxy hyz ↦ by
      simp only [J, W, Finset.mem_filter, Finset.mem_univ, true_and] at hx hz ⊢
      have h1 := Nat.div_le_div_right (c := matchBlock k ℓ) (Fin.le_def.mp hxy)
      have h2 := Nat.div_le_div_right (c := matchBlock k ℓ) (Fin.le_def.mp hyz)
      have h3 := Nat.div_le_div_right (c := (k ^ k) ^ r) (Fin.le_def.mp (φ.strictMono.monotone hxy))
      have h4 := Nat.div_le_div_right (c := (k ^ k) ^ r) (Fin.le_def.mp (φ.strictMono.monotone hyz))
      exact ⟨by omega, by omega⟩
    obtain ⟨u', _, hu'_sub⟩ := convex_contains_full_block (matchM_pos ℓ hk)
      (matchM_dvd_matchSize hk hℓ) hconvJ hcard_c
    let w₀ : Fin (matchSize k) := ⟨u' * matchM k ℓ, by have := matchM_pos ℓ hk; nlinarith⟩
    have hw₀_div : w₀.1 / matchM k ℓ = u' := Nat.mul_div_left u' (matchM_pos ℓ hk)
    have hw₀_W := (Finset.mem_filter.mp (Finset.mem_filter.mp (hu'_sub w₀ hw₀_div)).1).2
    have hu'_div : u' / (4 * k ^ k) = u := by
      rw [← hw₀_div, Nat.div_div_eq_div_mul, mul_comm (matchM k ℓ)]; simpa [matchBlock] using hw₀_W
    refine ⟨u' % (4 * k ^ k), Nat.mod_lt _ (by positivity), fun b hb ↦ hu'_sub _ ?_⟩
    rw [matchVertex_div_matchM hk hℓ hu_bound (Nat.mod_lt _ (by positivity)) hb,
      ← hu'_div, mul_comm]; exact Nat.div_add_mod u' (4 * k ^ k)
  obtain ⟨a₁, ha₁, hmem₁⟩ := find_a c₁ hc₁; obtain ⟨a₂, ha₂, hmem₂⟩ := find_a c₂ hc₂
  have hane : a₁ ≠ a₂ := fun hEq ↦ by
    subst hEq; have h1 := (Finset.mem_filter.mp (hmem₁ 0 (by positivity))).2
    have h2 := (Finset.mem_filter.mp (hmem₂ 0 (by positivity))).2; exact hcne (Fin.ext (by omega))
  let v₁ := matchVertex hk hℓ hu_bound ha₁ ha₂; let v₂ := matchVertex hk hℓ hu_bound ha₂ ha₁
  have hdiv_pre : (φ v₁).1 / (k ^ k) ^ (k - ℓ) = (φ v₂).1 / (k ^ k) ^ (k - ℓ) := by
    rw [hr]; exact (hu_sub v₁ (Finset.mem_filter.mp (Finset.mem_filter.mp
      (hmem₁ a₂ ha₂)).1).2).trans (hu_sub v₂ (Finset.mem_filter.mp (Finset.mem_filter.mp
      (hmem₂ a₁ ha₁)).1).2).symm
  have hpre := (div_pow_eq_iff_forall_lexDigit_eq hℓ.le (φ v₁) (φ v₂)).mp hdiv_pre
  have hd₁ : lexDigit (φ v₁) ⟨ℓ, hℓ⟩ = c₁ := Fin.ext (by
    rw [val_lexDigit, show k - 1 - ℓ = r by omega, (Finset.mem_filter.mp (hmem₁ a₂ ha₂)).2,
      add_comm, mul_comm p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c₁.isLt])
  have hd₂ : lexDigit (φ v₂) ⟨ℓ, hℓ⟩ = c₂ := Fin.ext (by
    rw [val_lexDigit, show k - 1 - ℓ = r by omega, (Finset.mem_filter.mp (hmem₂ a₁ ha₁)).2,
      add_comm, mul_comm p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c₂.isLt])
  have hadjH := (lexPowerGraph_adj_of_prefix_eq
    (fun i hi ↦ hpre i (Fin.lt_def.mp hi)) (by rw [hd₁, hd₂]; exact hcne)).mp
    (φ.map_adj (superpolyMatching_adj_matchVertex hk hℓ hu_bound ha₁ ha₂ hane))
  rwa [hd₁, hd₂] at hadjH

private lemma card_fiber_lt_matchThreshold {k : ℕ} (hk : 16 ≤ k) {H₀ : SimpleGraph (Fin (k ^ k))}
    (hfree : (⊤ : SimpleGraph (Fin (2 * k ^ 2))).Free H₀)
    (φ : (superpolyMatching (by omega : 1 ≤ k)).OrderedCopy (lexPowerGraph H₀ k))
    (ℓ : ℕ) (hℓ : ℓ ≤ k) : ∀ p : ℕ, p < (k ^ k) ^ ℓ →
      #(Finset.univ.filter (fun v : Fin (matchSize k) ↦
        (φ v).1 / (k ^ k) ^ (k - ℓ) = p)) < matchThreshold k ℓ := by
  have hk1 : 1 ≤ k := by omega
  let q := 2 * k ^ 2; have ht_pos : 0 < k ^ k := Nat.one_le_pow _ _ hk1
  have hdesc : ∀ d_rem : ℕ, d_rem ≤ k → ∀ p : ℕ, p < (k ^ k) ^ (k - d_rem) →
      #(Finset.univ.filter (fun v : Fin (matchSize k) ↦
        (φ v).1 / (k ^ k) ^ d_rem = p)) < matchThreshold k (k - d_rem) := by
    intro d_rem; induction d_rem with
    | zero =>
      intro _ p _; simp only [Nat.sub_zero, pow_zero, Nat.div_one]
      have hle : #(Finset.univ.filter (fun v : Fin (matchSize k) ↦ (φ v).1 = p)) ≤ 1 :=
        Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          exact φ.injective (Fin.ext (hv₁.trans hv₂.symm))
      rw [show matchThreshold k k = 2 by simp [matchThreshold]]; omega
    | succ r ih =>
      intro hr p hp; let ℓ' := k - (r + 1); have hℓ'_lt : ℓ' < k := by omega
      have ih' := ih (Nat.le_of_lt hr); rw [← show ℓ' + 1 = k - r by omega] at ih'
      by_contra hnot; push Not at hnot
      rw [show matchThreshold k ℓ' = 2 * matchBlock k ℓ' by simp [matchThreshold, hℓ'_lt]] at hnot
      obtain ⟨u, hu_bound, hu_sub⟩ := convex_contains_full_block (matchBlock_pos ℓ' hk1)
        (matchBlock_dvd_matchSize hk1 hℓ'_lt)
        (filter_div_convex φ φ.strictMono ((k ^ k) ^ (r + 1)) p) hnot
      let W := Finset.univ.filter (fun v : Fin (matchSize k) ↦ v.1 / matchBlock k ℓ' = u)
      have hW_card : #W = matchBlock k ℓ' := block_card_eq hk1 hu_bound
      let J : Fin (k ^ k) → Finset (Fin (matchSize k)) :=
        fun c ↦ W.filter (fun v ↦ (φ v).1 / (k ^ k) ^ r = p * k ^ k + c.1)
      have hW_sum : #W = ∑ c : Fin (k ^ k), #(J c) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun v ↦
          (⟨((φ v).1 / (k ^ k) ^ r) % (k ^ k), Nat.mod_lt _ ht_pos⟩ : Fin (k ^ k)))
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ ↦ congrArg Finset.card (by
          ext v; simp only [J, Finset.mem_filter]
          constructor <;> rintro ⟨hvW, hc⟩ <;> refine ⟨hvW, ?_⟩
          · have hdm := (Nat.div_add_mod ((φ v).1 / (k ^ k) ^ r) (k ^ k)).symm
            rw [Nat.div_div_eq_div_mul, ← pow_succ,
              (Finset.mem_filter.mp (hu_sub v (Finset.mem_filter.mp hvW).2)).2,
              show ((φ v).1 / (k ^ k) ^ r) % (k ^ k) = c.1 by
                simpa [Fin.ext_iff] using hc, mul_comm] at hdm; exact hdm
          · rw [hc, Fin.ext_iff]; dsimp
            rw [add_comm, mul_comm p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt])
      let C_heavy := Finset.univ.filter (fun c : Fin (k ^ k) ↦ 2 * matchM k ℓ' ≤ #(J c))
      have hheavy_adj : ∀ c₁ ∈ C_heavy, ∀ c₂ ∈ C_heavy, c₁ ≠ c₂ → H₀.Adj c₁ c₂ :=
        fun c₁ hc₁ c₂ hc₂ hcne ↦ heavy_color_adj_of_convex hk1 hℓ'_lt (by omega) φ hu_bound
          (fun w hw ↦ (Finset.mem_filter.mp (hu_sub w hw)).2) hcne
          (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2
      have hheavy_lt : #C_heavy < q := by
        by_contra hge
        obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin q) (β := C_heavy)
          (by simpa using not_lt.mp hge)
        have hf_inj := Subtype.val_injective.comp emb.injective
        exact hfree ⟨⟨⟨fun i ↦ (emb i).1, fun {i j} hij ↦ hheavy_adj _ (emb i).2 _ (emb j).2
          (hf_inj.ne hij)⟩, hf_inj⟩⟩
      have hJ_heavy_le : ∀ c ∈ C_heavy, #(J c) ≤ matchThreshold k (ℓ' + 1) := fun c _ ↦ by
        have hptc : p * k ^ k + c.1 < (k ^ k) ^ (ℓ' + 1) := calc
          p * k ^ k + c.1 < p * k ^ k + k ^ k := Nat.add_lt_add_left c.isLt _
          _ = (p + 1) * k ^ k := by ring
          _ ≤ (k ^ k) ^ ℓ' * k ^ k := Nat.mul_le_mul_right _ hp
          _ = (k ^ k) ^ (ℓ' + 1) := (pow_succ (k ^ k) ℓ').symm
        exact Nat.le_of_lt (lt_of_le_of_lt (Finset.card_le_card (fun v hv ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩))
          (ih' (p * k ^ k + c.1) hptc))
      have hsplit_sum : #W = ∑ c ∈ C_heavy, #(J c) + ∑ c ∈ Finset.univ \ C_heavy, #(J c) := by
        rw [hW_sum, ← Finset.sum_sdiff (Finset.subset_univ C_heavy), add_comm]
      have hsum_heavy : ∑ c ∈ C_heavy, #(J c) ≤ (q - 1) * matchThreshold k (ℓ' + 1) :=
        le_trans (by simpa using Finset.sum_le_sum hJ_heavy_le) (Nat.mul_le_mul_right _ (by omega))
      have hsum_light : ∑ c ∈ Finset.univ \ C_heavy, #(J c) ≤ k ^ k * (2 * matchM k ℓ') := calc
        ∑ c ∈ Finset.univ \ C_heavy, #(J c) ≤ ∑ _ ∈ Finset.univ \ C_heavy, (2 * matchM k ℓ') :=
          Finset.sum_le_sum fun c hc ↦ le_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hc).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hle⟩)
        _ = #(Finset.univ \ C_heavy) * (2 * matchM k ℓ') := by simp
        _ ≤ k ^ k * (2 * matchM k ℓ') := by
          simpa using Nat.mul_le_mul_right (2 * matchM k ℓ')
            (Finset.card_le_card (Finset.sdiff_subset (s := Finset.univ) (t := C_heavy)))
      have hS_pos : 0 < matchThreshold k (ℓ' + 1) := by
        dsimp [matchThreshold]; split_ifs
        exacts [Nat.mul_pos (by decide) (matchBlock_pos (ℓ' + 1) hk1), by decide]
      have h2t : 2 * (k ^ k * (2 * matchM k ℓ')) = matchBlock k ℓ' := by dsimp [matchBlock]; ring
      have h2q : 2 * ((q - 1) * matchThreshold k (ℓ' + 1)) < matchBlock k ℓ' :=
        lt_of_lt_of_le (by nlinarith :
            2 * ((q - 1) * matchThreshold k (ℓ' + 1)) <
              2 * (((q - 1) + 1) * matchThreshold k (ℓ' + 1)))
          (by rw [show 2 * (((q - 1) + 1) * matchThreshold k (ℓ' + 1)) =
                2 * (2 * k ^ 2) * matchThreshold k (ℓ' + 1) by
                  rw [Nat.sub_add_cancel (by dsimp [q]; nlinarith)]; dsimp [q]; ring]
              exact matchThreshold_step_le hk hℓ'_lt)
      omega
  have hres := hdesc (k - ℓ) (Nat.sub_le k ℓ)
  rw [show k - (k - ℓ) = ℓ by omega] at hres; exact hres

private lemma orderedFree_lexPowerGraph_superpolyMatching {k : ℕ} (hk : 16 ≤ k)
    {H₀ : SimpleGraph (Fin (k ^ k))}
    (hfree : (⊤ : SimpleGraph (Fin (2 * k ^ 2))).Free H₀) :
    (superpolyMatching (by omega : 1 ≤ k)).OrderedFree (lexPowerGraph H₀ k) := by
  rintro ⟨φ⟩
  have hlt := card_fiber_lt_matchThreshold hk hfree φ 0 (Nat.zero_le k) 0 (by positivity)
  have hfull : Finset.univ.filter (fun v : Fin (matchSize k) ↦
      (φ v).1 / (k ^ k) ^ (k - 0) = 0) = Finset.univ := Finset.filter_eq_self.mpr fun v _ ↦ by
    rw [Nat.sub_zero]; exact Nat.div_eq_of_lt (φ v).isLt
  rw [hfull, Finset.card_univ, Fintype.card_fin, ← matchSize] at hlt; exact lt_irrefl _ hlt

private lemma exists_graph_free_and_compl_free {k : ℕ} (hk : 16 ≤ k) :
    ∃ H : SimpleGraph (Fin (k ^ k)),
      (⊤ : SimpleGraph (Fin (2 * k ^ 2))).Free H ∧
        (⊤ : SimpleGraph (Fin (2 * k ^ 2))).Free Hᶜ := by
  set t := k ^ k; set q := 2 * k ^ 2
  have hlt_pow : t < 2 ^ (q / 2) := by
    rw [show q / 2 = k * k by dsimp [q]; rw [sq, Nat.mul_div_cancel_left _ zero_lt_two], pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have hlt_ram : t < cliqueRamsey q q :=
    hlt_pow.trans (two_pow_div_two_lt_cliqueRamsey (by dsimp [q]; nlinarith))
  rw [lt_cliqueRamsey_iff, isEdgeRamsey₂_iff] at hlt_ram; push Not at hlt_ram
  rcases hlt_ram with ⟨C, h0, h1⟩
  refine ⟨C.labelGraph 0, not_nonempty_iff.mpr h0, ?_⟩
  rw [TopEdgeLabeling.labelGraph_one_eq_compl] at h1; exact not_nonempty_iff.mpr h1

private lemma matchSize_le_pow {k : ℕ} (hk : 16 ≤ k) : matchSize k ≤ k ^ (7 * k) := by
  have hk1 : 1 ≤ k := by omega
  have hpow_le : (4 * (2 * k ^ 2)) ^ (k - 1) ≤ k ^ (3 * k) :=
    (Nat.pow_le_pow_left (m := k ^ 3) (by nlinarith) _).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right hk1 (by omega))
  have hrest_le : 2 * (4 * k ^ k) * (8 * k * k ^ k * (2 * k ^ 2)) ≤ k ^ (2 * k + 5) :=
    (Nat.mul_le_mul_right (k ^ k * k ^ k * k ^ 3) (by nlinarith : 128 ≤ k ^ 2)).trans_eq'
      (by ring) |>.trans_eq (by ring)
  rw [matchSize_eq hk1, matchBlock, matchM, Nat.sub_zero]
  exact (by ring : 2 * (4 * k ^ k * ((4 * (2 * k ^ 2)) ^ (k - 1) *
      (8 * k * k ^ k * (2 * k ^ 2)))) =
    (4 * (2 * k ^ 2)) ^ (k - 1) * (2 * (4 * k ^ k) * (8 * k * k ^ k * (2 * k ^ 2)))).le.trans
      ((Nat.mul_le_mul hpow_le hrest_le).trans (by
        rw [← pow_add, show 3 * k + (2 * k + 5) = 5 * k + 5 by ring]
        exact Nat.pow_le_pow_right hk1 (by omega)))

private lemma pow_le_matchSize {k : ℕ} (hk : 16 ≤ k) : k ^ k ≤ matchSize k := by
  have hk1 : 1 ≤ k := by omega
  rw [matchSize_eq hk1, matchBlock]
  exact (by omega : k ^ k ≤ 2 * (4 * k ^ k) * 1).trans
    ((Nat.mul_le_mul_left _ (matchM_pos 0 hk1)).trans_eq (by ring))

private lemma rpow_log_le_pow {k n : ℕ} (hk : 16 ≤ k) (hlo : k ^ k ≤ n) (hhi : n ≤ k ^ (7 * k)) :
    (n : ℝ) ^ ((1 / 49 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      ((k ^ (k ^ 2) : ℕ) : ℝ) := by
  have hk_real : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (Nat.one_le_pow _ _ (by omega)) hlo
  have hlog_k_gt_one : 1 < Real.log (k : ℝ) :=
    (Real.lt_log_iff_exp_lt hk_pos).mpr (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hlog_n_lo : (k : ℝ) ≤ Real.log (n : ℝ) := by
    have := (Real.log_pow (k : ℝ) k).symm.le.trans
      (Real.log_le_log (pow_pos hk_pos k) (by exact_mod_cast hlo : (k : ℝ) ^ k ≤ n))
    nlinarith
  have hlog_n_hi : Real.log (n : ℝ) ≤ 7 * (k : ℝ) * Real.log (k : ℝ) := by
    have h1 := Real.log_le_log hn_pos (by exact_mod_cast hhi : (n : ℝ) ≤ (k : ℝ) ^ (7 * k))
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1; linarith
  have hlog_log_n_lo := Real.log_le_log hk_pos hlog_n_lo
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 49 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by
    have := sq_le_sq' (by linarith) hlog_n_hi; linarith
  have hexp_le : Real.log (n : ℝ) *
      ((1 / 49 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        Real.log ((k ^ (k ^ 2) : ℕ) : ℝ) := calc
    Real.log (n : ℝ) * ((1 / 49 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
      = (1 / 49 : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) := by ring
    _ ≤ ((k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2) / Real.log (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith)
          (by linarith : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)))
    _ ≤ ((k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2) / Real.log (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_log_n_lo
    _ = (k : ℝ) ^ 2 * Real.log (k : ℝ) := by field_simp
    _ = Real.log ((k ^ (k ^ 2) : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow]
  rw [Real.rpow_def_of_pos hn_pos]
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq
    (Real.exp_log (by exact_mod_cast Nat.one_le_pow _ _ (by omega)))

end SuperpolynomialConstruction

/-! ### 4. Theorem 1 and Problem -/

section MainResults

/-- There exist a constant `c > 0` and arbitrarily large ordered matchings `M` on `n ≥ 16` vertices
whose diagonal ordered Ramsey number satisfies
`n ^ (c * Real.log n / Real.log (Real.log n)) ≤ orderedRamseyNumber M`. -/
theorem exists_orderedMatching_superpolynomial_ramsey :
    ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (M : SimpleGraph (Fin n)),
      16 ≤ n ∧ N₀ ≤ n ∧ IsOrderedMatching M ∧
        (n : ℝ) ^ (c * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          (orderedRamseyNumber M : ℝ) := by
  refine ⟨1 / 49, by norm_num, fun N₀ ↦ ?_⟩
  set k := max N₀ 16; have hk16 : 16 ≤ k := le_max_right N₀ 16; have hk1 : 1 ≤ k := by omega
  obtain ⟨H, hfree0, hfree1⟩ := exists_graph_free_and_compl_free hk16
  have hram : (k ^ k) ^ k < orderedRamseyNumber (superpolyMatching hk1) := by
    rw [lt_orderedRamseyNumber_iff, isOrderedRamsey_iff, isOrderedRamsey₂_top_iff_compl]
    push Not; refine ⟨lexPowerGraph H k, orderedFree_lexPowerGraph_superpolyMatching hk16 hfree0,
      by rw [compl_lexPowerGraph]; exact orderedFree_lexPowerGraph_superpolyMatching hk16 hfree1⟩
  have hlo := pow_le_matchSize hk16; have hhi := matchSize_le_pow hk16
  have hram_real : ((k ^ (k ^ 2) : ℕ) : ℝ) ≤ (orderedRamseyNumber (superpolyMatching hk1) : ℝ) :=
    by exact_mod_cast (show k ^ (k ^ 2) < orderedRamseyNumber (superpolyMatching hk1) by
      rw [sq, pow_mul]; exact hram).le
  exact ⟨matchSize k, superpolyMatching hk1,
    le_trans (le_trans hk16 (Nat.le_self_pow (by omega) k)) hlo,
    le_trans (le_trans (le_max_left N₀ 16) (Nat.le_self_pow (by omega) k)) hlo,
    isOrderedMatching_superpolyMatching hk1, (rpow_log_le_pow hk16 hlo hhi).trans hram_real⟩

/-- Unbounded ordered matching diagonal Ramsey lower bound: there exist `c > 0` and arbitrarily
large ordered matchings `M` on `n` vertices with
`n ^ (c * Real.log n / Real.log (Real.log n)) ≤ orderedRamseyNumber M`. -/
theorem exists_orderedMatching_rpow_le_orderedRamseyNumber :
    ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (M : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ IsOrderedMatching M ∧
        (n : ℝ) ^ (c * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          (orderedRamseyNumber M : ℝ) :=
  let ⟨c, hc, h⟩ := exists_orderedMatching_superpolynomial_ramsey
  ⟨c, hc, fun N₀ ↦ let ⟨n, M, _, hn, hM, hb⟩ := h N₀; ⟨n, M, hn, hM, hb⟩⟩

/-- Does there exist `ε > 0` such that every ordered matching `M` on `n ≥ 1` vertices satisfies
`orderedRamseyNumber₂ M K₃ ≤ C * n ^ (2 - ε)` for some constant `C > 0`? -/
def SubquadraticMatchingTriangleProblem : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
    ∀ (M : SimpleGraph (Fin n)), IsOrderedMatching M →
      (orderedRamseyNumber₂ M (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤ C * (n : ℝ) ^ (2 - ε)

end MainResults

end Papers.arxiv_2201_07637
