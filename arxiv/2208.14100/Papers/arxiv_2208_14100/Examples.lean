module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14100.Defs
public import PaperLib.NumberTheory.NumericalSemigroup.AlmostSymmetric
import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
import Mathlib.Tactic.FinCases

/-!
# Concrete Numerical Semigroup and RF-Matrix Examples

This module formalizes the three explicit numerical semigroup and RF-matrix examples from
Alessio Moscariello, *"On the boundedness of the type of an almost Gorenstein monomial curve in
$\mathbb{A}^5$"* (`arXiv:2208.14100`), together with formal disproofs and sharp repairs of two
source discrepancies in the printed examples.

## Main declarations

- `ex1Semigroup`, `ex1Gen`, `ex1Matrix`, `isNumericalSemigroup_ex1`, `isRFMatrix_ex1`,
  `mem_pseudoFrobeniusSet_ex1`: the semigroup `⟨5, 12, 13⟩`, its `3 × 3` RF-matrix for `19`, and
  `19 ∈ PF(S)`.
- `ex2Semigroup`, `ex2Gen`, `ex2MatrixLiteral`, `not_isRFMatrix_ex2MatrixLiteral`, `ex2Matrix`,
  `isNumericalSemigroup_ex2`, `minimalGenerators_ex2`, `embeddingDimension_ex2`,
  `pseudoFrobeniusSet_ex2`, `numericalFrobenius_ex2`, `numericalType_ex2`,
  `isAlmostSymmetricNumerical_ex2`, `goodPF_209_ex2`, `goodPF_445_ex2`, `badPF_327_ex2`,
  `rfMatrix_propAB_ex2`: the almost symmetric embedding-dimension-`5` semigroup
  `⟨64, 67, 91, 138, 150⟩`, its invariants, good/bad pseudo-Frobenius numbers, properties `(a)` and
  `(b)` for `327`, and the refutation of the literal printed matrix.
- `ex3Semigroup`, `ex3Gen`, `ex3Matrix`, `isNumericalSemigroup_ex3`, `minimalGenerators_ex3`,
  `embeddingDimension_ex3`, `isAlmostSymmetricNumerical_ex3`, `pseudoFrobeniusSet_ex3`,
  `numericalFrobenius_ex3`, `numericalType_ex3`, `two_mul_embeddingDimension_lt_numericalType_ex3`,
  `isRFMatrix_ex3Matrix`, `hasSameZeroConfig_ex3Matrix`,
  `not_hasSameZeroConfig_ex3Matrix_zero_one`, `no_rfMatrix_3521_sameZeroConfig_one`: the
  almost symmetric embedding-dimension-`6` semigroup `⟨455, 497, 574, 589, 631, 708⟩` with
  `t = 14 > 2e`, its family of RF-matrices `A_{3521 + 134 * λ}`, and the refutation of the
  `λ = 0` (`3521`) `0`-configuration claim.

## Source correspondence

- `main.tex` lines 123–131:
  `ex1Semigroup`, `ex1Gen`, `ex1Matrix`, `isNumericalSemigroup_ex1`, `isRFMatrix_ex1`,
  `mem_pseudoFrobeniusSet_ex1`.
- `main.tex` lines 172–181:
  `ex2Semigroup`, `ex2Gen`, `ex2MatrixLiteral`, `not_isRFMatrix_ex2MatrixLiteral`, `ex2Matrix`,
  `isNumericalSemigroup_ex2`, `minimalGenerators_ex2`, `embeddingDimension_ex2`,
  `pseudoFrobeniusSet_ex2`, `numericalFrobenius_ex2`, `numericalType_ex2`,
  `isAlmostSymmetricNumerical_ex2`, `goodPF_209_ex2`, `goodPF_445_ex2`, `badPF_327_ex2`,
  `rfMatrix_propAB_ex2`.
- `main.tex` lines 258–282:
  `ex3Semigroup`, `ex3Gen`, `ex3Matrix`, `isNumericalSemigroup_ex3`, `minimalGenerators_ex3`,
  `embeddingDimension_ex3`, `isAlmostSymmetricNumerical_ex3`, `pseudoFrobeniusSet_ex3`,
  `numericalFrobenius_ex3`, `numericalType_ex3`, `two_mul_embeddingDimension_lt_numericalType_ex3`,
  `isRFMatrix_ex3Matrix`, `hasSameZeroConfig_ex3Matrix`,
  `not_hasSameZeroConfig_ex3Matrix_zero_one`, `no_rfMatrix_3521_sameZeroConfig_one`.

## Formalization Notes

- On `main.tex:176`, the printed third row `(0, 4, -1, 0, 2)` of the `5 × 5` matrix for `f = 327`
  in `⟨64, 67, 91, 138, 150⟩` sums to `477 ≠ 327` (`not_isRFMatrix_ex2MatrixLiteral`); replacing
  entry `(2, 4)` (`2`) by `1` yields the unique RF-matrix `ex2Matrix` for `327`, which satisfies
  properties `(a)` and `(b)` (`rfMatrix_propAB_ex2`).
- On `main.tex:280`, the text lists `{3521, 3655, 3789, 3923, 4057, 4191}` as `5` pseudo-Frobenius
  numbers obtained for `λ = 1, ..., 5` sharing the same `0`-configuration; `3521` corresponds to
  `λ = 0` and has a different `0`-configuration (`not_hasSameZeroConfig_ex3Matrix_zero_one` and
  `no_rfMatrix_3521_sameZeroConfig_one`), while the `5` matrices for `λ ∈ {1, 2, 3, 4, 5}`
  (`{3655, 3789, 3923, 4057, 4191}`) indeed share the same `0`-configuration
  (`hasSameZeroConfig_ex3Matrix`).
-/

public section

namespace Papers.arxiv_2208_14100

section AperyTableHelper

private inductive OctTrie (α : Type) : Type
  | leaf (val : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OctTrie α)

private def OctTrie.get {α : Type} : OctTrie α → ℕ → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, n =>
    let q := n / 8
    match n % 8 with
    | 0 => c0.get q
    | 1 => c1.get q
    | 2 => c2.get q
    | 3 => c3.get q
    | 4 => c4.get q
    | 5 => c5.get q
    | 6 => c6.get q
    | _ => c7.get q

private def octLeaves {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : OctTrie α :=
  .node (.leaf a0) (.leaf a1) (.leaf a2) (.leaf a3)
    (.leaf a4) (.leaf a5) (.leaf a6) (.leaf a7)

private def o8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : OctTrie ℕ :=
  octLeaves a0 a1 a2 a3 a4 a5 a6 a7

private def oW (a0 a1 a2 a3 a4 a5 a6 a7 : OctTrie ℕ) : OctTrie (OctTrie ℕ) :=
  octLeaves a0 a1 a2 a3 a4 a5 a6 a7

private def w3 (a0 a1 a2 : ℕ) : OctTrie ℕ :=
  o8 a0 a1 a2 0 0 0 0 0

private def w5 (a0 a1 a2 a3 a4 : ℕ) : OctTrie ℕ :=
  o8 a0 a1 a2 a3 a4 0 0 0

private def w6 (a0 a1 a2 a3 a4 a5 : ℕ) : OctTrie ℕ :=
  o8 a0 a1 a2 a3 a4 a5 0 0

private def allRangeSeq (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => p lo && allRangeSeq p (lo + 1) n

private lemma forall_lt_of_allRangeSeq {p : ℕ → Bool} :
    ∀ n lo : ℕ, allRangeSeq p lo n = true → ∀ i : ℕ, lo ≤ i → i < lo + n → p i = true
  | 0, _, _, _, _, hlt => absurd hlt (by omega)
  | n + 1, lo, h, i, hlo, hlt => by
    rw [allRangeSeq, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact h.1
    · exact forall_lt_of_allRangeSeq n (lo + 1) h.2 i (by omega) (by omega)

private def allRangeFuel (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, n => allRangeSeq p lo n
  | fuel + 1, lo, n =>
    if n ≤ 1 then allRangeSeq p lo n
    else
      let half := n / 2
      allRangeFuel p fuel lo half && allRangeFuel p fuel (lo + half) (n - half)

private lemma forall_lt_of_allRangeFuel {p : ℕ → Bool} :
    ∀ fuel n lo : ℕ, allRangeFuel p fuel lo n = true → ∀ i : ℕ, lo ≤ i → i < lo + n → p i = true
  | 0, n, lo, h, i, hlo, hlt => forall_lt_of_allRangeSeq n lo h i hlo hlt
  | fuel + 1, n, lo, h, i, hlo, hlt => by
    rw [allRangeFuel] at h
    split_ifs at h with hle
    · exact forall_lt_of_allRangeSeq n lo h i hlo hlt
    · rw [Bool.and_eq_true] at h
      by_cases hi : i < lo + n / 2
      · exact forall_lt_of_allRangeFuel fuel (n / 2) lo h.1 i hlo hi
      · exact forall_lt_of_allRangeFuel fuel (n - n / 2) (lo + n / 2) h.2 i
          (by omega) (by omega)

private def allRange (p : ℕ → Bool) (n : ℕ) : Bool :=
  allRangeFuel p 10 0 n

private lemma forall_lt_of_allRange {p : ℕ → Bool} {n : ℕ} (h : allRange p n = true)
    (i : ℕ) (hi : i < n) : p i = true :=
  forall_lt_of_allRangeFuel 10 n 0 h i (Nat.zero_le _) (by simpa using hi)

private def sumProdAux (c g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumProdAux c g k + c k * g k

private lemma sumProdAux_congr {c f₁ f₂ : ℕ → ℕ} :
    ∀ k : ℕ, (∀ i < k, f₁ i = f₂ i) → sumProdAux c f₁ k = sumProdAux c f₂ k
  | 0, _ => rfl
  | k + 1, h => by
    rw [sumProdAux, sumProdAux, sumProdAux_congr k (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

private lemma sumProdAux_mem_closure {e : ℕ} {g : Fin e → ℕ} {c : ℕ → ℕ} :
    ∀ {k : ℕ}, k ≤ e →
      sumProdAux c (fun i ↦ if hi : i < e then g ⟨i, hi⟩ else 0) k ∈
        AddSubmonoid.closure (Set.range g)
  | 0, _ => (AddSubmonoid.closure (Set.range g)).zero_mem
  | k + 1, hk => by
    rw [sumProdAux]
    refine (AddSubmonoid.closure (Set.range g)).add_mem
      (sumProdAux_mem_closure (Nat.le_of_succ_le hk)) ?_
    have hlt : k < e := hk
    simp only [hlt, ↓reduceDIte]
    have hmem : g ⟨k, hlt⟩ ∈ AddSubmonoid.closure (Set.range g) :=
      AddSubmonoid.subset_closure ⟨⟨k, hlt⟩, rfl⟩
    simpa [smul_eq_mul] using (AddSubmonoid.closure (Set.range g)).nsmul_mem hmem (c k)

private def sumRangeSeq (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f lo + sumRangeSeq f (lo + 1) n

private lemma sumRangeSeq_eq_sum_Ico (f : ℕ → ℕ) :
    ∀ n lo : ℕ, sumRangeSeq f lo n = ∑ k ∈ Finset.Ico lo (lo + n), f k
  | 0, lo => by simp [sumRangeSeq]
  | n + 1, lo => by
    rw [sumRangeSeq, sumRangeSeq_eq_sum_Ico f n (lo + 1)]
    have h1 : lo ≤ lo + 1 := by omega
    have h2 : lo + 1 ≤ lo + (n + 1) := by omega
    have heq : lo + 1 + n = lo + (n + 1) := by omega
    rw [heq, ← Finset.sum_Ico_consecutive f h1 h2]
    simp

private def sumRangeFuel (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, n => sumRangeSeq f lo n
  | fuel + 1, lo, n =>
    if n ≤ 1 then sumRangeSeq f lo n
    else
      let half := n / 2
      sumRangeFuel f fuel lo half + sumRangeFuel f fuel (lo + half) (n - half)

private lemma sumRangeFuel_eq_sum_Ico (f : ℕ → ℕ) :
    ∀ fuel n lo : ℕ, sumRangeFuel f fuel lo n = ∑ k ∈ Finset.Ico lo (lo + n), f k
  | 0, n, lo => sumRangeSeq_eq_sum_Ico f n lo
  | fuel + 1, n, lo => by
    rw [sumRangeFuel]
    split_ifs with hle
    · exact sumRangeSeq_eq_sum_Ico f n lo
    · dsimp only
      rw [sumRangeFuel_eq_sum_Ico f fuel (n / 2) lo,
        sumRangeFuel_eq_sum_Ico f fuel (n - n / 2) (lo + n / 2)]
      have h1 : lo ≤ lo + n / 2 := by omega
      have h2 : lo + n / 2 ≤ lo + n := by omega
      have heq : lo + n / 2 + (n - n / 2) = lo + n := by omega
      rw [heq, Finset.sum_Ico_consecutive f h1 h2]

private lemma sumRangeFuel_zero_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    sumRangeFuel f 10 0 n = ∑ k ∈ Finset.range n, f k := by
  rw [sumRangeFuel_eq_sum_Ico, zero_add, Nat.Ico_zero_eq_range]

private def inTable (ap : OctTrie ℕ) (m₀ n : ℕ) : Bool :=
  Nat.ble (ap.get (n % m₀)) n

private lemma inTable_eq_true_iff (ap : OctTrie ℕ) (m₀ n : ℕ) :
    inTable ap m₀ n = true ↔ ap.get (n % m₀) ≤ n := by
  simp [inTable, Nat.ble_eq]

private lemma div_lt_of_lt_of_mod_eq {a b m : ℕ}
    (hmod : a % m = b % m) (hlt : a < b) : a / m < b / m := by
  by_contra! hge
  have hmul : m * (b / m) ≤ m * (a / m) := Nat.mul_le_mul_left m hge
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  set qa := a / m; set qb := b / m; set ra := a % m; set rb := b % m
  omega

private lemma add_le_of_lt_of_mod_eq {a b m : ℕ}
    (hmod : a % m = b % m) (hlt : a < b) : a + m ≤ b := by
  have hdiv := div_lt_of_lt_of_mod_eq hmod hlt
  have hmul : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hdiv
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  rw [mul_add, mul_one] at hmul
  set qa := a / m; set qb := b / m; set ra := a % m; set rb := b % m
  omega

private lemma div_le_of_le_of_mod_eq {a b m : ℕ} (hm : 0 < m)
    (hmod : a % m = b % m) (hle : a ≤ b) : a / m ≤ b / m := by
  by_contra! hlt
  have hmul : m * (b / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m hlt
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  rw [mul_add, mul_one] at hmul
  set qa := a / m; set qb := b / m; set ra := a % m; set rb := b % m
  have : 0 < m := hm
  omega

private def checkRow (m₀ e : ℕ) (gv ap : OctTrie ℕ)
    (wit : OctTrie (OctTrie ℕ)) (F : ℕ) (pf : List ℕ) (failJ : OctTrie ℕ) (r : ℕ) : Bool :=
  (ap.get r % m₀ == r) &&
  (sumProdAux (wit.get r).get gv.get e == ap.get r) &&
  allRange (fun j ↦ Nat.ble (ap.get ((r + gv.get j) % m₀)) (ap.get r + gv.get j)) e &&
  Nat.ble (ap.get r) (F + m₀) &&
  ((r == 0) || Nat.ble m₀ (ap.get r)) &&
  (Nat.ble (ap.get r) m₀ || pf.contains (ap.get r - m₀) ||
    (Nat.ble (failJ.get r + 1) e &&
      !(inTable ap m₀ (ap.get r - m₀ + gv.get (failJ.get r)))))

private def checkAperyTable (m₀ e : ℕ) (gv ap : OctTrie ℕ)
    (wit : OctTrie (OctTrie ℕ)) (F : ℕ) (pf : List ℕ) (failJ : OctTrie ℕ)
    (expectedGenus : ℕ) : Bool :=
  decide (0 < m₀) &&
  decide (0 < e) &&
  (gv.get 0 == m₀) &&
  (ap.get 0 == 0) &&
  decide (0 < F) &&
  !(inTable ap m₀ F) &&
  (sumRangeFuel (fun r ↦ ap.get r / m₀) 10 0 m₀ == expectedGenus) &&
  allRange (fun j ↦ Nat.ble 1 (gv.get j)) e &&
  allRange (checkRow m₀ e gv ap wit F pf failJ) m₀ &&
  pf.all (fun p ↦ !(inTable ap m₀ p) && allRange (fun j ↦ inTable ap m₀ (p + gv.get j)) e)

private lemma apery_table_mem_iff {m₀ e : ℕ} {g : Fin e → ℕ} {gv ap : OctTrie ℕ}
    {wit : OctTrie (OctTrie ℕ)} {F : ℕ} {pf : List ℕ}
    {failJ : OctTrie ℕ} {expectedGenus : ℕ}
    (hgv : ∀ j : Fin e, gv.get j.1 = g j)
    (hchk : checkAperyTable m₀ e gv ap wit F pf failJ expectedGenus = true) :
    0 < m₀ ∧ 0 < e ∧ m₀ ∈ AddSubmonoid.closure (Set.range g) ∧
      (∀ s : ℕ, s ∈ AddSubmonoid.closure (Set.range g) ↔ ap.get (s % m₀) ≤ s) := by
  simp only [checkAperyTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm0, he0⟩, hm0_eq⟩, hap0⟩, _⟩, _⟩, _⟩, _⟩, hrows_all⟩, _⟩
  have hrow : ∀ r : ℕ, r < m₀ → checkRow m₀ e gv ap wit F pf failJ r = true :=
    forall_lt_of_allRange hrows_all
  have hm0_mem : m₀ ∈ AddSubmonoid.closure (Set.range g) := by
    have h0 : g ⟨0, he0⟩ = m₀ := by simpa [hm0_eq] using (hgv ⟨0, he0⟩).symm
    exact h0 ▸ AddSubmonoid.subset_closure ⟨⟨0, he0⟩, rfl⟩
  have hap_mem : ∀ r : ℕ, r < m₀ → ap.get r ∈ AddSubmonoid.closure (Set.range g) := by
    intro r hr
    have hrr := hrow r hr
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at hrr
    have hsum : sumProdAux (wit.get r).get gv.get e = ap.get r := hrr.1.1.1.1.2
    have hcongr : sumProdAux (wit.get r).get gv.get e =
        sumProdAux (wit.get r).get (fun i ↦ if hi : i < e then g ⟨i, hi⟩ else 0) e :=
      sumProdAux_congr e fun i hi ↦ by simp [hi, hgv ⟨i, hi⟩]
    rw [← hsum, hcongr]
    exact sumProdAux_mem_closure le_rfl
  have hstep : ∀ r j : ℕ, r < m₀ → j < e →
      ap.get ((r + gv.get j) % m₀) ≤ ap.get r + gv.get j := by
    intro r j hr hj
    have hrr := hrow r hr
    simp only [checkRow, Bool.and_eq_true] at hrr
    exact Nat.ble_eq.mp (forall_lt_of_allRange hrr.1.1.1.2 j hj)
  have hmod_r : ∀ r : ℕ, r < m₀ → ap.get r % m₀ = r := by
    intro r hr
    have hrr := hrow r hr
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at hrr
    exact hrr.1.1.1.1.1
  refine ⟨hm0, he0, hm0_mem, fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · have hP : ∀ y ∈ AddSubmonoid.closure (Set.range g),
        ∀ x : ℕ, ap.get (x % m₀) ≤ x → ap.get ((x + y) % m₀) ≤ x + y := by
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        intro x hx
        have hrx : x % m₀ < m₀ := Nat.mod_lt x hm0
        have hs1 := hstep (x % m₀) j.1 hrx j.2
        rw [hgv j] at hs1
        rw [← Nat.mod_add_mod]
        exact le_trans hs1 (Nat.add_le_add_right hx (g j))
      | zero =>
        intro x hx
        simpa using hx
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        intro x hx
        rw [← add_assoc]
        exact ih₂ (x + y₁) (ih₁ x hx)
    have h0 : ap.get (0 % m₀) ≤ 0 := by simp [Nat.zero_mod, hap0]
    simpa using hP s hs 0 h0
  · set r := s % m₀
    have hr : r < m₀ := Nat.mod_lt s hm0
    have hr_mem := hap_mem r hr
    have hap_mod : ap.get r % m₀ = s % m₀ := hmod_r r hr
    have hdiv : ap.get r / m₀ ≤ s / m₀ := div_le_of_le_of_mod_eq hm0 hap_mod hs
    have hdecomp : s = ap.get r + (s / m₀ - ap.get r / m₀) * m₀ := by
      have hs_dm := Nat.div_add_mod s m₀
      have ha_dm := Nat.div_add_mod (ap.get r) m₀
      have hmul : (s / m₀ - ap.get r / m₀) * m₀ = s / m₀ * m₀ - ap.get r / m₀ * m₀ :=
        Nat.sub_mul _ _ _
      have hle_mul : ap.get r / m₀ * m₀ ≤ s / m₀ * m₀ := Nat.mul_le_mul_right m₀ hdiv
      rw [mul_comm m₀ _] at hs_dm ha_dm
      set qs := s / m₀; set qa := ap.get r / m₀; set rs := s % m₀; set ra := ap.get r % m₀
      omega
    rw [hdecomp]
    exact (AddSubmonoid.closure (Set.range g)).add_mem hr_mem
      (by simpa [smul_eq_mul] using
        (AddSubmonoid.closure (Set.range g)).nsmul_mem hm0_mem (s / m₀ - ap.get r / m₀))

private lemma apery_table_summary {m₀ e : ℕ} {g : Fin e → ℕ} {gv ap : OctTrie ℕ}
    {wit : OctTrie (OctTrie ℕ)} {F : ℕ} {pf : List ℕ}
    {failJ : OctTrie ℕ} {expectedGenus : ℕ}
    (hgv : ∀ j : Fin e, gv.get j.1 = g j)
    (hpf_nodup : pf.Nodup)
    (hchk : checkAperyTable m₀ e gv ap wit F pf failJ expectedGenus = true) :
    let S := AddSubmonoid.closure (Set.range g)
    S.IsNumericalSemigroup ∧
    S.numericalFrobenius = (F : ℤ) ∧
    S.pseudoFrobeniusSet = {x : ℤ | ∃ p ∈ pf, (p : ℤ) = x} ∧
    S.numericalType = pf.length ∧
    S.numericalGenus = expectedGenus ∧
    S.sporadicCount = F + 1 - expectedGenus ∧
    (∀ s ∈ S, s ≠ 0 → m₀ ≤ s) ∧
    (∀ s : ℕ, s ∈ S ↔ ap.get (s % m₀) ≤ s) := by
  obtain ⟨hm0, he0, hm0_mem, hmem⟩ := apery_table_mem_iff hgv hchk
  have hchk' := hchk
  simp only [checkAperyTable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at hchk'
  rcases hchk' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hF_pos⟩, hF_false⟩, hgenus_eq⟩, hg_pos_all⟩, hrows_all⟩, hpf_chk⟩
  have hg_pos : ∀ j : Fin e, 0 < g j := fun j ↦ by
    have hble := forall_lt_of_allRange hg_pos_all j.1 j.2
    have h1 : 1 ≤ gv.get j.1 := Nat.ble_eq.mp hble
    rw [hgv j] at h1
    exact h1
  have hrow : ∀ r : ℕ, r < m₀ → checkRow m₀ e gv ap wit F pf failJ r = true :=
    forall_lt_of_allRange hrows_all
  have hmod_r : ∀ r : ℕ, r < m₀ → ap.get r % m₀ = r := fun r hr ↦ by
    have hrr := hrow r hr
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at hrr
    exact hrr.1.1.1.1.1
  have hle_Fm0 : ∀ r : ℕ, r < m₀ → ap.get r ≤ F + m₀ := fun r hr ↦ by
    have hrr := hrow r hr
    simp only [checkRow, Bool.and_eq_true, Nat.ble_eq] at hrr
    exact hrr.1.1.2
  have hge_m0_r : ∀ r : ℕ, r < m₀ → r ≠ 0 → m₀ ≤ ap.get r := fun r hr hr0 ↦ by
    have hrr := hrow r hr
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hrr
    rcases hrr.1.2 with rfl | hble
    · exact absurd rfl hr0
    · exact hble
  have hge_m0 : ∀ s ∈ AddSubmonoid.closure (Set.range g), s ≠ 0 → m₀ ≤ s := by
    intro s hs hs0
    have hle := (hmem s).mp hs
    by_cases hmod0 : s % m₀ = 0
    · have hs_dm := Nat.div_add_mod s m₀
      rw [hmod0, add_zero] at hs_dm
      have hdiv_pos : 0 < s / m₀ := by
        by_contra h0
        have hdiv0 : s / m₀ = 0 := Nat.eq_zero_of_not_pos h0
        rw [hdiv0, mul_zero] at hs_dm
        exact hs0 hs_dm.symm
      have : m₀ * 1 ≤ m₀ * (s / m₀) := Nat.mul_le_mul_left m₀ hdiv_pos
      set q := s / m₀
      omega
    · exact le_trans (hge_m0_r (s % m₀) (Nat.mod_lt s hm0) hmod0) hle
  have hnum : (AddSubmonoid.closure (Set.range g)).IsNumericalSemigroup := by
    rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound]
    refine ⟨F + m₀, fun n hn ↦ (hmem n).mpr ?_⟩
    exact le_trans (hle_Fm0 (n % m₀) (Nat.mod_lt n hm0)) hn
  have hF_not : F ∉ AddSubmonoid.closure (Set.range g) := by
    intro hF
    have hle := (hmem F).mp hF
    have hble : inTable ap m₀ F = true := (inTable_eq_true_iff ap m₀ F).mpr hle
    rw [hF_false] at hble
    exact Bool.false_ne_true hble
  have hF_gt : ∀ k > F, k ∈ AddSubmonoid.closure (Set.range g) := by
    intro k hk
    rw [hmem]
    set r := k % m₀
    have hr : r < m₀ := Nat.mod_lt k hm0
    have hle := hle_Fm0 r hr
    have hmod := hmod_r r hr
    by_contra! hlt
    have hadd := add_le_of_lt_of_mod_eq (by rw [hmod]) hlt
    omega
  have hfrob : (AddSubmonoid.closure (Set.range g)).numericalFrobenius = (F : ℤ) :=
    (AddSubmonoid.numericalFrobenius_eq_natCast_iff _ F).mpr ⟨hF_not, hF_gt⟩
  have hne_top : AddSubmonoid.closure (Set.range g) ≠ ⊤ := fun htop ↦ by
    have hFt : F ∈ AddSubmonoid.closure (Set.range g) := htop ▸ trivial
    exact hF_not hFt
  have hap_set : (AddSubmonoid.closure (Set.range g)).aperySet m₀ =
      Set.range (fun r : Fin m₀ ↦ ap.get r.1) := by
    ext s
    rw [AddSubmonoid.mem_aperySet_iff_sub, Set.mem_range]
    constructor
    · rintro ⟨hs, hsub⟩
      have hle := (hmem s).mp hs
      set r : Fin m₀ := ⟨s % m₀, Nat.mod_lt s hm0⟩
      refine ⟨r, ?_⟩
      by_contra hne
      have hlt : ap.get r.1 < s := lt_of_le_of_ne hle hne
      have hmod := hmod_r r.1 r.2
      have hadd := add_le_of_lt_of_mod_eq (by rw [hmod]) hlt
      have hm_le : m₀ ≤ s := by omega
      have hsub_le : ap.get r.1 ≤ s - m₀ := by omega
      have hsub_mod : (s - m₀) % m₀ = r.1 := by
        have hadd_s : (s - m₀) + m₀ = s := Nat.sub_add_cancel hm_le
        calc (s - m₀) % m₀ = ((s - m₀) + m₀) % m₀ := (Nat.add_mod_right (s - m₀) m₀).symm
          _ = r.1 := by rw [hadd_s]
      have hsub_mem : s - m₀ ∈ AddSubmonoid.closure (Set.range g) := by
        rw [hmem, hsub_mod]
        exact hsub_le
      exact hsub hm_le hsub_mem
    · rintro ⟨r, rfl⟩
      have hmod := hmod_r r.1 r.2
      refine ⟨(hmem _).mpr (by rw [hmod]), fun hm_le hsub_mem ↦ ?_⟩
      have hsub_mod : (ap.get r.1 - m₀) % m₀ = r.1 := by
        have hadd : (ap.get r.1 - m₀) + m₀ = ap.get r.1 := Nat.sub_add_cancel hm_le
        calc (ap.get r.1 - m₀) % m₀ = ((ap.get r.1 - m₀) + m₀) % m₀ :=
            (Nat.add_mod_right _ m₀).symm
          _ = r.1 := by rw [hadd, hmod]
      have hle_sub := (hmem _).mp hsub_mem
      rw [hsub_mod] at hle_sub
      omega
  have hinj_ap : Function.Injective (fun r : Fin m₀ ↦ ap.get r.1) := by
    intro r₁ r₂ heq
    have hm1 := hmod_r r₁.1 r₁.2
    have hm2 := hmod_r r₂.1 r₂.2
    dsimp only at heq
    exact Fin.ext (by rw [← hm1, heq, hm2])
  have hgenus : (AddSubmonoid.closure (Set.range g)).numericalGenus = expectedGenus := by
    rw [AddSubmonoid.numericalGenus_eq_sum_aperySet_div hnum hm0_mem hm0]
    have htofin : (hnum.finite_aperySet m₀).toFinset =
        Finset.univ.image (fun r : Fin m₀ ↦ ap.get r.1) := by
      ext w
      simp [hap_set]
    rw [htofin, Finset.sum_image (fun a _ b _ hab ↦ hinj_ap hab),
      Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ap.get r / m₀) m₀,
      ← sumRangeFuel_zero_eq_sum_range, hgenus_eq]
  have hcond : (AddSubmonoid.closure (Set.range g)).numericalConductor = F + 1 := by
    have h1 := AddSubmonoid.numericalFrobenius_add_one (AddSubmonoid.closure (Set.range g))
    rw [hfrob] at h1
    omega
  have hspor : (AddSubmonoid.closure (Set.range g)).sporadicCount = F + 1 - expectedGenus := by
    have hpart := AddSubmonoid.numericalGenus_add_sporadicCount hnum
    omega
  have hpf_all : ∀ p ∈ pf,
      p ∉ AddSubmonoid.closure (Set.range g) ∧
        ∀ j : Fin e, p + g j ∈ AddSubmonoid.closure (Set.range g) := by
    have hall := List.all_eq_true.mp hpf_chk
    intro p hp
    have hp_ok := hall p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_ok
    have hnot_in : p ∉ AddSubmonoid.closure (Set.range g) := by
      intro hmem_p
      have hble : inTable ap m₀ p = true := (inTable_eq_true_iff ap m₀ p).mpr ((hmem p).mp hmem_p)
      rw [hp_ok.1] at hble
      exact Bool.false_ne_true hble
    refine ⟨hnot_in, fun j ↦ (hmem _).mpr ?_⟩
    rw [← hgv j]
    exact (inTable_eq_true_iff ap m₀ _).mp (forall_lt_of_allRange hp_ok.2 j.1 j.2)
  have hsucc_decomp : ∀ s ∈ AddSubmonoid.closure (Set.range g), s ≠ 0 →
      ∃ j : Fin e, ∃ s' ∈ AddSubmonoid.closure (Set.range g), s = g j + s' := by
    intro s hs hs0
    induction hs using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact ⟨j, 0, AddSubmonoid.zero_mem _, by ring⟩
    | zero => exact absurd rfl hs0
    | add a b ha hb iha ihb =>
      by_cases ha0 : a = 0
      · subst ha0
        simpa using ihb (by simpa using hs0)
      · obtain ⟨j, s', hs', rfl⟩ := iha ha0
        exact ⟨j, s' + b, (AddSubmonoid.closure (Set.range g)).add_mem hs' hb, by ring⟩
  have hpf_set : (AddSubmonoid.closure (Set.range g)).pseudoFrobeniusSet =
      {x : ℤ | ∃ p ∈ pf, (p : ℤ) = x} := by
    ext x
    rw [AddSubmonoid.mem_pseudoFrobeniusSet_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hx_pos := AddSubmonoid.pos_of_mem_pseudoFrobeniusSet hnum hne_top hx
      set n := x.toNat
      have hn_eq : (n : ℤ) = x := Int.toNat_of_nonneg hx_pos.le
      have hn_pos : 0 < n := by omega
      have hn_not : n ∉ AddSubmonoid.closure (Set.range g) := fun hnS ↦
        hx.1 n hnS hn_eq
      obtain ⟨t, htS, hteq⟩ := hx.2 m₀ hm0_mem hm0.ne'
      have hnm_mem : n + m₀ ∈ AddSubmonoid.closure (Set.range g) := by
        have htn : t = n + m₀ := by omega
        exact htn ▸ htS
      set r := n % m₀
      have hr : r < m₀ := Nat.mod_lt n hm0
      have hnm_mod : (n + m₀) % m₀ = r := Nat.add_mod_right n m₀
      have hle_nm : ap.get r ≤ n + m₀ := by
        rw [← hnm_mod]
        exact (hmem (n + m₀)).mp hnm_mem
      have hlt_n : n < ap.get r := by
        by_contra! hle
        exact hn_not ((hmem n).mpr hle)
      have hmod := hmod_r r hr
      have hap_eq : ap.get r = n + m₀ := by
        have hadd := add_le_of_lt_of_mod_eq (by rw [hmod]) hlt_n
        omega
      have hn_sub : ap.get r - m₀ = n := by omega
      have hrr := hrow r hr
      simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hrr
      rcases hrr.2 with (hle_m0 | hcontains) | ⟨hj_lt, hnot_in⟩
      · omega
      · refine ⟨n, List.contains_iff_mem.mp (hn_sub ▸ hcontains), hn_eq⟩
      · have hj_lt' : failJ.get r < e := by omega
        let j : Fin e := ⟨failJ.get r, hj_lt'⟩
        have hgj : gv.get (failJ.get r) = g j := hgv j
        obtain ⟨u, huS, hueq⟩ := hx.2 (g j) (AddSubmonoid.subset_closure ⟨j, rfl⟩) (hg_pos j).ne'
        have hun_mem : n + g j ∈ AddSubmonoid.closure (Set.range g) := by
          have : u = n + g j := by omega
          exact this ▸ huS
        have hle_gj := (hmem (n + g j)).mp hun_mem
        rw [← hn_sub, ← hgj] at hle_gj
        have hble : inTable ap m₀ (ap.get r - m₀ + gv.get (failJ.get r)) = true :=
          (inTable_eq_true_iff ap m₀ _).mpr hle_gj
        rw [hnot_in] at hble
        exact absurd hble Bool.false_ne_true
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp_not, hp_add⟩ := hpf_all p hp
      refine ⟨fun s hs heq ↦ hp_not ((by omega : p = s) ▸ hs), fun s hs hs0 ↦ ?_⟩
      obtain ⟨j, s', hs', rfl⟩ := hsucc_decomp s hs hs0
      refine ⟨p + g j + s', (AddSubmonoid.closure (Set.range g)).add_mem (hp_add j) hs', ?_⟩
      omega
  have htype : (AddSubmonoid.closure (Set.range g)).numericalType = pf.length := by
    rw [AddSubmonoid.numericalType_def, hpf_set]
    have himg : {x : ℤ | ∃ p ∈ pf, (p : ℤ) = x} = Nat.cast '' (pf.toFinset : Set ℕ) := by
      ext x
      simp [Set.mem_image]
    rw [himg, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hpf_nodup]
  exact ⟨hnum, hfrob, hpf_set, htype, hgenus, hspor, hge_m0, hmem⟩

end AperyTableHelper

section Example1

/-- The numerical semigroup `⟨5, 12, 13⟩`. -/
def ex1Semigroup : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({5, 12, 13} : Set ℕ)

/-- Definitional unfolding of `ex1Semigroup`. -/
theorem ex1Semigroup_def :
    ex1Semigroup = AddSubmonoid.closure ({5, 12, 13} : Set ℕ) := by rfl

/-- The generator tuple `![5, 12, 13]`. -/
def ex1Gen : Fin 3 → ℕ := ![5, 12, 13]

/-- Definitional unfolding of `ex1Gen`. -/
theorem ex1Gen_def : ex1Gen = ![5, 12, 13] := by rfl

/-- The `3 × 3` RF-matrix for `19` with respect to `⟨5, 12, 13⟩`. -/
def ex1Matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![-1, 2, 0], ![1, -1, 2], ![4, 1, -1]]

/-- Definitional unfolding of `ex1Matrix`. -/
theorem ex1Matrix_def :
    ex1Matrix = Matrix.of ![![-1, 2, 0], ![1, -1, 2], ![4, 1, -1]] := by rfl

private lemma ex1Semigroup_eq_closure_range :
    ex1Semigroup = AddSubmonoid.closure (Set.range ex1Gen) := by
  rw [ex1Semigroup_def]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.isValue, ex1Gen, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private def ex1Gv : OctTrie ℕ := o8 5 12 13 0 0 0 0 0
private def ex1Ap : OctTrie ℕ :=
  o8 0 26 12 13 24 0 0 0
private def ex1Wit : OctTrie (OctTrie ℕ) :=
  oW (w3 0 0 0) (w3 0 0 2) (w3 0 1 0) (w3 0 0 1) (w3 0 2 0) (w3 0 0 0) (w3 0 0 0) (w3 0 0 0)
private def ex1FailJ : OctTrie ℕ :=
  o8 0 0 1 2 0 0 0 0

private lemma ex1_table_valid :
    checkAperyTable 5 3 ex1Gv ex1Ap ex1Wit 21 [19, 21] ex1FailJ 13 = true := by rfl

private lemma ex1_summary :
    ex1Semigroup.IsNumericalSemigroup ∧
    ex1Semigroup.numericalFrobenius = (21 : ℤ) ∧
    ex1Semigroup.pseudoFrobeniusSet = {x : ℤ | ∃ p ∈ ([19, 21] : List ℕ), (p : ℤ) = x} ∧
    ex1Semigroup.numericalType = 2 ∧
    ex1Semigroup.numericalGenus = 13 ∧
    ex1Semigroup.sporadicCount = 9 ∧
    (∀ s ∈ ex1Semigroup, s ≠ 0 → 5 ≤ s) ∧
    (∀ s : ℕ, s ∈ ex1Semigroup ↔ ex1Ap.get (s % 5) ≤ s) := by
  rw [ex1Semigroup_eq_closure_range]
  exact apery_table_summary (fun j ↦ by fin_cases j <;> rfl) (by decide) ex1_table_valid

/-- `⟨5, 12, 13⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_ex1 : ex1Semigroup.IsNumericalSemigroup :=
  ex1_summary.1

/-- `19` is a pseudo-Frobenius number of `⟨5, 12, 13⟩`. -/
theorem mem_pseudoFrobeniusSet_ex1 : (19 : ℤ) ∈ ex1Semigroup.pseudoFrobeniusSet := by
  rw [ex1_summary.2.2.1]
  exact ⟨19, by simp, rfl⟩

/-- `ex1Matrix` is an RF-matrix for `19` with respect to `⟨5, 12, 13⟩`. -/
theorem isRFMatrix_ex1 : IsRFMatrix ex1Semigroup ex1Gen 19 ex1Matrix := by
  rw [isRFMatrix_iff]
  intro i
  have hmem : ∀ s : ℕ, s ∈ ex1Semigroup ↔ ex1Ap.get (s % 5) ≤ s := ex1_summary.2.2.2.2.2.2.2
  have h19 : 19 ∉ ex1Semigroup := fun h ↦ by
    have := (hmem 19).mp h
    revert this; decide
  have hdiag : ex1Matrix i i = -1 := by fin_cases i <;> rfl
  have hsum : ∑ j : Fin 3, ex1Matrix i j * (ex1Gen j : ℤ) = 19 := by
    fin_cases i <;> simp [ex1Matrix, ex1Gen, Fin.sum_univ_three]
  have hnonneg : ∀ j : Fin 3, j ≠ i → 0 ≤ ex1Matrix i j := by
    intro j hj
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | simp [ex1Matrix]
  refine ⟨?_, ?_, hnonneg, hsum⟩
  · have hpos : ∀ j : Fin 3,
        (if j = i then (0 : ℕ) else (ex1Matrix i j).toNat) * ex1Gen j ∈ ex1Semigroup := by
      intro j
      split_ifs
      · simp
      · rw [ex1Semigroup_eq_closure_range]
        simpa [smul_eq_mul] using
          (AddSubmonoid.closure (Set.range ex1Gen)).nsmul_mem
            (AddSubmonoid.subset_closure ⟨j, rfl⟩) _
    refine ⟨∑ j : Fin 3, (if j = i then 0 else (ex1Matrix i j).toNat) * ex1Gen j,
      ex1Semigroup.sum_mem (fun j _ ↦ hpos j), ?_⟩
    fin_cases i <;> simp [ex1Matrix, ex1Gen, Fin.sum_univ_three]
  · intro s hs heq
    rw [hdiag] at heq
    have hs19 : s = 19 := by omega
    exact h19 (hs19 ▸ hs)

end Example1

section Example2

/-- The numerical semigroup `⟨64, 67, 91, 138, 150⟩`. -/
def ex2Semigroup : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({64, 67, 91, 138, 150} : Set ℕ)

/-- Definitional unfolding of `ex2Semigroup`. -/
theorem ex2Semigroup_def :
    ex2Semigroup = AddSubmonoid.closure ({64, 67, 91, 138, 150} : Set ℕ) := by rfl

/-- The minimal generator tuple `![64, 67, 91, 138, 150]`. -/
def ex2Gen : Fin 5 → ℕ := ![64, 67, 91, 138, 150]

/-- Definitional unfolding of `ex2Gen`. -/
theorem ex2Gen_def : ex2Gen = ![64, 67, 91, 138, 150] := by rfl

/-- The literal `5 × 5` matrix printed in the source for `327` in `⟨64, 67, 91, 138, 150⟩`,
whose third row `(0, 4, -1, 0, 2)` sums to `477 ≠ 327`. -/
def ex2MatrixLiteral : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![
    ![-1, 0, 1, 0, 2],
    ![4, -1, 0, 1, 0],
    ![0, 4, -1, 0, 2],
    ![3, 0, 3, -1, 0],
    ![0, 3, 0, 2, -1]]

/-- Definitional unfolding of `ex2MatrixLiteral`. -/
theorem ex2MatrixLiteral_def :
    ex2MatrixLiteral = Matrix.of ![
      ![-1, 0, 1, 0, 2],
      ![4, -1, 0, 1, 0],
      ![0, 4, -1, 0, 2],
      ![3, 0, 3, -1, 0],
      ![0, 3, 0, 2, -1]] := by rfl

/-- The repaired `5 × 5` RF-matrix for `327` in `⟨64, 67, 91, 138, 150⟩`, with entry `(2, 4)`
corrected from `2` to `1`. -/
def ex2Matrix : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![
    ![-1, 0, 1, 0, 2],
    ![4, -1, 0, 1, 0],
    ![0, 4, -1, 0, 1],
    ![3, 0, 3, -1, 0],
    ![0, 3, 0, 2, -1]]

/-- Definitional unfolding of `ex2Matrix`. -/
theorem ex2Matrix_def :
    ex2Matrix = Matrix.of ![
      ![-1, 0, 1, 0, 2],
      ![4, -1, 0, 1, 0],
      ![0, 4, -1, 0, 1],
      ![3, 0, 3, -1, 0],
      ![0, 3, 0, 2, -1]] := by rfl

private lemma ex2Semigroup_eq_closure_range :
    ex2Semigroup = AddSubmonoid.closure (Set.range ex2Gen) := by
  rw [ex2Semigroup_def]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.isValue, ex2Gen, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private def ex2Gv : OctTrie ℕ := o8 64 67 91 138 150 0 0 0

private def ex2Ap : OctTrie ℕ :=
  .node (o8 0 584 272 536 288 296 560 568) (o8 513 201 273 217 225 489 241 249)
    (o8 450 138 402 410 418 426 434 442) (o8 67 651 339 91 355 363 627 379)
    (o8 580 268 276 284 292 300 308 316) (o8 517 205 469 477 229 493 501 509)
    (o8 134 718 150 158 422 430 182 446) (o8 391 335 343 351 359 367 375 383)

private def ex2Wit : OctTrie (OctTrie ℕ) :=
  .node
    (oW (w5 0 0 0 0 0) (w5 0 2 0 0 3) (w5 0 2 0 1 0) (w5 0 8 0 0 0) (w5 0 0 0 1 1)
      (w5 0 1 1 1 0) (w5 0 2 0 2 1) (w5 0 4 0 0 2))
    (oW (w5 0 2 1 1 1) (w5 0 3 0 0 0) (w5 0 0 3 0 0) (w5 0 1 0 0 1) (w5 0 2 1 0 0)
      (w5 0 3 0 1 1) (w5 0 0 1 0 1) (w5 0 1 2 0 0))
    (oW (w5 0 0 0 0 3) (w5 0 0 0 1 0) (w5 0 6 0 0 0) (w5 0 2 0 2 0) (w5 0 4 0 0 1)
      (w5 0 0 0 2 1) (w5 0 2 0 0 2) (w5 0 3 1 0 1))
    (oW (w5 0 1 0 0 0) (w5 0 3 0 0 3) (w5 0 3 0 1 0) (w5 0 0 1 0 0) (w5 0 1 0 1 1)
      (w5 0 2 1 1 0) (w5 0 3 0 2 1) (w5 0 0 1 1 1))
    (oW (w5 0 3 1 1 1) (w5 0 4 0 0 0) (w5 0 0 0 2 0) (w5 0 2 0 0 1) (w5 0 3 1 0 0)
      (w5 0 0 0 0 2) (w5 0 1 1 0 1) (w5 0 2 2 0 0))
    (oW (w5 0 1 0 0 3) (w5 0 1 0 1 0) (w5 0 7 0 0 0) (w5 0 3 0 2 0) (w5 0 0 1 1 0)
      (w5 0 1 0 2 1) (w5 0 3 0 0 2) (w5 0 4 1 0 1))
    (oW (w5 0 2 0 0 0) (w5 0 4 0 0 3) (w5 0 0 0 0 1) (w5 0 1 1 0 0) (w5 0 2 0 1 1)
      (w5 0 3 1 1 0) (w5 0 0 2 0 0) (w5 0 1 1 1 1))
    (oW (w5 0 0 1 0 2) (w5 0 5 0 0 0) (w5 0 1 0 2 0) (w5 0 3 0 0 1) (w5 0 4 1 0 0)
      (w5 0 1 0 0 2) (w5 0 2 1 0 1) (w5 0 3 2 0 0))

private def ex2FailJ : OctTrie ℕ :=
  .node (o8 0 1 1 2 1 1 1 4) (o8 1 1 0 1 1 2 1 1) (o8 1 1 1 1 2 1 1 1) (o8 1 1 2 1 1 1 2 1)
    (o8 3 1 1 1 1 1 1 1) (o8 1 1 1 2 1 1 1 0) (o8 1 0 1 1 1 3 1 1) (o8 0 1 1 1 1 1 1 1)

private lemma ex2_table_valid :
    checkAperyTable 64 5 ex2Gv ex2Ap ex2Wit 654 [209, 327, 445, 654] ex2FailJ 329 = true := by
  rfl

private lemma ex2_summary :
    ex2Semigroup.IsNumericalSemigroup ∧
    ex2Semigroup.numericalFrobenius = (654 : ℤ) ∧
    ex2Semigroup.pseudoFrobeniusSet =
      {x : ℤ | ∃ p ∈ ([209, 327, 445, 654] : List ℕ), (p : ℤ) = x} ∧
    ex2Semigroup.numericalType = 4 ∧
    ex2Semigroup.numericalGenus = 329 ∧
    ex2Semigroup.sporadicCount = 326 ∧
    (∀ s ∈ ex2Semigroup, s ≠ 0 → 64 ≤ s) ∧
    (∀ s : ℕ, s ∈ ex2Semigroup ↔ ex2Ap.get (s % 64) ≤ s) := by
  rw [ex2Semigroup_eq_closure_range]
  exact apery_table_summary (fun j ↦ by fin_cases j <;> rfl) (by decide) ex2_table_valid

/-- `⟨64, 67, 91, 138, 150⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_ex2 : ex2Semigroup.IsNumericalSemigroup :=
  ex2_summary.1

/-- The minimal generating set of `⟨64, 67, 91, 138, 150⟩` is `{64, 67, 91, 138, 150}`. -/
theorem minimalGenerators_ex2 :
    ex2Semigroup.minimalGenerators = ({64, 67, 91, 138, 150} : Set ℕ) := by
  apply Set.Subset.antisymm (AddSubmonoid.minimalGenerators_subset_of_closure_eq rfl)
  have hge64 : ∀ s ∈ ex2Semigroup, s ≠ 0 → 64 ≤ s := ex2_summary.2.2.2.2.2.2.1
  have hmem : ∀ s : ℕ, s ∈ ex2Semigroup ↔ ex2Ap.get (s % 64) ≤ s := ex2_summary.2.2.2.2.2.2.2
  have hchk138 :
      allRange (fun k ↦ !(inTable ex2Ap 64 (64 + k) && inTable ex2Ap 64 (138 - (64 + k)))) 11 =
        true := by
    rfl
  have hchk150 :
      allRange (fun k ↦ !(inTable ex2Ap 64 (64 + k) && inTable ex2Ap 64 (150 - (64 + k)))) 23 =
        true := by
    rfl
  intro x hx
  refine (AddSubmonoid.isMinimalGenerator_iff ex2Semigroup x).mpr
    ⟨AddSubmonoid.subset_closure hx, ?_, fun a ha b hb hapos hbpos hab ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · have ha64 : 64 ≤ a := hge64 a ha hapos.ne'
    have hb64 : 64 ≤ b := hge64 b hb hbpos.ne'
    have hain : inTable ex2Ap 64 a = true := (inTable_eq_true_iff ex2Ap 64 a).mpr ((hmem a).mp ha)
    have hbin : inTable ex2Ap 64 b = true := (inTable_eq_true_iff ex2Ap 64 b).mpr ((hmem b).mp hb)
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have hlt : a - 64 < 11 := by omega
      have hnot := forall_lt_of_allRange hchk138 (a - 64) hlt
      have ha_eq : 64 + (a - 64) = a := by omega
      have hb_eq : 138 - a = b := by omega
      rw [ha_eq, hain, hb_eq, hbin] at hnot
      simp at hnot
    · have hlt : a - 64 < 23 := by omega
      have hnot := forall_lt_of_allRange hchk150 (a - 64) hlt
      have ha_eq : 64 + (a - 64) = a := by omega
      have hb_eq : 150 - a = b := by omega
      rw [ha_eq, hain, hb_eq, hbin] at hnot
      simp at hnot

/-- The embedding dimension of `⟨64, 67, 91, 138, 150⟩` is `5`. -/
theorem embeddingDimension_ex2 : ex2Semigroup.embeddingDimension = 5 := by
  rw [AddSubmonoid.embeddingDimension_def, minimalGenerators_ex2,
    Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

/-- The pseudo-Frobenius set of `⟨64, 67, 91, 138, 150⟩` is `{209, 327, 445, 654}`. -/
theorem pseudoFrobeniusSet_ex2 :
    ex2Semigroup.pseudoFrobeniusSet = ({209, 327, 445, 654} : Set ℤ) := by
  ext x
  rw [ex2_summary.2.2.1]
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨209, Or.inl rfl, rfl⟩
    · exact ⟨327, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨445, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨654, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

/-- The Frobenius number of `⟨64, 67, 91, 138, 150⟩` is `654`. -/
theorem numericalFrobenius_ex2 : ex2Semigroup.numericalFrobenius = 654 :=
  ex2_summary.2.1

/-- The type of `⟨64, 67, 91, 138, 150⟩` is `4`. -/
theorem numericalType_ex2 : ex2Semigroup.numericalType = 4 :=
  ex2_summary.2.2.2.1

/-- `⟨64, 67, 91, 138, 150⟩` is almost symmetric (`2 * 326 + 4 = 655 + 1`). -/
theorem isAlmostSymmetricNumerical_ex2 : ex2Semigroup.IsAlmostSymmetricNumerical := by
  rw [AddSubmonoid.isAlmostSymmetricNumerical_iff_eq isNumericalSemigroup_ex2,
    ex2_summary.2.2.2.2.2.1, numericalType_ex2]
  have h1 := AddSubmonoid.numericalFrobenius_add_one ex2Semigroup
  rw [numericalFrobenius_ex2] at h1
  omega

/-- `209` is a good pseudo-Frobenius number of `⟨64, 67, 91, 138, 150⟩` (`209 = 3 * 91 - 64`). -/
theorem goodPF_209_ex2 : (209 : ℤ) ∈ goodPF ex2Semigroup ex2Gen := by
  rw [mem_goodPF_iff, isGoodPF_iff, pseudoFrobeniusSet_ex2, numericalFrobenius_ex2]
  refine ⟨by simp, by decide, 0, 2, by decide, 3, by decide, Or.inl ?_⟩
  simp [ex2Gen]

/-- `445` is a good pseudo-Frobenius number of `⟨64, 67, 91, 138, 150⟩`
(`654 - 445 = 3 * 91 - 64`). -/
theorem goodPF_445_ex2 : (445 : ℤ) ∈ goodPF ex2Semigroup ex2Gen := by
  rw [mem_goodPF_iff, isGoodPF_iff, pseudoFrobeniusSet_ex2, numericalFrobenius_ex2]
  refine ⟨by simp, by decide, 0, 2, by decide, 3, by decide, Or.inr ?_⟩
  simp [ex2Gen]

/-- `327` is a bad pseudo-Frobenius number of `⟨64, 67, 91, 138, 150⟩`. -/
theorem badPF_327_ex2 : (327 : ℤ) ∈ badPF ex2Semigroup ex2Gen := by
  rw [mem_badPF_iff, pseudoFrobeniusSet_ex2, numericalFrobenius_ex2]
  refine ⟨by simp, by decide, fun hgood ↦ ?_⟩
  rw [isGoodPF_iff, numericalFrobenius_ex2] at hgood
  rcases hgood with ⟨_, _, i, j, _, k, hk, heq | heq⟩ <;>
    (fin_cases i <;> fin_cases j <;> simp [ex2Gen] at heq <;> omega)

/-- Source erratum disproof (`main.tex:176`): the literal printed matrix `ex2MatrixLiteral` is
not an RF-matrix for `327` in `⟨64, 67, 91, 138, 150⟩` since its third row sums to `477 ≠ 327`.
-/
theorem not_isRFMatrix_ex2MatrixLiteral :
    ¬ IsRFMatrix ex2Semigroup ex2Gen 327 ex2MatrixLiteral := by
  intro h
  have hrow := h.row_sum_eq 2
  simp [ex2MatrixLiteral, ex2Gen, Fin.sum_univ_five] at hrow

/-- The repaired matrix `ex2Matrix` is an RF-matrix for `327` in `⟨64, 67, 91, 138, 150⟩` and the
self-pair `(ex2Matrix, ex2Matrix)` satisfies properties `(a)` and `(b)`. -/
theorem rfMatrix_propAB_ex2 :
    IsRFMatrix ex2Semigroup ex2Gen 327 ex2Matrix ∧
      HasPropA ex2Matrix ex2Matrix ∧ HasPropB ex2Matrix ex2Matrix := by
  have hmem : ∀ s : ℕ, s ∈ ex2Semigroup ↔ ex2Ap.get (s % 64) ≤ s := ex2_summary.2.2.2.2.2.2.2
  have h327 : 327 ∉ ex2Semigroup := fun h ↦ by
    have := (hmem 327).mp h
    revert this; decide
  rw [isRFMatrix_iff, hasPropA_iff, hasPropB_iff, hasTwoPosTwoZeroLines_iff]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have hdiag : ex2Matrix i i = -1 := by fin_cases i <;> rfl
    have hsum : ∑ j : Fin 5, ex2Matrix i j * (ex2Gen j : ℤ) = 327 := by
      fin_cases i <;> simp [ex2Matrix, ex2Gen, Fin.sum_univ_five]
    have hnonneg : ∀ j : Fin 5, j ≠ i → 0 ≤ ex2Matrix i j := by
      intro j hj
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | simp [ex2Matrix]
    refine ⟨?_, ?_, hnonneg, hsum⟩
    · have hpos : ∀ j : Fin 5,
          (if j = i then (0 : ℕ) else (ex2Matrix i j).toNat) * ex2Gen j ∈ ex2Semigroup := by
        intro j
        split_ifs
        · simp
        · rw [ex2Semigroup_eq_closure_range]
          simpa [smul_eq_mul] using
            (AddSubmonoid.closure (Set.range ex2Gen)).nsmul_mem
              (AddSubmonoid.subset_closure ⟨j, rfl⟩) _
      refine ⟨∑ j : Fin 5, (if j = i then 0 else (ex2Matrix i j).toNat) * ex2Gen j,
        ex2Semigroup.sum_mem (fun j _ ↦ hpos j), ?_⟩
      fin_cases i <;> simp [ex2Matrix, ex2Gen, Fin.sum_univ_five]
    · intro s hs heq
      rw [hdiag] at heq
      have hs327 : s = 327 := by omega
      exact h327 (hs327 ▸ hs)
  · simp only [ex2Matrix, Matrix.of_apply]
    decide
  · simp only [ex2Matrix, Matrix.of_apply]
    decide

end Example2

section Example3

/-- The numerical semigroup `⟨455, 497, 574, 589, 631, 708⟩`. -/
def ex3Semigroup : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({455, 497, 574, 589, 631, 708} : Set ℕ)

/-- Definitional unfolding of `ex3Semigroup`. -/
theorem ex3Semigroup_def :
    ex3Semigroup = AddSubmonoid.closure ({455, 497, 574, 589, 631, 708} : Set ℕ) := by rfl

/-- The minimal generator tuple `![455, 497, 574, 589, 631, 708]`. -/
def ex3Gen : Fin 6 → ℕ := ![455, 497, 574, 589, 631, 708]

/-- Definitional unfolding of `ex3Gen`. -/
theorem ex3Gen_def : ex3Gen = ![455, 497, 574, 589, 631, 708] := by rfl

/-- The parametric `6 × 6` RF-matrix `A_{3521 + 134 * lam}` for `⟨455, 497, 574, 589, 631, 708⟩`.
-/
def ex3Matrix (lam : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![-1, 8 - lam, 0, 0, lam, 0],
    ![0, -1, 7 - lam, 0, 0, lam],
    ![9 - lam, 0, -1, lam, 0, 0],
    ![0, 7 - lam, 0, -1, lam + 1, 0],
    ![0, 0, 6 - lam, 0, -1, lam + 1],
    ![8 - lam, 0, 0, lam + 1, 0, -1]]

/-- Definitional unfolding of `ex3Matrix`. -/
theorem ex3Matrix_def (lam : ℤ) :
    ex3Matrix lam = Matrix.of ![
      ![-1, 8 - lam, 0, 0, lam, 0],
      ![0, -1, 7 - lam, 0, 0, lam],
      ![9 - lam, 0, -1, lam, 0, 0],
      ![0, 7 - lam, 0, -1, lam + 1, 0],
      ![0, 0, 6 - lam, 0, -1, lam + 1],
      ![8 - lam, 0, 0, lam + 1, 0, -1]] := by rfl

private lemma ex3Semigroup_eq_closure_range :
    ex3Semigroup = AddSubmonoid.closure (Set.range ex3Gen) := by
  rw [ex3Semigroup_def]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.isValue, ex3Gen, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private def ex3Gv : OctTrie ℕ := o8 455 497 574 589 631 708 0 0

private def ex3Ap : OctTrie ℕ :=
  .node
    (.node (o8 0 5069 5588 2467 7081 3960 4934 3633) (o8 3193 3712 4686 2475 6179 7153 4487 0)
      (o8 1836 6450 3329 4303 4822 3976 4495 0) (o8 5029 5548 6522 3856 1645 2619 3138 0)
      (o8 3672 4646 5165 3864 4838 1262 6331 0) (o8 3225 3744 1988 5237 3481 4455 4974 0)
      (o8 5508 4207 631 5700 2124 3098 7712 0) (o8 4606 2850 3824 4343 5317 3106 6810 0))
    (.node (o8 2276 3250 3769 4743 2987 6236 4480 4999)
      (o8 5469 1893 6962 3386 4360 3059 3578 0) (o8 4112 2356 5605 6579 4368 1702 5861 0)
      (o8 2755 3729 4248 5222 3921 4895 5414 0) (o8 5948 3737 1071 5230 2564 3538 4512 0)
      (o8 4591 3290 4264 4783 5757 2636 3155 0) (o8 4599 5118 2907 3881 4400 5374 3618 0)
      (o8 4152 5126 2005 2524 7593 4017 2716 0))
    (.node (o8 4552 1886 6045 7019 3898 2142 3116 3635)
      (o8 3195 4169 4688 5662 4361 4880 1759 0) (o8 6388 3267 3786 2485 3004 3978 1767 0)
      (o8 5031 6005 4249 1128 5742 2621 3595 0) (o8 4129 4648 3347 4321 4840 5814 3148 0)
      (o8 497 5111 1990 2964 7123 4457 5431 0) (o8 3690 4209 5183 2517 6676 4010 4529 0)
      (o8 2333 6492 3826 4800 5319 4018 4992 0))
    (.node (o8 6373 3252 4226 4745 3444 4418 1297 5911)
      (o8 5471 6445 3779 1568 5272 3061 4035 0) (o8 4114 5088 3787 4761 5280 6254 2678 0)
      (o8 7307 4641 2430 3404 4378 4897 5871 0) (o8 4130 4649 5623 2047 3021 3540 4514 0)
      (o8 2773 3747 4266 5240 3029 6733 4522 0) (o8 1416 2390 7004 3883 4857 3556 4075 0)
      (o8 4609 2398 6102 3891 4410 2199 5903 0))
    (.node (o8 4554 5528 3772 4291 1625 5784 3118 4092)
      (o8 3652 4171 2870 3844 1178 5337 6311 0) (o8 3660 994 5153 2487 3461 3980 4954 0)
      (o8 3213 4187 4706 5680 2559 7173 4052 0) (o8 1856 2830 6534 4323 5297 5816 4515 0)
      (o8 5049 1928 6542 3421 3940 2639 3613 0) (o8 3692 4666 5185 6159 4403 1282 2256 0)
      (o8 6885 3309 4283 2982 3501 4475 1809 0))
    (.node (o8 3190 7804 4683 2927 3901 4420 5394 3183)
      (o8 3653 4627 5146 5665 2544 3518 4037 0) (o8 2296 3270 4244 4763 5737 3071 7230 0)
      (o8 5034 1913 2887 3406 4380 3534 4053 0) (o8 4132 5106 2440 6599 3933 1722 2696 0)
      (o8 6415 3749 4723 5242 3941 4915 1339 0) (o8 5968 3302 3821 2065 5314 3558 4532 0)
      (o8 4611 5585 4284 708 5777 6296 3175 0))
    (.node (o8 5011 3710 589 5203 6177 2601 7670 4094)
      (o8 4564 2353 3327 3846 4820 3064 6313 0) (o8 4572 5546 1970 7039 3463 4437 3136 0)
      (o8 5945 4189 5163 5682 6656 4445 1779 0) (o8 6408 2832 3806 4780 3479 3998 4972 0)
      (o8 5051 6025 3814 1148 2122 5826 3615 0) (o8 4149 4668 3367 4341 1220 5834 2713 0)
      (o8 3702 1491 5195 2984 3958 4477 5451 0))
    (.node (o8 5012 5076 2410 3384 3903 4877 3576 0) (o8 4110 4629 5603 2482 7096 3975 2219 0)
      (o8 2753 3272 4246 2945 5739 4438 4957 0) (o8 1851 6465 3344 3863 2562 5356 4055 0)
      (o8 4589 5108 6082 4326 1205 5819 2698 0) (o8 3232 8301 4725 3424 4398 4917 5891 0)
      (o8 3695 574 5188 5707 3041 4015 4534 0) (o8 2793 3767 4286 5260 2594 3113 7727 0))

private def ex3Wit : OctTrie (OctTrie ℕ) :=
  .node
    (.node
      (oW (w6 0 0 0 0 0 0) (w6 0 0 0 5 0 3) (w6 0 0 0 4 4 1) (w6 0 1 0 0 2 1) (w6 0 0 0 4 3 4)
        (w6 0 1 0 0 1 4) (w6 0 2 0 0 4 2) (w6 0 5 2 0 0 0))
      (oW (w6 0 5 0 0 0 1) (w6 0 0 4 0 0 2) (w6 0 4 1 0 0 3) (w6 0 0 0 3 0 1) (w6 0 3 2 0 0 5)
        (w6 0 6 0 0 1 5) (w6 0 0 0 2 3 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 1 0 0 1 1) (w6 0 0 0 4 2 4) (w6 0 1 0 0 0 4) (w6 0 2 0 0 3 2) (w6 0 0 1 0 0 6)
        (w6 0 8 0 0 0 0) (w6 0 3 4 0 0 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 6 0 0 1 2) (w6 0 2 3 0 0 4) (w6 0 6 0 0 0 5) (w6 0 0 0 2 2 2) (w6 0 1 2 0 0 0)
        (w6 0 4 0 0 1 0) (w6 0 0 3 0 0 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 2 0 0 2 2) (w6 0 3 0 0 5 0) (w6 0 2 0 0 1 5) (w6 0 2 5 0 0 0) (w6 0 6 2 0 0 1)
        (w6 0 0 0 0 2 0) (w6 0 0 0 5 2 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 2 1 2) (w6 0 0 0 1 5 0) (w6 0 4 0 0 0 0) (w6 0 0 0 1 4 3) (w6 0 3 1 0 0 2)
        (w6 0 5 0 0 2 1) (w6 0 2 2 0 0 4) (w6 0 0 0 0 0 0))
      (oW (w6 0 3 0 0 3 3) (w6 0 0 0 5 2 0) (w6 0 0 0 0 1 0) (w6 0 0 0 5 1 3) (w6 0 0 0 0 0 3)
        (w6 0 1 0 0 3 1) (w6 0 0 0 4 4 4) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 1 3 3) (w6 0 2 2 0 0 1) (w6 0 5 0 0 1 1) (w6 0 1 3 0 0 3) (w6 0 5 0 0 0 4)
        (w6 0 0 0 3 1 1) (w6 0 4 1 0 0 6) (w6 0 0 0 0 0 0)))
    (.node
      (oW (w6 0 2 1 0 0 1) (w6 0 4 0 0 2 0) (w6 0 1 2 0 0 3) (w6 0 4 0 0 1 3) (w6 0 0 0 4 1 0)
        (w6 0 4 0 0 0 6) (w6 0 0 0 4 0 3) (w6 0 0 0 3 4 1))
      (oW (w6 0 7 1 0 0 2) (w6 0 0 0 0 3 0) (w6 0 6 2 0 0 4) (w6 0 0 0 0 2 3) (w6 0 1 0 0 5 1)
        (w6 0 5 1 0 0 0) (w6 0 0 5 0 0 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 4 0 0 0 3) (w6 0 0 0 4 0 0) (w6 0 3 1 0 0 5) (w6 0 5 0 0 2 4) (w6 0 0 0 3 3 1)
        (w6 0 2 0 0 0 1) (w6 0 0 0 3 2 4) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 0 1 3) (w6 0 1 0 0 4 1) (w6 0 0 0 0 0 6) (w6 0 1 0 0 3 4) (w6 0 3 3 0 0 1)
        (w6 0 7 0 0 0 2) (w6 0 2 4 0 0 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 5 0 0 1 4) (w6 0 0 0 3 2 1) (w6 0 1 1 0 0 0) (w6 0 0 0 3 1 4) (w6 0 0 2 0 0 2)
        (w6 0 3 0 0 1 2) (w6 0 4 0 0 4 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 1 0 0 2 4) (w6 0 2 4 0 0 0) (w6 0 6 1 0 0 1) (w6 0 1 5 0 0 2) (w6 0 5 2 0 0 3)
        (w6 0 0 0 1 1 2) (w6 0 0 0 0 5 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 3 0 4) (w6 0 0 0 2 4 2) (w6 0 3 0 0 0 2) (w6 0 4 0 0 3 0) (w6 0 2 1 0 0 4)
        (w6 0 4 0 0 2 3) (w6 0 0 0 4 2 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 6 0 0 1) (w6 0 4 3 0 0 2) (w6 0 0 0 1 0 2) (w6 0 0 0 0 4 0) (w6 0 7 1 0 0 5)
        (w6 0 0 0 0 3 3) (w6 0 2 3 0 0 0) (w6 0 0 0 0 0 0)))
    (.node
      (oW (w6 0 4 2 0 0 2) (w6 0 0 0 2 0 1) (w6 0 3 3 0 0 4) (w6 0 7 0 0 0 5) (w6 0 0 0 1 3 2)
        (w6 0 2 2 0 0 0) (w6 0 5 0 0 1 0) (w6 0 1 3 0 0 2))
      (oW (w6 0 1 1 0 0 3) (w6 0 3 0 0 2 2) (w6 0 0 2 0 0 5) (w6 0 3 0 0 1 5) (w6 0 0 0 5 0 2)
        (w6 0 0 0 4 4 0) (w6 0 1 0 0 2 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 6 1 0 0 4) (w6 0 0 0 1 2 2) (w6 0 0 0 0 6 0) (w6 0 5 0 0 0 0) (w6 0 0 4 0 0 1)
        (w6 0 4 1 0 0 2) (w6 0 0 0 3 0 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 3 0 0 0 5) (w6 0 4 0 0 3 3) (w6 0 0 0 4 3 0) (w6 0 1 0 0 1 0) (w6 0 0 0 4 2 3)
        (w6 0 1 0 0 0 3) (w6 0 2 0 0 3 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 1 0 5) (w6 0 0 0 0 4 3) (w6 0 3 2 0 0 1) (w6 0 6 0 0 1 1) (w6 0 2 3 0 0 3)
        (w6 0 6 0 0 0 4) (w6 0 0 0 2 2 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 1 0 0 0 0) (w6 0 0 0 4 1 3) (w6 0 0 1 0 0 2) (w6 0 2 0 0 2 1) (w6 0 0 0 3 4 4)
        (w6 0 2 0 0 1 4) (w6 0 3 0 0 4 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 6 0 0 0 1) (w6 0 1 4 0 0 2) (w6 0 5 1 0 0 3) (w6 0 0 0 2 1 1) (w6 0 4 2 0 0 5)
        (w6 0 0 0 2 0 4) (w6 0 0 0 1 4 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 2 0 0 1 1) (w6 0 0 0 3 3 4) (w6 0 2 0 0 0 4) (w6 0 3 0 0 3 2) (w6 0 1 1 0 0 6)
        (w6 0 0 7 0 0 0) (w6 0 0 0 5 1 2) (w6 0 0 0 0 0 0)))
    (.node
      (oW (w6 0 0 0 4 3 3) (w6 0 1 0 0 1 3) (w6 0 2 0 0 4 1) (w6 0 1 0 0 0 6) (w6 0 0 6 0 0 0)
        (w6 0 4 3 0 0 1) (w6 0 0 0 1 0 1) (w6 0 3 4 0 0 3))
      (oW (w6 0 3 2 0 0 4) (w6 0 6 0 0 1 4) (w6 0 0 0 2 3 1) (w6 0 2 1 0 0 0) (w6 0 0 0 2 2 4)
        (w6 0 1 2 0 0 2) (w6 0 4 0 0 1 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 1 0 0 5) (w6 0 2 0 0 2 4) (w6 0 3 4 0 0 0) (w6 0 7 1 0 0 1) (w6 0 2 5 0 0 2)
        (w6 0 6 2 0 0 3) (w6 0 0 0 0 2 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 5 1 0 0 6) (w6 0 0 0 2 1 4) (w6 0 0 3 0 0 1) (w6 0 4 0 0 0 2) (w6 0 5 0 0 3 0)
        (w6 0 3 1 0 0 4) (w6 0 5 0 0 2 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 6 2 0 0 0) (w6 0 1 6 0 0 1) (w6 0 0 0 5 2 2) (w6 0 0 0 0 1 2) (w6 0 1 0 0 4 0)
        (w6 0 0 0 0 0 5) (w6 0 1 0 0 3 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 3 1 0 0 1) (w6 0 5 0 0 2 0) (w6 0 2 2 0 0 3) (w6 0 5 0 0 1 3) (w6 0 0 0 3 2 0)
        (w6 0 5 0 0 0 6) (w6 0 0 0 3 1 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 0 0 2) (w6 0 1 0 0 3 0) (w6 0 0 0 4 4 3) (w6 0 1 0 0 2 3) (w6 0 2 0 0 5 1)
        (w6 0 6 1 0 0 0) (w6 0 1 5 0 0 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 5 0 0 0 3) (w6 0 0 0 3 1 0) (w6 0 4 1 0 0 5) (w6 0 0 0 3 0 3) (w6 0 0 0 2 4 1)
        (w6 0 3 0 0 0 1) (w6 0 0 0 2 3 4) (w6 0 0 0 0 0 0)))
    (.node
      (oW (w6 0 0 3 0 0 4) (w6 0 4 0 0 0 5) (w6 0 0 0 4 0 2) (w6 0 0 0 3 4 0) (w6 0 2 0 0 1 0)
        (w6 0 0 0 3 3 3) (w6 0 2 0 0 0 3) (w6 0 3 0 0 3 1))
      (oW (w6 0 1 0 0 5 0) (w6 0 0 0 0 1 5) (w6 0 0 5 0 0 0) (w6 0 4 2 0 0 1) (w6 0 0 0 2 0 0)
        (w6 0 3 3 0 0 3) (w6 0 7 0 0 0 4) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 3 3 0) (w6 0 2 0 0 0 0) (w6 0 0 0 3 2 3) (w6 0 1 1 0 0 2) (w6 0 3 0 0 2 1)
        (w6 0 0 2 0 0 4) (w6 0 3 0 0 1 4) (w6 0 0 0 0 0 0))
      (oW (w6 0 3 3 0 0 0) (w6 0 7 0 0 0 1) (w6 0 2 4 0 0 2) (w6 0 6 1 0 0 3) (w6 0 0 0 1 2 1)
        (w6 0 5 2 0 0 5) (w6 0 0 0 1 1 4) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 2 0 0 1) (w6 0 3 0 0 1 1) (w6 0 0 0 2 4 4) (w6 0 3 0 0 0 4) (w6 0 4 0 0 3 2)
        (w6 0 2 1 0 0 6) (w6 0 1 7 0 0 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 5 2 0 0 2) (w6 0 0 0 1 1 1) (w6 0 4 3 0 0 4) (w6 0 0 0 1 0 4) (w6 0 0 0 0 4 2)
        (w6 0 3 2 0 0 0) (w6 0 6 0 0 1 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 2 1 0 0 3) (w6 0 4 0 0 2 2) (w6 0 1 2 0 0 5) (w6 0 4 0 0 1 5) (w6 0 0 0 4 1 2)
        (w6 0 0 1 0 0 1) (w6 0 2 0 0 2 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 7 1 0 0 4) (w6 0 0 0 0 3 2) (w6 0 1 0 0 6 0) (w6 0 6 0 0 0 0) (w6 0 1 4 0 0 1)
        (w6 0 5 1 0 0 2) (w6 0 0 0 2 1 0) (w6 0 0 0 0 0 0)))
    (.node
      (oW (w6 0 0 0 1 3 1) (w6 0 6 1 0 0 6) (w6 0 0 0 1 2 4) (w6 0 1 3 0 0 1) (w6 0 5 0 0 0 2)
        (w6 0 0 4 0 0 3) (w6 0 4 1 0 0 4) (w6 0 0 0 3 0 2))
      (oW (w6 0 0 0 5 0 1) (w6 0 7 2 0 0 0) (w6 0 2 6 0 0 1) (w6 0 0 0 4 3 2) (w6 0 1 0 0 1 2)
        (w6 0 2 0 0 4 0) (w6 0 1 0 0 0 5) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 4 0 0 0) (w6 0 4 1 0 0 1) (w6 0 6 0 0 2 0) (w6 0 3 2 0 0 3) (w6 0 6 0 0 1 3)
        (w6 0 0 0 2 3 0) (w6 0 6 0 0 0 6) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 4 2 2) (w6 0 1 0 0 0 2) (w6 0 2 0 0 3 0) (w6 0 0 1 0 0 4) (w6 0 2 0 0 2 3)
        (w6 0 0 0 6 0 0) (w6 0 7 1 0 0 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 2 3 0 0 2) (w6 0 6 0 0 0 3) (w6 0 0 0 2 2 0) (w6 0 5 1 0 0 5) (w6 0 0 0 2 1 3)
        (w6 0 0 3 0 0 0) (w6 0 4 0 0 0 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 3 4 3) (w6 0 2 0 0 1 3) (w6 0 3 0 0 4 1) (w6 0 2 0 0 0 6) (w6 0 1 6 0 0 0)
        (w6 0 0 0 5 2 1) (w6 0 0 0 0 1 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 4 2 0 0 4) (w6 0 0 0 2 0 3) (w6 0 0 0 1 4 1) (w6 0 3 1 0 0 0) (w6 0 0 0 1 3 4)
        (w6 0 2 2 0 0 2) (w6 0 5 0 0 1 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 1 1 0 0 5) (w6 0 3 0 0 2 4) (w6 0 0 0 5 1 1) (w6 0 0 0 0 0 1) (w6 0 0 0 5 0 4)
        (w6 0 0 0 4 4 2) (w6 0 1 0 0 2 2) (w6 0 0 0 0 0 0)))
    (.node
      (oW (w6 0 2 0 0 3 3) (w6 0 4 3 0 0 0) (w6 0 0 0 1 0 0) (w6 0 3 4 0 0 2) (w6 0 7 1 0 0 3)
        (w6 0 0 0 0 3 1) (w6 0 6 2 0 0 5) (w6 0 0 0 0 2 4))
      (oW (w6 0 0 0 2 2 3) (w6 0 1 2 0 0 1) (w6 0 4 0 0 1 1) (w6 0 0 3 0 0 3) (w6 0 4 0 0 0 4)
        (w6 0 0 0 4 0 1) (w6 0 3 1 0 0 6) (w6 0 0 0 0 0 0))
      (oW (w6 0 2 5 0 0 1) (w6 0 6 2 0 0 2) (w6 0 0 0 0 2 1) (w6 0 0 0 5 2 4) (w6 0 0 0 0 1 4)
        (w6 0 1 0 0 4 2) (w6 0 4 2 0 0 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 1 4 4) (w6 0 3 1 0 0 3) (w6 0 5 0 0 2 2) (w6 0 2 2 0 0 5) (w6 0 5 0 0 1 5)
        (w6 0 0 0 3 2 2) (w6 0 1 1 0 0 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 5 1 4) (w6 0 0 0 0 0 4) (w6 0 1 0 0 3 2) (w6 0 2 0 0 6 0) (w6 0 7 0 0 0 0)
        (w6 0 2 4 0 0 1) (w6 0 6 1 0 0 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 1 3 0 0 4) (w6 0 5 0 0 0 5) (w6 0 0 0 3 1 2) (w6 0 0 2 0 0 0) (w6 0 3 0 0 1 0)
        (w6 0 0 0 2 4 3) (w6 0 3 0 0 0 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 2 0 0 5 0) (w6 0 1 0 0 1 5) (w6 0 1 5 0 0 0) (w6 0 5 2 0 0 1) (w6 0 0 0 1 1 0)
        (w6 0 4 3 0 0 3) (w6 0 0 0 1 0 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 2 4 0) (w6 0 3 0 0 0 0) (w6 0 0 0 2 3 3) (w6 0 2 1 0 0 2) (w6 0 4 0 0 2 1)
        (w6 0 1 2 0 0 4) (w6 0 4 0 0 1 4) (w6 0 0 0 0 0 0)))
    (.node
      (oW (w6 0 2 7 0 0 0) (w6 0 0 0 3 3 2) (w6 0 2 0 0 0 2) (w6 0 3 0 0 3 0) (w6 0 1 1 0 0 4)
        (w6 0 3 0 0 2 3) (w6 0 0 0 5 1 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 7 0 0 1 0) (w6 0 3 3 0 0 2) (w6 0 7 0 0 0 3) (w6 0 0 0 1 3 0) (w6 0 6 1 0 0 5)
        (w6 0 0 0 1 2 3) (w6 0 1 3 0 0 0) (w6 0 0 0 0 0 0))
      (oW (w6 0 3 0 0 2 0) (w6 0 0 2 0 0 3) (w6 0 3 0 0 1 3) (w6 0 0 0 5 0 0) (w6 0 3 0 0 0 6)
        (w6 0 2 6 0 0 0) (w6 0 0 0 4 3 1) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 1 2 0) (w6 0 5 2 0 0 4) (w6 0 0 0 1 1 3) (w6 0 0 0 0 5 1) (w6 0 4 1 0 0 0)
        (w6 0 0 0 0 4 4) (w6 0 3 2 0 0 2) (w6 0 0 0 0 0 0))
      (oW (w6 0 4 0 0 3 1) (w6 0 2 1 0 0 5) (w6 0 4 0 0 2 4) (w6 0 0 0 4 2 1) (w6 0 1 0 0 0 1)
        (w6 0 0 0 4 1 4) (w6 0 0 1 0 0 3) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 0 4 1) (w6 0 7 1 0 0 6) (w6 0 0 0 0 3 4) (w6 0 2 3 0 0 1) (w6 0 6 0 0 0 2)
        (w6 0 1 4 0 0 3) (w6 0 5 1 0 0 4) (w6 0 0 0 0 0 0))
      (oW (w6 0 0 0 4 1 1) (w6 0 0 1 0 0 0) (w6 0 0 0 4 0 4) (w6 0 0 0 3 4 2) (w6 0 2 0 0 1 2)
        (w6 0 3 0 0 4 0) (w6 0 2 0 0 0 5) (w6 0 0 0 0 0 0))
      (oW (w6 0 1 4 0 0 0) (w6 0 5 1 0 0 1) (w6 0 0 5 0 0 2) (w6 0 4 2 0 0 3) (w6 0 0 0 2 0 2)
        (w6 0 0 0 1 4 0) (w6 0 7 0 0 0 6) (w6 0 0 0 0 0 0)))

private def ex3FailJ : OctTrie ℕ :=
  .node
    (.node (o8 0 4 3 1 3 1 1 1) (o8 1 1 1 3 1 2 3 0) (o8 1 3 1 1 1 0 1 0) (o8 2 1 1 3 1 1 1 0)
      (o8 1 0 1 1 4 1 4 0) (o8 3 0 1 3 1 2 1 0) (o8 1 4 1 4 1 1 3 0) (o8 3 1 1 1 1 3 1 0))
    (.node (o8 1 1 1 1 3 1 3 3) (o8 5 1 4 1 1 1 1 0) (o8 1 3 1 2 3 1 3 0) (o8 1 1 1 0 1 2 1 0)
      (o8 1 3 1 3 1 1 0 0) (o8 1 1 1 1 1 3 1 0) (o8 3 3 1 1 1 1 3 0) (o8 1 1 3 1 5 1 1 0))
    (.node (o8 1 3 1 2 3 1 1 1) (o8 1 1 1 1 4 3 1 0) (o8 1 3 1 1 1 1 3 0) (o8 1 2 3 1 3 1 1 0)
      (o8 0 2 1 2 1 1 3 0) (o8 1 3 1 1 3 1 2 0) (o8 1 1 1 3 1 3 3 0) (o8 1 3 1 1 1 1 4 0))
    (.node (o8 3 1 1 1 1 1 3 1) (o8 1 2 3 1 3 1 1 0) (o8 1 1 1 5 1 4 1 0) (o8 1 3 1 1 0 1 2 0)
      (o8 1 1 4 1 1 1 1 0) (o8 1 1 1 1 3 1 3 0) (o8 1 1 3 1 2 1 1 0) (o8 1 3 1 3 3 1 3 0))
    (.node (o8 1 1 3 3 1 3 1 1) (o8 1 1 1 1 3 1 2 0) (o8 3 1 3 1 1 1 1 0) (o8 1 2 1 1 3 1 3 0)
      (o8 1 1 3 1 2 1 1 0) (o8 1 3 1 3 1 1 1 0) (o8 1 1 1 1 3 1 1 0) (o8 5 1 1 1 1 1 3 0))
    (.node (o8 3 1 3 1 1 1 1 3) (o8 4 0 4 3 1 1 1 0) (o8 1 1 0 1 2 3 1 0) (o8 3 1 1 1 1 0 2 0)
      (o8 1 1 3 1 3 1 1 0) (o8 3 1 2 1 1 4 1 0) (o8 1 3 3 1 3 1 1 0) (o8 1 1 4 1 4 3 1 0))
    (.node (o8 1 1 3 1 5 1 4 1) (o8 3 1 1 1 1 3 1 0) (o8 1 4 1 4 1 1 1 0) (o8 3 1 2 1 1 3 1 0)
      (o8 4 1 1 0 1 1 1 0) (o8 1 1 3 1 1 3 1 0) (o8 1 1 1 1 3 1 3 0) (o8 3 1 3 1 1 1 1 0))
    (.node (o8 0 3 1 1 1 1 4 0) (o8 0 1 2 3 1 3 1 0) (o8 1 1 1 3 1 2 3 0) (o8 3 1 3 1 1 3 1 0)
      (o8 2 1 1 3 1 3 1 0) (o8 1 0 1 1 1 1 1 0) (o8 3 1 3 3 1 1 1 0) (o8 1 1 1 1 3 3 2 0))

private def ex3PF : List ℕ :=
  [3079, 3289, 3521, 3655, 3674, 3789, 3923, 4057, 4172, 4191, 4325, 4557, 4767, 7846]

private lemma ex3_table_valid :
    checkAperyTable 455 6 ex3Gv ex3Ap ex3Wit 7846 ex3PF ex3FailJ 3930 = true := by rfl

private lemma ex3_summary :
    ex3Semigroup.IsNumericalSemigroup ∧
    ex3Semigroup.numericalFrobenius = (7846 : ℤ) ∧
    ex3Semigroup.pseudoFrobeniusSet = {x : ℤ | ∃ p ∈ ex3PF, (p : ℤ) = x} ∧
    ex3Semigroup.numericalType = 14 ∧
    ex3Semigroup.numericalGenus = 3930 ∧
    ex3Semigroup.sporadicCount = 3917 ∧
    (∀ s ∈ ex3Semigroup, s ≠ 0 → 455 ≤ s) ∧
    (∀ s : ℕ, s ∈ ex3Semigroup ↔ ex3Ap.get (s % 455) ≤ s) := by
  rw [ex3Semigroup_eq_closure_range]
  exact apery_table_summary (fun j ↦ by fin_cases j <;> rfl) (by decide) ex3_table_valid

/-- `⟨455, 497, 574, 589, 631, 708⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_ex3 : ex3Semigroup.IsNumericalSemigroup :=
  ex3_summary.1

/-- The minimal generating set of `⟨455, 497, 574, 589, 631, 708⟩` is
`{455, 497, 574, 589, 631, 708}`. -/
theorem minimalGenerators_ex3 :
    ex3Semigroup.minimalGenerators = ({455, 497, 574, 589, 631, 708} : Set ℕ) := by
  apply Set.Subset.antisymm (AddSubmonoid.minimalGenerators_subset_of_closure_eq rfl)
  have hge455 : ∀ s ∈ ex3Semigroup, s ≠ 0 → 455 ≤ s := ex3_summary.2.2.2.2.2.2.1
  intro x hx
  refine (AddSubmonoid.isMinimalGenerator_iff ex3Semigroup x).mpr
    ⟨AddSubmonoid.subset_closure hx, ?_, fun a ha b hb hapos hbpos hab ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ha455 : 455 ≤ a := hge455 a ha hapos.ne'
    have hb455 : 455 ≤ b := hge455 b hb hbpos.ne'
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The embedding dimension of `⟨455, 497, 574, 589, 631, 708⟩` is `6`. -/
theorem embeddingDimension_ex3 : ex3Semigroup.embeddingDimension = 6 := by
  rw [AddSubmonoid.embeddingDimension_def, minimalGenerators_ex3,
    Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]

/-- `⟨455, 497, 574, 589, 631, 708⟩` is almost symmetric (`2 * 3917 + 14 = 7847 + 1`). -/
theorem isAlmostSymmetricNumerical_ex3 : ex3Semigroup.IsAlmostSymmetricNumerical := by
  rw [AddSubmonoid.isAlmostSymmetricNumerical_iff_eq isNumericalSemigroup_ex3,
    ex3_summary.2.2.2.2.2.1, ex3_summary.2.2.2.1]
  have h1 := AddSubmonoid.numericalFrobenius_add_one ex3Semigroup
  rw [ex3_summary.2.1] at h1
  omega

/-- The pseudo-Frobenius set of `⟨455, 497, 574, 589, 631, 708⟩` is
`{3079, 3289, 3521, 3655, 3674, 3789, 3923, 4057, 4172, 4191, 4325, 4557, 4767, 7846}`. -/
theorem pseudoFrobeniusSet_ex3 :
    ex3Semigroup.pseudoFrobeniusSet =
      ({3079, 3289, 3521, 3655, 3674, 3789, 3923, 4057, 4172, 4191, 4325, 4557, 4767, 7846} :
        Set ℤ) := by
  ext x
  rw [ex3_summary.2.2.1]
  simp only [ex3PF, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact ⟨3079, by simp, rfl⟩
    · exact ⟨3289, by simp, rfl⟩
    · exact ⟨3521, by simp, rfl⟩
    · exact ⟨3655, by simp, rfl⟩
    · exact ⟨3674, by simp, rfl⟩
    · exact ⟨3789, by simp, rfl⟩
    · exact ⟨3923, by simp, rfl⟩
    · exact ⟨4057, by simp, rfl⟩
    · exact ⟨4172, by simp, rfl⟩
    · exact ⟨4191, by simp, rfl⟩
    · exact ⟨4325, by simp, rfl⟩
    · exact ⟨4557, by simp, rfl⟩
    · exact ⟨4767, by simp, rfl⟩
    · exact ⟨7846, by simp, rfl⟩

/-- The Frobenius number of `⟨455, 497, 574, 589, 631, 708⟩` is `7846`. -/
theorem numericalFrobenius_ex3 : ex3Semigroup.numericalFrobenius = 7846 :=
  ex3_summary.2.1

/-- The type of `⟨455, 497, 574, 589, 631, 708⟩` is `14`. -/
theorem numericalType_ex3 : ex3Semigroup.numericalType = 14 :=
  ex3_summary.2.2.2.1

/-- The semigroup `⟨455, 497, 574, 589, 631, 708⟩` satisfies `2 * e(S) < t(S)` (`12 < 14`). -/
theorem two_mul_embeddingDimension_lt_numericalType_ex3 :
    2 * ex3Semigroup.embeddingDimension < ex3Semigroup.numericalType := by
  rw [embeddingDimension_ex3, numericalType_ex3]
  omega

private lemma ex3_not_mem_ap :
    ∀ lam ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset ℤ),
      ∀ s ∈ ex3Semigroup, (s : ℤ) ≠ 3521 + 134 * lam := by
  have hmem : ∀ s : ℕ, s ∈ ex3Semigroup ↔ ex3Ap.get (s % 455) ≤ s := ex3_summary.2.2.2.2.2.2.2
  intro lam hlam s hs heq
  have hle := (hmem s).mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
  rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hs_eq : s = 3521 := by omega
    subst hs_eq; revert hle; decide
  · have hs_eq : s = 3655 := by omega
    subst hs_eq; revert hle; decide
  · have hs_eq : s = 3789 := by omega
    subst hs_eq; revert hle; decide
  · have hs_eq : s = 3923 := by omega
    subst hs_eq; revert hle; decide
  · have hs_eq : s = 4057 := by omega
    subst hs_eq; revert hle; decide
  · have hs_eq : s = 4191 := by omega
    subst hs_eq; revert hle; decide
  · have hs_eq : s = 4325 := by omega
    subst hs_eq; revert hle; decide

/-- For `lam ∈ {0, 1, 2, 3, 4, 5, 6}`, `ex3Matrix lam` is an RF-matrix for `3521 + 134 * lam`
with respect to `⟨455, 497, 574, 589, 631, 708⟩`. -/
theorem isRFMatrix_ex3Matrix :
    ∀ lam ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset ℤ),
      IsRFMatrix ex3Semigroup ex3Gen (3521 + 134 * lam) (ex3Matrix lam) := by
  intro lam hlam
  rw [isRFMatrix_iff]
  intro i
  have hbounds : 0 ≤ lam ∧ lam ≤ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
    omega
  have hdiag : ex3Matrix lam i i = -1 := by fin_cases i <;> rfl
  have hsum : ∑ j : Fin 6, ex3Matrix lam i j * (ex3Gen j : ℤ) = 3521 + 134 * lam := by
    fin_cases i <;> simp [ex3Matrix, ex3Gen, Fin.sum_univ_six] <;> ring
  have hnonneg : ∀ j : Fin 6, j ≠ i → 0 ≤ ex3Matrix lam i j := by
    intro j hj
    fin_cases i <;> fin_cases j <;>
      simp only [ex3Matrix, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val]
    all_goals first | exact absurd rfl hj | omega
  refine ⟨?_, ?_, hnonneg, hsum⟩
  · have hpos : ∀ j : Fin 6,
        (if j = i then (0 : ℕ) else (ex3Matrix lam i j).toNat) * ex3Gen j ∈ ex3Semigroup := by
      intro j
      split_ifs
      · simp
      · rw [ex3Semigroup_eq_closure_range]
        simpa [smul_eq_mul] using
          (AddSubmonoid.closure (Set.range ex3Gen)).nsmul_mem
            (AddSubmonoid.subset_closure ⟨j, rfl⟩) _
    refine ⟨∑ j : Fin 6, (if j = i then 0 else (ex3Matrix lam i j).toNat) * ex3Gen j,
      ex3Semigroup.sum_mem (fun j _ ↦ hpos j), ?_⟩
    have hadd_sum :
        ((∑ j : Fin 6,
            (if j = i then (0 : ℕ) else (ex3Matrix lam i j).toNat) * ex3Gen j : ℕ) : ℤ) =
          ∑ j : Fin 6, (if j = i then (0 : ℤ) else ex3Matrix lam i j) * (ex3Gen j : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, Int.toNat_of_nonneg (hnonneg j hij)]
    rw [hadd_sum, hdiag, neg_one_mul, sub_neg_eq_add, ← hsum]
    have hsplit : ∀ j : Fin 6,
        (if j = i then (0 : ℤ) else ex3Matrix lam i j) * (ex3Gen j : ℤ) +
          (if j = i then ex3Matrix lam i i * (ex3Gen i : ℤ) else 0) =
          ex3Matrix lam i j * (ex3Gen j : ℤ) := fun j ↦ by
      by_cases hij : j = i <;> simp [hij]
    have := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ hsplit j)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at this
    simp only [Finset.mem_univ, ↓reduceIte, hdiag, neg_one_mul] at this
    linarith
  · intro s hs heq
    rw [hdiag] at heq
    have hs_eq : (s : ℤ) = 3521 + 134 * lam := by linarith
    exact ex3_not_mem_ap lam hlam s hs hs_eq

/-- All `5` matrices `ex3Matrix lam` for `lam ∈ {1, 2, 3, 4, 5}` share the same
`0`-configuration. -/
theorem hasSameZeroConfig_ex3Matrix :
    ∀ lam₁ ∈ ({1, 2, 3, 4, 5} : Finset ℤ),
      ∀ lam₂ ∈ ({1, 2, 3, 4, 5} : Finset ℤ),
        HasSameZeroConfig (ex3Matrix lam₁) (ex3Matrix lam₂) := by
  intro lam₁ h₁ lam₂ h₂
  rw [hasSameZeroConfig_iff]
  intro i j
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  fin_cases i <;> fin_cases j <;> simp [ex3Matrix] <;> omega

/-- Source erratum disproof (`main.tex:280`): `ex3Matrix 0` (at `3521`) does not share the same
`0`-configuration as `ex3Matrix 1` (at `3655`), since entry `(0, 4)` is `0` in `ex3Matrix 0` and
`1` in `ex3Matrix 1`. -/
theorem not_hasSameZeroConfig_ex3Matrix_zero_one :
    ¬ HasSameZeroConfig (ex3Matrix 0) (ex3Matrix 1) := by
  intro h
  rw [hasSameZeroConfig_iff] at h
  have h04 := (h 0 4).mp (by rfl)
  simp [ex3Matrix] at h04

/-- Stronger source erratum disproof (`main.tex:280`): no RF-matrix for `3521` with respect to
`⟨455, 497, 574, 589, 631, 708⟩` can share the `0`-configuration of `ex3Matrix 1`. -/
theorem no_rfMatrix_3521_sameZeroConfig_one :
    ∀ A : Matrix (Fin 6) (Fin 6) ℤ,
      IsRFMatrix ex3Semigroup ex3Gen 3521 A → ¬ HasSameZeroConfig A (ex3Matrix 1) := by
  intro A hA hsame
  rw [hasSameZeroConfig_iff] at hsame
  have hmem : ∀ s : ℕ, s ∈ ex3Semigroup ↔ ex3Ap.get (s % 455) ≤ s := ex3_summary.2.2.2.2.2.2.2
  have h3521_not : 3521 ∉ ex3Semigroup := fun h ↦ by
    have := (hmem 3521).mp h
    revert this; decide
  have h455_mem : 455 ∈ ex3Semigroup := by
    rw [ex3Semigroup_eq_closure_range]
    exact AddSubmonoid.subset_closure ⟨0, rfl⟩
  have h3976_mem : 3976 ∈ ex3Semigroup := by
    rw [hmem]
    decide
  have hA00 : A 0 0 = -1 := by
    rcases lt_trichotomy (A 0 0) (-1) with hlt | heq | hgt
    · have hk : 1 ≤ -(A 0 0 + 1) := by omega
      set k := (-(A 0 0 + 1)).toNat
      have hk1 : 1 ≤ k := by omega
      have hmem_k : 3976 + (k - 1) * 455 ∈ ex3Semigroup :=
        ex3Semigroup.add_mem h3976_mem
          (by simpa [smul_eq_mul] using ex3Semigroup.nsmul_mem h455_mem (k - 1))
      exfalso
      refine hA.sub_diag_succ_notMem 0 (3976 + (k - 1) * 455) hmem_k ?_
      simp only [ex3Gen, Matrix.cons_val_zero, Nat.cast_ofNat]
      push_cast [hk1]
      have : (k : ℤ) = -(A 0 0 + 1) := Int.toNat_of_nonneg (by omega)
      nlinarith
    · exact heq
    · set k := (A 0 0).toNat
      have hk_eq : (k : ℤ) = A 0 0 := Int.toNat_of_nonneg (by omega)
      obtain ⟨s, hs, hseq⟩ := hA.sub_diag_mem 0
      simp only [ex3Gen, Matrix.cons_val_zero, Nat.cast_ofNat] at hseq
      have h3521_eq : (3521 : ℤ) = (s : ℤ) + (k : ℤ) * 455 := by nlinarith
      have h3521_nat : 3521 = s + k * 455 := by exact_mod_cast h3521_eq
      have hmem_3521 : 3521 ∈ ex3Semigroup :=
        h3521_nat ▸ ex3Semigroup.add_mem hs
          (by simpa [smul_eq_mul] using ex3Semigroup.nsmul_mem h455_mem k)
      exact absurd hmem_3521 h3521_not
  have h01_pos : 0 < A 0 1 := by
    have hne : A 0 1 ≠ 0 := fun h0 ↦ by
      have h1 := (hsame 0 1).mp h0
      simp [ex3Matrix] at h1
    exact lt_of_le_of_ne (hA.nonneg_of_ne (by decide)) hne.symm
  have h04_pos : 0 < A 0 4 := by
    have hne : A 0 4 ≠ 0 := fun h0 ↦ by
      have h1 := (hsame 0 4).mp h0
      simp [ex3Matrix] at h1
    exact lt_of_le_of_ne (hA.nonneg_of_ne (by decide)) hne.symm
  have h02 : A 0 2 = 0 := (hsame 0 2).mpr (by rfl)
  have h03 : A 0 3 = 0 := (hsame 0 3).mpr (by rfl)
  have h05 : A 0 5 = 0 := (hsame 0 5).mpr (by rfl)
  have hsum := hA.row_sum_eq 0
  rw [Fin.sum_univ_six] at hsum
  simp only [ex3Gen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Nat.cast_ofNat] at hsum
  rw [hA00, h02, h03, h05] at hsum
  omega

end Example3

end Papers.arxiv_2208_14100
