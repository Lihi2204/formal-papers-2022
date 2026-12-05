module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2202_05125.DegreeFormula

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree Spectrum and Exact Degree Distribution for the HDDM Visibility Graph

This module formalizes the degree spectrum $K^{(n)}$ and exact degree distribution $P^{(n)}(k)$
from Section II.A of Jonas Berx, *"Hierarchical deposition and scale-free networks: a visibility
algorithm approach"* (`arXiv:2202.05125v1`), proved under standard Lean axioms (building on the
closed-form degree formula in `Papers.arxiv_2202_05125.DegreeFormula`):

1. **Degree spectrum $K^{(n)}$ and cardinality erratum**: `hddmOddDegrees`, `hddmEvenDegrees`, and
   `hddmDegreeSpectrum`, containment `hddmGraph_degree_mem_spectrum`, exact cardinality `2 * n - 1`
   for $n \ge 2$ (`hddmDegreeSpectrum_card`), and counterexamples
   `hddmDegreeSpectrum_card_ne_two_mul_add_one` and `hddmDegreeSpectrum_two` refuting the prose
   claim $2n + 1$.
2. **Exact degree distribution $P^{(n)}(k)$ and boundary erratum**: closed-form probability
   `hddmDegreeProb`, exact empirical equality `empirical_hddmDegree_eq_hddmDegreeProb`,
   normalization `sum_hddmDegreeProb`, nonnegativity `hddmDegreeProb_nonneg`, general branch
   formulas `hddmOddLambdaProb` and `hddmEvenLambdaProb`, and counterexamples
   `hddmDegreeProb_three_ne_oddLambdaProb` and `hddmDegreeProb_four_ne_evenLambdaProb` at the
   $j = 3, 4$ boundary of .

Scale-free exponents and degree moments are formalized in
`Papers.arxiv_2202_05125.DegreeMoments`.

## Main declarations

- `Papers.arxiv_2202_05125.hddmOddDegrees`, `Papers.arxiv_2202_05125.hddmEvenDegrees`,
  `Papers.arxiv_2202_05125.hddmDegreeSpectrum`: degree spectrum $K^{(n)}$ of generation $n$.
- `Papers.arxiv_2202_05125.hddmGraph_degree_mem_spectrum`: spectrum containment for every vertex.
- `Papers.arxiv_2202_05125.hddmDegreeSpectrum_card_ne_two_mul_add_one`: refutation of the prose
  cardinality $2n + 1$ for $n \ge 2$.
- `Papers.arxiv_2202_05125.hddmDegreeProb`: exact generation-$n$ degree distribution $P^{(n)}(k)$.
- `Papers.arxiv_2202_05125.empirical_hddmDegree_eq_hddmDegreeProb`: exact empirical degree
  distribution theorem.
- `Papers.arxiv_2202_05125.sum_hddmDegreeProb`: normalization
  $\sum_{k \in K^{(n)}} P^{(n)}(k) = 1$.
- `Papers.arxiv_2202_05125.hddmOddLambdaProb`, `Papers.arxiv_2202_05125.hddmEvenLambdaProb`:
  general $\Lambda^{(n)}_{\mathrm{odd}}$ and $\Lambda^{(n)}_{\mathrm{even}}$ branch formulas.
- `Papers.arxiv_2202_05125.hddmDegreeProb_three_ne_oddLambdaProb`,
  `Papers.arxiv_2202_05125.hddmDegreeProb_four_ne_evenLambdaProb`: refutations of the general
  $\Lambda$ formulas at $j = 3$ ($n \ge 2$) and $j = 4$ ($n \ge 3$).

## Source correspondence

-  (`main.tex:121-130`): `hddmOddDegrees`, `hddmEvenDegrees`,
  `hddmDegreeSpectrum`, `hddmDegreeProb`, `empirical_hddmDegree_eq_hddmDegreeProb`,
  `sum_hddmDegreeProb`, `hddmOddLambdaProb`, `hddmEvenLambdaProb`.

## Formalization Notes

- Section II.A (`main.tex:121`): the prose states that the number of distinct degree values in
  $K^{(n)}$ for $n > 1$ is $2n + 1$, whereas $j = 3, 4, \dots, 2n - 1$ gives $2n - 3$ odd/even
  degrees together with $\{1, 2\}$, for a total of $2n - 1$ distinct degrees (e.g., $K^{(2)} =
  \{1, 2, 3\}$ has cardinality $3 \ne 5$). Proved in
  `Papers.arxiv_2202_05125.hddmDegreeSpectrum_card` and
  `Papers.arxiv_2202_05125.hddmDegreeSpectrum_card_ne_two_mul_add_one`.
- Section II.A (`main.tex:127-128`, ): the index range
  $j = 3, 4, \dots, 2n - 1$ in the definition of $\Lambda^{(n)}_{\mathrm{odd}}$ ($j = 2m + 1$) and
  $\Lambda^{(n)}_{\mathrm{even}}$ ($j = 2l$) begins at $j = 3$ ($k = 3, m = 1$) and $j = 4$
  ($k = 4, l = 2$), where separate formulas $P^{(n)}(3)$ and $P^{(n)}(4)$ are stated; the general
  $\Lambda$ formulas disagree with $P^{(n)}(3)$ for all $n \ge 2$ and with $P^{(n)}(4)$ for all
  $n \ge 3$ (coinciding at $n = 2$ only because both equal $0$). Proved in
  `Papers.arxiv_2202_05125.hddmDegreeProb_three_ne_oddLambdaProb` and
  `Papers.arxiv_2202_05125.hddmDegreeProb_four_ne_evenLambdaProb`.
-/

public section

namespace Papers.arxiv_2202_05125

/-! ### 1. Degree Spectrum $K^{(n)}$ and Source Erratum -/

/-- The set of odd degrees $\Lambda^{(n)}_{\mathrm{odd}} = \{1 + 2^m \mid 1 \le m \le n - 1\}$ in
generation $n$. -/
def hddmOddDegrees (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).image (fun m ↦ 1 + 2 ^ m)

/-- Definitional unfolding of `hddmOddDegrees`. -/
theorem hddmOddDegrees_def (n : ℕ) :
    hddmOddDegrees n = (Finset.Icc 1 (n - 1)).image (fun m ↦ 1 + 2 ^ m) := by rfl

/-- The set of even degrees $\Lambda^{(n)}_{\mathrm{even}} = \{2 + 2^m \mid 1 \le m \le n - 2\}$ in
generation $n$. -/
def hddmEvenDegrees (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 2)).image (fun m ↦ 2 + 2 ^ m)

/-- Definitional unfolding of `hddmEvenDegrees`. -/
theorem hddmEvenDegrees_def (n : ℕ) :
    hddmEvenDegrees n = (Finset.Icc 1 (n - 2)).image (fun m ↦ 2 + 2 ^ m) := by rfl

/-- The degree spectrum $K^{(n)}$ of attainable vertex degrees in generation $n$: $\{1, 2\}$ for
$n \le 1$, and $\{1, 2\} \cup \Lambda^{(n)}_{\mathrm{odd}} \cup \Lambda^{(n)}_{\mathrm{even}}$ for
$n > 1$. -/
def hddmDegreeSpectrum (n : ℕ) : Finset ℕ :=
  if n ≤ 1 then {1, 2} else {1, 2} ∪ hddmOddDegrees n ∪ hddmEvenDegrees n

/-- Definitional unfolding of `hddmDegreeSpectrum`. -/
theorem hddmDegreeSpectrum_def (n : ℕ) :
    hddmDegreeSpectrum n =
      if n ≤ 1 then {1, 2} else {1, 2} ∪ hddmOddDegrees n ∪ hddmEvenDegrees n := by rfl

private lemma one_add_two_pow_injective : Function.Injective (fun m : ℕ ↦ 1 + 2 ^ m) := by
  intro a b h
  dsimp only at h
  have hpow : 2 ^ a = 2 ^ b := by omega
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow

private lemma two_add_two_pow_injective : Function.Injective (fun m : ℕ ↦ 2 + 2 ^ m) := by
  intro a b h
  dsimp only at h
  have hpow : 2 ^ a = 2 ^ b := by omega
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow

/-- Cardinality of $\Lambda^{(n)}_{\mathrm{odd}}$ is $n - 1$ for every $n \ge 1$. -/
theorem hddmOddDegrees_card {n : ℕ} (hn : 1 ≤ n) : (hddmOddDegrees n).card = n - 1 := by
  rw [hddmOddDegrees_def, Finset.card_image_of_injective _ one_add_two_pow_injective,
    Nat.card_Icc]
  omega

/-- Cardinality of $\Lambda^{(n)}_{\mathrm{even}}$ is $n - 2$ for every $n \ge 2$. -/
theorem hddmEvenDegrees_card {n : ℕ} (hn : 2 ≤ n) : (hddmEvenDegrees n).card = n - 2 := by
  rw [hddmEvenDegrees_def, Finset.card_image_of_injective _ two_add_two_pow_injective,
    Nat.card_Icc]
  omega

/-- For $n = 1$, the degree spectrum is $K^{(1)} = \{1, 2\}$ of cardinality $2$. -/
theorem hddmDegreeSpectrum_one_card : (hddmDegreeSpectrum 1).card = 2 := by
  simp [hddmDegreeSpectrum_def]

/-- Exact cardinality of the degree spectrum $K^{(n)}$ for every $n \ge 2$:
$|K^{(n)}| = 2 + (n - 1) + (n - 2) = 2n - 1$. -/
theorem hddmDegreeSpectrum_card {n : ℕ} (hn : 2 ≤ n) :
    (hddmDegreeSpectrum n).card = 2 * n - 1 := by
  have hnot1 : ¬ n ≤ 1 := by omega
  rw [hddmDegreeSpectrum_def, ite_eq_right (fun h ↦ (hnot1 h).elim)]
  have hdisj1 : Disjoint ({1, 2} : Finset ℕ) (hddmOddDegrees n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [hddmOddDegrees_def, Finset.mem_image] at hk2
    rcases hk2 with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    have : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    omega
  have hdisj2 : Disjoint ({1, 2} ∪ hddmOddDegrees n) (hddmEvenDegrees n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [hddmEvenDegrees_def, Finset.mem_image] at hk2
    rcases hk2 with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    have hm2 : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm.1
    have hmod : (2 + 2 ^ m) % 2 = 0 := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hddmOddDegrees_def,
      Finset.mem_image] at hk1
    rcases hk1 with (h | h) | ⟨r, hr, hreq⟩
    · omega
    · omega
    · rw [Finset.mem_Icc] at hr
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      omega
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hddmOddDegrees_card (by omega), hddmEvenDegrees_card hn]
  have h12 : ({1, 2} : Finset ℕ).card = 2 := by decide
  rw [h12]
  omega

/-- Refutation of the prose claim $|K^{(n)}| = 2n + 1$ (`main.tex:121`): for every $n \ge 2$,
$|K^{(n)}| = 2n - 1 \ne 2n + 1$. -/
theorem hddmDegreeSpectrum_card_ne_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    (hddmDegreeSpectrum n).card ≠ 2 * n + 1 := by
  rw [hddmDegreeSpectrum_card hn]
  omega

/-- Explicit counterexample at $n = 2$: $K^{(2)} = \{1, 2, 3\}$ has cardinality $3 \ne 5$. -/
theorem hddmDegreeSpectrum_two : hddmDegreeSpectrum 2 = {1, 2, 3} := by
  ext k
  simp [hddmDegreeSpectrum_def, hddmOddDegrees_def, hddmEvenDegrees_def]

/-! ### 2. Exact Degree Distribution $P^{(n)}(k)$ and Boundary Erratum -/

private def hddmNoZeroDegCount (n k : ℕ) : ℕ :=
  if n = 0 then if k = 0 then 1 else 0
  else if n = 1 then if k = 1 then 1 else if k = 2 then 1 else 0
  else if k = 1 then 1
  else if k = 2 then 1
  else if k = 3 then 3 * 2 ^ (n - 2) - 1
  else ∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n - 1 - m) else 0

private def hddmDegCount (n k : ℕ) : ℕ :=
  if n = 0 then if k = 0 then 1 else 0
  else if n = 1 then if k = 1 then 2 else if k = 2 then 1 else 0
  else if k = 1 then 2
  else if k = 2 then 3 ^ (n - 1)
  else if k = 3 then 3 * 2 ^ (n - 1) - 2
  else if k = 4 then 5 * 3 ^ (n - 2) + 1 - 3 * 2 ^ (n - 1)
  else
    (∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n - m) else 0) +
    (∑ l ∈ Finset.Icc 3 (n - 1),
      if k = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n - l) - 2 ^ (n + 1 - l) else 0)

private lemma hddm_four_count_le {n : ℕ} (hn : 2 ≤ n) :
    3 * 2 ^ (n - 1) ≤ 5 * 3 ^ (n - 2) + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r + 1 + 2 - 1 = r + 2 by omega, show r + 1 + 2 - 2 = r + 1 by omega]
    rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega] at ih
    have h1 : 3 * 2 ^ (r + 2) = 2 * (3 * 2 ^ (r + 1)) := by ring
    have h2 : 3 * (5 * 3 ^ r + 1) = (5 * 3 ^ (r + 1) + 1) + 2 := by ring
    have h2p : 2 ≤ 2 ^ (r + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ r + 1)
    omega

private lemma sum_fin_three_pow_one (f : Fin (3 ^ 1) → ℕ) :
    ∑ j : Fin (3 ^ 1), f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  let e : Fin (3 ^ 1) ≃ Fin 3 := finCongr (by decide : 3 ^ 1 = 3)
  rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_three]; rfl

private lemma sum_fin_three_pow_succ_nat (n : ℕ) (f : Fin (3 ^ (n + 1)) → ℕ) :
    ∑ i : Fin (3 ^ (n + 1)), f i =
      (∑ u : Fin (3 ^ n), f ⟨u.val, lt_three_pow_succ u.isLt⟩) +
      (∑ u : Fin (3 ^ n), f ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩) +
      (∑ u : Fin (3 ^ n), f ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩) :=
  by
  let g : ℕ → ℕ := fun m ↦ if hm : m < 3 ^ (n + 1) then f ⟨m, hm⟩ else 0
  have h1 : ∑ i : Fin (3 ^ (n + 1)), f i = ∑ m ∈ Finset.range (3 ^ (n + 1)), g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
  have hpow : 3 ^ (n + 1) = (3 ^ n + 3 ^ n) + 3 ^ n := by ring
  conv_lhs => rw [h1, hpow, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · congr 1 <;> rw [← Fin.sum_univ_eq_sum_range] <;> refine Finset.sum_congr rfl fun u _ ↦ ?_
    · simp [g, lt_three_pow_succ u.isLt]
    · simp [g, three_pow_add_lt_three_pow_succ u.isLt]
  · rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show 3 ^ n + 3 ^ n + u.val = 2 * 3 ^ n + u.val by ring]
    simp [g, two_mul_three_pow_add_lt_three_pow_succ u.isLt]

private lemma card_filter_three_pow_succ (n : ℕ) (P : Fin (3 ^ (n + 1)) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun r : Fin (3 ^ n) ↦ P ⟨r.val, lt_three_pow_succ r.isLt⟩)).card +
      (Finset.univ.filter
        (fun r : Fin (3 ^ n) ↦ P ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩)).card +
      (Finset.univ.filter (fun r : Fin (3 ^ n) ↦
        P ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩)).card := by
  simp only [Finset.card_filter, sum_fin_three_pow_succ_nat]

private lemma card_filter_eq_of_ne {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (x₀ : α)
    (h : ∀ x ≠ x₀, (P x ↔ Q x)) :
    (Finset.univ.filter Q).card + (if P x₀ then 1 else 0) =
      (Finset.univ.filter P).card + (if Q x₀ then 1 else 0) := by
  classical
  simp only [Finset.card_filter]
  rw [← Finset.add_sum_erase Finset.univ (fun x ↦ if Q x then 1 else 0) (Finset.mem_univ x₀),
    ← Finset.add_sum_erase Finset.univ (fun x ↦ if P x then 1 else 0) (Finset.mem_univ x₀)]
  have hsum : ∑ x ∈ Finset.univ.erase x₀, (if Q x then 1 else 0) =
      ∑ x ∈ Finset.univ.erase x₀, (if P x then 1 else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by simp [h x (Finset.mem_erase.mp hx).1]
  rw [hsum]; ring

private lemma card_filter_eq_of_ne_two {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] {x₀ x₁ : α} (hne : x₀ ≠ x₁)
    (h : ∀ x, x ≠ x₀ → x ≠ x₁ → (P x ↔ Q x)) :
    (Finset.univ.filter Q).card + (if P x₀ then 1 else 0) + (if P x₁ then 1 else 0) =
      (Finset.univ.filter P).card + (if Q x₀ then 1 else 0) + (if Q x₁ then 1 else 0) := by
  classical
  let R : α → Prop := fun x ↦ if x = x₁ then P x else Q x
  have h1 := card_filter_eq_of_ne P R x₀ fun x hx0 ↦ by
    by_cases hx1 : x = x₁ <;> simp [R, hx1, h x hx0]
  have h2 := card_filter_eq_of_ne R Q x₁ fun x hx1 ↦ by simp [R, hx1]
  have hr0 : (if R x₀ then 1 else 0) = if Q x₀ then 1 else 0 := by simp [R, hne]
  have hr1 : (if R x₁ then 1 else 0) = if P x₁ then 1 else 0 := by simp [R]
  rw [hr0] at h1; rw [hr1] at h2; omega

private lemma two_add_two_pow_ne_one_add_two_pow (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 + 2 ^ a ≠ 1 + 2 ^ b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : 2 ^ (a' + 1) = 2 * 2 ^ a' := by ring
  have h2 : 2 ^ (b' + 1) = 2 * 2 ^ b' := by ring
  omega

private lemma sum_Icc_noZeroDegCount_step {n k : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ Finset.Icc 2 n, if k = 1 + 2 ^ m then 2 ^ (n - m) else 0) =
      2 * (∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n - 1 - m) else 0) +
        (if k = 1 + 2 ^ n then 1 else 0) := by
  have hsplit : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n ∉ Finset.Icc 2 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m ≤ n - 1 := (Finset.mem_Icc.mp hm).2
  split_ifs
  · rw [show n - m = (n - 1 - m) + 1 by omega, pow_succ']
  · rfl

private lemma hddmNoZeroDegCount_rec {n k : ℕ} (hn : 1 ≤ n) :
    hddmNoZeroDegCount (n + 1) k + (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0) =
      2 * hddmNoZeroDegCount n k + (if k = 1 + 2 ^ n then 1 else 0) +
        (if k = 3 then 1 else 0) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [hddmNoZeroDegCount]; split_ifs <;> omega
  · have hn2 : 2 ≤ n := by omega
    rcases eq_or_ne k 1 with rfl | hk1
    · have : (1 : ℕ) ≠ 1 + 2 ^ n := by have := Nat.two_pow_pos n; omega
      simp [hddmNoZeroDegCount, show n ≠ 0 by omega, show n ≠ 1 by omega]
    · rcases eq_or_ne k 2 with rfl | hk2
      · have hne : (2 : ℕ) ≠ 1 + 2 ^ n := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; omega
        simp [hddmNoZeroDegCount, show n ≠ 0 by omega, show n ≠ 1 by omega, hne]
      · rcases eq_or_ne k 3 with rfl | hk3
        · have hne : (3 : ℕ) ≠ 1 + 2 ^ n := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn2; omega
          have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
            rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
          have h2p : 1 ≤ 2 ^ (n - 2) := Nat.two_pow_pos _
          simp [hddmNoZeroDegCount, show n ≠ 0 by omega, show n ≠ 1 by omega, hne]; omega
        · have hhs := sum_Icc_noZeroDegCount_step (k := k) hn2
          simp only [hddmNoZeroDegCount, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega,
            show n ≠ 0 by omega, show n ≠ 1 by omega, Nat.add_sub_cancel, hk1, hk2, hk3, ↓reduceIte]
          omega

private lemma card_filter_hddmNoZero_deg {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Finset.univ.filter fun j : Fin (3 ^ n) ↦
        hddmLinkVec n j = 1 ∧ (hddmGraph n).degree j = k).card =
      hddmNoZeroDegCount n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing k with
  | zero =>
    rw [Finset.card_filter, sum_fin_three_pow_one]
    have h0v : hddmLinkVec 1 ⟨0, by decide⟩ = 0 := by rw [hddmLinkVec_one]; decide
    have h1v : hddmLinkVec 1 ⟨1, by decide⟩ = 1 := by rw [hddmLinkVec_one]; decide
    have h2v : hddmLinkVec 1 ⟨2, by decide⟩ = 1 := by rw [hddmLinkVec_one]; decide
    have h0d : (hddmGraph 1).degree ⟨0, by decide⟩ = 1 := hddmGraph_degree_zero (by decide)
    have h1d : (hddmGraph 1).degree ⟨1, by decide⟩ = 2 := by
      have hc : (⟨1, by decide⟩ : Fin (3 ^ 1)) = ⟨hddmCenter 1, hddmCenter_lt 1⟩ := by
        ext; simp [hddmCenter_def]
      rw [hc]; exact hddmGraph_degree_center (n := 1) (by decide)
    have h2d : (hddmGraph 1).degree ⟨2, by decide⟩ = 1 := hddmGraph_degree_last (n := 1) (by decide)
    simp only [h0v, h1v, h2v, h0d, h1d, h2d, hddmNoZeroDegCount]
    rcases eq_or_ne k 1 with rfl | hk1
    · norm_num
    · rcases eq_or_ne k 2 with rfl | hk2
      · norm_num
      · simp [hk1, hk2, hk1.symm, hk2.symm]
  | succ m ih =>
    let n := m + 1
    have hn1 : 1 ≤ n := by omega
    rw [card_filter_three_pow_succ n]
    have hleft : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
        hddmLinkVec (n + 1) ⟨r.val, lt_three_pow_succ r.isLt⟩ = 1 ∧
        (hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩ = k).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ↦ by
        rw [hddmLinkVec_succ_left _ r.isLt]; simp)
    let rLast : Fin (3 ^ n) :=
      ⟨3 ^ n - 1, by have := Nat.one_le_pow n 3 (by decide); omega⟩
    have hmid : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          hddmLinkVec (n + 1) ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ = 1 ∧
          (hddmGraph (n + 1)).degree ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ =
            k).card + (if k = 1 then 1 else 0) =
        hddmNoZeroDegCount n k + (if k = 1 + 2 ^ n then 1 else 0) := by
      have hsub := card_filter_eq_of_ne
        (fun r : Fin (3 ^ n) ↦ hddmLinkVec n r = 1 ∧ (hddmGraph n).degree r = k)
        (fun r : Fin (3 ^ n) ↦
          hddmLinkVec (n + 1) ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ = 1 ∧
          (hddmGraph (n + 1)).degree ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ = k)
        rLast fun r hr ↦ by
          rw [hddmLinkVec_succ_mid, hddmGraph_degree_succ_mid]
          have hne : r.val ≠ 3 ^ n - 1 := fun heq ↦ hr (Fin.ext heq)
          by_cases hr0 : r.val = 0
          · have hr_eq : r = ⟨0, Nat.one_le_pow n 3 (by decide)⟩ := Fin.ext hr0
            rw [hr_eq, hddmLinkVec_zero_site hn1]; simp
          · simp [hr0, hne]
      have hv_last : hddmLinkVec n rLast = 1 := hddmLinkVec_last n
      have hd_last : (hddmGraph n).degree rLast = 1 := hddmGraph_degree_last hn1
      have hr0 : rLast.val ≠ 0 := by
        have : 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn1
        dsimp [rLast]; omega
      have hml :
          hddmLinkVec (n + 1) ⟨3 ^ n + rLast.val, three_pow_add_lt_three_pow_succ rLast.isLt⟩ = 1 ∧
          (hddmGraph (n + 1)).degree
            ⟨3 ^ n + rLast.val, three_pow_add_lt_three_pow_succ rLast.isLt⟩ = k ↔
          k = 1 + 2 ^ n := by
        rw [hddmLinkVec_succ_mid, hv_last, hddmGraph_degree_succ_mid, hd_last]
        simp [hr0, rLast, eq_comm]
      have hp0 : (hddmLinkVec n rLast = 1 ∧ (hddmGraph n).degree rLast = k) ↔ k = 1 := by
        simp [hv_last, hd_last, eq_comm]
      have ihk : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          hddmLinkVec n r = 1 ∧ (hddmGraph n).degree r = k).card = hddmNoZeroDegCount n k := ih k
      rw [ihk] at hsub
      simp only [hp0, hml] at hsub; exact hsub
    let rC : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
    have hright : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          hddmLinkVec (n + 1) ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ =
            1 ∧
          (hddmGraph (n + 1)).degree
            ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ = k).card +
          (if k = 2 then 1 else 0) =
        hddmNoZeroDegCount n k + (if k = 3 then 1 else 0) := by
      have hsub := card_filter_eq_of_ne
        (fun r : Fin (3 ^ n) ↦ hddmLinkVec n r = 1 ∧ (hddmGraph n).degree r = k)
        (fun r : Fin (3 ^ n) ↦
          hddmLinkVec (n + 1)
            ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ = 1 ∧
          (hddmGraph (n + 1)).degree
            ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ = k)
        rC fun r hr ↦ by
          rw [hddmLinkVec_succ_right, hddmGraph_degree_succ_right]
          by_cases hv : hddmLinkVec n r = 1
          · have hnot : hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ ≠ 1 := fun h1 ↦
              hr (Fin.ext ((hddmLinkVec_reflect_center_iff n r).mp ⟨hv, h1⟩))
            have h0 : hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ = 0 :=
              hddmLinkVec_eq_zero_of_ne_one hnot
            simp [hv, h0]
          · simp [hv]
      have hv_c : hddmLinkVec n rC = 1 := hddmLinkVec_center n
      have hd_c : (hddmGraph n).degree rC = 2 := hddmGraph_degree_center hn1
      have hvc_ref : hddmLinkVec n ⟨3 ^ n - 1 - rC.val, by omega⟩ = 1 := by
        have : (⟨3 ^ n - 1 - rC.val, by omega⟩ : Fin (3 ^ n)) = rC := by
          ext; have := two_mul_hddmCenter_add_one n; dsimp [rC]; omega
        rw [this, hv_c]
      have hrc : hddmLinkVec (n + 1)
            ⟨2 * 3 ^ n + rC.val, two_mul_three_pow_add_lt_three_pow_succ rC.isLt⟩ = 1 ∧
          (hddmGraph (n + 1)).degree
            ⟨2 * 3 ^ n + rC.val, two_mul_three_pow_add_lt_three_pow_succ rC.isLt⟩ = k ↔ k = 3 := by
        rw [hddmLinkVec_succ_right, hv_c, hddmGraph_degree_succ_right, hd_c, hvc_ref]
        simp [eq_comm]
      have hp0 : (hddmLinkVec n rC = 1 ∧ (hddmGraph n).degree rC = k) ↔ k = 2 := by
        simp [hv_c, hd_c, eq_comm]
      have ihk : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          hddmLinkVec n r = 1 ∧ (hddmGraph n).degree r = k).card = hddmNoZeroDegCount n k := ih k
      rw [ihk] at hsub
      simp only [hp0, hrc] at hsub; exact hsub
    have hrec := hddmNoZeroDegCount_rec (k := k) hn1
    dsimp only [n] at hleft hmid hright hrec ⊢; omega

private lemma sum_Icc_degCount_step {n k : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ Finset.Icc 2 n, if k = 1 + 2 ^ m then 2 ^ (n + 1 - m) else 0) +
      (∑ l ∈ Finset.Icc 3 n,
        if k = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n + 1 - l) - 2 ^ (n + 2 - l) else 0) +
      2 * (∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n - 1 - m) else 0) =
      3 * ((∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n - m) else 0) +
        (∑ l ∈ Finset.Icc 3 (n - 1),
          if k = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n - l) - 2 ^ (n + 1 - l) else 0)) +
      2 * (∑ m ∈ Finset.Icc 2 (n - 1), if k - 1 = 1 + 2 ^ m then 2 ^ (n - 1 - m) else 0) +
      (if k = 1 + 2 ^ n then 2 else 0) := by
  have hsplit1 : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem1 : n ∉ Finset.Icc 2 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit1, Finset.sum_insert hnotmem1, show n + 1 - n = 1 by omega, pow_one]
  have hsum_odd :
      (∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n + 1 - m) else 0) +
        2 * (∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n - 1 - m) else 0) =
        3 * (∑ m ∈ Finset.Icc 2 (n - 1), if k = 1 + 2 ^ m then 2 ^ (n - m) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.mp hm
    split_ifs
    · rw [show n + 1 - m = (n - 1 - m) + 2 by omega, show n - m = (n - 1 - m) + 1 by omega,
        pow_add, pow_succ]; ring
    · ring
  have hshift_even :
      2 * (∑ m ∈ Finset.Icc 2 (n - 1), if k - 1 = 1 + 2 ^ m then 2 ^ (n - 1 - m) else 0) =
        ∑ l ∈ Finset.Icc 3 n, if k = 2 + 2 ^ (l - 1) then 2 * 2 ^ (n - l) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun a _ b _ h ↦ by omega)
      (fun l hl ↦ ⟨l - 1, by simp only [Finset.mem_Icc] at hl ⊢; omega, by
        simp only [Finset.mem_Icc] at hl; omega⟩)
      (fun m hm ↦ by
        have hm' := Finset.mem_Icc.mp hm
        have hiff : (k - 1 = 1 + 2 ^ m) ↔ (k = 2 + 2 ^ m) := by
          have := Nat.two_pow_pos m; omega
        simp only [Nat.add_sub_cancel, hiff]
        split_ifs
        · congr 2; omega
        · rfl)
  rcases eq_or_ne n 2 with rfl | hn3
  · rw [hshift_even]; simp
  · have hsplit2 : Finset.Icc 3 n = insert n (Finset.Icc 3 (n - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem2 : n ∉ Finset.Icc 3 (n - 1) := by simp only [Finset.mem_Icc]; omega
    have hterm_n :
        (if k = 2 + 2 ^ (n - 1) then 2 * 3 ^ (n + 1 - n) - 2 ^ (n + 2 - n) else 0) =
          if k = 2 + 2 ^ (n - 1) then 2 * 2 ^ (n - n) else 0 := by
      rw [show n + 1 - n = 1 by omega, show n + 2 - n = 2 by omega, Nat.sub_self]; norm_num
    have hsum_even :
        (∑ l ∈ Finset.Icc 3 (n - 1),
            if k = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n + 1 - l) - 2 ^ (n + 2 - l) else 0) =
          3 * (∑ l ∈ Finset.Icc 3 (n - 1),
              if k = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n - l) - 2 ^ (n + 1 - l) else 0) +
            ∑ l ∈ Finset.Icc 3 (n - 1), if k = 2 + 2 ^ (l - 1) then 2 * 2 ^ (n - l) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_Icc.mp hl
      split_ifs
      · have hle : 2 ^ ((n - l) + 1) ≤ 2 * 3 ^ (n - l) := by
          have hp : 2 ^ (n - l) ≤ 3 ^ (n - l) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
          rw [pow_succ']; omega
        rw [show n + 1 - l = (n - l) + 1 by omega, show n + 2 - l = (n - l) + 2 by omega]
        have hp3 : 3 ^ ((n - l) + 1) = 3 * 3 ^ (n - l) := by ring
        have hp2a : 2 ^ ((n - l) + 1) = 2 * 2 ^ (n - l) := by ring
        have hp2b : 2 ^ ((n - l) + 2) = 4 * 2 ^ (n - l) := by ring
        rw [hp3, hp2a, hp2b]; omega
      · ring
    rw [hshift_even, hsplit2, Finset.sum_insert hnotmem2, Finset.sum_insert hnotmem2, hterm_n,
      hsum_even]
    omega

private lemma hddmDegCount_rec {n k : ℕ} (hn : 1 ≤ n) :
    hddmDegCount (n + 1) k + 2 * hddmNoZeroDegCount n k + (if k = 1 then 2 else 0) =
      3 * hddmDegCount n k + 2 * (if 1 ≤ k then hddmNoZeroDegCount n (k - 1) else 0) +
        (if k = 1 + 2 ^ n then 2 else 0) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [hddmDegCount, hddmNoZeroDegCount]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [hddmDegCount, hddmNoZeroDegCount]
      · rcases eq_or_ne k 2 with rfl | hk2
        · simp [hddmDegCount, hddmNoZeroDegCount]
        · rcases eq_or_ne k 3 with rfl | hk3
          · simp [hddmDegCount, hddmNoZeroDegCount]
          · rcases eq_or_ne k 4 with rfl | hk4
            · simp [hddmDegCount, hddmNoZeroDegCount]
            · simp [hddmDegCount, hddmNoZeroDegCount, hk1, hk2, hk3, hk4, show 1 ≤ k by omega,
                show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega]
  · have hn2 : 2 ≤ n := by omega
    have hnz0 : hddmNoZeroDegCount n 0 = 0 := by
      simp only [hddmNoZeroDegCount, show n ≠ 0 by omega, show n ≠ 1 by omega,
        show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
        ↓reduceIte]
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Nat.ne_of_lt (by positivity))
    rcases eq_or_ne k 0 with rfl | hk0
    · have hs0 : (∑ m ∈ Finset.Icc 2 n, if 0 = 1 + 2 ^ m then 2 ^ (n + 1 - m) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Nat.ne_of_lt (by positivity))
      have hs1 : (∑ l ∈ Finset.Icc 3 n,
          if 0 = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n + 1 - l) - 2 ^ (n + 2 - l) else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Nat.ne_of_lt (by positivity))
      have hs2 : (∑ m ∈ Finset.Icc 2 (n - 1), if 0 = 1 + 2 ^ m then 2 ^ (n - m) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Nat.ne_of_lt (by positivity))
      have hs3 : (∑ l ∈ Finset.Icc 3 (n - 1),
          if 0 = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n - l) - 2 ^ (n + 1 - l) else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Nat.ne_of_lt (by positivity))
      have hne0 : (0 : ℕ) ≠ 1 + 2 ^ n := Nat.ne_of_lt (by positivity)
      simp only [hddmDegCount, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega,
        show n ≠ 0 by omega, show n ≠ 1 by omega, Nat.add_sub_cancel, hnz0,
        show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
        show (0 : ℕ) ≠ 4 by decide, hs0, hs1, hs2, hs3, hne0, ↓reduceIte]
      norm_num
    · rcases eq_or_ne k 1 with rfl | hk1
      · have hne : (1 : ℕ) ≠ 1 + 2 ^ n := by have := Nat.two_pow_pos n; omega
        have hnz1 : hddmNoZeroDegCount n 1 = 1 := by
          simp [hddmNoZeroDegCount, show n ≠ 0 by omega, show n ≠ 1 by omega]
        have hif0 : (if 1 ≤ (1 : ℕ) then hddmNoZeroDegCount n (1 - 1) else 0) = 0 := by
          simp [hnz0]
        simp only [hddmDegCount, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega,
          show n ≠ 0 by omega, show n ≠ 1 by omega, hnz1, hif0, hne, ↓reduceIte]
      · rcases eq_or_ne k 2 with rfl | hk2
        · have hne : (2 : ℕ) ≠ 1 + 2 ^ n := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; omega
          have hp3 : 3 ^ n = 3 * 3 ^ (n - 1) := by
            calc 3 ^ n = 3 ^ ((n - 1) + 1) := by congr 1; omega
              _ = 3 * 3 ^ (n - 1) := by rw [pow_succ']
          simp only [hddmDegCount, hddmNoZeroDegCount, show n + 1 ≠ 0 by omega,
            show n + 1 ≠ 1 by omega, show n ≠ 0 by omega, show n ≠ 1 by omega,
            Nat.add_sub_cancel, hne, ↓reduceIte]
          norm_num [hp3]
        · rcases eq_or_ne k 3 with rfl | hk3
          · have hne : (3 : ℕ) ≠ 1 + 2 ^ n := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn2; omega
            have h2p : 1 ≤ 2 ^ (n - 2) := Nat.two_pow_pos _
            have hp1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
              calc 2 ^ n = 2 ^ ((n - 1) + 1) := by congr 1; omega
                _ = 2 * 2 ^ (n - 1) := by rw [pow_succ']
            have hp2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
              calc 2 ^ (n - 1) = 2 ^ ((n - 2) + 1) := by congr 1; omega
                _ = 2 * 2 ^ (n - 2) := by rw [pow_succ']
            simp only [hddmDegCount, hddmNoZeroDegCount, show n + 1 ≠ 0 by omega,
              show n + 1 ≠ 1 by omega, show n ≠ 0 by omega, show n ≠ 1 by omega,
              Nat.add_sub_cancel, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              show (2 : ℕ) ≠ 1 by decide, show 1 ≤ (3 : ℕ) by decide,
              show (3 : ℕ) - 1 = 2 by decide, hne, ↓reduceIte]
            rw [hp1, hp2]; omega
          · rcases eq_or_ne k 4 with rfl | hk4
            · have hne : (4 : ℕ) ≠ 1 + 2 ^ n := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn2; omega
              rcases eq_or_ne n 2 with rfl | hn3
              · simp [hddmDegCount, hddmNoZeroDegCount]
              · have h3le : 3 ≤ n := by omega
                have h4n := hddm_four_count_le (show 2 ≤ n by omega)
                have h4n' := hddm_four_count_le (show 2 ≤ n + 1 by omega)
                have hsub2 : n + 1 - 2 = n - 1 := by omega
                have h3p : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
                  calc 3 ^ (n - 1) = 3 ^ ((n - 2) + 1) := by congr 1; omega
                    _ = 3 * 3 ^ (n - 2) := by rw [pow_succ']
                have hp1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
                  calc 2 ^ n = 2 ^ ((n - 1) + 1) := by congr 1; omega
                    _ = 2 * 2 ^ (n - 1) := by rw [pow_succ']
                have hp2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
                  calc 2 ^ (n - 1) = 2 ^ ((n - 2) + 1) := by congr 1; omega
                    _ = 2 * 2 ^ (n - 2) := by rw [pow_succ']
                have h2p : 1 ≤ 2 ^ (n - 2) := Nat.two_pow_pos _
                have hsum4 : (∑ m ∈ Finset.Icc 2 (n - 1),
                    if 4 = 1 + 2 ^ m then 2 ^ (n - 1 - m) else 0) = 0 :=
                  Finset.sum_eq_zero fun m hm ↦ by
                    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hm).1
                    simp [show (4 : ℕ) ≠ 1 + 2 ^ m by omega]
                simp only [hddmDegCount, hddmNoZeroDegCount, show n + 1 ≠ 0 by omega,
                  show n + 1 ≠ 1 by omega, show n ≠ 0 by omega, show n ≠ 1 by omega,
                  Nat.add_sub_cancel, hsub2, show (4 : ℕ) ≠ 1 by decide,
                  show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
                  show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
                  show 1 ≤ (4 : ℕ) by decide, show (4 : ℕ) - 1 = 3 by decide, hne, hsum4,
                  ↓reduceIte]
                rw [Nat.add_sub_cancel, hsub2] at h4n'
                rw [h3p, hp1, hp2] at h4n' ⊢
                rw [hp2] at h4n
                omega
            · have hs := sum_Icc_degCount_step (k := k) hn2
              simp only [hddmDegCount, hddmNoZeroDegCount, show n + 1 ≠ 0 by omega,
                show n + 1 ≠ 1 by omega, show n ≠ 0 by omega, show n ≠ 1 by omega,
                Nat.add_sub_cancel, hk1, hk2, hk3, hk4, show 1 ≤ k by omega,
                show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega,
                show k - 1 ≠ 3 by omega, ↓reduceIte]
              omega

private lemma card_filter_hddmDeg {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k).card =
      hddmDegCount n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing k with
  | zero =>
    rw [Finset.card_filter, sum_fin_three_pow_one]
    have h0d : (hddmGraph 1).degree ⟨0, by decide⟩ = 1 := hddmGraph_degree_zero (by decide)
    have h1d : (hddmGraph 1).degree ⟨1, by decide⟩ = 2 := by
      have hc : (⟨1, by decide⟩ : Fin (3 ^ 1)) = ⟨hddmCenter 1, hddmCenter_lt 1⟩ := by
        ext; simp [hddmCenter_def]
      rw [hc]; exact hddmGraph_degree_center (n := 1) (by decide)
    have h2d : (hddmGraph 1).degree ⟨2, by decide⟩ = 1 := hddmGraph_degree_last (n := 1) (by decide)
    simp only [h0d, h1d, h2d, hddmDegCount]
    rcases eq_or_ne k 1 with rfl | hk1
    · norm_num
    · rcases eq_or_ne k 2 with rfl | hk2
      · norm_num
      · simp [hk1, hk2, hk1.symm, hk2.symm]
  | succ m ih =>
    let n := m + 1
    have hn1 : 1 ≤ n := by omega
    rw [card_filter_three_pow_succ n]
    have hleft : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          (hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩ = k).card +
          hddmNoZeroDegCount n k =
        hddmDegCount n k + (if 1 ≤ k then hddmNoZeroDegCount n (k - 1) else 0) := by
      have hpart : (Finset.univ.filter fun r : Fin (3 ^ n) ↦ (hddmGraph n).degree r = k).card =
          (Finset.univ.filter fun r : Fin (3 ^ n) ↦
            hddmLinkVec n r = 0 ∧ (hddmGraph n).degree r = k).card +
          (Finset.univ.filter fun r : Fin (3 ^ n) ↦
            hddmLinkVec n r = 1 ∧ (hddmGraph n).degree r = k).card := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hle := hddmLinkVec_le_one n r
        rcases (by omega : hddmLinkVec n r = 0 ∨ hddmLinkVec n r = 1) with h0 | h1
        · simp [h0]
        · simp [h1]
      have hleft_part : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
            (hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩ = k).card =
          (Finset.univ.filter fun r : Fin (3 ^ n) ↦
            hddmLinkVec n r = 0 ∧ (hddmGraph n).degree r = k).card +
          (Finset.univ.filter fun r : Fin (3 ^ n) ↦
            hddmLinkVec n r = 1 ∧ (hddmGraph n).degree r + 1 = k).card := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hddmGraph_degree_succ_left]
        have hle := hddmLinkVec_le_one n r
        rcases (by omega : hddmLinkVec n r = 0 ∨ hddmLinkVec n r = 1) with h0 | h1
        · simp [h0]
        · simp [h1]
      have hshift : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
            hddmLinkVec n r = 1 ∧ (hddmGraph n).degree r + 1 = k).card =
          if 1 ≤ k then hddmNoZeroDegCount n (k - 1) else 0 := by
        split_ifs with hk1
        · rw [← card_filter_hddmNoZero_deg hn1 (k - 1)]; congr 1; ext r; simp; omega
        · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ↦ by omega)
      have hdeg : (Finset.univ.filter fun r : Fin (3 ^ n) ↦ (hddmGraph n).degree r = k).card =
          hddmDegCount n k := ih k
      rw [hpart, card_filter_hddmNoZero_deg hn1 k] at hdeg
      rw [hleft_part, hshift]; omega
    have hright_eq : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          (hddmGraph (n + 1)).degree ⟨2 * 3 ^ n + r.val,
            two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ = k).card =
        (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          (hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩ = k).card := by
      let rev : Fin (3 ^ n) → Fin (3 ^ n) := fun r ↦ ⟨3 ^ n - 1 - r.val, by omega⟩
      have hrr : ∀ r : Fin (3 ^ n), rev (rev r) = r := fun r ↦ by ext; dsimp [rev]; omega
      refine Finset.card_bij (fun r _ ↦ rev r)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rw [hddmGraph_degree_succ_right n r] at hr
          rw [hddmGraph_degree_succ_left n (rev r), hddmGraph_degree_reflect n r]
          exact hr)
        (fun r₁ _ r₂ _ h ↦ by have hv := congrArg Fin.val h; dsimp [rev] at hv; ext; omega)
        (fun s hs ↦ ⟨rev s, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          rw [hddmGraph_degree_succ_left n s] at hs
          rw [hddmGraph_degree_succ_right n (rev s), hddmGraph_degree_reflect n s]
          change (hddmGraph n).degree s + hddmLinkVec n (rev (rev s)) = k
          rw [hrr]; exact hs, hrr s⟩)
    let r0 : Fin (3 ^ n) := ⟨0, Nat.one_le_pow n 3 (by decide)⟩
    let rLast : Fin (3 ^ n) := ⟨3 ^ n - 1, by have := Nat.one_le_pow n 3 (by decide); omega⟩
    have hr0_ne_last : r0 ≠ rLast := fun h ↦ by
      have hv := congrArg Fin.val h
      have h3 : 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn1
      dsimp [r0, rLast] at hv; omega
    have hmid : (Finset.univ.filter fun r : Fin (3 ^ n) ↦
          (hddmGraph (n + 1)).degree ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ =
            k).card + (if k = 1 then 2 else 0) =
        hddmDegCount n k + (if k = 1 + 2 ^ n then 2 else 0) := by
      have hsub := card_filter_eq_of_ne_two
        (fun r : Fin (3 ^ n) ↦ (hddmGraph n).degree r = k)
        (fun r : Fin (3 ^ n) ↦
          (hddmGraph (n + 1)).degree ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ = k)
        hr0_ne_last fun r hr0 hrl ↦ by
          have hne0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hnel : r.val ≠ 3 ^ n - 1 := fun h ↦ hrl (Fin.ext h)
          rw [hddmGraph_degree_succ_mid]; simp [hne0, hnel]
      have hd0 : (hddmGraph n).degree r0 = 1 := hddmGraph_degree_zero hn1
      have hdl : (hddmGraph n).degree rLast = 1 := hddmGraph_degree_last hn1
      have hr0_last : r0.val ≠ 3 ^ n - 1 := fun h ↦ hr0_ne_last (Fin.ext h)
      have hrl_0 : rLast.val ≠ 0 := fun h ↦ hr0_ne_last (Fin.ext h.symm)
      have hm0 :
          (hddmGraph (n + 1)).degree ⟨3 ^ n + r0.val, three_pow_add_lt_three_pow_succ r0.isLt⟩ =
            k ↔ k = 1 + 2 ^ n := by
        rw [hddmGraph_degree_succ_mid, hd0]; simp [r0, hr0_last, eq_comm]
      have hml :
          (hddmGraph (n + 1)).degree
            ⟨3 ^ n + rLast.val, three_pow_add_lt_three_pow_succ rLast.isLt⟩ = k ↔
            k = 1 + 2 ^ n := by
        rw [hddmGraph_degree_succ_mid, hdl]; simp [rLast, hrl_0, eq_comm]
      have ihk : (Finset.univ.filter fun r : Fin (3 ^ n) ↦ (hddmGraph n).degree r = k).card =
          hddmDegCount n k := ih k
      rw [ihk] at hsub
      simp only [hd0, hdl, hm0, hml] at hsub
      split_ifs at hsub ⊢ <;> omega
    have hrec := hddmDegCount_rec (k := k) hn1
    dsimp only [n] at hleft hright_eq hmid hrec ⊢; omega

private lemma hddmDegCount_eq_zero_of_not_mem {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ∉ hddmDegreeSpectrum n) : hddmDegCount n k = 0 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [hddmDegreeSpectrum_def, le_refl, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hk
    simp [hddmDegCount, hk.1, hk.2]
  · have hn2 : 2 ≤ n := by omega
    rw [hddmDegreeSpectrum_def, ite_eq_right (fun h ↦ by omega)] at hk
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hddmOddDegrees_def,
      hddmEvenDegrees_def, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and] at hk
    rcases hk with ⟨⟨⟨hk1, hk2⟩, hkodd⟩, hkeven⟩
    have hk3 : k ≠ 3 := fun h3 ↦ hkodd 1 ⟨by omega, by omega⟩ (by omega)
    rcases eq_or_ne k 4 with rfl | hk4
    · have : n = 2 := by by_contra hn3; exact hkeven 1 ⟨by omega, by omega⟩ rfl
      subst this; decide
    · simp only [hddmDegCount, show n ≠ 0 by omega, show n ≠ 1 by omega, hk1, hk2, hk3, hk4,
        ↓reduceIte]
      have hs1 : ∑ m ∈ Finset.Icc 2 (n - 1),
          (if k = 1 + 2 ^ m then 2 ^ (n - m) else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hm' := Finset.mem_Icc.mp hm
          simp [show k ≠ 1 + 2 ^ m from fun heq ↦ hkodd m ⟨by omega, hm'.2⟩ heq.symm]
      have hs2 : ∑ l ∈ Finset.Icc 3 (n - 1),
          (if k = 2 + 2 ^ (l - 1) then 2 * 3 ^ (n - l) - 2 ^ (n + 1 - l) else 0) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hl' := Finset.mem_Icc.mp hl
          simp [show k ≠ 2 + 2 ^ (l - 1) from
            fun heq ↦ hkeven (l - 1) ⟨by omega, by omega⟩ heq.symm]
      rw [hs1, hs2]

/-- Every vertex degree of `hddmGraph n` ($n \ge 1$) lies in the degree spectrum
`hddmDegreeSpectrum n`. -/
theorem hddmGraph_degree_mem_spectrum {n : ℕ} (hn : 1 ≤ n) (j : Fin (3 ^ n)) :
    (hddmGraph n).degree j ∈ hddmDegreeSpectrum n := by
  by_contra hnot
  have h0 : (Finset.univ.filter fun u : Fin (3 ^ n) ↦
      (hddmGraph n).degree u = (hddmGraph n).degree j).card = 0 := by
    rw [card_filter_hddmDeg hn, hddmDegCount_eq_zero_of_not_mem hn hnot]
  have hpos : 0 < (Finset.univ.filter fun u : Fin (3 ^ n) ↦
      (hddmGraph n).degree u = (hddmGraph n).degree j).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  omega

/-- Exact generation-$n$ degree distribution $P^{(n)}(k)$
for the HDDM horizontal visibility graph. Totalized as `if k = 0 then 1 else 0` for $n = 0$. -/
noncomputable def hddmDegreeProb (n k : ℕ) : ℝ :=
  if n = 0 then if k = 0 then 1 else 0
  else if n = 1 then if k = 1 then 2 / 3 else if k = 2 then 1 / 3 else 0
  else if k = 1 then 2 / (3 : ℝ) ^ n
  else if k = 2 then 1 / 3
  else if k = 3 then (2 / 3 : ℝ) ^ (n - 1) - 2 / (3 : ℝ) ^ n
  else if k = 4 then 5 / 9 - (2 / 3 : ℝ) ^ (n - 1) + 1 / (3 : ℝ) ^ n
  else
    (∑ m ∈ Finset.Icc 2 (n - 1),
      if k = 1 + 2 ^ m then (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n else 0) +
    (∑ l ∈ Finset.Icc 3 (n - 1),
      if k = 2 + 2 ^ (l - 1) then
        2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n)
      else 0)

/-- Definitional unfolding of `hddmDegreeProb`. -/
theorem hddmDegreeProb_def (n k : ℕ) :
    hddmDegreeProb n k =
      if n = 0 then if k = 0 then 1 else 0
      else if n = 1 then if k = 1 then 2 / 3 else if k = 2 then 1 / 3 else 0
      else if k = 1 then 2 / (3 : ℝ) ^ n
      else if k = 2 then 1 / 3
      else if k = 3 then (2 / 3 : ℝ) ^ (n - 1) - 2 / (3 : ℝ) ^ n
      else if k = 4 then 5 / 9 - (2 / 3 : ℝ) ^ (n - 1) + 1 / (3 : ℝ) ^ n
      else
        (∑ m ∈ Finset.Icc 2 (n - 1),
          if k = 1 + 2 ^ m then (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n else 0) +
        (∑ l ∈ Finset.Icc 3 (n - 1),
          if k = 2 + 2 ^ (l - 1) then
            2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n)
          else 0) := by rfl

/-- In generation $n = 1$, $P^{(1)}(1) = 2 / 3$. -/
@[simp] theorem hddmDegreeProb_one_one : hddmDegreeProb 1 1 = 2 / 3 := by simp [hddmDegreeProb_def]

/-- In generation $n = 1$, $P^{(1)}(2) = 1 / 3$. -/
@[simp] theorem hddmDegreeProb_one_two : hddmDegreeProb 1 2 = 1 / 3 := by simp [hddmDegreeProb_def]

/-- In generation $n = 1$, $P^{(1)}(k) = 0$ for $k \notin \{1, 2\}$. -/
theorem hddmDegreeProb_one_of_ne {k : ℕ} (hk1 : k ≠ 1) (hk2 : k ≠ 2) :
    hddmDegreeProb 1 k = 0 := by simp [hddmDegreeProb_def, hk1, hk2]

/-- For every $n \ge 2$, $P^{(n)}(1) = 2 / 3^n$. -/
@[simp] theorem hddmDegreeProb_one {n : ℕ} (hn : 2 ≤ n) :
    hddmDegreeProb n 1 = 2 / (3 : ℝ) ^ n := by
  simp [hddmDegreeProb_def, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- For every $n \ge 2$, $P^{(n)}(2) = 1 / 3$. -/
@[simp] theorem hddmDegreeProb_two {n : ℕ} (hn : 2 ≤ n) :
    hddmDegreeProb n 2 = 1 / 3 := by
  simp [hddmDegreeProb_def, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- For every $n \ge 2$, $P^{(n)}(3) = (2/3)^{n-1} - 2 / 3^n$. -/
@[simp] theorem hddmDegreeProb_three {n : ℕ} (hn : 2 ≤ n) :
    hddmDegreeProb n 3 = (2 / 3 : ℝ) ^ (n - 1) - 2 / (3 : ℝ) ^ n := by
  simp [hddmDegreeProb_def, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- For every $n \ge 2$, $P^{(n)}(4) = 5/9 - (2/3)^{n-1} + 1 / 3^n$. -/
@[simp] theorem hddmDegreeProb_four {n : ℕ} (hn : 2 ≤ n) :
    hddmDegreeProb n 4 = 5 / 9 - (2 / 3 : ℝ) ^ (n - 1) + 1 / (3 : ℝ) ^ n := by
  simp [hddmDegreeProb_def, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- For every odd degree $k = 1 + 2^m \in \Lambda^{(n)}_{\mathrm{odd}}$ with $2 \le m \le n - 1$,
$P^{(n)}(1 + 2^m) = 2^{-m} (2 / 3)^n$. -/
@[simp] theorem hddmDegreeProb_one_add_two_pow {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n - 1) :
    hddmDegreeProb n (1 + 2 ^ m) = (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n := by
  have hm2 : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  rw [hddmDegreeProb_def]
  simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show 1 + 2 ^ m ≠ 1 by omega,
    show 1 + 2 ^ m ≠ 2 by omega, show 1 + 2 ^ m ≠ 3 by omega,
    show 1 + 2 ^ m ≠ 4 by omega, ↓reduceIte]
  have hs1 : ∑ r ∈ Finset.Icc 2 (n - 1),
      (if 1 + 2 ^ m = 1 + 2 ^ r then (2 : ℝ) ^ (-(r : ℤ)) * (2 / 3 : ℝ) ^ n else 0) =
      (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro r _ hrm
      have hne : m ≠ r := hrm.symm
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hm, hmn⟩)).elim
  have hs2 : ∑ l ∈ Finset.Icc 3 (n - 1),
      (if 1 + 2 ^ m = 2 + 2 ^ (l - 1) then
        2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hl' := Finset.mem_Icc.mp hl
      simp [(two_add_two_pow_ne_one_add_two_pow (l - 1) m (by omega) (by omega)).symm]
  rw [hs1, hs2, add_zero]

/-- For every even degree $k = 2 + 2^{l-1} \in \Lambda^{(n)}_{\mathrm{even}}$ with
$3 \le l \le n - 1$, $P^{(n)}(2 + 2^{l-1}) = 2 (3^{-l} - 2^{-l} (2 / 3)^n)$. -/
@[simp] theorem hddmDegreeProb_two_add_two_pow {n l : ℕ} (hl : 3 ≤ l) (hln : l ≤ n - 1) :
    hddmDegreeProb n (2 + 2 ^ (l - 1)) =
      2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n) := by
  have hl2 : 4 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ l - 1)
  rw [hddmDegreeProb_def]
  simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show 2 + 2 ^ (l - 1) ≠ 1 by omega,
    show 2 + 2 ^ (l - 1) ≠ 2 by omega, show 2 + 2 ^ (l - 1) ≠ 3 by omega,
    show 2 + 2 ^ (l - 1) ≠ 4 by omega, ↓reduceIte]
  have hs1 : ∑ m ∈ Finset.Icc 2 (n - 1),
      (if 2 + 2 ^ (l - 1) = 1 + 2 ^ m then (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n else 0) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp hm
      simp [two_add_two_pow_ne_one_add_two_pow (l - 1) m (by omega) (by omega)]
  have hs2 : ∑ r ∈ Finset.Icc 3 (n - 1),
      (if 2 + 2 ^ (l - 1) = 2 + 2 ^ (r - 1) then
        2 * ((3 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(r : ℤ)) * (2 / 3 : ℝ) ^ n) else 0) =
      2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n) := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro r hr hrl
      have hr' := Finset.mem_Icc.mp hr
      have hne : l - 1 ≠ r - 1 := by omega
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hl, hln⟩)).elim
  rw [hs1, hs2, zero_add]

/-- Off the degree spectrum $K^{(n)}$, the probability $P^{(n)}(k)$ vanishes. -/
theorem hddmDegreeProb_eq_zero_of_not_mem {n k : ℕ} (hn : 1 ≤ n) (hk : k ∉ hddmDegreeSpectrum n) :
    hddmDegreeProb n k = 0 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [hddmDegreeSpectrum_def, le_refl, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hk
    exact hddmDegreeProb_one_of_ne hk.1 hk.2
  · have hn2 : 2 ≤ n := by omega
    rw [hddmDegreeSpectrum_def, ite_eq_right (fun h ↦ by omega)] at hk
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hddmOddDegrees_def,
      hddmEvenDegrees_def, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and] at hk
    rcases hk with ⟨⟨⟨hk1, hk2⟩, hkodd⟩, hkeven⟩
    have hk3 : k ≠ 3 := fun h3 ↦ hkodd 1 ⟨by omega, by omega⟩ (by omega)
    rcases eq_or_ne k 4 with rfl | hk4
    · have : n = 2 := by by_contra hn3; exact hkeven 1 ⟨by omega, by omega⟩ rfl
      subst this; simp only [hddmDegreeProb_four (le_refl 2)]; norm_num
    · rw [hddmDegreeProb_def]
      simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, hk1, hk2, hk3, hk4, ↓reduceIte]
      have hs1 : ∑ m ∈ Finset.Icc 2 (n - 1),
          (if k = 1 + 2 ^ m then (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hm' := Finset.mem_Icc.mp hm
          simp [show k ≠ 1 + 2 ^ m from fun heq ↦ hkodd m ⟨by omega, hm'.2⟩ heq.symm]
      have hs2 : ∑ l ∈ Finset.Icc 3 (n - 1),
          (if k = 2 + 2 ^ (l - 1) then
            2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n) else 0) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hl' := Finset.mem_Icc.mp hl
          simp [show k ≠ 2 + 2 ^ (l - 1) from
            fun heq ↦ hkeven (l - 1) ⟨by omega, by omega⟩ heq.symm]
      rw [hs1, hs2, add_zero]

/-- Exact empirical degree distribution theorem for generation $n \ge 1$ of `hddmGraph n`. -/
theorem empirical_hddmDegree_eq_hddmDegreeProb {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (((Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k).card : ℕ) : ℝ) /
        ((3 ^ n : ℕ) : ℝ) =
      hddmDegreeProb n k := by
  rw [card_filter_hddmDeg hn k]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [hddmDegCount, hddmDegreeProb_def, one_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num
  · have hn2 : 2 ≤ n := by omega
    have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat]
    simp only [hddmDegCount, hddmDegreeProb_def, show n ≠ 0 by omega, show n ≠ 1 by omega,
      ↓reduceIte]
    have hp3a : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h3m : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    split_ifs with hk1 hk2 hk3 hk4
    · rfl
    · rw [Nat.cast_pow, Nat.cast_ofNat, hp3a]; field_simp
    · have hle : 2 ≤ 3 * 2 ^ (n - 1) := by
        have : 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n - 1)
        omega
      rw [Nat.cast_sub hle]; push_cast; rw [hp3a, div_pow]; field_simp
    · have hle := hddm_four_count_le hn2
      have hp3b : (3 : ℝ) ^ n = 9 * (3 : ℝ) ^ (n - 2) := by
        calc (3 : ℝ) ^ n = (3 : ℝ) ^ ((n - 2) + 2) := by congr 1; omega
          _ = 9 * (3 : ℝ) ^ (n - 2) := by rw [pow_add]; ring
      have hp3c : (3 : ℝ) ^ (n - 1) = 3 * (3 : ℝ) ^ (n - 2) := by
        calc (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ ((n - 2) + 1) := by congr 1; omega
          _ = 3 * (3 : ℝ) ^ (n - 2) := by rw [pow_succ']
      have h3b : (3 : ℝ) ^ (n - 2) ≠ 0 := by positivity
      rw [Nat.cast_sub hle]; push_cast; rw [div_pow, hp3b, hp3c]; field_simp; ring
    · push_cast; rw [add_div, Finset.sum_div, Finset.sum_div]; congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_Icc.mp hm
        split_ifs
        · have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
          rw [div_pow, zpow_neg, zpow_natCast, h2pow]; field_simp
        · simp
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl' := Finset.mem_Icc.mp hl
        split_ifs
        · have hle : 2 ^ (n + 1 - l) ≤ 2 * 3 ^ (n - l) := by
            have hp : 2 ^ (n - l) ≤ 3 ^ (n - l) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
            rw [show n + 1 - l = (n - l) + 1 by omega, pow_succ']; omega
          have h3pow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - l) * (3 : ℝ) ^ l := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - l) * (2 : ℝ) ^ l := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h2pow1 : (2 : ℝ) ^ (n + 1 - l) = 2 * (2 : ℝ) ^ (n - l) := by
            rw [show n + 1 - l = (n - l) + 1 by omega, pow_succ']
          have h3l : (3 : ℝ) ^ l ≠ 0 := by positivity
          have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
          rw [Nat.cast_sub hle]; push_cast
          rw [div_pow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h3pow, h2pow, h2pow1]
          field_simp
        · simp

/-- Normalization of the generation-$n$ degree distribution:
$\sum_{k \in K^{(n)}} P^{(n)}(k) = 1$ for every $n \ge 1$. -/
theorem sum_hddmDegreeProb {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ hddmDegreeSpectrum n, hddmDegreeProb n k = 1 := by
  have hsum_nat :
      ∑ k ∈ hddmDegreeSpectrum n,
        (Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k).card = 3 ^ n := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j)
      (s := Finset.univ) (t := hddmDegreeSpectrum n)
      (fun j _ ↦ hddmGraph_degree_mem_spectrum hn j)
    simpa using hfib.symm
  have h3ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  calc ∑ k ∈ hddmDegreeSpectrum n, hddmDegreeProb n k
      = ∑ k ∈ hddmDegreeSpectrum n,
          (((Finset.univ.filter fun j : Fin (3 ^ n) ↦
            (hddmGraph n).degree j = k).card : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ (empirical_hddmDegree_eq_hddmDegreeProb hn k).symm
    _ = ((∑ k ∈ hddmDegreeSpectrum n,
          (Finset.univ.filter fun j : Fin (3 ^ n) ↦
            (hddmGraph n).degree j = k).card : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) := by
        rw [← Finset.sum_div, Nat.cast_sum]
    _ = 1 := by rw [hsum_nat, div_self h3ne]

/-- Nonnegativity of `hddmDegreeProb n k` for all $n, k \in \mathbb{N}$. -/
theorem hddmDegreeProb_nonneg (n k : ℕ) : 0 ≤ hddmDegreeProb n k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hddmDegreeProb_def]; split_ifs <;> norm_num
  · rw [← empirical_hddmDegree_eq_hddmDegreeProb (by omega) k]; positivity

/-- The general $\Lambda^{(n)}_{\mathrm{odd}}$ probability branch formula
$2^{-m} (2 / 3)^n$ for odd degrees $1 + 2^m$ ($j = 2m + 1$) in . -/
noncomputable def hddmOddLambdaProb (n m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n

/-- Definitional unfolding of `hddmOddLambdaProb`. -/
theorem hddmOddLambdaProb_def (n m : ℕ) :
    hddmOddLambdaProb n m = (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n := by rfl

/-- The general $\Lambda^{(n)}_{\mathrm{even}}$ probability branch formula
$2 (3^{-l} - 2^{-l} (2 / 3)^n)$ for even degrees $2 + 2^{l-1}$ ($j = 2l$) in
. -/
noncomputable def hddmEvenLambdaProb (n l : ℕ) : ℝ :=
  2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n)

/-- Definitional unfolding of `hddmEvenLambdaProb`. -/
theorem hddmEvenLambdaProb_def (n l : ℕ) :
    hddmEvenLambdaProb n l =
      2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n) := by rfl

/-- Boundary erratum (`main.tex:127-128`, ) at $j = 3$ ($k = 3$,
$m = 1$): for every $n \ge 2$, the exact probability $P^{(n)}(3) = (2/3)^{n-1} - 2/3^n$ differs
from the general $\Lambda^{(n)}_{\mathrm{odd}}$ formula $2^{-1}(2/3)^n$. -/
theorem hddmDegreeProb_three_ne_oddLambdaProb {n : ℕ} (hn : 2 ≤ n) :
    hddmDegreeProb n 3 ≠ hddmOddLambdaProb n 1 := by
  rw [hddmDegreeProb_three hn, hddmOddLambdaProb_def]
  intro heq
  have hp3 : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hneg1 : (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
  have hmul := congrArg (· * (3 : ℝ) ^ n) heq
  have h3ne : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [hneg1, div_pow, div_pow] at hmul
  have hlhs : ((2 : ℝ) ^ (n - 1) / (3 : ℝ) ^ (n - 1) - 2 / (3 : ℝ) ^ n) * (3 : ℝ) ^ n =
      3 * (2 : ℝ) ^ (n - 1) - 2 := by rw [hp3]; field_simp
  have hrhs : (1 / 2 * ((2 : ℝ) ^ n / (3 : ℝ) ^ n)) * (3 : ℝ) ^ n =
      (2 : ℝ) ^ (n - 1) := by rw [hp2, hp3]; field_simp
  rw [hlhs, hrhs] at hmul
  have hlt : (1 : ℝ) < (2 : ℝ) ^ (n - 1) :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : n - 1 ≠ 0)
  linarith

/-- Boundary erratum (`main.tex:127-128`, ) at $j = 4$ ($k = 4$,
$l = 2$): for every $n \ge 3$, the exact probability $P^{(n)}(4) = 5/9 - (2/3)^{n-1} + 1/3^n$
differs from the general $\Lambda^{(n)}_{\mathrm{even}}$ formula $2(3^{-2} - 2^{-2}(2/3)^n)$. -/
theorem hddmDegreeProb_four_ne_evenLambdaProb {n : ℕ} (hn : 3 ≤ n) :
    hddmDegreeProb n 4 ≠ hddmEvenLambdaProb n 2 := by
  rw [hddmDegreeProb_four (by omega), hddmEvenLambdaProb_def]
  intro heq
  have hp3a : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp3b : (3 : ℝ) ^ n = 9 * (3 : ℝ) ^ (n - 2) := by
    calc (3 : ℝ) ^ n = (3 : ℝ) ^ ((n - 2) + 2) := by congr 1; omega
      _ = 9 * (3 : ℝ) ^ (n - 2) := by rw [pow_add]; ring
  have hp2 : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ ((n - 2) + 2) := by congr 1; omega
      _ = 4 * (2 : ℝ) ^ (n - 2) := by rw [pow_add]; ring
  have hp2b : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hneg3 : (3 : ℝ) ^ (-((2 : ℕ) : ℤ)) = 1 / 9 := by norm_num
  have hneg2 : (2 : ℝ) ^ (-((2 : ℕ) : ℤ)) = 1 / 4 := by norm_num
  have h3a : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have h3b : (3 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  have hmul := congrArg (· * (3 : ℝ) ^ n) heq
  rw [hneg3, hneg2, div_pow, div_pow] at hmul
  have hlhs : (5 / 9 - (2 : ℝ) ^ (n - 1) / (3 : ℝ) ^ (n - 1) + 1 / (3 : ℝ) ^ n) * (3 : ℝ) ^ n =
      5 * (3 : ℝ) ^ (n - 2) - 6 * (2 : ℝ) ^ (n - 2) + 1 := by
    rw [hp2b, add_mul, sub_mul, hp3b]; nth_rw 2 [← hp3b]; rw [hp3a]; field_simp; ring
  have hrhs : (2 * (1 / 9 - 1 / 4 * ((2 : ℝ) ^ n / (3 : ℝ) ^ n))) * (3 : ℝ) ^ n =
      2 * (3 : ℝ) ^ (n - 2) - 2 * (2 : ℝ) ^ (n - 2) := by
    rw [hp3b, hp2]; field_simp
  rw [hlhs, hrhs] at hmul
  have hp3c : (3 : ℝ) ^ (n - 2) = 3 * (3 : ℝ) ^ (n - 3) := by
    calc (3 : ℝ) ^ (n - 2) = (3 : ℝ) ^ ((n - 3) + 1) := by congr 1; omega
      _ = 3 * (3 : ℝ) ^ (n - 3) := by rw [pow_succ']
  have hp2c : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
    calc (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ ((n - 3) + 1) := by congr 1; omega
      _ = 2 * (2 : ℝ) ^ (n - 3) := by rw [pow_succ']
  have hle : (2 : ℝ) ^ (n - 3) ≤ (3 : ℝ) ^ (n - 3) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (n - 3)
  have h3pos : (1 : ℝ) ≤ (3 : ℝ) ^ (n - 3) := one_le_pow₀ (by norm_num)
  rw [hp3c, hp2c] at hmul
  linarith

/-- At $n = 2$, $P^{(2)}(4)$ and the general $\Lambda^{(2)}_{\mathrm{even}}$ formula at $l = 2$
both vanish and thus coincide. -/
theorem hddmDegreeProb_four_eq_evenLambdaProb_two :
    hddmDegreeProb 2 4 = hddmEvenLambdaProb 2 2 := by
  rw [hddmDegreeProb_four (le_refl 2), hddmEvenLambdaProb_def]; norm_num

end Papers.arxiv_2202_05125

end
