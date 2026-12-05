module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.HypergeometricLemmas

/-!
# Berkovich--Uncu Polynomials, Alternating Sums, and the Rogers--Szegő Identity

This module formalizes Section 3.1.1 of Chern--Li--Stanton--Xue--Yee (`arXiv:2209.07713`) under
standard Lean axioms:
1. Odd/even-indexed odd parts, Berkovich--Uncu polynomials $B_N(k, q)$, and their $q$-binomial
   closed form (`oddIndexedOddCount`, `evenIndexedOddCount`, `berkovichPoly`, `berkovichGenFun`).
2. Alternating sums $|\lambda|_{\mathrm{a}}$ and the Berkovich--Uncu / Zeng / Rogers--Szegő
   identities (`altSum`, `diagramsBounded`, `altGenFun`, `rogers_szego_identity`).

## Main declarations

- `oddIndexedOddCount`, `evenIndexedOddCount`, `singleTwoResidue_zero_eq_odd_sub_even`,
  `abs_singleTwoResidue_le_diagLength`, `strictDiagramsBounded`, `allStrictDiagramsBounded`,
  `berkovichCount`, `berkovichCount_example_ten`, `berkovichPoly`, `berkovich_poly_eval`,
  `berkovichGenFun`, `hasSum_berkovichPoly_mul_zpow`,
  `berkovichGenFun_eq_sum_allStrictDiagramsBounded`, `altSum`, `diagramsBounded`, `altGenFun`,
  `altGenFun_eval_sum_qBinom`, `rogers_szego_identity`, `altGenFun_eval_rogers_szego`.
- Reusable geometric and combinatorial lemmas: `strict_diagLength_le_rowLen_zero`,
  `strict_card_le_tri`, `isStrictDiagram_ofRowLensFin`, `card_diagramsBounded_le`,
  `summable_pow_add_one_mul_geom`.

## Source correspondence

- `main.tex` Section 3.1.1 (`lines 553–602`: `\label{berkovich2}`).
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### 1. Odd/Even-Indexed Odd Parts and Berkovich--Uncu Polynomials -/

/-- Number of odd-indexed ($1$-based $\lambda_1, \lambda_3, \dots$) odd positive parts of $\pi$. -/
def oddIndexedOddCount (π : YoungDiagram) : ℕ :=
  ((Finset.range (diagLength π)).filter fun i ↦ i % 2 = 0 ∧ π.rowLen i % 2 = 1).card

/-- Definitional expansion of `oddIndexedOddCount`. -/
theorem oddIndexedOddCount_def (π : YoungDiagram) : oddIndexedOddCount π =
    ((Finset.range (diagLength π)).filter fun i ↦ i % 2 = 0 ∧ π.rowLen i % 2 = 1).card := by
  rfl

@[simp, grind =]
theorem oddIndexedOddCount_bot : oddIndexedOddCount ⊥ = 0 := by simp [oddIndexedOddCount_def]

/-- Number of even-indexed ($1$-based $\lambda_2, \lambda_4, \dots$) odd positive parts of $\pi$. -/
def evenIndexedOddCount (π : YoungDiagram) : ℕ :=
  ((Finset.range (diagLength π)).filter fun i ↦ i % 2 = 1 ∧ π.rowLen i % 2 = 1).card

/-- Definitional expansion of `evenIndexedOddCount`. -/
theorem evenIndexedOddCount_def (π : YoungDiagram) : evenIndexedOddCount π =
    ((Finset.range (diagLength π)).filter fun i ↦ i % 2 = 1 ∧ π.rowLen i % 2 = 1).card := by
  rfl

@[simp, grind =]
theorem evenIndexedOddCount_bot : evenIndexedOddCount ⊥ = 0 := by simp [evenIndexedOddCount_def]

private lemma row_pm_one_sum (m : ℕ) (r : ℤ) :
    (∑ j ∈ Finset.range m, if ((j : ℤ) + r) % 2 = 0 then (1 : ℤ) else -1) =
      if m % 2 = 1 then (if r % 2 = 0 then 1 else -1) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      rcases Int.emod_two_eq_zero_or_one r with hr | hr <;> split_ifs <;> omega

/-- At shift $0$, `singleTwoResidue 0 π` equals odd-indexed minus even-indexed odd part counts. -/
theorem singleTwoResidue_zero_eq_odd_sub_even (π : YoungDiagram) :
    singleTwoResidue 0 π = (oddIndexedOddCount π : ℤ) - (evenIndexedOddCount π : ℤ) := by
  rw [singleTwoResidue_eq_sum_rows, oddIndexedOddCount_def, evenIndexedOddCount_def]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (∑ j ∈ Finset.range (π.rowLen i),
        if ((j : ℤ) - i + 0) % 2 = 0 then (1 : ℤ) else -1) =
      ∑ j ∈ Finset.range (π.rowLen i), if ((j : ℤ) + -(i : ℤ)) % 2 = 0 then 1 else -1 from
      Finset.sum_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg], row_pm_one_sum]
  rcases Nat.mod_two_eq_zero_or_one i with _ | _ <;>
    rcases Nat.mod_two_eq_zero_or_one (π.rowLen i) with _ | _ <;> split_ifs <;> omega

/-- For every shift $t_s \in \mathbb{Z}$ and diagram $\pi$, $|\omega_{t_s}(\pi)| \le \ell(\pi)$. -/
theorem abs_singleTwoResidue_le_diagLength (ts : ℤ) (π : YoungDiagram) :
    |singleTwoResidue ts π| ≤ diagLength π := by
  rw [singleTwoResidue_eq_sum_rows]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℤ)) fun i _ ↦ ?_).trans (by simp))
  rw [show (∑ j ∈ Finset.range (π.rowLen i),
        if ((j : ℤ) - i + ts) % 2 = 0 then (1 : ℤ) else -1) =
      ∑ j ∈ Finset.range (π.rowLen i),
        if ((j : ℤ) + (-(i : ℤ) + ts)) % 2 = 0 then 1 else -1 from
      Finset.sum_congr rfl fun _ _ ↦ by ring_nf, row_pm_one_sum]
  split_ifs <;> norm_num

/-- Finite set of strict Young diagrams of size $n$ whose largest part is at most $N$. -/
def strictDiagramsBounded (N n : ℕ) : Finset YoungDiagram :=
  (youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ π.rowLen 0 ≤ N

/-- Definitional expansion of `strictDiagramsBounded`. -/
theorem strictDiagramsBounded_def (N n : ℕ) : strictDiagramsBounded N n =
    (youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ π.rowLen 0 ≤ N := by
  rfl

@[simp, grind =]
theorem mem_strictDiagramsBounded {N n : ℕ} {π : YoungDiagram} :
    π ∈ strictDiagramsBounded N n ↔ π.card = n ∧ IsStrictDiagram π ∧ π.rowLen 0 ≤ N := by
  rw [strictDiagramsBounded_def, Finset.mem_filter, mem_youngDiagramsOfCard]

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma strict_rowLen_le_sub (π : YoungDiagram) (hπ : IsStrictDiagram π) :
    ∀ i < diagLength π, π.rowLen i ≤ π.rowLen 0 - i
  | 0, _ => by simp
  | i + 1, hi => by
    have := strict_rowLen_le_sub π hπ i (Nat.lt_of_succ_lt hi)
    have := isStrictDiagram_iff.mp hπ i (Nat.lt_of_succ_lt hi); omega

/-- Length of a strict Young diagram is bounded above by its first row length. -/
theorem strict_diagLength_le_rowLen_zero (π : YoungDiagram) (hπ : IsStrictDiagram π) :
    diagLength π ≤ π.rowLen 0 := by
  rcases eq_or_ne (diagLength π) 0 with h0 | hpos; · omega
  have hlt : diagLength π - 1 < diagLength π := by omega
  have := lt_diagLength_iff_rowLen_pos.mp hlt
  have := strict_rowLen_le_sub π hπ (diagLength π - 1) hlt; omega

/-- Size of a strict Young diagram with parts at most $N$ is bounded by $N(N+1)/2$. -/
theorem strict_card_le_tri (π : YoungDiagram) (hπ : IsStrictDiagram π) {N : ℕ}
    (hN : π.rowLen 0 ≤ N) : π.card ≤ N * (N + 1) / 2 := by
  have hL : diagLength π ≤ N := (strict_diagLength_le_rowLen_zero π hπ).trans hN
  rw [card_eq_sum_rowLen]
  refine ((Finset.sum_le_sum fun i hi ↦ ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun i ↦ N - i) (Finset.range_mono hL))).trans ?_
  · have := strict_rowLen_le_sub π hπ i (Finset.mem_range.mp hi); omega
  · clear hL hN hπ π; induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ' _ m, Nat.sub_zero,
        show (∑ k ∈ Finset.range m, (m + 1 - (k + 1))) = ∑ k ∈ Finset.range m, (m - k) from
          Finset.sum_congr rfl fun _ _ ↦ by omega]
      have := two_mul_tri_nat m; have := two_mul_tri_nat (m + 1); nlinarith

/-- Finite set of all strict Young diagrams whose largest part is at most $N$. -/
def allStrictDiagramsBounded (N : ℕ) : Finset YoungDiagram :=
  (Finset.range (N * (N + 1) / 2 + 1)).biUnion (strictDiagramsBounded N)

/-- Definitional expansion of `allStrictDiagramsBounded`. -/
theorem allStrictDiagramsBounded_def (N : ℕ) : allStrictDiagramsBounded N =
    (Finset.range (N * (N + 1) / 2 + 1)).biUnion (strictDiagramsBounded N) := by
  rfl

@[simp, grind =]
theorem mem_allStrictDiagramsBounded {N : ℕ} {π : YoungDiagram} :
    π ∈ allStrictDiagramsBounded N ↔ IsStrictDiagram π ∧ π.rowLen 0 ≤ N := by
  rw [allStrictDiagramsBounded_def, Finset.mem_biUnion]
  exact ⟨fun ⟨_, _, hπ⟩ ↦ (mem_strictDiagramsBounded.mp hπ).2, fun ⟨hπ, hN⟩ ↦
    ⟨π.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (strict_card_le_tri π hπ hN)),
      mem_strictDiagramsBounded.mpr ⟨rfl, hπ, hN⟩⟩⟩

@[simp, grind =]
theorem allStrictDiagramsBounded_zero : allStrictDiagramsBounded 0 = {⊥} := by
  ext π; rw [mem_allStrictDiagramsBounded, Finset.mem_singleton]
  exact ⟨fun ⟨_, h0⟩ ↦
      diagLength_eq_zero_iff.mp (Nat.le_zero.mp (rowLen_eq_zero_iff.mp (by omega))),
    fun h ↦ h ▸ ⟨isStrictDiagram_bot, by simp [YoungDiagram.rowLen_bot]⟩⟩

/-- The Berkovich--Uncu count $d_N(i, j, n)$ of strict diagrams of size $n$ with parts $\le N$,
$i$ odd-indexed odd parts, and $j$ even-indexed odd parts. -/
def berkovichCount (N i j n : ℕ) : ℕ :=
  ((strictDiagramsBounded N n).filter
    fun π ↦ oddIndexedOddCount π = i ∧ evenIndexedOddCount π = j).card

/-- Definitional expansion of `berkovichCount`. -/
theorem berkovichCount_def (N i j n : ℕ) : berkovichCount N i j n =
    ((strictDiagramsBounded N n).filter
      fun π ↦ oddIndexedOddCount π = i ∧ evenIndexedOddCount π = j).card := by
  rfl

/-- `YoungDiagram.ofRowLensFin f hf` is strict whenever all entries are positive and strictly
decreasing. -/
theorem isStrictDiagram_ofRowLensFin {m : ℕ} (f : Fin (m + 1) → ℕ) (hf : Antitone f)
    (hpos : ∀ i, 0 < f i) (hdec : ∀ k : Fin m, f k.succ < f k.castSucc) :
    IsStrictDiagram (YoungDiagram.ofRowLensFin f hf) := by
  rw [isStrictDiagram_iff, diagLength_ofRowLensFin_of_pos f hf hpos]; intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | rfl
  · exact (YoungDiagram.rowLen_ofRowLensFin f hf ⟨i + 1, Nat.succ_lt_succ him⟩).trans_lt
      ((hdec ⟨i, him⟩).trans_le (YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hi⟩).symm.le)
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf le_rfl,
      YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, Nat.lt_succ_self i⟩]
    exact hpos ⟨i, Nat.lt_succ_self i⟩

/-- Benchmark verification on $\pi = (10, 9, 7, 6, 5, 3, 2, 1)$ in the $d_{10}(2, 3, 43)$ filter. -/
theorem berkovichCount_example_ten :
    let π := YoungDiagram.ofRowLensFin ![10, 9, 7, 6, 5, 3, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    π ∈ (strictDiagramsBounded 10 43).filter
        (fun μ ↦ oddIndexedOddCount μ = 2 ∧ evenIndexedOddCount μ = 3) ∧
      1 ≤ berkovichCount 10 2 3 43 := by
  intro π
  have hlen : diagLength π = 8 :=
    diagLength_ofRowLensFin_of_pos ![10, 9, 7, 6, 5, 3, 2, 1] _ (by decide)
  have hrow : ∀ i : Fin 8, π.rowLen i = ![10, 9, 7, 6, 5, 3, 2, 1] i :=
    YoungDiagram.rowLen_ofRowLensFin _ _
  have hfilt : ∀ r : ℕ, ((Finset.range 8).filter fun i ↦ i % 2 = r ∧ π.rowLen i % 2 = 1).card =
      ((Finset.univ : Finset (Fin 8)).filter
        fun i ↦ i.1 % 2 = r ∧ ![10, 9, 7, 6, 5, 3, 2, 1] i % 2 = 1).card := fun r ↦ by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hi, h⟩ ↦ ⟨⟨i, hi⟩, by rwa [← hrow ⟨i, hi⟩], rfl⟩,
      fun ⟨j, hj, hij⟩ ↦ hij ▸ ⟨j.2, by rwa [hrow j]⟩⟩
  have hmem : π ∈ (strictDiagramsBounded 10 43).filter
      (fun μ ↦ oddIndexedOddCount μ = 2 ∧ evenIndexedOddCount μ = 3) := by
    rw [Finset.mem_filter, mem_strictDiagramsBounded, oddIndexedOddCount_def,
      evenIndexedOddCount_def, hlen, hfilt 0, hfilt 1]
    refine ⟨⟨by rw [YoungDiagram.card_ofRowLensFin]; decide,
      isStrictDiagram_ofRowLensFin _ _ (by decide) (by decide),
      by rw [hrow ⟨0, by decide⟩]; decide⟩, by decide, by decide⟩
  exact ⟨hmem, Finset.card_pos.mpr ⟨π, hmem⟩⟩

/-- Berkovich--Uncu polynomial $B_N(k, q) = \sum_{j, n \ge 0} d_N(j + k, j, n) q^n$. -/
def berkovichPoly {R : Type*} [CommRing R] (N : ℕ) (k : ℤ) (q : R) : R :=
  ∑ j ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N * (N + 1) / 2 + 1),
    (if 0 ≤ (j : ℤ) + k then (berkovichCount N ((j : ℤ) + k).toNat j n : R) else 0) * q ^ n

/-- Definitional expansion of `berkovichPoly`. -/
theorem berkovichPoly_def {R : Type*} [CommRing R] (N : ℕ) (k : ℤ) (q : R) :
    berkovichPoly N k q = ∑ j ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N * (N + 1) / 2 + 1),
      (if 0 ≤ (j : ℤ) + k then (berkovichCount N ((j : ℤ) + k).toNat j n : R) else 0) *
        q ^ n := by
  rfl

/-- Over any topological commutative ring, `berkovichPoly N k q` equals the doubly infinite sum
$\sum_{j=0}^\infty \sum_{n=0}^\infty d_N(j+k, j, n) q^n$. -/
theorem berkovichPoly_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    (N : ℕ) (k : ℤ) (q : R) : berkovichPoly N k q = ∑' j : ℕ, ∑' n : ℕ,
      (if 0 ≤ (j : ℤ) + k then (berkovichCount N ((j : ℤ) + k).toNat j n : R) else 0) * q ^ n := by
  rw [berkovichPoly_def]
  have h0n : ∀ j n : ℕ,
      N * (N + 1) / 2 < n → berkovichCount N ((j : ℤ) + k).toNat j n = 0 := by
    intro j n hn; rw [berkovichCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π hπ _; obtain ⟨hc, hs, hr⟩ := mem_strictDiagramsBounded.mp hπ
    have := strict_card_le_tri π hs hr; omega
  have h0j : ∀ j n : ℕ, N < j → berkovichCount N ((j : ℤ) + k).toNat j n = 0 := by
    intro j n hj; rw [berkovichCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro π hπ ⟨_, rfl⟩; obtain ⟨_, hs, hr⟩ := mem_strictDiagramsBounded.mp hπ
    have h1 : evenIndexedOddCount π ≤ diagLength π := (Finset.card_filter_le _ _).trans (by simp)
    have h2 := (strict_diagLength_le_rowLen_zero π hs).trans hr; omega
  have hinner : ∀ j : ℕ, (∑' n : ℕ, (if 0 ≤ (j : ℤ) + k then
        (berkovichCount N ((j : ℤ) + k).toNat j n : R) else 0) * q ^ n) =
      ∑ n ∈ Finset.range (N * (N + 1) / 2 + 1), (if 0 ≤ (j : ℤ) + k then
        (berkovichCount N ((j : ℤ) + k).toNat j n : R) else 0) * q ^ n :=
    fun j ↦ tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; split_ifs <;> simp [h0n j n hn]
  simp_rw [hinner]; symm; refine tsum_eq_sum fun j hj ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; split_ifs <;> simp [h0j j n hj]

/-- Combinatorial sum representation of `berkovichPoly N k q` over strict diagrams with parts
$\le N$ and `singleTwoResidue 0 π = k`. -/
theorem berkovichPoly_eq_sum_filter {R : Type*} [CommRing R] (N : ℕ) (k : ℤ) (q : R) :
    berkovichPoly N k q =
      ∑ π ∈ (allStrictDiagramsBounded N).filter (fun π ↦ singleTwoResidue 0 π = k),
        q ^ π.card := by
  rw [berkovichPoly_def, allStrictDiagramsBounded_def, Finset.filter_biUnion,
    Finset.sum_biUnion, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcard : ∀ π ∈ (strictDiagramsBounded N n).filter (fun π ↦ singleTwoResidue 0 π = k),
        q ^ π.card = q ^ n := fun π hπ ↦ by
      rw [(mem_strictDiagramsBounded.mp (Finset.mem_filter.mp hπ).1).1]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]; congr 1
    have hmaps : ∀ π ∈ (strictDiagramsBounded N n).filter (fun π ↦ singleTwoResidue 0 π = k),
        evenIndexedOddCount π ∈ Finset.range (N + 1) := fun π hπ ↦ by
      obtain ⟨_, hs, hr⟩ := mem_strictDiagramsBounded.mp (Finset.mem_filter.mp hπ).1
      have h2 : evenIndexedOddCount π ≤ diagLength π := (Finset.card_filter_le _ _).trans (by simp)
      have h3 := (strict_diagLength_le_rowLen_zero π hs).trans hr
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hjk
    · rw [berkovichCount_def]; congr 1; refine congrArg Finset.card (Finset.ext fun π ↦ ?_)
      simp only [Finset.mem_filter, singleTwoResidue_zero_eq_odd_sub_even]
      exact ⟨fun ⟨hπ, _, h2⟩ ↦ ⟨⟨hπ, by omega⟩, h2⟩, fun ⟨⟨hπ, _⟩, h2⟩ ↦ ⟨hπ, by omega, h2⟩⟩
    · suffices (((strictDiagramsBounded N n).filter (fun π ↦ singleTwoResidue 0 π = k)).filter
          (fun π ↦ evenIndexedOddCount π = j)) = ∅ by simp [this]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ; simp only [Finset.mem_filter, singleTwoResidue_zero_eq_odd_sub_even] at hπ; omega
  · intro n₁ _ n₂ _ hne; exact Finset.disjoint_left.mpr fun π h₁ h₂ ↦ hne
      ((mem_strictDiagramsBounded.mp (Finset.mem_filter.mp h₁).1).1.symm.trans
        (mem_strictDiagramsBounded.mp (Finset.mem_filter.mp h₂).1).1)

private lemma antitone_consTopRow (M : ℕ) (π : YoungDiagram) :
    Antitone (Fin.cons (max M (π.rowLen 0)) fun i : Fin (diagLength π) ↦ π.rowLen i.1) := by
  intro a b; refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
  · exact le_rfl
  · exact (π.rowLen_anti 0 j.1 (Nat.zero_le _)).trans (le_max_right _ _)
  · exact absurd hab (by simp)
  · exact π.rowLen_anti i.1 j.1 (Fin.succ_le_succ_iff.mp hab)

private def consTopRow (M : ℕ) (π : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin _ (antitone_consTopRow M π)

private lemma rowLen_consTopRow_zero {M : ℕ} {π : YoungDiagram} (h : π.rowLen 0 ≤ M) :
    (consTopRow M π).rowLen 0 = M :=
  (YoungDiagram.rowLen_ofRowLensFin _ _ 0).trans (max_eq_left h)

private lemma rowLen_consTopRow_succ (M : ℕ) (π : YoungDiagram) (i : ℕ) :
    (consTopRow M π).rowLen (i + 1) = π.rowLen i :=
  if hi : i < diagLength π then YoungDiagram.rowLen_ofRowLensFin _ _ (Fin.succ ⟨i, hi⟩)
  else (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _
    (Nat.succ_le_succ (Nat.not_lt.mp hi))).trans (rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hi)).symm

private lemma diagLength_consTopRow {M : ℕ} (hM : 0 < M) (π : YoungDiagram) :
    diagLength (consTopRow M π) = diagLength π + 1 :=
  diagLength_ofRowLensFin_of_pos _ _ fun i ↦ Fin.cases (lt_of_lt_of_le hM (le_max_left _ _))
    (fun j ↦ lt_diagLength_iff_rowLen_pos.mp j.2) i

private lemma card_consTopRow {M : ℕ} {π : YoungDiagram} (h : π.rowLen 0 ≤ M) :
    (consTopRow M π).card = M + π.card := by
  rw [consTopRow, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_succ, Fin.cons_zero,
    max_eq_left h, card_eq_sum_rowLen]
  congr 1; exact Fin.sum_univ_eq_sum_range (fun i ↦ π.rowLen i) (diagLength π)

private lemma isStrictDiagram_consTopRow {M : ℕ} (hM : 0 < M) {π : YoungDiagram}
    (hπ : IsStrictDiagram π) (h : π.rowLen 0 < M) : IsStrictDiagram (consTopRow M π) := by
  rw [isStrictDiagram_iff, diagLength_consTopRow hM π]; rintro (_ | j) hi
  · rw [rowLen_consTopRow_zero (le_of_lt h), rowLen_consTopRow_succ]; exact h
  · rw [rowLen_consTopRow_succ, rowLen_consTopRow_succ]
    exact isStrictDiagram_iff.mp hπ j (Nat.lt_of_succ_lt_succ hi)

private lemma singleTwoResidue_zero_consTopRow {M : ℕ} (hM : 0 < M) {π : YoungDiagram}
    (h : π.rowLen 0 ≤ M) :
    singleTwoResidue 0 (consTopRow M π) = ((M % 2 : ℕ) : ℤ) - singleTwoResidue 0 π := by
  rw [singleTwoResidue_eq_sum_rows, diagLength_consTopRow hM π, Finset.sum_range_succ',
    rowLen_consTopRow_zero h, singleTwoResidue_eq_sum_rows]
  have h0 : (∑ j ∈ Finset.range M, if ((j : ℤ) - (0 : ℕ) + 0) % 2 = 0 then (1 : ℤ) else -1) =
      ((M % 2 : ℕ) : ℤ) := by
    rw [show (∑ j ∈ Finset.range M, if ((j : ℤ) - (0 : ℕ) + 0) % 2 = 0 then (1 : ℤ) else -1) =
        ∑ j ∈ Finset.range M, if ((j : ℤ) + 0) % 2 = 0 then 1 else -1 from
        Finset.sum_congr rfl fun _ _ ↦ by simp, row_pm_one_sum]
    rcases Nat.mod_two_eq_zero_or_one M with hm | hm <;> simp [hm]
  have hrest : (∑ k ∈ Finset.range (diagLength π),
        ∑ j ∈ Finset.range ((consTopRow M π).rowLen (k + 1)),
          if ((j : ℤ) - ((k + 1 : ℕ) : ℤ) + 0) % 2 = 0 then (1 : ℤ) else -1) =
      -∑ k ∈ Finset.range (diagLength π), ∑ j ∈ Finset.range (π.rowLen k),
        if ((j : ℤ) - (k : ℤ) + 0) % 2 = 0 then (1 : ℤ) else -1 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rowLen_consTopRow_succ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
  rw [h0, hrest, add_comm, sub_eq_add_neg]

private lemma antitone_dropTopRow (π : YoungDiagram) :
    Antitone (fun i : Fin (diagLength π - 1) ↦ π.rowLen (i.1 + 1)) :=
  fun _ _ hij ↦ π.rowLen_anti _ _ (Nat.add_le_add_right hij 1)

private def dropTopRow (π : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin _ (antitone_dropTopRow π)

private lemma rowLen_dropTopRow (π : YoungDiagram) (i : ℕ) :
    (dropTopRow π).rowLen i = π.rowLen (i + 1) :=
  if hi : i < diagLength π - 1 then YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  else (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)).trans
    (rowLen_eq_zero_iff.mpr (by omega)).symm

private lemma consTopRow_dropTopRow {M : ℕ} {π : YoungDiagram} (h0 : π.rowLen 0 = M) :
    consTopRow M (dropTopRow π) = π := YoungDiagram.rowLen_injective <| funext <| fun
  | 0 => by
    have hle : (dropTopRow π).rowLen 0 ≤ M := by
      rw [rowLen_dropTopRow, ← h0]; exact π.rowLen_anti 0 1 (by omega)
    rw [rowLen_consTopRow_zero hle, h0]
  | j + 1 => by rw [rowLen_consTopRow_succ, rowLen_dropTopRow]

private lemma berkovichPoly_succ {R : Type*} [CommRing R] (m : ℕ) (k : ℤ) (q : R) :
    berkovichPoly (m + 1) k q =
      berkovichPoly m k q + q ^ (m + 1) * berkovichPoly m (((m + 1) % 2 : ℕ) - k) q := by
  rw [berkovichPoly_eq_sum_filter, berkovichPoly_eq_sum_filter, berkovichPoly_eq_sum_filter]
  set S := (allStrictDiagramsBounded (m + 1)).filter (fun π ↦ singleTwoResidue 0 π = k)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun π ↦ π.rowLen 0 ≤ m)]; congr 1
  · refine Finset.sum_congr (Finset.ext fun π ↦ ?_) fun _ _ ↦ rfl
    simp only [S, Finset.mem_filter, mem_allStrictDiagramsBounded]
    exact ⟨fun ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨⟨h1, by omega⟩, h2⟩, h3⟩⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun π ↦ dropTopRow π) (fun μ ↦ consTopRow (m + 1) μ) ?_ ?_ ?_ ?_ ?_
    · intro π hπ; simp only [S, Finset.mem_filter, mem_allStrictDiagramsBounded] at hπ ⊢
      have htop : π.rowLen 0 = m + 1 := by omega
      have hstrict' : IsStrictDiagram (dropTopRow π) := isStrictDiagram_iff.mpr fun i hi ↦ by
        have hpos : 0 < π.rowLen (i + 1) := by
          rw [← rowLen_dropTopRow]; exact lt_diagLength_iff_rowLen_pos.mp hi
        rw [rowLen_dropTopRow, rowLen_dropTopRow]
        exact isStrictDiagram_iff.mp hπ.1.1.1 (i + 1) (lt_diagLength_iff_rowLen_pos.mpr hpos)
      have hle' : (dropTopRow π).rowLen 0 ≤ m := by
        rw [rowLen_dropTopRow]
        have := isStrictDiagram_iff.mp hπ.1.1.1 0 (lt_diagLength_iff_rowLen_pos.mpr (by omega))
        omega
      have hres := singleTwoResidue_zero_consTopRow (Nat.succ_pos m) (Nat.le_succ_of_le hle')
      rw [consTopRow_dropTopRow htop, hπ.1.2] at hres; exact ⟨⟨hstrict', hle'⟩, by omega⟩
    · intro μ hμ; simp only [S, Finset.mem_filter, mem_allStrictDiagramsBounded] at hμ ⊢
      have hle1 : μ.rowLen 0 ≤ m + 1 := Nat.le_succ_of_le hμ.1.2
      refine ⟨⟨⟨isStrictDiagram_consTopRow (Nat.succ_pos m) hμ.1.1 (Nat.lt_succ_of_le hμ.1.2),
        by rw [rowLen_consTopRow_zero hle1]⟩, ?_⟩, by rw [rowLen_consTopRow_zero hle1]; omega⟩
      rw [singleTwoResidue_zero_consTopRow (Nat.succ_pos m) hle1, hμ.2]; ring
    · intro π hπ; simp only [S, Finset.mem_filter, mem_allStrictDiagramsBounded] at hπ
      exact consTopRow_dropTopRow (by omega)
    · intro μ _; exact YoungDiagram.rowLen_injective
        (funext fun i ↦ by rw [rowLen_dropTopRow, rowLen_consTopRow_succ])
    · intro π hπ; simp only [S, Finset.mem_filter, mem_allStrictDiagramsBounded] at hπ
      have htop : π.rowLen 0 = m + 1 := by omega
      have hle' : (dropTopRow π).rowLen 0 ≤ m + 1 := by
        rw [rowLen_dropTopRow]; exact (π.rowLen_anti 0 1 (by omega)).trans_eq htop
      rw [← pow_add, ← card_consTopRow hle', consTopRow_dropTopRow htop]

private lemma two_mul_sq_sub_nonneg (k : ℤ) : 0 ≤ 2 * k ^ 2 - k := by
  rcases le_or_gt k 0 with hk | hk
  · nlinarith
  · have : 1 ≤ k := by omega
    nlinarith

private lemma berkovichPoly_eval_aux {R : Type*} [CommRing R] (M : ℕ) (k : ℤ) (q : R) :
    berkovichPoly M k q = q ^ (2 * k ^ 2 - k).toNat * qBinomInt (q ^ 2) M ((M / 2 : ℕ) + k) := by
  induction M generalizing k with
  | zero =>
    rw [berkovichPoly_eq_sum_filter, allStrictDiagramsBounded_zero, Finset.filter_singleton,
      singleTwoResidue_bot, Nat.zero_div, Nat.cast_zero, zero_add]
    split_ifs with hk
    · subst hk; simp [card_eq_sum_rowLen]
    · rw [Finset.sum_empty]; rcases lt_or_gt_of_ne (Ne.symm hk) with hlt | hgt
      · rw [qBinomInt_of_neg_right _ hlt, mul_zero]
      · rw [qBinomInt_of_lt _ hgt, mul_zero]
  | succ m ih =>
    rw [berkovichPoly_succ, ih k, ih (((m + 1) % 2 : ℕ) - k)]
    obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [show (2 * N + 1) % 2 = 1 by omega, show (2 * N) / 2 = N by omega,
        show (2 * N + 1) / 2 = N by omega, Nat.cast_one]
      have hsymm : qBinomInt (q ^ 2) (2 * N : ℕ) ((N : ℤ) + (1 - k)) =
          qBinomInt (q ^ 2) (2 * N : ℕ) ((N : ℤ) + k - 1) := by
        rw [← qBinomInt_sub (q ^ 2) (Int.natCast_nonneg (2 * N)) ((N : ℤ) + k - 1)]
        congr 1; push_cast; ring
      have hpas := qBinomInt_pascal_first (q ^ 2) (N := ((2 * N + 1 : ℕ) : ℤ))
        (by omega) ((N : ℤ) + k)
      rw [show ((2 * N + 1 : ℕ) : ℤ) - 1 = ((2 * N : ℕ) : ℤ) by push_cast; ring] at hpas
      rw [hsymm, hpas, mul_add]; congr 1
      by_cases hbound : (N : ℤ) + k - 1 ≤ (2 * N : ℕ)
      · have := two_mul_sq_sub_nonneg k; have := two_mul_sq_sub_nonneg (1 - k)
        have hZ : ((2 * N + 1 : ℕ) : ℤ) + (2 * (1 - k) ^ 2 - (1 - k)) =
            (2 * k ^ 2 - k) + 2 * (((2 * N + 1 : ℕ) : ℤ) - ((N : ℤ) + k)) := by push_cast; ring
        have hexp : 2 * N + 1 + (2 * (1 - k) ^ 2 - (1 - k)).toNat =
            (2 * k ^ 2 - k).toNat + 2 * (((2 * N + 1 : ℕ) : ℤ) - ((N : ℤ) + k)).toNat := by omega
        rw [← mul_assoc, ← pow_add, hexp, pow_add, pow_mul, mul_assoc]
      · rw [qBinomInt_of_lt _ (by omega : ((2 * N : ℕ) : ℤ) < (N : ℤ) + k - 1)]; simp
    · rw [show (2 * N + 1 + 1) % 2 = 0 by omega, show (2 * N + 1) / 2 = N by omega,
        show (2 * N + 1 + 1) / 2 = N + 1 by omega, Nat.cast_zero, zero_sub]
      have hsymm : qBinomInt (q ^ 2) (2 * N + 1 : ℕ) ((N : ℤ) + -k) =
          qBinomInt (q ^ 2) (2 * N + 1 : ℕ) (((N + 1 : ℕ) : ℤ) + k) := by
        rw [← qBinomInt_sub (q ^ 2) (Int.natCast_nonneg (2 * N + 1)) (((N + 1 : ℕ) : ℤ) + k)]
        congr 1; push_cast; ring
      have hpas := qBinomInt_pascal_second (q ^ 2) (N := ((2 * N + 1 + 1 : ℕ) : ℤ))
        (by omega) (((N + 1 : ℕ) : ℤ) + k)
      rw [show ((2 * N + 1 + 1 : ℕ) : ℤ) - 1 = ((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((N + 1 : ℕ) : ℤ) + k - 1 = (N : ℤ) + k by push_cast; ring] at hpas
      rw [hsymm, hpas, mul_add]; congr 1
      by_cases hbound : 0 ≤ ((N + 1 : ℕ) : ℤ) + k
      · have := two_mul_sq_sub_nonneg k; have := two_mul_sq_sub_nonneg (-k)
        have hZ : ((2 * N + 1 + 1 : ℕ) : ℤ) + (2 * (-k) ^ 2 - -k) =
            (2 * k ^ 2 - k) + 2 * (((N + 1 : ℕ) : ℤ) + k) := by push_cast; ring
        have hexp : 2 * N + 1 + 1 + (2 * (-k) ^ 2 - -k).toNat =
            (2 * k ^ 2 - k).toNat + 2 * (((N + 1 : ℕ) : ℤ) + k).toNat := by omega
        rw [← mul_assoc, ← pow_add, hexp, pow_add, pow_mul, mul_assoc]
      · rw [qBinomInt_of_neg_right _ (not_le.mp hbound)]; simp

/-- Closed-form $q$-binomial evaluation of the Berkovich--Uncu polynomial: for $v \in \{0, 1\}$,
$B_{2N+v}(k, q) = q^{2k^2 - k} \begin{bmatrix} 2N + v \\ N + k \end{bmatrix}_{q^2}$. -/
theorem berkovich_poly_eval {R : Type*} [CommRing R] (N : ℕ) {v : ℕ} (hv : v ≤ 1) (k : ℤ)
    (q : R) : berkovichPoly (2 * N + v) k q =
      q ^ (2 * k ^ 2 - k).toNat * qBinomInt (q ^ 2) (2 * (N : ℤ) + v) ((N : ℤ) + k) := by
  rw [berkovichPoly_eval_aux, show (2 * N + v) / 2 = N by omega,
    show ((2 * N + v : ℕ) : ℤ) = 2 * (N : ℤ) + v by push_cast; ring]

/-- Generating polynomial $f_N(x, q) = \sum_{k=-N}^N B_N(k, q) x^k$ of strict partitions into parts
at most $N$ weighted by $x^{\omega_0(\pi)} q^{|\pi|}$. -/
def berkovichGenFun {K : Type*} [Field K] (N : ℕ) (x q : K) : K :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, berkovichPoly N k q * x ^ k

/-- Definitional expansion of `berkovichGenFun`. -/
theorem berkovichGenFun_def {K : Type*} [Field K] (N : ℕ) (x q : K) :
    berkovichGenFun N x q = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, berkovichPoly N k q * x ^ k := by
  rfl

private lemma berkovichPoly_eq_zero_of_notMem_Icc {R : Type*} [CommRing R] {N : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(N : ℤ)) N) (q : R) : berkovichPoly N k q = 0 := by
  rw [berkovichPoly_eq_sum_filter]; refine Finset.sum_eq_zero fun π hπ ↦ ?_
  rw [Finset.mem_filter, mem_allStrictDiagramsBounded] at hπ
  have habs := abs_singleTwoResidue_le_diagLength 0 π
  have hL := (strict_diagLength_le_rowLen_zero π hπ.1.1).trans hπ.1.2
  rw [hπ.2, abs_le] at habs; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hk

/-- Bilateral `HasSum` representation $f_N(x, q) = \sum_{k \in \mathbb{Z}} B_N(k, q) x^k$. -/
theorem hasSum_berkovichPoly_mul_zpow {K : Type*} [Field K] [TopologicalSpace K]
    (N : ℕ) (x q : K) :
    HasSum (fun k : ℤ ↦ berkovichPoly N k q * x ^ k) (berkovichGenFun N x q) :=
  berkovichGenFun_def N x q ▸ hasSum_sum_of_ne_finset_zero fun _ hk ↦ by
    rw [berkovichPoly_eq_zero_of_notMem_Icc hk, zero_mul]

/-- Combinatorial expansion $f_N(x, q) = \sum_{\pi \in \mathrm{allStrictDiagramsBounded}(N)}
x^{\omega_0(\pi)} q^{|\pi|}$. -/
theorem berkovichGenFun_eq_sum_allStrictDiagramsBounded {K : Type*} [Field K] (N : ℕ) (x q : K) :
    berkovichGenFun N x q =
      ∑ π ∈ allStrictDiagramsBounded N, x ^ (singleTwoResidue 0 π) * q ^ π.card := by
  rw [berkovichGenFun_def]
  have hmaps : ∀ π ∈ allStrictDiagramsBounded N,
      singleTwoResidue 0 π ∈ Finset.Icc (-(N : ℤ)) N := fun π hπ ↦ by
    rw [mem_allStrictDiagramsBounded] at hπ
    have habs := abs_le.mp (abs_singleTwoResidue_le_diagLength 0 π)
    have hL := (strict_diagLength_le_rowLen_zero π hπ.1).trans hπ.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [berkovichPoly_eq_sum_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2, mul_comm]

/-! ### 2. Alternating Sums and the Berkovich--Uncu / Zeng / Rogers--Szegő Identities -/

/-- Alternating sum $|\lambda|_{\mathrm{a}} = \sum_{i=0}^{\ell(\lambda)-1} (-1)^i \lambda_{i+1}$. -/
def altSum (lam : YoungDiagram) : ℤ :=
  ∑ i ∈ Finset.range (diagLength lam), (-1 : ℤ) ^ i * (lam.rowLen i : ℤ)

/-- Definitional expansion of `altSum`. -/
theorem altSum_def (lam : YoungDiagram) :
    altSum lam = ∑ i ∈ Finset.range (diagLength lam), (-1 : ℤ) ^ i * (lam.rowLen i : ℤ) := by
  rfl

@[simp, grind =]
theorem altSum_bot : altSum ⊥ = 0 := by simp [altSum_def]

private lemma altSum_consTopRow {M : ℕ} (hM : 0 < M) {μ : YoungDiagram} (h : μ.rowLen 0 ≤ M) :
    altSum (consTopRow M μ) = (M : ℤ) - altSum μ := by
  rw [altSum_def, diagLength_consTopRow hM μ, Finset.sum_range_succ', rowLen_consTopRow_zero h,
    pow_zero, one_mul, altSum_def, show (∑ k ∈ Finset.range (diagLength μ),
      (-1 : ℤ) ^ (k + 1) * ((consTopRow M μ).rowLen (k + 1) : ℤ)) =
      -∑ k ∈ Finset.range (diagLength μ), (-1 : ℤ) ^ k * (μ.rowLen k : ℤ) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rowLen_consTopRow_succ, pow_succ]; ring, add_comm, sub_eq_add_neg]

private lemma altSum_bounds_aux :
    ∀ L : ℕ, ∀ lam : YoungDiagram, diagLength lam = L →
      0 ≤ altSum lam ∧ altSum lam ≤ lam.rowLen 0
  | 0, lam, hL => by rw [diagLength_eq_zero_iff.mp hL]; simp [YoungDiagram.rowLen_bot]
  | L + 1, lam, hL => by
    have hpos : 0 < lam.rowLen 0 := lt_diagLength_iff_rowLen_pos.mp (by omega)
    have hdrop_len : diagLength (dropTopRow lam) = L := by
      have hp : ∀ i : Fin (diagLength lam - 1), 0 < lam.rowLen (i.1 + 1) :=
        fun i ↦ lt_diagLength_iff_rowLen_pos.mp (by omega)
      have := diagLength_ofRowLensFin_of_pos _ (antitone_dropTopRow lam) hp
      change diagLength (dropTopRow lam) = diagLength lam - 1 at this; omega
    have ih := altSum_bounds_aux L (dropTopRow lam) hdrop_len
    have hle : (dropTopRow lam).rowLen 0 ≤ lam.rowLen 0 := by
      rw [rowLen_dropTopRow]; exact lam.rowLen_anti 0 1 (by omega)
    have hcons := altSum_consTopRow hpos hle; rw [consTopRow_dropTopRow rfl] at hcons
    have hleZ : ((dropTopRow lam).rowLen 0 : ℤ) ≤ (lam.rowLen 0 : ℤ) := by exact_mod_cast hle
    omega

/-- Nonnegativity $0 \le |\lambda|_{\mathrm{a}}$ of the alternating sum of any Young diagram. -/
theorem altSum_nonneg (lam : YoungDiagram) : 0 ≤ altSum lam :=
  (altSum_bounds_aux (diagLength lam) lam rfl).1

/-- Upper bound $|\lambda|_{\mathrm{a}} \le \lambda_1$ on the alternating sum. -/
theorem altSum_le_rowLen_zero (lam : YoungDiagram) : altSum lam ≤ (lam.rowLen 0 : ℤ) :=
  (altSum_bounds_aux (diagLength lam) lam rfl).2

/-- Finite set of Young diagrams of size $n$ whose parts are at most $N$. -/
def diagramsBounded (N n : ℕ) : Finset YoungDiagram :=
  (youngDiagramsOfCard n).filter fun lam ↦ lam.rowLen 0 ≤ N

/-- Definitional expansion of `diagramsBounded`. -/
theorem diagramsBounded_def (N n : ℕ) :
    diagramsBounded N n = (youngDiagramsOfCard n).filter fun lam ↦ lam.rowLen 0 ≤ N := by
  rfl

@[simp, grind =]
theorem mem_diagramsBounded {N n : ℕ} {lam : YoungDiagram} :
    lam ∈ diagramsBounded N n ↔ lam.card = n ∧ lam.rowLen 0 ≤ N := by
  rw [diagramsBounded_def, Finset.mem_filter, mem_youngDiagramsOfCard]

/-- Number of Young diagrams of size $n$ with parts at most $N$ is bounded by $(n+1)^N$. -/
theorem card_diagramsBounded_le (N n : ℕ) : (diagramsBounded N n).card ≤ (n + 1) ^ N := by
  have hle : ∀ lam ∈ diagramsBounded N n, ∀ i : Fin N, lam.transpose.rowLen i.1 < n + 1 := by
    intro lam hlam i
    have hn : lam.transpose.card = n := lam.card_transpose.trans (mem_diagramsBounded.mp hlam).1
    have hrow : lam.transpose.rowLen i.1 ≤ lam.transpose.card :=
      if hi : i.1 < diagLength lam.transpose then by
        rw [card_eq_sum_rowLen]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)
      else by rw [rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hi)]; exact Nat.zero_le _
    omega
  calc (diagramsBounded N n).card = (diagramsBounded N n).attach.card := Finset.card_attach.symm
    _ ≤ (Finset.univ : Finset (Fin N → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn (fun x i ↦ ⟨x.1.transpose.rowLen i.1, hle x.1 x.2 i⟩)
          (fun _ _ ↦ Finset.mem_univ _) fun x _ y _ hxy ↦ Subtype.ext <| by
            have hT : x.1.transpose = y.1.transpose := YoungDiagram.rowLen_injective <| funext
              fun j ↦ if hj : j < N then congrArg Fin.val (congrFun hxy ⟨j, hj⟩) else by
                have hx0 : diagLength x.1.transpose ≤ j :=
                  diagLength_transpose x.1 ▸ (mem_diagramsBounded.mp x.2).2.trans (Nat.not_lt.mp hj)
                have hy0 : diagLength y.1.transpose ≤ j :=
                  diagLength_transpose y.1 ▸ (mem_diagramsBounded.mp y.2).2.trans (Nat.not_lt.mp hj)
                rw [rowLen_eq_zero_iff.mpr hx0, rowLen_eq_zero_iff.mpr hy0]
            simpa using congrArg YoungDiagram.transpose hT
    _ = (n + 1) ^ N := by simp

/-- Summability of $(n+1)^N r^n$ for $0 \le r < 1$. -/
theorem summable_pow_add_one_mul_geom (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ N * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (Finset.mem_singleton.not.mp hn)]
  · have h1 := (summable_pow_mul_geometric_of_norm_lt_one N
      (r := r) (by rw [Real.norm_of_nonneg hr0]; exact hr)).comp_injective (add_left_injective 1)
    exact (h1.mul_left r⁻¹).congr fun n ↦ by
      dsimp only [Function.comp_def]; rw [pow_succ r n]; field_simp [ne_of_gt hrpos]

private lemma summable_norm_diagramsBounded {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (N : ℕ) (x : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖∑ lam ∈ diagramsBounded N n, x ^ (altSum lam) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_add_one_mul_geom N (norm_nonneg q) hq).mul_left ((max 1 ‖x‖) ^ N))
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (max 1 ‖x‖) ^ N * ‖q‖ ^ n) fun lam hlam ↦ ?_).trans ?_)
  · have hle : (altSum lam).toNat ≤ N := by
      have := altSum_le_rowLen_zero lam; have := (mem_diagramsBounded.mp hlam).2; omega
    rw [norm_mul, show x ^ (altSum lam) = x ^ (altSum lam).toNat by
      rw [← zpow_natCast, Int.toNat_of_nonneg (altSum_nonneg lam)], norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg x) (le_max_right 1 ‖x‖)
      _).trans (pow_le_pow_right₀ (le_max_left 1 ‖x‖) hle)) (pow_nonneg (norm_nonneg q) n)
  · rw [Finset.sum_const, nsmul_eq_mul]
    calc ((diagramsBounded N n).card : ℝ) * ((max 1 ‖x‖) ^ N * ‖q‖ ^ n)
        ≤ ((n + 1 : ℕ) : ℝ) ^ N * ((max 1 ‖x‖) ^ N * ‖q‖ ^ n) := by
          gcongr; exact_mod_cast card_diagramsBounded_le N n
      _ = (max 1 ‖x‖) ^ N * (((n + 1 : ℕ) : ℝ) ^ N * ‖q‖ ^ n) := by ring

/-- Generating series $g_N(x, q)$ of partitions with parts $\le N$ weighted by
$|\lambda|_{\mathrm{a}}$ and $|\lambda|$. -/
noncomputable def altGenFun {𝕜 : Type*} [NontriviallyNormedField 𝕜] (N : ℕ) (x q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, ∑ lam ∈ diagramsBounded N n, x ^ (altSum lam) * q ^ n

/-- Definitional expansion of `altGenFun`. -/
theorem altGenFun_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (N : ℕ) (x q : 𝕜) :
    altGenFun N x q = ∑' n : ℕ, ∑ lam ∈ diagramsBounded N n, x ^ (altSum lam) * q ^ n := by
  rfl

@[simp, grind =]
theorem altGenFun_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (x q : 𝕜) :
    altGenFun 0 x q = 1 := by
  rw [altGenFun_def, tsum_eq_single 0]
  · have hd0 : diagramsBounded 0 0 = {⊥} := by
      ext lam; rw [mem_diagramsBounded, Finset.mem_singleton]
      refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨by simp [card_eq_sum_rowLen],
        by simp [YoungDiagram.rowLen_bot]⟩⟩
      rw [← diagLength_eq_zero_iff]; by_contra hne
      have := Finset.single_le_sum (f := lam.rowLen) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.pos_of_ne_zero hne))
      have := lt_diagLength_iff_rowLen_pos.mp (Nat.pos_of_ne_zero hne)
      rw [← card_eq_sum_rowLen, hc] at *; omega
    rw [hd0]; simp
  · intro n hn; suffices diagramsBounded 0 n = ∅ by rw [this, Finset.sum_empty]
    rw [Finset.eq_empty_iff_forall_notMem]; rintro lam hlam
    obtain ⟨hc, h0⟩ := mem_diagramsBounded.mp hlam
    have hL : diagLength lam = 0 := Nat.le_zero.mp (rowLen_eq_zero_iff.mp (by omega))
    rw [diagLength_eq_zero_iff.mp hL, card_eq_sum_rowLen] at hc; simp at hc; exact hn hc.symm

private lemma altGenFun_peel {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (m : ℕ) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) : altGenFun (m + 1) x q =
      altGenFun m x q + x ^ (m + 1) * q ^ (m + 1) * altGenFun (m + 1) x⁻¹ q := by
  set A : ℕ → 𝕜 → ℕ → 𝕜 := fun M y n ↦ ∑ lam ∈ diagramsBounded M n, y ^ (altSum lam) * q ^ n
  have hsum1 : Summable (A (m + 1) x) := (summable_norm_diagramsBounded (m + 1) x hq).of_norm
  have hsum0 : Summable (A m x) := (summable_norm_diagramsBounded m x hq).of_norm
  have hsum_inv : Summable (A (m + 1) x⁻¹) := (summable_norm_diagramsBounded (m + 1) x⁻¹ hq).of_norm
  have hlow : ∀ n ∈ Finset.range (m + 1), A (m + 1) x n = A m x n := fun n hn ↦ by
    refine Finset.sum_congr (Finset.ext fun lam ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_diagramsBounded]
    refine ⟨fun ⟨hc, _⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, _⟩ ↦ ⟨hc, by omega⟩⟩
    have hlt := Finset.mem_range.mp hn
    by_cases hlen : 0 < diagLength lam
    · have hle := Finset.single_le_sum (f := lam.rowLen) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hlen)
      rw [← card_eq_sum_rowLen, hc] at hle; omega
    · rw [rowLen_eq_zero_iff.mpr (by omega)]; exact Nat.zero_le m
  have hshift : ∀ r : ℕ, A (m + 1) x (r + (m + 1)) =
      A m x (r + (m + 1)) + x ^ (m + 1) * q ^ (m + 1) * A (m + 1) x⁻¹ r := fun r ↦ by
    dsimp only [A]
    rw [← Finset.sum_filter_add_sum_filter_not (diagramsBounded (m + 1) (r + (m + 1)))
      (fun lam ↦ lam.rowLen 0 ≤ m)]; congr 1
    · refine Finset.sum_congr (Finset.ext fun lam ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter, mem_diagramsBounded]; omega
    · rw [Finset.mul_sum]; refine Finset.sum_nbij' (fun lam ↦ dropTopRow lam)
        (fun μ ↦ consTopRow (m + 1) μ) ?_ ?_ ?_ ?_ ?_
      · intro lam hlam; simp only [Finset.mem_filter, mem_diagramsBounded] at hlam ⊢
        have htop : lam.rowLen 0 = m + 1 := by omega
        have hle' : (dropTopRow lam).rowLen 0 ≤ m + 1 := by
          rw [rowLen_dropTopRow]; exact (lam.rowLen_anti 0 1 (by omega)).trans_eq htop
        have hcard := card_consTopRow hle'; rw [consTopRow_dropTopRow htop, hlam.1.1] at hcard
        exact ⟨by omega, hle'⟩
      · intro μ hμ; simp only [Finset.mem_filter, mem_diagramsBounded] at hμ ⊢
        exact ⟨⟨by rw [card_consTopRow hμ.2, hμ.1]; ring, by rw [rowLen_consTopRow_zero hμ.2]⟩,
          by rw [rowLen_consTopRow_zero hμ.2]; omega⟩
      · intro lam hlam; simp only [Finset.mem_filter, mem_diagramsBounded] at hlam
        exact consTopRow_dropTopRow (by omega)
      · intro μ _; exact YoungDiagram.rowLen_injective (funext fun i ↦ by
          rw [rowLen_dropTopRow, rowLen_consTopRow_succ])
      · intro lam hlam; simp only [Finset.mem_filter, mem_diagramsBounded] at hlam
        have htop : lam.rowLen 0 = m + 1 := by omega
        have hle' : (dropTopRow lam).rowLen 0 ≤ m + 1 := by
          rw [rowLen_dropTopRow]; exact (lam.rowLen_anti 0 1 (by omega)).trans_eq htop
        have halt := altSum_consTopRow (by omega : 0 < m + 1) hle'
        rw [consTopRow_dropTopRow htop] at halt
        rw [halt, zpow_sub₀ hx, zpow_natCast, inv_zpow, div_eq_mul_inv, pow_add q r (m + 1)]
        ring
  change ∑' n, A (m + 1) x n =
    (∑' n, A m x n) + x ^ (m + 1) * q ^ (m + 1) * ∑' n, A (m + 1) x⁻¹ n
  rw [← hsum1.sum_add_tsum_nat_add (m + 1), ← hsum0.sum_add_tsum_nat_add (m + 1),
    Finset.sum_congr rfl hlow]; simp_rw [hshift]
  have hadd := (hsum0.comp_injective (add_left_injective (m + 1))).tsum_add
    (hsum_inv.mul_left (x ^ (m + 1) * q ^ (m + 1)))
  dsimp only [Function.comp_def] at hadd; rw [hadd, tsum_mul_left, add_assoc]

private lemma altGenFun_step {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (m : ℕ) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) * altGenFun (m + 1) x q =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * altGenFun m x q + x ^ (m + 1) * q ^ (m + 1) *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * altGenFun m x⁻¹ q) := by
  have hp1 := altGenFun_peel m hx hq; have hp2 := altGenFun_peel m (inv_ne_zero hx) hq
  rw [inv_inv] at hp2
  have hmul : x ^ (m + 1) * (x⁻¹) ^ (m + 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
  have h1 : (1 - (q ^ 2) ^ (m + 1)) * altGenFun (m + 1) x q =
      altGenFun m x q + x ^ (m + 1) * q ^ (m + 1) * altGenFun m x⁻¹ q := by
    calc (1 - (q ^ 2) ^ (m + 1)) * altGenFun (m + 1) x q
        = altGenFun (m + 1) x q - (q ^ (m + 1)) ^ 2 * altGenFun (m + 1) x q := by ring
      _ = altGenFun m x q + x ^ (m + 1) * q ^ (m + 1) * altGenFun m x⁻¹ q +
            (x ^ (m + 1) * (x⁻¹) ^ (m + 1) - 1) * (q ^ (m + 1)) ^ 2 * altGenFun (m + 1) x q := by
          conv_lhs => arg 1; rw [hp1]
          rw [hp2]; ring
      _ = _ := by rw [hmul, sub_self, zero_mul, zero_mul, add_zero]
  rw [TauCeti.qPochhammer_succ, ← pow_succ', mul_assoc, h1]; ring

private lemma sum_qBinom_step {K : Type*} [Field K] (m : ℕ) {x : K} (hx : x ≠ 0) (q : K) :
    (∑ j ∈ Finset.range (m + 2), x ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) (m + 1) j) =
      (∑ j ∈ Finset.range (m + 1), x ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) m j) +
        x ^ (m + 1) * q ^ (m + 1) *
          ∑ j ∈ Finset.range (m + 1), (x⁻¹) ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) m j := by
  have hrefl : x ^ (m + 1) * q ^ (m + 1) *
      (∑ j ∈ Finset.range (m + 1), (x⁻¹) ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) m j) =
      ∑ k ∈ Finset.range (m + 1),
        x ^ (k + 1) * q ^ (k + 1) * ((q ^ 2) ^ (m - k) * QAnalogue.qBinom (q ^ 2) m k) := by
    rw [← Finset.sum_range_reflect _ (m + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hxk : x ^ (m + 1) * (x⁻¹) ^ (m - k) = x ^ (k + 1) := by
      rw [← show k + 1 + (m - k) = m + 1 by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hx, one_pow, mul_one]
    have hqk : q ^ (m + 1) * q ^ (m - k) = q ^ (k + 1) * (q ^ 2) ^ (m - k) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [show m + 1 - 1 - k = m - k by omega, QAnalogue.qBinom_sub_self (q ^ 2) hkm]
    calc x ^ (m + 1) * q ^ (m + 1) *
          ((x⁻¹) ^ (m - k) * q ^ (m - k) * QAnalogue.qBinom (q ^ 2) m k)
        = (x ^ (m + 1) * (x⁻¹) ^ (m - k)) * (q ^ (m + 1) * q ^ (m - k)) *
            QAnalogue.qBinom (q ^ 2) m k := by ring
      _ = _ := by rw [hxk, hqk]; ring
  rw [hrefl, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m,
    Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
  simp only [pow_zero, QAnalogue.qBinom_zero_right, Nat.sub_self, QAnalogue.qBinom_self, mul_one]
  have hmid : (∑ k ∈ Finset.range m, x ^ (k + 1) * q ^ (k + 1) * QAnalogue.qBinom (q ^ 2) m (k + 1))
      + (∑ k ∈ Finset.range m,
        x ^ (k + 1) * q ^ (k + 1) * ((q ^ 2) ^ (m - k) * QAnalogue.qBinom (q ^ 2) m k)) =
      ∑ k ∈ Finset.range m,
        x ^ (k + 1) * q ^ (k + 1) * QAnalogue.qBinom (q ^ 2) (m + 1) (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_add, ← QAnalogue.qBinom_succ_succ']
  rw [← hmid]; ring

/-- First closed-form $q$-binomial identity for $g_M(x, q)$ when $\lVert q \rVert < 1$ and
$x \ne 0$. -/
theorem altGenFun_eval_sum_qBinom {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (M : ℕ) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) : altGenFun M x q =
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M)⁻¹ *
        ∑ j ∈ Finset.range (M + 1), x ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) M j := by
  have hmain : ∀ m : ℕ, ∀ y : 𝕜, y ≠ 0 →
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * altGenFun m y q =
        ∑ j ∈ Finset.range (m + 1), y ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) m j := by
    intro m; induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      rw [altGenFun_step m hy hq, ih y hy, ih y⁻¹ (inv_ne_zero hy), sum_qBinom_step m hy q]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  rw [← hmain M x hx,
    inv_mul_cancel_left₀ (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 M)]

private lemma rogers_szego_reflect {K : Type*} [Field K] (n u : ℕ) {y : K} (hy : y ≠ 0) (q : K) :
    y ^ (2 * n + u + 1) * q ^ (2 * n + u + 1) *
        (∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom (q ^ 4) n i * (y⁻¹) ^ (2 * i) * q ^ (2 * i) *
          TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) (n - i + u) *
          TauCeti.qPochhammer (-y * q) (q ^ 4) i) =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom (q ^ 4) n k *
        (y ^ (2 * k + u + 1) * q ^ (2 * k + u + 1) * (q ^ 4) ^ (n - k)) *
        TauCeti.qPochhammer (-y * q) (q ^ 4) (n - k) *
        TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) (k + u) := by
  rw [← Finset.sum_range_reflect _ (n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hy_pow : y ^ (2 * n + u + 1) * (y⁻¹) ^ (2 * (n - k)) = y ^ (2 * k + u + 1) := by
    rw [← show (2 * k + u + 1) + 2 * (n - k) = 2 * n + u + 1 by omega, pow_add, mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hy, one_pow, mul_one]
  have hq_pow :
      q ^ (2 * n + u + 1) * q ^ (2 * (n - k)) = q ^ (2 * k + u + 1) * (q ^ 4) ^ (n - k) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) + u = k + u by omega,
    QAnalogue.qBinom_sub_self (q ^ 4) hkn]
  calc y ^ (2 * n + u + 1) * q ^ (2 * n + u + 1) *
        (QAnalogue.qBinom (q ^ 4) n k * (y⁻¹) ^ (2 * (n - k)) * q ^ (2 * (n - k)) *
          TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) (k + u) *
          TauCeti.qPochhammer (-y * q) (q ^ 4) (n - k))
      = QAnalogue.qBinom (q ^ 4) n k * (y ^ (2 * n + u + 1) * (y⁻¹) ^ (2 * (n - k))) *
          (q ^ (2 * n + u + 1) * q ^ (2 * (n - k))) * TauCeti.qPochhammer (-y * q) (q ^ 4) (n - k) *
          TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) (k + u) := by ring
    _ = _ := by rw [hy_pow, hq_pow]; ring

/-- Rogers--Szegő polynomial identity for $v \in \{0, 1\}$ and $x \ne 0$. -/
theorem rogers_szego_identity {K : Type*} [Field K] (N : ℕ) {v : ℕ} (hv : v ≤ 1) {x : K}
    (hx : x ≠ 0) (q : K) :
    (∑ j ∈ Finset.range (2 * N + v + 1), x ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) (2 * N + v) j) =
      ∑ i ∈ Finset.range (N + 1), QAnalogue.qBinom (q ^ 4) N i * x ^ (2 * i) * q ^ (2 * i) *
        TauCeti.qPochhammer (-x * q) (q ^ 4) (N - i + v) *
        TauCeti.qPochhammer (-x⁻¹ * q) (q ^ 4) i := by
  suffices ∀ M : ℕ, ∀ y : K, y ≠ 0 →
      (∑ j ∈ Finset.range (M + 1), y ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) M j) =
        ∑ i ∈ Finset.range (M / 2 + 1),
          QAnalogue.qBinom (q ^ 4) (M / 2) i * y ^ (2 * i) * q ^ (2 * i) *
            TauCeti.qPochhammer (-y * q) (q ^ 4) (M / 2 - i + M % 2) *
            TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) i by
    have h := this (2 * N + v) x hx
    rwa [show (2 * N + v) / 2 = N by omega, show (2 * N + v) % 2 = v by omega] at h
  intro M; induction M with
  | zero => intro y _; simp
  | succ m ih =>
    intro y hy; rw [sum_qBinom_step m hy q, ih y hy, ih y⁻¹ (inv_ne_zero hy)]
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [show (2 * n) / 2 = n by omega, show (2 * n) % 2 = 0 by omega,
        show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega, inv_inv]
      have hrefl := rogers_szego_reflect n 0 hy q; simp only [add_zero] at hrefl ⊢
      rw [hrefl, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ y (2 * i), pow_succ q (2 * i),
        TauCeti.qPochhammer_succ (-y * q) (q ^ 4) (n - i)]; ring
    · rw [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega,
        show (2 * n + 1 + 1) / 2 = n + 1 by omega, show (2 * n + 1 + 1) % 2 = 0 by omega, inv_inv,
        rogers_szego_reflect n 1 hy q, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n,
        Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
      simp only [add_zero, QAnalogue.qBinom_zero_right, mul_zero, pow_zero, mul_one, one_mul,
        Nat.sub_zero, TauCeti.qPochhammer_zero, Nat.sub_self, QAnalogue.qBinom_self]
      have hmid : (∑ k ∈ Finset.range n, QAnalogue.qBinom (q ^ 4) n (k + 1) * y ^ (2 * (k + 1)) *
            q ^ (2 * (k + 1)) * TauCeti.qPochhammer (-y * q) (q ^ 4) (n - (k + 1) + 1) *
            TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) (k + 1)) +
          (∑ k ∈ Finset.range n, QAnalogue.qBinom (q ^ 4) n k * (y ^ (2 * k + 1 + 1) *
            q ^ (2 * k + 1 + 1) * (q ^ 4) ^ (n - k)) *
            TauCeti.qPochhammer (-y * q) (q ^ 4) (n - k) *
            TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) (k + 1)) =
          ∑ k ∈ Finset.range n, QAnalogue.qBinom (q ^ 4) (n + 1) (k + 1) * y ^ (2 * (k + 1)) *
            q ^ (2 * (k + 1)) * TauCeti.qPochhammer (-y * q) (q ^ 4) (n + 1 - (k + 1)) *
            TauCeti.qPochhammer (-y⁻¹ * q) (q ^ 4) (k + 1) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := Finset.mem_range.mp hk
        rw [show n - (k + 1) + 1 = n - k by omega, show n + 1 - (k + 1) = n - k by omega,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega, QAnalogue.qBinom_succ_succ']; ring
      rw [← hmid]; ring

/-- Rogers--Szegő / Berkovich--Uncu / Zeng evaluation of $g_{2N+v}(x, q)$ for $v \in \{0, 1\}$,
$\lVert q \rVert < 1$, and $x \ne 0$. -/
theorem altGenFun_eval_rogers_szego {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (N : ℕ) {v : ℕ} (hv : v ≤ 1) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    altGenFun (2 * N + v) x q = (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N + v))⁻¹ *
      ∑ i ∈ Finset.range (N + 1), QAnalogue.qBinom (q ^ 4) N i * x ^ (2 * i) * q ^ (2 * i) *
        TauCeti.qPochhammer (-x * q) (q ^ 4) (N - i + v) *
        TauCeti.qPochhammer (-x⁻¹ * q) (q ^ 4) i := by
  rw [altGenFun_eval_sum_qBinom (2 * N + v) hx hq, rogers_szego_identity N hv hx q]

end Papers.arxiv_2209_07713
