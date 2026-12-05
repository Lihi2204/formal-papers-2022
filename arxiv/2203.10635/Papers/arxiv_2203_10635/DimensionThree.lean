module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, Jorge Jiménez-Urroz,
   "Extendable orthogonal sets of integral vectors", arXiv:2203.10635,
   https://arxiv.org/abs/2203.10635, DOI: https://doi.org/10.1007/s40687-022-00357-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10635.CodimensionOne
public import Papers.arxiv_2203_10635.Quaternions

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Dimension Three Orthogonal Integral Extensions (`arXiv:2203.10635`, Section 4)

Formalization of Section 4 (`main.tex`, lines 483–565) of
Fernando Chamizo and Jorge Jiménez Urroz, *Extendable orthogonal sets of integral vectors*:
1. Sum-of-two-squares necessity for $\mathcal{O}_3(N, 2) \ne \emptyset$: if
   $S \in \mathcal{O}_3(N, 2)$, then $N = x^2 + y^2$ for some $x, y \in \mathbb{N}$.
2. Emptiness criterion for primes $q \equiv 3 \pmod{4}$ dividing $N$ to an odd power:
$\mathcal{O}_3(N, m) = \emptyset$ for $m \in \{2, 3\}$.
3. Positive squares and extendability:
   $\mathcal{C}_3(1, 3) \subseteq \mathcal{C}_3(1, 2)$, $\{n^2 : n \in \mathbb{Z}^+\} \subseteq
   \mathcal{C}_3(1, 3)$, the sharp repaired equality
   $\mathcal{C}_3(1, 3) = \{N > 0 \mid \mathrm{IsSquare}(N) \lor \mathcal{O}_3(N, 1) = \emptyset\}$,
   and the nonemptiness-guarded characterizations of $\mathcal{C}_3(1, 3)$ and
   $\mathcal{C}_3(2, 3)$, together with compiling counterexamples to the unguarded statement.
4. Strictness witnesses `18` and `98` separating $\mathcal{C}_3(1, 2)$ from $\mathcal{C}_3(1, 3)$
   (`main.tex` lines 537–539).

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10635`:
- `sumTwoSquares_of_mem_orthogonalIntSet_three_two`,
  `sumTwoSquares_int_of_mem_orthogonalIntSet_three_two`
- `orthogonalIntSet_three_eq_empty_of_prime_mod_four`
- `extendableNormSet_three_one_three_subset_one_two`,
  `isSquare_subset_extendableNormSet_three_one_three`,
  `extendableNormSet_three_one_three`,
  `extendableNormSet_three_one_three_nonempty`,
  `extendableNormSet_three_two_three_nonempty`,
  `mem_extendableNormSet_three_one_three_iff`,
  `mem_extendableNormSet_three_two_three_iff`
- `eighteen_mem_extendableNormSet_three_one_two`,
  `ninetyEight_mem_extendableNormSet_three_one_two`
- `erratum_orthogonalIntSet_three_seven_one_eq_empty`,
  `erratum_seven_mem_extendableNormSet_three_one_three`,
  `erratum_extendableNormSet_three_one_three_ne_squares`,
  `erratum_extendableNormSet_three_one_three_ne_two_three`,
  `erratum_case3sq_disproof`

## Source correspondence

Specification file: `main.tex` (Section 4, lines 483–565):
-  (lines 487–489):
  `sumTwoSquares_of_mem_orthogonalIntSet_three_two`,
  `sumTwoSquares_int_of_mem_orthogonalIntSet_three_two`.
-  (lines 515–517):
  `orthogonalIntSet_three_eq_empty_of_prime_mod_four`.
-  (lines 519–522):
  `extendableNormSet_three_one_three_subset_one_two`,
  `isSquare_subset_extendableNormSet_three_one_three`,
  repaired by `extendableNormSet_three_one_three`,
  `extendableNormSet_three_one_three_nonempty`, and
  `extendableNormSet_three_two_three_nonempty`; original unguarded equality chain
  refuted by `erratum_case3sq_disproof`.
- Strictness examples $N = 18$ and $N = 98$ (lines 537–539):
  `eighteen_mem_extendableNormSet_three_one_two`,
  `ninetyEight_mem_extendableNormSet_three_one_two`.

## Formalization Notes

- **Empty $\mathcal{O}_3(N, 1)$ and $\mathcal{O}_3(N, 2)$ vacuity in
  (lines 519–522)**:
  The source theorem asserts
  $\mathcal{C}_3(1, 3) = \mathcal{C}_3(2, 3) = \{n^2 : n \in \mathbb{Z}^+\}$.
  Under the paper's definition of $\mathcal{C}_d(n_1, n_2)$ (`main.tex` lines 109–120;
  `extendableNormSet`), any $N \in \mathbb{Z}^+$ with
  $\mathcal{O}_3(N, 1) = \emptyset$ lies vacuously in $\mathcal{C}_3(1, 3)$ and any
  $N \in \mathbb{Z}^+$ with $\mathcal{O}_3(N, 2) = \emptyset$ lies vacuously in
  $\mathcal{C}_3(2, 3)$. In particular:
  1. For $N = 7$, every sum of three squares is $\not\equiv 7 \pmod{8}$, so
     $\mathcal{O}_3(7, 1) = \emptyset$ (`erratum_orthogonalIntSet_three_seven_one_eq_empty`),
     giving $7 \in \mathcal{C}_3(1, 3)$ even though $7$ is not a square
     (`erratum_seven_mem_extendableNormSet_three_one_three`) and refuting
     $\mathcal{C}_3(1, 3) = \{n^2 : n \in \mathbb{Z}^+\}$
     (`erratum_extendableNormSet_three_one_three_ne_squares`).
  2. For $N = 3$, $\{(1, 1, 1)\} \in \mathcal{O}_3(3, 1)$ is non-extendable while
     $\mathcal{O}_3(3, 2) = \emptyset$, so $3 \in \mathcal{C}_3(2, 3) \setminus \mathcal{C}_3(1, 3)$
     and $\mathcal{C}_3(1, 3) \ne \mathcal{C}_3(2, 3)$
     (`erratum_extendableNormSet_three_one_three_ne_two_three`).
  3. Consequently the source equality chain fails (`erratum_case3sq_disproof`); the sharp repaired
     statements under standard Lean axioms are `extendableNormSet_three_one_three`,
     `extendableNormSet_three_one_three_nonempty`, and
     `extendableNormSet_three_two_three_nonempty`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2203_10635

/-! ### Sum-of-two-squares obstruction ( and ) -/

section SumTwoSquaresObstruction

private lemma valuation_add_contradiction {q N r s k l : ℕ} [hq : Fact q.Prime]
    (hN : N ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hsum : s + r = N)
    (hmN : multiplicity q N = 2 * k + 1) (hmr : multiplicity q r = 2 * l + 1)
    (hms : Even (multiplicity q s)) :
    2 * k + 2 ≤ multiplicity q s := by
  rcases hms with ⟨m, hm⟩
  have hms_eq : multiplicity q s = 2 * m := by omega
  have hcases : (m ≤ k ∧ m ≤ l) ∨ (l < k ∧ l < m) ∨ (k < l ∧ k < m) ∨ (k = l ∧ k < m) := by
    omega
  rcases hcases with ⟨hmk, hml⟩ | ⟨hlk, hlm⟩ | ⟨hkl, hkm⟩ | ⟨_, hkm⟩
  · exfalso
    have hdivN : q ^ (2 * m + 1) ∣ N :=
      (multiplicity_dvd_iff_le hN).mpr (by rw [hmN]; omega)
    have hdivr : q ^ (2 * m + 1) ∣ r :=
      (multiplicity_dvd_iff_le hr).mpr (by rw [hmr]; omega)
    have hdivs : q ^ (2 * m + 1) ∣ s := by
      have hsub := Nat.dvd_sub hdivN hdivr
      rwa [show N - r = s by omega] at hsub
    exact pow_succ_multiplicity_not_dvd hs (hms_eq ▸ hdivs)
  · exfalso
    have hdivN : q ^ (2 * l + 2) ∣ N :=
      (multiplicity_dvd_iff_le hN).mpr (by rw [hmN]; omega)
    have hdivs : q ^ (2 * l + 2) ∣ s :=
      (multiplicity_dvd_iff_le hs).mpr (by rw [hms_eq]; omega)
    have hdivr : q ^ (2 * l + 2) ∣ r := by
      have hsub := Nat.dvd_sub hdivN hdivs
      rwa [show N - s = r by omega] at hsub
    exact pow_succ_multiplicity_not_dvd (p := q) hr (by simpa [hmr] using hdivr)
  · exfalso
    have hdivs : q ^ (2 * k + 2) ∣ s :=
      (multiplicity_dvd_iff_le hs).mpr (by rw [hms_eq]; omega)
    have hdivr : q ^ (2 * k + 2) ∣ r :=
      (multiplicity_dvd_iff_le hr).mpr (by rw [hmr]; omega)
    have hdivN : q ^ (2 * k + 2) ∣ N := by
      rw [← hsum]
      exact Nat.dvd_add hdivs hdivr
    exact pow_succ_multiplicity_not_dvd (p := q) hN (by simpa [hmN] using hdivN)
  · omega

/-- Proposition  (`main.tex` lines 487–489): if `S ∈ orthogonalIntSet 3 N 2`,
then `N` is representable as a sum of two natural-number squares. -/
theorem sumTwoSquares_of_mem_orthogonalIntSet_three_two {N : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hS : S ∈ orthogonalIntSet 3 N 2) : ∃ x y : ℕ, N = x ^ 2 + y ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact ⟨0, 0, rfl⟩
  · rw [Nat.eq_sq_add_sq_iff]
    intro q hqmem hq4
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqFact : Fact q.Prime := ⟨hq⟩
    by_contra hnotEven
    have hoddN : Odd (padicValNat q N) := Nat.not_even_iff_odd.mp hnotEven
    rw [Nat.padicValNat_def] at hoddN
    rcases hoddN with ⟨k, hk⟩
    have hk' : multiplicity q N = 2 * k + 1 := hk
    have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hSdot.1
    let M : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![a, b]
    have hMimg :
        (Finset.univ.image (M : Fin 2 → Fin 3 → ℤ) : Finset (Fin 3 → ℤ)) = {a, b} := by
      refine Finset.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        fin_cases i
        · exact Finset.mem_insert_self a {b}
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have hMmem : (Finset.univ.image (M : Fin 2 → Fin 3 → ℤ)) ∈ orthogonalIntSet 3 N 2 := by
      rwa [hMimg]
    let s : Fin 3 → ℕ := fun j ↦ (a j).natAbs ^ 2 + (b j).natAbs ^ 2
    have hs_cast : ∀ j : Fin 3, (s j : ℤ) = a j ^ 2 + b j ^ 2 := fun j ↦ by
      simp [s, sq_abs]
    have hdvd_s : ∀ j : Fin 3, q ^ (2 * k + 2) ∣ s j := fun j ↦ by
      have hdet := det_deleteCol_sq_of_mem_orthogonalIntSet (by omega : 2 ≤ 3) hMmem j
      have hsumj : (∑ i : Fin 2, M i j ^ 2) = a j ^ 2 + b j ^ 2 := by
        simp [M, Fin.sum_univ_two]
      rw [hsumj, pow_one, ← hs_cast j] at hdet
      have hle : s j ≤ N := by
        have hsqnn : 0 ≤ (deleteCol M j).det ^ 2 := sq_nonneg _
        have hNint : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hNpos
        have hdiff : 0 ≤ (N : ℤ) - (s j : ℤ) := by nlinarith
        omega
      let r : ℕ := N - s j
      have hsum_sr : s j + r = N := Nat.add_sub_of_le hle
      let d : ℕ := (deleteCol M j).det.natAbs
      have hNr_eq : N * r = d ^ 2 := by
        have hr_cast : (r : ℤ) = (N : ℤ) - (s j : ℤ) := by
          dsimp [r]
          omega
        have hd_sq : (d : ℤ) ^ 2 = (deleteCol M j).det ^ 2 := by
          simp [d, sq_abs]
        zify
        rw [hd_sq, hdet, hr_cast]
      rcases Nat.eq_zero_or_pos (s j) with hs0 | hspos
      · rw [hs0]
        exact dvd_zero _
      · have hsEven : Even (multiplicity q (s j)) := by
          by_cases hqs : q ∣ s j
          · have hmem : q ∈ (s j).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqs, hspos.ne'⟩
            have h2 := Nat.eq_sq_add_sq_iff.mp ⟨(a j).natAbs, (b j).natAbs, rfl⟩ q hmem hq4
            rwa [Nat.padicValNat_def] at h2
          · rw [multiplicity_eq_zero_of_not_dvd hqs]
            exact Even.zero
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · have hsN : s j = N := by omega
          rw [hsN, hk'] at hsEven
          rcases hsEven with ⟨m, hm⟩
          omega
        · have hdpos : 0 < d := by
            by_contra hd0
            have hd0' : d = 0 := by omega
            rw [hd0', sq, mul_zero] at hNr_eq
            have hmul0 : N * r ≠ 0 := Nat.mul_ne_zero hNpos.ne' hrpos.ne'
            exact hmul0 hNr_eq
          have hmul_val : multiplicity q N + multiplicity q r = 2 * multiplicity q d := by
            rw [← Nat.multiplicity_mul hNpos.ne' hrpos.ne', hNr_eq, Nat.multiplicity_pow]
          have hrodd : Odd (multiplicity q r) := by
            rw [hk'] at hmul_val
            exact Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ ↦ by omega
          rcases hrodd with ⟨l, hl⟩
          have hle_val := valuation_add_contradiction hNpos.ne' hrpos.ne' hspos.ne' hsum_sr hk'
            hl hsEven
          exact (multiplicity_dvd_iff_le hspos.ne').mpr hle_val
    have hsum_tot : ∑ j : Fin 3, s j = 2 * N := by
      have ha_sq : a ⬝ᵥ a = (N : ℤ) := hSdot.2.1 a (Finset.mem_insert_self a {b})
      have hb_sq : b ⬝ᵥ b = (N : ℤ) :=
        hSdot.2.1 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      zify
      calc
        ∑ j : Fin 3, (s j : ℤ) = ∑ j : Fin 3, (a j ^ 2 + b j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ hs_cast j
        _ = a ⬝ᵥ a + b ⬝ᵥ b := by simp [dotProduct, Fin.sum_univ_three, sq]; ring
        _ = (2 * N : ℕ) := by rw [ha_sq, hb_sq]; push_cast; ring
    have hdvd_2N : q ^ (2 * k + 2) ∣ 2 * N := by
      rw [← hsum_tot]
      exact Finset.dvd_sum fun j _ ↦ hdvd_s j
    have hq_not_dvd_2 : ¬ q ∣ 2 := fun h ↦ by
      have hle2 := Nat.le_of_dvd (by omega) h
      omega
    have hcop : (q ^ (2 * k + 2)).Coprime 2 := (hq.coprime_iff_not_dvd.mpr hq_not_dvd_2).pow_left _
    have hdvd_N : q ^ (2 * k + 2) ∣ N := hcop.dvd_of_dvd_mul_left hdvd_2N
    exact pow_succ_multiplicity_not_dvd (p := q) hNpos.ne' (by simpa [hk'] using hdvd_N)

/-- Integral-squares form of Proposition : if `S ∈ orthogonalIntSet 3 N 2`,
then `(N : ℤ)` is a sum of two integer squares. -/
theorem sumTwoSquares_int_of_mem_orthogonalIntSet_three_two {N : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hS : S ∈ orthogonalIntSet 3 N 2) : ∃ x y : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 := by
  obtain ⟨x, y, hxy⟩ := sumTwoSquares_of_mem_orthogonalIntSet_three_two hS
  exact ⟨(x : ℤ), (y : ℤ), by exact_mod_cast hxy⟩

/-- Corollary  (`main.tex` lines 515–517): if a prime `q ≡ 3 (mod 4)` has odd
`q`-adic valuation in `N`, then `orthogonalIntSet 3 N m` is empty for `m ∈ {2, 3}`. -/
theorem orthogonalIntSet_three_eq_empty_of_prime_mod_four {N q m : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 3) (hodd : Odd (padicValNat q N)) (hm : m = 2 ∨ m = 3) :
    orthogonalIntSet 3 N m = ∅ := by
  have hval_ne0 : multiplicity q N ≠ 0 := by
    rw [← Nat.padicValNat_def]
    rcases hodd with ⟨k, hk⟩
    omega
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hval_ne0 (multiplicity_zero_right q)
  have hq_dvd : q ∣ N := Nat.multiplicity_dvd_of_ne_zero hval_ne0
  have hqmem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd, hN0⟩
  have hnot_sum : ¬ ∃ x y : ℕ, N = x ^ 2 + y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro h
    have heven := h q hqmem hq4
    rcases heven with ⟨t, ht⟩
    rcases hodd with ⟨k, hk⟩
    omega
  rw [Set.eq_empty_iff_forall_notMem]
  intro S hS
  rcases hm with rfl | rfl
  · exact hnot_sum (sumTwoSquares_of_mem_orthogonalIntSet_three_two hS)
  · have hScard : S.card = 3 := (mem_orthogonalIntSet_iff.mp hS).1
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
    have hT : T ∈ orthogonalIntSet 3 N 2 := hTcard ▸ orthogonalIntSet_subset hS hTS
    exact hnot_sum (sumTwoSquares_of_mem_orthogonalIntSet_three_two hT)

end SumTwoSquaresObstruction

/-! ### Characterization of $\mathcal{C}_3(1, 3)$ and $\mathcal{C}_3(2, 3)$ -/

section CaseThreeSquares

private lemma smul_image_mem_orthogonalIntSet {d M m g : ℕ} (hg : 0 < g)
    {S : Finset (Fin d → ℤ)} (hS : S ∈ orthogonalIntSet d M m) :
    S.image (fun v ↦ (g : ℤ) • v) ∈ orthogonalIntSet d (g ^ 2 * M) m := by
  have hinj : Function.Injective (fun v : Fin d → ℤ ↦ (g : ℤ) • v) := by
    intro u v huv
    funext i
    have hi := congrFun huv i
    have hg0 : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
    exact mul_left_cancel₀ hg0 (by simpa only [Pi.smul_apply, smul_eq_mul] using hi)
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S hinj, hS.1]
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hS.2.1 v hv]
    push_cast
    ring
  · intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg _ h)
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hS.2.2 hv₁ hv₂ hvne]
    simp

/-- Trivial inclusion of Theorem  (`main.tex` line 521):
`extendableNormSet 3 1 3 ⊆ extendableNormSet 3 1 2`. -/
theorem extendableNormSet_three_one_three_subset_one_two :
    extendableNormSet 3 1 3 ⊆ extendableNormSet 3 1 2 :=
  extendableNormSet_subset_mono_right (by omega) (by omega)

/-- Positive squares lie in `extendableNormSet 3 1 3` (, `main.tex` lines
526–535). -/
theorem isSquare_subset_extendableNormSet_three_one_three :
    {N : ℕ | 0 < N ∧ IsSquare N} ⊆ extendableNormSet 3 1 3 := by
  intro N ⟨hNpos, n, hn⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [mem_extendableNormSet_iff]
  refine ⟨hNpos, fun S hS ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (mem_orthogonalIntSet_iff_dotProduct.mp hS).1
  have ha_sq : a ⬝ᵥ a = (n : ℤ) ^ 2 := by
    have hdot := (mem_orthogonalIntSet_iff_dotProduct.mp hS).2.1 a (Finset.mem_singleton_self a)
    rw [hdot, hn]
    push_cast
    ring
  obtain ⟨g, Q, a', hg_pos, hQ_pos, hn_eq, hprim, ha_eq, ha'_sq⟩ :=
    exists_primitive_div_of_dotProduct_eq_sq hn_pos ha_sq
  obtain ⟨q, hq_norm, hq_mem⟩ :=
    exists_conj_unit_eq_vecToQuat_of_dotProduct hQ_pos ha'_sq hprim
  have hq_ne : q ≠ 0 := by
    rintro rfl
    simp at hq_norm
    omega
  have hT'_raw := conj_ijk_mem_orthogonalIntSet hq_ne
  have hnorm_eq : q.normSq.natAbs ^ 2 = Q ^ 2 := by
    rw [hq_norm, Int.natAbs_natCast]
  rw [hnorm_eq] at hT'_raw
  let T' : Finset (Fin 3 → ℤ) :=
    {conjBasisI q, conjBasisJ q, conjBasisK q}
  have ha'_mem : a' ∈ T' := by
    have h1 : a' = conjBasisI q ∨ a' = conjBasisJ q ∨
        a' = conjBasisK q := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem
      rcases hq_mem with h | h | h
      · left
        exact vecToQuat_injective (h.trans (vecToQuat_conjBasisI q).symm)
      · right; left
        exact vecToQuat_injective (h.trans (vecToQuat_conjBasisJ q).symm)
      · right; right
        exact vecToQuat_injective (h.trans (vecToQuat_conjBasisK q).symm)
    rcases h1 with rfl | rfl | rfl <;> simp [T']
  have hgQ : g ^ 2 * Q ^ 2 = N := by
    rw [← mul_pow, ← hn_eq, hn, sq]
  have hT : T'.image (fun v ↦ (g : ℤ) • v) ∈ orthogonalIntSet 3 N 3 := by
    rw [← hgQ]
    exact smul_image_mem_orthogonalIntSet hg_pos hT'_raw
  refine ⟨T'.image (fun v ↦ (g : ℤ) • v), hT, ?_⟩
  rw [Finset.singleton_subset_iff]
  exact Finset.mem_image.mpr ⟨a', ha'_mem, ha_eq.symm⟩

/-- Sharp repaired characterization of `extendableNormSet 3 1 3`:
`N ∈ extendableNormSet 3 1 3` if and only if `0 < N` and either `N` is a square or
`orthogonalIntSet 3 N 1 = ∅`. -/
theorem extendableNormSet_three_one_three :
    extendableNormSet 3 1 3 =
      {N : ℕ | 0 < N ∧ (IsSquare N ∨ orthogonalIntSet 3 N 1 = ∅)} := by
  ext N
  constructor
  · intro hN
    have hNmem := mem_extendableNormSet_iff.mp hN
    refine ⟨hNmem.1, ?_⟩
    by_cases hsq : IsSquare N
    · exact Or.inl hsq
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨S', hS', _⟩ := hNmem.2 S hS
      have hS'card : S'.card = 3 := (mem_orthogonalIntSet_iff.mp hS').1
      obtain ⟨T, hTS', hTcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S'.card by omega)
      have hT : T ∈ orthogonalIntSet 3 N 2 := hTcard ▸ orthogonalIntSet_subset hS' hTS'
      exact not_extendable_of_odd_not_isSquare ⟨1, rfl⟩ hsq T hT ⟨S', hS', hTS'⟩
  · rintro ⟨hNpos, hsq | hempty⟩
    · exact isSquare_subset_extendableNormSet_three_one_three ⟨hNpos, hsq⟩
    · rw [mem_extendableNormSet_iff]
      refine ⟨hNpos, fun S hS ↦ ?_⟩
      rw [hempty] at hS
      exact False.elim hS

private lemma orthogonalIntSet_three_one_nonempty_of_isSquare {N : ℕ}
    (hsq : IsSquare N) : (orthogonalIntSet 3 N 1).Nonempty := by
  obtain ⟨m, hm⟩ := hsq
  refine ⟨{![(m : ℤ), 0, 0]}, ?_⟩
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨Finset.card_singleton _, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_singleton.mp hv]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [hm]
    push_cast
    ring
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
    exact False.elim (huv (hu.trans hv.symm))

/-- Sharp repaired characterization of `extendableNormSet 3 1 3` under nonemptiness of
`O_3(N, 1)`. -/
theorem extendableNormSet_three_one_three_nonempty :
    {N ∈ extendableNormSet 3 1 3 | (orthogonalIntSet 3 N 1).Nonempty} =
      {N : ℕ | 0 < N ∧ IsSquare N} := by
  ext N
  constructor
  · rintro ⟨hN, ⟨S, hS⟩⟩
    rw [extendableNormSet_three_one_three] at hN
    rcases hN with ⟨hNpos, hsq | hempty⟩
    · exact ⟨hNpos, hsq⟩
    · rw [hempty] at hS
      exact False.elim hS
  · rintro ⟨hNpos, hsq⟩
    exact ⟨isSquare_subset_extendableNormSet_three_one_three ⟨hNpos, hsq⟩,
      orthogonalIntSet_three_one_nonempty_of_isSquare hsq⟩

/-- Sharp repaired characterization of `extendableNormSet 3 2 3` under nonemptiness of
`O_3(N, 2)`. -/
theorem extendableNormSet_three_two_three_nonempty :
    {N ∈ extendableNormSet 3 2 3 | (orthogonalIntSet 3 N 2).Nonempty} =
      {N : ℕ | 0 < N ∧ IsSquare N} :=
  extendableNormSet_pred_self_of_odd_nonempty ⟨1, rfl⟩

/-- Nonemptiness-guarded pointwise equivalence for `extendableNormSet 3 1 3`. -/
theorem mem_extendableNormSet_three_one_three_iff {N : ℕ}
    (hne : (orthogonalIntSet 3 N 1).Nonempty) :
    N ∈ extendableNormSet 3 1 3 ↔ 0 < N ∧ IsSquare N := by
  have h := congrArg (N ∈ ·) extendableNormSet_three_one_three_nonempty
  simpa [hne] using h

/-- Nonemptiness-guarded pointwise equivalence for `extendableNormSet 3 2 3`. -/
theorem mem_extendableNormSet_three_two_three_iff {N : ℕ}
    (hne : (orthogonalIntSet 3 N 2).Nonempty) :
    N ∈ extendableNormSet 3 2 3 ↔ 0 < N ∧ IsSquare N := by
  have h := congrArg (N ∈ ·) extendableNormSet_three_two_three_nonempty
  simpa [hne] using h

end CaseThreeSquares

/-! ### Strictness witnesses `18` and `98` (`main.tex` lines 537–539) -/

section StrictnessWitnesses

private lemma pair_mem_orthogonalIntSet {N : ℕ} (hN : 0 < N) {u w : Fin 3 → ℤ}
    (hu : u ⬝ᵥ u = (N : ℤ)) (hw : w ⬝ᵥ w = (N : ℤ)) (huw : u ⬝ᵥ w = 0) :
    ({u, w} : Finset (Fin 3 → ℤ)) ∈ orthogonalIntSet 3 N 2 := by
  have hne : u ≠ w := by
    intro h
    rw [h] at huw
    rw [hw] at huw
    exact (Int.natCast_ne_zero.mpr hN.ne') huw
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨Finset.card_pair hne, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · rw [Finset.mem_singleton.mp hx']
      exact hw
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact huw
    · rw [dotProduct_comm]
      exact huw
    · exact False.elim (hxy rfl)

private lemma exists_pair_of_signedPerm {N : ℕ} (hN : 0 < N) {u w v : Fin 3 → ℤ}
    (hu : u ⬝ᵥ u = (N : ℤ)) (hw : w ⬝ᵥ w = (N : ℤ)) (huw : u ⬝ᵥ w = 0)
    (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) (hv : v = signedPerm σ ε u) :
    ∃ S' ∈ orthogonalIntSet 3 N 2, ({v} : Finset (Fin 3 → ℤ)) ⊆ S' := by
  refine ⟨({u, w} : Finset (Fin 3 → ℤ)).image (signedPerm σ ε),
    signedPerm_image_mem_orthogonalIntSet σ ε (pair_mem_orthogonalIntSet hN hu hw huw), ?_⟩
  rw [Finset.singleton_subset_iff]
  exact Finset.mem_image.mpr ⟨u, Finset.mem_insert_self u {w}, hv.symm⟩

private lemma sorted_signedPerm_aux (v : Fin 3 → ℤ) (ε : Fin 3 → ℤˣ)
    (hε : ∀ i : Fin 3, (ε i : ℤ) * ((v i).natAbs : ℤ) = v i)
    {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (σ : Equiv.Perm (Fin 3))
    (heq : ∀ i : Fin 3, (![(x : ℤ), (y : ℤ), (z : ℤ)] (σ i)) = ((v i).natAbs : ℤ)) :
    ∃ (x' y' z' : ℕ) (σ' : Equiv.Perm (Fin 3)) (ε' : Fin 3 → ℤˣ),
      x' ≤ y' ∧ y' ≤ z' ∧ x' ^ 2 + y' ^ 2 + z' ^ 2 = (v ⬝ᵥ v).natAbs ∧
        v = signedPerm σ' ε' ![(x' : ℤ), (y' : ℤ), (z' : ℤ)] := by
  have hv : v = signedPerm σ ε ![(x : ℤ), (y : ℤ), (z : ℤ)] := by
    funext i
    simp only [signedPerm_apply, heq i, hε i]
  refine ⟨x, y, z, σ, ε, hxy, hyz, ?_, hv⟩
  have hdot : v ⬝ᵥ v = ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ℤ) := by
    rw [hv, dotProduct_signedPerm]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    push_cast
    ring
  rw [hdot, Int.natAbs_natCast]

private lemma exists_sorted_signedPerm (v : Fin 3 → ℤ) :
    ∃ (x y z : ℕ) (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ),
      x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = (v ⬝ᵥ v).natAbs ∧
        v = signedPerm σ ε ![(x : ℤ), (y : ℤ), (z : ℤ)] := by
  let a : Fin 3 → ℕ := fun i ↦ (v i).natAbs
  let ε : Fin 3 → ℤˣ := fun i ↦ if 0 ≤ v i then 1 else -1
  have hε : ∀ i : Fin 3, (ε i : ℤ) * ((v i).natAbs : ℤ) = v i := fun i ↦ by
    dsimp [ε]
    split_ifs with h
    · simp [Int.natAbs_of_nonneg h]
    · have hle : v i ≤ 0 := by omega
      simp [Int.ofNat_natAbs_of_nonpos hle]
  rcases le_or_gt (a 0) (a 1) with h01 | h10
  · rcases le_or_gt (a 1) (a 2) with h12 | h21
    · exact sorted_signedPerm_aux v ε hε h01 h12 1 (fun i ↦ by fin_cases i <;> rfl)
    · rcases le_total (a 0) (a 2) with h02 | h20
      · exact sorted_signedPerm_aux v ε hε h02 h21.le (Equiv.swap 1 2)
          (fun i ↦ by fin_cases i <;> rfl)
      · exact sorted_signedPerm_aux v ε hε h20 h01 (Equiv.swap 1 2 * Equiv.swap 0 2)
          (fun i ↦ by fin_cases i <;> rfl)
  · rcases le_or_gt (a 0) (a 2) with h02 | h20
    · exact sorted_signedPerm_aux v ε hε h10.le h02 (Equiv.swap 0 1)
        (fun i ↦ by fin_cases i <;> rfl)
    · rcases le_total (a 1) (a 2) with h12 | h21
      · exact sorted_signedPerm_aux v ε hε h12 h20.le (Equiv.swap 0 2 * Equiv.swap 1 2)
          (fun i ↦ by fin_cases i <;> rfl)
      · exact sorted_signedPerm_aux v ε hε h21 h10.le (Equiv.swap 0 2)
          (fun i ↦ by fin_cases i <;> rfl)

private def isSqLt100 (c : ℕ) : Bool :=
  c == 0 || c == 1 || c == 4 || c == 9 || c == 16 || c == 25 || c == 36 ||
    c == 49 || c == 64 || c == 81

private lemma isSqLt100_of_sq {z : ℕ} (hz : z ^ 2 ≤ 98) : isSqLt100 (z ^ 2) = true := by
  have hz9 : z ≤ 9 := by nlinarith
  have hdec : ∀ t : Fin 10, isSqLt100 (t.1 ^ 2) = true := by decide
  exact hdec ⟨z, by omega⟩

private lemma eighteen_sorted_cases {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = 18) :
    (x = 0 ∧ y = 3 ∧ z = 3) ∨ (x = 1 ∧ y = 1 ∧ z = 4) := by
  have hx : x ≤ 2 := by nlinarith
  have hy : y ≤ 3 := by nlinarith
  have hdec : ∀ (a : Fin 3) (b : Fin 4),
      (a.1 ≤ b.1 ∧ a.1 ^ 2 + 2 * b.1 ^ 2 ≤ 18 ∧ isSqLt100 (18 - a.1 ^ 2 - b.1 ^ 2) = true) →
      (a.1 = 0 ∧ b.1 = 3) ∨ (a.1 = 1 ∧ b.1 = 1) := by
    decide
  have hz_le : z ^ 2 ≤ 98 := by omega
  have hz_sq : isSqLt100 (18 - x ^ 2 - y ^ 2) = true := by
    rw [show 18 - x ^ 2 - y ^ 2 = z ^ 2 by omega]
    exact isSqLt100_of_sq hz_le
  have hcheck := hdec ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨hxy, by nlinarith, hz_sq⟩
  rcases hcheck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have hz3 : z = 3 := (Nat.pow_left_inj two_ne_zero).mp (by omega)
    exact ⟨rfl, rfl, hz3⟩
  · right
    have hz4 : z = 4 := (Nat.pow_left_inj two_ne_zero).mp (by omega)
    exact ⟨rfl, rfl, hz4⟩

private lemma ninetyEight_sorted_cases {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = 98) :
    (x = 0 ∧ y = 7 ∧ z = 7) ∨ (x = 1 ∧ y = 4 ∧ z = 9) ∨ (x = 3 ∧ y = 5 ∧ z = 8) := by
  have hx : x ≤ 5 := by nlinarith
  have hy : y ≤ 7 := by nlinarith
  have hdec : ∀ (a : Fin 6) (b : Fin 8),
      (a.1 ≤ b.1 ∧ a.1 ^ 2 + 2 * b.1 ^ 2 ≤ 98 ∧ isSqLt100 (98 - a.1 ^ 2 - b.1 ^ 2) = true) →
      (a.1 = 0 ∧ b.1 = 7) ∨ (a.1 = 1 ∧ b.1 = 4) ∨ (a.1 = 3 ∧ b.1 = 5) := by
    decide
  have hz_le : z ^ 2 ≤ 98 := by omega
  have hz_sq : isSqLt100 (98 - x ^ 2 - y ^ 2) = true := by
    rw [show 98 - x ^ 2 - y ^ 2 = z ^ 2 by omega]
    exact isSqLt100_of_sq hz_le
  have hcheck := hdec ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨hxy, by nlinarith, hz_sq⟩
  rcases hcheck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have hz7 : z = 7 := (Nat.pow_left_inj two_ne_zero).mp (by omega)
    exact ⟨rfl, rfl, hz7⟩
  · right; left
    have hz9 : z = 9 := (Nat.pow_left_inj two_ne_zero).mp (by omega)
    exact ⟨rfl, rfl, hz9⟩
  · right; right
    have hz8 : z = 8 := (Nat.pow_left_inj two_ne_zero).mp (by omega)
    exact ⟨rfl, rfl, hz8⟩

private lemma singleton_mem_orthogonalIntSet_three {N : ℕ} {v : Fin 3 → ℤ}
    (hv : v ⬝ᵥ v = (N : ℤ)) : ({v} : Finset (Fin 3 → ℤ)) ∈ orthogonalIntSet 3 N 1 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨Finset.card_singleton _, fun u hu ↦ (Finset.mem_singleton.mp hu) ▸ hv, ?_⟩
  intro u hu w hw huw
  rw [Finset.mem_coe, Finset.mem_singleton] at hu hw
  exact False.elim (huw (hu.trans hw.symm))

/-- Strictness witness (`main.tex` lines 537–539): `18 ∈ extendableNormSet 3 1 2` and
`18 ∉ extendableNormSet 3 1 3`. -/
theorem eighteen_mem_extendableNormSet_three_one_two :
    18 ∈ extendableNormSet 3 1 2 ∧ 18 ∉ extendableNormSet 3 1 3 := by
  refine ⟨?_, ?_⟩
  · rw [mem_extendableNormSet_iff]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (mem_orthogonalIntSet_iff_dotProduct.mp hS).1
    have hv_sq : v ⬝ᵥ v = 18 :=
      (mem_orthogonalIntSet_iff_dotProduct.mp hS).2.1 v (Finset.mem_singleton_self v)
    obtain ⟨x, y, z, σ, ε, hxy, hyz, hsum, hv⟩ := exists_sorted_signedPerm v
    rw [hv_sq] at hsum
    change x ^ 2 + y ^ 2 + z ^ 2 = 18 at hsum
    rcases eighteen_sorted_cases hxy hyz hsum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact exists_pair_of_signedPerm (N := 18) (by omega)
        (u := ![0, 3, 3]) (w := ![0, 3, -3]) (by decide) (by decide) (by decide) σ ε hv
    · exact exists_pair_of_signedPerm (N := 18) (by omega)
        (u := ![1, 1, 4]) (w := ![3, -3, 0]) (by decide) (by decide) (by decide) σ ε hv
  · have hne : (orthogonalIntSet 3 18 1).Nonempty :=
      ⟨{![0, 3, 3]}, singleton_mem_orthogonalIntSet_three (by decide)⟩
    rw [mem_extendableNormSet_three_one_three_iff hne]
    rintro ⟨_, m, hm⟩
    have hmle : m ≤ 4 := by nlinarith
    interval_cases m <;> omega

/-- Strictness witness (`main.tex` lines 537–539): `98 ∈ extendableNormSet 3 1 2` and
`98 ∉ extendableNormSet 3 1 3`. -/
theorem ninetyEight_mem_extendableNormSet_three_one_two :
    98 ∈ extendableNormSet 3 1 2 ∧ 98 ∉ extendableNormSet 3 1 3 := by
  refine ⟨?_, ?_⟩
  · rw [mem_extendableNormSet_iff]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (mem_orthogonalIntSet_iff_dotProduct.mp hS).1
    have hv_sq : v ⬝ᵥ v = 98 :=
      (mem_orthogonalIntSet_iff_dotProduct.mp hS).2.1 v (Finset.mem_singleton_self v)
    obtain ⟨x, y, z, σ, ε, hxy, hyz, hsum, hv⟩ := exists_sorted_signedPerm v
    rw [hv_sq] at hsum
    change x ^ 2 + y ^ 2 + z ^ 2 = 98 at hsum
    rcases ninetyEight_sorted_cases hxy hyz hsum with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact exists_pair_of_signedPerm (N := 98) (by omega)
        (u := ![0, 7, 7]) (w := ![0, 7, -7]) (by decide) (by decide) (by decide) σ ε hv
    · exact exists_pair_of_signedPerm (N := 98) (by omega)
        (u := ![1, 4, 9]) (w := ![5, -8, 3]) (by decide) (by decide) (by decide) σ ε hv
    · exact exists_pair_of_signedPerm (N := 98) (by omega)
        (u := ![3, 5, 8]) (w := ![9, 1, -4]) (by decide) (by decide) (by decide) σ ε hv
  · have hne : (orthogonalIntSet 3 98 1).Nonempty :=
      ⟨{![0, 7, 7]}, singleton_mem_orthogonalIntSet_three (by decide)⟩
    rw [mem_extendableNormSet_three_one_three_iff hne]
    rintro ⟨_, m, hm⟩
    have hmle : m ≤ 9 := by nlinarith
    interval_cases m <;> omega

end StrictnessWitnesses

/-! ### Source-erratum disproofs for  (`main.tex` lines 519–522) -/

section CaseThreeSquaresErratum

private lemma int_sq_mod_eight (x : ℤ) :
    (x * x) % 8 = 0 ∨ (x * x) % 8 = 1 ∨ (x * x) % 8 = 4 := by
  have hmul : (x * x) % 8 = ((x % 8) * (x % 8)) % 8 := Int.mul_emod x x 8
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by omega)
  have h8 : x % 8 < 8 := Int.emod_lt_of_pos x (by omega)
  rw [hmul]
  interval_cases (x % 8) <;> norm_num

/-- Erratum witness: `orthogonalIntSet 3 7 1` is empty because no sum of
three integer squares is congruent to `7` modulo `8`. -/
theorem erratum_orthogonalIntSet_three_seven_one_eq_empty :
    orthogonalIntSet 3 7 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro S hS
  have hSdot := mem_orthogonalIntSet_iff_dotProduct.mp hS
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSdot.1
  have hv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 7 := by
    simpa [dotProduct, Fin.sum_univ_three] using hSdot.2.1 v (Finset.mem_singleton_self v)
  have h0 := int_sq_mod_eight (v 0)
  have h1 := int_sq_mod_eight (v 1)
  have h2 := int_sq_mod_eight (v 2)
  have hmod : (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) % 8 = 7 := by rw [hv]; decide
  omega

/-- Erratum witness: `7 ∈ extendableNormSet 3 1 3` vacuously, even though
`7` is not a square. -/
theorem erratum_seven_mem_extendableNormSet_three_one_three :
    7 ∈ extendableNormSet 3 1 3 ∧ ¬ IsSquare 7 := by
  refine ⟨?_, ?_⟩
  · rw [extendableNormSet_three_one_three]
    exact ⟨by omega, Or.inr erratum_orthogonalIntSet_three_seven_one_eq_empty⟩
  · rintro ⟨m, hm⟩
    have hmle : m ≤ 2 := by nlinarith
    interval_cases m <;> omega

/-- Erratum disproof:
`extendableNormSet 3 1 3 ≠ {N : ℕ | 0 < N ∧ IsSquare N}`. -/
theorem erratum_extendableNormSet_three_one_three_ne_squares :
    extendableNormSet 3 1 3 ≠ {N : ℕ | 0 < N ∧ IsSquare N} := by
  intro h
  have h7 := erratum_seven_mem_extendableNormSet_three_one_three
  have hmem : (7 : ℕ) ∈ {N : ℕ | 0 < N ∧ IsSquare N} := h ▸ h7.1
  exact h7.2 hmem.2

/-- Erratum disproof: `extendableNormSet 3 1 3 ≠ extendableNormSet 3 2 3`,
witnessed by `3`. -/
theorem erratum_extendableNormSet_three_one_three_ne_two_three :
    extendableNormSet 3 1 3 ≠ extendableNormSet 3 2 3 := by
  intro h
  have h3 := erratum_three_mem_extendableNormSet_three_two_three
  have hmem : (3 : ℕ) ∈ extendableNormSet 3 1 3 := h ▸ h3.1
  have hsq : IsSquare 3 := ((mem_extendableNormSet_three_one_three_iff h3.2.2).mp hmem).2
  exact h3.2.1 hsq

/-- Compiling Lean disproof of the unguarded equality chain in
(`main.tex` line 521): `extendableNormSet 3 1 3 = extendableNormSet 3 2 3 ∧
extendableNormSet 3 2 3 = {N : ℕ | 0 < N ∧ IsSquare N}` is false. -/
theorem erratum_case3sq_disproof :
    ¬ (extendableNormSet 3 1 3 = extendableNormSet 3 2 3 ∧
        extendableNormSet 3 2 3 = {N : ℕ | 0 < N ∧ IsSquare N}) := by
  rintro ⟨h1, _⟩
  exact erratum_extendableNormSet_three_one_three_ne_two_three h1

end CaseThreeSquaresErratum

end Papers.arxiv_2203_10635

end
