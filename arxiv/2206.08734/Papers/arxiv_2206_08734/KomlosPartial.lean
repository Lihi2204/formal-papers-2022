module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Antoine Maillard, Nikita
   Zhivotovskiy, "A remark on Kashin's discrepancy argument and partial coloring in the Komlós
   conjecture", arXiv:2206.08734, https://arxiv.org/abs/2206.08734. Original paper copyright (c)
   2022 Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy (retained under CC BY 4.0),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.KomlosConjecture
public import Papers.arxiv_2206_08734.KashinPartial

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Komlós Partial Coloring and Iterated Coloring Bounds

This module formalizes the Komlós partial coloring result, the
iterated partial-coloring remark on $O(\log\log n)$ discrepancy partial colorings and $O(\log n)$
discrepancy full colorings, and the relationship to `Discrepancy.KomlosConjecture` from Afonso S.
Bandeira, Antoine Maillard, and Nikita Zhivotovskiy, *A remark on Kashin's discrepancy argument and
partial coloring in the Komlós conjecture* (`arXiv:2206.08734`).

Given $u_1, \dots, u_n \in \mathbb{R}^m$ with $\|u_i\|_2 \le 1$, transposing to coordinate vectors
$a_j = (u_1^{(j)}, \dots, u_n^{(j)}) \in \mathbb{R}^n$ and rescaling by $\sqrt{m / n}$ reduces
Komlós partial coloring directly to Kashin's partial coloring theorem with explicit bound
`Papers.arxiv_2206_08734.kashinConst` $= 199 / 10$. Iterating the partial coloring on the
remaining uncolored coordinates decreases the number of zeros geometrically by a factor of $5/6$ per
step at an additive discrepancy cost of `Papers.arxiv_2206_08734.kashinConst` per step,
yielding partial colorings with at most $n / \log n$ zeros and discrepancy $O(\log\log n)$, and full
$\pm 1$ colorings with discrepancy $O(\log n)$.

## Main declarations

- `Papers.arxiv_2206_08734.komlos_partial_coloring_explicit`,
  `Papers.arxiv_2206_08734.komlos_partial_coloring`: Komlós partial coloring with explicit
  constant $199 / 10$ and existential constant $K > 0$.
- `Papers.arxiv_2206_08734.komlos_partial_coloring_iterated`: $s$-step iterated Komlós partial
  coloring leaving at most $n (5/6)^s$ zeros with discrepancy at most $c_{\mathrm{Kashin}} s$.
- `Papers.arxiv_2206_08734.komlosLogLogConst`, `Papers.arxiv_2206_08734.komlosLogLogConst_def`,
  `Papers.arxiv_2206_08734.komlosLogLogConst_pos`,
  `Papers.arxiv_2206_08734.komlos_partial_coloring_log_log`: $O(\log\log n)$ discrepancy partial
  coloring leaving at most $n / \log n$ zeros for $n \ge 3$.
- `Papers.arxiv_2206_08734.komlosLogConst`, `Papers.arxiv_2206_08734.komlosLogConst_def`,
  `Papers.arxiv_2206_08734.komlosLogConst_pos`,
  `Papers.arxiv_2206_08734.komlos_full_coloring_log`,
  `Papers.arxiv_2206_08734.exists_komlos_full_coloring_log`,
  `Papers.arxiv_2206_08734.komlos_hasDiscrepancyAtMost_log`: $O(\log n)$ discrepancy full
  sign-vector coloring for $n \ge 2$ in explicit, existential, and
  `Discrepancy.HasDiscrepancyAtMost` forms.
- `Papers.arxiv_2206_08734.komlosConjecture_iff_full_coloring`,
  `Papers.arxiv_2206_08734.komlosConjecture_strengthens_full_log_bound`: equivalence of
  `Discrepancy.KomlosConjecture` with the full-coloring formulation and conditional strengthening of
  the unconditional $O(\log n)$ full-coloring bound to a uniform constant $K \ge 1$.
- `Papers.arxiv_2206_08734.komlos_partial_coloring_witness_fin6`: concrete non-degenerate
  $6 \times 6$ unit-norm witness verifying the hypotheses and conclusions of both Komlós partial
  coloring and $O(\log n)$ full coloring.

## Source correspondence

Corresponds to `main.tex` (lines 126–146):
- `\label{cor:partialkomlos}` (lines 126–140):
  `Papers.arxiv_2206_08734.komlos_partial_coloring_explicit`,
  `Papers.arxiv_2206_08734.komlos_partial_coloring`.
- Connection to the Komlós conjecture (line 141):
  `Papers.arxiv_2206_08734.komlosConjecture_iff_full_coloring`,
  `Papers.arxiv_2206_08734.komlosConjecture_strengthens_full_log_bound`.
- Iterated partial-coloring bounds (lines 144–146):
  `Papers.arxiv_2206_08734.komlos_partial_coloring_iterated`,
  `Papers.arxiv_2206_08734.komlos_partial_coloring_log_log`,
  `Papers.arxiv_2206_08734.komlos_full_coloring_log`,
  `Papers.arxiv_2206_08734.exists_komlos_full_coloring_log`,
  `Papers.arxiv_2206_08734.komlos_hasDiscrepancyAtMost_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_08734

/-! ### Section 1: Komlós Partial Coloring -/

section KomlosPartialColoring

/-- **Komlós partial coloring** (explicit constant `Papers.arxiv_2206_08734.kashinConst`
$= 199 / 10$): for all $n, m \in \mathbb{N}$ and every Komlós sequence
$u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$ (with $\|u_i\|_2 \le 1$ for all $i$),
there exists a partial sign vector $\varepsilon \in \{-1, 0, 1\}^n$ with
$\sum_i |\varepsilon_i| \ge n / 6$ and
$\|\sum_i \varepsilon_i u_i\|_\infty \le c_{\mathrm{Kashin}}$. -/
theorem komlos_partial_coloring_explicit {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : Discrepancy.IsKomlosSeq u) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
      (n : ℝ) / 6 ≤ ∑ i : Fin n, |ε i| ∧
      ‖∑ i : Fin n, ε i • u i‖ ≤ kashinConst := by
  have hkashin_nonneg : 0 ≤ kashinConst := by rw [kashinConst_eq]; norm_num
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ 1, fun i ↦ i.elim0, by simp, ?_⟩
    simpa using hkashin_nonneg
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_, ?_⟩
      · simp only [abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      · have hzero : ∑ i : Fin n, (1 : ℝ) • u i = (0 : Fin 0 → ℝ) := by
          ext j
          exact j.elim0
        rw [hzero, norm_zero]
        exact hkashin_nonneg
    · let r : ℝ := Real.sqrt ((m : ℝ) / (n : ℝ))
      let a : Fin m → Fin n → ℝ := fun j i ↦ u i j * r
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm_pos hn_pos)
      have hr_sq : r ^ 2 = (m : ℝ) / (n : ℝ) := Real.sq_sqrt (div_nonneg hm_pos.le hn_pos.le)
      have ha : ∑ j : Fin m, ‖WithLp.toLp 2 (a j)‖ ^ 2 ≤ (m : ℝ) := by
        have hterm : ∀ j : Fin m,
            ‖WithLp.toLp 2 (a j)‖ ^ 2 = ((m : ℝ) / (n : ℝ)) * ∑ i : Fin n, (u i j) ^ 2 := by
          intro j
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          dsimp [a]
          rw [mul_pow, hr_sq, mul_comm]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hu_sum : ∑ i : Fin n, ∑ j : Fin m, (u i j) ^ 2 ≤ (n : ℝ) := by
          calc
            ∑ i : Fin n, ∑ j : Fin m, (u i j) ^ 2
              ≤ ∑ _i : Fin n, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ ↦
                  Discrepancy.mem_komlosBall_iff.mp ((Discrepancy.isKomlosSeq_iff.mp hu) i)
            _ = (n : ℝ) := by simp
        calc
          ((m : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin m, (u i j) ^ 2
            ≤ ((m : ℝ) / (n : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hu_sum (div_nonneg hm_pos.le hn_pos.le)
          _ = (m : ℝ) := div_mul_cancel₀ (m : ℝ) hn_pos.ne'
      obtain ⟨ε, hε, hL1, hdisc⟩ := kashin_partial_coloring_explicit hn a ha
      refine ⟨ε, hε, hL1, (pi_norm_le_iff_of_nonneg hkashin_nonneg).mpr fun j ↦ ?_⟩
      have hj : ‖(∑ i : Fin n, ε i • u i) j‖ = |∑ i : Fin n, ε i * u i j| := by
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [hj]
      have hmul : |∑ i : Fin n, ε i * u i j| * r ≤ kashinConst * r := by
        have heq : ∑ i : Fin n, ε i * a j i = (∑ i : Fin n, ε i * u i j) * r := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [a]
          ring
        calc
          |∑ i : Fin n, ε i * u i j| * r
            = |(∑ i : Fin n, ε i * u i j) * r| := by
              rw [abs_mul, abs_of_pos hr_pos]
          _ = |∑ i : Fin n, ε i * a j i| := by rw [heq]
          _ ≤ kashinConst * r := hdisc j
      exact le_of_mul_le_mul_right hmul hr_pos

/-- **Komlós partial coloring** (existential constant): there exists an absolute constant $K > 0$
such that every Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$ admits a
partial sign vector $\varepsilon \in \{-1, 0, 1\}^n$ with $\sum_i |\varepsilon_i| \ge n / 6$ and
$\|\sum_i \varepsilon_i u_i\|_\infty \le K$. -/
theorem komlos_partial_coloring :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
      Discrepancy.IsKomlosSeq u →
      ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
        (n : ℝ) / 6 ≤ ∑ i : Fin n, |ε i| ∧
        ‖∑ i : Fin n, ε i • u i‖ ≤ K :=
  ⟨kashinConst, by rw [kashinConst_eq]; norm_num,
    fun _ _ u hu ↦ komlos_partial_coloring_explicit u hu⟩

end KomlosPartialColoring

/-! ### Section 2: Iterated Partial Coloring and Logarithmic Bounds -/

section IteratedColoring

/-- Iterated Komlós partial coloring: for every number of iterations $s \in \mathbb{N}$ and every
Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$, there exists a partial
sign vector $\varepsilon \in \{-1, 0, 1\}^n$ with at most $n (5 / 6)^s$ zero coordinates and
discrepancy $\|\sum_i \varepsilon_i u_i\|_\infty \le c_{\mathrm{Kashin}} s$. -/
theorem komlos_partial_coloring_iterated (s : ℕ) {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : Discrepancy.IsKomlosSeq u) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
      (∀ [DecidablePred fun i ↦ ε i = 0],
        ((Finset.univ.filter fun i ↦ ε i = 0).card : ℝ) ≤ (n : ℝ) * (5 / 6 : ℝ) ^ s) ∧
      ‖∑ i : Fin n, ε i • u i‖ ≤ kashinConst * (s : ℝ) := by
  classical
  have hkashin_nonneg : 0 ≤ kashinConst := by rw [kashinConst_eq]; norm_num
  induction s with
  | zero =>
    refine ⟨0, Discrepancy.isPartialSignVector_zero (Fin n), fun [DecidablePred _] ↦ ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin n ↦ (0 : Fin n → ℝ) i = 0) = Finset.univ := by
        ext i; simp
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      simp
    · simp
  | succ s ih =>
    obtain ⟨ε, hε, hzero, hnorm⟩ := ih
    let Z : Finset (Fin n) := Finset.univ.filter fun i ↦ ε i = 0
    have hZ_bound : (Z.card : ℝ) ≤ (n : ℝ) * (5 / 6 : ℝ) ^ s := hzero
    by_cases hZ : Z = ∅
    · refine ⟨ε, hε, fun [DecidablePred _] ↦ ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun i ↦ ε i = 0) = Z := by ext i; simp [Z]
        rw [hfilt, hZ, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hs_le : kashinConst * (s : ℝ) ≤ kashinConst * ((s + 1 : ℕ) : ℝ) := by
          gcongr
          exact Nat.cast_le.mpr (Nat.le_succ s)
        exact hnorm.trans hs_le
    · let e : Z ≃ Fin Z.card := Fintype.equivFinOfCardEq (Fintype.card_coe Z)
      let uZ : Fin Z.card → Fin m → ℝ := fun k ↦ u (e.symm k).1
      have huZ : Discrepancy.IsKomlosSeq uZ :=
        Discrepancy.isKomlosSeq_iff.mpr fun k ↦ (Discrepancy.isKomlosSeq_iff.mp hu) (e.symm k).1
      obtain ⟨δ, hδ, hδ_L1, hδ_norm⟩ := komlos_partial_coloring_explicit uZ huZ
      let δ' : Fin n → ℝ := fun i ↦ if hi : i ∈ Z then δ (e ⟨i, hi⟩) else 0
      let ε' : Fin n → ℝ := ε + δ'
      have hδ'_sign : Discrepancy.IsPartialSignVector δ' := by
        intro i
        dsimp [δ']
        split_ifs with hi
        · exact hδ (e ⟨i, hi⟩)
        · exact Or.inr (Or.inl rfl)
      have hdisj : ∀ i : Fin n, ε i = 0 ∨ δ' i = 0 := by
        intro i
        by_cases hi : i ∈ Z
        · exact Or.inl (Finset.mem_filter.mp hi).2
        · exact Or.inr (by simp [δ', hi])
      have hε' : Discrepancy.IsPartialSignVector ε' := hε.add_of_disjoint_support hδ'_sign hdisj
      refine ⟨ε', hε', fun [DecidablePred fun i ↦ ε' i = 0] ↦ ?_, ?_⟩
      · let Z' : Finset (Fin n) := Finset.univ.filter fun i ↦ ε' i = 0
        let Zδ : Finset (Fin Z.card) := Finset.univ.filter fun k ↦ δ k = 0
        let Sδ : Finset (Fin Z.card) := Finset.univ.filter fun k ↦ δ k ≠ 0
        have hmemZ : ∀ {i : Fin n}, i ∈ Z' → i ∈ Z := by
          intro i hi
          by_contra hi_not
          have hεi0 : ε i ≠ 0 := fun h0 ↦ hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          have hδi0 : δ' i = 0 := by simp [δ', hi_not]
          have hε'0 : ε' i = 0 := (Finset.mem_filter.mp hi).2
          dsimp [ε'] at hε'0
          rw [hδi0, add_zero] at hε'0
          exact hεi0 hε'0
        have hZ'_card : Z'.card = Zδ.card := by
          refine Finset.card_bij (fun i hi ↦ e ⟨i, hmemZ hi⟩) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Zδ]
            have hiZ : i ∈ Z := hmemZ hi
            have hεi : ε i = 0 := (Finset.mem_filter.mp hiZ).2
            have hε'0 : ε' i = 0 := (Finset.mem_filter.mp hi).2
            dsimp [ε', δ'] at hε'0
            simpa [hεi, hiZ] using hε'0
          · intro i₁ _ i₂ _ heq
            exact congrArg Subtype.val (e.injective heq)
          · intro k hk
            let i : Fin n := (e.symm k).1
            have hiZ : i ∈ Z := (e.symm k).2
            have hεi : ε i = 0 := (Finset.mem_filter.mp hiZ).2
            have hδk : δ k = 0 := (Finset.mem_filter.mp hk).2
            have hε'i : ε' i = 0 := by
              dsimp [ε', δ']
              simp only [hεi, zero_add, hiZ, ↓reduceDIte]
              have he_symm : (⟨i, hiZ⟩ : Z) = e.symm k := Subtype.ext rfl
              rw [he_symm, e.apply_symm_apply]
              exact hδk
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hε'i⟩, ?_⟩
            have he_eq : ∀ hi' : i ∈ Z, (⟨i, hi'⟩ : Z) = e.symm k := fun _ ↦ Subtype.ext rfl
            rw [he_eq _, e.apply_symm_apply]
        have hpart : Zδ.card + Sδ.card = Z.card := by
          simpa only [Zδ, Sδ, Finset.card_univ, Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun k : Fin Z.card ↦ δ k = 0)
        have hSδ_real : (Sδ.card : ℝ) = ∑ k : Fin Z.card, |δ k| :=
          (hδ.sum_abs_eq_card_filter Finset.univ).symm
        have hZδ_real : (Zδ.card : ℝ) ≤ (5 / 6 : ℝ) * (Z.card : ℝ) := by
          have hpart_r : (Zδ.card : ℝ) + (Sδ.card : ℝ) = (Z.card : ℝ) := by exact_mod_cast hpart
          linarith [hδ_L1, hSδ_real]
        calc
          ((Finset.univ.filter fun i ↦ ε' i = 0).card : ℝ)
            = (Z'.card : ℝ) := rfl
          _ = (Zδ.card : ℝ) := by exact_mod_cast hZ'_card
          _ ≤ (5 / 6 : ℝ) * (Z.card : ℝ) := hZδ_real
          _ ≤ (5 / 6 : ℝ) * ((n : ℝ) * (5 / 6 : ℝ) ^ s) := by gcongr
          _ = (n : ℝ) * (5 / 6 : ℝ) ^ (s + 1) := by rw [pow_succ']; ring
      · have hsum_split :
            ∑ i : Fin n, ε' i • u i =
              (∑ i : Fin n, ε i • u i) + ∑ k : Fin Z.card, δ k • uZ k := by
          have hadd :
              ∑ i : Fin n, ε' i • u i =
                (∑ i : Fin n, ε i • u i) + ∑ i : Fin n, δ' i • u i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [ε']
            rw [add_smul]
          have hδ'_sum : ∑ i : Fin n, δ' i • u i = ∑ k : Fin Z.card, δ k • uZ k := by
            have hsub : ∑ i : Fin n, δ' i • u i = ∑ i ∈ Z, δ' i • u i := by
              rw [← Finset.sum_subset (Finset.subset_univ Z)]
              intro i _ hiZ
              simp [δ', hiZ]
            rw [hsub, ← Finset.sum_coe_sort Z fun i ↦ δ' i • u i]
            have hattach :
                ∑ x : Z, δ' x.1 • u x.1 = ∑ x : Z, δ (e x) • u x.1 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [δ', x.2]
            rw [hattach]
            exact Fintype.sum_equiv e (fun x ↦ δ (e x) • u x.1) (fun k ↦ δ k • uZ k) fun x ↦ by
              simp [uZ]
          rw [hadd, hδ'_sum]
        rw [hsum_split]
        calc
          ‖(∑ i : Fin n, ε i • u i) + ∑ k : Fin Z.card, δ k • uZ k‖
            ≤ ‖∑ i : Fin n, ε i • u i‖ + ‖∑ k : Fin Z.card, δ k • uZ k‖ := norm_add_le _ _
          _ ≤ kashinConst * (s : ℝ) + kashinConst := add_le_add hnorm hδ_norm
          _ = kashinConst * ((s + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma five_sixths_pow_floor_add_one_lt_exp_neg (b : ℝ) :
    (5 / 6 : ℝ) ^ (Nat.floor (b / Real.log (6 / 5)) + 1) < Real.exp (-b) := by
  let s : ℕ := Nat.floor (b / Real.log (6 / 5)) + 1
  have hlog65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hs_gt : b / Real.log (6 / 5) < (s : ℝ) := by
    simpa [s] using Nat.lt_floor_add_one (b / Real.log (6 / 5))
  have hmul : b < (s : ℝ) * Real.log (6 / 5) := (div_lt_iff₀ hlog65_pos).mp hs_gt
  have hlog56 : Real.log (5 / 6) = -Real.log (6 / 5) := by
    rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hexp_arg : (s : ℝ) * Real.log (5 / 6) < -b := by
    rw [hlog56]
    linarith
  have hexp_lt : Real.exp ((s : ℝ) * Real.log (5 / 6)) < Real.exp (-b) :=
    Real.exp_lt_exp.mpr hexp_arg
  have hpow_eq : Real.exp ((s : ℝ) * Real.log (5 / 6)) = (5 / 6 : ℝ) ^ s := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rwa [hpow_eq] at hexp_lt

/-- Explicit constant $c_{\mathrm{loglog}} = c_{\mathrm{Kashin}}
\bigl(1 / \log(6 / 5) + 1 / \log(\log 3)\bigr)$ for the $O(\log\log n)$ partial coloring bound. -/
noncomputable def komlosLogLogConst : ℝ :=
  kashinConst * (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3))

/-- Definitional unfolding of `Papers.arxiv_2206_08734.komlosLogLogConst`. -/
theorem komlosLogLogConst_def :
    komlosLogLogConst = kashinConst * (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) :=
  (rfl)

private lemma one_lt_log_three : 1 < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])

/-- Positivity of `Papers.arxiv_2206_08734.komlosLogLogConst`. -/
theorem komlosLogLogConst_pos : 0 < komlosLogLogConst := by
  have hkashin_pos : 0 < kashinConst := by rw [kashinConst_eq]; norm_num
  have hlog65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos one_lt_log_three
  rw [komlosLogLogConst_def]
  positivity

/-- Iterated Komlós partial coloring at logarithmic-logarithmic depth: for $n \ge 3$, $m \in
\mathbb{N}$, and every Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$,
there exists a partial sign vector $\varepsilon \in \{-1, 0, 1\}^n$ with at most $n / \log n$ zero
coordinates and discrepancy $\|\sum_i \varepsilon_i u_i\|_\infty \le c_{\mathrm{loglog}}
\log(\log n)$. -/
theorem komlos_partial_coloring_log_log {n m : ℕ} (hn : 3 ≤ n) (u : Fin n → Fin m → ℝ)
    (hu : Discrepancy.IsKomlosSeq u) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
      (∀ [DecidablePred fun i ↦ ε i = 0],
        ((Finset.univ.filter fun i ↦ ε i = 0).card : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ)) ∧
      ‖∑ i : Fin n, ε i • u i‖ ≤ komlosLogLogConst * Real.log (Real.log (n : ℝ)) := by
  have hkashin_nonneg : 0 ≤ kashinConst := by rw [kashinConst_eq]; norm_num
  have hn_ge_three : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge_three
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (lt_trans zero_lt_one one_lt_log_three) hlog_ge
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos one_lt_log_three
  have hloglog_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlog3_pos hlog_ge
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := hloglog3_pos.le.trans hloglog_ge
  have hlog65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  let s : ℕ := Nat.floor (Real.log (Real.log (n : ℝ)) / Real.log (6 / 5)) + 1
  obtain ⟨ε, hε, hzero, hnorm⟩ := komlos_partial_coloring_iterated s u hu
  refine ⟨ε, hε, fun [DecidablePred fun i ↦ ε i = 0] ↦ ?_, ?_⟩
  · have hpow_lt : (5 / 6 : ℝ) ^ s < (Real.log (n : ℝ))⁻¹ := by
      have hexp := five_sixths_pow_floor_add_one_lt_exp_neg (Real.log (Real.log (n : ℝ)))
      rwa [Real.exp_neg, Real.exp_log hlog_pos] at hexp
    have hzero' : ((Finset.univ.filter fun i ↦ ε i = 0).card : ℝ) ≤ (n : ℝ) * (5 / 6 : ℝ) ^ s :=
      hzero
    calc
      ((Finset.univ.filter fun i ↦ ε i = 0).card : ℝ)
        ≤ (n : ℝ) * (5 / 6 : ℝ) ^ s := hzero'
      _ ≤ (n : ℝ) * (Real.log (n : ℝ))⁻¹ := by gcongr
      _ = (n : ℝ) / Real.log (n : ℝ) := div_eq_mul_inv (n : ℝ) (Real.log (n : ℝ))
  · have hs_le_floor :
        (s : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (6 / 5) + 1 := by
      have hfl : (Nat.floor (Real.log (Real.log (n : ℝ)) / Real.log (6 / 5)) : ℝ) ≤
          Real.log (Real.log (n : ℝ)) / Real.log (6 / 5) :=
        Nat.floor_le (div_nonneg hloglog_nonneg hlog65_pos.le)
      dsimp [s]
      push_cast
      linarith
    have hone_le : 1 ≤ Real.log (Real.log (n : ℝ)) / Real.log (Real.log 3) :=
      (one_le_div hloglog3_pos).mpr hloglog_ge
    have hs_le : (s : ℝ) ≤
        (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ)) := by
      calc
        (s : ℝ)
          ≤ Real.log (Real.log (n : ℝ)) / Real.log (6 / 5) + 1 := hs_le_floor
        _ ≤ Real.log (Real.log (n : ℝ)) / Real.log (6 / 5) +
              Real.log (Real.log (n : ℝ)) / Real.log (Real.log 3) := by linarith
        _ = (1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ)) := by
              ring
    calc
      ‖∑ i : Fin n, ε i • u i‖
        ≤ kashinConst * (s : ℝ) := hnorm
      _ ≤ kashinConst *
            ((1 / Real.log (6 / 5) + 1 / Real.log (Real.log 3)) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hs_le hkashin_nonneg
      _ = komlosLogLogConst * Real.log (Real.log (n : ℝ)) := by
          rw [komlosLogLogConst_def]
          ring

/-- Explicit constant $c_{\log} = c_{\mathrm{Kashin}} \bigl(1 / \log(6 / 5) + 1 / \log 2\bigr)$
for the $O(\log n)$ full-coloring discrepancy bound. -/
noncomputable def komlosLogConst : ℝ :=
  kashinConst * (1 / Real.log (6 / 5) + 1 / Real.log 2)

/-- Definitional unfolding of `Papers.arxiv_2206_08734.komlosLogConst`. -/
theorem komlosLogConst_def :
    komlosLogConst = kashinConst * (1 / Real.log (6 / 5) + 1 / Real.log 2) :=
  (rfl)

/-- Positivity of `Papers.arxiv_2206_08734.komlosLogConst`. -/
theorem komlosLogConst_pos : 0 < komlosLogConst := by
  have hkashin_pos : 0 < kashinConst := by rw [kashinConst_eq]; norm_num
  have hlog65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [komlosLogConst_def]
  positivity

/-- Iterated Komlós full coloring (explicit constant): for $n \ge 2$, $m \in \mathbb{N}$, and every
Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$, iterating
`Nat.floor (Real.log n / Real.log (6 / 5)) + 1` steps yields a full sign vector
$\varepsilon \in \{-1, 1\}^n$ with $\|\sum_i \varepsilon_i u_i\|_\infty \le c_{\log} \log n$. -/
theorem komlos_full_coloring_log {n m : ℕ} (hn : 2 ≤ n) (u : Fin n → Fin m → ℝ)
    (hu : Discrepancy.IsKomlosSeq u) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖∑ i : Fin n, ε i • u i‖ ≤ komlosLogConst * Real.log (n : ℝ) := by
  classical
  have hkashin_nonneg : 0 ≤ kashinConst := by rw [kashinConst_eq]; norm_num
  have hn_ge_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge_two
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := hlog2_pos.le.trans hlog_ge
  have hlog65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  let s : ℕ := Nat.floor (Real.log (n : ℝ) / Real.log (6 / 5)) + 1
  obtain ⟨ε, hε, hzero, hnorm⟩ := komlos_partial_coloring_iterated s u hu
  have hpow_lt : (5 / 6 : ℝ) ^ s < (n : ℝ)⁻¹ := by
    have hexp := five_sixths_pow_floor_add_one_lt_exp_neg (Real.log (n : ℝ))
    rwa [Real.exp_neg, Real.exp_log hn_pos] at hexp
  have hzero_lt_one : ((Finset.univ.filter fun i ↦ ε i = 0).card : ℝ) < 1 := by
    have hzero' : ((Finset.univ.filter fun i ↦ ε i = 0).card : ℝ) ≤ (n : ℝ) * (5 / 6 : ℝ) ^ s :=
      hzero
    calc
      ((Finset.univ.filter fun i ↦ ε i = 0).card : ℝ)
        ≤ (n : ℝ) * (5 / 6 : ℝ) ^ s := hzero'
      _ < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left hpow_lt hn_pos
      _ = 1 := mul_inv_cancel₀ hn_pos.ne'
  have hzero_card : (Finset.univ.filter fun i ↦ ε i = 0).card = 0 := by
    have hlt_nat : (Finset.univ.filter fun i ↦ ε i = 0).card < 1 := by exact_mod_cast hzero_lt_one
    omega
  have hne_zero : ∀ i : Fin n, ε i ≠ 0 := by
    intro i hi
    have hi_mem : i ∈ Finset.univ.filter fun i ↦ ε i = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hpos : 0 < (Finset.univ.filter fun i ↦ ε i = 0).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
    omega
  have hε_full : Discrepancy.IsSignVector ε := by
    rw [Discrepancy.isSignVector_iff]
    intro i
    rcases (Discrepancy.isPartialSignVector_iff.mp hε) i with h1 | h0 | hm1
    · exact Or.inl h1
    · exact absurd h0 (hne_zero i)
    · exact Or.inr hm1
  refine ⟨ε, hε_full, ?_⟩
  have hs_le_floor : (s : ℝ) ≤ Real.log (n : ℝ) / Real.log (6 / 5) + 1 := by
    have hfl : (Nat.floor (Real.log (n : ℝ) / Real.log (6 / 5)) : ℝ) ≤
        Real.log (n : ℝ) / Real.log (6 / 5) :=
      Nat.floor_le (div_nonneg hlog_nonneg hlog65_pos.le)
    dsimp [s]
    push_cast
    linarith
  have hone_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have hs_le : (s : ℝ) ≤ (1 / Real.log (6 / 5) + 1 / Real.log 2) * Real.log (n : ℝ) := by
    calc
      (s : ℝ)
        ≤ Real.log (n : ℝ) / Real.log (6 / 5) + 1 := hs_le_floor
      _ ≤ Real.log (n : ℝ) / Real.log (6 / 5) + Real.log (n : ℝ) / Real.log 2 := by linarith
      _ = (1 / Real.log (6 / 5) + 1 / Real.log 2) * Real.log (n : ℝ) := by ring
  calc
    ‖∑ i : Fin n, ε i • u i‖
      ≤ kashinConst * (s : ℝ) := hnorm
    _ ≤ kashinConst * ((1 / Real.log (6 / 5) + 1 / Real.log 2) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hs_le hkashin_nonneg
    _ = komlosLogConst * Real.log (n : ℝ) := by
        rw [komlosLogConst_def]
        ring

/-- Iterated Komlós full coloring (existential constant): there exists an absolute constant $C > 0$
such that for all $n \ge 2$, $m \in \mathbb{N}$, and every Komlós sequence
$u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$, there exists a full sign vector
$\varepsilon \in \{-1, 1\}^n$ with $\|\sum_i \varepsilon_i u_i\|_\infty \le C \log n$. -/
theorem exists_komlos_full_coloring_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 2 ≤ n → ∀ u : Fin n → Fin m → ℝ,
      Discrepancy.IsKomlosSeq u →
      ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
        ‖∑ i : Fin n, ε i • u i‖ ≤ C * Real.log (n : ℝ) :=
  ⟨komlosLogConst, komlosLogConst_pos, fun _ _ hn u hu ↦ komlos_full_coloring_log hn u hu⟩

/-- Classical discrepancy formulation of the $O(\log n)$ full coloring bound: for every $n \ge 2$
and Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$,
`Discrepancy.HasDiscrepancyAtMost u (komlosLogConst * Real.log n)`. -/
theorem komlos_hasDiscrepancyAtMost_log {n m : ℕ} (hn : 2 ≤ n) (u : Fin n → Fin m → ℝ)
    (hu : Discrepancy.IsKomlosSeq u) :
    Discrepancy.HasDiscrepancyAtMost u (komlosLogConst * Real.log (n : ℝ)) := by
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hn))
  have hbound_nonneg : 0 ≤ komlosLogConst * Real.log (n : ℝ) :=
    mul_nonneg komlosLogConst_pos.le hlog_nonneg
  exact (Discrepancy.hasDiscrepancyAtMost_iff_norm_le hbound_nonneg).mpr
    (komlos_full_coloring_log hn u hu)

end IteratedColoring

/-! ### Section 3: Connection to the Komlós Conjecture and Non-Degenerate Witness -/

section KomlosConjectureAndWitness

/-- Norm-form equivalence for `Discrepancy.KomlosConjecture`: the Komlós conjecture holds if and
only if `Papers.arxiv_2206_08734.komlos_partial_coloring` holds with full sign vectors
$\varepsilon \in \{-1, 1\}^n$ in place of partial sign vectors $\{-1, 0, 1\}^n$. -/
theorem komlosConjecture_iff_full_coloring :
    Discrepancy.KomlosConjecture ↔
      ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
        Discrepancy.IsKomlosSeq u →
        ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
          ‖∑ i : Fin n, ε i • u i‖ ≤ K := by
  rw [Discrepancy.komlosConjecture_iff]
  refine exists_congr fun K ↦ and_congr_right fun hK ↦ ?_
  refine forall₃_congr fun n m u ↦ imp_congr_right fun _ ↦ ?_
  exact Discrepancy.hasDiscrepancyAtMost_iff_norm_le hK.le

/-- Conditional strengthening of the unconditional $O(\log n)$ full-coloring bound: assuming
`Discrepancy.KomlosConjecture`, there is a uniform constant $K \ge 1$ giving
`Discrepancy.HasDiscrepancyAtMost u K` for all $n, m \in \mathbb{N}$ and Komlós sequences $u$,
which strictly improves `komlosLogConst * Real.log n` for all sufficiently large $n$. -/
theorem komlosConjecture_strengthens_full_log_bound (hK : Discrepancy.KomlosConjecture) :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
        Discrepancy.IsKomlosSeq u → Discrepancy.HasDiscrepancyAtMost u K) ∧
      (∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → K < komlosLogConst * Real.log (n : ℝ)) := by
  obtain ⟨K, hK1, hbound⟩ := hK.one_le_bound
  refine ⟨K, hK1, hbound, max 2 (Nat.ceil (Real.exp (K / komlosLogConst)) + 1),
    le_max_left 2 _, fun n hn ↦ ?_⟩
  have hn_gt : Real.exp (K / komlosLogConst) < (n : ℝ) := by
    have h1 : Real.exp (K / komlosLogConst) <
        ((Nat.ceil (Real.exp (K / komlosLogConst)) + 1 : ℕ) : ℝ) := by
      have hle := Nat.le_ceil (Real.exp (K / komlosLogConst))
      push_cast
      linarith
    have h2 : ((Nat.ceil (Real.exp (K / komlosLogConst)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right 2 _).trans hn
    exact h1.trans_le h2
  have hlog_gt : K / komlosLogConst < Real.log (n : ℝ) := by
    have hexp_pos : 0 < Real.exp (K / komlosLogConst) := Real.exp_pos _
    calc
      K / komlosLogConst = Real.log (Real.exp (K / komlosLogConst)) := (Real.log_exp _).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log hexp_pos hn_gt
  exact (div_lt_iff₀' komlosLogConst_pos).mp hlog_gt

/-- Intended-domain non-vacuity witness on `Papers.arxiv_2206_08734.kashinWitnessVecsFin6`:
verifies linear independence, unit $\ell_2$ norm, `Discrepancy.IsKomlosSeq`, Komlós partial
coloring with explicit constant `Papers.arxiv_2206_08734.kashinConst`, and the $O(\log n)$ full
coloring bound at $n = m = 6$. -/
theorem komlos_partial_coloring_witness_fin6 :
    LinearIndependent ℝ kashinWitnessVecsFin6 ∧
      (∀ i : Fin 6, ‖WithLp.toLp 2 (kashinWitnessVecsFin6 i)‖ = 1) ∧
      Discrepancy.IsKomlosSeq kashinWitnessVecsFin6 ∧
      (∃ ε : Fin 6 → ℝ, Discrepancy.IsPartialSignVector ε ∧
        (1 : ℝ) ≤ ∑ i : Fin 6, |ε i| ∧
        ‖∑ i : Fin 6, ε i • kashinWitnessVecsFin6 i‖ ≤ kashinConst) ∧
      (∃ ε : Fin 6 → ℝ, Discrepancy.IsSignVector ε ∧
        ‖∑ i : Fin 6, ε i • kashinWitnessVecsFin6 i‖ ≤ komlosLogConst * Real.log 6) := by
  obtain ⟨hli, hnorm, -, -⟩ := kashin_partial_coloring_witness_fin6
  have hu : Discrepancy.IsKomlosSeq kashinWitnessVecsFin6 :=
    Discrepancy.isKomlosSeq_iff_norm_toLp_le_one.mpr fun i ↦ (hnorm i).le
  obtain ⟨εp, hεp, hL1, hdiscp⟩ := komlos_partial_coloring_explicit kashinWitnessVecsFin6 hu
  obtain ⟨εf, hεf, hdiscf⟩ :=
    komlos_full_coloring_log (n := 6) (by norm_num) kashinWitnessVecsFin6 hu
  refine ⟨hli, hnorm, hu, ⟨εp, hεp, by norm_num at hL1; exact hL1, hdiscp⟩,
    ⟨εf, hεf, by simpa using hdiscf⟩⟩

end KomlosConjectureAndWitness

end Papers.arxiv_2206_08734
