module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Shrivastava, "Littlewood-Richardson
   coefficients as a signed sum of Kostka numbers", arXiv:2211.10669,
   https://arxiv.org/abs/2211.10669. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10669.Defs
public import Papers.arxiv_2211_10669.KostantFormula
public import Papers.arxiv_2211_10669.KostkaDominance
public import Papers.arxiv_2211_10669.MainTheorem
public import Mathlib.Data.Nat.Log

/-!
# Steinberg's Formula and Section 4 Algorithm Analysis (`arXiv:2211.10669`, §§3–4)

This module completes the formalization of Sagar Shrivastava, *"Littlewood-Richardson coefficients
as a signed sum of Kostka numbers"* (`arXiv:2211.10669`):

1. **Theorem 2 — Steinberg's formula (`main.tex:116–119, 285–309`)**:
   Combining Corollary 1 (`corollary1_lrCoeff_eq_sum_coeff_schurPoly`), Weyl-group invariance of
   Schur polynomial weight multiplicities (`mvToGLChar_diagramSchurPoly_coeff_perm_invariant`), and
   the `GL_{n + 1}` Kostant weight-multiplicity formula
   (`mvToGLChar_diagramSchurPoly_coeff_eq_kostant`), we prove Steinberg's formula
   $$c_{\lambda \mu}^\nu = \sum_{\sigma, \tau \in S_{n+1}} (-1)^{\sigma \tau}
     \mathfrak{P}(\sigma(\lambda + \rho) + \tau(\mu + \rho) - (\nu + 2\rho)).$$

2. **Section 4 Algorithm (`main.tex:314–351`), Counterexamples, and Repairs**:
   - **Step 3 single-match discrepancy (`main.tex:321–331`)**: we prove
     `step3_singleMatch_counterexample` for $N = 3$, $\lambda = (1, 1, 0)$, $\mu = (3, 2, 0)$,
     $\nu = (3, 2, 2)$, where $c_{\lambda \mu}^\nu = 0$, yet $\psi = (3, 2, 0) \trianglelefteq \mu$
     arises from two distinct permutations $(0\,1)$ and $(1\,2)$ (both of sign $-1$), so any
     algorithm adding $(-1)^\eta K_{\mu \psi}$ at most once per $\psi \trianglelefteq \mu$ outputs
     $1 \neq 0$.
   - **Step 3(c) greedy dead-end discrepancy (`main.tex:325–327`)**: we prove
     `step3_greedy_dead_end_counterexample` for $N = 3$, $\lambda = (3, 1, 0)$,
     $\psi = (4, 1, 0)$, $\nu = (4, 4, 1)$, where a valid matching permutation $(0\,1)$ exists,
     yet selecting the valid Step 3(c) match $(j = 1, k = 0)$ leaves no matches in Step 3(d).
   - **Step 2 bit-size complexity discrepancy (`main.tex:335, 348–351`)**: we prove
     `step2_bitSize_complexity_counterexample`: for $N = 2$ and $\mu_m = (2^{m+1}, 0)$, there are
     $2^m + 1$ dominated partitions $\psi \trianglelefteq \mu_m$, exceeding any polynomial in the
     binary bit-length $\mathrm{size}(\mu_m) = O(m)$.
   - **Sharp repairs**:
     - `repaired_algorithm_by_dominated_partitions`: grouping by $\psi \trianglelefteq \mu$ and
       summing $(-1)^\eta$ over **all** matching permutations $\eta \in S_N$ recovers
       $c_{\lambda \mu}^\nu$ exactly.
     - `card_dominated_partitions_le_unary_bound`: the exact Step 2 upper bound from
       $\psi_i \le |\mu| / (i + 1)$ is $\prod_{i=0}^{N-1} (\lfloor |\mu| / (i + 1) \rfloor + 1)
       \le (|\mu| + 1)^N$ (polynomial in unary size $|\mu|$ for fixed $N$).
     - `lrCoeffOracleEval`, `lrCoeffOracleEval_eq_littlewoodRichardsonCoeff`, and
       `lrCoeffOracleEval_queryCount_le`: a direct Kostka-oracle evaluator based on Corollary 1
       that computes $c_{\lambda \mu}^\nu$ exactly using at most $N!$ oracle queries ($O(1)$
       queries for fixed $N$).

## Main declarations

- `Papers.arxiv_2211_10669.steinberg_formula`
- `Papers.arxiv_2211_10669.matchesShiftedDiff`
- `Papers.arxiv_2211_10669.singleMatchAlgorithmSum`
- `Papers.arxiv_2211_10669.step3_singleMatch_counterexample`
- `Papers.arxiv_2211_10669.step3_greedy_dead_end_counterexample`
- `Papers.arxiv_2211_10669.step2_bitSize_complexity_counterexample`
- `Papers.arxiv_2211_10669.repaired_algorithm_by_dominated_partitions`
- `Papers.arxiv_2211_10669.card_dominated_partitions_le_unary_bound`
- `Papers.arxiv_2211_10669.lrCoeffOracleEval`
- `Papers.arxiv_2211_10669.lrCoeffOracleEval_eq_littlewoodRichardsonCoeff`
- `Papers.arxiv_2211_10669.lrCoeffOracleEval_queryCount_le`
-/

public section

namespace Papers.arxiv_2211_10669

open Finset MvPolynomial TauCeti TauCeti.GeneralLinear YoungDiagram
open scoped Papers.arxiv_2211_10669

/-! ### Part 1: Theorem 2 — Steinberg's Formula (`main.tex:116–119, 285–309`) -/

private theorem schurPoly_fin_eq_diagramSchurPoly (N : ℕ) {m : ℕ} (mu : m.Partition) :
    schurPoly (Fin N) ℤ mu = diagramSchurPoly N ℤ (ofPartition mu) := by
  rw [schurPoly_eq_rename]
  exact rename_diagramSchurPoly (ofPartition mu) (Fintype.equivFin (Fin N)).symm

private theorem shiftedDiff_eq_glWeight_apply (n : ℕ) (lam nu : YoungDiagram)
    (η : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (permEquivGLWeylGroup n η⁻¹ •
        (diagramWeight n nu + diagonalStaircase.{0} n) -
      (diagramWeight n lam + diagonalStaircase.{0} n)) (ULift.up j) =
      shiftedDiff (n + 1) lam nu η j := by
  rw [Finsupp.sub_apply, permEquivGLWeylGroup_smul_apply]
  have hinv : (η⁻¹).symm j = η j := rfl
  rw [hinv, diagramWeight_add_diagonalStaircase_apply,
    diagramWeight_add_diagonalStaircase_apply, shiftedDiff_apply]

private theorem perm_smul_shiftedDiff_glWeight (n : ℕ) (lam nu : YoungDiagram)
    (η : Equiv.Perm (Fin (n + 1))) :
    permEquivGLWeylGroup n η •
        (permEquivGLWeylGroup n η⁻¹ •
            (diagramWeight n nu + diagonalStaircase.{0} n) -
          (diagramWeight n lam + diagonalStaircase.{0} n)) =
      (diagramWeight n nu + diagonalStaircase.{0} n) -
        permEquivGLWeylGroup n η • (diagramWeight n lam + diagonalStaircase.{0} n) := by
  ext ⟨j⟩
  simp only [Finsupp.sub_apply, permEquivGLWeylGroup_smul_apply]
  have hinv : (η⁻¹).symm (η.symm j) = j := Equiv.apply_symm_apply η j
  rw [hinv]

/-- **Theorem 2 — Steinberg's formula (`main.tex:116–119, 285–309`)**:
for partitions `lam`, `mu`, `nu` with `|lam| + |mu| = |nu|` and at most `n + 1` parts,
$$c_{\lambda \mu}^\nu = \sum_{\sigma, \tau \in S_{n+1}} (-1)^{\sigma \tau}
  \mathfrak{P}(\sigma(\lambda + \rho) + \tau(\mu + \rho) - (\nu + 2\rho)),$$
proved directly from Corollary 1 (`corollary1_lrCoeff_eq_sum_coeff_schurPoly`), Weyl-group
invariance of Schur weight multiplicities, and the `GL_{n + 1}` Kostant multiplicity formula
following `main.tex:292–309`. -/
theorem steinberg_formula (n : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ n + 1)
    (hmu : (ofPartition mu).colLen 0 ≤ n + 1)
    (hnu : (ofPartition nu).colLen 0 ≤ n + 1) :
    (littlewoodRichardsonCoeff lam mu nu : ℤ) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), ∑ τ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign (σ * τ) : ℤ) *
          (glKostantPartition n
            (permEquivGLWeylGroup n σ •
                (diagramWeight n (ofPartition lam) + diagonalStaircase.{0} n) +
              permEquivGLWeylGroup n τ •
                (diagramWeight n (ofPartition mu) + diagonalStaircase.{0} n) -
              (diagramWeight n (ofPartition nu) +
                (2 : ℤ) • diagonalStaircase.{0} n)) : ℤ) := by
  rw [corollary1_lrCoeff_eq_sum_coeff_schurPoly (n + 1) lam mu nu hlam hmu hnu]
  have hstep1 :
      (∑ η : Equiv.Perm (Fin (n + 1)),
          if _ : shiftedDiffNonneg (n + 1) (ofPartition lam) (ofPartition nu) η then
            (Equiv.Perm.sign η : ℤ) *
              (schurPoly (Fin (n + 1)) ℤ mu).coeff
                (Finsupp.equivFunOnFinite.symm fun j =>
                  (shiftedDiff (n + 1) (ofPartition lam) (ofPartition nu) η j).toNat)
          else 0) =
        ∑ η : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign η : ℤ) *
            (mvToGLChar n (diagramSchurPoly (n + 1) ℤ (ofPartition mu))).coeff
              (permEquivGLWeylGroup n η⁻¹ •
                  (diagramWeight n (ofPartition nu) + diagonalStaircase.{0} n) -
                (diagramWeight n (ofPartition lam) + diagonalStaircase.{0} n)) := by
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs with hη
    · congr 1
      have hη' := (shiftedDiffNonneg_iff (n + 1) (ofPartition lam) (ofPartition nu) η).mp hη
      have hEq :
          permEquivGLWeylGroup n η⁻¹ •
              (diagramWeight n (ofPartition nu) + diagonalStaircase.{0} n) -
            (diagramWeight n (ofPartition lam) + diagonalStaircase.{0} n) =
          natWeightToGLWeight n
            (Finsupp.equivFunOnFinite.symm fun j =>
              (shiftedDiff (n + 1) (ofPartition lam) (ofPartition nu) η j).toNat) := by
        ext ⟨j⟩
        rw [shiftedDiff_eq_glWeight_apply, natWeightToGLWeight_apply]
        change shiftedDiff (n + 1) (ofPartition lam) (ofPartition nu) η j =
          ((shiftedDiff (n + 1) (ofPartition lam) (ofPartition nu) η j).toNat : ℤ)
        exact (Int.toNat_of_nonneg (hη' j)).symm
      rw [hEq, mvToGLChar_coeff_natWeight, schurPoly_fin_eq_diagramSchurPoly]
    · have hneg : ∃ j : Fin (n + 1),
          (permEquivGLWeylGroup n η⁻¹ •
              (diagramWeight n (ofPartition nu) + diagonalStaircase.{0} n) -
            (diagramWeight n (ofPartition lam) + diagonalStaircase.{0} n)) (ULift.up j) < 0 := by
        by_contra hall
        apply hη
        rw [shiftedDiffNonneg_iff]
        intro j
        rw [← shiftedDiff_eq_glWeight_apply]
        by_contra hlt
        exact hall ⟨j, Int.lt_of_not_ge hlt⟩
      rw [mvToGLChar_coeff_eq_zero_of_exists_neg n _ hneg, mul_zero]
  rw [hstep1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mvToGLChar_diagramSchurPoly_coeff_perm_invariant n (ofPartition mu) σ,
    perm_smul_shiftedDiff_glWeight,
    mvToGLChar_diagramSchurPoly_coeff_eq_kostant n (ofPartition mu) hmu,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← mul_assoc]
  have hsign : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) =
      (Equiv.Perm.sign (σ * τ) : ℤ) := by
    rw [map_mul, Units.val_mul]
  rw [hsign]
  congr 1
  congr 1
  congr 1
  ext ⟨j⟩
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul]
  ring

/-! ### Part 2: Section 4 Matching Predicate, Counterexamples, and Sharp Repairs -/

private theorem rowLen_eq_zero_of_colLen_le {μ : YoungDiagram} {i : ℕ} (h : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have hpos : 0 < μ.rowLen i := Nat.pos_of_ne_zero hne
  have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
  have hlt : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

/-- The matching predicate of Section 4 Step 3 (`main.tex:321`): a permutation `η ∈ S_N` matches a
nonnegative tuple `ψ : Fin N → ℕ` if there exists `τ ∈ S_N` such that
`ψ = τ(η(ν + ρ) - (λ + ρ))`. -/
def matchesShiftedDiff (N : ℕ) (lam nu : YoungDiagram) (ψ : Fin N → ℕ)
    (η : Equiv.Perm (Fin N)) : Prop :=
  ∃ τ : Equiv.Perm (Fin N), ∀ j : Fin N, (ψ (τ j) : ℤ) = shiftedDiff N lam nu η j

/-- Unfolding lemma for `matchesShiftedDiff`. -/
theorem matchesShiftedDiff_iff (N : ℕ) (lam nu : YoungDiagram) (ψ : Fin N → ℕ)
    (η : Equiv.Perm (Fin N)) :
    matchesShiftedDiff N lam nu ψ η ↔
      ∃ τ : Equiv.Perm (Fin N), ∀ j : Fin N, (ψ (τ j) : ℤ) = shiftedDiff N lam nu η j :=
  Iff.rfl

/-- Constructive decidability of `matchesShiftedDiff`. -/
scoped instance instDecidableMatchesShiftedDiff (N : ℕ) (lam nu : YoungDiagram)
    (ψ : Fin N → ℕ) (η : Equiv.Perm (Fin N)) :
    Decidable (matchesShiftedDiff N lam nu ψ η) :=
  decidable_of_iff
    (∃ τ : Equiv.Perm (Fin N), ∀ j : Fin N, (ψ (τ j) : ℤ) = shiftedDiff N lam nu η j)
    (matchesShiftedDiff_iff N lam nu ψ η).symm

private theorem antitone_eq_of_perm_comp {N : ℕ} {f g : Fin N → ℕ}
    (hf : Antitone f) (hg : Antitone g) (τ : Equiv.Perm (Fin N)) (h : f ∘ τ = g) : f = g := by
  have hcard : ∀ x : ℕ,
      (Finset.univ.filter fun j : Fin N => f j = x).card =
        (Finset.univ.filter fun j : Fin N => g j = x).card := by
    intro x
    symm
    refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have htj := congrFun h j
      simp only [Function.comp_apply] at htj
      exact htj.trans hj
    · intro j₁ _ j₂ _ heq
      exact τ.injective heq
    · intro k hk
      refine ⟨τ.symm k, ?_, Equiv.apply_symm_apply τ k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have htk := congrFun h (τ.symm k)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at htk
      exact htk.symm.trans hk
  by_contra hne
  have hex : ∃ i : Fin N, f i ≠ g i := by
    by_contra hall
    apply hne
    funext j
    by_contra hj
    exact hall ⟨j, hj⟩
  let S : Finset (Fin N) := Finset.univ.filter fun i => f i ≠ g i
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ := S.min' hSne
  have hi₀_ne : f i₀ ≠ g i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hprev : ∀ j : Fin N, j < i₀ → f j = g j := by
    intro j hj
    by_contra hne'
    have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    exact absurd (Finset.min'_le S j hjmem) (not_le.mpr hj)
  have hcontra : ∀ (u w : Fin N → ℕ), Antitone u → Antitone w →
      (∀ x, (Finset.univ.filter fun j => u j = x).card =
        (Finset.univ.filter fun j => w j = x).card) →
      (∀ j < i₀, u j = w j) → w i₀ < u i₀ → False := by
    intro u w hu hw hfc hp hlt
    have hsub : (Finset.univ.filter fun j : Fin N => w j = u i₀) ⊂
        (Finset.univ.filter fun j : Fin N => u j = u i₀) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
        simp [Finset.mem_filter, ne_of_lt hlt]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases hji : j < i₀
        · rw [hp j hji, hj]
        · have hwle : w j ≤ w i₀ := hw (le_of_not_gt hji)
          omega
    have hcard_lt := Finset.card_lt_card hsub
    have heq := hfc (u i₀)
    omega
  rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
  · exact hcontra g f hg hf (fun x => (hcard x).symm) (fun j hj => (hprev j hj).symm) hlt
  · exact hcontra f g hf hg hcard hprev hgt

/-- Equivalence between `matchesShiftedDiff` and the sorted-difference partition of Corollary 1. -/
theorem matchesShiftedDiff_iff_sortedDiffPartition (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (nu : (a + b).Partition) (ψ : b.Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (hψ : (ofPartition ψ).colLen 0 ≤ N)
    (η : Equiv.Perm (Fin N)) :
    matchesShiftedDiff N (ofPartition lam) (ofPartition nu)
        (fun j : Fin N => (ofPartition ψ).rowLen j) η ↔
      ∃ hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η,
        sortedDiffPartition N lam nu η hlam hnu hη = ψ := by
  constructor
  · rintro ⟨τ, hτ⟩
    have hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η := by
      rw [shiftedDiffNonneg_iff]
      intro j
      rw [← hτ j]
      exact Int.natCast_nonneg _
    refine ⟨hη, ?_⟩
    apply YoungDiagram.ofPartition_injective
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < N
    · let fi : Fin N := ⟨i, hi⟩
      change j < (ofPartition (sortedDiffPartition N lam nu η hlam hnu hη)).rowLen fi ↔
        j < (ofPartition ψ).rowLen fi
      have hfn :
          (fun k : Fin N =>
              (ofPartition (sortedDiffPartition N lam nu η hlam hnu hη)).rowLen k) =
            fun k : Fin N => (ofPartition ψ).rowLen k := by
        let g : Fin N → ℕ := fun k =>
          (shiftedDiff N (ofPartition lam) (ofPartition nu) η k).toNat
        have hcomp : (fun k : Fin N => (ofPartition ψ).rowLen k) ∘ τ = g := by
          funext k
          simp only [Function.comp_apply, g, ← hτ k, Int.toNat_natCast]
        have hfg : (fun k : Fin N =>
            (ofPartition (sortedDiffPartition N lam nu η hlam hnu hη)).rowLen k) =
            g ∘ Tuple.sortDesc g := by
          funext k
          exact rowLen_ofPartition_sortedDiffPartition N lam nu η hlam hnu hη k
        rw [hfg]
        have hperm : (fun k : Fin N => (ofPartition ψ).rowLen k) ∘ (τ * Tuple.sortDesc g) =
            g ∘ Tuple.sortDesc g := by
          funext k
          change (ofPartition ψ).rowLen (τ (Tuple.sortDesc g k)) = g (Tuple.sortDesc g k)
          exact congrFun hcomp (Tuple.sortDesc g k)
        exact (antitone_eq_of_perm_comp
          (fun _ _ hle => (ofPartition ψ).rowLen_anti _ _ hle)
          (Tuple.antitone_sortDesc g)
          (τ * Tuple.sortDesc g) hperm).symm
      rw [congrFun hfn fi]
    · have h1 : (ofPartition (sortedDiffPartition N lam nu η hlam hnu hη)).rowLen i = 0 :=
        rowLen_eq_zero_of_colLen_le <|
          le_trans (colLen_zero_ofPartition_sortedDiffPartition_le N lam nu η hlam hnu hη)
            (le_of_not_gt hi)
      have h2 : (ofPartition ψ).rowLen i = 0 :=
        rowLen_eq_zero_of_colLen_le (le_trans hψ (le_of_not_gt hi))
      rw [h1, h2]
  · rintro ⟨hη, rfl⟩
    let g : Fin N → ℕ := fun k =>
      (shiftedDiff N (ofPartition lam) (ofPartition nu) η k).toNat
    refine ⟨(Tuple.sortDesc g).symm, fun j => ?_⟩
    dsimp only
    rw [rowLen_ofPartition_sortedDiffPartition N lam nu η hlam hnu hη]
    change (g (Tuple.sortDesc g ((Tuple.sortDesc g).symm j)) : ℤ) =
      shiftedDiff N (ofPartition lam) (ofPartition nu) η j
    rw [Equiv.apply_symm_apply]
    exact Int.toNat_of_nonneg ((shiftedDiffNonneg_iff _ _ _ _).mp hη j)

/-- The single-match accumulator of Section 4 (`main.tex:318–332`), parameterized by any choice
function `pick : b.Partition → Equiv.Perm (Fin N)` selecting one matching permutation `η` for each
`ψ ⊴ μ` that has at least one match. -/
noncomputable def singleMatchAlgorithmSum (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (pick : b.Partition → Equiv.Perm (Fin N)) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : b.Partition =>
      mu.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ N),
    if ∃ η : Equiv.Perm (Fin N),
        matchesShiftedDiff N (ofPartition lam) (ofPartition nu)
          (fun j : Fin N => (ofPartition ψ).rowLen j) η then
      (Equiv.Perm.sign (pick ψ) : ℤ) * (kostkaNumber mu ψ : ℤ)
    else 0

/-! #### Counterexample 1A: multiple permutations `η` match the same `ψ ⊴ μ` -/

/-- The partition `(1, 1)` of `2`. -/
def partition11 : (2 : ℕ).Partition :=
  Nat.Partition.ofSums 2 {1, 1} (by decide)

/-- The partition `(3, 2)` of `5`. -/
def partition32 : (5 : ℕ).Partition :=
  Nat.Partition.ofSums 5 {3, 2} (by decide)

/-- The partition `(2, 2, 1)` of `5`. -/
def partition221 : (5 : ℕ).Partition :=
  Nat.Partition.ofSums 5 {2, 2, 1} (by decide)

/-- The partition `(3, 2, 2)` of `7`. -/
def partition322 : (7 : ℕ).Partition :=
  Nat.Partition.ofSums 7 {3, 2, 2} (by decide)

private theorem partition11_parts : partition11.parts = {1, 1} := by
  simp [partition11, Multiset.filter_eq_self]

private theorem partition32_parts : partition32.parts = {3, 2} := by
  simp [partition32, Multiset.filter_eq_self]

private theorem partition221_parts : partition221.parts = {2, 2, 1} := by
  simp [partition221, Multiset.filter_eq_self]

private theorem partition322_parts : partition322.parts = {3, 2, 2} := by
  simp [partition322, Multiset.filter_eq_self]

private theorem sort_parts_partition11 : partition11.parts.sort (· ≥ ·) = [1, 1] := by
  rw [partition11_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_singleton]

private theorem sort_parts_partition32 : partition32.parts.sort (· ≥ ·) = [3, 2] := by
  rw [partition32_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_singleton]

private theorem sort_parts_partition221 : partition221.parts.sort (· ≥ ·) = [2, 2, 1] := by
  rw [partition221_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem sort_parts_partition322 : partition322.parts.sort (· ≥ ·) = [3, 2, 2] := by
  rw [partition322_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem colLen_zero_partition11 : (ofPartition partition11).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partition11_parts]; decide

private theorem colLen_zero_partition32 : (ofPartition partition32).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partition32_parts]; decide

private theorem colLen_zero_partition221 : (ofPartition partition221).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partition221_parts]; decide

private theorem colLen_zero_partition322 : (ofPartition partition322).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partition322_parts]; decide

private theorem betaNumber_partition11 (j : Fin 3) :
    (ofPartition partition11).betaNumber 3 j =
      match j with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 := by
  rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, sort_parts_partition11]
  fin_cases j <;> rfl

private theorem betaNumber_partition322 (j : Fin 3) :
    (ofPartition partition322).betaNumber 3 j =
      match j with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2 := by
  rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, sort_parts_partition322]
  fin_cases j <;> rfl

private theorem rowLen_partition32_fin (j : Fin 3) :
    (ofPartition partition32).rowLen j =
      match j with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_partition32]
  fin_cases j <;> rfl

private theorem rowLen_partition221_fin (j : Fin 3) :
    (ofPartition partition221).rowLen j =
      match j with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_partition221]
  fin_cases j <;> rfl

/-- `c_{(1,1),(3,2)}^{(3,2,2)} = 0` because column `1` of the skew shape `(3,2,2) / (1,1)` has
height `3`, whereas `(3,2)` has only `2` rows. -/
theorem littlewoodRichardsonCoeff_11_32_322 :
    littlewoodRichardsonCoeff partition11 partition32 partition322 = 0 := by
  rw [littlewoodRichardsonCoeff_def]
  have hempty : IsEmpty (LRTableau (ofPartition partition11) (ofPartition partition322)
      (ofPartition partition32)) := by
    refine ⟨fun T => ?_⟩
    have h01 : (0, 1) ∈ ofPartition partition322 ∧ (0, 1) ∉ ofPartition partition11 := by
      simp [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
        sort_parts_partition322, sort_parts_partition11]
    have h11 : (1, 1) ∈ ofPartition partition322 ∧ (1, 1) ∉ ofPartition partition11 := by
      simp [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
        sort_parts_partition322, sort_parts_partition11]
    have h21 : (2, 1) ∈ ofPartition partition322 ∧ (2, 1) ∉ ofPartition partition11 := by
      simp [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
        sort_parts_partition322, sort_parts_partition11]
    have hlt1 : T.1 0 1 < T.1 1 1 := T.1.col_strict (by omega) h01.2 h11.1
    have hlt2 : T.1 1 1 < T.1 2 1 := T.1.col_strict (by omega) h11.2 h21.1
    have hge2 : 2 ≤ T.1 2 1 := by omega
    have hmem21 : (2, 1) ∈ (ofPartition partition322).cells \ (ofPartition partition11).cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
      exact h21
    have hpos : 0 < T.1.content (T.1 2 1) := by
      rw [SkewSemistandardYoungTableau.content_apply]
      exact Finset.card_pos.mpr ⟨(2, 1), Finset.mem_filter.mpr ⟨hmem21, rfl⟩⟩
    have hcont : T.1.content (T.1 2 1) = (ofPartition partition32).rowLen (T.1 2 1) :=
      congrFun T.2.1 (T.1 2 1)
    have hzero : (ofPartition partition32).rowLen (T.1 2 1) = 0 := by
      rw [YoungDiagram.rowLen_ofPartition, sort_parts_partition32]
      match h : T.1 2 1 with
      | 0 | 1 => omega
      | _ + 2 => rfl
    omega
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- **Counterexample 1A (`main.tex:321–331`)**:
for $N = 3$, $\lambda = (1, 1, 0)$, $\mu = (3, 2, 0)$, $\nu = (3, 2, 2)$:
1. $c_{\lambda \mu}^\nu = 0$;
2. the two distinct transpositions $\eta_1 = (1\,2)$ and $\eta_2 = (0\,1)$ (both of sign $-1$)
   both match the same partition $\psi = (3, 2, 0) \trianglelefteq \mu$;
3. consequently, for **every** choice function `pick` selecting a single matching permutation
   per $\psi \trianglelefteq \mu$, the single-match algorithm outputs $1 \neq 0$. -/
theorem step3_singleMatch_counterexample :
    littlewoodRichardsonCoeff partition11 partition32 partition322 = 0 ∧
    Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (0 : Fin 3) 1 ∧
    matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
      (fun j => (ofPartition partition32).rowLen j) (Equiv.swap 1 2) ∧
    matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
      (fun j => (ofPartition partition32).rowLen j) (Equiv.swap 0 1) ∧
    ∀ pick : (5 : ℕ).Partition → Equiv.Perm (Fin 3),
      (∀ ψ : (5 : ℕ).Partition,
        (∃ η : Equiv.Perm (Fin 3),
          matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
            (fun j => (ofPartition ψ).rowLen j) η) →
        matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
          (fun j => (ofPartition ψ).rowLen j) (pick ψ)) →
      singleMatchAlgorithmSum 3 partition11 partition32 partition322 pick = 1 := by
  have hlr : littlewoodRichardsonCoeff partition11 partition32 partition322 = 0 :=
    littlewoodRichardsonCoeff_11_32_322
  have hne_swap : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (0 : Fin 3) 1 := by
    intro h
    have h0 := congrArg (fun e : Equiv.Perm (Fin 3) => e 0) h
    revert h0; decide
  have hm_12 : matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
      (fun j => (ofPartition partition32).rowLen j) (Equiv.swap 1 2) := by
    refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun j => ?_⟩
    dsimp only
    rw [shiftedDiff_apply, betaNumber_partition11, betaNumber_partition322, rowLen_partition32_fin]
    fin_cases j <;> decide
  have hm_01 : matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
      (fun j => (ofPartition partition32).rowLen j) (Equiv.swap 0 1) := by
    refine ⟨Equiv.swap 0 1 * Equiv.swap 0 2, fun j => ?_⟩
    dsimp only
    rw [shiftedDiff_apply, betaNumber_partition11, betaNumber_partition322, rowLen_partition32_fin]
    fin_cases j <;> decide
  have hm_id : matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
      (fun j => (ofPartition partition221).rowLen j) (1 : Equiv.Perm (Fin 3)) := by
    refine ⟨Equiv.swap 1 2, fun j => ?_⟩
    dsimp only
    rw [shiftedDiff_apply, betaNumber_partition11, betaNumber_partition322, rowLen_partition221_fin]
    fin_cases j <;> decide
  have hdom_221 : partition32.Dominates partition221 := by
    rw [Nat.Partition.dominates_iff]
    intro k
    rw [sort_parts_partition32, sort_parts_partition221]
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · simp
  have hne_32_221 : partition32 ≠ partition221 := by
    intro h
    have hparts := congrArg Nat.Partition.parts h
    rw [partition32_parts, partition221_parts] at hparts
    revert hparts; decide
  -- Classify all 6 permutations of `Fin 3` for `(1,1)` and `(3,2,2)`.
  have hperm_class : ∀ η : Equiv.Perm (Fin 3),
      η = 1 ∨ η = Equiv.swap 1 2 ∨ η = Equiv.swap 0 1 ∨
      η = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ η = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      η = Equiv.swap 0 2 := by
    intro η
    decide +revert
  have hnot_dom_32 : ∀ {ψ : (5 : ℕ).Partition},
      4 ≤ (ofPartition ψ).rowLen 0 → ¬ partition32.Dominates ψ := by
    intro ψ h4 hdom
    rw [Nat.Partition.dominates_iff] at hdom
    have h1 := hdom 1
    rw [sort_parts_partition32] at h1
    have hsum1 : ((ψ.parts.sort (· ≥ ·)).take 1).sum = (ofPartition ψ).rowLen 0 := by
      rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
        YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
        ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, Finset.sum_range_one]
    rw [hsum1] at h1
    have h3 : ([3, 2].take 1).sum = 3 := rfl
    rw [h3] at h1
    omega
  have hnot_nonneg_02 : ¬ shiftedDiffNonneg 3 (ofPartition partition11) (ofPartition partition322)
      (Equiv.swap 0 2) := by
    intro h
    have h0 := (shiftedDiffNonneg_iff _ _ _ _).mp h 0
    rw [shiftedDiff_apply, betaNumber_partition11, betaNumber_partition322] at h0
    revert h0; decide
  have hnot_nonneg_cyc2 : ¬ shiftedDiffNonneg 3 (ofPartition partition11) (ofPartition partition322)
      (Equiv.swap 1 2 * Equiv.swap 0 1) := by
    intro h
    have h0 := (shiftedDiffNonneg_iff _ _ _ _).mp h 0
    rw [shiftedDiff_apply, betaNumber_partition11, betaNumber_partition322] at h0
    revert h0; decide
  have hcyc1_ge4 :
      ∀ (hη : shiftedDiffNonneg 3 (ofPartition partition11) (ofPartition partition322)
        (Equiv.swap 0 1 * Equiv.swap 1 2)),
      4 ≤ (ofPartition (sortedDiffPartition 3 (b := 5) partition11 partition322
        (Equiv.swap 0 1 * Equiv.swap 1 2) colLen_zero_partition11 colLen_zero_partition322
        hη)).rowLen 0 := by
    intro hη
    have hrow := rowLen_ofPartition_sortedDiffPartition 3 (b := 5) partition11 partition322
      (Equiv.swap 0 1 * Equiv.swap 1 2) colLen_zero_partition11 colLen_zero_partition322 hη 0
    change 4 ≤ (ofPartition _).rowLen (0 : Fin 3)
    rw [hrow]
    let g : Fin 3 → ℕ := fun i =>
      (shiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
        (Equiv.swap 0 1 * Equiv.swap 1 2) i).toNat
    have h2 : g 2 = 5 := by
      simp only [g, shiftedDiff_apply, betaNumber_partition11, betaNumber_partition322]
      decide
    have hle : g 2 ≤ g (Tuple.sortDesc g 0) := by
      have h := Tuple.antitone_sortDesc g (Fin.zero_le ((Tuple.sortDesc g).symm 2))
      change g (Tuple.sortDesc g ((Tuple.sortDesc g).symm 2)) ≤ g (Tuple.sortDesc g 0) at h
      rwa [Equiv.apply_symm_apply] at h
    change 4 ≤ g (Tuple.sortDesc g 0)
    omega
  -- Compute `K_{(3,2),(2,2,1)} = 2` directly from Corollary 1 and `c_{(1,1),(3,2)}^{(3,2,2)} = 0`!
  have hK221 : kostkaNumber partition32 partition221 = 2 := by
    have hcor := corollary1_lrCoeff_eq_signed_sum_kostka 3 partition11 partition32 partition322
      colLen_zero_partition11 colLen_zero_partition32 colLen_zero_partition322
    rw [hlr, Nat.cast_zero] at hcor
    have h1_eq : ∀ hη, sortedDiffPartition 3 (b := 5) partition11 partition322 1
        colLen_zero_partition11 colLen_zero_partition322 hη = partition221 := fun hη => by
      have ⟨_, h⟩ := (matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
        partition221 colLen_zero_partition11 colLen_zero_partition322
        colLen_zero_partition221 1).mp hm_id
      exact h
    have h12_eq : ∀ hη, sortedDiffPartition 3 (b := 5) partition11 partition322 (Equiv.swap 1 2)
        colLen_zero_partition11 colLen_zero_partition322 hη = partition32 := fun hη => by
      have ⟨_, h⟩ := (matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
        partition32 colLen_zero_partition11 colLen_zero_partition322
        colLen_zero_partition32 (Equiv.swap 1 2)).mp hm_12
      exact h
    have h01_eq : ∀ hη, sortedDiffPartition 3 (b := 5) partition11 partition322 (Equiv.swap 0 1)
        colLen_zero_partition11 colLen_zero_partition322 hη = partition32 := fun hη => by
      have ⟨_, h⟩ := (matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
        partition32 colLen_zero_partition11 colLen_zero_partition322
        colLen_zero_partition32 (Equiv.swap 0 1)).mp hm_01
      exact h
    have hsub : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
          Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
      ext η
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hperm_class η
    rw [hsub] at hcor
    have hnd1 : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 1 2, Equiv.swap 0 1,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 2} : Finset _) := by decide
    have hnd2 : Equiv.swap (1 : Fin 3) 2 ∉ ({Equiv.swap 0 1,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 2} : Finset _) := by decide
    have hnd3 : Equiv.swap (0 : Fin 3) 1 ∉ ({Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} : Finset _) := by decide
    have hnd4 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∉
        ({Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} : Finset _) := by decide
    have hnd5 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ∉
        ({Equiv.swap 0 2} : Finset _) := by decide
    rw [Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_insert hnd3,
      Finset.sum_insert hnd4, Finset.sum_insert hnd5, Finset.sum_singleton] at hcor
    have hnn1 : shiftedDiffNonneg 3 (ofPartition partition11) (ofPartition partition322) 1 :=
      ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322 partition221
        colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition221 1).mp hm_id).1
    have hnn12 : shiftedDiffNonneg 3 (ofPartition partition11) (ofPartition partition322)
        (Equiv.swap 1 2) :=
      ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322 partition32
        colLen_zero_partition11 colLen_zero_partition322
        colLen_zero_partition32 (Equiv.swap 1 2)).mp hm_12).1
    have hnn01 : shiftedDiffNonneg 3 (ofPartition partition11) (ofPartition partition322)
        (Equiv.swap 0 1) :=
      ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322 partition32
        colLen_zero_partition11 colLen_zero_partition322
        colLen_zero_partition32 (Equiv.swap 0 1)).mp hm_01).1
    have hsign12 : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) = -1 := by
      rw [Equiv.Perm.sign_swap ((by decide) : (1 : Fin 3) ≠ 2)]; rfl
    have hsign01 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) = -1 := by
      rw [Equiv.Perm.sign_swap ((by decide) : (0 : Fin 3) ≠ 1)]; rfl
    have hterm_cyc1 :
        (if hη : shiftedDiffNonneg 3 (ofPartition partition11) (ofPartition partition322)
            (Equiv.swap 0 1 * Equiv.swap 1 2) then
          if partition32.Dominates
              (sortedDiffPartition 3 (b := 5) partition11 partition322
                (Equiv.swap 0 1 * Equiv.swap 1 2) colLen_zero_partition11
                colLen_zero_partition322 hη) then
            (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : ℤ) *
              (kostkaNumber partition32
                (sortedDiffPartition 3 (b := 5) partition11 partition322
                  (Equiv.swap 0 1 * Equiv.swap 1 2) colLen_zero_partition11
                  colLen_zero_partition322 hη) : ℤ)
          else 0
        else 0) = 0 := by
      split_ifs with hη hdom
      · exact absurd hdom (hnot_dom_32 (hcyc1_ge4 hη))
      · rfl
      · rfl
    simp only [hnn1, hnn12, hnn01, hnot_nonneg_02, hnot_nonneg_cyc2, ↓reduceDIte, h1_eq, h12_eq,
      h01_eq, hdom_221, Nat.Partition.dominates_refl, ↓reduceIte, Equiv.Perm.sign_one,
      Units.val_one, one_mul, hsign12, hsign01, kostkaNumber_self, hterm_cyc1,
      Nat.cast_one, add_zero] at hcor
    omega
  refine ⟨hlr, hne_swap, hm_12, hm_01, fun pick hpick => ?_⟩
  rw [singleMatchAlgorithmSum]
  have hsupport :
      ∀ ψ ∈ Finset.univ.filter (fun ψ : (5 : ℕ).Partition =>
          partition32.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ 3),
        (∃ η : Equiv.Perm (Fin 3),
          matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
            (fun j => (ofPartition ψ).rowLen j) η) →
        ψ = partition32 ∨ ψ = partition221 := by
    intro ψ hψ ⟨η, hηm⟩
    have hψcol : (ofPartition ψ).colLen 0 ≤ 3 := (Finset.mem_filter.mp hψ).2.2
    have hψdom : partition32.Dominates ψ := (Finset.mem_filter.mp hψ).2.1
    obtain ⟨hη, hsort⟩ := (matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322 ψ
      colLen_zero_partition11 colLen_zero_partition322 hψcol η).mp hηm
    rcases hperm_class η with rfl | rfl | rfl | rfl | rfl | rfl
    · right
      rw [← hsort]
      exact ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322 partition221
        colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition221 1).mp hm_id).2
    · left
      rw [← hsort]
      exact ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322 partition32
        colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition32
        (Equiv.swap 1 2)).mp hm_12).2
    · left
      rw [← hsort]
      exact ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322 partition32
        colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition32
        (Equiv.swap 0 1)).mp hm_01).2
    · exfalso
      rw [← hsort] at hψdom
      exact hnot_dom_32 (hcyc1_ge4 hη) hψdom
    · exact absurd hη hnot_nonneg_cyc2
    · exact absurd hη hnot_nonneg_02
  have hsum_pair :
      (∑ ψ ∈ Finset.univ.filter (fun ψ : (5 : ℕ).Partition =>
            partition32.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ 3),
          if ∃ η : Equiv.Perm (Fin 3),
              matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
                (fun j => (ofPartition ψ).rowLen j) η then
            (Equiv.Perm.sign (pick ψ) : ℤ) * (kostkaNumber partition32 ψ : ℤ)
          else 0) =
        (Equiv.Perm.sign (pick partition32) : ℤ) * (kostkaNumber partition32 partition32 : ℤ) +
        (Equiv.Perm.sign (pick partition221) : ℤ) *
          (kostkaNumber partition32 partition221 : ℤ) := by
    have hsub : ({partition32, partition221} : Finset (5 : ℕ).Partition) ⊆
        Finset.univ.filter (fun ψ : (5 : ℕ).Partition =>
          partition32.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ 3) := by
      intro ψ hψ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hψ with rfl | rfl
      · exact ⟨Nat.Partition.dominates_refl _, colLen_zero_partition32⟩
      · exact ⟨hdom_221, colLen_zero_partition221⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne_32_221]
      have h1 : ∃ η, matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
          (fun j => (ofPartition partition32).rowLen j) η := ⟨Equiv.swap 1 2, hm_12⟩
      have h2 : ∃ η, matchesShiftedDiff 3 (ofPartition partition11) (ofPartition partition322)
          (fun j => (ofPartition partition221).rowLen j) η := ⟨1, hm_id⟩
      simp only [h1, h2, ↓reduceIte]
    · intro ψ hψ hnot
      split_ifs with hex
      · exfalso
        have hmem := hsupport ψ hψ hex
        simp [hmem] at hnot
      · rfl
  rw [hsum_pair]
  -- Determine signs of `pick partition32` and `pick partition221`.
  have hpick32_sign : (Equiv.Perm.sign (pick partition32) : ℤ) = -1 := by
    have hm := hpick partition32 ⟨Equiv.swap 1 2, hm_12⟩
    obtain ⟨hη, hsort⟩ := (matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
      partition32 colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition32
      (pick partition32)).mp hm
    generalize pick partition32 = p at hη hsort ⊢
    rcases hperm_class p with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h221 := ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
        partition221 colLen_zero_partition11 colLen_zero_partition322
        colLen_zero_partition221 1).mp hm_id).2
      exact hne_32_221 (hsort.symm.trans h221)
    · rw [Equiv.Perm.sign_swap ((by decide) : (1 : Fin 3) ≠ 2)]; rfl
    · rw [Equiv.Perm.sign_swap ((by decide) : (0 : Fin 3) ≠ 1)]; rfl
    · exfalso
      exact hnot_dom_32 (hsort ▸ hcyc1_ge4 hη) (Nat.Partition.dominates_refl _)
    · exact absurd hη hnot_nonneg_cyc2
    · exact absurd hη hnot_nonneg_02
  have hpick221_sign : (Equiv.Perm.sign (pick partition221) : ℤ) = 1 := by
    have hm := hpick partition221 ⟨1, hm_id⟩
    obtain ⟨hη, hsort⟩ := (matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
      partition221 colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition221
      (pick partition221)).mp hm
    generalize pick partition221 = p at hη hsort ⊢
    rcases hperm_class p with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Equiv.Perm.sign_one]; rfl
    · exfalso
      have h32 := ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
        partition32 colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition32
        (Equiv.swap 1 2)).mp hm_12).2
      exact hne_32_221 (h32.symm.trans hsort)
    · exfalso
      have h32 := ((matchesShiftedDiff_iff_sortedDiffPartition 3 partition11 partition322
        partition32 colLen_zero_partition11 colLen_zero_partition322 colLen_zero_partition32
        (Equiv.swap 0 1)).mp hm_01).2
      exact hne_32_221 (h32.symm.trans hsort)
    · exfalso
      exact hnot_dom_32 (hsort ▸ hcyc1_ge4 hη) hdom_221
    · exact absurd hη hnot_nonneg_cyc2
    · exact absurd hη hnot_nonneg_02
  rw [hpick32_sign, hpick221_sign, kostkaNumber_self, hK221]
  norm_num

/-! #### Counterexample 1B: greedy Step 3(c) dead-end branch without backtracking -/

/-- The partition `(3, 1)` of `4`. -/
def partition31 : (4 : ℕ).Partition :=
  Nat.Partition.ofSums 4 {3, 1} (by decide)

/-- The partition `(4, 1)` of `5`. -/
def partition41 : (5 : ℕ).Partition :=
  Nat.Partition.ofSums 5 {4, 1} (by decide)

/-- The partition `(4, 4, 1)` of `9`. -/
def partition441 : (9 : ℕ).Partition :=
  Nat.Partition.ofSums 9 {4, 4, 1} (by decide)

private theorem sort_parts_partition31 : partition31.parts.sort (· ≥ ·) = [3, 1] := by
  have hp : partition31.parts = {3, 1} := by simp [partition31, Multiset.filter_eq_self]
  rw [hp, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem sort_parts_partition41 : partition41.parts.sort (· ≥ ·) = [4, 1] := by
  have hp : partition41.parts = {4, 1} := by simp [partition41, Multiset.filter_eq_self]
  rw [hp, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem sort_parts_partition441 : partition441.parts.sort (· ≥ ·) = [4, 4, 1] := by
  have hp : partition441.parts = {4, 4, 1} := by simp [partition441, Multiset.filter_eq_self]
  rw [hp, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

/-- **Counterexample 1B (`main.tex:325–327`)**:
for $N = 3$, $\lambda = (3, 1, 0)$, $\psi = (4, 1, 0)$, $\nu = (4, 4, 1)$:
1. the permutation $\eta = (0\,1)$ validly matches
   $\psi = \tau(\eta(\nu + \rho) - (\lambda + \rho))$;
2. at Step 3(c), `ψ_1 + (λ_0 + 2) = 1 + 5 = 6 = (ν + ρ)_0` is a valid first-step match
   (`j = 1, k = 0`), yet omitting `j = 1` from `ψ` and `k = 0` from `ν + ρ` yields
   `ψ^{(2)} = (4 + 2, 0 + 2) = (6, 2)` and `(ν + ρ)^{(2)} = (5, 1)`, which have **no** matching
   entries. -/
theorem step3_greedy_dead_end_counterexample :
    matchesShiftedDiff 3 (ofPartition partition31) (ofPartition partition441)
      (fun j : Fin 3 => (ofPartition partition41).rowLen j) (Equiv.swap 0 1) ∧
    (ofPartition partition41).rowLen 1 + (ofPartition partition31).betaNumber 3 0 =
      (ofPartition partition441).betaNumber 3 0 ∧
    ∀ j k : Fin 3, j ≠ 1 → k ≠ 0 →
      (ofPartition partition41).rowLen j + (ofPartition partition31).betaNumber 3 1 ≠
        (ofPartition partition441).betaNumber 3 k := by
  have hlam : ∀ j : Fin 3, (ofPartition partition31).betaNumber 3 j =
      match j with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 := by
    intro j
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, sort_parts_partition31]
    fin_cases j <;> rfl
  have hnu : ∀ j : Fin 3, (ofPartition partition441).betaNumber 3 j =
      match j with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 1 := by
    intro j
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, sort_parts_partition441]
    fin_cases j <;> rfl
  have hψ : ∀ j : Fin 3, (ofPartition partition41).rowLen j =
      match j with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 := by
    intro j
    rw [YoungDiagram.rowLen_ofPartition, sort_parts_partition41]
    fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, fun j => ?_⟩
    dsimp only
    rw [shiftedDiff_apply, hlam, hnu, hψ]
    fin_cases j <;> decide
  · change (ofPartition partition41).rowLen (1 : Fin 3) +
        (ofPartition partition31).betaNumber 3 (0 : Fin 3) =
      (ofPartition partition441).betaNumber 3 (0 : Fin 3)
    rw [hψ, hlam, hnu]
    decide
  · intro j k hj hk
    change (ofPartition partition41).rowLen j +
        (ofPartition partition31).betaNumber 3 (1 : Fin 3) ≠
      (ofPartition partition441).betaNumber 3 k
    rw [hψ, hlam, hnu]
    fin_cases j <;> fin_cases k <;> simp_all

/-! #### Counterexample 2: Step 2 bit-size complexity bound (`main.tex:335, 348–351`) -/

/-- For `N = 2` and `μ = (2k, 0)`, there are exactly `k + 1` partitions `ψ ⊴ μ` with at most `2`
parts (namely `(2k - j, j)` for `0 ≤ j ≤ k`). -/
theorem card_dominated_twoRow_indiscrete (k : ℕ) :
    (Finset.univ.filter fun ψ : (2 * k).Partition =>
        (Nat.Partition.indiscrete (2 * k)).Dominates ψ ∧
          (ofPartition ψ).colLen 0 ≤ 2).card = k + 1 := by
  let f : Fin (k + 1) → (2 * k).Partition :=
    fun j => Nat.Partition.twoRow (2 * k) j (by omega)
  have hf_mem : ∀ j : Fin (k + 1), f j ∈ Finset.univ.filter (fun ψ : (2 * k).Partition =>
      (Nat.Partition.indiscrete (2 * k)).Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ 2) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, YoungDiagram.colLen_zero_ofPartition_twoRow_le (2 * k) j (by omega)⟩
    have hind : Nat.Partition.indiscrete (2 * k) = Nat.Partition.twoRow (2 * k) 0 (by omega) := by
      rw [Nat.Partition.twoRow_zero]
    rw [hind, YoungDiagram.dominates_twoRow_iff]
    exact Nat.zero_le _
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    exact Fin.ext (Nat.Partition.twoRow_inj h)
  have hf_surj : ∀ ψ ∈ Finset.univ.filter (fun ψ : (2 * k).Partition =>
      (Nat.Partition.indiscrete (2 * k)).Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ 2),
      ∃ j : Fin (k + 1), f j = ψ := by
    intro ψ hψ
    have hcol : (ofPartition ψ).colLen 0 ≤ 2 := (Finset.mem_filter.mp hψ).2.2
    let r : ℕ := (ofPartition ψ).rowLen 1
    have hsum : (ofPartition ψ).rowLen 0 + (ofPartition ψ).rowLen 1 = 2 * k := by
      have hcard := YoungDiagram.sum_range_rowLen_eq_card_filter_fst (ofPartition ψ) 2
      have hfilter : ((ofPartition ψ).cells.filter fun c => c.1 < 2) = (ofPartition ψ).cells := by
        refine Finset.filter_true_of_mem fun c hc => ?_
        have hlt : c.1 < (ofPartition ψ).colLen 0 := by
          have hc' : c ∈ ofPartition ψ := by simpa using hc
          have hmem : (c.1, 0) ∈ ofPartition ψ :=
            (ofPartition ψ).up_left_mem le_rfl (Nat.zero_le c.2) hc'
          exact YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
      rw [hfilter, Finset.sum_range_succ, Finset.sum_range_one] at hcard
      calc (ofPartition ψ).rowLen 0 + (ofPartition ψ).rowLen 1
          = (ofPartition ψ).cells.card := hcard
        _ = (ofPartition ψ).card := rfl
        _ = 2 * k := YoungDiagram.card_ofPartition ψ
    have hr_le : r ≤ (ofPartition ψ).rowLen 0 := (ofPartition ψ).rowLen_anti 0 1 (by omega)
    have h2r : 2 * r ≤ 2 * k := by omega
    refine ⟨⟨r, by omega⟩, ?_⟩
    apply YoungDiagram.ofPartition_injective
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    match i with
    | 0 =>
      rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]
      have h0 : 2 * k - r = (ofPartition ψ).rowLen 0 := by omega
      rw [h0]
    | 1 =>
      rw [YoungDiagram.rowLen_ofPartition_twoRow_one]
    | i + 2 =>
      rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two]
      have hzero : (ofPartition ψ).rowLen (i + 2) = 0 :=
        rowLen_eq_zero_of_colLen_le (by omega)
      rw [hzero]
  rw [← Finset.card_fin (k + 1)]
  symm
  refine Finset.card_bij (fun j _ => f j) (fun j _ => hf_mem j) (fun _ _ _ _ h => hf_inj h) ?_
  intro ψ hψ
  obtain ⟨j, rfl⟩ := hf_surj ψ hψ
  exact ⟨j, Finset.mem_univ _, rfl⟩

/-- **Counterexample 2 (`main.tex:335, 348–351`)**:
even for $N = 2$, the number of partitions $\psi \trianglelefteq \mu$ is not bounded by any
polynomial in the binary bit-length $\mathbf{size}(\mu)$ (`main.tex:123`): for every `C, d : ℕ`,
there exists `m : ℕ` with $\mu = (2 \cdot 2^m, 0)$ (binary bit-length `Nat.log 2 (2 * 2^m) + 1`)
whose dominated-partition count strictly exceeds `C * (Nat.log 2 (2 * 2^m) + 1) ^ d`. -/
theorem step2_bitSize_complexity_counterexample (C d : ℕ) :
    ∃ m : ℕ,
      C * (Nat.log 2 (2 * 2 ^ m) + 1) ^ d <
        (Finset.univ.filter fun ψ : (2 * 2 ^ m).Partition =>
            (Nat.Partition.indiscrete (2 * 2 ^ m)).Dominates ψ ∧
              (ofPartition ψ).colLen 0 ≤ 2).card := by
  have hlog : ∀ m : ℕ, Nat.log 2 (2 * 2 ^ m) + 1 = m + 2 := by
    intro m
    have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
    rw [hpow, Nat.log_pow (by omega : 1 < 2)]
  -- Choose `m` large enough so that `2^m ≥ C * (m + 2)^d`.
  have hex : ∃ m : ℕ, C * (m + 2) ^ d < 2 ^ m + 1 := by
    have hlim : Filter.Tendsto (fun m : ℕ => ((C * (m + 2) ^ d : ℕ) : ℝ) / (2 : ℝ) ^ m)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ d) / (2 : ℝ) ^ n)
          Filter.atTop (nhds 0) := by
        simpa [Real.rpow_natCast] using
          tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
      have hshift : Filter.Tendsto (fun m : ℕ => (((m + 2 : ℕ) : ℝ) ^ d) / (2 : ℝ) ^ (m + 2))
          Filter.atTop (nhds 0) :=
        h1.comp (Filter.tendsto_add_atTop_nat 2)
      have hmul : Filter.Tendsto
          (fun m : ℕ => (4 * (C : ℝ)) * ((((m + 2 : ℕ) : ℝ) ^ d) / (2 : ℝ) ^ (m + 2)))
          Filter.atTop (nhds ((4 * (C : ℝ)) * 0)) :=
        hshift.const_mul (4 * (C : ℝ))
      rw [mul_zero] at hmul
      refine hmul.congr fun m => ?_
      push_cast
      ring
    have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    obtain ⟨m, hm⟩ := hev
    refine ⟨m, ?_⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlt : ((C * (m + 2) ^ d : ℕ) : ℝ) < (2 : ℝ) ^ m := (div_lt_one hpos).mp hm
    have hnat : C * (m + 2) ^ d < 2 ^ m := by
      exact_mod_cast hlt
    omega
  obtain ⟨m, hm⟩ := hex
  refine ⟨m, ?_⟩
  rw [hlog m, card_dominated_twoRow_indiscrete (2 ^ m)]
  exact hm

/-! #### Sharp Repairs (`main.tex:314–351`) -/

/-- **Repair 1 — Exact multi-match Step 2 + Step 3 formula**:
grouping Corollary 1 by dominated partitions `ψ ⊴ μ` (with at most `N` parts) and summing
`(-1)^η` over **all** matching permutations `η ∈ S_N` reproduces `c_{λ μ}^ν` exactly. -/
theorem repaired_algorithm_by_dominated_partitions (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hmu : (ofPartition mu).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N) :
    (littlewoodRichardsonCoeff lam mu nu : ℤ) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : b.Partition =>
          mu.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ N),
        (∑ η ∈ Finset.univ.filter (fun η : Equiv.Perm (Fin N) =>
            matchesShiftedDiff N (ofPartition lam) (ofPartition nu)
              (fun j : Fin N => (ofPartition ψ).rowLen j) η),
          (Equiv.Perm.sign η : ℤ)) * (kostkaNumber mu ψ : ℤ) := by
  rw [corollary1_lrCoeff_eq_signed_sum_kostka N lam mu nu hlam hmu hnu]
  simp_rw [Finset.sum_mul]
  have hLHS :
      (∑ η : Equiv.Perm (Fin N),
          if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
            if mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη) then
              (Equiv.Perm.sign η : ℤ) *
                (kostkaNumber mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ)
            else 0
          else 0) =
        ∑ η ∈ Finset.univ.filter (fun η : Equiv.Perm (Fin N) =>
            if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
              mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη)
            else False),
          (Equiv.Perm.sign η : ℤ) *
            (if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
              (kostkaNumber mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ)
            else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs <;> simp
  rw [hLHS]
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
      (fun x _ => x.2)
      ?_ ?_ ?_ ?_
  · rintro ⟨ψ, η⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨⟨hdom, hψcol⟩, hmatch⟩ := hx
    obtain ⟨hη, hsort⟩ := (matchesShiftedDiff_iff_sortedDiffPartition N lam nu ψ
      hlam hnu hψcol η).mp hmatch
    simp only [hη, ↓reduceDIte, hsort, hdom]
  · rintro ⟨ψ₁, η₁⟩ hx₁ ⟨ψ₂, η₂⟩ hx₂ heq
    dsimp only at heq
    subst heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨hη₁, hs₁⟩ := (matchesShiftedDiff_iff_sortedDiffPartition N lam nu ψ₁
      hlam hnu hx₁.1.2 η₁).mp hx₁.2
    obtain ⟨hη₂, hs₂⟩ := (matchesShiftedDiff_iff_sortedDiffPartition N lam nu ψ₂
      hlam hnu hx₂.1.2 η₁).mp hx₂.2
    have hψ : ψ₁ = ψ₂ := hs₁.symm.trans hs₂
    subst hψ
    rfl
  · intro η hηmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hηmem
    by_cases hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η
    · simp only [hη, ↓reduceDIte] at hηmem
      let ψ := sortedDiffPartition N lam nu η hlam hnu hη
      have hψcol : (ofPartition ψ).colLen 0 ≤ N :=
        colLen_zero_ofPartition_sortedDiffPartition_le N lam nu η hlam hnu hη
      refine ⟨⟨ψ, η⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hηmem, hψcol⟩,
        (matchesShiftedDiff_iff_sortedDiffPartition N lam nu ψ hlam hnu hψcol η).mpr ⟨hη, rfl⟩⟩
    · simp only [hη, ↓reduceDIte] at hηmem
  · rintro ⟨ψ, η⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hη, hsort⟩ := (matchesShiftedDiff_iff_sortedDiffPartition N lam nu ψ
      hlam hnu hx.1.2 η).mp hx.2
    simp only [hη, ↓reduceDIte, hsort]

/-- Coordinate upper bound from `main.tex:335`: in any partition `ψ` of `b`, the `i`-th row length
(0-indexed) satisfies `(i + 1) * ψ_i ≤ b`, hence `ψ_i ≤ b / (i + 1)`. -/
theorem rowLen_le_div_succ {b : ℕ} (ψ : b.Partition) (i : ℕ) :
    (ofPartition ψ).rowLen i ≤ b / (i + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos i)]
  have h1 : (i + 1) * (ofPartition ψ).rowLen i =
      ∑ _ ∈ Finset.range (i + 1), (ofPartition ψ).rowLen i := by
    simp
  have h2 : ∑ _ ∈ Finset.range (i + 1), (ofPartition ψ).rowLen i ≤
      ∑ j ∈ Finset.range (i + 1), (ofPartition ψ).rowLen j :=
    Finset.sum_le_sum fun j hj =>
      (ofPartition ψ).rowLen_anti j i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have h3 : ∑ j ∈ Finset.range (i + 1), (ofPartition ψ).rowLen j ≤ b := by
    rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
    calc ((ofPartition ψ).cells.filter fun c => c.1 < i + 1).card
        ≤ (ofPartition ψ).cells.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = (ofPartition ψ).card := rfl
      _ = b := YoungDiagram.card_ofPartition ψ
  calc (ofPartition ψ).rowLen i * (i + 1)
      = (i + 1) * (ofPartition ψ).rowLen i := mul_comm _ _
    _ ≤ b := by omega

/-- **Repair 2 — Exact Step 2 unary-size upper bound (`main.tex:335`)**:
the number of partitions `ψ ⊴ μ` with at most `N` parts is bounded by
`∏ i : Fin N, (b / (i + 1) + 1) ≤ (b + 1) ^ N`, which is polynomial in the unary size `b = |μ|`
for fixed `N` (and pseudo-polynomial in binary bit-length). -/
theorem card_dominated_partitions_le_unary_bound (N : ℕ) {b : ℕ} (mu : b.Partition) :
    (Finset.univ.filter fun ψ : b.Partition =>
        mu.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ N).card ≤
      ∏ i : Fin N, (b / ((i : ℕ) + 1) + 1) ∧
    ∏ i : Fin N, (b / ((i : ℕ) + 1) + 1) ≤ (b + 1) ^ N := by
  constructor
  · let T := ∀ i : Fin N, Fin (b / ((i : ℕ) + 1) + 1)
    let embed : {ψ : b.Partition // mu.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ N} → T :=
      fun ψ i => ⟨(ofPartition ψ.1).rowLen i, Nat.lt_succ_of_le (rowLen_le_div_succ ψ.1 i)⟩
    have hinj : Function.Injective embed := by
      intro ψ₁ ψ₂ h
      apply Subtype.ext
      apply YoungDiagram.ofPartition_injective
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      by_cases hi : i < N
      · have hrow : (ofPartition ψ₁.1).rowLen i = (ofPartition ψ₂.1).rowLen i :=
          congrArg (fun f : T => (f ⟨i, hi⟩ : ℕ)) h
        rw [hrow]
      · have h1 : (ofPartition ψ₁.1).rowLen i = 0 :=
          rowLen_eq_zero_of_colLen_le (le_trans ψ₁.2.2 (le_of_not_gt hi))
        have h2 : (ofPartition ψ₂.1).rowLen i = 0 :=
          rowLen_eq_zero_of_colLen_le (le_trans ψ₂.2.2 (le_of_not_gt hi))
        rw [h1, h2]
    have hcard_le : Fintype.card
        {ψ : b.Partition // mu.Dominates ψ ∧ (ofPartition ψ).colLen 0 ≤ N} ≤ Fintype.card T :=
      Fintype.card_le_of_injective embed hinj
    rw [Fintype.card_subtype] at hcard_le
    simpa [T, Fintype.card_pi, Fintype.card_fin] using hcard_le
  · calc ∏ i : Fin N, (b / ((i : ℕ) + 1) + 1)
        ≤ ∏ _i : Fin N, (b + 1) :=
          Finset.prod_le_prod fun i _ =>
            Nat.add_le_add_right (Nat.div_le_self b _) 1
      _ = (b + 1) ^ N := by simp

/-- **Repair 3 — Direct Kostka-oracle evaluator (`main.tex:316, 350`)**:
given any Kostka-number oracle `K : b.Partition → b.Partition → ℕ`, evaluates `c_{λ μ}^ν` by
iterating over `η : Equiv.Perm (Fin N)` and querying `K mu (sortedDiffPartition ...)` only when
`shiftedDiffNonneg` and `mu.Dominates` hold. -/
def lrCoeffOracleEval (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (K : b.Partition → b.Partition → ℕ) : ℤ :=
  ∑ η : Equiv.Perm (Fin N),
    if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
      if mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη) then
        (Equiv.Perm.sign η : ℤ) *
          (K mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ)
      else 0
    else 0

/-- Exactness of `lrCoeffOracleEval`: whenever `K` agrees with `kostkaNumber` on dominated pairs,
`lrCoeffOracleEval` outputs `(littlewoodRichardsonCoeff lam mu nu : ℤ)`. -/
theorem lrCoeffOracleEval_eq_littlewoodRichardsonCoeff (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hmu : (ofPartition mu).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (K : b.Partition → b.Partition → ℕ)
    (hK : ∀ ξ : b.Partition, mu.Dominates ξ → K mu ξ = kostkaNumber mu ξ) :
    lrCoeffOracleEval N lam mu nu hlam hnu K =
      (littlewoodRichardsonCoeff lam mu nu : ℤ) := by
  rw [lrCoeffOracleEval, corollary1_lrCoeff_eq_signed_sum_kostka N lam mu nu hlam hmu hnu]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs with hη hdom
  · rw [hK _ hdom]
  · rfl
  · rfl

/-- Number of Kostka-oracle queries made by `lrCoeffOracleEval`: counts the permutations `η ∈ S_N`
yielding a nonnegative shifted difference dominated by `μ`. -/
def lrCoeffOracleQueryCount (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N) : ℕ :=
  (Finset.univ.filter fun η : Equiv.Perm (Fin N) =>
    if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
      mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη)
    else False).card

/-- **Query complexity bound for fixed `N`**: `lrCoeffOracleEval` performs at most `N!` queries
to the Kostka oracle (hence `O(1)` oracle queries for fixed `N`, independent of `|μ|`). -/
theorem lrCoeffOracleEval_queryCount_le (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N) :
    lrCoeffOracleQueryCount N lam mu nu hlam hnu ≤ N.factorial := by
  calc lrCoeffOracleQueryCount N lam mu nu hlam hnu
      ≤ (Finset.univ : Finset (Equiv.Perm (Fin N))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = N.factorial := by simp [Fintype.card_perm]

end Papers.arxiv_2211_10669
