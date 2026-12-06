module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04637.QuantumCircuit
public import Papers.arxiv_2211_04637.QuboFormulation
public import Papers.arxiv_2211_04637.SolutionCountLowerBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact QUBO Solution-Set Bijection and Gilliam Oracle Specialization

Formalization of the exact solution-count bijection between constant-weight codes and
threshold-satisfying reduced QUBO assignments (Sections III-C-1 & III-C-2) and specialization of
Gilliam's two's-complement Pauli-$\mathbf{Z}$ oracle to the fast QUBO objective $E''(\mathbf{x})$
in Kein Yukiyoshi and Naoki Ishikawa, *Quantum Search Algorithm for Binary Constant Weight Codes*
(`arXiv:2211.04637v1`):

1. **Exact solution-set bijection (`solutionFastQuboSet`, `solutionRedQuboSet`)**:
   - `solutionFastQuboSet_card_eq_solutionCount` and `solutionRedQuboSet_card_eq_solutionCount`:
     exact cardinality preservation between `solutionCodeSet n w M d` and
     $\{\mathbf{x} \in \mathbb{F}_2^{q_1} \mid E''(\mathbf{x}) < \overline{E}'_{\mathrm{min}}
     + 1\}$ (resp. $E'(\mathbf{x}) < \overline{E}'_{\mathrm{min}} + 1$).
2. **Circuit specialization (`quboObjFastInt`, `twoComplementSignOracle_mulVec_quboObjFast`)**:
   - `quboObjFastInt_twoComplement_range`: verification that $q_2''$ objective qubits satisfy
     $-2^{q_2'' - 1} \le E''(\mathbf{x}) - y_0 < 2^{q_2'' - 1}$ for
     $y_0 = \overline{E}'_{\mathrm{min}} + 1$.
   - `twoComplementSignOracle_mulVec_quboObjFast`: verification that Gilliam's Pauli-$\mathbf{Z}$
     oracle flips signs on $\mathbf{A}_{y_0} \Ket{0}_{q_1 + q_2''}$ if and only if
     $\mathbf{x} \in \mathrm{solutionFastQuboSet}(n, w, M, d)$.

## Source correspondence

- `main.tex` (`arXiv:2211.04637v1`):
  - Sections II-B, III-C-1 & III-C-2 (eqs. `(4)`, `(12)`–`(13)`, `(43)`–`(48)`):
    `solutionFastQuboSet`, `solutionRedQuboSet`, `solutionFastQuboSet_card_eq_solutionCount`,
    `solutionRedQuboSet_card_eq_solutionCount`, `quboObjFastInt`,
    `quboObjFastInt_twoComplement_range`, `twoComplementSignOracle_mulVec_quboObjFast`,
    `erratum_twoComplement_strict_counterexample`.

## Formalization notes

- In `main.tex` (`arXiv:2211.04637v1`), Section II-B eq. `(4)` states
  $\max_{\mathbf{x}} E(\mathbf{x}) < 2^{q_2 - 1}$ using $q_2' = \lceil \log_2
  \overline{E}'_{\mathrm{max}} \rceil + 1$ (Section III-B eq. `(38)`) and
  $q_2'' = \lceil \log_2 \overline{E}''_{\mathrm{max}} \rceil + 1$ (Section III-C-1 eq. `(48)`).
  When $\overline{E}''_{\mathrm{max}}$ is an exact power of $2$, $\max_{\mathbf{x}} E''(\mathbf{x})$
  can equal $2^{q_2'' - 1}$ (verified in `erratum_twoComplement_strict_counterexample` at
  $(3, 2, 2, 2)$), whereas the threshold-shifted objective $E''(\mathbf{x}) - y_0$ with
  $y_0 = \overline{E}'_{\mathrm{min}} + 1 \ge 1$ satisfies
  $-2^{q_2'' - 1} \le E''(\mathbf{x}) - y_0 < 2^{q_2'' - 1}$ unconditionally
  (`quboObjFastInt_twoComplement_range`).
-/

public section

namespace Papers.arxiv_2211_04637

open Complex Finset Matrix

/-! ### Section III-C-1 & III-C-2: Solution-Set Bijection and Circuit Specialization -/

section SolutionBijection

/-- Finite set of reduced binary assignments $\mathbf{x} \in \mathbb{F}_2^{q_1}$ satisfying the
initial-threshold condition $E''(\mathbf{x}) < \overline{E}'_{\mathrm{min}} + 1$. -/
noncomputable def solutionFastQuboSet (n w M d : ℕ) :
    Finset (Fin (reducedCombNumVars n w d) → ZMod 2) := by
  classical
  exact Finset.univ.filter fun x ↦ quboObjFast n w M d x < objMinUpperBound w M d + 1

/-- Membership characterization for `solutionFastQuboSet`. -/
@[simp, grind =]
theorem mem_solutionFastQuboSet {n w M d : ℕ}
    {x : Fin (reducedCombNumVars n w d) → ZMod 2} :
    x ∈ solutionFastQuboSet n w M d ↔
      quboObjFast n w M d x < objMinUpperBound w M d + 1 := by
  classical
  unfold solutionFastQuboSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finite set of reduced binary assignments $\mathbf{x} \in \mathbb{F}_2^{q_1}$ satisfying
$E'(\mathbf{x}) < \overline{E}'_{\mathrm{min}} + 1$. -/
noncomputable def solutionRedQuboSet (n w M d : ℕ) :
    Finset (Fin (reducedCombNumVars n w d) → ZMod 2) := by
  classical
  exact Finset.univ.filter fun x ↦ quboObjRed n w M d x < objMinUpperBound w M d + 1

/-- Membership characterization for `solutionRedQuboSet`. -/
@[simp, grind =]
theorem mem_solutionRedQuboSet {n w M d : ℕ}
    {x : Fin (reducedCombNumVars n w d) → ZMod 2} :
    x ∈ solutionRedQuboSet n w M d ↔
      quboObjRed n w M d x < objMinUpperBound w M d + 1 := by
  classical
  unfold solutionRedQuboSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma zmod2_val_eq_ite_qb (a : ZMod 2) : a.val = if a ≠ 0 then 1 else 0 := by
  revert a; decide

private lemma zmod2_eq_one_of_ne_zero_qb {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma reducedCombRow_injective_qb (n w d : ℕ) :
    Function.Injective (reducedCombRow n w d) := by
  intro r₁ r₂ h
  rw [reducedCombRow_apply, reducedCombRow_apply] at h
  exact ((reducedCombIndices n w d).orderEmbOfFin rfl).injective (combRow_injective n w h)

private lemma dist_reducedCombRow_firstRowWord_qb {n w d : ℕ}
    (r : Fin (reducedCombNumVars n w d)) :
    d ≤ hammingDist (reducedCombRow n w d r) (firstRowWord n w) := by
  rw [reducedCombRow_apply]
  exact mem_reducedCombIndices.mp (Finset.orderEmbOfFin_mem (reducedCombIndices n w d) rfl r)

private lemma firstRowWord_not_mem_image_reducedCombRow {n w d : ℕ} (hd : 1 ≤ d)
    (S : Finset (Fin (reducedCombNumVars n w d))) :
    firstRowWord n w ∉ S.image (reducedCombRow n w d) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
  have hdist := dist_reducedCombRow_firstRowWord_qb r
  rw [hr, hammingDist_self] at hdist
  omega

private lemma codeOfRedVec_eq_codeOfRedVec_iff {n w d : ℕ} (hd : 1 ≤ d)
    {x₁ x₂ : Fin (reducedCombNumVars n w d) → ZMod 2} :
    codeOfRedVec n w d x₁ = codeOfRedVec n w d x₂ ↔ x₁ = x₂ := by
  constructor
  · intro heq
    set S₁ : Finset (Fin (reducedCombNumVars n w d)) := Finset.univ.filter fun r ↦ x₁ r ≠ 0
    set S₂ : Finset (Fin (reducedCombNumVars n w d)) := Finset.univ.filter fun r ↦ x₂ r ≠ 0
    have himg1 : codeOfRedVec n w d x₁ =
        insert (firstRowWord n w) (S₁.image (reducedCombRow n w d)) := codeOfRedVec_def n w d x₁
    have himg2 : codeOfRedVec n w d x₂ =
        insert (firstRowWord n w) (S₂.image (reducedCombRow n w d)) := codeOfRedVec_def n w d x₂
    have himg_eq : S₁.image (reducedCombRow n w d) = S₂.image (reducedCombRow n w d) := by
      have h1 := congrArg (fun C ↦ C.erase (firstRowWord n w)) heq
      rw [himg1, himg2, Finset.erase_insert (firstRowWord_not_mem_image_reducedCombRow hd S₁),
        Finset.erase_insert (firstRowWord_not_mem_image_reducedCombRow hd S₂)] at h1
      exact h1
    have hS_eq : S₁ = S₂ := by
      ext r
      have hr1 : reducedCombRow n w d r ∈ S₁.image (reducedCombRow n w d) ↔ r ∈ S₁ :=
        (reducedCombRow_injective_qb n w d).mem_finset_image
      have hr2 : reducedCombRow n w d r ∈ S₂.image (reducedCombRow n w d) ↔ r ∈ S₂ :=
        (reducedCombRow_injective_qb n w d).mem_finset_image
      rw [← hr1, ← hr2, himg_eq]
    ext r
    have hr := Finset.ext_iff.mp hS_eq r
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    by_cases h1 : x₁ r = 0
    · have h2 : x₂ r = 0 := by tauto
      rw [h1, h2]
    · rw [zmod2_eq_one_of_ne_zero_qb h1, zmod2_eq_one_of_ne_zero_qb (hr.mp h1)]
  · rintro rfl; rfl

private lemma card_upperPairs_filter {q₁ : ℕ} (S : Finset (Fin q₁)) :
    (∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      if r ∈ S ∧ r' ∈ S then (1 : ℝ) else 0) = (Nat.choose S.card 2 : ℝ) := by
  classical
  let P : Finset (Fin q₁ × Fin q₁) := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  have hP_card : P.card = Nat.choose S.card 2 := by
    have hdisj : Disjoint P (P.image Prod.swap) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
        Prod.swap_prod_mk, Prod.ext_iff] at h1 h2
      rcases h2 with ⟨c, d, ⟨_, hcd⟩, rfl, rfl⟩
      exact lt_asymm h1.2 hcd
    have hunion : P ∪ P.image Prod.swap = S.offDiag := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.ext_iff, Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨c, d, ⟨⟨hc, hd⟩, hcd⟩, rfl, rfl⟩)
        · exact ⟨ha, hb, ne_of_lt hab⟩
        · exact ⟨hd, hc, ne_of_gt hcd⟩
      · rintro ⟨ha, hb, hab⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
        · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
    have h2 : 2 * P.card = S.card * (S.card - 1) := by
      have hu := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card,
        ← Nat.mul_sub_one] at hu
      omega
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self S.card with ⟨k, hk⟩
    rw [hk] at h2 ⊢
    omega
  have hsum : (∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      if r ∈ S ∧ r' ∈ S then (1 : ℝ) else 0) = (P.card : ℝ) := by
    have hsig : (∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
        if r ∈ S ∧ r' ∈ S then (1 : ℝ) else 0) =
        ∑ x ∈ (Finset.univ : Finset (Fin q₁)).sigma
          (fun r ↦ Finset.univ.filter (fun r' ↦ r < r')),
          if x.1 ∈ S ∧ x.2 ∈ S then (1 : ℝ) else 0 :=
      Finset.sum_sigma' Finset.univ (fun r ↦ Finset.univ.filter (fun r' ↦ r < r'))
        (fun r r' ↦ if r ∈ S ∧ r' ∈ S then (1 : ℝ) else 0)
    have hbij : P.card = (∑ x ∈ (Finset.univ : Finset (Fin q₁)).sigma
        (fun r ↦ Finset.univ.filter (fun r' ↦ r < r')),
        if x.1 ∈ S ∧ x.2 ∈ S then 1 else 0) := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [P, Finset.mem_filter, Finset.mem_product] at hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.2⟩⟩, hab.1⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        obtain ⟨rfl, hb⟩ := Sigma.ext_iff.mp h
        exact Prod.ext rfl (eq_of_heq hb)
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_filter.mp hab with ⟨hσ, hS⟩
        rcases Finset.mem_sigma.mp hσ with ⟨_, hb⟩
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hS,
          (Finset.mem_filter.mp hb).2⟩, rfl⟩
    rw [hsig, hbij]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, hP_card]

private lemma exists_redVec_of_solutionCode {n w M d : ℕ} (hd : 1 ≤ d) (hwn : w ≤ n)
    {C : Finset (Fin n → ZMod 2)} (hC : C ∈ solutionCodeSet n w M d) :
    ∃ x : Fin (reducedCombNumVars n w d) → ZMod 2,
      codeOfRedVec n w d x = C ∧
      (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 ∧
      quboCostRed n w M d x ≤ objMinUpperBound w M d := by
  classical
  rcases mem_solutionCodeSet.mp hC with ⟨hcode, hp₀⟩
  rcases (isConstantWeightCode_iff n w M d C).mp hcode with ⟨hcard, hwt, hdist⟩
  have hp₀_eq : canonicalFirstCodeword n w = firstRowWord n w := by
    ext i; rw [canonicalFirstCodeword_apply, firstRowWord_apply]
  rw [hp₀_eq] at hp₀
  let x : Fin (reducedCombNumVars n w d) → ZMod 2 :=
    fun r ↦ if reducedCombRow n w d r ∈ C then 1 else 0
  set S : Finset (Fin (reducedCombNumVars n w d)) := Finset.univ.filter fun r ↦ x r ≠ 0
  have hx_mem : ∀ r : Fin (reducedCombNumVars n w d), r ∈ S ↔ reducedCombRow n w d r ∈ C := by
    intro r
    dsimp only [S, x]
    rw [Finset.mem_filter]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ ⟨Finset.mem_univ r, one_ne_zero⟩⟩
    · exact ⟨fun h1 ↦ absurd rfl h1.2, fun hC ↦ absurd hC h⟩
  have himg_eq : S.image (reducedCombRow n w d) = C.erase (firstRowWord n w) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨fun heq ↦ ?_, (hx_mem r).mp hr⟩
      have hd_le := dist_reducedCombRow_firstRowWord_qb r
      rw [heq, hammingDist_self] at hd_le
      omega
    · rintro ⟨hne, hc⟩
      obtain ⟨r₀, hr₀⟩ := exists_combRow_eq_of_hammingNorm_eq hwn (hwt c hc)
      have hr₀_mem : r₀ ∈ reducedCombIndices n w d := by
        rw [mem_reducedCombIndices, hr₀]
        exact hdist c hc (firstRowWord n w) hp₀ hne
      let emb := (reducedCombIndices n w d).orderEmbOfFin (reducedCombNumVars_def n w d).symm
      have himg_emb : Finset.univ.image emb = reducedCombIndices n w d := by
        refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.orderEmbOfFin_mem (reducedCombIndices n w d) _ a
        · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
            Fintype.card_fin, reducedCombNumVars_def]
      rcases Finset.mem_image.mp (himg_emb.symm ▸ hr₀_mem) with ⟨r, _, hr⟩
      have hr_eq : reducedCombRow n w d r = c := by
        rw [reducedCombRow_apply]
        have hemb : (reducedCombIndices n w d).orderEmbOfFin rfl r = emb r := rfl
        rw [hemb, hr, hr₀]
      exact ⟨r, (hx_mem r).mpr (hr_eq ▸ hc), hr_eq⟩
  have hcode_eq : codeOfRedVec n w d x = C := by
    rw [codeOfRedVec_def]
    change insert (firstRowWord n w) (S.image (reducedCombRow n w d)) = C
    rw [himg_eq, Finset.insert_erase hp₀]
  have hS_card : S.card = M - 1 := by
    rw [← Finset.card_image_of_injective S (reducedCombRow_injective_qb n w d), himg_eq,
      Finset.card_erase_of_mem hp₀, hcard]
  have hcost_le : quboCostRed n w M d x ≤ objMinUpperBound w M d := by
    rw [quboCostRed_def]
    have hterm_le : ∀ r : Fin (reducedCombNumVars n w d),
        (∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
            ((x r).val : ℝ) * ((x r').val : ℝ)) ≤
        ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          (if r ∈ S ∧ r' ∈ S then (1 : ℝ) else 0) *
            ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by
      intro r
      refine Finset.sum_le_sum fun r' hr' ↦ ?_
      have hr_lt : r < r' := (Finset.mem_filter.mp hr').2
      split_ifs with hrr'
      · rw [one_mul]
        have hx1 : ((x r).val : ℝ) ≤ 1 := by
          rw [zmod2_val_eq_ite_qb]; split_ifs <;> norm_num
        have hx2 : ((x r').val : ℝ) ≤ 1 := by
          rw [zmod2_val_eq_ite_qb]; split_ifs <;> norm_num
        have hdot : (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ≤
            (w : ℝ) - (d : ℝ) / 2 := by
          have hr_wt : hammingNorm (reducedCombRow n w d r) = w := by
            rw [reducedCombRow_apply]; exact hammingNorm_combRow hwn _
          have hr'_wt : hammingNorm (reducedCombRow n w d r') = w := by
            rw [reducedCombRow_apply]; exact hammingNorm_combRow hwn _
          refine (le_hammingDist_iff_binaryDot_le_real hr_wt hr'_wt).mp ?_
          exact hdist _ ((hx_mem r).mp hrr'.1) _ ((hx_mem r').mp hrr'.2)
            ((reducedCombRow_injective_qb n w d).ne (ne_of_lt hr_lt))
        have hpow : (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^
            quboExp w M d ≤ ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdot _
        have hnonneg : 0 ≤ (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^
            quboExp w M d := pow_nonneg (Nat.cast_nonneg _) _
        calc (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
              ((x r).val : ℝ) * ((x r').val : ℝ)
            ≤ (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
                1 * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hx1 hnonneg) hx2
                (Nat.cast_nonneg _) (by positivity)
          _ ≤ ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by linarith
      · rw [zero_mul]
        have hzero : ((x r).val : ℝ) * ((x r').val : ℝ) = 0 := by
          rw [not_and_or] at hrr'
          rcases hrr' with hr0 | hr'0
          · have h1 : x r = 0 := by
              by_contra hne
              exact hr0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
            simp [h1]
          · have h2 : x r' = 0 := by
              by_contra hne
              exact hr'0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hne⟩)
            simp [h2]
        rw [mul_assoc, hzero, mul_zero]
    calc (∑ r : Fin (reducedCombNumVars n w d),
          ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
            (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
              ((x r).val : ℝ) * ((x r').val : ℝ))
        ≤ ∑ r : Fin (reducedCombNumVars n w d),
            ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
              (if r ∈ S ∧ r' ∈ S then (1 : ℝ) else 0) *
                ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := Finset.sum_le_sum fun r _ ↦ hterm_le r
      _ = (∑ r : Fin (reducedCombNumVars n w d),
            ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
              if r ∈ S ∧ r' ∈ S then (1 : ℝ) else 0) *
            ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by
          simp_rw [← Finset.sum_mul]
      _ = (Nat.choose (M - 1) 2 : ℝ) * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by
          rw [card_upperPairs_filter S, hS_card]
      _ = objMinUpperBound w M d := (objMinUpperBound_def w M d).symm
  exact ⟨x, hcode_eq, hS_card, hcost_le⟩

/-- Exact solution-count bijection for the fast QUBO objective: for `1 ≤ d`, `Even d`,
`d < 2 * w`, `2 ≤ M`, and `w ≤ n`, the number of binary assignments $\mathbf{x} \in
\mathbb{F}_2^{q_1}$ satisfying $E''(\mathbf{x}) < \overline{E}'_{\mathrm{min}} + 1$ equals
`solutionCount n w M d`. -/
theorem solutionFastQuboSet_card_eq_solutionCount {n w M d : ℕ}
    (hd : 1 ≤ d) (hdeven : Even d) (hdw : d < 2 * w) (hM : 2 ≤ M) (hwn : w ≤ n) :
    (solutionFastQuboSet n w M d).card = solutionCount n w M d := by
  rw [solutionCount_eq_card]
  refine Finset.card_bij (fun x _ ↦ codeOfRedVec n w d x) ?_ ?_ ?_
  · intro x hx
    have hcode := (isConstantWeightCode_of_quboObjFast_lt hd hdeven hdw hM hwn
      (mem_solutionFastQuboSet.mp hx)).2
    rw [mem_solutionCodeSet]
    refine ⟨hcode, ?_⟩
    have hp₀_eq : canonicalFirstCodeword n w = firstRowWord n w := by
      ext i; rw [canonicalFirstCodeword_apply, firstRowWord_apply]
    rw [hp₀_eq, codeOfRedVec_def]
    exact Finset.mem_insert_self _ _
  · intro x₁ _ x₂ _ heq
    exact (codeOfRedVec_eq_codeOfRedVec_iff hd).mp heq
  · intro C hC
    obtain ⟨x, hcode_eq, hcard_eq, hcost_le⟩ := exists_redVec_of_solutionCode hd hwn hC
    refine ⟨x, mem_solutionFastQuboSet.mpr ?_, hcode_eq⟩
    have hpen : quboPenaltyRed n w M d x = 0 := by
      rw [quboPenaltyRed_def]
      have hsum : (∑ r : Fin (reducedCombNumVars n w d), (x r).val) =
          (Finset.univ.filter fun r ↦ x r ≠ 0).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun r _ ↦ zmod2_val_eq_ite_qb (x r)
      rw [hsum, hcard_eq, sub_self, sq_eq_zero_iff]
    rw [quboObjFast_def, hpen, mul_zero, add_zero]
    linarith

/-- Exact solution-count bijection for the reduced QUBO objective: for `2 ≤ d`, `Even d`,
`d < 2 * w`, `2 ≤ M`, `M - 1 ≤ reducedCombNumVars n w d`, and `w ≤ n`, the number of binary
assignments $\mathbf{x} \in \mathbb{F}_2^{q_1}$ satisfying
$E'(\mathbf{x}) < \overline{E}'_{\mathrm{min}} + 1$ equals `solutionCount n w M d`. -/
theorem solutionRedQuboSet_card_eq_solutionCount {n w M d : ℕ}
    (hd : 2 ≤ d) (hdeven : Even d) (hdw : d < 2 * w) (hM : 2 ≤ M)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n) :
    (solutionRedQuboSet n w M d).card = solutionCount n w M d := by
  rw [solutionCount_eq_card]
  refine Finset.card_bij (fun x _ ↦ codeOfRedVec n w d x) ?_ ?_ ?_
  · intro x hx
    have hcode := (isConstantWeightCode_of_quboObjRed_lt hd hdeven hdw hM hq₁ hwn
      (mem_solutionRedQuboSet.mp hx)).2
    rw [mem_solutionCodeSet]
    refine ⟨hcode, ?_⟩
    have hp₀_eq : canonicalFirstCodeword n w = firstRowWord n w := by
      ext i; rw [canonicalFirstCodeword_apply, firstRowWord_apply]
    rw [hp₀_eq, codeOfRedVec_def]
    exact Finset.mem_insert_self _ _
  · intro x₁ _ x₂ _ heq
    exact (codeOfRedVec_eq_codeOfRedVec_iff (by omega)).mp heq
  · intro C hC
    obtain ⟨x, hcode_eq, hcard_eq, hcost_le⟩ :=
      exists_redVec_of_solutionCode (by omega) hwn hC
    refine ⟨x, mem_solutionRedQuboSet.mpr ?_, hcode_eq⟩
    have hpen : quboPenaltyRed n w M d x = 0 := by
      rw [quboPenaltyRed_def]
      have hsum : (∑ r : Fin (reducedCombNumVars n w d), (x r).val) =
          (Finset.univ.filter fun r ↦ x r ≠ 0).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun r _ ↦ zmod2_val_eq_ite_qb (x r)
      rw [hsum, hcard_eq, sub_self, sq_eq_zero_iff]
    rw [quboObjRed_def, hpen, mul_zero, add_zero]
    linarith

/-- Integer-valued fast QUBO objective $E''(\mathbf{x}) \in \mathbb{Z}$ for even minimum
distance `d`. -/
noncomputable def quboObjFastInt (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) : ℤ :=
  (∑ r : Fin (reducedCombNumVars n w d),
    ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℤ) ^ quboExp w M d *
        ((x r).val : ℤ) * ((x r').val : ℤ)) +
  ((Nat.choose (M - 1) 2 : ℤ) * ((w - d / 2 : ℕ) : ℤ) ^ quboExp w M d + 1) *
    (((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℤ) -
      ((M - 1 : ℕ) : ℤ)) ^ 2

lemma quboObjFastInt_def (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjFastInt n w M d x =
      (∑ r : Fin (reducedCombNumVars n w d),
        ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℤ) ^ quboExp w M d *
            ((x r).val : ℤ) * ((x r').val : ℤ)) +
      ((Nat.choose (M - 1) 2 : ℤ) * ((w - d / 2 : ℕ) : ℤ) ^ quboExp w M d + 1) *
        (((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℤ) -
          ((M - 1 : ℕ) : ℤ)) ^ 2 := by rfl

private lemma sub_div_two_cast_real {w d : ℕ} (hdeven : Even d) (hdw : d ≤ 2 * w) :
    (((w - d / 2 : ℕ) : ℝ)) = (w : ℝ) - (d : ℝ) / 2 := by
  rcases hdeven with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, Nat.cast_sub (by omega : m ≤ w)]
  push_cast
  ring

/-- Cast identity `(quboObjFastInt n w M d x : ℝ) = quboObjFast n w M d x` when `Even d` and
`d ≤ 2 * w`. -/
theorem quboObjFastInt_cast_real {n w M d : ℕ} (hdeven : Even d) (hdw : d ≤ 2 * w)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    (quboObjFastInt n w M d x : ℝ) = quboObjFast n w M d x := by
  rw [quboObjFastInt_def, quboObjFast_def, quboCostRed_def, quboPenaltyCoeffFast_def,
    objMinUpperBound_def, quboPenaltyRed_def]
  push_cast
  rw [sub_div_two_cast_real hdeven hdw]

/-- Integer threshold $y_0 = \overline{E}'_{\mathrm{min}} + 1$ used by Gilliam's oracle for the
fast QUBO objective. -/
noncomputable abbrev quboFastThresholdInt (w M d : ℕ) : ℤ :=
  (Nat.choose (M - 1) 2 : ℤ) * ((w - d / 2 : ℕ) : ℤ) ^ quboExp w M d + 1

/-- Two's-complement range verification: for $q_2'' = \mathrm{quboBitsFast}(n, w, M, d)$ and
threshold $y_0 = \overline{E}'_{\mathrm{min}} + 1$, every $E''(\mathbf{x}) - y_0$ lies in
$[-2^{q_2'' - 1}, 2^{q_2'' - 1} - 1]$. -/
theorem quboObjFastInt_twoComplement_range {n w M d : ℕ} (hdeven : Even d) (hdw : d ≤ 2 * w)
    (hM : 2 ≤ M) (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (hU : 1 ≤ quboMaxUpperBoundFast n w M d) :
    1 ≤ quboBitsFast n w M d ∧ ∀ x : Fin (reducedCombNumVars n w d) → ZMod 2,
      -(2 : ℤ) ^ (quboBitsFast n w M d - 1) ≤
          quboObjFastInt n w M d x - quboFastThresholdInt w M d ∧
        quboObjFastInt n w M d x - quboFastThresholdInt w M d <
          (2 : ℤ) ^ (quboBitsFast n w M d - 1) := by
  let q₂ := quboBitsFast n w M d
  let y₀ : ℤ := quboFastThresholdInt w M d
  have hq₂ : 1 ≤ q₂ := by
    change 1 ≤ quboBitsFast n w M d
    rw [quboBitsFast_def]
    omega
  refine ⟨hq₂, fun x ↦ ?_⟩
  have hy₀_real : (y₀ : ℝ) = objMinUpperBound w M d + 1 := by
    rw [objMinUpperBound_def]
    dsimp only [y₀, quboFastThresholdInt]
    push_cast
    rw [sub_div_two_cast_real hdeven hdw]
  have hy₀_ge_one : (1 : ℝ) ≤ (y₀ : ℝ) := by
    rw [hy₀_real, objMinUpperBound_def]
    have hsub : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
      have h : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
      linarith
    have hpow : 0 ≤ ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := pow_nonneg hsub _
    have hmul : 0 ≤ (Nat.choose (M - 1) 2 : ℝ) * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d :=
      mul_nonneg (Nat.cast_nonneg _) hpow
    linarith
  have hy₀_le_U : (y₀ : ℝ) ≤ quboMaxUpperBoundFast n w M d := by
    rw [hy₀_real, quboMaxUpperBoundFast_def, ← quboPenaltyCoeffFast_def]
    dsimp only
    set q₁ := reducedCombNumVars n w d
    set fBar : ℝ := (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d
    set gBar : ℝ := if 2 * (M - 1) < q₁
      then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2
    have hfBar_nn : 0 ≤ fBar := by positivity
    have hgBar_ge_one : 1 ≤ gBar := by
      dsimp [gBar]
      split_ifs with hlt
      · have h1 : (1 : ℝ) ≤ ((q₁ - (M - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ q₁ - (M - 1))
        nlinarith
      · have h1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
        nlinarith
    have hmul : (y₀ : ℝ) * 1 ≤ (y₀ : ℝ) * gBar :=
      mul_le_mul_of_nonneg_left hgBar_ge_one (by linarith)
    rw [hy₀_real, ← quboPenaltyCoeffFast_def] at hmul
    linarith
  have hU_le_pow : quboMaxUpperBoundFast n w M d ≤ (2 : ℝ) ^ (q₂ - 1) := by
    change quboMaxUpperBoundFast n w M d ≤ (2 : ℝ) ^ (quboBitsFast n w M d - 1)
    rw [quboBitsFast_def, Nat.add_sub_cancel]
    have hU_pos : 0 < quboMaxUpperBoundFast n w M d := by linarith
    calc quboMaxUpperBoundFast n w M d
        = (2 : ℝ) ^ Real.logb 2 (quboMaxUpperBoundFast n w M d) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hU_pos).symm
      _ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (quboMaxUpperBoundFast n w M d)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ Nat.ceil (Real.logb 2 (quboMaxUpperBoundFast n w M d)) :=
          Real.rpow_natCast 2 _
  have hx_nonneg : 0 ≤ quboObjFast n w M d x := by
    rw [quboObjFast_def, quboCostRed_def, quboPenaltyCoeffFast_def, quboPenaltyRed_def]
    have hcost : 0 ≤ ∑ r : Fin (reducedCombNumVars n w d),
        ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
            ((x r).val : ℝ) * ((x r').val : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hcoeff : 0 ≤ objMinUpperBound w M d + 1 := by linarith
    have hpen : 0 ≤ (((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℝ) -
        ((M - 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hx_le_pow : quboObjFast n w M d x ≤ (2 : ℝ) ^ (q₂ - 1) :=
    (quboObjFast_le_maxUpperBound hdw hq₁ hwn x).trans hU_le_pow
  have hcast_x : (quboObjFastInt n w M d x : ℝ) = quboObjFast n w M d x :=
    quboObjFastInt_cast_real hdeven hdw x
  have hlo_real : -((2 : ℤ) ^ (q₂ - 1) : ℝ) ≤ ((quboObjFastInt n w M d x - y₀ : ℤ) : ℝ) := by
    push_cast
    rw [hcast_x]
    linarith
  have hhi_real : ((quboObjFastInt n w M d x - y₀ : ℤ) : ℝ) < ((2 : ℤ) ^ (q₂ - 1) : ℝ) := by
    push_cast
    rw [hcast_x]
    linarith
  exact ⟨by exact_mod_cast hlo_real, by exact_mod_cast hhi_real⟩

/-- End-to-end phase-flip oracle action on the fast QUBO objective: applying
`twoComplementSignOracle` with $q_1$ variable qubits, $q_2''$ objective qubits, and threshold
$y_0 = \overline{E}'_{\mathrm{min}} + 1$ flips the phase of basis state `k` if and only if the
decoded assignment lies in `solutionFastQuboSet n w M d`. -/
theorem twoComplementSignOracle_mulVec_quboObjFast {n w M d : ℕ}
    (hdeven : Even d) (hdw : d ≤ 2 * w) (hM : 2 ≤ M)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (hU : 1 ≤ quboMaxUpperBoundFast n w M d)
    (k : Fin (2 ^ (reducedCombNumVars n w d + quboBitsFast n w M d))) :
    (twoComplementSignOracle (reducedCombNumVars n w d) (quboBitsFast n w M d)
          (quboObjFastInt_twoComplement_range hdeven hdw hM hq₁ hwn hU).1 *ᵥ
        (gilliamStatePrepMatrix (reducedCombNumVars n w d) (quboBitsFast n w M d)
            (quboObjFastInt n w M d) (quboFastThresholdInt w M d) *ᵥ
          basisState (reducedCombNumVars n w d + quboBitsFast n w M d)
            ⟨0, Nat.two_pow_pos _⟩)) k =
      (if ((bitsToFin (reducedCombNumVars n w d)).symm
            ((qubitSplitEquiv (reducedCombNumVars n w d) (quboBitsFast n w M d)).symm k).1) ∈
          solutionFastQuboSet n w M d then (-1 : ℂ) else 1) *
        (gilliamStatePrepMatrix (reducedCombNumVars n w d) (quboBitsFast n w M d)
            (quboObjFastInt n w M d) (quboFastThresholdInt w M d) *ᵥ
          basisState (reducedCombNumVars n w d + quboBitsFast n w M d)
            ⟨0, Nat.two_pow_pos _⟩) k := by
  let q₁ := reducedCombNumVars n w d
  let q₂ := quboBitsFast n w M d
  let y₀ : ℤ := quboFastThresholdInt w M d
  obtain ⟨hq₂, hrange⟩ := quboObjFastInt_twoComplement_range hdeven hdw hM hq₁ hwn hU
  have hstep := twoComplementSignOracle_mulVec_statePrep q₁ q₂ hq₂ (quboObjFastInt n w M d) y₀
    (fun x ↦ (hrange x).1) (fun x ↦ (hrange x).2) k
  set xb := (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1
  have hiff : quboObjFastInt n w M d xb < y₀ ↔ xb ∈ solutionFastQuboSet n w M d := by
    rw [mem_solutionFastQuboSet, ← quboObjFastInt_cast_real hdeven hdw xb]
    have hy₀_real : (y₀ : ℝ) = objMinUpperBound w M d + 1 := by
      rw [objMinUpperBound_def]
      dsimp only [y₀, quboFastThresholdInt]
      push_cast
      rw [sub_div_two_cast_real hdeven hdw]
    rw [← hy₀_real]
    exact Int.cast_lt.symm
  simpa only [hiff] using hstep

private lemma binaryDot_eq_one_of_fin3_wt2
    {u v : Fin 3 → ZMod 2} (hu : hammingNorm u = 2) (hv : hammingNorm v = 2) (huv : u ≠ v) :
    binaryDot u v = 1 := by
  have hdist_pos : 0 < hammingDist u v := hammingDist_pos.mpr huv
  have hdist_le : hammingDist u v ≤ 3 :=
    (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin 3)
  have hsum := hammingDist_add_two_mul_binaryDot hu hv
  omega

private lemma reducedCombNumVars_322 : reducedCombNumVars 3 2 2 = 2 := by
  rw [reducedCombNumVars_eq_sum_choose (by decide) (by decide)]
  decide

private lemma binaryDot_reducedCombRow_322 :
    binaryDot (reducedCombRow 3 2 2 ⟨0, by rw [reducedCombNumVars_322]; decide⟩)
      (reducedCombRow 3 2 2 ⟨1, by rw [reducedCombNumVars_322]; decide⟩) = 1 := by
  refine binaryDot_eq_one_of_fin3_wt2 ?_ ?_ ?_
  · rw [reducedCombRow_apply]
    exact hammingNorm_combRow (by omega) _
  · rw [reducedCombRow_apply]
    exact hammingNorm_combRow (by omega) _
  · exact (reducedCombRow_injective_qb 3 2 2).ne (by simp [Fin.ext_iff])

/-- Strict two's-complement bit-width counterexample at exact powers of two: at the valid
constant-weight code parameters $(n, w, M, d) = (3, 2, 2, 2)$, we have $q_1 = 2$,
$\overline{E}''_{\mathrm{max}} = 2$, and
$q_2'' = \lceil \log_2(\overline{E}''_{\mathrm{max}}) \rceil + 1 = 2$, yet for
$\mathbf{x} = (1, 1) \in \mathbb{F}_2^2$, $E''(\mathbf{x}) = 2 = 2^{q_2'' - 1}$ achieves
equality. -/
theorem erratum_twoComplement_strict_counterexample :
    (∃ C : Finset (Fin 3 → ZMod 2), IsConstantWeightCode 3 2 2 2 C) ∧
      reducedCombNumVars 3 2 2 = 2 ∧
      quboBitsFast 3 2 2 2 = 2 ∧
      quboObjFast 3 2 2 2 (fun _ ↦ 1) = (2 : ℝ) ^ (quboBitsFast 3 2 2 2 - 1) := by
  have hcode :
      IsConstantWeightCode 3 2 2 2 ({![1, 1, 0], ![1, 0, 1]} : Finset (Fin 3 → ZMod 2)) := by
    rw [isConstantWeightCode_iff]
    refine ⟨by decide, fun c hc ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hc with rfl | hc'
      · decide
      · rw [Finset.mem_singleton.mp hc']; decide
    · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · rw [Finset.mem_singleton.mp hy']; decide
      · rw [Finset.mem_singleton.mp hx']; decide
      · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
        exact absurd rfl hxy
  have hq1 : reducedCombNumVars 3 2 2 = 2 := reducedCombNumVars_322
  have hexp : quboExp 2 2 2 = 1 := by
    rw [quboExp_def]
    simp
  have hmax : quboMaxUpperBoundFast 3 2 2 2 = 2 := by
    rw [quboMaxUpperBoundFast_def, quboPenaltyCoeffFast_def, objMinUpperBound_def]
    dsimp only
    rw [hq1, hexp]
    norm_num [Nat.choose_two_right]
  have hbits : quboBitsFast 3 2 2 2 = 2 := by
    rw [quboBitsFast_def, hmax, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hobj : quboObjFast 3 2 2 2 (fun _ ↦ 1) = (2 : ℝ) ^ (quboBitsFast 3 2 2 2 - 1) := by
    rw [quboObjFast_def, quboCostRed_def, quboPenaltyCoeffFast_def, objMinUpperBound_def,
      quboPenaltyRed_def, hbits, hexp]
    have hsum_cost : (∑ r : Fin (reducedCombNumVars 3 2 2),
        ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          (binaryDot (reducedCombRow 3 2 2 r) (reducedCombRow 3 2 2 r') : ℝ) ^ 1 *
            (((1 : ZMod 2).val : ℕ) : ℝ) * (((1 : ZMod 2).val : ℕ) : ℝ)) = 1 := by
      let e : Fin (reducedCombNumVars 3 2 2) ≃ Fin 2 := finCongr hq1
      have hcast : ∀ f : Fin (reducedCombNumVars 3 2 2) → ℝ,
          (∑ r : Fin (reducedCombNumVars 3 2 2), f r) = ∑ r : Fin 2, f (e.symm r) :=
        fun f ↦ (Equiv.sum_comp e.symm f).symm
      rw [hcast, Fin.sum_univ_two]
      have h0lt : 0 < reducedCombNumVars 3 2 2 := by rw [hq1]; decide
      have h1lt : 1 < reducedCombNumVars 3 2 2 := by rw [hq1]; decide
      have he0 : e.symm 0 = ⟨0, h0lt⟩ := Fin.ext rfl
      have he1 : e.symm 1 = ⟨1, h1lt⟩ := Fin.ext rfl
      have hfilter0 : Finset.univ.filter (fun r' : Fin (reducedCombNumVars 3 2 2) ↦
          (⟨0, h0lt⟩ : Fin (reducedCombNumVars 3 2 2)) < r') = {⟨1, h1lt⟩} := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        have hr' : r'.val < 2 := by have hlt := r'.isLt; omega
        change (0 < r'.val ↔ r'.val = 1)
        omega
      have hfilter1 : Finset.univ.filter (fun r' : Fin (reducedCombNumVars 3 2 2) ↦
          (⟨1, h1lt⟩ : Fin (reducedCombNumVars 3 2 2)) < r') = ∅ := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hr' : r'.val < 2 := by have hlt := r'.isLt; omega
        change ¬ (1 < r'.val)
        omega
      rw [he0, he1, hfilter0, hfilter1, Finset.sum_singleton, Finset.sum_empty, add_zero,
        binaryDot_reducedCombRow_322]
      have hval1 : ((1 : ZMod 2).val : ℕ) = 1 := by decide
      rw [hval1]
      norm_num
    have hsum_pen : (∑ r : Fin (reducedCombNumVars 3 2 2), ((1 : ZMod 2).val : ℕ)) = 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hq1]
      decide
    rw [hsum_cost, hsum_pen]
    norm_num [Nat.choose_two_right]
  exact ⟨⟨_, hcode⟩, hq1, hbits, hobj⟩

end SolutionBijection

end Papers.arxiv_2211_04637
