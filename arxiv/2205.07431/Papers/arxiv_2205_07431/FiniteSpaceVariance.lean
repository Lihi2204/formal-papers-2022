module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Lund, Thang Pham, Vu Thu, "Radial
   projection theorems in finite spaces", arXiv:2205.07431, https://arxiv.org/abs/2205.07431,
   DOI: https://doi.org/10.1090/proc/17195. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07431.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Space Variance Radial Projection Bounds

Formalization under standard Lean axioms of the finite-field radial projection variance bounds,
supercritical and subcritical exceptional-set theorems, verified counterexamples to literal
boundary omissions, and intended-domain witnesses for Ben Lund, Thang Pham, and Vu Thi Huong Thu,
*Radial projection theorems in finite spaces* (`arXiv:2205.07431v2`).

## Main declarations

- `sum_pointCount_sq_lines_eq`, `sum_pointCount_sub_mean_sq_lines_le`
- `sum_pointCount_mul_radialMult_le_largeE`, `card_radialExceptionalLe_lt_largeE`,
  `sum_pointCount_mul_pointCount_activeLines_le_largeE_of_disjoint`,
  `counterexample_largeEUpperBound_literal`, `counterexample_largeE_without_b_le_one`,
  `card_radialExceptionalLe_lt_twelve_mul`
- `sum_pointCount_mul_radialMult_lt_largeT`, `sum_pointCount_mul_radialMult_le_largeT`,
  `sum_pointCount_mul_pointCount_activeLines_lt_largeT_of_disjoint`,
  `counterexample_largeTUpperBound_literal`, `card_radialExceptionalLe_lt_largeT`,
  `counterexample_largeT_without_pos_denom`, `card_radialExceptionalLe_tenth_lt_eight_mul`
- `exists_witness_largeESC`, `exists_witness_largeTSC`

## Source correspondence

- `main.tex` (`arXiv:2205.07431v2`):
  - Theorem 1.1 (`\label{th:largeESC}`, lines 142–147): `card_radialExceptionalLe_lt_twelve_mul`
  - Theorem 1.4 (`\label{th:largeTSC}`, lines 168–173):
    `card_radialExceptionalLe_tenth_lt_eight_mul`
  - Lemma 4.1 (`\label{lem:MP}`, lines 412–437): `sum_pointCount_sq_lines_eq`,
    `sum_pointCount_sub_mean_sq_lines_le`
  - Lemma 4.2 (`\label{lem:largeEUpperBound}`, lines 441–461):
    `sum_pointCount_mul_radialMult_le_largeE`, `counterexample_largeEUpperBound_literal`,
    `sum_pointCount_mul_pointCount_activeLines_le_largeE_of_disjoint`
  - Theorem 4.3 (`\label{th:largeE}`, lines 465–483): `card_radialExceptionalLe_lt_largeE`,
    `counterexample_largeE_without_b_le_one`
  - Lemma 4.4 (`\label{lem:largeTUpperBound}`, lines 492–532):
    `sum_pointCount_mul_radialMult_lt_largeT`, `sum_pointCount_mul_radialMult_le_largeT`,
    `sum_pointCount_mul_pointCount_activeLines_lt_largeT_of_disjoint`,
    `counterexample_largeTUpperBound_literal`
  - Theorem 4.5 (`\label{th:largeT}`, lines 539–550): `card_radialExceptionalLe_lt_largeT`,
    `counterexample_largeT_without_pos_denom`

## Formalization Notes

1. In Lemma 4.2 and Lemma 4.4,
   weighting $\ell \in L$ by $t(\ell) = |\ell \cap T|$ rather than radial multiplicity
   $t^*(\ell) = \#\{y \in T : \ell \in \pi^y(E)\}$ (`radialMult`) fails when $E \cap T \neq
   \emptyset$, as verified by `counterexample_largeEUpperBound_literal` ($\mathbb{F}_3^2$) and
   `counterexample_largeTUpperBound_literal` ($\mathbb{F}_{2503}^2$). Both literal bounds hold when
   $E \cap T = \emptyset$, and the `radialMult` formulations yield the exceptional-set bounds.
2. In Theorem 4.3, squaring $(1 - b)|E||T| \le \sum e(\ell)t^*(\ell)$ needs
   $b = M q^{1-d} \le 1$ in addition to $C = ((1-b)^2 - a)^{-1} > 0$; without $b \le 1$,
   `counterexample_largeE_without_b_le_one` refutes the bound over $\mathbb{F}_2^2$. In Theorem
   1.1, $b \le 4^{-1} < 1$ holds automatically.
3. In Theorem 4.5, dividing by $1 - b - a c$ and squaring needs $b < 1$ and
   $1 - b - a c > 0$; without $1 - b - a c > 0$, `counterexample_largeT_without_pos_denom` refutes
   the bound over $\mathbb{F}_{11}^2$. In Theorem 1.4, $1 - b - a c \ge
   4/5$ holds automatically for $|E| \ge 10$, and $1 \le |E| \le 9$ is proved directly.
-/

public section
open scoped Affine

namespace Papers.arxiv_2205_07431

local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime2503 : Fact (Nat.Prime 2503) := ⟨by norm_num⟩

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
open AffineSubspace Module

private theorem sum_pointCount_mul_pointCount_activeLines_eq_of_disjoint [Finite V]
    {E T : Finset V} (hd : Disjoint E T) :
    ∑ ℓ ∈ activeLines F E T, (ℓ.pointCount E : ℝ) * (ℓ.pointCount T : ℝ) =
      ∑ ℓ ∈ radialLineSet F E T, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) := by
  have hEq : activeLines F E T = radialLineSet F E T := by
    apply Finset.Subset.antisymm _ (radialLineSet_subset_activeLines F E T)
    intro ℓ hℓ; rcases (mem_activeLines_iff F E T ℓ).mp hℓ with ⟨hLine, hE, hT⟩; classical
    rw [pointCount_def, Finset.one_le_card] at hE hT; obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hE, hT
    rcases Finset.mem_filter.mp hx with ⟨hxE, hxℓ⟩; rcases Finset.mem_filter.mp hy with ⟨hyT, hyℓ⟩
    exact (mem_radialLineSet_iff F E T ℓ).mpr ⟨y, hyT, (mem_radialProjFinset_iff F y E ℓ).mpr
      ⟨hLine, hyℓ, x, hxE, fun h ↦ Finset.disjoint_left.mp hd hxE (h ▸ hyT), hxℓ⟩⟩
  rw [hEq]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rcases (mem_activeLines_iff F E T ℓ).mp (radialLineSet_subset_activeLines F E T hℓ) with
    ⟨hL, h1, _⟩
  rw [radialMult_eq_pointCount_of_disjoint hd hL h1]

private theorem sum_pointCount_mul_activeLines_eq_lines [Finite V] (E T : Finset V) :
    ∑ ℓ ∈ activeLines F E T, ℓ.pointCount E * ℓ.pointCount T =
      ∑ ℓ ∈ lines F V, ℓ.pointCount E * ℓ.pointCount T := by
  classical
  rw [activeLines_def]; symm; rw [← Finset.sum_filter_add_sum_filter_not (lines F V)
    (fun ℓ ↦ 1 ≤ ℓ.pointCount E ∧ 1 ≤ ℓ.pointCount T)]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun ℓ hℓ ↦ ?_)
  have hnot := (Finset.mem_filter.mp hℓ).2
  by_cases hE : 1 ≤ ℓ.pointCount E
  · simp [show ℓ.pointCount T = 0 by omega]
  · simp [show ℓ.pointCount E = 0 by omega]

variable [Fintype F]

private theorem natCast_qBinom_eq (q d : ℕ) : ((qBinom q d 1 : ℕ) : ℝ) = (qBinom q d 1 : ℝ) :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q d 1
private theorem one_le_qBinom_of_pos {q d : ℕ} (hd : 1 ≤ d) : 1 ≤ qBinom q d 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [qBinom_one_right, Finset.sum_range_succ']; simp
private theorem rpow_neg_two (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
private theorem qBinom_two_eq (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

private theorem rpow_neg_two_le {x c r : ℝ} (hc : 0 < c) (h : c ^ 2 ≤ x ^ 2)
    (hr : (c ^ 2)⁻¹ = r) : 0 ≤ x ^ (-2 : ℝ) ∧ x ^ (-2 : ℝ) ≤ r := by
  rw [rpow_neg_two, ← hr]; exact ⟨by positivity, inv_anti₀ (sq_pos_of_pos hc) h⟩

private theorem pos_finrank_of_one_le_mul_zpow {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 2)
    (h : 1 ≤ c * (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1)) : 1 ≤ finrank F V := by
  by_contra hd0; have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hinv : (Fintype.card F : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hq2
  rw [show finrank F V = 0 by omega] at h
  simp only [CharP.cast_eq_zero, zero_sub, zpow_neg, zpow_one] at h
  nlinarith [mul_le_mul_of_nonneg_left hinv hc0]

private theorem qBinom_lt_two_mul_zpow (hd : 1 ≤ finrank F V) :
    (qBinom (Fintype.card F) (finrank F V) 1 : ℝ) <
      2 * (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1) ∧
    (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1) *
      (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)) = 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, by rw [← zpow_add₀ hq0, sub_add_sub_cancel, sub_self, zpow_zero]⟩
  rw [← natCast_qBinom_eq, show (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1) =
    (Fintype.card F : ℝ) ^ (finrank F V - 1) by rw [← zpow_natCast, Nat.cast_sub hd, Nat.cast_one]]
  exact cast_qBinom_one_lt_two_mul_pow hq2 hd

/-- Exact second-moment identity for point counts across all affine lines in `V`. -/
theorem sum_pointCount_sq_lines_eq [Finite V] (E : Finset V) :
    ∑ ℓ ∈ lines F V, ℓ.pointCount E ^ 2 =
      qBinom (Fintype.card F) (finrank F V) 1 * E.card + E.card * (E.card - 1) :=
  sum_pointCount_sq_lines E

/-- Variance bound for line point counts around `|E| * |F| ^ (1 - finrank F V)` over `lines`. -/
theorem sum_pointCount_sub_mean_sq_lines_le [Finite V] (E : Finset V) :
    ∑ ℓ ∈ lines F V, ((ℓ.pointCount E : ℝ) -
        (E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ))) ^ 2 ≤
      (qBinom (Fintype.card F) (finrank F V) 1 : ℝ) * (E.card : ℝ) :=
  sum_pointCount_sub_mean_sq_le E

private theorem radialExceptionalLe_one_eq_line {ℓ₀ : AffineSubspace F (Fin 2 → F)}
    (hLine : ℓ₀.IsLine) {E : Finset (Fin 2 → F)} (hE2 : 2 ≤ E.card) (hE : ∀ x ∈ E, x ∈ ℓ₀)
    [DecidablePred (· ∈ ℓ₀)] : radialExceptionalLe F E 1 = Finset.univ.filter (· ∈ ℓ₀) := by
  classical
  ext y; simp only [mem_radialExceptionalLe_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hle ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hy
    have hinj : Set.InjOn (fun x ↦ line[F, y, x]) E := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      dsimp only at heq; by_contra hne; have hyx₁ : y ≠ x₁ := fun h ↦ hy (h ▸ hE x₁ hx₁)
      have hx₂ℓ : x₂ ∈ line[F, y, x₁] := by rw [heq]; exact right_mem_affineSpan_pair F y x₂
      have hspan₁ := (isLine_affineSpan_pair hyx₁).eq_affineSpan_pair
        (right_mem_affineSpan_pair F y x₁) hx₂ℓ hne
      have hspan₀ := hLine.eq_affineSpan_pair (hE x₁ hx₁) (hE x₂ hx₂) hne
      exact hy (by rw [← hspan₀, hspan₁]; exact left_mem_affineSpan_pair F y x₁)
    have hc : (radialProjFinset F y E).card = E.card := by
      rw [radialProjFinset_def, Finset.erase_eq_self.mpr (fun h ↦ hy (hE y h))]
      exact Finset.card_image_of_injOn hinj
    omega
  · refine (Finset.card_le_card (t := {ℓ₀}) fun ℓ hℓ ↦ ?_).trans (by simp)
    obtain ⟨hℓL, hyℓ, x, hxE, hxy, hxℓ⟩ := (mem_radialProjFinset_iff F y E ℓ).mp hℓ
    exact Finset.mem_singleton.mpr ((hℓL.eq_affineSpan_pair hxℓ hyℓ hxy).symm.trans
      (hLine.eq_affineSpan_pair (hE x hxE) hy hxy))

private theorem radialExceptionalLe_univ_of_qBinom_le [Fintype V] {M : ℕ}
    (hM : qBinom (Fintype.card F) (finrank F V) 1 ≤ M) :
    radialExceptionalLe F (Finset.univ : Finset V) M = Finset.univ := by
  classical
  ext y; simp only [mem_radialExceptionalLe_iff, Finset.mem_univ, iff_true]
  refine (Finset.card_le_card (t := linesThrough F y) fun ℓ hℓ ↦ ?_).trans
    ((card_linesThrough_eq_qBinom (F := F) y).trans_le hM)
  rcases (mem_radialProjFinset_iff F y Finset.univ ℓ).mp hℓ with ⟨hLine, hyℓ, _⟩
  exact mem_linesThrough_iff.mpr ⟨hLine, hyℓ⟩

private theorem sum_mul_le_sqrt_mul_sqrt {α : Type*} (s : Finset α) (f g : α → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2)) := by
  by_cases hneg : ∑ i ∈ s, f i * g i ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)

/-! ### Supercritical Radial-Incidence and Exceptional-Set Bounds -/

private theorem sum_pointCount_mul_radialMult_le_aux [Finite V] (E T : Finset V) {M : ℕ}
    (hT : ∀ y ∈ T, (radialProjFinset F y E).card ≤ M) :
    ∑ ℓ ∈ radialLineSet F E T, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) ≤
      (M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)) * (E.card : ℝ) * (T.card : ℝ) +
      Real.sqrt (((M : ℝ) * (T.card : ℝ) + ((T.card * (T.card - 1) : ℕ) : ℝ)) *
        ((qBinom (Fintype.card F) (finrank F V) 1 : ℝ) * (E.card : ℝ))) := by
  let μ : ℝ := (E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ))
  have hTr : ∀ y ∈ T, ((radialProjFinset F y E).card : ℝ) ≤ M :=
    fun y hy ↦ by exact_mod_cast hT y hy
  have hsplit : ∑ ℓ ∈ radialLineSet F E T, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) =
      μ * (∑ ℓ ∈ radialLineSet F E T, (radialMult F E T ℓ : ℝ)) +
        ∑ ℓ ∈ radialLineSet F E T, (radialMult F E T ℓ : ℝ) * ((ℓ.pointCount E : ℝ) - μ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : μ * (∑ ℓ ∈ radialLineSet F E T, (radialMult F E T ℓ : ℝ)) ≤
      (M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)) * (E.card : ℝ) * (T.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (sum_radialMult_le_mul F E T hTr) (by positivity)).trans_eq
      (by dsimp [μ]; ring)
  have hvar := (Finset.sum_le_sum_of_subset_of_nonneg
    ((radialLineSet_subset_activeLines F E T).trans (activeLines_subset_lines F E T))
    fun _ _ _ ↦ sq_nonneg _).trans (sum_pointCount_sub_mean_sq_lines_le E)
  have htsq : ∑ ℓ ∈ radialLineSet F E T, (radialMult F E T ℓ : ℝ) ^ 2 ≤
      (M : ℝ) * (T.card : ℝ) + ((T.card * (T.card - 1) : ℕ) : ℝ) := by
    have hcast : (∑ ℓ ∈ radialLineSet F E T, (radialMult F E T ℓ : ℝ) ^ 2) ≤
        (∑ y ∈ T, ((radialProjFinset F y E).card : ℝ)) + ((T.card * (T.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast sum_radialMult_sq_le F E T
    linarith [(Finset.sum_le_sum hTr).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])]
  linarith [hsplit, h1, (sum_mul_le_sqrt_mul_sqrt (radialLineSet F E T)
    (fun ℓ ↦ (radialMult F E T ℓ : ℝ)) (fun ℓ ↦ (ℓ.pointCount E : ℝ) - μ)).trans
    (Real.sqrt_le_sqrt (mul_le_mul htsq hvar (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)))]

private theorem sqrt_largeE_mono (M t e q d : ℕ) :
    Real.sqrt (((M : ℝ) * (t : ℝ) + ((t * (t - 1) : ℕ) : ℝ)) * ((qBinom q d 1 : ℝ) * (e : ℝ))) ≤
      Real.sqrt (((M : ℝ) * (t : ℝ) + (t : ℝ) ^ 2) * (e : ℝ) * (qBinom q d 1 : ℝ)) := by
  have hpred : ((t * (t - 1) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
    exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _) : t * (t - 1) ≤ t ^ 2)
  have hnn : 0 ≤ (qBinom q d 1 : ℝ) * (e : ℝ) := by rw [← natCast_qBinom_eq]; positivity
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right
    (by linarith : (M : ℝ) * (t : ℝ) + ((t * (t - 1) : ℕ) : ℝ) ≤
      (M : ℝ) * (t : ℝ) + (t : ℝ) ^ 2) hnn).trans_eq (by ring))

/-- Supercritical upper bound on the radial-multiplicity weighted incidence sum over
`radialLineSet F E (radialExceptionalLe F E M)`. -/
theorem sum_pointCount_mul_radialMult_le_largeE [Fintype V] (E : Finset V) (M : ℕ) :
    ∑ ℓ ∈ radialLineSet F E (radialExceptionalLe F E M),
        (ℓ.pointCount E : ℝ) * (radialMult F E (radialExceptionalLe F E M) ℓ : ℝ) ≤
      (M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)) *
        (E.card : ℝ) * ((radialExceptionalLe F E M).card : ℝ) +
      Real.sqrt (((M : ℝ) * ((radialExceptionalLe F E M).card : ℝ) +
          ((radialExceptionalLe F E M).card : ℝ) ^ 2) *
        (E.card : ℝ) * (qBinom (Fintype.card F) (finrank F V) 1 : ℝ)) := by
  linarith [sum_pointCount_mul_radialMult_le_aux E _ fun y hy ↦
    (mem_radialExceptionalLe_iff F E M y).mp hy,
    sqrt_largeE_mono M (radialExceptionalLe F E M).card E.card (Fintype.card F) (finrank F V)]

/-- Disjoint supercritical upper bound on the literal `activeLines` product sum. -/
theorem sum_pointCount_mul_pointCount_activeLines_le_largeE_of_disjoint [Finite V] {E T : Finset V}
    {M : ℕ} (hd : Disjoint E T) (hT : ∀ y ∈ T, (radialProjFinset F y E).card ≤ M) :
    ∑ ℓ ∈ activeLines F E T, (ℓ.pointCount E : ℝ) * (ℓ.pointCount T : ℝ) ≤
      (M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)) * (E.card : ℝ) * (T.card : ℝ) +
      Real.sqrt (((M : ℝ) * (T.card : ℝ) + (T.card : ℝ) ^ 2) *
        (E.card : ℝ) * (qBinom (Fintype.card F) (finrank F V) 1 : ℝ)) := by
  rw [sum_pointCount_mul_pointCount_activeLines_eq_of_disjoint hd]
  linarith [sum_pointCount_mul_radialMult_le_aux E T hT,
    sqrt_largeE_mono M T.card E.card (Fintype.card F) (finrank F V)]

/-- Counterexample in `(ZMod 3)^2` showing that when `E` and `radialExceptionalLe (ZMod 3) E 1`
overlap, the literal `activeLines` product sum strictly exceeds the supercritical upper bound. -/
theorem counterexample_largeEUpperBound_literal :
    ∃ (E : Finset (Fin 2 → ZMod 3)) (M : ℕ), 1 ≤ M ∧ E.Nonempty ∧
      (let T := radialExceptionalLe (ZMod 3) E M; let d := finrank (ZMod 3) (Fin 2 → ZMod 3)
       (M : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ (1 - (d : ℤ)) * (E.card : ℝ) * (T.card : ℝ) +
         Real.sqrt (((M : ℝ) * (T.card : ℝ) + (T.card : ℝ) ^ 2) * (E.card : ℝ) *
           (qBinom (Fintype.card (ZMod 3)) d 1 : ℝ)) <
       ∑ ℓ ∈ activeLines (ZMod 3) E T, (ℓ.pointCount E : ℝ) * (ℓ.pointCount T : ℝ)) := by
  classical
  let ℓ₀ : AffineSubspace (ZMod 3) (Fin 2 → ZMod 3) := line[ZMod 3, (0 : Fin 2 → ZMod 3), ![1, 0]]
  have hL₀ : ℓ₀.IsLine := isLine_affineSpan_pair fun h ↦ by simpa using congrFun h 0
  let E : Finset (Fin 2 → ZMod 3) := Finset.univ.filter (· ∈ ℓ₀)
  have hE_card : E.card = 3 := by
    simpa [pointCount_def, ZMod.card, E] using pointCount_univ_of_isLine (F := ZMod 3) hL₀
  have hTE : radialExceptionalLe (ZMod 3) E 1 = E := radialExceptionalLe_one_eq_line hL₀
    ((by decide : 2 ≤ 3).trans hE_card.symm.le) fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hdim : finrank (ZMod 3) (Fin 2 → ZMod 3) = 2 := finrank_fin_fun (ZMod 3)
  have hqb : qBinom (Fintype.card (ZMod 3)) (finrank (ZMod 3) (Fin 2 → ZMod 3)) 1 = 4 := by
    rw [ZMod.card, hdim, qBinom_two_eq]
  have hsum_r : ∑ ℓ ∈ activeLines (ZMod 3) E E, (ℓ.pointCount E : ℝ) * (ℓ.pointCount E : ℝ) =
      18 := by
    exact_mod_cast (show ∑ ℓ ∈ activeLines (ZMod 3) E E, ℓ.pointCount E * ℓ.pointCount E = 18 by
      rw [sum_pointCount_mul_activeLines_eq_lines, Finset.sum_congr rfl fun ℓ _ ↦
        (sq (ℓ.pointCount E)).symm, sum_pointCount_sq_lines_eq, hqb, hE_card])
  refine ⟨E, 1, le_rfl, ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    left_mem_affineSpan_pair _ _ _⟩⟩, ?_⟩
  dsimp only; rw [hTE, hsum_r, ← natCast_qBinom_eq, hqb, hdim, ZMod.card, hE_card]; push_cast
  rw [show ((1 : ℝ) * 3 + 3 ^ 2) * 3 * 4 = (12 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- General supercritical exceptional-set bound when `b = M * |F| ^ (1 - finrank F V) ≤ 1` and
`C = (1 - 2 * b + b ^ 2 - a)⁻¹ > 0`. -/
theorem card_radialExceptionalLe_lt_largeE [Fintype V] (hd : 1 ≤ finrank F V)
    {E : Finset V} (hE : E.Nonempty) {M : ℕ} (hM : 1 ≤ M)
    (hb : (M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)) ≤ 1)
    (hC : 0 < (1 - 2 * ((M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ))) +
        ((M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ))) ^ 2 -
        (qBinom (Fintype.card F) (finrank F V) 1 : ℝ) * (E.card : ℝ)⁻¹)⁻¹) :
    ((radialExceptionalLe F E M).card : ℝ) <
      (1 - 2 * ((M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ))) +
          ((M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ))) ^ 2 -
          (qBinom (Fintype.card F) (finrank F V) 1 : ℝ) * (E.card : ℝ)⁻¹)⁻¹ *
        (qBinom (Fintype.card F) (finrank F V) 1 : ℝ) * (M : ℝ) * (E.card : ℝ)⁻¹ := by
  let d := finrank F V; let B : ℝ := (qBinom (Fintype.card F) d 1 : ℝ)
  let a : ℝ := B * (E.card : ℝ)⁻¹; let b : ℝ := (M : ℝ) * (Fintype.card F : ℝ) ^ (1 - (d : ℤ))
  let C : ℝ := (1 - 2 * b + b ^ 2 - a)⁻¹; let T := radialExceptionalLe F E M
  change (T.card : ℝ) < C * B * (M : ℝ) * (E.card : ℝ)⁻¹
  have ⟨hE_pos, hM_pos⟩ : (0 : ℝ) < E.card ∧ (0 : ℝ) < M :=
    ⟨Nat.cast_pos.mpr hE.card_pos, by exact_mod_cast hM⟩
  have hB_ge : (1 : ℝ) ≤ B := by
    dsimp [B]; rw [← natCast_qBinom_eq]; exact_mod_cast one_le_qBinom_of_pos hd
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · rw [hT0, Finset.card_empty, Nat.cast_zero]; positivity
  have haE : a * (E.card : ℝ) = B := by
    dsimp [a]; rw [mul_assoc, inv_mul_cancel₀ hE_pos.ne', mul_one]
  have hE2 : 2 ≤ E.card := by
    have haE_lt := mul_lt_mul_of_pos_right
      (by nlinarith [inv_pos.mp hC, show 0 ≤ b by positivity] : a < 1) hE_pos
    rw [haE, one_mul] at haE_lt; exact Nat.succ_le_of_lt (by exact_mod_cast hB_ge.trans_lt haE_lt)
  have hlow : (E.card : ℝ) * (T.card : ℝ) ≤
      ∑ ℓ ∈ radialLineSet F E T, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) := by
    exact_mod_cast card_mul_le_sum_pointCount_mul_radialMult F hE2 T
  have hup_aux := sum_pointCount_mul_radialMult_le_aux E T fun y hy ↦
    (mem_radialExceptionalLe_iff F E M y).mp hy
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  have hpred_lt : ((T.card * (T.card - 1) : ℕ) : ℝ) < (T.card : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub hTne.card_pos, Nat.cast_one]; nlinarith
  have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right (by linarith :
    (M : ℝ) * T.card + (T.card * (T.card - 1) : ℕ) < M * T.card + T.card ^ 2)
    (by positivity : 0 < B * E.card))
  have hsq : ((1 - b) * (E.card : ℝ) * (T.card : ℝ)) ^ 2 <
      ((M : ℝ) * (T.card : ℝ) + (T.card : ℝ) ^ 2) * (B * (E.card : ℝ)) := by
    have hst : (1 - b) * E.card * T.card < Real.sqrt ((M * T.card + T.card ^ 2) * (B * E.card)) :=
      by dsimp [b, B, d] at hup_aux hsqrt_lt ⊢; linarith
    have hsq0 := mul_self_lt_mul_self
      (mul_nonneg (mul_nonneg (by linarith) hE_pos.le) hT_pos.le) hst
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at hsq0
  have hcancel : (1 - 2 * b + b ^ 2 - a) * (E.card : ℝ) * (T.card : ℝ) < B * (M : ℝ) := by
    have hlin : (1 - 2 * b + b ^ 2 - a) * (E.card : ℝ) ^ 2 * (T.card : ℝ) ^ 2 <
        B * (M : ℝ) * (E.card : ℝ) * (T.card : ℝ) := by
      nlinarith [show (a * E.card) * E.card * (T.card : ℝ) ^ 2 = B * E.card * T.card ^ 2 by
        rw [haE]]
    nlinarith [mul_pos hE_pos hT_pos]
  have hmul := mul_lt_mul_of_pos_left hcancel (mul_pos hC (inv_pos.mpr hE_pos))
  refine (lt_of_eq_of_lt ?_ hmul).trans_eq (by ring)
  calc (T.card : ℝ) = (C * (1 - 2 * b + b ^ 2 - a)) * ((E.card : ℝ)⁻¹ * E.card) * T.card := by
        rw [inv_mul_cancel₀ (inv_pos.mp hC).ne', inv_mul_cancel₀ hE_pos.ne', one_mul, one_mul]
    _ = C * (E.card : ℝ)⁻¹ * ((1 - 2 * b + b ^ 2 - a) * E.card * T.card) := by ring

/-- Counterexample in `(ZMod 2)^2` (`E = Finset.univ`, `M = 10`) showing that the supercritical
exceptional-set bound fails without the hypothesis `b ≤ 1`. -/
theorem counterexample_largeE_without_b_le_one :
    ∃ (E : Finset (Fin 2 → ZMod 2)) (M : ℕ),
      1 ≤ finrank (ZMod 2) (Fin 2 → ZMod 2) ∧ E.Nonempty ∧ 1 ≤ M ∧
      (let d := finrank (ZMod 2) (Fin 2 → ZMod 2)
       let a : ℝ := (qBinom (Fintype.card (ZMod 2)) d 1 : ℝ) * (E.card : ℝ)⁻¹
       let b : ℝ := (M : ℝ) * (Fintype.card (ZMod 2) : ℝ) ^ (1 - (d : ℤ))
       let C : ℝ := (1 - 2 * b + b ^ 2 - a)⁻¹
       0 < C ∧ C * (qBinom (Fintype.card (ZMod 2)) d 1 : ℝ) * (M : ℝ) * (E.card : ℝ)⁻¹ <
         ((radialExceptionalLe (ZMod 2) E M).card : ℝ)) := by
  have hdim : finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := finrank_fin_fun (ZMod 2)
  have hcardE : (Finset.univ : Finset (Fin 2 → ZMod 2)).card = 4 := by decide
  have hqb : qBinom (Fintype.card (ZMod 2)) (finrank (ZMod 2) (Fin 2 → ZMod 2)) 1 = 3 := by
    rw [ZMod.card, hdim, qBinom_two_eq]
  have hT := radialExceptionalLe_univ_of_qBinom_le (F := ZMod 2) (V := Fin 2 → ZMod 2) (M := 10)
    (by rw [hqb]; decide)
  refine ⟨Finset.univ, 10, by rw [hdim]; norm_num, ⟨0, Finset.mem_univ _⟩, by norm_num, ?_⟩
  dsimp only; rw [hT, ← natCast_qBinom_eq, hqb, hdim, ZMod.card, hcardE]; norm_num

/-- Supercritical radial projection exceptional-set bound: if `1 ≤ M`,
`6 * |F| ^ (finrank F V - 1) ≤ |E|`, and `M ≤ 4⁻¹ * |F| ^ (finrank F V - 1)`, then
`#{y ∈ V | |π^y_F(E)| ≤ M} < 12 * |F| ^ (finrank F V - 1) * M * |E|⁻¹`. -/
theorem card_radialExceptionalLe_lt_twelve_mul [Fintype V] {E : Finset V} {M : ℕ} (hM : 1 ≤ M)
    (hE : 6 * (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1) ≤ (E.card : ℝ))
    (hM_le : (M : ℝ) ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1)) :
    ((radialExceptionalLe F E M).card : ℝ) <
      12 * (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1) * (M : ℝ) * (E.card : ℝ)⁻¹ := by
  let q : ℝ := Fintype.card F; let d := finrank F V
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hd : 1 ≤ d := pos_finrank_of_one_le_mul_zpow (by norm_num) (by norm_num)
    ((Nat.one_le_cast.mpr hM).trans hM_le)
  obtain ⟨hqb_lt, hzpow_inv⟩ := qBinom_lt_two_mul_zpow (F := F) (V := V) hd
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE
  let b : ℝ := (M : ℝ) * q ^ (1 - (d : ℤ)); let a : ℝ := (qBinom (Fintype.card F) d 1 : ℝ) *
    (E.card : ℝ)⁻¹
  have hb_le : b ≤ 4⁻¹ := by
    have hm := mul_le_mul_of_nonneg_right hM_le (zpow_nonneg hq_pos.le (1 - (d : ℤ)))
    dsimp [b, q, d] at hm hzpow_inv ⊢
    linarith [show 4⁻¹ * (q ^ ((d : ℤ) - 1) * q ^ (1 - (d : ℤ))) = 4⁻¹ by rw [hzpow_inv, mul_one]]
  have ha_lt : a < 3⁻¹ := (mul_inv_lt_iff₀ hE_pos).mpr (by dsimp [q, d] at hqb_lt ⊢; linarith)
  have hdenom : 11 / 48 < 1 - 2 * b + b ^ 2 - a := by nlinarith [show 0 ≤ b by positivity]
  have hC_lt : (1 - 2 * b + b ^ 2 - a)⁻¹ < 48 / 11 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hB_nn : 0 ≤ (qBinom (Fintype.card F) d 1 : ℝ) := by rw [← natCast_qBinom_eq]; positivity
  refine (card_radialExceptionalLe_lt_largeE hd (Finset.card_pos.mp (Nat.cast_pos.mp hE_pos)) hM
    (by linarith) (inv_pos.mpr (by linarith))).trans_le ?_
  exact ((mul_le_mul_of_nonneg_right (by dsimp [q, d] at hqb_lt ⊢; nlinarith :
    (1 - 2 * b + b ^ 2 - a)⁻¹ * (qBinom (Fintype.card F) d 1 : ℝ) ≤ 12 * q ^ ((d : ℤ) - 1))
    (by positivity : 0 ≤ (M : ℝ) * (E.card : ℝ)⁻¹)).trans_eq' (by ring)).trans_eq (by ring)

/-! ### Subcritical Radial-Incidence and Exceptional-Set Bounds -/

private theorem sum_pointCount_mul_radialMult_lt_largeT_aux [Finite V] (hd : 1 ≤ finrank F V)
    {E T : Finset V} (hE : E.Nonempty) (hTne : T.Nonempty) {M : ℕ}
    (hT : ∀ y ∈ T, (radialProjFinset F y E).card ≤ M)
    (hc : 1 < (1 - (M : ℝ) * (E.card : ℝ)⁻¹) /
      ((E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)))) :
    let q : ℝ := Fintype.card F; let d := finrank F V
    let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
    let c : ℝ := Real.sqrt ((1 - b) / a)
    ∑ ℓ ∈ radialLineSet F E T, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) <
      (b + a * c) * (E.card : ℝ) * (T.card : ℝ) + (1 - c⁻¹)⁻¹ * (E.card : ℝ) *
        Real.sqrt (2 * (qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ)) := by
  classical
  intro q d a b c
  have ⟨hE_pos, hT_pos⟩ : (0 : ℝ) < E.card ∧ (0 : ℝ) < T.card :=
    ⟨Nat.cast_pos.mpr hE.card_pos, Nat.cast_pos.mpr hTne.card_pos⟩
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hc_gt_one : 1 < c := by dsimp [c]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have ⟨hc_pos, h1c_pos⟩ : 0 < c ∧ 0 < 1 - c⁻¹ :=
    ⟨by linarith, by linarith [inv_lt_one_of_one_lt₀ hc_gt_one]⟩
  let Lstar := radialLineSet F E T; let L₁ := Lstar.filter fun ℓ ↦ ℓ.pointCount E = 1
  let Lge2 := Lstar.filter fun ℓ ↦ ℓ.pointCount E ≠ 1
  let thresh : ℝ := c * (T.card : ℝ) * q ^ (1 - (d : ℤ))
  let L₂ := Lge2.filter fun ℓ ↦ (radialMult F E T ℓ : ℝ) ≤ thresh
  let L' := Lge2.filter fun ℓ ↦ ¬((radialMult F E T ℓ : ℝ) ≤ thresh)
  have hpart : ∑ ℓ ∈ Lstar, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) =
      (∑ ℓ ∈ L₁, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ)) +
        (∑ ℓ ∈ L₂, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ)) +
        (∑ ℓ ∈ L', (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Lstar (fun ℓ ↦ ℓ.pointCount E = 1),
      ← Finset.sum_filter_add_sum_filter_not Lge2 (fun ℓ ↦ (radialMult F E T ℓ : ℝ) ≤ thresh),
      add_assoc]
  have hLge2 : ∀ ℓ ∈ Lge2, ℓ.IsLine ∧ 2 ≤ ℓ.pointCount E := fun ℓ hℓ ↦ by
    rcases (mem_activeLines_iff F E T ℓ).mp
      (radialLineSet_subset_activeLines F E T (Finset.mem_filter.mp hℓ).1) with ⟨hLine, h1, _⟩
    have hne1 := (Finset.mem_filter.mp hℓ).2; exact ⟨hLine, by omega⟩
  have hsum_L1 : ∑ ℓ ∈ L₁, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) ≤
      b * (E.card : ℝ) * (T.card : ℝ) := by
    rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2, Nat.cast_one, one_mul]]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ ↦ (radialMult F E T ℓ : ℝ))
      (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _).trans
      ((sum_radialMult_le_mul F E T (M := (M : ℝ)) fun y hy ↦ by
        exact_mod_cast hT y hy).trans_eq ?_)
    dsimp [b]; rw [mul_assoc (M : ℝ), inv_mul_cancel₀ hE_pos.ne', mul_one]
  have hsum_L2 : ∑ ℓ ∈ L₂, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) ≤
      a * c * (E.card : ℝ) * (T.card : ℝ) := by
    have hdet_nat : ∑ ℓ ∈ determinedLines F E, ℓ.pointCount E ≤ E.card ^ 2 :=
      (Finset.sum_le_sum fun ℓ hℓ ↦ Nat.le_mul_of_pos_right _
        (by have := ((mem_determinedLines_iff F E ℓ).mp hℓ).2; omega)).trans
        ((sum_pointCount_mul_sub_one_determinedLines F E).trans_le
          (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    have hdet_r : ∑ ℓ ∈ L₂, (ℓ.pointCount E : ℝ) ≤ (E.card : ℝ) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦
        (mem_determinedLines_iff F E ℓ).mpr (hLge2 ℓ (Finset.mem_filter.mp hℓ).1))
        fun _ _ _ ↦ Nat.cast_nonneg _).trans (by exact_mod_cast hdet_nat)
    calc ∑ ℓ ∈ L₂, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ)
        ≤ ∑ ℓ ∈ L₂, thresh * (ℓ.pointCount E : ℝ) := Finset.sum_le_sum fun ℓ hℓ ↦ by
          linarith [mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hℓ).2
            (Nat.cast_nonneg (ℓ.pointCount E))]
      _ ≤ thresh * (E.card : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hdet_r (by dsimp [thresh]; positivity)
      _ = a * c * (E.card : ℝ) * (T.card : ℝ) := by dsimp [thresh, a]; ring
  have hB_pos : (0 : ℝ) < (qBinom (Fintype.card F) d 1 : ℝ) := by
    rw [← natCast_qBinom_eq]; exact_mod_cast one_le_qBinom_of_pos hd
  have hsum_L' : ∑ ℓ ∈ L', (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) <
      (1 - c⁻¹)⁻¹ * (E.card : ℝ) *
        Real.sqrt (2 * (qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ)) := by
    rcases L'.eq_empty_or_nonempty with hL'0 | hL'ne
    · rw [hL'0, Finset.sum_empty]
      have := Real.sqrt_pos.mpr (show 0 < 2 * (qBinom (Fintype.card F) d 1 : ℝ) * T.card by
        positivity)
      positivity
    have heq_t : ∀ ℓ ∈ L', radialMult F E T ℓ = ℓ.pointCount T := fun ℓ hℓ ↦
      radialMult_eq_pointCount_of_two_le (hLge2 ℓ (Finset.mem_filter.mp hℓ).1).1
        (hLge2 ℓ (Finset.mem_filter.mp hℓ).1).2
    rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [heq_t ℓ hℓ]]
    have hsub_det : L' ⊆ determinedLines F E := fun ℓ hℓ ↦
      (mem_determinedLines_iff F E ℓ).mpr (hLge2 ℓ (Finset.mem_filter.mp hℓ).1)
    have htsq_pos : 0 < ∑ ℓ ∈ L', (ℓ.pointCount T : ℝ) ^ 2 := by
      obtain ⟨ℓ₀, hℓ₀⟩ := hL'ne
      have hnot := (Finset.mem_filter.mp hℓ₀).2; rw [heq_t ℓ₀ hℓ₀] at hnot
      have hth : 0 < thresh := by dsimp [thresh]; positivity
      exact lt_of_lt_of_le (sq_pos_of_pos (by linarith))
        (Finset.single_le_sum (f := fun ℓ ↦ (ℓ.pointCount T : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) hℓ₀)
    have htsq_le : ∑ ℓ ∈ L', (ℓ.pointCount T : ℝ) ^ 2 ≤
        (1 - c⁻¹)⁻¹ ^ 2 * ((qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ)) := by
      have hpt : ∀ ℓ ∈ L', ((1 - c⁻¹) * (ℓ.pointCount T : ℝ)) ^ 2 ≤
          ((ℓ.pointCount T : ℝ) - (T.card : ℝ) * q ^ (1 - (d : ℤ))) ^ 2 := fun ℓ hℓ ↦ by
        have hnot := (Finset.mem_filter.mp hℓ).2; rw [heq_t ℓ hℓ] at hnot
        have hgt : c * ((T.card : ℝ) * q ^ (1 - (d : ℤ))) < (ℓ.pointCount T : ℝ) := by
          dsimp [thresh] at hnot; linarith
        have hcinv := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hc_pos)
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hcinv
        simpa only [sq] using mul_self_le_mul_self (mul_nonneg h1c_pos.le (Nat.cast_nonneg _))
          (by linarith : (1 - c⁻¹) * (ℓ.pointCount T : ℝ) ≤
            (ℓ.pointCount T : ℝ) - (T.card : ℝ) * q ^ (1 - (d : ℤ)))
      have hsub_all : L' ⊆ lines F V := fun ℓ hℓ ↦
        mem_lines_iff.mpr (hLge2 ℓ (Finset.mem_filter.mp hℓ).1).1
      have hsc : (1 - c⁻¹) ^ 2 * ∑ ℓ ∈ L', (ℓ.pointCount T : ℝ) ^ 2 ≤
          (qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm]
        exact (Finset.sum_le_sum hpt).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ ↦ sq_nonneg _).trans
            (sum_pointCount_sub_mean_sq_lines_le T))
      exact (le_of_eq (by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1c_pos.ne', one_pow,
        one_mul])).trans (mul_le_mul_of_nonneg_left hsc (sq_nonneg (1 - c⁻¹)⁻¹))
    have hesq_lt : ∑ ℓ ∈ L', (ℓ.pointCount E : ℝ) ^ 2 < 2 * (E.card : ℝ) ^ 2 := by
      have he_nat : ∑ ℓ ∈ L', ℓ.pointCount E ^ 2 ≤ 2 * (E.card * (E.card - 1)) := by
        refine (Finset.sum_le_sum (g := fun ℓ ↦ 2 * (ℓ.pointCount E * (ℓ.pointCount E - 1)))
          fun ℓ hℓ ↦ ?_).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg hsub_det fun _ _ _ ↦ Nat.zero_le _).trans_eq ?_)
        · have h2 := (hLge2 ℓ (Finset.mem_filter.mp hℓ).1).2
          obtain ⟨k, hk⟩ : ∃ k, ℓ.pointCount E = k + 2 := ⟨ℓ.pointCount E - 2, by omega⟩
          rw [hk, show k + 2 - 1 = k + 1 by omega]; nlinarith
        · rw [← Finset.mul_sum, sum_pointCount_mul_sub_one_determinedLines]
      have he_r : ∑ ℓ ∈ L', (ℓ.pointCount E : ℝ) ^ 2 ≤ 2 * ((E.card : ℝ) * ((E.card : ℝ) - 1)) := by
        rw [← show ((2 * (E.card * (E.card - 1)) : ℕ) : ℝ) = 2 * (E.card * (E.card - 1 : ℝ)) by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hE.card_pos, Nat.cast_ofNat, Nat.cast_one]]
        exact_mod_cast he_nat
      nlinarith
    have hprod_lt : (∑ ℓ ∈ L', (ℓ.pointCount E : ℝ) ^ 2) * (∑ ℓ ∈ L', (ℓ.pointCount T : ℝ) ^ 2) <
        ((1 - c⁻¹)⁻¹ * (E.card : ℝ)) ^ 2 * (2 * (qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ)) :=
      (mul_lt_mul_of_pos_right hesq_lt htsq_pos).trans_le
        ((mul_le_mul_of_nonneg_left htsq_le (by positivity)).trans_eq (by ring))
    have hsqrt_lt := Real.sqrt_lt_sqrt (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hprod_lt
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt_lt
    exact (sum_mul_le_sqrt_mul_sqrt L' _ _).trans_lt hsqrt_lt
  linarith

/-- Strict subcritical radial-multiplicity weighted incidence bound when `1 ≤ finrank F V`,
`E` and `radialExceptionalLe F E M` are nonempty, and `1 < (1 - b) / a`. -/
theorem sum_pointCount_mul_radialMult_lt_largeT [Fintype V] (hd : 1 ≤ finrank F V)
    {E : Finset V} (hE : E.Nonempty) {M : ℕ} (hTne : (radialExceptionalLe F E M).Nonempty)
    (hc : 1 < (1 - (M : ℝ) * (E.card : ℝ)⁻¹) /
      ((E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)))) :
    let q : ℝ := Fintype.card F; let d := finrank F V
    let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
    let c : ℝ := Real.sqrt ((1 - b) / a)
    ∑ ℓ ∈ radialLineSet F E (radialExceptionalLe F E M),
        (ℓ.pointCount E : ℝ) * (radialMult F E (radialExceptionalLe F E M) ℓ : ℝ) <
      (b + a * c) * (E.card : ℝ) * ((radialExceptionalLe F E M).card : ℝ) +
        (1 - c⁻¹)⁻¹ * (E.card : ℝ) * Real.sqrt (2 * (qBinom (Fintype.card F) d 1 : ℝ) *
          ((radialExceptionalLe F E M).card : ℝ)) :=
  sum_pointCount_mul_radialMult_lt_largeT_aux hd hE hTne
    (fun y hy ↦ (mem_radialExceptionalLe_iff F E M y).mp hy) hc

/-- Non-strict subcritical radial-multiplicity weighted incidence bound for all `M`. -/
theorem sum_pointCount_mul_radialMult_le_largeT [Fintype V] (hd : 1 ≤ finrank F V)
    {E : Finset V} (hE : E.Nonempty) {M : ℕ}
    (hc : 1 < (1 - (M : ℝ) * (E.card : ℝ)⁻¹) /
      ((E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)))) :
    let q : ℝ := Fintype.card F; let d := finrank F V
    let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
    let c : ℝ := Real.sqrt ((1 - b) / a)
    ∑ ℓ ∈ radialLineSet F E (radialExceptionalLe F E M),
        (ℓ.pointCount E : ℝ) * (radialMult F E (radialExceptionalLe F E M) ℓ : ℝ) ≤
      (b + a * c) * (E.card : ℝ) * ((radialExceptionalLe F E M).card : ℝ) +
        (1 - c⁻¹)⁻¹ * (E.card : ℝ) * Real.sqrt (2 * (qBinom (Fintype.card F) d 1 : ℝ) *
          ((radialExceptionalLe F E M).card : ℝ)) := by
  intro q d a b c; rcases (radialExceptionalLe F E M).eq_empty_or_nonempty with h0 | hne
  · classical
    rw [show radialLineSet F E (radialExceptionalLe F E M) = ∅ by
      rw [radialLineSet_def, h0, Finset.biUnion_empty], h0]; simp
  · exact (sum_pointCount_mul_radialMult_lt_largeT hd hE hne hc).le

/-- Disjoint strict subcritical upper bound on the literal `activeLines` product sum. -/
theorem sum_pointCount_mul_pointCount_activeLines_lt_largeT_of_disjoint [Finite V]
    (hd : 1 ≤ finrank F V) {E T : Finset V} (hE : E.Nonempty) (hTne : T.Nonempty) {M : ℕ}
    (hdisj : Disjoint E T) (hT : ∀ y ∈ T, (radialProjFinset F y E).card ≤ M)
    (hc : 1 < (1 - (M : ℝ) * (E.card : ℝ)⁻¹) /
      ((E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)))) :
    let q : ℝ := Fintype.card F; let d := finrank F V
    let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
    let c : ℝ := Real.sqrt ((1 - b) / a)
    ∑ ℓ ∈ activeLines F E T, (ℓ.pointCount E : ℝ) * (ℓ.pointCount T : ℝ) <
      (b + a * c) * (E.card : ℝ) * (T.card : ℝ) + (1 - c⁻¹)⁻¹ * (E.card : ℝ) *
        Real.sqrt (2 * (qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ)) := by
  intro q d a b c; rw [sum_pointCount_mul_pointCount_activeLines_eq_of_disjoint hdisj]
  exact sum_pointCount_mul_radialMult_lt_largeT_aux hd hE hTne hT hc

private theorem largeT_pair_ineq {q : ℝ} (hq : 2500 ≤ q) :
    let c : ℝ := Real.sqrt (q / 4)
    ((1 : ℝ) * 2⁻¹ + 2 * q⁻¹ * c) * 2 * q +
      (1 - c⁻¹)⁻¹ * 2 * Real.sqrt (2 * (q + 1) * q) < 4 * q := by
  intro c; have hq0 : q ≠ 0 := by linarith
  have hc_ge : 25 ≤ c := by dsimp [c]; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hcinv : c⁻¹ ≤ 1 / 25 := by rw [one_div]; exact inv_anti₀ (by norm_num) hc_ge
  have h1c_inv : (1 - c⁻¹)⁻¹ ≤ 25 / 24 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4c : 4 * c ≤ (1 / 25) * q := by
    have hsq : (4 * c) ^ 2 ≤ ((1 / 25) * q) ^ 2 := by
      rw [mul_pow]; dsimp [c]; rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (q / 4)]
  have hterm1 : (1 * 2⁻¹ + 2 * q⁻¹ * c) * 2 * q ≤ (26 / 25) * q := by
    linarith [show (1 * 2⁻¹ + 2 * q⁻¹ * c) * 2 * q = q + 4 * c by field_simp [hq0]; ring]
  have hrad_lt : Real.sqrt (2 * (q + 1) * q) < (71 / 50) * q := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have h1c_pos : 0 < (1 - c⁻¹)⁻¹ := inv_pos.mpr (by linarith)
  nlinarith [Real.sqrt_nonneg (2 * (q + 1) * q)]

private theorem pair_activeLines_stats :
    ∃ E : Finset (Fin 2 → F), E.card = 2 ∧ (radialExceptionalLe F E 1).card = Fintype.card F ∧
      ∑ ℓ ∈ activeLines F E (radialExceptionalLe F E 1),
        ℓ.pointCount E * ℓ.pointCount (radialExceptionalLe F E 1) = 4 * Fintype.card F := by
  classical
  let x₀ : Fin 2 → F := ![0, 0]; let x₁ : Fin 2 → F := ![1, 0]
  have hne : x₀ ≠ x₁ := fun h ↦ zero_ne_one (congrFun h 0)
  let ℓ₀ : AffineSubspace F (Fin 2 → F) := line[F, x₀, x₁]
  have hL₀ : ℓ₀.IsLine := isLine_affineSpan_pair hne
  let E : Finset (Fin 2 → F) := {x₀, x₁}; let T₀ : Finset (Fin 2 → F) := Finset.univ.filter (· ∈ ℓ₀)
  have hE_card : E.card = 2 := Finset.card_pair hne
  have hE_sub : ∀ x ∈ E, x ∈ ℓ₀ := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx₁
    · exact left_mem_affineSpan_pair _ _ _
    · rw [Finset.mem_singleton.mp hx₁]; exact right_mem_affineSpan_pair _ _ _
  have hT_eq : radialExceptionalLe F E 1 = T₀ :=
    radialExceptionalLe_one_eq_line hL₀ hE_card.symm.le hE_sub
  have hT_card : T₀.card = Fintype.card F := by
    simpa [pointCount_def, T₀] using pointCount_univ_of_isLine (F := F) hL₀
  refine ⟨E, hE_card, by rw [hT_eq, hT_card], ?_⟩
  rw [hT_eq, sum_pointCount_mul_activeLines_eq_lines]
  have hℓ₀_mem : ℓ₀ ∈ lines F (Fin 2 → F) := mem_lines_iff.mpr hL₀
  have he₀ : ℓ₀.pointCount E = 2 := by
    rw [pointCount_def, Finset.filter_eq_self.mpr hE_sub, hE_card]
  have ht₀ : ℓ₀.pointCount T₀ = Fintype.card F := by
    rw [pointCount_def, Finset.filter_eq_self.mpr fun _ hx ↦ (Finset.mem_filter.mp hx).2, hT_card]
  have herase : ∀ ℓ ∈ (lines F (Fin 2 → F)).erase ℓ₀,
      ℓ.pointCount E * ℓ.pointCount T₀ = ℓ.pointCount E := fun ℓ hℓ ↦ by
    have hLine := mem_lines_iff.mp (Finset.mem_erase.mp hℓ).2
    rcases Nat.eq_zero_or_pos (ℓ.pointCount E) with h0 | hpos
    · simp [h0]
    · rw [pointCount_def] at hpos; obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_filter.mp hx with ⟨hxE, hxℓ⟩
      have hsing : T₀.filter (· ∈ ℓ) ⊆ {x} := fun y hy ↦ Finset.mem_singleton.mpr
        (subsingleton_inter_of_isLine_ne hLine hL₀ (Finset.mem_erase.mp hℓ).1
          ⟨(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩
          ⟨hxℓ, hE_sub x hxE⟩)
      rw [show ℓ.pointCount T₀ = 1 by
          rw [pointCount_def]
          exact le_antisymm ((Finset.card_le_card hsing).trans (by simp))
            (Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_sub x hxE⟩, hxℓ⟩⟩), mul_one]
  have hsp := (Finset.add_sum_erase (lines F (Fin 2 → F))
    (fun ℓ ↦ ℓ.pointCount E * ℓ.pointCount T₀) hℓ₀_mem).symm
  have hse := Finset.add_sum_erase (lines F (Fin 2 → F)) (fun ℓ ↦ ℓ.pointCount E) hℓ₀_mem
  rw [sum_pointCount_lines, finrank_fin_fun F, qBinom_two_eq, hE_card, he₀] at hse
  rw [hsp, Finset.sum_congr rfl herase, he₀, ht₀]; linarith

/-- Counterexample in `(ZMod 2503)^2` (`E` a two-point set, `M = 1`) showing that when `E` and
`radialExceptionalLe (ZMod 2503) E 1` overlap, the literal `activeLines` product sum strictly
exceeds the subcritical upper bound. -/
theorem counterexample_largeTUpperBound_literal :
    ∃ (E : Finset (Fin 2 → ZMod 2503)) (M : ℕ),
      1 ≤ finrank (ZMod 2503) (Fin 2 → ZMod 2503) ∧ E.Nonempty ∧ 1 ≤ M ∧
      (radialExceptionalLe (ZMod 2503) E M).Nonempty ∧
      1 < (1 - (M : ℝ) * (E.card : ℝ)⁻¹) / ((E.card : ℝ) * (Fintype.card (ZMod 2503) : ℝ) ^
        (1 - (finrank (ZMod 2503) (Fin 2 → ZMod 2503) : ℤ))) ∧
      (let q : ℝ := Fintype.card (ZMod 2503); let T := radialExceptionalLe (ZMod 2503) E M
       let d := finrank (ZMod 2503) (Fin 2 → ZMod 2503)
       let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
       let c : ℝ := Real.sqrt ((1 - b) / a)
       (b + a * c) * (E.card : ℝ) * (T.card : ℝ) +
         (1 - c⁻¹)⁻¹ * (E.card : ℝ) * Real.sqrt (2 * (qBinom (Fintype.card (ZMod 2503)) d 1 : ℝ) *
           (T.card : ℝ)) <
       ∑ ℓ ∈ activeLines (ZMod 2503) E T, (ℓ.pointCount E : ℝ) * (ℓ.pointCount T : ℝ)) := by
  obtain ⟨E, hE_card, hT_card, hsum_nat⟩ := pair_activeLines_stats (F := ZMod 2503)
  have hdim : finrank (ZMod 2503) (Fin 2 → ZMod 2503) = 2 := finrank_fin_fun (ZMod 2503)
  rw [ZMod.card] at hT_card hsum_nat
  have hsum_r : ∑ ℓ ∈ activeLines (ZMod 2503) E (radialExceptionalLe (ZMod 2503) E 1),
      (ℓ.pointCount E : ℝ) * (ℓ.pointCount (radialExceptionalLe (ZMod 2503) E 1) : ℝ) =
      4 * (2503 : ℝ) := by exact_mod_cast hsum_nat
  have hqbr : (qBinom (Fintype.card (ZMod 2503)) (finrank (ZMod 2503) (Fin 2 → ZMod 2503)) 1 : ℝ) =
      (2503 : ℝ) + 1 := by rw [← natCast_qBinom_eq, ZMod.card, hdim, qBinom_two_eq]; norm_num
  refine ⟨E, 1, by rw [hdim]; norm_num, Finset.card_pos.mp (by omega), le_rfl,
    Finset.card_pos.mp (by omega), by rw [hdim, ZMod.card, hE_card]; norm_num, ?_⟩
  dsimp only; rw [hsum_r, hqbr, hdim, ZMod.card, hE_card, hT_card,
    show (1 : ℤ) - (2 : ℕ) = -1 by rfl, zpow_neg_one]; push_cast
  rw [show (1 - 1 * (2 : ℝ)⁻¹) / (2 * (2503 : ℝ)⁻¹) = (2503 : ℝ) / 4 by norm_num]
  exact largeT_pair_ineq (by norm_num)

/-- General subcritical exceptional-set bound when `b < 1` and `0 < 1 - b - a * c`. -/
theorem card_radialExceptionalLe_lt_largeT [Fintype V] (hd : 1 ≤ finrank F V)
    {E : Finset V} (hE : E.Nonempty) {M : ℕ} (hM : 1 ≤ M) (hb : (M : ℝ) * (E.card : ℝ)⁻¹ < 1)
    (hdenom : 0 < 1 - (M : ℝ) * (E.card : ℝ)⁻¹ -
      (E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ)) *
        Real.sqrt ((1 - (M : ℝ) * (E.card : ℝ)⁻¹) /
          ((E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (finrank F V : ℤ))))) :
    let q : ℝ := Fintype.card F; let d := finrank F V
    let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
    let c : ℝ := Real.sqrt ((1 - b) / a)
    ((radialExceptionalLe F E M).card : ℝ) <
      2 * (1 - b - a * c) ^ (-2 : ℝ) * (1 - c⁻¹) ^ (-2 : ℝ) *
        (qBinom (Fintype.card F) d 1 : ℝ) := by
  intro q d a b c; let T := radialExceptionalLe F E M
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have ⟨ha_pos, h1b_pos⟩ : 0 < a ∧ 0 < 1 - b := ⟨by dsimp [a]; positivity, by linarith⟩
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos h1b_pos ha_pos)
  have hac2 : a * c ^ 2 = 1 - b := by
    dsimp [c]; rw [Real.sq_sqrt (div_nonneg h1b_pos.le ha_pos.le), mul_div_cancel₀ _ ha_pos.ne']
  have hc_gt_one : 1 < c := by
    have hprod : 0 < a * c := mul_pos ha_pos hc_pos
    nlinarith [show a * c * (c - 1) = 1 - b - a * c by linear_combination hac2]
  have hc_arg : 1 < (1 - b) / a := by
    have hsq : 1 ^ 2 < c ^ 2 := sq_lt_sq' (by linarith) hc_gt_one
    dsimp [c] at hsq; rwa [Real.sq_sqrt (div_nonneg h1b_pos.le ha_pos.le), one_pow] at hsq
  have h1c_pos : 0 < 1 - c⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hc_gt_one]
  have hB_pos : (0 : ℝ) < (qBinom (Fintype.card F) d 1 : ℝ) := by
    rw [← natCast_qBinom_eq]; exact_mod_cast one_le_qBinom_of_pos hd
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · change (T.card : ℝ) < _
    rw [hT0, Finset.card_empty, Nat.cast_zero, rpow_neg_two, rpow_neg_two]; positivity
  have hE2 : 2 ≤ E.card := by
    have hm := mul_lt_mul_of_pos_right hb hE_pos
    rw [mul_assoc, inv_mul_cancel₀ hE_pos.ne', mul_one, one_mul] at hm
    exact Nat.succ_le_of_lt (by exact_mod_cast lt_of_le_of_lt (Nat.one_le_cast.mpr hM) hm)
  have hlow : (E.card : ℝ) * (T.card : ℝ) ≤
      ∑ ℓ ∈ radialLineSet F E T, (ℓ.pointCount E : ℝ) * (radialMult F E T ℓ : ℝ) := by
    exact_mod_cast card_mul_le_sum_pointCount_mul_radialMult F hE2 T
  have hup := sum_pointCount_mul_radialMult_lt_largeT hd hE hTne hc_arg
  change (T.card : ℝ) < _; have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  have hcancelE := lt_of_mul_lt_mul_left (by linarith [hlow, hup] :
    (E.card : ℝ) * ((1 - b - a * c) * T.card) < E.card * ((1 - c⁻¹)⁻¹ *
      Real.sqrt (2 * (qBinom (Fintype.card F) d 1 : ℝ) * T.card))) hE_pos.le
  have hsq : ((1 - b - a * c) * (T.card : ℝ)) ^ 2 <
      (1 - c⁻¹)⁻¹ ^ 2 * (2 * (qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ)) := by
    have hm := mul_self_lt_mul_self (mul_nonneg hdenom.le hT_pos.le) hcancelE
    calc ((1 - b - a * c) * (T.card : ℝ)) ^ 2
        = ((1 - b - a * c) * (T.card : ℝ)) * ((1 - b - a * c) * (T.card : ℝ)) := sq _
      _ < _ := hm
      _ = (1 - c⁻¹)⁻¹ ^ 2 *
            Real.sqrt (2 * (qBinom (Fintype.card F) d 1 : ℝ) * (T.card : ℝ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  have hcancelT : (1 - b - a * c) ^ 2 * (T.card : ℝ) <
      2 * ((1 - c⁻¹) ^ 2)⁻¹ * (qBinom (Fintype.card F) d 1 : ℝ) := by rw [inv_pow] at hsq; nlinarith
  rw [rpow_neg_two, rpow_neg_two, ← inv_mul_cancel_left₀ (sq_pos_of_pos hdenom).ne' (T.card : ℝ)]
  exact (mul_lt_mul_of_pos_left hcancelT (inv_pos.mpr (sq_pos_of_pos hdenom))).trans_eq (by ring)

private theorem largeT_ce_ineq :
    let c₀ : ℝ := Real.sqrt ((1 - 12 * 121⁻¹) / (121 * (11 : ℝ)⁻¹))
    2 * (1 - 12 * (121 : ℝ)⁻¹ - 121 * (11 : ℝ)⁻¹ * c₀) ^ (-2 : ℝ) *
      (1 - c₀⁻¹) ^ (-2 : ℝ) * 12 < 121 := by
  intro c₀; have hc_eq : (1 - 12 * (121 : ℝ)⁻¹) / (121 * (11 : ℝ)⁻¹) = 109 / 1331 := by norm_num
  have hc_gt : 10 / 37 < c₀ := by dsimp [c₀]; rw [hc_eq, Real.lt_sqrt (by norm_num)]; norm_num
  have hc_lt : c₀ < 1 / 3 := by dsimp [c₀]; rw [hc_eq, Real.sqrt_lt' (by norm_num)]; norm_num
  have hcinv_gt : 3 < c₀⁻¹ := by
    have h := inv_strictAnti₀ (by linarith) hc_lt; norm_num at h; exact h
  obtain ⟨h1n, h1le⟩ := rpow_neg_two_le (c := 2) (by norm_num)
    (by nlinarith : (2 : ℝ) ^ 2 ≤ (1 - 12 * 121⁻¹ - 121 * 11⁻¹ * c₀) ^ 2)
    (by norm_num : ((2 : ℝ) ^ 2)⁻¹ = 1 / 4)
  obtain ⟨h2n, h2le⟩ := rpow_neg_two_le (c := 2) (by norm_num)
    (by nlinarith : (2 : ℝ) ^ 2 ≤ (1 - c₀⁻¹) ^ 2) (by norm_num : ((2 : ℝ) ^ 2)⁻¹ = 1 / 4)
  nlinarith

/-- Counterexample in `(ZMod 11)^2` (`E = Finset.univ`, `M = 12`) showing that the subcritical
exceptional-set bound fails without `0 < 1 - b - a * c`. -/
theorem counterexample_largeT_without_pos_denom :
    ∃ (E : Finset (Fin 2 → ZMod 11)) (M : ℕ),
      1 ≤ finrank (ZMod 11) (Fin 2 → ZMod 11) ∧ E.Nonempty ∧ 1 ≤ M ∧
      (M : ℝ) * (E.card : ℝ)⁻¹ < 1 ∧
      (let q : ℝ := Fintype.card (ZMod 11); let d := finrank (ZMod 11) (Fin 2 → ZMod 11)
       let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
       let c : ℝ := Real.sqrt ((1 - b) / a)
       2 * (1 - b - a * c) ^ (-2 : ℝ) * (1 - c⁻¹) ^ (-2 : ℝ) *
         (qBinom (Fintype.card (ZMod 11)) d 1 : ℝ) <
       ((radialExceptionalLe (ZMod 11) E M).card : ℝ)) := by
  have hdim : finrank (ZMod 11) (Fin 2 → ZMod 11) = 2 := finrank_fin_fun (ZMod 11)
  have hcardE : (Finset.univ : Finset (Fin 2 → ZMod 11)).card = 121 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hqb : qBinom (Fintype.card (ZMod 11)) (finrank (ZMod 11) (Fin 2 → ZMod 11)) 1 = 12 := by
    rw [ZMod.card, hdim, qBinom_two_eq]
  have hT := radialExceptionalLe_univ_of_qBinom_le (F := ZMod 11) (V := Fin 2 → ZMod 11) (M := 12)
    hqb.le
  refine ⟨Finset.univ, 12, by rw [hdim]; norm_num, ⟨0, Finset.mem_univ _⟩, by norm_num,
    by rw [hcardE]; norm_num, ?_⟩
  dsimp only; rw [hT, ← natCast_qBinom_eq, hqb, hdim, ZMod.card, hcardE,
    show (1 : ℤ) - (2 : ℕ) = -1 by rfl, zpow_neg_one]; push_cast; exact largeT_ce_ineq

/-- Subcritical radial projection exceptional-set bound for every nonempty `E : Finset V` with
`|E| ≤ 100⁻¹ * |F| ^ (finrank F V - 1)`. -/
theorem card_radialExceptionalLe_tenth_lt_eight_mul [Fintype V] {E : Finset V} (hEne : E.Nonempty)
    (hE : (E.card : ℝ) ≤ 100⁻¹ * (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1)) :
    ((radialExceptionalLe F E ⌊10⁻¹ * (E.card : ℝ)⌋₊).card : ℝ) <
      8 * (Fintype.card F : ℝ) ^ ((finrank F V : ℤ) - 1) := by
  let q : ℝ := Fintype.card F; let d := finrank F V
  have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by linarith
  have hd : 1 ≤ d := pos_finrank_of_one_le_mul_zpow (by norm_num) (by norm_num)
    ((Nat.one_le_cast.mpr hEne.card_pos).trans hE)
  obtain ⟨hqb_lt, hzpow_inv⟩ := qBinom_lt_two_mul_zpow (F := F) (V := V) hd
  by_cases hlt10 : E.card < 10
  · rw [Nat.floor_eq_zero.mpr (by
      have : (E.card : ℝ) ≤ 9 := by exact_mod_cast (by omega : E.card ≤ 9)
      linarith)]
    classical
    obtain ⟨x₀, hx₀⟩ := hEne
    have hsub : radialExceptionalLe F E 0 ⊆ {x₀} := fun y hy ↦ by
      rw [mem_radialExceptionalLe_iff, Nat.le_zero, Finset.card_eq_zero] at hy; by_contra hyx
      have hmem : line[F, y, x₀] ∈ radialProjFinset F y E := by
        rw [radialProjFinset_def]; exact Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨(Finset.notMem_singleton.mp hyx).symm, hx₀⟩)
      exact Finset.notMem_empty _ (hy ▸ hmem)
    have hle1 : ((radialExceptionalLe F E 0).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hpow1 : 1 ≤ q ^ ((d : ℤ) - 1) := by
      rw [show q ^ ((d : ℤ) - 1) = q ^ (d - 1) by
        rw [← zpow_natCast, Nat.cast_sub hd, Nat.cast_one]]
      exact one_le_pow₀ (by linarith)
    linarith
  · push Not at hlt10; let M := ⌊10⁻¹ * (E.card : ℝ)⌋₊
    have hE10 : (10 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hlt10
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := by linarith
    have ⟨hM1, hM_le⟩ : 1 ≤ M ∧ (M : ℝ) ≤ 10⁻¹ * E.card :=
      ⟨Nat.le_floor (by linarith), Nat.floor_le (by positivity)⟩
    let a : ℝ := (E.card : ℝ) * q ^ (1 - (d : ℤ)); let b : ℝ := (M : ℝ) * (E.card : ℝ)⁻¹
    let c : ℝ := Real.sqrt ((1 - b) / a)
    have hb_le : b ≤ 10⁻¹ := (mul_inv_le_iff₀ hE_pos).mpr (by linarith)
    have ha_le : a ≤ 100⁻¹ := by
      have hm := mul_le_mul_of_nonneg_right hE (zpow_nonneg hq_pos.le (1 - (d : ℤ)))
      dsimp [a, q, d] at hm hzpow_inv ⊢
      linarith [show 100⁻¹ * (q ^ ((d : ℤ) - 1) * q ^ (1 - (d : ℤ))) = 100⁻¹ by
        rw [hzpow_inv, mul_one]]
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hac_le : a * c ≤ 10⁻¹ := by
      have hac_sq : (a * c) ^ 2 ≤ (10⁻¹ : ℝ) ^ 2 := by
        rw [mul_pow]; dsimp [c]; rw [Real.sq_sqrt (div_nonneg (by linarith) ha_pos.le),
          show a ^ 2 * ((1 - b) / a) = a * (1 - b) by
            rw [sq, mul_assoc, mul_div_cancel₀ _ ha_pos.ne']]
        nlinarith [show 0 ≤ b by dsimp [b]; positivity]
      nlinarith [Real.sqrt_nonneg ((1 - b) / a)]
    have hc_gt9 : 9 < c := by
      dsimp [c]; rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ ha_pos]; linarith
    have h1c_ge : 8 / 9 ≤ 1 - c⁻¹ := by linarith [inv_strictAnti₀ (by norm_num) hc_gt9]
    obtain ⟨hr1_nn, hr1⟩ := rpow_neg_two_le (c := 4 / 5) (by norm_num)
      (by nlinarith : (4 / 5 : ℝ) ^ 2 ≤ (1 - b - a * c) ^ 2)
      (by norm_num : ((4 / 5 : ℝ) ^ 2)⁻¹ = 25 / 16)
    obtain ⟨hr2_nn, hr2⟩ := rpow_neg_two_le (c := 8 / 9) (by norm_num)
      (by nlinarith : (8 / 9 : ℝ) ^ 2 ≤ (1 - c⁻¹) ^ 2)
      (by norm_num : ((8 / 9 : ℝ) ^ 2)⁻¹ = 81 / 64)
    have hB_pos : 0 < (qBinom (Fintype.card F) d 1 : ℝ) := by
      rw [← natCast_qBinom_eq]; exact_mod_cast one_le_qBinom_of_pos hd
    refine (card_radialExceptionalLe_lt_largeT hd hEne hM1 (by linarith) (by linarith)).trans ?_
    change 2 * (1 - b - a * c) ^ (-2 : ℝ) * (1 - c⁻¹) ^ (-2 : ℝ) *
        (qBinom (Fintype.card F) d 1 : ℝ) < 8 * q ^ ((d : ℤ) - 1)
    dsimp [q, d] at hqb_lt ⊢
    nlinarith [show 2 * (1 - b - a * c) ^ (-2 : ℝ) * (1 - c⁻¹) ^ (-2 : ℝ) ≤ 2025 / 512 by nlinarith]

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness in `(ZMod 7)^2` for
`card_radialExceptionalLe_lt_twelve_mul`. -/
theorem exists_witness_largeESC :
    ∃ (E : Finset (Fin 2 → ZMod 7)) (M : ℕ), 1 ≤ M ∧
      (let d := finrank (ZMod 7) (Fin 2 → ZMod 7)
       6 * (Fintype.card (ZMod 7) : ℝ) ^ ((d : ℤ) - 1) ≤ (E.card : ℝ) ∧
       (M : ℝ) ≤ 4⁻¹ * (Fintype.card (ZMod 7) : ℝ) ^ ((d : ℤ) - 1) ∧
       ((radialExceptionalLe (ZMod 7) E M).card : ℝ) <
         12 * (Fintype.card (ZMod 7) : ℝ) ^ ((d : ℤ) - 1) * (M : ℝ) * (E.card : ℝ)⁻¹) := by
  let E : Finset (Fin 2 → ZMod 7) := Finset.univ
  have hdim : finrank (ZMod 7) (Fin 2 → ZMod 7) = 2 := finrank_fin_fun (ZMod 7)
  have hcard : E.card = 49 := by decide
  have h1 : 6 * (Fintype.card (ZMod 7) : ℝ) ^ ((finrank (ZMod 7) (Fin 2 → ZMod 7) : ℤ) - 1) ≤
      (E.card : ℝ) := by rw [ZMod.card, hdim, hcard]; norm_num
  have h2 : ((1 : ℕ) : ℝ) ≤ 4⁻¹ * (Fintype.card (ZMod 7) : ℝ) ^
      ((finrank (ZMod 7) (Fin 2 → ZMod 7) : ℤ) - 1) := by rw [ZMod.card, hdim]; norm_num
  exact ⟨E, 1, le_rfl, h1, h2, card_radialExceptionalLe_lt_twelve_mul le_rfl h1 h2⟩

/-- Concrete intended-domain witness in `(ZMod 11)^4` with `10 ≤ |E|` for
`card_radialExceptionalLe_tenth_lt_eight_mul`. -/
theorem exists_witness_largeTSC :
    ∃ E : Finset (Fin 4 → ZMod 11), E.Nonempty ∧ 10 ≤ E.card ∧
      (let d := finrank (ZMod 11) (Fin 4 → ZMod 11)
       (E.card : ℝ) ≤ 100⁻¹ * (Fintype.card (ZMod 11) : ℝ) ^ ((d : ℤ) - 1) ∧
       ((radialExceptionalLe (ZMod 11) E ⌊10⁻¹ * (E.card : ℝ)⌋₊).card : ℝ) <
         8 * (Fintype.card (ZMod 11) : ℝ) ^ ((d : ℤ) - 1)) := by
  let f : ZMod 11 ↪ (Fin 4 → ZMod 11) :=
    ⟨fun a ↦ ![a, 0, 0, 0], fun a b h ↦ by simpa using congrFun h 0⟩
  let E : Finset (Fin 4 → ZMod 11) := Finset.univ.map f
  have hcard : E.card = 11 := by rw [Finset.card_map, Finset.card_univ, ZMod.card]
  have hne : E.Nonempty := Finset.card_pos.mp ((by decide : 0 < 11).trans_eq hcard.symm)
  have hdim : finrank (ZMod 11) (Fin 4 → ZMod 11) = 4 := finrank_fin_fun (ZMod 11)
  have hle : (E.card : ℝ) ≤ 100⁻¹ * (Fintype.card (ZMod 11) : ℝ) ^
      ((finrank (ZMod 11) (Fin 4 → ZMod 11) : ℤ) - 1) := by rw [hcard, ZMod.card, hdim]; norm_num
  exact ⟨E, hne, (by decide : 10 ≤ 11).trans_eq hcard.symm, hle,
    card_radialExceptionalLe_tenth_lt_eight_mul hne hle⟩

end Papers.arxiv_2205_07431
