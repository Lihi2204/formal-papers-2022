module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kannan Soundararajan, "The work of James
   Maynard", arXiv:2207.03463 (v1), https://arxiv.org/abs/2207.03463. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hardy–Littlewood Singular Series, Admissible Integer Tuples, and Local Obstructions

This module formalizes the Hardy–Littlewood singular series $\mathfrak{S}(\mathcal{H})$, residue
occupancy counts $\nu(\mathcal{H}, p)$, admissible finite integer tuples, factorial-multiple
admissible tuples, the twin-prime singular series constant $\mathfrak{S}(\{0, 2\})$, and local
divisibility obstructions under standard Lean axioms:

* **Residue occupancy (`residueOccupancy`)**: for a finite integer set
  $\mathcal{H} \subset \mathbb{Z}$ and $p \in \mathbb{N}$, the count $\nu(\mathcal{H}, p)$ of
  distinct residue classes occupied by $\mathcal{H}$ modulo $p$, its identification with the image
  cardinality in $\mathrm{ZMod}\,p$, cardinality and modulus bounds, additive translation
  invariance, compatibility with `Finset ℕ` embeddings, and the exact evaluation
  $\nu(\mathcal{H}, p) = |\mathcal{H}|$ whenever $p > \max_{h_1, h_2 \in \mathcal{H}} |h_1 - h_2|$.
* **Singular series Euler product (`singularSeriesLocalFactor`, `singularSeries`)**: local prime
  factors $(1 - \nu(\mathcal{H}, p) / p)(1 - 1 / p)^{-|\mathcal{H}|}$, nonnegativity and local
  vanishing/positivity criteria at primes, quadratic tail bound $O(p^{-2})$ via an elementary
  binomial-linear comparison, unconditional summability of
  $\sum_p \|\text{localFactor}(\mathcal{H}, p) - 1\|$, unconditional `Multipliable` / `HasProd`
  convergence of the Euler product over `Nat.Primes`, nonnegativity, translation invariance, and
  benchmark evaluations on $\emptyset$ and singletons.
* **Admissibility dichotomy and `Finset ℕ` shift bridges (`IsAdmissibleIntTuple`)**:
  characterization
  $\mathfrak{S}(\mathcal{H}) = 0 \iff \exists p\text{ prime},\,\nu(\mathcal{H}, p) = p$ and
  $\mathfrak{S}(\mathcal{H}) > 0 \iff \text{IsAdmissibleIntTuple}\,\mathcal{H}$, computable
  decidability over `Finset.Icc 2 H.card`, subset heredity, and order-preserving shift bridges to
  `Finset.IsPrimeAdmissible` via `Int.toNat`.
* **Twin-prime constant, factorial tuples, and local congruence obstructions**: positivity and
  odd-prime Euler product decomposition
  $\mathfrak{S}(\{0, 2\}) = 2 \prod_{p \ge 3} (1 - 2/p)(1 - 1/p)^{-2}$, admissibility and singular
  series positivity of $\{k!, 2 \cdot k!, \ldots, k \cdot k!\}$ for every $k \in \mathbb{N}$,
  finiteness of $\{n \in \mathbb{Z} : \forall h \in \mathcal{H},\, n + h \in \text{Int.primeSet}\}$
  whenever $\mathfrak{S}(\mathcal{H}) = 0$, and the explicit obstructed prime configurations
  $\{0, 1\}$ (unique witness $n = 2$) and $\{0, 2, 4\}$ (unique witness $n = 3$).

## Main declarations

* `Papers.arxiv_2207_03463.residueOccupancy`,
  `Papers.arxiv_2207_03463.residueOccupancy_eq_card_zmod`,
  `Papers.arxiv_2207_03463.residueOccupancy_image_add_right`,
  `Papers.arxiv_2207_03463.residueOccupancy_image_natCast`,
  `Papers.arxiv_2207_03463.residueOccupancy_eq_card_of_forall_natAbs_sub_lt`: residue occupancy
  $\nu(\mathcal{H}, p)$, `ZMod` and `ℕ` bridges, translation invariance, and large-prime value.
* `Papers.arxiv_2207_03463.singularSeriesLocalFactor`,
  `Papers.arxiv_2207_03463.singularSeries`,
  `Papers.arxiv_2207_03463.summable_norm_singularSeriesLocalFactor_sub_one`,
  `Papers.arxiv_2207_03463.multipliable_singularSeriesLocalFactor`,
  `Papers.arxiv_2207_03463.hasProd_singularSeriesLocalFactor`,
  `Papers.arxiv_2207_03463.singularSeries_nonneg`: Euler product definition, absolute convergence,
  and nonnegativity.
* `Papers.arxiv_2207_03463.IsAdmissibleIntTuple`,
  `Papers.arxiv_2207_03463.instDecidablePredIsAdmissibleIntTuple`,
  `Papers.arxiv_2207_03463.singularSeries_eq_zero_iff`,
  `Papers.arxiv_2207_03463.singularSeries_pos_iff`,
  `Papers.arxiv_2207_03463.isAdmissibleIntTuple_image_natCast_iff`,
  `Papers.arxiv_2207_03463.card_image_add_toNat`,
  `Papers.arxiv_2207_03463.isPrimeAdmissible_image_add_toNat_of_isAdmissibleIntTuple`:
  admissibility dichotomy, decidability, and bridges to `Finset.IsPrimeAdmissible`.
* `Papers.arxiv_2207_03463.singularSeries_zero_two_pos`,
  `Papers.arxiv_2207_03463.singularSeries_zero_two_eq`,
  `Papers.arxiv_2207_03463.factorialTuple`,
  `Papers.arxiv_2207_03463.card_factorialTuple`,
  `Papers.arxiv_2207_03463.isAdmissibleIntTuple_factorialTuple`,
  `Papers.arxiv_2207_03463.singularSeries_factorialTuple_pos`: twin-prime constant and
  factorial-multiple admissible $k$-tuples.
* `Papers.arxiv_2207_03463.exists_dvd_add_of_residueOccupancy_eq_prime`,
  `Papers.arxiv_2207_03463.finite_int_all_primeSet_of_singularSeries_eq_zero`,
  `Papers.arxiv_2207_03463.singularSeries_zero_one_eq_zero`,
  `Papers.arxiv_2207_03463.setOf_prime_and_succ_prime`,
  `Papers.arxiv_2207_03463.singularSeries_zero_two_four_eq_zero`,
  `Papers.arxiv_2207_03463.setOf_prime_triple_zero_two_four`: local divisibility obstructions and
  obstructed small tuple classifications.

## Source correspondence

* Kannan Soundararajan, *The work of James Maynard*, `arXiv:2207.03463v1` (`Laudatio.tex`):
  * *Background* (lines 118–141): twin-prime singular series formula
    $\mathfrak{S}(\{0, 2\}) = 2 \prod_{p \ge 3} (1 - 2/p)(1 - 1/p)^{-2}$ (lines 122–125), general
    prime $k$-tuple singular series $\mathfrak{S}(\mathcal{H})$ in display `(2)` (lines 136–138),
    residue occupancy $\nu(\mathcal{H}, p)$ and $\nu(\mathcal{H}, p) = k$ for
    $p > \max |h_i - h_j|$ (line 139), absolute convergence, nonnegativity, and local vanishing
    criterion $\nu(\mathcal{H}, p) = p$ (lines 139–140), finiteness of prime-tuple witnesses under a
    local obstruction, and obstructed examples $\{0, 1\}$ and $\{0, 2, 4\}$ (line 140).
  * *Gaps between primes* (line 189): admissible integer tuples defined by
    $\mathfrak{S}(\{h_1, \ldots, h_k\}) > 0$ and the explicit admissible $k$-tuple
    $\{k!, 2 \cdot k!, \ldots, k \cdot k!\}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_03463

/-! ### 1. Residue Occupancy $\nu(\mathcal{H}, p)$ -/

/-- The number $\nu(\mathcal{H}, p)$ of distinct residue classes modulo `p` occupied by a finite
integer set `H : Finset ℤ`, represented via Euclidean remainders `h % (p : ℤ)`. -/
def residueOccupancy (H : Finset ℤ) (p : ℕ) : ℕ :=
  (H.image (fun h : ℤ ↦ h % (p : ℤ))).card

/-- Definitional unfolding of `residueOccupancy`. -/
theorem residueOccupancy_def (H : Finset ℤ) (p : ℕ) :
    residueOccupancy H p = (H.image (fun h : ℤ ↦ h % (p : ℤ))).card := by
  rfl

/-- The empty integer tuple occupies zero residue classes modulo any `p`. -/
@[simp]
theorem residueOccupancy_empty (p : ℕ) : residueOccupancy ∅ p = 0 := by
  simp [residueOccupancy]

/-- Residue occupancy never exceeds the cardinality of `H`. -/
theorem residueOccupancy_le_card (H : Finset ℤ) (p : ℕ) :
    residueOccupancy H p ≤ H.card :=
  Finset.card_image_le

/-- Monotonicity of `residueOccupancy` with respect to subset inclusion. -/
theorem residueOccupancy_mono {H₁ H₂ : Finset ℤ} (hsub : H₁ ⊆ H₂) (p : ℕ) :
    residueOccupancy H₁ p ≤ residueOccupancy H₂ p :=
  Finset.card_le_card (Finset.image_subset_image hsub)

/-- For every nonzero modulus `p`, `residueOccupancy H p` coincides with the cardinality of the
canonical reduction of `H` inside `ZMod p`. -/
theorem residueOccupancy_eq_card_zmod (H : Finset ℤ) (p : ℕ) [NeZero p] :
    residueOccupancy H p = (H.image (fun h : ℤ ↦ (h : ZMod p))).card := by
  have hinj : Function.Injective (fun z : ZMod p ↦ (z.val : ℤ)) :=
    Nat.cast_injective.comp (ZMod.val_injective p)
  rw [residueOccupancy, ← Finset.card_image_of_injective _ hinj, Finset.image_image]
  exact congrArg Finset.card (Finset.image_congr fun h _ ↦ (ZMod.val_intCast h).symm)

/-- For every modulus `p ≥ 1`, at most `p` distinct residue classes modulo `p` can be occupied. -/
theorem residueOccupancy_le {H : Finset ℤ} {p : ℕ} (hp : 1 ≤ p) :
    residueOccupancy H p ≤ p := by
  have : NeZero p := ⟨Nat.one_le_iff_ne_zero.mp hp⟩
  rw [residueOccupancy_eq_card_zmod]
  exact (Finset.card_le_univ _).trans_eq (ZMod.card p)

/-- Rightward integer translation `h ↦ h + c` preserves the number of occupied residue classes
modulo every `p : ℕ`. -/
theorem residueOccupancy_image_add_right (H : Finset ℤ) (c : ℤ) (p : ℕ) :
    residueOccupancy (H.image (· + c)) p = residueOccupancy H p := by
  rw [residueOccupancy, residueOccupancy]
  have himg : (H.image (· + c)).image (fun h : ℤ ↦ h % (p : ℤ)) =
      (H.image (fun h : ℤ ↦ h % (p : ℤ))).image (fun r : ℤ ↦ (r + c) % (p : ℤ)) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ (Int.emod_add_emod x p c).symm
  rw [himg]
  refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ hmod ↦ ?_
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hr₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hr₂
  have hcancel : (x₁ % (p : ℤ)) % (p : ℤ) = (x₂ % (p : ℤ)) % (p : ℤ) :=
    Int.ModEq.add_right_cancel' c hmod
  simpa only [Int.emod_emod] using hcancel

/-- Compatibility of `residueOccupancy` with natural-number finite sets embedded in `ℤ`. -/
theorem residueOccupancy_image_natCast (S : Finset ℕ) {p : ℕ} (hp : 1 ≤ p) :
    residueOccupancy (S.image Nat.cast) p = (S.image (· % p)).card := by
  have : NeZero p := ⟨Nat.one_le_iff_ne_zero.mp hp⟩
  rw [residueOccupancy_eq_card_zmod, Finset.image_image,
    ← Finset.card_image_of_injective _ (ZMod.val_injective p), Finset.image_image]
  refine congrArg Finset.card (Finset.image_congr fun s _ ↦ ?_)
  exact (congrArg ZMod.val (Int.cast_natCast s)).trans (ZMod.val_natCast p s)

/-- Whenever `p ≥ 1` strictly exceeds every pairwise absolute difference `|h₁ - h₂|` for
`h₁, h₂ ∈ H`, the reductions of `H` modulo `p` are pairwise distinct and
`residueOccupancy H p = H.card`. -/
theorem residueOccupancy_eq_card_of_forall_natAbs_sub_lt {H : Finset ℤ} {p : ℕ} (hp : 1 ≤ p)
    (hmax : ∀ h₁ ∈ H, ∀ h₂ ∈ H, (h₁ - h₂).natAbs < p) :
    residueOccupancy H p = H.card := by
  have : NeZero p := ⟨Nat.one_le_iff_ne_zero.mp hp⟩
  rw [residueOccupancy_eq_card_zmod]
  refine Finset.card_image_of_injOn fun h₁ hh₁ h₂ hh₂ heq ↦ ?_
  have hdvd_int : (p : ℤ) ∣ h₂ - h₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub h₁ h₂ p).mp heq
  have hdvd_nat : p ∣ (h₂ - h₁).natAbs := Int.ofNat_dvd_left.mp hdvd_int
  have hzero : (h₂ - h₁).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat (hmax h₂ hh₂ h₁ hh₁)
  omega

/-- Every singleton `{h}` occupies exactly one residue class modulo `p` for `1 ≤ p`. -/
theorem residueOccupancy_singleton {h : ℤ} {p : ℕ} (hp : 1 ≤ p) :
    residueOccupancy {h} p = 1 := by
  simpa using residueOccupancy_eq_card_of_forall_natAbs_sub_lt (H := {h}) hp (by simp; omega)

/-! ### 2. Singular Series Euler Product $\mathfrak{S}(\mathcal{H})$ and Absolute Convergence -/

/-- The local Euler factor $(1 - \nu(\mathcal{H}, p) / p)(1 - 1 / p)^{-|\mathcal{H}|}$ of the
Hardy–Littlewood singular series at `p ≥ 2`, guarded to equal `1` for `p < 2`. -/
noncomputable def singularSeriesLocalFactor (H : Finset ℤ) (p : ℕ) : ℝ :=
  if 2 ≤ p then
    (1 - (residueOccupancy H p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(H.card : ℤ))
  else 1

/-- Definitional unfolding of `singularSeriesLocalFactor`. -/
theorem singularSeriesLocalFactor_def (H : Finset ℤ) (p : ℕ) :
    singularSeriesLocalFactor H p =
      if 2 ≤ p then
        (1 - (residueOccupancy H p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(H.card : ℤ))
      else 1 := by
  rfl

/-- Evaluation of `singularSeriesLocalFactor` at any integer modulus `p ≥ 2`. -/
theorem singularSeriesLocalFactor_of_two_le (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p) :
    singularSeriesLocalFactor H p =
      (1 - (residueOccupancy H p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(H.card : ℤ)) := by
  rw [singularSeriesLocalFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

/-- Evaluation of `singularSeriesLocalFactor` below `2`. -/
theorem singularSeriesLocalFactor_of_lt_two (H : Finset ℤ) {p : ℕ} (hp : p < 2) :
    singularSeriesLocalFactor H p = 1 := by
  rw [singularSeriesLocalFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp)]

/-- Every local factor of the empty tuple equals `1`. -/
@[simp]
theorem singularSeriesLocalFactor_empty (p : ℕ) :
    singularSeriesLocalFactor ∅ p = 1 := by
  by_cases hp : 2 ≤ p
  · simp [singularSeriesLocalFactor_of_two_le _ hp]
  · exact singularSeriesLocalFactor_of_lt_two _ (lt_of_not_ge hp)

/-- At every prime `p`, the local factor of a singleton `{h}` equals `1`. -/
theorem singularSeriesLocalFactor_singleton_of_prime (h : ℤ) {p : ℕ} (hp : p.Prime) :
    singularSeriesLocalFactor {h} p = 1 := by
  rw [singularSeriesLocalFactor_of_two_le _ hp.two_le, residueOccupancy_singleton hp.one_le]
  simp only [Finset.card_singleton, Nat.cast_one, zpow_neg_one]
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hsub_ne : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp_ge
    linarith
  exact mul_inv_cancel₀ hsub_ne

/-- Rightward integer translation leaves every local factor of the singular series unchanged. -/
theorem singularSeriesLocalFactor_image_add_right (H : Finset ℤ) (c : ℤ) (p : ℕ) :
    singularSeriesLocalFactor (H.image (· + c)) p = singularSeriesLocalFactor H p := by
  have hcard : (H.image (· + c)).card = H.card :=
    Finset.card_image_of_injective H (add_left_injective c)
  simp only [singularSeriesLocalFactor_def, residueOccupancy_image_add_right, hcard]

private lemma one_sub_one_div_pos_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    0 < (1 : ℝ) - 1 / (p : ℝ) := by
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp_ge
  linarith

private lemma half_le_one_sub_one_div_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp_ge
  linarith

/-- Nonnegativity of `singularSeriesLocalFactor H p` at every prime `p`. -/
theorem singularSeriesLocalFactor_nonneg_of_prime {H : Finset ℤ} {p : ℕ} (hp : p.Prime) :
    0 ≤ singularSeriesLocalFactor H p := by
  rw [singularSeriesLocalFactor_of_two_le H hp.two_le]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hocc_le : (residueOccupancy H p : ℝ) ≤ (p : ℝ) :=
    Nat.cast_le.mpr (residueOccupancy_le hp.one_le)
  have hdiv_le : (residueOccupancy H p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hocc_le
  have hzpow_pos : 0 < (1 - 1 / (p : ℝ)) ^ (-(H.card : ℤ)) :=
    zpow_pos (one_sub_one_div_pos_of_two_le hp.two_le) _
  exact mul_nonneg (sub_nonneg.mpr hdiv_le) hzpow_pos.le

/-- At a prime `p`, the local singular series factor vanishes if and only if `H` occupies all `p`
residue classes modulo `p`. -/
theorem singularSeriesLocalFactor_eq_zero_iff_of_prime {H : Finset ℤ} {p : ℕ} (hp : p.Prime) :
    singularSeriesLocalFactor H p = 0 ↔ residueOccupancy H p = p := by
  rw [singularSeriesLocalFactor_of_two_le H hp.two_le]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hzpow_ne : (1 - 1 / (p : ℝ)) ^ (-(H.card : ℤ)) ≠ 0 :=
    (zpow_pos (one_sub_one_div_pos_of_two_le hp.two_le) _).ne'
  rw [mul_eq_zero, or_iff_left hzpow_ne, sub_eq_zero, eq_comm, div_eq_iff hp_ne, one_mul,
    Nat.cast_inj]

/-- At a prime `p`, the local singular series factor is strictly positive if and only if `H`
occupies strictly fewer than `p` residue classes modulo `p`. -/
theorem singularSeriesLocalFactor_pos_iff_of_prime {H : Finset ℤ} {p : ℕ} (hp : p.Prime) :
    0 < singularSeriesLocalFactor H p ↔ residueOccupancy H p < p := by
  rw [(singularSeriesLocalFactor_nonneg_of_prime hp).lt_iff_ne', Ne,
    singularSeriesLocalFactor_eq_zero_iff_of_prime hp]
  have hle : residueOccupancy H p ≤ p := residueOccupancy_le hp.one_le
  omega

/-- The Hardy–Littlewood singular series $\mathfrak{S}(\mathcal{H})$ of a finite integer set `H`,
defined as the infinite Euler product of `singularSeriesLocalFactor H p` over all primes `p`. -/
noncomputable def singularSeries (H : Finset ℤ) : ℝ :=
  ∏' p : Nat.Primes, singularSeriesLocalFactor H (p : ℕ)

/-- Definitional unfolding of `singularSeries`. -/
theorem singularSeries_def (H : Finset ℤ) :
    singularSeries H = ∏' p : Nat.Primes, singularSeriesLocalFactor H (p : ℕ) := by
  rfl

/-- Elementary quadratic remainder bound comparing the linear approximation `1 - k * x` with
`(1 - x) ^ k` for `x ∈ [0, 1]`. -/
private lemma abs_one_sub_mul_sub_one_sub_pow_le (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(1 - (k : ℝ) * x) - (1 - x) ^ k| ≤ (k : ℝ) ^ 2 * x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (1 - ((k + 1 : ℕ) : ℝ) * x) - (1 - x) ^ (k + 1) =
        ((1 - (k : ℝ) * x) - (1 - x) ^ k) * (1 - x) - (k : ℝ) * x ^ 2 := by
      push_cast
      ring
    rw [hsplit]
    have h1x_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have h1x_le_one : |1 - x| ≤ 1 := by
      rw [abs_of_nonneg h1x_nonneg]
      linarith
    have hkx2_nonneg : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    calc
      |((1 - (k : ℝ) * x) - (1 - x) ^ k) * (1 - x) - (k : ℝ) * x ^ 2|
          ≤ |((1 - (k : ℝ) * x) - (1 - x) ^ k) * (1 - x)| + |(k : ℝ) * x ^ 2| :=
        abs_sub _ _
      _ = |(1 - (k : ℝ) * x) - (1 - x) ^ k| * |1 - x| + (k : ℝ) * x ^ 2 := by
        rw [abs_mul, abs_of_nonneg hkx2_nonneg]
      _ ≤ ((k : ℝ) ^ 2 * x ^ 2) * 1 + (k : ℝ) * x ^ 2 := by
        gcongr
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 := by
        push_cast
        have hsq : 0 ≤ x ^ 2 := sq_nonneg x
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith

/-- Quantitative $O(p^{-2})$ bound on `‖singularSeriesLocalFactor H p - 1‖` whenever `p ≥ 2` and
`residueOccupancy H p = H.card`. -/
private lemma norm_singularSeriesLocalFactor_sub_one_le_of_eq_card {H : Finset ℤ} {p : ℕ}
    (hp : 2 ≤ p) (hocc : residueOccupancy H p = H.card) :
    ‖singularSeriesLocalFactor H p - 1‖ ≤
      ((2 : ℝ) ^ H.card * (H.card : ℝ) ^ 2) * (((p : ℝ) ^ 2)⁻¹) := by
  let k := H.card
  have hbase_pos : 0 < (1 : ℝ) - 1 / (p : ℝ) := one_sub_one_div_pos_of_two_le hp
  have hpow_pos : 0 < (1 - 1 / (p : ℝ)) ^ k := pow_pos hbase_pos k
  have hhalf_pow : (1 / 2 : ℝ) ^ k ≤ (1 - 1 / (p : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) (half_le_one_sub_one_div_of_two_le hp) k
  have hfactor : singularSeriesLocalFactor H p - 1 =
      ((1 - (k : ℝ) * (1 / (p : ℝ))) - (1 - 1 / (p : ℝ)) ^ k) / (1 - 1 / (p : ℝ)) ^ k := by
    rw [singularSeriesLocalFactor_of_two_le H hp, hocc, zpow_neg, zpow_natCast,
      eq_div_iff hpow_pos.ne', sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hpow_pos.ne']
    ring
  rw [hfactor, Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos]
  have hx0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hx1 : 1 / (p : ℝ) ≤ 1 := by
    have hp_ge : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp_ge
    linarith
  have hnum := abs_one_sub_mul_sub_one_sub_pow_le k hx0 hx1
  calc
    |(1 - (k : ℝ) * (1 / (p : ℝ))) - (1 - 1 / (p : ℝ)) ^ k| / (1 - 1 / (p : ℝ)) ^ k
        ≤ ((k : ℝ) ^ 2 * (1 / (p : ℝ)) ^ 2) / (1 / 2 : ℝ) ^ k :=
      div_le_div₀ (by positivity) hnum (by positivity) hhalf_pow
    _ = ((2 : ℝ) ^ k * (k : ℝ) ^ 2) * (((p : ℝ) ^ 2)⁻¹) := by
      rw [one_div_pow, one_div_pow, one_div ((2 : ℝ) ^ k), one_div ((p : ℝ) ^ 2), div_inv_eq_mul]
      ring

/-- Absolute summability of the deviations `‖singularSeriesLocalFactor H p - 1‖` over all primes. -/
theorem summable_norm_singularSeriesLocalFactor_sub_one (H : Finset ℤ) :
    Summable (fun p : Nat.Primes ↦ ‖singularSeriesLocalFactor H (p : ℕ) - 1‖) := by
  let C : ℝ := (2 : ℝ) ^ H.card * (H.card : ℝ) ^ 2
  let B : ℕ := (H ×ˢ H).sup (fun x : ℤ × ℤ ↦ (x.1 - x.2).natAbs)
  have hsum_nat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  have hsum_primes : Summable (fun p : Nat.Primes ↦ C * (((p : ℕ) : ℝ) ^ 2)⁻¹) :=
    (hsum_nat.comp_injective Subtype.val_injective).mul_left C
  refine hsum_primes.of_norm_bounded_eventually ?_
  have hfin : {p : Nat.Primes | (p : ℕ) ≤ B}.Finite :=
    (Set.finite_Iic B).preimage Subtype.val_injective.injOn
  filter_upwards [hfin.compl_mem_cofinite] with p hp_gt
  have hBp : B < (p : ℕ) := not_le.mp hp_gt
  have hocc : residueOccupancy H (p : ℕ) = H.card := by
    refine residueOccupancy_eq_card_of_forall_natAbs_sub_lt p.prop.one_le fun h₁ hh₁ h₂ hh₂ ↦ ?_
    have hmem : (h₁, h₂) ∈ H ×ˢ H := Finset.mem_product.mpr ⟨hh₁, hh₂⟩
    have hle_B : (h₁ - h₂).natAbs ≤ B :=
      Finset.le_sup (s := H ×ˢ H) (f := fun x : ℤ × ℤ ↦ (x.1 - x.2).natAbs) hmem
    exact lt_of_le_of_lt hle_B hBp
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_singularSeriesLocalFactor_sub_one_le_of_eq_card p.prop.two_le hocc

/-- Unconditional convergence (`Multipliable`) of the Euler product defining `singularSeries H` for
every finite integer set `H` (including non-admissible tuples where a local factor vanishes). -/
theorem multipliable_singularSeriesLocalFactor (H : Finset ℤ) :
    Multipliable (fun p : Nat.Primes ↦ singularSeriesLocalFactor H (p : ℕ)) := by
  have h := multipliable_one_add_of_summable (summable_norm_singularSeriesLocalFactor_sub_one H)
  simpa only [add_sub_cancel] using h

/-- The infinite product of `singularSeriesLocalFactor H` over `Nat.Primes` converges to
`singularSeries H`. -/
theorem hasProd_singularSeriesLocalFactor (H : Finset ℤ) :
    HasProd (fun p : Nat.Primes ↦ singularSeriesLocalFactor H (p : ℕ)) (singularSeries H) :=
  (multipliable_singularSeriesLocalFactor H).hasProd

/-- The Hardy–Littlewood singular series `singularSeries H` is nonnegative for every `H`. -/
theorem singularSeries_nonneg (H : Finset ℤ) : 0 ≤ singularSeries H :=
  tprod_nonneg fun p ↦ singularSeriesLocalFactor_nonneg_of_prime p.prop

/-- The singular series of the empty tuple equals `1`. -/
@[simp]
theorem singularSeries_empty : singularSeries ∅ = 1 := by
  simp [singularSeries_def]

/-- The singular series of every singleton `{h}` equals `1`. -/
theorem singularSeries_singleton (h : ℤ) : singularSeries {h} = 1 := by
  rw [singularSeries_def]
  have hcongr : (fun p : Nat.Primes ↦ singularSeriesLocalFactor {h} (p : ℕ)) = fun _ ↦ 1 := by
    ext p
    exact singularSeriesLocalFactor_singleton_of_prime h p.prop
  simp [hcongr]

/-- Rightward integer translation `h ↦ h + c` preserves the Hardy–Littlewood singular series. -/
theorem singularSeries_image_add_right (H : Finset ℤ) (c : ℤ) :
    singularSeries (H.image (· + c)) = singularSeries H := by
  simp only [singularSeries_def, singularSeriesLocalFactor_image_add_right]

/-! ### 3. Admissibility Dichotomy and Bridges to `Finset.IsPrimeAdmissible` -/

/-- A finite integer tuple `H : Finset ℤ` is *admissible* if for every prime `p`, the elements of
`H` occupy strictly fewer than `p` distinct residue classes modulo `p`. -/
def IsAdmissibleIntTuple (H : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → residueOccupancy H p < p

/-- Definitional equality for `IsAdmissibleIntTuple`. -/
theorem isAdmissibleIntTuple_def (H : Finset ℤ) :
    IsAdmissibleIntTuple H = (∀ p : ℕ, p.Prime → residueOccupancy H p < p) := by
  rfl

/-- Unfolding characterization of `IsAdmissibleIntTuple` via `residueOccupancy`. -/
@[simp, grind =]
theorem isAdmissibleIntTuple_iff {H : Finset ℤ} :
    IsAdmissibleIntTuple H ↔ ∀ p : ℕ, p.Prime → residueOccupancy H p < p := by
  rfl

/-- Finite-prime reduction of `IsAdmissibleIntTuple`: it suffices to inspect primes in
`Finset.Icc 2 H.card`. -/
theorem isAdmissibleIntTuple_iff_le_card (H : Finset ℤ) :
    IsAdmissibleIntTuple H ↔
      ∀ p ∈ Finset.Icc 2 H.card, p.Prime → residueOccupancy H p < p := by
  refine ⟨fun h p _ hp ↦ h p hp, fun h p hp ↦ ?_⟩
  rcases le_or_gt p H.card with hle | hgt
  · exact h p (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩) hp
  · exact (residueOccupancy_le_card H p).trans_lt hgt

/-- Computable decidability of `IsAdmissibleIntTuple` via bounded quantification over
`Finset.Icc 2 H.card`. -/
scoped instance instDecidablePredIsAdmissibleIntTuple : DecidablePred IsAdmissibleIntTuple :=
  fun H ↦ decidable_of_iff _ (isAdmissibleIntTuple_iff_le_card H).symm

/-- Subset heredity of `IsAdmissibleIntTuple`. -/
theorem IsAdmissibleIntTuple.subset {H₁ H₂ : Finset ℤ} (h : IsAdmissibleIntTuple H₂)
    (hsub : H₁ ⊆ H₂) : IsAdmissibleIntTuple H₁ :=
  fun p hp ↦ (residueOccupancy_mono hsub p).trans_lt (h p hp)

/-- Rightward integer translation preserves and reflects `IsAdmissibleIntTuple`. -/
theorem isAdmissibleIntTuple_image_add_right (H : Finset ℤ) (c : ℤ) :
    IsAdmissibleIntTuple (H.image (· + c)) ↔ IsAdmissibleIntTuple H := by
  simp only [isAdmissibleIntTuple_iff, residueOccupancy_image_add_right]

/-- The singular series `singularSeries H` vanishes if and only if `H` covers all `p` residue
classes modulo `p` for at least one prime `p`. -/
theorem singularSeries_eq_zero_iff {H : Finset ℤ} :
    singularSeries H = 0 ↔ ∃ p : ℕ, p.Prime ∧ residueOccupancy H p = p := by
  constructor
  · intro hzero
    by_contra! hnot
    have hne : ∀ q : Nat.Primes,
        1 + (singularSeriesLocalFactor H (q : ℕ) - 1) ≠ 0 := by
      intro q
      rw [add_sub_cancel, Ne, singularSeriesLocalFactor_eq_zero_iff_of_prime q.prop]
      exact hnot (q : ℕ) q.prop
    have htprod_ne := tprod_one_add_ne_zero_of_summable hne
      (summable_norm_singularSeriesLocalFactor_sub_one H)
    simp only [add_sub_cancel] at htprod_ne
    exact htprod_ne hzero
  · rintro ⟨p, hp, hocc⟩
    exact tprod_of_exists_eq_zero ⟨⟨p, hp⟩,
      (singularSeriesLocalFactor_eq_zero_iff_of_prime hp).mpr hocc⟩

/-- The singular series `singularSeries H` is strictly positive if and only if `H` is an admissible
integer tuple. -/
theorem singularSeries_pos_iff {H : Finset ℤ} :
    0 < singularSeries H ↔ IsAdmissibleIntTuple H := by
  rw [(singularSeries_nonneg H).lt_iff_ne', Ne, singularSeries_eq_zero_iff,
    isAdmissibleIntTuple_iff]
  push Not
  refine forall₂_congr fun p hp ↦ ?_
  have hle : residueOccupancy H p ≤ p := residueOccupancy_le hp.one_le
  omega

/-- Embedding a finite set `S : Finset ℕ` into `ℤ` yields an admissible integer tuple if and only
if `S` satisfies `Finset.IsPrimeAdmissible`. -/
theorem isAdmissibleIntTuple_image_natCast_iff {S : Finset ℕ} :
    IsAdmissibleIntTuple (S.image Nat.cast) ↔ S.IsPrimeAdmissible := by
  rw [isAdmissibleIntTuple_iff, Finset.isPrimeAdmissible_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [residueOccupancy_image_natCast S hp.one_le]

/-- Shifting `H : Finset ℤ` into `ℕ` via `h ↦ (h + c).toNat` preserves cardinality whenever every
shifted element `h + c` is nonnegative. -/
theorem card_image_add_toNat {H : Finset ℤ} {c : ℤ} (hc : ∀ h ∈ H, 0 ≤ h + c) :
    (H.image (fun h ↦ (h + c).toNat)).card = H.card := by
  refine Finset.card_image_of_injOn fun h₁ hh₁ h₂ hh₂ heq ↦ ?_
  have h₁_nonneg := hc h₁ hh₁
  have h₂_nonneg := hc h₂ hh₂
  omega

/-- Shifting an admissible integer tuple `H : Finset ℤ` into `ℕ` via `h ↦ (h + c).toNat` produces a
`Finset.IsPrimeAdmissible` subset of `ℕ` whenever `0 ≤ h + c` for all `h ∈ H`. -/
theorem isPrimeAdmissible_image_add_toNat_of_isAdmissibleIntTuple {H : Finset ℤ} {c : ℤ}
    (hc : ∀ h ∈ H, 0 ≤ h + c) (hadm : IsAdmissibleIntTuple H) :
    (H.image (fun h ↦ (h + c).toNat)).IsPrimeAdmissible := by
  rw [← isAdmissibleIntTuple_image_natCast_iff, Finset.image_image]
  have himg : H.image (Nat.cast ∘ fun h : ℤ ↦ (h + c).toNat) = H.image (· + c) :=
    Finset.image_congr fun h hh ↦ Int.toNat_of_nonneg (hc h hh)
  rw [himg, isAdmissibleIntTuple_image_add_right]
  exact hadm

/-! ### 4. Twin-Prime Constant, Factorial Admissible Tuples, and Local Obstructions -/

/-- Strict positivity of the twin-prime singular series constant $\mathfrak{S}(\{0, 2\})$. -/
theorem singularSeries_zero_two_pos : 0 < singularSeries ({0, 2} : Finset ℤ) := by
  rw [singularSeries_pos_iff]
  decide

private lemma singularSeriesLocalFactor_zero_two_at_two :
    singularSeriesLocalFactor ({0, 2} : Finset ℤ) 2 = 2 := by
  have hocc : residueOccupancy ({0, 2} : Finset ℤ) 2 = 1 := by decide
  have hcard : ({0, 2} : Finset ℤ).card = 2 := by decide
  rw [singularSeriesLocalFactor_of_two_le _ le_rfl, hocc, hcard]
  norm_num

private lemma singularSeriesLocalFactor_zero_two_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    singularSeriesLocalFactor ({0, 2} : Finset ℤ) p =
      (1 - 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-2 : ℤ) := by
  have hcard : ({0, 2} : Finset ℤ).card = 2 := by decide
  have hocc : residueOccupancy ({0, 2} : Finset ℤ) p = 2 := by
    rw [← hcard]
    refine residueOccupancy_eq_card_of_forall_natAbs_sub_lt (by omega) fun h₁ hh₁ h₂ hh₂ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
    rcases hh₁ with rfl | rfl <;> rcases hh₂ with rfl | rfl <;> omega
  rw [singularSeriesLocalFactor_of_two_le _ (by omega), hocc, hcard]
  norm_num

/-- Decomposition of the twin-prime singular series constant into its $p = 2$ factor $2$ times the
Euler product over odd primes $p \ge 3$. -/
theorem singularSeries_zero_two_eq :
    singularSeries ({0, 2} : Finset ℤ) =
      2 * ∏' p : {p : ℕ // p.Prime ∧ 3 ≤ p},
        (1 - 2 / ((p : ℕ) : ℝ)) * (1 - 1 / ((p : ℕ) : ℝ)) ^ (-2 : ℤ) := by
  classical
  let H : Finset ℤ := {0, 2}
  let f : Nat.Primes → ℝ := fun q ↦ singularSeriesLocalFactor H (q : ℕ)
  let q₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hsum_upd : Summable (fun q : Nat.Primes ↦ ‖Function.update f q₂ 1 q - 1‖) := by
    refine (summable_norm_singularSeriesLocalFactor_sub_one H).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun q ↦ ?_
    by_cases hq : q = q₂
    · subst hq
      simp
    · simp [Function.update_of_ne hq, f]
  have hmult_upd : Multipliable (Function.update f q₂ 1) := by
    have h := multipliable_one_add_of_summable hsum_upd
    simpa only [add_sub_cancel] using h
  rw [singularSeries_def, Multipliable.tprod_eq_mul_tprod_ite' q₂ hmult_upd]
  have hf₂ : f q₂ = 2 := singularSeriesLocalFactor_zero_two_at_two
  rw [hf₂]
  congr 1
  let ι : {p : ℕ // p.Prime ∧ 3 ≤ p} → Nat.Primes := fun p ↦ ⟨p.1, p.2.1⟩
  have hι_inj : Function.Injective ι :=
    fun p₁ p₂ heq ↦ Subtype.ext (congrArg (Subtype.val : Nat.Primes → ℕ) heq)
  have hsupp : Function.mulSupport (fun q : Nat.Primes ↦ ite (q = q₂) 1 (f q)) ⊆
      Set.range ι := by
    intro q hq
    rw [Function.mem_mulSupport] at hq
    have hne : q ≠ q₂ := by
      intro heq
      exact hq (ite_eq_left_iff.mpr fun h ↦ absurd heq h)
    have hne_val : (q : ℕ) ≠ 2 := fun hval ↦ hne (Subtype.ext hval)
    have hge_two : 2 ≤ (q : ℕ) := q.prop.two_le
    exact ⟨⟨(q : ℕ), q.prop, by omega⟩, Subtype.ext rfl⟩
  rw [← hι_inj.tprod_eq hsupp]
  refine tprod_congr fun p ↦ ?_
  have hne : ι p ≠ q₂ := by
    intro heq
    have hval : (p : ℕ) = 2 := congrArg Subtype.val heq
    exact absurd hval (by omega)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  exact singularSeriesLocalFactor_zero_two_of_three_le p.2.2

/-- The explicit $k$-element integer tuple $\{k!, 2 \cdot k!, \ldots, k \cdot k!\}$ of multiples
of $k!$. -/
def factorialTuple (k : ℕ) : Finset ℤ :=
  (Finset.Icc 1 k).image (fun j : ℕ ↦ (j : ℤ) * (Nat.factorial k : ℤ))

/-- Definitional unfolding of `factorialTuple`. -/
theorem factorialTuple_def (k : ℕ) :
    factorialTuple k = (Finset.Icc 1 k).image (fun j : ℕ ↦ (j : ℤ) * (Nat.factorial k : ℤ)) := by
  rfl

/-- `factorialTuple k` has exact cardinality `k` for every `k : ℕ`. -/
theorem card_factorialTuple (k : ℕ) : (factorialTuple k).card = k := by
  have hfac_ne : (Nat.factorial k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ) * (Nat.factorial k : ℤ)) :=
    fun i j hij ↦ Nat.cast_injective (mul_right_cancel₀ hfac_ne hij)
  rw [factorialTuple, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  omega

/-- Every factorial-multiple tuple $\{k!, 2 \cdot k!, \ldots, k \cdot k!\}$ is admissible: primes
$p \le k$ divide $k!$ so only residue class $0 \bmod p$ is occupied, while primes $p > k$ exceed
the cardinality $k$. -/
theorem isAdmissibleIntTuple_factorialTuple (k : ℕ) :
    IsAdmissibleIntTuple (factorialTuple k) := by
  intro p hp
  rcases le_or_gt p k with hpk | hkp
  · have hdvd_fac : (p : ℤ) ∣ (Nat.factorial k : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_factorial hp.pos hpk)
    have hsub : (factorialTuple k).image (fun h : ℤ ↦ h % (p : ℤ)) ⊆ {0} := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have hdvd_mul : (p : ℤ) ∣ (j : ℤ) * (Nat.factorial k : ℤ) := dvd_mul_of_dvd_right hdvd_fac _
      exact Finset.mem_singleton.mpr (Int.emod_eq_zero_of_dvd hdvd_mul)
    exact (Finset.card_le_card hsub).trans_lt (by simpa using hp.one_lt)
  · exact (residueOccupancy_le_card _ p).trans_lt (by rwa [card_factorialTuple])

/-- Strict positivity of the singular series $\mathfrak{S}(\{k!, 2 \cdot k!, \ldots, k \cdot k!\})$
for every $k \in \mathbb{N}$. -/
theorem singularSeries_factorialTuple_pos (k : ℕ) :
    0 < singularSeries (factorialTuple k) :=
  singularSeries_pos_iff.mpr (isAdmissibleIntTuple_factorialTuple k)

/-- Local divisibility obstruction: if `H` occupies all `p` residue classes modulo a prime `p`,
then for every integer `n : ℤ`, at least one translate `n + h` (`h ∈ H`) is divisible by `p`. -/
theorem exists_dvd_add_of_residueOccupancy_eq_prime {H : Finset ℤ} {p : ℕ} (hp : p.Prime)
    (hocc : residueOccupancy H p = p) (n : ℤ) :
    ∃ h ∈ H, (p : ℤ) ∣ n + h := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : (H.image (fun h : ℤ ↦ (h : ZMod p))).card = Fintype.card (ZMod p) := by
    rw [← residueOccupancy_eq_card_zmod, hocc, ZMod.card p]
  have huniv : H.image (fun h : ℤ ↦ (h : ZMod p)) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hmem : -(n : ZMod p) ∈ H.image (fun h : ℤ ↦ (h : ZMod p)) := by
    rw [huniv]
    exact Finset.mem_univ _
  obtain ⟨h, hhH, hh_eq⟩ := Finset.mem_image.mp hmem
  refine ⟨h, hhH, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hh_eq, add_neg_cancel]

/-- Whenever `singularSeries H = 0`, there are only finitely many integers `n : ℤ` for which all
translates `n + h` (`h ∈ H`) belong to `Int.primeSet`. -/
theorem finite_int_all_primeSet_of_singularSeries_eq_zero {H : Finset ℤ}
    (hzero : singularSeries H = 0) :
    {n : ℤ | ∀ h ∈ H, n + h ∈ Int.primeSet}.Finite := by
  obtain ⟨p, hp, hocc⟩ := singularSeries_eq_zero_iff.mp hzero
  refine (H.image (fun h : ℤ ↦ (p : ℤ) - h)).finite_toSet.subset fun n hn ↦ ?_
  obtain ⟨h, hhH, hdvd⟩ := exists_dvd_add_of_residueOccupancy_eq_prime hp hocc n
  obtain ⟨q, hq, hq_eq⟩ := Int.mem_primeSet_iff.mp (hn h hhH)
  have hdvd_nat : p ∣ q := Int.ofNat_dvd.mp (hq_eq.symm ▸ hdvd)
  have hpq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hdvd_nat).symm
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨h, hhH, by omega⟩

/-- The consecutive integer pair `{0, 1}` covers both residue classes modulo `2` and therefore has
vanishing singular series. -/
theorem singularSeries_zero_one_eq_zero : singularSeries ({0, 1} : Finset ℤ) = 0 :=
  singularSeries_eq_zero_iff.mpr ⟨2, Nat.prime_two, by decide⟩

/-- The unique natural number `n` for which both `n` and `n + 1` are prime is `n = 2`. -/
theorem setOf_prime_and_succ_prime : {n : ℕ | n.Prime ∧ (n + 1).Prime} = {2} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hn1⟩
    rcases hn.eq_two_or_odd with rfl | hodd
    · rfl
    · have hdvd : 2 ∣ n + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have heq : n + 1 = 2 := (hn1.dvd_iff_eq (by decide)).mp hdvd
      have hn_ge : 2 ≤ n := hn.two_le
      omega
  · rintro rfl
    exact ⟨Nat.prime_two, Nat.prime_three⟩

/-- The integer triple `{0, 2, 4}` covers all three residue classes modulo `3` and therefore has
vanishing singular series. -/
theorem singularSeries_zero_two_four_eq_zero : singularSeries ({0, 2, 4} : Finset ℤ) = 0 :=
  singularSeries_eq_zero_iff.mpr ⟨3, Nat.prime_three, by decide⟩

/-- The unique natural number `n` for which `n`, `n + 2`, and `n + 4` are simultaneously prime is
`n = 3`. -/
theorem setOf_prime_triple_zero_two_four :
    {n : ℕ | n.Prime ∧ (n + 2).Prime ∧ (n + 4).Prime} = {3} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hn2, hn4⟩
    have hn_ge : 2 ≤ n := hn.two_le
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact (hn.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0)
    · have hdvd2 : 3 ∣ n + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have heq2 : n + 2 = 3 := (hn2.dvd_iff_eq (by decide)).mp hdvd2
      omega
    · have hdvd4 : 3 ∣ n + 4 := Nat.dvd_of_mod_eq_zero (by omega)
      have heq4 : n + 4 = 3 := (hn4.dvd_iff_eq (by decide)).mp hdvd4
      omega
  · rintro rfl
    decide

end Papers.arxiv_2207_03463
