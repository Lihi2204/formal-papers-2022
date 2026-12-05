module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_00355.HyperbolicNumberSystem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Number Systems in Hyperbolic Gaussian Integers

Formalization of Section 3 (line 319 remark and Subsection 3.2, Theorem 3.3 ,
lines 320–341) of Sayed Kossentini, *Radix form in Hyperbolic and Dual numbers*
(`arXiv:2207.00355v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2207_00355.Hyperbolic`.

- **Canonical digit sets**: `gaussCanonicalDigitSet`, `gaussianSubringCanonicalDigitSet`, and their
  `_def`, `mem_*`, `finite_*`, `ncard_*`, `zero_mem_*`, and conjugation invariance lemmas.
- **Line 319 remark**: `not_mem_gaussInHyperbolicInts_of_isNumberSystem_canonicalDigitSet` and
  `existsUnique_evalDigits_canonicalDigitSet_of_mem_gaussInHyperbolicInts`.
- **Theorem 3.3 boundary refutations**:
  `not_isNumberSystem_gaussCanonicalDigitSet_neg_two_add_omega`,
  `not_isNumberSystem_gaussCanonicalDigitSet_neg_two_sub_omega`,
  `exists_counterexample_th3h_source`, and `not_source_th3h`.
- **Sharp Theorem 3.3 and uniqueness corollaries**:
  `isNumberSystem_gaussCanonicalDigitSet_iff`,
  `existsUnique_evalDigits_gaussCanonicalDigitSet`,
  `isNumberSystem_gaussianSubringCanonicalDigitSet_iff`,
  `existsUnique_evalDigits_gaussianSubringCanonicalDigitSet`,
  `coe_le_neg_two_of_isNumberSystem_gaussianSubringCanonicalDigitSet`, and
  `isNumberSystem_gaussCanonicalDigitSet_neg_three_add_omega`.

## Formalization Notes

- **Boundary cases in Theorem 3.3 (, `main.tex` lines 320–331)**: The compiled
  statement claims $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system in
  $\mathcal{G}_{\mathbb{D}}$ iff $q = a \pm \mathbf{j}$ with $a \le -2$. At $a = -2$
  ($q = -2 \pm \mathbf{j}$, $N_{\mathbb{D}}(q) = 3$, digit set $\{0, 1, 2\}$), the linear
  coefficient $a^2 + 2a - 1 = -1$ in the cubic norm identity (line 329) is negative and
  $1 \pm \mathbf{j}$ admits no positional representation over $\{0, 1, 2\}$ (`not_source_th3h`).
  Strengthening $a \le -2$ to $a \le -3$ yields the exact characterization
  (`isNumberSystem_gaussCanonicalDigitSet_iff`,
  `isNumberSystem_gaussianSubringCanonicalDigitSet_iff`), ensuring $q \le -2$ in
  `SplitComplex ℝ` (`coe_le_neg_two_of_isNumberSystem_gaussianSubringCanonicalDigitSet`).
  See `Papers/arxiv_2207_00355/README.md` (`## Formalization Notes`) for full discussion.
-/

@[expose] public section

namespace Papers.arxiv_2207_00355.Hyperbolic

open SplitComplex
open scoped QuadraticAlgebra Papers.arxiv_2207_00355.Hyperbolic

/-! ### 1. Canonical Digit Sets in `SplitComplex ℤ` and `hyperbolicGaussianSubring` -/

/-- The canonical natural-number digit set
$\mathfrak{N}_0^{\mathbb{D}} = \{0, 1, \dots, |N_{\mathbb{D}}(q)| - 1\}$ in `SplitComplex ℤ`
(empty when $N_{\mathbb{D}}(q) = 0$). -/
def gaussCanonicalDigitSet (q : SplitComplex ℤ) : Set (SplitComplex ℤ) :=
  natDigitSet (SplitComplex ℤ) (QuadraticAlgebra.norm q).natAbs

/-- Definitional unfolding of `gaussCanonicalDigitSet`. -/
theorem gaussCanonicalDigitSet_def (q : SplitComplex ℤ) :
    gaussCanonicalDigitSet q =
      natDigitSet (SplitComplex ℤ) (QuadraticAlgebra.norm q).natAbs := rfl

@[simp, grind =]
theorem mem_gaussCanonicalDigitSet_iff {q r : SplitComplex ℤ} :
    r ∈ gaussCanonicalDigitSet q ↔
      ∃ k : ℕ, k < (QuadraticAlgebra.norm q).natAbs ∧ (k : SplitComplex ℤ) = r := Iff.rfl

/-- Every canonical digit set `gaussCanonicalDigitSet q` is finite. -/
theorem finite_gaussCanonicalDigitSet (q : SplitComplex ℤ) :
    (gaussCanonicalDigitSet q).Finite :=
  finite_natDigitSet (SplitComplex ℤ) (QuadraticAlgebra.norm q).natAbs

/-- Cardinality of `gaussCanonicalDigitSet q`. -/
theorem ncard_gaussCanonicalDigitSet (q : SplitComplex ℤ) :
    (gaussCanonicalDigitSet q).ncard = (QuadraticAlgebra.norm q).natAbs := by
  have hcz : CharZero (SplitComplex ℤ) :=
    ⟨fun m n h ↦ Int.ofNat.inj (by simpa using congrArg QuadraticAlgebra.re h)⟩
  exact ncard_natDigitSet (SplitComplex ℤ) (QuadraticAlgebra.norm q).natAbs

/-- Zero belongs to `gaussCanonicalDigitSet q` if and only if $N_{\mathbb{D}}(q) \neq 0$. -/
theorem zero_mem_gaussCanonicalDigitSet_iff {q : SplitComplex ℤ} :
    (0 : SplitComplex ℤ) ∈ gaussCanonicalDigitSet q ↔ QuadraticAlgebra.norm q ≠ 0 := by
  rw [gaussCanonicalDigitSet_def, zero_mem_natDigitSet_iff, Int.natAbs_pos]

/-- Split-complex conjugation leaves `gaussCanonicalDigitSet` invariant. -/
@[simp, grind =]
theorem gaussCanonicalDigitSet_star (q : SplitComplex ℤ) :
    gaussCanonicalDigitSet (star q) = gaussCanonicalDigitSet q := by
  have hnorm : QuadraticAlgebra.norm (star q) = QuadraticAlgebra.norm q := by
    rw [norm_eq_re_sq_sub_im_sq, norm_eq_re_sq_sub_im_sq]
    simp
  rw [gaussCanonicalDigitSet_def, gaussCanonicalDigitSet_def, hnorm]

/-- The canonical natural-number digit set $\mathfrak{N}_0^{\mathbb{D}}$ on
`hyperbolicGaussianSubring`, transported from `SplitComplex ℤ` via
`splitComplexIntEquivGaussian`. -/
noncomputable def gaussianSubringCanonicalDigitSet (q : hyperbolicGaussianSubring) :
    Set hyperbolicGaussianSubring :=
  splitComplexIntEquivGaussian '' gaussCanonicalDigitSet (splitComplexIntEquivGaussian.symm q)

/-- Definitional unfolding of `gaussianSubringCanonicalDigitSet`. -/
theorem gaussianSubringCanonicalDigitSet_def (q : hyperbolicGaussianSubring) :
    gaussianSubringCanonicalDigitSet q =
      splitComplexIntEquivGaussian ''
        gaussCanonicalDigitSet (splitComplexIntEquivGaussian.symm q) := rfl

/-- Identification of `gaussianSubringCanonicalDigitSet q` with `natDigitSet`. -/
theorem gaussianSubringCanonicalDigitSet_eq_natDigitSet (q : hyperbolicGaussianSubring) :
    gaussianSubringCanonicalDigitSet q =
      natDigitSet hyperbolicGaussianSubring
        (QuadraticAlgebra.norm (splitComplexIntEquivGaussian.symm q)).natAbs := by
  rw [gaussianSubringCanonicalDigitSet_def, gaussCanonicalDigitSet_def]
  exact image_ringHom_natDigitSet splitComplexIntEquivGaussian _

@[simp, grind =]
theorem mem_gaussianSubringCanonicalDigitSet_iff {q r : hyperbolicGaussianSubring} :
    r ∈ gaussianSubringCanonicalDigitSet q ↔
      ∃ k : ℕ, k < (QuadraticAlgebra.norm (splitComplexIntEquivGaussian.symm q)).natAbs ∧
        (k : hyperbolicGaussianSubring) = r := by
  rw [gaussianSubringCanonicalDigitSet_eq_natDigitSet, mem_natDigitSet_iff]

/-- Every canonical digit set `gaussianSubringCanonicalDigitSet q` is finite. -/
theorem finite_gaussianSubringCanonicalDigitSet (q : hyperbolicGaussianSubring) :
    (gaussianSubringCanonicalDigitSet q).Finite := by
  rw [gaussianSubringCanonicalDigitSet_eq_natDigitSet]
  exact finite_natDigitSet hyperbolicGaussianSubring _

/-- Cardinality of `gaussianSubringCanonicalDigitSet q`. -/
theorem ncard_gaussianSubringCanonicalDigitSet (q : hyperbolicGaussianSubring) :
    (gaussianSubringCanonicalDigitSet q).ncard =
      (QuadraticAlgebra.norm (splitComplexIntEquivGaussian.symm q)).natAbs := by
  have hcz : CharZero hyperbolicGaussianSubring :=
    ⟨fun _ _ h ↦ by
      simpa using congrArg (fun x : hyperbolicGaussianSubring ↦ (x : SplitComplex ℝ).re) h⟩
  rw [gaussianSubringCanonicalDigitSet_eq_natDigitSet]
  exact ncard_natDigitSet hyperbolicGaussianSubring _

/-- Zero belongs to `gaussianSubringCanonicalDigitSet q` iff the norm of $q$ is nonzero. -/
theorem zero_mem_gaussianSubringCanonicalDigitSet_iff {q : hyperbolicGaussianSubring} :
    (0 : hyperbolicGaussianSubring) ∈ gaussianSubringCanonicalDigitSet q ↔
      QuadraticAlgebra.norm (splitComplexIntEquivGaussian.symm q) ≠ 0 := by
  rw [gaussianSubringCanonicalDigitSet_eq_natDigitSet, zero_mem_natDigitSet_iff, Int.natAbs_pos]

/-! ### 2. Relation Between $\mathcal{Z}_h$ Canonical Bases and $\mathcal{G}_{\mathbb{D}}$ -/

/-- No canonical number system base $q$ in $\mathcal{Z}_h$ lies in $\mathcal{G}_{\mathbb{D}}$,
since $2\,\mathrm{Im}(q) = \pm 1$ implies $\pi_1(q) \not\equiv \pi_2(q) \pmod 2$. -/
theorem not_mem_gaussInHyperbolicInts_of_isNumberSystem_canonicalDigitSet
    {q : hyperbolicInts} (hq : IsNumberSystem q (canonicalDigitSet q)) :
    q ∉ gaussInHyperbolicInts := by
  intro hmem
  have him : twoIm q = 1 ∨ twoIm q = -1 :=
    ((isNumberSystem_canonicalDigitSet_iff_twoIm q).mp hq).2
  rw [mem_gaussInHyperbolicInts_iff_emod_eq] at hmem
  rw [twoIm_def] at him
  omega

/-- Every hyperbolic Gaussian integer $\upsilon \in \mathcal{G}_{\mathbb{D}} \subseteq
\mathcal{Z}_h$ admits a unique trailing-zero-free representation in any canonical number system
$(q, \mathfrak{N}_0^{\mathbb{D}})$ of $\mathcal{Z}_h$. -/
theorem existsUnique_evalDigits_canonicalDigitSet_of_mem_gaussInHyperbolicInts
    {q : hyperbolicInts} (hq : IsNumberSystem q (canonicalDigitSet q))
    (υ : gaussInHyperbolicInts) :
    ∃! d : List hyperbolicInts,
      (∀ r ∈ d, r ∈ canonicalDigitSet q) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits q d = (υ : hyperbolicInts) :=
  existsUnique_evalDigits_canonicalDigitSet hq (υ : hyperbolicInts)

/-! ### 3. Local Digit-Evaluation and Cubic Reduction Helpers -/

private lemma ext_pi1_pi2_int {x y : SplitComplex ℤ}
    (h1 : pi1RingHom x = pi1RingHom y) (h2 : pi2RingHom x = pi2RingHom y) : x = y := by
  rw [pi1_def, pi1_def] at h1
  rw [pi2_def, pi2_def] at h2
  ext <;> omega

private lemma isRegular_splitComplexInt_of_norm_ne_zero {q : SplitComplex ℤ}
    (hq : QuadraticAlgebra.norm q ≠ 0) : IsRegular q := by
  rw [norm_eq_pi1_mul_pi2, mul_ne_zero_iff] at hq
  have hleft : IsLeftRegular q := fun x y hxy ↦ ext_pi1_pi2_int
    (mul_left_cancel₀ hq.1 (by simpa only [map_mul] using congrArg pi1RingHom hxy))
    (mul_left_cancel₀ hq.2 (by simpa only [map_mul] using congrArg pi2RingHom hxy))
  exact ⟨hleft, fun x y hxy ↦ hleft (by simpa only [mul_comm] using hxy)⟩

private lemma evalDigits_nonneg_int {b : ℤ} (hb : 0 ≤ b) :
    ∀ {d : List ℤ}, (∀ r ∈ d, 0 ≤ r) → 0 ≤ evalDigits b d
  | [], _ => le_rfl
  | r :: tl, hd => by
    rw [evalDigits_cons]
    exact add_nonneg (hd r List.mem_cons_self)
      (mul_nonneg hb (evalDigits_nonneg_int hb (d := tl) fun x hx ↦
        hd x (List.mem_cons_of_mem r hx)))

private lemma evalDigits_eq_zero_of_forall_eq_zero {R : Type*} [Semiring R] (q : R) :
    ∀ {d : List R}, (∀ r ∈ d, r = 0) → evalDigits q d = 0
  | [], _ => rfl
  | r :: tl, hd => by
    rw [evalDigits_cons, hd r List.mem_cons_self,
      evalDigits_eq_zero_of_forall_eq_zero q (d := tl)
        (fun x hx ↦ hd x (List.mem_cons_of_mem r hx)),
      mul_zero, add_zero]

private lemma evalDigits_eq_zero_of_ringHom_int_eq_zero {R : Type*} [CommRing R] (f : R →+* ℤ)
    {q : R} {N : ℕ} (hb : f q ≠ 0) (hN : N ≤ (f q).natAbs) {d : List R}
    (hd : ∀ r ∈ d, r ∈ natDigitSet R N) (hf : f (evalDigits q d) = 0) :
    evalDigits q d = 0 := by
  set b : ℤ := f q
  have hCRS : IsCompleteResidueSystem b (negBaseDigits b) :=
    (isCompleteResidueSystem_negBaseDigits_iff b).mpr hb
  have hd_map : ∀ x ∈ d.map f, x ∈ negBaseDigits b := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_natDigitSet_iff.mp (hd r hr)
    rw [map_natCast, mem_negBaseDigits_iff, ← Int.natCast_natAbs]
    exact ⟨Nat.cast_nonneg k, Int.ofNat_lt.mpr (lt_of_lt_of_le hk hN)⟩
  have hz_mem : ∀ x ∈ List.replicate (d.map f).length (0 : ℤ), x ∈ negBaseDigits b := by
    intro x hx
    rw [List.eq_of_mem_replicate hx, mem_negBaseDigits_iff]
    exact ⟨le_rfl, abs_pos.mpr hb⟩
  have heval_eq : evalDigits b (d.map f) =
      evalDigits b (List.replicate (d.map f).length (0 : ℤ)) := by
    rw [← map_evalDigits f q d, hf, evalDigits_replicate_zero]
  have hlist_eq : d.map f = List.replicate (d.map f).length (0 : ℤ) :=
    hCRS.evalDigits_eq_of_length_eq (IsRegular.of_ne_zero hb) (by simp) hd_map hz_mem heval_eq
  refine evalDigits_eq_zero_of_forall_eq_zero q fun r hr ↦ ?_
  obtain ⟨k, _, rfl⟩ := mem_natDigitSet_iff.mp (hd r hr)
  have hfk : f (k : R) ∈ List.replicate (d.map f).length (0 : ℤ) :=
    hlist_eq ▸ List.mem_map_of_mem hr
  have hk0 : (k : ℤ) = 0 := by
    simpa only [map_natCast] using List.eq_of_mem_replicate hfk
  simp [Int.ofNat.inj hk0]

private def addNatLists : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addNatLists xs ys

private lemma sum_addNatLists : ∀ xs ys : List ℕ, (addNatLists xs ys).sum = xs.sum + ys.sum
  | [], _ => by simp [addNatLists]
  | _ :: _, [] => by simp [addNatLists]
  | _ :: xs, _ :: ys => by simp only [addNatLists, List.sum_cons, sum_addNatLists xs ys]; omega

private lemma evalDigits_addNatLists {R : Type*} [CommRing R] (q : R) :
    ∀ xs ys : List ℕ,
      evalDigits q ((addNatLists xs ys).map Nat.cast) =
        evalDigits q (xs.map Nat.cast) + evalDigits q (ys.map Nat.cast)
  | [], _ => by simp [addNatLists]
  | _ :: _, [] => by simp [addNatLists]
  | _ :: xs, _ :: ys => by
    simp only [addNatLists, List.map_cons, evalDigits_cons, evalDigits_addNatLists q xs ys,
      Nat.cast_add]
    ring

private lemma exists_natDigitSet_evalDigits_of_cubic_id {R : Type*} [CommRing R] {q : R}
    {N A B : ℕ} (hN : 0 < N) (hcubic : (N : R) = q ^ 3 + (A : R) * q ^ 2 + (B : R) * q)
    (hsum : 1 + A + B = N) (φ₁ φ₂ : R →+* ℤ) (hsep : ∀ x : R, φ₁ x = 0 → φ₂ x = 0 → x = 0)
    (hq1 : 2 ≤ (φ₁ q).natAbs) (hq2 : 2 ≤ (φ₂ q).natAbs) (d₀ : List ℕ) :
    ∃ digits : List R,
      (∀ r ∈ digits, r ∈ natDigitSet R N) ∧
        evalDigits q digits = evalDigits q (d₀.map Nat.cast) := by
  let μ : R → ℕ := fun x ↦ (φ₁ x).natAbs + (φ₂ x).natAbs
  suffices hmain : ∀ p : ℕ × ℕ, ∀ d : List ℕ, (d.sum, μ (evalDigits q (d.map Nat.cast))) = p →
      ∃ digits : List R, (∀ r ∈ digits, r ∈ natDigitSet R N) ∧
        evalDigits q digits = evalDigits q (d.map Nat.cast) from hmain _ d₀ rfl
  intro p
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction (C := fun p ↦ ∀ d : List ℕ,
      (d.sum, μ (evalDigits q (d.map Nat.cast))) = p → ∃ digits : List R,
        (∀ r ∈ digits, r ∈ natDigitSet R N) ∧ evalDigits q digits = evalDigits q (d.map Nat.cast))
    p fun p ih d hp ↦ ?_
  set υ : R := evalDigits q (d.map Nat.cast)
  by_cases hυ : υ = 0
  · exact ⟨[], by simp, hυ.symm⟩
  · cases d with
    | nil => exact (hυ (by simp [υ])).elim
    | cons c₀ tl =>
      let r₀ := c₀ % N; let t₀ := c₀ / N
      have hr₀_lt : r₀ < N := Nat.mod_lt c₀ hN
      have hdiv : r₀ + N * t₀ = c₀ := Nat.mod_add_div c₀ N
      let d' : List ℕ := addNatLists tl [t₀ * B, t₀ * A, t₀]
      let υ₁ : R := evalDigits q (d'.map Nat.cast)
      have hd'_sum : r₀ + d'.sum = (c₀ :: tl).sum := by
        simp only [d', sum_addNatLists, List.sum_cons, List.sum_nil]
        calc r₀ + (tl.sum + (t₀ * B + (t₀ * A + (t₀ + 0))))
            = r₀ + (1 + A + B) * t₀ + tl.sum := by ring
          _ = r₀ + N * t₀ + tl.sum := by rw [hsum]
          _ = c₀ + tl.sum := by rw [hdiv]
      have hυ_step : (r₀ : R) + q * υ₁ = υ := by
        have hυ₁ : υ₁ = evalDigits q (tl.map Nat.cast) +
            ((t₀ * B : ℕ) + q * ((t₀ * A : ℕ) + q * ((t₀ : ℕ) + q * 0))) := by
          simp [υ₁, d', evalDigits_addNatLists]
        have hc₀R : (r₀ : R) + (N : R) * (t₀ : R) = (c₀ : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, hdiv]
        calc (r₀ : R) + q * υ₁
            = (r₀ : R) + (q ^ 3 + (A : R) * q ^ 2 + (B : R) * q) * (t₀ : R) +
                q * evalDigits q (tl.map Nat.cast) := by rw [hυ₁]; push_cast; ring
          _ = (r₀ : R) + (N : R) * (t₀ : R) + q * evalDigits q (tl.map Nat.cast) := by
              rw [← hcubic]
          _ = (c₀ : R) + q * evalDigits q (tl.map Nat.cast) := by rw [hc₀R]
          _ = υ := rfl
      have hlex : Prod.Lex (· < ·) (· < ·) (d'.sum, μ υ₁) p := by
        rw [← hp]
        rcases Nat.eq_zero_or_pos r₀ with hr0 | _
        · rw [show d'.sum = (c₀ :: tl).sum by omega]
          refine Prod.Lex.right _ ?_
          dsimp only [μ]
          have hυ_mul : υ = q * υ₁ := by rw [← hυ_step, hr0, Nat.cast_zero, zero_add]
          have hμ₁_pos : 1 ≤ (φ₁ υ₁).natAbs + (φ₂ υ₁).natAbs := by
            by_contra h0
            exact hυ (by rw [hυ_mul, hsep υ₁ (Int.natAbs_eq_zero.mp (by omega))
              (Int.natAbs_eq_zero.mp (by omega)), mul_zero])
          have hmul1 : 2 * (φ₁ υ₁).natAbs ≤ (φ₁ υ).natAbs := by
            rw [hυ_mul, map_mul, Int.natAbs_mul]; exact Nat.mul_le_mul_right _ hq1
          have hmul2 : 2 * (φ₂ υ₁).natAbs ≤ (φ₂ υ).natAbs := by
            rw [hυ_mul, map_mul, Int.natAbs_mul]; exact Nat.mul_le_mul_right _ hq2
          omega
        · exact Prod.Lex.left _ _ (by omega)
      obtain ⟨tlDigits, htlD, htl_eval⟩ := ih (d'.sum, μ υ₁) hlex d' rfl
      refine ⟨(r₀ : R) :: tlDigits, fun r hr ↦ ?_, by rw [evalDigits_cons, htl_eval]; exact hυ_step⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨r₀, hr₀_lt, rfl⟩
      · exact htlD r hmem

private lemma exists_mem_and_dvd_sub_of_exists_evalDigits {R : Type*} [CommRing R] {q : R}
    {N : ℕ} (hN : 0 < N)
    (hexp : ∀ α : R, ∃ d : List R, (∀ r ∈ d, r ∈ natDigitSet R N) ∧ evalDigits q d = α)
    (α : R) : ∃ r ∈ natDigitSet R N, q ∣ α - r := by
  obtain ⟨d, hdD, heval⟩ := hexp α
  cases d with
  | nil =>
    rw [evalDigits_nil] at heval; subst heval
    exact ⟨0, zero_mem_natDigitSet_iff.mpr hN, by simp⟩
  | cons r₀ _ =>
    exact ⟨r₀, hdD r₀ List.mem_cons_self, by rw [← heval]; exact dvd_evalDigits_sub_head q rfl⟩

private def starSplitComplexIntEquiv : SplitComplex ℤ ≃+* SplitComplex ℤ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' z w := by rw [star_mul, mul_comm]
  map_add' := star_add

private lemma image_star_gaussCanonicalDigitSet (q : SplitComplex ℤ) :
    starSplitComplexIntEquiv '' gaussCanonicalDigitSet q = gaussCanonicalDigitSet (star q) := by
  rw [gaussCanonicalDigitSet_star q, gaussCanonicalDigitSet_def]
  exact image_ringHom_natDigitSet starSplitComplexIntEquiv _

/-! ### 4. Boundary Counterexamples and Literal Refutation of Theorem 3.3 -/

/-- Boundary counterexample at $q = -2 + \mathbf{j} \in \mathrm{SplitComplex}\,\mathbb{Z}$:
$\mathfrak{N}_0^{\mathbb{D}} = \{0, 1, 2\}$, yet $1 + \mathbf{j}$ admits no representation in
base $q$ with digits in $\{0, 1, 2\}$, so $(q, \mathfrak{N}_0^{\mathbb{D}})$ is not a number
system for `SplitComplex ℤ`. -/
theorem not_isNumberSystem_gaussCanonicalDigitSet_neg_two_add_omega :
    let q : SplitComplex ℤ := (-2 : SplitComplex ℤ) + QuadraticAlgebra.omega
    gaussCanonicalDigitSet q = {0, 1, 2} ∧
      (∀ d : List (SplitComplex ℤ),
        (∀ r ∈ d, r ∈ gaussCanonicalDigitSet q) →
          evalDigits q d ≠ 1 + QuadraticAlgebra.omega) ∧
      ¬ IsNumberSystem q (gaussCanonicalDigitSet q) := by
  intro q
  have hnorm : (QuadraticAlgebra.norm q).natAbs = 3 := by
    change (QuadraticAlgebra.norm ((-2 : SplitComplex ℤ) + QuadraticAlgebra.omega)).natAbs = 3
    rw [norm_eq_re_sq_sub_im_sq]; simp
  have hset : gaussCanonicalDigitSet q = {0, 1, 2} := by
    ext r
    simp only [mem_gaussCanonicalDigitSet_iff, hnorm, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
      · exact ⟨2, by decide, by simp⟩
  have hpi2_q : pi2RingHom q = -3 := by
    change pi2RingHom ((-2 : SplitComplex ℤ) + QuadraticAlgebra.omega) = -3
    rw [pi2_def]; simp
  have hno : ∀ d : List (SplitComplex ℤ),
      (∀ r ∈ d, r ∈ gaussCanonicalDigitSet q) →
        evalDigits q d ≠ 1 + QuadraticAlgebra.omega := by
    intro d hd heval
    have hd' : ∀ r ∈ d, r ∈ natDigitSet (SplitComplex ℤ) 3 := by
      simpa only [gaussCanonicalDigitSet_def, hnorm] using hd
    have hf0 : pi2RingHom (evalDigits q d) = 0 := by rw [heval, pi2_def]; simp
    have hzero : evalDigits q d = 0 :=
      evalDigits_eq_zero_of_ringHom_int_eq_zero pi2RingHom
        (by rw [hpi2_q]; decide) (by rw [hpi2_q]; decide) hd' hf0
    have h1 : pi1RingHom (evalDigits q d) = 2 := by rw [heval, pi1_def]; simp
    rw [hzero, map_zero] at h1
    omega
  refine ⟨hset, hno, fun hNS ↦ ?_⟩
  obtain ⟨d, hd, heval⟩ := hNS.exists_evalDigits (1 + QuadraticAlgebra.omega)
  exact hno d hd heval

/-- Conjugate boundary counterexample at $q = -2 - \mathbf{j} \in
\mathrm{SplitComplex}\,\mathbb{Z}$: $\mathfrak{N}_0^{\mathbb{D}} = \{0, 1, 2\}$, yet
$1 - \mathbf{j}$ admits no representation in base $q$ with digits in $\{0, 1, 2\}$, so
$(q, \mathfrak{N}_0^{\mathbb{D}})$ is not a number system for `SplitComplex ℤ`. -/
theorem not_isNumberSystem_gaussCanonicalDigitSet_neg_two_sub_omega :
    let q : SplitComplex ℤ := (-2 : SplitComplex ℤ) - QuadraticAlgebra.omega
    gaussCanonicalDigitSet q = {0, 1, 2} ∧
      (∀ d : List (SplitComplex ℤ),
        (∀ r ∈ d, r ∈ gaussCanonicalDigitSet q) →
          evalDigits q d ≠ 1 - QuadraticAlgebra.omega) ∧
      ¬ IsNumberSystem q (gaussCanonicalDigitSet q) := by
  intro q
  obtain ⟨hset₀, hno₀, _⟩ := not_isNumberSystem_gaussCanonicalDigitSet_neg_two_add_omega
  have hstar_q : star q = (-2 : SplitComplex ℤ) + QuadraticAlgebra.omega := by
    change star ((-2 : SplitComplex ℤ) - QuadraticAlgebra.omega) = _; ext <;> simp
  have hset_eq : gaussCanonicalDigitSet q =
      gaussCanonicalDigitSet ((-2 : SplitComplex ℤ) + QuadraticAlgebra.omega) := by
    rw [← hstar_q, gaussCanonicalDigitSet_star]
  have hno : ∀ d : List (SplitComplex ℤ),
      (∀ r ∈ d, r ∈ gaussCanonicalDigitSet q) →
        evalDigits q d ≠ 1 - QuadraticAlgebra.omega := by
    intro d hd heval
    refine hno₀ (d.map starSplitComplexIntEquiv) ?_ ?_
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      rw [← hstar_q, ← image_star_gaussCanonicalDigitSet]
      exact ⟨r, hd r hr, rfl⟩
    · have hmap := map_evalDigits starSplitComplexIntEquiv q d
      change star (evalDigits q d) =
        evalDigits (star q) (d.map starSplitComplexIntEquiv) at hmap
      rw [← hstar_q, ← hmap, heval]
      ext <;> simp
  exact ⟨hset_eq.trans hset₀, hno, fun hNS ↦
    let ⟨d, hd, heval⟩ := hNS.exists_evalDigits (1 - QuadraticAlgebra.omega)
    hno d hd heval⟩

/-- Existence of an integer $a \le -2$ for which $q = a + \mathbf{j}$ with canonical digit set
$\mathfrak{N}_0^{\mathbb{D}}$ is not a number system for `SplitComplex ℤ`. -/
theorem exists_counterexample_th3h_source :
    ∃ a : ℤ, a ≤ -2 ∧
      ¬ IsNumberSystem ((a : SplitComplex ℤ) + QuadraticAlgebra.omega)
        (gaussCanonicalDigitSet ((a : SplitComplex ℤ) + QuadraticAlgebra.omega)) :=
  ⟨-2, le_rfl, by simpa using not_isNumberSystem_gaussCanonicalDigitSet_neg_two_add_omega.2.2⟩

/-- Explicit refutation of the literal compiled statement of Theorem 3.3:
$a \le -2$ is insufficient on the boundary $a = -2$. -/
theorem not_source_th3h :
    ¬ (∀ q : SplitComplex ℤ,
        IsNumberSystem q (gaussCanonicalDigitSet q) ↔
          ∃ a : ℤ, a ≤ -2 ∧
            (q = (a : SplitComplex ℤ) + QuadraticAlgebra.omega ∨
              q = (a : SplitComplex ℤ) - QuadraticAlgebra.omega)) := by
  intro h
  obtain ⟨a, ha, hnot⟩ := exists_counterexample_th3h_source
  exact hnot ((h _).mpr ⟨a, ha, Or.inl rfl⟩)

/-! ### 5. Sharp Characterization of Canonical Number Systems in $\mathcal{G}_{\mathbb{D}}$ -/

private lemma im_dvd_evalDigits_nat_splitComplexInt {q : SplitComplex ℤ} :
    ∀ {d : List (SplitComplex ℤ)},
      (∀ r ∈ d, ∃ k : ℕ, (k : SplitComplex ℤ) = r) → q.im ∣ (evalDigits q d).im
  | [], _ => by simp
  | r :: tl, hd => by
    obtain ⟨k, rfl⟩ := hd r List.mem_cons_self
    have htl : q.im ∣ (evalDigits q tl).im :=
      im_dvd_evalDigits_nat_splitComplexInt fun x hx ↦
        hd x (List.mem_cons_of_mem (k : SplitComplex ℤ) hx)
    rw [evalDigits_cons]
    simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_mul,
      zero_mul, add_zero, zero_add]
    exact dvd_add (dvd_mul_of_dvd_right htl _) (dvd_mul_right _ _)

private lemma exists_natList_evalDigits_splitComplexInt {a : ℤ} (ha : a ≤ -3)
    (υ : SplitComplex ℤ) :
    let q : SplitComplex ℤ := (a : SplitComplex ℤ) + QuadraticAlgebra.omega
    ∃ d : List ℕ, evalDigits q (d.map Nat.cast) = υ := by
  intro q
  have hint : ∀ c : ℤ,
      ∃ dc : List ℕ, evalDigits q (dc.map Nat.cast) = (c : SplitComplex ℤ) := by
    intro c
    by_cases hc : 0 ≤ c
    · refine ⟨[c.toNat], ?_⟩
      simp only [List.map_cons, List.map_nil, evalDigits_cons, evalDigits_nil, mul_zero, add_zero]
      exact_mod_cast Int.toNat_of_nonneg hc
    · let k : ℕ := (-c).toNat
      let c₀ : ℕ := (a ^ 2 - 2).toNat
      let c₁ : ℕ := (-2 * a).toNat
      have hk : (k : ℤ) = -c := Int.toNat_of_nonneg (by omega)
      have hc₀ : (c₀ : ℤ) = a ^ 2 - 2 := Int.toNat_of_nonneg (by nlinarith)
      have hc₁ : (c₁ : ℤ) = -2 * a := Int.toNat_of_nonneg (by omega)
      refine ⟨[k * c₀, k * c₁, k], ?_⟩
      ext <;> simp only [q, List.map_cons, List.map_nil, evalDigits_cons, evalDigits_nil,
          mul_zero, add_zero, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_id, one_mul, zero_mul]
      · push_cast; rw [hk, hc₀, hc₁]; ring
      · push_cast; rw [hk, hc₁]; ring
  obtain ⟨dm, hdm⟩ := hint (υ.re - a * υ.im)
  obtain ⟨dn, hdn⟩ := hint υ.im
  refine ⟨addNatLists dm (0 :: dn), ?_⟩
  rw [evalDigits_addNatLists, hdm, List.map_cons, Nat.cast_zero, evalDigits_cons, zero_add, hdn]
  ext <;> simp only [q, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_id,
    one_mul, zero_mul] <;> ring

private lemma isNumberSystem_gaussCanonicalDigitSet_add_omega {a : ℤ} (ha : a ≤ -3) :
    IsNumberSystem ((a : SplitComplex ℤ) + QuadraticAlgebra.omega)
      (gaussCanonicalDigitSet ((a : SplitComplex ℤ) + QuadraticAlgebra.omega)) := by
  let q : SplitComplex ℤ := (a : SplitComplex ℤ) + QuadraticAlgebra.omega
  have hnorm_val : QuadraticAlgebra.norm q = a ^ 2 - 1 := by
    rw [norm_eq_re_sq_sub_im_sq]; simp [q]
  let N : ℕ := (QuadraticAlgebra.norm q).natAbs
  have hN_int : (N : ℤ) = a ^ 2 - 1 := by
    dsimp only [N]; rw [Int.natCast_natAbs, hnorm_val, abs_of_nonneg (by nlinarith)]
  have hN_pos : 0 < N := by
    have hpos : (0 : ℤ) < (N : ℤ) := by nlinarith
    omega
  let A : ℕ := (-2 * a - 1).toNat
  let B : ℕ := (a ^ 2 + 2 * a - 1).toNat
  have hA_int : (A : ℤ) = -2 * a - 1 := Int.toNat_of_nonneg (by omega)
  have hB_int : (B : ℤ) = a ^ 2 + 2 * a - 1 :=
    Int.toNat_of_nonneg (by nlinarith)
  have hsum : 1 + A + B = N := by omega
  have hsep : ∀ x : SplitComplex ℤ, pi1RingHom x = 0 → pi2RingHom x = 0 → x = 0 :=
    fun x h1 h2 ↦ ext_pi1_pi2_int (by simpa using h1) (by simpa using h2)
  have hpi1_q : pi1RingHom q = a + 1 := by rw [pi1_def]; simp [q]
  have hpi2_q : pi2RingHom q = a - 1 := by rw [pi2_def]; simp [q]
  have hcubic : (N : SplitComplex ℤ) = q ^ 3 + (A : SplitComplex ℤ) * q ^ 2 +
      (B : SplitComplex ℤ) * q := by
    rw [← sub_eq_zero]
    apply hsep <;>
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast,
        hpi1_q, hpi2_q, hN_int, hA_int, hB_int] <;> ring
  have hexp : ∀ υ : SplitComplex ℤ,
      ∃ digits : List (SplitComplex ℤ),
        (∀ r ∈ digits, r ∈ gaussCanonicalDigitSet q) ∧ evalDigits q digits = υ := by
    intro υ
    obtain ⟨d₀, hd₀⟩ := exists_natList_evalDigits_splitComplexInt ha υ
    obtain ⟨digits, hdig, heval⟩ := exists_natDigitSet_evalDigits_of_cubic_id hN_pos hcubic hsum
      pi1RingHom pi2RingHom hsep (by rw [hpi1_q]; omega) (by rw [hpi2_q]; omega) d₀
    exact ⟨digits, fun r hr ↦ by rw [gaussCanonicalDigitSet_def]; exact hdig r hr, heval.trans hd₀⟩
  refine ⟨fun α ↦ ?_, hexp⟩
  obtain ⟨r, hr, hdvd⟩ := exists_mem_and_dvd_sub_of_exists_evalDigits hN_pos
    (fun β ↦ by rw [← gaussCanonicalDigitSet_def]; exact hexp β) α
  rw [← gaussCanonicalDigitSet_def] at hr
  refine ⟨r, ⟨hr, hdvd⟩, ?_⟩
  rintro s ⟨hs, hsdvd⟩
  obtain ⟨k₁, hk₁, rfl⟩ := mem_gaussCanonicalDigitSet_iff.mp hr
  obtain ⟨k₂, hk₂, rfl⟩ := mem_gaussCanonicalDigitSet_iff.mp hs
  have hdiff_dvd : q ∣ (k₂ : SplitComplex ℤ) - (k₁ : SplitComplex ℤ) := by
    rw [show (k₂ : SplitComplex ℤ) - (k₁ : SplitComplex ℤ) = (α - k₁) - (α - k₂) by ring]
    exact dvd_sub hdvd hsdvd
  rcases hdiff_dvd with ⟨κ, hκ⟩
  let m : ℤ := (k₂ : ℤ) - (k₁ : ℤ)
  have hre : m = a * κ.re + κ.im := by
    simpa only [q, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      Int.cast_id, one_mul, zero_mul, add_zero, zero_add, m] using congrArg QuadraticAlgebra.re hκ
  have him0 : 0 = κ.re + a * κ.im := by
    have him_raw := congrArg QuadraticAlgebra.im hκ
    simp only [q, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_natCast, sub_self,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega, Int.cast_id, one_mul, zero_mul, add_zero, zero_add] at him_raw
    linarith
  have hm_prod : m = -(a ^ 2 - 1) * κ.im := by linear_combination hre - a * him0
  have hk₁_lt : (k₁ : ℤ) < a ^ 2 - 1 := by
    have hlt : (k₁ : ℤ) < N := Int.ofNat_lt.mpr hk₁; linarith
  have hk₂_lt : (k₂ : ℤ) < a ^ 2 - 1 := by
    have hlt : (k₂ : ℤ) < N := Int.ofNat_lt.mpr hk₂; linarith
  have hκim0 : κ.im = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
  rw [hκim0, mul_zero] at hm_prod
  have hk_eq : k₂ = k₁ := by omega
  rw [hk_eq]

private lemma le_neg_three_of_isNumberSystem_add_omega {a : ℤ}
    (h : IsNumberSystem ((a : SplitComplex ℤ) + QuadraticAlgebra.omega)
      (gaussCanonicalDigitSet ((a : SplitComplex ℤ) + QuadraticAlgebra.omega))) :
    a ≤ -3 := by
  let q : SplitComplex ℤ := (a : SplitComplex ℤ) + QuadraticAlgebra.omega
  by_contra hgt
  have hge_neg2 : -2 ≤ a := by omega
  by_cases ha_neg2 : a = -2
  · subst ha_neg2
    exact not_isNumberSystem_gaussCanonicalDigitSet_neg_two_add_omega.2.2 (by simpa using h)
  · by_cases ha_neg1 : a = -1
    · subst ha_neg1
      have h0 :
          (QuadraticAlgebra.norm (((-1 : ℤ) : SplitComplex ℤ) + QuadraticAlgebra.omega)).natAbs =
            0 := by rw [norm_eq_re_sq_sub_im_sq]; simp
      have hemp :
          gaussCanonicalDigitSet (((-1 : ℤ) : SplitComplex ℤ) + QuadraticAlgebra.omega) = ∅ := by
        rw [gaussCanonicalDigitSet_def, h0, natDigitSet_zero]
      exact not_isNumberSystem_empty _ (hemp ▸ h)
    · by_cases ha0 : a = 0
      · subst ha0
        have h1 :
            (QuadraticAlgebra.norm (((0 : ℤ) : SplitComplex ℤ) + QuadraticAlgebra.omega)).natAbs =
              1 := by rw [norm_eq_re_sq_sub_im_sq]; simp
        have hsing :
            gaussCanonicalDigitSet (((0 : ℤ) : SplitComplex ℤ) + QuadraticAlgebra.omega) =
              {0} := by rw [gaussCanonicalDigitSet_def, h1, natDigitSet_one]
        exact not_isNumberSystem_singleton_zero _ (hsing ▸ h)
      · obtain ⟨d, hd, heval⟩ := h.exists_evalDigits (-1)
        have hpi1_q : pi1RingHom q = a + 1 := by rw [pi1_def]; simp [q]
        have hge0 : 0 ≤ evalDigits (a + 1) (d.map pi1RingHom) := by
          refine evalDigits_nonneg_int (by omega) fun x hx ↦ ?_
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          obtain ⟨k, _, rfl⟩ := mem_gaussCanonicalDigitSet_iff.mp (hd r hr)
          simp
        have heval_neg1 : evalDigits (a + 1) (d.map pi1RingHom) = -1 := by
          simpa [map_evalDigits, hpi1_q] using congrArg pi1RingHom heval
        omega

/-- **Sharp Theorem 3.3** in `SplitComplex ℤ`:
$(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system for `SplitComplex ℤ` if and only
if $q = a \pm \mathbf{j}$ for some integer $a \le -3$. -/
theorem isNumberSystem_gaussCanonicalDigitSet_iff (q : SplitComplex ℤ) :
    IsNumberSystem q (gaussCanonicalDigitSet q) ↔
      ∃ a : ℤ, a ≤ -3 ∧
        (q = (a : SplitComplex ℤ) + QuadraticAlgebra.omega ∨
          q = (a : SplitComplex ℤ) - QuadraticAlgebra.omega) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨dω, hdω, heval_ω⟩ := h.exists_evalDigits QuadraticAlgebra.omega
    have hdvd1 : q.im ∣ 1 := by
      have hdvd := im_dvd_evalDigits_nat_splitComplexInt (q := q) fun r hr ↦ by
        obtain ⟨k, _, rfl⟩ := mem_gaussCanonicalDigitSet_iff.mp (hdω r hr)
        exact ⟨k, rfl⟩
      rwa [heval_ω, QuadraticAlgebra.im_omega] at hdvd
    have him : q.im = 1 ∨ q.im = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1)
    let a : ℤ := q.re
    rcases him with him1 | him_neg1
    · have hq_eq : q = (a : SplitComplex ℤ) + QuadraticAlgebra.omega := by ext <;> simp [a, him1]
      rw [hq_eq] at h
      exact ⟨a, le_neg_three_of_isNumberSystem_add_omega h, Or.inl hq_eq⟩
    · have hq_eq : q = (a : SplitComplex ℤ) - QuadraticAlgebra.omega := by
        ext <;> simp [a, him_neg1]
      have hstar_q : star q = (a : SplitComplex ℤ) + QuadraticAlgebra.omega := by
        rw [hq_eq]; ext <;> simp
      have hstar_NS : IsNumberSystem (starSplitComplexIntEquiv q)
          (gaussCanonicalDigitSet (star q)) := by
        rw [← image_star_gaussCanonicalDigitSet]
        exact (IsNumberSystem.map_ringEquiv starSplitComplexIntEquiv).mpr h
      change IsNumberSystem (star q) (gaussCanonicalDigitSet (star q)) at hstar_NS
      rw [hstar_q] at hstar_NS
      exact ⟨a, le_neg_three_of_isNumberSystem_add_omega hstar_NS, Or.inr hq_eq⟩
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact isNumberSystem_gaussCanonicalDigitSet_add_omega ha
    · have hstar : starSplitComplexIntEquiv ((a : SplitComplex ℤ) + QuadraticAlgebra.omega) =
          (a : SplitComplex ℤ) - QuadraticAlgebra.omega := by
        change star ((a : SplitComplex ℤ) + QuadraticAlgebra.omega) = _; ext <;> simp
      have hNS := (IsNumberSystem.map_ringEquiv starSplitComplexIntEquiv).mpr
        (isNumberSystem_gaussCanonicalDigitSet_add_omega ha)
      rw [image_star_gaussCanonicalDigitSet] at hNS
      change IsNumberSystem (star ((a : SplitComplex ℤ) + QuadraticAlgebra.omega))
        (gaussCanonicalDigitSet (star ((a : SplitComplex ℤ) + QuadraticAlgebra.omega))) at hNS
      rwa [show star ((a : SplitComplex ℤ) + QuadraticAlgebra.omega) =
        (a : SplitComplex ℤ) - QuadraticAlgebra.omega from hstar] at hNS

/-- Whenever $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system in
`SplitComplex ℤ`, every element $\alpha \in \mathrm{SplitComplex}\,\mathbb{Z}$ admits a unique
trailing-zero-free representation in $\mathfrak{N}_0^{\mathbb{D}}$. -/
theorem existsUnique_evalDigits_gaussCanonicalDigitSet {q : SplitComplex ℤ}
    (hq : IsNumberSystem q (gaussCanonicalDigitSet q)) (α : SplitComplex ℤ) :
    ∃! d : List (SplitComplex ℤ),
      (∀ r ∈ d, r ∈ gaussCanonicalDigitSet q) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits q d = α := by
  have hnorm : QuadraticAlgebra.norm q ≠ 0 := fun h0 ↦
    not_isNumberSystem_empty q (by
      simpa only [gaussCanonicalDigitSet_def, h0, Int.natAbs_zero, natDigitSet_zero] using hq)
  exact hq.existsUnique_evalDigits (isRegular_splitComplexInt_of_norm_ne_zero hnorm)
    (zero_mem_gaussCanonicalDigitSet_iff.mpr hnorm) α

/-- **Sharp Theorem 3.3** on the embedded subring
$\mathcal{G}_{\mathbb{D}} = \mathrm{hyperbolicGaussianSubring} \le
\mathrm{SplitComplex}\,\mathbb{R}$:
$(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system for $\mathcal{G}_{\mathbb{D}}$ if
and only if $q = a \pm \mathbf{j}$ for some integer $a \le -3$. -/
theorem isNumberSystem_gaussianSubringCanonicalDigitSet_iff (q : hyperbolicGaussianSubring) :
    IsNumberSystem q (gaussianSubringCanonicalDigitSet q) ↔
      ∃ a : ℤ, a ≤ -3 ∧
        ((q : SplitComplex ℝ) = (a : SplitComplex ℝ) + QuadraticAlgebra.omega ∨
          (q : SplitComplex ℝ) = (a : SplitComplex ℝ) - QuadraticAlgebra.omega) := by
  let q₀ : SplitComplex ℤ := splitComplexIntEquivGaussian.symm q
  have hq : splitComplexIntEquivGaussian q₀ = q := splitComplexIntEquivGaussian.apply_symm_apply q
  have hiff : IsNumberSystem q (gaussianSubringCanonicalDigitSet q) ↔
      IsNumberSystem q₀ (gaussCanonicalDigitSet q₀) := by
    rw [gaussianSubringCanonicalDigitSet_def]
    simpa only [hq] using (IsNumberSystem.map_ringEquiv splitComplexIntEquivGaussian
      (q := q₀) (D := gaussCanonicalDigitSet q₀))
  rw [hiff, isNumberSystem_gaussCanonicalDigitSet_iff]
  have hcoe : (q : SplitComplex ℝ) = castSplitComplexIntRingHom q₀ := by
    rw [← hq, coe_splitComplexIntEquivGaussian]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hpos | hneg⟩
    · exact ⟨a, ha, Or.inl (by
        rw [hcoe, hpos, map_add, map_intCast, castSplitComplexIntRingHom_omega])⟩
    · exact ⟨a, ha, Or.inr (by
        rw [hcoe, hneg, map_sub, map_intCast, castSplitComplexIntRingHom_omega])⟩
  · rintro ⟨a, ha, hpos | hneg⟩
    · exact ⟨a, ha, Or.inl (castSplitComplexIntRingHom_injective (by
        rw [← hcoe, hpos, map_add, map_intCast, castSplitComplexIntRingHom_omega]))⟩
    · exact ⟨a, ha, Or.inr (castSplitComplexIntRingHom_injective (by
        rw [← hcoe, hneg, map_sub, map_intCast, castSplitComplexIntRingHom_omega]))⟩

/-- Whenever $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system in
`hyperbolicGaussianSubring`, every element $\alpha \in \mathcal{G}_{\mathbb{D}}$ admits a
unique trailing-zero-free representation in $\mathfrak{N}_0^{\mathbb{D}}$. -/
theorem existsUnique_evalDigits_gaussianSubringCanonicalDigitSet
    {q : hyperbolicGaussianSubring}
    (hq : IsNumberSystem q (gaussianSubringCanonicalDigitSet q))
    (α : hyperbolicGaussianSubring) :
    ∃! d : List hyperbolicGaussianSubring,
      (∀ r ∈ d, r ∈ gaussianSubringCanonicalDigitSet q) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits q d = α := by
  let q₀ : SplitComplex ℤ := splitComplexIntEquivGaussian.symm q
  have hqq₀ : splitComplexIntEquivGaussian q₀ = q :=
    splitComplexIntEquivGaussian.apply_symm_apply q
  have hq₀ : IsNumberSystem q₀ (gaussCanonicalDigitSet q₀) := by
    rw [← IsNumberSystem.map_ringEquiv splitComplexIntEquivGaussian, hqq₀,
      ← gaussianSubringCanonicalDigitSet_def]
    exact hq
  have hnorm₀ : QuadraticAlgebra.norm q₀ ≠ 0 := fun h0 ↦
    not_isNumberSystem_empty q₀ (by
      simpa only [gaussCanonicalDigitSet_def, h0, Int.natAbs_zero, natDigitSet_zero] using hq₀)
  have hreg₀ := isRegular_splitComplexInt_of_norm_ne_zero hnorm₀
  have hleft : IsLeftRegular q := fun x y hxy ↦ splitComplexIntEquivGaussian.symm.injective <|
    hreg₀.left (by simpa only [map_mul] using congrArg splitComplexIntEquivGaussian.symm hxy)
  have hreg : IsRegular q :=
    ⟨hleft, fun x y hxy ↦ hleft (by simpa only [mul_comm] using hxy)⟩
  exact hq.existsUnique_evalDigits hreg
    (zero_mem_gaussianSubringCanonicalDigitSet_iff.mpr hnorm₀) α

/-- Every canonical number system base $q$ in `hyperbolicGaussianSubring` satisfies
$q \le -2$ in `SplitComplex ℝ`. -/
theorem coe_le_neg_two_of_isNumberSystem_gaussianSubringCanonicalDigitSet
    {q : hyperbolicGaussianSubring}
    (h : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) :
    (q : SplitComplex ℝ) ≤ -2 := by
  obtain ⟨a, ha, hpos | hneg⟩ := (isNumberSystem_gaussianSubringCanonicalDigitSet_iff q).mp h
  · rw [hpos, le_iff_pi1_le_and_pi2_le]
    have ha_real : (a : ℝ) ≤ -3 := by exact_mod_cast ha
    simp only [map_add, map_intCast, pi1RingHom_omega, pi2RingHom_omega, map_neg, map_ofNat]
    exact ⟨by linarith, by linarith⟩
  · rw [hneg, le_iff_pi1_le_and_pi2_le]
    have ha_real : (a : ℝ) ≤ -3 := by exact_mod_cast ha
    simp only [map_sub, map_intCast, pi1RingHom_omega, pi2RingHom_omega, map_neg, map_ofNat]
    exact ⟨by linarith, by linarith⟩

/-- Non-vacuity witness: $q = -3 + \mathbf{j}$ ($N_{\mathbb{D}}(q) = 8$, digit set
$\{0, 1, \dots, 7\}$) forms a canonical number system for `SplitComplex ℤ`. -/
theorem isNumberSystem_gaussCanonicalDigitSet_neg_three_add_omega :
    IsNumberSystem ((-3 : SplitComplex ℤ) + QuadraticAlgebra.omega)
      (gaussCanonicalDigitSet ((-3 : SplitComplex ℤ) + QuadraticAlgebra.omega)) :=
  (isNumberSystem_gaussCanonicalDigitSet_iff _).mpr ⟨-3, le_rfl, Or.inl rfl⟩

end Papers.arxiv_2207_00355.Hyperbolic
