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

public import Papers.arxiv_2207_00355.HyperbolicIntegers
public import Papers.arxiv_2207_00355.NumberSystem

/-!
# Number Systems and Canonical Number Systems in Hyperbolic Integers

This module formalizes Section 3.1 of Sayed Kossentini, *Radix form in Hyperbolic and Dual
numbers* (`arXiv:2207.00355v1`), characterizing positional number systems in the ring of hyperbolic
integers $\mathcal{Z}_h = \mathbb{Z}\mathbf{e}_1 + \mathbb{Z}\mathbf{e}_2$
(`Papers.arxiv_2207_00355.Hyperbolic.hyperbolicInts`) with respect to the order-interval digit
set $\mathfrak{N}_h$ (`hyperbolicDigitSet`) and the canonical natural-number digit set
$\mathfrak{N}_0^{\mathbb{D}}$ (`canonicalDigitSet`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2207_00355.Hyperbolic`:

- **Digit sets and residue-system properties**:
  `hyperbolicDigitSet`, `hyperbolicDigitSet_def`, `mem_hyperbolicDigitSet_iff`,
  `finite_hyperbolicDigitSet`, `ncard_hyperbolicDigitSet`,
  `isCompleteResidueSystem_hyperbolicDigitSet_iff`, `two_le_ncard_hyperbolicDigitSet_iff`,
  `hyperbolicDigitSet_of_abs_eq_two`, `canonicalDigitSet`, `canonicalDigitSet_def`,
  `mem_canonicalDigitSet_iff`, `finite_canonicalDigitSet`, `ncard_canonicalDigitSet`.
- **Order-interval number systems $(q, \mathfrak{N}_h)$ in $\mathcal{Z}_h$**:
  `isNumberSystem_hyperbolicDigitSet_iff`, `existsUnique_evalDigits_hyperbolicDigitSet`,
  `coe_le_neg_two_of_isNumberSystem_hyperbolicDigitSet`,
  `isNumberSystem_hyperbolicDigitSet_neg_two`.
- **Canonical number systems $(q, \mathfrak{N}_0^{\mathbb{D}})$ in $\mathcal{Z}_h$**:
  `not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂`,
  `not_isNumberSystem_canonicalDigitSet_neg_two_e₁_sub_e₂`,
  `exists_counterexample_th2h_source`, `not_source_th2h`,
  `isNumberSystem_canonicalDigitSet_iff_twoIm`, `isNumberSystem_canonicalDigitSet_iff`,
  `isNumberSystem_canonicalDigitSet_iff_intNorm_gt_two`,
  `existsUnique_evalDigits_canonicalDigitSet`,
  `coe_le_neg_two_of_isNumberSystem_canonicalDigitSet`,
  `isNumberSystem_canonicalDigitSet_example`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.00355v1`), Section 3
(lines 187–319):
-  (eq. 3.1) and residue-system characterization (line 198):
  `hyperbolicDigitSet`, `isCompleteResidueSystem_hyperbolicDigitSet_iff`,
  `two_le_ncard_hyperbolicDigitSet_iff`, `hyperbolicDigitSet_of_abs_eq_two`.
-  (eq. 3.2): `canonicalDigitSet`.
-  (Theorem 3.1, line 199): `isNumberSystem_hyperbolicDigitSet_iff`,
  `existsUnique_evalDigits_hyperbolicDigitSet`,
  `coe_le_neg_two_of_isNumberSystem_hyperbolicDigitSet`,
  `isNumberSystem_hyperbolicDigitSet_neg_two`.
-  (Theorem 3.2, line 229):
  `not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂`,
  `not_isNumberSystem_canonicalDigitSet_neg_two_e₁_sub_e₂`,
  `exists_counterexample_th2h_source`, `not_source_th2h`,
  `isNumberSystem_canonicalDigitSet_iff_twoIm`, `isNumberSystem_canonicalDigitSet_iff`,
  `isNumberSystem_canonicalDigitSet_iff_intNorm_gt_two`,
  `existsUnique_evalDigits_canonicalDigitSet`,
  `coe_le_neg_two_of_isNumberSystem_canonicalDigitSet`,
  `isNumberSystem_canonicalDigitSet_example`.

## Formalization Notes

- **Boundary cases in  (, lines 229–234)**: The compiled statement
  claims that $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a number system in $\mathcal{Z}_h$ iff
  $q \le 0$, $N_{\mathbb{D}}(q) \ge 2$, and $2\,\mathrm{Im}(q) = \pm 1$. This includes the two
  boundary elements $q = -\mathbf{e}_1 - 2\mathbf{e}_2$ and $q = -2\mathbf{e}_1 - \mathbf{e}_2$
  ($N_{\mathbb{D}}(q) = 2$, digit set $\{0, 1\}$), for which $\mathbf{e}_1$ (respectively
  $\mathbf{e}_2$) admits no positional expansion (`not_source_th2h`,
  `not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂`,
  `not_isNumberSystem_canonicalDigitSet_neg_two_e₁_sub_e₂`). Strengthening $q \le 0$ with
  $N_{\mathbb{D}}(q) \ge 2$ to $q \le -2$ (equivalently $q \le 0$ and $N_{\mathbb{D}}(q) > 2$)
  yields the exact necessary and sufficient condition (`isNumberSystem_canonicalDigitSet_iff`,
  `isNumberSystem_canonicalDigitSet_iff_intNorm_gt_two`).
-/

@[expose] public section

namespace Papers.arxiv_2207_00355.Hyperbolic

open SplitComplex
open scoped QuadraticAlgebra Papers.arxiv_2207_00355.Hyperbolic

/-! ### 1. Digit Sets and Basic Residue-System Properties -/

/-- The order-interval digit set
$\mathfrak{N}_h = \{\nu \in \mathcal{Z}_h : 0 \le \nu \le |q| - 1\}$ associated with a hyperbolic
integer base $q \in \mathcal{Z}_h$. -/
noncomputable def hyperbolicDigitSet (q : hyperbolicInts) : Set hyperbolicInts :=
  {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |q| - 1}

/-- Definitional unfolding of `hyperbolicDigitSet`. -/
theorem hyperbolicDigitSet_def (q : hyperbolicInts) :
    hyperbolicDigitSet q = {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |q| - 1} := rfl

@[simp, grind =]
theorem mem_hyperbolicDigitSet_iff {q ν : hyperbolicInts} :
    ν ∈ hyperbolicDigitSet q ↔ 0 ≤ ν ∧ ν ≤ |q| - 1 := Iff.rfl

/-- Every order-interval digit set `hyperbolicDigitSet q` is finite. -/
theorem finite_hyperbolicDigitSet (q : hyperbolicInts) : (hyperbolicDigitSet q).Finite :=
  finite_Icc_abs_sub_one q

private lemma hyperbolicDigitSet_eq_empty_of_intNorm_eq_zero {q : hyperbolicInts}
    (hq : intNorm q = 0) : hyperbolicDigitSet q = ∅ := by
  rw [intNorm_def, mul_eq_zero] at hq
  ext ν
  simp only [mem_hyperbolicDigitSet_iff, Set.mem_empty_iff_false, iff_false, not_and,
    le_hyperbolicInts_iff_pi1Int_and_pi2Int, pi1Int_zero, pi2Int_zero, pi1Int_sub, pi2Int_sub,
    pi1Int_abs, pi2Int_abs, pi1Int_one, pi2Int_one]
  rcases hq with h1 | h2 <;> intro h0
  · rw [h1, abs_zero]
    omega
  · rw [h2, abs_zero]
    omega

/-- For every $q \in \mathcal{Z}_h$, the cardinality of `hyperbolicDigitSet q` equals
$(N_{\mathbb{D}}(|q|)).\mathrm{toNat}$. -/
theorem ncard_hyperbolicDigitSet (q : hyperbolicInts) :
    (hyperbolicDigitSet q).ncard = (intNorm |q|).toNat := by
  by_cases hq : intNorm q = 0
  · rw [hyperbolicDigitSet_eq_empty_of_intNorm_eq_zero hq, Set.ncard_empty, intNorm_abs, hq,
      abs_zero, Int.toNat_zero]
  · exact ncard_Icc_abs_sub_one hq

/-- The order-interval digit set $\mathfrak{N}_h$ is a complete residue system modulo $q$ in
$\mathcal{Z}_h$ if and only if $N_{\mathbb{D}}(q) \neq 0$. -/
theorem isCompleteResidueSystem_hyperbolicDigitSet_iff (q : hyperbolicInts) :
    IsCompleteResidueSystem q (hyperbolicDigitSet q) ↔ intNorm q ≠ 0 := by
  refine ⟨fun h hq ↦ ?_, fun hq α ↦ ?_⟩
  · rw [hyperbolicDigitSet_eq_empty_of_intNorm_eq_zero hq] at h
    exact Set.not_nonempty_empty h.nonempty
  · obtain ⟨⟨τ, φ⟩, ⟨hdiv, hτ0, hτle⟩, huniq⟩ := existsUnique_div_mod_hyperbolicInts hq α
    dsimp only at hdiv hτ0 hτle
    refine ⟨τ, ⟨⟨hτ0, hτle⟩, ⟨φ, by linear_combination hdiv⟩⟩, ?_⟩
    rintro s ⟨⟨hs0, hsle⟩, ⟨ψ, hψ⟩⟩
    have heq : (s, ψ) = (τ, φ) :=
      huniq (s, ψ) ⟨by linear_combination hψ, hs0, hsle⟩
    exact congrArg Prod.fst heq

/-- The order-interval digit set $\mathfrak{N}_h$ contains at least two elements if and only if
$N_{\mathbb{D}}(|q|) \ge 2$. -/
theorem two_le_ncard_hyperbolicDigitSet_iff (q : hyperbolicInts) :
    2 ≤ (hyperbolicDigitSet q).ncard ↔ 2 ≤ intNorm |q| := by
  rw [ncard_hyperbolicDigitSet, intNorm_abs]
  have h0 : 0 ≤ |intNorm q| := abs_nonneg (intNorm q)
  omega

/-- Whenever $|q| = 2$ in $\mathcal{Z}_h$, the digit set $\mathfrak{N}_h$ consists of the four
idempotent digits $\{0, 1, \mathbf{e}_1, \mathbf{e}_2\}$. -/
theorem hyperbolicDigitSet_of_abs_eq_two {q : hyperbolicInts} (hq : |q| = 2) :
    hyperbolicDigitSet q = {0, 1, e₁Int, e₂Int} := by
  have hpi1_2 : pi1Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi1Int_natCast 2
  have hpi2_2 : pi2Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi2Int_natCast 2
  ext ν
  simp only [mem_hyperbolicDigitSet_iff, hq, Set.mem_insert_iff, Set.mem_singleton_iff,
    le_hyperbolicInts_iff_pi1Int_and_pi2Int, pi1Int_zero, pi2Int_zero, pi1Int_sub, pi2Int_sub,
    hpi1_2, hpi2_2, pi1Int_one, pi2Int_one]
  constructor
  · rintro ⟨⟨h1_0, h2_0⟩, ⟨h1_le, h2_le⟩⟩
    have h1 : pi1Int ν = 0 ∨ pi1Int ν = 1 := by omega
    have h2 : pi2Int ν = 0 ∨ pi2Int ν = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2))
    · exact Or.inr (Or.inr (Or.inr (ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2))))
    · exact Or.inr (Or.inr (Or.inl (ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2))))
    · exact Or.inr (Or.inl (ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2)))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- The canonical natural-number digit set $\mathfrak{N}_0^{\mathbb{D}} = \{0, 1, \dots,
N_{\mathbb{D}}(|q|) - 1\}$ in `hyperbolicInts` (empty when $N_{\mathbb{D}}(q) = 0$). -/
noncomputable def canonicalDigitSet (q : hyperbolicInts) : Set hyperbolicInts :=
  natDigitSet hyperbolicInts (intNorm |q|).toNat

/-- Definitional unfolding of `canonicalDigitSet`. -/
theorem canonicalDigitSet_def (q : hyperbolicInts) :
    canonicalDigitSet q = natDigitSet hyperbolicInts (intNorm |q|).toNat := rfl

@[simp, grind =]
theorem mem_canonicalDigitSet_iff {q r : hyperbolicInts} :
    r ∈ canonicalDigitSet q ↔ ∃ k : ℕ, k < (intNorm |q|).toNat ∧ (k : hyperbolicInts) = r :=
  Iff.rfl

/-- Every canonical digit set `canonicalDigitSet q` is finite. -/
theorem finite_canonicalDigitSet (q : hyperbolicInts) : (canonicalDigitSet q).Finite :=
  finite_natDigitSet hyperbolicInts (intNorm |q|).toNat

private instance instCharZeroHyperbolicInts : CharZero hyperbolicInts :=
  ⟨fun m n h ↦ Int.ofNat.inj (by simpa using congrArg pi1Int h)⟩

/-- Cardinality of `canonicalDigitSet q`. -/
theorem ncard_canonicalDigitSet (q : hyperbolicInts) :
    (canonicalDigitSet q).ncard = (intNorm |q|).toNat :=
  ncard_natDigitSet hyperbolicInts (intNorm |q|).toNat

/-! ### 2. Shared Digit-Evaluation and Reduction Helpers -/

@[simp]
private lemma pi1Int_ofNat (n : ℕ) [n.AtLeastTwo] :
    pi1Int (ofNat(n) : hyperbolicInts) = OfNat.ofNat n := by
  rw [← pi1IntRingHom_apply]
  exact map_ofNat pi1IntRingHom n

@[simp]
private lemma pi2Int_ofNat (n : ℕ) [n.AtLeastTwo] :
    pi2Int (ofNat(n) : hyperbolicInts) = OfNat.ofNat n := by
  rw [← pi2IntRingHom_apply]
  exact map_ofNat pi2IntRingHom n

private lemma isRegular_of_intNorm_ne_zero {q : hyperbolicInts} (hq : intNorm q ≠ 0) :
    IsRegular q := by
  have hb₁ : pi1Int q ≠ 0 := left_ne_zero_of_mul (intNorm_def q ▸ hq)
  have hb₂ : pi2Int q ≠ 0 := right_ne_zero_of_mul (intNorm_def q ▸ hq)
  refine ⟨fun a b hab ↦ ext_pi1Int_pi2Int ?_ ?_, fun a b hab ↦ ext_pi1Int_pi2Int ?_ ?_⟩
  · have h1 : pi1Int q * pi1Int a = pi1Int q * pi1Int b := by
      simpa only [pi1Int_mul] using congrArg pi1Int hab
    exact mul_left_cancel₀ hb₁ h1
  · have h2 : pi2Int q * pi2Int a = pi2Int q * pi2Int b := by
      simpa only [pi2Int_mul] using congrArg pi2Int hab
    exact mul_left_cancel₀ hb₂ h2
  · have h1 : pi1Int a * pi1Int q = pi1Int b * pi1Int q := by
      simpa only [pi1Int_mul] using congrArg pi1Int hab
    exact mul_right_cancel₀ hb₁ h1
  · have h2 : pi2Int a * pi2Int q = pi2Int b * pi2Int q := by
      simpa only [pi2Int_mul] using congrArg pi2Int hab
    exact mul_right_cancel₀ hb₂ h2

private lemma evalDigits_nonneg_int {b : ℤ} (hb : 0 ≤ b) :
    ∀ {d : List ℤ}, (∀ r ∈ d, 0 ≤ r) → 0 ≤ evalDigits b d
  | [], _ => le_rfl
  | r :: tl, hd => by
    rw [evalDigits_cons]
    exact add_nonneg (hd r List.mem_cons_self)
      (mul_nonneg hb (evalDigits_nonneg_int hb fun x hx ↦ hd x (List.mem_cons_of_mem r hx)))

private lemma evalDigits_eq_zero_of_forall_eq_zero {R : Type*} [Semiring R] (q : R) :
    ∀ {d : List R}, (∀ r ∈ d, r = 0) → evalDigits q d = 0
  | [], _ => evalDigits_nil q
  | r :: tl, hd => by
    rw [evalDigits_cons, hd r List.mem_cons_self,
      evalDigits_eq_zero_of_forall_eq_zero q (fun x hx ↦ hd x (List.mem_cons_of_mem r hx)),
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
  have hk_zero : k = 0 := Int.ofNat.inj hk0
  simp [hk_zero]

private def addNatLists : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addNatLists xs ys

private lemma sum_addNatLists :
    ∀ xs ys : List ℕ, (addNatLists xs ys).sum = xs.sum + ys.sum
  | [], ys => by simp [addNatLists]
  | x :: xs, [] => by simp [addNatLists]
  | x :: xs, y :: ys => by
    simp only [addNatLists, List.sum_cons, sum_addNatLists xs ys]
    omega

private lemma evalDigits_addNatLists {R : Type*} [CommRing R] (q : R) :
    ∀ xs ys : List ℕ,
      evalDigits q ((addNatLists xs ys).map Nat.cast) =
        evalDigits q (xs.map Nat.cast) + evalDigits q (ys.map Nat.cast)
  | [], ys => by simp [addNatLists]
  | x :: xs, [] => by simp [addNatLists]
  | x :: xs, y :: ys => by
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
  let wf := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  suffices hmain : ∀ p : ℕ × ℕ, ∀ d : List ℕ,
      (d.sum, μ (evalDigits q (d.map Nat.cast))) = p →
      ∃ digits : List R,
        (∀ r ∈ digits, r ∈ natDigitSet R N) ∧
          evalDigits q digits = evalDigits q (d.map Nat.cast) from
    hmain _ d₀ rfl
  intro p
  refine wf.induction
    (C := fun p ↦ ∀ d : List ℕ,
      (d.sum, μ (evalDigits q (d.map Nat.cast))) = p →
      ∃ digits : List R,
        (∀ r ∈ digits, r ∈ natDigitSet R N) ∧
          evalDigits q digits = evalDigits q (d.map Nat.cast))
    p fun p ih d hp ↦ ?_
  set υ : R := evalDigits q (d.map Nat.cast)
  by_cases hυ : υ = 0
  · exact ⟨[], by simp, hυ.symm⟩
  · cases d with
    | nil => exact (hυ (by simp [υ])).elim
    | cons c₀ tl =>
      let r₀ : ℕ := c₀ % N
      let t₀ : ℕ := c₀ / N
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
                q * evalDigits q (tl.map Nat.cast) := by
              rw [hυ₁]
              push_cast
              ring
          _ = (r₀ : R) + (N : R) * (t₀ : R) + q * evalDigits q (tl.map Nat.cast) := by
              rw [← hcubic]
          _ = (c₀ : R) + q * evalDigits q (tl.map Nat.cast) := by rw [hc₀R]
          _ = υ := rfl
      have hlex : Prod.Lex (· < ·) (· < ·) (d'.sum, μ υ₁) p := by
        rw [← hp]
        rcases Nat.eq_zero_or_pos r₀ with hr0 | hr_pos
        · have hsum_eq : d'.sum = (c₀ :: tl).sum := by omega
          rw [hsum_eq]
          refine Prod.Lex.right _ ?_
          dsimp only [μ]
          have hυ_mul : υ = q * υ₁ := by
            rw [← hυ_step, hr0, Nat.cast_zero, zero_add]
          have hμ₁_pos : 1 ≤ (φ₁ υ₁).natAbs + (φ₂ υ₁).natAbs := by
            by_contra h0
            have h1 : φ₁ υ₁ = 0 := Int.natAbs_eq_zero.mp (by omega)
            have h2 : φ₂ υ₁ = 0 := Int.natAbs_eq_zero.mp (by omega)
            have hυ₁0 : υ₁ = 0 := hsep υ₁ h1 h2
            exact hυ (by rw [hυ_mul, hυ₁0, mul_zero])
          have hmul1 : 2 * (φ₁ υ₁).natAbs ≤ (φ₁ υ).natAbs := by
            rw [hυ_mul, map_mul, Int.natAbs_mul]
            exact Nat.mul_le_mul_right _ hq1
          have hmul2 : 2 * (φ₂ υ₁).natAbs ≤ (φ₂ υ).natAbs := by
            rw [hυ_mul, map_mul, Int.natAbs_mul]
            exact Nat.mul_le_mul_right _ hq2
          omega
        · exact Prod.Lex.left _ _ (by omega)
      obtain ⟨tlDigits, htlD, htl_eval⟩ := ih (d'.sum, μ υ₁) hlex d' rfl
      refine ⟨(r₀ : R) :: tlDigits, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨r₀, hr₀_lt, rfl⟩
        · exact htlD r hmem
      · rw [evalDigits_cons, htl_eval]
        exact hυ_step

private lemma exists_mem_and_dvd_sub_of_exists_evalDigits {R : Type*} [CommRing R] {q : R}
    {N : ℕ} (hN : 0 < N)
    (hexp : ∀ α : R, ∃ d : List R, (∀ r ∈ d, r ∈ natDigitSet R N) ∧ evalDigits q d = α)
    (α : R) :
    ∃ r ∈ natDigitSet R N, q ∣ α - r := by
  obtain ⟨d, hdD, heval⟩ := hexp α
  cases d with
  | nil =>
    rw [evalDigits_nil] at heval
    subst heval
    exact ⟨0, zero_mem_natDigitSet_iff.mpr hN, by simp⟩
  | cons r₀ tl =>
    refine ⟨r₀, hdD r₀ List.mem_cons_self, ?_⟩
    rw [← heval]
    exact dvd_evalDigits_sub_head q rfl

/-! ### 3. Number Systems $(q, \mathfrak{N}_h)$ in $\mathcal{Z}_h$ -/

private lemma conjInt_le_conjInt_iff (υ w : hyperbolicInts) :
    conjInt υ ≤ conjInt w ↔ υ ≤ w := by
  rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, le_hyperbolicInts_iff_pi1Int_and_pi2Int,
    pi1Int_conjInt, pi2Int_conjInt, pi1Int_conjInt, pi2Int_conjInt, and_comm]

private lemma conjInt_abs (q : hyperbolicInts) : conjInt |q| = |conjInt q| := by
  apply ext_pi1Int_pi2Int <;> simp

private lemma image_conjInt_hyperbolicDigitSet (q : hyperbolicInts) :
    conjInt '' hyperbolicDigitSet q = hyperbolicDigitSet (conjInt q) := by
  ext ν
  simp only [Set.mem_image, mem_hyperbolicDigitSet_iff]
  constructor
  · rintro ⟨μ, ⟨h0, hle⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using (conjInt_le_conjInt_iff 0 μ).mpr h0
    · have h1 := (conjInt_le_conjInt_iff μ (|q| - 1)).mpr hle
      rwa [map_sub, map_one, conjInt_abs] at h1
  · rintro ⟨h0, hle⟩
    refine ⟨conjInt ν, ⟨?_, ?_⟩, conjInt_conjInt ν⟩
    · have h0' : conjInt 0 ≤ conjInt (conjInt ν) := by simpa using h0
      exact (conjInt_le_conjInt_iff 0 (conjInt ν)).mp h0'
    · have h1 : conjInt (conjInt ν) ≤ conjInt (|q| - 1) := by
        rw [conjInt_conjInt, map_sub, map_one, conjInt_abs]
        exact hle
      exact (conjInt_le_conjInt_iff (conjInt ν) (|q| - 1)).mp h1

private lemma pi1Int_le_neg_two_of_isNumberSystem_hyperbolicDigitSet {q : hyperbolicInts}
    (h : IsNumberSystem q (hyperbolicDigitSet q)) : pi1Int q ≤ -2 := by
  have hnorm : intNorm q ≠ 0 :=
    (isCompleteResidueSystem_hyperbolicDigitSet_iff q).mp h.isCompleteResidueSystem
  have hne0 : pi1Int q ≠ 0 := left_ne_zero_of_mul (intNorm_def q ▸ hnorm)
  by_contra hgt
  have hge_neg1 : -1 ≤ pi1Int q := by omega
  rcases eq_or_lt_of_le hge_neg1 with hneg1 | hgt_neg1
  · obtain ⟨d, hd, heval⟩ := h.exists_evalDigits e₁Int
    have hmap0 : ∀ x ∈ d.map pi1IntRingHom, x = 0 := by
      intro x hx
      obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hx
      have hνD := hd ν hν
      rw [mem_hyperbolicDigitSet_iff, le_hyperbolicInts_iff_pi1Int_and_pi2Int,
        le_hyperbolicInts_iff_pi1Int_and_pi2Int] at hνD
      have habs1 : |(-1 : ℤ)| = 1 := rfl
      simp only [pi1Int_zero, pi1Int_sub, pi1Int_abs, pi1Int_one, ← hneg1, habs1] at hνD
      simp only [pi1IntRingHom_apply]
      omega
    have heval0 : evalDigits (pi1Int q) (d.map pi1IntRingHom) = 0 :=
      evalDigits_eq_zero_of_forall_eq_zero (pi1Int q) hmap0
    have heval1 : evalDigits (pi1Int q) (d.map pi1IntRingHom) = 1 := by
      simpa [map_evalDigits] using congrArg pi1IntRingHom heval
    omega
  · have hpos : 0 ≤ pi1Int q := by omega
    obtain ⟨d, hd, heval⟩ := h.exists_evalDigits (-e₁Int)
    have hnonneg : ∀ x ∈ d.map pi1IntRingHom, 0 ≤ x := by
      intro x hx
      obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hx
      have hνD := hd ν hν
      rw [mem_hyperbolicDigitSet_iff, le_hyperbolicInts_iff_pi1Int_and_pi2Int] at hνD
      simpa using hνD.1.1
    have hge0 : 0 ≤ evalDigits (pi1Int q) (d.map pi1IntRingHom) :=
      evalDigits_nonneg_int hpos hnonneg
    have heval_neg1 : evalDigits (pi1Int q) (d.map pi1IntRingHom) = -1 := by
      simpa [map_evalDigits] using congrArg pi1IntRingHom heval
    omega

private lemma map_pi1Int_zipWith_e₁_e₂ :
    ∀ (l₁ l₂ : List ℤ), l₁.length = l₂.length →
      (List.zipWith (fun r s : ℤ ↦ r • e₁Int + s • e₂Int) l₁ l₂).map pi1IntRingHom = l₁
  | [], [], _ => rfl
  | r :: tl₁, s :: tl₂, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zipWith_cons_cons, List.map_cons, map_add, map_zsmul, pi1IntRingHom_apply,
      pi1Int_e₁Int, pi1Int_e₂Int, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [map_pi1Int_zipWith_e₁_e₂ tl₁ tl₂ hlen]

private lemma map_pi2Int_zipWith_e₁_e₂ :
    ∀ (l₁ l₂ : List ℤ), l₁.length = l₂.length →
      (List.zipWith (fun r s : ℤ ↦ r • e₁Int + s • e₂Int) l₁ l₂).map pi2IntRingHom = l₂
  | [], [], _ => rfl
  | r :: tl₁, s :: tl₂, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zipWith_cons_cons, List.map_cons, map_add, map_zsmul, pi2IntRingHom_apply,
      pi2Int_e₁Int, pi2Int_e₂Int, smul_eq_mul, mul_one, mul_zero, zero_add]
    rw [map_pi2Int_zipWith_e₁_e₂ tl₁ tl₂ hlen]

private lemma mem_zipWith_of_mem {α β γ : Type*} {f : α → β → γ} {z : γ} :
    ∀ {l₁ : List α} {l₂ : List β},
      z ∈ List.zipWith f l₁ l₂ → ∃ a ∈ l₁, ∃ b ∈ l₂, f a b = z
  | [], _, hz => by simp at hz
  | _, [], hz => by simp at hz
  | a :: tl₁, b :: tl₂, hz => by
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha', b', hb', rfl⟩ := mem_zipWith_of_mem hmem
      exact ⟨a', List.mem_cons_of_mem a ha', b', List.mem_cons_of_mem b hb', rfl⟩

/-- **Theorem 3.1**: a pair $(q, \mathfrak{N}_h)$ is a number system for
$\mathcal{Z}_h$ if and only if $q \le -2$. -/
theorem isNumberSystem_hyperbolicDigitSet_iff (q : hyperbolicInts) :
    IsNumberSystem q (hyperbolicDigitSet q) ↔ q ≤ -2 := by
  have hpi1_neg2 : pi1Int (-2 : hyperbolicInts) = -2 := by simp
  have hpi2_neg2 : pi2Int (-2 : hyperbolicInts) = -2 := by simp
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · have h1 : pi1Int q ≤ -2 := pi1Int_le_neg_two_of_isNumberSystem_hyperbolicDigitSet h
    have hconj : IsNumberSystem (conjInt q) (hyperbolicDigitSet (conjInt q)) := by
      rw [← image_conjInt_hyperbolicDigitSet]
      exact (IsNumberSystem.map_ringEquiv conjInt).mpr h
    have h2 : pi2Int q ≤ -2 := by
      simpa using pi1Int_le_neg_two_of_isNumberSystem_hyperbolicDigitSet hconj
    rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, hpi1_neg2, hpi2_neg2]
    exact ⟨h1, h2⟩
  · rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, hpi1_neg2, hpi2_neg2] at hq
    obtain ⟨hb₁, hb₂⟩ := hq
    have hnorm : intNorm q ≠ 0 := by
      rw [intNorm_def]
      exact mul_ne_zero (by omega) (by omega)
    refine ⟨(isCompleteResidueSystem_hyperbolicDigitSet_iff q).mpr hnorm, fun υ ↦ ?_⟩
    obtain ⟨d₁, hd₁, heval₁⟩ :=
      ((isNumberSystem_negBaseDigits_iff (pi1Int q)).mpr hb₁).exists_evalDigits (pi1Int υ)
    obtain ⟨d₂, hd₂, heval₂⟩ :=
      ((isNumberSystem_negBaseDigits_iff (pi2Int q)).mpr hb₂).exists_evalDigits (pi2Int υ)
    let L : ℕ := max d₁.length d₂.length
    let d₁' : List ℤ := d₁ ++ List.replicate (L - d₁.length) 0
    let d₂' : List ℤ := d₂ ++ List.replicate (L - d₂.length) 0
    have hlen : d₁'.length = d₂'.length := by
      simp only [d₁', d₂', List.length_append, List.length_replicate]
      omega
    have hd₁' : ∀ r ∈ d₁', 0 ≤ r ∧ r ≤ |pi1Int q| - 1 := by
      intro r hr
      rcases List.mem_append.mp hr with hmem | hrep
      · have hm := mem_negBaseDigits_iff.mp (hd₁ r hmem)
        exact ⟨hm.1, by omega⟩
      · rw [List.eq_of_mem_replicate hrep]
        have habs : 2 ≤ |pi1Int q| := by rw [abs_of_neg (by omega)]; omega
        omega
    have hd₂' : ∀ s ∈ d₂', 0 ≤ s ∧ s ≤ |pi2Int q| - 1 := by
      intro s hs
      rcases List.mem_append.mp hs with hmem | hrep
      · have hm := mem_negBaseDigits_iff.mp (hd₂ s hmem)
        exact ⟨hm.1, by omega⟩
      · rw [List.eq_of_mem_replicate hrep]
        have habs : 2 ≤ |pi2Int q| := by rw [abs_of_neg (by omega)]; omega
        omega
    let d : List hyperbolicInts := List.zipWith (fun r s : ℤ ↦ r • e₁Int + s • e₂Int) d₁' d₂'
    refine ⟨d, ?_, ?_⟩
    · intro ν hν
      obtain ⟨r, hr, s, hs, rfl⟩ := mem_zipWith_of_mem hν
      obtain ⟨hr0, hrle⟩ := hd₁' r hr
      obtain ⟨hs0, hsle⟩ := hd₂' s hs
      rw [mem_hyperbolicDigitSet_iff, le_hyperbolicInts_iff_pi1Int_and_pi2Int,
        le_hyperbolicInts_iff_pi1Int_and_pi2Int]
      simp only [pi1Int_zero, pi2Int_zero, pi1Int_add, pi2Int_add, pi1Int_zsmul, pi2Int_zsmul,
        pi1Int_e₁Int, pi2Int_e₁Int, pi1Int_e₂Int, pi2Int_e₂Int, mul_one, mul_zero, add_zero,
        zero_add, pi1Int_sub, pi2Int_sub, pi1Int_abs, pi2Int_abs, pi1Int_one, pi2Int_one]
      exact ⟨⟨hr0, hs0⟩, ⟨hrle, hsle⟩⟩
    · apply ext_pi1Int_pi2Int
      · rw [← pi1IntRingHom_apply, map_evalDigits, map_pi1Int_zipWith_e₁_e₂ d₁' d₂' hlen]
        simp [d₁', evalDigits_append, heval₁]
      · rw [← pi2IntRingHom_apply, map_evalDigits, map_pi2Int_zipWith_e₁_e₂ d₁' d₂' hlen]
        simp [d₂', evalDigits_append, heval₂]

/-- Whenever $(q, \mathfrak{N}_h)$ is a number system in $\mathcal{Z}_h$, every element
$\upsilon \in \mathcal{Z}_h$ admits a unique trailing-zero-free representation in
$\mathfrak{N}_h$. -/
theorem existsUnique_evalDigits_hyperbolicDigitSet {q : hyperbolicInts}
    (hq : IsNumberSystem q (hyperbolicDigitSet q)) (υ : hyperbolicInts) :
    ∃! d : List hyperbolicInts,
      (∀ r ∈ d, r ∈ hyperbolicDigitSet q) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits q d = υ := by
  have hle : q ≤ -2 := (isNumberSystem_hyperbolicDigitSet_iff q).mp hq
  have hpi1_neg2 : pi1Int (-2 : hyperbolicInts) = -2 := by simp
  have hpi2_neg2 : pi2Int (-2 : hyperbolicInts) = -2 := by simp
  have hcomp := (le_hyperbolicInts_iff_pi1Int_and_pi2Int q (-2)).mp hle
  rw [hpi1_neg2, hpi2_neg2] at hcomp
  have hnorm : intNorm q ≠ 0 := by
    rw [intNorm_def]
    exact mul_ne_zero (by omega) (by omega)
  have h0 : (0 : hyperbolicInts) ∈ hyperbolicDigitSet q := by
    refine ⟨le_rfl, ?_⟩
    rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int]
    simp only [pi1Int_zero, pi2Int_zero, pi1Int_sub, pi2Int_sub, pi1Int_abs, pi2Int_abs,
      pi1Int_one, pi2Int_one, abs_of_neg (show pi1Int q < 0 by omega),
      abs_of_neg (show pi2Int q < 0 by omega)]
    omega
  exact hq.existsUnique_evalDigits (isRegular_of_intNorm_ne_zero hnorm) h0 υ

/-- Whenever $(q, \mathfrak{N}_h)$ is a number system in $\mathcal{Z}_h$, the base satisfies
$q \le -2$ in `SplitComplex ℝ`. -/
theorem coe_le_neg_two_of_isNumberSystem_hyperbolicDigitSet {q : hyperbolicInts}
    (h : IsNumberSystem q (hyperbolicDigitSet q)) :
    (q : SplitComplex ℝ) ≤ -2 :=
  (le_hyperbolicInts_iff_coe q (-2)).mp ((isNumberSystem_hyperbolicDigitSet_iff q).mp h)

/-- Non-vacuity witness: $(-2, \mathfrak{N}_h)$ is a number system for $\mathcal{Z}_h$. -/
theorem isNumberSystem_hyperbolicDigitSet_neg_two :
    IsNumberSystem (-2 : hyperbolicInts) (hyperbolicDigitSet (-2)) :=
  (isNumberSystem_hyperbolicDigitSet_iff (-2)).mpr le_rfl

/-! ### 4. Canonical Number Systems $(q, \mathfrak{N}_0^{\mathbb{D}})$ in $\mathcal{Z}_h$ -/

private lemma image_conjInt_canonicalDigitSet (q : hyperbolicInts) :
    conjInt '' canonicalDigitSet q = canonicalDigitSet (conjInt q) := by
  rw [canonicalDigitSet_def, canonicalDigitSet_def, ← conjInt_abs, intNorm_conjInt]
  exact image_ringHom_natDigitSet conjInt _

/-- Boundary counterexample at $q = -\mathbf{e}_1 - 2\mathbf{e}_2$: although $q \le 0$,
$N_{\mathbb{D}}(q) = 2 \ge 2$, and $2\,\mathrm{Im}(q) = 1$, the idempotent $\mathbf{e}_1$ admits
no representation in base $q$ with digits in $\mathfrak{N}_0^{\mathbb{D}} = \{0, 1\}$, so
$(q, \mathfrak{N}_0^{\mathbb{D}})$ is not a number system for $\mathcal{Z}_h$. -/
theorem not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂ :
    let q : hyperbolicInts := -e₁Int - 2 • e₂Int
    q ≤ 0 ∧ 2 ≤ intNorm q ∧ 2 * (q : SplitComplex ℝ).im = 1 ∧
      (∀ d : List hyperbolicInts,
        (∀ r ∈ d, r ∈ canonicalDigitSet q) → evalDigits q d ≠ e₁Int) ∧
      ¬ IsNumberSystem q (canonicalDigitSet q) := by
  intro q
  have hpi1 : pi1Int q = -1 := by
    change pi1Int (-e₁Int - 2 • e₂Int) = -1
    rw [← pi1IntRingHom_apply]
    simp
  have hpi2 : pi2Int q = -2 := by
    change pi2Int (-e₁Int - 2 • e₂Int) = -2
    rw [← pi2IntRingHom_apply]
    simp
  have hnorm : intNorm q = 2 := by rw [intNorm_def, hpi1, hpi2]; norm_num
  have hN : (intNorm |q|).toNat = 2 := by rw [intNorm_abs, hnorm]; rfl
  have hle0 : q ≤ 0 := by
    rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, hpi1, hpi2, pi1Int_zero, pi2Int_zero]
    omega
  have him : 2 * (q : SplitComplex ℝ).im = 1 := by
    rw [← cast_twoIm, twoIm_def, hpi1, hpi2]
    norm_num
  have hno_e₁ : ∀ d : List hyperbolicInts,
      (∀ r ∈ d, r ∈ canonicalDigitSet q) → evalDigits q d ≠ e₁Int := by
    intro d hd heval
    have hd' : ∀ r ∈ d, r ∈ natDigitSet hyperbolicInts 2 := by
      simpa only [canonicalDigitSet_def, hN] using hd
    have hf0 : pi2IntRingHom (evalDigits q d) = 0 := by
      rw [heval, pi2IntRingHom_apply, pi2Int_e₁Int]
    have hzero : evalDigits q d = 0 :=
      evalDigits_eq_zero_of_ringHom_int_eq_zero pi2IntRingHom
        (by rw [pi2IntRingHom_apply, hpi2]; decide)
        (by rw [pi2IntRingHom_apply, hpi2]; decide) hd' hf0
    have h1 : pi1Int (evalDigits q d) = 1 := by rw [heval, pi1Int_e₁Int]
    rw [hzero, pi1Int_zero] at h1
    omega
  refine ⟨hle0, by omega, him, hno_e₁, fun hNS ↦ ?_⟩
  obtain ⟨d, hd, heval⟩ := hNS.exists_evalDigits e₁Int
  exact hno_e₁ d hd heval

/-- Conjugate boundary counterexample at $q = -2\mathbf{e}_1 - \mathbf{e}_2$: $q \le 0$,
$N_{\mathbb{D}}(q) = 2 \ge 2$, and $2\,\mathrm{Im}(q) = -1$, yet $\mathbf{e}_2$ admits no
representation in base $q$ with digits in $\mathfrak{N}_0^{\mathbb{D}} = \{0, 1\}$, so
$(q, \mathfrak{N}_0^{\mathbb{D}})$ is not a number system for $\mathcal{Z}_h$. -/
theorem not_isNumberSystem_canonicalDigitSet_neg_two_e₁_sub_e₂ :
    let q : hyperbolicInts := -2 • e₁Int - e₂Int
    q ≤ 0 ∧ 2 ≤ intNorm q ∧ 2 * (q : SplitComplex ℝ).im = -1 ∧
      (∀ d : List hyperbolicInts,
        (∀ r ∈ d, r ∈ canonicalDigitSet q) → evalDigits q d ≠ e₂Int) ∧
      ¬ IsNumberSystem q (canonicalDigitSet q) := by
  intro q
  obtain ⟨hle0, hnorm0, him0, hno_e₁, _⟩ := not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂
  have hconj_q : conjInt q = -e₁Int - 2 • e₂Int := by
    change conjInt (-2 • e₁Int - e₂Int) = -e₁Int - 2 • e₂Int
    apply ext_pi1Int_pi2Int
    · rw [pi1Int_conjInt, ← pi2IntRingHom_apply, ← pi1IntRingHom_apply]; simp
    · rw [pi2Int_conjInt, ← pi1IntRingHom_apply, ← pi2IntRingHom_apply]; simp
  have hle : q ≤ 0 := by
    have h0 : conjInt q ≤ conjInt 0 := by simp [hconj_q]
    exact (conjInt_le_conjInt_iff q 0).mp h0
  have hnorm : 2 ≤ intNorm q := by rwa [← intNorm_conjInt, hconj_q]
  have him : 2 * (q : SplitComplex ℝ).im = -1 := by
    rw [← hconj_q, coe_conjInt, QuadraticAlgebra.im_star] at him0
    linarith
  have hno_e₂ : ∀ d : List hyperbolicInts,
      (∀ r ∈ d, r ∈ canonicalDigitSet q) → evalDigits q d ≠ e₂Int := by
    intro d hd heval
    refine hno_e₁ (d.map conjInt) ?_ ?_
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      rw [← hconj_q, ← image_conjInt_canonicalDigitSet]
      exact ⟨r, hd r hr, rfl⟩
    · rw [← hconj_q, ← map_evalDigits conjInt q d, heval]
      apply ext_pi1Int_pi2Int <;> simp
  exact ⟨hle, hnorm, him, hno_e₂, fun hNS ↦
    let ⟨d, hd, heval⟩ := hNS.exists_evalDigits e₂Int
    hno_e₂ d hd heval⟩

/-- Existence of a hyperbolic integer base $q \in \mathcal{Z}_h$ satisfying $q \le 0$,
$N_{\mathbb{D}}(q) \ge 2$, and $2\,\mathrm{Im}(q) \in \{1, -1\}$ for which
$(q, \mathfrak{N}_0^{\mathbb{D}})$ is not a number system for $\mathcal{Z}_h$. -/
theorem exists_counterexample_th2h_source :
    ∃ q : hyperbolicInts,
      q ≤ 0 ∧ 2 ≤ intNorm q ∧
        (2 * (q : SplitComplex ℝ).im = 1 ∨ 2 * (q : SplitComplex ℝ).im = -1) ∧
        ¬ IsNumberSystem q (canonicalDigitSet q) := by
  obtain ⟨hle0, hnorm, him, _, hnot⟩ := not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂
  exact ⟨-e₁Int - 2 • e₂Int, hle0, hnorm, Or.inl him, hnot⟩

/-- Explicit refutation of the literal compiled statement of Theorem 3.2: the
equivalence `IsNumberSystem q (canonicalDigitSet q) ↔ q ≤ 0 ∧ 2 ≤ intNorm q ∧
(2 * (q : SplitComplex ℝ).im = 1 ∨ 2 * (q : SplitComplex ℝ).im = -1)` fails in $\mathcal{Z}_h$. -/
theorem not_source_th2h :
    ¬ (∀ q : hyperbolicInts,
        IsNumberSystem q (canonicalDigitSet q) ↔
          q ≤ 0 ∧ 2 ≤ intNorm q ∧
            (2 * (q : SplitComplex ℝ).im = 1 ∨ 2 * (q : SplitComplex ℝ).im = -1)) := by
  intro h
  obtain ⟨q, hle0, hnorm, him, hnot⟩ := exists_counterexample_th2h_source
  exact hnot ((h q).mpr ⟨hle0, hnorm, him⟩)

private lemma twoIm_dvd_evalDigits_nat {q : hyperbolicInts} :
    ∀ {d : List hyperbolicInts},
      (∀ r ∈ d, ∃ k : ℕ, (k : hyperbolicInts) = r) → twoIm q ∣ twoIm (evalDigits q d)
  | [], _ => by simp
  | r :: tl, hd => by
    obtain ⟨k, rfl⟩ := hd r List.mem_cons_self
    have htl : twoIm q ∣ twoIm (evalDigits q tl) :=
      twoIm_dvd_evalDigits_nat fun x hx ↦ hd x (List.mem_cons_of_mem (k : hyperbolicInts) hx)
    rw [evalDigits_cons, twoIm_add, twoIm_natCast, zero_add]
    have hmul : twoIm (q * evalDigits q tl) =
        pi1Int q * twoIm (evalDigits q tl) + twoIm q * pi2Int (evalDigits q tl) := by
      simp only [twoIm_def, pi1Int_mul, pi2Int_mul]
      ring
    rw [hmul]
    exact dvd_add (dvd_mul_of_dvd_right htl _) (dvd_mul_right _ _)

private lemma exists_natList_evalDigits_hyperbolicInts {q : hyperbolicInts} {a : ℤ}
    (ha : a ≤ -2) (hpi1 : pi1Int q = a) (hpi2 : pi2Int q = a - 1) (υ : hyperbolicInts) :
    ∃ d : List ℕ, evalDigits q (d.map Nat.cast) = υ := by
  have hint : ∀ c : ℤ,
      ∃ dc : List ℕ, evalDigits q (dc.map Nat.cast) = (c : hyperbolicInts) := by
    intro c
    by_cases hc : 0 ≤ c
    · refine ⟨[c.toNat], ?_⟩
      simp only [List.map_cons, List.map_nil, evalDigits_cons, evalDigits_nil, mul_zero, add_zero]
      exact_mod_cast Int.toNat_of_nonneg hc
    · let k : ℕ := (-c).toNat
      let c₀ : ℕ := (a ^ 2 - a - 1).toNat
      let c₁ : ℕ := (1 - 2 * a).toNat
      have hk : (k : ℤ) = -c := Int.toNat_of_nonneg (by omega)
      have hc₀ : (c₀ : ℤ) = a ^ 2 - a - 1 := Int.toNat_of_nonneg (by nlinarith)
      have hc₁ : (c₁ : ℤ) = 1 - 2 * a := Int.toNat_of_nonneg (by omega)
      refine ⟨[k * c₀, k * c₁, k], ?_⟩
      apply ext_pi1Int_pi2Int
      · simp only [List.map_cons, List.map_nil, evalDigits_cons, evalDigits_nil,
          mul_zero, add_zero, pi1Int_add, pi1Int_mul, pi1Int_natCast, pi1Int_intCast, hpi1]
        push_cast
        rw [hk, hc₀, hc₁]
        ring
      · simp only [List.map_cons, List.map_nil, evalDigits_cons, evalDigits_nil,
          mul_zero, add_zero, pi2Int_add, pi2Int_mul, pi2Int_natCast, pi2Int_intCast, hpi2]
        push_cast
        rw [hk, hc₀, hc₁]
        ring
  let n : ℤ := pi1Int υ - pi2Int υ
  let m : ℤ := pi1Int υ - n * a
  obtain ⟨dm, hdm⟩ := hint m
  obtain ⟨dn, hdn⟩ := hint n
  refine ⟨addNatLists dm (0 :: dn), ?_⟩
  rw [evalDigits_addNatLists, hdm, List.map_cons, Nat.cast_zero, evalDigits_cons, zero_add, hdn]
  apply ext_pi1Int_pi2Int
  · simp only [pi1Int_add, pi1Int_mul, pi1Int_intCast, hpi1, m, n]
    ring
  · simp only [pi2Int_add, pi2Int_mul, pi2Int_intCast, hpi2, m, n]
    ring

private lemma isNumberSystem_canonicalDigitSet_of_twoIm_eq_one {q : hyperbolicInts}
    (hq : q ≤ -2) (him : twoIm q = 1) :
    IsNumberSystem q (canonicalDigitSet q) := by
  set a : ℤ := pi1Int q
  have hpi1_neg2 : pi1Int (-2 : hyperbolicInts) = -2 := by simp
  have ha : a ≤ -2 := by
    have hle := (le_hyperbolicInts_iff_pi1Int_and_pi2Int q (-2)).mp hq
    omega
  have hpi2 : pi2Int q = a - 1 := by
    have h := twoIm_def q
    omega
  have hnorm : intNorm |q| = a ^ 2 - a := by
    rw [intNorm_abs, intNorm_def, hpi2]
    have hprod_pos : 0 ≤ a * (a - 1) := by nlinarith
    rw [abs_of_nonneg hprod_pos]
    ring
  let N : ℕ := (intNorm |q|).toNat
  have hN_int : (N : ℤ) = a ^ 2 - a := by
    dsimp only [N]
    rw [hnorm]
    exact Int.toNat_of_nonneg (by nlinarith)
  have hN_pos : 0 < N := by
    have hpos : (0 : ℤ) < (N : ℤ) := by nlinarith
    omega
  let A : ℕ := (-2 * a).toNat
  let B : ℕ := (a ^ 2 + a - 1).toNat
  have hA_int : (A : ℤ) = -2 * a := Int.toNat_of_nonneg (by omega)
  have hB_int : (B : ℤ) = a ^ 2 + a - 1 := Int.toNat_of_nonneg (by nlinarith)
  have hsum : 1 + A + B = N := by omega
  have hcubic : (N : hyperbolicInts) = q ^ 3 + (A : hyperbolicInts) * q ^ 2 +
      (B : hyperbolicInts) * q := by
    apply ext_pi1Int_pi2Int
    · simp only [pi1Int_add, pi1Int_mul, pi1Int_pow, pi1Int_natCast, hN_int, hA_int, hB_int]
      ring
    · simp only [pi2Int_add, pi2Int_mul, pi2Int_pow, pi2Int_natCast, hpi2, hN_int, hA_int, hB_int]
      ring
  have hexp : ∀ υ : hyperbolicInts,
      ∃ digits : List hyperbolicInts,
        (∀ r ∈ digits, r ∈ canonicalDigitSet q) ∧ evalDigits q digits = υ := by
    intro υ
    obtain ⟨d₀, hd₀⟩ := exists_natList_evalDigits_hyperbolicInts ha rfl hpi2 υ
    obtain ⟨digits, hdig, heval⟩ := exists_natDigitSet_evalDigits_of_cubic_id hN_pos hcubic hsum
      pi1IntRingHom pi2IntRingHom (fun x h1 h2 ↦ ext_pi1Int_pi2Int (by simpa using h1)
        (by simpa using h2))
      (by rw [pi1IntRingHom_apply]; omega) (by rw [pi2IntRingHom_apply, hpi2]; omega) d₀
    exact ⟨digits, fun r hr ↦ by rw [canonicalDigitSet_def]; exact hdig r hr, heval.trans hd₀⟩
  refine ⟨fun α ↦ ?_, hexp⟩
  obtain ⟨r, hr, hdvd⟩ := exists_mem_and_dvd_sub_of_exists_evalDigits hN_pos
    (fun β ↦ by rw [← canonicalDigitSet_def]; exact hexp β) α
  rw [← canonicalDigitSet_def] at hr
  refine ⟨r, ⟨hr, hdvd⟩, ?_⟩
  rintro s ⟨hs, hsdvd⟩
  obtain ⟨k₁, hk₁, rfl⟩ := mem_canonicalDigitSet_iff.mp hr
  obtain ⟨k₂, hk₂, rfl⟩ := mem_canonicalDigitSet_iff.mp hs
  have hdiff_dvd : q ∣ (k₂ : hyperbolicInts) - (k₁ : hyperbolicInts) := by
    have hsub : (k₂ : hyperbolicInts) - (k₁ : hyperbolicInts) = (α - k₁) - (α - k₂) := by ring
    rw [hsub]
    exact dvd_sub hdvd hsdvd
  rcases hdiff_dvd with ⟨κ, hκ⟩
  let m : ℤ := (k₂ : ℤ) - (k₁ : ℤ)
  have hm1 : m = a * pi1Int κ := by
    simpa only [pi1Int_sub, pi1Int_natCast, pi1Int_mul, m] using congrArg pi1Int hκ
  have hm2 : m = (a - 1) * pi2Int κ := by
    simpa only [pi2Int_sub, pi2Int_natCast, pi2Int_mul, hpi2, m] using congrArg pi2Int hκ
  have hv : pi2Int κ = a * (pi2Int κ - pi1Int κ) := by linear_combination hm2 - hm1
  have hm_prod : m = (a ^ 2 - a) * (pi2Int κ - pi1Int κ) := by
    linear_combination hm2 + (a - 1) * hv
  have hk₁_lt : (k₁ : ℤ) < a ^ 2 - a := by
    have hlt : (k₁ : ℤ) < N := Int.ofNat_lt.mpr hk₁
    linarith
  have hk₂_lt : (k₂ : ℤ) < a ^ 2 - a := by
    have hlt : (k₂ : ℤ) < N := Int.ofNat_lt.mpr hk₂
    linarith
  have hdiff0 : pi2Int κ - pi1Int κ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
  rw [hdiff0, mul_zero] at hm_prod
  have hk_eq : k₂ = k₁ := by omega
  rw [hk_eq]

private lemma pi1Int_le_neg_two_of_isNumberSystem_canonicalDigitSet {q : hyperbolicInts}
    (h : IsNumberSystem q (canonicalDigitSet q)) (him : twoIm q = 1 ∨ twoIm q = -1) :
    pi1Int q ≤ -2 := by
  have hnorm_ne : intNorm q ≠ 0 := by
    intro h0
    have hemp : canonicalDigitSet q = ∅ := by
      rw [canonicalDigitSet_def, intNorm_abs, h0, abs_zero, Int.toNat_zero, natDigitSet_zero]
    rw [hemp] at h
    exact not_isNumberSystem_empty q h
  have hq1_neg : pi1Int q < 0 := by
    have hne0 : pi1Int q ≠ 0 := left_ne_zero_of_mul (intNorm_def q ▸ hnorm_ne)
    by_contra hge0
    have hpos : 0 ≤ pi1Int q := by omega
    obtain ⟨d, hd, heval⟩ := h.exists_evalDigits (-e₁Int)
    have hge : 0 ≤ evalDigits (pi1Int q) (d.map pi1IntRingHom) := by
      refine evalDigits_nonneg_int hpos fun x hx ↦ ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, _, rfl⟩ := mem_canonicalDigitSet_iff.mp (hd r hr)
      simp
    have heval_neg1 : evalDigits (pi1Int q) (d.map pi1IntRingHom) = -1 := by
      simpa [map_evalDigits] using congrArg pi1IntRingHom heval
    omega
  have hq2_neg : pi2Int q < 0 := by
    have hne0 : pi2Int q ≠ 0 := right_ne_zero_of_mul (intNorm_def q ▸ hnorm_ne)
    by_contra hge0
    have hpos : 0 ≤ pi2Int q := by omega
    obtain ⟨d, hd, heval⟩ := h.exists_evalDigits (-e₂Int)
    have hge : 0 ≤ evalDigits (pi2Int q) (d.map pi2IntRingHom) := by
      refine evalDigits_nonneg_int hpos fun x hx ↦ ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, _, rfl⟩ := mem_canonicalDigitSet_iff.mp (hd r hr)
      simp
    have heval_neg1 : evalDigits (pi2Int q) (d.map pi2IntRingHom) = -1 := by
      simpa [map_evalDigits] using congrArg pi2IntRingHom heval
    omega
  have hdiff : pi1Int q - pi2Int q = 1 ∨ pi1Int q - pi2Int q = -1 := by
    simpa only [twoIm_def] using him
  by_contra hgt
  have hq1_eq : pi1Int q = -1 := by omega
  have hq2_eq : pi2Int q = -2 := by omega
  have hq_eq : q = -e₁Int - 2 • e₂Int := by
    apply ext_pi1Int_pi2Int
    · rw [hq1_eq, ← pi1IntRingHom_apply]; simp
    · rw [hq2_eq, ← pi2IntRingHom_apply]; simp
  subst hq_eq
  exact not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂.2.2.2.2 h

/-- Integer twice-imaginary characterization: $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical
number system for $\mathcal{Z}_h$ if and only if $q \le -2$ and
$2\,\mathrm{Im}(q) \in \{1, -1\}$. -/
theorem isNumberSystem_canonicalDigitSet_iff_twoIm (q : hyperbolicInts) :
    IsNumberSystem q (canonicalDigitSet q) ↔
      q ≤ -2 ∧ (twoIm q = 1 ∨ twoIm q = -1) := by
  have hpi1_neg2 : pi1Int (-2 : hyperbolicInts) = -2 := by simp
  have hpi2_neg2 : pi2Int (-2 : hyperbolicInts) = -2 := by simp
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨de₁, hde₁, heval_e₁⟩ := h.exists_evalDigits e₁Int
    have hdvd1 : twoIm q ∣ 1 := by
      have hdvd := twoIm_dvd_evalDigits_nat (q := q) fun r hr ↦ by
        obtain ⟨k, _, rfl⟩ := mem_canonicalDigitSet_iff.mp (hde₁ r hr)
        exact ⟨k, rfl⟩
      rwa [heval_e₁, twoIm_e₁Int] at hdvd
    have him : twoIm q = 1 ∨ twoIm q = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1)
    have hconj : IsNumberSystem (conjInt q) (canonicalDigitSet (conjInt q)) := by
      rw [← image_conjInt_canonicalDigitSet]
      exact (IsNumberSystem.map_ringEquiv conjInt).mpr h
    have him_conj : twoIm (conjInt q) = 1 ∨ twoIm (conjInt q) = -1 := by
      rw [twoIm_def, pi1Int_conjInt, pi2Int_conjInt]
      have h' := twoIm_def q
      omega
    have hq1_le : pi1Int q ≤ -2 := pi1Int_le_neg_two_of_isNumberSystem_canonicalDigitSet h him
    have hq2_le : pi2Int q ≤ -2 := by
      simpa using pi1Int_le_neg_two_of_isNumberSystem_canonicalDigitSet hconj him_conj
    rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, hpi1_neg2, hpi2_neg2]
    exact ⟨⟨hq1_le, hq2_le⟩, him⟩
  · rintro ⟨hq, him | him⟩
    · exact isNumberSystem_canonicalDigitSet_of_twoIm_eq_one hq him
    · have hconj_le : conjInt q ≤ -2 := by
        have hneg2_conj : conjInt (-2 : hyperbolicInts) = -2 := by
          apply ext_pi1Int_pi2Int <;> simp [hpi1_neg2, hpi2_neg2]
        rw [← hneg2_conj]
        exact (conjInt_le_conjInt_iff q (-2)).mpr hq
      have hconj_im : twoIm (conjInt q) = 1 := by
        rw [twoIm_def, pi1Int_conjInt, pi2Int_conjInt]
        have h := twoIm_def q
        omega
      have hNS := isNumberSystem_canonicalDigitSet_of_twoIm_eq_one hconj_le hconj_im
      rw [← image_conjInt_canonicalDigitSet] at hNS
      exact (IsNumberSystem.map_ringEquiv conjInt).mp hNS

private lemma two_mul_im_eq_one_or_neg_one_iff (q : hyperbolicInts) :
    (2 * (q : SplitComplex ℝ).im = 1 ∨ 2 * (q : SplitComplex ℝ).im = -1) ↔
      (twoIm q = 1 ∨ twoIm q = -1) := by
  rw [← cast_twoIm]
  have h1 : ((twoIm q : ℤ) : ℝ) = 1 ↔ twoIm q = 1 := by exact_mod_cast Iff.rfl
  have h2 : ((twoIm q : ℤ) : ℝ) = -1 ↔ twoIm q = -1 := by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.cast_inj]
  rw [h1, h2]

/-- **Sharp Theorem 3.2**: $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical
number system for $\mathcal{Z}_h$ if and only if $q \le -2$ and $2\,\mathrm{Im}(q) = \pm 1$. -/
theorem isNumberSystem_canonicalDigitSet_iff (q : hyperbolicInts) :
    IsNumberSystem q (canonicalDigitSet q) ↔
      q ≤ -2 ∧ (2 * (q : SplitComplex ℝ).im = 1 ∨ 2 * (q : SplitComplex ℝ).im = -1) := by
  rw [isNumberSystem_canonicalDigitSet_iff_twoIm, two_mul_im_eq_one_or_neg_one_iff]

/-- Equivalent norm-threshold characterization of canonical number systems in $\mathcal{Z}_h$:
$(q, \mathfrak{N}_0^{\mathbb{D}})$ is a number system for $\mathcal{Z}_h$ if and only if
$q \le 0$, $N_{\mathbb{D}}(q) > 2$, and $2\,\mathrm{Im}(q) = \pm 1$. -/
theorem isNumberSystem_canonicalDigitSet_iff_intNorm_gt_two (q : hyperbolicInts) :
    IsNumberSystem q (canonicalDigitSet q) ↔
      q ≤ 0 ∧ 2 < intNorm q ∧
        (2 * (q : SplitComplex ℝ).im = 1 ∨ 2 * (q : SplitComplex ℝ).im = -1) := by
  rw [isNumberSystem_canonicalDigitSet_iff, le_hyperbolicInts_iff_pi1Int_and_pi2Int,
    le_hyperbolicInts_iff_pi1Int_and_pi2Int, pi1Int_zero, pi2Int_zero, intNorm_def]
  have hpi1_neg2 : pi1Int (-2 : hyperbolicInts) = -2 := by simp
  have hpi2_neg2 : pi2Int (-2 : hyperbolicInts) = -2 := by simp
  rw [hpi1_neg2, hpi2_neg2]
  refine ⟨fun ⟨⟨h1, h2⟩, him⟩ ↦ ⟨⟨by omega, by omega⟩, by nlinarith, him⟩, ?_⟩
  rintro ⟨⟨h1, h2⟩, hnorm, him⟩
  have hdiff : pi1Int q - pi2Int q = 1 ∨ pi1Int q - pi2Int q = -1 := by
    simpa only [twoIm_def] using (two_mul_im_eq_one_or_neg_one_iff q).mp him
  refine ⟨⟨?_, ?_⟩, him⟩
  · by_contra hgt
    have hc : pi1Int q = 0 ∨ pi1Int q = -1 := by omega
    rcases hc with h0 | hneg1
    · rw [h0, zero_mul] at hnorm; omega
    · have h2_cases : pi2Int q = -2 ∨ pi2Int q = 0 := by omega
      rcases h2_cases with h2_eq | h2_eq <;> rw [hneg1, h2_eq] at hnorm <;> omega
  · by_contra hgt
    have hc : pi2Int q = 0 ∨ pi2Int q = -1 := by omega
    rcases hc with h0 | hneg1
    · rw [h0, mul_zero] at hnorm; omega
    · have h1_cases : pi1Int q = -2 ∨ pi1Int q = 0 := by omega
      rcases h1_cases with h1_eq | h1_eq <;> rw [h1_eq, hneg1] at hnorm <;> omega

/-- Whenever $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system in $\mathcal{Z}_h$,
every element $\upsilon \in \mathcal{Z}_h$ admits a unique trailing-zero-free representation in
$\mathfrak{N}_0^{\mathbb{D}}$. -/
theorem existsUnique_evalDigits_canonicalDigitSet {q : hyperbolicInts}
    (hq : IsNumberSystem q (canonicalDigitSet q)) (υ : hyperbolicInts) :
    ∃! d : List hyperbolicInts,
      (∀ r ∈ d, r ∈ canonicalDigitSet q) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits q d = υ := by
  have hle : q ≤ -2 := ((isNumberSystem_canonicalDigitSet_iff_twoIm q).mp hq).1
  have hpi1_neg2 : pi1Int (-2 : hyperbolicInts) = -2 := by simp
  have hpi2_neg2 : pi2Int (-2 : hyperbolicInts) = -2 := by simp
  have hcomp := (le_hyperbolicInts_iff_pi1Int_and_pi2Int q (-2)).mp hle
  rw [hpi1_neg2, hpi2_neg2] at hcomp
  have hnorm : intNorm q ≠ 0 := by
    rw [intNorm_def]
    exact mul_ne_zero (by omega) (by omega)
  have h0 : (0 : hyperbolicInts) ∈ canonicalDigitSet q := by
    rw [canonicalDigitSet_def, zero_mem_natDigitSet_iff, intNorm_abs, intNorm_def]
    have hpos : (0 : ℤ) < |pi1Int q * pi2Int q| := abs_pos.mpr (mul_ne_zero (by omega) (by omega))
    omega
  exact hq.existsUnique_evalDigits (isRegular_of_intNorm_ne_zero hnorm) h0 υ

/-- Every canonical number system base $q$ in $\mathcal{Z}_h$ satisfies $q \le -2$ in
`SplitComplex ℝ`. -/
theorem coe_le_neg_two_of_isNumberSystem_canonicalDigitSet {q : hyperbolicInts}
    (h : IsNumberSystem q (canonicalDigitSet q)) :
    (q : SplitComplex ℝ) ≤ -2 :=
  (le_hyperbolicInts_iff_coe q (-2)).mp ((isNumberSystem_canonicalDigitSet_iff q).mp h).1

/-- Non-vacuity witness: $q = -2\mathbf{e}_1 - 3\mathbf{e}_2$ ($N_{\mathbb{D}}(q) = 6$, digit set
$\{0, 1, 2, 3, 4, 5\}$) forms a canonical number system for $\mathcal{Z}_h$. -/
theorem isNumberSystem_canonicalDigitSet_example :
    IsNumberSystem (-2 • e₁Int - 3 • e₂Int)
      (canonicalDigitSet (-2 • e₁Int - 3 • e₂Int)) := by
  rw [isNumberSystem_canonicalDigitSet_iff_twoIm]
  have hpi1 : pi1Int (-2 • e₁Int - 3 • e₂Int) = -2 := by
    rw [← pi1IntRingHom_apply]; simp
  have hpi2 : pi2Int (-2 • e₁Int - 3 • e₂Int) = -3 := by
    rw [← pi2IntRingHom_apply]; simp
  have hpi1_neg2 : pi1Int (-2 : hyperbolicInts) = -2 := by simp
  have hpi2_neg2 : pi2Int (-2 : hyperbolicInts) = -2 := by simp
  rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, twoIm_def, hpi1, hpi2, hpi1_neg2, hpi2_neg2]
  omega

end Papers.arxiv_2207_00355.Hyperbolic
