module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ameer Jaber, "On $\phi$-$\delta$-S-primary
   ideals of commutative rings", arXiv:2207.02065, https://arxiv.org/abs/2207.02065. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2207_02065.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Counterexamples for Formalization Notes (`arXiv:2207.02065v1`)

This module formalizes compiling counterexamples on genuine commutative rings illustrating the
six items documented in `README.md#formalization-notes` for
Ameer Jaber, *On $\phi$-$\delta$-$S$-primary ideals of Commutative rings* (`arXiv:2207.02065v1`).
-/

namespace Papers.arxiv_2207_02065

open Ideal Submonoid Polynomial

section Example210And234

/-- Counterexample for `arXiv:2207.02065v1`, Example 2.10 (`\label{2amr-23}`, p. 4) and
Example 2.34 (p. 9): in `R = ℤ[X]` with `S = {2^k : k ≥ 0}` and `P = ⟨4X⟩`, `P` is **not**
almost-`δ₁`-`S`-primary associated to `s = 2 ∈ S`, because `X * 4 = 4X ∈ P \ P²` while
`2 * X ∉ ⟨4X⟩` and `2 * 4 = 8 ∉ ⟨2X⟩ = √⟨4X⟩`. (As shown in `example_2_10`, `P` is
almost-`δ₁`-`S`-primary associated to `s = 4 = 2^2 ∈ S`.) -/
public theorem example_2_10_s2_counterexample :
    let S : Submonoid ℤ[X] := Submonoid.powers (2 : ℤ[X])
    let P : Ideal ℤ[X] := Ideal.span {(4 : ℤ[X]) * X}
    ¬ IsPhiDeltaSPrimary twoReduction radicalExpansion S (2 : ℤ[X]) P := by
  intro S P hP
  have hmem : (X : ℤ[X]) * 4 ∈ P := by
    rw [mul_comm]
    exact Ideal.subset_span rfl
  have hnot_sq : (X : ℤ[X]) * 4 ∉ (twoReduction : IdealReduction ℤ[X]) P := by
    rw [twoReduction_apply, sq, Ideal.span_singleton_mul_span_singleton]
    intro h
    rw [Ideal.mem_span_singleton] at h
    rcases h with ⟨q, hq⟩
    have hmul : (X : ℤ[X]) * 4 = X * (X * (16 * q)) := by
      calc (X : ℤ[X]) * 4 = 4 * X * (4 * X) * q := hq
        _ = X * (X * (16 * q)) := by ring
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hmul
    simp [Polynomial.coeff_X_mul] at h1
  have hnot_left : (2 : ℤ[X]) * X ∉ P := by
    intro h
    rw [Ideal.mem_span_singleton] at h
    rcases h with ⟨q, hq⟩
    have hmul : (2 : ℤ[X]) * X = C 4 * (X * q) := by
      calc (2 : ℤ[X]) * X = 4 * X * q := hq
        _ = C 4 * (X * q) := by norm_num; ring
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hmul
    simp [Polynomial.coeff_X_mul] at h1
    omega
  have hnot_right : (2 : ℤ[X]) * 4 ∉ (radicalExpansion : IdealExpansion ℤ[X]) P := by
    rw [radicalExpansion_apply, Ideal.mem_radical_iff]
    rintro ⟨n, hn⟩
    rw [Ideal.mem_span_singleton] at hn
    rcases hn with ⟨q, hq⟩
    have hmul : ((2 : ℤ[X]) * 4) ^ n = X * (4 * q) := by
      calc ((2 : ℤ[X]) * 4) ^ n = 4 * X * q := hq
        _ = X * (4 * q) := by ring
    have h0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hmul
    have hlhs : (((2 : ℤ[X]) * 4) ^ n).coeff 0 = ((2 : ℤ) * 4) ^ n := by
      have hc : (2 : ℤ[X]) * 4 = C ((2 : ℤ) * 4) := by norm_num
      rw [hc, ← map_pow, Polynomial.coeff_C_zero]
    rw [hlhs, Polynomial.coeff_X_mul_zero] at h0
    exact pow_ne_zero n (by norm_num) h0
  rcases hP.2.2.2 hmem hnot_sq with hl | hr
  · exact hnot_left hl
  · exact hnot_right hr

end Example210And234

section Theorem222AndCorollary223

/-- Counterexample for `arXiv:2207.02065v1`, Theorem 2.22 and Corollary 2.23 (p. 6): in
`R = ZMod 12` with `S = {1, 4}`, `s = 4`, `P = ⊥`, `δ = √·`, `φ = id`, `a = 3 ∈ R \ P`, and
`J = ⟨3⟩ ⊈ P`, all stated hypotheses hold (including `(φ(P) : b) ≤ φ(P : b)` for every
`b ∉ P`), yet `4 ∈ (P : 3) ∩ S` and `4 ∈ (P : J) ∩ S`, so neither `(P : 3)` nor `(P : J)` is
disjoint from `S` (and hence neither is `φ`-`δ`-`S`-primary). -/
public theorem thm_2_22_cor_2_23_counterexample :
    ∃ (S : Submonoid (ZMod 12)) (s : ZMod 12) (P : Ideal (ZMod 12)) (a : ZMod 12),
      s ∈ S ∧
      IsPhiDeltaSPrimary idReduction radicalExpansion S s P ∧
      a ∉ P ∧
      ¬ (Ideal.span {a} ≤ P) ∧
      (∀ b : ZMod 12, b ∉ P →
        ((idReduction : IdealReduction (ZMod 12)) P).colon {b} ≤
          (idReduction : IdealReduction (ZMod 12)) (P.colon {b})) ∧
      ((idReduction : IdealReduction (ZMod 12)) P : Ideal (ZMod 12)).colon (Ideal.span {a}) ≤
        (idReduction : IdealReduction (ZMod 12)) (P.colon (Ideal.span {a})) ∧
      ((radicalExpansion : IdealExpansion (ZMod 12)) P : Ideal (ZMod 12)).colon
          (Ideal.span {a}) ≤
        (radicalExpansion : IdealExpansion (ZMod 12)) (P.colon (Ideal.span {a})) ∧
      ¬ Disjoint ((P.colon (Ideal.span {a}) : Ideal (ZMod 12)) : Set (ZMod 12))
          (S : Set (ZMod 12)) ∧
      ¬ IsPhiDeltaSPrimary idReduction radicalExpansion S s (P.colon {a}) ∧
      ¬ IsPhiDeltaSPrimary idReduction radicalExpansion S s
          (P.colon (Ideal.span {a} : Set (ZMod 12))) := by
  let S : Submonoid (ZMod 12) :=
    { carrier := {1, 4}
      one_mem' := by decide
      mul_mem' := by decide }
  have h4S : (4 : ZMod 12) ∈ S := by
    change (4 : ZMod 12) ∈ ({1, 4} : Set (ZMod 12))
    decide
  have hbot_ne : (⊥ : Ideal (ZMod 12)) ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Submodule.mem_bot]
    decide
  have hnot_disj :
      ¬ Disjoint (((⊥ : Ideal (ZMod 12)).colon (Ideal.span {(3 : ZMod 12)}) : Ideal (ZMod 12)) :
          Set (ZMod 12)) (S : Set (ZMod 12)) := by
    rw [Set.not_disjoint_iff]
    refine ⟨4, ?_, h4S⟩
    rw [SetLike.mem_coe, Submodule.mem_colon]
    intro p hp
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [Submodule.mem_bot, smul_eq_mul]
    have h12 : (3 : ZMod 12) * 4 = 0 := by decide
    calc 4 * (3 * q) = (3 * 4) * q := by ring
      _ = 0 * q := by rw [h12]
      _ = 0 := zero_mul q
  refine ⟨S, 4, ⊥, 3, h4S, ?_, ?_, ?_, fun _ _ _ hx ↦ hx, fun _ hx ↦ hx, ?_, hnot_disj, ?_, ?_⟩
  · refine ⟨h4S, hbot_ne, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx hxS
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      subst hx
      change (0 : ZMod 12) ∈ ({1, 4} : Set (ZMod 12)) at hxS
      revert hxS
      decide
    · intro p q hpq hnot
      exfalso
      exact hnot hpq
  · rw [Submodule.mem_bot]
    decide
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_bot]
    decide
  · intro x hx
    rw [radicalExpansion_apply, Submodule.mem_colon] at hx
    rw [radicalExpansion_apply, Ideal.mem_radical_iff]
    have hx3 := hx 3 (Ideal.subset_span rfl)
    rw [Ideal.mem_radical_iff] at hx3
    rcases hx3 with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [Submodule.mem_colon]
    intro p hp
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [Submodule.mem_bot, smul_eq_mul] at hn ⊢
    have hpow : (x * 3) ^ n = x ^ n * 3 ^ n := mul_pow x 3 n
    rw [hpow] at hn
    have h3 : ∀ k : ℕ, (3 : ZMod 12) ^ (k + 1) = 3 ∨ (3 : ZMod 12) ^ (k + 1) = 9 := by
      intro k
      induction k with
      | zero => exact Or.inl (by decide)
      | succ k ih =>
        rcases ih with h | h
        · right
          rw [pow_succ, h]
          decide
        · left
          rw [pow_succ, h]
          decide
    cases n with
    | zero =>
      simp only [pow_zero, one_mul] at hn
      exact absurd hn (by decide)
    | succ k =>
      have hxk3 : x ^ (k + 1) * 3 = 0 := by
        rcases h3 k with h | h
        · rw [h] at hn
          exact hn
        · rw [h] at hn
          have h93 : (9 : ZMod 12) * 3 = 3 := by decide
          calc x ^ (k + 1) * 3 = (x ^ (k + 1) * 9) * 3 := by rw [mul_assoc, h93]
            _ = 0 * 3 := by rw [hn]
            _ = 0 := zero_mul 3
      calc x ^ (k + 1) * (3 * q) = (x ^ (k + 1) * 3) * q := by ring
        _ = 0 * q := by rw [hxk3]
        _ = 0 := zero_mul q
  · intro h
    refine Set.disjoint_left.mp h.2.2.1 ?_ h4S
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
    decide
  · intro h
    exact hnot_disj h.2.2.1

end Theorem222AndCorollary223

section Proposition226

private noncomputable def prop226Generator : ℚ[X][X] :=
  C Polynomial.X * Polynomial.X ^ 2

/-- Auxiliary expansion `δ(J) = J` if `J ≤ ⟨XY²⟩` else `√J` on `ℚ[X][Y]`, used in
`prop_2_26_counterexample`. -/
public noncomputable def prop226Delta : IdealExpansion ℚ[X][X] where
  toFun J := by
    classical
    exact if J ≤ Ideal.span {prop226Generator} then J else J.radical
  le_apply J := by
    split_ifs
    · exact le_rfl
    · exact Ideal.le_radical
  monotone J L hJL := by
    beta_reduce
    split_ifs with hJ hL hL
    · exact hJL
    · exact le_trans hJL Ideal.le_radical
    · exact absurd (le_trans hJL hL) hJ
    · exact Ideal.radical_mono hJL

private lemma coeff_zero_one_eq_zero_of_X_sq_dvd {f : ℚ[X][X]}
    (h : (Polynomial.X : ℚ[X][X]) ^ 2 ∣ f) :
    f.coeff 0 = 0 ∧ f.coeff 1 = 0 := by
  rcases h with ⟨q, rfl⟩
  rw [sq, mul_assoc]
  simp [Polynomial.coeff_X_mul]

private lemma X_sq_dvd_of_coeff_zero_one_eq_zero {f : ℚ[X][X]}
    (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 = 0) :
    (Polynomial.X : ℚ[X][X]) ^ 2 ∣ f := by
  rw [← Polynomial.sum_monomial_eq f]
  refine Finset.dvd_sum fun n _ ↦ ?_
  rcases n with _ | _ | k
  · simp [h0]
  · simp [h1]
  · refine ⟨Polynomial.monomial k (f.coeff (k + 2)), ?_⟩
    change Polynomial.monomial (k + 2) (f.coeff (k + 2)) =
      Polynomial.X ^ 2 * Polynomial.monomial k (f.coeff (k + 2))
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    ring

private lemma prop226Generator_dvd_iff {f : ℚ[X][X]} :
    prop226Generator ∣ f ↔
      f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ ∀ n : ℕ, (Polynomial.X : ℚ[X]) ∣ f.coeff n := by
  constructor
  · rintro ⟨q, rfl⟩
    have hX2 : (Polynomial.X : ℚ[X][X]) ^ 2 ∣ prop226Generator * q :=
      ⟨C Polynomial.X * q, by dsimp [prop226Generator]; ring⟩
    rcases coeff_zero_one_eq_zero_of_X_sq_dvd hX2 with ⟨h0, h1⟩
    refine ⟨h0, h1, fun n ↦ ?_⟩
    dsimp [prop226Generator]
    rw [mul_assoc, Polynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  · rintro ⟨h0, h1, hcoeff⟩
    rcases X_sq_dvd_of_coeff_zero_one_eq_zero h0 h1 with ⟨q, rfl⟩
    have hXq : ∀ n : ℕ, (Polynomial.X : ℚ[X]) ∣ q.coeff n := by
      intro n
      have h := hcoeff (n + 2)
      rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul] at h
      exact h
    choose c hc using hXq
    let r : ℚ[X][X] := ∑ n ∈ q.support, Polynomial.monomial n (c n)
    have hqr : q = C Polynomial.X * r := by
      rw [← Polynomial.sum_monomial_eq q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hc n, Polynomial.C_mul_monomial]
    rw [hqr]
    exact ⟨r, by dsimp [prop226Generator]; ring⟩

/-- Counterexample for `arXiv:2207.02065v1`, Proposition 2.26 (p. 7): in `R = ℚ[X][Y]` with
`S = {X^k : k ≥ 0}`, `I = ⟨Y²⟩`, `P = ⟨X⟩`, `φ = ⊥`, and `δ(J) = J` if `J ≤ ⟨XY²⟩` else `√J`,
`I` is `⊥`-`δ`-`S`-primary associated to `1 ∈ S`, `⊥(J) = ⊥(I)` for all `J ≤ I`, and `P ∩ S ≠ ∅`,
yet neither `I ⊓ P` nor `I * P` (both equal to `⟨XY²⟩`) is `⊥`-`δ`-`S`-primary for any
`u ∈ S` (witnessed by `a = Y`, `b = XY`). -/
public theorem prop_2_26_counterexample :
    ∃ (S : Submonoid ℚ[X][X])
      (I P : Ideal ℚ[X][X]),
      IsPhiDeltaSPrimary botReduction prop226Delta S 1 I ∧
      (∀ J ≤ I, (botReduction : IdealReduction _) J = (botReduction : IdealReduction _) I) ∧
      (P.carrier ∩ (S : Set ℚ[X][X])).Nonempty ∧
      ¬ IsPhiDeltaSPrimaryAny botReduction prop226Delta S (I ⊓ P) ∧
      ¬ IsPhiDeltaSPrimaryAny botReduction prop226Delta S (I * P) := by
  classical
  let R := ℚ[X][X]
  let x : R := C Polynomial.X
  let y : R := Polynomial.X
  let S : Submonoid R := Submonoid.powers x
  let I : Ideal R := Ideal.span {y ^ 2}
  let P : Ideal R := Ideal.span {x}
  have hS_mem : ∀ u : R, u ∈ S ↔ ∃ k : ℕ, x ^ k = u := fun _ ↦ Iff.rfl
  have hy_prime : Prime y := Polynomial.prime_X
  have hx_not_dvd_y : ¬ x ∣ y := by
    rintro ⟨q, hq⟩
    have hmul : y = C Polynomial.X * q := hq
    have h1 := congr_arg (fun p : R ↦ p.coeff 1) hmul
    rw [Polynomial.coeff_X_one, Polynomial.coeff_C_mul] at h1
    have hdeg := congr_arg Polynomial.natDegree h1
    rw [Polynomial.natDegree_one,
      Polynomial.natDegree_X_mul (by
        intro hq0
        rw [hq0, mul_zero] at h1
        exact one_ne_zero h1)] at hdeg
    simp at hdeg
  have hy_not_dvd_x : ∀ k : ℕ, ¬ y ∣ x ^ k := by
    intro k ⟨q, hq⟩
    have h0 := congr_arg (fun p : R ↦ p.coeff 0) hq
    have hxpow : (x ^ k).coeff 0 = (Polynomial.X : ℚ[X]) ^ k := by
      dsimp [x]
      rw [← map_pow, Polynomial.coeff_C_zero]
    rw [hxpow, Polynomial.coeff_X_mul_zero] at h0
    exact pow_ne_zero k Polynomial.X_ne_zero h0
  have hI_not_le_g : ¬ I ≤ Ideal.span {prop226Generator} := by
    intro hle
    have hy2 : y ^ 2 ∈ Ideal.span {prop226Generator} := hle (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton, prop226Generator_dvd_iff] at hy2
    have h2 := hy2.2.2 2
    have hy2_coeff : (y ^ 2).coeff 2 = (1 : ℚ[X]) := by
      dsimp [y]
      rw [sq, Polynomial.coeff_X_mul, Polynomial.coeff_X_one]
    rw [hy2_coeff] at h2
    have hdeg := Polynomial.natDegree_le_of_dvd h2 one_ne_zero
    simp at hdeg
  have hI_delta : (prop226Delta : IdealExpansion R) I = I.radical :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hI_not_le_g
  have hI_disj : Disjoint (I : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    intro u hu huS
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hu
    rw [SetLike.mem_coe, hS_mem] at huS
    rcases huS with ⟨k, rfl⟩
    exact hy_not_dvd_x k (dvd_trans ⟨y, by ring⟩ hu)
  have hI_prim : IsPhiDeltaSPrimary botReduction prop226Delta S 1 I := by
    refine ⟨one_mem S, ?_, hI_disj, ?_⟩
    · intro htop
      rw [Set.disjoint_left] at hI_disj
      exact hI_disj (by rw [htop]; trivial) (one_mem S)
    · intro a b hab hnot
      rw [botReduction_apply, Submodule.mem_bot] at hnot
      rw [Ideal.mem_span_singleton] at hab
      by_cases hy_a : y ∣ a
      · by_cases hy_a2 : y ^ 2 ∣ a
        · left
          rw [one_mul, Ideal.mem_span_singleton]
          exact hy_a2
        · right
          rw [one_mul, hI_delta, Ideal.mem_radical_iff]
          refine ⟨2, ?_⟩
          rw [Ideal.mem_span_singleton]
          rcases hy_a with ⟨c, rfl⟩
          have hdvd_b : y ∣ b := by
            have hmul : y * y ∣ y * (c * b) := by
              convert hab using 1 <;> ring
            have hcb : y ∣ c * b := (mul_dvd_mul_iff_left hy_prime.1).mp hmul
            exact (hy_prime.2.2 c b hcb).resolve_left fun ⟨w, hw⟩ ↦ hy_a2 ⟨w, by rw [hw]; ring⟩
          rcases hdvd_b with ⟨d, rfl⟩
          exact ⟨d ^ 2, by ring⟩
      · right
        rw [one_mul, hI_delta, Ideal.mem_radical_iff]
        refine ⟨2, ?_⟩
        rw [Ideal.mem_span_singleton]
        have hdvd1 : y ∣ a * b := dvd_trans ⟨y, by ring⟩ hab
        have hdvd_b : y ∣ b := (hy_prime.dvd_or_dvd hdvd1).resolve_left hy_a
        rcases hdvd_b with ⟨d, rfl⟩
        exact ⟨d ^ 2, by ring⟩
  have hinf_eq : I ⊓ P = Ideal.span {prop226Generator} := by
    apply le_antisymm
    · intro u hu
      rcases hu with ⟨huI, huP⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at huI huP
      rw [Ideal.mem_span_singleton, prop226Generator_dvd_iff]
      rcases coeff_zero_one_eq_zero_of_X_sq_dvd huI with ⟨h0, h1⟩
      refine ⟨h0, h1, fun n ↦ ?_⟩
      rcases huP with ⟨q, rfl⟩
      dsimp [x]
      rw [Polynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_inf, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton]
      exact ⟨⟨x, by dsimp [prop226Generator, x, y]; ring⟩, ⟨y ^ 2, rfl⟩⟩
  have hmul_eq : I * P = Ideal.span {prop226Generator} := by
    change Ideal.span {y ^ 2} * Ideal.span {x} = Ideal.span {prop226Generator}
    rw [Ideal.span_singleton_mul_span_singleton, mul_comm]
    rfl
  have hspan_fail :
      ¬ IsPhiDeltaSPrimaryAny botReduction prop226Delta S (Ideal.span {prop226Generator}) := by
    rintro ⟨u, huS, hne, _, hprim⟩
    rw [hS_mem] at huS
    rcases huS with ⟨k, rfl⟩
    have hdelta_g :
        (prop226Delta : IdealExpansion R) (Ideal.span {prop226Generator}) =
          Ideal.span {prop226Generator} :=
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    have hab : y * (x * y) ∈ Ideal.span {prop226Generator} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨1, by dsimp [prop226Generator, x, y]; ring⟩
    have hnot_bot :
        y * (x * y) ∉ (botReduction : IdealReduction R) (Ideal.span {prop226Generator}) := by
      rw [botReduction_apply, Submodule.mem_bot]
      intro h0
      have h2 := congr_arg (fun p : R ↦ p.coeff 2) h0
      have heq : y * (x * y) = C Polynomial.X * Polynomial.X ^ 2 := by dsimp [x, y]; ring
      rw [heq, Polynomial.coeff_C_mul_X_pow] at h2
      simp at h2
    rcases hprim hab hnot_bot with hl | hr
    · rw [Ideal.mem_span_singleton, prop226Generator_dvd_iff] at hl
      have h1 := hl.2.1
      have heq : x ^ k * y = C ((Polynomial.X : ℚ[X]) ^ k) * Polynomial.X := by
        dsimp [x, y]
        rw [map_pow]
      rw [heq, Polynomial.coeff_C_mul_X] at h1
      exact pow_ne_zero k Polynomial.X_ne_zero h1
    · rw [hdelta_g, Ideal.mem_span_singleton, prop226Generator_dvd_iff] at hr
      have h1 := hr.2.1
      have heq : x ^ k * (x * y) = C ((Polynomial.X : ℚ[X]) ^ (k + 1)) * Polynomial.X := by
        dsimp [x, y]
        rw [pow_succ, map_mul, map_pow]
        ring
      rw [heq, Polynomial.coeff_C_mul_X] at h1
      exact pow_ne_zero (k + 1) Polynomial.X_ne_zero h1
  refine ⟨S, I, P, hI_prim, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · refine ⟨x, ?_, ⟨1, pow_one x⟩⟩
    exact Ideal.subset_span rfl
  · rw [hinf_eq]
    exact hspan_fail
  · rw [hmul_eq]
    exact hspan_fail

end Proposition226

section Proposition227AndCorollary229

/-- Counterexample for `arXiv:2207.02065v1`, Proposition 2.27(2) (p. 7): in `R = ZMod 2` with
`S = {1}`, `φ = id`, `δ = id`, every `φ`-`δ`-`S`-primary ideal of `R` is `δ`-primary (since the
only proper ideal `⊥` is prime), yet at `I = ⊤`, `φ(⊤) = ⊤` is not proper and hence not
`δ`-primary. -/
public theorem prop_2_27_counterexample :
    (∀ I : Ideal (ZMod 2),
      IsPhiDeltaSPrimaryAny idReduction idExpansion (⊥ : Submonoid (ZMod 2)) I →
        IsDeltaPrimary idExpansion I) ∧
    ∃ I : Ideal (ZMod 2),
      ¬ IsDeltaPrimary idExpansion ((idReduction : IdealReduction (ZMod 2)) I) := by
  refine ⟨?_, ⊤, fun h ↦ h.2.1 rfl⟩
  rintro I ⟨s, hs, hne, _, _⟩
  have hI : I = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    fin_cases x
    · exact Submodule.zero_mem _
    · exfalso
      apply hne
      rw [Ideal.eq_top_iff_one]
      exact hx
  subst hI
  refine ⟨one_mem _, bot_ne_top, by simp, fun {a b} hab ↦ ?_⟩
  rw [Submodule.mem_bot] at hab
  rw [idExpansion_apply, one_mul, one_mul, Submodule.mem_bot, Submodule.mem_bot]
  fin_cases a <;> fin_cases b
  all_goals
    dsimp only at hab ⊢
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (exfalso; revert hab; decide)

/-- Counterexample for `arXiv:2207.02065v1`, Proposition 2.27(2) (p. 7) showing that
`Disjoint (φ I) S` is also essential even when `I ≠ ⊤` and `0 ∉ S`: in `R = ℤ` with
`S = ℤ \ {0}`, `φ = id`, `δ = id`, every `φ`-`δ`-`S`-primary ideal is `δ`-primary (since
only `⊥` is disjoint from `S` and `⊥` is prime), yet at the proper ideal `I = ⟨4⟩ ≠ ⊤`,
`φ(I) = ⟨4⟩` is not `δ`-primary. -/
public theorem prop_2_27_proper_counterexample :
    let S : Submonoid ℤ := {
      carrier := {x : ℤ | x ≠ 0}
      one_mem' := one_ne_zero
      mul_mem' := fun ha hb ↦ mul_ne_zero ha hb
    }
    (0 : ℤ) ∉ S ∧
      (∀ J : Ideal ℤ,
        IsPhiDeltaSPrimaryAny idReduction idExpansion S J →
          IsDeltaPrimary idExpansion J) ∧
      ∃ I : Ideal ℤ,
        I ≠ ⊤ ∧
        ¬ IsDeltaPrimary idExpansion ((idReduction : IdealReduction ℤ) I) := by
  intro S
  refine ⟨fun h ↦ h rfl, ?_, Ideal.span {(4 : ℤ)}, ?_, ?_⟩
  · rintro J ⟨s, _, _, hdisj, _⟩
    have hJ : J = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      by_contra hx0
      exact Set.disjoint_left.mp hdisj hx hx0
    subst hJ
    refine ⟨one_mem _, bot_ne_top, by simp, fun {a b} hab ↦ ?_⟩
    rw [Submodule.mem_bot, mul_eq_zero] at hab
    simpa using hab
  · intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span {(4 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨k, hk⟩
    omega
  · rintro ⟨_, _, _, hprim⟩
    have h22 : (2 : ℤ) * 2 ∈ (idReduction : IdealReduction ℤ) (Ideal.span {(4 : ℤ)}) := by
      rw [idReduction_apply, Ideal.mem_span_singleton]
      exact ⟨1, by norm_num⟩
    rcases hprim h22 with h2 | h2
    · rw [one_mul, idReduction_apply, Ideal.mem_span_singleton] at h2
      rcases h2 with ⟨k, hk⟩
      omega
    · rw [idExpansion_apply, one_mul, idReduction_apply, Ideal.mem_span_singleton] at h2
      rcases h2 with ⟨k, hk⟩
      omega

/-- Counterexample for `arXiv:2207.02065v1`, Corollary 2.29(2) (p. 8): in `R = ZMod 4` with
`S = {1}`, every weakly-`S`-primary ideal of `R` is primary (both `⊥` and `⟨2⟩` are primary), yet
`ZMod 4` is not an integral domain (`2 * 2 = 0` with `2 ≠ 0`). -/
public theorem cor_2_29_counterexample :
    (∀ I : Ideal (ZMod 4),
      (∃ s ∈ (⊥ : Submonoid (ZMod 4)), IsWeaklySPrimary (⊥ : Submonoid (ZMod 4)) s I) →
        I.IsPrimary) ∧
    ¬ IsDomain (ZMod 4) := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨-, -, -, hne, -, -⟩
    have h1_not : (1 : ZMod 4) ∉ I := fun h1 ↦ hne ((Ideal.eq_top_iff_one I).mpr h1)
    have h3_not : (3 : ZMod 4) ∉ I := by
      intro h3
      apply h1_not
      have hmul : (3 : ZMod 4) * 3 = 1 := by decide
      rw [← hmul]
      exact I.mul_mem_right 3 h3
    rw [Ideal.isPrimary_iff]
    refine ⟨hne, fun {a b} hab ↦ ?_⟩
    by_cases h2 : (2 : ZMod 4) ∈ I
    · have hI : I = Ideal.span {2} := by
        apply le_antisymm
        · intro x hx
          fin_cases x
          · exact Submodule.zero_mem _
          · exact absurd hx h1_not
          · exact Ideal.subset_span rfl
          · exact absurd hx h3_not
        · exact (Ideal.span_singleton_le_iff_mem I).mpr h2
      subst hI
      rw [Ideal.mem_span_singleton] at hab ⊢
      rw [Ideal.mem_radical_iff]
      fin_cases a <;> fin_cases b
      all_goals
        dsimp only at hab ⊢
        simp only [Ideal.mem_span_singleton]
        first
        | exact Or.inl (Exists.intro (0 : ZMod 4) rfl)
        | exact Or.inl (Exists.intro (1 : ZMod 4) rfl)
        | exact Or.inr (Exists.intro (2 : ℕ) (Exists.intro (0 : ZMod 4) rfl))
        | (exfalso
           rcases hab with ⟨c, hc⟩
           fin_cases c <;> dsimp only at hc <;> revert hc <;> decide)
    · have hI : I = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        fin_cases x
        · exact Submodule.zero_mem _
        · exact absurd hx h1_not
        · exact absurd hx h2
        · exact absurd hx h3_not
      subst hI
      rw [Submodule.mem_bot] at hab
      rw [Submodule.mem_bot, Ideal.mem_radical_iff]
      fin_cases a <;> fin_cases b
      all_goals
        dsimp only at hab ⊢
        first
        | exact Or.inl rfl
        | exact Or.inr ⟨2, rfl⟩
        | (exfalso; revert hab; decide)
  · intro hdom
    have hmul : (2 : ZMod 4) * 2 = 0 := by decide
    have hzero := mul_eq_zero.mp hmul
    revert hzero
    decide

end Proposition227AndCorollary229

section Corollaries228And229

/-- Counterexample for `arXiv:2207.02065v1`, Corollaries 2.28 and 2.29 (pp. 7–8): without the
side condition `0 ∉ S` (`Disjoint (⊥ : Ideal R) S`), taking `R = ZMod 6` and `S = ⊤` makes every
ideal meet `S`, so condition (1) holds vacuously while `ZMod 6` is not a domain and
`(⊥ : Ideal (ZMod 6))` is not primary (`2 * 3 = 0` with `2 ≠ 0` and `3^n ∉ {0}`). -/
public theorem cor_2_28_cor_2_29_zero_in_S_counterexample :
    (0 : ZMod 6) ∈ (⊤ : Submonoid (ZMod 6)) ∧
    (∀ I : Ideal (ZMod 6),
      (∃ s ∈ (⊤ : Submonoid (ZMod 6)), IsWeaklySPrime (⊤ : Submonoid (ZMod 6)) s I) →
        I.IsPrime) ∧
    (∀ I : Ideal (ZMod 6),
      (∃ s ∈ (⊤ : Submonoid (ZMod 6)), IsWeaklySPrimary (⊤ : Submonoid (ZMod 6)) s I) →
        I.IsPrimary) ∧
    ¬ IsDomain (ZMod 6) ∧
    ¬ (⊥ : Ideal (ZMod 6)).IsPrimary := by
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · rintro I ⟨s, _, _, _, hdisj, _⟩
    exfalso
    rw [Set.disjoint_left] at hdisj
    exact hdisj I.zero_mem trivial
  · rintro I ⟨s, _, _, _, hdisj, _⟩
    exfalso
    rw [Set.disjoint_left] at hdisj
    exact hdisj I.zero_mem trivial
  · intro hdom
    have hmul : (2 : ZMod 6) * 3 = 0 := by decide
    have hzero := mul_eq_zero.mp hmul
    revert hzero
    decide
  · intro hprim
    rw [Ideal.isPrimary_iff] at hprim
    have hmul : (2 : ZMod 6) * 3 ∈ (⊥ : Ideal (ZMod 6)) := by
      rw [Submodule.mem_bot]
      decide
    rcases hprim.2 hmul with h2 | h3
    · rw [Submodule.mem_bot] at h2
      revert h2
      decide
    · obtain ⟨n, hn⟩ := h3
      rw [Submodule.mem_bot] at hn
      have h3pow : (3 : ZMod 6) ^ n ≠ 0 := by
        cases n with
        | zero => decide
        | succ k =>
          have h3k : ∀ m : ℕ, (3 : ZMod 6) ^ (m + 1) = 3 := by
            intro m
            induction m with
            | zero => decide
            | succ m ih =>
              rw [pow_succ, ih]
              decide
          rw [h3k k]
          decide
      exact h3pow hn

end Corollaries228And229

end Papers.arxiv_2207_02065
