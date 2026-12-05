module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.Zsqrtd.SignedPell
public import Mathlib.RingTheory.QuadraticAlgebra
public import Papers.arxiv_2211_04315.PellSolutions
public import Papers.arxiv_2211_04315.SmoothTwinCorrespondence

/-!
# The Small Primes Heuristic and Real Quadratic Units

This module formalizes Subsection 3.3 on the Chinese remainder theorem
count for Pell solutions modulo prime factors of `Δ` and the order-level Section 4
(*Discussion*) bridge between solving `x ^ 2 - D * y ^ 2 = 1` and units of `ℤ√D` (`ℤ[√D]`),
which equals the ring of integers of `ℚ(√D)` when `D` is squarefree with `D % 4 ≠ 1`, for Jan
Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, *"Finding twin smooth integers
by solving Pell equations"*, `arXiv:2211.04315v1`. See `RealQuadraticClassNumber.lean` for the
canonical ring-of-integers units `(NumberField.RingOfIntegers (QuadraticAlgebra ℚ D 0))ˣ`, the
`D % 4 = 1` half-integer unit theory, Dirichlet's class number formula, and Gauss's 1801
conjecture.

## Main declarations

* `Papers.arxiv_2211_04315.zmod_sq_eq_one_iff`,
  `Papers.arxiv_2211_04315.zmodProdEquivPi`,
  `Papers.arxiv_2211_04315.zmodEquivPiOfList`,
  `Papers.arxiv_2211_04315.pellModEquivOddSignSeq`, and
  `Papers.arxiv_2211_04315.pellModEquivSignSeq`: square roots of `1` modulo primes and Chinese
  remainder bijections with `{i : Fin ps.length // ps[i] ≠ 2} → Bool` for arbitrary squarefree
  `Δ` and `Fin ps.length → Bool` for odd squarefree `Δ`.
* `Papers.arxiv_2211_04315.existsUnique_pellCongruence_in_Ico`,
  `Papers.arxiv_2211_04315.card_zmod_sq_eq_one_of_primes`,
  `Papers.arxiv_2211_04315.card_zmod_sq_eq_one_of_odd_primes`,
  `Papers.arxiv_2211_04315.card_pellSolutions_in_Ico_of_primes`,
  `Papers.arxiv_2211_04315.card_pellSolutions_in_Ico`,
  `Papers.arxiv_2211_04315.card_pellSolutions_in_Ico_of_two_mem`, and
  `Papers.arxiv_2211_04315.card_zmod_sq_eq_one_six`: unique lift per interval of length `Δ`,
  the general `2 ^ (ps.countP (· ≠ 2))` count for arbitrary squarefree `Δ = ps.prod` (`2 ^ n` for
  odd `Δ` and `2 ^ (n - 1)` when `2 ∈ ps`), and the `Δ = 6` collapse counterexample.
* `Papers.arxiv_2211_04315.zsqrtdEquivQuadraticAlgebra`,
  `Papers.arxiv_2211_04315.pellSolutionOfUnit`,
  `Papers.arxiv_2211_04315.pellSolutionOfFundUnit_isFundamental`,
  `Papers.arxiv_2211_04315.pellSolutionOfFundUnit_eq_pellFundSol`,
  `Papers.arxiv_2211_04315.abs_two_mul_pellFundSol_x_sub_fundUnit`,
  `Papers.arxiv_2211_04315.abs_two_mul_pellFundSol_x_sub_fundUnit_sq_of_fundSign_neg_one`,
  `Papers.arxiv_2211_04315.pellSolutionOfUnit_two_fund`, and
  `Papers.arxiv_2211_04315.not_pell_of_fundUnit_sq_without_D`: ring isomorphism
  `ℤ√D ≃+* QuadraticAlgebra ℤ D 0`, construction of `Pell.Solution₁ D` from units of `ℤ√D`,
  equivalence between `Pell.fundZsqrtd D` and `pellFundSol D`, the approximation error bounds
  `|2 * x₁ - ε_D| = ε_D⁻¹ < 1` (`Pell.fundSign D = 1`) and
  `|2 * x₁ - ε_D ^ 2| = (ε_D ^ 2)⁻¹ < 1` (`Pell.fundSign D = -1`), and the `D = 2`
  counterexample to the unscaled norm-`-1` square formula `(t ^ 2 + u ^ 2, 2 * t * u)`.

## Source correspondence

Corresponds to `pell-twins.tex` (`arXiv:2211.04315v1`):
* Subsection 3.3 (`\label{sec:smallPrime}`, lines 493–504): `zmod_sq_eq_one_iff`,
  `zmodProdEquivPi`, `zmodEquivPiOfList`, `pellModEquivOddSignSeq`, `pellModEquivSignSeq`,
  `existsUnique_pellCongruence_in_Ico`, `card_zmod_sq_eq_one_of_primes`,
  `card_zmod_sq_eq_one_of_odd_primes`, `card_pellSolutions_in_Ico_of_primes`,
  `card_pellSolutions_in_Ico`, `card_pellSolutions_in_Ico_of_two_mem`,
  `card_zmod_sq_eq_one_six`.
* Section 4 (*Discussion*, line 527; continued in `RealQuadraticClassNumber.lean`):
  `zsqrtdEquivQuadraticAlgebra`, `zsqrtd_unit_norm_eq_one_or_neg_one`, `pell_eq_of_norm_neg_one`,
  `pellSolutionOfUnit`, `pellSolutionOfFundUnit_isFundamental`,
  `pellSolutionOfFundUnit_eq_pellFundSol`, `abs_two_mul_pellFundSol_x_sub_fundUnit`,
  `abs_two_mul_pellFundSol_x_sub_fundUnit_sq_of_fundSign_neg_one`,
  `pellSolutionOfUnit_two_fund`, `not_pell_of_fundUnit_sq_without_D`.

## Formalization Notes

* In `arXiv:2211.04315v1` Subsection 3.3 (lines 498–504), for `Δ = p₁ ⋯ pₙ` (`Δ ∈ Q'`), the prose
  associates `x mod pᵢ` to a sign sequence `s ∈ {-1, +1} ^ n` and counts `2 ^ n` residue classes
  per interval of length `Δ`. When `2 ∣ Δ` (which holds for `2 ^ (t - 1) - 1` of the `2 ^ t - 1`
  elements of `Q'(B)` when `t = π(B) ≥ 2`, since `2 ∉ Q'(B)`, e.g. `6 ∈ Q'(3)`), `1 ≡ -1 (mod 2)`
  identifies pairs of sign sequences differing at `pᵢ = 2`, giving `2 ^ (ps.countP (· ≠ 2))`
  (`= 2 ^ (n - 1)`) distinct solutions per interval of length `Δ` rather than `2 ^ n`
  (`card_zmod_sq_eq_one_six`, `card_zmod_sq_eq_one_of_primes`,
  `card_pellSolutions_in_Ico_of_primes`, `card_pellSolutions_in_Ico_of_two_mem`).
* In `arXiv:2211.04315v1` Section 4 (line 527), for a fundamental unit `ε_D = t + u √D` of norm
  `-1`, the squared Pell solution is printed as `x = t ^ 2 + u ^ 2, y = 2 * t * u`, omitting the
  factor `D`; since `ε_D ^ 2 = (t ^ 2 + D * u ^ 2) + 2 * t * u * √D`, the actual solution to
  `x ^ 2 - D * y ^ 2 = 1` is `x = t ^ 2 + D * u ^ 2, y = 2 * t * u`
  (`pellSolutionOfUnit_of_norm_neg_one`, `not_pell_of_fundUnit_sq_without_D`).
-/

public section

namespace Papers.arxiv_2211_04315

/-! ### Subsection 3.3: The Small Primes Heuristic -/

section SmallPrimesHeuristic

/-- For any prime `p`, `(x : ZMod p) ^ 2 = 1` if and only if `x = 1` or `x = -1`. -/
theorem zmod_sq_eq_one_iff {p : ℕ} (hp : p.Prime) (x : ZMod p) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hx : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  constructor
  · intro hsq
    have h0 : (((((x.val : ℤ) - 1) * ((x.val : ℤ) + 1)) : ℤ) : ZMod p) = 0 := by
      push_cast
      linear_combination hsq
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp ⟨k, hk⟩ with h1 | h2
    · left
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
      push_cast at hz
      exact sub_eq_zero.mp hz
    · right
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h2
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
  · rintro (h1 | h2)
    · rw [h1, one_pow]
    · rw [h2, neg_one_sq]

/-- Chinese remainder ring isomorphism between `ZMod ps.prod` and `∀ i : Fin ps.length, ZMod ps[i]`
for a pairwise coprime list `ps`. -/
def zmodProdEquivPi :
    (ps : List ℕ) → ps.Pairwise Nat.Coprime →
      ZMod ps.prod ≃+* ∀ i : Fin ps.length, ZMod ps[i]
  | [], _ =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ by
        change (0 : ZMod 1) = x
        exact Subsingleton.elim _ _
      right_inv := fun f ↦ by
        ext i
        exact Fin.elim0 i
      map_mul' := fun _ _ ↦ by
        ext i
        exact Fin.elim0 i
      map_add' := fun _ _ ↦ by
        ext i
        exact Fin.elim0 i }
  | p :: qs, hps =>
    have hcop : Nat.Coprime p qs.prod :=
      Nat.coprime_list_prod_right_iff.mpr (List.pairwise_cons.mp hps).1
    let e₁ := ZMod.chineseRemainder hcop
    let e₂ := RingEquiv.prodCongr (RingEquiv.refl (ZMod p))
      (zmodProdEquivPi qs (List.pairwise_cons.mp hps).2)
    let e₃ : ZMod p × (∀ i : Fin qs.length, ZMod qs[i]) ≃+*
        ∀ i : Fin (p :: qs).length, ZMod (p :: qs)[i] :=
      { toFun := fun x ↦ Fin.cases x.1 x.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    (e₁.trans e₂).trans e₃

private theorem zmodProdEquivPi_apply (ps : List ℕ) (hps : ps.Pairwise Nat.Coprime)
    (hpos : ∀ p ∈ ps, 0 < p) (r : ZMod ps.prod) (i : Fin ps.length) :
    zmodProdEquivPi ps hps r i = (r.val : ZMod ps[i]) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p qs ih =>
    have hp0 : 0 < p := hpos p List.mem_cons_self
    have hqs0 : ∀ q ∈ qs, 0 < q := fun q hq ↦ hpos q (List.mem_cons_of_mem p hq)
    have hqsp : 0 < qs.prod := List.prod_pos hqs0
    have : NeZero (p :: qs).prod := ⟨by rw [List.prod_cons]; exact Nat.mul_ne_zero hp0.ne' hqsp.ne'⟩
    have : NeZero p := ⟨hp0.ne'⟩
    have : NeZero qs.prod := ⟨hqsp.ne'⟩
    have hcop : Nat.Coprime p qs.prod :=
      Nat.coprime_list_prod_right_iff.mpr (List.pairwise_cons.mp hps).1
    have hfst : (ZMod.chineseRemainder hcop r).1 = (r.val : ZMod p) := by
      have h1 : (ZMod.chineseRemainder hcop r).1 =
          (ZMod.cast r : ZMod p × ZMod qs.prod).1 := rfl
      rw [h1, Prod.fst_zmod_cast, ZMod.cast_eq_val]
    have hsnd : (ZMod.chineseRemainder hcop r).2 = (r.val : ZMod qs.prod) := by
      have h2 : (ZMod.chineseRemainder hcop r).2 =
          (ZMod.cast r : ZMod p × ZMod qs.prod).2 := rfl
      rw [h2, Prod.snd_zmod_cast, ZMod.cast_eq_val]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hfst
    · change zmodProdEquivPi qs (List.pairwise_cons.mp hps).2
        (ZMod.chineseRemainder hcop r).2 j = (r.val : ZMod qs[j])
      rw [hsnd, ih (List.pairwise_cons.mp hps).2 hqs0,
        ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq r.val qs.prod).of_dvd (List.dvd_prod (List.getElem_mem j.isLt))

/-- Maps a Boolean sign to `1` or `-1` in `ZMod p`. -/
def signZMod (p : ℕ) (b : Bool) : ZMod p :=
  if b then 1 else -1

/-- Definitional equation for `signZMod`. -/
theorem signZMod_def (p : ℕ) (b : Bool) :
    signZMod p b = if b then 1 else -1 := by
  rfl

private theorem signZMod_sq (p : ℕ) (b : Bool) : signZMod p b ^ 2 = 1 := by
  cases b <;> simp [signZMod]

private theorem decide_signZMod_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (b : Bool) :
    decide (signZMod p b = 1) = b := by
  have h2p : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  cases b <;> simp [signZMod, @ZMod.neg_one_ne_one p h2p]

private theorem signZMod_decide_eq {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : x ^ 2 = 1) :
    signZMod p (decide (x = 1)) = x := by
  rcases (zmod_sq_eq_one_iff hp x).mp hx with rfl | rfl
  · simp [signZMod]
  · by_cases h1 : (-1 : ZMod p) = 1
    · simp [signZMod, h1]
    · simp [signZMod, h1]

/-- Chinese remainder ring isomorphism between `ZMod Δ` and `∀ i : Fin ps.length, ZMod ps[i]`
for a list of distinct primes `ps` with `Δ = ps.prod`. -/
noncomputable def zmodEquivPiOfList (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) {Δ : ℕ} (hΔ : Δ = ps.prod) :
    ZMod Δ ≃+* ∀ i : Fin ps.length, ZMod ps[i] :=
  have hcop : ps.Pairwise Nat.Coprime :=
    hnodup.pairwise_of_forall_ne fun p hp q hq hpq ↦
      (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  (ZMod.ringEquivCongr hΔ).trans (zmodProdEquivPi ps hcop)

private theorem zmodEquivPiOfList_apply (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) {Δ : ℕ} (hΔ : Δ = ps.prod)
    (r : ZMod Δ) (i : Fin ps.length) :
    zmodEquivPiOfList ps hnodup hprime hΔ r i = (r.val : ZMod ps[i]) := by
  subst hΔ
  have hpos : ∀ p ∈ ps, 0 < p := fun p hp ↦ (hprime p hp).pos
  have hcop : ps.Pairwise Nat.Coprime :=
    hnodup.pairwise_of_forall_ne fun p hp q hq hpq ↦
      (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  change zmodProdEquivPi ps hcop (ZMod.ringEquivCongr rfl r) i = (r.val : ZMod ps[i])
  rw [ZMod.ringEquivCongr_refl_apply, zmodProdEquivPi_apply ps hcop hpos]

private theorem zmod_eq_one_of_sq_eq_one_of_eq_two {p : ℕ} (hp2 : p = 2) {x : ZMod p}
    (hx : x ^ 2 = 1) : x = 1 := by
  subst hp2
  rcases (zmod_sq_eq_one_iff Nat.prime_two x).mp hx with rfl | rfl
  · rfl
  · decide

/-- Chinese remainder bijection between `{r : ZMod Δ // r ^ 2 = 1}` and sign assignments on the
odd prime factors `{i : Fin ps.length // ps[i] ≠ 2} → Bool` for arbitrary squarefree
`Δ = ps.prod` (odd or even). -/
noncomputable def pellModEquivOddSignSeq (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) {Δ : ℕ} (hΔ : Δ = ps.prod) :
    {r : ZMod Δ // r ^ 2 = 1} ≃ ({i : Fin ps.length // ps[i] ≠ 2} → Bool) where
  toFun r i := decide (((r : ZMod Δ).val : ZMod ps[i.1]) = 1)
  invFun s :=
    ⟨(zmodEquivPiOfList ps hnodup hprime hΔ).symm
        (fun i ↦ if hi : ps[i] ≠ 2 then signZMod ps[i] (s ⟨i, hi⟩) else 1), by
      apply (zmodEquivPiOfList ps hnodup hprime hΔ).injective
      rw [map_pow, map_one, RingEquiv.apply_symm_apply]
      ext i
      change (if hi : ps[i] ≠ 2 then signZMod ps[i] (s ⟨i, hi⟩) else (1 : ZMod ps[i])) ^ 2 =
        (1 : ZMod ps[i])
      split_ifs with hi
      · exact signZMod_sq ps[i] (s ⟨i, hi⟩)
      · exact one_pow 2⟩
  left_inv r := by
    ext
    apply (zmodEquivPiOfList ps hnodup hprime hΔ).injective
    rw [RingEquiv.apply_symm_apply]
    ext i
    have hri_sq : (((r : ZMod Δ).val : ZMod ps[i])) ^ 2 = 1 := by
      rw [← zmodEquivPiOfList_apply ps hnodup hprime hΔ r i, ← Pi.pow_apply, ← map_pow, r.2,
        map_one, Pi.one_apply]
    rw [zmodEquivPiOfList_apply ps hnodup hprime hΔ r i]
    change (if hi : ps[i] ≠ 2 then
        signZMod ps[i] (decide (((r : ZMod Δ).val : ZMod ps[i]) = 1)) else (1 : ZMod ps[i])) =
      ((r : ZMod Δ).val : ZMod ps[i])
    split_ifs with hi
    · exact signZMod_decide_eq (hprime ps[i] (List.getElem_mem i.isLt)) hri_sq
    · exact (zmod_eq_one_of_sq_eq_one_of_eq_two (Classical.not_not.mp hi) hri_sq).symm
  right_inv s := by
    ext ⟨i, hi⟩
    dsimp only
    have hval : (((zmodEquivPiOfList ps hnodup hprime hΔ).symm
        (fun j ↦ if hj : ps[j] ≠ 2 then signZMod ps[j] (s ⟨j, hj⟩) else 1)).val : ZMod ps[i]) =
        signZMod ps[i] (s ⟨i, hi⟩) := by
      rw [← zmodEquivPiOfList_apply ps hnodup hprime hΔ, RingEquiv.apply_symm_apply]
      exact dite_eq_left_of_eq_true (eq_true hi)
    rw [hval]
    exact decide_signZMod_eq (hprime ps[i] (List.getElem_mem i.isLt)) hi (s ⟨i, hi⟩)

/-- Forward evaluation of `pellModEquivOddSignSeq`. -/
@[simp, grind =]
theorem pellModEquivOddSignSeq_apply (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) {Δ : ℕ} (hΔ : Δ = ps.prod)
    (r : {r : ZMod Δ // r ^ 2 = 1}) (i : {i : Fin ps.length // ps[i] ≠ 2}) :
    pellModEquivOddSignSeq ps hnodup hprime hΔ r i =
      decide (((r : ZMod Δ).val : ZMod ps[i.1]) = 1) := by
  rfl

/-- Explicit Chinese remainder bijection between `{r : ZMod Δ // r ^ 2 = 1}` and sign sequences
`Fin ps.length → Bool` for odd squarefree `Δ = ps.prod`. -/
noncomputable def pellModEquivSignSeq (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p ≠ 2)
    {Δ : ℕ} (hΔ : Δ = ps.prod) :
    {r : ZMod Δ // r ^ 2 = 1} ≃ (Fin ps.length → Bool) where
  toFun r i := decide (((r : ZMod Δ).val : ZMod ps[i]) = 1)
  invFun s :=
    ⟨(zmodEquivPiOfList ps hnodup hprime hΔ).symm (fun i ↦ signZMod ps[i] (s i)), by
      have hmap : (zmodEquivPiOfList ps hnodup hprime hΔ)
          ((zmodEquivPiOfList ps hnodup hprime hΔ).symm (fun i ↦ signZMod ps[i] (s i)) ^ 2) =
          (zmodEquivPiOfList ps hnodup hprime hΔ) 1 := by
        rw [map_pow, map_one, RingEquiv.apply_symm_apply]
        ext i
        exact signZMod_sq ps[i] (s i)
      exact (zmodEquivPiOfList ps hnodup hprime hΔ).injective hmap⟩
  left_inv r := by
    ext
    apply (zmodEquivPiOfList ps hnodup hprime hΔ).injective
    rw [RingEquiv.apply_symm_apply]
    ext i
    have hri_sq : (((r : ZMod Δ).val : ZMod ps[i])) ^ 2 = 1 := by
      rw [← zmodEquivPiOfList_apply ps hnodup hprime hΔ r i, ← Pi.pow_apply, ← map_pow, r.2,
        map_one, Pi.one_apply]
    rw [zmodEquivPiOfList_apply ps hnodup hprime hΔ r i]
    exact signZMod_decide_eq (hprime ps[i] (List.getElem_mem i.isLt)) hri_sq
  right_inv s := by
    ext i
    dsimp only
    have hval : (((zmodEquivPiOfList ps hnodup hprime hΔ).symm
        (fun j ↦ signZMod ps[j] (s j))).val : ZMod ps[i]) = signZMod ps[i] (s i) := by
      rw [← zmodEquivPiOfList_apply ps hnodup hprime hΔ, RingEquiv.apply_symm_apply]
    rw [hval]
    exact decide_signZMod_eq (hprime ps[i] (List.getElem_mem i.isLt))
      (hodd ps[i] (List.getElem_mem i.isLt)) (s i)

/-- Forward evaluation of `pellModEquivSignSeq`. -/
@[simp, grind =]
theorem pellModEquivSignSeq_apply (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p ≠ 2)
    {Δ : ℕ} (hΔ : Δ = ps.prod) (r : {r : ZMod Δ // r ^ 2 = 1}) (i : Fin ps.length) :
    pellModEquivSignSeq ps hnodup hprime hodd hΔ r i =
      decide (((r : ZMod Δ).val : ZMod ps[i]) = 1) := by
  rfl

/-- Inverse evaluation of `pellModEquivSignSeq` modulo each prime factor `ps[i]`. -/
theorem pellModEquivSignSeq_symm_apply_mod (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p ≠ 2)
    {Δ : ℕ} (hΔ : Δ = ps.prod) (s : Fin ps.length → Bool) (i : Fin ps.length) :
    ((((pellModEquivSignSeq ps hnodup hprime hodd hΔ).symm s :
        {r : ZMod Δ // r ^ 2 = 1}) : ZMod Δ).val : ZMod ps[i]) =
      if s i then 1 else -1 := by
  set e := zmodEquivPiOfList ps hnodup hprime hΔ
  change ((e.symm (fun j ↦ signZMod ps[j] (s j))).val : ZMod ps[i]) = if s i then 1 else -1
  rw [← zmodEquivPiOfList_apply ps hnodup hprime hΔ, e.apply_symm_apply]
  rfl

private theorem card_fin_subtype_ne_two :
    (ps : List ℕ) → Fintype.card {i : Fin ps.length // ps[i] ≠ 2} = ps.countP (· ≠ 2)
  | [] => by simp
  | p :: qs => by
    let e : {i : Fin (p :: qs).length // (p :: qs)[i] ≠ 2} ≃
        {u : Unit // p ≠ 2} ⊕ {j : Fin qs.length // qs[j] ≠ 2} :=
      { toFun := fun ⟨i, hi⟩ ↦ Fin.cases (motive := fun k ↦ (p :: qs)[k] ≠ 2 →
            {u : Unit // p ≠ 2} ⊕ {j : Fin qs.length // qs[j] ≠ 2})
          (fun h0 ↦ Sum.inl ⟨(), h0⟩) (fun j hj ↦ Sum.inr ⟨j, hj⟩) i hi
        invFun := fun
          | Sum.inl ⟨(), h0⟩ => ⟨0, h0⟩
          | Sum.inr ⟨j, hj⟩ => ⟨j.succ, hj⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          refine Subtype.ext ?_
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        right_inv := fun
          | Sum.inl ⟨(), _⟩ => rfl
          | Sum.inr ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, card_fin_subtype_ne_two qs, List.countP_cons]
    by_cases hp : p = 2
    · subst hp
      simp
    · have hu : Fintype.card {u : Unit // p ≠ 2} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨(), hp⟩, fun ⟨(), _⟩ ↦ rfl⟩
      rw [hu, decide_eq_true hp]
      simp [Nat.add_comm]

private theorem countP_ne_two_of_two_mem :
    {ps : List ℕ} → ps.Nodup → 2 ∈ ps → ps.countP (· ≠ 2) = ps.length - 1
  | [], _, h2 => nomatch h2
  | p :: qs, hnodup, h2 => by
    rcases List.nodup_cons.mp hnodup with ⟨hp_not_mem, hqs_nodup⟩
    rw [List.countP_cons, List.length_cons]
    rcases List.mem_cons.mp h2 with rfl | h2_qs
    · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, Nat.add_sub_cancel]
      exact List.countP_eq_length.mpr fun q hq ↦ decide_eq_true fun hq2 ↦ hp_not_mem (hq2 ▸ hq)
    · have hp2 : p ≠ 2 := fun h ↦ hp_not_mem (h ▸ h2_qs)
      have hlen : 1 ≤ qs.length := List.length_pos_of_mem h2_qs
      simp only [decide_eq_true hp2, ↓reduceIte, countP_ne_two_of_two_mem hqs_nodup h2_qs]
      omega

/-- For any squarefree `Δ = ps.prod` factored into distinct primes `ps` (odd or even), the number
of solutions to `r ^ 2 = 1` in `ZMod Δ` equals `2 ^ (ps.countP (· ≠ 2))`. -/
theorem card_zmod_sq_eq_one_of_primes (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) {Δ : ℕ} [NeZero Δ] (hΔ : Δ = ps.prod) :
    Fintype.card {r : ZMod Δ // r ^ 2 = 1} = 2 ^ (ps.countP (· ≠ 2)) := by
  rw [Fintype.card_congr (pellModEquivOddSignSeq ps hnodup hprime hΔ),
    Fintype.card_fun, Fintype.card_bool, card_fin_subtype_ne_two ps]

/-- For odd squarefree `Δ = ps.prod` with `ps.length` distinct odd primes, the number of
solutions to `r ^ 2 = 1` in `ZMod Δ` equals `2 ^ ps.length`. -/
theorem card_zmod_sq_eq_one_of_odd_primes (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p ≠ 2)
    {Δ : ℕ} [NeZero Δ] (hΔ : Δ = ps.prod) :
    Fintype.card {r : ZMod Δ // r ^ 2 = 1} = 2 ^ ps.length := by
  rw [card_zmod_sq_eq_one_of_primes ps hnodup hprime hΔ,
    List.countP_eq_length.mpr fun p hp ↦ decide_eq_true (hodd p hp)]

/-- Counterexample for even `Δ = 2 * 3 = 6 ∈ pellDeltaFinset 3`: `{r : ZMod 6 // r ^ 2 = 1}`
and the solution set to `x ^ 2 ≡ 1 [ZMOD 6]` in `[0, 6)` each have cardinality `2 = 2 ^ (2 - 1)`
rather than `2 ^ 2 = 4`. -/
theorem card_zmod_sq_eq_one_six :
    6 ∈ pellDeltaFinset 3 ∧
      Fintype.card {r : ZMod 6 // r ^ 2 = 1} = 2 ∧
      Fintype.card {r : ZMod 6 // r ^ 2 = 1} ≠ 2 ^ ([2, 3] : List ℕ).length ∧
      ((Finset.Ico (0 : ℤ) 6).filter (fun x : ℤ ↦ decide (x ^ 2 ≡ 1 [ZMOD 6]))).card = 2 ∧
      ((Finset.Ico (0 : ℤ) 6).filter (fun x : ℤ ↦ decide (x ^ 2 ≡ 1 [ZMOD 6]))).card ≠
        2 ^ ([2, 3] : List ℕ).length :=
  ⟨mem_pellDeltaFinset.mpr
      ⟨fun x hx ↦ by
          have hle : x ≤ 2 := by have := Nat.le_of_dvd (by decide) hx; nlinarith
          interval_cases x <;> simp_all,
        (isSmoothNat_of_le (by decide) (by decide : 2 ≤ 3)).mul
          (isSmoothNat_of_le (by decide) (by decide : 3 ≤ 3)),
        by decide⟩,
    by decide, by decide, by decide, by decide⟩

private theorem existsUnique_intCast_eq_zmod_in_Ico {Δ : ℕ} (hΔ : 0 < Δ) (a : ℤ) (r : ZMod Δ) :
    ∃! x : ℤ, x ∈ Finset.Ico a (a + (Δ : ℤ)) ∧ (x : ZMod Δ) = r := by
  have : NeZero Δ := ⟨hΔ.ne'⟩
  have hΔz : (0 : ℤ) < (Δ : ℤ) := Int.natCast_pos.mpr hΔ
  set x₀ : ℤ := a + ((r.val : ℤ) - a) % (Δ : ℤ)
  have hx₀_mem : x₀ ∈ Finset.Ico a (a + (Δ : ℤ)) := by
    rw [Finset.mem_Ico]
    have h1 := Int.emod_nonneg ((r.val : ℤ) - a) hΔz.ne'
    have h2 := Int.emod_lt_of_pos ((r.val : ℤ) - a) hΔz
    omega
  have hx₀_eq : (x₀ : ZMod Δ) = r := by
    dsimp [x₀]
    rw [Int.cast_add, ZMod.intCast_mod, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  refine ⟨x₀, ⟨hx₀_mem, hx₀_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  rw [Finset.mem_Ico] at hy_mem hx₀_mem
  have hsub0 : ((y - x₀ : ℤ) : ZMod Δ) = 0 := by push_cast; rw [hy_eq, hx₀_eq, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - x₀) Δ).mp hsub0
  rcases lt_trichotomy k 0 with hk_lt | rfl | hk_gt
  · have : (Δ : ℤ) * k ≤ -(Δ : ℤ) := by nlinarith
    omega
  · omega
  · have : (Δ : ℤ) ≤ (Δ : ℤ) * k := by nlinarith
    omega

private theorem intCast_zmod_val_eq_intCast {Δ p : ℕ} [NeZero Δ] (hp : p ∣ Δ) (x : ℤ) :
    (((x : ZMod Δ).val : ℕ) : ZMod p) = (x : ZMod p) := by
  rw [← ZMod.cast_eq_val, ZMod.cast_intCast hp]

/-- Interval congruence theorem: for any squarefree `Δ = ps.prod` (odd or even), every fixed sign
sequence `s : Fin ps.length → Bool`, and every integer `a : ℤ`, there exists a unique integer
`x ∈ Finset.Ico a (a + (Δ : ℤ))` matching `s` modulo each `ps[i]` and satisfying
`x ^ 2 ≡ 1 [ZMOD Δ]`. -/
theorem existsUnique_pellCongruence_in_Ico (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime)
    {Δ : ℕ} (hΔ : Δ = ps.prod) (s : Fin ps.length → Bool) (a : ℤ) :
    ∃! x : ℤ, x ∈ Finset.Ico a (a + (Δ : ℤ)) ∧
      (∀ i : Fin ps.length, x ≡ (if s i then (1 : ℤ) else -1) [ZMOD ps[i]]) ∧
      x ^ 2 ≡ 1 [ZMOD Δ] := by
  have hpos : ∀ p ∈ ps, 0 < p := fun p hp ↦ (hprime p hp).pos
  have hΔ_pos : 0 < Δ := hΔ ▸ List.prod_pos hpos
  have : NeZero Δ := ⟨hΔ_pos.ne'⟩
  set e := zmodEquivPiOfList ps hnodup hprime hΔ
  set r₀ : ZMod Δ := e.symm (fun i ↦ signZMod ps[i] (s i))
  have hr₀_sq : r₀ ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one, e.apply_symm_apply]
    ext i
    exact signZMod_sq ps[i] (s i)
  obtain ⟨x, ⟨hx_mem, hx_eq⟩, hx_uniq⟩ := existsUnique_intCast_eq_zmod_in_Ico hΔ_pos a r₀
  have hmod_iff : ∀ y : ℤ,
      (∀ i : Fin ps.length, y ≡ (if s i then (1 : ℤ) else -1) [ZMOD ps[i]]) ↔
        (y : ZMod Δ) = r₀ := by
    intro y
    constructor
    · intro hy
      apply e.injective
      ext i
      rw [zmodEquivPiOfList_apply ps hnodup hprime hΔ,
        intCast_zmod_val_eq_intCast (Δ := Δ) (hΔ ▸ List.dvd_prod (List.getElem_mem i.isLt)) y,
        e.apply_symm_apply]
      have hyi := (ZMod.intCast_eq_intCast_iff y (if s i then (1 : ℤ) else -1) ps[i]).mpr (hy i)
      cases hsi : s i <;> simp_all [signZMod_def]
    · intro hy i
      rw [← ZMod.intCast_eq_intCast_iff,
        ← intCast_zmod_val_eq_intCast (Δ := Δ) (hΔ ▸ List.dvd_prod (List.getElem_mem i.isLt)) y,
        hy, ← zmodEquivPiOfList_apply ps hnodup hprime hΔ, e.apply_symm_apply]
      cases hsi : s i <;> simp [signZMod_def]
  have hx_sq : x ^ 2 ≡ 1 [ZMOD Δ] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hx_eq, hr₀_sq]
  exact ⟨x, ⟨hx_mem, (hmod_iff x).mpr hx_eq, hx_sq⟩,
    fun y ⟨hy_mem, hy_mod, _⟩ ↦ hx_uniq y ⟨hy_mem, (hmod_iff y).mp hy_mod⟩⟩

/-- For any squarefree `Δ = ps.prod` factored into distinct primes `ps` (odd or even), every
half-open interval `[a, a + Δ)` of length `Δ` contains `2 ^ (ps.countP (· ≠ 2))` integers `x`
satisfying `x ^ 2 ≡ 1 [ZMOD Δ]`. -/
theorem card_pellSolutions_in_Ico_of_primes (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) {Δ : ℕ} (hΔ : Δ = ps.prod) (a : ℤ) :
    ((Finset.Ico a (a + (Δ : ℤ))).filter
      (fun x : ℤ ↦ decide (x ^ 2 ≡ 1 [ZMOD Δ]))).card = 2 ^ (ps.countP (· ≠ 2)) := by
  classical
  have hpos : ∀ p ∈ ps, 0 < p := fun p hp ↦ (hprime p hp).pos
  have hΔ_pos : 0 < Δ := hΔ ▸ List.prod_pos hpos
  have : NeZero Δ := ⟨hΔ_pos.ne'⟩
  set S := (Finset.Ico a (a + (Δ : ℤ))).filter (fun x : ℤ ↦ decide (x ^ 2 ≡ 1 [ZMOD Δ]))
  have hsq_iff : ∀ x : ℤ, decide (x ^ 2 ≡ 1 [ZMOD Δ]) = true ↔ (x : ZMod Δ) ^ 2 = 1 := by
    intro x
    rw [decide_eq_true_eq, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    rfl
  let pick : {r : ZMod Δ // r ^ 2 = 1} → ℤ := fun r ↦
    Classical.choose (existsUnique_intCast_eq_zmod_in_Ico hΔ_pos a r.1).exists
  have hpick : ∀ r : {r : ZMod Δ // r ^ 2 = 1},
      pick r ∈ Finset.Ico a (a + (Δ : ℤ)) ∧ (pick r : ZMod Δ) = r.1 := fun r ↦
    Classical.choose_spec (existsUnique_intCast_eq_zmod_in_Ico hΔ_pos a r.1).exists
  let e : S ≃ {r : ZMod Δ // r ^ 2 = 1} :=
    { toFun := fun x ↦ ⟨(x.1 : ZMod Δ), (hsq_iff x.1).mp (Finset.mem_filter.mp x.2).2⟩
      invFun := fun r ↦
        ⟨pick r, Finset.mem_filter.mpr ⟨(hpick r).1, (hsq_iff _).mpr (by rw [(hpick r).2, r.2])⟩⟩
      left_inv := fun x ↦ by
        ext
        exact (existsUnique_intCast_eq_zmod_in_Ico hΔ_pos a (x.1 : ZMod Δ)).unique
          (hpick _) ⟨(Finset.mem_filter.mp x.2).1, rfl⟩
      right_inv := fun r ↦ by ext; exact (hpick r).2 }
  rw [← Fintype.card_coe, Fintype.card_congr e,
    card_zmod_sq_eq_one_of_primes ps hnodup hprime hΔ]

/-- For odd squarefree `Δ = ps.prod`, every half-open interval `[a, a + Δ)` of length `Δ`
contains `2 ^ ps.length` integers `x` satisfying `x ^ 2 ≡ 1 [ZMOD Δ]`. -/
theorem card_pellSolutions_in_Ico (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p ≠ 2)
    {Δ : ℕ} (hΔ : Δ = ps.prod) (a : ℤ) :
    ((Finset.Ico a (a + (Δ : ℤ))).filter
      (fun x : ℤ ↦ decide (x ^ 2 ≡ 1 [ZMOD Δ]))).card = 2 ^ ps.length := by
  rw [card_pellSolutions_in_Ico_of_primes ps hnodup hprime hΔ a,
    List.countP_eq_length.mpr fun p hp ↦ decide_eq_true (hodd p hp)]

/-- For even squarefree `Δ = ps.prod` (`2 ∈ ps`), every half-open interval `[a, a + Δ)` of length
`Δ` contains `2 ^ (ps.length - 1)` integers `x` satisfying `x ^ 2 ≡ 1 [ZMOD Δ]`, since `+1` and
`-1` coincide modulo `2`. -/
theorem card_pellSolutions_in_Ico_of_two_mem (ps : List ℕ) (hnodup : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) (h2 : 2 ∈ ps)
    {Δ : ℕ} (hΔ : Δ = ps.prod) (a : ℤ) :
    ((Finset.Ico a (a + (Δ : ℤ))).filter
      (fun x : ℤ ↦ decide (x ^ 2 ≡ 1 [ZMOD Δ]))).card = 2 ^ (ps.length - 1) := by
  rw [card_pellSolutions_in_Ico_of_primes ps hnodup hprime hΔ a,
    countP_ne_two_of_two_mem hnodup h2]

end SmallPrimesHeuristic

/-! ### Section 4: Real Quadratic Units and Pell Solutions -/

section QuadraticUnits

/-- Every unit `ε` in `ℤ√D` solves the signed Pell equation `ε.1.re ^ 2 - D * ε.1.im ^ 2 = ±1`. -/
theorem zsqrtd_unit_norm_eq_one_or_neg_one {D : ℤ} (ε : (ℤ√D)ˣ) :
    ε.1.re ^ 2 - D * ε.1.im ^ 2 = 1 ∨ ε.1.re ^ 2 - D * ε.1.im ^ 2 = -1 :=
  Pell.isSignedPellSolution_iff.mp (Zsqrtd.isUnit_iff_isSignedPellSolution.mp ε.isUnit)

/-- Algebraic Pell identity for the square of a norm-`-1` unit in `ℤ√D`. -/
theorem pell_eq_of_norm_neg_one {D x y : ℤ} (h : x ^ 2 - D * y ^ 2 = -1) :
    (x ^ 2 + D * y ^ 2) ^ 2 - D * (2 * x * y) ^ 2 = 1 :=
  (Pell.isSignedPellSolution_iff.mpr (Or.inr h)).sq_eq_one

/-- Construct a solution to `x ^ 2 - D * y ^ 2 = 1` (`Pell.Solution₁ D`) from any unit
`ε : (ℤ√D)ˣ`: `(ε.1.re, ε.1.im)` if `N(ε) = 1`, and `(ε.1.re ^ 2 + D * ε.1.im ^ 2,
2 * ε.1.re * ε.1.im)` (i.e. `ε ^ 2`) if `N(ε) = -1`. -/
def pellSolutionOfUnit {D : ℤ} (ε : (ℤ√D)ˣ) : Pell.Solution₁ D :=
  if h : ε.1.re ^ 2 - D * ε.1.im ^ 2 = 1 then
    Pell.Solution₁.mk ε.1.re ε.1.im h
  else
    Pell.Solution₁.mk (ε.1.re ^ 2 + D * ε.1.im ^ 2) (2 * ε.1.re * ε.1.im)
      (pell_eq_of_norm_neg_one ((zsqrtd_unit_norm_eq_one_or_neg_one ε).resolve_left h))

/-- Definitional equation for `pellSolutionOfUnit`. -/
theorem pellSolutionOfUnit_def {D : ℤ} (ε : (ℤ√D)ˣ) :
    pellSolutionOfUnit ε =
      if h : ε.1.re ^ 2 - D * ε.1.im ^ 2 = 1 then
        Pell.Solution₁.mk ε.1.re ε.1.im h
      else
        Pell.Solution₁.mk (ε.1.re ^ 2 + D * ε.1.im ^ 2) (2 * ε.1.re * ε.1.im)
          (pell_eq_of_norm_neg_one ((zsqrtd_unit_norm_eq_one_or_neg_one ε).resolve_left h)) := by
  rfl

/-- When `ε : (ℤ√D)ˣ` has norm `1`, `pellSolutionOfUnit ε` has coordinates
`(ε.1.re, ε.1.im)`. -/
theorem pellSolutionOfUnit_of_norm_one {D : ℤ} (ε : (ℤ√D)ˣ)
    (h : ε.1.re ^ 2 - D * ε.1.im ^ 2 = 1) :
    (pellSolutionOfUnit ε).x = ε.1.re ∧ (pellSolutionOfUnit ε).y = ε.1.im := by
  rw [pellSolutionOfUnit_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ⟨rfl, rfl⟩

/-- When `ε : (ℤ√D)ˣ` has norm `-1`, `pellSolutionOfUnit ε` has coordinates
`(ε.1.re ^ 2 + D * ε.1.im ^ 2, 2 * ε.1.re * ε.1.im)`, matching `ε ^ 2`. -/
theorem pellSolutionOfUnit_of_norm_neg_one {D : ℤ} (ε : (ℤ√D)ˣ)
    (h : ε.1.re ^ 2 - D * ε.1.im ^ 2 = -1) :
    (pellSolutionOfUnit ε).x = ε.1.re ^ 2 + D * ε.1.im ^ 2 ∧
      (pellSolutionOfUnit ε).y = 2 * ε.1.re * ε.1.im ∧
      (pellSolutionOfUnit ε).x = (ε.1 ^ 2).re ∧
      (pellSolutionOfUnit ε).y = (ε.1 ^ 2).im := by
  have hne : ε.1.re ^ 2 - D * ε.1.im ^ 2 ≠ 1 := by omega
  rw [pellSolutionOfUnit_def, dite_eq_right_of_eq_false (eq_false hne)]
  exact ⟨rfl, rfl, by simp [sq]; ring, by simp [sq]; ring⟩

/-- For non-square `D > 0`, any unit `ε : (ℤ√D)ˣ` with positive coordinates `0 < ε.1.re` and
`0 < ε.1.im` produces a positive power `pellNthSol (pellFundSol D hD hsq) n` (`n ≥ 1`). -/
theorem pellSolutionOfUnit_eq_pellNthSol {D : ℤ} (hD : 0 < D) (hsq : ¬ IsSquare D)
    (ε : (ℤ√D)ˣ) (hre : 0 < ε.1.re) (him : 0 < ε.1.im) :
    ∃ n : ℕ, 1 ≤ n ∧ pellSolutionOfUnit ε = pellNthSol (pellFundSol D hD hsq) n := by
  have hpos : 0 < (pellSolutionOfUnit ε).x ∧ 0 < (pellSolutionOfUnit ε).y := by
    rcases zsqrtd_unit_norm_eq_one_or_neg_one ε with h1 | hm1
    · rcases pellSolutionOfUnit_of_norm_one ε h1 with ⟨hx, hy⟩
      exact ⟨hx ▸ hre, hy ▸ him⟩
    · rcases pellSolutionOfUnit_of_norm_neg_one ε hm1 with ⟨hx, hy, _, _⟩
      rw [hx, hy]
      exact ⟨by positivity, by positivity⟩
  exact (eq_pellNthSol_of_pos hD hsq hpos.1 hpos.2).exists

/-- Fundamental-unit equivalence: for any non-square `D ≥ 2`, applying `pellSolutionOfUnit` to the
fundamental unit `(Pell.isUnit_fundZsqrtd hD hsq).unit` of `ℤ√D` yields a fundamental solution of
`x ^ 2 - D * y ^ 2 = 1` (either `(Pell.fundX D, Pell.fundY D)` when `Pell.fundSign D = 1` or
`(Pell.fundX D ^ 2 + D * Pell.fundY D ^ 2, 2 * Pell.fundX D * Pell.fundY D)` when
`Pell.fundSign D = -1`). -/
theorem pellSolutionOfFundUnit_isFundamental {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D) :
    Pell.IsFundamental (pellSolutionOfUnit (Pell.isUnit_fundZsqrtd hD hsq).unit) := by
  set ε : (ℤ√D)ˣ := (Pell.isUnit_fundZsqrtd hD hsq).unit
  have hre : ε.1.re = Pell.fundX D := Pell.re_fundZsqrtd D
  have him : ε.1.im = Pell.fundY D := Pell.im_fundZsqrtd D
  rcases Pell.fundSign_eq_one_or_neg_one hD hsq with hpos | hneg
  · have hnorm1 : ε.1.re ^ 2 - D * ε.1.im ^ 2 = 1 := by
      rw [hre, him, ← Pell.fundSign_def, hpos]
    obtain ⟨hx, hy⟩ := pellSolutionOfUnit_of_norm_one ε hnorm1
    obtain ⟨hp, hfund⟩ := Pell.isFundamental_fund_of_fundSign_eq_one hD hsq hpos
    have heq : pellSolutionOfUnit ε = Pell.Solution₁.mk (Pell.fundX D) (Pell.fundY D) hp := by
      ext
      · exact hx.trans hre
      · exact hy.trans him
    exact heq ▸ hfund
  · have hnorm_neg : ε.1.re ^ 2 - D * ε.1.im ^ 2 = -1 := by
      rw [hre, him, ← Pell.fundSign_def, hneg]
    obtain ⟨hx, hy, _, _⟩ := pellSolutionOfUnit_of_norm_neg_one ε hnorm_neg
    obtain ⟨hp, hfund⟩ := Pell.isFundamental_pell_two_of_fundSign_eq_neg_one hD hsq hneg
    have hpell2_x : Pell.pellX D 2 = Pell.fundX D ^ 2 + D * Pell.fundY D ^ 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Pell.pellX_succ, Pell.pellX_one, Pell.pellY_one]
      ring
    have hpell2_y : Pell.pellY D 2 = 2 * Pell.fundX D * Pell.fundY D := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Pell.pellY_succ, Pell.pellX_one, Pell.pellY_one]
      ring
    have heq : pellSolutionOfUnit ε = Pell.Solution₁.mk (Pell.pellX D 2) (Pell.pellY D 2) hp := by
      ext
      · rw [hx, hre, him]
        exact hpell2_x.symm
      · rw [hy, hre, him]
        exact hpell2_y.symm
    exact heq ▸ hfund

/-- Exact equality between `pellSolutionOfUnit` applied to the fundamental unit of `ℤ√D` and
`pellFundSol D` for every non-square `D ≥ 2`. -/
theorem pellSolutionOfFundUnit_eq_pellFundSol {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D) :
    pellSolutionOfUnit (Pell.isUnit_fundZsqrtd hD hsq).unit =
      pellFundSol D (by omega) hsq :=
  pellFundSol_unique (by omega) hsq (pellSolutionOfFundUnit_isFundamental hD hsq)

/-- Quantitative form of the approximation `ε_D ≈ 2 * x` in the norm-`1` case
(`Pell.fundSign D = 1`): `|2 * x₁ - ε_D| = ε_D⁻¹ < 1`, where `x₁ = (pellFundSol D _ hsq).x` and
`ε_D = Pell.fundUnit D`. -/
theorem abs_two_mul_pellFundSol_x_sub_fundUnit {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D)
    (hpos : Pell.fundSign D = 1) :
    |2 * ((pellFundSol D (by omega) hsq).x : ℝ) - Pell.fundUnit D| = (Pell.fundUnit D)⁻¹ ∧
      (Pell.fundUnit D)⁻¹ < 1 := by
  set ε : (ℤ√D)ˣ := (Pell.isUnit_fundZsqrtd hD hsq).unit
  have hre : ε.1.re = Pell.fundX D := Pell.re_fundZsqrtd D
  have him : ε.1.im = Pell.fundY D := Pell.im_fundZsqrtd D
  have hnorm1 : ε.1.re ^ 2 - D * ε.1.im ^ 2 = 1 := by
    rw [hre, him, ← Pell.fundSign_def, hpos]
  have hx_eq : (pellFundSol D (by omega) hsq).x = Pell.fundX D := by
    rw [← pellSolutionOfFundUnit_eq_pellFundSol hD hsq,
      (pellSolutionOfUnit_of_norm_one ε hnorm1).1, hre]
  have habs := Pell.abs_two_mul_pellX_sub_fundUnit_pow hD hsq 1
  rw [Pell.pellX_one, pow_one, pow_one, ← hx_eq] at habs
  exact ⟨habs, inv_lt_one_of_one_lt₀ (Pell.one_lt_fundUnit hD hsq)⟩

/-- Ring isomorphism between `ℤ√D` and `QuadraticAlgebra ℤ D 0`. -/
def zsqrtdEquivQuadraticAlgebra (D : ℤ) : ℤ√D ≃+* QuadraticAlgebra ℤ D 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv z := by ext <;> rfl
  right_inv z := by ext <;> rfl
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Real-part simp lemma for `zsqrtdEquivQuadraticAlgebra`. -/
@[simp]
theorem zsqrtdEquivQuadraticAlgebra_apply_re (D : ℤ) (z : ℤ√D) :
    (zsqrtdEquivQuadraticAlgebra D z).re = z.re := by rfl

/-- Imaginary-part simp lemma for `zsqrtdEquivQuadraticAlgebra`. -/
@[simp]
theorem zsqrtdEquivQuadraticAlgebra_apply_im (D : ℤ) (z : ℤ√D) :
    (zsqrtdEquivQuadraticAlgebra D z).im = z.im := by rfl

/-- Real-part simp lemma for `(zsqrtdEquivQuadraticAlgebra D).symm`. -/
@[simp]
theorem zsqrtdEquivQuadraticAlgebra_symm_apply_re (D : ℤ) (z : QuadraticAlgebra ℤ D 0) :
    ((zsqrtdEquivQuadraticAlgebra D).symm z).re = z.re := by rfl

/-- Imaginary-part simp lemma for `(zsqrtdEquivQuadraticAlgebra D).symm`. -/
@[simp]
theorem zsqrtdEquivQuadraticAlgebra_symm_apply_im (D : ℤ) (z : QuadraticAlgebra ℤ D 0) :
    ((zsqrtdEquivQuadraticAlgebra D).symm z).im = z.im := by rfl

/-- Quantitative form of the approximation `ε_D ^ 2 ≈ 2 * x₁` in the norm-`-1` case
(`Pell.fundSign D = -1`): `|2 * x₁ - ε_D ^ 2| = (ε_D ^ 2)⁻¹ < 1`, where
`x₁ = (pellFundSol D _ hsq).x` and `ε_D = Pell.fundUnit D`. -/
theorem abs_two_mul_pellFundSol_x_sub_fundUnit_sq_of_fundSign_neg_one {D : ℤ} (hD : 2 ≤ D)
    (hsq : ¬ IsSquare D) (hneg : Pell.fundSign D = -1) :
    |2 * ((pellFundSol D (by omega) hsq).x : ℝ) - Pell.fundUnit D ^ 2| =
        ((Pell.fundUnit D) ^ 2)⁻¹ ∧
      ((Pell.fundUnit D) ^ 2)⁻¹ < 1 := by
  obtain ⟨hp, hfund⟩ := Pell.isFundamental_pell_two_of_fundSign_eq_neg_one hD hsq hneg
  have hx_eq : (pellFundSol D (by omega) hsq).x = Pell.pellX D 2 := by
    have hsol : pellFundSol D (by omega) hsq =
        Pell.Solution₁.mk (Pell.pellX D 2) (Pell.pellY D 2) hp :=
      (pellFundSol_unique (by omega) hsq hfund).symm
    exact congrArg Pell.Solution₁.x hsol
  have habs := Pell.abs_two_mul_pellX_sub_fundUnit_pow hD hsq 2
  rw [← hx_eq, inv_pow] at habs
  have h1 : 1 < Pell.fundUnit D ^ 2 := by
    have hgt := Pell.one_lt_fundUnit hD hsq
    nlinarith
  exact ⟨habs, inv_lt_one_of_one_lt₀ h1⟩

/-- At `D = 2`, the fundamental unit `1 + √2 : (ℤ√2)ˣ` has norm `-1` and maps under
`pellSolutionOfUnit` to `pellSolTwoFund = (3, 2)`. -/
theorem pellSolutionOfUnit_two_fund :
    let ε : (ℤ√2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by ext <;> norm_num, by ext <;> norm_num⟩
    pellSolutionOfUnit ε = pellSolTwoFund := by
  intro ε
  rcases pellSolutionOfUnit_of_norm_neg_one ε (by norm_num [ε]) with ⟨hx, hy, _, _⟩
  ext <;> [rw [hx, pellSolTwoFund_x]; rw [hy, pellSolTwoFund_y]] <;> norm_num [ε]

/-- Counterexample showing why the factor `D` is required in the norm-`-1` fundamental-unit
square formula: at `D = 2` (`¬ IsSquare (2 : ℤ)`), the fundamental unit of `ℤ√2` has
`(Pell.fundX 2, Pell.fundY 2) = (1, 1)` and `Pell.fundSign 2 = -1`; the true square
`(t ^ 2 + D * u ^ 2, 2 * t * u) = (3, 2)` solves `x ^ 2 - 2 * y ^ 2 = 1`, whereas the unscaled
formula `(t ^ 2 + u ^ 2, 2 * t * u) = (2, 2)` gives `2 ^ 2 - 2 * 2 ^ 2 = -4 ≠ 1`. -/
theorem not_pell_of_fundUnit_sq_without_D :
    let D : ℤ := 2
    let t : ℤ := Pell.fundX D
    let u : ℤ := Pell.fundY D
    ¬ IsSquare D ∧ t = 1 ∧ u = 1 ∧ Pell.fundSign D = -1 ∧
      (t ^ 2 + D * u ^ 2) ^ 2 - D * (2 * t * u) ^ 2 = 1 ∧
      (t ^ 2 + u ^ 2) ^ 2 - D * (2 * t * u) ^ 2 = -4 ∧
      (t ^ 2 + u ^ 2) ^ 2 - D * (2 * t * u) ^ 2 ≠ 1 := by
  intro D t u
  have hnsq : ¬ IsSquare (2 : ℤ) := by
    rintro ⟨r, hr⟩
    have hle : r ≤ 1 := by nlinarith
    have hge : -1 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr
  have hsol : Pell.IsSignedPellSolution 2 1 1 :=
    Pell.isSignedPellSolution_iff.mpr (Or.inr (by norm_num))
  obtain ⟨ht, hu⟩ := Pell.fundX_and_fundY_eq_of_isSignedPellSolution_one (by decide) hsol le_rfl
  have hsign : Pell.fundSign 2 = -1 := by
    rw [Pell.fundSign_def, ht, hu]
    norm_num
  refine ⟨hnsq, ht, hu, hsign, ?_⟩
  dsimp only [t, u, D]
  rw [ht, hu]
  norm_num

end QuadraticUnits

end Papers.arxiv_2211_04315
