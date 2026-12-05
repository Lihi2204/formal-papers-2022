module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.CentersPatching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Rational Square Roots, Pythagorean Polar Grid, and Polytime Helpers

Provides:
- Reusable `argminBy` and `ComputableInPolyTime` combinators for polynomial-time algorithms.
- `ratSqrtApprox M q`: exact integer-sqrt rational square root approximation satisfying
  `(1 - 1 / M) * √q < ratSqrtApprox M q ≤ √q` for all `q > 0 : ℚ` and `M ≥ 1`, computable in
  polynomial time in binary encodings (`ComputableInPolyTime`).
- `ratDistApprox M p q`: `(1 - 1 / M)`-accurate polytime rational Euclidean distance.
- `RatPolarParams` and `ratPolarGrid`: exact Pythagorean-triple rational polar grid instantiating
  `PolarGrid` verbatim, inheriting `PolarGrid.exists_close_pt`, `PolarGrid.trapPerim_le`, and
  `PolarGrid.polarGrid_karp_patching_sum` with polynomial-time `closestRatCenter`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Reusable `argminBy` Combinator and Polynomial-Time Certificate -/

/-- Pointwise function extensionality transport for `ComputableInPolyTime` (avoids unfolding
complex binary encodings during unification). -/
theorem computableInPolyTime_congr {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encIn encOut)
    (heq : ∀ a, f a = g a) : ComputableInPolyTime g encIn encOut := by
  have hfun : f = g := funext heq
  exact hfun ▸ hf

/-- Fold-based argmin over a list `l` with fallback `init` minimizing `score` under `lt`. -/
@[expose] def argminBy {α β : Type} (score : α → β) (lt : β → β → Bool) (init : α)
    (l : List α) : α :=
  l.foldl (fun best a => if lt (score a) (score best) then a else best) init

theorem argminBy_eq {α β : Type} (score : α → β) (lt : β → β → Bool) (init : α) (l : List α) :
    argminBy score lt init l =
      l.foldl (fun best a => if lt (score a) (score best) then a else best) init := rfl

theorem argminBy_mem {α β : Type} (score : α → β) (lt : β → β → Bool) (init : α) (l : List α) :
    argminBy score lt init l = init ∨ argminBy score lt init l ∈ l := by
  unfold argminBy
  suffices h : ∀ (acc : α),
      (acc = init ∨ acc ∈ l) →
      (∀ t : List α, (∀ x ∈ t, x ∈ l) →
        let r := t.foldl (fun best a => if lt (score a) (score best) then a else best) acc
        r = init ∨ r ∈ l) by
    exact h init (Or.inl rfl) l (fun _ hx => hx)
  intro acc hacc t
  induction t generalizing acc with
  | nil => intro _; exact hacc
  | cons a as ih =>
    intro hsub
    dsimp [List.foldl]
    apply ih
    · split_ifs
      · exact Or.inr (hsub a List.mem_cons_self)
      · exact hacc
    · intro x hx; exact hsub x (List.mem_cons_of_mem _ hx)

theorem argminBy_le_init_and_mem {α β : Type} [LinearOrder β] (score : α → β) (init : α)
    (l : List α) :
    score (argminBy score (fun x y => decide (x < y)) init l) ≤ score init ∧
      ∀ a ∈ l, score (argminBy score (fun x y => decide (x < y)) init l) ≤ score a := by
  unfold argminBy
  suffices h : ∀ (acc : α) (t : List α),
      let r := t.foldl (fun best a => if decide (score a < score best) then a else best) acc
      score r ≤ score acc ∧ ∀ a ∈ t, score r ≤ score a by
    exact h init l
  intro acc t
  induction t generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => nomatch h⟩
  | cons a as ih =>
    dsimp [List.foldl]
    split_ifs with hlt
    · have hlt' : score a < score acc := of_decide_eq_true hlt
      have hrec := ih a
      refine ⟨hrec.1.trans hlt'.le, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hrec.1
      · exact hrec.2 x hx'
    · have hge : score acc ≤ score a := not_lt.mp (of_decide_eq_false (by simpa using hlt))
      have hrec := ih acc
      refine ⟨hrec.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hrec.1.trans hge
      · exact hrec.2 x hx'

/-- Polynomial-time certificate for `argminBy` with captured input `x : γ`. -/
theorem computableInPolyTime_argminBy {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {init : γ → α} {score : γ → α → β} {lt : β → β → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn encA)
    (hscore : ComputableInPolyTime (fun p : γ × α => score p.1 p.2) (encPair encIn encA) encB)
    (hlt : ComputableInPolyTime (fun p : β × β => lt p.1 p.2) (encPair encB encB) encBool) :
    ComputableInPolyTime (fun x => argminBy (score x) lt (init x) (list x)) encIn encA := by
  have hstep : ComputableInPolyTime
      (fun p : (γ × α) × α => if lt (score p.1.1 p.2) (score p.1.1 p.1.2) then p.2 else p.1.2)
      (encPair (encPair encIn encA) encA) encA := by
    have hp11 : ComputableInPolyTime (fun p : (γ × α) × α => p.1.1)
        (encPair (encPair encIn encA) encA) encIn :=
      (ComputableInPolyTime.fst encIn encA).comp
        (ComputableInPolyTime.fst (encPair encIn encA) encA)
    have hp12 : ComputableInPolyTime (fun p : (γ × α) × α => p.1.2)
        (encPair (encPair encIn encA) encA) encA :=
      (ComputableInPolyTime.snd encIn encA).comp
        (ComputableInPolyTime.fst (encPair encIn encA) encA)
    have hp2 : ComputableInPolyTime (fun p : (γ × α) × α => p.2)
        (encPair (encPair encIn encA) encA) encA :=
      ComputableInPolyTime.snd (encPair encIn encA) encA
    have hs_a : ComputableInPolyTime (fun p : (γ × α) × α => score p.1.1 p.2)
        (encPair (encPair encIn encA) encA) encB :=
      hscore.comp (hp11.prod hp2)
    have hs_b : ComputableInPolyTime (fun p : (γ × α) × α => score p.1.1 p.1.2)
        (encPair (encPair encIn encA) encA) encB :=
      hscore.comp (hp11.prod hp12)
    have hcond : ComputableInPolyTime
        (fun p : (γ × α) × α => lt (score p.1.1 p.2) (score p.1.1 p.1.2))
        (encPair (encPair encIn encA) encA) encBool :=
      hlt.comp (hs_a.prod hs_b)
    exact ComputableInPolyTime.ite' hcond hp2 hp12
  refine (ComputableInPolyTime.foldlWith_spec
    (par := id) (list := list) (init := init)
    (step := fun x best a => if lt (score x a) (score x best) then a else best)
    ComputableInPolyTime.id' hlist hinit hstep
    (fun x _ state => state = init x ∨ state ∈ list x)
    (fun _ => Or.inl rfl)
    (fun x _ state value hpre hinv => by
      dsimp only [id_eq]
      split_ifs
      · exact Or.inr (hpre.subset (by simp))
      · exact hinv)
    (size := fun x => (encA (init x)).length + (encList encA (list x)).length)
    (hinit.polyBounded_length.add hlist.polyBounded_length)
    (fun x _ state _ hinv => by
      rcases hinv with rfl | hmem
      · exact Nat.le_add_right _ _
      · exact (SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA)
          (list x) state hmem).trans (Nat.le_add_left _ _))).1

/-! ### Exact Rational Square-Root and Euclidean Distance Approximations -/

/-- Exact rational lower approximation to `√q` with relative error `< 1 / M` for all `q > 0 : ℚ`
and `M ≥ 1`, using `Nat.sqrt`. -/
@[expose] def ratSqrtApprox (M : ℕ) (q : ℚ) : ℚ :=
  ((Nat.sqrt (M * M * q.num.toNat * q.den) : ℕ) : ℚ) / ((M * q.den : ℕ) : ℚ)

theorem ratSqrtApprox_nonneg (M : ℕ) (q : ℚ) : 0 ≤ ratSqrtApprox M q := by
  unfold ratSqrtApprox
  positivity

theorem ratSqrtApprox_zero (M : ℕ) : ratSqrtApprox M 0 = 0 := by
  unfold ratSqrtApprox; simp

private theorem rat_cast_eq_toNat_div_den {q : ℚ} (hq : 0 ≤ q) :
    (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have htoNat : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  rw [Rat.cast_def]
  congr 1
  exact_mod_cast htoNat.symm

theorem ratSqrtApprox_le_sqrt {M : ℕ} (hM : 0 < M) {q : ℚ} (hq : 0 ≤ q) :
    ((ratSqrtApprox M q : ℚ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hqd_pos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hden_pos : (0 : ℝ) < (M : ℝ) * (q.den : ℝ) := mul_pos hM_pos hqd_pos
  have hnn : (0 : ℝ) ≤ (ratSqrtApprox M q : ℝ) := by exact_mod_cast ratSqrtApprox_nonneg M q
  rw [Real.le_sqrt hnn (by exact_mod_cast hq)]
  unfold ratSqrtApprox
  push_cast
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden_pos)]
  have hsq : (Nat.sqrt (M * M * q.num.toNat * q.den) : ℝ) ^ 2 ≤
      ((M * M * q.num.toNat * q.den : ℕ) : ℝ) := by
    have := Nat.sqrt_le (M * M * q.num.toNat * q.den)
    have h' : (Nat.sqrt (M * M * q.num.toNat * q.den) ^ 2 : ℕ) ≤ M * M * q.num.toNat * q.den := by
      simpa [sq] using this
    exact_mod_cast h'
  have hrhs : (q : ℝ) * ((M : ℝ) * (q.den : ℝ)) ^ 2 = ((M * M * q.num.toNat * q.den : ℕ) : ℝ) := by
    rw [rat_cast_eq_toNat_div_den hq]
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    push_cast
    field_simp [hd]
  linarith

theorem sqrt_lt_ratSqrtApprox_add {M : ℕ} (hM : 0 < M) {q : ℚ} (hq : 0 ≤ q) :
    Real.sqrt (q : ℝ) < ((ratSqrtApprox M q : ℚ) : ℝ) + 1 / ((M : ℝ) * (q.den : ℝ)) := by
  have hden_pos : (0 : ℝ) < (M : ℝ) * (q.den : ℝ) := by
    have h1 : (0 : ℝ) < M := by exact_mod_cast hM
    have h2 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    positivity
  have hrhs_pos : 0 < ((ratSqrtApprox M q : ℚ) : ℝ) + 1 / ((M : ℝ) * (q.den : ℝ)) := by
    have h1 : (0 : ℝ) ≤ (ratSqrtApprox M q : ℝ) := by exact_mod_cast ratSqrtApprox_nonneg M q
    positivity
  rw [Real.sqrt_lt' hrhs_pos]
  unfold ratSqrtApprox
  push_cast
  have hcomb :
      ((Nat.sqrt (M * M * q.num.toNat * q.den) : ℝ) / ((M : ℝ) * (q.den : ℝ)) +
          1 / ((M : ℝ) * (q.den : ℝ))) ^ 2 =
        ((Nat.sqrt (M * M * q.num.toNat * q.den) + 1 : ℝ) ^ 2) /
          (((M : ℝ) * (q.den : ℝ)) ^ 2) := by
    rw [← add_div, div_pow]
  rw [hcomb, lt_div_iff₀ (sq_pos_of_pos hden_pos)]
  have hlt : ((M * M * q.num.toNat * q.den : ℕ) : ℝ) <
      ((Nat.sqrt (M * M * q.num.toNat * q.den) + 1 : ℕ) : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt (M * M * q.num.toNat * q.den)
    have h' : M * M * q.num.toNat * q.den < (Nat.sqrt (M * M * q.num.toNat * q.den) + 1) ^ 2 := by
      simpa [sq] using this
    exact_mod_cast h'
  have hlhs : (q : ℝ) * ((M : ℝ) * (q.den : ℝ)) ^ 2 = ((M * M * q.num.toNat * q.den : ℕ) : ℝ) := by
    rw [rat_cast_eq_toNat_div_den hq]
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    push_cast
    field_simp [hd]
  push_cast at hlhs hlt
  linarith

/-- For every positive rational `q > 0` and `M ≥ 1`, `ratSqrtApprox M q` has relative error
strictly less than `1 / M` (using the unconditional identity `1 / q.den ≤ √q`). -/
theorem ratSqrtApprox_lower {M : ℕ} (hM : 0 < M) {q : ℚ} (hq : 0 < q) :
    (1 - 1 / (M : ℝ)) * Real.sqrt (q : ℝ) < ((ratSqrtApprox M q : ℚ) : ℝ) := by
  have h1 : Real.sqrt (q : ℝ) < ((ratSqrtApprox M q : ℚ) : ℝ) + 1 / ((M : ℝ) * (q.den : ℝ)) :=
    sqrt_lt_ratSqrtApprox_add hM hq.le
  have hinv_le : 1 / (q.den : ℝ) ≤ Real.sqrt (q : ℝ) := by
    have hd_pos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Real.le_sqrt (by positivity) (by exact_mod_cast hq.le), rat_cast_eq_toNat_div_den hq.le]
    have hnum_ge : (1 : ℝ) ≤ (q.num.toNat : ℝ) := by
      have : 1 ≤ q.num := Rat.num_pos.mpr hq
      have : 1 ≤ q.num.toNat := by omega
      exact_mod_cast this
    have hd_ge : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
    rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
    nlinarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have herr : 1 / ((M : ℝ) * (q.den : ℝ)) ≤ Real.sqrt (q : ℝ) / (M : ℝ) := by
    rw [show (1 : ℝ) / ((M : ℝ) * (q.den : ℝ)) = (1 / (q.den : ℝ)) / (M : ℝ) by ring]
    exact div_le_div_of_nonneg_right hinv_le hM_pos.le
  have hring : (1 - 1 / (M : ℝ)) * Real.sqrt (q : ℝ) =
      Real.sqrt (q : ℝ) - Real.sqrt (q : ℝ) / (M : ℝ) := by ring
  linarith

theorem ratSqrtApprox_pos {M : ℕ} (hM : 2 ≤ M) {q : ℚ} (hq : 0 < q) :
    0 < ((ratSqrtApprox M q : ℚ) : ℝ) := by
  have hlow := ratSqrtApprox_lower (by omega : 0 < M) hq
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hfac : 0 < 1 - 1 / (M : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  nlinarith

theorem computableInPolyTime_ratSqrtApprox :
    ComputableInPolyTime (fun p : ℕ × ℚ => ratSqrtApprox p.1 p.2)
      (encPair encNat encRat) encRat := by
  have hM : ComputableInPolyTime (fun p : ℕ × ℚ => p.1) (encPair encNat encRat) encNat :=
    ComputableInPolyTime.fst encNat encRat
  have hq : ComputableInPolyTime (fun p : ℕ × ℚ => p.2) (encPair encNat encRat) encRat :=
    ComputableInPolyTime.snd encNat encRat
  have hnum : ComputableInPolyTime (fun p : ℕ × ℚ => p.2.num.toNat)
      (encPair encNat encRat) encNat :=
    ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_num.comp hq)
  have hden : ComputableInPolyTime (fun p : ℕ × ℚ => p.2.den)
      (encPair encNat encRat) encNat :=
    ComputableInPolyTime.rat_den.comp hq
  have hMM : ComputableInPolyTime (fun p : ℕ × ℚ => p.1 * p.1)
      (encPair encNat encRat) encNat :=
    ComputableInPolyTime.binary_mul.comp (hM.prod hM)
  have hMMn : ComputableInPolyTime (fun p : ℕ × ℚ => p.1 * p.1 * p.2.num.toNat)
      (encPair encNat encRat) encNat :=
    ComputableInPolyTime.binary_mul.comp (hMM.prod hnum)
  have harg : ComputableInPolyTime (fun p : ℕ × ℚ => p.1 * p.1 * p.2.num.toNat * p.2.den)
      (encPair encNat encRat) encNat :=
    ComputableInPolyTime.binary_mul.comp (hMMn.prod hden)
  have hsqrt : ComputableInPolyTime
      (fun p : ℕ × ℚ => (p.1 * p.1 * p.2.num.toNat * p.2.den).sqrt)
      (encPair encNat encRat) encNat :=
    ComputableInPolyTime.binary_sqrt' harg
  have hMden : ComputableInPolyTime (fun p : ℕ × ℚ => p.1 * p.2.den)
      (encPair encNat encRat) encNat :=
    ComputableInPolyTime.binary_mul.comp (hM.prod hden)
  have htop : ComputableInPolyTime
      (fun p : ℕ × ℚ => ((p.1 * p.1 * p.2.num.toNat * p.2.den).sqrt : ℚ))
      (encPair encNat encRat) encRat :=
    ComputableInPolyTime.rat_natCast.comp hsqrt
  have hbot : ComputableInPolyTime (fun p : ℕ × ℚ => ((p.1 * p.2.den : ℕ) : ℚ))
      (encPair encNat encRat) encRat :=
    ComputableInPolyTime.rat_natCast.comp hMden
  exact computableInPolyTime_congr (ComputableInPolyTime.rat_div' htop hbot) fun _ => rfl

/-- `(1 - 1 / M)`-accurate rational Euclidean distance between two rational points. -/
@[expose] def ratDistApprox (M : ℕ) (p q : RatPoint) : ℚ :=
  ratSqrtApprox M (ratSqDist p q)

theorem ratDistApprox_le_dist {M : ℕ} (hM : 0 < M) (p q : RatPoint) :
    ((ratDistApprox M p q : ℚ) : ℝ) ≤ dist (ratPointToPlane p) (ratPointToPlane q) := by
  rw [dist_ratPointToPlane_eq]
  exact ratSqrtApprox_le_sqrt hM (ratSqDist_nonneg p q)

theorem dist_mul_le_ratDistApprox {M : ℕ} (hM : 0 < M) (p q : RatPoint) :
    (1 - 1 / (M : ℝ)) * dist (ratPointToPlane p) (ratPointToPlane q) ≤
      ((ratDistApprox M p q : ℚ) : ℝ) := by
  rw [dist_ratPointToPlane_eq]
  by_cases h0 : ratSqDist p q = 0
  · rw [ratDistApprox, h0, ratSqrtApprox_zero]; simp
  · have hpos : 0 < ratSqDist p q := lt_of_le_of_ne (ratSqDist_nonneg p q) (Ne.symm h0)
    exact (ratSqrtApprox_lower hM hpos).le

theorem computableInPolyTime_ratSqDist :
    ComputableInPolyTime (fun p : RatPoint × RatPoint => ratSqDist p.1 p.2)
      (encPair encRatPoint encRatPoint) encRat := by
  have hx1 : ComputableInPolyTime (fun p : RatPoint × RatPoint => p.1.1)
      (encPair encRatPoint encRatPoint) encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.fst encRatPoint encRatPoint)
  have hy1 : ComputableInPolyTime (fun p : RatPoint × RatPoint => p.1.2)
      (encPair encRatPoint encRatPoint) encRat :=
    (ComputableInPolyTime.snd encRat encRat).comp (ComputableInPolyTime.fst encRatPoint encRatPoint)
  have hx2 : ComputableInPolyTime (fun p : RatPoint × RatPoint => p.2.1)
      (encPair encRatPoint encRatPoint) encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.snd encRatPoint encRatPoint)
  have hy2 : ComputableInPolyTime (fun p : RatPoint × RatPoint => p.2.2)
      (encPair encRatPoint encRatPoint) encRat :=
    (ComputableInPolyTime.snd encRat encRat).comp (ComputableInPolyTime.snd encRatPoint encRatPoint)
  have hdx := ComputableInPolyTime.rat_sub' hx1 hx2
  have hdy := ComputableInPolyTime.rat_sub' hy1 hy2
  have hdx2 := ComputableInPolyTime.rat_mul' hdx hdx
  have hdy2 := ComputableInPolyTime.rat_mul' hdy hdy
  exact computableInPolyTime_congr (ComputableInPolyTime.rat_add' hdx2 hdy2) fun p => by
    rw [ratSqDist_eq]; ring

theorem computableInPolyTime_ratDistApprox :
    ComputableInPolyTime (fun p : ℕ × (RatPoint × RatPoint) => ratDistApprox p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encRatPoint encRatPoint)) encRat := by
  have hM := ComputableInPolyTime.fst encNat (encPair encRatPoint encRatPoint)
  have hsq := computableInPolyTime_ratSqDist.comp
    (ComputableInPolyTime.snd encNat (encPair encRatPoint encRatPoint))
  exact computableInPolyTime_congr (computableInPolyTime_ratSqrtApprox.comp (hM.prod hsq))
    fun _ => rfl

/-! ### Exact Pythagorean Rational Unit Rays -/

/-- Exact rational unit vector `((1 - t²)/(1 + t²), 2t/(1 + t²))` at angle `2 * arctan t`. -/
@[expose] def pythagFirstQuad (t : ℚ) : RatPoint :=
  ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))

/-- Exact rational unit ray `j ∈ {0, ..., 4m - 1}` covering all 4 quadrants. -/
@[expose] def pythagRay (m j : ℕ) : RatPoint :=
  let q := j / m
  let r := j % m
  let t : ℚ := (r : ℚ) / (m : ℚ)
  let (c, s) := pythagFirstQuad t
  match q % 4 with
  | 0 => (c, s)
  | 1 => (-s, c)
  | 2 => (-c, -s)
  | _ => (s, -c)

/-- Exact real angle `θ_j ∈ [0, 2π)` of `pythagRay m j` for `j < 4 * m`. -/
noncomputable def pythagAngle (m j : ℕ) : ℝ :=
  ((j / m : ℕ) : ℝ) * (Real.pi / 2) + 2 * Real.arctan (((j % m : ℕ) : ℝ) / (m : ℝ))

private theorem arctan_sub_le {a b : ℝ} (hab : a ≤ b) :
    Real.arctan b - Real.arctan a ≤ b - a := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
    (f' := fun x => 1 / (1 + x ^ 2)) (s := Set.univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith))
    convex_univ (Set.mem_univ a) (Set.mem_univ b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact (le_abs_self _).trans h

theorem pythagRay_cos_sin {m j : ℕ} (hj : j < 4 * m) :
    ((pythagRay m j).1 : ℝ) = Real.cos (pythagAngle m j) ∧
      ((pythagRay m j).2 : ℝ) = Real.sin (pythagAngle m j) := by
  set t : ℝ := ((j % m : ℕ) : ℝ) / (m : ℝ)
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hcos2 : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt h1t.le]
    field_simp [h1t.ne']; ring
  have hsin2 : Real.sin (2 * Real.arctan t) = (2 * t) / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hmul : t / Real.sqrt (1 + t ^ 2) * (1 / Real.sqrt (1 + t ^ 2)) =
        t / (1 + t ^ 2) := by
      rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt h1t.le]
    rw [mul_assoc, hmul]; ring
  have hq_lt : j / m < 4 := Nat.div_lt_of_lt_mul (mul_comm 4 m ▸ hj)
  have hq_mod : (j / m) % 4 = j / m := Nat.mod_eq_of_lt hq_lt
  unfold pythagRay pythagAngle pythagFirstQuad
  simp only [hq_mod]
  rcases (show j / m = 0 ∨ j / m = 1 ∨ j / m = 2 ∨ j / m = 3 by omega) with hq | hq | hq | hq <;>
    simp only [hq]
  · simp only [Nat.cast_zero, zero_mul, zero_add]
    push_cast
    exact ⟨hcos2.symm, hsin2.symm⟩
  · simp only [Nat.cast_one, one_mul]
    have harg : Real.pi / 2 + 2 * Real.arctan t = 2 * Real.arctan t + Real.pi / 2 := by ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hcos2, hsin2]
    push_cast; constructor <;> rfl
  · simp only [Nat.cast_ofNat]
    have harg : (2 : ℝ) * (Real.pi / 2) + 2 * Real.arctan t = 2 * Real.arctan t + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi, hcos2, hsin2]
    push_cast; constructor <;> rfl
  · simp only [Nat.cast_ofNat]
    have harg : (3 : ℝ) * (Real.pi / 2) + 2 * Real.arctan t =
        (2 * Real.arctan t + Real.pi / 2) + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, hcos2, hsin2]
    push_cast; constructor <;> [ (dsimp only [t]; ring); rfl ]

theorem pythagAngle_nonneg (m j : ℕ) : 0 ≤ pythagAngle m j := by
  unfold pythagAngle
  have h1 : 0 ≤ ((j / m : ℕ) : ℝ) * (Real.pi / 2) := by positivity
  have h2 : 0 ≤ Real.arctan (((j % m : ℕ) : ℝ) / (m : ℝ)) :=
    Real.arctan_nonneg.mpr (by positivity)
  linarith

theorem pythagAngle_lt_two_pi {m j : ℕ} (hm : 0 < m) (hj : j < 4 * m) :
    pythagAngle m j < 2 * Real.pi := by
  unfold pythagAngle
  have hq : j / m ≤ 3 := Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul (mul_comm 4 m ▸ hj))
  have hr : ((j % m : ℕ) : ℝ) / (m : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hm)]
    exact_mod_cast Nat.mod_lt j hm
  have harc : Real.arctan (((j % m : ℕ) : ℝ) / (m : ℝ)) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hr
  have hq' : ((j / m : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hq
  nlinarith [Real.pi_pos]

theorem pythagAngle_strictMono {m : ℕ} (hm : 0 < m) :
    StrictMono (fun j : Fin (4 * m) => pythagAngle m j.1) := by
  intro j₁ j₂ hlt
  have h12 : j₁.1 < j₂.1 := hlt
  change pythagAngle m j₁.1 < pythagAngle m j₂.1
  unfold pythagAngle
  have hq_le : j₁.1 / m ≤ j₂.1 / m := Nat.div_le_div_right h12.le
  rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
  · rw [hq_eq]
    have hr_lt : j₁.1 % m < j₂.1 % m := by
      have h1 := Nat.div_add_mod j₁.1 m
      have h2 := Nat.div_add_mod j₂.1 m
      rw [hq_eq] at h1
      omega
    have hdiv_lt : ((j₁.1 % m : ℕ) : ℝ) / (m : ℝ) < ((j₂.1 % m : ℕ) : ℝ) / (m : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hr_lt) (by exact_mod_cast hm)
    linarith [Real.arctan_strictMono hdiv_lt]
  · have hr1 : ((j₁.1 % m : ℕ) : ℝ) / (m : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hm)]
      exact_mod_cast Nat.mod_lt j₁.1 hm
    have harc1 : Real.arctan (((j₁.1 % m : ℕ) : ℝ) / (m : ℝ)) < Real.pi / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hr1
    have harc2 : 0 ≤ Real.arctan (((j₂.1 % m : ℕ) : ℝ) / (m : ℝ)) :=
      Real.arctan_nonneg.mpr (by positivity)
    have hq_step : ((j₁.1 / m : ℕ) : ℝ) + 1 ≤ ((j₂.1 / m : ℕ) : ℝ) := by
      exact_mod_cast hq_lt
    nlinarith [Real.pi_pos]

theorem pythagAngle_gap_le {m : ℕ} (hm : 0 < m) (j : Fin (4 * m)) :
    (if j.1 + 1 < 4 * m then pythagAngle m (j.1 + 1) - pythagAngle m j.1
     else 2 * Real.pi - pythagAngle m j.1 + pythagAngle m 0) ≤ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) := by ring
  split_ifs with h
  · unfold pythagAngle
    by_cases hr : j.1 % m + 1 < m
    · have hq_eq : (j.1 + 1) / m = j.1 / m := by
        have hdm := Nat.div_add_mod j.1 m
        have hrew : j.1 + 1 = m * (j.1 / m) + (j.1 % m + 1) := by omega
        rw [hrew, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
      have hr_eq : (j.1 + 1) % m = j.1 % m + 1 := by
        have hdm := Nat.div_add_mod j.1 m
        have hrew : j.1 + 1 = m * (j.1 / m) + (j.1 % m + 1) := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [hq_eq, hr_eq]
      have hle : (((j.1 % m : ℕ) : ℝ) / (m : ℝ)) ≤ (((j.1 % m + 1 : ℕ) : ℝ) / (m : ℝ)) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hm_pos.le
      have hsub := arctan_sub_le hle
      have hdiff : ((j.1 % m + 1 : ℕ) : ℝ) / (m : ℝ) - ((j.1 % m : ℕ) : ℝ) / (m : ℝ) =
          1 / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith
    · have hr_last : j.1 % m = m - 1 := by have := Nat.mod_lt j.1 hm; omega
      have hrew : j.1 + 1 = m * (j.1 / m + 1) := by
        have hdm := Nat.div_add_mod j.1 m
        rw [mul_add, mul_one]; omega
      have hq_eq : (j.1 + 1) / m = j.1 / m + 1 := by
        rw [hrew, Nat.mul_div_right _ hm]
      have hr_eq : (j.1 + 1) % m = 0 := by
        rw [hrew, Nat.mul_mod_right]
      rw [hq_eq, hr_eq, hr_last]
      simp only [Nat.cast_zero, zero_div, Real.arctan_zero, mul_zero, add_zero, Nat.cast_add,
        Nat.cast_one]
      have hle : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
        rw [div_le_one hm_pos]; exact_mod_cast Nat.sub_le m 1
      have hsub := arctan_sub_le hle
      rw [Real.arctan_one] at hsub
      have hdiff : 1 - ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        field_simp [hm_pos.ne']; ring
      linarith
  · have hj_last : j.1 = 4 * m - 1 := by have := j.2; omega
    have hq : j.1 / m = 3 := by
      have : j.1 = m * 3 + (m - 1) := by omega
      rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    have hr : j.1 % m = m - 1 := by
      have : j.1 = m * 3 + (m - 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    unfold pythagAngle
    rw [hq, hr]
    simp only [Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_mul, zero_div, Real.arctan_zero,
      mul_zero, add_zero, Nat.cast_ofNat]
    have hle : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
      rw [div_le_one hm_pos]; exact_mod_cast Nat.sub_le m 1
    have hsub := arctan_sub_le hle
    rw [Real.arctan_one] at hsub
    have hdiff : 1 - ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      field_simp [hm_pos.ne']; ring
    linarith

/-! ### Rational Polar Grid Instantiating `PolarGrid` Verbatim -/

/-- Constant grid parameters (depending only on `(ε, C)`, independent of input size `n`) for a
computable Pythagorean rational polar grid. -/
structure RatPolarParams where
  /-- Number of concentric rational radial rings (`N1 > 0`). -/
  N1 : ℕ
  /-- Quarter-circle angular subdivision parameter (`N2 = 4 * m`, `m ≥ 1`). -/
  m : ℕ
  /-- Denominator of the rational radial step `1 / stepDen` (`stepDen > 0`). -/
  stepDen : ℕ
  /-- Precision parameter for rational square-root approximation (`sqrtPrec ≥ 2`). -/
  sqrtPrec : ℕ
  hN1 : 0 < N1
  hm : 1 ≤ m
  hstepDen : 0 < stepDen
  hsqrtPrec : 2 ≤ sqrtPrec

namespace RatPolarParams

/-- Total number of angular rays `N₂ = 4 * m`. -/
@[expose] def N2 (P : RatPolarParams) : ℕ := 4 * P.m

/-- Radial step `1 / stepDen` as a positive rational. -/
@[expose] def qStep (P : RatPolarParams) : ℚ := 1 / (P.stepDen : ℚ)

/-- Exact rational radius `r_i = (1 + i / stepDen) * dminHat`. -/
@[expose] def ratRad (P : RatPolarParams) (dminHat : ℚ) (i : ℕ) : ℚ :=
  (1 + (i : ℚ) * P.qStep) * dminHat

/-- Exact rational center `depot + r_i * u_j ∈ ℚ²`. -/
@[expose] def ratCenter (P : RatPolarParams) (depot : RatPoint) (dminHat : ℚ)
    (i j : ℕ) : RatPoint :=
  let r := P.ratRad dminHat i
  let u := pythagRay P.m j
  (depot.1 + r * u.1, depot.2 + r * u.2)

/-- List of all `(i, j)` center indices (constant length `N₁ * 4m`). -/
@[expose] def allIdxs (P : RatPolarParams) : List (ℕ × ℕ) :=
  (List.range P.N1).flatMap fun i => (List.range P.N2).map fun j => (i, j)

theorem allIdxs_eq (P : RatPolarParams) :
    P.allIdxs = (List.range P.N1).flatMap fun i => (List.range P.N2).map fun j => (i, j) := rfl

theorem mem_allIdxs_iff (P : RatPolarParams) (idx : ℕ × ℕ) :
    idx ∈ P.allIdxs ↔ idx.1 < P.N1 ∧ idx.2 < P.N2 := by
  unfold allIdxs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    cases h
    exact ⟨hi, hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨idx.1, h1, idx.2, h2, rfl⟩

/-- Exact real `PolarGrid` whose grid points coincide verbatim with `ratCenter`. -/
@[expose] noncomputable def toPolarGrid (P : RatPolarParams) (depot : RatPoint) (dminHat : ℚ)
    (hd : 0 < (dminHat : ℝ)) : PolarGrid where
  depot := ratPointToPlane depot
  N1 := P.N1
  N2 := P.N2
  hN1 := P.hN1
  hN2 := by unfold N2; have := P.hm; omega
  rad := fun i => (P.ratRad dminHat i.1 : ℝ)
  ang := fun j => pythagAngle P.m j.1
  rad_pos := fun i => by
    unfold ratRad qStep
    push_cast
    have hstep : (0 : ℝ) < P.stepDen := by exact_mod_cast P.hstepDen
    positivity
  rad_strictMono := fun i₁ i₂ hlt => by
    unfold ratRad qStep
    push_cast
    have hstep : (0 : ℝ) < P.stepDen := by exact_mod_cast P.hstepDen
    have hlt' : (i₁.1 : ℝ) < (i₂.1 : ℝ) := by exact_mod_cast hlt
    have h1 : (i₁.1 : ℝ) * (1 / (P.stepDen : ℝ)) < (i₂.1 : ℝ) * (1 / (P.stepDen : ℝ)) :=
      mul_lt_mul_of_pos_right hlt' (by positivity)
    nlinarith
  ang_nonneg := fun j => pythagAngle_nonneg P.m j.1
  ang_lt_two_pi := fun j => pythagAngle_lt_two_pi (by have := P.hm; omega) j.2
  ang_strictMono := pythagAngle_strictMono (by have := P.hm; omega)
  ang_gap_lt_pi := fun j => by
    have hm1 : (1 : ℝ) ≤ P.m := by exact_mod_cast P.hm
    have hgap := pythagAngle_gap_le (by have := P.hm; omega : 0 < P.m) j
    have h2m : 2 / (P.m : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hgap' : (if h : j.1 + 1 < P.N2 then pythagAngle P.m (j.1 + 1) - pythagAngle P.m j.1
        else 2 * Real.pi - pythagAngle P.m j.1 + pythagAngle P.m 0) ≤ 2 / (P.m : ℝ) := hgap
    linarith [Real.pi_gt_three]

theorem ratPointToPlane_ratCenter (P : RatPolarParams) (depot : RatPoint) (dminHat : ℚ)
    (hd : 0 < (dminHat : ℝ)) (idx : Fin P.N1 × Fin P.N2) :
    ratPointToPlane (P.ratCenter depot dminHat idx.1.1 idx.2.1) =
      (P.toPolarGrid depot dminHat hd).pt idx := by
  have hpt := PolarGrid.pt_eq (P.toPolarGrid depot dminHat hd) idx
  rw [hpt]
  have hcs := pythagRay_cos_sin idx.2.2
  ext k
  fin_cases k
  · dsimp [toPolarGrid]
    change (ratPointToPlane (P.ratCenter depot dminHat idx.1.1 idx.2.1)) 0 =
      polarPoint (ratPointToPlane depot) (P.ratRad dminHat idx.1.1 : ℝ)
        (pythagAngle P.m idx.2.1) 0
    rw [polarPoint_zero, ratPointToPlane_eq_mkPlane, mkPlane_zero,
      ratPointToPlane_eq_mkPlane, mkPlane_zero]
    unfold ratCenter; push_cast; rw [hcs.1]
  · dsimp [toPolarGrid]
    change (ratPointToPlane (P.ratCenter depot dminHat idx.1.1 idx.2.1)) 1 =
      polarPoint (ratPointToPlane depot) (P.ratRad dminHat idx.1.1 : ℝ)
        (pythagAngle P.m idx.2.1) 1
    rw [polarPoint_one, ratPointToPlane_eq_mkPlane, mkPlane_one,
      ratPointToPlane_eq_mkPlane, mkPlane_one]
    unfold ratCenter; push_cast; rw [hcs.2]

/-- Computable exact Voronoi center index `(i, j)` minimizing rational squared distance. -/
@[expose] def closestRatCenter (P : RatPolarParams) (depot : RatPoint) (dminHat : ℚ)
    (p : RatPoint) : ℕ × ℕ :=
  argminBy (fun idx => ratSqDist p (P.ratCenter depot dminHat idx.1 idx.2))
    (fun a b => decide (a < b)) (0, 0) P.allIdxs

theorem closestRatCenter_lt (P : RatPolarParams) (depot : RatPoint) (dminHat : ℚ)
    (p : RatPoint) :
    (P.closestRatCenter depot dminHat p).1 < P.N1 ∧
      (P.closestRatCenter depot dminHat p).2 < P.N2 := by
  unfold closestRatCenter
  rcases argminBy_mem _ _ (0, 0) P.allIdxs with h0 | hmem
  · rw [h0]; exact ⟨P.hN1, by unfold N2; have := P.hm; omega⟩
  · exact (P.mem_allIdxs_iff _).mp hmem

/-- `closestRatCenter` finds an exact Euclidean Voronoi closest center of `toPolarGrid`. -/
theorem closestRatCenter_min_dist (P : RatPolarParams) (depot : RatPoint) (dminHat : ℚ)
    (hd : 0 < (dminHat : ℝ)) (p : RatPoint) :
    let idx := P.closestRatCenter depot dminHat p
    let hlt := P.closestRatCenter_lt depot dminHat p
    ∀ idx' : Fin P.N1 × Fin P.N2,
      dist (ratPointToPlane p)
          ((P.toPolarGrid depot dminHat hd).pt (⟨idx.1, hlt.1⟩, ⟨idx.2, hlt.2⟩)) ≤
        dist (ratPointToPlane p) ((P.toPolarGrid depot dminHat hd).pt idx') := by
  intro idx hlt idx'
  have hmin := (argminBy_le_init_and_mem
    (fun z : ℕ × ℕ => ratSqDist p (P.ratCenter depot dminHat z.1 z.2)) (0, 0) P.allIdxs).2
    (idx'.1.1, idx'.2.1) ((P.mem_allIdxs_iff _).mpr ⟨idx'.1.2, idx'.2.2⟩)
  change ratSqDist p (P.ratCenter depot dminHat idx.1 idx.2) ≤
    ratSqDist p (P.ratCenter depot dminHat idx'.1.1 idx'.2.1) at hmin
  have h1 : ratPointToPlane (P.ratCenter depot dminHat idx.1 idx.2) =
      (P.toPolarGrid depot dminHat hd).pt (⟨idx.1, hlt.1⟩, ⟨idx.2, hlt.2⟩) :=
    P.ratPointToPlane_ratCenter depot dminHat hd (⟨idx.1, hlt.1⟩, ⟨idx.2, hlt.2⟩)
  have h2 : ratPointToPlane (P.ratCenter depot dminHat idx'.1.1 idx'.2.1) =
      (P.toPolarGrid depot dminHat hd).pt idx' :=
    P.ratPointToPlane_ratCenter depot dminHat hd idx'
  rw [← h1, ← h2, dist_ratPointToPlane_eq, dist_ratPointToPlane_eq]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hmin)

theorem computableInPolyTime_closestRatCenter (P : RatPolarParams) :
    ComputableInPolyTime
      (fun x : (RatPoint × ℚ) × RatPoint => P.closestRatCenter x.1.1 x.1.2 x.2)
      (encPair (encPair encRatPoint encRat) encRatPoint) (encPair encNat encNat) := by
  let encIn := encPair (encPair encRatPoint encRat) encRatPoint
  have hscore : ComputableInPolyTime
      (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) =>
        ratSqDist q.1.2 (P.ratCenter q.1.1.1 q.1.1.2 q.2.1 q.2.2))
      (encPair encIn (encPair encNat encNat)) encRat := by
    let encQ := encPair encIn (encPair encNat encNat)
    have hq1 := ComputableInPolyTime.fst encIn (encPair encNat encNat)
    have hq2 := ComputableInPolyTime.snd encIn (encPair encNat encNat)
    have hdep : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) => q.1.1.1)
        encQ encRatPoint :=
      (ComputableInPolyTime.fst encRatPoint encRat).comp
        ((ComputableInPolyTime.fst (encPair encRatPoint encRat) encRatPoint).comp hq1)
    have hdmin : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) => q.1.1.2)
        encQ encRat :=
      (ComputableInPolyTime.snd encRatPoint encRat).comp
        ((ComputableInPolyTime.fst (encPair encRatPoint encRat) encRatPoint).comp hq1)
    have hp : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) => q.1.2)
        encQ encRatPoint :=
      (ComputableInPolyTime.snd (encPair encRatPoint encRat) encRatPoint).comp hq1
    have hi : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) => q.2.1)
        encQ encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp hq2
    have hj : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) => q.2.2)
        encQ encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp hq2
    have hpyth : ComputableInPolyTime (fun j : ℕ => pythagRay P.m j) encNat encRatPoint := by
      have hid := ComputableInPolyTime.id' (encIn := encNat)
      have hm := ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) P.m
      have h4 := ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) (4 : ℕ)
      have hq4 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_div' hid hm) h4
      have hr := ComputableInPolyTime.binary_mod' hid hm
      have ht := ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_natCast.comp hr)
        (ComputableInPolyTime.const (encIn := encNat) (encOut := encRat) (P.m : ℚ))
      have ht2 := ComputableInPolyTime.rat_mul' ht ht
      have h1 := ComputableInPolyTime.const (encIn := encNat) (encOut := encRat) (1 : ℚ)
      have h2 := ComputableInPolyTime.const (encIn := encNat) (encOut := encRat) (2 : ℚ)
      have hden := ComputableInPolyTime.rat_add' h1 ht2
      have hc := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_sub' h1 ht2) hden
      have hs := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' h2 ht) hden
      have hnc := ComputableInPolyTime.rat_neg' hc
      have hns := ComputableInPolyTime.rat_neg' hs
      have h0 : ComputableInPolyTime (fun j : ℕ => decide ((j / P.m) % 4 = 0)) encNat encBool :=
        ComputableInPolyTime.decide_eq' hq4
          (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 0)
      have h1c : ComputableInPolyTime (fun j : ℕ => decide ((j / P.m) % 4 = 1)) encNat encBool :=
        ComputableInPolyTime.decide_eq' hq4
          (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1)
      have h2c : ComputableInPolyTime (fun j : ℕ => decide ((j / P.m) % 4 = 2)) encNat encBool :=
        ComputableInPolyTime.decide_eq' hq4
          (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 2)
      have hbr := ComputableInPolyTime.ite' h0 (hc.prod hs)
        (ComputableInPolyTime.ite' h1c (hns.prod hc)
          (ComputableInPolyTime.ite' h2c (hnc.prod hns) (hs.prod hnc)))
      refine computableInPolyTime_congr hbr fun j => ?_
      unfold pythagRay pythagFirstQuad
      have hsq : (((j % P.m : ℕ) : ℚ) / (P.m : ℚ)) ^ 2 =
          (((j % P.m : ℕ) : ℚ) / (P.m : ℚ)) * (((j % P.m : ℕ) : ℚ) / (P.m : ℚ)) := sq _
      have hlt : (j / P.m) % 4 < 4 := Nat.mod_lt _ (by decide)
      rcases (show (j / P.m) % 4 = 0 ∨ (j / P.m) % 4 = 1 ∨ (j / P.m) % 4 = 2 ∨
          (j / P.m) % 4 = 3 by omega) with hq | hq | hq | hq <;>
        simp [hq, hsq]
    have hu : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) =>
        pythagRay P.m q.2.2) encQ encRatPoint := hpyth.comp hj
    have hrad : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) =>
        P.ratRad q.1.1.2 q.2.1) encQ encRat := by
      have hiq := ComputableInPolyTime.rat_natCast.comp hi
      have hstep := ComputableInPolyTime.const (encIn := encQ) (encOut := encRat) P.qStep
      have hmul := ComputableInPolyTime.rat_mul' hiq hstep
      have hadd := ComputableInPolyTime.rat_add'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encRat) (1 : ℚ)) hmul
      exact computableInPolyTime_congr (ComputableInPolyTime.rat_mul' hadd hdmin) fun _ => rfl
    have hcx := ComputableInPolyTime.rat_add'
      ((ComputableInPolyTime.fst encRat encRat).comp hdep)
      (ComputableInPolyTime.rat_mul' hrad ((ComputableInPolyTime.fst encRat encRat).comp hu))
    have hcy := ComputableInPolyTime.rat_add'
      ((ComputableInPolyTime.snd encRat encRat).comp hdep)
      (ComputableInPolyTime.rat_mul' hrad ((ComputableInPolyTime.snd encRat encRat).comp hu))
    have hc : ComputableInPolyTime (fun q : ((RatPoint × ℚ) × RatPoint) × (ℕ × ℕ) =>
        P.ratCenter q.1.1.1 q.1.1.2 q.2.1 q.2.2) encQ encRatPoint :=
      computableInPolyTime_congr (hcx.prod hcy) fun _ => rfl
    exact computableInPolyTime_congr (computableInPolyTime_ratSqDist.comp (hp.prod hc))
      fun _ => rfl
  exact computableInPolyTime_congr
    (computableInPolyTime_argminBy (lt := fun a b : ℚ => decide (a < b))
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encList (encPair encNat encNat))
        P.allIdxs)
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encPair encNat encNat) (0, 0))
      hscore
      ComputableInPolyTime.rat_lt)
    fun _ => rfl

/-- Construct fine `RatPolarParams` for any `0 < ε ≤ 1/2` and `1 ≤ C` so that `toPolarGrid`
satisfies all hypotheses of `PolarGrid.exists_close_pt` and `PolarGrid.trapPerim_le`. -/
noncomputable def ofEpsC (ε C : ℝ) : RatPolarParams where
  N1 := ⌈12 * C / ε ^ 2⌉₊ + 2
  m := ⌈8 * C / ε ^ 2⌉₊ + 1
  stepDen := ⌈4 / ε ^ 2⌉₊ + 1
  sqrtPrec := 2
  hN1 := by omega
  hm := by omega
  hstepDen := by omega
  hsqrtPrec := le_rfl

theorem ofEpsC_N1 (ε C : ℝ) : (ofEpsC ε C).N1 = ⌈12 * C / ε ^ 2⌉₊ + 2 := by
  unfold ofEpsC; rfl

theorem ofEpsC_m (ε C : ℝ) : (ofEpsC ε C).m = ⌈8 * C / ε ^ 2⌉₊ + 1 := by
  unfold ofEpsC; rfl

theorem ofEpsC_N2 (ε C : ℝ) : (ofEpsC ε C).N2 = 4 * (⌈8 * C / ε ^ 2⌉₊ + 1) := by
  unfold N2 ofEpsC; rfl

/-- Fine-grid guarantees for `RatPolarParams.ofEpsC ε C` (with `N1`, `m`, `stepDen` chosen so every
radial step is `≤ (ε²/4) * Dmin`, every angular step is `≤ ε²/(4C)`, `rad 0 ≤ Dmin`, and
`rad (N1 - 1) ≥ Dmax`). -/
theorem ofEpsC_grid_props {ε C Dmin Dmax : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (hDmin : 0 < Dmin) (hDmax : Dmax ≤ C * Dmin)
    (depot : RatPoint) {dminSq : ℚ} (hdminSq : (dminSq : ℝ) = Dmin ^ 2) :
    let P := RatPolarParams.ofEpsC ε C
    let dminHat := ratSqrtApprox P.sqrtPrec dminSq
    ∃ hd : 0 < (dminHat : ℝ),
      (P.toPolarGrid depot dminHat hd).rad ⟨0, P.hN1⟩ ≤ Dmin ∧
      Dmax ≤ (P.toPolarGrid depot dminHat hd).rad
        ⟨P.N1 - 1, by dsimp [toPolarGrid]; have := P.hN1; omega⟩ ∧
      (∀ (i : Fin P.N1) (hi : i.1 + 1 < P.N1),
        (P.toPolarGrid depot dminHat hd).rad ⟨i.1 + 1, hi⟩ -
          (P.toPolarGrid depot dminHat hd).rad i ≤ ε ^ 2 / 4 * Dmin) ∧
      (∀ j : Fin P.N2, (P.toPolarGrid depot dminHat hd).angPlus j ≤ ε ^ 2 / (4 * C)) := by
  intro P dminHat
  have hq_pos : 0 < dminSq := by
    have : (0 : ℝ) < (dminSq : ℝ) := by rw [hdminSq]; positivity
    exact_mod_cast this
  have hd : 0 < (dminHat : ℝ) := ratSqrtApprox_pos P.hsqrtPrec hq_pos
  have hsqrt : Real.sqrt (dminSq : ℝ) = Dmin := by rw [hdminSq, Real.sqrt_sq hDmin.le]
  have hd_le : (dminHat : ℝ) ≤ Dmin := by
    rw [← hsqrt]; exact ratSqrtApprox_le_sqrt (by have := P.hsqrtPrec; omega) hq_pos.le
  have hd_ge : Dmin / 2 ≤ (dminHat : ℝ) := by
    have hlow := ratSqrtApprox_lower (by have := P.hsqrtPrec; omega : 0 < P.sqrtPrec) hq_pos
    rw [hsqrt] at hlow
    have hP2 : (P.sqrtPrec : ℝ) = 2 := by dsimp [P, ofEpsC]
    rw [hP2] at hlow
    linarith
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · -- `rad 0 = dminHat ≤ Dmin`
    change (P.ratRad dminHat 0 : ℝ) ≤ Dmin
    unfold ratRad; simp [hd_le]
  · -- `Dmax ≤ rad (N1 - 1)`
    change Dmax ≤ (P.ratRad dminHat (P.N1 - 1) : ℝ)
    unfold ratRad qStep
    push_cast
    have hN1_eq : (P.N1 - 1 : ℕ) = ⌈12 * C / ε ^ 2⌉₊ + 1 := by dsimp [P, ofEpsC]
    rw [hN1_eq]
    have hden_eq : (P.stepDen : ℝ) = (⌈4 / ε ^ 2⌉₊ : ℝ) + 1 := by
      dsimp [P, ofEpsC]; push_cast; rfl
    rw [hden_eq]
    have hstep_le : (⌈4 / ε ^ 2⌉₊ : ℝ) + 1 ≤ 4 / ε ^ 2 + 2 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / ε ^ 2 by positivity)
      linarith
    have hstep_pos : (0 : ℝ) < (⌈4 / ε ^ 2⌉₊ : ℝ) + 1 := by positivity
    have hstep_le2 : (⌈4 / ε ^ 2⌉₊ : ℝ) + 1 ≤ 6 / ε ^ 2 := by
      have h2 : 2 ≤ 2 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
      have h6 : 4 / ε ^ 2 + 2 / ε ^ 2 = 6 / ε ^ 2 := by ring
      linarith
    have hnum_ge : 12 * C / ε ^ 2 ≤ ((⌈12 * C / ε ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (12 * C / ε ^ 2); push_cast; linarith
    have hfrac_ge : 2 * C ≤
        ((⌈12 * C / ε ^ 2⌉₊ + 1 : ℕ) : ℝ) * (1 / ((⌈4 / ε ^ 2⌉₊ : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ hstep_pos]
      have hmul : 2 * C * (6 / ε ^ 2) = 12 * C / ε ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hstep_le2 (by positivity : (0 : ℝ) ≤ 2 * C)]
    nlinarith
  · -- `rad (i + 1) - rad i = (1 / stepDen) * dminHat ≤ (ε²/4) * Dmin`
    intro i hi
    change (P.ratRad dminHat (i.1 + 1) : ℝ) - (P.ratRad dminHat i.1 : ℝ) ≤ ε ^ 2 / 4 * Dmin
    unfold ratRad qStep
    push_cast
    have hdiff :
        (1 + ((i.1 : ℝ) + 1) * (1 / (P.stepDen : ℝ))) * (dminHat : ℝ) -
          (1 + (i.1 : ℝ) * (1 / (P.stepDen : ℝ))) * (dminHat : ℝ) =
        (dminHat : ℝ) / (P.stepDen : ℝ) := by ring
    rw [hdiff]
    have hden_ge : 4 / ε ^ 2 ≤ (P.stepDen : ℝ) := by
      dsimp [P, ofEpsC]; push_cast; linarith [Nat.le_ceil (4 / ε ^ 2)]
    have hden_pos : (0 : ℝ) < P.stepDen := by exact_mod_cast P.hstepDen
    rw [div_le_iff₀ hden_pos]
    have hmul : ε ^ 2 / 4 * Dmin * (4 / ε ^ 2) = Dmin := by field_simp [hε0.ne']
    nlinarith [mul_le_mul_of_nonneg_left hden_ge (by positivity : (0 : ℝ) ≤ ε ^ 2 / 4 * Dmin)]
  · -- `angPlus j ≤ 2 / m ≤ ε² / (4C)`
    intro j
    rw [(P.toPolarGrid depot dminHat hd).angPlus_eq j]
    have hgap := pythagAngle_gap_le (by have := P.hm; omega : 0 < P.m) j
    have hm_ge : 8 * C / ε ^ 2 ≤ (P.m : ℝ) := by
      dsimp [P, ofEpsC]; push_cast; linarith [Nat.le_ceil (8 * C / ε ^ 2)]
    have hm_pos : (0 : ℝ) < P.m := by exact_mod_cast (by have := P.hm; omega : 0 < P.m)
    have h2m : 2 / (P.m : ℝ) ≤ ε ^ 2 / (4 * C) := by
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      have hmul : ε ^ 2 * (8 * C / ε ^ 2) = 8 * C := by field_simp [hε0.ne']
      nlinarith [mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ ε ^ 2)]
    exact hgap.trans h2m

end RatPolarParams

/-! ### Minimum Squared Depot Distance on `RatCVRPInput` -/

/-- Minimum squared Euclidean distance from any terminal of `x` to the depot (`0` if empty). -/
@[expose] def minRatSqDist (x : RatCVRPInput) : ℚ :=
  match x.2 with
  | [] => 0
  | t0 :: ts =>
    let best := argminBy (fun t : RatPoint × ℚ => ratSqDist x.1 t.1) (fun a b => decide (a < b))
      t0 ts
    ratSqDist x.1 best.1

theorem minRatSqDist_eq_minDist_sq (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length) :
    (minRatSqDist x : ℝ) = ((x.toInstance hx).minDist hpos) ^ 2 := by
  cases hlist : x.2 with
  | nil => simp [hlist] at hpos
  | cons t0 ts =>
    unfold minRatSqDist
    rw [hlist]
    dsimp only
    set best := argminBy (fun t : RatPoint × ℚ => ratSqDist x.1 t.1) (fun a b => decide (a < b))
      t0 ts
    have hmem : best ∈ x.2 := by
      rw [hlist]
      rcases argminBy_mem (fun t : RatPoint × ℚ => ratSqDist x.1 t.1)
          (fun a b => decide (a < b)) t0 ts with h0 | hm
      · dsimp only [best]; rw [h0]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    have hmin_all : ∀ t ∈ x.2, ratSqDist x.1 best.1 ≤ ratSqDist x.1 t.1 := by
      intro t ht
      rw [hlist] at ht
      rcases List.mem_cons.mp ht with ht0 | ht'
      · rw [ht0]
        exact (argminBy_le_init_and_mem (fun u : RatPoint × ℚ => ratSqDist x.1 u.1) t0 ts).1
      · exact (argminBy_le_init_and_mem (fun u : RatPoint × ℚ => ratSqDist x.1 u.1) t0 ts).2 t ht'
    obtain ⟨v0, hv0_eq⟩ := (x.toInstance hx).exists_depotDist_eq_minDist hpos
    have hmem_v0 : x.2.get v0 ∈ x.2 := List.get_mem x.2 v0
    have hle1 : (ratSqDist x.1 best.1 : ℝ) ≤ ((x.toInstance hx).minDist hpos) ^ 2 := by
      rw [← hv0_eq, CVRPInstance.depotDist_eq]
      change (ratSqDist x.1 best.1 : ℝ) ≤
        dist (ratPointToPlane (x.2.get v0).1) (ratPointToPlane x.1) ^ 2
      rw [dist_comm, dist_ratPointToPlane_sq]
      exact_mod_cast hmin_all _ hmem_v0
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hle2 : ((x.toInstance hx).minDist hpos) ^ 2 ≤ (ratSqDist x.1 best.1 : ℝ) := by
      have h1 := (x.toInstance hx).minDist_le hpos ⟨i, hi⟩
      have hsq := pow_le_pow_left₀ ((x.toInstance hx).minDist_nonneg hpos) h1 2
      rw [CVRPInstance.depotDist_eq] at hsq
      change ((x.toInstance hx).minDist hpos) ^ 2 ≤
        dist (ratPointToPlane (x.2.get ⟨i, hi⟩).1) (ratPointToPlane x.1) ^ 2 at hsq
      have hbest_eq : x.2.get ⟨i, hi⟩ = best := hget
      rw [hbest_eq, dist_comm, dist_ratPointToPlane_sq] at hsq
      exact hsq
    exact le_antisymm hle1 hle2

theorem computableInPolyTime_minRatSqDist :
    ComputableInPolyTime minRatSqDist encCVRPInput encRat := by
  have hdep : ComputableInPolyTime (fun x : RatCVRPInput => x.1) encCVRPInput encRatPoint :=
    ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms : ComputableInPolyTime (fun x : RatCVRPInput => x.2)
      encCVRPInput (encList encTerminal) :=
    ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hhead : ComputableInPolyTime (fun x : RatCVRPInput => x.2.headD ((0, 0), 0))
      encCVRPInput encTerminal :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.headD (encA := encTerminal) (encL := encList encTerminal)
        ((0, 0), 0)).comp hterms) fun _ => rfl
  have htail : ComputableInPolyTime (fun x : RatCVRPInput => x.2.tail)
      encCVRPInput (encList encTerminal) :=
    computableInPolyTime_congr ((ComputableInPolyTime.listTail encTerminal).comp hterms)
      fun _ => rfl
  have hscore : ComputableInPolyTime (fun p : RatCVRPInput × (RatPoint × ℚ) =>
      ratSqDist p.1.1 p.2.1) (encPair encCVRPInput encTerminal) encRat :=
    computableInPolyTime_congr
      (computableInPolyTime_ratSqDist.comp
        ((hdep.comp (ComputableInPolyTime.fst encCVRPInput encTerminal)).prod
          ((ComputableInPolyTime.fst encRatPoint encRat).comp
            (ComputableInPolyTime.snd encCVRPInput encTerminal))))
      fun _ => rfl
  have hbest : ComputableInPolyTime
      (fun x : RatCVRPInput =>
        argminBy (fun t : RatPoint × ℚ => ratSqDist x.1 t.1) (fun a b => decide (a < b))
          (x.2.headD ((0, 0), 0)) x.2.tail)
      encCVRPInput encTerminal :=
    computableInPolyTime_argminBy (encIn := encCVRPInput) (encA := encTerminal) (encB := encRat)
      (lt := fun a b : ℚ => decide (a < b)) htail hhead hscore ComputableInPolyTime.rat_lt
  have hdist : ComputableInPolyTime
      (fun x : RatCVRPInput => ratSqDist x.1
        (argminBy (fun t : RatPoint × ℚ => ratSqDist x.1 t.1) (fun a b => decide (a < b))
          (x.2.headD ((0, 0), 0)) x.2.tail).1)
      encCVRPInput encRat :=
    computableInPolyTime_congr
      (computableInPolyTime_ratSqDist.comp
        (hdep.prod ((ComputableInPolyTime.fst encRatPoint encRat).comp hbest)))
      fun _ => rfl
  have hempty : ComputableInPolyTime (fun x : RatCVRPInput => x.2.isEmpty) encCVRPInput encBool :=
    computableInPolyTime_congr ((ComputableInPolyTime.listIsEmpty' encTerminal).comp hterms)
      fun _ => rfl
  refine computableInPolyTime_congr
    (ComputableInPolyTime.ite' hempty
      (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encRat) (0 : ℚ)) hdist) ?_
  intro x
  cases h : x.2 with
  | nil => simp only [minRatSqDist, h, List.isEmpty_nil, ↓reduceIte]
  | cons t0 ts =>
    simp only [minRatSqDist, h, List.isEmpty_cons, List.headD_cons, List.tail_cons,
      Bool.false_eq_true, ↓reduceIte]

end Papers.arxiv_2209_05520
