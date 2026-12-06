module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import Mathlib.Computability.PartrecCode
public import TauCeti.Computability.Approximation.Jump
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.SingleOracle.Limit
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Uniform `{0, 1}`-Valued Stage Approximations for $\Delta^0_3$ Sets

This module constructs the uniform `{0, 1}`-valued double-limit stage approximation family for
$\Delta^0_3$ subsets of `ℕ` established in Section 2 of Yuke Liao's paper (`arXiv:2206.06859v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `delta03Approx` evaluates the `i`-th single-oracle program against a primitive-recursive
  diagonal-halting approximation to the first Turing jump $\emptyset'$ at stage `s`, clamping
  successful output `1` to `1` and returning `0` otherwise.
- Every $\Delta^0_3$ set `A : Set ℕ` is represented by some index `i : ℕ` via iterated pointwise
  limits in `s` and `k` (`prop_limit1`), and conversely every represented set belongs to
  $\Delta^0_3$ (`RepresentsDelta03.isDelta_three`) and stabilizes uniformly on finite subsets
  (`RepresentsDelta03.eventually_finset`).

## Main declarations

- `Papers.arxiv_2206_06859.delta03Approx`,
  `Papers.arxiv_2206_06859.primrec_delta03Approx`,
  `Papers.arxiv_2206_06859.computable_delta03Approx`,
  `Papers.arxiv_2206_06859.delta03Approx_eq_zero_or_one`,
  `Papers.arxiv_2206_06859.delta03Approx_le_one`: uniform primitive-recursive `{0, 1}`-valued
  stage approximations over $\emptyset'[s]$.
- `Papers.arxiv_2206_06859.RepresentsDelta03`,
  `Papers.arxiv_2206_06859.prop_limit1`,
  `Papers.arxiv_2206_06859.RepresentsDelta03.isDelta_three`,
  `Papers.arxiv_2206_06859.RepresentsDelta03.eventually_finset`: iterated-limit representation of
  $\Delta^0_3$ sets, its exact converse, and uniform finite-set stabilization.

## Source correspondence

- `\label{prop:limit1}` (`mypaper_test.tex:277–290`, `arXiv:2206.06859v1`): `delta03Approx`,
  `RepresentsDelta03`, `prop_limit1`, `RepresentsDelta03.isDelta_three`,
  `RepresentsDelta03.eventually_finset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

open Encodable Filter

/-- Primitive-recursive stage-`s` diagonal-halting guess for the first jump $\emptyset'$: returns
`1` when the `e`-th single-oracle program halts on `e` within fuel `s` against constant-zero oracle
answers, and `0` otherwise. -/
private def emptyJumpGuess (s e : ℕ) : ℕ :=
  match TauCeti.Oracle.Single.Code.evaln (fun _ ↦ some 0) s
      (Denumerable.ofNat TauCeti.Oracle.Single.Code e) e with
  | some _ => 1
  | none => 0

private theorem setAnswers_empty :
    TauCeti.Oracle.Single.Code.setAnswers (∅ : Set ℕ) = fun _ ↦ some 0 := by
  ext z
  simp [TauCeti.Oracle.Single.Code.setAnswers_apply]

private theorem emptyJumpGuess_eq_jumpApproximation (s e : ℕ) :
    emptyJumpGuess s e = (∅ : Set ℕ).jumpApproximation s e := by
  rw [Set.jumpApproximation_def, setAnswers_empty]
  unfold emptyJumpGuess
  cases TauCeti.Oracle.Single.Code.evaln (fun _ ↦ some 0) s
    (Denumerable.ofNat TauCeti.Oracle.Single.Code e) e <;> rfl

private theorem primrec₂_emptyJumpGuess : Primrec₂ emptyJumpGuess := by
  have hσ : Primrec₂ fun (_ : Unit) (_ : ℕ) ↦ (some 0 : Option ℕ) :=
    (Primrec.const (some 0)).to₂
  have hargs : Primrec fun p : ℕ × ℕ ↦
      ((), p.1, Denumerable.ofNat TauCeti.Oracle.Single.Code p.2, p.2) :=
    (Primrec.const ()).pair (Primrec.fst.pair
      (((Primrec.ofNat TauCeti.Oracle.Single.Code).comp Primrec.snd).pair Primrec.snd))
  have heval : Primrec fun p : ℕ × ℕ ↦
      TauCeti.Oracle.Single.Code.evaln (fun _ ↦ some 0) p.1
        (Denumerable.ofNat TauCeti.Oracle.Single.Code p.2) p.2 :=
    (TauCeti.Oracle.Single.Code.primrec_evaln hσ).comp hargs
  have hbit : Primrec fun o : Option TauCeti.Oracle.Single.Code.Halt ↦
      (o.map fun _ ↦ (1 : ℕ)).getD 0 :=
    Primrec.option_getD.comp (Primrec.option_map Primrec.id (Primrec.const 1).to₂)
      (Primrec.const 0)
  refine (hbit.comp heval).of_eq fun ⟨s, e⟩ ↦ ?_
  dsimp only [Function.comp_def, emptyJumpGuess]
  cases TauCeti.Oracle.Single.Code.evaln (fun _ ↦ some 0) s
    (Denumerable.ofNat TauCeti.Oracle.Single.Code e) e <;> rfl

/-- Uniform `{0, 1}`-valued stage approximation `A_i(x, k, s)` for $\Delta^0_3$ sets: simulates the
`i`-th single-oracle program on `Nat.pair x k` for `s` steps against the stage-`s` halting-set
approximation, returning `1` when the bounded run halts with output `1` and `0` otherwise. -/
def delta03Approx (i x k s : ℕ) : ℕ :=
  match TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (emptyJumpGuess s z)) s
      (Denumerable.ofNat TauCeti.Oracle.Single.Code i) (Nat.pair x k) with
  | some d => if d.output = 1 then 1 else 0
  | none => 0

/-- Explicit evaluation formula for `delta03Approx` in terms of `(∅ : Set ℕ).jumpApproximation`. -/
theorem delta03Approx_def (i x k s : ℕ) :
    delta03Approx i x k s =
      match TauCeti.Oracle.Single.Code.evaln
          (fun z ↦ some ((∅ : Set ℕ).jumpApproximation s z)) s
          (Denumerable.ofNat TauCeti.Oracle.Single.Code i) (Nat.pair x k) with
      | some d => if d.output = 1 then 1 else 0
      | none => 0 := by
  simp only [delta03Approx, emptyJumpGuess_eq_jumpApproximation]
  rfl

/-- The uniform $\Delta^0_3$ approximation `delta03Approx` is primitive recursive in
`(i, x, k, s)`. -/
theorem primrec_delta03Approx :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ delta03Approx p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hσ : Primrec₂ fun s z : ℕ ↦ some (emptyJumpGuess s z) :=
    Primrec.option_some.comp primrec₂_emptyJumpGuess
  have hi : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 := Primrec.fst
  have hx : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hargs : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      (p.2.2.2, p.2.2.2,
        Denumerable.ofNat TauCeti.Oracle.Single.Code p.1, Nat.pair p.2.1 p.2.2.1) :=
    hs.pair (hs.pair (((Primrec.ofNat TauCeti.Oracle.Single.Code).comp hi).pair
      (Primrec₂.natPair.comp hx hk)))
  have heval := (TauCeti.Oracle.Single.Code.primrec_evaln hσ).comp hargs
  have hout : Primrec fun o : Option TauCeti.Oracle.Single.Code.Halt ↦
      (o.map fun d ↦ if d.output = 1 then (1 : ℕ) else 0).getD 0 :=
    Primrec.option_getD.comp
      (Primrec.option_map Primrec.id
        (Primrec.ite
          (Primrec.eq.comp
            (TauCeti.Oracle.Single.Code.Halt.primrec_output.comp Primrec.snd)
            (Primrec.const 1))
          (Primrec.const 1) (Primrec.const 0)).to₂)
      (Primrec.const 0)
  refine (hout.comp heval).of_eq fun ⟨i, x, k, s⟩ ↦ ?_
  dsimp only [Function.comp_def, delta03Approx]
  cases TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (emptyJumpGuess s z)) s
    (Denumerable.ofNat TauCeti.Oracle.Single.Code i) (Nat.pair x k) <;> simp

/-- The uniform $\Delta^0_3$ approximation `delta03Approx` is total computable in `(i, x, k, s)`. -/
theorem computable_delta03Approx :
    Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ delta03Approx p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_delta03Approx.to_comp

/-- Every value of `delta03Approx i x k s` is either `0` or `1`. -/
theorem delta03Approx_eq_zero_or_one (i x k s : ℕ) :
    delta03Approx i x k s = 0 ∨ delta03Approx i x k s = 1 := by
  unfold delta03Approx
  cases TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (emptyJumpGuess s z)) s
    (Denumerable.ofNat TauCeti.Oracle.Single.Code i) (Nat.pair x k) with
  | none => exact Or.inl rfl
  | some d =>
    by_cases h : d.output = 1 <;> simp [h]

/-- Every value of `delta03Approx i x k s` is at most `1`. -/
theorem delta03Approx_le_one (i x k s : ℕ) : delta03Approx i x k s ≤ 1 := by
  rcases delta03Approx_eq_zero_or_one i x k s with h | h <;> omega

/-- An index `i : ℕ` represents a set `A : Set ℕ` via `delta03Approx` if for every `x : ℕ`, the
inner limit `L k = lim_{s → ∞} delta03Approx i x k s` exists for all `k : ℕ` and the outer limit
`lim_{k → ∞} L k` equals `A.indicator 1 x`. -/
def RepresentsDelta03 (i : ℕ) (A : Set ℕ) : Prop :=
  ∀ x : ℕ, ∃ L : ℕ → ℕ,
    (∀ k : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, delta03Approx i x k s = L k) ∧
      (∃ k₀ : ℕ, ∀ k ≥ k₀, L k = A.indicator 1 x)

@[simp, grind =]
theorem representsDelta03_iff {i : ℕ} {A : Set ℕ} :
    RepresentsDelta03 i A ↔
      ∀ x : ℕ, ∃ L : ℕ → ℕ,
        (∀ k : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, delta03Approx i x k s = L k) ∧
          (∃ k₀ : ℕ, ∀ k ≥ k₀, L k = A.indicator 1 x) :=
  Iff.rfl

/-- Unfolding identity for `RepresentsDelta03`. -/
theorem representsDelta03_def (i : ℕ) (A : Set ℕ) :
    RepresentsDelta03 i A =
      (∀ x : ℕ, ∃ L : ℕ → ℕ,
        (∀ k : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, delta03Approx i x k s = L k) ∧
          (∃ k₀ : ℕ, ∀ k ≥ k₀, L k = A.indicator 1 x)) :=
  propext representsDelta03_iff

/-- Every $\Delta^0_3$ subset `A` of `ℕ` is represented in the uniform `{0, 1}`-valued recursive
approximation list `delta03Approx` via iterated pointwise limits in `s` and `k`. -/
theorem prop_limit1 {A : Set ℕ} (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A)) :
    ∃ i : ℕ, RepresentsDelta03 i A := by
  have hT : TuringReducible A.oracle (Set.jump^[2] (∅ : Set ℕ)).oracle :=
    PaperLib.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hA
  change TuringReducible A.oracle (∅ : Set ℕ).jump.jump.oracle at hT
  obtain ⟨g, hg, hconv⟩ := TauCeti.Approximation.turingReducible_jump_iff_exists_converges.1 hT
  have hgNat : Nat.RecursiveIn {(∅ : Set ℕ).jump.oracle}
      (fun n : ℕ ↦ Part.some (g n.unpair.2 n.unpair.1)) := by
    have hswap : ComputableIn {(∅ : Set ℕ).jump.oracle} (fun p : ℕ × ℕ ↦ (p.2, p.1)) :=
      ComputableIn.snd.pair ComputableIn.fst
    have hg_swap : ComputableIn₂ {(∅ : Set ℕ).jump.oracle} (fun x k : ℕ ↦ g k x) :=
      ComputableIn.comp hg hswap
    exact ComputableIn₂.iff_nat.1 hg_swap
  obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_code.1 hgNat
  refine ⟨encode c, fun x ↦ ?_⟩
  let L : ℕ → ℕ := fun k ↦ if g k x = 1 then 1 else 0
  refine ⟨L, fun k ↦ ?_, ?_⟩
  · have heval : g k x ∈ TauCeti.Oracle.Single.Code.eval (∅ : Set ℕ).jump.oracle c
        (Nat.pair x k) := by
      rw [hc]
      simp
    have hσ : TauCeti.Approximation.Converges
        (fun s z ↦ some ((∅ : Set ℕ).jumpApproximation s z))
        (TauCeti.Oracle.Single.Code.setAnswers (∅ : Set ℕ).jump) :=
      TauCeti.Approximation.converges_iff_eventually.2 fun z ↦
        (TauCeti.Approximation.converges_iff_eventually.1
          (∅ : Set ℕ).converges_jumpApproximation z).mono fun _ hs ↦ by
          simp [TauCeti.Oracle.Single.Code.setAnswers_apply, hs]
    obtain ⟨d, hd, he⟩ := TauCeti.Oracle.Single.Code.exists_eventually_evaln_eq_some_of_mem_eval
      (t := fun s ↦ s) (by simp) hσ tendsto_id heval
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 he
    refine ⟨s₀, fun s hs ↦ ?_⟩
    rw [delta03Approx_def, Denumerable.ofNat_encode, hs₀ s hs]
    dsimp only [L]
    rw [hd]
  · obtain ⟨k₀, hk₀⟩ := (TauCeti.Approximation.converges_iff_forall_exists.1 hconv) x
    refine ⟨k₀, fun k hk ↦ ?_⟩
    classical
    by_cases hxA : x ∈ A
    · have hgk : g k x = 1 := by simpa [hxA] using hk₀ k hk
      simp [L, hgk, hxA]
    · have hgk : g k x = 0 := by simpa [hxA] using hk₀ k hk
      simp [L, hgk, hxA]

/-- Converse to `prop_limit1`: every set `A` represented by some index `i` in `delta03Approx`
belongs to $\Delta^0_3$. -/
theorem RepresentsDelta03.isDelta_three {i : ℕ} {A : Set ℕ} (h : RepresentsDelta03 i A) :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) := by
  classical
  choose L hLs hLk using h
  refine PaperLib.ArithmeticalHierarchy.isDelta_succ_iff_exists_iterConverges_indicator
    (n := 2).2 ?_
  let f : PaperLib.Approximation.StageParams 2 → ℕ → ℕ :=
    fun st x ↦ delta03Approx i x st.1 st.2.1
  refine ⟨f, ?_, ?_⟩
  · have hargs : Computable
        (fun p : PaperLib.Approximation.StageParams 2 × ℕ ↦
          (i, p.2, p.1.1, p.1.2.1)) :=
      (Computable.const i).pair
        (Computable.snd.pair
          ((Computable.fst.comp Computable.fst).pair
            (Computable.fst.comp (Computable.snd.comp Computable.fst))))
    exact (computable_delta03Approx.comp hargs).computableIn
  · rw [PaperLib.Approximation.iterConverges_succ_iff]
    refine ⟨fun k x ↦ L x k, fun k ↦ ?_, ?_⟩
    · rw [PaperLib.Approximation.iterConverges_one_iff]
      exact TauCeti.Approximation.converges_iff_forall_exists.2 fun x ↦ hLs x k
    · exact TauCeti.Approximation.converges_iff_forall_exists.2 fun x ↦ hLk x

/-- Uniform stabilization of `delta03Approx` on any finite set `S : Finset ℕ`: if `i` represents
`A`, then for all sufficiently large outer parameters `k` and all sufficiently large stages `s`
(depending on `k`), `delta03Approx i x k s = A.indicator 1 x` holds simultaneously for all
`x ∈ S`. -/
theorem RepresentsDelta03.eventually_finset {i : ℕ} {A : Set ℕ} (h : RepresentsDelta03 i A)
    (S : Finset ℕ) :
    ∃ K : ℕ, ∀ k > K, ∃ s_k : ℕ, ∀ s > s_k, ∀ x ∈ S,
      delta03Approx i x k s = A.indicator 1 x := by
  classical
  choose L hLs hLk using h
  choose s₀ hs₀ using fun x k ↦ hLs x k
  choose k₀ hk₀ using hLk
  refine ⟨S.sup k₀, fun k hk ↦ ⟨S.sup fun x ↦ s₀ x k, fun s hs x hx ↦ ?_⟩⟩
  have hkx : k₀ x ≤ k := (Finset.le_sup (f := k₀) hx).trans (Nat.le_of_lt hk)
  have hsx : s₀ x k ≤ s := (Finset.le_sup (f := fun y ↦ s₀ y k) hx).trans (Nat.le_of_lt hs)
  exact (hs₀ x k s hsx).trans (hk₀ x k hkx)

end Papers.arxiv_2206_06859
