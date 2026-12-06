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

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import Papers.arxiv_2206_06859.Defs
public import Papers.arxiv_2206_06859.Pi03Approximations
public import Papers.arxiv_2206_06859.Pi03Priority
public import Papers.arxiv_2206_06859.TreeColoring
public import TauCeti.Computability.Hierarchy.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Computability.Primrec.Bitwise

/-!
# $\Pi^0_3$ Unsolvability of Hindman's Theorem under Weak Apartness

This module completes the formalization of Section 3 of Yuke Liao's paper
(`arXiv:2206.06859v1`, `mypaper_test.tex:593–600, 683–728`), constructing the computable request
functions $R_0(n, w)$ and $R(n, w)$ and the computable two-coloring $c(w)$, proving the
repaired finite-sums block coverage and hitting lemmas, and establishing $\Pi^0_3$ unsolvability
of Hindman's theorem under weak apartness, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `pi03R0` and `pi03R` define the modular request coloring $R_0(n, w) \in \{0, \dots, 2^n - 1\}$
  and its shifted dyadic-block request $R(n, w) = 2^n + R_0(n, w) \in B^n$ directly via
  `treeColoringNat`, avoiding the `1 < 2 ^ n` domain restriction at `n = 0` while satisfying
  `pi03R0_step` whenever `1 ≤ n` and `y < lam w`.
- `pi03Coloring` defines the computable two-coloring `treeColoring 2 pi03R : ℕ → Fin 2` and
  separates `w` from `w + pi03R n w` whenever `n < lam w` (`pi03Coloring_ne_add`).
- `not_exists_pairwise_ne_pi03R_of_two_pow_lt` and `lem_final3_counterexample_gt_two_pow` exhibit
  the pigeonhole obstruction and a concrete infinite $\Pi^0_3$ witness showing that Lemma 3.8
  fails for `r > 2 ^ n`, while `lem_final3` proves the repaired finite-sums coverage lemma for
  `1 < r ≤ 2 ^ n`.
- `lem_final4` hits `x ∈ B^n ∩ pi03Set i` with `pi03R n w = x` and
  `w ∈ {y ∈ pi03Set i | BinaryApart x y}.finiteSums`.
- `thm_c2s3_main1_step_counterexample` refutes the printed inference
  `x ∈ A ∧ w ∈ FS(A) ∧ mu x < lam w → w + x ∈ FS(A)` on a computable (hence $\Pi^0_3$) set with
  weak apartness, while `add_mem_finiteSums_of_finiteSums_binaryApart` proves the valid
  binary-apart closure step needed for `thm_c2s3_main1` and `pi03_weakApartness_unsolvability`.

## Main declarations

- `Papers.arxiv_2206_06859.pi03R0`, `Papers.arxiv_2206_06859.pi03R0_lt`,
  `Papers.arxiv_2206_06859.computable₂_pi03R0`, `Papers.arxiv_2206_06859.pi03R0_step`:
  modular request coloring $R_0(n, w) < 2^n$, its total computability, and `+ 1 mod 2^n` step law.
- `Papers.arxiv_2206_06859.pi03R`, `Papers.arxiv_2206_06859.pi03R_mem_bitBlock`,
  `Papers.arxiv_2206_06859.computable₂_pi03R`, `Papers.arxiv_2206_06859.pi03R_injOn_iff`:
  computable block request function $R(n, w) \in B^n$.
- `Papers.arxiv_2206_06859.pi03Coloring`,
  `Papers.arxiv_2206_06859.computable_pi03Coloring`,
  `Papers.arxiv_2206_06859.pi03Coloring_ne_add`: computable two-coloring and separation along
  valid requests.
- `Papers.arxiv_2206_06859.not_exists_pairwise_ne_pi03R_of_two_pow_lt`,
  `Papers.arxiv_2206_06859.lem_final3_counterexample_gt_two_pow`,
  `Papers.arxiv_2206_06859.lem_final3`: pigeonhole counterexample for `r > 2 ^ n` and repaired
  Lemma 3.8 for `1 < r ≤ 2 ^ n`.
- `Papers.arxiv_2206_06859.lem_final4`: hitting `B^n ∩ A_i` by `pi03R n w`.
- `Papers.arxiv_2206_06859.add_mem_finiteSums_of_finiteSums_binaryApart`,
  `Papers.arxiv_2206_06859.thm_c2s3_main1_step_counterexample`,
  `Papers.arxiv_2206_06859.thm_c2s3_main1`,
  `Papers.arxiv_2206_06859.pi03_weakApartness_unsolvability`: counterexample to the unguarded
  addition step, repaired binary-apart addition lemma, and Theorem 3.10.

## Source correspondence

- Construction of $R_0$, $R$, and $c$ (`mypaper_test.tex:593–600`, `arXiv:2206.06859v1`):
  `pi03R0`, `pi03R`, `pi03Coloring`, `computable₂_pi03R0`, `computable₂_pi03R`,
  `computable_pi03Coloring`, `pi03Coloring_ne_add`.
- Lemma 3.8 (`\label{lem:final3}`, `mypaper_test.tex:683–701`, `arXiv:2206.06859v1`):
  `not_exists_pairwise_ne_pi03R_of_two_pow_lt`, `lem_final3_counterexample_gt_two_pow`,
  `lem_final3`.
- Lemma 3.9 (`\label{lem:final4}`, `mypaper_test.tex:703–717`, `arXiv:2206.06859v1`):
  `lem_final4`.
- Theorem 3.10 (`\label{thm:c2s3:main1}`, `mypaper_test.tex:719–727`, `arXiv:2206.06859v1`):
  `add_mem_finiteSums_of_finiteSums_binaryApart`, `thm_c2s3_main1_step_counterexample`,
  `thm_c2s3_main1`, `pi03_weakApartness_unsolvability`.

## Formalization Notes

- In Lemma 3.8 (`\label{lem:final3}`, `mypaper_test.tex:683–688`, `arXiv:2206.06859v1`), the
  printed statement omits the upper bound `r ≤ 2 ^ n = |B^n|`, and its proof writes `\pmod r`
  instead of `\pmod{|B^n|}` (`mypaper_test.tex:697–700`). Since `pi03R n` takes values in
  `bitBlock n` of cardinality `2 ^ n`, no `r > 2 ^ n` values can be pairwise distinct
  (`not_exists_pairwise_ne_pi03R_of_two_pow_lt`), and `lem_final3_counterexample_gt_two_pow`
  exhibits a concrete infinite $\Pi^0_3$ witness with weak apartness and `I(n) = i` at
  `r = 2 ^ n + 1`. Adding `r ≤ 2 ^ n` restores Lemma 3.8 (`lem_final3`), which suffices for
  Lemma 3.9 (`r = 2 ^ n`).
- In the proof of Theorem 3.10 (`\label{thm:c2s3:main1}`, `mypaper_test.tex:726`,
  `arXiv:2206.06859v1`), the paper infers `w + x ∈ FS(A_i)` solely from `x ∈ A_i`,
  `w ∈ FS(A_i)`, and `mu x = n < lam w`. This implication fails in general even for computable
  (hence $\Pi^0_3$) infinite sets with weak apartness: on
  `A = {3, 5} ∪ {2 ^ (4 * (k + 1)) | k : ℕ}`, we have `3 ∈ A`, `8 = 3 + 5 ∈ FS(A)`, and
  `mu 3 = 1 < 3 = lam 8`, yet `8 + 3 = 11 ∉ FS(A)` (`thm_c2s3_main1_step_counterexample`). The
  theorem holds because `lem_final4` actually produces
  `w ∈ {y ∈ pi03Set i | BinaryApart x y}.finiteSums`, so `x` is binary apart from every
  summand of `w`, giving `w + x ∈ (pi03Set i).finiteSums`
  (`add_mem_finiteSums_of_finiteSums_binaryApart`).
-/

public section

namespace Papers.arxiv_2206_06859

/-! ### Construction of $R_0(n, w)$, $R(n, w)$, and $c(w)$ -/

/-- Auxiliary modular request coloring $R_0(n, w) \in \{0, \dots, 2^n - 1\}$ constructed from
`pi03Request3 n` via `treeColoringNat` with `2 ^ n` colors. -/
def pi03R0 (n w : ℕ) : ℕ :=
  treeColoringNat (2 ^ n) (fun y v ↦ pi03Request3 n y (lam v) (mu v)) w

/-- Unapplied unfolding identity for `pi03R0`. -/
theorem pi03R0_def (n : ℕ) :
    pi03R0 n = treeColoringNat (2 ^ n) (fun y v ↦ pi03Request3 n y (lam v) (mu v)) := by
  rfl

/-- Pointwise unfolding lemma for `pi03R0`. -/
theorem pi03R0_apply (n w : ℕ) :
    pi03R0 n w = treeColoringNat (2 ^ n) (fun y v ↦ pi03Request3 n y (lam v) (mu v)) w := by
  rfl

/-- At `w = 0`, `pi03R0 n 0 = 0`. -/
@[simp]
theorem pi03R0_zero (n : ℕ) : pi03R0 n 0 = 0 := by
  exact treeColoringNat_zero_right (2 ^ n) _

/-- At every dyadic block root `2 ^ s`, `pi03R0 n (2 ^ s) = 0`. -/
@[simp]
theorem pi03R0_two_pow (n s : ℕ) : pi03R0 n (2 ^ s) = 0 := by
  exact treeColoringNat_two_pow (2 ^ n) _ s

/-- Every value `pi03R0 n w` lies strictly below `2 ^ n`. -/
theorem pi03R0_lt (n w : ℕ) : pi03R0 n w < 2 ^ n :=
  treeColoringNat_lt (by positivity) _ w

/-- `pi03R0` is total computable in `(n, w)`. -/
theorem computable₂_pi03R0 : Computable₂ pi03R0 := by
  have hr : Computable fun n : ℕ ↦ 2 ^ n :=
    (Primrec.nat_pow.comp (Primrec.const 2) Primrec.id).to_comp
  have hargs : Primrec fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2.1, lam p.2.2, mu p.2.2) :=
    Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((primrec_lam.comp (Primrec.snd.comp Primrec.snd)).pair
          (primrec_mu.comp (Primrec.snd.comp Primrec.snd))))
  have hF : Computable fun p : ℕ × ℕ × ℕ ↦ pi03Request3 p.1 p.2.1 (lam p.2.2) (mu p.2.2) :=
    computable_pi03Request3.comp hargs.to_comp
  exact computable₂_treeColoringNat hr hF

/-- Step law for `pi03R0`: whenever `1 ≤ n` (so `1 < 2 ^ n`) and `y < lam w`, adding the request
`pi03Request3 n y (lam w) (mu w)` increments `pi03R0 n w` by `1` modulo `2 ^ n`. -/
theorem pi03R0_step {n w y : ℕ} (hn : 1 ≤ n) (hy : y < lam w) :
    pi03R0 n (w + pi03Request3 n y (lam w) (mu w)) = (pi03R0 n w + 1) % 2 ^ n := by
  have hr : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  exact treeColoringNat_step hr
    (fun y' v' ↦ pi03Request3_mem_bitBlock n y' (lam v') (mu v')) hy

/-- Shifted dyadic-block request function $R(n, w) = 2^n + R_0(n, w) \in B^n$. -/
def pi03R (n w : ℕ) : ℕ :=
  2 ^ n + pi03R0 n w

/-- Pointwise unfolding identity for `pi03R`. -/
theorem pi03R_def (n w : ℕ) : pi03R n w = 2 ^ n + pi03R0 n w := by
  rfl

/-- At `w = 0`, `pi03R n 0 = 2 ^ n`. -/
@[simp]
theorem pi03R_zero (n : ℕ) : pi03R n 0 = 2 ^ n := by
  rw [pi03R_def, pi03R0_zero, add_zero]

/-- At every dyadic block root `2 ^ s`, `pi03R n (2 ^ s) = 2 ^ n`. -/
@[simp]
theorem pi03R_two_pow (n s : ℕ) : pi03R n (2 ^ s) = 2 ^ n := by
  rw [pi03R_def, pi03R0_two_pow, add_zero]

/-- Every value `pi03R n w` lies in the dyadic block `bitBlock n`. -/
theorem pi03R_mem_bitBlock (n w : ℕ) : pi03R n w ∈ bitBlock n := by
  rw [pi03R_def, mem_bitBlock_iff_Ico, pow_succ]
  have hlt := pi03R0_lt n w
  omega

/-- Every value `pi03R n w` is positive. -/
theorem pi03R_pos (n w : ℕ) : 0 < pi03R n w :=
  (mem_bitBlock_iff.1 (pi03R_mem_bitBlock n w)).1

/-- The highest binary bit index of `pi03R n w` is `n`. -/
theorem mu_pi03R (n w : ℕ) : mu (pi03R n w) = n :=
  (mem_bitBlock_iff.1 (pi03R_mem_bitBlock n w)).2

/-- `pi03R` is total computable in `(n, w)`. -/
theorem computable₂_pi03R : Computable₂ pi03R := by
  have hpow : Computable fun p : ℕ × ℕ ↦ 2 ^ p.1 :=
    (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst).to_comp
  exact Primrec.nat_add.to_comp.comp hpow computable₂_pi03R0

/-- Shifting by `2 ^ n` preserves and reflects equality between `pi03R` and `pi03R0`. -/
@[simp, grind =]
theorem pi03R_injOn_iff {n w₁ w₂ : ℕ} :
    pi03R n w₁ = pi03R n w₂ ↔ pi03R0 n w₁ = pi03R0 n w₂ := by
  simp only [pi03R_def, add_right_inj]

/-- Computable two-coloring `c : ℕ → Fin 2` constructed from `pi03R` via `treeColoring 2`. -/
def pi03Coloring : ℕ → Fin 2 :=
  treeColoring 2 pi03R

/-- Unapplied unfolding identity for `pi03Coloring`. -/
theorem pi03Coloring_def : pi03Coloring = treeColoring 2 pi03R := by
  rfl

/-- Pointwise unfolding lemma for `pi03Coloring`. -/
theorem pi03Coloring_apply (w : ℕ) : pi03Coloring w = treeColoring 2 pi03R w := by
  rfl

/-- Underlying natural-number color `(pi03Coloring w).1`. -/
@[simp]
theorem val_pi03Coloring (w : ℕ) : (pi03Coloring w).1 = treeColoringNat 2 pi03R w := by
  rw [pi03Coloring_apply, val_treeColoring]

/-- At `w = 0`, `pi03Coloring 0 = 0`. -/
@[simp]
theorem pi03Coloring_zero : pi03Coloring 0 = 0 := by
  ext
  simp [pi03Coloring_apply]

/-- At every dyadic block root `2 ^ s`, `pi03Coloring (2 ^ s) = 0`. -/
@[simp]
theorem pi03Coloring_two_pow (s : ℕ) : pi03Coloring (2 ^ s) = 0 := by
  exact treeColoring_two_pow 2 pi03R s

/-- `pi03Coloring` is total computable. -/
theorem computable_pi03Coloring : Computable pi03Coloring :=
  computable_treeColoring computable₂_pi03R

/-- Whenever `n < lam w`, `w` and `w + pi03R n w` receive distinct colors under `pi03Coloring`. -/
theorem pi03Coloring_ne_add {n w : ℕ} (hn : n < lam w) :
    pi03Coloring w ≠ pi03Coloring (w + pi03R n w) :=
  treeColoring_two_ne pi03R_mem_bitBlock hn

/-! ### Private computability and modular helpers -/

private theorem foldl_or_true : ∀ l : List Bool, l.foldl (· || ·) true = true
  | [] => rfl
  | _ :: t => foldl_or_true t

private theorem foldl_or_map_eq_any {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.map p).foldl (· || ·) false = l.any p
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, List.foldl_cons, List.any_cons]
    cases p a with
    | false => exact foldl_or_map_eq_any p t
    | true => exact foldl_or_true (t.map p)

private theorem primrec_any_eq_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    Primrec fun x : ℕ ↦ (List.range (x + 1)).any fun k ↦ decide (x = f k) := by
  have hfold : Primrec fun l : List Bool ↦ l.foldl (· || ·) false :=
    (Primrec.list_foldl Primrec.id (Primrec.const false)
      (h := fun (_ : List Bool) (sb : Bool × Bool) ↦ sb.1 || sb.2)
      ((Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂)).of_eq fun _ ↦ rfl
  have hpred : Primrec fun q : ℕ × ℕ ↦ decide (q.1 = f q.2) :=
    (Primrec.eq.comp Primrec.fst (hf.comp Primrec.snd)).decide
  have hmap : Primrec fun x : ℕ ↦ (List.range (x + 1)).map fun k ↦ decide (x = f k) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.succ) (Primrec₂.mk hpred)
  refine (hfold.comp hmap).of_eq fun x ↦ ?_
  exact foldl_or_map_eq_any _ (List.range (x + 1))

private theorem isPi_three_of_computable_bool {S : Set ℕ} (b : ℕ → Bool) (hb : Computable b)
    (hiff : ∀ x : ℕ, b x = true ↔ x ∈ S) :
    TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ S) := by
  let q₀ : ((ℕ × ℕ) × ℕ) × ℕ → Prop := fun p ↦ p.1.1.1 ∈ S
  have hq₀ : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 0 q₀ := by
    rw [TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
    have hproj : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    exact ⟨fun p ↦ b p.1.1.1, (hb.comp hproj.to_comp).computableIn, fun p ↦ hiff p.1.1.1⟩
  let q₁ : (ℕ × ℕ) × ℕ → Prop := fun p ↦ p.1.1 ∈ S
  have hq₁ : TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 q₁ :=
    TauCeti.ArithmeticalHierarchy.isPi_succ_iff.2
      ⟨q₀, hq₀, fun _ ↦ ⟨fun hp _ ↦ hp, fun hp ↦ hp 0⟩⟩
  let q₂ : ℕ × ℕ → Prop := fun p ↦ p.1 ∈ S
  have hq₂ : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 2 q₂ :=
    TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.2
      ⟨q₁, hq₁, fun _ ↦ ⟨fun hp ↦ ⟨0, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩⟩
  exact TauCeti.ArithmeticalHierarchy.isPi_succ_iff.2
    ⟨q₂, hq₂, fun _ ↦ ⟨fun hp _ ↦ hp, fun hp ↦ hp 0⟩⟩

/-! ### Lemma 3.8: pigeonhole counterexample and repaired coverage -/

/-- General pigeonhole obstruction to the unguarded printed Lemma 3.8: whenever `2 ^ n < r`, no
`w : Fin r → ℕ` can have pairwise distinct values `pi03R n (w j)`, since `pi03R n` maps into
`bitBlock n` of cardinality `2 ^ n`. -/
theorem not_exists_pairwise_ne_pi03R_of_two_pow_lt {n r : ℕ} (hr : 2 ^ n < r) :
    ¬ ∃ w : Fin r → ℕ, ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → pi03R n (w j₁) ≠ pi03R n (w j₂) := by
  rintro ⟨w, hne⟩
  let f : Fin r → bitBlock n := fun j ↦ ⟨pi03R n (w j), pi03R_mem_bitBlock n (w j)⟩
  have hcard : Fintype.card (bitBlock n) < Fintype.card (Fin r) := by
    rw [Fintype.card_coe, card_bitBlock, Fintype.card_fin]
    exact hr
  obtain ⟨j₁, j₂, hj_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact hne j₁ j₂ hj_ne (congrArg Subtype.val hfeq)

/-- Counterexample showing that the hypothesis `r ≤ 2 ^ n` is indispensable in Lemma 3.8:
in addition to the general pigeonhole obstruction for all `2 ^ n < r`, the sparse computable set
`{2 ^ (2 * k) | k : ℕ}` produces an infinite $\Pi^0_3$ set `pi03Set i` with weak apartness and
`pi03ChoiceLim n = (i : ℕ∞)` satisfying every printed hypothesis of Lemma 3.8 at `r = 2 ^ n + 1`
while its conclusion fails. -/
theorem lem_final3_counterexample_gt_two_pow :
    (∀ {n r : ℕ}, 2 ^ n < r →
      ¬ ∃ w : Fin r → ℕ, ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → pi03R n (w j₁) ≠ pi03R n (w j₂)) ∧
    ∃ i n : ℕ, (pi03Set i).Infinite ∧ TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ pi03Set i) ∧
      HasWeakApartness (pi03Set i) ∧ pi03ChoiceLim n = (i : ℕ∞) ∧ 1 < 2 ^ n + 1 ∧
      ¬ ∃ w : Fin (2 ^ n + 1) → ℕ,
        Function.Injective w ∧
        (∀ j, w j ∈ (pi03Set i).finiteSums) ∧
        (∀ j, n < lam (w j)) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → pi03R n (w j₁) ≠ pi03R n (w j₂)) := by
  refine ⟨fun hr ↦ not_exists_pairwise_ne_pi03R_of_two_pow_lt hr, ?_⟩
  let A₀ : Set ℕ := {x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)}
  have hA₀_inf : A₀.Infinite := by
    let g : ℕ → ℕ := fun k ↦ 2 ^ (2 * k)
    have hg_strict : StrictMono g := fun k₁ k₂ hlt ↦
      Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hsub : Set.range g ⊆ A₀ := fun _ ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩
    exact (Set.infinite_range_of_injective hg_strict.injective).mono hsub
  have hA₀_apart : HasApartness A₀ := by
    rw [hasApartness_iff]
    refine ⟨?_, ?_⟩
    · rintro x ⟨k, rfl⟩
      positivity
    · rintro x ⟨k₁, rfl⟩ y ⟨k₂, rfl⟩ hlt
      have hk : k₁ < k₂ := by
        by_contra! hle
        exact absurd hlt (not_lt_of_ge (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      rw [binaryApart_iff]
      refine ⟨by positivity, by positivity, ?_⟩
      rw [mu_two_pow, lam_two_pow]
      omega
  have hA₀_pi3 : TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A₀) := by
    let b : ℕ → Bool := fun x ↦ (List.range (x + 1)).any fun k ↦ decide (x = 2 ^ (2 * k))
    have hf : Primrec fun k : ℕ ↦ 2 ^ (2 * k) :=
      Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    have hb : Computable b := (primrec_any_eq_of_primrec hf).to_comp
    refine isPi_three_of_computable_bool b hb fun x ↦ ?_
    simp only [b, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      have hpow : 2 * k < 2 ^ (2 * k) := Nat.lt_two_pow_self
      exact ⟨k, by omega, rfl⟩
  obtain ⟨i, hi_eq⟩ := exists_eq_pi03Set hA₀_pi3
  rw [hi_eq] at hA₀_inf hA₀_apart
  obtain ⟨n, hn⟩ := lem_lim2 i hA₀_inf
  refine ⟨i, n, hA₀_inf, isPi_three_pi03Set i, hA₀_apart.hasWeakApartness, hn, ?_, ?_⟩
  · have hpos : 0 < 2 ^ n := by positivity
    omega
  · rintro ⟨w, _, _, _, hne⟩
    exact not_exists_pairwise_ne_pi03R_of_two_pow_lt (Nat.lt_succ_self (2 ^ n)) ⟨w, hne⟩

/-- **Repaired Lemma 3.8**: for every infinite $\Pi^0_3$ set `pi03Set i`
with weak apartness, every `n` with `pi03ChoiceLim n = (i : ℕ∞)`, and every `r` satisfying
`1 < r ≤ 2 ^ n`, there exists a family `w : Fin r → ℕ` in `{y ∈ pi03Set i | n < lam y}.finiteSums`
whose values `pi03R n (w j)` are pairwise distinct. -/
theorem lem_final3 {i n r : ℕ} (hinf : (pi03Set i).Infinite)
    (hw : HasWeakApartness (pi03Set i)) (hI : pi03ChoiceLim n = (i : ℕ∞))
    (hr : 1 < r) (hr_le : r ≤ 2 ^ n) :
    ∃ w : Fin r → ℕ,
      (∀ j : Fin r, w j ∈ {y ∈ pi03Set i | n < lam y}.finiteSums) ∧
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → pi03R n (w j₁) ≠ pi03R n (w j₂)) := by
  have hn_pos : 1 ≤ n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, pow_zero] at hr_le
    omega
  obtain ⟨x, hxA, hap, hlam0, hreq⟩ := lem_final1 (Y := n) hinf hw hI hr
  have hex_s₀ : ∀ g : ℕ, ∃ s₀ : ℕ, (hg : g + 1 < r) → ∀ s > s₀,
      pi03Request3 n (mu (x ⟨g, by omega⟩)) (lam (x ⟨g + 1, hg⟩)) s = x ⟨g, by omega⟩ := by
    intro g
    by_cases hg : g + 1 < r
    · obtain ⟨s₀, hs₀⟩ := hreq g hg
      exact ⟨s₀, fun _ ↦ hs₀⟩
    · exact ⟨0, fun h ↦ absurd h hg⟩
  choose s₀ hs₀ using hex_s₀
  let lastIdx : Fin r := ⟨r - 1, by omega⟩
  have hx0_pos : 0 < x ⟨0, by omega⟩ := pos_of_lt_lam hlam0
  have hx_last_pos : 0 < x lastIdx := by
    have h0_lt_last : (⟨0, by omega⟩ : Fin r) < lastIdx := by
      change 0 < r - 1
      omega
    exact (hap ⟨0, by omega⟩ lastIdx h0_lt_last).pos_right
  obtain ⟨x_last, hx_last_A, hap_last, hlam_last⟩ :=
    hw.exists_mem_binaryApart hinf hx_last_pos ((Finset.range r).sup s₀)
  let x' : Fin (r + 1) → ℕ := fun g ↦
    if h : g.1 < r then x ⟨g.1, h⟩ else x_last
  have hx'_A : ∀ g : Fin (r + 1), x' g ∈ pi03Set i := by
    intro g
    dsimp only [x']
    split_ifs with h
    · exact hxA ⟨g.1, h⟩
    · exact hx_last_A
  have hx'_apart : ∀ g₁ g₂ : Fin (r + 1), g₁ < g₂ → BinaryApart (x' g₁) (x' g₂) := by
    intro g₁ g₂ hlt
    have hg₁ : g₁.1 < r := by omega
    by_cases hg₂ : g₂.1 < r
    · have h1 : x' g₁ = x ⟨g₁.1, hg₁⟩ := dite_eq_left hg₁
      have h2 : x' g₂ = x ⟨g₂.1, hg₂⟩ := dite_eq_left hg₂
      rw [h1, h2]
      exact hap ⟨g₁.1, hg₁⟩ ⟨g₂.1, hg₂⟩ hlt
    · have hg₂_eq : g₂.1 = r := by omega
      have h1 : x' g₁ = x ⟨g₁.1, hg₁⟩ := dite_eq_left hg₁
      have h2 : x' g₂ = x_last := dite_eq_right hg₂
      rw [h1, h2]
      by_cases hg₁_eq : g₁.1 = r - 1
      · have hidx : (⟨g₁.1, hg₁⟩ : Fin r) = lastIdx := Fin.ext hg₁_eq
        rw [hidx]
        exact hap_last
      · have hlt_last : (⟨g₁.1, hg₁⟩ : Fin r) < lastIdx := by
          change g₁.1 < r - 1
          omega
        exact (hap ⟨g₁.1, hg₁⟩ lastIdx hlt_last).trans hap_last
  have hx'_strict : StrictMono x' :=
    binaryApart_chain_strictMono fun k ↦ hx'_apart k.castSucc k.succ Fin.castSucc_lt_succ
  have hx'_lam : ∀ g : Fin (r + 1), n < lam (x' g) := by
    intro g
    rcases Nat.eq_zero_or_pos g.1 with hg0 | hg_pos
    · have hg_eq : g = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hg0
      have h0_lt : (0 : ℕ) < r := by omega
      rw [hg_eq]
      dsimp only [x']
      rw [dite_eq_left h0_lt]
      exact hlam0
    · have h0_lt : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) < g := by
        change 0 < g.1
        exact hg_pos
      have hap0 := hx'_apart ⟨0, Nat.zero_lt_succ r⟩ g h0_lt
      have h0_eq : x' ⟨0, Nat.zero_lt_succ r⟩ = x ⟨0, by omega⟩ :=
        dite_eq_left (show (0 : ℕ) < r by omega)
      have hle : lam (x' ⟨0, Nat.zero_lt_succ r⟩) ≤ mu (x' ⟨0, Nat.zero_lt_succ r⟩) :=
        lam_le_mu hap0.pos_left
      have hlam_eq : lam (x' ⟨0, Nat.zero_lt_succ r⟩) = lam (x ⟨0, by omega⟩) :=
        congrArg lam h0_eq
      rw [hlam_eq] at hle
      exact lt_trans hlam0 (lt_of_le_of_lt hle hap0.mu_lt_lam)
  let w : Fin r → ℕ := fun h ↦ ∑ k : Fin (r - h.1 + 1), x' ⟨h.1 + k.1, by omega⟩
  have hw_fs : ∀ j : Fin r, w j ∈ {y ∈ pi03Set i | n < lam y}.finiteSums := by
    intro j
    let f : Fin (r - j.1 + 1) → ℕ := fun k ↦ x' ⟨j.1 + k.1, by omega⟩
    have hf_strict : StrictMono f := by
      intro k₁ k₂ hlt
      exact hx'_strict (show (⟨j.1 + k₁.1, by omega⟩ : Fin (r + 1)) < ⟨j.1 + k₂.1, by omega⟩ by
        change j.1 + k₁.1 < j.1 + k₂.1
        omega)
    refine Set.mem_finiteSums_iff.2 ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨hx'_A _, hx'_lam _⟩
    · exact (Finset.univ_nonempty (α := Fin (r - j.1 + 1))).image f
    · exact Finset.sum_image fun k₁ _ k₂ _ heq ↦ hf_strict.injective heq
  have hw_chain : ∀ (h : Fin r) (k : Fin (r - h.1)),
      BinaryApart (x' ⟨h.1 + k.castSucc.1, by omega⟩) (x' ⟨h.1 + k.succ.1, by omega⟩) := by
    intro h k
    exact hx'_apart _ _ (by change h.1 + k.1 < h.1 + (k.1 + 1); omega)
  have hw_lam : ∀ h : Fin r, lam (w h) = lam (x h) := by
    intro h
    dsimp only [w]
    rw [binaryApart_chain_lam_sum (hw_chain h)]
    have h0_eq : x' ⟨h.1 + (0 : Fin (r - h.1 + 1)).1, by omega⟩ = x h := by
      have hidx : (⟨h.1 + (0 : Fin (r - h.1 + 1)).1, by omega⟩ : Fin (r + 1)) = ⟨h.1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidx]
      exact dite_eq_left h.2
    exact congrArg lam h0_eq
  have hw_mu : ∀ h : Fin r, mu (w h) = mu x_last := by
    intro h
    dsimp only [w]
    rw [binaryApart_chain_mu_sum (hw_chain h)]
    have hlast_eq : x' ⟨h.1 + (Fin.last (r - h.1)).1, by omega⟩ = x_last := by
      have hidx : (⟨h.1 + (Fin.last (r - h.1)).1, by omega⟩ : Fin (r + 1)) =
          ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by simp [Fin.val_last])
      rw [hidx]
      exact dite_eq_right (Nat.lt_irrefl r)
    exact congrArg mu hlast_eq
  have hw_succ : ∀ (h : ℕ) (hh : h + 1 < r),
      w ⟨h, by omega⟩ = w ⟨h + 1, hh⟩ + x ⟨h, by omega⟩ := by
    intro h hh
    dsimp only [w]
    rw [Fin.sum_univ_succ]
    have hhead : x' ⟨h + (0 : Fin (r - h + 1)).1, by omega⟩ = x ⟨h, by omega⟩ := by
      have hidx : (⟨h + (0 : Fin (r - h + 1)).1, by omega⟩ : Fin (r + 1)) = ⟨h, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidx]
      exact dite_eq_left (show h < r by omega)
    rw [hhead, add_comm]
    congr 1
    let e : Fin (r - (h + 1) + 1) ≃ Fin (r - h) := finCongr (by omega)
    rw [← Equiv.sum_comp e (fun k : Fin (r - h) ↦ x' ⟨h + k.succ.1, by omega⟩)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ext
    change h + ((Fin.cast (by omega) k).1 + 1) = (h + 1) + k.1
    simp only [Fin.val_cast]
    omega
  have hw_step : ∀ (h : ℕ) (hh : h + 1 < r),
      pi03R0 n (w ⟨h, by omega⟩) = (pi03R0 n (w ⟨h + 1, hh⟩) + 1) % 2 ^ n := by
    intro h hh
    rw [hw_succ h hh]
    have hlam_s : lam (w ⟨h + 1, hh⟩) = lam (x ⟨h + 1, hh⟩) := hw_lam ⟨h + 1, hh⟩
    have hmu_s : mu (w ⟨h + 1, hh⟩) = mu x_last := hw_mu ⟨h + 1, hh⟩
    have hs₀_lt : s₀ h < mu (w ⟨h + 1, hh⟩) := by
      rw [hmu_s]
      have hle_sup : s₀ h ≤ (Finset.range r).sup s₀ :=
        Finset.le_sup (f := s₀) (Finset.mem_range.2 (by omega))
      have hlam_le_mu : lam x_last ≤ mu x_last := lam_le_mu hap_last.pos_right
      exact lt_of_le_of_lt hle_sup (lt_of_lt_of_le hlam_last hlam_le_mu)
    have hreq_eq : pi03Request3 n (mu (x ⟨h, by omega⟩))
        (lam (w ⟨h + 1, hh⟩)) (mu (w ⟨h + 1, hh⟩)) = x ⟨h, by omega⟩ := by
      rw [hlam_s]
      exact hs₀ h hh (mu (w ⟨h + 1, hh⟩)) hs₀_lt
    have hmu_lt_lam : mu (x ⟨h, by omega⟩) < lam (w ⟨h + 1, hh⟩) := by
      rw [hlam_s]
      have hlt_fin : (⟨h, by omega⟩ : Fin r) < ⟨h + 1, hh⟩ := by
        change h < h + 1
        omega
      exact (hap ⟨h, by omega⟩ ⟨h + 1, hh⟩ hlt_fin).mu_lt_lam
    rw [← hreq_eq]
    exact pi03R0_step hn_pos hmu_lt_lam
  have hw_add_step : ∀ (d h : ℕ) (hd : h + d < r),
      pi03R0 n (w ⟨h, by omega⟩) = (pi03R0 n (w ⟨h + d, hd⟩) + d) % 2 ^ n := by
    intro d
    induction d with
    | zero =>
      intro h hd
      simp [Nat.mod_eq_of_lt (pi03R0_lt n (w ⟨h, hd⟩))]
    | succ d ih =>
      intro h hd
      rw [hw_step h (by omega), ih (h + 1) (by omega), Nat.mod_add_mod]
      have hidx : (⟨h + 1 + d, by omega⟩ : Fin r) = ⟨h + (d + 1), hd⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      congr 1
  have hmod_ne : ∀ {a d : ℕ}, a < 2 ^ n → 0 < d → d < 2 ^ n → (a + d) % 2 ^ n ≠ a := by
    intro a d ha hd0 hd_lt hcontra
    by_cases hsum : a + d < 2 ^ n
    · rw [Nat.mod_eq_of_lt hsum] at hcontra
      omega
    · have hsub : a + d - 2 ^ n < 2 ^ n := by omega
      have hmod : (a + d) % 2 ^ n = a + d - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      rw [hmod] at hcontra
      omega
  refine ⟨w, hw_fs, fun j₁ j₂ hne heqR ↦ ?_⟩
  rw [pi03R_injOn_iff] at heqR
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have heq := hw_add_step (j₂.1 - j₁.1) j₁.1 (by omega)
    have hj₁ : (⟨j₁.1, j₁.2⟩ : Fin r) = j₁ := Fin.ext rfl
    have hj₂ : (⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ : Fin r) = j₂ :=
      Fin.ext (by dsimp only; omega)
    rw [hj₁, hj₂, heqR] at heq
    exact hmod_ne (pi03R0_lt n (w j₂)) (by omega) (by omega) heq.symm
  · have heq := hw_add_step (j₁.1 - j₂.1) j₂.1 (by omega)
    have hj₂ : (⟨j₂.1, j₂.2⟩ : Fin r) = j₂ := Fin.ext rfl
    have hj₁ : (⟨j₂.1 + (j₁.1 - j₂.1), by omega⟩ : Fin r) = j₁ :=
      Fin.ext (by dsimp only; omega)
    rw [hj₂, hj₁, ← heqR] at heq
    exact hmod_ne (pi03R0_lt n (w j₁)) (by omega) (by omega) heq.symm

/-! ### Lemma 3.9: hitting `B^n ∩ A_i` by `pi03R n w` -/

/-- **Lemma 3.9**: for every infinite $\Pi^0_3$ set `pi03Set i` with weak
apartness, there exist `n`, `x ∈ (bitBlock n : Set ℕ) ∩ pi03Set i`, and
`w ∈ {y ∈ pi03Set i | BinaryApart x y}.finiteSums` (so in particular `w ∈ (pi03Set i).finiteSums`
and `n < lam w`) such that `pi03R n w = x`. -/
theorem lem_final4 {i : ℕ} (hinf : (pi03Set i).Infinite) (hw : HasWeakApartness (pi03Set i)) :
    ∃ n x w : ℕ,
      x ∈ (bitBlock n : Set ℕ) ∩ pi03Set i ∧
      w ∈ {y ∈ pi03Set i | BinaryApart x y}.finiteSums ∧
      w ∈ (pi03Set i).finiteSums ∧
      n < lam w ∧
      pi03R n w = x := by
  obtain ⟨n, hI⟩ := lem_lim2 i hinf
  obtain ⟨_, _, hn_pos, x, hx_blk, hx_set⟩ := pi03ChoiceLim_eq_coe_imp hI
  have hr : 1 < 2 ^ n := Nat.one_lt_two_pow hn_pos.ne'
  obtain ⟨w, hw_fs, hw_ne⟩ := lem_final3 hinf hw hI hr le_rfl
  let f : Fin (2 ^ n) → bitBlock n := fun j ↦ ⟨pi03R n (w j), pi03R_mem_bitBlock n (w j)⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    exact hw_ne j₁ j₂ hne (congrArg Subtype.val heq)
  have hcard : Fintype.card (Fin (2 ^ n)) = Fintype.card (bitBlock n) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_bitBlock]
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, hcard⟩ |>.2
  obtain ⟨j, hj⟩ := hf_surj ⟨x, hx_blk⟩
  have hR_eq : pi03R n (w j) = x := congrArg Subtype.val hj
  obtain ⟨hx_pos, hx_mu⟩ := mem_bitBlock_iff.1 (Finset.mem_coe.1 hx_blk)
  have hsub_apart : {y ∈ pi03Set i | n < lam y} ⊆ {y ∈ pi03Set i | BinaryApart x y} := by
    intro y ⟨hyA, hy_lam⟩
    refine ⟨hyA, binaryApart_iff.2 ⟨hx_pos, pos_of_lt_lam hy_lam, ?_⟩⟩
    rw [hx_mu]
    exact hy_lam
  have hw_apart : w j ∈ {y ∈ pi03Set i | BinaryApart x y}.finiteSums :=
    Set.finiteSums_mono hsub_apart (hw_fs j)
  have hw_A : w j ∈ (pi03Set i).finiteSums :=
    Set.finiteSums_mono (Set.sep_subset _ _) (hw_fs j)
  have hw_lam : n < lam (w j) := by
    obtain ⟨F, hF, ⟨a, ha⟩, hsum⟩ := Set.mem_finiteSums_iff.1 (hw_fs j)
    have ha_lam : n < lam a := (hF ha).2
    have hw_pos : 0 < w j := by
      rw [← hsum]
      exact lt_of_lt_of_le (pos_of_lt_lam ha_lam)
        (Finset.single_le_sum (f := fun z : ℕ ↦ z) (fun _ _ ↦ Nat.zero_le _) ha)
    have hdvd : 2 ^ (n + 1) ∣ w j := by
      rw [← hsum]
      exact Finset.dvd_sum fun y hy ↦ two_pow_succ_dvd_of_lt_lam (hF hy).2
    exact (lt_lam_iff_dvd hw_pos).2 hdvd
  exact ⟨n, x, w j, ⟨hx_blk, hx_set⟩, hw_apart, hw_A, hw_lam, hR_eq⟩

/-! ### Theorem 3.10: binary-apart closure, erratum counterexample, and
$\Pi^0_3$ unsolvability -/

/-- If `x ∈ A` and `w` is a finite sum of elements of `A` that are binary apart from `x`, then
`w + x ∈ A.finiteSums`. -/
theorem add_mem_finiteSums_of_finiteSums_binaryApart {A : Set ℕ} {x w : ℕ} (hx : x ∈ A)
    (hw : w ∈ {y ∈ A | BinaryApart x y}.finiteSums) : w + x ∈ A.finiteSums := by
  obtain ⟨F, hFA, _, rfl⟩ := Set.mem_finiteSums_iff.1 hw
  have hx_not : x ∉ F := fun hxF ↦ (hFA hxF).2.ne rfl
  refine Set.mem_finiteSums_iff.2 ⟨insert x F, ?_, Finset.insert_nonempty x F, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hyF
    · exact hx
    · exact (hFA hyF).1
  · rw [Finset.sum_insert hx_not, add_comm]

/-- Counterexample showing that the inference `x ∈ A ∧ w ∈ FS(A) ∧ mu x < lam w → w + x ∈ FS(A)`
claimed in the proof of Theorem 3.10 (`mypaper_test.tex:726`) is false in general, even for
computable (hence $\Pi^0_3$) infinite sets with weak apartness: on
`A = {3, 5} ∪ {2 ^ (4 * (k + 1)) | k : ℕ}`, `3 ∈ A`, `8 ∈ A.finiteSums`, and `mu 3 < lam 8`, yet
`8 + 3 ∉ A.finiteSums`. -/
theorem thm_c2s3_main1_step_counterexample :
    let A : Set ℕ := {3, 5} ∪ {x : ℕ | ∃ k : ℕ, x = 2 ^ (4 * (k + 1))}
    A.Infinite ∧
      TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) ∧
      HasWeakApartness A ∧
      3 ∈ A ∧
      8 ∈ A.finiteSums ∧
      mu 3 < lam 8 ∧
      8 + 3 ∉ A.finiteSums := by
  intro A
  have hmem_iff : ∀ x : ℕ, x ∈ A ↔ x = 3 ∨ x = 5 ∨ ∃ k : ℕ, x = 2 ^ (4 * (k + 1)) := by
    intro x
    simp only [A, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      or_assoc]
  have hA_inf : A.Infinite := by
    let g : ℕ → ℕ := fun k ↦ 2 ^ (4 * (k + 1))
    have hg_strict : StrictMono g := fun k₁ k₂ hlt ↦
      Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hsub : Set.range g ⊆ A := fun x ⟨k, hk⟩ ↦ (hmem_iff x).2 (Or.inr (Or.inr ⟨k, hk.symm⟩))
    exact (Set.infinite_range_of_injective hg_strict.injective).mono hsub
  have hA_pi3 : TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) := by
    let b : ℕ → Bool := fun x ↦
      decide (x = 3) || decide (x = 5) ||
        (List.range (x + 1)).any fun k ↦ decide (x = 2 ^ (4 * (k + 1)))
    have hb3 : Primrec fun x : ℕ ↦ decide (x = 3) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 3)).decide
    have hb5 : Primrec fun x : ℕ ↦ decide (x = 5) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 5)).decide
    have hf : Primrec fun k : ℕ ↦ 2 ^ (4 * (k + 1)) :=
      Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const 4) Primrec.succ)
    have hbpow : Primrec fun x : ℕ ↦
        (List.range (x + 1)).any fun k ↦ decide (x = 2 ^ (4 * (k + 1))) :=
      primrec_any_eq_of_primrec hf
    have hb : Computable b := (Primrec.or.comp (Primrec.or.comp hb3 hb5) hbpow).to_comp
    refine isPi_three_of_computable_bool b hb fun x ↦ ?_
    simp only [b, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, hmem_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨k, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
    · rintro (rfl | rfl | ⟨k, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · have hpow : 4 * (k + 1) < 2 ^ (4 * (k + 1)) := Nat.lt_two_pow_self
        exact Or.inr ⟨k, by omega, rfl⟩
  have hmu3 : mu 3 = 1 := (mu_eq_iff (by decide : 0 < 3)).2 (by decide)
  have hmu5 : mu 5 = 2 := (mu_eq_iff (by decide : 0 < 5)).2 (by decide)
  have hlam3 : lam 3 = 0 := (lam_eq_iff (by decide : 0 < 3)).2 ⟨by decide, by decide⟩
  have hlam5 : lam 5 = 0 := (lam_eq_iff (by decide : 0 < 5)).2 ⟨by decide, by decide⟩
  have hA_weak : HasWeakApartness A := by
    rw [hasWeakApartness_iff]
    refine ⟨fun m x hx y hy ↦ ?_, fun l ↦ ?_⟩
    · have hxm : mu x = m := (mem_bitBlock_iff.1 hx.1).2
      have hym : mu y = m := (mem_bitBlock_iff.1 hy.1).2
      rcases (hmem_iff x).1 hx.2 with rfl | rfl | ⟨k₁, rfl⟩ <;>
        rcases (hmem_iff y).1 hy.2 with rfl | rfl | ⟨k₂, rfl⟩
      · rfl
      · omega
      · rw [mu_two_pow] at hym; omega
      · omega
      · rfl
      · rw [mu_two_pow] at hym; omega
      · rw [mu_two_pow] at hxm; omega
      · rw [mu_two_pow] at hxm; omega
      · rw [mu_two_pow] at hxm hym
        have hk : k₁ = k₂ := by omega
        subst hk
        rfl
    · by_cases hl0 : l = 0
      · subst hl0
        have hsub : {x ∈ A | 0 < x ∧ lam x = 0} ⊆ ({3, 5} : Set ℕ) := by
          intro x ⟨hxA, _, hxl⟩
          rcases (hmem_iff x).1 hxA with rfl | rfl | ⟨k, rfl⟩
          · simp
          · simp
          · rw [lam_two_pow] at hxl
            omega
        have hpair : ({3, 5} : Set ℕ).encard = 2 := Set.encard_pair (by decide)
        exact (Set.encard_le_encard hsub).trans (le_of_eq hpair)
      · have hsub : {x ∈ A | 0 < x ∧ lam x = l}.Subsingleton := by
          intro x ⟨hxA, _, hxl⟩ y ⟨hyA, _, hyl⟩
          rcases (hmem_iff x).1 hxA with rfl | rfl | ⟨k₁, rfl⟩
          · exact absurd (hxl.symm.trans hlam3) hl0
          · exact absurd (hxl.symm.trans hlam5) hl0
          · rcases (hmem_iff y).1 hyA with rfl | rfl | ⟨k₂, rfl⟩
            · exact absurd (hyl.symm.trans hlam3) hl0
            · exact absurd (hyl.symm.trans hlam5) hl0
            · rw [lam_two_pow] at hxl hyl
              have hk : k₁ = k₂ := by omega
              subst hk
              rfl
        exact (Set.encard_le_one_iff_subsingleton.2 hsub).trans (by decide)
  have h3 : 3 ∈ A := (hmem_iff 3).2 (Or.inl rfl)
  have h5 : 5 ∈ A := (hmem_iff 5).2 (Or.inr (Or.inl rfl))
  have h8 : 8 ∈ A.finiteSums := Set.add_mem_finiteSums h3 h5 (by decide)
  have hmu_lt_lam : mu 3 < lam 8 := by
    have hlam8 : lam 8 = 3 := by
      change lam (2 ^ 3) = 3
      exact lam_two_pow 3
    omega
  have hnot11 : 8 + 3 ∉ A.finiteSums := by
    intro hmem
    obtain ⟨F, hFA, _, hsum⟩ := Set.mem_finiteSums_iff.1 hmem
    have hsub : F ⊆ ({3, 5} : Finset ℕ) := by
      intro y hy
      have hy_le : y ≤ 11 := by
        have hle := Finset.single_le_sum (f := fun z : ℕ ↦ z) (fun _ _ ↦ Nat.zero_le _) hy
        rw [hsum] at hle
        omega
      rcases (hmem_iff y).1 (hFA hy) with rfl | rfl | ⟨k, rfl⟩
      · simp
      · simp
      · have hge16 : 16 ≤ 2 ^ (4 * (k + 1)) := by
          calc
            16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ (4 * (k + 1)) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        omega
    have hle_sum : ∑ y ∈ F, y ≤ ∑ y ∈ ({3, 5} : Finset ℕ), y :=
      Finset.sum_le_sum_of_subset hsub
    have hsum35 : ∑ y ∈ ({3, 5} : Finset ℕ), y = 8 := by decide
    omega
  exact ⟨hA_inf, hA_pi3, hA_weak, h3, h8, hmu_lt_lam, hnot11⟩

/-- **Theorem 3.10** on the enumeration `pi03Set`: no infinite
$\Pi^0_3$ set `pi03Set i` with weak apartness is a Hindman solution for `pi03Coloring`. -/
theorem thm_c2s3_main1 (i : ℕ) (hinf : (pi03Set i).Infinite)
    (hw : HasWeakApartness (pi03Set i)) :
    ¬ Combinatorics.IsHindmanSolution pi03Coloring (pi03Set i) := by
  obtain ⟨n, x, w, ⟨_, hx_set⟩, hw_apart, hw_fs, hn_lam, hR_eq⟩ := lem_final4 hinf hw
  have hwx_fs : w + x ∈ (pi03Set i).finiteSums :=
    add_mem_finiteSums_of_finiteSums_binaryApart hx_set hw_apart
  have hne : pi03Coloring w ≠ pi03Coloring (w + x) := by
    rw [← hR_eq]
    exact pi03Coloring_ne_add hn_lam
  exact Combinatorics.not_isHindmanSolution_of_ne hw_fs hwx_fs hne

/-- **$\Pi^0_3$ unsolvability of Hindman's theorem with weak apartness** (Theorem 3.10 of
`arXiv:2206.06859v1`): there exists a computable two-coloring `c : ℕ → Fin 2` (witnessed by
`pi03Coloring`) such that no $\Pi^0_3$ set with weak apartness is a Hindman solution for `c`. -/
theorem pi03_weakApartness_unsolvability :
    ∃ c : ℕ → Fin 2, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) →
        HasWeakApartness A → ¬ Combinatorics.IsHindmanSolution c A := by
  refine ⟨pi03Coloring, computable_pi03Coloring, fun A hPi hw hsol ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_eq_pi03Set hPi
  exact thm_c2s3_main1 i hsol.infinite hw hsol

end Papers.arxiv_2206_06859
