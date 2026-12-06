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

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2206_06859.Defs
public import Papers.arxiv_2206_06859.Pi03Approximations

import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise

/-!
# Priority Index Guessing and Request Stabilization for $\Pi^0_3$ Sets

This module formalizes the dyadic-block guessing functions, the finite-injury priority choice
function $I(n, y, k, s)$, the three-variable request family $Q_n(y, k, s)$, and the iterated-limit
verification for $\Pi^0_3$ sets with weak apartness from Section 3 of Yuke Liao's paper
(`arXiv:2206.06859v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `pi03BlockMin` and `pi03BlockGuess` formalize the primitive-recursive block minimum
  $B(i, n, y, s) = \min_{x \in B^n} F(i, x, y, s)$ and minimal-index argmin guess $x(i, n, y, s)$
  on $B^n$, together with single-set convergence (`lem_single`) and the dichotomy between
  eventual stabilization and divergence (`lem_pi03BlockMin`).
- `pi03ChoiceOpt`, `pi03Choice`, and `pi03Request3` formalize the recursive priority index
  $I(n, y, k, s) \in \mathbb{N} \cup \{\infty\}$ and the guarded block request
  $Q_n(y, k, s) \in B^y$, establishing primitive recursiveness and total computability in
  $(n, y, k, s)$.
- `pi03Z`, `pi03H`, `pi03ChoiceLim`, `lem_lim1`, and `lem_lim2` prove existence and explicit set
  characterization of the triple limit $I(n) = \lim_y \lim_k \lim_s I(n, y, k, s)$ and prove that
  every infinite $\Pi^0_3$ set $A_i$ is eventually selected at some block $n$.
- `lem_final1_counterexample_finite` and `lem_final1` exhibit a finite-set counterexample at
  $A_0 = \{2\}$ when infinitude is omitted and prove the binary-apart request-stabilization chain
  theorem for every infinite $\Pi^0_3$ set $A_i$ with weak apartness.

## Main declarations

- `Papers.arxiv_2206_06859.pi03BlockMin`,
  `Papers.arxiv_2206_06859.primrec_pi03BlockMin`,
  `Papers.arxiv_2206_06859.computable_pi03BlockMin`,
  `Papers.arxiv_2206_06859.pi03BlockGuess`,
  `Papers.arxiv_2206_06859.primrec_pi03BlockGuess`,
  `Papers.arxiv_2206_06859.computable_pi03BlockGuess`: primitive-recursive block minimum
  $B(i, n, y, s)$ and argmin element guess $x(i, n, y, s)$ on $B^n$.
- `Papers.arxiv_2206_06859.lem_single`,
  `Papers.arxiv_2206_06859.lem_pi03BlockMin`: uniqueness and double-limit convergence of
  $x(i, n, y, s)$ under weak apartness, and stage-limit finiteness/divergence dichotomy for
  $B(i, n, y, s)$.
- `Papers.arxiv_2206_06859.pi03ChoiceOpt`,
  `Papers.arxiv_2206_06859.pi03Choice`,
  `Papers.arxiv_2206_06859.pi03Request3`,
  `Papers.arxiv_2206_06859.pi03Request3_mem_bitBlock`,
  `Papers.arxiv_2206_06859.primrec_pi03Request3`,
  `Papers.arxiv_2206_06859.computable_pi03Request3`: priority index $I(n, y, k, s)$ and
  three-variable request function $Q_n(y, k, s) \in B^y$.
- `Papers.arxiv_2206_06859.pi03Z`,
  `Papers.arxiv_2206_06859.pi03H`,
  `Papers.arxiv_2206_06859.pi03ChoiceLim`,
  `Papers.arxiv_2206_06859.pi03ChoiceLim_eq_coe_imp`,
  `Papers.arxiv_2206_06859.lem_lim1`,
  `Papers.arxiv_2206_06859.lem_lim2`: triple-limit convergence of $I(n, y, k, s)$ to
  $\min((Z(n) \setminus H(n)) \cup \{\infty\})$ and eventual selection of every infinite $A_i$.
- `Papers.arxiv_2206_06859.lem_final1_counterexample_finite`,
  `Papers.arxiv_2206_06859.lem_final1`: finite-set counterexample and repaired binary-apart
  request-chain stabilization theorem.

## Source correspondence

- Block guess $x(i, n, y, s)$ and Lemma 3.3 (`\label{lem:single}`, `mypaper_test.tex:527–547`,
  `arXiv:2206.06859v1`): `pi03BlockGuess`, `lem_single`.
- Block minimum $B(i, n, y, s)$ and Lemma 3.4 (`mypaper_test.tex:551–561`,
  `arXiv:2206.06859v1`): `pi03BlockMin`, `lem_pi03BlockMin`.
- Section 3 priority construction (`mypaper_test.tex:565–589`, `arXiv:2206.06859v1`):
  `pi03ChoiceOpt`, `pi03Choice`, `pi03Request3`, `pi03Request3_mem_bitBlock`,
  `primrec_pi03Request3`, `computable_pi03Request3`.
- Lemmas 3.5 and 3.6 (`\label{lem:lim1}`, `\label{lem:lim2}`, `mypaper_test.tex:606–656`,
  `arXiv:2206.06859v1`): `pi03Z`, `pi03H`, `pi03ChoiceLim`, `pi03ChoiceLim_eq_coe_imp`,
  `lem_lim1`, `lem_lim2`.
- Lemma 3.7 (`\label{lem:final1}`, `mypaper_test.tex:662–681`, `arXiv:2206.06859v1`):
  `lem_final1_counterexample_finite`, `lem_final1`.

## Formalization Notes

- In Lemma 3.7 (`\label{lem:final1}`, `mypaper_test.tex:662–668`, `arXiv:2206.06859v1`), the
  printed statement assumes only that $A_i$ is a $\Pi^0_3$ set with weak apartness and $I(n) = i$,
  omitting the hypothesis that $A_i$ is infinite (which is explicitly included in the immediately
  following Lemma 3.8, `mypaper_test.tex:683–684`). Without infinitude of
  $A_i$, a finite set such as $A_0 = \{2\}$ (`pi03Set 0`) satisfies weak apartness and $I(1) = 0$,
  yet admits no binary-apart pair $x_1 \ll x_2$ in $A_0$ for $r = 2$ and $Y = 0$
  (`lem_final1_counterexample_finite`). Adding `(pi03Set i).Infinite` restores the theorem in full
  (`lem_final1`).
-/

public section

namespace Papers.arxiv_2206_06859

/-! ### Block guessing functions $B(i, n, y, s)$ and $x(i, n, y, s)$ -/

/-- Minimum value $B(i, n, y, s) = \min_{x \in B^n} F(i, x, y, s)$ of `pi03Approx` across the
dyadic block `bitBlock n`. -/
def pi03BlockMin (i n y s : ℕ) : ℕ :=
  (bitBlock n).inf' (nonempty_bitBlock n) fun x ↦ pi03Approx i x y s

/-- Unfolding identity for `pi03BlockMin`. -/
theorem pi03BlockMin_def (i n y s : ℕ) :
    pi03BlockMin i n y s = (bitBlock n).inf' (nonempty_bitBlock n) fun x ↦ pi03Approx i x y s := by
  rfl

/-- `pi03BlockMin i n y s` bounds `pi03Approx i x y s` from below on `bitBlock n`. -/
theorem pi03BlockMin_le {i n y s x : ℕ} (hx : x ∈ bitBlock n) :
    pi03BlockMin i n y s ≤ pi03Approx i x y s :=
  Finset.inf'_le (fun z ↦ pi03Approx i z y s) hx

/-- Lower-bound characterization of `pi03BlockMin`. -/
theorem le_pi03BlockMin_iff {i n y s B : ℕ} :
    B ≤ pi03BlockMin i n y s ↔ ∀ x ∈ bitBlock n, B ≤ pi03Approx i x y s :=
  Finset.le_inf'_iff (nonempty_bitBlock n) (fun x ↦ pi03Approx i x y s)

/-- Some element `x ∈ bitBlock n` attains `pi03Approx i x y s = pi03BlockMin i n y s`. -/
theorem exists_mem_bitBlock_pi03Approx_eq_pi03BlockMin (i n y s : ℕ) :
    ∃ x ∈ bitBlock n, pi03Approx i x y s = pi03BlockMin i n y s := by
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' (nonempty_bitBlock n)
    (fun z ↦ pi03Approx i z y s)
  exact ⟨x, hx, heq.symm⟩

/-- `pi03BlockMin i n y s` is non-decreasing in `y`. -/
theorem pi03BlockMin_mono_y {i n y₁ y₂ s : ℕ} (hy : y₁ ≤ y₂) :
    pi03BlockMin i n y₁ s ≤ pi03BlockMin i n y₂ s :=
  le_pi03BlockMin_iff.2 fun _ hx ↦ (pi03BlockMin_le hx).trans (pi03Approx_mono_y hy)

/-- `pi03BlockMin i n y s` is non-decreasing in the stage `s`. -/
theorem pi03BlockMin_mono_s {i n y s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    pi03BlockMin i n y s₁ ≤ pi03BlockMin i n y s₂ :=
  le_pi03BlockMin_iff.2 fun _ hx ↦ (pi03BlockMin_le hx).trans (pi03Approx_mono_s hs)

/-- The subset of `bitBlock n` attaining `pi03BlockMin i n y s` is nonempty. -/
theorem nonempty_bitBlock_pi03BlockMin (i n y s : ℕ) :
    ((bitBlock n).filter fun x ↦ pi03Approx i x y s = pi03BlockMin i n y s).Nonempty := by
  obtain ⟨x, hx, heq⟩ := exists_mem_bitBlock_pi03Approx_eq_pi03BlockMin i n y s
  exact ⟨x, Finset.mem_filter.2 ⟨hx, heq⟩⟩

/-- Minimal-element block guess $x(i, n, y, s) \in B^n$ minimizing $F(i, x, y, s)$ over
$x \in B^n$. -/
def pi03BlockGuess (i n y s : ℕ) : ℕ :=
  ((bitBlock n).filter fun x ↦ pi03Approx i x y s = pi03BlockMin i n y s).min'
    (nonempty_bitBlock_pi03BlockMin i n y s)

/-- Unfolding identity for `pi03BlockGuess`. -/
theorem pi03BlockGuess_def (i n y s : ℕ) :
    pi03BlockGuess i n y s =
      ((bitBlock n).filter fun x ↦ pi03Approx i x y s = pi03BlockMin i n y s).min'
        (nonempty_bitBlock_pi03BlockMin i n y s) := by
  rfl

/-- `pi03BlockGuess i n y s` always belongs to `bitBlock n`. -/
theorem pi03BlockGuess_mem_bitBlock (i n y s : ℕ) :
    pi03BlockGuess i n y s ∈ bitBlock n :=
  (Finset.mem_filter.1 (Finset.min'_mem _ (nonempty_bitBlock_pi03BlockMin i n y s))).1

/-- `pi03BlockGuess i n y s` attains the minimum value `pi03BlockMin i n y s` on `bitBlock n`. -/
theorem pi03Approx_pi03BlockGuess (i n y s : ℕ) :
    pi03Approx i (pi03BlockGuess i n y s) y s = pi03BlockMin i n y s :=
  (Finset.mem_filter.1 (Finset.min'_mem _ (nonempty_bitBlock_pi03BlockMin i n y s))).2

/-- `pi03BlockGuess i n y s` is the smallest `x ∈ bitBlock n` minimizing `pi03Approx i x y s` across
`bitBlock n`. -/
theorem pi03BlockGuess_le_of_minimal {i n y s x : ℕ} (hx : x ∈ bitBlock n)
    (hmin : ∀ x' ∈ bitBlock n, pi03Approx i x y s ≤ pi03Approx i x' y s) :
    pi03BlockGuess i n y s ≤ x := by
  have heq : pi03Approx i x y s = pi03BlockMin i n y s :=
    le_antisymm (le_pi03BlockMin_iff.2 hmin) (pi03BlockMin_le hx)
  exact Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx, heq⟩)

private def bitBlockList (n : ℕ) : List ℕ :=
  (List.range (2 ^ n)).map fun d ↦ 2 ^ n + d

private theorem mem_bitBlockList_iff {n x : ℕ} :
    x ∈ bitBlockList n ↔ x ∈ bitBlock n := by
  simp only [bitBlockList, List.mem_map, List.mem_range, mem_bitBlock_iff_Ico]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [pow_succ]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨x - 2 ^ n, ?_, by omega⟩
    rw [pow_succ] at h2
    omega

private theorem primrec_two_pow : Primrec fun n : ℕ ↦ 2 ^ n :=
  Primrec.nat_pow.comp (Primrec.const 2) Primrec.id

private theorem primrec_bitBlockList : Primrec bitBlockList :=
  Primrec.list_map (Primrec.list_range.comp primrec_two_pow)
    (Primrec.nat_add.comp (primrec_two_pow.comp Primrec.fst) Primrec.snd).to₂

private theorem primrec_foldl_min : Primrec₂ fun (l : List ℕ) (init : ℕ) ↦ l.foldl min init :=
  Primrec₂.mk <|
    (Primrec.list_foldl Primrec.fst Primrec.snd
      (h := fun (_ : List ℕ × ℕ) (sb : ℕ × ℕ) ↦ min sb.1 sb.2)
      ((Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂)).of_eq fun _ ↦ rfl

private theorem le_foldl_min_iff (l : List ℕ) (init a : ℕ) :
    a ≤ l.foldl min init ↔ a ≤ init ∧ ∀ z ∈ l, a ≤ z := by
  induction l generalizing init with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- `pi03BlockMin` is primitive recursive in `(i, n, y, s)`. -/
theorem primrec_pi03BlockMin :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03BlockMin p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hi : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 := Primrec.fst
  have hn : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hinit : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      pi03Approx p.1 (2 ^ p.2.1) p.2.2.1 p.2.2.2 :=
    primrec_pi03Approx.comp (hi.pair ((primrec_two_pow.comp hn).pair (hy.pair hs)))
  have hvals : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      (bitBlockList p.2.1).map fun x ↦ pi03Approx p.1 x p.2.2.1 p.2.2.2 :=
    Primrec.list_map (primrec_bitBlockList.comp hn) <|
      Primrec₂.mk <|
        primrec_pi03Approx.comp <|
          (hi.comp Primrec.fst).pair
            (Primrec.snd.pair ((hy.comp Primrec.fst).pair (hs.comp Primrec.fst)))
  refine (primrec_foldl_min.comp hvals hinit).of_eq fun ⟨i, n, y, s⟩ ↦ ?_
  dsimp only
  apply le_antisymm
  · rw [le_pi03BlockMin_iff]
    intro x hx
    have hself := (le_foldl_min_iff
      ((bitBlockList n).map fun z ↦ pi03Approx i z y s)
      (pi03Approx i (2 ^ n) y s) _).1 le_rfl
    exact hself.2 (pi03Approx i x y s) (List.mem_map_of_mem (mem_bitBlockList_iff.2 hx))
  · rw [le_foldl_min_iff]
    refine ⟨pi03BlockMin_le (two_pow_mem_bitBlock n), ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact pi03BlockMin_le (mem_bitBlockList_iff.1 hx)

/-- `pi03BlockMin` is total computable in `(i, n, y, s)`. -/
theorem computable_pi03BlockMin :
    Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03BlockMin p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_pi03BlockMin.to_comp

/-- `pi03BlockGuess` is primitive recursive in `(i, n, y, s)`. -/
theorem primrec_pi03BlockGuess :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03BlockGuess p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hi : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 := Primrec.fst
  have hn : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have htop : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ 2 ^ (p.2.1 + 1) :=
    primrec_two_pow.comp (Primrec.succ.comp hn)
  have hcand : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      if pi03Approx q.1.1 q.2 q.1.2.2.1 q.1.2.2.2 =
          pi03BlockMin q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2
      then q.2 else 2 ^ (q.1.2.1 + 1) := by
    have hF : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
        pi03Approx q.1.1 q.2 q.1.2.2.1 q.1.2.2.2 :=
      primrec_pi03Approx.comp <|
        (hi.comp Primrec.fst).pair
          (Primrec.snd.pair ((hy.comp Primrec.fst).pair (hs.comp Primrec.fst)))
    have hB : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
        pi03BlockMin q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 :=
      primrec_pi03BlockMin.comp Primrec.fst
    exact Primrec.ite (PrimrecRel.comp Primrec.eq hF hB) Primrec.snd (htop.comp Primrec.fst)
  have hlist : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      (bitBlockList p.2.1).map fun x ↦
        if pi03Approx p.1 x p.2.2.1 p.2.2.2 = pi03BlockMin p.1 p.2.1 p.2.2.1 p.2.2.2
        then x else 2 ^ (p.2.1 + 1) :=
    Primrec.list_map (primrec_bitBlockList.comp hn) (Primrec₂.mk hcand)
  refine (primrec_foldl_min.comp hlist htop).of_eq fun ⟨i, n, y, s⟩ ↦ ?_
  dsimp only
  let f : ℕ → ℕ := fun x ↦
    if pi03Approx i x y s = pi03BlockMin i n y s then x else 2 ^ (n + 1)
  change ((bitBlockList n).map f).foldl min (2 ^ (n + 1)) = pi03BlockGuess i n y s
  let g₀ := pi03BlockGuess i n y s
  have hg₀_blk : g₀ ∈ bitBlock n := pi03BlockGuess_mem_bitBlock i n y s
  have hg₀_lt : g₀ < 2 ^ (n + 1) := (mem_bitBlock_iff_Ico.1 hg₀_blk).2
  have hg₀_eq : pi03Approx i g₀ y s = pi03BlockMin i n y s := pi03Approx_pi03BlockGuess i n y s
  apply le_antisymm
  · have hself := (le_foldl_min_iff ((bitBlockList n).map f) (2 ^ (n + 1)) _).1 le_rfl
    have hmem : f g₀ ∈ (bitBlockList n).map f :=
      List.mem_map_of_mem (mem_bitBlockList_iff.2 hg₀_blk)
    have hfg₀ : f g₀ = g₀ := ite_eq_left_iff.mpr fun h ↦ absurd hg₀_eq h
    have hle_fg₀ := hself.2 (f g₀) hmem
    rwa [hfg₀] at hle_fg₀
  · rw [le_foldl_min_iff]
    refine ⟨Nat.le_of_lt hg₀_lt, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have hx_blk : x ∈ bitBlock n := mem_bitBlockList_iff.1 hx
    dsimp only [f]
    split_ifs with hmin
    · exact Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx_blk, hmin⟩)
    · exact Nat.le_of_lt hg₀_lt

/-- `pi03BlockGuess` is total computable in `(i, n, y, s)`. -/
theorem computable_pi03BlockGuess :
    Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03BlockGuess p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_pi03BlockGuess.to_comp

/-! ### Guessing a single set and block-minimum dichotomy -/

/-- If `pi03Set i` has weak apartness and `x₀ ∈ (bitBlock n : Set ℕ) ∩ pi03Set i`, then `x₀` is
the unique element of `(bitBlock n : Set ℕ) ∩ pi03Set i`, and for all sufficiently large `y` and
all sufficiently large stages `s` (depending on `y`), `pi03BlockGuess i n y s = x₀`. -/
theorem lem_single {i n x₀ : ℕ} (hw : HasWeakApartness (pi03Set i))
    (hx₀ : x₀ ∈ (bitBlock n : Set ℕ) ∩ pi03Set i) :
    (bitBlock n : Set ℕ) ∩ pi03Set i = {x₀} ∧
      ∃ y₀ : ℕ, ∀ y > y₀, ∃ s_y : ℕ, ∀ s > s_y, pi03BlockGuess i n y s = x₀ := by
  have huniq : (bitBlock n : Set ℕ) ∩ pi03Set i = {x₀} := by
    ext z
    rw [Set.mem_singleton_iff]
    exact ⟨fun hz ↦ (hasWeakApartness_iff.1 hw).1 n hz hx₀, fun h ↦ h ▸ hx₀⟩
  refine ⟨huniq, ?_⟩
  classical
  let D : Finset ℕ := (bitBlock n).erase x₀
  have hnotMem : ∀ x ∈ D, x ∉ pi03Set i := by
    intro x hx hxA
    have hx_blk : x ∈ (bitBlock n : Set ℕ) := (Finset.mem_erase.1 hx).2
    have hx_eq : x = x₀ := Set.mem_singleton_iff.1 (huniq ▸ ⟨hx_blk, hxA⟩)
    exact (Finset.mem_erase.1 hx).1 hx_eq
  have hex_y : ∀ x : ℕ, ∃ yx : ℕ, x ∈ D → ∀ y > yx, pi03Limit i x y = ⊤ := by
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨yx, hyx⟩ := notMem_pi03Set_exists_gt (hnotMem x hx)
      exact ⟨yx, fun _ ↦ hyx⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose yx hyx using hex_y
  refine ⟨D.sup yx, fun y hy ↦ ?_⟩
  obtain ⟨ky, s₁, hs₁⟩ :=
    pi03Limit_ne_top_iff_eventually_const.1 (mem_pi03Set_iff.1 hx₀.2 y)
  have hex_s : ∀ x : ℕ, ∃ sx : ℕ, x ∈ D → ∀ s ≥ sx, ky + 1 ≤ pi03Approx i x y s := by
    intro x
    by_cases hx : x ∈ D
    · have hy_gt : yx x < y := lt_of_le_of_lt (Finset.le_sup (f := yx) hx) hy
      have htop : pi03Limit i x y = ⊤ := hyx x hx y hy_gt
      obtain ⟨sx, hsx⟩ := pi03Limit_eq_top_iff.1 htop (ky + 1)
      exact ⟨sx, fun _ ↦ hsx⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose sx hsx using hex_s
  refine ⟨max s₁ (D.sup sx), fun s hs ↦ ?_⟩
  have hs_ge₁ : s₁ ≤ s := (le_max_left _ _).trans (Nat.le_of_lt hs)
  have hx₀_val : pi03Approx i x₀ y s = ky := hs₁ s hs_ge₁
  let g := pi03BlockGuess i n y s
  have hg_blk : g ∈ bitBlock n := pi03BlockGuess_mem_bitBlock i n y s
  have hg_le : pi03Approx i g y s ≤ ky := by
    rw [pi03Approx_pi03BlockGuess, ← hx₀_val]
    exact pi03BlockMin_le hx₀.1
  by_contra hne
  have hgD : g ∈ D := Finset.mem_erase.2 ⟨hne, hg_blk⟩
  have hs_ge_g : sx g ≤ s :=
    (Finset.le_sup (f := sx) hgD).trans ((le_max_right _ _).trans (Nat.le_of_lt hs))
  have hgt : ky + 1 ≤ pi03Approx i g y s := hsx g hgD s hs_ge_g
  omega

/-- Dichotomy for the monotone block minimum `pi03BlockMin i n y s`:
- if `bitBlock n` meets `pi03Set i`, then for every `y : ℕ`, `s ↦ pi03BlockMin i n y s`
  eventually stabilizes to a finite constant;
- if `(bitBlock n : Set ℕ) ∩ pi03Set i = ∅`, then there exists `y₀ : ℕ` such that for every
  `y > y₀`, `pi03BlockMin i n y s` diverges to `+∞` as `s → ∞`. -/
theorem lem_pi03BlockMin (i n : ℕ) :
    (((bitBlock n : Set ℕ) ∩ pi03Set i).Nonempty →
      ∀ y : ℕ, ∃ B : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, pi03BlockMin i n y s = B) ∧
    ((bitBlock n : Set ℕ) ∩ pi03Set i = ∅ →
      ∃ y₀ : ℕ, ∀ y > y₀, ∀ M : ℕ, ∃ s₀ : ℕ, ∀ s > s₀, M < pi03BlockMin i n y s) := by
  constructor
  · rintro ⟨x₀, hx₀_blk, hx₀_set⟩ y
    obtain ⟨K, hK⟩ := pi03Limit_ne_top_iff.1 (mem_pi03Set_iff.1 hx₀_set y)
    have hbdd : BddAbove (Set.range fun s : ℕ ↦ pi03BlockMin i n y s) := by
      refine ⟨K, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact (pi03BlockMin_le hx₀_blk).trans (hK s)
    have hlt : (⨆ s : ℕ, (pi03BlockMin i n y s : ℕ∞)) < ⊤ :=
      ENat.iSup_natCast_lt_top.2 hbdd
    obtain ⟨s₀, hs₀⟩ := ENat.exists_eq_iSup_of_lt_top hlt
    refine ⟨pi03BlockMin i n y s₀, s₀, fun s hs ↦ le_antisymm ?_ (pi03BlockMin_mono_s hs)⟩
    have hle : (pi03BlockMin i n y s : ℕ∞) ≤ (pi03BlockMin i n y s₀ : ℕ∞) := by
      rw [hs₀]
      exact le_iSup (fun t : ℕ ↦ (pi03BlockMin i n y t : ℕ∞)) s
    exact Nat.cast_le.1 hle
  · intro hemp
    classical
    have hex_y : ∀ x : ℕ, ∃ yx : ℕ, x ∈ bitBlock n → ∀ y > yx, pi03Limit i x y = ⊤ := by
      intro x
      by_cases hx : x ∈ bitBlock n
      · have hx_not : x ∉ pi03Set i := fun hxA ↦
          Set.eq_empty_iff_forall_notMem.1 hemp x ⟨hx, hxA⟩
        obtain ⟨yx, hyx⟩ := notMem_pi03Set_exists_gt hx_not
        exact ⟨yx, fun _ ↦ hyx⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose yx hyx using hex_y
    refine ⟨(bitBlock n).sup yx, fun y hy M ↦ ?_⟩
    have hex_s : ∀ x : ℕ, ∃ sx : ℕ, x ∈ bitBlock n → ∀ s ≥ sx, M + 1 ≤ pi03Approx i x y s := by
      intro x
      by_cases hx : x ∈ bitBlock n
      · have hy_gt : yx x < y := lt_of_le_of_lt (Finset.le_sup (f := yx) hx) hy
        obtain ⟨sx, hsx⟩ := pi03Limit_eq_top_iff.1 (hyx x hx y hy_gt) (M + 1)
        exact ⟨sx, fun _ ↦ hsx⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose sx hsx using hex_s
    refine ⟨(bitBlock n).sup sx, fun s hs ↦ ?_⟩
    obtain ⟨x, hx, heq⟩ := exists_mem_bitBlock_pi03Approx_eq_pi03BlockMin i n y s
    have hs_ge : sx x ≤ s := (Finset.le_sup (f := sx) hx).trans (Nat.le_of_lt hs)
    have hle : M + 1 ≤ pi03Approx i x y s := hsx x hx s hs_ge
    omega

/-! ### Priority index $I(n, y, k, s)$ and three-variable request $Q_n(y, k, s)$ -/

/-- Primitive-recursive `Option ℕ`-valued representation of the priority index $I(n, y, k, s)$:
selects the least `i < n` with `pi03BlockMin i n y s < k` not previously chosen at any `m < n`,
or `none` if no such `i` exists. -/
def pi03ChoiceOpt (n y k s : ℕ) : Option ℕ :=
  ((List.range n).filter fun i ↦
    decide (pi03BlockMin i n y s < k) &&
      ((List.range n).attach.all fun m ↦ decide (pi03ChoiceOpt m.1 y k s ≠ some i))).head?
termination_by n
decreasing_by
  exact List.mem_range.1 m.2

private theorem list_all_attach_eq {α : Type*} (l : List α) (f : {x // x ∈ l} → Bool)
    (p : α → Bool) (h : ∀ x, f x = p x.1) :
    l.attach.all f = l.all p := by
  apply Bool.eq_iff_iff.2
  simp [h]

/-- Unfolding equation for `pi03ChoiceOpt`. -/
theorem pi03ChoiceOpt_def (n y k s : ℕ) :
    pi03ChoiceOpt n y k s =
      ((List.range n).filter fun i ↦
        decide (pi03BlockMin i n y s < k) &&
          (List.range n).all fun m ↦
            if _h : m < n then decide (pi03ChoiceOpt m y k s ≠ some i) else true).head? := by
  rw [pi03ChoiceOpt.eq_1]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  congr 1
  exact list_all_attach_eq (List.range n) _ _ fun m ↦ by simp [List.mem_range.1 m.2]

private def pi03ChoiceStep (yks : ℕ × ℕ × ℕ) (hist : List (Option ℕ)) : Option ℕ :=
  ((List.range hist.length).filter fun i ↦
    decide (pi03BlockMin i hist.length yks.1 yks.2.2 < yks.2.1 ∧ some i ∉ hist)).head?

private theorem pi03ChoiceStep_spec (yks : ℕ × ℕ × ℕ) (n : ℕ) :
    pi03ChoiceStep yks ((List.range n).map fun m ↦ pi03ChoiceOpt m yks.1 yks.2.1 yks.2.2) =
      pi03ChoiceOpt n yks.1 yks.2.1 yks.2.2 := by
  rcases yks with ⟨y, k, s⟩
  unfold pi03ChoiceStep
  rw [List.length_map, List.length_range, pi03ChoiceOpt.eq_1]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  rw [list_all_attach_eq (List.range n) _
    (fun m ↦ decide (pi03ChoiceOpt m y k s ≠ some i)) (fun _ ↦ rfl)]
  apply Bool.eq_iff_iff.2
  simp

/-- `pi03ChoiceOpt` is primitive recursive in `(n, y, k, s)`. -/
theorem primrec_pi03ChoiceOpt :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03ChoiceOpt p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hstep : Primrec₂ fun (yks : ℕ × ℕ × ℕ) (hist : List (Option ℕ)) ↦
      some (pi03ChoiceStep yks hist) := by
    have hrel : PrimrecRel fun (i : ℕ) (p : (ℕ × ℕ × ℕ) × List (Option ℕ)) ↦
        pi03BlockMin i p.2.length p.1.1 p.1.2.2 < p.1.2.1 ∧ some i ∉ p.2 := by
      have hB : Primrec fun q : ℕ × ((ℕ × ℕ × ℕ) × List (Option ℕ)) ↦
          pi03BlockMin q.1 q.2.2.length q.2.1.1 q.2.1.2.2 :=
        primrec_pi03BlockMin.comp <|
          Primrec.fst.pair <|
            (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)).pair <|
              ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      have hk : Primrec fun q : ℕ × ((ℕ × ℕ × ℕ) × List (Option ℕ)) ↦ q.2.1.2.1 :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      have hlt : PrimrecPred fun q : ℕ × ((ℕ × ℕ × ℕ) × List (Option ℕ)) ↦
          pi03BlockMin q.1 q.2.2.length q.2.1.1 q.2.1.2.2 < q.2.1.2.1 :=
        PrimrecRel.comp Primrec.nat_lt hB hk
      have hmem_rel : PrimrecRel fun (o : Option ℕ) (q : ℕ × ((ℕ × ℕ × ℕ) × List (Option ℕ))) ↦
          o = some q.1 :=
        Primrec₂.primrecRel <|
          Primrec₂.mk <|
            PrimrecPred.decide <|
              PrimrecRel.comp Primrec.eq Primrec.fst
                (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      have hex_mem : PrimrecPred fun q : ℕ × ((ℕ × ℕ × ℕ) × List (Option ℕ)) ↦
          ∃ o ∈ q.2.2, o = some q.1 :=
        PrimrecRel.comp (PrimrecRel.exists_mem_list hmem_rel)
          (Primrec.snd.comp Primrec.snd) Primrec.id
      have hnotMem : PrimrecPred fun q : ℕ × ((ℕ × ℕ × ℕ) × List (Option ℕ)) ↦
          some q.1 ∉ q.2.2 :=
        hex_mem.not.of_eq fun _ ↦ by simp
      exact Primrec₂.primrecRel (Primrec₂.mk (hlt.and hnotMem).decide)
    have hfilt : Primrec fun p : (ℕ × ℕ × ℕ) × List (Option ℕ) ↦
        (List.range p.2.length).filter fun i ↦
          decide (pi03BlockMin i p.2.length p.1.1 p.1.2.2 < p.1.2.1 ∧ some i ∉ p.2) :=
      (PrimrecRel.listFilter hrel).comp
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id
    exact Primrec₂.mk (Primrec.option_some.comp (Primrec.list_head?.comp hfilt))
  have hrec : Primrec₂ fun (yks : ℕ × ℕ × ℕ) (n : ℕ) ↦
      pi03ChoiceOpt n yks.1 yks.2.1 yks.2.2 :=
    Primrec.nat_strong_rec (fun yks n ↦ pi03ChoiceOpt n yks.1 yks.2.1 yks.2.2) hstep
      fun yks n ↦ congrArg some (pi03ChoiceStep_spec yks n)
  exact hrec.comp Primrec.snd Primrec.fst

/-- `pi03ChoiceOpt` is total computable in `(n, y, k, s)`. -/
theorem computable_pi03ChoiceOpt :
    Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03ChoiceOpt p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_pi03ChoiceOpt.to_comp

/-- Extended-natural priority index $I(n, y, k, s) \in \mathbb{N} \cup \{\infty\}$: maps
`some i` of `pi03ChoiceOpt n y k s` to `(i : ℕ∞)` and `none` to `⊤`. -/
def pi03Choice (n y k s : ℕ) : ℕ∞ :=
  match pi03ChoiceOpt n y k s with
  | some i => (i : ℕ∞)
  | none => ⊤

/-- Unfolding identity for `pi03Choice`. -/
theorem pi03Choice_def (n y k s : ℕ) :
    pi03Choice n y k s =
      match pi03ChoiceOpt n y k s with
      | some i => (i : ℕ∞)
      | none => ⊤ := by
  rfl

/-- `pi03Choice n y k s = (i : ℕ∞)` holds if and only if `pi03ChoiceOpt n y k s = some i`. -/
@[simp, grind =]
theorem pi03Choice_eq_coe_iff {n y k s i : ℕ} :
    pi03Choice n y k s = (i : ℕ∞) ↔ pi03ChoiceOpt n y k s = some i := by
  rw [pi03Choice_def]
  cases pi03ChoiceOpt n y k s with
  | none => simp
  | some j => simp

/-- `pi03Choice n y k s = ⊤` holds if and only if `pi03ChoiceOpt n y k s = none`. -/
@[simp, grind =]
theorem pi03Choice_eq_top_iff {n y k s : ℕ} :
    pi03Choice n y k s = ⊤ ↔ pi03ChoiceOpt n y k s = none := by
  rw [pi03Choice_def]
  cases pi03ChoiceOpt n y k s with
  | none => simp
  | some j => simp

private theorem pi03Choice_eq_elim (n y k s : ℕ) :
    pi03Choice n y k s = (pi03ChoiceOpt n y k s).elim (⊤ : ℕ∞) Nat.cast := by
  rw [pi03Choice_def]
  cases pi03ChoiceOpt n y k s <;> rfl

private theorem head?_filter_range_eq_inf {n : ℕ} (p : ℕ → Bool) :
    ((List.range n).filter p).head?.elim (⊤ : ℕ∞) Nat.cast =
      ((Finset.range n).filter fun i ↦ p i = true).inf (Nat.cast : ℕ → ℕ∞) := by
  have hpw : List.Pairwise (· < ·) ((List.range n).filter p) :=
    List.Pairwise.filter p List.pairwise_lt_range
  cases hL : ((List.range n).filter p) with
  | nil =>
    have hemp : ((Finset.range n).filter fun i ↦ p i = true) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hi hpi
      have hmem : i ∈ (List.range n).filter p :=
        List.mem_filter.2 ⟨List.mem_range.2 hi, hpi⟩
      rw [hL] at hmem
      cases hmem
    simp [hemp]
  | cons a rest =>
    rw [hL] at hpw
    have ha_mem : a ∈ (List.range n).filter p := by simp [hL]
    obtain ⟨ha_lt, ha_p⟩ := List.mem_filter.1 ha_mem
    have ha_fin : a ∈ (Finset.range n).filter fun i ↦ p i = true :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.mem_range.1 ha_lt), ha_p⟩
    dsimp only [Option.elim]
    apply le_antisymm
    · refine Finset.le_inf fun j hj ↦ ?_
      obtain ⟨hj_lt, hj_p⟩ := Finset.mem_filter.1 hj
      have hj_list : j ∈ a :: rest := by
        rw [← hL]
        exact List.mem_filter.2 ⟨List.mem_range.2 (Finset.mem_range.1 hj_lt), hj_p⟩
      rcases List.mem_cons.1 hj_list with rfl | hj_rest
      · exact le_rfl
      · exact Nat.cast_le.2 (Nat.le_of_lt ((List.pairwise_cons.1 hpw).1 j hj_rest))
    · exact Finset.inf_le ha_fin

/-- Exact `Finset.inf` characterization of `pi03Choice n y k s` as
$\min(\{i < n : B(i, n, y, s) < k \wedge \forall m < n,\ I(m, y, k, s) \neq i\}
\cup \{\infty\})$. -/
theorem pi03Choice_eq_inf (n y k s : ℕ) :
    pi03Choice n y k s =
      ((Finset.range n).filter fun i ↦
        pi03BlockMin i n y s < k ∧ ∀ m < n, pi03Choice m y k s ≠ (i : ℕ∞)).inf
        (Nat.cast : ℕ → ℕ∞) := by
  rw [pi03Choice_eq_elim, pi03ChoiceOpt.eq_1, head?_filter_range_eq_inf]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  rw [list_all_attach_eq (List.range n) _ (fun m ↦ decide (pi03ChoiceOpt m y k s ≠ some i))
    (fun _ ↦ rfl)]
  simp

/-- Guarded three-variable stage request $Q_n(y, k, s) \in B^y$: when
`0 < n ∧ n < y ∧ y ≤ k ∧ k ≤ s` and `pi03ChoiceOpt n y k s = some j`, returns the block guess
`pi03BlockGuess j y k s`; otherwise defaults to `2 ^ y`. -/
def pi03Request3 (n y k s : ℕ) : ℕ :=
  if 0 < n ∧ n < y ∧ y ≤ k ∧ k ≤ s then
    match pi03ChoiceOpt n y k s with
    | some j => pi03BlockGuess j y k s
    | none => 2 ^ y
  else
    2 ^ y

/-- Unfolding identity for `pi03Request3`. -/
theorem pi03Request3_def (n y k s : ℕ) :
    pi03Request3 n y k s =
      if 0 < n ∧ n < y ∧ y ≤ k ∧ k ≤ s then
        match pi03ChoiceOpt n y k s with
        | some j => pi03BlockGuess j y k s
        | none => 2 ^ y
      else
        2 ^ y := by
  rfl

/-- Evaluation of `pi03Request3 n y k s` when the domain guard holds and
`pi03Choice n y k s = (j : ℕ∞)`. -/
theorem pi03Request3_eq_of_pi03Choice_eq_coe {n y k s j : ℕ}
    (hn : 0 < n) (hny : n < y) (hyk : y ≤ k) (hks : k ≤ s)
    (hI : pi03Choice n y k s = (j : ℕ∞)) :
    pi03Request3 n y k s = pi03BlockGuess j y k s := by
  rw [pi03Request3_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hny, hyk, hks⟩ h,
    pi03Choice_eq_coe_iff.1 hI]

/-- Every value `pi03Request3 n y k s` belongs to the dyadic block `bitBlock y`. -/
theorem pi03Request3_mem_bitBlock (n y k s : ℕ) :
    pi03Request3 n y k s ∈ bitBlock y := by
  rw [pi03Request3_def]
  split_ifs
  · cases pi03ChoiceOpt n y k s with
    | none => exact two_pow_mem_bitBlock y
    | some j => exact pi03BlockGuess_mem_bitBlock j y k s
  · exact two_pow_mem_bitBlock y

/-- `pi03Request3` is primitive recursive in `(n, y, k, s)`. -/
theorem primrec_pi03Request3 :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03Request3 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 := Primrec.fst
  have hy : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hguard : PrimrecPred fun p : ℕ × ℕ × ℕ × ℕ ↦
      0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) hn).and <|
      (PrimrecRel.comp Primrec.nat_lt hn hy).and <|
        (PrimrecRel.comp Primrec.nat_le hy hk).and
          (PrimrecRel.comp Primrec.nat_le hk hs)
  have hpow : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ 2 ^ p.2.1 := primrec_two_pow.comp hy
  have hbranch : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      ((pi03ChoiceOpt p.1 p.2.1 p.2.2.1 p.2.2.2).map fun j ↦
        pi03BlockGuess j p.2.1 p.2.2.1 p.2.2.2).getD (2 ^ p.2.1) :=
    Primrec.option_getD.comp
      (Primrec.option_map primrec_pi03ChoiceOpt <|
        Primrec₂.mk <|
          primrec_pi03BlockGuess.comp <|
            Primrec.snd.pair
              ((hy.comp Primrec.fst).pair ((hk.comp Primrec.fst).pair (hs.comp Primrec.fst))))
      hpow
  refine (Primrec.ite hguard hbranch hpow).of_eq fun ⟨n, y, k, s⟩ ↦ ?_
  dsimp only [pi03Request3]
  split_ifs
  · cases pi03ChoiceOpt n y k s <;> rfl
  · rfl

/-- `pi03Request3` is total computable in `(n, y, k, s)`. -/
theorem computable_pi03Request3 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03Request3 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_pi03Request3.to_comp

/-- For each fixed block index `n`, `(y, k, s) ↦ pi03Request3 n y k s` is total computable. -/
theorem computable_pi03Request3_apply (n : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ ↦ pi03Request3 n p.1 p.2.1 p.2.2 :=
  computable_pi03Request3.comp ((Primrec.const n).pair Primrec.id).to_comp

/-! ### Triple-limit verification of $I(n, y, k, s)$ -/

/-- Set $Z(n) = \{i < n : B^n \cap A_i \neq \emptyset\}$ of indices below `n` whose $\Pi^0_3$ set
meets `bitBlock n`. -/
noncomputable def pi03Z (n : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun i ↦ ((bitBlock n : Set ℕ) ∩ pi03Set i).Nonempty)
    (Classical.decPred _) (Finset.range n)

/-- Unfolding identity for `pi03Z`. -/
theorem pi03Z_def (n : ℕ) :
    pi03Z n =
      @Finset.filter ℕ (fun i ↦ ((bitBlock n : Set ℕ) ∩ pi03Set i).Nonempty)
        (Classical.decPred _) (Finset.range n) := by
  rfl

/-- Membership characterization of `pi03Z n`. -/
@[simp, grind =]
theorem mem_pi03Z_iff {n i : ℕ} :
    i ∈ pi03Z n ↔ i < n ∧ ((bitBlock n : Set ℕ) ∩ pi03Set i).Nonempty := by
  simp [pi03Z]

/-- Triple-limit priority value $I(n) \in \mathbb{N} \cup \{\infty\}$, defined recursively on `n`
as the minimum of $(Z(n) \setminus H(n)) \cup \{\infty\}$. -/
noncomputable def pi03ChoiceLim (n : ℕ) : ℕ∞ :=
  let H : Finset ℕ :=
    @Finset.filter ℕ (fun i ↦ ∃ m : Fin n, pi03ChoiceLim m.1 = (i : ℕ∞))
      (Classical.decPred _) (Finset.range n)
  (pi03Z n \ H).inf (Nat.cast : ℕ → ℕ∞)
termination_by n

/-- Set $H(n) = \{i < n : \exists m < n,\ I(m) = i\}$ of indices below `n` already selected at an
earlier block `m < n`. -/
noncomputable def pi03H (n : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun i ↦ ∃ m < n, pi03ChoiceLim m = (i : ℕ∞))
    (Classical.decPred _) (Finset.range n)

/-- Unfolding identity for `pi03H`. -/
theorem pi03H_def (n : ℕ) :
    pi03H n =
      @Finset.filter ℕ (fun i ↦ ∃ m < n, pi03ChoiceLim m = (i : ℕ∞))
        (Classical.decPred _) (Finset.range n) := by
  rfl

/-- Membership characterization of `pi03H n`. -/
@[simp, grind =]
theorem mem_pi03H_iff {n i : ℕ} :
    i ∈ pi03H n ↔ i < n ∧ ∃ m < n, pi03ChoiceLim m = (i : ℕ∞) := by
  simp [pi03H]

/-- Unfolding identity for `pi03ChoiceLim n` as `(pi03Z n \ pi03H n).inf (Nat.cast : ℕ → ℕ∞)`. -/
theorem pi03ChoiceLim_def (n : ℕ) :
    pi03ChoiceLim n = (pi03Z n \ pi03H n).inf (Nat.cast : ℕ → ℕ∞) := by
  conv_lhs => rw [pi03ChoiceLim]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, mem_pi03H_iff]
  exact and_congr_right' ⟨fun ⟨m, hm⟩ ↦ ⟨m.1, m.2, hm⟩, fun ⟨m, hmn, hm⟩ ↦ ⟨⟨m, hmn⟩, hm⟩⟩

private theorem inf_natCast_eq_min {S : Finset ℕ} :
    S.inf (Nat.cast : ℕ → ℕ∞) = S.min := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a t ha ih =>
    rw [Finset.inf_cons, Finset.cons_eq_insert, Finset.min_insert, ih]
    rfl

private theorem inf_natCast_eq_coe_iff {S : Finset ℕ} {i : ℕ} :
    S.inf (Nat.cast : ℕ → ℕ∞) = (i : ℕ∞) ↔ i ∈ S ∧ ∀ j ∈ S, i ≤ j := by
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at h
    have hmin_eq : S.inf (Nat.cast : ℕ → ℕ∞) = (S.min' hne : ℕ∞) := by
      apply le_antisymm
      · exact Finset.inf_le (Finset.min'_mem S hne)
      · exact Finset.le_inf fun j hj ↦ Nat.cast_le.2 (Finset.min'_le S j hj)
    rw [hmin_eq] at h
    have hi_eq : S.min' hne = i := Nat.cast_injective h
    rw [← hi_eq]
    exact ⟨Finset.min'_mem S hne, fun j hj ↦ Finset.min'_le S j hj⟩
  · rintro ⟨hi, hle⟩
    exact le_antisymm (Finset.inf_le hi) (Finset.le_inf fun j hj ↦ Nat.cast_le.2 (hle j hj))

/-- Characterization of `pi03ChoiceLim n = (i : ℕ∞)` as least membership in `pi03Z n \ pi03H n`. -/
theorem pi03ChoiceLim_eq_coe_iff {n i : ℕ} :
    pi03ChoiceLim n = (i : ℕ∞) ↔ i ∈ pi03Z n \ pi03H n ∧ ∀ j ∈ pi03Z n \ pi03H n, i ≤ j := by
  rw [pi03ChoiceLim_def, inf_natCast_eq_coe_iff]

/-- If `pi03ChoiceLim n = (i : ℕ∞)`, then `i ∈ pi03Z n \ pi03H n`, and consequently `i < n`,
`0 < n`, and `((bitBlock n : Set ℕ) ∩ pi03Set i).Nonempty`. -/
theorem pi03ChoiceLim_eq_coe_imp {n i : ℕ} (h : pi03ChoiceLim n = (i : ℕ∞)) :
    i ∈ pi03Z n \ pi03H n ∧ i < n ∧ 0 < n ∧ ((bitBlock n : Set ℕ) ∩ pi03Set i).Nonempty := by
  have hmem : i ∈ pi03Z n \ pi03H n := (pi03ChoiceLim_eq_coe_iff.1 h).1
  obtain ⟨hi_lt, hne⟩ := mem_pi03Z_iff.1 (Finset.mem_sdiff.1 hmem).1
  exact ⟨hmem, hi_lt, Nat.zero_lt_of_lt hi_lt, hne⟩

/-- Triple-limit convergence and explicit characterization of the priority index: for every
`n : ℕ`, `lim_y lim_k lim_s I(n, y, k, s)` exists and equals `pi03ChoiceLim n`, which coincides
with the minimum of `(pi03Z n \ pi03H n) ∪ {∞}`. -/
theorem lem_lim1 (n : ℕ) :
    (∃ y₀ : ℕ, ∀ y > y₀, ∃ k_y : ℕ, ∀ k > k_y, ∃ s_yk : ℕ, ∀ s > s_yk,
      pi03Choice n y k s = pi03ChoiceLim n) ∧
    pi03ChoiceLim n = (pi03Z n \ pi03H n).min := by
  refine ⟨?_, ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      classical
      have hex_ih : ∀ m : ℕ, ∃ ym : ℕ, m < n →
          ∀ y > ym, ∃ ky : ℕ, ∀ k > ky, ∃ syk : ℕ, ∀ s > syk,
            pi03Choice m y k s = pi03ChoiceLim m := by
        intro m
        by_cases hmn : m < n
        · obtain ⟨ym, hym⟩ := ih m hmn
          exact ⟨ym, fun _ ↦ hym⟩
        · exact ⟨0, fun h ↦ absurd h hmn⟩
      choose y_ih hy_ih using hex_ih
      let E : Finset ℕ := (Finset.range n) \ pi03Z n
      have hex_emp : ∀ i : ℕ, ∃ yi : ℕ, i ∈ E →
          ∀ y > yi, ∀ M : ℕ, ∃ s₀ : ℕ, ∀ s > s₀, M < pi03BlockMin i n y s := by
        intro i
        by_cases hiE : i ∈ E
        · obtain ⟨hi_range, hi_notZ⟩ := Finset.mem_sdiff.1 hiE
          have hi_lt : i < n := Finset.mem_range.1 hi_range
          have hemp : (bitBlock n : Set ℕ) ∩ pi03Set i = ∅ := by
            rw [← Set.not_nonempty_iff_eq_empty]
            exact fun hne ↦ hi_notZ (mem_pi03Z_iff.2 ⟨hi_lt, hne⟩)
          obtain ⟨yi, hyi⟩ := (lem_pi03BlockMin i n).2 hemp
          exact ⟨yi, fun _ ↦ hyi⟩
        · exact ⟨0, fun h ↦ absurd h hiE⟩
      choose y_emp hy_emp using hex_emp
      refine ⟨max ((Finset.range n).sup y_ih) (E.sup y_emp), fun y hy ↦ ?_⟩
      have hex_ky : ∀ m : ℕ, ∃ km : ℕ, m < n →
          ∀ k > km, ∃ syk : ℕ, ∀ s > syk, pi03Choice m y k s = pi03ChoiceLim m := by
        intro m
        by_cases hmn : m < n
        · have hy_gt : y_ih m < y :=
            lt_of_le_of_lt
              ((Finset.le_sup (f := y_ih) (Finset.mem_range.2 hmn)).trans (le_max_left _ _)) hy
          obtain ⟨km, hkm⟩ := hy_ih m hmn y hy_gt
          exact ⟨km, fun _ ↦ hkm⟩
        · exact ⟨0, fun h ↦ absurd h hmn⟩
      choose k_ih hk_ih using hex_ky
      have hex_ne : ∀ i : ℕ, ∃ Bi si : ℕ, i ∈ pi03Z n →
          ∀ s ≥ si, pi03BlockMin i n y s = Bi := by
        intro i
        by_cases hiZ : i ∈ pi03Z n
        · obtain ⟨Bi, si, hsi⟩ := (lem_pi03BlockMin i n).1 (mem_pi03Z_iff.1 hiZ).2 y
          exact ⟨Bi, si, fun _ ↦ hsi⟩
        · exact ⟨0, 0, fun h ↦ absurd h hiZ⟩
      choose B_ne s_ne hs_ne using hex_ne
      refine ⟨max ((Finset.range n).sup k_ih) ((pi03Z n).sup B_ne), fun k hk ↦ ?_⟩
      have hex_sih : ∀ m : ℕ, ∃ sm : ℕ, m < n →
          ∀ s > sm, pi03Choice m y k s = pi03ChoiceLim m := by
        intro m
        by_cases hmn : m < n
        · have hk_gt : k_ih m < k :=
            lt_of_le_of_lt
              ((Finset.le_sup (f := k_ih) (Finset.mem_range.2 hmn)).trans (le_max_left _ _)) hk
          obtain ⟨sm, hsm⟩ := hk_ih m hmn k hk_gt
          exact ⟨sm, fun _ ↦ hsm⟩
        · exact ⟨0, fun h ↦ absurd h hmn⟩
      choose s_ih hs_ih using hex_sih
      have hex_semp : ∀ i : ℕ, ∃ si : ℕ, i ∈ E → ∀ s > si, k < pi03BlockMin i n y s := by
        intro i
        by_cases hiE : i ∈ E
        · have hy_gt : y_emp i < y :=
            lt_of_le_of_lt
              ((Finset.le_sup (f := y_emp) hiE).trans (le_max_right _ _)) hy
          obtain ⟨si, hsi⟩ := hy_emp i hiE y hy_gt k
          exact ⟨si, fun _ ↦ hsi⟩
        · exact ⟨0, fun h ↦ absurd h hiE⟩
      choose s_emp hs_emp using hex_semp
      refine ⟨max ((Finset.range n).sup s_ih) (max (E.sup s_emp) ((pi03Z n).sup s_ne)),
        fun s hs ↦ ?_⟩
      rw [pi03Choice_eq_inf, pi03ChoiceLim_def]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, mem_pi03Z_iff,
        mem_pi03H_iff]
      constructor
      · rintro ⟨hi_lt, hB_lt, hnot_prev⟩
        have hiZ : i ∈ pi03Z n := by
          by_contra hi_notZ
          have hiE : i ∈ E := Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hi_lt, hi_notZ⟩
          have hs_gt : s_emp i < s :=
            lt_of_le_of_lt
              ((Finset.le_sup (f := s_emp) hiE).trans
                ((le_max_left _ _).trans (le_max_right _ _))) hs
          have hk_lt : k < pi03BlockMin i n y s := hs_emp i hiE s hs_gt
          omega
        refine ⟨mem_pi03Z_iff.1 hiZ, ?_⟩
        rintro ⟨_, m, hmn, hm_eq⟩
        have hs_gt : s_ih m < s :=
          lt_of_le_of_lt
            ((Finset.le_sup (f := s_ih) (Finset.mem_range.2 hmn)).trans (le_max_left _ _)) hs
        have hIm : pi03Choice m y k s = (i : ℕ∞) := (hs_ih m hmn s hs_gt).trans hm_eq
        exact hnot_prev m hmn hIm
      · rintro ⟨⟨hi_lt, hne⟩, hnot_H⟩
        have hiZ : i ∈ pi03Z n := mem_pi03Z_iff.2 ⟨hi_lt, hne⟩
        have hs_ge : s_ne i ≤ s :=
          (Finset.le_sup (f := s_ne) hiZ).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_of_lt hs)))
        have hB_eq : pi03BlockMin i n y s = B_ne i := hs_ne i hiZ s hs_ge
        have hB_lt : B_ne i < k :=
          lt_of_le_of_lt ((Finset.le_sup (f := B_ne) hiZ).trans (le_max_right _ _)) hk
        refine ⟨hi_lt, hB_eq ▸ hB_lt, fun m hmn hIm ↦ hnot_H ⟨hi_lt, m, hmn, ?_⟩⟩
        have hs_gt : s_ih m < s :=
          lt_of_le_of_lt
            ((Finset.le_sup (f := s_ih) (Finset.mem_range.2 hmn)).trans (le_max_left _ _)) hs
        exact (hs_ih m hmn s hs_gt).symm.trans hIm
  · rw [pi03ChoiceLim_def, inf_natCast_eq_min]

/-- Every infinite $\Pi^0_3$ set `pi03Set i` in the enumeration is selected at some block `n`:
there exists `n : ℕ` with `pi03ChoiceLim n = (i : ℕ∞)`. -/
theorem lem_lim2 (i : ℕ) (hinf : (pi03Set i).Infinite) :
    ∃ n : ℕ, pi03ChoiceLim n = (i : ℕ∞) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    classical
    have hex_bound : ∀ j : ℕ, ∃ b : ℕ, j < i → ∀ N > b, j < N → j ∉ pi03Z N \ pi03H N := by
      intro j
      by_cases hji : j < i
      · by_cases hinf_j : (pi03Set j).Infinite
        · obtain ⟨mj, hmj⟩ := ih j hji hinf_j
          refine ⟨mj, fun _ N hN hjN hmem ↦ ?_⟩
          have hjH : j ∈ pi03H N := mem_pi03H_iff.2 ⟨hjN, mj, hN, hmj⟩
          exact (Finset.mem_sdiff.1 hmem).2 hjH
        · have hfin_j : (pi03Set j).Finite := Set.not_infinite.1 hinf_j
          refine ⟨hfin_j.toFinset.sup mu, fun _ N hN _ hmem ↦ ?_⟩
          obtain ⟨_, x, hx_blk, hx_set⟩ := mem_pi03Z_iff.1 (Finset.mem_sdiff.1 hmem).1
          have hx_mu : mu x = N := (mem_bitBlock_iff.1 hx_blk).2
          have hx_le : mu x ≤ hfin_j.toFinset.sup mu :=
            Finset.le_sup (f := mu) (hfin_j.mem_toFinset.2 hx_set)
          omega
      · exact ⟨0, fun h ↦ absurd h hji⟩
    choose b hb using hex_bound
    let B : ℕ := max i ((Finset.range i).sup b)
    have hblocks : {n : ℕ | ((bitBlock n : Set ℕ) ∩ pi03Set i).Nonempty}.Infinite :=
      infinite_bitBlocks_of_infinite hinf
    obtain ⟨N, hN_ne, hBN⟩ := Set.infinite_iff_exists_gt.1 hblocks B
    have hiN : i < N := lt_of_le_of_lt (le_max_left _ _) hBN
    by_cases hex_lt : ∃ n < N, pi03ChoiceLim n = (i : ℕ∞)
    · obtain ⟨n, _, hn⟩ := hex_lt
      exact ⟨n, hn⟩
    · refine ⟨N, pi03ChoiceLim_eq_coe_iff.2 ⟨?_, ?_⟩⟩
      · exact Finset.mem_sdiff.2 ⟨mem_pi03Z_iff.2 ⟨hiN, hN_ne⟩,
          fun hiH ↦ hex_lt (mem_pi03H_iff.1 hiH).2⟩
      · intro j hj
        by_contra! hlt
        have hb_lt : b j < N :=
          lt_of_le_of_lt
            ((Finset.le_sup (f := b) (Finset.mem_range.2 hlt)).trans (le_max_right _ _)) hBN
        exact hb j hlt N hb_lt (hlt.trans hiN) hj

/-! ### Binary-apart request-stabilization chain and finite-set counterexample -/

/-- Counterexample showing that infinitude of `pi03Set i` is indispensable when constructing a
binary-apart chain: at index `0` and block `1`, `pi03Set 0 = {2}` is a $\Pi^0_3$ set with weak
apartness and `pi03ChoiceLim 1 = (0 : ℕ∞)`, yet no binary-apart pair `x₁, x₂ ∈ pi03Set 0`
exists. -/
theorem lem_final1_counterexample_finite :
    TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ pi03Set 0) ∧
      HasWeakApartness (pi03Set 0) ∧
      pi03ChoiceLim 1 = (0 : ℕ∞) ∧
      ¬ (∃ x₁ ∈ pi03Set 0, ∃ x₂ ∈ pi03Set 0, BinaryApart x₁ x₂) := by
  refine ⟨isPi_three_pi03Set 0, ?_, ?_, ?_⟩
  · rw [pi03Set_zero]
    refine HasApartness.hasWeakApartness (hasApartness_iff.2 ⟨?_, ?_⟩)
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      decide
    · intro x hx y hy hlt
      rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy] at hlt
      exact absurd hlt (lt_irrefl 2)
  · refine pi03ChoiceLim_eq_coe_iff.2 ⟨?_, ?_⟩
    · refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
      · refine mem_pi03Z_iff.2 ⟨Nat.zero_lt_one, ⟨2, ?_, ?_⟩⟩
        · exact two_pow_mem_bitBlock 1
        · simp [pi03Set_zero]
      · rw [mem_pi03H_iff]
        rintro ⟨_, m, hm1, hm_eq⟩
        have hm0 : m = 0 := by omega
        subst hm0
        have hemp : pi03Z 0 \ pi03H 0 = ∅ := by
          ext z
          simp
        rw [pi03ChoiceLim_def, hemp] at hm_eq
        simp at hm_eq
    · intro j _
      exact Nat.zero_le j
  · rintro ⟨x₁, hx₁, x₂, hx₂, hap⟩
    rw [pi03Set_zero, Set.mem_singleton_iff] at hx₁ hx₂
    subst hx₁ hx₂
    exact hap.ne rfl

private theorem lem_final1_aux {i n Y y₀ : ℕ} (hinf : (pi03Set i).Infinite)
    (hw : HasWeakApartness (pi03Set i)) (hI : pi03ChoiceLim n = (i : ℕ∞))
    (hy₀ : ∀ y > y₀, ∃ k_y : ℕ, ∀ k > k_y, ∃ s_yk : ℕ, ∀ s > s_yk,
      pi03Choice n y k s = pi03ChoiceLim n) :
    ∀ m : ℕ, ∃ x : Fin (m + 1) → ℕ,
      (∀ g : Fin (m + 1), x g ∈ pi03Set i) ∧
      (∀ g₁ g₂ : Fin (m + 1), g₁ < g₂ → BinaryApart (x g₁) (x g₂)) ∧
      max (max Y n) y₀ < lam (x 0) ∧
      ∀ (g : ℕ) (hg : g + 1 < m + 1), ∃ s₀ : ℕ, ∀ s > s₀,
        pi03Request3 n (mu (x ⟨g, by omega⟩)) (lam (x ⟨g + 1, hg⟩)) s = x ⟨g, by omega⟩ := by
  obtain ⟨_, _, hn_pos, _⟩ := pi03ChoiceLim_eq_coe_imp hI
  intro m
  induction m with
  | zero =>
    obtain ⟨x₀, hx₀A, _, hlam₀⟩ :=
      hw.exists_mem_gt_lam_gt hinf 0 (max (max Y n) y₀)
    refine ⟨fun _ ↦ x₀, fun _ ↦ hx₀A, ?_, hlam₀, ?_⟩
    · intro g₁ g₂ hlt
      omega
    · intro g hg
      omega
  | succ m ih =>
    obtain ⟨x, hxA, hap, hlam0, hreq⟩ := ih
    let lastIdx : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hx0_pos : 0 < x 0 := pos_of_lt_lam hlam0
    have hx_last_pos : 0 < x lastIdx := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact hx0_pos
      · exact (hap 0 lastIdx hm_pos).pos_right
    have hmu0_le : mu (x 0) ≤ mu (x lastIdx) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact le_rfl
      · exact mu_mono (Nat.le_of_lt (hap 0 lastIdx hm_pos).lt)
    have hlam0_le_mu : lam (x 0) ≤ mu (x lastIdx) := (lam_le_mu hx0_pos).trans hmu0_le
    let y := mu (x lastIdx)
    have hn_lt_y : n < y :=
      (lt_of_le_of_lt ((le_max_right Y n).trans (le_max_left _ _)) hlam0).trans_le hlam0_le_mu
    have hy₀_lt_y : y₀ < y :=
      (lt_of_le_of_lt (le_max_right _ y₀) hlam0).trans_le hlam0_le_mu
    obtain ⟨k₁, hk₁⟩ := hy₀ y hy₀_lt_y
    have hx_last_mem : x lastIdx ∈ (bitBlock y : Set ℕ) ∩ pi03Set i :=
      ⟨mem_bitBlock_iff.2 ⟨hx_last_pos, rfl⟩, hxA lastIdx⟩
    obtain ⟨k₂, hk₂⟩ := (lem_single hw hx_last_mem).2
    obtain ⟨x_next, hx_next_A, hap_next, hlam_next⟩ :=
      hw.exists_mem_binaryApart hinf hx_last_pos (max k₁ k₂)
    let x' : Fin (m + 2) → ℕ := fun g ↦
      if h : g.1 < m + 1 then x ⟨g.1, h⟩ else x_next
    refine ⟨x', ?_, ?_, ?_, ?_⟩
    · intro g
      dsimp only [x']
      split_ifs with h
      · exact hxA ⟨g.1, h⟩
      · exact hx_next_A
    · intro g₁ g₂ hlt
      have hg₁_lt : g₁.1 < m + 1 := by omega
      dsimp only [x']
      split_ifs with h₁ h₂
      · exact hap ⟨g₁.1, h₁⟩ ⟨g₂.1, h₂⟩ hlt
      · have hg₂_eq : g₂.1 = m + 1 := by omega
        by_cases hg₁_eq : g₁.1 = m
        · have hidx : (⟨g₁.1, h₁⟩ : Fin (m + 1)) = lastIdx := Fin.ext hg₁_eq
          rw [hidx]
          exact hap_next
        · have hg₁_lt_m : (⟨g₁.1, h₁⟩ : Fin (m + 1)) < lastIdx := by
            change g₁.1 < m
            omega
          exact (hap ⟨g₁.1, h₁⟩ lastIdx hg₁_lt_m).trans hap_next
      · exact absurd hg₁_lt h₁
      · exact absurd hg₁_lt h₁
    · dsimp only [x']
      split_ifs with h
      · exact hlam0
      · exfalso
        exact h (Nat.zero_lt_succ m)
    · intro g hg
      by_cases hg_lt : g + 1 < m + 1
      · have hg_lt' : g < m + 1 := by omega
        have heq₁ : x' ⟨g, by omega⟩ = x ⟨g, hg_lt'⟩ := by
          dsimp only [x']
          exact dite_eq_left_of_eq_true (eq_true hg_lt')
        have heq₂ : x' ⟨g + 1, hg⟩ = x ⟨g + 1, hg_lt⟩ := by
          dsimp only [x']
          exact dite_eq_left_of_eq_true (eq_true hg_lt)
        rw [heq₁, heq₂]
        exact hreq g hg_lt
      · have hg_eq : g = m := by omega
        subst hg_eq
        have heq₁ : x' ⟨g, by omega⟩ = x lastIdx := by
          dsimp only [x']
          exact dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self g))
        have heq₂ : x' ⟨g + 1, hg⟩ = x_next := by
          dsimp only [x']
          exact dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl (g + 1)))
        rw [heq₁, heq₂]
        let k := lam x_next
        have hk₁_lt : k₁ < k := lt_of_le_of_lt (le_max_left k₁ k₂) hlam_next
        have hk₂_lt : k₂ < k := lt_of_le_of_lt (le_max_right k₁ k₂) hlam_next
        obtain ⟨s₁, hs₁⟩ := hk₁ k hk₁_lt
        obtain ⟨s₂, hs₂⟩ := hk₂ k hk₂_lt
        have hyk : y ≤ k := Nat.le_of_lt hap_next.mu_lt_lam
        refine ⟨max k (max s₁ s₂), fun s hs ↦ ?_⟩
        have hks : k ≤ s := (le_max_left _ _).trans (Nat.le_of_lt hs)
        have hs₁_lt : s₁ < s :=
          lt_of_le_of_lt ((le_max_left s₁ s₂).trans (le_max_right _ _)) hs
        have hs₂_lt : s₂ < s :=
          lt_of_le_of_lt ((le_max_right s₁ s₂).trans (le_max_right _ _)) hs
        have hIs : pi03Choice n y k s = (i : ℕ∞) := (hs₁ s hs₁_lt).trans hI
        rw [pi03Request3_eq_of_pi03Choice_eq_coe hn_pos hn_lt_y hyk hks hIs]
        exact hs₂ s hs₂_lt

/-- For any infinite $\Pi^0_3$ set `pi03Set i` with weak apartness chosen at block `n`
(`pi03ChoiceLim n = (i : ℕ∞)`), any chain length `r > 1`, and any lower bit bound `Y : ℕ`, there
exists a binary-apart sequence `x : Fin r → ℕ` in `pi03Set i` with `Y < lam (x 0)` such that for
every `g` with `g + 1 < r`, `pi03Request3 n (mu (x g)) (lam (x (g + 1))) s = x g` for all
sufficiently large stages `s`. -/
theorem lem_final1 {i n r Y : ℕ} (hinf : (pi03Set i).Infinite)
    (hw : HasWeakApartness (pi03Set i)) (hI : pi03ChoiceLim n = (i : ℕ∞)) (hr : 1 < r) :
    ∃ x : Fin r → ℕ,
      (∀ g : Fin r, x g ∈ pi03Set i) ∧
      (∀ g₁ g₂ : Fin r, g₁ < g₂ → BinaryApart (x g₁) (x g₂)) ∧
      Y < lam (x ⟨0, by omega⟩) ∧
      ∀ (g : ℕ) (hg : g + 1 < r), ∃ s₀ : ℕ, ∀ s > s₀,
        pi03Request3 n (mu (x ⟨g, by omega⟩)) (lam (x ⟨g + 1, hg⟩)) s =
          x ⟨g, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨y₀, hy₀⟩ := (lem_lim1 n).1
  obtain ⟨x, hxA, hap, hlam0, hreq⟩ := lem_final1_aux hinf hw hI hy₀ m
  refine ⟨x, hxA, hap, ?_, hreq⟩
  exact lt_of_le_of_lt ((le_max_left Y n).trans (le_max_left _ _)) hlam0

end Papers.arxiv_2206_06859
