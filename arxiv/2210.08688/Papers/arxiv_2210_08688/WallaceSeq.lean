module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2210_08688.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Monotone.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Monotone Rational Sequence Families for Wallace Semigroups

This module formalizes the family $\mathcal{H}$ of finite sets of strictly monotone rational
sequences that are $\mathbb{Q}$-linearly independent together with the constant sequence $\vec{1}$,
together with its strong subfamily $\mathcal{H}^*$ (`wallaceStronglyIndepFamily`) in which every
nonzero $\mathbb{Q}$-linear combination of $F \cup \{\vec{1}\}$ has finite zero set. It establishes
both cardinalities equal to $\mathfrak{c}$, proves ultrapower linear independence over any free
ultrafilter for $\mathcal{H}^*$, proves the monotone subsequence trichotomy for sequences in
$\mathbb{Q}$, derives the finite-tuple affine representation theorem and three-sequence
specialization for both $\mathcal{H}$ and $\mathcal{H}^*$, and provides a counterexample to the
literal ultrapower independence claim over $\mathcal{H}$.

## Main declarations

- `Papers.arxiv_2210_08688.wallaceMonotoneFamily`,
  `Papers.arxiv_2210_08688.mk_wallaceMonotoneFamily`: the family $\mathcal{H}$ of finite subsets
  $F \subseteq \mathbb{Q}^{\mathbb{N}}$ of strictly monotone rational sequences not containing
  $\vec{1}$ such that $F \cup \{\vec{1}\}$ is $\mathbb{Q}$-linearly independent, and
  `#wallaceMonotoneFamily = Cardinal.continuum`.
- `Papers.arxiv_2210_08688.wallaceStronglyIndepFamily`,
  `Papers.arxiv_2210_08688.mk_wallaceStronglyIndepFamily`,
  `Papers.arxiv_2210_08688.linearIndependent_ultrapower_of_mem_wallaceStronglyIndepFamily`:
  the strong subfamily $\mathcal{H}^* \subseteq \mathcal{H}$ where every nonzero
  $\mathbb{Q}$-linear combination of $F \cup \{\vec{1}\}$ has finite zero set, its cardinality
  $\mathfrak{c}$, and $\mathbb{Q}$-linear independence in $\mathrm{Ult}_p(\mathbb{Q}^{(\kappa)})$
  for any free ultrafilter $p$.
- `Papers.arxiv_2210_08688.exists_strictMono_comp_const_or_strictMono_or_strictAnti`,
  `Papers.arxiv_2210_08688.exists_strictMono_comp_fin_trichotomy`: monotone subsequence
  trichotomy for single and finite tuples of rational sequences.
- `Papers.arxiv_2210_08688.exists_wallaceMonotoneFamily_fin`,
  `Papers.arxiv_2210_08688.prop_wallace_three_seq`,
  `Papers.arxiv_2210_08688.exists_wallaceStronglyIndepFamily_fin`,
  `Papers.arxiv_2210_08688.prop_wallace_three_seq_strong`: finite-tuple and three-sequence
  affine representations with non-negative constant terms over $\mathcal{H}$ and $\mathcal{H}^*$.
- `Papers.arxiv_2210_08688.counterexample_lemaW3_literal_H`: explicit pair in $\mathcal{H}$
  witnessing that literal membership in $\mathcal{H}$ does not suffice in Lemma 5.2.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 5:
  - Definition of $\mathcal{H}$ -> `Papers.arxiv_2210_08688.wallaceMonotoneFamily`,
    repaired strong family $\mathcal{H}^*$ -> `Papers.arxiv_2210_08688.wallaceStronglyIndepFamily`
  - Proposition 5.1 -> `Papers.arxiv_2210_08688.prop_wallace_three_seq`,
    `Papers.arxiv_2210_08688.prop_wallace_three_seq_strong`

## Formalization Notes

- In Section 5 (`arXiv:2210.08688v2`), $\mathcal{H}$ is defined by requiring $F \cup \{\vec{1}\}$
  to be $\mathbb{Q}$-linearly independent in $\mathbb{Q}^{\omega}$, and Lemma 5.2
  asserts that for every $F_\xi \in \mathcal{H}$ and selective ultrafilter $p_\xi$, the classes
  $\{[f \cdot \chi_0]_{p_\xi} \mid f \in F_\xi\} \cup \{[\chi_\mu]_{p_\xi} \mid \mu \in
  \mathfrak{c}\}$ are linearly independent in $\mathrm{Ult}_{p_\xi}(\mathbb{Q}^{(\mathfrak{c})})$
  so that $p_\xi\text{-}\lim_{n \to \infty} N^{-1} f(n)\chi_0 \in
  \mathbb{Q}^{(\mathfrak{c} \setminus \{0\})}$ for all $f \in F_\xi$. However, linear independence
  in $\mathbb{Q}^{\omega}$ allows a nontrivial linear relation on a cofinite set: for
  $f_1(n) = n$ and $f_2(0) = 0$, $f_2(n) = n + 1$ ($n \ge 1$), one has $\{f_1, f_2\} \in
  \mathcal{H}$, yet $f_2(n)\chi_{a_0} - f_1(n)\chi_{a_0} = \chi_{a_0}$ for all $n \ge 1$, making
  simultaneous convergence into $\mathbb{Q}^{(\kappa \setminus \{a_0\})}$ along any free
  ultrafilter impossible in any Hausdorff group topology (`counterexample_lemaW3_literal_H`).
  Restricting to `wallaceStronglyIndepFamily` (every nonzero $\mathbb{Q}$-linear combination of
  $F \cup \{\vec{1}\}$ has finite zero set) repairs Lemma 5.2 while preserving
  cardinality $\mathfrak{c}$ (`mk_wallaceStronglyIndepFamily`) and Proposition 5.1
  (`prop_wallace_three_seq_strong`).
-/

public section

open scoped Cardinal

namespace Papers.arxiv_2210_08688

attribute [local instance 10] Classical.propDecidable

/-- The family $\mathcal{H}$ of finite sets `F` of strictly monotone rational sequences
not containing the constant sequence `1` such that `F ∪ {1}` is $\mathbb{Q}$-linearly
independent in `ℕ → ℚ`. -/
@[expose] def wallaceMonotoneFamily : Set (Finset (ℕ → ℚ)) :=
  {F | (∀ f ∈ F, StrictMono f ∨ StrictAnti f) ∧ (fun _ : ℕ ↦ (1 : ℚ)) ∉ F ∧
    LinearIndependent ℚ
      (fun x : (insert (fun _ : ℕ ↦ (1 : ℚ)) F : Finset (ℕ → ℚ)) ↦ x.1)}

lemma wallaceMonotoneFamily_def :
    wallaceMonotoneFamily =
      {F | (∀ f ∈ F, StrictMono f ∨ StrictAnti f) ∧ (fun _ : ℕ ↦ (1 : ℚ)) ∉ F ∧
        LinearIndependent ℚ
          (fun x : (insert (fun _ : ℕ ↦ (1 : ℚ)) F : Finset (ℕ → ℚ)) ↦ x.1)} :=
  rfl

lemma mem_wallaceMonotoneFamily_iff {F : Finset (ℕ → ℚ)} :
    F ∈ wallaceMonotoneFamily ↔
      (∀ f ∈ F, StrictMono f ∨ StrictAnti f) ∧ (fun _ : ℕ ↦ (1 : ℚ)) ∉ F ∧
      LinearIndependent ℚ
        (fun x : (insert (fun _ : ℕ ↦ (1 : ℚ)) F : Finset (ℕ → ℚ)) ↦ x.1) :=
  Iff.rfl

private lemma one_not_strictMono : ¬ StrictMono (fun _ : ℕ ↦ (1 : ℚ)) :=
  fun h ↦ lt_irrefl (1 : ℚ) (h Nat.zero_lt_one)

private lemma strictMono_nat_seq_of_bool (b : ℕ → Bool) :
    StrictMono (fun n : ℕ ↦ ∑ k ∈ Finset.range n, if b k then (2 : ℚ) else 1) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [Finset.sum_range_succ]
  split_ifs <;> linarith

private lemma linearIndependent_pair_one_of_strictMono {f : ℕ → ℚ} (hf : StrictMono f) :
    LinearIndependent ℚ
      (fun x : ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ)) ↦ x.1) := by
  have hne : (fun _ : ℕ ↦ (1 : ℚ)) ≠ f := fun h ↦ one_not_strictMono (h ▸ hf)
  rw [linearIndependent_iff']
  intro s g hg i hi
  let x₁ : ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ)) := ⟨fun _ ↦ 1, by simp⟩
  let x₂ : ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ)) := ⟨f, by simp⟩
  have hx12 : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
  have huniv :
      (Finset.univ : Finset ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ))) = {x₁, x₂} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hu'))
  have hsum :
      ∑ x ∈ (Finset.univ : Finset ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ))),
        (if x ∈ s then g x else 0) • x.1 = 0 := by
    calc ∑ x, (if x ∈ s then g x else 0) • x.1
        = ∑ x, if x ∈ s then g x • x.1 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = ∑ x ∈ Finset.univ ∩ s, g x • x.1 := Finset.sum_ite_mem _ _ _
      _ = ∑ x ∈ s, g x • x.1 := by rw [Finset.univ_inter]
      _ = 0 := hg
  rw [huniv, Finset.sum_pair hx12] at hsum
  set c₁ : ℚ := if x₁ ∈ s then g x₁ else 0
  set c₂ : ℚ := if x₂ ∈ s then g x₂ else 0
  have h0 : c₁ + c₂ * f 0 = 0 := by simpa [x₁, x₂] using congrFun hsum 0
  have h1 : c₁ + c₂ * f 1 = 0 := by simpa [x₁, x₂] using congrFun hsum 1
  have hc2 : c₂ = 0 := by
    rcases mul_eq_zero.mp (show c₂ * (f 1 - f 0) = 0 by linarith) with hc2 | hdiff
    · exact hc2
    · exact absurd (sub_eq_zero.mp hdiff) (ne_of_gt (hf Nat.zero_lt_one))
  have hc1 : c₁ = 0 := by
    rw [hc2, zero_mul, add_zero] at h0
    exact h0
  have hi_mem : i = x₁ ∨ i = x₂ := by
    have : i ∈ ({x₁, x₂} : Finset _) := huniv ▸ Finset.mem_univ i
    simpa using this
  rcases hi_mem with rfl | rfl
  · simpa [c₁, hi] using hc1
  · simpa [c₂, hi] using hc2

/-- The family `wallaceMonotoneFamily` has cardinality equal to the continuum `𝔠`. -/
theorem mk_wallaceMonotoneFamily : #wallaceMonotoneFamily = Cardinal.continuum := by
  apply le_antisymm
  · have h_sub : #wallaceMonotoneFamily ≤ #(Finset (ℕ → ℚ)) :=
      Cardinal.mk_set_le wallaceMonotoneFamily
    have h_seq : #(ℕ → ℚ) = Cardinal.continuum := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_denumerable, Cardinal.mk_denumerable,
        Cardinal.lift_id, Cardinal.aleph0_power_aleph0]
    have h_inf : Infinite (ℕ → ℚ) := by
      rw [← Cardinal.aleph0_le_mk_iff, h_seq]
      exact Cardinal.aleph0_le_continuum
    calc #wallaceMonotoneFamily
        ≤ #(Finset (ℕ → ℚ)) := h_sub
      _ = #(ℕ → ℚ) := Cardinal.mk_finset_of_infinite (ℕ → ℚ)
      _ = Cardinal.continuum := h_seq
  · let emb : (ℕ → Bool) → wallaceMonotoneFamily := fun b ↦
      ⟨{fun n ↦ ∑ k ∈ Finset.range n, if b k then (2 : ℚ) else 1}, by
        refine ⟨?_, ?_, ?_⟩
        · intro f hf
          rw [Finset.mem_singleton] at hf
          exact Or.inl (hf ▸ strictMono_nat_seq_of_bool b)
        · intro hmem
          rw [Finset.mem_singleton] at hmem
          exact one_not_strictMono (hmem ▸ strictMono_nat_seq_of_bool b)
        · exact linearIndependent_pair_one_of_strictMono (strictMono_nat_seq_of_bool b)⟩
    have hinj : Function.Injective emb := by
      intro b₁ b₂ h
      have hfn :
          (fun n ↦ ∑ k ∈ Finset.range n, if b₁ k then (2 : ℚ) else 1) =
            (fun n ↦ ∑ k ∈ Finset.range n, if b₂ k then (2 : ℚ) else 1) :=
        Finset.singleton_injective (congrArg Subtype.val h)
      funext n
      have h1 := congrFun hfn (n + 1)
      have h0 := congrFun hfn n
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h0] at h1
      have hstep : (if b₁ n then (2 : ℚ) else 1) = (if b₂ n then (2 : ℚ) else 1) := by
        linarith
      cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp [hb1, hb2] at hstep ⊢
    have h_bool : #(ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool,
        Cardinal.mk_denumerable, Cardinal.lift_id, Cardinal.lift_id, Nat.cast_ofNat,
        Cardinal.two_power_aleph0]
    rw [← h_bool]
    exact Cardinal.mk_le_of_injective hinj

/-- Every sequence `r : ℕ → ℚ` admits a strictly increasing index subsequence `h : ℕ → ℕ` along
which `r ∘ h` is constant, strictly increasing, or strictly decreasing. -/
theorem exists_strictMono_comp_const_or_strictMono_or_strictAnti (r : ℕ → ℚ) :
    ∃ h : ℕ → ℕ, StrictMono h ∧
      ((∃ c : ℚ, ∀ n, r (h n) = c) ∨ StrictMono (r ∘ h) ∨ StrictAnti (r ∘ h)) := by
  by_cases hconst : ∃ c : ℚ, ∀ N, ∃ n > N, r n = c
  · rcases hconst with ⟨c, hc⟩
    obtain ⟨h, hh, hrc⟩ := Nat.exists_strictMono_subsequence hc
    exact ⟨h, hh, Or.inl ⟨c, hrc⟩⟩
  · push Not at hconst
    have hfresh : ∀ s : Finset ℚ, ∀ N : ℕ, ∃ n > N, r n ∉ s := by
      intro s N
      have hbound : ∀ c ∈ s, ∃ M, ∀ n > M, r n ≠ c := fun c _ ↦ hconst c
      choose M hM using hbound
      let K := max N (s.attach.sup (fun x ↦ M x.1 x.2))
      refine ⟨K + 1, lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self K), ?_⟩
      intro hmem
      have hle : M (r (K + 1)) hmem ≤ K :=
        le_trans (Finset.le_sup (f := fun x : {c // c ∈ s} ↦ M x.1 x.2)
          (Finset.mem_attach s ⟨r (K + 1), hmem⟩)) (le_max_right _ _)
      exact hM (r (K + 1)) hmem (K + 1) (Nat.lt_succ_of_le hle) rfl
    let seq : ℕ → ℕ × Finset ℚ := Nat.rec (0, {r 0}) fun _ p ↦
      let m := Nat.find (hfresh p.2 p.1)
      (m, insert (r m) p.2)
    let injIdx : ℕ → ℕ := fun n ↦ (seq n).1
    have hseq_mem : ∀ n k, k ≤ n → r (injIdx k) ∈ (seq n).2 := by
      intro n
      induction n with
      | zero =>
        intro k hk
        rw [Nat.le_zero.mp hk]
        exact Finset.mem_singleton_self (r 0)
      | succ n ih =>
        intro k hk
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (ih k (Nat.lt_succ_iff.mp hlt))
    have hinj_step : ∀ n, injIdx n < injIdx (n + 1) ∧ r (injIdx (n + 1)) ∉ (seq n).2 :=
      fun n ↦ Nat.find_spec (hfresh (seq n).2 (seq n).1)
    have hinj_mono : StrictMono injIdx :=
      strictMono_nat_of_lt_succ fun n ↦ (hinj_step n).1
    have hrinj : Function.Injective (r ∘ injIdx) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hmem : r (injIdx (a + m + 1)) ∈ (seq (a + m)).2 := by
          rw [show r (injIdx (a + m + 1)) = r (injIdx a) from hab.symm]
          exact hseq_mem (a + m) a (Nat.le_add_right a m)
        exact (hinj_step (a + m)).2 hmem
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have hmem : r (injIdx (b + m + 1)) ∈ (seq (b + m)).2 := by
          rw [show r (injIdx (b + m + 1)) = r (injIdx b) from hab]
          exact hseq_mem (b + m) b (Nat.le_add_right b m)
        exact (hinj_step (b + m)).2 hmem
    let r' : ℕ → ℚ := r ∘ injIdx
    let isPeak : ℕ → Prop := fun n ↦ ∀ m > n, r' m < r' n
    by_cases hpeaks : ∀ N, ∃ n > N, isPeak n
    · obtain ⟨g, hg, hgp⟩ := Nat.exists_strictMono_subsequence hpeaks
      refine ⟨injIdx ∘ g, hinj_mono.comp hg, Or.inr (Or.inr ?_)⟩
      intro a b hab
      exact hgp a (g b) (hg hab)
    · push Not at hpeaks
      rcases hpeaks with ⟨N, hN⟩
      have hnext : ∀ n > N, ∃ m > n, r' n < r' m := by
        intro n hn
        have hnp : ¬ isPeak n := hN n hn
        simp only [isPeak] at hnp
        push Not at hnp
        rcases hnp with ⟨m, hmn, hle⟩
        refine ⟨m, hmn, lt_of_le_of_ne hle fun heq ↦ (ne_of_lt hmn) (hrinj heq)⟩
      let upPair : ℕ → {n : ℕ // N < n} :=
        Nat.rec ⟨N + 1, Nat.lt_succ_self N⟩ fun _ p ↦
          ⟨Nat.find (hnext p.1 p.2), lt_trans p.2 (Nat.find_spec (hnext p.1 p.2)).1⟩
      let upIdx : ℕ → ℕ := fun n ↦ (upPair n).1
      have hup_step : ∀ n, upIdx n < upIdx (n + 1) ∧ r' (upIdx n) < r' (upIdx (n + 1)) :=
        fun n ↦ Nat.find_spec (hnext (upPair n).1 (upPair n).2)
      exact ⟨injIdx ∘ upIdx, hinj_mono.comp (strictMono_nat_of_lt_succ fun n ↦ (hup_step n).1),
        Or.inr (Or.inl (strictMono_nat_of_lt_succ fun n ↦ (hup_step n).2))⟩

/-- Any finite tuple `r : Fin m → ℕ → ℚ` of rational sequences admits a single strictly increasing
index subsequence `h : ℕ → ℕ` making every coordinate `r i ∘ h` constant, strictly increasing, or
strictly decreasing. -/
theorem exists_strictMono_comp_fin_trichotomy {m : ℕ} (r : Fin m → ℕ → ℚ) :
    ∃ h : ℕ → ℕ, StrictMono h ∧
      ∀ i : Fin m,
        (∃ c : ℚ, ∀ n, r i (h n) = c) ∨ StrictMono (r i ∘ h) ∨ StrictAnti (r i ∘ h) := by
  induction m with
  | zero =>
    exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨h₁, hh₁, htail⟩ := ih (fun i : Fin k ↦ r i.succ)
    obtain ⟨h₂, hh₂, hzero⟩ :=
      exists_strictMono_comp_const_or_strictMono_or_strictAnti (r 0 ∘ h₁)
    refine ⟨h₁ ∘ h₂, hh₁.comp hh₂, fun i ↦ ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [Function.comp_def] using hzero
    · intro j
      rcases htail j with ⟨c, hc⟩ | hsm | hsa
      · exact Or.inl ⟨c, fun n ↦ hc (h₂ n)⟩
      · exact Or.inr (Or.inl (hsm.comp hh₂))
      · exact Or.inr (Or.inr (hsa.comp_strictMono hh₂))

private lemma shift_strictMono_or_strictAnti {f : ℕ → ℚ} (hf : StrictMono f ∨ StrictAnti f)
    (c : ℚ) :
    StrictMono (fun n ↦ f n - c) ∨ StrictAnti (fun n ↦ f n - c) := by
  rcases hf with hsm | hsa
  · exact Or.inl (fun a b hab ↦ sub_lt_sub_right (hsm hab) c)
  · exact Or.inr (fun a b hab ↦ sub_lt_sub_right (hsa hab) c)

private lemma linearIndependent_shift_insert_one {I : Finset (ℕ → ℚ)}
    (h1 : (fun _ : ℕ ↦ (1 : ℚ)) ∉ I)
    (hli : LinearIndependent ℚ
      (fun x : (insert (fun _ : ℕ ↦ (1 : ℚ)) I : Finset (ℕ → ℚ)) ↦ x.1)) :
    (fun _ : ℕ ↦ (1 : ℚ)) ∉ I.image (fun f n ↦ f n - f 0) ∧
    LinearIndependent ℚ
      (fun x : (insert (fun _ : ℕ ↦ (1 : ℚ)) (I.image (fun f n ↦ f n - f 0)) :
        Finset (ℕ → ℚ)) ↦ x.1) ∧
    Submodule.span ℚ (insert (fun _ : ℕ ↦ (1 : ℚ)) (I : Set (ℕ → ℚ))) ≤
      Submodule.span ℚ
        (insert (fun _ : ℕ ↦ (1 : ℚ)) ((I.image (fun f n ↦ f n - f 0) : Finset (ℕ → ℚ)) :
          Set (ℕ → ℚ))) := by
  let one : ℕ → ℚ := fun _ ↦ 1
  let shift : (ℕ → ℚ) → (ℕ → ℚ) := fun f n ↦ f n - f 0
  let S : Finset (ℕ → ℚ) := insert one I
  let S' : Finset (ℕ → ℚ) := insert one (I.image shift)
  have h1F : one ∉ I.image shift := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨f, -, hf⟩
    have := congrFun hf 0
    norm_num [one, shift] at this
  have hshift_inj : Set.InjOn shift (I : Set (ℕ → ℚ)) := by
    intro f hf g hg hfg
    by_contra hne
    let xf : S := ⟨f, Finset.mem_insert_of_mem hf⟩
    let xg : S := ⟨g, Finset.mem_insert_of_mem hg⟩
    let x1 : S := ⟨one, Finset.mem_insert_self _ _⟩
    have hxfg : xf ≠ xg := fun h ↦ hne (congrArg Subtype.val h)
    have hxf1 : xf ≠ x1 := fun h ↦ h1 ((show f = fun _ ↦ 1 from congrArg Subtype.val h) ▸ hf)
    have hxg1 : xg ≠ x1 := fun h ↦ h1 ((show g = fun _ ↦ 1 from congrArg Subtype.val h) ▸ hg)
    let coeff : S → ℚ := fun x ↦
      if x = xf then 1 else if x = xg then -1 else if x = x1 then -(f 0 - g 0) else 0
    have hsum : ∑ x ∈ ({xf, xg, x1} : Finset S), coeff x • x.1 = 0 := by
      rw [Finset.sum_insert (by simp [hxfg, hxf1]), Finset.sum_pair hxg1]
      simp only [coeff, ↓reduceIte, hxfg.symm, hxf1.symm, hxg1.symm]
      funext n
      have hn := congrFun hfg n
      simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        xf, xg, x1, one] at hn ⊢
      linarith
    have h0 := (linearIndependent_iff'.mp hli) {xf, xg, x1} coeff hsum xf (by simp)
    simp only [coeff, ↓reduceIte] at h0
    norm_num at h0
  have hliF : LinearIndependent ℚ (fun x : S' ↦ x.1) := by
    let ψ : S → S' := fun y ↦
      if hy : y.1 = one then ⟨one, Finset.mem_insert_self _ _⟩
      else ⟨shift y.1, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨y.1, Finset.mem_of_mem_insert_of_ne y.2 hy, rfl⟩)⟩
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro y₁ y₂ heq
        by_cases h₁ : y₁.1 = one <;> by_cases h₂ : y₂.1 = one
        · exact Subtype.ext (h₁.trans h₂.symm)
        · exfalso
          have hval : one = shift y₂.1 := by simpa [ψ, h₁, h₂] using congrArg Subtype.val heq
          have := congrFun hval 0
          norm_num [one, shift] at this
        · exfalso
          have hval : shift y₁.1 = one := by simpa [ψ, h₁, h₂] using congrArg Subtype.val heq
          have := congrFun hval 0
          norm_num [one, shift] at this
        · exact Subtype.ext (hshift_inj (Finset.mem_of_mem_insert_of_ne y₁.2 h₁)
            (Finset.mem_of_mem_insert_of_ne y₂.2 h₂)
            (by simpa [ψ, h₁, h₂] using congrArg Subtype.val heq))
      · intro z
        rcases Finset.mem_insert.mp z.2 with hz1 | hzF
        · exact ⟨⟨one, Finset.mem_insert_self _ _⟩, Subtype.ext (by simp [ψ, hz1])⟩
        · rcases Finset.mem_image.mp hzF with ⟨f, hfI, hfz⟩
          have hf1 : f ≠ one := fun h ↦ h1 ((show f = fun _ ↦ 1 from h) ▸ hfI)
          exact ⟨⟨f, Finset.mem_insert_of_mem hfI⟩, Subtype.ext (by simp [ψ, hf1, hfz])⟩
    let e := Equiv.ofBijective ψ hψ_bij
    rw [linearIndependent_iff']
    intro s c hc x hx
    let g : S → ℚ := fun y ↦ if e y ∈ s then c (e y) else 0
    let y₁ : S := ⟨one, Finset.mem_insert_self _ _⟩
    let d : S → ℚ := fun y ↦
      if y = y₁ then g y₁ - ∑ z ∈ Finset.univ.erase y₁, g z * z.1 0 else g y
    have hsum_d : ∑ y : S, d y • y.1 = 0 := by
      have hc' : ∑ z : S', (if z ∈ s then c z else 0) • z.1 = 0 := by
        calc ∑ z, (if z ∈ s then c z else 0) • z.1
            = ∑ z, if z ∈ s then c z • z.1 else 0 :=
              Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
          _ = ∑ z ∈ Finset.univ ∩ s, c z • z.1 := Finset.sum_ite_mem _ _ _
          _ = ∑ z ∈ s, c z • z.1 := by rw [Finset.univ_inter]
          _ = 0 := hc
      have hc_e : ∑ y : S, g y • (e y).1 = 0 := by
        rw [← hc']
        exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      funext n
      have hcn := congrFun hc_e n
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcn ⊢
      have hsplit_d := Finset.add_sum_erase (Finset.univ : Finset S)
        (fun y ↦ d y * y.1 n) (Finset.mem_univ y₁)
      have hsplit_g := Finset.add_sum_erase (Finset.univ : Finset S)
        (fun y ↦ g y * (e y).1 n) (Finset.mem_univ y₁)
      have hsum_erase :
          ∑ y ∈ Finset.univ.erase y₁, g y * (e y).1 n =
          ∑ y ∈ Finset.univ.erase y₁, d y * y.1 n -
            ∑ z ∈ Finset.univ.erase y₁, g z * z.1 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hney : y ≠ y₁ := (Finset.mem_erase.mp hy).1
        have hne1 : y.1 ≠ one := fun h ↦ hney (Subtype.ext h)
        have hey : (e y).1 n = y.1 n - y.1 0 := by change (ψ y).1 n = _; simp [ψ, hne1, shift]
        simp only [d, hney, ↓reduceIte, hey]
        ring
      have hey1 : (e y₁).1 n = 1 := by change (ψ y₁).1 n = 1; simp [ψ, y₁, one]
      have hdy1 : d y₁ * y₁.1 n = g y₁ * (e y₁).1 n - ∑ z ∈ Finset.univ.erase y₁, g z * z.1 0 := by
        simp only [d, ↓reduceIte, hey1, mul_one, y₁, one]
      linarith
    have hd0 : ∀ y : S, d y = 0 := fun y ↦
      (linearIndependent_iff'.mp hli) Finset.univ d hsum_d y (Finset.mem_univ y)
    let y := e.symm x
    have hyx : e y = x := e.apply_symm_apply x
    by_cases hy : y = y₁
    · have hzero_rest : ∀ z ∈ Finset.univ.erase y₁, g z * z.1 0 = 0 := fun z hz ↦ by
        have hdz := hd0 z
        simp only [d, (Finset.mem_erase.mp hz).1, ↓reduceIte] at hdz
        rw [hdz, zero_mul]
      have hdy := hd0 y₁
      simp only [d, ↓reduceIte, Finset.sum_eq_zero hzero_rest, sub_zero] at hdy
      rw [← hy] at hdy
      simpa [g, hyx, hx] using hdy
    · simpa [d, hy, g, hyx, hx] using hd0 y
  have hspan :
      Submodule.span ℚ (insert one (I : Set (ℕ → ℚ))) ≤
        Submodule.span ℚ (insert one ((I.image shift : Finset (ℕ → ℚ)) : Set (ℕ → ℚ))) := by
    rw [Submodule.span_le]
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hfI
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have hfeq : f = shift f + f 0 • one := by funext n; simp [shift, one]
      rw [hfeq]
      exact Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, hfI, rfl⟩))))
        (Submodule.smul_mem _ (f 0) (Submodule.subset_span (Set.mem_insert _ _)))
  exact ⟨h1F, hliF, hspan⟩

private lemma exists_wallaceMonotoneFamily_fin_sub_span {m : ℕ} (r : Fin m → ℕ → ℚ)
    (hr : ∀ i n, 0 ≤ r i n) :
    ∃ (h : ℕ → ℕ) (F : Finset (ℕ → ℚ)) (k : Fin m → ℚ) (c : Fin m → (ℕ → ℚ) → ℚ),
      StrictMono h ∧ F ∈ wallaceMonotoneFamily ∧ (∀ i, 0 ≤ k i) ∧
      ((F : Set (ℕ → ℚ)) ⊆
        Submodule.span ℚ (insert (fun _ : ℕ ↦ (1 : ℚ)) (Set.range fun i ↦ r i ∘ h))) ∧
      ∀ i n, r i (h n) = k i + ∑ f ∈ F, c i f * f n := by
  obtain ⟨h, hh, htri⟩ := exists_strictMono_comp_fin_trichotomy r
  let one : ℕ → ℚ := fun _ ↦ 1
  let T : Set (ℕ → ℚ) := insert one (Set.range (fun i : Fin m ↦ r i ∘ h))
  have hone_ne : one ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    norm_num [one] at this
  have hli_one : LinearIndepOn ℚ id ({one} : Set (ℕ → ℚ)) := by
    rw [LinearIndepOn, linearIndependent_iff']
    intro s g hg i hi
    have h1 : ∀ j ∈ s, j = ⟨one, Set.mem_singleton one⟩ := fun j _ ↦
      Subtype.ext (Set.mem_singleton_iff.mp j.2)
    have hsi : s = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj ↦ (h1 j hj).trans (h1 i hi).symm, fun hj ↦ hj ▸ hi⟩
    rw [hsi, Finset.sum_singleton] at hg
    have hgi : g i • one = 0 := by simpa [h1 i hi] using hg
    exact (smul_eq_zero.mp hgi).resolve_right hone_ne
  obtain ⟨B, hBT, honeB, hTspan, hBli⟩ :=
    exists_linearIndepOn_id_extension hli_one (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hT_fin : T.Finite := (Set.finite_range _).insert one
  have hB_fin : B.Finite := hT_fin.subset hBT
  let Bfin : Finset (ℕ → ℚ) := hB_fin.toFinset
  let I : Finset (ℕ → ℚ) := Bfin.erase one
  have hone_not_I : one ∉ I := Finset.notMem_erase one Bfin
  have hinsert_I : insert one I = Bfin :=
    Finset.insert_erase (hB_fin.mem_toFinset.mpr (honeB (Set.mem_singleton one)))
  have hI_mono : ∀ g ∈ I, StrictMono g ∨ StrictAnti g := by
    intro g hg
    have hgB : g ∈ B := hB_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hg)
    have hg_ne_one : g ≠ one := (Finset.mem_erase.mp hg).1
    rcases Set.mem_insert_iff.mp (hBT hgB) with rfl | ⟨i, rfl⟩
    · exact absurd rfl hg_ne_one
    · rcases htri i with ⟨q, hq⟩ | hsm | hsa
      · exfalso
        have hgeq : r i ∘ h = q • one := by
          funext n
          simp [one, hq n]
        have hmem_span : r i ∘ h ∈ Submodule.span ℚ ({one} : Set (ℕ → ℚ)) := by
          rw [hgeq]
          exact Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton one))
        have hnot : r i ∘ h ∉ Submodule.span ℚ (B \ {r i ∘ h}) := by
          have := (linearIndepOn_iff_notMem_span.mp hBli) (r i ∘ h) hgB
          rw [Set.image_id] at this
          exact this
        have hone_diff : ({one} : Set (ℕ → ℚ)) ⊆ B \ {r i ∘ h} := by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          exact ⟨honeB (Set.mem_singleton one), fun h' ↦
            hg_ne_one (Set.mem_singleton_iff.mp h').symm⟩
        exact hnot (Submodule.span_mono hone_diff hmem_span)
      · exact Or.inl hsm
      · exact Or.inr hsa
  have hli_I : LinearIndependent ℚ (fun x : (insert one I : Finset (ℕ → ℚ)) ↦ x.1) := by
    have heq_set : ((insert one I : Finset (ℕ → ℚ)) : Set (ℕ → ℚ)) = B := by
      rw [hinsert_I, Set.Finite.coe_toFinset]
    let e : ((insert one I : Finset (ℕ → ℚ)) : Type) → B := fun x ↦ ⟨x.1, heq_set ▸ x.2⟩
    have he_inj : Function.Injective e := fun x y hxy ↦
      Subtype.ext (congrArg (fun z : B ↦ z.1) hxy)
    exact hBli.comp e he_inj
  let F : Finset (ℕ → ℚ) := I.image (fun f n ↦ f n - f 0)
  have hshift := linearIndependent_shift_insert_one hone_not_I hli_I
  have hF_mem : F ∈ wallaceMonotoneFamily := by
    refine ⟨?_, hshift.1, hshift.2.1⟩
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨g, hgI, rfl⟩
    exact shift_strictMono_or_strictAnti (hI_mono g hgI) (g 0)
  have hF_sub : (F : Set (ℕ → ℚ)) ⊆ Submodule.span ℚ T := by
    intro f hf
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hf) with ⟨g, hgI, rfl⟩
    have hgT : g ∈ T := hBT (hB_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hgI))
    have hfeq : (fun n ↦ g n - g 0) = g - g 0 • one := by funext n; simp [one]
    rw [hfeq]
    exact Submodule.sub_mem _ (Submodule.subset_span hgT)
      (Submodule.smul_mem _ (g 0) (Submodule.subset_span (Set.mem_insert _ _)))
  have hF_zero : ∀ f ∈ F, f 0 = 0 := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨g, -, rfl⟩
    exact sub_self (g 0)
  have hB_eq : B = insert one (I : Set (ℕ → ℚ)) := by
    rw [← Finset.coe_insert, hinsert_I, Set.Finite.coe_toFinset]
  have hrep : ∀ i : Fin m,
      ∃ (ki : ℚ) (ci : (ℕ → ℚ) → ℚ),
        0 ≤ ki ∧ ∀ n, r i (h n) = ki + ∑ f ∈ F, ci f * f n := by
    intro i
    have hmem_F :
        r i ∘ h ∈ Submodule.span ℚ ((insert one F : Finset (ℕ → ℚ)) : Set (ℕ → ℚ)) := by
      rw [Finset.coe_insert]
      exact hshift.2.2 (hB_eq ▸ hTspan (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    obtain ⟨w, -, hw⟩ := Submodule.mem_span_finset.mp hmem_F
    have hw' : w one • one + ∑ f ∈ F, w f • f = r i ∘ h := by
      rw [Finset.sum_insert (show one ∉ F from hshift.1)] at hw
      exact hw
    refine ⟨w one, w, ?_, ?_⟩
    · have h0 := congrFun hw' 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h0
      have hsum0 : ∑ f ∈ F, w f * f 0 = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by rw [hF_zero f hf, mul_zero]
      rw [hsum0, add_zero, show one 0 = 1 from rfl, mul_one] at h0
      exact h0 ▸ hr i (h 0)
    · intro n
      have hn := congrFun hw' n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hn
      rw [show one n = 1 from rfl, mul_one] at hn
      exact hn.symm
  choose k c hk heq using hrep
  exact ⟨h, F, k, c, hh, hF_mem, hk, hF_sub, heq⟩

/-- Every finite tuple `r : Fin m → ℕ → ℚ` of non-negative rational sequences admits a strictly
increasing subsequence `h : ℕ → ℕ`, a family `F ∈ wallaceMonotoneFamily`, non-negative constant
terms `k : Fin m → ℚ`, and rational coefficients `c : Fin m → (ℕ → ℚ) → ℚ` such that
`r i (h n) = k i + ∑ f ∈ F, c i f * f n` for all `i` and `n`. -/
theorem exists_wallaceMonotoneFamily_fin {m : ℕ} (r : Fin m → ℕ → ℚ)
    (hr : ∀ i n, 0 ≤ r i n) :
    ∃ (h : ℕ → ℕ) (F : Finset (ℕ → ℚ)) (k : Fin m → ℚ) (c : Fin m → (ℕ → ℚ) → ℚ),
      StrictMono h ∧ F ∈ wallaceMonotoneFamily ∧ (∀ i, 0 ≤ k i) ∧
      ∀ i n, r i (h n) = k i + ∑ f ∈ F, c i f * f n := by
  obtain ⟨h, F, k, c, hh, hF, hk, -, heq⟩ := exists_wallaceMonotoneFamily_fin_sub_span r hr
  exact ⟨h, F, k, c, hh, hF, hk, heq⟩

/-- Three non-negative rational sequences admit a common strictly increasing index subsequence `h`,
a family `F ∈ wallaceMonotoneFamily`, non-negative constants `k₁, k₂, k₃`, and rational coefficients
`a, b, c` expressing each subsequence as `k_i + ∑ f ∈ F, coeff f * f n`. -/
theorem prop_wallace_three_seq (r₁ r₂ r₃ : ℕ → ℚ)
    (hr₁ : ∀ n, 0 ≤ r₁ n) (hr₂ : ∀ n, 0 ≤ r₂ n) (hr₃ : ∀ n, 0 ≤ r₃ n) :
    ∃ (h : ℕ → ℕ) (F : Finset (ℕ → ℚ)) (k₁ k₂ k₃ : ℚ) (a b c : (ℕ → ℚ) → ℚ),
      StrictMono h ∧ F ∈ wallaceMonotoneFamily ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 0 ≤ k₃ ∧
      (∀ n, r₁ (h n) = k₁ + ∑ f ∈ F, a f * f n) ∧
      (∀ n, r₂ (h n) = k₂ + ∑ f ∈ F, b f * f n) ∧
      (∀ n, r₃ (h n) = k₃ + ∑ f ∈ F, c f * f n) := by
  let r : Fin 3 → ℕ → ℚ := ![r₁, r₂, r₃]
  have hr : ∀ i n, 0 ≤ r i n := by
    intro i n
    fin_cases i
    · exact hr₁ n
    · exact hr₂ n
    · exact hr₃ n
  obtain ⟨h, F, k, coeff, hh, hF, hk, heq⟩ := exists_wallaceMonotoneFamily_fin r hr
  exact ⟨h, F, k 0, k 1, k 2, coeff 0, coeff 1, coeff 2, hh, hF, hk 0, hk 1, hk 2,
    heq 0, heq 1, heq 2⟩

/-! ### Strong Wallace Monotone Families and Ultrapower Linear Independence -/

/-- The strong Wallace monotone family $\mathcal{H}^*$: the subset of `wallaceMonotoneFamily`
consisting of finite sets `F` of strictly monotone rational sequences not containing `1` such that
every nonzero $\mathbb{Q}$-linear combination of `F ∪ {1}` has finite zero set in `ℕ`. -/
@[expose] def wallaceStronglyIndepFamily : Set (Finset (ℕ → ℚ)) :=
  {F ∈ wallaceMonotoneFamily |
    ∀ c : (insert (fun _ : ℕ ↦ (1 : ℚ)) F : Finset (ℕ → ℚ)) → ℚ,
      {n : ℕ | ∑ x, c x * x.1 n = 0}.Infinite → c = 0}

lemma wallaceStronglyIndepFamily_def :
    wallaceStronglyIndepFamily =
      {F ∈ wallaceMonotoneFamily |
        ∀ c : (insert (fun _ : ℕ ↦ (1 : ℚ)) F : Finset (ℕ → ℚ)) → ℚ,
          {n : ℕ | ∑ x, c x * x.1 n = 0}.Infinite → c = 0} :=
  rfl

lemma mem_wallaceStronglyIndepFamily_iff {F : Finset (ℕ → ℚ)} :
    F ∈ wallaceStronglyIndepFamily ↔
      F ∈ wallaceMonotoneFamily ∧
        ∀ c : (insert (fun _ : ℕ ↦ (1 : ℚ)) F : Finset (ℕ → ℚ)) → ℚ,
          {n : ℕ | ∑ x, c x * x.1 n = 0}.Infinite → c = 0 :=
  Iff.rfl

/-- Every family in `wallaceStronglyIndepFamily` belongs to `wallaceMonotoneFamily`. -/
lemma wallaceStronglyIndepFamily_subset :
    wallaceStronglyIndepFamily ⊆ wallaceMonotoneFamily :=
  fun _ hF ↦ hF.1

private lemma singleton_mem_wallaceStronglyIndepFamily_of_strictMono {f : ℕ → ℚ}
    (hf : StrictMono f) : ({f} : Finset (ℕ → ℚ)) ∈ wallaceStronglyIndepFamily := by
  have hne : (fun _ : ℕ ↦ (1 : ℚ)) ≠ f := fun h ↦ one_not_strictMono (h ▸ hf)
  have hmono : ({f} : Finset (ℕ → ℚ)) ∈ wallaceMonotoneFamily := by
    refine ⟨?_, ?_, linearIndependent_pair_one_of_strictMono hf⟩
    · intro g hg
      rw [Finset.mem_singleton] at hg
      exact Or.inl (hg ▸ hf)
    · intro hmem
      exact hne (Finset.mem_singleton.mp hmem)
  refine ⟨hmono, fun c hinf ↦ ?_⟩
  let x₁ : ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ)) := ⟨fun _ ↦ 1, by simp⟩
  let x₂ : ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ)) := ⟨f, by simp⟩
  have hx12 : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
  have huniv :
      (Finset.univ : Finset ({(fun _ : ℕ ↦ (1 : ℚ)), f} : Finset (ℕ → ℚ))) = {x₁, x₂} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hu'))
  have heval : ∀ n : ℕ, (∑ x, c x * x.1 n) = c x₁ + c x₂ * f n := fun n ↦ by
    rw [huniv, Finset.sum_pair hx12]
    simp [x₁, x₂]
  obtain ⟨n₁, hn₁⟩ := hinf.nonempty
  obtain ⟨n₂, hn₂, hn₂_not⟩ :=
    (hinf.sdiff (Finset.finite_toSet (Finset.range (n₁ + 1)))).nonempty
  have hlt : n₁ < n₂ := by
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hn₂_not
    omega
  have h1 : c x₁ + c x₂ * f n₁ = 0 := (heval n₁).symm.trans hn₁
  have h2 : c x₁ + c x₂ * f n₂ = 0 := (heval n₂).symm.trans hn₂
  have hc2 : c x₂ = 0 := by
    rcases mul_eq_zero.mp (show c x₂ * (f n₂ - f n₁) = 0 by linarith) with hc2 | hdiff
    · exact hc2
    · exact absurd (sub_eq_zero.mp hdiff) (ne_of_gt (hf hlt))
  have hc1 : c x₁ = 0 := by
    rw [hc2, zero_mul, add_zero] at h1
    exact h1
  funext i
  have hi_mem : i = x₁ ∨ i = x₂ := by
    have : i ∈ ({x₁, x₂} : Finset _) := huniv ▸ Finset.mem_univ i
    simpa using this
  rcases hi_mem with rfl | rfl
  · exact hc1
  · exact hc2

/-- The strong family `wallaceStronglyIndepFamily` has cardinality equal to the continuum `𝔠`. -/
theorem mk_wallaceStronglyIndepFamily : #wallaceStronglyIndepFamily = Cardinal.continuum := by
  apply le_antisymm
  · exact (Cardinal.mk_le_mk_of_subset wallaceStronglyIndepFamily_subset).trans
      mk_wallaceMonotoneFamily.le
  · let emb : (ℕ → Bool) → wallaceStronglyIndepFamily := fun b ↦
      ⟨{fun n ↦ ∑ k ∈ Finset.range n, if b k then (2 : ℚ) else 1},
        singleton_mem_wallaceStronglyIndepFamily_of_strictMono (strictMono_nat_seq_of_bool b)⟩
    have hinj : Function.Injective emb := by
      intro b₁ b₂ h
      have hfn :
          (fun n ↦ ∑ k ∈ Finset.range n, if b₁ k then (2 : ℚ) else 1) =
            (fun n ↦ ∑ k ∈ Finset.range n, if b₂ k then (2 : ℚ) else 1) :=
        Finset.singleton_injective (congrArg Subtype.val h)
      funext n
      have h1 := congrFun hfn (n + 1)
      have h0 := congrFun hfn n
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h0] at h1
      have hstep : (if b₁ n then (2 : ℚ) else 1) = (if b₂ n then (2 : ℚ) else 1) := by
        linarith
      cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp [hb1, hb2] at hstep ⊢
    have h_bool : #(ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool,
        Cardinal.mk_denumerable, Cardinal.lift_id, Cardinal.lift_id, Nat.cast_ofNat,
        Cardinal.two_power_aleph0]
    rw [← h_bool]
    exact Cardinal.mk_le_of_injective hinj

/-- For any free ultrafilter `p` on `ℕ`, any `F ∈ wallaceStronglyIndepFamily`, and any coordinate
`a₀ : κ`, the family `([n ↦ f n • chi a₀]_p)_{f ∈ F} ⊕ ([constSeq (chi μ)]_p)_{μ ∈ κ}` is
$\mathbb{Q}$-linearly independent in `Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)`. -/
theorem linearIndependent_ultrapower_of_mem_wallaceStronglyIndepFamily {κ : Type*}
    {p : Ultrafilter ℕ} (hp : p.IsFree) {F : Finset (ℕ → ℚ)}
    (hF : F ∈ wallaceStronglyIndepFamily) (a₀ : κ) :
    LinearIndependent ℚ
      (Sum.elim (fun f : F ↦ ((fun n ↦ f.1 n • chi a₀) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) := by
  classical
  have hchi : ∀ ν μ : κ, chi ν μ = if ν = μ then 1 else 0 := fun ν μ ↦ by
    change Finsupp.single ν (1 : ℚ) μ = _
    rw [Finsupp.single_apply]
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  let seq : (F ⊕ κ) → ℕ → (κ →₀ ℚ) :=
    Sum.elim (fun (f : F) (n : ℕ) ↦ f.1 n • chi a₀) (fun μ : κ ↦ constSeq (chi μ))
  have hmk : (((∑ i ∈ s, g i • seq i : ℕ → (κ →₀ ℚ)) :
      Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) = 0 := by
    rw [← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum, ← hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]
    cases i <;> rfl
  let A : Set ℕ := {n : ℕ | (∑ i ∈ s, g i • seq i) n = 0}
  have hA_mem : A ∈ (p : Filter ℕ) :=
    Filter.Germ.coe_eq.mp (hmk.trans (Filter.Germ.coe_zero (l := (p : Filter ℕ))).symm)
  have hA_inf : A.Infinite := fun hfin ↦
    (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp A hfin hA_mem
  have hsum_coord : ∀ n ∈ A, ∀ μ : κ, ∑ i ∈ s, g i * seq i n μ = 0 := by
    intro n hn μ
    have h0 := DFunLike.congr_fun hn μ
    simpa only [Finset.sum_apply, Pi.smul_apply, Finset.sum_apply',
      Finsupp.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.zero_apply] using h0
  have h_out : ∀ μ : κ, μ ≠ a₀ → Sum.inr μ ∈ s → g (Sum.inr μ) = 0 := by
    intro μ hne hμs
    obtain ⟨n₀, hn₀⟩ := hA_inf.nonempty
    have heq := hsum_coord n₀ hn₀ μ
    rw [Finset.sum_eq_single (Sum.inr μ)] at heq
    · simpa [seq, constSeq_apply, hchi μ μ] using heq
    · intro i _ hi_ne
      rcases i with f | ν
      · simp [seq, hchi a₀ μ, hne.symm]
      · have hνμ : ν ≠ μ := fun h ↦ hi_ne (congrArg Sum.inr h)
        simp [seq, constSeq_apply, hchi ν μ, hνμ]
    · exact fun hnot ↦ absurd hμs hnot
  let one : ℕ → ℚ := fun _ ↦ 1
  have hone : one ∉ F := hF.1.2.1
  let S_one : Finset (ℕ → ℚ) := insert one F
  let φ : S_one → F ⊕ κ := fun x ↦
    if hx : x.1 = one then Sum.inr a₀
    else Sum.inl ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h
    by_cases h₁ : x₁.1 = one <;> by_cases h₂ : x₂.1 = one
    · exact Subtype.ext (h₁.trans h₂.symm)
    · exact absurd h (by simp [φ, h₁, h₂])
    · exact absurd h (by simp [φ, h₁, h₂])
    · simp only [φ, h₁, h₂, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext h
  let c : S_one → ℚ := fun x ↦ if φ x ∈ s then g (φ x) else 0
  have hseq_φ : ∀ (x : S_one) (n : ℕ), seq (φ x) n a₀ = x.1 n := fun x n ↦ by
    by_cases hx : x.1 = one
    · simp [φ, hx, seq, constSeq_apply, hchi a₀ a₀, one]
    · simp [φ, hx, seq, hchi a₀ a₀]
  have hsum_a₀ : ∀ n : ℕ, (∑ x : S_one, c x * x.1 n) = ∑ i ∈ s, g i * seq i n a₀ := fun n ↦ by
    calc ∑ x : S_one, c x * x.1 n
        = ∑ x ∈ (Finset.univ : Finset S_one),
            (if φ x ∈ s then g (φ x) * seq (φ x) n a₀ else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← hseq_φ x n]
          split_ifs with hmem <;> simp [c, hmem]
      _ = ∑ i ∈ Finset.univ.image φ, (if i ∈ s then g i * seq i n a₀ else 0) :=
          (Finset.sum_image (f := fun i ↦ if i ∈ s then g i * seq i n a₀ else 0)
            fun _ _ _ _ h ↦ hφ_inj h).symm
      _ = ∑ i ∈ (Finset.univ.image φ) ∩ s, g i * seq i n a₀ := Finset.sum_ite_mem _ _ _
      _ = ∑ i ∈ s, g i * seq i n a₀ := by
          refine Finset.sum_subset Finset.inter_subset_right fun i his hnot ↦ ?_
          have hnot_img : i ∉ Finset.univ.image φ := fun himg ↦
            hnot (Finset.mem_inter.mpr ⟨himg, his⟩)
          rcases i with f | ν
          · exfalso
            apply hnot_img
            have hf1 : f.1 ≠ one := fun h ↦ hone (h ▸ f.2)
            exact Finset.mem_image.mpr ⟨⟨f.1, Finset.mem_insert_of_mem f.2⟩,
              Finset.mem_univ _, by simp [φ, hf1]⟩
          · have hνa₀ : ν ≠ a₀ := by
              intro rfl
              apply hnot_img
              exact Finset.mem_image.mpr ⟨⟨one, Finset.mem_insert_self _ _⟩,
                Finset.mem_univ _, by simp [φ]⟩
            simp [seq, constSeq_apply, hchi ν a₀, hνa₀]
  have hc0 : c = 0 := by
    refine hF.2 c (hA_inf.mono fun n hn ↦ ?_)
    rw [Set.mem_ofPred_eq]
    exact (hsum_a₀ n).trans (hsum_coord n hn a₀)
  rcases i₀ with f₀ | μ
  · have hf1 : f₀.1 ≠ one := fun h ↦ hone (h ▸ f₀.2)
    let x₀ : S_one := ⟨f₀.1, Finset.mem_insert_of_mem f₀.2⟩
    have hφx₀ : φ x₀ = Sum.inl f₀ := by simp [φ, x₀, hf1]
    have hcx₀ : c x₀ = 0 := congrFun hc0 x₀
    simpa [c, hφx₀, hi₀] using hcx₀
  · by_cases hμ : μ = a₀
    · subst hμ
      let x₀ : S_one := ⟨one, Finset.mem_insert_self _ _⟩
      have hφx₀ : φ x₀ = Sum.inr μ := by simp [φ, x₀]
      have hcx₀ : c x₀ = 0 := congrFun hc0 x₀
      simpa [c, hφx₀, hi₀] using hcx₀
    · exact h_out μ hμ hi₀

/-- Every finite tuple `r : Fin m → ℕ → ℚ` of non-negative rational sequences admits a strictly
increasing subsequence `h : ℕ → ℕ`, a strong family `F ∈ wallaceStronglyIndepFamily`, non-negative
constant terms `k : Fin m → ℚ`, and rational coefficients `c : Fin m → (ℕ → ℚ) → ℚ` such that
`r i (h n) = k i + ∑ f ∈ F, c i f * f n` for all `i` and `n`. -/
theorem exists_wallaceStronglyIndepFamily_fin {m : ℕ} (r : Fin m → ℕ → ℚ)
    (hr : ∀ i n, 0 ≤ r i n) :
    ∃ (h : ℕ → ℕ) (F : Finset (ℕ → ℚ)) (k : Fin m → ℚ) (c : Fin m → (ℕ → ℚ) → ℚ),
      StrictMono h ∧ F ∈ wallaceStronglyIndepFamily ∧ (∀ i, 0 ≤ k i) ∧
      ∀ i n, r i (h n) = k i + ∑ f ∈ F, c i f * f n := by
  let one : ℕ → ℚ := fun _ ↦ 1
  let S₀ : Finset (ℕ → ℚ) := insert one (Finset.univ.image r)
  let P : ℕ → Prop := fun d ↦
    ∃ (g : ℕ → ℕ) (B : Finset (ℕ → ℚ)),
      StrictMono g ∧ B.card = d ∧ ∀ v ∈ S₀, v ∘ g ∈ Submodule.span ℚ (B : Set (ℕ → ℚ))
  have hexP : ∃ d, P d :=
    ⟨S₀.card, id, S₀, strictMono_id, rfl, fun v hv ↦ Submodule.subset_span hv⟩
  let d₀ : ℕ := Nat.find hexP
  obtain ⟨g₀, B₀, hg₀, hcard₀, hspan₀⟩ := Nat.find_spec hexP
  have hno_inf_zero : ∀ w ∈ Submodule.span ℚ (B₀ : Set (ℕ → ℚ)),
      {k : ℕ | w k = 0}.Infinite → w = 0 := by
    intro w hw hinf
    by_contra hw_ne
    obtain ⟨μ, -, hμw⟩ := Submodule.mem_span_finset.mp hw
    have hex_b₀ : ∃ b₀ ∈ B₀, μ b₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw_ne
      rw [← hμw]
      exact Finset.sum_eq_zero fun b hb ↦ by simp [hall b hb]
    rcases hex_b₀ with ⟨b₀, hb₀, hμb₀⟩
    have hex_gt : ∀ N : ℕ, ∃ k > N, w k = 0 := fun N ↦ by
      obtain ⟨k, hk, hkN⟩ :=
        (hinf.sdiff (Finset.finite_toSet (Finset.range (N + 1)))).nonempty
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hkN
      exact ⟨k, by omega, hk⟩
    obtain ⟨g₁, hg₁, hwg₁⟩ := Nat.exists_strictMono_subsequence hex_gt
    have hsum_comp : ∑ b ∈ B₀, μ b • (b ∘ g₁) = 0 := by
      funext n
      have hn := congrFun hμw (g₁ n)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Pi.zero_apply] at hn ⊢
      exact hn.trans (hwg₁ n)
    have hsplit := Finset.add_sum_erase B₀ (fun b ↦ μ b • (b ∘ g₁)) hb₀
    rw [hsum_comp] at hsplit
    have hb₀_eq : b₀ ∘ g₁ = ∑ b ∈ B₀.erase b₀, (-(μ b₀)⁻¹ * μ b) • (b ∘ g₁) := by
      funext n
      have hn := congrFun hsplit n
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hn ⊢
      have hmul : μ b₀ * (b₀ ∘ g₁) n = -(∑ b ∈ B₀.erase b₀, μ b * (b ∘ g₁) n) := by linarith
      calc (b₀ ∘ g₁) n = (μ b₀)⁻¹ * (μ b₀ * (b₀ ∘ g₁) n) := by
            rw [← mul_assoc, inv_mul_cancel₀ hμb₀, one_mul]
        _ = (μ b₀)⁻¹ * -(∑ b ∈ B₀.erase b₀, μ b * (b ∘ g₁) n) := by rw [hmul]
        _ = ∑ b ∈ B₀.erase b₀, (-(μ b₀)⁻¹ * μ b) * (b ∘ g₁) n := by
            rw [mul_neg, ← neg_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
    let B₁ : Finset (ℕ → ℚ) := (B₀.erase b₀).image (fun b ↦ b ∘ g₁)
    have hb_in_B₁ : ∀ b ∈ B₀, b ∘ g₁ ∈ Submodule.span ℚ (B₁ : Set (ℕ → ℚ)) := by
      intro b hb
      by_cases hbb₀ : b = b₀
      · rw [hbb₀, hb₀_eq]
        refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      · exact Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbb₀, hb⟩)))
    have hspan₁ : ∀ v ∈ S₀, v ∘ (g₀ ∘ g₁) ∈ Submodule.span ℚ (B₁ : Set (ℕ → ℚ)) := by
      intro v hv
      obtain ⟨ν, -, hν⟩ := Submodule.mem_span_finset.mp (hspan₀ v hv)
      have hv_eq : v ∘ (g₀ ∘ g₁) = ∑ b ∈ B₀, ν b • (b ∘ g₁) := by
        funext n
        have hn := congrFun hν (g₁ n)
        simpa [Finset.sum_apply, Pi.smul_apply, Function.comp_apply] using hn.symm
      rw [hv_eq]
      exact Submodule.sum_mem _ fun b hb ↦ Submodule.smul_mem _ (ν b) (hb_in_B₁ b hb)
    have hcard_lt : B₁.card < d₀ := by
      have hcard₀' : B₀.card = d₀ := hcard₀
      have hd₀_pos : 0 < d₀ := by
        rw [← hcard₀']
        exact Finset.card_pos.mpr ⟨b₀, hb₀⟩
      have hle1 : B₁.card ≤ (B₀.erase b₀).card := Finset.card_image_le
      have hle2 : (B₀.erase b₀).card = d₀ - 1 := by rw [Finset.card_erase_of_mem hb₀, hcard₀']
      omega
    exact Nat.find_min hexP hcard_lt ⟨g₀ ∘ g₁, B₁, hg₀.comp hg₁, rfl, hspan₁⟩
  obtain ⟨h₁, F, k, c, hh₁, hF_mono, hk, hF_sub, heq⟩ :=
    exists_wallaceMonotoneFamily_fin_sub_span (fun i ↦ r i ∘ g₀) (fun i n ↦ hr i (g₀ n))
  have hF_strong : F ∈ wallaceStronglyIndepFamily := by
    refine ⟨hF_mono, fun coeff hinf ↦ ?_⟩
    have hinsert_sub : ∀ x : (insert one F : Finset (ℕ → ℚ)),
        ∃ w ∈ Submodule.span ℚ (B₀ : Set (ℕ → ℚ)), x.1 = w ∘ h₁ := by
      intro x
      have hx_span :
          x.1 ∈ Submodule.span ℚ (insert one (Set.range fun i : Fin m ↦ (r i ∘ g₀) ∘ h₁)) := by
        rcases Finset.mem_insert.mp x.2 with hx1 | hxF
        · rw [hx1]
          exact Submodule.subset_span (Set.mem_insert _ _)
        · exact hF_sub hxF
      let compH₁ : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) :=
        { toFun u := u ∘ h₁, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      have hsub_map :
          Submodule.span ℚ (insert one (Set.range fun i : Fin m ↦ (r i ∘ g₀) ∘ h₁)) ≤
            (Submodule.span ℚ (B₀ : Set (ℕ → ℚ))).map compH₁ := by
        rw [Submodule.span_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, rfl⟩
        · exact ⟨one ∘ g₀, hspan₀ one (Finset.mem_insert_self _ _), rfl⟩
        · refine ⟨r i ∘ g₀, hspan₀ (r i) (Finset.mem_insert_of_mem ?_), rfl⟩
          exact Finset.mem_image_of_mem r (Finset.mem_univ i)
      obtain ⟨w, hwB₀, hwx⟩ := hsub_map hx_span
      exact ⟨w, hwB₀, hwx.symm⟩
    choose w hwB₀ hwx using hinsert_sub
    let w_tot : ℕ → ℚ := ∑ x : (insert one F : Finset (ℕ → ℚ)), coeff x • w x
    have hw_tot_mem : w_tot ∈ Submodule.span ℚ (B₀ : Set (ℕ → ℚ)) :=
      Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ (coeff x) (hwB₀ x)
    have hw_comp : ∀ n : ℕ, w_tot (h₁ n) = ∑ x, coeff x * x.1 n := fun n ↦ by
      simp only [w_tot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hwx x, Function.comp_apply]
    have hinf_w : {m : ℕ | w_tot m = 0}.Infinite := by
      refine (hinf.image hh₁.injective.injOn).mono ?_
      rintro _ ⟨n, hn, rfl⟩
      rw [Set.mem_ofPred_eq, hw_comp n]
      exact hn
    have hw_zero : w_tot = 0 := hno_inf_zero w_tot hw_tot_mem hinf_w
    have hcomb_zero : ∑ x : (insert one F : Finset (ℕ → ℚ)), coeff x • x.1 = 0 := by
      funext n
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hw_comp n, hw_zero, Pi.zero_apply]
    funext x
    exact (linearIndependent_iff'.mp hF_mono.2.2) Finset.univ coeff hcomb_zero x (Finset.mem_univ x)
  exact ⟨g₀ ∘ h₁, F, k, c, hg₀.comp hh₁, hF_strong, hk, heq⟩

/-- Three non-negative rational sequences admit a common strictly increasing index subsequence `h`,
a strong family `F ∈ wallaceStronglyIndepFamily`, non-negative constants `k₁, k₂, k₃`, and rational
coefficients `a, b, c` expressing each subsequence as `k_i + ∑ f ∈ F, coeff f * f n`. -/
theorem prop_wallace_three_seq_strong (r₁ r₂ r₃ : ℕ → ℚ)
    (hr₁ : ∀ n, 0 ≤ r₁ n) (hr₂ : ∀ n, 0 ≤ r₂ n) (hr₃ : ∀ n, 0 ≤ r₃ n) :
    ∃ (h : ℕ → ℕ) (F : Finset (ℕ → ℚ)) (k₁ k₂ k₃ : ℚ) (a b c : (ℕ → ℚ) → ℚ),
      StrictMono h ∧ F ∈ wallaceStronglyIndepFamily ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 0 ≤ k₃ ∧
      (∀ n, r₁ (h n) = k₁ + ∑ f ∈ F, a f * f n) ∧
      (∀ n, r₂ (h n) = k₂ + ∑ f ∈ F, b f * f n) ∧
      (∀ n, r₃ (h n) = k₃ + ∑ f ∈ F, c f * f n) := by
  let r : Fin 3 → ℕ → ℚ := ![r₁, r₂, r₃]
  have hr : ∀ i n, 0 ≤ r i n := by
    intro i n
    fin_cases i
    · exact hr₁ n
    · exact hr₂ n
    · exact hr₃ n
  obtain ⟨h, F, k, coeff, hh, hF, hk, heq⟩ := exists_wallaceStronglyIndepFamily_fin r hr
  exact ⟨h, F, k 0, k 1, k 2, coeff 0, coeff 1, coeff 2, hh, hF, hk 0, hk 1, hk 2,
    heq 0, heq 1, heq 2⟩

/-- Explicit pair of strictly increasing rational sequences in `wallaceMonotoneFamily` whose
coordinate embeddings `n ↦ f n • chi a₀` cannot simultaneously converge along any free ultrafilter
into `suppSubmodule {a₀}ᶜ` in any Hausdorff topological group topology on `κ →₀ ℚ`. -/
theorem counterexample_lemaW3_literal_H :
    let f₁ : ℕ → ℚ := fun n ↦ (n : ℚ)
    let f₂ : ℕ → ℚ := fun n ↦ if n = 0 then 0 else (n : ℚ) + 1
    ({f₁, f₂} : Finset (ℕ → ℚ)) ∈ wallaceMonotoneFamily ∧
      ∀ {κ : Type*} (a₀ : κ) {p : Ultrafilter ℕ}, p.IsFree →
        ∀ [TopologicalSpace (κ →₀ ℚ)] [T2Space (κ →₀ ℚ)] [IsTopologicalAddGroup (κ →₀ ℚ)],
          ¬ ((∃ y₁ ∈ suppSubmodule ({a₀}ᶜ : Set κ),
                Filter.Tendsto (fun n ↦ f₁ n • chi a₀) (p : Filter ℕ) (nhds y₁)) ∧
             (∃ y₂ ∈ suppSubmodule ({a₀}ᶜ : Set κ),
                Filter.Tendsto (fun n ↦ f₂ n • chi a₀) (p : Filter ℕ) (nhds y₂))) := by
  dsimp only
  let f₁ : ℕ → ℚ := fun n ↦ (n : ℚ)
  let f₂ : ℕ → ℚ := fun n ↦ if n = 0 then 0 else (n : ℚ) + 1
  have hf₁ : StrictMono f₁ := fun _ _ hab ↦ Nat.cast_lt.mpr hab
  have hf₂ : StrictMono f₂ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    cases n with
    | zero => norm_num [f₂]
    | succ m =>
      simp only [f₂, Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      linarith
  have h1_ne_f₁ : (fun _ : ℕ ↦ (1 : ℚ)) ≠ f₁ := fun h ↦ by
    have := congrFun h 0
    norm_num [f₁] at this
  have h1_ne_f₂ : (fun _ : ℕ ↦ (1 : ℚ)) ≠ f₂ := fun h ↦ by
    have := congrFun h 0
    norm_num [f₂] at this
  have hf₁_ne_f₂ : f₁ ≠ f₂ := fun h ↦ by
    have := congrFun h 1
    norm_num [f₁, f₂] at this
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact Or.inl hf₁
      · rw [Finset.mem_singleton.mp hf']
        exact Or.inl hf₂
    · intro hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact h1_ne_f₁ h1
      · exact h1_ne_f₂ (Finset.mem_singleton.mp h2)
    · rw [linearIndependent_iff']
      intro s g hg i hi
      let S : Finset (ℕ → ℚ) := insert (fun _ : ℕ ↦ (1 : ℚ)) {f₁, f₂}
      let x₀ : S := ⟨fun _ ↦ 1, by simp [S]⟩
      let x₁ : S := ⟨f₁, by simp [S]⟩
      let x₂ : S := ⟨f₂, by simp [S]⟩
      have hx01 : x₀ ≠ x₁ := fun h ↦ h1_ne_f₁ (congrArg Subtype.val h)
      have hx02 : x₀ ≠ x₂ := fun h ↦ h1_ne_f₂ (congrArg Subtype.val h)
      have hx12 : x₁ ≠ x₂ := fun h ↦ hf₁_ne_f₂ (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset S) = {x₀, x₁, x₂} := by
        ext ⟨u, hu⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.mp hu'')))
      have hsum : ∑ x ∈ (Finset.univ : Finset S), (if x ∈ s then g x else 0) • x.1 = 0 := by
        calc ∑ x, (if x ∈ s then g x else 0) • x.1
            = ∑ x, if x ∈ s then g x • x.1 else 0 :=
              Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
          _ = ∑ x ∈ Finset.univ ∩ s, g x • x.1 := Finset.sum_ite_mem _ _ _
          _ = ∑ x ∈ s, g x • x.1 := by rw [Finset.univ_inter]
          _ = 0 := hg
      rw [huniv, Finset.sum_insert (by simp [hx01, hx02]), Finset.sum_pair hx12] at hsum
      set c₀ : ℚ := if x₀ ∈ s then g x₀ else 0
      set c₁ : ℚ := if x₁ ∈ s then g x₁ else 0
      set c₂ : ℚ := if x₂ ∈ s then g x₂ else 0
      have hev0 := congrFun hsum 0
      have hev1 := congrFun hsum 1
      have hev2 := congrFun hsum 2
      norm_num [x₀, x₁, x₂, f₁, f₂] at hev0 hev1 hev2
      have hc₀ : c₀ = 0 := by linarith
      have hc₁ : c₁ = 0 := by linarith
      have hc₂ : c₂ = 0 := by linarith
      have hi_mem : i = x₀ ∨ i = x₁ ∨ i = x₂ := by
        have : i ∈ ({x₀, x₁, x₂} : Finset S) := huniv ▸ Finset.mem_univ i
        simpa using this
      rcases hi_mem with rfl | rfl | rfl
      · simpa [c₀, hi] using hc₀
      · simpa [c₁, hi] using hc₁
      · simpa [c₂, hi] using hc₂
  · intro κ a₀ p hp _ _ _ ⟨⟨y₁, hy₁, hlim₁⟩, ⟨y₂, hy₂, hlim₂⟩⟩
    have hsub_lim :
        Filter.Tendsto (fun n ↦ f₂ n • chi a₀ - f₁ n • chi a₀) (p : Filter ℕ)
          (nhds (y₂ - y₁)) :=
      hlim₂.sub hlim₁
    have hev_eq :
        (fun n ↦ f₂ n • chi a₀ - f₁ n • chi a₀) =ᶠ[(p : Filter ℕ)] (fun _ ↦ chi a₀) := by
      filter_upwards [hp.le_atTop (Filter.mem_atTop 1)] with n hn
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      have hf₂n : f₂ n = f₁ n + 1 := by simp [f₁, f₂, hn0]
      rw [hf₂n, add_smul, one_smul, add_sub_cancel_left]
    have hy_eq : y₂ - y₁ = chi a₀ :=
      tendsto_nhds_unique_of_eventuallyEq hsub_lim tendsto_const_nhds hev_eq
    have hy_supp : y₂ - y₁ ∈ suppSubmodule ({a₀}ᶜ : Set κ) :=
      (suppSubmodule ({a₀}ᶜ : Set κ)).sub_mem hy₂ hy₁
    have ha₀_not : a₀ ∉ (y₂ - y₁).support := fun hmem ↦ hy_supp hmem rfl
    have h0 : (y₂ - y₁) a₀ = 0 := Finsupp.notMem_support_iff.mp ha₀_not
    have h1 : chi a₀ a₀ = 1 := Finsupp.single_eq_same
    rw [hy_eq, h1] at h0
    exact one_ne_zero h0

end Papers.arxiv_2210_08688
