module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.JohnsonElias
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Constant Weight Codes, Inner-Product Distance, and Combinatorial Matrices

Formalization of Sections I, III-A (Theorems 1–2 and $\mathbf{P}(n, w)$), and III-B (Theorem 3 /
`\label{thm:uniformity}`) of Kein Yukiyoshi and Naoki Ishikawa,
*Quantum Search Algorithm for Binary Constant Weight Codes* (`arXiv:2211.04637v1`):

1. **Binary constant weight codes and inner-product Hamming distance**:
   - `Papers.«arxiv-2211.04637».binaryDot`: inner product $\langle \mathbf{c}_m, \mathbf{c}_{m'}
     \rangle = \sum_{i=0}^{n-1} c_{m,i} c_{m',i}$ on binary words `Fin n → ZMod 2`.
   - `Papers.«arxiv-2211.04637».IsConstantWeightCode`: binary constant-weight code condition
     $(n, w, M, d)$ on `Finset (Fin n → ZMod 2)` and equivalence with `TauCeti` extremal sizes
     `TauCeti.maxHammingConstWeightCodeCard 2 n d w`.
   - `Papers.«arxiv-2211.04637».hammingDist_eq_two_mul_sub_binaryDot`: Theorem 1 establishing
     $d(\mathbf{c}_m, \mathbf{c}_{m'}) = 2(w - \langle \mathbf{c}_m, \mathbf{c}_{m'} \rangle)$,
     evenness of pairwise Hamming distances, and the minimum-distance formula.
2. **Power-sum minimum-distance objective (Theorem 2)**:
   - `Papers.«arxiv-2211.04637».quboExp`: exponential weight
     $l = \lfloor \log \binom{M}{2} / \log(1 + \frac{2}{2w - d}) + 1 \rfloor$ and repaired
     logarithmic bound `quboExp_le_linear_log`.
   - `Papers.«arxiv-2211.04637».isConstantWeightCode_of_minimizes_powSum`: Theorem 2 showing every
     minimizer of $s(\mathcal{C}) = \sum_{m < m'} \langle \mathbf{c}_m, \mathbf{c}_{m'} \rangle^l$
     has minimum distance at least $d$ (plus the $d = 2w$ bound $M \le \lfloor n / w \rfloor$).
3. **Combinatorial matrix $\mathbf{P}(n, w)$ and column-permutation uniformity (Theorem 3)**:
   - `Papers.«arxiv-2211.04637».combRow`, `Papers.«arxiv-2211.04637».combRowEquiv`,
     `Papers.«arxiv-2211.04637».combRow_zero`: recursive combinatorial matrix
     $\mathbf{P}(n, w) \in \mathbb{F}_2^{\binom{n}{w} \times n}$ bijecting with all length-`n`,
     weight-`w` binary words.
   - `Papers.«arxiv-2211.04637».exists_isConstantWeightCode_mem_of_exists`: Theorem 3
     (`\label{thm:uniformity}`) showing any feasible $(n, w, M, d)$ parameter tuple admits a code
     containing any prescribed weight-$w$ codeword via column permutation.

## Source correspondence

- `main.tex` (`arXiv:2211.04637v1`):
  - Section I & Table I (`\label{table:sym}`): `binaryDot`, `IsConstantWeightCode`,
    `exists_isConstantWeightCode_iff_le_maxCard`.
  - Section III-A (Theorem 1 / `\label{eq:hamming_distance}`, Theorem 2 / `\label{eq:minimize}`,
    eqs. `(14)`–`(26)`, `(30)`): `hammingDist_eq_two_mul_sub_binaryDot`, `quboExp`,
    `isConstantWeightCode_of_minimizes_powSum`, `combRow`, `combRowEquiv`.
  - Section III-B (`\label{thm:uniformity}`, eq. `(39)` / `\label{eq:l_upper}`):
    `exists_isConstantWeightCode_mem_of_exists`, `quboExp_le_linear_log`.

## Formalization notes

- In `main.tex` (`arXiv:2211.04637v1`), Section III-A Theorem 2
  writes $d \ne 2w$ while treating $d = 2w$ separately in its footnote;
  `isConstantWeightCode_of_minimizes_powSum` assumes $d < 2w$ and
  `card_le_div_of_dist_eq_two_mul_weight` proves the $d = 2w$ bound $M \le \lfloor n / w \rfloor$.
- In Section III-B eq. `(39)` (`\label{eq:l_upper}`), the bound
  $l \le \lfloor \frac{1}{2} \log \binom{M}{2} + 1 \rfloor$ fails when $d < 2w$ because
  $\log(1 + \frac{2}{2w - d}) \le \log 3 < 2$; `quboExp_le_linear_log` establishes the repaired
  bound $l \le \lfloor \frac{2w - d + 2}{2} \log \binom{M}{2} + 1 \rfloor$.
-/

@[expose] public section

namespace Papers.arxiv_2211_04637

open Finset

/-! ### Binary Inner Product and Constant Weight Codes -/

section BinaryInnerProduct

/-- Integer-valued inner product $\langle u, v \rangle = \sum_{i=0}^{n-1} u_i v_i$ of two
length-`n` binary words over `ZMod 2`. -/
def binaryDot {n : ℕ} (u v : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (u i).val * (v i).val

lemma binaryDot_def {n : ℕ} (u v : Fin n → ZMod 2) :
    binaryDot u v = ∑ i : Fin n, (u i).val * (v i).val := rfl

@[grind =]
lemma binaryDot_apply {n : ℕ} (u v : Fin n → ZMod 2) :
    binaryDot u v = ∑ i : Fin n, (u i).val * (v i).val := rfl

/-- Symmetry of the binary inner product. -/
theorem binaryDot_comm {n : ℕ} (u v : Fin n → ZMod 2) : binaryDot u v = binaryDot v u := by
  simp only [binaryDot_def, mul_comm]

private lemma zmod2_mul_self (a : ZMod 2) :
    a.val * a.val = if a ≠ 0 then 1 else 0 := by
  fin_cases a <;> decide

private lemma zmod2_mul_eq (a b : ZMod 2) :
    a.val * b.val = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_val_eq_ite (a : ZMod 2) :
    a.val = if a ≠ 0 then 1 else 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- Self inner product of a binary word equals its Hamming weight. -/
@[simp]
theorem binaryDot_self {n : ℕ} (u : Fin n → ZMod 2) : binaryDot u u = hammingNorm u := by
  simp only [binaryDot_def, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ zmod2_mul_self (u i)

/-- The binary inner product counts the common nonzero coordinates of `u` and `v`. -/
theorem binaryDot_eq_card_filter {n : ℕ} (u v : Fin n → ZMod 2) :
    binaryDot u v = (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i ≠ 0).card := by
  simp only [binaryDot_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ zmod2_mul_eq (u i) (v i)

/-- Coordinatewise identity $u_i \ne v_i \iff u_i + v_i - 2 u_i v_i = 1$ in `ℕ`. -/
private lemma zmod2_ne_add_two_mul (a b : ZMod 2) :
    (if a ≠ b then (1 : ℕ) else 0) + 2 * (a.val * b.val) = a.val + b.val := by
  fin_cases a <;> fin_cases b <;> decide

/-- Inner-product Hamming distance relation: if `u` and `v` are binary words of equal Hamming
weight `w`, then $d(u, v) + 2\langle u, v \rangle = 2w$. -/
theorem hammingDist_add_two_mul_binaryDot {n w : ℕ} {u v : Fin n → ZMod 2}
    (hu : hammingNorm u = w) (hv : hammingNorm v = w) :
    hammingDist u v + 2 * binaryDot u v = 2 * w := by
  have hnorm_sum : ∀ x : Fin n → ZMod 2, hammingNorm x = ∑ i : Fin n, (x i).val := fun x ↦ by
    simp only [hammingNorm, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ (zmod2_val_eq_ite (x i)).symm
  rw [hammingDist, Finset.card_filter, binaryDot_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [zmod2_ne_add_two_mul]
  rw [Finset.sum_add_distrib, ← hnorm_sum u, ← hnorm_sum v, hu, hv, two_mul]

/-- The binary inner product of two weight-`w` words is at most `w`. -/
theorem binaryDot_le_of_hammingNorm_eq {n w : ℕ} {u v : Fin n → ZMod 2}
    (hu : hammingNorm u = w) (hv : hammingNorm v = w) :
    binaryDot u v ≤ w := by
  have h := hammingDist_add_two_mul_binaryDot hu hv
  omega

/-- Inner-product Hamming distance identity (natural-number subtraction form): for weight-`w`
binary words `u` and `v`, $d(u, v) = 2(w - \langle u, v \rangle)$. -/
theorem hammingDist_eq_two_mul_sub_binaryDot {n w : ℕ} {u v : Fin n → ZMod 2}
    (hu : hammingNorm u = w) (hv : hammingNorm v = w) :
    hammingDist u v = 2 * (w - binaryDot u v) := by
  have h := hammingDist_add_two_mul_binaryDot hu hv
  omega

/-- Inner-product Hamming distance identity (real-valued form): for weight-`w` binary words `u` and
`v`, $(d(u, v) : \mathbb{R}) = 2(w - \langle u, v \rangle)$. -/
theorem hammingDist_eq_two_mul_sub_binaryDot_real {n w : ℕ} {u v : Fin n → ZMod 2}
    (hu : hammingNorm u = w) (hv : hammingNorm v = w) :
    (hammingDist u v : ℝ) = 2 * ((w : ℝ) - (binaryDot u v : ℝ)) := by
  have hle : binaryDot u v ≤ w := binaryDot_le_of_hammingNorm_eq hu hv
  rw [hammingDist_eq_two_mul_sub_binaryDot hu hv]
  push_cast [hle]
  ring

/-- Every pair of equal-weight binary words has even Hamming distance. -/
theorem even_hammingDist_of_hammingNorm_eq {n : ℕ} {u v : Fin n → ZMod 2}
    (h : hammingNorm u = hammingNorm v) : Even (hammingDist u v) := by
  rw [hammingDist_eq_two_mul_sub_binaryDot rfl h.symm]
  exact ⟨hammingNorm u - binaryDot u v, two_mul _⟩

/-- Unconditional distance threshold equivalence without `ℕ` subtraction truncation. -/
theorem le_hammingDist_iff_add_binaryDot_le {n w d : ℕ} {u v : Fin n → ZMod 2}
    (hu : hammingNorm u = w) (hv : hammingNorm v = w) :
    d ≤ hammingDist u v ↔ d + 2 * binaryDot u v ≤ 2 * w := by
  have h := hammingDist_add_two_mul_binaryDot hu hv
  omega

/-- Distance threshold equivalence: for `d ≤ 2 * w`, `d ≤ hammingDist u v` iff
`binaryDot u v ≤ w - (d + 1) / 2`. -/
theorem le_hammingDist_iff_binaryDot_le {n w d : ℕ} {u v : Fin n → ZMod 2}
    (hdw : d ≤ 2 * w) (hu : hammingNorm u = w) (hv : hammingNorm v = w) :
    d ≤ hammingDist u v ↔ binaryDot u v ≤ w - (d + 1) / 2 := by
  have h := hammingDist_add_two_mul_binaryDot hu hv
  have hle := binaryDot_le_of_hammingNorm_eq hu hv
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have hk : (2 * k + 1) / 2 = k := by omega
    rw [hk]
    omega
  · have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hk]
    omega

/-- Real-valued distance threshold equivalence: `d ≤ hammingDist u v` iff
`(binaryDot u v : ℝ) ≤ w - d / 2`. -/
theorem le_hammingDist_iff_binaryDot_le_real {n w d : ℕ} {u v : Fin n → ZMod 2}
    (hu : hammingNorm u = w) (hv : hammingNorm v = w) :
    d ≤ hammingDist u v ↔ (binaryDot u v : ℝ) ≤ (w : ℝ) - (d : ℝ) / 2 := by
  have hle : binaryDot u v ≤ w := binaryDot_le_of_hammingNorm_eq hu hv
  constructor
  · intro hd
    have h1 : (d : ℝ) ≤ (hammingDist u v : ℝ) := by exact_mod_cast hd
    rw [hammingDist_eq_two_mul_sub_binaryDot_real hu hv] at h1
    linarith
  · intro hdot
    have h1 : (d : ℝ) ≤ (hammingDist u v : ℝ) := by
      rw [hammingDist_eq_two_mul_sub_binaryDot_real hu hv]
      linarith
    exact_mod_cast h1

/-- Inner-product characterization of minimum distance: for a code `C` of constant weight `w`,
`d ≤ hammingDist x y` for all distinct `x, y ∈ C` if and only if every pairwise inner product is at
most `w - d / 2` in `ℝ`. -/
theorem forall_le_hammingDist_iff_forall_binaryDot_le {n w d : ℕ}
    (C : Finset (Fin n → ZMod 2)) (hw : ∀ c ∈ C, hammingNorm c = w) :
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (binaryDot x y : ℝ) ≤ (w : ℝ) - (d : ℝ) / 2 := by
  refine forall₅_congr fun x hx y hy _ ↦ ?_
  exact le_hammingDist_iff_binaryDot_le_real (hw x hx) (hw y hy)

end BinaryInnerProduct

/-! ### Constant-Weight Code Condition $(n, w, M, d)$ and Power-Sum Objective -/

section PowerSumTheorem

/-- Binary constant-weight code condition $(n, w, M, d)$: `C` is a set of `M` binary words of
length `n`, each of Hamming weight `w`, with pairwise Hamming distance at least `d`. -/
def IsConstantWeightCode (n w M d : ℕ) (C : Finset (Fin n → ZMod 2)) : Prop :=
  C.card = M ∧ (∀ c ∈ C, hammingNorm c = w) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

lemma isConstantWeightCode_def (n w M d : ℕ) (C : Finset (Fin n → ZMod 2)) :
    IsConstantWeightCode n w M d C =
      (C.card = M ∧ (∀ c ∈ C, hammingNorm c = w) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) := rfl

@[simp, grind =]
lemma isConstantWeightCode_iff (n w M d : ℕ) (C : Finset (Fin n → ZMod 2)) :
    IsConstantWeightCode n w M d C ↔
      C.card = M ∧ (∀ c ∈ C, hammingNorm c = w) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := Iff.rfl

/-- Bridge to `TauCeti.maxHammingConstWeightCodeCard` ($A(n, d, w)$): a code satisfying
`IsConstantWeightCode n w M d C` exists if and only if
`M ≤ TauCeti.maxHammingConstWeightCodeCard 2 n d w`. -/
theorem exists_isConstantWeightCode_iff_le_maxCard {n w M d : ℕ} :
    (∃ C : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C) ↔
      M ≤ TauCeti.maxHammingConstWeightCodeCard 2 n d w := by
  classical
  constructor
  · rintro ⟨C, hcard, hw, hd⟩
    have hle := TauCeti.card_le_maxHammingConstWeightCodeCard
      (q := 2) (n := n) (d := d) (w := w) hw hd (Fintype.card_fin n) (ZMod.card 2)
    omega
  · intro hle
    obtain ⟨C₀, hw₀, hd₀, hcard₀⟩ := TauCeti.exists_hammingConstWeightCode_card_eq (q := 2) n d w
    have hM_le_C₀ : M ≤ C₀.card := hcard₀ ▸ hle
    obtain ⟨C', hC'_sub, hC'_card⟩ := Finset.exists_subset_card_eq hM_le_C₀
    let σ : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).symm.toEquiv
    let Φ := TauCeti.hammingIsometry (Equiv.refl (Fin n)) (fun _ ↦ σ)
    refine ⟨C'.image Φ, ?_, ?_, ?_⟩
    · rw [TauCeti.card_image_hammingIsometry, hC'_card]
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      rw [TauCeti.hammingNorm_hammingIsometry _ _ (fun _ ↦ by
        change (ZMod.finEquiv 2).symm 0 = 0; simp),
        hw₀ x (hC'_sub hx)]
    · intro x hx y hy hne
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      rw [TauCeti.hammingDist_hammingIsometry]
      exact hd₀ x' (hC'_sub hx') y' (hC'_sub hy') (fun heq ↦ hne (congrArg Φ heq))

/-- Maximum-distance cardinality bound: when $d = 2w$ and $w \ge 1$, distinct codewords in a
constant-weight code have disjoint supports, so $M \le \lfloor n / w \rfloor$. -/
theorem card_le_div_of_dist_eq_two_mul_weight {n w M : ℕ} (hw : 1 ≤ w)
    {C : Finset (Fin n → ZMod 2)} (hC : IsConstantWeightCode n w M (2 * w) C) :
    M ≤ n / w := by
  rcases hC with ⟨rfl, hwt, hd⟩
  have hdisj : (C : Set (Fin n → ZMod 2)).PairwiseDisjoint
      (fun c ↦ Finset.univ.filter fun i ↦ c i ≠ 0) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hxi hyi
    have hdot_pos : 1 ≤ binaryDot x y := by
      rw [binaryDot_eq_card_filter]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (Finset.mem_filter.mp hxi).2, (Finset.mem_filter.mp hyi).2⟩⟩
    have hdist := hammingDist_add_two_mul_binaryDot (hwt x hx) (hwt y hy)
    have hdxy := hd x hx y hy hxy
    omega
  have hcard_biUnion : (C.biUnion fun c ↦ Finset.univ.filter fun i ↦ c i ≠ 0).card =
      C.card * w := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ c ∈ C, (Finset.univ.filter fun i ↦ c i ≠ 0).card = ∑ _c ∈ C, w :=
      Finset.sum_congr rfl fun c hc ↦ hwt c hc
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have hle_n : C.card * w ≤ n := by
    rw [← hcard_biUnion]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact (Nat.le_div_iff_mul_le hw).mpr hle_n

/-- Exponential inner-product weight $l = \left\lfloor \frac{\log \binom{M}{2}}{\log\left(1 +
\frac{2}{2w - d}\right)} + 1 \right\rfloor$ for power-sum minimum-distance optimization. -/
noncomputable def quboExp (w M d : ℕ) : ℕ :=
  Nat.floor (Real.log (Nat.choose M 2 : ℝ) /
    Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) + 1)

lemma quboExp_def (w M d : ℕ) :
    quboExp w M d = Nat.floor (Real.log (Nat.choose M 2 : ℝ) /
      Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) + 1) := rfl

/-- When $d < 2w$ and $M \ge 2$, the exponent `quboExp w M d` is at least `1`. -/
theorem one_le_quboExp {w M d : ℕ} (hM : 2 ≤ M) (hdw : d < 2 * w) :
    1 ≤ quboExp w M d := by
  rw [quboExp_def]
  have hchoose : (1 : ℝ) ≤ (Nat.choose M 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ M)
  have h2wd_pos : (0 : ℝ) < 2 * (w : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have harg_gt : (1 : ℝ) < 1 + 2 / (2 * (w : ℝ) - (d : ℝ)) := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) h2wd_pos]
  have hnum_nonneg : 0 ≤ Real.log (Nat.choose M 2 : ℝ) := Real.log_nonneg hchoose
  have hden_pos : 0 < Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) := Real.log_pos harg_gt
  have hdiv_nonneg : 0 ≤ Real.log (Nat.choose M 2 : ℝ) /
      Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) := div_nonneg hnum_nonneg hden_pos.le
  exact Nat.le_floor (by push_cast; linarith)

/-- Logarithmic upper bound on `quboExp w M d`: for $d < 2w$ and $M \ge 2$, since
$\log(1 + \frac{2}{2w - d}) \ge \frac{2}{2w - d + 2}$, we have
$l \le \lfloor \frac{2w - d + 2}{2} \log \binom{M}{2} + 1 \rfloor$. -/
theorem quboExp_le_linear_log {w M d : ℕ} (hdw : d < 2 * w) (hM : 2 ≤ M) :
    quboExp w M d ≤
      Nat.floor (((2 * (w : ℝ) - (d : ℝ) + 2) / 2) * Real.log (Nat.choose M 2 : ℝ) + 1) := by
  rw [quboExp_def]
  refine Nat.floor_mono ?_
  have h2wd_pos : (0 : ℝ) < 2 * (w : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have harg_pos : 0 < 1 + 2 / (2 * (w : ℝ) - (d : ℝ)) := by positivity
  have hlog_lb : 2 / (2 * (w : ℝ) - (d : ℝ) + 2) ≤
      Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) := by
    have h1 := Real.one_sub_inv_le_log_of_pos harg_pos
    have heq : 1 - (1 + 2 / (2 * (w : ℝ) - (d : ℝ)))⁻¹ =
        2 / (2 * (w : ℝ) - (d : ℝ) + 2) := by
      have hne1 : 2 * (w : ℝ) - (d : ℝ) ≠ 0 := ne_of_gt h2wd_pos
      have hne2 : 2 * (w : ℝ) - (d : ℝ) + 2 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    linarith
  have hchoose_ge : (1 : ℝ) ≤ (Nat.choose M 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ M)
  have hnum_nonneg : 0 ≤ Real.log (Nat.choose M 2 : ℝ) := Real.log_nonneg hchoose_ge
  have hlb_pos : 0 < 2 / (2 * (w : ℝ) - (d : ℝ) + 2) := by positivity
  have hdiv : Real.log (Nat.choose M 2 : ℝ) / Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) ≤
      Real.log (Nat.choose M 2 : ℝ) / (2 / (2 * (w : ℝ) - (d : ℝ) + 2)) :=
    div_le_div_of_nonneg_left hnum_nonneg hlb_pos hlog_lb
  have heq_rhs : Real.log (Nat.choose M 2 : ℝ) / (2 / (2 * (w : ℝ) - (d : ℝ) + 2)) =
      ((2 * (w : ℝ) - (d : ℝ) + 2) / 2) * Real.log (Nat.choose M 2 : ℝ) := by
    have hne2 : 2 * (w : ℝ) - (d : ℝ) + 2 ≠ 0 := by linarith
    field_simp [hne2]
  linarith

/-- Strict threshold inequality for `l = quboExp w M d`: for `k = (d + 1) / 2`,
`Nat.choose M 2 * (w - k : ℝ) ^ l < (w - k + 1 : ℝ) ^ l` whenever `d < 2w` and `2 ≤ M`. -/
theorem choose_mul_pow_quboExp_lt {w M d : ℕ} (hdw : d < 2 * w) (hM : 2 ≤ M) :
    (Nat.choose M 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d <
      (((w - (d + 1) / 2 : ℕ) : ℝ) + 1) ^ quboExp w M d := by
  set k : ℕ := (d + 1) / 2
  set l : ℕ := quboExp w M d
  have hl_pos : 1 ≤ l := one_le_quboExp hM hdw
  have hk_le_w : k ≤ w := by omega
  rcases eq_or_lt_of_le hk_le_w with hkw | hk_lt_w
  · have hsub0 : w - k = 0 := by omega
    rw [hsub0, Nat.cast_zero, zero_pow (by omega), mul_zero, zero_add, one_pow]
    exact zero_lt_one
  · have hwk_pos : (0 : ℝ) < ((w - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < w - k)
    have h2wd_pos : (0 : ℝ) < 2 * (w : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < 2 * (w : ℝ) := by exact_mod_cast hdw
      linarith
    have h2wd_le : (2 : ℝ) * ((w - k : ℕ) : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
      rw [Nat.cast_sub hk_le_w]
      have hk_real : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * k)
      linarith
    have hbase_le : 1 + 2 / (2 * (w : ℝ) - (d : ℝ)) ≤
        (((w - k : ℕ) : ℝ) + 1) / ((w - k : ℕ) : ℝ) := by
      have hdiv_le : 2 / (2 * (w : ℝ) - (d : ℝ)) ≤ 1 / ((w - k : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ h2wd_pos hwk_pos, one_mul]
        linarith
      have heq : (((w - k : ℕ) : ℝ) + 1) / ((w - k : ℕ) : ℝ) =
          1 + 1 / ((w - k : ℕ) : ℝ) := by
        field_simp [ne_of_gt hwk_pos]
      linarith
    have h1_lt_base : (1 : ℝ) < 1 + 2 / (2 * (w : ℝ) - (d : ℝ)) := by
      linarith [div_pos (by norm_num : (0 : ℝ) < 2) h2wd_pos]
    have hlog_base_pos : 0 < Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) :=
      Real.log_pos h1_lt_base
    have hlog_le : Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) ≤
        Real.log ((((w - k : ℕ) : ℝ) + 1) / ((w - k : ℕ) : ℝ)) :=
      Real.log_le_log (by linarith) hbase_le
    have hl_gt : Real.log (Nat.choose M 2 : ℝ) /
        Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) < (l : ℝ) := by
      have h := Nat.lt_floor_add_one (Real.log (Nat.choose M 2 : ℝ) /
        Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) + 1)
      rw [← quboExp_def] at h
      linarith
    have hmul_lt : Real.log (Nat.choose M 2 : ℝ) <
        (l : ℝ) * Real.log ((((w - k : ℕ) : ℝ) + 1) / ((w - k : ℕ) : ℝ)) := by
      have h1 : Real.log (Nat.choose M 2 : ℝ) <
          (l : ℝ) * Real.log (1 + 2 / (2 * (w : ℝ) - (d : ℝ))) := by
        rw [div_lt_iff₀ hlog_base_pos] at hl_gt
        simpa [mul_comm] using hl_gt
      have hl_real_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hlog_le hl_real_pos.le)
    have hexp_lt : (Nat.choose M 2 : ℝ) <
        ((((w - k : ℕ) : ℝ) + 1) / ((w - k : ℕ) : ℝ)) ^ l := by
      have hchoose_pos : (0 : ℝ) < (Nat.choose M 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 2 ≤ M)
      have hratio_pos : (0 : ℝ) < (((w - k : ℕ) : ℝ) + 1) / ((w - k : ℕ) : ℝ) := by
        positivity
      rw [← Real.exp_log hchoose_pos, ← Real.exp_log hratio_pos, ← Real.exp_nat_mul]
      exact Real.exp_lt_exp.mpr hmul_lt
    rw [div_pow, lt_div_iff₀ (pow_pos hwk_pos l)] at hexp_lt
    exact hexp_lt

/-- Power-sum objective $s(\mathcal{C}) = \sum_{x \ne y \in \mathcal{C}} \langle x, y \rangle^l$
(equal to $2 \sum_{0 \le m < m' < M} \langle \mathbf{c}_m, \mathbf{c}_{m'} \rangle^l$). -/
noncomputable def powSumObj (w M d : ℕ) {n : ℕ} (C : Finset (Fin n → ZMod 2)) : ℝ :=
  ∑ p ∈ C.offDiag, (binaryDot p.1 p.2 : ℝ) ^ quboExp w M d

lemma powSumObj_def (w M d : ℕ) {n : ℕ} (C : Finset (Fin n → ZMod 2)) :
    powSumObj w M d C = ∑ p ∈ C.offDiag, (binaryDot p.1 p.2 : ℝ) ^ quboExp w M d := rfl

/-- Ordered-index form of `powSumObj`: for an injective enumeration `c : Fin M → Fin n → ZMod 2`
of `C`, `powSumObj` equals $2 \sum_{0 \le m < m' < M} \langle c_m, c_{m'} \rangle^l$. -/
theorem powSumObj_eq_two_mul_sum_lt (w M d : ℕ) {n : ℕ} (c : Fin M → Fin n → ZMod 2)
    (hc : Function.Injective c) :
    powSumObj w M d (Finset.univ.image c) =
      2 * ∑ m : Fin M, ∑ m' ∈ Finset.univ.filter (fun m' : Fin M ↦ m < m'),
        (binaryDot (c m) (c m') : ℝ) ^ quboExp w M d := by
  let f : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ :=
    fun p ↦ (binaryDot p.1 p.2 : ℝ) ^ quboExp w M d
  have hsymm : ∀ x y, f (x, y) = f (y, x) := fun x y ↦ by
    dsimp only [f]; rw [binaryDot_comm]
  let S := Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2
  have hoff : (Finset.univ.image c).offDiag =
      S.image (fun p : Fin M × Fin M ↦ (c p.1, c p.2)) ∪
      S.image (fun p : Fin M × Fin M ↦ (c p.2, c p.1)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_union, S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨m₁, rfl⟩, ⟨m₂, rfl⟩, hne⟩
      have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (congrArg c h)
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · exact Or.inl ⟨(m₁, m₂), hlt, rfl⟩
      · exact Or.inr ⟨(m₂, m₁), hgt, rfl⟩
    · rintro (⟨⟨m₁, m₂⟩, hlt, heq⟩ | ⟨⟨m₁, m₂⟩, hlt, heq⟩) <;>
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      · exact ⟨⟨m₁, rfl⟩, ⟨m₂, rfl⟩, hc.ne (ne_of_lt hlt)⟩
      · exact ⟨⟨m₂, rfl⟩, ⟨m₁, rfl⟩, hc.ne (ne_of_gt hlt)⟩
  have hdisj : Disjoint
      (S.image (fun p : Fin M × Fin M ↦ (c p.1, c p.2)))
      (S.image (fun p : Fin M × Fin M ↦ (c p.2, c p.1))) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hu hv
    rcases Finset.mem_image.mp hu with ⟨⟨m₁, m₂⟩, hm₁₂, h₁⟩
    rcases Finset.mem_image.mp hv with ⟨⟨n₁, n₂⟩, hn₁₂, h₂⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁₂ hn₁₂
    have he1 : c m₁ = c n₂ := (Prod.ext_iff.mp h₁).1.trans (Prod.ext_iff.mp h₂).1.symm
    have he2 : c m₂ = c n₁ := (Prod.ext_iff.mp h₁).2.trans (Prod.ext_iff.mp h₂).2.symm
    have hm1 : m₁ = n₂ := hc he1
    have hm2 : m₂ = n₁ := hc he2
    omega
  have hinj1 : Function.Injective (fun p : Fin M × Fin M ↦ (c p.1, c p.2)) :=
    fun p q h ↦ Prod.ext (hc (Prod.ext_iff.mp h).1) (hc (Prod.ext_iff.mp h).2)
  have hinj2 : Function.Injective (fun p : Fin M × Fin M ↦ (c p.2, c p.1)) :=
    fun p q h ↦ Prod.ext (hc (Prod.ext_iff.mp h).2) (hc (Prod.ext_iff.mp h).1)
  rw [powSumObj_def]
  change ∑ p ∈ (Finset.univ.image c).offDiag, f p = _
  rw [hoff, Finset.sum_union hdisj, Finset.sum_image (fun p _ q _ h ↦ hinj1 h),
    Finset.sum_image (fun p _ q _ h ↦ hinj2 h)]
  have hsum2 : ∑ p ∈ S, f (c p.2, c p.1) = ∑ p ∈ S, f (c p.1, c p.2) :=
    Finset.sum_congr rfl fun p _ ↦ hsymm (c p.2) (c p.1)
  rw [hsum2, ← two_mul]
  congr 1
  have hrhs : (∑ m : Fin M, ∑ m' ∈ Finset.univ.filter (fun m' : Fin M ↦ m < m'),
      f (c m, c m')) =
      ∑ x ∈ (Finset.univ : Finset (Fin M)).sigma
        (fun m ↦ Finset.univ.filter (fun m' : Fin M ↦ m < m')), f (c x.1, c x.2) :=
    Finset.sum_sigma' Finset.univ (fun m : Fin M ↦ Finset.univ.filter (fun m' : Fin M ↦ m < m'))
      (fun m m' ↦ f (c m, c m'))
  change ∑ p ∈ S, f (c p.1, c p.2) = _
  rw [hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨rfl, hb⟩ := Sigma.ext_iff.mp h
    exact Prod.ext rfl (eq_of_heq hb)
  · intro ⟨a, b⟩ hab
    rcases Finset.mem_sigma.mp hab with ⟨_, hb⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩
  · intro ⟨a, b⟩ _; rfl

/-- Power-sum minimum-distance guarantee: assume $d < 2w$, $M \ge 2$, and there exists a binary
constant-weight code satisfying condition $(n, w, M, d)$. Then every constant-weight-$w$ code
$\mathcal{C}^*$ of size $M$ minimizing `powSumObj w M d` satisfies condition $(n, w, M, d)$
(i.e., has minimum Hamming distance at least $d$). -/
theorem isConstantWeightCode_of_minimizes_powSum {n w M d : ℕ} (hdw : d < 2 * w)
    (hM : 2 ≤ M) (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀)
    {C : Finset (Fin n → ZMod 2)} (hC_card : C.card = M) (hC_wt : ∀ c ∈ C, hammingNorm c = w)
    (hmin : ∀ C' : Finset (Fin n → ZMod 2),
      C'.card = M → (∀ c ∈ C', hammingNorm c = w) → powSumObj w M d C ≤ powSumObj w M d C') :
    IsConstantWeightCode n w M d C := by
  refine ⟨hC_card, hC_wt, ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨x₀, hx₀, y₀, hy₀, hxy₀, hdist_lt⟩
  obtain ⟨C₀, hC₀_card, hC₀_wt, hC₀_dist⟩ := hex
  set k : ℕ := (d + 1) / 2
  set l : ℕ := quboExp w M d
  have hk_le_w : k ≤ w := by omega
  have hC₀_ub : powSumObj w M d C₀ ≤
      2 * (Nat.choose M 2 : ℝ) * ((w - k : ℕ) : ℝ) ^ l := by
    rw [powSumObj_def]
    have hterm : ∀ p ∈ C₀.offDiag, (binaryDot p.1 p.2 : ℝ) ^ l ≤ ((w - k : ℕ) : ℝ) ^ l := by
      rintro ⟨u, v⟩ huv
      rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, huv_ne⟩
      have hdot_le : binaryDot u v ≤ w - k :=
        (le_hammingDist_iff_binaryDot_le (by omega : d ≤ 2 * w) (hC₀_wt u hu) (hC₀_wt v hv)).mp
          (hC₀_dist u hu v hv huv_ne)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdot_le) l
    have hsum_le : ∑ p ∈ C₀.offDiag, (binaryDot p.1 p.2 : ℝ) ^ l ≤
        (C₀.offDiag.card : ℝ) * ((w - k : ℕ) : ℝ) ^ l := by
      calc ∑ p ∈ C₀.offDiag, (binaryDot p.1 p.2 : ℝ) ^ l
          ≤ ∑ _p ∈ C₀.offDiag, ((w - k : ℕ) : ℝ) ^ l := Finset.sum_le_sum hterm
        _ = (C₀.offDiag.card : ℝ) * ((w - k : ℕ) : ℝ) ^ l := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_off : C₀.offDiag.card = 2 * Nat.choose M 2 := by
      rw [Finset.offDiag_card, hC₀_card, Nat.choose_two_right]
      have hdiv : 2 * (M * (M - 1) / 2) = M * (M - 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self M)
      rw [hdiv, Nat.mul_sub_left_distrib, mul_one]
    rw [hcard_off, Nat.cast_mul, Nat.cast_ofNat] at hsum_le
    linarith
  have hdot_ge : w - k + 1 ≤ binaryDot x₀ y₀ := by
    have h1 := hammingDist_add_two_mul_binaryDot (hC_wt x₀ hx₀) (hC_wt y₀ hy₀)
    omega
  have hC_lb : 2 * (((w - k : ℕ) : ℝ) + 1) ^ l ≤ powSumObj w M d C := by
    rw [powSumObj_def]
    let p₁ : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (x₀, y₀)
    let p₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (y₀, x₀)
    have hp₁ : p₁ ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨hx₀, hy₀, hxy₀⟩
    have hp₂ : p₂ ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨hy₀, hx₀, hxy₀.symm⟩
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hxy₀ (Prod.ext_iff.mp h).1
    have hpair_le : (binaryDot p₁.1 p₁.2 : ℝ) ^ l + (binaryDot p₂.1 p₂.2 : ℝ) ^ l ≤
        ∑ p ∈ C.offDiag, (binaryDot p.1 p.2 : ℝ) ^ l := by
      have hsub : ({p₁, p₂} : Finset _) ⊆ C.offDiag := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hp₁
        · rw [Finset.mem_singleton.mp hp']; exact hp₂
      have hnonneg : ∀ p ∈ C.offDiag, 0 ≤ (binaryDot p.1 p.2 : ℝ) ^ l :=
        fun p _ ↦ pow_nonneg (Nat.cast_nonneg _) l
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hnonneg p hp
      rw [Finset.sum_pair hp_ne] at h1
      exact h1
    have hterm_lb : (((w - k : ℕ) : ℝ) + 1) ^ l ≤ (binaryDot x₀ y₀ : ℝ) ^ l := by
      refine pow_le_pow_left₀ (by positivity) ?_ l
      exact_mod_cast hdot_ge
    have hterm_lb2 : (((w - k : ℕ) : ℝ) + 1) ^ l ≤ (binaryDot y₀ x₀ : ℝ) ^ l := by
      rw [binaryDot_comm]
      exact hterm_lb
    have hp1_eq : binaryDot p₁.1 p₁.2 = binaryDot x₀ y₀ := rfl
    have hp2_eq : binaryDot p₂.1 p₂.2 = binaryDot y₀ x₀ := rfl
    rw [hp1_eq, hp2_eq] at hpair_le
    linarith
  have hstrict := choose_mul_pow_quboExp_lt hdw hM
  have hle_min := hmin C₀ hC₀_card hC₀_wt
  linarith

end PowerSumTheorem

/-! ### Combinatorial Matrix $\mathbf{P}(n, w)$ and Column-Permutation Uniformity -/

section CombinatorialMatrixAndUniformity

/-- Index decomposition equivalence for the recursive definition of $\mathbf{P}(n, w)$. -/
def combEquiv (n w : ℕ) :
    Fin (Nat.choose (n + 1) (w + 1)) ≃
      Fin (Nat.choose n w) ⊕ Fin (Nat.choose n (w + 1)) :=
  (finCongr (Nat.choose_succ_succ n w)).trans finSumFinEquiv.symm

lemma combEquiv_def (n w : ℕ) :
    combEquiv n w = (finCongr (Nat.choose_succ_succ n w)).trans finSumFinEquiv.symm := rfl

/-- Recursive combinatorial matrix $\mathbf{P}(n, w) \in \mathbb{F}_2^{\binom{n}{w} \times n}$
of all length-`n`, weight-`w` binary words, indexed by $r \in \{0, \dots, \binom{n}{w} - 1\}$. -/
def combRow : (n w : ℕ) → Fin (Nat.choose n w) → Fin n → ZMod 2
  | _, 0, _ => fun _ ↦ (0 : ZMod 2)
  | 0, _ + 1, r => Fin.elim0 (by simpa using r)
  | n + 1, w + 1, r =>
    match combEquiv n w r with
    | Sum.inl r₁ => Fin.cons (1 : ZMod 2) (combRow n w r₁)
    | Sum.inr r₂ => Fin.cons (0 : ZMod 2) (combRow n (w + 1) r₂)

/-- Hamming weight of `Fin.cons a x` on `Fin (n + 1) → ZMod 2`. -/
private lemma hammingNorm_cons {n : ℕ} (a : ZMod 2) (x : Fin n → ZMod 2) :
    hammingNorm (Fin.cons a x : Fin (n + 1) → ZMod 2) =
      (if a = 0 then 0 else 1) + hammingNorm x := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  congr 1
  by_cases ha : a = 0 <;> simp [ha]

/-- Every row of $\mathbf{P}(n, w)$ has Hamming weight `w` whenever `w ≤ n`. -/
theorem hammingNorm_combRow : ∀ {n w : ℕ}, w ≤ n →
    ∀ r : Fin (Nat.choose n w), hammingNorm (combRow n w r) = w
  | n, 0, _, r => by
    have hzero : (fun _ : Fin n ↦ (0 : ZMod 2)) = 0 := rfl
    simp [combRow, hzero]
  | 0, w + 1, hwn, _ => by
    omega
  | n + 1, w + 1, hwn, r => by
    dsimp only [combRow]
    cases he : combEquiv n w r with
    | inl r₁ =>
      simp [hammingNorm_cons, hammingNorm_combRow (by omega) r₁]
      omega
    | inr r₂ =>
      by_cases hle : w + 1 ≤ n
      · rw [hammingNorm_cons, hammingNorm_combRow hle r₂]
        simp
      · have h0 : Nat.choose n (w + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        exact Fin.elim0 (Fin.cast h0 r₂)

/-- `Fin.cons` is injective in both head and tail. -/
private lemma fin_cons_injective {n : ℕ} {α : Type*} {a b : α} {x y : Fin n → α}
    (h : (Fin.cons a x : Fin (n + 1) → α) = Fin.cons b y) : a = b ∧ x = y := by
  refine ⟨?_, ?_⟩
  · simpa using congrFun h 0
  · ext i
    simpa using congrFun h i.succ

/-- Distinct rows of $\mathbf{P}(n, w)$ are distinct binary words (`Function.Injective`). -/
theorem combRow_injective : ∀ (n w : ℕ), Function.Injective (combRow n w)
  | n, 0, _, _, _ => by
    have h1 : Nat.choose n 0 = 1 := Nat.choose_zero_right n
    exact (finCongr h1).injective (Subsingleton.elim _ _)
  | 0, w + 1, r₁, _, _ =>
    Fin.elim0 (by simpa using r₁)
  | n + 1, w + 1, r₁, r₂, heq => by
    dsimp only [combRow] at heq
    apply (combEquiv n w).injective
    cases h1 : combEquiv n w r₁ <;> cases h2 : combEquiv n w r₂ <;> rw [h1, h2] at heq
    · obtain ⟨_, htail⟩ := fin_cons_injective heq
      rw [combRow_injective n w htail]
    · obtain ⟨hhead, _⟩ := fin_cons_injective heq
      norm_num at hhead
    · obtain ⟨hhead, _⟩ := fin_cons_injective heq
      norm_num at hhead
    · obtain ⟨_, htail⟩ := fin_cons_injective heq
      rw [combRow_injective n (w + 1) htail]

/-- Canonical equivalence between `Fin (Nat.choose n w)` and all length-`n`, weight-`w` binary
words (`w ≤ n`). -/
noncomputable def combRowEquiv {n w : ℕ} (hwn : w ≤ n) :
    Fin (Nat.choose n w) ≃ {c : Fin n → ZMod 2 // hammingNorm c = w} := by
  classical
  have hinj : Function.Injective (fun r : Fin (Nat.choose n w) ↦
      (⟨combRow n w r, hammingNorm_combRow hwn r⟩ : {c : Fin n → ZMod 2 // hammingNorm c = w})) :=
    fun r₁ r₂ h ↦ combRow_injective n w (Subtype.ext_iff.mp h)
  have hcard : Fintype.card (Fin (Nat.choose n w)) =
      Fintype.card {c : Fin n → ZMod 2 // hammingNorm c = w} := by
    rw [Fintype.card_fin]
    have hsub : (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ hammingNorm c = w).card =
        Nat.choose n w := by
      have hsph : (TauCeti.hammingSphere (0 : Fin n → ZMod 2) w).card =
          TauCeti.hammingSphereVolume 2 n w := by
        simp [ZMod.card 2, Fintype.card_fin]
      have hfilter : Finset.univ.filter (fun c : Fin n → ZMod 2 ↦ hammingNorm c = w) =
          TauCeti.hammingSphere (0 : Fin n → ZMod 2) w := by
        ext c
        simp [TauCeti.mem_hammingSphere]
      rw [hfilter, hsph, TauCeti.hammingSphereVolume_def]
      simp
    rw [← hsub, Fintype.card_subtype]
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

/-- Application of `combRowEquiv` returns `combRow n w r`. -/
@[simp, grind =]
theorem combRowEquiv_apply {n w : ℕ} (hwn : w ≤ n) (r : Fin (Nat.choose n w)) :
    (combRowEquiv hwn r : Fin n → ZMod 2) = combRow n w r :=
  rfl

/-- Surjectivity of `combRow n w` onto length-`n`, weight-`w` binary words (`w ≤ n`). -/
theorem exists_combRow_eq_of_hammingNorm_eq {n w : ℕ} (hwn : w ≤ n)
    {c : Fin n → ZMod 2} (hc : hammingNorm c = w) :
    ∃ r : Fin (Nat.choose n w), combRow n w r = c :=
  ⟨(combRowEquiv hwn).symm ⟨c, hc⟩,
    congrArg Subtype.val ((combRowEquiv hwn).apply_symm_apply ⟨c, hc⟩)⟩

/-- First row index `0` of $\mathbf{P}(n, w)$ for `w ≤ n`. -/
def firstCombRow (n w : ℕ) (hwn : w ≤ n) : Fin (Nat.choose n w) :=
  ⟨0, Nat.choose_pos hwn⟩

/-- First row $\mathbf{p}_0 = [1, \dots, 1, 0, \dots, 0]$ of $\mathbf{P}(n, w)$ for `w ≤ n`,
having `1` in the first `w` positions and `0` in the remaining `n - w`. -/
theorem combRow_zero : ∀ {n w : ℕ} (hwn : w ≤ n),
    combRow n w (firstCombRow n w hwn) = fun i : Fin n ↦ if i.val < w then 1 else 0
  | n, 0, _ => by
    ext i
    simp [combRow]
  | 0, w + 1, hwn => by
    omega
  | n + 1, w + 1, hwn => by
    dsimp only [combRow, firstCombRow]
    have hpos : 0 < Nat.choose n w := Nat.choose_pos (by omega)
    have he0 : combEquiv n w ⟨0, Nat.choose_pos hwn⟩ = Sum.inl ⟨0, hpos⟩ := by
      apply finSumFinEquiv.injective
      simp [combEquiv, finSumFinEquiv_apply_left]
    rw [he0]
    dsimp only
    have hrec : combRow n w ⟨0, hpos⟩ = fun i : Fin n ↦ if i.val < w then 1 else 0 :=
      combRow_zero (by omega)
    rw [hrec]
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

/-- Column-permutation uniformity of constant-weight codes: if a binary constant-weight code
satisfying condition $(n, w, M, d)$ exists (`M ≥ 1`), then for every length-`n`, weight-`w` binary
word `c`, there exists a code satisfying condition $(n, w, M, d)$ that contains `c`. -/
theorem exists_isConstantWeightCode_mem_of_exists {n w M d : ℕ} (hM : 1 ≤ M)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀)
    {c : Fin n → ZMod 2} (hc : hammingNorm c = w) :
    ∃ C : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C ∧ c ∈ C := by
  classical
  obtain ⟨C₀, hC₀_card, hC₀_wt, hC₀_dist⟩ := hex
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < C₀.card)
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ c₀ i ≠ 0
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ c i ≠ 0
  let S₀c : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬ i ∈ S₀
  let Sc : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬ i ∈ S
  have hS₀_card : S₀.card = w := hC₀_wt c₀ hc₀
  have hS_card : S.card = w := hc
  have hS₀c_card : S₀c.card = n - w := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n ↦ i ∈ S₀)
    have hmem : (Finset.univ.filter fun i : Fin n ↦ i ∈ S₀).card = w := by
      simpa [Finset.filter_univ_mem] using hS₀_card
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    dsimp [S₀c]
    omega
  have hSc_card : Sc.card = n - w := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n ↦ i ∈ S)
    have hmem : (Finset.univ.filter fun i : Fin n ↦ i ∈ S).card = w := by
      simpa [Finset.filter_univ_mem] using hS_card
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    dsimp [Sc]
    omega
  let eS : {i : Fin n // i ∈ S} ≃ {i : Fin n // i ∈ S₀} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hS_card.trans hS₀_card.symm)
  let eSc0 : {i : Fin n // i ∈ Sc} ≃ {i : Fin n // i ∈ S₀c} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hSc_card.trans hS₀c_card.symm)
  let eSc : {i : Fin n // ¬ i ∈ S} ≃ {i : Fin n // ¬ i ∈ S₀} :=
    (Equiv.subtypeEquivRight fun i ↦ by simp [Sc]).trans
      (eSc0.trans (Equiv.subtypeEquivRight fun i ↦ by simp [S₀c]))
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eS eSc).trans (Equiv.sumCompl (· ∈ S₀)))
  have hcπ : c₀ ∘ π = c := by
    ext i
    simp only [Function.comp_apply, π, Equiv.trans_apply]
    by_cases hi : i ∈ S
    · rw [Equiv.sumCompl_symm_apply_of_pos hi]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      have h0 : c₀ (eS ⟨i, hi⟩).1 = 1 :=
        zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp (eS ⟨i, hi⟩).2).2
      have hci : c i = 1 :=
        zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2
      rw [h0, hci]
    · rw [Equiv.sumCompl_symm_apply_of_neg hi]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      have h0 : ¬ (c₀ (eSc ⟨i, hi⟩).1 ≠ 0) := by
        simpa [S₀] using (eSc ⟨i, hi⟩).2
      have hci : ¬ (c i ≠ 0) := by simpa [S] using hi
      rw [not_not.mp h0, not_not.mp hci]
  let act : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x ↦ x ∘ π
  have hact_inj : Function.Injective act := fun x y h ↦ by
    ext i
    simpa [act] using congrFun h (π.symm i)
  refine ⟨C₀.image act, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective C₀ hact_inj, hC₀_card]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [Equiv.hammingNorm_comp π y, hC₀_wt y hy]
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    rw [Equiv.hammingDist_comp π x' y']
    exact hC₀_dist x' hx' y' hy' (fun h ↦ hne (congrArg act h))
  · exact Finset.mem_image.mpr ⟨c₀, hc₀, hcπ⟩

end CombinatorialMatrixAndUniformity

end Papers.arxiv_2211_04637
