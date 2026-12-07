module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v4),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Shifted Beatty Sequences, Continued-Fraction Type Bounds, and Progression Equidistribution

This module formalizes the Diophantine approximation lemmas and shifted Beatty sequence
equidistribution estimates from Section 5 of Yong-Gao Chen and Yuchen Ding, *Quantitative results
of the Romanov type representation functions* (`arXiv:2204.12287v4`), inside
`Papers.arxiv_2204_12287`:

- **Shifted Beatty sequences and modulo-$\beta$ shift reduction**: the inhomogeneous Beatty
  sequence `Beatty.shiftedSeq` ($k \mapsto \lfloor \beta k + \gamma \rfloor$), its positive-index
  value set `Beatty.shiftedSet` ($\{\lfloor \beta k + \gamma \rfloor : k \ge 1\}$), strict
  monotonicity and injectivity for $\beta > 1$ (`Beatty.shiftedSeq_strictMono`,
  `Beatty.shiftedSeq_injective`), and reduction of an integer translation $n + a \in
  \mathrm{shiftedSet}(\beta, \gamma)$ to $n \in \mathrm{shiftedSet}(\beta, \gamma_0)$ with reduced
  shift $\gamma_0 = q_0 \beta + \gamma - a \in [0, \beta)$ where $q_0 = \lceil (a - \gamma)/\beta
  \rceil$ (`Beatty.shiftQuot`, `Beatty.shiftRem`, `Beatty.shiftRem_mem_Ico`,
  `Beatty.add_mem_shiftedSet_iff`, `Beatty.add_mem_shiftedSet_iff_ceil`).
- **Convergent denominator optimality and irrationality type $1$**: nearest-integer optimality
  $\|q_n \beta\| \le \|q \beta\|$ for $1 \le q \le q_n$ (`Beatty.distInt_den_convergent_le`) and
  the implication from bounded partial quotients to irrationality type $1$
  (`Beatty.isIrrationalOfType_one_of_hasBoundedPartialQuotients`, alongside the golden-ratio
  corollary `Beatty.isIrrationalOfType_one_goldenRatio`).
- **Begunts--Goryashin equidistribution of Beatty sequences in arithmetic progressions**: both the
  uniform-in-$\gamma \in [0, \beta)$ discrepancy bound
  (`Beatty.exists_card_shiftedSeq_modEq_sub_le_uniform`) and the fixed-$\gamma$ bound
  (`Beatty.exists_card_shiftedSeq_modEq_sub_le`), proved under standard Lean axioms via the
  one-dimensional Erdős--Turán inequality and dyadic reciprocal spacing of badly approximable
  multiples, together with concrete witness `Beatty.exists_card_shiftedSeq_modEq_sub_le_sqrt_two`
  and dyadic value-window corollaries on $X \le \lfloor \beta n + \gamma \rfloor < 2 X$
  (`Beatty.abs_card_shiftedSeq_dyadic_sub_le`,
  `Beatty.exists_card_shiftedSeq_dyadic_modEq_sub_le_uniform`,
  `Beatty.exists_card_shiftedSeq_dyadic_modEq_sub_le`,
  `Beatty.ncard_shiftedSet_dyadic_eq_card_filter`,
  `Beatty.ncard_shiftedSet_dyadic_modEq_eq_card_filter`).

## Main declarations

- `Beatty.shiftedSeq`, `Beatty.shiftedSet`, `Beatty.shiftQuot`, `Beatty.shiftRem`: shifted Beatty
  sequence, positive-index Beatty value set, and modulo-$\beta$ shift quotient and remainder.
- `Beatty.shiftedSeq_strictMono`, `Beatty.shiftRem_mem_Ico`, `Beatty.add_mem_shiftedSet_iff`,
  `Beatty.add_mem_shiftedSet_iff_ceil`: strict monotonicity for $\beta > 1$ and shift reduction
  into $[0, \beta)$.
- `Beatty.distInt_den_convergent_le`: $\|q_n \beta\| \le \|q \beta\|$ for $1 \le q \le q_n$.
- `Beatty.isIrrationalOfType_one_of_hasBoundedPartialQuotients`: real numbers with bounded partial
  quotients have irrationality type $1$.
- `Beatty.exists_card_shiftedSeq_modEq_sub_le_uniform`,
  `Beatty.exists_card_shiftedSeq_modEq_sub_le`: Begunts--Goryashin progression equidistribution
  for shifted Beatty sequences, uniformly in $\gamma \in [0, \beta)$ and at fixed $\gamma$.
- `Beatty.abs_card_shiftedSeq_dyadic_sub_le`,
  `Beatty.exists_card_shiftedSeq_dyadic_modEq_sub_le_uniform`,
  `Beatty.exists_card_shiftedSeq_dyadic_modEq_sub_le`: unfiltered $X / \beta + O(1)$ and
  progression $X / (\beta d) + O_\beta(d \log^3 X)$ counts on $X \le \lfloor \beta n + \gamma
  \rfloor < 2 X$.

## Source correspondence

- `main.tex`: `Beatty.shiftedSeq`,
  `Beatty.shiftedSeq_def`, `Beatty.shiftedSeq_strictMono`, `Beatty.shiftedSeq_injective`,
  `Beatty.shiftedSet`, `Beatty.shiftedSet_def`, `Beatty.mem_shiftedSet_iff`, `Beatty.shiftQuot`,
  `Beatty.shiftRem`, `Beatty.shiftRem_mem_Ico`, `Beatty.add_mem_shiftedSet_iff`,
  `Beatty.add_mem_shiftedSet_iff_ceil`.
- `main.tex` (Lemma 5.10, `L1016–1017`):
  `Beatty.distInt_den_convergent_le`.
- `main.tex` (Lemma 5.11, `L1019–1037`):
  `Beatty.isIrrationalOfType_one_of_hasBoundedPartialQuotients`,
  `Beatty.isIrrationalOfType_one_goldenRatio`.
- `main.tex` (Lemma 5.12, `L1041–1045`):
  `Beatty.exists_card_shiftedSeq_modEq_sub_le_uniform`,
  `Beatty.exists_card_shiftedSeq_modEq_sub_le`,
  `Beatty.exists_card_shiftedSeq_modEq_sub_le_sqrt_two`,
  `Beatty.abs_card_shiftedSeq_dyadic_sub_le`,
  `Beatty.exists_card_shiftedSeq_dyadic_modEq_sub_le_uniform`,
  `Beatty.exists_card_shiftedSeq_dyadic_modEq_sub_le`,
  `Beatty.ncard_shiftedSet_dyadic_eq_card_filter`,
  `Beatty.ncard_shiftedSet_dyadic_modEq_eq_card_filter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287

/-! ### 1. Shifted Beatty Sequences and Modulo-`β` Shift Reduction -/

namespace Beatty

/-- The inhomogeneous (shifted) Beatty sequence $k \mapsto \lfloor \beta k + \gamma \rfloor$
associated with slope $\beta \in \mathbb{R}$ and shift $\gamma \in \mathbb{R}$. -/
noncomputable def shiftedSeq (β γ : ℝ) (k : ℕ) : ℤ :=
  ⌊β * (k : ℝ) + γ⌋

/-- Definitional equality for `Beatty.shiftedSeq`. -/
theorem shiftedSeq_def (β γ : ℝ) (k : ℕ) :
    shiftedSeq β γ k = ⌊β * (k : ℝ) + γ⌋ := by
  rfl

@[simp, grind =]
theorem shiftedSeq_zero (β γ : ℝ) : shiftedSeq β γ 0 = ⌊γ⌋ := by
  simp [shiftedSeq]

@[simp, grind =]
theorem shiftedSeq_add_intCast (β γ : ℝ) (m : ℤ) (k : ℕ) :
    shiftedSeq β (γ + m) k = shiftedSeq β γ k + m := by
  rw [shiftedSeq_def, shiftedSeq_def, ← add_assoc, Int.floor_add_intCast]

@[simp, grind =]
theorem shiftedSeq_sub_intCast (β γ : ℝ) (m : ℤ) (k : ℕ) :
    shiftedSeq β (γ - m) k = shiftedSeq β γ k - m := by
  rw [shiftedSeq_def, shiftedSeq_def,
    show β * (k : ℝ) + (γ - (m : ℝ)) = (β * (k : ℝ) + γ) - (m : ℝ) by ring,
    Int.floor_sub_intCast]

/-- For $\beta > 1$, the shifted Beatty sequence `Beatty.shiftedSeq β γ` is strictly increasing
on $\mathbb{N}$. -/
theorem shiftedSeq_strictMono {β : ℝ} (hβ : 1 < β) (γ : ℝ) :
    StrictMono (shiftedSeq β γ) := by
  intro k₁ k₂ hk
  rw [shiftedSeq_def, shiftedSeq_def]
  have hkR : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk
  have hfl : (⌊β * (k₁ : ℝ) + γ⌋ : ℝ) ≤ β * (k₁ : ℝ) + γ := Int.floor_le _
  have hstep : ⌊β * (k₁ : ℝ) + γ⌋ + 1 ≤ ⌊β * (k₂ : ℝ) + γ⌋ := by
    rw [Int.le_floor]
    push_cast
    nlinarith
  omega

/-- For $\beta > 1$, `Beatty.shiftedSeq β γ` is injective on $\mathbb{N}$. -/
theorem shiftedSeq_injective {β : ℝ} (hβ : 1 < β) (γ : ℝ) :
    Function.Injective (shiftedSeq β γ) :=
  (shiftedSeq_strictMono hβ γ).injective

/-- The positive-index shifted Beatty value set
$\{\lfloor \beta k + \gamma \rfloor : k \in \mathbb{N},\, k \ge 1\} \subseteq \mathbb{Z}$. -/
def shiftedSet (β γ : ℝ) : Set ℤ :=
  {m : ℤ | ∃ k : ℕ, 1 ≤ k ∧ ⌊β * (k : ℝ) + γ⌋ = m}

/-- Definitional equality for `Beatty.shiftedSet`. -/
theorem shiftedSet_def (β γ : ℝ) :
    shiftedSet β γ = {m : ℤ | ∃ k : ℕ, 1 ≤ k ∧ ⌊β * (k : ℝ) + γ⌋ = m} := by
  rfl

@[simp, grind =]
theorem mem_shiftedSet_iff {β γ : ℝ} {m : ℤ} :
    m ∈ shiftedSet β γ ↔ ∃ k : ℕ, 1 ≤ k ∧ ⌊β * (k : ℝ) + γ⌋ = m := by
  rfl

/-- Membership characterization of `Beatty.shiftedSet` in terms of `Beatty.shiftedSeq`. -/
theorem mem_shiftedSet_iff_shiftedSeq {β γ : ℝ} {m : ℤ} :
    m ∈ shiftedSet β γ ↔ ∃ k : ℕ, 1 ≤ k ∧ shiftedSeq β γ k = m := by
  rfl

/-- Every term `Beatty.shiftedSeq β γ k` with $k \ge 1$ belongs to `Beatty.shiftedSet β γ`. -/
theorem shiftedSeq_mem_shiftedSet {β γ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    shiftedSeq β γ k ∈ shiftedSet β γ := by
  exact ⟨k, hk, rfl⟩

/-- Integer ceiling quotient $q_0 = \lceil (a - \gamma) / \beta \rceil$ normalizing an additive
integer shift $a \in \mathbb{Z}$ of a Beatty sequence modulo $\beta$. -/
noncomputable def shiftQuot (β γ : ℝ) (a : ℤ) : ℤ :=
  ⌈((a : ℝ) - γ) / β⌉

/-- Definitional equality for `Beatty.shiftQuot`. -/
theorem shiftQuot_def (β γ : ℝ) (a : ℤ) :
    shiftQuot β γ a = ⌈((a : ℝ) - γ) / β⌉ := by
  rfl

/-- Reduced shift remainder $\gamma_0 = q_0 \beta + \gamma - a \in [0, \beta)$ associated with
$q_0 = \lceil (a - \gamma) / \beta \rceil$. -/
noncomputable def shiftRem (β γ : ℝ) (a : ℤ) : ℝ :=
  (shiftQuot β γ a : ℝ) * β + γ - (a : ℝ)

/-- Definitional equality for `Beatty.shiftRem`. -/
theorem shiftRem_def (β γ : ℝ) (a : ℤ) :
    shiftRem β γ a = (shiftQuot β γ a : ℝ) * β + γ - (a : ℝ) := by
  rfl

/-- For $\beta > 0$, the reduced shift remainder `Beatty.shiftRem β γ a` is nonnegative. -/
theorem shiftRem_nonneg {β : ℝ} (hβ : 0 < β) (γ : ℝ) (a : ℤ) :
    0 ≤ shiftRem β γ a := by
  have hle : ((a : ℝ) - γ) / β ≤ (shiftQuot β γ a : ℝ) := Int.le_ceil _
  have hmul : (a : ℝ) - γ ≤ (shiftQuot β γ a : ℝ) * β := (div_le_iff₀ hβ).mp hle
  rw [shiftRem_def]
  linarith

/-- For $\beta > 0$, the reduced shift remainder `Beatty.shiftRem β γ a` is strictly less than
$\beta$. -/
theorem shiftRem_lt {β : ℝ} (hβ : 0 < β) (γ : ℝ) (a : ℤ) :
    shiftRem β γ a < β := by
  have hlt : (shiftQuot β γ a : ℝ) < ((a : ℝ) - γ) / β + 1 := Int.ceil_lt_add_one _
  have hmul : (shiftQuot β γ a : ℝ) * β < ((a : ℝ) - γ) + β := by
    have h1 := mul_lt_mul_of_pos_right hlt hβ
    rwa [add_mul, div_mul_cancel₀ _ hβ.ne', one_mul] at h1
  rw [shiftRem_def]
  linarith

/-- For $\beta > 0$, the reduced shift remainder `Beatty.shiftRem β γ a` lies in $[0, \beta)$. -/
theorem shiftRem_mem_Ico {β : ℝ} (hβ : 0 < β) (γ : ℝ) (a : ℤ) :
    shiftRem β γ a ∈ Set.Ico 0 β :=
  ⟨shiftRem_nonneg hβ γ a, shiftRem_lt hβ γ a⟩

/-- Modulo-$\beta$ shift reduction: for $\beta > 0$ and any integer $n$ satisfying
$\gamma - a < n$ and $\beta \le n$, one has $n + a \in \mathrm{shiftedSet}(\beta, \gamma)$ if and
only if $n \in \mathrm{shiftedSet}(\beta, \mathrm{shiftRem}(\beta, \gamma, a))$. -/
theorem add_mem_shiftedSet_iff {β : ℝ} (hβ : 0 < β) (γ : ℝ) (a n : ℤ)
    (hn₁ : γ - (a : ℝ) < (n : ℝ)) (hn₂ : β ≤ (n : ℝ)) :
    n + a ∈ shiftedSet β γ ↔ n ∈ shiftedSet β (shiftRem β γ a) := by
  set q₀ : ℤ := shiftQuot β γ a
  set γ₀ : ℝ := shiftRem β γ a
  have hγ₀_lt : γ₀ < β := shiftRem_lt hβ γ a
  constructor
  · rintro ⟨k', _, hk'_eq⟩
    set kZ : ℤ := (k' : ℤ) - q₀
    have hlin : β * (k' : ℝ) + γ = (β * (kZ : ℝ) + γ₀) + (a : ℝ) := by
      simp only [kZ, γ₀, q₀, shiftRem_def]
      push_cast
      ring
    rw [hlin, Int.floor_add_intCast] at hk'_eq
    have hfl_eq : ⌊β * (kZ : ℝ) + γ₀⌋ = n := by omega
    have hfl_le : (n : ℝ) ≤ β * (kZ : ℝ) + γ₀ := hfl_eq ▸ Int.floor_le _
    have hkZ_pos_R : (0 : ℝ) < (kZ : ℝ) := by
      have hmul_pos : 0 < β * (kZ : ℝ) := by linarith
      exact (mul_pos_iff_of_pos_left hβ).mp hmul_pos
    have hkZ_ge1 : 1 ≤ kZ := by
      have hkZ_pos : 0 < kZ := by exact_mod_cast hkZ_pos_R
      omega
    refine ⟨kZ.toNat, by omega, ?_⟩
    have hcast : ((kZ.toNat : ℕ) : ℝ) = (kZ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ kZ)
    rwa [hcast]
  · rintro ⟨k, _, hk_eq⟩
    set k'Z : ℤ := (k : ℤ) + q₀
    have hlin : β * (k'Z : ℝ) + γ = (β * (k : ℝ) + γ₀) + (a : ℝ) := by
      simp only [k'Z, γ₀, q₀, shiftRem_def]
      push_cast
      ring
    have hfl_eq : ⌊β * (k'Z : ℝ) + γ⌋ = n + a := by
      rw [hlin, Int.floor_add_intCast, hk_eq]
    have hfl_le : ((n + a : ℤ) : ℝ) ≤ β * (k'Z : ℝ) + γ := hfl_eq ▸ Int.floor_le _
    have hk'Z_pos_R : (0 : ℝ) < (k'Z : ℝ) := by
      have hna : γ < ((n + a : ℤ) : ℝ) := by push_cast; linarith
      have hmul_pos : 0 < β * (k'Z : ℝ) := by linarith
      exact (mul_pos_iff_of_pos_left hβ).mp hmul_pos
    have hk'Z_ge1 : 1 ≤ k'Z := by
      have hk'Z_pos : 0 < k'Z := by exact_mod_cast hk'Z_pos_R
      omega
    refine ⟨k'Z.toNat, by omega, ?_⟩
    have hcast : ((k'Z.toNat : ℕ) : ℝ) = (k'Z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k'Z)
    rwa [hcast]

/-- Explicit ceiling form of `Beatty.add_mem_shiftedSet_iff`: with
$q_0 = \lceil (a - \gamma) / \beta \rceil$ and $\gamma_0 = q_0 \beta + \gamma - a \in [0, \beta)$,
for $\beta > 0$, $\gamma - a < n$, and $\beta \le n$, one has
$n + a \in \mathrm{shiftedSet}(\beta, \gamma) \leftrightarrow
n \in \mathrm{shiftedSet}(\beta, \gamma_0)$. -/
theorem add_mem_shiftedSet_iff_ceil {β : ℝ} (hβ : 0 < β) (γ : ℝ) (a n : ℤ)
    (hn₁ : γ - (a : ℝ) < (n : ℝ)) (hn₂ : β ≤ (n : ℝ)) :
    (0 ≤ (⌈((a : ℝ) - γ) / β⌉ : ℝ) * β + γ - (a : ℝ) ∧
      (⌈((a : ℝ) - γ) / β⌉ : ℝ) * β + γ - (a : ℝ) < β) ∧
      (n + a ∈ shiftedSet β γ ↔
        n ∈ shiftedSet β ((⌈((a : ℝ) - γ) / β⌉ : ℝ) * β + γ - (a : ℝ))) := by
  rw [← shiftQuot_def, ← shiftRem_def]
  exact ⟨⟨shiftRem_nonneg hβ γ a, shiftRem_lt hβ γ a⟩, add_mem_shiftedSet_iff hβ γ a n hn₁ hn₂⟩

/-- Unshifted ($a = 0$) specialization reducing membership in `Beatty.shiftedSet β γ` for an
arbitrary real shift $\gamma \in \mathbb{R}$ to $\gamma_0 = \mathrm{shiftRem}(\beta, \gamma, 0) \in
[0, \beta)$ whenever $\gamma < n$ and $\beta \le n$. -/
theorem mem_shiftedSet_iff_shiftRem_zero {β : ℝ} (hβ : 0 < β) (γ : ℝ) (n : ℤ)
    (hn₁ : γ < (n : ℝ)) (hn₂ : β ≤ (n : ℝ)) :
    n ∈ shiftedSet β γ ↔ n ∈ shiftedSet β (shiftRem β γ 0) := by
  simpa using add_mem_shiftedSet_iff hβ γ 0 n (by simpa using hn₁) hn₂

/-! ### 2. Convergent Denominator Optimality and Irrationality Type `1` -/

/-- Nearest-integer optimality of regular continued-fraction convergent denominators: for every
$\beta \in \mathbb{R}$, $n \in \mathbb{N}$, and $1 \le q \le q_n(\beta)$, one has
$\|q_n(\beta) \beta\| \le \|q \beta\|$. -/
theorem distInt_den_convergent_le (β : ℝ) (n : ℕ) {q : ℕ} (hq₁ : 1 ≤ q)
    (hq₂ : q ≤ (β.convergent n).den) :
    Real.distInt (((β.convergent n).den : ℝ) * β) ≤ Real.distInt ((q : ℝ) * β) := by
  rcases eq_or_lt_of_le hq₂ with rfl | hlt
  · exact le_rfl
  · exact ((Real.isBestApproxDen_iff.mp (Real.isBestApproxDen_den_convergent β n)).2 q hq₁ hlt).le

/-- Every real number with bounded partial quotients has irrationality type $1$. -/
theorem isIrrationalOfType_one_of_hasBoundedPartialQuotients {β : ℝ}
    (hβ : β.HasBoundedPartialQuotients) : β.IsIrrationalOfType 1 := by
  have hbad : TauCeti.BadlyApproximable β :=
    TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mpr hβ
  rw [Real.isIrrationalOfType_iff_irrationalityExponent_eq]
  refine ⟨hβ.irrational, le_rfl, ?_⟩
  rw [hbad.irrationalityExponent_eq]
  norm_num

/-- Concrete witness: the golden ratio $\varphi = (1 + \sqrt{5}) / 2$ has irrationality type $1$
via bounded partial quotients. -/
theorem isIrrationalOfType_one_goldenRatio : Real.goldenRatio.IsIrrationalOfType 1 :=
  isIrrationalOfType_one_of_hasBoundedPartialQuotients Real.hasBoundedPartialQuotients_goldenRatio

/-! ### 3. Begunts--Goryashin Progression Equidistribution for Shifted Beatty Sequences -/

private lemma floor_modEq_iff_fract_mem_Ico {y : ℝ} {d : ℕ} (hd : 1 ≤ d) {a : ℤ}
    (ha0 : 0 ≤ a) (had : a < (d : ℤ)) :
    ⌊y⌋ ≡ a [ZMOD (d : ℤ)] ↔
      Int.fract (y / (d : ℝ)) ∈ Set.Ico ((a : ℝ) / d) (((a : ℝ) + 1) / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have haR_nn : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) / d := div_nonneg haR_nn hd_pos.le
  have ha1_le : ((a : ℝ) + 1) / d ≤ 1 := by
    have hle : (a : ℝ) + 1 ≤ d := by exact_mod_cast (show a + 1 ≤ (d : ℤ) by omega)
    exact (div_le_one hd_pos).mpr hle
  constructor
  · intro hmod
    obtain ⟨q, hq⟩ : (d : ℤ) ∣ ⌊y⌋ - a := hmod.symm.dvd
    have hfl_eq : ⌊y⌋ = q * (d : ℤ) + a := by linarith
    obtain ⟨hy_lo, hy_hi⟩ := Int.floor_eq_iff.mp hfl_eq
    push_cast at hy_lo hy_hi
    have hdiv_lo : (q : ℝ) + (a : ℝ) / d ≤ y / d := by
      rw [le_div_iff₀ hd_pos, add_mul, div_mul_cancel₀ _ hd_pos.ne']
      linarith
    have hdiv_hi : y / d < (q : ℝ) + ((a : ℝ) + 1) / d := by
      rw [div_lt_iff₀ hd_pos, add_mul, div_mul_cancel₀ _ hd_pos.ne']
      linarith
    have hfl_div : ⌊y / (d : ℝ)⌋ = q :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr_eq : Int.fract (y / (d : ℝ)) = y / d - (q : ℝ) := by
      rw [Int.fract, hfl_div]
    rw [Set.mem_Ico, hfr_eq]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hfr_lo, hfr_hi⟩
    set q : ℤ := ⌊y / (d : ℝ)⌋
    have hdecomp : y / (d : ℝ) = (q : ℝ) + Int.fract (y / (d : ℝ)) := by
      dsimp [q]
      linarith [Int.fract_add_floor (y / (d : ℝ))]
    have hy_lo : (q : ℝ) * d + (a : ℝ) ≤ y := by
      have h1 : (q : ℝ) + (a : ℝ) / d ≤ y / d := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne'] at h2
    have hy_hi : y < (q : ℝ) * d + (a : ℝ) + 1 := by
      have h1 : y / d < (q : ℝ) + ((a : ℝ) + 1) / d := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hd_pos
      rw [add_mul, div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne'] at h2
      linarith
    have hfl_eq : ⌊y⌋ = q * (d : ℤ) + a :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl_eq]
    exact Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩

private lemma distInt_div_nat_ge (β : ℝ) {d : ℕ} (hd : 1 ≤ d) (q : ℕ) :
    Real.distInt ((q : ℝ) * β) / (d : ℝ) ≤ Real.distInt ((q : ℝ) * (β / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨r, hr⟩ := Real.exists_int_distInt_eq ((q : ℝ) * (β / (d : ℝ)))
  rw [div_le_iff₀ hd_pos]
  have hlin : (q : ℝ) * β - (((d : ℤ) * r : ℤ) : ℝ) =
      (d : ℝ) * ((q : ℝ) * (β / (d : ℝ)) - (r : ℝ)) := by
    push_cast
    calc (q : ℝ) * β - (d : ℝ) * (r : ℝ)
        = (q : ℝ) * ((d : ℝ) * (β / (d : ℝ))) - (d : ℝ) * (r : ℝ) := by
          rw [mul_div_cancel₀ _ hd_pos.ne']
      _ = (d : ℝ) * ((q : ℝ) * (β / (d : ℝ)) - (r : ℝ)) := by ring
  calc Real.distInt ((q : ℝ) * β)
      ≤ |(q : ℝ) * β - (((d : ℤ) * r : ℤ) : ℝ)| :=
        Real.distInt_le_abs_sub_int ((q : ℝ) * β) ((d : ℤ) * r)
    _ = |(d : ℝ) * ((q : ℝ) * (β / (d : ℝ)) - (r : ℝ))| := by rw [hlin]
    _ = Real.distInt ((q : ℝ) * (β / (d : ℝ))) * (d : ℝ) := by
        rw [abs_mul, abs_of_pos hd_pos, hr, mul_comm]

private lemma max_ge_card_mul_of_sep :
    ∀ (n : ℕ) {S : Finset ℕ} (_ : S.card = n) {f : ℕ → ℝ} {δ₀ : ℝ}
      (_ : ∀ k ∈ S, δ₀ ≤ f k)
      (_ : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → δ₀ ≤ |f k₁ - f k₂|)
      {m : ℕ} (_ : m ∈ S) (_ : ∀ k ∈ S, f k ≤ f m),
      (n : ℝ) * δ₀ ≤ f m
  | 0, S, hcard, _, _, _, _, m, hm, _ => by
      exact absurd hm (Finset.card_eq_zero.mp hcard ▸ Finset.notMem_empty m)
  | 1, _, _, _, _, hlow, _, m, hm, _ => by
      simpa using hlow m hm
  | n + 2, S, hcard, f, δ₀, hlow, hsep, m, hm, hmax => by
      let S' : Finset ℕ := S.erase m
      have hcard' : S'.card = n + 1 := by
        dsimp [S']
        rw [Finset.card_erase_of_mem hm, hcard]
        omega
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m', hm'_mem, hm'_max⟩ := S'.exists_max_image f hS'_ne
      have hm'_S : m' ∈ S := Finset.mem_of_mem_erase hm'_mem
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem
      have hih : ((n + 1 : ℕ) : ℝ) * δ₀ ≤ f m' :=
        max_ge_card_mul_of_sep (n + 1) hcard'
          (fun k hk ↦ hlow k (Finset.mem_of_mem_erase hk))
          (fun k₁ hk₁ k₂ hk₂ hne ↦
            hsep k₁ (Finset.mem_of_mem_erase hk₁) k₂ (Finset.mem_of_mem_erase hk₂) hne)
          hm'_mem hm'_max
      have hgap : δ₀ ≤ f m - f m' := by
        have habs := hsep m hm m' hm'_S hm'_ne.symm
        rwa [abs_of_nonneg (sub_nonneg.mpr (hmax m' hm'_S))] at habs
      push_cast at hih ⊢
      linarith

private lemma sum_inv_le_of_sep :
    ∀ (n : ℕ) {S : Finset ℕ} (_ : S.card = n) {f : ℕ → ℝ} {δ₀ : ℝ}
      (_ : 0 < δ₀)
      (_ : ∀ k ∈ S, δ₀ ≤ f k)
      (_ : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → δ₀ ≤ |f k₁ - f k₂|),
      ∑ k ∈ S, (1 / f k) ≤ (1 / δ₀) * ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ))
  | 0, S, hcard, _, _, _, _, _ => by
      rw [Finset.card_eq_zero.mp hcard]
      simp
  | n + 1, S, hcard, f, δ₀, hδ₀, hlow, hsep => by
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hm, hmax⟩ := S.exists_max_image f hS_ne
      let S' : Finset ℕ := S.erase m
      have hcard' : S'.card = n := by
        dsimp [S']
        rw [Finset.card_erase_of_mem hm, hcard]
        omega
      have hih := sum_inv_le_of_sep n hcard' hδ₀
        (fun k hk ↦ hlow k (Finset.mem_of_mem_erase hk))
        (fun k₁ hk₁ k₂ hk₂ hne ↦
          hsep k₁ (Finset.mem_of_mem_erase hk₁) k₂ (Finset.mem_of_mem_erase hk₂) hne)
      have hfm : ((n + 1 : ℕ) : ℝ) * δ₀ ≤ f m :=
        max_ge_card_mul_of_sep (n + 1) hcard hlow hsep hm hmax
      have hinv_m : 1 / f m ≤ (1 / δ₀) * (1 / ((n + 1 : ℕ) : ℝ)) := by
        rw [one_div_mul_one_div, mul_comm δ₀]
        exact one_div_le_one_div_of_le (by positivity) hfm
      have hsplit_S : ∑ k ∈ S, (1 / f k) = (∑ k ∈ S', (1 / f k)) + 1 / f m := by
        dsimp [S']
        rw [add_comm, Finset.add_sum_erase S (fun k ↦ 1 / f k) hm]
      have hsplit_Icc :
          ∑ j ∈ Finset.Icc 1 (n + 1), (1 / (j : ℝ)) =
            (∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ))) + 1 / ((n + 1 : ℕ) : ℝ) := by
        have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), add_comm]
      rw [hsplit_S, hsplit_Icc, mul_add]
      exact add_le_add hih hinv_m

private lemma sum_Icc_one_div_le (R : ℕ) {x : ℝ} (hRx : (R : ℝ) ≤ x) (hx : 2 ≤ x) :
    ∑ m ∈ Finset.Icc 1 R, (1 / (m : ℝ)) ≤ 1 + Real.log x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rcases eq_or_ne R 0 with rfl | hR0
  · simp; linarith
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    have hsum_tel : ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ Finset.Icc 1 k, (1 / (m : ℝ)) ≤ 1 + Real.log k := by
      intro k hk
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction t with
      | zero => simp
      | succ t ih =>
        have h1t : 1 ≤ 1 + t := Nat.le_add_right 1 t
        have hins : Finset.Icc 1 (1 + (t + 1)) = insert (1 + t + 1) (Finset.Icc 1 (1 + t)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        set u : ℕ := 1 + t
        have hu_pos : (0 : ℝ) < u := by positivity
        have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((u + 1 : ℕ) : ℝ) ≤ Real.log ((u + 1 : ℕ) : ℝ) - Real.log u := by
          have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hu1_pos)
          rw [Real.log_div hu_pos.ne' hu1_pos.ne'] at hlog
          have hsub : (u : ℝ) / ((u + 1 : ℕ) : ℝ) - 1 = -(1 / ((u + 1 : ℕ) : ℝ)) := by
            push_cast
            field_simp [hu1_pos.ne']
            ring
          linarith
        have heq_u : 1 + (t + 1) = u + 1 := by omega
        rw [heq_u]
        linarith [ih h1t]
    linarith [hsum_tel R hR1, Real.log_le_log (Nat.cast_pos.mpr hR1) hRx]

private lemma norm_sum_Icc_stdExp_linear_le {N : ℕ} (β γ : ℝ) {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (hpos : 0 < Real.distInt ((k : ℝ) * (β / (d : ℝ)))) :
    ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((k : ℝ) * ((β * (n : ℝ) + γ) / (d : ℝ)))‖ ≤
      1 / Real.distInt ((k : ℝ) * (β / (d : ℝ))) := by
  set α : ℝ := (k : ℝ) * (β / (d : ℝ))
  have hfac :
      (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((k : ℝ) * ((β * (n : ℝ) + γ) / (d : ℝ)))) =
        CircleMethod.stdExp ((k : ℝ) * γ / (d : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← CircleMethod.stdExp_add]
    dsimp [α]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    field_simp [hd_ne]
    ring
  have hbij :
      (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * α)) =
        ∑ z ∈ Finset.Ioc (0 : ℤ) (N : ℤ), CircleMethod.stdExp ((z : ℝ) * α) := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro n _; simp
  rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul, hbij]
  refine (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg N) α).trans ?_
  rw [one_div]
  exact Real.expSumCap_le_inv_distInt hpos

private lemma sum_dyadic_block_stdExp_le {c β γ : ℝ} (hc : 0 < c)
    (hbad : ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * β))
    {d N : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 2 ≤ x) (hNx : (N : ℝ) ≤ x) (j : ℕ) :
    ∑ k ∈ Finset.Icc (2 ^ j) (min (2 * 2 ^ j - 1) N),
        (1 / (k : ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((k : ℝ) * ((β * (n : ℝ) + γ) / (d : ℝ)))‖ ≤
      (4 * (d : ℝ) / c) * (1 + Real.log x) := by
  set M : ℕ := 2 ^ j
  have hM_pos : 1 ≤ M := Nat.one_le_pow j 2 (by decide)
  have hMR_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set B : Finset ℕ := Finset.Icc M (min (2 * M - 1) N)
  set α : ℝ := β / (d : ℝ)
  let δ : ℕ → ℝ := fun k ↦ (k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)
  set δ₀ : ℝ := c / (2 * (d : ℝ) * (M : ℝ))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ_abs : ∀ k : ℕ, |δ k| = Real.distInt ((k : ℝ) * α) := fun k ↦
    (Real.distInt_def ((k : ℝ) * α)).symm
  have hδ_low : ∀ k ∈ B, δ₀ ≤ |δ k| := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hM_pos.trans hk.1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_le : (k : ℝ) ≤ 2 * (M : ℝ) := by
      have hk_nat : k ≤ 2 * M := ( hk.2.trans (min_le_left _ _) ).trans (Nat.sub_le _ _)
      exact_mod_cast hk_nat
    rw [hδ_abs]
    calc δ₀ = c / ((d : ℝ) * (2 * (M : ℝ))) := by dsimp [δ₀]; ring
      _ ≤ c / ((d : ℝ) * (k : ℝ)) :=
          div_le_div_of_nonneg_left hc.le (by positivity)
            (mul_le_mul_of_nonneg_left hk_le hd_pos.le)
      _ = (c / (k : ℝ)) / (d : ℝ) := by ring
      _ ≤ Real.distInt ((k : ℝ) * β) / (d : ℝ) :=
          div_le_div_of_nonneg_right ((div_le_iff₀' hk_pos).mpr (hbad k hk1)) hd_pos.le
      _ ≤ Real.distInt ((k : ℝ) * α) := distInt_div_nat_ge β hd k
  have hδ_sep : ∀ k₁ ∈ B, ∀ k₂ ∈ B, k₁ ≠ k₂ → δ₀ ≤ |δ k₁ - δ k₂| := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hpair : ∀ u ∈ B, ∀ v ∈ B, u < v → δ₀ ≤ |δ v - δ u| := by
      intro u hu v hv huv
      rw [Finset.mem_Icc] at hu hv
      set q : ℕ := v - u
      have hq1 : 1 ≤ q := by omega
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
      have hq_le : (q : ℝ) ≤ 2 * (M : ℝ) := by
        have hv_le : v ≤ 2 * M - 1 := hv.2.trans (min_le_left _ _)
        exact_mod_cast (show q ≤ 2 * M by omega)
      have hdiff : δ v - δ u =
          (q : ℝ) * α - ((round ((v : ℝ) * α) - round ((u : ℝ) * α) : ℤ) : ℝ) := by
        have hqR : (q : ℝ) = (v : ℝ) - (u : ℝ) := by
          dsimp [q]; exact Nat.cast_sub huv.le
        dsimp [δ]
        rw [hqR]
        push_cast
        ring
      rw [hdiff]
      calc δ₀ = c / ((d : ℝ) * (2 * (M : ℝ))) := by dsimp [δ₀]; ring
        _ ≤ c / ((d : ℝ) * (q : ℝ)) :=
            div_le_div_of_nonneg_left hc.le (by positivity)
              (mul_le_mul_of_nonneg_left hq_le hd_pos.le)
        _ = (c / (q : ℝ)) / (d : ℝ) := by ring
        _ ≤ Real.distInt ((q : ℝ) * β) / (d : ℝ) :=
            div_le_div_of_nonneg_right ((div_le_iff₀' hq_pos).mpr (hbad q hq1)) hd_pos.le
        _ ≤ Real.distInt ((q : ℝ) * α) := distInt_div_nat_ge β hd q
        _ ≤ |(q : ℝ) * α - ((round ((v : ℝ) * α) - round ((u : ℝ) * α) : ℤ) : ℝ)| :=
            Real.distInt_le_abs_sub_int _ _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm]; exact hpair k₁ hk₁ k₂ hk₂ hlt
    · exact hpair k₂ hk₂ k₁ hk₁ hgt
  have hpointwise :
      ∑ k ∈ B,
          (1 / (k : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 N,
              CircleMethod.stdExp ((k : ℝ) * ((β * (n : ℝ) + γ) / (d : ℝ)))‖ ≤
        (1 / (M : ℝ)) * ∑ k ∈ B, (1 / |δ k|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkM : (M : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
    have hdist_pos : 0 < Real.distInt ((k : ℝ) * α) := by
      rw [← hδ_abs k]; exact hδ₀_pos.trans_le (hδ_low k hk)
    have hexp := norm_sum_Icc_stdExp_linear_le (N := N) β γ hd k hdist_pos
    rw [← hδ_abs k] at hexp
    exact mul_le_mul (one_div_le_one_div_of_le hMR_pos hkM) hexp
      (norm_nonneg _) (by positivity)
  let B_pos : Finset ℕ := B.filter fun k ↦ 0 ≤ δ k
  let B_neg : Finset ℕ := B.filter fun k ↦ ¬ (0 ≤ δ k)
  have hsplit : ∑ k ∈ B, (1 / |δ k|) =
      (∑ k ∈ B_pos, (1 / δ k)) + ∑ k ∈ B_neg, (1 / (-δ k)) := by
    have hunion : (∑ k ∈ B, (1 / |δ k|)) =
        (∑ k ∈ B_pos, (1 / |δ k|)) + ∑ k ∈ B_neg, (1 / |δ k|) :=
      (Finset.sum_filter_add_sum_filter_not B (fun k ↦ 0 ≤ δ k) (fun k ↦ 1 / |δ k|)).symm
    rw [hunion]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [abs_of_nonneg (Finset.mem_filter.mp hk).2]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [abs_of_neg (not_le.mp (Finset.mem_filter.mp hk).2)]
  have hB_card_le : ∀ S : Finset ℕ, S ⊆ B → (S.card : ℝ) ≤ x := by
    intro S hSB
    have hcard_N : S.card ≤ N := by
      have hBN : B ⊆ Finset.Icc 1 N := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨hM_pos.trans hk.1, hk.2.trans (min_le_right _ _)⟩
      calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (hSB.trans hBN)
        _ = N := by simp
    exact (Nat.cast_le.mpr hcard_N).trans hNx
  have hpos_bound : ∑ k ∈ B_pos, (1 / δ k) ≤ (1 / δ₀) * (1 + Real.log x) := by
    refine (sum_inv_le_of_sep B_pos.card rfl hδ₀_pos
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hne ↦ ?_)).trans
      (mul_le_mul_of_nonneg_left
        (sum_Icc_one_div_le B_pos.card (hB_card_le B_pos (Finset.filter_subset _ B)) hx)
        (by positivity))
    · obtain ⟨hkB, hk0⟩ := Finset.mem_filter.mp hk
      simpa [abs_of_nonneg hk0] using hδ_low k hkB
    · exact hδ_sep k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 hne
  have hneg_bound : ∑ k ∈ B_neg, (1 / (-δ k)) ≤ (1 / δ₀) * (1 + Real.log x) := by
    refine (sum_inv_le_of_sep B_neg.card rfl hδ₀_pos
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hne ↦ ?_)).trans
      (mul_le_mul_of_nonneg_left
        (sum_Icc_one_div_le B_neg.card (hB_card_le B_neg (Finset.filter_subset _ B)) hx)
        (by positivity))
    · obtain ⟨hkB, hk0⟩ := Finset.mem_filter.mp hk
      simpa [abs_of_neg (not_le.mp hk0)] using hδ_low k hkB
    · rw [show -δ k₁ - -δ k₂ = -(δ k₁ - δ k₂) by ring, abs_neg]
      exact hδ_sep k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 hne
  have hcoeff : (1 / (M : ℝ)) * (2 * (1 / δ₀)) = 4 * (d : ℝ) / c := by
    dsimp [δ₀]
    field_simp [hMR_pos.ne', hd_pos.ne', hc.ne']
    ring
  calc ∑ k ∈ B,
          (1 / (k : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 N,
              CircleMethod.stdExp ((k : ℝ) * ((β * (n : ℝ) + γ) / (d : ℝ)))‖
      ≤ (1 / (M : ℝ)) * ∑ k ∈ B, (1 / |δ k|) := hpointwise
    _ = (1 / (M : ℝ)) * ((∑ k ∈ B_pos, (1 / δ k)) + ∑ k ∈ B_neg, (1 / (-δ k))) := by
        rw [hsplit]
    _ ≤ (1 / (M : ℝ)) * ((1 / δ₀) * (1 + Real.log x) + (1 / δ₀) * (1 + Real.log x)) :=
        mul_le_mul_of_nonneg_left (add_le_add hpos_bound hneg_bound) (by positivity)
    _ = ((1 / (M : ℝ)) * (2 * (1 / δ₀))) * (1 + Real.log x) := by ring
    _ = (4 * (d : ℝ) / c) * (1 + Real.log x) := by rw [hcoeff]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {g : α → ℝ} (hg : ∀ a : α, 0 ≤ g a) :
    ∑ a ∈ s.biUnion t, g a ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion :
        ∑ a ∈ t i ∪ s.biUnion t, g a ≤ (∑ a ∈ t i, g a) + ∑ a ∈ s.biUnion t, g a := by
      have hdisj :
          ∑ a ∈ t i ∪ s.biUnion t, g a =
            (∑ a ∈ t i, g a) + ∑ a ∈ s.biUnion t \ t i, g a := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
      rw [hdisj]
      exact add_le_add_right
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ ↦ hg a) _
    linarith

private lemma abs_card_shiftedSeq_modEq_sub_le_one_of_large_mod {β γ x : ℝ}
    (hβ1 : 1 < β) (hγ0 : 0 ≤ γ) (hγβ : γ < β) {d : ℕ} {a : ℤ}
    (ha0 : 0 ≤ a) (had : a < (d : ℤ)) (hx : 2 ≤ x) (hbig : 2 * β * x ≤ (d : ℝ)) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
      x / (d : ℝ)| ≤ 1 := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hd_pos : (0 : ℝ) < d := (by positivity : 0 < 2 * β * x).trans_le hbig
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])
  have hval_eq : ∀ n ∈ S, shiftedSeq β γ n = a := by
    intro n hn
    obtain ⟨hn_Icc, hmod⟩ := Finset.mem_filter.mp hn
    have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_Icc).2).trans hNx
    have hnn : 0 ≤ ⌊β * (n : ℝ) + γ⌋ :=
      Int.floor_nonneg.mpr (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; positivity)
    have hlt_d : ⌊β * (n : ℝ) + γ⌋ < (d : ℤ) := by
      rw [Int.floor_lt]
      have h1 : β * (n : ℝ) + γ < β * x + β := by nlinarith
      have h2 : β * x + β ≤ 2 * β * x := by nlinarith
      exact h1.trans_le (h2.trans hbig)
    obtain ⟨q, hq⟩ : (d : ℤ) ∣ ⌊β * (n : ℝ) + γ⌋ - a := hmod.symm.dvd
    have hq0 : q = 0 := by
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
      nlinarith
    rw [shiftedSeq_def]
    linarith [hq, show (d : ℤ) * q = 0 by rw [hq0, mul_zero]]
  have hcard_le1 : S.card ≤ 1 := Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ ↦
    shiftedSeq_injective hβ1 γ ((hval_eq n₁ hn₁).trans (hval_eq n₂ hn₂).symm)
  have hcard_R : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
  have hcard_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hdiv_nn : 0 ≤ x / (d : ℝ) := div_nonneg (by linarith) hd_pos.le
  have hdiv_le1 : x / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by nlinarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Begunts--Goryashin equidistribution of shifted Beatty sequences in arithmetic progressions
(uniform in $\gamma \in [0, \beta)$)**: if $\beta > 1$ has bounded partial quotients, then there
exists a constant $C > 0$ depending only on $\beta$ such that for all $\gamma \in [0, \beta)$, all
integers $d \ge 2$ and $0 \le a < d$, and all $x \ge 2$,
$$
  \left| \#\{1 \le n \le x : \lfloor \beta n + \gamma \rfloor \equiv a \pmod{d}\} - \frac{x}{d}
  \right| \le C d (\log x)^3.
$$ -/
theorem exists_card_shiftedSeq_modEq_sub_le_uniform {β : ℝ} (hβ1 : 1 < β)
    (hbpq : Real.HasBoundedPartialQuotients β) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 ≤ γ → γ < β →
      ∀ (d : ℕ) (a : ℤ), 2 ≤ d → 0 ≤ a → a < (d : ℤ) →
        ∀ x : ℝ, 2 ≤ x →
          |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            x / (d : ℝ)| ≤ C * (d : ℝ) * (Real.log x) ^ 3 := by
  obtain ⟨c, hc, hbad0⟩ := TauCeti.badlyApproximable_iff.mp
    (TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mpr hbpq)
  have hbad : ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * β) := fun q hq ↦ by
    rw [Real.distInt_def]
    exact hbad0 q hq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ :=
    4 / (Real.log 2) ^ 3 +
      (24 / (c * (Real.log 2) ^ 2)) * (1 / Real.log 2 + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun γ hγ0 hγβ d a hd ha0 had x hx ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
  have hlogx_pos : 0 < Real.log x := hlog2_pos.trans_le hlogx_ge
  have hconst_bound : 4 ≤ (4 / (Real.log 2) ^ 3) * (d : ℝ) * (Real.log x) ^ 3 := by
    have hpow : (Real.log 2) ^ 3 ≤ (Real.log x) ^ 3 :=
      pow_le_pow_left₀ hlog2_pos.le hlogx_ge 3
    calc (4 : ℝ) = (4 / (Real.log 2) ^ 3) * 1 * (Real.log 2) ^ 3 := by
          field_simp [hlog2_pos.ne']
      _ ≤ (4 / (Real.log 2) ^ 3) * (d : ℝ) * (Real.log x) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_ge1 (by positivity)) hpow
            (by positivity) (by positivity)
  rcases le_or_gt (2 * β * x) (d : ℝ) with hbig | _
  · have h1 := abs_card_shiftedSeq_modEq_sub_le_one_of_large_mod hβ1 hγ0 hγβ ha0 had hx hbig
    have h24_nn :
        0 ≤ ((24 / (c * (Real.log 2) ^ 2)) * (1 / Real.log 2 + 1)) *
          (d : ℝ) * (Real.log x) ^ 3 := by positivity
    calc |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            x / (d : ℝ)|
        ≤ 1 := h1
      _ ≤ (4 / (Real.log 2) ^ 3) * (d : ℝ) * (Real.log x) ^ 3 +
            ((24 / (c * (Real.log 2) ^ 2)) * (1 / Real.log 2 + 1)) *
              (d : ℝ) * (Real.log x) ^ 3 := by linarith
      _ = C * (d : ℝ) * (Real.log x) ^ 3 := by dsimp [C]; ring
  · set N : ℕ := ⌊x⌋₊
    have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
    have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hfilt_eq :
        (Finset.Icc 1 N).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)]) =
          (Finset.Icc 1 N).filter (fun n : ℕ ↦
            Int.fract ((β * (n : ℝ) + γ) / (d : ℝ)) ∈
              Set.Ico ((a : ℝ) / d) (((a : ℝ) + 1) / d)) := by
      refine Finset.filter_congr fun n _ ↦ ?_
      exact floor_modEq_iff_fract_mem_Ico hd1 ha0 had
    have haR_nn : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
    have ha_div_nn : 0 ≤ (a : ℝ) / d := div_nonneg haR_nn hd_pos.le
    have hab_div : (a : ℝ) / d ≤ ((a : ℝ) + 1) / d :=
      div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have hb_div_le1 : ((a : ℝ) + 1) / d ≤ 1 :=
      (div_le_one hd_pos).mpr (by exact_mod_cast (show a + 1 ≤ (d : ℤ) by omega))
    have het := CircleMethod.abs_card_filter_fract_mem_le_erdos_turan
      (Finset.Icc 1 N) (fun n : ℕ ↦ (β * (n : ℝ) + γ) / (d : ℝ))
      ha_div_nn hab_div hb_div_le1 (Set.Ico ((a : ℝ) / d) (((a : ℝ) + 1) / d))
      Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self N
    rw [← hfilt_eq, show (Finset.Icc 1 N).card = N by simp,
      show (((a : ℝ) + 1) / d - (a : ℝ) / d) * (N : ℝ) = (N : ℝ) / d by ring] at het
    set L : ℕ := Nat.log 2 N
    have hcov :
        Finset.Icc 1 N ⊆
          (Finset.Icc 0 L).biUnion fun j ↦ Finset.Icc (2 ^ j) (min (2 * 2 ^ j - 1) N) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right hk.2⟩, ?_⟩
      rw [Finset.mem_Icc]
      have hlo : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
      have hhi : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self one_lt_two k
      have hpow : 2 ^ (Nat.log 2 k + 1) = 2 * 2 ^ Nat.log 2 k := by ring
      exact ⟨hlo, le_min (by omega) hk.2⟩
    let g : ℕ → ℝ := fun k ↦
      (1 / (k : ℝ)) *
        ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((k : ℝ) * ((β * (n : ℝ) + γ) / (d : ℝ)))‖
    have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg k)) (norm_nonneg _)
    have hsum_N :
        ∑ k ∈ Finset.Icc 1 N, g k ≤
          ((L : ℝ) + 1) * ((4 * (d : ℝ) / c) * (1 + Real.log x)) := by
      calc ∑ k ∈ Finset.Icc 1 N, g k
          ≤ ∑ k ∈ (Finset.Icc 0 L).biUnion (fun j ↦ Finset.Icc (2 ^ j) (min (2 * 2 ^ j - 1) N)),
              g k := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun k _ _ ↦ hg_nn k)
        _ ≤ ∑ j ∈ Finset.Icc 0 L, ∑ k ∈ Finset.Icc (2 ^ j) (min (2 * 2 ^ j - 1) N), g k :=
            sum_biUnion_le_of_nonneg _ _ hg_nn
        _ ≤ (Finset.Icc 0 L).card • ((4 * (d : ℝ) / c) * (1 + Real.log x)) :=
            Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ sum_dyadic_block_stdExp_le hc hbad hd1 hx hNx j
        _ = ((L : ℝ) + 1) * ((4 * (d : ℝ) / c) * (1 + Real.log x)) := by
            simp [nsmul_eq_mul]
    have hL_le : (L : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log x := by
      have h2L : (2 : ℝ) ^ L ≤ x := by
        have hpow_N : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
        exact (by exact_mod_cast hpow_N : (2 : ℝ) ^ L ≤ N).trans hNx
      have hlog_pow : (L : ℝ) * Real.log 2 ≤ Real.log x := by
        have h := Real.log_le_log (by positivity) h2L
        rwa [Real.log_pow] at h
      have hL_div : (L : ℝ) ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog_pow
      have h1_div : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2_pos).mpr hlogx_ge
      calc (L : ℝ) + 1 ≤ Real.log x / Real.log 2 + Real.log x / Real.log 2 :=
            add_le_add hL_div h1_div
        _ = (2 / Real.log 2) * Real.log x := by ring
    have h1log : 1 + Real.log x ≤ (1 / Real.log 2 + 1) * Real.log x := by
      have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
        rw [one_div_mul_eq_div]
        exact (one_le_div hlog2_pos).mpr hlogx_ge
      linarith
    have hN_div_le : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have hfloor_err : |(N : ℝ) / d - x / d| ≤ 1 := by
      rw [show (N : ℝ) / d - x / d = -(x - (N : ℝ)) / d by ring, abs_div, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hNx), abs_of_pos hd_pos]
      exact (div_le_one hd_pos).mpr (by linarith)
    have hlog2_to_log3 :
        3 * (((2 / Real.log 2) * Real.log x) *
          ((4 * (d : ℝ) / c) * ((1 / Real.log 2 + 1) * Real.log x))) ≤
          ((24 / (c * (Real.log 2) ^ 2)) * (1 / Real.log 2 + 1)) *
            (d : ℝ) * (Real.log x) ^ 3 := by
      have h1 : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2_pos).mpr hlogx_ge
      calc 3 * (((2 / Real.log 2) * Real.log x) *
              ((4 * (d : ℝ) / c) * ((1 / Real.log 2 + 1) * Real.log x)))
          = ((24 / (c * Real.log 2)) * (1 / Real.log 2 + 1) * (d : ℝ) * (Real.log x) ^ 2) * 1 := by
              ring
        _ ≤ ((24 / (c * Real.log 2)) * (1 / Real.log 2 + 1) * (d : ℝ) * (Real.log x) ^ 2) *
              (Real.log x / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((24 / (c * (Real.log 2) ^ 2)) * (1 / Real.log 2 + 1)) *
              (d : ℝ) * (Real.log x) ^ 3 := by
            field_simp [hlog2_pos.ne', hc.ne']
    have hsum_bound :
        3 * ∑ k ∈ Finset.Icc 1 N, g k ≤
          ((24 / (c * (Real.log 2) ^ 2)) * (1 / Real.log 2 + 1)) *
            (d : ℝ) * (Real.log x) ^ 3 := by
      refine (mul_le_mul_of_nonneg_left (hsum_N.trans ?_) (by positivity)).trans hlog2_to_log3
      exact mul_le_mul hL_le
        (mul_le_mul_of_nonneg_left h1log (by positivity))
        (by positivity) (by positivity)
    set cardR : ℝ :=
      (((Finset.Icc 1 N).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ)
    calc |cardR - x / d|
        = |(cardR - (N : ℝ) / d) + ((N : ℝ) / d - x / d)| := by ring_nf
      _ ≤ |cardR - (N : ℝ) / d| + |(N : ℝ) / d - x / d| := abs_add_le _ _
      _ ≤ 3 * ((N : ℝ) / ((N : ℝ) + 1) + ∑ k ∈ Finset.Icc 1 N, g k) + 1 :=
          add_le_add het hfloor_err
      _ ≤ 4 + 3 * ∑ k ∈ Finset.Icc 1 N, g k := by linarith
      _ ≤ (4 / (Real.log 2) ^ 3) * (d : ℝ) * (Real.log x) ^ 3 +
            ((24 / (c * (Real.log 2) ^ 2)) * (1 / Real.log 2 + 1)) *
              (d : ℝ) * (Real.log x) ^ 3 := add_le_add hconst_bound hsum_bound
      _ = C * (d : ℝ) * (Real.log x) ^ 3 := by dsimp [C]; ring

/-- **Begunts--Goryashin equidistribution of shifted Beatty sequences in arithmetic progressions
(at fixed $\gamma \in [0, \beta)$)**: if $\beta > 1$ has bounded partial quotients and
$0 \le \gamma < \beta$, then there exists $C > 0$ such that for all integers $d \ge 2$ and
$0 \le a < d$ and all $x \ge 2$,
$$
  \left| \#\{1 \le n \le x : \lfloor \beta n + \gamma \rfloor \equiv a \pmod{d}\} - \frac{x}{d}
  \right| \le C d (\log x)^3.
$$ -/
theorem exists_card_shiftedSeq_modEq_sub_le {β γ : ℝ} (hβ1 : 1 < β)
    (hbpq : Real.HasBoundedPartialQuotients β) (hγ0 : 0 ≤ γ) (hγβ : γ < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (a : ℤ), 2 ≤ d → 0 ≤ a → a < (d : ℤ) →
        ∀ x : ℝ, 2 ≤ x →
          |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            x / (d : ℝ)| ≤ C * (d : ℝ) * (Real.log x) ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_card_shiftedSeq_modEq_sub_le_uniform hβ1 hbpq
  exact ⟨C, hC, h γ hγ0 hγβ⟩

/-- Concrete intended-domain witness at $\beta = \sqrt{2}$ instantiating both $1 < \sqrt{2}$ and
`Real.hasBoundedPartialQuotients_sqrt_two`. -/
theorem exists_card_shiftedSeq_modEq_sub_le_sqrt_two :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 ≤ γ → γ < √2 →
      ∀ (d : ℕ) (a : ℤ), 2 ≤ d → 0 ≤ a → a < (d : ℤ) →
        ∀ x : ℝ, 2 ≤ x →
          |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
              ⌊√2 * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            x / (d : ℝ)| ≤ C * (d : ℝ) * (Real.log x) ^ 3 := by
  have hgt1 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact exists_card_shiftedSeq_modEq_sub_le_uniform hgt1 Real.hasBoundedPartialQuotients_sqrt_two

/-! ### 4. Dyadic Value-Window Corollaries on `X ≤ ⌊β * n + γ⌋ < 2 * X` -/

private lemma le_cast_floor_iff_ceil_le (X z : ℝ) :
    X ≤ (⌊z⌋ : ℝ) ↔ (⌈X⌉ : ℝ) ≤ z := by
  rw [← Int.ceil_le, Int.le_floor]

private lemma cast_floor_lt_iff_lt_ceil (Y z : ℝ) :
    (⌊z⌋ : ℝ) < Y ↔ z < (⌈Y⌉ : ℝ) := by
  rw [← not_le, le_cast_floor_iff_ceil_le, not_le]

private lemma shiftedSeq_mem_dyadic_iff {β γ X : ℝ} (hβ : 0 < β) (n : ℕ) :
    (X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X) ↔
      (((⌈X⌉ : ℝ) - γ) / β ≤ (n : ℝ) ∧ (n : ℝ) < ((⌈2 * X⌉ : ℝ) - γ) / β) := by
  rw [le_cast_floor_iff_ceil_le, cast_floor_lt_iff_lt_ceil, div_le_iff₀ hβ, lt_div_iff₀ hβ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private lemma le_floor_two_mul_of_shiftedSeq_lt {β γ X : ℝ} (hβ1 : 1 ≤ β) (hγ0 : 0 ≤ γ)
    {n : ℕ} (hlt : (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X) :
    n ≤ ⌊2 * X⌋₊ := by
  have hn_le_fl : (n : ℤ) ≤ ⌊β * (n : ℝ) + γ⌋ := by
    rw [Int.le_floor, Int.cast_natCast]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hn_lt : (n : ℝ) < 2 * X :=
    (by exact_mod_cast hn_le_fl : (n : ℝ) ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ)).trans_lt hlt
  exact Nat.le_floor hn_lt.le

/-- **Unfiltered ($d = 1$) dyadic Beatty window count**: for all $\beta > 1$,
$0 \le \gamma < \beta$, and $X > 0$,
$$
  \left| \#\{1 \le n \le \lfloor 2 X \rfloor_+ : X \le \lfloor \beta n + \gamma \rfloor < 2 X\}
    - \frac{X}{\beta} \right| \le 3.
$$ -/
theorem abs_card_shiftedSeq_dyadic_sub_le {β γ X : ℝ} (hβ1 : 1 < β)
    (hγ0 : 0 ≤ γ) (hγβ : γ < β) (hX : 0 < X) :
    |(((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
        X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X)).card : ℝ) -
      X / β| ≤ 3 := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  set y₁ : ℝ := ((⌈X⌉ : ℝ) - γ) / β
  set y₂ : ℝ := ((⌈2 * X⌉ : ℝ) - γ) / β
  set L : ℤ := max 1 ⌈y₁⌉
  set R : ℤ := ⌈y₂⌉
  have hbij_card :
      ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
          X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X)).card =
        (Finset.Ico L R).card := by
    refine Finset.card_bij (fun n _ ↦ (n : ℤ)) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn_Icc, hn_win⟩ := Finset.mem_filter.mp hn
      obtain ⟨hy₁, hy₂⟩ := (shiftedSeq_mem_dyadic_iff hβ_pos n).mp hn_win
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hn_Icc).1
      have hceil1 : ⌈y₁⌉ ≤ (n : ℤ) := Int.ceil_le.mpr hy₁
      have hceil2 : (n : ℤ) < ⌈y₂⌉ := by
        rw [← not_le, Int.ceil_le, not_le]
        exact hy₂
      exact Finset.mem_Ico.mpr ⟨max_le hn1 hceil1, hceil2⟩
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Finset.mem_Ico] at hz
      have hz1 : 1 ≤ z := (le_max_left 1 ⌈y₁⌉).trans hz.1
      set n : ℕ := z.toNat
      have hn_cast : (n : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hnR : (n : ℝ) = (z : ℝ) := by exact_mod_cast hn_cast
      have hy₁ : y₁ ≤ (n : ℝ) := by
        rw [hnR]
        exact Int.ceil_le.mp ((le_max_right 1 ⌈y₁⌉).trans hz.1)
      have hy₂ : (n : ℝ) < y₂ := by
        rw [hnR]
        by_contra hge
        push Not at hge
        exact hz.2.not_ge (Int.ceil_le.mpr hge)
      have hwin : X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X :=
        (shiftedSeq_mem_dyadic_iff hβ_pos n).mpr ⟨hy₁, hy₂⟩
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega, le_floor_two_mul_of_shiftedSeq_lt hβ1.le hγ0 hwin.2⟩, hwin⟩, hn_cast⟩
  rw [hbij_card]
  have hceilX_lo : X ≤ (⌈X⌉ : ℝ) := Int.le_ceil X
  have hceilX_hi : (⌈X⌉ : ℝ) < X + 1 := Int.ceil_lt_add_one X
  have hceil2X_lo : 2 * X ≤ (⌈2 * X⌉ : ℝ) := Int.le_ceil (2 * X)
  have hceil2X_hi : (⌈2 * X⌉ : ℝ) < 2 * X + 1 := Int.ceil_lt_add_one (2 * X)
  have hceilX_ge1 : (1 : ℝ) ≤ (⌈X⌉ : ℝ) := by
    exact_mod_cast (Int.one_le_ceil_iff.mpr hX)
  have hy₁_gt : -1 < y₁ := by
    dsimp [y₁]
    rw [lt_div_iff₀ hβ_pos]
    linarith
  have hL_lo : y₁ ≤ (L : ℝ) := by
    dsimp [L]
    push_cast
    exact (Int.le_ceil y₁).trans (le_max_right 1 _)
  have hL_hi : (L : ℝ) < y₁ + 2 := by
    dsimp [L]
    push_cast
    exact max_lt (by linarith) (by linarith [Int.ceil_lt_add_one y₁])
  have hR_lo : y₂ ≤ (R : ℝ) := Int.le_ceil y₂
  have hR_hi : (R : ℝ) < y₂ + 1 := Int.ceil_lt_add_one y₂
  have hdiff_y : |y₂ - y₁ - X / β| < 1 := by
    have heq : y₂ - y₁ - X / β = ((⌈2 * X⌉ : ℝ) - (⌈X⌉ : ℝ) - X) / β := by
      dsimp [y₁, y₂]; ring
    rw [heq, abs_div, abs_of_pos hβ_pos]
    refine (div_lt_one hβ_pos).mpr ?_
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdiff_abs := abs_lt.mp hdiff_y
  rcases le_or_gt R L with hRL | hLR
  · rw [Finset.Ico_eq_empty_of_le hRL, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg]
    have hRL_R : (R : ℝ) ≤ (L : ℝ) := by exact_mod_cast hRL
    rw [abs_of_pos (div_pos hX hβ_pos)]
    linarith
  · have hcard_Ico : ((Finset.Ico L R).card : ℝ) = (R : ℝ) - (L : ℝ) := by
      rw [Int.card_Ico]
      have hnn : 0 ≤ R - L := by omega
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcard_Ico, abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma abs_card_strict_prefix_modEq_sub_le {β γ C₀ : ℝ} {d : ℕ} {a : ℤ}
    (hd : 2 ≤ d)
    (hpref : ∀ x : ℝ, 2 ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
          ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
        x / (d : ℝ)| ≤ C₀ * (d : ℝ) * (Real.log x) ^ 3)
    (hC₀ : 0 ≤ C₀) {X y : ℝ} (hX : 2 ≤ X) (hyX : y ≤ 2 * X + 1) :
    |(((Finset.Icc 1 ⌊max 0 y⌋₊).filter (fun n : ℕ ↦
        (n : ℝ) < y ∧ ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
      max 0 y / (d : ℝ)| ≤ 1 + 27 * C₀ * (d : ℝ) * (Real.log X) ^ 3 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hrhs_nn : 0 ≤ 27 * C₀ * (d : ℝ) * (Real.log X) ^ 3 := by positivity
  rcases lt_or_ge y 2 with hy2 | hy2
  · set S := (Finset.Icc 1 ⌊max 0 y⌋₊).filter (fun n : ℕ ↦
      (n : ℝ) < y ∧ ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])
    have hS_sub : S ⊆ {1} := by
      intro n hn
      obtain ⟨hn_Icc, hn_lt, _⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
      have hn_lt2 : (n : ℝ) < 2 := hn_lt.trans hy2
      have hn_le1 : n < 2 := by exact_mod_cast hn_lt2
      exact Finset.mem_singleton.mpr (by omega)
    have hcard_le1 : (S.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans (by simp)
    have hcard_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hdiv_nn : 0 ≤ max 0 y / (d : ℝ) := div_nonneg (le_max_left 0 y) hd_pos.le
    have hdiv_le1 : max 0 y / (d : ℝ) ≤ 1 := by
      have hmax_lt2 : max 0 y ≤ 2 := max_le (by norm_num) hy2.le
      have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact (div_le_one hd_pos).mpr (hmax_lt2.trans hd_ge2)
    have habs_le1 : |(S.card : ℝ) - max 0 y / (d : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hmax_eq : max 0 y = y := max_eq_right (by linarith)
    rw [hmax_eq]
    set S_lt := (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦
      (n : ℝ) < y ∧ ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])
    set S_le := (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦
      ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])
    have hsub : S_lt ⊆ S_le := fun n hn ↦ by
      obtain ⟨hn_Icc, _, hmod⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn_Icc, hmod⟩
    have hsdiff_sub : S_le \ S_lt ⊆ {⌊y⌋₊} := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      obtain ⟨hn_Icc, hmod⟩ := Finset.mem_filter.mp hn.1
      have hnot_lt : ¬ ((n : ℝ) < y) := fun hlt ↦
        hn.2 (Finset.mem_filter.mpr ⟨hn_Icc, hlt, hmod⟩)
      have hn_le_fl : n ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hn_Icc).2
      have hfl_le_y : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hn_eq_y : (n : ℝ) = y := le_antisymm ((Nat.cast_le.mpr hn_le_fl).trans hfl_le_y)
        (not_lt.mp hnot_lt)
      have hn_eq_fl : n = ⌊y⌋₊ := by
        rw [← hn_eq_y, Nat.floor_natCast]
      exact Finset.mem_singleton.mpr hn_eq_fl
    have hcard_diff : |(S_lt.card : ℝ) - (S_le.card : ℝ)| ≤ 1 := by
      have hle1 : (S_le \ S_lt).card ≤ 1 :=
        (Finset.card_le_card hsdiff_sub).trans (by simp)
      have h1 : S_le.card - S_lt.card ≤ 1 := by
        rw [← Finset.card_sdiff_of_subset hsub]; exact hle1
      have h2 : S_lt.card ≤ S_le.card := Finset.card_le_card hsub
      rw [abs_le]
      exact ⟨by exact_mod_cast (by omega : -1 ≤ (S_lt.card : ℤ) - S_le.card),
        by exact_mod_cast (by omega : (S_lt.card : ℤ) - S_le.card ≤ 1)⟩
    have hy_le_cube : y ≤ X ^ 3 := by
      have hcube : 2 * X + 1 ≤ X ^ 3 := by
        nlinarith [mul_nonneg (show 0 ≤ X - 2 by linarith) (sq_nonneg X)]
      exact hyX.trans hcube
    have hlogy_le : Real.log y ≤ 3 * Real.log X := by
      have h := Real.log_le_log (by linarith) hy_le_cube
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hpow_log : (Real.log y) ^ 3 ≤ 27 * (Real.log X) ^ 3 := by
      calc (Real.log y) ^ 3 ≤ (3 * Real.log X) ^ 3 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogy_le 3
        _ = 27 * (Real.log X) ^ 3 := by ring
    have hpref_y := hpref y hy2
    have hstep_mul :
        C₀ * (d : ℝ) * (Real.log y) ^ 3 ≤ 27 * C₀ * (d : ℝ) * (Real.log X) ^ 3 := by
      calc C₀ * (d : ℝ) * (Real.log y) ^ 3
          ≤ C₀ * (d : ℝ) * (27 * (Real.log X) ^ 3) :=
            mul_le_mul_of_nonneg_left hpow_log (by positivity)
        _ = 27 * C₀ * (d : ℝ) * (Real.log X) ^ 3 := by ring
    calc |(S_lt.card : ℝ) - y / (d : ℝ)|
        = |((S_lt.card : ℝ) - (S_le.card : ℝ)) + ((S_le.card : ℝ) - y / (d : ℝ))| := by ring_nf
      _ ≤ |(S_lt.card : ℝ) - (S_le.card : ℝ)| + |(S_le.card : ℝ) - y / (d : ℝ)| :=
          abs_add_le _ _
      _ ≤ 1 + C₀ * (d : ℝ) * (Real.log y) ^ 3 := add_le_add hcard_diff hpref_y
      _ ≤ 1 + 27 * C₀ * (d : ℝ) * (Real.log X) ^ 3 := by linarith

/-- **Dyadic Beatty progression equidistribution (uniform in $\gamma \in [0, \beta)$, valid for all
$d \ge 1$)**: if $\beta > 1$ has bounded partial quotients, then there exists a constant $C > 0$
depending only on $\beta$ such that for all $\gamma \in [0, \beta)$, all integers $d \ge 1$ and
$a \in \mathbb{Z}$, and all $X \ge 2$,
$$
  \left| \#\{1 \le n \le \lfloor 2 X \rfloor_+ : X \le \lfloor \beta n + \gamma \rfloor < 2 X
    \text{ and } \lfloor \beta n + \gamma \rfloor \equiv a \pmod{d}\}
    - \frac{X}{\beta d} \right| \le C d (\log X)^3.
$$ -/
theorem exists_card_shiftedSeq_dyadic_modEq_sub_le_uniform {β : ℝ} (hβ1 : 1 < β)
    (hbpq : Real.HasBoundedPartialQuotients β) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 ≤ γ → γ < β →
      ∀ (d : ℕ) (a : ℤ), 1 ≤ d →
        ∀ X : ℝ, 2 ≤ X →
          |(((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
              X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
                (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
                  ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            X / (β * (d : ℝ))| ≤ C * (d : ℝ) * (Real.log X) ^ 3 := by
  obtain ⟨C₀, hC₀_pos, hpref_all⟩ := exists_card_shiftedSeq_modEq_sub_le_uniform hβ1 hbpq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 3 / (Real.log 2) ^ 3 + 54 * C₀
  refine ⟨C, by positivity, fun γ hγ0 hγβ d a hd1 X hX ↦ ?_⟩
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log zero_lt_two hX
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hthree_bound : 3 ≤ (3 / (Real.log 2) ^ 3) * (d : ℝ) * (Real.log X) ^ 3 := by
    have hpow : (Real.log 2) ^ 3 ≤ (Real.log X) ^ 3 :=
      pow_le_pow_left₀ hlog2_pos.le hlogX_ge 3
    calc (3 : ℝ) = (3 / (Real.log 2) ^ 3) * 1 * (Real.log 2) ^ 3 := by
          field_simp [hlog2_pos.ne']
      _ ≤ (3 / (Real.log 2) ^ 3) * (d : ℝ) * (Real.log X) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_ge1 (by positivity)) hpow
            (by positivity) (by positivity)
  rcases eq_or_lt_of_le hd1 with rfl | hd2_lt
  · have hmod1 : ∀ m : ℤ, m ≡ a [ZMOD (1 : ℤ)] := fun m ↦ Int.modEq_one
    have hfilt1 :
        (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
          X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
            (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
              ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD ((1 : ℕ) : ℤ)]) =
        (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
          X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X) := by
      refine Finset.filter_congr fun n _ ↦ ?_
      simp [hmod1]
    rw [hfilt1, Nat.cast_one, mul_one]
    have hX_pos : 0 < X := by linarith
    have hunfilt := abs_card_shiftedSeq_dyadic_sub_le hβ1 hγ0 hγβ hX_pos
    have h54_nn : 0 ≤ 54 * C₀ * 1 * (Real.log X) ^ 3 := by
      have : 0 ≤ Real.log X := hlog2_pos.le.trans hlogX_ge
      positivity
    rw [Nat.cast_one] at hthree_bound
    calc |(((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
              X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X)).card : ℝ) -
            X / β|
        ≤ 3 := hunfilt
      _ ≤ (3 / (Real.log 2) ^ 3) * 1 * (Real.log X) ^ 3 + 54 * C₀ * 1 * (Real.log X) ^ 3 := by
          linarith
      _ = C * 1 * (Real.log X) ^ 3 := by dsimp [C]; ring
  · have hd2 : 2 ≤ d := hd2_lt
    have hdZ_pos : (0 : ℤ) < (d : ℤ) := by omega
    have hd_pos : (0 : ℝ) < d := by positivity
    set a' : ℤ := a % (d : ℤ)
    have ha'0 : 0 ≤ a' := Int.emod_nonneg a hdZ_pos.ne'
    have ha'd : a' < (d : ℤ) := Int.emod_lt_of_pos a hdZ_pos
    have ha'_mod : a' ≡ a [ZMOD (d : ℤ)] :=
      Int.modEq_iff_dvd.mpr
        ⟨a / (d : ℤ), by dsimp [a']; linarith [Int.mul_ediv_add_emod a (d : ℤ)]⟩
    have hfilt_mod :
        (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
          X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
            (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
              ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)]) =
        (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
          X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
            (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
              ⌊β * (n : ℝ) + γ⌋ ≡ a' [ZMOD (d : ℤ)]) := by
      refine Finset.filter_congr fun n _ ↦ ?_
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ h.trans ha'_mod.symm, fun h ↦ h.trans ha'_mod⟩
    rw [hfilt_mod]
    set y₁ : ℝ := ((⌈X⌉ : ℝ) - γ) / β
    set y₂ : ℝ := ((⌈2 * X⌉ : ℝ) - γ) / β
    have hy₁₂ : y₁ ≤ y₂ := by
      dsimp [y₁, y₂]
      refine div_le_div_of_nonneg_right ?_ hβ_pos.le
      have hceil_le : ⌈X⌉ ≤ ⌈2 * X⌉ := Int.ceil_mono (by linarith)
      have hceil_R : (⌈X⌉ : ℝ) ≤ (⌈2 * X⌉ : ℝ) := by exact_mod_cast hceil_le
      linarith
    let S_lt : ℝ → Finset ℕ := fun y ↦
      (Finset.Icc 1 ⌊max 0 y⌋₊).filter (fun n : ℕ ↦
        (n : ℝ) < y ∧ ⌊β * (n : ℝ) + γ⌋ ≡ a' [ZMOD (d : ℤ)])
    have hS_sub : S_lt y₁ ⊆ S_lt y₂ := by
      intro n hn
      obtain ⟨hn_Icc, hn_lt, hmod⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn_fl⟩ := Finset.mem_Icc.mp hn_Icc
      have hmax_le : max 0 y₁ ≤ max 0 y₂ := max_le_max_left 0 hy₁₂
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn1, hn_fl.trans (Nat.floor_mono hmax_le)⟩,
          hn_lt.trans_le hy₁₂, hmod⟩
    set D := (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
      X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
        (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
          ⌊β * (n : ℝ) + γ⌋ ≡ a' [ZMOD (d : ℤ)])
    have hD_eq : D = S_lt y₂ \ S_lt y₁ := by
      ext n
      simp only [D, S_lt, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn1, _⟩, hlo, hhi, hmod⟩
        obtain ⟨hy₁_le, hy₂_lt⟩ := (shiftedSeq_mem_dyadic_iff hβ_pos n).mp ⟨hlo, hhi⟩
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hn_fl2 : n ≤ ⌊max 0 y₂⌋₊ :=
          Nat.le_floor (hy₂_lt.le.trans (le_max_right 0 y₂))
        exact ⟨⟨⟨hn1, hn_fl2⟩, hy₂_lt, hmod⟩, fun ⟨_, hlt1, _⟩ ↦ hlt1.not_ge hy₁_le⟩
      · rintro ⟨⟨⟨hn1, _⟩, hy₂_lt, hmod⟩, hnot1⟩
        have hy₁_le : y₁ ≤ (n : ℝ) := by
          by_contra hlt1
          push Not at hlt1
          have hn_fl1 : n ≤ ⌊max 0 y₁⌋₊ :=
            Nat.le_floor (hlt1.le.trans (le_max_right 0 y₁))
          exact hnot1 ⟨⟨hn1, hn_fl1⟩, hlt1, hmod⟩
        obtain ⟨hlo, hhi⟩ := (shiftedSeq_mem_dyadic_iff hβ_pos n).mpr ⟨hy₁_le, hy₂_lt⟩
        exact ⟨⟨hn1, le_floor_two_mul_of_shiftedSeq_lt hβ1.le hγ0 hhi⟩,
          hlo, hhi, hmod⟩
    have hD_card : (D.card : ℝ) = ((S_lt y₂).card : ℝ) - ((S_lt y₁).card : ℝ) := by
      rw [hD_eq, Finset.card_sdiff_of_subset hS_sub]
      exact Nat.cast_sub (Finset.card_le_card hS_sub)
    have hy₂_hi : y₂ ≤ 2 * X + 1 := by
      dsimp [y₂]
      have hceil_hi : (⌈2 * X⌉ : ℝ) < 2 * X + 1 := Int.ceil_lt_add_one (2 * X)
      rw [div_le_iff₀ hβ_pos]
      nlinarith
    have hy₁_hi : y₁ ≤ 2 * X + 1 := hy₁₂.trans hy₂_hi
    have hb₁ := abs_card_strict_prefix_modEq_sub_le hd2
      (hpref_all γ hγ0 hγβ d a' hd2 ha'0 ha'd) hC₀_pos.le hX hy₁_hi
    have hb₂ := abs_card_strict_prefix_modEq_sub_le hd2
      (hpref_all γ hγ0 hγβ d a' hd2 ha'0 ha'd) hC₀_pos.le hX hy₂_hi
    have hy₁_gt : -1 < y₁ := by
      dsimp [y₁]
      have hceilX_lo : X ≤ (⌈X⌉ : ℝ) := Int.le_ceil X
      rw [lt_div_iff₀ hβ_pos]
      linarith
    have hy₂_gt : -1 < y₂ := hy₁_gt.trans_le hy₁₂
    have hmax1 : 0 ≤ max 0 y₁ - y₁ ∧ max 0 y₁ - y₁ ≤ 1 :=
      ⟨sub_nonneg.mpr (le_max_right 0 y₁),
        sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
    have hmax2 : 0 ≤ max 0 y₂ - y₂ ∧ max 0 y₂ - y₂ ≤ 1 :=
      ⟨sub_nonneg.mpr (le_max_right 0 y₂),
        sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
    have hdiff_y : |y₂ - y₁ - X / β| ≤ 1 := by
      have heq : y₂ - y₁ - X / β = ((⌈2 * X⌉ : ℝ) - (⌈X⌉ : ℝ) - X) / β := by
        dsimp [y₁, y₂]; ring
      rw [heq, abs_div, abs_of_pos hβ_pos]
      refine (div_le_one hβ_pos).mpr ?_
      rw [abs_le]
      have h1 := Int.le_ceil X
      have h2 := Int.ceil_lt_add_one X
      have h3 := Int.le_ceil (2 * X)
      have h4 := Int.ceil_lt_add_one (2 * X)
      exact ⟨by linarith, by linarith⟩
    have hmain_err : |(max 0 y₂ / (d : ℝ) - max 0 y₁ / (d : ℝ)) - X / (β * (d : ℝ))| ≤ 1 := by
      have hrew : (max 0 y₂ / (d : ℝ) - max 0 y₁ / (d : ℝ)) - X / (β * (d : ℝ)) =
          (((max 0 y₂ - y₂) - (max 0 y₁ - y₁)) + (y₂ - y₁ - X / β)) / (d : ℝ) := by
        field_simp [hβ_pos.ne', hd_pos.ne']
        ring
      rw [hrew, abs_div, abs_of_pos hd_pos]
      have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have hnum_le2 : |((max 0 y₂ - y₂) - (max 0 y₁ - y₁)) + (y₂ - y₁ - X / β)| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        have hsub_max : |(max 0 y₂ - y₂) - (max 0 y₁ - y₁)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hmax1.2, hmax2.1], by linarith [hmax1.1, hmax2.2]⟩
        linarith
      exact (div_le_one hd_pos).mpr (hnum_le2.trans hd_ge2)
    calc |(D.card : ℝ) - X / (β * (d : ℝ))|
        = |(((S_lt y₂).card : ℝ) - max 0 y₂ / (d : ℝ)) -
            (((S_lt y₁).card : ℝ) - max 0 y₁ / (d : ℝ)) +
            ((max 0 y₂ / (d : ℝ) - max 0 y₁ / (d : ℝ)) - X / (β * (d : ℝ)))| := by
          rw [hD_card]; ring_nf
      _ ≤ |(((S_lt y₂).card : ℝ) - max 0 y₂ / (d : ℝ)) -
            (((S_lt y₁).card : ℝ) - max 0 y₁ / (d : ℝ))| +
            |(max 0 y₂ / (d : ℝ) - max 0 y₁ / (d : ℝ)) - X / (β * (d : ℝ))| :=
          abs_add_le _ _
      _ ≤ (|((S_lt y₂).card : ℝ) - max 0 y₂ / (d : ℝ)| +
            |((S_lt y₁).card : ℝ) - max 0 y₁ / (d : ℝ)|) + 1 :=
          add_le_add (abs_sub _ _) hmain_err
      _ ≤ 3 + 54 * C₀ * (d : ℝ) * (Real.log X) ^ 3 := by linarith
      _ ≤ (3 / (Real.log 2) ^ 3) * (d : ℝ) * (Real.log X) ^ 3 +
            54 * C₀ * (d : ℝ) * (Real.log X) ^ 3 := by linarith
      _ = C * (d : ℝ) * (Real.log X) ^ 3 := by dsimp [C]; ring

/-- Fixed-$\gamma$ specialization of `Beatty.exists_card_shiftedSeq_dyadic_modEq_sub_le_uniform`
for $0 \le \gamma < \beta$ and all $d \ge 1$. -/
theorem exists_card_shiftedSeq_dyadic_modEq_sub_le {β γ : ℝ} (hβ1 : 1 < β)
    (hbpq : Real.HasBoundedPartialQuotients β) (hγ0 : 0 ≤ γ) (hγβ : γ < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (a : ℤ), 1 ≤ d →
        ∀ X : ℝ, 2 ≤ X →
          |(((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
              X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
                (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
                  ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            X / (β * (d : ℝ))| ≤ C * (d : ℝ) * (Real.log X) ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_card_shiftedSeq_dyadic_modEq_sub_le_uniform hβ1 hbpq
  exact ⟨C, hC, h γ hγ0 hγβ⟩

/-- Set-cardinality (`Set.ncard`) identification for elements of `Beatty.shiftedSet β γ` in a
dyadic interval $[X, 2 X)$ and a residue class modulo $d$ when $\beta > 1$ and $\gamma \ge 0$. -/
theorem ncard_shiftedSet_dyadic_modEq_eq_card_filter {β γ : ℝ} (hβ1 : 1 < β)
    (hγ0 : 0 ≤ γ) (X : ℝ) (d : ℕ) (a : ℤ) :
    {m : ℤ | m ∈ shiftedSet β γ ∧ X ≤ (m : ℝ) ∧ (m : ℝ) < 2 * X ∧
        m ≡ a [ZMOD (d : ℤ)]}.ncard =
      ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
        X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
          (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
            ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card := by
  classical
  set F := (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
    X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
      (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
        ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])
  have himg :
      {m : ℤ | m ∈ shiftedSet β γ ∧ X ≤ (m : ℝ) ∧ (m : ℝ) < 2 * X ∧
          m ≡ a [ZMOD (d : ℤ)]} =
        ((F.image (shiftedSeq β γ)) : Set ℤ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, F,
      Finset.mem_filter, Finset.mem_Icc, mem_shiftedSet_iff, shiftedSeq_def]
    constructor
    · rintro ⟨⟨n, hn1, rfl⟩, hlo, hhi, hmod⟩
      exact ⟨n, ⟨⟨hn1, le_floor_two_mul_of_shiftedSeq_lt hβ1.le hγ0 hhi⟩, hlo, hhi, hmod⟩, rfl⟩
    · rintro ⟨n, ⟨⟨hn1, _⟩, hlo, hhi, hmod⟩, rfl⟩
      exact ⟨⟨n, hn1, rfl⟩, hlo, hhi, hmod⟩
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective F (shiftedSeq_injective hβ1 γ)]

/-- Set-cardinality (`Set.ncard`) identification for unfiltered elements of `Beatty.shiftedSet β γ`
in a dyadic interval $[X, 2 X)$ when $\beta > 1$ and $\gamma \ge 0$. -/
theorem ncard_shiftedSet_dyadic_eq_card_filter {β γ : ℝ} (hβ1 : 1 < β)
    (hγ0 : 0 ≤ γ) (X : ℝ) :
    {m : ℤ | m ∈ shiftedSet β γ ∧ X ≤ (m : ℝ) ∧ (m : ℝ) < 2 * X}.ncard =
      ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
        X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X)).card := by
  have h1 := ncard_shiftedSet_dyadic_modEq_eq_card_filter hβ1 hγ0 X 1 0
  have hset :
      {m : ℤ | m ∈ shiftedSet β γ ∧ X ≤ (m : ℝ) ∧ (m : ℝ) < 2 * X ∧
          m ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]} =
        {m : ℤ | m ∈ shiftedSet β γ ∧ X ≤ (m : ℝ) ∧ (m : ℝ) < 2 * X} := by
    ext m; simp [Int.modEq_one]
  have hfin :
      (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
          X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
            (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
              ⌊β * (n : ℝ) + γ⌋ ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]) =
        (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
          X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X) := by
    refine Finset.filter_congr fun n _ ↦ ?_
    simp [Int.modEq_one]
  rwa [hset, hfin] at h1

end Beatty

end Papers.arxiv_2204_12287
