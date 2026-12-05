module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00509.Defs
public import Papers.arxiv_2208_00509.OrderedSimplex
public import Papers.arxiv_2208_00509.SorgenfreyInterval

/-!
# Homogeneity of the Second Symmetric Product $\mathcal{F}_2(\mathbb{S})$

This module formalizes Section 4 and Theorem 1.4 of Barría and
Martínez-Ranero:

- Sorgenfrey rectangles $[a, b) \times [c, d) \subseteq [0, 1)_{\mathbb{S}}^2$ (`SorgenfreyRect`),
  their Euclidean closures (`SorgenfreyRect.euclidClosure`), lower/upper vertical halves
  (`SorgenfreyRect.lowerHalf`, `SorgenfreyRect.upperHalf`), and diagonal reflections
  (`SorgenfreyRect.reflect`).
- The bounding lines $L_{k+1}$ (`lineUpper`) and $\tilde{L}_{k+2}$ (`lineLower`) and the
  countable pairwise disjoint Whitney rectangle partition of $\Delta_2([0, 1)_{\mathbb{S}})
  \setminus \Delta$ (`proposition_4_1_rectangle_partition`, `Proposition 4.1`).
- The piecewise-affine homeomorphism $\Delta_2(\mathbb{S}) \simeq_t \mathbb{S}^2$
  (`theorem_4_3_delta2_homeomorph_sorgenfrey_sq`, `Theorem 4.3`), the induced homeomorphism
  $\mathcal{F}_2(\mathbb{S}) \simeq_t \mathbb{S}^2$ (`corollary_4_4_F2_sorgenfrey_homeomorph`),
  and the topological homogeneity of $\mathcal{F}_2(\mathbb{S})$
  (`corollary_4_4_F2_sorgenfrey_homogeneous`, `Corollary 4.4` / `Theorem 1.4`).

## Main declarations

- `Papers.arxiv_2208_00509.SorgenfreyRect`, `Papers.arxiv_2208_00509.SorgenfreyRect.toSet`,
  `Papers.arxiv_2208_00509.SorgenfreyRect.euclidClosure`,
  `Papers.arxiv_2208_00509.SorgenfreyRect.lowerHalf`,
  `Papers.arxiv_2208_00509.SorgenfreyRect.upperHalf`,
  `Papers.arxiv_2208_00509.SorgenfreyRect.reflect`:
  Sorgenfrey rectangles in $[0, 1)_{\mathbb{S}}^2$ and their operations (`main.tex` lines 328–350).
- `Papers.arxiv_2208_00509.lineUpper`, `Papers.arxiv_2208_00509.lineLower`:
  the non-vertical bounding lines $L_{k+1}$ ($k + 1 \ge 1$) and $\tilde{L}_{k+2}$ ($k + 2 \ge 2$)
  (`main.tex` lines 330, 390).
- `Papers.arxiv_2208_00509.proposition_4_1_rectangle_partition`:
  `Proposition 4.1`, the countable pairwise disjoint Sorgenfrey rectangle
  partition of $\Delta_2([0, 1)_{\mathbb{S}}) \setminus \Delta$.
- `Papers.arxiv_2208_00509.proposition_4_1_strict_lt_one_counterexample`:
  counterexample showing `Proposition 4.1` clauses `(1)` and `(3)` fail under the literal
  strict bound $d < 1$ (`main.tex` line 328).
- `Papers.arxiv_2208_00509.theorem_4_3_delta2_homeomorph_sorgenfrey_sq`:
  `Theorem 4.3`, proving $\Delta_2(\mathbb{S}) \simeq_t \mathbb{S}^2$.
- `Papers.arxiv_2208_00509.corollary_4_4_F2_sorgenfrey_homeomorph`,
  `Papers.arxiv_2208_00509.corollary_4_4_F2_sorgenfrey_homogeneous`:
  `Corollary 4.4` / `Theorem 1.4`, proving $\mathcal{F}_2(\mathbb{S}) \simeq_t
  \mathbb{S}^2$ and homogeneity of $\mathcal{F}_2(\mathbb{S})$.

## Source correspondence

- `main.tex` Section 1 (`lines 111–113`): `corollary_4_4_F2_sorgenfrey_homeomorph`,
  `corollary_4_4_F2_sorgenfrey_homogeneous`.
- `main.tex` Section 4 (`lines 324–401`): `SorgenfreyRect`, `lineUpper`,
  `lineLower`, `proposition_4_1_rectangle_partition`,
  `proposition_4_1_strict_lt_one_counterexample`,
  `theorem_4_3_delta2_homeomorph_sorgenfrey_sq`, `corollary_4_4_F2_sorgenfrey_homeomorph`,
  `corollary_4_4_F2_sorgenfrey_homogeneous`.

## Formalization Notes

- See `README.md#formalization-notes` §1 for the strict `d < 1` endpoint condition in
  `Section 4` (`main.tex` lines 328, 338–340, witnessed by
  `proposition_4_1_strict_lt_one_counterexample`). Minor proof-notation typos (`main.tex`
  lines 377, 390) are noted in `Papers/arxiv_2208_00509/README.md`.
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-! ### Sorgenfrey Rectangles and Bounding Lines (`Section 4`, lines 328–350) -/

section Rectangles

/-- A Sorgenfrey rectangle $[a, b) \times [c, d) \subseteq [0, 1)_{\mathbb{S}}^2$ with
$0 \le a < b \le 1$ and $0 \le c < d \le 1$. -/
@[ext]
structure SorgenfreyRect where
  /-- Left horizontal endpoint $a$. -/
  a : ℝ
  /-- Right horizontal endpoint $b$. -/
  b : ℝ
  /-- Lower vertical endpoint $c$. -/
  c : ℝ
  /-- Upper vertical endpoint $d$. -/
  d : ℝ
  /-- Nonnegativity $0 \le a$. -/
  ha0 : 0 ≤ a
  /-- Strict horizontal width $a < b$. -/
  hab : a < b
  /-- Upper horizontal bound $b \le 1$. -/
  hb1 : b ≤ 1
  /-- Nonnegativity $0 \le c$. -/
  hc0 : 0 ≤ c
  /-- Strict vertical height $c < d$. -/
  hcd : c < d
  /-- Upper vertical bound $d \le 1$. -/
  hd1 : d ≤ 1

/-- The clopen subset $[a, b) \times [c, d) \subseteq [0, 1)_{\mathbb{S}}^2$ determined by a
Sorgenfrey rectangle. -/
@[expose] def SorgenfreyRect.toSet (R : SorgenfreyRect) :
    Set (SorgenfreyUnitInterval × SorgenfreyUnitInterval) :=
  {p | p.1.toReal ∈ Set.Ico R.a R.b ∧ p.2.toReal ∈ Set.Ico R.c R.d}

private lemma isClopen_Ico_unit (a b : ℝ) :
    IsClopen {x : SorgenfreyUnitInterval | x.toReal ∈ Set.Ico a b} := by
  have hpre : SorgenfreyUnitInterval.toSorgenfreyLine ⁻¹'
      Set.Ico (SorgenfreyLine.ofReal a) (SorgenfreyLine.ofReal b) =
      {x : SorgenfreyUnitInterval | x.toReal ∈ Set.Ico a b} := rfl
  rw [← hpre]
  exact (SorgenfreyLine.isClopen_Ico _ _).preimage
    SorgenfreyUnitInterval.isEmbedding_toSorgenfreyLine.continuous

/-- Every Sorgenfrey rectangle defines a clopen subset of $[0, 1)_{\mathbb{S}}^2$. -/
theorem SorgenfreyRect.isClopen_toSet (R : SorgenfreyRect) : IsClopen R.toSet :=
  (isClopen_Ico_unit R.a R.b).prod (isClopen_Ico_unit R.c R.d)

/-- The Euclidean closure $[a, b] \times [c, d] \subseteq \mathbb{R}^2$ of a Sorgenfrey
rectangle. -/
@[expose] def SorgenfreyRect.euclidClosure (R : SorgenfreyRect) : Set (ℝ × ℝ) :=
  Set.Icc R.a R.b ×ˢ Set.Icc R.c R.d

/-- The lower vertical half $T^L = [a, b) \times [c, \frac{c + d}{2})$ of $T = [a, b) \times
[c, d)$. -/
@[expose] noncomputable def SorgenfreyRect.lowerHalf (R : SorgenfreyRect) : SorgenfreyRect where
  a := R.a; b := R.b; c := R.c; d := (R.c + R.d) / 2
  ha0 := R.ha0; hab := R.hab; hb1 := R.hb1; hc0 := R.hc0
  hcd := by linarith [R.hcd]
  hd1 := by linarith [R.hcd, R.hd1]

/-- The upper vertical half $T^U = [a, b) \times [\frac{c + d}{2}, d)$ of $T = [a, b) \times
[c, d)$. -/
@[expose] noncomputable def SorgenfreyRect.upperHalf (R : SorgenfreyRect) : SorgenfreyRect where
  a := R.a; b := R.b; c := (R.c + R.d) / 2; d := R.d
  ha0 := R.ha0; hab := R.hab; hb1 := R.hb1
  hc0 := by linarith [R.hc0, R.hcd]
  hcd := by linarith [R.hcd]
  hd1 := R.hd1

/-- The diagonal reflection $T^S = [c, d) \times [a, b)$ of $T = [a, b) \times [c, d)$. -/
@[expose] def SorgenfreyRect.reflect (R : SorgenfreyRect) : SorgenfreyRect where
  a := R.c; b := R.d; c := R.a; d := R.b
  ha0 := R.hc0; hab := R.hcd; hb1 := R.hd1; hc0 := R.ha0; hcd := R.hab; hd1 := R.hb1

private lemma SorgenfreyRect.lowerHalf_union_upperHalf (R : SorgenfreyRect) :
    R.lowerHalf.toSet ∪ R.upperHalf.toSet = R.toSet := by
  ext ⟨x, y⟩
  simp only [SorgenfreyRect.toSet, SorgenfreyRect.lowerHalf, SorgenfreyRect.upperHalf,
    Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
  refine ⟨?_, ?_⟩
  · rintro (⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩)
    · exact ⟨hx, hy1, by linarith [R.hcd]⟩
    · exact ⟨hx, by linarith [R.hcd], hy2⟩
  · rintro ⟨hx, hy1, hy2⟩
    by_cases hmid : y.toReal < (R.c + R.d) / 2
    · exact Or.inl ⟨hx, hy1, hmid⟩
    · exact Or.inr ⟨hx, not_lt.mp hmid, hy2⟩

private lemma SorgenfreyRect.disjoint_lowerHalf_upperHalf (R : SorgenfreyRect) :
    Disjoint R.lowerHalf.toSet R.upperHalf.toSet := by
  rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h2
  simp only [SorgenfreyRect.toSet, SorgenfreyRect.lowerHalf, SorgenfreyRect.upperHalf,
    Set.mem_ofPred_eq, Set.mem_Ico] at h1 h2
  linarith [h1.2.2, h2.2.1]

/-- For $k \in \mathbb{N}$ (representing $1$-indexed $k + 1 \ge 1$), the straight line $L_{k+1}$
joining $(0, \frac{1}{k+1})$ and $(1, 1)$. -/
@[expose] noncomputable def lineUpper (k : ℕ) (x : ℝ) : ℝ :=
  1 / ((k + 1 : ℕ) : ℝ) + (1 - 1 / ((k + 1 : ℕ) : ℝ)) * x

/-- For $k \in \mathbb{N}$ (representing $1$-indexed $k + 2 \ge 2$), the non-vertical reflected
line $\tilde{L}_{k+2}$ joining $(\frac{1}{k+2}, 0)$ and $(1, 1)$ (guaranteed positive denominator
$1 - \frac{1}{k+2} = \frac{k+1}{k+2} > 0$). -/
@[expose] noncomputable def lineLower (k : ℕ) (x : ℝ) : ℝ :=
  (x - 1 / ((k + 2 : ℕ) : ℝ)) / (1 - 1 / ((k + 2 : ℕ) : ℝ))

private lemma lineUpper_sub_self (k : ℕ) (x : ℝ) :
    lineUpper k x - x = (1 - x) / ((k + 1 : ℕ) : ℝ) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [lineUpper]; field_simp [hk]; ring

private lemma lineUpper_monotone (k : ℕ) : Monotone (lineUpper k) := by
  intro x y hxy; simp only [lineUpper]
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hdiv : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h1
  nlinarith

end Rectangles

/-! ### Dyadic Whitney Rectangle Partition (`Proposition 4.1`) -/

section WhitneyPartition

@[ext]
private structure WhitneyIdx where
  s : ℕ
  I : ℕ
  J : ℕ
  hJ : J < 2 ^ (4 * s + 10)
  hIJ : I / 2 ^ (3 * s + 8) + 2 ≤ J / 2 ^ (3 * s + 8)
  hwhit : s = 0 ∨ (J / 2 ^ (3 * s + 8)) / 2 ≤ (I / 2 ^ (3 * s + 8)) / 2 + 1

private noncomputable def dyadicPow (K : ℕ) : ℝ := (1 / 2 : ℝ) ^ K

private lemma dyadicPow_pos (K : ℕ) : 0 < dyadicPow K := by simp only [dyadicPow]; positivity

private lemma two_pow_nat_pos (K : ℕ) : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
  exact_mod_cast Nat.two_pow_pos K

private lemma two_pow_mul_dyadicPow (K : ℕ) : ((2 ^ K : ℕ) : ℝ) * dyadicPow K = 1 := by
  simp only [dyadicPow, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num

private lemma dyadicPow_succ (K : ℕ) : dyadicPow K = 2 * dyadicPow (K + 1) := by
  simp only [dyadicPow, pow_succ]; ring

private lemma dyadicPow_s_eq (s : ℕ) :
    dyadicPow (s + 2) = ((2 ^ (3 * s + 8) : ℕ) : ℝ) * dyadicPow (4 * s + 10) := by
  rw [dyadicPow, dyadicPow, Nat.cast_pow, Nat.cast_ofNat,
    show 4 * s + 10 = (3 * s + 8) + (s + 2) by omega,
    pow_add (1 / 2 : ℝ) (3 * s + 8) (s + 2), ← mul_assoc, ← mul_pow]
  norm_num

private noncomputable def dyadicDigit (K : ℕ) (z : ℝ) : ℕ := Nat.floor (z * ((2 ^ K : ℕ) : ℝ))

private lemma dyadicDigit_mem {K : ℕ} {z : ℝ} (hz0 : 0 ≤ z) :
    z ∈ Set.Ico ((dyadicDigit K z : ℝ) * dyadicPow K)
      (((dyadicDigit K z + 1 : ℕ) : ℝ) * dyadicPow K) := by
  have hp := two_pow_nat_pos K; have hw := dyadicPow_pos K
  have hm0 : 0 ≤ z * ((2 ^ K : ℕ) : ℝ) := mul_nonneg hz0 hp.le
  refine ⟨?_, ?_⟩
  · calc (dyadicDigit K z : ℝ) * dyadicPow K
        ≤ (z * ((2 ^ K : ℕ) : ℝ)) * dyadicPow K :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hm0) hw.le
      _ = z := by rw [mul_assoc, two_pow_mul_dyadicPow, mul_one]
  · have hlt : z * ((2 ^ K : ℕ) : ℝ) < ((dyadicDigit K z + 1 : ℕ) : ℝ) := by
      rw [dyadicDigit]; push_cast; exact Nat.lt_floor_add_one (z * (2 : ℝ) ^ K)
    calc z = (z * ((2 ^ K : ℕ) : ℝ)) * dyadicPow K := by
          rw [mul_assoc, two_pow_mul_dyadicPow, mul_one]
      _ < ((dyadicDigit K z + 1 : ℕ) : ℝ) * dyadicPow K := mul_lt_mul_of_pos_right hlt hw

private lemma dyadicDigit_eq_of_mem {K d : ℕ} {z : ℝ}
    (hz : z ∈ Set.Ico ((d : ℝ) * dyadicPow K) (((d + 1 : ℕ) : ℝ) * dyadicPow K)) :
    dyadicDigit K z = d := by
  have hp := two_pow_nat_pos K; have hw := dyadicPow_pos K
  have hm0 : 0 ≤ z * ((2 ^ K : ℕ) : ℝ) :=
    mul_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg d) hw.le) hz.1) hp.le
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, dyadicDigit, Nat.floor_lt hm0]
    calc z * ((2 ^ K : ℕ) : ℝ)
        < (((d + 1 : ℕ) : ℝ) * dyadicPow K) * ((2 ^ K : ℕ) : ℝ) := mul_lt_mul_of_pos_right hz.2 hp
      _ = ((d + 1 : ℕ) : ℝ) := by
          rw [mul_assoc, mul_comm (dyadicPow K), two_pow_mul_dyadicPow, mul_one]
  · rw [dyadicDigit, Nat.le_floor_iff hm0]
    calc (d : ℝ) = ((d : ℝ) * dyadicPow K) * ((2 ^ K : ℕ) : ℝ) := by
          rw [mul_assoc, mul_comm (dyadicPow K), two_pow_mul_dyadicPow, mul_one]
      _ ≤ z * ((2 ^ K : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hz.1 hp.le

private lemma dyadicDigit_lt {K : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    dyadicDigit K z < 2 ^ K := by
  have hp := two_pow_nat_pos K
  rw [dyadicDigit, Nat.floor_lt (mul_nonneg hz0 hp.le)]; nlinarith

private lemma dyadicDigit_succ_div_two {K : ℕ} {z : ℝ} (hz0 : 0 ≤ z) :
    dyadicDigit (K + 1) z / 2 = dyadicDigit K z := by
  have hb := dyadicDigit_mem (K := K + 1) hz0
  apply (dyadicDigit_eq_of_mem ?_).symm
  have hdiv : ((dyadicDigit (K + 1) z / 2 : ℕ) : ℝ) ≤ (dyadicDigit (K + 1) z : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self _ 2
  have hdiv2 : ((dyadicDigit (K + 1) z + 1 : ℕ) : ℝ) ≤
      2 * ((dyadicDigit (K + 1) z / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show dyadicDigit (K + 1) z + 1 ≤ 2 * (dyadicDigit (K + 1) z / 2 + 1) by omega)
  refine ⟨?_, ?_⟩
  · calc ((dyadicDigit (K + 1) z / 2 : ℕ) : ℝ) * dyadicPow K
        ≤ ((dyadicDigit (K + 1) z : ℝ) / 2) * (2 * dyadicPow (K + 1)) := by
          rw [dyadicPow_succ]
          exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg zero_le_two (dyadicPow_pos _).le)
      _ ≤ z := by linarith [hb.1]
  · calc z < ((dyadicDigit (K + 1) z + 1 : ℕ) : ℝ) * dyadicPow (K + 1) := hb.2
      _ ≤ (2 * ((dyadicDigit (K + 1) z / 2 + 1 : ℕ) : ℝ)) * dyadicPow (K + 1) :=
          mul_le_mul_of_nonneg_right hdiv2 (dyadicPow_pos _).le
      _ = ((dyadicDigit (K + 1) z / 2 + 1 : ℕ) : ℝ) * dyadicPow K := by
          rw [dyadicPow_succ K]; ring

private lemma dyadicDigit_fine_div (s : ℕ) {z : ℝ} (hz0 : 0 ≤ z) :
    dyadicDigit (4 * s + 10) z / 2 ^ (3 * s + 8) = dyadicDigit (s + 2) z := by
  rw [show 4 * s + 10 = (s + 2) + (3 * s + 8) by omega]
  induction (3 * s + 8) with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul,
      show s + 2 + (m + 1) = (s + 2 + m) + 1 by omega, dyadicDigit_succ_div_two hz0, ih]

private lemma four_mul_two_pow_le (s : ℕ) : 4 * 2 ^ (3 * s + 8) ≤ 2 ^ (4 * s + 10) := by
  have h4 : 4 ≤ 2 ^ (s + 2) := (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 2 ≤ 2 ^ (s + 2))
  rw [show 4 * s + 10 = (s + 2) + (3 * s + 8) by omega, pow_add (2 : ℕ) (s + 2) (3 * s + 8)]
  exact Nat.mul_le_mul_right _ h4

private instance : Encodable WhitneyIdx :=
  Encodable.ofEquiv
    {t : ℕ × ℕ × ℕ // t.2.2 < 2 ^ (4 * t.1 + 10) ∧
      t.2.1 / 2 ^ (3 * t.1 + 8) + 2 ≤ t.2.2 / 2 ^ (3 * t.1 + 8) ∧
      (t.1 = 0 ∨ (t.2.2 / 2 ^ (3 * t.1 + 8)) / 2 ≤ (t.2.1 / 2 ^ (3 * t.1 + 8)) / 2 + 1)}
    ⟨fun w ↦ ⟨(w.s, w.I, w.J), w.hJ, w.hIJ, w.hwhit⟩,
     fun t ↦ ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2.1, t.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : Infinite WhitneyIdx := by
  refine Infinite.of_injective (fun s : ℕ ↦ ⟨s, 0, 2 * 2 ^ (3 * s + 8), ?_, ?_, ?_⟩)
    (fun _ _ h ↦ congrArg WhitneyIdx.s h)
  · have := four_mul_two_pow_le s; have := Nat.two_pow_pos (3 * s + 8); omega
  · simp [Nat.mul_div_left _ (Nat.two_pow_pos (3 * s + 8))]
  · by_cases hs : s = 0
    · exact Or.inl hs
    · right; simp [Nat.mul_div_left _ (Nat.two_pow_pos (3 * s + 8))]

private noncomputable def whitneyEquivNat : ℕ ≃ WhitneyIdx :=
  (Denumerable.ofEncodableOfInfinite WhitneyIdx).eqv.symm

private lemma lt_div_add_one_mul (a b : ℕ) (hb : 0 < b) : a < (a / b + 1) * b := by
  rw [mul_comm]; exact Nat.lt_mul_div_succ a hb

private noncomputable def whitneyRect (w : WhitneyIdx) : SorgenfreyRect where
  a := (w.I : ℝ) * dyadicPow (4 * w.s + 10)
  b := ((w.I + 1 : ℕ) : ℝ) * dyadicPow (4 * w.s + 10)
  c := (w.J : ℝ) * dyadicPow (4 * w.s + 10)
  d := ((w.J + 1 : ℕ) : ℝ) * dyadicPow (4 * w.s + 10)
  ha0 := mul_nonneg (Nat.cast_nonneg _) (dyadicPow_pos _).le
  hab := by push_cast; linarith [dyadicPow_pos (4 * w.s + 10)]
  hb1 := by
    have hIJ : w.I + 1 ≤ 2 ^ (4 * w.s + 10) := by
      have := w.hIJ; have := w.hJ
      have := lt_div_add_one_mul w.I (2 ^ (3 * w.s + 8)) (Nat.two_pow_pos _)
      have : (w.J / 2 ^ (3 * w.s + 8)) * 2 ^ (3 * w.s + 8) ≤ w.J := Nat.div_mul_le_self _ _
      have : 0 < 2 ^ (3 * w.s + 8) := Nat.two_pow_pos _; nlinarith
    calc ((w.I + 1 : ℕ) : ℝ) * dyadicPow (4 * w.s + 10)
        ≤ ((2 ^ (4 * w.s + 10) : ℕ) : ℝ) * dyadicPow (4 * w.s + 10) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hIJ) (dyadicPow_pos _).le
      _ = 1 := two_pow_mul_dyadicPow _
  hc0 := mul_nonneg (Nat.cast_nonneg _) (dyadicPow_pos _).le
  hcd := by push_cast; linarith [dyadicPow_pos (4 * w.s + 10)]
  hd1 := by
    calc ((w.J + 1 : ℕ) : ℝ) * dyadicPow (4 * w.s + 10)
        ≤ ((2 ^ (4 * w.s + 10) : ℕ) : ℝ) * dyadicPow (4 * w.s + 10) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast w.hJ) (dyadicPow_pos _).le
      _ = 1 := two_pow_mul_dyadicPow _

private lemma whitneyRect_b_lt_c (w : WhitneyIdx) :
    (whitneyRect w).b + dyadicPow (w.s + 2) ≤ (whitneyRect w).c := by
  dsimp only [whitneyRect]; rw [dyadicPow_s_eq w.s]
  have hnat : (w.I + 1) + 2 ^ (3 * w.s + 8) ≤ w.J := by
    have := w.hIJ; have := lt_div_add_one_mul w.I (2 ^ (3 * w.s + 8)) (Nat.two_pow_pos _)
    have : (w.J / 2 ^ (3 * w.s + 8)) * 2 ^ (3 * w.s + 8) ≤ w.J := Nat.div_mul_le_self _ _
    have : 0 < 2 ^ (3 * w.s + 8) := Nat.two_pow_pos _; nlinarith
  have hreal : ((w.I + 1 : ℕ) : ℝ) + ((2 ^ (3 * w.s + 8) : ℕ) : ℝ) ≤ (w.J : ℝ) := by
    exact_mod_cast hnat
  nlinarith [dyadicPow_pos (4 * w.s + 10)]

private lemma mem_whitneyRect_iff {w : WhitneyIdx}
    {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval} :
    p ∈ (whitneyRect w).toSet ↔
      w.I = dyadicDigit (4 * w.s + 10) p.1.toReal ∧
      w.J = dyadicDigit (4 * w.s + 10) p.2.toReal := by
  change p.1.toReal ∈ Set.Ico (whitneyRect w).a (whitneyRect w).b ∧
    p.2.toReal ∈ Set.Ico (whitneyRect w).c (whitneyRect w).d ↔ _
  dsimp only [whitneyRect]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨(dyadicDigit_eq_of_mem hx).symm, (dyadicDigit_eq_of_mem hy).symm⟩,
    fun ⟨hI, hJ⟩ ↦ ⟨hI ▸ dyadicDigit_mem p.1.toReal_nonneg, hJ ▸ dyadicDigit_mem p.2.toReal_nonneg⟩⟩

private lemma exists_whitneyScale {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) :
    ∃ s : ℕ, dyadicDigit (s + 2) x + 2 ≤ dyadicDigit (s + 2) y := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hxy) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, ?_⟩
  have hbx := dyadicDigit_mem (K := k + 2) hx0
  have hby := dyadicDigit_mem (K := k + 2) (hx0.trans hxy.le)
  have hpow : (1 / 2 : ℝ) ^ k = 4 * dyadicPow (k + 2) := by
    simp only [dyadicPow, show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
  have hlt : (2 : ℝ) < ((dyadicDigit (k + 2) y + 1 : ℕ) : ℝ) - (dyadicDigit (k + 2) x : ℝ) := by
    nlinarith [dyadicPow_pos (k + 2), hbx.1, hby.2]
  push_cast at hlt
  have hnat : 2 + dyadicDigit (k + 2) x < dyadicDigit (k + 2) y + 1 := by
    exact_mod_cast (by linarith : (2 : ℝ) + dyadicDigit (k + 2) x < dyadicDigit (k + 2) y + 1)
  omega

private lemma whitney_unique_mem
    {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval} (hp : p.1 < p.2) :
    ∃! w : WhitneyIdx, p ∈ (whitneyRect w).toSet := by
  classical
  have hex := exists_whitneyScale p.1.toReal_nonneg hp
  let s₀ := Nat.find hex
  have hs₀ : dyadicDigit (s₀ + 2) p.1.toReal + 2 ≤ dyadicDigit (s₀ + 2) p.2.toReal :=
    Nat.find_spec hex
  let w₀ : WhitneyIdx :=
    { s := s₀, I := dyadicDigit (4 * s₀ + 10) p.1.toReal, J := dyadicDigit (4 * s₀ + 10) p.2.toReal
      hJ := dyadicDigit_lt p.2.toReal_nonneg p.2.toReal_lt_one
      hIJ := by
        rw [dyadicDigit_fine_div s₀ p.1.toReal_nonneg, dyadicDigit_fine_div s₀ p.2.toReal_nonneg]
        exact hs₀
      hwhit := by
        cases hs : s₀ with
        | zero => exact Or.inl rfl
        | succ m =>
          right
          rw [dyadicDigit_fine_div (m + 1) p.1.toReal_nonneg,
            dyadicDigit_fine_div (m + 1) p.2.toReal_nonneg,
            show m + 1 + 2 = (m + 2) + 1 by omega,
            dyadicDigit_succ_div_two p.2.toReal_nonneg, dyadicDigit_succ_div_two p.1.toReal_nonneg]
          have hmin : ¬ (dyadicDigit (m + 2) p.1.toReal + 2 ≤ dyadicDigit (m + 2) p.2.toReal) :=
            Nat.find_min hex (show m < s₀ by omega)
          omega }
  refine ⟨w₀, mem_whitneyRect_iff.mpr ⟨rfl, rfl⟩, fun w hw ↦ ?_⟩
  obtain ⟨hI, hJ⟩ := mem_whitneyRect_iff.mp hw
  have hs_eq : w.s = s₀ := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hmono : ∀ d : ℕ,
          dyadicDigit (s₀ + d + 2) p.1.toReal + 2 ≤ dyadicDigit (s₀ + d + 2) p.2.toReal := by
        intro d; induction d with
        | zero => simpa using hs₀
        | succ d ih =>
          have h1 := dyadicDigit_succ_div_two (K := s₀ + d + 2) p.1.toReal_nonneg
          have h2 := dyadicDigit_succ_div_two (K := s₀ + d + 2) p.2.toReal_nonneg
          rw [show s₀ + (d + 1) + 2 = (s₀ + d + 2) + 1 by omega]; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
      have hprev := hmono d
      have h1 := dyadicDigit_succ_div_two (K := s₀ + d + 2) p.1.toReal_nonneg
      have h2 := dyadicDigit_succ_div_two (K := s₀ + d + 2) p.2.toReal_nonneg
      have hsucc : (s₀ + d + 2) + 1 = w.s + 2 := by omega
      rw [hsucc, ← dyadicDigit_fine_div w.s p.1.toReal_nonneg, ← hI] at h1
      rw [hsucc, ← dyadicDigit_fine_div w.s p.2.toReal_nonneg, ← hJ] at h2
      rcases w.hwhit with h0 | h1' <;> omega
    · apply Nat.find_min' hex
      have hIJ := w.hIJ
      rw [hI, hJ, dyadicDigit_fine_div w.s p.1.toReal_nonneg,
        dyadicDigit_fine_div w.s p.2.toReal_nonneg] at hIJ
      exact hIJ
  refine WhitneyIdx.ext hs_eq (hI.trans (by rw [hs_eq])) (hJ.trans (by rw [hs_eq]))

private lemma whitneyRect_between_lines (w : WhitneyIdx) :
    ∃ k : ℕ, ∀ p ∈ (whitneyRect w).euclidClosure,
      lineUpper (k + 2) p.1 ≤ p.2 ∧ p.2 ≤ lineUpper k p.1 := by
  let R := whitneyRect w
  let δ := dyadicPow (4 * w.s + 10); let Δ := dyadicPow (w.s + 2)
  have hδ : 0 < δ := dyadicPow_pos _; have hΔ : 0 < Δ := dyadicPow_pos _
  have hba : R.b - R.a = δ := by dsimp only [R, whitneyRect, δ]; push_cast; ring
  have hda : R.d - R.a = (R.c - R.b) + 2 * δ := by dsimp only [R, whitneyRect, δ]; push_cast; ring
  have hcb : Δ ≤ R.c - R.b := by linarith [whitneyRect_b_lt_c w]
  have h4δ : 4 * δ ≤ Δ ^ 2 := by
    have hpow : δ = Δ ^ 4 * (1 / 4 : ℝ) := by
      dsimp only [δ, Δ]
      rw [dyadicPow, dyadicPow, show 4 * w.s + 10 = (w.s + 2) * 4 + 2 by omega, pow_add, pow_mul]
      norm_num
    have hΔ1 : Δ ≤ 1 / 4 := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 2 ≤ w.s + 2 by omega)).trans_eq (by norm_num)
    have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
    have hΔ4 : Δ ^ 4 ≤ Δ ^ 2 := by
      calc Δ ^ 4 = Δ ^ 2 * Δ ^ 2 := by ring
        _ ≤ Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hΔ2 (sq_nonneg Δ)
        _ = Δ ^ 2 := mul_one _
    linarith
  have h1b : 2 * Δ ≤ 1 - R.b := by
    dsimp only [R, whitneyRect, Δ]; rw [dyadicPow_s_eq w.s]
    have hnat : (w.I + 1) + 2 * 2 ^ (3 * w.s + 8) ≤ 2 ^ (4 * w.s + 10) := by
      let B := 2 ^ (3 * w.s + 8)
      have hB : 0 < B := Nat.two_pow_pos _
      have hJdiv : w.J / B < 2 ^ (w.s + 2) := by
        rw [Nat.div_lt_iff_lt_mul hB, ← pow_add,
          show (w.s + 2) + (3 * w.s + 8) = 4 * w.s + 10 by omega]
        exact w.hJ
      have h1 : (w.I / B + 2) * B ≤ (w.J / B) * B := Nat.mul_le_mul_right B w.hIJ
      have h2 : (w.J / B + 1) * B ≤ 2 ^ (w.s + 2) * B :=
        Nat.mul_le_mul_right B (Nat.succ_le_of_lt hJdiv)
      have h3 : w.I < (w.I / B + 1) * B := lt_div_add_one_mul w.I B hB
      have hpow : 2 ^ (w.s + 2) * B = 2 ^ (4 * w.s + 10) := by
        dsimp only [B]; rw [← pow_add]; congr 1; omega
      rw [Nat.add_mul] at h1 h2 h3
      change (w.I + 1) + 2 * B ≤ 2 ^ (4 * w.s + 10)
      omega
    have hreal : ((w.I + 1 : ℕ) : ℝ) + 2 * ((2 ^ (3 * w.s + 8) : ℕ) : ℝ) ≤
        ((2 ^ (4 * w.s + 10) : ℕ) : ℝ) := by exact_mod_cast hnat
    have := two_pow_mul_dyadicPow (4 * w.s + 10); nlinarith
  have hda_pos : 0 < R.d - R.a := by linarith
  have hratio_nonneg : 0 ≤ (1 - R.b) / (R.d - R.a) := div_nonneg (by linarith) hda_pos.le
  let q : ℕ := Nat.floor ((1 - R.b) / (R.d - R.a))
  have hq_le : (q : ℝ) * (R.d - R.a) ≤ 1 - R.b :=
    (le_div_iff₀ hda_pos).mp (Nat.floor_le hratio_nonneg)
  have hq_gt : 1 - R.b < ((q : ℝ) + 1) * (R.d - R.a) :=
    (div_lt_iff₀ hda_pos).mp (Nat.lt_floor_add_one ((1 - R.b) / (R.d - R.a)))
  refine ⟨q - 1, fun p hp ↦ ?_⟩
  have hsub_lo := lineUpper_sub_self (q - 1 + 2) p.1
  have hsub_hi := lineUpper_sub_self (q - 1) p.1
  have hlow_ineq : 1 - p.1 ≤ ((q - 1 + 2 + 1 : ℕ) : ℝ) * (p.2 - p.1) := by
    have h1a : 1 - R.a = (1 - R.b) + δ := by linarith
    have hΔ1 : Δ ≤ 1 / 4 := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 2 ≤ w.s + 2 by omega)).trans_eq (by norm_num)
    have h16δ : 16 * δ ≤ R.c - R.b := by
      have hsq : Δ ^ 2 ≤ (1 / 4) * Δ := by nlinarith
      linarith
    by_cases hq0 : q = 0
    · simp only [hq0, Nat.zero_sub, Nat.cast_zero, zero_add, one_mul] at hq_gt ⊢
      norm_num; linarith [hp.1.1, hp.1.2, hp.2.1]
    · rw [show q - 1 + 2 + 1 = q + 2 by omega]; push_cast
      have hq_cb : (q : ℝ) * (R.c - R.b) ≤ 1 := by
        have h1 : (q : ℝ) * (R.c - R.b) ≤ (q : ℝ) * (R.d - R.a) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q)
        linarith [R.ha0]
      have h4δ_cb : 4 * δ ≤ (R.c - R.b) ^ 2 := by nlinarith
      have hqδ : 2 * ((q : ℝ) * δ) ≤ (R.c - R.b) / 2 := by
        have h1 : 4 * ((q : ℝ) * δ) * (R.c - R.b) = (q : ℝ) * (R.c - R.b) * (4 * δ) := by ring
        have h2 : (q : ℝ) * (R.c - R.b) * (4 * δ) ≤ 1 * (R.c - R.b) ^ 2 :=
          mul_le_mul hq_cb h4δ_cb (by positivity) zero_le_one
        nlinarith
      have hmain : 1 - R.a ≤ ((q : ℝ) + 2) * (R.c - R.b) := by
        have hid : ((q : ℝ) + 2) * (R.c - R.b) =
            ((q : ℝ) + 1) * (R.d - R.a) - (R.d - R.a) + 2 * (R.c - R.b) - 2 * ((q : ℝ) * δ) := by
          rw [hda]; ring
        linarith
      nlinarith [hp.1.1, hp.1.2, hp.2.1]
  refine ⟨?_, ?_⟩
  · have hpos_d : (0 : ℝ) < ((q - 1 + 2 + 1 : ℕ) : ℝ) := by positivity
    have hdiv := (div_le_iff₀ hpos_d).mpr
      (by linarith [mul_comm ((q - 1 + 2 + 1 : ℕ) : ℝ) (p.2 - p.1)] :
        1 - p.1 ≤ (p.2 - p.1) * ((q - 1 + 2 + 1 : ℕ) : ℝ))
    linarith
  · by_cases hq0 : q = 0
    · rw [hq0]; simp only [lineUpper]; norm_num; exact hp.2.2.trans R.hd1
    · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
      have hq_eq : ((q - 1 + 1 : ℕ) : ℝ) = (q : ℝ) := by
        exact_mod_cast (show q - 1 + 1 = q by omega)
      rw [hq_eq] at hsub_hi
      have hhi : (q : ℝ) * (p.2 - p.1) ≤ 1 - p.1 := by
        nlinarith [hp.1.1, hp.1.2, hp.2.2]
      have hdiv := (le_div_iff₀ hq_pos).mpr (by linarith : (p.2 - p.1) * (q : ℝ) ≤ 1 - p.1)
      linarith

private noncomputable def whitneySeq (n : ℕ) : SorgenfreyRect := whitneyRect (whitneyEquivNat n)

private lemma whitneySeq_b_lt_c (n : ℕ) :
    (whitneySeq n).b + dyadicPow ((whitneyEquivNat n).s + 2) ≤ (whitneySeq n).c :=
  whitneyRect_b_lt_c (whitneyEquivNat n)

private lemma whitneySeq_slice_scale_bound {x : SorgenfreyUnitInterval} {n₁ n₂ : ℕ}
    (hn₁ : ((whitneySeq n₁).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty)
    (hn₂ : ((whitneySeq n₂).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty)
    (hc : (whitneySeq n₁).c < (whitneySeq n₂).c) :
    (whitneyEquivNat n₂).s ≤ (whitneyEquivNat n₁).s := by
  by_contra hgt; push Not at hgt
  rcases hn₁ with ⟨p₁, hp₁R, hp₁x, _⟩; rcases hn₂ with ⟨p₂, hp₂R, hp₂x, _⟩
  rw [Set.mem_singleton_iff] at hp₁x hp₂x
  obtain ⟨hI₁, _⟩ := mem_whitneyRect_iff.mp hp₁R; obtain ⟨hI₂, _⟩ := mem_whitneyRect_iff.mp hp₂R
  rw [hp₁x] at hI₁; rw [hp₂x] at hI₂
  let w₁ := whitneyEquivNat n₁; let w₂ := whitneyEquivNat n₂
  have hd₂ : (whitneySeq n₂).d ≤
      ((dyadicDigit (w₂.s + 1) x.toReal + 2 : ℕ) : ℝ) * dyadicPow (w₂.s + 1) := by
    have hnat : w₂.J + 1 ≤ (2 * dyadicDigit (w₂.s + 1) x.toReal + 4) * 2 ^ (3 * w₂.s + 8) := by
      have hs_ne : w₂.s ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hgt)
      have hdiv_u : w₂.I / 2 ^ (3 * w₂.s + 8) = dyadicDigit (w₂.s + 2) x.toReal := by
        rw [hI₂, dyadicDigit_fine_div w₂.s x.toReal_nonneg]
      have hdiv_u' : (w₂.I / 2 ^ (3 * w₂.s + 8)) / 2 = dyadicDigit (w₂.s + 1) x.toReal := by
        rw [hdiv_u, show w₂.s + 2 = (w₂.s + 1) + 1 by omega,
          dyadicDigit_succ_div_two x.toReal_nonneg]
      have hv2 : w₂.J / 2 ^ (3 * w₂.s + 8) ≤ 2 * dyadicDigit (w₂.s + 1) x.toReal + 3 := by
        rcases w₂.hwhit with h0 | h1
        · exact absurd h0 hs_ne
        · omega
      have := lt_div_add_one_mul w₂.J (2 ^ (3 * w₂.s + 8)) (Nat.two_pow_pos _)
      have : 0 < 2 ^ (3 * w₂.s + 8) := Nat.two_pow_pos _; nlinarith
    calc ((w₂.J + 1 : ℕ) : ℝ) * dyadicPow (4 * w₂.s + 10)
        ≤ (((2 * dyadicDigit (w₂.s + 1) x.toReal + 4) * 2 ^ (3 * w₂.s + 8) : ℕ) : ℝ) *
            dyadicPow (4 * w₂.s + 10) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (dyadicPow_pos _).le
      _ = ((dyadicDigit (w₂.s + 1) x.toReal + 2 : ℕ) : ℝ) *
            (2 * dyadicPow (w₂.s + 2)) := by
          rw [dyadicPow_s_eq w₂.s]; push_cast; ring
      _ = ((dyadicDigit (w₂.s + 1) x.toReal + 2 : ℕ) : ℝ) * dyadicPow (w₂.s + 1) := by
          rw [← dyadicPow_succ (w₂.s + 1)]
  have hc₁ : ((dyadicDigit (w₁.s + 2) x.toReal + 2 : ℕ) : ℝ) * dyadicPow (w₁.s + 2) ≤
      (whitneySeq n₁).c := by
    have hnat : (dyadicDigit (w₁.s + 2) x.toReal + 2) * 2 ^ (3 * w₁.s + 8) ≤ w₁.J := by
      have h1 := w₁.hIJ; rw [hI₁, dyadicDigit_fine_div w₁.s x.toReal_nonneg] at h1
      have : (w₁.J / 2 ^ (3 * w₁.s + 8)) * 2 ^ (3 * w₁.s + 8) ≤ w₁.J := Nat.div_mul_le_self _ _
      have : 0 < 2 ^ (3 * w₁.s + 8) := Nat.two_pow_pos _; nlinarith
    calc ((dyadicDigit (w₁.s + 2) x.toReal + 2 : ℕ) : ℝ) * dyadicPow (w₁.s + 2)
        = (((dyadicDigit (w₁.s + 2) x.toReal + 2) * 2 ^ (3 * w₁.s + 8) : ℕ) : ℝ) *
            dyadicPow (4 * w₁.s + 10) := by rw [dyadicPow_s_eq w₁.s]; push_cast; ring
      _ ≤ (w₁.J : ℝ) * dyadicPow (4 * w₁.s + 10) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (dyadicPow_pos _).le
  have hstep_le : ∀ d : ℕ, ((dyadicDigit (w₁.s + d + 2) x.toReal + 2 : ℕ) : ℝ) *
      dyadicPow (w₁.s + d + 2) ≤
      ((dyadicDigit (w₁.s + 2) x.toReal + 2 : ℕ) : ℝ) * dyadicPow (w₁.s + 2) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      let K := w₁.s + d + 2
      have hdiv := dyadicDigit_succ_div_two (K := K) x.toReal_nonneg
      have hlt2 := Nat.lt_mul_div_succ (dyadicDigit (K + 1) x.toReal) zero_lt_two
      rw [hdiv] at hlt2
      have hdivR : ((dyadicDigit (K + 1) x.toReal + 2 : ℕ) : ℝ) ≤
          2 * ((dyadicDigit K x.toReal + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show dyadicDigit (K + 1) x.toReal + 2 ≤ 2 * (dyadicDigit K x.toReal + 2)
          by omega)
      have h1 : ((dyadicDigit (K + 1) x.toReal + 2 : ℕ) : ℝ) * dyadicPow (K + 1) ≤
          ((dyadicDigit K x.toReal + 2 : ℕ) : ℝ) * dyadicPow K := by
        rw [dyadicPow_succ K]; nlinarith [dyadicPow_pos (K + 1)]
      exact h1.trans ih
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
  have hs2 : w₂.s + 1 = w₁.s + d + 2 := by dsimp only [w₁, w₂]; omega
  have hd₂' : (whitneySeq n₂).d ≤
      ((dyadicDigit (w₁.s + d + 2) x.toReal + 2 : ℕ) : ℝ) * dyadicPow (w₁.s + d + 2) := by
    simpa [hs2] using hd₂
  linarith [hd₂'.trans (hstep_le d), hc₁, (whitneySeq n₂).hcd]

private lemma whitneySeq_slice_infinite (x : SorgenfreyUnitInterval) :
    {n : ℕ | ((whitneySeq n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty}.Infinite := by
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr x.toReal_lt_one)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hmk : ∀ m : ℕ, ∃ w : WhitneyIdx,
      w.s = s₀ + m ∧ w.I = dyadicDigit (4 * (s₀ + m) + 10) x.toReal := by
    intro m
    let s := s₀ + m; let I := dyadicDigit (4 * s + 10) x.toReal
    let J := (I / 2 ^ (3 * s + 8) + 2) * 2 ^ (3 * s + 8)
    have hJ : J < 2 ^ (4 * s + 10) := by
      have hbx : ((I / 2 ^ (3 * s + 8) : ℕ) : ℝ) * dyadicPow (s + 2) ≤ x.toReal := by
        rw [dyadicDigit_fine_div s x.toReal_nonneg]
        exact (dyadicDigit_mem (K := s + 2) x.toReal_nonneg).1
      have hw_le : (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ s₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 : (1 / 2 : ℝ) ^ s = 4 * dyadicPow (s + 2) := by
        simp only [dyadicPow, show s + 2 = (s + 1) + 1 by omega, pow_succ]; ring
      have hlt : ((I / 2 ^ (3 * s + 8) + 2 : ℕ) : ℝ) * dyadicPow (s + 2) <
          ((2 ^ (s + 2) : ℕ) : ℝ) * dyadicPow (s + 2) := by
        rw [two_pow_mul_dyadicPow]; push_cast; linarith [dyadicPow_pos (s + 2)]
      have hu_lt : I / 2 ^ (3 * s + 8) + 2 < 2 ^ (s + 2) := by
        exact_mod_cast (by nlinarith [dyadicPow_pos (s + 2)] :
          ((I / 2 ^ (3 * s + 8) + 2 : ℕ) : ℝ) < ((2 ^ (s + 2) : ℕ) : ℝ))
      have hpow : 2 ^ (4 * s + 10) = 2 ^ (s + 2) * 2 ^ (3 * s + 8) := by
        rw [show 4 * s + 10 = (s + 2) + (3 * s + 8) by omega, pow_add]
      have : 0 < 2 ^ (3 * s + 8) := Nat.two_pow_pos _; dsimp only [J]; nlinarith
    refine ⟨⟨s, I, J, hJ, by simp [J, Nat.mul_div_left _ (Nat.two_pow_pos (3 * s + 8))], ?_⟩,
      rfl, rfl⟩
    by_cases hs : s = 0
    · exact Or.inl hs
    · right; simp [J, Nat.mul_div_left _ (Nat.two_pow_pos (3 * s + 8))]
  let f : ℕ → ℕ := fun m ↦ whitneyEquivNat.symm (hmk m).choose
  refine Set.infinite_of_injective_forall_mem (f := f) (fun m₁ m₂ hm ↦ ?_) (fun m ↦ ?_)
  · have hinj := whitneyEquivNat.symm.injective hm
    have hs1 := (hmk m₁).choose_spec.1; have hs2 := (hmk m₂).choose_spec.1
    rw [← hinj] at hs2; omega
  · let w := (hmk m).choose; obtain ⟨hs, hI⟩ := (hmk m).choose_spec
    let R := whitneyRect w
    let y : SorgenfreyUnitInterval := SorgenfreyUnitInterval.ofReal R.c R.hc0 (R.hcd.trans_le R.hd1)
    have hy_dig : dyadicDigit (4 * w.s + 10) y.toReal = w.J :=
      dyadicDigit_eq_of_mem (Set.left_mem_Ico.mpr R.hcd)
    have hx_mem : x.toReal ∈ Set.Ico R.a R.b :=
      (mem_whitneyRect_iff (p := (x, y)).mpr ⟨by rw [hs, hI], hy_dig.symm⟩).1
    have hxy : x < y := SorgenfreyUnitInterval.lt_iff.mpr (hx_mem.2.trans
      (lt_of_lt_of_le (by linarith [dyadicPow_pos (w.s + 2)]) (whitneyRect_b_lt_c w)))
    have hseq : whitneySeq (f m) = R := by
      dsimp only [whitneySeq, f, R]; rw [whitneyEquivNat.apply_symm_apply]
    exact ⟨(x, y), by rw [hseq]; exact ⟨hx_mem, Set.left_mem_Ico.mpr R.hcd⟩, rfl, hxy⟩

private lemma whitneySeq_slice_order (x : SorgenfreyUnitInterval) :
    ∃ e : ℕ ≃ {n : ℕ | ((whitneySeq n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty},
      ∀ m : ℕ, ∀ p ∈ (whitneySeq (e m)).toSet, ∀ q ∈ (whitneySeq (e (m + 1))).toSet,
        q.2 < p.2 := by
  classical
  let S := {n : ℕ | ((whitneySeq n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty}
  have hS_inf : S.Infinite := whitneySeq_slice_infinite x
  have hS_disj : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≠ n₂ →
      Disjoint (Set.Ico (whitneySeq n₁).c (whitneySeq n₁).d)
        (Set.Ico (whitneySeq n₂).c (whitneySeq n₂).d) := by
    intro n₁ hn₁ n₂ hn₂ hne; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hn₁ with ⟨p₁, hp₁R, hp₁x, _⟩; rcases hn₂ with ⟨p₂, hp₂R, hp₂x, _⟩
    rw [Set.mem_singleton_iff] at hp₁x hp₂x
    let y' : SorgenfreyUnitInterval := SorgenfreyUnitInterval.ofReal y
      ((whitneySeq n₁).hc0.trans hy₁.1) (hy₁.2.trans_le (whitneySeq n₁).hd1)
    have hlt : x < y' := SorgenfreyUnitInterval.lt_iff.mpr ((hp₁x ▸ hp₁R.1).2.trans
      (lt_of_lt_of_le (by linarith [dyadicPow_pos ((whitneyEquivNat n₁).s + 2)])
        ((whitneySeq_b_lt_c n₁).trans hy₁.1)))
    exact hne (whitneyEquivNat.injective
      ((whitney_unique_mem (p := (x, y')) hlt).unique ⟨hp₁x ▸ hp₁R.1, hy₁⟩ ⟨hp₂x ▸ hp₂R.1, hy₂⟩))
  have hc_inj : ∀ a b : S, (whitneySeq a.1).c = (whitneySeq b.1).c → a = b := by
    intro a b heq; apply Subtype.ext; by_contra hne
    exact Set.disjoint_left.mp (hS_disj a.1 a.2 b.1 b.2 hne)
      (Set.left_mem_Ico.mpr (whitneySeq a.1).hcd)
      ⟨heq ▸ le_rfl, heq ▸ (whitneySeq b.1).hcd⟩
  have hfin_pred : ∀ n ∈ S, {m ∈ S | (whitneySeq n).c < (whitneySeq m).c}.Finite := by
    intro n hn; let s₀ := (whitneyEquivNat n).s
    let Dom := Σ s : Fin (s₀ + 1), Fin (2 ^ (4 * s.1 + 10))
    let g : Dom → ℕ := fun d ↦
      if h : ∃ w : WhitneyIdx, w.s = d.1.1 ∧ w.I = dyadicDigit (4 * d.1.1 + 10) x.toReal ∧
          w.J = d.2.1 then whitneyEquivNat.symm h.choose else 0
    refine (Set.finite_range g).subset fun m ⟨hmS, hmc⟩ ↦ ?_
    have hs_le : (whitneyEquivNat m).s ≤ s₀ := whitneySeq_slice_scale_bound hn hmS hmc
    rcases hmS with ⟨p, hpR, hpx, _⟩; rw [Set.mem_singleton_iff] at hpx
    obtain ⟨hI, _⟩ := mem_whitneyRect_iff.mp hpR; rw [hpx] at hI
    let wm := whitneyEquivNat m
    refine ⟨⟨⟨wm.s, Nat.lt_succ_of_le hs_le⟩, ⟨wm.J, wm.hJ⟩⟩, ?_⟩
    have hex : ∃ w : WhitneyIdx, w.s = wm.s ∧ w.I = dyadicDigit (4 * wm.s + 10) x.toReal ∧
        w.J = wm.J := ⟨wm, rfl, hI, rfl⟩
    dsimp only [g]; rw [dite_eq_left hex]
    have hw_eq : hex.choose = wm := by
      obtain ⟨h1, h2, h3⟩ := hex.choose_spec
      exact WhitneyIdx.ext h1 (h2.trans hI.symm) h3
    rw [hw_eq, whitneyEquivNat.symm_apply_apply]
  let rank : S → ℕ := fun a ↦ (hfin_pred a.1 a.2).toFinset.card
  have hrank_lt : ∀ a b : S, (whitneySeq b.1).c < (whitneySeq a.1).c ↔ rank a < rank b := by
    intro a b
    refine ⟨fun hlt ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ by rw [Set.Finite.mem_toFinset] at hz ⊢; exact ⟨hz.1, hlt.trans hz.2⟩,
       fun heq ↦ by
         have ha_in : a.1 ∈ (hfin_pred b.1 b.2).toFinset :=
           (Set.Finite.mem_toFinset _).mpr ⟨a.2, hlt⟩
         rw [← heq, Set.Finite.mem_toFinset] at ha_in; exact lt_irrefl _ ha_in.2⟩), fun hcard ↦ ?_⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · exact absurd (hc_inj a b heq) (fun h ↦ by subst h; exact lt_irrefl _ hcard)
    · exact Nat.not_lt_of_ge (Finset.card_le_card fun z hz ↦ by
        rw [Set.Finite.mem_toFinset] at hz ⊢; exact ⟨hz.1, hgt.trans hz.2⟩) hcard
  have hrank_inj : Function.Injective rank := by
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (hc_inj a b h)) with h1 | h2
    · exact Nat.ne_of_gt ((hrank_lt b a).mp h1) hab
    · exact Nat.ne_of_lt ((hrank_lt a b).mp h2) hab
  have hrank_surj : Function.Surjective rank := by
    intro k; let instInf : Infinite S := hS_inf.to_subtype
    have hex_ge : ∀ m : ℕ, ∃ b : S, m ≤ rank b := fun m ↦ by
      by_contra hb; push Not at hb
      exact Set.not_infinite.mpr ((Finset.range m).finite_toSet.subset
        (by rintro _ ⟨a, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hb a))))
        (Set.infinite_range_of_injective hrank_inj)
    have hex_r : ∃ r : ℕ, k ≤ r ∧ ∃ b : S, rank b = r := by
      obtain ⟨b, hb⟩ := hex_ge k
      exact ⟨rank b, hb, b, rfl⟩
    let r₀ := Nat.find hex_r
    obtain ⟨hr₀_ge, b, hb_eq⟩ := Nat.find_spec hex_r
    by_cases hr₀_k : r₀ = k
    · exact ⟨b, hb_eq.trans hr₀_k⟩
    · exfalso; have hgt : k < rank b := by omega
      let F := (hfin_pred b.1 b.2).toFinset
      obtain ⟨m₀, hm₀F, hm₀_min⟩ := F.exists_min_image (fun z ↦ (whitneySeq z).c)
        (Finset.card_pos.mp (by dsimp only [F, rank] at hgt ⊢; omega))
      have hm₀_mem : m₀ ∈ S ∧ (whitneySeq b.1).c < (whitneySeq m₀).c :=
        (Set.Finite.mem_toFinset _).mp hm₀F
      let a : S := ⟨m₀, hm₀_mem.1⟩
      have hF_eq : (hfin_pred a.1 a.2).toFinset = F.erase m₀ := by
        ext z; simp only [F, Set.Finite.mem_toFinset, Finset.mem_erase, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hzS, hzc⟩ ↦ ⟨fun hzm ↦ lt_irrefl _ (hzm ▸ hzc), hzS, hm₀_mem.2.trans hzc⟩,
          fun ⟨hzm, hzS, hzb⟩ ↦ ⟨hzS, lt_of_le_of_ne
            (hm₀_min z ((Set.Finite.mem_toFinset _).mpr ⟨hzS, hzb⟩))
            (fun heq ↦ hzm (congrArg Subtype.val (hc_inj ⟨z, hzS⟩ ⟨m₀, hm₀_mem.1⟩ heq.symm)))⟩⟩
      have hrank_a : rank a = rank b - 1 := by
        dsimp only [rank]; rw [hF_eq, Finset.card_erase_of_mem hm₀F]
      have hmin_r₀ : r₀ ≤ rank a := Nat.find_min' hex_r ⟨by omega, a, rfl⟩
      omega
  let e : ℕ ≃ S := (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).symm
  refine ⟨e, fun m p hp q hq ↦ ?_⟩
  have hrank_e : ∀ n : ℕ, rank (e n) = n := fun n ↦
    (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).apply_symm_apply n
  have hlt_rank : rank (e m) < rank (e (m + 1)) := by
    rw [hrank_e m, hrank_e (m + 1)]; omega
  have hc_lt : (whitneySeq (e (m + 1)).1).c < (whitneySeq (e m).1).c :=
    (hrank_lt (e m) (e (m + 1))).mpr hlt_rank
  have hne : (e (m + 1)).1 ≠ (e m).1 := fun h ↦ lt_irrefl _ (h ▸ hc_lt)
  have hd_le : (whitneySeq (e (m + 1)).1).d ≤ (whitneySeq (e m).1).c := by
    by_contra hgt; push Not at hgt
    exact Set.disjoint_left.mp (hS_disj (e (m + 1)).1 (e (m + 1)).2 (e m).1 (e m).2 hne)
      ⟨hc_lt.le, hgt⟩ (Set.left_mem_Ico.mpr (whitneySeq (e m).1).hcd)
  rw [SorgenfreyUnitInterval.lt_iff]; exact hq.2.2.trans_le (hd_le.trans hp.2.1)

/-- **Proposition 4.1** (`main.tex`, Section 4): There exists a countable pairwise
disjoint family $T : \mathbb{N} \to \mathrm{SorgenfreyRect}$ covering $\Delta_2([0, 1)_{\mathbb{S}})
\setminus \Delta$ such that each $T_n$ has Euclidean closure disjoint from the diagonal,
infinitely many $T_n$ meet every vertical fiber $\{x\} \times (x, 1)$ in a sequence ordered
strictly from top to bottom, and each $T_n$ lies between $L_{k+3}$ and $L_{k+1}$ for some $k \in
\mathbb{N}$. -/
theorem proposition_4_1_rectangle_partition :
    ∃ T : ℕ → SorgenfreyRect,
      (∀ m n, m ≠ n → Disjoint (T m).toSet (T n).toSet) ∧
      (⋃ n, (T n).toSet) =
        {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval | p.1 < p.2} ∧
      (∀ n, Disjoint (T n).euclidClosure {p : ℝ × ℝ | p.1 = p.2}) ∧
      (∀ x : SorgenfreyUnitInterval,
        {n : ℕ | ((T n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty}.Infinite ∧
        ∃ e : ℕ ≃ {n : ℕ | ((T n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty},
          ∀ m : ℕ, ∀ p ∈ (T (e m)).toSet, ∀ q ∈ (T (e (m + 1))).toSet, q.2 < p.2) ∧
      (∀ n, ∃ k : ℕ, ∀ p ∈ (T n).euclidClosure,
        lineUpper (k + 2) p.1 ≤ p.2 ∧ p.2 ≤ lineUpper k p.1) := by
  refine ⟨whitneySeq, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n hmn; rw [Set.disjoint_left]; intro p hpm hpn
    have hp : p.1 < p.2 := SorgenfreyUnitInterval.lt_iff.mpr (hpm.1.2.trans
      (lt_of_lt_of_le (by linarith [dyadicPow_pos ((whitneyEquivNat m).s + 2)])
        ((whitneySeq_b_lt_c m).trans hpm.2.1)))
    exact hmn (whitneyEquivNat.injective ((whitney_unique_mem hp).unique hpm hpn))
  · ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hpn⟩ ↦ SorgenfreyUnitInterval.lt_iff.mpr (hpn.1.2.trans
      (lt_of_lt_of_le (by linarith [dyadicPow_pos ((whitneyEquivNat n).s + 2)])
        ((whitneySeq_b_lt_c n).trans hpn.2.1))), fun hp ↦ ?_⟩
    obtain ⟨w, hw, _⟩ := whitney_unique_mem hp
    exact ⟨whitneyEquivNat.symm w, by simpa [whitneySeq] using hw⟩
  · intro n; rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx, hy⟩ (hxy : x = y)
    linarith [whitneySeq_b_lt_c n, dyadicPow_pos ((whitneyEquivNat n).s + 2), hx.2, hy.1]
  · exact fun x ↦ ⟨whitneySeq_slice_infinite x, whitneySeq_slice_order x⟩
  · exact fun n ↦ whitneyRect_between_lines (whitneyEquivNat n)

/-- Counterexample (`README.md#formalization-notes` §1) showing `Proposition 4.1` `(1)` and `(3)`
are incompatible
under the literal restriction $a, b, c, d \in [0, 1)$ (`d < 1`) stated in `main.tex` line 328:
the point $(0, d_0)$ with $d_0 = (T(e\,0)).d < 1$ lies on $\{0\} \times (0, 1)$, hence in some
$T(e\,m_1)$ with $m_1 \ge 1$, contradicting the strict top-to-bottom ordering of $\{T(e\,m)\}$. -/
theorem proposition_4_1_strict_lt_one_counterexample (T : ℕ → SorgenfreyRect)
    (hd : ∀ n, (T n).d < 1)
    (hcov : (⋃ n, (T n).toSet) =
      {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval | p.1 < p.2}) :
    ¬ (∀ x : SorgenfreyUnitInterval,
      ∃ e : ℕ ≃ {n : ℕ | ((T n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty},
        ∀ m : ℕ, ∀ p ∈ (T (e m)).toSet, ∀ q ∈ (T (e (m + 1))).toSet, q.2 < p.2) := by
  intro hord
  let x₀ : SorgenfreyUnitInterval := SorgenfreyUnitInterval.ofReal 0 le_rfl zero_lt_one
  obtain ⟨e, he⟩ := hord x₀
  obtain ⟨p₀, hp₀T, _⟩ := (e 0).2
  have hp₀_lt_d : p₀.2.toReal < (T (e 0)).d := hp₀T.2.2
  let d₀ : ℝ := (T (e 0)).d
  let y₁ : SorgenfreyUnitInterval :=
    SorgenfreyUnitInterval.ofReal d₀ ((T (e 0)).hc0.trans (T (e 0)).hcd.le) (hd (e 0))
  have hy₁_gt : x₀ < y₁ :=
    SorgenfreyUnitInterval.lt_iff.mpr ((T (e 0)).hc0.trans_lt (T (e 0)).hcd)
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hcov ▸ hy₁_gt : (x₀, y₁) ∈ ⋃ n, (T n).toSet)
  let m₁ : ℕ := e.symm ⟨n₁, ⟨(x₀, y₁), hn₁, rfl, hy₁_gt⟩⟩
  have hm₁_mem : (x₀, y₁) ∈ (T (e m₁)).toSet :=
    congrArg Subtype.val (e.apply_symm_apply ⟨n₁, ⟨(x₀, y₁), hn₁, rfl, hy₁_gt⟩⟩) ▸ hn₁
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra hm0; rw [show m₁ = 0 by omega] at hm₁_mem; exact lt_irrefl d₀ hm₁_mem.2.2
  have hbelow : ∀ k : ℕ, 1 ≤ k → ∀ q ∈ (T (e k)).toSet, q.2 < p₀.2 := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      intro q hq; cases k with
      | zero => exact he 0 p₀ hp₀T q hq
      | succ k' =>
        obtain ⟨r, hrT, _⟩ := (e (k' + 1)).2
        exact (he (k' + 1) r hrT q hq).trans (ih (by omega) r hrT)
  have hlt_y₁ : y₁ < p₀.2 := hbelow m₁ hm₁_pos (x₀, y₁) hm₁_mem
  rw [SorgenfreyUnitInterval.lt_iff] at hlt_y₁
  exact lt_irrefl d₀ (hlt_y₁.trans hp₀_lt_d)

end WhitneyPartition

/-! ### Homeomorphism $\Delta_2(\mathbb{S}) \simeq_t \mathbb{S}^2$ and Homogeneity of
$\mathcal{F}_2(\mathbb{S})$ (`Theorem 4.3`, `Corollary 4.4`, `Theorem 1.4`) -/

section HomeomorphismAndHomogeneity

private theorem orderClosedSorgenfreyLine : OrderClosedTopology SorgenfreyLine :=
  ⟨isClosed_le (α := ℝ) (SorgenfreyLine.continuous_toReal.comp continuous_fst)
    (SorgenfreyLine.continuous_toReal.comp continuous_snd)⟩

private def orderedSimplexTwoToProd (X : Type*) [Preorder X] (z : OrderedSimplex X 2) : X × X :=
  (z.toFun 0, z.toFun 1)

private theorem isEmbedding_orderedSimplexTwoToProd (X : Type*) [Preorder X] [TopologicalSpace X] :
    Topology.IsEmbedding (orderedSimplexTwoToProd X) where
  injective z₁ z₂ h := by
    ext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  eq_induced := by
    refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
    rw [OrderedSimplex.instTopologicalSpace, isOpen_induced_iff, isOpen_induced_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨W, hW, rfl⟩
      refine ⟨{p : X × X | ![p.1, p.2] ∈ W}, hW.preimage
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]), ?_⟩
      ext z; have heq : ![z.toFun 0, z.toFun 1] = z.toFun := by ext i; fin_cases i <;> rfl
      simp [orderedSimplexTwoToProd, heq]
    · rintro ⟨V, hV, rfl⟩
      exact ⟨{f : Fin 2 → X | (f 0, f 1) ∈ V},
        hV.preimage ((continuous_apply 0).prodMk (continuous_apply 1)), rfl⟩

private noncomputable def affineUnit (α β : ℝ) (y : SorgenfreyUnitInterval) :
    SorgenfreyUnitInterval :=
  let _instDec := Classical.propDecidable
  if h : 0 ≤ α * y.toReal + β ∧ α * y.toReal + β < 1 then
    SorgenfreyUnitInterval.ofReal (α * y.toReal + β) h.1 h.2
  else y

private lemma affineUnit_toReal {α β : ℝ} {y : SorgenfreyUnitInterval}
    (h0 : 0 ≤ α * y.toReal + β) (h1 : α * y.toReal + β < 1) :
    (affineUnit α β y).toReal = α * y.toReal + β := by
  dsimp only [affineUnit]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨h0, h1⟩)

private lemma continuousOn_affineUnit (α β : ℝ) (hα : 0 < α) :
    ContinuousOn (affineUnit α β)
      {y : SorgenfreyUnitInterval | 0 ≤ α * y.toReal + β ∧ α * y.toReal + β < 1} := by
  rw [continuousOn_iff_continuous_domRestrict,
    SorgenfreyUnitInterval.isEmbedding_toSorgenfreyLine.continuous_iff,
    SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis.continuous_iff]
  rintro _ ⟨u, v, _, rfl⟩; rw [isOpen_induced_iff]
  refine ⟨SorgenfreyUnitInterval.toSorgenfreyLine ⁻¹'
      Set.Ico (SorgenfreyLine.ofReal ((u.toReal - β) / α))
        (SorgenfreyLine.ofReal ((v.toReal - β) / α)),
    (SorgenfreyLine.isOpen_Ico _ _).preimage
      SorgenfreyUnitInterval.isEmbedding_toSorgenfreyLine.continuous, ?_⟩
  ext ⟨y, hyS⟩
  simp only [Set.mem_preimage, Function.comp_apply, Set.domRestrict_apply, Set.mem_Ico]
  change ((u.toReal - β) / α ≤ y.toReal ∧ y.toReal < (v.toReal - β) / α) ↔
    (u.toReal ≤ (affineUnit α β y).toReal ∧ (affineUnit α β y).toReal < v.toReal)
  rw [affineUnit_toReal hyS.1 hyS.2, div_le_iff₀ hα, lt_div_iff₀ hα]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma tendsto_sorgenfreyUnit_iff {α : Type*} {l : Filter α}
    {u : α → SorgenfreyUnitInterval} {x : SorgenfreyUnitInterval} :
    Tendsto u l (𝓝 x) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, x.toReal ≤ (u m).toReal ∧ (u m).toReal < x.toReal + ε := by
  rw [SorgenfreyUnitInterval.isEmbedding_toSorgenfreyLine.tendsto_nhds_iff,
    (SorgenfreyLine.hasBasis_nhds_Ico x.toSorgenfreyLine).tendsto_right_iff]
  refine ⟨fun h ε hε ↦ h _ (by change x.toReal < x.toReal + ε; linarith), fun h b hb ↦ ?_⟩
  filter_upwards [h (b.toReal - x.toReal) (sub_pos.mpr hb)] with m hm
  exact ⟨hm.1, by change (u m).toReal < b.toReal; linarith⟩

private lemma tendsto_sorgenfreyUnit_prod_iff {α : Type*} {l : Filter α}
    {f : α → SorgenfreyUnitInterval × SorgenfreyUnitInterval}
    {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval} :
    Tendsto f l (𝓝 p) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l,
      p.1.toReal ≤ (f a).1.toReal ∧ (f a).1.toReal < p.1.toReal + ε ∧
      p.2.toReal ≤ (f a).2.toReal ∧ (f a).2.toReal < p.2.toReal + ε := by
  rw [nhds_prod_eq, tendsto_prod_iff', tendsto_sorgenfreyUnit_iff, tendsto_sorgenfreyUnit_iff]
  refine ⟨fun ⟨h1, h2⟩ ε hε ↦ ?_, fun h ↦
    ⟨fun ε hε ↦ (h ε hε).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩,
     fun ε hε ↦ (h ε hε).mono fun _ ha ↦ ⟨ha.2.2.1, ha.2.2.2⟩⟩⟩
  filter_upwards [h1 ε hε, h2 ε hε] with a ha1 ha2
  exact ⟨ha1.1, ha1.2, ha2.1, ha2.2⟩

private lemma diag_upper_lt {x ε u d : ℝ} {k ℓ : ℕ}
    (hu0 : 0 ≤ u) (hu_eps : u < x + ε / 2) (hk_eps : 1 / ((k + 1 : ℕ) : ℝ) < ε / 2)
    (hkl : k < ℓ) (hd_line : d ≤ lineUpper ℓ u) :
    d < x + ε := by
  have := lineUpper_sub_self ℓ u
  have h1 : (1 - u) / ((ℓ + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hkl' : ((k + 1 : ℕ) : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + 1 ≤ ℓ + 1 by omega)
    nlinarith
  linarith

private noncomputable def whitneyCover : ℕ → SorgenfreyRect :=
  Classical.choose proposition_4_1_rectangle_partition

private lemma whitneyCover_spec :
    (Pairwise fun m n ↦ Disjoint (whitneyCover m).toSet (whitneyCover n).toSet) ∧
      (⋃ n, (whitneyCover n).toSet) = {p | p.1 < p.2} ∧
      (∀ n, Disjoint (whitneyCover n).euclidClosure {p : ℝ × ℝ | p.1 = p.2}) ∧
      (∀ x : SorgenfreyUnitInterval,
        {n : ℕ | ((whitneyCover n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty}.Infinite ∧
        ∃ e : ℕ ≃ {n : ℕ | ((whitneyCover n).toSet ∩ ({x} ×ˢ Set.Ioi x)).Nonempty},
          ∀ m : ℕ, ∀ p ∈ (whitneyCover (e m)).toSet,
            ∀ q ∈ (whitneyCover (e (m + 1))).toSet, q.2 < p.2) ∧
      ∀ n, ∃ k : ℕ, ∀ p ∈ (whitneyCover n).euclidClosure,
        lineUpper (k + 2) p.1 ≤ p.2 ∧ p.2 ≤ lineUpper k p.1 :=
  Classical.choose_spec proposition_4_1_rectangle_partition

private lemma whitneyCover_disjoint :
    Pairwise fun m n ↦ Disjoint (whitneyCover m).toSet (whitneyCover n).toSet :=
  whitneyCover_spec.1

private lemma whitneyCover_iUnion : (⋃ n, (whitneyCover n).toSet) = {p | p.1 < p.2} :=
  whitneyCover_spec.2.1

private lemma whitneyCover_disjoint_diag (n : ℕ) :
    Disjoint (whitneyCover n).euclidClosure {p : ℝ × ℝ | p.1 = p.2} :=
  whitneyCover_spec.2.2.1 n

private lemma whitneyCover_lines (n : ℕ) :
    ∃ k : ℕ, ∀ p ∈ (whitneyCover n).euclidClosure,
      lineUpper (k + 2) p.1 ≤ p.2 ∧ p.2 ≤ lineUpper k p.1 :=
  whitneyCover_spec.2.2.2.2 n

private lemma whitneyCover_lt (n : ℕ) : (whitneyCover n).b < (whitneyCover n).c := by
  have hac : (whitneyCover n).a < (whitneyCover n).c := by
    let xa : SorgenfreyUnitInterval := ⟨SorgenfreyLine.ofReal (whitneyCover n).a,
      (whitneyCover n).ha0, (whitneyCover n).hab.trans_le (whitneyCover n).hb1⟩
    let yc : SorgenfreyUnitInterval := ⟨SorgenfreyLine.ofReal (whitneyCover n).c,
      (whitneyCover n).hc0, (whitneyCover n).hcd.trans_le (whitneyCover n).hd1⟩
    have hmem : (xa, yc) ∈ ⋃ m, (whitneyCover m).toSet :=
      Set.mem_iUnion.mpr ⟨n, ⟨le_rfl, (whitneyCover n).hab⟩, ⟨le_rfl, (whitneyCover n).hcd⟩⟩
    rw [whitneyCover_iUnion] at hmem
    exact hmem
  by_contra hle; push Not at hle
  have hdisj := Set.disjoint_left.mp (whitneyCover_disjoint_diag n)
  exact hdisj (a := ((whitneyCover n).c, (whitneyCover n).c))
    ⟨⟨hac.le, hle⟩, ⟨le_rfl, (whitneyCover n).hcd.le⟩⟩ rfl

private lemma whitneyCover_above (n : ℕ) : (whitneyCover n).toSet ⊆ {p | p.1 < p.2} :=
  fun _ hp ↦ hp.1.2.trans ((whitneyCover_lt n).trans_le hp.2.1)

private lemma whitneyCover_below (n : ℕ) : (whitneyCover n).reflect.toSet ⊆ {p | p.2 < p.1} :=
  fun _ hp ↦ hp.2.2.trans ((whitneyCover_lt n).trans_le hp.1.1)

private lemma whitneyCover_uniq {n₁ n₂ : ℕ} {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval}
    (h1 : p ∈ (whitneyCover n₁).toSet) (h2 : p ∈ (whitneyCover n₂).toSet) : n₁ = n₂ := by
  by_contra hne; exact Set.disjoint_left.mp (whitneyCover_disjoint hne) h1 h2

private noncomputable def whitneyIdx
    (p : SorgenfreyUnitInterval × SorgenfreyUnitInterval) (hp : p.1 < p.2) : ℕ :=
  Classical.choose
    (Set.mem_iUnion.mp (whitneyCover_iUnion.symm ▸ hp : p ∈ ⋃ n, (whitneyCover n).toSet))

private lemma whitneyIdx_mem
    {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval} (hp : p.1 < p.2) :
    p ∈ (whitneyCover (whitneyIdx p hp)).toSet :=
  Classical.choose_spec
    (Set.mem_iUnion.mp (whitneyCover_iUnion.symm ▸ hp : p ∈ ⋃ n, (whitneyCover n).toSet))

private lemma whitneyIdx_eq {n : ℕ} {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval}
    (hp : p.1 < p.2) (hpn : p ∈ (whitneyCover n).toSet) : whitneyIdx p hp = n :=
  whitneyCover_uniq (whitneyIdx_mem hp) hpn

private lemma whitneyLower_bnd {n : ℕ} {y : ℝ}
    (hy : y ∈ Set.Ico (whitneyCover n).c (((whitneyCover n).c + (whitneyCover n).d) / 2)) :
    0 ≤ 2 * y + (-(whitneyCover n).c) ∧ 2 * y + (-(whitneyCover n).c) < 1 :=
  ⟨by linarith [hy.1, (whitneyCover n).hc0], by linarith [hy.2, (whitneyCover n).hd1]⟩

private lemma whitneyUpper_bnd {n : ℕ} {y : ℝ}
    (hy : y ∈ Set.Ico (((whitneyCover n).c + (whitneyCover n).d) / 2) (whitneyCover n).d) :
    0 ≤ 2 * y + (-(whitneyCover n).d) ∧ 2 * y + (-(whitneyCover n).d) < 1 :=
  ⟨by linarith [hy.1, (whitneyCover n).hc0], by linarith [hy.2, (whitneyCover n).hd1]⟩

private lemma whitneyInvA_bnd {n : ℕ} {y : ℝ}
    (hy : y ∈ Set.Ico (whitneyCover n).c (whitneyCover n).d) :
    0 ≤ (1 / 2) * y + (whitneyCover n).c / 2 ∧ (1 / 2) * y + (whitneyCover n).c / 2 < 1 :=
  ⟨by linarith [hy.1, (whitneyCover n).hc0],
   by linarith [hy.2, (whitneyCover n).hcd, (whitneyCover n).hd1]⟩

private lemma whitneyInvB_bnd {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (whitneyCover n).c (whitneyCover n).d) :
    0 ≤ (1 / 2) * x + (whitneyCover n).d / 2 ∧ (1 / 2) * x + (whitneyCover n).d / 2 < 1 :=
  ⟨by linarith [hx.1, (whitneyCover n).hc0, (whitneyCover n).hcd],
   by linarith [hx.2, (whitneyCover n).hcd, (whitneyCover n).hd1]⟩

private def mkOrderedSimplexTwo (x y : SorgenfreyUnitInterval) (hxy : x ≤ y) :
    OrderedSimplex SorgenfreyUnitInterval 2 :=
  ⟨![x, y], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma mkOrderedSimplexTwo_zero (x y : SorgenfreyUnitInterval) (h : x ≤ y) :
    (mkOrderedSimplexTwo x y h).toFun 0 = x := rfl

private lemma mkOrderedSimplexTwo_one (x y : SorgenfreyUnitInterval) (h : x ≤ y) :
    (mkOrderedSimplexTwo x y h).toFun 1 = y := rfl

private noncomputable def unitSimplexFwd (z : OrderedSimplex SorgenfreyUnitInterval 2) :
    SorgenfreyUnitInterval × SorgenfreyUnitInterval := by
  classical
  exact if hdiag : z.toFun 0 = z.toFun 1 then orderedSimplexTwoToProd SorgenfreyUnitInterval z
  else
    let toP := orderedSimplexTwoToProd SorgenfreyUnitInterval
    let n := whitneyIdx (toP z) (lt_of_le_of_ne (z.monotone' (by decide)) hdiag)
    if toP z ∈ (whitneyCover n).lowerHalf.toSet then
      ((toP z).1, affineUnit 2 (-(whitneyCover n).c) (toP z).2)
    else
      (affineUnit 2 (-(whitneyCover n).d) (toP z).2, (toP z).1)

private noncomputable def unitSimplexInv (p : SorgenfreyUnitInterval × SorgenfreyUnitInterval) :
    OrderedSimplex SorgenfreyUnitInterval 2 := by
  classical
  exact if hdiag : p.1 = p.2 then mkOrderedSimplexTwo p.1 p.2 (le_of_eq hdiag)
  else if hlt : p.1 < p.2 then
    let n := whitneyIdx p hlt; have hn := whitneyIdx_mem hlt
    mkOrderedSimplexTwo p.1 (affineUnit (1 / 2) ((whitneyCover n).c / 2) p.2)
      (SorgenfreyUnitInterval.le_iff.mpr <| by
        rw [affineUnit_toReal (whitneyInvA_bnd hn.2).1 (whitneyInvA_bnd hn.2).2]
        linarith [hn.1.2, whitneyCover_lt n, hn.2.1])
  else
    have hgt : (p.2, p.1) ∈ {q | q.1 < q.2} := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hdiag)
    let n := whitneyIdx (p.2, p.1) hgt; have hn := whitneyIdx_mem hgt
    mkOrderedSimplexTwo p.2 (affineUnit (1 / 2) ((whitneyCover n).d / 2) p.1)
      (SorgenfreyUnitInterval.le_iff.mpr <| by
        rw [affineUnit_toReal (whitneyInvB_bnd hn.2).1 (whitneyInvB_bnd hn.2).2]
        linarith [hn.1.2, whitneyCover_lt n, hn.2.1, (whitneyCover n).hcd])

private lemma unitSimplex_leftInverse : Function.LeftInverse unitSimplexInv unitSimplexFwd := by
  classical
  let toP := orderedSimplexTwoToProd SorgenfreyUnitInterval
  intro z; dsimp only [unitSimplexFwd]; split_ifs with hdiag hL
  · ext i; fin_cases i <;>
      simp [unitSimplexInv, hdiag, mkOrderedSimplexTwo, orderedSimplexTwoToProd]
  · set hlt : toP z ∈ {p | p.1 < p.2} := lt_of_le_of_ne (z.monotone' (by decide)) hdiag
    set n := whitneyIdx (toP z) hlt
    have hL' : (toP z).1.toReal ∈ Set.Ico (whitneyCover n).a (whitneyCover n).b ∧
        (toP z).2.toReal ∈ Set.Ico (whitneyCover n).c
          (((whitneyCover n).c + (whitneyCover n).d) / 2) := hL
    have hp_mem : ((toP z).1, affineUnit 2 (-(whitneyCover n).c) (toP z).2) ∈
        (whitneyCover n).toSet := by
      refine ⟨hL'.1, ?_⟩
      change (affineUnit 2 (-(whitneyCover n).c) (toP z).2).toReal ∈
        Set.Ico (whitneyCover n).c (whitneyCover n).d
      rw [affineUnit_toReal (whitneyLower_bnd hL'.2).1 (whitneyLower_bnd hL'.2).2]
      exact ⟨by linarith [hL'.2.1], by linarith [hL'.2.2]⟩
    have hp_lt : (toP z).1 < affineUnit 2 (-(whitneyCover n).c) (toP z).2 :=
      whitneyCover_above n hp_mem
    dsimp only [unitSimplexInv]; rw [dite_eq_right (ne_of_lt hp_lt), dite_eq_left hp_lt]
    ext i; fin_cases i
    · simp [mkOrderedSimplexTwo, orderedSimplexTwoToProd]
    · change (affineUnit (1 / 2) ((whitneyCover (whitneyIdx _ hp_lt)).c / 2)
        (affineUnit 2 (-(whitneyCover n).c) (toP z).2)).toReal = (z.toFun 1).toReal
      rw [whitneyIdx_eq hp_lt hp_mem,
        affineUnit_toReal (whitneyInvA_bnd hp_mem.2).1 (whitneyInvA_bnd hp_mem.2).2,
        affineUnit_toReal (whitneyLower_bnd hL'.2).1 (whitneyLower_bnd hL'.2).2]
      change 1 / 2 * (2 * (z.toFun 1).toReal + -(whitneyCover n).c) + (whitneyCover n).c / 2 = _
      ring
  · set hlt : toP z ∈ {p | p.1 < p.2} := lt_of_le_of_ne (z.monotone' (by decide)) hdiag
    set n := whitneyIdx (toP z) hlt
    have hU : toP z ∈ (whitneyCover n).upperHalf.toSet :=
      ((whitneyCover n).lowerHalf_union_upperHalf ▸ whitneyIdx_mem hlt).resolve_left hL
    have hU' : (toP z).1.toReal ∈ Set.Ico (whitneyCover n).a (whitneyCover n).b ∧
        (toP z).2.toReal ∈ Set.Ico (((whitneyCover n).c + (whitneyCover n).d) / 2)
          (whitneyCover n).d := hU
    have hp_ref : (affineUnit 2 (-(whitneyCover n).d) (toP z).2, (toP z).1) ∈
        (whitneyCover n).reflect.toSet := by
      refine ⟨?_, hU'.1⟩
      change (affineUnit 2 (-(whitneyCover n).d) (toP z).2).toReal ∈
        Set.Ico (whitneyCover n).c (whitneyCover n).d
      rw [affineUnit_toReal (whitneyUpper_bnd hU'.2).1 (whitneyUpper_bnd hU'.2).2]
      exact ⟨by linarith [hU'.2.1], by linarith [hU'.2.2]⟩
    have hp_gt : (toP z).1 < affineUnit 2 (-(whitneyCover n).d) (toP z).2 :=
      whitneyCover_below n hp_ref
    dsimp only [unitSimplexInv]
    rw [dite_eq_right (ne_of_gt hp_gt), dite_eq_right (not_lt_of_gt hp_gt)]
    ext i; fin_cases i
    · simp [mkOrderedSimplexTwo, orderedSimplexTwoToProd]
    · have hidx := whitneyIdx_eq (p := ((toP z).1, affineUnit 2 (-(whitneyCover n).d) (toP z).2))
        hp_gt ⟨hp_ref.2, hp_ref.1⟩
      change (affineUnit (1 / 2) ((whitneyCover (whitneyIdx _ hp_gt)).d / 2)
        (affineUnit 2 (-(whitneyCover n).d) (toP z).2)).toReal = (z.toFun 1).toReal
      rw [hidx, affineUnit_toReal (whitneyInvB_bnd hp_ref.1).1 (whitneyInvB_bnd hp_ref.1).2,
        affineUnit_toReal (whitneyUpper_bnd hU'.2).1 (whitneyUpper_bnd hU'.2).2]
      change 1 / 2 * (2 * (z.toFun 1).toReal + -(whitneyCover n).d) + (whitneyCover n).d / 2 = _
      ring

private lemma unitSimplex_rightInverse : Function.RightInverse unitSimplexInv unitSimplexFwd := by
  classical
  let toP := orderedSimplexTwoToProd SorgenfreyUnitInterval
  intro p; dsimp only [unitSimplexInv]; split_ifs with hdiag hlt
  · ext <;> simp [unitSimplexFwd, hdiag, mkOrderedSimplexTwo, orderedSimplexTwoToProd]
  · set n := whitneyIdx p hlt; have hn := whitneyIdx_mem hlt
    let z := mkOrderedSimplexTwo p.1 (affineUnit (1 / 2) ((whitneyCover n).c / 2) p.2)
      (SorgenfreyUnitInterval.le_iff.mpr <| by
        rw [affineUnit_toReal (whitneyInvA_bnd hn.2).1 (whitneyInvA_bnd hn.2).2]
        linarith [hn.1.2, whitneyCover_lt n, hn.2.1])
    have hz_diag : z.toFun 0 ≠ z.toFun 1 := fun heq ↦ by
      have hv := congrArg SorgenfreyUnitInterval.toReal heq
      change p.1.toReal = (affineUnit (1 / 2) ((whitneyCover n).c / 2) p.2).toReal at hv
      rw [affineUnit_toReal (whitneyInvA_bnd hn.2).1 (whitneyInvA_bnd hn.2).2] at hv
      linarith [hn.1.2, whitneyCover_lt n, hn.2.1]
    have hz_L : toP z ∈ (whitneyCover n).lowerHalf.toSet := ⟨hn.1, by
      simp only [SorgenfreyRect.lowerHalf, Set.mem_Ico, z, mkOrderedSimplexTwo, toP,
        orderedSimplexTwoToProd, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [affineUnit_toReal (whitneyInvA_bnd hn.2).1 (whitneyInvA_bnd hn.2).2]
      constructor <;> linarith [hn.2.1, hn.2.2]⟩
    dsimp only [unitSimplexFwd]; rw [dite_eq_right hz_diag]
    have hm_eq := whitneyIdx_eq (p := toP z) (lt_of_le_of_ne (z.monotone' (by decide)) hz_diag)
      ((whitneyCover n).lowerHalf_union_upperHalf ▸ Set.mem_union_left _ hz_L)
    have hz_L' : toP z ∈ (whitneyCover (whitneyIdx (toP z) _)).lowerHalf.toSet := hm_eq ▸ hz_L
    have hz_L2 : (affineUnit (1 / 2) ((whitneyCover n).c / 2) p.2).toReal ∈
        Set.Ico (whitneyCover n).c (((whitneyCover n).c + (whitneyCover n).d) / 2) := hz_L.2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz_L' h)]; ext
    · rfl
    · change (affineUnit 2 (-(whitneyCover (whitneyIdx (toP z) _)).c) (toP z).2).toReal = _
      rw [whitneyIdx_eq (p := toP z) _
        ((whitneyCover n).lowerHalf_union_upperHalf ▸ Set.mem_union_left _ hz_L)]
      change (affineUnit 2 (-(whitneyCover n).c)
        (affineUnit (1 / 2) ((whitneyCover n).c / 2) p.2)).toReal = p.2.toReal
      rw [affineUnit_toReal (whitneyLower_bnd hz_L2).1 (whitneyLower_bnd hz_L2).2,
        affineUnit_toReal (whitneyInvA_bnd hn.2).1 (whitneyInvA_bnd hn.2).2]; ring
  · have hgt : (p.2, p.1) ∈ {q | q.1 < q.2} := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hdiag)
    set n := whitneyIdx (p.2, p.1) hgt; have hn := whitneyIdx_mem hgt
    let z := mkOrderedSimplexTwo p.2 (affineUnit (1 / 2) ((whitneyCover n).d / 2) p.1)
      (SorgenfreyUnitInterval.le_iff.mpr <| by
        rw [affineUnit_toReal (whitneyInvB_bnd hn.2).1 (whitneyInvB_bnd hn.2).2]
        linarith [hn.1.2, whitneyCover_lt n, hn.2.1, (whitneyCover n).hcd])
    have hz_diag : z.toFun 0 ≠ z.toFun 1 := fun heq ↦ by
      have hv := congrArg SorgenfreyUnitInterval.toReal heq
      change p.2.toReal = (affineUnit (1 / 2) ((whitneyCover n).d / 2) p.1).toReal at hv
      rw [affineUnit_toReal (whitneyInvB_bnd hn.2).1 (whitneyInvB_bnd hn.2).2] at hv
      linarith [hn.1.2, whitneyCover_lt n, hn.2.1, (whitneyCover n).hcd]
    have hz_U : toP z ∈ (whitneyCover n).upperHalf.toSet := ⟨hn.1, by
      simp only [SorgenfreyRect.upperHalf, Set.mem_Ico, z, mkOrderedSimplexTwo, toP,
        orderedSimplexTwoToProd, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [affineUnit_toReal (whitneyInvB_bnd hn.2).1 (whitneyInvB_bnd hn.2).2]
      constructor <;> linarith [hn.2.1, hn.2.2, (whitneyCover n).hcd]⟩
    dsimp only [unitSimplexFwd]; rw [dite_eq_right hz_diag]
    have hm_eq := whitneyIdx_eq (p := toP z) (lt_of_le_of_ne (z.monotone' (by decide)) hz_diag)
      ((whitneyCover n).lowerHalf_union_upperHalf ▸ Set.mem_union_right _ hz_U)
    have hz_notL : ¬ toP z ∈ (whitneyCover (whitneyIdx (toP z)
        (lt_of_le_of_ne (z.monotone' (by decide)) hz_diag))).lowerHalf.toSet := by
      rw [hm_eq]; exact Set.disjoint_right.mp (whitneyCover n).disjoint_lowerHalf_upperHalf hz_U
    have hz_U2 : (affineUnit (1 / 2) ((whitneyCover n).d / 2) p.1).toReal ∈
        Set.Ico (((whitneyCover n).c + (whitneyCover n).d) / 2) (whitneyCover n).d := hz_U.2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz_notL)]; ext
    · change (affineUnit 2 (-(whitneyCover (whitneyIdx (toP z) _)).d) (toP z).2).toReal = _
      rw [whitneyIdx_eq (p := toP z) _
        ((whitneyCover n).lowerHalf_union_upperHalf ▸ Set.mem_union_right _ hz_U)]
      change (affineUnit 2 (-(whitneyCover n).d)
        (affineUnit (1 / 2) ((whitneyCover n).d / 2) p.1)).toReal = p.1.toReal
      rw [affineUnit_toReal (whitneyUpper_bnd hz_U2).1 (whitneyUpper_bnd hz_U2).2,
        affineUnit_toReal (whitneyInvB_bnd hn.2).1 (whitneyInvB_bnd hn.2).2]; ring
    · rfl

private lemma whitney_d_lt_eps {x ε : ℝ} {k n : ℕ}
    {z : OrderedSimplex SorgenfreyUnitInterval 2}
    (hz0_lo : x ≤ (z.toFun 0).toReal) (hz0_hi : (z.toFun 0).toReal < x + ε / 2)
    (hk : 1 / ((k + 1 : ℕ) : ℝ) < ε / 2)
    (hz1_line : (z.toFun 1).toReal < lineUpper (k + 2) x)
    (hzT : orderedSimplexTwoToProd SorgenfreyUnitInterval z ∈ (whitneyCover n).toSet) :
    (whitneyCover n).d < x + ε := by
  obtain ⟨ℓ, hℓ⟩ := whitneyCover_lines n
  have hlo := (hℓ ((z.toFun 0).toReal, (z.toFun 1).toReal)
    ⟨⟨hzT.1.1, hzT.1.2.le⟩, ⟨hzT.2.1, hzT.2.2.le⟩⟩).1
  have hk_lt_l : k < ℓ := by
    have h1 : lineUpper (ℓ + 2) x < lineUpper (k + 2) x :=
      (lineUpper_monotone (ℓ + 2) hz0_lo).trans_lt (hlo.trans_lt hz1_line)
    have := lineUpper_sub_self (ℓ + 2) x; have := lineUpper_sub_self (k + 2) x
    have hdiv : (1 - x) / (((ℓ + 2) + 1 : ℕ) : ℝ) <
        (1 - x) / (((k + 2) + 1 : ℕ) : ℝ) := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hdiv
    have hpos1 : 0 < 1 - x := by have := (z.toFun 0).toReal_lt_one; linarith
    have hnat : (((k + 2) + 1 : ℕ) : ℝ) < (((ℓ + 2) + 1 : ℕ) : ℝ) := by nlinarith
    exact_mod_cast (by push_cast at hnat; linarith : (k : ℝ) < (ℓ : ℝ))
  exact diag_upper_lt (z.toFun 0).toReal_nonneg hz0_hi (by exact_mod_cast hk) hk_lt_l
    (hℓ ((z.toFun 0).toReal, (whitneyCover n).d)
      ⟨⟨hzT.1.1, hzT.1.2.le⟩, Set.right_mem_Icc.mpr (whitneyCover n).hcd.le⟩).2

private lemma continuous_unitSimplexFwd : Continuous unitSimplexFwd := by
  classical
  let toP := orderedSimplexTwoToProd SorgenfreyUnitInterval
  rw [continuous_iff_continuousAt]; intro z₀
  have hemb := isEmbedding_orderedSimplexTwoToProd SorgenfreyUnitInterval
  have hcont0 : Continuous (fun z : OrderedSimplex SorgenfreyUnitInterval 2 ↦ z.toFun 0) :=
    continuous_fst.comp hemb.continuous
  have hcont1 : Continuous (fun z : OrderedSimplex SorgenfreyUnitInterval 2 ↦ z.toFun 1) :=
    continuous_snd.comp hemb.continuous
  by_cases hdiag : z₀.toFun 0 = z₀.toFun 1
  · rw [ContinuousAt, tendsto_sorgenfreyUnit_prod_iff]
    intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε); let x := z₀.toFun 0
    let δ := (1 - x.toReal) / (((k + 2) + 1 : ℕ) : ℝ)
    have hδ : 0 < δ := div_pos (sub_pos.mpr x.toReal_lt_one) (by positivity)
    have h0_nhds : ∀ᶠ z in 𝓝 z₀, x.toReal ≤ (z.toFun 0).toReal ∧
        (z.toFun 0).toReal < x.toReal + ε / 2 :=
      ((isClopen_Ico_unit x.toReal (x.toReal + ε / 2)).2.preimage hcont0).mem_nhds
        ⟨le_rfl, by linarith⟩
    have h1_nhds : ∀ᶠ z in 𝓝 z₀, x.toReal ≤ (z.toFun 1).toReal ∧
        (z.toFun 1).toReal < x.toReal + min (ε / 2) δ := by
      refine ((isClopen_Ico_unit x.toReal (x.toReal + min (ε / 2) δ)).2.preimage hcont1).mem_nhds
        ?_
      change x.toReal ≤ (z₀.toFun 1).toReal ∧ (z₀.toFun 1).toReal < _
      rw [← hdiag]; exact ⟨le_rfl, by linarith [lt_min (half_pos hε) hδ]⟩
    filter_upwards [h0_nhds, h1_nhds] with z hz0 hz1
    have hz1_eps : (z.toFun 1).toReal < x.toReal + ε / 2 :=
      hz1.2.trans_le (by linarith [min_le_left (ε / 2) δ])
    have hz1_line : (z.toFun 1).toReal < lineUpper (k + 2) x.toReal := by
      have := lineUpper_sub_self (k + 2) x.toReal
      have := hz1.2.trans_le (by linarith [min_le_right (ε / 2) δ]); linarith
    dsimp only [unitSimplexFwd]; rw [dite_eq_left hdiag]
    have hdiagR := congrArg SorgenfreyUnitInterval.toReal hdiag
    split_ifs with hzd hzL
    · dsimp only [toP, orderedSimplexTwoToProd]
      exact ⟨hz0.1, by linarith, by linarith [hz1.1], by linarith⟩
    · set n := whitneyIdx (toP z) _
      have hd_lt_eps : (whitneyCover n).d < x.toReal + ε :=
        whitney_d_lt_eps hz0.1 hz0.2 (by exact_mod_cast hk) hz1_line (whitneyIdx_mem _)
      have hzL' : (z.toFun 0).toReal ∈ Set.Ico (whitneyCover n).a (whitneyCover n).b ∧
          (z.toFun 1).toReal ∈ Set.Ico (whitneyCover n).c
            (((whitneyCover n).c + (whitneyCover n).d) / 2) := hzL
      rw [affineUnit_toReal (whitneyLower_bnd hzL.2).1 (whitneyLower_bnd hzL.2).2]
      dsimp only [toP, orderedSimplexTwoToProd]
      exact ⟨hz0.1, by linarith, by linarith [hzL'.2.1, hz1.1], by linarith [hzL'.2.2]⟩
    · set n := whitneyIdx (toP z) _
      have hd_lt_eps : (whitneyCover n).d < x.toReal + ε :=
        whitney_d_lt_eps hz0.1 hz0.2 (by exact_mod_cast hk) hz1_line (whitneyIdx_mem _)
      have hU : toP z ∈ (whitneyCover n).upperHalf.toSet :=
        ((whitneyCover n).lowerHalf_union_upperHalf ▸ whitneyIdx_mem _).resolve_left hzL
      have hU' : (z.toFun 0).toReal ∈ Set.Ico (whitneyCover n).a (whitneyCover n).b ∧
          (z.toFun 1).toReal ∈ Set.Ico (((whitneyCover n).c + (whitneyCover n).d) / 2)
            (whitneyCover n).d := hU
      rw [affineUnit_toReal (whitneyUpper_bnd hU.2).1 (whitneyUpper_bnd hU.2).2]
      dsimp only [toP, orderedSimplexTwoToProd]
      exact ⟨by linarith [hz0.1, hU'.1.2, whitneyCover_lt n, hU'.2.1],
        by linarith [hU'.2.2], by linarith [hz0.1], by linarith⟩
  · have hlt : toP z₀ ∈ {p | p.1 < p.2} := lt_of_le_of_ne (z₀.monotone' (by decide)) hdiag
    let n := whitneyIdx (toP z₀) hlt; have hn := whitneyIdx_mem hlt
    by_cases hL : toP z₀ ∈ (whitneyCover n).lowerHalf.toSet
    · refine ContinuousOn.continuousAt ?_
        (((whitneyCover n).lowerHalf.isClopen_toSet.2.preimage hemb.continuous).mem_nhds hL)
      refine (hcont0.continuousOn.prodMk
        ((continuousOn_affineUnit 2 (-(whitneyCover n).c) zero_lt_two).comp hcont1.continuousOn
          fun z hz ↦ whitneyLower_bnd
            (show toP z ∈ (whitneyCover n).lowerHalf.toSet from hz).2)).congr fun z hz ↦ ?_
      have hzL : toP z ∈ (whitneyCover n).lowerHalf.toSet := hz
      have hzT : toP z ∈ (whitneyCover n).toSet :=
        (whitneyCover n).lowerHalf_union_upperHalf ▸ Set.mem_union_left _ hzL
      have hzd : z.toFun 0 ≠ z.toFun 1 := ne_of_lt (whitneyCover_above n hzT)
      dsimp only [unitSimplexFwd]; rw [dite_eq_right hzd]
      have hzp : (z.toFun 0, z.toFun 1).1 < (z.toFun 0, z.toFun 1).2 :=
        lt_of_le_of_ne (z.monotone' (by decide)) hzd
      have hm_eq : whitneyIdx (z.toFun 0, z.toFun 1) hzp = n :=
        whitneyIdx_eq (p := toP z) hzp hzT
      have hz' : toP z ∈ (whitneyCover (whitneyIdx (toP z) hzp)).lowerHalf.toSet := by
        change toP z ∈ (whitneyCover (whitneyIdx (z.toFun 0, z.toFun 1) hzp)).lowerHalf.toSet
        rw [hm_eq]; exact hzL
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz' h)]
      simp [hm_eq, orderedSimplexTwoToProd]
    · have hU : toP z₀ ∈ (whitneyCover n).upperHalf.toSet :=
        ((whitneyCover n).lowerHalf_union_upperHalf ▸ hn).resolve_left hL
      refine ContinuousOn.continuousAt ?_
        (((whitneyCover n).upperHalf.isClopen_toSet.2.preimage hemb.continuous).mem_nhds hU)
      refine (((continuousOn_affineUnit 2 (-(whitneyCover n).d) zero_lt_two).comp
        hcont1.continuousOn fun z hz ↦ whitneyUpper_bnd
          (show toP z ∈ (whitneyCover n).upperHalf.toSet from hz).2).prodMk
        hcont0.continuousOn).congr fun z hz ↦ ?_
      have hzU : toP z ∈ (whitneyCover n).upperHalf.toSet := hz
      have hzT : toP z ∈ (whitneyCover n).toSet :=
        (whitneyCover n).lowerHalf_union_upperHalf ▸ Set.mem_union_right _ hzU
      have hzd : z.toFun 0 ≠ z.toFun 1 := ne_of_lt (whitneyCover_above n hzT)
      dsimp only [unitSimplexFwd]; rw [dite_eq_right hzd]
      have hzp : (z.toFun 0, z.toFun 1).1 < (z.toFun 0, z.toFun 1).2 :=
        lt_of_le_of_ne (z.monotone' (by decide)) hzd
      have hm_eq : whitneyIdx (z.toFun 0, z.toFun 1) hzp = n :=
        whitneyIdx_eq (p := toP z) hzp hzT
      have hnotL : ¬ toP z ∈ (whitneyCover (whitneyIdx (toP z) hzp)).lowerHalf.toSet := by
        change ¬ toP z ∈ (whitneyCover (whitneyIdx (z.toFun 0, z.toFun 1) hzp)).lowerHalf.toSet
        rw [hm_eq]; exact Set.disjoint_right.mp (whitneyCover n).disjoint_lowerHalf_upperHalf hzU
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotL)]
      simp [hm_eq, orderedSimplexTwoToProd]

private lemma continuous_unitSimplexInv : Continuous unitSimplexInv := by
  classical
  let toP := orderedSimplexTwoToProd SorgenfreyUnitInterval
  rw [continuous_iff_continuousAt]; intro p₀
  by_cases hdiag : p₀.1 = p₀.2
  · rw [ContinuousAt, (isEmbedding_orderedSimplexTwoToProd _).tendsto_nhds_iff,
      tendsto_sorgenfreyUnit_prod_iff]
    intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε); let x := p₀.1
    let δ := min ((1 - x.toReal) / 2) ((1 - x.toReal) / (2 * (((k + 2) + 1 : ℕ) : ℝ)))
    have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr x.toReal_lt_one))
      (div_pos (sub_pos.mpr x.toReal_lt_one) (by positivity))
    have h1_nhds : ∀ᶠ p : SorgenfreyUnitInterval × SorgenfreyUnitInterval in 𝓝 p₀,
        x.toReal ≤ p.1.toReal ∧ p.1.toReal < x.toReal + min (ε / 2) δ :=
      ((isClopen_Ico_unit x.toReal (x.toReal + min (ε / 2) δ)).2.preimage
        continuous_fst).mem_nhds ⟨le_rfl, by linarith [lt_min (half_pos hε) hδ]⟩
    have h2_nhds : ∀ᶠ p : SorgenfreyUnitInterval × SorgenfreyUnitInterval in 𝓝 p₀,
        x.toReal ≤ p.2.toReal ∧ p.2.toReal < x.toReal + min (ε / 2) δ := by
      refine ((isClopen_Ico_unit x.toReal (x.toReal + min (ε / 2) δ)).2.preimage
        continuous_snd).mem_nhds ?_
      change x.toReal ≤ p₀.2.toReal ∧ p₀.2.toReal < _
      rw [← hdiag]; exact ⟨le_rfl, by linarith [lt_min (half_pos hε) hδ]⟩
    filter_upwards [h1_nhds, h2_nhds] with p hp1 hp2
    have hδ_le : δ ≤ (1 - x.toReal) / 2 := min_le_left _ _
    have hδ_le' : δ ≤ (1 - x.toReal) / (2 * (((k + 2) + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hp1_eps : p.1.toReal < x.toReal + ε / 2 :=
      hp1.2.trans_le (by linarith [min_le_left (ε / 2) δ])
    have hp1_line : p.1.toReal < x.toReal + (1 - x.toReal) / (2 * (((k + 2) + 1 : ℕ) : ℝ)) :=
      hp1.2.trans_le (by linarith [min_le_right (ε / 2) δ])
    have hp2_eps : p.2.toReal < x.toReal + ε / 2 :=
      hp2.2.trans_le (by linarith [min_le_left (ε / 2) δ])
    have hp2_half : p.2.toReal < x.toReal + (1 - x.toReal) / 2 :=
      hp2.2.trans_le (by linarith [min_le_right (ε / 2) δ])
    dsimp only [Function.comp_apply, toP, orderedSimplexTwoToProd, unitSimplexInv]
    rw [dite_eq_left hdiag]
    have hdiagR := congrArg SorgenfreyUnitInterval.toReal hdiag
    split_ifs with hpd hplt <;> simp only [mkOrderedSimplexTwo_zero, mkOrderedSimplexTwo_one]
    · exact ⟨hp1.1, by linarith, by linarith [hp2.1], by linarith⟩
    · set n := whitneyIdx p hplt; have hn := whitneyIdx_mem hplt
      rw [affineUnit_toReal (whitneyInvA_bnd hn.2).1 (whitneyInvA_bnd hn.2).2]
      exact ⟨hp1.1, by linarith, by linarith [hn.1.2, hn.2.1, hp1.1, hp2.1, whitneyCover_lt n],
        by linarith [hn.2.1, hp2_eps, hε]⟩
    · have hgt : (p.2, p.1) ∈ {q | q.1 < q.2} := lt_of_le_of_ne (not_lt.mp hplt) (Ne.symm hpd)
      set n := whitneyIdx (p.2, p.1) hgt; have hn := whitneyIdx_mem hgt
      obtain ⟨ℓ, hℓ⟩ := whitneyCover_lines n
      have hlo := (hℓ (p.2.toReal, p.1.toReal) ⟨⟨hn.1.1, hn.1.2.le⟩, ⟨hn.2.1, hn.2.2.le⟩⟩).1
      have := lineUpper_sub_self (ℓ + 2) p.2.toReal
      have hk_lt_l : k < ℓ := by
        have h1 : (1 - x.toReal) / 2 < 1 - p.2.toReal := by linarith
        have h2 : p.1.toReal - p.2.toReal <
            (1 - x.toReal) / (2 * (((k + 2) + 1 : ℕ) : ℝ)) := by linarith [hp1_line, hp2.1]
        have hdiv : (1 - x.toReal) / (2 * (((ℓ + 2) + 1 : ℕ) : ℝ)) <
            (1 - x.toReal) / (2 * (((k + 2) + 1 : ℕ) : ℝ)) := by
          have := div_lt_div_of_pos_right h1 (by positivity : (0 : ℝ) < (((ℓ + 2) + 1 : ℕ) : ℝ))
          have : ((1 - x.toReal) / 2) / (((ℓ + 2) + 1 : ℕ) : ℝ) =
              (1 - x.toReal) / (2 * (((ℓ + 2) + 1 : ℕ) : ℝ)) := by ring
          linarith
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hdiv
        have hpos1 : 0 < 1 - x.toReal := sub_pos.mpr x.toReal_lt_one
        have hnat : (((k + 2) + 1 : ℕ) : ℝ) < (((ℓ + 2) + 1 : ℕ) : ℝ) := by nlinarith
        exact_mod_cast (by push_cast at hnat; linarith : (k : ℝ) < (ℓ : ℝ))
      have hd_lt_eps : (whitneyCover n).d < x.toReal + ε :=
        diag_upper_lt p.2.toReal_nonneg hp2_eps (by exact_mod_cast hk) hk_lt_l
          (hℓ (p.2.toReal, (whitneyCover n).d)
            ⟨⟨hn.1.1, hn.1.2.le⟩, Set.right_mem_Icc.mpr (whitneyCover n).hcd.le⟩).2
      rw [affineUnit_toReal (whitneyInvB_bnd hn.2).1 (whitneyInvB_bnd hn.2).2]
      exact ⟨hp2.1, by linarith,
        by linarith [hn.1.2, hn.2.1, hp1.1, hp2.1, whitneyCover_lt n, (whitneyCover n).hcd],
        by linarith [hn.2.2]⟩
  · rw [(isEmbedding_orderedSimplexTwoToProd _).continuousAt_iff]
    by_cases hlt : p₀.1 < p₀.2
    · let n := whitneyIdx p₀ hlt; have hn := whitneyIdx_mem hlt
      refine ContinuousOn.continuousAt ?_ ((whitneyCover n).isClopen_toSet.2.mem_nhds hn)
      refine (continuous_fst.continuousOn.prodMk
        ((continuousOn_affineUnit (1 / 2) ((whitneyCover n).c / 2) (by norm_num)).comp
          continuous_snd.continuousOn
          fun p (hp : p ∈ (whitneyCover n).toSet) ↦ whitneyInvA_bnd hp.2)).congr
        fun p (hp : p ∈ (whitneyCover n).toSet) ↦ ?_
      have hplt : p.1 < p.2 := whitneyCover_above n hp
      dsimp only [Function.comp_apply, toP, orderedSimplexTwoToProd, unitSimplexInv]
      rw [dite_eq_right (ne_of_lt hplt), dite_eq_left hplt]
      ext <;> [rfl; simp [whitneyIdx_eq hplt hp, mkOrderedSimplexTwo]]
    · have hgt : (p₀.2, p₀.1) ∈ {q | q.1 < q.2} := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hdiag)
      let n := whitneyIdx (p₀.2, p₀.1) hgt; have hn := whitneyIdx_mem hgt
      refine ContinuousOn.continuousAt ?_
        ((whitneyCover n).reflect.isClopen_toSet.2.mem_nhds ⟨hn.2, hn.1⟩)
      refine (continuous_snd.continuousOn.prodMk
        ((continuousOn_affineUnit (1 / 2) ((whitneyCover n).d / 2) (by norm_num)).comp
          continuous_fst.continuousOn
          fun p (hp : p ∈ (whitneyCover n).reflect.toSet) ↦ whitneyInvB_bnd hp.1)).congr
        fun p (hp : p ∈ (whitneyCover n).reflect.toSet) ↦ ?_
      have hpgt : p.2 < p.1 := whitneyCover_below n hp
      dsimp only [Function.comp_apply, toP, orderedSimplexTwoToProd, unitSimplexInv]
      rw [dite_eq_right (ne_of_gt hpgt), dite_eq_right (not_lt_of_gt hpgt)]
      ext <;> [rfl; simp [whitneyIdx_eq (p := (p.2, p.1)) hpgt ⟨hp.2, hp.1⟩, mkOrderedSimplexTwo]]

private noncomputable def unitSimplexHomeomorph :
    OrderedSimplex SorgenfreyUnitInterval 2 ≃ₜ
      (SorgenfreyUnitInterval × SorgenfreyUnitInterval) where
  toEquiv :=
    { toFun := unitSimplexFwd, invFun := unitSimplexInv
      left_inv := unitSimplex_leftInverse, right_inv := unitSimplex_rightInverse }
  continuous_toFun := continuous_unitSimplexFwd
  continuous_invFun := continuous_unitSimplexInv

/-- **Theorem 4.3** (`main.tex`, Section 4): The ordered $2$-simplex $\Delta_2(\mathbb{S})$ is
homeomorphic to the Sorgenfrey plane $\mathbb{S}^2$. -/
theorem theorem_4_3_delta2_homeomorph_sorgenfrey_sq :
    Nonempty (OrderedSimplex SorgenfreyLine 2 ≃ₜ (SorgenfreyLine × SorgenfreyLine)) := by
  let e1 : OrderedSimplex SorgenfreyLine 2 ≃ₜ OrderedSimplex SorgenfreyUnitInterval 2 :=
    (@ganeaHomeomorphTwo SorgenfreyLine _ _ orderClosedSorgenfreyLine).trans
      ((FiniteSubsets.mapHomeomorph (n := 2) sorgenfreyUnitIntervalHomeomorph.symm).trans
        (ganeaHomeomorphTwo (X := SorgenfreyUnitInterval)).symm)
  let e2 : (SorgenfreyUnitInterval × SorgenfreyUnitInterval) ≃ₜ (SorgenfreyLine × SorgenfreyLine) :=
    sorgenfreyUnitIntervalHomeomorph.prodCongr sorgenfreyUnitIntervalHomeomorph
  exact ⟨e1.trans (unitSimplexHomeomorph.trans e2)⟩

/-- **Theorem 1.4 / Corollary 4.4 (part 1)** (`main.tex`, Sections 1 and 4): The
second symmetric product $\mathcal{F}_2(\mathbb{S})$ is homeomorphic to $\mathbb{S}^2$. -/
theorem corollary_4_4_F2_sorgenfrey_homeomorph :
    Nonempty (FiniteSubsets SorgenfreyLine 2 ≃ₜ (SorgenfreyLine × SorgenfreyLine)) := by
  obtain ⟨e⟩ := theorem_4_3_delta2_homeomorph_sorgenfrey_sq
  exact ⟨(@ganeaHomeomorphTwo SorgenfreyLine _ _ orderClosedSorgenfreyLine).symm.trans e⟩

/-- **Theorem 1.4 / Corollary 4.4 (part 2)** (`main.tex`, Sections 1 and 4): The
second symmetric product $\mathcal{F}_2(\mathbb{S})$ is topologically homogeneous. -/
theorem corollary_4_4_F2_sorgenfrey_homogeneous :
    IsTopologicallyHomogeneous (FiniteSubsets SorgenfreyLine 2) := by
  obtain ⟨e⟩ := corollary_4_4_F2_sorgenfrey_homeomorph
  have : IsTopologicallyHomogeneous SorgenfreyLine :=
    isTopologicallyHomogeneous_of_continuousAdd SorgenfreyLine
  exact e.isTopologicallyHomogeneous_iff.mpr inferInstance

end HomeomorphismAndHomogeneity

end Papers.arxiv_2208_00509
