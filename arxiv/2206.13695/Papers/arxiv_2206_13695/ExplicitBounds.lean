module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13695.RootBounds

/-!
# Explicit Rational Root Bounds and Literature Bound Comparisons

This module formalizes Lemma 4, the explicit lower and upper bound expressions of Theorem 1,
and the analytical comparisons with prior bounds in the literature (Sections 1, 4.2, and 5 of
Sandro Gallo and Caio Pena, *Critical Parameter of the Frog Model on Homogeneous Trees with
Geometric Lifetime*, `arXiv:2206.13695`):

1. **Explicit rational root bounds (Lemma 4 / Section 5 Appendix)**:
   $r_L(d) = \frac{5 - 8d - 16d^2 + 64d^3}{12d - 20d^2 - 48d^3 + 128d^4} \le \underline{r}(d)$
   and $\overline{r}(d) \le r_U(d) = \frac{2 - \frac{1}{14d^2} - 4d}{5d - 8d^2}$ for all $d \ge 2$.
2. **Closed-form Theorem 1 expressions**:
   `theoremLowerBound d` and `theoremUpperBound d`, together with the exact algebraic identity
   `paramP d (explicitRU d) = theoremUpperBound d` and strict separation
   `theoremLowerBound d < theoremUpperBound d`.
3. **Comparisons with prior literature bounds (Sections 1 and 4.2)**:
   strict improvement over the Alves–Machado–Popov (2002) lower bound $\frac{d+1}{2d+1}$ and the
   Lebensztayn–Machado–Popov (2005) upper bound $\frac{d+1}{2d}$, monotonicity of the
   Lebensztayn–Utria (2019) polynomial $\bar{U}(r) = dr^4 - d(d+1)r^3 + 2dr - 1$ on $[0, 1/d]$
   and $\bar{U}(r_U(d)) < 0$ for all $d \ge 2$, and cross-dimension strict separation
   `theoremUpperBound m < theoremLowerBound d` for $(d, m) \in \{(2, 4), (4, 7), (7, 13)\}$.

## Main declarations

- `Papers.arxiv_2206_13695.explicitRL`, `Papers.arxiv_2206_13695.explicitRU`,
  `Papers.arxiv_2206_13695.explicitRL_le_root_polyL`,
  `Papers.arxiv_2206_13695.root_polyU_le_explicitRU`: explicit rational bounds on the roots.
- `Papers.arxiv_2206_13695.theoremLowerBound`, `Papers.arxiv_2206_13695.theoremUpperBound`,
  `Papers.arxiv_2206_13695.paramP_explicitRU_eq_theoremUpperBound`,
  `Papers.arxiv_2206_13695.theoremLowerBound_lt_theoremUpperBound`: explicit lower and upper
  bounds for $p_c(d)$.
- `Papers.arxiv_2206_13695.alvesLowerBound_lt_theoremLowerBound`,
  `Papers.arxiv_2206_13695.theoremUpperBound_lt_lmpUpperBound`,
  `Papers.arxiv_2206_13695.lebensztaynUtriaPoly`,
  `Papers.arxiv_2206_13695.strictMonoOn_lebensztaynUtriaPoly`,
  `Papers.arxiv_2206_13695.lebensztaynUtriaPoly_explicitRU_neg`: literature bound comparisons.

## Source correspondence

`arxiv.tex`:
-  (Section 1):
  `Papers.arxiv_2206_13695.alvesLowerBound_lt_theoremLowerBound`.
-  /  (Section 1):
  `Papers.arxiv_2206_13695.theoremLowerBound`, `Papers.arxiv_2206_13695.theoremUpperBound`,
  `Papers.arxiv_2206_13695.paramP_explicitRU_eq_theoremUpperBound`,
  `Papers.arxiv_2206_13695.theoremLowerBound_lt_theoremUpperBound`.
-  and Section 5
  Appendix: `Papers.arxiv_2206_13695.explicitRL`, `Papers.arxiv_2206_13695.explicitRU`,
  `Papers.arxiv_2206_13695.explicitRL_le_root_polyL`,
  `Papers.arxiv_2206_13695.root_polyU_le_explicitRU`.
- Subsection 4.2 (Lebensztayn–Utria polynomial comparison):
  `Papers.arxiv_2206_13695.lebensztaynUtriaPoly`,
  `Papers.arxiv_2206_13695.strictMonoOn_lebensztaynUtriaPoly`,
  `Papers.arxiv_2206_13695.lebensztaynUtriaPoly_explicitRU_neg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Real Set Topology

namespace Papers.arxiv_2206_13695

/-! ### 1. Explicit rational root bounds (Lemma 4 / Appendix) -/

section ExplicitRootBounds

/-- Explicit rational lower bound
$r_L(d) = \frac{5 - 8d - 16d^2 + 64d^3}{12d - 20d^2 - 48d^3 + 128d^4}$
from Lemma 4. -/
def explicitRL (d : ℕ) : ℝ :=
  (5 - 8 * (d : ℝ) - 16 * (d : ℝ) ^ 2 + 64 * (d : ℝ) ^ 3) /
    (12 * (d : ℝ) - 20 * (d : ℝ) ^ 2 - 48 * (d : ℝ) ^ 3 + 128 * (d : ℝ) ^ 4)

/-- Definitional unfolding of `explicitRL`. -/
theorem explicitRL_def (d : ℕ) :
    explicitRL d =
      (5 - 8 * (d : ℝ) - 16 * (d : ℝ) ^ 2 + 64 * (d : ℝ) ^ 3) /
        (12 * (d : ℝ) - 20 * (d : ℝ) ^ 2 - 48 * (d : ℝ) ^ 3 + 128 * (d : ℝ) ^ 4) := rfl

private lemma explicitRL_den_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < 12 * (d : ℝ) - 20 * (d : ℝ) ^ 2 - 48 * (d : ℝ) ^ 3 + 128 * (d : ℝ) ^ 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  have hexp : 12 * ((k : ℝ) + 2) - 20 * ((k : ℝ) + 2) ^ 2 -
      48 * ((k : ℝ) + 2) ^ 3 + 128 * ((k : ℝ) + 2) ^ 4 =
      128 * (k : ℝ) ^ 4 + 976 * (k : ℝ) ^ 3 + 2764 * (k : ℝ) ^ 2 + 3452 * (k : ℝ) + 1608 := by ring
  rw [hexp]
  positivity

private lemma explicitRL_num_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < 5 - 8 * (d : ℝ) - 16 * (d : ℝ) ^ 2 + 64 * (d : ℝ) ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  have hexp : 5 - 8 * ((k : ℝ) + 2) - 16 * ((k : ℝ) + 2) ^ 2 + 64 * ((k : ℝ) + 2) ^ 3 =
      64 * (k : ℝ) ^ 3 + 368 * (k : ℝ) ^ 2 + 696 * (k : ℝ) + 437 := by ring
  rw [hexp]
  positivity

/-- For $d \ge 2$, `explicitRL d ∈ (0, 1 / d)`. -/
theorem explicitRL_mem_Ioo {d : ℕ} (hd : 2 ≤ d) :
    explicitRL d ∈ Ioo (0 : ℝ) (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hden := explicitRL_den_pos hd
  refine ⟨div_pos (explicitRL_num_pos hd) hden, ?_⟩
  rw [explicitRL_def, div_lt_div_iff₀ hden hd_pos]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  have hexp : 1 * (12 * ((k : ℝ) + 2) - 20 * ((k : ℝ) + 2) ^ 2 -
      48 * ((k : ℝ) + 2) ^ 3 + 128 * ((k : ℝ) + 2) ^ 4) -
      (5 - 8 * ((k : ℝ) + 2) - 16 * ((k : ℝ) + 2) ^ 2 + 64 * ((k : ℝ) + 2) ^ 3) * ((k : ℝ) + 2) =
      64 * (k : ℝ) ^ 4 + 480 * (k : ℝ) ^ 3 + 1332 * (k : ℝ) ^ 2 + 1623 * (k : ℝ) + 734 := by ring
  linarith [show 0 < 64 * (k : ℝ) ^ 4 + 480 * (k : ℝ) ^ 3 + 1332 * (k : ℝ) ^ 2 +
    1623 * (k : ℝ) + 734 by positivity]

/-- At `r = explicitRL d`, `polyL d (explicitRL d) > 0` for all $d \ge 2$ (two Newton-Raphson steps
from $0$ on the strictly convex decreasing polynomial $L$). -/
theorem polyL_explicitRL_pos {d : ℕ} (hd : 2 ≤ d) : 0 < polyL d (explicitRL d) := by
  have hden := explicitRL_den_pos hd
  have hden_ne : 12 * (d : ℝ) - 20 * (d : ℝ) ^ 2 - 48 * (d : ℝ) ^ 3 + 128 * (d : ℝ) ^ 4 ≠ 0 :=
    hden.ne'
  rw [polyL_def, explicitRL_def]
  set N : ℝ := 5 - 8 * (d : ℝ) - 16 * (d : ℝ) ^ 2 + 64 * (d : ℝ) ^ 3
  set D : ℝ := 12 * (d : ℝ) - 20 * (d : ℝ) ^ 2 - 48 * (d : ℝ) ^ 3 + 128 * (d : ℝ) ^ 4
  have hid : -(d : ℝ) ^ 3 * (N / D) ^ 6 + (d : ℝ) ^ 3 * (N / D) ^ 5 +
      (d : ℝ) ^ 2 * (N / D) ^ 3 - 2 * (d : ℝ) * (N / D) + 1 =
      (-(d : ℝ) ^ 3 * N ^ 6 + (d : ℝ) ^ 3 * N ^ 5 * D + (d : ℝ) ^ 2 * N ^ 3 * D ^ 3 -
        2 * (d : ℝ) * N * D ^ 5 + D ^ 6) / D ^ 6 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  rw [hid]
  refine div_pos ?_ (pow_pos hden 6)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [N, D]
  push_cast
  have hexp :
      -(((k : ℝ) + 2) ^ 3) *
          (5 - 8 * ((k : ℝ) + 2) - 16 * ((k : ℝ) + 2) ^ 2 + 64 * ((k : ℝ) + 2) ^ 3) ^ 6 +
      ((k : ℝ) + 2) ^ 3 *
          (5 - 8 * ((k : ℝ) + 2) - 16 * ((k : ℝ) + 2) ^ 2 + 64 * ((k : ℝ) + 2) ^ 3) ^ 5 *
        (12 * ((k : ℝ) + 2) - 20 * ((k : ℝ) + 2) ^ 2 - 48 * ((k : ℝ) + 2) ^ 3 +
          128 * ((k : ℝ) + 2) ^ 4) +
      ((k : ℝ) + 2) ^ 2 *
          (5 - 8 * ((k : ℝ) + 2) - 16 * ((k : ℝ) + 2) ^ 2 + 64 * ((k : ℝ) + 2) ^ 3) ^ 3 *
        (12 * ((k : ℝ) + 2) - 20 * ((k : ℝ) + 2) ^ 2 - 48 * ((k : ℝ) + 2) ^ 3 +
          128 * ((k : ℝ) + 2) ^ 4) ^ 3 -
      2 * ((k : ℝ) + 2) *
          (5 - 8 * ((k : ℝ) + 2) - 16 * ((k : ℝ) + 2) ^ 2 + 64 * ((k : ℝ) + 2) ^ 3) *
        (12 * ((k : ℝ) + 2) - 20 * ((k : ℝ) + 2) ^ 2 - 48 * ((k : ℝ) + 2) ^ 3 +
          128 * ((k : ℝ) + 2) ^ 4) ^ 5 +
      (12 * ((k : ℝ) + 2) - 20 * ((k : ℝ) + 2) ^ 2 - 48 * ((k : ℝ) + 2) ^ 3 +
        128 * ((k : ℝ) + 2) ^ 4) ^ 6 =
      32136238337975800 + (k : ℝ) * 352396010515638740 +
      (k : ℝ) ^ 2 * 1837233527356460458 + (k : ℝ) ^ 3 * 6056593959017543351 +
      (k : ℝ) ^ 4 * 14162904266039812676 + (k : ℝ) ^ 5 * 24980608508477561884 +
      (k : ℝ) ^ 6 * 34497245437190318384 + (k : ℝ) ^ 7 * 38213016969929255552 +
      (k : ℝ) ^ 8 * 34505146363134832064 + (k : ℝ) ^ 9 * 25668441607783763200 +
      (k : ℝ) ^ 10 * 15832700618039150592 + (k : ℝ) ^ 11 * 8122086336917166080 +
      (k : ℝ) ^ 12 * 3465101047689834496 + (k : ℝ) ^ 13 * 1225574905211387904 +
      (k : ℝ) ^ 14 * 357026017983528960 + (k : ℝ) ^ 15 * 84753111318528000 +
      (k : ℝ) ^ 16 * 16131108971216896 + (k : ℝ) ^ 17 * 2402524946497536 +
      (k : ℝ) ^ 18 * 269724164292608 + (k : ℝ) ^ 19 * 21463964844032 +
      (k : ℝ) ^ 20 * 1079110533120 + (k : ℝ) ^ 21 * 25769803776 := by ring
  rw [hexp]
  positivity

/-- **Lemma 4**:
for $d \ge 2$, `explicitRL d ≤ rL0` for the root `rL0 ∈ (0, 1/d)` of `polyL d`. -/
theorem explicitRL_le_root_polyL {d : ℕ} (hd : 2 ≤ d)
    {rL0 : ℝ} (hrL0 : rL0 ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hrootL : polyL d rL0 = 0) :
    explicitRL d ≤ rL0 := by
  have hrL_mem := explicitRL_mem_Ioo hd
  have hpos := polyL_explicitRL_pos hd
  by_contra hlt
  push Not at hlt
  have hgt := strictAntiOn_polyL hd ⟨hrL0.1.le, hrL0.2.le⟩ ⟨hrL_mem.1.le, hrL_mem.2.le⟩ hlt
  linarith

/-- **Lemma 4**:
for $d \ge 2$, `rU0 ≤ explicitRU d` for the root `rU0 ∈ (0, 1/d)` of `polyU d`. -/
theorem root_polyU_le_explicitRU {d : ℕ} (hd : 2 ≤ d)
    {rU0 : ℝ} (hrU0 : rU0 ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hrootU : polyU d rU0 = 0) :
    rU0 ≤ explicitRU d := by
  by_contra hlt
  push Not at hlt
  have hneg_rU0 := polyU_neg_of_mem_Icc_explicitRU hd ⟨hlt.le, hrU0.2.le⟩
  linarith

end ExplicitRootBounds

/-! ### 2. Explicit Theorem 1 bounds and literature comparisons -/

section TheoremOneExpressions

/-- Explicit lower bound $\frac{2(d+1)}{\sqrt{4d^2+4d-3}+2d+1}$
from Theorem 1. -/
def theoremLowerBound (d : ℕ) : ℝ :=
  2 * ((d : ℝ) + 1) / (Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1)

/-- Definitional unfolding of `theoremLowerBound`. -/
theorem theoremLowerBound_def (d : ℕ) :
    theoremLowerBound d =
      2 * ((d : ℝ) + 1) / (Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1) := rfl

/-- Explicit upper bound
$\frac{(d+1)(2 - \frac{1}{14d^2} - 4d)(5d - 8d^2)}{(5d - 8d^2)^2 + d(2 - \frac{1}{14d^2} - 4d)^2}$
from Theorem 1. -/
def theoremUpperBound (d : ℕ) : ℝ :=
  ((d : ℝ) + 1) * (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) * (5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) /
    ((5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) ^ 2 +
      (d : ℝ) * (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) ^ 2)

/-- Definitional unfolding of `theoremUpperBound`. -/
theorem theoremUpperBound_def (d : ℕ) :
    theoremUpperBound d =
      ((d : ℝ) + 1) * (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) * (5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) /
        ((5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) ^ 2 +
          (d : ℝ) * (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) ^ 2) := rfl

/-- Exact algebraic identity `paramP d (explicitRU d) = theoremUpperBound d` for $d \ge 2$
(connecting Display (7)  to Display (2) ). -/
theorem paramP_explicitRU_eq_theoremUpperBound {d : ℕ} (hd : 2 ≤ d) :
    paramP d (explicitRU d) = theoremUpperBound d := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h58 : 5 * (d : ℝ) - 8 * (d : ℝ) ^ 2 ≠ 0 := by nlinarith
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  rw [paramP_def, explicitRU_def, theoremUpperBound_def]
  set A : ℝ := 2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)
  set B : ℝ := 5 * (d : ℝ) - 8 * (d : ℝ) ^ 2
  have hden : B ^ 2 + (d : ℝ) * A ^ 2 ≠ 0 := by
    have : 0 < B ^ 2 := sq_pos_of_ne_zero h58
    have : 0 ≤ (d : ℝ) * A ^ 2 := by positivity
    linarith
  rw [div_pow]
  field_simp

/-- Strict improvement over the Alves–Machado–Popov (2002) lower bound $\frac{d+1}{2d+1}$ for all
$d \ge 2$. -/
theorem alvesLowerBound_lt_theoremLowerBound {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) + 1) / (2 * (d : ℝ) + 1) < theoremLowerBound d := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdisc_nn : 0 ≤ 4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3 := by nlinarith
  have hsqrt_lt : Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) < 2 * (d : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hden1 : 0 < 2 * (d : ℝ) + 1 := by linarith
  have hden2 : 0 < Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1 := by
    linarith [Real.sqrt_nonneg (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3)]
  rw [theoremLowerBound_def, div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- Strict improvement over the Lebensztayn–Machado–Popov (2005) upper bound $\frac{d+1}{2d}$ for
all $d \ge 2$ (Section 1). -/
theorem theoremUpperBound_lt_lmpUpperBound {d : ℕ} (hd : 2 ≤ d) :
    theoremUpperBound d < ((d : ℝ) + 1) / (2 * (d : ℝ)) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h85_pos : 0 < 8 * (d : ℝ) - 5 := by linarith
  rw [← paramP_explicitRU_eq_theoremUpperBound hd, paramP_def, explicitRU_eq_pos_div hd]
  set N : ℝ := 56 * (d : ℝ) ^ 3 - 28 * (d : ℝ) ^ 2 + 1
  set D : ℝ := 14 * (d : ℝ) ^ 3 * (8 * (d : ℝ) - 5)
  have hD_pos : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hden1 : 0 < 1 + (d : ℝ) * (N / D) ^ 2 := by positivity
  have hden2 : 0 < 2 * (d : ℝ) := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  have hrew :
      ((d : ℝ) + 1) * (N / D) * (2 * (d : ℝ)) < ((d : ℝ) + 1) * (1 + (d : ℝ) * (N / D) ^ 2) ↔
      ((d : ℝ) + 1) * (2 * (d : ℝ)) * N * D / D ^ 2 <
        ((d : ℝ) + 1) * (D ^ 2 + (d : ℝ) * N ^ 2) / D ^ 2 := by
    field_simp
  rw [hrew, div_lt_div_iff_of_pos_right (pow_pos hD_pos 2)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  suffices hnum :
      2 * ((k : ℝ) + 2 + 1) * D ^ 2 + 2 * ((k : ℝ) + 2) * ((k : ℝ) + 2 + 1) * N ^ 2 -
        4 * ((k : ℝ) + 2) * ((k : ℝ) + 2 + 1) * N * D > 0 by
    ring_nf at hnum ⊢
    linarith
  simp only [N, D]
  push_cast
  have hexp :
      2 * ((k : ℝ) + 2 + 1) * (14 * ((k : ℝ) + 2) ^ 3 * (8 * ((k : ℝ) + 2) - 5)) ^ 2 +
      2 * ((k : ℝ) + 2) * ((k : ℝ) + 2 + 1) *
        (56 * ((k : ℝ) + 2) ^ 3 - 28 * ((k : ℝ) + 2) ^ 2 + 1) ^ 2 -
      4 * ((k : ℝ) + 2) * ((k : ℝ) + 2 + 1) *
        (56 * ((k : ℝ) + 2) ^ 3 - 28 * ((k : ℝ) + 2) ^ 2 + 1) *
        (14 * ((k : ℝ) + 2) ^ 3 * (8 * ((k : ℝ) + 2) - 5)) =
      505356 + (k : ℝ) * 2212682 + (k : ℝ) ^ 2 * 4202018 + (k : ℝ) ^ 3 * 4518416 +
      (k : ℝ) ^ 4 * 3008152 + (k : ℝ) ^ 5 * 1269464 + (k : ℝ) ^ 6 * 331576 +
      (k : ℝ) ^ 7 * 49000 + (k : ℝ) ^ 8 * 3136 := by ring
  rw [hexp]
  positivity

/-- Non-vacuity and strict separation `theoremLowerBound d < theoremUpperBound d` for all
$d \ge 2$. -/
theorem theoremLowerBound_lt_theoremUpperBound {d : ℕ} (hd : 2 ≤ d) :
    theoremLowerBound d < theoremUpperBound d := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdisc_nn : 0 ≤ 4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3 := by nlinarith
  have hsqrt_gt : 2 * (d : ℝ) + 1 / 2 < Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  have hlow_lt : theoremLowerBound d < 2 * ((d : ℝ) + 1) / (4 * (d : ℝ) + 3 / 2) := by
    rw [theoremLowerBound_def]
    exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  have hmid_lt : 2 * ((d : ℝ) + 1) / (4 * (d : ℝ) + 3 / 2) < theoremUpperBound d := by
    rw [← paramP_explicitRU_eq_theoremUpperBound hd, paramP_def, explicitRU_eq_pos_div hd]
    have h85_pos : 0 < 8 * (d : ℝ) - 5 := by linarith
    set N : ℝ := 56 * (d : ℝ) ^ 3 - 28 * (d : ℝ) ^ 2 + 1
    set D : ℝ := 14 * (d : ℝ) ^ 3 * (8 * (d : ℝ) - 5)
    have hD_pos : 0 < D := by positivity
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hden1 : 0 < 4 * (d : ℝ) + 3 / 2 := by linarith
    have hden2 : 0 < 1 + (d : ℝ) * (N / D) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hrew : 2 * ((d : ℝ) + 1) * (1 + (d : ℝ) * (N / D) ^ 2) <
          ((d : ℝ) + 1) * (N / D) * (4 * (d : ℝ) + 3 / 2) ↔
        2 * ((d : ℝ) + 1) * (D ^ 2 + (d : ℝ) * N ^ 2) / D ^ 2 <
          ((d : ℝ) + 1) * N * D * (4 * (d : ℝ) + 3 / 2) / D ^ 2 := by
      field_simp
    rw [hrew, div_lt_div_iff_of_pos_right (pow_pos hD_pos 2)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    suffices hnum :
        ((k : ℝ) + 2 + 1) * N * D * (4 * ((k : ℝ) + 2) + 3 / 2) -
          2 * ((k : ℝ) + 2 + 1) * (D ^ 2 + ((k : ℝ) + 2) * N ^ 2) > 0 by
      linarith
    simp only [N, D]
    push_cast
    have hexp :
        ((k : ℝ) + 2 + 1) * (56 * ((k : ℝ) + 2) ^ 3 - 28 * ((k : ℝ) + 2) ^ 2 + 1) *
          (14 * ((k : ℝ) + 2) ^ 3 * (8 * ((k : ℝ) + 2) - 5)) * (4 * ((k : ℝ) + 2) + 3 / 2) -
        2 * ((k : ℝ) + 2 + 1) * ((14 * ((k : ℝ) + 2) ^ 3 * (8 * ((k : ℝ) + 2) - 5)) ^ 2 +
          ((k : ℝ) + 2) * (56 * ((k : ℝ) + 2) ^ 3 - 28 * ((k : ℝ) + 2) ^ 2 + 1) ^ 2) =
        1362972 + (k : ℝ) * 5676010 + (k : ℝ) ^ 2 * 10281808 + (k : ℝ) ^ 3 * 10583839 +
        (k : ℝ) ^ 4 * 6772031 + (k : ℝ) ^ 5 * 2757916 + (k : ℝ) ^ 6 * 698012 +
        (k : ℝ) ^ 7 * 100352 + (k : ℝ) ^ 8 * 6272 := by ring
    rw [hexp]
    positivity
  exact hlow_lt.trans hmid_lt

/-- The Lebensztayn–Utria (2019) comparison polynomial
$\bar{U}(r) = d r^4 - d(d+1) r^3 + 2dr - 1$ from Subsection 4.2. -/
def lebensztaynUtriaPoly (d : ℕ) (r : ℝ) : ℝ :=
  (d : ℝ) * r ^ 4 - (d : ℝ) * ((d : ℝ) + 1) * r ^ 3 + 2 * (d : ℝ) * r - 1

/-- Definitional unfolding of `lebensztaynUtriaPoly`. -/
theorem lebensztaynUtriaPoly_def (d : ℕ) (r : ℝ) :
    lebensztaynUtriaPoly d r =
      (d : ℝ) * r ^ 4 - (d : ℝ) * ((d : ℝ) + 1) * r ^ 3 + 2 * (d : ℝ) * r - 1 := rfl

/-- `lebensztaynUtriaPoly d` is strictly increasing on $[0, 1/d]$ for all $d \ge 2$
(Subsection 4.2). -/
theorem strictMonoOn_lebensztaynUtriaPoly {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (lebensztaynUtriaPoly d) (Icc (0 : ℝ) (1 / (d : ℝ))) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdr2 : (d : ℝ) * r₂ ≤ 1 := (le_div_iff₀' hd_pos).mp hr₂.2
  have hfac : lebensztaynUtriaPoly d r₂ - lebensztaynUtriaPoly d r₁ =
      (r₂ - r₁) * (d : ℝ) *
        (2 - ((d : ℝ) + 1) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) +
          (r₂ ^ 3 + r₂ ^ 2 * r₁ + r₂ * r₁ ^ 2 + r₁ ^ 3)) := by
    rw [lebensztaynUtriaPoly_def, lebensztaynUtriaPoly_def]; ring
  have hsum2 : r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 < 3 * r₂ ^ 2 := by
    have : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.1]
    have : r₂ * r₁ ≤ r₂ ^ 2 := by nlinarith [hr₁.1]
    linarith
  have hd2_r2 : (d : ℝ) ^ 2 * r₂ ^ 2 ≤ 1 := by
    have : ((d : ℝ) * r₂) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hd_pos.le hr₂.1]
    linarith [show (d : ℝ) ^ 2 * r₂ ^ 2 = ((d : ℝ) * r₂) ^ 2 by ring]
  have hr1_nn : 0 ≤ r₁ := hr₁.1
  have hr2_nn : 0 ≤ r₂ := hr₂.1
  have hcub_nn : 0 ≤ r₂ ^ 3 + r₂ ^ 2 * r₁ + r₂ * r₁ ^ 2 + r₁ ^ 3 := by positivity
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [← sub_pos, hfac]
    push_cast at hdr2 ⊢
    have hr2_le : r₂ ≤ 1 / 2 := by linarith
    have hr1_lt : r₁ < 1 / 2 := hlt.trans_le hr2_le
    have hid2 : 2 / 3 - 3 * r₂ ^ 2 + r₂ ^ 3 =
        1 / 24 + (1 / 2 - r₂) * (5 / 4 + 5 / 2 * r₂ - r₂ ^ 2) := by ring
    have hid1 : 2 / 3 - 3 * r₁ ^ 2 + r₁ ^ 3 =
        1 / 24 + (1 / 2 - r₁) * (5 / 4 + 5 / 2 * r₁ - r₁ ^ 2) := by ring
    have hrem2 : 0 ≤ (1 / 2 - r₂) * (5 / 4 + 5 / 2 * r₂ - r₂ ^ 2) := by
      have : r₂ ^ 2 ≤ 1 / 4 := by nlinarith
      exact mul_nonneg (by linarith) (by linarith)
    have hrem1 : 0 < (1 / 2 - r₁) * (5 / 4 + 5 / 2 * r₁ - r₁ ^ 2) := by
      have : r₁ ^ 2 ≤ 1 / 4 := by nlinarith
      exact mul_pos (by linarith) (by linarith)
    have hr2r1 : r₂ * r₁ ≤ 1 / 4 := by nlinarith
    have hmid_nn : 0 ≤ r₂ ^ 2 * r₁ + r₂ * r₁ ^ 2 := by positivity
    have hpos_fac : 0 < 2 - ((2 : ℝ) + 1) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) +
        (r₂ ^ 3 + r₂ ^ 2 * r₁ + r₂ * r₁ ^ 2 + r₁ ^ 3) := by
      linarith only [hid2, hid1, hrem2, hrem1, hr2r1, hmid_nn]
    exact mul_pos (mul_pos (sub_pos.mpr hlt) (by norm_num)) hpos_fac
  · rw [← sub_pos, hfac]
    have hd3_real : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hquad_lt2 : ((d : ℝ) + 1) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) < 4 / 3 := by
      have h1 : ((d : ℝ) + 1) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) < 3 * (((d : ℝ) + 1) * r₂ ^ 2) := by
        nlinarith
      have hcoeff : 9 * ((d : ℝ) + 1) ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
      have h2 : (9 * (d : ℝ) ^ 2) * (((d : ℝ) + 1) * r₂ ^ 2) ≤ (9 * (d : ℝ) ^ 2) * (4 / 9) := by
        have : (9 * (d : ℝ) ^ 2) * (((d : ℝ) + 1) * r₂ ^ 2) =
            (9 * ((d : ℝ) + 1)) * ((d : ℝ) ^ 2 * r₂ ^ 2) := by ring
        nlinarith [sq_nonneg r₂]
      have h3 : ((d : ℝ) + 1) * r₂ ^ 2 ≤ 4 / 9 :=
        le_of_mul_le_mul_left h2 (by positivity)
      linarith
    exact mul_pos (mul_pos (sub_pos.mpr hlt) hd_pos) (by linarith)

/-- At `r = explicitRU d`, `lebensztaynUtriaPoly d (explicitRU d) < 0` for all $d \ge 2$, proving
that `explicitRU d` is strictly smaller than the Lebensztayn–Utria (2019) root bound
(Subsection 4.2). -/
theorem lebensztaynUtriaPoly_explicitRU_neg {d : ℕ} (hd : 2 ≤ d) :
    lebensztaynUtriaPoly d (explicitRU d) < 0 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have h85_pos : 0 < 8 * (d : ℝ) - 5 := by linarith
  rw [lebensztaynUtriaPoly_def, explicitRU_eq_pos_div hd]
  set N : ℝ := 56 * (d : ℝ) ^ 3 - 28 * (d : ℝ) ^ 2 + 1
  set D : ℝ := 14 * (d : ℝ) ^ 3 * (8 * (d : ℝ) - 5)
  have hD_pos : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hid : (d : ℝ) * (N / D) ^ 4 - (d : ℝ) * ((d : ℝ) + 1) * (N / D) ^ 3 +
      2 * (d : ℝ) * (N / D) - 1 =
      ((d : ℝ) * N ^ 4 - (d : ℝ) * ((d : ℝ) + 1) * N ^ 3 * D +
        2 * (d : ℝ) * N * D ^ 3 - D ^ 4) / D ^ 4 := by
    rw [div_pow, div_pow]
    field_simp
  rw [hid]
  refine div_neg_of_neg_of_pos ?_ (pow_pos hD_pos 4)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [N, D]
  push_cast
  have hexp :
      ((k : ℝ) + 2) * (56 * ((k : ℝ) + 2) ^ 3 - 28 * ((k : ℝ) + 2) ^ 2 + 1) ^ 4 -
      ((k : ℝ) + 2) * (((k : ℝ) + 2) + 1) *
        (56 * ((k : ℝ) + 2) ^ 3 - 28 * ((k : ℝ) + 2) ^ 2 + 1) ^ 3 *
        (14 * ((k : ℝ) + 2) ^ 3 * (8 * ((k : ℝ) + 2) - 5)) +
      2 * ((k : ℝ) + 2) * (56 * ((k : ℝ) + 2) ^ 3 - 28 * ((k : ℝ) + 2) ^ 2 + 1) *
        (14 * ((k : ℝ) + 2) ^ 3 * (8 * ((k : ℝ) + 2) - 5)) ^ 3 -
      (14 * ((k : ℝ) + 2) ^ 3 * (8 * ((k : ℝ) + 2) - 5)) ^ 4 =
      -(40201091166 + (k : ℝ) * 324604943263 + (k : ℝ) ^ 2 * 1214222187696 +
        (k : ℝ) ^ 3 * 2788806100304 + (k : ℝ) ^ 4 * 4393723503582 +
        (k : ℝ) ^ 5 * 5022948347466 + (k : ℝ) ^ 6 * 4296897988824 +
        (k : ℝ) ^ 7 * 2794204315336 + (k : ℝ) ^ 8 * 1387978461744 +
        (k : ℝ) ^ 9 * 524100671136 + (k : ℝ) ^ 10 * 148087385264 +
        (k : ℝ) ^ 11 * 30362250240 + (k : ℝ) ^ 12 * 4270163408 +
        (k : ℝ) ^ 13 * 368749696 + (k : ℝ) ^ 14 * 14751744) := by ring
  rw [hexp]
  linarith [show 0 < 40201091166 + (k : ℝ) * 324604943263 + (k : ℝ) ^ 2 * 1214222187696 +
    (k : ℝ) ^ 3 * 2788806100304 + (k : ℝ) ^ 4 * 4393723503582 +
    (k : ℝ) ^ 5 * 5022948347466 + (k : ℝ) ^ 6 * 4296897988824 +
    (k : ℝ) ^ 7 * 2794204315336 + (k : ℝ) ^ 8 * 1387978461744 +
    (k : ℝ) ^ 9 * 524100671136 + (k : ℝ) ^ 10 * 148087385264 +
    (k : ℝ) ^ 11 * 30362250240 + (k : ℝ) ^ 12 * 4270163408 +
    (k : ℝ) ^ 13 * 368749696 + (k : ℝ) ^ 14 * 14751744 by positivity]

end TheoremOneExpressions
end Papers.arxiv_2206_13695
