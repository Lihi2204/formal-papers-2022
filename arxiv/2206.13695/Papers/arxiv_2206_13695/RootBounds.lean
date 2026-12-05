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

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Root Bounds and Polynomial Approximations for the Oriented Frog Model

This module formalizes the analytic and algebraic ingredients of Subsections 3.2 and 3.3 of Sandro
Gallo and Caio Pena, *Critical Parameter of the Frog Model on Homogeneous Trees with Geometric
Lifetime* (`arXiv:2206.13695`):

1. **Parameter bijection**: the strictly increasing homeomorphism
   $r(p, d) = \frac{2p}{d + 1 + \sqrt{(d+1)^2 - 4dp^2}}$ between $p \in [0, 1]$ and
   $r \in [0, 1/d]$ with inverse $p(r, d) = \frac{(d+1)r}{1 + dr^2}$ ($d \ge 2$).
2. **Renewal power series**: continuity, strict monotonicity, and boundary values on $[0, 1/d]$ of
   $F_d(r) = \sum_{k \ge 1} d^k r^k \prod_{i=1}^{k-1}(1 - r^i)$.
3. **Polynomial root sandwiching**: the finite-product inequalities
   $1 - r - r^2 < 1 - r - r^2 + r^k \le \prod_{i=1}^{k-1}(1 - r^i) \le (1 - r)(1 - r^2)$
   ($k \ge 3$), the bounding polynomials $L(r) = -d^3 r^6 + d^3 r^5 + d^2 r^3 - 2dr + 1$ and
   $U(r) = d^3 r^5 + d^2 r^3 - 2dr + 1$, uniqueness of their roots $\underline{r}(d),
   \overline{r}(d) \in (0, 1/d)$, and the sandwiching inequality $\underline{r}(d) \le r \le
   \overline{r}(d)$ whenever $F_d(r) = 1$.

## Main declarations

- `Papers.arxiv_2206_13695.paramR`, `Papers.arxiv_2206_13695.paramP`: parameter bijection
  between $p \in [0, 1]$ and $r \in [0, 1/d]$.
- `Papers.arxiv_2206_13695.graalTerm`, `Papers.arxiv_2206_13695.graalSeries`: power series
  characterizing the critical parameter of the oriented frog model.
- `Papers.arxiv_2206_13695.polyL`, `Papers.arxiv_2206_13695.polyU`,
  `Papers.arxiv_2206_13695.existsUnique_root_polyL`,
  `Papers.arxiv_2206_13695.existsUnique_root_polyU`,
  `Papers.arxiv_2206_13695.root_polyL_le_of_graalSeries_eq_one`,
  `Papers.arxiv_2206_13695.le_root_polyU_of_graalSeries_eq_one`: polynomial root sandwiching.

## Source correspondence

`arxiv.tex`:
-  (Subsection 3.2) and  (Subsection 3.3):
  `Papers.arxiv_2206_13695.paramR`, `Papers.arxiv_2206_13695.paramP`,
  `Papers.arxiv_2206_13695.paramP_paramR`, `Papers.arxiv_2206_13695.paramR_paramP`.
-  (Subsection 3.2):
  `Papers.arxiv_2206_13695.graalTerm`, `Papers.arxiv_2206_13695.graalSeries`.
-  and
   (Subsection 3.3): `Papers.arxiv_2206_13695.polyL`,
  `Papers.arxiv_2206_13695.polyU`, `Papers.arxiv_2206_13695.existsUnique_root_polyL`,
  `Papers.arxiv_2206_13695.existsUnique_root_polyU`,
  `Papers.arxiv_2206_13695.root_polyL_le_of_graalSeries_eq_one`,
  `Papers.arxiv_2206_13695.le_root_polyU_of_graalSeries_eq_one`.
-  and Section 5
  Appendix: `Papers.arxiv_2206_13695.explicitRL`, `Papers.arxiv_2206_13695.explicitRU`,
  `Papers.arxiv_2206_13695.explicitRL_le_root_polyL`,
  `Papers.arxiv_2206_13695.root_polyU_le_explicitRU`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Real Set Topology

namespace Papers.arxiv_2206_13695

/-! ### 1. Parameter bijection between $p \in [0, 1]$ and $r \in [0, 1/d]$ -/

section ParameterBijection

/-- The single-step neighbor hitting probability $r(p, d)$ on the $(d+1)$-regular tree
$\mathbb{T}_d$, written in rationalized form $\frac{2p}{d + 1 + \sqrt{(d+1)^2 - 4dp^2}}$ so it
extends continuously to $p = 0$. -/
def paramR (d : ℕ) (p : ℝ) : ℝ :=
  2 * p / ((d : ℝ) + 1 + Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2))

/-- Definitional unfolding of `paramR`. -/
theorem paramR_def (d : ℕ) (p : ℝ) :
    paramR d p = 2 * p / ((d : ℝ) + 1 + Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2)) :=
  rfl

/-- At $p = 0$, `paramR d 0 = 0`. -/
@[simp, grind =]
theorem paramR_zero (d : ℕ) : paramR d 0 = 0 := by
  simp [paramR_def]

/-- The inverse parameter map $p(r, d) = \frac{(d+1)r}{1 + dr^2}$ sending $r \in [0, 1/d]$ to
$p \in [0, 1]$. -/
def paramP (d : ℕ) (r : ℝ) : ℝ :=
  ((d : ℝ) + 1) * r / (1 + (d : ℝ) * r ^ 2)

/-- Definitional unfolding of `paramP`. -/
theorem paramP_def (d : ℕ) (r : ℝ) :
    paramP d r = ((d : ℝ) + 1) * r / (1 + (d : ℝ) * r ^ 2) := rfl

/-- At $r = 0$, `paramP d 0 = 0`. -/
@[simp, grind =]
theorem paramP_zero (d : ℕ) : paramP d 0 = 0 := by
  simp [paramP_def]

private lemma disc_ge_sq_sub_one {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ((d : ℝ) - 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
  nlinarith

private lemma disc_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < ((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2 := by
  have hd_sub : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : (1 : ℝ) ≤ ((d : ℝ) - 1) ^ 2 := by nlinarith
  linarith [disc_ge_sq_sub_one hd hp]

private lemma sqrt_disc_ge_sub_one {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (d : ℝ) - 1 ≤ Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2) := by
  have hd_sub : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact Real.le_sqrt_of_sq_le (disc_ge_sq_sub_one hd hp)

private lemma paramR_denom_pos {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    0 < (d : ℝ) + 1 + Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  linarith [Real.sqrt_nonneg (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2)]

/-- For $p \in (0, 1]$ and $d \ge 2$, `paramR d p` agrees with the un-rationalized quadratic root
formula $\frac{d + 1 - \sqrt{(d+1)^2 - 4dp^2}}{2dp}$. -/
theorem paramR_eq_sub_sqrt {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    paramR d p =
      ((d : ℝ) + 1 - Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2)) / (2 * (d : ℝ) * p) := by
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdisc := (disc_pos hd hp).le
  have hden1 : (d : ℝ) + 1 + Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2) ≠ 0 :=
    (paramR_denom_pos hd p).ne'
  have hden2 : 2 * (d : ℝ) * p ≠ 0 := by positivity
  rw [paramR_def, div_eq_div_iff hden1 hden2]
  have hsq : Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2) ^ 2 =
      ((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2 := Real.sq_sqrt hdisc
  linear_combination hsq

/-- For $d \ge 2$, `paramR d` maps $[0, 1]$ into $[0, 1/d]$. -/
theorem mapsTo_paramR {d : ℕ} (hd : 2 ≤ d) :
    MapsTo (paramR d) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) (1 / (d : ℝ))) := by
  intro p hp
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hden_pos := paramR_denom_pos hd p
  have hsqrt_ge := sqrt_disc_ge_sub_one hd hp
  refine ⟨div_nonneg (by linarith [hp.1]) hden_pos.le, ?_⟩
  rw [paramR_def, div_le_div_iff₀ hden_pos hd_pos]
  nlinarith [hp.1, hp.2]

/-- At $p = 1$, `paramR d 1 = 1 / d` for $d \ge 2$. -/
@[simp]
theorem paramR_one {d : ℕ} (hd : 2 ≤ d) : paramR d 1 = 1 / (d : ℝ) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdisc : ((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * 1 ^ 2 = ((d : ℝ) - 1) ^ 2 := by ring
  rw [paramR_def, hdisc, Real.sqrt_sq (by linarith)]
  have hden : (d : ℝ) + 1 + ((d : ℝ) - 1) = 2 * d := by ring
  rw [hden]
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  field_simp

/-- At $r = 1 / d$, `paramP d (1 / d) = 1` for $d \ge 2$. -/
theorem paramP_inv_d {d : ℕ} (hd : 2 ≤ d) : paramP d (1 / (d : ℝ)) = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [paramP_def]
  field_simp

/-- At $r = d^{-1}$, `paramP d (d⁻¹) = 1` for $d \ge 2$. -/
@[simp]
theorem paramP_inv {d : ℕ} (hd : 2 ≤ d) : paramP d (d : ℝ)⁻¹ = 1 := by
  simpa only [one_div] using paramP_inv_d hd

/-- For $d \ge 2$, `paramP d` maps $[0, 1/d]$ into $[0, 1]$. -/
theorem mapsTo_paramP {d : ℕ} (hd : 2 ≤ d) :
    MapsTo (paramP d) (Icc (0 : ℝ) (1 / (d : ℝ))) (Icc (0 : ℝ) 1) := by
  intro r hr
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hr0 : 0 ≤ r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)
  have hden_pos : 0 < 1 + (d : ℝ) * r ^ 2 := by positivity
  refine ⟨div_nonneg (by positivity) hden_pos.le, ?_⟩
  rw [paramP_def, div_le_one hden_pos]
  have hdr_le : (d : ℝ) * r ≤ 1 := (le_div_iff₀' hd_pos).mp hr.2
  nlinarith

/-- Quadratic equation satisfied by $r = \mathrm{paramR}\,d\,p$: $d p r^2 - (d+1) r + p = 0$. -/
theorem paramR_quad_eq {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (d : ℝ) * p * (paramR d p) ^ 2 - ((d : ℝ) + 1) * paramR d p + p = 0 := by
  rw [paramR_def]
  set S : ℝ := Real.sqrt (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2)
  have hden_ne : (d : ℝ) + 1 + S ≠ 0 := (paramR_denom_pos hd p).ne'
  have hsq : S ^ 2 = ((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2 := Real.sq_sqrt (disc_pos hd hp).le
  field_simp
  have hid : p * (2 * ((d : ℝ) * p ^ 2 * 2 - ((d : ℝ) + 1) * ((d : ℝ) + 1 + S)) +
      ((d : ℝ) + 1 + S) ^ 2) =
      p * (S ^ 2 - (((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * p ^ 2)) := by ring
  rw [hid, hsq]
  ring

/-- Right inverse identity `paramP d (paramR d p) = p` for $p \in [0, 1]$ and $d \ge 2$. -/
theorem paramP_paramR {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    paramP d (paramR d p) = p := by
  have hr_nn : 0 ≤ paramR d p := (mapsTo_paramR hd hp).1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hden_ne : 1 + (d : ℝ) * (paramR d p) ^ 2 ≠ 0 := by positivity
  rw [paramP_def, div_eq_iff hden_ne]
  linear_combination -paramR_quad_eq hd hp

/-- Left inverse identity `paramR d (paramP d r) = r` for $r \in [0, 1/d]$ and $d \ge 2$. -/
theorem paramR_paramP {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / (d : ℝ))) :
    paramR d (paramP d r) = r := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr_le : (d : ℝ) * r ≤ 1 := (le_div_iff₀' hd_pos).mp hr.2
  have hden_pos : 0 < 1 + (d : ℝ) * r ^ 2 := by positivity
  have hden_ne : 1 + (d : ℝ) * r ^ 2 ≠ 0 := hden_pos.ne'
  have hdisc_id : ((d : ℝ) + 1) ^ 2 - 4 * (d : ℝ) * (paramP d r) ^ 2 =
      (((d : ℝ) + 1) * (1 - (d : ℝ) * r ^ 2) / (1 + (d : ℝ) * r ^ 2)) ^ 2 := by
    rw [paramP_def]
    field_simp
    ring
  have hnonneg : 0 ≤ ((d : ℝ) + 1) * (1 - (d : ℝ) * r ^ 2) / (1 + (d : ℝ) * r ^ 2) := by
    refine div_nonneg (mul_nonneg (by positivity) ?_) hden_pos.le
    have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [hr.1]
  rw [paramR_def, hdisc_id, Real.sqrt_sq hnonneg, paramP_def]
  field_simp
  ring

/-- `paramP d` is strictly increasing on $[0, 1/d]$ for $d \ge 2$. -/
theorem strictMonoOn_paramP {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (paramP d) (Icc (0 : ℝ) (1 / (d : ℝ))) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden1 : 0 < 1 + (d : ℝ) * r₁ ^ 2 := by positivity
  have hden2 : 0 < 1 + (d : ℝ) * r₂ ^ 2 := by positivity
  rw [paramP_def, paramP_def, div_lt_div_iff₀ hden1 hden2]
  have hdr1 : (d : ℝ) * r₁ ≤ 1 := (le_div_iff₀' hd_pos).mp hr₁.2
  have hdr2 : (d : ℝ) * r₂ ≤ 1 := (le_div_iff₀' hd_pos).mp hr₂.2
  have hprod_lt : (d : ℝ) * r₁ * r₂ < 1 := by
    have : (d : ℝ) * r₁ * r₂ ≤ 1 * r₂ := mul_le_mul_of_nonneg_right hdr1 hr₂.1
    nlinarith
  have hdiff : ((d : ℝ) + 1) * r₂ * (1 + (d : ℝ) * r₁ ^ 2) -
      ((d : ℝ) + 1) * r₁ * (1 + (d : ℝ) * r₂ ^ 2) =
      ((d : ℝ) + 1) * (r₂ - r₁) * (1 - (d : ℝ) * r₁ * r₂) := by ring
  linarith [show 0 < ((d : ℝ) + 1) * (r₂ - r₁) * (1 - (d : ℝ) * r₁ * r₂) by
    exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hlt)) (sub_pos.mpr hprod_lt)]

/-- `paramR d` is strictly increasing on $[0, 1]$ for $d \ge 2$. -/
theorem strictMonoOn_paramR {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (paramR d) (Icc (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  by_contra hle
  push Not at hle
  have h1 := mapsTo_paramR hd hp₁
  have h2 := mapsTo_paramR hd hp₂
  have hp_le : paramP d (paramR d p₂) ≤ paramP d (paramR d p₁) :=
    (strictMonoOn_paramP hd).monotoneOn h2 h1 hle
  rw [paramP_paramR hd hp₂, paramP_paramR hd hp₁] at hp_le
  linarith

/-- Continuity of `paramP d` on $[0, 1/d]$. -/
theorem continuousOn_paramP {d : ℕ} :
    ContinuousOn (paramP d) (Icc (0 : ℝ) (1 / (d : ℝ))) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r _ ↦ ?_
  positivity

/-- Continuity of `paramR d` on $[0, 1]$ for $d \ge 2$. -/
theorem continuousOn_paramR {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (paramR d) (Icc (0 : ℝ) 1) := by
  refine ContinuousOn.div (by fun_prop)
    (continuousOn_const.add (ContinuousOn.sqrt (by fun_prop))) fun p _ ↦ ?_
  exact (paramR_denom_pos hd p).ne'

end ParameterBijection

/-! ### 2. The power series $F_d(r)$ characterizing $\hat{p}_c(d)$ -/

section GraalSeries

/-- The $k$-th term ($k \ge 0$, corresponding to index $k + 1 \ge 1$) of the renewal power series
$F_d(r) = \sum_{k \ge 1} d^k r^k \prod_{i=1}^{k-1}(1 - r^i)$. -/
def graalTerm (d : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  (d : ℝ) ^ (k + 1) * r ^ (k + 1) * ∏ i ∈ Ico 1 (k + 1), (1 - r ^ i)

/-- Definitional unfolding of `graalTerm`. -/
theorem graalTerm_def (d : ℕ) (r : ℝ) (k : ℕ) :
    graalTerm d r k = (d : ℝ) ^ (k + 1) * r ^ (k + 1) * ∏ i ∈ Ico 1 (k + 1), (1 - r ^ i) :=
  rfl

/-- Evaluation of `graalTerm` at $k = 0$ (index $1$): $dr$. -/
@[simp, grind =]
theorem graalTerm_zero (d : ℕ) (r : ℝ) : graalTerm d r 0 = (d : ℝ) * r := by
  simp [graalTerm_def]

/-- Evaluation of `graalTerm` at $k = 1$ (index $2$): $d^2 r^2 (1 - r)$. -/
@[simp, grind =]
theorem graalTerm_one (d : ℕ) (r : ℝ) :
    graalTerm d r 1 = (d : ℝ) ^ 2 * r ^ 2 * (1 - r) := by
  simp [graalTerm_def]

/-- Evaluation of `graalTerm` at $k = 2$ (index $3$): $d^3 r^3 (1 - r)(1 - r^2)$. -/
@[simp, grind =]
theorem graalTerm_two (d : ℕ) (r : ℝ) :
    graalTerm d r 2 = (d : ℝ) ^ 3 * r ^ 3 * ((1 - r) * (1 - r ^ 2)) := by
  rw [graalTerm_def, show (2 : ℕ) + 1 = 3 by rfl, Finset.prod_Ico_succ_top (by omega),
    Finset.prod_Ico_succ_top (by omega)]
  simp [mul_assoc]

/-- The renewal power series $F_d(r) = \sum_{k \ge 1} d^k r^k \prod_{i=1}^{k-1}(1 - r^i)$. -/
def graalSeries (d : ℕ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, graalTerm d r k

/-- Definitional unfolding of `graalSeries`. -/
theorem graalSeries_def (d : ℕ) (r : ℝ) :
    graalSeries d r = ∑' k : ℕ, graalTerm d r k := rfl

private lemma prod_one_sub_pow_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    0 ≤ ∏ i ∈ Ico 1 n, (1 - r ^ i) := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have : r ^ i ≤ 1 := pow_le_one₀ hr0 hr1
  linarith

private lemma prod_one_sub_pow_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∏ i ∈ Finset.Ico 1 n, (1 - r ^ i) ≤ 1 := by
  induction Finset.Ico 1 n using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ 1 - r ^ a := by
      have : r ^ a ≤ 1 := pow_le_one₀ hr0 hr1
      linarith
    have ha1 : 1 - r ^ a ≤ 1 := by
      have : 0 ≤ r ^ a := pow_nonneg hr0 a
      linarith
    have hs0 : 0 ≤ ∏ i ∈ s, (1 - r ^ i) := by
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have : r ^ i ≤ 1 := pow_le_one₀ hr0 hr1
      linarith
    nlinarith

/-- Nonnegativity of `graalTerm d r k` for $r \in [0, 1]$. -/
theorem graalTerm_nonneg {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    0 ≤ graalTerm d r k := by
  rw [graalTerm_def]
  exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (pow_nonneg hr0 _))
    (prod_one_sub_pow_nonneg hr0 hr1 _)

/-- Geometric domination `graalTerm d r k ≤ ((d : ℝ) * r) ^ k` for $0 \le r \le 1/d$ and
$d \ge 2$. -/
private theorem graalTerm_le_geom {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1 / (d : ℝ)) (k : ℕ) :
    graalTerm d r k ≤ ((d : ℝ) * r) ^ k := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hr_le1 : r ≤ 1 := hr1.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)
  have hdr_le : (d : ℝ) * r ≤ 1 := (le_div_iff₀' hd_pos).mp hr1
  rw [graalTerm_def, ← mul_pow]
  calc ((d : ℝ) * r) ^ (k + 1) * ∏ i ∈ Ico 1 (k + 1), (1 - r ^ i)
      ≤ ((d : ℝ) * r) ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left (prod_one_sub_pow_le_one hr0 hr_le1 _) (by positivity)
    _ = ((d : ℝ) * r) ^ k * ((d : ℝ) * r) := by rw [pow_succ, mul_one]
    _ ≤ ((d : ℝ) * r) ^ k * 1 := mul_le_mul_of_nonneg_left hdr_le (by positivity)
    _ = ((d : ℝ) * r) ^ k := mul_one _

/-- Summability of `graalTerm d r` on $[0, 1/d)$ for $d \ge 2$. -/
theorem summable_graalTerm {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1 / (d : ℝ)) : Summable (graalTerm d r) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdr_lt1 : (d : ℝ) * r < 1 := (lt_div_iff₀' hd_pos).mp hr1
  exact Summable.of_nonneg_of_le
    (fun k ↦ graalTerm_nonneg hr0 (hr1.le.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)) k)
    (graalTerm_le_geom hd hr0 hr1.le)
    (summable_geometric_of_lt_one (by positivity) hdr_lt1)

/-- At $r = 0$, `graalSeries d 0 = 0`. -/
@[simp, grind =]
theorem graalSeries_zero (d : ℕ) : graalSeries d 0 = 0 := by
  simp [graalSeries_def, graalTerm_def]

/-- Continuity of `graalSeries d` on $[0, r_{\max}]$ for any $r_{\max} < 1/d$ and $d \ge 2$. -/
theorem continuousOn_graalSeries {d : ℕ} (hd : 2 ≤ d) {rmax : ℝ}
    (hrmax0 : 0 ≤ rmax) (hrmax1 : rmax < 1 / (d : ℝ)) :
    ContinuousOn (graalSeries d) (Icc 0 rmax) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdrmax : (d : ℝ) * rmax < 1 := (lt_div_iff₀' hd_pos).mp hrmax1
  refine continuousOn_tsum (u := fun k ↦ ((d : ℝ) * rmax) ^ k)
    (fun k ↦ by unfold graalTerm; fun_prop)
    (summable_geometric_of_lt_one (by positivity) hdrmax)
    fun k r hr ↦ ?_
  have hr_le_1d : r ≤ 1 / (d : ℝ) := hr.2.trans hrmax1.le
  rw [Real.norm_of_nonneg (graalTerm_nonneg hr.1
    (hr_le_1d.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)) k)]
  exact (graalTerm_le_geom hd hr.1 hr_le_1d k).trans
    (pow_le_pow_left₀ (mul_nonneg hd_pos.le hr.1) (mul_le_mul_of_nonneg_left hr.2 hd_pos.le) k)

private lemma strictMonoOn_step_prod {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    StrictMonoOn (fun r : ℝ ↦ (d : ℝ) * r * (1 - r ^ (m + 1))) (Icc (0 : ℝ) (1 / (d : ℝ))) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1_le_half : r₁ ≤ 1 / 2 := hr₁.2.trans (by
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  have hr2_le_half : r₂ ≤ 1 / 2 := hr₂.2.trans (by
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  have hpow_diff : r₂ ^ (m + 2) - r₁ ^ (m + 2) =
      (r₂ - r₁) * ∑ j ∈ Finset.range (m + 2), r₂ ^ j * r₁ ^ (m + 1 - j) := by
    rw [← geom_sum₂_mul r₂ r₁ (m + 2), mul_comm]
    rfl
  have hsum_lt : ∑ j ∈ Finset.range (m + 2), r₂ ^ j * r₁ ^ (m + 1 - j) < 1 := by
    have hterm : ∀ j ∈ Finset.range (m + 2), r₂ ^ j * r₁ ^ (m + 1 - j) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro j hj
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc r₂ ^ j * r₁ ^ (m + 1 - j)
          ≤ (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (m + 1 - j) :=
            mul_le_mul (pow_le_pow_left₀ hr₂.1 hr2_le_half j)
              (pow_le_pow_left₀ hr₁.1 hr1_le_half _) (pow_nonneg hr₁.1 _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (j + (m + 1 - j)) := (pow_add _ _ _).symm
        _ = (1 / 2 : ℝ) ^ (m + 1) := by congr 1; omega
    have hle_sum : ∑ j ∈ Finset.range (m + 2), r₂ ^ j * r₁ ^ (m + 1 - j) ≤
        ((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
      calc ∑ j ∈ Finset.range (m + 2), r₂ ^ j * r₁ ^ (m + 1 - j)
          ≤ ∑ _ ∈ Finset.range (m + 2), (1 / 2 : ℝ) ^ (m + 1) := Finset.sum_le_sum hterm
        _ = ((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by simp
    have hnat_bound : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        have hstep : (((k + 1 + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1)) =
            (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * ((k + 3 : ℝ) / (2 * (k + 2 : ℝ))) := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [hstep]
        have hratio : (k + 3 : ℝ) / (2 * (k + 2 : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        calc (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * ((k + 3 : ℝ) / (2 * (k + 2 : ℝ)))
            ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
          _ = 1 := one_mul 1
    by_cases hm0 : m = 0
    · subst hm0
      simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
        Nat.sub_self, pow_zero, pow_one, one_mul, mul_one]
      linarith [hlt, hr2_le_half]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hstep : (((k + 1 + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1)) =
          (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * ((k + 3 : ℝ) / (2 * (k + 2 : ℝ))) := by
        push_cast; rw [pow_succ]; field_simp; ring
      have hratio : (k + 3 : ℝ) / (2 * (k + 2 : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hstrict : ((k + 1 + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1) < 1 := by
        rw [hstep]
        calc (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * ((k + 3 : ℝ) / (2 * (k + 2 : ℝ)))
            < 1 * 1 := mul_lt_mul' (hnat_bound k) hratio (by positivity) zero_lt_one
          _ = 1 := one_mul 1
      exact hle_sum.trans_lt hstrict
  have hdiff_pos : 0 < (r₂ - r₂ ^ (m + 2)) - (r₁ - r₁ ^ (m + 2)) := by
    have heq : (r₂ - r₂ ^ (m + 2)) - (r₁ - r₁ ^ (m + 2)) =
        (r₂ - r₁) * (1 - ∑ j ∈ Finset.range (m + 2), r₂ ^ j * r₁ ^ (m + 1 - j)) := by
      linear_combination -hpow_diff
    rw [heq]
    exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hsum_lt)
  dsimp only
  have h1 : (d : ℝ) * r₁ * (1 - r₁ ^ (m + 1)) = (d : ℝ) * (r₁ - r₁ ^ (m + 2)) := by
    rw [pow_succ]; ring
  have h2 : (d : ℝ) * r₂ * (1 - r₂ ^ (m + 1)) = (d : ℝ) * (r₂ - r₂ ^ (m + 2)) := by
    rw [pow_succ]; ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left (sub_pos.mp hdiff_pos) hd_pos

/-- Each `graalTerm d · k` is strictly increasing on $[0, 1/d]$ for $d \ge 2$. -/
theorem strictMonoOn_graalTerm {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    StrictMonoOn (fun r ↦ graalTerm d r k) (Icc (0 : ℝ) (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  induction k with
  | zero =>
    intro r₁ _ r₂ _ hlt
    simp only [graalTerm_zero]
    exact mul_lt_mul_of_pos_left hlt hd_pos
  | succ k ih =>
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have hrec (r : ℝ) : graalTerm d r (k + 1) =
        graalTerm d r k * ((d : ℝ) * r * (1 - r ^ (k + 1))) := by
      rw [graalTerm_def, graalTerm_def, Finset.prod_Ico_succ_top (by omega)]
      rw [pow_succ, pow_succ]
      ring
    rw [hrec r₁, hrec r₂]
    have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hr1_le1 : r₁ ≤ 1 := hr₁.2.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)
    have hr2_le1 : r₂ ≤ 1 := hr₂.2.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)
    have h1_nn : 0 ≤ graalTerm d r₁ k := graalTerm_nonneg hr₁.1 hr1_le1 k
    have h1_step_nn : 0 ≤ (d : ℝ) * r₁ * (1 - r₁ ^ (k + 1)) := by
      have : r₁ ^ (k + 1) ≤ 1 := pow_le_one₀ hr₁.1 hr1_le1
      exact mul_nonneg (mul_nonneg hd_pos.le hr₁.1) (sub_nonneg.mpr this)
    have h2_pos : 0 < (d : ℝ) * r₂ * (1 - r₂ ^ (k + 1)) := by
      have hr2_pos : 0 < r₂ := hr₁.1.trans_lt hlt
      have : r₂ ^ (k + 1) < 1 := pow_lt_one₀ hr₂.1 (hr₂.2.trans_lt
        (div_lt_one hd_pos |>.mpr hd_gt1)) (by omega)
      positivity
    have hstep : (d : ℝ) * r₁ * (1 - r₁ ^ (k + 1)) < (d : ℝ) * r₂ * (1 - r₂ ^ (k + 1)) :=
      strictMonoOn_step_prod hd k hr₁ hr₂ hlt
    exact mul_lt_mul' (ih hr₁ hr₂ hlt).le hstep h1_step_nn (h1_nn.trans_lt (ih hr₁ hr₂ hlt))

/-- `graalSeries d` is strictly increasing on $[0, 1/d)$ for $d \ge 2$. -/
theorem strictMonoOn_graalSeries {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (graalSeries d) (Ico (0 : ℝ) (1 / (d : ℝ))) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hs1 := summable_graalTerm hd hr₁.1 hr₁.2
  have hs2 := summable_graalTerm hd hr₂.1 hr₂.2
  rw [graalSeries_def, graalSeries_def]
  exact hs1.tsum_lt_tsum
    (fun k ↦ (strictMonoOn_graalTerm hd k).monotoneOn
      ⟨hr₁.1, hr₁.2.le⟩ ⟨hr₂.1, hr₂.2.le⟩ hlt.le)
    (strictMonoOn_graalTerm hd 0 ⟨hr₁.1, hr₁.2.le⟩ ⟨hr₂.1, hr₂.2.le⟩ hlt) hs2

end GraalSeries

/-! ### 3. Product inequalities and polynomial bounds -/

section PolynomialBounds

/-- Lower strict inequality $1 - r - r^2 < 1 - r - r^2 + r^k$ for $r \in (0, 1)$. -/
theorem one_sub_r_sub_r_sq_lt_add_pow {r : ℝ} (hr0 : 0 < r) (k : ℕ) :
    1 - r - r ^ 2 < 1 - r - r ^ 2 + r ^ k := by
  have : 0 < r ^ k := pow_pos hr0 k
  linarith

/-- Recursive lower product bound $1 - r - r^2 + r^k \le \prod_{i=1}^{k-1}(1 - r^i)$ for
$k \ge 3$ and $r \in [0, 1]$. -/
theorem one_sub_r_sub_r_sq_add_pow_le_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {k : ℕ} (hk : 3 ≤ k) :
    1 - r - r ^ 2 + r ^ k ≤ ∏ i ∈ Ico 1 k, (1 - r ^ i) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega)]
    simp only [Ico_self, pow_one]
    ring_nf
    exact le_rfl
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top (by omega)]
    have hnonneg : 0 ≤ 1 - r ^ m := by
      have : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1
      linarith
    have hstep : 1 - r - r ^ 2 + r ^ (m + 1) ≤ (1 - r - r ^ 2 + r ^ m) * (1 - r ^ m) := by
      have hpow_eq : r ^ (2 * m) = r ^ (m + 2) * r ^ (m - 2) := by
        rw [← pow_add]; congr 1; omega
      have hdiff : (1 - r - r ^ 2 + r ^ m) * (1 - r ^ m) - (1 - r - r ^ 2 + r ^ (m + 1)) =
          r ^ (m + 2) * (1 - r ^ (m - 2)) := by
        calc (1 - r - r ^ 2 + r ^ m) * (1 - r ^ m) - (1 - r - r ^ 2 + r ^ (m + 1))
            = r ^ (m + 2) - r ^ (2 * m) := by rw [pow_succ, two_mul, pow_add]; ring
          _ = r ^ (m + 2) * (1 - r ^ (m - 2)) := by rw [hpow_eq]; ring
      have hpos : 0 ≤ r ^ (m + 2) * (1 - r ^ (m - 2)) := by
        refine mul_nonneg (pow_nonneg hr0 _) ?_
        have : r ^ (m - 2) ≤ 1 := pow_le_one₀ hr0 hr1
        linarith
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right ih hnonneg)

/-- Upper product bound $\prod_{i=1}^{k-1}(1 - r^i) \le (1 - r)(1 - r^2)$ for $k \ge 3$ and
$r \in [0, 1]$. -/
theorem prod_one_sub_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {k : ℕ} (hk : 3 ≤ k) :
    ∏ i ∈ Ico 1 k, (1 - r ^ i) ≤ (1 - r) * (1 - r ^ 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega)]
    simp only [Ico_self, pow_one]
    ring_nf
    exact le_rfl
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top (by omega)]
    have hle1 : 1 - r ^ m ≤ 1 := by
      have : 0 ≤ r ^ m := pow_nonneg hr0 m
      linarith
    have hnn : 0 ≤ ∏ i ∈ Ico 1 m, (1 - r ^ i) := prod_one_sub_pow_nonneg hr0 hr1 m
    exact (mul_le_of_le_one_right hnn hle1).trans ih

/-- Lower bounding polynomial $L(r) = -d^3 r^6 + d^3 r^5 + d^2 r^3 - 2dr + 1$ whose unique root
$\underline{r}(d) \in (0, 1/d)$ lower-bounds $r(\hat{p}_c(d), d)$. -/
def polyL (d : ℕ) (r : ℝ) : ℝ :=
  -(d : ℝ) ^ 3 * r ^ 6 + (d : ℝ) ^ 3 * r ^ 5 + (d : ℝ) ^ 2 * r ^ 3 - 2 * (d : ℝ) * r + 1

/-- Definitional unfolding of `polyL`. -/
theorem polyL_def (d : ℕ) (r : ℝ) :
    polyL d r =
      -(d : ℝ) ^ 3 * r ^ 6 + (d : ℝ) ^ 3 * r ^ 5 + (d : ℝ) ^ 2 * r ^ 3 - 2 * (d : ℝ) * r + 1 :=
  rfl

/-- Upper bounding polynomial $U(r) = d^3 r^5 + d^2 r^3 - 2dr + 1$ whose unique root
$\overline{r}(d) \in (0, 1/d)$ upper-bounds $r(\hat{p}_c(d), d)$. -/
def polyU (d : ℕ) (r : ℝ) : ℝ :=
  (d : ℝ) ^ 3 * r ^ 5 + (d : ℝ) ^ 2 * r ^ 3 - 2 * (d : ℝ) * r + 1

/-- Definitional unfolding of `polyU`. -/
theorem polyU_def (d : ℕ) (r : ℝ) :
    polyU d r = (d : ℝ) ^ 3 * r ^ 5 + (d : ℝ) ^ 2 * r ^ 3 - 2 * (d : ℝ) * r + 1 := rfl

@[simp]
theorem polyL_zero (d : ℕ) : polyL d 0 = 1 := by simp [polyL_def]

@[simp]
theorem polyU_zero (d : ℕ) : polyU d 0 = 1 := by simp [polyU_def]

theorem polyL_inv_d_neg {d : ℕ} (hd : 2 ≤ d) : polyL d (1 / (d : ℝ)) < 0 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  rw [polyL_def]
  have hid : -(d : ℝ) ^ 3 * (1 / (d : ℝ)) ^ 6 + (d : ℝ) ^ 3 * (1 / (d : ℝ)) ^ 5 +
      (d : ℝ) ^ 2 * (1 / (d : ℝ)) ^ 3 - 2 * (d : ℝ) * (1 / (d : ℝ)) + 1 =
      -((d : ℝ) ^ 3 - (d : ℝ) ^ 2 - (d : ℝ) + 1) / (d : ℝ) ^ 3 := by
    field_simp; ring
  rw [hid]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem polyU_inv_d_neg {d : ℕ} (hd : 2 ≤ d) : polyU d (1 / (d : ℝ)) < 0 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  rw [polyU_def]
  have hid : (d : ℝ) ^ 3 * (1 / (d : ℝ)) ^ 5 + (d : ℝ) ^ 2 * (1 / (d : ℝ)) ^ 3 -
      2 * (d : ℝ) * (1 / (d : ℝ)) + 1 = -((d : ℝ) ^ 2 - (d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    field_simp; ring
  rw [hid]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

private lemma strictAntiOn_polyL_two :
    StrictAntiOn (polyL 2) (Icc (0 : ℝ) (1 / 2)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr1_nn : 0 ≤ r₁ := hr₁.1
  have hr2_le : r₂ ≤ 1 / 2 := hr₂.2
  by_cases hr1_small : r₁ ≤ 1 / 4
  · have hfac : polyL 2 r₁ - polyL 2 r₂ =
        (r₂ - r₁) * (4 - 4 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) -
          8 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4) +
          8 * (r₂ ^ 5 + r₂ ^ 4 * r₁ + r₂ ^ 3 * r₁ ^ 2 +
            r₂ ^ 2 * r₁ ^ 3 + r₂ * r₁ ^ 4 + r₁ ^ 5)) := by
      rw [polyL_def, polyL_def]; push_cast; ring
    have h2 : 4 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) ≤ 7 / 4 := by nlinarith
    have h4 : 8 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4) ≤ 1 := by
      have : r₂ ^ 2 ≤ 1 / 4 := by nlinarith
      have : r₁ ^ 2 ≤ 1 / 16 := by nlinarith
      have : r₂ * r₁ ≤ 1 / 8 := by nlinarith
      nlinarith
    have h5 : 0 ≤ 8 * (r₂ ^ 5 + r₂ ^ 4 * r₁ + r₂ ^ 3 * r₁ ^ 2 +
        r₂ ^ 2 * r₁ ^ 3 + r₂ * r₁ ^ 4 + r₁ ^ 5) := by
      have hr2_nn : 0 ≤ r₂ := hr1_nn.trans hlt.le
      positivity
    rw [← sub_pos, hfac]
    refine mul_pos (sub_pos.mpr hlt) ?_
    linarith only [h2, h4, h5]
  · push Not at hr1_small
    set s₁ : ℝ := 1 / 2 - r₁
    set s₂ : ℝ := 1 / 2 - r₂
    have hs₂_nn : 0 ≤ s₂ := sub_nonneg.mpr hr2_le
    have hs₁_lt : s₁ < 1 / 4 := by simp [s₁]; linarith
    have hslt : s₂ < s₁ := by simp [s₁, s₂]; linarith
    have hs₁_nn : 0 ≤ s₁ := hs₂_nn.trans hslt.le
    have hfac2 : polyL 2 r₁ - polyL 2 r₂ =
        (s₁ - s₂) * ((17 / 2) * (s₁ + s₂) - 4 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) -
          10 * (s₁ ^ 3 + s₁ ^ 2 * s₂ + s₁ * s₂ ^ 2 + s₂ ^ 3) +
          16 * (s₁ ^ 4 + s₁ ^ 3 * s₂ + s₁ ^ 2 * s₂ ^ 2 + s₁ * s₂ ^ 3 + s₂ ^ 4) -
          8 * (s₁ ^ 5 + s₁ ^ 4 * s₂ + s₁ ^ 3 * s₂ ^ 2 +
            s₁ ^ 2 * s₂ ^ 3 + s₁ * s₂ ^ 4 + s₂ ^ 5)) := by
      have hr1_eq : r₁ = 1 / 2 - s₁ := by simp [s₁]
      have hr2_eq : r₂ = 1 / 2 - s₂ := by simp [s₂]
      rw [polyL_def, polyL_def, hr1_eq, hr2_eq]; push_cast; ring
    have hquad : 4 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) ≤ (3 / 2) * (s₁ + s₂) := by nlinarith
    have hcub : 10 * (s₁ ^ 3 + s₁ ^ 2 * s₂ + s₁ * s₂ ^ 2 + s₂ ^ 3) ≤ (5 / 4) * (s₁ + s₂) := by
      have hsq : s₁ ^ 2 + s₂ ^ 2 ≤ 1 / 8 := by nlinarith
      have hprod : s₁ ^ 3 + s₁ ^ 2 * s₂ + s₁ * s₂ ^ 2 + s₂ ^ 3 =
          (s₁ + s₂) * (s₁ ^ 2 + s₂ ^ 2) := by ring
      rw [hprod]; nlinarith
    have hquint : 8 * (s₁ ^ 5 + s₁ ^ 4 * s₂ + s₁ ^ 3 * s₂ ^ 2 +
        s₁ ^ 2 * s₂ ^ 3 + s₁ * s₂ ^ 4 + s₂ ^ 5) ≤
        16 * (s₁ ^ 4 + s₁ ^ 3 * s₂ + s₁ ^ 2 * s₂ ^ 2 + s₁ * s₂ ^ 3 + s₂ ^ 4) := by
      have hs₁_le1 : s₁ ≤ 1 := by linarith
      have hs₂_le1 : s₂ ≤ 1 := by linarith
      have h1 : s₁ ^ 5 ≤ s₁ ^ 4 := pow_le_pow_of_le_one hs₁_nn hs₁_le1 (m := 4) (n := 5) (by omega)
      have h2 : s₁ ^ 4 * s₂ ≤ s₁ ^ 3 * s₂ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hs₁_nn hs₁_le1 (m := 3) (n := 4) (by omega)) hs₂_nn
      have h3 : s₁ ^ 3 * s₂ ^ 2 ≤ s₁ ^ 2 * s₂ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hs₁_nn hs₁_le1 (m := 2) (n := 3) (by omega)) (sq_nonneg s₂)
      have h4 : s₁ ^ 2 * s₂ ^ 3 ≤ s₁ * s₂ ^ 3 := by
        have h4' : s₁ ^ 2 ≤ s₁ := by
          simpa only [pow_one] using
            pow_le_pow_of_le_one hs₁_nn hs₁_le1 (m := 1) (n := 2) (by omega)
        exact mul_le_mul_of_nonneg_right h4' (pow_nonneg hs₂_nn 3)
      have h5 : s₁ * s₂ ^ 4 ≤ s₂ ^ 4 := by
        simpa using mul_le_mul_of_nonneg_right hs₁_le1 (pow_nonneg hs₂_nn 4)
      have h6 : s₂ ^ 5 ≤ s₂ ^ 4 := pow_le_pow_of_le_one hs₂_nn hs₂_le1 (m := 4) (n := 5) (by omega)
      have hnn4 : 0 ≤ s₁ ^ 4 + s₁ ^ 3 * s₂ + s₁ ^ 2 * s₂ ^ 2 + s₁ * s₂ ^ 3 := by
        positivity
      have hs2_nn4 : 0 ≤ s₂ ^ 4 := pow_nonneg hs₂_nn 4
      linarith
    rw [← sub_pos, hfac2]
    refine mul_pos (sub_pos.mpr hslt) ?_
    linarith only [hslt, hs₂_nn, hquad, hcub, hquint]

/-- `polyL d` is strictly decreasing on $[0, 1/d]$ for $d \ge 2$. -/
theorem strictAntiOn_polyL {d : ℕ} (hd : 2 ≤ d) :
    StrictAntiOn (polyL d) (Icc (0 : ℝ) (1 / (d : ℝ))) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · simpa using strictAntiOn_polyL_two
  · intro r₁ hr₁ r₂ hr₂ hlt
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd3_real : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hr1_nn : 0 ≤ r₁ := hr₁.1
    have hr2_nn : 0 ≤ r₂ := hr₂.1
    have hdr2 : (d : ℝ) * r₂ ≤ 1 := (le_div_iff₀' hd_pos).mp hr₂.2
    have hfac : polyL d r₁ - polyL d r₂ =
        (r₂ - r₁) * (2 * (d : ℝ) - (d : ℝ) ^ 2 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) -
          (d : ℝ) ^ 3 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4) +
          (d : ℝ) ^ 3 * (r₂ ^ 5 + r₂ ^ 4 * r₁ + r₂ ^ 3 * r₁ ^ 2 +
            r₂ ^ 2 * r₁ ^ 3 + r₂ * r₁ ^ 4 + r₁ ^ 5)) := by
      rw [polyL_def, polyL_def]; ring
    have hr2_le3 : r₂ ≤ 1 / 3 := hr₂.2.trans (by
      rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
    have hr1_lt3 : r₁ < 1 / 3 := hlt.trans_le hr2_le3
    have h2_lt3 : (d : ℝ) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) < 1 := by
      have ha : (d : ℝ) * r₂ ^ 2 ≤ 1 / 3 := by nlinarith
      have hb : (d : ℝ) * r₂ * r₁ ≤ 1 / 3 := by nlinarith
      have hc : (d : ℝ) * r₁ ^ 2 < 1 / 3 := by nlinarith
      linarith
    have hd2_lt : (d : ℝ) ^ 2 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) < (d : ℝ) := by
      have := mul_lt_mul_of_pos_left h2_lt3 hd_pos
      linarith [show (d : ℝ) * ((d : ℝ) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2)) =
        (d : ℝ) ^ 2 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) by ring]
    have h4_le3 : (d : ℝ) ^ 2 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4) ≤
        5 / 9 := by
      have hdr2_sq : ((d : ℝ) * r₂) ^ 2 ≤ 1 := by
        have := mul_self_le_mul_self (mul_nonneg hd_pos.le hr2_nn) hdr2
        linarith [show ((d : ℝ) * r₂) * ((d : ℝ) * r₂) = ((d : ℝ) * r₂) ^ 2 by ring]
      have hr2_sq_le : r₂ ^ 2 ≤ 1 / 9 := by
        have := mul_self_le_mul_self hr2_nn hr2_le3
        linarith [show r₂ * r₂ = r₂ ^ 2 by ring]
      have h_d2r4 : (d : ℝ) ^ 2 * r₂ ^ 4 ≤ 1 / 9 := by
        have h1 : (d : ℝ) ^ 2 * r₂ ^ 4 = ((d : ℝ) * r₂) ^ 2 * r₂ ^ 2 := by ring
        rw [h1]
        have := mul_le_mul hdr2_sq hr2_sq_le (sq_nonneg r₂) zero_le_one
        linarith
      have h1 : r₂ ^ 3 * r₁ ≤ r₂ ^ 4 := by
        simpa [pow_succ] using mul_le_mul_of_nonneg_left hlt.le (pow_nonneg hr2_nn 3)
      have h2 : r₂ ^ 2 * r₁ ^ 2 ≤ r₂ ^ 4 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr1_nn hlt.le 2) (sq_nonneg r₂)
        linarith [show r₂ ^ 2 * r₂ ^ 2 = r₂ ^ 4 by ring]
      have h3 : r₂ * r₁ ^ 3 ≤ r₂ ^ 4 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr1_nn hlt.le 3) hr2_nn
        linarith [show r₂ * r₂ ^ 3 = r₂ ^ 4 by ring]
      have h4 : r₁ ^ 4 ≤ r₂ ^ 4 := pow_le_pow_left₀ hr1_nn hlt.le 4
      have hsum4 : r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4 ≤ 5 * r₂ ^ 4 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum4 (sq_nonneg (d : ℝ))
      linarith
    have hd3_le : (d : ℝ) ^ 3 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4) ≤
        (5 / 9) * (d : ℝ) := by
      have := mul_le_mul_of_nonneg_left h4_le3 hd_pos.le
      linarith [show (d : ℝ) * ((d : ℝ) ^ 2 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 +
        r₂ * r₁ ^ 3 + r₁ ^ 4)) = (d : ℝ) ^ 3 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 +
        r₂ * r₁ ^ 3 + r₁ ^ 4) by ring]
    have h5_nn : 0 ≤ (d : ℝ) ^ 3 * (r₂ ^ 5 + r₂ ^ 4 * r₁ + r₂ ^ 3 * r₁ ^ 2 +
        r₂ ^ 2 * r₁ ^ 3 + r₂ * r₁ ^ 4 + r₁ ^ 5) := by positivity
    rw [← sub_pos, hfac]
    refine mul_pos (sub_pos.mpr hlt) ?_
    linarith only [hd_pos, hd2_lt, hd3_le, h5_nn]

/-- Existence and uniqueness of the root $\underline{r}(d) \in (0, 1/d)$ of `polyL d` for
$d \ge 2$. -/
theorem existsUnique_root_polyL {d : ℕ} (hd : 2 ≤ d) :
    ∃! r ∈ Ioo (0 : ℝ) (1 / (d : ℝ)), polyL d r = 0 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcont : ContinuousOn (polyL d) (Icc 0 (1 / (d : ℝ))) := by unfold polyL; fun_prop
  have h0 : 0 < polyL d 0 := by simp
  have h1 : polyL d (1 / (d : ℝ)) < 0 := polyL_inv_d_neg hd
  have hivt := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)) hcont
    ⟨h1.le, h0.le⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hivt
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hr₀_lt : r₀ < 1 / (d : ℝ) := by
    rcases eq_or_lt_of_le hr₀_mem.2 with heq | hlt
    · rw [heq] at hr₀_eq; linarith
    · exact hlt
  refine ⟨r₀, ⟨⟨hr₀_pos, hr₀_lt⟩, hr₀_eq⟩, ?_⟩
  rintro r ⟨hr_ioo, hr_eq⟩
  have hanti := strictAntiOn_polyL hd
  rcases lt_trichotomy r r₀ with hlt | rfl | hgt
  · have := hanti ⟨hr_ioo.1.le, hr_ioo.2.le⟩ hr₀_mem hlt
    linarith
  · rfl
  · have := hanti hr₀_mem ⟨hr_ioo.1.le, hr_ioo.2.le⟩ hgt
    linarith

/-- Explicit rational upper bound $r_U(d) = \frac{2 - \frac{1}{14d^2} - 4d}{5d - 8d^2}$ from
Lemma 4. -/
def explicitRU (d : ℕ) : ℝ :=
  (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) / (5 * (d : ℝ) - 8 * (d : ℝ) ^ 2)

/-- Definitional unfolding of `explicitRU`. -/
theorem explicitRU_def (d : ℕ) :
    explicitRU d = (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) / (5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) :=
  rfl

/-- Simplified positive-denominator form of `explicitRU d`:
$\frac{56 d^3 - 28 d^2 + 1}{14 d^3 (8d - 5)}$. -/
theorem explicitRU_eq_pos_div {d : ℕ} (hd : 2 ≤ d) :
    explicitRU d =
      (56 * (d : ℝ) ^ 3 - 28 * (d : ℝ) ^ 2 + 1) / (14 * (d : ℝ) ^ 3 * (8 * (d : ℝ) - 5)) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have h85 : 8 * (d : ℝ) - 5 ≠ 0 := by linarith
  have h58 : 5 * (d : ℝ) - 8 * (d : ℝ) ^ 2 ≠ 0 := by nlinarith
  have hneg : (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) / (5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) =
      (4 * (d : ℝ) + 1 / (14 * (d : ℝ) ^ 2) - 2) / (8 * (d : ℝ) ^ 2 - 5 * (d : ℝ)) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [explicitRU_def, hneg]
  field_simp
  ring

/-- For $d \ge 2$, `explicitRU d ∈ (0, 1 / d)`. -/
theorem explicitRU_mem_Ioo {d : ℕ} (hd : 2 ≤ d) :
    explicitRU d ∈ Ioo (0 : ℝ) (1 / (d : ℝ)) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  rw [explicitRU_eq_pos_div hd]
  have hden_pos : 0 < 14 * (d : ℝ) ^ 3 * (8 * (d : ℝ) - 5) := by
    have : 0 < 8 * (d : ℝ) - 5 := by linarith
    positivity
  refine ⟨div_pos (by nlinarith) hden_pos, ?_⟩
  rw [div_lt_div_iff₀ hden_pos hd_pos]
  nlinarith

private def auxUBar (d : ℝ) : ℝ :=
  211441664 * d ^ 14 - 801511424 * d ^ 13 + 988904672 * d ^ 12 - 496642048 * d ^ 11 +
    72342816 * d ^ 10 + 14993216 * d ^ 9 - 2579360 * d ^ 8 - 918064 * d ^ 7 +
    203840 * d ^ 6 + 26460 * d ^ 5 - 7840 * d ^ 4 - 280 * d ^ 3 + 140 * d ^ 2 - 1

private lemma auxUBar_pos {d : ℕ} (hd : 2 ≤ d) : 0 < auxUBar (d : ℝ) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · unfold auxUBar; push_cast; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd3) with rfl | hd4
  · unfold auxUBar; push_cast; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd4) with rfl | hd5
  · unfold auxUBar; push_cast; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd5) with rfl | hd6
  · unfold auxUBar; push_cast; norm_num
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hd6)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold auxUBar
  push_cast
  have hexp :
      211441664 * ((k : ℝ) + 6) ^ 14 - 801511424 * ((k : ℝ) + 6) ^ 13 +
      988904672 * ((k : ℝ) + 6) ^ 12 - 496642048 * ((k : ℝ) + 6) ^ 11 +
      72342816 * ((k : ℝ) + 6) ^ 10 + 14993216 * ((k : ℝ) + 6) ^ 9 -
      2579360 * ((k : ℝ) + 6) ^ 8 - 918064 * ((k : ℝ) + 6) ^ 7 +
      203840 * ((k : ℝ) + 6) ^ 6 + 26460 * ((k : ℝ) + 6) ^ 5 -
      7840 * ((k : ℝ) + 6) ^ 4 - 280 * ((k : ℝ) + 6) ^ 3 +
      140 * ((k : ℝ) + 6) ^ 2 - 1 =
      8078124555222028271 + (k : ℝ) * 19963182443838544176 +
      (k : ℝ) ^ 2 * 22879407558892638236 + (k : ℝ) ^ 3 * 16119135588182472776 +
      (k : ℝ) ^ 4 * 7799550345625509800 + (k : ℝ) ^ 5 * 2742039880832518812 +
      (k : ℝ) ^ 6 * 722333232870356576 + (k : ℝ) ^ 7 * 144849925692935120 +
      (k : ℝ) ^ 8 * 22220186202483808 + (k : ℝ) ^ 9 * 2594930307671744 +
      (k : ℝ) ^ 10 * 227105186679840 + (k : ℝ) ^ 11 * 14444449806080 +
      (k : ℝ) ^ 12 * 631153904864 + (k : ℝ) ^ 13 * 16959588352 +
      (k : ℝ) ^ 14 * 211441664 := by ring
  rw [hexp]
  positivity

/-- At `r = explicitRU d`, `polyU d (explicitRU d) < 0` for all $d \ge 2$ (Appendix). -/
theorem polyU_explicitRU_neg {d : ℕ} (hd : 2 ≤ d) : polyU d (explicitRU d) < 0 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have h85_pos : 0 < 8 * (d : ℝ) - 5 := by linarith
  have h85_ne : 8 * (d : ℝ) - 5 ≠ 0 := h85_pos.ne'
  rw [polyU_def, explicitRU_eq_pos_div hd]
  set N : ℝ := 56 * (d : ℝ) ^ 3 - 28 * (d : ℝ) ^ 2 + 1
  set D : ℝ := 14 * (d : ℝ) ^ 3 * (8 * (d : ℝ) - 5)
  have hD_ne : D ≠ 0 := by positivity
  have hid1 : (d : ℝ) ^ 3 * (N / D) ^ 5 + (d : ℝ) ^ 2 * (N / D) ^ 3 - 2 * (d : ℝ) * (N / D) + 1 =
      ((d : ℝ) ^ 3 * N ^ 5 + (d : ℝ) ^ 2 * N ^ 3 * D ^ 2 - 2 * (d : ℝ) * N * D ^ 4 + D ^ 5) /
        D ^ 5 := by
    rw [div_pow, div_pow]
    field_simp
  have hid2 : (d : ℝ) ^ 3 * N ^ 5 + (d : ℝ) ^ 2 * N ^ 3 * D ^ 2 -
      2 * (d : ℝ) * N * D ^ 4 + D ^ 5 = (d : ℝ) ^ 3 * (-auxUBar (d : ℝ)) := by
    simp only [N, D, auxUBar]
    ring
  have hden5 : D ^ 5 = (d : ℝ) ^ 3 * (537824 * (d : ℝ) ^ 12 * (8 * (d : ℝ) - 5) ^ 5) := by
    simp only [D]
    ring
  rw [hid1, hid2, hden5, mul_div_mul_left _ _ (pow_ne_zero 3 hd_ne)]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (auxUBar_pos hd)) (by positivity)

/-- `polyU d` is strictly decreasing on $[0, r_U(d)]$ for $d \ge 2$ (Appendix:
$r_U(d) < \sqrt{1/(5d)}$, where $U'(r) < 0$). -/
theorem strictAntiOn_polyU_Icc_explicitRU {d : ℕ} (hd : 2 ≤ d) :
    StrictAntiOn (polyU d) (Icc (0 : ℝ) (explicitRU d)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hr2_bound : 5 * (d : ℝ) ^ 2 * r₂ ^ 4 + 3 * (d : ℝ) * r₂ ^ 2 < 2 := by
    have h85 : 0 < 8 * (d : ℝ) - 5 := by linarith
    have hden_pos : 0 < 14 * (d : ℝ) ^ 3 * (8 * (d : ℝ) - 5) := by positivity
    have hrU_lt_35 : explicitRU d < 3 / (5 * (d : ℝ)) := by
      rw [explicitRU_eq_pos_div hd, div_lt_div_iff₀ hden_pos (by positivity)]
      nlinarith
    have hdr2_35 : (d : ℝ) * r₂ < 3 / 5 := by
      have hmul := mul_lt_mul_of_pos_left (hr₂.2.trans_lt hrU_lt_35) hd_pos
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp at hmul
      linarith
    have hx_nn : 0 ≤ (d : ℝ) * r₂ := mul_nonneg hd_pos.le hr₂.1
    have hx2 : ((d : ℝ) * r₂) ^ 2 < 9 / 25 := by nlinarith
    have hx4 : ((d : ℝ) * r₂) ^ 4 < 81 / 625 := by nlinarith
    have hterm1 : 5 * (d : ℝ) ^ 2 * r₂ ^ 4 = 5 * ((d : ℝ) * r₂) ^ 4 / (d : ℝ) ^ 2 := by
      have : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp
    have hterm2 : 3 * (d : ℝ) * r₂ ^ 2 = 3 * ((d : ℝ) * r₂) ^ 2 / (d : ℝ) := by
      have : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp
    rw [hterm1, hterm2]
    have h1 : 5 * ((d : ℝ) * r₂) ^ 4 / (d : ℝ) ^ 2 < 5 * (81 / 625) / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : 3 * ((d : ℝ) * r₂) ^ 2 / (d : ℝ) < 3 * (9 / 25) / 2 := by
      rw [div_lt_div_iff₀ hd_pos (by norm_num)]
      nlinarith
    linarith
  have hfac : polyU d r₁ - polyU d r₂ =
      (r₂ - r₁) * (2 * (d : ℝ) - (d : ℝ) ^ 2 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) -
        (d : ℝ) ^ 3 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4)) := by
    rw [polyU_def, polyU_def]; ring
  have hsum2 : r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 ≤ 3 * r₂ ^ 2 := by nlinarith [hr₁.1, hr₂.1]
  have hsum4 : r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4 ≤ 5 * r₂ ^ 4 := by
    have h1 : r₂ ^ 3 * r₁ ≤ r₂ ^ 4 := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hlt.le (pow_nonneg hr₂.1 3)
    have h2 : r₂ ^ 2 * r₁ ^ 2 ≤ r₂ ^ 4 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hlt.le 2) (sq_nonneg r₂)
      linarith [show r₂ ^ 2 * r₂ ^ 2 = r₂ ^ 4 by ring]
    have h3 : r₂ * r₁ ^ 3 ≤ r₂ ^ 4 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hlt.le 3) hr₂.1
      linarith [show r₂ * r₂ ^ 3 = r₂ ^ 4 by ring]
    have h4 : r₁ ^ 4 ≤ r₂ ^ 4 := pow_le_pow_left₀ hr₁.1 hlt.le 4
    linarith
  have hQ_pos : 0 < 2 * (d : ℝ) - (d : ℝ) ^ 2 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) -
      (d : ℝ) ^ 3 * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4) := by
    have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
    have hd3 : 0 ≤ (d : ℝ) ^ 3 := pow_nonneg hd_pos.le 3
    nlinarith
  rw [← sub_pos, hfac]
  exact mul_pos (sub_pos.mpr hlt) hQ_pos

/-- For $d \ge 2$, `polyU d r < 0` on $[r_U(d), 1/d]$. -/
theorem polyU_neg_of_mem_Icc_explicitRU {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : r ∈ Icc (explicitRU d) (1 / (d : ℝ))) : polyU d r < 0 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hrU_mem := explicitRU_mem_Ioo hd
  have hden_pos : 0 < 1 / (d : ℝ) - explicitRU d := sub_pos.mpr hrU_mem.2
  have hden_ne : 1 / (d : ℝ) - explicitRU d ≠ 0 := hden_pos.ne'
  set a : ℝ := explicitRU d
  set b : ℝ := 1 / (d : ℝ)
  set t : ℝ := (r - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) hden_pos.le
  have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hr.2 a)
  have h1t_nn : 0 ≤ 1 - t := by linarith
  have ha : 0 ≤ a := hrU_mem.1.le
  have hb : 0 ≤ b := by positivity
  have hr_comb : r = (1 - t) * a + t * b := by
    have hmul : t * (b - a) = r - a := div_mul_cancel₀ _ hden_ne
    linarith
  have h3 : ((1 - t) * a + t * b) ^ 3 ≤ (1 - t) * a ^ 3 + t * b ^ 3 := by
    have hid : (1 - t) * a ^ 3 + t * b ^ 3 - ((1 - t) * a + t * b) ^ 3 =
        t * (1 - t) * (a - b) ^ 2 * ((2 - t) * a + (1 + t) * b) := by ring
    have hnn : 0 ≤ t * (1 - t) * (a - b) ^ 2 * ((2 - t) * a + (1 + t) * b) := by
      have : 0 ≤ (2 - t) * a + (1 + t) * b := by nlinarith
      positivity
    linarith
  have h5 : ((1 - t) * a + t * b) ^ 5 ≤ (1 - t) * a ^ 5 + t * b ^ 5 := by
    have hid : (1 - t) * a ^ 5 + t * b ^ 5 - ((1 - t) * a + t * b) ^ 5 =
        t * (1 - t) * (a - b) ^ 2 *
          ((4 * (1 - t) ^ 3 + 6 * (1 - t) ^ 2 * t + 4 * (1 - t) * t ^ 2 + t ^ 3) * a ^ 3 +
           (3 * (1 - t) ^ 3 + 12 * (1 - t) ^ 2 * t + 8 * (1 - t) * t ^ 2 + 2 * t ^ 3) * a ^ 2 * b +
           (2 * (1 - t) ^ 3 + 8 * (1 - t) ^ 2 * t + 12 * (1 - t) * t ^ 2 + 3 * t ^ 3) * a * b ^ 2 +
           ((1 - t) ^ 3 + 4 * (1 - t) ^ 2 * t + 6 * (1 - t) * t ^ 2 + 4 * t ^ 3) * b ^ 3) := by ring
    have hnn : 0 ≤ t * (1 - t) * (a - b) ^ 2 *
        ((4 * (1 - t) ^ 3 + 6 * (1 - t) ^ 2 * t + 4 * (1 - t) * t ^ 2 + t ^ 3) * a ^ 3 +
         (3 * (1 - t) ^ 3 + 12 * (1 - t) ^ 2 * t + 8 * (1 - t) * t ^ 2 + 2 * t ^ 3) * a ^ 2 * b +
         (2 * (1 - t) ^ 3 + 8 * (1 - t) ^ 2 * t + 12 * (1 - t) * t ^ 2 + 3 * t ^ 3) * a * b ^ 2 +
         ((1 - t) ^ 3 + 4 * (1 - t) ^ 2 * t + 6 * (1 - t) * t ^ 2 + 4 * t ^ 3) * b ^ 3) := by
      positivity
    linarith
  have hconv : polyU d ((1 - t) * a + t * b) ≤ (1 - t) * polyU d a + t * polyU d b := by
    rw [polyU_def, polyU_def, polyU_def]
    have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
    have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
    nlinarith
  rw [hr_comb]
  have hU : polyU d a < 0 := polyU_explicitRU_neg hd
  have hB : polyU d b < 0 := polyU_inv_d_neg hd
  have h1 := mul_nonpos_of_nonneg_of_nonpos h1t_nn hU.le
  have hlt_zero : (1 - t) * polyU d a + t * polyU d b < 0 := by
    rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
    · rw [← ht0']; simp [hU]
    · linarith [mul_neg_of_pos_of_neg ht_pos hB]
  linarith

/-- Existence and uniqueness of the root $\overline{r}(d) \in (0, 1/d)$ of `polyU d` for $d \ge 2$
(in fact, the unique root lies in $(0, r_U(d))$ and `polyU d r < 0` on $[r_U(d), 1/d]$). -/
theorem existsUnique_root_polyU {d : ℕ} (hd : 2 ≤ d) :
    ∃! r ∈ Ioo (0 : ℝ) (1 / (d : ℝ)), polyU d r = 0 := by
  have hrU_mem := explicitRU_mem_Ioo hd
  have hcont : ContinuousOn (polyU d) (Icc 0 (explicitRU d)) := by unfold polyU; fun_prop
  have h0 : 0 < polyU d 0 := by simp
  have hU : polyU d (explicitRU d) < 0 := polyU_explicitRU_neg hd
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    intermediate_value_Icc' hrU_mem.1.le hcont ⟨hU.le, h0.le⟩
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hr₀_lt_rU : r₀ < explicitRU d := by
    rcases eq_or_lt_of_le hr₀_mem.2 with heq | hlt
    · rw [heq] at hr₀_eq; linarith
    · exact hlt
  refine ⟨r₀, ⟨⟨hr₀_pos, hr₀_lt_rU.trans hrU_mem.2⟩, hr₀_eq⟩, ?_⟩
  rintro r ⟨hr_ioo, hr_eq⟩
  have hanti := strictAntiOn_polyU_Icc_explicitRU hd
  by_cases hle_rU : r ≤ explicitRU d
  · rcases lt_trichotomy r r₀ with hlt | rfl | hgt
    · have := hanti ⟨hr_ioo.1.le, hle_rU⟩ hr₀_mem hlt; linarith
    · rfl
    · have := hanti hr₀_mem ⟨hr_ioo.1.le, hle_rU⟩ hgt; linarith
  · push Not at hle_rU
    have := polyU_neg_of_mem_Icc_explicitRU hd ⟨hle_rU.le, hr_ioo.2.le⟩
    linarith

/-- Lower bounding rational function $f_{\inf}(r)$ (Subsection 3.3). -/
def seriesLowerBound (d : ℕ) (r : ℝ) : ℝ :=
  (d : ℝ) * r + (d : ℝ) ^ 2 * (1 - r) * r ^ 2 +
    (1 - r - r ^ 2) * ((d : ℝ) ^ 3 * r ^ 3 / (1 - (d : ℝ) * r))

/-- Upper bounding rational function $f_{\sup}(r)$ (Subsection 3.3). -/
def seriesUpperBound (d : ℕ) (r : ℝ) : ℝ :=
  (d : ℝ) * r + (d : ℝ) ^ 2 * (1 - r) * r ^ 2 +
    (1 - r) * (1 - r ^ 2) * ((d : ℝ) ^ 3 * r ^ 3 / (1 - (d : ℝ) * r))

/-- Two-sided polynomial sandwiching `seriesLowerBound d r ≤ graalSeries d r ≤ seriesUpperBound d r`
for $r \in (0, 1/d)$ and $d \ge 2$ (Subsection 3.3). -/
theorem seriesLowerBound_le_graalSeries_le_seriesUpperBound {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) :
    seriesLowerBound d r ≤ graalSeries d r ∧ graalSeries d r ≤ seriesUpperBound d r := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hr0 : 0 ≤ r := hr.1.le
  have hr1 : r < 1 := hr.2.trans ((div_lt_one hd_pos).mpr hd_gt1)
  have hdr_nn : 0 ≤ (d : ℝ) * r := by positivity
  have hdr_lt1 : (d : ℝ) * r < 1 := (lt_div_iff₀' hd_pos).mp hr.2
  have hsum_all := summable_graalTerm hd hr0 hr.2
  have hsum_tail : Summable (fun m : ℕ ↦ graalTerm d r (m + 2)) :=
    (summable_nat_add_iff 2).mpr hsum_all
  have hsplit : graalSeries d r =
      graalTerm d r 0 + graalTerm d r 1 + ∑' m : ℕ, graalTerm d r (m + 2) := by
    rw [graalSeries_def, ← hsum_all.sum_add_tsum_nat_add 2, Finset.sum_range_succ,
      Finset.sum_range_one]
  have hgeom_sum : Summable (fun m : ℕ ↦ ((d : ℝ) * r) ^ (m + 3)) :=
    ((summable_nat_add_iff 3).mpr (summable_geometric_of_lt_one hdr_nn hdr_lt1))
  have hgeom_val : ∑' m : ℕ, ((d : ℝ) * r) ^ (m + 3) =
      (d : ℝ) ^ 3 * r ^ 3 / (1 - (d : ℝ) * r) := by
    have hshift : (fun m : ℕ ↦ ((d : ℝ) * r) ^ (m + 3)) =
        fun m : ℕ ↦ ((d : ℝ) * r) ^ 3 * ((d : ℝ) * r) ^ m := by
      ext m; rw [pow_add, mul_comm]
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hdr_nn hdr_lt1, mul_pow]
    ring
  have hsum_low : Summable (fun m : ℕ ↦ (1 - r - r ^ 2) * ((d : ℝ) * r) ^ (m + 3)) :=
    hgeom_sum.mul_left _
  have hsum_high : Summable (fun m : ℕ ↦ (1 - r) * (1 - r ^ 2) * ((d : ℝ) * r) ^ (m + 3)) :=
    hgeom_sum.mul_left _
  have hterm_bounds (m : ℕ) :
      (1 - r - r ^ 2) * ((d : ℝ) * r) ^ (m + 3) ≤ graalTerm d r (m + 2) ∧
        graalTerm d r (m + 2) ≤ (1 - r) * (1 - r ^ 2) * ((d : ℝ) * r) ^ (m + 3) := by
    have hm3 : 3 ≤ m + 3 := by omega
    have hprod_low : 1 - r - r ^ 2 ≤ ∏ i ∈ Ico 1 (m + 3), (1 - r ^ i) :=
      (one_sub_r_sub_r_sq_lt_add_pow hr.1 (m + 3)).le.trans
        (one_sub_r_sub_r_sq_add_pow_le_prod hr0 hr1.le hm3)
    have hprod_high : ∏ i ∈ Ico 1 (m + 3), (1 - r ^ i) ≤ (1 - r) * (1 - r ^ 2) :=
      prod_one_sub_pow_le hr0 hr1.le hm3
    have hpow_nn : 0 ≤ ((d : ℝ) * r) ^ (m + 3) := pow_nonneg hdr_nn _
    have hterm_eq : graalTerm d r (m + 2) =
        (∏ i ∈ Ico 1 (m + 3), (1 - r ^ i)) * ((d : ℝ) * r) ^ (m + 3) := by
      rw [graalTerm_def, show m + 2 + 1 = m + 3 by omega, mul_pow]; ring
    rw [hterm_eq]
    exact ⟨mul_le_mul_of_nonneg_right hprod_low hpow_nn,
      mul_le_mul_of_nonneg_right hprod_high hpow_nn⟩
  have htail_low : (1 - r - r ^ 2) * ((d : ℝ) ^ 3 * r ^ 3 / (1 - (d : ℝ) * r)) ≤
      ∑' m : ℕ, graalTerm d r (m + 2) := by
    calc (1 - r - r ^ 2) * ((d : ℝ) ^ 3 * r ^ 3 / (1 - (d : ℝ) * r))
        = ∑' m : ℕ, (1 - r - r ^ 2) * ((d : ℝ) * r) ^ (m + 3) := by
            rw [tsum_mul_left, hgeom_val]
      _ ≤ ∑' m : ℕ, graalTerm d r (m + 2) :=
            hsum_low.tsum_le_tsum (fun m ↦ (hterm_bounds m).1) hsum_tail
  have htail_high : ∑' m : ℕ, graalTerm d r (m + 2) ≤
      (1 - r) * (1 - r ^ 2) * ((d : ℝ) ^ 3 * r ^ 3 / (1 - (d : ℝ) * r)) := by
    calc ∑' m : ℕ, graalTerm d r (m + 2)
        ≤ ∑' m : ℕ, (1 - r) * (1 - r ^ 2) * ((d : ℝ) * r) ^ (m + 3) :=
            hsum_tail.tsum_le_tsum (fun m ↦ (hterm_bounds m).2) hsum_high
      _ = (1 - r) * (1 - r ^ 2) * ((d : ℝ) ^ 3 * r ^ 3 / (1 - (d : ℝ) * r)) := by
            rw [tsum_mul_left, hgeom_val]
  rw [hsplit, graalTerm_zero, graalTerm_one, seriesLowerBound, seriesUpperBound]
  refine ⟨by linarith, by linarith⟩

/-- Algebraic equivalence `seriesLowerBound d r ≤ 1 ↔ 0 ≤ polyU d r` for $r < 1/d$. -/
theorem seriesLowerBound_le_one_iff {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : r < 1 / (d : ℝ)) :
    seriesLowerBound d r ≤ 1 ↔ 0 ≤ polyU d r := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr_lt1 : (d : ℝ) * r < 1 := (lt_div_iff₀' hd_pos).mp hr
  have hden_pos : 0 < 1 - (d : ℝ) * r := sub_pos.mpr hdr_lt1
  have hid : (1 - (d : ℝ) * r) * (seriesLowerBound d r - 1) = -(polyU d r) := by
    rw [seriesLowerBound, polyU_def]; field_simp [hden_pos.ne']; ring
  constructor
  · intro h
    have h1 : (1 - (d : ℝ) * r) * (seriesLowerBound d r - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hden_pos.le (sub_nonpos.mpr h)
    linarith
  · intro h
    have h1 : (1 - (d : ℝ) * r) * (seriesLowerBound d r - 1) ≤ 0 := by linarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h1 hden_pos)

/-- Algebraic equivalence `1 ≤ seriesUpperBound d r ↔ polyL d r ≤ 0` for $r < 1/d$. -/
theorem one_le_seriesUpperBound_iff {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : r < 1 / (d : ℝ)) :
    1 ≤ seriesUpperBound d r ↔ polyL d r ≤ 0 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr_lt1 : (d : ℝ) * r < 1 := (lt_div_iff₀' hd_pos).mp hr
  have hden_pos : 0 < 1 - (d : ℝ) * r := sub_pos.mpr hdr_lt1
  have hid : (1 - (d : ℝ) * r) * (seriesUpperBound d r - 1) = -(polyL d r) := by
    rw [seriesUpperBound, polyL_def]; field_simp [hden_pos.ne']; ring
  constructor
  · intro h
    have h1 : 0 ≤ (1 - (d : ℝ) * r) * (seriesUpperBound d r - 1) :=
      mul_nonneg hden_pos.le (sub_nonneg.mpr h)
    linarith
  · intro h
    have h1 : 0 ≤ (1 - (d : ℝ) * r) * (seriesUpperBound d r - 1) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hden_pos)

/-- **Proposition 3**:
if $r \in (0, 1/d)$ satisfies $\mathrm{graalSeries}\,d\,r = 1$, then the unique root
$\underline{r}(d)$ of $L$ in $(0, 1/d)$ satisfies $\underline{r}(d) \le r$. -/
theorem root_polyL_le_of_graalSeries_eq_one {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hgraal : graalSeries d r = 1)
    {rL0 : ℝ} (hrL0 : rL0 ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hrootL : polyL d rL0 = 0) :
    rL0 ≤ r := by
  have hsup : 1 ≤ seriesUpperBound d r := by
    rw [← hgraal]
    exact (seriesLowerBound_le_graalSeries_le_seriesUpperBound hd hr).2
  have hpoly : polyL d r ≤ 0 := (one_le_seriesUpperBound_iff hd hr.2).mp hsup
  by_contra hlt
  push Not at hlt
  have hgt := strictAntiOn_polyL hd ⟨hr.1.le, hr.2.le⟩ ⟨hrL0.1.le, hrL0.2.le⟩ hlt
  linarith

/-- **Proposition 3**:
if $r \in (0, 1/d)$ satisfies $\mathrm{graalSeries}\,d\,r = 1$, then the unique root
$\overline{r}(d)$ of $U$ in $(0, 1/d)$ satisfies $r \le \overline{r}(d)$. -/
theorem le_root_polyU_of_graalSeries_eq_one {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hgraal : graalSeries d r = 1)
    {rU0 : ℝ} (hrU0 : rU0 ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hrootU : polyU d rU0 = 0) :
    r ≤ rU0 := by
  have hinf : seriesLowerBound d r ≤ 1 := by
    rw [← hgraal]
    exact (seriesLowerBound_le_graalSeries_le_seriesUpperBound hd hr).1
  have hpoly : 0 ≤ polyU d r := (seriesLowerBound_le_one_iff hd hr.2).mp hinf
  by_contra hlt
  push Not at hlt
  have hrU0_lt_rU : rU0 < explicitRU d := by
    by_contra hge
    push Not at hge
    have hneg := polyU_neg_of_mem_Icc_explicitRU hd ⟨hge, hrU0.2.le⟩
    linarith
  by_cases hr_le : r ≤ explicitRU d
  · have hlt_val := strictAntiOn_polyU_Icc_explicitRU hd ⟨hrU0.1.le, hrU0_lt_rU.le⟩
      ⟨hr.1.le, hr_le⟩ hlt
    linarith
  · push Not at hr_le
    have hneg := polyU_neg_of_mem_Icc_explicitRU hd ⟨hr_le.le, hr.2.le⟩
    linarith

end PolynomialBounds
end Papers.arxiv_2206_13695
