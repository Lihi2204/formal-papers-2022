module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "An approximate
   proximal numerical procedure concerning the generalized method of lines", arXiv:2205.15910
   (v1), https://arxiv.org/abs/2205.15910. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polar Ginzburg–Landau Asymptotics and Truncated Symbolic Jet Iteration

This module formalizes the equilibrium asymptotic root analysis and the symbolic radial-line
discretization for the polar/annular Ginzburg–Landau boundary value problem from
Fabio Silva Botelho, *"An approximate proximal numerical procedure concerning the generalized
method of lines"*, `arXiv:2205.15910v1`.

## Main declarations

- `equilibriumCubic`: the algebraic equilibrium polynomial $P(u) = u^3 - u - 1$ governing the
  singular-limit plateau as $\varepsilon \to 0^+$.
- `equilibriumCubic_strictMonoOn`, `equilibriumCubic_neg_of_le_one`,
  `existsUnique_equilibriumCubic_root`, `equilibriumCubic_root_bracket`, and
  `equilibriumCubic_root_approx`: existence, uniqueness, and decimal bracketing
  $1.3247 < u_* < 1.3248$ of the unique real root $u_*$ of $u^3 - u - 1 = 0$.
- `annularOpenDomain`, `annularClosedDomain`, `polarGinzburgLandauOp`, `radialStep`, and
  `radialGridPoint`: the annular domain $\Omega = [1, 2] \times [0, 2\pi]$, the polar
  Ginzburg–Landau differential operator, and the uniform radial grid $r_i = 1 + i / N$.
- `TruncatedJet`: the 8-dimensional commutative $\mathbb{R}$-algebra
  $\mathbb{R}[X, Y] / (X^4, Y^2)$ spanned by $\{1, u_f, u_f^2, u_f^3, u_f'', u_f u_f'',
  u_f^2 u_f'', u_f^3 u_f''\}$, equipped with generators `ufJet`, `ufD2Jet`, canonical polynomial
  quotient homomorphism `ofMvPolynomial`, evaluation linear form `evalJet`, and the truncated
  angular second-derivative linear operator `angularDeriv2`.
- `polarCoeffA`, `polarCoeffB`, `polarCoeffC`, `polarBackwardStep`, `polarBackwardSweep`,
  `polarOuterIterate`, `polarSweep_eightTerm_expansion`, and `polarOuterIterate_one_lastInterior`:
  the forward recurrence, backward radial sweep, and invariance of the closed 8-monomial jet
  representation across all outer iterations.

## Source correspondence

- Remarks on the singular limit $u_* \approx 1.3247$ solving $u^3 - u - 1 = 0$:
  `Numerical-LG-May-2022.tex`, lines 147 and 317 (`\begin{obe}`).
- Section 4 (`\section{A general proximal explicit approach}`): polar Ginzburg–Landau BVP on
  $\Omega = \{(r, \theta) \in \mathbb{R}^2 : 1 \le r \le 2,\, 0 \le \theta \le 2\pi\}$ and
  symbolic iteration on truncated series in $(u_f, u_f', u_f'', u_f''', u_f'''')$,
  `Numerical-LG-May-2022.tex`, lines 150–318.

## Formalization Notes

- In `Numerical-LG-May-2022.tex`, line 155, the display PDE prints an extraneous factor $u$
  immediately after the parentheses around the polar Laplacian; the discretized iteration on
  lines 206–215 uses the standard linear polar Laplacian
  $-\varepsilon(\partial_r^2 u + r^{-1}\partial_r u + r^{-2}\partial_\theta^2 u) +
  \alpha u^3 - \beta u$.
- In `Numerical-LG-May-2022.tex`, line 241, the seventh monomial of $u[10](x)$ for
  $\varepsilon = 0.1$ is printed as $u_f[x]^2 u_f'[x]$, whereas the truncation rules and the
  corresponding expressions for $u[20](x)$ through $u[90](x)$ (lines 244–315) all carry
  $u_f[x]^2 u_f''[x]$.
-/

public section

namespace Papers.arxiv_2205_15910

/-! ### Part A: Equilibrium Cubic and Singular-Limit Root -/

/-- The equilibrium cubic polynomial $P(u) = u^3 - u - 1$ whose unique real root
$u_* \approx 1.3247$ describes the interior plateau of solutions as $\varepsilon \to 0^+$. -/
@[expose] def equilibriumCubic (u : ℝ) : ℝ :=
  u ^ 3 - u - 1

/-- Unfolding lemma for `equilibriumCubic`. -/
theorem equilibriumCubic_def : equilibriumCubic = fun u ↦ u ^ 3 - u - 1 :=
  rfl

/-- Evaluation of `equilibriumCubic` at a real number. -/
@[simp, grind =]
theorem equilibriumCubic_apply (u : ℝ) : equilibriumCubic u = u ^ 3 - u - 1 :=
  rfl

/-- `equilibriumCubic` is strictly increasing on $[1, \infty)$. -/
theorem equilibriumCubic_strictMonoOn : StrictMonoOn equilibriumCubic (Set.Ici 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [equilibriumCubic_apply]
  have hdiff : y ^ 3 - y - 1 - (x ^ 3 - x - 1) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by
    ring
  have hpos1 : 0 < y - x := sub_pos.mpr hxy
  have hpos2 : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by
    nlinarith
  linarith [mul_pos hpos1 hpos2]

/-- `equilibriumCubic` is strictly negative for all $u \le 1$. -/
theorem equilibriumCubic_neg_of_le_one {u : ℝ} (hu : u ≤ 1) : equilibriumCubic u < 0 := by
  simp only [equilibriumCubic_apply]
  by_cases hu3 : -3 < u
  · have hid : -4 * (u ^ 3 - u - 1) = (2 * u + 1) ^ 2 * (1 - u) + (u + 3) := by
      ring
    have hsq : 0 ≤ (2 * u + 1) ^ 2 * (1 - u) := by
      positivity
    linarith
  · push Not at hu3
    have hid : u ^ 3 - u - 1 = u * (u ^ 2 - 1) - 1 := by
      ring
    have hprod : u * (u ^ 2 - 1) ≤ 0 := by
      nlinarith
    linarith

private theorem equilibriumCubic_lower_neg : equilibriumCubic (13247 / 10000) < 0 := by
  simp only [equilibriumCubic_apply]
  norm_num

private theorem equilibriumCubic_upper_pos : 0 < equilibriumCubic (13248 / 10000) := by
  simp only [equilibriumCubic_apply]
  norm_num

/-- There exists a unique real root $u_* \in \mathbb{R}$ of $u^3 - u - 1 = 0$. -/
theorem existsUnique_equilibriumCubic_root : ∃! u : ℝ, equilibriumCubic u = 0 := by
  have hcont : ContinuousOn equilibriumCubic (Set.Icc (13247 / 10000) (13248 / 10000)) := by
    rw [equilibriumCubic_def]
    fun_prop
  have hle : (13247 / 10000 : ℝ) ≤ 13248 / 10000 := by
    norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (equilibriumCubic (13247 / 10000))
      (equilibriumCubic (13248 / 10000)) :=
    ⟨le_of_lt equilibriumCubic_lower_neg, le_of_lt equilibriumCubic_upper_pos⟩
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc hle hcont hmem
  refine ⟨u, hu0, fun v hv0 ↦ ?_⟩
  have hu1 : (1 : ℝ) ≤ u := by
    linarith [huIcc.1]
  have hv1 : (1 : ℝ) ≤ v := by
    by_contra hlt
    push Not at hlt
    linarith [equilibriumCubic_neg_of_le_one (le_of_lt hlt)]
  exact equilibriumCubic_strictMonoOn.injOn hv1 hu1 (hv0.trans hu0.symm)

/-- Any real root of $u^3 - u - 1 = 0$ satisfies $1.3247 < u < 1.3248$. -/
theorem equilibriumCubic_root_bracket {u : ℝ} (hu : equilibriumCubic u = 0) :
    (13247 / 10000 : ℝ) < u ∧ u < (13248 / 10000 : ℝ) := by
  have hu1 : (1 : ℝ) ≤ u := by
    by_contra hlt
    push Not at hlt
    linarith [equilibriumCubic_neg_of_le_one (le_of_lt hlt)]
  have hlo1 : (1 : ℝ) ≤ 13247 / 10000 := by
    norm_num
  have hhi1 : (1 : ℝ) ≤ 13248 / 10000 := by
    norm_num
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hmono := equilibriumCubic_strictMonoOn.monotoneOn hu1 hlo1 hle
    linarith [equilibriumCubic_lower_neg]
  · by_contra hge
    push Not at hge
    have hmono := equilibriumCubic_strictMonoOn.monotoneOn hhi1 hu1 hge
    linarith [equilibriumCubic_upper_pos]

/-- Any real root of $u^3 - u - 1 = 0$ approximates $1.3247$ to within $10^{-4}$. -/
theorem equilibriumCubic_root_approx {u : ℝ} (hu : equilibriumCubic u = 0) :
    |u - 13247 / 10000| < 1 / 10000 := by
  obtain ⟨hlo, hhi⟩ := equilibriumCubic_root_bracket hu
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Part B: Polar Annular Domain, Operator, and Radial Grid -/

/-- The open polar annular parameter domain $(1, 2) \times (0, 2\pi)$ for $(r, \theta)$. -/
@[expose] def annularOpenDomain : Set (ℝ × ℝ) :=
  {p | 1 < p.1 ∧ p.1 < 2 ∧ 0 < p.2 ∧ p.2 < 2 * Real.pi}

/-- Membership characterization for `annularOpenDomain`. -/
@[simp, grind =]
theorem mem_annularOpenDomain_iff (p : ℝ × ℝ) :
    p ∈ annularOpenDomain ↔ 1 < p.1 ∧ p.1 < 2 ∧ 0 < p.2 ∧ p.2 < 2 * Real.pi :=
  Iff.rfl

/-- The closed polar annular parameter domain $[1, 2] \times [0, 2\pi]$ for $(r, \theta)$. -/
@[expose] def annularClosedDomain : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * Real.pi}

/-- Membership characterization for `annularClosedDomain`. -/
@[simp, grind =]
theorem mem_annularClosedDomain_iff (p : ℝ × ℝ) :
    p ∈ annularClosedDomain ↔ 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * Real.pi :=
  Iff.rfl

/-- The polar Ginzburg–Landau differential operator
$-\varepsilon(\partial_r^2 u + r^{-1}\partial_r u + r^{-2}\partial_\theta^2 u) +
\alpha u^3 - \beta u$ evaluated at $(r, \theta)$. -/
@[expose] noncomputable def polarGinzburgLandauOp (ε α β : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -ε * (iteratedDeriv 2 (fun s ↦ u (s, p.2)) p.1 +
    (1 / p.1) * deriv (fun s ↦ u (s, p.2)) p.1 +
    (1 / p.1 ^ 2) * iteratedDeriv 2 (fun φ ↦ u (p.1, φ)) p.2) +
    α * (u p) ^ 3 - β * u p

/-- Evaluation formula for `polarGinzburgLandauOp`. -/
@[simp]
theorem polarGinzburgLandauOp_apply (ε α β : ℝ) (u : ℝ × ℝ → ℝ) (r θ : ℝ) :
    polarGinzburgLandauOp ε α β u (r, θ) =
      -ε * (iteratedDeriv 2 (fun s ↦ u (s, θ)) r +
        (1 / r) * deriv (fun s ↦ u (s, θ)) r +
        (1 / r ^ 2) * iteratedDeriv 2 (fun φ ↦ u (r, φ)) θ) +
        α * (u (r, θ)) ^ 3 - β * u (r, θ) :=
  rfl

/-- Uniform radial mesh spacing $d = 1 / N$ on $[1, 2]$ with $N$ subdivisions. -/
@[expose] noncomputable def radialStep (N : ℕ) : ℝ :=
  1 / (N : ℝ)

/-- Evaluation formula for `radialStep`. -/
@[simp, grind =]
theorem radialStep_apply (N : ℕ) : radialStep N = 1 / (N : ℝ) :=
  rfl

/-- Radial grid coordinate $r_i = 1 + i (1 / N)$ on $[1, 2]$. -/
@[expose] noncomputable def radialGridPoint (N i : ℕ) : ℝ :=
  1 + (i : ℝ) * (1 / (N : ℝ))

/-- Evaluation formula for `radialGridPoint`. -/
@[simp, grind =]
theorem radialGridPoint_apply (N i : ℕ) :
    radialGridPoint N i = 1 + (i : ℝ) * (1 / (N : ℝ)) :=
  rfl

/-- Every radial grid point satisfies $1 \le r_i$. -/
theorem one_le_radialGridPoint (N i : ℕ) : 1 ≤ radialGridPoint N i := by
  simp only [radialGridPoint_apply]
  have hnonneg : 0 ≤ (i : ℝ) * (1 / (N : ℝ)) := by
    positivity
  linarith

/-- Every radial grid point is strictly positive. -/
theorem radialGridPoint_pos (N i : ℕ) : 0 < radialGridPoint N i := by
  linarith [one_le_radialGridPoint N i]

/-- For $N > 0$ and $0 \le i \le N$, the radial grid point satisfies $r_i \le 2$. -/
theorem radialGridPoint_le_two {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    radialGridPoint N i ≤ 2 := by
  simp only [radialGridPoint_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hile : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
  have hfrac : (i : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hNpos]
    exact hile
  linarith

/-! ### Part C: Closed 8-Monomial Truncated Symbolic Jet Algebra -/

/-- The 8-dimensional truncated symbolic jet algebra $\mathbb{R}[X, Y] / (X^4, Y^2)$ where $X$
represents the outer boundary trace $u_f(\theta)$ and $Y$ represents its second angular derivative
$u_f''(\theta)$, matching the Mathematica truncation
`Series[..., {uf[x], 0, 3}, {uf'[x], 0, 1}, {uf''[x], 0, 1}, {uf'''[x], 0, 0}, {uf''''[x], 0, 0}]`
on series containing no odd-order derivatives. -/
@[ext]
structure TruncatedJet where
  /-- Coefficient of $1$. -/
  c00 : ℝ
  /-- Coefficient of $u_f$. -/
  c10 : ℝ
  /-- Coefficient of $u_f^2$. -/
  c20 : ℝ
  /-- Coefficient of $u_f^3$. -/
  c30 : ℝ
  /-- Coefficient of $u_f''$. -/
  c01 : ℝ
  /-- Coefficient of $u_f u_f''$. -/
  c11 : ℝ
  /-- Coefficient of $u_f^2 u_f''$. -/
  c21 : ℝ
  /-- Coefficient of $u_f^3 u_f''$. -/
  c31 : ℝ

/-- Additive identity in `TruncatedJet`. -/
@[expose] def jetZero : TruncatedJet :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Multiplicative identity in `TruncatedJet`. -/
@[expose] def jetOne : TruncatedJet :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise addition in `TruncatedJet`. -/
@[expose] def jetAdd (a b : TruncatedJet) : TruncatedJet :=
  ⟨a.c00 + b.c00, a.c10 + b.c10, a.c20 + b.c20, a.c30 + b.c30,
   a.c01 + b.c01, a.c11 + b.c11, a.c21 + b.c21, a.c31 + b.c31⟩

/-- Componentwise negation in `TruncatedJet`. -/
@[expose] def jetNeg (a : TruncatedJet) : TruncatedJet :=
  ⟨-a.c00, -a.c10, -a.c20, -a.c30, -a.c01, -a.c11, -a.c21, -a.c31⟩

/-- Componentwise subtraction in `TruncatedJet`. -/
@[expose] def jetSub (a b : TruncatedJet) : TruncatedJet :=
  ⟨a.c00 - b.c00, a.c10 - b.c10, a.c20 - b.c20, a.c30 - b.c30,
   a.c01 - b.c01, a.c11 - b.c11, a.c21 - b.c21, a.c31 - b.c31⟩

/-- Real scalar multiplication in `TruncatedJet`. -/
@[expose] def jetSmul (r : ℝ) (a : TruncatedJet) : TruncatedJet :=
  ⟨r * a.c00, r * a.c10, r * a.c20, r * a.c30,
   r * a.c01, r * a.c11, r * a.c21, r * a.c31⟩

/-- Truncated multiplication modulo $(u_f^4, (u_f'')^2)$ in `TruncatedJet`. -/
@[expose] def jetMul (a b : TruncatedJet) : TruncatedJet :=
  ⟨a.c00 * b.c00,
   a.c00 * b.c10 + a.c10 * b.c00,
   a.c00 * b.c20 + a.c10 * b.c10 + a.c20 * b.c00,
   a.c00 * b.c30 + a.c10 * b.c20 + a.c20 * b.c10 + a.c30 * b.c00,
   a.c00 * b.c01 + a.c01 * b.c00,
   a.c00 * b.c11 + a.c10 * b.c01 + a.c01 * b.c10 + a.c11 * b.c00,
   a.c00 * b.c21 + a.c10 * b.c11 + a.c20 * b.c01 + a.c01 * b.c20 + a.c11 * b.c10 + a.c21 * b.c00,
   a.c00 * b.c31 + a.c10 * b.c21 + a.c20 * b.c11 + a.c30 * b.c01 +
     a.c01 * b.c30 + a.c11 * b.c20 + a.c21 * b.c10 + a.c31 * b.c00⟩

instance : Zero TruncatedJet := ⟨jetZero⟩
instance : One TruncatedJet := ⟨jetOne⟩
instance : Add TruncatedJet := ⟨jetAdd⟩
instance : Neg TruncatedJet := ⟨jetNeg⟩
instance : Sub TruncatedJet := ⟨jetSub⟩
instance : Mul TruncatedJet := ⟨jetMul⟩
instance : SMul ℝ TruncatedJet := ⟨jetSmul⟩

@[simp] theorem TruncatedJet.zero_c00 : (0 : TruncatedJet).c00 = 0 := rfl
@[simp] theorem TruncatedJet.zero_c10 : (0 : TruncatedJet).c10 = 0 := rfl
@[simp] theorem TruncatedJet.zero_c20 : (0 : TruncatedJet).c20 = 0 := rfl
@[simp] theorem TruncatedJet.zero_c30 : (0 : TruncatedJet).c30 = 0 := rfl
@[simp] theorem TruncatedJet.zero_c01 : (0 : TruncatedJet).c01 = 0 := rfl
@[simp] theorem TruncatedJet.zero_c11 : (0 : TruncatedJet).c11 = 0 := rfl
@[simp] theorem TruncatedJet.zero_c21 : (0 : TruncatedJet).c21 = 0 := rfl
@[simp] theorem TruncatedJet.zero_c31 : (0 : TruncatedJet).c31 = 0 := rfl

@[simp] theorem TruncatedJet.one_c00 : (1 : TruncatedJet).c00 = 1 := rfl
@[simp] theorem TruncatedJet.one_c10 : (1 : TruncatedJet).c10 = 0 := rfl
@[simp] theorem TruncatedJet.one_c20 : (1 : TruncatedJet).c20 = 0 := rfl
@[simp] theorem TruncatedJet.one_c30 : (1 : TruncatedJet).c30 = 0 := rfl
@[simp] theorem TruncatedJet.one_c01 : (1 : TruncatedJet).c01 = 0 := rfl
@[simp] theorem TruncatedJet.one_c11 : (1 : TruncatedJet).c11 = 0 := rfl
@[simp] theorem TruncatedJet.one_c21 : (1 : TruncatedJet).c21 = 0 := rfl
@[simp] theorem TruncatedJet.one_c31 : (1 : TruncatedJet).c31 = 0 := rfl

@[simp] theorem TruncatedJet.add_c00 (a b : TruncatedJet) : (a + b).c00 = a.c00 + b.c00 := rfl
@[simp] theorem TruncatedJet.add_c10 (a b : TruncatedJet) : (a + b).c10 = a.c10 + b.c10 := rfl
@[simp] theorem TruncatedJet.add_c20 (a b : TruncatedJet) : (a + b).c20 = a.c20 + b.c20 := rfl
@[simp] theorem TruncatedJet.add_c30 (a b : TruncatedJet) : (a + b).c30 = a.c30 + b.c30 := rfl
@[simp] theorem TruncatedJet.add_c01 (a b : TruncatedJet) : (a + b).c01 = a.c01 + b.c01 := rfl
@[simp] theorem TruncatedJet.add_c11 (a b : TruncatedJet) : (a + b).c11 = a.c11 + b.c11 := rfl
@[simp] theorem TruncatedJet.add_c21 (a b : TruncatedJet) : (a + b).c21 = a.c21 + b.c21 := rfl
@[simp] theorem TruncatedJet.add_c31 (a b : TruncatedJet) : (a + b).c31 = a.c31 + b.c31 := rfl

@[simp] theorem TruncatedJet.neg_c00 (a : TruncatedJet) : (-a).c00 = -a.c00 := rfl
@[simp] theorem TruncatedJet.neg_c10 (a : TruncatedJet) : (-a).c10 = -a.c10 := rfl
@[simp] theorem TruncatedJet.neg_c20 (a : TruncatedJet) : (-a).c20 = -a.c20 := rfl
@[simp] theorem TruncatedJet.neg_c30 (a : TruncatedJet) : (-a).c30 = -a.c30 := rfl
@[simp] theorem TruncatedJet.neg_c01 (a : TruncatedJet) : (-a).c01 = -a.c01 := rfl
@[simp] theorem TruncatedJet.neg_c11 (a : TruncatedJet) : (-a).c11 = -a.c11 := rfl
@[simp] theorem TruncatedJet.neg_c21 (a : TruncatedJet) : (-a).c21 = -a.c21 := rfl
@[simp] theorem TruncatedJet.neg_c31 (a : TruncatedJet) : (-a).c31 = -a.c31 := rfl

@[simp] theorem TruncatedJet.sub_c00 (a b : TruncatedJet) : (a - b).c00 = a.c00 - b.c00 := rfl
@[simp] theorem TruncatedJet.sub_c10 (a b : TruncatedJet) : (a - b).c10 = a.c10 - b.c10 := rfl
@[simp] theorem TruncatedJet.sub_c20 (a b : TruncatedJet) : (a - b).c20 = a.c20 - b.c20 := rfl
@[simp] theorem TruncatedJet.sub_c30 (a b : TruncatedJet) : (a - b).c30 = a.c30 - b.c30 := rfl
@[simp] theorem TruncatedJet.sub_c01 (a b : TruncatedJet) : (a - b).c01 = a.c01 - b.c01 := rfl
@[simp] theorem TruncatedJet.sub_c11 (a b : TruncatedJet) : (a - b).c11 = a.c11 - b.c11 := rfl
@[simp] theorem TruncatedJet.sub_c21 (a b : TruncatedJet) : (a - b).c21 = a.c21 - b.c21 := rfl
@[simp] theorem TruncatedJet.sub_c31 (a b : TruncatedJet) : (a - b).c31 = a.c31 - b.c31 := rfl

@[simp] theorem TruncatedJet.smul_c00 (r : ℝ) (a : TruncatedJet) : (r • a).c00 = r * a.c00 := rfl
@[simp] theorem TruncatedJet.smul_c10 (r : ℝ) (a : TruncatedJet) : (r • a).c10 = r * a.c10 := rfl
@[simp] theorem TruncatedJet.smul_c20 (r : ℝ) (a : TruncatedJet) : (r • a).c20 = r * a.c20 := rfl
@[simp] theorem TruncatedJet.smul_c30 (r : ℝ) (a : TruncatedJet) : (r • a).c30 = r * a.c30 := rfl
@[simp] theorem TruncatedJet.smul_c01 (r : ℝ) (a : TruncatedJet) : (r • a).c01 = r * a.c01 := rfl
@[simp] theorem TruncatedJet.smul_c11 (r : ℝ) (a : TruncatedJet) : (r • a).c11 = r * a.c11 := rfl
@[simp] theorem TruncatedJet.smul_c21 (r : ℝ) (a : TruncatedJet) : (r • a).c21 = r * a.c21 := rfl
@[simp] theorem TruncatedJet.smul_c31 (r : ℝ) (a : TruncatedJet) : (r • a).c31 = r * a.c31 := rfl

@[simp] theorem TruncatedJet.mul_c00 (a b : TruncatedJet) :
    (a * b).c00 = a.c00 * b.c00 := rfl
@[simp] theorem TruncatedJet.mul_c10 (a b : TruncatedJet) :
    (a * b).c10 = a.c00 * b.c10 + a.c10 * b.c00 := rfl
@[simp] theorem TruncatedJet.mul_c20 (a b : TruncatedJet) :
    (a * b).c20 = a.c00 * b.c20 + a.c10 * b.c10 + a.c20 * b.c00 := rfl
@[simp] theorem TruncatedJet.mul_c30 (a b : TruncatedJet) :
    (a * b).c30 = a.c00 * b.c30 + a.c10 * b.c20 + a.c20 * b.c10 + a.c30 * b.c00 := rfl
@[simp] theorem TruncatedJet.mul_c01 (a b : TruncatedJet) :
    (a * b).c01 = a.c00 * b.c01 + a.c01 * b.c00 := rfl
@[simp] theorem TruncatedJet.mul_c11 (a b : TruncatedJet) :
    (a * b).c11 = a.c00 * b.c11 + a.c10 * b.c01 + a.c01 * b.c10 + a.c11 * b.c00 := rfl
@[simp] theorem TruncatedJet.mul_c21 (a b : TruncatedJet) :
    (a * b).c21 = a.c00 * b.c21 + a.c10 * b.c11 + a.c20 * b.c01 +
      a.c01 * b.c20 + a.c11 * b.c10 + a.c21 * b.c00 := rfl
@[simp] theorem TruncatedJet.mul_c31 (a b : TruncatedJet) :
    (a * b).c31 = a.c00 * b.c31 + a.c10 * b.c21 + a.c20 * b.c11 + a.c30 * b.c01 +
      a.c01 * b.c30 + a.c11 * b.c20 + a.c21 * b.c10 + a.c31 * b.c00 := rfl

instance : CommRing TruncatedJet where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  mul_assoc a b c := by
    ext <;> simp only [TruncatedJet.mul_c00, TruncatedJet.mul_c10, TruncatedJet.mul_c20,
      TruncatedJet.mul_c30, TruncatedJet.mul_c01, TruncatedJet.mul_c11, TruncatedJet.mul_c21,
      TruncatedJet.mul_c31] <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  left_distrib a b c := by
    ext <;> simp only [TruncatedJet.mul_c00, TruncatedJet.mul_c10, TruncatedJet.mul_c20,
      TruncatedJet.mul_c30, TruncatedJet.mul_c01, TruncatedJet.mul_c11, TruncatedJet.mul_c21,
      TruncatedJet.mul_c31, TruncatedJet.add_c00, TruncatedJet.add_c10, TruncatedJet.add_c20,
      TruncatedJet.add_c30, TruncatedJet.add_c01, TruncatedJet.add_c11, TruncatedJet.add_c21,
      TruncatedJet.add_c31] <;> ring
  right_distrib a b c := by
    ext <;> simp only [TruncatedJet.mul_c00, TruncatedJet.mul_c10, TruncatedJet.mul_c20,
      TruncatedJet.mul_c30, TruncatedJet.mul_c01, TruncatedJet.mul_c11, TruncatedJet.mul_c21,
      TruncatedJet.mul_c31, TruncatedJet.add_c00, TruncatedJet.add_c10, TruncatedJet.add_c20,
      TruncatedJet.add_c30, TruncatedJet.add_c01, TruncatedJet.add_c11, TruncatedJet.add_c21,
      TruncatedJet.add_c31] <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by
    ext <;> simp only [TruncatedJet.mul_c00, TruncatedJet.mul_c10, TruncatedJet.mul_c20,
      TruncatedJet.mul_c30, TruncatedJet.mul_c01, TruncatedJet.mul_c11, TruncatedJet.mul_c21,
      TruncatedJet.mul_c31] <;> ring
  natCast n := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩
  natCast_zero := by
    apply TruncatedJet.ext <;> simp
  natCast_succ n := by
    ext <;>
      simp only [Nat.cast_succ, TruncatedJet.add_c00, TruncatedJet.add_c10, TruncatedJet.add_c20,
        TruncatedJet.add_c30, TruncatedJet.add_c01, TruncatedJet.add_c11, TruncatedJet.add_c21,
        TruncatedJet.add_c31, TruncatedJet.one_c00, TruncatedJet.one_c10, TruncatedJet.one_c20,
        TruncatedJet.one_c30, TruncatedJet.one_c01, TruncatedJet.one_c11, TruncatedJet.one_c21,
        TruncatedJet.one_c31, add_zero]
  intCast z := ⟨z, 0, 0, 0, 0, 0, 0, 0⟩
  intCast_ofNat n := by
    apply TruncatedJet.ext
    · exact Int.cast_natCast n
    all_goals rfl
  intCast_negSucc n := by
    apply TruncatedJet.ext
    · simp only [Int.cast_negSucc, TruncatedJet.neg_c00]
      rfl
    all_goals
      simp only [TruncatedJet.neg_c10, TruncatedJet.neg_c20, TruncatedJet.neg_c30,
        TruncatedJet.neg_c01, TruncatedJet.neg_c11, TruncatedJet.neg_c21, TruncatedJet.neg_c31]
      exact neg_zero.symm

instance : Algebra ℝ TruncatedJet where
  algebraMap :=
    { toFun := fun r ↦ ⟨r, 0, 0, 0, 0, 0, 0, 0⟩
      map_one' := by
        apply TruncatedJet.ext <;> simp
      map_mul' := fun x y ↦ by
        apply TruncatedJet.ext <;> simp
      map_zero' := by
        apply TruncatedJet.ext <;> simp
      map_add' := fun x y ↦ by
        apply TruncatedJet.ext <;> simp }
  commutes' r a := by
    ext <;> simp [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> ring
  smul_def' r a := by
    ext <;> simp [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

@[simp] theorem TruncatedJet.algebraMap_c00 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c00 = r := rfl
@[simp] theorem TruncatedJet.algebraMap_c10 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c10 = 0 := rfl
@[simp] theorem TruncatedJet.algebraMap_c20 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c20 = 0 := rfl
@[simp] theorem TruncatedJet.algebraMap_c30 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c30 = 0 := rfl
@[simp] theorem TruncatedJet.algebraMap_c01 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c01 = 0 := rfl
@[simp] theorem TruncatedJet.algebraMap_c11 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c11 = 0 := rfl
@[simp] theorem TruncatedJet.algebraMap_c21 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c21 = 0 := rfl
@[simp] theorem TruncatedJet.algebraMap_c31 (r : ℝ) :
    (algebraMap ℝ TruncatedJet r).c31 = 0 := rfl

/-- The first jet generator $X$ representing the outer boundary function $u_f(\theta)$. -/
@[expose] def ufJet : TruncatedJet :=
  ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

/-- The second jet generator $Y$ representing the second angular derivative $u_f''(\theta)$. -/
@[expose] def ufD2Jet : TruncatedJet :=
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

@[simp] theorem ufJet_c00 : ufJet.c00 = 0 := rfl
@[simp] theorem ufJet_c10 : ufJet.c10 = 1 := rfl
@[simp] theorem ufJet_c20 : ufJet.c20 = 0 := rfl
@[simp] theorem ufJet_c30 : ufJet.c30 = 0 := rfl
@[simp] theorem ufJet_c01 : ufJet.c01 = 0 := rfl
@[simp] theorem ufJet_c11 : ufJet.c11 = 0 := rfl
@[simp] theorem ufJet_c21 : ufJet.c21 = 0 := rfl
@[simp] theorem ufJet_c31 : ufJet.c31 = 0 := rfl

@[simp] theorem ufD2Jet_c00 : ufD2Jet.c00 = 0 := rfl
@[simp] theorem ufD2Jet_c10 : ufD2Jet.c10 = 0 := rfl
@[simp] theorem ufD2Jet_c20 : ufD2Jet.c20 = 0 := rfl
@[simp] theorem ufD2Jet_c30 : ufD2Jet.c30 = 0 := rfl
@[simp] theorem ufD2Jet_c01 : ufD2Jet.c01 = 1 := rfl
@[simp] theorem ufD2Jet_c11 : ufD2Jet.c11 = 0 := rfl
@[simp] theorem ufD2Jet_c21 : ufD2Jet.c21 = 0 := rfl
@[simp] theorem ufD2Jet_c31 : ufD2Jet.c31 = 0 := rfl

private theorem ufJet_sq_eq : ufJet ^ 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ := by
  rw [sq]
  ext <;> simp

private theorem ufJet_cube_eq : ufJet ^ 3 = ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ := by
  rw [pow_succ, ufJet_sq_eq]
  ext <;> simp

/-- Nilpotency relation $X^4 = 0$ in `TruncatedJet`. -/
@[simp]
theorem ufJet_pow_four : ufJet ^ 4 = 0 := by
  rw [pow_succ, ufJet_cube_eq]
  ext <;> simp

/-- Nilpotency relation $Y^2 = 0$ in `TruncatedJet`. -/
@[simp]
theorem ufD2Jet_sq : ufD2Jet ^ 2 = 0 := by
  rw [sq]
  ext <;> simp

/-- Every element of `TruncatedJet` decomposes uniquely as an 8-term linear combination of
$1, X, X^2, X^3, Y, X Y, X^2 Y, X^3 Y$. -/
theorem TruncatedJet.eightTerm_decomp (j : TruncatedJet) :
    j = algebraMap ℝ TruncatedJet j.c00 +
        j.c10 • ufJet +
        j.c20 • ufJet ^ 2 +
        j.c30 • ufJet ^ 3 +
        j.c01 • ufD2Jet +
        j.c11 • (ufJet * ufD2Jet) +
        j.c21 • (ufJet ^ 2 * ufD2Jet) +
        j.c31 • (ufJet ^ 3 * ufD2Jet) := by
  rw [ufJet_sq_eq, ufJet_cube_eq]
  ext <;> simp

/-- Canonical polynomial quotient homomorphism $\mathbb{R}[X_0, X_1] \to+* \mathrm{TruncatedJet}$
sending $X_0 \mapsto X$ (`ufJet`) and $X_1 \mapsto Y$ (`ufD2Jet`). -/
@[expose] noncomputable def ofMvPolynomial : MvPolynomial (Fin 2) ℝ →+* TruncatedJet :=
  (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then ufJet else ufD2Jet)).toRingHom

/-- `ofMvPolynomial` sends the first indeterminate $X_0$ to `ufJet`. -/
@[simp]
theorem ofMvPolynomial_X_zero : ofMvPolynomial (MvPolynomial.X 0) = ufJet := by
  simp [ofMvPolynomial]

/-- `ofMvPolynomial` sends the second indeterminate $X_1$ to `ufD2Jet`. -/
@[simp]
theorem ofMvPolynomial_X_one : ofMvPolynomial (MvPolynomial.X 1) = ufD2Jet := by
  simp [ofMvPolynomial]

/-- `ofMvPolynomial` sends scalar constants to `algebraMap ℝ TruncatedJet`. -/
@[simp]
theorem ofMvPolynomial_C (r : ℝ) :
    ofMvPolynomial (MvPolynomial.C r) = algebraMap ℝ TruncatedJet r := by
  simp [ofMvPolynomial]

/-- The truncation ideal generator $X_0^4$ lies in the kernel of `ofMvPolynomial`. -/
theorem X_zero_pow_four_mem_ker_ofMvPolynomial :
    MvPolynomial.X 0 ^ 4 ∈ RingHom.ker ofMvPolynomial := by
  simp [RingHom.mem_ker]

/-- The truncation ideal generator $X_1^2$ lies in the kernel of `ofMvPolynomial`. -/
theorem X_one_sq_mem_ker_ofMvPolynomial :
    MvPolynomial.X 1 ^ 2 ∈ RingHom.ker ofMvPolynomial := by
  simp [RingHom.mem_ker]

/-- Canonical polynomial lift of a `TruncatedJet` into $\mathbb{R}[X_0, X_1]$. -/
@[expose] noncomputable def toMvPolynomial (j : TruncatedJet) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C j.c00 +
  MvPolynomial.C j.c10 * MvPolynomial.X 0 +
  MvPolynomial.C j.c20 * MvPolynomial.X 0 ^ 2 +
  MvPolynomial.C j.c30 * MvPolynomial.X 0 ^ 3 +
  MvPolynomial.C j.c01 * MvPolynomial.X 1 +
  MvPolynomial.C j.c11 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
  MvPolynomial.C j.c21 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
  MvPolynomial.C j.c31 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1)

/-- `toMvPolynomial` is a right inverse to `ofMvPolynomial`. -/
@[simp]
theorem ofMvPolynomial_toMvPolynomial (j : TruncatedJet) :
    ofMvPolynomial (toMvPolynomial j) = j := by
  rw [toMvPolynomial, map_add, map_add, map_add, map_add, map_add, map_add, map_add]
  simp only [map_mul, map_pow, ofMvPolynomial_C, ofMvPolynomial_X_zero, ofMvPolynomial_X_one]
  calc
    algebraMap ℝ TruncatedJet j.c00 +
        algebraMap ℝ TruncatedJet j.c10 * ufJet +
        algebraMap ℝ TruncatedJet j.c20 * ufJet ^ 2 +
        algebraMap ℝ TruncatedJet j.c30 * ufJet ^ 3 +
        algebraMap ℝ TruncatedJet j.c01 * ufD2Jet +
        algebraMap ℝ TruncatedJet j.c11 * (ufJet * ufD2Jet) +
        algebraMap ℝ TruncatedJet j.c21 * (ufJet ^ 2 * ufD2Jet) +
        algebraMap ℝ TruncatedJet j.c31 * (ufJet ^ 3 * ufD2Jet)
      = algebraMap ℝ TruncatedJet j.c00 +
          j.c10 • ufJet +
          j.c20 • ufJet ^ 2 +
          j.c30 • ufJet ^ 3 +
          j.c01 • ufD2Jet +
          j.c11 • (ufJet * ufD2Jet) +
          j.c21 • (ufJet ^ 2 * ufD2Jet) +
          j.c31 • (ufJet ^ 3 * ufD2Jet) := by
          simp [Algebra.smul_def]
    _ = j := (TruncatedJet.eightTerm_decomp j).symm

/-- `ofMvPolynomial` is surjective onto `TruncatedJet`. -/
theorem ofMvPolynomial_surjective : Function.Surjective ofMvPolynomial :=
  fun j ↦ ⟨toMvPolynomial j, ofMvPolynomial_toMvPolynomial j⟩

/-- Evaluation linear form on `TruncatedJet` substituting $(u_f, u_f'') = (u_{\mathrm{Val}},
u_{\mathrm{D2Val}})$, agreeing with bivariate polynomial evaluation on the 8-monomial representative
modulo $(u_{\mathrm{Val}}^4, u_{\mathrm{D2Val}}^2)$. -/
@[expose] def evalJet (uVal uD2Val : ℝ) : TruncatedJet →ₗ[ℝ] ℝ where
  toFun j :=
    j.c00 + j.c10 * uVal + j.c20 * uVal ^ 2 + j.c30 * uVal ^ 3 +
      (j.c01 + j.c11 * uVal + j.c21 * uVal ^ 2 + j.c31 * uVal ^ 3) * uD2Val
  map_add' a b := by
    simp only [TruncatedJet.add_c00, TruncatedJet.add_c10, TruncatedJet.add_c20,
      TruncatedJet.add_c30, TruncatedJet.add_c01, TruncatedJet.add_c11, TruncatedJet.add_c21,
      TruncatedJet.add_c31]
    ring
  map_smul' r a := by
    simp only [TruncatedJet.smul_c00, TruncatedJet.smul_c10, TruncatedJet.smul_c20,
      TruncatedJet.smul_c30, TruncatedJet.smul_c01, TruncatedJet.smul_c11, TruncatedJet.smul_c21,
      TruncatedJet.smul_c31, RingHom.id_apply]
    ring

/-- Evaluation formula for `evalJet`. -/
@[simp]
theorem evalJet_apply (uVal uD2Val : ℝ) (j : TruncatedJet) :
    evalJet uVal uD2Val j =
      j.c00 + j.c10 * uVal + j.c20 * uVal ^ 2 + j.c30 * uVal ^ 3 +
        (j.c01 + j.c11 * uVal + j.c21 * uVal ^ 2 + j.c31 * uVal ^ 3) * uD2Val :=
  rfl

/-- `evalJet` agrees with evaluating the canonical bivariate polynomial representative
`toMvPolynomial j` at $(u_{\mathrm{Val}}, u_{\mathrm{D2Val}})$. -/
theorem evalJet_eq_eval_toMvPolynomial (uVal uD2Val : ℝ) (j : TruncatedJet) :
    evalJet uVal uD2Val j =
      MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then uVal else uD2Val)
        (toMvPolynomial j) := by
  simp only [toMvPolynomial, evalJet_apply, map_add, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, ↓reduceIte, one_ne_zero]
  ring

/-- The truncated angular second-derivative operator $\partial_\theta^2$ on `TruncatedJet`,
sending $X^p \mapsto p X^{p-1} Y$ and $X^p Y \mapsto 0$ under the Mathematica series truncation
rules $\{u_f' \text{ deg } \le 1,\, u_f'' \text{ deg } \le 1,\, u_f''' = 0,\, u_f'''' = 0\}$. -/
@[expose] def angularDeriv2 : TruncatedJet →ₗ[ℝ] TruncatedJet where
  toFun j := ⟨0, 0, 0, 0, j.c10, 2 * j.c20, 3 * j.c30, 0⟩
  map_add' a b := by
    ext <;> simp <;> ring
  map_smul' r a := by
    ext <;> simp <;> ring

@[simp] theorem angularDeriv2_c00 (j : TruncatedJet) : (angularDeriv2 j).c00 = 0 := rfl
@[simp] theorem angularDeriv2_c10 (j : TruncatedJet) : (angularDeriv2 j).c10 = 0 := rfl
@[simp] theorem angularDeriv2_c20 (j : TruncatedJet) : (angularDeriv2 j).c20 = 0 := rfl
@[simp] theorem angularDeriv2_c30 (j : TruncatedJet) : (angularDeriv2 j).c30 = 0 := rfl
@[simp] theorem angularDeriv2_c01 (j : TruncatedJet) : (angularDeriv2 j).c01 = j.c10 := rfl
@[simp] theorem angularDeriv2_c11 (j : TruncatedJet) : (angularDeriv2 j).c11 = 2 * j.c20 := rfl
@[simp] theorem angularDeriv2_c21 (j : TruncatedJet) : (angularDeriv2 j).c21 = 3 * j.c30 := rfl
@[simp] theorem angularDeriv2_c31 (j : TruncatedJet) : (angularDeriv2 j).c31 = 0 := rfl

/-- `angularDeriv2` annihilates the constant jet $1$. -/
@[simp]
theorem angularDeriv2_one : angularDeriv2 1 = 0 := by
  ext <;> simp

/-- `angularDeriv2` maps $u_f$ (`ufJet`) to $u_f''$ (`ufD2Jet`). -/
@[simp]
theorem angularDeriv2_ufJet : angularDeriv2 ufJet = ufD2Jet := by
  ext <;> simp

/-- `angularDeriv2` maps $u_f^2$ to $2 u_f u_f''$. -/
@[simp]
theorem angularDeriv2_ufJet_sq : angularDeriv2 (ufJet ^ 2) = (2 : ℝ) • (ufJet * ufD2Jet) := by
  rw [ufJet_sq_eq]
  ext <;> simp

/-- `angularDeriv2` maps $u_f^3$ to $3 u_f^2 u_f''$. -/
@[simp]
theorem angularDeriv2_ufJet_cube :
    angularDeriv2 (ufJet ^ 3) = (3 : ℝ) • (ufJet ^ 2 * ufD2Jet) := by
  rw [ufJet_cube_eq, ufJet_sq_eq]
  ext <;> simp

/-- `angularDeriv2` annihilates $u_f''$ (`ufD2Jet`). -/
@[simp]
theorem angularDeriv2_ufD2Jet : angularDeriv2 ufD2Jet = 0 := by
  ext <;> simp

/-- Applying `angularDeriv2` twice gives zero. -/
@[simp]
theorem angularDeriv2_angularDeriv2 (j : TruncatedJet) :
    angularDeriv2 (angularDeriv2 j) = 0 := by
  ext <;> simp

/-! ### Part D: Forward Recurrence and Explicit Mathematica Backward Sweep -/

/-- Forward tridiagonal elimination coefficient $a_i$ in the radial sweep ($i \ge 1$). -/
@[expose] noncomputable def polarCoeffA (K d ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (2 + K * d ^ 2 / ε)
  | m + 2 => 1 / (2 + K * d ^ 2 / ε - polarCoeffA K d ε (m + 1))

/-- Forward tridiagonal accumulation coefficient $b_i$ in the radial sweep ($i \ge 1$). -/
@[expose] noncomputable def polarCoeffB (K d ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => polarCoeffA K d ε 1
  | m + 2 => polarCoeffA K d ε (m + 2) * (polarCoeffB K d ε (m + 1) + 1)

/-- Forward tridiagonal source coefficient $c_i \in \mathrm{TruncatedJet}$ in the radial sweep
($i \ge 1$) with $f \equiv 1$. -/
@[expose] noncomputable def polarCoeffC (K d ε : ℝ) (uo : ℕ → TruncatedJet) : ℕ → TruncatedJet
  | 0 => 0
  | 1 => (polarCoeffA K d ε 1 * d ^ 2 / ε) • (K • uo 1 + 1)
  | m + 2 =>
    polarCoeffA K d ε (m + 2) •
      (polarCoeffC K d ε uo (m + 1) + (d ^ 2 / ε) • (K • uo (m + 2) + 1))

/-- At the initial zero profile $u_o \equiv 0$, $c_i$ reduces to
$(b_i d^2 / \varepsilon) \cdot 1$. -/
theorem polarCoeffC_zero_profile (K d ε : ℝ) (i : ℕ) :
    polarCoeffC K d ε (fun _ ↦ 0) i =
      (polarCoeffB K d ε i * d ^ 2 / ε) • (1 : TruncatedJet) := by
  cases i with
  | zero =>
    simp [polarCoeffC, polarCoeffB]
  | succ m =>
    induction m with
    | zero =>
      simp [polarCoeffC, polarCoeffB]
    | succ m ih =>
      simp only [polarCoeffC, polarCoeffB, ih, smul_zero, zero_add]
      rw [← add_smul, smul_smul]
      congr 1
      ring

/-- One backward radial step at interior grid index $m$ computing $u[m] \in \mathrm{TruncatedJet}$
from $u[m + 1]$ and the previous outer iterate $u_o$. -/
@[expose] noncomputable def polarBackwardStep (N : ℕ) (K ε α β : ℝ) (uo : ℕ → TruncatedJet)
    (m : ℕ) (uNext : TruncatedJet) : TruncatedJet :=
  let d := radialStep N
  let tm := radialGridPoint N m
  let am := polarCoeffA K d ε m
  let bm := polarCoeffB K d ε m
  let cm := polarCoeffC K d ε uo m
  am • uNext +
    (bm * d ^ 2 / ε) • (-α • uNext ^ 3 + β • uNext) +
    cm +
    (d ^ 2 * bm / tm ^ 2) • angularDeriv2 uNext +
    (d * bm / tm) • (uo (m + 1) - uo m)

/-- Auxiliary backward radial recurrence indexed by steps `s` inward from the outer boundary
$m = N$ (`s = 0` gives `ufJet` at $m = N$, and `s` gives the state at $m = N - s$). -/
@[expose] noncomputable def polarBackwardFromEnd (N : ℕ) (K ε α β : ℝ) (uo : ℕ → TruncatedJet) :
    ℕ → TruncatedJet
  | 0 => ufJet
  | s + 1 =>
    polarBackwardStep N K ε α β uo (N - (s + 1)) (polarBackwardFromEnd N K ε α β uo s)

/-- Full backward radial sweep across grid indices $m \in \{0, \dots, N\}$ with $u[0] = 0$ on
$\partial\Omega_1$ and $u[N] = u_f$ (`ufJet`) on $\partial\Omega_2$. -/
@[expose] noncomputable def polarBackwardSweep (N : ℕ) (K ε α β : ℝ) (uo : ℕ → TruncatedJet)
    (m : ℕ) : TruncatedJet :=
  if m = 0 then 0
  else if m < N then polarBackwardFromEnd N K ε α β uo (N - m)
  else if m = N then ufJet
  else 0

/-- `polarBackwardSweep` vanishes at the inner boundary $m = 0$ ($r = 1$). -/
@[simp]
theorem polarBackwardSweep_zero (N : ℕ) (K ε α β : ℝ) (uo : ℕ → TruncatedJet) :
    polarBackwardSweep N K ε α β uo 0 = 0 := by
  simp [polarBackwardSweep]

/-- `polarBackwardSweep` equals `ufJet` at the outer boundary $m = N$ ($r = 2$) for $N > 0$. -/
@[simp]
theorem polarBackwardSweep_end {N : ℕ} (hN : 0 < N) (K ε α β : ℝ) (uo : ℕ → TruncatedJet) :
    polarBackwardSweep N K ε α β uo N = ufJet := by
  have hNe : N ≠ 0 := Nat.ne_of_gt hN
  simp [polarBackwardSweep, hNe]

/-- Interior backward recurrence satisfied by `polarBackwardSweep` for $0 < m < N$. -/
theorem polarBackwardSweep_step {N m : ℕ} (hm0 : 0 < m) (hmN : m < N)
    (K ε α β : ℝ) (uo : ℕ → TruncatedJet) :
    polarBackwardSweep N K ε α β uo m =
      polarBackwardStep N K ε α β uo m (polarBackwardSweep N K ε α β uo (m + 1)) := by
  have hmNe : m ≠ 0 := Nat.ne_of_gt hm0
  have hdiff : N - m = (N - (m + 1)) + 1 := by omega
  have hback : N - ((N - (m + 1)) + 1) = m := by omega
  have hnext :
      polarBackwardFromEnd N K ε α β uo (N - (m + 1)) =
        polarBackwardSweep N K ε α β uo (m + 1) := by
    by_cases h1 : m + 1 < N
    · simp only [polarBackwardSweep, Nat.succ_ne_zero, ↓reduceIte, h1]
    · have heq : m + 1 = N := by omega
      subst heq
      rw [polarBackwardSweep_end (Nat.succ_pos m), Nat.sub_self, polarBackwardFromEnd]
  conv_lhs => rw [polarBackwardSweep]
  simp only [hmNe, ↓reduceIte, hmN]
  rw [hdiff, polarBackwardFromEnd, hback, hnext]

/-- The $k$-th outer proximal-line iterate $u^{(k)}[m] \in \mathrm{TruncatedJet}$, starting from
$u^{(0)} \equiv 0$ and updating via `polarBackwardSweep` at each outer step $k \mapsto k + 1$. -/
@[expose] noncomputable def polarOuterIterate (N : ℕ) (K ε α β : ℝ) : ℕ → ℕ → TruncatedJet
  | 0, _ => 0
  | k + 1, m => polarBackwardSweep N K ε α β (polarOuterIterate N K ε α β k) m

/-- At outer step $k + 1$, the inner boundary condition $u^{(k+1)}[0] = 0$ holds. -/
@[simp]
theorem polarOuterIterate_inner_bc (N k : ℕ) (K ε α β : ℝ) :
    polarOuterIterate N K ε α β (k + 1) 0 = 0 :=
  polarBackwardSweep_zero N K ε α β _

/-- At outer step $k + 1$ with $N > 0$, the outer boundary condition $u^{(k+1)}[N] = u_f$ holds. -/
@[simp]
theorem polarOuterIterate_outer_bc {N : ℕ} (hN : 0 < N) (k : ℕ) (K ε α β : ℝ) :
    polarOuterIterate N K ε α β (k + 1) N = ufJet :=
  polarBackwardSweep_end hN K ε α β _

/-- At outer step $k + 1$ and interior grid index $0 < m < N$, $u^{(k+1)}[m]$ satisfies the
explicit backward step from $u^{(k+1)}[m + 1]$ and $u^{(k)}[m], u^{(k)}[m + 1]$. -/
theorem polarOuterIterate_interior {N m : ℕ} (hm0 : 0 < m) (hmN : m < N)
    (k : ℕ) (K ε α β : ℝ) :
    polarOuterIterate N K ε α β (k + 1) m =
      polarBackwardStep N K ε α β (polarOuterIterate N K ε α β k) m
        (polarOuterIterate N K ε α β (k + 1) (m + 1)) :=
  polarBackwardSweep_step hm0 hmN K ε α β _

/-- Every radial line iterate $u^{(k)}[m]$ at every outer iteration $k$ and radial index $m$
is an exact 8-term combination of $\{1, u_f, u_f^2, u_f^3, u_f'', u_f u_f'', u_f^2 u_f'',
u_f^3 u_f''\}$. -/
theorem polarSweep_eightTerm_expansion (N k m : ℕ) (K ε α β : ℝ) :
    let j := polarOuterIterate N K ε α β k m
    j = algebraMap ℝ TruncatedJet j.c00 +
        j.c10 • ufJet +
        j.c20 • ufJet ^ 2 +
        j.c30 • ufJet ^ 3 +
        j.c01 • ufD2Jet +
        j.c11 • (ufJet * ufD2Jet) +
        j.c21 • (ufJet ^ 2 * ufD2Jet) +
        j.c31 • (ufJet ^ 3 * ufD2Jet) :=
  TruncatedJet.eightTerm_decomp (polarOuterIterate N K ε α β k m)

/-- Base-step formula at outer iteration $k = 1$ and the last interior radial line $m = N - 1$
($N \ge 2$): starting from $u^{(0)} \equiv 0$ and $u^{(1)}[N] = u_f$, the first backward step
produces an explicit 4-monomial jet in $\{1, u_f, u_f^3, u_f''\}$. -/
theorem polarOuterIterate_one_lastInterior {N : ℕ} (hN : 2 ≤ N) (K ε α β : ℝ) :
    let d := radialStep N
    let tm := radialGridPoint N (N - 1)
    let am := polarCoeffA K d ε (N - 1)
    let bm := polarCoeffB K d ε (N - 1)
    polarOuterIterate N K ε α β 1 (N - 1) =
      algebraMap ℝ TruncatedJet (bm * d ^ 2 / ε) +
        (am + bm * d ^ 2 / ε * β) • ufJet +
        (-bm * d ^ 2 / ε * α) • ufJet ^ 3 +
        (d ^ 2 * bm / tm ^ 2) • ufD2Jet := by
  have hm0 : 0 < N - 1 := by omega
  have hmN : N - 1 < N := by omega
  have hsucc : N - 1 + 1 = N := by omega
  have hNpos : 0 < N := by omega
  rw [polarOuterIterate_interior hm0 hmN 0 K ε α β, hsucc,
    polarOuterIterate_outer_bc hNpos 0 K ε α β]
  simp only [polarBackwardStep, polarOuterIterate, polarCoeffC_zero_profile,
    angularDeriv2_ufJet, sub_self, smul_zero, add_zero]
  rw [ufJet_cube_eq]
  ext <;> simp
  ring

end Papers.arxiv_2205_15910
