module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v1),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2212_03171.Defs
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# One-Dimensional Exponential Differential Operators and Stirling Expansion (`arXiv:2212.03171v1`)

This module proves the foundational properties of the one-dimensional $\lambda$-exponential
differential operators $D^{\lambda,(j)}$, open line segments on $\mathbb{R}$, the signed Stirling
expansion of $D^{\lambda,(N)}$ (Lemma 1), self-evaluation of one-dimensional exponential Taylor
terms and polynomials, and analytic properties of the symmetric exponential modulus supremum
$\epsilon(\lambda, r) = \sup_{-r \le z \le r} |e^{\lambda z} - 1|$.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v1`):
  - Definition 1 (`\label{def1}`, lines 39–44): `iterExpDeriv_one_apply`,
    `iterExpDeriv_const_zero`, `iterExpDeriv_const_succ`, `iterExpDeriv_eventuallyEq`,
    `contDiffAt_iterExpDeriv`, `contDiffOn_iterExpDeriv`, `contDiff_iterExpDeriv`,
    `contDiffOn_iterExpDeriv_infty`, `contDiff_iterExpDeriv_infty`, `iterExpDeriv_const_mul`,
    `iterExpDeriv_neg`, `iterExpDeriv_add`, `iterExpDeriv_sub`, `periodic_iterExpDeriv`,
    `iterExpDeriv_exp_mul`, `mem_openSegment_iff_Ioo`, `closure_openSegment_real`.
  - Lemma 1 (lines 119–125): `prod_range_sub_natCast_eq_sum_signedStirlingFirst`,
    `iterExpDeriv_eq_sum_signedStirlingFirst` and its open-domain / global specializations.
  - Theorem 1 & Definition 2 setup (lines 50–57, 89–92): `expTaylorTerm_self_of_pos`,
    `expTaylorPoly_self`, `bddAbove_norm_exp_sub_one_image_Icc`,
    `norm_exp_sub_one_le_expModulusSup`, `norm_exp_sub_one_le_expModulusSup_of_abs_le`,
    `expModulusSup_nonneg`, `expModulusSup_mono`, `expModulusSup_le_iff`,
    `exists_pos_expModulusSup_lt`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff Topology

noncomputable section

/-! ### 1. One-dimensional exponential differential operators and open segments -/

section IterExpDeriv

/-- First-order evaluation $D^{\lambda,(1)} a(x) = \frac{1}{\lambda} a'(x)$. -/
theorem iterExpDeriv_one_apply (lam : ℂ) (a : ℝ → ℂ) (x : ℝ) :
    iterExpDeriv lam 1 a x = (1 / lam) * deriv a x := by simp

/-- For every order $j \in \mathbb{N}$, `iterExpDeriv` annihilates the zero function. -/
@[simp, grind =]
theorem iterExpDeriv_const_zero (lam : ℂ) (j : ℕ) :
    iterExpDeriv lam j (0 : ℝ → ℂ) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => ext x; simp [ih]

/-- For every order $j + 1 \ge 1$, `iterExpDeriv` annihilates constant functions. -/
theorem iterExpDeriv_const_succ (lam : ℂ) (j : ℕ) (c : ℂ) :
    iterExpDeriv lam (j + 1) (fun _ ↦ c) = 0 := by
  induction j with
  | zero => ext x; simp
  | succ j ih =>
    ext x
    rw [iterExpDeriv_succ_apply, ih]
    simp

/-- Neighborhood locality of `iterExpDeriv`: if $a$ and $b$ agree near $x$, then
$D^{\lambda,(j)} a$ and $D^{\lambda,(j)} b$ agree near $x$. -/
theorem iterExpDeriv_eventuallyEq {lam : ℂ} {j : ℕ} {a b : ℝ → ℂ} {x : ℝ}
    (h : a =ᶠ[𝓝 x] b) : iterExpDeriv lam j a =ᶠ[𝓝 x] iterExpDeriv lam j b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    filter_upwards [ih.deriv, ih] with y hderiv hy
    simp [hderiv, hy]

/-- Pointwise germ locality of `iterExpDeriv` at $x$. -/
theorem iterExpDeriv_eventuallyEq_apply {lam : ℂ} {j : ℕ} {a b : ℝ → ℂ} {x : ℝ}
    (h : a =ᶠ[𝓝 x] b) : iterExpDeriv lam j a x = iterExpDeriv lam j b x :=
  (iterExpDeriv_eventuallyEq (lam := lam) (j := j) h).eq_of_nhds

private lemma eventually_contDiffAt_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ k f x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y := by
  obtain ⟨u, hu_nhds, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hUo, hxU⟩ := mem_nhds_iff.mp hu_nhds
  exact eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦
    (hfu.mono hUu).contDiffAt (hUo.mem_nhds hy)

/-- Pointwise $C^k$ regularity preservation: if $a$ is $C^k$ at $x$ and $j \le k$, then
$D^{\lambda,(j)} a$ is $C^{k - j}$ at $x$. -/
theorem contDiffAt_iterExpDeriv {k j : ℕ} {a : ℝ → ℂ} {x : ℝ}
    (ha : ContDiffAt ℝ k a x) (lam : ℂ) (hjk : j ≤ k) :
    ContDiffAt ℝ ((k - j : ℕ)) (iterExpDeriv lam j a) x := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    have ihj := ih (Nat.le_of_succ_le hjk)
    have hle1 : ((k - (j + 1) : ℕ) : ℕ∞ω) + 1 ≤ ((k - j : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : (k - (j + 1)) + 1 ≤ k - j)
    have hle0 : ((k - (j + 1) : ℕ) : ℕ∞ω) ≤ ((k - j : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : k - (j + 1) ≤ k - j)
    exact (contDiffAt_const.mul (ihj.derivWithin hle1)).sub (contDiffAt_const.mul (ihj.of_le hle0))

/-- Open-domain $C^k$ regularity preservation: if $U \subseteq \mathbb{R}$ is open, $j \le k$, and
$a \in C^k(U)$, then $D^{\lambda,(j)} a \in C^{k - j}(U)$. -/
theorem contDiffOn_iterExpDeriv {U : Set ℝ} {k j : ℕ} {a : ℝ → ℂ}
    (ha : ContDiffOn ℝ k a U) (hU : IsOpen U) (lam : ℂ) (hjk : j ≤ k) :
    ContDiffOn ℝ ((k - j : ℕ)) (iterExpDeriv lam j a) U := fun _ hx ↦
  (contDiffAt_iterExpDeriv (ha.contDiffAt (hU.mem_nhds hx)) lam hjk).contDiffWithinAt

/-- Global $C^k$ regularity preservation for `iterExpDeriv`. -/
theorem contDiff_iterExpDeriv {k j : ℕ} {a : ℝ → ℂ}
    (ha : ContDiff ℝ k a) (lam : ℂ) (hjk : j ≤ k) :
    ContDiff ℝ ((k - j : ℕ)) (iterExpDeriv lam j a) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_iterExpDeriv ha.contDiffAt lam hjk

/-- If $a \in C^k(\mathbb{R})$ and $j \le k$, then $D^{\lambda,(j)} a$ is continuous. -/
theorem continuous_iterExpDeriv {k j : ℕ} {a : ℝ → ℂ}
    (ha : ContDiff ℝ k a) (lam : ℂ) (hjk : j ≤ k) :
    Continuous (iterExpDeriv lam j a) :=
  (contDiff_iterExpDeriv ha lam hjk).continuous

/-- Open-domain $C^\infty$ regularity preservation for `iterExpDeriv`. -/
theorem contDiffOn_iterExpDeriv_infty {U : Set ℝ} {a : ℝ → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hU : IsOpen U) (lam : ℂ) (j : ℕ) :
    ContDiffOn ℝ ∞ (iterExpDeriv lam j a) U := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    exact (contDiffOn_const.mul (ih.deriv_of_isOpen hU (by simp))).sub (contDiffOn_const.mul ih)

/-- Open-domain `ContDiffOn ℝ ⊤` regularity preservation for `iterExpDeriv`. -/
theorem contDiffOn_iterExpDeriv_top {U : Set ℝ} {a : ℝ → ℂ}
    (ha : ContDiffOn ℝ ⊤ a U) (hU : IsOpen U) (lam : ℂ) (j : ℕ) :
    ContDiffOn ℝ ⊤ (iterExpDeriv lam j a) U := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    exact (contDiffOn_const.mul (ih.deriv_of_isOpen hU (by simp))).sub (contDiffOn_const.mul ih)

/-- Global $C^\infty$ regularity preservation for `iterExpDeriv`. -/
theorem contDiff_iterExpDeriv_infty {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (lam : ℂ) (j : ℕ) : ContDiff ℝ ∞ (iterExpDeriv lam j a) := by
  rw [← contDiffOn_univ] at ha ⊢
  exact contDiffOn_iterExpDeriv_infty ha isOpen_univ lam j

/-- Continuity of $D^{\lambda,(j)} a$ for $a \in C^\infty(\mathbb{R})$. -/
theorem continuous_iterExpDeriv_infty {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (lam : ℂ) (j : ℕ) : Continuous (iterExpDeriv lam j a) :=
  (contDiff_iterExpDeriv_infty ha lam j).continuous

/-- Global `ContDiff ℝ ⊤` regularity preservation for `iterExpDeriv`. -/
theorem contDiff_iterExpDeriv_top {a : ℝ → ℂ}
    (ha : ContDiff ℝ ⊤ a) (lam : ℂ) (j : ℕ) : ContDiff ℝ ⊤ (iterExpDeriv lam j a) := by
  rw [← contDiffOn_univ] at ha ⊢
  exact contDiffOn_iterExpDeriv_top ha isOpen_univ lam j

/-- Continuity of $D^{\lambda,(j)} a$ for `ContDiff ℝ ⊤ a`. -/
theorem continuous_iterExpDeriv_top {a : ℝ → ℂ}
    (ha : ContDiff ℝ ⊤ a) (lam : ℂ) (j : ℕ) : Continuous (iterExpDeriv lam j a) :=
  (contDiff_iterExpDeriv_top ha lam j).continuous

/-- Complex scalar homogeneity $D^{\lambda,(j)}(c \cdot a)(x) = c \cdot D^{\lambda,(j)} a(x)$. -/
theorem iterExpDeriv_const_mul (lam : ℂ) (j : ℕ) (c : ℂ) (a : ℝ → ℂ) (x : ℝ) :
    iterExpDeriv lam j (fun t ↦ c * a t) x = c * iterExpDeriv lam j a x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have hfun : iterExpDeriv lam j (fun t ↦ c * a t) = fun t ↦ c * iterExpDeriv lam j a t :=
      funext ih
    rw [iterExpDeriv_succ_apply, iterExpDeriv_succ_apply, hfun, deriv_const_mul_field]
    ring

/-- Function-level complex scalar homogeneity of `iterExpDeriv`. -/
theorem iterExpDeriv_const_mul_fun (lam : ℂ) (j : ℕ) (c : ℂ) (a : ℝ → ℂ) :
    iterExpDeriv lam j (fun t ↦ c * a t) = fun t ↦ c * iterExpDeriv lam j a t :=
  funext (iterExpDeriv_const_mul lam j c a)

/-- Negation commutes with `iterExpDeriv`. -/
theorem iterExpDeriv_neg (lam : ℂ) (j : ℕ) (a : ℝ → ℂ) (x : ℝ) :
    iterExpDeriv lam j (-a) x = -iterExpDeriv lam j a x := by
  have hneg : (-a) = fun t ↦ (-1 : ℂ) * a t := by ext t; simp
  rw [hneg, iterExpDeriv_const_mul]
  ring

/-- Additivity of `iterExpDeriv` at $x$ for functions that are $C^j$ at $x$. -/
theorem iterExpDeriv_add (lam : ℂ) {j : ℕ} {a b : ℝ → ℂ} {x : ℝ}
    (ha : ContDiffAt ℝ j a x) (hb : ContDiffAt ℝ j b x) :
    iterExpDeriv lam j (a + b) x = iterExpDeriv lam j a x + iterExpDeriv lam j b x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have hle : (j : ℕ∞ω) ≤ ((j + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast j.le_succ
    have hev : iterExpDeriv lam j (a + b) =ᶠ[𝓝 x] iterExpDeriv lam j a + iterExpDeriv lam j b := by
      filter_upwards [eventually_contDiffAt_nat (ha.of_le hle),
        eventually_contDiffAt_nat (hb.of_le hle)] with y hay hby
      exact ih hay hby
    have hda : DifferentiableAt ℝ (iterExpDeriv lam j a) x := by
      have h1 := contDiffAt_iterExpDeriv ha lam (Nat.le_succ j)
      rw [Nat.add_sub_cancel_left] at h1
      exact h1.differentiableAt_one
    have hdb : DifferentiableAt ℝ (iterExpDeriv lam j b) x := by
      have h1 := contDiffAt_iterExpDeriv hb lam (Nat.le_succ j)
      rw [Nat.add_sub_cancel_left] at h1
      exact h1.differentiableAt_one
    rw [iterExpDeriv_succ_apply, hev.deriv_eq, deriv_add hda hdb,
      ih (ha.of_le hle) (hb.of_le hle), iterExpDeriv_succ_apply, iterExpDeriv_succ_apply]
    ring

/-- Subtraction linearity of `iterExpDeriv` at $x$ for functions that are $C^j$ at $x$. -/
theorem iterExpDeriv_sub (lam : ℂ) {j : ℕ} {a b : ℝ → ℂ} {x : ℝ}
    (ha : ContDiffAt ℝ j a x) (hb : ContDiffAt ℝ j b x) :
    iterExpDeriv lam j (a - b) x = iterExpDeriv lam j a x - iterExpDeriv lam j b x := by
  have hb' : ContDiffAt ℝ j (-b) x := hb.neg
  rw [sub_eq_add_neg, iterExpDeriv_add lam ha hb', iterExpDeriv_neg, sub_eq_add_neg]

/-- Global additivity of `iterExpDeriv` on $C^\infty(\mathbb{R})$. -/
theorem iterExpDeriv_add_of_contDiff_infty (lam : ℂ) (j : ℕ) {a b : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : ℝ) :
    iterExpDeriv lam j (a + b) x = iterExpDeriv lam j a x + iterExpDeriv lam j b x :=
  iterExpDeriv_add lam (ha.contDiffAt.of_le (by simp)) (hb.contDiffAt.of_le (by simp))

/-- Global subtraction linearity of `iterExpDeriv` on $C^\infty(\mathbb{R})$. -/
theorem iterExpDeriv_sub_of_contDiff_infty (lam : ℂ) (j : ℕ) {a b : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : ℝ) :
    iterExpDeriv lam j (a - b) x = iterExpDeriv lam j a x - iterExpDeriv lam j b x :=
  iterExpDeriv_sub lam (ha.contDiffAt.of_le (by simp)) (hb.contDiffAt.of_le (by simp))

/-- Global additivity of `iterExpDeriv` on `ContDiff ℝ ⊤`. -/
theorem iterExpDeriv_add_of_contDiff_top (lam : ℂ) (j : ℕ) {a b : ℝ → ℂ}
    (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b) (x : ℝ) :
    iterExpDeriv lam j (a + b) x = iterExpDeriv lam j a x + iterExpDeriv lam j b x :=
  iterExpDeriv_add lam (ha.contDiffAt.of_le le_top) (hb.contDiffAt.of_le le_top)

/-- Global subtraction linearity of `iterExpDeriv` on `ContDiff ℝ ⊤`. -/
theorem iterExpDeriv_sub_of_contDiff_top (lam : ℂ) (j : ℕ) {a b : ℝ → ℂ}
    (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b) (x : ℝ) :
    iterExpDeriv lam j (a - b) x = iterExpDeriv lam j a x - iterExpDeriv lam j b x :=
  iterExpDeriv_sub lam (ha.contDiffAt.of_le le_top) (hb.contDiffAt.of_le le_top)

/-- Periodicity preservation: if $a : \mathbb{R} \to \mathbb{C}$ is $T$-periodic, then
$D^{\lambda,(j)} a$ is $T$-periodic for every $\lambda \in \mathbb{C}$ and $j \in \mathbb{N}$. -/
theorem periodic_iterExpDeriv {a : ℝ → ℂ} {T : ℝ}
    (ha : Function.Periodic a T) (lam : ℂ) (j : ℕ) :
    Function.Periodic (iterExpDeriv lam j a) T := by
  induction j with
  | zero => exact ha
  | succ j ih => intro x; simp [ih x, ih.deriv x]

private lemma deriv_exp_const_mul_ofReal (c : ℂ) (x : ℝ) :
    deriv (fun t : ℝ ↦ Complex.exp (c * t)) x = c * Complex.exp (c * x) := by
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℝ) x := (hasDerivAt_id x).ofReal_comp
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * (1 : ℝ)) x := hofReal.const_mul c
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t))
      (Complex.exp (c * x) * (c * (1 : ℝ))) x :=
    (Complex.hasDerivAt_exp (c * x)).comp x hlin
  rw [hexp.deriv]
  simp [mul_comm]

/-- Action of $D^{\lambda,(j)}$ ($\lambda \neq 0$) on an exponential mode
$t \mapsto e^{\alpha \lambda t}$:
$D^{\lambda,(j)}(e^{\alpha \lambda \cdot})(x) =
\left(\prod_{m=0}^{j-1} (\alpha - m)\right) e^{\alpha \lambda x}$. -/
theorem iterExpDeriv_exp_mul {lam : ℂ} (hlam : lam ≠ 0) (α : ℂ) (j : ℕ) (x : ℝ) :
    iterExpDeriv lam j (fun t : ℝ ↦ Complex.exp (α * lam * t)) x =
      (∏ m ∈ Finset.range j, (α - (m : ℂ))) * Complex.exp (α * lam * x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hfun : iterExpDeriv lam j (fun t : ℝ ↦ Complex.exp (α * lam * t)) =
        fun t : ℝ ↦ (∏ m ∈ Finset.range j, (α - (m : ℂ))) * Complex.exp ((α * lam) * t) :=
      funext ih
    rw [iterExpDeriv_succ_apply, hfun, deriv_const_mul_field, deriv_exp_const_mul_ofReal,
      Finset.prod_range_succ]
    have hcancel : (1 / lam) * (α * lam) = α := by field_simp [hlam]
    calc
      1 / lam * ((∏ m ∈ Finset.range j, (α - (m : ℂ))) * (α * lam * Complex.exp (α * lam * x))) -
          (j : ℂ) * ((∏ m ∈ Finset.range j, (α - (m : ℂ))) * Complex.exp (α * lam * x))
          = (∏ m ∈ Finset.range j, (α - (m : ℂ))) * ((1 / lam) * (α * lam)) *
              Complex.exp (α * lam * x) -
            (j : ℂ) * ((∏ m ∈ Finset.range j, (α - (m : ℂ))) * Complex.exp (α * lam * x)) := by
        ring
      _ = ((∏ m ∈ Finset.range j, (α - (m : ℂ))) * (α - (j : ℂ))) *
            Complex.exp (α * lam * x) := by rw [hcancel]; ring

/-- Open line segment parameterization in any real module:
$z \in [[x, y]] \iff \exists t \in (0, 1),\, z = (1 - t) x + t y$. -/
theorem mem_openSegment_iff_Ioo {E : Type*} [AddCommGroup E] [Module ℝ E] {x y z : E} :
    z ∈ openSegment ℝ x y ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, z = (1 - t) • x + t • y := by
  rw [openSegment_eq_image, Set.mem_image]
  exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, hz.symm⟩, fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, hz.symm⟩⟩

/-- On $\mathbb{R}$, the closure of the open line segment $[[x, y]]$ equals the unordered closed
interval $[x \wedge y, x \vee y]$. -/
theorem closure_openSegment_real (x y : ℝ) :
    closure (openSegment ℝ x y) = Set.uIcc x y := by
  rw [closure_openSegment, segment_eq_uIcc]

end IterExpDeriv

/-! ### 2. Signed Stirling expansion of `iterExpDeriv` -/

section StirlingExpansion

/-- Falling-factorial expansion $\prod_{m=0}^{n-1} (x - m) = \sum_{k=0}^{n} s(n, k)\, x^k$ over any
commutative ring $R$ in terms of `Nat.signedStirlingFirst`. -/
theorem prod_range_sub_natCast_eq_sum_signedStirlingFirst {R : Type*} [CommRing R] (n : ℕ)
    (x : R) :
    ∏ m ∈ Finset.range n, (x - (m : R)) =
      ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : R) * x ^ k := by
  have heval : Polynomial.eval x (descPochhammer R n) = ∏ m ∈ Finset.range n, (x - (m : R)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  rw [← heval, descPochhammer_eq_sum_C_signedStirlingFirst, Polynomial.eval_finsetSum]
  simp

private lemma contDiffAt_iteratedDeriv {k j : ℕ} {a : ℝ → ℂ} {t : ℝ}
    (ha : ContDiffAt ℝ k a t) (hjk : j ≤ k) :
    ContDiffAt ℝ ((k - j : ℕ)) (iteratedDeriv j a) t := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hle : ((k - (j + 1) : ℕ) : ℕ∞ω) + 1 ≤ ((k - j : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : (k - (j + 1)) + 1 ≤ k - j)
    exact (ih (Nat.le_of_succ_le hjk)).derivWithin hle

private lemma iterExpDeriv_eq_sum_range_signedStirlingFirst (N : ℕ) (lam : ℂ)
    {a : ℝ → ℂ} {t : ℝ} (ha : ContDiffAt ℝ N a t) :
    iterExpDeriv lam N a t =
      ∑ j ∈ Finset.range (N + 1),
        (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a t := by
  induction N generalizing t with
  | zero => simp
  | succ N ih =>
    have hle : (N : ℕ∞ω) ≤ ((N + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast N.le_succ
    let term : ℕ → ℝ → ℂ := fun j s ↦
      (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a s
    have hev : iterExpDeriv lam N a =ᶠ[𝓝 t] ∑ j ∈ Finset.range (N + 1), term j := by
      filter_upwards [eventually_contDiffAt_nat (ha.of_le hle)] with s hs
      simpa [term] using ih hs
    have hdiff : ∀ j ∈ Finset.range (N + 1), DifferentiableAt ℝ (term j) t := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcd1 : ContDiffAt ℝ 1 (iteratedDeriv j a) t :=
        (contDiffAt_iteratedDeriv ha (by omega)).of_le
          (by exact_mod_cast (by omega : 1 ≤ N + 1 - j))
      exact hcd1.differentiableAt_one.const_mul _
    have hderiv : deriv (iterExpDeriv lam N a) t =
        ∑ j ∈ Finset.range (N + 1),
          (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv (j + 1) a t := by
      rw [hev.deriv_eq, deriv_sum hdiff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [term]
      rw [mul_assoc, deriv_const_mul_field, ← iteratedDeriv_succ, mul_assoc]
    have hmul_deriv : (1 / lam) * deriv (iterExpDeriv lam N a) t =
        ∑ j ∈ Finset.range (N + 1),
          (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ (j + 1)) * iteratedDeriv (j + 1) a t := by
      rw [hderiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (1 / lam) * (1 / lam ^ j) = 1 / lam ^ (j + 1) := by
        rw [one_div_mul_one_div, pow_succ']
      calc
        (1 / lam) * ((Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv (j + 1) a t)
            = (Nat.signedStirlingFirst N j : ℂ) * ((1 / lam) * (1 / lam ^ j)) *
                iteratedDeriv (j + 1) a t := by ring
        _ = (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ (j + 1)) *
              iteratedDeriv (j + 1) a t := by rw [hpow]
    have hshift : (N : ℂ) * iterExpDeriv lam N a t =
        ∑ j ∈ Finset.range (N + 1),
          (N : ℂ) * (Nat.signedStirlingFirst N (j + 1) : ℂ) * (1 / lam ^ (j + 1)) *
            iteratedDeriv (j + 1) a t := by
      let u : ℕ → ℂ := fun j ↦
        (N : ℂ) * (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a t
      have hmul : (N : ℂ) * iterExpDeriv lam N a t = ∑ j ∈ Finset.range (N + 1), u j := by
        rw [ih (ha.of_le hle), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [u]
        ring
      have hu0 : u 0 = 0 := by cases N <;> simp [u]
      have huN : u (N + 1) = 0 := by
        simp [u, Nat.signedStirlingFirst_eq_zero_of_lt N.lt_succ_self]
      rw [hmul, ← add_zero (∑ j ∈ Finset.range (N + 1), u j), ← huN,
        ← Finset.sum_range_succ u (N + 1), Finset.sum_range_succ', hu0, add_zero]
    rw [iterExpDeriv_succ_apply, hmul_deriv, hshift, ← Finset.sum_sub_distrib,
      Finset.sum_range_succ' _ (N + 1)]
    simp only [Nat.signedStirlingFirst_succ_zero, Int.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.signedStirlingFirst_succ_succ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring

/-- Expansion of $D^{\lambda,(N)} a(t)$ ($N \ge 1$) for $a$ of class $C^N$ at $t$ in terms of
signed Stirling numbers of the first kind:
$D^{\lambda,(N)} a(t) = \sum_{j=1}^{N} s(N, j)\, \frac{1}{\lambda^j}\, a^{(j)}(t)$. -/
theorem iterExpDeriv_eq_sum_signedStirlingFirst {N : ℕ} (hN : 1 ≤ N) (lam : ℂ)
    {a : ℝ → ℂ} {t : ℝ} (ha : ContDiffAt ℝ N a t) :
    iterExpDeriv lam N a t =
      ∑ j ∈ Finset.Icc 1 N,
        (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a t := by
  rw [iterExpDeriv_eq_sum_range_signedStirlingFirst N lam ha]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map
      ⟨fun j ↦ j + 1, add_left_injective 1⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun _ ↦ ⟨j - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
  rw [Finset.sum_range_succ', hIcc, Finset.sum_map]
  simp

/-- Open-domain $C^N$ specialization of `iterExpDeriv_eq_sum_signedStirlingFirst`. -/
theorem iterExpDeriv_eq_sum_signedStirlingFirst_of_contDiffOn {N : ℕ} (hN : 1 ≤ N) (lam : ℂ)
    {U : Set ℝ} (hU : IsOpen U) {a : ℝ → ℂ} (ha : ContDiffOn ℝ N a U) {t : ℝ} (ht : t ∈ U) :
    iterExpDeriv lam N a t =
      ∑ j ∈ Finset.Icc 1 N,
        (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a t :=
  iterExpDeriv_eq_sum_signedStirlingFirst hN lam (ha.contDiffAt (hU.mem_nhds ht))

/-- Global $C^N(\mathbb{R})$ specialization of `iterExpDeriv_eq_sum_signedStirlingFirst`. -/
theorem iterExpDeriv_eq_sum_signedStirlingFirst_of_contDiff {N : ℕ} (hN : 1 ≤ N) (lam : ℂ)
    {a : ℝ → ℂ} (ha : ContDiff ℝ N a) (t : ℝ) :
    iterExpDeriv lam N a t =
      ∑ j ∈ Finset.Icc 1 N,
        (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a t :=
  iterExpDeriv_eq_sum_signedStirlingFirst hN lam ha.contDiffAt

/-- Global $C^\infty(\mathbb{R})$ specialization of `iterExpDeriv_eq_sum_signedStirlingFirst`. -/
theorem iterExpDeriv_eq_sum_signedStirlingFirst_of_contDiff_infty {N : ℕ} (hN : 1 ≤ N) (lam : ℂ)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (t : ℝ) :
    iterExpDeriv lam N a t =
      ∑ j ∈ Finset.Icc 1 N,
        (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a t :=
  iterExpDeriv_eq_sum_signedStirlingFirst hN lam (ha.contDiffAt.of_le (by simp))

/-- Global `ContDiff ℝ ⊤` specialization of `iterExpDeriv_eq_sum_signedStirlingFirst`. -/
theorem iterExpDeriv_eq_sum_signedStirlingFirst_of_contDiff_top {N : ℕ} (hN : 1 ≤ N) (lam : ℂ)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ⊤ a) (t : ℝ) :
    iterExpDeriv lam N a t =
      ∑ j ∈ Finset.Icc 1 N,
        (Nat.signedStirlingFirst N j : ℂ) * (1 / lam ^ j) * iteratedDeriv j a t :=
  iterExpDeriv_eq_sum_signedStirlingFirst hN lam (ha.contDiffAt.of_le le_top)

end StirlingExpansion

/-! ### 3. Self-evaluation of exponential Taylor polynomials and modulus supremum bounds -/

section OneDimSeriesAndModulus

/-- For every positive index $j > 0$, `expTaylorTerm` vanishes at $x = x_0$. -/
theorem expTaylorTerm_self_of_pos (lam : ℂ) (a : ℝ → ℂ) (x : ℝ) {j : ℕ} (hj : 0 < j) :
    expTaylorTerm lam a x x j = 0 := by simp [expTaylorTerm_def, zero_pow hj.ne']

/-- Evaluating `expTaylorPoly` of order $N \ge 1$ at the center $x = x_0$ recovers $a(x_0)$. -/
theorem expTaylorPoly_self (lam : ℂ) {N : ℕ} (hN : 1 ≤ N) (a : ℝ → ℂ) (x : ℝ) :
    expTaylorPoly lam N a x x = a x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [expTaylorPoly_def, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range m, expTaylorTerm lam a x x (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ expTaylorTerm_self_of_pos lam a x (Nat.succ_pos k)
  rw [hrest, expTaylorTerm_zero, zero_add]

/-- The image of $[-r, r]$ under $z \mapsto |e^{\lambda z} - 1|$ is bounded above for every
$\lambda \in \mathbb{C}$ and $r \in \mathbb{R}$. -/
theorem bddAbove_norm_exp_sub_one_image_Icc (lam : ℂ) (r : ℝ) :
    BddAbove ((fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖) '' Set.Icc (-r) r) := by
  have hcont : Continuous (fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖) := by fun_prop
  exact (isCompact_Icc.image hcont).bddAbove

/-- Pointwise bound $|e^{\lambda z} - 1| \le \epsilon(\lambda, r)$ for $z \in [-r, r]$. -/
theorem norm_exp_sub_one_le_expModulusSup (lam : ℂ) {r z : ℝ} (hz : z ∈ Set.Icc (-r) r) :
    ‖Complex.exp (lam * z) - 1‖ ≤ expModulusSup lam r :=
  le_csSup (bddAbove_norm_exp_sub_one_image_Icc lam r) ⟨z, hz, rfl⟩

/-- Pointwise bound $|e^{\lambda z} - 1| \le \epsilon(\lambda, r)$ whenever $|z| \le r$. -/
theorem norm_exp_sub_one_le_expModulusSup_of_abs_le (lam : ℂ) {r z : ℝ} (hz : |z| ≤ r) :
    ‖Complex.exp (lam * z) - 1‖ ≤ expModulusSup lam r :=
  norm_exp_sub_one_le_expModulusSup lam (abs_le.mp hz)

/-- Nonnegativity $\epsilon(\lambda, r) \ge 0$ for $r \ge 0$. -/
theorem expModulusSup_nonneg (lam : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ expModulusSup lam r := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr⟩
  simpa using norm_exp_sub_one_le_expModulusSup lam h0

/-- Monotonicity of $\epsilon(\lambda, r)$ in the radius $0 \le r_1 \le r_2$. -/
theorem expModulusSup_mono (lam : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    expModulusSup lam r₁ ≤ expModulusSup lam r₂ := by
  have hne : ((fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖) '' Set.Icc (-r₁) r₁).Nonempty :=
    ⟨0, ⟨(0 : ℝ), ⟨by linarith, hr₁⟩, by simp⟩⟩
  have hsub : Set.Icc (-r₁) r₁ ⊆ Set.Icc (-r₂) r₂ :=
    fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact csSup_le_csSup (bddAbove_norm_exp_sub_one_image_Icc lam r₂) hne (Set.image_mono hsub)

/-- Upper-bound characterization of `expModulusSup` for $r \ge 0$. -/
theorem expModulusSup_le_iff (lam : ℂ) {r C : ℝ} (hr : 0 ≤ r) :
    expModulusSup lam r ≤ C ↔ ∀ z ∈ Set.Icc (-r) r, ‖Complex.exp (lam * z) - 1‖ ≤ C := by
  have hne : ((fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖) '' Set.Icc (-r) r).Nonempty :=
    ⟨0, ⟨(0 : ℝ), ⟨by linarith, hr⟩, by simp⟩⟩
  rw [expModulusSup_def, csSup_le_iff (bddAbove_norm_exp_sub_one_image_Icc lam r) hne,
    Set.forall_mem_image]

/-- Continuity of $\epsilon(\lambda, r)$ as $r \to 0^+$: for every $\varepsilon > 0$, there exists
$\delta > 0$ such that $\epsilon(\lambda, r) < \varepsilon$ whenever $0 \le r < \delta$. -/
theorem exists_pos_expModulusSup_lt (lam : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → expModulusSup lam r < ε := by
  have hcont : ContinuousAt (fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖) 0 :=
    (by fun_prop : Continuous (fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r hr0 hrδ ↦ ?_⟩
  have hle : expModulusSup lam r ≤ ε / 2 := by
    rw [expModulusSup_le_iff lam hr0]
    intro z hz
    have hdist : dist z 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hz_lt := hball hdist
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, norm_zero,
      Real.dist_eq, sub_zero, abs_norm] at hz_lt
    exact hz_lt.le
  linarith

end OneDimSeriesAndModulus

end

end

end Papers.arxiv_2212_03171
