module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, Sagar Chakraborty,
   "Euler's Limit -- Revisited", arXiv:2209.03141 (v1), https://arxiv.org/abs/2209.03141.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.SuccPred.Archimedean

/-!
# Euler's Limit — Revisited

Complete Lean 4 formalization of Bikash Chakraborty and Sagar Chakraborty,
*Euler's Limit---Revisited* (`arXiv:2209.03141v1`, *The Mathematical Gazette*, Vol. 108,
Issue 571, 2024).

## Main declarations

- `Papers.arxiv_2209_03141.eulerSeq`: Euler's sequence $e_n = (1 + 1/n)^n$ for $n \in \mathbb{N}$.
- `Papers.arxiv_2209_03141.strictMonoOn_eulerSeq`: strict monotonicity of $(e_n)$ on
  $\{n \in \mathbb{N} \mid 1 \le n\}$.
- `Papers.arxiv_2209_03141.eulerSeq_le_exp_one`,
  `Papers.arxiv_2209_03141.bddAbove_range_eulerSeq`,
  `Papers.arxiv_2209_03141.bddBelow_range_eulerSeq`, and
  `Papers.arxiv_2209_03141.convergent_eulerSeq`: boundedness $1 \le e_n \le e$ (with $2 \le e_n$
  for $n \ge 1$) and convergence of $(e_n)$ via monotone convergence.
- `Papers.arxiv_2209_03141.upperLogAux` and `Papers.arxiv_2209_03141.lowerLogAux`: the
  auxiliary functions $f(x) = x - 1 - \ln x$ and $g(x) = \ln x - 1 + 1/x$.
- `Papers.arxiv_2209_03141.one_sub_inv_lt_log_and_log_lt_sub_one`: the strict logarithmic
  sandwich inequality $1 - 1/x < \ln x < x - 1$ for $x > 1$.
- `Papers.arxiv_2209_03141.inv_one_add_lt_log_one_add_inv`: the inequality
  $1/(1 + a) < \ln(1 + 1/a) < 1/a$ for $a > 0$.
- `Papers.arxiv_2209_03141.euler_generalized_limit`: the main theorem proving
  $\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = e^k$ when $a_n, b_n > 0$, $a_n \to +\infty$, and
  $b_n \sim k \cdot a_n$ with $k > 0$.
- `Papers.arxiv_2209_03141.tendsto_eulerSeq`,
  `Papers.arxiv_2209_03141.euler_generalized_limit_zero`,
  `Papers.arxiv_2209_03141.euler_generalized_limit_zero_of_isLittleO`,
  `Papers.arxiv_2209_03141.euler_generalized_limit_atTop`, and
  `Papers.arxiv_2209_03141.euler_generalized_limit_atTop_of_isLittleO`: the classical Euler
  limit $\lim_{n \to \infty} e_n = e$ together with the degenerate regimes $b_n / a_n \to 0$
  (equivalently $b_n = o(a_n)$, limit $1$) and $a_n / b_n \to 0$ (equivalently $a_n = o(b_n)$)
  with $a_n \to +\infty$ (limit $+\infty$).

## Source correspondence

- Opening paragraph (`main.tex:43`): `eulerSeq`,
  `strictMonoOn_eulerSeq`, `one_le_eulerSeq`, `two_le_eulerSeq`, `eulerSeq_le_exp_one`,
  `bddBelow_range_eulerSeq`, `bddAbove_range_eulerSeq`, `convergent_eulerSeq`, `tendsto_eulerSeq`.
- Main Theorem (`main.tex:44-49`, ):
  `euler_generalized_limit`.
- Proof of Main Theorem (`main.tex:50-61`): `upperLogAux`,
  `lowerLogAux`, `strictMonoOn_upperLogAux`, `strictMonoOn_lowerLogAux`,
  `one_sub_inv_lt_log_and_log_lt_sub_one`, `inv_one_add_lt_log_one_add_inv`,
  `div_one_add_lt_mul_log_lt_div`, `euler_generalized_limit`.
- Concluding remarks (`main.tex:62`): `tendsto_eulerSeq`,
  `euler_generalized_limit_zero`, `euler_generalized_limit_zero_of_isLittleO`,
  `euler_generalized_limit_atTop`, `euler_generalized_limit_atTop_of_isLittleO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_03141

open Filter Topology Asymptotics

/-! ### Euler's sequence -/

/-- Euler's sequence $e_n = (1 + 1/n)^n$ for $n \in \mathbb{N}$. -/
@[expose]
noncomputable def eulerSeq (n : ℕ) : ℝ :=
  (1 + 1 / (n : ℝ)) ^ n

theorem eulerSeq_def : eulerSeq = fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ n :=
  rfl

@[simp]
theorem eulerSeq_apply (n : ℕ) : eulerSeq n = (1 + 1 / (n : ℝ)) ^ n :=
  rfl

private lemma bernoulli_strict {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    ∀ {n : ℕ}, 2 ≤ n → 1 + (n : ℝ) * x < (1 + x) ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    calc
      1 + ((2 : ℕ) : ℝ) * x = 1 + 2 * x := by norm_num
      _ < 1 + 2 * x + x ^ 2 := by linarith
      _ = (1 + x) ^ 2 := by ring
  | m + 3, _ => by
    have hm2 : 2 ≤ m + 2 := by omega
    have ih := bernoulli_strict hx hx0 hm2
    have h1x : 0 < 1 + x := by linarith
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hmul : 0 < ((m + 2 : ℕ) : ℝ) * x ^ 2 := mul_pos hm_pos hsq
    calc
      1 + ((m + 3 : ℕ) : ℝ) * x = 1 + (((m + 2 : ℕ) : ℝ) + 1) * x := by
        push_cast
        ring
      _ < (1 + ((m + 2 : ℕ) : ℝ) * x) * (1 + x) := by nlinarith
      _ < (1 + x) ^ (m + 2) * (1 + x) := mul_lt_mul_of_pos_right ih h1x
      _ = (1 + x) ^ (m + 3) := by ring

private lemma eulerSeq_succ_lt_succ (n : ℕ) (hn : 1 ≤ n) :
    eulerSeq n < eulerSeq (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsq_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := sq_pos_of_pos hn1_pos
  have hsq_gt_one : (1 : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hdiv_lt : 1 / ((n : ℝ) + 1) ^ 2 < 1 := by
    rw [div_lt_one hsq_pos]
    exact hsq_gt_one
  have hbern : 1 - ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) <
      (1 - 1 / ((n : ℝ) + 1) ^ 2) ^ (n + 1) := by
    have hne : -1 / ((n : ℝ) + 1) ^ 2 ≠ 0 := by
      rw [neg_div, neg_ne_zero]
      exact div_ne_zero one_ne_zero (ne_of_gt hsq_pos)
    have hgt : -1 < -1 / ((n : ℝ) + 1) ^ 2 := by
      rw [neg_div]
      linarith
    have h1 := bernoulli_strict hgt hne (by omega : 2 ≤ n + 1)
    convert h1 using 2 <;> ring
  have hsimp_lhs : 1 - ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) =
      (n : ℝ) / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  have hratio :
      (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) / (1 + 1 / (n : ℝ)) ^ n =
        (1 + 1 / (n : ℝ)) * (1 - 1 / ((n : ℝ) + 1) ^ 2) ^ (n + 1) := by
    have hbase_eq :
        1 + 1 / ((n + 1 : ℕ) : ℝ) =
          (1 + 1 / (n : ℝ)) * (1 - 1 / ((n : ℝ) + 1) ^ 2) := by
      push_cast
      field_simp
      ring
    rw [hbase_eq, mul_pow, pow_succ, mul_assoc]
    have hp_ne : (1 + 1 / (n : ℝ)) ^ n ≠ 0 :=
      pow_ne_zero n (by positivity)
    field_simp [hp_ne]
  have hden_pos : 0 < (1 + 1 / (n : ℝ)) ^ n := pow_pos (by positivity) n
  simp only [eulerSeq_apply]
  rw [← one_lt_div hden_pos, hratio]
  have hprod :
      1 ≤ (1 + 1 / (n : ℝ)) * (1 - ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    rw [hsimp_lhs]
    have heq : (1 + 1 / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
      field_simp
    exact le_of_eq heq.symm
  have hstrict :
      (1 + 1 / (n : ℝ)) * (1 - ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)) <
        (1 + 1 / (n : ℝ)) * (1 - 1 / ((n : ℝ) + 1) ^ 2) ^ (n + 1) :=
    mul_lt_mul_of_pos_left hbern (by positivity)
  exact lt_of_le_of_lt hprod hstrict

/-- Euler's sequence $(e_n)_{n \ge 1}$ is strictly increasing on
$\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem strictMonoOn_eulerSeq : StrictMonoOn eulerSeq (Set.Ici 1) :=
  strictMonoOn_of_lt_succ Set.ordConnected_Ici fun m _ hm _ ↦ eulerSeq_succ_lt_succ m hm

/-- Every term of Euler's sequence $(e_n)_{n \in \mathbb{N}}$ is bounded above by $e = \exp 1$. -/
theorem eulerSeq_le_exp_one (n : ℕ) : eulerSeq n ≤ Real.exp 1 := by
  simp only [eulerSeq_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    calc
      (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by
        rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
        congr 1
        field_simp

/-- The range of Euler's sequence $(e_n)_{n \in \mathbb{N}}$ is bounded above. -/
theorem bddAbove_range_eulerSeq : BddAbove (Set.range eulerSeq) :=
  ⟨Real.exp 1, by rintro _ ⟨n, rfl⟩; exact eulerSeq_le_exp_one n⟩

/-- Every term of Euler's sequence $(e_n)_{n \in \mathbb{N}}$ satisfies $1 \le e_n$. -/
theorem one_le_eulerSeq (n : ℕ) : 1 ≤ eulerSeq n := by
  simp only [eulerSeq_apply]
  exact one_le_pow₀ (by linarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg n)])

/-- For every $n \ge 1$, Euler's sequence satisfies $2 \le e_n$. -/
theorem two_le_eulerSeq {n : ℕ} (hn : 1 ≤ n) : 2 ≤ eulerSeq n := by
  have h1 : eulerSeq 1 = 2 := by
    simp [eulerSeq_apply]
    norm_num
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_of_eq h1.symm
  · exact le_of_lt (h1 ▸ strictMonoOn_eulerSeq (Set.mem_Ici.mpr le_rfl) hn hlt)

/-- The range of Euler's sequence $(e_n)_{n \in \mathbb{N}}$ is bounded below. -/
theorem bddBelow_range_eulerSeq : BddBelow (Set.range eulerSeq) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact one_le_eulerSeq n⟩

/-- Because $(e_n)_{n \ge 1}$ is increasing and bounded above, Euler's sequence is convergent. -/
theorem convergent_eulerSeq : ∃ L : ℝ, Tendsto eulerSeq atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦ eulerSeq (n + 1)
  have hu_mono : Monotone u := by
    intro m n hmn
    exact strictMonoOn_eulerSeq.monotoneOn (by simp) (by simp) (Nat.add_le_add_right hmn 1)
  have hu_bdd : BddAbove (Set.range u) :=
    ⟨Real.exp 1, by rintro _ ⟨n, rfl⟩; exact eulerSeq_le_exp_one (n + 1)⟩
  refine ⟨⨆ n, u n, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_atTop_ciSup hu_mono hu_bdd

/-! ### Auxiliary functions and logarithmic sandwich bounds -/

/-- The upper logarithmic auxiliary function $f(x) = x - 1 - \ln x$. -/
@[expose]
noncomputable def upperLogAux (x : ℝ) : ℝ :=
  x - 1 - Real.log x

theorem upperLogAux_def : upperLogAux = fun x ↦ x - 1 - Real.log x :=
  rfl

@[simp]
theorem upperLogAux_apply (x : ℝ) : upperLogAux x = x - 1 - Real.log x :=
  rfl

/-- The lower logarithmic auxiliary function $g(x) = \ln x - 1 + 1/x$. -/
@[expose]
noncomputable def lowerLogAux (x : ℝ) : ℝ :=
  Real.log x - 1 + 1 / x

theorem lowerLogAux_def : lowerLogAux = fun x ↦ Real.log x - 1 + 1 / x :=
  rfl

@[simp]
theorem lowerLogAux_apply (x : ℝ) : lowerLogAux x = Real.log x - 1 + 1 / x :=
  rfl

/-- Derivative of $f(x) = x - 1 - \ln x$ at any $x > 0$. -/
theorem hasDerivAt_upperLogAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt upperLogAux (1 - x⁻¹) x :=
  ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log (ne_of_gt hx))

/-- For $x > 1$, the derivative of $f(x) = x - 1 - \ln x$ is strictly positive. -/
theorem deriv_upperLogAux_pos {x : ℝ} (hx : 1 < x) :
    0 < deriv upperLogAux x := by
  have hx0 : 0 < x := by linarith
  rw [(hasDerivAt_upperLogAux hx0).deriv]
  have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  linarith

/-- The function $f(x) = x - 1 - \ln x$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_upperLogAux : StrictMonoOn upperLogAux (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact (hasDerivAt_upperLogAux hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact deriv_upperLogAux_pos hx

/-- Derivative of $g(x) = \ln x - 1 + 1/x$ at any $x > 0$. -/
theorem hasDerivAt_lowerLogAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt lowerLogAux (x⁻¹ - x⁻¹ ^ 2) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv (ne_of_gt hx)
  have hd : HasDerivAt (fun t ↦ Real.log t - 1 + 1 / t) (x⁻¹ + -(x ^ 2)⁻¹) x :=
    ((Real.hasDerivAt_log (ne_of_gt hx)).sub_const 1).add hinv
  have hval : x⁻¹ + -(x ^ 2)⁻¹ = x⁻¹ - x⁻¹ ^ 2 := by
    rw [inv_pow, sub_eq_add_neg]
  rw [hval] at hd
  exact hd

/-- For $x > 1$, the derivative of $g(x) = \ln x - 1 + 1/x$ is strictly positive. -/
theorem deriv_lowerLogAux_pos {x : ℝ} (hx : 1 < x) :
    0 < deriv lowerLogAux x := by
  have hx0 : 0 < x := by linarith
  rw [(hasDerivAt_lowerLogAux hx0).deriv]
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  nlinarith

/-- The function $g(x) = \ln x - 1 + 1/x$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_lowerLogAux : StrictMonoOn lowerLogAux (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact (hasDerivAt_lowerLogAux hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact deriv_lowerLogAux_pos hx

/-- Strict logarithmic sandwich inequality $1 - 1/x < \ln x < x - 1$ for every $x > 1$. -/
theorem one_sub_inv_lt_log_and_log_lt_sub_one {x : ℝ} (hx : 1 < x) :
    1 - 1 / x < Real.log x ∧ Real.log x < x - 1 := by
  have h1 : (1 : ℝ) ∈ Set.Ici 1 := le_rfl
  have hx_mem : x ∈ Set.Ici 1 := le_of_lt hx
  have hg := strictMonoOn_lowerLogAux h1 hx_mem hx
  have hf := strictMonoOn_upperLogAux h1 hx_mem hx
  simp only [lowerLogAux_apply, upperLogAux_apply, Real.log_one, div_one] at hg hf
  constructor <;> linarith

/-- Strict bounds $1/(1 + a) < \ln(1 + 1/a) < 1/a$ for every positive real $a > 0$. -/
theorem inv_one_add_lt_log_one_add_inv {a : ℝ} (ha : 0 < a) :
    1 / (1 + a) < Real.log (1 + 1 / a) ∧ Real.log (1 + 1 / a) < 1 / a := by
  have hx : 1 < 1 + 1 / a := by
    have : 0 < 1 / a := one_div_pos.mpr ha
    linarith
  obtain ⟨hlow, hhigh⟩ := one_sub_inv_lt_log_and_log_lt_sub_one hx
  have hlow_eq : 1 - 1 / (1 + 1 / a) = 1 / (1 + a) := by
    field_simp
    ring
  have hhigh_eq : 1 + 1 / a - 1 = 1 / a := by ring
  rw [hlow_eq] at hlow
  rw [hhigh_eq] at hhigh
  exact ⟨hlow, hhigh⟩

/-- Multiplying by $b > 0$ yields $b/(1 + a) < b \ln(1 + 1/a) < b/a$ for $a, b > 0$. -/
theorem div_one_add_lt_mul_log_lt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b / (1 + a) < b * Real.log (1 + 1 / a) ∧ b * Real.log (1 + 1 / a) < b / a := by
  obtain ⟨hlow, hhigh⟩ := inv_one_add_lt_log_one_add_inv ha
  constructor
  · calc
      b / (1 + a) = b * (1 / (1 + a)) := by ring
      _ < b * Real.log (1 + 1 / a) := mul_lt_mul_of_pos_left hlow hb
  · calc
      b * Real.log (1 + 1 / a) < b * (1 / a) := mul_lt_mul_of_pos_left hhigh hb
      _ = b / a := by ring

/-! ### Main generalized Euler limit theorem and asymptotic regimes -/

private lemma tendsto_self_div_one_add {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_top : Tendsto a atTop atTop) :
    Tendsto (fun n ↦ a n / (1 + a n)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n ↦ (a n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha_top
  have hden : Tendsto (fun n ↦ (a n)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
    hinv.add tendsto_const_nhds
  rw [zero_add] at hden
  have hlim : Tendsto (fun n ↦ ((a n)⁻¹ + 1)⁻¹) atTop (𝓝 1⁻¹) :=
    hden.inv₀ one_ne_zero
  rw [inv_one] at hlim
  refine hlim.congr fun n ↦ ?_
  have hne : a n ≠ 0 := ne_of_gt (ha_pos n)
  have h1ne : 1 + a n ≠ 0 := by linarith [ha_pos n]
  field_simp [hne, h1ne]

private lemma tendsto_div_of_isEquivalent_mul {a b : ℕ → ℝ} {k : ℝ}
    (ha_pos : ∀ n, 0 < a n) (hk : 0 < k) (hab : b ~[atTop] fun n ↦ k * a n) :
    Tendsto (fun n ↦ b n / a n) atTop (𝓝 k) := by
  have hne : ∀ᶠ n in atTop, k * a n ≠ 0 :=
    Eventually.of_forall fun n ↦ mul_ne_zero (ne_of_gt hk) (ne_of_gt (ha_pos n))
  have h1 : Tendsto (fun n ↦ b n / (k * a n)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp hab
  have h2 : Tendsto (fun n ↦ k * (b n / (k * a n))) atTop (𝓝 (k * 1)) :=
    h1.const_mul k
  rw [mul_one] at h2
  refine h2.congr fun n ↦ ?_
  have hkne : k ≠ 0 := ne_of_gt hk
  have hane : a n ≠ 0 := ne_of_gt (ha_pos n)
  field_simp [hkne, hane]

private lemma rpow_one_add_inv_eq_exp {a b : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (n : ℕ) :
    (1 + 1 / a n) ^ b n = Real.exp (b n * Real.log (1 + 1 / a n)) := by
  have hbase : 0 < 1 + 1 / a n := by
    have : 0 < 1 / a n := one_div_pos.mpr (ha_pos n)
    linarith
  rw [Real.rpow_def_of_pos hbase, mul_comm]

/-- If $\{a_n\}$ and $\{b_n\}$ are sequences of positive real numbers with $a_n \to +\infty$ and
$b_n \sim k \cdot a_n$ for some $k > 0$, then $\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = e^k$. -/
theorem euler_generalized_limit {a b : ℕ → ℝ} {k : ℝ}
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_top : Tendsto a atTop atTop) (hk : 0 < k)
    (hab : b ~[atTop] fun n ↦ k * a n) :
    Tendsto (fun n ↦ (1 + 1 / a n) ^ b n) atTop (𝓝 (Real.exp k)) := by
  have hupper : Tendsto (fun n ↦ b n / a n) atTop (𝓝 k) :=
    tendsto_div_of_isEquivalent_mul ha_pos hk hab
  have hratio : Tendsto (fun n ↦ a n / (1 + a n)) atTop (𝓝 1) :=
    tendsto_self_div_one_add ha_pos ha_top
  have hlower : Tendsto (fun n ↦ b n / (1 + a n)) atTop (𝓝 k) := by
    have hmul : Tendsto (fun n ↦ (b n / a n) * (a n / (1 + a n))) atTop (𝓝 (k * 1)) :=
      hupper.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    have hane : a n ≠ 0 := ne_of_gt (ha_pos n)
    have h1ne : 1 + a n ≠ 0 := by linarith [ha_pos n]
    field_simp [hane, h1ne]
  have hlog : Tendsto (fun n ↦ b n * Real.log (1 + 1 / a n)) atTop (𝓝 k) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun n ↦ ?_) (fun n ↦ ?_)
    · exact le_of_lt (div_one_add_lt_mul_log_lt_div (ha_pos n) (hb_pos n)).1
    · exact le_of_lt (div_one_add_lt_mul_log_lt_div (ha_pos n) (hb_pos n)).2
  have hexp : Tendsto (fun n ↦ Real.exp (b n * Real.log (1 + 1 / a n))) atTop (𝓝 (Real.exp k)) :=
    (Real.continuous_exp.tendsto k).comp hlog
  exact hexp.congr fun n ↦ (rpow_one_add_inv_eq_exp ha_pos n).symm

/-- Classical Euler limit: $\lim_{n \to \infty} (1 + 1/n)^n = e$. -/
theorem tendsto_eulerSeq : Tendsto eulerSeq atTop (𝓝 (Real.exp 1)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hab : a ~[atTop] fun n ↦ 1 * a n := by
    simp only [one_mul]
    exact IsEquivalent.refl
  have hmain := euler_generalized_limit ha_pos ha_pos ha_top zero_lt_one hab
  refine hmain.congr fun n ↦ ?_
  simp only [eulerSeq_apply, a]
  rw [← Nat.cast_add_one, Real.rpow_natCast]

/-- Sublinear exponent regime: if $a_n, b_n > 0$ and $b_n / a_n \to 0$, then
$\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = 1$. -/
theorem euler_generalized_limit_zero {a b : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (hab_zero : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 + 1 / a n) ^ b n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n ↦ b n * Real.log (1 + 1 / a n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab_zero
      (fun n ↦ ?_) (fun n ↦ ?_)
    · have hlow := (div_one_add_lt_mul_log_lt_div (ha_pos n) (hb_pos n)).1
      have hnonneg : 0 ≤ b n / (1 + a n) :=
        div_nonneg (le_of_lt (hb_pos n)) (by linarith [ha_pos n])
      linarith
    · exact le_of_lt (div_one_add_lt_mul_log_lt_div (ha_pos n) (hb_pos n)).2
  have hexp : Tendsto (fun n ↦ Real.exp (b n * Real.log (1 + 1 / a n))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun n ↦ (rpow_one_add_inv_eq_exp ha_pos n).symm

/-- Sublinear exponent regime in little-$o$ form: if $a_n, b_n > 0$ and $b_n = o(a_n)$, then
$\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = 1$. -/
theorem euler_generalized_limit_zero_of_isLittleO {a b : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (hab : b =o[atTop] a) :
    Tendsto (fun n ↦ (1 + 1 / a n) ^ b n) atTop (𝓝 1) :=
  euler_generalized_limit_zero ha_pos hb_pos hab.tendsto_div_nhds_zero

/-- Superlinear exponent regime: if $a_n, b_n > 0$, $a_n \to +\infty$, and $a_n / b_n \to 0$, then
$\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = +\infty$. -/
theorem euler_generalized_limit_atTop {a b : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_top : Tendsto a atTop atTop)
    (hba_zero : Tendsto (fun n ↦ a n / b n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 + 1 / a n) ^ b n) atTop atTop := by
  have hinv_top : Tendsto (fun n ↦ b n / a n) atTop atTop := by
    have hpos : ∀ᶠ n in atTop, 0 < a n / b n :=
      Eventually.of_forall fun n ↦ div_pos (ha_pos n) (hb_pos n)
    have hnhds : Tendsto (fun n ↦ a n / b n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hba_zero hpos
    have ht := Tendsto.inv_tendsto_nhdsGT_zero hnhds
    refine ht.congr fun n ↦ ?_
    dsimp only [Pi.inv_apply]
    rw [inv_div]
  have hratio : Tendsto (fun n ↦ a n / (1 + a n)) atTop (𝓝 1) :=
    tendsto_self_div_one_add ha_pos ha_top
  have hlower : Tendsto (fun n ↦ b n / (1 + a n)) atTop atTop := by
    have hmul : Tendsto (fun n ↦ (b n / a n) * (a n / (1 + a n))) atTop atTop :=
      Filter.Tendsto.atTop_mul_pos zero_lt_one hinv_top hratio
    refine hmul.congr fun n ↦ ?_
    have hane : a n ≠ 0 := ne_of_gt (ha_pos n)
    have h1ne : 1 + a n ≠ 0 := by linarith [ha_pos n]
    field_simp [hane, h1ne]
  have hlog : Tendsto (fun n ↦ b n * Real.log (1 + 1 / a n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_of_lt (div_one_add_lt_mul_log_lt_div (ha_pos n) (hb_pos n)).1)
      hlower
  have hexp : Tendsto (fun n ↦ Real.exp (b n * Real.log (1 + 1 / a n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlog
  exact hexp.congr fun n ↦ (rpow_one_add_inv_eq_exp ha_pos n).symm

/-- Superlinear exponent regime in little-$o$ form: if $a_n, b_n > 0$, $a_n \to +\infty$, and
$a_n = o(b_n)$, then $\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = +\infty$. -/
theorem euler_generalized_limit_atTop_of_isLittleO {a b : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_top : Tendsto a atTop atTop)
    (hba : a =o[atTop] b) :
    Tendsto (fun n ↦ (1 + 1 / a n) ^ b n) atTop atTop :=
  euler_generalized_limit_atTop ha_pos hb_pos ha_top hba.tendsto_div_nhds_zero

/-! ### Non-vacuity and concrete asymptotic instantiations -/

/-- Concrete instantiation of `euler_generalized_limit`: for $a_n = 2n + 3$ and $b_n = 6n + 1$,
all hypotheses hold jointly and $\lim_{n \to \infty} (1 + 1/(2n+3))^{6n+1} = e^3$. -/
theorem example_linear_asymptotic_limit :
    Tendsto (fun n : ℕ ↦ (1 + 1 / (2 * (n : ℝ) + 3)) ^ (6 * (n : ℝ) + 1))
      atTop (𝓝 (Real.exp 3)) := by
  let a : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) + 3
  let b : ℕ → ℝ := fun n ↦ 6 * (n : ℝ) + 1
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by dsimp [b]; positivity
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop 3
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hab : b ~[atTop] fun n ↦ 3 * a n := by
    refine isEquivalent_of_tendsto_one ?_
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ (6 + (n : ℝ)⁻¹) / (6 + 9 * (n : ℝ)⁻¹)) atTop
        (𝓝 ((6 + 0) / (6 + 9 * 0))) :=
      (tendsto_const_nhds.add hinv).div
        (tendsto_const_nhds.add (hinv.const_mul 9)) (by norm_num)
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    dsimp [a, b]
    field_simp [hnpos]
    ring
  exact euler_generalized_limit ha_pos hb_pos ha_top (by norm_num) hab

/-- Concrete instantiation of `euler_generalized_limit_zero`: for $a_n = (n + 1)^2$ and
$b_n = n + 1$, all hypotheses hold jointly and $\lim_{n \to \infty} (1 + 1/(n+1)^2)^{n+1} = 1$. -/
theorem example_sublinear_exponent_limit :
    Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1) ^ 2) ^ ((n : ℝ) + 1))
      atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by dsimp [b]; positivity
  have hab_zero : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine hbase.congr fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [a, b]
    field_simp [hn1]
  exact euler_generalized_limit_zero ha_pos hb_pos hab_zero

/-- Concrete instantiation of `euler_generalized_limit_atTop`: for $a_n = n + 1$ and
$b_n = (n + 1)^2$, all hypotheses hold jointly and
$\lim_{n \to \infty} (1 + 1/(n+1))^{(n+1)^2} = +\infty$. -/
theorem example_superlinear_exponent_limit :
    Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) ^ 2))
      atTop atTop := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by dsimp [b]; positivity
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hba_zero : Tendsto (fun n ↦ a n / b n) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine hbase.congr fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [a, b]
    field_simp [hn1]
  exact euler_generalized_limit_atTop ha_pos hb_pos ha_top hba_zero

end Papers.arxiv_2209_03141
