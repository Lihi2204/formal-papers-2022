module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Gamal, Fu-Gui Shi, "Existence and
   uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_\mathcal{M}-$metric
   space", arXiv:2206.06345 (v1), https://arxiv.org/abs/2206.06345. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06345.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Generalized $\Delta$-Implicit Contractions on Closed $G_{\mathcal{M}}$-Balls

This module formalizes Theorem 3.6 and the shared $m$-th root and geometric-product machinery of
Section 3 of Mohamed Gamal and Fu-Gui Shi, *"Existence and uniqueness of fixed point on closed ball
in multiplicative $\mathbf{G}_{\mathcal{M}}$-metric space"*, `arXiv:2206.06345v1`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2206_06345.mthRoot`: real $m$-th root $x^{1/m}$ and order/algebraic lemmas.
- `Papers.arxiv_2206_06345.deltaImplicitBound`: the five-term generalized $\Delta$-implicit
  contraction bound $\mathcal{M}(\nu, \varpi, \vartheta)$.
- `Papers.arxiv_2206_06345.picard_mem_and_converges_of_deltaImplicit`: closed-ball invariance
  and convergence of Picard iterates for unordered $\Delta$-implicit contractions.
- `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedGBall_of_deltaImplicit`: Theorem 3.6
  (unordered) across the full range $\eta \in [0, 1)$.
- `Papers.arxiv_2206_06345.exists_fixedPt_closedGBall_of_ordered_deltaImplicit`: ordered
  comparable-triple Theorem 3.6 existence, Picard convergence, and uniqueness among comparable
  fixed points across $\eta \in [0, 1)$.
- `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedGBall_of_ordered_deltaImplicit_of_symm`:
  ordered comparable-triple Theorem 3.6 with full closed-ball uniqueness for symmetric
  multiplicative $G_{\mathcal{M}}$-metrics under closed-ball common lower bounds.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_06345/README.md` for the multiplicative
center-displacement repair $1 \le \gamma$ and $G(\nu_0, F\nu_0, F\nu_0) \le \gamma^{1 - \eta}$,
closed-ball uniqueness scoping, and evaluation on the permuted triple $(\nu_{j+1}, \nu_j,
\nu_{j+1})$
covering all $\eta \in [0, 1)$.
-/

public section

namespace Papers.arxiv_2206_06345

open Filter Set Metric GMetric
open scoped Topology

/-! ### $m$-th Root and Generalized $\Delta$-Implicit Bound -/

section RootAndDeltaBound

/-- Real $m$-th root $x^{1/m}$ used in multiplicative contraction inequalities. -/
noncomputable def mthRoot (m : ℕ) (x : ℝ) : ℝ := x ^ (1 / (m : ℝ))

/-- Definitional unfolding of `mthRoot`. -/
lemma mthRoot_def (m : ℕ) (x : ℝ) : mthRoot m x = x ^ (1 / (m : ℝ)) := by rfl

/-- Pointwise evaluation of `mthRoot`. -/
@[grind =]
lemma mthRoot_apply (m : ℕ) (x : ℝ) : mthRoot m x = x ^ (1 / (m : ℝ)) := by rfl

/-- The $m$-th root of $1$ is $1$. -/
@[simp, grind =]
lemma mthRoot_one (m : ℕ) : mthRoot m 1 = 1 := by
  rw [mthRoot_apply, Real.one_rpow]

/-- For $m = 1$, `mthRoot 1 x` equals $x$. -/
@[simp, grind =]
lemma mthRoot_first (x : ℝ) : mthRoot 1 x = x := by
  rw [mthRoot_apply, Nat.cast_one, div_one, Real.rpow_one]

/-- Nonnegativity of `mthRoot m x` for $0 \le x$. -/
lemma mthRoot_nonneg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mthRoot m x := by
  rw [mthRoot_apply]
  exact Real.rpow_nonneg hx _

/-- Lower bound $1 \le \mathrm{mthRoot}\;m\;x$ whenever $1 \le x$. -/
lemma one_le_mthRoot {m : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ mthRoot m x := by
  rw [mthRoot_apply]
  exact Real.one_le_rpow hx (by positivity)

/-- Multiplicativity of `mthRoot m` on nonnegative reals. -/
lemma mthRoot_mul {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mthRoot m (x * y) = mthRoot m x * mthRoot m y := by
  rw [mthRoot_apply, mthRoot_apply, mthRoot_apply, Real.mul_rpow hx hy]

private lemma mthRoot_mono {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    mthRoot m x ≤ mthRoot m y := by
  rw [mthRoot_apply, mthRoot_apply]
  exact Real.rpow_le_rpow hx hxy (by positivity)

private lemma mthRoot_rpow_comm {m : ℕ} {x : ℝ} (hx : 0 ≤ x) (η : ℝ) :
    (mthRoot m x) ^ η = mthRoot m (x ^ η) := by
  rw [mthRoot_apply, mthRoot_apply, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx]

/-- Equivalence between $m$-th root contraction $\sqrt[m]{x} \le (\sqrt[m]{y})^{\eta}$ and
$x \le y^{\eta}$ for $m > 0$ and $x, y \ge 0$. -/
lemma mthRoot_le_rpow_iff {m : ℕ} (hm : 0 < m) {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mthRoot m x ≤ (mthRoot m y) ^ η ↔ x ≤ y ^ η := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hinv_pos : 0 < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
  rw [mthRoot_rpow_comm hy η, mthRoot_apply, mthRoot_apply]
  exact Real.rpow_le_rpow_iff hx (Real.rpow_nonneg hy η) hinv_pos

private lemma eq_one_of_mthRoot_eq_one {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 1 ≤ x)
    (h1 : mthRoot m x = 1) : x = 1 := by
  have hle : mthRoot m x ≤ (mthRoot m 1) ^ (1 : ℝ) := by
    rw [h1, mthRoot_one, Real.one_rpow]
  have hx1 : x ≤ 1 := by
    simpa using (mthRoot_le_rpow_iff hm (zero_le_one.trans hx) zero_le_one).mp hle
  exact le_antisymm hx1 hx

/-- Continuity of constant real powers along positive convergent sequences. -/
lemma tendsto_rpow_const_of_pos {u : ℕ → ℝ} {s : ℝ} (hs : 0 < s) (hu0 : ∀ k, 0 < u k)
    (hu : Tendsto u atTop (𝓝 s)) (p : ℝ) :
    Tendsto (fun k ↦ (u k) ^ p) atTop (𝓝 (s ^ p)) := by
  simp_rw [Real.rpow_def_of_pos hs, fun k ↦ Real.rpow_def_of_pos (hu0 k)]
  have hlog : Tendsto (fun k ↦ Real.log (u k)) atTop (𝓝 (Real.log s)) :=
    (Real.continuousAt_log hs.ne').tendsto.comp hu
  exact (Real.continuous_exp.tendsto _).comp (hlog.mul_const p)

private lemma tendsto_mthRoot_one (m : ℕ) {u : ℕ → ℝ} (hu0 : ∀ k, 0 < u k)
    (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun k ↦ mthRoot m (u k)) atTop (𝓝 1) := by
  simpa only [mthRoot_apply, Real.one_rpow] using
    tendsto_rpow_const_of_pos zero_lt_one hu0 hu (1 / (m : ℝ))

/-- Generalized $\Delta$-implicit contraction bound $\mathcal{M}(\nu, \varpi, \vartheta)$ for a
self-map $F : L \to L$ on a multiplicative $G_{\mathcal{M}}$-metric space. -/
noncomputable def deltaImplicitBound {L : Type*} (G : L → L → L → ℝ) (F : L → L)
    (m : ℕ) (η : ℝ) (ν ϖ ϑ : L) : ℝ :=
  (max (max (max (max
    (mthRoot m (G ν ϖ ϑ))
    (mthRoot m (G ν (F ν) (F ν))))
    (mthRoot m (G ϖ (F ϖ) (F ϖ))))
    (mthRoot m (G ν (F ϖ) (F ϖ))))
    (mthRoot m (min (G ϑ (F ν) (F ν)) (G ν ϑ ϑ)))) ^ η

/-- Definitional unfolding of `deltaImplicitBound`. -/
lemma deltaImplicitBound_def {L : Type*} (G : L → L → L → ℝ) (F : L → L)
    (m : ℕ) (η : ℝ) (ν ϖ ϑ : L) :
    deltaImplicitBound G F m η ν ϖ ϑ =
      (max (max (max (max
        (mthRoot m (G ν ϖ ϑ))
        (mthRoot m (G ν (F ν) (F ν))))
        (mthRoot m (G ϖ (F ϖ) (F ϖ))))
        (mthRoot m (G ν (F ϖ) (F ϖ))))
        (mthRoot m (min (G ϑ (F ν) (F ν)) (G ν ϑ ϑ)))) ^ η := by rfl

/-- Pointwise evaluation of `deltaImplicitBound`. -/
@[grind =]
lemma deltaImplicitBound_apply {L : Type*} (G : L → L → L → ℝ) (F : L → L)
    (m : ℕ) (η : ℝ) (ν ϖ ϑ : L) :
    deltaImplicitBound G F m η ν ϖ ϑ =
      (max (max (max (max
        (mthRoot m (G ν ϖ ϑ))
        (mthRoot m (G ν (F ν) (F ν))))
        (mthRoot m (G ϖ (F ϖ) (F ϖ))))
        (mthRoot m (G ν (F ϖ) (F ϖ))))
        (mthRoot m (min (G ϑ (F ν) (F ν)) (G ν ϑ ϑ)))) ^ η := by rfl

/-- The pure $m$-th root contraction bound $(\sqrt[m]{G(\nu, \varpi, \vartheta)})^{\eta}$ is
bounded above by `deltaImplicitBound`. -/
lemma rpow_mthRoot_le_deltaImplicitBound {L : Type*} {G : L → L → L → ℝ}
    (hG : IsMultiplicativeGMetric G) (F : L → L) (m : ℕ) {η : ℝ} (hη : 0 ≤ η) (ν ϖ ϑ : L) :
    (mthRoot m (G ν ϖ ϑ)) ^ η ≤ deltaImplicitBound G F m η ν ϖ ϑ := by
  rw [deltaImplicitBound_apply]
  refine Real.rpow_le_rpow (mthRoot_nonneg (hG.nonneg ν ϖ ϑ)) ?_ hη
  exact (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
    (le_max_left _ _)

end RootAndDeltaBound

/-! ### Real-Power and Geometric-Product Auxiliary Lemmas -/

section PowerHelpers

private lemma eq_one_of_one_le_of_le_rpow {a η : ℝ} (ha : 1 ≤ a) (hη₁ : η < 1)
    (hle : a ≤ a ^ η) : a = 1 := by
  by_contra hne
  have hgt : 1 < a := lt_of_le_of_ne ha (Ne.symm hne)
  have hlt : a ^ η < a ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hgt hη₁
  rw [Real.rpow_one] at hlt
  exact hlt.not_ge hle

private lemma sum_range_pow_eq {η : ℝ} (hη₁ : η < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, η ^ j) = (1 - η ^ n) / (1 - η) := by
  have hsub : 1 - η ≠ 0 := sub_ne_zero.mpr hη₁.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp [hsub]
    ring

private lemma prod_rpow_geom_eq {b η : ℝ} (hb : 0 < b) (hη₁ : η < 1) (n : ℕ) :
    (∏ j ∈ Finset.range n, b ^ (η ^ j)) = b ^ ((1 - η ^ n) / (1 - η)) := by
  have hprod : ∀ m : ℕ, (∏ j ∈ Finset.range m, b ^ (η ^ j)) =
      b ^ (∑ j ∈ Finset.range m, η ^ j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, Real.rpow_add hb]
  rw [hprod n, sum_range_pow_eq hη₁ n]

private lemma rpow_geom_le_gamma_sub {b η γ : ℝ} (hb : 1 ≤ b) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hγ : 1 ≤ γ) (hball : b ≤ γ ^ (1 - η)) (n : ℕ) :
    b ^ ((1 - η ^ n) / (1 - η)) ≤ γ ^ (1 - η ^ n) := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη₁
  have hpow_le : η ^ n ≤ 1 := pow_le_one₀ hη₀ hη₁.le
  have hexp_nonneg : 0 ≤ (1 - η ^ n) / (1 - η) :=
    div_nonneg (sub_nonneg.mpr hpow_le) h1η.le
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  calc
    b ^ ((1 - η ^ n) / (1 - η)) ≤ (γ ^ (1 - η)) ^ ((1 - η ^ n) / (1 - η)) :=
      Real.rpow_le_rpow hb0 hball hexp_nonneg
    _ = γ ^ ((1 - η) * ((1 - η ^ n) / (1 - η))) := (Real.rpow_mul hγ0 _ _).symm
    _ = γ ^ (1 - η ^ n) := by congr 1; exact mul_div_cancel₀ _ h1η.ne'

/-- Upper bound $\gamma^{1 - \eta^n} \le \gamma$ for $0 \le \eta$ and $1 \le \gamma$. -/
lemma gamma_rpow_one_sub_pow_le {η γ : ℝ} (hη₀ : 0 ≤ η) (hγ : 1 ≤ γ) (n : ℕ) :
    γ ^ (1 - η ^ n) ≤ γ := by
  have hpow_nonneg : 0 ≤ η ^ n := pow_nonneg hη₀ n
  calc
    γ ^ (1 - η ^ n) ≤ γ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hγ (by linarith)
    _ = γ := Real.rpow_one γ

private lemma prod_shift_rpow_le_gamma_pow {b η γ : ℝ} (hb : 1 ≤ b) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hγ : 1 ≤ γ) (hball : b ≤ γ ^ (1 - η)) (j k : ℕ) :
    (∏ i ∈ Finset.range k, b ^ (η ^ (j + i))) ≤ γ ^ (η ^ j) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have h1η : 0 < 1 - η := sub_pos.mpr hη₁
  have hbpow_pos : 0 < b ^ (η ^ j) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _
  have hrewrite : ∀ i, b ^ (η ^ (j + i)) = (b ^ (η ^ j)) ^ (η ^ i) := fun i ↦ by
    rw [← Real.rpow_mul hb0, pow_add]
  simp_rw [hrewrite]
  rw [prod_rpow_geom_eq hbpow_pos hη₁ k, ← Real.rpow_mul hb0]
  have hpow_nonneg : 0 ≤ η ^ k := pow_nonneg hη₀ k
  have hfrac_le : (1 - η ^ k) / (1 - η) ≤ 1 / (1 - η) :=
    div_le_div_of_nonneg_right (by linarith) h1η.le
  have hexp_le : η ^ j * ((1 - η ^ k) / (1 - η)) ≤ η ^ j / (1 - η) := by
    calc
      η ^ j * ((1 - η ^ k) / (1 - η)) ≤ η ^ j * (1 / (1 - η)) :=
        mul_le_mul_of_nonneg_left hfrac_le (pow_nonneg hη₀ j)
      _ = η ^ j / (1 - η) := mul_one_div (η ^ j) (1 - η)
  have hexp_nonneg : 0 ≤ η ^ j / (1 - η) := div_nonneg (pow_nonneg hη₀ j) h1η.le
  calc
    b ^ (η ^ j * ((1 - η ^ k) / (1 - η))) ≤ b ^ (η ^ j / (1 - η)) :=
      Real.rpow_le_rpow_of_exponent_le hb hexp_le
    _ ≤ (γ ^ (1 - η)) ^ (η ^ j / (1 - η)) :=
      Real.rpow_le_rpow hb0 hball hexp_nonneg
    _ = γ ^ ((1 - η) * (η ^ j / (1 - η))) := (Real.rpow_mul hγ0 _ _).symm
    _ = γ ^ (η ^ j) := by congr 1; exact mul_div_cancel₀ _ h1η.ne'

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (n : ℕ) (hf : ∀ i < n, 0 ≤ f i)
    (hfg : ∀ i < n, f i ≤ g i) :
    (∏ i ∈ Finset.range n, f i) ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range n, g i :=
      Finset.prod_nonneg fun i hi ↦ (hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).trans
        (hfg i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    exact mul_le_mul (ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi)))
      (hfg n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n)) hprod_nonneg

/-- For $0 \le \eta < 1$ and $0 < c$, $c^{\eta^j} \to 1$ as $j \to \infty$. -/
lemma tendsto_rpow_pow_one {c η : ℝ} (hc : 0 < c) (hη₀ : 0 ≤ η) (hη₁ : η < 1) :
    Tendsto (fun j ↦ c ^ (η ^ j)) atTop (𝓝 1) := by
  simp_rw [Real.rpow_def_of_pos hc]
  have hpow : Tendsto (fun j ↦ Real.log c * η ^ j) atTop (𝓝 (Real.log c * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hη₀ hη₁).const_mul (Real.log c)
  rw [mul_zero] at hpow
  simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hpow

/-- Cauchyness of a sequence satisfying consecutive geometric ratio bounds
$G(u_j, u_{j+1}, u_{j+1}) \le b^{\eta^j}$ with $b \le \gamma^{1 - \eta}$. -/
lemma isGCauchySeq_of_step_rpow {L : Type*} {G : L → L → L → ℝ}
    (hG : IsMultiplicativeGMetric G) {u : ℕ → L} {b η γ : ℝ}
    (hb : 1 ≤ b) (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ) (hball : b ≤ γ ^ (1 - η))
    (hstep : ∀ j, G (u j) (u (j + 1)) (u (j + 1)) ≤ b ^ (η ^ j)) :
    IsGCauchySeq G u := by
  have hshift : ∀ j k, G (u j) (u (j + k)) (u (j + k)) ≤ γ ^ (η ^ j) := fun j k ↦ by
    calc
      G (u j) (u (j + k)) (u (j + k))
        ≤ ∏ i ∈ Finset.range k, G (u (j + i)) (u (j + i + 1)) (u (j + i + 1)) :=
          hG.le_prod_chain_add u j k
      _ ≤ ∏ i ∈ Finset.range k, b ^ (η ^ (j + i)) :=
          prod_range_le_prod_range k (fun i _ ↦ hG.nonneg _ _ _) (fun i _ ↦ hstep (j + i))
      _ ≤ γ ^ (η ^ j) := prod_shift_rpow_le_gamma_pow hb hη₀ hη₁ hγ hball j k
  refine hG.isMulGCauchySeq_of_tendsto_pair_shift fun ε hε ↦ ?_
  have htend := tendsto_rpow_pow_one (zero_lt_one.trans_le hγ) hη₀ hη₁
  rw [Metric.tendsto_atTop] at htend
  rcases htend ε hε with ⟨N, hN⟩
  refine ⟨N, fun j k hj ↦ ?_⟩
  have hdist := hN j hj
  have h1le : 1 ≤ γ ^ (η ^ j) := Real.one_le_rpow hγ (pow_nonneg hη₀ j)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1le)] at hdist
  exact (hshift j k).trans_lt (by linarith)

/-- Iterated chain distance bound $G(u_0, u_n, u_n) \le \gamma^{1 - \eta^n}$ from consecutive
geometric step bounds. -/
lemma chain_le_gamma_sub {L : Type*} {G : L → L → L → ℝ}
    (hG : IsMultiplicativeGMetric G) (u : ℕ → L) {b η γ : ℝ}
    (hb : 1 ≤ b) (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ) (hball : b ≤ γ ^ (1 - η))
    (n : ℕ) (hstep : ∀ j < n, G (u j) (u (j + 1)) (u (j + 1)) ≤ b ^ (η ^ j)) :
    G (u 0) (u n) (u n) ≤ γ ^ (1 - η ^ n) :=
  (hG.le_prod_chain u n).trans <|
    (prod_range_le_prod_range n (fun j _ ↦ hG.nonneg _ _ _) hstep).trans <| by
      rw [prod_rpow_geom_eq (zero_lt_one.trans_le hb) hη₁ n]
      exact rpow_geom_le_gamma_sub hb hη₀ hη₁ hγ hball n

/-- One-step geometric exponent propagation: $x \le y^\eta$ and $y \le b^{\eta^k}$ imply
$x \le b^{\eta^{k+1}}$. -/
lemma rpow_step_pow_succ {x y b η : ℝ} {k : ℕ} (hy : 0 ≤ y) (hb : 0 ≤ b) (hη₀ : 0 ≤ η)
    (hxy : x ≤ y ^ η) (hyb : y ≤ b ^ (η ^ k)) : x ≤ b ^ (η ^ (k + 1)) := by
  calc
    x ≤ y ^ η := hxy
    _ ≤ (b ^ (η ^ k)) ^ η := Real.rpow_le_rpow hy hyb hη₀
    _ = b ^ (η ^ (k + 1)) := by rw [← Real.rpow_mul hb, pow_succ]

end PowerHelpers

/-! ### Generalized $\Delta$-Implicit Contraction Theorems (Theorem 3.6) -/

section DeltaImplicitContraction

private lemma deltaImplicitBound_le_rpow_of_bounds {L : Type*} {G : L → L → L → ℝ}
    (hG : IsMultiplicativeGMetric G) {F : L → L} {m : ℕ} {η : ℝ} (hη₀ : 0 ≤ η)
    {ν ϖ ϑ : L} {B : ℝ}
    (ht1 : mthRoot m (G ν ϖ ϑ) ≤ B)
    (ht2 : mthRoot m (G ν (F ν) (F ν)) ≤ B)
    (ht3 : mthRoot m (G ϖ (F ϖ) (F ϖ)) ≤ B)
    (ht4 : mthRoot m (G ν (F ϖ) (F ϖ)) ≤ B)
    (ht5 : mthRoot m (min (G ϑ (F ν) (F ν)) (G ν ϑ ϑ)) ≤ B) :
    deltaImplicitBound G F m η ν ϖ ϑ ≤ B ^ η := by
  rw [deltaImplicitBound_apply]
  refine Real.rpow_le_rpow ?_ (max_le (max_le (max_le (max_le ht1 ht2) ht3) ht4) ht5) hη₀
  exact (mthRoot_nonneg (hG.nonneg _ _ _)).trans
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
      (le_max_left _ _))

/-- Consecutive-step contraction at `(F x, x, F x)` from a single $\Delta$-implicit evaluation. -/
private lemma step_le_rpow_of_deltaImplicit_at {L : Type*} {G : L → L → L → ℝ}
    (hG : IsMultiplicativeGMetric G) {F : L → L} {m : ℕ} (hm : 0 < m)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) {x : L}
    (hraw : mthRoot m (G (F (F x)) (F x) (F (F x))) ≤ deltaImplicitBound G F m η (F x) x (F x)) :
    G (F x) (F (F x)) (F (F x)) ≤ (G x (F x) (F x)) ^ η := by
  let A : ℝ := mthRoot m (G x (F x) (F x))
  let B : ℝ := mthRoot m (G (F x) (F (F x)) (F (F x)))
  have hA1 : 1 ≤ A := one_le_mthRoot (hG.one_le x (F x) (F x))
  have hB1 : 1 ≤ B := one_le_mthRoot (hG.one_le (F x) (F (F x)) (F (F x)))
  rw [hG.symm_yxz (F (F x)) (F x) (F (F x))] at hraw
  have ht1 : mthRoot m (G (F x) x (F x)) ≤ max A B := by
    rw [hG.symm_yxz (F x) x (F x)]; exact le_max_left A B
  have ht4 : mthRoot m (G (F x) (F x) (F x)) ≤ max A B := by
    rw [hG.self (F x), mthRoot_one]; exact hA1.trans (le_max_left A B)
  have ht5 : mthRoot m (min (G (F x) (F (F x)) (F (F x))) (G (F x) (F x) (F x))) ≤ max A B := by
    have hmin0 : 0 ≤ min (G (F x) (F (F x)) (F (F x))) (G (F x) (F x) (F x)) :=
      le_min (hG.nonneg _ _ _) (hG.nonneg _ _ _)
    have hmin1 : min (G (F x) (F (F x)) (F (F x))) (G (F x) (F x) (F x)) ≤ 1 := by
      rw [hG.self (F x)]; exact min_le_right _ _
    exact (mthRoot_mono hmin0 hmin1).trans (by rw [mthRoot_one]; exact hA1.trans (le_max_left A B))
  have hBA : B ≤ (max A B) ^ η := hraw.trans
    (deltaImplicitBound_le_rpow_of_bounds hG hη₀ ht1 (le_max_right A B) (le_max_left A B) ht4 ht5)
  have hroot : B ≤ A ^ η := by
    rcases le_total B A with hle | hle
    · simpa [max_eq_left hle] using hBA
    · have hBB : B ≤ B ^ η := by simpa [max_eq_right hle] using hBA
      rw [eq_one_of_one_le_of_le_rpow hB1 hη₁ hBB]
      exact Real.one_le_rpow hA1 hη₀
  exact (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _) (hG.nonneg _ _ _)).mp hroot

/-- Limit fixed-point step shared by unordered and ordered Theorem 3.6 proofs. -/
private lemma isFixedPt_of_deltaImplicit_limit {L : Type*} {G : L → L → L → ℝ}
    (hG : IsMultiplicativeGMetric G) {F : L → L} {ν : ℕ → L} {νStar : L} {b : ℝ}
    {m : ℕ} (hm : 0 < m) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hν_succ : ∀ j, F (ν j) = ν (j + 1)) (hb_pos : 0 < b)
    (hstep_all : ∀ j, G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j))
    (hconv : GConvergesTo G ν νStar)
    (hcontr_lim : ∀ j, mthRoot m (G (F (ν j)) (F νStar) (F νStar)) ≤
      deltaImplicitBound G F m η (ν j) νStar νStar) :
    Function.IsFixedPt F νStar := by
  let s : ℝ := mthRoot m (G νStar (F νStar) (F νStar))
  have hs1 : 1 ≤ s := one_le_mthRoot (hG.one_le νStar (F νStar) (F νStar))
  let u : ℕ → ℝ := fun j ↦ mthRoot m (G νStar (ν (j + 1)) (ν (j + 1)))
  let v : ℕ → ℝ := fun j ↦ mthRoot m (G (ν j) νStar νStar)
  let w : ℕ → ℝ := fun j ↦ mthRoot m (G (ν j) (ν (j + 1)) (ν (j + 1)))
  let M : ℕ → ℝ := fun j ↦ v j * max s (w j)
  have hu_lim : Tendsto u atTop (𝓝 1) :=
    tendsto_mthRoot_one m (fun j ↦ hG.pos _ _ _)
      ((hG.mulGConvergesTo_iff_tendsto_right.mp hconv).comp (tendsto_add_atTop_nat 1))
  have hv_lim : Tendsto v atTop (𝓝 1) :=
    tendsto_mthRoot_one m (fun j ↦ hG.pos _ _ _) (hG.mulGConvergesTo_iff_tendsto.mp hconv)
  have hw_raw_lim : Tendsto (fun j ↦ G (ν j) (ν (j + 1)) (ν (j + 1))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_rpow_pow_one hb_pos hη₀ hη₁) (fun j ↦ hG.one_le _ _ _) hstep_all
  have hw_lim : Tendsto w atTop (𝓝 1) :=
    tendsto_mthRoot_one m (fun j ↦ hG.pos _ _ _) hw_raw_lim
  have hM_lim : Tendsto M atTop (𝓝 s) := by
    have hmax_lim : Tendsto (fun j ↦ max s (w j)) atTop (𝓝 (max s 1)) :=
      tendsto_const_nhds.max hw_lim
    rw [max_eq_left hs1] at hmax_lim
    simpa [M] using hv_lim.mul hmax_lim
  have hM_pos : ∀ j, 0 < M j := fun j ↦
    mul_pos (zero_lt_one.trans_le (one_le_mthRoot (hG.one_le _ _ _)))
      ((zero_lt_one.trans_le hs1).trans_le (le_max_left _ _))
  have hrhs_lim : Tendsto (fun j ↦ u j * (M j) ^ η) atTop (𝓝 (s ^ η)) := by
    have hpow_lim := tendsto_rpow_const_of_pos (zero_lt_one.trans_le hs1) hM_pos hM_lim η
    simpa using hu_lim.mul hpow_lim
  have hs_le : ∀ j, s ≤ u j * (M j) ^ η := by
    intro j
    have hv1 : 1 ≤ v j := one_le_mthRoot (hG.one_le _ _ _)
    have hmax_sw_pos : 0 ≤ max s (w j) := (zero_le_one.trans hs1).trans (le_max_left _ _)
    have ht1 : mthRoot m (G (ν j) νStar νStar) ≤ M j :=
      le_mul_of_one_le_right (zero_le_one.trans hv1) (hs1.trans (le_max_left _ _))
    have ht2 : mthRoot m (G (ν j) (F (ν j)) (F (ν j))) ≤ M j := by
      rw [hν_succ j]
      exact (le_max_right s (w j)).trans
        (by simpa using mul_le_mul_of_nonneg_right hv1 hmax_sw_pos)
    have ht3 : mthRoot m (G νStar (F νStar) (F νStar)) ≤ M j :=
      (le_max_left s (w j)).trans (by simpa using mul_le_mul_of_nonneg_right hv1 hmax_sw_pos)
    have ht4 : mthRoot m (G (ν j) (F νStar) (F νStar)) ≤ M j := by
      calc
        mthRoot m (G (ν j) (F νStar) (F νStar))
          ≤ mthRoot m (G (ν j) νStar νStar * G νStar (F νStar) (F νStar)) :=
            mthRoot_mono (hG.nonneg _ _ _) (hG.rect_ineq (ν j) (F νStar) (F νStar) νStar)
        _ = v j * s := mthRoot_mul (hG.nonneg _ _ _) (hG.nonneg _ _ _)
        _ ≤ v j * max s (w j) :=
            mul_le_mul_of_nonneg_left (le_max_left s (w j)) (zero_le_one.trans hv1)
    have ht5 : mthRoot m (min (G νStar (F (ν j)) (F (ν j))) (G (ν j) νStar νStar)) ≤ M j :=
      (mthRoot_mono (le_min (hG.nonneg _ _ _) (hG.nonneg _ _ _)) (min_le_right _ _)).trans ht1
    have hdelta := deltaImplicitBound_le_rpow_of_bounds hG hη₀ ht1 ht2 ht3 ht4 ht5
    have hcontr_j : mthRoot m (G (ν (j + 1)) (F νStar) (F νStar)) ≤ (M j) ^ η := by
      rw [← hν_succ j]; exact (hcontr_lim j).trans hdelta
    calc
      s ≤ mthRoot m (G νStar (ν (j + 1)) (ν (j + 1)) * G (ν (j + 1)) (F νStar) (F νStar)) :=
          mthRoot_mono (hG.nonneg _ _ _) (hG.rect_ineq νStar (F νStar) (F νStar) (ν (j + 1)))
      _ = u j * mthRoot m (G (ν (j + 1)) (F νStar) (F νStar)) :=
          mthRoot_mul (hG.nonneg _ _ _) (hG.nonneg _ _ _)
      _ ≤ u j * (M j) ^ η :=
          mul_le_mul_of_nonneg_left hcontr_j (mthRoot_nonneg (hG.nonneg _ _ _))
  have hs_eq_one : s = 1 := eq_one_of_one_le_of_le_rpow hs1 hη₁ (ge_of_tendsto' hrhs_lim hs_le)
  have hG_fix : G νStar (F νStar) (F νStar) = 1 :=
    eq_one_of_mthRoot_eq_one hm (hG.one_le νStar (F νStar) (F νStar)) hs_eq_one
  exact (hG.eq_one_iff.mp hG_fix).1.symm

/-- Fixed-point equality from a single $\Delta$-implicit evaluation at `(νStar, ϖ, ϖ)`. -/
private lemma eq_of_deltaImplicit_fixedPts {L : Type*} {G : L → L → L → ℝ}
    (hG : IsMultiplicativeGMetric G) {F : L → L} {νStar ϖ : L} {m : ℕ} (hm : 0 < m)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hfix : Function.IsFixedPt F νStar) (hϖ_fix : Function.IsFixedPt F ϖ)
    (hraw : mthRoot m (G (F νStar) (F ϖ) (F ϖ)) ≤ deltaImplicitBound G F m η νStar ϖ ϖ) :
    ϖ = νStar := by
  let q : ℝ := mthRoot m (G νStar ϖ ϖ)
  have hq1 : 1 ≤ q := one_le_mthRoot (hG.one_le νStar ϖ ϖ)
  rw [hfix.eq, hϖ_fix.eq] at hraw
  have ht2 : mthRoot m (G νStar (F νStar) (F νStar)) ≤ q := by
    rw [hfix.eq, hG.self νStar, mthRoot_one]; exact hq1
  have ht3 : mthRoot m (G ϖ (F ϖ) (F ϖ)) ≤ q := by
    rw [hϖ_fix.eq, hG.self ϖ, mthRoot_one]; exact hq1
  have ht4 : mthRoot m (G νStar (F ϖ) (F ϖ)) ≤ q := by rw [hϖ_fix.eq]
  have ht5 : mthRoot m (min (G ϖ (F νStar) (F νStar)) (G νStar ϖ ϖ)) ≤ q :=
    mthRoot_mono (le_min (hG.nonneg _ _ _) (hG.nonneg _ _ _)) (min_le_right _ _)
  have hqq : q ≤ q ^ η :=
    hraw.trans (deltaImplicitBound_le_rpow_of_bounds hG hη₀ le_rfl ht2 ht3 ht4 ht5)
  have hG_eq_one : G νStar ϖ ϖ = 1 :=
    eq_one_of_mthRoot_eq_one hm (hG.one_le νStar ϖ ϖ) (eq_one_of_one_le_of_le_rpow hq1 hη₁ hqq)
  exact (hG.eq_one_iff.mp hG_eq_one).1.symm

/-- Under the generalized $\Delta$-implicit contraction on `closedGBall G ν₀ γ` with
$G(\nu_0, F\nu_0, F\nu_0) \le \gamma^{1 - \eta}$, the Picard sequence $\nu_j = F^j(\nu_0)$ remains
inside `closedGBall G ν₀ γ` and converges to a fixed point in `closedGBall G ν₀ γ`. -/
theorem picard_mem_and_converges_of_deltaImplicit {L : Type*}
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ,
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ deltaImplicitBound G F m η ν ϖ ϑ)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η)) :
    (∀ j : ℕ, F^[j] ν₀ ∈ closedGBall G ν₀ γ) ∧
      ∃ νStar ∈ closedGBall G ν₀ γ,
        Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
        GConvergesTo G (fun j ↦ F^[j] ν₀) νStar := by
  let ν : ℕ → L := fun j ↦ F^[j] ν₀
  have hν_succ : ∀ j, F (ν j) = ν (j + 1) := fun j ↦
    (Function.iterate_succ_apply' F j ν₀).symm
  let b : ℝ := G ν₀ (F ν₀) (F ν₀)
  have hb1 : 1 ≤ b := hG.one_le ν₀ (F ν₀) (F ν₀)
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hind : ∀ n : ℕ, (∀ j ≤ n, ν j ∈ closedGBall G ν₀ γ) ∧
      (∀ j < n, G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      rw [Nat.le_zero.mp hj]; exact center_mem_closedMulGBall hG hγ
    | succ n ih =>
      rcases ih with ⟨hmem, hstep⟩
      have hstep_succ : ∀ j < n + 1, G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j) := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
        · exact hstep j hlt
        · subst hj_eq
          cases j with
          | zero =>
            change G ν₀ (F ν₀) (F ν₀) ≤ b ^ (η ^ 0)
            rw [pow_zero, Real.rpow_one]
          | succ k =>
            have hk_mem : ν k ∈ closedGBall G ν₀ γ := hmem k (Nat.le_succ k)
            have hk1_mem : F (ν k) ∈ closedGBall G ν₀ γ := by
              rw [hν_succ k]; exact hmem (k + 1) le_rfl
            have hraw := step_le_rpow_of_deltaImplicit_at hG hm hη₀ hη₁
              (hcontr (F (ν k)) hk1_mem (ν k) hk_mem (F (ν k)) hk1_mem)
            rw [hν_succ k, hν_succ (k + 1)] at hraw
            exact rpow_step_pow_succ (hG.nonneg _ _ _) hb_pos.le hη₀ hraw
              (hstep k (Nat.lt_succ_self k))
      have hmem_top : ν (n + 1) ∈ closedGBall G ν₀ γ :=
        mem_closedMulGBall_iff.mpr <|
          (chain_le_gamma_sub hG ν hb1 hη₀ hη₁ hγ hball (n + 1) hstep_succ).trans
            (gamma_rpow_one_sub_pow_le hη₀ hγ (n + 1))
      refine ⟨fun j hj ↦ ?_, hstep_succ⟩
      rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hmem j (Nat.lt_succ_iff.mp hlt)
      · exact hmem_top
  have hmem_all : ∀ j, ν j ∈ closedGBall G ν₀ γ := fun j ↦ (hind j).1 j le_rfl
  have hstep_all : ∀ j, G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j) := fun j ↦
    (hind (j + 1)).2 j (Nat.lt_succ_self j)
  have hcauchy : IsGCauchySeq G ν :=
    isGCauchySeq_of_step_rpow hG hb1 hη₀ hη₁ hγ hball hstep_all
  rcases isMulGComplete_iff.mp hc ν hcauchy with ⟨νStar, hconv⟩
  have hStar_mem : νStar ∈ closedGBall G ν₀ γ :=
    hG.mem_closedMulGBall_of_mulGConvergesTo hmem_all hconv
  have hfix := isFixedPt_of_deltaImplicit_limit hG hm hη₀ hη₁ hν_succ hb_pos hstep_all hconv
    (fun j ↦ hcontr (ν j) (hmem_all j) νStar hStar_mem νStar hStar_mem)
  exact ⟨hmem_all, νStar, hStar_mem, hfix, hG.self νStar, hconv⟩

/-- Theorem 3.6 (unordered): closed-ball fixed-point existence and uniqueness for generalized
$\Delta$-implicit contractions on a complete multiplicative $G_{\mathcal{M}}$-metric space across
the full range $\eta \in [0, 1)$. -/
theorem existsUnique_fixedPt_closedGBall_of_deltaImplicit {L : Type*}
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ,
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ deltaImplicitBound G F m η ν ϖ ϑ)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η)) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      (∀ ϖ ∈ closedGBall G ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) := by
  rcases picard_mem_and_converges_of_deltaImplicit hG hc hm hη₀ hη₁ hγ hcontr hball with
    ⟨_, νStar, hStar_mem, hfix, hself, _⟩
  exact ⟨νStar, hStar_mem, hfix, hself, fun ϖ hϖ_mem hϖ_fix ↦
    eq_of_deltaImplicit_fixedPts hG hm hη₀ hη₁ hfix hϖ_fix
      (hcontr νStar hStar_mem ϖ hϖ_mem ϖ hϖ_mem)⟩

/-- Shared Picard-orbit package for ordered comparable-triple $\Delta$-implicit contractions. -/
private theorem ordered_picard_package_of_deltaImplicit {L : Type*} [PartialOrder L]
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ deltaImplicitBound G F m η ν ϖ ϑ)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n) :
    (∀ j : ℕ, F^[j] ν₀ ∈ closedGBall G ν₀ γ) ∧
      (∀ j : ℕ, G (F^[j] ν₀) (F^[j + 1] ν₀) (F^[j + 1] ν₀) ≤ (G ν₀ (F ν₀) (F ν₀)) ^ (η ^ j)) ∧
      (∀ n : ℕ, G ν₀ (F^[n] ν₀) (F^[n] ν₀) ≤ γ ^ (1 - η ^ n)) ∧
      ∃ νStar ∈ closedGBall G ν₀ γ,
        Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
        GConvergesTo G (fun j ↦ F^[j] ν₀) νStar ∧ (∀ j : ℕ, νStar ≤ F^[j] ν₀) := by
  let ν : ℕ → L := fun j ↦ F^[j] ν₀
  have hν_succ : ∀ j, F (ν j) = ν (j + 1) := fun j ↦
    (Function.iterate_succ_apply' F j ν₀).symm
  let b : ℝ := G ν₀ (F ν₀) (F ν₀)
  have hb1 : 1 ≤ b := hG.one_le ν₀ (F ν₀) (F ν₀)
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hind : ∀ n : ℕ, (∀ j ≤ n, ν j ∈ closedGBall G ν₀ γ) ∧
      (∀ j < n, ν (j + 1) ≤ ν j ∧ G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      rw [Nat.le_zero.mp hj]; exact center_mem_closedMulGBall hG hγ
    | succ n ih =>
      rcases ih with ⟨hmem, hstep⟩
      have hstep_succ :
          ∀ j < n + 1, ν (j + 1) ≤ ν j ∧ G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j) := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
        · exact hstep j hlt
        · subst hj_eq
          cases j with
          | zero =>
            refine ⟨hF₀, ?_⟩
            change G ν₀ (F ν₀) (F ν₀) ≤ b ^ (η ^ 0)
            rw [pow_zero, Real.rpow_one]
          | succ k =>
            have hk_mem : ν k ∈ closedGBall G ν₀ γ := hmem k (Nat.le_succ k)
            have hk1_mem : ν (k + 1) ∈ closedGBall G ν₀ γ := hmem (k + 1) le_rfl
            rcases hstep k (Nat.lt_succ_self k) with ⟨hk_le, hk_dist⟩
            have hk_le_next : ν (k + 2) ≤ ν (k + 1) := by
              simpa only [hν_succ] using hmono hk1_mem hk_mem hk_le
            have hF_mem : F (ν k) ∈ closedGBall G ν₀ γ := by rw [hν_succ k]; exact hk1_mem
            have hF_le : F (ν k) ≤ ν k := by rw [hν_succ k]; exact hk_le
            have hraw := step_le_rpow_of_deltaImplicit_at hG hm hη₀ hη₁
              (hcontr (F (ν k)) hF_mem (ν k) hk_mem (F (ν k)) hF_mem
                (.mid_of_ge hF_le))
            rw [hν_succ k, hν_succ (k + 1)] at hraw
            exact ⟨hk_le_next, rpow_step_pow_succ (hG.nonneg _ _ _) hb_pos.le hη₀ hraw hk_dist⟩
      have hrad_top : G ν₀ (ν (n + 1)) (ν (n + 1)) ≤ γ ^ (1 - η ^ (n + 1)) :=
        chain_le_gamma_sub hG ν hb1 hη₀ hη₁ hγ hball (n + 1) fun j hj ↦ (hstep_succ j hj).2
      have hmem_top : ν (n + 1) ∈ closedGBall G ν₀ γ :=
        mem_closedMulGBall_iff.mpr (hrad_top.trans (gamma_rpow_one_sub_pow_le hη₀ hγ (n + 1)))
      refine ⟨fun j hj ↦ ?_, hstep_succ⟩
      rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hmem j (Nat.lt_succ_iff.mp hlt)
      · exact hmem_top
  have hmem_all : ∀ j, ν j ∈ closedGBall G ν₀ γ := fun j ↦ (hind j).1 j le_rfl
  have hstep_all : ∀ j, G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j) := fun j ↦
    ((hind (j + 1)).2 j (Nat.lt_succ_self j)).2
  have hanti : Antitone ν := antitone_nat_of_succ_le fun j ↦
    ((hind (j + 1)).2 j (Nat.lt_succ_self j)).1
  have hrad_all : ∀ n, G ν₀ (ν n) (ν n) ≤ γ ^ (1 - η ^ n) := fun n ↦
    chain_le_gamma_sub hG ν hb1 hη₀ hη₁ hγ hball n fun j _ ↦ hstep_all j
  have hcauchy : IsGCauchySeq G ν :=
    isGCauchySeq_of_step_rpow hG hb1 hη₀ hη₁ hγ hball hstep_all
  rcases isMulGComplete_iff.mp hc ν hcauchy with ⟨νStar, hconv⟩
  have hStar_mem : νStar ∈ closedGBall G ν₀ γ :=
    hG.mem_closedMulGBall_of_mulGConvergesTo hmem_all hconv
  have hStar_le : ∀ j, νStar ≤ ν j := hnoninc ν νStar hmem_all hanti hconv
  have hfix := isFixedPt_of_deltaImplicit_limit hG hm hη₀ hη₁ hν_succ hb_pos hstep_all hconv
    (fun j ↦ hcontr (ν j) (hmem_all j) νStar hStar_mem νStar hStar_mem
      (.pair_right_of_ge (hStar_le j)))
  exact ⟨hmem_all, hstep_all, hrad_all, νStar, hStar_mem, hfix, hG.self νStar, hconv, hStar_le⟩

/-- Theorem 3.6 (ordered comparable-triple existence & comparable-fixed-point uniqueness):
on an ordered complete multiplicative $G_{\mathcal{M}}$-metric space (possibly asymmetric),
if $F$ is monotone on `closedGBall G ν₀ γ` with $F(\nu_0) \le \nu_0$, satisfies the generalized
$\Delta$-implicit contraction on pairwise comparable triples in the ball for $\eta \in [0, 1)$,
and satisfies $G(\nu_0, F\nu_0, F\nu_0) \le \gamma^{1 - \eta}$, then the Picard orbit converges
to a fixed point $\nu^* \in \overline{\mathcal{B}_\gamma(\nu_0, \gamma)}$ that is unique among
all fixed points in the ball comparable to $\nu^*$. -/
theorem exists_fixedPt_closedGBall_of_ordered_deltaImplicit {L : Type*} [PartialOrder L]
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ deltaImplicitBound G F m η ν ϖ ϑ)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      GConvergesTo G (fun j ↦ F^[j] ν₀) νStar ∧
      (∀ ϖ ∈ closedGBall G ν₀ γ, Function.IsFixedPt F ϖ → AreComparable νStar ϖ → ϖ = νStar) := by
  rcases ordered_picard_package_of_deltaImplicit hG hc hm hη₀ hη₁ hγ hmono hF₀ hcontr
    hball hnoninc with ⟨_, _, _, νStar, hStar_mem, hfix, hself, hconv, _⟩
  exact ⟨νStar, hStar_mem, hfix, hself, hconv, fun ϖ hϖ_mem hϖ_fix hcomp ↦
    eq_of_deltaImplicit_fixedPts hG hm hη₀ hη₁ hfix hϖ_fix
      (hcontr νStar hStar_mem ϖ hϖ_mem ϖ hϖ_mem (.pair_right_of_areComparable hcomp))⟩

/-- Theorem 3.6 (ordered comparable-triple existence & full closed-ball uniqueness for symmetric
$G_{\mathcal{M}}$-metrics): under two-point symmetry $G(x, y, y) = G(y, x, x)$ and closed-ball
common lower bounds, the fixed point in `closedGBall G ν₀ γ` is unique across the entire ball. -/
theorem existsUnique_fixedPt_closedGBall_of_ordered_deltaImplicit_of_symm {L : Type*}
    [PartialOrder L] {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    (hsym : ∀ x y, G x y y = G y x x)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ deltaImplicitBound G F m η ν ϖ ϑ)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n)
    (hlb : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∃ t ∈ closedGBall G ν₀ γ, t ≤ ν ∧ t ≤ ϖ) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      (∀ ϖ ∈ closedGBall G ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) := by
  rcases ordered_picard_package_of_deltaImplicit hG hc hm hη₀ hη₁ hγ hmono hF₀ hcontr
    hball hnoninc with ⟨hmem_all, hstep_all, hrad_all, νStar, hStar_mem, hfix, hself, _, hStar_le⟩
  refine ⟨νStar, hStar_mem, hfix, hself, fun ϖ hϖ_mem hϖ_fix ↦ ?_⟩
  rcases hlb νStar hStar_mem ϖ hϖ_mem with ⟨t, ht_mem, ht_star, ht_ϖ⟩
  let ν : ℕ → L := fun j ↦ F^[j] ν₀
  have hν_succ : ∀ j, F (ν j) = ν (j + 1) := fun j ↦
    (Function.iterate_succ_apply' F j ν₀).symm
  have ht_succ : ∀ j, F (F^[j] t) = F^[j + 1] t := fun j ↦
    (Function.iterate_succ_apply' F j t).symm
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hpair_left_eq : ∀ x y, G x x y = G x y y := fun x y ↦ by
    rw [hG.symm_zxy x x y, hsym y x]
  -- Step 1: every iterate F^[q] t remains in closedGBall G ν₀ γ.
  have ht_orb : ∀ q : ℕ, F^[q] t ∈ closedGBall G ν₀ γ ∧ F^[q] t ≤ ν q ∧
      G (ν q) (F^[q] t) (F^[q] t) ≤ γ ^ (η ^ q) := by
    intro q
    induction q with
    | zero =>
      refine ⟨ht_mem, ht_star.trans (hStar_le 0), ?_⟩
      change G ν₀ t t ≤ γ ^ (η ^ 0)
      rw [pow_zero, Real.rpow_one]
      exact mem_closedMulGBall_iff.mp ht_mem
    | succ q ih =>
      rcases ih with ⟨hq_mem, hq_le, hq_dist⟩
      have hq1_le : F^[q + 1] t ≤ ν (q + 1) := by
        rw [← ht_succ q, ← hν_succ q]; exact hmono hq_mem (hmem_all q) hq_le
      have hstep_γ : G (ν q) (ν (q + 1)) (ν (q + 1)) ≤ γ ^ (η ^ q) := by
        have hstep_q := hstep_all q
        have hpow_le : (G ν₀ (F ν₀) (F ν₀)) ^ (η ^ q) ≤ (γ ^ (1 - η)) ^ (η ^ q) :=
          Real.rpow_le_rpow (hG.nonneg _ _ _) hball (pow_nonneg hη₀ q)
        have hmul_eq : (γ ^ (1 - η)) ^ (η ^ q) = γ ^ ((1 - η) * η ^ q) :=
          (Real.rpow_mul hγ_pos.le _ _).symm
        have hexp_le : (1 - η) * η ^ q ≤ η ^ q := by
          have hηq : 0 ≤ η ^ q := pow_nonneg hη₀ q
          nlinarith
        exact hstep_q.trans (hpow_le.trans (hmul_eq.le.trans
          (Real.rpow_le_rpow_of_exponent_le hγ hexp_le)))
      let B : ℝ := mthRoot m (γ ^ (η ^ q))
      have hB_root : ∀ {r : ℝ}, 0 ≤ r → r ≤ γ ^ (η ^ q) → mthRoot m r ≤ B :=
        fun hr hle ↦ mthRoot_mono hr hle
      have ht1 : mthRoot m (G (ν q) (ν q) (F^[q] t)) ≤ B := by
        rw [hpair_left_eq]; exact hB_root (hG.nonneg _ _ _) hq_dist
      have ht234 : mthRoot m (G (ν q) (F (ν q)) (F (ν q))) ≤ B := by
        rw [hν_succ q]; exact hB_root (hG.nonneg _ _ _) hstep_γ
      have ht5 : mthRoot m (min (G (F^[q] t) (F (ν q)) (F (ν q)))
          (G (ν q) (F^[q] t) (F^[q] t))) ≤ B :=
        hB_root (le_min (hG.nonneg _ _ _) (hG.nonneg _ _ _)) ((min_le_right _ _).trans hq_dist)
      have hraw := (hcontr (ν q) (hmem_all q) (ν q) (hmem_all q) (F^[q] t) hq_mem
        (.pair_left_of_ge hq_le)).trans
        (deltaImplicitBound_le_rpow_of_bounds hG hη₀ ht1 ht234 ht234 ht234 ht5)
      rw [hν_succ q, ht_succ q, hpair_left_eq] at hraw
      have hq1_dist : G (ν (q + 1)) (F^[q + 1] t) (F^[q + 1] t) ≤ γ ^ (η ^ (q + 1)) := by
        have hstep_val := (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _)
          (Real.rpow_nonneg hγ_pos.le _)).mp hraw
        simpa only [← Real.rpow_mul hγ_pos.le, ← pow_succ] using hstep_val
      have hq1_mem : F^[q + 1] t ∈ closedGBall G ν₀ γ := by
        rw [mem_closedMulGBall_iff]
        calc
          G ν₀ (F^[q + 1] t) (F^[q + 1] t)
            ≤ G ν₀ (ν (q + 1)) (ν (q + 1)) * G (ν (q + 1)) (F^[q + 1] t) (F^[q + 1] t) :=
              hG.rect_ineq ν₀ (F^[q + 1] t) (F^[q + 1] t) (ν (q + 1))
          _ ≤ γ ^ (1 - η ^ (q + 1)) * γ ^ (η ^ (q + 1)) :=
              mul_le_mul (hrad_all (q + 1)) hq1_dist (hG.nonneg _ _ _)
                (Real.rpow_nonneg hγ_pos.le _)
          _ = γ ^ ((1 - η ^ (q + 1)) + η ^ (q + 1)) := (Real.rpow_add hγ_pos _ _).symm
          _ = γ := by rw [sub_add_cancel, Real.rpow_one]
      exact ⟨hq1_mem, hq1_le, hq1_dist⟩
  -- Step 2: F^[j] t converges to every fixed point a ∈ closedGBall G ν₀ γ with t ≤ a.
  have hconv_of_fix : ∀ a ∈ closedGBall G ν₀ γ, Function.IsFixedPt F a → t ≤ a →
      GConvergesTo G (fun j ↦ F^[j] t) a := by
    intro a ha_mem ha_fix hta
    have ha_orb : ∀ j : ℕ, F^[j] t ≤ a ∧ G a a (F^[j] t) ≤ (G a a t) ^ (η ^ j) := by
      intro j
      induction j with
      | zero =>
        refine ⟨hta, ?_⟩
        change G a a t ≤ (G a a t) ^ (η ^ 0); rw [pow_zero, Real.rpow_one]
      | succ j ih =>
        rcases ih with ⟨hj_le, hj_dist⟩
        have hj_mem : F^[j] t ∈ closedGBall G ν₀ γ := (ht_orb j).1
        have hj1_le : F^[j + 1] t ≤ a := by
          rw [← ht_succ j, ← ha_fix.eq]; exact hmono hj_mem ha_mem hj_le
        let R : ℝ := mthRoot m (G a a (F^[j] t))
        have hR1 : 1 ≤ R := one_le_mthRoot (hG.one_le a a (F^[j] t))
        have ht234 : mthRoot m (G a (F a) (F a)) ≤ R := by
          rw [ha_fix.eq, hG.self a, mthRoot_one]; exact hR1
        have ht5 : mthRoot m (min (G (F^[j] t) (F a) (F a)) (G a (F^[j] t) (F^[j] t))) ≤ R := by
          have hmin : min (G (F^[j] t) (F a) (F a)) (G a (F^[j] t) (F^[j] t)) ≤
              G a a (F^[j] t) := by
            rw [ha_fix.eq, ← hG.symm_zxy a a (F^[j] t)]; exact min_le_left _ _
          exact mthRoot_mono (le_min (hG.nonneg _ _ _) (hG.nonneg _ _ _)) hmin
        have hraw := (hcontr a ha_mem a ha_mem (F^[j] t) hj_mem (.pair_left_of_ge hj_le)).trans
          (deltaImplicitBound_le_rpow_of_bounds hG hη₀ le_rfl ht234 ht234 ht234 ht5)
        rw [ha_fix.eq, ht_succ j] at hraw
        have hstep_a := (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _) (hG.nonneg _ _ _)).mp hraw
        exact ⟨hj1_le, rpow_step_pow_succ (hG.nonneg _ _ _) (hG.nonneg _ _ _) hη₀ hstep_a hj_dist⟩
    rw [gConvergesTo_iff_tendsto hG]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_rpow_pow_one (hG.pos a a t) hη₀ hη₁) (fun j ↦ hG.one_le _ _ _) fun j ↦ ?_
    rw [← hG.symm_zxy a a (F^[j] t)]
    exact (ha_orb j).2
  exact (hG.mulGConvergesTo_unique
    (hconv_of_fix νStar hStar_mem hfix ht_star)
    (hconv_of_fix ϖ hϖ_mem hϖ_fix ht_ϖ)).symm

end DeltaImplicitContraction

end Papers.arxiv_2206_06345
