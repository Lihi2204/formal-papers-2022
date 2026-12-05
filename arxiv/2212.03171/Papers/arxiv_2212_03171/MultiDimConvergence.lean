module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v1),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.MultiDimTaylor

/-!
# Multi-Dimensional Exponential Taylor Convergence (`arXiv:2212.03171v1`)

This module establishes local multi-index series convergence of the multivariable
$\lambda$-exponential Taylor expansion under factorial derivative bounds $|D^{\lambda,(\gamma)}
a(y)| \le A \gamma!$ (Corollary 2) together with a coupled two-dimensional exponential benchmark
witness for `arXiv:2212.03171v1`.

## Main declarations

- `bddAbove_and_sSup_norm_multiExpDeriv_le_iff`, `exists_pos_hasSum_expTaylorMultiTerm_of_open`,
  `exists_pos_hasSum_expTaylorMultiTerm_pi`, `exists_pos_tsum_expTaylorMultiTerm_pi`: guarded
  supremum equivalence and local unconditional summability of `expTaylorMultiTerm`.
- `twoDimBenchmark`, `twoDimBenchmark_def`, `contDiff_twoDimBenchmark`,
  `multiExpDeriv_twoDimBenchmark`, `multiExpDeriv_twoDimBenchmark_one_two_zero`,
  `twoDimBenchmark_ne_at_eighth`, `exists_twoDim_intended_domain_witness`: smooth non-degenerate
  two-dimensional coupled exponential mode $x \mapsto e^{2\pi i (x_0 + 2 x_1)}$.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff Topology

/-! ### 1. Local convergence under factorial bounds on $D^{\lambda,(\gamma)} a$ -/

section MultiDimConvergence

/-- On any nonempty set $V \subseteq \mathbb{R}^n$, boundedness above together with the supremum
estimate $\sup_{y \in V} |D^{\lambda,(\gamma)} a(y)| \le A \gamma!$ is equivalent to the pointwise
bound $|D^{\lambda,(\gamma)} a(y)| \le A \gamma!$ for all $y \in V$. -/
theorem bddAbove_and_sSup_norm_multiExpDeriv_le_iff {n : ℕ} (lam : ℂ) (γ : MultiIndex n)
    (a : (Fin n → ℝ) → ℂ) {V : Set (Fin n → ℝ)} (hVne : V.Nonempty) (A : ℝ) :
    (BddAbove ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' V) ∧
      sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' V) ≤ A * (γ.factorial : ℝ)) ↔
      ∀ y ∈ V, ‖multiExpDeriv lam γ a y‖ ≤ A * (γ.factorial : ℝ) := by
  constructor
  · rintro ⟨hbdd, hsup⟩ y hy
    exact (le_csSup hbdd ⟨y, hy, rfl⟩).trans hsup
  · intro h
    have hbdd : BddAbove ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' V) :=
      ⟨A * (γ.factorial : ℝ), by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩
    exact ⟨hbdd, csSup_le (hVne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)⟩

private def multiIndexSnocEquiv (n : ℕ) : MultiIndex n × ℕ ≃ MultiIndex (n + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun γ := (Fin.init γ, γ (Fin.last n))
  left_inv _ := by simp
  right_inv γ := Fin.snoc_init_self γ

private lemma summable_prod_geometric_multiIndex (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun γ : MultiIndex n ↦ ∏ i : Fin n, q ^ γ i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (multiIndexSnocEquiv n).summable_iff]
    have hfn : ((fun γ : MultiIndex (n + 1) ↦ ∏ i : Fin (n + 1), q ^ γ i) ∘
        multiIndexSnocEquiv n) =
        fun p : MultiIndex n × ℕ ↦ (∏ i : Fin n, q ^ p.1 i) * q ^ p.2 := by
      ext ⟨γ', j⟩
      dsimp [multiIndexSnocEquiv]
      rw [Fin.prod_univ_castSucc]
      simp
    rw [hfn]
    exact Summable.mul_of_nonneg ih (summable_geometric_of_lt_one hq0 hq1)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _) (fun _ ↦ pow_nonneg hq0 _)

private lemma tendsto_multiDegLtFinset_atTop (n : ℕ) :
    Tendsto (multiDegLtFinset n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup MultiIndex.degree + 1, fun N hN γ hγ ↦ ?_⟩
  rw [mem_multiDegLtFinset]
  have hle : γ.degree ≤ s.sup MultiIndex.degree := Finset.le_sup hγ
  omega

/-- Local convergence of the multivariable $\lambda$-exponential Taylor series on an open set
$U \subseteq \mathbb{R}^n$: if $a \in C^\infty(U)$, $\tilde{x} \in U$, $\lambda \neq 0$, and
$|D^{\lambda,(\gamma)} a(y)| \le A \gamma!$ for all $\gamma \in \mathbb{N}_0^n$ and $y$ in a
neighborhood $V$ of $\tilde{x}$, then there exists $\delta > 0$ such that for all $x$ with
$\|x - \tilde{x}\|_\infty < \delta$, the multi-index series `expTaylorMultiTerm` has sum $a(x)$
and `expTaylorMultiPoly` converges to $a(x)$ as $N \to \infty$. -/
theorem exists_pos_hasSum_expTaylorMultiTerm_of_open {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ ∞ a U) {xTilde : Fin n → ℝ}
    (hxTilde : xTilde ∈ U) {lam : ℂ} (hlam : lam ≠ 0) {V : Set (Fin n → ℝ)} (hV : V ∈ 𝓝 xTilde)
    {A : ℝ} (hbound : ∀ γ : MultiIndex n, ∀ y ∈ V,
      ‖multiExpDeriv lam γ a y‖ ≤ A * (γ.factorial : ℝ)) :
    ∃ δ > 0, ∀ x : Fin n → ℝ, ‖x - xTilde‖ < δ →
      HasSum (expTaylorMultiTerm lam a xTilde x) (a x) ∧
        Tendsto (fun N ↦ expTaylorMultiPoly lam N a xTilde x) atTop (𝓝 (a x)) := by
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hxTilde) hV)
  obtain ⟨r₁, hr₁_pos, hmod_lt⟩ := exists_pos_expModulusSup_lt lam (by norm_num : (0 : ℝ) < 1 / 2)
  have hA_nonneg : 0 ≤ A := by
    have h0 := hbound 0 xTilde (mem_of_mem_nhds hV)
    rw [MultiIndex.factorial_zero, Nat.cast_one, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let δ : ℝ := min r₀ r₁
  refine ⟨δ, lt_min hr₀_pos hr₁_pos, fun x hx ↦ ?_⟩
  have hbox_ball : coordBox x xTilde ⊆ Metric.ball xTilde r₀ := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_right_le_of_mem_coordBox hy).trans_lt (hx.trans_le (min_le_left r₀ r₁))
  have hbox_U : coordBox x xTilde ⊆ U :=
    hbox_ball.trans (hball_sub.trans Set.inter_subset_left)
  have hbox_V : coordBox x xTilde ⊆ V :=
    hbox_ball.trans (hball_sub.trans Set.inter_subset_right)
  have heps_le : expModulusSup lam ‖x - xTilde‖ ≤ 1 / 2 :=
    (hmod_lt ‖x - xTilde‖ (norm_nonneg _) (hx.trans_le (min_le_right r₀ r₁))).le
  let C : ℝ := ‖lam‖ * A * δ * (2 * (3 : ℝ) ^ n)
  have hpow_lim :
      Tendsto (fun m : ℕ ↦ C * ((m : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact (tendsto_pow_const_mul_const_pow_of_lt_one (n + 1) (by norm_num) (by norm_num)).const_mul
      C
  have hshift_lim :
      Tendsto (fun N : ℕ ↦ C * (((N - 1 : ℕ) : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (N - 1)))
        atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Nat.add_sub_cancel] using hpow_lim
  have hpoly_lim : Tendsto (fun N ↦ expTaylorMultiPoly lam N a xTilde x) atTop (𝓝 (a x)) := by
    have hsub0 : Tendsto (fun N ↦ expTaylorMultiPoly lam N a xTilde x - a x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hshift_lim
      filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ hN⟩] with N hN2
      have hN1 : 1 ≤ N := by omega
      have haN : ContDiffOn ℝ N a U := ha.of_le (by simp)
      have hrem := norm_sub_expTaylorMultiPoly_le_of_coordBox_subset hU haN hlam hN1 le_rfl hbox_U
      have hsum_le : ∑ γ ∈ multiDegEqFinset n N,
          ((N : ℝ) / (γ.factorial : ℝ)) *
            sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde) ≤
          ((N + 1 : ℕ) : ℝ) ^ n * ((N : ℝ) * A) := by
        have hterm : ∀ γ ∈ multiDegEqFinset n N,
            ((N : ℝ) / (γ.factorial : ℝ)) *
              sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde) ≤
            (N : ℝ) * A := by
          intro γ _
          have hsup_γ : sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde) ≤
              A * (γ.factorial : ℝ) := by
            refine csSup_le ((nonempty_coordBox x xTilde).image _) ?_
            rintro _ ⟨y, hy, rfl⟩
            exact hbound γ y (hbox_V hy)
          have hfac_ne : (γ.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero γ
          calc
            ((N : ℝ) / (γ.factorial : ℝ)) *
                sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde)
                ≤ ((N : ℝ) / (γ.factorial : ℝ)) * (A * (γ.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hsup_γ (by positivity)
            _ = (N : ℝ) * A := by field_simp [hfac_ne]
        have hcard : ((multiDegEqFinset n N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ n := by
          exact_mod_cast card_multiDegEqFinset_le n N
        calc
          ∑ γ ∈ multiDegEqFinset n N,
              ((N : ℝ) / (γ.factorial : ℝ)) *
                sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde)
              ≤ ∑ _γ ∈ multiDegEqFinset n N, ((N : ℝ) * A) := Finset.sum_le_sum hterm
          _ = ((multiDegEqFinset n N).card : ℝ) * ((N : ℝ) * A) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ n * ((N : ℝ) * A) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
      let m : ℕ := N - 1
      have hN_le : (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * m)
      have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
        exact_mod_cast (by omega : N + 1 ≤ 3 * m)
      have hN1_pow : ((N + 1 : ℕ) : ℝ) ^ n ≤ (3 : ℝ) ^ n * (m : ℝ) ^ n :=
        (pow_le_pow_left₀ (by positivity) hN1_le n).trans_eq (mul_pow 3 (m : ℝ) n)
      have hpoly_deg :
          ((N + 1 : ℕ) : ℝ) ^ n * (N : ℝ) ≤ (2 * (3 : ℝ) ^ n) * (m : ℝ) ^ (n + 1) := by
        calc
          ((N + 1 : ℕ) : ℝ) ^ n * (N : ℝ) ≤ ((3 : ℝ) ^ n * (m : ℝ) ^ n) * (2 * (m : ℝ)) := by
            gcongr
          _ = (2 * (3 : ℝ) ^ n) * (m : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      have hsum_nonneg : 0 ≤ ∑ γ ∈ multiDegEqFinset n N,
          ((N : ℝ) / (γ.factorial : ℝ)) *
            sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde) := by
        refine Finset.sum_nonneg fun γ hγ ↦ mul_nonneg (by positivity) ?_
        have hγN : γ.degree ≤ N := (mem_multiDegEqFinset.mp hγ).le
        exact (norm_nonneg _).trans (le_csSup
          (bddAbove_norm_multiExpDeriv_coordBox hU haN lam hγN hbox_U)
          ⟨x, left_mem_coordBox x xTilde, rfl⟩)
      have heps_pow_nonneg : 0 ≤ expModulusSup lam ‖x - xTilde‖ ^ (N - 1) :=
        pow_nonneg (expModulusSup_nonneg lam (norm_nonneg _)) (N - 1)
      have heps_pow_le : expModulusSup lam ‖x - xTilde‖ ^ (N - 1) ≤ (1 / 2 : ℝ) ^ (N - 1) :=
        pow_le_pow_left₀ (expModulusSup_nonneg lam (norm_nonneg _)) heps_le (N - 1)
      have hx_le : ‖x - xTilde‖ ≤ δ := hx.le
      rw [norm_sub_rev]
      calc
        ‖a x - expTaylorMultiPoly lam N a xTilde x‖
            ≤ ‖lam‖ *
                (∑ γ ∈ multiDegEqFinset n N,
                  ((N : ℝ) / (γ.factorial : ℝ)) *
                    sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde)) *
                expModulusSup lam ‖x - xTilde‖ ^ (N - 1) * ‖x - xTilde‖ := hrem
        _ ≤ ‖lam‖ * (((N + 1 : ℕ) : ℝ) ^ n * ((N : ℝ) * A)) *
              (1 / 2 : ℝ) ^ (N - 1) * δ := by gcongr
        _ = (‖lam‖ * A * δ) * (((N + 1 : ℕ) : ℝ) ^ n * (N : ℝ)) *
              (1 / 2 : ℝ) ^ (N - 1) := by ring
        _ ≤ (‖lam‖ * A * δ) * ((2 * (3 : ℝ) ^ n) * (m : ℝ) ^ (n + 1)) *
              (1 / 2 : ℝ) ^ (N - 1) := by gcongr
        _ = C * (((N - 1 : ℕ) : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (N - 1)) := by dsimp [C, m]; ring
    simpa using hsub0.add_const (a x)
  have hsummable : Summable (expTaylorMultiTerm lam a xTilde x) := by
    have hdom : Summable (fun γ : MultiIndex n ↦ A * ∏ i : Fin n, (1 / 2 : ℝ) ^ γ i) :=
      (summable_prod_geometric_multiIndex n (by norm_num) (by norm_num)).mul_left A
    refine Summable.of_norm_bounded hdom fun γ ↦ ?_
    have hd_le : ‖multiExpDeriv lam γ a xTilde‖ ≤ A * (γ.factorial : ℝ) :=
      hbound γ xTilde (mem_of_mem_nhds hV)
    have hmon_le : ‖expSubOneMonomial lam (x - xTilde) γ‖ ≤ (1 / 2 : ℝ) ^ γ.degree :=
      (norm_expSubOneMonomial_le lam (x - xTilde) γ).trans
        (pow_le_pow_left₀ (expModulusSup_nonneg lam (norm_nonneg _)) heps_le γ.degree)
    have hfac_ne : (γ.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero γ
    rw [expTaylorMultiTerm_def, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc
      (1 / (γ.factorial : ℝ)) * ‖multiExpDeriv lam γ a xTilde‖ *
          ‖expSubOneMonomial lam (x - xTilde) γ‖
          ≤ (1 / (γ.factorial : ℝ)) * (A * (γ.factorial : ℝ)) * (1 / 2 : ℝ) ^ γ.degree := by gcongr
      _ = A * (1 / 2 : ℝ) ^ γ.degree := by field_simp [hfac_ne]
      _ = A * ∏ i : Fin n, (1 / 2 : ℝ) ^ γ i := by
            rw [Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def]
  have hpoly_tsum : Tendsto (fun N ↦ expTaylorMultiPoly lam N a xTilde x) atTop
      (𝓝 (∑' γ : MultiIndex n, expTaylorMultiTerm lam a xTilde x γ)) := by
    have hcomp := hsummable.hasSum.comp (tendsto_multiDegLtFinset_atTop n)
    exact hcomp.congr fun N ↦ (expTaylorMultiPoly_def lam N a xTilde x).symm
  have htsum_eq : (∑' γ : MultiIndex n, expTaylorMultiTerm lam a xTilde x γ) = a x :=
    tendsto_nhds_unique hpoly_tsum hpoly_lim
  exact ⟨htsum_eq ▸ hsummable.hasSum, hpoly_lim⟩

/-- Local convergence of the multivariable $\lambda$-exponential Taylor series on a product of open
sets $U_1 \times \dots \times U_n \subseteq \mathbb{R}^n$: if each $U_i$ is open,
$a \in C^\infty(U_1 \times \dots \times U_n)$, $\tilde{x} \in U_1 \times \dots \times U_n$,
$\lambda \neq 0$, and $\sup_{y \in V} |D^{\lambda,(\gamma)} a(y)| \le A \gamma!$ on a neighborhood
$V$ of $\tilde{x}$, then there exists $\delta > 0$ such that the series converges unconditionally
to $a(x)$ whenever $\|x - \tilde{x}\|_\infty < \delta$. -/
theorem exists_pos_hasSum_expTaylorMultiTerm_pi {n : ℕ} {U : Fin n → Set ℝ}
    (hUo : ∀ i, IsOpen (U i)) {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ ∞ a (Set.pi Set.univ U))
    {xTilde : Fin n → ℝ} (hxTilde : xTilde ∈ Set.pi Set.univ U) {lam : ℂ} (hlam : lam ≠ 0)
    {V : Set (Fin n → ℝ)} (hV : V ∈ 𝓝 xTilde) {A : ℝ}
    (hbound : ∀ γ : MultiIndex n,
      BddAbove ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' V) ∧
        sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' V) ≤ A * (γ.factorial : ℝ)) :
    ∃ δ > 0, ∀ x : Fin n → ℝ, ‖x - xTilde‖ < δ →
      HasSum (expTaylorMultiTerm lam a xTilde x) (a x) ∧
        (∑' γ : MultiIndex n, expTaylorMultiTerm lam a xTilde x γ) = a x := by
  have hVne : V.Nonempty := ⟨xTilde, mem_of_mem_nhds hV⟩
  have hpt : ∀ γ : MultiIndex n, ∀ y ∈ V,
      ‖multiExpDeriv lam γ a y‖ ≤ A * (γ.factorial : ℝ) := fun γ ↦
    (bddAbove_and_sSup_norm_multiExpDeriv_le_iff lam γ a hVne A).mp (hbound γ)
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_hasSum_expTaylorMultiTerm_of_open
    (isOpen_set_pi Set.finite_univ fun i _ ↦ hUo i) ha hxTilde hlam hV hpt
  exact ⟨δ, hδ, fun x hx ↦ ⟨(hconv x hx).1, (hconv x hx).1.tsum_eq⟩⟩

/-- `tsum` specialization of `exists_pos_hasSum_expTaylorMultiTerm_pi`: under factorial growth of
$D^{\lambda,(\gamma)} a$ on a neighborhood of $\tilde{x} \in U_1 \times \dots \times U_n$, there
exists $\delta > 0$ such that $\sum_{\gamma \in \mathbb{N}_0^n} \frac{1}{\gamma!}
D^{\lambda,(\gamma)} a(\tilde{x})\, (e^{\lambda(x - \tilde{x})} - 1)^\gamma = a(x)$ for all
$\|x - \tilde{x}\|_\infty < \delta$. -/
theorem exists_pos_tsum_expTaylorMultiTerm_pi {n : ℕ} {U : Fin n → Set ℝ}
    (hUo : ∀ i, IsOpen (U i)) {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ ∞ a (Set.pi Set.univ U))
    {xTilde : Fin n → ℝ} (hxTilde : xTilde ∈ Set.pi Set.univ U) {lam : ℂ} (hlam : lam ≠ 0)
    {V : Set (Fin n → ℝ)} (hV : V ∈ 𝓝 xTilde) {A : ℝ}
    (hbound : ∀ γ : MultiIndex n,
      BddAbove ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' V) ∧
        sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' V) ≤ A * (γ.factorial : ℝ)) :
    ∃ δ > 0, ∀ x : Fin n → ℝ, ‖x - xTilde‖ < δ →
      (∑' γ : MultiIndex n, expTaylorMultiTerm lam a xTilde x γ) = a x := by
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_hasSum_expTaylorMultiTerm_pi hUo ha hxTilde hlam hV hbound
  exact ⟨δ, hδ, fun x hx ↦ (hconv x hx).2⟩

end MultiDimConvergence

/-! ### 2. Two-dimensional coupled exponential benchmark witness -/

section TwoDimBenchmark

/-- Smooth non-degenerate two-dimensional coupled exponential mode
$x \mapsto e^{2\pi i (x_0 + 2 x_1)}$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def twoDimBenchmark (x : Fin 2 → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x 0 : ℂ) + 2 * (x 1 : ℂ)))

/-- Defining formula for `twoDimBenchmark`. -/
theorem twoDimBenchmark_def (x : Fin 2 → ℝ) :
    twoDimBenchmark x =
      Complex.exp (2 * Real.pi * Complex.I * ((x 0 : ℂ) + 2 * (x 1 : ℂ))) := rfl

/-- `twoDimBenchmark` is globally $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_twoDimBenchmark : ContDiff ℝ ∞ twoDimBenchmark := by
  have hc0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ (x 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
  have hc1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ (x 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
  exact (contDiff_const.mul (hc0.add (contDiff_const.mul hc1))).cexp

/-- Explicit evaluation of all multi-index exponential partial derivatives of `twoDimBenchmark` at
frequency $\lambda = 2\pi i$. -/
theorem multiExpDeriv_twoDimBenchmark (γ : MultiIndex 2) (y : Fin 2 → ℝ) :
    multiExpDeriv (2 * Real.pi * Complex.I) γ twoDimBenchmark y =
      (∏ m ∈ Finset.range (γ 0), ((1 : ℂ) - (m : ℂ))) *
        (∏ m ∈ Finset.range (γ 1), ((2 : ℂ) - (m : ℂ))) *
        twoDimBenchmark y := by
  let lam : ℂ := 2 * Real.pi * Complex.I
  have hlam : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsplit : ∀ z : Fin 2 → ℝ, twoDimBenchmark z =
      Complex.exp (1 * lam * (z 0 : ℂ)) * Complex.exp (2 * lam * (z 1 : ℂ)) := by
    intro z
    rw [twoDimBenchmark_def, ← Complex.exp_add]
    congr 1
    dsimp [lam]; ring
  have hstep1 : ∀ z : Fin 2 → ℝ, coordExpDeriv lam 1 (γ 1) twoDimBenchmark z =
      (∏ m ∈ Finset.range (γ 1), ((2 : ℂ) - (m : ℂ))) *
        Complex.exp (2 * lam * (z 1 : ℂ)) * Complex.exp (1 * lam * (z 0 : ℂ)) := by
    intro z
    have hupd : (fun t : ℝ ↦ twoDimBenchmark (Function.update z 1 t)) =
        fun t : ℝ ↦ Complex.exp (1 * lam * (z 0 : ℂ)) * Complex.exp (2 * lam * (t : ℂ)) := by
      ext t
      rw [hsplit, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
    rw [coordExpDeriv_def, hupd, iterExpDeriv_const_mul, iterExpDeriv_exp_mul hlam 2 (γ 1) (z 1)]
    ring
  have hfold : multiExpDeriv lam γ twoDimBenchmark y =
      coordExpDeriv lam 0 (γ 0) (coordExpDeriv lam 1 (γ 1) twoDimBenchmark) y := by
    rw [multiExpDeriv_def, Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_zero]
    rfl
  have hupd0 : (fun s : ℝ ↦ coordExpDeriv lam 1 (γ 1) twoDimBenchmark (Function.update y 0 s)) =
      fun s : ℝ ↦ ((∏ m ∈ Finset.range (γ 1), ((2 : ℂ) - (m : ℂ))) *
        Complex.exp (2 * lam * (y 1 : ℂ))) * Complex.exp (1 * lam * (s : ℂ)) := by
    ext s
    rw [hstep1, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]
  dsimp only [lam] at hfold ⊢
  rw [hfold, coordExpDeriv_def, hupd0, iterExpDeriv_const_mul,
    iterExpDeriv_exp_mul hlam 1 (γ 0) (y 0), hsplit y]
  ring

/-- The coupled third-order mixed exponential partial derivative $D^{2\pi i,(1, 2)}$ of
`twoDimBenchmark` at the origin equals $2 \neq 0$. -/
theorem multiExpDeriv_twoDimBenchmark_one_two_zero :
    multiExpDeriv (2 * Real.pi * Complex.I) ![1, 2] twoDimBenchmark 0 = 2 := by
  rw [multiExpDeriv_twoDimBenchmark, twoDimBenchmark_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero]
  norm_num

/-- `twoDimBenchmark` takes distinct values at $(1 / 8, 1 / 8)$ and $(0, 0)$. -/
theorem twoDimBenchmark_ne_at_eighth :
    twoDimBenchmark ![1 / 8, 1 / 8] ≠ twoDimBenchmark 0 := by
  intro heq
  have him := congrArg Complex.im heq
  have h0 : (twoDimBenchmark 0).im = 0 := by rw [twoDimBenchmark_def]; simp
  have h1 : (twoDimBenchmark ![1 / 8, 1 / 8]).im = Real.sin (3 * Real.pi / 4) := by
    rw [twoDimBenchmark_def]
    let pt : Fin 2 → ℝ := ![1 / 8, 1 / 8]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((pt 0 : ℂ) + 2 * (pt 1 : ℂ)) =
        ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      dsimp [pt]; push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  have hsin_pos : 0 < Real.sin (3 * Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

private lemma norm_prod_one_sub_le_one (r : ℕ) :
    ‖∏ m ∈ Finset.range r, ((1 : ℂ) - (m : ℂ))‖ ≤ 1 := by
  rcases r with _ | _ | r
  · simp
  · simp
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < r + 2)) (by norm_num), norm_zero]
    norm_num

private lemma norm_prod_two_sub_le_two (r : ℕ) :
    ‖∏ m ∈ Finset.range r, ((2 : ℂ) - (m : ℂ))‖ ≤ 2 := by
  rcases r with _ | _ | _ | r
  · simp
  · simp
  · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Nat.cast_zero, sub_zero, Nat.cast_one]
    norm_num
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 2 < r + 3)) (by norm_num), norm_zero]
    norm_num

/-- Joint intended-domain inhabitation witness in dimension $n = 2$: the open box
$U = (-1, 1)^2 \subseteq \mathbb{R}^2$, the smooth function `twoDimBenchmark`, frequency
$\lambda = 2\pi i \neq 0$, center $\tilde{x} = 0 \in U$, evaluation point
$x = (1 / 8, 1 / 8) \in U$, neighborhood $V = U$, and constant $A = 2$ simultaneously satisfy all
hypotheses of `norm_sub_expTaylorMultiPoly_le_pi` (for every $1 \le N \le k$) and
`exists_pos_hasSum_expTaylorMultiTerm_pi`, with nonzero coupled mixed derivative
$D^{2\pi i,(1, 2)} a(0) = 2$ and $a(1 / 8, 1 / 8) \neq a(0)$. -/
theorem exists_twoDim_intended_domain_witness :
    let U : Fin 2 → Set ℝ := fun _ ↦ Set.Ioo (-1 : ℝ) 1
    let lam : ℂ := 2 * Real.pi * Complex.I
    let x : Fin 2 → ℝ := ![1 / 8, 1 / 8]
    (∀ i, IsOpen (U i)) ∧
      (∀ i, OrdConnected (U i)) ∧
      ContDiffOn ℝ ∞ twoDimBenchmark (Set.pi Set.univ U) ∧
      lam ≠ 0 ∧
      (0 : Fin 2 → ℝ) ∈ Set.pi Set.univ U ∧
      x ∈ Set.pi Set.univ U ∧
      Set.pi Set.univ U ∈ 𝓝 (0 : Fin 2 → ℝ) ∧
      (∀ γ : MultiIndex 2,
        BddAbove ((fun y ↦ ‖multiExpDeriv lam γ twoDimBenchmark y‖) '' Set.pi Set.univ U) ∧
          sSup ((fun y ↦ ‖multiExpDeriv lam γ twoDimBenchmark y‖) '' Set.pi Set.univ U) ≤
            2 * (γ.factorial : ℝ)) ∧
      multiExpDeriv lam ![1, 2] twoDimBenchmark 0 = 2 ∧
      twoDimBenchmark x ≠ twoDimBenchmark 0 ∧
      ∃ δ > 0, ∀ z : Fin 2 → ℝ, ‖z - 0‖ < δ →
        HasSum (expTaylorMultiTerm lam twoDimBenchmark 0 z) (twoDimBenchmark z) := by
  intro U lam x
  have hUo : ∀ i, IsOpen (U i) := fun _ ↦ isOpen_Ioo
  have hUc : ∀ i, OrdConnected (U i) := fun _ ↦ Set.ordConnected_Ioo
  have ha : ContDiffOn ℝ ∞ twoDimBenchmark (Set.pi Set.univ U) :=
    contDiff_twoDimBenchmark.contDiffOn
  have hlam : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Set.pi Set.univ U := fun i _ ↦ by dsimp [U]; norm_num
  have hx_mem : x ∈ Set.pi Set.univ U := fun i _ ↦ by fin_cases i <;> simp [U, x] <;> norm_num
  have hnhds : Set.pi Set.univ U ∈ 𝓝 (0 : Fin 2 → ℝ) :=
    (isOpen_set_pi Set.finite_univ fun i _ ↦ hUo i).mem_nhds h0_mem
  have hbound : ∀ γ : MultiIndex 2,
      BddAbove ((fun y ↦ ‖multiExpDeriv lam γ twoDimBenchmark y‖) '' Set.pi Set.univ U) ∧
        sSup ((fun y ↦ ‖multiExpDeriv lam γ twoDimBenchmark y‖) '' Set.pi Set.univ U) ≤
          2 * (γ.factorial : ℝ) := by
    intro γ
    rw [bddAbove_and_sSup_norm_multiExpDeriv_le_iff lam γ twoDimBenchmark ⟨0, h0_mem⟩ 2]
    intro y _
    dsimp [lam]
    rw [multiExpDeriv_twoDimBenchmark, norm_mul, norm_mul]
    have hnorm_bm : ‖twoDimBenchmark y‖ = 1 := by
      rw [twoDimBenchmark_def, show 2 * (Real.pi : ℂ) * Complex.I * ((y 0 : ℂ) + 2 * (y 1 : ℂ)) =
        ((2 * Real.pi * (y 0 + 2 * y 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hp0 := norm_prod_one_sub_le_one (γ 0)
    have hp1 := norm_prod_two_sub_le_two (γ 1)
    have hfac1 : (1 : ℝ) ≤ (γ.factorial : ℝ) := by exact_mod_cast MultiIndex.factorial_pos γ
    rw [hnorm_bm, mul_one]
    nlinarith [norm_nonneg (∏ m ∈ Finset.range (γ 0), ((1 : ℂ) - (m : ℂ))),
      norm_nonneg (∏ m ∈ Finset.range (γ 1), ((2 : ℂ) - (m : ℂ)))]
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_hasSum_expTaylorMultiTerm_pi hUo ha h0_mem hlam hnhds hbound
  exact ⟨hUo, hUc, ha, hlam, h0_mem, hx_mem, hnhds, hbound,
    multiExpDeriv_twoDimBenchmark_one_two_zero, twoDimBenchmark_ne_at_eighth,
    δ, hδ, fun z hz ↦ (hconv z hz).1⟩

end TwoDimBenchmark

end

end Papers.arxiv_2212_03171
